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
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Grid Path Query for Minimal and Maximal Points (`arXiv:2007.08123`, Section 4)

This module formalizes **Lemma 10 (`lem:gridmin`, `main.tex:257-274`)** and its dual remark for
maximal points (`main.tex:276`) from David Eppstein's *Dynamic Products of Ranks*
(`arXiv:2007.08123`).

Given a finite point set partitioned by `k` axis-parallel lines into a `C × R` grid of cells
(`C + R = k + 2`) equipped with constant-time neighbor access and constant-time lookup of the
lowest (resp. highest) nonempty cell in each column:

* `gridMinWalkM` walks from the top-left cell `(0, R - 1)` to the bottom-right cell `(C - 1, 0)`
  in `≤ 3 * (k + 1)` ticks (`O(k)` time), returning a path of `k + 1` grid cells containing every
  Pareto-minimal point of the point set.
* `gridMaxWalkM` walks symmetrically from the bottom-right cell `(C - 1, 0)` to the top-left
  cell `(0, R - 1)` in `≤ 3 * (k + 1)` ticks (`O(k)` time), returning a path of `k + 1` grid cells
  containing every Pareto-maximal point of the point set.

## Main definitions

* `GridPartition`: grid of cells with strict coordinate monotonicity between columns/rows and
  stored lowest/highest nonempty row indices per column (enabling `O(1)`-tick lookup).
* `GridPartition.allPoints`, `GridPartition.numLines`, `GridPartition.ofAxisLines`.
* `gridMinWalkM`, `gridMaxWalkM`: `TimeM ℕ` grid-walk algorithms.

## Main results

* `lem_gridmin`: `gridMinWalkM` runs in `O(k)` time, selects `k + 1` cells, and covers every
  minimal point of the point set.
* `lem_gridmax`: `gridMaxWalkM` runs in `O(k)` time, selects `k + 1` cells, and covers every
  maximal point of the point set.
-/

public section

namespace Papers.arxiv_2007_08123

open Cslib.Algorithms.Lean

/-- A grid partition of a finite planar point set into `numCols × numRows` cells, equipped with
the lowest and highest nonempty row in each column (representing the constant-time grid
operations required by Lemma 10 `lem:gridmin`). -/
structure GridPartition where
  /-- Number of columns in the grid (`≥ 1`). -/
  numCols : ℕ
  /-- Number of rows in the grid (`≥ 1`). -/
  numRows : ℕ
  /-- There is at least one column. -/
  hCols : 0 < numCols
  /-- There is at least one row. -/
  hRows : 0 < numRows
  /-- The finite subset of points lying in cell `(c, r)`. -/
  cellPoints : Fin numCols → Fin numRows → Finset Point2D
  /-- Strictly larger column index implies strictly larger `x`-coordinate. -/
  x_mono : ∀ {c₁ c₂ : Fin numCols} {r₁ r₂ : Fin numRows} {p q : Point2D},
    c₁ < c₂ → p ∈ cellPoints c₁ r₁ → q ∈ cellPoints c₂ r₂ → p.1 < q.1
  /-- Strictly larger row index implies strictly larger `y`-coordinate. -/
  y_mono : ∀ {c₁ c₂ : Fin numCols} {r₁ r₂ : Fin numRows} {p q : Point2D},
    r₁ < r₂ → p ∈ cellPoints c₁ r₁ → q ∈ cellPoints c₂ r₂ → p.2 < q.2
  /-- Lowest nonempty row in each column (`none` iff the column is completely empty). -/
  lowestCol : Fin numCols → Option (Fin numRows)
  /-- Specification of `lowestCol`. -/
  lowestCol_spec : ∀ c : Fin numCols,
    match lowestCol c with
    | none => ∀ r : Fin numRows, cellPoints c r = ∅
    | some r₀ => (cellPoints c r₀).Nonempty ∧ ∀ r : Fin numRows, r < r₀ → cellPoints c r = ∅
  /-- Highest nonempty row in each column (`none` iff the column is completely empty). -/
  highestCol : Fin numCols → Option (Fin numRows)
  /-- Specification of `highestCol`. -/
  highestCol_spec : ∀ c : Fin numCols,
    match highestCol c with
    | none => ∀ r : Fin numRows, cellPoints c r = ∅
    | some r₀ => (cellPoints c r₀).Nonempty ∧ ∀ r : Fin numRows, r₀ < r → cellPoints c r = ∅

namespace GridPartition

/-- The number `k = (numCols - 1) + (numRows - 1)` of axis-parallel dividing lines forming the
grid. -/
@[expose] def numLines (G : GridPartition) : ℕ :=
  (G.numCols - 1) + (G.numRows - 1)

/-- Formula for `G.numLines`. -/
theorem numLines_eq (G : GridPartition) : G.numLines = (G.numCols - 1) + (G.numRows - 1) := rfl

/-- The union of all points stored in all cells of the grid. -/
noncomputable def allPoints (G : GridPartition) : Finset Point2D := by
  classical
  exact Finset.univ.biUnion fun c : Fin G.numCols ↦
    Finset.univ.biUnion fun r : Fin G.numRows ↦ G.cellPoints c r

/-- Membership characterization for `G.allPoints`. -/
theorem mem_allPoints {G : GridPartition} {p : Point2D} :
    p ∈ G.allPoints ↔ ∃ c r, p ∈ G.cellPoints c r := by
  classical
  simp [allPoints]

/-- Constant-time (`1`-tick) query for the lowest nonempty row in column `c`. -/
def lowestNonemptyM (G : GridPartition) (c : Fin G.numCols) :
    TimeM ℕ (Option (Fin G.numRows)) := do
  TimeM.tick 1
  pure (G.lowestCol c)

/-- Constant-time (`1`-tick) query for the highest nonempty row in column `c`. -/
def highestNonemptyM (G : GridPartition) (c : Fin G.numCols) :
    TimeM ℕ (Option (Fin G.numRows)) := do
  TimeM.tick 1
  pure (G.highestCol c)

/-- Constant-time (`1`-tick) step to the cell immediately below `(c, r)`. -/
def stepDownM (G : GridPartition) (c : Fin G.numCols) (r : Fin G.numRows)
    (hr : 0 < r.1) : TimeM ℕ (Fin G.numCols × Fin G.numRows) := do
  TimeM.tick 1
  pure (c, ⟨r.1 - 1, by omega⟩)

/-- Constant-time (`1`-tick) step to the cell immediately above `(c, r)`. -/
def stepUpM (G : GridPartition) (c : Fin G.numCols) (r : Fin G.numRows)
    (hr : r.1 + 1 < G.numRows) : TimeM ℕ (Fin G.numCols × Fin G.numRows) := do
  TimeM.tick 1
  pure (c, ⟨r.1 + 1, hr⟩)

/-- Constant-time (`1`-tick) step to the cell immediately to the right of `(c, r)`. -/
def stepRightM (G : GridPartition) (c : Fin G.numCols) (r : Fin G.numRows)
    (hc : c.1 + 1 < G.numCols) : TimeM ℕ (Fin G.numCols × Fin G.numRows) := do
  TimeM.tick 1
  pure (⟨c.1 + 1, hc⟩, r)

/-- Constant-time (`1`-tick) step to the cell immediately to the left of `(c, r)`. -/
def stepLeftM (G : GridPartition) (c : Fin G.numCols) (r : Fin G.numRows)
    (hc : 0 < c.1) : TimeM ℕ (Fin G.numCols × Fin G.numRows) := do
  TimeM.tick 1
  pure (⟨c.1 - 1, by omega⟩, r)

/-- Construct a `GridPartition` of any finite point set `P` cut by `kx` strictly increasing
vertical lines and `ky` strictly increasing horizontal lines (assuming no point of `P` lies on a
dividing line). -/
noncomputable def ofAxisLines (P : Finset Point2D) {kx ky : ℕ}
    (vx : Fin kx → ℝ) (hy : Fin ky → ℝ)
    (_hvx : StrictMono vx) (_hhy : StrictMono hy)
    (_hoffX : ∀ p ∈ P, ∀ i : Fin kx, p.1 ≠ vx i)
    (_hoffY : ∀ p ∈ P, ∀ j : Fin ky, p.2 ≠ hy j) : GridPartition := by
  classical
  let xInCol : Fin (kx + 1) → ℝ → Prop := fun c x ↦
    (∀ i : Fin kx, i.1 < c.1 → vx i < x) ∧ (∀ i : Fin kx, c.1 ≤ i.1 → x < vx i)
  let yInRow : Fin (ky + 1) → ℝ → Prop := fun r y ↦
    (∀ j : Fin ky, j.1 < r.1 → hy j < y) ∧ (∀ j : Fin ky, r.1 ≤ j.1 → y < hy j)
  let cells : Fin (kx + 1) → Fin (ky + 1) → Finset Point2D := fun c r ↦
    P.filter (fun p ↦ xInCol c p.1 ∧ yInRow r p.2)
  let nonemptyRows : Fin (kx + 1) → Finset (Fin (ky + 1)) := fun c ↦
    Finset.univ.filter (fun r ↦ (cells c r).Nonempty)
  let lowCol : Fin (kx + 1) → Option (Fin (ky + 1)) := fun c ↦
    if h : (nonemptyRows c).Nonempty then some ((nonemptyRows c).min' h) else none
  let highCol : Fin (kx + 1) → Option (Fin (ky + 1)) := fun c ↦
    if h : (nonemptyRows c).Nonempty then some ((nonemptyRows c).max' h) else none
  refine
    { numCols := kx + 1
      numRows := ky + 1
      hCols := Nat.succ_pos kx
      hRows := Nat.succ_pos ky
      cellPoints := cells
      x_mono := ?_
      y_mono := ?_
      lowestCol := lowCol
      lowestCol_spec := ?_
      highestCol := highCol
      highestCol_spec := ?_ }
  · intro c₁ c₂ r₁ r₂ p q hc hp hq
    have hp' := (Finset.mem_filter.mp hp).2.1
    have hq' := (Finset.mem_filter.mp hq).2.1
    have hlt : c₁.1 < kx := by omega
    let i : Fin kx := ⟨c₁.1, hlt⟩
    have h1 : p.1 < vx i := hp'.2 i le_rfl
    have h2 : vx i < q.1 := hq'.1 i hc
    exact h1.trans h2
  · intro c₁ c₂ r₁ r₂ p q hr hp hq
    have hp' := (Finset.mem_filter.mp hp).2.2
    have hq' := (Finset.mem_filter.mp hq).2.2
    have hlt : r₁.1 < ky := by omega
    let j : Fin ky := ⟨r₁.1, hlt⟩
    have h1 : p.2 < hy j := hp'.2 j le_rfl
    have h2 : hy j < q.2 := hq'.1 j hr
    exact h1.trans h2
  · intro c
    dsimp only [lowCol]
    split_ifs with h
    · refine ⟨(Finset.mem_filter.mp (Finset.min'_mem (nonemptyRows c) h)).2, ?_⟩
      intro r hr
      by_contra hne
      have hrne : (cells c r).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
      have hrmem : r ∈ nonemptyRows c := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrne⟩
      have hle : (nonemptyRows c).min' h ≤ r := Finset.min'_le _ r hrmem
      exact not_lt_of_ge hle hr
    · intro r
      by_contra hne
      have hrne : (cells c r).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
      exact h ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrne⟩⟩
  · intro c
    dsimp only [highCol]
    split_ifs with h
    · refine ⟨(Finset.mem_filter.mp (Finset.max'_mem (nonemptyRows c) h)).2, ?_⟩
      intro r hr
      by_contra hne
      have hrne : (cells c r).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
      have hrmem : r ∈ nonemptyRows c := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrne⟩
      have hle : r ≤ (nonemptyRows c).max' h := Finset.le_max' _ r hrmem
      exact not_lt_of_ge hle hr
    · intro r
      by_contra hne
      have hrne : (cells c r).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
      exact h ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrne⟩⟩

/-- `ofAxisLines` has exactly `kx + ky` dividing lines and covers every point of `P`. -/
theorem ofAxisLines_allPoints (P : Finset Point2D) {kx ky : ℕ}
    (vx : Fin kx → ℝ) (hy : Fin ky → ℝ)
    (hvx : StrictMono vx) (hhy : StrictMono hy)
    (hoffX : ∀ p ∈ P, ∀ i : Fin kx, p.1 ≠ vx i)
    (hoffY : ∀ p ∈ P, ∀ j : Fin ky, p.2 ≠ hy j) :
    (ofAxisLines P vx hy hvx hhy hoffX hoffY).numLines = kx + ky ∧
    (ofAxisLines P vx hy hvx hhy hoffX hoffY).allPoints = P := by
  classical
  refine ⟨by simp [ofAxisLines, numLines], ?_⟩
  ext p
  rw [mem_allPoints]
  constructor
  · rintro ⟨c, r, hp⟩
    exact (Finset.mem_filter.mp hp).1
  · intro hp
    have findSlot : ∀ {m : ℕ} (v : Fin m → ℝ), StrictMono v → (x : ℝ) →
        (∀ i : Fin m, x ≠ v i) →
        ∃ s : Fin (m + 1), (∀ i : Fin m, i.1 < s.1 → v i < x) ∧
          (∀ i : Fin m, s.1 ≤ i.1 → x < v i) := by
      intro m v hv x hx
      let S : Finset (Fin m) := Finset.univ.filter (fun i ↦ v i < x)
      refine ⟨⟨S.card, Nat.lt_succ_of_le (by simpa [Fintype.card_fin] using Finset.card_le_univ S)⟩,
        ?_, ?_⟩
      · intro i hi
        change i.1 < S.card at hi
        by_contra hle
        have hlt : x < v i := lt_of_le_of_ne (not_lt.mp hle) (hx i)
        have hsub : S ⊆ Finset.univ.filter (fun j : Fin m ↦ j.1 < i.1) := by
          intro j hj
          have hjv : v j < x := (Finset.mem_filter.mp hj).2
          have hjlt : j < i := hv.lt_iff_lt.mp (hjv.trans hlt)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjlt⟩
        have hcard : S.card ≤ i.1 := by
          calc S.card ≤ (Finset.univ.filter (fun j : Fin m ↦ j.1 < i.1)).card :=
                Finset.card_le_card hsub
            _ = i.1 := by
                have hbij : (Finset.univ.filter (fun j : Fin m ↦ j.1 < i.1)).card =
                    (Finset.range i.1).card := by
                  refine Finset.card_bij (fun j _ ↦ j.1) ?_ ?_ ?_
                  · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
                  · intro j₁ _ j₂ _ h; exact Fin.ext h
                  · intro k hk
                    have hkm : k < m := lt_trans (Finset.mem_range.mp hk) i.2
                    exact ⟨⟨k, hkm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                      Finset.mem_range.mp hk⟩, rfl⟩
                rw [hbij, Finset.card_range]
        omega
      · intro i hi
        change S.card ≤ i.1 at hi
        by_contra hle
        have hlt : v i < x := lt_of_le_of_ne (not_lt.mp hle) (hx i).symm
        have hsub : Finset.univ.filter (fun j : Fin m ↦ j.1 ≤ i.1) ⊆ S := by
          intro j hj
          have hjle : j ≤ i := (Finset.mem_filter.mp hj).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, (hv.monotone hjle).trans_lt hlt⟩
        have hcard : i.1 + 1 ≤ S.card := by
          calc i.1 + 1 = (Finset.range (i.1 + 1)).card := (Finset.card_range _).symm
            _ = (Finset.univ.filter (fun j : Fin m ↦ j.1 ≤ i.1)).card := by
                refine (Finset.card_bij (fun j _ ↦ j.1) ?_ ?_ ?_).symm
                · intro j hj
                  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2)
                · intro j₁ _ j₂ _ h; exact Fin.ext h
                · intro k hk
                  have hkle : k ≤ i.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
                  exact ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkle⟩, rfl⟩
            _ ≤ S.card := Finset.card_le_card hsub
        omega
    obtain ⟨c, hc1, hc2⟩ := findSlot vx hvx p.1 (hoffX p hp)
    obtain ⟨r, hr1, hr2⟩ := findSlot hy hhy p.2 (hoffY p hp)
    exact ⟨c, r, Finset.mem_filter.mpr ⟨hp, ⟨hc1, hc2⟩, ⟨hr1, hr2⟩⟩⟩

end GridPartition

/-! ### Minimal-point walk (`lem:gridmin`, `main.tex:257-274`) -/

/-- Recursive top-left to bottom-right grid walk for Lemma 10 (`lem:gridmin`), structurally
decreasing on the Manhattan distance `r + (C - 1 - c)` to the bottom-right corner. -/
def gridMinWalkAux (G : GridPartition) :
    (fuel : ℕ) → (c : Fin G.numCols) → (r : Fin G.numRows) →
    r.1 + (G.numCols - 1 - c.1) = fuel →
    TimeM ℕ (List (Fin G.numCols × Fin G.numRows))
  | 0, c, r, _ => do
    TimeM.tick 1
    pure [(c, r)]
  | fuel + 1, c, r, hfuel => do
    let low ← G.lowestNonemptyM c
    let hasBelow : Bool :=
      match low with
      | some r₀ => decide (r₀.1 < r.1)
      | none => false
    if hdown : (hasBelow = true ∨ c.1 + 1 = G.numCols) ∧ 0 < r.1 then
      let _ ← G.stepDownM c r hdown.2
      TimeM.tick 1
      let rest ← gridMinWalkAux G fuel c ⟨r.1 - 1, by omega⟩ (by dsimp only; omega)
      pure ((c, r) :: rest)
    else
      if hc : c.1 + 1 < G.numCols then
        let _ ← G.stepRightM c r hc
        TimeM.tick 1
        let rest ← gridMinWalkAux G fuel ⟨c.1 + 1, hc⟩ r (by dsimp only; omega)
        pure ((c, r) :: rest)
      else
        TimeM.tick 1
        pure [(c, r)]

/-- Top-level grid walk of Lemma 10 (`lem:gridmin`) starting at the top-left cell
`(0, numRows - 1)`. -/
def gridMinWalkM (G : GridPartition) : TimeM ℕ (List (Fin G.numCols × Fin G.numRows)) :=
  gridMinWalkAux G G.numLines ⟨0, G.hCols⟩ ⟨G.numRows - 1, Nat.sub_lt G.hRows Nat.one_pos⟩ (by
    simp only [GridPartition.numLines]
    omega)

private theorem gridMinWalkAux_length_and_time (G : GridPartition) :
    ∀ (fuel : ℕ) (c : Fin G.numCols) (r : Fin G.numRows)
      (hfuel : r.1 + (G.numCols - 1 - c.1) = fuel),
      (gridMinWalkAux G fuel c r hfuel).ret.length = fuel + 1 ∧
      (gridMinWalkAux G fuel c r hfuel).time ≤ 3 * (fuel + 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro c r hfuel
    simp [gridMinWalkAux]
  | succ fuel ih =>
    intro c r hfuel
    unfold gridMinWalkAux
    simp only [TimeM.ret_bind, TimeM.time_bind]
    have hlow_ret : (G.lowestNonemptyM c).ret = G.lowestCol c := by
      simp [GridPartition.lowestNonemptyM]
    have hlow_time : (G.lowestNonemptyM c).time = 1 := by
      simp [GridPartition.lowestNonemptyM]
    split_ifs with hdown hc
    · obtain ⟨hlen, htime⟩ := ih c ⟨r.1 - 1, by omega⟩ (by dsimp only; omega)
      simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.ret_pure, TimeM.time_pure,
        TimeM.time_tick, GridPartition.stepDownM, List.length_cons, add_zero]
      exact ⟨by omega, by omega⟩
    · obtain ⟨hlen, htime⟩ := ih ⟨c.1 + 1, hc⟩ r (by dsimp only; omega)
      simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.ret_pure, TimeM.time_pure,
        TimeM.time_tick, GridPartition.stepRightM, List.length_cons, add_zero]
      exact ⟨by omega, by omega⟩
    · exfalso
      have hlast : c.1 + 1 = G.numCols := by omega
      have hrpos : 0 < r.1 := by omega
      exact hdown ⟨Or.inr hlast, hrpos⟩

private theorem gridMinWalkAux_cover (G : GridPartition) :
    ∀ (fuel : ℕ) (c : Fin G.numCols) (r : Fin G.numRows)
      (hfuel : r.1 + (G.numCols - 1 - c.1) = fuel)
      (c' : Fin G.numCols) (r' : Fin G.numRows),
      c ≤ c' → r' ≤ r →
      (c', r') ∈ (gridMinWalkAux G fuel c r hfuel).ret ∨
      G.cellPoints c' r' = ∅ ∨
      ∃ c₀ r₀, c ≤ c₀ ∧ c₀ < c' ∧ r₀ < r' ∧ (G.cellPoints c₀ r₀).Nonempty := by
  intro fuel
  induction fuel with
  | zero =>
    intro c r hfuel c' r' hcc' hr'r
    left
    have hc_eq : c' = c := Fin.ext (by omega)
    have hr_eq : r' = r := Fin.ext (by omega)
    subst hc_eq hr_eq
    simp [gridMinWalkAux]
  | succ fuel ih =>
    intro c r hfuel c' r' hcc' hr'r
    by_cases hself : (c', r') = (c, r)
    · left
      rcases Prod.mk.inj hself with ⟨rfl, rfl⟩
      unfold gridMinWalkAux
      simp only [TimeM.ret_bind]
      split_ifs
      · simp [GridPartition.stepDownM]
      · simp [GridPartition.stepRightM]
      · simp
    · unfold gridMinWalkAux
      simp only [TimeM.ret_bind]
      have hlow_ret : (G.lowestNonemptyM c).ret = G.lowestCol c := by
        simp [GridPartition.lowestNonemptyM]
      split_ifs with hdown hc
      · rw [hlow_ret] at hdown
        by_cases hrlt : r'.1 < r.1
        · have hle' : r' ≤ ⟨r.1 - 1, by omega⟩ := by
            change r'.1 ≤ r.1 - 1
            omega
          rcases ih c ⟨r.1 - 1, by omega⟩ (by dsimp only; omega) c' r' hcc' hle' with
            hmem | hemp | hdom
          · left
            simp only [TimeM.ret_bind, TimeM.ret_pure, GridPartition.stepDownM, List.mem_cons]
            exact Or.inr hmem
          · exact Or.inr (Or.inl hemp)
          · exact Or.inr (Or.inr hdom)
        · have hreq : r' = r := Fin.ext (le_antisymm hr'r (not_lt.mp hrlt))
          have hclt : c < c' := lt_of_le_of_ne hcc' (fun heq ↦ hself (Prod.ext heq.symm hreq))
          have hcnotlast : c.1 + 1 ≠ G.numCols := by omega
          have hbelow : (match G.lowestCol c with
              | some r₀ => decide (r₀.1 < r.1)
              | none => false) = true := by
            rcases hdown.1 with hb | hlast
            · exact hb
            · exact absurd hlast hcnotlast
          have hspec := G.lowestCol_spec c
          cases hlow : G.lowestCol c with
          | none => simp [hlow] at hbelow
          | some r₀ =>
            rw [hlow] at hspec hbelow
            have hr₀lt : r₀ < r' := by
              rw [hreq]
              exact of_decide_eq_true hbelow
            exact Or.inr (Or.inr ⟨c, r₀, le_rfl, hclt, hr₀lt, hspec.1⟩)
      · rw [hlow_ret] at hdown
        by_cases hceq : c' = c
        · subst c'
          have hrlt : r' < r := lt_of_le_of_ne hr'r (fun heq ↦ hself (Prod.ext rfl heq))
          have hrpos : 0 < r.1 := by have : r'.1 < r.1 := hrlt; omega
          right; left
          have hnotbelow : (match G.lowestCol c with
              | some r₀ => decide (r₀.1 < r.1)
              | none => false) = false := by
            have h1 : ¬ ((match G.lowestCol c with
                | some r₀ => decide (r₀.1 < r.1)
                | none => false) = true) := fun h ↦
              hdown ⟨Or.inl h, hrpos⟩
            cases hval : (match G.lowestCol c with
                | some r₀ => decide (r₀.1 < r.1)
                | none => false) <;> simp_all
          have hspec := G.lowestCol_spec c
          cases hlow : G.lowestCol c with
          | none =>
            rw [hlow] at hspec
            exact hspec r'
          | some r₀ =>
            rw [hlow] at hspec hnotbelow
            have hrle : r.1 ≤ r₀.1 := by
              have : ¬ (r₀.1 < r.1) := by simpa using hnotbelow
              omega
            exact hspec.2 r' (lt_of_lt_of_le hrlt hrle)
        · have hcle' : ⟨c.1 + 1, hc⟩ ≤ c' := by
            have hne : c.1 ≠ c'.1 := fun h ↦ hceq (Fin.ext h.symm)
            change c.1 + 1 ≤ c'.1
            have : c.1 ≤ c'.1 := hcc'
            omega
          rcases ih ⟨c.1 + 1, hc⟩ r (by dsimp only; omega) c' r' hcle' hr'r with
            hmem | hemp | hdom
          · left
            simp only [TimeM.ret_bind, TimeM.ret_pure, GridPartition.stepRightM, List.mem_cons]
            exact Or.inr hmem
          · exact Or.inr (Or.inl hemp)
          · rcases hdom with ⟨c₀, r₀, hc₀, hc₀', hr₀', hne⟩
            have hc_le_c₀ : c ≤ c₀ := le_trans (by change c.1 ≤ c.1 + 1; omega) hc₀
            exact Or.inr (Or.inr ⟨c₀, r₀, hc_le_c₀, hc₀', hr₀', hne⟩)
      · exfalso
        have hlast : c.1 + 1 = G.numCols := by omega
        have hrpos : 0 < r.1 := by omega
        exact hdown ⟨Or.inr hlast, hrpos⟩

/-- **Lemma 10 (`lem:gridmin`, `main.tex:257-274`)**:
Given a grid partition of a finite point set by `k = G.numLines` axis-parallel lines,
`gridMinWalkM G` runs in `≤ 3 * (k + 1)` ticks (`O(k)` time), identifies a path of exactly
`k + 1` grid cells (`O(k)` cells), and every minimal point of `G.allPoints` belongs to at least
one cell in the returned path. -/
theorem lem_gridmin (G : GridPartition) :
    (gridMinWalkM G).ret.length = G.numLines + 1 ∧
    (gridMinWalkM G).time ≤ 3 * (G.numLines + 1) ∧
    ∀ p, IsMinimal (G.allPoints : Set Point2D) p →
      ∃ cell ∈ (gridMinWalkM G).ret, p ∈ G.cellPoints cell.1 cell.2 := by
  have hlt := gridMinWalkAux_length_and_time G G.numLines ⟨0, G.hCols⟩
    ⟨G.numRows - 1, Nat.sub_lt G.hRows Nat.one_pos⟩ (by simp only [GridPartition.numLines]; omega)
  refine ⟨hlt.1, hlt.2, ?_⟩
  intro p hp
  have hp_all : p ∈ G.allPoints := hp.1
  obtain ⟨c', r', hpc'r'⟩ := GridPartition.mem_allPoints.mp hp_all
  have hcov := gridMinWalkAux_cover G G.numLines ⟨0, G.hCols⟩
    ⟨G.numRows - 1, Nat.sub_lt G.hRows Nat.one_pos⟩
    (by simp only [GridPartition.numLines]; omega)
    c' r' (by change 0 ≤ c'.1; omega) (by change r'.1 ≤ G.numRows - 1; omega)
  rcases hcov with hmem | hemp | ⟨c₀, r₀, _, hc₀, hr₀, ⟨q, hq⟩⟩
  · exact ⟨(c', r'), hmem, hpc'r'⟩
  · exfalso
    rw [hemp] at hpc'r'
    exact Finset.notMem_empty p hpc'r'
  · exfalso
    have hq_all : q ∈ G.allPoints := GridPartition.mem_allPoints.mpr ⟨c₀, r₀, hq⟩
    have hqx : q.1 < p.1 := G.x_mono hc₀ hq hpc'r'
    have hqy : q.2 < p.2 := G.y_mono hr₀ hq hpc'r'
    have hqp : q = p := hp.2 q hq_all hqx.le hqy.le
    rw [hqp] at hqx
    exact lt_irrefl p.1 hqx

/-! ### Dual maximal-point walk (`main.tex:276`) -/

/-- Symmetric bottom-right to top-left grid walk for maximal points (`main.tex:276`), structurally
decreasing on `(numRows - 1 - r) + c`. -/
def gridMaxWalkAux (G : GridPartition) :
    (fuel : ℕ) → (c : Fin G.numCols) → (r : Fin G.numRows) →
    (G.numRows - 1 - r.1) + c.1 = fuel →
    TimeM ℕ (List (Fin G.numCols × Fin G.numRows))
  | 0, c, r, _ => do
    TimeM.tick 1
    pure [(c, r)]
  | fuel + 1, c, r, hfuel => do
    let high ← G.highestNonemptyM c
    let hasAbove : Bool :=
      match high with
      | some r₀ => decide (r.1 < r₀.1)
      | none => false
    if hup : (hasAbove = true ∨ c.1 = 0) ∧ r.1 + 1 < G.numRows then
      let _ ← G.stepUpM c r hup.2
      TimeM.tick 1
      let rest ← gridMaxWalkAux G fuel c ⟨r.1 + 1, hup.2⟩ (by dsimp only; omega)
      pure ((c, r) :: rest)
    else
      if hcpos : 0 < c.1 then
        let _ ← G.stepLeftM c r hcpos
        TimeM.tick 1
        let rest ← gridMaxWalkAux G fuel ⟨c.1 - 1, by omega⟩ r (by dsimp only; omega)
        pure ((c, r) :: rest)
      else
        TimeM.tick 1
        pure [(c, r)]

/-- Top-level grid walk for maximal points starting at the bottom-right cell `(numCols - 1, 0)`. -/
def gridMaxWalkM (G : GridPartition) : TimeM ℕ (List (Fin G.numCols × Fin G.numRows)) :=
  gridMaxWalkAux G G.numLines ⟨G.numCols - 1, Nat.sub_lt G.hCols Nat.one_pos⟩ ⟨0, G.hRows⟩ (by
    simp only [GridPartition.numLines]
    omega)

private theorem gridMaxWalkAux_length_and_time (G : GridPartition) :
    ∀ (fuel : ℕ) (c : Fin G.numCols) (r : Fin G.numRows)
      (hfuel : (G.numRows - 1 - r.1) + c.1 = fuel),
      (gridMaxWalkAux G fuel c r hfuel).ret.length = fuel + 1 ∧
      (gridMaxWalkAux G fuel c r hfuel).time ≤ 3 * (fuel + 1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro c r hfuel
    simp [gridMaxWalkAux]
  | succ fuel ih =>
    intro c r hfuel
    unfold gridMaxWalkAux
    simp only [TimeM.ret_bind, TimeM.time_bind]
    have hhi_ret : (G.highestNonemptyM c).ret = G.highestCol c := by
      simp [GridPartition.highestNonemptyM]
    have hhi_time : (G.highestNonemptyM c).time = 1 := by
      simp [GridPartition.highestNonemptyM]
    split_ifs with hup hcpos
    · obtain ⟨hlen, htime⟩ := ih c ⟨r.1 + 1, hup.2⟩ (by dsimp only; omega)
      simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.ret_pure, TimeM.time_pure,
        TimeM.time_tick, GridPartition.stepUpM, List.length_cons, add_zero]
      exact ⟨by omega, by omega⟩
    · obtain ⟨hlen, htime⟩ := ih ⟨c.1 - 1, by omega⟩ r (by dsimp only; omega)
      simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.ret_pure, TimeM.time_pure,
        TimeM.time_tick, GridPartition.stepLeftM, List.length_cons, add_zero]
      exact ⟨by omega, by omega⟩
    · exfalso
      have hc0 : c.1 = 0 := by omega
      have hrup : r.1 + 1 < G.numRows := by omega
      exact hup ⟨Or.inr hc0, hrup⟩

private theorem gridMaxWalkAux_cover (G : GridPartition) :
    ∀ (fuel : ℕ) (c : Fin G.numCols) (r : Fin G.numRows)
      (hfuel : (G.numRows - 1 - r.1) + c.1 = fuel)
      (c' : Fin G.numCols) (r' : Fin G.numRows),
      c' ≤ c → r ≤ r' →
      (c', r') ∈ (gridMaxWalkAux G fuel c r hfuel).ret ∨
      G.cellPoints c' r' = ∅ ∨
      ∃ c₀ r₀, c₀ ≤ c ∧ c' < c₀ ∧ r' < r₀ ∧ (G.cellPoints c₀ r₀).Nonempty := by
  intro fuel
  induction fuel with
  | zero =>
    intro c r hfuel c' r' hc'c hrr'
    left
    have hc_eq : c' = c := Fin.ext (by omega)
    have hr_eq : r' = r := Fin.ext (by omega)
    subst hc_eq hr_eq
    simp [gridMaxWalkAux]
  | succ fuel ih =>
    intro c r hfuel c' r' hc'c hrr'
    by_cases hself : (c', r') = (c, r)
    · left
      rcases Prod.mk.inj hself with ⟨rfl, rfl⟩
      unfold gridMaxWalkAux
      simp only [TimeM.ret_bind]
      split_ifs
      · simp [GridPartition.stepUpM]
      · simp [GridPartition.stepLeftM]
      · simp
    · unfold gridMaxWalkAux
      simp only [TimeM.ret_bind]
      have hhi_ret : (G.highestNonemptyM c).ret = G.highestCol c := by
        simp [GridPartition.highestNonemptyM]
      split_ifs with hup hcpos
      · rw [hhi_ret] at hup
        by_cases hrgt : r.1 < r'.1
        · have hle' : ⟨r.1 + 1, hup.2⟩ ≤ r' := by
            change r.1 + 1 ≤ r'.1
            omega
          rcases ih c ⟨r.1 + 1, hup.2⟩ (by dsimp only; omega) c' r' hc'c hle' with
            hmem | hemp | hdom
          · left
            simp only [TimeM.ret_bind, TimeM.ret_pure, GridPartition.stepUpM, List.mem_cons]
            exact Or.inr hmem
          · exact Or.inr (Or.inl hemp)
          · exact Or.inr (Or.inr hdom)
        · have hreq : r' = r := Fin.ext (le_antisymm (not_lt.mp hrgt) hrr')
          have hclt : c' < c := lt_of_le_of_ne hc'c (fun heq ↦ hself (Prod.ext heq hreq))
          have hcnot0 : c.1 ≠ 0 := by omega
          have habove : (match G.highestCol c with
              | some r₀ => decide (r.1 < r₀.1)
              | none => false) = true := by
            rcases hup.1 with ha | hc0
            · exact ha
            · exact absurd hc0 hcnot0
          have hspec := G.highestCol_spec c
          cases hhi : G.highestCol c with
          | none => simp [hhi] at habove
          | some r₀ =>
            rw [hhi] at hspec habove
            have hr₀gt : r' < r₀ := by
              rw [hreq]
              exact of_decide_eq_true habove
            exact Or.inr (Or.inr ⟨c, r₀, le_rfl, hclt, hr₀gt, hspec.1⟩)
      · rw [hhi_ret] at hup
        by_cases hceq : c' = c
        · subst c'
          have hrgt : r < r' := lt_of_le_of_ne hrr' (fun heq ↦ hself (Prod.ext rfl heq.symm))
          have hrup : r.1 + 1 < G.numRows := by have : r.1 < r'.1 := hrgt; omega
          right; left
          have hnotabove : (match G.highestCol c with
              | some r₀ => decide (r.1 < r₀.1)
              | none => false) = false := by
            have h1 : ¬ ((match G.highestCol c with
                | some r₀ => decide (r.1 < r₀.1)
                | none => false) = true) := fun h ↦
              hup ⟨Or.inl h, hrup⟩
            cases hval : (match G.highestCol c with
                | some r₀ => decide (r.1 < r₀.1)
                | none => false) <;> simp_all
          have hspec := G.highestCol_spec c
          cases hhi : G.highestCol c with
          | none =>
            rw [hhi] at hspec
            exact hspec r'
          | some r₀ =>
            rw [hhi] at hspec hnotabove
            have hrle : r₀.1 ≤ r.1 := by
              have : ¬ (r.1 < r₀.1) := by simpa using hnotabove
              omega
            exact hspec.2 r' (lt_of_le_of_lt hrle hrgt)
        · have hcle' : c' ≤ ⟨c.1 - 1, by omega⟩ := by
            have hne : c'.1 ≠ c.1 := fun h ↦ hceq (Fin.ext h)
            change c'.1 ≤ c.1 - 1
            have : c'.1 ≤ c.1 := hc'c
            omega
          rcases ih ⟨c.1 - 1, by omega⟩ r (by dsimp only; omega) c' r' hcle' hrr' with
            hmem | hemp | hdom
          · left
            simp only [TimeM.ret_bind, TimeM.ret_pure, GridPartition.stepLeftM, List.mem_cons]
            exact Or.inr hmem
          · exact Or.inr (Or.inl hemp)
          · rcases hdom with ⟨c₀, r₀, hc₀, hc'₀, hr'₀, hne⟩
            have hc₀_le : c₀ ≤ c := le_trans hc₀ (by change c.1 - 1 ≤ c.1; omega)
            exact Or.inr (Or.inr ⟨c₀, r₀, hc₀_le, hc'₀, hr'₀, hne⟩)
      · exfalso
        have hc0 : c.1 = 0 := by omega
        have hrup : r.1 + 1 < G.numRows := by omega
        exact hup ⟨Or.inr hc0, hrup⟩

/-- **Dual of Lemma 10 (`main.tex:276`)**:
`gridMaxWalkM G` runs in `≤ 3 * (k + 1)` ticks (`O(k)` time), selects `k + 1` grid cells, and
every maximal point of `G.allPoints` belongs to at least one cell in the returned path. -/
theorem lem_gridmax (G : GridPartition) :
    (gridMaxWalkM G).ret.length = G.numLines + 1 ∧
    (gridMaxWalkM G).time ≤ 3 * (G.numLines + 1) ∧
    ∀ p, IsMaximal (G.allPoints : Set Point2D) p →
      ∃ cell ∈ (gridMaxWalkM G).ret, p ∈ G.cellPoints cell.1 cell.2 := by
  have hlt := gridMaxWalkAux_length_and_time G G.numLines
    ⟨G.numCols - 1, Nat.sub_lt G.hCols Nat.one_pos⟩ ⟨0, G.hRows⟩
    (by simp only [GridPartition.numLines]; omega)
  refine ⟨hlt.1, hlt.2, ?_⟩
  intro p hp
  have hp_all : p ∈ G.allPoints := hp.1
  obtain ⟨c', r', hpc'r'⟩ := GridPartition.mem_allPoints.mp hp_all
  have hcov := gridMaxWalkAux_cover G G.numLines
    ⟨G.numCols - 1, Nat.sub_lt G.hCols Nat.one_pos⟩ ⟨0, G.hRows⟩
    (by simp only [GridPartition.numLines]; omega)
    c' r' (by change c'.1 ≤ G.numCols - 1; omega) (by change 0 ≤ r'.1; omega)
  rcases hcov with hmem | hemp | ⟨c₀, r₀, _, hc₀, hr₀, ⟨q, hq⟩⟩
  · exact ⟨(c', r'), hmem, hpc'r'⟩
  · exfalso
    rw [hemp] at hpc'r'
    exact Finset.notMem_empty p hpc'r'
  · exfalso
    have hq_all : q ∈ G.allPoints := GridPartition.mem_allPoints.mpr ⟨c₀, r₀, hq⟩
    have hqx : p.1 < q.1 := G.x_mono hc₀ hpc'r' hq
    have hqy : p.2 < q.2 := G.y_mono hr₀ hpc'r' hq
    have hqp : q = p := hp.2 q hq_all hqx.le hqy.le
    rw [hqp] at hqx
    exact lt_irrefl p.1 hqx

end Papers.arxiv_2007_08123
