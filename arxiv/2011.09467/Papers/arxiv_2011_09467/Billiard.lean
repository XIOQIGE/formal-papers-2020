module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zaijong Hwang, Christoph A. Marx, Joseph Seaward, Svetlana Jitomirskaya, and Maxim Olshanii,
"Growth of the Wang-Casati-Prosen counter in an integrable billiard", arXiv:2011.09467 (v4),
https://arxiv.org/abs/2011.09467, published in SciPost Phys. 14, 017 (2023),
https://doi.org/10.21468/SciPostPhys.14.2.017. Original paper copyright (c) 2020 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2011_09467.BilliardCounter

/-!
# Unfolded `45° : 45° : 90°` Billiard Correspondence and Physical Counter Unboundedness

This module formalizes the strip-concatenation correspondence from Section 4 and the physical
Wang–Casati–Prosen billiard counter consequences in Section 8 of Hwang, Marx, Seaward,
Jitomirskaya, and Olshanii (`arXiv:2011.09467v4`), connecting both `geomBilliardEvents` and
`unfoldedBilliardEvents` to `counterSum`.

## Main declarations

- `unfoldedStripEvents`, `vertCEventTime`, `strictMono_vertCEventTime`, `unfoldedPrefixEvents`,
  `unfoldedBilliardEvents`, `prevObsProd`, `stripCEventCount`, `strictMono_stripCEventCount`,
  `isVertCEvent`, `isVertCEvent_eq_true_iff`, `isVertCEvent_eq_false_iff`,
  `firstVertCEventTime_isVertCEvent_eq`: vertical `C`-crossing offsets and indicators along
  `45° : 45° : 90°` unfolded trajectories.
- `hasInfCEvents_geomBilliardEvents`, `cIntervalCounter_succ_geomBilliardEvents`,
  `firstCEventTime_firstVertCEventTime_geom_eq`, `vertCounter_geom_eq_neg_counterSum`,
  `natAbs_wcpCounter_geom_vertCEventTime_eq`, `unbounded_wcpCounter_geom_of_unbounded_counterSum`,
  `limsup_wcpCounter_geom_of_limsup_counterSum`, `exists_angle_full_measure_limsup_wcpCounter`:
  complete bridge from `geomBilliardEvents` to `counterSum` and full-measure unboundedness of `K_i`
  on non-singular geometric trajectories.
- `hasInfCEvents_unfoldedBilliardEvents`, `cIntervalCounter_succ_unfoldedBilliardEvents`,
  `firstCEventTime_firstVertCEventTime_unfolded_eq`, `vertCounter_unfolded_eq_neg_counterSum`,
  `altWcpCounter_vertCEventTime_eq_neg_counterSum`, `natAbs_wcpCounter_vertCEventTime_eq`,
  `eight_le_natAbs_wcpCounter_sigmaFixed_28`, `sixteen_le_natAbs_wcpCounter_sigmaFixed_55688`,
  `twenty_four_le_natAbs_wcpCounter_sigmaFixed_695991252`, `limsup_wcpCounter_sigmaFixed_zero`:
  symbolic right-limit correspondence covering `x₀ = 0` and Section 8 growth bounds at
  `j = 28, 55688, 695991252`.

## Source correspondence

- `Hwang_counter_to_arXiv_V12.tex` (`arXiv:2011.09467v4`), Section 4 (lines 513–623) and
  Section 8 (Figure 4, lines 1059–1106):
  - Vertical `C`-crossing reduction along `geomBilliardEvents` and `unfoldedBilliardEvents`:
    `unfoldedStripEvents`, `vertCEventTime`, `stripCEventCount`, `isVertCEvent`,
    `firstVertCEventTime_isVertCEvent_eq`, `vertCounter_geom_eq_neg_counterSum`,
    `natAbs_wcpCounter_geom_vertCEventTime_eq`, `vertCounter_unfolded_eq_neg_counterSum`,
    `natAbs_wcpCounter_vertCEventTime_eq`.
  - Unboundedness of `K_i` and Section 8 lower bounds (lines 548–558, 1059–1106):
    `unbounded_wcpCounter_geom_of_unbounded_counterSum`,
    `limsup_wcpCounter_geom_of_limsup_counterSum`, `exists_angle_full_measure_limsup_wcpCounter`,
    `unbounded_wcpCounter_of_unbounded_counterSum`, `limsup_wcpCounter_of_limsup_counterSum`,
    `eight_le_natAbs_wcpCounter_sigmaFixed_28`, `sixteen_le_natAbs_wcpCounter_sigmaFixed_55688`,
    `twenty_four_le_natAbs_wcpCounter_sigmaFixed_695991252`, `limsup_wcpCounter_sigmaFixed_zero`.
-/

@[expose] public section

namespace Papers.arxiv_2011_09467

open Filter MeasureTheory Topology Dynamics
open scoped ENNReal

/-! ### Strip Offsets, Vertical `C`-Crossing Indicator, and `firstVertCEventTime` -/

/-- Symbolic unfolded collision fragment between vertical `C`-line `j` and vertical `C`-line
`j + 1` in the `45° : 45° : 90°` tiling (`0+` right-limit model covering `x₀ = 0`):
`[.R, .C, .L, .C]` when `rotTraj σ x₀ j < σ` and `[.L, .R, .C]` when `σ ≤ rotTraj σ x₀ j`. -/
noncomputable def unfoldedStripEvents (σ x₀ : ℝ) (j : ℕ) : List BilliardEvent :=
  if rotTraj σ x₀ j < σ then [.R, .C, .L, .C] else [.L, .R, .C]

/-- Cumulative collision-index offset `vertCEventTime σ x₀ j` at the `j`-th vertical `C`-crossing
of a `45° : 45° : 90°` trajectory. -/
noncomputable def vertCEventTime (σ x₀ : ℝ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => vertCEventTime σ x₀ j + if rotTraj σ x₀ j < σ then 4 else 3

/-- `vertCEventTime σ x₀` is strictly increasing because every vertical strip contains `3` or `4`
collision events. -/
theorem strictMono_vertCEventTime (σ x₀ : ℝ) : StrictMono (vertCEventTime σ x₀) := by
  refine strictMono_nat_of_lt_succ fun j ↦ ?_
  rw [vertCEventTime]
  split_ifs <;> omega

/-- Prefix list of symbolic unfolded collision events accumulated during the first `j` vertical
`C`-strips. -/
noncomputable def unfoldedPrefixEvents (σ x₀ : ℝ) : ℕ → List BilliardEvent
  | 0 => []
  | j + 1 => unfoldedPrefixEvents σ x₀ j ++ unfoldedStripEvents σ x₀ j

/-- Unfolded symbolic billiard collision sequence `unfoldedBilliardEvents σ x₀ : ℕ → BilliardEvent`
representing the straight-line trajectory in the `45° : 45° : 90°` triangle tiling. -/
noncomputable def unfoldedBilliardEvents (σ x₀ : ℝ) (i : ℕ) : BilliardEvent :=
  ((unfoldedPrefixEvents σ x₀ (i + 1))[i]?).getD .C

/-- Delayed product `1` at `j = 0` and `rotObsProd σ σ x₀ (j - 1)` for `j ≥ 1`. -/
noncomputable def prevObsProd (σ x₀ : ℝ) : ℕ → ℤ
  | 0 => 1
  | j + 1 => rotObsProd σ σ x₀ j

private lemma prevObsProd_succ (σ x₀ : ℝ) (j : ℕ) :
    prevObsProd σ x₀ (j + 1) = prevObsProd σ x₀ j * rotObs σ σ x₀ j := by
  cases j with
  | zero => simp [prevObsProd, rotObsProd_zero]
  | succ j => simp [prevObsProd, rotObsProd_succ]

/-- Cumulative count of `C` collisions across the first `j` vertical strips (`2` per `4`-event
strip and `1` per `3`-event strip). -/
noncomputable def stripCEventCount (σ x₀ : ℝ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => stripCEventCount σ x₀ j + if rotTraj σ x₀ j < σ then 2 else 1

/-- `stripCEventCount σ x₀` is strictly increasing. -/
theorem strictMono_stripCEventCount (σ x₀ : ℝ) : StrictMono (stripCEventCount σ x₀) := by
  refine strictMono_nat_of_lt_succ fun j ↦ ?_
  rw [stripCEventCount]
  split_ifs <;> omega

/-- Indicator returning `true` iff the `m`-th `C`-interval ends at a vertical `C`-crossing. -/
noncomputable def isVertCEvent (σ x₀ : ℝ) (m : ℕ) : Bool :=
  (List.range (m + 1)).any (fun j ↦ stripCEventCount σ x₀ (j + 1) == m + 1)

/-- Characterization `isVertCEvent σ x₀ m = true ↔ ∃ j, stripCEventCount σ x₀ (j + 1) = m + 1`. -/
@[simp]
theorem isVertCEvent_eq_true_iff (σ x₀ : ℝ) (m : ℕ) :
    isVertCEvent σ x₀ m = true ↔ ∃ j : ℕ, stripCEventCount σ x₀ (j + 1) = m + 1 := by
  rw [isVertCEvent, List.any_eq_true]
  simp only [List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨j, _, hj⟩
    exact ⟨j, hj⟩
  · rintro ⟨j, hj⟩
    have hmono : ∀ k : ℕ, k ≤ stripCEventCount σ x₀ k := fun k ↦ by
      induction k with
      | zero => simp [stripCEventCount]
      | succ k ihk =>
        rw [stripCEventCount]
        split_ifs <;> omega
    exact ⟨j, by have := hmono (j + 1); omega, hj⟩

/-- Characterization `isVertCEvent σ x₀ m = false ↔ ¬ ∃ j, stripCEventCount σ x₀ (j + 1) = m + 1`.
-/
@[simp]
theorem isVertCEvent_eq_false_iff (σ x₀ : ℝ) (m : ℕ) :
    isVertCEvent σ x₀ m = false ↔ ¬ ∃ j : ℕ, stripCEventCount σ x₀ (j + 1) = m + 1 := by
  rw [Bool.eq_false_iff, ne_eq, isVertCEvent_eq_true_iff]

private lemma vertCEventCount_succ_true {isVertC : ℕ → Bool} {m : ℕ} (h : isVertC m = true) :
    vertCEventCount isVertC (m + 1) = vertCEventCount isVertC m + 1 := by
  simp [vertCEventCount_def, Finset.range_add_one, Finset.filter_insert, h]

private lemma vertCEventCount_succ_false {isVertC : ℕ → Bool} {m : ℕ} (h : isVertC m = false) :
    vertCEventCount isVertC (m + 1) = vertCEventCount isVertC m := by
  simp [vertCEventCount_def, Finset.range_add_one, Finset.filter_insert, h]

private lemma vertCEventCount_mono (isVertC : ℕ → Bool) : Monotone (vertCEventCount isVertC) := by
  refine monotone_nat_of_le_succ fun m ↦ ?_
  cases h : isVertC m
  · rw [vertCEventCount_succ_false h]
  · rw [vertCEventCount_succ_true h]; omega

private lemma isVertCEvent_stripCEventCount_false {σ x₀ : ℝ} {j : ℕ}
    (hsucc : stripCEventCount σ x₀ (j + 1) = stripCEventCount σ x₀ j + 2) :
    isVertCEvent σ x₀ (stripCEventCount σ x₀ j) = false := by
  rw [isVertCEvent_eq_false_iff]
  rintro ⟨k, hk⟩
  rcases lt_trichotomy k j with hkj | rfl | hkj
  · have hk_le : stripCEventCount σ x₀ (k + 1) ≤ stripCEventCount σ x₀ j :=
      (strictMono_stripCEventCount σ x₀).monotone hkj
    omega
  · omega
  · have hc2_le : stripCEventCount σ x₀ j + 2 ≤ stripCEventCount σ x₀ (k + 1) := by
      rw [← hsucc]
      exact (strictMono_stripCEventCount σ x₀).monotone (by omega)
    omega

private lemma vertCEventCount_stripCEventCount (σ x₀ : ℝ) (j : ℕ) :
    vertCEventCount (isVertCEvent σ x₀) (stripCEventCount σ x₀ j) = j := by
  induction j with
  | zero => simp [vertCEventCount_def, stripCEventCount]
  | succ j ih =>
    set c := stripCEventCount σ x₀ j
    by_cases hlt : rotTraj σ x₀ j < σ
    · have hsucc : stripCEventCount σ x₀ (j + 1) = c + 2 := by
        simp [c, stripCEventCount, hlt]
      have hf := isVertCEvent_stripCEventCount_false hsucc
      have ht : isVertCEvent σ x₀ (c + 1) = true :=
        (isVertCEvent_eq_true_iff σ x₀ (c + 1)).mpr ⟨j, by omega⟩
      rw [hsucc, show c + 2 = (c + 1) + 1 by omega, vertCEventCount_succ_true ht,
        vertCEventCount_succ_false hf, ih]
    · have hsucc : stripCEventCount σ x₀ (j + 1) = c + 1 := by
        simp [c, stripCEventCount, hlt]
      have ht : isVertCEvent σ x₀ c = true :=
        (isVertCEvent_eq_true_iff σ x₀ c).mpr ⟨j, by omega⟩
      rw [hsucc, vertCEventCount_succ_true ht, ih]

/-- First `C`-interval index `m'(j)` for `isVertCEvent σ x₀` equals `stripCEventCount σ x₀ j`. -/
theorem firstVertCEventTime_isVertCEvent_eq (σ x₀ : ℝ) (j : ℕ) :
    firstVertCEventTime (isVertCEvent σ x₀) j = stripCEventCount σ x₀ j := by
  rw [firstVertCEventTime_def]
  refine le_antisymm (Nat.sInf_le (vertCEventCount_stripCEventCount σ x₀ j)) ?_
  refine le_csInf ⟨stripCEventCount σ x₀ j, vertCEventCount_stripCEventCount σ x₀ j⟩ ?_
  intro m hm
  simp only [Set.mem_ofPred_eq] at hm
  cases j with
  | zero => exact Nat.zero_le m
  | succ j =>
    by_contra hlt
    have hm_lt : m < stripCEventCount σ x₀ (j + 1) := Nat.lt_of_not_ge hlt
    set c := stripCEventCount σ x₀ j
    have hle_j : vertCEventCount (isVertCEvent σ x₀) m ≤ j := by
      by_cases hmc : m ≤ c
      · exact (vertCEventCount_mono (isVertCEvent σ x₀) hmc).trans_eq
          (vertCEventCount_stripCEventCount σ x₀ j)
      · have hc_lt_m : c < m := Nat.lt_of_not_ge hmc
        have hlt_rot : rotTraj σ x₀ j < σ := by
          by_contra hge
          have hsucc : stripCEventCount σ x₀ (j + 1) = c + 1 := by
            simp [c, stripCEventCount, hge]
          omega
        have hsucc : stripCEventCount σ x₀ (j + 1) = c + 2 := by
          simp [c, stripCEventCount, hlt_rot]
        have hm_eq : m = c + 1 := by omega
        have hf := isVertCEvent_stripCEventCount_false hsucc
        rw [hm_eq, vertCEventCount_succ_false hf, vertCEventCount_stripCEventCount σ x₀ j]
    omega

/-! ### Generic Strip-Concatenation Correspondence -/

private lemma strip_length_eq {σ x₀ : ℝ} {strip : ℕ → List BilliardEvent}
    (hstrip : ∀ j : ℕ,
      (rotTraj σ x₀ j < σ → strip j = [.R, .C, .L, .C] ∨ strip j = [.L, .C, .R, .C]) ∧
      (σ ≤ rotTraj σ x₀ j → strip j = [.L, .R, .C] ∨ strip j = [.R, .L, .C])) (j : ℕ) :
    (strip j).length = if rotTraj σ x₀ j < σ then 4 else 3 := by
  by_cases hlt : rotTraj σ x₀ j < σ
  · simp only [hlt, ↓reduceIte]
    rcases (hstrip j).1 hlt with h | h <;> simp [h]
  · simp only [hlt, ↓reduceIte]
    rcases (hstrip j).2 (not_lt.mp hlt) with h | h <;> simp [h]

private lemma length_pref_eq_of_strip {σ x₀ : ℝ} {strip pref : ℕ → List BilliardEvent}
    (hpref0 : pref 0 = []) (hpref_succ : ∀ j, pref (j + 1) = pref j ++ strip j)
    (hstrip : ∀ j : ℕ,
      (rotTraj σ x₀ j < σ → strip j = [.R, .C, .L, .C] ∨ strip j = [.L, .C, .R, .C]) ∧
      (σ ≤ rotTraj σ x₀ j → strip j = [.L, .R, .C] ∨ strip j = [.R, .L, .C])) (j : ℕ) :
    (pref j).length = vertCEventTime σ x₀ j := by
  induction j with
  | zero => simp [hpref0, vertCEventTime]
  | succ j ih =>
    rw [hpref_succ, List.length_append, ih, strip_length_eq hstrip j, vertCEventTime]

private lemma getElem?_pref_of_lt {σ x₀ : ℝ} {strip pref : ℕ → List BilliardEvent}
    (hpref0 : pref 0 = []) (hpref_succ : ∀ j, pref (j + 1) = pref j ++ strip j)
    (hstrip : ∀ j : ℕ,
      (rotTraj σ x₀ j < σ → strip j = [.R, .C, .L, .C] ∨ strip j = [.L, .C, .R, .C]) ∧
      (σ ≤ rotTraj σ x₀ j → strip j = [.L, .R, .C] ∨ strip j = [.R, .L, .C]))
    {m n i : ℕ} (hmn : m ≤ n) (hi : i < vertCEventTime σ x₀ m) :
    (pref n)[i]? = (pref m)[i]? := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction d with
  | zero => simp
  | succ d ihd =>
    have hlen_d : i < (pref (m + d)).length := by
      rw [length_pref_eq_of_strip hpref0 hpref_succ hstrip]
      exact lt_of_lt_of_le hi ((strictMono_vertCEventTime σ x₀).monotone (Nat.le_add_right m d))
    rw [show m + (d + 1) = (m + d) + 1 by omega, hpref_succ, List.getElem?_append_left hlen_d]
    exact ihd

private lemma events_vertCEventTime_add_of_strip {σ x₀ : ℝ} {strip pref : ℕ → List BilliardEvent}
    {events : ℕ → BilliardEvent}
    (hpref0 : pref 0 = []) (hpref_succ : ∀ j, pref (j + 1) = pref j ++ strip j)
    (hevents : ∀ i, events i = ((pref (i + 1))[i]?).getD .C)
    (hstrip : ∀ j : ℕ,
      (rotTraj σ x₀ j < σ → strip j = [.R, .C, .L, .C] ∨ strip j = [.L, .C, .R, .C]) ∧
      (σ ≤ rotTraj σ x₀ j → strip j = [.L, .R, .C] ∨ strip j = [.R, .L, .C]))
    (j r : ℕ) (hr : r < (strip j).length) :
    events (vertCEventTime σ x₀ j + r) = (strip j)[r]'hr := by
  set i := vertCEventTime σ x₀ j + r
  have hlen_strip := strip_length_eq hstrip j
  have hi_lt : i < vertCEventTime σ x₀ (j + 1) := by
    rw [vertCEventTime, ← hlen_strip]
    omega
  have hmono : ∀ m : ℕ, m ≤ vertCEventTime σ x₀ m := fun m ↦ by
    induction m with
    | zero => simp [vertCEventTime]
    | succ m ihm =>
      rw [vertCEventTime]
      split_ifs <;> omega
  have hi_succ : i < vertCEventTime σ x₀ (i + 1) :=
    lt_of_lt_of_le (Nat.lt_succ_self i) (hmono (i + 1))
  have hpref : (pref (i + 1))[i]? = (pref (j + 1))[i]? := by
    rw [← getElem?_pref_of_lt hpref0 hpref_succ hstrip (le_max_right (j + 1) (i + 1)) hi_succ,
      getElem?_pref_of_lt hpref0 hpref_succ hstrip (le_max_left (j + 1) (i + 1)) hi_lt]
  have hlen_pref : (pref j).length ≤ i := by
    rw [length_pref_eq_of_strip hpref0 hpref_succ hstrip]
    exact Nat.le_add_right _ _
  have hopt : ((pref (j + 1))[i]?) = some ((strip j)[r]'hr) := by
    rw [hpref_succ, List.getElem?_append_right hlen_pref,
      List.getElem?_eq_getElem
        (by rw [length_pref_eq_of_strip hpref0 hpref_succ hstrip]; simpa [i] using hr)]
    congr 2
    rw [length_pref_eq_of_strip hpref0 hpref_succ hstrip]
    omega
  rw [hevents, hpref, hopt]
  rfl

private lemma strip_events_unpack {σ x₀ : ℝ} {strip pref : ℕ → List BilliardEvent}
    {events : ℕ → BilliardEvent}
    (hpref0 : pref 0 = []) (hpref_succ : ∀ j, pref (j + 1) = pref j ++ strip j)
    (hevents : ∀ i, events i = ((pref (i + 1))[i]?).getD .C)
    (hstrip : ∀ j : ℕ,
      (rotTraj σ x₀ j < σ → strip j = [.R, .C, .L, .C] ∨ strip j = [.L, .C, .R, .C]) ∧
      (σ ≤ rotTraj σ x₀ j → strip j = [.L, .R, .C] ∨ strip j = [.R, .L, .C])) (j : ℕ) :
    (rotTraj σ x₀ j < σ →
      events (vertCEventTime σ x₀ j) ≠ .C ∧
      events (vertCEventTime σ x₀ j + 1) = .C ∧
      events (vertCEventTime σ x₀ j + 2) ≠ .C ∧
      events (vertCEventTime σ x₀ j + 3) = .C) ∧
    (σ ≤ rotTraj σ x₀ j →
      events (vertCEventTime σ x₀ j) ≠ .C ∧
      events (vertCEventTime σ x₀ j + 1) ≠ .C ∧
      events (vertCEventTime σ x₀ j + 2) = .C) := by
  have hget := events_vertCEventTime_add_of_strip hpref0 hpref_succ hevents hstrip j
  constructor
  · intro hlt
    rcases (hstrip j).1 hlt with h | h <;>
    · have he0 := hget 0 (by simp [h])
      have he1 := hget 1 (by simp [h])
      have he2 := hget 2 (by simp [h])
      have he3 := hget 3 (by simp [h])
      simp [h] at he0 he1 he2 he3
      simp [he0, he1, he2, he3]
  · intro hle
    rcases (hstrip j).2 hle with h | h <;>
    · have he0 := hget 0 (by simp [h])
      have he1 := hget 1 (by simp [h])
      have he2 := hget 2 (by simp [h])
      simp [h] at he0 he1 he2
      simp [he0, he1, he2]

private lemma cEventCount_vertCEventTime_of_strip {σ x₀ : ℝ} {strip pref : ℕ → List BilliardEvent}
    {events : ℕ → BilliardEvent}
    (hpref0 : pref 0 = []) (hpref_succ : ∀ j, pref (j + 1) = pref j ++ strip j)
    (hevents : ∀ i, events i = ((pref (i + 1))[i]?).getD .C)
    (hstrip : ∀ j : ℕ,
      (rotTraj σ x₀ j < σ → strip j = [.R, .C, .L, .C] ∨ strip j = [.L, .C, .R, .C]) ∧
      (σ ≤ rotTraj σ x₀ j → strip j = [.L, .R, .C] ∨ strip j = [.R, .L, .C])) (j : ℕ) :
    cEventCount events (vertCEventTime σ x₀ j) = stripCEventCount σ x₀ j := by
  induction j with
  | zero => simp [vertCEventTime, stripCEventCount]
  | succ j ih =>
    have hunp := strip_events_unpack hpref0 hpref_succ hevents hstrip j
    set i := vertCEventTime σ x₀ j
    by_cases hlt : rotTraj σ x₀ j < σ
    · obtain ⟨he0, he1, he2, he3⟩ := hunp.1 hlt
      simp only [vertCEventTime, stripCEventCount, hlt, ↓reduceIte]
      change cEventCount events (i + 4) = stripCEventCount σ x₀ j + 2
      rw [show i + 4 = (i + 3) + 1 by omega, cEventCount_succ_of_eq_C he3,
        show i + 3 = (i + 2) + 1 by omega, cEventCount_succ_of_ne_C he2,
        show i + 2 = (i + 1) + 1 by omega, cEventCount_succ_of_eq_C he1,
        cEventCount_succ_of_ne_C he0, ih]
    · have hle := not_lt.mp hlt
      obtain ⟨he0, he1, he2⟩ := hunp.2 hle
      simp only [vertCEventTime, stripCEventCount, hlt, ↓reduceIte]
      change cEventCount events (i + 3) = stripCEventCount σ x₀ j + 1
      rw [show i + 3 = (i + 2) + 1 by omega, cEventCount_succ_of_eq_C he2,
        show i + 2 = (i + 1) + 1 by omega, cEventCount_succ_of_ne_C he1,
        cEventCount_succ_of_ne_C he0, ih]

private lemma hasInfCEvents_of_strip {σ x₀ : ℝ} {strip pref : ℕ → List BilliardEvent}
    {events : ℕ → BilliardEvent}
    (hpref0 : pref 0 = []) (hpref_succ : ∀ j, pref (j + 1) = pref j ++ strip j)
    (hevents : ∀ i, events i = ((pref (i + 1))[i]?).getD .C)
    (hstrip : ∀ j : ℕ,
      (rotTraj σ x₀ j < σ → strip j = [.R, .C, .L, .C] ∨ strip j = [.L, .C, .R, .C]) ∧
      (σ ≤ rotTraj σ x₀ j → strip j = [.L, .R, .C] ∨ strip j = [.R, .L, .C]))
    (M : ℕ) :
    ∃ i ≥ M, events i = .C := by
  have hmono : ∀ m : ℕ, m ≤ vertCEventTime σ x₀ m := fun m ↦ by
    induction m with
    | zero => simp [vertCEventTime]
    | succ m ihm =>
      rw [vertCEventTime]
      split_ifs <;> omega
  have hunp := strip_events_unpack hpref0 hpref_succ hevents hstrip M
  by_cases hlt : rotTraj σ x₀ M < σ
  · obtain ⟨_, _, _, he3⟩ := hunp.1 hlt
    exact ⟨vertCEventTime σ x₀ M + 3, (hmono M).trans (Nat.le_add_right _ _), he3⟩
  · obtain ⟨_, _, he2⟩ := hunp.2 (not_lt.mp hlt)
    exact ⟨vertCEventTime σ x₀ M + 2, (hmono M).trans (Nat.le_add_right _ _), he2⟩

private lemma firstCEventTime_stripCEventCount_of_strip {σ x₀ : ℝ}
    {strip pref : ℕ → List BilliardEvent} {events : ℕ → BilliardEvent}
    (hpref0 : pref 0 = []) (hpref_succ : ∀ j, pref (j + 1) = pref j ++ strip j)
    (hevents : ∀ i, events i = ((pref (i + 1))[i]?).getD .C)
    (hstrip : ∀ j : ℕ,
      (rotTraj σ x₀ j < σ → strip j = [.R, .C, .L, .C] ∨ strip j = [.L, .C, .R, .C]) ∧
      (σ ≤ rotTraj σ x₀ j → strip j = [.L, .R, .C] ∨ strip j = [.R, .L, .C])) (j : ℕ) :
    firstCEventTime events (stripCEventCount σ x₀ j) = vertCEventTime σ x₀ j := by
  rw [firstCEventTime_def]
  refine le_antisymm
    (Nat.sInf_le (cEventCount_vertCEventTime_of_strip hpref0 hpref_succ hevents hstrip j)) ?_
  refine le_csInf ⟨vertCEventTime σ x₀ j,
    cEventCount_vertCEventTime_of_strip hpref0 hpref_succ hevents hstrip j⟩ ?_
  intro t ht
  simp only [Set.mem_ofPred_eq] at ht
  cases j with
  | zero => exact Nat.zero_le t
  | succ j =>
    by_contra hlt_t
    have ht_lt : t < vertCEventTime σ x₀ (j + 1) := Nat.lt_of_not_ge hlt_t
    set i := vertCEventTime σ x₀ j
    have hunp := strip_events_unpack hpref0 hpref_succ hevents hstrip j
    have hci : cEventCount events i = stripCEventCount σ x₀ j :=
      cEventCount_vertCEventTime_of_strip hpref0 hpref_succ hevents hstrip j
    have hstrict_lt : cEventCount events t < stripCEventCount σ x₀ (j + 1) := by
      by_cases hti : t ≤ i
      · exact lt_of_le_of_lt ((cEventCount_mono events hti).trans_eq hci)
          (strictMono_stripCEventCount σ x₀ (Nat.lt_succ_self j))
      · have hit : i < t := Nat.lt_of_not_ge hti
        by_cases hlt : rotTraj σ x₀ j < σ
        · obtain ⟨he0, he1, he2, _⟩ := hunp.1 hlt
          have hv : vertCEventTime σ x₀ (j + 1) = i + 4 := by
            simp [i, vertCEventTime, hlt]
          have hc_succ : stripCEventCount σ x₀ (j + 1) = stripCEventCount σ x₀ j + 2 := by
            simp [stripCEventCount, hlt]
          rw [hv] at ht_lt
          rw [hc_succ]
          have hc1 : cEventCount events (i + 1) = stripCEventCount σ x₀ j := by
            rw [cEventCount_succ_of_ne_C he0, hci]
          have hc2 : cEventCount events (i + 2) = stripCEventCount σ x₀ j + 1 := by
            rw [show i + 2 = (i + 1) + 1 by omega, cEventCount_succ_of_eq_C he1, hc1]
          have hc3 : cEventCount events (i + 3) = stripCEventCount σ x₀ j + 1 := by
            rw [show i + 3 = (i + 2) + 1 by omega, cEventCount_succ_of_ne_C he2, hc2]
          rcases (show t = i + 1 ∨ t = i + 2 ∨ t = i + 3 by omega) with rfl | rfl | rfl <;> omega
        · have hle := not_lt.mp hlt
          obtain ⟨he0, he1, _⟩ := hunp.2 hle
          have hv : vertCEventTime σ x₀ (j + 1) = i + 3 := by
            simp [i, vertCEventTime, hlt]
          have hc_succ : stripCEventCount σ x₀ (j + 1) = stripCEventCount σ x₀ j + 1 := by
            simp [stripCEventCount, hlt]
          rw [hv] at ht_lt
          rw [hc_succ]
          have hc1 : cEventCount events (i + 1) = stripCEventCount σ x₀ j := by
            rw [cEventCount_succ_of_ne_C he0, hci]
          have hc2 : cEventCount events (i + 2) = stripCEventCount σ x₀ j := by
            rw [show i + 2 = (i + 1) + 1 by omega, cEventCount_succ_of_ne_C he1, hc1]
          rcases (show t = i + 1 ∨ t = i + 2 by omega) with rfl | rfl <;> omega
    omega

private lemma altWcpCounter_vertCEventTime_of_strip {σ x₀ : ℝ}
    {strip pref : ℕ → List BilliardEvent} {events : ℕ → BilliardEvent}
    (hpref0 : pref 0 = []) (hpref_succ : ∀ j, pref (j + 1) = pref j ++ strip j)
    (hevents : ∀ i, events i = ((pref (i + 1))[i]?).getD .C)
    (hstrip : ∀ j : ℕ,
      (rotTraj σ x₀ j < σ → strip j = [.R, .C, .L, .C] ∨ strip j = [.L, .C, .R, .C]) ∧
      (σ ≤ rotTraj σ x₀ j → strip j = [.L, .R, .C] ∨ strip j = [.R, .L, .C])) (j : ℕ) :
    (-1 : ℤ) ^ (vertCEventTime σ x₀ j) = prevObsProd σ x₀ j ∧
      altWcpCounter events (vertCEventTime σ x₀ j) = -counterSum σ σ x₀ j := by
  induction j with
  | zero =>
    simp [vertCEventTime, prevObsProd, altWcpCounter_def]
  | succ j ih =>
    rcases ih with ⟨hpow, hsum⟩
    have hunp := strip_events_unpack hpref0 hpref_succ hevents hstrip j
    set i := vertCEventTime σ x₀ j
    by_cases hlt : rotTraj σ x₀ j < σ
    · obtain ⟨he0, he1, he2, he3⟩ := hunp.1 hlt
      have hobs : rotObs σ σ x₀ j = 1 := (rotObs_eq_one_iff σ σ x₀ j).mpr hlt
      have hi_succ : vertCEventTime σ x₀ (j + 1) = i + 4 := by
        simp [vertCEventTime, i, hlt]
      have hpow_succ : (-1 : ℤ) ^ (vertCEventTime σ x₀ (j + 1)) = prevObsProd σ x₀ (j + 1) := by
        rw [hi_succ, prevObsProd_succ, hobs, mul_one, pow_add, hpow]
        norm_num
      have hstep0 : altWcpCounter events (i + 1) = altWcpCounter events i :=
        altWcpCounter_succ_of_ne_C he0
      have hstep1 : altWcpCounter events (i + 2) =
          altWcpCounter events (i + 1) + (-1 : ℤ) ^ (i + 1) :=
        altWcpCounter_succ_of_eq_C he1
      have hstep2 : altWcpCounter events (i + 3) = altWcpCounter events (i + 2) :=
        altWcpCounter_succ_of_ne_C he2
      have hstep3 : altWcpCounter events (i + 4) =
          altWcpCounter events (i + 3) + (-1 : ℤ) ^ (i + 3) :=
        altWcpCounter_succ_of_eq_C he3
      have hpow1 : (-1 : ℤ) ^ (i + 1) = -(-1 : ℤ) ^ i := by rw [pow_succ]; ring
      have hpow3 : (-1 : ℤ) ^ (i + 3) = -(-1 : ℤ) ^ i := by
        rw [show i + 3 = i + 2 + 1 by omega, pow_succ, pow_add]
        norm_num
      have hinc : counterInc σ σ x₀ j = 2 * (-1 : ℤ) ^ i := by
        rw [counterInc_eq_of_eq_one hobs]
        change 2 * prevObsProd σ x₀ (j + 1) = 2 * (-1 : ℤ) ^ i
        rw [prevObsProd_succ, hobs, mul_one, hpow]
      refine ⟨hpow_succ, ?_⟩
      rw [hi_succ, counterSum_succ, hstep3, hstep2, hstep1, hstep0, hsum, hpow1, hpow3, hinc]
      ring
    · have hle := not_lt.mp hlt
      obtain ⟨he0, he1, he2⟩ := hunp.2 hle
      have hobs : rotObs σ σ x₀ j = -1 := (rotObs_eq_neg_one_iff σ σ x₀ j).mpr hle
      have hi_succ : vertCEventTime σ x₀ (j + 1) = i + 3 := by
        simp [vertCEventTime, i, hlt]
      have hpow_succ : (-1 : ℤ) ^ (vertCEventTime σ x₀ (j + 1)) = prevObsProd σ x₀ (j + 1) := by
        rw [hi_succ, prevObsProd_succ, hobs, pow_add, hpow]
        norm_num
      have hstep0 : altWcpCounter events (i + 1) = altWcpCounter events i :=
        altWcpCounter_succ_of_ne_C he0
      have hstep1 : altWcpCounter events (i + 2) = altWcpCounter events (i + 1) :=
        altWcpCounter_succ_of_ne_C he1
      have hstep2 : altWcpCounter events (i + 3) =
          altWcpCounter events (i + 2) + (-1 : ℤ) ^ (i + 2) :=
        altWcpCounter_succ_of_eq_C he2
      have hpow2 : (-1 : ℤ) ^ (i + 2) = (-1 : ℤ) ^ i := by
        rw [pow_add]
        norm_num
      have hinc : counterInc σ σ x₀ j = -(-1 : ℤ) ^ i := by
        rw [counterInc_eq_of_eq_neg_one hobs]
        change prevObsProd σ x₀ (j + 1) = -(-1 : ℤ) ^ i
        rw [prevObsProd_succ, hobs, hpow]
        ring
      refine ⟨hpow_succ, ?_⟩
      rw [hi_succ, counterSum_succ, hstep2, hstep1, hstep0, hsum, hpow2, hinc]
      ring

/-! ### Geometric Straight-Line Tiling Correspondence (`geomBilliardEvents`) -/

private lemma geomStrip_spec {σ x₀ : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) 1)
    (hx₀ : x₀ ∈ Set.Ico (0 : ℝ) 1) (hns : IsNonSingularRay σ x₀) (j : ℕ) :
    (rotTraj σ x₀ j < σ →
      geomStripEvents σ x₀ j = [.R, .C, .L, .C] ∨
        geomStripEvents σ x₀ j = [.L, .C, .R, .C]) ∧
    (σ ≤ rotTraj σ x₀ j →
      geomStripEvents σ x₀ j = [.L, .R, .C] ∨
        geomStripEvents σ x₀ j = [.R, .L, .C]) :=
  ⟨fun hlt ↦ geomStripEvents_of_lt hσ hx₀ hns hlt,
   fun hle ↦ geomStripEvents_of_gt hσ hx₀ hns hle⟩

/-- For non-singular rays with `σ ∈ (0, 1)` and `x₀ ∈ [0, 1)`, `geomBilliardEvents σ x₀` has
infinitely many `C` collisions. -/
theorem hasInfCEvents_geomBilliardEvents {σ x₀ : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) 1)
    (hx₀ : x₀ ∈ Set.Ico (0 : ℝ) 1) (hns : IsNonSingularRay σ x₀) (M : ℕ) :
    ∃ i ≥ M, geomBilliardEvents σ x₀ i = .C :=
  hasInfCEvents_of_strip (geomPrefixEvents_zero σ x₀) (geomPrefixEvents_succ σ x₀)
    (geomBilliardEvents_def σ x₀) (geomStrip_spec hσ hx₀ hns) M

/-- Exact `C`-interval recurrence (Eqs. (10)–(11)) for the geometric billiard
collision sequence `geomBilliardEvents σ x₀`. -/
theorem cIntervalCounter_succ_geomBilliardEvents {σ x₀ : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) 1)
    (hx₀ : x₀ ∈ Set.Ico (0 : ℝ) 1) (hns : IsNonSingularRay σ x₀) (m : ℕ) :
    cIntervalCounter (geomBilliardEvents σ x₀) (m + 1) =
      cIntervalCounter (geomBilliardEvents σ x₀) m +
        (-1 : ℤ) ^ (firstCEventTime (geomBilliardEvents σ x₀) (m + 1) - 1) :=
  cIntervalCounter_succ_of_hasInfCEvents (hasInfCEvents_geomBilliardEvents hσ hx₀ hns) m

/-- The physical collision index `i'(m'(j))` along `geomBilliardEvents σ x₀` coincides with
`vertCEventTime σ x₀ j`. -/
theorem firstCEventTime_firstVertCEventTime_geom_eq {σ x₀ : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) 1)
    (hx₀ : x₀ ∈ Set.Ico (0 : ℝ) 1) (hns : IsNonSingularRay σ x₀) (j : ℕ) :
    firstCEventTime (geomBilliardEvents σ x₀) (firstVertCEventTime (isVertCEvent σ x₀) j) =
      vertCEventTime σ x₀ j := by
  rw [firstVertCEventTime_isVertCEvent_eq]
  exact firstCEventTime_stripCEventCount_of_strip (geomPrefixEvents_zero σ x₀)
    (geomPrefixEvents_succ σ x₀) (geomBilliardEvents_def σ x₀) (geomStrip_spec hσ hx₀ hns) j

/-- Exact signed correspondence for the reduced vertical `C`-crossing counter `S_j = Q_{m'(j)}`
along the geometric trajectory `geomBilliardEvents σ x₀`:
`vertCounter (geomBilliardEvents σ x₀) (isVertCEvent σ x₀) j = -counterSum σ σ x₀ j`. -/
theorem vertCounter_geom_eq_neg_counterSum {σ x₀ : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) 1)
    (hx₀ : x₀ ∈ Set.Ico (0 : ℝ) 1) (hns : IsNonSingularRay σ x₀) (j : ℕ) :
    vertCounter (geomBilliardEvents σ x₀) (isVertCEvent σ x₀) j = -counterSum σ σ x₀ j := by
  rw [vertCounter_def, cIntervalCounter_def,
    firstCEventTime_firstVertCEventTime_geom_eq hσ hx₀ hns j]
  exact (altWcpCounter_vertCEventTime_of_strip (geomPrefixEvents_zero σ x₀)
    (geomPrefixEvents_succ σ x₀) (geomBilliardEvents_def σ x₀) (geomStrip_spec hσ hx₀ hns) j).2

/-- Exact magnitude identity `|K_{i'(m'(j))}| = |S_j^{(σ, σ)}|` along the geometric billiard
trajectory `geomBilliardEvents σ x₀`. -/
theorem natAbs_wcpCounter_geom_vertCEventTime_eq {σ x₀ : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) 1)
    (hx₀ : x₀ ∈ Set.Ico (0 : ℝ) 1) (hns : IsNonSingularRay σ x₀) (j : ℕ) :
    (wcpCounter (geomBilliardEvents σ x₀) (vertCEventTime σ x₀ j)).natAbs =
      (counterSum σ σ x₀ j).natAbs := by
  rw [← firstCEventTime_firstVertCEventTime_geom_eq hσ hx₀ hns j, ← natAbs_vertCounter,
    vertCounter_geom_eq_neg_counterSum hσ hx₀ hns j, Int.natAbs_neg]

/-! ### Symbolic Right-Limit Correspondence (`unfoldedBilliardEvents`) -/

private lemma unfoldedStrip_spec (σ x₀ : ℝ) (j : ℕ) :
    (rotTraj σ x₀ j < σ →
      unfoldedStripEvents σ x₀ j = [.R, .C, .L, .C] ∨
        unfoldedStripEvents σ x₀ j = [.L, .C, .R, .C]) ∧
    (σ ≤ rotTraj σ x₀ j →
      unfoldedStripEvents σ x₀ j = [.L, .R, .C] ∨
        unfoldedStripEvents σ x₀ j = [.R, .L, .C]) :=
  ⟨fun hlt ↦ Or.inl (by simp [unfoldedStripEvents, hlt]),
   fun hle ↦ Or.inl (by simp [unfoldedStripEvents, not_lt.mpr hle])⟩

/-- `unfoldedBilliardEvents σ x₀` has infinitely many `C` collisions. -/
theorem hasInfCEvents_unfoldedBilliardEvents (σ x₀ : ℝ) (M : ℕ) :
    ∃ i ≥ M, unfoldedBilliardEvents σ x₀ i = .C :=
  hasInfCEvents_of_strip rfl (fun _ ↦ rfl) (fun _ ↦ rfl) (unfoldedStrip_spec σ x₀) M

/-- Exact `C`-interval recurrence (Eqs. (10)–(11)) for
`unfoldedBilliardEvents σ x₀`. -/
theorem cIntervalCounter_succ_unfoldedBilliardEvents (σ x₀ : ℝ) (m : ℕ) :
    cIntervalCounter (unfoldedBilliardEvents σ x₀) (m + 1) =
      cIntervalCounter (unfoldedBilliardEvents σ x₀) m +
        (-1 : ℤ) ^ (firstCEventTime (unfoldedBilliardEvents σ x₀) (m + 1) - 1) :=
  cIntervalCounter_succ_of_hasInfCEvents (hasInfCEvents_unfoldedBilliardEvents σ x₀) m

/-- The physical collision index `i'(m'(j))` along `unfoldedBilliardEvents σ x₀` coincides with
`vertCEventTime σ x₀ j`. -/
theorem firstCEventTime_firstVertCEventTime_unfolded_eq (σ x₀ : ℝ) (j : ℕ) :
    firstCEventTime (unfoldedBilliardEvents σ x₀) (firstVertCEventTime (isVertCEvent σ x₀) j) =
      vertCEventTime σ x₀ j := by
  rw [firstVertCEventTime_isVertCEvent_eq]
  exact firstCEventTime_stripCEventCount_of_strip rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
    (unfoldedStrip_spec σ x₀) j

/-- Exact step-by-step correspondence between `unfoldedBilliardEvents σ x₀` and `counterSum`:
`(-1)^{vertCEventTime σ x₀ j} = prevObsProd σ x₀ j` and
`altWcpCounter (unfoldedBilliardEvents σ x₀) (vertCEventTime σ x₀ j) = -counterSum σ σ x₀ j`. -/
theorem altWcpCounter_vertCEventTime_eq_neg_counterSum (σ x₀ : ℝ) (j : ℕ) :
    (-1 : ℤ) ^ (vertCEventTime σ x₀ j) = prevObsProd σ x₀ j ∧
      altWcpCounter (unfoldedBilliardEvents σ x₀) (vertCEventTime σ x₀ j) =
        -counterSum σ σ x₀ j :=
  altWcpCounter_vertCEventTime_of_strip rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
    (unfoldedStrip_spec σ x₀) j

/-- Exact signed correspondence `vertCounter (unfoldedBilliardEvents σ x₀) (isVertCEvent σ x₀) j
= -counterSum σ σ x₀ j`. -/
theorem vertCounter_unfolded_eq_neg_counterSum (σ x₀ : ℝ) (j : ℕ) :
    vertCounter (unfoldedBilliardEvents σ x₀) (isVertCEvent σ x₀) j = -counterSum σ σ x₀ j := by
  rw [vertCounter_def, cIntervalCounter_def, firstCEventTime_firstVertCEventTime_unfolded_eq]
  exact (altWcpCounter_vertCEventTime_eq_neg_counterSum σ x₀ j).2

/-- Exact magnitude identity `|K_{i_j}| = |S_j^{(σ, σ)}|` at the `j`-th vertical `C`-crossing
`i_j = vertCEventTime σ x₀ j` of `unfoldedBilliardEvents σ x₀`. -/
theorem natAbs_wcpCounter_vertCEventTime_eq (σ x₀ : ℝ) (j : ℕ) :
    (wcpCounter (unfoldedBilliardEvents σ x₀) (vertCEventTime σ x₀ j)).natAbs =
      (counterSum σ σ x₀ j).natAbs := by
  rw [← natAbs_altWcpCounter, (altWcpCounter_vertCEventTime_eq_neg_counterSum σ x₀ j).2,
    Int.natAbs_neg]

/-! ### Unboundedness of the Physical Billiard Counter `K_i` and Section 8 Growth -/

/-- Whenever `counterSum σ σ x₀` is unbounded on a non-singular ray with `σ ∈ (0, 1)` and
`x₀ ∈ [0, 1)`, `wcpCounter (geomBilliardEvents σ x₀)` is unbounded. -/
theorem unbounded_wcpCounter_geom_of_unbounded_counterSum {σ x₀ : ℝ}
    (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (hx₀ : x₀ ∈ Set.Ico (0 : ℝ) 1) (hns : IsNonSingularRay σ x₀)
    (hunbdd : ∀ M : ℕ, ∃ j : ℕ, M < (counterSum σ σ x₀ j).natAbs) (M : ℕ) :
    ∃ i : ℕ, M < (wcpCounter (geomBilliardEvents σ x₀) i).natAbs := by
  obtain ⟨j, hj⟩ := hunbdd M
  refine ⟨vertCEventTime σ x₀ j, ?_⟩
  rwa [natAbs_wcpCounter_geom_vertCEventTime_eq hσ hx₀ hns]

/-- Whenever `limsup_{j → ∞} |S_j^{(σ, σ)}| = ∞` on a non-singular ray with `σ ∈ (0, 1)` and
`x₀ ∈ [0, 1)`, the geometric billiard counter satisfies `limsup_{i → ∞} |K_i| = ∞`. -/
theorem limsup_wcpCounter_geom_of_limsup_counterSum {σ x₀ : ℝ}
    (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (hx₀ : x₀ ∈ Set.Ico (0 : ℝ) 1) (hns : IsNonSingularRay σ x₀)
    (hlim : Filter.limsup (fun j ↦ ((counterSum σ σ x₀ j).natAbs : EReal)) Filter.atTop = ⊤) :
    Filter.limsup (fun i ↦ ((wcpCounter (geomBilliardEvents σ x₀) i).natAbs : EReal))
      Filter.atTop = ⊤ := by
  rw [← top_le_iff, Filter.le_limsup_iff] at hlim ⊢
  intro y hy
  rw [Filter.frequently_atTop]
  intro i₀
  obtain ⟨j, hj_ge, hj_lt⟩ := Filter.frequently_atTop.mp (hlim y hy) i₀
  refine ⟨vertCEventTime σ x₀ j, ?_, ?_⟩
  · have hmono : ∀ m : ℕ, m ≤ vertCEventTime σ x₀ m := fun m ↦ by
      induction m with
      | zero => simp [vertCEventTime]
      | succ m ihm =>
        rw [vertCEventTime]
        split_ifs <;> omega
    exact hj_ge.trans (hmono j)
  · rwa [natAbs_wcpCounter_geom_vertCEventTime_eq hσ hx₀ hns]

/-- Whenever `counterSum σ σ x₀` is unbounded, `wcpCounter (unfoldedBilliardEvents σ x₀)` is
unbounded. -/
theorem unbounded_wcpCounter_of_unbounded_counterSum {σ x₀ : ℝ}
    (hunbdd : ∀ M : ℕ, ∃ j : ℕ, M < (counterSum σ σ x₀ j).natAbs) (M : ℕ) :
    ∃ i : ℕ, M < (wcpCounter (unfoldedBilliardEvents σ x₀) i).natAbs := by
  obtain ⟨j, hj⟩ := hunbdd M
  refine ⟨vertCEventTime σ x₀ j, ?_⟩
  rwa [natAbs_wcpCounter_vertCEventTime_eq]

/-- Whenever `limsup_{j → ∞} |S_j^{(σ, σ)}| = ∞`, `unfoldedBilliardEvents σ x₀` also satisfies
`limsup_{i → ∞} |K_i| = ∞`. -/
theorem limsup_wcpCounter_of_limsup_counterSum {σ x₀ : ℝ}
    (hlim : Filter.limsup (fun j ↦ ((counterSum σ σ x₀ j).natAbs : EReal)) Filter.atTop = ⊤) :
    Filter.limsup (fun i ↦ ((wcpCounter (unfoldedBilliardEvents σ x₀) i).natAbs : EReal))
      Filter.atTop = ⊤ := by
  rw [← top_le_iff, Filter.le_limsup_iff] at hlim ⊢
  intro y hy
  rw [Filter.frequently_atTop]
  intro i₀
  obtain ⟨j, hj_ge, hj_lt⟩ := Filter.frequently_atTop.mp (hlim y hy) i₀
  refine ⟨vertCEventTime σ x₀ j, ?_, ?_⟩
  · have hmono : ∀ m : ℕ, m ≤ vertCEventTime σ x₀ m := fun m ↦ by
      induction m with
      | zero => simp [vertCEventTime]
      | succ m ihm =>
        rw [vertCEventTime]
        split_ifs <;> omega
    exact hj_ge.trans (hmono j)
  · rwa [natAbs_wcpCounter_vertCEventTime_eq]

/-- Physical billiard counter unboundedness (Sections 2, 4, and 8):
there exists a nonempty set of billiard initial angles `Θ ⊆ [π / 4, π / 2)` in the
`45° : 45° : 90°` right triangle (`\tilde{\alpha} = \pi / 2`) such that for every
`\theta_0 \in \Theta`, there is a full-measure set `\Omega \subseteq [0, 1)` of non-singular
initial positions along whose geometric billiard collision sequence `geomBilliardEvents` the
Wang–Casati–Prosen counter `K_i` satisfies `limsup_{i → ∞} |K_i| = ∞`. -/
theorem exists_angle_full_measure_limsup_wcpCounter :
    ∃ Θ : Set ℝ, Θ ⊆ Set.Ico (Real.pi / 4) (Real.pi / 2) ∧ Θ.Nonempty ∧
      ∀ θ₀ ∈ Θ, ∃ Ω : Set ℝ, Ω ⊆ Set.Ico (0 : ℝ) 1 ∧ MeasurableSet Ω ∧
        MeasureTheory.volume Ω = 1 ∧
        ∀ x₀ ∈ Ω,
          Filter.limsup
            (fun i ↦ ((wcpCounter (geomBilliardEvents (billiardSlopeOfAngle θ₀) x₀) i).natAbs :
              EReal))
            Filter.atTop = ⊤ := by
  obtain ⟨S_irrat, hS_sub, hS_ne, _, hS_lim⟩ :=
    exists_irrational_set_full_measure_limsup_counterSum
  refine ⟨billiardAngleOfSlope '' S_irrat, ?_, hS_ne.image _, ?_⟩
  · rintro _ ⟨σ, hσ, rfl⟩
    have h01 := hS_sub hσ
    exact (billiardAngleOfSlope_mem_and_slope ⟨h01.1.le, h01.2⟩).1
  · rintro _ ⟨σ, hσ, rfl⟩
    have h01 := hS_sub hσ
    rw [(billiardAngleOfSlope_mem_and_slope ⟨h01.1.le, h01.2⟩).2]
    obtain ⟨Ω, hΩ_sub, hΩ_meas, hΩ_vol, hΩ_lim⟩ := hS_lim σ hσ
    refine ⟨Ω \ {x₀ : ℝ | ¬ IsNonSingularRay σ x₀}, Set.sdiff_subset.trans hΩ_sub,
      hΩ_meas.diff (countable_singularRaySet σ).measurableSet, ?_, ?_⟩
    · rw [measure_sdiff_null (volume_singularRaySet_eq_zero σ), hΩ_vol]
    · intro x₀ hx₀
      have hns : IsNonSingularRay σ x₀ := by
        by_contra hbad
        exact hx₀.2 hbad
      exact limsup_wcpCounter_geom_of_limsup_counterSum h01 (hΩ_sub hx₀.1) hns
        (hΩ_lim x₀ hx₀.1)

/-- Section 8 physical counter lower bound at `m = 0` (`j = 28`): `8 ≤ |K_{i'(m'(28))}|` for
`σ = [0; 2, 3, 4, …]` and right-limit initial condition `x₀ = 0`. -/
theorem eight_le_natAbs_wcpCounter_sigmaFixed_28 :
    8 ≤ (wcpCounter (unfoldedBilliardEvents sigmaFixed 0)
      (vertCEventTime sigmaFixed 0 28)).natAbs := by
  rw [natAbs_wcpCounter_vertCEventTime_eq]
  exact eight_le_natAbs_counterSum_sigmaFixed_28

/-- Section 8 physical counter lower bound at `m = 1` (`j = 55688`): `16 ≤ |K_{i'(m'(55688))}|`
for `σ = [0; 2, 3, 4, …]` and right-limit initial condition `x₀ = 0`. -/
theorem sixteen_le_natAbs_wcpCounter_sigmaFixed_55688 :
    16 ≤ (wcpCounter (unfoldedBilliardEvents sigmaFixed 0)
      (vertCEventTime sigmaFixed 0 55688)).natAbs := by
  rw [natAbs_wcpCounter_vertCEventTime_eq]
  exact sixteen_le_natAbs_counterSum_sigmaFixed_55688

/-- Section 8 physical counter lower bound at `m = 2` (`j = 695991252`):
`24 ≤ |K_{i'(m'(695991252))}|` for `σ = [0; 2, 3, 4, …]` and right-limit initial condition
`x₀ = 0`. -/
theorem twenty_four_le_natAbs_wcpCounter_sigmaFixed_695991252 :
    24 ≤ (wcpCounter (unfoldedBilliardEvents sigmaFixed 0)
      (vertCEventTime sigmaFixed 0 695991252)).natAbs := by
  rw [natAbs_wcpCounter_vertCEventTime_eq]
  exact twenty_four_le_natAbs_counterSum_sigmaFixed_695991252

/-- Section 8 explicit billiard trajectory unboundedness: for `σ = [0; 2, 3, 4, …]` and
right-limit initial position `x₀ = 0`, the physical Wang–Casati–Prosen counter satisfies
`limsup_{i → ∞} |K_i| = ∞`. -/
theorem limsup_wcpCounter_sigmaFixed_zero :
    Filter.limsup
      (fun i ↦ ((wcpCounter (unfoldedBilliardEvents sigmaFixed 0) i).natAbs : EReal))
      Filter.atTop = ⊤ :=
  limsup_wcpCounter_of_limsup_counterSum limsup_counterSum_sigmaFixed_zero

end Papers.arxiv_2011_09467
