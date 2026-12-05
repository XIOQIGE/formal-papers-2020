module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoît Sohet, Yezekael Hayel, Olivier
   Beaude, Alban Jeandin, "Hierarchical coupled driving-and-charging model of electric vehicles,
   stations and grid operators", arXiv:2012.06392 (v2), https://arxiv.org/abs/2012.06392, DOI:
   https://doi.org/10.1109/TSG.2021.3107896. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Water-Filling Optimization and Locational Marginal Pricing

This module formalizes the local quadratic water-filling problem at a charging hub over discrete
time slots, its closed-form optimal charging profile and value function, the exact Lipschitz and
strict monotonicity bounds for the water level, the convexity and continuous differentiability of
the optimal value function, and the monotonicity properties of the resulting Locational Marginal
Pricing (LMP) function (including the breakdown of strict monotonicity at price multiplier zero).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2012_06392

section Definitions

/-- Cumulative nonflexible load over the first `k` time slots,
`∑ t : Fin T, if t.1 < k then ℓ0 t else 0`. -/
def cumNonflex {T : ℕ} (ℓ0 : Fin T → ℝ) (k : ℕ) : ℝ :=
  ∑ t : Fin T, if t.1 < k then ℓ0 t else 0

/-- Unfolding identity for `cumNonflex`. -/
theorem cumNonflex_def {T : ℕ} (ℓ0 : Fin T → ℝ) (k : ℕ) :
    cumNonflex ℓ0 k = ∑ t : Fin T, if t.1 < k then ℓ0 t else 0 := by
  unfold cumNonflex; rfl

/-- Water-filling threshold `Δ` associated with time slot `t`, given by
`(t + 1) * ℓ0 t - cumNonflex ℓ0 (t + 1)`. -/
def wfDelta {T : ℕ} (ℓ0 : Fin T → ℝ) (t : Fin T) : ℝ :=
  (t.1 + 1 : ℝ) * ℓ0 t - cumNonflex ℓ0 (t.1 + 1)

/-- Unfolding identity for `wfDelta`. -/
theorem wfDelta_def {T : ℕ} (ℓ0 : Fin T → ℝ) (t : Fin T) :
    wfDelta ℓ0 t = (t.1 + 1 : ℝ) * ℓ0 t - cumNonflex ℓ0 (t.1 + 1) := by
  unfold wfDelta; rfl

@[simp]
theorem cumNonflex_zero {T : ℕ} (ℓ0 : Fin T → ℝ) : cumNonflex ℓ0 0 = 0 := by
  simp [cumNonflex]

@[simp]
theorem cumNonflex_one {T : ℕ} [NeZero T] (ℓ0 : Fin T → ℝ) :
    cumNonflex ℓ0 1 = ℓ0 0 := by
  rw [cumNonflex_def]
  have h : ∀ t : Fin T, (if t.1 < 1 then ℓ0 t else 0) = (if t = 0 then ℓ0 t else 0) := by
    intro t
    by_cases ht : t = 0
    · subst ht; simp
    · have hpos : 0 < t.1 := Nat.pos_of_ne_zero (fun h0 ↦ ht (Fin.ext h0))
      have hnot : ¬ t.1 < 1 := by omega
      simp [ht, hnot]
  simp_rw [h]
  simp

/-- Stepping identity for `cumNonflex` when `k < T`. -/
theorem cumNonflex_succ {T : ℕ} (ℓ0 : Fin T → ℝ) {k : ℕ} (hk : k < T) :
    cumNonflex ℓ0 (k + 1) = cumNonflex ℓ0 k + ℓ0 ⟨k, hk⟩ := by
  rw [cumNonflex_def, cumNonflex_def]
  have h : ∀ t : Fin T,
      (if t.1 < k + 1 then ℓ0 t else 0) =
        (if t.1 < k then ℓ0 t else 0) + (if t = ⟨k, hk⟩ then ℓ0 t else 0) := by
    intro t
    by_cases hlt : t.1 < k
    · have hne : t ≠ ⟨k, hk⟩ := fun heq ↦ by simp [heq] at hlt
      have hlt' : t.1 < k + 1 := by omega
      simp [hlt, hlt', hne]
    · by_cases heq : t = ⟨k, hk⟩
      · subst heq; simp
      · have hne1 : t.1 ≠ k := fun h1 ↦ heq (Fin.ext h1)
        have hnot : ¬ t.1 < k + 1 := by omega
        simp [hlt, heq, hnot]
  simp_rw [h]
  rw [Finset.sum_add_distrib]
  simp

/-- Nonnegativity of `cumNonflex` when the nonflexible load is pointwise nonnegative. -/
theorem cumNonflex_nonneg {T : ℕ} {ℓ0 : Fin T → ℝ} (hℓ0 : ∀ t, 0 ≤ ℓ0 t) (k : ℕ) :
    0 ≤ cumNonflex ℓ0 k := by
  rw [cumNonflex_def]
  exact Finset.sum_nonneg fun t _ ↦ by split_ifs <;> [exact hℓ0 t; exact le_rfl]

@[simp]
theorem wfDelta_zero {T : ℕ} [NeZero T] (ℓ0 : Fin T → ℝ) : wfDelta ℓ0 0 = 0 := by
  simp [wfDelta_def]

/-- Number of active water-filling time slots `t₀(L) ∈ {1, …, T}` for aggregate charging need `L`.
Returns `1` when `L ≤ 0`, and otherwise the largest `k ∈ {1, …, T}` such that
`wfDelta ℓ0 ⟨k - 1, _⟩ < L`. -/
noncomputable def wfSlotCount {T : ℕ} [NeZero T] (ℓ0 : Fin T → ℝ) (L : ℝ) : ℕ := by
  classical
  exact if hL : 0 < L then
    let s : Finset (Fin T) := Finset.univ.filter (fun t ↦ wfDelta ℓ0 t < L)
    have hs : s.Nonempty := ⟨0, by simp [s, hL]⟩
    (s.max' hs).1 + 1
  else 1

/-- Water level `(L + cumNonflex ℓ0 (wfSlotCount ℓ0 L)) / wfSlotCount ℓ0 L`. -/
noncomputable def wfLevel {T : ℕ} [NeZero T] (ℓ0 : Fin T → ℝ) (L : ℝ) : ℝ :=
  (L + cumNonflex ℓ0 (wfSlotCount ℓ0 L)) / (wfSlotCount ℓ0 L : ℝ)

/-- Unfolding identity for `wfLevel`. -/
theorem wfLevel_def {T : ℕ} [NeZero T] (ℓ0 : Fin T → ℝ) (L : ℝ) :
    wfLevel ℓ0 L = (L + cumNonflex ℓ0 (wfSlotCount ℓ0 L)) / (wfSlotCount ℓ0 L : ℝ) := by
  unfold wfLevel; rfl

/-- Optimal water-filling charging profile over time slots `Fin T`. -/
noncomputable def wfProfile {T : ℕ} [NeZero T] (ℓ0 : Fin T → ℝ) (L : ℝ) (t : Fin T) : ℝ :=
  if t.1 < wfSlotCount ℓ0 L then wfLevel ℓ0 L - ℓ0 t else 0

/-- Unfolding identity for `wfProfile`. -/
theorem wfProfile_def {T : ℕ} [NeZero T] (ℓ0 : Fin T → ℝ) (L : ℝ) (t : Fin T) :
    wfProfile ℓ0 L t = if t.1 < wfSlotCount ℓ0 L then wfLevel ℓ0 L - ℓ0 t else 0 := by
  unfold wfProfile; rfl

/-- Optimal value of the local quadratic water-filling problem as a function of `L`. -/
noncomputable def wfValue {T : ℕ} [NeZero T] (ℓ0 : Fin T → ℝ) (L : ℝ) : ℝ :=
  (L + cumNonflex ℓ0 (wfSlotCount ℓ0 L)) ^ 2 / (wfSlotCount ℓ0 L : ℝ) +
    ∑ t : Fin T, if wfSlotCount ℓ0 L ≤ t.1 then (ℓ0 t) ^ 2 else 0

/-- Unfolding identity for `wfValue`. -/
theorem wfValue_def {T : ℕ} [NeZero T] (ℓ0 : Fin T → ℝ) (L : ℝ) :
    wfValue ℓ0 L =
      (L + cumNonflex ℓ0 (wfSlotCount ℓ0 L)) ^ 2 / (wfSlotCount ℓ0 L : ℝ) +
        ∑ t : Fin T, if wfSlotCount ℓ0 L ≤ t.1 then (ℓ0 t) ^ 2 else 0 := by
  unfold wfValue; rfl

/-- Locational Marginal Price `λ(α, L) = 2 * α * wfLevel ℓ0 L`. -/
noncomputable def lmpPrice {T : ℕ} [NeZero T] (ℓ0 : Fin T → ℝ) (α L : ℝ) : ℝ :=
  2 * α * wfLevel ℓ0 L

/-- Unfolding identity for `lmpPrice`. -/
theorem lmpPrice_def {T : ℕ} [NeZero T] (ℓ0 : Fin T → ℝ) (α L : ℝ) :
    lmpPrice ℓ0 α L = 2 * α * wfLevel ℓ0 L := by
  unfold lmpPrice; rfl

@[simp]
theorem lmpPrice_zero_left {T : ℕ} [NeZero T] (ℓ0 : Fin T → ℝ) (L : ℝ) :
    lmpPrice ℓ0 0 L = 0 := by
  simp [lmpPrice_def]

end Definitions

section BasicProperties

private theorem sum_ite_lt_const {T : ℕ} (k : ℕ) (hk : k ≤ T) (c : ℝ) :
    (∑ t : Fin T, if t.1 < k then c else 0) = (k : ℝ) * c := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlt : k < T := Nat.lt_of_succ_le hk
    have hsplit : ∀ t : Fin T,
        (if t.1 < k + 1 then c else 0) =
          (if t.1 < k then c else 0) + (if t = ⟨k, hlt⟩ then c else 0) := by
      intro t
      by_cases ht : t.1 < k
      · have hne : t ≠ ⟨k, hlt⟩ := fun heq ↦ by simp [heq] at ht
        have ht' : t.1 < k + 1 := by omega
        simp [ht, ht', hne]
      · by_cases heq : t = ⟨k, hlt⟩
        · subst heq; simp
        · have hne1 : t.1 ≠ k := fun h1 ↦ heq (Fin.ext h1)
          have hnot : ¬ t.1 < k + 1 := by omega
          simp [ht, heq, hnot]
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [ih (Nat.le_of_lt hlt)]
    simp [add_mul]

private theorem wfDelta_eq_sum {T : ℕ} (ℓ0 : Fin T → ℝ) (t : Fin T) :
    wfDelta ℓ0 t = ∑ s : Fin T, if s.1 < t.1 + 1 then ℓ0 t - ℓ0 s else 0 := by
  have hite : ∀ s : Fin T,
      (if s.1 < t.1 + 1 then ℓ0 t - ℓ0 s else 0) =
        (if s.1 < t.1 + 1 then ℓ0 t else 0) - (if s.1 < t.1 + 1 then ℓ0 s else 0) := by
    intro s; split_ifs <;> ring
  simp_rw [hite, Finset.sum_sub_distrib]
  rw [sum_ite_lt_const (t.1 + 1) t.2 (ℓ0 t), ← cumNonflex_def, wfDelta_def]
  push_cast
  rfl

/-- When the nonflexible load `ℓ0` is nondecreasing, the thresholds `wfDelta ℓ0` are
nondecreasing. -/
theorem wfDelta_monotone {T : ℕ} {ℓ0 : Fin T → ℝ} (hmono : Monotone ℓ0) :
    Monotone (wfDelta ℓ0) := by
  intro t₁ t₂ hle
  rw [wfDelta_eq_sum, wfDelta_eq_sum]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  have h12 : t₁.1 + 1 ≤ t₂.1 + 1 := Nat.add_le_add_right hle 1
  split_ifs with h1 h2 h2
  · linarith [hmono hle]
  · omega
  · have hs : s ≤ t₂ := Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp h2)
    linarith [hmono hs]
  · exact le_rfl

/-- Nonnegativity of `wfDelta ℓ0 t` for monotone `ℓ0`. -/
theorem wfDelta_nonneg {T : ℕ} [NeZero T] {ℓ0 : Fin T → ℝ} (hmono : Monotone ℓ0) (t : Fin T) :
    0 ≤ wfDelta ℓ0 t := by
  simpa using wfDelta_monotone hmono (Fin.zero_le t)

@[simp]
theorem wfSlotCount_of_nonpos {T : ℕ} [NeZero T] (ℓ0 : Fin T → ℝ) {L : ℝ} (hL : L ≤ 0) :
    wfSlotCount ℓ0 L = 1 := by
  have hnot : ¬ 0 < L := not_lt.mpr hL
  simp [wfSlotCount, hnot]

/-- There is always at least one active time slot. -/
theorem wfSlotCount_pos {T : ℕ} [NeZero T] (ℓ0 : Fin T → ℝ) (L : ℝ) :
    1 ≤ wfSlotCount ℓ0 L := by
  unfold wfSlotCount
  split_ifs
  · exact Nat.succ_le_succ (Nat.zero_le _)
  · exact le_rfl

/-- The number of active time slots never exceeds the horizon `T`. -/
theorem wfSlotCount_le {T : ℕ} [NeZero T] (ℓ0 : Fin T → ℝ) (L : ℝ) :
    wfSlotCount ℓ0 L ≤ T := by
  classical
  unfold wfSlotCount
  split_ifs with hL
  · let s : Finset (Fin T) := Finset.univ.filter (fun t ↦ wfDelta ℓ0 t < L)
    have hs : s.Nonempty := ⟨0, by simp [s, hL]⟩
    exact (s.max' hs).2
  · exact NeZero.pos T

/-- For `0 < L`, the threshold at the last active slot `wfSlotCount ℓ0 L - 1` is strictly below
`L`. -/
theorem wfSlotCount_spec_lt {T : ℕ} [NeZero T] (ℓ0 : Fin T → ℝ) {L : ℝ} (hL : 0 < L) :
    wfDelta ℓ0 ⟨wfSlotCount ℓ0 L - 1, by
      have hpos := wfSlotCount_pos ℓ0 L
      have hle := wfSlotCount_le ℓ0 L
      omega⟩ < L := by
  classical
  let s : Finset (Fin T) := Finset.univ.filter (fun t ↦ wfDelta ℓ0 t < L)
  have hs : s.Nonempty := ⟨0, by simp [s, hL]⟩
  have hcount : wfSlotCount ℓ0 L = (s.max' hs).1 + 1 := by
    simp [wfSlotCount, hL, s]
  have heq : (⟨wfSlotCount ℓ0 L - 1, by
      have hpos := wfSlotCount_pos ℓ0 L
      have hle := wfSlotCount_le ℓ0 L
      omega⟩ : Fin T) = s.max' hs := by
    apply Fin.ext
    simp [hcount]
  rw [heq]
  exact (Finset.mem_filter.mp (Finset.max'_mem s hs)).2

/-- For `0 < L`, if `wfSlotCount ℓ0 L < T`, then `L` is bounded above by the threshold at the next
time slot. -/
theorem wfSlotCount_spec_le {T : ℕ} [NeZero T] (ℓ0 : Fin T → ℝ) {L : ℝ} (hL : 0 < L)
    (ht : wfSlotCount ℓ0 L < T) :
    L ≤ wfDelta ℓ0 ⟨wfSlotCount ℓ0 L, ht⟩ := by
  classical
  by_contra hlt
  push Not at hlt
  let s : Finset (Fin T) := Finset.univ.filter (fun t ↦ wfDelta ℓ0 t < L)
  have hs : s.Nonempty := ⟨0, by simp [s, hL]⟩
  have hcount : wfSlotCount ℓ0 L = (s.max' hs).1 + 1 := by
    simp [wfSlotCount, hL, s]
  have hmem : (⟨wfSlotCount ℓ0 L, ht⟩ : Fin T) ∈ s := by
    simp [s, hlt]
  have hle : (⟨wfSlotCount ℓ0 L, ht⟩ : Fin T) ≤ s.max' hs := Finset.le_max' s _ hmem
  have hle' : wfSlotCount ℓ0 L ≤ (s.max' hs).1 := hle
  omega

@[simp]
theorem wfLevel_zero {T : ℕ} [NeZero T] (ℓ0 : Fin T → ℝ) :
    wfLevel ℓ0 0 = ℓ0 0 := by
  simp [wfLevel_def]

/-- For strictly positive `L`, the water level strictly exceeds `ℓ0 t` on every active slot `t`. -/
theorem wfLevel_gt_of_lt {T : ℕ} [NeZero T] {ℓ0 : Fin T → ℝ} (hmono : Monotone ℓ0)
    {L : ℝ} (hL : 0 < L) {t : Fin T} (ht : t.1 < wfSlotCount ℓ0 L) :
    ℓ0 t < wfLevel ℓ0 L := by
  set t0 := wfSlotCount ℓ0 L
  have hpos : 1 ≤ t0 := wfSlotCount_pos ℓ0 L
  have hleT : t0 ≤ T := wfSlotCount_le ℓ0 L
  let m : Fin T := ⟨t0 - 1, by omega⟩
  have htm : t ≤ m := Fin.mk_le_mk.mpr (by omega)
  have hℓ : ℓ0 t ≤ ℓ0 m := hmono htm
  have hspec : wfDelta ℓ0 m < L := wfSlotCount_spec_lt ℓ0 hL
  rw [wfDelta_def] at hspec
  have hm1 : m.1 + 1 = t0 := by simp [m]; omega
  rw [hm1] at hspec
  have hcast : (m.1 + 1 : ℝ) = (t0 : ℝ) := by exact_mod_cast hm1
  rw [hcast] at hspec
  have ht0_pos : (0 : ℝ) < (t0 : ℝ) := by exact_mod_cast (by omega : 0 < t0)
  rw [wfLevel_def, lt_div_iff₀ ht0_pos]
  nlinarith

/-- For `0 ≤ L`, the water level is at least `ℓ0 t` on every active slot `t`. -/
theorem wfLevel_ge_of_lt {T : ℕ} [NeZero T] {ℓ0 : Fin T → ℝ} (hmono : Monotone ℓ0)
    {L : ℝ} (hL : 0 ≤ L) {t : Fin T} (ht : t.1 < wfSlotCount ℓ0 L) :
    ℓ0 t ≤ wfLevel ℓ0 L := by
  rcases hL.eq_or_lt with rfl | hpos
  · have ht0 : t = 0 := Fin.ext (by simp at ht; omega)
    subst ht0
    simp
  · exact le_of_lt (wfLevel_gt_of_lt hmono hpos ht)

/-- For `0 ≤ L`, the water level is at most `ℓ0 t` on every inactive slot `t`. -/
theorem wfLevel_le_of_ge {T : ℕ} [NeZero T] {ℓ0 : Fin T → ℝ} (hmono : Monotone ℓ0)
    {L : ℝ} (hL : 0 ≤ L) {t : Fin T} (ht : wfSlotCount ℓ0 L ≤ t.1) :
    wfLevel ℓ0 L ≤ ℓ0 t := by
  rcases hL.eq_or_lt with rfl | hpos
  · simpa using hmono (Fin.zero_le t)
  · set t0 := wfSlotCount ℓ0 L
    have ht0_lt : t0 < T := lt_of_le_of_lt ht t.2
    let m : Fin T := ⟨t0, ht0_lt⟩
    have hmt : m ≤ t := Fin.mk_le_mk.mpr ht
    have hℓ : ℓ0 m ≤ ℓ0 t := hmono hmt
    have hspec : L ≤ wfDelta ℓ0 m := wfSlotCount_spec_le ℓ0 hpos ht0_lt
    rw [wfDelta_def] at hspec
    have hsucc : cumNonflex ℓ0 (t0 + 1) = cumNonflex ℓ0 t0 + ℓ0 m := cumNonflex_succ ℓ0 ht0_lt
    change L ≤ (t0 + 1 : ℝ) * ℓ0 m - cumNonflex ℓ0 (t0 + 1) at hspec
    rw [hsucc] at hspec
    have ht0_pos : (0 : ℝ) < (t0 : ℝ) := by
      have := wfSlotCount_pos ℓ0 L
      exact_mod_cast (by omega : 0 < t0)
    rw [wfLevel_def, div_le_iff₀ ht0_pos]
    nlinarith

/-- On `0 ≤ L`, the optimal charging profile takes the positive-part form
`max 0 (wfLevel ℓ0 L - ℓ0 t)`. -/
theorem wfProfile_eq_max {T : ℕ} [NeZero T] {ℓ0 : Fin T → ℝ} (hmono : Monotone ℓ0)
    {L : ℝ} (hL : 0 ≤ L) (t : Fin T) :
    wfProfile ℓ0 L t = max 0 (wfLevel ℓ0 L - ℓ0 t) := by
  rw [wfProfile_def]
  split_ifs with ht
  · have hge := wfLevel_ge_of_lt hmono hL ht
    exact (max_eq_right (sub_nonneg.mpr hge)).symm
  · have hle := wfLevel_le_of_ge hmono hL (not_lt.mp ht)
    exact (max_eq_left (sub_nonpos.mpr hle)).symm

/-- Nonnegativity of the water-filling charging profile for `0 ≤ L`. -/
theorem wfProfile_nonneg {T : ℕ} [NeZero T] {ℓ0 : Fin T → ℝ} (hmono : Monotone ℓ0)
    {L : ℝ} (hL : 0 ≤ L) (t : Fin T) :
    0 ≤ wfProfile ℓ0 L t := by
  rw [wfProfile_eq_max hmono hL]
  exact le_max_left _ _

/-- Nonnegativity of the water level when `0 ≤ L` and `ℓ0` is pointwise nonnegative. -/
theorem wfLevel_nonneg {T : ℕ} [NeZero T] {ℓ0 : Fin T → ℝ} (hℓ0 : ∀ t, 0 ≤ ℓ0 t)
    {L : ℝ} (hL : 0 ≤ L) :
    0 ≤ wfLevel ℓ0 L := by
  rw [wfLevel_def]
  refine div_nonneg (add_nonneg hL (cumNonflex_nonneg hℓ0 _)) ?_
  positivity

/-- The water-filling charging profile sums to the total charging need `L`. -/
theorem sum_wfProfile {T : ℕ} [NeZero T] (ℓ0 : Fin T → ℝ) (L : ℝ) :
    ∑ t : Fin T, wfProfile ℓ0 L t = L := by
  set t0 := wfSlotCount ℓ0 L with ht0_def
  have ht0_pos : (0 : ℝ) < (t0 : ℝ) := by
    have := wfSlotCount_pos ℓ0 L
    exact_mod_cast (by omega : 0 < t0)
  have hite : ∀ t : Fin T,
      wfProfile ℓ0 L t =
        (if t.1 < t0 then wfLevel ℓ0 L else 0) - (if t.1 < t0 then ℓ0 t else 0) := by
    intro t
    rw [wfProfile_def, ← ht0_def]
    split_ifs <;> ring
  simp_rw [hite, Finset.sum_sub_distrib]
  rw [sum_ite_lt_const t0 (wfSlotCount_le ℓ0 L) (wfLevel ℓ0 L), ← cumNonflex_def, wfLevel_def,
    ← ht0_def]
  field_simp [ne_of_gt ht0_pos]
  ring

/-- The closed-form value `wfValue ℓ0 L` equals the quadratic objective evaluated at
`wfProfile ℓ0 L`. -/
theorem wfValue_eq_sum_sq {T : ℕ} [NeZero T] (ℓ0 : Fin T → ℝ) (L : ℝ) :
    wfValue ℓ0 L = ∑ t : Fin T, (wfProfile ℓ0 L t + ℓ0 t) ^ 2 := by
  set t0 := wfSlotCount ℓ0 L with ht0_def
  have ht0_pos : (0 : ℝ) < (t0 : ℝ) := by
    have := wfSlotCount_pos ℓ0 L
    exact_mod_cast (by omega : 0 < t0)
  have hterm : ∀ t : Fin T,
      (wfProfile ℓ0 L t + ℓ0 t) ^ 2 =
        (if t.1 < t0 then (wfLevel ℓ0 L) ^ 2 else 0) +
          (if t0 ≤ t.1 then (ℓ0 t) ^ 2 else 0) := by
    intro t
    rw [wfProfile_def, ← ht0_def]
    by_cases ht : t.1 < t0
    · have hnot : ¬ t0 ≤ t.1 := not_le.mpr ht
      simp [ht, hnot]
    · have hge : t0 ≤ t.1 := not_lt.mp ht
      simp [ht, hge]
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [sum_ite_lt_const t0 (wfSlotCount_le ℓ0 L) ((wfLevel ℓ0 L) ^ 2), wfValue_def, wfLevel_def,
    ← ht0_def]
  congr 1
  field_simp [ne_of_gt ht0_pos]

end BasicProperties

section OptimalityAndRegularity

/-- Master quadratic comparison inequality for the local water-filling objective: for any
nonnegative profile `ℓ` and any `L₁ ≥ 0`, the excess objective above `wfValue ℓ0 L₁` bounds both
the squared `ℓ²` deviation from `wfProfile ℓ0 L₁` and the linear subgradient term. -/
private theorem sum_sq_sub_wfValue_ge {T : ℕ} [NeZero T] {ℓ0 : Fin T → ℝ}
    (hmono : Monotone ℓ0) {L₁ : ℝ} (hL₁ : 0 ≤ L₁) {ℓ : Fin T → ℝ} (hℓ : ∀ t, 0 ≤ ℓ t) :
    ∑ t : Fin T, (ℓ t - wfProfile ℓ0 L₁ t) ^ 2 +
        2 * wfLevel ℓ0 L₁ * ((∑ t : Fin T, ℓ t) - L₁) ≤
      (∑ t : Fin T, (ℓ t + ℓ0 t) ^ 2) - wfValue ℓ0 L₁ := by
  rw [wfValue_eq_sum_sq ℓ0 L₁]
  have hL1eq : (∑ t : Fin T, ℓ t) - L₁ = ∑ t : Fin T, (ℓ t - wfProfile ℓ0 L₁ t) := by
    rw [Finset.sum_sub_distrib, sum_wfProfile]
  rw [hL1eq, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  have hdiff :
      ((ℓ t + ℓ0 t) ^ 2 - (wfProfile ℓ0 L₁ t + ℓ0 t) ^ 2) -
          ((ℓ t - wfProfile ℓ0 L₁ t) ^ 2 +
            2 * wfLevel ℓ0 L₁ * (ℓ t - wfProfile ℓ0 L₁ t)) =
        2 * (wfProfile ℓ0 L₁ t + ℓ0 t - wfLevel ℓ0 L₁) * (ℓ t - wfProfile ℓ0 L₁ t) := by
    ring
  suffices h0 :
      0 ≤ 2 * (wfProfile ℓ0 L₁ t + ℓ0 t - wfLevel ℓ0 L₁) * (ℓ t - wfProfile ℓ0 L₁ t) by
    linarith
  rw [wfProfile_def]
  split_ifs with ht
  · have : wfLevel ℓ0 L₁ - ℓ0 t + ℓ0 t - wfLevel ℓ0 L₁ = 0 := by ring
    rw [this]; norm_num
  · have hle : wfLevel ℓ0 L₁ ≤ ℓ0 t := wfLevel_le_of_ge hmono hL₁ (not_lt.mp ht)
    have h1 : 0 ≤ 0 + ℓ0 t - wfLevel ℓ0 L₁ := by linarith
    have h2 : 0 ≤ ℓ t - 0 := by linarith [hℓ t]
    positivity

/-- Optimality of the water-filling solution for the local quadratic charging problem. -/
theorem wfValue_le_sum_sq {T : ℕ} [NeZero T] {ℓ0 : Fin T → ℝ} (hmono : Monotone ℓ0)
    {L : ℝ} (hL : 0 ≤ L) {ℓ : Fin T → ℝ} (hℓ : ∀ t, 0 ≤ ℓ t)
    (hsum : ∑ t : Fin T, ℓ t = L) :
    wfValue ℓ0 L ≤ ∑ t : Fin T, (ℓ t + ℓ0 t) ^ 2 := by
  have h := sum_sq_sub_wfValue_ge hmono hL hℓ
  rw [hsum, sub_self, mul_zero, add_zero] at h
  have hsq : 0 ≤ ∑ t : Fin T, (ℓ t - wfProfile ℓ0 L t) ^ 2 :=
    Finset.sum_nonneg fun t _ ↦ sq_nonneg _
  linarith

/-- Uniqueness of the optimal water-filling charging profile: a feasible nonnegative profile
achieves `wfValue ℓ0 L` if and only if it equals `wfProfile ℓ0 L`. -/
theorem wfValue_eq_sum_sq_iff {T : ℕ} [NeZero T] {ℓ0 : Fin T → ℝ} (hmono : Monotone ℓ0)
    {L : ℝ} (hL : 0 ≤ L) {ℓ : Fin T → ℝ} (hℓ : ∀ t, 0 ≤ ℓ t)
    (hsum : ∑ t : Fin T, ℓ t = L) :
    wfValue ℓ0 L = ∑ t : Fin T, (ℓ t + ℓ0 t) ^ 2 ↔ ℓ = wfProfile ℓ0 L := by
  constructor
  · intro heq
    have h := sum_sq_sub_wfValue_ge hmono hL hℓ
    rw [hsum, sub_self, mul_zero, add_zero, ← heq, sub_self] at h
    have hzero : ∑ t : Fin T, (ℓ t - wfProfile ℓ0 L t) ^ 2 = 0 :=
      le_antisymm h (Finset.sum_nonneg fun t _ ↦ sq_nonneg _)
    funext t
    have ht : (ℓ t - wfProfile ℓ0 L t) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ sq_nonneg _).mp hzero t (Finset.mem_univ t)
    linarith [sq_eq_zero_iff.mp ht]
  · intro h
    subst h
    exact wfValue_eq_sum_sq ℓ0 L

private theorem sum_max_eq_self {T : ℕ} [NeZero T] {ℓ0 : Fin T → ℝ} (hmono : Monotone ℓ0)
    {L : ℝ} (hL : 0 ≤ L) :
    ∑ t : Fin T, max 0 (wfLevel ℓ0 L - ℓ0 t) = L := by
  simpa [wfProfile_eq_max hmono hL] using sum_wfProfile ℓ0 L

/-- Sharp lower and upper Lipschitz-monotonicity bounds on `wfLevel` over `[0, ∞)`:
`(L₂ - L₁) / T ≤ wfLevel ℓ0 L₂ - wfLevel ℓ0 L₁ ≤ L₂ - L₁`. -/
theorem wfLevel_sub_bounds {T : ℕ} [NeZero T] {ℓ0 : Fin T → ℝ} (hmono : Monotone ℓ0)
    {L₁ L₂ : ℝ} (hL₁ : 0 ≤ L₁) (hle : L₁ ≤ L₂) :
    (L₂ - L₁) / (T : ℝ) ≤ wfLevel ℓ0 L₂ - wfLevel ℓ0 L₁ ∧
      wfLevel ℓ0 L₂ - wfLevel ℓ0 L₁ ≤ L₂ - L₁ := by
  have hL₂ : 0 ≤ L₂ := le_trans hL₁ hle
  set w₁ := wfLevel ℓ0 L₁
  set w₂ := wfLevel ℓ0 L₂
  have h0_lt₁ : (0 : Fin T).1 < wfSlotCount ℓ0 L₁ := wfSlotCount_pos ℓ0 L₁
  have h0_lt₂ : (0 : Fin T).1 < wfSlotCount ℓ0 L₂ := wfSlotCount_pos ℓ0 L₂
  have h0_le₁ : ℓ0 0 ≤ w₁ := wfLevel_ge_of_lt hmono hL₁ h0_lt₁
  have h0_le₂ : ℓ0 0 ≤ w₂ := wfLevel_ge_of_lt hmono hL₂ h0_lt₂
  have hsum₁ : ∑ t : Fin T, max 0 (w₁ - ℓ0 t) = L₁ := sum_max_eq_self hmono hL₁
  have hsum₂ : ∑ t : Fin T, max 0 (w₂ - ℓ0 t) = L₂ := sum_max_eq_self hmono hL₂
  have hw : w₁ ≤ w₂ := by
    by_contra hlt
    push Not at hlt
    have hlt0 : max 0 (w₂ - ℓ0 0) < max 0 (w₁ - ℓ0 0) := by
      rw [max_eq_right (sub_nonneg.mpr h0_le₂), max_eq_right (sub_nonneg.mpr h0_le₁)]
      linarith
    have hsum_lt :
        ∑ t : Fin T, max 0 (w₂ - ℓ0 t) < ∑ t : Fin T, max 0 (w₁ - ℓ0 t) :=
      Finset.sum_lt_sum (fun t _ ↦ max_le_max_left 0 (by linarith))
        ⟨0, Finset.mem_univ 0, hlt0⟩
    linarith
  have hdiff : L₂ - L₁ = ∑ t : Fin T, (max 0 (w₂ - ℓ0 t) - max 0 (w₁ - ℓ0 t)) := by
    rw [Finset.sum_sub_distrib, hsum₂, hsum₁]
  have hterm_nonneg : ∀ t : Fin T, 0 ≤ max 0 (w₂ - ℓ0 t) - max 0 (w₁ - ℓ0 t) := fun t ↦
    sub_nonneg.mpr (max_le_max_left 0 (by linarith))
  have hterm_le : ∀ t : Fin T, max 0 (w₂ - ℓ0 t) - max 0 (w₁ - ℓ0 t) ≤ w₂ - w₁ := by
    intro t
    have : max 0 (w₂ - ℓ0 t) ≤ max 0 (w₁ - ℓ0 t) + (w₂ - w₁) := by
      refine max_le ?_ ?_
      · linarith [le_max_left (0 : ℝ) (w₁ - ℓ0 t)]
      · linarith [le_max_right (0 : ℝ) (w₁ - ℓ0 t)]
    linarith
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast NeZero.pos T
  constructor
  · rw [div_le_iff₀ hT_pos]
    calc L₂ - L₁
        = ∑ t : Fin T, (max 0 (w₂ - ℓ0 t) - max 0 (w₁ - ℓ0 t)) := hdiff
      _ ≤ ∑ _t : Fin T, (w₂ - w₁) := Finset.sum_le_sum fun t _ ↦ hterm_le t
      _ = (w₂ - w₁) * (T : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  · calc w₂ - w₁
        = max 0 (w₂ - ℓ0 0) - max 0 (w₁ - ℓ0 0) := by
          rw [max_eq_right (sub_nonneg.mpr h0_le₂), max_eq_right (sub_nonneg.mpr h0_le₁)]
          ring
      _ ≤ ∑ t : Fin T, (max 0 (w₂ - ℓ0 t) - max 0 (w₁ - ℓ0 t)) :=
          Finset.single_le_sum (fun t _ ↦ hterm_nonneg t) (Finset.mem_univ 0)
      _ = L₂ - L₁ := hdiff.symm

/-- The water level `wfLevel ℓ0` is strictly increasing on `[0, ∞)`. -/
theorem wfLevel_strictMonoOn {T : ℕ} [NeZero T] {ℓ0 : Fin T → ℝ} (hmono : Monotone ℓ0) :
    StrictMonoOn (wfLevel ℓ0) (Set.Ici 0) := by
  intro L₁ hL₁ L₂ hL₂ hlt
  have hlow := (wfLevel_sub_bounds hmono hL₁ (le_of_lt hlt)).1
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast NeZero.pos T
  have hpos : 0 < (L₂ - L₁) / (T : ℝ) := div_pos (sub_pos.mpr hlt) hT_pos
  linarith

private theorem abs_wfLevel_sub_le {T : ℕ} [NeZero T] {ℓ0 : Fin T → ℝ} (hmono : Monotone ℓ0)
    {L₁ L₂ : ℝ} (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) :
    |wfLevel ℓ0 L₂ - wfLevel ℓ0 L₁| ≤ |L₂ - L₁| := by
  rcases le_total L₁ L₂ with hle | hle
  · have hb := wfLevel_sub_bounds hmono hL₁ hle
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast NeZero.pos T
    have hnonneg : 0 ≤ wfLevel ℓ0 L₂ - wfLevel ℓ0 L₁ :=
      le_trans (div_nonneg (sub_nonneg.mpr hle) hT_pos.le) hb.1
    rw [abs_of_nonneg hnonneg, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hb.2
  · have hb := wfLevel_sub_bounds hmono hL₂ hle
    have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast NeZero.pos T
    have hnonneg : 0 ≤ wfLevel ℓ0 L₁ - wfLevel ℓ0 L₂ :=
      le_trans (div_nonneg (sub_nonneg.mpr hle) hT_pos.le) hb.1
    rw [abs_sub_comm (wfLevel ℓ0 L₂), abs_sub_comm L₂,
      abs_of_nonneg hnonneg, abs_of_nonneg (sub_nonneg.mpr hle)]
    exact hb.2

/-- The water level `wfLevel ℓ0` is continuous on `[0, ∞)` (in fact `1`-Lipschitz). -/
theorem wfLevel_continuousOn {T : ℕ} [NeZero T] {ℓ0 : Fin T → ℝ} (hmono : Monotone ℓ0) :
    ContinuousOn (wfLevel ℓ0) (Set.Ici 0) := by
  have hlip : LipschitzOnWith 1 (wfLevel ℓ0) (Set.Ici 0) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    simpa [Real.dist_eq] using abs_wfLevel_sub_le hmono hy hx
  exact hlip.continuousOn

/-- For each time slot `t`, the optimal charging profile `L ↦ wfProfile ℓ0 L t` is continuous on
`[0, ∞)`. -/
theorem wfProfile_continuousOn {T : ℕ} [NeZero T] {ℓ0 : Fin T → ℝ} (hmono : Monotone ℓ0)
    (t : Fin T) :
    ContinuousOn (fun L ↦ wfProfile ℓ0 L t) (Set.Ici 0) := by
  have hcont : ContinuousOn (fun L ↦ max 0 (wfLevel ℓ0 L - ℓ0 t)) (Set.Ici 0) :=
    ContinuousOn.sup continuousOn_const ((wfLevel_continuousOn hmono).sub continuousOn_const)
  exact hcont.congr fun L hL ↦ wfProfile_eq_max hmono hL t

/-- Exact subgradient inequality for `wfValue`: `2 * wfLevel ℓ0 L₁` is a supporting slope of
`wfValue ℓ0` on `[0, ∞)`. -/
theorem wfValue_sub_ge {T : ℕ} [NeZero T] {ℓ0 : Fin T → ℝ} (hmono : Monotone ℓ0)
    {L₁ L₂ : ℝ} (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) :
    2 * wfLevel ℓ0 L₁ * (L₂ - L₁) ≤ wfValue ℓ0 L₂ - wfValue ℓ0 L₁ := by
  have h := sum_sq_sub_wfValue_ge hmono hL₁ (wfProfile_nonneg hmono hL₂)
  rw [sum_wfProfile, ← wfValue_eq_sum_sq] at h
  have hsq : 0 ≤ ∑ t : Fin T, (wfProfile ℓ0 L₂ t - wfProfile ℓ0 L₁ t) ^ 2 :=
    Finset.sum_nonneg fun t _ ↦ sq_nonneg _
  linarith

/-- Symmetric upper bound accompanying `wfValue_sub_ge`. -/
theorem wfValue_sub_le {T : ℕ} [NeZero T] {ℓ0 : Fin T → ℝ} (hmono : Monotone ℓ0)
    {L₁ L₂ : ℝ} (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) :
    wfValue ℓ0 L₂ - wfValue ℓ0 L₁ ≤ 2 * wfLevel ℓ0 L₂ * (L₂ - L₁) := by
  have h := wfValue_sub_ge hmono hL₂ hL₁
  linarith

/-- The optimal water-filling value function `wfValue ℓ0` is convex on `[0, ∞)`. -/
theorem convexOn_wfValue {T : ℕ} [NeZero T] {ℓ0 : Fin T → ℝ} (hmono : Monotone ℓ0) :
    ConvexOn ℝ (Set.Ici 0) (wfValue ℓ0) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  set z := a * x + b * y
  have hz : 0 ≤ z := add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have hzx := wfValue_sub_ge hmono hz hx
  have hzy := wfValue_sub_ge hmono hz hy
  have hcomb : a * (x - z) + b * (y - z) = 0 := by
    calc a * (x - z) + b * (y - z)
        = (a * x + b * y) - (a + b) * z := by ring
      _ = z - 1 * z := by rw [hab]
      _ = 0 := by ring
  have h1 := mul_le_mul_of_nonneg_left hzx ha
  have h2 := mul_le_mul_of_nonneg_left hzy hb
  have hsum :
      2 * wfLevel ℓ0 z * (a * (x - z) + b * (y - z)) ≤
        a * (wfValue ℓ0 x - wfValue ℓ0 z) + b * (wfValue ℓ0 y - wfValue ℓ0 z) := by
    linarith
  rw [hcomb, mul_zero] at hsum
  have hval :
      a * (wfValue ℓ0 x - wfValue ℓ0 z) + b * (wfValue ℓ0 y - wfValue ℓ0 z) =
        a * wfValue ℓ0 x + b * wfValue ℓ0 y - wfValue ℓ0 z := by
    calc a * (wfValue ℓ0 x - wfValue ℓ0 z) + b * (wfValue ℓ0 y - wfValue ℓ0 z)
        = a * wfValue ℓ0 x + b * wfValue ℓ0 y - (a + b) * wfValue ℓ0 z := by ring
      _ = a * wfValue ℓ0 x + b * wfValue ℓ0 y - 1 * wfValue ℓ0 z := by rw [hab]
      _ = a * wfValue ℓ0 x + b * wfValue ℓ0 y - wfValue ℓ0 z := by ring
  rw [hval] at hsum
  simpa [smul_eq_mul, z] using sub_nonneg.mp hsum

/-- Within `[0, ∞)`, `wfValue ℓ0` has derivative `2 * wfLevel ℓ0 L` at every `L ≥ 0`. -/
theorem hasDerivWithinAt_wfValue {T : ℕ} [NeZero T] {ℓ0 : Fin T → ℝ} (hmono : Monotone ℓ0)
    {L : ℝ} (hL : 0 ≤ L) :
    HasDerivWithinAt (wfValue ℓ0) (2 * wfLevel ℓ0 L) (Set.Ici 0) L := by
  rw [hasDerivWithinAt_iff_tendsto]
  have hbound : ∀ x ∈ Set.Ici (0 : ℝ),
      ‖(x - L)⁻¹ * (wfValue ℓ0 x - wfValue ℓ0 L - (x - L) • (2 * wfLevel ℓ0 L))‖ ≤
        2 * |x - L| := by
    intro x hx
    have hlow := wfValue_sub_ge hmono hL hx
    have hupp := wfValue_sub_le hmono hL hx
    have hrem_nonneg : 0 ≤ wfValue ℓ0 x - wfValue ℓ0 L - (x - L) * (2 * wfLevel ℓ0 L) := by
      linarith
    have hrem_le :
        wfValue ℓ0 x - wfValue ℓ0 L - (x - L) * (2 * wfLevel ℓ0 L) ≤
          2 * |x - L| * |x - L| := by
      have h1 :
          wfValue ℓ0 x - wfValue ℓ0 L - (x - L) * (2 * wfLevel ℓ0 L) ≤
            2 * (wfLevel ℓ0 x - wfLevel ℓ0 L) * (x - L) := by
        linarith
      have h2 :
          (wfLevel ℓ0 x - wfLevel ℓ0 L) * (x - L) ≤
            |wfLevel ℓ0 x - wfLevel ℓ0 L| * |x - L| := by
        calc (wfLevel ℓ0 x - wfLevel ℓ0 L) * (x - L)
            ≤ |(wfLevel ℓ0 x - wfLevel ℓ0 L) * (x - L)| := le_abs_self _
          _ = |wfLevel ℓ0 x - wfLevel ℓ0 L| * |x - L| := abs_mul _ _
      have h3 : |wfLevel ℓ0 x - wfLevel ℓ0 L| ≤ |x - L| := abs_wfLevel_sub_le hmono hL hx
      have h4 : |wfLevel ℓ0 x - wfLevel ℓ0 L| * |x - L| ≤ |x - L| * |x - L| :=
        mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
      linarith
    rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg hrem_nonneg]
    by_cases hne : x - L = 0
    · simp [hne]
    · have habs : 0 < |x - L| := abs_pos.mpr hne
      calc |x - L|⁻¹ * (wfValue ℓ0 x - wfValue ℓ0 L - (x - L) * (2 * wfLevel ℓ0 L))
          ≤ |x - L|⁻¹ * (2 * |x - L| * |x - L|) :=
            mul_le_mul_of_nonneg_left hrem_le (inv_nonneg.mpr habs.le)
        _ = 2 * |x - L| := by field_simp [ne_of_gt habs]
  have htend : Filter.Tendsto (fun x : ℝ ↦ 2 * |x - L|) (nhdsWithin L (Set.Ici 0)) (nhds 0) := by
    have hcont : Continuous (fun x : ℝ ↦ 2 * |x - L|) := by fun_prop
    simpa using (hcont.continuousWithinAt (s := Set.Ici 0) (x := L)).tendsto
  refine squeeze_zero_norm' (a := fun x ↦ 2 * |x - L|) ?_ htend
  filter_upwards [self_mem_nhdsWithin] with x hx
  have h := hbound x hx
  simpa [norm_mul, norm_inv, Real.norm_eq_abs, smul_eq_mul] using h

/-- At every strictly positive `L`, `wfValue ℓ0` has two-sided derivative `2 * wfLevel ℓ0 L`. -/
theorem hasDerivAt_wfValue {T : ℕ} [NeZero T] {ℓ0 : Fin T → ℝ} (hmono : Monotone ℓ0)
    {L : ℝ} (hL : 0 < L) :
    HasDerivAt (wfValue ℓ0) (2 * wfLevel ℓ0 L) L :=
  (hasDerivWithinAt_wfValue hmono hL.le).hasDerivAt (Ici_mem_nhds hL)

/-- The optimal water-filling value function `wfValue ℓ0` is continuous on `[0, ∞)`. -/
theorem wfValue_continuousOn {T : ℕ} [NeZero T] {ℓ0 : Fin T → ℝ} (hmono : Monotone ℓ0) :
    ContinuousOn (wfValue ℓ0) (Set.Ici 0) :=
  fun _ hL ↦ (hasDerivWithinAt_wfValue hmono hL).continuousWithinAt

/-- The scaled value function `x ↦ α * wfValue ℓ0 x` has derivative `lmpPrice ℓ0 α L` within
`[0, ∞)` at every `L ≥ 0`. -/
theorem hasDerivWithinAt_mul_wfValue {T : ℕ} [NeZero T] {ℓ0 : Fin T → ℝ} (hmono : Monotone ℓ0)
    (α : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    HasDerivWithinAt (fun x ↦ α * wfValue ℓ0 x) (lmpPrice ℓ0 α L) (Set.Ici 0) L := by
  have h := (hasDerivWithinAt_wfValue hmono hL).const_mul α
  have heq : α * (2 * wfLevel ℓ0 L) = lmpPrice ℓ0 α L := by
    rw [lmpPrice_def]; ring
  simpa [heq] using h

end OptimalityAndRegularity

section BreakpointsAndLMP

/-- Algebraic identity for the right-hand water-level formula at breakpoint `wfDelta ℓ0 t`. -/
theorem wfDelta_add_cumNonflex_div_succ {T : ℕ} (ℓ0 : Fin T → ℝ) (t : Fin T) :
    (wfDelta ℓ0 t + cumNonflex ℓ0 (t.1 + 1)) / (t.1 + 1 : ℝ) = ℓ0 t := by
  rw [wfDelta_def]
  have hpos : (t.1 + 1 : ℝ) ≠ 0 := by positivity
  field_simp [hpos]
  ring

/-- Algebraic identity for the left-hand water-level formula at breakpoint `wfDelta ℓ0 t` when
`0 < t.1`. -/
theorem wfDelta_add_cumNonflex_div {T : ℕ} (ℓ0 : Fin T → ℝ) {t : Fin T} (ht : 0 < t.1) :
    (wfDelta ℓ0 t + cumNonflex ℓ0 t.1) / (t.1 : ℝ) = ℓ0 t := by
  rw [wfDelta_def, cumNonflex_succ ℓ0 t.2]
  have hpos : (t.1 : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt ht
  field_simp [hpos]
  ring

/-- At every breakpoint `wfDelta ℓ0 t`, the water level equals `ℓ0 t`. -/
theorem wfLevel_at_delta {T : ℕ} [NeZero T] {ℓ0 : Fin T → ℝ} (hmono : Monotone ℓ0) (t : Fin T) :
    wfLevel ℓ0 (wfDelta ℓ0 t) = ℓ0 t := by
  set L := wfDelta ℓ0 t
  have hL : 0 ≤ L := wfDelta_nonneg hmono t
  set w := wfLevel ℓ0 L
  have h0_w : ℓ0 0 ≤ w := wfLevel_ge_of_lt hmono hL (wfSlotCount_pos ℓ0 L)
  have h0_t : ℓ0 0 ≤ ℓ0 t := hmono (Fin.zero_le t)
  have hsum_w : ∑ s : Fin T, max 0 (w - ℓ0 s) = L := sum_max_eq_self hmono hL
  have hsum_t : ∑ s : Fin T, max 0 (ℓ0 t - ℓ0 s) = L := by
    have hterm : ∀ s : Fin T,
        max 0 (ℓ0 t - ℓ0 s) = if s.1 < t.1 + 1 then ℓ0 t - ℓ0 s else 0 := by
      intro s
      split_ifs with hs
      · have hle : s ≤ t := Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp hs)
        exact max_eq_right (sub_nonneg.mpr (hmono hle))
      · have hle : t ≤ s := Fin.mk_le_mk.mpr (by omega)
        exact max_eq_left (sub_nonpos.mpr (hmono hle))
    simp_rw [hterm]
    exact (wfDelta_eq_sum ℓ0 t).symm
  rcases lt_trichotomy w (ℓ0 t) with hlt | heq | hgt
  · have hlt0 : max 0 (w - ℓ0 0) < max 0 (ℓ0 t - ℓ0 0) := by
      rw [max_eq_right (sub_nonneg.mpr h0_w), max_eq_right (sub_nonneg.mpr h0_t)]
      linarith
    have hsum_lt :
        ∑ s : Fin T, max 0 (w - ℓ0 s) < ∑ s : Fin T, max 0 (ℓ0 t - ℓ0 s) :=
      Finset.sum_lt_sum (fun s _ ↦ max_le_max_left 0 (by linarith))
        ⟨0, Finset.mem_univ 0, hlt0⟩
    linarith
  · exact heq
  · have hlt0 : max 0 (ℓ0 t - ℓ0 0) < max 0 (w - ℓ0 0) := by
      rw [max_eq_right (sub_nonneg.mpr h0_t), max_eq_right (sub_nonneg.mpr h0_w)]
      linarith
    have hsum_lt :
        ∑ s : Fin T, max 0 (ℓ0 t - ℓ0 s) < ∑ s : Fin T, max 0 (w - ℓ0 s) :=
      Finset.sum_lt_sum (fun s _ ↦ max_le_max_left 0 (by linarith))
        ⟨0, Finset.mem_univ 0, hlt0⟩
    linarith

/-- Continuity of the Locational Marginal Price on `[0, ∞)`. -/
theorem lmpPrice_continuousOn {T : ℕ} [NeZero T] {ℓ0 : Fin T → ℝ} (hmono : Monotone ℓ0)
    (α : ℝ) :
    ContinuousOn (lmpPrice ℓ0 α) (Set.Ici 0) := by
  have h : ContinuousOn (fun L ↦ 2 * α * wfLevel ℓ0 L) (Set.Ici 0) :=
    (wfLevel_continuousOn hmono).const_mul (2 * α)
  exact h.congr fun L _ ↦ lmpPrice_def ℓ0 α L

/-- The Locational Marginal Price is nondecreasing on `[0, ∞)` for any nonnegative `α`. -/
theorem lmpPrice_monotoneOn {T : ℕ} [NeZero T] {ℓ0 : Fin T → ℝ} (hmono : Monotone ℓ0)
    {α : ℝ} (hα : 0 ≤ α) :
    MonotoneOn (lmpPrice ℓ0 α) (Set.Ici 0) := by
  intro L₁ hL₁ L₂ hL₂ hle
  rw [lmpPrice_def, lmpPrice_def]
  exact mul_le_mul_of_nonneg_left
    ((wfLevel_strictMonoOn hmono).monotoneOn hL₁ hL₂ hle) (by linarith)

/-- The Locational Marginal Price is strictly increasing on `[0, ∞)` for any strictly positive
`α`. -/
theorem lmpPrice_strictMonoOn {T : ℕ} [NeZero T] {ℓ0 : Fin T → ℝ} (hmono : Monotone ℓ0)
    {α : ℝ} (hα : 0 < α) :
    StrictMonoOn (lmpPrice ℓ0 α) (Set.Ici 0) := by
  intro L₁ hL₁ L₂ hL₂ hlt
  rw [lmpPrice_def, lmpPrice_def]
  exact mul_lt_mul_of_pos_left (wfLevel_strictMonoOn hmono hL₁ hL₂ hlt) (by linarith)

/-- Nonnegativity of the Locational Marginal Price when `0 ≤ α`, `0 ≤ L`, and `ℓ0` is pointwise
nonnegative. -/
theorem lmpPrice_nonneg {T : ℕ} [NeZero T] {ℓ0 : Fin T → ℝ} (hℓ0 : ∀ t, 0 ≤ ℓ0 t)
    {α L : ℝ} (hα : 0 ≤ α) (hL : 0 ≤ L) :
    0 ≤ lmpPrice ℓ0 α L := by
  rw [lmpPrice_def]
  exact mul_nonneg (by linarith) (wfLevel_nonneg hℓ0 hL)

/-- At `α = 0`, the Locational Marginal Price vanishes identically and is not strictly increasing
on `[0, ∞)`. -/
theorem not_strictMonoOn_lmpPrice_zero {T : ℕ} [NeZero T] (ℓ0 : Fin T → ℝ) :
    ¬ StrictMonoOn (lmpPrice ℓ0 0) (Set.Ici 0) := by
  intro h
  have hlt := h (Set.mem_Ici.mpr le_rfl) (by simp : (1 : ℝ) ∈ Set.Ici 0) zero_lt_one
  simp at hlt

end BreakpointsAndLMP

end Papers.arxiv_2012_06392
