module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiashuo Jiang, Jiawei Zhang, "Online
   Resource Allocation with Stochastic Resource Consumption", arXiv:2012.07933v2,
   https://arxiv.org/abs/2012.07933. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_07933.Problem
public import Papers.arxiv_2012_07933.ProphetBound
public import Papers.arxiv_2012_07933.Thresholds

/-!
# Adaptive Threshold Policy (`ATP₁`) for Finite-Support Rewards

This module defines the adaptive threshold policy (`atp1Policy`, Algorithm 1) from
Section 3.3 of Jiang and Zhang (`arXiv:2012.07933v2`) and proves its measurability and pathwise
capacity feasibility under any capacity split `IsCapSplit c cStart`.

## Main declarations

* `atp1SubStep`, `atp1Step`, `atp1State`, `atp1Choice`: sub-problem and full step transitions,
  prefix state trajectory, and per-period decision rule.
* `measurableSet_atp1SubStep_fst`, `measurable_atp1SubStep_snd`, `measurableSet_atp1Step_fst`,
  `measurable_atp1Step_snd`: Borel measurability of the single-step policy transitions.
* `atp1Policy`, `atp1Policy_assign_eq`, `atp1Policy_isFeasible`: non-anticipating `OnlinePolicy`
  realizing Algorithm 1 and proof of pathwise capacity feasibility.

## Source correspondence

* Section 3.3, Algorithm 1 (`arXiv:2012.07933v2`).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2012_07933

/-! ### Algorithm 1: Adaptive Threshold Policy (`ATP₁`) -/

/-- Single-subproblem transition for type `i` with `rem` remaining periods, remaining capacity row
`cRow : Fin m → ℝ`, and scalar size `u : ℝ`. Selects the smallest rank `k : Fin m` in the sorted
reward order `subLPOrder M i` whose capacity is nonnegative and for which `u` lies below the
truncated threshold `min (cRow (subLPOrder M i k) / M.b i (subLPOrder M i k)) (subLPThreshold ...)`,
updating that resource's capacity when accepted. -/
noncomputable def atp1SubStep {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n) (rem : ℕ)
    (cRow : Fin m → ℝ) (u : ℝ) : Option (Fin m) × (Fin m → ℝ) := by
  classical
  exact
    if 0 ≤ u then
      let cand : Finset (Fin m) := Finset.univ.filter fun k ↦
        0 ≤ cRow (subLPOrder M i k) ∧
          ENNReal.ofReal u ≤
            min (ENNReal.ofReal (cRow (subLPOrder M i k) / M.b i (subLPOrder M i k)))
              (subLPThreshold M i rem cRow (k.1 + 1))
      if h : cand.Nonempty then
        let j := subLPOrder M i (cand.min' h)
        (some j, Function.update cRow j (cRow j - M.b i j * u))
      else
        (none, cRow)
    else
      (none, cRow)

/-- One-step transition of the adaptive threshold policy `ATP₁` given remaining periods `rem`,
remaining capacity matrix `cState : Fin n → Fin m → ℝ`, and arriving request `req : Request m`. -/
noncomputable def atp1Step {m n : ℕ} (M : FiniteRewardModel m n) (rem : ℕ)
    (cState : Fin n → Fin m → ℝ) (req : Request m) :
    Option (Fin m) × (Fin n → Fin m → ℝ) := by
  classical
  exact
    if hm : 0 < m then
      if hi : ∃ i : Fin n, req.1 = M.r i then
        let i := hi.choose
        let u := req.2 ⟨0, hm⟩ / M.b i ⟨0, hm⟩
        if 0 ≤ u ∧ ∀ j : Fin m, req.2 j = M.b i j * u then
          let step := atp1SubStep M i rem (cState i) u
          (step.1, Function.update cState i step.2)
        else
          (none, cState)
      else
        (none, cState)
    else
      (none, cState)

/-- Unfolding lemma for `atp1SubStep`. -/
theorem atp1SubStep_def {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n) (rem : ℕ)
    (cRow : Fin m → ℝ) (u : ℝ) :
    atp1SubStep M i rem cRow u = by
      classical
      exact
        if 0 ≤ u then
          let cand : Finset (Fin m) := Finset.univ.filter fun k ↦
            0 ≤ cRow (subLPOrder M i k) ∧
              ENNReal.ofReal u ≤
                min (ENNReal.ofReal (cRow (subLPOrder M i k) / M.b i (subLPOrder M i k)))
                  (subLPThreshold M i rem cRow (k.1 + 1))
          if h : cand.Nonempty then
            let j := subLPOrder M i (cand.min' h)
            (some j, Function.update cRow j (cRow j - M.b i j * u))
          else
            (none, cRow)
        else
          (none, cRow) := (rfl)

/-- Unfolding lemma for `atp1Step`. -/
theorem atp1Step_def {m n : ℕ} (M : FiniteRewardModel m n) (rem : ℕ)
    (cState : Fin n → Fin m → ℝ) (req : Request m) :
    atp1Step M rem cState req = by
      classical
      exact
        if hm : 0 < m then
          if hi : ∃ i : Fin n, req.1 = M.r i then
            let i := hi.choose
            let u := req.2 ⟨0, hm⟩ / M.b i ⟨0, hm⟩
            if 0 ≤ u ∧ ∀ j : Fin m, req.2 j = M.b i j * u then
              let step := atp1SubStep M i rem (cState i) u
              (step.1, Function.update cState i step.2)
            else
              (none, cState)
          else
            (none, cState)
        else
          (none, cState) := (rfl)

/-- Candidate predicate selecting rank `k : Fin m` in `atp1SubStep`: the remaining capacity is
nonnegative and `u` is bounded above by both the normalized capacity and the sub-LP threshold. -/
def subStepCandPred {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n) (rem : ℕ)
    (cRow : Fin m → ℝ) (u : ℝ) (k : Fin m) : Prop :=
  0 ≤ cRow (subLPOrder M i k) ∧
    ENNReal.ofReal u ≤
      min (ENNReal.ofReal (cRow (subLPOrder M i k) / M.b i (subLPOrder M i k)))
        (subLPThreshold M i rem cRow (k.1 + 1))

/-- Characterization of `subStepCandPred`. -/
theorem subStepCandPred_iff {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n) (rem : ℕ)
    (cRow : Fin m → ℝ) (u : ℝ) (k : Fin m) :
    subStepCandPred M i rem cRow u k ↔
      0 ≤ cRow (subLPOrder M i k) ∧
        ENNReal.ofReal u ≤
          min (ENNReal.ofReal (cRow (subLPOrder M i k) / M.b i (subLPOrder M i k)))
            (subLPThreshold M i rem cRow (k.1 + 1)) :=
  (Iff.rfl)

/-- Characterization of `(atp1SubStep M i rem cRow u).1 = some j`. -/
theorem atp1SubStep_fst_eq_some_iff {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n)
    (rem : ℕ) (cRow : Fin m → ℝ) (u : ℝ) (j : Fin m) :
    (atp1SubStep M i rem cRow u).1 = some j ↔
      0 ≤ u ∧ subStepCandPred M i rem cRow u ((subLPOrder M i).symm j) ∧
        ∀ k' < (subLPOrder M i).symm j, ¬ subStepCandPred M i rem cRow u k' := by
  classical
  rw [atp1SubStep_def]
  by_cases hu : 0 ≤ u
  · simp only [hu, ↓reduceIte, true_and]; split_ifs with h
    · simp only [Option.some.injEq]
      refine ⟨fun hj ↦ ?_, fun ⟨hj_pred, hlt⟩ ↦ ?_⟩
      · have hmin : Finset.min' _ h = (subLPOrder M i).symm j := by
          rw [← hj, Equiv.symm_apply_apply]
        have hmem := (Finset.mem_filter.mp (Finset.min'_mem _ h)).2; rw [hmin] at hmem
        refine ⟨by simpa [subStepCandPred] using hmem, fun k' hk' hk'_p ↦ ?_⟩
        have hk'_mem : k' ∈ Finset.univ.filter fun k ↦
            0 ≤ cRow (subLPOrder M i k) ∧
              ENNReal.ofReal u ≤
                min (ENNReal.ofReal (cRow (subLPOrder M i k) / M.b i (subLPOrder M i k)))
                  (subLPThreshold M i rem cRow (k.1 + 1)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'_p⟩
        exact (not_le_of_gt hk') (hmin ▸ Finset.min'_le _ k' hk'_mem)
      · have hj_mem : (subLPOrder M i).symm j ∈ Finset.univ.filter fun k ↦
            0 ≤ cRow (subLPOrder M i k) ∧
              ENNReal.ofReal u ≤
                min (ENNReal.ofReal (cRow (subLPOrder M i k) / M.b i (subLPOrder M i k)))
                  (subLPThreshold M i rem cRow (k.1 + 1)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_pred⟩
        have hle1 : Finset.min' _ h ≤ (subLPOrder M i).symm j := Finset.min'_le _ _ hj_mem
        have hle2 : (subLPOrder M i).symm j ≤ Finset.min' _ h := by
          by_contra hlt'; push Not at hlt'
          exact hlt _ hlt' (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
        rw [le_antisymm hle1 hle2, Equiv.apply_symm_apply]
    · simp only [false_iff, not_and]
      exact fun hj_p _ ↦ h ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_p⟩⟩
  · simp [hu]

/-- Characterization of rejection `(atp1SubStep M i rem cRow u).1 = none`. -/
theorem atp1SubStep_fst_eq_none_iff {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n)
    (rem : ℕ) (cRow : Fin m → ℝ) (u : ℝ) :
    (atp1SubStep M i rem cRow u).1 = none ↔
      u < 0 ∨ ∀ k : Fin m, ¬ subStepCandPred M i rem cRow u k := by
  classical
  rw [atp1SubStep_def]
  by_cases hu : 0 ≤ u
  · simp only [hu, ↓reduceIte, not_lt.mpr hu, false_or]; split_ifs with h
    · exact ⟨by simp, fun hall ↦ let ⟨k, hk⟩ := h; hall k (Finset.mem_filter.mp hk).2⟩
    · exact ⟨fun _ k hk ↦ h ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩, fun _ ↦ rfl⟩
  · simp [hu, lt_of_not_ge hu]

/-- Coordinate formula for the updated capacity row returned by `atp1SubStep`. -/
theorem atp1SubStep_snd_apply {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n) (rem : ℕ)
    (cRow : Fin m → ℝ) (u : ℝ) (j : Fin m) :
    (atp1SubStep M i rem cRow u).2 j =
      if (atp1SubStep M i rem cRow u).1 = some j then cRow j - M.b i j * u else cRow j := by
  classical
  rw [atp1SubStep_def]
  by_cases hu : 0 ≤ u
  · simp only [eq_true hu, ↓reduceIte]
    by_cases h : (Finset.univ.filter fun k ↦
        0 ≤ cRow (subLPOrder M i k) ∧
          ENNReal.ofReal u ≤
            min (ENNReal.ofReal (cRow (subLPOrder M i k) / M.b i (subLPOrder M i k)))
              (subLPThreshold M i rem cRow (k.1 + 1))).Nonempty
    · simp only [eq_true h, ↓reduceDIte, Function.update_apply, Option.some.injEq, eq_comm]
      split_ifs with hj <;> [subst hj; skip] <;> rfl
    · simp only [eq_false h, ↓reduceDIte, reduceCtorEq, ite_false]
  · simp [hu]

/-- When `atp1SubStep` accepts onto resource `j`, we have `0 ≤ u`, `M.b i j * u ≤ cRow j`, and
explicit subtraction on coordinate `j`. -/
theorem atp1SubStep_le {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n) (rem : ℕ)
    (cRow : Fin m → ℝ) (u : ℝ) (j : Fin m) :
    (atp1SubStep M i rem cRow u).1 = some j →
      0 ≤ u ∧ M.b i j * u ≤ cRow j ∧
        (atp1SubStep M i rem cRow u).2 j = cRow j - M.b i j * u := by
  intro h; obtain ⟨hu, hpred, _⟩ := (atp1SubStep_fst_eq_some_iff M i rem cRow u j).mp h
  have h1 := hpred.1; have h2 := hpred.2; rw [Equiv.apply_symm_apply] at h1 h2
  have hle : u ≤ cRow j / M.b i j :=
    (ENNReal.ofReal_le_ofReal_iff (div_nonneg h1 (M.b_pos i j).le)).mp (h2.trans (min_le_left _ _))
  refine ⟨hu, ?_, by rw [atp1SubStep_snd_apply, h]; simp⟩
  rw [mul_comm]; exact (le_div_iff₀ (M.b_pos i j)).mp hle

/-- `atp1SubStep` preserves coordinatewise nonnegativity of the capacity row. -/
theorem atp1SubStep_nonneg {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n) (rem : ℕ)
    {cRow : Fin m → ℝ} (hc : ∀ j, 0 ≤ cRow j) (u : ℝ) (j : Fin m) :
    0 ≤ (atp1SubStep M i rem cRow u).2 j := by
  rw [atp1SubStep_snd_apply]; split_ifs with h
  · linarith [(atp1SubStep_le M i rem cRow u j h).2.1]
  · exact hc j

/-- Coordinate formula for the updated capacity matrix returned by `atp1Step`. -/
theorem atp1Step_snd_apply {m n : ℕ} (M : FiniteRewardModel m n) (rem : ℕ)
    (cState : Fin n → Fin m → ℝ) (req : Request m) (i' : Fin n) (j : Fin m) :
    (atp1Step M rem cState req).2 i' j =
      if req.1 = M.r i' ∧ (atp1Step M rem cState req).1 = some j then
        cState i' j - req.2 j
      else cState i' j := by
  classical
  rw [atp1Step_def]
  by_cases hm : 0 < m
  · simp only [eq_true hm, ↓reduceDIte]
    by_cases hi : ∃ i : Fin n, req.1 = M.r i
    · have hi_eq : hi.choose = i' ↔ req.1 = M.r i' :=
        ⟨fun h ↦ h ▸ hi.choose_spec, fun h ↦ M.r_inj (hi.choose_spec.symm.trans h)⟩
      simp only [eq_true hi, ↓reduceDIte]
      by_cases hu : 0 ≤ req.2 ⟨0, hm⟩ / M.b hi.choose ⟨0, hm⟩ ∧
          ∀ k, req.2 k = M.b hi.choose k * (req.2 ⟨0, hm⟩ / M.b hi.choose ⟨0, hm⟩)
      · simp only [eq_true hu, ↓reduceIte]
        by_cases hii' : hi.choose = i'
        · subst hii'; rw [Function.update_self, atp1SubStep_snd_apply, hu.2 j]
          split_ifs with h1 h2 h2
          · rfl
          · exact absurd ⟨hi.choose_spec, h1⟩ h2
          · exact absurd h2.2 h1
          · rfl
        · rw [Function.update_of_ne (Ne.symm hii')]; simp [mt hi_eq.mpr hii']
      · simp only [eq_false hu, ↓reduceIte, reduceCtorEq, and_false]
    · simp [hi, show ¬ req.1 = M.r i' from fun h ↦ hi ⟨i', h⟩]
  · simp [hm]

/-- `atp1Step` preserves coordinatewise nonnegativity of the capacity matrix. -/
theorem atp1Step_nonneg {m n : ℕ} (M : FiniteRewardModel m n) (rem : ℕ)
    {cState : Fin n → Fin m → ℝ} (hc : ∀ i j, 0 ≤ cState i j) (req : Request m)
    (i : Fin n) (j : Fin m) :
    0 ≤ (atp1Step M rem cState req).2 i j := by
  classical
  rw [atp1Step_def]
  by_cases hm : 0 < m
  · simp only [eq_true hm, ↓reduceDIte]
    by_cases hi : ∃ i : Fin n, req.1 = M.r i
    · simp only [eq_true hi, ↓reduceDIte]
      by_cases hu : 0 ≤ req.2 ⟨0, hm⟩ / M.b hi.choose ⟨0, hm⟩ ∧
          ∀ k, req.2 k = M.b hi.choose k * (req.2 ⟨0, hm⟩ / M.b hi.choose ⟨0, hm⟩)
      · simp only [eq_true hu, ↓reduceIte]; by_cases hii : hi.choose = i
        · subst hii; rw [Function.update_self]; exact atp1SubStep_nonneg M _ rem (hc _) _ j
        · rw [Function.update_of_ne (Ne.symm hii)]; exact hc i j
      · simp only [eq_false hu, ↓reduceIte]; exact hc i j
    · simp only [eq_false hi, ↓reduceDIte]; exact hc i j
  · simp only [eq_false hm, ↓reduceDIte]; exact hc i j

/-- When `req.1 ≠ M.r i`, `atp1Step` leaves the `i`-th capacity row unchanged. -/
theorem atp1Step_row_of_ne {m n : ℕ} (M : FiniteRewardModel m n) (rem : ℕ)
    (cState : Fin n → Fin m → ℝ) (req : Request m) {i : Fin n} (hne : req.1 ≠ M.r i) :
    (atp1Step M rem cState req).2 i = cState i := by
  ext j; rw [atp1Step_snd_apply]; simp [hne]

/-- On an arriving type-`i` request `(M.r i, fun j ↦ M.b i j * u)` with `0 ≤ u` and `0 < m`,
`atp1Step` reduces to `atp1SubStep` on row `i`. -/
theorem atp1Step_row_of_eq {m n : ℕ} (M : FiniteRewardModel m n) (rem : ℕ)
    (cState : Fin n → Fin m → ℝ) (i : Fin n) {u : ℝ} (hu : 0 ≤ u) (hm : 0 < m) :
    let req : Request m := (M.r i, fun j ↦ M.b i j * u)
    (atp1Step M rem cState req).1 = (atp1SubStep M i rem (cState i) u).1 ∧
      (atp1Step M rem cState req).2 i = (atp1SubStep M i rem (cState i) u).2 := by
  classical
  dsimp only
  have hi : ∃ i' : Fin n, M.r i = M.r i' := ⟨i, rfl⟩
  have hu_eq : (M.b i ⟨0, hm⟩ * u) / M.b i ⟨0, hm⟩ = u :=
    mul_div_cancel_left₀ u (M.b_pos i ⟨0, hm⟩).ne'
  rw [atp1Step_def]; simp only [eq_true hm, ↓reduceDIte, eq_true hi, M.r_inj hi.choose_spec.symm]
  simp_rw [hu_eq]; simp [hu]

/-- Sequential state trajectory of `atp1Step` along a prefix of `s` requests over horizon `T`. -/
noncomputable def atp1State {m n : ℕ} (M : FiniteRewardModel m n) (T : ℕ)
    (cStart : Fin n → Fin m → ℝ) : ∀ s : ℕ, (Fin s → Request m) → (Fin n → Fin m → ℝ)
  | 0, _ => cStart
  | s + 1, hs =>
    (atp1Step M (T - s) (atp1State M T cStart s (fun a ↦ hs a.castSucc)) (hs (Fin.last s))).2

/-- Unfolding lemma for `atp1State` at `0`. -/
@[simp]
theorem atp1State_zero {m n : ℕ} (M : FiniteRewardModel m n) (T : ℕ)
    (cStart : Fin n → Fin m → ℝ) (hs : Fin 0 → Request m) :
    atp1State M T cStart 0 hs = cStart := (rfl)

/-- Unfolding lemma for `atp1State` at `s + 1`. -/
@[simp]
theorem atp1State_succ {m n : ℕ} (M : FiniteRewardModel m n) (T : ℕ)
    (cStart : Fin n → Fin m → ℝ) (s : ℕ) (hs : Fin (s + 1) → Request m) :
    atp1State M T cStart (s + 1) hs =
      (atp1Step M (T - s) (atp1State M T cStart s (fun a ↦ hs a.castSucc))
        (hs (Fin.last s))).2 := (rfl)

/-- Shifting `atp1State` across one initial step. -/
theorem atp1State_succ_tail {m n T s : ℕ} (M : FiniteRewardModel m n)
    (cStart : Fin n → Fin m → ℝ) (h : Fin (s + 1) → Request m) :
    atp1State M (T + 1) cStart (s + 1) h =
      atp1State M T (atp1Step M (T + 1) cStart (h 0)).2 s (fun a ↦ h a.succ) := by
  induction s with
  | zero => simp only [atp1State_succ, atp1State_zero, Nat.sub_zero]; rfl
  | succ s ih =>
    conv_lhs => rw [atp1State_succ]
    conv_rhs => rw [atp1State_succ]
    rw [show T + 1 - (s + 1) = T - s from by omega, ih (fun a ↦ h a.castSucc)]; rfl

/-- Resource choice `Option (Fin m)` selected by the adaptive threshold policy `ATP₁` at period
`t : Fin T` given prefix `h : Fin (t.1 + 1) → Request m`. -/
noncomputable def atp1Choice {m n : ℕ} (M : FiniteRewardModel m n) (cStart : Fin n → Fin m → ℝ)
    (T : ℕ) (t : Fin T) (h : Fin (t.1 + 1) → Request m) : Option (Fin m) :=
  (atp1Step M (T - t.1) (atp1State M T cStart t.1 (fun a ↦ h a.castSucc)) (h (Fin.last t.1))).1

/-- Unfolding lemma for `atp1Choice`. -/
theorem atp1Choice_def {m n : ℕ} (M : FiniteRewardModel m n) (cStart : Fin n → Fin m → ℝ)
    (T : ℕ) (t : Fin T) (h : Fin (t.1 + 1) → Request m) :
    atp1Choice M cStart T t h =
      (atp1Step M (T - t.1) (atp1State M T cStart t.1 (fun a ↦ h a.castSucc))
        (h (Fin.last t.1))).1 := (rfl)

private lemma measurable_subLPThreshold {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n)
    (rem k : ℕ) : Measurable (fun cRow : Fin m → ℝ ↦ subLPThreshold M i rem cRow k) := by
  simp_rw [subLPThreshold_def]; split_ifs
  · exact measurable_const
  · exact measurable_const
  · exact (thresholdFun_mono (M.sizeLaw i)).measurable.comp
      (continuous_subLPCapTarget M i rem k).measurable

private lemma measurableSet_subStepCandPred {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n)
    (rem : ℕ) (k : Fin m) :
    MeasurableSet {p : (Fin m → ℝ) × ℝ | subStepCandPred M i rem p.1 p.2 k} := by
  simp only [subStepCandPred, Set.ofPred_and]
  refine (measurableSet_le measurable_const
    ((measurable_pi_apply (subLPOrder M i k)).comp measurable_fst)).inter ?_
  exact measurableSet_le (ENNReal.measurable_ofReal.comp measurable_snd)
    ((ENNReal.measurable_ofReal.comp
      (((measurable_pi_apply (subLPOrder M i k)).comp measurable_fst).div_const _)).min
      ((measurable_subLPThreshold M i rem (k.1 + 1)).comp measurable_fst))

/-- The first-coordinate choice event `{p | (atp1SubStep M i rem p.1 p.2).1 = opt}` is Borel
measurable on `(Fin m → ℝ) × ℝ` for every `opt : Option (Fin m)`. -/
theorem measurableSet_atp1SubStep_fst {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n)
    (rem : ℕ) (opt : Option (Fin m)) :
    MeasurableSet {p : (Fin m → ℝ) × ℝ | (atp1SubStep M i rem p.1 p.2).1 = opt} := by
  have hC : ∀ k : Fin m, MeasurableSet {p : (Fin m → ℝ) × ℝ | subStepCandPred M i rem p.1 p.2 k} :=
    measurableSet_subStepCandPred M i rem
  cases opt with
  | none =>
    rw [show {p : (Fin m → ℝ) × ℝ | (atp1SubStep M i rem p.1 p.2).1 = none} =
        {p | p.2 < 0} ∪ ⋂ k : Fin m, {p | subStepCandPred M i rem p.1 p.2 k}ᶜ by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iInter, Set.mem_compl_iff]
      exact atp1SubStep_fst_eq_none_iff M i rem p.1 p.2]
    exact (measurableSet_lt measurable_snd measurable_const).union
      (MeasurableSet.iInter fun k ↦ (hC k).compl)
  | some j =>
    let k := (subLPOrder M i).symm j
    rw [show {p : (Fin m → ℝ) × ℝ | (atp1SubStep M i rem p.1 p.2).1 = some j} =
        {p | 0 ≤ p.2} ∩ {p | subStepCandPred M i rem p.1 p.2 k} ∩
          ⋂ k' < k, {p | subStepCandPred M i rem p.1 p.2 k'}ᶜ by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff,
        and_assoc]
      exact atp1SubStep_fst_eq_some_iff M i rem p.1 p.2 j]
    exact ((measurableSet_le measurable_const measurable_snd).inter (hC k)).inter
      (MeasurableSet.iInter fun k' ↦ MeasurableSet.iInter fun _ ↦ (hC k').compl)

/-- The updated capacity state `(cRow, u) ↦ (atp1SubStep M i rem cRow u).2` is Borel
measurable. -/
theorem measurable_atp1SubStep_snd {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n) (rem : ℕ) :
    Measurable (fun p : (Fin m → ℝ) × ℝ ↦ (atp1SubStep M i rem p.1 p.2).2) := by
  refine Measurable.of_eval fun j ↦ ?_
  rw [show (fun p : (Fin m → ℝ) × ℝ ↦ (atp1SubStep M i rem p.1 p.2).2 j) =
      fun p ↦ if p ∈ {p : (Fin m → ℝ) × ℝ | (atp1SubStep M i rem p.1 p.2).1 = some j} then
        p.1 j - M.b i j * p.2 else p.1 j from
    funext fun p ↦ atp1SubStep_snd_apply M i rem p.1 p.2 j]
  exact Measurable.ite (measurableSet_atp1SubStep_fst M i rem (some j))
    (((measurable_pi_apply j).comp measurable_fst).sub (measurable_const.mul measurable_snd))
    ((measurable_pi_apply j).comp measurable_fst)

private def stepMatchSet {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n) :
    Set ((Fin n → Fin m → ℝ) × Request m) :=
  {p | 0 < m ∧ p.2.1 = M.r i ∧ if hm : 0 < m then
    let u := p.2.2 ⟨0, hm⟩ / M.b i ⟨0, hm⟩; 0 ≤ u ∧ ∀ j : Fin m, p.2.2 j = M.b i j * u
  else False}

private lemma measurableSet_stepMatchSet {m n : ℕ} (M : FiniteRewardModel m n) (i : Fin n) :
    MeasurableSet (stepMatchSet M i) := by
  by_cases hm : 0 < m
  · let uFn : ((Fin n → Fin m → ℝ) × Request m) → ℝ := fun p ↦ p.2.2 ⟨0, hm⟩ / M.b i ⟨0, hm⟩
    have huFn : Measurable uFn :=
      ((measurable_pi_apply (⟨0, hm⟩ : Fin m)).comp
        (measurable_snd.comp measurable_snd)).div_const _
    have h1 : MeasurableSet {p : (Fin n → Fin m → ℝ) × Request m | p.2.1 = M.r i} := by
      rw [show {p : (Fin n → Fin m → ℝ) × Request m | p.2.1 = M.r i} =
          ⋂ j : Fin m, {p | p.2.1 j = M.r i j} by ext p; simp [funext_iff]]
      exact MeasurableSet.iInter fun j ↦ measurableSet_eq_fun
        ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)) measurable_const
    have h3 : MeasurableSet {p : (Fin n → Fin m → ℝ) × Request m |
        ∀ j : Fin m, p.2.2 j = M.b i j * uFn p} := by
      rw [show {p : (Fin n → Fin m → ℝ) × Request m | ∀ j : Fin m, p.2.2 j = M.b i j * uFn p} =
          ⋂ j : Fin m, {p | p.2.2 j = M.b i j * uFn p} by ext p; simp]
      exact MeasurableSet.iInter fun j ↦ measurableSet_eq_fun
        ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd))
        (measurable_const.mul huFn)
    rw [show stepMatchSet M i = {p | p.2.1 = M.r i} ∩ {p | 0 ≤ uFn p} ∩
        {p | ∀ j : Fin m, p.2.2 j = M.b i j * uFn p} by
      ext p; simp [stepMatchSet, hm, uFn, and_assoc]]
    exact (h1.inter (measurableSet_le measurable_const huFn)).inter h3
  · rw [show stepMatchSet M i = ∅ by ext p; simp [stepMatchSet, hm]]; exact MeasurableSet.empty

private lemma atp1Step_fst_eq_some_iff {m n : ℕ} (M : FiniteRewardModel m n) (rem : ℕ)
    (cState : Fin n → Fin m → ℝ) (req : Request m) (j : Fin m) :
    (atp1Step M rem cState req).1 = some j ↔
      ∃ i : Fin n, (cState, req) ∈ stepMatchSet M i ∧
        if hm : 0 < m then
          (atp1SubStep M i rem (cState i) (req.2 ⟨0, hm⟩ / M.b i ⟨0, hm⟩)).1 = some j
        else False := by
  classical
  rw [atp1Step_def]
  by_cases hm : 0 < m
  · simp only [eq_true hm, ↓reduceDIte]
    by_cases hi : ∃ i : Fin n, req.1 = M.r i
    · simp only [eq_true hi, ↓reduceDIte]
      refine ⟨fun hstep ↦ ?_, fun ⟨i, hmem, hsub⟩ ↦ ?_⟩
      · by_cases hu : 0 ≤ req.2 ⟨0, hm⟩ / M.b hi.choose ⟨0, hm⟩ ∧
            ∀ j, req.2 j = M.b hi.choose j * (req.2 ⟨0, hm⟩ / M.b hi.choose ⟨0, hm⟩)
        · simp only [eq_true hu, ↓reduceIte] at hstep
          exact ⟨hi.choose, ⟨hm, hi.choose_spec, by simpa [hm] using hu⟩, hstep⟩
        · simp [hu] at hstep
      · have hii : hi.choose = i := M.r_inj (hi.choose_spec.symm.trans hmem.2.1)
        subst hii; have hu := hmem.2.2; simp only [eq_true hm, ↓reduceDIte] at hu hsub
        simp only [eq_true hu, ↓reduceIte, hsub]
    · simp only [hi, ↓reduceDIte, reduceCtorEq, false_iff, not_exists, not_and]
      exact fun i hmem _ ↦ hi ⟨i, hmem.2.1⟩
  · simp [hm, stepMatchSet]

/-- The first-coordinate choice event `{p | (atp1Step M rem p.1 p.2).1 = opt}` is Borel
measurable on `(Fin n → Fin m → ℝ) × Request m` for every `opt : Option (Fin m)`. -/
theorem measurableSet_atp1Step_fst {m n : ℕ} (M : FiniteRewardModel m n) (rem : ℕ)
    (opt : Option (Fin m)) :
    MeasurableSet {p : (Fin n → Fin m → ℝ) × Request m | (atp1Step M rem p.1 p.2).1 = opt} := by
  have hsome : ∀ j : Fin m, MeasurableSet
      {p : (Fin n → Fin m → ℝ) × Request m | (atp1Step M rem p.1 p.2).1 = some j} := by
    intro j; by_cases hm : 0 < m
    · rw [show {p : (Fin n → Fin m → ℝ) × Request m | (atp1Step M rem p.1 p.2).1 = some j} =
          ⋃ i : Fin n, stepMatchSet M i ∩
            ((fun p : (Fin n → Fin m → ℝ) × Request m ↦
              (p.1 i, p.2.2 ⟨0, hm⟩ / M.b i ⟨0, hm⟩)) ⁻¹'
                {q : (Fin m → ℝ) × ℝ | (atp1SubStep M i rem q.1 q.2).1 = some j}) by
        ext p; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage]
        rw [atp1Step_fst_eq_some_iff]; simp [hm]]
      exact MeasurableSet.iUnion fun i ↦ (measurableSet_stepMatchSet M i).inter
        ((measurableSet_atp1SubStep_fst M i rem (some j)).preimage
          (((measurable_pi_apply i).comp measurable_fst).prodMk
            (((measurable_pi_apply (⟨0, hm⟩ : Fin m)).comp
              (measurable_snd.comp measurable_snd)).div_const _)))
    · rw [show {p : (Fin n → Fin m → ℝ) × Request m | (atp1Step M rem p.1 p.2).1 = some j} = ∅ by
        ext p; rw [Set.mem_ofPred_eq, atp1Step_fst_eq_some_iff]; simp [hm]]
      exact MeasurableSet.empty
  cases opt with
  | some j => exact hsome j
  | none =>
    rw [show {p : (Fin n → Fin m → ℝ) × Request m | (atp1Step M rem p.1 p.2).1 = none} =
        (⋃ j : Fin m, {p | (atp1Step M rem p.1 p.2).1 = some j})ᶜ by
      ext p; cases h : (atp1Step M rem p.1 p.2).1 <;> simp [h]]
    exact (MeasurableSet.iUnion hsome).compl

/-- The updated capacity matrix `(cState, req) ↦ (atp1Step M rem cState req).2` is Borel
measurable. -/
theorem measurable_atp1Step_snd {m n : ℕ} (M : FiniteRewardModel m n) (rem : ℕ) :
    Measurable (fun p : (Fin n → Fin m → ℝ) × Request m ↦ (atp1Step M rem p.1 p.2).2) := by
  refine Measurable.of_eval fun i' ↦ Measurable.of_eval fun j ↦ ?_
  rw [show (fun p : (Fin n → Fin m → ℝ) × Request m ↦ (atp1Step M rem p.1 p.2).2 i' j) =
      fun p ↦ if p ∈ {p : (Fin n → Fin m → ℝ) × Request m |
          p.2.1 = M.r i' ∧ (atp1Step M rem p.1 p.2).1 = some j} then
        p.1 i' j - p.2.2 j else p.1 i' j from
    funext fun p ↦ atp1Step_snd_apply M rem p.1 p.2 i' j]
  have hreq : MeasurableSet {p : (Fin n → Fin m → ℝ) × Request m | p.2.1 = M.r i'} := by
    rw [show {p : (Fin n → Fin m → ℝ) × Request m | p.2.1 = M.r i'} =
        ⋂ k : Fin m, {p | p.2.1 k = M.r i' k} by ext p; simp [funext_iff]]
    exact MeasurableSet.iInter fun k ↦ measurableSet_eq_fun
      ((measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)) measurable_const
  exact Measurable.ite (hreq.inter (measurableSet_atp1Step_fst M rem (some j)))
    (((measurable_pi_apply j).comp ((measurable_pi_apply i').comp measurable_fst)).sub
      ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)))
    ((measurable_pi_apply j).comp ((measurable_pi_apply i').comp measurable_fst))

private lemma measurable_atp1State {m n : ℕ} (M : FiniteRewardModel m n) (T : ℕ)
    (cStart : Fin n → Fin m → ℝ) (s : ℕ) : Measurable (atp1State M T cStart s) := by
  induction s with
  | zero => exact measurable_const
  | succ s ih =>
    exact (measurable_atp1Step_snd M (T - s)).comp
      ((ih.comp (Measurable.of_eval fun a ↦ measurable_pi_apply a.castSucc)).prodMk
        (measurable_pi_apply (Fin.last s)))

/-- Adaptive threshold online policy `ATP₁` over horizon `T` starting from capacity split
`cStart : Fin n → Fin m → ℝ`. -/
noncomputable def atp1Policy {m n : ℕ} (M : FiniteRewardModel m n)
    (cStart : Fin n → Fin m → ℝ) (T : ℕ) : OnlinePolicy m T where
  assign t h := binaryAssignMatrix (fun _ : Fin 1 ↦ atp1Choice M cStart T t h) 0
  measurable_assign t := by
    refine Measurable.of_eval fun j ↦ ?_
    rw [show (fun h : Fin (t.1 + 1) → Request m ↦
        binaryAssignMatrix (fun _ : Fin 1 ↦ atp1Choice M cStart T t h) 0 j) =
        fun h ↦ if h ∈ {h | atp1Choice M cStart T t h = some j} then 1 else 0 by
      ext h; simp [binaryAssignMatrix_apply]]
    have hmap : Measurable (fun h : Fin (t.1 + 1) → Request m ↦
        (atp1State M T cStart t.1 (fun a ↦ h a.castSucc), h (Fin.last t.1))) :=
      ((measurable_atp1State M T cStart t.1).comp
        (Measurable.of_eval fun a ↦ measurable_pi_apply a.castSucc)).prodMk
        (measurable_pi_apply (Fin.last t.1))
    exact Measurable.ite ((measurableSet_atp1Step_fst M (T - t.1) (some j)).preimage hmap)
      measurable_const measurable_const
  zero_or_one t h j := binaryAssignMatrix_zero_or_one _ 0 j
  sum_le_one t h := binaryAssignMatrix_sum_le_one _ 0

/-- Evaluation of `atp1Policy` on a sample path `I` matches `binaryAssignMatrix` of the per-period
`atp1Choice`. -/
theorem atp1Policy_assign_eq {m n : ℕ} (M : FiniteRewardModel m n) (cStart : Fin n → Fin m → ℝ)
    (T : ℕ) (I : SamplePath m T) (t : Fin T) (j : Fin m) :
    (atp1Policy M cStart T).assign t (prefixPath I t) j =
      binaryAssignMatrix (fun s ↦ atp1Choice M cStart T s (prefixPath I s)) t j := by
  simp only [atp1Policy, binaryAssignMatrix_apply]

private lemma atp1Step_sum_conservation {m n : ℕ} (M : FiniteRewardModel m n) (rem : ℕ)
    (cState : Fin n → Fin m → ℝ) (req : Request m) (j : Fin m) :
    (∑ i : Fin n, (atp1Step M rem cState req).2 i j) +
        (if (atp1Step M rem cState req).1 = some j then req.2 j else 0) =
      ∑ i : Fin n, cState i j := by
  classical
  rw [atp1Step_def]
  by_cases hm : 0 < m
  · simp only [eq_true hm, ↓reduceDIte]
    by_cases hi : ∃ i : Fin n, req.1 = M.r i
    · simp only [eq_true hi, ↓reduceDIte]
      by_cases hu : 0 ≤ req.2 ⟨0, hm⟩ / M.b hi.choose ⟨0, hm⟩ ∧
          ∀ k, req.2 k = M.b hi.choose k * (req.2 ⟨0, hm⟩ / M.b hi.choose ⟨0, hm⟩)
      · simp only [eq_true hu, ↓reduceIte]
        let cNext := (atp1SubStep M hi.choose rem (cState hi.choose)
          (req.2 ⟨0, hm⟩ / M.b hi.choose ⟨0, hm⟩)).2
        have hstep := atp1SubStep_snd_apply M hi.choose rem (cState hi.choose)
          (req.2 ⟨0, hm⟩ / M.b hi.choose ⟨0, hm⟩) j
        rw [← Finset.add_sum_erase Finset.univ
            (fun i ↦ Function.update cState hi.choose cNext i j) (Finset.mem_univ hi.choose),
          ← Finset.add_sum_erase Finset.univ (fun i ↦ cState i j) (Finset.mem_univ hi.choose),
          Function.update_self]
        have hrest : ∑ i ∈ Finset.univ.erase hi.choose,
            Function.update cState hi.choose cNext i j =
            ∑ i ∈ Finset.univ.erase hi.choose, cState i j :=
          Finset.sum_congr rfl fun i hi_ne ↦ congrArg (fun f ↦ f j)
            (Function.update_of_ne (Finset.ne_of_mem_erase hi_ne) cNext cState)
        dsimp only [cNext] at *; rw [hstep, hrest, hu.2 j]; split_ifs <;> ring
      · simp [hu]
    · simp [hi]
  · simp [hm]

private lemma atp1State_prefix_invariant {m n T : ℕ} (M : FiniteRewardModel m n)
    {cStart : Fin n → Fin m → ℝ} (hc0 : ∀ i j, 0 ≤ cStart i j)
    (I : SamplePath m T) {s : ℕ} (hs : s ≤ T) :
    (∀ i j, 0 ≤ atp1State M T cStart s (fun a ↦ I ⟨a.1, lt_of_lt_of_le a.isLt hs⟩) i j) ∧
      ∀ j, (∑ i : Fin n,
          atp1State M T cStart s (fun a ↦ I ⟨a.1, lt_of_lt_of_le a.isLt hs⟩) i j) +
          ∑ t : Fin T, (if t.1 < s then
            (I t).2 j * (atp1Policy M cStart T).assign t (prefixPath I t) j else 0) =
        ∑ i : Fin n, cStart i j := by
  induction s with
  | zero => exact ⟨hc0, fun j ↦ by simp⟩
  | succ s ih =>
    have hs' : s ≤ T := Nat.le_of_succ_le hs
    obtain ⟨ih_nn, ih_sum⟩ := ih hs'
    let prev := atp1State M T cStart s (fun a ↦ I ⟨a.1, lt_of_lt_of_le a.isLt hs'⟩)
    have hstep_eq : atp1State M T cStart (s + 1) (fun a ↦ I ⟨a.1, lt_of_lt_of_le a.isLt hs⟩) =
        (atp1Step M (T - s) prev (I ⟨s, hs⟩)).2 := by rw [atp1State_succ]; rfl
    refine ⟨fun i j ↦ hstep_eq ▸ atp1Step_nonneg M (T - s) ih_nn (I ⟨s, hs⟩) i j, fun j ↦ ?_⟩
    rw [hstep_eq]
    have hchoice : (atp1Policy M cStart T).assign ⟨s, hs⟩ (prefixPath I ⟨s, hs⟩) j =
        if (atp1Step M (T - s) prev (I ⟨s, hs⟩)).1 = some j then 1 else 0 := by
      simp only [atp1Policy_assign_eq, binaryAssignMatrix_apply, atp1Choice_def, prefixPath_apply]
      rfl
    have hsplit : ∑ t : Fin T, (if t.1 < s + 1 then
          (I t).2 j * (atp1Policy M cStart T).assign t (prefixPath I t) j else 0) =
        (∑ t : Fin T, (if t.1 < s then
          (I t).2 j * (atp1Policy M cStart T).assign t (prefixPath I t) j else 0)) +
          (I ⟨s, hs⟩).2 j * (atp1Policy M cStart T).assign ⟨s, hs⟩ (prefixPath I ⟨s, hs⟩) j := by
      rw [show (I ⟨s, hs⟩).2 j * (atp1Policy M cStart T).assign ⟨s, hs⟩ (prefixPath I ⟨s, hs⟩) j =
          ∑ t : Fin T, if t = ⟨s, hs⟩ then
            (I t).2 j * (atp1Policy M cStart T).assign t (prefixPath I t) j else 0 by
        rw [Finset.sum_ite_eq']; simp, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      by_cases hts : t.1 < s
      · simp [hts, Nat.lt_succ_of_lt hts, show t ≠ ⟨s, hs⟩ from fun h ↦ hts.ne (congrArg Fin.val h)]
      · by_cases heq : t = ⟨s, hs⟩
        · subst heq; simp
        · simp [hts, heq, show ¬ t.1 < s + 1 from fun h ↦ hts (lt_of_le_of_ne (Nat.lt_succ_iff.mp h)
            (fun hv ↦ heq (Fin.ext hv)))]
    rw [hsplit, hchoice, show (I ⟨s, hs⟩).2 j *
        (if (atp1Step M (T - s) prev (I ⟨s, hs⟩)).1 = some j then 1 else 0) =
        if (atp1Step M (T - s) prev (I ⟨s, hs⟩)).1 = some j then (I ⟨s, hs⟩).2 j else 0 by
      split_ifs <;> simp, ← add_assoc, add_right_comm _ _ _,
      atp1Step_sum_conservation M (T - s) prev (I ⟨s, hs⟩) j]
    exact ih_sum j

/-- Pathwise capacity feasibility of `atp1Policy M cStart T` for capacities `c` whenever `cStart`
is a valid capacity split (`IsCapSplit c cStart`). -/
theorem atp1Policy_isFeasible {m n : ℕ} (M : FiniteRewardModel m n) {c : Fin m → ℝ}
    {cStart : Fin n → Fin m → ℝ} (hsplit : IsCapSplit c cStart) (T : ℕ) :
    (atp1Policy M cStart T).IsFeasible c := by
  rw [OnlinePolicy.isFeasible_iff]; intro I _ j
  obtain ⟨hc0, hcSum⟩ := (isCapSplit_iff c cStart).mp hsplit
  obtain ⟨hnn, hcons⟩ := atp1State_prefix_invariant M hc0 I le_rfl
  have hsum_nn : 0 ≤ ∑ i : Fin n,
      atp1State M T cStart T (fun a ↦ I ⟨a.1, lt_of_lt_of_le a.isLt le_rfl⟩) i j :=
    Finset.sum_nonneg fun i _ ↦ hnn i j
  have hfilt : (∑ t : Fin T, (if t.1 < T then
      (I t).2 j * (atp1Policy M cStart T).assign t (prefixPath I t) j else 0)) =
      ∑ t : Fin T, (I t).2 j * (atp1Policy M cStart T).assign t (prefixPath I t) j :=
    Finset.sum_congr rfl fun t _ ↦ by simp [t.isLt]
  linarith [hcons j, hcSum j]

end Papers.arxiv_2012_07933

end
