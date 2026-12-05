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
public import Papers.arxiv_2012_07933.Regularity
public import Papers.arxiv_2012_07933.ResourceIndepBound
public import Papers.arxiv_2012_07933.Sensitivity
public import Papers.arxiv_2012_07933.Thresholds

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Adaptive Threshold Policy (ATP₂) and Bellman Recursion

This module defines the adaptive threshold policy `ATP₂` in the resource-independent setting of
Jiang and Zhang (`arXiv:2012.07933v2`), proves its sample-path feasibility and Bellman recursion,
and establishes the cutoff and prophet-term helper bounds used in the `O(m log T)` regret analysis.

## Main declarations

* `maxCapIndex`, `atp2Step`, `atp2Policy`, `measurable_atp2Step`, `atp2Policy_isFeasible`:
  the non-anticipating adaptive threshold policy `ATP₂` and its feasibility on all sample paths
  when initial capacities are nonnegative.
* `atp2Val`, `atp2Val_succ`: expected reward-to-go of `ATP₂` and its Bellman recursion.
* `maxReward`, `atp2CutIndex`, `sharedThreshold_le_of_cutIndex`, `atp2ProphetTerm`, `atp2RegretGap`:
  maximum reward, horizon cutoff `\hat{K}`, prophet benchmark term, and Bellman induction gap.

## Source correspondence

* Section 4, Algorithm 2 (`ATP₂`): `maxCapIndex`, `atp2Step`, `atp2Policy`.
* Section 4 and Appendix H, equation (31) and Bellman step for Theorem 4:
  `atp2Val`, `atp2Val_succ`, `atp2CutIndex`, `sharedThreshold_le_of_cutIndex`.

## Formalization Notes

See `Papers/arxiv-2012.07933/Errata.lean` regarding the required boundary hypotheses `0 < F_i(ωbar)`
for finiteness of `\hat{K}`.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2012_07933

/-! ### Bridge lemmas between `sharedThreshold` and `weightedThreshold` -/

section SharedThresholdBridge

/-- `sharedIntSize` coincides definitionally with `weightedIntSize`. -/
theorem sharedIntSize_eq_weightedIntSize {m n : ℕ} (M : FiniteRewardModel m n)
    (rVal : Fin n → ℝ) (t : ℝ) :
    sharedIntSize M rVal t = weightedIntSize M.p rVal M.sizeLaw t :=
  (rfl)

/-- For nonzero `rem`, `sharedThreshold` coincides with `weightedThreshold`. -/
theorem sharedThreshold_eq_weightedThreshold {m n : ℕ} (M : FiniteRewardModel m n)
    (rVal : Fin n → ℝ) {rem : ℕ} (hrem : rem ≠ 0) (c : Fin m → ℝ) :
    sharedThreshold M rVal rem c =
      weightedThreshold M.p rVal M.sizeLaw ((∑ j, c j) / (rem : ℝ)) := by
  simp [sharedThreshold_def, weightedThreshold_def, hrem, sharedIntSize_eq_weightedIntSize]

/-- `sharedThreshold M rVal rem` is Borel measurable on `Fin m → ℝ`. -/
theorem measurable_sharedThreshold {m n : ℕ} (M : FiniteRewardModel m n)
    (rVal : Fin n → ℝ) (rem : ℕ) :
    Measurable (sharedThreshold M rVal rem) := by
  by_cases hrem : rem = 0
  · subst hrem
    have hconst : sharedThreshold M rVal 0 = fun _ ↦ ⊤ := by
      ext c
      simp
    rw [hconst]
    exact measurable_const
  · have hmono :
        Monotone (fun y : ℝ ↦
          ⨅ (x : ℝ≥0) (_ : y ≤ sharedIntSize M rVal (x : ℝ)), (x : ℝ≥0∞)) :=
      fun _ _ hy ↦ le_iInf₂ fun x hx ↦ iInf₂_le x (hy.trans hx)
    have hcont : Continuous (fun c : Fin m → ℝ ↦ (∑ j, c j) / (rem : ℝ)) :=
      (continuous_finsetSum Finset.univ fun j _ ↦ continuous_apply j).div_const (rem : ℝ)
    have heq : sharedThreshold M rVal rem =
        (fun y : ℝ ↦ ⨅ (x : ℝ≥0) (_ : y ≤ sharedIntSize M rVal (x : ℝ)), (x : ℝ≥0∞)) ∘
          (fun c : Fin m → ℝ ↦ (∑ j, c j) / (rem : ℝ)) := by
      ext c
      simp [sharedThreshold_def, hrem]
    rw [heq]
    exact hmono.measurable.comp hcont.measurable

end SharedThresholdBridge

/-! ### Largest-capacity resource selector and Algorithm 2 (`ATP₂`) -/

section ATP2Definition

/-- Least index `j : Fin m` attaining the maximum remaining capacity `cState j`. -/
noncomputable def maxCapIndex {m : ℕ} (hm : 0 < m) (cState : Fin m → ℝ) : Fin m := by
  classical
  let ne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let cand : Finset (Fin m) := Finset.univ.filter fun j ↦ cState j = Finset.univ.sup' ne cState
  exact cand.min' (let ⟨j, hj, heq⟩ := Finset.exists_mem_eq_sup' ne cState
    ⟨j, Finset.mem_filter.mpr ⟨hj, heq.symm⟩⟩)

/-- Unfolding lemma for `maxCapIndex`. -/
theorem maxCapIndex_def {m : ℕ} (hm : 0 < m) (cState : Fin m → ℝ) :
    maxCapIndex hm cState = by
      classical
      let ne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      let cand : Finset (Fin m) := Finset.univ.filter fun j ↦ cState j = Finset.univ.sup' ne cState
      exact cand.min' (let ⟨j, hj, heq⟩ := Finset.exists_mem_eq_sup' ne cState
        ⟨j, Finset.mem_filter.mpr ⟨hj, heq.symm⟩⟩) := (rfl)

private theorem cState_maxCapIndex_eq_sup' {m : ℕ} (hm : 0 < m) (cState : Fin m → ℝ) :
    cState (maxCapIndex hm cState) = Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ cState := by
  classical
  let ne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let cand : Finset (Fin m) := Finset.univ.filter fun j ↦ cState j = Finset.univ.sup' ne cState
  have hcand : cand.Nonempty := let ⟨j, hj, heq⟩ := Finset.exists_mem_eq_sup' ne cState
    ⟨j, Finset.mem_filter.mpr ⟨hj, heq.symm⟩⟩
  simpa [maxCapIndex] using (Finset.mem_filter.mp (Finset.min'_mem cand hcand)).2

/-- Every coordinate capacity `cState k` is bounded above by `cState (maxCapIndex hm cState)`. -/
theorem le_cState_maxCapIndex {m : ℕ} (hm : 0 < m) (cState : Fin m → ℝ) (k : Fin m) :
    cState k ≤ cState (maxCapIndex hm cState) :=
  (Finset.le_sup' cState (Finset.mem_univ k)).trans_eq (cState_maxCapIndex_eq_sup' hm cState).symm

/-- Any coordinate strictly before `maxCapIndex hm cState` has strictly smaller capacity. -/
theorem cState_lt_of_lt_maxCapIndex {m : ℕ} (hm : 0 < m) (cState : Fin m → ℝ) {k : Fin m}
    (hk : k < maxCapIndex hm cState) : cState k < cState (maxCapIndex hm cState) := by
  classical
  refine lt_of_le_of_ne (le_cState_maxCapIndex hm cState k) fun heq ↦ ?_
  let ne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let cand : Finset (Fin m) := Finset.univ.filter fun j ↦ cState j = Finset.univ.sup' ne cState
  have hk_mem : k ∈ cand :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ k, heq.trans (cState_maxCapIndex_eq_sup' hm cState)⟩
  exact hk.not_ge (by simpa [maxCapIndex] using Finset.min'_le cand k hk_mem)

/-- Characterization of `maxCapIndex hm cState = j`. -/
theorem maxCapIndex_eq_iff {m : ℕ} (hm : 0 < m) (cState : Fin m → ℝ) (j : Fin m) :
    maxCapIndex hm cState = j ↔
      (∀ k, cState k ≤ cState j) ∧ (∀ k < j, cState k < cState j) := by
  refine ⟨?_, fun ⟨hle, hlt⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨le_cState_maxCapIndex hm cState, fun _ ↦ cState_lt_of_lt_maxCapIndex hm cState⟩
  · rcases lt_trichotomy (maxCapIndex hm cState) j with h1 | rfl | h2
    · exact absurd (le_cState_maxCapIndex hm cState j) (hlt _ h1).not_ge
    · rfl
    · exact absurd (hle (maxCapIndex hm cState)) (cState_lt_of_lt_maxCapIndex hm cState h2).not_ge

/-- The sum of capacities is bounded by `m` times the largest capacity. -/
theorem sum_le_mul_cState_maxCapIndex {m : ℕ} (hm : 0 < m) (cState : Fin m → ℝ) :
    ∑ j : Fin m, cState j ≤ (m : ℝ) * cState (maxCapIndex hm cState) := by
  calc ∑ j : Fin m, cState j ≤ ∑ _j : Fin m, cState (maxCapIndex hm cState) :=
        Finset.sum_le_sum fun j _ ↦ le_cState_maxCapIndex hm cState j
    _ = (m : ℝ) * cState (maxCapIndex hm cState) := by simp

/-- If all capacities are nonnegative, the largest capacity is nonnegative. -/
theorem cState_maxCapIndex_nonneg {m : ℕ} (hm : 0 < m) {cState : Fin m → ℝ}
    (hc : ∀ j, 0 ≤ cState j) : 0 ≤ cState (maxCapIndex hm cState) := hc _

/-- If the sum of capacities is strictly positive, the largest capacity is strictly positive. -/
theorem cState_maxCapIndex_pos_of_sum_pos {m : ℕ} (hm : 0 < m) {cState : Fin m → ℝ}
    (hsum : 0 < ∑ j : Fin m, cState j) : 0 < cState (maxCapIndex hm cState) :=
  pos_of_mul_pos_right (hsum.trans_le (sum_le_mul_cState_maxCapIndex hm cState))
    (Nat.cast_pos.mpr hm).le

/-- Each fiber `{cState | maxCapIndex hm cState = j}` is Borel measurable. -/
theorem measurableSet_maxCapIndex_eq {m : ℕ} (hm : 0 < m) (j : Fin m) :
    MeasurableSet {cState : Fin m → ℝ | maxCapIndex hm cState = j} := by
  have hset : {cState : Fin m → ℝ | maxCapIndex hm cState = j} =
      (⋂ k : Fin m, {cState : Fin m → ℝ | cState k ≤ cState j}) ∩
        (⋂ (k : Fin m) (_ : k < j), {cState : Fin m → ℝ | cState k < cState j}) := by
    ext cState
    simp [maxCapIndex_eq_iff]
  rw [hset]
  refine (MeasurableSet.iInter fun k ↦ measurableSet_le (measurable_pi_apply k)
    (measurable_pi_apply j)).inter ?_
  exact MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
    measurableSet_lt (measurable_pi_apply k) (measurable_pi_apply j)

/-- Binary resource-assignment indicator vector `Fin m → ℝ` associated with `Option (Fin m)`. -/
def atp2StepAssign {m : ℕ} (opt : Option (Fin m)) : Fin m → ℝ :=
  fun j ↦ if opt = some j then 1 else 0

/-- Unfolding lemma for `atp2StepAssign`. -/
theorem atp2StepAssign_def {m : ℕ} (opt : Option (Fin m)) :
    atp2StepAssign opt = fun j ↦ if opt = some j then 1 else 0 := (rfl)

/-- Coordinate evaluation of `atp2StepAssign`. -/
@[simp, grind =]
theorem atp2StepAssign_apply {m : ℕ} (opt : Option (Fin m)) (j : Fin m) :
    atp2StepAssign opt j = if opt = some j then 1 else 0 := (rfl)

/-- Every coordinate of `atp2StepAssign opt` is `0` or `1`. -/
theorem atp2StepAssign_zero_or_one {m : ℕ} (opt : Option (Fin m)) (j : Fin m) :
    atp2StepAssign opt j = 0 ∨ atp2StepAssign opt j = 1 := by
  by_cases h : opt = some j <;> simp [h]

/-- The sum of coordinates of `atp2StepAssign opt` is at most `1`. -/
theorem atp2StepAssign_sum_le_one {m : ℕ} (opt : Option (Fin m)) :
    ∑ j : Fin m, atp2StepAssign opt j ≤ 1 := by
  cases opt with
  | none => simp
  | some j₀ =>
    rw [Finset.sum_eq_single j₀]
    · simp
    · intro j _ hj
      simp [hj.symm]
    · intro hj₀
      exact (hj₀ (Finset.mem_univ j₀)).elim

/-- Single-period transition of the adaptive threshold policy `ATP₂`: given remaining horizon
`rem`, remaining capacity `cState`, and arriving request `req`, returns the assigned resource (or
`none`) together with the updated capacity vector. -/
noncomputable def atp2Step {m n : ℕ} (M : FiniteRewardModel m n) (rVal : Fin n → ℝ)
    (rem : ℕ) (cState : Fin m → ℝ) (req : Request m) : Option (Fin m) × (Fin m → ℝ) := by
  classical
  exact
    if hm : 0 < m then
      if hi : ∃ i : Fin n, req.1 = M.r i then
        let j_t := maxCapIndex hm cState
        let i := hi.choose
        if 0 ≤ req.2 j_t ∧ (∀ j, req.2 j = req.2 j_t) ∧ 0 ≤ cState j_t ∧
            ENNReal.ofReal (req.2 j_t) ≤
              min (ENNReal.ofReal (cState j_t))
                (ENNReal.ofReal (rVal i) * sharedThreshold M rVal rem cState) then
          (some j_t, Function.update cState j_t (cState j_t - req.2 j_t))
        else (none, cState)
      else (none, cState)
    else (none, cState)

/-- Unfolding lemma for `atp2Step`. -/
theorem atp2Step_def {m n : ℕ} (M : FiniteRewardModel m n) (rVal : Fin n → ℝ)
    (rem : ℕ) (cState : Fin m → ℝ) (req : Request m) :
    atp2Step M rVal rem cState req = by
      classical
      exact
        if hm : 0 < m then
          if hi : ∃ i : Fin n, req.1 = M.r i then
            let j_t := maxCapIndex hm cState
            let i := hi.choose
            if 0 ≤ req.2 j_t ∧ (∀ j, req.2 j = req.2 j_t) ∧ 0 ≤ cState j_t ∧
                ENNReal.ofReal (req.2 j_t) ≤
                  min (ENNReal.ofReal (cState j_t))
                    (ENNReal.ofReal (rVal i) * sharedThreshold M rVal rem cState) then
              (some j_t, Function.update cState j_t (cState j_t - req.2 j_t))
            else (none, cState)
          else (none, cState)
        else (none, cState) :=
  (rfl)

/-- When `m = 0`, `atp2Step` rejects every request. -/
theorem atp2Step_of_m_zero {n : ℕ} (M : FiniteRewardModel 0 n) (rVal : Fin n → ℝ)
    (rem : ℕ) (cState : Fin 0 → ℝ) (req : Request 0) :
    atp2Step M rVal rem cState req = (none, cState) := by
  simp [atp2Step_def]

/-- Evaluation of `atp2Step` when `hm : 0 < m` and `req.1 = M.r i`. -/
theorem atp2Step_of_eq_r {m n : ℕ} (M : FiniteRewardModel m n) (rVal : Fin n → ℝ)
    (rem : ℕ) (cState : Fin m → ℝ) (req : Request m) (hm : 0 < m) {i : Fin n}
    (hreq : req.1 = M.r i) :
    atp2Step M rVal rem cState req =
      let j_t := maxCapIndex hm cState
      if 0 ≤ req.2 j_t ∧ (∀ j, req.2 j = req.2 j_t) ∧ 0 ≤ cState j_t ∧
          ENNReal.ofReal (req.2 j_t) ≤
            min (ENNReal.ofReal (cState j_t))
              (ENNReal.ofReal (rVal i) * sharedThreshold M rVal rem cState) then
        (some j_t, Function.update cState j_t (cState j_t - req.2 j_t))
      else (none, cState) := by
  classical
  have hi : ∃ k : Fin n, req.1 = M.r k := ⟨i, hreq⟩
  have hchoose : hi.choose = i := M.r_inj (hi.choose_spec.symm.trans hreq)
  rw [atp2Step_def]
  simp only [hm, ↓reduceDIte, hi, hchoose]

/-- When `req.1` is not in the range of `M.r`, `atp2Step` rejects without changing capacity. -/
theorem atp2Step_of_not_exists_r {m n : ℕ} (M : FiniteRewardModel m n) (rVal : Fin n → ℝ)
    (rem : ℕ) (cState : Fin m → ℝ) (req : Request m) (hno : ¬ ∃ i : Fin n, req.1 = M.r i) :
    atp2Step M rVal rem cState req = (none, cState) := by
  classical
  rw [atp2Step_def]
  by_cases hm : 0 < m
  · simp [hm, hno]
  · simp [hm]

/-- `atp2Step` preserves coordinatewise nonnegativity of remaining capacities. -/
theorem atp2Step_snd_nonneg {m n : ℕ} (M : FiniteRewardModel m n) (rVal : Fin n → ℝ)
    (rem : ℕ) {cState : Fin m → ℝ} (hc : ∀ j, 0 ≤ cState j) (req : Request m) (j : Fin m) :
    0 ≤ (atp2Step M rVal rem cState req).2 j := by
  by_cases hm : 0 < m
  · by_cases hi : ∃ i : Fin n, req.1 = M.r i
    · rcases hi with ⟨i, hi_eq⟩
      rw [atp2Step_of_eq_r M rVal rem cState req hm hi_eq]; dsimp only
      split_ifs with hcond
      · rcases eq_or_ne j (maxCapIndex hm cState) with hj_eq | hj
        · dsimp only; rw [hj_eq, Function.update_self]
          have hle : req.2 (maxCapIndex hm cState) ≤ cState (maxCapIndex hm cState) :=
            (ENNReal.ofReal_le_ofReal_iff hcond.2.2.1).mp (hcond.2.2.2.trans (min_le_left _ _))
          linarith
        · dsimp only; rw [Function.update_of_ne hj]; exact hc j
      · exact hc j
    · rw [atp2Step_of_not_exists_r M rVal rem cState req hi]; exact hc j
  · have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm; subst hm0; exact j.elim0

/-- Capacity conservation across one step of `atp2Step`. -/
theorem atp2Step_snd_add_assign {m n : ℕ} (M : FiniteRewardModel m n) (rVal : Fin n → ℝ)
    (rem : ℕ) (cState : Fin m → ℝ) (req : Request m) (j : Fin m) :
    (atp2Step M rVal rem cState req).2 j +
        req.2 j * atp2StepAssign (atp2Step M rVal rem cState req).1 j = cState j := by
  by_cases hm : 0 < m
  · by_cases hi : ∃ i : Fin n, req.1 = M.r i
    · rcases hi with ⟨i, hi_eq⟩
      rw [atp2Step_of_eq_r M rVal rem cState req hm hi_eq]; dsimp only
      split_ifs
      · rcases eq_or_ne j (maxCapIndex hm cState) with rfl | hj
        · simp [Function.update_self]
        · simp [Function.update_of_ne hj, hj.symm]
      · simp
    · rw [atp2Step_of_not_exists_r M rVal rem cState req hi]; simp
  · have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm; subst hm0; exact j.elim0

/-- Total remaining capacity never increases across one step of `atp2Step`. -/
theorem atp2Step_sum_snd_le {m n : ℕ} (M : FiniteRewardModel m n) (rVal : Fin n → ℝ)
    (rem : ℕ) (cState : Fin m → ℝ) (req : Request m) :
    ∑ j : Fin m, (atp2Step M rVal rem cState req).2 j ≤ ∑ j : Fin m, cState j := by
  by_cases hm : 0 < m
  · by_cases hi : ∃ i : Fin n, req.1 = M.r i
    · rcases hi with ⟨i, hi_eq⟩
      rw [atp2Step_of_eq_r M rVal rem cState req hm hi_eq]; dsimp only
      split_ifs with hcond
      · refine Finset.sum_le_sum fun j _ ↦ ?_
        rcases eq_or_ne j (maxCapIndex hm cState) with rfl | hj
        · dsimp only; rw [Function.update_self]; linarith [hcond.1]
        · dsimp only; rw [Function.update_of_ne hj]
      · exact le_rfl
    · rw [atp2Step_of_not_exists_r M rVal rem cState req hi]
  · have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm; subst hm0; simp

private def atp2AcceptSet {m n : ℕ} (M : FiniteRewardModel m n) (rVal : Fin n → ℝ)
    (rem : ℕ) (hm : 0 < m) (i : Fin n) (j : Fin m) : Set ((Fin m → ℝ) × Request m) :=
  {p | p.2.1 = M.r i ∧ maxCapIndex hm p.1 = j ∧ 0 ≤ p.2.2 j ∧
    (∀ k : Fin m, p.2.2 k = p.2.2 j) ∧ 0 ≤ p.1 j ∧
    ENNReal.ofReal (p.2.2 j) ≤
      min (ENNReal.ofReal (p.1 j)) (ENNReal.ofReal (rVal i) * sharedThreshold M rVal rem p.1)}

private theorem measurableSet_atp2AcceptSet {m n : ℕ} (M : FiniteRewardModel m n)
    (rVal : Fin n → ℝ) (rem : ℕ) (hm : 0 < m) (i : Fin n) (j : Fin m) :
    MeasurableSet (atp2AcceptSet M rVal rem hm i j) := by
  have h1 : MeasurableSet {p : (Fin m → ℝ) × Request m | p.2.1 = M.r i} := by
    rw [show {p : (Fin m → ℝ) × Request m | p.2.1 = M.r i} =
      ⋂ k : Fin m, {p | p.2.1 k = M.r i k} from by ext p; simp [funext_iff]]
    exact MeasurableSet.iInter fun k ↦ measurableSet_eq_fun
      ((measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)) measurable_const
  have h2 : MeasurableSet {p : (Fin m → ℝ) × Request m | maxCapIndex hm p.1 = j} :=
    (measurableSet_maxCapIndex_eq hm j).preimage measurable_fst
  have h3 : MeasurableSet {p : (Fin m → ℝ) × Request m | 0 ≤ p.2.2 j} :=
    measurableSet_le measurable_const
      ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd))
  have h4 : MeasurableSet {p : (Fin m → ℝ) × Request m | ∀ k : Fin m, p.2.2 k = p.2.2 j} := by
    rw [show {p : (Fin m → ℝ) × Request m | ∀ k : Fin m, p.2.2 k = p.2.2 j} =
      ⋂ k : Fin m, {p | p.2.2 k = p.2.2 j} from by ext p; simp]
    exact MeasurableSet.iInter fun k ↦ measurableSet_eq_fun
      ((measurable_pi_apply k).comp (measurable_snd.comp measurable_snd))
      ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd))
  have h5 : MeasurableSet {p : (Fin m → ℝ) × Request m | 0 ≤ p.1 j} :=
    measurableSet_le measurable_const ((measurable_pi_apply j).comp measurable_fst)
  have h6 : MeasurableSet {p : (Fin m → ℝ) × Request m | ENNReal.ofReal (p.2.2 j) ≤
      min (ENNReal.ofReal (p.1 j)) (ENNReal.ofReal (rVal i) * sharedThreshold M rVal rem p.1)} :=
    measurableSet_le
      (ENNReal.measurable_ofReal.comp
        ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)))
      ((ENNReal.measurable_ofReal.comp ((measurable_pi_apply j).comp measurable_fst)).min
        (measurable_const.mul ((measurable_sharedThreshold M rVal rem).comp measurable_fst)))
  exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6))))

private theorem atp2Step_fst_eq_some_iff {m n : ℕ} (M : FiniteRewardModel m n) (rVal : Fin n → ℝ)
    (rem : ℕ) (hm : 0 < m) (p : (Fin m → ℝ) × Request m) (j : Fin m) :
    (atp2Step M rVal rem p.1 p.2).1 = some j ↔
      ∃ i : Fin n, p ∈ atp2AcceptSet M rVal rem hm i j := by
  constructor
  · intro h
    by_cases hi : ∃ i : Fin n, p.2.1 = M.r i
    · rcases hi with ⟨i, hi_eq⟩
      rw [atp2Step_of_eq_r M rVal rem p.1 p.2 hm hi_eq] at h; dsimp only at h
      split_ifs at h with hcond
      have hj : maxCapIndex hm p.1 = j := Option.some.inj h
      exact ⟨i, hi_eq, hj, hj ▸ hcond.1, fun k ↦ hj ▸ hcond.2.1 k, hj ▸ hcond.2.2.1,
        hj ▸ hcond.2.2.2⟩
    · rw [atp2Step_of_not_exists_r M rVal rem p.1 p.2 hi] at h; simp at h
  · rintro ⟨i, hi_eq, hj, h1, h2, h3, h4⟩
    rw [atp2Step_of_eq_r M rVal rem p.1 p.2 hm hi_eq]; dsimp only
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hj.symm ▸ h1, fun k ↦ hj.symm ▸ h2 k,
      hj.symm ▸ h3, hj.symm ▸ h4⟩ h), hj]

private theorem atp2Step_fst_eq_none_iff {m n : ℕ} (M : FiniteRewardModel m n) (rVal : Fin n → ℝ)
    (rem : ℕ) (hm : 0 < m) (p : (Fin m → ℝ) × Request m) :
    (atp2Step M rVal rem p.1 p.2).1 = none ↔
      ¬ ∃ i : Fin n, ∃ j : Fin m, p ∈ atp2AcceptSet M rVal rem hm i j := by
  cases h : (atp2Step M rVal rem p.1 p.2).1 with
  | none =>
    simp only [true_iff]; rintro ⟨i, j, hij⟩
    have hs := (atp2Step_fst_eq_some_iff M rVal rem hm p j).mpr ⟨i, hij⟩
    rw [h] at hs; simp at hs
  | some j =>
    simp only [reduceCtorEq, false_iff, not_not]
    obtain ⟨i, hij⟩ := (atp2Step_fst_eq_some_iff M rVal rem hm p j).mp h
    exact ⟨i, j, hij⟩

/-- Joint Borel measurability of `atp2Step` in `(cState, req)`. -/
theorem measurable_atp2Step {m n : ℕ} (M : FiniteRewardModel m n) (rVal : Fin n → ℝ)
    (rem : ℕ) :
    (∀ opt : Option (Fin m),
      MeasurableSet {p : (Fin m → ℝ) × Request m | (atp2Step M rVal rem p.1 p.2).1 = opt}) ∧
    Measurable (fun p : (Fin m → ℝ) × Request m ↦ (atp2Step M rVal rem p.1 p.2).2) := by
  by_cases hm : 0 < m
  · have hfst : ∀ opt : Option (Fin m),
        MeasurableSet {p : (Fin m → ℝ) × Request m | (atp2Step M rVal rem p.1 p.2).1 = opt} := by
      intro opt
      cases opt with
      | none =>
        rw [show {p : (Fin m → ℝ) × Request m | (atp2Step M rVal rem p.1 p.2).1 = none} =
          (⋃ i : Fin n, ⋃ j : Fin m, atp2AcceptSet M rVal rem hm i j)ᶜ from by
            ext p; simp [atp2Step_fst_eq_none_iff M rVal rem hm p]]
        exact (MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun j ↦
          measurableSet_atp2AcceptSet M rVal rem hm i j).compl
      | some j =>
        rw [show {p : (Fin m → ℝ) × Request m | (atp2Step M rVal rem p.1 p.2).1 = some j} =
          ⋃ i : Fin n, atp2AcceptSet M rVal rem hm i j from by
            ext p; simp [atp2Step_fst_eq_some_iff M rVal rem hm p j]]
        exact MeasurableSet.iUnion fun i ↦ measurableSet_atp2AcceptSet M rVal rem hm i j
    refine ⟨hfst, Measurable.of_eval fun k ↦ ?_⟩
    rw [show (fun p : (Fin m → ℝ) × Request m ↦ (atp2Step M rVal rem p.1 p.2).2 k) =
      fun p ↦ p.1 k - p.2.2 k * atp2StepAssign (atp2Step M rVal rem p.1 p.2).1 k from by
        ext p; linarith [atp2Step_snd_add_assign M rVal rem p.1 p.2 k]]
    have hassign : Measurable (fun p : (Fin m → ℝ) × Request m ↦
        atp2StepAssign (atp2Step M rVal rem p.1 p.2).1 k) :=
      Measurable.ite (hfst (some k)) measurable_const measurable_const
    exact ((measurable_pi_apply k).comp measurable_fst).sub
      (((measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)).mul hassign)
  · have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm; subst hm0
    refine ⟨fun opt ↦ ?_, ?_⟩
    · have heq : {p : (Fin 0 → ℝ) × Request 0 | (atp2Step M rVal rem p.1 p.2).1 = opt} =
          if none = opt then Set.univ else ∅ := by
        rw [Set.ext_iff]; intro p
        change (atp2Step M rVal rem p.1 p.2).1 = opt ↔ p ∈ if none = opt then Set.univ else ∅
        rw [atp2Step_of_m_zero]; split_ifs with h <;> simp [h]
      rw [heq]; split_ifs <;> simp
    · rw [show (fun p : (Fin 0 → ℝ) × Request 0 ↦ (atp2Step M rVal rem p.1 p.2).2) =
        fun p ↦ p.1 from by ext p j; exact j.elim0]
      exact measurable_fst

/-- Capacity state trajectory produced by running `k` steps of `atp2Step` from `c` with horizon `T`.
-/
noncomputable def atp2Run {m n : ℕ} (M : FiniteRewardModel m n) (rVal : Fin n → ℝ)
    (T : ℕ) (c : Fin m → ℝ) : (k : ℕ) → (Fin k → Request m) → (Fin m → ℝ)
  | 0, _ => c
  | k + 1, h =>
    (atp2Step M rVal (T - k) (atp2Run M rVal T c k fun s ↦ h s.castSucc) (h (Fin.last k))).2

/-- Joint Borel measurability of `atp2Run` in `(c, h)`. -/
theorem measurable_atp2Run {m n : ℕ} (M : FiniteRewardModel m n) (rVal : Fin n → ℝ)
    (T k : ℕ) :
    Measurable (fun q : (Fin m → ℝ) × (Fin k → Request m) ↦ atp2Run M rVal T q.1 k q.2) := by
  induction k with
  | zero => exact measurable_fst
  | succ k ih =>
    have hprev := ih.comp (measurable_fst.prodMk
      (Measurable.of_eval (α := (Fin m → ℝ) × (Fin (k + 1) → Request m))
        fun s ↦ (measurable_pi_apply s.castSucc).comp measurable_snd))
    exact (measurable_atp2Step M rVal (T - k)).2.comp
      (hprev.prodMk ((measurable_pi_apply (Fin.last k)).comp measurable_snd))

/-- Adaptive threshold policy `ATP₂` packaged as a non-anticipating `OnlinePolicy m T`. -/
noncomputable def atp2Policy {m n : ℕ} (M : FiniteRewardModel m n) (rVal : Fin n → ℝ)
    (T : ℕ) (c : Fin m → ℝ) : OnlinePolicy m T where
  assign t h := atp2StepAssign
    (atp2Step M rVal (T - t.1) (atp2Run M rVal T c t.1 fun s ↦ h s.castSucc) (h (Fin.last t.1))).1
  measurable_assign t := by
    have hproj : Measurable (fun h : Fin (t.1 + 1) → Request m ↦
        (atp2Run M rVal T c t.1 (fun s ↦ h s.castSucc), h (Fin.last t.1))) :=
      ((measurable_atp2Run M rVal T t.1).comp (measurable_const.prodMk
        (Measurable.of_eval fun s ↦ measurable_pi_apply s.castSucc))).prodMk
        (measurable_pi_apply (Fin.last t.1))
    refine Measurable.of_eval fun j ↦ Measurable.ite
      (((measurable_atp2Step M rVal (T - t.1)).1 (some j)).preimage hproj)
      measurable_const measurable_const
  zero_or_one t h j := atp2StepAssign_zero_or_one _ j
  sum_le_one t h := atp2StepAssign_sum_le_one _

/-- Unfolding lemma for `atp2Policy`. -/
theorem atp2Policy_def {m n : ℕ} (M : FiniteRewardModel m n) (rVal : Fin n → ℝ)
    (T : ℕ) (c : Fin m → ℝ) (t : Fin T) (h : Fin (t.1 + 1) → Request m) :
    (atp2Policy M rVal T c).assign t h =
      let cState := atp2Run M rVal T c t.1 (fun s ↦ h s.castSucc)
      atp2StepAssign (atp2Step M rVal (T - t.1) cState (h (Fin.last t.1))).1 := (rfl)

private noncomputable def atp2StateAt {m n : ℕ} (M : FiniteRewardModel m n) (rVal : Fin n → ℝ)
    {T : ℕ} (c : Fin m → ℝ) (I : SamplePath m T) : ℕ → (Fin m → ℝ)
  | 0 => c
  | k + 1 =>
    if hk : k < T then (atp2Step M rVal (T - k) (atp2StateAt M rVal c I k) (I ⟨k, hk⟩)).2
    else atp2StateAt M rVal c I k

private theorem atp2StateAt_eq_atp2Run {m n : ℕ} (M : FiniteRewardModel m n) (rVal : Fin n → ℝ)
    {T : ℕ} (c : Fin m → ℝ) (I : SamplePath m T) :
    ∀ (k : ℕ) (hk : k ≤ T),
      atp2StateAt M rVal c I k =
        atp2Run M rVal T c k (fun s : Fin k ↦ I ⟨s.1, lt_of_lt_of_le s.isLt hk⟩) := by
  intro k; induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk; have hk_lt : k < T := Nat.lt_of_succ_le hk
    rw [atp2StateAt, ih hk_lt.le]; split_ifs; rfl

private theorem atp2StateAt_nonneg {m n : ℕ} (M : FiniteRewardModel m n) (rVal : Fin n → ℝ)
    {T : ℕ} {c : Fin m → ℝ} (hc : ∀ j, 0 ≤ c j) (I : SamplePath m T) :
    ∀ k j, 0 ≤ atp2StateAt M rVal c I k j := by
  intro k; induction k with
  | zero => exact hc
  | succ k ih =>
    intro j; rw [atp2StateAt]; split_ifs
    · exact atp2Step_snd_nonneg M rVal (T - k) ih _ j
    · exact ih j

private theorem atp2StateAt_balance {m n : ℕ} (M : FiniteRewardModel m n) (rVal : Fin n → ℝ)
    {T : ℕ} (c : Fin m → ℝ) (I : SamplePath m T) :
    ∀ (k : ℕ) (hk : k ≤ T) (j : Fin m),
      atp2StateAt M rVal c I k j +
          ∑ s : Fin k, (I ⟨s.1, lt_of_lt_of_le s.isLt hk⟩).2 j *
            (atp2Policy M rVal T c).assign ⟨s.1, lt_of_lt_of_le s.isLt hk⟩
              (prefixPath I ⟨s.1, lt_of_lt_of_le s.isLt hk⟩) j = c j := by
  intro k; induction k with
  | zero => intro _ j; simp [atp2StateAt]
  | succ k ih =>
    intro hk j; have hk_lt : k < T := Nat.lt_of_succ_le hk
    have hpref_cast : (fun s : Fin k ↦ prefixPath I ⟨k, hk_lt⟩ s.castSucc) =
        fun s : Fin k ↦ I ⟨s.1, lt_of_lt_of_le s.isLt hk_lt.le⟩ := by
      ext s <;> (simp [prefixPath_apply]; rfl)
    have hpref_last : prefixPath I ⟨k, hk_lt⟩ (Fin.last k) = I ⟨k, hk_lt⟩ := by
      rw [prefixPath_apply]; exact congrArg I (Fin.ext (by simp))
    have hassign : (atp2Policy M rVal T c).assign ⟨k, hk_lt⟩ (prefixPath I ⟨k, hk_lt⟩) j =
        atp2StepAssign
          (atp2Step M rVal (T - k) (atp2StateAt M rVal c I k) (I ⟨k, hk_lt⟩)).1 j := by
      rw [atp2Policy_def]; dsimp only
      rw [hpref_cast, ← atp2StateAt_eq_atp2Run M rVal c I k hk_lt.le, hpref_last]
    have hstep := atp2Step_snd_add_assign M rVal (T - k) (atp2StateAt M rVal c I k)
      (I ⟨k, hk_lt⟩) j
    rw [Fin.sum_univ_castSucc]
    have hsum_cast :
        ∑ s : Fin k, (I ⟨s.castSucc.1, lt_of_lt_of_le s.castSucc.isLt hk⟩).2 j *
            (atp2Policy M rVal T c).assign ⟨s.castSucc.1, lt_of_lt_of_le s.castSucc.isLt hk⟩
              (prefixPath I ⟨s.castSucc.1, lt_of_lt_of_le s.castSucc.isLt hk⟩) j =
          ∑ s : Fin k, (I ⟨s.1, lt_of_lt_of_le s.isLt hk_lt.le⟩).2 j *
            (atp2Policy M rVal T c).assign ⟨s.1, lt_of_lt_of_le s.isLt hk_lt.le⟩
              (prefixPath I ⟨s.1, lt_of_lt_of_le s.isLt hk_lt.le⟩) j :=
      Finset.sum_congr rfl fun _ _ ↦ rfl
    have hlast : (I ⟨(Fin.last k).1, lt_of_lt_of_le (Fin.last k).isLt hk⟩).2 j *
        (atp2Policy M rVal T c).assign ⟨(Fin.last k).1, lt_of_lt_of_le (Fin.last k).isLt hk⟩
          (prefixPath I ⟨(Fin.last k).1, lt_of_lt_of_le (Fin.last k).isLt hk⟩) j =
        (I ⟨k, hk_lt⟩).2 j * atp2StepAssign
          (atp2Step M rVal (T - k) (atp2StateAt M rVal c I k) (I ⟨k, hk_lt⟩)).1 j := by
      simp only [Fin.val_last]; rw [← hassign]
    rw [hsum_cast, hlast, atp2StateAt]; split_ifs
    linarith [hstep, ih hk_lt.le j]

/-- `atp2Policy M rVal T c` is capacity-feasible on all sample paths whenever `∀ j, 0 ≤ c j`. -/
theorem atp2Policy_isFeasible {m n : ℕ} (M : FiniteRewardModel m n) (rVal : Fin n → ℝ)
    (T : ℕ) {c : Fin m → ℝ} (hc : ∀ j, 0 ≤ c j) :
    (atp2Policy M rVal T c).IsFeasible c := by
  rw [OnlinePolicy.isFeasible_iff]
  intro I _ j
  have hbal := atp2StateAt_balance M rVal c I T le_rfl j
  have hnn : 0 ≤ atp2StateAt M rVal c I T j := atp2StateAt_nonneg M rVal hc I T j
  exact (le_add_of_nonneg_left hnn).trans_eq hbal

end ATP2Definition

/-! ### Value-to-go and Bellman recursion for `ATP₂` -/

section ATP2Bellman

/-- Expected cumulative reward collected by `ATP₂` from remaining horizon `rem` and capacity state
`cState`. -/
noncomputable def atp2Val {m n : ℕ} (M : FiniteRewardModel m n) (rVal : Fin n → ℝ)
    (rem : ℕ) (cState : Fin m → ℝ) : ℝ :=
  expectedPolicyReward M.arrivalMeasure (atp2Policy M rVal rem cState)

/-- Unfolding lemma for `atp2Val`. -/
theorem atp2Val_def {m n : ℕ} (M : FiniteRewardModel m n) (rVal : Fin n → ℝ)
    (rem : ℕ) (cState : Fin m → ℝ) :
    atp2Val M rVal rem cState =
      expectedPolicyReward M.arrivalMeasure (atp2Policy M rVal rem cState) := (rfl)

/-- At remaining horizon `rem = 0`, `atp2Val` vanishes. -/
@[simp]
theorem atp2Val_zero {m n : ℕ} (M : FiniteRewardModel m n) (rVal : Fin n → ℝ)
    (cState : Fin m → ℝ) : atp2Val M rVal 0 cState = 0 := by
  simp [atp2Val_def, expectedPolicyReward_def, policyReward_def]

/-- Joint Borel measurability of `(cState, I) ↦ policyReward (atp2Policy M rVal rem cState) I`. -/
theorem measurable_policyReward_atp2Policy {m n : ℕ} (M : FiniteRewardModel m n)
    (rVal : Fin n → ℝ) (rem : ℕ) :
    Measurable (fun p : (Fin m → ℝ) × SamplePath m rem ↦
      policyReward (atp2Policy M rVal rem p.1) p.2) := by
  simp only [policyReward_def]
  refine Finset.measurable_sum _ fun t _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_
  have hr : Measurable (fun p : (Fin m → ℝ) × SamplePath m rem ↦ (p.2 t).1 j) :=
    (measurable_pi_apply j).comp (measurable_fst.comp ((measurable_pi_apply t).comp measurable_snd))
  have hrun : Measurable (fun p : (Fin m → ℝ) × SamplePath m rem ↦
      atp2Run M rVal rem p.1 t.1 (fun s : Fin t.1 ↦ prefixPath p.2 t s.castSucc)) :=
    (measurable_atp2Run M rVal rem t.1).comp (measurable_fst.prodMk (Measurable.of_eval fun s ↦
      ((measurable_pi_apply s.castSucc).comp (measurable_prefixPath t)).comp measurable_snd))
  have hlast : Measurable (fun p : (Fin m → ℝ) × SamplePath m rem ↦
      prefixPath p.2 t (Fin.last t.1)) :=
    ((measurable_pi_apply (Fin.last t.1)).comp (measurable_prefixPath t)).comp measurable_snd
  have hset : MeasurableSet {p : (Fin m → ℝ) × SamplePath m rem |
      (atp2Step M rVal (rem - t.1)
        (atp2Run M rVal rem p.1 t.1 (fun s ↦ prefixPath p.2 t s.castSucc))
        (prefixPath p.2 t (Fin.last t.1))).1 = some j} :=
    ((measurable_atp2Step M rVal (rem - t.1)).1 (some j)).preimage (hrun.prodMk hlast)
  exact hr.mul (Measurable.ite hset measurable_const measurable_const)

/-- `cState ↦ atp2Val M rVal rem cState` is Borel measurable on `Fin m → ℝ`. -/
theorem measurable_atp2Val {m n : ℕ} (M : FiniteRewardModel m n) (rVal : Fin n → ℝ)
    (rem : ℕ) :
    Measurable (atp2Val M rVal rem) := by
  have heq : atp2Val M rVal rem = fun cState ↦
      ∫ I, policyReward (atp2Policy M rVal rem cState) I
        ∂(arrivalMeasure M.arrivalMeasure rem) := by
    funext cState
    rw [atp2Val_def, expectedPolicyReward_def]
  rw [heq]
  exact (measurable_policyReward_atp2Policy M rVal rem).stronglyMeasurable.integral_prod_right'
    |>.measurable

/-- Under `M.arrivalMeasure`, all request reward coordinates are almost surely nonnegative and
bounded by `∑ l, M.r l k`. -/
theorem ae_arrivalMeasure_reward_bounds {m n : ℕ} (M : FiniteRewardModel m n) :
    ∀ᵐ req ∂M.arrivalMeasure, ∀ k, 0 ≤ req.1 k ∧ req.1 k ≤ ∑ l : Fin n, M.r l k := by
  rw [FiniteRewardModel.arrivalMeasure_def, ae_iff]
  have hfst : Measurable (fun req : Request m ↦ req.1) := measurable_fst
  have hmeas : MeasurableSet {req : Request m |
      ¬ ∀ k, 0 ≤ req.1 k ∧ req.1 k ≤ ∑ l : Fin n, M.r l k} := by
    have heq : {req : Request m | ¬ ∀ k, 0 ≤ req.1 k ∧ req.1 k ≤ ∑ l : Fin n, M.r l k} =
        (⋂ k : Fin m, ({req : Request m | (0 : ℝ) ≤ req.1 k} ∩
          {req : Request m | req.1 k ≤ ∑ l : Fin n, M.r l k}))ᶜ := by
      ext req; simp [imp_iff_not_or]
    rw [heq]
    exact (MeasurableSet.iInter fun k ↦
      (measurableSet_le measurable_const ((measurable_pi_apply k).comp hfst)).inter
        (measurableSet_le ((measurable_pi_apply k).comp hfst) measurable_const)).compl
  rw [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  let φ : ℝ → Request m := fun u ↦ (M.r i, fun j ↦ M.b i j * u)
  have hφ : Measurable φ := measurable_const.prodMk
    (Measurable.of_eval fun j ↦ (measurable_const (a := M.b i j)).mul measurable_id)
  change ENNReal.ofReal (M.p i) * ((M.sizeLaw i).map φ)
    {req : Request m | ¬ ∀ k, 0 ≤ req.1 k ∧ req.1 k ≤ ∑ l : Fin n, M.r l k} = 0
  rw [Measure.map_apply hφ hmeas]
  have hpre : φ ⁻¹'
      {req : Request m | ¬ ∀ k, 0 ≤ req.1 k ∧ req.1 k ≤ ∑ l : Fin n, M.r l k} = ∅ := by
    ext u
    simp only [φ, Set.mem_preimage, Set.mem_ofPred_eq, not_forall, not_and, not_le,
      Set.mem_empty_iff_false, iff_false, not_exists, not_lt]
    intro k
    exact ⟨M.r_nonneg i k, Finset.single_le_sum (fun l _ ↦ M.r_nonneg l k) (Finset.mem_univ i)⟩
  rw [hpre, measure_empty, mul_zero]

/-- Under `M.arrivalMeasure`, all request reward coordinates are almost surely nonnegative. -/
theorem ae_arrivalMeasure_reward_nonneg {m n : ℕ} (M : FiniteRewardModel m n) :
    ∀ᵐ req ∂M.arrivalMeasure, ∀ j, 0 ≤ req.1 j :=
  (ae_arrivalMeasure_reward_bounds M).mono fun _ h j ↦ (h j).1

/-- `atp2Val M rVal rem cState` is always nonnegative. -/
theorem atp2Val_nonneg {m n : ℕ} (M : FiniteRewardModel m n) (rVal : Fin n → ℝ)
    (rem : ℕ) (cState : Fin m → ℝ) :
    0 ≤ atp2Val M rVal rem cState := by
  rw [atp2Val_def, expectedPolicyReward_def]
  refine integral_nonneg_of_ae ?_
  have hae : ∀ᵐ I ∂(arrivalMeasure M.arrivalMeasure rem), ∀ t j, 0 ≤ (I t).1 j := by
    rw [arrivalMeasure_def, Filter.eventually_all]
    intro t
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin rem ↦ M.arrivalMeasure)).eventually
      (ae_arrivalMeasure_reward_nonneg M)
  filter_upwards [hae] with I hI
  rw [policyReward_def]
  refine Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hI t j) ?_
  rcases (atp2Policy M rVal rem cState).zero_or_one t (prefixPath I t) j with h0 | h1 <;>
    linarith

/-- Uniform deterministic upper bound on `atp2Val M rVal rem cState`. -/
theorem atp2Val_le_sum {m n : ℕ} (M : FiniteRewardModel m n) (rVal : Fin n → ℝ)
    (rem : ℕ) (cState : Fin m → ℝ) :
    atp2Val M rVal rem cState ≤ (rem : ℝ) * ∑ k : Fin m, ∑ l : Fin n, M.r l k := by
  rw [atp2Val_def, expectedPolicyReward_def]
  have hreq : ∀ᵐ req ∂M.arrivalMeasure, ∀ k, |req.1 k| ≤ ∑ l : Fin n, M.r l k :=
    (ae_arrivalMeasure_reward_bounds M).mono fun _ h k ↦ by
      rw [abs_of_nonneg (h k).1]
      exact (h k).2
  have hae : ∀ᵐ I ∂(arrivalMeasure M.arrivalMeasure rem),
      ∀ t k, |(I t).1 k| ≤ ∑ l : Fin n, M.r l k := by
    rw [arrivalMeasure_def, Filter.eventually_all]
    intro t
    exact (Measure.tendsto_eval_ae_ae
      (μ := fun _ : Fin rem ↦ M.arrivalMeasure) (i := t)).eventually hreq
  have hbd : ∀ᵐ I ∂(arrivalMeasure M.arrivalMeasure rem),
      policyReward (atp2Policy M rVal rem cState) I ≤
        (rem : ℝ) * ∑ k : Fin m, ∑ l : Fin n, M.r l k := by
    filter_upwards [hae] with I hI
    calc
      policyReward _ I ≤ |policyReward _ I| := le_abs_self _
      _ ≤ ∑ t : Fin rem, ∑ k : Fin m, |(I t).1 k| := abs_policyReward_le _ I
      _ ≤ ∑ _t : Fin rem, ∑ k : Fin m, ∑ l : Fin n, M.r l k :=
        Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun k _ ↦ hI t k
      _ = (rem : ℝ) * ∑ k : Fin m, ∑ l : Fin n, M.r l k := by simp
  exact (integral_mono_ae
    (integrable_policyReward_of_integrable _ M.integrable_reward_arrivalMeasure)
    (integrable_const _) hbd).trans_eq (by simp)

private theorem atp2Run_shift {m n : ℕ} (M : FiniteRewardModel m n) (rVal : Fin n → ℝ)
    (rem : ℕ) (c : Fin m → ℝ) :
    ∀ (k : ℕ) (h : Fin (k + 1) → Request m),
      atp2Run M rVal (rem + 1) c (k + 1) h =
        atp2Run M rVal rem (atp2Step M rVal (rem + 1) c (h 0)).2 k (fun u ↦ h u.succ) := by
  intro k
  induction k with
  | zero =>
    intro h
    simp [atp2Run]
  | succ k ih =>
    intro h
    have hprev := ih (fun u : Fin (k + 1) ↦ h u.castSucc)
    have hcast0 : ((0 : Fin (k + 1)).castSucc) = (0 : Fin (k + 2)) := rfl
    have heq_sub : (rem + 1) - (k + 1) = rem - k := Nat.succ_sub_succ rem k
    rw [atp2Run]
    rw [hprev]
    simp only [hcast0, heq_sub]
    have harg1 : (fun u : Fin k ↦ h u.succ.castSucc) =
        fun u : Fin k ↦ h u.castSucc.succ := by
      ext u <;> rfl
    have harg2 : h (Fin.last (k + 1)) = h (Fin.last k).succ :=
      congrArg h (Fin.ext (by simp))
    rw [atp2Run, harg1, harg2]

private noncomputable def insertZeroReq {m rem : ℕ} (req : Request m)
    (I_rest : SamplePath m rem) : SamplePath m (rem + 1) :=
  (0 : Fin (rem + 1)).insertNth (α := fun _ ↦ Request m) req I_rest

private theorem policyReward_atp2Policy_insertZeroReq {m n : ℕ} (M : FiniteRewardModel m n)
    (rVal : Fin n → ℝ) (rem : ℕ) (c : Fin m → ℝ) (req : Request m)
    (I_rest : SamplePath m rem) :
    policyReward (atp2Policy M rVal (rem + 1) c) (insertZeroReq req I_rest) =
      (∑ j : Fin m, req.1 j * atp2StepAssign (atp2Step M rVal (rem + 1) c req).1 j) +
        policyReward (atp2Policy M rVal rem (atp2Step M rVal (rem + 1) c req).2) I_rest := by
  rw [policyReward_def, Fin.sum_univ_succ]
  congr 1
  · have h0_req : insertZeroReq req I_rest 0 = req :=
      Fin.insertNth_apply_same (α := fun _ ↦ Request m) 0 req I_rest
    rw [h0_req, atp2Policy_def]; dsimp only [Fin.val_zero, Nat.sub_zero, atp2Run]
    have h0_pref :
        prefixPath (insertZeroReq req I_rest) 0 (Fin.last (0 : Fin (rem + 1)).1) = req := by
      rw [prefixPath_apply, ← h0_req]; congr 1
    dsimp only [Fin.val_zero] at h0_pref; rw [h0_pref]
  · rw [policyReward_def]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hs_req : insertZeroReq req I_rest s.succ = I_rest s := by simp [insertZeroReq]
    rw [hs_req, atp2Policy_def, atp2Policy_def]; dsimp only [Fin.val_succ]
    have hrem : (rem + 1) - (s.1 + 1) = rem - s.1 := Nat.succ_sub_succ rem s.1
    have hpref0 : prefixPath (insertZeroReq req I_rest) s.succ (Fin.castSucc (0 : Fin (s.1 + 1))) =
        req := by
      rw [prefixPath_apply]
      have hidx : Fin.castLE (Nat.succ_le_of_lt s.succ.isLt)
          (Fin.castSucc (0 : Fin (s.1 + 1))) = 0 := Fin.ext rfl
      rw [hidx]; exact Fin.insertNth_apply_same (α := fun _ ↦ Request m) 0 req I_rest
    have hpref_cast : (fun u : Fin s.1 ↦
        prefixPath (insertZeroReq req I_rest) s.succ u.succ.castSucc) =
        fun u : Fin s.1 ↦ prefixPath I_rest s u.castSucc := by
      ext u <;> simp [prefixPath_apply, insertZeroReq]
    have hlast : prefixPath (insertZeroReq req I_rest) s.succ (Fin.last (s.1 + 1)) =
        prefixPath I_rest s (Fin.last s.1) := by
      rw [prefixPath_apply, prefixPath_apply,
        show insertZeroReq req I_rest (Fin.castLE _ (Fin.last (s.1 + 1))) =
          insertZeroReq req I_rest s.succ from congrArg _ (Fin.ext (by simp)),
        hs_req]
      exact congrArg I_rest (Fin.ext (by simp))
    have hrun := atp2Run_shift M rVal rem c s.1
      (fun v : Fin (s.1 + 1) ↦ prefixPath (insertZeroReq req I_rest) s.succ v.castSucc)
    change (∑ j : Fin m, (I_rest s).1 j * atp2StepAssign (atp2Step M rVal ((rem + 1) - (s.1 + 1))
          (atp2Run M rVal (rem + 1) c (s.1 + 1)
            fun v ↦ prefixPath (insertZeroReq req I_rest) s.succ v.castSucc)
          (prefixPath (insertZeroReq req I_rest) s.succ (Fin.last (s.1 + 1)))).1 j) =
      ∑ j : Fin m, (I_rest s).1 j * atp2StepAssign (atp2Step M rVal (rem - s.1)
          (atp2Run M rVal rem (atp2Step M rVal (rem + 1) c req).2 s.1
            fun u ↦ prefixPath I_rest s u.castSucc) (prefixPath I_rest s (Fin.last s.1))).1 j
    rw [hrem, hrun, hpref0, hpref_cast, hlast]

/-- Bellman recursion for `atp2Val M rVal (rem + 1) cState` under `IsResourceIndep M rVal`. -/
theorem atp2Val_succ {m n : ℕ} (M : FiniteRewardModel m n) (rVal : Fin n → ℝ)
    (hr : IsResourceIndep M rVal) (hm : 0 < m) (rem : ℕ) {cState : Fin m → ℝ}
    (hc : 0 ≤ cState (maxCapIndex hm cState)) :
    atp2Val M rVal (rem + 1) cState =
      (1 - ∑ i : Fin n, M.p i * ProbabilityTheory.cdf (M.sizeLaw i)
        (min (ENNReal.ofReal (cState (maxCapIndex hm cState)))
          (ENNReal.ofReal (rVal i) * sharedThreshold M rVal (rem + 1) cState)).toReal) *
          atp2Val M rVal rem cState +
        ∑ i : Fin n, M.p i *
          (rVal i * ProbabilityTheory.cdf (M.sizeLaw i)
            (min (ENNReal.ofReal (cState (maxCapIndex hm cState)))
              (ENNReal.ofReal (rVal i) * sharedThreshold M rVal (rem + 1) cState)).toReal +
            ∫ u in Set.Ioc 0
              (min (ENNReal.ofReal (cState (maxCapIndex hm cState)))
                (ENNReal.ofReal (rVal i) * sharedThreshold M rVal (rem + 1) cState)).toReal,
              atp2Val M rVal rem (Function.update cState (maxCapIndex hm cState)
                (cState (maxCapIndex hm cState) - u)) ∂(M.sizeLaw i)) := by
  let ν := M.arrivalMeasure
  let μRest := Measure.pi (fun _ : Fin rem ↦ ν)
  let μAll := Measure.pi (fun _ : Fin (rem + 1) ↦ ν)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (rem + 1) ↦ Request m) 0
  have hmp : MeasurePreserving e.symm (ν.prod μRest) μAll :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (rem + 1) ↦ ν) 0).symm
  let F : SamplePath m (rem + 1) → ℝ := policyReward (atp2Policy M rVal (rem + 1) cState)
  have hF : Integrable F μAll := by
    have hF0 : Integrable F (arrivalMeasure ν (rem + 1)) :=
      integrable_policyReward_of_integrable _ M.integrable_reward_arrivalMeasure
    rwa [arrivalMeasure_def] at hF0
  have hG : Integrable (F ∘ e.symm) (ν.prod μRest) :=
    (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr hF
  have h1 : atp2Val M rVal (rem + 1) cState =
      ∫ req, (∫ I_rest, F (insertZeroReq req I_rest) ∂(arrivalMeasure ν rem)) ∂ν := by
    rw [atp2Val_def, expectedPolicyReward_def, arrivalMeasure_def, arrivalMeasure_def]
    exact (hmp.integral_comp' F).symm.trans (integral_prod (F ∘ e.symm) hG)
  have hreq_int : Integrable (fun req : Request m ↦
      ∫ I_rest, F (insertZeroReq req I_rest) ∂(arrivalMeasure ν rem)) ν := by
    rw [arrivalMeasure_def]; exact hG.integral_prod_left
  rw [h1, M.integral_arrivalMeasure_of_integrable hreq_int]
  let j_t := maxCapIndex hm cState
  let θ := sharedThreshold M rVal (rem + 1) cState
  let hCut : Fin n → ℝ≥0∞ := fun i ↦ min (ENNReal.ofReal (cState j_t)) (ENNReal.ofReal (rVal i) * θ)
  have hCut_lt : ∀ i, hCut i < ⊤ := fun i ↦ (min_le_left _ _).trans_lt ENNReal.ofReal_lt_top
  have hCut_iff : ∀ i u, ENNReal.ofReal u ≤ hCut i ↔ u ≤ (hCut i).toReal := fun i u ↦
    ⟨fun hu ↦ by
      rcases le_or_gt u 0 with hu0 | _
      · exact hu0.trans ENNReal.toReal_nonneg
      · exact (ENNReal.ofReal_le_iff_le_toReal (hCut_lt i).ne).mp hu,
     fun hu ↦ ENNReal.ofReal_le_of_le_toReal hu⟩
  have hr' := (isResourceIndep_iff M rVal).mp hr
  have hi_eval : ∀ i : Fin n,
      ∫ u, ∫ I_rest, F (insertZeroReq (M.r i, fun k ↦ M.b i k * u) I_rest)
          ∂(arrivalMeasure ν rem) ∂(M.sizeLaw i) =
        (1 - ProbabilityTheory.cdf (M.sizeLaw i) (hCut i).toReal) * atp2Val M rVal rem cState +
          (rVal i * ProbabilityTheory.cdf (M.sizeLaw i) (hCut i).toReal +
            ∫ u in Set.Ioc 0 (hCut i).toReal,
              atp2Val M rVal rem (Function.update cState j_t (cState j_t - u))
              ∂(M.sizeLaw i)) := by
    intro i
    let g : ℝ → ℝ := fun u ↦ atp2Val M rVal rem (Function.update cState j_t (cState j_t - u))
    have hg_meas : Measurable g := (measurable_atp2Val M rVal rem).comp
      (Measurable.of_eval fun k ↦ by
        by_cases hk : k = j_t
        · subst hk; simp only [Function.update_self]; exact measurable_const.sub measurable_id
        · simp only [Function.update_of_ne hk]; exact measurable_const)
    have hg_bd : ∀ u, |g u| ≤ (rem : ℝ) * ∑ k : Fin m, ∑ l : Fin n, M.r l k := fun u ↦ by
      have h0 : 0 ≤ atp2Val M rVal rem (Function.update cState j_t (cState j_t - u)) :=
        atp2Val_nonneg M rVal rem _
      dsimp only [g]; rw [abs_of_nonneg h0]; exact atp2Val_le_sum M rVal rem _
    have hinner : ∀ u : ℝ,
        ∫ I_rest, F (insertZeroReq (M.r i, fun k ↦ M.b i k * u) I_rest) ∂(arrivalMeasure ν rem) =
          (∑ j : Fin m, (M.r i j) *
              atp2StepAssign (atp2Step M rVal (rem + 1) cState
                (M.r i, fun k ↦ M.b i k * u)).1 j) +
            atp2Val M rVal rem
              (atp2Step M rVal (rem + 1) cState (M.r i, fun k ↦ M.b i k * u)).2 := by
      intro u; let req : Request m := (M.r i, fun k ↦ M.b i k * u)
      have hcongr : (fun I_rest : SamplePath m rem ↦ F (insertZeroReq req I_rest)) =
          fun I_rest ↦ (∑ j : Fin m, req.1 j *
              atp2StepAssign (atp2Step M rVal (rem + 1) cState req).1 j) +
            policyReward (atp2Policy M rVal rem (atp2Step M rVal (rem + 1) cState req).2)
              I_rest := by
        ext I_rest; exact policyReward_atp2Policy_insertZeroReq M rVal rem cState req I_rest
      rw [hcongr, integral_add (integrable_const _)
        (integrable_policyReward_of_integrable _ M.integrable_reward_arrivalMeasure),
        integral_const, smul_eq_mul,
        show (arrivalMeasure ν rem).real Set.univ = 1 from by simp [measureReal_def],
        one_mul, ← expectedPolicyReward_def, ← atp2Val_def]
    simp_rw [hinner]
    have hae_u :
        (fun u : ℝ ↦
          (∑ j : Fin m, M.r i j *
              atp2StepAssign (atp2Step M rVal (rem + 1) cState
                (M.r i, fun k ↦ M.b i k * u)).1 j) +
            atp2Val M rVal rem (atp2Step M rVal (rem + 1) cState
              (M.r i, fun k ↦ M.b i k * u)).2) =ᵐ[M.sizeLaw i]
        (fun u : ℝ ↦
          if u ≤ (hCut i).toReal then rVal i + g u else atp2Val M rVal rem cState) := by
      filter_upwards [M.ae_size_pos i] with u hu
      have hb_eq : (fun k : Fin m ↦ M.b i k * u) = fun _ ↦ u := by
        ext k; rw [hr'.2 i k, one_mul]
      have hstep := atp2Step_of_eq_r M rVal (rem + 1) cState (M.r i, fun k ↦ M.b i k * u) hm
        (i := i) rfl
      rw [hb_eq] at hstep ⊢; dsimp only at hstep
      have hcond_iff : (0 ≤ u ∧ (∀ _ : Fin m, u = u) ∧ 0 ≤ cState j_t ∧
          ENNReal.ofReal u ≤ hCut i) ↔ u ≤ (hCut i).toReal :=
        ⟨fun h ↦ (hCut_iff i u).mp h.2.2.2,
         fun hu_le ↦ ⟨hu.le, fun _ ↦ rfl, hc, (hCut_iff i u).mpr hu_le⟩⟩
      by_cases hu_le : u ≤ (hCut i).toReal
      · have hcond := hcond_iff.mpr hu_le
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)] at hstep
        rw [hstep, ite_eq_left_iff.mpr (fun h ↦ absurd hu_le h)]; dsimp only
        rw [show ∑ j : Fin m, M.r i j * atp2StepAssign (some j_t) j = rVal i by
          rw [Finset.sum_eq_single j_t]
          · simp [hr'.1 i j_t]
          · intro j _ hj; simp [hj.symm]
          · intro hj_t; exact (hj_t (Finset.mem_univ j_t)).elim]
      · have hcond := mt hcond_iff.mp hu_le
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond)] at hstep
        rw [hstep, ite_eq_right_iff.mpr (fun h ↦ absurd h hu_le)]; simp
    rw [integral_congr_ae hae_u]
    let S : Set ℝ := Set.Iic (hCut i).toReal
    have hsplit : (fun u : ℝ ↦ if u ≤ (hCut i).toReal then rVal i + g u else
          atp2Val M rVal rem cState) =
        fun u ↦ S.indicator (fun x ↦ rVal i + g x) u +
          Sᶜ.indicator (fun _ ↦ atp2Val M rVal rem cState) u := by
      ext u; by_cases hu : u ≤ (hCut i).toReal
      · have hm_in : u ∈ S := hu; have hm_not : u ∉ Sᶜ := fun h ↦ h hm_in
        simp only [ite_eq_left_iff.mpr (fun h ↦ absurd hu h), Set.indicator_of_mem hm_in,
          Set.indicator_of_notMem hm_not, add_zero]
      · have hm_not : u ∉ S := hu; have hm_in : u ∈ Sᶜ := hu
        simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hu), Set.indicator_of_notMem hm_not,
          Set.indicator_of_mem hm_in, zero_add]
    have hg_int : Integrable g (M.sizeLaw i) :=
      Integrable.of_bound hg_meas.aestronglyMeasurable
        ((rem : ℝ) * ∑ k : Fin m, ∑ l : Fin n, M.r l k) (ae_of_all _ hg_bd)
    have hint1 : Integrable (S.indicator fun x ↦ rVal i + g x) (M.sizeLaw i) :=
      ((integrable_const _).add hg_int).indicator measurableSet_Iic
    have hint2 : Integrable (Sᶜ.indicator fun _ ↦ atp2Val M rVal rem cState) (M.sizeLaw i) :=
      (integrable_const _).indicator measurableSet_Iic.compl
    rw [hsplit, integral_add hint1 hint2, integral_indicator measurableSet_Iic,
      integral_indicator measurableSet_Iic.compl]
    have hconst_c : ∫ _u in Sᶜ, atp2Val M rVal rem cState ∂(M.sizeLaw i) =
        (1 - ProbabilityTheory.cdf (M.sizeLaw i) (hCut i).toReal) * atp2Val M rVal rem cState := by
      rw [setIntegral_const, smul_eq_mul, measureReal_compl measurableSet_Iic,
        show (M.sizeLaw i).real Set.univ = 1 from by simp [measureReal_def],
        ← ProbabilityTheory.cdf_eq_real]
    have hint_r_g : ∫ u in S, rVal i + g u ∂(M.sizeLaw i) =
        rVal i * ProbabilityTheory.cdf (M.sizeLaw i) (hCut i).toReal +
          ∫ u in Set.Ioc 0 (hCut i).toReal, g u ∂(M.sizeLaw i) := by
      rw [integral_add (integrable_const _).integrableOn hg_int.integrableOn,
        setIntegral_const, smul_eq_mul, mul_comm _ (rVal i), ← ProbabilityTheory.cdf_eq_real]
      congr 1; refine setIntegral_congr_set ?_
      filter_upwards [M.ae_size_pos i] with u hu
      exact ⟨fun hle ↦ ⟨hu, hle⟩, fun h ↦ h.2⟩
    rw [hint_r_g, hconst_c]; ring
  simp_rw [hi_eval]
  have hsum_split :
      ∑ i : Fin n, M.p i *
          ((1 - ProbabilityTheory.cdf (M.sizeLaw i) (hCut i).toReal) *
              atp2Val M rVal rem cState +
            (rVal i * ProbabilityTheory.cdf (M.sizeLaw i) (hCut i).toReal +
              ∫ u in Set.Ioc 0 (hCut i).toReal,
                atp2Val M rVal rem (Function.update cState j_t (cState j_t - u))
                ∂(M.sizeLaw i))) =
        (∑ i : Fin n, M.p i * (1 - ProbabilityTheory.cdf (M.sizeLaw i) (hCut i).toReal)) *
            atp2Val M rVal rem cState +
          ∑ i : Fin n, M.p i *
            (rVal i * ProbabilityTheory.cdf (M.sizeLaw i) (hCut i).toReal +
              ∫ u in Set.Ioc 0 (hCut i).toReal,
                atp2Val M rVal rem (Function.update cState j_t (cState j_t - u))
                ∂(M.sizeLaw i)) := by
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hcoeff :
      ∑ i : Fin n, M.p i * (1 - ProbabilityTheory.cdf (M.sizeLaw i) (hCut i).toReal) =
        1 - ∑ i : Fin n, M.p i * ProbabilityTheory.cdf (M.sizeLaw i) (hCut i).toReal := by
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, M.p_sum_eq_one]
  rw [hsum_split, hcoeff]

end ATP2Bellman

/-! ### Maximum reward, horizon cutoff, and prophet-gap helpers -/

section ATP2Setup

/-- Maximum reward `r_{\max} = \max(0, \max_i r_i)` across reward types. -/
noncomputable def maxReward {n : ℕ} (rVal : Fin n → ℝ) : ℝ :=
  if hn : 0 < n then max 0 (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ rVal) else 0

/-- Unfolding lemma for `maxReward`. -/
theorem maxReward_def {n : ℕ} (rVal : Fin n → ℝ) :
    maxReward rVal =
      if hn : 0 < n then max 0 (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ rVal) else 0 := (rfl)

/-- `maxReward rVal` is always nonnegative. -/
theorem maxReward_nonneg {n : ℕ} (rVal : Fin n → ℝ) : 0 ≤ maxReward rVal := by
  rw [maxReward_def]; split_ifs <;> simp

/-- Every coordinate `rVal i` is bounded above by `maxReward rVal`. -/
theorem le_maxReward {n : ℕ} (rVal : Fin n → ℝ) (i : Fin n) : rVal i ≤ maxReward rVal := by
  have hn : 0 < n := Fin.pos i
  simp only [maxReward_def, hn, ↓reduceDIte]
  exact (Finset.le_sup' rVal (Finset.mem_univ i)).trans (le_max_right _ _)

/-- Strict positivity of `maxReward rVal` when some type has positive reward. -/
theorem maxReward_pos {n : ℕ} (rVal : Fin n → ℝ) (hpos : ∃ i, 0 < rVal i) :
    0 < maxReward rVal :=
  let ⟨i, hi⟩ := hpos; hi.trans_le (le_maxReward rVal i)

/-- Under `IsResourceIndep M rVal`, `atp2Val M rVal rem cState ≤ rem * maxReward rVal`. -/
theorem atp2Val_le_mul_maxReward {m n : ℕ} (M : FiniteRewardModel m n) (rVal : Fin n → ℝ)
    (hr : IsResourceIndep M rVal) (rem : ℕ) (cState : Fin m → ℝ) :
    atp2Val M rVal rem cState ≤ (rem : ℝ) * maxReward rVal := by
  rw [atp2Val_def, expectedPolicyReward_def]
  have hr' := (isResourceIndep_iff M rVal).mp hr
  have hreq : ∀ᵐ req ∂M.arrivalMeasure, ∀ j, 0 ≤ req.1 j ∧ req.1 j ≤ maxReward rVal := by
    rw [FiniteRewardModel.arrivalMeasure_def, ae_iff]
    have hfst : Measurable (fun req : Request m ↦ req.1) := measurable_fst
    have hmeas : MeasurableSet {req : Request m |
        ¬ ∀ j, 0 ≤ req.1 j ∧ req.1 j ≤ maxReward rVal} := by
      rw [show {req : Request m | ¬ ∀ j, 0 ≤ req.1 j ∧ req.1 j ≤ maxReward rVal} =
        (⋂ j : Fin m, ({req : Request m | (0 : ℝ) ≤ req.1 j} ∩
          {req | req.1 j ≤ maxReward rVal}))ᶜ from by ext req; simp [imp_iff_not_or]]
      exact (MeasurableSet.iInter fun j ↦
        (measurableSet_le measurable_const ((measurable_pi_apply j).comp hfst)).inter
          (measurableSet_le ((measurable_pi_apply j).comp hfst) measurable_const)).compl
    rw [FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    let φ : ℝ → Request m := fun u ↦ (M.r i, fun j ↦ M.b i j * u)
    have hφ : Measurable φ := measurable_const.prodMk
      (Measurable.of_eval fun j ↦ (measurable_const (a := M.b i j)).mul measurable_id)
    change ENNReal.ofReal (M.p i) * ((M.sizeLaw i).map φ)
      {req : Request m | ¬ ∀ j, 0 ≤ req.1 j ∧ req.1 j ≤ maxReward rVal} = 0
    rw [Measure.map_apply hφ hmeas]
    have hpre : φ ⁻¹' {req : Request m | ¬ ∀ j, 0 ≤ req.1 j ∧ req.1 j ≤ maxReward rVal} = ∅ := by
      ext u; simp only [φ, Set.mem_preimage, Set.mem_ofPred_eq, not_forall, not_and, not_le,
        Set.mem_empty_iff_false, iff_false, not_exists, not_lt]
      intro j; exact ⟨M.r_nonneg i j, (hr'.1 i j).symm ▸ le_maxReward rVal i⟩
    rw [hpre, measure_empty, mul_zero]
  have hae : ∀ᵐ I ∂(arrivalMeasure M.arrivalMeasure rem),
      ∀ t j, 0 ≤ (I t).1 j ∧ (I t).1 j ≤ maxReward rVal := by
    rw [arrivalMeasure_def, Filter.eventually_all]
    exact fun t ↦ (Measure.tendsto_eval_ae_ae
      (μ := fun _ : Fin rem ↦ M.arrivalMeasure) (i := t)).eventually hreq
  have hbd : ∀ᵐ I ∂(arrivalMeasure M.arrivalMeasure rem),
      policyReward (atp2Policy M rVal rem cState) I ≤ (rem : ℝ) * maxReward rVal := by
    filter_upwards [hae] with I hI
    rw [policyReward_def]
    calc ∑ t : Fin rem, ∑ j : Fin m,
          (I t).1 j * (atp2Policy M rVal rem cState).assign t (prefixPath I t) j
        ≤ ∑ _t : Fin rem, maxReward rVal := by
          refine Finset.sum_le_sum fun t _ ↦ ?_
          calc ∑ j : Fin m, (I t).1 j * (atp2Policy M rVal rem cState).assign t (prefixPath I t) j
              ≤ ∑ j : Fin m, maxReward rVal *
                  (atp2Policy M rVal rem cState).assign t (prefixPath I t) j := by
                refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hI t j).2 ?_
                rcases (atp2Policy M rVal rem cState).zero_or_one t (prefixPath I t) j with
                  h | h <;> linarith
            _ = maxReward rVal *
                  ∑ j : Fin m, (atp2Policy M rVal rem cState).assign t (prefixPath I t) j := by
                rw [Finset.mul_sum]
            _ ≤ maxReward rVal * 1 := mul_le_mul_of_nonneg_left
                ((atp2Policy M rVal rem cState).sum_le_one t _) (maxReward_nonneg rVal)
            _ = maxReward rVal := mul_one _
      _ = (rem : ℝ) * maxReward rVal := by simp
  exact (integral_mono_ae
    (integrable_policyReward_of_integrable _ M.integrable_reward_arrivalMeasure)
    (integrable_const _) hbd).trans_eq (by simp)

/-- Horizon cutoff `\hat{K}` beyond which `r_i \mu_t(c^t) \le \bar{\omega}`. -/
noncomputable def atp2CutIndex {m n : ℕ} (M : FiniteRewardModel m n) (rVal : Fin n → ℝ)
    (c : Fin m → ℝ) (ωbar : ℝ) : ℕ :=
  Nat.ceil ((∑ j : Fin m, c j) /
    (∑ i : Fin n, M.p i * intSize (M.sizeLaw i) (rVal i * (ωbar / maxReward rVal))))

/-- Unfolding lemma for `atp2CutIndex`. -/
theorem atp2CutIndex_def {m n : ℕ} (M : FiniteRewardModel m n) (rVal : Fin n → ℝ)
    (c : Fin m → ℝ) (ωbar : ℝ) :
    atp2CutIndex M rVal c ωbar = Nat.ceil ((∑ j : Fin m, c j) /
      (∑ i : Fin n, M.p i * intSize (M.sizeLaw i) (rVal i * (ωbar / maxReward rVal)))) := (rfl)

/-- Every `FiniteRewardModel` has at least one type with strictly positive arrival probability. -/
theorem exists_p_pos {m n : ℕ} (M : FiniteRewardModel m n) : ∃ i : Fin n, 0 < M.p i := by
  by_contra h; push Not at h
  have h0 : ∑ i : Fin n, M.p i = 0 :=
    Finset.sum_eq_zero fun i _ ↦ le_antisymm (h i) (M.p_nonneg i)
  linarith [M.p_sum_eq_one]

/-- In a resource-independent model with `0 < m`, every `rVal i` is nonnegative. -/
theorem rVal_nonneg_of_isResourceIndep {m n : ℕ} {M : FiniteRewardModel m n}
    {rVal : Fin n → ℝ} (hr : IsResourceIndep M rVal) (hm : 0 < m) (i : Fin n) : 0 ≤ rVal i := by
  have hr' := (isResourceIndep_iff M rVal).mp hr
  rw [← hr'.1 i ⟨0, hm⟩]; exact M.r_nonneg i ⟨0, hm⟩

/-- Positivity of `sharedIntSize` at the boundary multiplier `\bar{\omega} / r_{\max}`. -/
theorem sharedIntSize_cut_pos {m n : ℕ} {M : FiniteRewardModel m n} {rVal : Fin n → ℝ}
    {f : Fin n → ℝ → ℝ} {ωbar lam gam1 gam2 : ℝ}
    (hr_nn : ∀ i, 0 ≤ rVal i) (hpos : ∃ i, 0 < M.p i ∧ 0 < rVal i)
    (hTyp : ∀ i, IsTypicalClass (M.sizeLaw i) (f i) ωbar lam gam1 gam2)
    (hω : ∀ i, 0 < ProbabilityTheory.cdf (M.sizeLaw i) ωbar) :
    0 < sharedIntSize M rVal (ωbar / maxReward rVal) := by
  rw [sharedIntSize_eq_weightedIntSize]
  exact weightedIntSize_div_pos M.p_nonneg hr_nn hpos hTyp hω
    (maxReward_pos rVal (let ⟨i, _, hi⟩ := hpos; ⟨i, hi⟩)) (le_maxReward rVal)

/-- Beyond `atp2CutIndex M rVal c ωbar`, `sharedThreshold` is bounded by `\bar{\omega} / r_{\max}`
and is strictly less than `\top`. -/
theorem sharedThreshold_le_of_cutIndex {m n : ℕ} (M : FiniteRewardModel m n)
    (rVal : Fin n → ℝ) (hm : 0 < m) (hr : IsResourceIndep M rVal) {f : Fin n → ℝ → ℝ}
    {ωbar lam gam1 gam2 : ℝ}
    (hTyp : ∀ i, IsTypicalClass (M.sizeLaw i) (f i) ωbar lam gam1 gam2)
    (hω : ∀ i, 0 < ProbabilityTheory.cdf (M.sizeLaw i) ωbar)
    (hpos : ∃ i, 0 < M.p i ∧ 0 < rVal i)
    {c cState : Fin m → ℝ} (hcSum : ∑ j, cState j ≤ ∑ j, c j)
    {rem : ℕ} (hrem_pos : 0 < rem) (hrem : atp2CutIndex M rVal c ωbar ≤ rem) :
    sharedThreshold M rVal rem cState ≤ ENNReal.ofReal (ωbar / maxReward rVal) ∧
      sharedThreshold M rVal rem cState < ⊤ := by
  have hr_nn := rVal_nonneg_of_isResourceIndep hr hm
  have hden := sharedIntSize_cut_pos hr_nn hpos hTyp hω
  have hrem_ne : rem ≠ 0 := hrem_pos.ne'
  have ⟨i₀, _, hi₀⟩ := hpos
  have hB0 : 0 ≤ ωbar / maxReward rVal :=
    div_nonneg (hTyp i₀).ωbar_pos.le (maxReward_pos rVal ⟨i₀, hi₀⟩).le
  have hceil : (∑ j, c j) / sharedIntSize M rVal (ωbar / maxReward rVal) ≤ (rem : ℝ) :=
    (Nat.le_ceil _).trans (by simpa only [atp2CutIndex_def, ← sharedIntSize_def] using
      (Nat.cast_le.mpr hrem : (atp2CutIndex M rVal c ωbar : ℝ) ≤ rem))
  have hle : (∑ j, cState j) / (rem : ℝ) ≤ sharedIntSize M rVal (ωbar / maxReward rVal) := by
    have h1 : (∑ j, cState j) / (rem : ℝ) ≤ (∑ j, c j) / (rem : ℝ) :=
      div_le_div_of_nonneg_right hcSum (Nat.cast_nonneg rem)
    have h2 : (∑ j, c j) / (rem : ℝ) ≤ sharedIntSize M rVal (ωbar / maxReward rVal) := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hrem_pos)]
      exact (div_le_iff₀ hden).mp hceil |>.trans (mul_comm _ _).le
    exact h1.trans h2
  have hle_enn := sharedThreshold_le_of_le_sharedIntSize M rVal hrem_ne cState hB0 hle
  exact ⟨hle_enn, hle_enn.trans_lt ENNReal.ofReal_lt_top⟩

/-- Single-parameter prophet upper benchmark `rem * ∑ i, p_i * r_i * F_i(r_i * μ_{rem}(c))`. -/
noncomputable def atp2ProphetTerm {m n : ℕ} (M : FiniteRewardModel m n)
    (rVal : Fin n → ℝ) (rem : ℕ) (cState : Fin m → ℝ) : ℝ :=
  (rem : ℝ) * ∑ i : Fin n, M.p i * rVal i *
    cdfExt (M.sizeLaw i) (ENNReal.ofReal (rVal i) * sharedThreshold M rVal rem cState)

/-- Unfolding lemma for `atp2ProphetTerm`. -/
theorem atp2ProphetTerm_def {m n : ℕ} (M : FiniteRewardModel m n)
    (rVal : Fin n → ℝ) (rem : ℕ) (cState : Fin m → ℝ) :
    atp2ProphetTerm M rVal rem cState =
      (rem : ℝ) * ∑ i : Fin n, M.p i * rVal i *
        cdfExt (M.sizeLaw i) (ENNReal.ofReal (rVal i) * sharedThreshold M rVal rem cState) :=
  (rfl)

/-- Gap `atp2ProphetTerm - atp2Val` controlled by backward induction. -/
noncomputable def atp2RegretGap {m n : ℕ} (M : FiniteRewardModel m n)
    (rVal : Fin n → ℝ) (rem : ℕ) (cState : Fin m → ℝ) : ℝ :=
  atp2ProphetTerm M rVal rem cState - atp2Val M rVal rem cState

/-- Unfolding lemma for `atp2RegretGap`. -/
theorem atp2RegretGap_def {m n : ℕ} (M : FiniteRewardModel m n)
    (rVal : Fin n → ℝ) (rem : ℕ) (cState : Fin m → ℝ) :
    atp2RegretGap M rVal rem cState =
      atp2ProphetTerm M rVal rem cState - atp2Val M rVal rem cState := (rfl)

/-- Coarse bound `atp2RegretGap M rVal rem cState ≤ rem * maxReward rVal`. -/
theorem atp2RegretGap_le_mul_maxReward {m n : ℕ} (M : FiniteRewardModel m n)
    (rVal : Fin n → ℝ) (hr : IsResourceIndep M rVal) (hm : 0 < m) (rem : ℕ)
    (cState : Fin m → ℝ) :
    atp2RegretGap M rVal rem cState ≤ (rem : ℝ) * maxReward rVal := by
  have hr_nn := rVal_nonneg_of_isResourceIndep hr hm
  have hprop : atp2ProphetTerm M rVal rem cState ≤ (rem : ℝ) * maxReward rVal := by
    rw [atp2ProphetTerm_def]
    calc (rem : ℝ) * ∑ i : Fin n, M.p i * rVal i *
          cdfExt (M.sizeLaw i) (ENNReal.ofReal (rVal i) * sharedThreshold M rVal rem cState)
        ≤ (rem : ℝ) * ∑ i : Fin n, M.p i * maxReward rVal := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg rem)
          calc M.p i * rVal i * cdfExt (M.sizeLaw i) _
              ≤ M.p i * rVal i * 1 := mul_le_mul_of_nonneg_left (cdfExt_le_one _ _)
                (mul_nonneg (M.p_nonneg i) (hr_nn i))
            _ = M.p i * rVal i := mul_one _
            _ ≤ M.p i * maxReward rVal :=
                mul_le_mul_of_nonneg_left (le_maxReward rVal i) (M.p_nonneg i)
      _ = (rem : ℝ) * maxReward rVal := by
          rw [← Finset.sum_mul, M.p_sum_eq_one, one_mul]
  rw [atp2RegretGap_def]
  linarith [atp2Val_nonneg M rVal rem cState]

/-- Evaluates `cdfExt` on a product `ENNReal.ofReal r * θ` with `r ≥ 0` and `θ < ⊤`. -/
theorem cdfExt_ofReal_mul {μ : Measure ℝ} {r : ℝ} (hr : 0 ≤ r) {θ : ℝ≥0∞} (htop : θ ≠ ⊤) :
    cdfExt μ (ENNReal.ofReal r * θ) = ProbabilityTheory.cdf μ (r * θ.toReal) := by
  rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_mul hr,
    cdfExt_ofReal _ (mul_nonneg hr ENNReal.toReal_nonneg), ENNReal.ofReal_toReal htop]

/-- Evaluates `(min (ENNReal.ofReal a) (ENNReal.ofReal r * θ)).toReal` for `a, r ≥ 0` and
`θ < ⊤`. -/
theorem min_ofReal_mul_toReal {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) {θ : ℝ≥0∞}
    (htop : θ ≠ ⊤) :
    (min (ENNReal.ofReal a) (ENNReal.ofReal r * θ)).toReal = min a (r * θ.toReal) := by
  conv_lhs => rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_mul hr]
  by_cases h : a ≤ r * θ.toReal
  · rw [min_eq_left h, min_eq_left (ENNReal.ofReal_le_ofReal h), ENNReal.toReal_ofReal ha]
  · have hlt : r * θ.toReal ≤ a := (not_le.mp h).le
    rw [min_eq_right hlt, min_eq_right (ENNReal.ofReal_le_ofReal hlt),
      ENNReal.toReal_ofReal (mul_nonneg hr ENNReal.toReal_nonneg)]

end ATP2Setup

end Papers.arxiv_2012_07933

end
