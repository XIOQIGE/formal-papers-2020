module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fanny Dufossé, Christoph Dürr, Noël Nadal,
   Denis Trystram, Óscar C. Vásquez, "Scheduling with a processing time oracle",
   arXiv:2005.03394, https://arxiv.org/abs/2005.03394. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2005_03394.Defs
public import Papers.arxiv_2005_03394.Dominance
public import Papers.arxiv_2005_03394.AdaptiveStopRatio
public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Adaptive Model: `O(n³)` Boundary-Walk Algorithm (Section 6, Theorem 3)

This module formalizes Theorem 3 and the combinatorial grid algorithm (`main.tex:1224-1334`) of
*Scheduling with a processing time oracle* (`arXiv:2005.03394`).

## Main definitions

* `GridTableau`, `GridTableau.empty`, `GridTableau.mark`, `GridTableau.unmarkedCount`:
  upper-right combinatorial tableau on `{(c, d) | c + d ≤ n}`.
* `walkStateFrom`, `walkState`, `PathAvoids`, `GridTableau.IsSound`, `boundaryWalk`:
  grid-path trajectory and right-hugging boundary walk maximizing accumulated test cost `e`.
* `traceBoundaryAuxM`, `traceBoundaryM`, `markTableauM`, `optimalAdaptiveLoopM`,
  `optimalAdaptiveAlg`: corrected `O(n³)` `Cslib.Algorithms.Lean.TimeM ℕ` algorithm computing
  the optimal two-phase adaptive adversarial path `P*` and competitive ratio `R*`.

## Main results

* `optimalAdaptiveAlg_time_le` and `thm_adaptive_time_isBigO`: exact `≤ 23 * (n + 1)³` and
  asymptotic `O(n³)` running time bounds.
* `thm_adaptive_twoPhase_polytime` and `thm_adaptive_polytime_of_conjecture` (Theorem 3,
  `main.tex:1224-1226`): `optimalAdaptiveAlg` computes the optimal two-phase adaptive competitive
  ratio `ratioTwoPhase' p x n 0 0 0 n` and equilibrium path `P*` in `O(n³)` time (and under
  `TwoPhaseConjectureAdaptive`, computes `ratio p x n 0 0 0 n`).
* `paper_algo3_orientation_counterexample`: formalization-note witness on `n = 3, p = 5, x = 47/10`
  proving that every down-first path has ratio `≤ 7 / 6 < 407 / 347`, while the right-first path
  `![.long, .short, .short]` achieves `≥ 407 / 347`.
-/

public section

namespace Papers.arxiv_2005_03394

open Cslib.Algorithms.Lean

/-! ### Upper-Right Combinatorial Tableau (`main.tex:1224-1334`) -/

/-- Upper-right combinatorial tableau on the `n`-job grid `{(c, d) | c + d ≤ n}`:
row `c` has marked cells `{d | bound c ≤ d}`, and monotonicity `c₁ ≤ c₂ → bound c₁ ≤ bound c₂`
enforces the upper-right ideal property (`(c, d)` marked implies `(c', d')` marked for all
`c' ≤ c` and `d' ≥ d`). -/
@[ext]
structure GridTableau (n : ℕ) : Type where
  /-- Column threshold `bound c` for each row `c ∈ Fin (n + 1)`: cell `(c, d)` is marked iff
  `bound c ≤ d`. -/
  bound : Fin (n + 1) → ℕ
  /-- Upper-right ideal monotonicity: earlier rows have smaller or equal thresholds. -/
  mono : ∀ c₁ c₂ : Fin (n + 1), c₁ ≤ c₂ → bound c₁ ≤ bound c₂
  /-- Threshold never exceeds `n + 1`. -/
  le_succ : ∀ c : Fin (n + 1), bound c ≤ n + 1

/-- Whether grid cell `(c, d)` (with `c ≤ n`) is marked in tableau `T`. -/
def GridTableau.IsMarked {n : ℕ} (T : GridTableau n) (c : Fin (n + 1)) (d : ℕ) : Prop :=
  T.bound c ≤ d

/-- Empty tableau with no grid cells marked (`bound c = n + 1` for all `c`). -/
def GridTableau.empty (n : ℕ) : GridTableau n where
  bound := fun _ => n + 1
  mono := fun _ _ _ => le_rfl
  le_succ := fun _ => le_rfl

/-- Mark cell `(c, d)` and all cells `(c', d')` with `c' ≤ c` and `d' ≥ d`. -/
def GridTableau.mark {n : ℕ} (T : GridTableau n) (c : Fin (n + 1)) (d : ℕ) : GridTableau n where
  bound := fun c' => if c' ≤ c then min (T.bound c') d else T.bound c'
  mono := by
    intro c₁ c₂ hle
    by_cases h1 : c₁ ≤ c <;> by_cases h2 : c₂ ≤ c
    · simp only [h1, h2, ↓reduceIte]
      exact min_le_min (T.mono c₁ c₂ hle) le_rfl
    · simp only [h1, h2, ↓reduceIte]
      exact le_trans (min_le_left _ _) (T.mono c₁ c₂ hle)
    · exact absurd (le_trans hle h2) h1
    · simp only [h1, h2, ↓reduceIte]
      exact T.mono c₁ c₂ hle
  le_succ := by
    intro c'
    by_cases h1 : c' ≤ c
    · simp only [h1, ↓reduceIte]
      exact le_trans (min_le_left _ _) (T.le_succ c')
    · simp only [h1, ↓reduceIte]
      exact T.le_succ c'

/-- Number of unmarked cells in the triangular grid `{(c, d) | c + d ≤ n}`. -/
def GridTableau.unmarkedCount {n : ℕ} (T : GridTableau n) : ℕ :=
  ∑ c : Fin (n + 1), min (T.bound c) (n - c.val + 1)

private theorem GridTableau.unmarkedCount_le {n : ℕ} (T : GridTableau n) :
    T.unmarkedCount ≤ (n + 1) ^ 2 := by
  unfold GridTableau.unmarkedCount
  calc ∑ c : Fin (n + 1), min (T.bound c) (n - c.val + 1)
      ≤ ∑ _c : Fin (n + 1), (n + 1) := by
        apply Finset.sum_le_sum
        intro c _
        exact le_trans (min_le_right _ _) (by omega)
    _ = (n + 1) ^ 2 := by
        simp [sq]

private theorem GridTableau.unmarkedCount_mark_lt {n : ℕ} (T : GridTableau n)
    (c : Fin (n + 1)) (d : ℕ) (hcd : c.val + d ≤ n) (hunm : d < T.bound c) :
    (T.mark c d).unmarkedCount < T.unmarkedCount := by
  unfold GridTableau.unmarkedCount
  apply Finset.sum_lt_sum
  · intro c' _
    dsimp only [GridTableau.mark]
    split_ifs
    · exact min_le_min (min_le_left _ _) le_rfl
    · exact le_rfl
  · refine ⟨c, Finset.mem_univ c, ?_⟩
    dsimp only [GridTableau.mark]
    simp only [le_refl, ↓reduceIte]
    have h1 : min (T.bound c) d = d := min_eq_right hunm.le
    rw [h1]
    have h2 : d < n - c.val + 1 := by omega
    rw [min_eq_left h2.le]
    exact lt_min hunm h2

private theorem GridTableau.bound_zero_eq_zero_of_unmarkedCount_eq_zero {n : ℕ}
    (T : GridTableau n) (h0 : T.unmarkedCount = 0) :
    T.bound ⟨0, Nat.succ_pos n⟩ = 0 := by
  have hle : min (T.bound ⟨0, Nat.succ_pos n⟩) (n - 0 + 1) ≤ T.unmarkedCount := by
    unfold GridTableau.unmarkedCount
    exact Finset.single_le_sum (f := fun c : Fin (n + 1) => min (T.bound c) (n - c.val + 1))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)))
  omega

/-- Grid coordinates `(c, d, e)` reached from `(c, d, e)` after executing `steps`. -/
noncomputable def walkStateFrom (n : ℕ) : ℕ → ℕ → ℝ → List JobType → ℕ × ℕ × ℝ
  | c, d, e, [] => (c, d, e)
  | c, d, e, .short :: rest => walkStateFrom n (c + 1) d (e + ((n - c : ℕ) : ℝ)) rest
  | c, d, e, .long :: rest => walkStateFrom n c (d + 1) (e + ((n - c : ℕ) : ℝ)) rest

/-- Path vertex `(c, d, e)` reached after taking the prefix of steps `steps` from `(0, 0, 0)`. -/
noncomputable def walkState (n : ℕ) (steps : List JobType) : ℕ × ℕ × ℝ :=
  walkStateFrom n 0 0 0 steps

private theorem walkStateFrom_append (n : ℕ) (l₁ l₂ : List JobType) :
    ∀ (c d : ℕ) (e : ℝ),
    walkStateFrom n c d e (l₁ ++ l₂) =
      let s := walkStateFrom n c d e l₁
      walkStateFrom n s.1 s.2.1 s.2.2 l₂ := by
  induction l₁ with
  | nil => intro c d e; rfl
  | cons s rest ih =>
    intro c d e
    cases s with
    | short => exact ih (c + 1) d (e + ((n - c : ℕ) : ℝ))
    | long => exact ih c (d + 1) (e + ((n - c : ℕ) : ℝ))

private theorem walkStateFrom_mono_c (n : ℕ) (l : List JobType) :
    ∀ (c d : ℕ) (e : ℝ), c ≤ (walkStateFrom n c d e l).1 := by
  induction l with
  | nil => intro c d e; exact le_rfl
  | cons s rest ih =>
    intro c d e
    cases s with
    | short => exact le_trans (Nat.le_succ c) (ih (c + 1) d _)
    | long => exact ih c (d + 1) _

private theorem walkStateFrom_mono_d (n : ℕ) (l : List JobType) :
    ∀ (c d : ℕ) (e : ℝ), d ≤ (walkStateFrom n c d e l).2.1 := by
  induction l with
  | nil => intro c d e; exact le_rfl
  | cons s rest ih =>
    intro c d e
    cases s with
    | short => exact ih (c + 1) d _
    | long => exact le_trans (Nat.le_succ d) (ih c (d + 1) _)

private theorem walkState_take_mono_c (n : ℕ) (Q : List JobType) {a b : ℕ} (hab : a ≤ b) :
    (walkState n (Q.take a)).1 ≤ (walkState n (Q.take b)).1 := by
  have hsplit : Q.take b = Q.take a ++ (Q.drop a).take (b - a) := by
    have := List.take_add (i := a) (j := b - a) (l := Q)
    rwa [Nat.add_sub_of_le hab] at this
  unfold walkState
  rw [hsplit, walkStateFrom_append]
  exact walkStateFrom_mono_c n ((Q.drop a).take (b - a)) _ _ _

private theorem walkState_take_mono_d (n : ℕ) (Q : List JobType) {a b : ℕ} (hab : a ≤ b) :
    (walkState n (Q.take a)).2.1 ≤ (walkState n (Q.take b)).2.1 := by
  have hsplit : Q.take b = Q.take a ++ (Q.drop a).take (b - a) := by
    have := List.take_add (i := a) (j := b - a) (l := Q)
    rwa [Nat.add_sub_of_le hab] at this
  unfold walkState
  rw [hsplit, walkStateFrom_append]
  exact walkStateFrom_mono_d n ((Q.drop a).take (b - a)) _ _ _

/-- Whether a path `P : List JobType` (starting at `(c, d)`) avoids all marked cells of `T`
at every visited vertex (including its starting vertex `(c, d)`). -/
def PathAvoids {n : ℕ} (T : GridTableau n) : ℕ → ℕ → List JobType → Prop
  | c, d, [] => ∃ hc : c ≤ n, d < T.bound ⟨c, Nat.lt_succ_of_le hc⟩
  | c, d, .short :: rest =>
      (∃ hc : c ≤ n, d < T.bound ⟨c, Nat.lt_succ_of_le hc⟩) ∧ PathAvoids T (c + 1) d rest
  | c, d, .long :: rest =>
      (∃ hc : c ≤ n, d < T.bound ⟨c, Nat.lt_succ_of_le hc⟩) ∧ PathAvoids T c (d + 1) rest

private theorem not_pathAvoids_of_bound_zero {n : ℕ} (T : GridTableau n)
    (h0 : T.bound ⟨0, Nat.succ_pos n⟩ = 0) (l : List JobType) :
    ¬ PathAvoids T 0 0 l := by
  intro hav
  cases l with
  | nil =>
    rcases hav with ⟨_, hlt⟩
    omega
  | cons s rest =>
    cases s with
    | short =>
      rcases hav.1 with ⟨_, hlt⟩
      omega
    | long =>
      rcases hav.1 with ⟨_, hlt⟩
      omega

/-- A tableau `T` is sound at threshold `RStar` if every full path `Q : Fin n → JobType` that
does NOT avoid `T` has `pathMinStopRatio p x Q ≤ RStar`. -/
def GridTableau.IsSound {n : ℕ} (p x RStar : ℝ) (T : GridTableau n) : Prop :=
  ∀ Q : Fin n → JobType, ¬ PathAvoids T 0 0 ((List.finRange n).map Q) →
    pathMinStopRatio p x Q ≤ RStar

private theorem GridTableau.isSound_empty (p x RStar : ℝ) (n : ℕ) :
    (GridTableau.empty n).IsSound p x RStar := by
  intro Q hnot
  exfalso
  apply hnot
  have hgen : ∀ (c d : ℕ) (l : List JobType), c + d + l.length ≤ n →
      PathAvoids (GridTableau.empty n) c d l := by
    intro c d l
    induction l generalizing c d with
    | nil =>
      intro h
      exact ⟨by omega, by simp [GridTableau.empty]; omega⟩
    | cons step rest ih =>
      intro h
      cases step with
      | short =>
        exact ⟨⟨by omega, by simp [GridTableau.empty]; omega⟩,
          ih (c + 1) d (by simp at h; omega)⟩
      | long =>
        exact ⟨⟨by omega, by simp [GridTableau.empty]; omega⟩,
          ih c (d + 1) (by simp at h; omega)⟩
  exact hgen 0 0 ((List.finRange n).map Q) (by simp)

private theorem GridTableau.isSound_mono_R {n : ℕ} {p x R₁ R₂ : ℝ} {T : GridTableau n}
    (h : T.IsSound p x R₁) (hR : R₁ ≤ R₂) : T.IsSound p x R₂ :=
  fun Q hnot => le_trans (h Q hnot) hR

/-! ### `O(n³)` `TimeM ℕ` Algorithm (Theorem 3 & Corrected Algorithm 3) -/

/-- Right-hugging boundary path step: given current unmarked cell `(c, d)` with test cost `e` and
`rem` remaining steps (`c + d + rem = n`), prefers a right step `(c, d + 1)` whenever unmarked,
otherwise steps down to `(c + 1, d)`. Stops early and returns `Sum.inr (c', d')` upon hitting any
cell with `stopRatio ≤ RStar`; otherwise returns `Sum.inl (steps, minR, cMin, dMin)` where
`(cMin, dMin)` achieves `minR` along the full path. -/
noncomputable def traceBoundaryAuxM (p x RStar : ℝ) {n : ℕ} (T : GridTableau n) :
    (rem c d : ℕ) → (e : ℝ) → (minR : ℝ) → (cMin dMin : ℕ) →
      TimeM ℕ ((List JobType × ℝ × ℕ × ℕ) ⊕ (ℕ × ℕ))
  | 0, _, _, _, minR, cMin, dMin => pure (Sum.inl ([], minR, cMin, dMin))
  | rem' + 1, c, d, e, minR, cMin, dMin => do
      TimeM.tick 2
      let goRight : Bool := if hc : c ≤ n then decide (d + 1 < T.bound ⟨c, Nat.lt_succ_of_le hc⟩)
        else false
      let (step, c', d') := if goRight then (JobType.long, c, d + 1) else (JobType.short, c + 1, d)
      let e' : ℝ := e + ((n - c : ℕ) : ℝ)
      let r' ← computeStopRatioM p x n c' d' e'
      if r' ≤ RStar then
        pure (Sum.inr (c', d'))
      else
        let (minR', cMin', dMin') := if r' < minR then (r', c', d') else (minR, cMin, dMin)
        let res ← traceBoundaryAuxM p x RStar T rem' c' d' e' minR' cMin' dMin'
        match res with
        | Sum.inl (rest, mR, cm, dm) => pure (Sum.inl (step :: rest, mR, cm, dm))
        | Sum.inr failCell => pure (Sum.inr failCell)

/-- One full boundary-path probe from root `(0, 0, 0)` in `TimeM ℕ`:
either returns `Sum.inl (steps, minR, cMin, dMin)` (full path with `minR > RStar` attained at
`(cMin, dMin)`), or `Sum.inr (cFail, dFail)` (first cell on the boundary path with
`stopRatio ≤ RStar`). -/
noncomputable def traceBoundaryM (p x RStar : ℝ) {n : ℕ} (T : GridTableau n) :
    TimeM ℕ ((List JobType × ℝ × ℕ × ℕ) ⊕ (ℕ × ℕ)) := do
  let r0 ← computeStopRatioM p x n 0 0 0
  if r0 ≤ RStar then
    pure (Sum.inr (0, 0))
  else
    traceBoundaryAuxM p x RStar T n 0 0 0 r0 0 0

private theorem traceBoundaryAuxM_time_le (p x RStar : ℝ) {n : ℕ} (T : GridTableau n)
    (rem : ℕ) : ∀ (c d : ℕ) (e minR : ℝ) (cMin dMin : ℕ),
    (traceBoundaryAuxM p x RStar T rem c d e minR cMin dMin).time ≤ 22 * rem := by
  induction rem with
  | zero =>
    intro c d e minR cMin dMin
    simp [traceBoundaryAuxM]
  | succ rem' ih =>
    intro c d e minR cMin dMin
    unfold traceBoundaryAuxM
    dsimp only
    simp only [TimeM.time_bind, TimeM.time_tick, computeStopRatioM_time]
    set next := if (if hc : c ≤ n then decide (d + 1 < T.bound ⟨c, Nat.lt_succ_of_le hc⟩)
        else false) then (JobType.long, c, d + 1) else (JobType.short, c + 1, d)
    set r' := (computeStopRatioM p x n next.2.1 next.2.2 (e + ((n - c : ℕ) : ℝ))).ret
    by_cases hr : r' ≤ RStar
    · simp only [hr, ↓reduceIte, TimeM.time_pure]; omega
    · simp only [hr, ↓reduceIte, TimeM.time_bind]
      set mn := if r' < minR then (r', next.2.1, next.2.2) else (minR, cMin, dMin)
      have hih := ih next.2.1 next.2.2 (e + ((n - c : ℕ) : ℝ)) mn.1 mn.2.1 mn.2.2
      cases (traceBoundaryAuxM p x RStar T rem' next.2.1 next.2.2 (e + ((n - c : ℕ) : ℝ))
          mn.1 mn.2.1 mn.2.2).ret <;> simp only [TimeM.time_pure] <;> linarith [hih]

private theorem traceBoundaryM_time_le (p x RStar : ℝ) {n : ℕ} (T : GridTableau n) :
    (traceBoundaryM p x RStar T).time ≤ 22 * n + 20 := by
  unfold traceBoundaryM
  simp only [TimeM.time_bind, computeStopRatioM_time]
  split_ifs
  · simp only [TimeM.time_pure]; omega
  · have := traceBoundaryAuxM_time_le p x RStar T n 0 0 0 (computeStopRatioM p x n 0 0 0).ret 0 0
    omega

/-- Marking step in `TimeM ℕ`: charges `n + 1` ticks to update the row thresholds
`bound c' := min (bound c') d` for `c' ≤ c`. -/
def markTableauM {n : ℕ} (T : GridTableau n) (c : Fin (n + 1)) (d : ℕ) :
    TimeM ℕ (GridTableau n) := do
  TimeM.tick (n + 1)
  pure (T.mark c d)

/-- Main loop of the `O(n³)` adaptive algorithm (`optimalAdaptiveLoopM`), bounded by fuel
(initialized to `T.unmarkedCount ≤ (n + 1)²`). On every iteration where the root `(0, 0)` is
unmarked, `T.unmarkedCount` decreases strictly by at least `1`. -/
noncomputable def optimalAdaptiveLoopM (p x : ℝ) {n : ℕ} :
    ℕ → GridTableau n → ℝ → (Fin n → JobType) → TimeM ℕ ((Fin n → JobType) × ℝ)
  | 0, _, RStar, bestP => pure (bestP, RStar)
  | fuel + 1, T, RStar, bestP => do
      TimeM.tick 1
      if T.bound ⟨0, Nat.succ_pos n⟩ = 0 then
        pure (bestP, RStar)
      else
        let res ← traceBoundaryM p x RStar T
        match res with
        | Sum.inr (cf, df) =>
            let T' ← markTableauM T ⟨min cf n, Nat.lt_succ_of_le (min_le_right _ _)⟩ df
            optimalAdaptiveLoopM p x fuel T' RStar bestP
        | Sum.inl (steps, minR, cMin, dMin) =>
            let newP : Fin n → JobType := fun i => steps.getD i.val .short
            let T' ← markTableauM T ⟨min cMin n, Nat.lt_succ_of_le (min_le_right _ _)⟩ dMin
            optimalAdaptiveLoopM p x fuel T' minR newP

/-- Corrected `O(n³)` `TimeM ℕ` algorithm computing the optimal two-phase adaptive adversarial
path `P*` and optimal competitive ratio `R* = ratioTwoPhase'(0, 0, 0, n)`
(Theorem 3 & corrected Algorithm 3, `main.tex:1224-1334`). -/
noncomputable def optimalAdaptiveAlg (p x : ℝ) (n : ℕ) : TimeM ℕ ((Fin n → JobType) × ℝ) :=
  let T0 := GridTableau.empty n
  optimalAdaptiveLoopM p x T0.unmarkedCount T0 0 (fun _ => .short)

private theorem optimalAdaptiveLoopM_time_le (p x : ℝ) {n : ℕ} (fuel : ℕ) :
    ∀ (T : GridTableau n) (RStar : ℝ) (bestP : Fin n → JobType),
    (optimalAdaptiveLoopM p x fuel T RStar bestP).time ≤ fuel * (23 * n + 22) := by
  induction fuel with
  | zero =>
    intro T RStar bestP
    simp [optimalAdaptiveLoopM]
  | succ fuel' ih =>
    intro T RStar bestP
    unfold optimalAdaptiveLoopM
    simp only [TimeM.time_bind, TimeM.time_tick]
    split_ifs
    · simp only [TimeM.time_pure]; nlinarith
    · simp only [TimeM.time_bind]
      have htb := traceBoundaryM_time_le p x RStar T
      have hmk : ∀ (c : Fin (n + 1)) (d : ℕ), (markTableauM T c d).time = n + 1 := by
        intro c d; simp [markTableauM]
      cases (traceBoundaryM p x RStar T).ret with
      | inr failCell =>
        rcases failCell with ⟨cf, df⟩
        simp only [TimeM.time_bind]
        have hih := ih (markTableauM T ⟨min cf n, Nat.lt_succ_of_le (min_le_right _ _)⟩ df).ret
          RStar bestP
        rw [hmk]; nlinarith
      | inl tup =>
        rcases tup with ⟨steps, minR, cMin, dMin⟩
        simp only [TimeM.time_bind]
        have hih := ih (markTableauM T ⟨min cMin n, Nat.lt_succ_of_le (min_le_right _ _)⟩ dMin).ret
          minR (fun i => steps.getD i.val .short)
        rw [hmk]; nlinarith

/-- Exact cubic time bound on `optimalAdaptiveAlg`: at most `23 * (n + 1)³` unit real-RAM ticks. -/
theorem optimalAdaptiveAlg_time_le (p x : ℝ) (n : ℕ) :
    (optimalAdaptiveAlg p x n).time ≤ 23 * (n + 1) ^ 3 := by
  unfold optimalAdaptiveAlg
  have h1 := optimalAdaptiveLoopM_time_le p x (GridTableau.empty n).unmarkedCount
    (GridTableau.empty n) 0 (fun _ => .short)
  have h2 := (GridTableau.empty n).unmarkedCount_le
  nlinarith

/-- Asymptotic `O(n³)` running time of `optimalAdaptiveAlg` (Theorem 3, `main.tex:1224-1226`). -/
theorem thm_adaptive_time_isBigO (p x : ℝ) :
    (fun n : ℕ => ((optimalAdaptiveAlg p x n).time : ℝ)) =O[Filter.atTop]
      (fun n : ℕ => (n : ℝ) ^ 3) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨184, Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
  have hle : ((optimalAdaptiveAlg p x n).time : ℝ) ≤ 23 * ((n : ℝ) + 1) ^ 3 := by
    exact_mod_cast optimalAdaptiveAlg_time_le p x n
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnn : (0 : ℝ) ≤ ((optimalAdaptiveAlg p x n).time : ℝ) := Nat.cast_nonneg _
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (by positivity)]
  nlinarith [sq_nonneg ((n : ℝ) - 1)]

/-! ### Correctness Proof: Boundary Dominance, Tableau Soundness & Loop Invariant -/

/-- Pure right-hugging boundary sequence of length `k` from `(0, 0)` avoiding tableau `T`:
returns the `(c, d, e)` coordinates at step `k`. -/
noncomputable def boundaryWalk {n : ℕ} (T : GridTableau n) : ℕ → ℕ × ℕ × ℝ
  | 0 => (0, 0, 0)
  | k + 1 =>
      let (c, d, e) := boundaryWalk T k
      let e' := e + ((n - c : ℕ) : ℝ)
      if hc : c ≤ n then
        if d + 1 < T.bound ⟨c, Nat.lt_succ_of_le hc⟩ then (c, d + 1, e')
        else (c + 1, d, e')
      else (c + 1, d, e')

private theorem boundaryWalk_sum {n : ℕ} (T : GridTableau n) (k : ℕ) :
    (boundaryWalk T k).1 + (boundaryWalk T k).2.1 = k := by
  induction k with
  | zero => simp [boundaryWalk]
  | succ k' ih =>
    rcases h : boundaryWalk T k' with ⟨c, d, e⟩
    rw [h] at ih
    dsimp only at ih
    simp only [boundaryWalk, h]
    split_ifs <;> dsimp only <;> omega

private theorem boundaryWalk_unmarked {n : ℕ} (T : GridTableau n)
    (hroot : 0 < T.bound ⟨0, Nat.succ_pos n⟩) (k : ℕ) (hk : k ≤ n) :
    ∃ hc : (boundaryWalk T k).1 ≤ n,
      (boundaryWalk T k).2.1 < T.bound ⟨(boundaryWalk T k).1, Nat.lt_succ_of_le hc⟩ := by
  induction k with
  | zero =>
    exact ⟨Nat.zero_le n, hroot⟩
  | succ k' ih =>
    obtain ⟨hc, hd⟩ := ih (by omega)
    have hsum := boundaryWalk_sum T k'
    simp only [boundaryWalk, hc, ↓reduceDIte]
    split_ifs with hright
    · exact ⟨hc, hright⟩
    · have hc1 : (boundaryWalk T k').1 + 1 ≤ n := by omega
      refine ⟨hc1, lt_of_lt_of_le hd ?_⟩
      exact T.mono ⟨(boundaryWalk T k').1, Nat.lt_succ_of_le hc⟩
        ⟨(boundaryWalk T k').1 + 1, Nat.lt_succ_of_le hc1⟩ (by simp [Fin.le_def])

/-- Dominance of the right-hugging boundary walk: among all `k`-step paths avoiding tableau `T`,
`boundaryWalk T k` stays furthest left (minimizing `c`) and maximizes accumulated test cost `e`. -/
theorem boundaryWalk_dominates {n : ℕ} (T : GridTableau n) :
    ∀ (k : ℕ) (Q : List JobType), Q.length = k → k ≤ n →
      PathAvoids T 0 0 Q →
      let (cP, _, eP) := boundaryWalk T k
      let (cQ, dQ, eQ) := walkState n Q
      cP ≤ cQ ∧ eQ ≤ eP ∧ cQ + dQ = k := by
  suffices h : ∀ (k : ℕ) (cQ dQ : ℕ) (eQ : ℝ) (Q : List JobType),
      cQ + dQ = k → k + Q.length ≤ n →
      (boundaryWalk T k).1 ≤ cQ → eQ ≤ (boundaryWalk T k).2.2 →
      PathAvoids T cQ dQ Q →
      let (cEnd, dEnd, eEnd) := walkStateFrom n cQ dQ eQ Q
      (boundaryWalk T (k + Q.length)).1 ≤ cEnd ∧
      eEnd ≤ (boundaryWalk T (k + Q.length)).2.2 ∧
      cEnd + dEnd = k + Q.length by
    intro k Q hlen hkn hav
    have h0 := h 0 0 0 0 Q rfl (by omega) (by simp [boundaryWalk]) (by simp [boundaryWalk]) hav
    simpa [walkState, hlen] using h0
  intro k cQ dQ eQ Q
  induction Q generalizing k cQ dQ eQ with
  | nil =>
    intro hsum _ hc_le he_le _
    exact ⟨hc_le, he_le, hsum⟩
  | cons step rest ih =>
    intro hsum hkn hc_le he_le hav
    have hcP_le : (boundaryWalk T k).1 ≤ n := by
      have := boundaryWalk_sum T k; omega
    have hcost_step : ((n - cQ : ℕ) : ℝ) ≤ ((n - (boundaryWalk T k).1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (by omega)
    have hstep_c :
        match step with
        | .short => (boundaryWalk T (k + 1)).1 ≤ cQ + 1
        | .long => (boundaryWalk T (k + 1)).1 ≤ cQ := by
      have hPsum := boundaryWalk_sum T k
      cases step with
      | short =>
        simp only [boundaryWalk, hcP_le, ↓reduceDIte]
        split_ifs <;> dsimp only <;> omega
      | long =>
        rcases hav with ⟨_, hav_next⟩
        have hnext_unm : ∃ hc : cQ ≤ n, dQ + 1 < T.bound ⟨cQ, Nat.lt_succ_of_le hc⟩ := by
          cases rest with
          | nil => exact hav_next
          | cons s' r' => cases s' <;> exact hav_next.1
        obtain ⟨hcQ, hdQ1⟩ := hnext_unm
        simp only [boundaryWalk, hcP_le, ↓reduceDIte]
        by_cases hlt : (boundaryWalk T k).1 < cQ
        · split_ifs <;> dsimp only <;> omega
        · have heq_c : (boundaryWalk T k).1 = cQ := by omega
          have heq_d : (boundaryWalk T k).2.1 = dQ := by omega
          have hright : (boundaryWalk T k).2.1 + 1 <
              T.bound ⟨(boundaryWalk T k).1, Nat.lt_succ_of_le hcP_le⟩ := by
            simpa [heq_c, heq_d] using hdQ1
          simp only [hright, ↓reduceIte]
          omega
    have hstep_e : eQ + ((n - cQ : ℕ) : ℝ) ≤ (boundaryWalk T (k + 1)).2.2 := by
      simp only [boundaryWalk, hcP_le, ↓reduceDIte]
      split_ifs <;> dsimp only <;> linarith
    cases step with
    | short =>
      have hih := ih (k + 1) (cQ + 1) dQ (eQ + ((n - cQ : ℕ) : ℝ))
        (by omega) (by simp at hkn; omega) hstep_c hstep_e hav.2
      simpa [walkStateFrom, List.length_cons, Nat.add_assoc, Nat.add_comm 1] using hih
    | long =>
      have hih := ih (k + 1) cQ (dQ + 1) (eQ + ((n - cQ : ℕ) : ℝ))
        (by omega) (by simp at hkn; omega) hstep_c hstep_e hav.2
      simpa [walkStateFrom, List.length_cons, Nat.add_assoc, Nat.add_comm 1] using hih

private theorem boundaryWalk_forces_visit {n : ℕ} (T : GridTableau n)
    (k : ℕ) (hk : k ≤ n) (Q : List JobType) (hQlen : Q.length = n)
    (hav : PathAvoids T 0 0 Q)
    (hnot_mark : ¬ PathAvoids (T.mark ⟨(boundaryWalk T k).1,
      Nat.lt_succ_of_le (by have := boundaryWalk_sum T k; omega)⟩ (boundaryWalk T k).2.1) 0 0 Q) :
    let (cQ, dQ, eQ) := walkState n (Q.take k)
    cQ = (boundaryWalk T k).1 ∧ dQ = (boundaryWalk T k).2.1 ∧ eQ ≤ (boundaryWalk T k).2.2 := by
  have hQ_take_len : (Q.take k).length = k := by simp [hQlen, hk]
  have hav_take : ∀ m ≤ n, PathAvoids T 0 0 (Q.take m) := by
    intro m _
    have hgen : ∀ (c d : ℕ) (l : List JobType) (m : ℕ), PathAvoids T c d l →
        PathAvoids T c d (l.take m) := by
      intro c d l
      induction l generalizing c d with
      | nil => intro m h; simp [h]
      | cons s r ihr =>
        intro m h
        cases m with
        | zero => cases s <;> exact h.1
        | succ m' =>
          cases s with
          | short => exact ⟨h.1, ihr (c + 1) d m' h.2⟩
          | long => exact ⟨h.1, ihr c (d + 1) m' h.2⟩
    exact hgen 0 0 Q m hav
  have hdom_k := boundaryWalk_dominates T k (Q.take k) hQ_take_len hk (hav_take k hk)
  rcases hWk : walkState n (Q.take k) with ⟨cK, dK, eK⟩
  rw [hWk] at hdom_k
  rcases hdom_k with ⟨hc_le, he_le, hsum_k⟩
  have hPsum := boundaryWalk_sum T k
  dsimp only at hc_le he_le hsum_k ⊢
  by_cases hceq : (boundaryWalk T k).1 = cK
  · exact ⟨hceq.symm, by omega, he_le⟩
  · exfalso
    apply hnot_mark
    set cP := (boundaryWalk T k).1
    set dP := (boundaryWalk T k).2.1
    have hcP_le : cP ≤ n := by omega
    have hnever : ∀ m ≤ n,
        let (cM, dM, _) := walkState n (Q.take m)
        cM ≤ cP → dM < dP := by
      intro m hm
      rcases hWm : walkState n (Q.take m) with ⟨cM, dM, eM⟩
      dsimp only
      intro hcM
      rcases lt_or_ge m k with hmk | hkm
      · have hd_le_dk := walkState_take_mono_d n Q hmk.le
        rw [hWm, hWk] at hd_le_dk
        dsimp only at hd_le_dk
        omega
      · have hc_ge := walkState_take_mono_c n Q hkm
        rw [hWm, hWk] at hc_ge
        dsimp only at hc_ge
        omega
    have hlift : ∀ (m : ℕ), m ≤ n →
        let (cM, dM, _) := walkState n (Q.take m)
        PathAvoids T cM dM (Q.drop m) →
        PathAvoids (T.mark ⟨cP, Nat.lt_succ_of_le hcP_le⟩ dP) cM dM (Q.drop m) := by
      intro m hm
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hm
      induction r generalizing m with
      | zero =>
        have hmn : m = n := by omega
        rw [hmn]
        have hdrop : Q.drop n = [] := List.drop_eq_nil_of_le (by omega)
        rw [hdrop]
        dsimp only
        intro ⟨hcM, hdM⟩
        refine ⟨hcM, ?_⟩
        dsimp only [GridTableau.mark]
        split_ifs with hle
        · exact lt_min hdM (hnever n le_rfl hle)
        · exact hdM
      | succ r' ihr =>
        have hmlt : m < Q.length := by omega
        have hdrop : Q.drop m = Q[m] :: Q.drop (m + 1) := List.drop_eq_getElem_cons hmlt
        have htake_succ : Q.take (m + 1) = Q.take m ++ [Q[m]] :=
          List.take_succ_eq_append_getElem hmlt
        have hstep_ws :
            match Q[m] with
            | .short =>
                (walkState n (Q.take (m + 1))).1 = (walkState n (Q.take m)).1 + 1 ∧
                (walkState n (Q.take (m + 1))).2.1 = (walkState n (Q.take m)).2.1
            | .long =>
                (walkState n (Q.take (m + 1))).1 = (walkState n (Q.take m)).1 ∧
                (walkState n (Q.take (m + 1))).2.1 = (walkState n (Q.take m)).2.1 + 1 := by
          unfold walkState
          rw [htake_succ, walkStateFrom_append]
          cases Q[m] <;> simp [walkStateFrom]
        rw [hdrop]
        dsimp only
        have hrec := ihr (m + 1) (by omega) (by omega)
        dsimp only at hrec
        cases hqm : Q[m] with
        | short =>
          rw [hqm] at hstep_ws
          intro ⟨⟨hcM, hdM⟩, htail⟩
          refine ⟨⟨hcM, ?_⟩, ?_⟩
          · dsimp only [GridTableau.mark]
            split_ifs with hle
            · exact lt_min hdM (hnever m hm hle)
            · exact hdM
          · rw [← hstep_ws.1, ← hstep_ws.2]
            exact hrec (by rw [hstep_ws.1, hstep_ws.2]; exact htail)
        | long =>
          rw [hqm] at hstep_ws
          intro ⟨⟨hcM, hdM⟩, htail⟩
          refine ⟨⟨hcM, ?_⟩, ?_⟩
          · dsimp only [GridTableau.mark]
            split_ifs with hle
            · exact lt_min hdM (hnever m hm hle)
            · exact hdM
          · rw [← hstep_ws.1, ← hstep_ws.2]
            exact hrec (by rw [hstep_ws.1, hstep_ws.2]; exact htail)
    have h0 := hlift 0 (Nat.zero_le n)
    simpa [walkState, walkStateFrom] using h0 hav

private theorem pathMinStopRatioFrom_le_prefix (p x : ℝ) (n : ℕ) (k : ℕ)
    (Q : List JobType) (hk : k ≤ Q.length) :
    let (cK, dK, eK) := walkState n (Q.take k)
    pathMinStopRatioFrom p x n 0 0 0 Q ≤ stopRatio p x n cK dK eK := by
  suffices h : ∀ (c d : ℕ) (e : ℝ) (l : List JobType) (k : ℕ), k ≤ l.length →
      let (cK, dK, eK) := walkStateFrom n c d e (l.take k)
      pathMinStopRatioFrom p x n c d e l ≤ stopRatio p x n cK dK eK from
    h 0 0 0 Q k hk
  intro c d e l
  induction l generalizing c d e with
  | nil =>
    intro k hk
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0; simp [walkStateFrom]
  | cons s rest ih =>
    intro k hk
    cases k with
    | zero =>
      cases s <;> simp [walkStateFrom]
    | succ k' =>
      cases s with
      | short =>
        rw [pathMinStopRatioFrom_cons_short]
        exact le_trans (min_le_right _ _)
          (ih (c + 1) d (e + ((n - c : ℕ) : ℝ)) k' (by simp at hk; omega))
      | long =>
        rw [pathMinStopRatioFrom_cons_long]
        exact le_trans (min_le_right _ _)
          (ih c (d + 1) (e + ((n - c : ℕ) : ℝ)) k' (by simp at hk; omega))

private theorem pathMinStopRatioFrom_pos {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x)
    {n : ℕ} (hn : 0 < n) (l : List JobType) :
    ∀ (c d : ℕ) (e : ℝ), 0 ≤ e → 0 < pathMinStopRatioFrom p x n c d e l := by
  induction l with
  | nil =>
    intro c d e he
    rw [pathMinStopRatioFrom_nil]
    exact stopRatio_pos hp hx hn c d he
  | cons s rest ih =>
    intro c d e he
    have he' : 0 ≤ e + ((n - c : ℕ) : ℝ) := by
      have : (0 : ℝ) ≤ ((n - c : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    cases s with
    | short =>
      rw [pathMinStopRatioFrom_cons_short]
      exact lt_min (stopRatio_pos hp hx hn c d he) (ih (c + 1) d _ he')
    | long =>
      rw [pathMinStopRatioFrom_cons_long]
      exact lt_min (stopRatio_pos hp hx hn c d he) (ih c (d + 1) _ he')

private theorem GridTableau.isSound_mark_boundary {p x RStar : ℝ} (hp : 0 < p) (hx : 0 ≤ x)
    {n : ℕ} (hn : 0 < n) (T : GridTableau n) (hsound : T.IsSound p x RStar)
    (k : ℕ) (hk : k ≤ n)
    (hstop : stopRatio p x n (boundaryWalk T k).1 (boundaryWalk T k).2.1
      (boundaryWalk T k).2.2 ≤ RStar) :
    (T.mark ⟨(boundaryWalk T k).1,
      Nat.lt_succ_of_le (by have := boundaryWalk_sum T k; omega)⟩
      (boundaryWalk T k).2.1).IsSound p x RStar := by
  intro Q hnot
  by_cases hav : PathAvoids T 0 0 ((List.finRange n).map Q)
  · have hvis :=
      boundaryWalk_forces_visit T k hk ((List.finRange n).map Q) (by simp) hav hnot
    rcases hvis with ⟨hc, hd, he⟩
    have hpref := pathMinStopRatioFrom_le_prefix p x n k ((List.finRange n).map Q) (by simp [hk])
    rw [pathMinStopRatio_eq]
    refine le_trans hpref ?_
    rw [hc, hd]
    exact le_trans (stopRatio_mono_e hp hx hn _ _ he) hstop
  · exact hsound Q hav

private theorem traceBoundaryAuxM_spec {p x RStar : ℝ} (hp : 0 < p) (hx : 0 < x)
    {n : ℕ} (hn : 0 < n) (T : GridTableau n)
    (rem : ℕ) : ∀ (k : ℕ) (minR : ℝ) (cMin dMin : ℕ) (kMin : ℕ),
    k + rem = n → kMin ≤ k →
    cMin = (boundaryWalk T kMin).1 → dMin = (boundaryWalk T kMin).2.1 →
    minR = stopRatio p x n cMin dMin (boundaryWalk T kMin).2.2 →
    minR ≤ stopRatio p x n (boundaryWalk T k).1 (boundaryWalk T k).2.1 (boundaryWalk T k).2.2 →
    RStar < minR →
    match (traceBoundaryAuxM p x RStar T rem
        (boundaryWalk T k).1 (boundaryWalk T k).2.1 (boundaryWalk T k).2.2 minR cMin dMin).ret with
    | Sum.inr (cf, df) =>
        ∃ kf ≤ n, cf = (boundaryWalk T kf).1 ∧ df = (boundaryWalk T kf).2.1 ∧
          stopRatio p x n cf df (boundaryWalk T kf).2.2 ≤ RStar
    | Sum.inl (steps, mR, cm, dm) =>
        steps.length = rem ∧
        (∃ km ≤ n, cm = (boundaryWalk T km).1 ∧ dm = (boundaryWalk T km).2.1 ∧
          mR = stopRatio p x n cm dm (boundaryWalk T km).2.2) ∧
        RStar < mR ∧
        mR ≤ min minR (pathMinStopRatioFrom p x n
          (boundaryWalk T k).1 (boundaryWalk T k).2.1 (boundaryWalk T k).2.2 steps) := by
  induction rem with
  | zero =>
    intro k minR cMin dMin kMin hk hkm hcm hdm hmR hle hgt
    simp only [traceBoundaryAuxM, TimeM.ret_pure, pathMinStopRatioFrom_nil, List.length_nil]
    exact ⟨trivial, ⟨kMin, by omega, hcm, hdm, hmR⟩, hgt, le_min le_rfl hle⟩
  | succ rem' ih =>
    intro k minR cMin dMin kMin hk hkm hcm hdm hmR hle hgt
    set c := (boundaryWalk T k).1
    set d := (boundaryWalk T k).2.1
    set e := (boundaryWalk T k).2.2
    have hsum_k : c + d = k := boundaryWalk_sum T k
    have hc : c ≤ n := by omega
    by_cases hright : d + 1 < T.bound ⟨c, Nat.lt_succ_of_le hc⟩
    · have hbw1 : boundaryWalk T (k + 1) = (c, d + 1, e + ((n - c : ℕ) : ℝ)) := by
        change (if hc' : c ≤ n then
          if d + 1 < T.bound ⟨c, Nat.lt_succ_of_le hc'⟩ then (c, d + 1, e + ((n - c : ℕ) : ℝ))
          else (c + 1, d, e + ((n - c : ℕ) : ℝ))
          else (c + 1, d, e + ((n - c : ℕ) : ℝ))) = _
        simp only [hc, hright, ↓reduceDIte, ↓reduceIte]
      have hcd1 : c + (d + 1) ≤ n := by omega
      have hsr := (lem_stopRatio_constTime hp hx hn hcd1 (e + ((n - c : ℕ) : ℝ))).1
      set r' := stopRatio p x n c (d + 1) (e + ((n - c : ℕ) : ℝ))
      have hunf : (traceBoundaryAuxM p x RStar T (rem' + 1) c d e minR cMin dMin).ret =
          if r' ≤ RStar then Sum.inr (c, d + 1)
          else
            let (minR', cMin', dMin') := if r' < minR then (r', c, d + 1) else (minR, cMin, dMin)
            match (traceBoundaryAuxM p x RStar T rem' c (d + 1) (e + ((n - c : ℕ) : ℝ))
                minR' cMin' dMin').ret with
            | Sum.inl (rest, mR, cm, dm) => Sum.inl (.long :: rest, mR, cm, dm)
            | Sum.inr failCell => Sum.inr failCell := by
        simp only [traceBoundaryAuxM, hc, hright, ↓reduceDIte, decide_true, ↓reduceIte,
          TimeM.ret_bind, hsr]
        by_cases hr1 : r' ≤ RStar
        · simp only [hr1, ↓reduceIte, TimeM.ret_pure]
        · simp only [hr1, ↓reduceIte, TimeM.ret_bind]
          by_cases hlt1 : r' < minR
          · simp only [hlt1, ↓reduceIte]
            cases (traceBoundaryAuxM p x RStar T rem' c (d + 1) (e + ((n - c : ℕ) : ℝ))
              r' c (d + 1)).ret <;> simp only [TimeM.ret_pure]
          · simp only [hlt1, ↓reduceIte]
            cases (traceBoundaryAuxM p x RStar T rem' c (d + 1) (e + ((n - c : ℕ) : ℝ))
              minR cMin dMin).ret <;> simp only [TimeM.ret_pure]
      rw [hunf]
      by_cases hrle : r' ≤ RStar
      · simp only [hrle, ↓reduceIte]
        exact ⟨k + 1, by omega, by rw [hbw1], by rw [hbw1], by rw [hbw1]; exact hrle⟩
      · simp only [hrle, ↓reduceIte]
        have hrgt : RStar < r' := lt_of_not_ge hrle
        by_cases hlt : r' < minR
        · simp only [hlt, ↓reduceIte]
          have hrec := ih (k + 1) r' c (d + 1) (k + 1) (by omega) le_rfl
            (by rw [hbw1]) (by rw [hbw1]) (by rw [hbw1]) (by rw [hbw1]) hrgt
          rw [hbw1] at hrec
          cases hval : (traceBoundaryAuxM p x RStar T rem' c (d + 1) (e + ((n - c : ℕ) : ℝ))
              r' c (d + 1)).ret with
          | inr failCell =>
            rw [hval] at hrec; exact hrec
          | inl tup =>
            rcases tup with ⟨rest, mR, cm, dm⟩
            rw [hval] at hrec
            rcases hrec with ⟨hlen, hkm', hmgt, hmle⟩
            refine ⟨by simp [hlen], hkm', hmgt, ?_⟩
            rw [pathMinStopRatioFrom_cons_long]
            have hm_r' : mR ≤ r' := le_trans hmle (min_le_left _ _)
            have hm_rest : mR ≤ pathMinStopRatioFrom p x n c (d + 1) (e + ((n - c : ℕ) : ℝ)) rest :=
              le_trans hmle (min_le_right _ _)
            have hm_min' : mR ≤ minR := le_trans hm_r' hlt.le
            exact le_min hm_min' (le_min (le_trans hm_min' hle) hm_rest)
        · simp only [hlt, ↓reduceIte]
          have hrec := ih (k + 1) minR cMin dMin kMin (by omega) (by omega)
            hcm hdm hmR (by rw [hbw1]; exact le_of_not_gt hlt) hgt
          rw [hbw1] at hrec
          cases hval : (traceBoundaryAuxM p x RStar T rem' c (d + 1) (e + ((n - c : ℕ) : ℝ))
              minR cMin dMin).ret with
          | inr failCell =>
            rw [hval] at hrec; exact hrec
          | inl tup =>
            rcases tup with ⟨rest, mR, cm, dm⟩
            rw [hval] at hrec
            rcases hrec with ⟨hlen, hkm', hmgt, hmle⟩
            refine ⟨by simp [hlen], hkm', hmgt, ?_⟩
            rw [pathMinStopRatioFrom_cons_long]
            have hm_min : mR ≤ minR := le_trans hmle (min_le_left _ _)
            have hm_rest : mR ≤ pathMinStopRatioFrom p x n c (d + 1) (e + ((n - c : ℕ) : ℝ)) rest :=
              le_trans hmle (min_le_right _ _)
            exact le_min hm_min (le_min (le_trans hm_min hle) hm_rest)
    · have hbw1 : boundaryWalk T (k + 1) = (c + 1, d, e + ((n - c : ℕ) : ℝ)) := by
        change (if hc' : c ≤ n then
          if d + 1 < T.bound ⟨c, Nat.lt_succ_of_le hc'⟩ then (c, d + 1, e + ((n - c : ℕ) : ℝ))
          else (c + 1, d, e + ((n - c : ℕ) : ℝ))
          else (c + 1, d, e + ((n - c : ℕ) : ℝ))) = _
        simp only [hc, hright, ↓reduceDIte, ↓reduceIte]
      have hcd1 : (c + 1) + d ≤ n := by omega
      have hsr := (lem_stopRatio_constTime hp hx hn hcd1 (e + ((n - c : ℕ) : ℝ))).1
      set r' := stopRatio p x n (c + 1) d (e + ((n - c : ℕ) : ℝ))
      have hunf : (traceBoundaryAuxM p x RStar T (rem' + 1) c d e minR cMin dMin).ret =
          if r' ≤ RStar then Sum.inr (c + 1, d)
          else
            let (minR', cMin', dMin') := if r' < minR then (r', c + 1, d) else (minR, cMin, dMin)
            match (traceBoundaryAuxM p x RStar T rem' (c + 1) d (e + ((n - c : ℕ) : ℝ))
                minR' cMin' dMin').ret with
            | Sum.inl (rest, mR, cm, dm) => Sum.inl (.short :: rest, mR, cm, dm)
            | Sum.inr failCell => Sum.inr failCell := by
        simp only [traceBoundaryAuxM, hc, hright, ↓reduceDIte, decide_false, ↓reduceIte,
          Bool.false_eq_true, TimeM.ret_bind, hsr]
        by_cases hr1 : r' ≤ RStar
        · simp only [hr1, ↓reduceIte, TimeM.ret_pure]
        · simp only [hr1, ↓reduceIte, TimeM.ret_bind]
          by_cases hlt1 : r' < minR
          · simp only [hlt1, ↓reduceIte]
            cases (traceBoundaryAuxM p x RStar T rem' (c + 1) d (e + ((n - c : ℕ) : ℝ))
              r' (c + 1) d).ret <;> simp only [TimeM.ret_pure]
          · simp only [hlt1, ↓reduceIte]
            cases (traceBoundaryAuxM p x RStar T rem' (c + 1) d (e + ((n - c : ℕ) : ℝ))
              minR cMin dMin).ret <;> simp only [TimeM.ret_pure]
      rw [hunf]
      by_cases hrle : r' ≤ RStar
      · simp only [hrle, ↓reduceIte]
        exact ⟨k + 1, by omega, by rw [hbw1], by rw [hbw1], by rw [hbw1]; exact hrle⟩
      · simp only [hrle, ↓reduceIte]
        have hrgt : RStar < r' := lt_of_not_ge hrle
        by_cases hlt : r' < minR
        · simp only [hlt, ↓reduceIte]
          have hrec := ih (k + 1) r' (c + 1) d (k + 1) (by omega) le_rfl
            (by rw [hbw1]) (by rw [hbw1]) (by rw [hbw1]) (by rw [hbw1]) hrgt
          rw [hbw1] at hrec
          cases hval : (traceBoundaryAuxM p x RStar T rem' (c + 1) d (e + ((n - c : ℕ) : ℝ))
              r' (c + 1) d).ret with
          | inr failCell =>
            rw [hval] at hrec; exact hrec
          | inl tup =>
            rcases tup with ⟨rest, mR, cm, dm⟩
            rw [hval] at hrec
            rcases hrec with ⟨hlen, hkm', hmgt, hmle⟩
            refine ⟨by simp [hlen], hkm', hmgt, ?_⟩
            rw [pathMinStopRatioFrom_cons_short]
            have hm_r' : mR ≤ r' := le_trans hmle (min_le_left _ _)
            have hm_rest : mR ≤ pathMinStopRatioFrom p x n (c + 1) d (e + ((n - c : ℕ) : ℝ)) rest :=
              le_trans hmle (min_le_right _ _)
            have hm_min' : mR ≤ minR := le_trans hm_r' hlt.le
            exact le_min hm_min' (le_min (le_trans hm_min' hle) hm_rest)
        · simp only [hlt, ↓reduceIte]
          have hrec := ih (k + 1) minR cMin dMin kMin (by omega) (by omega)
            hcm hdm hmR (by rw [hbw1]; exact le_of_not_gt hlt) hgt
          rw [hbw1] at hrec
          cases hval : (traceBoundaryAuxM p x RStar T rem' (c + 1) d (e + ((n - c : ℕ) : ℝ))
              minR cMin dMin).ret with
          | inr failCell =>
            rw [hval] at hrec; exact hrec
          | inl tup =>
            rcases tup with ⟨rest, mR, cm, dm⟩
            rw [hval] at hrec
            rcases hrec with ⟨hlen, hkm', hmgt, hmle⟩
            refine ⟨by simp [hlen], hkm', hmgt, ?_⟩
            rw [pathMinStopRatioFrom_cons_short]
            have hm_min : mR ≤ minR := le_trans hmle (min_le_left _ _)
            have hm_rest : mR ≤ pathMinStopRatioFrom p x n (c + 1) d (e + ((n - c : ℕ) : ℝ)) rest :=
              le_trans hmle (min_le_right _ _)
            exact le_min hm_min (le_min (le_trans hm_min hle) hm_rest)

private theorem traceBoundaryM_spec {p x RStar : ℝ} (hp : 0 < p) (hx : 0 < x)
    {n : ℕ} (hn : 0 < n) (T : GridTableau n) :
    match (traceBoundaryM p x RStar T).ret with
    | Sum.inr (cf, df) =>
        ∃ kf ≤ n, cf = (boundaryWalk T kf).1 ∧ df = (boundaryWalk T kf).2.1 ∧
          stopRatio p x n cf df (boundaryWalk T kf).2.2 ≤ RStar
    | Sum.inl (steps, mR, cm, dm) =>
        steps.length = n ∧
        (∃ km ≤ n, cm = (boundaryWalk T km).1 ∧ dm = (boundaryWalk T km).2.1 ∧
          mR = stopRatio p x n cm dm (boundaryWalk T km).2.2) ∧
        RStar < mR ∧
        mR ≤ pathMinStopRatioFrom p x n 0 0 0 steps := by
  have hsr0 := (lem_stopRatio_constTime hp hx hn (c := 0) (d := 0) (by omega) 0).1
  unfold traceBoundaryM
  simp only [TimeM.ret_bind, hsr0]
  by_cases hr0 : stopRatio p x n 0 0 0 ≤ RStar
  · simp only [hr0, ↓reduceIte, TimeM.ret_pure]
    exact ⟨0, Nat.zero_le n, rfl, rfl, hr0⟩
  · simp only [hr0, ↓reduceIte]
    have hspec := traceBoundaryAuxM_spec hp hx hn T n 0 (stopRatio p x n 0 0 0) 0 0 0
      (Nat.zero_add n) le_rfl rfl rfl rfl le_rfl (lt_of_not_ge hr0)
    simp only [boundaryWalk] at hspec
    cases hval : (traceBoundaryAuxM p x RStar T n 0 0 0 (stopRatio p x n 0 0 0) 0 0).ret with
    | inr failCell =>
      rw [hval] at hspec; exact hspec
    | inl tup =>
      rcases tup with ⟨steps, mR, cm, dm⟩
      rw [hval] at hspec
      rcases hspec with ⟨hlen, hkm, hmgt, hmle⟩
      exact ⟨hlen, hkm, hmgt, le_trans hmle (min_le_right _ _)⟩

private theorem optimalAdaptiveLoopM_spec {p x : ℝ} (hp : 0 < p) (hx : 0 < x)
    {n : ℕ} (hn : 0 < n) (fuel : ℕ) :
    ∀ (T : GridTableau n) (RStar : ℝ) (bestP : Fin n → JobType),
    T.unmarkedCount ≤ fuel →
    T.IsSound p x RStar →
    RStar ≤ pathMinStopRatio p x bestP →
    let res := (optimalAdaptiveLoopM p x fuel T RStar bestP).ret
    res.2 = pathMinStopRatio p x res.1 ∧
    ∀ Q : Fin n → JobType, pathMinStopRatio p x Q ≤ res.2 := by
  induction fuel with
  | zero =>
    intro T RStar bestP hfuel hsound hbest
    simp only [optimalAdaptiveLoopM, TimeM.ret_pure]
    have h0 : T.bound ⟨0, Nat.succ_pos n⟩ = 0 :=
      T.bound_zero_eq_zero_of_unmarkedCount_eq_zero (Nat.le_zero.mp hfuel)
    have hall : ∀ Q : Fin n → JobType, pathMinStopRatio p x Q ≤ RStar :=
      fun Q => hsound Q (not_pathAvoids_of_bound_zero T h0 _)
    exact ⟨le_antisymm hbest (hall bestP), hall⟩
  | succ fuel' ih =>
    intro T RStar bestP hfuel hsound hbest
    unfold optimalAdaptiveLoopM
    simp only [TimeM.ret_bind]
    by_cases h0 : T.bound ⟨0, Nat.succ_pos n⟩ = 0
    · simp only [h0, ↓reduceIte, TimeM.ret_pure]
      have hall : ∀ Q : Fin n → JobType, pathMinStopRatio p x Q ≤ RStar :=
        fun Q => hsound Q (not_pathAvoids_of_bound_zero T h0 _)
      exact ⟨le_antisymm hbest (hall bestP), hall⟩
    · simp only [h0, ↓reduceIte, TimeM.ret_bind]
      have hroot : 0 < T.bound ⟨0, Nat.succ_pos n⟩ := Nat.pos_of_ne_zero h0
      have hspec := traceBoundaryM_spec (RStar := RStar) hp hx hn T
      cases htb : (traceBoundaryM p x RStar T).ret with
      | inr failCell =>
        rcases failCell with ⟨cf, df⟩
        rw [htb] at hspec
        rcases hspec with ⟨kf, hkf, rfl, rfl, hstop⟩
        have hcf_le : (boundaryWalk T kf).1 ≤ n := by
          have := boundaryWalk_sum T kf; omega
        have hmin_eq : min (boundaryWalk T kf).1 n = (boundaryWalk T kf).1 := min_eq_left hcf_le
        have hcd_le : (boundaryWalk T kf).1 + (boundaryWalk T kf).2.1 ≤ n := by
          have := boundaryWalk_sum T kf; omega
        obtain ⟨hc_u, hd_u⟩ := boundaryWalk_unmarked T hroot kf hkf
        have hlt_cnt :
            (T.mark ⟨min (boundaryWalk T kf).1 n, Nat.lt_succ_of_le (min_le_right _ _)⟩
              (boundaryWalk T kf).2.1).unmarkedCount < T.unmarkedCount := by
          apply GridTableau.unmarkedCount_mark_lt
          · simp only [hmin_eq]; exact hcd_le
          · convert hd_u using 2
            ext; exact hmin_eq
        have hsound' :
            (T.mark ⟨min (boundaryWalk T kf).1 n, Nat.lt_succ_of_le (min_le_right _ _)⟩
              (boundaryWalk T kf).2.1).IsSound p x RStar := by
          have hs := GridTableau.isSound_mark_boundary hp hx.le hn T hsound kf hkf hstop
          convert hs using 2
          ext; exact hmin_eq
        dsimp only
        simp only [markTableauM, TimeM.ret_bind, TimeM.ret_pure]
        exact ih _ RStar bestP (by omega) hsound' hbest
      | inl tup =>
        rcases tup with ⟨steps, mR, cm, dm⟩
        rw [htb] at hspec
        rcases hspec with ⟨hlen, ⟨km, hkm, rfl, rfl, hmR_eq⟩, hmgt, hmle⟩
        have hcm_le : (boundaryWalk T km).1 ≤ n := by
          have := boundaryWalk_sum T km; omega
        have hmin_eq : min (boundaryWalk T km).1 n = (boundaryWalk T km).1 := min_eq_left hcm_le
        have hcd_le : (boundaryWalk T km).1 + (boundaryWalk T km).2.1 ≤ n := by
          have := boundaryWalk_sum T km; omega
        obtain ⟨hc_u, hd_u⟩ := boundaryWalk_unmarked T hroot km hkm
        have hlt_cnt :
            (T.mark ⟨min (boundaryWalk T km).1 n, Nat.lt_succ_of_le (min_le_right _ _)⟩
              (boundaryWalk T km).2.1).unmarkedCount < T.unmarkedCount := by
          apply GridTableau.unmarkedCount_mark_lt
          · simp only [hmin_eq]; exact hcd_le
          · convert hd_u using 2
            ext; exact hmin_eq
        have hsound_mR : T.IsSound p x mR := GridTableau.isSound_mono_R hsound hmgt.le
        have hsound' :
            (T.mark ⟨min (boundaryWalk T km).1 n, Nat.lt_succ_of_le (min_le_right _ _)⟩
              (boundaryWalk T km).2.1).IsSound p x mR := by
          have hs := GridTableau.isSound_mark_boundary hp hx.le hn T hsound_mR km hkm
            hmR_eq.symm.le
          convert hs using 2
          ext; exact hmin_eq
        let newP : Fin n → JobType := fun i => steps.getD i.val .short
        have hmap_newP : (List.finRange n).map newP = steps := by
          apply List.ext_getElem
          · simp [hlen]
          · intro i h1 h2
            simp [newP, List.getD_eq_getElem?_getD, h2]
        have hbest' : mR ≤ pathMinStopRatio p x newP := by
          rw [pathMinStopRatio_eq, hmap_newP]
          exact hmle
        dsimp only
        simp only [markTableauM, TimeM.ret_bind, TimeM.ret_pure]
        exact ih _ mR newP (by omega) hsound' hbest'

/-- Theorem 3 (`main.tex:1224-1226`): in the two-phase adaptive model, `optimalAdaptiveAlg`
computes the optimal adversarial path `P*` and optimal competitive ratio
`R* = ratioTwoPhase' p x n 0 0 0 n` in time `≤ 23 * (n + 1)³` (`O(n³)`). -/
theorem thm_adaptive_twoPhase_polytime {n : ℕ} {p x : ℝ} (hp : 0 < p) (hx : 0 < x) (hn : 0 < n) :
    let res := (optimalAdaptiveAlg p x n).ret
    res.2 = ratioTwoPhase' p x n 0 0 0 n ∧
    res.2 = pathMinStopRatio p x res.1 ∧
    (∀ Q : Fin n → JobType, pathMinStopRatio p x Q ≤ res.2) ∧
    (optimalAdaptiveAlg p x n).time ≤ 23 * (n + 1) ^ 3 := by
  dsimp only
  have htime := optimalAdaptiveAlg_time_le p x n
  unfold optimalAdaptiveAlg at htime ⊢
  have hbest0 : (0 : ℝ) ≤ pathMinStopRatio p x (fun _ : Fin n => JobType.short) := by
    rw [pathMinStopRatio_eq]
    exact (pathMinStopRatioFrom_pos hp hx.le hn _ 0 0 0 le_rfl).le
  obtain ⟨heqP, hall⟩ := optimalAdaptiveLoopM_spec hp hx hn (GridTableau.empty n).unmarkedCount
    (GridTableau.empty n) 0 (fun _ => .short) le_rfl (GridTableau.isSound_empty p x 0 n) hbest0
  have hsup : (optimalAdaptiveLoopM p x (GridTableau.empty n).unmarkedCount (GridTableau.empty n) 0
      (fun _ => .short)).ret.2 = ratioTwoPhase' p x n 0 0 0 n := by
    rw [ratioTwoPhase'_eq_sup_pathMinStopRatio hp hx.le hn]
    apply le_antisymm
    · rw [heqP]
      exact Finset.le_sup' (fun Q : Fin n → JobType => pathMinStopRatio p x Q)
        (Finset.mem_univ _)
    · exact Finset.sup'_le _ _ (fun Q _ => hall Q)
  exact ⟨hsup, heqP, hall, htime⟩

/-- Corollary of Theorem 3 under Conjecture 1 (`TwoPhaseConjectureAdaptive`): `optimalAdaptiveAlg`
computes the exact optimal competitive ratio `ratio p x n 0 0 0 n` of the full adaptive model
in `O(n³)` time. -/
theorem thm_adaptive_polytime_of_conjecture {n : ℕ} {p x : ℝ}
    (hp : 0 < p) (hx : 0 < x) (hn : 0 < n) (hconj : TwoPhaseConjectureAdaptive) :
    (optimalAdaptiveAlg p x n).ret.2 = ratio p x n 0 0 0 n ∧
    (optimalAdaptiveAlg p x n).time ≤ 23 * (n + 1) ^ 3 := by
  obtain ⟨h2p, _, _, htime⟩ := thm_adaptive_twoPhase_polytime hp hx hn
  have hpost := lem_postponing_adaptive_root hp hx hn
  rw [twoPhaseConjectureAdaptive_iff] at hconj
  have hc := hconj p x n hp hx hn
  exact ⟨by linarith, htime⟩

/-! ### Formalization-Note Witness for Literal Algorithm 3 Orientation (`main.tex:1295-1305`) -/

/-- Formalization-note witness (`main.tex:1257-1262`, `main.tex:1295-1305`):
for `n = 3`, `p = 5`, `x = 47 / 10`, EVERY path starting with a down (short) step has minimum
stop ratio at most `7 / 6`, whereas `(7 / 6 : ℝ) < 407 / 347` and the right-first path
`![.long, .short, .short]` achieves `≥ 407 / 347` (so `ratioTwoPhase' ≥ 407 / 347`). -/
theorem paper_algo3_orientation_counterexample :
    let p : ℝ := 5
    let x : ℝ := 47 / 10
    (∀ P : Fin 3 → JobType, P 0 = .short → pathMinStopRatio p x P ≤ 7 / 6) ∧
    (7 / 6 : ℝ) < 407 / 347 ∧
    407 / 347 ≤ pathMinStopRatio p x ![.long, .short, .short] ∧
    407 / 347 ≤ ratioTwoPhase' p x 3 0 0 0 3 := by
  dsimp only
  have hfr3 : List.finRange 3 = [0, 1, 2] := by decide
  have hdown : ∀ P : Fin 3 → JobType, P 0 = .short →
      pathMinStopRatio (5 : ℝ) (47 / 10) P ≤ 7 / 6 := by
    intro P hP0
    rw [pathMinStopRatio_eq, hfr3, List.map_cons, List.map_cons, List.map_cons, List.map_nil, hP0]
    cases hP1 : P 1 with
    | short =>
      simp only [pathMinStopRatioFrom_cons_short]
      refine le_trans (min_le_right _ _) (le_trans (min_le_right _ _) ?_)
      have hcell : pathMinStopRatioFrom (5 : ℝ) (47 / 10) 3 2 0
          ((0 : ℝ) + ((3 - 0 : ℕ) : ℝ) + ((3 - 1 : ℕ) : ℝ)) [P 2] ≤
          stopRatio (5 : ℝ) (47 / 10) 3 2 0 5 := by
        have he5 : (0 : ℝ) + ((3 - 0 : ℕ) : ℝ) + ((3 - 1 : ℕ) : ℝ) = 5 := by norm_num
        rw [he5]
        cases P 2 <;> simp
      refine le_trans hcell ?_
      rw [stopRatio_eq]
      apply Finset.sup'_le
      intro b _
      fin_cases b <;>
        simp only [stopRatioAt_eq, stopAlg_eq, stopOpt_eq, optCostOfLong_eq, baseCost_eq] <;>
        norm_num
    | long =>
      simp only [pathMinStopRatioFrom_cons_short, pathMinStopRatioFrom_cons_long]
      refine le_trans (min_le_right _ _) (le_trans (min_le_right _ _) ?_)
      have hcell : pathMinStopRatioFrom (5 : ℝ) (47 / 10) 3 1 1
          ((0 : ℝ) + ((3 - 0 : ℕ) : ℝ) + ((3 - 1 : ℕ) : ℝ)) [P 2] ≤
          stopRatio (5 : ℝ) (47 / 10) 3 1 1 5 := by
        have he5 : (0 : ℝ) + ((3 - 0 : ℕ) : ℝ) + ((3 - 1 : ℕ) : ℝ) = 5 := by norm_num
        rw [he5]
        cases P 2 <;> simp
      refine le_trans hcell ?_
      rw [stopRatio_eq]
      apply Finset.sup'_le
      intro b _
      fin_cases b <;>
        simp only [stopRatioAt_eq, stopAlg_eq, stopOpt_eq, optCostOfLong_eq, baseCost_eq] <;>
        norm_num
  have hright : (407 / 347 : ℝ) ≤ pathMinStopRatio (5 : ℝ) (47 / 10) ![.long, .short, .short] := by
    rw [pathMinStopRatio_eq, hfr3]
    have hmap : [0, 1, 2].map (![JobType.long, .short, .short] : Fin 3 → JobType) =
        [.long, .short, .short] := by decide
    rw [hmap, pathMinStopRatioFrom_cons_long, pathMinStopRatioFrom_cons_short,
      pathMinStopRatioFrom_cons_short, pathMinStopRatioFrom_nil]
    have h0 : (407 / 347 : ℝ) ≤ stopRatio (5 : ℝ) (47 / 10) 3 0 0 0 := by
      rw [stopRatio_eq]
      refine le_trans ?_ (Finset.le_sup'
        (fun b : Fin 4 => stopRatioAt (5 : ℝ) (47 / 10) 3 b.val 0 0 0)
        (Finset.mem_univ (2 : Fin 4)))
      simp only [stopRatioAt_eq, stopAlg_eq, stopOpt_eq, optCostOfLong_eq, baseCost_eq]
      norm_num
    have h1 : (407 / 347 : ℝ) ≤
        stopRatio (5 : ℝ) (47 / 10) 3 0 1 ((0 : ℝ) + ((3 - 0 : ℕ) : ℝ)) := by
      rw [stopRatio_eq]
      refine le_trans ?_ (Finset.le_sup'
        (fun b : Fin 3 => stopRatioAt (5 : ℝ) (47 / 10) 3 b.val 0 1 ((0 : ℝ) + ((3 - 0 : ℕ) : ℝ)))
        (Finset.mem_univ (1 : Fin 3)))
      simp only [stopRatioAt_eq, stopAlg_eq, stopOpt_eq, optCostOfLong_eq, baseCost_eq]
      norm_num
    have h2 : (407 / 347 : ℝ) ≤ stopRatio (5 : ℝ) (47 / 10) 3 1 1
        ((0 : ℝ) + ((3 - 0 : ℕ) : ℝ) + ((3 - 0 : ℕ) : ℝ)) := by
      rw [stopRatio_eq]
      refine le_trans ?_ (Finset.le_sup'
        (fun b : Fin 2 => stopRatioAt (5 : ℝ) (47 / 10) 3 b.val 1 1
          ((0 : ℝ) + ((3 - 0 : ℕ) : ℝ) + ((3 - 0 : ℕ) : ℝ)))
        (Finset.mem_univ (0 : Fin 2)))
      simp only [stopRatioAt_eq, stopAlg_eq, stopOpt_eq, optCostOfLong_eq, baseCost_eq]
      norm_num
    have h3 : (407 / 347 : ℝ) ≤ stopRatio (5 : ℝ) (47 / 10) 3 2 1
        ((0 : ℝ) + ((3 - 0 : ℕ) : ℝ) + ((3 - 0 : ℕ) : ℝ) + ((3 - 1 : ℕ) : ℝ)) := by
      rw [stopRatio_eq]
      refine le_trans ?_ (Finset.le_sup'
        (fun b : Fin 1 => stopRatioAt (5 : ℝ) (47 / 10) 3 b.val 2 1
          ((0 : ℝ) + ((3 - 0 : ℕ) : ℝ) + ((3 - 0 : ℕ) : ℝ) + ((3 - 1 : ℕ) : ℝ)))
        (Finset.mem_univ (0 : Fin 1)))
      simp only [stopRatioAt_eq, stopAlg_eq, stopOpt_eq, optCostOfLong_eq, baseCost_eq]
      norm_num
    exact le_min h0 (le_min h1 (le_min h2 h3))
  have h2p : (407 / 347 : ℝ) ≤ ratioTwoPhase' (5 : ℝ) (47 / 10) 3 0 0 0 3 := by
    rw [ratioTwoPhase'_eq_sup_pathMinStopRatio (by norm_num) (by norm_num) (by omega)]
    exact le_trans hright (Finset.le_sup' (fun Q : Fin 3 → JobType =>
      pathMinStopRatio (5 : ℝ) (47 / 10) Q) (Finset.mem_univ ![.long, .short, .short]))
  exact ⟨hdown, by norm_num, hright, h2p⟩

end Papers.arxiv_2005_03394
