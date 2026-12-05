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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Pi

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Scheduling with a Processing Time Oracle: Core Definitions

This module formalizes the single-machine scheduling problem with a unit-time processing time
oracle from Fanny Dufossé, Christoph Dürr, Noël Nadal, Denis Trystram, and Óscar C. Vásquez,
*Scheduling with a processing time oracle* (`arXiv:2005.03394`).

## Main definitions

* `AlgAction`, `JobType`, `ScheduleAction`: binary testing/execution actions, short (`p`) vs. long
  (`p + x`) jobs, and explicit schedule action sequences.
* `totalCompletionTime`: sum of job completion times of a schedule, together with the rank-sum
  characterization `totalCompletionTime_eq_sum_rank` (Section 3, *Rank*).
* `algCost`, `optCost`, `competitiveRatio`: exact formalization of Algorithm 1 (`fig:CR`), proved
  equal to the postponing schedule's completion-time sum and the full-information minimum.
* `NonAdaptiveCmd`, `NonAdaptiveStrategy`, `nonAdaptiveWorstRatio`,
  `nonAdaptivePostponingOptRatio`, `nonAdaptiveTwoPhaseOptRatio`: non-adaptive models.
* `ratio`, `ratio'`, `ratio''`, `ratioPhase2`, `ratioTwoPhase'`, `ratioTwoPhase`:
  adaptive game-tree values (Section 4).
* `TwoPhaseConjectureAdaptive`, `TwoPhaseConjectureNonAdaptive`, `TwoPhaseConjecture`:
  formal statement of Conjecture 1.
-/

public section

namespace Papers.arxiv_2005_03394

/-- Action taken by a postponing algorithm on a job: either test it (`T`) or execute it
untested (`E`). -/
inductive AlgAction : Type
  | test : AlgAction
  | exec : AlgAction
  deriving DecidableEq, Repr, Inhabited

instance : Fintype AlgAction where
  elems := {.test, .exec}
  complete := by rintro (_ | _) <;> simp

/-- True duration category chosen by the adversary for a job: either short (`p`) or long
(`p + x`). -/
inductive JobType : Type
  | short : JobType
  | long : JobType
  deriving DecidableEq, Repr, Inhabited

instance : Fintype JobType where
  elems := {.short, .long}
  complete := by rintro (_ | _) <;> simp

/-- Elementary action on the single machine: a unit-time oracle test, executing a short job of
length `p`, or executing a long job of length `p + x`. -/
inductive ScheduleAction : Type
  | test : ScheduleAction
  | execShort : ScheduleAction
  | execLong : ScheduleAction
  deriving DecidableEq, Repr, Inhabited

/-- Duration of a single schedule action given base processing time `p` and excess `x`. -/
@[expose] def ScheduleAction.duration (p x : ℝ) : ScheduleAction → ℝ
  | .test => 1
  | .execShort => p
  | .execLong => p + x

@[simp] theorem ScheduleAction.duration_test (p x : ℝ) :
    ScheduleAction.duration p x .test = 1 := rfl

@[simp] theorem ScheduleAction.duration_execShort (p x : ℝ) :
    ScheduleAction.duration p x .execShort = p := rfl

@[simp] theorem ScheduleAction.duration_execLong (p x : ℝ) :
    ScheduleAction.duration p x .execLong = p + x := rfl

/-- Whether a schedule action is a job execution (as opposed to an oracle test). -/
@[expose] def ScheduleAction.isExec : ScheduleAction → Bool
  | .test => false
  | .execShort => true
  | .execLong => true

/-- Number of job executions contained in a schedule action list. -/
def execCount (s : List ScheduleAction) : ℕ :=
  (s.filter ScheduleAction.isExec).length

@[simp] theorem execCount_nil : execCount [] = 0 := by
  simp [execCount]

@[simp] theorem execCount_cons_test (s : List ScheduleAction) :
    execCount (.test :: s) = execCount s := by
  simp [execCount, ScheduleAction.isExec]

@[simp] theorem execCount_cons_execShort (s : List ScheduleAction) :
    execCount (.execShort :: s) = execCount s + 1 := by
  unfold execCount
  rw [List.filter_cons_of_pos (by rfl)]
  simp

@[simp] theorem execCount_cons_execLong (s : List ScheduleAction) :
    execCount (.execLong :: s) = execCount s + 1 := by
  unfold execCount
  rw [List.filter_cons_of_pos (by rfl)]
  simp

@[simp] theorem execCount_append (s₁ s₂ : List ScheduleAction) :
    execCount (s₁ ++ s₂) = execCount s₁ + execCount s₂ := by
  simp [execCount, List.filter_append]

private theorem execCount_replicate_execShort (k : ℕ) :
    execCount (List.replicate k .execShort) = k := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, execCount_cons_execShort, ih]

private theorem execCount_replicate_execLong (l : ℕ) :
    execCount (List.replicate l .execLong) = l := by
  induction l with
  | zero => simp
  | succ l ih => rw [List.replicate_succ, execCount_cons_execLong, ih]

/-- Auxiliary total completion time starting from elapsed time `t`. -/
def totalCompletionTimeAux (p x : ℝ) : ℝ → List ScheduleAction → ℝ
  | _, [] => 0
  | t, a :: rest =>
      let t' := t + a.duration p x
      (if a.isExec then t' else 0) + totalCompletionTimeAux p x t' rest

/-- Total completion time (objective value / cost) of a schedule on a single machine: the sum of
completion times of all job executions in `s`. -/
def totalCompletionTime (p x : ℝ) (s : List ScheduleAction) : ℝ :=
  totalCompletionTimeAux p x 0 s

/-- Rank-weighted sum of action durations: each action's length is multiplied by its rank, defined
as the number of job executions occurring after it (including itself if it is a job execution). -/
def rankSum (p x : ℝ) : List ScheduleAction → ℝ
  | [] => 0
  | a :: rest =>
      a.duration p x * (execCount (a :: rest) : ℝ) + rankSum p x rest

private theorem totalCompletionTimeAux_shift (p x t : ℝ) (s : List ScheduleAction) :
    totalCompletionTimeAux p x t s = t * (execCount s : ℝ) + totalCompletionTimeAux p x 0 s := by
  induction s generalizing t with
  | nil => simp [totalCompletionTimeAux]
  | cons a rest ih =>
    cases a <;>
      simp only [totalCompletionTimeAux, ScheduleAction.isExec, ScheduleAction.duration,
        Bool.false_eq_true, ↓reduceIte, zero_add, execCount_cons_test, execCount_cons_execShort,
        execCount_cons_execLong, Nat.cast_add, Nat.cast_one]
    · rw [ih (t + 1), ih 1]; ring
    · rw [ih (t + p), ih p]; ring
    · rw [ih (t + (p + x)), ih (p + x)]; ring

/-- Section 3 (*Rank*, `main.tex:475-489`): the total job completion time equals the sum over all
schedule actions of each action's duration multiplied by its rank. -/
theorem totalCompletionTime_eq_sum_rank (p x : ℝ) (s : List ScheduleAction) :
    totalCompletionTime p x s = rankSum p x s := by
  induction s with
  | nil => simp [totalCompletionTime, totalCompletionTimeAux, rankSum]
  | cons a rest ih =>
    unfold totalCompletionTime at ih ⊢
    cases a <;>
      simp only [totalCompletionTimeAux, ScheduleAction.isExec, ScheduleAction.duration,
        Bool.false_eq_true, ↓reduceIte, zero_add, rankSum, execCount_cons_test,
        execCount_cons_execShort, execCount_cons_execLong, Nat.cast_add, Nat.cast_one]
    · rw [totalCompletionTimeAux_shift, ih]
    · rw [totalCompletionTimeAux_shift, ih]; ring
    · rw [totalCompletionTimeAux_shift, ih]; ring

@[simp] theorem rankSum_nil (p x : ℝ) : rankSum p x [] = 0 := by
  simp [rankSum]

@[simp] theorem rankSum_cons (p x : ℝ) (a : ScheduleAction) (rest : List ScheduleAction) :
    rankSum p x (a :: rest) =
      a.duration p x * (execCount (a :: rest) : ℝ) + rankSum p x rest := by
  simp [rankSum]

theorem rankSum_append (p x : ℝ) (s₁ s₂ : List ScheduleAction) :
    rankSum p x (s₁ ++ s₂) =
      rankSum p x s₁ + (s₁.map (ScheduleAction.duration p x)).sum * (execCount s₂ : ℝ) +
        rankSum p x s₂ := by
  induction s₁ with
  | nil => simp
  | cons a rest ih =>
    simp only [List.cons_append, rankSum, List.map_cons, List.sum_cons]
    rw [ih]
    have hcnt : execCount (a :: (rest ++ s₂)) = execCount (a :: rest) + execCount s₂ := by
      have := execCount_append (a :: rest) s₂
      simpa [List.cons_append] using this
    rw [hcnt, Nat.cast_add]
    ring

/-- Schedule of `k` short job executions followed by `l` long job executions (full-information
SPT schedule). -/
def sptSchedule (k l : ℕ) : List ScheduleAction :=
  List.replicate k .execShort ++ List.replicate l .execLong

/-- Number of long jobs in an adversary profile `v : Fin n → JobType`. -/
def longCount {n : ℕ} (v : Fin n → JobType) : ℕ :=
  (Finset.univ.filter fun j => v j = .long).card

/-- Number of short jobs in an adversary profile `v : Fin n → JobType`. -/
def shortCount {n : ℕ} (v : Fin n → JobType) : ℕ :=
  (Finset.univ.filter fun j => v j = .short).card

theorem shortCount_add_longCount {n : ℕ} (v : Fin n → JobType) :
    shortCount v + longCount v = n := by
  unfold shortCount longCount
  have hdisj : Disjoint (Finset.univ.filter fun j : Fin n => v j = .short)
      (Finset.univ.filter fun j : Fin n => v j = .long) := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1] at h2
    cases h2
  have hunion : (Finset.univ.filter fun j : Fin n => v j = .short) ∪
      (Finset.univ.filter fun j : Fin n => v j = .long) = Finset.univ := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases v j <;> simp
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]

theorem longCount_le {n : ℕ} (v : Fin n → JobType) : longCount v ≤ n := by
  have h := shortCount_add_longCount v
  omega

/-- Base completion-time cost `p * n * (n + 1) / 2` shared by every schedule of `n` jobs. -/
noncomputable def baseCost (p : ℝ) (n : ℕ) : ℝ :=
  p * (n : ℝ) * ((n : ℝ) + 1) / 2

theorem baseCost_pos {p : ℝ} (hp : 0 < p) {n : ℕ} (hn : 0 < n) : 0 < baseCost p n := by
  unfold baseCost
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  positivity

/-- Optimal full-information cost `OPT = (p * n * (n + 1) + x * l * (l + 1)) / 2` for `n` jobs
among which `l` are long (Algorithm 1, `main.tex:422`). -/
noncomputable def optCostOfLong (p x : ℝ) (n l : ℕ) : ℝ :=
  baseCost p n + x * (l : ℝ) * ((l : ℝ) + 1) / 2

/-- Optimal full-information schedule cost for adversary vector `v : Fin n → JobType`. -/
noncomputable def optCost {n : ℕ} (p x : ℝ) (v : Fin n → JobType) : ℝ :=
  optCostOfLong p x n (longCount v)

theorem optCostOfLong_pos {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x) {n : ℕ} (hn : 0 < n) (l : ℕ) :
    0 < optCostOfLong p x n l := by
  unfold optCostOfLong
  have h1 : 0 < baseCost p n := baseCost_pos hp hn
  have h2 : 0 ≤ x * (l : ℝ) * ((l : ℝ) + 1) / 2 := by positivity
  linarith

theorem optCost_pos {n : ℕ} {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x) (hn : 0 < n)
    (v : Fin n → JobType) : 0 < optCost p x v :=
  optCostOfLong_pos hp hx hn (longCount v)

private theorem rankSum_replicate_execShort (p x : ℝ) (k : ℕ) :
    rankSum p x (List.replicate k .execShort) = p * (k : ℝ) * ((k : ℝ) + 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, rankSum, execCount_cons_execShort, execCount_replicate_execShort, ih]
    simp only [ScheduleAction.duration, Nat.cast_add, Nat.cast_one]
    ring

private theorem rankSum_replicate_execLong (p x : ℝ) (l : ℕ) :
    rankSum p x (List.replicate l .execLong) = (p + x) * (l : ℝ) * ((l : ℝ) + 1) / 2 := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [List.replicate_succ, rankSum, execCount_cons_execLong, execCount_replicate_execLong, ih]
    simp only [ScheduleAction.duration, Nat.cast_add, Nat.cast_one]
    ring

/-- The full-information shortest-processing-time-first schedule (`k` short jobs then `l` long
jobs, with no tests) achieves cost `optCostOfLong p x (k + l) l`. -/
theorem totalCompletionTime_sptSchedule (p x : ℝ) (k l : ℕ) :
    totalCompletionTime p x (sptSchedule k l) = optCostOfLong p x (k + l) l := by
  rw [totalCompletionTime_eq_sum_rank, sptSchedule, rankSum_append,
    rankSum_replicate_execShort, rankSum_replicate_execLong]
  have hsum : ((List.replicate k ScheduleAction.execShort).map
      (ScheduleAction.duration p x)).sum = (k : ℝ) * p := by
    simp [ScheduleAction.duration]
  rw [hsum, execCount_replicate_execLong]
  unfold optCostOfLong baseCost
  push_cast
  ring

/-- Number of short job executions in a schedule action list. -/
def shortExecCount (s : List ScheduleAction) : ℕ :=
  (s.filter (· == .execShort)).length

/-- Number of long job executions in a schedule action list. -/
def longExecCount (s : List ScheduleAction) : ℕ :=
  (s.filter (· == .execLong)).length

theorem execCount_eq_short_add_long (s : List ScheduleAction) :
    execCount s = shortExecCount s + longExecCount s := by
  induction s with
  | nil => simp [shortExecCount, longExecCount]
  | cons a rest ih =>
    cases a with
    | test =>
      rw [execCount_cons_test]
      simp only [shortExecCount, longExecCount, List.filter_cons] at ih ⊢
      simpa using ih
    | execShort =>
      rw [execCount_cons_execShort]
      simp only [shortExecCount, longExecCount, List.filter_cons] at ih ⊢
      simp [ih]
      omega
    | execLong =>
      rw [execCount_cons_execLong]
      simp only [shortExecCount, longExecCount, List.filter_cons] at ih ⊢
      simp [ih]
      omega

/-- Every schedule executing `k` short jobs and `l` long jobs (with any number of tests) has total
completion time at least `optCostOfLong p x (k + l) l`, justifying `OPT` as the true minimum. -/
theorem optCostOfLong_le_totalCompletionTime {p x : ℝ} (hx : 0 ≤ x)
    (s : List ScheduleAction) :
    optCostOfLong p x (execCount s) (longExecCount s) ≤ totalCompletionTime p x s := by
  rw [totalCompletionTime_eq_sum_rank]
  induction s with
  | nil =>
    simp [optCostOfLong, baseCost, longExecCount]
  | cons a rest ih =>
    have hlong_le : longExecCount rest ≤ execCount rest := by
      rw [execCount_eq_short_add_long]
      omega
    have hlong_le_r : (longExecCount rest : ℝ) ≤ (execCount rest : ℝ) := Nat.cast_le.mpr hlong_le
    cases a with
    | test =>
      have hcnt : execCount (.test :: rest) = execCount rest := execCount_cons_test rest
      have hl : longExecCount (.test :: rest) = longExecCount rest := by
        simp [longExecCount]
      rw [hcnt, hl, rankSum]
      simp only [ScheduleAction.duration, one_mul, hcnt]
      have hnn : (0 : ℝ) ≤ (execCount rest : ℝ) := Nat.cast_nonneg _
      linarith
    | execShort =>
      have hcnt : execCount (.execShort :: rest) = execCount rest + 1 :=
        execCount_cons_execShort rest
      have hl : longExecCount (.execShort :: rest) = longExecCount rest := by
        simp [longExecCount]
      rw [hcnt, hl, rankSum, hcnt]
      simp only [ScheduleAction.duration]
      unfold optCostOfLong baseCost at ih ⊢
      push_cast
      linarith
    | execLong =>
      have hcnt : execCount (.execLong :: rest) = execCount rest + 1 :=
        execCount_cons_execLong rest
      have hl : longExecCount (.execLong :: rest) = longExecCount rest + 1 := by
        simp [longExecCount]
      rw [hcnt, hl, rankSum, hcnt]
      simp only [ScheduleAction.duration]
      unfold optCostOfLong baseCost at ih ⊢
      push_cast
      have hdiff : x * ((longExecCount rest : ℝ) + 1) ≤ x * ((execCount rest : ℝ) + 1) := by
        nlinarith
      linarith

/-- Loop body of Algorithm 1 (`fig:CR`, `main.tex:404-419`): given remaining unexecuted job rank `r`
and accumulated cost `alg`, processes a list of `(u_j, v_j)` pairs and returns `(alg', r')`. -/
def algo1Loop (x : ℝ) : List (AlgAction × JobType) → ℝ → ℕ → ℝ × ℕ
  | [], alg, r => (alg, r)
  | (u, v) :: rest, alg, r =>
      match u, v with
      | .exec, .short => algo1Loop x rest alg (r - 1)
      | .exec, .long => algo1Loop x rest (alg + (r : ℝ) * x) (r - 1)
      | .test, .short => algo1Loop x rest (alg + (r : ℝ)) (r - 1)
      | .test, .long => algo1Loop x rest (alg + (r : ℝ)) r

/-- Algorithm cost `ALG(u, v)` defined directly by Algorithm 1 (`fig:CR`, `main.tex:397-431`). -/
noncomputable def algCost {n : ℕ} (p x : ℝ) (u : Fin n → AlgAction) (v : Fin n → JobType) : ℝ :=
  let pairs := (List.finRange n).map fun j => (u j, v j)
  let (alg, r) := algo1Loop x pairs (baseCost p n) n
  alg + x * (r : ℝ) * ((r : ℝ) + 1) / 2

/-- Competitive ratio `ALG(u, v) / OPT(v)` defined by Algorithm 1 (`fig:CR`, `main.tex:423`). -/
noncomputable def competitiveRatio {n : ℕ} (p x : ℝ)
    (u : Fin n → AlgAction) (v : Fin n → JobType) : ℝ :=
  algCost p x u v / optCost p x v

/-- Explicit schedule produced by a postponing algorithm on `(u, v)`: tested short jobs are
executed immediately after their test, untested jobs are executed in place, and all tested long
jobs are postponed to the end of the schedule. -/
def postponingScheduleOfPairs : List (AlgAction × JobType) → ℕ → List ScheduleAction
  | [], d => List.replicate d .execLong
  | (u, v) :: rest, d =>
      match u, v with
      | .exec, .short => .execShort :: postponingScheduleOfPairs rest d
      | .exec, .long => .execLong :: postponingScheduleOfPairs rest d
      | .test, .short => .test :: .execShort :: postponingScheduleOfPairs rest d
      | .test, .long => .test :: postponingScheduleOfPairs rest (d + 1)

/-- Explicit schedule produced by postponing algorithm `u` on adversary vector `v`. -/
def postponingSchedule {n : ℕ} (u : Fin n → AlgAction) (v : Fin n → JobType) :
    List ScheduleAction :=
  postponingScheduleOfPairs ((List.finRange n).map fun j => (u j, v j)) 0

private theorem execCount_postponingScheduleOfPairs (pairs : List (AlgAction × JobType)) (d : ℕ) :
    execCount (postponingScheduleOfPairs pairs d) = pairs.length + d := by
  induction pairs generalizing d with
  | nil => simp [postponingScheduleOfPairs, execCount_replicate_execLong]
  | cons hd rest ih =>
    rcases hd with ⟨u, v⟩
    cases u <;> cases v <;>
      simp [postponingScheduleOfPairs, ih] <;> omega

private theorem algo1Loop_shift (x : ℝ) (pairs : List (AlgAction × JobType)) (alg c : ℝ) (r : ℕ) :
    algo1Loop x pairs (alg + c) r =
      ((algo1Loop x pairs alg r).1 + c, (algo1Loop x pairs alg r).2) := by
  induction pairs generalizing alg r with
  | nil => simp [algo1Loop]
  | cons hd rest ih =>
    rcases hd with ⟨u, v⟩
    cases u <;> cases v <;> simp only [algo1Loop]
    · rw [add_right_comm]; exact ih (alg + (r : ℝ)) (r - 1)
    · rw [add_right_comm]; exact ih (alg + (r : ℝ)) r
    · exact ih alg (r - 1)
    · rw [add_right_comm]; exact ih (alg + (r : ℝ) * x) (r - 1)

private theorem algo1Loop_eq_rankSum (p x : ℝ) (pairs : List (AlgAction × JobType)) (d : ℕ) :
    let res := algo1Loop x pairs (baseCost p (pairs.length + d)) (pairs.length + d)
    res.1 + x * (res.2 : ℝ) * ((res.2 : ℝ) + 1) / 2 =
      rankSum p x (postponingScheduleOfPairs pairs d) := by
  induction pairs generalizing d with
  | nil =>
    simp only [List.length_nil, zero_add, algo1Loop, postponingScheduleOfPairs,
      rankSum_replicate_execLong, baseCost]
    ring
  | cons hd rest ih =>
    rcases hd with ⟨u, v⟩
    have hlen : (List.cons (u, v) rest).length + d = rest.length + d + 1 := by simp; omega
    have hbase : baseCost p (rest.length + d + 1) =
        baseCost p (rest.length + d) + p * ((rest.length + d : ℝ) + 1) := by
      unfold baseCost; push_cast; ring
    have hcnt := execCount_postponingScheduleOfPairs rest d
    cases u <;> cases v
    · -- test, short
      dsimp only [algo1Loop, postponingScheduleOfPairs]
      rw [hlen]
      simp only [Nat.add_sub_cancel]
      rw [hbase, show baseCost p (rest.length + d) + p * ((rest.length + d : ℝ) + 1) +
        ((rest.length + d + 1 : ℕ) : ℝ) =
        baseCost p (rest.length + d) +
          (p * ((rest.length + d : ℝ) + 1) + ((rest.length + d : ℝ) + 1)) by push_cast; ring]
      rw [algo1Loop_shift]
      dsimp only
      have ihd := ih d
      simp only [rankSum, execCount_cons_test, execCount_cons_execShort, hcnt,
        ScheduleAction.duration]
      push_cast
      linarith
    · -- test, long
      dsimp only [algo1Loop, postponingScheduleOfPairs]
      have hlen' : (List.cons (AlgAction.test, JobType.long) rest).length + d =
          rest.length + (d + 1) := by simp; omega
      rw [hlen']
      rw [algo1Loop_shift]
      dsimp only
      have ihd := ih (d + 1)
      have hcnt' := execCount_postponingScheduleOfPairs rest (d + 1)
      simp only [rankSum, execCount_cons_test, hcnt', ScheduleAction.duration]
      push_cast
      linarith
    · -- exec, short
      dsimp only [algo1Loop, postponingScheduleOfPairs]
      rw [hlen]
      simp only [Nat.add_sub_cancel]
      rw [hbase, algo1Loop_shift]
      dsimp only
      have ihd := ih d
      simp only [rankSum, execCount_cons_execShort, hcnt, ScheduleAction.duration]
      push_cast
      linarith
    · -- exec, long
      dsimp only [algo1Loop, postponingScheduleOfPairs]
      rw [hlen]
      simp only [Nat.add_sub_cancel]
      rw [hbase, show baseCost p (rest.length + d) + p * ((rest.length + d : ℝ) + 1) +
        ((rest.length + d + 1 : ℕ) : ℝ) * x =
        baseCost p (rest.length + d) +
          (p + x) * ((rest.length + d : ℝ) + 1) by push_cast; ring]
      rw [algo1Loop_shift]
      dsimp only
      have ihd := ih d
      simp only [rankSum, execCount_cons_execLong, hcnt, ScheduleAction.duration]
      push_cast
      linarith

/-- Algorithm 1 (`fig:CR`) computes the exact total completion time of the postponing schedule
associated with `(u, v)`. -/
theorem algCost_eq_totalCompletionTime {n : ℕ} (p x : ℝ)
    (u : Fin n → AlgAction) (v : Fin n → JobType) :
    algCost p x u v = totalCompletionTime p x (postponingSchedule u v) := by
  rw [totalCompletionTime_eq_sum_rank]
  unfold algCost postponingSchedule
  set pairs := (List.finRange n).map fun j => (u j, v j)
  have hlen : pairs.length + 0 = n := by simp [pairs]
  have h := algo1Loop_eq_rankSum p x pairs 0
  rw [hlen] at h
  exact h

/-- Two-phase non-adaptive strategy `T^a E^{n-a}`: test the first `a` jobs, execute the
remaining `n - a` jobs untested. -/
def twoPhaseStrategy (n a : ℕ) : Fin n → AlgAction :=
  fun j => if j.val < a then .test else .exec

/-- Commands of a general (not necessarily postponing) non-adaptive algorithm: test the next
untested job (`test`), execute the next untested job untested (`exec`), or execute one pending
tested long job if available (`execLong`). -/
inductive NonAdaptiveCmd : Type
  | test : NonAdaptiveCmd
  | exec : NonAdaptiveCmd
  | execLong : NonAdaptiveCmd
  deriving DecidableEq, Repr, Inhabited

/-- Number of job-processing commands (`test` or `exec`) in a non-adaptive command sequence. -/
def cmdJobCount : List NonAdaptiveCmd → ℕ
  | [] => 0
  | .test :: rest => cmdJobCount rest + 1
  | .exec :: rest => cmdJobCount rest + 1
  | .execLong :: rest => cmdJobCount rest

/-- Projection of a non-adaptive command sequence onto its sequence of `test`/`exec` actions. -/
def cmdTeActions : List NonAdaptiveCmd → List AlgAction
  | [] => []
  | .test :: rest => .test :: cmdTeActions rest
  | .exec :: rest => .exec :: cmdTeActions rest
  | .execLong :: rest => cmdTeActions rest

theorem length_cmdTeActions (cmds : List NonAdaptiveCmd) :
    (cmdTeActions cmds).length = cmdJobCount cmds := by
  induction cmds with
  | nil => rfl
  | cons c rest ih => cases c <;> simp [cmdTeActions, cmdJobCount, ih]

/-- A non-adaptive command sequence is postponing if it never executes a tested long job early
(contains no `execLong` commands). -/
def CmdIsPostponing (cmds : List NonAdaptiveCmd) : Prop :=
  .execLong ∉ cmds

/-- A list of `AlgAction`s is two-phase (`T^* E^*`) if no `test` appears after any `exec`. -/
def IsTwoPhaseActions : List AlgAction → Prop
  | [] => True
  | .test :: rest => IsTwoPhaseActions rest
  | .exec :: rest => .test ∉ rest

/-- A non-adaptive command sequence is two-phase if its `test`/`exec` projection has the form
`T^* E^*`. -/
def CmdIsTwoPhase (cmds : List NonAdaptiveCmd) : Prop :=
  IsTwoPhaseActions (cmdTeActions cmds)

/-- Cost evaluation of a general non-adaptive command sequence from pending tested long count `d`,
accumulated extra cost `e`, and remaining adversary job list `vs`. -/
noncomputable def evalCmdsExtra (x : ℝ) : List NonAdaptiveCmd → ℕ → ℝ → List JobType → ℝ
  | [], d, e, _ => e + x * (d : ℝ) * ((d : ℝ) + 1) / 2
  | .test :: rest, d, e, v :: vs =>
      let r := vs.length + 1 + d
      match v with
      | .short => evalCmdsExtra x rest d (e + (r : ℝ)) vs
      | .long => evalCmdsExtra x rest (d + 1) (e + (r : ℝ)) vs
  | .test :: rest, d, e, [] => evalCmdsExtra x rest d e []
  | .exec :: rest, d, e, v :: vs =>
      let r := vs.length + 1 + d
      match v with
      | .short => evalCmdsExtra x rest d e vs
      | .long => evalCmdsExtra x rest d (e + x * (r : ℝ)) vs
  | .exec :: rest, d, e, [] => evalCmdsExtra x rest d e []
  | .execLong :: rest, d, e, vs =>
      match d with
      | 0 => evalCmdsExtra x rest 0 e vs
      | d' + 1 => evalCmdsExtra x rest d' (e + x * ((vs.length + d' + 1 : ℕ) : ℝ)) vs

/-- A valid non-adaptive strategy for `n` jobs: a command sequence with exactly `n` job-processing
(`test` or `exec`) commands. -/
@[ext]
structure NonAdaptiveStrategy (n : ℕ) : Type where
  /-- Sequence of commands in `{test, exec, execLong}`. -/
  cmds : List NonAdaptiveCmd
  /-- Exactly `n` commands process the `n` jobs. -/
  jobCount_eq : cmdJobCount cmds = n

/-- Lift a postponing non-adaptive strategy `u : Fin n → AlgAction` to a `NonAdaptiveStrategy n`. -/
def NonAdaptiveStrategy.ofPostponing {n : ℕ} (u : Fin n → AlgAction) : NonAdaptiveStrategy n where
  cmds := (List.finRange n).map fun j => match u j with | .test => .test | .exec => .exec
  jobCount_eq := by
    have h : ∀ l : List (Fin n),
        cmdJobCount (l.map fun j =>
          match u j with | .test => NonAdaptiveCmd.test | .exec => .exec) = l.length := by
      intro l
      induction l with
      | nil => rfl
      | cons a rest ih =>
        cases h : u a <;> simp [h, cmdJobCount, ih]
    rw [h, List.length_finRange]

/-- Algorithm cost of a general non-adaptive strategy `s` against adversary `v`. -/
noncomputable def nonAdaptiveAlgCost {n : ℕ} (p x : ℝ) (s : NonAdaptiveStrategy n)
    (v : Fin n → JobType) : ℝ :=
  baseCost p n + evalCmdsExtra x s.cmds 0 0 ((List.finRange n).map v)

/-- Competitive ratio of a general non-adaptive strategy `s` against adversary `v`. -/
noncomputable def nonAdaptiveRatio {n : ℕ} (p x : ℝ) (s : NonAdaptiveStrategy n)
    (v : Fin n → JobType) : ℝ :=
  nonAdaptiveAlgCost p x s v / optCost p x v

/-- Worst-case competitive ratio of a general non-adaptive strategy `s` against an optimal
adversary. -/
noncomputable def nonAdaptiveWorstRatio {n : ℕ} (p x : ℝ) (s : NonAdaptiveStrategy n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun v : Fin n → JobType => nonAdaptiveRatio p x s v)

/-- Worst-case competitive ratio of a postponing non-adaptive strategy `u : Fin n → AlgAction`. -/
noncomputable def postponingWorstRatio {n : ℕ} (p x : ℝ) (u : Fin n → AlgAction) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun v : Fin n → JobType => competitiveRatio p x u v)

/-- Optimal competitive ratio over all postponing non-adaptive strategies `u ∈ {T, E}^n`. -/
noncomputable def nonAdaptivePostponingOptRatio (p x : ℝ) (n : ℕ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun u : Fin n → AlgAction => postponingWorstRatio p x u)

/-- Optimal competitive ratio over all two-phase postponing non-adaptive strategies
`T^a E^{n-a}` (`0 ≤ a ≤ n`). -/
noncomputable def nonAdaptiveTwoPhaseOptRatio (p x : ℝ) (n : ℕ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun a : Fin (n + 1) => postponingWorstRatio p x (twoPhaseStrategy n a.val))

private theorem evalCmdsExtra_shift (x : ℝ) (cmds : List NonAdaptiveCmd) (d : ℕ) (e c : ℝ)
    (vs : List JobType) :
    evalCmdsExtra x cmds d (e + c) vs = evalCmdsExtra x cmds d e vs + c := by
  induction cmds generalizing d e vs with
  | nil => simp [evalCmdsExtra]; ring
  | cons cmd rest ih =>
    cases cmd with
    | test =>
      cases vs with
      | nil => exact ih d e []
      | cons v vs' =>
        cases v <;> simp only [evalCmdsExtra]
        · rw [add_right_comm]; exact ih d (e + ((vs'.length + 1 + d : ℕ) : ℝ)) vs'
        · rw [add_right_comm]; exact ih (d + 1) (e + ((vs'.length + 1 + d : ℕ) : ℝ)) vs'
    | exec =>
      cases vs with
      | nil => exact ih d e []
      | cons v vs' =>
        cases v <;> simp only [evalCmdsExtra]
        · exact ih d e vs'
        · rw [add_right_comm]; exact ih d (e + x * ((vs'.length + 1 + d : ℕ) : ℝ)) vs'
    | execLong =>
      cases d with
      | zero => exact ih 0 e vs
      | succ d' =>
        simp only [evalCmdsExtra]
        rw [add_right_comm]
        exact ih d' (e + x * ((vs.length + d' + 1 : ℕ) : ℝ)) vs

private theorem evalCmdsExtra_ofPostponing_eq (x : ℝ) (l : List (AlgAction × JobType))
    (d : ℕ) (alg : ℝ) :
    let cmds := l.map fun p => match p.1 with | .test => NonAdaptiveCmd.test | .exec => .exec
    let vs := l.map Prod.snd
    let res := algo1Loop x l alg (l.length + d)
    alg + evalCmdsExtra x cmds d 0 vs = res.1 + x * (res.2 : ℝ) * ((res.2 : ℝ) + 1) / 2 := by
  induction l generalizing d alg with
  | nil =>
    simp [algo1Loop, evalCmdsExtra]
  | cons hd rest ih =>
    rcases hd with ⟨u, v⟩
    have hlen : (List.cons (u, v) rest).length + d = rest.length + d + 1 := by simp; omega
    cases u <;> cases v <;> simp only [List.map_cons, algo1Loop, evalCmdsExtra, List.length_map]
    · -- test, short
      rw [hlen]
      simp only [Nat.add_sub_cancel]
      have hsh := evalCmdsExtra_shift x
        (rest.map fun p => match p.1 with | .test => NonAdaptiveCmd.test | .exec => .exec)
        d 0 ((rest.length + 1 + d : ℕ) : ℝ) (rest.map Prod.snd)
      rw [hsh]
      have hord : (rest.length + 1 + d : ℕ) = rest.length + d + 1 := by omega
      rw [hord]
      have h := ih d (alg + ((rest.length + d + 1 : ℕ) : ℝ))
      dsimp only at h
      linarith
    · -- test, long
      have hlen' : (List.cons (AlgAction.test, JobType.long) rest).length + d =
          rest.length + (d + 1) := by simp; omega
      rw [hlen']
      have hsh := evalCmdsExtra_shift x
        (rest.map fun p => match p.1 with | .test => NonAdaptiveCmd.test | .exec => .exec)
        (d + 1) 0 ((rest.length + 1 + d : ℕ) : ℝ) (rest.map Prod.snd)
      rw [hsh]
      have hord : (rest.length + 1 + d : ℕ) = rest.length + (d + 1) := by omega
      rw [hord]
      have h := ih (d + 1) (alg + ((rest.length + (d + 1) : ℕ) : ℝ))
      dsimp only at h
      linarith
    · -- exec, short
      rw [hlen]
      simp only [Nat.add_sub_cancel]
      exact ih d alg
    · -- exec, long
      rw [hlen]
      simp only [Nat.add_sub_cancel]
      have hsh := evalCmdsExtra_shift x
        (rest.map fun p => match p.1 with | .test => NonAdaptiveCmd.test | .exec => .exec)
        d 0 (x * ((rest.length + 1 + d : ℕ) : ℝ)) (rest.map Prod.snd)
      rw [hsh]
      have hord : (rest.length + 1 + d : ℕ) = rest.length + d + 1 := by omega
      rw [hord]
      have h := ih d (alg + ((rest.length + d + 1 : ℕ) : ℝ) * x)
      dsimp only at h
      linarith

/-- On any postponing strategy `u`, `nonAdaptiveAlgCost` agrees identically with `algCost`. -/
theorem nonAdaptiveAlgCost_ofPostponing {n : ℕ} (p x : ℝ)
    (u : Fin n → AlgAction) (v : Fin n → JobType) :
    nonAdaptiveAlgCost p x (.ofPostponing u) v = algCost p x u v := by
  unfold nonAdaptiveAlgCost algCost NonAdaptiveStrategy.ofPostponing
  set l := (List.finRange n).map fun j => (u j, v j)
  have h1 : l.map (fun p => match p.1 with | .test => NonAdaptiveCmd.test | .exec => .exec) =
      (List.finRange n).map fun j => match u j with | .test => .test | .exec => .exec := by
    simp [l, List.map_map, Function.comp_def]
  have h2 : l.map Prod.snd = (List.finRange n).map v := by
    simp [l, List.map_map, Function.comp_def]
  have hlen : l.length + 0 = n := by simp [l]
  have h := evalCmdsExtra_ofPostponing_eq x l 0 (baseCost p n)
  dsimp only at h
  rw [h1, h2, hlen] at h
  exact h

/-- On any postponing strategy `u`, `nonAdaptiveRatio` agrees identically with
`competitiveRatio`. -/
theorem nonAdaptiveRatio_ofPostponing {n : ℕ} (p x : ℝ)
    (u : Fin n → AlgAction) (v : Fin n → JobType) :
    nonAdaptiveRatio p x (.ofPostponing u) v = competitiveRatio p x u v := by
  unfold nonAdaptiveRatio competitiveRatio
  rw [nonAdaptiveAlgCost_ofPostponing]

/-- On any postponing strategy `u`, `nonAdaptiveWorstRatio` agrees identically with
`postponingWorstRatio`. -/
theorem nonAdaptiveWorstRatio_ofPostponing {n : ℕ} (p x : ℝ) (u : Fin n → AlgAction) :
    nonAdaptiveWorstRatio p x (.ofPostponing u) = postponingWorstRatio p x u := by
  unfold nonAdaptiveWorstRatio postponingWorstRatio
  exact Finset.sup'_congr Finset.univ_nonempty rfl
    (fun v _ => nonAdaptiveRatio_ofPostponing p x u v)

/-! ### Section 4: Adaptive Game Tree (`ratio`, `ratio'`, `ratio''`) -/

/-- Leaf competitive ratio at a terminal node `(c, d, e, f = 0)` of the adaptive game tree
(`main.tex:560`), where `c` is the number of short jobs, `d` the number of pending tested long
jobs, and `e` the accumulated test and executed-long-job cost. -/
noncomputable def leafRatio (p x : ℝ) (n c d : ℕ) (e : ℝ) : ℝ :=
  (baseCost p n + e + x * (d : ℝ) * ((d : ℝ) + 1) / 2) / optCostOfLong p x n (n - c)

/-- Game-tree value `ratio(c, d, e, f)` for an unrestricted adaptive algorithm against an
unrestricted adversary (Section 4, `main.tex:565`). -/
noncomputable def ratio (p x : ℝ) (n : ℕ) (c d : ℕ) (e : ℝ) (f : ℕ) : ℝ :=
  match f with
  | 0 => leafRatio p x n c d e
  | f' + 1 =>
      let valT := max (ratio p x n (c + 1) d (e + ((f' + 1 + d : ℕ) : ℝ)) f')
                      (ratio p x n c (d + 1) (e + ((f' + 1 + d : ℕ) : ℝ)) f')
      let valE := max (ratio p x n (c + 1) d e f')
                      (ratio p x n c d (e + x * ((f' + 1 + d : ℕ) : ℝ)) f')
      match d with
      | 0 => min valT valE
      | d' + 1 =>
          let valL := ratio p x n c d' (e + x * ((f' + 1 + (d' + 1) : ℕ) : ℝ)) (f' + 1)
          min (min valT valE) valL
termination_by (f, d)

/-- Game-tree value `ratio'(c, d, e, f)` for a postponing adaptive algorithm against an
unrestricted adversary (Section 4, `main.tex:566`). -/
noncomputable def ratio' (p x : ℝ) (n : ℕ) (c d : ℕ) (e : ℝ) : ℕ → ℝ
  | 0 => leafRatio p x n c d e
  | f' + 1 =>
      let valT := max (ratio' p x n (c + 1) d (e + ((f' + 1 + d : ℕ) : ℝ)) f')
                      (ratio' p x n c (d + 1) (e + ((f' + 1 + d : ℕ) : ℝ)) f')
      let valE := max (ratio' p x n (c + 1) d e f')
                      (ratio' p x n c d (e + x * ((f' + 1 + d : ℕ) : ℝ)) f')
      min valT valE

/-- Game-tree value `ratio''(c, d, e, f)` for a postponing adaptive algorithm against a restricted
adversary forced to make the last job (`f = 1`) long (Section 4, `main.tex:567`). -/
noncomputable def ratio'' (p x : ℝ) (n : ℕ) (c d : ℕ) (e : ℝ) : ℕ → ℝ
  | 0 => leafRatio p x n c d e
  | 1 =>
      let valT := ratio'' p x n c (d + 1) (e + ((1 + d : ℕ) : ℝ)) 0
      let valE := ratio'' p x n c d (e + x * ((1 + d : ℕ) : ℝ)) 0
      min valT valE
  | f' + 2 =>
      let valT := max (ratio'' p x n (c + 1) d (e + ((f' + 2 + d : ℕ) : ℝ)) (f' + 1))
                      (ratio'' p x n c (d + 1) (e + ((f' + 2 + d : ℕ) : ℝ)) (f' + 1))
      let valE := max (ratio'' p x n (c + 1) d e (f' + 1))
                      (ratio'' p x n c d (e + x * ((f' + 2 + d : ℕ) : ℝ)) (f' + 1))
      min valT valE

/-- Phase-2 (execution-only, postponing) game-tree value: all remaining `f` untested jobs are
executed untested, then the `d` pending tested long jobs are executed. -/
noncomputable def ratioPhase2 (p x : ℝ) (n : ℕ) (c d : ℕ) (e : ℝ) : ℕ → ℝ
  | 0 => leafRatio p x n c d e
  | f' + 1 =>
      max (ratioPhase2 p x n (c + 1) d e f')
          (ratioPhase2 p x n c d (e + x * ((f' + 1 + d : ℕ) : ℝ)) f')

/-- Two-phase postponing adaptive game-tree value: in phase 1 the algorithm may test (`T`) or
switch to execution (`E`); once `E` is chosen, all remaining untested jobs are executed
untested. -/
noncomputable def ratioTwoPhase' (p x : ℝ) (n : ℕ) (c d : ℕ) (e : ℝ) : ℕ → ℝ
  | 0 => leafRatio p x n c d e
  | f' + 1 =>
      let valT := max (ratioTwoPhase' p x n (c + 1) d (e + ((f' + 1 + d : ℕ) : ℝ)) f')
                      (ratioTwoPhase' p x n c (d + 1) (e + ((f' + 1 + d : ℕ) : ℝ)) f')
      let valE := ratioPhase2 p x n c d e (f' + 1)
      min valT valE

/-- Two-phase unrestricted-postponing adaptive game-tree value (allowing early execution of pending
tested long jobs while enforcing the two-phase `T^* E^*` restriction). -/
noncomputable def ratioTwoPhase (p x : ℝ) (n : ℕ) (c d : ℕ) (e : ℝ) (f : ℕ) (inPhase2 : Bool) : ℝ :=
  match f with
  | 0 => leafRatio p x n c d e
  | f' + 1 =>
      let valE := max (ratioTwoPhase p x n (c + 1) d e f' true)
                      (ratioTwoPhase p x n c d (e + x * ((f' + 1 + d : ℕ) : ℝ)) f' true)
      let base :=
        if inPhase2 then valE
        else
          let valT := max (ratioTwoPhase p x n (c + 1) d (e + ((f' + 1 + d : ℕ) : ℝ)) f' false)
                          (ratioTwoPhase p x n c (d + 1) (e + ((f' + 1 + d : ℕ) : ℝ)) f' false)
          min valT valE
      match d with
      | 0 => base
      | d' + 1 =>
          let valL :=
            ratioTwoPhase p x n c d' (e + x * ((f' + 1 + (d' + 1) : ℕ) : ℝ)) (f' + 1) inPhase2
          min base valL
termination_by (f, d)

/-- Minimum extra long-job rank cost incurred by the `d' = n - (c + d + f)` already-executed long
jobs at a game-tree node `(c, d, e, f)`. -/
noncomputable def executedLongRankLB (n c d f : ℕ) : ℝ :=
  let d' := n - (c + d + f)
  (d' : ℝ) * ((f : ℝ) + (d : ℝ)) + (d' : ℝ) * ((d' : ℝ) + 1) / 2

/-- Reachability invariant satisfied by every node `(c, d, e, f)` reachable from the root
`(0, 0, 0, n)` in the adaptive game tree (whether postponing or unrestricted). -/
def ReachableNode (x : ℝ) (n c d : ℕ) (e : ℝ) (f : ℕ) : Prop :=
  c + d + f ≤ n ∧ x * executedLongRankLB n c d f ≤ e

theorem reachableNode_root {x : ℝ} (n : ℕ) : ReachableNode x n 0 0 0 n := by
  refine ⟨by omega, ?_⟩
  simp [executedLongRankLB]

theorem reachableNode_of_eq {x : ℝ} {n c d f : ℕ} {e : ℝ}
    (hsum : c + d + f = n) (he : 0 ≤ e) : ReachableNode x n c d e f := by
  refine ⟨by omega, ?_⟩
  have hd' : n - (c + d + f) = 0 := by omega
  simp [executedLongRankLB, hd', he]

/-! ### Conjecture 1 (, `main.tex:332-335`) -/

/-- Adaptive part of Conjecture 1 (`main.tex:332-335`): for all `p, x > 0` and `n ≥ 1`, an optimal
adaptive algorithm follows a two-phase strategy (`ratio = ratioTwoPhase'`). -/
def TwoPhaseConjectureAdaptive : Prop :=
  ∀ (p x : ℝ) (n : ℕ), 0 < p → 0 < x → 0 < n →
    ratio p x n 0 0 0 n = ratioTwoPhase' p x n 0 0 0 n

theorem twoPhaseConjectureAdaptive_iff :
    TwoPhaseConjectureAdaptive ↔
      ∀ (p x : ℝ) (n : ℕ), 0 < p → 0 < x → 0 < n →
        ratio p x n 0 0 0 n = ratioTwoPhase' p x n 0 0 0 n := Iff.rfl

/-- Non-adaptive part of Conjecture 1 (`main.tex:332-335`): for all `p, x > 0` and `n ≥ 1`, there
is an optimal non-adaptive strategy whose test/execute decisions follow a two-phase strategy. -/
def TwoPhaseConjectureNonAdaptive : Prop :=
  ∀ (p x : ℝ) (n : ℕ), 0 < p → 0 < x → 0 < n →
    ∃ s : NonAdaptiveStrategy n, CmdIsTwoPhase s.cmds ∧
      ∀ s' : NonAdaptiveStrategy n, nonAdaptiveWorstRatio p x s ≤ nonAdaptiveWorstRatio p x s'

theorem twoPhaseConjectureNonAdaptive_iff :
    TwoPhaseConjectureNonAdaptive ↔
      ∀ (p x : ℝ) (n : ℕ), 0 < p → 0 < x → 0 < n →
        ∃ s : NonAdaptiveStrategy n, CmdIsTwoPhase s.cmds ∧
          ∀ s' : NonAdaptiveStrategy n,
            nonAdaptiveWorstRatio p x s ≤ nonAdaptiveWorstRatio p x s' := Iff.rfl

/-- Conjecture 1 (, `main.tex:332-335`): for all values of `p, x > 0` and
`n ≥ 1`, and for both the adaptive and non-adaptive models, there is an optimal algorithm
following a two-phase strategy. -/
def TwoPhaseConjecture : Prop :=
  TwoPhaseConjectureAdaptive ∧ TwoPhaseConjectureNonAdaptive

theorem twoPhaseConjecture_iff :
    TwoPhaseConjecture ↔ TwoPhaseConjectureAdaptive ∧ TwoPhaseConjectureNonAdaptive := Iff.rfl

/-! ### Basic Monotonicity & Structural Lemmas for Game-Tree Values -/

theorem leafRatio_mono_e {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x) {n : ℕ} (hn : 0 < n)
    (c d : ℕ) {e₁ e₂ : ℝ} (he : e₁ ≤ e₂) :
    leafRatio p x n c d e₁ ≤ leafRatio p x n c d e₂ := by
  unfold leafRatio
  have hden : 0 < optCostOfLong p x n (n - c) := optCostOfLong_pos hp hx hn (n - c)
  exact div_le_div_of_nonneg_right (by linarith) hden.le

theorem leafRatio_strictMono_e {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x) {n : ℕ} (hn : 0 < n)
    (c d : ℕ) {e₁ e₂ : ℝ} (he : e₁ < e₂) :
    leafRatio p x n c d e₁ < leafRatio p x n c d e₂ := by
  unfold leafRatio
  have hden : 0 < optCostOfLong p x n (n - c) := optCostOfLong_pos hp hx hn (n - c)
  exact div_lt_div_of_pos_right (by linarith) hden

theorem ratio'_mono_e {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x) {n : ℕ} (hn : 0 < n)
    (f : ℕ) : ∀ (c d : ℕ) {e₁ e₂ : ℝ}, e₁ ≤ e₂ →
    ratio' p x n c d e₁ f ≤ ratio' p x n c d e₂ f := by
  induction f with
  | zero =>
    intro c d e₁ e₂ he
    exact leafRatio_mono_e hp hx hn c d he
  | succ f' ih =>
    intro c d e₁ e₂ he
    simp only [ratio']
    apply min_le_min
    · apply max_le_max
      · exact ih (c + 1) d (by linarith)
      · exact ih c (d + 1) (by linarith)
    · apply max_le_max
      · exact ih (c + 1) d he
      · exact ih c d (by linarith)

theorem ratioPhase2_mono_e {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x) {n : ℕ} (hn : 0 < n)
    (f : ℕ) : ∀ (c d : ℕ) {e₁ e₂ : ℝ}, e₁ ≤ e₂ →
    ratioPhase2 p x n c d e₁ f ≤ ratioPhase2 p x n c d e₂ f := by
  induction f with
  | zero =>
    intro c d e₁ e₂ he
    exact leafRatio_mono_e hp hx hn c d he
  | succ f' ih =>
    intro c d e₁ e₂ he
    simp only [ratioPhase2]
    apply max_le_max
    · exact ih (c + 1) d he
    · exact ih c d (by linarith)

theorem ratioTwoPhase'_mono_e {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x) {n : ℕ} (hn : 0 < n)
    (f : ℕ) : ∀ (c d : ℕ) {e₁ e₂ : ℝ}, e₁ ≤ e₂ →
    ratioTwoPhase' p x n c d e₁ f ≤ ratioTwoPhase' p x n c d e₂ f := by
  induction f with
  | zero =>
    intro c d e₁ e₂ he
    exact leafRatio_mono_e hp hx hn c d he
  | succ f' ih =>
    intro c d e₁ e₂ he
    simp only [ratioTwoPhase']
    apply min_le_min
    · apply max_le_max
      · exact ih (c + 1) d (by linarith)
      · exact ih c (d + 1) (by linarith)
    · exact ratioPhase2_mono_e hp hx hn (f' + 1) c d he

theorem ratio_le_ratio' (p x : ℝ) (n : ℕ) (f : ℕ) :
    ∀ (d c : ℕ) (e : ℝ), ratio p x n c d e f ≤ ratio' p x n c d e f := by
  induction f with
  | zero =>
    intro d c e
    simp [ratio, ratio']
  | succ f' ih =>
    intro d c e
    cases d with
    | zero =>
      rw [ratio.eq_def]
      simp only [ratio']
      apply min_le_min
      · exact max_le_max (ih 0 (c + 1) _) (ih 1 c _)
      · exact max_le_max (ih 0 (c + 1) _) (ih 0 c _)
    | succ d' =>
      rw [ratio.eq_def]
      simp only [ratio']
      refine le_trans (min_le_left _ _) ?_
      apply min_le_min
      · exact max_le_max (ih (d' + 1) (c + 1) _) (ih (d' + 2) c _)
      · exact max_le_max (ih (d' + 1) (c + 1) _) (ih (d' + 1) c _)

theorem ratio'_le_ratioPhase2 (p x : ℝ) (n : ℕ) (f : ℕ) :
    ∀ (c d : ℕ) (e : ℝ), ratio' p x n c d e f ≤ ratioPhase2 p x n c d e f := by
  induction f with
  | zero =>
    intro c d e
    simp [ratio', ratioPhase2]
  | succ f' ih =>
    intro c d e
    simp only [ratio', ratioPhase2]
    refine le_trans (min_le_right _ _) ?_
    exact max_le_max (ih (c + 1) d e) (ih c d _)

theorem ratio'_le_ratioTwoPhase' (p x : ℝ) (n : ℕ) (f : ℕ) :
    ∀ (c d : ℕ) (e : ℝ), ratio' p x n c d e f ≤ ratioTwoPhase' p x n c d e f := by
  induction f with
  | zero =>
    intro c d e
    simp [ratio', ratioTwoPhase']
  | succ f' ih =>
    intro c d e
    simp only [ratio', ratioTwoPhase']
    apply min_le_min
    · exact max_le_max (ih (c + 1) d _) (ih c (d + 1) _)
    · simp only [ratioPhase2]
      exact max_le_max (ratio'_le_ratioPhase2 p x n f' (c + 1) d e)
        (ratio'_le_ratioPhase2 p x n f' c d _)

/-! ### Concrete Sanity Witnesses from Sections 2 and 3 -/

/-- Verification of the illustrative 4-job example (`main.tex:234-261`, `p = 3/10`, `x = 47/10`,
job B long, A/C/D short): optimal full-information cost is `7.7`, executing `A, B, C, D` untested
gives `17.1`, and testing the first 2 jobs gives `14.7`. -/
theorem example_ABCD_costs :
    let v : Fin 4 → JobType := ![.short, .long, .short, .short]
    optCost (3 / 10 : ℝ) (47 / 10) v = 77 / 10 ∧
    algCost (3 / 10 : ℝ) (47 / 10) (twoPhaseStrategy 4 0) v = 171 / 10 ∧
    algCost (3 / 10 : ℝ) (47 / 10) (twoPhaseStrategy 4 2) v = 147 / 10 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · have hl : longCount (![JobType.short, .long, .short, .short] : Fin 4 → JobType) = 1 := by
      decide
    simp [optCost, optCostOfLong, baseCost, hl]
    norm_num
  · simp [algCost, algo1Loop, twoPhaseStrategy, baseCost, List.finRange]
    norm_num
  · simp [algCost, algo1Loop, twoPhaseStrategy, baseCost, List.finRange]
    norm_num

/-- Verification of Table 1 (`tab:example`, `main.tex:525-544`): for `n = 2`, `p = 1`, `x = 4`,
testing `0` jobs (`EE`) against `(long, short)` gives ratio `11 / 7`, and testing `1` job (`TE`)
against `(short, short)` gives ratio `5 / 3`. -/
theorem table1_entries_n2_p1_x4 :
    competitiveRatio (1 : ℝ) 4 (twoPhaseStrategy 2 0) ![.long, .short] = 11 / 7 ∧
    competitiveRatio (1 : ℝ) 4 (twoPhaseStrategy 2 1) ![.short, .short] = 5 / 3 := by
  refine ⟨?_, ?_⟩
  · have hl : longCount (![JobType.long, .short] : Fin 2 → JobType) = 1 := by decide
    simp [competitiveRatio, algCost, algo1Loop, optCost, optCostOfLong, baseCost,
      twoPhaseStrategy, List.finRange, hl]
    norm_num
  · have hl : longCount (![JobType.short, .short] : Fin 2 → JobType) = 0 := by decide
    simp [competitiveRatio, algCost, algo1Loop, optCost, optCostOfLong, baseCost,
      twoPhaseStrategy, List.finRange, hl]
    norm_num

/-! ### Public Equation & Semantic API Lemmas -/

theorem baseCost_eq (p : ℝ) (n : ℕ) :
    baseCost p n = p * (n : ℝ) * ((n : ℝ) + 1) / 2 := by rfl

theorem optCostOfLong_eq (p x : ℝ) (n l : ℕ) :
    optCostOfLong p x n l = baseCost p n + x * (l : ℝ) * ((l : ℝ) + 1) / 2 := by rfl

theorem optCost_eq {n : ℕ} (p x : ℝ) (v : Fin n → JobType) :
    optCost p x v = optCostOfLong p x n (longCount v) := by rfl

theorem longCount_eq {n : ℕ} (v : Fin n → JobType) :
    longCount v = (Finset.univ.filter fun j => v j = .long).card := by rfl

theorem competitiveRatio_eq {n : ℕ} (p x : ℝ) (u : Fin n → AlgAction) (v : Fin n → JobType) :
    competitiveRatio p x u v = algCost p x u v / optCost p x v := by rfl

theorem twoPhaseStrategy_eq (n a : ℕ) (j : Fin n) :
    twoPhaseStrategy n a j = if j.val < a then .test else .exec := by rfl

@[simp] theorem cmdJobCount_nil : cmdJobCount [] = 0 := by rfl
@[simp] theorem cmdJobCount_cons_test (rest : List NonAdaptiveCmd) :
    cmdJobCount (.test :: rest) = cmdJobCount rest + 1 := by rfl
@[simp] theorem cmdJobCount_cons_exec (rest : List NonAdaptiveCmd) :
    cmdJobCount (.exec :: rest) = cmdJobCount rest + 1 := by rfl
@[simp] theorem cmdJobCount_cons_execLong (rest : List NonAdaptiveCmd) :
    cmdJobCount (.execLong :: rest) = cmdJobCount rest := by rfl

@[simp] theorem cmdTeActions_nil : cmdTeActions [] = [] := by rfl
@[simp] theorem cmdTeActions_cons_test (rest : List NonAdaptiveCmd) :
    cmdTeActions (.test :: rest) = .test :: cmdTeActions rest := by rfl
@[simp] theorem cmdTeActions_cons_exec (rest : List NonAdaptiveCmd) :
    cmdTeActions (.exec :: rest) = .exec :: cmdTeActions rest := by rfl
@[simp] theorem cmdTeActions_cons_execLong (rest : List NonAdaptiveCmd) :
    cmdTeActions (.execLong :: rest) = cmdTeActions rest := by rfl

theorem cmdIsPostponing_iff (cmds : List NonAdaptiveCmd) :
    CmdIsPostponing cmds ↔ NonAdaptiveCmd.execLong ∉ cmds := by rfl

@[simp] theorem isTwoPhaseActions_nil : IsTwoPhaseActions [] := by trivial
@[simp] theorem isTwoPhaseActions_cons_test (rest : List AlgAction) :
    IsTwoPhaseActions (.test :: rest) ↔ IsTwoPhaseActions rest := by rfl
@[simp] theorem isTwoPhaseActions_cons_exec (rest : List AlgAction) :
    IsTwoPhaseActions (.exec :: rest) ↔ AlgAction.test ∉ rest := by rfl

theorem cmdIsTwoPhase_iff (cmds : List NonAdaptiveCmd) :
    CmdIsTwoPhase cmds ↔ IsTwoPhaseActions (cmdTeActions cmds) := by rfl

@[simp] theorem evalCmdsExtra_nil (x : ℝ) (d : ℕ) (e : ℝ) (vs : List JobType) :
    evalCmdsExtra x [] d e vs = e + x * (d : ℝ) * ((d : ℝ) + 1) / 2 := by rfl

@[simp] theorem evalCmdsExtra_test_short (x : ℝ) (rest : List NonAdaptiveCmd) (d : ℕ) (e : ℝ)
    (vs : List JobType) :
    evalCmdsExtra x (.test :: rest) d e (.short :: vs) =
      evalCmdsExtra x rest d (e + ((vs.length + 1 + d : ℕ) : ℝ)) vs := by rfl

@[simp] theorem evalCmdsExtra_test_long (x : ℝ) (rest : List NonAdaptiveCmd) (d : ℕ) (e : ℝ)
    (vs : List JobType) :
    evalCmdsExtra x (.test :: rest) d e (.long :: vs) =
      evalCmdsExtra x rest (d + 1) (e + ((vs.length + 1 + d : ℕ) : ℝ)) vs := by rfl

@[simp] theorem evalCmdsExtra_test_nil (x : ℝ) (rest : List NonAdaptiveCmd) (d : ℕ) (e : ℝ) :
    evalCmdsExtra x (.test :: rest) d e [] = evalCmdsExtra x rest d e [] := by rfl

@[simp] theorem evalCmdsExtra_exec_short (x : ℝ) (rest : List NonAdaptiveCmd) (d : ℕ) (e : ℝ)
    (vs : List JobType) :
    evalCmdsExtra x (.exec :: rest) d e (.short :: vs) = evalCmdsExtra x rest d e vs := by rfl

@[simp] theorem evalCmdsExtra_exec_long (x : ℝ) (rest : List NonAdaptiveCmd) (d : ℕ) (e : ℝ)
    (vs : List JobType) :
    evalCmdsExtra x (.exec :: rest) d e (.long :: vs) =
      evalCmdsExtra x rest d (e + x * ((vs.length + 1 + d : ℕ) : ℝ)) vs := by rfl

@[simp] theorem evalCmdsExtra_exec_nil (x : ℝ) (rest : List NonAdaptiveCmd) (d : ℕ) (e : ℝ) :
    evalCmdsExtra x (.exec :: rest) d e [] = evalCmdsExtra x rest d e [] := by rfl

@[simp] theorem evalCmdsExtra_execLong_zero (x : ℝ) (rest : List NonAdaptiveCmd) (e : ℝ)
    (vs : List JobType) :
    evalCmdsExtra x (.execLong :: rest) 0 e vs = evalCmdsExtra x rest 0 e vs := by rfl

@[simp] theorem evalCmdsExtra_execLong_succ (x : ℝ) (rest : List NonAdaptiveCmd) (d' : ℕ)
    (e : ℝ) (vs : List JobType) :
    evalCmdsExtra x (.execLong :: rest) (d' + 1) e vs =
      evalCmdsExtra x rest d' (e + x * ((vs.length + d' + 1 : ℕ) : ℝ)) vs := by rfl

/-- Shifting the accumulated extra cost `e` by `c` shifts `evalCmdsExtra` by `c`. -/
theorem evalCmdsExtra_add_e (x : ℝ) (cmds : List NonAdaptiveCmd) (d : ℕ) (e c : ℝ)
    (vs : List JobType) :
    evalCmdsExtra x cmds d (e + c) vs = evalCmdsExtra x cmds d e vs + c :=
  evalCmdsExtra_shift x cmds d e c vs

/-- Monotonicity of `evalCmdsExtra` in the accumulated extra cost `e`. -/
theorem evalCmdsExtra_mono_e (x : ℝ) (cmds : List NonAdaptiveCmd) (d : ℕ)
    {e₁ e₂ : ℝ} (he : e₁ ≤ e₂) (vs : List JobType) :
    evalCmdsExtra x cmds d e₁ vs ≤ evalCmdsExtra x cmds d e₂ vs := by
  have h : e₂ = e₁ + (e₂ - e₁) := by ring
  rw [h, evalCmdsExtra_add_e]
  linarith

/-- Strict monotonicity of `evalCmdsExtra` in the accumulated extra cost `e`. -/
theorem evalCmdsExtra_strictMono_e (x : ℝ) (cmds : List NonAdaptiveCmd) (d : ℕ)
    {e₁ e₂ : ℝ} (he : e₁ < e₂) (vs : List JobType) :
    evalCmdsExtra x cmds d e₁ vs < evalCmdsExtra x cmds d e₂ vs := by
  have h : e₂ = e₁ + (e₂ - e₁) := by ring
  rw [h, evalCmdsExtra_add_e]
  linarith

theorem ofPostponing_cmds {n : ℕ} (u : Fin n → AlgAction) :
    (NonAdaptiveStrategy.ofPostponing u).cmds =
      (List.finRange n).map fun j => match u j with | .test => .test | .exec => .exec := by rfl

theorem nonAdaptiveAlgCost_eq {n : ℕ} (p x : ℝ) (s : NonAdaptiveStrategy n)
    (v : Fin n → JobType) :
    nonAdaptiveAlgCost p x s v =
      baseCost p n + evalCmdsExtra x s.cmds 0 0 ((List.finRange n).map v) := by rfl

theorem nonAdaptiveRatio_eq {n : ℕ} (p x : ℝ) (s : NonAdaptiveStrategy n)
    (v : Fin n → JobType) :
    nonAdaptiveRatio p x s v = nonAdaptiveAlgCost p x s v / optCost p x v := by rfl

theorem nonAdaptiveWorstRatio_eq {n : ℕ} (p x : ℝ) (s : NonAdaptiveStrategy n) :
    nonAdaptiveWorstRatio p x s =
      Finset.univ.sup' Finset.univ_nonempty (fun v : Fin n → JobType =>
        nonAdaptiveRatio p x s v) := by rfl

theorem postponingWorstRatio_eq {n : ℕ} (p x : ℝ) (u : Fin n → AlgAction) :
    postponingWorstRatio p x u =
      Finset.univ.sup' Finset.univ_nonempty (fun v : Fin n → JobType =>
        competitiveRatio p x u v) := by rfl

theorem nonAdaptivePostponingOptRatio_eq (p x : ℝ) (n : ℕ) :
    nonAdaptivePostponingOptRatio p x n =
      Finset.univ.inf' Finset.univ_nonempty (fun u : Fin n → AlgAction =>
        postponingWorstRatio p x u) := by rfl

theorem nonAdaptiveTwoPhaseOptRatio_eq (p x : ℝ) (n : ℕ) :
    nonAdaptiveTwoPhaseOptRatio p x n =
      Finset.univ.inf' Finset.univ_nonempty (fun a : Fin (n + 1) =>
        postponingWorstRatio p x (twoPhaseStrategy n a.val)) := by rfl

theorem leafRatio_eq (p x : ℝ) (n c d : ℕ) (e : ℝ) :
    leafRatio p x n c d e =
      (baseCost p n + e + x * (d : ℝ) * ((d : ℝ) + 1) / 2) / optCostOfLong p x n (n - c) := by rfl

@[simp] theorem ratio_zero (p x : ℝ) (n c d : ℕ) (e : ℝ) :
    ratio p x n c d e 0 = leafRatio p x n c d e := by
  rw [ratio.eq_def]

theorem ratio_succ_zero (p x : ℝ) (n c f' : ℕ) (e : ℝ) :
    ratio p x n c 0 e (f' + 1) =
      min (max (ratio p x n (c + 1) 0 (e + ((f' + 1 + 0 : ℕ) : ℝ)) f')
               (ratio p x n c 1 (e + ((f' + 1 + 0 : ℕ) : ℝ)) f'))
          (max (ratio p x n (c + 1) 0 e f')
               (ratio p x n c 0 (e + x * ((f' + 1 + 0 : ℕ) : ℝ)) f')) := by
  rw [ratio.eq_def]

theorem ratio_succ_succ (p x : ℝ) (n c d' f' : ℕ) (e : ℝ) :
    ratio p x n c (d' + 1) e (f' + 1) =
      min (min (max (ratio p x n (c + 1) (d' + 1) (e + ((f' + 1 + (d' + 1) : ℕ) : ℝ)) f')
                    (ratio p x n c (d' + 2) (e + ((f' + 1 + (d' + 1) : ℕ) : ℝ)) f'))
               (max (ratio p x n (c + 1) (d' + 1) e f')
                    (ratio p x n c (d' + 1) (e + x * ((f' + 1 + (d' + 1) : ℕ) : ℝ)) f')))
          (ratio p x n c d' (e + x * ((f' + 1 + (d' + 1) : ℕ) : ℝ)) (f' + 1)) := by
  rw [ratio.eq_def]

@[simp] theorem ratio'_zero (p x : ℝ) (n c d : ℕ) (e : ℝ) :
    ratio' p x n c d e 0 = leafRatio p x n c d e := by rfl

theorem ratio'_succ (p x : ℝ) (n c d f' : ℕ) (e : ℝ) :
    ratio' p x n c d e (f' + 1) =
      min (max (ratio' p x n (c + 1) d (e + ((f' + 1 + d : ℕ) : ℝ)) f')
               (ratio' p x n c (d + 1) (e + ((f' + 1 + d : ℕ) : ℝ)) f'))
          (max (ratio' p x n (c + 1) d e f')
               (ratio' p x n c d (e + x * ((f' + 1 + d : ℕ) : ℝ)) f')) := by rfl

@[simp] theorem ratio''_zero (p x : ℝ) (n c d : ℕ) (e : ℝ) :
    ratio'' p x n c d e 0 = leafRatio p x n c d e := by rfl

theorem ratio''_one (p x : ℝ) (n c d : ℕ) (e : ℝ) :
    ratio'' p x n c d e 1 =
      min (ratio'' p x n c (d + 1) (e + ((1 + d : ℕ) : ℝ)) 0)
          (ratio'' p x n c d (e + x * ((1 + d : ℕ) : ℝ)) 0) := by rfl

theorem ratio''_succ_succ (p x : ℝ) (n c d f' : ℕ) (e : ℝ) :
    ratio'' p x n c d e (f' + 2) =
      min (max (ratio'' p x n (c + 1) d (e + ((f' + 2 + d : ℕ) : ℝ)) (f' + 1))
               (ratio'' p x n c (d + 1) (e + ((f' + 2 + d : ℕ) : ℝ)) (f' + 1)))
          (max (ratio'' p x n (c + 1) d e (f' + 1))
               (ratio'' p x n c d (e + x * ((f' + 2 + d : ℕ) : ℝ)) (f' + 1))) := by rfl

@[simp] theorem ratioPhase2_zero (p x : ℝ) (n c d : ℕ) (e : ℝ) :
    ratioPhase2 p x n c d e 0 = leafRatio p x n c d e := by rfl

theorem ratioPhase2_succ (p x : ℝ) (n c d f' : ℕ) (e : ℝ) :
    ratioPhase2 p x n c d e (f' + 1) =
      max (ratioPhase2 p x n (c + 1) d e f')
          (ratioPhase2 p x n c d (e + x * ((f' + 1 + d : ℕ) : ℝ)) f') := by rfl

@[simp] theorem ratioTwoPhase'_zero (p x : ℝ) (n c d : ℕ) (e : ℝ) :
    ratioTwoPhase' p x n c d e 0 = leafRatio p x n c d e := by rfl

theorem ratioTwoPhase'_succ (p x : ℝ) (n c d f' : ℕ) (e : ℝ) :
    ratioTwoPhase' p x n c d e (f' + 1) =
      min (max (ratioTwoPhase' p x n (c + 1) d (e + ((f' + 1 + d : ℕ) : ℝ)) f')
               (ratioTwoPhase' p x n c (d + 1) (e + ((f' + 1 + d : ℕ) : ℝ)) f'))
          (ratioPhase2 p x n c d e (f' + 1)) := by rfl

theorem executedLongRankLB_eq (n c d f : ℕ) :
    executedLongRankLB n c d f =
      ((n - (c + d + f) : ℕ) : ℝ) * ((f : ℝ) + (d : ℝ)) +
        ((n - (c + d + f) : ℕ) : ℝ) * (((n - (c + d + f) : ℕ) : ℝ) + 1) / 2 := by rfl

theorem executedLongRankLB_nonneg (n c d f : ℕ) : 0 ≤ executedLongRankLB n c d f := by
  rw [executedLongRankLB_eq]
  positivity

theorem reachableNode_iff (x : ℝ) (n c d : ℕ) (e : ℝ) (f : ℕ) :
    ReachableNode x n c d e f ↔ c + d + f ≤ n ∧ x * executedLongRankLB n c d f ≤ e := by rfl

theorem ReachableNode.sum_le {x : ℝ} {n c d f : ℕ} {e : ℝ} (h : ReachableNode x n c d e f) :
    c + d + f ≤ n := by exact h.1

theorem ReachableNode.rankLB_le {x : ℝ} {n c d f : ℕ} {e : ℝ} (h : ReachableNode x n c d e f) :
    x * executedLongRankLB n c d f ≤ e := by exact h.2

theorem ReachableNode.e_nonneg {x : ℝ} (hx : 0 ≤ x) {n c d f : ℕ} {e : ℝ}
    (h : ReachableNode x n c d e f) : 0 ≤ e := by
  have h1 := executedLongRankLB_nonneg n c d f
  have h2 := h.rankLB_le
  nlinarith

end Papers.arxiv_2005_03394
