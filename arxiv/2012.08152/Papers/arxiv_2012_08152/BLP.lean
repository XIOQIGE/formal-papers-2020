module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artem Fomin, Boris Goldengorin, "An
   efficient model for the preemptive single machine scheduling of equal-length jobs",
   arXiv:2012.08152, https://arxiv.org/abs/2012.08152. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Scheduling.Preemptive.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.WithBot

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Boolean Linear Programming Model and Flexibility for Equal-Length Preemptive Scheduling

Formalization of Sections 3 and 6 of Fomin and Goldengorin, *"An efficient model for the
preemptive single machine scheduling of equal-length jobs"* (`arXiv:2012.08152`), under standard
Lean axioms:

1. **Scheduling instances and completion times**: `EqualLengthInstance`, horizon `T = n * p`,
   1-indexed slot completion `noIdleCompletionSlot` (bridged to
   `PreemptiveScheduling.PreemptiveSchedule.completionTime`), and total weighted completion time
   `noIdleTWCT`.
2. **Valid execution windows, extended-real weights, and Big-$M$ equivalence**:
   `IsValidPartSlot`, `blpWeight`, `bigMWeight`, and the finite Big-$M$ equivalence theorem
   proving that any $M$ strictly exceeding the total weight bound separates valid Boolean schedules
   from infeasible slot assignments.
3. **Interval subsets $\mathcal{T}_{ab}$, BLP constraints, and LP relaxation**: `tSubset`,
   `LPFeasible`, `BLPFeasible`, `lpObjective`, and the LP relaxation lower bound.
4. **Two-way bijection between BLP solutions and structured schedules**:
   `IsStructuredEqualLengthSchedule`, `scheduleToBLP`, `blpToSchedule`, objective preservation,
   and mutual invertibility.
5. **Model flexibility (Section 6)**: separable nondecreasing objectives (including Total Weighted
   Tardiness and Weighted Number of Tardy Jobs), hard deadlines, and maintenance/unavailability
   column omission with remapped wall-clock completion weights.
-/

namespace Papers.arxiv_2012_08152

open scoped BigOperators

public section

/-! ### Section 3.1: Instances, Horizon, and No-Idle Completion Times -/

/-- Instance of the preemptive single-machine scheduling problem with equal processing times
$1 \mid \mathrm{pmtn}; p_j = p; r_j \mid \sum w_j C_j$, using 1-indexed earliest intervals
$r_j \ge 1$ on the discrete time grid $\{1, \dots, np\}$. -/
structure EqualLengthInstance where
  /-- Number of jobs $n$. -/
  n : ℕ
  /-- Common integer processing time $p$. -/
  p : ℕ
  /-- At least one job is present. -/
  hn : 0 < n
  /-- Common processing time is positive. -/
  hp : 0 < p
  /-- 1-indexed release interval $r_j \in \{1, \dots, np\}$ of each job $j$. -/
  r : Fin n → ℕ
  /-- Each release date is at least the first unit interval $1$. -/
  hr : ∀ j : Fin n, 1 ≤ r j
  /-- Priority weight $w_j$ of each job $j$. -/
  w : Fin n → ℕ

/-- Total discrete scheduling horizon $T = np$. -/
@[expose] def EqualLengthInstance.horizon (inst : EqualLengthInstance) : ℕ :=
  inst.n * inst.p

lemma EqualLengthInstance.horizon_def (inst : EqualLengthInstance) :
    inst.horizon = inst.n * inst.p :=
  rfl

/-- The discrete horizon $T = np$ is strictly positive. -/
lemma EqualLengthInstance.horizon_pos (inst : EqualLengthInstance) : 0 < inst.horizon :=
  Nat.mul_pos inst.hn inst.hp

/-- Processing time $p$ does not exceed the horizon $T = np$. -/
lemma EqualLengthInstance.p_le_horizon (inst : EqualLengthInstance) : inst.p ≤ inst.horizon := by
  simpa [EqualLengthInstance.horizon] using Nat.le_mul_of_pos_left inst.p inst.hn

/-- 1-indexed completion slot of job `j` in a no-idle discrete schedule `f : Fin T → Fin n`
(largest `t.val + 1` with `f t = j`, or `0` if `j` is never scheduled). -/
@[expose] noncomputable def noIdleCompletionSlot {T n : ℕ} (f : Fin T → Fin n) (j : Fin n) : ℕ :=
  PreemptiveScheduling.unitCompletionSlot (PreemptiveScheduling.ofNoIdleMap f) j

lemma noIdleCompletionSlot_def {T n : ℕ} (f : Fin T → Fin n) (j : Fin n) :
    noIdleCompletionSlot f j =
      PreemptiveScheduling.unitCompletionSlot (PreemptiveScheduling.ofNoIdleMap f) j :=
  rfl

/-- Continuous-time `PreemptiveSchedule` completion time of `ofNoIdleMap f` agrees with
`(noIdleCompletionSlot f j : ℝ)`. -/
theorem completionTime_ofNoIdleMap {T n : ℕ} (f : Fin T → Fin n) (j : Fin n) :
    (PreemptiveScheduling.ofUnitList (PreemptiveScheduling.ofNoIdleMap f)).completionTime j =
      (noIdleCompletionSlot f j : ℝ) := by
  rw [PreemptiveScheduling.completionTime_ofUnitList, noIdleCompletionSlot_def]

private lemma ofNoIdleMap_eq_map_finRange {T n : ℕ} (f : Fin T → Fin n) :
    PreemptiveScheduling.ofNoIdleMap f = (List.finRange T).map (fun t ↦ some (f t)) := by
  refine List.ext_getElem (by simp [PreemptiveScheduling.ofNoIdleMap_length]) fun i hi1 hi2 ↦ ?_
  have hiT : i < T := by simpa using hi2
  rw [PreemptiveScheduling.ofNoIdleMap_getElem f hiT]
  simp

private lemma filterMap_zipIdx_ofNoIdleMap {T n : ℕ} (f : Fin T → Fin n) (j : Fin n) :
    ((PreemptiveScheduling.ofNoIdleMap f).zipIdx 1).filterMap
        (fun ⟨oj, t⟩ ↦ @ite (Option ℕ) (oj = some j) (Classical.propDecidable _) (some t) none) =
      ((List.finRange T).filter (fun t : Fin T ↦ decide (f t = j))).map (fun t ↦ t.val + 1) := by
  have haux : ∀ (k : ℕ) (L : List (Fin T)),
      ((L.map fun t ↦ some (f t)).zipIdx (k + 1)).filterMap
          (fun ⟨oj, idx⟩ ↦
            @ite (Option ℕ) (oj = some j) (Classical.propDecidable _) (some idx) none) =
        ((L.zipIdx (k + 1)).filter (fun p ↦ decide (f p.1 = j))).map Prod.snd := by
    intro k L
    induction L generalizing k with
    | nil => simp
    | cons t L ih =>
      rw [List.map_cons, List.zipIdx_cons, List.filterMap_cons, List.zipIdx_cons,
        List.filter_cons]
      by_cases hft : f t = j
      · simp [hft, ih (k + 1)]
      · simp [hft, ih (k + 1)]
  rw [ofNoIdleMap_eq_map_finRange, haux 0]
  have hzip : (List.finRange T).zipIdx 1 =
      (List.finRange T).map (fun t : Fin T ↦ (t, t.val + 1)) := by
    refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
    simp [Nat.add_comm]
  rw [hzip]
  generalize List.finRange T = L
  induction L with
  | nil => simp
  | cons t L ih =>
    rw [List.map_cons, List.filter_cons, List.filter_cons]
    by_cases hft : f t = j <;> simp [hft, ih]

private lemma filter_finRange_sorted {T : ℕ} (P : Fin T → Bool) :
    ((List.finRange T).filter P).Pairwise (· < ·) := by
  refine List.Pairwise.filter P ?_
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simpa using hij

/-- If `f t = j`, then `t.val + 1 ≤ noIdleCompletionSlot f j`. -/
lemma le_noIdleCompletionSlot_of_eq {T n : ℕ} {f : Fin T → Fin n} {j : Fin n} {t : Fin T}
    (ht : f t = j) : t.val + 1 ≤ noIdleCompletionSlot f j := by
  rw [noIdleCompletionSlot_def, PreemptiveScheduling.unitCompletionSlot_def,
    filterMap_zipIdx_ofNoIdleMap]
  set L := (List.finRange T).filter (fun s : Fin T ↦ decide (f s = j))
  have hmem : t ∈ L := by
    simp [L, ht]
  have hne : L ≠ [] := List.ne_nil_of_mem hmem
  have hsorted : L.Pairwise (· < ·) := filter_finRange_sorted _
  have hle : t ≤ L.getLast hne := by
    by_cases heq : t = L.getLast hne
    · subst heq; exact le_rfl
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
      have hlen : i < L.length - 1 := by
        have hlt : i ≤ L.length - 1 := Nat.le_sub_one_of_lt hi
        refine Nat.lt_of_le_of_ne hlt fun hEq ↦ heq ?_
        rw [List.getLast_eq_getElem hne]
        congr 1
      have hpair := (List.pairwise_iff_getElem.mp hsorted) i (L.length - 1) hi
        (Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos) hlen
      rw [← List.getLast_eq_getElem hne] at hpair
      exact le_of_lt hpair
  rw [List.getLast?_map, List.getLast?_eq_some_getLast hne]
  simpa using Nat.succ_le_succ hle

/-- If `f t = j` and no later slot schedules `j`, then `noIdleCompletionSlot f j = t.val + 1`. -/
theorem noIdleCompletionSlot_eq_of_isGreatest {T n : ℕ} {f : Fin T → Fin n} {j : Fin n} {t : Fin T}
    (ht : f t = j) (hmax : ∀ t' : Fin T, f t' = j → t' ≤ t) :
    noIdleCompletionSlot f j = t.val + 1 := by
  refine le_antisymm ?_ (le_noIdleCompletionSlot_of_eq ht)
  rw [noIdleCompletionSlot_def, PreemptiveScheduling.unitCompletionSlot_def,
    filterMap_zipIdx_ofNoIdleMap]
  set L := (List.finRange T).filter (fun s : Fin T ↦ decide (f s = j))
  cases hlast : (L.map fun s : Fin T ↦ s.val + 1).getLast? with
  | none => simp
  | some v =>
    have hv : v ∈ L.map (fun s : Fin T ↦ s.val + 1) := List.mem_of_getLast? hlast
    rcases List.mem_map.mp hv with ⟨s, hs, rfl⟩
    have hfs : f s = j := by
      simp only [L, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hs
      exact hs
    simpa using Nat.succ_le_succ (hmax s hfs)

/-- Total weighted completion time $\sum_{j=1}^n w_j C_j$ of a no-idle schedule `f`. -/
@[expose] noncomputable def noIdleTWCT (inst : EqualLengthInstance)
    (f : Fin inst.horizon → Fin inst.n) : ℕ :=
  ∑ j : Fin inst.n, inst.w j * noIdleCompletionSlot f j

lemma noIdleTWCT_def (inst : EqualLengthInstance) (f : Fin inst.horizon → Fin inst.n) :
    noIdleTWCT inst f = ∑ j : Fin inst.n, inst.w j * noIdleCompletionSlot f j :=
  rfl

/-! ### Section 3.2: Valid Part-Slot Windows and Big-M Equivalence -/

/-- Valid execution window for job `j`'s `(k + 1)`-th part in slot `t + 1`:
$r_j + k \le t + 1 \le T - p + (k + 1)$, unifying parts $1, \dots, p-1$ and $p$
(matching `main.tex` Section 3 lines 286–295 and Table 1). -/
@[expose] def IsValidPartSlot (inst : EqualLengthInstance) (j : Fin inst.n) (k : Fin inst.p)
    (t : Fin inst.horizon) : Prop :=
  inst.r j + k.val ≤ t.val + 1 ∧ t.val + 1 ≤ inst.horizon - inst.p + (k.val + 1)

lemma isValidPartSlot_def (inst : EqualLengthInstance) (j : Fin inst.n) (k : Fin inst.p)
    (t : Fin inst.horizon) :
    IsValidPartSlot inst j k t =
      (inst.r j + k.val ≤ t.val + 1 ∧ t.val + 1 ≤ inst.horizon - inst.p + (k.val + 1)) :=
  rfl

@[simp]
lemma isValidPartSlot_iff (inst : EqualLengthInstance) (j : Fin inst.n) (k : Fin inst.p)
    (t : Fin inst.horizon) :
    IsValidPartSlot inst j k t ↔
      inst.r j + k.val ≤ t.val + 1 ∧ t.val + 1 ≤ inst.horizon - inst.p + (k.val + 1) :=
  Iff.rfl

instance (inst : EqualLengthInstance) (j : Fin inst.n) (k : Fin inst.p) (t : Fin inst.horizon) :
    Decidable (IsValidPartSlot inst j k t) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- For the final part $k = p - 1$, `IsValidPartSlot` simplifies to $r_j + p - 1 \le t + 1$. -/
lemma isValidPartSlot_last_iff (inst : EqualLengthInstance) (j : Fin inst.n) (k : Fin inst.p)
    (hk : k.val + 1 = inst.p) (t : Fin inst.horizon) :
    IsValidPartSlot inst j k t ↔ inst.r j + k.val ≤ t.val + 1 := by
  rw [isValidPartSlot_iff, hk]
  have hpT : inst.p ≤ inst.horizon := inst.p_le_horizon
  have ht : t.val + 1 ≤ inst.horizon := t.isLt
  omega

/-- Extended-real BLP objective weight $w_{jkt} \in \mathbb{R} \cup \{\infty\}$
(`main.tex` lines 287–294). -/
@[expose] noncomputable def blpWeight (inst : EqualLengthInstance) (j : Fin inst.n)
    (k : Fin inst.p) (t : Fin inst.horizon) : WithTop ℝ :=
  if IsValidPartSlot inst j k t then
    ↑(if k.val + 1 = inst.p then (inst.w j * (t.val + 1) : ℝ) else 0)
  else
    ⊤

lemma blpWeight_def (inst : EqualLengthInstance) (j : Fin inst.n)
    (k : Fin inst.p) (t : Fin inst.horizon) :
    blpWeight inst j k t =
      if IsValidPartSlot inst j k t then
        ↑(if k.val + 1 = inst.p then (inst.w j * (t.val + 1) : ℝ) else 0)
      else
        ⊤ :=
  rfl

/-- Finite Big-$M$ BLP weight replacing $\infty$ with a large penalty $M \in \mathbb{R}$
(`main.tex` line 338). -/
@[expose] def bigMWeight (inst : EqualLengthInstance) (M : ℝ) (j : Fin inst.n) (k : Fin inst.p)
    (t : Fin inst.horizon) : ℝ :=
  if IsValidPartSlot inst j k t then
    if k.val + 1 = inst.p then (inst.w j * (t.val + 1) : ℝ) else 0
  else
    M

/-- Exact integer BLP objective $\sum_{j,k,t} w'_{jkt} x_{jkt}$ over valid cells. -/
@[expose] def blpObjective (inst : EqualLengthInstance)
    (x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ) : ℕ :=
  ∑ j : Fin inst.n, ∑ k : Fin inst.p, ∑ t : Fin inst.horizon,
    (if k.val + 1 = inst.p then inst.w j * (t.val + 1) else 0) * x j k t

lemma blpObjective_def (inst : EqualLengthInstance)
    (x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ) :
    blpObjective inst x =
      ∑ j : Fin inst.n, ∑ k : Fin inst.p, ∑ t : Fin inst.horizon,
        (if k.val + 1 = inst.p then inst.w j * (t.val + 1) else 0) * x j k t :=
  rfl

/-- Extended-real BLP objective $\sum_{j,k,t} w_{jkt} x_{jkt}$ in `WithTop ℝ`. -/
@[expose] noncomputable def blpExtObjective (inst : EqualLengthInstance)
    (x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ) : WithTop ℝ :=
  ∑ j : Fin inst.n, ∑ k : Fin inst.p, ∑ t : Fin inst.horizon,
    x j k t • blpWeight inst j k t

/-- Big-$M$ finite BLP objective $\sum_{j,k,t} w^{(M)}_{jkt} x_{jkt}$ in `ℝ`. -/
@[expose] def bigMObjective (inst : EqualLengthInstance) (M : ℝ)
    (x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ) : ℝ :=
  ∑ j : Fin inst.n, ∑ k : Fin inst.p, ∑ t : Fin inst.horizon,
    bigMWeight inst M j k t * (x j k t : ℝ)

private lemma sum_withTop_ne_top_iff {ι : Type*} (s : Finset ι) (g : ι → WithTop ℝ) :
    (∑ i ∈ s, g i) ≠ ⊤ ↔ ∀ i ∈ s, g i ≠ ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ne_eq, WithTop.add_eq_top, not_or]
    simp [ih]

/-- Extended-real objective is finite iff every active Boolean variable lies in its valid window. -/
theorem blpExtObjective_ne_top_iff (inst : EqualLengthInstance)
    {x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ} (hbool : ∀ j k t, x j k t ≤ 1) :
    blpExtObjective inst x ≠ ⊤ ↔ ∀ j k t, x j k t = 1 → IsValidPartSlot inst j k t := by
  simp only [blpExtObjective, sum_withTop_ne_top_iff, Finset.mem_univ, forall_true_left]
  refine ⟨fun h j k t hx1 ↦ ?_, fun h j k t ↦ ?_⟩
  · have hne := h j k t
    rw [hx1, one_nsmul, blpWeight] at hne
    by_contra hinvalid
    rw [ite_eq_right_iff.mpr (fun hv ↦ absurd hv hinvalid)] at hne
    exact hne rfl
  · by_cases hx0 : x j k t = 0
    · simp [hx0]
    · have hx1 : x j k t = 1 := by have := hbool j k t; omega
      rw [hx1, one_nsmul, blpWeight, ite_eq_left_iff.mpr (fun hnv ↦ absurd (h j k t hx1) hnv)]
      exact WithTop.coe_ne_top

/-- On valid Boolean assignments, extended-real and Big-$M$ objectives equal `blpObjective`. -/
theorem bigMObjective_eq_blpObjective (inst : EqualLengthInstance) (M : ℝ)
    {x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ}
    (hvalid : ∀ j k t, x j k t ≠ 0 → IsValidPartSlot inst j k t) :
    bigMObjective inst M x = (blpObjective inst x : ℝ) := by
  simp only [bigMObjective, blpObjective, Nat.cast_sum, Nat.cast_mul]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
    Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases hx0 : x j k t = 0
  · simp [hx0]
  · rw [bigMWeight, ite_eq_left_iff.mpr (fun hnv ↦ absurd (hvalid j k t hx0) hnv)]
    split_ifs <;> simp

/-- Any invalid Boolean assignment incurs Big-$M$ objective at least $M$ whenever $0 \le M$. -/
theorem bigMObjective_ge_of_invalid (inst : EqualLengthInstance) {M : ℝ} (hM : 0 ≤ M)
    {x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ}
    {j₀ : Fin inst.n} {k₀ : Fin inst.p} {t₀ : Fin inst.horizon}
    (hx₀ : x j₀ k₀ t₀ = 1) (hinv : ¬ IsValidPartSlot inst j₀ k₀ t₀) :
    M ≤ bigMObjective inst M x := by
  have hnonneg : ∀ (j : Fin inst.n) (k : Fin inst.p) (t : Fin inst.horizon),
      0 ≤ bigMWeight inst M j k t * (x j k t : ℝ) := by
    intro j k t
    refine mul_nonneg ?_ (Nat.cast_nonneg _)
    unfold bigMWeight
    split_ifs <;> positivity
  have h1 : bigMWeight inst M j₀ k₀ t₀ * (x j₀ k₀ t₀ : ℝ) ≤
      ∑ t : Fin inst.horizon, bigMWeight inst M j₀ k₀ t * (x j₀ k₀ t : ℝ) :=
    Finset.single_le_sum (fun t _ ↦ hnonneg j₀ k₀ t) (Finset.mem_univ t₀)
  have h2 : ∑ t : Fin inst.horizon, bigMWeight inst M j₀ k₀ t * (x j₀ k₀ t : ℝ) ≤
      ∑ k : Fin inst.p, ∑ t : Fin inst.horizon, bigMWeight inst M j₀ k t * (x j₀ k t : ℝ) :=
    Finset.single_le_sum (fun k _ ↦ Finset.sum_nonneg fun t _ ↦ hnonneg j₀ k t)
      (Finset.mem_univ k₀)
  have h3 : ∑ k : Fin inst.p, ∑ t : Fin inst.horizon, bigMWeight inst M j₀ k t * (x j₀ k t : ℝ) ≤
      bigMObjective inst M x :=
    Finset.single_le_sum
      (fun j _ ↦ Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun t _ ↦ hnonneg j k t)
      (Finset.mem_univ j₀)
  have hval : bigMWeight inst M j₀ k₀ t₀ * (x j₀ k₀ t₀ : ℝ) = M := by
    rw [bigMWeight, ite_eq_right_iff.mpr (fun hv ↦ absurd hv hinv), hx₀, Nat.cast_one, mul_one]
  linarith

/-! ### Section 3.3: Interval Subsets $\mathcal{T}_{ab}$, BLP Constraints, and LP Relaxation -/

/-- Periodic interval subset $\mathcal{T}_{ab} \subseteq \{1, \dots, T\}$ (`main.tex` line 297):
empty when $b = p$ and $a = n$, and $\{b, b + p, \dots, b + (a - 1)p\}$ otherwise. -/
@[expose] def tSubset (inst : EqualLengthInstance) (a : Fin inst.n) (b : Fin inst.p) :
    Finset (Fin inst.horizon) :=
  if b.val + 1 = inst.p ∧ a.val + 1 = inst.n then
    ∅
  else
    Finset.univ.filter fun t : Fin inst.horizon ↦
      ∃ m ∈ Finset.Iic a.val, t.val + 1 = (b.val + 1) + m * inst.p

lemma tSubset_def (inst : EqualLengthInstance) (a : Fin inst.n) (b : Fin inst.p) :
    tSubset inst a b =
      if b.val + 1 = inst.p ∧ a.val + 1 = inst.n then
        ∅
      else
        Finset.univ.filter fun t : Fin inst.horizon ↦
          ∃ m ∈ Finset.Iic a.val, t.val + 1 = (b.val + 1) + m * inst.p :=
  rfl

@[simp]
lemma mem_tSubset_iff (inst : EqualLengthInstance) (a : Fin inst.n) (b : Fin inst.p)
    (t : Fin inst.horizon) :
    t ∈ tSubset inst a b ↔
      ¬ (b.val + 1 = inst.p ∧ a.val + 1 = inst.n) ∧
        ∃ m : ℕ, m ≤ a.val ∧ t.val + 1 = (b.val + 1) + m * inst.p := by
  unfold tSubset
  split_ifs with h
  · simp [h]
  · simp [h]

/-- Every slot in $\mathcal{T}_{ab}$ is strictly prior to the horizon $T$, so $t + 1$ lies
in $\{1, \dots, T\}$. -/
lemma succ_lt_horizon_of_mem_tSubset {inst : EqualLengthInstance} {a : Fin inst.n} {b : Fin inst.p}
    {t : Fin inst.horizon} (ht : t ∈ tSubset inst a b) : t.val + 1 < inst.horizon := by
  rw [mem_tSubset_iff] at ht
  rcases ht with ⟨hne, m, hma, hteq⟩
  have ha : a.val + 1 ≤ inst.n := a.isLt
  have hb : b.val + 1 ≤ inst.p := b.isLt
  have hT : inst.horizon = inst.n * inst.p := rfl
  have hn1 : inst.n - 1 + 1 = inst.n := Nat.sub_add_cancel inst.hn
  have hsub : (inst.n - 1) * inst.p + inst.p = inst.n * inst.p := by
    calc
      (inst.n - 1) * inst.p + inst.p = (inst.n - 1 + 1) * inst.p := by ring
      _ = inst.n * inst.p := by rw [hn1]
  by_cases ha_eq : a.val + 1 = inst.n
  · have hb_lt : b.val + 1 < inst.p := Nat.lt_of_le_of_ne hb fun hbp ↦ hne ⟨hbp, ha_eq⟩
    have hm_le : m ≤ inst.n - 1 := by omega
    have hmul : m * inst.p ≤ (inst.n - 1) * inst.p := Nat.mul_le_mul_right inst.p hm_le
    omega
  · have hm_lt : m + 1 < inst.n := by omega
    have hm_le : m + 1 ≤ inst.n - 1 := Nat.le_sub_one_of_lt hm_lt
    have hmul : (m + 1) * inst.p ≤ (inst.n - 1) * inst.p := Nat.mul_le_mul_right inst.p hm_le
    have hmul' : (m + 1) * inst.p = m * inst.p + inst.p := Nat.succ_mul m inst.p
    omega

/-- Linear Programming (LP) relaxation feasibility of the BLP model (`main.tex` lines 307–312,
340): assignment constraints (1)–(2), precedence/gap constraints (3) over all $\mathcal{T}_{ab}$,
nonnegativity (4-LP), and valid-window support. -/
@[expose] def LPFeasible (inst : EqualLengthInstance)
    (x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ) : Prop :=
  (∀ j k, ∑ t : Fin inst.horizon, x j k t = 1) ∧
  (∀ t, ∑ j : Fin inst.n, ∑ k : Fin inst.p, x j k t = 1) ∧
  (∀ (j : Fin inst.n) (k : Fin inst.p) (hk : k.val + 1 < inst.p) (a : Fin inst.n) (b : Fin inst.p),
    ∑ t ∈ tSubset inst a b,
        (if h : t.val + 1 < inst.horizon then x j ⟨k.val + 1, hk⟩ ⟨t.val + 1, h⟩ else 0) ≤
      ∑ t ∈ tSubset inst a b, x j k t) ∧
  (∀ j k t, 0 ≤ x j k t) ∧
  (∀ j k t, 0 < x j k t → IsValidPartSlot inst j k t)

/-- Unfolding equivalence for `LPFeasible`. -/
lemma lpFeasible_iff (inst : EqualLengthInstance)
    (x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ) :
    LPFeasible inst x ↔
      (∀ j k, ∑ t : Fin inst.horizon, x j k t = 1) ∧
      (∀ t, ∑ j : Fin inst.n, ∑ k : Fin inst.p, x j k t = 1) ∧
      (∀ (j : Fin inst.n) (k : Fin inst.p) (hk : k.val + 1 < inst.p)
        (a : Fin inst.n) (b : Fin inst.p),
        ∑ t ∈ tSubset inst a b,
            (if h : t.val + 1 < inst.horizon then x j ⟨k.val + 1, hk⟩ ⟨t.val + 1, h⟩ else 0) ≤
          ∑ t ∈ tSubset inst a b, x j k t) ∧
      (∀ j k t, 0 ≤ x j k t) ∧
      (∀ j k t, 0 < x j k t → IsValidPartSlot inst j k t) :=
  Iff.rfl

/-- Boolean Linear Programming (BLP) feasibility (`main.tex` lines 307–313). -/
@[expose] def BLPFeasible (inst : EqualLengthInstance)
    (x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ) : Prop :=
  LPFeasible inst (fun j k t ↦ (x j k t : ℝ)) ∧ ∀ j k t, x j k t ≤ 1

/-- Unfolding equivalence for `BLPFeasible`. -/
lemma blpFeasible_iff (inst : EqualLengthInstance)
    (x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ) :
    BLPFeasible inst x ↔
      LPFeasible inst (fun j k t ↦ (x j k t : ℝ)) ∧ ∀ j k t, x j k t ≤ 1 :=
  Iff.rfl

/-- Linear objective function of the LP relaxation (`main.tex` line 306). -/
@[expose] def lpObjective (inst : EqualLengthInstance)
    (x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ) : ℝ :=
  ∑ j : Fin inst.n, ∑ k : Fin inst.p, ∑ t : Fin inst.horizon,
    (if k.val + 1 = inst.p then (inst.w j * (t.val + 1) : ℝ) else 0) * x j k t

lemma lpObjective_def (inst : EqualLengthInstance)
    (x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ) :
    lpObjective inst x =
      ∑ j : Fin inst.n, ∑ k : Fin inst.p, ∑ t : Fin inst.horizon,
        (if k.val + 1 = inst.p then (inst.w j * (t.val + 1) : ℝ) else 0) * x j k t :=
  rfl

/-- Every BLP-feasible solution is LP-feasible. -/
theorem BLPFeasible.lpFeasible {inst : EqualLengthInstance}
    {x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ} (hx : BLPFeasible inst x) :
    LPFeasible inst (fun j k t ↦ (x j k t : ℝ)) :=
  hx.1

/-- The LP objective on a Boolean vector equals the integer BLP objective. -/
theorem lpObjective_cast_eq_blpObjective (inst : EqualLengthInstance)
    (x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ) :
    lpObjective inst (fun j k t ↦ (x j k t : ℝ)) = (blpObjective inst x : ℝ) := by
  simp [lpObjective, blpObjective]

/-- LP relaxation lower bound: if $x^\star$ minimizes `lpObjective` over `LPFeasible inst`, then
`lpObjective inst xStar ≤ (blpObjective inst x : ℝ)` for every `BLPFeasible inst x`. -/
theorem lp_relaxation_lower_bound {inst : EqualLengthInstance}
    {xStar : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ}
    (hopt : ∀ x', LPFeasible inst x' → lpObjective inst xStar ≤ lpObjective inst x')
    {x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ} (hx : BLPFeasible inst x) :
    lpObjective inst xStar ≤ (blpObjective inst x : ℝ) := by
  rw [← lpObjective_cast_eq_blpObjective]
  exact hopt _ hx.lpFeasible

/-- Upper bound on the BLP objective of any feasible solution (`main.tex` line 338). -/
theorem blpObjective_le_bound {inst : EqualLengthInstance}
    {x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ} (hx : BLPFeasible inst x) :
    (blpObjective inst x : ℝ) ≤ ∑ j : Fin inst.n, (inst.w j * inst.horizon : ℝ) := by
  rw [← lpObjective_cast_eq_blpObjective]
  unfold lpObjective
  refine Finset.sum_le_sum fun j _ ↦ ?_
  let kLast : Fin inst.p := ⟨inst.p - 1, Nat.sub_lt inst.hp Nat.one_pos⟩
  have hkLast : kLast.val + 1 = inst.p := Nat.sub_add_cancel inst.hp
  have hsum_k :
      (∑ k : Fin inst.p, ∑ t : Fin inst.horizon,
          (if k.val + 1 = inst.p then (inst.w j * (t.val + 1) : ℝ) else 0) * (x j k t : ℝ)) =
        ∑ t : Fin inst.horizon, (inst.w j * (t.val + 1) : ℝ) * (x j kLast t : ℝ) := by
    rw [Finset.sum_eq_single kLast]
    · simp [hkLast]
    · intro k _ hkne
      have hne : k.val + 1 ≠ inst.p := by
        intro heq
        apply hkne
        ext
        omega
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ kLast) hmem
  rw [hsum_k]
  calc
    ∑ t : Fin inst.horizon, (inst.w j * (t.val + 1) : ℝ) * (x j kLast t : ℝ)
        ≤ ∑ t : Fin inst.horizon, (inst.w j * inst.horizon : ℝ) * (x j kLast t : ℝ) := by
          refine Finset.sum_le_sum fun t _ ↦ ?_
          have ht : (t.val + 1 : ℝ) ≤ (inst.horizon : ℝ) := by exact_mod_cast t.isLt
          gcongr
    _ = (inst.w j * inst.horizon : ℝ) * ∑ t : Fin inst.horizon, (x j kLast t : ℝ) := by
          rw [← Finset.mul_sum]
    _ = (inst.w j * inst.horizon : ℝ) := by
          rw [hx.1.1 j kLast, mul_one]

/-- Big-$M$ equivalence theorem (`main.tex` line 338): whenever $M > \sum_j w_j T$, a Boolean
assignment $x$ has finite extended-real objective iff it respects valid windows, in which case its
Big-$M$ objective equals `blpObjective inst x`, whereas any invalid Boolean assignment has Big-$M$
objective strictly greater than every BLP-feasible solution. -/
theorem bigM_equivalence {inst : EqualLengthInstance} {M : ℝ}
    (hM : ∑ j : Fin inst.n, (inst.w j * inst.horizon : ℝ) < M) :
    (∀ x, (∀ j k t, x j k t ≤ 1) →
      (blpExtObjective inst x ≠ ⊤ ↔ ∀ j k t, x j k t = 1 → IsValidPartSlot inst j k t)) ∧
    (∀ x, (∀ j k t, x j k t ≤ 1) → (∀ j k t, x j k t = 1 → IsValidPartSlot inst j k t) →
      bigMObjective inst M x = (blpObjective inst x : ℝ)) ∧
    (∀ x xFeas, (∀ j k t, x j k t ≤ 1) →
      (∃ j₀ k₀ t₀, x j₀ k₀ t₀ = 1 ∧ ¬ IsValidPartSlot inst j₀ k₀ t₀) →
      BLPFeasible inst xFeas →
      bigMObjective inst M xFeas < bigMObjective inst M x) := by
  have hM_nonneg : 0 ≤ M := by
    have hsum_nonneg : 0 ≤ ∑ j : Fin inst.n, (inst.w j * inst.horizon : ℝ) :=
      Finset.sum_nonneg fun j _ ↦ by positivity
    linarith
  refine ⟨fun x hbool ↦ blpExtObjective_ne_top_iff inst hbool, ?_, ?_⟩
  · intro x hbool hval
    refine bigMObjective_eq_blpObjective inst M fun j k t hx0 ↦ hval j k t ?_
    have := hbool j k t
    omega
  · intro x xFeas _ ⟨j₀, k₀, t₀, hx₀, hinv⟩ hfeas
    have hvalidFeas : ∀ j k t, xFeas j k t ≠ 0 → IsValidPartSlot inst j k t := by
      intro j k t hne
      have hpos : (0 : ℝ) < (xFeas j k t : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
      exact hfeas.1.2.2.2.2 j k t hpos
    rw [bigMObjective_eq_blpObjective inst M hvalidFeas]
    have h1 := blpObjective_le_bound hfeas
    have h2 := bigMObjective_ge_of_invalid inst hM_nonneg hx₀ hinv
    linarith

/-! ### Section 3.4: Two-Way Equivalence Between BLP Solutions and Structured Schedules -/

/-- Structural characterization of schedules captured by the BLP model (`main.tex` Corollary 2.2
and Section 3):
1. Each job `j` receives `p` unit intervals;
2. No job is scheduled before its 1-indexed release date `r j`;
3. Between any two consecutive unit intervals `t₁ < t₂` of job `j`, the number of intervening
   intervals `t₂ - t₁ - 1` is `0` or a multiple of `p`. -/
@[expose] def IsStructuredEqualLengthSchedule (inst : EqualLengthInstance)
    (f : Fin inst.horizon → Fin inst.n) : Prop :=
  (∀ j : Fin inst.n, (Finset.univ.filter fun t : Fin inst.horizon ↦ f t = j).card = inst.p) ∧
  (∀ t : Fin inst.horizon, inst.r (f t) ≤ t.val + 1) ∧
  (∀ (j : Fin inst.n) (t₁ t₂ : Fin inst.horizon),
    t₁ < t₂ → f t₁ = j → f t₂ = j → (∀ t : Fin inst.horizon, t₁ < t → t < t₂ → f t ≠ j) →
    inst.p ∣ (t₂.val - t₁.val - 1))

/-- Unfolding equivalence for `IsStructuredEqualLengthSchedule`. -/
lemma isStructuredEqualLengthSchedule_iff (inst : EqualLengthInstance)
    (f : Fin inst.horizon → Fin inst.n) :
    IsStructuredEqualLengthSchedule inst f ↔
      (∀ j : Fin inst.n, (Finset.univ.filter fun t : Fin inst.horizon ↦ f t = j).card = inst.p) ∧
      (∀ t : Fin inst.horizon, inst.r (f t) ≤ t.val + 1) ∧
      (∀ (j : Fin inst.n) (t₁ t₂ : Fin inst.horizon),
        t₁ < t₂ → f t₁ = j → f t₂ = j → (∀ t : Fin inst.horizon, t₁ < t → t < t₂ → f t ≠ j) →
        inst.p ∣ (t₂.val - t₁.val - 1)) :=
  Iff.rfl

private def jobSlots (inst : EqualLengthInstance) (f : Fin inst.horizon → Fin inst.n)
    (j : Fin inst.n) : Finset (Fin inst.horizon) :=
  Finset.univ.filter fun t : Fin inst.horizon ↦ f t = j

/-- Sorted list of execution slots assigned to job `j` in schedule `f`. -/
def sortedJobSlots (inst : EqualLengthInstance) (f : Fin inst.horizon → Fin inst.n)
    (j : Fin inst.n) : List (Fin inst.horizon) :=
  (jobSlots inst f j).sort (· ≤ ·)

/-- Length of `sortedJobSlots` under a structured schedule. -/
lemma sortedJobSlots_length {inst : EqualLengthInstance}
    {f : Fin inst.horizon → Fin inst.n} (hf : IsStructuredEqualLengthSchedule inst f)
    (j : Fin inst.n) : (sortedJobSlots inst f j).length = inst.p := by
  rw [sortedJobSlots, Finset.length_sort]
  exact hf.1 j

/-- The `(k + 1)`-th sorted execution slot assigned to job `j` in a structured schedule `f`. -/
def jobPartSlot (inst : EqualLengthInstance) (f : Fin inst.horizon → Fin inst.n)
    (hf : IsStructuredEqualLengthSchedule inst f) (j : Fin inst.n) (k : Fin inst.p) :
    Fin inst.horizon :=
  (sortedJobSlots inst f j)[k.val]'(by rw [sortedJobSlots_length hf j]; exact k.isLt)

/-- Every `jobPartSlot` of job `j` is assigned to `j`. -/
lemma jobPartSlot_mem {inst : EqualLengthInstance} {f : Fin inst.horizon → Fin inst.n}
    (hf : IsStructuredEqualLengthSchedule inst f) (j : Fin inst.n) (k : Fin inst.p) :
    f (jobPartSlot inst f hf j k) = j := by
  have hmem : jobPartSlot inst f hf j k ∈ sortedJobSlots inst f j := List.getElem_mem _
  rw [sortedJobSlots, Finset.mem_sort, jobSlots, Finset.mem_filter] at hmem
  exact hmem.2

/-- `jobPartSlot` is strictly increasing in the part index `k`. -/
lemma jobPartSlot_strictMono {inst : EqualLengthInstance}
    {f : Fin inst.horizon → Fin inst.n} (hf : IsStructuredEqualLengthSchedule inst f)
    (j : Fin inst.n) : StrictMono (jobPartSlot inst f hf j) := by
  intro k₁ k₂ hlt
  have hle_pair : (sortedJobSlots inst f j).Pairwise (· ≤ ·) :=
    (jobSlots inst f j).pairwise_sort (· ≤ ·)
  have hnodup : (sortedJobSlots inst f j).Nodup :=
    (jobSlots inst f j).sort_nodup (· ≤ ·)
  have hpair : (sortedJobSlots inst f j).Pairwise (· < ·) :=
    (List.Pairwise.and hle_pair hnodup).imp fun ⟨hle, hne⟩ ↦ lt_of_le_of_ne hle hne
  exact (List.pairwise_iff_getElem.mp hpair) k₁.val k₂.val
    (by rw [sortedJobSlots_length hf j]; exact k₁.isLt)
    (by rw [sortedJobSlots_length hf j]; exact k₂.isLt) hlt

/-- Every slot `t` with `f t = j` corresponds to a unique part index `k` of job `j`. -/
lemma exists_unique_part_of_eq {inst : EqualLengthInstance}
    {f : Fin inst.horizon → Fin inst.n} (hf : IsStructuredEqualLengthSchedule inst f)
    {t : Fin inst.horizon} {j : Fin inst.n} (hft : f t = j) :
    ∃! k : Fin inst.p, jobPartSlot inst f hf j k = t := by
  have hmem : t ∈ sortedJobSlots inst f j := by
    rw [sortedJobSlots, Finset.mem_sort, jobSlots]
    simp [hft]
  obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem
  have hidx_lt : idx < inst.p := by rwa [sortedJobSlots_length hf j] at hidx
  refine ⟨⟨idx, hidx_lt⟩, hget, fun k hk ↦ ?_⟩
  exact (jobPartSlot_strictMono hf j).injective (hk.trans hget.symm)

/-- Encode a discrete schedule `f` into Boolean BLP decision variables `x j k t ∈ {0, 1}`
by assigning job `j`'s `(k + 1)`-th sorted execution interval to part `k`. -/
def scheduleToBLP (inst : EqualLengthInstance) (f : Fin inst.horizon → Fin inst.n)
    (j : Fin inst.n) (k : Fin inst.p) (t : Fin inst.horizon) : ℕ :=
  if (sortedJobSlots inst f j)[k.val]? = some t then 1 else 0

/-- Indicator characterization of `scheduleToBLP` on a structured schedule. -/
lemma scheduleToBLP_eq_ite {inst : EqualLengthInstance} {f : Fin inst.horizon → Fin inst.n}
    (hf : IsStructuredEqualLengthSchedule inst f) (j : Fin inst.n) (k : Fin inst.p)
    (t : Fin inst.horizon) :
    scheduleToBLP inst f j k t = if t = jobPartSlot inst f hf j k then 1 else 0 := by
  unfold scheduleToBLP jobPartSlot
  have hk : k.val < (sortedJobSlots inst f j).length := by
    rw [sortedJobSlots_length hf j]; exact k.isLt
  rw [List.getElem?_eq_getElem hk]
  by_cases ht : t = (sortedJobSlots inst f j)[k.val]'hk
  · simp [ht]
  · have hne : (sortedJobSlots inst f j)[k.val]'hk ≠ t := Ne.symm ht
    simp [ht, hne]

/-- Every structured schedule encodes to a BLP-feasible Boolean assignment
(`main.tex` Section 3). -/
theorem scheduleToBLP_feasible {inst : EqualLengthInstance} {f : Fin inst.horizon → Fin inst.n}
    (hf : IsStructuredEqualLengthSchedule inst f) :
    BLPFeasible inst (scheduleToBLP inst f) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro j k
    simp only [scheduleToBLP_eq_ite hf, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  · intro t
    obtain ⟨k₀, hk₀, huniq⟩ := exists_unique_part_of_eq hf (rfl : f t = f t)
    rw [Finset.sum_eq_single (f t)]
    · rw [Finset.sum_eq_single k₀]
      · dsimp only
        rw [scheduleToBLP_eq_ite hf, ite_eq_left_iff.mpr (fun h ↦ absurd hk₀.symm h),
          Nat.cast_one]
      · intro k _ hkne
        have hneq : t ≠ jobPartSlot inst f hf (f t) k := fun h ↦ hkne (huniq k h.symm)
        dsimp only
        rw [scheduleToBLP_eq_ite hf, ite_eq_right_iff.mpr (fun h ↦ absurd h hneq), Nat.cast_zero]
      · intro hmem; exact absurd (Finset.mem_univ k₀) hmem
    · intro j _ hjne
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hneq : t ≠ jobPartSlot inst f hf j k := by
        intro h
        apply hjne
        rw [h, jobPartSlot_mem hf j k]
      dsimp only
      rw [scheduleToBLP_eq_ite hf, ite_eq_right_iff.mpr (fun h ↦ absurd h hneq), Nat.cast_zero]
    · intro hmem; exact absurd (Finset.mem_univ (f t)) hmem
  · intro j k hk a b
    let kNext : Fin inst.p := ⟨k.val + 1, hk⟩
    let t₁ := jobPartSlot inst f hf j k
    let t₂ := jobPartSlot inst f hf j kNext
    have ht₁₂ : t₁ < t₂ := jobPartSlot_strictMono hf j (Nat.lt_succ_self k.val)
    have hno_between : ∀ t : Fin inst.horizon, t₁ < t → t < t₂ → f t ≠ j := by
      intro t h1 h2 hft
      obtain ⟨k', hk', _⟩ := exists_unique_part_of_eq hf hft
      have hk1 : k.val < k'.val :=
        (jobPartSlot_strictMono hf j).lt_iff_lt.mp (hk'.symm ▸ h1)
      have hk2 : k'.val < k.val + 1 :=
        (jobPartSlot_strictMono hf j).lt_iff_lt.mp (hk' ▸ h2)
      omega
    obtain ⟨q, hq⟩ := hf.2.2 j t₁ t₂ ht₁₂ (jobPartSlot_mem hf j k) (jobPartSlot_mem hf j kNext)
      hno_between
    have hq' : t₂.val - t₁.val - 1 = q * inst.p := by rw [hq, Nat.mul_comm]
    have ht₂_eq : t₂.val = t₁.val + 1 + q * inst.p := by
      have hlt_val : t₁.val < t₂.val := ht₁₂
      omega
    have hlhs_nonneg : ∀ s ∈ tSubset inst a b,
        0 ≤ if h : s.val + 1 < inst.horizon then
          (scheduleToBLP inst f j kNext ⟨s.val + 1, h⟩ : ℝ) else 0 := by
      intro s _
      split_ifs <;> positivity
    have hrhs_nonneg : ∀ s ∈ tSubset inst a b, 0 ≤ (scheduleToBLP inst f j k s : ℝ) :=
      fun s _ ↦ Nat.cast_nonneg _
    by_cases hex : ∃ s ∈ tSubset inst a b,
        ∃ hs : s.val + 1 < inst.horizon, ⟨s.val + 1, hs⟩ = t₂
    · rcases hex with ⟨s, hs_mem, hs_lt, hseq⟩
      have hst₂ : s.val + 1 = t₂.val := congrArg Fin.val hseq
      have hs_mem' := hs_mem
      rw [mem_tSubset_iff] at hs_mem'
      rcases hs_mem' with ⟨hne_ab, m, hma, hsm⟩
      have hb_pos : 1 ≤ b.val + 1 := Nat.succ_le_succ (Nat.zero_le _)
      have hb_le : b.val + 1 ≤ inst.p := b.isLt
      have hq_le_m : q ≤ m := by
        by_contra hgt
        have hq_ge : m + 1 ≤ q := Nat.lt_of_not_ge hgt
        have hmul : (m + 1) * inst.p ≤ q * inst.p := Nat.mul_le_mul_right inst.p hq_ge
        have hsucc : (m + 1) * inst.p = m * inst.p + inst.p := Nat.succ_mul m inst.p
        omega
      have ht₁_mem : t₁ ∈ tSubset inst a b := by
        rw [mem_tSubset_iff]
        refine ⟨hne_ab, m - q, Nat.le_trans (Nat.sub_le m q) hma, ?_⟩
        have hsub : (m - q) * inst.p + q * inst.p = m * inst.p := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hq_le_m]
        omega
      have hlhs_eq :
          (∑ u ∈ tSubset inst a b,
            if h : u.val + 1 < inst.horizon then
              (scheduleToBLP inst f j kNext ⟨u.val + 1, h⟩ : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single s]
        · split_ifs
          rw [hseq, scheduleToBLP_eq_ite hf,
            ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Nat.cast_one]
        · intro u _ hune
          split_ifs with hu
          · have hneq : (⟨u.val + 1, hu⟩ : Fin inst.horizon) ≠ t₂ := by
              intro heq
              apply hune
              ext
              have : u.val + 1 = s.val + 1 := (congrArg Fin.val heq).trans hst₂.symm
              omega
            rw [scheduleToBLP_eq_ite hf, ite_eq_right_iff.mpr (fun h ↦ absurd h hneq),
              Nat.cast_zero]
          · rfl
        · intro hnotmem; exact absurd hs_mem hnotmem
      have hrhs_ge : (1 : ℝ) ≤ ∑ u ∈ tSubset inst a b, (scheduleToBLP inst f j k u : ℝ) := by
        calc
          (1 : ℝ) = (scheduleToBLP inst f j k t₁ : ℝ) := by
            rw [scheduleToBLP_eq_ite hf, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
              Nat.cast_one]
          _ ≤ ∑ u ∈ tSubset inst a b, (scheduleToBLP inst f j k u : ℝ) :=
            Finset.single_le_sum hrhs_nonneg ht₁_mem
      linarith
    · push Not at hex
      have hlhs_zero :
          (∑ u ∈ tSubset inst a b,
            if h : u.val + 1 < inst.horizon then
              (scheduleToBLP inst f j kNext ⟨u.val + 1, h⟩ : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun u hu ↦ ?_
        split_ifs with hu_lt
        · rw [scheduleToBLP_eq_ite hf,
            ite_eq_right_iff.mpr (fun h ↦ absurd h (hex u hu hu_lt)), Nat.cast_zero]
        · rfl
      rw [hlhs_zero]
      exact Finset.sum_nonneg hrhs_nonneg
  · intro j k t
    exact Nat.cast_nonneg _
  · intro j k t hpos
    dsimp only at hpos
    rw [scheduleToBLP_eq_ite hf] at hpos
    have ht : t = jobPartSlot inst f hf j k := by
      by_contra hne
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), Nat.cast_zero] at hpos
      exact lt_irrefl 0 hpos
    subst ht
    have hstep_le : ∀ (k₁ k₂ : Fin inst.p), k₁ ≤ k₂ →
        (jobPartSlot inst f hf j k₁).val + (k₂.val - k₁.val) ≤
          (jobPartSlot inst f hf j k₂).val := by
      intro k₁ k₂ hle
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      revert k₂
      induction d with
      | zero =>
        intro k₂ _ hd
        have heq : k₂ = k₁ := Fin.ext (by omega)
        subst heq
        simp
      | succ d ih =>
        intro k₂ _ hd
        have hk_lt : k₁.val + d < inst.p := by omega
        let kPrev : Fin inst.p := ⟨k₁.val + d, hk_lt⟩
        have hlt := jobPartSlot_strictMono hf j
          (show kPrev < k₂ from by change k₁.val + d < k₂.val; omega)
        have hih := ih kPrev (Nat.le_add_right k₁.val d) rfl
        dsimp only [kPrev] at hlt hih
        omega
    have hr0 : inst.r j ≤ (jobPartSlot inst f hf j ⟨0, inst.hp⟩).val + 1 := by
      have h := hf.2.1 (jobPartSlot inst f hf j ⟨0, inst.hp⟩)
      rwa [jobPartSlot_mem hf j ⟨0, inst.hp⟩] at h
    have hlow := hstep_le ⟨0, inst.hp⟩ k (Nat.zero_le _)
    let kLast : Fin inst.p := ⟨inst.p - 1, Nat.sub_lt inst.hp Nat.one_pos⟩
    have hk_le_last : k.val ≤ kLast.val := Nat.le_sub_one_of_lt k.isLt
    have hhigh := hstep_le k kLast hk_le_last
    have hlast_lt : (jobPartSlot inst f hf j kLast).val < inst.horizon :=
      (jobPartSlot inst f hf j kLast).isLt
    have hp_le : inst.p ≤ inst.horizon := inst.p_le_horizon
    rw [isValidPartSlot_iff]
    dsimp only [kLast] at hlow hhigh hlast_lt
    omega
  · intro j k t
    unfold scheduleToBLP
    split_ifs <;> decide

/-- The integer BLP objective of `scheduleToBLP inst f` equals `noIdleTWCT inst f`. -/
theorem scheduleToBLP_objective {inst : EqualLengthInstance} {f : Fin inst.horizon → Fin inst.n}
    (hf : IsStructuredEqualLengthSchedule inst f) :
    blpObjective inst (scheduleToBLP inst f) = noIdleTWCT inst f := by
  simp only [blpObjective, noIdleTWCT]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let kLast : Fin inst.p := ⟨inst.p - 1, Nat.sub_lt inst.hp Nat.one_pos⟩
  have hkLast : kLast.val + 1 = inst.p := Nat.sub_add_cancel inst.hp
  have hcomp : noIdleCompletionSlot f j = (jobPartSlot inst f hf j kLast).val + 1 := by
    refine noIdleCompletionSlot_eq_of_isGreatest (jobPartSlot_mem hf j kLast) fun t' hft' ↦ ?_
    obtain ⟨k', rfl, _⟩ := exists_unique_part_of_eq hf hft'
    exact (jobPartSlot_strictMono hf j).monotone (Nat.le_sub_one_of_lt k'.isLt)
  rw [Finset.sum_eq_single kLast]
  · simp only [hkLast, ↓reduceIte, scheduleToBLP_eq_ite hf, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, hcomp]
  · intro k _ hkne
    have hne : k.val + 1 ≠ inst.p := by
      intro heq
      apply hkne
      ext
      omega
    simp [hne]
  · intro hmem; exact absurd (Finset.mem_univ kLast) hmem

private lemma existsUnique_slot_of_blp {inst : EqualLengthInstance}
    {x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ} (hx : BLPFeasible inst x)
    (j : Fin inst.n) (k : Fin inst.p) :
    ∃! t : Fin inst.horizon, x j k t = 1 := by
  have hsum := hx.1.1 j k
  dsimp only at hsum
  have hsum_nat : ∑ t : Fin inst.horizon, x j k t = 1 := by exact_mod_cast hsum
  obtain ⟨t₀, _, ht₀_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega :
    ∑ t : Fin inst.horizon, x j k t ≠ 0)
  have ht₀ : x j k t₀ = 1 := by have := hx.2 j k t₀; omega
  refine ⟨t₀, ht₀, fun t ht ↦ ?_⟩
  by_contra hne
  have hle : x j k t + x j k t₀ ≤ ∑ s : Fin inst.horizon, x j k s := by
    rw [← Finset.sum_pair hne]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  omega

private lemma existsUnique_jobPart_of_blp {inst : EqualLengthInstance}
    {x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ} (hx : BLPFeasible inst x)
    (t : Fin inst.horizon) :
    ∃! jk : Fin inst.n × Fin inst.p, x jk.1 jk.2 t = 1 := by
  have hsum : ∑ jk : Fin inst.n × Fin inst.p, (x jk.1 jk.2 t : ℝ) = 1 := by
    rw [Fintype.sum_prod_type]
    exact hx.1.2.1 t
  have hsum_nat : ∑ jk : Fin inst.n × Fin inst.p, x jk.1 jk.2 t = 1 := by exact_mod_cast hsum
  let g : Fin inst.n × Fin inst.p → ℕ := fun uv ↦ x uv.1 uv.2 t
  have hsum_g : ∑ uv : Fin inst.n × Fin inst.p, g uv = 1 := hsum_nat
  obtain ⟨jk₀, _, hjk₀_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega :
    ∑ uv : Fin inst.n × Fin inst.p, g uv ≠ 0)
  have hjk₀ : g jk₀ = 1 := by
    have := hx.2 jk₀.1 jk₀.2 t
    dsimp only [g] at hjk₀_pos ⊢
    omega
  refine ⟨jk₀, hjk₀, fun jk hjk ↦ ?_⟩
  by_contra hne
  have hle : g jk + g jk₀ ≤ ∑ uv : Fin inst.n × Fin inst.p, g uv := by
    rw [← Finset.sum_pair hne]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hjk' : g jk = 1 := hjk
  omega

/-- Decode a BLP-feasible Boolean assignment `x` into a discrete schedule
`Fin inst.horizon → Fin inst.n` by assigning each time slot `t` to the unique job `j` with
$\sum_k x_{jkt} = 1$. -/
noncomputable def blpToSchedule (inst : EqualLengthInstance)
    (x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ) (t : Fin inst.horizon) : Fin inst.n :=
  @dite _ (BLPFeasible inst x) (Classical.propDecidable _)
    (fun hx ↦ (Classical.choose (existsUnique_jobPart_of_blp hx t)).1)
    (fun _ ↦ ⟨0, inst.hn⟩)

lemma blpToSchedule_eq_iff {inst : EqualLengthInstance}
    {x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ} (hx : BLPFeasible inst x)
    (t : Fin inst.horizon) (j : Fin inst.n) :
    blpToSchedule inst x t = j ↔ ∃ k : Fin inst.p, x j k t = 1 := by
  unfold blpToSchedule
  split_ifs
  set jk := Classical.choose (existsUnique_jobPart_of_blp hx t)
  have hjk : x jk.1 jk.2 t = 1 := (Classical.choose_spec (existsUnique_jobPart_of_blp hx t)).1
  refine ⟨fun h ↦ ⟨jk.2, h ▸ hjk⟩, fun ⟨k, hk⟩ ↦ ?_⟩
  have heq : (j, k) = jk :=
    (Classical.choose_spec (existsUnique_jobPart_of_blp hx t)).2 (j, k) hk
  exact (congrArg Prod.fst heq).symm

private noncomputable def blpPartSlot {inst : EqualLengthInstance}
    {x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ} (hx : BLPFeasible inst x)
    (j : Fin inst.n) (k : Fin inst.p) : Fin inst.horizon :=
  Classical.choose (existsUnique_slot_of_blp hx j k)

private lemma blpPartSlot_spec {inst : EqualLengthInstance}
    {x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ} (hx : BLPFeasible inst x)
    (j : Fin inst.n) (k : Fin inst.p) :
    x j k (blpPartSlot hx j k) = 1 :=
  (Classical.choose_spec (existsUnique_slot_of_blp hx j k)).1

private lemma blpPartSlot_unique {inst : EqualLengthInstance}
    {x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ} (hx : BLPFeasible inst x)
    {j : Fin inst.n} {k : Fin inst.p} {t : Fin inst.horizon} (ht : x j k t = 1) :
    blpPartSlot hx j k = t :=
  ((Classical.choose_spec (existsUnique_slot_of_blp hx j k)).2 t ht).symm

private lemma blpPartSlot_step {inst : EqualLengthInstance}
    {x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ} (hx : BLPFeasible inst x)
    (j : Fin inst.n) (k : Fin inst.p) (hk : k.val + 1 < inst.p) :
    ∃ m : ℕ, (blpPartSlot hx j ⟨k.val + 1, hk⟩).val =
      (blpPartSlot hx j k).val + 1 + m * inst.p := by
  let kNext : Fin inst.p := ⟨k.val + 1, hk⟩
  let t₁ := blpPartSlot hx j k
  let t₂ := blpPartSlot hx j kNext
  have hval₂ : IsValidPartSlot inst j kNext t₂ := by
    refine hx.1.2.2.2.2 j kNext t₂ ?_
    dsimp only
    rw [blpPartSlot_spec hx j kNext]
    norm_num
  have ht₂_pos : 1 ≤ t₂.val := by
    have hr := inst.hr j
    have hv := hval₂.1
    dsimp only [kNext] at hv
    omega
  let s : Fin inst.horizon := ⟨t₂.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) t₂.isLt⟩
  have hs_succ : s.val + 1 = t₂.val := Nat.sub_add_cancel ht₂_pos
  let q_s := s.val / inst.p
  let r_s := s.val % inst.p
  have hdiv_s : q_s * inst.p + r_s = s.val := Nat.div_add_mod' s.val inst.p
  have hr_lt : r_s < inst.p := Nat.mod_lt s.val inst.hp
  have hq_lt : q_s < inst.n := by
    by_contra hge
    have hqn : inst.n ≤ q_s := Nat.le_of_not_gt hge
    have hmul : inst.n * inst.p ≤ q_s * inst.p := Nat.mul_le_mul_right inst.p hqn
    have hs_lt : s.val < inst.n * inst.p := s.isLt
    omega
  let a_s : Fin inst.n := ⟨q_s, hq_lt⟩
  let b_s : Fin inst.p := ⟨r_s, hr_lt⟩
  have ha_val : a_s.val = q_s := rfl
  have hb_val : b_s.val = r_s := rfl
  have hne_ab : ¬ (b_s.val + 1 = inst.p ∧ a_s.val + 1 = inst.n) := by
    rintro ⟨hb_eq, ha_eq⟩
    have hT : inst.horizon = inst.n * inst.p := rfl
    have ht₂_lt : t₂.val < inst.horizon := t₂.isLt
    have hqs : q_s = inst.n - 1 := by omega
    have hrs : r_s = inst.p - 1 := by omega
    have hn1 : inst.n - 1 + 1 = inst.n := Nat.sub_add_cancel inst.hn
    have hp1 : inst.p - 1 + 1 = inst.p := Nat.sub_add_cancel inst.hp
    have hmul_eq : (inst.n - 1) * inst.p + inst.p = inst.n * inst.p := by
      calc
        (inst.n - 1) * inst.p + inst.p = (inst.n - 1 + 1) * inst.p := by ring
        _ = inst.n * inst.p := by rw [hn1]
    rw [hqs] at hdiv_s
    omega
  have hs_mem : s ∈ tSubset inst a_s b_s := by
    rw [mem_tSubset_iff]
    refine ⟨hne_ab, q_s, le_rfl, ?_⟩
    omega
  have hc3 := hx.1.2.2.1 j k hk a_s b_s
  let gNext : Fin inst.horizon → ℝ := fun u ↦
    if h : u.val + 1 < inst.horizon then (x j kNext ⟨u.val + 1, h⟩ : ℝ) else 0
  have hlhs_ge : (1 : ℝ) ≤ ∑ u ∈ tSubset inst a_s b_s, gNext u := by
    have hterm : gNext s = 1 := by
      have hs_lt : s.val + 1 < inst.horizon := by rw [hs_succ]; exact t₂.isLt
      dsimp only [gNext]
      split_ifs
      have hfin : (⟨s.val + 1, hs_lt⟩ : Fin inst.horizon) = t₂ := by
        ext; exact hs_succ
      rw [hfin, blpPartSlot_spec hx j kNext]
      norm_num
    rw [← hterm]
    refine Finset.single_le_sum (fun u _ ↦ ?_) hs_mem
    dsimp only [gNext]
    split_ifs <;> positivity
  have hrhs_ge : (1 : ℝ) ≤ ∑ u ∈ tSubset inst a_s b_s, (x j k u : ℝ) := by
    change ∑ u ∈ tSubset inst a_s b_s, gNext u ≤ _ at hc3
    linarith
  have ht₁_mem : t₁ ∈ tSubset inst a_s b_s := by
    by_contra hnotmem
    have hzero : ∑ u ∈ tSubset inst a_s b_s, (x j k u : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      have hne : u ≠ t₁ := fun heq ↦ hnotmem (heq ▸ hu)
      have hx0 : x j k u = 0 := by
        by_contra hne0
        have hx1 : x j k u = 1 := by have := hx.2 j k u; omega
        exact hne (blpPartSlot_unique hx hx1).symm
      simp [hx0]
    linarith
  rw [mem_tSubset_iff] at ht₁_mem
  rcases ht₁_mem with ⟨_, m₁, hm₁_le, ht₁_eq⟩
  refine ⟨q_s - m₁, ?_⟩
  have hsub : (q_s - m₁) * inst.p + m₁ * inst.p = q_s * inst.p := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : m₁ ≤ q_s)]
  change (blpPartSlot hx j kNext).val = t₁.val + 1 + (q_s - m₁) * inst.p
  omega

private lemma blpPartSlot_strictMono {inst : EqualLengthInstance}
    {x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ} (hx : BLPFeasible inst x)
    (j : Fin inst.n) : StrictMono (blpPartSlot hx j) := by
  intro k₁ k₂ hlt
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
  suffices h : ∀ (d : ℕ) (k₂ : Fin inst.p),
      k₂.val = k₁.val + 1 + d → blpPartSlot hx j k₁ < blpPartSlot hx j k₂ from
    h d k₂ (by omega)
  intro d
  induction d with
  | zero =>
    intro k₂ hd
    have hk_eq : k₂ = ⟨k₁.val + 1, by omega⟩ := Fin.ext (by omega)
    rw [hk_eq]
    obtain ⟨m, hm⟩ := blpPartSlot_step hx j k₁ (by omega)
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (by omega)
  | succ d ih =>
    intro k₂ hd
    have hk_mid_lt : k₁.val + 1 + d < inst.p := by omega
    let kMid : Fin inst.p := ⟨k₁.val + 1 + d, hk_mid_lt⟩
    have h1 := ih kMid rfl
    have hk2_eq : k₂ = ⟨kMid.val + 1, by dsimp only [kMid]; omega⟩ := by
      ext
      dsimp only [kMid]
      omega
    rw [hk2_eq]
    obtain ⟨m, hm⟩ := blpPartSlot_step hx j kMid (by dsimp only [kMid]; omega)
    have hstep : (blpPartSlot hx j kMid).val <
        (blpPartSlot hx j ⟨kMid.val + 1, by dsimp only [kMid]; omega⟩).val := by
      omega
    exact lt_trans h1 hstep

/-- Decoding a BLP-feasible vector yields a structured equal-length schedule (`main.tex`
Section 3). -/
theorem blpToSchedule_structured {inst : EqualLengthInstance}
    {x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ} (hx : BLPFeasible inst x) :
    IsStructuredEqualLengthSchedule inst (blpToSchedule inst x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j
    have himg : (Finset.univ.filter fun t : Fin inst.horizon ↦ blpToSchedule inst x t = j) =
        Finset.univ.image (blpPartSlot hx j) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        blpToSchedule_eq_iff hx]
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, blpPartSlot_unique hx hk⟩,
        fun ⟨k, hk⟩ ↦ ⟨k, hk ▸ blpPartSlot_spec hx j k⟩⟩
    rw [himg, Finset.card_image_of_injective _ (blpPartSlot_strictMono hx j).injective,
      Finset.card_fin]
  · intro t
    obtain ⟨k, hk⟩ := (blpToSchedule_eq_iff hx t (blpToSchedule inst x t)).mp rfl
    have hpos : (0 : ℝ) < (x (blpToSchedule inst x t) k t : ℝ) := by rw [hk]; norm_num
    have hval := hx.1.2.2.2.2 (blpToSchedule inst x t) k t hpos
    rw [isValidPartSlot_iff] at hval
    omega
  · intro j t₁ t₂ ht₁₂ hft₁ hft₂ hno_between
    obtain ⟨k₁, hk₁⟩ := (blpToSchedule_eq_iff hx t₁ j).mp hft₁
    obtain ⟨k₂, hk₂⟩ := (blpToSchedule_eq_iff hx t₂ j).mp hft₂
    have hs₁ : blpPartSlot hx j k₁ = t₁ := blpPartSlot_unique hx hk₁
    have hs₂ : blpPartSlot hx j k₂ = t₂ := blpPartSlot_unique hx hk₂
    have hk_lt : k₁ < k₂ := (blpPartSlot_strictMono hx j).lt_iff_lt.mp (hs₁.symm ▸ hs₂.symm ▸ ht₁₂)
    have hk_succ : k₂.val = k₁.val + 1 := by
      by_contra hne
      have hk_mid_lt : k₁.val + 1 < k₂.val := by omega
      let kMid : Fin inst.p := ⟨k₁.val + 1, Nat.lt_trans hk_mid_lt k₂.isLt⟩
      have h1 : t₁ < blpPartSlot hx j kMid := by
        rw [← hs₁]; exact blpPartSlot_strictMono hx j (Nat.lt_succ_self _)
      have h2 : blpPartSlot hx j kMid < t₂ := by
        rw [← hs₂]; exact blpPartSlot_strictMono hx j hk_mid_lt
      have hmid_job : blpToSchedule inst x (blpPartSlot hx j kMid) = j :=
        (blpToSchedule_eq_iff hx _ j).mpr ⟨kMid, blpPartSlot_spec hx j kMid⟩
      exact hno_between (blpPartSlot hx j kMid) h1 h2 hmid_job
    have hk1_lt : k₁.val + 1 < inst.p := by omega
    have hk₂_eq : k₂ = ⟨k₁.val + 1, hk1_lt⟩ := by ext; exact hk_succ
    obtain ⟨m, hm⟩ := blpPartSlot_step hx j k₁ hk1_lt
    rw [← hk₂_eq, hs₂, hs₁] at hm
    refine ⟨m, ?_⟩
    rw [Nat.mul_comm]
    omega

/-- Decoding a BLP-feasible vector preserves the exact objective value (`main.tex` Section 3). -/
theorem blpToSchedule_objective {inst : EqualLengthInstance}
    {x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ} (hx : BLPFeasible inst x) :
    (noIdleTWCT inst (blpToSchedule inst x) : ℝ) =
      lpObjective inst (fun j k t ↦ (x j k t : ℝ)) := by
  rw [lpObjective_cast_eq_blpObjective]
  congr 1
  simp only [noIdleTWCT, blpObjective]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let kLast : Fin inst.p := ⟨inst.p - 1, Nat.sub_lt inst.hp Nat.one_pos⟩
  have hkLast : kLast.val + 1 = inst.p := Nat.sub_add_cancel inst.hp
  have hcomp :
      noIdleCompletionSlot (blpToSchedule inst x) j = (blpPartSlot hx j kLast).val + 1 := by
    refine noIdleCompletionSlot_eq_of_isGreatest
      ((blpToSchedule_eq_iff hx _ j).mpr ⟨kLast, blpPartSlot_spec hx j kLast⟩) fun t' hft' ↦ ?_
    obtain ⟨k', hk'⟩ := (blpToSchedule_eq_iff hx t' j).mp hft'
    rw [← blpPartSlot_unique hx hk']
    exact (blpPartSlot_strictMono hx j).monotone (Nat.le_sub_one_of_lt k'.isLt)
  rw [Finset.sum_eq_single kLast]
  · rw [Finset.sum_eq_single (blpPartSlot hx j kLast)]
    · simp [hkLast, blpPartSlot_spec hx j kLast, hcomp]
    · intro t _ htne
      have hx0 : x j kLast t = 0 := by
        by_contra hne0
        have hx1 : x j kLast t = 1 := by have := hx.2 j kLast t; omega
        exact htne (blpPartSlot_unique hx hx1).symm
      simp [hx0]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro k _ hkne
    have hne : k.val + 1 ≠ inst.p := by
      intro heq
      apply hkne
      ext
      omega
    simp [hne]
  · intro hmem; exact absurd (Finset.mem_univ kLast) hmem

/-- Left inverse: decoding an encoded structured schedule recovers the exact schedule. -/
theorem blpToSchedule_scheduleToBLP {inst : EqualLengthInstance}
    {f : Fin inst.horizon → Fin inst.n} (hf : IsStructuredEqualLengthSchedule inst f) :
    blpToSchedule inst (scheduleToBLP inst f) = f := by
  funext t
  rw [blpToSchedule_eq_iff (scheduleToBLP_feasible hf)]
  obtain ⟨k, hk, _⟩ := exists_unique_part_of_eq hf (rfl : f t = f t)
  refine ⟨k, ?_⟩
  rw [scheduleToBLP_eq_ite hf, ite_eq_left_iff.mpr (fun h ↦ absurd hk.symm h)]

/-- Right inverse: encoding a decoded BLP solution recovers the exact Boolean vector. -/
theorem scheduleToBLP_blpToSchedule {inst : EqualLengthInstance}
    {x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℕ} (hx : BLPFeasible inst x) :
    scheduleToBLP inst (blpToSchedule inst x) = x := by
  funext j k t
  have hstruct := blpToSchedule_structured hx
  rw [scheduleToBLP_eq_ite hstruct]
  have hslot_eq : jobPartSlot inst (blpToSchedule inst x) hstruct j k = blpPartSlot hx j k := by
    have hstrict_job := jobPartSlot_strictMono hstruct j
    have hstrict_blp := blpPartSlot_strictMono hx j
    have hmem : blpPartSlot hx j k ∈ sortedJobSlots inst (blpToSchedule inst x) j := by
      rw [sortedJobSlots, Finset.mem_sort, jobSlots, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (blpToSchedule_eq_iff hx _ j).mpr ⟨k, blpPartSlot_spec hx j k⟩⟩
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem
    have hidx_lt : idx < inst.p := by rwa [sortedJobSlots_length hstruct j] at hidx
    let k' : Fin inst.p := ⟨idx, hidx_lt⟩
    have hk'_eq : jobPartSlot inst (blpToSchedule inst x) hstruct j k' = blpPartSlot hx j k :=
      hget
    suffices hkk' : k' = k by simpa [hkk'] using hk'_eq
    by_contra hne
    have himg_eq : ∀ u : Fin inst.p,
        (Finset.Iio u).card =
          ((Finset.Iio (jobPartSlot inst (blpToSchedule inst x) hstruct j u)).filter
            (fun s ↦ blpToSchedule inst x s = j)).card := by
      intro u
      have hset : (Finset.Iio (jobPartSlot inst (blpToSchedule inst x) hstruct j u)).filter
          (fun s ↦ blpToSchedule inst x s = j) =
          (Finset.Iio u).image (jobPartSlot inst (blpToSchedule inst x) hstruct j) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_Iio, Finset.mem_image]
        refine ⟨fun ⟨hs_lt, hs_j⟩ ↦ ?_, fun ⟨v, hv_lt, hv_eq⟩ ↦ ?_⟩
        · obtain ⟨v, hv, _⟩ := exists_unique_part_of_eq hstruct hs_j
          exact ⟨v, hstrict_job.lt_iff_lt.mp (hv.symm ▸ hs_lt), hv⟩
        · exact ⟨hv_eq ▸ hstrict_job hv_lt, hv_eq ▸ jobPartSlot_mem hstruct j v⟩
      rw [hset, Finset.card_image_of_injective _ hstrict_job.injective]
    have himg_eq_blp : ∀ v : Fin inst.p,
        (Finset.Iio v).card =
          ((Finset.Iio (blpPartSlot hx j v)).filter
            (fun s ↦ blpToSchedule inst x s = j)).card := by
      intro v
      have hset : (Finset.Iio (blpPartSlot hx j v)).filter
          (fun s ↦ blpToSchedule inst x s = j) =
          (Finset.Iio v).image (blpPartSlot hx j) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_Iio, Finset.mem_image]
        refine ⟨fun ⟨hs_lt, hs_j⟩ ↦ ?_, fun ⟨u, hu_lt, hu_eq⟩ ↦ ?_⟩
        · obtain ⟨u, hu⟩ := (blpToSchedule_eq_iff hx s j).mp hs_j
          have hus : blpPartSlot hx j u = s := blpPartSlot_unique hx hu
          exact ⟨u, hstrict_blp.lt_iff_lt.mp (hus.symm ▸ hs_lt), hus⟩
        · exact ⟨hu_eq ▸ hstrict_blp hu_lt,
            hu_eq ▸ (blpToSchedule_eq_iff hx _ j).mpr ⟨u, blpPartSlot_spec hx j u⟩⟩
      rw [hset, Finset.card_image_of_injective _ hstrict_blp.injective]
    have hcard_k := himg_eq k'
    rw [hk'_eq, ← himg_eq_blp k, Fin.card_Iio, Fin.card_Iio] at hcard_k
    exact hne (Fin.ext hcard_k)
  rw [hslot_eq]
  by_cases ht : t = blpPartSlot hx j k
  · simp [ht, blpPartSlot_spec hx j k]
  · have hx0 : x j k t = 0 := by
      by_contra hne0
      have hx1 : x j k t = 1 := by have := hx.2 j k t; omega
      exact ht (blpPartSlot_unique hx hx1).symm
    simp [ht, hx0]

/-- If every job `j` appears `inst.p` times in `u : Fin inst.horizon → Option (Fin inst.n)`, then
no slot in `Fin inst.horizon` is `none`. -/
lemma all_isSome_of_card_eq_p (inst : EqualLengthInstance)
    (u : Fin inst.horizon → Option (Fin inst.n))
    (hcard : ∀ j : Fin inst.n,
      (Finset.univ.filter fun t : Fin inst.horizon ↦ u t = some j).card = inst.p) :
    ∀ t : Fin inst.horizon, (u t).isSome := by
  intro t
  by_contra hnone
  have hnot_some : u t = none := Option.not_isSome_iff_eq_none.mp hnone
  have hbi :
      (Finset.univ.biUnion fun j : Fin inst.n ↦
        Finset.univ.filter fun s : Fin inst.horizon ↦ u s = some j) ⊆ Finset.univ.erase t := by
    intro s hs
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter] at hs
    rcases hs with ⟨j, hsj⟩
    refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, Finset.mem_univ s⟩
    subst heq; rw [hnot_some] at hsj; simp at hsj
  have hcard_bi :
      (Finset.univ.biUnion fun j : Fin inst.n ↦
        Finset.univ.filter fun s : Fin inst.horizon ↦ u s = some j).card = inst.horizon := by
    rw [Finset.card_biUnion]
    · simp only [Finset.sum_congr rfl fun j _ ↦ hcard j, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      rfl
    · intro j₁ _ j₂ _ hne
      exact Finset.disjoint_left.mpr fun s hs1 hs2 ↦ by
        simp only [Finset.mem_filter] at hs1 hs2
        exact hne (Option.some.inj (hs1.2.symm.trans hs2.2))
  have hle := Finset.card_le_card hbi
  rw [hcard_bi, Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_univ,
    Fintype.card_fin] at hle
  have hpos := inst.horizon_pos
  omega

/-- Number of indices `t : Fin n` satisfying `q L[t]` equals `L.countP q`. -/
lemma card_filter_fin_eq_countP {n : ℕ} {α : Type*} (L : List α) (hlen : L.length = n)
    (q : α → Bool) :
    (Finset.univ.filter fun t : Fin n ↦ q (L[t.val]'(by rw [hlen]; exact t.isLt))).card =
      L.countP q := by
  induction n generalizing L with
  | zero => cases L with | nil => simp | cons _ _ => simp at hlen
  | succ n ihn =>
    cases L using List.reverseRecOn with
    | nil => simp at hlen
    | append_singleton L x _ =>
      rw [List.length_append, List.length_singleton] at hlen
      have hLn : L.length = n := by omega
      rw [Finset.card_filter, Fin.sum_univ_castSucc, List.countP_append, List.countP_cons,
        List.countP_nil, zero_add]
      congr 1
      · have hcongr :
            (∑ i : Fin n, if q ((L ++ [x])[i.castSucc.val]'(by
                rw [List.length_append, List.length_singleton, hLn]; exact i.castSucc.isLt)) then
              1 else 0) =
              ∑ i : Fin n, if q (L[i.val]'(by rw [hLn]; exact i.isLt)) then 1 else 0 :=
          Finset.sum_congr rfl fun i _ ↦ by
            simp [List.getElem_append_left (by rw [hLn]; exact i.isLt)]
        rw [hcongr, ← Finset.card_filter]
        exact ihn L hLn
      · simp only [Fin.val_last, List.getElem_append_right (by omega : L.length ≤ n), hLn,
          Nat.sub_self, List.getElem_singleton]

end

end Papers.arxiv_2012_08152
