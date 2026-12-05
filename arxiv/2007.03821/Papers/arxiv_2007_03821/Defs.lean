module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. Nabawanda, F. Rakotondrajao, A. S.
   Bamunoba, "Run Distribution Over Flattened Partitions", arXiv:2007.03821 (v1),
   https://arxiv.org/abs/2007.03821v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Derangements.Excedance
public import PaperLib.Combinatorics.PermutationPattern.RecordStatistics

import Mathlib.Tactic.Linarith

/-!
# Flattened Partitions, Run Statistics, and Core Subsets

Core definitions and foundational properties for run distributions over flattened partitions
(`arXiv:2007.03821v1`, Sections 1–2.1):

- Runs and run-starting positions on `Equiv.Perm (Fin n)` (`IsRunStartAt`, `runStartSet`,
  `runCount`, `runStartOf`), bridged to `Equiv.Perm.descentCount`.
- Flattened partitions (`IsFlattened`, `flattenedPerms`, `flattenedPermsRuns`, `flattenedCount`),
  including the fundamental left-placement lemma for elements smaller than a run starter, the
  non-final run length bound `2 * runCount σ ≤ n + 1`, and boundary evaluations
  `f_{n, 1} = 1` (`1 ≤ n`) and `f_{n, k} = 0` (`2 ≤ n ≤ k`).
- Maximal run counts `maxFlattenedRuns` ($a_n$) and distinguished subsets `cSet`
  ($\mathcal{C}_{n, k}$), `kSet` ($\mathcal{K}_{n, k}$), `lSet` ($\mathcal{L}_{n, k}$), with
  the disjoint partition $\mathcal{F}_{n, k} = \mathcal{K}_{n, k} \sqcup \mathcal{L}_{n, k}$.

## Main declarations

- `Papers.arxiv_2007_03821.IsRunStartAt`, `Papers.arxiv_2007_03821.runStartSet`,
  `Papers.arxiv_2007_03821.runCount`, `Papers.arxiv_2007_03821.runStartOf`.
- `Papers.arxiv_2007_03821.IsFlattened`, `Papers.arxiv_2007_03821.flattenedPerms`,
  `Papers.arxiv_2007_03821.flattenedPermsRuns`, `Papers.arxiv_2007_03821.flattenedCount`,
  `Papers.arxiv_2007_03821.maxFlattenedRuns`.
- `Papers.arxiv_2007_03821.cSet`, `Papers.arxiv_2007_03821.kSet`,
  `Papers.arxiv_2007_03821.lSet`, `Papers.arxiv_2007_03821.disjoint_kSet_lSet`,
  `Papers.arxiv_2007_03821.kSet_union_lSet_eq`.

## Source correspondence

- `main.tex` (v1):
  - Section 1: definitions of runs, flattened partitions, $\mathcal{F}_n$,
    $\mathcal{F}_{n, k}$, and $f_{n, k}$.
  - Section 2.1: $f_{n, 1} = 1$, $f_{n, k} = 0$ ($k \ge n \ge 2$), $a_n$,
    left-placement lemma (`main.tex:226`), $\mathcal{C}_{n, k}$, $\mathcal{K}_{n, k}$,
    $\mathcal{L}_{n, k}$, and Remark .

## Formalization Notes

None in the definitions and basic lemmas of this file.
-/

public section

namespace Papers.arxiv_2007_03821

open Equiv (Perm)
open Finset

/-! ### 1. Runs and run-starting positions -/

section Runs

/-- Position `i : Fin n` starts an ascending run of `σ : Perm (Fin n)` iff either `i.val = 0` or
there is a descent immediately before `i` (`σ i < σ (i - 1)`). -/
def IsRunStartAt {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) : Prop :=
  i.val = 0 ∨ (0 < i.val ∧ σ i < σ ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩)

theorem isRunStartAt_def {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) :
    IsRunStartAt σ i ↔
      i.val = 0 ∨
        (0 < i.val ∧ σ i < σ ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩) :=
  by rfl

theorem isRunStartAt_iff {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) :
    IsRunStartAt σ i ↔
      i.val = 0 ∨
        (0 < i.val ∧ σ i < σ ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩) :=
  by rfl

/-- Computable decidability of `IsRunStartAt`. -/
@[instance_reducible]
def instDecidablePredIsRunStartAt {n : ℕ} (σ : Perm (Fin n)) : DecidablePred (IsRunStartAt σ) :=
  fun i ↦
    if h0 : i.val = 0 then isTrue (Or.inl h0)
    else
      let hpos : 0 < i.val := Nat.pos_of_ne_zero h0
      decidable_of_iff
        (σ i < σ ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩)
        ⟨fun hlt ↦ Or.inr ⟨hpos, hlt⟩,
          fun h ↦ h.elim (fun heq ↦ absurd heq h0) (fun ⟨_, hlt⟩ ↦ hlt)⟩

attribute [local instance] instDecidablePredIsRunStartAt

@[simp]
theorem isRunStartAt_zero {n : ℕ} (σ : Perm (Fin (n + 1))) : IsRunStartAt σ 0 :=
  Or.inl rfl

@[simp, grind =]
theorem isRunStartAt_succ_iff {n : ℕ} (σ : Perm (Fin (n + 1))) (j : Fin n) :
    IsRunStartAt σ j.succ ↔ σ j.succ < σ j.castSucc := by
  rw [isRunStartAt_iff]
  simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, false_or,
    Nat.succ_pos, true_and, Nat.add_sub_cancel]
  rfl

theorem isRunStartAt_succ_iff_isDescentAt {n : ℕ} (σ : Perm (Fin (n + 1))) (j : Fin n) :
    IsRunStartAt σ j.succ ↔ σ.IsDescentAt j.castSucc := by
  rw [isRunStartAt_succ_iff, Equiv.Perm.isDescentAt_iff]
  refine ⟨fun h ↦ ⟨Nat.succ_lt_succ j.isLt, h⟩, fun ⟨_, h⟩ ↦ h⟩

/-- The finset of run-starting positions of `σ : Perm (Fin n)`. -/
def runStartSet {n : ℕ} (σ : Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (IsRunStartAt σ)

theorem runStartSet_def {n : ℕ} (σ : Perm (Fin n)) :
    runStartSet σ = Finset.univ.filter (IsRunStartAt σ) := by rfl

@[simp, grind =]
theorem mem_runStartSet_iff {n : ℕ} (σ : Perm (Fin n)) (i : Fin n) :
    i ∈ runStartSet σ ↔ IsRunStartAt σ i := by
  simp [runStartSet_def]

@[simp, grind =]
theorem runStartSet_zero (σ : Perm (Fin 0)) : runStartSet σ = ∅ :=
  Finset.eq_empty_of_isEmpty _

theorem runStartSet_succ_eq {n : ℕ} (σ : Perm (Fin (n + 1))) :
    runStartSet σ =
      insert 0 ((Finset.univ.filter fun j : Fin n ↦ σ j.succ < σ j.castSucc).map
        (Fin.succEmb n)) := by
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp
  · rw [mem_runStartSet_iff, isRunStartAt_succ_iff]
    simp

/-- The number of maximal increasing runs of `σ : Perm (Fin n)`. -/
def runCount {n : ℕ} (σ : Perm (Fin n)) : ℕ :=
  (runStartSet σ).card

theorem runCount_def {n : ℕ} (σ : Perm (Fin n)) :
    runCount σ = (runStartSet σ).card := by rfl

@[simp, grind =]
theorem runCount_zero (σ : Perm (Fin 0)) : runCount σ = 0 := by
  simp [runCount_def]

@[simp, grind =]
theorem runCount_one (σ : Perm (Fin 1)) : runCount σ = 1 := by
  have hs : runStartSet σ = {0} := by
    ext i
    rw [Fin.eq_zero i]
    simp
  rw [runCount_def, hs, Finset.card_singleton]

/-- On `Fin (n + 1)`, the number of runs exceeds the number of descents by `1`. -/
theorem runCount_succ_eq_descentCount_add_one {n : ℕ} (σ : Perm (Fin (n + 1))) :
    runCount σ = σ.descentCount + 1 := by
  rw [runCount_def, runStartSet_succ_eq, Finset.card_insert_of_notMem (by simp),
    Finset.card_map, ← Equiv.Perm.descentCount_succ_eq_card_filter, add_comm]

theorem one_le_runCount {n : ℕ} (hn : 0 < n) (σ : Perm (Fin n)) : 1 ≤ runCount σ := by
  rcases Nat.exists_eq_succ_of_ne_zero hn.ne' with ⟨m, rfl⟩
  rw [runCount_succ_eq_descentCount_add_one]
  omega

theorem runCount_le {n : ℕ} (σ : Perm (Fin n)) : runCount σ ≤ n := by
  rw [runCount_def]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

@[simp, grind =]
theorem runCount_perm_one (n : ℕ) : runCount (1 : Perm (Fin n)) = if n = 0 then 0 else 1 := by
  rcases n with _ | m
  · simp
  · simp [runCount_succ_eq_descentCount_add_one]

/-- The starting position of the run of `σ` containing position `p : Fin n`. -/
def runStartOf {n : ℕ} (σ : Perm (Fin n)) (p : Fin n) : Fin n :=
  have hne : ((runStartSet σ).filter (· ≤ p)).Nonempty :=
    ⟨⟨0, p.pos⟩,
      Finset.mem_filter.mpr ⟨(mem_runStartSet_iff σ _).mpr (Or.inl rfl),
        Fin.le_def.mpr (Nat.zero_le _)⟩⟩
  ((runStartSet σ).filter (· ≤ p)).max' hne

theorem runStartOf_mem_runStartSet {n : ℕ} (σ : Perm (Fin n)) (p : Fin n) :
    IsRunStartAt σ (runStartOf σ p) := by
  have hne : ((runStartSet σ).filter (· ≤ p)).Nonempty :=
    ⟨⟨0, p.pos⟩,
      Finset.mem_filter.mpr ⟨(mem_runStartSet_iff σ _).mpr (Or.inl rfl),
        Fin.le_def.mpr (Nat.zero_le _)⟩⟩
  have hmem := Finset.max'_mem ((runStartSet σ).filter (· ≤ p)) hne
  exact (mem_runStartSet_iff σ _).mp (Finset.mem_filter.mp hmem).1

theorem runStartOf_le {n : ℕ} (σ : Perm (Fin n)) (p : Fin n) : runStartOf σ p ≤ p := by
  have hne : ((runStartSet σ).filter (· ≤ p)).Nonempty :=
    ⟨⟨0, p.pos⟩,
      Finset.mem_filter.mpr ⟨(mem_runStartSet_iff σ _).mpr (Or.inl rfl),
        Fin.le_def.mpr (Nat.zero_le _)⟩⟩
  have hmem := Finset.max'_mem ((runStartSet σ).filter (· ≤ p)) hne
  exact (Finset.mem_filter.mp hmem).2

theorem le_runStartOf_of_isRunStartAt {n : ℕ} {σ : Perm (Fin n)} {r p : Fin n}
    (hr : IsRunStartAt σ r) (hrp : r ≤ p) : r ≤ runStartOf σ p := by
  apply Finset.le_max'
  exact Finset.mem_filter.mpr ⟨(mem_runStartSet_iff σ r).mpr hr, hrp⟩

@[simp]
theorem runStartOf_eq_self_iff {n : ℕ} (σ : Perm (Fin n)) (p : Fin n) :
    runStartOf σ p = p ↔ IsRunStartAt σ p := by
  refine ⟨fun h ↦ h ▸ runStartOf_mem_runStartSet σ p, fun hp ↦
    le_antisymm (runStartOf_le σ p) (le_runStartOf_of_isRunStartAt hp le_rfl)⟩

theorem not_isRunStartAt_of_lt_le {n : ℕ} {σ : Perm (Fin n)} {p q : Fin n}
    (hp : runStartOf σ p < q) (hq : q ≤ p) : ¬ IsRunStartAt σ q :=
  fun hq_run ↦ not_le_of_gt hp (le_runStartOf_of_isRunStartAt hq_run hq)

theorem runStartOf_mono {n : ℕ} (σ : Perm (Fin n)) {p q : Fin n} (hpq : p ≤ q) :
    runStartOf σ p ≤ runStartOf σ q :=
  le_runStartOf_of_isRunStartAt (runStartOf_mem_runStartSet σ p) ((runStartOf_le σ p).trans hpq)

/-- Along an interval with no interior run start, `σ` is strictly increasing. -/
theorem apply_lt_of_forall_not_isRunStartAt {n : ℕ} (σ : Perm (Fin n)) {a b : Fin n} (hab : a < b)
    (hno : ∀ i : Fin n, a < i → i ≤ b → ¬ IsRunStartAt σ i) : σ a < σ b := by
  have hstep : ∀ k : ℕ, (hk : a.val + k ≤ b.val) →
      σ a ≤ σ ⟨a.val + k, Nat.lt_of_le_of_lt hk b.isLt⟩ := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have ih_prev := ih (by omega)
      set j : Fin n := ⟨a.val + k + 1, Nat.lt_of_le_of_lt hk b.isLt⟩
      have hnot : ¬ IsRunStartAt σ j :=
        hno j (Fin.lt_def.mpr (by dsimp [j]; omega)) (Fin.le_def.mpr (by dsimp [j]; exact hk))
      rw [isRunStartAt_iff] at hnot
      push Not at hnot
      have hle : σ ⟨a.val + k, Nat.lt_of_le_of_lt (by omega) b.isLt⟩ ≤ σ j := by
        by_contra hlt
        push Not at hlt
        exact absurd (by simpa [j, Nat.add_sub_cancel] using hlt)
          (not_lt_of_ge (hnot.2 (by dsimp [j]; omega)))
      exact ih_prev.trans hle
  have hle : σ a ≤ σ b := by
    have h := hstep (b.val - a.val) (by omega)
    have heq : (⟨a.val + (b.val - a.val), Nat.lt_of_le_of_lt (by omega) b.isLt⟩ : Fin n) = b :=
      Fin.ext (by dsimp only; omega)
    exact heq ▸ h
  exact lt_of_le_of_ne hle fun heq ↦ hab.ne (σ.injective heq)

/-- If `p < q` lie in the same run of `σ`, then `σ p < σ q`. -/
theorem apply_lt_of_runStartOf_eq {n : ℕ} (σ : Perm (Fin n)) {p q : Fin n} (hpq : p < q)
    (heq : runStartOf σ p = runStartOf σ q) : σ p < σ q :=
  apply_lt_of_forall_not_isRunStartAt σ hpq fun _ hpi hiq hrun ↦
    not_le_of_gt (heq ▸ (runStartOf_le σ p).trans_lt hpi)
      (le_runStartOf_of_isRunStartAt hrun hiq)

theorem apply_le_of_runStartOf_eq {n : ℕ} (σ : Perm (Fin n)) {p q : Fin n} (hpq : p ≤ q)
    (heq : runStartOf σ p = runStartOf σ q) : σ p ≤ σ q := by
  rcases eq_or_lt_of_le hpq with rfl | hlt
  · exact le_rfl
  · exact (apply_lt_of_runStartOf_eq σ hlt heq).le

end Runs

/-! ### 2. Flattened partitions and fundamental properties -/

section Flattened

/-- A permutation `σ : Perm (Fin n)` is a *flattened partition* if the starting entries of its
maximal increasing runs appear in strictly increasing order from left to right. -/
def IsFlattened {n : ℕ} (σ : Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, i < j → IsRunStartAt σ i → IsRunStartAt σ j → σ i < σ j

theorem isFlattened_def {n : ℕ} (σ : Perm (Fin n)) :
    IsFlattened σ ↔ ∀ i j : Fin n, i < j → IsRunStartAt σ i → IsRunStartAt σ j → σ i < σ j :=
  by rfl

theorem isFlattened_iff {n : ℕ} (σ : Perm (Fin n)) :
    IsFlattened σ ↔ ∀ i j : Fin n, i < j → IsRunStartAt σ i → IsRunStartAt σ j → σ i < σ j :=
  by rfl

/-- Computable decidability of `IsFlattened`. -/
@[instance_reducible]
def instDecidablePredIsFlattened (n : ℕ) : DecidablePred (@IsFlattened n) := fun σ ↦
  let _ := instDecidablePredIsRunStartAt σ
  inferInstanceAs
    (Decidable (∀ i j : Fin n, i < j → IsRunStartAt σ i → IsRunStartAt σ j → σ i < σ j))

attribute [local instance] instDecidablePredIsRunStartAt instDecidablePredIsFlattened

@[simp]
theorem isFlattened_zero (σ : Perm (Fin 0)) : IsFlattened σ :=
  fun i ↦ Fin.elim0 i

@[simp]
theorem isFlattened_one (σ : Perm (Fin 1)) : IsFlattened σ := fun i j hij _ _ ↦ by
  rw [Fin.eq_zero i, Fin.eq_zero j] at hij
  exact absurd hij (lt_irrefl _)

@[simp]
theorem isFlattened_perm_one (n : ℕ) : IsFlattened (1 : Perm (Fin n)) := by
  intro i j hij _ _
  simpa using hij

/-- Every flattened partition on `Fin (n + 1)` fixes `0` (starts with `1` in 1-indexed notation). -/
theorem apply_zero_of_isFlattened {n : ℕ} {σ : Perm (Fin (n + 1))} (hσ : IsFlattened σ) :
    σ 0 = 0 := by
  set j := σ.symm 0
  by_contra hne
  have hj0 : j ≠ 0 := fun hj ↦ hne (by simpa [j] using (congrArg σ hj).symm)
  have hjpos : 0 < j.val := Nat.pos_of_ne_zero (fun h ↦ hj0 (Fin.ext h))
  have hj_run : IsRunStartAt σ j := by
    refine Or.inr ⟨hjpos, ?_⟩
    rw [show σ j = 0 from σ.apply_symm_apply 0]
    refine lt_of_le_of_ne (Fin.zero_le _) fun h0 ↦ ?_
    have hval := congrArg Fin.val (σ.injective ((σ.apply_symm_apply 0).trans h0))
    dsimp [j] at hval
    omega
  have hlt := hσ 0 j (Fin.pos_iff_ne_zero.mpr hj0) (isRunStartAt_zero σ) hj_run
  rw [show σ j = 0 from σ.apply_symm_apply 0] at hlt
  exact absurd hlt (Fin.not_lt_zero _)

/-- **Left-placement lemma** (`main.tex` line 226): if `a = σ j` starts a run in a flattened
partition `σ` and `σ i < σ j`, then `i < j`. -/
theorem lt_of_isRunStartAt_of_apply_lt {n : ℕ} {σ : Perm (Fin n)} (hσ : IsFlattened σ)
    {i j : Fin n} (hj : IsRunStartAt σ j) (hlt : σ i < σ j) : i < j := by
  by_contra hge
  push Not at hge
  have hne : j < i := lt_of_le_of_ne hge fun hij ↦ hlt.ne (congrArg σ hij.symm)
  set r := runStartOf σ i
  have hr_le_i : r ≤ i := runStartOf_le σ i
  have hj_le_r : j ≤ r := le_runStartOf_of_isRunStartAt hj hne.le
  have hr_le_val : σ r ≤ σ i := apply_le_of_runStartOf_eq σ hr_le_i (by
    change runStartOf σ (runStartOf σ i) = runStartOf σ i
    exact (runStartOf_eq_self_iff σ r).mpr (runStartOf_mem_runStartSet σ i))
  rcases eq_or_lt_of_le hj_le_r with hjr | hjr
  · rw [← hjr] at hr_le_val
    exact absurd hlt (not_lt_of_ge hr_le_val)
  · have hjr_val := hσ j r hjr hj (runStartOf_mem_runStartSet σ i)
    exact absurd (hjr_val.trans_le hr_le_val) (not_lt_of_gt hlt)

/-- Equivalently, if `x < σ j` and `j` starts a run in `σ`, then `σ.symm x < j`. -/
theorem symm_lt_of_isRunStartAt_of_lt {n : ℕ} {σ : Perm (Fin n)} (hσ : IsFlattened σ)
    {j : Fin n} {x : Fin n} (hj : IsRunStartAt σ j) (hx : x < σ j) : σ.symm x < j :=
  lt_of_isRunStartAt_of_apply_lt hσ hj (by simpa using hx)

/-- Every run of a flattened partition has length at least `2`: if `i` starts a run and
`i.val + 1 < n`, then `i + 1` does not start a run. -/
theorem not_isRunStartAt_succ_of_isRunStartAt {n : ℕ} {σ : Perm (Fin n)} (hσ : IsFlattened σ)
    {i : Fin n} (hi : IsRunStartAt σ i) (hlt_n : i.val + 1 < n) :
    ¬ IsRunStartAt σ ⟨i.val + 1, hlt_n⟩ := by
  intro hsucc
  set i1 : Fin n := ⟨i.val + 1, hlt_n⟩
  have hval : σ i < σ i1 := hσ i i1 (Fin.lt_def.mpr (Nat.lt_succ_self _)) hi hsucc
  rw [isRunStartAt_iff] at hsucc
  rcases hsucc with h0 | ⟨_, hdec⟩
  · dsimp [i1] at h0; omega
  · have heq : (⟨i1.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i1.isLt⟩ : Fin n) = i :=
      Fin.ext (Nat.add_sub_cancel i.val 1)
    rw [heq] at hdec
    exact lt_asymm hval hdec

/-- Every flattened partition on `Fin n` (`n ≥ 1`) satisfies `2 * σ.runCount ≤ n + 1`. -/
theorem two_mul_runCount_le_add_one {n : ℕ} {σ : Perm (Fin n)} (hσ : IsFlattened σ) :
    2 * runCount σ ≤ n + 1 := by
  rcases n with _ | m
  · simp
  · set rmax := (runStartSet σ).max' ⟨0, (mem_runStartSet_iff σ 0).mpr (isRunStartAt_zero σ)⟩
    set nonlast := (runStartSet σ).erase rmax
    let f : Fin (m + 1) → Fin (m + 1) := fun i ↦
      ⟨(i.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩
    have hf_eq : ∀ b ∈ nonlast, ∃ hlt : b.val + 1 < m + 1,
        f b = ⟨b.val + 1, hlt⟩ ∧ ¬ IsRunStartAt σ ⟨b.val + 1, hlt⟩ := by
      intro b hb
      have hbr : b < rmax :=
        lt_of_le_of_ne (Finset.le_max' _ _ (Finset.mem_of_mem_erase hb))
          (Finset.ne_of_mem_erase hb)
      have hb_run : IsRunStartAt σ b := (mem_runStartSet_iff σ b).mp (Finset.mem_of_mem_erase hb)
      have hlt : b.val + 1 < m + 1 := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt (Fin.lt_def.mp hbr))
        rmax.isLt
      exact ⟨hlt, Fin.ext (Nat.mod_eq_of_lt hlt),
        not_isRunStartAt_succ_of_isRunStartAt hσ hb_run hlt⟩
    have hdisj : Disjoint nonlast (nonlast.image f) := by
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha2
      obtain ⟨_, hfb, hnot⟩ := hf_eq b hb
      rw [hfb] at ha1
      exact hnot ((mem_runStartSet_iff σ _).mp (Finset.mem_of_mem_erase ha1))
    have hinj : Set.InjOn f nonlast := by
      intro a ha b hb hab
      obtain ⟨_, hfa, _⟩ := hf_eq a ha
      obtain ⟨_, hfb, _⟩ := hf_eq b hb
      rw [hfa, hfb, Fin.ext_iff] at hab
      exact Fin.ext (by dsimp only at hab; omega)
    have hrmax_not_mem : rmax ∉ nonlast ∪ nonlast.image f := by
      simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
      refine ⟨Finset.notMem_erase rmax _, fun b hb hfb_eq ↦ ?_⟩
      obtain ⟨_, hfb, hnot⟩ := hf_eq b hb
      rw [hfb] at hfb_eq
      have hrmax_run : IsRunStartAt σ rmax :=
        (mem_runStartSet_iff σ rmax).mp (Finset.max'_mem _ _)
      exact hnot (hfb_eq ▸ hrmax_run)
    have hunion : (insert rmax (nonlast ∪ nonlast.image f)).card ≤ m + 1 :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin (m + 1))
    rw [Finset.card_insert_of_notMem hrmax_not_mem, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injOn hinj] at hunion
    have hnl_card : nonlast.card + 1 = runCount σ := by
      rw [runCount_def]
      exact Finset.card_erase_add_one (Finset.max'_mem _ _)
    omega

/-- The finset of all flattened partitions over `Fin n`. -/
def flattenedPerms (n : ℕ) : Finset (Perm (Fin n)) :=
  Finset.univ.filter IsFlattened

theorem flattenedPerms_def (n : ℕ) :
    flattenedPerms n = Finset.univ.filter IsFlattened := by rfl

@[simp, grind =]
theorem mem_flattenedPerms_iff {n : ℕ} (σ : Perm (Fin n)) :
    σ ∈ flattenedPerms n ↔ IsFlattened σ := by
  simp [flattenedPerms_def]

/-- The finset of flattened partitions over `Fin n` having exactly `k` runs. -/
def flattenedPermsRuns (n k : ℕ) : Finset (Perm (Fin n)) :=
  (flattenedPerms n).filter (fun σ ↦ runCount σ = k)

theorem flattenedPermsRuns_def (n k : ℕ) :
    flattenedPermsRuns n k = (flattenedPerms n).filter (fun σ ↦ runCount σ = k) := by rfl

@[simp, grind =]
theorem mem_flattenedPermsRuns_iff {n k : ℕ} (σ : Perm (Fin n)) :
    σ ∈ flattenedPermsRuns n k ↔ IsFlattened σ ∧ runCount σ = k := by
  simp [flattenedPermsRuns_def]

/-- The number `f_{n, k}` of flattened partitions over `[n]` having `k` runs. -/
def flattenedCount (n k : ℕ) : ℕ :=
  (flattenedPermsRuns n k).card

theorem flattenedCount_def (n k : ℕ) :
    flattenedCount n k = (flattenedPermsRuns n k).card := by rfl

@[simp, grind =]
theorem flattenedCount_zero_left (k : ℕ) : flattenedCount 0 k = if k = 0 then 1 else 0 := by
  rw [flattenedCount_def]
  cases k with
  | zero =>
    have hs : flattenedPermsRuns 0 0 = {1} := by
      ext σ; rw [Subsingleton.elim σ 1]; simp
    simp [hs]
  | succ k =>
    have hs : flattenedPermsRuns 0 (k + 1) = ∅ := by
      ext σ; simp [runCount_zero]
    simp [hs]

private lemma eq_one_of_strictMono {n : ℕ} {σ : Perm (Fin n)} (hmono : StrictMono σ) : σ = 1 := by
  have hle : ∀ (π : Perm (Fin n)), StrictMono π → ∀ k : ℕ, (hk : k < n) → k ≤ (π ⟨k, hk⟩).val := by
    intro π hπ k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := Fin.lt_def.mp (hπ (Fin.lt_def.mpr
        (show (⟨k, by omega⟩ : Fin n).val < (⟨k + 1, hk⟩ : Fin n).val from Nat.lt_succ_self k)))
      omega
  have hsymm : StrictMono σ.symm := fun a b hab ↦ by
    by_contra hge
    exact not_lt_of_ge (hmono.monotone (not_lt.mp hge)) (by simpa using hab)
  ext i
  exact le_antisymm
    (by simpa using hle σ.symm hsymm (σ i).val (σ i).isLt)
    (hle σ hmono i.val i.isLt)

/-- For `n ≥ 1`, there is a unique flattened partition with `1` run, namely the identity. -/
@[simp, grind =]
theorem flattenedCount_one_right {n : ℕ} (hn : 1 ≤ n) : flattenedCount n 1 = 1 := by
  rw [flattenedCount_def, Finset.card_eq_one]
  refine ⟨1, ?_⟩
  ext σ
  simp only [mem_flattenedPermsRuns_iff, Finset.mem_singleton]
  refine ⟨fun ⟨_, hrun⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases n with _ | m
    · omega
    · rw [runCount_succ_eq_descentCount_add_one] at hrun
      have hdes : σ.descentCount = 0 := by omega
      rw [Equiv.Perm.descentCount_succ_eq_card_filter, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff] at hdes
      have hmono : StrictMono σ := Fin.strictMono_iff_lt_succ.mpr fun j ↦ by
        have hnot : ¬ σ j.succ < σ j.castSucc := by simpa using hdes (Finset.mem_univ j)
        exact lt_of_le_of_ne (not_lt.mp hnot) fun heq ↦ Fin.castSucc_lt_succ.ne (σ.injective heq)
      exact eq_one_of_strictMono hmono
  · subst h
    refine ⟨isFlattened_perm_one n, ?_⟩
    rw [runCount_perm_one, ite_eq_right_iff]
    intro h0; omega

/-- For `n + 1 < 2 * k`, `f_{n, k} = 0`. -/
theorem flattenedCount_eq_zero_of_add_one_lt_two_mul {n k : ℕ} (hk : n + 1 < 2 * k) :
    flattenedCount n k = 0 := by
  rw [flattenedCount_def, flattenedPermsRuns_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro σ hσ hrun
  have hle := two_mul_runCount_le_add_one ((mem_flattenedPerms_iff σ).mp hσ)
  omega

/-- For `2 ≤ n ≤ k`, `f_{n, k} = 0` (`main.tex` line 196). -/
theorem flattenedCount_eq_zero_of_le {n k : ℕ} (hn : 2 ≤ n) (hk : n ≤ k) :
    flattenedCount n k = 0 :=
  flattenedCount_eq_zero_of_add_one_lt_two_mul (by omega)

/-- For `1 ≤ n`, `f_{n, 0} = 0`. -/
@[simp, grind =]
theorem flattenedCount_zero_right {n : ℕ} (hn : 1 ≤ n) : flattenedCount n 0 = 0 := by
  rw [flattenedCount_def, flattenedPermsRuns_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro σ _ hrun
  have hpos := one_le_runCount hn σ
  omega

/-- Total number of flattened partitions over `Fin n` is the sum of `f_{n, k}` for `0 ≤ k ≤ n`. -/
theorem card_flattenedPerms_eq_sum (n : ℕ) :
    (flattenedPerms n).card = ∑ k ∈ Finset.range (n + 1), flattenedCount n k := by
  have hmaps : ∀ σ ∈ flattenedPerms n, runCount σ ∈ Finset.range (n + 1) := fun σ _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (runCount_le σ))
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [flattenedCount_def, flattenedPermsRuns_def]

end Flattened

/-! ### 3. Maximal run count and distinguished subsets C, K, L -/

section Subsets

/-- The maximal number `a_n` of runs among flattened partitions over `[n]`. -/
def maxFlattenedRuns (n : ℕ) : ℕ :=
  (flattenedPerms n).sup runCount

theorem maxFlattenedRuns_def (n : ℕ) :
    maxFlattenedRuns n = (flattenedPerms n).sup runCount := by rfl

@[simp, grind =]
theorem maxFlattenedRuns_zero : maxFlattenedRuns 0 = 0 := by
  have h : flattenedPerms 0 = {1} := by ext σ; rw [Subsingleton.elim σ 1]; simp
  rw [maxFlattenedRuns_def, h, Finset.sup_singleton, runCount_zero]

@[simp, grind =]
theorem maxFlattenedRuns_one : maxFlattenedRuns 1 = 1 := by
  have h : flattenedPerms 1 = {1} := by ext σ; rw [Subsingleton.elim σ 1]; simp
  rw [maxFlattenedRuns_def, h, Finset.sup_singleton, runCount_one]

theorem runCount_le_maxFlattenedRuns {n : ℕ} {σ : Perm (Fin n)} (hσ : IsFlattened σ) :
    runCount σ ≤ maxFlattenedRuns n :=
  Finset.le_sup ((mem_flattenedPerms_iff σ).mpr hσ)

theorem exists_mem_flattenedPerms_runCount_eq_maxFlattenedRuns (n : ℕ) :
    ∃ σ ∈ flattenedPerms n, runCount σ = maxFlattenedRuns n := by
  have hne : (flattenedPerms n).Nonempty :=
    ⟨1, (mem_flattenedPerms_iff 1).mpr (isFlattened_perm_one n)⟩
  obtain ⟨σ, hσ, hmax⟩ := Finset.exists_mem_eq_sup (flattenedPerms n) hne runCount
  exact ⟨σ, hσ, hmax.symm⟩

theorem two_mul_maxFlattenedRuns_le_add_one (n : ℕ) : 2 * maxFlattenedRuns n ≤ n + 1 := by
  obtain ⟨σ, hσ, hrun⟩ := exists_mem_flattenedPerms_runCount_eq_maxFlattenedRuns n
  rw [← hrun]
  exact two_mul_runCount_le_add_one ((mem_flattenedPerms_iff σ).mp hσ)

/-- Predicate characterizing `\mathcal{C}_{n, k}`: position `2` exists (`2 < n`) and starts a
run (`1 X 2 ...` in 1-indexed notation). -/
def IsCType {n : ℕ} (σ : Perm (Fin n)) : Prop :=
  if h : 2 < n then IsRunStartAt σ ⟨2, h⟩ else False

/-- Computable decidability of `IsCType`. -/
@[instance_reducible]
def instDecidablePredIsCType (n : ℕ) : DecidablePred (@IsCType n) := fun σ ↦
  let _ := instDecidablePredIsRunStartAt σ
  if h : 2 < n then
    decidable_of_iff (IsRunStartAt σ ⟨2, h⟩) (by simp [IsCType, h])
  else isFalse (by simp [IsCType, h])

/-- Predicate defining `\mathcal{K}_{n, k}`: the maximum value `n - 1` sits either at the very end
or between `x` and `y` with `y < x` (pattern `2n1`). -/
def IsKType {n : ℕ} (σ : Perm (Fin n)) : Prop :=
  if hn : 0 < n then
    let j := σ.symm ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    j.val + 1 = n ∨
      (0 < j.val ∧ ∃ h1 : j.val + 1 < n,
        σ ⟨j.val + 1, h1⟩ < σ ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩)
  else False

/-- Predicate defining `\mathcal{L}_{n, k}`: the maximum value `n - 1` sits strictly inside `σ`
between `x` and `y` with `x < y` (pattern `1n2`). -/
def IsLType {n : ℕ} (σ : Perm (Fin n)) : Prop :=
  if hn : 0 < n then
    let j := σ.symm ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    0 < j.val ∧ ∃ h1 : j.val + 1 < n,
      σ ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ < σ ⟨j.val + 1, h1⟩
  else False

/-- Computable decidability of `IsKType`. -/
@[instance_reducible]
def instDecidablePredIsKType (n : ℕ) : DecidablePred (@IsKType n) := fun σ ↦
  if hn : 0 < n then
    let j := σ.symm ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    decidable_of_iff
      (j.val + 1 = n ∨
        (0 < j.val ∧ ∃ h1 : j.val + 1 < n,
          σ ⟨j.val + 1, h1⟩ < σ ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩))
      (by simp [IsKType, hn, j])
  else isFalse (by simp [IsKType, hn])

/-- Computable decidability of `IsLType`. -/
@[instance_reducible]
def instDecidablePredIsLType (n : ℕ) : DecidablePred (@IsLType n) := fun σ ↦
  if hn : 0 < n then
    let j := σ.symm ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    decidable_of_iff
      (0 < j.val ∧ ∃ h1 : j.val + 1 < n,
        σ ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ < σ ⟨j.val + 1, h1⟩)
      (by simp [IsLType, hn, j])
  else isFalse (by simp [IsLType, hn])

attribute [local instance] instDecidablePredIsCType instDecidablePredIsKType
  instDecidablePredIsLType

/-- The subset `\mathcal{C}_{n, k}` of flattened partitions over `[n]` with `k` runs whose first
run has length `2` (`1 X 2 ...` with `X ∈ {3, ..., n}`). -/
def cSet (n k : ℕ) : Finset (Perm (Fin n)) :=
  (flattenedPermsRuns n k).filter IsCType

/-- The subset `\mathcal{K}_{n, k}` of `flattenedPermsRuns n k`. -/
def kSet (n k : ℕ) : Finset (Perm (Fin n)) :=
  (flattenedPermsRuns n k).filter IsKType

/-- The subset `\mathcal{L}_{n, k}` of `flattenedPermsRuns n k`. -/
def lSet (n k : ℕ) : Finset (Perm (Fin n)) :=
  (flattenedPermsRuns n k).filter IsLType

theorem cSet_def (n k : ℕ) : cSet n k = (flattenedPermsRuns n k).filter IsCType := by rfl
theorem kSet_def (n k : ℕ) : kSet n k = (flattenedPermsRuns n k).filter IsKType := by rfl
theorem lSet_def (n k : ℕ) : lSet n k = (flattenedPermsRuns n k).filter IsLType := by rfl

@[simp, grind =]
theorem mem_cSet_iff {n k : ℕ} (σ : Perm (Fin n)) :
    σ ∈ cSet n k ↔ σ ∈ flattenedPermsRuns n k ∧ IsCType σ := by
  simp [cSet_def]

@[simp, grind =]
theorem mem_kSet_iff {n k : ℕ} (σ : Perm (Fin n)) :
    σ ∈ kSet n k ↔ σ ∈ flattenedPermsRuns n k ∧ IsKType σ := by
  simp [kSet_def]

@[simp, grind =]
theorem mem_lSet_iff {n k : ℕ} (σ : Perm (Fin n)) :
    σ ∈ lSet n k ↔ σ ∈ flattenedPermsRuns n k ∧ IsLType σ := by
  simp [lSet_def]

theorem isCType_iff {n : ℕ} (σ : Perm (Fin n)) :
    IsCType σ ↔ ∃ h : 2 < n, IsRunStartAt σ ⟨2, h⟩ := by
  by_cases h : 2 < n
  · simp [IsCType, h]
  · simp [IsCType, h]

theorem isKType_iff_of_pos {n : ℕ} (hn : 0 < n) (σ : Perm (Fin n)) :
    IsKType σ ↔
      let j := σ.symm ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
      j.val + 1 = n ∨
        (0 < j.val ∧ ∃ h1 : j.val + 1 < n,
          σ ⟨j.val + 1, h1⟩ < σ ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩) := by
  simp [IsKType, hn]

theorem isLType_iff_of_pos {n : ℕ} (hn : 0 < n) (σ : Perm (Fin n)) :
    IsLType σ ↔
      let j := σ.symm ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
      0 < j.val ∧ ∃ h1 : j.val + 1 < n,
        σ ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ < σ ⟨j.val + 1, h1⟩ := by
  simp [IsLType, hn]

/-- Characterization of `cSet n k`: permutations in `flattenedPermsRuns n k` of the form
`1 X 2 ...` (`σ 0 = 0`, `σ 2 = 1`, `1 < σ 1` in 0-indexed `Fin n`). -/
theorem mem_cSet_iff_values {n k : ℕ} (σ : Perm (Fin n)) :
    σ ∈ cSet n k ↔
      σ ∈ flattenedPermsRuns n k ∧
        ∃ h : 2 < n, σ ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧
          σ ⟨2, h⟩ = ⟨1, by omega⟩ ∧ (⟨1, by omega⟩ : Fin n) < σ ⟨1, by omega⟩ := by
  rw [mem_cSet_iff, isCType_iff]
  refine and_congr_right fun hσ ↦ ?_
  have hflat : IsFlattened σ := ((mem_flattenedPermsRuns_iff σ).mp hσ).1
  constructor
  · rintro ⟨h2n, hrun2⟩
    have h0 : σ ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
      rcases n with _ | m
      · omega
      · exact apply_zero_of_isFlattened hflat
    have hpos1 : (⟨0, by omega⟩ : Fin n) < σ ⟨2, h2n⟩ := by
      rw [← h0]
      exact hflat ⟨0, by omega⟩ ⟨2, h2n⟩ (Fin.lt_def.mpr (by simp)) (Or.inl rfl) hrun2
    have hrun2_lt : σ ⟨2, h2n⟩ < σ ⟨1, by omega⟩ := by
      rw [isRunStartAt_iff] at hrun2
      rcases hrun2 with hz | ⟨_, hdec⟩
      · dsimp at hz; omega
      · exact hdec
    have hσ2 : σ ⟨2, h2n⟩ = ⟨1, by omega⟩ := by
      refine le_antisymm ?_ hpos1
      by_contra hgt
      push Not at hgt
      have hsymm : σ.symm ⟨1, by omega⟩ < ⟨2, h2n⟩ :=
        symm_lt_of_isRunStartAt_of_lt hflat hrun2 hgt
      have hval := Fin.lt_def.mp hsymm
      dsimp at hval
      have hne0 : (σ.symm ⟨1, by omega⟩).val ≠ 0 := fun hv ↦ by
        have h01 := congrArg σ (Fin.ext (by simpa using hv) : σ.symm ⟨1, by omega⟩ = ⟨0, by omega⟩)
        rw [σ.apply_symm_apply, h0] at h01
        have h10 := congrArg Fin.val h01
        dsimp at h10; omega
      have h1' : σ.symm ⟨1, by omega⟩ = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hσ1 : σ ⟨1, by omega⟩ = ⟨1, by omega⟩ :=
        (congrArg σ h1').symm.trans (σ.apply_symm_apply _)
      rw [hσ1] at hrun2_lt
      have h0lt := Fin.lt_def.mp hpos1
      have hlt1 := Fin.lt_def.mp hrun2_lt
      dsimp at h0lt hlt1; omega
    refine ⟨h2n, h0, hσ2, ?_⟩
    rw [hσ2] at hrun2_lt
    exact hrun2_lt
  · rintro ⟨h2n, _, hσ2, hσ1⟩
    refine ⟨h2n, Or.inr ⟨by simp, ?_⟩⟩
    change σ ⟨2, h2n⟩ < σ ⟨1, by omega⟩
    rw [hσ2]
    exact hσ1

/-- **Remark 5**: `\mathcal{K}_{n, k}` and `\mathcal{L}_{n, k}` are disjoint. -/
theorem disjoint_kSet_lSet (n k : ℕ) : Disjoint (kSet n k) (lSet n k) := by
  rw [Finset.disjoint_left]
  intro σ hK hL
  rw [mem_kSet_iff] at hK
  rw [mem_lSet_iff] at hL
  by_cases hn : 0 < n
  · rw [isKType_iff_of_pos hn] at hK
    rw [isLType_iff_of_pos hn] at hL
    rcases hL.2 with ⟨_, h1, hltL⟩
    rcases hK.2 with hlast | ⟨_, h1', hltK⟩
    · omega
    · exact lt_asymm hltL hltK
  · simp [IsKType, hn] at hK

/-- **Remark 5**: `\mathcal{K}_{n, k}` and `\mathcal{L}_{n, k}` cover
`\mathcal{F}_{n, k}` for all `n ≥ 1`. -/
theorem kSet_union_lSet_eq {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    kSet n k ∪ lSet n k = flattenedPermsRuns n k := by
  ext σ
  simp only [Finset.mem_union, mem_kSet_iff, mem_lSet_iff]
  refine ⟨fun h ↦ h.elim And.left And.left, fun hσ ↦ ?_⟩
  have hflat : IsFlattened σ := ((mem_flattenedPermsRuns_iff σ).mp hσ).1
  rw [isKType_iff_of_pos hn, isLType_iff_of_pos hn]
  set j := σ.symm ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  by_cases hlast : j.val + 1 = n
  · exact Or.inl ⟨hσ, Or.inl hlast⟩
  · have hlt1 : j.val + 1 < n := by omega
    rcases n with _ | m
    · omega
    · have h0 : σ 0 = 0 := apply_zero_of_isFlattened hflat
      have hj0 : 0 < j.val := by
        by_contra hle
        have hjz : j = 0 := Fin.ext (by simp [show j.val = 0 by omega])
        have hmax : (0 : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ := by
          calc
            (0 : Fin (m + 1)) = σ 0 := h0.symm
            _ = σ j := by rw [hjz]
            _ = ⟨m, Nat.lt_succ_self m⟩ := σ.apply_symm_apply _
        have h0m := congrArg Fin.val hmax
        simp at h0m
        omega
      have hne :
          σ ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ ≠
            σ ⟨j.val + 1, hlt1⟩ := fun heq ↦ by
        have hval := congrArg Fin.val (σ.injective heq)
        dsimp at hval; omega
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inr ⟨hσ, hj0, hlt1, hlt⟩
      · exact Or.inl ⟨hσ, Or.inr ⟨hj0, hlt1, hgt⟩⟩

end Subsets

end Papers.arxiv_2007_03821
