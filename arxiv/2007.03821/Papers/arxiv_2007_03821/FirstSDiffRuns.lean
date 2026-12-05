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

public import Papers.arxiv_2007_03821.TwoRunsRecurrence

import Mathlib.Tactic.Linarith

/-!
# Flattened Partitions Whose First $s$ Integers Belong to Different Runs

Formalizes the combinatorial enumerations, recurrences, and table checks for $f_{n, k}^{(s)}$
(`arXiv:2007.03821v1`, Section 1 Tables 2–3 and Section 3 Theorem ):

- Core definitions `FirstSDiffRuns`, `flattenedDiffRuns`, and `flattenedDiffCount`
  ($f_{n, k}^{(s)}$), characterizing flattened partitions whose first $s$ entries start distinct
  runs.
- One-step recurrence `flattenedDiffCount_succ`:
  $f_{n+s+1, k}^{(s+1)} = \sum_{i=1}^n \binom{n}{i} f_{n+s-i, k-1}^{(s)}$ for $s, k \ge 1$.
- Repaired Theorem  (`flattenedDiffCount_add_eq_iteratedChooseSum` and
  `flattenedDiffCount_add_eq_iteratedChooseSum_sub_one`, together with multi-index tuple sums
  `flattenedDiffCount_add_eq_tuple_sum` and `flattenedDiffCount_add_eq_tuple_sum_sub_one`),
  plus counterexamples `source_ppp_false_s1` and `source_ppp_false_s2` refuting the off-by-one
  source formula `\eqref{ppp}`.
- Complete verification of Tables 2 (`tab:t3`, $s = 2$) and 3 (`tab:t4`, $s = 3$), recording the
  source arithmetic errata at $f_{7,3}^{(2)} = 105 \ne 106$, $f_{7,4}^{(2)} = 15 \ne 14$, and
  $f_{8,4}^{(3)} = 140 \ne 139$.

## Main declarations

- `Papers.arxiv_2007_03821.FirstSDiffRuns`, `Papers.arxiv_2007_03821.flattenedDiffRuns`,
  `Papers.arxiv_2007_03821.flattenedDiffCount`.
- `Papers.arxiv_2007_03821.flattenedDiffCount_succ`.
- `Papers.arxiv_2007_03821.iteratedChooseSum`,
  `Papers.arxiv_2007_03821.flattenedDiffCount_add_eq_iteratedChooseSum`,
  `Papers.arxiv_2007_03821.flattenedDiffCount_add_eq_iteratedChooseSum_sub_one`,
  `Papers.arxiv_2007_03821.source_ppp_false_s1`,
  `Papers.arxiv_2007_03821.source_ppp_false_s2`.
- `Papers.arxiv_2007_03821.table2_vals`, `Papers.arxiv_2007_03821.table3_vals`.

## Source correspondence

- `main.tex` (v1):
  - Section 1 (`main.tex:152-189`), Tables  and .
  - Section 3 (, `main.tex:357-367`), Theorem .

## Formalization Notes

- `main.tex:166` (Table ): lists $f_{7,3}^{(2)} = 106$ and $f_{7,4}^{(2)} = 14$;
  the true values are $105$ and $15$.
- `main.tex:183` (Table ): lists $f_{8,4}^{(3)} = 139$; the true value is $140$.
- `main.tex:360-362` (Theorem ): uses an $s$-fold binomial product times
  $f_{n - \sum_{j=1}^s i_j, k - s}$ without subtracting $1$ from the $s$-th binomial factor,
  failing already at $(s, n, k) = (1, 3, 2)$ ($4 \ne 6$) and $(2, 4, 3)$ ($22 \ne 36$).
-/

public section

namespace Papers.arxiv_2007_03821

open Equiv (Perm)
open Finset

/-! ### 1. First $s$ elements in different runs -/

section Core

/-- A permutation `σ : Perm (Fin n)` has its first `s` elements (`0, ..., s - 1` in `Fin n`) in
different runs if `s ≤ n` and their run-starting positions are pairwise distinct. -/
def FirstSDiffRuns {n : ℕ} (s : ℕ) (σ : Perm (Fin n)) : Prop :=
  ∃ hs : s ≤ n,
    ∀ a b : Fin s, a ≠ b →
      runStartOf σ (σ.symm ⟨a.val, lt_of_lt_of_le a.isLt hs⟩) ≠
        runStartOf σ (σ.symm ⟨b.val, lt_of_lt_of_le b.isLt hs⟩)

theorem firstSDiffRuns_def {n : ℕ} (s : ℕ) (σ : Perm (Fin n)) :
    FirstSDiffRuns s σ ↔
      ∃ hs : s ≤ n,
        ∀ a b : Fin s, a ≠ b →
          runStartOf σ (σ.symm ⟨a.val, lt_of_lt_of_le a.isLt hs⟩) ≠
            runStartOf σ (σ.symm ⟨b.val, lt_of_lt_of_le b.isLt hs⟩) :=
  Iff.rfl

theorem firstSDiffRuns_iff_of_le {n s : ℕ} (hs : s ≤ n) (σ : Perm (Fin n)) :
    FirstSDiffRuns s σ ↔
      ∀ a b : Fin s, a ≠ b →
        runStartOf σ (σ.symm ⟨a.val, lt_of_lt_of_le a.isLt hs⟩) ≠
          runStartOf σ (σ.symm ⟨b.val, lt_of_lt_of_le b.isLt hs⟩) :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hs, h⟩⟩

theorem FirstSDiffRuns.le {n s : ℕ} {σ : Perm (Fin n)} (h : FirstSDiffRuns s σ) : s ≤ n :=
  h.1

/-- Computable decidability of `FirstSDiffRuns`. -/
@[instance_reducible]
def instDecidablePredFirstSDiffRuns (n s : ℕ) : DecidablePred (@FirstSDiffRuns n s) := fun σ ↦
  if hs : s ≤ n then
    decidable_of_iff
      (∀ a b : Fin s, a ≠ b →
        runStartOf σ (σ.symm ⟨a.val, lt_of_lt_of_le a.isLt hs⟩) ≠
          runStartOf σ (σ.symm ⟨b.val, lt_of_lt_of_le b.isLt hs⟩))
      (firstSDiffRuns_iff_of_le hs σ).symm
  else isFalse fun h ↦ hs h.le

attribute [local instance] instDecidablePredFirstSDiffRuns

/-- The first `s` elements lie in distinct runs iff each of them is a run-starting entry. -/
theorem firstSDiffRuns_iff_forall_isRunStartAt {n s : ℕ} (hs : s ≤ n) (σ : Perm (Fin n)) :
    FirstSDiffRuns s σ ↔
      ∀ a : Fin s, IsRunStartAt σ (σ.symm ⟨a.val, lt_of_lt_of_le a.isLt hs⟩) := by
  rw [firstSDiffRuns_iff_of_le hs]
  constructor
  · intro hdiff a
    set p := σ.symm ⟨a.val, lt_of_lt_of_le a.isLt hs⟩
    set r := runStartOf σ p
    have hr_run : IsRunStartAt σ r := runStartOf_mem_runStartSet σ p
    have hr_le : r ≤ p := runStartOf_le σ p
    rcases eq_or_lt_of_le hr_le with heq | hlt
    · exact heq ▸ hr_run
    · have hself : runStartOf σ r = r := (runStartOf_eq_self_iff σ r).mpr hr_run
      have hval : σ r < σ p := apply_lt_of_runStartOf_eq σ hlt hself
      rw [show σ p = ⟨a.val, lt_of_lt_of_le a.isLt hs⟩ from σ.apply_symm_apply _] at hval
      have hrb : (σ r).val < s := (Fin.lt_def.mp hval).trans a.isLt
      let b : Fin s := ⟨(σ r).val, hrb⟩
      have hne : b ≠ a := fun hab ↦
        (Fin.lt_def.mp hval).ne (congrArg (Fin.val : Fin s → ℕ) hab)
      have hsymm_b : σ.symm ⟨b.val, lt_of_lt_of_le b.isLt hs⟩ = r :=
        σ.injective (by simp [b])
      have heq_r : runStartOf σ (σ.symm ⟨b.val, lt_of_lt_of_le b.isLt hs⟩) =
          runStartOf σ p := by
        rw [hsymm_b, hself]
      exact absurd heq_r (hdiff b a hne)
  · intro hrun a b hab heq
    have ha := (runStartOf_eq_self_iff σ _).mpr (hrun a)
    have hb := (runStartOf_eq_self_iff σ _).mpr (hrun b)
    rw [ha, hb] at heq
    have hval := congrArg Fin.val (σ.symm.injective heq)
    dsimp only at hval
    exact hab (Fin.ext hval)

theorem le_runCount_of_firstSDiffRuns {n s : ℕ} {σ : Perm (Fin n)} (h : FirstSDiffRuns s σ) :
    s ≤ runCount σ := by
  have hs : s ≤ n := h.le
  have hrun := (firstSDiffRuns_iff_forall_isRunStartAt hs σ).mp h
  let f : Fin s → Fin n := fun a ↦ σ.symm ⟨a.val, lt_of_lt_of_le a.isLt hs⟩
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    have hv := congrArg Fin.val (σ.symm.injective hab)
    dsimp only at hv
    exact Fin.ext hv
  have hsub : Finset.univ.image f ⊆ runStartSet σ := by
    intro p hp
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hp
    exact (mem_runStartSet_iff σ _).mpr (hrun a)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin, ← runCount_def] at hle
  exact hle

/-- In a flattened partition with `FirstSDiffRuns s σ`, the positions of `0, ..., s - 1` are
strictly increasing. -/
theorem symm_strictMono_of_firstSDiffRuns {n s : ℕ} {σ : Perm (Fin n)} (hσ : IsFlattened σ)
    (hdiff : FirstSDiffRuns s σ) :
    StrictMono (fun a : Fin s ↦ σ.symm ⟨a.val, lt_of_lt_of_le a.isLt hdiff.le⟩) := by
  intro a b hab
  have hrun := (firstSDiffRuns_iff_forall_isRunStartAt hdiff.le σ).mp hdiff b
  exact symm_lt_of_isRunStartAt_of_lt hσ hrun (by
    rw [σ.apply_symm_apply]
    exact Fin.lt_def.mpr hab)

/-- The finset of flattened partitions over `[n]` with `k` runs whose first `s` elements lie in
different runs. -/
def flattenedDiffRuns (s n k : ℕ) : Finset (Perm (Fin n)) :=
  (flattenedPermsRuns n k).filter (FirstSDiffRuns s)

theorem flattenedDiffRuns_def (s n k : ℕ) :
    flattenedDiffRuns s n k = (flattenedPermsRuns n k).filter (FirstSDiffRuns s) := by rfl

@[simp, grind =]
theorem mem_flattenedDiffRuns_iff {s n k : ℕ} (σ : Perm (Fin n)) :
    σ ∈ flattenedDiffRuns s n k ↔
      IsFlattened σ ∧ runCount σ = k ∧ FirstSDiffRuns s σ := by
  simp [flattenedDiffRuns_def, and_assoc]

/-- The count `f_{n, k}^{(s)}` of flattened partitions over `[n]` having `k` runs with the first
`s` integers in different runs. -/
def flattenedDiffCount (s n k : ℕ) : ℕ :=
  (flattenedDiffRuns s n k).card

theorem flattenedDiffCount_def (s n k : ℕ) :
    flattenedDiffCount s n k = (flattenedDiffRuns s n k).card := by rfl

theorem flattenedDiffCount_le_flattenedCount (s n k : ℕ) :
    flattenedDiffCount s n k ≤ flattenedCount n k := by
  rw [flattenedDiffCount_def, flattenedCount_def, flattenedDiffRuns_def]
  exact Finset.card_filter_le _ _

theorem flattenedDiffCount_eq_zero_of_lt {s n k : ℕ} (hn : n < s) :
    flattenedDiffCount s n k = 0 := by
  rw [flattenedDiffCount_def, flattenedDiffRuns_def, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  intro σ _ hdiff
  exact absurd hdiff.le (not_le_of_gt hn)

theorem flattenedDiffCount_eq_zero_of_k_lt {s n k : ℕ} (hk : k < s) :
    flattenedDiffCount s n k = 0 := by
  rw [flattenedDiffCount_def, flattenedDiffRuns_def, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  intro σ hσ hdiff
  have hr := ((mem_flattenedPermsRuns_iff σ).mp hσ).2
  have hle := le_runCount_of_firstSDiffRuns hdiff
  omega

theorem flattenedDiffCount_eq_zero_of_add_one_lt_two_mul {s n k : ℕ} (hk : n + 1 < 2 * k) :
    flattenedDiffCount s n k = 0 :=
  Nat.eq_zero_of_le_zero
    ((flattenedDiffCount_le_flattenedCount s n k).trans_eq
      (flattenedCount_eq_zero_of_add_one_lt_two_mul hk))

@[simp, grind =]
theorem flattenedDiffCount_zero_left (n k : ℕ) :
    flattenedDiffCount 0 n k = flattenedCount n k := by
  rw [flattenedDiffCount_def, flattenedDiffRuns_def, flattenedCount_def]
  have heq : (flattenedPermsRuns n k).filter (FirstSDiffRuns 0) = flattenedPermsRuns n k := by
    rw [Finset.filter_eq_self]
    intro σ _
    exact ⟨Nat.zero_le n, fun a ↦ Fin.elim0 a⟩
  rw [heq]

@[simp, grind =]
theorem flattenedDiffCount_one_left {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    flattenedDiffCount 1 n k = flattenedCount n k := by
  rw [flattenedDiffCount_def, flattenedDiffRuns_def, flattenedCount_def]
  have heq : (flattenedPermsRuns n k).filter (FirstSDiffRuns 1) = flattenedPermsRuns n k := by
    rw [Finset.filter_eq_self]
    intro σ _
    refine ⟨hn, fun a b hab ↦ ?_⟩
    rw [Fin.eq_zero a, Fin.eq_zero b] at hab
    exact absurd rfl hab
  rw [heq]

theorem flattenedDiffCount_self_eq_zero {s : ℕ} (hs : 2 ≤ s) (k : ℕ) :
    flattenedDiffCount s s k = 0 := by
  by_cases hk : k < s
  · exact flattenedDiffCount_eq_zero_of_k_lt hk
  · exact flattenedDiffCount_eq_zero_of_add_one_lt_two_mul (by omega)

theorem flattenedDiffRuns_two_eq_filter (n k : ℕ) :
    flattenedDiffRuns 2 (n + 2) k =
      (flattenedPermsRuns (n + 2) k).filter (fun σ ↦ σ ⟨1, by omega⟩ ≠ ⟨1, by omega⟩) := by
  ext σ
  simp only [mem_flattenedDiffRuns_iff, Finset.mem_filter, mem_flattenedPermsRuns_iff]
  constructor
  · rintro ⟨hflat, hr, hdiff⟩
    refine ⟨⟨hflat, hr⟩, fun h1 ↦ ?_⟩
    have hrun1 := (firstSDiffRuns_iff_forall_isRunStartAt hdiff.le σ).mp hdiff ⟨1, by omega⟩
    have hsymm1 : σ.symm ⟨1, by omega⟩ = ⟨1, by omega⟩ :=
      σ.injective ((σ.apply_symm_apply _).trans h1.symm)
    rw [hsymm1] at hrun1
    exact not_isRunStartAt_succ_of_isRunStartAt hflat
      ((isRunStartAt_iff σ ⟨0, by omega⟩).mpr (Or.inl rfl)) (by dsimp; omega) hrun1
  · rintro ⟨⟨hflat, hr⟩, h1⟩
    refine ⟨hflat, hr, ?_⟩
    rw [firstSDiffRuns_iff_forall_isRunStartAt (by omega : 2 ≤ n + 2)]
    intro a
    have ha : a.val = 0 ∨ a.val = 1 := by have := a.isLt; omega
    rcases ha with ha0 | ha1
    · have h0 : σ ⟨0, by omega⟩ = ⟨0, by omega⟩ := apply_zero_of_isFlattened hflat
      have hsymm0 : σ.symm ⟨a.val, lt_of_lt_of_le a.isLt (by omega)⟩ = ⟨0, by omega⟩ :=
        σ.injective (by rw [σ.apply_symm_apply, h0]; exact Fin.ext ha0)
      rw [hsymm0]
      exact isRunStartAt_zero σ
    · set p := σ.symm ⟨a.val, lt_of_lt_of_le a.isLt (by omega)⟩
      have hp1 : σ p = ⟨1, by omega⟩ := by
        rw [σ.apply_symm_apply]
        exact Fin.ext ha1
      have h0 : σ ⟨0, by omega⟩ = ⟨0, by omega⟩ := apply_zero_of_isFlattened hflat
      have hp0 : p.val ≠ 0 := fun hz ↦ by
        have h := congrArg σ (Fin.ext hz : p = ⟨0, by omega⟩)
        rw [hp1, h0] at h
        have hv := congrArg Fin.val h
        dsimp only at hv; omega
      have hp_ne1 : p.val ≠ 1 := fun h1v ↦ by
        have h := congrArg σ (Fin.ext h1v : p = ⟨1, by omega⟩)
        rw [hp1] at h
        exact h1 h.symm
      have hp2 : 2 ≤ p.val := by omega
      set r := runStartOf σ p
      have hr_le : r ≤ p := runStartOf_le σ p
      rcases eq_or_lt_of_le hr_le with heq | hlt
      · exact heq ▸ runStartOf_mem_runStartSet σ p
      · have hself : runStartOf σ r = r :=
          (runStartOf_eq_self_iff σ r).mpr (runStartOf_mem_runStartSet σ p)
        have hsr : σ r < σ p := apply_lt_of_runStartOf_eq σ hlt hself
        rw [hp1] at hsr
        have hr0v : (σ r).val = 0 := by
          have := Fin.lt_def.mp hsr; change (σ r).val < 1 at this; omega
        have hr0 : r = ⟨0, by omega⟩ := σ.injective (by rw [h0]; exact Fin.ext hr0v)
        have hno : ∀ q : Fin (n + 2), ⟨1, by omega⟩ < q → q ≤ p → ¬ IsRunStartAt σ q :=
          fun q hq1 hqp hqrun ↦ by
            have hle := Fin.le_def.mp (le_runStartOf_of_isRunStartAt hqrun hqp)
            change q.val ≤ r.val at hle
            rw [hr0] at hle
            have hq1v := Fin.lt_def.mp hq1
            change 1 < q.val at hq1v
            change q.val ≤ 0 at hle
            omega
        have h1p : σ ⟨1, by omega⟩ < σ p :=
          apply_lt_of_forall_not_isRunStartAt σ (Fin.lt_def.mpr (show 1 < p.val by omega)) hno
        rw [hp1] at h1p
        have hv1 : (σ ⟨1, by omega⟩).val = 0 := by
          have := Fin.lt_def.mp h1p; change (σ ⟨1, by omega⟩).val < 1 at this; omega
        have heq0 := σ.injective ((Fin.ext hv1).trans h0.symm)
        have h01 := congrArg Fin.val heq0
        change 1 = 0 at h01
        omega

theorem flattenedDiffCount_two_eq_card_diff_first_run (n : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    flattenedDiffCount 2 (n + 2) k =
      ∑ i ∈ Finset.Icc 1 n, n.choose i * flattenedCount (n + 1 - i) (k - 1) := by
  rw [flattenedDiffCount_def, flattenedDiffRuns_two_eq_filter]
  exact card_diff_first_run_eq n hk

end Core

/-! ### 2. One-step reduction for `f_{n+s+1, k}^{(s+1)}` -/

section OneStepReduction

private lemma isRunStartAt_blockStandardize_pos_iff {n : ℕ} (σ : Perm (Fin n)) (p m : ℕ)
    (hpm : p + m ≤ n) {a : Fin m} (ha : 0 < a.val) :
    IsRunStartAt (σ.blockStandardize p m hpm) a ↔ IsRunStartAt σ ⟨p + a.val, by omega⟩ := by
  have ha_lt := a.isLt
  rw [isRunStartAt_iff, isRunStartAt_iff]
  have hpa : 0 < p + a.val := by omega
  have heq : (⟨(⟨p + a.val, by omega⟩ : Fin n).val - 1,
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by omega)⟩ : Fin n) =
      ⟨p + (a.val - 1), by omega⟩ := Fin.ext (by dsimp; omega)
  constructor
  · rintro (hz | ⟨_, hdec⟩)
    · omega
    · refine Or.inr ⟨hpa, ?_⟩
      rw [heq]
      exact (Equiv.Perm.blockStandardize_lt_iff σ p m hpm a ⟨a.val - 1, by omega⟩).mp hdec
  · rintro (hz | ⟨_, hdec⟩)
    · dsimp at hz; omega
    · refine Or.inr ⟨ha, ?_⟩
      rw [heq] at hdec
      exact (Equiv.Perm.blockStandardize_lt_iff σ p m hpm a ⟨a.val - 1, by omega⟩).mpr hdec

private lemma isFlattened_blockStandardize_of_isRunStartAt {n : ℕ} {σ : Perm (Fin n)}
    (hσ : IsFlattened σ) {p m : ℕ} (hpm : p + m ≤ n) (hp_lt : p < n)
    (hp : IsRunStartAt σ ⟨p, hp_lt⟩) :
    IsFlattened (σ.blockStandardize p m hpm) := by
  rw [isFlattened_iff]
  intro i j hij hi hj
  have hi_lt := i.isLt
  have hj_lt := j.isLt
  have hjpos : 0 < j.val := Nat.lt_of_le_of_lt (Nat.zero_le _) (Fin.lt_def.mp hij)
  have hri : IsRunStartAt σ ⟨p + i.val, by omega⟩ := by
    rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
    · convert hp using 1
      exact Fin.ext (by dsimp; omega)
    · exact (isRunStartAt_blockStandardize_pos_iff σ p m hpm hipos).mp hi
  have hrj : IsRunStartAt σ ⟨p + j.val, by omega⟩ :=
    (isRunStartAt_blockStandardize_pos_iff σ p m hpm hjpos).mp hj
  have hlt := (isFlattened_iff σ).mp hσ ⟨p + i.val, by omega⟩ ⟨p + j.val, by omega⟩
    (Fin.lt_def.mpr (by dsimp; have := Fin.lt_def.mp hij; omega)) hri hrj
  exact (Equiv.Perm.blockStandardize_lt_iff σ p m hpm i j).mpr hlt

private lemma card_upperFinset_s (n s : ℕ) :
    (Finset.univ.filter (fun x : Fin (n + s + 1) ↦ s + 1 ≤ x.val)).card = n := by
  have heq : Finset.univ.filter (fun x : Fin (n + s + 1) ↦ s + 1 ≤ x.val) =
      Finset.univ.image (fun j : Fin n ↦ (⟨j.val + (s + 1), by omega⟩ : Fin (n + s + 1))) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hx ↦ ⟨⟨x.val - (s + 1), by omega⟩, Fin.ext (by dsimp; omega)⟩,
      fun ⟨j, hj⟩ ↦ by rw [← hj]; dsimp; omega⟩
  rw [heq, Finset.card_image_of_injective _ fun a b h ↦ by
    have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega), Finset.card_fin]

private lemma orderIsoOfFin_compl_small {N m s : ℕ} (hsm : s ≤ m) (hmN : m < N)
    {S : Finset (Fin N)} (h0 : (⟨0, Nat.zero_lt_of_lt hmN⟩ : Fin N) ∉ S)
    (hS : S.card = N - 1 - m) (hSU : ∀ x ∈ S, s + 1 ≤ x.val) (b : Fin s) :
    ((insert (⟨0, Nat.zero_lt_of_lt hmN⟩ : Fin N) S)ᶜ.orderIsoOfFin
        (card_compl_insert_zero hmN h0 hS) ⟨b.val, lt_of_lt_of_le b.isLt hsm⟩ : Fin N) =
      ⟨b.val + 1, by omega⟩ := by
  set Ac := (insert (⟨0, Nat.zero_lt_of_lt hmN⟩ : Fin N) S)ᶜ
  have hAc := card_compl_insert_zero hmN h0 hS
  have hx_mem : (⟨b.val + 1, by omega⟩ : Fin N) ∈ Ac := by
    simp only [Ac, Finset.mem_compl, Finset.mem_insert, not_or]
    refine ⟨fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega, fun hSm ↦ ?_⟩
    have hle := hSU _ hSm; change s + 1 ≤ b.val + 1 at hle; have := b.isLt; omega
  set j := (Ac.orderIsoOfFin hAc).symm ⟨⟨b.val + 1, by omega⟩, hx_mem⟩
  have hmap :
      (Finset.univ.filter (fun i : Fin m ↦ i < j)).image
          (fun i : Fin m ↦ (Ac.orderIsoOfFin hAc i : Fin N)) =
        initRunSubset N b.val := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_initRunSubset_iff]
    constructor
    · rintro ⟨i, hij, rfl⟩
      have hne0 : (Ac.orderIsoOfFin hAc i : Fin N) ≠ ⟨0, Nat.zero_lt_of_lt hmN⟩ := fun h ↦ by
        have hm := (Ac.orderIsoOfFin hAc i).2
        simp only [Ac, Finset.mem_compl, Finset.mem_insert, not_or] at hm
        exact hm.1 h
      have hv0 : (Ac.orderIsoOfFin hAc i : Fin N).val ≠ 0 := fun h ↦ hne0 (Fin.ext h)
      have hlt : (Ac.orderIsoOfFin hAc i : Fin N) < ⟨b.val + 1, by omega⟩ := by
        have := (Ac.orderIsoOfFin hAc).lt_iff_lt.mpr hij
        simpa [j] using Subtype.coe_lt_coe.mpr this
      have hvlt : (Ac.orderIsoOfFin hAc i : Fin N).val < b.val + 1 := Fin.lt_def.mp hlt
      exact ⟨Nat.pos_of_ne_zero hv0, by omega⟩
    · rintro ⟨hx0, hxb⟩
      have hxAc : x ∈ Ac := by
        simp only [Ac, Finset.mem_compl, Finset.mem_insert, not_or]
        refine ⟨fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega, fun hSm ↦ ?_⟩
        have hle := hSU _ hSm; have := b.isLt; omega
      refine ⟨(Ac.orderIsoOfFin hAc).symm ⟨x, hxAc⟩, ?_,
        congrArg Subtype.val ((Ac.orderIsoOfFin hAc).apply_symm_apply ⟨x, hxAc⟩)⟩
      rw [← (Ac.orderIsoOfFin hAc).lt_iff_lt]
      have hlt_sub : (⟨x, hxAc⟩ : Ac) < ⟨⟨b.val + 1, by omega⟩, hx_mem⟩ :=
        Subtype.mk_lt_mk.mpr (Fin.lt_def.mpr (Nat.lt_succ_of_le hxb))
      simpa only [j, OrderIso.apply_symm_apply] using hlt_sub
  have hcard_l :
      ((Finset.univ.filter (fun i : Fin m ↦ i < j)).image
          (fun i : Fin m ↦ (Ac.orderIsoOfFin hAc i : Fin N))).card = j.val := by
    rw [Finset.card_image_of_injective _ fun x y h ↦
      (Ac.orderIsoOfFin hAc).injective (Subtype.ext h)]
    have himg : Finset.univ.filter (fun i : Fin m ↦ i < j) =
        Finset.univ.image (fun k : Fin j.val ↦ ⟨k.val, lt_trans k.isLt j.isLt⟩) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.lt_def]
      exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, rfl⟩, fun ⟨k, hk⟩ ↦ by rw [← hk]; exact k.isLt⟩
    rw [himg, Finset.card_image_of_injective _ fun x y h ↦ by
      have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext hv, Finset.card_fin]
  have hcard_r : (initRunSubset N b.val).card = b.val :=
    card_initRunSubset (by have := b.isLt; omega)
  have hj_eq : j = ⟨b.val, lt_of_lt_of_le b.isLt hsm⟩ := by
    apply Fin.ext
    rw [← hcard_l, hmap, hcard_r]
  have hres := congrArg (fun y ↦ (Ac.orderIsoOfFin hAc y : Fin N)) hj_eq
  have happ : (Ac.orderIsoOfFin hAc j : Fin N) = ⟨b.val + 1, by omega⟩ :=
    congrArg Subtype.val ((Ac.orderIsoOfFin hAc).apply_symm_apply _)
  rw [happ] at hres
  exact hres.symm

/-- **One-step reduction for `f_{n+s+1, k}^{(s+1)}`** (`1 ≤ s`, `1 ≤ k`):
`f_{n+s+1, k}^{(s+1)} = ∑ i ∈ Icc 1 n, n.choose i * f_{n+s-i, k-1}^{(s)}`. -/
theorem flattenedDiffCount_succ (s n k : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k) :
    flattenedDiffCount (s + 1) (n + s + 1) k =
      ∑ i ∈ Finset.Icc 1 n, n.choose i * flattenedDiffCount s (n + s - i) (k - 1) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [flattenedDiffCount_eq_zero_of_k_lt (by omega)]
    symm
    exact Finset.sum_eq_zero fun i hi ↦ by
      have hi_le : i ≤ n := (Finset.mem_Icc.mp hi).2
      rw [Nat.sub_self, flattenedDiffCount_eq_zero_of_k_lt hs, mul_zero]
  let N := n + s + 1
  let U : Finset (Fin N) := Finset.univ.filter (fun x : Fin N ↦ s + 1 ≤ x.val)
  let T : Finset (Σ m : ℕ, Finset (Fin N) × Perm (Fin m)) :=
    (Finset.Icc s (n + s - 1)).sigma fun m ↦
      (U.powersetCard (n + s - m)) ×ˢ flattenedDiffRuns s m (k - 1)
  have hT_card :
      T.card = ∑ i ∈ Finset.Icc 1 n, n.choose i * flattenedDiffCount s (n + s - i) (k - 1) := by
    rw [Finset.card_sigma]
    refine Finset.sum_bij (fun m _ ↦ n + s - m) ?_ ?_ ?_ ?_
    · intro m hm
      have hm' := Finset.mem_Icc.mp hm
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro m₁ hm₁ m₂ hm₂ heq
      have h1 := Finset.mem_Icc.mp hm₁
      have h2 := Finset.mem_Icc.mp hm₂
      omega
    · intro i hi
      have hi' := Finset.mem_Icc.mp hi
      exact ⟨n + s - i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro m hm
      have hm' := Finset.mem_Icc.mp hm
      rw [Finset.card_product, Finset.card_powersetCard, card_upperFinset_s, flattenedDiffCount_def,
        show n + s - (n + s - m) = m by omega]
  rw [← hT_card, flattenedDiffCount_def]
  symm
  let buildPerm : ∀ p ∈ T, Perm (Fin N) := fun p hp ↦
    have hm : s ≤ p.1 ∧ p.1 ≤ n + s - 1 := Finset.mem_Icc.mp (Finset.mem_sigma.mp hp).1
    have hSp : p.2.1 ∈ U.powersetCard (n + s - p.1) :=
      (Finset.mem_product.mp (Finset.mem_sigma.mp hp).2).1
    have h0 : (⟨0, by omega⟩ : Fin N) ∉ p.2.1 := fun hmem ↦ by
      have hU := (Finset.mem_powersetCard.mp hSp).1 hmem
      simp [U] at hU
    have hSc : p.2.1.card = N - 1 - p.1 := by
      have := (Finset.mem_powersetCard.mp hSp).2
      dsimp only [N]
      omega
    prefixCombine (by dsimp only [N]; omega : p.1 < N) p.2.1 h0 hSc p.2.2
  refine Finset.card_bij buildPerm ?_ ?_ ?_
  · rintro ⟨m, S, τ⟩ hp
    dsimp only [buildPerm]
    have hm : s ≤ m ∧ m ≤ n + s - 1 := Finset.mem_Icc.mp (Finset.mem_sigma.mp hp).1
    have hSp : S ∈ U.powersetCard (n + s - m) :=
      (Finset.mem_product.mp (Finset.mem_sigma.mp hp).2).1
    have hτ : τ ∈ flattenedDiffRuns s m (k - 1) :=
      (Finset.mem_product.mp (Finset.mem_sigma.mp hp).2).2
    have hSU : S ⊆ U := (Finset.mem_powersetCard.mp hSp).1
    have hSU_val : ∀ x ∈ S, s + 1 ≤ x.val := fun x hx ↦ (Finset.mem_filter.mp (hSU hx)).2
    have hSc : S.card = N - 1 - m := by
      have := (Finset.mem_powersetCard.mp hSp).2
      dsimp only [N]; omega
    have hm_lt : m < N := by dsimp only [N]; omega
    have h0 : (⟨0, Nat.zero_lt_of_lt hm_lt⟩ : Fin N) ∉ S := fun hmem ↦ by
      have hU := hSU hmem; simp [U] at hU
    have hne : S ≠ initRunSubset N (N - 1 - m) := fun heq ↦ by
      have h1mem : (⟨1, by omega⟩ : Fin N) ∈ initRunSubset N (N - 1 - m) := by
        rw [mem_initRunSubset_iff]
        exact ⟨by simp, by change 1 ≤ N - 1 - m; dsimp only [N]; omega⟩
      rw [← heq] at h1mem
      have h1U := hSU_val _ h1mem
      dsimp at h1U; omega
    obtain ⟨hτf, hτr, hτd⟩ := (mem_flattenedDiffRuns_iff τ).mp hτ
    rw [mem_flattenedDiffRuns_iff]
    refine ⟨isFlattened_prefixCombine hm_lt S h0 hSc hτf, ?_, ?_⟩
    · rw [runCount_prefixCombine_of_ne hm_lt (by omega) S h0 hSc hτf hne, hτr]; omega
    · set σ := prefixCombine hm_lt S h0 hSc τ
      rw [firstSDiffRuns_iff_forall_isRunStartAt (by dsimp only [N]; omega : s + 1 ≤ N)]
      intro a
      rcases Nat.eq_zero_or_pos a.val with ha0 | hapos
      · have hsymm0 : σ.symm ⟨a.val, lt_of_lt_of_le a.isLt (by omega)⟩ =
            ⟨0, Nat.zero_lt_of_lt hm_lt⟩ := by
          apply σ.injective
          rw [σ.apply_symm_apply, prefixCombine_zero]
          exact Fin.ext ha0
        rw [hsymm0]
        exact isRunStartAt_zero σ
      · let b : Fin s := ⟨a.val - 1, by have := a.isLt; omega⟩
        have hcomp := orderIsoOfFin_compl_small hm.1 hm_lt h0 hSc hSU_val b
        have hsymm_b :
            σ.symm ⟨a.val, lt_of_lt_of_le a.isLt (by omega)⟩ =
              ⟨N - m + (τ.symm ⟨b.val, lt_of_lt_of_le b.isLt hm.1⟩).val, by omega⟩ := by
          apply σ.injective
          rw [σ.apply_symm_apply]
          have hi_ge : N - m ≤ (⟨N - m + (τ.symm ⟨b.val, lt_of_lt_of_le b.isLt hm.1⟩).val,
              by omega⟩ : Fin N).val := by dsimp; omega
          change _ = σ ⟨N - m + (τ.symm ⟨b.val, lt_of_lt_of_le b.isLt hm.1⟩).val, by omega⟩
          dsimp only [σ]
          rw [prefixCombine_apply_ge hm_lt S h0 hSc τ hi_ge]
          have hidx : (⟨N - m + (τ.symm ⟨b.val, lt_of_lt_of_le b.isLt hm.1⟩).val - (N - m),
              by omega⟩ : Fin m) = τ.symm ⟨b.val, lt_of_lt_of_le b.isLt hm.1⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx, τ.apply_symm_apply, hcomp]
          exact Fin.ext (by dsimp [b]; omega)
        rw [hsymm_b]
        set q := τ.symm ⟨b.val, lt_of_lt_of_le b.isLt hm.1⟩
        rcases Nat.eq_zero_or_pos q.val with hq0 | hqpos
        · have heq_nm : (⟨N - m + q.val, by omega⟩ : Fin N) = ⟨N - m, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [heq_nm]
          exact (isRunStartAt_boundary_prefixCombine_iff hm_lt (by omega) S h0 hSc hτf).mpr hne
        · rw [isRunStartAt_prefixCombine_ge_iff hm_lt S h0 hSc τ (by dsimp; omega)]
          have hq_eq : (⟨N - m + q.val - (N - m), by omega⟩ : Fin m) = q :=
            Fin.ext (by dsimp; omega)
          rw [hq_eq]
          exact (firstSDiffRuns_iff_forall_isRunStartAt hm.1 τ).mp hτd b
  · rintro ⟨m₁, S₁, τ₁⟩ hp₁ ⟨m₂, S₂, τ₂⟩ hp₂ heq
    dsimp only [buildPerm] at heq
    have hm₁ : s ≤ m₁ ∧ m₁ ≤ n + s - 1 := Finset.mem_Icc.mp (Finset.mem_sigma.mp hp₁).1
    have hm₂ : s ≤ m₂ ∧ m₂ ≤ n + s - 1 := Finset.mem_Icc.mp (Finset.mem_sigma.mp hp₂).1
    have hSp₁ : S₁ ∈ U.powersetCard (n + s - m₁) :=
      (Finset.mem_product.mp (Finset.mem_sigma.mp hp₁).2).1
    have hSp₂ : S₂ ∈ U.powersetCard (n + s - m₂) :=
      (Finset.mem_product.mp (Finset.mem_sigma.mp hp₂).2).1
    have hτ₁ : τ₁ ∈ flattenedDiffRuns s m₁ (k - 1) :=
      (Finset.mem_product.mp (Finset.mem_sigma.mp hp₁).2).2
    have hτ₂ : τ₂ ∈ flattenedDiffRuns s m₂ (k - 1) :=
      (Finset.mem_product.mp (Finset.mem_sigma.mp hp₂).2).2
    have hSU₁ := (Finset.mem_powersetCard.mp hSp₁).1
    have hSU₂ := (Finset.mem_powersetCard.mp hSp₂).1
    have h0₁ : (⟨0, by omega⟩ : Fin N) ∉ S₁ := fun hmem ↦ by
      have hU := hSU₁ hmem; simp [U] at hU
    have h0₂ : (⟨0, by omega⟩ : Fin N) ∉ S₂ := fun hmem ↦ by
      have hU := hSU₂ hmem; simp [U] at hU
    have hS₁ : S₁.card = N - 1 - m₁ := by
      have := (Finset.mem_powersetCard.mp hSp₁).2; dsimp only [N]; omega
    have hS₂ : S₂.card = N - 1 - m₂ := by
      have := (Finset.mem_powersetCard.mp hSp₂).2; dsimp only [N]; omega
    have hne₁ : S₁ ≠ initRunSubset N (N - 1 - m₁) := fun h ↦ by
      have h1mem : (⟨1, by omega⟩ : Fin N) ∈ initRunSubset N (N - 1 - m₁) :=
        (mem_initRunSubset_iff _).mpr ⟨by simp, by change 1 ≤ N - 1 - m₁; dsimp only [N]; omega⟩
      rw [← h] at h1mem
      have h1U := hSU₁ h1mem
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at h1U
      change s + 1 ≤ 1 at h1U; omega
    have hne₂ : S₂ ≠ initRunSubset N (N - 1 - m₂) := fun h ↦ by
      have h1mem : (⟨1, by omega⟩ : Fin N) ∈ initRunSubset N (N - 1 - m₂) :=
        (mem_initRunSubset_iff _).mpr ⟨by simp, by change 1 ≤ N - 1 - m₂; dsimp only [N]; omega⟩
      rw [← h] at h1mem
      have h1U := hSU₂ h1mem
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at h1U
      change s + 1 ≤ 1 at h1U; omega
    have hτf₁ := ((mem_flattenedDiffRuns_iff τ₁).mp hτ₁).1
    have hτf₂ := ((mem_flattenedDiffRuns_iff τ₂).mp hτ₂).1
    have h2₁ : 2 ≤ runCount (prefixCombine (by dsimp only [N]; omega : m₁ < N) S₁ h0₁ hS₁ τ₁) := by
      rw [runCount_prefixCombine_of_ne _ (by omega) S₁ h0₁ hS₁ hτf₁ hne₁,
        ((mem_flattenedDiffRuns_iff τ₁).mp hτ₁).2.1]; omega
    have h2₂ : 2 ≤ runCount (prefixCombine (by dsimp only [N]; omega : m₂ < N) S₂ h0₂ hS₂ τ₂) := by
      rw [runCount_prefixCombine_of_ne _ (by omega) S₂ h0₂ hS₂ hτf₂ hne₂,
        ((mem_flattenedDiffRuns_iff τ₂).mp hτ₂).2.1]; omega
    have hr₁ := secondRunStart_prefixCombine (by dsimp only [N]; omega : m₁ < N) (by omega)
      S₁ h0₁ hS₁ hτf₁ hne₁ h2₁
    have hr₂ := secondRunStart_prefixCombine (by dsimp only [N]; omega : m₂ < N) (by omega)
      S₂ h0₂ hS₂ hτf₂ hne₂ h2₂
    have hsec_eq :
        (secondRunStart (prefixCombine (by dsimp only [N]; omega : m₁ < N) S₁ h0₁ hS₁ τ₁) h2₁).val =
          (secondRunStart (prefixCombine (by dsimp only [N]; omega : m₂ < N) S₂ h0₂ hS₂ τ₂)
            h2₂).val := by
      congr 1
      exact le_antisymm
        (secondRunStart_le _ h2₁ (zero_lt_secondRunStart _ h2₂)
          (heq.symm ▸ secondRunStart_isRunStartAt _ h2₂))
        (secondRunStart_le _ h2₂ (zero_lt_secondRunStart _ h2₁)
          (heq ▸ secondRunStart_isRunStartAt _ h2₁))
    rw [hr₁, hr₂] at hsec_eq
    dsimp only at hsec_eq
    have hm_eq : m₁ = m₂ := by dsimp only [N] at hsec_eq; omega
    subst hm_eq
    have hS_eq : S₁ = S₂ := by
      calc
        S₁ = Finset.univ.image (fun j : Fin (N - 1 - m₁) ↦
            prefixCombine (by dsimp only [N]; omega : m₁ < N) S₁ h0₁ hS₁ τ₁
              ⟨j.val + 1, by omega⟩) :=
          (prefixCombine_image_prefix (by dsimp only [N]; omega : m₁ < N) S₁ h0₁ hS₁ τ₁).symm
        _ = Finset.univ.image (fun j : Fin (N - 1 - m₁) ↦
            prefixCombine (by dsimp only [N]; omega : m₁ < N) S₂ h0₂ hS₂ τ₂
              ⟨j.val + 1, by omega⟩) := by
          rw [heq]
        _ = S₂ := prefixCombine_image_prefix (by dsimp only [N]; omega : m₁ < N) S₂ h0₂ hS₂ τ₂
    subst hS_eq
    have hτ_eq : τ₁ = τ₂ := by
      calc
        τ₁ = (prefixCombine (by dsimp only [N]; omega : m₁ < N) S₁ h0₁ hS₁ τ₁).blockStandardize
            (N - m₁) m₁ (by omega) :=
          (blockStandardize_prefixCombine (by dsimp only [N]; omega : m₁ < N)
            S₁ h0₁ hS₁ τ₁).symm
        _ = (prefixCombine (by dsimp only [N]; omega : m₁ < N) S₁ h0₂ hS₂ τ₂).blockStandardize
            (N - m₁) m₁ (by omega) := by
          rw [heq]
        _ = τ₂ := blockStandardize_prefixCombine (by dsimp only [N]; omega : m₁ < N)
            S₁ h0₂ hS₂ τ₂
    subst hτ_eq
    rfl
  · intro σ hσ
    obtain ⟨hσf, hσr, hσd⟩ := (mem_flattenedDiffRuns_iff σ).mp hσ
    have h2 : 2 ≤ runCount σ := by omega
    let r := secondRunStart σ h2
    have hr2 : 2 ≤ r.val := two_le_secondRunStart hσf h2
    have hr_lt : r.val < N := r.isLt
    let m := N - r.val
    have h0_eq : σ ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
      apply_zero_of_isFlattened hσf
    have hrun_ge : ∀ a : Fin s, r ≤ σ.symm ⟨a.val + 1, by have := a.isLt; omega⟩ := by
      intro a
      have ha_run := (firstSDiffRuns_iff_forall_isRunStartAt hσd.le σ).mp hσd
        ⟨a.val + 1, by have := a.isLt; omega⟩
      have ha_pos : 0 < (σ.symm ⟨a.val + 1, by have := a.isLt; omega⟩).val := by
        by_contra hle
        have hz : σ.symm ⟨a.val + 1, by have := a.isLt; omega⟩ =
            ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
        have h := congrArg σ hz
        rw [σ.apply_symm_apply, h0_eq] at h
        have hv := congrArg Fin.val h
        change a.val + 1 = 0 at hv
        omega
      exact secondRunStart_le σ h2 ha_pos ha_run
    have hsm : s ≤ m := by
      let f : Fin s → Fin N := fun a ↦ σ.symm ⟨a.val + 1, by have := a.isLt; omega⟩
      have hf_inj : Function.Injective f := fun a b hab ↦ by
        have hv := congrArg Fin.val (σ.symm.injective hab)
        dsimp at hv; exact Fin.ext (by omega)
      have hsub : Finset.univ.image f ⊆
          Finset.univ.image (fun j : Fin m ↦ (⟨r.val + j.val, by omega⟩ : Fin N)) := by
        intro p hp
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hp
        have hle := Fin.le_def.mp (hrun_ge a)
        refine Finset.mem_image.mpr ⟨⟨(f a).val - r.val, by have := (f a).isLt; dsimp [m]; omega⟩,
          Finset.mem_univ _, Fin.ext (by dsimp [f]; omega)⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hf_inj,
        Finset.card_image_of_injective _ (fun a b hab ↦ by
          have hv := congrArg Fin.val hab; dsimp at hv; exact Fin.ext (by omega)),
        Finset.card_fin, Finset.card_fin] at hle
      exact hle
    have hm_mem : m ∈ Finset.Icc s (n + s - 1) := by
      rw [Finset.mem_Icc]
      refine ⟨hsm, by dsimp only [m, N]; omega⟩
    let S := Finset.univ.image
      (fun j : Fin (N - 1 - m) ↦ σ ⟨j.val + 1, by have := j.isLt; dsimp only [m]; omega⟩)
    have hSU : S ⊆ U := by
      intro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hlt_s
      push Not at hlt_s
      rcases Nat.eq_zero_or_pos (σ ⟨j.val + 1, by have := j.isLt; dsimp only [m]; omega⟩).val with
          hx0 | hxpos
      · have h := σ.injective ((Fin.ext hx0).trans h0_eq.symm)
        have hv := congrArg Fin.val h
        dsimp at hv; omega
      · let a : Fin s := ⟨(σ ⟨j.val + 1, by have := j.isLt; dsimp only [m]; omega⟩).val - 1,
          by omega⟩
        have hle := Fin.le_def.mp (hrun_ge a)
        have hsymm_eq :
            σ.symm ⟨a.val + 1, by have := a.isLt; omega⟩ =
              ⟨j.val + 1, by have := j.isLt; dsimp only [m]; omega⟩ :=
          σ.injective (by rw [σ.apply_symm_apply]; exact Fin.ext (by dsimp [a]; omega))
        rw [hsymm_eq] at hle
        have hj_lt := j.isLt
        dsimp only [m] at hle hj_lt
        change r.val ≤ j.val + 1 at hle
        omega
    have hSU_val : ∀ x ∈ S, s + 1 ≤ x.val := fun x hx ↦ (Finset.mem_filter.mp (hSU hx)).2
    have hScard : S.card = n + s - m := by
      rw [Finset.card_image_of_injective _ fun a b h ↦ by
        have hv := congrArg Fin.val (σ.injective h); dsimp at hv; exact Fin.ext (by omega),
        Finset.card_fin]
      dsimp only [N]; omega
    have hSp : S ∈ U.powersetCard (n + s - m) := Finset.mem_powersetCard.mpr ⟨hSU, hScard⟩
    let τ : Perm (Fin m) := σ.blockStandardize (N - m) m (by dsimp only [m]; omega)
    have hτf : IsFlattened τ :=
      isFlattened_blockStandardize_of_isRunStartAt hσf (by dsimp only [m]; omega)
        (by dsimp only [m]; omega) <| by
          convert secondRunStart_isRunStartAt σ h2 using 1
          exact Fin.ext (by dsimp [m]; omega)
    have h0_not : (⟨0, Nat.zero_lt_of_lt (by dsimp only [m, N]; omega : m < N)⟩ : Fin N) ∉ S :=
      fun hmem ↦ by have hU := hSU hmem; simp [U] at hU
    have hS_len : S.card = N - 1 - m := by rw [hScard]; dsimp only [N]; omega
    have hcomb : prefixCombine (by dsimp only [m, N]; omega : m < N) S h0_not hS_len τ = σ :=
      prefixCombine_secondRunStart_recover hσf h2
    have hne : S ≠ initRunSubset N (N - 1 - m) := fun heq ↦ by
      have h1mem : (⟨1, by omega⟩ : Fin N) ∈ initRunSubset N (N - 1 - m) :=
        (mem_initRunSubset_iff _).mpr ⟨by simp, by change 1 ≤ N - 1 - m; dsimp only [m, N]; omega⟩
      rw [← heq] at h1mem
      have h1U := hSU h1mem
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at h1U
      change s + 1 ≤ 1 at h1U; omega
    have hrc := runCount_prefixCombine_of_ne (by dsimp only [m, N]; omega : m < N)
      (by omega : 1 ≤ m) S h0_not hS_len hτf hne
    rw [hcomb, hσr] at hrc
    have hτd : FirstSDiffRuns s τ := by
      rw [firstSDiffRuns_iff_forall_isRunStartAt hsm]
      intro b
      have hcomp := orderIsoOfFin_compl_small hsm (by dsimp only [m, N]; omega : m < N)
        h0_not hS_len hSU_val b
      have hsymm_eq :
          σ.symm ⟨b.val + 1, by have := b.isLt; omega⟩ =
            ⟨N - m + (τ.symm ⟨b.val, lt_of_lt_of_le b.isLt hsm⟩).val,
              by dsimp only [m, N]; omega⟩ := by
        apply σ.injective
        rw [σ.apply_symm_apply]
        calc
          (⟨b.val + 1, by have := b.isLt; omega⟩ : Fin N)
              = ((insert (⟨0, Nat.zero_lt_of_lt (by dsimp only [m, N]; omega : m < N)⟩ : Fin N)
                  S)ᶜ.orderIsoOfFin
                    (card_compl_insert_zero (by dsimp only [m, N]; omega : m < N) h0_not hS_len)
                    ⟨b.val, lt_of_lt_of_le b.isLt hsm⟩ : Fin N) := hcomp.symm
          _ = prefixCombine (by dsimp only [m, N]; omega : m < N) S h0_not hS_len τ
                ⟨N - m + (τ.symm ⟨b.val, lt_of_lt_of_le b.isLt hsm⟩).val,
                  by dsimp only [m, N]; omega⟩ := by
              rw [prefixCombine_apply_ge (by dsimp only [m, N]; omega : m < N) S h0_not hS_len τ
                (by dsimp; omega)]
              congr 2
              symm
              exact (congrArg τ (Fin.ext (by dsimp; omega))).trans (τ.apply_symm_apply _)
          _ = σ ⟨N - m + (τ.symm ⟨b.val, lt_of_lt_of_le b.isLt hsm⟩).val,
                by dsimp only [m, N]; omega⟩ := by rw [hcomb]
      set q := τ.symm ⟨b.val, lt_of_lt_of_le b.isLt hsm⟩
      rcases Nat.eq_zero_or_pos q.val with hq0 | hqpos
      · exact (isRunStartAt_iff τ q).mpr (Or.inl hq0)
      · have hq_eq : (⟨N - m + q.val - (N - m), by omega⟩ : Fin m) = q :=
          Fin.ext (by dsimp; omega)
        have hrun_q : IsRunStartAt σ ⟨N - m + q.val, by dsimp only [m, N]; omega⟩ :=
          hsymm_eq ▸ (firstSDiffRuns_iff_forall_isRunStartAt hσd.le σ).mp hσd
            ⟨b.val + 1, by have := b.isLt; omega⟩
        have hrun_p :
            IsRunStartAt (prefixCombine (by dsimp only [m, N]; omega : m < N) S h0_not hS_len τ)
              ⟨N - m + q.val, by dsimp only [m, N]; omega⟩ := by
          rw [hcomb]
          exact hrun_q
        rw [← hq_eq]
        exact (isRunStartAt_prefixCombine_ge_iff (by dsimp only [m, N]; omega : m < N)
          S h0_not hS_len τ (i := ⟨N - m + q.val, by dsimp only [m, N]; omega⟩)
          (by dsimp; omega)).mp hrun_p
    have hτ_mem : τ ∈ flattenedDiffRuns s m (k - 1) :=
      (mem_flattenedDiffRuns_iff τ).mpr ⟨hτf, by omega, hτd⟩
    exact ⟨⟨m, S, τ⟩, Finset.mem_sigma.mpr ⟨hm_mem, Finset.mem_product.mpr ⟨hSp, hτ_mem⟩⟩, hcomb⟩

end OneStepReduction

/-! ### 3. Repaired Theorem  and erratum counterexamples -/

section IteratedRecurrence

/-- Iterated binomial recurrence operator:
`iteratedChooseSum 0 n g = g n` and
`iteratedChooseSum (t + 1) n g = ∑ i ∈ Icc 1 n, n.choose i * iteratedChooseSum t (n - i) g`. -/
def iteratedChooseSum : ℕ → ℕ → (ℕ → ℕ) → ℕ
  | 0, n, g => g n
  | t + 1, n, g => ∑ i ∈ Finset.Icc 1 n, n.choose i * iteratedChooseSum t (n - i) g

@[simp, grind =]
theorem iteratedChooseSum_zero (n : ℕ) (g : ℕ → ℕ) :
    iteratedChooseSum 0 n g = g n := by
  rw [iteratedChooseSum]

@[simp, grind =]
theorem iteratedChooseSum_succ (t n : ℕ) (g : ℕ → ℕ) :
    iteratedChooseSum (t + 1) n g =
      ∑ i ∈ Finset.Icc 1 n, n.choose i * iteratedChooseSum t (n - i) g := by
  rw [iteratedChooseSum]

theorem iteratedChooseSum_congr {t n : ℕ} {g₁ g₂ : ℕ → ℕ} (h : ∀ m ≤ n, g₁ m = g₂ m) :
    iteratedChooseSum t n g₁ = iteratedChooseSum t n g₂ := by
  induction t generalizing n with
  | zero => exact h n le_rfl
  | succ t ih =>
    simp only [iteratedChooseSum_succ]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ih (fun m hm ↦ h m (hm.trans (Nat.sub_le n i)))]

/-- Multi-index tuple sum representation of `iteratedChooseSum t n g` over tuples `v : Fin t → ℕ`
with `1 ≤ v j` and `∑ j, v j ≤ n`. -/
theorem iteratedChooseSum_eq_sum_tuples (t n : ℕ) (g : ℕ → ℕ) :
    iteratedChooseSum t n g =
      ∑ v ∈ (Fintype.piFinset fun _ : Fin t ↦ Finset.Icc 1 n).filter
        (fun v ↦ ∑ j : Fin t, v j ≤ n),
        (∏ j : Fin t,
          (n - ∑ l ∈ Finset.univ.filter (· < j), v l).choose (v j)) *
          g (n - ∑ j : Fin t, v j) := by
  induction t generalizing n with
  | zero =>
    have heq :
        ((Fintype.piFinset fun _ : Fin 0 ↦ Finset.Icc 1 n).filter
          (fun v ↦ ∑ j : Fin 0, v j ≤ n)) = {Fin.elim0} := by
      ext v
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton]
      constructor
      · intro _; ext j; exact Fin.elim0 j
      · intro hv; subst hv; exact ⟨fun j ↦ Fin.elim0 j, by simp⟩
    rw [iteratedChooseSum_zero, heq, Finset.sum_singleton]
    simp
  | succ t ih =>
    rw [iteratedChooseSum_succ]
    let S : Finset (Σ i : ℕ, Fin t → ℕ) :=
      (Finset.Icc 1 n).sigma fun i ↦
        (Fintype.piFinset fun _ : Fin t ↦ Finset.Icc 1 (n - i)).filter
          (fun w ↦ ∑ j : Fin t, w j ≤ n - i)
    have hS_eq :
        ∑ i ∈ Finset.Icc 1 n, n.choose i * iteratedChooseSum t (n - i) g =
          ∑ p ∈ S, n.choose p.1 *
            ((∏ j : Fin t,
              ((n - p.1) - ∑ l ∈ Finset.univ.filter (· < j), p.2 l).choose (p.2 j)) *
              g ((n - p.1) - ∑ j : Fin t, p.2 j)) := by
      have h1 :
          ∑ i ∈ Finset.Icc 1 n, n.choose i * iteratedChooseSum t (n - i) g =
            ∑ i ∈ Finset.Icc 1 n,
              ∑ w ∈ (Fintype.piFinset fun _ : Fin t ↦ Finset.Icc 1 (n - i)).filter
                (fun w ↦ ∑ j : Fin t, w j ≤ n - i),
                n.choose i *
                  ((∏ j : Fin t,
                    ((n - i) - ∑ l ∈ Finset.univ.filter (· < j), w l).choose (w j)) *
                    g ((n - i) - ∑ j : Fin t, w j)) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [ih (n - i), Finset.mul_sum]
      rw [h1, Finset.sum_sigma']
    rw [hS_eq]
    refine Finset.sum_bij (fun p _ ↦ Fin.cons p.1 p.2) ?_ ?_ ?_ ?_
    · rintro ⟨i, w⟩ hp
      obtain ⟨hi, hw⟩ := Finset.mem_sigma.mp hp
      dsimp only at hi hw
      obtain ⟨hi1, hin⟩ := Finset.mem_Icc.mp hi
      obtain ⟨hw1, hwsum⟩ := Finset.mem_filter.mp hw
      rw [Fintype.mem_piFinset] at hw1
      rw [Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun j ↦ ?_, ?_⟩
      · refine Fin.cases ?_ (fun k ↦ ?_) j
        · simpa [Fin.cons_zero] using Finset.mem_Icc.mpr ⟨hi1, hin⟩
        · have hk := Finset.mem_Icc.mp (hw1 k)
          simpa [Fin.cons_succ] using Finset.mem_Icc.mpr ⟨hk.1, hk.2.trans (Nat.sub_le n i)⟩
      · rw [Fin.sum_univ_succ, Fin.cons_zero]
        simp_rw [Fin.cons_succ]
        omega
    · rintro ⟨i₁, w₁⟩ _ ⟨i₂, w₂⟩ _ heq
      have h0 := congrArg (fun f : Fin (t + 1) → ℕ ↦ f 0) heq
      simp only [Fin.cons_zero] at h0
      subst h0
      have hw : w₁ = w₂ := funext fun j ↦ by
        have hj := congrArg (fun f : Fin (t + 1) → ℕ ↦ f j.succ) heq
        simpa [Fin.cons_succ] using hj
      rw [hw]
    · intro v hv
      obtain ⟨hv1, hvsum⟩ := Finset.mem_filter.mp hv
      rw [Fintype.mem_piFinset] at hv1
      have hv0 := Finset.mem_Icc.mp (hv1 0)
      rw [Fin.sum_univ_succ] at hvsum
      refine ⟨⟨v 0, Fin.tail v⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr hv0,
        Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦ ?_, ?_⟩⟩, ?_⟩
      · have hj1 := Finset.mem_Icc.mp (hv1 j.succ)
        have hle_j : v j.succ ≤ ∑ k : Fin t, v k.succ :=
          Finset.single_le_sum (f := fun k : Fin t ↦ v k.succ)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
        exact Finset.mem_Icc.mpr ⟨hj1.1, by change v j.succ ≤ n - v 0; omega⟩
      · change ∑ j : Fin t, v j.succ ≤ n - v 0; omega
      · ext j
        refine Fin.cases rfl (fun k ↦ rfl) j
    · rintro ⟨i, w⟩ _
      have hlt0 : Finset.univ.filter (· < (0 : Fin (t + 1))) = ∅ := by
        ext l; simp
      have hlt_succ : ∀ j : Fin t,
          ∑ l ∈ Finset.univ.filter (· < j.succ), (Fin.cons i w : Fin (t + 1) → ℕ) l =
            i + ∑ l ∈ Finset.univ.filter (· < j), w l := fun j ↦ by
        have hsplit : Finset.univ.filter (· < j.succ) =
            insert 0 ((Finset.univ.filter (· < j)).image Fin.succ) := by
          ext l
          refine Fin.cases ?_ (fun k ↦ ?_) l
          · simp
          · simp [Fin.succ_lt_succ_iff]
        rw [hsplit, Finset.sum_insert (by simp), Finset.sum_image (by simp), Fin.cons_zero]
        simp_rw [Fin.cons_succ]
      rw [Fin.prod_univ_succ, hlt0, Finset.sum_empty, Nat.sub_zero, Fin.cons_zero,
        Fin.sum_univ_succ, Fin.cons_zero]
      simp_rw [Fin.cons_succ, hlt_succ, Nat.sub_add_eq]
      rw [mul_assoc]

/-- **Repaired Theorem  (`(s - 1)`-fold form)**:
for `1 ≤ s ≤ k` and all `n : ℕ`,
`f_{n+s, k}^{(s)} = iteratedChooseSum (s - 1) n (fun m ↦ f_{m+1, k-s+1})`. -/
theorem flattenedDiffCount_add_eq_iteratedChooseSum {s n k : ℕ} (hs : 1 ≤ s) (hsk : s ≤ k) :
    flattenedDiffCount s (n + s) k =
      iteratedChooseSum (s - 1) n (fun m ↦ flattenedCount (m + 1) (k - s + 1)) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hs
  clear hs
  induction t generalizing n k with
  | zero =>
    simp only [zero_add, tsub_self, iteratedChooseSum_zero]
    rw [flattenedDiffCount_one_left (by omega), show k - 1 + 1 = k by omega]
  | succ t ih =>
    have hk1 : 1 ≤ k := by omega
    have hts1 : 1 ≤ t + 1 := Nat.succ_pos t
    have hsucc : flattenedDiffCount (t + 1 + 1) (n + (t + 1) + 1) k =
        ∑ i ∈ Finset.Icc 1 n, n.choose i * flattenedDiffCount (t + 1) (n + (t + 1) - i) (k - 1) :=
      flattenedDiffCount_succ (t + 1) n k hts1 hk1
    rw [show n + (t + 1 + 1) = n + (t + 1) + 1 by omega, hsucc,
      show t + 1 + 1 - 1 = t + 1 by omega, iteratedChooseSum_succ]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ n := (Finset.mem_Icc.mp hi).2
    rw [show n + (t + 1) - i = (n - i) + (t + 1) by omega, ih (n := n - i) (k := k - 1) (by omega),
      show t + 1 - 1 = t by omega, show k - 1 - (t + 1) + 1 = k - (t + 1 + 1) + 1 by omega]

/-- Theorem  (`\eqref{mum1}`) in descending-size indexing:
for all `m : ℕ` and `2 ≤ r`, `f_{m+1, r} = ∑ i ∈ Icc 1 (m - 1), (m.choose i - 1) * f_{m-i, r-1}`. -/
theorem flattenedCount_succ_eq_sum_sub_one (m : ℕ) {r : ℕ} (hr : 2 ≤ r) :
    flattenedCount (m + 1) r =
      ∑ i ∈ Finset.Icc 1 (m - 1), (m.choose i - 1) * flattenedCount (m - i) (r - 1) := by
  induction m with
  | zero =>
    have h0 : flattenedCount 1 r = 0 := flattenedCount_eq_zero_of_add_one_lt_two_mul (by omega)
    rw [h0, show Finset.Icc 1 (0 - 1) = ∅ by simp, Finset.sum_empty]
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h0 : flattenedCount 2 r = 0 := flattenedCount_eq_zero_of_add_one_lt_two_mul (by omega)
      rw [h0, show Finset.Icc 1 (1 - 1) = ∅ by simp, Finset.sum_empty]
    · rw [flattenedCount_succ_succ n (by omega), ih]
      have hIcc : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have h1not : (1 : ℕ) ∉ Finset.Icc 2 n := by simp
      have hshift :
          ∑ j ∈ Finset.Icc 1 (n - 1), (n.choose j - 1) * flattenedCount (n - j) (r - 1) =
            ∑ i ∈ Finset.Icc 1 n,
              (n.choose (i - 1) - 1) * flattenedCount (n + 1 - i) (r - 1) := by
        rw [hIcc, Finset.sum_insert h1not, Nat.sub_self, Nat.choose_zero_right, Nat.sub_self,
          zero_mul, zero_add]
        refine Finset.sum_bij (fun j _ ↦ j + 1)
          (fun j hj ↦ Finset.mem_Icc.mpr
            ⟨by have := (Finset.mem_Icc.mp hj).1; omega,
              by have := (Finset.mem_Icc.mp hj).2; omega⟩)
          (fun _ _ _ _ h ↦ by omega)
          (fun i hi ↦ ⟨i - 1, Finset.mem_Icc.mpr
            ⟨by have := (Finset.mem_Icc.mp hi).1; omega,
              by have := (Finset.mem_Icc.mp hi).2; omega⟩,
            by have := (Finset.mem_Icc.mp hi).1; omega⟩)
          fun j _ ↦ by
            rw [Nat.add_sub_cancel, show n + 1 - (j + 1) = n - j by omega]
      rw [hshift, ← Finset.sum_add_distrib, show n + 1 - 1 = n by omega]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi' := Finset.mem_Icc.mp hi
      have hpos : 1 ≤ n.choose (i - 1) := Nat.choose_pos (by omega)
      have hchoose : (n + 1).choose i = n.choose (i - 1) + n.choose i := by
        have := Nat.choose_succ_succ n (i - 1)
        rwa [show (i - 1).succ = i by omega] at this
      rw [← add_mul, show (n.choose (i - 1) - 1) + n.choose i = (n + 1).choose i - 1 by omega]

/-- **Repaired Theorem  (`s`-fold `- 1` form)**:
for `1 ≤ s < k` and all `n : ℕ`,
`f_{n+s, k}^{(s)}` equals
`iteratedChooseSum (s - 1) n (fun m ↦ ∑ i ∈ Icc 1 (m - 1), (m.choose i - 1) * f_{m - i, k - s})`. -/
theorem flattenedDiffCount_add_eq_iteratedChooseSum_sub_one {s n k : ℕ} (hs : 1 ≤ s)
    (hsk : s < k) :
    flattenedDiffCount s (n + s) k =
      iteratedChooseSum (s - 1) n
        (fun m ↦ ∑ i ∈ Finset.Icc 1 (m - 1),
          (m.choose i - 1) * flattenedCount (m - i) (k - s)) := by
  rw [flattenedDiffCount_add_eq_iteratedChooseSum hs hsk.le]
  refine iteratedChooseSum_congr fun m _ ↦ ?_
  rw [flattenedCount_succ_eq_sum_sub_one m (by omega), show k - s + 1 - 1 = k - s by omega]

/-- Multi-index tuple sum version of repaired Theorem  (`(s - 1)`-fold form). -/
theorem flattenedDiffCount_add_eq_tuple_sum {s n k : ℕ} (hs : 1 ≤ s) (hsk : s ≤ k) :
    flattenedDiffCount s (n + s) k =
      ∑ v ∈ (Fintype.piFinset fun _ : Fin (s - 1) ↦ Finset.Icc 1 n).filter
        (fun v ↦ ∑ j : Fin (s - 1), v j ≤ n),
        (∏ j : Fin (s - 1),
          (n - ∑ l ∈ Finset.univ.filter (· < j), v l).choose (v j)) *
          flattenedCount (n - ∑ j : Fin (s - 1), v j + 1) (k - s + 1) := by
  rw [flattenedDiffCount_add_eq_iteratedChooseSum hs hsk, iteratedChooseSum_eq_sum_tuples]

/-- Multi-index tuple sum version of repaired Theorem  (`s`-fold `- 1` form). -/
theorem flattenedDiffCount_add_eq_tuple_sum_sub_one {s n k : ℕ} (hs : 1 ≤ s) (hsk : s < k) :
    flattenedDiffCount s (n + s) k =
      ∑ v ∈ (Fintype.piFinset fun _ : Fin (s - 1) ↦ Finset.Icc 1 n).filter
        (fun v ↦ ∑ j : Fin (s - 1), v j ≤ n),
        (∏ j : Fin (s - 1),
          (n - ∑ l ∈ Finset.univ.filter (· < j), v l).choose (v j)) *
          ∑ i ∈ Finset.Icc 1 ((n - ∑ j : Fin (s - 1), v j) - 1),
            ((n - ∑ j : Fin (s - 1), v j).choose i - 1) *
              flattenedCount ((n - ∑ j : Fin (s - 1), v j) - i) (k - s) := by
  rw [flattenedDiffCount_add_eq_iteratedChooseSum_sub_one hs hsk, iteratedChooseSum_eq_sum_tuples]

end IteratedRecurrence

/-! ### 4. Exact Tables 2–3 and erratum counterexamples -/

section TablesAndErrata

private lemma sum_Icc_one_two (f : ℕ → ℕ) :
    ∑ i ∈ Finset.Icc 1 2, f i = f 1 + f 2 := by
  rw [Finset.sum_Icc_succ_top (by omega), Finset.Icc_self, Finset.sum_singleton]

private lemma sum_Icc_one_three (f : ℕ → ℕ) :
    ∑ i ∈ Finset.Icc 1 3, f i = f 1 + f 2 + f 3 := by
  rw [Finset.sum_Icc_succ_top (by omega), sum_Icc_one_two]

private lemma sum_Icc_one_four (f : ℕ → ℕ) :
    ∑ i ∈ Finset.Icc 1 4, f i = f 1 + f 2 + f 3 + f 4 := by
  rw [Finset.sum_Icc_succ_top (by omega), sum_Icc_one_three]

private lemma sum_Icc_one_five (f : ℕ → ℕ) :
    ∑ i ∈ Finset.Icc 1 5, f i = f 1 + f 2 + f 3 + f 4 + f 5 := by
  rw [Finset.sum_Icc_succ_top (by omega), sum_Icc_one_four]

private lemma flattenedCount_3_2 : flattenedCount 3 2 = 1 := by
  rw [flattenedCount_succ_succ 1 (by omega)]
  have h22 : flattenedCount 2 2 = 0 := flattenedCount_eq_zero_of_le le_rfl le_rfl
  rw [h22, zero_add]
  simp

private lemma flattenedCount_4_2 : flattenedCount 4 2 = 4 := by
  rw [flattenedCount_succ_succ 2 (by omega), flattenedCount_3_2]
  have h21 : flattenedCount 2 1 = 1 := flattenedCount_one_right (by omega)
  have h11 : flattenedCount 1 1 = 1 := flattenedCount_one_right (by omega)
  simp [Finset.sum_Icc_succ_top, h21, h11]

private lemma flattenedCount_5_2 : flattenedCount 5 2 = 11 := by
  rw [flattenedCount_succ_succ 3 (by omega), flattenedCount_4_2]
  have h31 : flattenedCount 3 1 = 1 := flattenedCount_one_right (by omega)
  have h21 : flattenedCount 2 1 = 1 := flattenedCount_one_right (by omega)
  have h11 : flattenedCount 1 1 = 1 := flattenedCount_one_right (by omega)
  simp [Finset.sum_Icc_succ_top, h31, h21, h11]

private lemma flattenedCount_5_3 : flattenedCount 5 3 = 3 := by
  rw [flattenedCount_succ_succ 3 (by omega)]
  have h43 : flattenedCount 4 3 = 0 := flattenedCount_eq_zero_of_add_one_lt_two_mul (by omega)
  have h22 : flattenedCount 2 2 = 0 := flattenedCount_eq_zero_of_le le_rfl le_rfl
  have h12 : flattenedCount 1 2 = 0 := flattenedCount_eq_zero_of_add_one_lt_two_mul (by omega)
  simp [Finset.sum_Icc_succ_top, h43, flattenedCount_3_2, h22, h12]

/-- **Erratum counterexample (`s = 1, n = 3, k = 2`)** to source Theorem
(`main.tex:360-362`): `1 ≤ 1 ≤ 2 < 3`, yet `f_{4,2}^{(1)} = 4 ≠ 6`. -/
theorem source_ppp_false_s1 :
    1 ≤ 1 ∧ 1 ≤ 2 ∧ 2 < 3 ∧
      flattenedDiffCount 1 (3 + 1) 2 = 4 ∧
      iteratedChooseSum 1 3 (fun m ↦ flattenedCount m (2 - 1)) = 6 ∧
      flattenedDiffCount 1 (3 + 1) 2 ≠
        iteratedChooseSum 1 3 (fun m ↦ flattenedCount m (2 - 1)) := by
  have hl : flattenedDiffCount 1 (3 + 1) 2 = 4 := by
    rw [flattenedDiffCount_one_left (by omega), flattenedCount_4_2]
  have hr : iteratedChooseSum 1 3 (fun m ↦ flattenedCount m (2 - 1)) = 6 := by
    simp only [iteratedChooseSum_succ, iteratedChooseSum_zero]
    have h21 : flattenedCount 2 1 = 1 := flattenedCount_one_right (by omega)
    have h11 : flattenedCount 1 1 = 1 := flattenedCount_one_right (by omega)
    have h01 : flattenedCount 0 1 = 0 := by simp
    simp [Finset.sum_Icc_succ_top, h21, h11, h01]
  refine ⟨le_rfl, by omega, by omega, hl, hr, ?_⟩
  rw [hl, hr]
  decide

/-- **Erratum counterexample (`s = 2, n = 4, k = 3`)** to source Theorem
(`main.tex:360-362`): `1 ≤ 2 ≤ 3 < 4`, yet `f_{6,3}^{(2)} = 22 ≠ 36`. -/
theorem source_ppp_false_s2 :
    1 ≤ 2 ∧ 2 ≤ 3 ∧ 3 < 4 ∧
      flattenedDiffCount 2 (4 + 2) 3 = 22 ∧
      iteratedChooseSum 2 4 (fun m ↦ flattenedCount m (3 - 2)) = 36 ∧
      flattenedDiffCount 2 (4 + 2) 3 ≠
        iteratedChooseSum 2 4 (fun m ↦ flattenedCount m (3 - 2)) := by
  have hl : flattenedDiffCount 2 (4 + 2) 3 = 22 := by
    rw [flattenedDiffCount_two_eq_card_diff_first_run 4 (by omega), sum_Icc_one_four]
    have h22 : flattenedCount 2 2 = 0 := flattenedCount_eq_zero_of_le le_rfl le_rfl
    have h12 : flattenedCount 1 2 = 0 := flattenedCount_eq_zero_of_add_one_lt_two_mul (by omega)
    simp only [show 4 + 1 - 1 = 4 by rfl, show 4 + 1 - 2 = 3 by rfl,
      show 4 + 1 - 3 = 2 by rfl, show 4 + 1 - 4 = 1 by rfl,
      flattenedCount_4_2, flattenedCount_3_2, h22, h12]
    decide
  have hr : iteratedChooseSum 2 4 (fun m ↦ flattenedCount m (3 - 2)) = 36 := by
    simp only [iteratedChooseSum_succ, iteratedChooseSum_zero]
    rw [sum_Icc_one_four]
    rw [show 4 - 1 = 3 by rfl, show 4 - 2 = 2 by rfl, show 4 - 3 = 1 by rfl,
      show 4 - 4 = 0 by rfl, sum_Icc_one_three, sum_Icc_one_two,
      Finset.Icc_self, Finset.sum_singleton, show Finset.Icc 1 0 = ∅ by simp, Finset.sum_empty]
    have h21 : flattenedCount 2 1 = 1 := flattenedCount_one_right (by omega)
    have h11 : flattenedCount 1 1 = 1 := flattenedCount_one_right (by omega)
    have h01 : flattenedCount 0 1 = 0 := by simp
    simp only [h21, h11, h01]
    decide
  refine ⟨by omega, by omega, by omega, hl, hr, ?_⟩
  rw [hl, hr]
  decide

private lemma diff2_3_2 : flattenedDiffCount 2 3 2 = 1 := by
  rw [flattenedDiffCount_two_eq_card_diff_first_run 1 (by omega)]
  have h11 : flattenedCount 1 1 = 1 := flattenedCount_one_right (by omega)
  simp [h11]

private lemma diff2_4_2 : flattenedDiffCount 2 4 2 = 3 := by
  rw [flattenedDiffCount_two_eq_card_diff_first_run 2 (by omega)]
  have h21 : flattenedCount 2 1 = 1 := flattenedCount_one_right (by omega)
  have h11 : flattenedCount 1 1 = 1 := flattenedCount_one_right (by omega)
  simp [Finset.sum_Icc_succ_top, h21, h11]

private lemma diff2_5_2 : flattenedDiffCount 2 5 2 = 7 := by
  rw [flattenedDiffCount_two_eq_card_diff_first_run 3 (by omega)]
  have h31 : flattenedCount 3 1 = 1 := flattenedCount_one_right (by omega)
  have h21 : flattenedCount 2 1 = 1 := flattenedCount_one_right (by omega)
  have h11 : flattenedCount 1 1 = 1 := flattenedCount_one_right (by omega)
  simp [Finset.sum_Icc_succ_top, h31, h21, h11]

private lemma diff2_5_3 : flattenedDiffCount 2 5 3 = 3 := by
  rw [flattenedDiffCount_two_eq_card_diff_first_run 3 (by omega)]
  have h22 : flattenedCount 2 2 = 0 := flattenedCount_eq_zero_of_le le_rfl le_rfl
  have h12 : flattenedCount 1 2 = 0 := flattenedCount_eq_zero_of_add_one_lt_two_mul (by omega)
  simp [Finset.sum_Icc_succ_top, flattenedCount_3_2, h22, h12]

private lemma diff2_6_2 : flattenedDiffCount 2 6 2 = 15 := by
  rw [flattenedDiffCount_two_eq_card_diff_first_run 4 (by omega), sum_Icc_one_four]
  have h41 : flattenedCount 4 1 = 1 := flattenedCount_one_right (by omega)
  have h31 : flattenedCount 3 1 = 1 := flattenedCount_one_right (by omega)
  have h21 : flattenedCount 2 1 = 1 := flattenedCount_one_right (by omega)
  have h11 : flattenedCount 1 1 = 1 := flattenedCount_one_right (by omega)
  simp only [show 4 + 1 - 1 = 4 by rfl, show 4 + 1 - 2 = 3 by rfl,
    show 4 + 1 - 3 = 2 by rfl, show 4 + 1 - 4 = 1 by rfl,
    h41, h31, h21, h11]
  decide

private lemma diff2_6_3 : flattenedDiffCount 2 6 3 = 22 := by
  rw [flattenedDiffCount_two_eq_card_diff_first_run 4 (by omega), sum_Icc_one_four]
  have h22 : flattenedCount 2 2 = 0 := flattenedCount_eq_zero_of_le le_rfl le_rfl
  have h12 : flattenedCount 1 2 = 0 := flattenedCount_eq_zero_of_add_one_lt_two_mul (by omega)
  simp only [show 4 + 1 - 1 = 4 by rfl, show 4 + 1 - 2 = 3 by rfl,
    show 4 + 1 - 3 = 2 by rfl, show 4 + 1 - 4 = 1 by rfl,
    flattenedCount_4_2, flattenedCount_3_2, h22, h12]
  decide

/-- **Table 2 (, `main.tex:157-170`)** exact values of `f_{n, k}^{(2)}` for
`2 ≤ n ≤ 7`, `2 ≤ k ≤ 5`, together with the two table errata at `(7, 3)` (`105 ≠ 106`) and
`(7, 4)` (`15 ≠ 14`). -/
theorem table2_vals :
    flattenedDiffCount 2 2 2 = 0 ∧
      flattenedDiffCount 2 3 2 = 1 ∧ flattenedDiffCount 2 3 3 = 0 ∧
      flattenedDiffCount 2 4 2 = 3 ∧ flattenedDiffCount 2 4 3 = 0 ∧
      flattenedDiffCount 2 5 2 = 7 ∧ flattenedDiffCount 2 5 3 = 3 ∧
        flattenedDiffCount 2 5 4 = 0 ∧
      flattenedDiffCount 2 6 2 = 15 ∧ flattenedDiffCount 2 6 3 = 22 ∧
        flattenedDiffCount 2 6 4 = 0 ∧
      flattenedDiffCount 2 7 2 = 31 ∧ flattenedDiffCount 2 7 3 = 105 ∧
        flattenedDiffCount 2 7 4 = 15 ∧ flattenedDiffCount 2 7 5 = 0 ∧
      flattenedDiffCount 2 7 3 ≠ 106 ∧ flattenedDiffCount 2 7 4 ≠ 14 := by
  have h72 : flattenedDiffCount 2 7 2 = 31 := by
    rw [flattenedDiffCount_two_eq_card_diff_first_run 5 (by omega), sum_Icc_one_five]
    have h51 : flattenedCount 5 1 = 1 := flattenedCount_one_right (by omega)
    have h41 : flattenedCount 4 1 = 1 := flattenedCount_one_right (by omega)
    have h31 : flattenedCount 3 1 = 1 := flattenedCount_one_right (by omega)
    have h21 : flattenedCount 2 1 = 1 := flattenedCount_one_right (by omega)
    have h11 : flattenedCount 1 1 = 1 := flattenedCount_one_right (by omega)
    simp only [show 5 + 1 - 1 = 5 by rfl, show 5 + 1 - 2 = 4 by rfl,
      show 5 + 1 - 3 = 3 by rfl, show 5 + 1 - 4 = 2 by rfl, show 5 + 1 - 5 = 1 by rfl,
      h51, h41, h31, h21, h11]
    decide
  have h73 : flattenedDiffCount 2 7 3 = 105 := by
    rw [flattenedDiffCount_two_eq_card_diff_first_run 5 (by omega), sum_Icc_one_five]
    have h22 : flattenedCount 2 2 = 0 := flattenedCount_eq_zero_of_le le_rfl le_rfl
    have h12 : flattenedCount 1 2 = 0 := flattenedCount_eq_zero_of_add_one_lt_two_mul (by omega)
    simp only [show 5 + 1 - 1 = 5 by rfl, show 5 + 1 - 2 = 4 by rfl,
      show 5 + 1 - 3 = 3 by rfl, show 5 + 1 - 4 = 2 by rfl, show 5 + 1 - 5 = 1 by rfl,
      flattenedCount_5_2, flattenedCount_4_2, flattenedCount_3_2, h22, h12]
    decide
  have h74 : flattenedDiffCount 2 7 4 = 15 := by
    rw [flattenedDiffCount_two_eq_card_diff_first_run 5 (by omega), sum_Icc_one_five]
    have h43 : flattenedCount 4 3 = 0 := flattenedCount_eq_zero_of_add_one_lt_two_mul (by omega)
    have h33 : flattenedCount 3 3 = 0 := flattenedCount_eq_zero_of_le (by omega) (by omega)
    have h23 : flattenedCount 2 3 = 0 := flattenedCount_eq_zero_of_le le_rfl (by omega)
    have h13 : flattenedCount 1 3 = 0 := flattenedCount_eq_zero_of_add_one_lt_two_mul (by omega)
    simp only [show 5 + 1 - 1 = 5 by rfl, show 5 + 1 - 2 = 4 by rfl,
      show 5 + 1 - 3 = 3 by rfl, show 5 + 1 - 4 = 2 by rfl, show 5 + 1 - 5 = 1 by rfl,
      flattenedCount_5_3, h43, h33, h23, h13]
    decide
  refine ⟨flattenedDiffCount_self_eq_zero le_rfl 2,
    diff2_3_2, flattenedDiffCount_eq_zero_of_add_one_lt_two_mul (by omega),
    diff2_4_2, flattenedDiffCount_eq_zero_of_add_one_lt_two_mul (by omega),
    diff2_5_2, diff2_5_3, flattenedDiffCount_eq_zero_of_add_one_lt_two_mul (by omega),
    diff2_6_2, diff2_6_3, flattenedDiffCount_eq_zero_of_add_one_lt_two_mul (by omega),
    h72, h73, h74, flattenedDiffCount_eq_zero_of_add_one_lt_two_mul (by omega), ?_, ?_⟩
  · rw [h73]; decide
  · rw [h74]; decide

/-- **Table 3 (, `main.tex:175-187`)** exact values of `f_{n, k}^{(3)}` for
`4 ≤ n ≤ 8`, `3 ≤ k ≤ 5`, together with the table erratum at `(8, 4)` (`140 ≠ 139`). -/
theorem table3_vals :
    flattenedDiffCount 3 4 3 = 0 ∧
      flattenedDiffCount 3 5 3 = 2 ∧ flattenedDiffCount 3 5 4 = 0 ∧
      flattenedDiffCount 3 6 3 = 12 ∧ flattenedDiffCount 3 6 4 = 0 ∧
      flattenedDiffCount 3 7 3 = 50 ∧ flattenedDiffCount 3 7 4 = 12 ∧
        flattenedDiffCount 3 7 5 = 0 ∧
      flattenedDiffCount 3 8 3 = 180 ∧ flattenedDiffCount 3 8 4 = 140 ∧
        flattenedDiffCount 3 8 5 = 0 ∧
      flattenedDiffCount 3 8 4 ≠ 139 := by
  have h43 : flattenedDiffCount 3 4 3 = 0 :=
    flattenedDiffCount_eq_zero_of_add_one_lt_two_mul (by omega)
  have h53 : flattenedDiffCount 3 5 3 = 2 := by
    rw [flattenedDiffCount_succ 2 2 3 (by omega) (by omega)]
    have h22 : flattenedDiffCount 2 2 2 = 0 := flattenedDiffCount_self_eq_zero le_rfl 2
    simp [Finset.sum_Icc_succ_top, diff2_3_2, h22]
  have h63 : flattenedDiffCount 3 6 3 = 12 := by
    rw [flattenedDiffCount_succ 2 3 3 (by omega) (by omega)]
    have h22 : flattenedDiffCount 2 2 2 = 0 := flattenedDiffCount_self_eq_zero le_rfl 2
    simp [Finset.sum_Icc_succ_top, diff2_4_2, diff2_3_2, h22]
  have h73 : flattenedDiffCount 3 7 3 = 50 := by
    rw [flattenedDiffCount_succ 2 4 3 (by omega) (by omega), sum_Icc_one_four]
    have h22 : flattenedDiffCount 2 2 2 = 0 := flattenedDiffCount_self_eq_zero le_rfl 2
    simp only [show 4 + 2 - 1 = 5 by rfl, show 4 + 2 - 2 = 4 by rfl,
      show 4 + 2 - 3 = 3 by rfl, show 4 + 2 - 4 = 2 by rfl,
      diff2_5_2, diff2_4_2, diff2_3_2, h22]
    decide
  have h74 : flattenedDiffCount 3 7 4 = 12 := by
    rw [flattenedDiffCount_succ 2 4 4 (by omega) (by omega)]
    have h43' : flattenedDiffCount 2 4 3 = 0 :=
      flattenedDiffCount_eq_zero_of_add_one_lt_two_mul (by omega)
    have h33' : flattenedDiffCount 2 3 3 = 0 :=
      flattenedDiffCount_eq_zero_of_add_one_lt_two_mul (by omega)
    have h23' : flattenedDiffCount 2 2 3 = 0 := flattenedDiffCount_self_eq_zero le_rfl 3
    simp [Finset.sum_Icc_succ_top, diff2_5_3, h43', h33', h23']
  have h83 : flattenedDiffCount 3 8 3 = 180 := by
    rw [flattenedDiffCount_succ 2 5 3 (by omega) (by omega), sum_Icc_one_five]
    have h22 : flattenedDiffCount 2 2 2 = 0 := flattenedDiffCount_self_eq_zero le_rfl 2
    simp only [show 5 + 2 - 1 = 6 by rfl, show 5 + 2 - 2 = 5 by rfl,
      show 5 + 2 - 3 = 4 by rfl, show 5 + 2 - 4 = 3 by rfl, show 5 + 2 - 5 = 2 by rfl,
      diff2_6_2, diff2_5_2, diff2_4_2, diff2_3_2, h22]
    decide
  have h84 : flattenedDiffCount 3 8 4 = 140 := by
    rw [flattenedDiffCount_succ 2 5 4 (by omega) (by omega), sum_Icc_one_five]
    have h43' : flattenedDiffCount 2 4 3 = 0 :=
      flattenedDiffCount_eq_zero_of_add_one_lt_two_mul (by omega)
    have h33' : flattenedDiffCount 2 3 3 = 0 :=
      flattenedDiffCount_eq_zero_of_add_one_lt_two_mul (by omega)
    have h23' : flattenedDiffCount 2 2 3 = 0 := flattenedDiffCount_self_eq_zero le_rfl 3
    simp only [show 5 + 2 - 1 = 6 by rfl, show 5 + 2 - 2 = 5 by rfl,
      show 5 + 2 - 3 = 4 by rfl, show 5 + 2 - 4 = 3 by rfl, show 5 + 2 - 5 = 2 by rfl,
      diff2_6_3, diff2_5_3, h43', h33', h23']
    decide
  refine ⟨h43, h53, flattenedDiffCount_eq_zero_of_add_one_lt_two_mul (by omega),
    h63, flattenedDiffCount_eq_zero_of_add_one_lt_two_mul (by omega),
    h73, h74, flattenedDiffCount_eq_zero_of_add_one_lt_two_mul (by omega),
    h83, h84, flattenedDiffCount_eq_zero_of_add_one_lt_two_mul (by omega), ?_⟩
  rw [h84]; decide

end TablesAndErrata

end Papers.arxiv_2007_03821
