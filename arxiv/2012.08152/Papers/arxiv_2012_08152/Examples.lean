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

public import Papers.arxiv_2012_08152.ModelFlexibility
public import Papers.arxiv_2012_08152.BranchAndBound

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Worked Examples from `arXiv:2012.08152` (Table 1 and Section 4.2)

Formalization of the Table 1 weight matrix and optimal schedule (`main.tex` lines 318–336),
the Section 4.2 worked 4-job $p = 2$ counterexample (`main.tex` lines 379–413) demonstrating
Algorithm 1 suboptimality ($188 > 182$) while Algorithm 2 and WSRPT achieve the LP lower bound
$l_b = 182$, formalization-note and Section 6.3 witnesses, and regression witnesses for
minimum-preemption
BnB tie-breaking and Corollary 2.2 normalization of Algorithm 1/2 outputs, under standard Lean
axioms.
-/

namespace Papers.arxiv_2012_08152

open scoped BigOperators

@[expose] public section

/-! ### Part 1: Table 1 Worked 2-Job $p = 3$ Example (`main.tex` lines 318–336) -/

/-- Table 1 worked instance (`main.tex` lines 318–336): $n = 2$, $p = 3$, $r = (1, 3)$,
$w = (1, 3)$, $T = 6$. -/
abbrev table1Instance : EqualLengthInstance where
  n := 2
  p := 3
  hn := by norm_num
  hp := by norm_num
  r := ![1, 3]
  hr := by intro j; fin_cases j <;> norm_num
  w := ![1, 3]

/-- Optimal schedule `(1, 1, 2, 2, 2, 1)` (0-indexed `![0, 0, 1, 1, 1, 0]`) for Table 1. -/
abbrev table1OptSchedule : Fin table1Instance.horizon → Fin table1Instance.n :=
  ![0, 0, 1, 1, 1, 0]

private lemma fin_sum_2 {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : n = 2) (f : Fin n → M) :
    ∑ i : Fin n, f i = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  subst hn
  rw [Fin.sum_univ_two]
  rfl

private lemma fin_sum_3 {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : n = 3) (f : Fin n → M) :
    ∑ i : Fin n, f i = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ := by
  subst hn
  rw [Fin.sum_univ_three]
  rfl

private lemma fin_sum_6 {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : n = 6) (f : Fin n → M) :
    ∑ i : Fin n, f i =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ +
      f ⟨3, by omega⟩ + f ⟨4, by omega⟩ + f ⟨5, by omega⟩ := by
  subst hn
  rw [Fin.sum_univ_six]
  rfl

private lemma ofNoIdleMap_fin6 {α : Type*} {n : ℕ} (hn : n = 6) (f : Fin n → α) :
    PreemptiveScheduling.ofNoIdleMap f =
      [some (f ⟨0, by omega⟩), some (f ⟨1, by omega⟩), some (f ⟨2, by omega⟩),
       some (f ⟨3, by omega⟩), some (f ⟨4, by omega⟩), some (f ⟨5, by omega⟩)] := by
  subst hn
  refine List.ext_getElem (by simp [PreemptiveScheduling.ofNoIdleMap_length]) fun i hi _ ↦ ?_
  rw [PreemptiveScheduling.ofNoIdleMap_length] at hi
  rw [PreemptiveScheduling.ofNoIdleMap_getElem f hi]
  interval_cases i <;> rfl

/-- Helper converting a computable `Bool`-filter on `zipIdx` into the classical `unitCompletionSlot`
filter. -/
private lemma filterMap_some_dec_eq {α : Type*} [DecidableEq α] (L : List (Option α)) (j : α) :
    ((L.zipIdx 1).filterMap fun ⟨oj, idx⟩ ↦
        @ite (Option ℕ) (oj = some j) (Classical.propDecidable _) (some idx) none) =
      (L.zipIdx 1).filterMap fun ⟨oj, idx⟩ ↦ if oj = some j then some idx else none := by
  congr 1
  funext ⟨oj, idx⟩
  simp

/-- **Table 1 Weight Matrix & Exact Optimal Solution (`main.tex` lines 318–336)**: verifies key
entries of the $6 \times 6$ weight matrix $w_{jkt}$ and proves that `table1OptSchedule` achieves
the global minimum BLP objective `21` ($3 \cdot 5 + 1 \cdot 6 = 21$). -/
theorem table1_weights_and_optimal :
    blpWeight table1Instance 0 0 ⟨0, by decide⟩ = (0 : ℝ) ∧
    blpWeight table1Instance 0 0 ⟨4, by decide⟩ = ⊤ ∧
    blpWeight table1Instance 0 2 ⟨2, by decide⟩ = (3 : ℝ) ∧
    blpWeight table1Instance 1 0 ⟨1, by decide⟩ = ⊤ ∧
    blpWeight table1Instance 1 1 ⟨3, by decide⟩ = (0 : ℝ) ∧
    blpWeight table1Instance 1 1 ⟨5, by decide⟩ = ⊤ ∧
    blpWeight table1Instance 1 2 ⟨4, by decide⟩ = (15 : ℝ) ∧
    blpWeight table1Instance 1 2 ⟨5, by decide⟩ = (18 : ℝ) ∧
    BLPFeasible table1Instance (scheduleToBLP table1Instance table1OptSchedule) ∧
    blpObjective table1Instance (scheduleToBLP table1Instance table1OptSchedule) = 21 ∧
    ∀ x, BLPFeasible table1Instance x → 21 ≤ blpObjective table1Instance x := by
  have hhor : table1Instance.horizon = 6 := by decide
  have hn : table1Instance.n = 2 := by decide
  have hp : table1Instance.p = 3 := by decide
  have hstruct : IsStructuredEqualLengthSchedule table1Instance table1OptSchedule := by
    refine ⟨?_, ?_, ?_⟩
    · intro j; fin_cases j <;> decide
    · intro t; fin_cases t <;> decide
    · decide
  have hw000 : blpWeight table1Instance 0 0 ⟨0, by decide⟩ = (0 : ℝ) := by
    rw [blpWeight_def, ite_eq_left_iff.mpr fun h ↦ absurd (by decide) h]
    norm_num [table1Instance]
  have hw004 : blpWeight table1Instance 0 0 ⟨4, by decide⟩ = ⊤ := by
    rw [blpWeight_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]
  have hw022 : blpWeight table1Instance 0 2 ⟨2, by decide⟩ = (3 : ℝ) := by
    rw [blpWeight_def, ite_eq_left_iff.mpr fun h ↦ absurd (by decide) h]
    norm_num [table1Instance]
  have hw101 : blpWeight table1Instance 1 0 ⟨1, by decide⟩ = ⊤ := by
    rw [blpWeight_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]
  have hw113 : blpWeight table1Instance 1 1 ⟨3, by decide⟩ = (0 : ℝ) := by
    rw [blpWeight_def, ite_eq_left_iff.mpr fun h ↦ absurd (by decide) h]
    norm_num [table1Instance]
  have hw115 : blpWeight table1Instance 1 1 ⟨5, by decide⟩ = ⊤ := by
    rw [blpWeight_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]
  have hw124 : blpWeight table1Instance 1 2 ⟨4, by decide⟩ = (15 : ℝ) := by
    rw [blpWeight_def, ite_eq_left_iff.mpr fun h ↦ absurd (by decide) h]
    norm_num [table1Instance]
  have hw125 : blpWeight table1Instance 1 2 ⟨5, by decide⟩ = (18 : ℝ) := by
    rw [blpWeight_def, ite_eq_left_iff.mpr fun h ↦ absurd (by decide) h]
    norm_num [table1Instance]
  refine ⟨hw000, hw004, hw022, hw101, hw113, hw115, hw124, hw125,
    scheduleToBLP_feasible hstruct, ?_, ?_⟩
  · rw [scheduleToBLP_objective hstruct]
    rw [noIdleTWCT_def, Fin.sum_univ_two]
    simp only [noIdleCompletionSlot_def, PreemptiveScheduling.unitCompletionSlot_def,
      table1Instance, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [ofNoIdleMap_fin6 hhor, filterMap_some_dec_eq, filterMap_some_dec_eq]
    have h0 : table1OptSchedule ⟨0, by decide⟩ = 0 := by decide
    have h1 : table1OptSchedule ⟨1, by decide⟩ = 0 := by decide
    have h2 : table1OptSchedule ⟨2, by decide⟩ = 1 := by decide
    have h3 : table1OptSchedule ⟨3, by decide⟩ = 1 := by decide
    have h4 : table1OptSchedule ⟨4, by decide⟩ = 1 := by decide
    have h5 : table1OptSchedule ⟨5, by decide⟩ = 0 := by decide
    rw [h0, h1, h2, h3, h4, h5]
    decide
  · intro x hx
    let j0 : Fin table1Instance.n := ⟨0, by decide⟩
    let j1 : Fin table1Instance.n := ⟨1, by decide⟩
    let k0 : Fin table1Instance.p := ⟨0, by decide⟩
    let k1 : Fin table1Instance.p := ⟨1, by decide⟩
    let k2 : Fin table1Instance.p := ⟨2, by decide⟩
    let t0 : Fin table1Instance.horizon := ⟨0, by decide⟩
    let t1 : Fin table1Instance.horizon := ⟨1, by decide⟩
    let t2 : Fin table1Instance.horizon := ⟨2, by decide⟩
    let t3 : Fin table1Instance.horizon := ⟨3, by decide⟩
    let t4 : Fin table1Instance.horizon := ⟨4, by decide⟩
    let t5 : Fin table1Instance.horizon := ⟨5, by decide⟩
    have hsum2 : ∑ t : Fin table1Instance.horizon, (x j1 k2 t : ℝ) = 1 := hx.1.1 j1 k2
    have hsum2_nat : ∑ t : Fin table1Instance.horizon, x j1 k2 t = 1 := by exact_mod_cast hsum2
    have hsum1 : ∑ t : Fin table1Instance.horizon, (x j0 k2 t : ℝ) = 1 := hx.1.1 j0 k2
    have hsum1_nat : ∑ t : Fin table1Instance.horizon, x j0 k2 t = 1 := by exact_mod_cast hsum1
    have hsum_t5 :
        ∑ j : Fin table1Instance.n, ∑ k : Fin table1Instance.p, (x j k t5 : ℝ) = 1 :=
      hx.1.2.1 t5
    have hsum_t5_nat : ∑ j : Fin table1Instance.n, ∑ k : Fin table1Instance.p, x j k t5 = 1 := by
      exact_mod_cast hsum_t5
    rw [fin_sum_6 hhor] at hsum2_nat hsum1_nat
    rw [fin_sum_2 hn, fin_sum_3 hp, fin_sum_3 hp] at hsum_t5_nat
    have hvalid2 := hx.1.2.2.2.2 j1 k2
    have hv2_0 : x j1 k2 t0 = 0 := by
      by_contra hne; exact absurd (hvalid2 t0 (by positivity)) (by decide)
    have hv2_1 : x j1 k2 t1 = 0 := by
      by_contra hne; exact absurd (hvalid2 t1 (by positivity)) (by decide)
    have hv2_2 : x j1 k2 t2 = 0 := by
      by_contra hne; exact absurd (hvalid2 t2 (by positivity)) (by decide)
    have hv2_3 : x j1 k2 t3 = 0 := by
      by_contra hne; exact absurd (hvalid2 t3 (by positivity)) (by decide)
    have hvalid1 := hx.1.2.2.2.2 j0 k2
    have hv1_0 : x j0 k2 t0 = 0 := by
      by_contra hne; exact absurd (hvalid1 t0 (by positivity)) (by decide)
    have hv1_1 : x j0 k2 t1 = 0 := by
      by_contra hne; exact absurd (hvalid1 t1 (by positivity)) (by decide)
    have hv1_1_5 : x j0 k1 t5 = 0 := by
      by_contra hne; exact absurd (hx.1.2.2.2.2 j0 k1 t5 (by positivity)) (by decide)
    have hv1_0_5 : x j0 k0 t5 = 0 := by
      by_contra hne; exact absurd (hx.1.2.2.2.2 j0 k0 t5 (by positivity)) (by decide)
    have hv2_1_5 : x j1 k1 t5 = 0 := by
      by_contra hne; exact absurd (hx.1.2.2.2.2 j1 k1 t5 (by positivity)) (by decide)
    have hv2_0_5 : x j1 k0 t5 = 0 := by
      by_contra hne; exact absurd (hx.1.2.2.2.2 j1 k0 t5 (by positivity)) (by decide)
    have hw_j0 : table1Instance.w j0 = 1 := rfl
    have hw_j1 : table1Instance.w j1 = 3 := rfl
    have hobj_eq :
        blpObjective table1Instance x =
          (3 * x j0 k2 t2 + 4 * x j0 k2 t3 + 5 * x j0 k2 t4 + 6 * x j0 k2 t5) +
          (x j0 k2 t0 + 2 * x j0 k2 t1 + 3 * x j1 k2 t0 + 6 * x j1 k2 t1 + 9 * x j1 k2 t2 +
            12 * x j1 k2 t3 + 15 * x j1 k2 t4 + 18 * x j1 k2 t5) := by
      rw [blpObjective_def, fin_sum_2 hn, fin_sum_3 hp, fin_sum_3 hp]
      rw [fin_sum_6 hhor, fin_sum_6 hhor, fin_sum_6 hhor, fin_sum_6 hhor, fin_sum_6 hhor,
        fin_sum_6 hhor]
      change (((if 0 + 1 = 3 then table1Instance.w j0 * (0 + 1) else 0) * x j0 k0 t0 +
               (if 0 + 1 = 3 then table1Instance.w j0 * (1 + 1) else 0) * x j0 k0 t1 +
               (if 0 + 1 = 3 then table1Instance.w j0 * (2 + 1) else 0) * x j0 k0 t2 +
               (if 0 + 1 = 3 then table1Instance.w j0 * (3 + 1) else 0) * x j0 k0 t3 +
               (if 0 + 1 = 3 then table1Instance.w j0 * (4 + 1) else 0) * x j0 k0 t4 +
               (if 0 + 1 = 3 then table1Instance.w j0 * (5 + 1) else 0) * x j0 k0 t5) +
              ((if 1 + 1 = 3 then table1Instance.w j0 * (0 + 1) else 0) * x j0 k1 t0 +
               (if 1 + 1 = 3 then table1Instance.w j0 * (1 + 1) else 0) * x j0 k1 t1 +
               (if 1 + 1 = 3 then table1Instance.w j0 * (2 + 1) else 0) * x j0 k1 t2 +
               (if 1 + 1 = 3 then table1Instance.w j0 * (3 + 1) else 0) * x j0 k1 t3 +
               (if 1 + 1 = 3 then table1Instance.w j0 * (4 + 1) else 0) * x j0 k1 t4 +
               (if 1 + 1 = 3 then table1Instance.w j0 * (5 + 1) else 0) * x j0 k1 t5) +
              ((if 2 + 1 = 3 then table1Instance.w j0 * (0 + 1) else 0) * x j0 k2 t0 +
               (if 2 + 1 = 3 then table1Instance.w j0 * (1 + 1) else 0) * x j0 k2 t1 +
               (if 2 + 1 = 3 then table1Instance.w j0 * (2 + 1) else 0) * x j0 k2 t2 +
               (if 2 + 1 = 3 then table1Instance.w j0 * (3 + 1) else 0) * x j0 k2 t3 +
               (if 2 + 1 = 3 then table1Instance.w j0 * (4 + 1) else 0) * x j0 k2 t4 +
               (if 2 + 1 = 3 then table1Instance.w j0 * (5 + 1) else 0) * x j0 k2 t5)) +
             (((if 0 + 1 = 3 then table1Instance.w j1 * (0 + 1) else 0) * x j1 k0 t0 +
               (if 0 + 1 = 3 then table1Instance.w j1 * (1 + 1) else 0) * x j1 k0 t1 +
               (if 0 + 1 = 3 then table1Instance.w j1 * (2 + 1) else 0) * x j1 k0 t2 +
               (if 0 + 1 = 3 then table1Instance.w j1 * (3 + 1) else 0) * x j1 k0 t3 +
               (if 0 + 1 = 3 then table1Instance.w j1 * (4 + 1) else 0) * x j1 k0 t4 +
               (if 0 + 1 = 3 then table1Instance.w j1 * (5 + 1) else 0) * x j1 k0 t5) +
              ((if 1 + 1 = 3 then table1Instance.w j1 * (0 + 1) else 0) * x j1 k1 t0 +
               (if 1 + 1 = 3 then table1Instance.w j1 * (1 + 1) else 0) * x j1 k1 t1 +
               (if 1 + 1 = 3 then table1Instance.w j1 * (2 + 1) else 0) * x j1 k1 t2 +
               (if 1 + 1 = 3 then table1Instance.w j1 * (3 + 1) else 0) * x j1 k1 t3 +
               (if 1 + 1 = 3 then table1Instance.w j1 * (4 + 1) else 0) * x j1 k1 t4 +
               (if 1 + 1 = 3 then table1Instance.w j1 * (5 + 1) else 0) * x j1 k1 t5) +
              ((if 2 + 1 = 3 then table1Instance.w j1 * (0 + 1) else 0) * x j1 k2 t0 +
               (if 2 + 1 = 3 then table1Instance.w j1 * (1 + 1) else 0) * x j1 k2 t1 +
               (if 2 + 1 = 3 then table1Instance.w j1 * (2 + 1) else 0) * x j1 k2 t2 +
               (if 2 + 1 = 3 then table1Instance.w j1 * (3 + 1) else 0) * x j1 k2 t3 +
               (if 2 + 1 = 3 then table1Instance.w j1 * (4 + 1) else 0) * x j1 k2 t4 +
               (if 2 + 1 = 3 then table1Instance.w j1 * (5 + 1) else 0) * x j1 k2 t5)) = _
      rw [hw_j0, hw_j1]
      norm_num
      ring
    change x j0 k2 ⟨0, _⟩ + x j0 k2 ⟨1, _⟩ + x j0 k2 ⟨2, _⟩ + x j0 k2 ⟨3, _⟩ + x j0 k2 ⟨4, _⟩ +
      x j0 k2 ⟨5, _⟩ = 1 at hsum1_nat
    change x j1 k2 ⟨0, _⟩ + x j1 k2 ⟨1, _⟩ + x j1 k2 ⟨2, _⟩ + x j1 k2 ⟨3, _⟩ + x j1 k2 ⟨4, _⟩ +
      x j1 k2 ⟨5, _⟩ = 1 at hsum2_nat
    change (x j0 k0 ⟨5, _⟩ + x j0 k1 ⟨5, _⟩ + x j0 k2 ⟨5, _⟩) +
      (x j1 k0 ⟨5, _⟩ + x j1 k1 ⟨5, _⟩ + x j1 k2 ⟨5, _⟩) = 1 at hsum_t5_nat
    change x j0 k2 t0 + x j0 k2 t1 + x j0 k2 t2 + x j0 k2 t3 + x j0 k2 t4 + x j0 k2 t5 = 1
      at hsum1_nat
    change x j1 k2 t0 + x j1 k2 t1 + x j1 k2 t2 + x j1 k2 t3 + x j1 k2 t4 + x j1 k2 t5 = 1
      at hsum2_nat
    change (x j0 k0 t5 + x j0 k1 t5 + x j0 k2 t5) +
      (x j1 k0 t5 + x j1 k1 t5 + x j1 k2 t5) = 1 at hsum_t5_nat
    rw [hv1_0, hv1_1] at hsum1_nat
    rw [hv2_0, hv2_1, hv2_2, hv2_3] at hsum2_nat
    rw [hv1_0_5, hv1_1_5, hv2_0_5, hv2_1_5] at hsum_t5_nat
    omega

/-! ### Part 2: Section 4.2 Worked 4-Job $p = 2$ Counterexample (Tables 2 & 3) -/

/-- Table 2 worked instance (`main.tex` lines 379–388): $n = 4$, $p = 2$, $r = (1, 4, 3, 2)$,
$w = (4, 9, 12, 9)$, $T = 8$. -/
abbrev example42Instance : EqualLengthInstance where
  n := 4
  p := 2
  hn := by norm_num
  hp := by norm_num
  r := ![1, 4, 3, 2]
  hr := by intro j; fin_cases j <;> norm_num
  w := ![4, 9, 12, 9]

private lemma ofNoIdleMap_fin8 {α : Type*} {n : ℕ} (hn : n = 8) (f : Fin n → α) :
    PreemptiveScheduling.ofNoIdleMap f =
      [some (f ⟨0, by omega⟩), some (f ⟨1, by omega⟩), some (f ⟨2, by omega⟩),
       some (f ⟨3, by omega⟩), some (f ⟨4, by omega⟩), some (f ⟨5, by omega⟩),
       some (f ⟨6, by omega⟩), some (f ⟨7, by omega⟩)] := by
  subst hn
  refine List.ext_getElem (by simp [PreemptiveScheduling.ofNoIdleMap_length]) fun i hi _ ↦ ?_
  rw [PreemptiveScheduling.ofNoIdleMap_length] at hi
  rw [PreemptiveScheduling.ofNoIdleMap_getElem f hi]
  interval_cases i <;> rfl

/-- Scaled integer table ($2 x^\star$) for `example42LPStar` enabling fast `decide` checks. -/
private def example42LPStar2 (j k t : ℕ) : ℕ :=
  if j = 0 ∧ k = 0 ∧ t = 0 then 2
  else if
    (j = 0 ∧ k = 1 ∧ (t = 1 ∨ t = 7)) ∨
    (j = 1 ∧ k = 0 ∧ (t = 4 ∨ t = 6)) ∨
    (j = 1 ∧ k = 1 ∧ (t = 5 ∨ t = 7)) ∨
    (j = 2 ∧ k = 0 ∧ (t = 2 ∨ t = 3)) ∨
    (j = 2 ∧ k = 1 ∧ (t = 3 ∨ t = 4)) ∨
    (j = 3 ∧ k = 0 ∧ (t = 1 ∨ t = 5)) ∨
    (j = 3 ∧ k = 1 ∧ (t = 2 ∨ t = 6))
  then 1 else 0

/-- Table 3 fractional LP relaxation solution $x^\star$ (`main.tex` lines 393–405) with lower
bound $l_b = 182$. -/
noncomputable abbrev example42LPStar
    (j : Fin example42Instance.n) (k : Fin example42Instance.p)
    (t : Fin example42Instance.horizon) : ℝ :=
  if j.val = 0 ∧ k.val = 0 ∧ t.val = 0 then 1
  else if
    (j.val = 0 ∧ k.val = 1 ∧ (t.val = 1 ∨ t.val = 7)) ∨
    (j.val = 1 ∧ k.val = 0 ∧ (t.val = 4 ∨ t.val = 6)) ∨
    (j.val = 1 ∧ k.val = 1 ∧ (t.val = 5 ∨ t.val = 7)) ∨
    (j.val = 2 ∧ k.val = 0 ∧ (t.val = 2 ∨ t.val = 3)) ∨
    (j.val = 2 ∧ k.val = 1 ∧ (t.val = 3 ∨ t.val = 4)) ∨
    (j.val = 3 ∧ k.val = 0 ∧ (t.val = 1 ∨ t.val = 5)) ∨
    (j.val = 3 ∧ k.val = 1 ∧ (t.val = 2 ∨ t.val = 6))
  then 1 / 2 else 0

private lemma example42LPStar_eq_half (j : Fin example42Instance.n) (k : Fin example42Instance.p)
    (t : Fin example42Instance.horizon) :
    example42LPStar j k t = (example42LPStar2 j.val k.val t.val : ℝ) / 2 := by
  dsimp only [example42LPStar, example42LPStar2]
  split_ifs <;> norm_num

private lemma example42LPStar_ne_zero_ne_one (j : Fin 4) (k : Fin 2)
    (t : Fin example42Instance.horizon)
    (h1 : ¬ (j.val = 0 ∧ k.val = 0 ∧ t.val = 0))
    (h2 : (j.val = 0 ∧ k.val = 1 ∧ (t.val = 1 ∨ t.val = 7)) ∨
          (j.val = 1 ∧ k.val = 0 ∧ (t.val = 4 ∨ t.val = 6)) ∨
          (j.val = 1 ∧ k.val = 1 ∧ (t.val = 5 ∨ t.val = 7)) ∨
          (j.val = 2 ∧ k.val = 0 ∧ (t.val = 2 ∨ t.val = 3)) ∨
          (j.val = 2 ∧ k.val = 1 ∧ (t.val = 3 ∨ t.val = 4)) ∨
          (j.val = 3 ∧ k.val = 0 ∧ (t.val = 1 ∨ t.val = 5)) ∨
          (j.val = 3 ∧ k.val = 1 ∧ (t.val = 2 ∨ t.val = 6))) :
    example42LPStar j k t ≠ 0 ∧ example42LPStar j k t ≠ 1 := by
  dsimp only [example42LPStar]
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)]
  norm_num

private lemma example42LPStar_lastPart_pos_iff (j : Fin 4)
    (t : Fin example42Instance.horizon) :
    0 < example42LPStar j
      ⟨example42Instance.p - 1, Nat.sub_lt example42Instance.hp Nat.one_pos⟩ t ↔
      (j.val = 0 ∧ (t.val = 1 ∨ t.val = 7)) ∨
      (j.val = 1 ∧ (t.val = 5 ∨ t.val = 7)) ∨
      (j.val = 2 ∧ (t.val = 3 ∨ t.val = 4)) ∨
      (j.val = 3 ∧ (t.val = 2 ∨ t.val = 6)) := by
  fin_cases j <;> fin_cases t <;> dsimp only [example42LPStar] <;> norm_num

/-- Embed an 8-slot partial schedule into `Fin example42Instance.horizon → Option (Fin 4)`. -/
private abbrev mkU8 (v : Fin 8 → Option (Fin 4)) (t : Fin example42Instance.horizon) :
    Option (Fin 4) :=
  v ⟨t.val, t.isLt⟩

/-- Embed an 8-slot total schedule into
`Fin example42Instance.horizon → Fin example42Instance.n`. -/
abbrev mkSched8 (v : Fin 8 → Fin 4) (t : Fin example42Instance.horizon) : Fin example42Instance.n :=
  v ⟨t.val, t.isLt⟩

private lemma example42_estComp_eq (j : Fin 4) :
    estimatedCompletion example42Instance example42LPStar j =
      (Finset.univ.filter fun t : Fin example42Instance.horizon ↦
        (j.val = 0 ∧ (t.val = 1 ∨ t.val = 7)) ∨
        (j.val = 1 ∧ (t.val = 5 ∨ t.val = 7)) ∨
        (j.val = 2 ∧ (t.val = 3 ∨ t.val = 4)) ∨
        (j.val = 3 ∧ (t.val = 2 ∨ t.val = 6))).sup fun t ↦ t.val + 1 := by
  rw [estimatedCompletion_def]
  congr 1
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact example42LPStar_lastPart_pos_iff j t

private lemma sum_div_two_cast {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (∑ i ∈ s, (f i : ℝ) / 2) = ((∑ i ∈ s, f i : ℕ) : ℝ) / 2 := by
  rw [← Finset.sum_div, Nat.cast_sum]

private lemma lpFeasible_of_half_nat {inst : EqualLengthInstance}
    {x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ}
    (x2 : ℕ → ℕ → ℕ → ℕ)
    (hx_eq : ∀ (j : Fin inst.n) (k : Fin inst.p) (t : Fin inst.horizon),
      x j k t = (x2 j.val k.val t.val : ℝ) / 2)
    (hsum_jkt : ∀ (j : Fin inst.n) (k : Fin inst.p),
      ∑ t : Fin inst.horizon, x2 j.val k.val t.val = 2)
    (hsum_t : ∀ t : Fin inst.horizon,
      ∑ j : Fin inst.n, ∑ k : Fin inst.p, x2 j.val k.val t.val = 2)
    (hpref_nat : ∀ (j : Fin inst.n) (k : Fin inst.p), k.val + 1 < inst.p →
      ∀ (a : Fin inst.n) (b : Fin inst.p),
      ∑ t ∈ tSubset inst a b,
          (if _ : t.val + 1 < inst.horizon then x2 j.val (k.val + 1) (t.val + 1) else 0) ≤
        ∑ t ∈ tSubset inst a b, x2 j.val k.val t.val)
    (hvalid_nat : ∀ (j : Fin inst.n) (k : Fin inst.p) (t : Fin inst.horizon),
      0 < x2 j.val k.val t.val → IsValidPartSlot inst j k t) :
    LPFeasible inst x := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j k
    simp_rw [hx_eq]
    rw [sum_div_two_cast, hsum_jkt j k]
    norm_num
  · intro t
    simp_rw [hx_eq, sum_div_two_cast]
    rw [hsum_t t]
    norm_num
  · intro j k hk a b
    have hcast :
        (∑ t ∈ tSubset inst a b,
            if h : t.val + 1 < inst.horizon then
              x j ⟨k.val + 1, hk⟩ ⟨t.val + 1, h⟩
            else 0) =
          ((∑ t ∈ tSubset inst a b,
            if _ : t.val + 1 < inst.horizon then
              x2 j.val (k.val + 1) (t.val + 1)
            else 0 : ℕ) : ℝ) / 2 := by
      rw [← sum_div_two_cast]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      split_ifs
      · exact hx_eq j ⟨k.val + 1, hk⟩ ⟨t.val + 1, _⟩
      · simp
    have hcast2 :
        (∑ t ∈ tSubset inst a b, x j k t) =
          ((∑ t ∈ tSubset inst a b, x2 j.val k.val t.val : ℕ) : ℝ) / 2 := by
      rw [← sum_div_two_cast]
      refine Finset.sum_congr rfl fun t _ ↦ hx_eq j k t
    rw [hcast, hcast2]
    have hle : ((∑ t ∈ tSubset inst a b,
          if _ : t.val + 1 < inst.horizon then
            x2 j.val (k.val + 1) (t.val + 1)
          else 0 : ℕ) : ℝ) ≤
        ((∑ t ∈ tSubset inst a b, x2 j.val k.val t.val : ℕ) : ℝ) :=
      Nat.cast_le.mpr (hpref_nat j k hk a b)
    linarith
  · intro j k t
    rw [hx_eq]
    positivity
  · intro j k t hpos
    rw [hx_eq] at hpos
    have hpos2 : 0 < x2 j.val k.val t.val := by
      by_contra hzero
      have hz : x2 j.val k.val t.val = 0 := by omega
      simp [hz] at hpos
    exact hvalid_nat j k t hpos2

private lemma alg2PhaseA_done_of_bool {inst : EqualLengthInstance}
    {x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ}
    (P : Fin inst.horizon × Fin inst.n → Bool)
    (hP : ∀ (j : Fin inst.n) (t : Fin inst.horizon),
      0 < x j ⟨inst.p - 1, Nat.sub_lt inst.hp Nat.one_pos⟩ t ↔ P (t, j) = true)
    (fuel : ℕ)
    (st : (Fin inst.horizon → Option (Fin inst.n)) × Finset (Fin inst.n) ×
      Finset (Fin inst.horizon × Fin inst.n))
    (hemp : (Finset.univ.filter fun y : Fin inst.horizon × Fin inst.n ↦
      y.2 ∈ st.2.1 ∧ y ∉ st.2.2 ∧ P y = true) = ∅) :
    alg2PhaseA inst x fuel st = (st.1, st.2.1) := by
  classical
  induction fuel with
  | zero =>
    rcases st with ⟨u, rem, forb⟩
    exact alg2PhaseA_zero _ _ _ _ _
  | succ fuel _ =>
    rcases st with ⟨u, rem, forb⟩
    rw [alg2PhaseA_succ]
    dsimp only
    have hnot :
        ¬ (Finset.univ.filter fun tj : Fin inst.horizon × Fin inst.n ↦
          tj.2 ∈ rem ∧ tj ∉ forb ∧
            0 < x tj.2 ⟨inst.p - 1, Nat.sub_lt inst.hp Nat.one_pos⟩ tj.1).Nonempty := by
      rw [Finset.not_nonempty_iff_eq_empty]
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      have hy := Finset.eq_empty_iff_forall_notMem.mp hemp y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      rw [hP y.2 y.1]
      exact hy
    exact dite_eq_right hnot

private lemma alg2PhaseA_step_of_bool {inst : EqualLengthInstance}
    {x : Fin inst.n → Fin inst.p → Fin inst.horizon → ℝ}
    (P : Fin inst.horizon × Fin inst.n → Bool)
    (hP : ∀ (j : Fin inst.n) (t : Fin inst.horizon),
      0 < x j ⟨inst.p - 1, Nat.sub_lt inst.hp Nat.one_pos⟩ t ↔ P (t, j) = true)
    (fuel : ℕ) (u : Fin inst.horizon → Option (Fin inst.n))
    (rem : Finset (Fin inst.n)) (forb : Finset (Fin inst.horizon × Fin inst.n))
    (tj : Fin inst.horizon × Fin inst.n)
    (hle : ∀ y ∈ (Finset.univ.filter fun y : Fin inst.horizon × Fin inst.n ↦
      y.2 ∈ rem ∧ y ∉ forb ∧ P y = true), toLex tj ≤ toLex y)
    (hmem : tj ∈ (Finset.univ.filter fun y : Fin inst.horizon × Fin inst.n ↦
      y.2 ∈ rem ∧ y ∉ forb ∧ P y = true)) :
    alg2PhaseA inst x (fuel + 1) (u, rem, forb) =
      @ite _ (canCompleteBy inst u tj.2 tj.1) (Classical.propDecidable _)
        (alg2PhaseA inst x fuel (scheduleEarliestSlots inst u tj.2, rem.erase tj.2, forb))
        (alg2PhaseA inst x fuel (u, rem, insert tj forb)) := by
  classical
  let S := Finset.univ.filter fun y : Fin inst.horizon × Fin inst.n ↦
    y.2 ∈ rem ∧ y ∉ forb ∧ P y = true
  have hSS' :
      (Finset.univ.filter fun y : Fin inst.horizon × Fin inst.n ↦
        y.2 ∈ rem ∧ y ∉ forb ∧
          0 < x y.2 ⟨inst.p - 1, Nat.sub_lt inst.hp Nat.one_pos⟩ y.1) = S := by
    ext y
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hP y.2 y.1]
  have hne' :
      (Finset.univ.filter fun y : Fin inst.horizon × Fin inst.n ↦
        y.2 ∈ rem ∧ y ∉ forb ∧
          0 < x y.2 ⟨inst.p - 1, Nat.sub_lt inst.hp Nat.one_pos⟩ y.1).Nonempty := by
    rw [hSS']
    exact ⟨tj, hmem⟩
  rw [alg2PhaseA_succ]
  dsimp only
  rw [dite_eq_left hne']
  have hmin_eq :
      ofLex (((Finset.univ.filter fun y : Fin inst.horizon × Fin inst.n ↦
        y.2 ∈ rem ∧ y ∉ forb ∧
          0 < x y.2 ⟨inst.p - 1, Nat.sub_lt inst.hp Nat.one_pos⟩ y.1).image toLex).min'
        (hne'.image toLex)) = tj := by
    have hmin' :
        ((Finset.univ.filter fun y : Fin inst.horizon × Fin inst.n ↦
          y.2 ∈ rem ∧ y ∉ forb ∧
            0 < x y.2 ⟨inst.p - 1, Nat.sub_lt inst.hp Nat.one_pos⟩ y.1).image toLex).min'
          (hne'.image toLex) = toLex tj := by
      refine (Finset.min'_eq_iff _ _ _).mpr
        ⟨Finset.mem_image.mpr ⟨tj, by rw [hSS']; exact hmem, rfl⟩, fun y hy ↦ ?_⟩
      rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
      rw [hSS'] at hz
      exact hle z hz
    rw [hmin']
    rfl
  rw [hmin_eq]

/-- **Section 4.2 LP Relaxation Verification (`main.tex` lines 390, 407)**: `example42LPStar` is
LP-feasible with objective $l_b = 182$, and all 4 jobs are fractional ($J_I = \emptyset$,
$J_F = \{1, 2, 3, 4\}$). -/
theorem example42_lp_feasible_and_value :
    LPFeasible example42Instance example42LPStar ∧
    lpObjective example42Instance example42LPStar = 182 ∧
    integralJobs example42Instance example42LPStar = ∅ ∧
    fractionalJobs example42Instance example42LPStar = Finset.univ := by
  have hsum_jkt :
      ∀ (j : Fin example42Instance.n) (k : Fin example42Instance.p),
        ∑ t : Fin example42Instance.horizon, example42LPStar2 j.val k.val t.val = 2 := by
    decide
  have hsum_t :
      ∀ t : Fin example42Instance.horizon,
        ∑ j : Fin example42Instance.n, ∑ k : Fin example42Instance.p,
          example42LPStar2 j.val k.val t.val = 2 := by
    decide
  have hpref_nat :
      ∀ (j : Fin example42Instance.n) (k : Fin example42Instance.p)
        (hk : k.val + 1 < example42Instance.p)
        (a : Fin example42Instance.n) (b : Fin example42Instance.p),
        ∑ t ∈ tSubset example42Instance a b,
            (if _ : t.val + 1 < example42Instance.horizon then
              example42LPStar2 j.val (k.val + 1) (t.val + 1)
            else 0) ≤
          ∑ t ∈ tSubset example42Instance a b, example42LPStar2 j.val k.val t.val := by
    decide
  have hvalid_nat :
      ∀ (j : Fin example42Instance.n) (k : Fin example42Instance.p)
        (t : Fin example42Instance.horizon),
        0 < example42LPStar2 j.val k.val t.val → IsValidPartSlot example42Instance j k t := by
    decide
  have hobj_nat :
      (∑ j : Fin example42Instance.n, ∑ k : Fin example42Instance.p,
        ∑ t : Fin example42Instance.horizon,
          (if k.val + 1 = example42Instance.p then example42Instance.w j * (t.val + 1) else 0) *
            example42LPStar2 j.val k.val t.val) = 364 := by
    decide
  have hlp : LPFeasible example42Instance example42LPStar :=
    lpFeasible_of_half_nat example42LPStar2 example42LPStar_eq_half
      hsum_jkt hsum_t hpref_nat hvalid_nat
  have hobj : lpObjective example42Instance example42LPStar = 182 := by
    have hobj_eq :
        lpObjective example42Instance example42LPStar =
          ((∑ j : Fin example42Instance.n, ∑ k : Fin example42Instance.p,
            ∑ t : Fin example42Instance.horizon,
              (if k.val + 1 = example42Instance.p then
                example42Instance.w j * (t.val + 1) else 0) *
                example42LPStar2 j.val k.val t.val : ℕ) : ℝ) / 2 := by
      rw [lpObjective_def]
      calc
        ∑ j : Fin example42Instance.n, ∑ k : Fin example42Instance.p,
            ∑ t : Fin example42Instance.horizon,
              (if k.val + 1 = example42Instance.p then
                (example42Instance.w j * (t.val + 1) : ℝ) else 0) *
                example42LPStar j k t
            = ∑ j : Fin example42Instance.n, ∑ k : Fin example42Instance.p,
                ∑ t : Fin example42Instance.horizon,
                  (((if k.val + 1 = example42Instance.p then
                    example42Instance.w j * (t.val + 1) else 0) *
                    example42LPStar2 j.val k.val t.val : ℕ) : ℝ) / 2 := by
              refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
                Finset.sum_congr rfl fun t _ ↦ ?_
              rw [example42LPStar_eq_half]
              split_ifs
              · simp [mul_div_assoc']
              · simp
        _ = _ := by
          simp only [sum_div_two_cast]
    rw [hobj_eq, hobj_nat]
    norm_num
  have hint : integralJobs example42Instance example42LPStar = ∅ := by
    ext j
    simp only [integralJobs_def, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.notMem_empty, iff_false, not_forall]
    fin_cases j
    · exact ⟨⟨1, by decide⟩, ⟨1, by decide⟩,
        not_or.mpr (example42LPStar_ne_zero_ne_one ⟨0, by decide⟩ ⟨1, by decide⟩
          ⟨1, by decide⟩ (by decide) (by decide))⟩
    · exact ⟨⟨0, by decide⟩, ⟨4, by decide⟩,
        not_or.mpr (example42LPStar_ne_zero_ne_one ⟨1, by decide⟩ ⟨0, by decide⟩
          ⟨4, by decide⟩ (by decide) (by decide))⟩
    · exact ⟨⟨0, by decide⟩, ⟨2, by decide⟩,
        not_or.mpr (example42LPStar_ne_zero_ne_one ⟨2, by decide⟩ ⟨0, by decide⟩
          ⟨2, by decide⟩ (by decide) (by decide))⟩
    · exact ⟨⟨0, by decide⟩, ⟨1, by decide⟩,
        not_or.mpr (example42LPStar_ne_zero_ne_one ⟨3, by decide⟩ ⟨0, by decide⟩
          ⟨1, by decide⟩ (by decide) (by decide))⟩
  have hfrac : fractionalJobs example42Instance example42LPStar = Finset.univ := by
    rw [fractionalJobs_def, hint, Finset.sdiff_empty]
  exact ⟨hlp, hobj, hint, hfrac⟩

private lemma example42_alg1JobOrder :
    alg1JobOrder example42Instance example42LPStar = [2, 3, 1, 0] := by
  have h0 : estimatedCompletion example42Instance example42LPStar 0 = 8 := by
    rw [example42_estComp_eq]; decide
  have h1 : estimatedCompletion example42Instance example42LPStar 1 = 8 := by
    rw [example42_estComp_eq]; decide
  have h2 : estimatedCompletion example42Instance example42LPStar 2 = 5 := by
    rw [example42_estComp_eq]; decide
  have h3 : estimatedCompletion example42Instance example42LPStar 3 = 7 := by
    rw [example42_estComp_eq]; decide
  have hfrac : fractionalJobs example42Instance example42LPStar = {0, 1, 2, 3} := by
    rw [example42_lp_feasible_and_value.2.2.2]; decide
  let a₁ : ℕ ×ₗ ℤ ×ₗ ℕ := toLex (5, toLex (-12, 2))
  let a₂ : ℕ ×ₗ ℤ ×ₗ ℕ := toLex (7, toLex (-9, 3))
  let a₃ : ℕ ×ₗ ℤ ×ₗ ℕ := toLex (8, toLex (-9, 1))
  let a₄ : ℕ ×ₗ ℤ ×ₗ ℕ := toLex (8, toLex (-4, 0))
  have himg :
      Finset.image (alg1Key example42Instance example42LPStar)
          (fractionalJobs example42Instance example42LPStar) =
        ({a₁, a₂, a₃, a₄} : Finset (ℕ ×ₗ ℤ ×ₗ ℕ)) := by
    rw [hfrac]
    ext x
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨j, rfl | rfl | rfl | rfl, rfl⟩
      · simp only [alg1Key_def, h0]; exact Or.inr (Or.inr (Or.inr (by decide)))
      · simp only [alg1Key_def, h1]; exact Or.inr (Or.inr (Or.inl (by decide)))
      · simp only [alg1Key_def, h2]; exact Or.inl (by decide)
      · simp only [alg1Key_def, h3]; exact Or.inr (Or.inl (by decide))
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨2, Or.inr (Or.inr (Or.inl rfl)), by simp only [alg1Key_def, h2]; decide⟩
      · exact ⟨3, Or.inr (Or.inr (Or.inr rfl)), by simp only [alg1Key_def, h3]; decide⟩
      · exact ⟨1, Or.inr (Or.inl rfl), by simp only [alg1Key_def, h1]; decide⟩
      · exact ⟨0, Or.inl rfl, by simp only [alg1Key_def, h0]; decide⟩
  have hle34 : ∀ y ∈ ({a₄} : Finset (ℕ ×ₗ ℤ ×ₗ ℕ)), a₃ ≤ y := by decide
  have hnot34 : a₃ ∉ ({a₄} : Finset (ℕ ×ₗ ℤ ×ₗ ℕ)) := by decide
  have hs3 : (insert a₃ ({a₄} : Finset (ℕ ×ₗ ℤ ×ₗ ℕ))).sort (· ≤ ·) = [a₃, a₄] := by
    rw [Finset.sort_insert (· ≤ ·) hle34 hnot34, Finset.sort_singleton]
  have hle2 : ∀ y ∈ insert a₃ ({a₄} : Finset (ℕ ×ₗ ℤ ×ₗ ℕ)), a₂ ≤ y := by decide
  have hnot2 : a₂ ∉ insert a₃ ({a₄} : Finset (ℕ ×ₗ ℤ ×ₗ ℕ)) := by decide
  have hs2 : (insert a₂ (insert a₃ ({a₄} : Finset (ℕ ×ₗ ℤ ×ₗ ℕ)))).sort (· ≤ ·) =
      [a₂, a₃, a₄] := by
    rw [Finset.sort_insert (· ≤ ·) hle2 hnot2, hs3]
  have hle1 : ∀ y ∈ insert a₂ (insert a₃ ({a₄} : Finset (ℕ ×ₗ ℤ ×ₗ ℕ))), a₁ ≤ y := by decide
  have hnot1 : a₁ ∉ insert a₂ (insert a₃ ({a₄} : Finset (ℕ ×ₗ ℤ ×ₗ ℕ))) := by decide
  have hsort : ({a₁, a₂, a₃, a₄} : Finset (ℕ ×ₗ ℤ ×ₗ ℕ)).sort (· ≤ ·) = [a₁, a₂, a₃, a₄] := by
    change (insert a₁ (insert a₂ (insert a₃ ({a₄} : Finset (ℕ ×ₗ ℤ ×ₗ ℕ))))).sort (· ≤ ·) = _
    rw [Finset.sort_insert (· ≤ ·) hle1 hnot1, hs2]
  clear h0 h1 h2 h3
  apply (List.map_injective_iff (f := Fin.val)).mpr Fin.val_injective
  have hmap :
      List.map Fin.val (alg1JobOrder example42Instance example42LPStar) =
        ((((fractionalJobs example42Instance example42LPStar).image
            (alg1Key example42Instance example42LPStar)).sort (· ≤ ·)).map
          fun p ↦ (ofLex (ofLex p).2).2) := by
    rw [alg1JobOrder_def, List.map_pmap]
    exact List.pmap_eq_map _
  rw [hmap, himg, hsort]
  decide

/-- **Section 4.2 Counterexample (`main.tex` lines 409–413)**: on `example42Instance` with
fractional LP optimum `example42LPStar` ($l_b = 182$):
- **Algorithm 1** builds schedule `(1, 4, 3, 3, 4, 2, 2, 1)` with TWCT $= 188 > 182$, proving that
  Algorithm 1 is a heuristic rather than an exact algorithm;
- **Algorithm 2** builds schedule `(1, 1, 3, 3, 2, 2, 4, 4)` with TWCT $= 182 = l_b$;
- **WSRPT** builds schedule `(1, 4, 4, 3, 3, 2, 2, 1)` with TWCT $= 182 = l_b$. -/
theorem example42_heuristics_comparison :
    (∀ t : Fin 8, algorithm1Schedule example42Instance example42LPStar t =
      some (![0, 3, 2, 2, 3, 1, 1, 0] t)) ∧
    noIdleTWCT example42Instance (mkSched8 ![0, 3, 2, 2, 3, 1, 1, 0]) = 188 ∧
    (∀ t : Fin 8, algorithm2Schedule example42Instance example42LPStar t =
      some (![0, 0, 2, 2, 1, 1, 3, 3] t)) ∧
    noIdleTWCT example42Instance (mkSched8 ![0, 0, 2, 2, 1, 1, 3, 3]) = 182 ∧
    (∀ t : Fin 8, wsrptSchedule example42Instance t =
      some (![0, 3, 3, 2, 2, 1, 1, 0] t)) ∧
    noIdleTWCT example42Instance (mkSched8 ![0, 3, 3, 2, 2, 1, 1, 0]) = 182 := by
  have hhor : example42Instance.horizon = 8 := by decide
  have hinit : scheduleIntegralJobs example42Instance example42LPStar = fun _ ↦ none := by
    funext t
    rw [scheduleIntegralJobs_def, example42_lp_feasible_and_value.2.2.1]
    simp
  have halg1_sched : ∀ t : Fin 8, algorithm1Schedule example42Instance example42LPStar t =
      some (![0, 3, 2, 2, 3, 1, 1, 0] t) := by
    have heq : algorithm1Schedule example42Instance example42LPStar =
        [2, 3, 1, 0].foldl (scheduleEarliestSlots example42Instance) (fun _ ↦ none) := by
      rw [algorithm1Schedule_def, example42_alg1JobOrder, hinit]
    intro t
    rw [heq]
    fin_cases t <;> decide
  have halg2_sched : ∀ t : Fin 8, algorithm2Schedule example42Instance example42LPStar t =
      some (![0, 0, 2, 2, 1, 1, 3, 3] t) := by
    let P42 : Fin example42Instance.horizon × Fin 4 → Bool := fun x ↦
      decide ((x.2.val = 0 ∧ (x.1.val = 1 ∨ x.1.val = 7)) ∨
        (x.2.val = 1 ∧ (x.1.val = 5 ∨ x.1.val = 7)) ∨
        (x.2.val = 2 ∧ (x.1.val = 3 ∨ x.1.val = 4)) ∨
        (x.2.val = 3 ∧ (x.1.val = 2 ∨ x.1.val = 6)))
    have hP42 : ∀ (j : Fin 4) (t : Fin example42Instance.horizon),
        0 < example42LPStar j
          ⟨example42Instance.p - 1, Nat.sub_lt example42Instance.hp Nat.one_pos⟩ t ↔
          P42 (t, j) = true := by
      intro j t
      rw [example42LPStar_lastPart_pos_iff]
      simp [P42]
    have hfrac : fractionalJobs example42Instance example42LPStar = {0, 1, 2, 3} := by
      rw [example42_lp_feasible_and_value.2.2.2]; decide
    have hcan1 : canCompleteBy example42Instance (fun _ ↦ none) 0 ⟨1, by decide⟩ := by
      rw [canCompleteBy_iff]; dsimp only [example42Instance]; decide
    have hstep1 :
        alg2PhaseA example42Instance example42LPStar 36 ((fun _ ↦ none), {0, 1, 2, 3}, ∅) =
        alg2PhaseA example42Instance example42LPStar 35
          (mkU8 ![some 0, some 0, none, none, none, none, none, none], {1, 2, 3}, ∅) := by
      rw [alg2PhaseA_step_of_bool P42 hP42 35 _ _ _ (⟨1, by decide⟩, 0) (by decide) (by decide)]
      rw [@ite_eq_left _ (Classical.propDecidable _) hcan1]
      congr 1
      refine Prod.ext (funext fun t ↦ ?_) (by decide)
      fin_cases t <;> simp only [mkU8] <;> decide
    have hcan2 : ¬ canCompleteBy example42Instance
        (mkU8 ![some 0, some 0, none, none, none, none, none, none]) 3 ⟨2, by decide⟩ := by
      rw [canCompleteBy_iff]; dsimp only [mkU8, example42Instance]; decide
    have hstep2 : alg2PhaseA example42Instance example42LPStar 35
          (mkU8 ![some 0, some 0, none, none, none, none, none, none], {1, 2, 3}, ∅) =
        alg2PhaseA example42Instance example42LPStar 34
          (mkU8 ![some 0, some 0, none, none, none, none, none, none], {1, 2, 3},
            {(⟨2, by decide⟩, 3)}) := by
      rw [alg2PhaseA_step_of_bool P42 hP42 34 _ _ _ (⟨2, by decide⟩, 3) (by decide) (by decide)]
      rw [@ite_eq_right _ (Classical.propDecidable _) hcan2]
      simp
    have hcan3 : canCompleteBy example42Instance
        (mkU8 ![some 0, some 0, none, none, none, none, none, none]) 2 ⟨3, by decide⟩ := by
      rw [canCompleteBy_iff]; dsimp only [mkU8, example42Instance]; decide
    have hstep3 : alg2PhaseA example42Instance example42LPStar 34
          (mkU8 ![some 0, some 0, none, none, none, none, none, none], {1, 2, 3},
            {(⟨2, by decide⟩, 3)}) =
        alg2PhaseA example42Instance example42LPStar 33
          (mkU8 ![some 0, some 0, some 2, some 2, none, none, none, none], {1, 3},
            {(⟨2, by decide⟩, 3)}) := by
      rw [alg2PhaseA_step_of_bool P42 hP42 33 _ _ _ (⟨3, by decide⟩, 2) (by decide) (by decide)]
      rw [@ite_eq_left _ (Classical.propDecidable _) hcan3]
      congr 1
      refine Prod.ext (funext fun t ↦ ?_) (by decide)
      fin_cases t <;> simp only [mkU8] <;> decide
    have hcan4 : canCompleteBy example42Instance
        (mkU8 ![some 0, some 0, some 2, some 2, none, none, none, none]) 1 ⟨5, by decide⟩ := by
      rw [canCompleteBy_iff]; dsimp only [mkU8, example42Instance]; decide
    have hstep4 : alg2PhaseA example42Instance example42LPStar 33
          (mkU8 ![some 0, some 0, some 2, some 2, none, none, none, none], {1, 3},
            {(⟨2, by decide⟩, 3)}) =
        alg2PhaseA example42Instance example42LPStar 32
          (mkU8 ![some 0, some 0, some 2, some 2, some 1, some 1, none, none], {3},
            {(⟨2, by decide⟩, 3)}) := by
      rw [alg2PhaseA_step_of_bool P42 hP42 32 _ _ _ (⟨5, by decide⟩, 1) (by decide) (by decide)]
      rw [@ite_eq_left _ (Classical.propDecidable _) hcan4]
      congr 1
      refine Prod.ext (funext fun t ↦ ?_) (by decide)
      fin_cases t <;> simp only [mkU8] <;> decide
    have hcan5 : ¬ canCompleteBy example42Instance
        (mkU8 ![some 0, some 0, some 2, some 2, some 1, some 1, none, none]) 3 ⟨6, by decide⟩ := by
      rw [canCompleteBy_iff]; dsimp only [mkU8, example42Instance]; decide
    have hstep5 : alg2PhaseA example42Instance example42LPStar 32
          (mkU8 ![some 0, some 0, some 2, some 2, some 1, some 1, none, none], {3},
            {(⟨2, by decide⟩, 3)}) =
        alg2PhaseA example42Instance example42LPStar 31
          (mkU8 ![some 0, some 0, some 2, some 2, some 1, some 1, none, none], {3},
            {(⟨6, by decide⟩, 3), (⟨2, by decide⟩, 3)}) := by
      rw [alg2PhaseA_step_of_bool P42 hP42 31 _ _ _ (⟨6, by decide⟩, 3) (by decide) (by decide)]
      rw [@ite_eq_right _ (Classical.propDecidable _) hcan5]
    have hresA : alg2PhaseA example42Instance example42LPStar 36 ((fun _ ↦ none), {0, 1, 2, 3}, ∅) =
        (mkU8 ![some 0, some 0, some 2, some 2, some 1, some 1, none, none], {3}) := by
      rw [hstep1, hstep2, hstep3, hstep4, hstep5, alg2PhaseA_done_of_bool P42 hP42 31 _ (by decide)]
    have heq : algorithm2Schedule example42Instance example42LPStar =
        mkU8 ![some 0, some 0, some 2, some 2, some 1, some 1, some 3, some 3] := by
      rw [algorithm2Schedule_def, hinit, hfrac]
      change alg2PhaseB example42Instance example42LPStar 4
          (alg2PhaseA example42Instance example42LPStar 36 ((fun _ ↦ none), {0, 1, 2, 3}, ∅)) = _
      rw [hresA, alg2PhaseB_singleton, alg2PhaseB_empty]
      funext t
      fin_cases t <;> simp only [mkU8] <;> decide
    intro t
    rw [heq]
    fin_cases t <;> decide
  have hwsrpt_sched : ∀ t : Fin 8, wsrptSchedule example42Instance t =
      some (![0, 3, 3, 2, 2, 1, 1, 0] t) := by
    intro t
    fin_cases t <;> decide
  have htwct1 : noIdleTWCT example42Instance (mkSched8 ![0, 3, 2, 2, 3, 1, 1, 0]) = 188 := by
    rw [noIdleTWCT_def, Fin.sum_univ_four]
    simp only [noIdleCompletionSlot_def, PreemptiveScheduling.unitCompletionSlot_def,
      example42Instance, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [ofNoIdleMap_fin8 hhor, filterMap_some_dec_eq, filterMap_some_dec_eq,
      filterMap_some_dec_eq, filterMap_some_dec_eq]
    have e0 : mkSched8 ![0, 3, 2, 2, 3, 1, 1, 0] ⟨0, by decide⟩ = 0 := by decide
    have e1 : mkSched8 ![0, 3, 2, 2, 3, 1, 1, 0] ⟨1, by decide⟩ = 3 := by decide
    have e2 : mkSched8 ![0, 3, 2, 2, 3, 1, 1, 0] ⟨2, by decide⟩ = 2 := by decide
    have e3 : mkSched8 ![0, 3, 2, 2, 3, 1, 1, 0] ⟨3, by decide⟩ = 2 := by decide
    have e4 : mkSched8 ![0, 3, 2, 2, 3, 1, 1, 0] ⟨4, by decide⟩ = 3 := by decide
    have e5 : mkSched8 ![0, 3, 2, 2, 3, 1, 1, 0] ⟨5, by decide⟩ = 1 := by decide
    have e6 : mkSched8 ![0, 3, 2, 2, 3, 1, 1, 0] ⟨6, by decide⟩ = 1 := by decide
    have e7 : mkSched8 ![0, 3, 2, 2, 3, 1, 1, 0] ⟨7, by decide⟩ = 0 := by decide
    rw [e0, e1, e2, e3, e4, e5, e6, e7]
    decide
  have htwct2 : noIdleTWCT example42Instance (mkSched8 ![0, 0, 2, 2, 1, 1, 3, 3]) = 182 := by
    rw [noIdleTWCT_def, Fin.sum_univ_four]
    simp only [noIdleCompletionSlot_def, PreemptiveScheduling.unitCompletionSlot_def,
      example42Instance, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [ofNoIdleMap_fin8 hhor, filterMap_some_dec_eq, filterMap_some_dec_eq,
      filterMap_some_dec_eq, filterMap_some_dec_eq]
    have e0 : mkSched8 ![0, 0, 2, 2, 1, 1, 3, 3] ⟨0, by decide⟩ = 0 := by decide
    have e1 : mkSched8 ![0, 0, 2, 2, 1, 1, 3, 3] ⟨1, by decide⟩ = 0 := by decide
    have e2 : mkSched8 ![0, 0, 2, 2, 1, 1, 3, 3] ⟨2, by decide⟩ = 2 := by decide
    have e3 : mkSched8 ![0, 0, 2, 2, 1, 1, 3, 3] ⟨3, by decide⟩ = 2 := by decide
    have e4 : mkSched8 ![0, 0, 2, 2, 1, 1, 3, 3] ⟨4, by decide⟩ = 1 := by decide
    have e5 : mkSched8 ![0, 0, 2, 2, 1, 1, 3, 3] ⟨5, by decide⟩ = 1 := by decide
    have e6 : mkSched8 ![0, 0, 2, 2, 1, 1, 3, 3] ⟨6, by decide⟩ = 3 := by decide
    have e7 : mkSched8 ![0, 0, 2, 2, 1, 1, 3, 3] ⟨7, by decide⟩ = 3 := by decide
    rw [e0, e1, e2, e3, e4, e5, e6, e7]
    decide
  have htwct3 : noIdleTWCT example42Instance (mkSched8 ![0, 3, 3, 2, 2, 1, 1, 0]) = 182 := by
    rw [noIdleTWCT_def, Fin.sum_univ_four]
    simp only [noIdleCompletionSlot_def, PreemptiveScheduling.unitCompletionSlot_def,
      example42Instance, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [ofNoIdleMap_fin8 hhor, filterMap_some_dec_eq, filterMap_some_dec_eq,
      filterMap_some_dec_eq, filterMap_some_dec_eq]
    have e0 : mkSched8 ![0, 3, 3, 2, 2, 1, 1, 0] ⟨0, by decide⟩ = 0 := by decide
    have e1 : mkSched8 ![0, 3, 3, 2, 2, 1, 1, 0] ⟨1, by decide⟩ = 3 := by decide
    have e2 : mkSched8 ![0, 3, 3, 2, 2, 1, 1, 0] ⟨2, by decide⟩ = 3 := by decide
    have e3 : mkSched8 ![0, 3, 3, 2, 2, 1, 1, 0] ⟨3, by decide⟩ = 2 := by decide
    have e4 : mkSched8 ![0, 3, 3, 2, 2, 1, 1, 0] ⟨4, by decide⟩ = 2 := by decide
    have e5 : mkSched8 ![0, 3, 3, 2, 2, 1, 1, 0] ⟨5, by decide⟩ = 1 := by decide
    have e6 : mkSched8 ![0, 3, 3, 2, 2, 1, 1, 0] ⟨6, by decide⟩ = 1 := by decide
    have e7 : mkSched8 ![0, 3, 3, 2, 2, 1, 1, 0] ⟨7, by decide⟩ = 0 := by decide
    rw [e0, e1, e2, e3, e4, e5, e6, e7]
    decide
  exact ⟨halg1_sched, htwct1, halg2_sched, htwct2, hwsrpt_sched, htwct3⟩

/-! ### Part 3: Formalization Note Counterexamples & Section 6.3 Maintenance Witness -/

/-- **Counterexample to `main.tex` line 293 ($r_j + p \le t$ off-by-one)**: on `table1Instance`
($n = 2, p = 3, r_1 = 1$), job 1's final part ($k = 3$ in 1-indexed notation) is valid at slot
$t = 3$ (`IsValidPartSlot table1Instance 0 2 ⟨2, _⟩` with weight $w_{1,3,3} = 3$ in Table 1),
whereas the unshifted inequality $r_1 + p \le t$ ($1 + 3 \le 3$) is false. -/
theorem table1_line293_counterexample :
    IsValidPartSlot table1Instance 0 2 ⟨2, by decide⟩ ∧
    blpWeight table1Instance 0 2 ⟨2, by decide⟩ = (3 : ℝ) ∧
    ¬ (table1Instance.r 0 + table1Instance.p ≤ 3) := by
  refine ⟨by decide, ?_, by decide⟩
  rw [blpWeight_def, ite_eq_left_iff.mpr fun h ↦ absurd (by decide) h]
  norm_num [table1Instance]

/-- **Counterexample to `main.tex` line 332 ($np - k + 1$ upper bound)**: on `table1Instance`
($n = 2, p = 3, T = 6$), `main.tex:332`'s literal upper bound $T - k + 1$ allows 1-indexed part
$k = 1$ at $t = 6$ (forbidden by `IsValidPartSlot`, Table 1 cell $(1.1, 6) = \infty$) and forbids
1-indexed part $k = 3$ at $t = 5$ (allowed by `IsValidPartSlot`, Table 1 cell $(2.3, 5) = 15$). -/
theorem errata1_np_sub_k_plus_1_counterexample :
    (6 ≤ table1Instance.horizon - 1 + 1 ∧
      ¬ IsValidPartSlot table1Instance 0 0 ⟨5, by decide⟩) ∧
    (¬ (5 ≤ table1Instance.horizon - 3 + 1) ∧
      IsValidPartSlot table1Instance 1 2 ⟨4, by decide⟩) := by
  decide

/-- Instance with forced idle time ($n = 2, p = 2, r = (1, 10), w = (1, 1), T = 4$) demonstrating
why idle-boundary decomposition (`main.tex:124–128`) and `NoForcedIdle` are required before
restricting to $[1, np]$. -/
abbrev forcedIdleExample : EqualLengthInstance where
  n := 2
  p := 2
  hn := by norm_num
  hp := by norm_num
  r := ![1, 10]
  hr := by intro j; fin_cases j <;> norm_num
  w := ![1, 1]

/-- **Witness for `NoForcedIdle` Precondition (`main.tex:124–128, 471`)**: `forcedIdleExample`
violates `NoForcedIdle` and admits no `BLPFeasible` solution on $[1, np] = [1, 4]$. -/
theorem errata2_noForcedIdle_counterexample :
    ¬ NoForcedIdle forcedIdleExample ∧
    ∀ x, ¬ BLPFeasible forcedIdleExample x := by
  refine ⟨?_, ?_⟩
  · intro hNFI
    have h4 := hNFI 4 (by decide)
    have hcard : (Finset.univ.filter fun j : Fin forcedIdleExample.n ↦
        forcedIdleExample.r j ≤ 4).card * forcedIdleExample.p = 2 := by decide
    omega
  · intro x hx
    have hsum := hx.1.1 ⟨1, by decide⟩ ⟨0, by decide⟩
    dsimp only at hsum
    have hsum_nat : ∑ t : Fin forcedIdleExample.horizon, x ⟨1, by decide⟩ ⟨0, by decide⟩ t = 1 := by
      exact_mod_cast hsum
    obtain ⟨t, _, ht_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega :
      ∑ t : Fin forcedIdleExample.horizon, x ⟨1, by decide⟩ ⟨0, by decide⟩ t ≠ 0)
    have hval : IsValidPartSlot forcedIdleExample ⟨1, by decide⟩ ⟨0, by decide⟩ t :=
      hx.1.2.2.2.2 ⟨1, by decide⟩ ⟨0, by decide⟩ t
        (Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht_ne))
    fin_cases t <;> exact absurd hval (by decide)

/-- Worked instance for Section 6.3 unavailability/maintenance compression ($n = 2, p = 1$,
release times $r = (2, 2)$, weights $w = (3, 5)$) where wall-clock slot $1$ is unavailable and
the two available slots are mapped via `![2, 3]`. -/
abbrev maintExampleInst : EqualLengthInstance where
  n := 2
  p := 1
  hn := by norm_num
  hp := by norm_num
  r := ![2, 2]
  hr := by intro j; fin_cases j <;> norm_num
  w := ![3, 5]

/-- **Witness for Section 6.3 Maintenance / Unavailability Correspondence (`main.tex:507–508`)**:
omitting unavailable wall-clock slot $1$ (`availMap = ![2, 3]`) yields a feasible compressed BLP
solution for schedule `![0, 1]` whose exact wall-clock TWCT is $3 \cdot 2 + 5 \cdot 3 = 21$. -/
theorem maint_compressed_example :
    let availMap : Fin maintExampleInst.horizon → ℕ := ![2, 3]
    have hcov : ∀ j : Fin maintExampleInst.n, ∃ u : Fin maintExampleInst.horizon,
        maintExampleInst.r j ≤ availMap u := by
      intro j; fin_cases j <;> exact ⟨⟨0, by decide⟩, by decide⟩
    let cInst := compressedInstance maintExampleInst availMap hcov
    let f : Fin maintExampleInst.horizon → Fin maintExampleInst.n := ![0, 1]
    IsWallClockAvailableSchedule maintExampleInst availMap f ∧
    BLPFeasible cInst (scheduleToBLP cInst f) ∧
    wallClockTWCT maintExampleInst availMap f = 21 := by
  intro availMap hcov cInst f
  have hmono : StrictMono availMap := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · exact absurd hab (by decide)
    · decide
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
  have hfeas : IsWallClockAvailableSchedule maintExampleInst availMap f := by
    refine ⟨?_, ?_, ?_⟩
    · intro j; fin_cases j <;> decide
    · intro u; fin_cases u <;> decide
    · intro j u₁ u₂ hlt
      fin_cases u₁ <;> fin_cases u₂ <;> simp_all [f]
  obtain ⟨hf_blp, hobj⟩ := (wallClock_blp_exact_correspondence hmono hcov).1 f hfeas
  refine ⟨hfeas, hf_blp, ?_⟩
  have hcomp0 : noIdleCompletionSlot f ⟨0, by decide⟩ = 1 := by
    refine noIdleCompletionSlot_eq_of_isGreatest (t := ⟨0, by decide⟩) (by decide) fun t' ht' ↦ ?_
    fin_cases t'
    · exact le_rfl
    · exfalso; revert ht'; decide
  have hcomp1 : noIdleCompletionSlot f ⟨1, by decide⟩ = 2 := by
    refine noIdleCompletionSlot_eq_of_isGreatest (t := ⟨1, by decide⟩) (by decide) fun t' ht' ↦ ?_
    fin_cases t' <;> decide
  rw [wallClockTWCT_def, separableScheduleCost_def, Fin.sum_univ_two]
  change (if h : 0 < noIdleCompletionSlot f ⟨0, by decide⟩ ∧
      noIdleCompletionSlot f ⟨0, by decide⟩ - 1 < maintExampleInst.horizon then
      (maintExampleInst.w ⟨0, by decide⟩ : ℝ) *
        (availMap ⟨noIdleCompletionSlot f ⟨0, by decide⟩ - 1, h.2⟩ : ℝ) else 0) +
    (if h : 0 < noIdleCompletionSlot f ⟨1, by decide⟩ ∧
      noIdleCompletionSlot f ⟨1, by decide⟩ - 1 < maintExampleInst.horizon then
      (maintExampleInst.w ⟨1, by decide⟩ : ℝ) *
        (availMap ⟨noIdleCompletionSlot f ⟨1, by decide⟩ - 1, h.2⟩ : ℝ) else 0) = 21
  rw [hcomp0, hcomp1]
  have hw0 : maintExampleInst.w ⟨0, by decide⟩ = 3 := by decide
  have hw1 : maintExampleInst.w ⟨1, by decide⟩ = 5 := by decide
  have ha0 : availMap ⟨1 - 1, by decide⟩ = 2 := by decide
  have ha1 : availMap ⟨2 - 1, by decide⟩ = 3 := by decide
  rw [dite_eq_left (by decide), dite_eq_left (by decide), hw0, hw1, ha0, ha1]
  norm_num

/-! ### Part 4: Minimum-Preemption BnB Tie-Breaking and Heuristic Normalization Witnesses -/

private lemma ofNoIdleMap_fin4 {α : Type*} {n : ℕ} (hn : n = 4) (f : Fin n → α) :
    PreemptiveScheduling.ofNoIdleMap f =
      [some (f ⟨0, by omega⟩), some (f ⟨1, by omega⟩), some (f ⟨2, by omega⟩),
       some (f ⟨3, by omega⟩)] := by
  subst hn
  refine List.ext_getElem (by simp [PreemptiveScheduling.ofNoIdleMap_length]) fun i hi _ ↦ ?_
  rw [PreemptiveScheduling.ofNoIdleMap_length] at hi
  rw [PreemptiveScheduling.ofNoIdleMap_getElem f hi]
  interval_cases i <;> rfl

/-- Tied-optimum 2-job $p = 2$ instance ($r = (1, 2)$, $w = (1, 2)$, $T = 4$) where both
`![0, 0, 1, 1]` (`0` preemptions) and `wsrptSchedule tieInst = ![0, 1, 1, 0]` (`1` preemption)
achieve the global minimum BLP objective `10`. -/
abbrev tieInst : EqualLengthInstance where
  n := 2
  p := 2
  hn := by norm_num
  hp := by norm_num
  r := ![1, 2]
  hr := by intro j; fin_cases j <;> norm_num
  w := ![1, 2]

/-- **Witness for Minimum-Preemption BnB Tie-Breaking (`main.tex` line 491)**:
on `tieInst`, `fA = ![0, 0, 1, 1]` (`0` preemptions) and `fB = ![0, 1, 1, 0]` (`1` preemption,
matching `wsrptSchedule tieInst`) both achieve the global BLP minimum objective `10`. Nevertheless,
`bnbSolve tieInst` does not prune at `10` with `1` preemption and returns an optimal `BLPFeasible`
solution with objective `10` and `schedulePreemptionCount = 0`. -/
theorem tieInst_bnb_tiebreak_example :
    let fA : Fin tieInst.horizon → Fin tieInst.n := ![0, 0, 1, 1]
    let fB : Fin tieInst.horizon → Fin tieInst.n := ![0, 1, 1, 0]
    let xA := scheduleToBLP tieInst fA
    let xB := scheduleToBLP tieInst fB
    BLPFeasible tieInst xA ∧
    blpObjective tieInst xA = 10 ∧
    schedulePreemptionCount tieInst xA = 0 ∧
    BLPFeasible tieInst xB ∧
    blpObjective tieInst xB = 10 ∧
    schedulePreemptionCount tieInst xB = 1 ∧
    (∀ t : Fin 4, wsrptSchedule tieInst t = some (fB t)) ∧
    (∀ x, BLPFeasible tieInst x → 10 ≤ blpObjective tieInst x) ∧
    ∃ xOpt, bnbSolve tieInst = some xOpt ∧ BLPFeasible tieInst xOpt ∧
      blpObjective tieInst xOpt = 10 ∧ schedulePreemptionCount tieInst xOpt = 0 := by
  intro fA fB xA xB
  have hhor : tieInst.horizon = 4 := rfl
  have hgapA : ∀ (j : Fin 2) (t₁ t₂ : Fin 4), t₁ < t₂ →
      (![0, 0, 1, 1] : Fin 4 → Fin 2) t₁ = j → (![0, 0, 1, 1] : Fin 4 → Fin 2) t₂ = j →
      (∀ t : Fin 4, t₁ < t → t < t₂ → (![0, 0, 1, 1] : Fin 4 → Fin 2) t ≠ j) →
      2 ∣ t₂.val - t₁.val - 1 := by decide
  have hgapB : ∀ (j : Fin 2) (t₁ t₂ : Fin 4), t₁ < t₂ →
      (![0, 1, 1, 0] : Fin 4 → Fin 2) t₁ = j → (![0, 1, 1, 0] : Fin 4 → Fin 2) t₂ = j →
      (∀ t : Fin 4, t₁ < t → t < t₂ → (![0, 1, 1, 0] : Fin 4 → Fin 2) t ≠ j) →
      2 ∣ t₂.val - t₁.val - 1 := by decide
  have hstructA : IsStructuredEqualLengthSchedule tieInst fA :=
    ⟨fun j ↦ by fin_cases j <;> decide, fun t ↦ by fin_cases t <;> decide, hgapA⟩
  have hstructB : IsStructuredEqualLengthSchedule tieInst fB :=
    ⟨fun j ↦ by fin_cases j <;> decide, fun t ↦ by fin_cases t <;> decide, hgapB⟩
  have hfeasA : BLPFeasible tieInst xA := scheduleToBLP_feasible hstructA
  have hfeasB : BLPFeasible tieInst xB := scheduleToBLP_feasible hstructB
  have hobjA : blpObjective tieInst xA = 10 := by
    rw [show xA = scheduleToBLP tieInst fA from rfl, scheduleToBLP_objective hstructA,
      noIdleTWCT_def, Fin.sum_univ_two]
    simp only [noIdleCompletionSlot_def, PreemptiveScheduling.unitCompletionSlot_def,
      tieInst, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [ofNoIdleMap_fin4 hhor, filterMap_some_dec_eq, filterMap_some_dec_eq]
    have e0 : fA ⟨0, by decide⟩ = 0 := by decide
    have e1 : fA ⟨1, by decide⟩ = 0 := by decide
    have e2 : fA ⟨2, by decide⟩ = 1 := by decide
    have e3 : fA ⟨3, by decide⟩ = 1 := by decide
    rw [e0, e1, e2, e3]
    decide
  have hobjB : blpObjective tieInst xB = 10 := by
    rw [show xB = scheduleToBLP tieInst fB from rfl, scheduleToBLP_objective hstructB,
      noIdleTWCT_def, Fin.sum_univ_two]
    simp only [noIdleCompletionSlot_def, PreemptiveScheduling.unitCompletionSlot_def,
      tieInst, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [ofNoIdleMap_fin4 hhor, filterMap_some_dec_eq, filterMap_some_dec_eq]
    have e0 : fB ⟨0, by decide⟩ = 0 := by decide
    have e1 : fB ⟨1, by decide⟩ = 1 := by decide
    have e2 : fB ⟨2, by decide⟩ = 1 := by decide
    have e3 : fB ⟨3, by decide⟩ = 0 := by decide
    rw [e0, e1, e2, e3]
    decide
  have hpmtnA : schedulePreemptionCount tieInst xA = 0 := by
    rw [schedulePreemptionCount_def, show xA = scheduleToBLP tieInst fA from rfl,
      blpToSchedule_scheduleToBLP hstructA, preemptionCount_def]
    decide
  have hpmtnB : schedulePreemptionCount tieInst xB = 1 := by
    rw [schedulePreemptionCount_def, show xB = scheduleToBLP tieInst fB from rfl,
      blpToSchedule_scheduleToBLP hstructB, preemptionCount_def]
    decide
  have hwsrpt : ∀ t : Fin 4, wsrptSchedule tieInst t = some (fB t) := fun t ↦ by
    fin_cases t <;> decide
  have hlb : ∀ x, BLPFeasible tieInst x → 10 ≤ blpObjective tieInst x := by
    intro x hx
    have hstruct := blpToSchedule_structured hx
    have hobj := blpToSchedule_objective hx
    rw [lpObjective_cast_eq_blpObjective] at hobj
    have hobj_nat : blpObjective tieInst x = noIdleTWCT tieInst (blpToSchedule tieInst x) := by
      exact_mod_cast hobj.symm
    rw [hobj_nat, noIdleTWCT_def, Fin.sum_univ_two]
    set g := blpToSchedule tieInst x
    have hn2 : tieInst.n = 2 := rfl
    have hp2 : tieInst.p = 2 := rfl
    have hw0 : tieInst.w 0 = 1 := rfl
    have hw1 : tieInst.w 1 = 2 := rfl
    rw [hw0, hw1, one_mul]
    have hg0 : g ⟨0, by decide⟩ = 0 := by
      have hrel0 := hstruct.2.1 ⟨0, by decide⟩
      cases hval : (g ⟨0, by decide⟩).val with
      | zero => exact Fin.ext hval
      | succ k =>
        have hklt : (g ⟨0, by decide⟩).val < 2 := hn2 ▸ (g ⟨0, by decide⟩).isLt
        have hk1 : g ⟨0, by decide⟩ = 1 :=
          Fin.ext (by change (1 : Fin tieInst.n).val = 1 at *; omega)
        rw [hk1] at hrel0
        have hr1 : tieInst.r 1 = 2 := rfl
        have h0v : (⟨0, by decide⟩ : Fin tieInst.horizon).val = 0 := rfl
        omega
    have hc0 : 2 ≤ noIdleCompletionSlot g 0 := by
      by_contra hlt
      have hsub : (Finset.univ.filter fun t : Fin tieInst.horizon ↦ g t = 0) ⊆
          ({⟨0, by decide⟩} : Finset (Fin tieInst.horizon)) := by
        intro t ht
        have hle := le_noIdleCompletionSlot_of_eq (Finset.mem_filter.mp ht).2
        rw [Finset.mem_singleton, Fin.ext_iff]
        change t.val = 0
        omega
      have hc := Finset.card_le_card hsub
      rw [hstruct.1 0, Finset.card_singleton] at hc
      omega
    have hc1 : 3 ≤ noIdleCompletionSlot g 1 := by
      by_contra hlt
      have hsub : (Finset.univ.filter fun t : Fin tieInst.horizon ↦ g t = 1) ⊆
          ({⟨1, by decide⟩} : Finset (Fin tieInst.horizon)) := by
        intro t ht
        have hgt := (Finset.mem_filter.mp ht).2
        have hle := le_noIdleCompletionSlot_of_eq hgt
        have hne0 : t.val ≠ 0 := fun hz ↦ by
          have ht0 : t = ⟨0, by decide⟩ := Fin.ext hz
          exact absurd (hg0.symm.trans (ht0 ▸ hgt)) (by decide)
        rw [Finset.mem_singleton, Fin.ext_iff]
        change t.val = 1
        omega
      have hc := Finset.card_le_card hsub
      rw [hstruct.1 1, Finset.card_singleton] at hc
      omega
    cases hval3 : (g ⟨3, by decide⟩).val with
    | zero =>
      have hg3 : g ⟨3, by decide⟩ = 0 := Fin.ext hval3
      have hc0_4 : 4 ≤ noIdleCompletionSlot g 0 := le_noIdleCompletionSlot_of_eq hg3
      omega
    | succ k =>
      have hklt : (g ⟨3, by decide⟩).val < 2 := hn2 ▸ (g ⟨3, by decide⟩).isLt
      have hg3 : g ⟨3, by decide⟩ = 1 :=
        Fin.ext (by change (1 : Fin tieInst.n).val = 1 at *; omega)
      have hc1_4 : 4 ≤ noIdleCompletionSlot g 1 := le_noIdleCompletionSlot_of_eq hg3
      omega
  obtain ⟨xOpt, hsolve, hle_obj, hle_pmtn⟩ := (bnbSolve_exact tieInst).2 xA hfeasA
  have hfeasOpt := (bnbSolve_exact tieInst).1 xOpt hsolve
  have hge := hlb xOpt hfeasOpt
  rw [hobjA] at hle_obj
  have heq : blpObjective tieInst xOpt = 10 := le_antisymm hle_obj hge
  have hpmtn_opt : schedulePreemptionCount tieInst xOpt = 0 := by
    have h0 := hle_pmtn (heq.trans hobjA.symm)
    rw [hpmtnA] at h0
    omega
  exact ⟨hfeasA, hobjA, hpmtnA, hfeasB, hobjB, hpmtnB, hwsrpt, hlb,
    xOpt, hsolve, hfeasOpt, heq, hpmtn_opt⟩

/-- 3-job $p = 2$ instance (`r = (1, 1, 1)`, `w = (0, 0, 0)`, `T = 6`) demonstrating that when
`integralJobs` fixes slots leaving non-`p`-multiple gaps, both `algorithm1Schedule` and
`algorithm2Schedule` output `![1, 0, 1, 2, 0, 2]` (violating Corollary 2.2 gap divisibility)
while `normalizeStructuredSchedule` repairs it into a `BLPFeasible` structured schedule. -/
abbrev ceInst : EqualLengthInstance where
  n := 3
  p := 2
  hn := by norm_num
  hp := by norm_num
  r := ![1, 1, 1]
  hr := by intro j; fin_cases j <;> norm_num
  w := ![0, 0, 0]

/-- Scaled integer table ($2 x^\star$) for `ceXStar` enabling fast `decide` checks. -/
private def ceXStar2 (j k t : ℕ) : ℕ :=
  if j = 0 ∧ ((k = 0 ∧ t = 1) ∨ (k = 1 ∧ t = 4)) then 2
  else if (j = 1 ∨ j = 2) ∧ ((k = 0 ∧ (t = 0 ∨ t = 2)) ∨ (k = 1 ∧ (t = 3 ∨ t = 5))) then 1
  else 0

/-- LP-optimal mixed integral/fractional solution on `ceInst` where job `0` is integral at
slots `{1, 4}` and jobs `1, 2` split equally across `{0, 2}` and `{3, 5}`. -/
noncomputable abbrev ceXStar
    (j : Fin ceInst.n) (k : Fin ceInst.p) (t : Fin ceInst.horizon) : ℝ :=
  if j.val = 0 ∧ ((k.val = 0 ∧ t.val = 1) ∨ (k.val = 1 ∧ t.val = 4)) then 1
  else if (j.val = 1 ∨ j.val = 2) ∧
      ((k.val = 0 ∧ (t.val = 0 ∨ t.val = 2)) ∨ (k.val = 1 ∧ (t.val = 3 ∨ t.val = 5))) then
    1 / 2
  else 0

private lemma ceXStar_eq_half (j : Fin ceInst.n) (k : Fin ceInst.p)
    (t : Fin ceInst.horizon) :
    ceXStar j k t = (ceXStar2 j.val k.val t.val : ℝ) / 2 := by
  dsimp only [ceXStar, ceXStar2]
  split_ifs <;> norm_num

/-- Embed a 6-slot partial schedule into `Fin ceInst.horizon → Option (Fin 3)`. -/
private abbrev mkU6 (v : Fin 6 → Option (Fin 3)) (t : Fin ceInst.horizon) : Option (Fin 3) :=
  v ⟨t.val, t.isLt⟩

/-- **Witness for Algorithm 1/2 Non-Structured Output & Corollary 2.2 Normalization**:
on `(ceInst, ceXStar)` (LP-feasible under `NoForcedIdle ceInst`), both `algorithm1Schedule` and
`algorithm2Schedule` return `fCE = ![1, 0, 1, 2, 0, 2]`, which fails Corollary 2.2 gap
divisibility (`2 ∤ (2 - 0 - 1)` for job `1`), whereas `normalizeStructuredSchedule ceInst fCE`
produces a genuine `IsStructuredEqualLengthSchedule` encoding to a `BLPFeasible` vector. -/
theorem ceInst_alg_normalization_example :
    let fCE : Fin ceInst.horizon → Fin ceInst.n := ![1, 0, 1, 2, 0, 2]
    NoForcedIdle ceInst ∧
    LPFeasible ceInst ceXStar ∧
    (∀ t : Fin 6, algorithm1Schedule ceInst ceXStar t = some (fCE t)) ∧
    (∀ t : Fin 6, algorithm2Schedule ceInst ceXStar t = some (fCE t)) ∧
    ¬ IsStructuredEqualLengthSchedule ceInst fCE ∧
    IsStructuredEqualLengthSchedule ceInst (normalizeStructuredSchedule ceInst fCE) ∧
    BLPFeasible ceInst (scheduleToBLP ceInst (normalizeStructuredSchedule ceInst fCE)) := by
  classical
  intro fCE
  have hnfi : NoForcedIdle ceInst := by
    intro t₀ ht₀
    change t₀ ≤ 6 at ht₀
    interval_cases t₀ <;> decide
  have hsum_jkt : ∀ (j : Fin ceInst.n) (k : Fin ceInst.p),
      ∑ t : Fin ceInst.horizon, ceXStar2 j.val k.val t.val = 2 := by
    decide
  have hsum_t : ∀ t : Fin ceInst.horizon,
      ∑ j : Fin ceInst.n, ∑ k : Fin ceInst.p, ceXStar2 j.val k.val t.val = 2 := by
    decide
  have hpref_nat : ∀ (j : Fin ceInst.n) (k : Fin ceInst.p) (hk : k.val + 1 < ceInst.p)
      (a : Fin ceInst.n) (b : Fin ceInst.p),
      ∑ t ∈ tSubset ceInst a b,
          (if _ : t.val + 1 < ceInst.horizon then ceXStar2 j.val (k.val + 1) (t.val + 1) else 0) ≤
        ∑ t ∈ tSubset ceInst a b, ceXStar2 j.val k.val t.val := by
    decide
  have hvalid_nat : ∀ (j : Fin ceInst.n) (k : Fin ceInst.p) (t : Fin ceInst.horizon),
      0 < ceXStar2 j.val k.val t.val → IsValidPartSlot ceInst j k t := by
    decide
  have hlp : LPFeasible ceInst ceXStar :=
    lpFeasible_of_half_nat ceXStar2 ceXStar_eq_half hsum_jkt hsum_t hpref_nat hvalid_nat
  have hint : integralJobs ceInst ceXStar = {0} := by
    ext j
    simp only [integralJobs_def, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    fin_cases j
    · refine ⟨fun _ ↦ rfl, fun _ k t ↦ ?_⟩
      fin_cases k <;> fin_cases t <;> dsimp only [ceXStar] <;> norm_num
    · constructor
      · intro h
        have h00 := h 0 ⟨0, by decide⟩
        dsimp only [ceXStar] at h00
        norm_num at h00
      · intro h; cases h
    · constructor
      · intro h
        have h00 := h 0 ⟨0, by decide⟩
        dsimp only [ceXStar] at h00
        norm_num at h00
      · intro h; cases h
  have hfrac : fractionalJobs ceInst ceXStar = {1, 2} := by
    rw [fractionalJobs_def, hint]; decide
  let uInit : Fin ceInst.horizon → Option (Fin 3) :=
    mkU6 ![none, some 0, none, none, some 0, none]
  have hinit : scheduleIntegralJobs ceInst ceXStar = uInit := by
    funext t
    by_cases h14 : t.val = 1 ∨ t.val = 4
    · have hsome : scheduleIntegralJobs ceInst ceXStar t = some 0 := by
        refine (scheduleIntegralJobs_eq_some_iff hlp t 0).mpr ⟨by simp [hint], ?_⟩
        rcases h14 with ht | ht
        · refine ⟨0, ?_⟩; dsimp only [ceXStar]; simp [ht]
        · refine ⟨1, ?_⟩; dsimp only [ceXStar]; simp [ht]
      rw [hsome]
      rcases h14 with ht | ht <;> fin_cases t <;> simp at ht ⊢ <;> rfl
    · have hnone : scheduleIntegralJobs ceInst ceXStar t = none := by
        cases h : scheduleIntegralJobs ceInst ceXStar t with
        | none => rfl
        | some j =>
          exfalso
          obtain ⟨hj, k, hk⟩ := (scheduleIntegralJobs_eq_some_iff hlp t j).mp h
          rw [hint, Finset.mem_singleton] at hj
          subst hj
          fin_cases t
          · fin_cases k <;> dsimp only [ceXStar] at hk <;> norm_num at hk
          · exact absurd (Or.inl rfl) h14
          · fin_cases k <;> dsimp only [ceXStar] at hk <;> norm_num at hk
          · fin_cases k <;> dsimp only [ceXStar] at hk <;> norm_num at hk
          · exact absurd (Or.inr rfl) h14
          · fin_cases k <;> dsimp only [ceXStar] at hk <;> norm_num at hk
      rw [hnone]
      fin_cases t <;> simp at h14 ⊢ <;> rfl
  have hlast_pos : ∀ (j : Fin 3) (t : Fin ceInst.horizon),
      0 < ceXStar j ⟨ceInst.p - 1, Nat.sub_lt ceInst.hp Nat.one_pos⟩ t ↔
        (j.val = 0 ∧ t.val = 4) ∨ ((j.val = 1 ∨ j.val = 2) ∧ (t.val = 3 ∨ t.val = 5)) := by
    intro j t
    fin_cases j <;> fin_cases t <;> dsimp only [ceXStar] <;> norm_num
  have hest : ∀ j ∈ ({1, 2} : Finset (Fin 3)), estimatedCompletion ceInst ceXStar j = 6 := by
    intro j hj
    rw [estimatedCompletion_def]
    have hfilt :
        (@Finset.filter (Fin ceInst.horizon)
            (fun t : Fin ceInst.horizon ↦
              0 < ceXStar j ⟨ceInst.p - 1, Nat.sub_lt ceInst.hp Nat.one_pos⟩ t)
            (Classical.decPred _) Finset.univ) =
          Finset.univ.filter fun t : Fin ceInst.horizon ↦ t.val = 3 ∨ t.val = 5 := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hlast_pos j t]
      rcases Finset.mem_insert.mp hj with rfl | hj2
      · fin_cases t <;> simp
      · rw [Finset.mem_singleton] at hj2; subst hj2; fin_cases t <;> simp
    rw [hfilt]
    decide
  have halg1_ord : alg1JobOrder ceInst ceXStar = [1, 2] := by
    let a₁ : ℕ ×ₗ ℤ ×ₗ ℕ := toLex (6, toLex (0, 1))
    let a₂ : ℕ ×ₗ ℤ ×ₗ ℕ := toLex (6, toLex (0, 2))
    have hest1 := hest 1 (by decide)
    have hest2 := hest 2 (by decide)
    have himg :
        Finset.image (alg1Key ceInst ceXStar) (fractionalJobs ceInst ceXStar) =
          ({a₁, a₂} : Finset (ℕ ×ₗ ℤ ×ₗ ℕ)) := by
      rw [hfrac]
      ext x
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨j, rfl | rfl, rfl⟩
        · simp only [alg1Key_def, hest1]; exact Or.inl (by decide)
        · simp only [alg1Key_def, hest2]; exact Or.inr (by decide)
      · rintro (rfl | rfl)
        · exact ⟨1, Or.inl rfl, by simp only [alg1Key_def, hest1]; decide⟩
        · exact ⟨2, Or.inr rfl, by simp only [alg1Key_def, hest2]; decide⟩
    have hsort : ({a₁, a₂} : Finset (ℕ ×ₗ ℤ ×ₗ ℕ)).sort (· ≤ ·) = [a₁, a₂] := by
      change (insert a₁ ({a₂} : Finset (ℕ ×ₗ ℤ ×ₗ ℕ))).sort (· ≤ ·) = [a₁, a₂]
      rw [Finset.sort_insert (· ≤ ·) (by decide) (by decide), Finset.sort_singleton]
    apply (List.map_injective_iff (f := Fin.val)).mpr Fin.val_injective
    have hmap :
        List.map Fin.val (alg1JobOrder ceInst ceXStar) =
          ((((fractionalJobs ceInst ceXStar).image (alg1Key ceInst ceXStar)).sort (· ≤ ·)).map
            fun p ↦ (ofLex (ofLex p).2).2) := by
      rw [alg1JobOrder_def, List.map_pmap]
      exact List.pmap_eq_map _
    rw [hmap, himg, hsort]; decide
  have halg1 : ∀ t : Fin 6, algorithm1Schedule ceInst ceXStar t = some (fCE t) := by
    have heq : algorithm1Schedule ceInst ceXStar =
        [1, 2].foldl (scheduleEarliestSlots ceInst) uInit := by
      rw [algorithm1Schedule_def, halg1_ord, hinit]
    intro t; rw [heq]; fin_cases t <;> decide
  have halg2 : ∀ t : Fin 6, algorithm2Schedule ceInst ceXStar t = some (fCE t) := by
    let Pce : Fin ceInst.horizon × Fin 3 → Bool := fun x ↦
      decide ((x.2.val = 0 ∧ x.1.val = 4) ∨
        ((x.2.val = 1 ∨ x.2.val = 2) ∧ (x.1.val = 3 ∨ x.1.val = 5)))
    have hPce : ∀ (j : Fin 3) (t : Fin ceInst.horizon),
        0 < ceXStar j ⟨ceInst.p - 1, Nat.sub_lt ceInst.hp Nat.one_pos⟩ t ↔
          Pce (t, j) = true := by
      intro j t
      rw [hlast_pos]
      simp [Pce]
    let u1 : Fin ceInst.horizon → Option (Fin 3) :=
      mkU6 ![some 1, some 0, some 1, none, some 0, none]
    let u2 : Fin ceInst.horizon → Option (Fin 3) :=
      mkU6 ![some 1, some 0, some 1, some 2, some 0, some 2]
    have hcan1 : canCompleteBy ceInst uInit 1 ⟨3, by decide⟩ := by
      rw [canCompleteBy_iff]; dsimp only [uInit, mkU6, ceInst]; decide
    have hstep1 :
        alg2PhaseA ceInst ceXStar 21 (uInit, {1, 2}, ∅) =
        alg2PhaseA ceInst ceXStar 20 (u1, {2}, ∅) := by
      rw [alg2PhaseA_step_of_bool Pce hPce 20 _ _ _ (⟨3, by decide⟩, 1) (by decide) (by decide)]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hcan1 h]
      congr 1; refine Prod.ext (funext fun t ↦ ?_) (by decide)
      fin_cases t <;> simp only [uInit, u1, mkU6] <;> decide
    have hcan2 : ¬ canCompleteBy ceInst u1 2 ⟨3, by decide⟩ := by
      rw [canCompleteBy_iff]; dsimp only [u1, mkU6, ceInst]; decide
    have hstep2 :
        alg2PhaseA ceInst ceXStar 20 (u1, {2}, ∅) =
        alg2PhaseA ceInst ceXStar 19 (u1, {2}, {(⟨3, by decide⟩, 2)}) := by
      rw [alg2PhaseA_step_of_bool Pce hPce 19 _ _ _ (⟨3, by decide⟩, 2) (by decide) (by decide)]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcan2]; simp
    have hcan3 : canCompleteBy ceInst u1 2 ⟨5, by decide⟩ := by
      rw [canCompleteBy_iff]; dsimp only [u1, mkU6, ceInst]; decide
    have hstep3 :
        alg2PhaseA ceInst ceXStar 19 (u1, {2}, {(⟨3, by decide⟩, 2)}) =
        alg2PhaseA ceInst ceXStar 18 (u2, ∅, {(⟨3, by decide⟩, 2)}) := by
      rw [alg2PhaseA_step_of_bool Pce hPce 18 _ _ _ (⟨5, by decide⟩, 2) (by decide) (by decide)]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hcan3 h]
      congr 1; refine Prod.ext (funext fun t ↦ ?_) (by decide)
      fin_cases t <;> simp only [u1, u2, mkU6] <;> decide
    have hresA : alg2PhaseA ceInst ceXStar 21 (uInit, {1, 2}, ∅) = (u2, ∅) := by
      rw [hstep1, hstep2, hstep3, alg2PhaseA_done_of_bool Pce hPce 18 _ (by decide)]
    have heq : algorithm2Schedule ceInst ceXStar = u2 := by
      rw [algorithm2Schedule_def, hinit, hfrac]
      change alg2PhaseB ceInst ceXStar 3 (alg2PhaseA ceInst ceXStar 21 (uInit, {1, 2}, ∅)) = u2
      rw [hresA, alg2PhaseB_empty]
    intro t; rw [heq]; fin_cases t <;> decide
  have hnot_struct : ¬ IsStructuredEqualLengthSchedule ceInst fCE := by
    intro hstruct
    have hdvd := hstruct.2.2 1 ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide) (by decide)
      fun s hs1 hs2 ↦ by fin_cases s <;> revert hs1 hs2 <;> decide
    revert hdvd; decide
  have hcard_fCE : ∀ j : Fin ceInst.n,
      (Finset.univ.filter fun t : Fin ceInst.horizon ↦ fCE t = j).card = ceInst.p := fun j ↦ by
    fin_cases j <;> decide
  have hrel_fCE : ∀ t : Fin ceInst.horizon, ceInst.r (fCE t) ≤ t.val + 1 := fun t ↦ by
    fin_cases t <;> decide
  obtain ⟨hnorm_struct, hnorm_blp, _⟩ := normalizeStructuredSchedule_spec hnfi hcard_fCE hrel_fCE
  exact ⟨hnfi, hlp, halg1, halg2, hnot_struct, hnorm_struct, hnorm_blp⟩

end

end Papers.arxiv_2012_08152
