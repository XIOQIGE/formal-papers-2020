module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: He Li, Ian McInerney, James J. Davis,
   George A. Constantinides, "Digit Stability Inference for Iterative Methods Using Redundant
   Number Representation", arXiv:2006.09427 (v1), https://arxiv.org/abs/2006.09427, DOI:
   https://doi.org/10.1109/TC.2020.3003529. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric Redundant Signed-Digit Representations and Consistency Intervals

This module formalizes the fixed-point radix-`r` symmetric signed-digit representation system
and digit-consistency theory of `arXiv:2006.09427v1` (Sections 2.1, 3, and 4):
1. Symmetric signed-digit sets `{-γ, ..., γ}` (`isSymmetricSignedDigit`) and maximally redundant
   digit sets `{-(r - 1), ..., r - 1}` (`isMaxRedundantDigit`).
2. Fixed-point radix-`r` signed-digit words (`SignedDigitWord r L`), 1-indexed most-significant
   digits (`SignedDigitWord.msd`), prefix values (`SignedDigitWord.prefixVal`), total values
   (`SignedDigitWord.val`), and the strict magnitude bound `|val w| ≤ 1 - r ^ (-L) < 1`.
3. Digit consistency (`IsDigitConsistent`, Definition 2), the representation interval lemma
   (Lemma 1: appending digits preserves consistency within `(x - r ^ (-D), x + r ^ (-D))`), the
   two-word difference bound `|val w₁ - val w₂| < 2 * r ^ (-D)` when sharing `D` MSDs, and
   completeness of maximally redundant representations on `(-1, 1)`.

## Main declarations

- `Papers.arxiv_2006_09427.isSymmetricSignedDigit`,
  `Papers.arxiv_2006_09427.isMaxRedundantDigit`,
  `Papers.arxiv_2006_09427.SignedDigitWord`,
  `Papers.arxiv_2006_09427.SignedDigitWord.msd`,
  `Papers.arxiv_2006_09427.SignedDigitWord.prefixVal`,
  `Papers.arxiv_2006_09427.SignedDigitWord.val`.
- `Papers.arxiv_2006_09427.SignedDigitWord.abs_val_le_one_sub_zpow`,
  `Papers.arxiv_2006_09427.SignedDigitWord.abs_val_lt_one`.
- `Papers.arxiv_2006_09427.IsDigitConsistent`,
  `Papers.arxiv_2006_09427.SignedDigitWord.val_mem_Icc_prefixVal_add_sub`,
  `Papers.arxiv_2006_09427.SignedDigitWord.isDigitConsistent_prefixVal_val`,
  `Papers.arxiv_2006_09427.SignedDigitWord.abs_val_sub_lt_two_mul_zpow`,
  `Papers.arxiv_2006_09427.exists_signedDigitWord_approx`.

## Source correspondence

- `main.tex` (`arXiv:2006.09427v1`):
  - Section 2.1 (Symmetric signed-digit set `S := {-γ, ..., γ}`): `isSymmetricSignedDigit`,
    `isMaxRedundantDigit`.
  - Section 3 (Fixed-point radix-`r` representation `x = ∑_{i=1}^D x_i r^{-i}` with `|x| < 1`):
    `SignedDigitWord`, `SignedDigitWord.msd`, `SignedDigitWord.prefixVal`, `SignedDigitWord.val`,
    `SignedDigitWord.abs_val_lt_one`.
  - Section 4, Definition 2: `IsDigitConsistent`.
  - Section 4, Lemma 1:
    `SignedDigitWord.val_mem_Icc_prefixVal_add_sub`,
    `SignedDigitWord.isDigitConsistent_prefixVal_val`,
    `SignedDigitWord.isDigitConsistent_of_agreeing_msds`.
  - Section 4, Equation (4) (`|x_j^{(k)} - x_j^{(k+1)}| < 2 r^{-D}`):
    `SignedDigitWord.abs_val_sub_lt_two_mul_zpow`.

## Formalization notes

Lemma 1 generalizes naturally from strict extension `D̃ > D` to `D̃ ≥ D` since `r ^ (-D) > 0` for
`r ≥ 2`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2006_09427

/-! ### Symmetric and Maximally Redundant Signed-Digit Sets -/

section DigitSets

/-- A signed digit `d : ℤ` belongs to the symmetric digit set `{-γ, ..., γ}` with redundancy
parameter `γ : ℕ` (where `⌈r / 2⌉ ≤ γ ≤ r - 1` for radix `r`). -/
def isSymmetricSignedDigit (γ : ℕ) (d : ℤ) : Prop :=
  -(γ : ℤ) ≤ d ∧ d ≤ (γ : ℤ)

/-- Definitional unfolding of `isSymmetricSignedDigit`. -/
theorem isSymmetricSignedDigit_def (γ : ℕ) (d : ℤ) :
    isSymmetricSignedDigit γ d = (-(γ : ℤ) ≤ d ∧ d ≤ (γ : ℤ)) := rfl

/-- Simplification characterization of `isSymmetricSignedDigit` via absolute value. -/
@[simp, grind =] theorem isSymmetricSignedDigit_iff (γ : ℕ) (d : ℤ) :
    isSymmetricSignedDigit γ d ↔ |d| ≤ (γ : ℤ) :=
  abs_le.symm

/-- A signed digit `d : ℤ` belongs to the maximally redundant radix-`r` digit set
`{-(r - 1), ..., r - 1}` (`γ = r - 1`). -/
def isMaxRedundantDigit (r : ℕ) (d : ℤ) : Prop :=
  isSymmetricSignedDigit (r - 1) d

/-- Definitional unfolding of `isMaxRedundantDigit`. -/
theorem isMaxRedundantDigit_def (r : ℕ) (d : ℤ) :
    isMaxRedundantDigit r d = isSymmetricSignedDigit (r - 1) d := rfl

/-- Simplification characterization of `isMaxRedundantDigit` for radix `r ≥ 1`. -/
@[simp, grind =] theorem isMaxRedundantDigit_iff {r : ℕ} (hr : 1 ≤ r) (d : ℤ) :
    isMaxRedundantDigit r d ↔ |d| ≤ (r : ℤ) - 1 := by
  rw [isMaxRedundantDigit_def, isSymmetricSignedDigit_iff, Nat.cast_sub hr, Nat.cast_one]

/-- Every symmetric signed digit with `γ ≤ r - 1` is maximally redundant. -/
theorem isMaxRedundantDigit_of_le {r γ : ℕ} (hγ : γ ≤ r - 1) {d : ℤ}
    (hd : isSymmetricSignedDigit γ d) : isMaxRedundantDigit r d := by
  rw [isMaxRedundantDigit_def, isSymmetricSignedDigit_iff] at *
  exact hd.trans (Nat.cast_le.mpr hγ)

end DigitSets

/-! ### Fixed-Point Radix-`r` Signed-Digit Words -/

section WordDefs

/-- A finite `L`-digit fixed-point representation in the maximally redundant radix-`r` symmetric
signed-digit system, encoding `∑_{i=1}^L d_i r^{-i}`. -/
@[ext]
structure SignedDigitWord (r L : ℕ) where
  /-- The 0-indexed sequence of `L` signed digits from most-significant (`0`) to least (`L - 1`). -/
  digit : Fin L → ℤ
  /-- Each digit lies in the maximally redundant symmetric digit set `{-(r - 1), ..., r - 1}`. -/
  digit_mem : ∀ j : Fin L, isMaxRedundantDigit r (digit j)

namespace SignedDigitWord

/-- The 1-indexed `i`-th most-significant digit (MSD) of `w`, returning `0` outside `1 ≤ i ≤ L`. -/
def msd {r L : ℕ} (w : SignedDigitWord r L) (i : ℕ) : ℤ :=
  if h : 1 ≤ i ∧ i ≤ L then w.digit ⟨i - 1, by omega⟩ else 0

/-- Definitional unfolding of `SignedDigitWord.msd`. -/
theorem msd_def {r L : ℕ} (w : SignedDigitWord r L) (i : ℕ) :
    w.msd i = if h : 1 ≤ i ∧ i ≤ L then w.digit ⟨i - 1, by omega⟩ else 0 := rfl

/-- Evaluation of `SignedDigitWord.msd` at an in-bounds 1-indexed position `1 ≤ i ≤ L`. -/
@[simp, grind =] theorem msd_of_mem {r L : ℕ} (w : SignedDigitWord r L) {i : ℕ}
    (hi1 : 1 ≤ i) (hiL : i ≤ L) :
    w.msd i = w.digit ⟨i - 1, by omega⟩ := by
  simp [msd_def, hi1, hiL]

/-- Evaluation of `SignedDigitWord.msd` at `i = 0` is `0`. -/
@[simp, grind =] theorem msd_zero {r L : ℕ} (w : SignedDigitWord r L) : w.msd 0 = 0 := by
  simp [msd_def]

/-- Evaluation of `SignedDigitWord.msd` beyond the word length `L < i` is `0`. -/
@[simp, grind =] theorem msd_of_gt {r L : ℕ} (w : SignedDigitWord r L) {i : ℕ} (hi : L < i) :
    w.msd i = 0 := by
  simp [msd_def]; omega

/-- Every 1-indexed MSD of `w` is maximally redundant when `1 ≤ r`. -/
theorem msd_mem {r L : ℕ} (hr : 1 ≤ r) (w : SignedDigitWord r L) (i : ℕ) :
    isMaxRedundantDigit r (w.msd i) := by
  by_cases hi : 1 ≤ i ∧ i ≤ L
  · rw [msd_of_mem w hi.1 hi.2]
    exact w.digit_mem _
  · simp [msd_def, hi, isMaxRedundantDigit_iff hr]
    omega

/-- The zero `L`-digit signed-digit word. -/
def zero (r L : ℕ) (hr : 1 ≤ r) : SignedDigitWord r L where
  digit := fun _ ↦ 0
  digit_mem := fun _ ↦ (isMaxRedundantDigit_iff hr 0).mpr (by simp; omega)

@[simp, grind =] theorem zero_digit {r L : ℕ} (hr : 1 ≤ r) (j : Fin L) :
    (zero r L hr).digit j = 0 := rfl

@[simp, grind =] theorem zero_msd {r L : ℕ} (hr : 1 ≤ r) (i : ℕ) :
    (zero r L hr).msd i = 0 := by
  by_cases hi : 1 ≤ i ∧ i ≤ L <;> simp [msd_def, hi]

/-- The real value represented by the first `D` MSDs of `w`: `∑_{i=1}^D w.msd i * r ^ (-i)`. -/
noncomputable def prefixVal {r L : ℕ} (w : SignedDigitWord r L) (D : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 D, (w.msd i : ℝ) * (r : ℝ) ^ (-(i : ℤ))

/-- Definitional formula for `SignedDigitWord.prefixVal`. -/
theorem prefixVal_def {r L : ℕ} (w : SignedDigitWord r L) (D : ℕ) :
    w.prefixVal D = ∑ i ∈ Finset.Icc 1 D, (w.msd i : ℝ) * (r : ℝ) ^ (-(i : ℤ)) := rfl

/-- The `0`-MSD prefix value is `0`. -/
@[simp, grind =] theorem prefixVal_zero {r L : ℕ} (w : SignedDigitWord r L) :
    w.prefixVal 0 = 0 := by
  simp [prefixVal_def]

/-- The total fixed-point real value `∑_{i=1}^L w.msd i * r ^ (-i)` represented by `w`. -/
noncomputable def val {r L : ℕ} (w : SignedDigitWord r L) : ℝ :=
  w.prefixVal L

/-- Definitional formula for `SignedDigitWord.val`. -/
theorem val_def {r L : ℕ} (w : SignedDigitWord r L) :
    w.val = ∑ i ∈ Finset.Icc 1 L, (w.msd i : ℝ) * (r : ℝ) ^ (-(i : ℤ)) := rfl

/-- The value of the zero word is `0`. -/
@[simp, grind =] theorem val_zero {r L : ℕ} (hr : 1 ≤ r) : (zero r L hr).val = 0 := by
  simp [val_def]

/-- Two words sharing their first `D` MSDs have identical `D`-MSD prefix values. -/
theorem prefixVal_eq_of_agreeing_msds {r L₁ L₂ D : ℕ} (w₁ : SignedDigitWord r L₁)
    (w₂ : SignedDigitWord r L₂) (hagree : ∀ i ∈ Finset.Icc 1 D, w₁.msd i = w₂.msd i) :
    w₁.prefixVal D = w₂.prefixVal D := by
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [hagree i hi]

/-! ### Geometric Tail Identities and Magnitude Bounds -/

/-- Closed-form geometric sum for maximally redundant digits on positions `D + 1 .. M`:
`∑_{i = D + 1}^M (r - 1) * r ^ (-i) = r ^ (-D) - r ^ (-M)` whenever `D ≤ M` and `r ≥ 2`. -/
lemma sum_max_digit_tail {r : ℕ} (hr : 2 ≤ r) {D M : ℕ} (hDM : D ≤ M) :
    ∑ i ∈ Finset.Icc (D + 1) M, ((r : ℝ) - 1) * (r : ℝ) ^ (-(i : ℤ)) =
      (r : ℝ) ^ (-(D : ℤ)) - (r : ℝ) ^ (-(M : ℤ)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
  induction M, hDM using Nat.le_induction with
  | base =>
    simp
  | succ M hDM ih =>
    have hIcc : Finset.Icc (D + 1) (M + 1) = insert (M + 1) (Finset.Icc (D + 1) M) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : M + 1 ∉ Finset.Icc (D + 1) M := by simp
    rw [hIcc, Finset.sum_insert hnotmem, ih]
    have hpow : (r : ℝ) ^ (-((M + 1 : ℕ) : ℤ)) = (r : ℝ) ^ (-(M : ℤ)) * (r : ℝ)⁻¹ := by
      rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ hr_ne, zpow_neg_one]
    rw [hpow]
    field_simp [hr_ne]
    ring

/-- The tail `w.val - w.prefixVal D` for `D ≤ L` is bounded in absolute value by
`r ^ (-D) - r ^ (-L)`. -/
theorem abs_val_sub_prefixVal_le {r L : ℕ} (hr : 2 ≤ r) (w : SignedDigitWord r L)
    {D : ℕ} (hDL : D ≤ L) :
    |w.val - w.prefixVal D| ≤ (r : ℝ) ^ (-(D : ℤ)) - (r : ℝ) ^ (-(L : ℤ)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hsplit : Finset.Icc 1 L = Finset.Icc 1 D ∪ Finset.Icc (D + 1) L := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 D) (Finset.Icc (D + 1) L) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Icc] at hx1 hx2
    omega
  rw [val, prefixVal_def, prefixVal_def, hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
  calc
    |∑ i ∈ Finset.Icc (D + 1) L, (w.msd i : ℝ) * (r : ℝ) ^ (-(i : ℤ))|
      ≤ ∑ i ∈ Finset.Icc (D + 1) L, |(w.msd i : ℝ) * (r : ℝ) ^ (-(i : ℤ))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.Icc (D + 1) L, ((r : ℝ) - 1) * (r : ℝ) ^ (-(i : ℤ)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_mul, abs_of_pos (zpow_pos hr_pos _)]
        have hd : |(w.msd i : ℝ)| ≤ (r : ℝ) - 1 := by
          have h1 := (isMaxRedundantDigit_iff (by omega : 1 ≤ r) _).mp
            (w.msd_mem (by omega : 1 ≤ r) i)
          exact_mod_cast h1
        exact mul_le_mul_of_nonneg_right hd (zpow_nonneg hr_pos.le _)
    _ = (r : ℝ) ^ (-(D : ℤ)) - (r : ℝ) ^ (-(L : ℤ)) :=
        sum_max_digit_tail hr hDL

/-- Every `L`-digit signed-digit word satisfies `|w.val| ≤ 1 - r ^ (-L)`. -/
theorem abs_val_le_one_sub_zpow {r L : ℕ} (hr : 2 ≤ r) (w : SignedDigitWord r L) :
    |w.val| ≤ 1 - (r : ℝ) ^ (-(L : ℤ)) := by
  have h := abs_val_sub_prefixVal_le hr w (Nat.zero_le L)
  simpa using h

/-- Every fixed-point radix-`r` signed-digit word satisfies `|w.val| < 1` (Section 3). -/
theorem abs_val_lt_one {r L : ℕ} (hr : 2 ≤ r) (w : SignedDigitWord r L) :
    |w.val| < 1 := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have h1 := abs_val_le_one_sub_zpow hr w
  have h2 : (0 : ℝ) < (r : ℝ) ^ (-(L : ℤ)) := zpow_pos hr_pos _
  linarith

end SignedDigitWord

end WordDefs

/-! ### Digit Consistency and Representation Interval (Definition 2 & Lemma 1) -/

section Consistency

/-- **Definition 2 (Digit consistency)**: a real value `y` is consistent with a
`D`-digit radix-`r` representation having prefix value `xPrefix` iff
`y ∈ (xPrefix - r ^ (-D), xPrefix + r ^ (-D))`. -/
def IsDigitConsistent (r : ℕ) (xPrefix y : ℝ) (D : ℕ) : Prop :=
  y ∈ Set.Ioo (xPrefix - (r : ℝ) ^ (-(D : ℤ))) (xPrefix + (r : ℝ) ^ (-(D : ℤ)))

/-- Definitional unfolding of `IsDigitConsistent`. -/
theorem isDigitConsistent_def (r : ℕ) (xPrefix y : ℝ) (D : ℕ) :
    IsDigitConsistent r xPrefix y D =
      (y ∈ Set.Ioo (xPrefix - (r : ℝ) ^ (-(D : ℤ))) (xPrefix + (r : ℝ) ^ (-(D : ℤ)))) := rfl

/-- Absolute-value characterization of `IsDigitConsistent`: `|y - xPrefix| < r ^ (-D)`. -/
@[simp, grind =] theorem isDigitConsistent_iff (r : ℕ) (xPrefix y : ℝ) (D : ℕ) :
    IsDigitConsistent r xPrefix y D ↔ |y - xPrefix| < (r : ℝ) ^ (-(D : ℤ)) := by
  rw [isDigitConsistent_def, Set.mem_Ioo, abs_sub_lt_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩

/-- **Lemma 1 (closed interval step)**: for `D ≤ L`, `w.val`
lies in `[w.prefixVal D - r ^ (-D) + r ^ (-L), w.prefixVal D + r ^ (-D) - r ^ (-L)]`. -/
theorem SignedDigitWord.val_mem_Icc_prefixVal_add_sub {r L : ℕ} (hr : 2 ≤ r)
    (w : SignedDigitWord r L) {D : ℕ} (hDL : D ≤ L) :
    w.val ∈ Set.Icc
      (w.prefixVal D - (r : ℝ) ^ (-(D : ℤ)) + (r : ℝ) ^ (-(L : ℤ)))
      (w.prefixVal D + (r : ℝ) ^ (-(D : ℤ)) - (r : ℝ) ^ (-(L : ℤ))) := by
  have habs := abs_le.mp (w.abs_val_sub_prefixVal_le hr hDL)
  exact ⟨by linarith [habs.1], by linarith [habs.2]⟩

/-- **Lemma 1 (Representation interval)**: for any `L`-digit word `w` with `D ≤ L`,
`w.val` is consistent with the `D`-MSD prefix `w.prefixVal D`. -/
theorem SignedDigitWord.isDigitConsistent_prefixVal_val {r L : ℕ} (hr : 2 ≤ r)
    (w : SignedDigitWord r L) {D : ℕ} (hDL : D ≤ L) :
    IsDigitConsistent r (w.prefixVal D) w.val D := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hmem := w.val_mem_Icc_prefixVal_add_sub hr hDL
  have hpos : (0 : ℝ) < (r : ℝ) ^ (-(L : ℤ)) := zpow_pos hr_pos _
  exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

/-- **Lemma 1 (extension form)**: if `x` is a `D`-digit word and
`xTilde` is a `D̃`-digit word (`D ≤ D̃`) sharing the `D` MSDs of `x`, then `xTilde.val` is
consistent with `x.val`. -/
theorem SignedDigitWord.isDigitConsistent_of_agreeing_msds {r D Dtilde : ℕ} (hr : 2 ≤ r)
    (hDD : D ≤ Dtilde) (x : SignedDigitWord r D) (xTilde : SignedDigitWord r Dtilde)
    (hagree : ∀ i ∈ Finset.Icc 1 D, xTilde.msd i = x.msd i) :
    IsDigitConsistent r x.val xTilde.val D := by
  have hpref : xTilde.prefixVal D = x.val :=
    (SignedDigitWord.prefixVal_eq_of_agreeing_msds xTilde x hagree).trans rfl
  rw [← hpref]
  exact xTilde.isDigitConsistent_prefixVal_val hr hDD

/-- **Equation (4) scalar bound**: if `w₁` (`L₁ ≥ D` digits) and `w₂` (`L₂ ≥ D` digits) share
their first `D` MSDs, then `|w₁.val - w₂.val| < 2 * r ^ (-D)`. -/
theorem SignedDigitWord.abs_val_sub_lt_two_mul_zpow {r L₁ L₂ D : ℕ} (hr : 2 ≤ r)
    (hDL₁ : D ≤ L₁) (hDL₂ : D ≤ L₂) (w₁ : SignedDigitWord r L₁) (w₂ : SignedDigitWord r L₂)
    (hagree : ∀ i ∈ Finset.Icc 1 D, w₁.msd i = w₂.msd i) :
    |w₁.val - w₂.val| < 2 * (r : ℝ) ^ (-(D : ℤ)) := by
  have h1 : |w₁.val - w₁.prefixVal D| < (r : ℝ) ^ (-(D : ℤ)) :=
    (isDigitConsistent_iff r _ _ D).mp (w₁.isDigitConsistent_prefixVal_val hr hDL₁)
  have h2 : |w₂.val - w₂.prefixVal D| < (r : ℝ) ^ (-(D : ℤ)) :=
    (isDigitConsistent_iff r _ _ D).mp (w₂.isDigitConsistent_prefixVal_val hr hDL₂)
  have hpref : w₁.prefixVal D = w₂.prefixVal D :=
    SignedDigitWord.prefixVal_eq_of_agreeing_msds w₁ w₂ hagree
  calc
    |w₁.val - w₂.val|
      = |(w₁.val - w₁.prefixVal D) - (w₂.val - w₂.prefixVal D)| := by rw [hpref]; ring_nf
    _ ≤ |w₁.val - w₁.prefixVal D| + |w₂.val - w₂.prefixVal D| := abs_sub _ _
    _ < (r : ℝ) ^ (-(D : ℤ)) + (r : ℝ) ^ (-(D : ℤ)) := add_lt_add h1 h2
    _ = 2 * (r : ℝ) ^ (-(D : ℤ)) := by ring

/-! ### Completeness of Maximally Redundant Radix-`r` Representation on `(-1, 1)` -/

/-- Auxiliary single-digit induction step: if `|x| < 1` and `r ≥ 2`, there exists a maximally
redundant digit `d ∈ {-(r - 1), ..., r - 1}` such that `|r * x - d| < 1`. -/
private lemma exists_maxRedundantDigit_step {r : ℕ} (hr : 2 ≤ r) {x : ℝ} (hx : |x| < 1) :
    ∃ d : ℤ, isMaxRedundantDigit r d ∧ |((r : ℝ) * x) - (d : ℝ)| < 1 := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hrx : |(r : ℝ) * x| < (r : ℝ) := by
    rw [abs_mul, abs_of_pos hr_pos]
    nlinarith
  have hrx_bounds := abs_lt.mp hrx
  set y : ℝ := (r : ℝ) * x
  -- Choose `d = ⌊y⌋` when `y ≥ 0` and `d = ⌈y⌉` when `y < 0`.
  by_cases hy : 0 ≤ y
  · refine ⟨⌊y⌋, ?_, ?_⟩
    · rw [isMaxRedundantDigit_iff (by omega : 1 ≤ r), abs_of_nonneg (Int.floor_nonneg.mpr hy)]
      have hfl_lt : (⌊y⌋ : ℝ) < (r : ℝ) := (Int.floor_le y).trans_lt hrx_bounds.2
      have hfl_int : ⌊y⌋ < (r : ℤ) := by exact_mod_cast hfl_lt
      omega
    · rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le y))]
      linarith [Int.lt_floor_add_one y]
  · push Not at hy
    refine ⟨⌈y⌉, ?_, ?_⟩
    · rw [isMaxRedundantDigit_iff (by omega : 1 ≤ r),
        abs_of_nonpos (Int.ceil_le.mpr (by exact_mod_cast hy.le))]
      have hce_gt : -(r : ℝ) < (⌈y⌉ : ℝ) := hrx_bounds.1.trans_le (Int.le_ceil y)
      have hce_int : -(r : ℤ) < ⌈y⌉ := by exact_mod_cast hce_gt
      omega
    · rw [abs_of_nonpos (sub_nonpos.mpr (Int.le_ceil y))]
      linarith [Int.ceil_lt_add_one y]

/-- Every real number `x ∈ (-1, 1)` admits an `L`-digit maximally redundant radix-`r`
representation `w` satisfying `|x - w.val| < r ^ (-L)` (and `IsDigitConsistent r w.val x L`). -/
theorem exists_signedDigitWord_approx {r : ℕ} (hr : 2 ≤ r) (L : ℕ) {x : ℝ} (hx : |x| < 1) :
    ∃ w : SignedDigitWord r L, IsDigitConsistent r w.val x L := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
  induction L generalizing x with
  | zero =>
    refine ⟨SignedDigitWord.zero r 0 (by omega), ?_⟩
    rw [isDigitConsistent_iff]
    simpa using hx
  | succ L ih =>
    obtain ⟨d, hd_mem, hy⟩ := exists_maxRedundantDigit_step hr hx
    obtain ⟨wTail, hwTail⟩ := ih hy
    let w : SignedDigitWord r (L + 1) := {
      digit := Fin.cases d wTail.digit
      digit_mem := Fin.cases hd_mem wTail.digit_mem
    }
    refine ⟨w, ?_⟩
    rw [isDigitConsistent_iff] at hwTail ⊢
    have hval_eq : w.val = (d : ℝ) * (r : ℝ)⁻¹ + wTail.val * (r : ℝ)⁻¹ := by
      rw [SignedDigitWord.val_def, SignedDigitWord.val_def]
      have hIcc : Finset.Icc 1 (L + 1) = insert 1 (Finset.Icc 2 (L + 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have h1 : (w.msd 1 : ℝ) * (r : ℝ) ^ (-((1 : ℕ) : ℤ)) = (d : ℝ) * (r : ℝ)⁻¹ := by
        simp [w]
      rw [h1]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
      · intro k₁ hk₁ k₂ hk₂ h; simp only [Finset.mem_Icc] at hk₁ hk₂; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk
        refine ⟨k + 1, by simp only [Finset.mem_Icc]; omega, by omega⟩
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        have hmsd : w.msd k = wTail.msd (k - 1) := by
          rw [SignedDigitWord.msd_of_mem w (by omega) hk.2,
            SignedDigitWord.msd_of_mem wTail (by omega) (by omega)]
          have hfin : (⟨k - 1, by omega⟩ : Fin (L + 1)) = (⟨k - 1 - 1, by omega⟩ : Fin L).succ := by
            ext; dsimp; omega
          simp [w, hfin]
        have hpow : (r : ℝ) ^ (-(k : ℤ)) = (r : ℝ) ^ (-((k - 1 : ℕ) : ℤ)) * (r : ℝ)⁻¹ := by
          have hk_eq : (k : ℤ) = ((k - 1 : ℕ) : ℤ) + 1 := by omega
          rw [hk_eq, neg_add, zpow_add₀ hr_ne, zpow_neg_one]
        rw [hmsd, hpow]
        ring
    have hx_sub : x - w.val = (((r : ℝ) * x - (d : ℝ)) - wTail.val) * (r : ℝ)⁻¹ := by
      rw [hval_eq]
      field_simp [hr_ne]
      ring
    rw [hx_sub, abs_mul, abs_of_pos (inv_pos.mpr hr_pos)]
    have hpow_succ : (r : ℝ) ^ (-((L + 1 : ℕ) : ℤ)) = (r : ℝ) ^ (-(L : ℤ)) * (r : ℝ)⁻¹ := by
      rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ hr_ne, zpow_neg_one]
    rw [hpow_succ]
    exact mul_lt_mul_of_pos_right hwTail (inv_pos.mpr hr_pos)

/-- **Frozen-prefix extension lemma**: if `p` is a `D`-digit word and `y` is consistent with
`p.val` (i.e. `|y - p.val| < r ^ (-D)`), then for any target length `L ≥ D` there exists an
`L`-digit word `w` whose first `D` MSDs equal those of `p` and which approximates `y` to accuracy
`r ^ (-L)`. -/
theorem exists_signedDigitWord_with_prefix {r D L : ℕ} (hr : 2 ≤ r) (hDL : D ≤ L)
    (p : SignedDigitWord r D) {y : ℝ} (hy : IsDigitConsistent r p.val y D) :
    ∃ w : SignedDigitWord r L,
      (∀ i ∈ Finset.Icc 1 D, w.msd i = p.msd i) ∧ IsDigitConsistent r w.val y L := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
  rw [isDigitConsistent_iff] at hy
  have hscaled_lt : |(y - p.val) * (r : ℝ) ^ (D : ℤ)| < 1 := by
    rw [abs_mul, abs_of_pos (zpow_pos hr_pos _)]
    calc
      |y - p.val| * (r : ℝ) ^ (D : ℤ)
        < (r : ℝ) ^ (-(D : ℤ)) * (r : ℝ) ^ (D : ℤ) :=
          mul_lt_mul_of_pos_right hy (zpow_pos hr_pos _)
      _ = 1 := by rw [← zpow_add₀ hr_ne, neg_add_cancel, zpow_zero]
  obtain ⟨wTail, hwTail⟩ := exists_signedDigitWord_approx hr (L - D) hscaled_lt
  rw [isDigitConsistent_iff] at hwTail
  let w : SignedDigitWord r L := {
    digit := fun j ↦ if hj : (j : ℕ) < D then p.digit ⟨j, hj⟩ else wTail.digit ⟨j - D, by omega⟩
    digit_mem := fun j ↦ by
      split_ifs with hj
      · exact p.digit_mem _
      · exact wTail.digit_mem _
  }
  refine ⟨w, fun i hi ↦ ?_, ?_⟩
  · simp only [Finset.mem_Icc] at hi
    rw [SignedDigitWord.msd_of_mem w hi.1 (hi.2.trans hDL),
      SignedDigitWord.msd_of_mem p hi.1 hi.2]
    simp [w, show i - 1 < D by omega]
  · rw [isDigitConsistent_iff]
    have hval_split : w.val = p.val + wTail.val * (r : ℝ) ^ (-(D : ℤ)) := by
      have hIcc : Finset.Icc 1 L = Finset.Icc 1 D ∪ Finset.Icc (D + 1) L := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 D) (Finset.Icc (D + 1) L) := by
        rw [Finset.disjoint_left]; intro k hk1 hk2; simp only [Finset.mem_Icc] at hk1 hk2; omega
      rw [SignedDigitWord.val_def, SignedDigitWord.val_def, hIcc, Finset.sum_union hdisj,
        SignedDigitWord.val_def]
      congr 1
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        simp only [Finset.mem_Icc] at hk
        rw [SignedDigitWord.msd_of_mem w hk.1 (hk.2.trans hDL),
          SignedDigitWord.msd_of_mem p hk.1 hk.2]
        simp [w, show k - 1 < D by omega]
      · rw [Finset.sum_mul]
        refine Finset.sum_bij (fun k _ ↦ k - D) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
        · intro k₁ hk₁ k₂ hk₂ h; simp only [Finset.mem_Icc] at hk₁ hk₂; omega
        · intro k hk; simp only [Finset.mem_Icc] at hk
          refine ⟨k + D, by simp only [Finset.mem_Icc]; omega, by omega⟩
        · intro k hk
          simp only [Finset.mem_Icc] at hk
          have hmsd : w.msd k = wTail.msd (k - D) := by
            rw [SignedDigitWord.msd_of_mem w (by omega) hk.2,
              SignedDigitWord.msd_of_mem wTail (by omega) (by omega)]
            simp only [w, show ¬ k - 1 < D by omega, ↓reduceDIte]
            congr 1
            ext; dsimp; omega
          have hpow : (r : ℝ) ^ (-(k : ℤ)) =
              (r : ℝ) ^ (-((k - D : ℕ) : ℤ)) * (r : ℝ) ^ (-(D : ℤ)) := by
            have hk_eq : (k : ℤ) = ((k - D : ℕ) : ℤ) + (D : ℤ) := by omega
            rw [hk_eq, neg_add, zpow_add₀ hr_ne]
          rw [hmsd, hpow]
          ring
    have hy_diff : y - w.val =
        ((y - p.val) * (r : ℝ) ^ (D : ℤ) - wTail.val) * (r : ℝ) ^ (-(D : ℤ)) := by
      rw [hval_split]
      calc
        y - (p.val + wTail.val * (r : ℝ) ^ (-(D : ℤ)))
          = (y - p.val) * 1 - wTail.val * (r : ℝ) ^ (-(D : ℤ)) := by ring
        _ = (y - p.val) * ((r : ℝ) ^ (D : ℤ) * (r : ℝ) ^ (-(D : ℤ))) -
              wTail.val * (r : ℝ) ^ (-(D : ℤ)) := by
            rw [← zpow_add₀ hr_ne, add_neg_cancel, zpow_zero]
        _ = ((y - p.val) * (r : ℝ) ^ (D : ℤ) - wTail.val) * (r : ℝ) ^ (-(D : ℤ)) := by ring
    rw [hy_diff, abs_mul, abs_of_pos (zpow_pos hr_pos _)]
    have hpowL : (r : ℝ) ^ (-(L : ℤ)) =
        (r : ℝ) ^ (-((L - D : ℕ) : ℤ)) * (r : ℝ) ^ (-(D : ℤ)) := by
      have hL_eq : (L : ℤ) = ((L - D : ℕ) : ℤ) + (D : ℤ) := by omega
      rw [hL_eq, neg_add, zpow_add₀ hr_ne]
    rw [hpowL]
    exact mul_lt_mul_of_pos_right hwTail (zpow_pos hr_pos _)

end Consistency

end Papers.arxiv_2006_09427
