module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Diab,
   "Sequence elimination function and the formulas of prime numbers",
   arXiv:2012.03052v3, https://arxiv.org/abs/2012.03052v3 (DOI: 10.17654/ME021010007).
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Sequence Elimination Function and Finite Residue-List Elimination (`arXiv:2012.03052v3`)

Lean 4 formalization of Section 2 (Eqs. `(2.1)`–`(2.13)`, Examples (1)–(2)) of Ahmed Diab,
*Sequence elimination function and the formulas of prime numbers*
(`Sequence_elimination_function_and_the_formulas_of_prime_numbers.tex`, `arXiv:2012.03052v3`),
together with the general finite residue-list elimination engine `elimList` / `elimListInv`.
## Source correspondence

- Section 2.1 (Eqs. `(2.1)`–`(2.7)`): `sef` models the simplified floor expression of `(2.4)` and
  `(2.6)` (`y = x₂ - x₁ - 1`), `sef_eq_add_floor` recovers `(2.4)`, `sef_seq_eq` recovers `(2.6)`,
  `sef_const_eq_iff` / `sef_at_first` formalize the calculation of `c = y - x₁`,
  `sef_one_le_zero_sharp` witnesses the necessity of `x₁ ≤ y + 1`, and `sef_pos_image_eq_exists`
  proves elimination of `x₁ + k * (y + 1)` from the positive integers.
- Example (1): `example1_const` and `example1_sef_values`.
- Section 2.2 (Eqs. `(2.8)`–`(2.13)`): `isef` models `(2.11)`–`(2.13)`, `isef_eq_sub_ceil` recovers
  `(2.11)`, `isef_seq_eq` recovers `(2.13)`, `isef_eq_succ_iff` captures the repeated values along
  the eliminated residue class, and `isef_sef` / `sef_isef_of_not_dvd` / `isef_pos_bijOn`
  establish the inverse bijection.
- Example (2) and Section 2.2 `1, 2 ↦ 1` example: `example2_isef_sef`, `example2_isef_values`,
  and `example_isef_one_two`.
- General sequential elimination engine: `elimList` and `elimListInv` iterate `sef` and `isef`
  over any strictly increasing list of residues modulo `M`, proving `elimList_pos_image_eq`,
  `elimList_elimListInv_of_mem`, and `elimList_pos_bijOn`.
-/

public section

namespace Papers.«arxiv_2012_03052»

private lemma int_ediv_eq_iff {a b q : ℤ} (hb : 0 < b) :
    a / b = q ↔ q * b ≤ a ∧ a < (q + 1) * b := by
  constructor
  · rintro rfl
    exact ⟨Int.ediv_mul_le _ hb.ne', Int.lt_ediv_add_one_mul_self _ hb⟩
  · rintro ⟨hlo, hhi⟩
    exact le_antisymm
      (Int.lt_add_one_iff.mp ((Int.ediv_lt_iff_lt_mul hb).mpr hhi))
      ((Int.le_ediv_iff_mul_le hb).mpr hlo)

section SEF

/-- Sequence Eliminating Function (SEF): `sef y c n = ⌊((y + 1) * n + c) / y⌋`.
When `y > 0`, `c = y - x₁`, and `1 ≤ x₁ ≤ y + 1`, this maps `{n : ℤ | 1 ≤ n}` bijectively
onto `{p : ℤ | 1 ≤ p ∧ ¬ ((y + 1 : ℤ) ∣ p - x₁)}`. -/
@[expose] def sef (y c n : ℤ) : ℤ :=
  ⌊(((y + 1) * n + c : ℤ) : ℚ) / y⌋

/-- Unfolding lemma for `sef`. -/
theorem sef_def (y c n : ℤ) :
    sef y c n = ⌊(((y + 1) * n + c : ℤ) : ℚ) / y⌋ :=
  rfl

/-- Real-valued floor representation of `sef`. -/
theorem sef_eq_real_floor (y c n : ℤ) :
    sef y c n = ⌊(((y + 1) * n + c : ℤ) : ℝ) / y⌋ := by
  rw [sef_def, ← Rat.floor_cast (α := ℝ)]
  push_cast
  rfl

/-- Additive floor form `n + ⌊(n + c) / y⌋ = sef y c n` for `y ≠ 0`. -/
theorem sef_eq_add_floor {y : ℤ} (hy : y ≠ 0) (c n : ℤ) :
    n + ⌊((n + c : ℤ) : ℝ) / y⌋ = sef y c n := by
  rw [sef_eq_real_floor, ← Int.floor_intCast_add]
  have hy' : (y : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hy
  congr 1
  field_simp
  push_cast
  ring

/-- Difference-parameterized SEF formula in terms of consecutive eliminated terms `x₁`, `x₂`
with `y = x₂ - x₁ - 1`. -/
theorem sef_seq_eq (x₁ x₂ c n : ℤ) :
    sef (x₂ - x₁ - 1) c n = ⌊(((x₂ - x₁) * n + c : ℤ) : ℝ) / (x₂ - x₁ - 1)⌋ := by
  rw [sef_eq_real_floor]
  push_cast
  ring_nf

/-- Integer Euclidean division representation of `sef` for positive `y`. -/
theorem sef_eq_ediv {y : ℤ} (hy : 0 < y) (c n : ℤ) :
    sef y c n = ((y + 1) * n + c) / y := by
  rw [sef_def]
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, y = k := ⟨y.toNat, (Int.toNat_of_nonneg hy.le).symm⟩
  rw [Int.cast_natCast]
  exact Rat.floor_intCast_div_natCast _ k

/-- Quasi-periodicity of `sef`: shifting `n` by `y > 0` increases `sef y c n` by `y + 1`. -/
theorem sef_add_period {y : ℤ} (hy : 0 < y) (c n : ℤ) :
    sef y c (n + y) = sef y c n + (y + 1) := by
  rw [sef_def, sef_def, ← Int.floor_add_intCast]
  have hy' : (y : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hy.ne'
  congr 1
  field_simp
  push_cast
  ring

/-- Characterization of the shift constant `c = y - x₁` solving `((y + 1) * x₁ + c) / y = x₁ + 1`
for `y ≠ 0`. -/
theorem sef_const_eq_iff {y : ℤ} (hy : y ≠ 0) (x₁ c : ℤ) :
    (((y + 1) * x₁ + c : ℤ) : ℝ) / y = (x₁ : ℝ) + 1 ↔ c = y - x₁ := by
  have hy' : (y : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hy
  rw [div_eq_iff hy']
  have hcast : (((y + 1) * x₁ + c : ℤ) : ℝ) = ((x₁ : ℝ) + 1) * y ↔
      (y + 1) * x₁ + c = (x₁ + 1) * y := by
    exact_mod_cast Iff.rfl
  rw [hcast]
  constructor <;> intro h <;> linarith

/-- Evaluation of `sef y (y - x₁)` at `x₁` equals `x₁ + 1` whenever `y ≠ 0`. -/
@[simp]
theorem sef_at_first {y : ℤ} (hy : y ≠ 0) (x₁ : ℤ) :
    sef y (y - x₁) x₁ = x₁ + 1 := by
  rw [sef_def]
  have hy' : (y : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hy
  have hq : (((y + 1) * x₁ + (y - x₁) : ℤ) : ℚ) / y = ((x₁ + 1 : ℤ) : ℚ) := by
    field_simp
    push_cast
    ring
  rw [hq, Int.floor_intCast]

/-- For `y > 0` and any shift `c`, `sef y c` is strictly monotone on `ℤ`. -/
theorem sef_strictMono {y : ℤ} (hy : 0 < y) (c : ℤ) :
    StrictMono (sef y c) := by
  intro m n hmn
  rw [← Int.add_one_le_iff, sef_eq_ediv hy, sef_eq_ediv hy, Int.le_ediv_iff_mul_le hy]
  have hm : ((y + 1) * m + c) / y * y ≤ (y + 1) * m + c := Int.ediv_mul_le _ hy.ne'
  nlinarith

/-- For `y > 0` and `x₁ ≤ y + 1`, `sef y (y - x₁)` is non-decreasing relative to the identity on
`{n : ℤ | 1 ≤ n}`. -/
theorem sef_self_le {y x₁ n : ℤ} (hy : 0 < y) (hx₁' : x₁ ≤ y + 1) (hn : 1 ≤ n) :
    n ≤ sef y (y - x₁) n := by
  rw [sef_eq_ediv hy, Int.le_ediv_iff_mul_le hy]
  linarith

/-- For `y > 0` and `x₁ ≤ y + 1`, `sef y (y - x₁)` maps positive integers to positive integers. -/
theorem sef_one_le {y x₁ n : ℤ} (hy : 0 < y) (hx₁' : x₁ ≤ y + 1) (hn : 1 ≤ n) :
    1 ≤ sef y (y - x₁) n :=
  hn.trans (sef_self_le hy hx₁' hn)

/-- Sharpness of the condition `x₁ ≤ y + 1`: when `y + 1 < x₁` (`y > 0`), `sef y (y - x₁) 1`
drops to `≤ 0`. -/
theorem sef_one_le_zero_sharp {y x₁ : ℤ} (hy : 0 < y) (hx₁ : y + 1 < x₁) :
    sef y (y - x₁) 1 ≤ 0 := by
  rw [sef_eq_ediv hy, ← Int.lt_add_one_iff, zero_add, Int.ediv_lt_iff_lt_mul hy]
  linarith

/-- Exact characterization of the range of `sef y c` on `ℤ` for `y > 0`. -/
theorem sef_mem_range_iff {y : ℤ} (hy : 0 < y) (c p : ℤ) :
    p ∈ Set.range (sef y c) ↔ ¬ ((y + 1 : ℤ) ∣ p + c + 1) := by
  constructor
  · rintro ⟨n, rfl⟩ ⟨k, hk⟩
    have hlo : (sef y c n) * y ≤ (y + 1) * n + c := by
      rw [sef_eq_ediv hy]
      exact Int.ediv_mul_le _ hy.ne'
    have hhi : (y + 1) * n + c < (sef y c n + 1) * y := by
      rw [sef_eq_ediv hy]
      exact Int.lt_ediv_add_one_mul_self _ hy
    have h1 : (y + 1) * (sef y c n - k) < (y + 1) * n := by linarith
    have h2 : (y + 1) * n < (y + 1) * (sef y c n - k + 1) := by linarith
    have hy1 : 0 < y + 1 := by omega
    have h1' : sef y c n - k < n := (mul_lt_mul_iff_right₀ hy1).mp h1
    have h2' : n < sef y c n - k + 1 := (mul_lt_mul_iff_right₀ hy1).mp h2
    omega
  · intro hp
    have hy1 : 0 < y + 1 := by omega
    let n : ℤ := (y * p - c + y) / (y + 1)
    refine ⟨n, ?_⟩
    have hlo : (y + 1) * n ≤ y * p - c + y := by
      rw [mul_comm]
      exact Int.ediv_mul_le _ hy1.ne'
    have hhi : y * p - c + y < (y + 1) * (n + 1) := by
      rw [mul_comm (y + 1)]
      exact Int.lt_ediv_add_one_mul_self _ hy1
    have hne : (y + 1) * n ≠ y * p - c + y := by
      intro heq
      apply hp
      refine ⟨p + 1 - n, ?_⟩
      linarith
    have hlt : (y + 1) * n < y * p - c + y := lt_of_le_of_ne hlo hne
    rw [sef_eq_ediv hy, int_ediv_eq_iff hy]
    constructor <;> linarith

private lemma sef_zero_le_zero {y x₁ : ℤ} (hy : 0 < y) (hx₁ : 1 ≤ x₁) :
    sef y (y - x₁) 0 ≤ 0 := by
  rw [sef_eq_ediv hy, mul_zero, zero_add, ← Int.lt_add_one_iff, zero_add,
    Int.ediv_lt_iff_lt_mul hy]
  linarith

/-- Image of `{n : ℤ | 1 ≤ n}` under `sef y (y - x₁)` for `y > 0` and `1 ≤ x₁ ≤ y + 1`. -/
theorem sef_pos_image_eq {y x₁ : ℤ} (hy : 0 < y) (hx₁ : 1 ≤ x₁) (hx₁' : x₁ ≤ y + 1) :
    sef y (y - x₁) '' {n : ℤ | 1 ≤ n} =
      {p : ℤ | 1 ≤ p ∧ ¬ ((y + 1 : ℤ) ∣ p - x₁)} := by
  ext p
  constructor
  · rintro ⟨n, hn, rfl⟩
    refine ⟨sef_one_le hy hx₁' hn, ?_⟩
    have hmem : sef y (y - x₁) n ∈ Set.range (sef y (y - x₁)) := ⟨n, rfl⟩
    rw [sef_mem_range_iff hy] at hmem
    intro ⟨k, hk⟩
    exact hmem ⟨k + 1, by linarith⟩
  · rintro ⟨hp1, hndvd⟩
    have hndvd' : ¬ ((y + 1 : ℤ) ∣ p + (y - x₁) + 1) := by
      intro ⟨k, hk⟩
      exact hndvd ⟨k - 1, by linarith⟩
    obtain ⟨n, hn⟩ := (sef_mem_range_iff hy (y - x₁) p).mpr hndvd'
    refine ⟨n, ?_, hn⟩
    change 1 ≤ n
    refine le_of_not_gt fun hlt ↦ ?_
    have hn0 : n ≤ 0 := by omega
    have hmono : sef y (y - x₁) n ≤ sef y (y - x₁) 0 :=
      (sef_strictMono hy (y - x₁)).monotone hn0
    have hz := sef_zero_le_zero hy hx₁
    omega

/-- Eliminated-sequence formulation of `sef_pos_image_eq`: the image of `{n : ℤ | 1 ≤ n}` under
`sef y (y - x₁)` omits precisely the arithmetic progression `x₁ + k * (y + 1)` (`k : ℕ`). -/
theorem sef_pos_image_eq_exists {y x₁ : ℤ} (hy : 0 < y) (hx₁ : 1 ≤ x₁) (hx₁' : x₁ ≤ y + 1) :
    sef y (y - x₁) '' {n : ℤ | 1 ≤ n} =
      {p : ℤ | 1 ≤ p ∧ ¬ ∃ k : ℕ, p = x₁ + (k : ℤ) * (y + 1)} := by
  rw [sef_pos_image_eq hy hx₁ hx₁']
  ext p
  constructor
  · rintro ⟨hp1, hndvd⟩
    refine ⟨hp1, ?_⟩
    rintro ⟨k, rfl⟩
    exact hndvd ⟨(k : ℤ), by ring⟩
  · rintro ⟨hp1, hnex⟩
    refine ⟨hp1, ?_⟩
    rintro ⟨k, hk⟩
    have hk0 : 0 ≤ k := by nlinarith
    refine hnex ⟨k.toNat, ?_⟩
    rw [Int.toNat_of_nonneg hk0]
    linarith

end SEF

section ISEF

/-- Inverse Sequence Eliminating Function (ISEF): `isef y c p = ⌈(y * p - c) / (y + 1)⌉`.
For `y > 0`, this is a left inverse to `sef y c` on all of `ℤ`, and a right inverse on every `p`
not satisfying `(y + 1) ∣ p + c + 1`. -/
@[expose] def isef (y c p : ℤ) : ℤ :=
  ⌈((y * p - c : ℤ) : ℚ) / (y + 1)⌉

/-- Unfolding lemma for `isef`. -/
theorem isef_def (y c p : ℤ) :
    isef y c p = ⌈((y * p - c : ℤ) : ℚ) / (y + 1)⌉ :=
  rfl

/-- Real-valued ceiling representation of `isef`. -/
theorem isef_eq_real_ceil (y c p : ℤ) :
    isef y c p = ⌈((y * p - c : ℤ) : ℝ) / (y + 1)⌉ := by
  rw [isef_def, ← Rat.ceil_cast (α := ℝ)]
  push_cast
  rfl

/-- Subtractive ceiling form `⌈p - (p + c) / (y + 1)⌉ = isef y c p` for `y + 1 ≠ 0`. -/
theorem isef_eq_sub_ceil {y : ℤ} (hy : y + 1 ≠ 0) (c p : ℤ) :
    ⌈(p : ℝ) - ((p + c : ℤ) : ℝ) / (y + 1)⌉ = isef y c p := by
  rw [isef_eq_real_ceil]
  have hy' : (y : ℝ) + 1 ≠ 0 := by exact_mod_cast hy
  congr 1
  field_simp
  push_cast
  ring

/-- Difference-parameterized ISEF formula in terms of consecutive eliminated terms `x₁`, `x₂`
with `y = x₂ - x₁ - 1`. -/
theorem isef_seq_eq (x₁ x₂ c p : ℤ) :
    isef (x₂ - x₁ - 1) c p = ⌈(((x₂ - x₁ - 1) * p - c : ℤ) : ℝ) / (x₂ - x₁)⌉ := by
  rw [isef_eq_real_ceil]
  push_cast
  ring_nf

private lemma isef_eq_cdiv {y : ℤ} (hy : 0 < y + 1) (c p : ℤ) :
    isef y c p = (y * p - c + y) / (y + 1) := by
  rw [isef_def, Int.ceil_eq_iff]
  have hyq : (0 : ℚ) < (y : ℚ) + 1 := by exact_mod_cast hy
  have hlo : (y + 1) * ((y * p - c + y) / (y + 1)) ≤ y * p - c + y := by
    rw [mul_comm]
    exact Int.ediv_mul_le _ hy.ne'
  have hhi : y * p - c + y < (y + 1) * ((y * p - c + y) / (y + 1) + 1) := by
    rw [mul_comm (y + 1)]
    exact Int.lt_ediv_add_one_mul_self _ hy
  constructor
  · have hlt : (((y * p - c + y) / (y + 1) - 1 : ℤ) : ℚ) <
        ((y * p - c : ℤ) : ℚ) / (y + 1) := by
      rw [lt_div_iff₀ hyq]
      norm_cast
      linarith
    simpa using hlt
  · rw [div_le_iff₀ hyq]
    norm_cast
    linarith

/-- Quasi-periodicity of `isef`: shifting `p` by `y + 1 > 0` increases `isef y c p` by `y`. -/
theorem isef_add_period {y : ℤ} (hy : 0 < y + 1) (c p : ℤ) :
    isef y c (p + (y + 1)) = isef y c p + y := by
  rw [isef_def, isef_def, ← Int.ceil_add_intCast]
  have hy' : (y : ℚ) + 1 ≠ 0 := by exact_mod_cast hy.ne'
  congr 1
  field_simp
  push_cast
  ring

/-- `isef y c` is a left inverse to `sef y c` on `ℤ` whenever `0 < y`. -/
@[simp]
theorem isef_sef {y : ℤ} (hy : 0 < y) (c n : ℤ) :
    isef y c (sef y c n) = n := by
  have hy1 : 0 < y + 1 := by omega
  rw [isef_eq_cdiv hy1, sef_eq_ediv hy]
  have hlo : (((y + 1) * n + c) / y) * y ≤ (y + 1) * n + c := Int.ediv_mul_le _ hy.ne'
  have hhi : (y + 1) * n + c < (((y + 1) * n + c) / y + 1) * y :=
    Int.lt_ediv_add_one_mul_self _ hy
  rw [int_ediv_eq_iff hy1]
  constructor <;> nlinarith

/-- `isef y c` is a right inverse to `sef y c` at every `p` not satisfying `(y + 1) ∣ p + c + 1`. -/
theorem sef_isef_of_not_dvd {y : ℤ} (hy : 0 < y) {c p : ℤ}
    (hp : ¬ ((y + 1 : ℤ) ∣ p + c + 1)) :
    sef y c (isef y c p) = p := by
  obtain ⟨n, rfl⟩ := (sef_mem_range_iff hy c p).mpr hp
  rw [isef_sef hy]

/-- `isef y c` takes the same value at `p` and `p + 1` if and only if `(y + 1) ∣ p + c + 1`. -/
theorem isef_eq_succ_iff {y : ℤ} (hy : 0 < y) (c p : ℤ) :
    isef y c p = isef y c (p + 1) ↔ (y + 1 : ℤ) ∣ p + c + 1 := by
  have hy1 : 0 < y + 1 := by omega
  rw [isef_eq_cdiv hy1, isef_eq_cdiv hy1]
  have hlo : (y + 1) * ((y * p - c + y) / (y + 1)) ≤ y * p - c + y := by
    rw [mul_comm]
    exact Int.ediv_mul_le _ hy1.ne'
  have hhi : y * p - c + y < (y + 1) * ((y * p - c + y) / (y + 1) + 1) := by
    rw [mul_comm (y + 1)]
    exact Int.lt_ediv_add_one_mul_self _ hy1
  constructor
  · intro heq
    have hlo' : (y + 1) * ((y * p - c + y) / (y + 1)) ≤ y * (p + 1) - c + y := by
      rw [heq, mul_comm]
      exact Int.ediv_mul_le _ hy1.ne'
    have hhi' : y * (p + 1) - c + y < (y + 1) * ((y * p - c + y) / (y + 1) + 1) := by
      rw [heq, mul_comm (y + 1)]
      exact Int.lt_ediv_add_one_mul_self _ hy1
    have hsq : y * p - c + y = (y + 1) * ((y * p - c + y) / (y + 1)) := by linarith
    exact ⟨p + 1 - (y * p - c + y) / (y + 1), by linarith⟩
  · rintro ⟨k, hk⟩
    have hnum : y * (p + 1) - c + y = (y + 1) * (p + 1 - k) + y := by linarith
    have hdvd : (y * (p + 1) - c + y) / (y + 1) = p + 1 - k := by
      rw [hnum, int_ediv_eq_iff hy1]
      constructor <;> nlinarith
    have hnum0 : y * p - c + y = (y + 1) * (p + 1 - k) := by linarith
    have hdvd0 : (y * p - c + y) / (y + 1) = p + 1 - k := by
      rw [hnum0, int_ediv_eq_iff hy1]
      constructor <;> nlinarith
    rw [hdvd, hdvd0]

private lemma isef_one_le {y x₁ p : ℤ} (hy : 0 < y) (hx₁ : 1 ≤ x₁) (hp : 1 ≤ p) :
    1 ≤ isef y (y - x₁) p := by
  have hy1 : 0 < y + 1 := by omega
  rw [isef_eq_cdiv hy1, Int.le_ediv_iff_mul_le hy1]
  nlinarith

/-- Two-sided inverse relation between `isef y (y - x₁)` and `sef y (y - x₁)` on positive
integers and the uneliminated set. -/
theorem isef_pos_invOn {y : ℤ} (hy : 0 < y) (x₁ : ℤ) :
    Set.InvOn (isef y (y - x₁)) (sef y (y - x₁)) {n : ℤ | 1 ≤ n}
      {p : ℤ | 1 ≤ p ∧ ¬ ((y + 1 : ℤ) ∣ p - x₁)} := by
  refine ⟨fun n _ ↦ isef_sef hy (y - x₁) n, fun p ⟨_, hp⟩ ↦ ?_⟩
  apply sef_isef_of_not_dvd hy
  intro ⟨k, hk⟩
  exact hp ⟨k - 1, by linarith⟩

/-- Forward bijection of `sef y (y - x₁)` between `{n : ℤ | 1 ≤ n}` and
`{p : ℤ | 1 ≤ p ∧ ¬ ((y + 1 : ℤ) ∣ p - x₁)}`. -/
theorem sef_pos_bijOn {y x₁ : ℤ} (hy : 0 < y) (hx₁ : 1 ≤ x₁) (hx₁' : x₁ ≤ y + 1) :
    Set.BijOn (sef y (y - x₁)) {n : ℤ | 1 ≤ n}
      {p : ℤ | 1 ≤ p ∧ ¬ ((y + 1 : ℤ) ∣ p - x₁)} := by
  rw [← sef_pos_image_eq hy hx₁ hx₁']
  exact (sef_strictMono hy (y - x₁)).injective.injOn.bijOn_image

/-- Inverse bijection `isef y (y - x₁)` from `{p : ℤ | 1 ≤ p ∧ ¬ ((y + 1 : ℤ) ∣ p - x₁)}` to
`{n : ℤ | 1 ≤ n}`. -/
theorem isef_pos_bijOn {y x₁ : ℤ} (hy : 0 < y) (hx₁ : 1 ≤ x₁) (hx₁' : x₁ ≤ y + 1) :
    Set.BijOn (isef y (y - x₁)) {p : ℤ | 1 ≤ p ∧ ¬ ((y + 1 : ℤ) ∣ p - x₁)}
      {n : ℤ | 1 ≤ n} :=
  (isef_pos_invOn hy x₁).symm.bijOn (fun _ hp ↦ isef_one_le hy hx₁ hp.1)
    (sef_pos_bijOn hy hx₁ hx₁').mapsTo

end ISEF

section Examples

/-- Characterization of the shift constant `c = 1` for `y = 4` and `x₁ = 3`. -/
theorem example1_const (c : ℤ) :
    (((4 + 1) * 3 + c : ℤ) : ℝ) / 4 = (3 : ℝ) + 1 ↔ c = 1 := by
  simpa using sef_const_eq_iff (by norm_num : (4 : ℤ) ≠ 0) 3 c

/-- First ten positive-input values of `sef 4 1`, omitting `3` and `8`. -/
theorem example1_sef_values :
    (List.range 10).map (fun k : ℕ ↦ sef 4 1 (k + 1)) = [1, 2, 4, 5, 6, 7, 9, 10, 11, 12] := by
  simp only [sef_eq_ediv (by norm_num : (0 : ℤ) < 4)]
  decide

/-- Left inverse identity `isef 4 1 (sef 4 1 n) = n` for all `n : ℤ`. -/
theorem example2_isef_sef (n : ℤ) :
    isef 4 1 (sef 4 1 n) = n :=
  isef_sef (by norm_num : (0 : ℤ) < 4) 1 n

/-- Values of `isef 4 1` on `[1, 2, 4, 5, 6, 7, 9, 10, 11, 12]`, recovering `1..10`. -/
theorem example2_isef_values :
    ([1, 2, 4, 5, 6, 7, 9, 10, 11, 12] : List ℤ).map (isef 4 1) =
      [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] := by
  simp only [List.map_cons, List.map_nil, isef_eq_cdiv (by norm_num : (0 : ℤ) < 4 + 1)]
  decide

/-- Repeated output values for `isef 1 0` at `1` and `2`: both evaluate to `1`. -/
theorem example_isef_one_two :
    isef 1 0 1 = 1 ∧ isef 1 0 2 = 1 := by
  simp only [isef_eq_cdiv (by norm_num : (0 : ℤ) < 1 + 1)]
  decide

end Examples

section ElimList

/-- Sequential elimination of a finite list of residues modulo `M` via iterated SEFs.
For `x₁ :: rest`, this eliminates `x₁` modulo `M` after shifting the remaining residues by `-1`
and eliminating them modulo `M - 1`. -/
@[expose] def elimList (M : ℤ) : List ℤ → ℤ → ℤ
  | [], n => n
  | x₁ :: rest, n => sef (M - 1) (M - 1 - x₁) (elimList (M - 1) (rest.map (· - 1)) n)
termination_by xs _ => xs.length

/-- Inverse of `elimList`, iteratively applying `isef` along the shifted residue list. -/
@[expose] def elimListInv (M : ℤ) : List ℤ → ℤ → ℤ
  | [], p => p
  | x₁ :: rest, p => elimListInv (M - 1) (rest.map (· - 1)) (isef (M - 1) (M - 1 - x₁) p)
termination_by xs _ => xs.length

/-- Base-case evaluation of `elimList` on the empty list. -/
@[simp]
theorem elimList_nil (M n : ℤ) :
    elimList M [] n = n := by
  simp [elimList]

/-- Recursive unfolding of `elimList` on a nonempty residue list. -/
@[simp]
theorem elimList_cons (M x₁ : ℤ) (rest : List ℤ) (n : ℤ) :
    elimList M (x₁ :: rest) n =
      sef (M - 1) (M - 1 - x₁) (elimList (M - 1) (rest.map (· - 1)) n) := by
  simp [elimList]

/-- Base-case evaluation of `elimListInv` on the empty list. -/
@[simp]
theorem elimListInv_nil (M p : ℤ) :
    elimListInv M [] p = p := by
  simp [elimListInv]

/-- Recursive unfolding of `elimListInv` on a nonempty residue list. -/
@[simp]
theorem elimListInv_cons (M x₁ : ℤ) (rest : List ℤ) (p : ℤ) :
    elimListInv M (x₁ :: rest) p =
      elimListInv (M - 1) (rest.map (· - 1)) (isef (M - 1) (M - 1 - x₁) p) := by
  simp [elimListInv]

private lemma elimList_step_hy {M x₁ : ℤ} {rest : List ℤ}
    (hM : ((x₁ :: rest).length : ℤ) < M) :
    0 < M - 1 ∧ ((rest.map (· - 1)).length : ℤ) < M - 1 := by
  simp only [List.length_cons, List.length_map] at hM ⊢
  omega

/-- `elimList M xs` is strictly monotone on `ℤ` whenever `(xs.length : ℤ) < M`. -/
theorem elimList_strictMono {M : ℤ} {xs : List ℤ} (hM : (xs.length : ℤ) < M) :
    StrictMono (elimList M xs) := by
  suffices ∀ (k : ℕ) (M : ℤ) (xs : List ℤ),
      xs.length = k → (xs.length : ℤ) < M → StrictMono (elimList M xs) from
    this xs.length M xs rfl hM
  intro k
  induction k with
  | zero =>
    intro M xs hlen _
    cases xs with
    | nil =>
      intro a b hab
      simpa using hab
    | cons => simp at hlen
  | succ k ih =>
    intro M xs hlen hM'
    cases xs with
    | nil => simp at hlen
    | cons x₁ rest =>
      obtain ⟨hy, hM_rec⟩ := elimList_step_hy hM'
      have hlen' : (rest.map (· - 1)).length = k := by simpa using hlen
      have hcomp : elimList M (x₁ :: rest) =
          sef (M - 1) (M - 1 - x₁) ∘ elimList (M - 1) (rest.map (· - 1)) := by
        ext n
        exact elimList_cons M x₁ rest n
      rw [hcomp]
      exact (sef_strictMono hy (M - 1 - x₁)).comp (ih (M - 1) (rest.map (· - 1)) hlen' hM_rec)

/-- Quasi-periodicity of `elimList`: shifting the input by `M - xs.length` adds `M` to the
output whenever `(xs.length : ℤ) < M`. -/
theorem elimList_add_period {M : ℤ} {xs : List ℤ} (hM : (xs.length : ℤ) < M) (n : ℤ) :
    elimList M xs (n + (M - xs.length)) = elimList M xs n + M := by
  suffices ∀ (k : ℕ) (M : ℤ) (xs : List ℤ),
      xs.length = k → (xs.length : ℤ) < M →
        elimList M xs (n + (M - xs.length)) = elimList M xs n + M from
    this xs.length M xs rfl hM
  intro k
  induction k with
  | zero =>
    intro M xs hlen _
    cases xs with
    | nil => simp
    | cons => simp at hlen
  | succ k ih =>
    intro M xs hlen hM'
    cases xs with
    | nil => simp at hlen
    | cons x₁ rest =>
      obtain ⟨hy, hM_rec⟩ := elimList_step_hy hM'
      have hlen' : (rest.map (· - 1)).length = k := by simpa using hlen
      have hsub : M - ((x₁ :: rest).length : ℤ) = (M - 1) - ((rest.map (· - 1)).length : ℤ) := by
        simp only [List.length_cons, List.length_map]
        push_cast
        ring
      rw [elimList_cons, hsub, ih (M - 1) (rest.map (· - 1)) hlen' hM_rec, elimList_cons,
        sef_add_period hy]
      ring

/-- `elimListInv M xs` is a left inverse to `elimList M xs` on `ℤ` when `(xs.length : ℤ) < M`. -/
theorem elimListInv_elimList {M : ℤ} {xs : List ℤ} (hM : (xs.length : ℤ) < M) (n : ℤ) :
    elimListInv M xs (elimList M xs n) = n := by
  suffices ∀ (k : ℕ) (M : ℤ) (xs : List ℤ),
      xs.length = k → (xs.length : ℤ) < M → elimListInv M xs (elimList M xs n) = n from
    this xs.length M xs rfl hM
  intro k
  induction k with
  | zero =>
    intro M xs hlen _
    cases xs with
    | nil => simp
    | cons => simp at hlen
  | succ k ih =>
    intro M xs hlen hM'
    cases xs with
    | nil => simp at hlen
    | cons x₁ rest =>
      obtain ⟨hy, hM_rec⟩ := elimList_step_hy hM'
      have hlen' : (rest.map (· - 1)).length = k := by simpa using hlen
      rw [elimList_cons, elimListInv_cons, isef_sef hy,
        ih (M - 1) (rest.map (· - 1)) hlen' hM_rec]

private lemma pairwise_map_sub_one {x₁ : ℤ} {rest : List ℤ}
    (hpair : (x₁ :: rest).Pairwise (· < ·)) :
    (rest.map (· - 1)).Pairwise (· < ·) := by
  rw [List.pairwise_cons] at hpair
  exact hpair.2.map _ fun _ _ hab ↦ sub_lt_sub_right hab 1

private lemma mem_map_sub_one_bounds {M x₁ : ℤ} {rest : List ℤ}
    (hpair : (x₁ :: rest).Pairwise (· < ·))
    (hmem : ∀ x ∈ x₁ :: rest, 1 ≤ x ∧ x ≤ M) :
    ∀ u ∈ rest.map (· - 1), 1 ≤ u ∧ u ≤ M - 1 := by
  rw [List.pairwise_cons] at hpair
  intro u hu
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
  have hx1 : x₁ < x := hpair.1 x hx
  have hx1_ge : 1 ≤ x₁ := (hmem x₁ List.mem_cons_self).1
  have hx_le : x ≤ M := (hmem x (List.mem_cons_of_mem _ hx)).2
  omega

/-- Under strictly increasing residue bounds `1 ≤ x ≤ M` and `xs.length < M`, `elimList M xs`
never decreases positive integer inputs. -/
theorem elimList_self_le {M : ℤ} {xs : List ℤ} (hpair : xs.Pairwise (· < ·))
    (hmem : ∀ x ∈ xs, 1 ≤ x ∧ x ≤ M) (hM : (xs.length : ℤ) < M) {n : ℤ} (hn : 1 ≤ n) :
    n ≤ elimList M xs n := by
  suffices ∀ (k : ℕ) (M : ℤ) (xs : List ℤ), xs.length = k →
      xs.Pairwise (· < ·) → (∀ x ∈ xs, 1 ≤ x ∧ x ≤ M) → (xs.length : ℤ) < M →
      n ≤ elimList M xs n from
    this xs.length M xs rfl hpair hmem hM
  intro k
  induction k with
  | zero =>
    intro M xs hlen _ _ _
    cases xs with
    | nil => simp
    | cons => simp at hlen
  | succ k ih =>
    intro M xs hlen hpair' hmem' hM'
    cases xs with
    | nil => simp at hlen
    | cons x₁ rest =>
      obtain ⟨hy, hM_rec⟩ := elimList_step_hy hM'
      have hlen' : (rest.map (· - 1)).length = k := by simpa using hlen
      have hq : n ≤ elimList (M - 1) (rest.map (· - 1)) n :=
        ih (M - 1) (rest.map (· - 1)) hlen' (pairwise_map_sub_one hpair')
          (mem_map_sub_one_bounds hpair' hmem') hM_rec
      have hx₁ : 1 ≤ x₁ ∧ x₁ ≤ M := hmem' x₁ List.mem_cons_self
      have hx₁' : x₁ ≤ (M - 1) + 1 := by omega
      have hstep := sef_self_le hy hx₁' (hn.trans hq)
      rw [elimList_cons]
      exact hq.trans hstep

/-- Under strictly increasing residue bounds `1 ≤ x ≤ M` and `xs.length < M`, `elimList M xs`
preserves positivity (`1 ≤ n`). -/
theorem elimList_one_le {M : ℤ} {xs : List ℤ} (hpair : xs.Pairwise (· < ·))
    (hmem : ∀ x ∈ xs, 1 ≤ x ∧ x ≤ M) (hM : (xs.length : ℤ) < M) {n : ℤ} (hn : 1 ≤ n) :
    1 ≤ elimList M xs n :=
  hn.trans (elimList_self_le hpair hmem hM hn)

private lemma sef_sub_dvd_iff {y x₁ x q : ℤ} (hy : 0 < y) (hx₁ : 1 ≤ x₁) (hx : x₁ < x)
    (hxM : x ≤ y + 1) :
    (y + 1 : ℤ) ∣ sef y (y - x₁) q - x ↔ y ∣ q - (x - 1) := by
  rw [sef_eq_ediv hy]
  set p : ℤ := ((y + 1) * q + (y - x₁)) / y
  have hlo : p * y ≤ (y + 1) * q + (y - x₁) := Int.ediv_mul_le _ hy.ne'
  have hhi : (y + 1) * q + (y - x₁) < (p + 1) * y := Int.lt_ediv_add_one_mul_self _ hy
  constructor
  · rintro ⟨k, hk⟩
    have hp : p = x + (y + 1) * k := by linarith
    rw [hp] at hlo hhi
    set m : ℤ := q - (x - 1) - k * y
    have hrem : (y + 1) * q + (y - x₁) - (x + (y + 1) * k) * y =
        (y + 1) * m + (x - x₁ - 1) := by
      have hm : q = m + (x - 1) + k * y := by linarith
      rw [hm]
      ring
    have hm_lo : 0 ≤ (y + 1) * m + (x - x₁ - 1) := by linarith
    have hm_hi : (y + 1) * m + (x - x₁ - 1) < y := by linarith
    have hm0 : m = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hm_neg | hm_pos
      · have hneg : (y + 1) * m ≤ -(y + 1) := by nlinarith
        omega
      · have hpos : y + 1 ≤ (y + 1) * m := by nlinarith
        omega
    exact ⟨k, by linarith⟩
  · rintro ⟨k, hk⟩
    have hq : q = x - 1 + k * y := by linarith
    have hnum : (y + 1) * q + (y - x₁) = (x + (y + 1) * k) * y + (x - x₁ - 1) := by
      rw [hq]
      ring
    have hp : p = x + (y + 1) * k := by
      dsimp only [p]
      rw [hnum, int_ediv_eq_iff hy]
      constructor <;> nlinarith
    exact ⟨k, by linarith⟩

/-- Image of `{n : ℤ | 1 ≤ n}` under `elimList M xs`: it equals precisely the positive integers
not congruent to any `x ∈ xs` modulo `M`. -/
theorem elimList_pos_image_eq {M : ℤ} {xs : List ℤ} (hpair : xs.Pairwise (· < ·))
    (hmem : ∀ x ∈ xs, 1 ≤ x ∧ x ≤ M) (hM : (xs.length : ℤ) < M) :
    elimList M xs '' {n : ℤ | 1 ≤ n} =
      {p : ℤ | 1 ≤ p ∧ ∀ x ∈ xs, ¬ (M ∣ p - x)} := by
  suffices ∀ (k : ℕ) (M : ℤ) (xs : List ℤ), xs.length = k →
      xs.Pairwise (· < ·) → (∀ x ∈ xs, 1 ≤ x ∧ x ≤ M) → (xs.length : ℤ) < M →
      elimList M xs '' {n : ℤ | 1 ≤ n} =
        {p : ℤ | 1 ≤ p ∧ ∀ x ∈ xs, ¬ (M ∣ p - x)} from
    this xs.length M xs rfl hpair hmem hM
  intro k
  induction k with
  | zero =>
    intro M xs hlen _ _ _
    cases xs with
    | nil => simp
    | cons => simp at hlen
  | succ k ih =>
    intro M xs hlen hpair' hmem' hM'
    cases xs with
    | nil => simp at hlen
    | cons x₁ rest =>
      obtain ⟨hy, hM_rec⟩ := elimList_step_hy hM'
      have hlen' : (rest.map (· - 1)).length = k := by simpa using hlen
      have ih_eq := ih (M - 1) (rest.map (· - 1)) hlen' (pairwise_map_sub_one hpair')
        (mem_map_sub_one_bounds hpair' hmem') hM_rec
      have hx₁ : 1 ≤ x₁ ∧ x₁ ≤ M := hmem' x₁ List.mem_cons_self
      have hfn : elimList M (x₁ :: rest) =
          sef (M - 1) (M - 1 - x₁) ∘ elimList (M - 1) (rest.map (· - 1)) := by
        ext n
        exact elimList_cons M x₁ rest n
      have hcomp : elimList M (x₁ :: rest) '' {n : ℤ | 1 ≤ n} =
          sef (M - 1) (M - 1 - x₁) ''
            {q : ℤ | 1 ≤ q ∧ ∀ u ∈ rest.map (· - 1), ¬ ((M - 1) ∣ q - u)} := by
        rw [hfn, Set.image_comp, ih_eq]
      rw [hcomp]
      ext p
      constructor
      · rintro ⟨q, ⟨hq1, hq_ndvd⟩, rfl⟩
        have hp1 : 1 ≤ sef (M - 1) (M - 1 - x₁) q := sef_one_le hy (by omega) hq1
        refine ⟨hp1, fun x hx ↦ ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx_rest
        · have himg : sef (M - 1) (M - 1 - x) q ∈
              sef (M - 1) (M - 1 - x) '' {n : ℤ | 1 ≤ n} := ⟨q, hq1, rfl⟩
          rw [sef_pos_image_eq hy hx₁.1 (by omega)] at himg
          simpa [sub_add_cancel] using himg.2
        · have hx1_lt : x₁ < x := (List.pairwise_cons.mp hpair').1 x hx_rest
          have hx_le : x ≤ M := (hmem' x (List.mem_cons_of_mem _ hx_rest)).2
          have hiff := sef_sub_dvd_iff (q := q) hy hx₁.1 hx1_lt (by omega)
          have hq_sub : ¬ ((M - 1) ∣ q - (x - 1)) :=
            hq_ndvd (x - 1) (List.mem_map.mpr ⟨x, hx_rest, rfl⟩)
          simpa [sub_add_cancel] using mt hiff.mp hq_sub
      · rintro ⟨hp1, hp_ndvd⟩
        have hp_x₁ : ¬ (((M - 1) + 1 : ℤ) ∣ p - x₁) := by
          simpa [sub_add_cancel] using hp_ndvd x₁ List.mem_cons_self
        have hmem_sef : p ∈ {r : ℤ | 1 ≤ r ∧ ¬ (((M - 1) + 1 : ℤ) ∣ r - x₁)} :=
          ⟨hp1, hp_x₁⟩
        rw [← sef_pos_image_eq hy hx₁.1 (by omega)] at hmem_sef
        obtain ⟨q, hq1, hqp⟩ := hmem_sef
        refine ⟨q, ⟨hq1, fun u hu ↦ ?_⟩, hqp⟩
        obtain ⟨x, hx_rest, rfl⟩ := List.mem_map.mp hu
        have hx1_lt : x₁ < x := (List.pairwise_cons.mp hpair').1 x hx_rest
        have hx_le : x ≤ M := (hmem' x (List.mem_cons_of_mem _ hx_rest)).2
        have hiff := sef_sub_dvd_iff (q := q) hy hx₁.1 hx1_lt (by omega)
        rw [hqp] at hiff
        have hpx : ¬ (M ∣ p - x) := hp_ndvd x (List.mem_cons_of_mem _ hx_rest)
        exact mt hiff.mpr (by simpa [sub_add_cancel] using hpx)

/-- `elimListInv M xs` is a right inverse to `elimList M xs` on
`{p : ℤ | 1 ≤ p ∧ ∀ x ∈ xs, ¬ (M ∣ p - x)}`. -/
theorem elimList_elimListInv_of_mem {M : ℤ} {xs : List ℤ} (hpair : xs.Pairwise (· < ·))
    (hmem : ∀ x ∈ xs, 1 ≤ x ∧ x ≤ M) (hM : (xs.length : ℤ) < M) {p : ℤ} (hp1 : 1 ≤ p)
    (hp : ∀ x ∈ xs, ¬ (M ∣ p - x)) :
    elimList M xs (elimListInv M xs p) = p := by
  have hp_img : p ∈ elimList M xs '' {n : ℤ | 1 ≤ n} := by
    rw [elimList_pos_image_eq hpair hmem hM]
    exact ⟨hp1, hp⟩
  obtain ⟨n, _, rfl⟩ := hp_img
  rw [elimListInv_elimList hM]

/-- Two-sided inverse relation between `elimListInv M xs` and `elimList M xs` on `{n : ℤ | 1 ≤ n}`
and `{p : ℤ | 1 ≤ p ∧ ∀ x ∈ xs, ¬ (M ∣ p - x)}`. -/
theorem elimList_pos_invOn {M : ℤ} {xs : List ℤ} (hpair : xs.Pairwise (· < ·))
    (hmem : ∀ x ∈ xs, 1 ≤ x ∧ x ≤ M) (hM : (xs.length : ℤ) < M) :
    Set.InvOn (elimListInv M xs) (elimList M xs) {n : ℤ | 1 ≤ n}
      {p : ℤ | 1 ≤ p ∧ ∀ x ∈ xs, ¬ (M ∣ p - x)} :=
  ⟨fun n _ ↦ elimListInv_elimList hM n,
    fun _ hp ↦ elimList_elimListInv_of_mem hpair hmem hM hp.1 hp.2⟩

/-- Bundled bijection `Set.BijOn` of `elimList M xs` from `{n : ℤ | 1 ≤ n}` onto
`{p : ℤ | 1 ≤ p ∧ ∀ x ∈ xs, ¬ (M ∣ p - x)}`. -/
theorem elimList_pos_bijOn {M : ℤ} {xs : List ℤ} (hpair : xs.Pairwise (· < ·))
    (hmem : ∀ x ∈ xs, 1 ≤ x ∧ x ≤ M) (hM : (xs.length : ℤ) < M) :
    Set.BijOn (elimList M xs) {n : ℤ | 1 ≤ n}
      {p : ℤ | 1 ≤ p ∧ ∀ x ∈ xs, ¬ (M ∣ p - x)} := by
  rw [← elimList_pos_image_eq hpair hmem hM]
  exact (elimList_strictMono hM).injective.injOn.bijOn_image

/-- Inverse bijection `elimListInv M xs` from `{p : ℤ | 1 ≤ p ∧ ∀ x ∈ xs, ¬ (M ∣ p - x)}` onto
`{n : ℤ | 1 ≤ n}`. -/
theorem elimListInv_pos_bijOn {M : ℤ} {xs : List ℤ} (hpair : xs.Pairwise (· < ·))
    (hmem : ∀ x ∈ xs, 1 ≤ x ∧ x ≤ M) (hM : (xs.length : ℤ) < M) :
    Set.BijOn (elimListInv M xs) {p : ℤ | 1 ≤ p ∧ ∀ x ∈ xs, ¬ (M ∣ p - x)}
      {n : ℤ | 1 ≤ n} := by
  refine (elimList_pos_invOn hpair hmem hM).symm.bijOn (fun p hp ↦ ?_)
    (elimList_pos_bijOn hpair hmem hM).mapsTo
  have hp_img : p ∈ elimList M xs '' {n : ℤ | 1 ≤ n} := by
    rw [elimList_pos_image_eq hpair hmem hM]
    exact hp
  obtain ⟨n, hn, rfl⟩ := hp_img
  rwa [elimListInv_elimList hM]

end ElimList

end Papers.«arxiv_2012_03052»
