module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md. Shariful Islam, Md. Robiul Islam, Md.
   Shorif Hossan, Md. Hasan Kibria, "Binomial Coefficients in a Row of Pascal's Triangle from
   Extension of Power of Eleven: Newton's Unfinished Work", arXiv:2005.14490 (v1),
   https://arxiv.org/abs/2005.14490v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic

/-!
# Foundations for Pascal's Triangle via Extended Powers of Eleven

Core definitions, decimal digit-block extraction, and central-binomial logarithmic inequalities
from Md. Shariful Islam, Md. Robiul Islam, Md. Shorif Hossan, and Md. Hasan Kibria,
*Binomial Coefficients in a Row of Pascal's Triangle from Extension of Power of Eleven:
Newton's Unfinished Work* (`arXiv:2005.14490v1`).

## Main declarations

- `Papers.arxiv_2005_14490.pascalEntry`: the `(n, k)` entry `Nat.choose n k` of Pascal's
  triangle.
- `Papers.arxiv_2005_14490.pascalRow`: the list of `n + 1` binomial coefficients in row `n`.
- `Papers.arxiv_2005_14490.zeroCount`: the number of inserted zeros
  `Θ(n) = ⌊log₁₀ (Nat.choose n (n / 2))⌋₊` required between `1` and `1` in `11`.
- `Papers.arxiv_2005_14490.elevenWithZeros` and `Papers.arxiv_2005_14490.extendedElevenBase`:
  the integer `1Θ1 = 10^(Θ + 1) + 1`.
- `Papers.arxiv_2005_14490.digitBlock`: extraction of the 1-indexed `r`-th block of `w`
  decimal digits from the right of a natural number.
- `Papers.arxiv_2005_14490.partialBinomSum`: the truncated base-`10^(θ + 1)` binomial sum
  `∑ j ∈ Finset.range r, Nat.choose n (n - j) * 10 ^ (j * (θ + 1))`.
- `Papers.arxiv_2005_14490.centralBinom_lt_ten_pow`,
  `Papers.arxiv_2005_14490.centralBinom_le_ten_pow_sub_one`,
  `Papers.arxiv_2005_14490.choose_le_centralBinom`, and
  `Papers.arxiv_2005_14490.ten_pow_le_centralBinom`: the four core inequalities governing the
  decimal width of row `n` of Pascal's triangle.

## Source correspondence

- `main.tex` Section II (, lines 143–256)
  and Section III (lines 257–365, Equations `(1)`–`(3)`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2005_14490

/-! ### Pascal's Triangle Rows and Entries -/

/-- The `(n, k)` entry of Pascal's triangle, given by the binomial coefficient `Nat.choose n k`. -/
def pascalEntry (n k : ℕ) : ℕ := Nat.choose n k

lemma pascalEntry_def (n k : ℕ) : pascalEntry n k = Nat.choose n k := rfl

@[simp]
lemma pascalEntry_zero_right (n : ℕ) : pascalEntry n 0 = 1 :=
  Nat.choose_zero_right n

@[simp]
lemma pascalEntry_self (n : ℕ) : pascalEntry n n = 1 :=
  Nat.choose_self n

@[simp]
lemma pascalEntry_succ_succ (n k : ℕ) :
    pascalEntry (n + 1) (k + 1) = pascalEntry n k + pascalEntry n (k + 1) :=
  Nat.choose_succ_succ n k

lemma pascalEntry_eq_zero_of_lt {n k : ℕ} (h : n < k) : pascalEntry n k = 0 :=
  Nat.choose_eq_zero_of_lt h

lemma pascalEntry_symm {n k : ℕ} (h : k ≤ n) : pascalEntry n (n - k) = pascalEntry n k :=
  Nat.choose_symm h

/-- Row `n` of Pascal's triangle (consisting of `n + 1` entries, indexed from `k = 0` to `n`). -/
def pascalRow (n : ℕ) : List ℕ :=
  (List.range (n + 1)).map (pascalEntry n)

lemma pascalRow_def (n : ℕ) : pascalRow n = (List.range (n + 1)).map (pascalEntry n) := rfl

@[simp]
lemma pascalRow_length (n : ℕ) : (pascalRow n).length = n + 1 := by
  simp [pascalRow]

@[simp]
lemma pascalRow_getElem (n k : ℕ) (hk : k < n + 1) :
    (pascalRow n)[k]'(by simp [hk]) = pascalEntry n k := by
  simp [pascalRow]

/-! ### Number of Inserted Zeros and Extended Base `1Θ1` -/

/-- The number of zeros `Θ(n) = ⌊log₁₀ (Nat.choose n (n / 2))⌋₊` inserted between `1` and `1`
in `11` so that each entry of row `n` of Pascal's triangle fits inside a block of `Θ(n) + 1`
decimal digits. -/
noncomputable def zeroCount (n : ℕ) : ℕ :=
  ⌊Real.logb 10 (Nat.choose n (n / 2) : ℝ)⌋₊

lemma zeroCount_def (n : ℕ) :
    zeroCount n = ⌊Real.logb 10 (Nat.choose n (n / 2) : ℝ)⌋₊ := rfl

/-- The real-logarithm floor definition of `zeroCount n` agrees with the discrete base-10
logarithm `Nat.log 10 (Nat.choose n (n / 2))`. -/
theorem zeroCount_eq_natLog (n : ℕ) : zeroCount n = Nat.log 10 (Nat.choose n (n / 2)) := by
  simpa [zeroCount] using Real.natFloor_logb_natCast 10 (Nat.choose n (n / 2))

/-- The real-logarithm floor `⌊log₁₀ (Nat.choose n (n / 2))⌋` in `ℤ` equals `zeroCount n`. -/
theorem zeroCount_eq_floor (n : ℕ) :
    (zeroCount n : ℤ) = ⌊Real.logb 10 (Nat.choose n (n / 2) : ℝ)⌋ := by
  have hnonneg : 0 ≤ Real.logb 10 (Nat.choose n (n / 2) : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.succ_le_of_lt (Nat.choose_pos
      (Nat.div_le_self n 2)))
  rw [eq_comm, Int.floor_eq_iff]
  exact ⟨Nat.floor_le hnonneg, by exact_mod_cast Nat.lt_floor_add_one _⟩

/-- The base-10 integer formed by inserting `θ` zeros between `1` and `1` in `11`, namely
`10^(θ + 1) + 1`. -/
def elevenWithZeros (θ : ℕ) : ℕ := 10 ^ (θ + 1) + 1

lemma elevenWithZeros_def (θ : ℕ) : elevenWithZeros θ = 10 ^ (θ + 1) + 1 := rfl

@[simp]
lemma elevenWithZeros_zero : elevenWithZeros 0 = 11 := rfl

@[simp]
lemma elevenWithZeros_one : elevenWithZeros 1 = 101 := rfl

@[simp]
lemma elevenWithZeros_two : elevenWithZeros 2 = 1001 := rfl

/-- The extended base `1Θ1 = 10^(Θ(n) + 1) + 1` associated with row `n` of Pascal's triangle. -/
noncomputable def extendedElevenBase (n : ℕ) : ℕ :=
  elevenWithZeros (zeroCount n)

lemma extendedElevenBase_def (n : ℕ) :
    extendedElevenBase n = 10 ^ (zeroCount n + 1) + 1 := rfl

/-- The `n`-th power of `1Θ1` equals `(10^(Θ(n) + 1) + 1)^n`. -/
theorem extendedElevenBase_pow (n : ℕ) :
    extendedElevenBase n ^ n = (10 ^ (zeroCount n + 1) + 1) ^ n := rfl

/-! ### Core Central-Binomial and Base-10 Inequalities -/

/-- Every binomial coefficient in row `n` is bounded above by the central binomial coefficient
`Nat.choose n (n / 2)`. -/
theorem choose_le_centralBinom (n r : ℕ) : Nat.choose n r ≤ Nat.choose n (n / 2) :=
  Nat.choose_le_middle r n

/-- Lower power-of-ten bound: `10^(Θ(n)) ≤ Nat.choose n (n / 2)`. -/
theorem ten_pow_le_centralBinom (n : ℕ) : 10 ^ zeroCount n ≤ Nat.choose n (n / 2) := by
  rw [zeroCount_eq_natLog]
  exact Nat.pow_log_le_self 10 (Nat.ne_of_gt (Nat.choose_pos (Nat.div_le_self n 2)))

/-- Strict upper power-of-ten bound: `Nat.choose n (n / 2) < 10^(Θ(n) + 1)`. -/
theorem centralBinom_lt_ten_pow (n : ℕ) : Nat.choose n (n / 2) < 10 ^ (zeroCount n + 1) := by
  rw [zeroCount_eq_natLog]
  exact Nat.lt_pow_succ_log_self (by decide : 1 < 10) _

/-- Inclusive upper bound: `Nat.choose n (n / 2) ≤ 10^(Θ(n) + 1) - 1`. -/
theorem centralBinom_le_ten_pow_sub_one (n : ℕ) :
    Nat.choose n (n / 2) ≤ 10 ^ (zeroCount n + 1) - 1 :=
  Nat.le_sub_one_of_lt (centralBinom_lt_ten_pow n)

/-- The block width `Θ(n) + 1` equals the number of base-10 digits of the central binomial
coefficient `Nat.choose n (n / 2)`. -/
theorem zeroCount_succ_eq_digits_length (n : ℕ) :
    zeroCount n + 1 = (Nat.digits 10 (Nat.choose n (n / 2))).length := by
  rw [zeroCount_eq_natLog,
    Nat.length_digits 10 _ (by decide) (Nat.ne_of_gt (Nat.choose_pos (Nat.div_le_self n 2)))]

/-! ### Decimal Digit-Block Extraction and Partial Binomial Sums -/

/-- The 1-indexed `r`-th block of `w` decimal digits from the right of a natural number `N`,
defined as `(N / 10 ^ ((r - 1) * w)) % 10 ^ w`. -/
def digitBlock (w N r : ℕ) : ℕ :=
  (N / 10 ^ ((r - 1) * w)) % 10 ^ w

lemma digitBlock_def (w N r : ℕ) :
    digitBlock w N r = (N / 10 ^ ((r - 1) * w)) % 10 ^ w := rfl

lemma digitBlock_eq_mod_div (w N r : ℕ) (hr : 1 ≤ r) :
    digitBlock w N r = (N % 10 ^ (r * w)) / 10 ^ ((r - 1) * w) := by
  have hsplit : r * w = (r - 1) * w + w := by
    calc
      r * w = (r - 1 + 1) * w := by rw [Nat.sub_add_cancel hr]
      _ = (r - 1) * w + w := by ring
  rw [digitBlock_def, hsplit, pow_add, Nat.mod_mul_right_div_self]

private lemma ofDigits_take_eq_mod (b w : ℕ) (hb : 1 < b) :
    ∀ l : List ℕ, (∀ d ∈ l, d < b) → Nat.ofDigits b (l.take w) = Nat.ofDigits b l % b ^ w := by
  induction w with
  | zero =>
    intro l _
    simp [Nat.ofDigits_nil, Nat.mod_one]
  | succ w ih =>
    intro l hl
    cases l with
    | nil =>
      simp [Nat.ofDigits_nil]
    | cons d tl =>
      have hd : d < b := hl d (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, x < b := fun x hx => hl x (List.mem_cons_of_mem d hx)
      simp only [List.take_succ_cons, Nat.ofDigits_cons, ih tl htl]
      have hmod :
          (d + b * Nat.ofDigits b tl) % (b * b ^ w) =
            d + b * (Nat.ofDigits b tl % b ^ w) := by
        have h1 : d + b * Nat.ofDigits b tl =
            b * b ^ w * (Nat.ofDigits b tl / b ^ w) + (d + b * (Nat.ofDigits b tl % b ^ w)) := by
          have hdiv := Nat.div_add_mod (Nat.ofDigits b tl) (b ^ w)
          calc
            d + b * Nat.ofDigits b tl =
                d + b * (b ^ w * (Nat.ofDigits b tl / b ^ w) + Nat.ofDigits b tl % b ^ w) := by
              rw [hdiv]
            _ = b * b ^ w * (Nat.ofDigits b tl / b ^ w) +
                (d + b * (Nat.ofDigits b tl % b ^ w)) := by ring
        have hlt : d + b * (Nat.ofDigits b tl % b ^ w) < b * b ^ w := by
          have hbpos : 0 < b ^ w := pow_pos (Nat.zero_lt_of_lt hb) w
          calc
            d + b * (Nat.ofDigits b tl % b ^ w) < b + b * (Nat.ofDigits b tl % b ^ w) :=
              Nat.add_lt_add_right hd _
            _ ≤ b + b * (b ^ w - 1) :=
              Nat.add_le_add_left (Nat.mul_le_mul_left b
                (Nat.le_sub_one_of_lt (Nat.mod_lt _ hbpos))) b
            _ = b * b ^ w := by
              rw [Nat.mul_sub_left_distrib, Nat.mul_one,
                Nat.add_sub_of_le (Nat.le_mul_of_pos_right b hbpos)]
        rw [h1, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt]
      rw [pow_succ', hmod]

private lemma ofDigits_drop_eq_div (b k : ℕ) (hb : 1 < b) :
    ∀ l : List ℕ, (∀ d ∈ l, d < b) → Nat.ofDigits b (l.drop k) = Nat.ofDigits b l / b ^ k := by
  induction k with
  | zero =>
    intro l _
    simp
  | succ k ih =>
    intro l hl
    cases l with
    | nil =>
      simp [Nat.ofDigits_nil]
    | cons d tl =>
      have hd : d < b := hl d (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, x < b := fun x hx => hl x (List.mem_cons_of_mem d hx)
      simp only [List.drop_succ_cons, ih tl htl, Nat.ofDigits_cons, pow_succ',
        ← Nat.div_div_eq_div_mul]
      congr 1
      rw [mul_comm, Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt hb), Nat.div_eq_of_lt hd,
        zero_add]

/-- Extracting `digitBlock w N r` agrees with slicing `w` decimal digits starting at offset
`(r - 1) * w` from the least-significant end of `Nat.digits 10 N` and evaluating in base `10`. -/
theorem digitBlock_eq_ofDigits (w N r : ℕ) :
    digitBlock w N r =
      Nat.ofDigits 10 (((Nat.digits 10 N).drop ((r - 1) * w)).take w) := by
  have hb : 1 < 10 := by decide
  have hl : ∀ d ∈ Nat.digits 10 N, d < 10 := fun d hd => Nat.digits_lt_base hb hd
  rw [ofDigits_take_eq_mod 10 w hb _ (fun d hd => hl d (List.mem_of_mem_drop hd)),
    ofDigits_drop_eq_div 10 ((r - 1) * w) hb _ hl, Nat.ofDigits_digits, digitBlock_def]

/-- The partial sum of the lowest `r` terms in the base-`10^(θ + 1)` binomial expansion of
`(10^(θ + 1) + 1)^n`:
`∑ j ∈ Finset.range r, Nat.choose n (n - j) * 10 ^ (j * (θ + 1))`. -/
def partialBinomSum (n θ r : ℕ) : ℕ :=
  ∑ j ∈ Finset.range r, Nat.choose n (n - j) * 10 ^ (j * (θ + 1))

lemma partialBinomSum_def (n θ r : ℕ) :
    partialBinomSum n θ r =
      ∑ j ∈ Finset.range r, Nat.choose n (n - j) * 10 ^ (j * (θ + 1)) := rfl

@[simp]
lemma partialBinomSum_zero (n θ : ℕ) : partialBinomSum n θ 0 = 0 := by
  simp [partialBinomSum]

lemma partialBinomSum_succ (n θ r : ℕ) :
    partialBinomSum n θ (r + 1) =
      Nat.choose n (n - r) * 10 ^ (r * (θ + 1)) + partialBinomSum n θ r := by
  rw [partialBinomSum, Finset.sum_range_succ, add_comm, partialBinomSum]

/-- When `r = n + 1`, the partial binomial sum equals `(10^(θ + 1) + 1)^n`. -/
theorem partialBinomSum_eq_pow (n θ : ℕ) :
    partialBinomSum n θ (n + 1) = (10 ^ (θ + 1) + 1) ^ n := by
  rw [partialBinomSum_def, add_pow]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp [Nat.choose_symm hjle, mul_add, pow_add, pow_mul]
  ring

end Papers.arxiv_2005_14490
