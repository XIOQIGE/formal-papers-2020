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

public import «Papers».arxiv_2005_14490.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic

/-!
# Main Theorems: Generating Rows of Pascal's Triangle from `(1Θ1)^n`

Formalization of Lemma 1, Proposition 1,
Corollary 1, Corollary 2, and Theorem 1 from
Md. Shariful Islam, Md. Robiul Islam, Md. Shorif Hossan, and Md. Hasan Kibria,
*Binomial Coefficients in a Row of Pascal's Triangle from Extension of Power of Eleven:
Newton's Unfinished Work* (`arXiv:2005.14490v1`).

## Main declarations

- `Papers.arxiv_2005_14490.lemma1_partialBinomSum_lt`: Lemma 1, bounding
  the truncated base-`10^(Θ + 1)` binomial sum strictly below `10^(r * (Θ + 1))`.
- `Papers.arxiv_2005_14490.proposition1_pow_mod_eq`: Proposition 1,
  identifying `(10^(Θ + 1) + 1)^n mod 10^(r * (Θ + 1))` with the truncated binomial sum.
- `Papers.arxiv_2005_14490.corollary1_digits_length_le`: Corollary 1,
  showing the truncated binomial sum has at most `r * (Θ + 1)` decimal digits.
- `Papers.arxiv_2005_14490.corollary2_leftmost_digits`: Corollary 2,
  showing the leftmost `Θ + 1` digits of the `r`-block truncated sum equal `Nat.choose n (r - 1)`.
- `Papers.arxiv_2005_14490.theorem1_digitBlock_eq_choose`,
  `Papers.arxiv_2005_14490.theorem1_digitBlock_ofDigits_eq_choose`, and
  `Papers.arxiv_2005_14490.theorem1_pascalRow_eq_digitBlocks`: Main Theorem (`main.tex:458–463`),
  proving that the `r`-th block of `Θ + 1` decimal digits from the right of `(1Θ1)^n` equals
  `Nat.choose n (r - 1)` and that partitioning `(1Θ1)^n` into blocks of width `Θ + 1` recovers
  the entire `(n + 1)`-th row of Pascal's triangle.

## Source correspondence

- `main.tex` Section III (lines 367–463): Lemma 1, Proposition 1, Corollary 1,
  Corollary 2, and Theorem 1.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2005_14490

private lemma geom_sum_mul_sub_one (b r : ℕ) (hb : 1 ≤ b) :
    (∑ j ∈ Finset.range r, b ^ j) * (b - 1) = b ^ r - 1 := by
  induction r with
  | zero =>
    simp
  | succ r ih =>
    rw [Finset.sum_range_succ, add_mul, ih, Nat.mul_sub_left_distrib, mul_one,
      mul_comm (b ^ r) b, ← pow_succ']
    have h1 : 1 ≤ b ^ r := one_le_pow₀ hb
    have h2 : b ^ r ≤ b ^ (r + 1) := by
      rw [pow_succ']
      exact Nat.le_mul_of_pos_left _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hb)
    omega

/-! ### Lemma 1 -/

/-- **Lemma 1** (, `main.tex:367–392`):
For all `n, r : ℕ` (in particular `0 ≤ r ≤ n` as stated in the paper, and also `r = n + 1`),
the partial base-`10^(Θ(n) + 1)` binomial sum is strictly less than `10^(r * (Θ(n) + 1))`. -/
theorem lemma1_partialBinomSum_lt (n r : ℕ) :
    partialBinomSum n (zeroCount n) r < 10 ^ (r * (zeroCount n + 1)) := by
  set θ := zeroCount n
  set b := 10 ^ (θ + 1)
  have hb1 : 1 ≤ b := Nat.one_le_pow (θ + 1) 10 (by decide)
  have hb10 : 10 ≤ b := by
    simpa [b] using Nat.pow_le_pow_right (by decide : 1 ≤ 10) (Nat.le_add_left 1 θ)
  have hbsub_pos : 0 < b - 1 := by omega
  have hsum_le :
      partialBinomSum n θ r ≤ Nat.choose n (n / 2) * ∑ j ∈ Finset.range r, b ^ j := by
    rw [partialBinomSum_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hpow : 10 ^ (j * (θ + 1)) = b ^ j := by
      dsimp [b]
      rw [← pow_mul, mul_comm]
    rw [hpow]
    exact Nat.mul_le_mul_right (b ^ j) (choose_le_centralBinom n (n - j))
  have hmul_lt :
      partialBinomSum n θ r * (b - 1) < b ^ r * (b - 1) := by
    calc
      partialBinomSum n θ r * (b - 1)
          ≤ (Nat.choose n (n / 2) * ∑ j ∈ Finset.range r, b ^ j) * (b - 1) :=
        Nat.mul_le_mul_right (b - 1) hsum_le
      _ = Nat.choose n (n / 2) * ((∑ j ∈ Finset.range r, b ^ j) * (b - 1)) := by
        ring
      _ = Nat.choose n (n / 2) * (b ^ r - 1) := by
        rw [geom_sum_mul_sub_one b r hb1]
      _ ≤ (b - 1) * (b ^ r - 1) :=
        Nat.mul_le_mul_right (b ^ r - 1) (centralBinom_le_ten_pow_sub_one n)
      _ < (b - 1) * b ^ r :=
        Nat.mul_lt_mul_of_pos_left
          (Nat.sub_lt (pow_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hb1) r) Nat.zero_lt_one)
          hbsub_pos
      _ = b ^ r * (b - 1) := by
        ring
  have hlt_br : partialBinomSum n θ r < b ^ r :=
    Nat.lt_of_mul_lt_mul_right hmul_lt
  have hbr : b ^ r = 10 ^ (r * (θ + 1)) := by
    dsimp [b]
    rw [← pow_mul, mul_comm]
  rwa [hbr] at hlt_br

/-! ### Proposition 1 -/

/-- **Proposition 1** (, `main.tex:394–420`):
For all `n, r : ℕ` with `r ≤ n + 1` (covering all `0 ≤ r ≤ n` in the paper as well as `r = n + 1`),
the remainder of `(10^(Θ(n) + 1) + 1)^n` modulo `10^(r * (Θ(n) + 1))` equals the partial
binomial sum `partialBinomSum n (zeroCount n) r`. -/
theorem proposition1_pow_mod_eq (n r : ℕ) (hr : r ≤ n + 1) :
    extendedElevenBase n ^ n % 10 ^ (r * (zeroCount n + 1)) =
      partialBinomSum n (zeroCount n) r := by
  set θ := zeroCount n
  rw [extendedElevenBase_pow, ← partialBinomSum_eq_pow n θ, partialBinomSum_def]
  rw [← Finset.sum_range_add_sum_Ico _ hr]
  have hdvd :
      10 ^ (r * (θ + 1)) ∣
        ∑ j ∈ Finset.Ico r (n + 1), Nat.choose n (n - j) * 10 ^ (j * (θ + 1)) := by
    refine Finset.dvd_sum fun j hj => ?_
    have hrj : r ≤ j := (Finset.mem_Ico.mp hj).1
    exact dvd_mul_of_dvd_right
      (pow_dvd_pow 10 (Nat.mul_le_mul_right (θ + 1) hrj)) _
  rcases hdvd with ⟨q, hq⟩
  rw [hq, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (lemma1_partialBinomSum_lt n r)

/-! ### Corollary 1 and Corollary 2 -/

/-- **Corollary 1** (, `main.tex:422–429`, numerical bound):
For `r ≤ n + 1`, the partial binomial sum `partialBinomSum n (zeroCount n) r` is strictly less
than `10^(r * (Θ(n) + 1))`. -/
theorem corollary1_partialBinomSum_lt (n r : ℕ) (hr : r ≤ n + 1) :
    partialBinomSum n (zeroCount n) r < 10 ^ (r * (zeroCount n + 1)) := by
  rw [← proposition1_pow_mod_eq n r hr]
  exact Nat.mod_lt _ (pow_pos (by decide : 0 < 10) _)

/-- **Corollary 1** (, `main.tex:422–429`, digit-length form):
The integer `partialBinomSum n (zeroCount n) r` has at most `r * (Θ(n) + 1)` decimal digits. -/
theorem corollary1_digits_length_le (n r : ℕ) :
    (Nat.digits 10 (partialBinomSum n (zeroCount n) r)).length ≤ r * (zeroCount n + 1) :=
  (Nat.digits_length_le_iff (by decide : 1 < 10) _).mpr (lemma1_partialBinomSum_lt n r)

/-- **Corollary 2** (, `main.tex:431–456`):
For `1 ≤ r ≤ n + 1`, the leftmost `Θ(n) + 1` digits of the `r * (Θ(n) + 1)`-digit block
`partialBinomSum n (zeroCount n) r` (obtained by integer division by `10^((r - 1) * (Θ(n) + 1))`)
equal `Nat.choose n (r - 1)`. -/
theorem corollary2_leftmost_digits (n r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ n + 1) :
    partialBinomSum n (zeroCount n) r / 10 ^ ((r - 1) * (zeroCount n + 1)) =
      Nat.choose n (r - 1) := by
  set θ := zeroCount n
  have hr_eq : r = (r - 1) + 1 := (Nat.sub_add_cancel hr1).symm
  have hrem_lt : partialBinomSum n θ (r - 1) < 10 ^ ((r - 1) * (θ + 1)) :=
    lemma1_partialBinomSum_lt n (r - 1)
  have hpow_pos : 0 < 10 ^ ((r - 1) * (θ + 1)) := pow_pos (by decide : 0 < 10) _
  have hsymm : Nat.choose n (n - (r - 1)) = Nat.choose n (r - 1) :=
    Nat.choose_symm (by omega)
  conv_lhs => rw [hr_eq, partialBinomSum_succ]
  simp only [Nat.add_sub_cancel]
  rw [mul_comm (Nat.choose n (n - (r - 1))), Nat.mul_add_div hpow_pos,
    Nat.div_eq_of_lt hrem_lt, add_zero, hsymm]

/-- Base-10 digit-list version of **Corollary 2**: dropping the rightmost
`(r - 1) * (Θ(n) + 1)` digits of `Nat.digits 10 (partialBinomSum n (zeroCount n) r)` evaluates in
base `10` to `Nat.choose n (r - 1)`. -/
theorem corollary2_leftmost_digits_ofDigits (n r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ n + 1) :
    Nat.ofDigits 10
        ((Nat.digits 10 (partialBinomSum n (zeroCount n) r)).drop
          ((r - 1) * (zeroCount n + 1))) =
      Nat.choose n (r - 1) := by
  have hlen :
      ((Nat.digits 10 (partialBinomSum n (zeroCount n) r)).drop
        ((r - 1) * (zeroCount n + 1))).length ≤ zeroCount n + 1 := by
    rw [List.length_drop]
    have hle := corollary1_digits_length_le n r
    have hsplit : r * (zeroCount n + 1) = (r - 1) * (zeroCount n + 1) + (zeroCount n + 1) := by
      calc
        r * (zeroCount n + 1) = (r - 1 + 1) * (zeroCount n + 1) := by
          rw [Nat.sub_add_cancel hr1]
        _ = (r - 1) * (zeroCount n + 1) + (zeroCount n + 1) := by ring
    omega
  rw [← List.take_of_length_le hlen, ← digitBlock_eq_ofDigits, digitBlock_def,
    corollary2_leftmost_digits n r hr1 hr2]
  exact Nat.mod_eq_of_lt
    (Nat.lt_of_le_of_lt (choose_le_centralBinom n (r - 1)) (centralBinom_lt_ten_pow n))

/-! ### Main Theorem (`main.tex:458–463`) -/

/-- **Main Theorem** (`main.tex:458–463`):
For every `n : ℕ` and every 1-indexed block position `r ≥ 1`, the `r`-th block of `Θ(n) + 1`
decimal digits from the right of `(1Θ1)^n` equals the binomial coefficient `Nat.choose n (r - 1)`,
where `Θ(n) = ⌊log₁₀ (Nat.choose n (n / 2))⌋₊`. -/
theorem theorem1_digitBlock_eq_choose (n r : ℕ) (hr : 1 ≤ r) :
    digitBlock (zeroCount n + 1) (extendedElevenBase n ^ n) r = Nat.choose n (r - 1) := by
  set θ := zeroCount n
  by_cases hr2 : r ≤ n + 1
  · rw [digitBlock_eq_mod_div (θ + 1) _ r hr, proposition1_pow_mod_eq n r hr2,
      corollary2_leftmost_digits n r hr hr2]
  · have hgt : n + 1 ≤ r - 1 := by omega
    have hpow_lt : extendedElevenBase n ^ n < 10 ^ ((r - 1) * (θ + 1)) := by
      calc
        extendedElevenBase n ^ n = partialBinomSum n θ (n + 1) :=
          (partialBinomSum_eq_pow n θ).symm
        _ < 10 ^ ((n + 1) * (θ + 1)) := lemma1_partialBinomSum_lt n (n + 1)
        _ ≤ 10 ^ ((r - 1) * (θ + 1)) :=
          Nat.pow_le_pow_right (by decide : 1 ≤ 10) (Nat.mul_le_mul_right (θ + 1) hgt)
    rw [digitBlock_def, Nat.div_eq_of_lt hpow_lt, Nat.zero_mod,
      Nat.choose_eq_zero_of_lt (by omega)]

/-- **Main Theorem** (`main.tex:458–463`, `Nat.digits 10` slice formulation):
Slicing the `r`-th block of `Θ(n) + 1` decimal digits from the least-significant end of
`Nat.digits 10 ((1Θ1)^n)` and evaluating in base `10` yields `Nat.choose n (r - 1)`. -/
theorem theorem1_digitBlock_ofDigits_eq_choose (n r : ℕ) (hr : 1 ≤ r) :
    Nat.ofDigits 10
        (((Nat.digits 10 (extendedElevenBase n ^ n)).drop ((r - 1) * (zeroCount n + 1))).take
          (zeroCount n + 1)) =
      Nat.choose n (r - 1) := by
  rw [← digitBlock_eq_ofDigits, theorem1_digitBlock_eq_choose n r hr]

/-- **Full-Row Generation of Pascal's Triangle** (`main.tex:462–463`):
Partitioning the decimal digits of `(1Θ1)^n` from the right into the `n + 1` blocks of width
`Θ(n) + 1` (indexed `r = k + 1` for `k = 0, …, n`) generates the entire `(n + 1)`-th row
`[Nat.choose n 0, Nat.choose n 1, …, Nat.choose n n]` of Pascal's triangle. -/
theorem theorem1_pascalRow_eq_digitBlocks (n : ℕ) :
    (List.range (n + 1)).map
        (fun k => digitBlock (zeroCount n + 1) (extendedElevenBase n ^ n) (k + 1)) =
      pascalRow n := by
  rw [pascalRow_def]
  refine List.map_congr_left fun k _ => ?_
  rw [theorem1_digitBlock_eq_choose n (k + 1) (by omega), Nat.add_sub_cancel, pascalEntry_def]

end Papers.arxiv_2005_14490
