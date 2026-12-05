module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mizan R. Khan, Riaz R. Khan, "To count
   clean triangles we count on $imph(n)$", arXiv:2012.11081, https://arxiv.org/abs/2012.11081.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_11081.CleanTriangleBurnside
public import Papers.arxiv_2012_11081.ImphFunction
public import Papers.arxiv_2012_11081.QuadraticCongruences

import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic

/-!
# Main Counting Formula for Clean Lattice Triangles (Section 3.4)

This module formalizes Section 3.4 ("Putting the pieces together") of Mizan R. Khan and Riaz R.
Khan, *"To count clean triangles we count on $imph(n)$"* (`arXiv:2012.11081`), combining
`CleanTriangleBurnside`, `QuadraticCongruences`, and `ImphFunction` under standard Lean axioms.

## Main declarations

* `cleanTriangleCount_odd_case_i`, `cleanTriangleCount_odd_case_i_mul`:
  for odd `n` with `9 ∣ n` or some prime `p ∣ n` satisfying `p ≡ 5 [MOD 6]`,
  `𝒯(n) = (imph n + 3) / 6`.
* `cleanTriangleCount_odd_case_ii`, `cleanTriangleCount_odd_case_ii_mul`:
  for odd `n` with `3 ∣ n`, `¬ 9 ∣ n`, and all other prime factors `p ≡ 1 [MOD 6]`,
  `𝒯(n) = (imph n + 2 ^ ω(n) + 3) / 6`.
* `cleanTriangleCount_odd_case_iii`, `cleanTriangleCount_odd_case_iii_mul`:
  for odd `n` with all prime factors `p ≡ 1 [MOD 6]`,
  `𝒯(n) = (imph n + 2 ^ (ω(n) + 1) + 3) / 6`.
* `cleanTriangleCount_odd`, `cleanTriangleCount_odd_bounds`, `cleanTriangleCount_sub_imph_bound`:
  complete three-case classification for odd `n` and sandwich bounds `imph n ≤ 6 * 𝒯(n) ≤
  imph n + 2 * 2 ^ ω(n) + 3` for all `n`.
* `cleanTriangleCount_one` .. `cleanTriangleCount_twentyone`: explicit evaluations covering even
  `n` and all three odd cases.
* `erratum_nine_not_dvd_counterexample`, `erratum_one_Ico_counterexample`: compiling
  counterexamples witnessing the omitted `9 ∤ n` condition in Case (ii) and the `1 ≤ x < n`
  indexing edge case at `n = 1`.

## Source correspondence

* `main.tex` (`arXiv:2012.11081`, Section 3.4):
  - Main Theorem, Case (i) (`main.tex:428-431`): `cleanTriangleCount_odd_case_i`,
    `cleanTriangleCount_odd_case_i_mul`.
  - Main Theorem, Case (ii) (`main.tex:432-435`): `cleanTriangleCount_odd_case_ii`,
    `cleanTriangleCount_odd_case_ii_mul`, `cleanTriangleCount_odd_case_ii_omega`.
  - Main Theorem, Case (iii) (`main.tex:436-439`): `cleanTriangleCount_odd_case_iii`,
    `cleanTriangleCount_odd_case_iii_mul`, `cleanTriangleCount_odd_case_iii_omega`.

## Formalization Notes

* `main.tex:432` omits the condition `9 ∤ n` (`n ≢ 0 [MOD 9]`) required in Lemma
   Case (ii) (`main.tex:389`). Witnessed by
  `erratum_nine_not_dvd_counterexample` at `n = 9`.
* `main.tex:369, 387, 400` write `1 ≤ x < n`, which yields the empty set (`0`) at `n = 1` instead
  of `2 ^ ω(1) = 1` and `IP(1) = {1}`. Witnessed by `erratum_one_Ico_counterexample` at `n = 1`.
-/

public section

namespace Papers.arxiv_2012_11081

/-! ### Main Counting Theorem (`main.tex:425-441`) -/

section MainTheorem

/-- Main Theorem, Case (i) in `ℕ` (`main.tex:428-431`): if `n` is odd and `9 ∣ n` or `n` has a
prime divisor `p ≡ 5 [MOD 6]`, then `6 * 𝒯(n) = imph n + 3`. -/
theorem cleanTriangleCount_odd_case_i_mul {n : ℕ} (hn : Odd n)
    (h : 9 ∣ n ∨ ∃ p ∈ n.primeFactors, p % 6 = 5) :
    6 * cleanTriangleCount n = imph n + 3 := by
  rw [six_mul_cleanTriangleCount_eq hn, card_sq_eq_one_ipFinset_odd hn,
    card_quadCong_ipFinset_odd_case_iii hn h]

/-- Main Theorem, Case (i) in `ℚ` (`main.tex:428-431`): if `n` is odd and `9 ∣ n` or `n` has a
prime divisor `p ≡ 5 [MOD 6]`, then `(𝒯(n) : ℚ) = (imph n + 3 : ℚ) / 6`. -/
theorem cleanTriangleCount_odd_case_i {n : ℕ} (hn : Odd n)
    (h : 9 ∣ n ∨ ∃ p ∈ n.primeFactors, p % 6 = 5) :
    (cleanTriangleCount n : ℚ) = (imph n + 3 : ℚ) / 6 := by
  have hmul := congrArg (Nat.cast (R := ℚ)) (cleanTriangleCount_odd_case_i_mul hn h)
  push_cast at hmul
  linarith

/-- Main Theorem, Case (ii) in `ℕ` (`main.tex:432-435`, with `¬ 9 ∣ n` per `main.tex:389`): if `n`
is odd with `3 ∣ n`, `¬ 9 ∣ n`, and every prime divisor `p ≠ 3` of `n` satisfies `p ≡ 1 [MOD 6]`,
then `6 * 𝒯(n) = imph n + 2 ^ n.primeFactors.card + 3`. -/
theorem cleanTriangleCount_odd_case_ii_mul {n : ℕ} (hn : Odd n)
    (h3 : 3 ∣ n) (h9 : ¬ 9 ∣ n) (h : ∀ p ∈ n.primeFactors, p ≠ 3 → p % 6 = 1) :
    6 * cleanTriangleCount n = imph n + 2 ^ n.primeFactors.card + 3 := by
  have hpos : 1 ≤ n.primeFactors.card :=
    Finset.card_pos.mpr ⟨3, Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hn.pos.ne'⟩⟩
  have hpow : 2 * 2 ^ (n.primeFactors.card - 1) = 2 ^ n.primeFactors.card := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hpos]
  rw [six_mul_cleanTriangleCount_eq hn, card_sq_eq_one_ipFinset_odd hn,
    card_quadCong_ipFinset_odd_case_ii hn h3 h9 h, hpow]
  ring

/-- Main Theorem, Case (ii) in `ℚ` (`main.tex:432-435`, with `¬ 9 ∣ n` per `main.tex:389`): if `n`
is odd with `3 ∣ n`, `¬ 9 ∣ n`, and every prime divisor `p ≠ 3` of `n` satisfies `p ≡ 1 [MOD 6]`,
then `(𝒯(n) : ℚ) = (imph n + 2 ^ n.primeFactors.card + 3 : ℚ) / 6`. -/
theorem cleanTriangleCount_odd_case_ii {n : ℕ} (hn : Odd n)
    (h3 : 3 ∣ n) (h9 : ¬ 9 ∣ n) (h : ∀ p ∈ n.primeFactors, p ≠ 3 → p % 6 = 1) :
    (cleanTriangleCount n : ℚ) = (imph n + 2 ^ n.primeFactors.card + 3 : ℚ) / 6 := by
  have hmul := congrArg (Nat.cast (R := ℚ)) (cleanTriangleCount_odd_case_ii_mul hn h3 h9 h)
  push_cast at hmul
  linarith

/-- `ArithmeticFunction.cardDistinctFactors` (`ω`) formulation of Case (ii) (`main.tex:432-435`). -/
theorem cleanTriangleCount_odd_case_ii_omega {n : ℕ} (hn : Odd n)
    (h3 : 3 ∣ n) (h9 : ¬ 9 ∣ n) (h : ∀ p ∈ n.primeFactors, p ≠ 3 → p % 6 = 1) :
    (cleanTriangleCount n : ℚ) =
      (imph n + 2 ^ ArithmeticFunction.cardDistinctFactors n + 3 : ℚ) / 6 := by
  rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]
  exact cleanTriangleCount_odd_case_ii hn h3 h9 h

/-- Main Theorem, Case (iii) in `ℕ` (`main.tex:436-439`): if `n` is odd and every prime divisor
`p` of `n` satisfies `p ≡ 1 [MOD 6]`, then
`6 * 𝒯(n) = imph n + 2 ^ (n.primeFactors.card + 1) + 3`. -/
theorem cleanTriangleCount_odd_case_iii_mul {n : ℕ} (hn : Odd n)
    (h : ∀ p ∈ n.primeFactors, p % 6 = 1) :
    6 * cleanTriangleCount n = imph n + 2 ^ (n.primeFactors.card + 1) + 3 := by
  have hpow : 2 * 2 ^ n.primeFactors.card = 2 ^ (n.primeFactors.card + 1) := by
    rw [mul_comm, ← pow_succ]
  rw [six_mul_cleanTriangleCount_eq hn, card_sq_eq_one_ipFinset_odd hn,
    card_quadCong_ipFinset_odd_case_i hn h, hpow]
  ring

/-- Main Theorem, Case (iii) in `ℚ` (`main.tex:436-439`): if `n` is odd and every prime divisor
`p` of `n` satisfies `p ≡ 1 [MOD 6]`, then
`(𝒯(n) : ℚ) = (imph n + 2 ^ (n.primeFactors.card + 1) + 3 : ℚ) / 6`. -/
theorem cleanTriangleCount_odd_case_iii {n : ℕ} (hn : Odd n)
    (h : ∀ p ∈ n.primeFactors, p % 6 = 1) :
    (cleanTriangleCount n : ℚ) = (imph n + 2 ^ (n.primeFactors.card + 1) + 3 : ℚ) / 6 := by
  have hmul := congrArg (Nat.cast (R := ℚ)) (cleanTriangleCount_odd_case_iii_mul hn h)
  push_cast at hmul
  linarith

/-- `ArithmeticFunction.cardDistinctFactors` (`ω`) formulation of Case (iii)
(`main.tex:436-439`). -/
theorem cleanTriangleCount_odd_case_iii_omega {n : ℕ} (hn : Odd n)
    (h : ∀ p ∈ n.primeFactors, p % 6 = 1) :
    (cleanTriangleCount n : ℚ) =
      (imph n + 2 ^ (ArithmeticFunction.cardDistinctFactors n + 1) + 3 : ℚ) / 6 := by
  rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]
  exact cleanTriangleCount_odd_case_iii hn h

private lemma odd_prime_mod_six_eq {n p : ℕ} (hn : Odd n) (hp : p ∈ n.primeFactors)
    (hp3 : p ≠ 3) : p % 6 = 1 ∨ p % 6 = 5 := by
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hp2 : p ≠ 2 := fun h2 ↦
    (Nat.not_even_iff_odd.mpr hn) (even_iff_two_dvd.mpr (h2 ▸ Nat.dvd_of_mem_primeFactors hp))
  have hndvd2 : ¬ 2 ∣ p := fun h ↦ by have := hp_prime.eq_one_or_self_of_dvd 2 h; omega
  have hndvd3 : ¬ 3 ∣ p := fun h ↦ by have := hp_prime.eq_one_or_self_of_dvd 3 h; omega
  omega

/-- Exhaustive three-case classification for `cleanTriangleCount n` when `n` is odd
(`main.tex:425-441`). -/
theorem cleanTriangleCount_odd {n : ℕ} (hn : Odd n) :
    ((9 ∣ n ∨ ∃ p ∈ n.primeFactors, p % 6 = 5) ∧
      6 * cleanTriangleCount n = imph n + 3) ∨
    ((3 ∣ n ∧ ¬ 9 ∣ n ∧ ∀ p ∈ n.primeFactors, p ≠ 3 → p % 6 = 1) ∧
      6 * cleanTriangleCount n = imph n + 2 ^ n.primeFactors.card + 3) ∨
    ((¬ 3 ∣ n ∧ ∀ p ∈ n.primeFactors, p % 6 = 1) ∧
      6 * cleanTriangleCount n = imph n + 2 ^ (n.primeFactors.card + 1) + 3) := by
  by_cases hbad : 9 ∣ n ∨ ∃ p ∈ n.primeFactors, p % 6 = 5
  · exact Or.inl ⟨hbad, cleanTriangleCount_odd_case_i_mul hn hbad⟩
  · push Not at hbad
    have hnot5 : ∀ p ∈ n.primeFactors, p % 6 ≠ 5 := hbad.2
    have hmod1 : ∀ p ∈ n.primeFactors, p ≠ 3 → p % 6 = 1 := fun p hp hp3 ↦
      (odd_prime_mod_six_eq hn hp hp3).resolve_right (hnot5 p hp)
    by_cases h3 : 3 ∣ n
    · refine Or.inr (Or.inl ⟨⟨h3, hbad.1, hmod1⟩, ?_⟩)
      exact cleanTriangleCount_odd_case_ii_mul hn h3 hbad.1 hmod1
    · have hall1 : ∀ p ∈ n.primeFactors, p % 6 = 1 := fun p hp ↦
        hmod1 p hp fun hp3 ↦ h3 (hp3 ▸ Nat.dvd_of_mem_primeFactors hp)
      exact Or.inr (Or.inr ⟨⟨h3, hall1⟩, cleanTriangleCount_odd_case_iii_mul hn hall1⟩)

/-- Sandwich bounds `imph n ≤ 6 * cleanTriangleCount n ≤ imph n + 2 * 2 ^ ω(n) + 3` for every odd
`n : ℕ`. -/
theorem cleanTriangleCount_odd_bounds {n : ℕ} (hn : Odd n) :
    imph n ≤ 6 * cleanTriangleCount n ∧
      6 * cleanTriangleCount n ≤ imph n + 2 * 2 ^ n.primeFactors.card + 3 := by
  rcases cleanTriangleCount_odd hn with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> rw [heq]
  · exact ⟨by omega, by omega⟩
  · have hle : 2 ^ n.primeFactors.card ≤ 2 * 2 ^ n.primeFactors.card := by omega
    exact ⟨by omega, by omega⟩
  · have hpow : 2 ^ (n.primeFactors.card + 1) = 2 * 2 ^ n.primeFactors.card := by
      rw [pow_succ, mul_comm]
    rw [hpow]
    exact ⟨by omega, by omega⟩

/-- Universal deviation bound `0 ≤ 6 * 𝒯(n) - imph(n) ≤ 2 * 2 ^ ω(n) + 3` for every `n : ℕ`,
valid for both even and odd `n`. -/
theorem cleanTriangleCount_sub_imph_bound (n : ℕ) :
    0 ≤ 6 * (cleanTriangleCount n : ℝ) - (imph n : ℝ) ∧
      6 * (cleanTriangleCount n : ℝ) - (imph n : ℝ) ≤ 2 * (2 : ℝ) ^ n.primeFactors.card + 3 := by
  rcases Nat.even_or_odd n with heven | hodd
  · rw [cleanTriangleCount_even heven, imph_eq_zero_of_even heven]
    norm_num
    positivity
  · obtain ⟨hlo, hhi⟩ := cleanTriangleCount_odd_bounds hodd
    have hloR : (imph n : ℝ) ≤ 6 * (cleanTriangleCount n : ℝ) := by exact_mod_cast hlo
    have hhiR : 6 * (cleanTriangleCount n : ℝ) ≤
        (imph n : ℝ) + 2 * (2 : ℝ) ^ n.primeFactors.card + 3 := by exact_mod_cast hhi
    exact ⟨by linarith, by linarith⟩

end MainTheorem

/-! ### Explicit Small Evaluations (`n = 1, 2, 3, 5, 7, 9, 21`) -/

section SmallValues

/-- `𝒯(1) = 1` (unique empty triangle up to unimodular equivalence; Case (iii) at `n = 1`). -/
theorem cleanTriangleCount_one : cleanTriangleCount 1 = 1 := by
  have hmul := cleanTriangleCount_odd_case_iii_mul odd_one (fun p hp ↦ by simp at hp)
  simp only [imph_one, Nat.primeFactors_one, Finset.card_empty, zero_add, pow_one] at hmul
  omega

/-- `𝒯(2) = 0` (even area `2 / 2 = 1`). -/
theorem cleanTriangleCount_two : cleanTriangleCount 2 = 0 :=
  cleanTriangleCount_even even_two

/-- `𝒯(3) = 1` (Case (ii) at `n = 3`). -/
theorem cleanTriangleCount_three : cleanTriangleCount 3 = 1 := by
  have h3_odd : Odd 3 := by decide
  have hmul := cleanTriangleCount_odd_case_ii_mul h3_odd (dvd_refl 3) (by decide) fun p hp hp3 ↦ by
    have hp_eq : p = 3 := by
      have : (3 : ℕ).primeFactors = {3} := (Nat.prime_three).primeFactors
      rw [this, Finset.mem_singleton] at hp
      exact hp
    exact absurd hp_eq hp3
  have himph3 : imph 3 = 1 := by simpa using imph_prime Nat.prime_three
  have hpf3 : (3 : ℕ).primeFactors.card = 1 := by rw [(Nat.prime_three).primeFactors]; simp
  rw [himph3, hpf3] at hmul
  omega

/-- `𝒯(5) = 1` (Case (i) at `n = 5`, where `5 ≡ 5 [MOD 6]`). -/
theorem cleanTriangleCount_five : cleanTriangleCount 5 = 1 := by
  have h5_prime : Nat.Prime 5 := by decide
  have h5_odd : Odd 5 := by decide
  have hmul := cleanTriangleCount_odd_case_i_mul h5_odd
    (Or.inr ⟨5, Nat.mem_primeFactors.mpr ⟨h5_prime, dvd_refl 5, by decide⟩, by decide⟩)
  have himph5 : imph 5 = 3 := by simpa using imph_prime h5_prime
  rw [himph5] at hmul
  omega

/-- `𝒯(7) = 2` (Case (iii) at `n = 7`, where `7 ≡ 1 [MOD 6]`). -/
theorem cleanTriangleCount_seven : cleanTriangleCount 7 = 2 := by
  have h7_prime : Nat.Prime 7 := by decide
  have h7_odd : Odd 7 := by decide
  have hmul := cleanTriangleCount_odd_case_iii_mul h7_odd fun p hp ↦ by
    rw [h7_prime.primeFactors, Finset.mem_singleton] at hp
    subst hp
    decide
  have himph7 : imph 7 = 5 := by simpa using imph_prime h7_prime
  have hpf7 : (7 : ℕ).primeFactors.card = 1 := by rw [h7_prime.primeFactors]; simp
  rw [himph7, hpf7] at hmul
  omega

/-- `𝒯(9) = 1` (Case (i) at `n = 9`, where `9 ∣ 9`). -/
theorem cleanTriangleCount_nine : cleanTriangleCount 9 = 1 := by
  have h9_odd : Odd 9 := by decide
  have hmul := cleanTriangleCount_odd_case_i_mul h9_odd (Or.inl (dvd_refl 9))
  have himph9 : imph 9 = 3 := by
    simpa [show (9 : ℕ) = 3 ^ 2 by norm_num] using
      imph_prime_pow Nat.prime_three (by decide : 1 ≤ 2)
  rw [himph9] at hmul
  omega

/-- `𝒯(21) = 2` (Case (ii) at composite `n = 21 = 3 * 7`). -/
theorem cleanTriangleCount_twentyone : cleanTriangleCount 21 = 2 := by
  have h21_odd : Odd 21 := by decide
  have h7_prime : Nat.Prime 7 := by decide
  have hpf21 : (21 : ℕ).primeFactors = {3, 7} := by
    rw [show (21 : ℕ) = 3 * 7 by norm_num,
      Nat.primeFactors_mul (by decide) (by decide),
      Nat.prime_three.primeFactors, h7_prime.primeFactors]
    ext p
    simp [Finset.mem_insert, Finset.mem_singleton]
  have hmul := cleanTriangleCount_odd_case_ii_mul h21_odd (by decide) (by decide) fun p hp hp3 ↦ by
    rw [hpf21, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact absurd rfl hp3
    · decide
  have himph21 : imph 21 = 5 := by
    rw [show (21 : ℕ) = 3 * 7 by norm_num, imph_mul_of_coprime (by decide),
      imph_prime Nat.prime_three, imph_prime h7_prime]
  have hcard21 : (21 : ℕ).primeFactors.card = 2 := by
    rw [hpf21, Finset.card_pair (by decide)]
  rw [himph21, hcard21] at hmul
  omega

end SmallValues

/-! ### Source Discrepancy Counterexamples (`main.tex:369, 387, 400, 432`) -/

section SourceErrata

/-- Counterexample witnessing that Case (ii) of the main theorem (`main.tex:432`) requires
`9 ∤ n` (present in `main.tex:389`): `n = 9` is odd, divisible by `3`, and vacuously satisfies
`p % 6 = 1` for every prime factor `p ≠ 3`, yet `(𝒯(9) : ℚ) = 1 ≠ (imph 9 + 2 ^ ω(9) + 3) / 6 =
4 / 3` (and `6 * 𝒯(9) = 6 ≠ 8`). -/
theorem erratum_nine_not_dvd_counterexample :
    Odd 9 ∧ 3 ∣ 9 ∧ (∀ p ∈ (9 : ℕ).primeFactors, p ≠ 3 → p % 6 = 1) ∧
      6 * cleanTriangleCount 9 ≠ imph 9 + 2 ^ (9 : ℕ).primeFactors.card + 3 ∧
      (cleanTriangleCount 9 : ℚ) ≠
        (imph 9 + 2 ^ (9 : ℕ).primeFactors.card + 3 : ℚ) / 6 := by
  have himph9 : imph 9 = 3 := by
    simpa [show (9 : ℕ) = 3 ^ 2 by norm_num] using
      imph_prime_pow Nat.prime_three (by decide : 1 ≤ 2)
  have hpf9 : (9 : ℕ).primeFactors = {3} := by
    rw [show (9 : ℕ) = 3 ^ 2 by norm_num, Nat.primeFactors_prime_pow (by decide) Nat.prime_three]
  have hcard9 : (9 : ℕ).primeFactors.card = 1 := by rw [hpf9]; simp
  refine ⟨by decide, by decide, fun p hp hp3 ↦ ?_, ?_, ?_⟩
  · rw [hpf9, Finset.mem_singleton] at hp
    exact absurd hp hp3
  · rw [cleanTriangleCount_nine, himph9, hcard9]
    decide
  · rw [cleanTriangleCount_nine, himph9, hcard9]
    norm_num

/-- Counterexample witnessing that the literal half-open condition `1 ≤ x < n` in
`main.tex:369, 387, 400` fails at `n = 1` (giving `0` solutions and `∅` instead of `2 ^ ω(1) = 1`
and `IP(1) = {1}`). -/
theorem erratum_one_Ico_counterexample :
    ((Finset.Ico 1 1).filter fun x ↦ x ^ 2 ≡ 1 [MOD 1]).card ≠ 2 ^ (1 : ℕ).primeFactors.card ∧
      ((Finset.Ico 1 1).filter fun x : ℕ ↦
        ((x : ℤ) ^ 2 - x + 1) ≡ 0 [ZMOD (1 : ℤ)]).card ≠ 2 ^ (1 : ℕ).primeFactors.card ∧
      (Finset.Ico 1 1).filter (fun x : ℕ ↦ ((x : ℤ) ^ 2 - x + 1) ≡ 0 [ZMOD (1 : ℤ)]) ≠
        (ipFinset 1).filter (fun x : ℕ ↦ ((x : ℤ) ^ 2 - x + 1) ≡ 0 [ZMOD (1 : ℤ)]) := by
  have hIco : Finset.Ico 1 1 = ∅ := by simp
  have hright : (ipFinset 1).filter (fun x : ℕ ↦ ((x : ℤ) ^ 2 - x + 1) ≡ 0 [ZMOD (1 : ℤ)]) =
      {1} := by
    rw [ipFinset_one]
    ext x
    simp [Int.modEq_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [hIco]
    simp
  · rw [hIco]
    simp
  · rw [hIco, Finset.filter_empty, hright]
    simp

end SourceErrata

end Papers.arxiv_2012_11081
