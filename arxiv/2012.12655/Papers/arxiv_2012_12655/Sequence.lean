module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasushi Ieno, "A newly-generalized problem
   from a problem for the Mathematical Olympiad and the methods to solve it", arXiv:2012.12655
   (v1), https://arxiv.org/abs/2012.12655v1. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic

/-!
# Recurrence Sequence and First Solution

Formalization of the rational recurrence sequence `x_{n+1} = c + n / x_n` (`x_0 = 1`), its
companion integer recurrence `a_{n+2} = c a_{n+1} + (n + 1) a_n`, reduced denominators, and the
complete classification of integral terms for `c ≥ 2` from Yasushi Ieno,
"A newly-generalized problem from a problem for the Mathematical Olympiad and the methods to solve
it" (`arXiv:2012.12655v1`).

## Main declarations

- `seqX`, `problemOneSeq`: the rational sequence `x_n` with parameter `c` and the `c = 1` case.
- `seqA`, `seqGcd`, `reducedDenom`: the integer recurrence `a_n`, `d_n = gcd(a_n, a_{n-1})`, and
  reduced denominator `D_n = a_{n-1} / d_n`, with `seqX_eq_div_seqA` and
  `seqX_isInt_iff_reducedDenom_eq_one`.
- `stepMap`, `fixedPt`: the step map `x ↦ c + n / x` and its positive fixed point `y_n`.
- `nat_sub_one_lt_sq_sub_mul_lt`, `fixedPt_lt_seqX_lt_fixedPt_of_two_le`,
  `fixedPt_lt_seqX_lt_fixedPt`: bracketing bounds `n - 1 < x_n^2 - c x_n < n` and
  `y_{n-1} < x_n < y_n` for `c ≥ 2` and `n ≥ 2`.
- `first_solution_not_int`, `not_isInt_of_fixedPt_lt`, `first_solution_iff`: for `c ≥ 2`, `x_n` is
  an integer if and only if `n = 0` or `n = 1` (proved under standard Lean axioms).
- `erratum_lemma1_base`, `erratum_lemma1_sqrt`: corrected forms of the two reversed inequalities
  in the compiled proof of Lemma 1 (`arXiv:2012.12655v1`).

## Source correspondence

- Section 1 (`Problem 1`, `Problem 2`): `seqX`, `problemOneSeq`, `seqX_pos`, `le_seqX`, `lt_seqX`.
- Section 2 (`<First Solution>`, `Lemma 1`, `Remark 1`): `stepMap`, `fixedPt`, `stepMap_fixedPt`,
  `fixedPt_lt_stepMap_of_lt`, `stepMap_lt_fixedPt_of_lt`, `nat_sub_one_lt_sq_sub_mul_lt`,
  `fixedPt_lt_seqX_lt_fixedPt`, `not_isInt_of_fixedPt_lt`, `first_solution_not_int`,
  `first_solution_iff`.
- Section 3 (`<Second Solution>`, setup): `seqA`, `pow_le_seqA`, `pow_lt_seqA`,
  `seqX_eq_div_seqA`, `seqGcd`, `reducedDenom`, `seqX_isInt_iff_reducedDenom_eq_one`,
  `one_lt_reducedDenom_iff_not_isInt`.

## Formalization Notes

In `arXiv:2012.12655v1` (`generalization_01.tex`, Section 2, proof of Lemma 1), two inequalities
are written with reversed direction:
1. The base comparison states `(c + √(4 + c^2)) / 2 < c`, whereas for every `c ≥ 1` the positive
   root satisfies `c < (c + √(4 + c^2)) / 2` (`erratum_lemma1_base`); the bracketing
   `y_{n-1} < x_n < y_n` nevertheless holds for all `n ≥ 2`
   (`fixedPt_lt_seqX_lt_fixedPt_of_two_le`).
2. The auxiliary estimate states `√(1 + x) ≥ 1 + x / 2` for `x > 0`, whereas `√(1 + x) < 1 + x / 2`
   holds for all `x > 0` (`erratum_lemma1_sqrt`).
-/

@[expose] public section

namespace Papers.arxiv_2012_12655

/-! ### Rational recurrence sequence -/

/-- The rational sequence defined by `seqX c 0 = 1` and `seqX c (n + 1) = c + n / seqX c n`. -/
def seqX (c : ℕ) : ℕ → ℚ
  | 0 => 1
  | n + 1 => (c : ℚ) + (n : ℚ) / seqX c n

/-- Base value `seqX c 0 = 1`. -/
@[simp] theorem seqX_zero (c : ℕ) : seqX c 0 = 1 := rfl

/-- Recurrence relation `seqX c (n + 1) = c + n / seqX c n`. -/
@[simp] theorem seqX_succ (c n : ℕ) : seqX c (n + 1) = (c : ℚ) + (n : ℚ) / seqX c n := rfl

/-- Every term `seqX c n` is strictly positive whenever `1 ≤ c`. -/
theorem seqX_pos {c : ℕ} (hc : 1 ≤ c) (n : ℕ) : 0 < seqX c n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [seqX_succ]
    have hc' : (0 : ℚ) < c := Nat.cast_pos.mpr hc
    positivity

/-- For `1 ≤ c` and `1 ≤ n`, every term `seqX c n` is at least `c`. -/
theorem le_seqX {c : ℕ} (hc : 1 ≤ c) {n : ℕ} (hn : 1 ≤ n) : (c : ℚ) ≤ seqX c n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [seqX_succ]
  have hpos : 0 < seqX c m := seqX_pos hc m
  have hdiv : (0 : ℚ) ≤ (m : ℚ) / seqX c m := by positivity
  linarith

/-- For `1 ≤ c` and `2 ≤ n`, every term `seqX c n` is strictly greater than `c`. -/
theorem lt_seqX {c : ℕ} (hc : 1 ≤ c) {n : ℕ} (hn : 2 ≤ n) : (c : ℚ) < seqX c n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [seqX_succ]
  have hpos : 0 < seqX c (m + 1) := seqX_pos hc (m + 1)
  have hm : (0 : ℚ) < ((m + 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  have hdiv : (0 : ℚ) < ((m + 1 : ℕ) : ℚ) / seqX c (m + 1) := div_pos hm hpos
  linarith

/-- The original sequence with parameter `c = 1`. -/
def problemOneSeq (n : ℕ) : ℚ := seqX 1 n

/-- Definitional unfolding of `problemOneSeq` in terms of `seqX 1`. -/
theorem problemOneSeq_def (n : ℕ) : problemOneSeq n = seqX 1 n := rfl

/-- Base value `problemOneSeq 0 = 1`. -/
@[simp] theorem problemOneSeq_zero : problemOneSeq 0 = 1 := rfl

/-- Recurrence relation `problemOneSeq (n + 1) = 1 + n / problemOneSeq n`. -/
@[simp] theorem problemOneSeq_succ (n : ℕ) :
    problemOneSeq (n + 1) = 1 + (n : ℚ) / problemOneSeq n := rfl

/-! ### Companion integer recurrence and reduced denominators -/

/-- Companion integer sequence defined by `a_0 = 1`, `a_1 = c`, and
`a_{n + 2} = c * a_{n + 1} + (n + 1) * a_n`. -/
def seqA (c n : ℕ) : ℕ :=
  (Nat.rec (motive := fun _ ↦ ℕ × ℕ) (1, c)
    (fun k p ↦ (p.2, c * p.2 + (k + 1) * p.1)) n).1

/-- Base value `seqA c 0 = 1`. -/
@[simp] theorem seqA_zero (c : ℕ) : seqA c 0 = 1 := rfl

/-- First step value `seqA c 1 = c`. -/
@[simp] theorem seqA_one (c : ℕ) : seqA c 1 = c := rfl

/-- Second-order recurrence `seqA c (n + 2) = c * seqA c (n + 1) + (n + 1) * seqA c n`. -/
@[simp] theorem seqA_succ_succ (c n : ℕ) :
    seqA c (n + 2) = c * seqA c (n + 1) + (n + 1) * seqA c n := rfl

private theorem seqA_pos_pair {c : ℕ} (hc : 1 ≤ c) (n : ℕ) :
    0 < seqA c n ∧ 0 < seqA c (n + 1) := by
  induction n with
  | zero => exact ⟨Nat.one_pos, hc⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [seqA_succ_succ]
    exact Nat.add_pos_left (Nat.mul_pos hc ih.2) _

/-- Every term `seqA c n` is strictly positive whenever `1 ≤ c`. -/
theorem seqA_pos {c : ℕ} (hc : 1 ≤ c) (n : ℕ) : 0 < seqA c n :=
  (seqA_pos_pair hc n).1

private theorem pow_le_seqA_pair (c n : ℕ) :
    c ^ n ≤ seqA c n ∧ c ^ (n + 1) ≤ seqA c (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [seqA_succ_succ]
    calc
      c ^ (n + 2) = c * c ^ (n + 1) := by ring
      _ ≤ c * seqA c (n + 1) := Nat.mul_le_mul_left c ih.2
      _ ≤ c * seqA c (n + 1) + (n + 1) * seqA c n := Nat.le_add_right _ _

/-- Exponential lower bound `c ^ n ≤ seqA c n` for all `c` and `n`. -/
theorem pow_le_seqA (c n : ℕ) : c ^ n ≤ seqA c n :=
  (pow_le_seqA_pair c n).1

/-- Strict exponential lower bound `c ^ n < seqA c n` for `1 ≤ c` and `2 ≤ n`. -/
theorem pow_lt_seqA {c : ℕ} (hc : 1 ≤ c) {n : ℕ} (hn : 2 ≤ n) : c ^ n < seqA c n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [seqA_succ_succ]
  have h1 : c ^ (m + 2) ≤ c * seqA c (m + 1) := by
    calc
      c ^ (m + 2) = c * c ^ (m + 1) := by ring
      _ ≤ c * seqA c (m + 1) := Nat.mul_le_mul_left c (pow_le_seqA c (m + 1))
  have h2 : 0 < (m + 1) * seqA c m := Nat.mul_pos (Nat.succ_pos m) (seqA_pos hc m)
  omega

/-- Ratio representation `seqX c (n + 1) = seqA c (n + 1) / seqA c n`. -/
theorem seqX_eq_div_seqA {c : ℕ} (hc : 1 ≤ c) (n : ℕ) :
    seqX c (n + 1) = (seqA c (n + 1) : ℚ) / (seqA c n : ℚ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [seqX_succ, ih]
    have ha0 : (seqA c n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (seqA_pos hc n).ne'
    have ha1 : (seqA c (n + 1) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (seqA_pos hc (n + 1)).ne'
    field_simp
    rw [seqA_succ_succ]
    push_cast
    ring

/-- Greatest common divisor `seqGcd c n = Nat.gcd (seqA c n) (seqA c (n - 1))`. -/
def seqGcd (c n : ℕ) : ℕ := Nat.gcd (seqA c n) (seqA c (n - 1))

/-- Definitional unfolding of `seqGcd`. -/
theorem seqGcd_def (c n : ℕ) : seqGcd c n = Nat.gcd (seqA c n) (seqA c (n - 1)) := rfl

/-- Successor formula `seqGcd c (n + 1) = Nat.gcd (seqA c (n + 1)) (seqA c n)`. -/
@[simp] theorem seqGcd_succ (c n : ℕ) :
    seqGcd c (n + 1) = Nat.gcd (seqA c (n + 1)) (seqA c n) := rfl

/-- Every `seqGcd c n` is strictly positive whenever `1 ≤ c`. -/
theorem seqGcd_pos {c : ℕ} (hc : 1 ≤ c) (n : ℕ) : 0 < seqGcd c n :=
  Nat.gcd_pos_of_pos_left _ (seqA_pos hc n)

/-- Reduced denominator `reducedDenom c n = seqA c (n - 1) / seqGcd c n` of `seqX c n`. -/
def reducedDenom (c n : ℕ) : ℕ := seqA c (n - 1) / seqGcd c n

/-- Definitional unfolding of `reducedDenom`. -/
theorem reducedDenom_def (c n : ℕ) :
    reducedDenom c n = seqA c (n - 1) / seqGcd c n := rfl

/-- Successor formula `reducedDenom c (n + 1) = seqA c n / seqGcd c (n + 1)`. -/
@[simp] theorem reducedDenom_succ (c n : ℕ) :
    reducedDenom c (n + 1) = seqA c n / seqGcd c (n + 1) := rfl

/-- Every reduced denominator `reducedDenom c n` is strictly positive whenever `1 ≤ c`. -/
theorem reducedDenom_pos {c : ℕ} (hc : 1 ≤ c) (n : ℕ) : 0 < reducedDenom c n := by
  rw [reducedDenom_def]
  exact Nat.div_pos
    (Nat.le_of_dvd (seqA_pos hc (n - 1)) (Nat.gcd_dvd_right _ _))
    (seqGcd_pos hc n)

/-- For `1 ≤ c` and `1 ≤ n`, `seqX c n` is an integer if and only if `reducedDenom c n = 1`. -/
theorem seqX_isInt_iff_reducedDenom_eq_one {c : ℕ} (hc : 1 ≤ c) {n : ℕ} (hn : 1 ≤ n) :
    (∃ k : ℤ, seqX c n = k) ↔ reducedDenom c n = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [seqX_eq_div_seqA hc m, reducedDenom_succ, seqGcd_succ]
  set a := seqA c (m + 1)
  set b := seqA c m
  set d := Nat.gcd a b
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left b (seqA_pos hc (m + 1))
  have hb_pos : 0 < b := seqA_pos hc m
  have hda : d ∣ a := Nat.gcd_dvd_left a b
  have hdb : d ∣ b := Nat.gcd_dvd_right a b
  constructor
  · rintro ⟨k, hk⟩
    have hb_ne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb_pos.ne'
    have hq : (a : ℚ) = (k : ℚ) * (b : ℚ) := (div_eq_iff hb_ne).mp hk
    have hz : (a : ℤ) = k * (b : ℤ) := by exact_mod_cast hq
    obtain ⟨a', ha'⟩ := hda
    obtain ⟨b', hb'⟩ := hdb
    have hd_ne : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hd_pos.ne'
    have hza : (a : ℤ) = (d : ℤ) * (a' : ℤ) := by exact_mod_cast ha'
    have hzb : (b : ℤ) = (d : ℤ) * (b' : ℤ) := by exact_mod_cast hb'
    have hz' : (d : ℤ) * (a' : ℤ) = (d : ℤ) * (k * (b' : ℤ)) := by
      rw [← hza, hz, hzb]
      ring
    have ha'_eq : (a' : ℤ) = k * (b' : ℤ) := mul_left_cancel₀ hd_ne hz'
    have hdvd_z : (b' : ℤ) ∣ (a' : ℤ) := ⟨k, by rw [ha'_eq, mul_comm]⟩
    have hdvd_n : b' ∣ a' := Int.ofNat_dvd.mp hdvd_z
    have ha'_div : a / d = a' := by rw [ha', Nat.mul_div_cancel_left _ hd_pos]
    have hb'_div : b / d = b' := by rw [hb', Nat.mul_div_cancel_left _ hd_pos]
    have hcop : Nat.Coprime a' b' := by
      rw [← ha'_div, ← hb'_div]
      exact Nat.coprime_div_gcd_div_gcd hd_pos
    have hb'_one : b' = 1 := Nat.eq_one_of_dvd_coprimes hcop hdvd_n dvd_rfl
    rw [hb'_div, hb'_one]
  · intro hdiv
    have hb_eq : b = d := by
      have hmul := Nat.div_mul_cancel hdb
      rw [hdiv, one_mul] at hmul
      exact hmul.symm
    obtain ⟨a', ha'⟩ := hda
    refine ⟨(a' : ℤ), ?_⟩
    have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    rw [ha', hb_eq]
    push_cast
    field_simp

/-- For `1 ≤ c` and `1 ≤ n`, `1 < reducedDenom c n` if and only if `seqX c n` is not an
integer. -/
theorem one_lt_reducedDenom_iff_not_isInt {c : ℕ} (hc : 1 ≤ c) {n : ℕ} (hn : 1 ≤ n) :
    1 < reducedDenom c n ↔ ¬ ∃ k : ℤ, seqX c n = k := by
  rw [seqX_isInt_iff_reducedDenom_eq_one hc hn]
  have hpos := reducedDenom_pos hc n
  omega

/-! ### Step dynamics, bracketing bounds, and first solution -/

/-- Step function `stepMap c n x = c + n / x` governing `seqX c (n + 1)`. -/
noncomputable def stepMap (c n : ℕ) (x : ℝ) : ℝ := (c : ℝ) + (n : ℝ) / x

/-- Positive fixed point `fixedPt c n = (c + √(4 * n + c^2)) / 2` of `stepMap c n`. -/
noncomputable def fixedPt (c n : ℕ) : ℝ :=
  ((c : ℝ) + Real.sqrt (4 * (n : ℝ) + (c : ℝ) ^ 2)) / 2

/-- Definitional unfolding of `stepMap`. -/
theorem stepMap_def (c n : ℕ) (x : ℝ) : stepMap c n x = (c : ℝ) + (n : ℝ) / x := rfl

/-- Definitional unfolding of `fixedPt`. -/
theorem fixedPt_def (c n : ℕ) :
    fixedPt c n = ((c : ℝ) + Real.sqrt (4 * (n : ℝ) + (c : ℝ) ^ 2)) / 2 := rfl

/-- At `n = 0`, the fixed point reduces to `fixedPt c 0 = c`. -/
theorem fixedPt_zero (c : ℕ) : fixedPt c 0 = c := by
  rw [fixedPt_def]
  simp only [Nat.cast_zero, mul_zero, zero_add]
  rw [Real.sqrt_sq (Nat.cast_nonneg c)]
  ring

/-- At `n = 1`, `fixedPt c 1 = (c + √(c^2 + 4)) / 2`. -/
theorem fixedPt_one (c : ℕ) : fixedPt c 1 = ((c : ℝ) + Real.sqrt ((c : ℝ) ^ 2 + 4)) / 2 := by
  rw [fixedPt_def]
  simp only [Nat.cast_one, mul_one]
  rw [add_comm 4 ((c : ℝ) ^ 2)]

/-- For `1 ≤ c`, the fixed point `fixedPt c n` is strictly positive. -/
theorem fixedPt_pos {c : ℕ} (hc : 1 ≤ c) (n : ℕ) : 0 < fixedPt c n := by
  rw [fixedPt_def]
  have hc' : (0 : ℝ) < c := Nat.cast_pos.mpr hc
  positivity

private theorem le_fixedPt (c n : ℕ) : (c : ℝ) ≤ fixedPt c n := by
  rw [fixedPt_def]
  have hsq : (c : ℝ) ≤ Real.sqrt (4 * (n : ℝ) + (c : ℝ) ^ 2) := by
    calc
      (c : ℝ) = Real.sqrt ((c : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg c)).symm
      _ ≤ Real.sqrt (4 * (n : ℝ) + (c : ℝ) ^ 2) :=
        Real.sqrt_le_sqrt (by linarith [show (0 : ℝ) ≤ 4 * (n : ℝ) by positivity])
  linarith

/-- Quadratic relation `fixedPt c n ^ 2 - c * fixedPt c n = n`. -/
theorem fixedPt_sq_sub_mul (c n : ℕ) : fixedPt c n ^ 2 - (c : ℝ) * fixedPt c n = n := by
  rw [fixedPt_def]
  set s := Real.sqrt (4 * (n : ℝ) + (c : ℝ) ^ 2)
  have hsq : s ^ 2 = 4 * (n : ℝ) + (c : ℝ) ^ 2 := Real.sq_sqrt (by positivity)
  calc
    (((c : ℝ) + s) / 2) ^ 2 - (c : ℝ) * (((c : ℝ) + s) / 2)
        = (s ^ 2 - (c : ℝ) ^ 2) / 4 := by ring
    _ = (4 * (n : ℝ) + (c : ℝ) ^ 2 - (c : ℝ) ^ 2) / 4 := by rw [hsq]
    _ = n := by ring

/-- Fixed-point property `stepMap c n (fixedPt c n) = fixedPt c n`. -/
theorem stepMap_fixedPt {c : ℕ} (hc : 1 ≤ c) {n : ℕ} (hn : 1 ≤ n) :
    stepMap c n (fixedPt c n) = fixedPt c n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpos := fixedPt_pos hc n
  have hne : fixedPt c n ≠ 0 := hpos.ne'
  rw [stepMap_def]
  have hquad := fixedPt_sq_sub_mul c n
  field_simp
  linarith [hn_pos]

/-- If `0 < x < fixedPt c n`, then `fixedPt c n < stepMap c n x`. -/
theorem fixedPt_lt_stepMap_of_lt {c : ℕ} (hc : 1 ≤ c) {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx0 : 0 < x) (hx : x < fixedPt c n) : fixedPt c n < stepMap c n x := by
  have hfix := stepMap_fixedPt hc hn
  rw [stepMap_def] at hfix ⊢
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdiv : (n : ℝ) / fixedPt c n < (n : ℝ) / x := div_lt_div_of_pos_left hn' hx0 hx
  linarith

/-- If `fixedPt c n < x`, then `stepMap c n x < fixedPt c n`. -/
theorem stepMap_lt_fixedPt_of_lt {c : ℕ} (hc : 1 ≤ c) {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : fixedPt c n < x) : stepMap c n x < fixedPt c n := by
  have hfix := stepMap_fixedPt hc hn
  rw [stepMap_def] at hfix ⊢
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpos := fixedPt_pos hc n
  have hdiv : (n : ℝ) / x < (n : ℝ) / fixedPt c n := div_lt_div_of_pos_left hn' hpos hx
  linarith

/-- Quadratic bracketing `n - 1 < (seqX c n)^2 - c * seqX c n < n` for `c ≥ 2` and `n ≥ 2`. -/
theorem nat_sub_one_lt_sq_sub_mul_lt {c : ℕ} (hc : 2 ≤ c) {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) - 1 < (seqX c n : ℝ) ^ 2 - (c : ℝ) * (seqX c n : ℝ) ∧
      (seqX c n : ℝ) ^ 2 - (c : ℝ) * (seqX c n : ℝ) < (n : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  induction m with
  | zero =>
    have h2 : seqX c 2 = (c : ℚ) + 1 / (c : ℚ) := by simp
    have h2r : (seqX c 2 : ℝ) = (c : ℝ) + 1 / (c : ℝ) := by
      rw [h2]
      push_cast
      ring
    have hc2 : (2 : ℝ) ≤ c := by exact_mod_cast hc
    have hcx : (c : ℝ) ≠ 0 := by linarith
    have hid : (seqX c 2 : ℝ) ^ 2 - (c : ℝ) * (seqX c 2 : ℝ) = 1 + 1 / (c : ℝ) ^ 2 := by
      rw [h2r]
      field_simp
      ring
    have hinv_pos : 0 < 1 / (c : ℝ) ^ 2 := by positivity
    have hinv_lt : 1 / (c : ℝ) ^ 2 < 1 := by
      rw [div_lt_one (by positivity)]
      nlinarith
    push_cast
    rw [hid]
    constructor <;> linarith
  | succ m ih =>
    obtain ⟨ih_lo, ih_hi⟩ := ih (by omega)
    set k := m + 2
    have hc1 : 1 ≤ c := by omega
    have hk1 : 1 ≤ k := by omega
    have hx_eq : (seqX c (k + 1) : ℝ) = (c : ℝ) + (k : ℝ) / (seqX c k : ℝ) := by
      have hq := seqX_succ c k
      exact_mod_cast hq
    have hx_pos : 0 < (seqX c k : ℝ) := by exact_mod_cast seqX_pos hc1 k
    have hx_ge_c : (c : ℝ) ≤ (seqX c k : ℝ) := by exact_mod_cast le_seqX hc1 hk1
    have hc2 : (2 : ℝ) ≤ c := by exact_mod_cast hc
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have hx_ne : (seqX c k : ℝ) ≠ 0 := hx_pos.ne'
    have hquad :
        (seqX c (k + 1) : ℝ) ^ 2 - (c : ℝ) * (seqX c (k + 1) : ℝ) =
          (k : ℝ) * ((c : ℝ) * (seqX c k : ℝ) + (k : ℝ)) / (seqX c k : ℝ) ^ 2 := by
      rw [hx_eq]
      field_simp
      ring
    have hlo_diff :
        (seqX c (k + 1) : ℝ) ^ 2 - (c : ℝ) * (seqX c (k + 1) : ℝ) - (k : ℝ) =
          (k : ℝ) * ((k : ℝ) - ((seqX c k : ℝ) ^ 2 - (c : ℝ) * (seqX c k : ℝ))) /
            (seqX c k : ℝ) ^ 2 := by
      rw [hquad]
      field_simp
      ring
    have hlo_pos : 0 < (seqX c (k + 1) : ℝ) ^ 2 - (c : ℝ) * (seqX c (k + 1) : ℝ) - (k : ℝ) := by
      rw [hlo_diff]
      have h1 : 0 < (k : ℝ) - ((seqX c k : ℝ) ^ 2 - (c : ℝ) * (seqX c k : ℝ)) := by linarith
      positivity
    have hhi_diff :
        ((k : ℝ) + 1) - ((seqX c (k + 1) : ℝ) ^ 2 - (c : ℝ) * (seqX c (k + 1) : ℝ)) =
          (((k : ℝ) + 1) * ((seqX c k : ℝ) ^ 2 - (c : ℝ) * (seqX c k : ℝ) - ((k : ℝ) - 1)) +
            ((c : ℝ) * (seqX c k : ℝ) - 1)) / (seqX c k : ℝ) ^ 2 := by
      rw [hquad]
      field_simp
      ring
    have hcx_gt : 0 < (c : ℝ) * (seqX c k : ℝ) - 1 := by
      have hcx4 : (4 : ℝ) ≤ (c : ℝ) * (seqX c k : ℝ) := by nlinarith
      linarith
    have hhi_pos :
        0 < ((k : ℝ) + 1) - ((seqX c (k + 1) : ℝ) ^ 2 - (c : ℝ) * (seqX c (k + 1) : ℝ)) := by
      rw [hhi_diff]
      have h1 : 0 < (seqX c k : ℝ) ^ 2 - (c : ℝ) * (seqX c k : ℝ) - ((k : ℝ) - 1) := by linarith
      positivity
    have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    constructor <;> linarith

/-- Fixed-point bracketing `fixedPt c (n - 1) < seqX c n < fixedPt c n` for `c ≥ 2` and
`n ≥ 2`. -/
theorem fixedPt_lt_seqX_lt_fixedPt_of_two_le {c : ℕ} (hc : 2 ≤ c) {n : ℕ} (hn : 2 ≤ n) :
    fixedPt c (n - 1) < (seqX c n : ℝ) ∧ (seqX c n : ℝ) < fixedPt c n := by
  obtain ⟨hlo, hhi⟩ := nat_sub_one_lt_sq_sub_mul_lt hc hn
  have hc1 : 1 ≤ c := by omega
  have hn1 : 1 ≤ n := by omega
  have hc2 : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hx_ge : (c : ℝ) ≤ (seqX c n : ℝ) := by exact_mod_cast le_seqX hc1 hn1
  have hy0_ge : (c : ℝ) ≤ fixedPt c (n - 1) := le_fixedPt c (n - 1)
  have hy1_ge : (c : ℝ) ≤ fixedPt c n := le_fixedPt c n
  have hq0 : fixedPt c (n - 1) ^ 2 - (c : ℝ) * fixedPt c (n - 1) = (n : ℝ) - 1 := by
    rw [fixedPt_sq_sub_mul]
    rw [Nat.cast_sub hn1, Nat.cast_one]
  have hq1 : fixedPt c n ^ 2 - (c : ℝ) * fixedPt c n = (n : ℝ) := fixedPt_sq_sub_mul c n
  have hsum0 : 0 < (seqX c n : ℝ) + fixedPt c (n - 1) - (c : ℝ) := by linarith
  have hsum1 : 0 < fixedPt c n + (seqX c n : ℝ) - (c : ℝ) := by linarith
  have hfac0 :
      ((seqX c n : ℝ) - fixedPt c (n - 1)) * ((seqX c n : ℝ) + fixedPt c (n - 1) - (c : ℝ)) =
        ((seqX c n : ℝ) ^ 2 - (c : ℝ) * (seqX c n : ℝ)) -
          (fixedPt c (n - 1) ^ 2 - (c : ℝ) * fixedPt c (n - 1)) := by ring
  have hfac1 :
      (fixedPt c n - (seqX c n : ℝ)) * (fixedPt c n + (seqX c n : ℝ) - (c : ℝ)) =
        (fixedPt c n ^ 2 - (c : ℝ) * fixedPt c n) -
          ((seqX c n : ℝ) ^ 2 - (c : ℝ) * (seqX c n : ℝ)) := by ring
  have hdiff0 : 0 < (seqX c n : ℝ) - fixedPt c (n - 1) := by
    by_contra hle
    push Not at hle
    have hmul :
        ((seqX c n : ℝ) - fixedPt c (n - 1)) *
          ((seqX c n : ℝ) + fixedPt c (n - 1) - (c : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle hsum0.le
    linarith
  have hdiff1 : 0 < fixedPt c n - (seqX c n : ℝ) := by
    by_contra hle
    push Not at hle
    have hmul :
        (fixedPt c n - (seqX c n : ℝ)) * (fixedPt c n + (seqX c n : ℝ) - (c : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle hsum1.le
    linarith
  exact ⟨by linarith, by linarith⟩

/-- Fixed-point bracketing `fixedPt c (n - 1) < seqX c n < fixedPt c n` for `c ≥ 2` and
`n ≥ 4`. -/
theorem fixedPt_lt_seqX_lt_fixedPt {c : ℕ} (hc : 2 ≤ c) {n : ℕ} (hn : 4 ≤ n) :
    fixedPt c (n - 1) < (seqX c n : ℝ) ∧ (seqX c n : ℝ) < fixedPt c n :=
  fixedPt_lt_seqX_lt_fixedPt_of_two_le hc (by omega)

/-- Direct deduction from Lemma 1: for `c ≥ 2` and `n ≥ 4`, `seqX c n` cannot be an integer
because `4(n - 1) + c^2 < (2 x_n - c)^2 < 4n + c^2` has no integer solution modulo `4`. -/
theorem not_isInt_of_fixedPt_lt {c : ℕ} (hc : 2 ≤ c) {n : ℕ} (hn : 4 ≤ n) :
    ¬ ∃ k : ℤ, seqX c n = k := by
  rintro ⟨k, hk⟩
  obtain ⟨hlo, hhi⟩ := fixedPt_lt_seqX_lt_fixedPt hc hn
  have hxr : (seqX c n : ℝ) = (k : ℝ) := by exact_mod_cast hk
  rw [hxr, fixedPt_def] at hlo hhi
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hn1] at hlo
  set s0 := Real.sqrt (4 * ((n : ℝ) - 1) + (c : ℝ) ^ 2)
  set s1 := Real.sqrt (4 * (n : ℝ) + (c : ℝ) ^ 2)
  have hs0_nonneg : 0 ≤ s0 := Real.sqrt_nonneg _
  have hs0_lt : s0 < 2 * (k : ℝ) - (c : ℝ) := by linarith
  have hs1_lt : 2 * (k : ℝ) - (c : ℝ) < s1 := by linarith
  have hsq0 : s0 ^ 2 < (2 * (k : ℝ) - (c : ℝ)) ^ 2 := by nlinarith
  have hsq1 : (2 * (k : ℝ) - (c : ℝ)) ^ 2 < s1 ^ 2 := by nlinarith
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.sq_sqrt (by linarith [sq_nonneg (c : ℝ)])] at hsq0
  rw [Real.sq_sqrt (by positivity)] at hsq1
  have hz0 : 4 * ((n : ℤ) - 1) + (c : ℤ) ^ 2 < (2 * k - (c : ℤ)) ^ 2 := by
    exact_mod_cast hsq0
  have hz1 : (2 * k - (c : ℤ)) ^ 2 < 4 * (n : ℤ) + (c : ℤ) ^ 2 := by
    exact_mod_cast hsq1
  have hmod : ((2 * k - (c : ℤ)) ^ 2 - (c : ℤ) ^ 2) % 4 = 0 := by
    have hid : (2 * k - (c : ℤ)) ^ 2 - (c : ℤ) ^ 2 = 4 * (k * (k - (c : ℤ))) := by ring
    rw [hid, Int.mul_emod_right]
  omega

/-- For `c ≥ 2` and `n ≥ 2`, `seqX c n` is never an integer. -/
theorem first_solution_not_int {c : ℕ} (hc : 2 ≤ c) {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∃ k : ℤ, seqX c n = k := by
  rintro ⟨k, hk⟩
  obtain ⟨hlo, hhi⟩ := nat_sub_one_lt_sq_sub_mul_lt hc hn
  have hxr : (seqX c n : ℝ) = (k : ℝ) := by exact_mod_cast hk
  rw [hxr] at hlo hhi
  set m : ℤ := k ^ 2 - (c : ℤ) * k
  have hm : (k : ℝ) ^ 2 - (c : ℝ) * (k : ℝ) = (m : ℝ) := by push_cast [m]; ring
  have hlo' : (((n : ℤ) - 1 : ℤ) : ℝ) < (m : ℝ) := by push_cast; linarith
  have hhi' : (m : ℝ) < ((n : ℤ) : ℝ) := by push_cast; linarith
  have hz1 : (n : ℤ) - 1 < m := Int.cast_lt.mp hlo'
  have hz2 : m < (n : ℤ) := Int.cast_lt.mp hhi'
  omega

/-- Complete classification for `c ≥ 2`: `seqX c n` is an integer if and only if
`n = 0` or `n = 1`. -/
theorem first_solution_iff {c : ℕ} (hc : 2 ≤ c) (n : ℕ) :
    (∃ k : ℤ, seqX c n = k) ↔ n = 0 ∨ n = 1 := by
  constructor
  · intro h
    by_contra hne
    have hn : 2 ≤ n := by omega
    exact first_solution_not_int hc hn h
  · rintro (rfl | rfl)
    · exact ⟨1, by simp⟩
    · exact ⟨(c : ℤ), by simp⟩

/-- Corrected base comparison: for every `c ≥ 1`, `c < fixedPt c 1`. -/
theorem erratum_lemma1_base {c : ℕ} (hc : 1 ≤ c) : (c : ℝ) < fixedPt c 1 := by
  rw [fixedPt_one]
  have hc' : (0 : ℝ) < c := Nat.cast_pos.mpr hc
  have hsq : (c : ℝ) < Real.sqrt ((c : ℝ) ^ 2 + 4) := by
    calc
      (c : ℝ) = Real.sqrt ((c : ℝ) ^ 2) := (Real.sqrt_sq hc'.le).symm
      _ < Real.sqrt ((c : ℝ) ^ 2 + 4) := Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  linarith

/-- Corrected square-root estimate: for every `x > 0`, `√(1 + x) < 1 + x / 2`. -/
theorem erratum_lemma1_sqrt {x : ℝ} (hx : 0 < x) : Real.sqrt (1 + x) < 1 + x / 2 := by
  have hnonneg : 0 ≤ 1 + x := by linarith
  have hsq_lt : 1 + x < (1 + x / 2) ^ 2 := by
    have hx2 : 0 < x ^ 2 / 4 := by positivity
    linarith [show (1 + x / 2) ^ 2 = 1 + x + x ^ 2 / 4 by ring]
  calc
    Real.sqrt (1 + x) < Real.sqrt ((1 + x / 2) ^ 2) := Real.sqrt_lt_sqrt hnonneg hsq_lt
    _ = 1 + x / 2 := Real.sqrt_sq (by linarith)

end Papers.arxiv_2012_12655

end
