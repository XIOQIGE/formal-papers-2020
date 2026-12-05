module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kalika Prasad, Hrishikesh Mahato,
   "Cryptography using generalized Fibonacci matrices with Affine-Hill cipher", arXiv:2003.11936
   (v1), https://arxiv.org/abs/2003.11936v1, DOI: https://doi.org/10.1080/09720529.2020.1838744.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2003_11936.Defs
public import PaperLib.NumberTheory.Diophantine.KBonacci.TribonacciRatio
public import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Explicit Binet and Tribonacci Radical Formulas for Bilateral Multinacci Sequences

This module formalizes the characteristic equations, closed-form radical roots and coefficients,
bilateral explicit formulas, and higher-order characteristic polynomial remarks of Section 4 of
Kalika Prasad and Hrishikesh Mahato, *Cryptography using generalized Fibonacci matrices with
Affine-Hill cipher* (`arXiv:2003.11936v1`), proved under standard Lean axioms and connected to
`Real.goldenRatio`, `Real.goldenConj`, `Real.tribonacciConstant`, and `Complex.tribonacciConj`.

## Main declarations

* `Papers.arxiv_2003_11936.fibonacci_charEq_iff`,
  `Papers.arxiv_2003_11936.multinacci_two_binet`,
  `Papers.arxiv_2003_11936.multinacci_two_eq_goldenRatio_sub`: the order-`2` characteristic
  equation $\alpha^2 - \alpha - 1 = 0$ and bilateral Binet formula for `multinacci 2`.
* `Papers.arxiv_2003_11936.tribonacci_charEq_iff_complex`,
  `Papers.arxiv_2003_11936.tribonacciRad`, `Papers.arxiv_2003_11936.tribonacciRoot1`,
  `Papers.arxiv_2003_11936.tribonacciRoot2`, `Papers.arxiv_2003_11936.tribonacciRoot3`,
  `Papers.arxiv_2003_11936.tribonacciRoot1_eq`, `Papers.arxiv_2003_11936.tribonacciRoot2_eq`,
  `Papers.arxiv_2003_11936.tribonacciRoot3_eq`: the order-`3` characteristic equation
  $\alpha^3 - \alpha^2 - \alpha - 1 = 0$ over $\mathbb{C}$ and identification of the Cardano
  radical expressions with `Real.tribonacciConstant`, `Complex.tribonacciConj`, and its conjugate.
* `Papers.arxiv_2003_11936.tribonacciC1`, `Papers.arxiv_2003_11936.tribonacciC2`,
  `Papers.arxiv_2003_11936.tribonacciC3`, `Papers.arxiv_2003_11936.multinacci_three_explicit`:
  the paper's exact radical coefficients $C_1, C_2, C_3$, their Lagrange interpolation identities,
  and the bilateral explicit formula $f_n = C_1 \alpha_1^n + C_2 \alpha_2^n + C_3 \alpha_3^n$ for
  all $n \in \mathbb{Z}$.
* `Papers.arxiv_2003_11936.printedTribonacciRoot1_not_charEq`,
  `Papers.arxiv_2003_11936.printedTribonacciRoot3_not_charEq`: counterexample theorems showing
  that the literal printed expressions for $\alpha_1$ and $\alpha_3$ do not satisfy the cubic.
* `Papers.arxiv_2003_11936.multinacciCharPoly`,
  `Papers.arxiv_2003_11936.geom_zpow_satisfies_multinacci_iff`: the $\lambda$-th order
  characteristic polynomial $X^\lambda - \sum_{m=0}^{\lambda-1} X^m$ and bilateral eigenmodes.

## Source correspondence

* `KalikaFibonacciAffine.tex`, Section 4, lines 449-460:
  `fibonacci_charEq_iff`, `multinacci_two_binet`, `multinacci_two_eq_goldenRatio_sub`.
* `KalikaFibonacciAffine.tex`, Section 4, lines 462-488 (eqs. (4.2)-(4.3), ):
  `tribonacci_charEq_iff_complex`, `tribonacciRad`, `tribonacciRoot1`, `tribonacciRoot2`,
  `tribonacciRoot3`, `tribonacciC1`, `tribonacciC2`, `tribonacciC3`, `multinacci_three_explicit`.
* `KalikaFibonacciAffine.tex`, Section 4, Remark 2 (lines 489-491):
  `multinacciCharPoly`, `multinacciCharPoly_two`, `multinacciCharPoly_three`,
  `geom_zpow_satisfies_multinacci_iff`.

## Formalization Notes

* In `KalikaFibonacciAffine.tex` (`arXiv:2003.11936v1`), Section 4, line 469, the displayed
  radical formula for $\alpha_1$ omits the factor $3$ in the denominator, printing
  $((19+3\sqrt{33})^{2/3} + (19+3\sqrt{33})^{1/3} + 4)/(19+3\sqrt{33})^{1/3} = 3\rho$; see
  `printedTribonacciRoot1_not_charEq` and the repaired definition `tribonacciRoot1`.
* In `KalikaFibonacciAffine.tex` (`arXiv:2003.11936v1`), Section 4, line 471, the displayed
  radical formula for $\alpha_3$ flips the signs of the real part and constant radical term in the
  numerator relative to $\overline{\alpha_2}$; see `printedTribonacciRoot3_not_charEq` and the
  repaired definition `tribonacciRoot3`. Notably, the paper's radical coefficients $C_1, C_2, C_3$
  on lines 478-488 are exact as printed for the repaired roots $(\alpha_1, \alpha_2, \alpha_3)$.
-/

public section

namespace Papers.arxiv_2003_11936

open Polynomial BigOperators PaperLib

/-! ### Order 2: Fibonacci characteristic equation and bilateral Binet formula -/

/-- Real solutions of the Fibonacci characteristic equation $\alpha^2 - \alpha - 1 = 0$ are
precisely `Real.goldenRatio` and `Real.goldenConj`. -/
theorem fibonacci_charEq_iff (α : ℝ) :
    α ^ 2 - α - 1 = 0 ↔ α = Real.goldenRatio ∨ α = Real.goldenConj := by
  have hfac : α ^ 2 - α - 1 = (α - Real.goldenRatio) * (α - Real.goldenConj) := by
    have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    grind
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Explicit bilateral Binet formula for the order-`2` multinacci sequence in terms of
`Real.goldenRatio` and `Real.goldenConj` over all integers $n \in \mathbb{Z}$. -/
theorem multinacci_two_eq_goldenRatio_sub (n : ℤ) :
    (multinacci 2 n : ℝ) = (Real.goldenRatio ^ n - Real.goldenConj ^ n) / √5 := by
  rw [multinacci_two_eq_intFib, Real.coe_intFib_eq]

/-- Explicit bilateral Binet formula for the order-`2` multinacci sequence in radical form over all
integers $n \in \mathbb{Z}$. -/
theorem multinacci_two_binet (n : ℤ) :
    (multinacci 2 n : ℝ) = (((1 + √5) / 2) ^ n - ((1 - √5) / 2) ^ n) / √5 :=
  multinacci_two_eq_goldenRatio_sub n

/-! ### Order 3: Tribonacci characteristic equation and Cardano radical roots -/

/-- Complex solutions of the Tribonacci characteristic equation $\alpha^3 - \alpha^2 - \alpha - 1
= 0$ are precisely `Real.tribonacciConstant`, `Complex.tribonacciConj`, and its complex
conjugate. -/
theorem tribonacci_charEq_iff_complex (α : ℂ) :
    α ^ 3 - α ^ 2 - α - 1 = 0 ↔
      α = (Real.tribonacciConstant : ℂ) ∨ α = Complex.tribonacciConj ∨
        α = starRingEnd ℂ Complex.tribonacciConj := by
  have heval := congrArg (Polynomial.eval α) Polynomial.tribonacciPoly_map_complex_eq_mul_linear
  rw [Polynomial.tribonacciPoly_def] at heval
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
    eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_C] at heval
  rw [heval, mul_assoc, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero]

/-- The positive real cube-root radical $t = (19 + 3\sqrt{33})^{1/3}$ parametrizing the Cardano
expressions for the Tribonacci characteristic roots and Binet coefficients. -/
noncomputable def tribonacciRad : ℝ := (19 + 3 * √33) ^ ((1 : ℝ) / 3)

/-- Definitional expansion of `tribonacciRad`. -/
theorem tribonacciRad_def : tribonacciRad = (19 + 3 * √33) ^ ((1 : ℝ) / 3) := by rfl

/-- Identification of `tribonacciRad` with `Real.signedCbrt (19 + 3 * √33)`. -/
theorem tribonacciRad_eq_signedCbrt : tribonacciRad = Real.signedCbrt (19 + 3 * √33) := by
  rw [tribonacciRad_def, Real.signedCbrt_of_nonneg (by positivity)]

/-- Strict positivity of `tribonacciRad`. -/
theorem tribonacciRad_pos : 0 < tribonacciRad := by
  rw [tribonacciRad_eq_signedCbrt, Real.signedCbrt_pos_iff]; positivity

/-- Nonvanishing of `tribonacciRad`. -/
theorem tribonacciRad_ne_zero : tribonacciRad ≠ 0 := tribonacciRad_pos.ne'

/-- Lower bound `2 < tribonacciRad` reflecting $2^3 = 8 < 19 + 3\sqrt{33}$. -/
theorem two_lt_tribonacciRad : 2 < tribonacciRad := by
  have h2 : (2 : ℝ) = Real.signedCbrt 8 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.signedCbrt_cube]
  rw [h2, tribonacciRad_eq_signedCbrt, Real.signedCbrt_lt_signedCbrt_iff]
  linarith [Real.sqrt_nonneg 33]

/-- Defining cube identity $t^3 = 19 + 3\sqrt{33}$ for `tribonacciRad`. -/
theorem tribonacciRad_pow_three : tribonacciRad ^ 3 = 19 + 3 * √33 := by
  rw [tribonacciRad_eq_signedCbrt, Real.signedCbrt_pow_three]

/-- Rational-exponent identity $(19 + 3\sqrt{33})^{2/3} = t^2$ in terms of `tribonacciRad`. -/
theorem rpow_two_thirds_eq_tribonacciRad_sq :
    (19 + 3 * √33) ^ ((2 : ℝ) / 3) = tribonacciRad ^ 2 := by
  rw [tribonacciRad_def, show ((2 : ℝ) / 3) = ((1 : ℝ) / 3) * (2 : ℝ) by ring,
    Real.rpow_mul (by positivity), Real.rpow_two]

/-- Complementary cube-root identity $\sqrt[3]{19 - 3\sqrt{33}} = 4 / t$ arising from
$(19 + 3\sqrt{33})(19 - 3\sqrt{33}) = 64 = 4^3$. -/
theorem signedCbrt_nineteen_sub_eq_div_tribonacciRad :
    Real.signedCbrt (19 - 3 * √33) = 4 / tribonacciRad := by
  have hsq : √33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  have hprod : (19 + 3 * √33) * (19 - 3 * √33) = 4 ^ 3 := by linear_combination -9 * hsq
  have hcbrt : Real.signedCbrt (19 + 3 * √33) * Real.signedCbrt (19 - 3 * √33) = 4 := by
    rw [← Real.signedCbrt_mul, hprod, Real.signedCbrt_cube]
  rw [← tribonacciRad_eq_signedCbrt] at hcbrt
  exact eq_div_of_mul_eq tribonacciRad_ne_zero (by linarith)

private lemma sqrt3_mul_sqrt11 : √3 * √11 = √33 := by
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]; norm_num

private lemma tribonacciRad_pow_six_eq :
    tribonacciRad ^ 6 - 38 * tribonacciRad ^ 3 + 64 = 0 := by
  have hsq : √33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  have hsub : (tribonacciRad ^ 3 - 19) ^ 2 = 9 * √33 ^ 2 := by rw [tribonacciRad_pow_three]; ring
  rw [hsq] at hsub
  linear_combination hsub

/-- Repaired Cardano radical expression $\alpha_1 = (t^2 + t + 4) / (3t)$ for the dominant real
root of the Tribonacci characteristic cubic, viewed in $\mathbb{C}$. -/
noncomputable def tribonacciRoot1 : ℂ :=
  (((tribonacciRad ^ 2 + tribonacciRad + 4) / (3 * tribonacciRad) : ℝ) : ℂ)

/-- Definitional expansion of `tribonacciRoot1`. -/
theorem tribonacciRoot1_def :
    tribonacciRoot1 =
      (((tribonacciRad ^ 2 + tribonacciRad + 4) / (3 * tribonacciRad) : ℝ) : ℂ) := by rfl

/-- Rational-exponent radical form of `tribonacciRoot1`. -/
theorem tribonacciRoot1_eq_rpow :
    tribonacciRoot1 =
      ((((19 + 3 * √33) ^ ((2 : ℝ) / 3) + (19 + 3 * √33) ^ ((1 : ℝ) / 3) + 4) /
        (3 * (19 + 3 * √33) ^ ((1 : ℝ) / 3)) : ℝ) : ℂ) := by
  rw [tribonacciRoot1_def, rpow_two_thirds_eq_tribonacciRad_sq, ← tribonacciRad_def]

/-- Cardano radical expression $\alpha_2 = (t^2(-1 + i\sqrt{3}) + 2t - 4(1 + i\sqrt{3})) / (6t)$
for the upper-half-plane complex root of the Tribonacci characteristic cubic. -/
noncomputable def tribonacciRoot2 : ℂ :=
  ((tribonacciRad ^ 2 : ℂ) * (-1 + Complex.I * √3) + 2 * (tribonacciRad : ℂ) -
      4 * (1 + Complex.I * √3)) / (6 * (tribonacciRad : ℂ))

/-- Definitional expansion of `tribonacciRoot2`. -/
theorem tribonacciRoot2_def :
    tribonacciRoot2 =
      ((tribonacciRad ^ 2 : ℂ) * (-1 + Complex.I * √3) + 2 * (tribonacciRad : ℂ) -
          4 * (1 + Complex.I * √3)) / (6 * (tribonacciRad : ℂ)) := by rfl

/-- Rational-exponent radical form of `tribonacciRoot2`. -/
theorem tribonacciRoot2_eq_rpow :
    tribonacciRoot2 =
      ((((19 + 3 * √33) ^ ((2 : ℝ) / 3) : ℝ) : ℂ) * (-1 + Complex.I * √3) +
          2 * (((19 + 3 * √33) ^ ((1 : ℝ) / 3) : ℝ) : ℂ) - 4 * (1 + Complex.I * √3)) /
        (6 * (((19 + 3 * √33) ^ ((1 : ℝ) / 3) : ℝ) : ℂ)) := by
  rw [tribonacciRoot2_def, rpow_two_thirds_eq_tribonacciRad_sq, ← tribonacciRad_def]
  push_cast; rfl

/-- Repaired Cardano radical expression
$\alpha_3 = (t^2(-1 - i\sqrt{3}) + 2t - 4(1 - i\sqrt{3})) / (6t)$ for the lower-half-plane complex
root of the Tribonacci characteristic cubic. -/
noncomputable def tribonacciRoot3 : ℂ :=
  ((tribonacciRad ^ 2 : ℂ) * (-1 - Complex.I * √3) + 2 * (tribonacciRad : ℂ) -
      4 * (1 - Complex.I * √3)) / (6 * (tribonacciRad : ℂ))

/-- Definitional expansion of `tribonacciRoot3`. -/
theorem tribonacciRoot3_def :
    tribonacciRoot3 =
      ((tribonacciRad ^ 2 : ℂ) * (-1 - Complex.I * √3) + 2 * (tribonacciRad : ℂ) -
          4 * (1 - Complex.I * √3)) / (6 * (tribonacciRad : ℂ)) := by rfl

/-- Rational-exponent radical form of `tribonacciRoot3`. -/
theorem tribonacciRoot3_eq_rpow :
    tribonacciRoot3 =
      ((((19 + 3 * √33) ^ ((2 : ℝ) / 3) : ℝ) : ℂ) * (-1 - Complex.I * √3) +
          2 * (((19 + 3 * √33) ^ ((1 : ℝ) / 3) : ℝ) : ℂ) - 4 * (1 - Complex.I * √3)) /
        (6 * (((19 + 3 * √33) ^ ((1 : ℝ) / 3) : ℝ) : ℂ)) := by
  rw [tribonacciRoot3_def, rpow_two_thirds_eq_tribonacciRad_sq, ← tribonacciRad_def]
  push_cast; rfl

/-- `tribonacciRoot1` equals the canonical Tribonacci constant `Real.tribonacciConstant`. -/
theorem tribonacciRoot1_eq : tribonacciRoot1 = (Real.tribonacciConstant : ℂ) := by
  rw [tribonacciRoot1_def]; congr 1
  rw [Real.tribonacciConstant_eq_radical, ← tribonacciRad_eq_signedCbrt,
    signedCbrt_nineteen_sub_eq_div_tribonacciRad]
  field_simp [tribonacciRad_ne_zero]; ring

/-- `tribonacciRoot3` is the complex conjugate of `tribonacciRoot2`. -/
theorem tribonacciRoot3_eq_conj : tribonacciRoot3 = starRingEnd ℂ tribonacciRoot2 := by
  rw [tribonacciRoot3_def, tribonacciRoot2_def]
  simp only [map_div₀, map_sub, map_add, map_mul, map_pow, map_neg, map_one, map_ofNat,
    Complex.conj_ofReal, Complex.conj_I]
  ring

/-- `tribonacciRoot1` satisfies $\alpha_1^3 - \alpha_1^2 - \alpha_1 - 1 = 0$. -/
theorem tribonacciRoot1_charEq :
    tribonacciRoot1 ^ 3 - tribonacciRoot1 ^ 2 - tribonacciRoot1 - 1 = 0 := by
  rw [tribonacciRoot1_eq]
  exact (tribonacci_charEq_iff_complex _).mpr (Or.inl rfl)

private lemma complex_sq_sqrt3 : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num), Complex.ofReal_ofNat]

private lemma complex_sq_sqrt11 : ((√11 : ℝ) : ℂ) ^ 2 = 11 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num), Complex.ofReal_ofNat]

private lemma complex_sqrt33_eq : ((√33 : ℝ) : ℂ) = ((√3 : ℝ) : ℂ) * ((√11 : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul, sqrt3_mul_sqrt11]

private lemma complex_tribonacciRad_pow_three :
    (tribonacciRad : ℂ) ^ 3 = 19 + 3 * ((√3 : ℝ) : ℂ) * ((√11 : ℝ) : ℂ) := by
  have h : tribonacciRad ^ 3 = 19 + 3 * √3 * √11 := by
    rw [tribonacciRad_pow_three, ← sqrt3_mul_sqrt11]; ring
  simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_ofNat] using congrArg (Complex.ofReal : ℝ → ℂ) h

private lemma complex_tribonacciRad_pow_six :
    (tribonacciRad : ℂ) ^ 6 - 38 * (tribonacciRad : ℂ) ^ 3 + 64 = 0 := by
  simpa only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_zero] using
    congrArg (Complex.ofReal : ℝ → ℂ) tribonacciRad_pow_six_eq

/-- `tribonacciRoot2` satisfies $\alpha_2^3 - \alpha_2^2 - \alpha_2 - 1 = 0$. -/
theorem tribonacciRoot2_charEq :
    tribonacciRoot2 ^ 3 - tribonacciRoot2 ^ 2 - tribonacciRoot2 - 1 = 0 := by
  have ht0 : 6 * (tribonacciRad : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr tribonacciRad_ne_zero)
  apply mul_left_cancel₀ (pow_ne_zero 3 ht0)
  rw [mul_zero, tribonacciRoot2_def]
  set N : ℂ := (tribonacciRad ^ 2 : ℂ) * (-1 + Complex.I * √3) + 2 * (tribonacciRad : ℂ) -
    4 * (1 + Complex.I * √3)
  set D : ℂ := 6 * (tribonacciRad : ℂ)
  have hclear : D ^ 3 * ((N / D) ^ 3 - (N / D) ^ 2 - (N / D) - 1) =
      N ^ 3 - D * N ^ 2 - D ^ 2 * N - D ^ 3 := by field_simp [ht0]
  rw [hclear]; dsimp only [N, D]; clear ht0 hclear N D
  have hs3 := complex_sq_sqrt3
  have ht6 := complex_tribonacciRad_pow_six
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  grind

private lemma tribonacciRoot2_re_im :
    tribonacciRoot2 =
      (((-(tribonacciRad ^ 2) + 2 * tribonacciRad - 4) / (6 * tribonacciRad) : ℝ) : ℂ) +
        ((√3 * (tribonacciRad ^ 2 - 4) / (6 * tribonacciRad) : ℝ) : ℂ) * Complex.I := by
  have ht0 : (tribonacciRad : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr tribonacciRad_ne_zero
  rw [tribonacciRoot2_def]; push_cast; field_simp [ht0]; ring

private lemma tribonacciRoot2_im_pos : 0 < tribonacciRoot2.im := by
  rw [tribonacciRoot2_re_im]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
    mul_zero, Complex.I_im, mul_one, add_zero, zero_add]
  have hsub : 0 < tribonacciRad ^ 2 - 4 := sub_pos.mpr (by nlinarith [two_lt_tribonacciRad])
  have ht : 0 < tribonacciRad := tribonacciRad_pos
  positivity

/-- `tribonacciRoot2` equals the canonical upper-half-plane root `Complex.tribonacciConj`. -/
theorem tribonacciRoot2_eq : tribonacciRoot2 = Complex.tribonacciConj := by
  rcases (tribonacci_charEq_iff_complex tribonacciRoot2).mp tribonacciRoot2_charEq with
    h1 | h2 | h3
  · exfalso
    have him := congrArg Complex.im h1
    simp only [Complex.ofReal_im] at him
    linarith [tribonacciRoot2_im_pos]
  · exact h2
  · exfalso
    have him := congrArg Complex.im h3
    simp only [Complex.conj_im] at him
    linarith [tribonacciRoot2_im_pos, Complex.tribonacciConj_im_pos]

/-- `tribonacciRoot3` equals the lower-half-plane conjugate root
`starRingEnd ℂ Complex.tribonacciConj`. -/
theorem tribonacciRoot3_eq : tribonacciRoot3 = starRingEnd ℂ Complex.tribonacciConj := by
  rw [tribonacciRoot3_eq_conj, tribonacciRoot2_eq]

/-- `tribonacciRoot3` satisfies $\alpha_3^3 - \alpha_3^2 - \alpha_3 - 1 = 0$. -/
theorem tribonacciRoot3_charEq :
    tribonacciRoot3 ^ 3 - tribonacciRoot3 ^ 2 - tribonacciRoot3 - 1 = 0 := by
  rw [tribonacciRoot3_eq]
  exact (tribonacci_charEq_iff_complex _).mpr (Or.inr (Or.inr rfl))

private lemma tribonacciRoot1_ne_zero : tribonacciRoot1 ≠ 0 := by
  rw [tribonacciRoot1_eq]; exact Complex.ofReal_ne_zero.mpr Real.tribonacciConstant_ne_zero

private lemma tribonacciRoot2_ne_zero : tribonacciRoot2 ≠ 0 := by
  intro h0; have h := tribonacciRoot2_charEq; rw [h0] at h; norm_num at h

private lemma tribonacciRoot3_ne_zero : tribonacciRoot3 ≠ 0 := by
  intro h0; have h := tribonacciRoot3_charEq; rw [h0] at h; norm_num at h

private lemma tribonacciRoot1_ne_root2 : tribonacciRoot1 ≠ tribonacciRoot2 := by
  rw [tribonacciRoot1_eq, tribonacciRoot2_eq]
  exact (Complex.tribonacciConj_ne_ofReal Real.tribonacciConstant).symm

private lemma tribonacciRoot1_ne_root3 : tribonacciRoot1 ≠ tribonacciRoot3 := by
  intro h
  have him := congrArg Complex.im h
  rw [tribonacciRoot1_eq, tribonacciRoot3_eq] at him
  simp only [Complex.ofReal_im, Complex.conj_im] at him
  linarith [Complex.tribonacciConj_im_pos]

private lemma tribonacciRoot2_ne_root3 : tribonacciRoot2 ≠ tribonacciRoot3 := by
  rw [tribonacciRoot2_eq, tribonacciRoot3_eq]; exact Complex.tribonacciConj_ne_conj

/-! ### Exact radical coefficients and bilateral Tribonacci explicit formula -/

/-- Exact radical coefficient $C_1$ in the explicit bilateral Tribonacci formula. -/
noncomputable def tribonacciC1 : ℂ :=
  (((1 / 2 : ℝ) * (tribonacciRad + 2) * (19 + 3 * √3 * √11) /
      (√33 * tribonacciRad ^ 2 + 2 * √11 * tribonacciRad * √3 + 23 * √33 +
        9 * tribonacciRad ^ 2 + 18 * tribonacciRad + 135) : ℝ) : ℂ)

/-- Definitional expansion of `tribonacciC1`. -/
theorem tribonacciC1_def :
    tribonacciC1 =
      (((1 / 2 : ℝ) * (tribonacciRad + 2) * (19 + 3 * √3 * √11) /
          (√33 * tribonacciRad ^ 2 + 2 * √11 * tribonacciRad * √3 + 23 * √33 +
            9 * tribonacciRad ^ 2 + 18 * tribonacciRad + 135) : ℝ) : ℂ) := by rfl

/-- Exact radical coefficient $C_2$ in the explicit bilateral Tribonacci formula. -/
noncomputable def tribonacciC2 : ℂ :=
  (-Complex.I / 12) *
    (-9 * Complex.I * √11 + 4 * Complex.I * tribonacciRad * √3 - 9 * √33 -
      19 * Complex.I * √3 - 12 * tribonacciRad - 57) * √3 * tribonacciRad /
    (99 + 19 * √3 * √11)

/-- Definitional expansion of `tribonacciC2`. -/
theorem tribonacciC2_def :
    tribonacciC2 =
      (-Complex.I / 12) *
        (-9 * Complex.I * √11 + 4 * Complex.I * tribonacciRad * √3 - 9 * √33 -
          19 * Complex.I * √3 - 12 * tribonacciRad - 57) * √3 * tribonacciRad /
        (99 + 19 * √3 * √11) := by rfl

/-- Exact radical coefficient $C_3$ in the explicit bilateral Tribonacci formula. -/
noncomputable def tribonacciC3 : ℂ :=
  (-Complex.I / 12) * √3 * tribonacciRad *
    (-9 * Complex.I * √11 + 4 * Complex.I * tribonacciRad * √3 + 9 * √33 -
      19 * Complex.I * √3 + 12 * tribonacciRad + 57) / (99 + 19 * √33)

/-- Definitional expansion of `tribonacciC3`. -/
theorem tribonacciC3_def :
    tribonacciC3 =
      (-Complex.I / 12) * √3 * tribonacciRad *
        (-9 * Complex.I * √11 + 4 * Complex.I * tribonacciRad * √3 + 9 * √33 -
          19 * Complex.I * √3 + 12 * tribonacciRad + 57) / (99 + 19 * √33) := by rfl

/-- `tribonacciC3` is the complex conjugate of `tribonacciC2`. -/
theorem tribonacciC3_eq_conj : tribonacciC3 = starRingEnd ℂ tribonacciC2 := by
  rw [tribonacciC3_def, tribonacciC2_def, complex_sqrt33_eq]
  simp only [map_div₀, map_mul, map_sub, map_add, map_neg, map_ofNat, Complex.conj_ofReal,
    Complex.conj_I]
  ring

/-- Lagrange interpolation formula $C_1 = 1 / ((\alpha_1 - \alpha_2)(\alpha_1 - \alpha_3))$. -/
theorem tribonacciC1_eq_inv_prod :
    tribonacciC1 =
      1 / ((tribonacciRoot1 - tribonacciRoot2) * (tribonacciRoot1 - tribonacciRoot3)) := by
  have hprod_ne : (tribonacciRoot1 - tribonacciRoot2) * (tribonacciRoot1 - tribonacciRoot3) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr tribonacciRoot1_ne_root2)
      (sub_ne_zero.mpr tribonacciRoot1_ne_root3)
  refine eq_div_of_mul_eq hprod_ne ?_
  have ht_pos : 0 < tribonacciRad := tribonacciRad_pos
  have ht_ne : tribonacciRad ≠ 0 := tribonacciRad_ne_zero
  have ht0 : (tribonacciRad : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_ne
  have h3t : 3 * (tribonacciRad : ℂ) ≠ 0 := mul_ne_zero (by norm_num) ht0
  have h6t : 6 * (tribonacciRad : ℂ) ≠ 0 := mul_ne_zero (by norm_num) ht0
  have hprod_eq :
      (tribonacciRoot1 - tribonacciRoot2) * (tribonacciRoot1 - tribonacciRoot3) =
        (((tribonacciRad ^ 4 + 4 * tribonacciRad ^ 2 + 16) /
          (3 * tribonacciRad ^ 2) : ℝ) : ℂ) := by
    rw [tribonacciRoot1_def, tribonacciRoot2_def, tribonacciRoot3_def]; push_cast
    rw [div_sub_div _ _ h3t h6t, div_sub_div _ _ h3t h6t, div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero h3t h6t) (mul_ne_zero h3t h6t))
        (mul_ne_zero (by norm_num) (pow_ne_zero 2 ht0))]
    have hs3 := complex_sq_sqrt3
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    grind
  rw [hprod_eq, tribonacciC1_def, ← Complex.ofReal_mul]
  suffices hreal :
      (1 / 2 : ℝ) * (tribonacciRad + 2) * (19 + 3 * √3 * √11) /
          (√33 * tribonacciRad ^ 2 + 2 * √11 * tribonacciRad * √3 + 23 * √33 +
            9 * tribonacciRad ^ 2 + 18 * tribonacciRad + 135) *
        ((tribonacciRad ^ 4 + 4 * tribonacciRad ^ 2 + 16) / (3 * tribonacciRad ^ 2)) = 1 by
    exact_mod_cast hreal
  have hden_pos :
      0 < √33 * tribonacciRad ^ 2 + 2 * √11 * tribonacciRad * √3 + 23 * √33 +
        9 * tribonacciRad ^ 2 + 18 * tribonacciRad + 135 := by positivity
  rw [div_mul_div_comm, div_eq_one_iff_eq
    (mul_ne_zero hden_pos.ne' (mul_ne_zero (by norm_num) (pow_ne_zero 2 ht_ne)))]
  have ht3 := tribonacciRad_pow_three
  have hs33 : √33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  have hs_mul := sqrt3_mul_sqrt11
  grind

/-- Lagrange interpolation formula $C_2 = 1 / ((\alpha_2 - \alpha_1)(\alpha_2 - \alpha_3))$. -/
theorem tribonacciC2_eq_inv_prod :
    tribonacciC2 =
      1 / ((tribonacciRoot2 - tribonacciRoot1) * (tribonacciRoot2 - tribonacciRoot3)) := by
  have hprod_ne : (tribonacciRoot2 - tribonacciRoot1) * (tribonacciRoot2 - tribonacciRoot3) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr tribonacciRoot1_ne_root2.symm)
      (sub_ne_zero.mpr tribonacciRoot2_ne_root3)
  refine eq_div_of_mul_eq hprod_ne ?_
  have ht0 : (tribonacciRad : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr tribonacciRad_ne_zero
  have h3t : 3 * (tribonacciRad : ℂ) ≠ 0 := mul_ne_zero (by norm_num) ht0
  have h6t : 6 * (tribonacciRad : ℂ) ≠ 0 := mul_ne_zero (by norm_num) ht0
  have hden_pos : (0 : ℝ) < 99 + 19 * √3 * √11 := by positivity
  have hden_ne : (99 + 19 * ((√3 : ℝ) : ℂ) * ((√11 : ℝ) : ℂ)) ≠ 0 := fun h0 ↦
    hden_pos.ne' (Complex.ofReal_injective (by
      simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
        Complex.ofReal_zero] using h0))
  have hprod_eq :
      (tribonacciRoot2 - tribonacciRoot1) * (tribonacciRoot2 - tribonacciRoot3) =
        ((tribonacciRad : ℂ) ^ 2 - 4) *
          (-((tribonacciRad : ℂ) ^ 2 - 4) - Complex.I * √3 * ((tribonacciRad : ℂ) ^ 2 + 4)) /
          (6 * (tribonacciRad : ℂ) ^ 2) := by
    rw [tribonacciRoot1_def, tribonacciRoot2_def, tribonacciRoot3_def]; push_cast
    rw [div_sub_div _ _ h6t h3t, div_sub_div _ _ h6t h6t, div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero h6t h3t) (mul_ne_zero h6t h6t))
        (mul_ne_zero (by norm_num) (pow_ne_zero 2 ht0))]
    have hs3 := complex_sq_sqrt3
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    grind
  rw [hprod_eq, tribonacciC2_def, complex_sqrt33_eq, div_mul_div_comm,
    div_eq_one_iff_eq (mul_ne_zero hden_ne (mul_ne_zero (by norm_num) (pow_ne_zero 2 ht0)))]
  clear hprod_ne hprod_eq ht0 h3t h6t hden_pos hden_ne
  have hs3 := complex_sq_sqrt3
  have hs11 := complex_sq_sqrt11
  have ht3 := complex_tribonacciRad_pow_three
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  grind

/-- Lagrange interpolation formula $C_3 = 1 / ((\alpha_3 - \alpha_1)(\alpha_3 - \alpha_2))$. -/
theorem tribonacciC3_eq_inv_prod :
    tribonacciC3 =
      1 / ((tribonacciRoot3 - tribonacciRoot1) * (tribonacciRoot3 - tribonacciRoot2)) := by
  have hr1 : starRingEnd ℂ tribonacciRoot1 = tribonacciRoot1 := by
    rw [tribonacciRoot1_def, Complex.conj_ofReal]
  have hr3 : starRingEnd ℂ tribonacciRoot3 = tribonacciRoot2 := by
    rw [tribonacciRoot3_eq_conj, RingHomCompTriple.comp_apply, RingHom.id_apply]
  rw [tribonacciC3_eq_conj, tribonacciC2_eq_inv_prod]
  simp only [map_div₀, map_one, map_mul, map_sub, ← tribonacciRoot3_eq_conj, hr1, hr3]

private lemma tribonacciC_lagrange :
    (tribonacciC1 + tribonacciC2 + tribonacciC3 = 0) ∧
      (tribonacciC1 * tribonacciRoot1 + tribonacciC2 * tribonacciRoot2 +
        tribonacciC3 * tribonacciRoot3 = 0) ∧
      (tribonacciC1 * tribonacciRoot1 ^ 2 + tribonacciC2 * tribonacciRoot2 ^ 2 +
        tribonacciC3 * tribonacciRoot3 ^ 2 = 1) := by
  have h12 : tribonacciRoot1 - tribonacciRoot2 ≠ 0 := sub_ne_zero.mpr tribonacciRoot1_ne_root2
  have h13 : tribonacciRoot1 - tribonacciRoot3 ≠ 0 := sub_ne_zero.mpr tribonacciRoot1_ne_root3
  have h21 : tribonacciRoot2 - tribonacciRoot1 ≠ 0 :=
    sub_ne_zero.mpr tribonacciRoot1_ne_root2.symm
  have h23 : tribonacciRoot2 - tribonacciRoot3 ≠ 0 := sub_ne_zero.mpr tribonacciRoot2_ne_root3
  have h31 : tribonacciRoot3 - tribonacciRoot1 ≠ 0 :=
    sub_ne_zero.mpr tribonacciRoot1_ne_root3.symm
  have h32 : tribonacciRoot3 - tribonacciRoot2 ≠ 0 :=
    sub_ne_zero.mpr tribonacciRoot2_ne_root3.symm
  rw [tribonacciC1_eq_inv_prod, tribonacciC2_eq_inv_prod, tribonacciC3_eq_inv_prod]
  refine ⟨by field_simp; ring, by field_simp; ring, by field_simp; ring⟩

/-- Zeroth initial-condition identity $C_1 + C_2 + C_3 = 0 = f_0$. -/
theorem tribonacciC_sum_zero : tribonacciC1 + tribonacciC2 + tribonacciC3 = 0 :=
  tribonacciC_lagrange.1

/-- First initial-condition identity $C_1 \alpha_1 + C_2 \alpha_2 + C_3 \alpha_3 = 0 = f_1$. -/
theorem tribonacciC_mul_root_sum_zero :
    tribonacciC1 * tribonacciRoot1 + tribonacciC2 * tribonacciRoot2 +
      tribonacciC3 * tribonacciRoot3 = 0 :=
  tribonacciC_lagrange.2.1

/-- Second initial-condition identity
$C_1 \alpha_1^2 + C_2 \alpha_2^2 + C_3 \alpha_3^2 = 1 = f_2$. -/
theorem tribonacciC_mul_root_sq_sum_one :
    tribonacciC1 * tribonacciRoot1 ^ 2 + tribonacciC2 * tribonacciRoot2 ^ 2 +
      tribonacciC3 * tribonacciRoot3 ^ 2 = 1 :=
  tribonacciC_lagrange.2.2

private lemma zpow_add_three_of_charEq {α : ℂ} (hα : α ≠ 0)
    (hchar : α ^ 3 - α ^ 2 - α - 1 = 0) (n : ℤ) :
    α ^ (n + 3) = α ^ n + α ^ (n + 1) + α ^ (n + 2) := by
  have h3 : α ^ (3 : ℤ) = 1 + α ^ (1 : ℤ) + α ^ (2 : ℤ) := by norm_cast; linear_combination hchar
  calc α ^ (n + 3) = α ^ n * α ^ (3 : ℤ) := zpow_add₀ hα n 3
    _ = α ^ n + α ^ n * α ^ (1 : ℤ) + α ^ n * α ^ (2 : ℤ) := by rw [h3]; ring
    _ = α ^ n + α ^ (n + 1) + α ^ (n + 2) := by rw [← zpow_add₀ hα n 1, ← zpow_add₀ hα n 2]

private lemma eq_of_bilateral_tribonacci_rec {u v : ℤ → ℂ}
    (hu : ∀ n : ℤ, u (n + 3) = u n + u (n + 1) + u (n + 2))
    (hv : ∀ n : ℤ, v (n + 3) = v n + v (n + 1) + v (n + 2))
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) :
    ∀ n : ℤ, u n = v n := by
  have hnonneg : ∀ k : ℕ, u k = v k := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      match k with
      | 0 => simpa using h0
      | 1 => simpa using h1
      | 2 => simpa using h2
      | m + 3 =>
        have hcast3 : (((m + 3 : ℕ) : ℤ)) = (m : ℤ) + 3 := by push_cast; ring
        have hcast2 : (((m + 2 : ℕ) : ℤ)) = (m : ℤ) + 2 := by push_cast; ring
        have hcast1 : (((m + 1 : ℕ) : ℤ)) = (m : ℤ) + 1 := by push_cast; ring
        rw [hcast3, hu, hv, ← hcast1, ← hcast2, ih m (by omega), ih (m + 1) (by omega),
          ih (m + 2) (by omega)]
  intro n
  by_cases hn : 0 ≤ n
  · lift n to ℕ using hn; exact hnonneg n
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -((k + 1 : ℕ) : ℤ) := ⟨(-n - 1).toNat, by omega⟩
    clear hn
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      have helper : ∀ m : ℤ, -((k + 1 : ℕ) : ℤ) < m → u m = v m := fun m hm ↦ by
        by_cases hm0 : 0 ≤ m
        · lift m to ℕ using hm0; exact hnonneg m
        · obtain ⟨j, rfl⟩ : ∃ j : ℕ, m = -((j + 1 : ℕ) : ℤ) := ⟨(-m - 1).toNat, by omega⟩
          exact ih j (by omega)
      linear_combination
        -hu (-((k + 1 : ℕ) : ℤ)) + hv (-((k + 1 : ℕ) : ℤ)) +
        helper (-((k + 1 : ℕ) : ℤ) + 3) (by omega) -
        helper (-((k + 1 : ℕ) : ℤ) + 1) (by omega) -
        helper (-((k + 1 : ℕ) : ℤ) + 2) (by omega)

/-- Explicit bilateral Tribonacci formula
$f_n = C_1 \alpha_1^n + C_2 \alpha_2^n + C_3 \alpha_3^n$ valid for all integers
$n \in \mathbb{Z}$. -/
theorem multinacci_three_explicit (n : ℤ) :
    (multinacci 3 n : ℂ) =
      tribonacciC1 * tribonacciRoot1 ^ n + tribonacciC2 * tribonacciRoot2 ^ n +
        tribonacciC3 * tribonacciRoot3 ^ n := by
  refine eq_of_bilateral_tribonacci_rec
    (u := fun m : ℤ ↦ (multinacci 3 m : ℂ))
    (v := fun m : ℤ ↦ tribonacciC1 * tribonacciRoot1 ^ m + tribonacciC2 * tribonacciRoot2 ^ m +
      tribonacciC3 * tribonacciRoot3 ^ m)
    (fun m ↦ by exact_mod_cast multinacci_three_add_three m)
    (fun m ↦ ?_) ?_ ?_ ?_ n
  · rw [zpow_add_three_of_charEq tribonacciRoot1_ne_zero tribonacciRoot1_charEq m,
      zpow_add_three_of_charEq tribonacciRoot2_ne_zero tribonacciRoot2_charEq m,
      zpow_add_three_of_charEq tribonacciRoot3_ne_zero tribonacciRoot3_charEq m]
    ring
  · have hm0 : multinacci 3 0 = 0 := multinacci_eq_zero_of_lt (lam := 3) (n := 0) (by decide)
    simp [hm0, tribonacciC_sum_zero]
  · have hm1 : multinacci 3 1 = 0 := multinacci_eq_zero_of_lt (lam := 3) (n := 1) (by decide)
    simp [hm1, tribonacciC_mul_root_sum_zero]
  · have hm2 : multinacci 3 2 = 1 := multinacci_sub_one (lam := 3) (by decide)
    simp [hm2, tribonacciC_mul_root_sq_sum_one]

/-! ### Source discrepancy counterexamples for the literal printed roots -/

/-- The literal printed radical expression $(t^2 + t + 4) / t$ for $\alpha_1$, which omits the
factor $3$ in the denominator and therefore equals $3\rho$. -/
noncomputable def printedTribonacciRoot1 : ℝ :=
  (tribonacciRad ^ 2 + tribonacciRad + 4) / tribonacciRad

/-- Definitional expansion of `printedTribonacciRoot1`. -/
theorem printedTribonacciRoot1_def :
    printedTribonacciRoot1 = (tribonacciRad ^ 2 + tribonacciRad + 4) / tribonacciRad := by rfl

/-- `printedTribonacciRoot1` equals $3$ times `Real.tribonacciConstant`. -/
theorem printedTribonacciRoot1_eq_three_mul :
    printedTribonacciRoot1 = 3 * Real.tribonacciConstant := by
  have hreal : (tribonacciRad ^ 2 + tribonacciRad + 4) / (3 * tribonacciRad) =
      Real.tribonacciConstant :=
    Complex.ofReal_injective (by rw [← tribonacciRoot1_def, tribonacciRoot1_eq])
  rw [printedTribonacciRoot1_def, ← hreal]
  field_simp [tribonacciRad_ne_zero]

/-- Counterexample showing that `printedTribonacciRoot1` is not a root of the Tribonacci
characteristic cubic $\alpha^3 - \alpha^2 - \alpha - 1 = 0$. -/
theorem printedTribonacciRoot1_not_charEq :
    printedTribonacciRoot1 ^ 3 - printedTribonacciRoot1 ^ 2 - printedTribonacciRoot1 - 1 ≠ 0 := by
  intro hzero
  have heq : printedTribonacciRoot1 = Real.tribonacciConstant :=
    Real.pow_three_eq_sq_add_self_add_one_iff.mp (by linarith)
  rw [printedTribonacciRoot1_eq_three_mul] at heq
  linarith [Real.tribonacciConstant_pos]

/-- The literal printed radical expression
$(t^2(1 - i\sqrt{3}) - 2t + 4(1 - i\sqrt{3})) / (6t)$ for $\alpha_3$. -/
noncomputable def printedTribonacciRoot3 : ℂ :=
  ((tribonacciRad ^ 2 : ℂ) * (1 - Complex.I * √3) - 2 * (tribonacciRad : ℂ) +
      4 * (1 - Complex.I * √3)) / (6 * (tribonacciRad : ℂ))

/-- Definitional expansion of `printedTribonacciRoot3`. -/
theorem printedTribonacciRoot3_def :
    printedTribonacciRoot3 =
      ((tribonacciRad ^ 2 : ℂ) * (1 - Complex.I * √3) - 2 * (tribonacciRad : ℂ) +
          4 * (1 - Complex.I * √3)) / (6 * (tribonacciRad : ℂ)) := by rfl

private lemma printedTribonacciRoot3_re_im :
    printedTribonacciRoot3 =
      (((tribonacciRad ^ 2 - 2 * tribonacciRad + 4) / (6 * tribonacciRad) : ℝ) : ℂ) +
        ((-√3 * (tribonacciRad ^ 2 + 4) / (6 * tribonacciRad) : ℝ) : ℂ) * Complex.I := by
  have ht0 : (tribonacciRad : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr tribonacciRad_ne_zero
  rw [printedTribonacciRoot3_def]; push_cast; field_simp [ht0]; ring

/-- Counterexample showing that `printedTribonacciRoot3` is not a root of the Tribonacci
characteristic cubic $\alpha^3 - \alpha^2 - \alpha - 1 = 0$. -/
theorem printedTribonacciRoot3_not_charEq :
    printedTribonacciRoot3 ^ 3 - printedTribonacciRoot3 ^ 2 - printedTribonacciRoot3 - 1 ≠ 0 := by
  intro hzero
  have hre_pos : 0 < printedTribonacciRoot3.re := by
    rw [printedTribonacciRoot3_re_im]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
    exact div_pos (by nlinarith [sq_nonneg (tribonacciRad - 1)])
      (mul_pos (by norm_num) tribonacciRad_pos)
  have him_neg : printedTribonacciRoot3.im < 0 := by
    rw [printedTribonacciRoot3_re_im]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_re,
      mul_zero, Complex.I_im, mul_one, add_zero, zero_add]
    have hs3 : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
    have ht2 : 0 < tribonacciRad ^ 2 + 4 := by positivity
    exact div_neg_of_neg_of_pos (by nlinarith) (mul_pos (by norm_num) tribonacciRad_pos)
  rcases (tribonacci_charEq_iff_complex printedTribonacciRoot3).mp hzero with h1 | h2 | h3
  · have him := congrArg Complex.im h1
    simp only [Complex.ofReal_im] at him; linarith
  · have him := congrArg Complex.im h2
    linarith [Complex.tribonacciConj_im_pos]
  · have hre := congrArg Complex.re h3
    simp only [Complex.conj_re, Complex.tribonacciConj_re] at hre
    linarith [Real.one_lt_tribonacciConstant]

/-! ### Higher-order multinacci characteristic polynomial and geometric eigenmodes -/

/-- Characteristic polynomial $X^\lambda - \sum_{m=0}^{\lambda-1} X^m \in \mathbb{C}[X]$ of the
$\lambda$-th order homogeneous generalized Fibonacci difference equation. -/
noncomputable def multinacciCharPoly (lam : ℕ) : Polynomial ℂ :=
  Polynomial.X ^ lam - ∑ m ∈ Finset.range lam, Polynomial.X ^ m

/-- Definitional expansion of `multinacciCharPoly`. -/
theorem multinacciCharPoly_def (lam : ℕ) :
    multinacciCharPoly lam = Polynomial.X ^ lam - ∑ m ∈ Finset.range lam, Polynomial.X ^ m := by
  rfl

/-- At order $\lambda = 2$, `multinacciCharPoly 2` is $X^2 - X - 1$. -/
theorem multinacciCharPoly_two :
    multinacciCharPoly 2 = Polynomial.X ^ 2 - Polynomial.X - 1 := by
  rw [multinacciCharPoly_def, Finset.sum_range_succ, Finset.sum_range_one]; ring

/-- At order $\lambda = 3$, `multinacciCharPoly 3` is $X^3 - X^2 - X - 1$. -/
theorem multinacciCharPoly_three :
    multinacciCharPoly 3 = Polynomial.X ^ 3 - Polynomial.X ^ 2 - Polynomial.X - 1 := by
  rw [multinacciCharPoly_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  ring

/-- The natural degree of `multinacciCharPoly lam` is `lam`. -/
theorem natDegree_multinacciCharPoly (lam : ℕ) :
    (multinacciCharPoly lam).natDegree = lam := by
  rcases Nat.eq_zero_or_pos lam with rfl | hlam
  · simp [multinacciCharPoly_def]
  · rw [multinacciCharPoly_def]
    have hsum_lt : (∑ m ∈ Finset.range lam, (Polynomial.X : ℂ[X]) ^ m).natDegree < lam := by
      refine (Polynomial.natDegree_sum_le (Finset.range lam)
        (fun m ↦ (Polynomial.X : ℂ[X]) ^ m)).trans_lt ?_
      rw [Finset.fold_max_lt]
      refine ⟨hlam, fun m hm ↦ ?_⟩
      simp only [Function.comp_apply, Polynomial.natDegree_X_pow]
      exact Finset.mem_range.mp hm
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt
      (by rwa [Polynomial.natDegree_X_pow]), Polynomial.natDegree_X_pow]

private lemma aeval_zero_multinacciCharPoly_ne_zero (lam : ℕ) :
    Polynomial.aeval (0 : ℂ) (multinacciCharPoly lam) ≠ 0 := by
  rw [multinacciCharPoly_def, map_sub, map_pow, aeval_X, map_sum]
  rcases lam with _ | k
  · simp
  · rw [Finset.sum_range_succ']; simp

/-- For every order $\lambda \in \mathbb{N}$ and $\alpha \in \mathbb{C}$, the bilateral geometric
sequence $n \mapsto \alpha^n$ satisfies the $\lambda$-th order homogeneous multinacci difference
equation $\alpha^{n+\lambda} = \sum_{m=0}^{\lambda-1} \alpha^{n+m}$ for all $n \in \mathbb{Z}$ if
and only if $\alpha$ is a root of `multinacciCharPoly lam`. -/
theorem geom_zpow_satisfies_multinacci_iff (lam : ℕ) (α : ℂ) :
    (∀ n : ℤ, α ^ (n + (lam : ℤ)) = ∑ m ∈ Finset.range lam, α ^ (n + (m : ℤ))) ↔
      Polynomial.aeval α (multinacciCharPoly lam) = 0 := by
  refine ⟨fun h ↦ ?_, fun hae ↦ ?_⟩
  · have h0 := h 0
    simp only [zero_add, zpow_natCast] at h0
    rw [multinacciCharPoly_def, map_sub, map_pow, aeval_X, map_sum]
    simp only [map_pow, aeval_X]
    exact sub_eq_zero.mpr h0
  · have hα : α ≠ 0 := fun h0 ↦ aeval_zero_multinacciCharPoly_ne_zero lam (h0 ▸ hae)
    have hpow : α ^ lam = ∑ m ∈ Finset.range lam, α ^ m := by
      rw [multinacciCharPoly_def, map_sub, map_pow, aeval_X, map_sum] at hae
      simp only [map_pow, aeval_X] at hae
      exact sub_eq_zero.mp hae
    intro n
    rw [zpow_add₀ hα, zpow_natCast, hpow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [← zpow_natCast, ← zpow_add₀ hα]

end Papers.arxiv_2003_11936
