module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Goutam Haldar, "Uniqueness of a meromorphic
   function and its linear difference polynomial sharing two sets with finite weight",
   arXiv:2009.12854, https://arxiv.org/abs/2009.12854. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Papers.arxiv_2009_12854.Defs

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Section 1 Polynomial Claims, Disproofs, and Repairs

Formal disproofs and repaired theorems under standard Lean axioms for the Banerjee--Ahamed
uniqueness polynomial `polyP` and the auxiliary rational function `ratW` from
`main.tex` (`arXiv:2009.12854v1`).

## Main declarations

* `Papers.arxiv_2009_12854.polyP_simple_zeros_disproof`: refutes the simple-zeros claim for
  `polyP` under the paper's literal `gammaVal` definition.
* `Papers.arxiv_2009_12854.polyP_simple_zeros_of_isPolyParamsCorrected`: proves simplicity of
  every root of `polyP` under the repaired parameter condition `IsPolyParamsCorrected`.
* `Papers.arxiv_2009_12854.polyP_corrected_nonvacuous`: exhibits a concrete parameter tuple and
  root jointly satisfying `IsPolyParamsCorrected` and `(polyP a b c d n m).eval z = 0`.
* `Papers.arxiv_2009_12854.ratW_sub_beta_disproof`: refutes the literal `W(\omega) = \beta`
  vanishing claim under `IsPolyParams`.
* `Papers.arxiv_2009_12854.ratW_sub_betaCorrected_eq`: proves the repaired triple-root
  factorization of `W(z) - a / \gamma_j^*` for each fixed root `\omega` of `IsOmegaRoot`.
* `Papers.arxiv_2009_12854.ratW_sub_beta_corrected_disproof`: shows that even with the corrected
  parameter `\gamma_j^*`, `(1.1f)` fails to contain `\prod_{j=1}^m (z - \omega_j)^3` when
  `m \ge 2`.

## Source correspondence

* `main.tex` (`arXiv:2009.12854v1`):
  - Line 127: `polyP` simple-zeros claim and `\gamma_j` expression.
  - Lines 129--133: `W(z) - \beta_j` factorization.

## Formalization Notes

* Under literal `\gamma_j` (`gammaVal`, omitting `\omega_j^{-n}`), `P(z)` can have a triple root
  (`z = -1` for `a = 1/3, b = 10/3, c = 5, d = 2, n = 5, m = 1`) and `W(\omega) \neq \beta`.
* Even after restoring `\omega_j^{-n}` (`gammaValCorrected`), the display for `W(z) - \beta_j`
  omits `\gamma_j` in the denominator and erroneously asserts simultaneous vanishing at all `m`
  distinct roots `\omega_1, \dots, \omega_m` when `m \ge 2`.
-/

public section

open Polynomial

namespace Papers.arxiv_2009_12854

private lemma deriv_X_sub_C_mul_eval (ω : ℂ) (p : ℂ[X]) :
    ((Polynomial.X - Polynomial.C ω) * p).derivative.eval ω = p.eval ω := by
  simp [Polynomial.derivative_mul]

private lemma deriv2_X_sub_C_mul (ω : ℂ) (g : ℂ[X]) :
    ((Polynomial.X - Polynomial.C ω) * g).derivative.derivative.eval ω =
      2 * g.derivative.eval ω := by
  rw [Polynomial.derivative_mul]
  simp only [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
    sub_zero, one_mul, Polynomial.derivative_add, Polynomial.derivative_mul,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, sub_self, zero_mul, add_zero]
  ring

private lemma deriv2_X_sub_C_sq_mul_eval (ω : ℂ) (p : ℂ[X]) :
    ((Polynomial.X - Polynomial.C ω) ^ 2 * p).derivative.derivative.eval ω = 2 * p.eval ω := by
  rw [pow_two, mul_assoc, deriv2_X_sub_C_mul, deriv_X_sub_C_mul_eval]

private lemma deriv3_X_sub_C_cube_mul_eval (ω : ℂ) (p : ℂ[X]) :
    ((Polynomial.X - Polynomial.C ω) ^ 3 * p).derivative.derivative.derivative.eval ω =
      6 * p.eval ω := by
  rw [show (3 : ℕ) = 1 + 2 by rfl, pow_add, pow_one, mul_assoc, Polynomial.derivative_mul]
  simp only [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
    one_mul, Polynomial.derivative_add, Polynomial.eval_add, deriv2_X_sub_C_mul,
    deriv2_X_sub_C_sq_mul_eval]
  ring

private lemma polyP_counterexample_factor :
    polyP (1 / 3 : ℂ) (10 / 3) 5 2 5 1 =
      Polynomial.C (1 / 3 : ℂ) * (Polynomial.X + 1) ^ 3 *
        (Polynomial.X ^ 2 - 3 * Polynomial.X + 6) := by
  rw [polyP_def]
  have h1 : (Polynomial.X + 1 : ℂ[X]) ^ 3 * (Polynomial.X ^ 2 - 3 * Polynomial.X + 6) =
      Polynomial.X ^ 5 + Polynomial.C 10 * Polynomial.X ^ 2 + Polynomial.C 15 * Polynomial.X +
        Polynomial.C 6 := by
    simp only [map_ofNat]
    ring
  rw [mul_assoc, h1, mul_add, mul_add, mul_add]
  simp only [← mul_assoc, ← Polynomial.C_mul]
  norm_num

private lemma isPolyParams_counterexample :
    IsPolyParams (1 / 3 : ℂ) (10 / 3) 5 2 5 1 := by
  rw [isPolyParams_def]
  refine ⟨by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, fun ω hω ↦ ?_⟩
  rw [isOmegaRoot_def] at hω
  have hω' : ω = -1 := by
    have hcalc : (2 : ℂ) * (5 : ℕ) * 2 / (5 * ((5 : ℕ) - (1 : ℕ))) = 1 := by norm_num
    rw [pow_one, hcalc] at hω
    exact eq_neg_of_add_eq_zero_left hω
  subst hω'
  rw [gammaVal_def]
  norm_num

/-- Disproof of the simple-zeros claim for `polyP` under literal `IsPolyParams`: when
`gammaVal` omits `\omega_j^{-n}`, the parameter tuple `(1/3, 10/3, 5, 2, 5, 1)` satisfies
`IsPolyParams` while `-1` is a root of `polyP` of multiplicity `3`. -/
theorem polyP_simple_zeros_disproof :
    ∃ (a b c d : ℂ) (n m : ℕ) (z₀ : ℂ),
      IsPolyParams a b c d n m ∧
        (polyP a b c d n m).eval z₀ = 0 ∧
        (polyP a b c d n m).derivative.eval z₀ = 0 ∧
        (polyP a b c d n m).rootMultiplicity z₀ = 3 := by
  refine ⟨1 / 3, 10 / 3, 5, 2, 5, 1, -1, isPolyParams_counterexample, ?_, ?_, ?_⟩
  · rw [polyP_eval]; norm_num
  · rw [polyP_counterexample_factor]
    simp [Polynomial.derivative_mul, Polynomial.derivative_pow]
  · rw [polyP_counterexample_factor]
    have hfac : (Polynomial.C (1 / 3 : ℂ) * (Polynomial.X + 1) ^ 3 *
        (Polynomial.X ^ 2 - 3 * Polynomial.X + 6)) ≠ 0 := by
      intro h0
      have hev := congrArg (fun p : Polynomial ℂ ↦ p.eval 0) h0
      simp at hev
    rw [Polynomial.rootMultiplicity_mul hfac, Polynomial.rootMultiplicity_mul (by
      intro h0
      have hev := congrArg (fun p : Polynomial ℂ ↦ p.eval 0) h0
      simp at hev)]
    have h1 : (Polynomial.C (1 / 3 : ℂ)).rootMultiplicity (-1) = 0 :=
      Polynomial.rootMultiplicity_eq_zero (by simp)
    have h2 : ((Polynomial.X + 1 : ℂ[X]) ^ 3).rootMultiplicity (-1) = 3 := by
      rw [show (Polynomial.X + 1 : ℂ[X]) = Polynomial.X - Polynomial.C (-1 : ℂ) by
        simp [sub_neg_eq_add], Polynomial.rootMultiplicity_X_sub_C_pow]
    have h3 : (Polynomial.X ^ 2 - 3 * Polynomial.X + 6 : ℂ[X]).rootMultiplicity (-1) = 0 :=
      Polynomial.rootMultiplicity_eq_zero (by simp; norm_num)
    rw [h1, h2, h3]

/-- Repaired simple-zeros property: once `gammaVal` is repaired to `gammaValCorrected` (restoring
the `\omega_j^{-n}` factor), `IsPolyParamsCorrected a b c d n m` guarantees that every root of
`polyP a b c d n m` is simple. -/
theorem polyP_simple_zeros_of_isPolyParamsCorrected {a b c d : ℂ} {n m : ℕ}
    (hp : IsPolyParamsCorrected a b c d n m) {z : ℂ}
    (hz : (polyP a b c d n m).eval z = 0) :
    (polyP a b c d n m).derivative.eval z ≠ 0 ∧
      (polyP a b c d n m).rootMultiplicity z = 1 := by
  rw [isPolyParamsCorrected_def] at hp
  rcases hp with ⟨hm1, h2mn, _, ha0, hb0, hc0, hd0, hdisc, _, hga⟩
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hnm0 : (n : ℂ) - m ≠ 0 := by
    intro h; exact absurd (sub_eq_zero.mp h) (by exact_mod_cast (by omega : n ≠ m))
  have hn2m0 : (n : ℂ) - 2 * m ≠ 0 := by
    intro h
    have : n = 2 * m := by exact_mod_cast sub_eq_zero.mp h
    omega
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0, polyP_eval, zero_pow (by omega), zero_pow (by omega), zero_pow (by omega)] at hz
    simp only [mul_zero, add_zero, zero_add] at hz
    exact hd0 hz
  have hderiv : (polyP a b c d n m).derivative.eval z ≠ 0 := by
    intro hdz
    have hP_eval : a * z ^ n + b * z ^ (2 * m) + c * z ^ m + d = 0 := by
      simpa [polyP_eval] using hz
    have hder_eval : (n : ℂ) * a * z ^ (n - 1) + (2 * m : ℂ) * b * z ^ (2 * m - 1) +
        (m : ℂ) * c * z ^ (m - 1) = 0 := by
      have hpe := polyP_def a b c d n m
      rw [hpe] at hdz
      simp only [Polynomial.derivative_add, Polynomial.derivative_C_mul,
        Polynomial.derivative_X_pow, Polynomial.derivative_C, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        add_zero] at hdz
      push_cast at hdz
      linear_combination hdz
    have hzder : (n : ℂ) * a * z ^ n + 2 * (m : ℂ) * b * z ^ (2 * m) +
        (m : ℂ) * c * z ^ m = 0 := by
      have hmul := congrArg (· * z) hder_eval
      simp only [zero_mul] at hmul
      have h1 : z ^ (n - 1) * z = z ^ n := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      have h2 : z ^ (2 * m - 1) * z = z ^ (2 * m) := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      have h3 : z ^ (m - 1) * z = z ^ m := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      linear_combination hmul - (n : ℂ) * a * h1 - 2 * (m : ℂ) * b * h2 - (m : ℂ) * c * h3
    have haz :
        a * z ^ n = -((2 * b * (m : ℂ) * z ^ (2 * m) + c * (m : ℂ) * z ^ m) / n) := by
      field_simp [hn0]
      linear_combination hzder
    have hquad : ((n : ℂ) - 2 * m) * b * (z ^ m) ^ 2 + ((n : ℂ) - m) * c * z ^ m +
        (n : ℂ) * d = 0 := by
      have hpow : z ^ (2 * m) = (z ^ m) ^ 2 := by rw [mul_comm, pow_mul]
      rw [hpow] at hP_eval haz
      have h1 : (n : ℂ) * (a * z ^ n + b * (z ^ m) ^ 2 + c * z ^ m + d) = 0 := by
        rw [hP_eval, mul_zero]
      have hnz : (n : ℂ) * (a * z ^ n) =
          -(2 * b * (m : ℂ) * (z ^ m) ^ 2 + c * (m : ℂ) * z ^ m) := by
        rw [haz]; field_simp [hn0]
      linear_combination h1 - hnz
    have hdisc_mul : ((n : ℂ) - m) ^ 2 * c ^ 2 = 4 * (n : ℂ) * ((n : ℂ) - 2 * m) * b * d := by
      have h1 := congrArg (· * (4 * b * d * ((n : ℂ) - m) ^ 2)) hdisc
      field_simp [hb0, hd0, hnm0] at h1
      linear_combination h1
    have hsq : (2 * ((n : ℂ) - 2 * m) * b * z ^ m + ((n : ℂ) - m) * c) ^ 2 = 0 := by
      linear_combination 4 * ((n : ℂ) - 2 * m) * b * hquad + hdisc_mul
    have hlin : 2 * ((n : ℂ) - 2 * m) * b * z ^ m + ((n : ℂ) - m) * c = 0 :=
      sq_eq_zero_iff.mp hsq
    have hzm_root : IsOmegaRoot c d n m z := by
      rw [isOmegaRoot_def]
      field_simp [hc0, hnm0]
      apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) (mul_ne_zero hn2m0 hb0))
      rw [mul_zero]
      linear_combination c * ((n : ℂ) - m) * hlin - hdisc_mul
    have ha_eq : a = gammaValCorrected b c n m z := by
      rw [gammaValCorrected_def]
      have hzn0 : z ^ n ≠ 0 := pow_ne_zero n hz0
      have h1 := congrArg (· / z ^ n) haz
      field_simp [hn0, hzn0] at h1 ⊢
      linear_combination h1
    exact hga z hzm_root ha_eq
  refine ⟨hderiv, ?_⟩
  have hP_ne : polyP a b c d n m ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval 0) h0
    rw [polyP_eval, zero_pow (by omega), zero_pow (by omega), zero_pow (by omega)] at hev
    simp only [mul_zero, add_zero, zero_add, Polynomial.eval_zero] at hev
    exact hd0 hev
  have hpos : 0 < (polyP a b c d n m).rootMultiplicity z :=
    (Polynomial.rootMultiplicity_pos hP_ne).mpr hz
  have hle : (polyP a b c d n m).rootMultiplicity z ≤ 1 := by
    rw [Polynomial.rootMultiplicity_le_iff hP_ne z 1]
    rintro ⟨Q, hQ⟩
    rw [show (1 + 1 : ℕ) = 2 by rfl, pow_two, mul_assoc] at hQ
    have hd := congrArg (fun p : ℂ[X] ↦ p.derivative.eval z) hQ
    rw [deriv_X_sub_C_mul_eval] at hd
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      sub_self, zero_mul] at hd
    exact hderiv hd
  omega

/-- Joint non-vacuity witness for `IsPolyParamsCorrected` and `polyP`: exhibits parameters
satisfying `IsPolyParamsCorrected` together with a root of `polyP`. -/
theorem polyP_corrected_nonvacuous :
    ∃ (a b c d : ℂ) (n m : ℕ) (z : ℂ),
      IsPolyParamsCorrected a b c d n m ∧ (polyP a b c d n m).eval z = 0 := by
  have hpc : IsPolyParamsCorrected 1 (10 / 3) 5 2 5 1 := by
    rw [isPolyParamsCorrected_def]
    refine ⟨by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, fun ω hω ↦ ?_⟩
    rw [isOmegaRoot_def] at hω
    have hω' : ω = -1 := by
      have hcalc : (2 : ℂ) * (5 : ℕ) * 2 / (5 * ((5 : ℕ) - (1 : ℕ))) = 1 := by norm_num
      rw [pow_one, hcalc] at hω
      exact eq_neg_of_add_eq_zero_left hω
    subst hω'
    rw [gammaValCorrected_def]
    norm_num
  have hdeg : 0 < (polyP (1 : ℂ) (10 / 3) 5 2 5 1).degree := by
    rw [polyP_def]
    have h5 : (Polynomial.C (1 : ℂ) * Polynomial.X ^ 5 +
        Polynomial.C (10 / 3 : ℂ) * Polynomial.X ^ (2 * 1) +
        Polynomial.C (5 : ℂ) * Polynomial.X ^ 1 + Polynomial.C (2 : ℂ)).degree = 5 := by
      compute_degree!
    rw [h5]
    decide
  obtain ⟨z, hz⟩ := Complex.exists_root hdeg
  exact ⟨1, 10 / 3, 5, 2, 5, 1, z, hpc, hz⟩

/-- Disproof of the literal `W(\omega) = \beta` vanishing identity under `IsPolyParams`:
`(1/3, 10/3, 5, 2, 5, 1)` and `\omega = -1` satisfy `IsPolyParams` and `IsOmegaRoot`, with
nonzero denominator in `ratW`, yet `ratW (1/3) (10/3) 5 2 5 1 (-1) \neq betaVal ... (-1)`. -/
theorem ratW_sub_beta_disproof :
    ∃ (a b c d : ℂ) (n m : ℕ) (ω : ℂ),
      IsPolyParams a b c d n m ∧ IsOmegaRoot c d n m ω ∧
        b * ω ^ (2 * m) + c * ω ^ m + d ≠ 0 ∧
        ratW a b c d n m ω ≠ betaVal a b c n m ω := by
  refine ⟨1 / 3, 10 / 3, 5, 2, 5, 1, -1, isPolyParams_counterexample, ?_, ?_, ?_⟩
  · rw [isOmegaRoot_def]; norm_num
  · norm_num
  · rw [ratW_def, betaVal_def, gammaVal_def]; norm_num

/-- Repaired fixed-root factorization of `W(z) - a / \gamma_j^*`: for every parameter tuple
satisfying `IsPolyParamsCorrected` and every root `\omega` of `IsOmegaRoot c d n m`, setting
`\gamma = gammaValCorrected b c n m \omega` and
`Q(z) = \gamma z^n + b z^(2m) + c z^m + d`, we have `\gamma \neq 0`, nonzero denominator of `W` at
`\omega`, `(X - C \omega)^3 ∣ Q`, exact root multiplicity `3` of `Q` at `\omega`, and
`W(z) - a / \gamma = -a Q(z) / (\gamma (b z^(2m) + c z^m + d))`. -/
theorem ratW_sub_betaCorrected_eq {a b c d : ℂ} {n m : ℕ}
    (hp : IsPolyParamsCorrected a b c d n m) {ω : ℂ} (hω : IsOmegaRoot c d n m ω) :
    let γ := gammaValCorrected b c n m ω
    let Q := Polynomial.C γ * Polynomial.X ^ n + Polynomial.C b * Polynomial.X ^ (2 * m) +
      Polynomial.C c * Polynomial.X ^ m + Polynomial.C d
    γ ≠ 0 ∧ b * ω ^ (2 * m) + c * ω ^ m + d ≠ 0 ∧
      (Polynomial.X - Polynomial.C ω) ^ 3 ∣ Q ∧ Q.rootMultiplicity ω = 3 ∧
      ∀ z : ℂ, b * z ^ (2 * m) + c * z ^ m + d ≠ 0 →
        ratW a b c d n m z - a / γ =
          -(a * Q.eval z) / (γ * (b * z ^ (2 * m) + c * z ^ m + d)) := by
  rw [isPolyParamsCorrected_def] at hp
  rcases hp with ⟨hm1, h2mn, _, _, hb0, hc0, hd0, hdisc, _, _⟩
  rw [isOmegaRoot_def] at hω
  intro γ Q
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hnm0 : (n : ℂ) - m ≠ 0 := fun h ↦
    absurd (sub_eq_zero.mp h) (by exact_mod_cast (by omega : n ≠ m))
  have hn2m0 : (n : ℂ) - 2 * m ≠ 0 := fun h ↦ by
    have : n = 2 * m := by exact_mod_cast sub_eq_zero.mp h
    omega
  have hωm_eq : ω ^ m = -(2 * (n : ℂ) * d / (c * ((n : ℂ) - m))) :=
    eq_neg_of_add_eq_zero_left hω
  have hωm_lin : c * ((n : ℂ) - m) * ω ^ m = -(2 * (n : ℂ) * d) := by
    rw [hωm_eq]; field_simp [hc0, hnm0]
  have hωm0 : ω ^ m ≠ 0 := by
    rw [hωm_eq, ne_eq, neg_eq_zero]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hn0) hd0) (mul_ne_zero hc0 hnm0)
  have hω0 : ω ≠ 0 := fun h ↦ hωm0 (by rw [h, zero_pow (by omega)])
  have hdisc_mul : ((n : ℂ) - m) ^ 2 * c ^ 2 = 4 * (n : ℂ) * ((n : ℂ) - 2 * m) * b * d := by
    have h1 := congrArg (· * (4 * b * d * ((n : ℂ) - m) ^ 2)) hdisc
    field_simp [hb0, hd0, hnm0] at h1
    linear_combination h1
  have h2bω :
      2 * b * ω ^ m + c = -(4 * b * d * (n : ℂ) * m / (c * ((n : ℂ) - m) ^ 2)) := by
    have hsq : ((n : ℂ) - m) ^ 2 * c ^ 2 - 4 * (n : ℂ) * ((n : ℂ) - m) * b * d =
        -(4 * b * d * (n : ℂ) * m) := by
      rw [hdisc_mul]; ring
    rw [hωm_eq]
    field_simp [hc0, hnm0]
    linear_combination hsq
  have hγ_ne : γ ≠ 0 := by
    dsimp [γ]
    simp only [gammaValCorrected_def, neg_eq_zero]
    have hnum : 2 * b * (m : ℂ) * ω ^ (2 * m) + c * (m : ℂ) * ω ^ m =
        (m : ℂ) * ω ^ m * (2 * b * ω ^ m + c) := by
      rw [show ω ^ (2 * m) = ω ^ m * ω ^ m by rw [two_mul, pow_add]]
      ring
    rw [hnum, h2bω]
    have hnz : -(4 * b * d * (n : ℂ) * m / (c * ((n : ℂ) - m) ^ 2)) ≠ 0 := by
      simp only [ne_eq, neg_eq_zero]
      exact div_ne_zero
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hb0) hd0) hn0) hm0)
        (mul_ne_zero hc0 (pow_ne_zero 2 hnm0))
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hm0 hωm0) hnz)
      (mul_ne_zero hn0 (pow_ne_zero n hω0))
  have hden_ne : b * ω ^ (2 * m) + c * ω ^ m + d ≠ 0 := by
    have hpow : ω ^ (2 * m) = (ω ^ m) ^ 2 := by rw [mul_comm, pow_mul]
    have hsq_lin : (c * ((n : ℂ) - m) * ω ^ m) ^ 2 = (-(2 * (n : ℂ) * d)) ^ 2 :=
      congrArg (· ^ 2) hωm_lin
    have hmul_eq : ((n : ℂ) - m) ^ 3 * c ^ 2 * (b * ω ^ (2 * m) + c * ω ^ m + d) =
        8 * b * (n : ℂ) * d ^ 2 * (m : ℂ) ^ 2 := by
      calc ((n : ℂ) - m) ^ 3 * c ^ 2 * (b * ω ^ (2 * m) + c * ω ^ m + d)
          = ((n : ℂ) - m) * b * (c * ((n : ℂ) - m) * ω ^ m) ^ 2 +
              ((n : ℂ) - m) ^ 2 * c ^ 2 * (c * ((n : ℂ) - m) * ω ^ m) +
              ((n : ℂ) - m) * d * (((n : ℂ) - m) ^ 2 * c ^ 2) := by rw [hpow]; ring
        _ = ((n : ℂ) - m) * b * (-(2 * (n : ℂ) * d)) ^ 2 +
              (4 * (n : ℂ) * ((n : ℂ) - 2 * m) * b * d) * (-(2 * (n : ℂ) * d)) +
              ((n : ℂ) - m) * d * (4 * (n : ℂ) * ((n : ℂ) - 2 * m) * b * d) := by
            rw [hsq_lin, hωm_lin, hdisc_mul]
        _ = 8 * b * (n : ℂ) * d ^ 2 * (m : ℂ) ^ 2 := by ring
    intro h0
    rw [h0, mul_zero] at hmul_eq
    have hrhs : 8 * b * (n : ℂ) * d ^ 2 * (m : ℂ) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hb0) hn0)
        (pow_ne_zero 2 hd0)) (pow_ne_zero 2 hm0)
    exact hrhs hmul_eq.symm
  have hγn : (n : ℂ) * γ * ω ^ n = -(2 * b * (m : ℂ) * ω ^ (2 * m) + c * (m : ℂ) * ω ^ m) := by
    dsimp [γ]
    rw [gammaValCorrected_def]
    have hωn0 : ω ^ n ≠ 0 := pow_ne_zero n hω0
    field_simp [hn0, hωn0]
  have hQ0 : Q.eval ω = 0 := by
    have hpow : ω ^ (2 * m) = (ω ^ m) ^ 2 := by rw [mul_comm, pow_mul]
    have hmul : (n : ℂ) * c ^ 2 * ((n : ℂ) - m) ^ 2 * Q.eval ω = 0 := by
      have hQe : Q.eval ω = γ * ω ^ n + b * ω ^ (2 * m) + c * ω ^ m + d := by
        dsimp [Q]; simp
      rw [hQe, hpow]
      have h1 : (n : ℂ) * (γ * ω ^ n + b * (ω ^ m) ^ 2 + c * ω ^ m + d) =
          ((n : ℂ) - 2 * m) * b * (ω ^ m) ^ 2 + ((n : ℂ) - m) * c * ω ^ m + (n : ℂ) * d := by
        rw [← hpow]; linear_combination hγn
      linear_combination c ^ 2 * ((n : ℂ) - m) ^ 2 * h1 +
        ((n : ℂ) - 2 * m) * b * (c * ((n : ℂ) - m) * ω ^ m - 2 * (n : ℂ) * d) * hωm_lin +
        c ^ 2 * ((n : ℂ) - m) ^ 2 * hωm_lin - (n : ℂ) * d * hdisc_mul
    have hfac : (n : ℂ) * c ^ 2 * ((n : ℂ) - m) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero hn0 (pow_ne_zero 2 hc0)) (pow_ne_zero 2 hnm0)
    exact (mul_eq_zero.mp hmul).resolve_left hfac
  have hQ1 : Q.derivative.eval ω = 0 := by
    have hder : ω * Q.derivative.eval ω =
        (n : ℂ) * γ * ω ^ n + 2 * (m : ℂ) * b * ω ^ (2 * m) + (m : ℂ) * c * ω ^ m := by
      dsimp [Q]
      simp only [Polynomial.derivative_add, Polynomial.derivative_C_mul,
        Polynomial.derivative_X_pow, Polynomial.derivative_C, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, add_zero]
      push_cast
      have h1 : ω * ω ^ (n - 1) = ω ^ n := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have h2 : ω * ω ^ (2 * m - 1) = ω ^ (2 * m) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have h3 : ω * ω ^ (m - 1) = ω ^ m := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      linear_combination γ * (n : ℂ) * h1 + b * (2 * (m : ℂ)) * h2 + c * (m : ℂ) * h3
    rw [hγn] at hder
    have hmul0 : ω * Q.derivative.eval ω = 0 := by linear_combination hder
    exact (mul_eq_zero.mp hmul0).resolve_left hω0
  have hQ2 : Q.derivative.derivative.eval ω = 0 := by
    have hpow : ω ^ (2 * m) = (ω ^ m) ^ 2 := by rw [mul_comm, pow_mul]
    have hder2 : ω ^ 2 * Q.derivative.derivative.eval ω =
        (n : ℂ) * ((n : ℂ) - 1) * γ * ω ^ n + 2 * (m : ℂ) * (2 * (m : ℂ) - 1) * b * ω ^ (2 * m) +
          (m : ℂ) * ((m : ℂ) - 1) * c * ω ^ m := by
      dsimp [Q]
      simp only [Polynomial.derivative_add, Polynomial.derivative_X_pow, Polynomial.derivative_C,
        add_zero, Polynomial.derivative_mul, zero_mul, zero_add, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      push_cast
      have h1 : ω ^ 2 * ω ^ (n - 1 - 1) = ω ^ n := by
        rw [Nat.sub_sub, ← pow_add, Nat.add_sub_cancel' (by omega)]
      have h2 : ω ^ 2 * ω ^ (2 * m - 1 - 1) = ω ^ (2 * m) := by
        rw [Nat.sub_sub, ← pow_add, Nat.add_sub_cancel' (by omega)]
      have hc1 : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; rfl
      have hc2 : (((2 * m - 1 : ℕ) : ℂ)) = 2 * (m : ℂ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; rfl
      rw [hc1, hc2]
      rcases eq_or_lt_of_le hm1 with rfl | hm2
      · simp only [Nat.cast_one, mul_one, sub_self, zero_mul, mul_zero, add_zero]
        linear_combination γ * (n : ℂ) * ((n : ℂ) - 1) * h1 + 2 * b * h2
      · have hm_ge2 : 2 ≤ m := hm2
        have h3 : ω ^ 2 * ω ^ (m - 1 - 1) = ω ^ m := by
          rw [Nat.sub_sub, ← pow_add, Nat.add_sub_cancel' (by omega)]
        have hc3 : (((m - 1 : ℕ) : ℂ)) = (m : ℂ) - 1 := by
          rw [Nat.cast_sub (by omega)]; push_cast; rfl
        rw [hc3]
        linear_combination γ * (n : ℂ) * ((n : ℂ) - 1) * h1 +
          b * (2 * (m : ℂ)) * (2 * (m : ℂ) - 1) * h2 +
          c * (m : ℂ) * ((m : ℂ) - 1) * h3
    have hmul_zero : c * ((n : ℂ) - m) * (ω ^ 2 * Q.derivative.derivative.eval ω) = 0 := by
      have hlin : ω ^ 2 * Q.derivative.derivative.eval ω =
          (m : ℂ) * ω ^ m * (2 * b * (2 * (m : ℂ) - n) * ω ^ m + c * ((m : ℂ) - n)) := by
        rw [hder2, show (n : ℂ) * ((n : ℂ) - 1) * γ * ω ^ n =
            ((n : ℂ) - 1) * ((n : ℂ) * γ * ω ^ n) by ring, hγn, hpow]
        ring
      rw [hlin]
      have hinner : c * ((n : ℂ) - m) * (2 * b * (2 * (m : ℂ) - n) * ω ^ m + c * ((m : ℂ) - n)) =
          0 := by
        linear_combination 2 * b * (2 * (m : ℂ) - n) * hωm_lin - hdisc_mul
      linear_combination (m : ℂ) * ω ^ m * hinner
    have hnz_rem : ω ^ 2 * Q.derivative.derivative.eval ω = 0 :=
      (mul_eq_zero.mp hmul_zero).resolve_left (mul_ne_zero hc0 hnm0)
    exact (mul_eq_zero.mp hnz_rem).resolve_left (pow_ne_zero 2 hω0)
  have hQ3 : Q.derivative.derivative.derivative.eval ω ≠ 0 := by
    have hder3 : ω ^ 3 * Q.derivative.derivative.derivative.eval ω =
        (n : ℂ) * ((n : ℂ) - 1) * ((n : ℂ) - 2) * γ * ω ^ n +
          2 * (m : ℂ) * (2 * (m : ℂ) - 1) * (2 * (m : ℂ) - 2) * b * ω ^ (2 * m) +
          (m : ℂ) * ((m : ℂ) - 1) * ((m : ℂ) - 2) * c * ω ^ m := by
      dsimp [Q]
      simp only [Polynomial.derivative_add, Polynomial.derivative_X_pow, Polynomial.derivative_C,
        add_zero, Polynomial.derivative_mul, zero_mul, zero_add, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      push_cast
      have h1 : ω ^ 3 * ω ^ (n - 1 - 1 - 1) = ω ^ n := by
        rw [Nat.sub_sub, Nat.sub_sub, ← pow_add, Nat.add_sub_cancel' (by omega)]
      have hc1 : ((n - 1 : ℕ) : ℂ) = (n : ℂ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; rfl
      have hc2 : (((n - 1 - 1 : ℕ) : ℂ)) = (n : ℂ) - 2 := by
        rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; rfl
      rw [hc1, hc2]
      rcases eq_or_lt_of_le hm1 with rfl | hm2
      · simp only [Nat.cast_one, mul_one, sub_self, zero_mul, mul_zero, add_zero]
        norm_num
        linear_combination γ * (n : ℂ) * ((n : ℂ) - 1) * ((n : ℂ) - 2) * h1
      · have hm_ge2 : 2 ≤ m := hm2
        have h2 : ω ^ 3 * ω ^ (2 * m - 1 - 1 - 1) = ω ^ (2 * m) := by
          rw [Nat.sub_sub, Nat.sub_sub, ← pow_add, Nat.add_sub_cancel' (by omega)]
        have hd1 : (((2 * m - 1 : ℕ) : ℂ)) = 2 * (m : ℂ) - 1 := by
          rw [Nat.cast_sub (by omega)]; push_cast; rfl
        have hd2 : (((2 * m - 1 - 1 : ℕ) : ℂ)) = 2 * (m : ℂ) - 2 := by
          rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; rfl
        rw [hd1, hd2]
        rcases eq_or_lt_of_le hm_ge2 with rfl | hm3
        · simp only [Nat.cast_ofNat, sub_self, mul_zero, zero_mul, add_zero]
          linear_combination γ * (n : ℂ) * ((n : ℂ) - 1) * ((n : ℂ) - 2) * h1 +
            b * 24 * h2
        · have hm_ge3 : 3 ≤ m := hm3
          have h3 : ω ^ 3 * ω ^ (m - 1 - 1 - 1) = ω ^ m := by
            rw [Nat.sub_sub, Nat.sub_sub, ← pow_add, Nat.add_sub_cancel' (by omega)]
          have he1 : (((m - 1 : ℕ) : ℂ)) = (m : ℂ) - 1 := by
            rw [Nat.cast_sub (by omega)]; push_cast; rfl
          have he2 : (((m - 1 - 1 : ℕ) : ℂ)) = (m : ℂ) - 2 := by
            rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; rfl
          rw [he1, he2]
          linear_combination γ * (n : ℂ) * ((n : ℂ) - 1) * ((n : ℂ) - 2) * h1 +
            b * (2 * (m : ℂ)) * (2 * (m : ℂ) - 1) * (2 * (m : ℂ) - 2) * h2 +
            c * (m : ℂ) * ((m : ℂ) - 1) * ((m : ℂ) - 2) * h3
    have h2b_eq : c * ((n : ℂ) - m) * (2 * b * (2 * (m : ℂ) - n) * ω ^ m + c * ((m : ℂ) - n)) =
        0 := by
      linear_combination 2 * b * (2 * (m : ℂ) - n) * hωm_lin - hdisc_mul
    have h2b_sub : 2 * b * (2 * (m : ℂ) - n) * ω ^ m = c * ((n : ℂ) - m) := by
      have h0 := (mul_eq_zero.mp h2b_eq).resolve_left (mul_ne_zero hc0 hnm0)
      linear_combination h0
    have hpow : ω ^ (2 * m) = (ω ^ m) ^ 2 := by rw [mul_comm, pow_mul]
    have hval : ω ^ 3 * Q.derivative.derivative.derivative.eval ω =
        c * (m : ℂ) ^ 2 * ((n : ℂ) - m) * ω ^ m := by
      rw [hder3, show (n : ℂ) * ((n : ℂ) - 1) * ((n : ℂ) - 2) * γ * ω ^ n =
          ((n : ℂ) - 1) * ((n : ℂ) - 2) * ((n : ℂ) * γ * ω ^ n) by ring, hγn, hpow]
      linear_combination (m : ℂ) * (2 * (m : ℂ) + (n : ℂ) - 3) * ω ^ m * h2b_sub
    intro h0
    rw [h0, mul_zero] at hval
    have hrhs : c * (m : ℂ) ^ 2 * ((n : ℂ) - m) * ω ^ m ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hc0 (pow_ne_zero 2 hm0)) hnm0) hωm0
    exact hrhs hval.symm
  obtain ⟨R₁, hR₁⟩ := Polynomial.dvd_iff_isRoot.mpr hQ0
  have hR₁_root : R₁.IsRoot ω := by
    have hd := congrArg (fun p : ℂ[X] ↦ p.derivative.eval ω) hR₁
    rw [deriv_X_sub_C_mul_eval] at hd
    exact hd.symm.trans hQ1
  obtain ⟨R₂, hR₂⟩ := Polynomial.dvd_iff_isRoot.mpr hR₁_root
  have hQ_sq : Q = (Polynomial.X - Polynomial.C ω) ^ 2 * R₂ := by
    rw [hR₁, hR₂]; ring
  have hR₂_root : R₂.IsRoot ω := by
    have hd := congrArg (fun p : ℂ[X] ↦ p.derivative.derivative.eval ω) hQ_sq
    rw [deriv2_X_sub_C_sq_mul_eval, hQ2] at hd
    exact (mul_eq_zero.mp hd.symm).resolve_left (by norm_num)
  obtain ⟨R₃, hR₃⟩ := Polynomial.dvd_iff_isRoot.mpr hR₂_root
  have hQ_cub : Q = (Polynomial.X - Polynomial.C ω) ^ 3 * R₃ := by
    rw [hQ_sq, hR₃]; ring
  have hdvd : (Polynomial.X - Polynomial.C ω) ^ 3 ∣ Q := ⟨R₃, hQ_cub⟩
  have hR₃_nroot : ¬ R₃.IsRoot ω := by
    intro hr
    have hd := congrArg (fun p : ℂ[X] ↦ p.derivative.derivative.derivative.eval ω) hQ_cub
    rw [deriv3_X_sub_C_cube_mul_eval, (hr : R₃.eval ω = 0), mul_zero] at hd
    exact hQ3 hd
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval 0) h0
    dsimp [Q] at hev
    rw [Polynomial.eval_zero, Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_pow, Polynomial.eval_pow, Polynomial.eval_X, zero_pow (by omega),
      zero_pow (by omega), zero_pow (by omega)] at hev
    simp only [mul_zero, add_zero, zero_add] at hev
    exact hd0 hev
  have hmult : Q.rootMultiplicity ω = 3 := by
    rw [hQ_cub, Polynomial.rootMultiplicity_mul (hQ_cub ▸ hQ_ne),
      Polynomial.rootMultiplicity_X_sub_C_pow, Polynomial.rootMultiplicity_eq_zero hR₃_nroot,
      add_zero]
  refine ⟨hγ_ne, hden_ne, hdvd, hmult, fun z hz ↦ ?_⟩
  rw [ratW_def]
  have hQe : Q.eval z = γ * z ^ n + b * z ^ (2 * m) + c * z ^ m + d := by dsimp [Q]; simp
  rw [hQe]
  field_simp [hγ_ne, hz]
  ring

/-- Disproof of the simultaneous multi-root factorization for `W(z) - \beta_j` even with
`gammaValCorrected`: for `(1, 25, 42, 21, 7, 2)`, `IsPolyParamsCorrected` holds and
`\omega_1, \omega_2` are distinct roots of `IsOmegaRoot`, yet
`W(\omega_1) = a / \gamma^*(\omega_1)` while `W(\omega_2) \neq a / \gamma^*(\omega_1)`. -/
theorem ratW_sub_beta_corrected_disproof :
    ∃ (a b c d : ℂ) (n m : ℕ) (ω₁ ω₂ : ℂ),
      IsPolyParamsCorrected a b c d n m ∧
        IsOmegaRoot c d n m ω₁ ∧ IsOmegaRoot c d n m ω₂ ∧ ω₁ ≠ ω₂ ∧
        b * ω₁ ^ (2 * m) + c * ω₁ ^ m + d ≠ 0 ∧
        b * ω₂ ^ (2 * m) + c * ω₂ ^ m + d ≠ 0 ∧
        ratW a b c d n m ω₁ = a / gammaValCorrected b c n m ω₁ ∧
        ratW a b c d n m ω₂ ≠ a / gammaValCorrected b c n m ω₁ := by
  set ω₁ : ℂ := Complex.I * (Real.sqrt (7 / 5) : ℂ)
  set ω₂ : ℂ := -ω₁
  have hω₁_sq : ω₁ ^ 2 = -(7 / 5 : ℂ) := by
    dsimp [ω₁]
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    push_cast
    ring
  have hω₁_ne : ω₁ ≠ 0 := by
    intro h0
    rw [h0] at hω₁_sq
    norm_num at hω₁_sq
  have hω₂_sq : ω₂ ^ 2 = -(7 / 5 : ℂ) := by dsimp [ω₂]; rw [neg_sq, hω₁_sq]
  have hp : IsPolyParamsCorrected 1 25 42 21 7 2 := by
    rw [isPolyParamsCorrected_def]
    refine ⟨by norm_num, by norm_num, by decide, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, fun ω hω heq ↦ ?_⟩
    rw [isOmegaRoot_def] at hω
    have hsq : ω ^ 2 = -(7 / 5 : ℂ) := by
      have hcalc : (2 : ℂ) * (7 : ℕ) * 21 / (42 * ((7 : ℕ) - (2 : ℕ))) = 7 / 5 := by norm_num
      rw [hcalc] at hω
      exact eq_neg_of_add_eq_zero_left hω
    have h4 : ω ^ 4 = 49 / 25 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq]; norm_num
    have h7 : ω ^ 7 = -(343 / 125 : ℂ) * ω := by
      rw [show (7 : ℕ) = 2 * 3 + 1 by rfl, pow_add, pow_mul, hsq, pow_one]; ring
    rw [gammaValCorrected_def] at heq
    rw [show (2 * 2 : ℕ) = 4 by rfl, show (2 : ℕ) = 2 by rfl, h4, hsq, h7] at heq
    have hω_ne : ω ≠ 0 := by
      intro h0
      rw [h0] at hsq
      norm_num at hsq
    have hω_real : ω = 200 / 49 := by
      field_simp [hω_ne] at heq
      apply mul_left_cancel₀ (by norm_num : (12005 : ℂ) ≠ 0)
      linear_combination heq
    rw [hω_real] at hsq
    have hre := congrArg Complex.re hsq
    norm_num at hre
  have hr1 : IsOmegaRoot 42 21 7 2 ω₁ := by
    rw [isOmegaRoot_def, hω₁_sq]; norm_num
  have hr2 : IsOmegaRoot 42 21 7 2 ω₂ := by
    rw [isOmegaRoot_def, hω₂_sq]; norm_num
  have h14 : ω₁ ^ 4 = 49 / 25 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hω₁_sq]; norm_num
  have h17 : ω₁ ^ 7 = -(343 / 125 : ℂ) * ω₁ := by
    rw [show (7 : ℕ) = 2 * 3 + 1 by rfl, pow_add, pow_mul, hω₁_sq, pow_one]; ring
  have h24 : ω₂ ^ 4 = 49 / 25 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hω₂_sq]; norm_num
  have h27 : ω₂ ^ 7 = (343 / 125 : ℂ) * ω₁ := by
    dsimp [ω₂]; rw [Odd.neg_pow (by decide) ω₁, h17]; ring
  refine ⟨1, 25, 42, 21, 7, 2, ω₁, ω₂, hp, hr1, hr2, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    apply hω₁_ne
    dsimp [ω₂] at h0
    linear_combination h0 / 2
  · rw [show (2 * 2 : ℕ) = 4 by rfl, h14, hω₁_sq]; norm_num
  · rw [show (2 * 2 : ℕ) = 4 by rfl, h24, hω₂_sq]; norm_num
  · rw [ratW_def, gammaValCorrected_def, show (2 * 2 : ℕ) = 4 by rfl, h14, hω₁_sq, h17]
    field_simp [hω₁_ne]
    ring
  · rw [ratW_def, gammaValCorrected_def, show (2 * 2 : ℕ) = 4 by rfl, h14, hω₁_sq, h17, h24,
      hω₂_sq, h27]
    intro h0
    field_simp [hω₁_ne] at h0
    norm_num at h0

end Papers.arxiv_2009_12854
