module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgueni Dinvay, "Travelling waves in the
   Boussinesq type systems", arXiv:2011.09543, https://arxiv.org/abs/2011.09543, DOI:
   https://doi.org/10.1016/j.matpur.2022.04.006. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Concrete Rational Symbols for the `(a, b, c, d)`-Boussinesq System

This module provides pure real-analytic properties of the rational Fourier multiplier symbols
`abcdM`, `abcdF`, `abcdG`, and `abcdH` parametrized by `(a, b, c, d)` under the admissibility
conditions Eqs. (5.1)–(5.4) of Section 5.1 in Evgueni Dinvay, *Travelling waves in the Boussinesq
type systems* (`arXiv:2011.09543v2`, `draft_03.tex`).

## Main declarations

- `Papers.arxiv_2011_09543.abcdM`, `Papers.arxiv_2011_09543.abcdF`,
  `Papers.arxiv_2011_09543.abcdG`, `Papers.arxiv_2011_09543.abcdH`:
  the `(a, b, c, d)`-Boussinesq rational symbols.
- `Papers.arxiv_2011_09543.contDiff_abcdM`, `Papers.arxiv_2011_09543.contDiff_abcdF`,
  `Papers.arxiv_2011_09543.contDiff_abcdG`, `Papers.arxiv_2011_09543.contDiff_abcdH`:
  global `C^∞` smoothness under `a, c ≤ 0` and `b, d ≥ 0`.
- `Papers.arxiv_2011_09543.iteratedDeriv_two_abcdM_zero`:
  exact second derivative `-(a + b + c + d)` at `0`.
- `Papers.arxiv_2011_09543.exists_abcdM_le_lt_one`:
  uniform strict upper bound away from `0`.
- `Papers.arxiv_2011_09543.exists_abs_abcdF_le`, `Papers.arxiv_2011_09543.exists_abs_abcdG_le`,
  `Papers.arxiv_2011_09543.exists_abs_abcdH_le`,
  `Papers.arxiv_2011_09543.exists_abs_deriv_abcdM_le`,
  `Papers.arxiv_2011_09543.exists_abs_deriv_abcdF_le`,
  `Papers.arxiv_2011_09543.exists_abs_deriv_abcdG_le`,
  `Papers.arxiv_2011_09543.exists_abs_deriv_abcdH_le`:
  global symbol and derivative bounds for the `(a, b, c, d)` family.

## Source correspondence

- Section 5.1 (`(a,b,c,d)`-Boussinesq systems, Eqs. (5.1)–(5.4), `draft_03.tex:1615-1710`)
-/

public section

namespace Papers.arxiv_2011_09543

/-! ### Auxiliary rational-factor and even-derivative estimates -/

private lemma one_le_one_add_mul_sq {p : ℝ} (hp : 0 ≤ p) (ξ : ℝ) : 1 ≤ 1 + p * ξ ^ 2 := by
  nlinarith [sq_nonneg ξ]

private lemma one_add_mul_sq_pos {p : ℝ} (hp : 0 ≤ p) (ξ : ℝ) : 0 < 1 + p * ξ ^ 2 := by
  linarith [one_le_one_add_mul_sq hp ξ]

private lemma one_le_one_sub_mul_sq {a : ℝ} (ha : a ≤ 0) (ξ : ℝ) : 1 ≤ 1 - a * ξ ^ 2 := by
  nlinarith [sq_nonneg ξ]

private lemma one_sub_mul_sq_pos {a : ℝ} (ha : a ≤ 0) (ξ : ℝ) : 0 < 1 - a * ξ ^ 2 := by
  linarith [one_le_one_sub_mul_sq ha ξ]

private lemma abs_mul_div_one_add_mul_sq_le {p : ℝ} (hp : 0 ≤ p) (ξ : ℝ) :
    |p * ξ / (1 + p * ξ ^ 2)| ≤ Real.sqrt p / 2 := by
  have hden : 0 < 1 + p * ξ ^ 2 := one_add_mul_sq_pos hp ξ
  rw [abs_div, abs_of_pos hden, div_le_iff₀ hden, abs_mul, abs_of_nonneg hp]
  have hsq : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp
  have hnn : 0 ≤ (1 - Real.sqrt p * |ξ|) ^ 2 := sq_nonneg _
  have h2 : 2 * (Real.sqrt p * |ξ|) ≤ 1 + p * ξ ^ 2 := by
    have habs : |ξ| ^ 2 = ξ ^ 2 := sq_abs ξ
    have hprod : (Real.sqrt p * |ξ|) ^ 2 = p * ξ ^ 2 := by
      calc (Real.sqrt p * |ξ|) ^ 2 = (Real.sqrt p * Real.sqrt p) * |ξ| ^ 2 := by ring
        _ = p * ξ ^ 2 := by rw [hsq, habs]
    nlinarith
  have h3 : Real.sqrt p * (2 * (Real.sqrt p * |ξ|)) ≤ Real.sqrt p * (1 + p * ξ ^ 2) :=
    mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg p)
  have h4 : Real.sqrt p * (2 * (Real.sqrt p * |ξ|)) = 2 * (p * |ξ|) := by
    calc Real.sqrt p * (2 * (Real.sqrt p * |ξ|))
        = 2 * ((Real.sqrt p * Real.sqrt p) * |ξ|) := by ring
      _ = 2 * (p * |ξ|) := by rw [hsq]
  linarith

private lemma abs_two_mul_div_one_add_mul_sq_le {p : ℝ} (hp : 0 ≤ p) (ξ : ℝ) :
    |2 * p * ξ / (1 + p * ξ ^ 2)| ≤ Real.sqrt p := by
  have h1 := abs_mul_div_one_add_mul_sq_le hp ξ
  rw [show 2 * p * ξ / (1 + p * ξ ^ 2) = 2 * (p * ξ / (1 + p * ξ ^ 2)) by ring,
    abs_mul, abs_of_pos two_pos]
  linarith

private lemma hasDerivAt_one_add_mul_sq (p ξ : ℝ) :
    HasDerivAt (fun x ↦ 1 + p * x ^ 2) (2 * p * ξ) ξ := by
  convert (hasDerivAt_const ξ (1 : ℝ)).add ((hasDerivAt_pow 2 ξ).const_mul p) using 1
  ring

private lemma hasDerivAt_one_sub_mul_sq (a ξ : ℝ) :
    HasDerivAt (fun x ↦ 1 - a * x ^ 2) (-2 * a * ξ) ξ := by
  convert (hasDerivAt_const ξ (1 : ℝ)).sub ((hasDerivAt_pow 2 ξ).const_mul a) using 1
  ring

private lemma deriv_of_even_zero {f : ℝ → ℝ} (heven : Function.Even f) : deriv f 0 = 0 := by
  by_cases hd : DifferentiableAt ℝ f 0
  · have hcomp : HasDerivAt (f ∘ fun x : ℝ ↦ -x) (deriv f 0 * (-1)) (0 : ℝ) := by
      have h1 : HasDerivAt f (deriv f 0) (-0 : ℝ) := by simpa using hd.hasDerivAt
      exact h1.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    have heq : (f ∘ fun x : ℝ ↦ -x) = f := funext fun x ↦ heven x
    rw [heq] at hcomp
    have hval := hcomp.deriv
    linarith
  · exact deriv_zero_of_not_differentiableAt hd

private lemma even_iteratedDeriv_two {f : ℝ → ℝ} (heven : Function.Even f) :
    Function.Even (iteratedDeriv 2 f) := by
  have h1 : ∀ x, deriv f (-x) = -deriv f x := fun x ↦ by
    have heq : (f ∘ fun y : ℝ ↦ -y) = f := funext fun y ↦ heven y
    by_cases hd : DifferentiableAt ℝ f (-x)
    · have hcomp : HasDerivAt (f ∘ fun y : ℝ ↦ -y) (deriv f (-x) * (-1)) x :=
        hd.hasDerivAt.comp x (hasDerivAt_neg x)
      rw [heq] at hcomp
      linarith [hcomp.deriv]
    · have hnd : ¬ DifferentiableAt ℝ f x := by
        intro hdx
        apply hd
        have hdx' : DifferentiableAt ℝ f (-(-x)) := by simpa using hdx
        have hcomp : DifferentiableAt ℝ (f ∘ fun y : ℝ ↦ -y) (-x) :=
          hdx'.comp (-x) (hasDerivAt_neg (-x)).differentiableAt
        simpa [heq] using hcomp
      rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hnd, neg_zero]
  intro x
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have heq : (fun y : ℝ ↦ -(deriv f (-y))) = deriv f := funext fun y ↦ by linarith [h1 y]
  by_cases hd : DifferentiableAt ℝ (deriv f) x
  · have hd' : DifferentiableAt ℝ (deriv f) (-(-x)) := by simpa using hd
    have hcomp : HasDerivAt (fun y : ℝ ↦ -(deriv f (-y))) (-(deriv (deriv f) x * (-1))) (-x) := by
      have hinner : HasDerivAt ((deriv f) ∘ fun y : ℝ ↦ -y) (deriv (deriv f) x * (-1)) (-x) := by
        have h := hd'.hasDerivAt.comp (-x) (hasDerivAt_neg (-x))
        simpa using h
      exact hinner.neg
    rw [heq] at hcomp
    linarith [hcomp.deriv]
  · have hnd : ¬ DifferentiableAt ℝ (deriv f) (-x) := by
      intro hd'
      apply hd
      have hinner : DifferentiableAt ℝ ((deriv f) ∘ fun y : ℝ ↦ -y) x :=
        hd'.comp x (hasDerivAt_neg x).differentiableAt
      have hneg : DifferentiableAt ℝ (fun y : ℝ ↦ -(deriv f (-y))) x := hinner.neg
      simpa [heq] using hneg
    rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hnd]

private lemma iteratedDeriv_three_of_even_zero {f : ℝ → ℝ} (heven : Function.Even f) :
    iteratedDeriv 3 f 0 = 0 := by
  rw [iteratedDeriv_succ]
  exact deriv_of_even_zero (even_iteratedDeriv_two heven)

private lemma contDiff_deriv_of_contDiff_top {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) :
    ContDiff ℝ ⊤ (deriv f) := by
  have h1 : ContDiff ℝ (⊤ + 1) f := hf.of_le le_top
  exact h1.deriv'

/-! ### The `(a, b, c, d)`-Boussinesq rational symbols -/

/-- The rational `(a, b, c, d)`-Boussinesq dispersion symbol
`M(ξ) = √(((1 - a ξ^2)(1 - c ξ^2)) / ((1 + b ξ^2)(1 + d ξ^2)))`. -/
@[expose] noncomputable def abcdM (a b c d ξ : ℝ) : ℝ :=
  Real.sqrt (((1 - a * ξ ^ 2) * (1 - c * ξ ^ 2)) / ((1 + b * ξ ^ 2) * (1 + d * ξ ^ 2)))

/-- The `(a, b, c, d)`-Boussinesq quadratic symbol `F(ξ) = 1 / (2 (1 + d ξ^2))`. -/
@[expose] noncomputable def abcdF (d ξ : ℝ) : ℝ :=
  1 / (2 * (1 + d * ξ ^ 2))

/-- The `(a, b, c, d)`-Boussinesq smoothing symbol
`G(ξ) = (1 - c ξ^2) / ((1 + b ξ^2)(1 + d ξ^2))`. -/
@[expose] noncomputable def abcdG (b c d ξ : ℝ) : ℝ :=
  (1 - c * ξ ^ 2) / ((1 + b * ξ ^ 2) * (1 + d * ξ ^ 2))

/-- The `(a, b, c, d)`-Boussinesq companion symbol
`H(ξ) = (1 + d ξ^2) / (1 - c ξ^2)`. -/
@[expose] noncomputable def abcdH (c d ξ : ℝ) : ℝ :=
  (1 + d * ξ ^ 2) / (1 - c * ξ ^ 2)

lemma abcdM_def (a b c d ξ : ℝ) :
    abcdM a b c d ξ =
      Real.sqrt (((1 - a * ξ ^ 2) * (1 - c * ξ ^ 2)) / ((1 + b * ξ ^ 2) * (1 + d * ξ ^ 2))) :=
  rfl

lemma abcdF_def (d ξ : ℝ) : abcdF d ξ = 1 / (2 * (1 + d * ξ ^ 2)) :=
  rfl

lemma abcdG_def (b c d ξ : ℝ) :
    abcdG b c d ξ = (1 - c * ξ ^ 2) / ((1 + b * ξ ^ 2) * (1 + d * ξ ^ 2)) :=
  rfl

lemma abcdH_def (c d ξ : ℝ) : abcdH c d ξ = (1 + d * ξ ^ 2) / (1 - c * ξ ^ 2) :=
  rfl

@[simp]
lemma abcdM_zero (a b c d : ℝ) : abcdM a b c d 0 = 1 := by
  simp [abcdM_def]

@[simp]
lemma abcdF_zero (d : ℝ) : abcdF d 0 = 1 / 2 := by
  simp [abcdF_def]

@[simp]
lemma abcdG_zero (b c d : ℝ) : abcdG b c d 0 = 1 := by
  simp [abcdG_def]

@[simp]
lemma abcdH_zero (c d : ℝ) : abcdH c d 0 = 1 := by
  simp [abcdH_def]

/-- `abcdM a b c d` is an even function on `ℝ`. -/
theorem abcdM_even (a b c d : ℝ) : Function.Even (abcdM a b c d) := fun ξ ↦ by
  simp [abcdM_def]

/-- `abcdF d` is an even function on `ℝ`. -/
theorem abcdF_even (d : ℝ) : Function.Even (abcdF d) := fun ξ ↦ by
  simp [abcdF_def]

/-- `abcdG b c d` is an even function on `ℝ`. -/
theorem abcdG_even (b c d : ℝ) : Function.Even (abcdG b c d) := fun ξ ↦ by
  simp [abcdG_def]

/-- `abcdH c d` is an even function on `ℝ`. -/
theorem abcdH_even (c d : ℝ) : Function.Even (abcdH c d) := fun ξ ↦ by
  simp [abcdH_def]

private lemma abcdQ_pos {a b c d : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) (hc : c ≤ 0) (hd : 0 ≤ d)
    (ξ : ℝ) :
    0 < ((1 - a * ξ ^ 2) * (1 - c * ξ ^ 2)) / ((1 + b * ξ ^ 2) * (1 + d * ξ ^ 2)) :=
  div_pos
    (mul_pos (one_sub_mul_sq_pos ha ξ) (one_sub_mul_sq_pos hc ξ))
    (mul_pos (one_add_mul_sq_pos hb ξ) (one_add_mul_sq_pos hd ξ))

/-- Under `a, c ≤ 0` and `b, d ≥ 0`, `abcdM a b c d ξ > 0` for all `ξ ∈ ℝ`. -/
theorem abcdM_pos {a b c d : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) (hc : c ≤ 0) (hd : 0 ≤ d) (ξ : ℝ) :
    0 < abcdM a b c d ξ :=
  Real.sqrt_pos.mpr (abcdQ_pos ha hb hc hd ξ)

/-- `abcdM a b c d` is `C^∞` on `ℝ` when `a, c ≤ 0` and `b, d ≥ 0`. -/
theorem contDiff_abcdM {a b c d : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) (hc : c ≤ 0) (hd : 0 ≤ d) :
    ContDiff ℝ ⊤ (abcdM a b c d) := by
  have hnum : ContDiff ℝ ⊤ (fun ξ : ℝ ↦ (1 - a * ξ ^ 2) * (1 - c * ξ ^ 2)) :=
    (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2))).mul
      (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2)))
  have hden : ContDiff ℝ ⊤ (fun ξ : ℝ ↦ (1 + b * ξ ^ 2) * (1 + d * ξ ^ 2)) :=
    (contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))).mul
      (contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2)))
  have hQ : ContDiff ℝ ⊤
      (fun ξ : ℝ ↦ ((1 - a * ξ ^ 2) * (1 - c * ξ ^ 2)) / ((1 + b * ξ ^ 2) * (1 + d * ξ ^ 2))) :=
    hnum.div hden fun ξ ↦ ne_of_gt (mul_pos (one_add_mul_sq_pos hb ξ) (one_add_mul_sq_pos hd ξ))
  exact hQ.sqrt fun ξ ↦ ne_of_gt (abcdQ_pos ha hb hc hd ξ)

/-- `abcdF d` is `C^∞` on `ℝ` when `0 ≤ d`. -/
theorem contDiff_abcdF {d : ℝ} (hd : 0 ≤ d) : ContDiff ℝ ⊤ (abcdF d) := by
  have hden : ContDiff ℝ ⊤ (fun ξ : ℝ ↦ 2 * (1 + d * ξ ^ 2)) :=
    contDiff_const.mul (contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2)))
  exact contDiff_const.div hden fun ξ ↦ ne_of_gt (mul_pos two_pos (one_add_mul_sq_pos hd ξ))

/-- `abcdG b c d` is `C^∞` on `ℝ` when `0 ≤ b` and `0 ≤ d`. -/
theorem contDiff_abcdG {b c d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) :
    ContDiff ℝ ⊤ (abcdG b c d) := by
  have hnum : ContDiff ℝ ⊤ (fun ξ : ℝ ↦ 1 - c * ξ ^ 2) :=
    contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2))
  have hden : ContDiff ℝ ⊤ (fun ξ : ℝ ↦ (1 + b * ξ ^ 2) * (1 + d * ξ ^ 2)) :=
    (contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))).mul
      (contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2)))
  exact hnum.div hden fun ξ ↦
    ne_of_gt (mul_pos (one_add_mul_sq_pos hb ξ) (one_add_mul_sq_pos hd ξ))

/-- `abcdH c d` is `C^∞` on `ℝ` when `c ≤ 0`. -/
theorem contDiff_abcdH {c d : ℝ} (hc : c ≤ 0) : ContDiff ℝ ⊤ (abcdH c d) := by
  have hnum : ContDiff ℝ ⊤ (fun ξ : ℝ ↦ 1 + d * ξ ^ 2) :=
    contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))
  have hden : ContDiff ℝ ⊤ (fun ξ : ℝ ↦ 1 - c * ξ ^ 2) :=
    contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2))
  exact hnum.div hden fun ξ ↦ ne_of_gt (one_sub_mul_sq_pos hc ξ)

/-- First derivative of `abcdM a b c d` vanishes at `0`. -/
@[simp]
theorem deriv_abcdM_zero (a b c d : ℝ) : deriv (abcdM a b c d) 0 = 0 :=
  deriv_of_even_zero (abcdM_even a b c d)

/-- Third derivative of `abcdM a b c d` vanishes at `0`. -/
@[simp]
theorem iteratedDeriv_three_abcdM_zero (a b c d : ℝ) :
    iteratedDeriv 3 (abcdM a b c d) 0 = 0 :=
  iteratedDeriv_three_of_even_zero (abcdM_even a b c d)

private lemma hasDerivAt_abcdQ {a b c d : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (ξ : ℝ) :
    HasDerivAt
      (fun x ↦ ((1 - a * x ^ 2) * (1 - c * x ^ 2)) / ((1 + b * x ^ 2) * (1 + d * x ^ 2)))
      ((((-2 * a * ξ) * (1 - c * ξ ^ 2) + (1 - a * ξ ^ 2) * (-2 * c * ξ)) *
          ((1 + b * ξ ^ 2) * (1 + d * ξ ^ 2)) -
        ((1 - a * ξ ^ 2) * (1 - c * ξ ^ 2)) *
          ((2 * b * ξ) * (1 + d * ξ ^ 2) + (1 + b * ξ ^ 2) * (2 * d * ξ))) /
        ((1 + b * ξ ^ 2) * (1 + d * ξ ^ 2)) ^ 2) ξ :=
  ((hasDerivAt_one_sub_mul_sq a ξ).mul (hasDerivAt_one_sub_mul_sq c ξ)).div
    ((hasDerivAt_one_add_mul_sq b ξ).mul (hasDerivAt_one_add_mul_sq d ξ))
    (ne_of_gt (mul_pos (one_add_mul_sq_pos hb ξ) (one_add_mul_sq_pos hd ξ)))

/-- Exact second derivative of `abcdM a b c d` at `0`: `M''(0) = -(a + b + c + d)`. -/
theorem iteratedDeriv_two_abcdM_zero {a b c d : ℝ}
    (ha : a ≤ 0) (hb : 0 ≤ b) (hc : c ≤ 0) (hd : 0 ≤ d) :
    iteratedDeriv 2 (abcdM a b c d) 0 = -(a + b + c + d) := by
  let Q : ℝ → ℝ := fun x ↦
    ((1 - a * x ^ 2) * (1 - c * x ^ 2)) / ((1 + b * x ^ 2) * (1 + d * x ^ 2))
  have hM_cd : ContDiff ℝ ⊤ (abcdM a b c d) := contDiff_abcdM ha hb hc hd
  have hM1_cd : ContDiff ℝ ⊤ (deriv (abcdM a b c d)) := contDiff_deriv_of_contDiff_top hM_cd
  have hsq : (fun x ↦ abcdM a b c d x * abcdM a b c d x) = Q := funext fun x ↦
    Real.mul_self_sqrt (le_of_lt (abcdQ_pos ha hb hc hd x))
  have hQ_d1 : deriv Q = fun x ↦ 2 * (abcdM a b c d x * deriv (abcdM a b c d) x) :=
    funext fun x ↦ by
      rw [← hsq]
      have hdM := (hM_cd.differentiable (by simp) x).hasDerivAt
      convert (hdM.mul hdM).deriv using 1
      ring
  have hQ_d2_M : deriv (deriv Q) 0 = 2 * deriv (deriv (abcdM a b c d)) 0 := by
    rw [hQ_d1]
    have h1 := (hM_cd.differentiable (by simp) 0).hasDerivAt
    have h2 := (hM1_cd.differentiable (by simp) 0).hasDerivAt
    have h : HasDerivAt (fun x ↦ 2 * (abcdM a b c d x * deriv (abcdM a b c d) x))
        (2 * (deriv (abcdM a b c d) 0 * deriv (abcdM a b c d) 0 +
          abcdM a b c d 0 * deriv (deriv (abcdM a b c d)) 0)) 0 :=
      (h1.mul h2).const_mul 2
    have hval := h.deriv
    rw [abcdM_zero, deriv_abcdM_zero] at hval
    linarith
  let R : ℝ → ℝ := fun x ↦
    (((-2 * a) * (1 - c * x ^ 2) + (1 - a * x ^ 2) * (-2 * c)) *
        ((1 + b * x ^ 2) * (1 + d * x ^ 2)) -
      ((1 - a * x ^ 2) * (1 - c * x ^ 2)) *
        ((2 * b) * (1 + d * x ^ 2) + (1 + b * x ^ 2) * (2 * d))) /
      ((1 + b * x ^ 2) * (1 + d * x ^ 2)) ^ 2
  have hQ_eq : deriv Q = fun x ↦ x * R x := funext fun x ↦ by
    rw [(hasDerivAt_abcdQ hb hd x).deriv]
    simp only [R]
    ring
  have hR_cont : ContinuousAt R 0 := by
    have hcd : ContDiff ℝ ⊤ R := by
      have hnum : ContDiff ℝ ⊤ (fun x : ℝ ↦
          (((-2 * a) * (1 - c * x ^ 2) + (1 - a * x ^ 2) * (-2 * c)) *
              ((1 + b * x ^ 2) * (1 + d * x ^ 2)) -
            ((1 - a * x ^ 2) * (1 - c * x ^ 2)) *
              ((2 * b) * (1 + d * x ^ 2) + (1 + b * x ^ 2) * (2 * d)))) := by
        fun_prop
      have hden : ContDiff ℝ ⊤ (fun x : ℝ ↦ ((1 + b * x ^ 2) * (1 + d * x ^ 2)) ^ 2) := by
        fun_prop
      exact hnum.div hden fun x ↦
        pow_ne_zero 2 (ne_of_gt (mul_pos (one_add_mul_sq_pos hb x) (one_add_mul_sq_pos hd x)))
    exact hcd.continuous.continuousAt
  have hQ_d2_val : deriv (deriv Q) 0 = R 0 := by
    rw [hQ_eq]
    have hmul : HasDerivAt (fun x ↦ x * R x) (R 0) 0 := by
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have hev : (fun t : ℝ ↦ t⁻¹ • ((0 + t) * R (0 + t) - 0 * R 0))
          =ᶠ[nhdsWithin 0 {(0 : ℝ)}ᶜ] R := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have hne : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht
        simp [smul_eq_mul, hne]
      exact (hR_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm
    exact hmul.deriv
  have hR0 : R 0 = -2 * (a + b + c + d) := by
    simp only [R]
    ring
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  linarith

/-- Under `a, c ≤ 0`, `b, d ≥ 0`, and `a + b + c + d > 0`, there is a neighbourhood `[-ξ₁, ξ₁]`
of `0` on which the second derivative of `abcdM a b c d` is uniformly bounded above by a strictly
negative constant. -/
theorem exists_abcdM_iteratedDeriv_two_neg {a b c d : ℝ}
    (ha : a ≤ 0) (hb : 0 ≤ b) (hc : c ≤ 0) (hd : 0 ≤ d) (hsum : 0 < a + b + c + d) :
    ∃ ξ₁ > 0, ∃ m₂ < 0, ∀ ξ ∈ Set.Icc (-ξ₁) ξ₁, iteratedDeriv 2 (abcdM a b c d) ξ ≤ m₂ := by
  have hcont : Continuous (iteratedDeriv 2 (abcdM a b c d)) :=
    (contDiff_abcdM ha hb hc hd).continuous_iteratedDeriv 2 (by simp)
  let m₂ : ℝ := -(a + b + c + d) / 2
  have hm₂ : m₂ < 0 := by dsimp [m₂]; linarith
  have hlt : iteratedDeriv 2 (abcdM a b c d) 0 < m₂ := by
    rw [iteratedDeriv_two_abcdM_zero ha hb hc hd]
    dsimp [m₂]; linarith
  have hev : ∀ᶠ ξ in nhds (0 : ℝ), iteratedDeriv 2 (abcdM a b c d) ξ < m₂ :=
    hcont.continuousAt.eventually (gt_mem_nhds hlt)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  refine ⟨δ / 2, half_pos hδ, m₂, hm₂, fun ξ hξ ↦ le_of_lt (hball ?_)⟩
  rw [Real.dist_eq, sub_zero, abs_lt]
  exact ⟨by linarith [hξ.1], by linarith [hξ.2]⟩

/-- Under `b, d ≥ 0`, `a + b + c + d > 0`, and `(5.3)`, `abcdM a b c d ξ ≤ 1` for all `ξ ∈ ℝ`. -/
theorem abcdM_le_one {a b c d : ℝ}
    (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hsum : 0 < a + b + c + d) (hprod : a * c < b * d ∨ (b * d = 0 ∧ a * c = 0)) (ξ : ℝ) :
    abcdM a b c d ξ ≤ 1 := by
  rw [abcdM_def]
  refine Real.sqrt_le_one.mpr ?_
  have hden : 0 < (1 + b * ξ ^ 2) * (1 + d * ξ ^ 2) :=
    mul_pos (one_add_mul_sq_pos hb ξ) (one_add_mul_sq_pos hd ξ)
  rw [div_le_one hden]
  have hbd : a * c ≤ b * d := by
    rcases hprod with h | ⟨h1, h2⟩ <;> linarith
  have hdiff :
      (1 + b * ξ ^ 2) * (1 + d * ξ ^ 2) - (1 - a * ξ ^ 2) * (1 - c * ξ ^ 2) =
      (a + b + c + d) * ξ ^ 2 + (b * d - a * c) * ξ ^ 4 := by
    ring
  have hnn : 0 ≤ (a + b + c + d) * ξ ^ 2 + (b * d - a * c) * ξ ^ 4 := by
    nlinarith [sq_nonneg ξ, sq_nonneg (ξ ^ 2)]
  linarith

/-- Uniform strict upper bound away from `0` for `abcdM` under `(5.1)–(5.3)`:
for every `ξ₁ > 0`, there exists `m₁ < 1` such that `abcdM a b c d ξ ≤ m₁` whenever `|ξ| ≥ ξ₁`. -/
theorem exists_abcdM_le_lt_one {a b c d ξ₁ : ℝ}
    (ha : a ≤ 0) (hb : 0 ≤ b) (hc : c ≤ 0) (hd : 0 ≤ d)
    (hsum : 0 < a + b + c + d) (hprod : a * c < b * d ∨ (b * d = 0 ∧ a * c = 0))
    (hξ₁ : 0 < ξ₁) :
    ∃ m₁ < 1, ∀ ξ : ℝ, ξ₁ ≤ |ξ| → abcdM a b c d ξ ≤ m₁ := by
  have hbd_le : a * c ≤ b * d := by
    rcases hprod with h | ⟨h1, h2⟩ <;> linarith
  have hQ_gap : ∃ δ > 0, ∀ ξ : ℝ, ξ₁ ≤ |ξ| →
      ((1 - a * ξ ^ 2) * (1 - c * ξ ^ 2)) / ((1 + b * ξ ^ 2) * (1 + d * ξ ^ 2)) ≤ 1 - δ := by
    have ht₁ : 0 < ξ₁ ^ 2 := sq_pos_of_pos hξ₁
    rcases hprod with hlt | ⟨hbd0, hac0⟩
    · have hbd_pos : 0 < b * d := by
        have : 0 ≤ a * c := mul_nonneg_of_nonpos_of_nonpos ha hc
        linarith
      let Cden : ℝ := (1 / ξ₁ ^ 2 + b) * (1 / ξ₁ ^ 2 + d)
      have hCden : 0 < Cden := by
        dsimp [Cden]
        exact mul_pos (by positivity) (by positivity)
      let δ : ℝ := (b * d - a * c) / Cden
      have hδ : 0 < δ := div_pos (by linarith) hCden
      refine ⟨δ, hδ, fun ξ hξ ↦ ?_⟩
      have ht : ξ₁ ^ 2 ≤ ξ ^ 2 := by
        have := mul_self_le_mul_self (le_of_lt hξ₁) hξ
        simpa [sq, sq_abs] using this
      have hden_pos : 0 < (1 + b * ξ ^ 2) * (1 + d * ξ ^ 2) :=
        mul_pos (one_add_mul_sq_pos hb ξ) (one_add_mul_sq_pos hd ξ)
      have hden_le : (1 + b * ξ ^ 2) * (1 + d * ξ ^ 2) ≤ Cden * ξ ^ 4 := by
        have h1b : 1 + b * ξ ^ 2 ≤ (1 / ξ₁ ^ 2 + b) * ξ ^ 2 := by
          have : 1 ≤ (1 / ξ₁ ^ 2) * ξ ^ 2 := by
            rw [one_div_mul_eq_div, one_le_div ht₁]; exact ht
          nlinarith
        have h1d : 1 + d * ξ ^ 2 ≤ (1 / ξ₁ ^ 2 + d) * ξ ^ 2 := by
          have : 1 ≤ (1 / ξ₁ ^ 2) * ξ ^ 2 := by
            rw [one_div_mul_eq_div, one_le_div ht₁]; exact ht
          nlinarith
        have hmul := mul_le_mul h1b h1d (le_of_lt (one_add_mul_sq_pos hd ξ)) (by positivity)
        calc (1 + b * ξ ^ 2) * (1 + d * ξ ^ 2)
            ≤ ((1 / ξ₁ ^ 2 + b) * ξ ^ 2) * ((1 / ξ₁ ^ 2 + d) * ξ ^ 2) := hmul
          _ = Cden * ξ ^ 4 := by dsimp [Cden]; ring
      have hgap : (b * d - a * c) * ξ ^ 4 ≤
          (1 + b * ξ ^ 2) * (1 + d * ξ ^ 2) - (1 - a * ξ ^ 2) * (1 - c * ξ ^ 2) := by
        have hdiff :
            (1 + b * ξ ^ 2) * (1 + d * ξ ^ 2) - (1 - a * ξ ^ 2) * (1 - c * ξ ^ 2) =
            (a + b + c + d) * ξ ^ 2 + (b * d - a * c) * ξ ^ 4 := by ring
        nlinarith [sq_nonneg ξ]
      have hδ_le : δ ≤ 1 - ((1 - a * ξ ^ 2) * (1 - c * ξ ^ 2)) /
          ((1 + b * ξ ^ 2) * (1 + d * ξ ^ 2)) := by
        rw [one_sub_div (ne_of_gt hden_pos), le_div_iff₀ hden_pos]
        dsimp [δ]
        have h1 : (b * d - a * c) / Cden * ((1 + b * ξ ^ 2) * (1 + d * ξ ^ 2)) ≤
            (b * d - a * c) / Cden * (Cden * ξ ^ 4) :=
          mul_le_mul_of_nonneg_left hden_le (le_of_lt hδ)
        have h2 : (b * d - a * c) / Cden * (Cden * ξ ^ 4) = (b * d - a * c) * ξ ^ 4 := by
          field_simp [ne_of_gt hCden]
        linarith
      linarith
    · let Cden : ℝ := 1 / ξ₁ ^ 2 + (b + d)
      have hCden : 0 < Cden := by dsimp [Cden]; positivity
      let δ : ℝ := (a + b + c + d) / Cden
      have hδ : 0 < δ := div_pos hsum hCden
      refine ⟨δ, hδ, fun ξ hξ ↦ ?_⟩
      have ht : ξ₁ ^ 2 ≤ ξ ^ 2 := by
        have := mul_self_le_mul_self (le_of_lt hξ₁) hξ
        simpa [sq, sq_abs] using this
      have hden_eq : (1 + b * ξ ^ 2) * (1 + d * ξ ^ 2) = 1 + (b + d) * ξ ^ 2 := by
        calc (1 + b * ξ ^ 2) * (1 + d * ξ ^ 2)
            = 1 + (b + d) * ξ ^ 2 + (b * d) * ξ ^ 4 := by ring
          _ = 1 + (b + d) * ξ ^ 2 := by rw [hbd0]; ring
      have hden_pos : 0 < (1 + b * ξ ^ 2) * (1 + d * ξ ^ 2) :=
        mul_pos (one_add_mul_sq_pos hb ξ) (one_add_mul_sq_pos hd ξ)
      have hden_le : (1 + b * ξ ^ 2) * (1 + d * ξ ^ 2) ≤ Cden * ξ ^ 2 := by
        rw [hden_eq]
        have : 1 ≤ (1 / ξ₁ ^ 2) * ξ ^ 2 := by
          rw [one_div_mul_eq_div, one_le_div ht₁]; exact ht
        dsimp [Cden]
        nlinarith
      have hdiff :
          (1 + b * ξ ^ 2) * (1 + d * ξ ^ 2) - (1 - a * ξ ^ 2) * (1 - c * ξ ^ 2) =
          (a + b + c + d) * ξ ^ 2 := by
        calc (1 + b * ξ ^ 2) * (1 + d * ξ ^ 2) - (1 - a * ξ ^ 2) * (1 - c * ξ ^ 2)
            = (a + b + c + d) * ξ ^ 2 + (b * d - a * c) * ξ ^ 4 := by ring
          _ = (a + b + c + d) * ξ ^ 2 := by rw [hbd0, hac0]; ring
      have hδ_le : δ ≤ 1 - ((1 - a * ξ ^ 2) * (1 - c * ξ ^ 2)) /
          ((1 + b * ξ ^ 2) * (1 + d * ξ ^ 2)) := by
        rw [one_sub_div (ne_of_gt hden_pos), le_div_iff₀ hden_pos, hdiff]
        dsimp [δ]
        have h1 : (a + b + c + d) / Cden * ((1 + b * ξ ^ 2) * (1 + d * ξ ^ 2)) ≤
            (a + b + c + d) / Cden * (Cden * ξ ^ 2) :=
          mul_le_mul_of_nonneg_left hden_le (le_of_lt hδ)
        have h2 : (a + b + c + d) / Cden * (Cden * ξ ^ 2) = (a + b + c + d) * ξ ^ 2 := by
          field_simp [ne_of_gt hCden]
        linarith
      linarith
  obtain ⟨δ, hδ, hgap⟩ := hQ_gap
  refine ⟨Real.sqrt (1 - δ), (Real.sqrt_lt' one_pos).mpr (by linarith), fun ξ hξ ↦ ?_⟩
  rw [abcdM_def]
  exact Real.sqrt_le_sqrt (hgap ξ hξ)

/-- Global bound `|abcdF d ξ| ≤ 1 / 2` when `0 ≤ d`. -/
theorem abs_abcdF_le {d : ℝ} (hd : 0 ≤ d) (ξ : ℝ) : |abcdF d ξ| ≤ 1 / 2 := by
  rw [abcdF_def]
  have hpos : 0 < 1 + d * ξ ^ 2 := one_add_mul_sq_pos hd ξ
  have hge1 : 1 ≤ 1 + d * ξ ^ 2 := one_le_one_add_mul_sq hd ξ
  rw [abs_of_pos (div_pos one_pos (mul_pos two_pos hpos)), div_le_div_iff₀ (mul_pos two_pos hpos)
    two_pos]
  linarith

/-- Existential global bound on `abcdF`. -/
theorem exists_abs_abcdF_le {d : ℝ} (hd : 0 ≤ d) :
    ∃ C > 0, ∀ ξ : ℝ, |abcdF d ξ| ≤ C :=
  ⟨1 / 2, by norm_num, abs_abcdF_le hd⟩

/-- Global bound on `abcdG b c d` under `(5.1)` and `(5.2)`. -/
theorem exists_abs_abcdG_le {a b c d : ℝ}
    (ha : a ≤ 0) (hb : 0 ≤ b) (hc : c ≤ 0) (hd : 0 ≤ d)
    (hsum : 0 < a + b + c + d) :
    ∃ C > 0, ∀ ξ : ℝ, |abcdG b c d ξ| ≤ C := by
  have hquot : ∀ {p : ℝ}, 0 < p → ∀ ξ : ℝ,
      (1 - c * ξ ^ 2) / (1 + p * ξ ^ 2) ≤ max 1 (-c / p) := fun {p} hp ξ ↦ by
    have hpos : 0 < 1 + p * ξ ^ 2 := one_add_mul_sq_pos (le_of_lt hp) ξ
    rw [div_le_iff₀ hpos]
    have h1 : 1 ≤ max 1 (-c / p) := le_max_left _ _
    have h2 : -c ≤ max 1 (-c / p) * p := by
      have := le_max_right (1 : ℝ) (-c / p)
      rwa [div_le_iff₀ hp] at this
    nlinarith [sq_nonneg ξ]
  rcases eq_or_lt_of_le hd with rfl | hd_pos
  · have hb_pos : 0 < b := by linarith
    refine ⟨max 1 (-c / b), by positivity, fun ξ ↦ ?_⟩
    rw [abcdG_def]
    have hpos : 0 < 1 + b * ξ ^ 2 := one_add_mul_sq_pos hb ξ
    have hnum_pos : 0 < 1 - c * ξ ^ 2 := one_sub_mul_sq_pos hc ξ
    have hsimp : (1 - c * ξ ^ 2) / ((1 + b * ξ ^ 2) * (1 + 0 * ξ ^ 2)) =
        (1 - c * ξ ^ 2) / (1 + b * ξ ^ 2) := by ring
    rw [hsimp, abs_of_pos (div_pos hnum_pos hpos)]
    exact hquot hb_pos ξ
  · refine ⟨max 1 (-c / d), by positivity, fun ξ ↦ ?_⟩
    rw [abcdG_def]
    have hb1 : 1 ≤ 1 + b * ξ ^ 2 := one_le_one_add_mul_sq hb ξ
    have hd_pos' : 0 < 1 + d * ξ ^ 2 := one_add_mul_sq_pos hd ξ
    have hden_pos : 0 < (1 + b * ξ ^ 2) * (1 + d * ξ ^ 2) :=
      mul_pos (one_add_mul_sq_pos hb ξ) hd_pos'
    have hnum_pos : 0 < 1 - c * ξ ^ 2 := one_sub_mul_sq_pos hc ξ
    rw [abs_of_pos (div_pos hnum_pos hden_pos)]
    have hstep : (1 - c * ξ ^ 2) / ((1 + b * ξ ^ 2) * (1 + d * ξ ^ 2)) ≤
        (1 - c * ξ ^ 2) / (1 + d * ξ ^ 2) := by
      rw [div_le_div_iff₀ hden_pos hd_pos']
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (le_of_lt hd_pos') hb1)
        (le_of_lt hnum_pos)
    exact le_trans hstep (hquot hd_pos ξ)

/-- Global bound on `abcdH c d` under `c ≤ 0`, `0 ≤ d`, and `(5.4)` (`c < 0 ∨ d = 0`). -/
theorem exists_abs_abcdH_le {c d : ℝ} (hc : c ≤ 0) (hd : 0 ≤ d) (hcd : c < 0 ∨ d = 0) :
    ∃ C > 0, ∀ ξ : ℝ, |abcdH c d ξ| ≤ C := by
  rcases hcd with hc_lt | rfl
  · have hnc_pos : 0 < -c := neg_pos.mpr hc_lt
    refine ⟨max 1 (d / (-c)), by positivity, fun ξ ↦ ?_⟩
    rw [abcdH_def]
    have hnum_pos : 0 < 1 + d * ξ ^ 2 := one_add_mul_sq_pos hd ξ
    have hden_pos : 0 < 1 - c * ξ ^ 2 := one_sub_mul_sq_pos hc ξ
    rw [abs_of_pos (div_pos hnum_pos hden_pos), div_le_iff₀ hden_pos]
    have h1 : 1 ≤ max 1 (d / (-c)) := le_max_left _ _
    have h2 : d ≤ max 1 (d / (-c)) * (-c) := by
      have := le_max_right (1 : ℝ) (d / (-c))
      rwa [div_le_iff₀ hnc_pos] at this
    nlinarith [sq_nonneg ξ]
  · refine ⟨1, one_pos, fun ξ ↦ ?_⟩
    rw [abcdH_def]
    have hden_pos : 0 < 1 - c * ξ ^ 2 := one_sub_mul_sq_pos hc ξ
    have hden_ge1 : 1 ≤ 1 - c * ξ ^ 2 := one_le_one_sub_mul_sq hc ξ
    have hsimp : (1 + 0 * ξ ^ 2) / (1 - c * ξ ^ 2) = 1 / (1 - c * ξ ^ 2) := by ring
    rw [hsimp, abs_of_pos (div_pos one_pos hden_pos), div_le_one hden_pos]
    exact hden_ge1

/-- Global bound on `|deriv (abcdF d) ξ|` when `0 ≤ d`. -/
theorem exists_abs_deriv_abcdF_le {d : ℝ} (hd : 0 ≤ d) :
    ∃ C > 0, ∀ ξ : ℝ, |deriv (abcdF d) ξ| ≤ C := by
  refine ⟨Real.sqrt d / 2 + 1, by positivity, fun ξ ↦ ?_⟩
  have hden_pos : 0 < 1 + d * ξ ^ 2 := one_add_mul_sq_pos hd ξ
  have hden_ge1 : 1 ≤ 1 + d * ξ ^ 2 := one_le_one_add_mul_sq hd ξ
  have hdF : HasDerivAt (abcdF d) (-d * ξ / (1 + d * ξ ^ 2) ^ 2) ξ := by
    have h1 : HasDerivAt (fun x ↦ 2 * (1 + d * x ^ 2)) (4 * d * ξ) ξ := by
      have h := ((hasDerivAt_const ξ (1 : ℝ)).add ((hasDerivAt_pow 2 ξ).const_mul d)).const_mul 2
      convert h using 1
      ring
    have h2 : HasDerivAt (fun x ↦ (1 : ℝ) / (2 * (1 + d * x ^ 2)))
        ((0 * (2 * (1 + d * ξ ^ 2)) - 1 * (4 * d * ξ)) / (2 * (1 + d * ξ ^ 2)) ^ 2) ξ :=
      (hasDerivAt_const ξ (1 : ℝ)).div h1 (ne_of_gt (mul_pos two_pos hden_pos))
    have hval : (0 * (2 * (1 + d * ξ ^ 2)) - 1 * (4 * d * ξ)) / (2 * (1 + d * ξ ^ 2)) ^ 2 =
        -d * ξ / (1 + d * ξ ^ 2) ^ 2 := by
      field_simp [ne_of_gt hden_pos]
      ring
    rw [hval] at h2
    exact h2
  rw [hdF.deriv]
  have hsplit : |-d * ξ / (1 + d * ξ ^ 2) ^ 2| =
      |d * ξ / (1 + d * ξ ^ 2)| * (1 / (1 + d * ξ ^ 2)) := by
    rw [abs_div, abs_pow, abs_of_pos hden_pos, abs_div, abs_of_pos hden_pos,
      show |-d * ξ| = |d * ξ| by rw [neg_mul, abs_neg]]
    field_simp [ne_of_gt hden_pos]
  rw [hsplit]
  have h1 := abs_mul_div_one_add_mul_sq_le hd ξ
  have h2 : 1 / (1 + d * ξ ^ 2) ≤ 1 := (div_le_one hden_pos).mpr hden_ge1
  have h3 : |d * ξ / (1 + d * ξ ^ 2)| * (1 / (1 + d * ξ ^ 2)) ≤ Real.sqrt d / 2 * 1 :=
    mul_le_mul h1 h2 (by positivity) (by positivity)
  linarith

/-- Global bound on `|deriv (abcdH c d) ξ|` under `c ≤ 0`, `0 ≤ d`, and `(5.4)`. -/
theorem exists_abs_deriv_abcdH_le {c d : ℝ} (hc : c ≤ 0) (hd : 0 ≤ d) (hcd : c < 0 ∨ d = 0) :
    ∃ C > 0, ∀ ξ : ℝ, |deriv (abcdH c d) ξ| ≤ C := by
  obtain ⟨CH, hCH, hH⟩ := exists_abs_abcdH_le hc hd hcd
  refine ⟨CH * (Real.sqrt (-c) + Real.sqrt d) + 1, by positivity, fun ξ ↦ ?_⟩
  have hnum_pos : 0 < 1 + d * ξ ^ 2 := one_add_mul_sq_pos hd ξ
  have hden_pos : 0 < 1 - c * ξ ^ 2 := one_sub_mul_sq_pos hc ξ
  have hdH : HasDerivAt (abcdH c d)
      (abcdH c d ξ * (2 * d * ξ / (1 + d * ξ ^ 2) - 2 * (-c) * ξ / (1 - c * ξ ^ 2))) ξ := by
    have h3 := (hasDerivAt_one_add_mul_sq d ξ).div (hasDerivAt_one_sub_mul_sq c ξ)
      (ne_of_gt hden_pos)
    have hval : (2 * d * ξ * (1 - c * ξ ^ 2) - (1 + d * ξ ^ 2) * (-2 * c * ξ)) /
        (1 - c * ξ ^ 2) ^ 2 =
        abcdH c d ξ * (2 * d * ξ / (1 + d * ξ ^ 2) - 2 * (-c) * ξ / (1 - c * ξ ^ 2)) := by
      rw [abcdH_def]
      have hdiv : ∀ A B u v : ℝ, A ≠ 0 → B ≠ 0 →
          (u * B - A * v) / B ^ 2 = (A / B) * (u / A - v / B) := by
        intro A B u v hA hB; field_simp
      rw [hdiv (1 + d * ξ ^ 2) (1 - c * ξ ^ 2) (2 * d * ξ) (-2 * c * ξ)
        (ne_of_gt hnum_pos) (ne_of_gt hden_pos)]
      congr 1; ring
    rw [hval] at h3
    exact h3
  rw [hdH.deriv, abs_mul]
  have hb1 := abs_two_mul_div_one_add_mul_sq_le hd ξ
  have hb2 : |2 * (-c) * ξ / (1 - c * ξ ^ 2)| ≤ Real.sqrt (-c) := by
    simpa [sub_eq_add_neg] using abs_two_mul_div_one_add_mul_sq_le (neg_nonneg.mpr hc) ξ
  have hlog : |2 * d * ξ / (1 + d * ξ ^ 2) - 2 * (-c) * ξ / (1 - c * ξ ^ 2)| ≤
      Real.sqrt (-c) + Real.sqrt d := by
    linarith [abs_sub (2 * d * ξ / (1 + d * ξ ^ 2)) (2 * (-c) * ξ / (1 - c * ξ ^ 2))]
  have hmul := mul_le_mul (hH ξ) hlog (abs_nonneg _) (le_of_lt hCH)
  linarith

/-- Global bound on `|deriv (abcdG b c d) ξ|` under `(5.1)` and `(5.2)`. -/
theorem exists_abs_deriv_abcdG_le {a b c d : ℝ}
    (ha : a ≤ 0) (hb : 0 ≤ b) (hc : c ≤ 0) (hd : 0 ≤ d)
    (hsum : 0 < a + b + c + d) :
    ∃ C > 0, ∀ ξ : ℝ, |deriv (abcdG b c d) ξ| ≤ C := by
  obtain ⟨CG, hCG, hG⟩ := exists_abs_abcdG_le ha hb hc hd hsum
  refine ⟨CG * (Real.sqrt (-c) + Real.sqrt b + Real.sqrt d) + 1, by positivity, fun ξ ↦ ?_⟩
  have hc_pos : 0 < 1 - c * ξ ^ 2 := one_sub_mul_sq_pos hc ξ
  have hb_pos : 0 < 1 + b * ξ ^ 2 := one_add_mul_sq_pos hb ξ
  have hd_pos : 0 < 1 + d * ξ ^ 2 := one_add_mul_sq_pos hd ξ
  have hdG : HasDerivAt (abcdG b c d)
      (abcdG b c d ξ *
        (2 * (-c) * ξ / (1 - c * ξ ^ 2) - 2 * b * ξ / (1 + b * ξ ^ 2) -
          2 * d * ξ / (1 + d * ξ ^ 2))) ξ := by
    have h4 : HasDerivAt (fun x ↦ (1 - c * x ^ 2) / ((1 + b * x ^ 2) * (1 + d * x ^ 2)))
        (((-2 * c * ξ) * ((1 + b * ξ ^ 2) * (1 + d * ξ ^ 2)) -
          (1 - c * ξ ^ 2) * ((2 * b * ξ) * (1 + d * ξ ^ 2) + (1 + b * ξ ^ 2) * (2 * d * ξ))) /
          ((1 + b * ξ ^ 2) * (1 + d * ξ ^ 2)) ^ 2) ξ :=
      (hasDerivAt_one_sub_mul_sq c ξ).div
        ((hasDerivAt_one_add_mul_sq b ξ).mul (hasDerivAt_one_add_mul_sq d ξ))
        (ne_of_gt (mul_pos hb_pos hd_pos))
    have hval :
        ((-2 * c * ξ) * ((1 + b * ξ ^ 2) * (1 + d * ξ ^ 2)) -
          (1 - c * ξ ^ 2) * ((2 * b * ξ) * (1 + d * ξ ^ 2) + (1 + b * ξ ^ 2) * (2 * d * ξ))) /
          ((1 + b * ξ ^ 2) * (1 + d * ξ ^ 2)) ^ 2 =
        abcdG b c d ξ *
          (2 * (-c) * ξ / (1 - c * ξ ^ 2) - 2 * b * ξ / (1 + b * ξ ^ 2) -
            2 * d * ξ / (1 + d * ξ ^ 2)) := by
      rw [abcdG_def]
      field_simp [ne_of_gt hc_pos, ne_of_gt hb_pos, ne_of_gt hd_pos]
      ring
    rw [hval] at h4
    exact h4
  rw [hdG.deriv, abs_mul]
  have hbc : |2 * (-c) * ξ / (1 - c * ξ ^ 2)| ≤ Real.sqrt (-c) := by
    simpa [sub_eq_add_neg] using abs_two_mul_div_one_add_mul_sq_le (neg_nonneg.mpr hc) ξ
  have hbb := abs_two_mul_div_one_add_mul_sq_le hb ξ
  have hbd := abs_two_mul_div_one_add_mul_sq_le hd ξ
  have hlog : |2 * (-c) * ξ / (1 - c * ξ ^ 2) - 2 * b * ξ / (1 + b * ξ ^ 2) -
      2 * d * ξ / (1 + d * ξ ^ 2)| ≤ Real.sqrt (-c) + Real.sqrt b + Real.sqrt d := by
    have hsub1 := abs_sub (2 * (-c) * ξ / (1 - c * ξ ^ 2) - 2 * b * ξ / (1 + b * ξ ^ 2))
      (2 * d * ξ / (1 + d * ξ ^ 2))
    have hsub2 := abs_sub (2 * (-c) * ξ / (1 - c * ξ ^ 2)) (2 * b * ξ / (1 + b * ξ ^ 2))
    linarith
  have hmul := mul_le_mul (hG ξ) hlog (abs_nonneg _) (le_of_lt hCG)
  linarith

/-- Global bound on `|deriv (abcdM a b c d) ξ|` under `(5.1)–(5.3)`. -/
theorem exists_abs_deriv_abcdM_le {a b c d : ℝ}
    (ha : a ≤ 0) (hb : 0 ≤ b) (hc : c ≤ 0) (hd : 0 ≤ d)
    (hsum : 0 < a + b + c + d) (hprod : a * c < b * d ∨ (b * d = 0 ∧ a * c = 0)) :
    ∃ C > 0, ∀ ξ : ℝ, |deriv (abcdM a b c d) ξ| ≤ C := by
  let L : ℝ := Real.sqrt (-a) / 2 + Real.sqrt (-c) / 2 + Real.sqrt b / 2 + Real.sqrt d / 2
  refine ⟨L + 1, by dsimp [L]; positivity, fun ξ ↦ ?_⟩
  have hna : 0 ≤ -a := neg_nonneg.mpr ha
  have hnc : 0 ≤ -c := neg_nonneg.mpr hc
  have ha_pos : 0 < 1 - a * ξ ^ 2 := one_sub_mul_sq_pos ha ξ
  have hc_pos : 0 < 1 - c * ξ ^ 2 := one_sub_mul_sq_pos hc ξ
  have hb_pos : 0 < 1 + b * ξ ^ 2 := one_add_mul_sq_pos hb ξ
  have hd_pos : 0 < 1 + d * ξ ^ 2 := one_add_mul_sq_pos hd ξ
  have hM_pos : 0 < abcdM a b c d ξ := abcdM_pos ha hb hc hd ξ
  have hM_le1 : abcdM a b c d ξ ≤ 1 := abcdM_le_one hb hd hsum hprod ξ
  let Q : ℝ → ℝ := fun x ↦
    ((1 - a * x ^ 2) * (1 - c * x ^ 2)) / ((1 + b * x ^ 2) * (1 + d * x ^ 2))
  have hQ_pos : 0 < Q ξ := abcdQ_pos ha hb hc hd ξ
  have hM_cd : ContDiff ℝ ⊤ (abcdM a b c d) := contDiff_abcdM ha hb hc hd
  have hsq : (fun x ↦ abcdM a b c d x * abcdM a b c d x) = Q := funext fun x ↦
    Real.mul_self_sqrt (le_of_lt (abcdQ_pos ha hb hc hd x))
  have hrel : deriv Q ξ = 2 * abcdM a b c d ξ * deriv (abcdM a b c d) ξ := by
    rw [← hsq]
    have hdM := (hM_cd.differentiable (by simp) ξ).hasDerivAt
    convert (hdM.mul hdM).deriv using 1
    ring
  have hQ_log : deriv Q ξ =
      2 * Q ξ * ((-a) * ξ / (1 - a * ξ ^ 2) + (-c) * ξ / (1 - c * ξ ^ 2) -
        b * ξ / (1 + b * ξ ^ 2) - d * ξ / (1 + d * ξ ^ 2)) := by
    rw [(hasDerivAt_abcdQ hb hd ξ).deriv]
    dsimp [Q]
    have hlog_id : ∀ A C₀ B D u v w z : ℝ, A ≠ 0 → C₀ ≠ 0 → B ≠ 0 → D ≠ 0 →
        ((u * C₀ + A * v) * (B * D) - A * C₀ * (w * D + B * z)) / (B * D) ^ 2 =
          (A * C₀ / (B * D)) * (u / A + v / C₀ - w / B - z / D) := by
      intro A C₀ B D u v w z hA hC hB hD
      field_simp
      ring
    have hid := hlog_id (1 - a * ξ ^ 2) (1 - c * ξ ^ 2) (1 + b * ξ ^ 2) (1 + d * ξ ^ 2)
      (-2 * a * ξ) (-2 * c * ξ) (2 * b * ξ) (2 * d * ξ)
      (ne_of_gt ha_pos) (ne_of_gt hc_pos) (ne_of_gt hb_pos) (ne_of_gt hd_pos)
    rw [hid]
    ring
  have hQ_eq_Msq : Q ξ = abcdM a b c d ξ * abcdM a b c d ξ :=
    (Real.mul_self_sqrt (le_of_lt hQ_pos)).symm
  have hderivM : deriv (abcdM a b c d) ξ =
      abcdM a b c d ξ *
        ((-a) * ξ / (1 - a * ξ ^ 2) + (-c) * ξ / (1 - c * ξ ^ 2) -
          b * ξ / (1 + b * ξ ^ 2) - d * ξ / (1 + d * ξ ^ 2)) := by
    have h2M : 2 * abcdM a b c d ξ ≠ 0 := by positivity
    apply mul_left_cancel₀ h2M
    rw [← hrel, hQ_log, hQ_eq_Msq]
    ring
  rw [hderivM, abs_mul, abs_of_pos hM_pos]
  have hlog : |(-a) * ξ / (1 - a * ξ ^ 2) + (-c) * ξ / (1 - c * ξ ^ 2) -
      b * ξ / (1 + b * ξ ^ 2) - d * ξ / (1 + d * ξ ^ 2)| ≤ L := by
    have hba : |(-a) * ξ / (1 - a * ξ ^ 2)| ≤ Real.sqrt (-a) / 2 := by
      simpa [sub_eq_add_neg] using abs_mul_div_one_add_mul_sq_le hna ξ
    have hbc : |(-c) * ξ / (1 - c * ξ ^ 2)| ≤ Real.sqrt (-c) / 2 := by
      simpa [sub_eq_add_neg] using abs_mul_div_one_add_mul_sq_le hnc ξ
    have hbb := abs_mul_div_one_add_mul_sq_le hb ξ
    have hbd := abs_mul_div_one_add_mul_sq_le hd ξ
    dsimp [L]
    have htri1 := abs_sub ((-a) * ξ / (1 - a * ξ ^ 2) + (-c) * ξ / (1 - c * ξ ^ 2) -
      b * ξ / (1 + b * ξ ^ 2)) (d * ξ / (1 + d * ξ ^ 2))
    have htri2 := abs_sub ((-a) * ξ / (1 - a * ξ ^ 2) + (-c) * ξ / (1 - c * ξ ^ 2))
      (b * ξ / (1 + b * ξ ^ 2))
    have htri3 := abs_add_le ((-a) * ξ / (1 - a * ξ ^ 2)) ((-c) * ξ / (1 - c * ξ ^ 2))
    linarith
  have hL_nn : 0 ≤ L := by dsimp [L]; positivity
  have hmul : abcdM a b c d ξ *
      |(-a) * ξ / (1 - a * ξ ^ 2) + (-c) * ξ / (1 - c * ξ ^ 2) -
        b * ξ / (1 + b * ξ ^ 2) - d * ξ / (1 + d * ξ ^ 2)| ≤ 1 * L :=
    mul_le_mul hM_le1 hlog (abs_nonneg _) zero_le_one
  linarith

end Papers.arxiv_2011_09543

end
