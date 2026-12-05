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

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Whitham Kernel `K(ξ) = tanh(ξ) / ξ` and Dispersion Symbol `M(ξ) = √K(ξ)`

This module establishes the real-analytic properties of the Whitham kernel `K(ξ) = tanh(ξ) / ξ`
(extended smoothly by `K(0) = 1`) and its square root `M(ξ) = √K(ξ)` used in the ASMP, HP, and
DDK Whitham–Boussinesq models in Section 5 of Evgueni Dinvay, *Travelling waves in the Boussinesq
type systems* (`arXiv:2011.09543v2`, `draft_03.tex`).

## Main declarations

- `Papers.arxiv_2011_09543.whithamK`: the Whitham kernel `ξ ↦ tanh(ξ) / ξ` with `whithamK 0 = 1`.
- `Papers.arxiv_2011_09543.whithamM`: the dispersion symbol `ξ ↦ √(whithamK ξ)`.
- `Papers.arxiv_2011_09543.contDiff_whithamK`, `Papers.arxiv_2011_09543.contDiff_whithamM`:
  global `C^∞` smoothness of `whithamK` and `whithamM`.
- `Papers.arxiv_2011_09543.iteratedDeriv_two_whithamK_zero`,
  `Papers.arxiv_2011_09543.iteratedDeriv_two_whithamM_zero`:
  exact second derivatives at `0` (`-2 / 3` and `-1 / 3`).
- `Papers.arxiv_2011_09543.whithamK_strictAntiOn`,
  `Papers.arxiv_2011_09543.whithamM_strictAntiOn`:
  strict decrease on `[0, ∞)`.
- `Papers.arxiv_2011_09543.exists_whithamK_le_rpow`,
  `Papers.arxiv_2011_09543.exists_whithamK_inv_le_rpow`,
  `Papers.arxiv_2011_09543.exists_abs_deriv_whithamK_le`,
  `Papers.arxiv_2011_09543.exists_abs_deriv_whithamK_inv_le`,
  `Papers.arxiv_2011_09543.exists_abs_deriv_whithamM_le`:
  global symbol and derivative bounds.

## Source correspondence

- Eq. (5.5): `Papers.arxiv_2011_09543.whithamK`
- Sections 5.2–5.4 (`draft_03.tex:1711-1870`, symbol estimates for ASMP, HP, and DDK models)
-/

public section

namespace Papers.arxiv_2011_09543

/-! ### Auxiliary hyperbolic and even-derivative lemmas -/

private lemma sinh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.sinh x := by
  rw [Real.sinh_eq]
  have h1 : Real.exp (-x) < Real.exp x := Real.exp_lt_exp.mpr (by linarith)
  linarith

private lemma tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (sinh_pos_of_pos hx) (Real.cosh_pos x)

private lemma tanh_lt_one (x : ℝ) : Real.tanh x < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos x)]
  rw [Real.sinh_eq, Real.cosh_eq]
  have h := Real.exp_pos (-x)
  linarith

private lemma neg_one_lt_tanh (x : ℝ) : -1 < Real.tanh x := by
  have h := tanh_lt_one (-x)
  rw [Real.tanh_neg] at h
  linarith

private lemma abs_tanh_lt_one (x : ℝ) : |Real.tanh x| < 1 :=
  abs_lt.mpr ⟨neg_one_lt_tanh x, tanh_lt_one x⟩

private lemma abs_le_cosh (x : ℝ) : |x| ≤ Real.cosh x := by
  have hsinh_ge : ∀ t : ℝ, 0 ≤ t → t ≤ Real.sinh t := fun t ht ↦ by
    let g : ℝ → ℝ := fun u ↦ Real.sinh u - u
    have hderiv : ∀ u, HasDerivAt g (Real.cosh u - 1) u := fun u ↦
      (Real.hasDerivAt_sinh u).sub (hasDerivAt_id u)
    have hmono : Monotone g := monotone_of_deriv_nonneg
      (fun u ↦ (hderiv u).differentiableAt)
      (fun u ↦ by rw [(hderiv u).deriv]; linarith [Real.one_le_cosh u])
    have h0 : g 0 ≤ g t := hmono ht
    simp only [g, Real.sinh_zero, sub_self] at h0
    linarith
  have hcosh_ge_sinh : ∀ t : ℝ, Real.sinh t ≤ Real.cosh t := fun t ↦ by
    rw [Real.sinh_eq, Real.cosh_eq]
    linarith [Real.exp_pos (-t)]
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h]
    exact le_trans (hsinh_ge x h) (hcosh_ge_sinh x)
  · rw [abs_of_neg h, ← Real.cosh_neg]
    exact le_trans (hsinh_ge (-x) (by linarith)) (hcosh_ge_sinh (-x))

private lemma hasDerivAt_tanh (x : ℝ) :
    HasDerivAt Real.tanh (1 / (Real.cosh x) ^ 2) x := by
  have h1 : HasDerivAt (fun t ↦ Real.sinh t / Real.cosh t)
      ((Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / (Real.cosh x) ^ 2) x :=
    (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (ne_of_gt (Real.cosh_pos x))
  have h2 : Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x = 1 := by
    have hsq := Real.cosh_sq_sub_sinh_sq x
    nlinarith
  rw [h2] at h1
  exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ Real.tanh_eq_sinh_div_cosh t)

private lemma deriv_tanh (x : ℝ) : deriv Real.tanh x = 1 / (Real.cosh x) ^ 2 :=
  (hasDerivAt_tanh x).deriv

private lemma sinh_mul_cosh_gt_of_pos {x : ℝ} (hx : 0 < x) :
    x < Real.sinh x * Real.cosh x := by
  let g : ℝ → ℝ := fun t ↦ Real.sinh t * Real.cosh t - t
  have hderiv : ∀ t, HasDerivAt g (2 * (Real.sinh t) ^ 2) t := fun t ↦ by
    have h1 : HasDerivAt g (Real.cosh t * Real.cosh t + Real.sinh t * Real.sinh t - 1) t :=
      ((Real.hasDerivAt_sinh t).mul (Real.hasDerivAt_cosh t)).sub (hasDerivAt_id t)
    have hsq := Real.cosh_sq_sub_sinh_sq t
    have heq : Real.cosh t * Real.cosh t + Real.sinh t * Real.sinh t - 1 =
        2 * (Real.sinh t) ^ 2 := by
      nlinarith
    rwa [heq] at h1
  have hmono : StrictMonoOn g (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(hderiv t).deriv]
    exact mul_pos two_pos (sq_pos_of_pos (sinh_pos_of_pos ht))
  have h0 : g 0 < g x := hmono (Set.mem_Ici.mpr (le_refl 0)) (le_of_lt hx) hx
  simp only [g, Real.sinh_zero, Real.cosh_zero, mul_one, sub_self] at h0
  linarith

private lemma tanh_lt_self_of_pos {x : ℝ} (hx : 0 < x) : Real.tanh x < x := by
  let g : ℝ → ℝ := fun t ↦ t - Real.tanh t
  have hderiv : ∀ t, HasDerivAt g (1 - 1 / (Real.cosh t) ^ 2) t := fun t ↦
    (hasDerivAt_id t).sub (hasDerivAt_tanh t)
  have hmono : StrictMonoOn g (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(hderiv t).deriv]
    have hcosh : 1 < Real.cosh t := by
      have hsq := Real.cosh_sq_sub_sinh_sq t
      have hsp := sq_pos_of_pos (sinh_pos_of_pos ht)
      have hcp := Real.cosh_pos t
      nlinarith
    have h1 : 1 / (Real.cosh t) ^ 2 < 1 := by
      rw [div_lt_one (sq_pos_of_pos (Real.cosh_pos t))]
      nlinarith
    linarith
  have h0 : g 0 < g x := hmono (Set.mem_Ici.mpr (le_refl 0)) (le_of_lt hx) hx
  simp only [g, Real.tanh_zero, sub_self] at h0
  linarith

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

private lemma hasDerivAt_mul_self_of_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) :
    ∀ x, HasDerivAt (fun t : ℝ ↦ t * f t) (f x + x * deriv f x) x := fun x ↦ by
  have hd : HasDerivAt f (deriv f x) x :=
    (hf.differentiable (by simp) x).hasDerivAt
  have hmul : HasDerivAt (fun t : ℝ ↦ t * f t) (1 * f x + x * deriv f x) x :=
    (hasDerivAt_id x).mul hd
  rwa [one_mul] at hmul

/-! ### The Whitham kernel `K(ξ) = tanh(ξ) / ξ` and dispersion symbol `M(ξ) = √K(ξ)` -/

/-- The Whitham Fourier multiplier kernel `K(ξ) = tanh(ξ) / ξ`, extended continuously by
`K(0) = 1`. -/
@[expose] noncomputable def whithamK (ξ : ℝ) : ℝ :=
  if ξ = 0 then 1 else Real.tanh ξ / ξ

lemma whithamK_def (ξ : ℝ) :
    whithamK ξ = if ξ = 0 then 1 else Real.tanh ξ / ξ :=
  rfl

@[simp]
lemma whithamK_zero : whithamK 0 = 1 := by
  simp [whithamK_def]

lemma whithamK_of_ne_zero {ξ : ℝ} (hξ : ξ ≠ 0) :
    whithamK ξ = Real.tanh ξ / ξ := by
  simp [whithamK_def, hξ]

private lemma whithamK_eq_dslope_sinh_div_cosh (ξ : ℝ) :
    whithamK ξ = dslope Real.sinh 0 ξ / Real.cosh ξ := by
  by_cases hξ : ξ = 0
  · subst hξ
    simp [whithamK_zero]
  · rw [whithamK_of_ne_zero hξ, dslope_of_ne _ hξ, slope_def_field, Real.sinh_zero, sub_zero,
      sub_zero, Real.tanh_eq_sinh_div_cosh, div_div, div_div, mul_comm]

/-- `whithamK` is an even function on `ℝ`. -/
theorem whithamK_even : Function.Even whithamK := by
  intro ξ
  by_cases hξ : ξ = 0
  · subst hξ; simp
  · rw [whithamK_of_ne_zero (neg_ne_zero.mpr hξ), whithamK_of_ne_zero hξ,
      Real.tanh_neg, neg_div_neg_eq]

/-- `whithamK` is strictly positive everywhere on `ℝ`. -/
theorem whithamK_pos (ξ : ℝ) : 0 < whithamK ξ := by
  rcases lt_trichotomy ξ 0 with hlt | rfl | hgt
  · rw [whithamK_of_ne_zero (ne_of_lt hlt)]
    have hpos : 0 < -ξ := neg_pos.mpr hlt
    have ht : 0 < Real.tanh (-ξ) := tanh_pos_of_pos hpos
    rw [Real.tanh_neg] at ht
    exact div_pos_of_neg_of_neg (by linarith) hlt
  · simp
  · rw [whithamK_of_ne_zero (ne_of_gt hgt)]
    exact div_pos (tanh_pos_of_pos hgt) hgt

/-- `whithamK` is bounded above by `1` on `ℝ`. -/
theorem whithamK_le_one (ξ : ℝ) : whithamK ξ ≤ 1 := by
  rcases lt_trichotomy ξ 0 with hlt | rfl | hgt
  · have hpos : 0 < -ξ := neg_pos.mpr hlt
    have h := tanh_lt_self_of_pos hpos
    rw [← whithamK_even ξ, whithamK_of_ne_zero (ne_of_gt hpos)]
    exact le_of_lt ((div_lt_one hpos).mpr h)
  · simp
  · rw [whithamK_of_ne_zero (ne_of_gt hgt)]
    exact le_of_lt ((div_lt_one hgt).mpr (tanh_lt_self_of_pos hgt))

/-- `whithamK ξ < 1` for every nonzero `ξ`. -/
theorem whithamK_lt_one {ξ : ℝ} (hξ : ξ ≠ 0) : whithamK ξ < 1 := by
  rcases lt_or_gt_of_ne hξ with hlt | hgt
  · have hpos : 0 < -ξ := neg_pos.mpr hlt
    rw [← whithamK_even ξ, whithamK_of_ne_zero (ne_of_gt hpos)]
    exact (div_lt_one hpos).mpr (tanh_lt_self_of_pos hpos)
  · rw [whithamK_of_ne_zero (ne_of_gt hgt)]
    exact (div_lt_one hgt).mpr (tanh_lt_self_of_pos hgt)

/-- `whithamK` is real-analytic at every point of `ℝ`. -/
theorem analyticAt_whithamK (ξ : ℝ) : AnalyticAt ℝ whithamK ξ := by
  have heq : whithamK = fun t ↦ dslope Real.sinh 0 t / Real.cosh t :=
    funext whithamK_eq_dslope_sinh_div_cosh
  rw [heq]
  exact (Real.analyticAt_sinh.dslope 0).div Real.analyticAt_cosh (ne_of_gt (Real.cosh_pos ξ))

/-- `whithamK` is `C^∞` on `ℝ`. -/
theorem contDiff_whithamK : ContDiff ℝ ⊤ whithamK :=
  contDiff_iff_contDiffAt.mpr fun ξ ↦ (analyticAt_whithamK ξ).contDiffAt

lemma hasDerivAt_whithamK_of_ne_zero {ξ : ℝ} (hξ : ξ ≠ 0) :
    HasDerivAt whithamK ((ξ / (Real.cosh ξ) ^ 2 - Real.tanh ξ) / ξ ^ 2) ξ := by
  have h1 : HasDerivAt (fun t ↦ Real.tanh t / t)
      ((1 / (Real.cosh ξ) ^ 2 * ξ - Real.tanh ξ * 1) / ξ ^ 2) ξ :=
    (hasDerivAt_tanh ξ).div (hasDerivAt_id ξ) hξ
  have heq : whithamK =ᶠ[nhds ξ] fun t ↦ Real.tanh t / t := by
    filter_upwards [isOpen_ne.mem_nhds hξ] with t ht
    exact whithamK_of_ne_zero ht
  convert h1.congr_of_eventuallyEq heq using 1
  ring

lemma deriv_whithamK_of_ne_zero {ξ : ℝ} (hξ : ξ ≠ 0) :
    deriv whithamK ξ = (ξ / (Real.cosh ξ) ^ 2 - Real.tanh ξ) / ξ ^ 2 :=
  (hasDerivAt_whithamK_of_ne_zero hξ).deriv

lemma deriv_whithamK_neg_of_pos {ξ : ℝ} (hξ : 0 < ξ) : deriv whithamK ξ < 0 := by
  rw [deriv_whithamK_of_ne_zero (ne_of_gt hξ)]
  apply div_neg_of_neg_of_pos _ (sq_pos_of_pos hξ)
  have hgt := sinh_mul_cosh_gt_of_pos hξ
  have hcpos := Real.cosh_pos ξ
  rw [Real.tanh_eq_sinh_div_cosh]
  have hnum : ξ - Real.sinh ξ * Real.cosh ξ < 0 := by linarith
  have heq : ξ / (Real.cosh ξ) ^ 2 - Real.sinh ξ / Real.cosh ξ =
      (ξ - Real.sinh ξ * Real.cosh ξ) / (Real.cosh ξ) ^ 2 := by
    field_simp [ne_of_gt hcpos]
  rw [heq]
  exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos hcpos)

/-- `whithamK` is strictly decreasing on `[0, ∞)`. -/
theorem whithamK_strictAntiOn : StrictAntiOn whithamK (Set.Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0)
    contDiff_whithamK.continuous.continuousOn fun ξ hξ ↦ ?_
  rw [interior_Ici] at hξ
  exact deriv_whithamK_neg_of_pos hξ

/-- Uniform upper bound away from `0`: for `ξ₁ > 0` and `|ξ| ≥ ξ₁`,
`whithamK ξ ≤ whithamK ξ₁`. -/
theorem whithamK_le_of_le_abs {ξ₁ ξ : ℝ} (hξ₁ : 0 < ξ₁) (hξ : ξ₁ ≤ |ξ|) :
    whithamK ξ ≤ whithamK ξ₁ := by
  have hev : whithamK |ξ| = whithamK ξ := by
    rcases le_or_gt 0 ξ with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, whithamK_even ξ]
  rw [← hev]
  exact whithamK_strictAntiOn.antitoneOn (le_of_lt hξ₁) (abs_nonneg ξ) hξ

/-- First derivative of `whithamK` vanishes at `0`. -/
@[simp]
theorem deriv_whithamK_zero : deriv whithamK 0 = 0 :=
  deriv_of_even_zero whithamK_even

/-- Third derivative of `whithamK` vanishes at `0`. -/
@[simp]
theorem iteratedDeriv_three_whithamK_zero : iteratedDeriv 3 whithamK 0 = 0 :=
  iteratedDeriv_three_of_even_zero whithamK_even

private lemma whithamK_mul_cosh_eq (ξ : ℝ) :
    ξ * (whithamK ξ * Real.cosh ξ) = Real.sinh ξ := by
  by_cases hξ : ξ = 0
  · subst hξ; simp
  · rw [whithamK_of_ne_zero hξ, Real.tanh_eq_sinh_div_cosh]
    field_simp [hξ, ne_of_gt (Real.cosh_pos ξ)]

/-- Exact second derivative of `whithamK` at `0`: `K''(0) = -2 / 3`. -/
@[simp]
theorem iteratedDeriv_two_whithamK_zero : iteratedDeriv 2 whithamK 0 = -2 / 3 := by
  let g : ℝ → ℝ := fun x ↦ whithamK x * Real.cosh x
  have hg_cd : ContDiff ℝ ⊤ g := contDiff_whithamK.mul Real.contDiff_cosh
  have hfg : (fun x ↦ x * g x) = Real.sinh := funext whithamK_mul_cosh_eq
  have hd1 : deriv (fun x ↦ x * g x) = fun x ↦ g x + x * deriv g x :=
    funext fun x ↦ (hasDerivAt_mul_self_of_contDiff hg_cd x).deriv
  have hg1_cd : ContDiff ℝ ⊤ (deriv g) := contDiff_deriv_of_contDiff_top hg_cd
  have hd2 : deriv (fun x ↦ g x + x * deriv g x) =
      fun x ↦ 2 * deriv g x + x * deriv (deriv g) x := funext fun x ↦ by
    have h1 : HasDerivAt g (deriv g x) x := (hg_cd.differentiable (by simp) x).hasDerivAt
    have h2 := hasDerivAt_mul_self_of_contDiff hg1_cd x
    convert (h1.add h2).deriv using 1
    ring
  have hg2_cd : ContDiff ℝ ⊤ (deriv (deriv g)) := contDiff_deriv_of_contDiff_top hg1_cd
  have hd3 : deriv (fun x ↦ 2 * deriv g x + x * deriv (deriv g) x) 0 =
      3 * deriv (deriv g) 0 := by
    have h1 : HasDerivAt (fun x ↦ 2 * deriv g x) (2 * deriv (deriv g) 0) 0 :=
      ((hg1_cd.differentiable (by simp) 0).hasDerivAt).const_mul 2
    have h2 := hasDerivAt_mul_self_of_contDiff hg2_cd 0
    convert (h1.add h2).deriv using 1
    ring
  have hsinh3 : iteratedDeriv 3 Real.sinh 0 = 1 := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    simp [Real.deriv_sinh, Real.deriv_cosh]
  have h3eq : iteratedDeriv 3 Real.sinh 0 = 3 * deriv (deriv g) 0 := by
    rw [← hfg, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2, hd3]
  have hdg2_0 : deriv (deriv g) 0 = 1 / 3 := by linarith
  have hK_cd : ContDiff ℝ ⊤ whithamK := contDiff_whithamK
  have hK1_cd : ContDiff ℝ ⊤ (deriv whithamK) := contDiff_deriv_of_contDiff_top hK_cd
  have hgd1 : deriv g = fun x ↦ deriv whithamK x * Real.cosh x + whithamK x * Real.sinh x :=
    funext fun x ↦ by
      have h1 : HasDerivAt whithamK (deriv whithamK x) x :=
        (hK_cd.differentiable (by simp) x).hasDerivAt
      have h2 := Real.hasDerivAt_cosh x
      exact (h1.mul h2).deriv
  have hgd2_0 : deriv (deriv g) 0 =
      deriv (deriv whithamK) 0 * Real.cosh 0 +
        2 * deriv whithamK 0 * Real.sinh 0 + whithamK 0 * Real.cosh 0 := by
    rw [hgd1]
    have h1 : HasDerivAt (fun x ↦ deriv whithamK x * Real.cosh x)
        (deriv (deriv whithamK) 0 * Real.cosh 0 + deriv whithamK 0 * Real.sinh 0) 0 :=
      ((hK1_cd.differentiable (by simp) 0).hasDerivAt).mul (Real.hasDerivAt_cosh 0)
    have h2 : HasDerivAt (fun x ↦ whithamK x * Real.sinh x)
        (deriv whithamK 0 * Real.sinh 0 + whithamK 0 * Real.cosh 0) 0 :=
      ((hK_cd.differentiable (by simp) 0).hasDerivAt).mul (Real.hasDerivAt_sinh 0)
    convert (h1.add h2).deriv using 1
    ring
  rw [Real.cosh_zero, Real.sinh_zero, whithamK_zero, deriv_whithamK_zero] at hgd2_0
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  linarith

/-- Decay bound `whithamK ξ ≤ √2 * (1 + ξ^2)^(-1/2)` for all `ξ ∈ ℝ`. -/
theorem whithamK_le_sqrt_two_mul_rpow (ξ : ℝ) :
    whithamK ξ ≤ Real.sqrt 2 * (1 + ξ ^ 2) ^ (-(1 : ℝ) / 2) := by
  have hpos : 0 < 1 + ξ ^ 2 := by positivity
  have hrpow : (1 + ξ ^ 2) ^ (-(1 : ℝ) / 2) = (Real.sqrt (1 + ξ ^ 2))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (le_of_lt hpos)]
    ring_nf
  rw [hrpow, ← div_eq_mul_inv, le_div_iff₀ (Real.sqrt_pos.mpr hpos)]
  by_cases h1 : |ξ| ≤ 1
  · have hK : whithamK ξ ≤ 1 := whithamK_le_one ξ
    have hsq : Real.sqrt (1 + ξ ^ 2) ≤ Real.sqrt 2 := by
      apply Real.sqrt_le_sqrt
      have : ξ ^ 2 ≤ 1 := by nlinarith [sq_abs ξ, abs_nonneg ξ]
      linarith
    nlinarith [Real.sqrt_nonneg (1 + ξ ^ 2)]
  · push Not at h1
    have hne : ξ ≠ 0 := by
      intro h0; subst h0; norm_num at h1
    have hK_le : whithamK ξ ≤ 1 / |ξ| := by
      rw [whithamK_of_ne_zero hne]
      have habs : |Real.tanh ξ / ξ| = |Real.tanh ξ| / |ξ| := abs_div _ _
      have hposK : 0 < Real.tanh ξ / ξ := by
        simpa [whithamK_of_ne_zero hne] using whithamK_pos ξ
      rw [← abs_of_pos hposK, habs]
      exact div_le_div_of_nonneg_right (le_of_lt (abs_tanh_lt_one ξ)) (abs_nonneg ξ)
    have hsq : Real.sqrt (1 + ξ ^ 2) ≤ Real.sqrt 2 * |ξ| := by
      have h12 : 1 + ξ ^ 2 ≤ 2 * |ξ| ^ 2 := by
        rw [sq_abs]
        have : 1 ≤ ξ ^ 2 := by nlinarith [sq_abs ξ]
        linarith
      calc Real.sqrt (1 + ξ ^ 2)
          ≤ Real.sqrt (2 * |ξ| ^ 2) := Real.sqrt_le_sqrt h12
        _ = Real.sqrt 2 * Real.sqrt (|ξ| ^ 2) := Real.sqrt_mul (by norm_num) _
        _ = Real.sqrt 2 * |ξ| := by rw [Real.sqrt_sq (abs_nonneg ξ)]
    have habs_pos : 0 < |ξ| := by linarith
    calc whithamK ξ * Real.sqrt (1 + ξ ^ 2)
        ≤ (1 / |ξ|) * (Real.sqrt 2 * |ξ|) :=
          mul_le_mul hK_le hsq (Real.sqrt_nonneg _) (by positivity)
      _ = Real.sqrt 2 := by field_simp [ne_of_gt habs_pos]

/-- Existential Bessel-weight decay bound `K(ξ) ≤ C (1 + ξ^2)^(-1/2)`. -/
theorem exists_whithamK_le_rpow :
    ∃ C > 0, ∀ ξ : ℝ, whithamK ξ ≤ C * (1 + ξ ^ 2) ^ (-(1 : ℝ) / 2) :=
  ⟨Real.sqrt 2, Real.sqrt_pos.mpr two_pos, whithamK_le_sqrt_two_mul_rpow⟩

/-- Inverse growth bound `K(ξ)⁻¹ ≤ (whithamK 1)⁻¹ * (1 + ξ^2)^(1/2)` for all `ξ ∈ ℝ`. -/
theorem whithamK_inv_le_rpow (ξ : ℝ) :
    (whithamK ξ)⁻¹ ≤ (whithamK 1)⁻¹ * (1 + ξ ^ 2) ^ ((1 : ℝ) / 2) := by
  have hpos : 0 < 1 + ξ ^ 2 := by positivity
  rw [← Real.sqrt_eq_rpow]
  have hK1_pos : 0 < whithamK 1 := whithamK_pos 1
  by_cases h1 : |ξ| ≤ 1
  · have hK_ge : whithamK 1 ≤ whithamK ξ := by
      have hev : whithamK |ξ| = whithamK ξ := by
        rcases le_or_gt 0 ξ with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_neg h, whithamK_even ξ]
      rw [← hev]
      exact whithamK_strictAntiOn.antitoneOn (abs_nonneg ξ) zero_le_one h1
    have hinv : (whithamK ξ)⁻¹ ≤ (whithamK 1)⁻¹ :=
      inv_anti₀ hK1_pos hK_ge
    have hsq : 1 ≤ Real.sqrt (1 + ξ ^ 2) :=
      Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg ξ])
    calc (whithamK ξ)⁻¹
        ≤ (whithamK 1)⁻¹ * 1 := by linarith
      _ ≤ (whithamK 1)⁻¹ * Real.sqrt (1 + ξ ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr (le_of_lt hK1_pos))
  · push Not at h1
    have hne : ξ ≠ 0 := by
      intro h0; subst h0; norm_num at h1
    have ht1 : Real.tanh 1 ≤ Real.tanh |ξ| := by
      have hmono : Monotone Real.tanh := monotone_of_deriv_nonneg
        (fun x ↦ (hasDerivAt_tanh x).differentiableAt)
        (fun x ↦ by rw [deriv_tanh]; positivity)
      exact hmono (le_of_lt h1)
    have hK_eq : whithamK ξ = Real.tanh |ξ| / |ξ| := by
      rcases le_or_gt 0 ξ with h | h
      · rw [abs_of_nonneg h, whithamK_of_ne_zero hne]
      · rw [abs_of_neg h, ← whithamK_even ξ, whithamK_of_ne_zero (neg_ne_zero.mpr hne)]
    have hK1_eq : whithamK 1 = Real.tanh 1 := by
      rw [whithamK_of_ne_zero one_ne_zero, div_one]
    have ht1_pos : 0 < Real.tanh 1 := tanh_pos_of_pos one_pos
    have hinv : (whithamK ξ)⁻¹ ≤ (whithamK 1)⁻¹ * |ξ| := by
      rw [hK_eq, hK1_eq, inv_div, div_eq_mul_inv, mul_comm |ξ| _]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ ht1_pos ht1) (abs_nonneg ξ)
    have hsq : |ξ| ≤ Real.sqrt (1 + ξ ^ 2) := by
      rw [← Real.sqrt_sq (abs_nonneg ξ), sq_abs]
      exact Real.sqrt_le_sqrt (by linarith)
    calc (whithamK ξ)⁻¹
        ≤ (whithamK 1)⁻¹ * |ξ| := hinv
      _ ≤ (whithamK 1)⁻¹ * Real.sqrt (1 + ξ ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr (le_of_lt hK1_pos))

/-- Existential Bessel-weight growth bound `K(ξ)⁻¹ ≤ C (1 + ξ^2)^(1/2)`. -/
theorem exists_whithamK_inv_le_rpow :
    ∃ C > 0, ∀ ξ : ℝ, (whithamK ξ)⁻¹ ≤ C * (1 + ξ ^ 2) ^ ((1 : ℝ) / 2) :=
  ⟨(whithamK 1)⁻¹, inv_pos.mpr (whithamK_pos 1), whithamK_inv_le_rpow⟩

private lemma abs_div_cosh_sq_le_one (ξ : ℝ) : |ξ / (Real.cosh ξ) ^ 2| ≤ 1 := by
  rw [abs_div, abs_of_pos (sq_pos_of_pos (Real.cosh_pos ξ)),
    div_le_one (sq_pos_of_pos (Real.cosh_pos ξ))]
  have h1 : |ξ| ≤ Real.cosh ξ := abs_le_cosh ξ
  have h2 : 1 ≤ Real.cosh ξ := Real.one_le_cosh ξ
  nlinarith [abs_nonneg ξ]

/-- Global decay bound `|K'(ξ)| ≤ C (1 + ξ^2)^(-1)` (in particular `K'` is bounded). -/
theorem exists_abs_deriv_whithamK_le_rpow :
    ∃ C > 0, ∀ ξ : ℝ, |deriv whithamK ξ| ≤ C * (1 + ξ ^ 2) ^ (-(1 : ℝ)) := by
  have hcont : Continuous (fun ξ ↦ |deriv whithamK ξ| * (1 + ξ ^ 2)) :=
    ((contDiff_deriv_of_contDiff_top contDiff_whithamK).continuous.abs).mul
      (continuous_const.add (continuous_pow 2))
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-1 : ℝ) 1) hcont.continuousOn
  refine ⟨max (max M₀ 4) 1, by positivity, fun ξ ↦ ?_⟩
  have hpos : 0 < 1 + ξ ^ 2 := by positivity
  rw [Real.rpow_neg_one, ← div_eq_mul_inv, le_div_iff₀ hpos]
  by_cases h1 : |ξ| ≤ 1
  · have hmem : ξ ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp h1
    have hb := hM₀ ξ hmem
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (le_of_lt hpos))] at hb
    exact le_trans hb (le_trans (le_max_left _ _) (le_max_left _ _))
  · push Not at h1
    have hne : ξ ≠ 0 := by intro h0; subst h0; norm_num at h1
    rw [deriv_whithamK_of_ne_zero hne]
    have hnum : |ξ / (Real.cosh ξ) ^ 2 - Real.tanh ξ| ≤ 2 := by
      have hterm1 : |ξ / (Real.cosh ξ) ^ 2| ≤ 1 := abs_div_cosh_sq_le_one ξ
      have hterm2 : |Real.tanh ξ| ≤ 1 := le_of_lt (abs_tanh_lt_one ξ)
      calc |ξ / (Real.cosh ξ) ^ 2 - Real.tanh ξ|
          ≤ |ξ / (Real.cosh ξ) ^ 2| + |Real.tanh ξ| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add hterm1 hterm2
        _ = 2 := by norm_num
    have hsq_pos : 0 < ξ ^ 2 := sq_pos_of_ne_zero hne
    have hfrac : (1 + ξ ^ 2) / ξ ^ 2 ≤ 2 := by
      rw [div_le_iff₀ hsq_pos]
      have : 1 ≤ ξ ^ 2 := by nlinarith [sq_abs ξ]
      linarith
    calc |(ξ / (Real.cosh ξ) ^ 2 - Real.tanh ξ) / ξ ^ 2| * (1 + ξ ^ 2)
        = |ξ / (Real.cosh ξ) ^ 2 - Real.tanh ξ| * ((1 + ξ ^ 2) / ξ ^ 2) := by
          rw [abs_div, abs_of_pos hsq_pos]; ring
      _ ≤ 2 * 2 := mul_le_mul hnum hfrac (by positivity) (by norm_num)
      _ = 4 := by norm_num
      _ ≤ max (max M₀ 4) 1 := le_trans (le_max_right _ _) (le_max_left _ _)

/-- `deriv whithamK` is globally bounded on `ℝ`. -/
theorem exists_abs_deriv_whithamK_le :
    ∃ C > 0, ∀ ξ : ℝ, |deriv whithamK ξ| ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_abs_deriv_whithamK_le_rpow
  refine ⟨C, hC, fun ξ ↦ le_trans (h ξ) ?_⟩
  have h1 : (1 + ξ ^ 2) ^ (-(1 : ℝ)) ≤ 1 := by
    rw [Real.rpow_neg_one]
    exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ξ])
  nlinarith

/-- `(whithamK ·)⁻¹` is `C^∞` on `ℝ`. -/
theorem contDiff_whithamK_inv : ContDiff ℝ ⊤ (fun ξ ↦ (whithamK ξ)⁻¹) :=
  contDiff_whithamK.inv fun ξ ↦ ne_of_gt (whithamK_pos ξ)

/-- The derivative of `ξ ↦ (whithamK ξ)⁻¹` is globally bounded on `ℝ`. -/
theorem exists_abs_deriv_whithamK_inv_le :
    ∃ C > 0, ∀ ξ : ℝ, |deriv (fun t ↦ (whithamK t)⁻¹) ξ| ≤ C := by
  have hcont : Continuous (deriv fun t ↦ (whithamK t)⁻¹) :=
    (contDiff_deriv_of_contDiff_top contDiff_whithamK_inv).continuous
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-1 : ℝ) 1) hcont.continuousOn
  have ht1_pos : 0 < Real.tanh 1 := tanh_pos_of_pos one_pos
  let B : ℝ := 2 / (Real.tanh 1) ^ 2
  refine ⟨max (max M₀ B) 1, by positivity, fun ξ ↦ ?_⟩
  by_cases h1 : |ξ| ≤ 1
  · have hb := hM₀ ξ (abs_le.mp h1)
    rw [Real.norm_eq_abs] at hb
    exact le_trans hb (le_trans (le_max_left _ _) (le_max_left _ _))
  · push Not at h1
    have hne : ξ ≠ 0 := by intro h0; subst h0; norm_num at h1
    have hderiv : deriv (fun t ↦ (whithamK t)⁻¹) ξ =
        -deriv whithamK ξ / (whithamK ξ) ^ 2 := by
      have hd : HasDerivAt whithamK (deriv whithamK ξ) ξ :=
        (contDiff_whithamK.differentiable (by simp) ξ).hasDerivAt
      exact (hd.inv (ne_of_gt (whithamK_pos ξ))).deriv
    rw [hderiv, deriv_whithamK_of_ne_zero hne, whithamK_of_ne_zero hne]
    have ht_ne : Real.tanh ξ ≠ 0 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := tanh_pos_of_pos (neg_pos.mpr hlt)
        rw [Real.tanh_neg] at this
        linarith
      · exact ne_of_gt (tanh_pos_of_pos hgt)
    have hsimp : -((ξ / (Real.cosh ξ) ^ 2 - Real.tanh ξ) / ξ ^ 2) / (Real.tanh ξ / ξ) ^ 2 =
        (Real.tanh ξ - ξ / (Real.cosh ξ) ^ 2) / (Real.tanh ξ) ^ 2 := by
      field_simp [hne, ht_ne]
      ring
    rw [hsimp, abs_div, abs_of_pos (sq_pos_of_ne_zero ht_ne)]
    have hnum : |Real.tanh ξ - ξ / (Real.cosh ξ) ^ 2| ≤ 2 := by
      have hterm1 : |Real.tanh ξ| ≤ 1 := le_of_lt (abs_tanh_lt_one ξ)
      have hterm2 : |ξ / (Real.cosh ξ) ^ 2| ≤ 1 := abs_div_cosh_sq_le_one ξ
      calc |Real.tanh ξ - ξ / (Real.cosh ξ) ^ 2|
          ≤ |Real.tanh ξ| + |ξ / (Real.cosh ξ) ^ 2| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add hterm1 hterm2
        _ = 2 := by norm_num
    have hden : (Real.tanh 1) ^ 2 ≤ (Real.tanh ξ) ^ 2 := by
      have hmono : Monotone Real.tanh := monotone_of_deriv_nonneg
        (fun x ↦ (hasDerivAt_tanh x).differentiableAt)
        (fun x ↦ by rw [deriv_tanh]; positivity)
      have habs : Real.tanh 1 ≤ |Real.tanh ξ| := by
        have h1t := hmono (le_of_lt h1)
        rcases le_or_gt 0 ξ with h | h
        · rw [abs_of_nonneg h] at h1t
          exact le_trans h1t (le_abs_self _)
        · rw [abs_of_neg h, Real.tanh_neg] at h1t
          rw [abs_of_neg (by linarith)]
          exact h1t
      have := mul_self_le_mul_self (le_of_lt ht1_pos) habs
      simpa [sq, sq_abs] using this
    calc |Real.tanh ξ - ξ / (Real.cosh ξ) ^ 2| / (Real.tanh ξ) ^ 2
        ≤ 2 / (Real.tanh 1) ^ 2 :=
          div_le_div₀ (by norm_num) hnum (sq_pos_of_pos ht1_pos) hden
      _ = B := rfl
      _ ≤ max (max M₀ B) 1 := le_trans (le_max_right _ _) (le_max_left _ _)

/-- `(whithamK ·) ^ 2` is `C^∞` on `ℝ`. -/
theorem contDiff_whithamK_sq : ContDiff ℝ ⊤ (fun ξ ↦ (whithamK ξ) ^ 2) :=
  contDiff_whithamK.pow 2

/-- Decay bound `(whithamK ξ)^2 ≤ 2 * (1 + ξ^2)^(-1)` for all `ξ ∈ ℝ` (used in the DDK model). -/
theorem exists_whithamK_sq_le_rpow :
    ∃ C > 0, ∀ ξ : ℝ, (whithamK ξ) ^ 2 ≤ C * (1 + ξ ^ 2) ^ (-(1 : ℝ)) := by
  refine ⟨2, two_pos, fun ξ ↦ ?_⟩
  have hpos : 0 < 1 + ξ ^ 2 := by positivity
  have hrpow : (1 + ξ ^ 2) ^ (-(1 : ℝ)) = ((1 + ξ ^ 2) ^ (-(1 : ℝ) / 2)) ^ 2 := by
    rw [← Real.rpow_natCast ((1 + ξ ^ 2) ^ _), ← Real.rpow_mul (le_of_lt hpos)]
    norm_num
  have hK := whithamK_le_sqrt_two_mul_rpow ξ
  have hKnn : 0 ≤ whithamK ξ := le_of_lt (whithamK_pos ξ)
  calc (whithamK ξ) ^ 2
      ≤ (Real.sqrt 2 * (1 + ξ ^ 2) ^ (-(1 : ℝ) / 2)) ^ 2 :=
        pow_le_pow_left₀ hKnn hK 2
    _ = (Real.sqrt 2) ^ 2 * ((1 + ξ ^ 2) ^ (-(1 : ℝ) / 2)) ^ 2 := mul_pow _ _ 2
    _ = 2 * (1 + ξ ^ 2) ^ (-(1 : ℝ)) := by
        rw [Real.sq_sqrt (by norm_num), ← hrpow]

/-- The derivative of `ξ ↦ (whithamK ξ)^2` is globally bounded on `ℝ`. -/
theorem exists_abs_deriv_whithamK_sq_le :
    ∃ C > 0, ∀ ξ : ℝ, |deriv (fun t ↦ (whithamK t) ^ 2) ξ| ≤ C := by
  obtain ⟨C, hC, hK'⟩ := exists_abs_deriv_whithamK_le
  refine ⟨2 * C, by positivity, fun ξ ↦ ?_⟩
  have hd : HasDerivAt whithamK (deriv whithamK ξ) ξ :=
    (contDiff_whithamK.differentiable (by simp) ξ).hasDerivAt
  have hd2 : HasDerivAt (fun t ↦ (whithamK t) ^ 2) (2 * whithamK ξ * deriv whithamK ξ) ξ := by
    convert hd.pow 2 using 1
    ring
  rw [hd2.deriv, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos (whithamK_pos ξ)]
  have hle1 : whithamK ξ ≤ 1 := whithamK_le_one ξ
  nlinarith [hK' ξ, abs_nonneg (deriv whithamK ξ), whithamK_pos ξ]

/-- The Whitham dispersion symbol `M(ξ) = √(whithamK ξ)` used in the ASMP, HP, and DDK models. -/
@[expose] noncomputable def whithamM (ξ : ℝ) : ℝ :=
  Real.sqrt (whithamK ξ)

lemma whithamM_def (ξ : ℝ) : whithamM ξ = Real.sqrt (whithamK ξ) :=
  rfl

@[simp]
lemma whithamM_zero : whithamM 0 = 1 := by
  simp [whithamM_def]

/-- `whithamM` is an even function on `ℝ`. -/
theorem whithamM_even : Function.Even whithamM := fun ξ ↦ by
  simp only [whithamM_def, whithamK_even ξ]

/-- `whithamM` is strictly positive everywhere on `ℝ`. -/
theorem whithamM_pos (ξ : ℝ) : 0 < whithamM ξ :=
  Real.sqrt_pos.mpr (whithamK_pos ξ)

/-- `whithamM` is bounded above by `1` on `ℝ`. -/
theorem whithamM_le_one (ξ : ℝ) : whithamM ξ ≤ 1 := by
  rw [whithamM_def, show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
  exact Real.sqrt_le_sqrt (whithamK_le_one ξ)

/-- `whithamM ξ < 1` for every nonzero `ξ`. -/
theorem whithamM_lt_one {ξ : ℝ} (hξ : ξ ≠ 0) : whithamM ξ < 1 := by
  rw [whithamM_def, show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
  exact Real.sqrt_lt_sqrt (le_of_lt (whithamK_pos ξ)) (whithamK_lt_one hξ)

/-- `whithamM` is `C^∞` on `ℝ`. -/
theorem contDiff_whithamM : ContDiff ℝ ⊤ whithamM :=
  contDiff_whithamK.sqrt fun ξ ↦ ne_of_gt (whithamK_pos ξ)

/-- `whithamM` is strictly decreasing on `[0, ∞)`. -/
theorem whithamM_strictAntiOn : StrictAntiOn whithamM (Set.Ici 0) := fun _ hx y hy hxy ↦
  Real.sqrt_lt_sqrt (le_of_lt (whithamK_pos y)) (whithamK_strictAntiOn hx hy hxy)

/-- Uniform upper bound away from `0`: for `ξ₁ > 0` and `|ξ| ≥ ξ₁`,
`whithamM ξ ≤ whithamM ξ₁`. -/
theorem whithamM_le_of_le_abs {ξ₁ ξ : ℝ} (hξ₁ : 0 < ξ₁) (hξ : ξ₁ ≤ |ξ|) :
    whithamM ξ ≤ whithamM ξ₁ :=
  Real.sqrt_le_sqrt (whithamK_le_of_le_abs hξ₁ hξ)

/-- First derivative of `whithamM` vanishes at `0`. -/
@[simp]
theorem deriv_whithamM_zero : deriv whithamM 0 = 0 :=
  deriv_of_even_zero whithamM_even

/-- Third derivative of `whithamM` vanishes at `0`. -/
@[simp]
theorem iteratedDeriv_three_whithamM_zero : iteratedDeriv 3 whithamM 0 = 0 :=
  iteratedDeriv_three_of_even_zero whithamM_even

private lemma whithamM_sq (ξ : ℝ) : whithamM ξ * whithamM ξ = whithamK ξ :=
  Real.mul_self_sqrt (le_of_lt (whithamK_pos ξ))

/-- Exact second derivative of `whithamM` at `0`: `M''(0) = -1 / 3`. -/
@[simp]
theorem iteratedDeriv_two_whithamM_zero : iteratedDeriv 2 whithamM 0 = -1 / 3 := by
  have hM_cd : ContDiff ℝ ⊤ whithamM := contDiff_whithamM
  have hM1_cd : ContDiff ℝ ⊤ (deriv whithamM) := contDiff_deriv_of_contDiff_top hM_cd
  have hsq : (fun x ↦ whithamM x * whithamM x) = whithamK := funext whithamM_sq
  have hd1 : deriv whithamK = fun x ↦ 2 * (whithamM x * deriv whithamM x) := funext fun x ↦ by
    rw [← hsq]
    have hd := (hM_cd.differentiable (by simp) x).hasDerivAt
    convert (hd.mul hd).deriv using 1
    ring
  have hd2 : deriv (deriv whithamK) 0 =
      2 * (deriv whithamM 0 * deriv whithamM 0 + whithamM 0 * deriv (deriv whithamM) 0) := by
    rw [hd1]
    have h1 := (hM_cd.differentiable (by simp) 0).hasDerivAt
    have h2 := (hM1_cd.differentiable (by simp) 0).hasDerivAt
    exact ((h1.mul h2).const_mul 2).deriv
  have hK2 : deriv (deriv whithamK) 0 = -2 / 3 := by
    have h := iteratedDeriv_two_whithamK_zero
    rwa [iteratedDeriv_succ, iteratedDeriv_one] at h
  rw [whithamM_zero, deriv_whithamM_zero] at hd2
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  linarith

/-- There exists a neighbourhood `[-ξ₁, ξ₁]` of `0` on which `M''(ξ)` is uniformly bounded above
by a strictly negative constant. -/
theorem exists_whithamM_iteratedDeriv_two_neg :
    ∃ ξ₁ > 0, ∃ m₂ < 0, ∀ ξ ∈ Set.Icc (-ξ₁) ξ₁, iteratedDeriv 2 whithamM ξ ≤ m₂ := by
  have hcont : Continuous (iteratedDeriv 2 whithamM) :=
    contDiff_whithamM.continuous_iteratedDeriv 2 (by simp)
  have hlt : iteratedDeriv 2 whithamM 0 < -(1 / 6 : ℝ) := by
    rw [iteratedDeriv_two_whithamM_zero]; norm_num
  have hev : ∀ᶠ ξ in nhds (0 : ℝ), iteratedDeriv 2 whithamM ξ < -(1 / 6 : ℝ) :=
    hcont.continuousAt.eventually (gt_mem_nhds hlt)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  refine ⟨δ / 2, half_pos hδ, -(1 / 6 : ℝ), by norm_num, fun ξ hξ ↦ ?_⟩
  apply le_of_lt
  apply hball
  rw [Real.dist_eq, sub_zero, abs_lt]
  exact ⟨by linarith [hξ.1], by linarith [hξ.2]⟩

/-- `deriv whithamM` is globally bounded on `ℝ`. -/
theorem exists_abs_deriv_whithamM_le :
    ∃ C > 0, ∀ ξ : ℝ, |deriv whithamM ξ| ≤ C := by
  obtain ⟨C₁, hC₁, hK'⟩ := exists_abs_deriv_whithamK_le_rpow
  obtain ⟨C₂, hC₂, hKinv⟩ := exists_whithamK_inv_le_rpow
  refine ⟨C₁ * Real.sqrt C₂ / 2, by positivity, fun ξ ↦ ?_⟩
  have hM_cd := contDiff_whithamM
  have hsq : (fun x ↦ whithamM x * whithamM x) = whithamK := funext whithamM_sq
  have hrel : deriv whithamK ξ = 2 * whithamM ξ * deriv whithamM ξ := by
    rw [← hsq]
    have hd := (hM_cd.differentiable (by simp) ξ).hasDerivAt
    convert (hd.mul hd).deriv using 1
    ring
  have hMpos : 0 < whithamM ξ := whithamM_pos ξ
  have hderivM : deriv whithamM ξ = deriv whithamK ξ / (2 * whithamM ξ) := by
    field_simp [ne_of_gt hMpos]
    linarith
  rw [hderivM, abs_div, abs_of_pos (by positivity : 0 < 2 * whithamM ξ)]
  have hpos : 0 < 1 + ξ ^ 2 := by positivity
  have hinvM : (whithamM ξ)⁻¹ ≤ Real.sqrt C₂ * (1 + ξ ^ 2) ^ ((1 : ℝ) / 4) := by
    rw [whithamM_def, ← Real.sqrt_inv]
    have h1 := Real.sqrt_le_sqrt (hKinv ξ)
    rw [Real.sqrt_mul (le_of_lt hC₂)] at h1
    have hsqrt_rpow : Real.sqrt ((1 + ξ ^ 2) ^ ((1 : ℝ) / 2)) = (1 + ξ ^ 2) ^ ((1 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hpos)]
      norm_num
    rw [hsqrt_rpow] at h1
    exact h1
  have hrpow_le : (1 + ξ ^ 2) ^ (-(1 : ℝ)) * (1 + ξ ^ 2) ^ ((1 : ℝ) / 4) ≤ 1 := by
    rw [← Real.rpow_add hpos]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg ξ]) (by norm_num)
  calc |deriv whithamK ξ| / (2 * whithamM ξ)
      = |deriv whithamK ξ| * (whithamM ξ)⁻¹ / 2 := by ring
    _ ≤ (C₁ * (1 + ξ ^ 2) ^ (-(1 : ℝ))) * (Real.sqrt C₂ * (1 + ξ ^ 2) ^ ((1 : ℝ) / 4)) / 2 := by
        gcongr
        exact hK' ξ
    _ = C₁ * Real.sqrt C₂ * ((1 + ξ ^ 2) ^ (-(1 : ℝ)) * (1 + ξ ^ 2) ^ ((1 : ℝ) / 4)) / 2 := by
        ring
    _ ≤ C₁ * Real.sqrt C₂ * 1 / 2 := by gcongr
    _ = C₁ * Real.sqrt C₂ / 2 := by ring

end Papers.arxiv_2011_09543

end
