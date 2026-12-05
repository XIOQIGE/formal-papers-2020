module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Armen Edigarian, "A characterization of holomorphic mappings on a poly-plane", arXiv:2012.10984 (v1)
(2020-12-20), https://arxiv.org/abs/2012.10984. Original paper copyright (c) 2020 Armen Edigarian,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2012_10984.Defs
public import Papers.arxiv_2012_10984.Hyperbolic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Formalized Counterexamples to Statements in `arXiv:2012.10984v1`

Explicit counterexamples on genuine carriers satisfying all standing and local hypotheses of the
compiled source text `main.tex` (`arXiv:2012.10984v1`), recording
four statement discrepancies identified during formalization:

1. `Papers.arxiv_2012_10984.erratum_lemma_182_counterexample`: refutes the linear bound
   $|d_{\mathbb{H}}(a, b) - \frac{1}{2} \log(|b|^2 / (\mathrm{Im}\, a \, \mathrm{Im}\, b))|
   \le |a| / |b|$ for $|a| < |b|$ using $a = \frac{4}{5} + \frac{i}{20}$ and
   $b = 1 + \frac{i}{20}$.
2. `Papers.arxiv_2012_10984.erratum_lemma5_proof_line127_counterexample`: refutes the
   un-real-parted differentiated Schwarz integral identity for $\mathrm{Re}(f'(z))$ using
   $f(w) = iw$, $A = B = R = 1$, $z = 0$.
3. `Papers.arxiv_2012_10984.erratum_lemma5_proof_line128_counterexample`: refutes the
   second-derivative formula for $\mathrm{Re}(f''(z))$ with kernel
   $-4 R e^{i\theta} / (R e^{i\theta} - z)^3$ using $f(w) = w^2$, $R = 1$, $z = 0$.
4. `Papers.arxiv_2012_10984.erratum_corollary_line201_counterexample`: refutes equality in the
   triangle-inequality step for $d_{\mathbb{H}}(f(z), t_j a)$ using $f(u) = u_0 + i$, $w = (1)$,
   $t_k = k + 2$, $a = i$, $z = (1 + i)$, $j = 0$.

## Main declarations

* `Papers.arxiv_2012_10984.erratum_lemma_182_counterexample`
* `Papers.arxiv_2012_10984.erratum_lemma5_proof_line127_counterexample`
* `Papers.arxiv_2012_10984.erratum_lemma5_proof_line128_counterexample`
* `Papers.arxiv_2012_10984.erratum_corollary_line201_counterexample`

## Source correspondence

Corresponds to the compiled text of `main.tex`
(`arXiv:2012.10984v1`), strictly prior to `\end{document}`:

* Lines 127–128 (proof of Lemma 5)
* Lines 182–186 (Lemma 6 on Poincaré distance asymptotics)
* Lines 189–201 (Proof of Corollary 7 on imaginary-part lower bounds)

## Formalization notes

* `main.tex` lines 182–186 (Lemma 6): bounds
  $|d_{\mathbb{H}}(a, b) - \frac{1}{2} \log(|b|^2 / (\mathrm{Im}\, a \, \mathrm{Im}\, b))|$
  by $|a| / |b|$ for all $a, b \in \mathbb{H}$ with $|a| < |b|$, whereas the exact difference
  can be as negative as $\log(1 - |a|/|b|)$, exceeding $|a|/|b|$ in absolute value near the real
  axis as $|a|/|b| \to 1^-$. See `Hyperbolic.lean` for the sharp bounds and linear estimate for
  $|a| \le |b|/2$.
* `main.tex` line 127 (proof of Lemma 5): omits $\mathrm{Re}(\cdot)$ on the right-hand
  side (the integral equals $f'(z)$ rather than $\mathrm{Re}(f'(z))$).
* `main.tex` line 128 (proof of Lemma 5): omits $\mathrm{Re}(\cdot)$ on the right-hand
  side and carries $-4 R e^{i\theta}$ in place of $+4 R e^{i\theta}$.
* `main.tex` line 201 (proof of Corollary 7): writes equality in place of the triangle inequality
  $d_{\mathbb{H}}(f(z), t_j a) \le d_{\mathbb{H}}(f(z), f(t_j w))
  + d_{\mathbb{H}}(f(t_j w), t_j a)$.
-/

public section

open Complex Filter Metric Set Topology UpperHalfPlane
open scoped UpperHalfPlane

namespace Papers.arxiv_2012_10984

/-- Counterexample showing that for `a b : ℍ` with `‖(a : ℂ)‖ < ‖(b : ℂ)‖`, the difference
`|poincareDist a b - (1 / 2 : ℝ) * Real.log (‖(b : ℂ)‖ ^ 2 / (a.im * b.im))|` can strictly
exceed `‖(a : ℂ)‖ / ‖(b : ℂ)‖`. -/
theorem erratum_lemma_182_counterexample :
    ∃ a b : ℍ, ‖(a : ℂ)‖ < ‖(b : ℂ)‖ ∧
      ‖(a : ℂ)‖ / ‖(b : ℂ)‖ <
        |poincareDist a b - (1 / 2 : ℝ) * Real.log (‖(b : ℂ)‖ ^ 2 / (a.im * b.im))| := by
  let a : ℍ := ⟨(4 / 5 : ℂ) + (1 / 20 : ℂ) * Complex.I, by simp⟩
  let b : ℍ := ⟨(1 : ℂ) + (1 / 20 : ℂ) * Complex.I, by simp⟩
  have ha_sq : ‖(a : ℂ)‖ ^ 2 = 257 / 400 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [a, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im]
    norm_num
  have hb_sq : ‖(b : ℂ)‖ ^ 2 = 401 / 400 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [b, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im]
    norm_num
  have hab_norm : ‖(a : ℂ)‖ < ‖(b : ℂ)‖ := by
    nlinarith [norm_nonneg (a : ℂ), norm_nonneg (b : ℂ)]
  have hb_pos : 0 < ‖(b : ℂ)‖ := (norm_nonneg (a : ℂ)).trans_lt hab_norm
  have hdiv_lt_one : ‖(a : ℂ)‖ / ‖(b : ℂ)‖ < 1 := (div_lt_one hb_pos).mpr hab_norm
  have hdist_ab : dist (a : ℂ) (b : ℂ) = 1 / 5 := by
    have hsub : (a : ℂ) - (b : ℂ) = ((-1 / 5 : ℝ) : ℂ) := by
      simp only [a, b]
      push_cast
      ring
    rw [Complex.dist_eq, hsub, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hdist_conj_sq : dist (a : ℂ) (starRingEnd ℂ (b : ℂ)) ^ 2 = 1 / 20 := by
    rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply]
    simp only [a, b, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    norm_num
  have hdist_conj_pos : 0 < dist (a : ℂ) (starRingEnd ℂ (b : ℂ)) := by
    nlinarith [dist_nonneg (x := (a : ℂ)) (y := starRingEnd ℂ (b : ℂ))]
  have hdist_conj_lt : dist (a : ℂ) (starRingEnd ℂ (b : ℂ)) < 1 / 4 := by
    nlinarith [dist_nonneg (x := (a : ℂ)) (y := starRingEnd ℂ (b : ℂ))]
  have hb_gt_one : 1 < ‖(b : ℂ)‖ := by
    nlinarith [norm_nonneg (b : ℂ)]
  let r : ℝ := (dist (a : ℂ) (starRingEnd ℂ (b : ℂ)) + dist (a : ℂ) (b : ℂ)) / (2 * ‖(b : ℂ)‖)
  have hr_pos : 0 < r := by
    dsimp [r]
    positivity
  have hr_lt_third : r < 1 / 3 := by
    have hnum_lt : dist (a : ℂ) (starRingEnd ℂ (b : ℂ)) + dist (a : ℂ) (b : ℂ) < 9 / 20 := by
      linarith
    have hden_gt : (2 : ℝ) < 2 * ‖(b : ℂ)‖ := by linarith
    have hr_bound : r < (9 / 20) / 2 := by
      dsimp [r]
      exact div_lt_div₀ hnum_lt hden_gt.le (by positivity) (by positivity)
    linarith
  have hexp_neg : 1 / 3 < Real.exp (-1) := by
    rw [Real.exp_neg]
    have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    nlinarith [mul_inv_cancel₀ he_pos.ne']
  have hlog_lt : Real.log r < -1 :=
    (Real.log_lt_iff_lt_exp hr_pos).mpr (hr_lt_third.trans hexp_neg)
  have hdiff_eq :
      poincareDist a b - (1 / 2 : ℝ) * Real.log (‖(b : ℂ)‖ ^ 2 / (a.im * b.im)) = Real.log r :=
    poincareDist_sub_half_log_eq a b
  have h_abs : 1 < |poincareDist a b - (1 / 2 : ℝ) * Real.log (‖(b : ℂ)‖ ^ 2 / (a.im * b.im))| := by
    rw [hdiff_eq]
    exact lt_abs.mpr (Or.inr (by linarith))
  exact ⟨a, b, hab_norm, hdiv_lt_one.trans h_abs⟩

/-- Counterexample showing that for an entire function `f` with `(f w).re ≤ A * ‖w‖ + B`, the
real part `(deriv f z).re` need not equal the un-real-parted differentiated Schwarz integral
along the circle of radius `R > ‖(z : ℂ)‖`. -/
theorem erratum_lemma5_proof_line127_counterexample :
    ∃ (f : ℂ → ℂ) (A B R z : ℝ), 0 < A ∧ 0 < B ∧ Differentiable ℂ f ∧
      (∀ w : ℂ, (f w).re ≤ A * ‖w‖ + B) ∧ 0 < R ∧ ‖(z : ℂ)‖ < R ∧
      ((deriv f z).re : ℂ) ≠
        ((2 * Real.pi : ℂ))⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ((f ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re : ℂ) *
              (2 * (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) /
                ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - (z : ℂ)) ^ 2) := by
  let f : ℂ → ℂ := fun w ↦ Complex.I * w
  refine ⟨f, 1, 1, 1, 0, one_pos, one_pos, differentiable_id.const_mul Complex.I, ?_,
    one_pos, by simp, ?_⟩
  · intro w
    have hre : (f w).re ≤ ‖f w‖ := Complex.re_le_norm (f w)
    have hnorm : ‖f w‖ = ‖w‖ := by
      simp [f, Complex.norm_I]
    linarith
  · have hlhs : ((deriv f ((0 : ℝ) : ℂ)).re : ℂ) = 0 := by
      have hd : deriv f 0 = Complex.I := by
        simp [f]
      simp [hd]
    have hint_eq : ∀ θ : ℝ,
        ((f (((1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re : ℂ) *
          (2 * ((1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) /
            (((1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - ((0 : ℝ) : ℂ)) ^ 2) =
          (((-2 * (Real.sin θ * Real.cos θ) : ℝ) : ℂ) +
            ((2 * Real.sin θ ^ 2 : ℝ) : ℂ) * Complex.I) := by
      intro θ
      have hne : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
      have hexp_inv :
          2 * ((1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) /
            (((1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - ((0 : ℝ) : ℂ)) ^ 2 =
            2 * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
        simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_one, one_mul, sub_zero,
          Complex.ofReal_neg, neg_mul, Complex.exp_neg]
        field_simp [hne]
      have hre_f : (f (((1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re = -Real.sin θ := by
        simp [f, Complex.mul_re, Complex.exp_ofReal_mul_I_im]
      have hexp_neg : Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) =
          (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_neg, Real.sin_neg]
        push_cast
        ring
      rw [hre_f, hexp_inv, hexp_neg]
      push_cast
      ring
    have hcont1 : Continuous fun θ : ℝ ↦ (((-2 * (Real.sin θ * Real.cos θ) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        (continuous_const.mul (Real.continuous_sin.mul Real.continuous_cos))
    have hcont2 : Continuous fun θ : ℝ ↦ ((2 * Real.sin θ ^ 2 : ℝ) : ℂ) * Complex.I :=
      (Complex.continuous_ofReal.comp
        (continuous_const.mul (Real.continuous_sin.pow 2))).mul continuous_const
    have hint1 :
        (∫ θ in (0 : ℝ)..(2 * Real.pi), (-2 * (Real.sin θ * Real.cos θ) : ℝ)) = 0 := by
      rw [intervalIntegral.integral_const_mul, integral_sin_mul_cos₁, Real.sin_two_pi,
        Real.sin_zero]
      norm_num
    have hint2 : (∫ θ in (0 : ℝ)..(2 * Real.pi), (2 * Real.sin θ ^ 2 : ℝ)) = 2 * Real.pi := by
      rw [intervalIntegral.integral_const_mul, integral_sin_sq, Real.sin_zero, Real.sin_two_pi]
      ring
    have hrhs :
        ((2 * Real.pi : ℂ))⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ((f (((1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re : ℂ) *
              (2 * ((1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) /
                (((1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - ((0 : ℝ) : ℂ)) ^ 2) =
          Complex.I := by
      simp_rw [hint_eq]
      rw [intervalIntegral.integral_add
        (hcont1.intervalIntegrable 0 (2 * Real.pi))
        (hcont2.intervalIntegrable 0 (2 * Real.pi)),
        intervalIntegral.integral_ofReal,
        intervalIntegral.integral_mul_const,
        intervalIntegral.integral_ofReal,
        hint1, hint2]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      simp only [Complex.ofReal_zero, zero_add]
      push_cast
      field_simp [hpi]
    rw [hlhs, hrhs]
    exact Complex.I_ne_zero.symm

/-- Counterexample showing that for an entire function `f` and `‖z‖ < R`, `(deriv (deriv f) z).re`
need not equal the second-derivative integral with kernel
`-4 * R * exp (θ * I) / (R * exp (θ * I) - z) ^ 3`. -/
theorem erratum_lemma5_proof_line128_counterexample :
    ∃ (f : ℂ → ℂ) (R : ℝ) (z : ℂ), Differentiable ℂ f ∧ 0 < R ∧ ‖z‖ < R ∧
      ((deriv (deriv f) z).re : ℂ) ≠
        ((2 * Real.pi : ℂ))⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ((f ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re : ℂ) *
              (-4 * (R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) /
                ((R : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - z) ^ 3) := by
  let f : ℂ → ℂ := fun w ↦ w ^ 2
  refine ⟨f, 1, 0, differentiable_id.pow 2, one_pos, by simp, ?_⟩
  have hderiv_fun : deriv f = fun w : ℂ ↦ 2 * w := by
    funext w
    simp [f]
  have hlhs : ((deriv (deriv f) 0).re : ℂ) = 2 := by
    rw [hderiv_fun]
    have hd : deriv (fun w : ℂ ↦ 2 * w) 0 = 2 := by
      simp
    simp [hd]
  have hint_eq : ∀ θ : ℝ,
      ((f (((1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re : ℂ) *
        (-4 * ((1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) /
          (((1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - 0) ^ 3) =
        (((-4 * Real.cos (2 * θ) ^ 2 : ℝ) : ℂ) +
          ((4 * (Real.sin (2 * θ) * Real.cos (2 * θ)) : ℝ) : ℂ) * Complex.I) := by
    intro θ
    have hne : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    have hexp_sq :
        (Complex.exp ((θ : ℂ) * Complex.I)) ^ 2 =
          Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_nat_mul]
      push_cast
      ring_nf
    have hre_f :
        (f (((1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re = Real.cos (2 * θ) := by
      simp only [f, Complex.ofReal_one, one_mul, hexp_sq, Complex.exp_ofReal_mul_I_re]
    have hexp_inv :
        -4 * ((1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) /
          (((1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - 0) ^ 3 =
          -4 * Complex.exp (((-(2 * θ) : ℝ) : ℂ) * Complex.I) := by
      have hexp_neg2 :
          Complex.exp (((-(2 * θ) : ℝ) : ℂ) * Complex.I) =
            ((Complex.exp ((θ : ℂ) * Complex.I)) ^ 2)⁻¹ := by
        rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg, hexp_sq]
      rw [hexp_neg2]
      simp only [Complex.ofReal_one, mul_one, one_mul, sub_zero]
      field_simp [hne]
    have hexp_neg2_trig :
        Complex.exp (((-(2 * θ) : ℝ) : ℂ) * Complex.I) =
          (Real.cos (2 * θ) : ℂ) - (Real.sin (2 * θ) : ℂ) * Complex.I := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      push_cast
      ring
    rw [hre_f, hexp_inv, hexp_neg2_trig]
    push_cast
    ring
  have hcont1 : Continuous fun θ : ℝ ↦ ((-4 * Real.cos (2 * θ) ^ 2 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp
      (continuous_const.mul ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2))
  have hcont2 :
      Continuous fun θ : ℝ ↦ ((4 * (Real.sin (2 * θ) * Real.cos (2 * θ)) : ℝ) : ℂ) * Complex.I :=
    (Complex.continuous_ofReal.comp (continuous_const.mul
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))))).mul continuous_const
  have hsin4 : Real.sin (4 * Real.pi) = 0 := by
    simpa using Real.sin_nat_mul_pi 4
  have hint1 :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), (-4 * Real.cos (2 * θ) ^ 2 : ℝ)) = -4 * Real.pi := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun u ↦ Real.cos u ^ 2) two_ne_zero,
      mul_zero, show 2 * (2 * Real.pi) = 4 * Real.pi by ring,
      integral_cos_sq, hsin4, Real.sin_zero]
    ring
  have hint2 :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), (4 * (Real.sin (2 * θ) * Real.cos (2 * θ)) : ℝ)) = 0 := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun u ↦ Real.sin u * Real.cos u) two_ne_zero,
      mul_zero, show 2 * (2 * Real.pi) = 4 * Real.pi by ring,
      integral_sin_mul_cos₁, hsin4, Real.sin_zero]
    norm_num
  have hrhs :
      ((2 * Real.pi : ℂ))⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((f (((1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))).re : ℂ) *
            (-4 * ((1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) /
              (((1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) - 0) ^ 3) =
        -2 := by
    simp_rw [hint_eq]
    rw [intervalIntegral.integral_add
      (hcont1.intervalIntegrable 0 (2 * Real.pi))
      (hcont2.intervalIntegrable 0 (2 * Real.pi)),
      intervalIntegral.integral_ofReal,
      intervalIntegral.integral_mul_const,
      intervalIntegral.integral_ofReal,
      hint1, hint2]
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero]
    push_cast
    field_simp [hpi]
    ring
  rw [hlhs, hrhs]
  norm_num

/-- Counterexample showing that under the hypotheses of the radial-limit imaginary-part bound on
`polySet 1`, the triangle inequality for `poincareDist` need not hold with equality. -/
theorem erratum_corollary_line201_counterexample :
    ∃ (f : (Fin 1 → ℂ) → ℂ) (w : Fin 1 → ℝ) (t : ℕ → ℝ) (a : ℂ) (z : Fin 1 → ℂ) (j : ℕ)
      (hmaps : MapsTo f (polySet 1) upperHalfPlaneSet)
      (hw : ∀ k : Fin 1, 0 < w k)
      (htj : 0 < t j)
      (ha : a ∈ upperHalfPlaneSet)
      (hz : z ∈ polySet 1),
      DifferentiableOn ℂ f (polySet 1) ∧
      Tendsto t atTop atTop ∧
      Tendsto (fun k ↦ (t k : ℂ)⁻¹ * f (t k • fun m ↦ (w m : ℂ) * Complex.I)) atTop (𝓝 a) ∧
      (∀ k : Fin 1, (z k).im = w k) ∧
      poincareDist ⟨f z, hmaps hz⟩
          ⟨(t j : ℂ) * a, (Complex.im_ofReal_mul (t j) a).symm ▸ mul_pos htj ha⟩ ≠
        poincareDist ⟨f z, hmaps hz⟩
            ⟨f (t j • fun k ↦ (w k : ℂ) * Complex.I),
              hmaps (mem_polySet_iff.mpr fun k ↦ by
                simpa [Complex.real_smul, Complex.im_ofReal_mul] using mul_pos htj (hw k))⟩ +
          poincareDist
            ⟨f (t j • fun k ↦ (w k : ℂ) * Complex.I),
              hmaps (mem_polySet_iff.mpr fun k ↦ by
                simpa [Complex.real_smul, Complex.im_ofReal_mul] using mul_pos htj (hw k))⟩
            ⟨(t j : ℂ) * a, (Complex.im_ofReal_mul (t j) a).symm ▸ mul_pos htj ha⟩ := by
  let f : (Fin 1 → ℂ) → ℂ := fun u ↦ u 0 + Complex.I
  let w : Fin 1 → ℝ := fun _ ↦ 1
  let t : ℕ → ℝ := fun k ↦ (k : ℝ) + 2
  let a : ℂ := Complex.I
  let z : Fin 1 → ℂ := fun _ ↦ 1 + Complex.I
  let j : ℕ := 0
  have hmaps : MapsTo f (polySet 1) upperHalfPlaneSet := by
    intro u hu
    have hu0 : 0 < (u 0).im := mem_polySet_iff.mp hu 0
    change 0 < (u 0 + Complex.I).im
    simp only [Complex.add_im, Complex.I_im]
    linarith
  have hw : ∀ k : Fin 1, 0 < w k := fun _ ↦ one_pos
  have htj : 0 < t j := by
    dsimp [t, j]
    norm_num
  have ha : a ∈ upperHalfPlaneSet := by
    change 0 < a.im
    simp [a]
  have hz : z ∈ polySet 1 := mem_polySet_iff.mpr fun _ ↦ by
    simp [z]
  have hf : DifferentiableOn ℂ f (polySet 1) :=
    ((differentiable_apply 0).add (differentiable_const Complex.I)).differentiableOn
  have ht : Tendsto t atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hlim :
      Tendsto (fun k ↦ (t k : ℂ)⁻¹ * f (t k • fun m ↦ (w m : ℂ) * Complex.I)) atTop (𝓝 a) := by
    have hinv_real : Tendsto (fun k : ℕ ↦ (t k)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp ht
    have hinv_complex : Tendsto (fun k : ℕ ↦ ((t k : ℂ)⁻¹)) atTop (𝓝 (0 : ℂ)) := by
      have h0 : ((0 : ℝ) : ℂ) = 0 := Complex.ofReal_zero
      rw [← h0]
      exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hinv_real).congr
        fun k ↦ Complex.ofReal_inv (t k)
    have hlim' : Tendsto (fun k : ℕ ↦ (1 + (t k : ℂ)⁻¹) * Complex.I) atTop (𝓝 a) := by
      have h1 : (1 + (0 : ℂ)) * Complex.I = a := by simp [a]
      rw [← h1]
      exact (tendsto_const_nhds.add hinv_complex).mul_const Complex.I
    refine hlim'.congr fun k ↦ ?_
    have htk : (t k : ℂ) ≠ 0 := by
      have hpos : (0 : ℝ) < t k := by
        dsimp [t]
        positivity
      exact Complex.ofReal_ne_zero.mpr hpos.ne'
    simp only [f, w, Pi.smul_apply, Complex.real_smul, Complex.ofReal_one, one_mul]
    field_simp [htk]
  have hzim : ∀ k : Fin 1, (z k).im = w k := fun _ ↦ by
    simp [z, w]
  refine ⟨f, w, t, a, z, j, hmaps, hw, htj, ha, hz, hf, ht, hlim, hzim, ?_⟩
  let p : ℍ := ⟨f z, hmaps hz⟩
  let q : ℍ := ⟨(t j : ℂ) * a, (Complex.im_ofReal_mul (t j) a).symm ▸ mul_pos htj ha⟩
  let r : ℍ :=
    ⟨f (t j • fun k ↦ (w k : ℂ) * Complex.I),
      hmaps (mem_polySet_iff.mpr fun k ↦ by
        simpa [Complex.real_smul, Complex.im_ofReal_mul] using mul_pos htj (hw k))⟩
  have hp_coe : (p : ℂ) = 1 + 2 * Complex.I := by
    simp [p, f, z]
    ring
  have hq_coe : (q : ℂ) = 2 * Complex.I := by
    simp [q, t, j, a]
  have hr_coe : (r : ℂ) = 3 * Complex.I := by
    simp [r, f, t, j, w, Complex.real_smul]
    ring
  have hp_im : p.im = 2 := by
    rw [← UpperHalfPlane.coe_im, hp_coe]
    simp
  have hq_im : q.im = 2 := by
    rw [← UpperHalfPlane.coe_im, hq_coe]
    simp
  have hr_im : r.im = 3 := by
    rw [← UpperHalfPlane.coe_im, hr_coe]
    simp
  have hdist_pq_sq : dist (p : ℂ) (q : ℂ) ^ 2 = 1 := by
    rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply, hp_coe, hq_coe]
    norm_num
  have hdist_pr_sq : dist (p : ℂ) (r : ℂ) ^ 2 = 2 := by
    rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply, hp_coe, hr_coe]
    norm_num
  have hcosh_pq : Real.cosh (dist p q) = 9 / 8 := by
    rw [UpperHalfPlane.cosh_dist, hdist_pq_sq, hp_im, hq_im]
    norm_num
  have hcosh_pr : Real.cosh (dist p r) = 7 / 6 := by
    rw [UpperHalfPlane.cosh_dist, hdist_pr_sq, hp_im, hr_im]
    norm_num
  have hcosh_lt : Real.cosh (dist p q) < Real.cosh (dist p r) := by
    rw [hcosh_pq, hcosh_pr]
    norm_num
  have hdist_lt : dist p q < dist p r := by
    have habs := Real.cosh_lt_cosh.mp hcosh_lt
    rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg] at habs
  have hpoinc_lt : poincareDist p q < poincareDist p r := by
    rw [poincareDist_def, poincareDist_def]
    linarith
  have hne : poincareDist p q ≠ poincareDist p r + poincareDist r q := by
    linarith [poincareDist_nonneg r q]
  exact hne

end Papers.arxiv_2012_10984
