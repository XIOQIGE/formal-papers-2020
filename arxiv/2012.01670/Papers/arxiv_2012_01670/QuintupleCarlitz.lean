module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhi-Guo Liu, "Kronecker theta function and
   a decomposition theorem for theta functions I", arXiv:2012.01670,
   https://arxiv.org/abs/2012.01670v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Papers.arxiv_2012_01670.HalfPeriodIdentities
public import Papers.arxiv_2012_01670.LogDerivTheta

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum.LegendreSymbol
import Papers.arxiv_2012_01670.SpecialThetaEta
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Kiepert's Quintuple Product, Carlitz's Identity, and Glaisher--Ramanujan Identities

This module formalizes in Lean under standard Lean axioms Sections 6.1 and 6.3 of Zhi-Guo Liu,
*Kronecker theta function and a decomposition theorem for theta functions I* (`arXiv:2012.01670v1`).

## Main declarations

- `Papers.arxiv_2012_01670.half_period_quotient_logDeriv_decomposition`,
  `Papers.arxiv_2012_01670.half_period_sub_neg_eq`: logarithmic-derivative decomposition and
  odd-part identity $f(z) - f(-z) = (f'(0)/\theta_1'(0 \mid \tau))\,\theta_1(2z \mid \tau)$ for
  entire functions satisfying $f(z) = f(z+\pi) = q^2 e^{8iz} f(z+\pi\tau)$.
- `Papers.arxiv_2012_01670.theta4_pi_mul_tau_div_two_three_mul`,
  `Papers.arxiv_2012_01670.theta4_three_mul_quintuple_sum`,
  `Papers.arxiv_2012_01670.theta4_three_mul_quintuple_sum_source_erratum`,
  `Papers.arxiv_2012_01670.kiepert_quintuple_product_mul`,
  `Papers.arxiv_2012_01670.kiepert_quintuple_product`: Euler product evaluation of
  $\theta_4(\pi\tau/2 \mid 3\tau)$, the repaired $\theta_4$ quintuple bilateral sum identity
  (together with a counterexample at $\tau = i, z = 0$ refuting the source's minus sign), and
  Kiepert's quintuple product identity.
- `Papers.arxiv_2012_01670.legendreSym_three_eq_jacobiSym`,
  `Papers.arxiv_2012_01670.theta1_cube_div_theta1_three_mul_decomposition`,
  `Papers.arxiv_2012_01670.logDeriv_theta1_pi_div_three_eq_sin_sub_tsum`,
  `Papers.arxiv_2012_01670.carlitz_lambert_theta1_three`,
  `Papers.arxiv_2012_01670.carlitz_eta_quotient`: Carlitz's theta-Lambert series identity and
  its $z \to 0$ Dedekind $\eta$-quotient specialization.
- `Papers.arxiv_2012_01670.glaisherEisenstein`,
  `Papers.arxiv_2012_01670.glaisherEisenstein_def`,
  `Papers.arxiv_2012_01670.logDeriv_theta1_pi_div_three_eq_glaisherEisenstein`,
  `Papers.arxiv_2012_01670.theta1_cube_div_theta1_three_mul_eq_glaisherEisenstein`,
  `Papers.arxiv_2012_01670.theta1_add_pi_div_three_cube_div_theta1_three_mul`,
  `Papers.arxiv_2012_01670.theta1_sub_pi_div_three_cube_div_theta1_three_mul`,
  `Papers.arxiv_2012_01670.theta1_cube_cubic_sum_eq_glaisherEisenstein_mul_theta1`: the
  Glaisher--Ramanujan Eisenstein series $a(\tau)$ and cubic theta identity.

## Source correspondence

- `main.tex`, Sections 6.1 and 6.3:
  - Theorem (, , ,
    , lines 696--726): `half_period_quotient_logDeriv_decomposition`,
    `half_period_sub_neg_eq`.
  - Lines 727--741: `theta4_pi_mul_tau_div_two_three_mul`,
    `theta4_three_mul_quintuple_sum`, `theta4_three_mul_quintuple_sum_source_erratum`,
    `kiepert_quintuple_product_mul`, `kiepert_quintuple_product`.
  - Theorem (, , ,
    lines 903--915): `legendreSym_three_eq_jacobiSym`,
    `theta1_cube_div_theta1_three_mul_decomposition`,
    `logDeriv_theta1_pi_div_three_eq_sin_sub_tsum`, `carlitz_lambert_theta1_three`.
  - Equations (--, lines 916--953):
    `carlitz_eta_quotient`, `glaisherEisenstein`, `glaisherEisenstein_def`,
    `logDeriv_theta1_pi_div_three_eq_glaisherEisenstein`,
    `theta1_cube_div_theta1_three_mul_eq_glaisherEisenstein`,
    `theta1_add_pi_div_three_cube_div_theta1_three_mul`,
    `theta1_sub_pi_div_three_cube_div_theta1_three_mul`,
    `theta1_cube_cubic_sum_eq_glaisherEisenstein_mul_theta1`.

## Formalization Notes

- In Section 6.1 (line 734 of `arXiv:2012.01670v1`), the displayed identity prints a minus sign
  $e^{iz}\theta_4(3z + \pi\tau/2 \mid 3\tau) - e^{-iz}\theta_4(3z - \pi\tau/2 \mid 3\tau)$ instead
  of a plus sign. The repaired identity with $+$ is proved in `theta4_three_mul_quintuple_sum`,
  and the printed $-$ equation is refuted at $\tau = i, z = 0$ by
  `theta4_three_mul_quintuple_sum_source_erratum`.
-/

public section

namespace Papers.arxiv_2012_01670

open scoped Topology

/-! ### 1. Half-Period Difference Theorem and Kiepert's Quintuple Product Identity -/

private lemma theta1_two_mul_add_pi_self (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta1 (2 * z) τ = theta1 (2 * (z + Real.pi)) τ := by
  rw [show 2 * (z + Real.pi) =
      2 * z + ((2 : ℤ) : ℂ) * Real.pi + ((0 : ℤ) : ℂ) * Real.pi * τ by push_cast; ring,
    theta1_add_int_mul_pi_add_int_mul_pi_tau (2 * z) hτ 2 0]
  norm_num

private lemma theta1_two_mul_add_pi_mul_tau_self (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    theta1 (2 * z) τ =
      qParam τ ^ 2 * Complex.exp (8 * Complex.I * z) * theta1 (2 * (z + Real.pi * τ)) τ := by
  rw [show 2 * (z + Real.pi * τ) =
      2 * z + ((0 : ℤ) : ℂ) * Real.pi + ((2 : ℤ) : ℂ) * Real.pi * τ by push_cast; ring,
    theta1_add_int_mul_pi_add_int_mul_pi_tau (2 * z) hτ 0 2]
  have h1 : (-1 : ℂ) ^ ((0 : ℤ) + 2) = 1 := by norm_num
  have hq : qParam τ ^ 2 * qPow τ (-((2 : ℤ) : ℂ) ^ 2 / 2) = 1 := by
    rw [← qPow_natCast, ← qPow_add, show ((2 : ℕ) : ℂ) + -((2 : ℤ) : ℂ) ^ 2 / 2 = 0 by norm_num,
      qPow_zero]
  have he : Complex.exp (8 * Complex.I * z) *
      Complex.exp (-2 * ((2 : ℤ) : ℂ) * Complex.I * (2 * z)) = 1 := by
    rw [← Complex.exp_add,
      show 8 * Complex.I * z + -2 * ((2 : ℤ) : ℂ) * Complex.I * (2 * z) = 0 by push_cast; ring,
      Complex.exp_zero]
  rw [h1, one_mul]
  linear_combination
    -theta1 (2 * z) τ * (Complex.exp (8 * Complex.I * z) *
      Complex.exp (-2 * ((2 : ℤ) : ℂ) * Complex.I * (2 * z)) * hq + he)

private lemma theta_all_ne_zero_of_theta1_two_mul_ne_zero {z τ : ℂ} (hτ : 0 < τ.im)
    (hz : theta1 (2 * z) τ ≠ 0) :
    theta1 z τ ≠ 0 ∧ theta2 z τ ≠ 0 ∧ theta3 z τ ≠ 0 ∧ theta4 z τ ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h0
    rw [theta1_eq_zero_iff z hτ, mem_periodLattice_iff] at h0
    obtain ⟨m, n, hmn⟩ := h0
    apply hz
    rw [theta1_eq_zero_iff _ hτ, mem_periodLattice_iff]
    exact ⟨2 * m, 2 * n, by push_cast; linear_combination 2 * hmn⟩
  · intro h0
    rw [theta2_eq_zero_iff z hτ, mem_periodLattice_iff] at h0
    obtain ⟨m, n, hmn⟩ := h0
    apply hz
    rw [theta1_eq_zero_iff _ hτ, mem_periodLattice_iff]
    exact ⟨2 * m - 1, 2 * n, by push_cast; linear_combination 2 * hmn⟩
  · intro h0
    rw [theta3_eq_zero_iff z hτ, mem_periodLattice_iff] at h0
    obtain ⟨m, n, hmn⟩ := h0
    apply hz
    rw [theta1_eq_zero_iff _ hτ, mem_periodLattice_iff]
    exact ⟨2 * m - 1, 2 * n - 1, by push_cast; linear_combination 2 * hmn⟩
  · intro h0
    rw [theta4_eq_zero_iff z hτ, mem_periodLattice_iff] at h0
    obtain ⟨m, n, hmn⟩ := h0
    apply hz
    rw [theta1_eq_zero_iff _ hτ, mem_periodLattice_iff]
    exact ⟨2 * m, 2 * n - 1, by push_cast; linear_combination 2 * hmn⟩

/-- Logarithmic-derivative decomposition for an entire function $f$ satisfying
$f(z) = f(z + \pi) = q^2 e^{8iz} f(z + \pi\tau)$ when $\mathrm{Im}\,\tau > 0$: there exists a
constant $c \in \mathbb{C}$ such that whenever $\theta_1(2z \mid \tau) \neq 0$,
$$\frac{f(z)}{\theta_1(2z \mid \tau)} = c
  + \frac{f(0)\,\theta_1'(z \mid \tau)}{2\,\theta_1'(0 \mid \tau)\,\theta_1(z \mid \tau)}
  - \frac{f(\pi/2)\,\theta_2'(z \mid \tau)}{2\,\theta_1'(0 \mid \tau)\,\theta_2(z \mid \tau)}
  + \frac{q^{1/2} f((\pi+\pi\tau)/2)\,\theta_3'(z \mid \tau)}
         {2\,\theta_1'(0 \mid \tau)\,\theta_3(z \mid \tau)}
  - \frac{q^{1/2} f(\pi\tau/2)\,\theta_4'(z \mid \tau)}
         {2\,\theta_1'(0 \mid \tau)\,\theta_4(z \mid \tau)}.$$ -/
theorem half_period_quotient_logDeriv_decomposition {f : ℂ → ℂ} {τ : ℂ} (hτ : 0 < τ.im)
    (hf : Differentiable ℂ f)
    (hpi : ∀ w : ℂ, f w = f (w + Real.pi))
    (htau : ∀ w : ℂ, f w =
      qParam τ ^ 2 * Complex.exp (8 * Complex.I * w) * f (w + Real.pi * τ)) :
    ∃ c : ℂ, ∀ z : ℂ, theta1 (2 * z) τ ≠ 0 →
      f z / theta1 (2 * z) τ = c +
        f 0 * (deriv (fun w ↦ theta1 w τ) z / theta1 z τ) /
          (2 * deriv (fun w ↦ theta1 w τ) 0) -
        f (Real.pi / 2) * (deriv (fun w ↦ theta2 w τ) z / theta2 z τ) /
          (2 * deriv (fun w ↦ theta1 w τ) 0) +
        qPow τ (1 / 2) * f ((Real.pi + Real.pi * τ) / 2) *
          (deriv (fun w ↦ theta3 w τ) z / theta3 z τ) /
          (2 * deriv (fun w ↦ theta1 w τ) 0) -
        qPow τ (1 / 2) * f (Real.pi * τ / 2) *
          (deriv (fun w ↦ theta4 w τ) z / theta4 z τ) /
          (2 * deriv (fun w ↦ theta1 w τ) 0) := by
  have hG : Differentiable ℂ (fun w ↦ theta1 (2 * w) τ) :=
    (differentiable_theta1 hτ).comp ((differentiable_const (2 : ℂ)).mul differentiable_id)
  have hc₂ : ∀ w : ℂ, qParam τ ^ 2 * Complex.exp (8 * Complex.I * w) ≠ 0 := fun w ↦
    mul_ne_zero (pow_ne_zero 2 (qParam_ne_zero τ)) (Complex.exp_ne_zero _)
  obtain ⟨⟨c₀, hdec⟩, _⟩ := elliptic_quotient_decomposition (F := f)
    (G := fun w ↦ theta1 (2 * w) τ) (a := halfPeriodZeros τ) hτ hf hG one_ne_zero hc₂
    (fun w ↦ by simpa using hpi w) htau
    (fun w ↦ by simpa using theta1_two_mul_add_pi_self w hτ)
    (fun w ↦ theta1_two_mul_add_pi_mul_tau_self w hτ)
    (theta1_two_mul_simple_zeros hτ) (isCompleteModPeriodZeroFamily_theta1_two_mul hτ)
  have hd0 : deriv (fun w ↦ theta1 w τ) 0 ≠ 0 := deriv_theta1_zero_ne_zero hτ
  have hq_eq : qPow τ (-1 / 2) = (qPow τ (1 / 2))⁻¹ := by rw [← qPow_neg]; congr 1; ring
  have hq2 : qPow τ (1 / 2) ≠ 0 := qPow_ne_zero _ _
  let c : ℂ := c₀ + Complex.I * qPow τ (1 / 2) *
    (f ((Real.pi + Real.pi * τ) / 2) - f (Real.pi * τ / 2)) /
    (2 * deriv (fun w ↦ theta1 w τ) 0)
  refine ⟨c, fun z hz ↦ ?_⟩
  obtain ⟨_, _, h3z, h4z⟩ := theta_all_ne_zero_of_theta1_two_mul_ne_zero hτ hz
  have h := hdec z hz
  rw [Fin.sum_univ_four, halfPeriodZeros_zero, halfPeriodZeros_one, halfPeriodZeros_two,
    halfPeriodZeros_three, deriv_theta1_two_mul_zero hτ, deriv_theta1_two_mul_pi_div_two hτ,
    deriv_theta1_two_mul_pi_add_pi_mul_tau_div_two hτ,
    deriv_theta1_two_mul_pi_mul_tau_div_two hτ, sub_zero,
    deriv_theta1_div_sub_pi_div_two z hτ,
    deriv_theta1_div_sub_pi_add_pi_mul_tau_div_two hτ h3z,
    deriv_theta1_div_sub_pi_mul_tau_div_two hτ h4z, hq_eq] at h
  rw [h]
  dsimp only [c]
  generalize f ((Real.pi + Real.pi * τ) / 2) = f3
  generalize f (Real.pi * τ / 2) = f4
  generalize f (Real.pi / 2) = f2
  field_simp [hd0, hq2]
  ring

private lemma tendsto_div_id_nhdsNE_zero {g : ℂ → ℂ} {g' : ℂ} (hg0 : g 0 = 0)
    (hg : HasDerivAt g g' 0) :
    Filter.Tendsto (fun w : ℂ ↦ g w / w) (𝓝[≠] 0) (𝓝 g') := by
  have hsl := hasDerivAt_iff_tendsto_slope_zero.mp hg
  refine hsl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w _hw
  simp only [smul_eq_mul, zero_add, hg0, sub_zero, div_eq_mul_inv, mul_comm]

/-- For an entire function $f$ satisfying $f(z) = f(z + \pi) = q^2 e^{8iz} f(z + \pi\tau)$ and
$\mathrm{Im}\,\tau > 0$,
$$f(z) - f(-z) = \frac{f'(0)}{\theta_1'(0 \mid \tau)}\,\theta_1(2z \mid \tau)$$
for all $z \in \mathbb{C}$. -/
theorem half_period_sub_neg_eq {f : ℂ → ℂ} {τ : ℂ} (hτ : 0 < τ.im)
    (hf : Differentiable ℂ f)
    (hpi : ∀ w : ℂ, f w = f (w + Real.pi))
    (htau : ∀ w : ℂ, f w =
      qParam τ ^ 2 * Complex.exp (8 * Complex.I * w) * f (w + Real.pi * τ))
    (z : ℂ) :
    f z - f (-z) = deriv f 0 / deriv (fun w ↦ theta1 w τ) 0 * theta1 (2 * z) τ := by
  obtain ⟨c, hc⟩ := half_period_quotient_logDeriv_decomposition hτ hf hpi htau
  have hdiff_ne : ∀ w : ℂ, theta1 (2 * w) τ ≠ 0 →
      (f w - f (-w)) / theta1 (2 * w) τ = 2 * c := by
    intro w hw
    have hnw : theta1 (2 * (-w)) τ ≠ 0 := by
      rw [mul_neg, theta1_neg]
      exact neg_ne_zero.mpr hw
    have hp := hc w hw
    have hm := hc (-w) hnw
    rw [mul_neg, theta1_neg, deriv_theta1_div_neg, deriv_theta2_div_neg,
      deriv_theta3_div_neg, deriv_theta4_div_neg] at hm
    have hneg : -(f (-w) / theta1 (2 * w) τ) = f (-w) / -theta1 (2 * w) τ := by ring
    rw [← hneg] at hm
    linear_combination hp + hm
  have hc_val : 2 * c = deriv f 0 / deriv (fun w ↦ theta1 w τ) 0 := by
    have hd0 : deriv (fun w ↦ theta1 w τ) 0 ≠ 0 := deriv_theta1_zero_ne_zero hτ
    have hd_num : HasDerivAt (fun w : ℂ ↦ f w - f (-w)) (2 * deriv f 0) 0 := by
      have h1 : HasDerivAt f (deriv f 0) 0 := (hf 0).hasDerivAt
      have h2 : HasDerivAt (fun w : ℂ ↦ f (-w)) (-deriv f 0) 0 := by
        simpa only [Function.comp_def, neg_zero, mul_neg, mul_one] using
          ((hf (-0)).hasDerivAt).comp 0 (hasDerivAt_neg (0 : ℂ))
      simpa only [sub_neg_eq_add, two_mul] using h1.fun_sub h2
    have hd_den : HasDerivAt (fun w : ℂ ↦ theta1 (2 * w) τ)
        (2 * deriv (fun w ↦ theta1 w τ) 0) 0 := by
      have h := ((differentiable_theta1 hτ (2 * 0)).hasDerivAt).comp 0
        ((hasDerivAt_id (0 : ℂ)).const_mul 2)
      simpa only [Function.comp_def, mul_zero, mul_one, mul_comm _ (2 : ℂ)] using h
    have ht_num := tendsto_div_id_nhdsNE_zero (by simp : f 0 - f (-0) = 0) hd_num
    have ht_den := tendsto_div_id_nhdsNE_zero (by simp : theta1 (2 * 0) τ = 0) hd_den
    have ht_quot := ht_num.div ht_den (mul_ne_zero two_ne_zero hd0)
    have hval : 2 * deriv f 0 / (2 * deriv (fun w ↦ theta1 w τ) 0) =
        deriv f 0 / deriv (fun w ↦ theta1 w τ) 0 := by
      field_simp [hd0]
    rw [hval] at ht_quot
    have hev : (fun w : ℂ ↦ ((f w - f (-w)) / w) / (theta1 (2 * w) τ / w)) =ᶠ[𝓝[≠] 0]
        fun _ ↦ 2 * c := by
      filter_upwards [self_mem_nhdsWithin,
        ht_den.eventually_ne (mul_ne_zero two_ne_zero hd0)] with w hw_ne hden_ne
      have hw_theta : theta1 (2 * w) τ ≠ 0 := fun h0 ↦ by
        rw [h0, zero_div] at hden_ne
        exact hden_ne rfl
      rw [div_div_div_cancel_right₀ hw_ne, hdiff_ne w hw_theta]
    exact (tendsto_nhds_unique ht_quot (tendsto_const_nhds.congr' hev.symm)).symm
  let h : ℂ → ℂ := fun w ↦
    f w - f (-w) - deriv f 0 / deriv (fun u ↦ theta1 u τ) 0 * theta1 (2 * w) τ
  have hh_diff : Differentiable ℂ h :=
    (hf.sub (hf.comp differentiable_neg)).sub
      ((differentiable_const _).mul
        ((differentiable_theta1 hτ).comp ((differentiable_const (2 : ℂ)).mul differentiable_id)))
  have hw0 : theta1 (2 * ((Real.pi : ℂ) / 4)) τ ≠ 0 := by
    rw [show 2 * ((Real.pi : ℂ) / 4) = 0 + Real.pi / 2 by ring, theta1_add_pi_div_two_all]
    exact theta2_zero_ne_zero hτ
  have hcont : Continuous fun w : ℂ ↦ theta1 (2 * w) τ :=
    ((differentiable_theta1 hτ).comp
      ((differentiable_const (2 : ℂ)).mul differentiable_id)).continuous
  have hev_h : h =ᶠ[𝓝 ((Real.pi : ℂ) / 4)] 0 := by
    filter_upwards [hcont.continuousAt.eventually_ne hw0] with w hw
    have hq := hdiff_ne w hw
    rw [hc_val, div_eq_iff hw] at hq
    dsimp only [h]
    exact sub_eq_zero.mpr hq
  have han : AnalyticOnNhd ℂ h Set.univ := fun w _ ↦ hh_diff.analyticAt w
  have hzero := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ ((Real.pi : ℂ) / 4)) hev_h (Set.mem_univ z)
  dsimp only [h] at hzero
  exact sub_eq_zero.mp hzero

private lemma im_three_mul {τ : ℂ} (hτ : 0 < τ.im) : 0 < (3 * τ).im := by
  simpa using mul_pos (by norm_num : (0 : ℝ) < 3) hτ

/-- Special-value Euler product evaluation of $\theta_4(\pi\tau/2 \mid 3\tau)$: for
$\mathrm{Im}\,\tau > 0$,
$$\theta_4\!\left(\frac{\pi\tau}{2} \,\middle|\, 3\tau\right)
  = \prod_{n=0}^\infty (1 - q^{n+1}).$$ -/
theorem theta4_pi_mul_tau_div_two_three_mul {τ : ℂ} (hτ : 0 < τ.im) :
    theta4 (Real.pi * τ / 2) (3 * τ) = ∏' n : ℕ, (1 - qParam τ ^ (n + 1)) := by
  have h3τ := im_three_mul hτ
  have hq : ‖qParam τ‖ < 1 := norm_qParam_lt_one hτ
  have hm : Multipliable fun m : ℕ ↦ 1 - qParam τ ^ (m + 1) := by
    simpa using TauCeti.multipliable_one_sub_pow_mul hq 1
  have hgrp := (hm.hasProd.prod_fin_mul_add_nat 3).tprod_eq
  rw [theta4_eq_tprod (Real.pi * τ / 2) h3τ, ← hgrp]
  refine tprod_congr fun n ↦ ?_
  have hq3 : qParam (3 * τ) ^ (n + 1) = qParam τ ^ (n * 3 + 2 + 1) := by
    rw [← qPow_natCast, qPow_mul_tau,
      show 3 * ((n + 1 : ℕ) : ℂ) = ((n * 3 + 2 + 1 : ℕ) : ℂ) by push_cast; ring, qPow_natCast]
  have hp1 : qPow (3 * τ) ((n : ℂ) + 1 / 2) * Complex.exp (2 * Complex.I * (Real.pi * τ / 2)) =
      qParam τ ^ (n * 3 + 1 + 1) := by
    rw [qPow_mul_tau, show Complex.exp (2 * Complex.I * (Real.pi * τ / 2)) = qPow τ (1 / 2) by
        rw [qPow_def]; congr 1; ring,
      ← qPow_add,
      show 3 * ((n : ℂ) + 1 / 2) + 1 / 2 = ((n * 3 + 1 + 1 : ℕ) : ℂ) by push_cast; ring,
      qPow_natCast]
  have hp2 : qPow (3 * τ) ((n : ℂ) + 1 / 2) * Complex.exp (-2 * Complex.I * (Real.pi * τ / 2)) =
      qParam τ ^ (n * 3 + 0 + 1) := by
    rw [qPow_mul_tau, show Complex.exp (-2 * Complex.I * (Real.pi * τ / 2)) = qPow τ (-1 / 2) by
        rw [qPow_def]; congr 1; ring,
      ← qPow_add,
      show 3 * ((n : ℂ) + 1 / 2) + -1 / 2 = ((n * 3 + 0 + 1 : ℕ) : ℂ) by push_cast; ring,
      qPow_natCast]
  rw [hq3, hp1, hp2, Fin.prod_univ_three]
  change (1 - qParam τ ^ (n * 3 + 2 + 1)) * (1 - qParam τ ^ (n * 3 + 1 + 1)) *
      (1 - qParam τ ^ (n * 3 + 0 + 1)) =
    (1 - qParam τ ^ (n * 3 + 0 + 1)) * (1 - qParam τ ^ (n * 3 + 1 + 1)) *
      (1 - qParam τ ^ (n * 3 + 2 + 1))
  ring

private lemma jacobiTheta₂_term_theta4 (k : ℤ) (w τ' : ℂ) :
    jacobiTheta₂_term k (w / Real.pi + 1 / 2) τ' =
      (-1 : ℂ) ^ k * qPow τ' ((k : ℂ) ^ 2 / 2) * Complex.exp (2 * (k : ℂ) * Complex.I * w) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hcancel : (Real.pi : ℂ) * (w / Real.pi) = w := mul_div_cancel₀ w hpi
  rw [jacobiTheta₂_term, qPow_def]
  have harg : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (w / Real.pi + 1 / 2) +
      Real.pi * Complex.I * (k : ℂ) ^ 2 * τ' =
      (k : ℂ) * (Real.pi * Complex.I) +
        (2 * Real.pi * Complex.I * ((k : ℂ) ^ 2 / 2) * τ' + 2 * (k : ℂ) * Complex.I * w) := by
    linear_combination (2 * Complex.I * (k : ℂ)) * hcancel
  have hsign : Complex.exp ((k : ℂ) * (Real.pi * Complex.I)) = (-1 : ℂ) ^ k := by
    rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]
  rw [harg, Complex.exp_add, Complex.exp_add, hsign]; ring

/-- Repaired $\theta_4$ quintuple bilateral sum identity: for $\mathrm{Im}\,\tau > 0$ and
$z \in \mathbb{C}$,
$$e^{iz}\theta_4\!\left(3z + \frac{\pi\tau}{2} \,\middle|\, 3\tau\right)
  + e^{-iz}\theta_4\!\left(3z - \frac{\pi\tau}{2} \,\middle|\, 3\tau\right)
  = 2 \sum_{n = -\infty}^\infty (-1)^n q^{n(3n+1)/2} \cos((6n+1)z).$$ -/
theorem theta4_three_mul_quintuple_sum (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    Complex.exp (Complex.I * z) * theta4 (3 * z + Real.pi * τ / 2) (3 * τ) +
        Complex.exp (-Complex.I * z) * theta4 (3 * z - Real.pi * τ / 2) (3 * τ) =
      2 * ∑' n : ℤ, (-1 : ℂ) ^ n * qPow τ ((n : ℂ) * (3 * (n : ℂ) + 1) / 2) *
        Complex.cos ((6 * (n : ℂ) + 1) * z) := by
  have h3τ := im_three_mul hτ
  have hs1 : Summable fun k : ℤ ↦
      jacobiTheta₂_term k ((3 * z + Real.pi * τ / 2) / Real.pi + 1 / 2) (3 * τ) :=
    (summable_jacobiTheta₂_term_iff _ _).mpr h3τ
  have hs2 : Summable fun k : ℤ ↦
      jacobiTheta₂_term k ((3 * z - Real.pi * τ / 2) / Real.pi + 1 / 2) (3 * τ) :=
    (summable_jacobiTheta₂_term_iff _ _).mpr h3τ
  have hterm1 : (fun k : ℤ ↦ Complex.exp (Complex.I * z) *
        jacobiTheta₂_term k ((3 * z + Real.pi * τ / 2) / Real.pi + 1 / 2) (3 * τ)) =
      fun k : ℤ ↦ (-1 : ℂ) ^ k * qPow τ ((k : ℂ) * (3 * (k : ℂ) + 1) / 2) *
        Complex.exp (((6 * (k : ℂ) + 1) * z) * Complex.I) := by
    ext k
    rw [jacobiTheta₂_term_theta4, qPow_mul_tau]
    have hq_exp : qPow τ (3 * ((k : ℂ) ^ 2 / 2)) *
        Complex.exp (Complex.I * z + 2 * (k : ℂ) * Complex.I * (3 * z + Real.pi * τ / 2)) =
        qPow τ ((k : ℂ) * (3 * (k : ℂ) + 1) / 2) *
          Complex.exp (((6 * (k : ℂ) + 1) * z) * Complex.I) := by
      rw [qPow_def, qPow_def, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; ring
    calc Complex.exp (Complex.I * z) * ((-1 : ℂ) ^ k * qPow τ (3 * ((k : ℂ) ^ 2 / 2)) *
          Complex.exp (2 * (k : ℂ) * Complex.I * (3 * z + Real.pi * τ / 2)))
        = (-1 : ℂ) ^ k * (qPow τ (3 * ((k : ℂ) ^ 2 / 2)) *
            (Complex.exp (Complex.I * z) *
              Complex.exp (2 * (k : ℂ) * Complex.I * (3 * z + Real.pi * τ / 2)))) := by ring
      _ = (-1 : ℂ) ^ k * (qPow τ (3 * ((k : ℂ) ^ 2 / 2)) *
            Complex.exp (Complex.I * z + 2 * (k : ℂ) * Complex.I * (3 * z + Real.pi * τ / 2))) := by
          rw [← Complex.exp_add]
      _ = _ := by rw [hq_exp]; ring
  have hterm2 : (fun k : ℤ ↦ Complex.exp (-Complex.I * z) *
        jacobiTheta₂_term (-k) ((3 * z - Real.pi * τ / 2) / Real.pi + 1 / 2) (3 * τ)) =
      fun k : ℤ ↦ (-1 : ℂ) ^ k * qPow τ ((k : ℂ) * (3 * (k : ℂ) + 1) / 2) *
        Complex.exp (-((6 * (k : ℂ) + 1) * z) * Complex.I) := by
    ext k
    rw [jacobiTheta₂_term_theta4, qPow_mul_tau, Int.cast_neg]
    have hsign : (-1 : ℂ) ^ (-k) = (-1 : ℂ) ^ k := by
      rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]
    have hq_exp : qPow τ (3 * ((-(k : ℂ)) ^ 2 / 2)) *
        Complex.exp (-Complex.I * z + 2 * -(k : ℂ) * Complex.I * (3 * z - Real.pi * τ / 2)) =
        qPow τ ((k : ℂ) * (3 * (k : ℂ) + 1) / 2) *
          Complex.exp (-((6 * (k : ℂ) + 1) * z) * Complex.I) := by
      rw [qPow_def, qPow_def, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; ring
    rw [hsign]
    calc Complex.exp (-Complex.I * z) * ((-1 : ℂ) ^ k * qPow τ (3 * ((-(k : ℂ)) ^ 2 / 2)) *
          Complex.exp (2 * -(k : ℂ) * Complex.I * (3 * z - Real.pi * τ / 2)))
        = (-1 : ℂ) ^ k * (qPow τ (3 * ((-(k : ℂ)) ^ 2 / 2)) *
            (Complex.exp (-Complex.I * z) *
              Complex.exp (2 * -(k : ℂ) * Complex.I * (3 * z - Real.pi * τ / 2)))) := by ring
      _ = (-1 : ℂ) ^ k * (qPow τ (3 * ((-(k : ℂ)) ^ 2 / 2)) *
            Complex.exp (-Complex.I * z +
              2 * -(k : ℂ) * Complex.I * (3 * z - Real.pi * τ / 2))) := by
          rw [← Complex.exp_add]
      _ = _ := by rw [hq_exp]; ring
  have ht1 : Complex.exp (Complex.I * z) * theta4 (3 * z + Real.pi * τ / 2) (3 * τ) =
      ∑' k : ℤ, (-1 : ℂ) ^ k * qPow τ ((k : ℂ) * (3 * (k : ℂ) + 1) / 2) *
        Complex.exp (((6 * (k : ℂ) + 1) * z) * Complex.I) := by
    rw [theta4_eq_jacobiTheta₂ _ h3τ, jacobiTheta₂, ← tsum_mul_left, hterm1]
  have ht2 : Complex.exp (-Complex.I * z) * theta4 (3 * z - Real.pi * τ / 2) (3 * τ) =
      ∑' k : ℤ, (-1 : ℂ) ^ k * qPow τ ((k : ℂ) * (3 * (k : ℂ) + 1) / 2) *
        Complex.exp (-((6 * (k : ℂ) + 1) * z) * Complex.I) := by
    rw [theta4_eq_jacobiTheta₂ _ h3τ, jacobiTheta₂, ← (Equiv.neg ℤ).tsum_eq, ← tsum_mul_left]
    simpa only [Equiv.neg_apply] using congrArg tsum hterm2
  have hs1' : Summable fun k : ℤ ↦ (-1 : ℂ) ^ k * qPow τ ((k : ℂ) * (3 * (k : ℂ) + 1) / 2) *
      Complex.exp (((6 * (k : ℂ) + 1) * z) * Complex.I) := by
    rw [← hterm1]; exact hs1.mul_left _
  have hs2' : Summable fun k : ℤ ↦ (-1 : ℂ) ^ k * qPow τ ((k : ℂ) * (3 * (k : ℂ) + 1) / 2) *
      Complex.exp (-((6 * (k : ℂ) + 1) * z) * Complex.I) := by
    rw [← hterm2]; exact ((Equiv.neg ℤ).summable_iff.mpr hs2).mul_left _
  rw [ht1, ht2, ← hs1'.tsum_add hs2', ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [Complex.cos]
  ring

/-- Counterexample at $\tau = i, z = 0$ refuting the source's minus-sign variant of the $\theta_4$
quintuple bilateral sum identity. -/
theorem theta4_three_mul_quintuple_sum_source_erratum :
    0 < Complex.I.im ∧
      Complex.exp (Complex.I * 0) * theta4 (3 * 0 + Real.pi * Complex.I / 2) (3 * Complex.I) -
          Complex.exp (-Complex.I * 0) *
            theta4 (3 * 0 - Real.pi * Complex.I / 2) (3 * Complex.I) ≠
        2 * ∑' n : ℤ, (-1 : ℂ) ^ n * qPow Complex.I ((n : ℂ) * (3 * (n : ℂ) + 1) / 2) *
          Complex.cos ((6 * (n : ℂ) + 1) * 0) := by
  have hI : 0 < Complex.I.im := by simp
  refine ⟨hI, ?_⟩
  have hlhs :
      Complex.exp (Complex.I * 0) * theta4 (3 * 0 + Real.pi * Complex.I / 2) (3 * Complex.I) -
          Complex.exp (-Complex.I * 0) *
            theta4 (3 * 0 - Real.pi * Complex.I / 2) (3 * Complex.I) = 0 := by
    simp only [mul_zero, Complex.exp_zero, one_mul, zero_add, zero_sub, theta4_neg, sub_self]
  have hrhs := theta4_three_mul_quintuple_sum 0 hI
  simp only [mul_zero, Complex.exp_zero, one_mul, zero_add, zero_sub, theta4_neg] at hrhs
  rw [hlhs]
  simp only [mul_zero]
  rw [← hrhs, theta4_pi_mul_tau_div_two_three_mul hI]
  have hne : (∏' n : ℕ, (1 - qParam Complex.I ^ (n + 1))) ≠ 0 :=
    TauCeti.tprod_one_sub_pow_ne_zero (norm_qParam_lt_one hI)
  intro h0
  exact hne (by linear_combination -h0 / 2)

/-- **Kiepert's quintuple product identity** (polynomial form): for $\mathrm{Im}\,\tau > 0$ and
all $z \in \mathbb{C}$,
$$2\,\theta_1(z \mid \tau) \sum_{n = -\infty}^\infty (-1)^n q^{n(3n+1)/2} \cos((6n+1)z)
  = \left(\prod_{n=0}^\infty (1 - q^{n+1})\right) \theta_1(2z \mid \tau).$$ -/
theorem kiepert_quintuple_product_mul (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    2 * theta1 z τ *
        ∑' n : ℤ, (-1 : ℂ) ^ n * qPow τ ((n : ℂ) * (3 * (n : ℂ) + 1) / 2) *
          Complex.cos ((6 * (n : ℂ) + 1) * z) =
      (∏' n : ℕ, (1 - qParam τ ^ (n + 1))) * theta1 (2 * z) τ := by
  have h3τ := im_three_mul hτ
  let f : ℂ → ℂ := fun w ↦
    Complex.exp (Complex.I * w) * theta1 w τ * theta4 (3 * w + Real.pi * τ / 2) (3 * τ)
  have hf : Differentiable ℂ f :=
    ((Complex.differentiable_exp.comp
        ((differentiable_const Complex.I).mul differentiable_id)).mul
      (differentiable_theta1 hτ)).mul
      ((differentiable_theta4 h3τ).comp
        (((differentiable_const (3 : ℂ)).mul differentiable_id).add (differentiable_const _)))
  have hpi : ∀ w : ℂ, f w = f (w + Real.pi) := fun w ↦ by
    dsimp only [f]
    have he : Complex.exp (Complex.I * (w + Real.pi)) = -Complex.exp (Complex.I * w) := by
      rw [mul_add, Complex.exp_add, mul_comm Complex.I Real.pi, Complex.exp_pi_mul_I, mul_neg_one]
    have h1 := theta1_add_pi w hτ
    have h4 : theta4 (3 * (w + Real.pi) + Real.pi * τ / 2) (3 * τ) =
        theta4 (3 * w + Real.pi * τ / 2) (3 * τ) := by
      rw [show 3 * (w + Real.pi) + Real.pi * τ / 2 =
          (3 * w + Real.pi * τ / 2) + ((3 : ℤ) : ℂ) * Real.pi +
            ((0 : ℤ) : ℂ) * Real.pi * (3 * τ) by push_cast; ring,
        theta4_add_int_mul_pi_add_int_mul_pi_tau _ h3τ 3 0]
      simp
    rw [he, h1, h4]
    ring
  have htau : ∀ w : ℂ,
      f w = qParam τ ^ 2 * Complex.exp (8 * Complex.I * w) * f (w + Real.pi * τ) := fun w ↦ by
    dsimp only [f]
    have he : Complex.exp (Complex.I * w) =
        qPow τ (-1 / 2) * Complex.exp (Complex.I * (w + Real.pi * τ)) := by
      rw [qPow_def, ← Complex.exp_add]
      congr 1; ring
    have h1 := theta1_eq_neg_qPow_mul_exp_mul_add_pi_mul_tau w hτ
    have h4 := theta4_eq_neg_qPow_mul_exp_mul_add_pi_mul_tau (3 * w + Real.pi * τ / 2) h3τ
    rw [show 3 * w + Real.pi * τ / 2 + Real.pi * (3 * τ) =
        3 * (w + Real.pi * τ) + Real.pi * τ / 2 by ring] at h4
    have hq_all : qPow τ (-1 / 2) * (-qPow τ (1 / 2)) *
        (-qPow (3 * τ) (1 / 2) * Complex.exp (2 * Complex.I * (3 * w + Real.pi * τ / 2))) *
        Complex.exp (2 * Complex.I * w) =
        qParam τ ^ 2 * Complex.exp (8 * Complex.I * w) := by
      rw [qPow_mul_tau, ← qPow_natCast, qPow_def, qPow_def, qPow_def, qPow_def]
      calc Complex.exp (2 * Real.pi * Complex.I * (-1 / 2) * τ) *
            (-Complex.exp (2 * Real.pi * Complex.I * (1 / 2) * τ)) *
            (-Complex.exp (2 * Real.pi * Complex.I * (3 * (1 / 2)) * τ) *
              Complex.exp (2 * Complex.I * (3 * w + Real.pi * τ / 2))) *
            Complex.exp (2 * Complex.I * w)
          = Complex.exp (2 * Real.pi * Complex.I * (-1 / 2) * τ) *
              Complex.exp (2 * Real.pi * Complex.I * (1 / 2) * τ) *
              Complex.exp (2 * Real.pi * Complex.I * (3 * (1 / 2)) * τ) *
              Complex.exp (2 * Complex.I * (3 * w + Real.pi * τ / 2)) *
              Complex.exp (2 * Complex.I * w) := by ring
        _ = Complex.exp (2 * Real.pi * Complex.I * ((2 : ℕ) : ℂ) * τ) *
              Complex.exp (8 * Complex.I * w) := by
            rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
              ← Complex.exp_add]
            congr 1; push_cast; ring
    calc Complex.exp (Complex.I * w) * theta1 w τ * theta4 (3 * w + Real.pi * τ / 2) (3 * τ)
        = (qPow τ (-1 / 2) * (-qPow τ (1 / 2)) *
            (-qPow (3 * τ) (1 / 2) * Complex.exp (2 * Complex.I * (3 * w + Real.pi * τ / 2))) *
            Complex.exp (2 * Complex.I * w)) *
            (Complex.exp (Complex.I * (w + Real.pi * τ)) * theta1 (w + Real.pi * τ) τ *
              theta4 (3 * (w + Real.pi * τ) + Real.pi * τ / 2) (3 * τ)) := by
          nth_rw 1 [he, h1, h4]; ring
      _ = _ := by rw [hq_all]
  have hsub := half_period_sub_neg_eq hτ hf hpi htau z
  have hd_f : deriv f 0 =
      deriv (fun w ↦ theta1 w τ) 0 * theta4 (Real.pi * τ / 2) (3 * τ) := by
    let g : ℂ → ℂ := fun w ↦ Complex.exp (Complex.I * w) * theta4 (3 * w + Real.pi * τ / 2) (3 * τ)
    have hg : DifferentiableAt ℂ g 0 :=
      (Complex.differentiable_exp.comp
        ((differentiable_const Complex.I).mul differentiable_id) 0).mul
        ((differentiable_theta4 h3τ).comp
          (((differentiable_const (3 : ℂ)).mul differentiable_id).add
            (differentiable_const _)) 0)
    have hfg : f = fun w ↦ theta1 w τ * g w := by ext w; dsimp only [f, g]; ring
    have hd := (differentiable_theta1 hτ 0).hasDerivAt.fun_mul hg.hasDerivAt
    rw [theta1_zero, zero_mul, add_zero] at hd
    rw [hfg, hd.deriv]
    simp [g]
  have hd0 : deriv (fun w ↦ theta1 w τ) 0 ≠ 0 := deriv_theta1_zero_ne_zero hτ
  have hlhs : f z - f (-z) =
      theta1 z τ * (Complex.exp (Complex.I * z) * theta4 (3 * z + Real.pi * τ / 2) (3 * τ) +
        Complex.exp (-Complex.I * z) * theta4 (3 * z - Real.pi * τ / 2) (3 * τ)) := by
    dsimp only [f]
    have h4n : theta4 (3 * -z + Real.pi * τ / 2) (3 * τ) =
        theta4 (3 * z - Real.pi * τ / 2) (3 * τ) := by
      rw [show 3 * -z + Real.pi * τ / 2 = -(3 * z - Real.pi * τ / 2) by ring, theta4_neg]
    rw [show Complex.I * -z = -Complex.I * z by ring, theta1_neg, h4n]
    ring
  rw [hlhs, theta4_three_mul_quintuple_sum z hτ, hd_f,
    mul_div_cancel_left₀ _ hd0, theta4_pi_mul_tau_div_two_three_mul hτ] at hsub
  linear_combination hsub

/-- **Kiepert's quintuple product identity** (quotient form): for $\mathrm{Im}\,\tau > 0$ and
$z \in \mathbb{C}$ with $\theta_1(z \mid \tau) \neq 0$,
$$2 \sum_{n = -\infty}^\infty (-1)^n q^{n(3n+1)/2} \cos((6n+1)z)
  = \left(\prod_{n=0}^\infty (1 - q^{n+1})\right)
    \frac{\theta_1(2z \mid \tau)}{\theta_1(z \mid \tau)}.$$ -/
theorem kiepert_quintuple_product {z τ : ℂ} (hτ : 0 < τ.im) (hz : theta1 z τ ≠ 0) :
    2 * ∑' n : ℤ, (-1 : ℂ) ^ n * qPow τ ((n : ℂ) * (3 * (n : ℂ) + 1) / 2) *
        Complex.cos ((6 * (n : ℂ) + 1) * z) =
      (∏' n : ℕ, (1 - qParam τ ^ (n + 1))) * (theta1 (2 * z) τ / theta1 z τ) := by
  have h := kiepert_quintuple_product_mul z hτ
  rw [← mul_div_assoc, eq_div_iff hz]
  linear_combination h

/-! ### 2. Carlitz and Glaisher--Ramanujan Identities -/

/-- For prime modulus `3`, the Legendre symbol `(a / 3)` coincides with the Jacobi symbol
`jacobiSym a 3`. -/
theorem legendreSym_three_eq_jacobiSym (a : ℤ) :
    @legendreSym 3 ⟨by decide⟩ a = jacobiSym a 3 :=
  @jacobiSym.legendreSym.to_jacobiSym 3 ⟨by decide⟩ a

private lemma complex_sin_pi_div_three : Complex.sin (Real.pi / 3) = (Real.sqrt 3 : ℂ) / 2 := by
  rw [← Complex.ofReal_ofNat 3, ← Complex.ofReal_div, ← Complex.ofReal_sin, Real.sin_pi_div_three]
  push_cast; rfl

private lemma complex_cos_pi_div_three : Complex.cos (Real.pi / 3) = 1 / 2 := by
  rw [← Complex.ofReal_ofNat 3, ← Complex.ofReal_div, ← Complex.ofReal_cos, Real.cos_pi_div_three]
  push_cast; rfl

private lemma sin_three_mul_factor (z : ℂ) :
    Complex.sin (3 * z) =
      -4 * Complex.sin z * Complex.sin (z - Real.pi / 3) * Complex.sin (z + Real.pi / 3) := by
  have hs3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hsub_add : Complex.sin (z - Real.pi / 3) * Complex.sin (z + Real.pi / 3) =
      Complex.sin z ^ 2 - (3 / 4 : ℂ) := by
    rw [Complex.sin_sub, Complex.sin_add, complex_sin_pi_div_three, complex_cos_pi_div_three]
    have hcz := Complex.sin_sq_add_cos_sq z
    linear_combination -(3 / 4 : ℂ) * hcz - (Complex.cos z ^ 2 / 4) * hs3
  rw [Complex.sin_three_mul, mul_assoc (-4 * Complex.sin z), hsub_add]
  ring

private lemma sin_shifts_pi_div_three_ne_zero {z : ℂ} (hsin3 : Complex.sin (3 * z) ≠ 0) :
    Complex.sin z ≠ 0 ∧ Complex.sin (z - Real.pi / 3) ≠ 0 ∧
      Complex.sin (z + Real.pi / 3) ≠ 0 := by
  rw [sin_three_mul_factor] at hsin3
  have h1 := left_ne_zero_of_mul hsin3
  have h3 := right_ne_zero_of_mul hsin3
  have h2 := right_ne_zero_of_mul h1
  exact ⟨right_ne_zero_of_mul (left_ne_zero_of_mul h1), h2, h3⟩

private lemma complex_sin_add_nat_mul_two_pi (w : ℂ) (k : ℕ) :
    Complex.sin (w + (k : ℂ) * (2 * Real.pi)) = Complex.sin w := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc, Complex.sin_add_two_pi, ih]

private lemma sin_third_root_jacobiSym (m : ℕ) :
    Complex.sin (2 * (m : ℂ) * Real.pi / 3) =
      ((Real.sqrt 3 : ℂ) / 2) * (jacobiSym (m : ℤ) 3 : ℂ) := by
  set q := m / 3
  set r := m % 3
  have hm : m = 3 * q + r := (Nat.div_add_mod m 3).symm
  have hr : r < 3 := Nat.mod_lt m (by decide)
  have hmC : (m : ℂ) = 3 * (q : ℂ) + (r : ℂ) := by exact_mod_cast hm
  have hs : Complex.sin (2 * (m : ℂ) * Real.pi / 3) =
      Complex.sin (2 * (r : ℂ) * Real.pi / 3) := by
    rw [hmC, show 2 * (3 * (q : ℂ) + (r : ℂ)) * Real.pi / 3 =
        2 * (r : ℂ) * Real.pi / 3 + (q : ℂ) * (2 * Real.pi) by ring,
      complex_sin_add_nat_mul_two_pi]
  have hj : jacobiSym (m : ℤ) 3 = jacobiSym (r : ℤ) 3 := by
    rw [jacobiSym.mod_left (m : ℤ) 3]
    exact congrArg (fun x : ℤ ↦ jacobiSym x 3) (by exact_mod_cast (rfl : m % 3 = r))
  rw [hs, hj]
  interval_cases r
  · norm_num [Complex.sin_zero]
  · have hs1 : Complex.sin (2 * ((1 : ℕ) : ℂ) * Real.pi / 3) = Complex.sin (Real.pi / 3) := by
      rw [show 2 * ((1 : ℕ) : ℂ) * Real.pi / 3 = Real.pi - Real.pi / 3 by push_cast; ring,
        Complex.sin_pi_sub]
    have hj1 : jacobiSym 1 3 = 1 := by norm_num
    rw [hs1, complex_sin_pi_div_three, Nat.cast_one, hj1, Int.cast_one, mul_one]
  · have hs2 : Complex.sin (2 * ((2 : ℕ) : ℂ) * Real.pi / 3) = -Complex.sin (Real.pi / 3) := by
      rw [show 2 * ((2 : ℕ) : ℂ) * Real.pi / 3 = Real.pi / 3 + Real.pi by push_cast; ring,
        Complex.sin_add_pi]
    have hj2 : jacobiSym 2 3 = -1 := by norm_num
    rw [hs2, complex_sin_pi_div_three, Nat.cast_ofNat, hj2, Int.cast_neg, Int.cast_one]; ring

private lemma deriv_theta1_scale_three (w : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    deriv (fun z ↦ theta1 (3 * z) (3 * τ)) w =
      3 * deriv (fun u ↦ theta1 u (3 * τ)) (3 * w) := by
  have h3τ := im_three_mul hτ
  have hin : HasDerivAt (fun z : ℂ ↦ 3 * z) 3 w := by
    simpa using (hasDerivAt_id w).const_mul (3 : ℂ)
  have hcomp := (differentiable_theta1 h3τ (3 * w)).hasDerivAt.comp w hin
  simpa only [Function.comp_def, mul_comm _ (3 : ℂ)] using hcomp.deriv

private noncomputable def thirdPiZeroFamily : Fin 3 → ℂ :=
  ![(0 : ℂ), (Real.pi : ℂ) / 3, -((Real.pi : ℂ) / 3)]

private lemma thirdPiZeroFamily_zero : thirdPiZeroFamily 0 = 0 := rfl
private lemma thirdPiZeroFamily_one : thirdPiZeroFamily 1 = (Real.pi : ℂ) / 3 := rfl
private lemma thirdPiZeroFamily_two : thirdPiZeroFamily 2 = -((Real.pi : ℂ) / 3) := rfl

private def thirdPiCoords : Fin 3 → ℤ := ![0, 1, -1]

private lemma thirdPiZeroFamily_eq (k : Fin 3) :
    thirdPiZeroFamily k = ((thirdPiCoords k : ℤ) : ℂ) * Real.pi / 3 := by
  fin_cases k <;> simp [thirdPiZeroFamily, thirdPiCoords, neg_div]

private lemma isCompleteModPeriodZeroFamily_theta1_three_mul {τ : ℂ} (hτ : 0 < τ.im) :
    IsCompleteModPeriodZeroFamily τ (fun z ↦ theta1 (3 * z) (3 * τ)) thirdPiZeroFamily := by
  have h3τ := im_three_mul hτ
  refine ⟨?_, ?_, ?_⟩
  · intro k
    rw [thirdPiZeroFamily_eq, theta1_eq_zero_iff _ h3τ, mem_periodLattice_iff]
    exact ⟨thirdPiCoords k, 0, by push_cast; ring⟩
  · intro i j hij heq
    rw [ModPeriodEquiv_iff, thirdPiZeroFamily_eq, thirdPiZeroFamily_eq,
      mem_periodLattice_iff] at heq
    obtain ⟨m, r, hmr⟩ := heq
    have hlin : (-(r : ℝ)) • (piPeriodPair τ hτ).ω₁ +
        (((thirdPiCoords i : ℝ) - (thirdPiCoords j : ℝ)) / 3 - (m : ℝ)) •
          (piPeriodPair τ hτ).ω₂ = 0 := by
      simp only [piPeriodPair_ω₁, piPeriodPair_ω₂, Complex.real_smul]
      push_cast; linear_combination hmr
    obtain ⟨_, hm0⟩ := LinearIndependent.pair_iff.mp (piPeriodPair τ hτ).indep _ _ hlin
    have hdiv : ((thirdPiCoords i : ℝ) - (thirdPiCoords j : ℝ)) / 3 = (m : ℝ) :=
      sub_eq_zero.mp hm0
    have hZ : thirdPiCoords i - thirdPiCoords j = 3 * m := by
      have hR : (thirdPiCoords i : ℝ) - (thirdPiCoords j : ℝ) = 3 * (m : ℝ) := by linarith
      exact_mod_cast hR
    fin_cases i <;> fin_cases j <;> simp_all [thirdPiCoords] <;> omega
  · intro w hw
    rw [theta1_eq_zero_iff _ h3τ, mem_periodLattice_iff] at hw
    obtain ⟨M, R, hMR⟩ := hw
    have hmod : M % 3 = 0 ∨ M % 3 = 1 ∨ M % 3 = 2 := by omega
    rcases hmod with h | h | h
    · refine ⟨0, ModPeriodEquiv_iff.mpr (mem_periodLattice_iff.mpr ⟨M / 3, R, ?_⟩)⟩
      have hM : (M : ℂ) = 3 * ((M / 3 : ℤ) : ℂ) := by exact_mod_cast (by omega : M = 3 * (M / 3))
      have hc : thirdPiCoords 0 = 0 := rfl
      rw [thirdPiZeroFamily_eq, hc]; push_cast
      linear_combination (hMR + hM * Real.pi) / 3
    · refine ⟨1, ModPeriodEquiv_iff.mpr (mem_periodLattice_iff.mpr ⟨M / 3, R, ?_⟩)⟩
      have hM : (M : ℂ) = 3 * ((M / 3 : ℤ) : ℂ) + 1 := by
        exact_mod_cast (by omega : M = 3 * (M / 3) + 1)
      have hc : thirdPiCoords 1 = 1 := rfl
      rw [thirdPiZeroFamily_eq, hc]; push_cast
      linear_combination (hMR + hM * Real.pi) / 3
    · refine ⟨2, ModPeriodEquiv_iff.mpr (mem_periodLattice_iff.mpr ⟨M / 3 + 1, R, ?_⟩)⟩
      have hM : (M : ℂ) = 3 * (((M / 3 + 1 : ℤ) : ℂ)) - 1 := by
        exact_mod_cast (by omega : M = 3 * (M / 3 + 1) - 1)
      have hc : thirdPiCoords 2 = -1 := rfl
      rw [thirdPiZeroFamily_eq, hc]; push_cast at hM ⊢
      linear_combination (hMR + hM * Real.pi) / 3

/-- Meromorphic logarithmic-derivative decomposition for $\theta_1(z \mid \tau)^3 /
\theta_1(3z \mid 3\tau)$: for $\mathrm{Im}\,\tau > 0$ and $\theta_1(3z \mid 3\tau) \neq 0$,
$$\frac{2\,\theta_1(z \mid \tau)^3}{\sqrt{3}\,\theta_1(3z \mid 3\tau)}
  = -2\,\frac{\theta_1'(\pi/3 \mid \tau)}{\theta_1(\pi/3 \mid \tau)}
  + \frac{\theta_1'(z + \pi/3 \mid \tau)}{\theta_1(z + \pi/3 \mid \tau)}
  - \frac{\theta_1'(z - \pi/3 \mid \tau)}{\theta_1(z - \pi/3 \mid \tau)}.$$ -/
theorem theta1_cube_div_theta1_three_mul_decomposition {z τ : ℂ} (hτ : 0 < τ.im)
    (hz : theta1 (3 * z) (3 * τ) ≠ 0) :
    2 * theta1 z τ ^ 3 / ((Real.sqrt 3 : ℂ) * theta1 (3 * z) (3 * τ)) =
      -2 * (deriv (fun w ↦ theta1 w τ) (Real.pi / 3) / theta1 (Real.pi / 3) τ) +
        deriv (fun w ↦ theta1 w τ) (z + Real.pi / 3) / theta1 (z + Real.pi / 3) τ -
        deriv (fun w ↦ theta1 w τ) (z - Real.pi / 3) / theta1 (z - Real.pi / 3) τ := by
  have h3τ := im_three_mul hτ
  let F : ℂ → ℂ := fun w ↦ theta1 w τ ^ 3
  let G : ℂ → ℂ := fun w ↦ theta1 (3 * w) (3 * τ)
  have hF : Differentiable ℂ F := (differentiable_theta1 hτ).pow 3
  have hG : Differentiable ℂ G :=
    (differentiable_theta1 h3τ).comp ((differentiable_const (3 : ℂ)).mul differentiable_id)
  have hF_pi : ∀ w : ℂ, F w = (-1 : ℂ) * F (w + Real.pi) := fun w ↦ by
    dsimp only [F]
    rw [theta1_add_pi w hτ]
    ring
  have hG_pi : ∀ w : ℂ, G w = (-1 : ℂ) * G (w + Real.pi) := fun w ↦ by
    dsimp only [G]
    rw [show 3 * (w + Real.pi) =
        3 * w + ((3 : ℤ) : ℂ) * Real.pi + ((0 : ℤ) : ℂ) * Real.pi * (3 * τ) by push_cast; ring,
      theta1_add_int_mul_pi_add_int_mul_pi_tau (3 * w) h3τ 3 0]
    norm_num
  let c₂ : ℂ → ℂ := fun w ↦ -qPow τ (3 / 2) * Complex.exp (6 * Complex.I * w)
  have hc₂ : ∀ w : ℂ, c₂ w ≠ 0 := fun w ↦
    mul_ne_zero (neg_ne_zero.mpr (qPow_ne_zero _ _)) (Complex.exp_ne_zero _)
  have hF_tau : ∀ w : ℂ, F w = c₂ w * F (w + Real.pi * τ) := fun w ↦ by
    dsimp only [F, c₂]
    have h1 := theta1_eq_neg_qPow_mul_exp_mul_add_pi_mul_tau w hτ
    have hq3 : qPow τ (1 / 2) ^ 3 = qPow τ (3 / 2) := by
      rw [qPow_pow]; congr 1; push_cast; ring
    have he3 : Complex.exp (2 * Complex.I * w) ^ 3 = Complex.exp (6 * Complex.I * w) := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    calc theta1 w τ ^ 3
        = (-qPow τ (1 / 2) * Complex.exp (2 * Complex.I * w) * theta1 (w + Real.pi * τ) τ) ^ 3 :=
          by rw [← h1]
      _ = -(qPow τ (1 / 2) ^ 3) * Complex.exp (2 * Complex.I * w) ^ 3 *
            theta1 (w + Real.pi * τ) τ ^ 3 := by ring
      _ = _ := by rw [hq3, he3]
  have hG_tau : ∀ w : ℂ, G w = c₂ w * G (w + Real.pi * τ) := fun w ↦ by
    dsimp only [G, c₂]
    have h := theta1_eq_neg_qPow_mul_exp_mul_add_pi_mul_tau (3 * w) h3τ
    rw [show 3 * w + Real.pi * (3 * τ) = 3 * (w + Real.pi * τ) by ring, qPow_mul_tau,
      show (3 : ℂ) * (1 / 2) = 3 / 2 by norm_num,
      show 2 * Complex.I * (3 * w) = 6 * Complex.I * w by ring] at h
    exact h
  have hG_simple : ∀ w : ℂ, G w = 0 → deriv G w ≠ 0 := fun w hw ↦ by
    dsimp only [G] at hw ⊢
    rw [deriv_theta1_scale_three w hτ]
    exact mul_ne_zero (by norm_num)
      (deriv_theta1_ne_zero_of_mem_periodLattice h3τ ((theta1_eq_zero_iff _ h3τ).mp hw))
  obtain ⟨⟨C, hdec⟩, _⟩ := elliptic_quotient_decomposition hτ hF hG (by norm_num) hc₂
    hF_pi hF_tau hG_pi hG_tau hG_simple (isCompleteModPeriodZeroFamily_theta1_three_mul hτ)
  have hdG : ∀ m : ℤ, deriv G ((m : ℂ) * Real.pi / 3) =
      (-1 : ℂ) ^ m * 6 * ModularForm.eta (3 * τ) ^ 3 := fun m ↦ by
    dsimp only [G]
    rw [deriv_theta1_scale_three _ hτ,
      show (3 : ℂ) * ((m : ℂ) * Real.pi / 3) =
        (m : ℂ) * Real.pi + ((0 : ℤ) : ℂ) * Real.pi * (3 * τ) by push_cast; ring,
      deriv_theta1_int_mul_pi_add_int_mul_pi_tau h3τ m 0,
      deriv_theta1_zero_eq_two_mul_eta_cube h3τ]
    simp only [add_zero, Int.cast_zero, neg_zero, zero_pow two_ne_zero, zero_div, qPow_zero,
      mul_one]
    ring
  have heta3 : ModularForm.eta (3 * τ) ≠ 0 := eta_ne_zero h3τ
  have hsqrt3 : (Real.sqrt 3 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hs3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hF0 : F (thirdPiZeroFamily 0) / deriv G (thirdPiZeroFamily 0) = 0 := by
    simp [F, thirdPiZeroFamily_zero]
  have hF1 : F (thirdPiZeroFamily 1) / deriv G (thirdPiZeroFamily 1) =
      -((Real.sqrt 3 : ℂ) / 2) := by
    have ha : thirdPiZeroFamily 1 = ((1 : ℤ) : ℂ) * Real.pi / 3 := by
      rw [thirdPiZeroFamily_one]; push_cast; ring
    rw [ha, hdG 1]
    dsimp only [F]
    rw [show ((1 : ℤ) : ℂ) * Real.pi / 3 = Real.pi / 3 by push_cast; ring,
      theta1_pi_div_three_eq_eta hτ]
    have hsgn : (-1 : ℂ) ^ (1 : ℤ) = -1 := by norm_num
    rw [hsgn, mul_pow, pow_three (Real.sqrt 3 : ℂ), ← sq (Real.sqrt 3 : ℂ), hs3]
    field_simp [heta3]
    ring
  have hF2 : F (thirdPiZeroFamily 2) / deriv G (thirdPiZeroFamily 2) =
      (Real.sqrt 3 : ℂ) / 2 := by
    have ha : thirdPiZeroFamily 2 = ((-1 : ℤ) : ℂ) * Real.pi / 3 := by
      rw [thirdPiZeroFamily_two]; push_cast; ring
    rw [ha, hdG (-1)]
    dsimp only [F]
    rw [show ((-1 : ℤ) : ℂ) * Real.pi / 3 = -(Real.pi / 3) by push_cast; ring,
      theta1_neg, theta1_pi_div_three_eq_eta hτ]
    have hsgn : (-1 : ℂ) ^ (-1 : ℤ) = -1 := by norm_num
    rw [hsgn, neg_pow, show (-1 : ℂ) ^ 3 = -1 by norm_num, mul_pow,
      pow_three (Real.sqrt 3 : ℂ), ← sq (Real.sqrt 3 : ℂ), hs3]
    field_simp [heta3]
    ring
  let L : ℂ → ℂ := fun w ↦
    deriv (fun u ↦ theta1 u τ) (w + Real.pi / 3) / theta1 (w + Real.pi / 3) τ -
      deriv (fun u ↦ theta1 u τ) (w - Real.pi / 3) / theta1 (w - Real.pi / 3) τ
  have hdec_L : ∀ w : ℂ, G w ≠ 0 →
      2 * F w / ((Real.sqrt 3 : ℂ) * G w) = 2 / (Real.sqrt 3 : ℂ) * C + L w := fun w hw ↦ by
    have h := hdec w hw
    rw [Fin.sum_univ_three, hF0, hF1, hF2, thirdPiZeroFamily_zero, thirdPiZeroFamily_one,
      thirdPiZeroFamily_two, zero_mul, zero_add,
      show w - -((Real.pi : ℂ) / 3) = w + Real.pi / 3 by ring] at h
    have hmul := congrArg (fun u ↦ (2 / (Real.sqrt 3 : ℂ)) * u) h
    dsimp only [L]
    field_simp [hsqrt3, hw] at hmul ⊢
    linear_combination hmul
  have hC_val : 2 / (Real.sqrt 3 : ℂ) * C =
      -2 * (deriv (fun u ↦ theta1 u τ) (Real.pi / 3) / theta1 (Real.pi / 3) τ) := by
    have ht_num : Filter.Tendsto (fun w : ℂ ↦ F w / w) (𝓝[≠] 0) (𝓝 0) := by
      have ht1 := tendsto_div_id_nhdsNE_zero (theta1_zero τ) (differentiable_theta1 hτ 0).hasDerivAt
      have ht2 : Filter.Tendsto (fun w : ℂ ↦ theta1 w τ ^ 2) (𝓝[≠] 0) (𝓝 0) := by
        simpa [theta1_zero] using
          (((differentiable_theta1 hτ).continuous.tendsto 0).pow 2).mono_left nhdsWithin_le_nhds
      have hmul := ht1.mul ht2
      rw [mul_zero] at hmul
      refine hmul.congr fun w ↦ ?_
      dsimp only [F]; ring
    have ht_den : Filter.Tendsto (fun w : ℂ ↦ G w / w) (𝓝[≠] 0)
        (𝓝 (3 * deriv (fun u ↦ theta1 u (3 * τ)) 0)) := by
      have hd : HasDerivAt G (3 * deriv (fun u ↦ theta1 u (3 * τ)) 0) 0 := by
        have h := ((differentiable_theta1 h3τ (3 * 0)).hasDerivAt).comp 0
          ((hasDerivAt_id (0 : ℂ)).const_mul 3)
        simpa only [Function.comp_def, mul_zero, mul_one, mul_comm _ (3 : ℂ)] using h
      exact tendsto_div_id_nhdsNE_zero (by simp [G]) hd
    have hden_ne : 3 * deriv (fun u ↦ theta1 u (3 * τ)) 0 ≠ 0 :=
      mul_ne_zero (by norm_num) (deriv_theta1_zero_ne_zero h3τ)
    have ht_lhs : Filter.Tendsto (fun w : ℂ ↦ 2 * F w / ((Real.sqrt 3 : ℂ) * G w)) (𝓝[≠] 0)
        (𝓝 0) := by
      have hq := (ht_num.const_mul 2).div (ht_den.const_mul (Real.sqrt 3 : ℂ))
        (mul_ne_zero hsqrt3 hden_ne)
      rw [mul_zero, zero_div] at hq
      refine hq.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      simp only [Pi.div_apply]
      rw [← mul_div_assoc, ← mul_div_assoc, div_div_div_cancel_right₀ hw]
    have ht1_pi3 : theta1 (Real.pi / 3) τ ≠ 0 := by
      rw [theta1_pi_div_three_eq_eta hτ]
      exact mul_ne_zero hsqrt3 heta3
    have hL_cont : ContinuousAt L 0 := by
      have h1 : ContinuousAt
          (fun w : ℂ ↦ deriv (fun u ↦ theta1 u τ) (w + Real.pi / 3) /
            theta1 (w + Real.pi / 3) τ) 0 := by
        refine ContinuousAt.div ?_ ?_ (by simpa using ht1_pi3)
        · exact ((differentiable_theta1 hτ).deriv.continuous.comp
            (continuous_id.add continuous_const)).continuousAt
        · exact ((differentiable_theta1 hτ).continuous.comp
            (continuous_id.add continuous_const)).continuousAt
      have h2 : ContinuousAt
          (fun w : ℂ ↦ deriv (fun u ↦ theta1 u τ) (w - Real.pi / 3) /
            theta1 (w - Real.pi / 3) τ) 0 := by
        have ht1_npi3 : theta1 (-(Real.pi / 3)) τ ≠ 0 := by
          rw [theta1_neg]; exact neg_ne_zero.mpr ht1_pi3
        refine ContinuousAt.div ?_ ?_ (by simpa using ht1_npi3)
        · exact ((differentiable_theta1 hτ).deriv.continuous.comp
            (continuous_id.sub continuous_const)).continuousAt
        · exact ((differentiable_theta1 hτ).continuous.comp
            (continuous_id.sub continuous_const)).continuousAt
      exact h1.sub h2
    have hL0 : L 0 = 2 * (deriv (fun u ↦ theta1 u τ) (Real.pi / 3) / theta1 (Real.pi / 3) τ) := by
      dsimp only [L]
      rw [zero_add, zero_sub, deriv_theta1_div_neg]
      ring
    have ht_rhs : Filter.Tendsto (fun w : ℂ ↦ 2 / (Real.sqrt 3 : ℂ) * C + L w) (𝓝[≠] 0)
        (𝓝 (2 / (Real.sqrt 3 : ℂ) * C + L 0)) :=
      (tendsto_const_nhds.add (hL_cont.tendsto.mono_left nhdsWithin_le_nhds))
    have hev : (fun w : ℂ ↦ 2 * F w / ((Real.sqrt 3 : ℂ) * G w)) =ᶠ[𝓝[≠] 0]
        fun w : ℂ ↦ 2 / (Real.sqrt 3 : ℂ) * C + L w := by
      filter_upwards [ht_den.eventually_ne hden_ne] with w hw
      have hGw : G w ≠ 0 := fun h0 ↦ by rw [h0, zero_div] at hw; exact hw rfl
      exact hdec_L w hGw
    have heq := tendsto_nhds_unique ht_lhs (ht_rhs.congr' hev.symm)
    rw [hL0] at heq
    linear_combination -heq
  have hres := hdec_L z hz
  rw [hC_val] at hres
  dsimp only [F, G, L] at hres
  rw [← add_sub_assoc] at hres
  exact hres

private lemma sin_three_ne_zero_imp_theta1_three_ne_zero {z τ : ℂ} (hτ : 0 < τ.im)
    (hz_im : |z.im| < Real.pi * τ.im) (hsin3 : Complex.sin (3 * z) ≠ 0) :
    theta1 (3 * z) (3 * τ) ≠ 0 := by
  have h3τ := im_three_mul hτ
  intro h0
  rw [theta1_eq_zero_iff _ h3τ, mem_periodLattice_iff] at h0
  obtain ⟨m, n, hmn⟩ := h0
  have him : 3 * z.im = (n : ℝ) * (3 * Real.pi * τ.im) := by
    have h1 := congrArg Complex.im hmn
    simp [Complex.add_im, Complex.mul_im] at h1
    linarith
  have hn0 : n = 0 := by
    have hpos : 0 < 3 * Real.pi * τ.im := by positivity
    have habs : |(n : ℝ)| * (3 * Real.pi * τ.im) < 1 * (3 * Real.pi * τ.im) := by
      have h1 : |(n : ℝ) * (3 * Real.pi * τ.im)| = 3 * |z.im| := by
        rw [← him, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      rw [abs_mul, abs_of_pos hpos] at h1
      linarith
    have hlt : |(n : ℝ)| < 1 := lt_of_mul_lt_mul_right habs hpos.le
    rw [abs_lt] at hlt
    have h1 : (-1 : ℤ) < n := by exact_mod_cast hlt.1
    have h2 : n < (1 : ℤ) := by exact_mod_cast hlt.2
    omega
  rw [hn0] at hmn
  exact hsin3 (Complex.sin_eq_zero_iff.mpr ⟨m, by simpa using hmn⟩)

private lemma cot_third_root_identity {z : ℂ} (hsin3 : Complex.sin (3 * z) ≠ 0) :
    -2 * (Complex.cos (Real.pi / 3) / Complex.sin (Real.pi / 3)) +
        Complex.cos (z + Real.pi / 3) / Complex.sin (z + Real.pi / 3) -
        Complex.cos (z - Real.pi / 3) / Complex.sin (z - Real.pi / 3) =
      8 * Complex.sin z ^ 3 / ((Real.sqrt 3 : ℂ) * Complex.sin (3 * z)) := by
  obtain ⟨hs0, hs_sub, hs_add⟩ := sin_shifts_pi_div_three_ne_zero hsin3
  have hs3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hsqrt3 : (Real.sqrt 3 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hdiff : Complex.cos (z + Real.pi / 3) / Complex.sin (z + Real.pi / 3) -
      Complex.cos (z - Real.pi / 3) / Complex.sin (z - Real.pi / 3) =
      -((Real.sqrt 3 : ℂ) / 2) /
        (Complex.sin (z - Real.pi / 3) * Complex.sin (z + Real.pi / 3)) := by
    rw [div_sub_div _ _ hs_add hs_sub]
    rw [mul_comm (Complex.sin (z + Real.pi / 3)) (Complex.sin (z - Real.pi / 3))]
    congr 1
    have hs := Complex.sin_sub (z - Real.pi / 3) (z + Real.pi / 3)
    rw [show (z - Real.pi / 3) - (z + Real.pi / 3) = -(2 * (Real.pi / 3)) by ring,
      Complex.sin_neg, show 2 * (Real.pi / 3 : ℂ) = Real.pi - Real.pi / 3 by ring,
      Complex.sin_pi_sub, complex_sin_pi_div_three] at hs
    linear_combination -hs
  have hden : Complex.sin (z - Real.pi / 3) * Complex.sin (z + Real.pi / 3) =
      Complex.sin z ^ 2 - (3 / 4 : ℂ) := by
    rw [Complex.sin_sub, Complex.sin_add, complex_sin_pi_div_three, complex_cos_pi_div_three]
    have hcz := Complex.sin_sq_add_cos_sq z
    linear_combination -(3 / 4 : ℂ) * hcz - (Complex.cos z ^ 2 / 4) * hs3
  set d : ℂ := Complex.sin z ^ 2 - 3 / 4
  have hden_ne : Complex.sin (z - Real.pi / 3) * Complex.sin (z + Real.pi / 3) ≠ 0 :=
    mul_ne_zero hs_sub hs_add
  rw [hden] at hden_ne
  change d ≠ 0 at hden_ne
  rw [add_sub_assoc, hdiff, complex_cos_pi_div_three, complex_sin_pi_div_three,
    sin_three_mul_factor, mul_assoc (-4 * Complex.sin z), hden]
  change -2 * (1 / 2 / ((Real.sqrt 3 : ℂ) / 2)) + -((Real.sqrt 3 : ℂ) / 2) / d =
    8 * Complex.sin z ^ 3 / ((Real.sqrt 3 : ℂ) * (-4 * Complex.sin z * d))
  have h1 : -2 * ((1 / 2 : ℂ) / ((Real.sqrt 3 : ℂ) / 2)) = -(2 : ℂ) / (Real.sqrt 3 : ℂ) := by
    field_simp [hsqrt3]
  have h2 : -((Real.sqrt 3 : ℂ) / 2) / d = -(3 / 2 : ℂ) / ((Real.sqrt 3 : ℂ) * d) := by
    field_simp [hsqrt3, hden_ne]; rw [hs3]
  have h3 : 8 * Complex.sin z ^ 3 / ((Real.sqrt 3 : ℂ) * (-4 * Complex.sin z * d)) =
      (-2 * Complex.sin z ^ 2) / ((Real.sqrt 3 : ℂ) * d) := by
    field_simp [hsqrt3, hs0, hden_ne]; ring
  rw [h1, h2, h3]
  field_simp [hsqrt3, hden_ne]
  dsimp only [d]
  ring

/-- Trigonometric series form of the $\theta_1^3(z \mid \tau) / \theta_1(3z \mid 3\tau)$
logarithmic-derivative decomposition: for $\mathrm{Im}\,\tau > 0$,
$|\mathrm{Im}\,z| < \pi\,\mathrm{Im}\,\tau$, and $\sin(3z) \neq 0$,
$$-2\,\frac{\theta_1'(\pi/3 \mid \tau)}{\theta_1(\pi/3 \mid \tau)}
  + \frac{\theta_1'(z + \pi/3 \mid \tau)}{\theta_1(z + \pi/3 \mid \tau)}
  - \frac{\theta_1'(z - \pi/3 \mid \tau)}{\theta_1(z - \pi/3 \mid \tau)}
  = \frac{8 \sin^3 z}{\sqrt{3} \sin(3z)}
  - 8\sqrt{3} \sum_{n=0}^\infty \left(\frac{n+1}{3}\right) \frac{q^{n+1}}{1 - q^{n+1}}
    \sin^2((n+1)z).$$ -/
theorem logDeriv_theta1_pi_div_three_eq_sin_sub_tsum {z τ : ℂ} (hτ : 0 < τ.im)
    (hz_im : |z.im| < Real.pi * τ.im) (hsin3 : Complex.sin (3 * z) ≠ 0) :
    -2 * (deriv (fun w ↦ theta1 w τ) (Real.pi / 3) / theta1 (Real.pi / 3) τ) +
        deriv (fun w ↦ theta1 w τ) (z + Real.pi / 3) / theta1 (z + Real.pi / 3) τ -
        deriv (fun w ↦ theta1 w τ) (z - Real.pi / 3) / theta1 (z - Real.pi / 3) τ =
      8 * Complex.sin z ^ 3 / ((Real.sqrt 3 : ℂ) * Complex.sin (3 * z)) -
        8 * (Real.sqrt 3 : ℂ) *
          ∑' n : ℕ, (jacobiSym ((n + 1 : ℕ) : ℤ) 3 : ℂ) *
            (qParam τ ^ (n + 1) / (1 - qParam τ ^ (n + 1))) *
            Complex.sin ((n + 1 : ℂ) * z) ^ 2 := by
  obtain ⟨_, hs_sub, hs_add⟩ := sin_shifts_pi_div_three_ne_zero hsin3
  have hs_pi3 : Complex.sin (Real.pi / 3) ≠ 0 := by
    rw [complex_sin_pi_div_three]
    exact div_ne_zero
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))) two_ne_zero
  have him0 : |((Real.pi : ℂ) / 3).im| < Real.pi * τ.im := by
    simpa [abs_zero] using mul_pos Real.pi_pos hτ
  have him_add : |(z + Real.pi / 3).im| < Real.pi * τ.im := by
    simpa [Complex.add_im, Complex.div_ofNat_im] using hz_im
  have him_sub : |(z - Real.pi / 3).im| < Real.pi * τ.im := by
    simpa [Complex.sub_im, Complex.div_ofNat_im] using hz_im
  have hl0 := hasSum_logDeriv_theta1 hτ him0 hs_pi3
  have hl1 := hasSum_logDeriv_theta1 hτ him_add hs_add
  have hl2 := hasSum_logDeriv_theta1 hτ him_sub hs_sub
  have hcomb := (((hl0.mul_left (-2)).add hl1).sub hl2).tsum_eq
  have hsum_eq :
      (∑' n : ℕ,
        (-2 * (4 * (qParam τ ^ (n + 1) / (1 - qParam τ ^ (n + 1)) *
            Complex.sin (2 * (n + 1 : ℂ) * (Real.pi / 3)))) +
          4 * (qParam τ ^ (n + 1) / (1 - qParam τ ^ (n + 1)) *
            Complex.sin (2 * (n + 1 : ℂ) * (z + Real.pi / 3))) -
          4 * (qParam τ ^ (n + 1) / (1 - qParam τ ^ (n + 1)) *
            Complex.sin (2 * (n + 1 : ℂ) * (z - Real.pi / 3))))) =
      -(8 * (Real.sqrt 3 : ℂ) *
        ∑' n : ℕ, (jacobiSym ((n + 1 : ℕ) : ℤ) 3 : ℂ) *
          (qParam τ ^ (n + 1) / (1 - qParam τ ^ (n + 1))) *
          Complex.sin ((n + 1 : ℂ) * z) ^ 2) := by
    rw [← tsum_mul_left, ← tsum_neg]
    refine tsum_congr fun n ↦ ?_
    set m : ℕ := n + 1
    have htrig : -2 * Complex.sin (2 * (m : ℂ) * (Real.pi / 3)) +
          Complex.sin (2 * (m : ℂ) * (z + Real.pi / 3)) -
          Complex.sin (2 * (m : ℂ) * (z - Real.pi / 3)) =
        -4 * Complex.sin (2 * (m : ℂ) * Real.pi / 3) * Complex.sin ((m : ℂ) * z) ^ 2 := by
      have harg1 : 2 * (m : ℂ) * (z + Real.pi / 3) =
          2 * (m : ℂ) * z + 2 * (m : ℂ) * Real.pi / 3 := by ring
      have harg2 : 2 * (m : ℂ) * (z - Real.pi / 3) =
          2 * (m : ℂ) * z - 2 * (m : ℂ) * Real.pi / 3 := by ring
      have harg3 : 2 * (m : ℂ) * ((Real.pi : ℂ) / 3) = 2 * (m : ℂ) * Real.pi / 3 := by ring
      have hcos2 : Complex.cos (2 * ((m : ℂ) * z)) = 1 - 2 * Complex.sin ((m : ℂ) * z) ^ 2 := by
        rw [Complex.cos_two_mul,
          show Complex.cos ((m : ℂ) * z) ^ 2 = 1 - Complex.sin ((m : ℂ) * z) ^ 2 by
            linear_combination Complex.sin_sq_add_cos_sq ((m : ℂ) * z)]
        ring
      rw [harg1, harg2, harg3, Complex.sin_add, Complex.sin_sub,
        show 2 * (m : ℂ) * z = 2 * ((m : ℂ) * z) by ring, hcos2]
      ring
    have hs_jac := sin_third_root_jacobiSym m
    have hm_cast : ((n : ℂ) + 1) = (m : ℂ) := by dsimp [m]; push_cast; rfl
    rw [hm_cast]
    calc -2 * (4 * (qParam τ ^ m / (1 - qParam τ ^ m) *
            Complex.sin (2 * (m : ℂ) * (Real.pi / 3)))) +
          4 * (qParam τ ^ m / (1 - qParam τ ^ m) * Complex.sin (2 * (m : ℂ) * (z + Real.pi / 3))) -
          4 * (qParam τ ^ m / (1 - qParam τ ^ m) * Complex.sin (2 * (m : ℂ) * (z - Real.pi / 3)))
        = 4 * (qParam τ ^ m / (1 - qParam τ ^ m)) *
            (-2 * Complex.sin (2 * (m : ℂ) * (Real.pi / 3)) +
              Complex.sin (2 * (m : ℂ) * (z + Real.pi / 3)) -
              Complex.sin (2 * (m : ℂ) * (z - Real.pi / 3))) := by ring
      _ = 4 * (qParam τ ^ m / (1 - qParam τ ^ m)) *
            (-4 * Complex.sin (2 * (m : ℂ) * Real.pi / 3) * Complex.sin ((m : ℂ) * z) ^ 2) := by
          rw [htrig]
      _ = -(8 * (Real.sqrt 3 : ℂ) * ((jacobiSym (m : ℤ) 3 : ℂ) *
            (qParam τ ^ m / (1 - qParam τ ^ m)) * Complex.sin ((m : ℂ) * z) ^ 2)) := by
          rw [hs_jac]; ring
  have hcot := cot_third_root_identity hsin3
  rw [hsum_eq] at hcomb
  linear_combination -hcomb + hcot

/-- **Carlitz's theta-Lambert series identity**: for $\mathrm{Im}\,\tau > 0$,
$|\mathrm{Im}\,z| < \pi\,\mathrm{Im}\,\tau$, and $\sin(3z) \neq 0$,
$$\frac{\sin^3 z}{3 \sin(3z)}
  - \sum_{n=0}^\infty \left(\frac{n+1}{3}\right) \frac{q^{n+1}}{1 - q^{n+1}} \sin^2((n+1)z)
  = \frac{\theta_1(z \mid \tau)^3}{12\,\theta_1(3z \mid 3\tau)}.$$ -/
theorem carlitz_lambert_theta1_three {z τ : ℂ} (hτ : 0 < τ.im)
    (hz_im : |z.im| < Real.pi * τ.im) (hsin3 : Complex.sin (3 * z) ≠ 0) :
    Complex.sin z ^ 3 / (3 * Complex.sin (3 * z)) -
        ∑' n : ℕ, (jacobiSym ((n + 1 : ℕ) : ℤ) 3 : ℂ) *
          (qParam τ ^ (n + 1) / (1 - qParam τ ^ (n + 1))) *
          Complex.sin ((n + 1 : ℂ) * z) ^ 2 =
      theta1 z τ ^ 3 / (12 * theta1 (3 * z) (3 * τ)) := by
  have hz3 : theta1 (3 * z) (3 * τ) ≠ 0 :=
    sin_three_ne_zero_imp_theta1_three_ne_zero hτ hz_im hsin3
  have hdec := theta1_cube_div_theta1_three_mul_decomposition hτ hz3
  have hser := logDeriv_theta1_pi_div_three_eq_sin_sub_tsum hτ hz_im hsin3
  have heq := hdec.trans hser
  have hsqrt3 : (Real.sqrt 3 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hs3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hmul := congrArg (fun u ↦ (Real.sqrt 3 : ℂ) / 24 * u) heq
  set S : ℂ := ∑' n : ℕ, (jacobiSym ((n + 1 : ℕ) : ℤ) 3 : ℂ) *
    (qParam τ ^ (n + 1) / (1 - qParam τ ^ (n + 1))) * Complex.sin ((n + 1 : ℂ) * z) ^ 2
  have hlhs : (Real.sqrt 3 : ℂ) / 24 *
      (2 * theta1 z τ ^ 3 / ((Real.sqrt 3 : ℂ) * theta1 (3 * z) (3 * τ))) =
      theta1 z τ ^ 3 / (12 * theta1 (3 * z) (3 * τ)) := by
    field_simp [hsqrt3, hz3]; ring
  have hrhs : (Real.sqrt 3 : ℂ) / 24 *
      (8 * Complex.sin z ^ 3 / ((Real.sqrt 3 : ℂ) * Complex.sin (3 * z)) -
        8 * (Real.sqrt 3 : ℂ) * S) =
      Complex.sin z ^ 3 / (3 * Complex.sin (3 * z)) - S := by
    have h1 : (Real.sqrt 3 : ℂ) / 24 *
        (8 * Complex.sin z ^ 3 / ((Real.sqrt 3 : ℂ) * Complex.sin (3 * z))) =
        Complex.sin z ^ 3 / (3 * Complex.sin (3 * z)) := by
      field_simp [hsqrt3, hsin3]; ring
    have h2 : (Real.sqrt 3 : ℂ) / 24 * (8 * (Real.sqrt 3 : ℂ) * S) = S := by
      calc (Real.sqrt 3 : ℂ) / 24 * (8 * (Real.sqrt 3 : ℂ) * S)
          = (Real.sqrt 3 : ℂ) ^ 2 / 3 * S := by ring
        _ = S := by rw [hs3]; norm_num
    rw [mul_sub, h1, h2]
  rw [hlhs, hrhs] at hmul
  exact hmul.symm

private lemma norm_jacobiSym_le_one (a : ℤ) (b : ℕ) : ‖(jacobiSym a b : ℂ)‖ ≤ 1 := by
  rcases jacobiSym.trichotomy a b with h | h | h <;> simp [h]

private lemma summable_nat_add_one_sq_mul_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ 2 * r ^ (n + 1) := by
  have hnorm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have hs := (summable_pow_mul_geometric_of_norm_lt_one 2 hnorm).comp_injective Nat.succ_injective
  simpa only [Function.comp_def, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one] using hs

private lemma div_cube_div_const_mul_div (a b c k : ℂ) (hc : c ≠ 0) :
    (a / c) ^ 3 / (k * (b / c)) = a ^ 3 / (k * b * c ^ 2) := by
  have h1 : (a / c) ^ 3 = (a ^ 3 / c ^ 2) / c := by
    rw [div_pow, div_div, show c ^ 2 * c = c ^ 3 by ring]
  have h2 : k * (b / c) = (k * b) / c := (mul_div_assoc k b c).symm
  rw [h1, h2, div_div_div_cancel_right₀ hc, div_div, mul_comm (c ^ 2)]

/-- **Carlitz's Dedekind $\eta$-quotient identity**: for $\mathrm{Im}\,\tau > 0$,
$$1 - 9 \sum_{n=0}^\infty \left(\frac{n+1}{3}\right) \frac{(n+1)^2 q^{n+1}}{1 - q^{n+1}}
  = \frac{\eta(\tau)^9}{\eta(3\tau)^3}.$$ -/
theorem carlitz_eta_quotient {τ : ℂ} (hτ : 0 < τ.im) :
    1 - 9 * ∑' n : ℕ, (jacobiSym ((n + 1 : ℕ) : ℤ) 3 : ℂ) *
        (((n + 1 : ℕ) : ℂ) ^ 2 * qParam τ ^ (n + 1) / (1 - qParam τ ^ (n + 1))) =
      ModularForm.eta τ ^ 9 / ModularForm.eta (3 * τ) ^ 3 := by
  have h3τ := im_three_mul hτ
  have hq : ‖qParam τ‖ < 1 := norm_qParam_lt_one hτ
  have hq0 : 0 ≤ ‖qParam τ‖ := norm_nonneg _
  have h1q : 0 < 1 - ‖qParam τ‖ := sub_pos.mpr hq
  have hofReal : Filter.Tendsto (Complex.ofReal : ℝ → ℂ) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨Complex.continuous_ofReal.tendsto 0 |>.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact Complex.ofReal_ne_zero.mpr ht
  have ht_sin1 : Filter.Tendsto (fun t : ℝ ↦ Complex.sin (t : ℂ) / (t : ℂ)) (𝓝[≠] 0) (𝓝 1) := by
    have h := tendsto_div_id_nhdsNE_zero Complex.sin_zero (Complex.hasDerivAt_sin 0)
    simpa only [Function.comp_def, Complex.cos_zero] using h.comp hofReal
  have ht_sin3 : Filter.Tendsto (fun t : ℝ ↦ Complex.sin (3 * (t : ℂ)) / (t : ℂ))
      (𝓝[≠] 0) (𝓝 3) := by
    have hd : HasDerivAt (fun w : ℂ ↦ Complex.sin (3 * w)) 3 0 := by
      have h := (Complex.hasDerivAt_sin (3 * (0 : ℂ))).comp 0 ((hasDerivAt_id (0 : ℂ)).const_mul 3)
      simpa only [Function.comp_def, mul_zero, mul_one, Complex.cos_zero, one_mul] using h
    exact (tendsto_div_id_nhdsNE_zero (by simp) hd).comp hofReal
  have ht_lhs1 : Filter.Tendsto
      (fun t : ℝ ↦ Complex.sin (t : ℂ) ^ 3 / (3 * Complex.sin (3 * (t : ℂ)) * (t : ℂ) ^ 2))
      (𝓝[≠] 0) (𝓝 (1 / 9 : ℂ)) := by
    have hq := (ht_sin1.pow 3).div (ht_sin3.const_mul 3) (by norm_num)
    rw [one_pow, show (3 : ℂ) * 3 = 9 by norm_num] at hq
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    simp only [Pi.div_apply]
    exact div_cube_div_const_mul_div _ _ _ 3 htc
  have ht_th1 : Filter.Tendsto (fun t : ℝ ↦ theta1 (t : ℂ) τ / (t : ℂ)) (𝓝[≠] 0)
      (𝓝 (2 * ModularForm.eta τ ^ 3)) := by
    have h := tendsto_div_id_nhdsNE_zero (theta1_zero τ) (differentiable_theta1 hτ 0).hasDerivAt
    rw [deriv_theta1_zero_eq_two_mul_eta_cube hτ] at h
    exact h.comp hofReal
  have ht_th3 : Filter.Tendsto (fun t : ℝ ↦ theta1 (3 * (t : ℂ)) (3 * τ) / (t : ℂ)) (𝓝[≠] 0)
      (𝓝 (6 * ModularForm.eta (3 * τ) ^ 3)) := by
    have hd : HasDerivAt (fun w : ℂ ↦ theta1 (3 * w) (3 * τ))
        (6 * ModularForm.eta (3 * τ) ^ 3) 0 := by
      have h := ((differentiable_theta1 h3τ (3 * 0)).hasDerivAt).comp 0
        ((hasDerivAt_id (0 : ℂ)).const_mul 3)
      rw [mul_zero, deriv_theta1_zero_eq_two_mul_eta_cube h3τ] at h
      simpa only [Function.comp_def, mul_one,
        show 2 * ModularForm.eta (3 * τ) ^ 3 * 3 = 6 * ModularForm.eta (3 * τ) ^ 3 by ring] using h
    exact (tendsto_div_id_nhdsNE_zero (by simp) hd).comp hofReal
  have heta3 : ModularForm.eta (3 * τ) ≠ 0 := eta_ne_zero h3τ
  have ht_rhs : Filter.Tendsto
      (fun t : ℝ ↦ theta1 (t : ℂ) τ ^ 3 / (12 * theta1 (3 * (t : ℂ)) (3 * τ) * (t : ℂ) ^ 2))
      (𝓝[≠] 0) (𝓝 (ModularForm.eta τ ^ 9 / (9 * ModularForm.eta (3 * τ) ^ 3))) := by
    have hden_ne : 12 * (6 * ModularForm.eta (3 * τ) ^ 3) ≠ 0 :=
      mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) (pow_ne_zero 3 heta3))
    have hq := (ht_th1.pow 3).div (ht_th3.const_mul 12) hden_ne
    have hlim : (2 * ModularForm.eta τ ^ 3) ^ 3 / (12 * (6 * ModularForm.eta (3 * τ) ^ 3)) =
        ModularForm.eta τ ^ 9 / (9 * ModularForm.eta (3 * τ) ^ 3) := by
      field_simp [heta3]; ring
    rw [hlim] at hq
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    simp only [Pi.div_apply]
    exact div_cube_div_const_mul_div _ _ _ 12 htc
  let f : ℝ → ℕ → ℂ := fun t n ↦
    (jacobiSym ((n + 1 : ℕ) : ℤ) 3 : ℂ) *
      (qParam τ ^ (n + 1) / (1 - qParam τ ^ (n + 1))) *
      (Complex.sin ((n + 1 : ℂ) * (t : ℂ)) / (t : ℂ)) ^ 2
  let g : ℕ → ℂ := fun n ↦
    (jacobiSym ((n + 1 : ℕ) : ℤ) 3 : ℂ) *
      (((n + 1 : ℕ) : ℂ) ^ 2 * qParam τ ^ (n + 1) / (1 - qParam τ ^ (n + 1)))
  let bound : ℕ → ℝ := fun n ↦
    ((n + 1 : ℕ) : ℝ) ^ 2 * ‖qParam τ‖ ^ (n + 1) / (1 - ‖qParam τ‖)
  have hsum_bound : Summable bound :=
    (summable_nat_add_one_sq_mul_geom hq0 hq).div_const (1 - ‖qParam τ‖)
  have hab : ∀ n : ℕ, Filter.Tendsto (fun t : ℝ ↦ f t n) (𝓝[≠] 0) (𝓝 (g n)) := by
    intro n
    have hd : HasDerivAt (fun w : ℂ ↦ Complex.sin ((n + 1 : ℂ) * w)) (n + 1 : ℂ) 0 := by
      have h := (Complex.hasDerivAt_sin ((n + 1 : ℂ) * 0)).comp 0
        ((hasDerivAt_id (0 : ℂ)).const_mul (n + 1 : ℂ))
      simpa only [Function.comp_def, mul_zero, mul_one, Complex.cos_zero, one_mul] using h
    have hts : Filter.Tendsto (fun t : ℝ ↦ Complex.sin ((n + 1 : ℂ) * (t : ℂ)) / (t : ℂ))
        (𝓝[≠] 0) (𝓝 (n + 1 : ℂ)) :=
      (tendsto_div_id_nhdsNE_zero (by simp) hd).comp hofReal
    have hlim : (jacobiSym ((n + 1 : ℕ) : ℤ) 3 : ℂ) *
        (qParam τ ^ (n + 1) / (1 - qParam τ ^ (n + 1))) * (n + 1 : ℂ) ^ 2 = g n := by
      dsimp only [g]; push_cast; ring
    simpa only [f, hlim] using (hts.pow 2).const_mul
      ((jacobiSym ((n + 1 : ℕ) : ℤ) 3 : ℂ) * (qParam τ ^ (n + 1) / (1 - qParam τ ^ (n + 1))))
  have hbound : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ n : ℕ, ‖f t n‖ ≤ bound n := by
    refine Filter.Eventually.of_forall fun t n ↦ ?_
    have h1q_le : 1 - ‖qParam τ‖ ≤ ‖1 - qParam τ ^ (n + 1)‖ := by
      have hpow_le : ‖qParam τ ^ (n + 1)‖ ≤ ‖qParam τ‖ := by
        rw [norm_pow, pow_succ']
        exact mul_le_of_le_one_right hq0 (pow_le_one₀ hq0 hq.le)
      have hrev := norm_sub_norm_le (1 : ℂ) (qParam τ ^ (n + 1))
      rw [norm_one] at hrev
      linarith
    have hq_div : ‖qParam τ ^ (n + 1) / (1 - qParam τ ^ (n + 1))‖ ≤
        ‖qParam τ‖ ^ (n + 1) / (1 - ‖qParam τ‖) := by
      rw [norm_div, norm_pow]
      exact div_le_div₀ (pow_nonneg hq0 _) le_rfl h1q h1q_le
    have hsin_le : ‖Complex.sin ((n + 1 : ℂ) * (t : ℂ)) / (t : ℂ)‖ ≤ ((n + 1 : ℕ) : ℝ) := by
      have hreal : Complex.sin ((n + 1 : ℂ) * (t : ℂ)) / (t : ℂ) =
          ((Real.sin (((n + 1 : ℕ) : ℝ) * t) / t : ℝ) : ℂ) := by
        push_cast; ring
      rw [hreal, Complex.norm_real, Real.norm_eq_abs, abs_div]
      by_cases ht0 : t = 0
      · subst ht0
        simp only [mul_zero, Real.sin_zero, abs_zero, div_zero]
        exact Nat.cast_nonneg _
      · have hle : |Real.sin (((n + 1 : ℕ) : ℝ) * t)| ≤ |((n + 1 : ℕ) : ℝ) * t| :=
          Real.abs_sin_le_abs
        rw [abs_mul,
          show |((n + 1 : ℕ) : ℝ)| = ((n + 1 : ℕ) : ℝ) from abs_of_nonneg (Nat.cast_nonneg _)]
          at hle
        exact (div_le_div_of_nonneg_right hle (abs_nonneg t)).trans_eq
          (mul_div_cancel_right₀ _ (abs_ne_zero.mpr ht0))
    have hsin_sq : ‖(Complex.sin ((n + 1 : ℂ) * (t : ℂ)) / (t : ℂ)) ^ 2‖ ≤
        ((n + 1 : ℕ) : ℝ) ^ 2 := by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hsin_le 2
    dsimp only [f, bound]
    rw [norm_mul, norm_mul]
    calc ‖(jacobiSym ((n + 1 : ℕ) : ℤ) 3 : ℂ)‖ *
          ‖qParam τ ^ (n + 1) / (1 - qParam τ ^ (n + 1))‖ *
          ‖(Complex.sin ((n + 1 : ℂ) * (t : ℂ)) / (t : ℂ)) ^ 2‖
        ≤ 1 * (‖qParam τ‖ ^ (n + 1) / (1 - ‖qParam τ‖)) * ((n + 1 : ℕ) : ℝ) ^ 2 := by
          gcongr
          exact norm_jacobiSym_le_one _ _
      _ = ((n + 1 : ℕ) : ℝ) ^ 2 * ‖qParam τ‖ ^ (n + 1) / (1 - ‖qParam τ‖) := by ring
  have ht_tsum := tendsto_tsum_of_dominated_convergence hsum_bound hab hbound
  have ht_diff := ht_lhs1.sub ht_tsum
  have hev_eq : (fun t : ℝ ↦
      Complex.sin (t : ℂ) ^ 3 / (3 * Complex.sin (3 * (t : ℂ)) * (t : ℂ) ^ 2) -
        ∑' n : ℕ, f t n) =ᶠ[𝓝[≠] 0]
      fun t : ℝ ↦ theta1 (t : ℂ) τ ^ 3 / (12 * theta1 (3 * (t : ℂ)) (3 * τ) * (t : ℂ) ^ 2) := by
    have hmem : Set.Ioo (-(Real.pi / 3)) (Real.pi / 3) ∈ 𝓝 (0 : ℝ) :=
      Ioo_mem_nhds (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hmem] with t ht0 ht_ioo
    have hsin3_r : Real.sin (3 * t) ≠ 0 := by
      intro h0
      obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h0
      have hk0 : k = 0 := by
        have hlt1 : -(Real.pi : ℝ) < (k : ℝ) * Real.pi := by linarith [ht_ioo.1]
        have hlt2 : (k : ℝ) * Real.pi < Real.pi := by linarith [ht_ioo.2]
        have h1 : (-1 : ℝ) * Real.pi < (k : ℝ) * Real.pi := by linarith
        have h2 : (k : ℝ) * Real.pi < 1 * Real.pi := by linarith
        have hk1 : (-1 : ℤ) < k := by exact_mod_cast lt_of_mul_lt_mul_right h1 Real.pi_pos.le
        have hk2 : k < (1 : ℤ) := by exact_mod_cast lt_of_mul_lt_mul_right h2 Real.pi_pos.le
        omega
      rw [hk0, Int.cast_zero, zero_mul] at hk
      exact ht0 (show t = 0 by linarith)
    have hsin3_c : Complex.sin (3 * (t : ℂ)) ≠ 0 := by
      rw [show 3 * (t : ℂ) = ((3 * t : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_sin]
      exact Complex.ofReal_ne_zero.mpr hsin3_r
    have him : |(t : ℂ).im| < Real.pi * τ.im := by
      simpa [abs_zero] using mul_pos Real.pi_pos hτ
    have hc := congrArg (fun u ↦ u / (t : ℂ) ^ 2) (carlitz_lambert_theta1_three hτ him hsin3_c)
    rw [sub_div, ← tsum_div_const] at hc
    have hsum_f : (∑' n : ℕ, (jacobiSym ((n + 1 : ℕ) : ℤ) 3 : ℂ) *
        (qParam τ ^ (n + 1) / (1 - qParam τ ^ (n + 1))) *
        Complex.sin ((n + 1 : ℂ) * (t : ℂ)) ^ 2 / (t : ℂ) ^ 2) = ∑' n : ℕ, f t n := by
      refine tsum_congr fun n ↦ ?_
      dsimp only [f]; ring
    rw [hsum_f] at hc
    simpa only [div_div] using hc
  have hlim_eq := tendsto_nhds_unique ht_diff (ht_rhs.congr' hev_eq.symm)
  have hmul := congrArg (fun u ↦ 9 * u) hlim_eq
  have h9r : 9 * (ModularForm.eta τ ^ 9 / (9 * ModularForm.eta (3 * τ) ^ 3)) =
      ModularForm.eta τ ^ 9 / ModularForm.eta (3 * τ) ^ 3 := by
    field_simp [heta3]
  rw [mul_sub, show (9 : ℂ) * (1 / 9) = 1 by norm_num, h9r] at hmul
  exact hmul

/-- The Glaisher--Ramanujan Eisenstein series
$a(\tau) = 1 + 6 \sum_{n=0}^\infty \left(\frac{n+1}{3}\right) \frac{q^{n+1}}{1 - q^{n+1}}$. -/
noncomputable def glaisherEisenstein (τ : ℂ) : ℂ :=
  1 + 6 * ∑' n : ℕ, (jacobiSym ((n + 1 : ℕ) : ℤ) 3 : ℂ) *
    (qParam τ ^ (n + 1) / (1 - qParam τ ^ (n + 1)))

/-- Defining Lambert series formula for `glaisherEisenstein`. -/
theorem glaisherEisenstein_def (τ : ℂ) :
    glaisherEisenstein τ =
      1 + 6 * ∑' n : ℕ, (jacobiSym ((n + 1 : ℕ) : ℤ) 3 : ℂ) *
        (qParam τ ^ (n + 1) / (1 - qParam τ ^ (n + 1))) := by
  rfl

/-- Evaluation of $\theta_1'(\pi/3 \mid \tau) / \theta_1(\pi/3 \mid \tau)$ in terms of
`glaisherEisenstein τ`: for $\mathrm{Im}\,\tau > 0$,
$$\frac{\theta_1'(\pi/3 \mid \tau)}{\theta_1(\pi/3 \mid \tau)} = \frac{1}{\sqrt{3}}\,a(\tau).$$ -/
theorem logDeriv_theta1_pi_div_three_eq_glaisherEisenstein {τ : ℂ} (hτ : 0 < τ.im) :
    deriv (fun w ↦ theta1 w τ) (Real.pi / 3) / theta1 (Real.pi / 3) τ =
      (1 / (Real.sqrt 3 : ℂ)) * glaisherEisenstein τ := by
  have hs_pi3 : Complex.sin (Real.pi / 3) ≠ 0 := by
    rw [complex_sin_pi_div_three]
    exact div_ne_zero
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))) two_ne_zero
  have him0 : |((Real.pi : ℂ) / 3).im| < Real.pi * τ.im := by
    simpa [abs_zero] using mul_pos Real.pi_pos hτ
  have hser := deriv_theta1_div_eq_cot_add_tsum hτ him0 hs_pi3
  have hsqrt3 : (Real.sqrt 3 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hs3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hcot : Complex.cos (Real.pi / 3) / Complex.sin (Real.pi / 3) = 1 / (Real.sqrt 3 : ℂ) := by
    rw [complex_cos_pi_div_three, complex_sin_pi_div_three]
    field_simp [hsqrt3]
  have htsum : (∑' n : ℕ, qParam τ ^ (n + 1) / (1 - qParam τ ^ (n + 1)) *
        Complex.sin (2 * (n + 1 : ℂ) * (Real.pi / 3))) =
      ((Real.sqrt 3 : ℂ) / 2) * ∑' n : ℕ, (jacobiSym ((n + 1 : ℕ) : ℤ) 3 : ℂ) *
        (qParam τ ^ (n + 1) / (1 - qParam τ ^ (n + 1))) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have harg : 2 * (n + 1 : ℂ) * ((Real.pi : ℂ) / 3) =
        2 * ((n + 1 : ℕ) : ℂ) * Real.pi / 3 := by push_cast; ring
    rw [harg, sin_third_root_jacobiSym (n + 1)]
    ring
  rw [hser, hcot, htsum, glaisherEisenstein_def]
  set S : ℂ := ∑' n : ℕ, (jacobiSym ((n + 1 : ℕ) : ℤ) 3 : ℂ) *
    (qParam τ ^ (n + 1) / (1 - qParam τ ^ (n + 1)))
  field_simp [hsqrt3]
  rw [hs3]
  ring

/-- Logarithmic-derivative decomposition of $\theta_1(z \mid \tau)^3 / \theta_1(3z \mid 3\tau)$
in terms of `glaisherEisenstein τ`: for $\mathrm{Im}\,\tau > 0$ and
$\theta_1(3z \mid 3\tau) \neq 0$,
$$\frac{2\,\theta_1(z \mid \tau)^3}{\sqrt{3}\,\theta_1(3z \mid 3\tau)}
  = -\frac{2}{\sqrt{3}}\,a(\tau)
  + \frac{\theta_1'(z + \pi/3 \mid \tau)}{\theta_1(z + \pi/3 \mid \tau)}
  - \frac{\theta_1'(z - \pi/3 \mid \tau)}{\theta_1(z - \pi/3 \mid \tau)}.$$ -/
theorem theta1_cube_div_theta1_three_mul_eq_glaisherEisenstein {z τ : ℂ} (hτ : 0 < τ.im)
    (hz : theta1 (3 * z) (3 * τ) ≠ 0) :
    2 * theta1 z τ ^ 3 / ((Real.sqrt 3 : ℂ) * theta1 (3 * z) (3 * τ)) =
      -(2 / (Real.sqrt 3 : ℂ)) * glaisherEisenstein τ +
        deriv (fun w ↦ theta1 w τ) (z + Real.pi / 3) / theta1 (z + Real.pi / 3) τ -
        deriv (fun w ↦ theta1 w τ) (z - Real.pi / 3) / theta1 (z - Real.pi / 3) τ := by
  rw [theta1_cube_div_theta1_three_mul_decomposition hτ hz,
    logDeriv_theta1_pi_div_three_eq_glaisherEisenstein hτ]
  ring

/-- Shifted cubic-theta decomposition at $z + \pi/3$: for $\mathrm{Im}\,\tau > 0$ and
$\theta_1(3z \mid 3\tau) \neq 0$,
$$\frac{2\,\theta_1(z + \pi/3 \mid \tau)^3}{\sqrt{3}\,\theta_1(3z \mid 3\tau)}
  = \frac{2}{\sqrt{3}}\,a(\tau)
  - \frac{\theta_1'(z - \pi/3 \mid \tau)}{\theta_1(z - \pi/3 \mid \tau)}
  + \frac{\theta_1'(z \mid \tau)}{\theta_1(z \mid \tau)}.$$ -/
theorem theta1_add_pi_div_three_cube_div_theta1_three_mul {z τ : ℂ} (hτ : 0 < τ.im)
    (hz : theta1 (3 * z) (3 * τ) ≠ 0) :
    2 * theta1 (z + Real.pi / 3) τ ^ 3 / ((Real.sqrt 3 : ℂ) * theta1 (3 * z) (3 * τ)) =
      (2 / (Real.sqrt 3 : ℂ)) * glaisherEisenstein τ -
        deriv (fun w ↦ theta1 w τ) (z - Real.pi / 3) / theta1 (z - Real.pi / 3) τ +
        deriv (fun w ↦ theta1 w τ) z / theta1 z τ := by
  have h3τ := im_three_mul hτ
  have hshift3 : theta1 (3 * (z + Real.pi / 3)) (3 * τ) = -theta1 (3 * z) (3 * τ) := by
    rw [show 3 * (z + Real.pi / 3) = 3 * z + Real.pi by ring, theta1_add_pi _ h3τ]
  have hz' : theta1 (3 * (z + Real.pi / 3)) (3 * τ) ≠ 0 := by
    rw [hshift3]; exact neg_ne_zero.mpr hz
  have h := theta1_cube_div_theta1_three_mul_eq_glaisherEisenstein hτ hz'
  have hper : deriv (fun w ↦ theta1 w τ) (z + Real.pi / 3 + Real.pi / 3) /
        theta1 (z + Real.pi / 3 + Real.pi / 3) τ =
      deriv (fun w ↦ theta1 w τ) (z - Real.pi / 3) / theta1 (z - Real.pi / 3) τ := by
    rw [show z + Real.pi / 3 + Real.pi / 3 = (z - Real.pi / 3) + Real.pi by ring,
      deriv_theta1_div_add_pi _ hτ]
  rw [hshift3, show z + Real.pi / 3 - Real.pi / 3 = z by ring, hper] at h
  have hneg := congrArg Neg.neg h
  have hlhs : -(2 * theta1 (z + Real.pi / 3) τ ^ 3 /
        ((Real.sqrt 3 : ℂ) * -theta1 (3 * z) (3 * τ))) =
      2 * theta1 (z + Real.pi / 3) τ ^ 3 / ((Real.sqrt 3 : ℂ) * theta1 (3 * z) (3 * τ)) := by
    ring
  rw [hlhs] at hneg
  linear_combination hneg

/-- Shifted cubic-theta decomposition at $z - \pi/3$: for $\mathrm{Im}\,\tau > 0$ and
$\theta_1(3z \mid 3\tau) \neq 0$,
$$\frac{2\,\theta_1(z - \pi/3 \mid \tau)^3}{\sqrt{3}\,\theta_1(3z \mid 3\tau)}
  = \frac{2}{\sqrt{3}}\,a(\tau)
  + \frac{\theta_1'(z + \pi/3 \mid \tau)}{\theta_1(z + \pi/3 \mid \tau)}
  - \frac{\theta_1'(z \mid \tau)}{\theta_1(z \mid \tau)}.$$ -/
theorem theta1_sub_pi_div_three_cube_div_theta1_three_mul {z τ : ℂ} (hτ : 0 < τ.im)
    (hz : theta1 (3 * z) (3 * τ) ≠ 0) :
    2 * theta1 (z - Real.pi / 3) τ ^ 3 / ((Real.sqrt 3 : ℂ) * theta1 (3 * z) (3 * τ)) =
      (2 / (Real.sqrt 3 : ℂ)) * glaisherEisenstein τ +
        deriv (fun w ↦ theta1 w τ) (z + Real.pi / 3) / theta1 (z + Real.pi / 3) τ -
        deriv (fun w ↦ theta1 w τ) z / theta1 z τ := by
  have hnz : theta1 (3 * (-z)) (3 * τ) ≠ 0 := by
    rw [mul_neg, theta1_neg]; exact neg_ne_zero.mpr hz
  have h := theta1_add_pi_div_three_cube_div_theta1_three_mul hτ hnz
  rw [show -z + Real.pi / 3 = -(z - Real.pi / 3) by ring,
    show -z - Real.pi / 3 = -(z + Real.pi / 3) by ring,
    mul_neg, theta1_neg, theta1_neg, deriv_theta1_div_neg, deriv_theta1_div_neg] at h
  have hlhs : 2 * (-theta1 (z - Real.pi / 3) τ) ^ 3 /
        ((Real.sqrt 3 : ℂ) * -theta1 (3 * z) (3 * τ)) =
      2 * theta1 (z - Real.pi / 3) τ ^ 3 / ((Real.sqrt 3 : ℂ) * theta1 (3 * z) (3 * τ)) := by
    ring
  rw [hlhs] at h
  linear_combination h

/-- **Glaisher--Ramanujan cubic theta identity**: for $\mathrm{Im}\,\tau > 0$ and all
$z \in \mathbb{C}$,
$$\theta_1\!\left(z + \frac{\pi}{3} \,\middle|\, \tau\right)^3
  + \theta_1\!\left(z - \frac{\pi}{3} \,\middle|\, \tau\right)^3
  - \theta_1(z \mid \tau)^3
  = 3\,a(\tau)\,\theta_1(3z \mid 3\tau).$$ -/
theorem theta1_cube_cubic_sum_eq_glaisherEisenstein_mul_theta1 (z : ℂ) {τ : ℂ}
    (hτ : 0 < τ.im) :
    theta1 (z + Real.pi / 3) τ ^ 3 + theta1 (z - Real.pi / 3) τ ^ 3 - theta1 z τ ^ 3 =
      3 * glaisherEisenstein τ * theta1 (3 * z) (3 * τ) := by
  have h3τ := im_three_mul hτ
  have hne : ∀ w : ℂ, theta1 (3 * w) (3 * τ) ≠ 0 →
      theta1 (w + Real.pi / 3) τ ^ 3 + theta1 (w - Real.pi / 3) τ ^ 3 - theta1 w τ ^ 3 =
        3 * glaisherEisenstein τ * theta1 (3 * w) (3 * τ) := by
    intro w hw
    have e1 := theta1_cube_div_theta1_three_mul_eq_glaisherEisenstein hτ hw
    have e2 := theta1_add_pi_div_three_cube_div_theta1_three_mul hτ hw
    have e3 := theta1_sub_pi_div_three_cube_div_theta1_three_mul hτ hw
    have hsqrt3 : (Real.sqrt 3 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
    set A : ℂ :=
      theta1 (w + Real.pi / 3) τ ^ 3 + theta1 (w - Real.pi / 3) τ ^ 3 - theta1 w τ ^ 3
    set B : ℂ := theta1 (3 * w) (3 * τ)
    have hcomb : 2 * A / ((Real.sqrt 3 : ℂ) * B) =
        6 / (Real.sqrt 3 : ℂ) * glaisherEisenstein τ := by
      dsimp only [A, B]
      linear_combination e2 + e3 - e1
    have hmul := congrArg (fun u ↦ (Real.sqrt 3 : ℂ) * B / 2 * u) hcomb
    field_simp [hsqrt3, hw] at hmul
    dsimp only [A, B] at hmul
    linear_combination hmul / 2
  let h : ℂ → ℂ := fun w ↦
    theta1 (w + Real.pi / 3) τ ^ 3 + theta1 (w - Real.pi / 3) τ ^ 3 - theta1 w τ ^ 3 -
      3 * glaisherEisenstein τ * theta1 (3 * w) (3 * τ)
  have hh_diff : Differentiable ℂ h :=
    ((((differentiable_theta1 hτ).comp (differentiable_id.add (differentiable_const _))).pow 3).add
      (((differentiable_theta1 hτ).comp
        (differentiable_id.sub (differentiable_const _))).pow 3)).sub
      ((differentiable_theta1 hτ).pow 3) |>.sub
      ((differentiable_const _).mul
        ((differentiable_theta1 h3τ).comp ((differentiable_const (3 : ℂ)).mul differentiable_id)))
  have hw0 : theta1 (3 * ((Real.pi : ℂ) / 6)) (3 * τ) ≠ 0 := by
    rw [show 3 * ((Real.pi : ℂ) / 6) = 0 + Real.pi / 2 by ring, theta1_add_pi_div_two_all]
    exact theta2_zero_ne_zero h3τ
  have hcont : Continuous fun w : ℂ ↦ theta1 (3 * w) (3 * τ) :=
    ((differentiable_theta1 h3τ).comp
      ((differentiable_const (3 : ℂ)).mul differentiable_id)).continuous
  have hev_h : h =ᶠ[𝓝 ((Real.pi : ℂ) / 6)] 0 := by
    filter_upwards [hcont.continuousAt.eventually_ne hw0] with w hw
    dsimp only [h]
    exact sub_eq_zero.mpr (hne w hw)
  have han : AnalyticOnNhd ℂ h Set.univ := fun w _ ↦ hh_diff.analyticAt w
  have hzero := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ ((Real.pi : ℂ) / 6)) hev_h (Set.mem_univ z)
  dsimp only [h] at hzero
  exact sub_eq_zero.mp hzero

end Papers.arxiv_2012_01670
