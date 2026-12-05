/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Dung Trinh, Khanh Duy Trinh, "Beta
   Laguerre processes in a high temperature regime", arXiv:2004.14613,
   https://arxiv.org/abs/2004.14613, DOI: https://doi.org/10.1016/j.spa.2021.03.002. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.DenjoyCarleman
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Moment ODE System, Exponential-Polynomial Solutions, and Carleman Bounds

This module formalizes the deterministic ODE machinery and moment bounds underlying the
high-temperature beta Laguerre empirical measure convergence analysis:

1. **First-order linear ODE lemmas** (`odeFirstOrderSol`, `hasDerivAt_odeFirstOrderSol`,
   `eq_odeFirstOrderSol_of_hasDerivAt`, `odeFirstOrderSol_mono_of_le`,
   `le_odeFirstOrderSol_of_hasDerivAt_le`, `errata_lem_ODE1_const_psi_false`,
   `odeFirstOrderSol_eq_sub_iterated_integral`, `odeConstForcingSol`,
   `sSup_odeFirstOrderSol_const_le`, `sSup_odeFirstOrderSol_const_eq`).
2. **Chebyshev's finite-sum moment inequality and logarithmic moment bound**
   (`finSum_pow_div_mul_le`, `log_one_add_le`, `empirical_log_one_add_le`,
   `integral_log_one_add_le`).
3. **Stationary moments and limiting moment ODE system** (`stationaryMoment`,
   `limitMomentForcing`, `limitMoment`, `hasDerivAt_limitMoment`, `hasDerivAt_limitMoment_succ`,
   `eq_limitMoment_of_ode`, `limitMomentCoeff`, `limitMomentCoeff_zero_eq_stationaryMoment`,
   `limitMoment_eq_sum_exp`, `tendsto_limitMoment_atTop`).
4. **Recursive upper bounds $\Lambda_k$ and Carleman condition H2** (`momentBoundSeq`,
   `limitMoment_le_momentBoundSeq`, `sSup_limitMoment_le_momentBoundSeq`,
   `SatisfiesMomentBoundCarleman`, `satisfiesMomentBoundCarleman_iff_carlemanSeries`,
   `satisfiesMomentBoundCarleman_one_one_const_one`,
   `not_satisfiesMomentBoundCarleman_one_one_four_pow_sq`,
   `not_summable_initial_of_satisfiesMomentBoundCarleman`,
   `not_summable_limitMoment_of_satisfiesMomentBoundCarleman`,
   `satisfiesCarlemanSeries_sqrt_initial`, `satisfiesCarlemanSeries_sqrt_limitMoment`).
5. **Explicit five-moment example ($\alpha = 1, c = 1, a_k = 1$) and discrepancy witnesses**
   (`limitMoment_one_one_const_one_1` through `limitMoment_one_one_const_one_5`,
   `stationaryMoment_one_one_four`, `errata_example_m4_constant_term_ne_96`).

## Source correspondence

- `main.tex` (`arXiv:2004.14613`):
  - Section 3.1, Equation (10) (lines 351–369): `momentBoundSeq`,
    `SatisfiesMomentBoundCarleman`, `not_summable_initial_of_satisfiesMomentBoundCarleman`,
    `satisfiesCarlemanSeries_sqrt_initial`, `log_one_add_le`, `empirical_log_one_add_le`,
    `integral_log_one_add_le`.
  - Section 3.3, Equation (12) and proof of Theorem 3.2 (lines 420–433, 545–550):
    `limitMoment`, `limitMomentForcing`, `hasDerivAt_limitMoment`, `eq_limitMoment_of_ode`,
    `odeFirstOrderSol_eq_sub_iterated_integral`, `finSum_pow_div_mul_le`.
  - Lemma 3.5 (lines 557–618): `stationaryMoment`, `limitMomentCoeff`,
    `limitMomentCoeff_zero_eq_stationaryMoment`, `limitMoment_eq_sum_exp`,
    `tendsto_limitMoment_atTop`, `limitMoment_le_momentBoundSeq`,
    `sSup_limitMoment_le_momentBoundSeq`.
  - Five-moment example (lines 620–627): `limitMoment_one_one_const_one_1`,
    `limitMoment_one_one_const_one_2`, `limitMoment_one_one_const_one_3`,
    `limitMoment_one_one_const_one_4`, `limitMoment_one_one_const_one_5`.
  - Proof of Theorem 3.6 (lines 638–644):
    `not_summable_limitMoment_of_satisfiesMomentBoundCarleman`,
    `satisfiesCarlemanSeries_sqrt_limitMoment`.
  - Lemma B.1 (lines 724–741): `odeFirstOrderSol`, `hasDerivAt_odeFirstOrderSol`,
    `eq_odeFirstOrderSol_of_hasDerivAt`, `odeFirstOrderSol_mono_of_le`,
    `le_odeFirstOrderSol_of_hasDerivAt_le`.
  - Lemma B.2 (lines 744–757): `odeConstForcingSol`, `odeFirstOrderSol_const_le_max`,
    `sSup_odeFirstOrderSol_const_le`, `sSup_odeFirstOrderSol_const_eq`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for details on two minor typographical notes:
1. `main.tex`, Section 3.3, line 625 (example for $\alpha = 1, c = 1, a_k = 1$): the constant
   term of $m_4(t)$ is printed as $96$, whereas the recurrence yields $C_{4,0} = 296$
   (formalized in `limitMoment_one_one_const_one_4`, `stationaryMoment_one_one_four`, and
   `errata_example_m4_constant_term_ne_96`).
2. `main.tex`, Appendix B, Lemma B.1, line 739: the initial condition for $\psi$ is printed as
   $\psi(t) = \phi_0$ instead of $\psi(0) = \phi_0$ (verified in
   `errata_lem_ODE1_const_psi_false` and formalized with $\phi_0 \le \psi_0$ in
   `odeFirstOrderSol_mono_of_le`).
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2004_14613

/-! ### Section 1: First-Order Linear ODE Lemmas -/

section FirstOrderODE

/-- Explicit variation-of-constants solution to $\phi'(t) = -k \phi(t) + F(t)$ with
$\phi(0) = \phi_0$:
$$\phi(t) = \left(\phi_0 + \int_0^t F(s) e^{k s}\,ds\right) e^{-k t}.$$ -/
noncomputable def odeFirstOrderSol (k φ₀ : ℝ) (F : ℝ → ℝ) (t : ℝ) : ℝ :=
  (φ₀ + ∫ s in (0 : ℝ)..t, F s * Real.exp (k * s)) * Real.exp (-k * t)

/-- Definitional unfolding of `odeFirstOrderSol`. -/
lemma odeFirstOrderSol_def (k φ₀ : ℝ) (F : ℝ → ℝ) :
    odeFirstOrderSol k φ₀ F =
      fun t ↦ (φ₀ + ∫ s in (0 : ℝ)..t, F s * Real.exp (k * s)) * Real.exp (-k * t) := rfl

@[simp, grind =]
lemma odeFirstOrderSol_apply (k φ₀ : ℝ) (F : ℝ → ℝ) (t : ℝ) :
    odeFirstOrderSol k φ₀ F t =
      (φ₀ + ∫ s in (0 : ℝ)..t, F s * Real.exp (k * s)) * Real.exp (-k * t) := rfl

lemma odeFirstOrderSol_zero (k φ₀ : ℝ) (F : ℝ → ℝ) :
    odeFirstOrderSol k φ₀ F 0 = φ₀ := by simp

private lemma exp_mul_exp_neg_mul (k t : ℝ) :
    Real.exp (k * t) * Real.exp (-k * t) = 1 := by
  rw [← Real.exp_add]; ring_nf; exact Real.exp_zero

private lemma hasDerivAt_integral_mul_exp {F : ℝ → ℝ} (hF : Continuous F) (k t : ℝ) :
    HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..x, F s * Real.exp (k * s))
      (F t * Real.exp (k * t)) t := by
  have hg : Continuous (fun s ↦ F s * Real.exp (k * s)) :=
    hF.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  exact intervalIntegral.integral_hasDerivAt_right
    (hg.intervalIntegrable 0 t) (hg.stronglyMeasurableAtFilter volume (𝓝 t)) hg.continuousAt

private lemma hasDerivAt_exp_mul (a t : ℝ) :
    HasDerivAt (fun x ↦ Real.exp (a * x)) (a * Real.exp (a * t)) t := by
  simpa [mul_comm] using ((hasDerivAt_id t).const_mul a).exp

/-- The variation-of-constants function `odeFirstOrderSol k φ₀ F` satisfies the linear ODE
$\phi'(t) = -k \phi(t) + F(t)$ at every $t \in \mathbb{R}$ whenever $F$ is continuous. -/
theorem hasDerivAt_odeFirstOrderSol {F : ℝ → ℝ} (hF : Continuous F) (k φ₀ t : ℝ) :
    HasDerivAt (odeFirstOrderSol k φ₀ F) (-k * odeFirstOrderSol k φ₀ F t + F t) t := by
  have h1 : HasDerivAt (fun x ↦ φ₀ + ∫ s in (0 : ℝ)..x, F s * Real.exp (k * s))
      (F t * Real.exp (k * t)) t := by
    simpa using (hasDerivAt_integral_mul_exp hF k t).const_add φ₀
  have hmul : HasDerivAt (odeFirstOrderSol k φ₀ F)
      (F t * Real.exp (k * t) * Real.exp (-k * t) +
        (φ₀ + ∫ s in (0 : ℝ)..t, F s * Real.exp (k * s)) * (-k * Real.exp (-k * t))) t :=
    h1.mul (hasDerivAt_exp_mul (-k) t)
  refine hmul.congr_deriv ?_
  rw [odeFirstOrderSol_apply, mul_assoc (F t), exp_mul_exp_neg_mul]
  ring

/-- For any continuous forcing $F$, `odeFirstOrderSol k φ₀ F` is continuous on $\mathbb{R}$. -/
theorem continuous_odeFirstOrderSol {F : ℝ → ℝ} (hF : Continuous F) (k φ₀ : ℝ) :
    Continuous (odeFirstOrderSol k φ₀ F) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_odeFirstOrderSol hF k φ₀ t).continuousAt

/-- Uniqueness of the first-order linear IVP $\phi'(t) = -k \phi(t) + F(t)$, $\phi(0) = \phi_0$
on $\mathbb{R}$ for continuous forcing $F$. -/
theorem eq_odeFirstOrderSol_of_hasDerivAt {F φ : ℝ → ℝ} {k φ₀ : ℝ}
    (hF : Continuous F) (hφ : ∀ t : ℝ, HasDerivAt φ (-k * φ t + F t) t) (h0 : φ 0 = φ₀) :
    ∀ t : ℝ, φ t = odeFirstOrderSol k φ₀ F t := by
  let g : ℝ → ℝ := fun t ↦
    φ t * Real.exp (k * t) - (φ₀ + ∫ s in (0 : ℝ)..t, F s * Real.exp (k * s))
  have hg_deriv : ∀ t : ℝ, HasDerivAt g 0 t := fun t ↦ by
    have h1 : HasDerivAt (fun x ↦ φ x * Real.exp (k * x)) (F t * Real.exp (k * t)) t :=
      ((hφ t).mul (hasDerivAt_exp_mul k t)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x ↦ φ₀ + ∫ s in (0 : ℝ)..x, F s * Real.exp (k * s))
        (F t * Real.exp (k * t)) t := by
      simpa using (hasDerivAt_integral_mul_exp hF k t).const_add φ₀
    exact (h1.fun_sub h2).congr_deriv (sub_self _)
  have hg_const : ∀ t : ℝ, g t = g 0 := fun t ↦
    is_const_of_deriv_eq_zero (fun x ↦ (hg_deriv x).differentiableAt)
      (fun x ↦ (hg_deriv x).deriv) t 0
  intro t
  have hgt : g t = 0 := by rw [hg_const t]; simp [g, h0]
  have hmul : φ t * Real.exp (k * t) = φ₀ + ∫ s in (0 : ℝ)..t, F s * Real.exp (k * s) :=
    sub_eq_zero.mp hgt
  rw [odeFirstOrderSol_apply, ← hmul, mul_assoc, exp_mul_exp_neg_mul, mul_one]

/-- Comparison principle for `odeFirstOrderSol`: if $F(t) \le G(t)$ for all $t \ge 0$ and
$\phi_0 \le \psi_0$, then `odeFirstOrderSol k φ₀ F t ≤ odeFirstOrderSol k ψ₀ G t` for all
$t \ge 0$. -/
theorem odeFirstOrderSol_mono_of_le {F G : ℝ → ℝ} {k φ₀ ψ₀ : ℝ}
    (hF : Continuous F) (hG : Continuous G) (hFG : ∀ t ≥ 0, F t ≤ G t) (h0 : φ₀ ≤ ψ₀) :
    ∀ t ≥ 0, odeFirstOrderSol k φ₀ F t ≤ odeFirstOrderSol k ψ₀ G t := by
  intro t ht
  simp only [odeFirstOrderSol_apply]
  have hF_int : IntervalIntegrable (fun s ↦ F s * Real.exp (k * s)) volume 0 t :=
    (hF.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 t
  have hG_int : IntervalIntegrable (fun s ↦ G s * Real.exp (k * s)) volume 0 t :=
    (hG.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 t
  have hint := intervalIntegral.integral_mono_on ht hF_int hG_int fun s hs ↦
    mul_le_mul_of_nonneg_right (hFG s hs.1) (Real.exp_pos _).le
  exact mul_le_mul_of_nonneg_right (add_le_add h0 hint) (Real.exp_pos _).le

/-- Differential-inequality comparison principle on $[0, \infty)$: if $\phi$ has derivative $\phi'$
on $[0, \infty)$ satisfying $\phi'(t) \le -k \phi(t) + G(t)$ and $\phi(0) \le \phi_0$, then
$\phi(t) \le \mathrm{odeFirstOrderSol}\,k\,\phi_0\,G\,t$ for all $t \ge 0$. -/
theorem le_odeFirstOrderSol_of_hasDerivAt_le {G φ φ' : ℝ → ℝ} {k φ₀ : ℝ}
    (hG : Continuous G) (hφ : ∀ t ≥ 0, HasDerivAt φ (φ' t) t)
    (hle : ∀ t ≥ 0, φ' t ≤ -k * φ t + G t) (h0 : φ 0 ≤ φ₀) :
    ∀ t ≥ 0, φ t ≤ odeFirstOrderSol k φ₀ G t := by
  let h : ℝ → ℝ := fun t ↦
    φ t * Real.exp (k * t) - (φ₀ + ∫ s in (0 : ℝ)..t, G s * Real.exp (k * s))
  let h' : ℝ → ℝ := fun t ↦ (φ' t + k * φ t - G t) * Real.exp (k * t)
  have hh_deriv : ∀ t ≥ 0, HasDerivAt h (h' t) t := fun t ht ↦ by
    have h1 : HasDerivAt (fun x ↦ φ x * Real.exp (k * x))
        ((φ' t + k * φ t) * Real.exp (k * t)) t :=
      ((hφ t ht).mul (hasDerivAt_exp_mul k t)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x ↦ φ₀ + ∫ s in (0 : ℝ)..x, G s * Real.exp (k * s))
        (G t * Real.exp (k * t)) t := by
      simpa using (hasDerivAt_integral_mul_exp hG k t).const_add φ₀
    exact (h1.fun_sub h2).congr_deriv (by simp only [h']; ring)
  have hanti : AntitoneOn h (Ici (0 : ℝ)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := h') (convex_Ici (0 : ℝ))
      (fun x hx ↦ (hh_deriv x hx).continuousAt.continuousWithinAt) ?_ ?_
    · intro x hx
      rw [interior_Ici] at hx
      exact (hh_deriv x (le_of_lt hx)).hasDerivWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hle x (le_of_lt hx)]) (Real.exp_pos _).le
  intro t ht
  have hle_mul : φ t * Real.exp (k * t) ≤ φ₀ + ∫ s in (0 : ℝ)..t, G s * Real.exp (k * s) :=
    sub_nonpos.mp ((hanti le_rfl ht ht).trans (by simp [h, h0]))
  have hscaled := mul_le_mul_of_nonneg_right hle_mul (Real.exp_pos (-k * t)).le
  rw [odeFirstOrderSol_apply]
  calc
    φ t = φ t * (Real.exp (k * t) * Real.exp (-k * t)) := by rw [exp_mul_exp_neg_mul, mul_one]
    _ = φ t * Real.exp (k * t) * Real.exp (-k * t) := by ring
    _ ≤ (φ₀ + ∫ s in (0 : ℝ)..t, G s * Real.exp (k * s)) * Real.exp (-k * t) := hscaled

/-- Integration-by-parts reformulation of `odeFirstOrderSol`: for any continuous $F$,
$$a e^{-kt} + \int_0^t F(s)\,ds - k \left(\int_0^t \left(\int_0^s F(\tau)\,d\tau\right)
e^{ks}\,ds\right) e^{-kt} = \mathrm{odeFirstOrderSol}\,k\,a\,F\,t.$$ -/
theorem odeFirstOrderSol_eq_sub_iterated_integral {F : ℝ → ℝ} (hF : Continuous F)
    (k a t : ℝ) :
    a * Real.exp (-k * t) + (∫ s in (0 : ℝ)..t, F s) -
        k * (∫ s in (0 : ℝ)..t, (∫ τ in (0 : ℝ)..s, F τ) * Real.exp (k * s)) *
          Real.exp (-k * t) =
      odeFirstOrderSol k a F t := by
  let Φ : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, F τ
  have hΦ_deriv : ∀ s : ℝ, HasDerivAt Φ (F s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right
      (hF.intervalIntegrable 0 s) (hF.stronglyMeasurableAtFilter volume (𝓝 s)) hF.continuousAt
  have hΦ_cont : Continuous Φ :=
    continuous_iff_continuousAt.mpr fun s ↦ (hΦ_deriv s).continuousAt
  have hprod_deriv : ∀ s : ℝ, HasDerivAt (fun x ↦ Φ x * Real.exp (k * x))
      (F s * Real.exp (k * s) + k * (Φ s * Real.exp (k * s))) s := fun s ↦
    ((hΦ_deriv s).mul (hasDerivAt_exp_mul k s)).congr_deriv (by ring)
  have hexp_cont : Continuous (fun s : ℝ ↦ Real.exp (k * s)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have h1_int : IntervalIntegrable (fun s ↦ F s * Real.exp (k * s)) volume 0 t :=
    (hF.mul hexp_cont).intervalIntegrable 0 t
  have h2_int : IntervalIntegrable (fun s ↦ k * (Φ s * Real.exp (k * s))) volume 0 t :=
    (continuous_const.mul (hΦ_cont.mul hexp_cont)).intervalIntegrable 0 t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hprod_deriv s) (h1_int.add h2_int)
  rw [intervalIntegral.integral_add h1_int h2_int, intervalIntegral.integral_const_mul] at hftc
  have hΦ0 : Φ 0 = 0 := intervalIntegral.integral_same
  rw [hΦ0, zero_mul, sub_zero] at hftc
  have hint_eq : ∫ s in (0 : ℝ)..t, F s * Real.exp (k * s) =
      Φ t * Real.exp (k * t) - k * ∫ s in (0 : ℝ)..t, Φ s * Real.exp (k * s) := by linarith
  rw [odeFirstOrderSol_apply, hint_eq]
  calc
    a * Real.exp (-k * t) + Φ t -
        k * (∫ s in (0 : ℝ)..t, Φ s * Real.exp (k * s)) * Real.exp (-k * t)
      = a * Real.exp (-k * t) + Φ t * (Real.exp (k * t) * Real.exp (-k * t)) -
          k * (∫ s in (0 : ℝ)..t, Φ s * Real.exp (k * s)) * Real.exp (-k * t) := by
        rw [exp_mul_exp_neg_mul, mul_one]
    _ = (a + (Φ t * Real.exp (k * t) - k * ∫ s in (0 : ℝ)..t, Φ s * Real.exp (k * s))) *
          Real.exp (-k * t) := by ring

/-- Explicit closed form for constant forcing $F \equiv k D$:
$\mathrm{odeFirstOrderSol}\,k\,C\,(\text{const}\,(k D))\,t = D(1 - e^{-kt}) + C e^{-kt}$
for all $k, C, D, t \in \mathbb{R}$. -/
theorem odeConstForcingSol (k C D t : ℝ) :
    odeFirstOrderSol k C (fun _ ↦ k * D) t =
      D * (1 - Real.exp (-k * t)) + C * Real.exp (-k * t) := by
  have hderiv : ∀ s : ℝ, HasDerivAt (fun x ↦ D * Real.exp (k * x))
      ((k * D) * Real.exp (k * s)) s := fun s ↦
    ((hasDerivAt_exp_mul k s).const_mul D).congr_deriv (by ring)
  have hint_cont : Continuous (fun s ↦ (k * D) * Real.exp (k * s)) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hderiv s) (hint_cont.intervalIntegrable 0 t)
  simp only [mul_zero, Real.exp_zero, mul_one] at hftc
  rw [odeFirstOrderSol_apply, hftc]
  calc
    (C + (D * Real.exp (k * t) - D)) * Real.exp (-k * t)
      = D * (Real.exp (k * t) * Real.exp (-k * t)) - D * Real.exp (-k * t) +
          C * Real.exp (-k * t) := by ring
    _ = D * (1 - Real.exp (-k * t)) + C * Real.exp (-k * t) := by
        rw [exp_mul_exp_neg_mul]; ring

/-- Pointwise upper bound for constant forcing: when $k \ge 0$ and $t \ge 0$,
$\mathrm{odeFirstOrderSol}\,k\,C\,(\text{const}\,(k D))\,t \le \max(C, D)$. -/
theorem odeFirstOrderSol_const_le_max {k : ℝ} (hk : 0 ≤ k) (C D : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    odeFirstOrderSol k C (fun _ ↦ k * D) t ≤ max C D := by
  rw [odeConstForcingSol]
  have hexp_le : Real.exp (-k * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h1 := mul_le_mul_of_nonneg_right (le_max_right C D) (sub_nonneg.mpr hexp_le)
  have h2 := mul_le_mul_of_nonneg_right (le_max_left C D) (Real.exp_pos (-k * t)).le
  linarith

/-- The trajectory of `odeFirstOrderSol k C (fun _ ↦ k * D)` on $[0, \infty)$ is bounded above
whenever $k \ge 0$. -/
theorem bddAbove_image_odeFirstOrderSol_const {k : ℝ} (hk : 0 ≤ k) (C D : ℝ) :
    BddAbove (odeFirstOrderSol k C (fun _ ↦ k * D) '' Ici (0 : ℝ)) :=
  ⟨max C D, by rintro y ⟨t, ht, rfl⟩; exact odeFirstOrderSol_const_le_max hk C D ht⟩

/-- Supremum upper bound for constant forcing: when $k \ge 0$,
$\sup_{t \ge 0} \mathrm{odeFirstOrderSol}\,k\,C\,(\text{const}\,(k D))\,t \le \max(C, D)$. -/
theorem sSup_odeFirstOrderSol_const_le {k : ℝ} (hk : 0 ≤ k) (C D : ℝ) :
    sSup (odeFirstOrderSol k C (fun _ ↦ k * D) '' Ici (0 : ℝ)) ≤ max C D := by
  refine csSup_le (Set.Nonempty.image _ ⟨0, le_rfl⟩) ?_
  rintro y ⟨t, ht, rfl⟩
  exact odeFirstOrderSol_const_le_max hk C D ht

/-- Exact supremum for strictly positive decay rate $k > 0$:
$\sup_{t \ge 0} \mathrm{odeFirstOrderSol}\,k\,C\,(\text{const}\,(k D))\,t = \max(C, D)$. -/
theorem sSup_odeFirstOrderSol_const_eq {k : ℝ} (hk : 0 < k) (C D : ℝ) :
    sSup (odeFirstOrderSol k C (fun _ ↦ k * D) '' Ici (0 : ℝ)) = max C D := by
  have hbdd := bddAbove_image_odeFirstOrderSol_const hk.le C D
  refine le_antisymm (sSup_odeFirstOrderSol_const_le hk.le C D) (max_le ?_ ?_)
  · exact le_csSup hbdd ⟨0, le_rfl, odeFirstOrderSol_zero k C _⟩
  · have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-k * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hk) tendsto_id)
    have htend : Tendsto (odeFirstOrderSol k C (fun _ ↦ k * D)) atTop (𝓝 D) := by
      rw [show odeFirstOrderSol k C (fun _ ↦ k * D) =
          fun t ↦ D * (1 - Real.exp (-k * t)) + C * Real.exp (-k * t) from
        funext (odeConstForcingSol k C D)]
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub hexp).const_mul D).add
        (hexp.const_mul C)
    exact le_of_tendsto htend <|
      Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ le_csSup hbdd ⟨t, ht, rfl⟩⟩

end FirstOrderODE

/-! ### Section 2: Empirical Moment Chebyshev Inequality and Logarithmic Bound -/

section EmpiricalMomentInequalities

/-- Finite-sum Chebyshev inequality for empirical power moments of nonnegative values:
for $N > 0$ and $x_r \ge 0$,
$$\left(\frac{1}{N} \sum_{r=1}^N x_r^i\right) \left(\frac{1}{N} \sum_{r=1}^N x_r^j\right)
  \le \frac{1}{N} \sum_{r=1}^N x_r^{i + j}.$$ -/
theorem finSum_pow_div_mul_le {N : ℕ} (hN : 0 < N) {x : Fin N → ℝ} (hx : ∀ r, 0 ≤ x r)
    (i j : ℕ) :
    ((∑ r : Fin N, x r ^ i) / (N : ℝ)) * ((∑ r : Fin N, x r ^ j) / (N : ℝ)) ≤
      (∑ r : Fin N, x r ^ (i + j)) / (N : ℝ) := by
  have hmono : Monovary (fun r : Fin N ↦ x r ^ i) (fun r : Fin N ↦ x r ^ j) := fun a b hab ↦ by
    have hle : x a ≤ x b := by
      by_contra hlt
      exact not_le_of_gt hab (pow_le_pow_left₀ (hx b) (le_of_not_ge hlt) j)
    exact pow_le_pow_left₀ (hx a) hle i
  have hcheb := hmono.sum_mul_sum_le_card_mul_sum
  simp only [Fintype.card_fin, ← pow_add] at hcheb
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hN_pos hN_pos) hN_pos]
  calc
    (∑ r : Fin N, x r ^ i) * (∑ r : Fin N, x r ^ j) * (N : ℝ)
      ≤ (N : ℝ) * (∑ r : Fin N, x r ^ (i + j)) * (N : ℝ) :=
        mul_le_mul_of_nonneg_right hcheb hN_pos.le
    _ = (∑ r : Fin N, x r ^ (i + j)) * ((N : ℝ) * (N : ℝ)) := by ring

/-- Elementary logarithmic bound $\log(1 + x) \le x$ for all $x > -1$ (in particular $x \ge 0$). -/
theorem log_one_add_le {x : ℝ} (hx : -1 < x) : Real.log (1 + x) ≤ x := by
  linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + x)]

/-- Empirical logarithmic moment bound: for $N > 0$ and $x_r \ge 0$,
$\frac{1}{N} \sum_{r=1}^N \log(1 + x_r) \le \frac{1}{N} \sum_{r=1}^N x_r$. -/
theorem empirical_log_one_add_le {N : ℕ} (hN : 0 < N) {x : Fin N → ℝ} (hx : ∀ r, 0 ≤ x r) :
    (∑ r : Fin N, Real.log (1 + x r)) / (N : ℝ) ≤ (∑ r : Fin N, x r) / (N : ℝ) :=
  div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun r _ ↦ log_one_add_le (by linarith [hx r]))
    (Nat.cast_pos.mpr hN).le

/-- Measure-theoretic logarithmic moment bound: if $\mu$ is supported a.e. on $[0, \infty)$ with
integrable first moment, then $\int \log(1 + x)\,d\mu(x) \le \int x\,d\mu(x)$. -/
theorem integral_log_one_add_le {μ : Measure ℝ}
    (hint : Integrable (fun x : ℝ ↦ x) μ) (hnn : ∀ᵐ x ∂μ, 0 ≤ x) :
    ∫ x : ℝ, Real.log (1 + x) ∂μ ≤ ∫ x : ℝ, x ∂μ := by
  have hlog_int : Integrable (fun x : ℝ ↦ Real.log (1 + x)) μ := by
    refine hint.mono'
      (Real.measurable_log.comp (measurable_const.add measurable_id)).aestronglyMeasurable ?_
    filter_upwards [hnn] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith))]
    exact log_one_add_le (by linarith)
  refine integral_mono_ae hlog_int hint ?_
  filter_upwards [hnn] with x hx
  exact log_one_add_le (by linarith)

end EmpiricalMomentInequalities

/-! ### Section 3: Stationary Moments and Limiting Moment ODE System -/

section LimitMomentODE

/-- Stationary moments $C_{k,0}$ of the limiting beta Laguerre ensemble $\nu_{\alpha, c}$, defined
by the self-convolutive recurrence $C_{0,0} = 1$ and
$$C_{k+1, 0} = (\alpha + k) C_{k, 0} + c \sum_{i = 0}^{k} C_{i, 0} C_{k - i, 0}.$$ -/
def stationaryMoment (α c : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 =>
    (α + (k : ℝ)) * stationaryMoment α c k +
      c * ∑ i : Fin (k + 1), stationaryMoment α c i.1 * stationaryMoment α c (k - i.1)
termination_by k => k
decreasing_by all_goals omega

@[simp, grind =]
lemma stationaryMoment_zero (α c : ℝ) : stationaryMoment α c 0 = 1 := by
  rw [stationaryMoment]

@[simp, grind =]
lemma stationaryMoment_succ (α c : ℝ) (k : ℕ) :
    stationaryMoment α c (k + 1) =
      (α + (k : ℝ)) * stationaryMoment α c k +
        c * ∑ i ∈ Finset.range (k + 1), stationaryMoment α c i * stationaryMoment α c (k - i) := by
  rw [stationaryMoment,
    Fin.sum_univ_eq_sum_range (fun i ↦ stationaryMoment α c i * stationaryMoment α c (k - i))]

/-- Nonnegativity of `stationaryMoment α c k` for $\alpha \ge 0$ and $c \ge 0$. -/
theorem stationaryMoment_nonneg {α c : ℝ} (hα : 0 ≤ α) (hc : 0 ≤ c) :
    ∀ k : ℕ, 0 ≤ stationaryMoment α c k := fun k ↦ by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [stationaryMoment_succ]
      refine add_nonneg (mul_nonneg (by positivity) (ih k (Nat.lt_succ_self k)))
        (mul_nonneg hc (Finset.sum_nonneg fun i hi ↦ ?_))
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      exact mul_nonneg (ih i (by omega)) (ih (k - i) (by omega))

/-- Strict positivity of `stationaryMoment α c k` for $\alpha > 0$ and $c \ge 0$. -/
theorem stationaryMoment_pos {α c : ℝ} (hα : 0 < α) (hc : 0 ≤ c) :
    ∀ k : ℕ, 0 < stationaryMoment α c k := fun k ↦ by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [stationaryMoment_succ]
      have h1 : 0 < (α + (k : ℝ)) * stationaryMoment α c k :=
        mul_pos (by positivity) (ih k (Nat.lt_succ_self k))
      have h2 : 0 ≤ c * ∑ i ∈ Finset.range (k + 1),
          stationaryMoment α c i * stationaryMoment α c (k - i) :=
        mul_nonneg hc <| Finset.sum_nonneg fun i hi ↦ by
          have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          exact mul_nonneg (ih i (by omega)).le (ih (k - i) (by omega)).le
      linarith

/-- Limiting $k$-th moment process $m_k(t)$ solving the inductive ODE system with initial values
$m_0 \equiv 1$ and $m_k(0) = a_k$ ($k \ge 1$). -/
noncomputable def limitMoment (α c : ℝ) (a : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | k + 1, t =>
    odeFirstOrderSol ((k + 1 : ℕ) : ℝ) (a (k + 1))
      (fun s ↦ ((k + 1 : ℕ) : ℝ) * ((α + (k : ℝ)) * limitMoment α c a k s +
        c * ∑ i : Fin (k + 1),
          limitMoment α c a i.1 s * limitMoment α c a (k - i.1) s)) t
termination_by k => k
decreasing_by all_goals omega

/-- Inhomogeneous forcing term $F_k(t)$ in the $k$-th limiting moment ODE
$m_k'(t) = -k m_k(t) + F_k(t)$. -/
noncomputable def limitMomentForcing (α c : ℝ) (a : ℕ → ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | k + 1, t =>
    ((k + 1 : ℕ) : ℝ) * ((α + (k : ℝ)) * limitMoment α c a k t +
      c * ∑ i ∈ Finset.range (k + 1),
        limitMoment α c a i t * limitMoment α c a (k - i) t)

@[simp, grind =]
lemma limitMomentForcing_zero (α c : ℝ) (a : ℕ → ℝ) (t : ℝ) :
    limitMomentForcing α c a 0 t = 0 := rfl

@[simp, grind =]
lemma limitMomentForcing_succ (α c : ℝ) (a : ℕ → ℝ) (k : ℕ) (t : ℝ) :
    limitMomentForcing α c a (k + 1) t =
      ((k + 1 : ℕ) : ℝ) * ((α + (k : ℝ)) * limitMoment α c a k t +
        c * ∑ i ∈ Finset.range (k + 1),
          limitMoment α c a i t * limitMoment α c a (k - i) t) := rfl

@[simp, grind =]
lemma limitMoment_zero (α c : ℝ) (a : ℕ → ℝ) (t : ℝ) :
    limitMoment α c a 0 t = 1 := by rw [limitMoment]

/-- Recursive variation-of-constants equation for `limitMoment α c a (k + 1)`. -/
lemma limitMoment_succ (α c : ℝ) (a : ℕ → ℝ) (k : ℕ) (t : ℝ) :
    limitMoment α c a (k + 1) t =
      odeFirstOrderSol ((k + 1 : ℕ) : ℝ) (a (k + 1)) (limitMomentForcing α c a (k + 1)) t := by
  rw [limitMoment]
  congr 1
  ext s
  rw [limitMomentForcing_succ,
    Fin.sum_univ_eq_sum_range (fun i ↦ limitMoment α c a i s * limitMoment α c a (k - i) s)]

lemma limitMoment_zero_time (α c : ℝ) (a : ℕ → ℝ) (k : ℕ) :
    limitMoment α c a (k + 1) 0 = a (k + 1) := by
  rw [limitMoment_succ, odeFirstOrderSol_zero]

/-- Each limiting moment function $t \mapsto m_k(t)$ is continuous on $\mathbb{R}$. -/
theorem continuous_limitMoment (α c : ℝ) (a : ℕ → ℝ) :
    ∀ k : ℕ, Continuous (limitMoment α c a k) := fun k ↦ by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      rw [show limitMoment α c a 0 = fun _ ↦ 1 from funext (limitMoment_zero α c a)]
      exact continuous_const
    | succ k =>
      have hF : Continuous (limitMomentForcing α c a (k + 1)) :=
        continuous_const.mul ((continuous_const.mul (ih k (Nat.lt_succ_self k))).add
          (continuous_const.mul (continuous_finsetSum _ fun i hi ↦ by
            have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            exact (ih i (by omega)).mul (ih (k - i) (by omega)))))
      rw [show limitMoment α c a (k + 1) =
          odeFirstOrderSol ((k + 1 : ℕ) : ℝ) (a (k + 1)) (limitMomentForcing α c a (k + 1)) from
        funext (limitMoment_succ α c a k)]
      exact continuous_odeFirstOrderSol hF _ _

/-- Each forcing function $t \mapsto F_k(t)$ is continuous on $\mathbb{R}$. -/
theorem continuous_limitMomentForcing (α c : ℝ) (a : ℕ → ℝ) :
    ∀ k : ℕ, Continuous (limitMomentForcing α c a k)
  | 0 => continuous_const
  | k + 1 =>
    continuous_const.mul ((continuous_const.mul (continuous_limitMoment α c a k)).add
      (continuous_const.mul (continuous_finsetSum _ fun i _ ↦
        (continuous_limitMoment α c a i).mul (continuous_limitMoment α c a (k - i)))))

/-- The limiting moment functions satisfy the linear ODE
$m_k'(t) = -k m_k(t) + F_k(t)$ for every $k \in \mathbb{N}$ and $t \in \mathbb{R}$. -/
theorem hasDerivAt_limitMoment (α c : ℝ) (a : ℕ → ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (limitMoment α c a k)
      (-(k : ℝ) * limitMoment α c a k t + limitMomentForcing α c a k t) t := by
  cases k with
  | zero =>
    rw [show limitMoment α c a 0 = fun _ ↦ 1 from funext (limitMoment_zero α c a)]
    simpa using hasDerivAt_const t (1 : ℝ)
  | succ k =>
    rw [show limitMoment α c a (k + 1) =
        odeFirstOrderSol ((k + 1 : ℕ) : ℝ) (a (k + 1)) (limitMomentForcing α c a (k + 1)) from
      funext (limitMoment_succ α c a k)]
    exact hasDerivAt_odeFirstOrderSol (continuous_limitMomentForcing α c a (k + 1)) _ _ t

/-- Expanded form of the limiting moment ODE for $k \ge 1$:
$$m_{k+1}'(t) = -(k+1) m_{k+1}(t) + (k+1)\left((\alpha + k) m_k(t) +
  c \sum_{i = 0}^{k} m_i(t) m_{k - i}(t)\right).$$ -/
theorem hasDerivAt_limitMoment_succ (α c : ℝ) (a : ℕ → ℝ) (k : ℕ) (t : ℝ) :
    HasDerivAt (limitMoment α c a (k + 1))
      (-((k + 1 : ℕ) : ℝ) * limitMoment α c a (k + 1) t +
        ((k + 1 : ℕ) : ℝ) * ((α + (k : ℝ)) * limitMoment α c a k t +
          c * ∑ i ∈ Finset.range (k + 1),
            limitMoment α c a i t * limitMoment α c a (k - i) t)) t := by
  simpa [limitMomentForcing_succ] using hasDerivAt_limitMoment α c a (k + 1) t

/-- Uniqueness of the limiting moment ODE system: any family $f : \mathbb{N} \to \mathbb{R} \to
\mathbb{R}$ with $f_0 \equiv 1$, $f_{k+1}(0) = a_{k+1}$, and satisfying the inductive ODE system
coincides with `limitMoment α c a`. -/
theorem eq_limitMoment_of_ode {α c : ℝ} {a : ℕ → ℝ} {f : ℕ → ℝ → ℝ}
    (hf0 : ∀ t : ℝ, f 0 t = 1) (hf_init : ∀ k : ℕ, f (k + 1) 0 = a (k + 1))
    (hf_ode : ∀ (k : ℕ) (t : ℝ), HasDerivAt (f (k + 1))
      (-((k + 1 : ℕ) : ℝ) * f (k + 1) t +
        ((k + 1 : ℕ) : ℝ) * ((α + (k : ℝ)) * f k t +
          c * ∑ i ∈ Finset.range (k + 1), f i t * f (k - i) t)) t) :
    ∀ (k : ℕ) (t : ℝ), f k t = limitMoment α c a k t := fun k ↦ by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => intro t; rw [hf0, limitMoment_zero]
    | succ k =>
      intro t
      rw [limitMoment_succ]
      refine eq_odeFirstOrderSol_of_hasDerivAt
        (continuous_limitMomentForcing α c a (k + 1)) (fun s ↦ ?_) (hf_init k) t
      have hmatch : limitMomentForcing α c a (k + 1) s =
          ((k + 1 : ℕ) : ℝ) * ((α + (k : ℝ)) * f k s +
            c * ∑ i ∈ Finset.range (k + 1), f i s * f (k - i) s) := by
        rw [limitMomentForcing_succ, ih k (Nat.lt_succ_self k) s]
        congr 3
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [ih i (by omega) s, ih (k - i) (by omega) s]
      rw [hmatch]
      exact hf_ode k s

/-- Explicit exponential-polynomial coefficients $C_{k, j}$ in the representation
$m_k(t) = \sum_{j = 0}^k C_{k, j} e^{-j t}$ (extended by $0$ for $j > k$). -/
noncomputable def limitMomentCoeff (α c : ℝ) (a : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, j => if j = 0 then 1 else 0
  | k + 1, j =>
    if j ≤ k then
      (((k + 1 : ℕ) : ℝ) / ((k + 1 - j : ℕ) : ℝ)) *
        ((α + (k : ℝ)) * limitMomentCoeff α c a k j +
          c * ∑ r : Fin (k + 1), ∑ p ∈ Finset.range (j + 1),
            limitMomentCoeff α c a r.1 p * limitMomentCoeff α c a (k - r.1) (j - p))
    else if j = k + 1 then
      a (k + 1) - ∑ i : Fin (k + 1), limitMomentCoeff α c a (k + 1) i.1
    else
      0
termination_by k j => (k, j)
decreasing_by
  all_goals
    first
    | exact Prod.Lex.left _ _ (by omega)
    | exact Prod.Lex.right _ (by omega)

@[simp, grind =]
lemma limitMomentCoeff_zero_zero (α c : ℝ) (a : ℕ → ℝ) :
    limitMomentCoeff α c a 0 0 = 1 := by
  rw [limitMomentCoeff]; simp

lemma limitMomentCoeff_eq_zero_of_lt (α c : ℝ) (a : ℕ → ℝ) {k j : ℕ} (hkj : k < j) :
    limitMomentCoeff α c a k j = 0 := by
  cases k with
  | zero => rw [limitMomentCoeff]; simp [Nat.ne_of_gt hkj]
  | succ k =>
    rw [limitMomentCoeff]
    have h1 : ¬ (j ≤ k) := by omega
    have h2 : j ≠ k + 1 := by omega
    simp [h1, h2]

lemma limitMomentCoeff_succ_of_le (α c : ℝ) (a : ℕ → ℝ) {k j : ℕ} (hjk : j ≤ k) :
    limitMomentCoeff α c a (k + 1) j =
      (((k + 1 : ℕ) : ℝ) / ((k + 1 - j : ℕ) : ℝ)) *
        ((α + (k : ℝ)) * limitMomentCoeff α c a k j +
          c * ∑ r ∈ Finset.range (k + 1), ∑ p ∈ Finset.range (j + 1),
            limitMomentCoeff α c a r p * limitMomentCoeff α c a (k - r) (j - p)) := by
  rw [limitMomentCoeff]
  simp only [hjk, ↓reduceIte]
  rw [Fin.sum_univ_eq_sum_range (fun r ↦ ∑ p ∈ Finset.range (j + 1),
    limitMomentCoeff α c a r p * limitMomentCoeff α c a (k - r) (j - p))]

lemma limitMomentCoeff_succ_self (α c : ℝ) (a : ℕ → ℝ) (k : ℕ) :
    limitMomentCoeff α c a (k + 1) (k + 1) =
      a (k + 1) - ∑ i ∈ Finset.range (k + 1), limitMomentCoeff α c a (k + 1) i := by
  rw [limitMomentCoeff]
  have h1 : ¬ (k + 1 ≤ k) := by omega
  simp only [h1, ↓reduceIte]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ limitMomentCoeff α c a (k + 1) i)]

/-- The coefficients of $m_{k+1}(t)$ sum to the initial value $a_{k+1}$. -/
lemma sum_limitMomentCoeff_succ (α c : ℝ) (a : ℕ → ℝ) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 2), limitMomentCoeff α c a (k + 1) i = a (k + 1) := by
  rw [Finset.sum_range_succ, limitMomentCoeff_succ_self]; ring

/-- The constant-term coefficient $C_{k, 0}$ equals the stationary moment `stationaryMoment α c k`
for every $k \in \mathbb{N}$ (independent of the initial values $a$). -/
theorem limitMomentCoeff_zero_eq_stationaryMoment (α c : ℝ) (a : ℕ → ℝ) :
    ∀ k : ℕ, limitMomentCoeff α c a k 0 = stationaryMoment α c k := fun k ↦ by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [limitMomentCoeff_succ_of_le α c a (Nat.zero_le k), stationaryMoment_succ]
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero]
      rw [div_self (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)), one_mul,
        ih k (Nat.lt_succ_self k)]
      congr 2
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [ih r (by omega), ih (k - r) (by omega)]

private lemma sum_exp_mul_sum_exp_eq_cauchy {k r : ℕ} (hrk : r ≤ k)
    (u v : ℕ → ℝ) (hu : ∀ p, r < p → u p = 0) (hv : ∀ q, k - r < q → v q = 0) (t : ℝ) :
    (∑ p ∈ Finset.range (r + 1), u p * Real.exp (-(p : ℝ) * t)) *
        (∑ q ∈ Finset.range (k - r + 1), v q * Real.exp (-(q : ℝ) * t)) =
      ∑ j ∈ Finset.range (k + 1),
        (∑ p ∈ Finset.range (j + 1), u p * v (j - p)) * Real.exp (-(j : ℝ) * t) := by
  rw [Finset.sum_mul_sum]
  let T : Finset (ℕ × ℕ) :=
    (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter (fun x ↦ x.1 + x.2 ≤ k)
  let S : Finset ((_ : ℕ) × ℕ) := (Finset.range (k + 1)).sigma (fun j ↦ Finset.range (j + 1))
  have hlhs : ∑ p ∈ Finset.range (r + 1), ∑ q ∈ Finset.range (k - r + 1),
      u p * Real.exp (-(p : ℝ) * t) * (v q * Real.exp (-(q : ℝ) * t)) =
      ∑ x ∈ Finset.range (r + 1) ×ˢ Finset.range (k - r + 1),
        (u x.1 * v x.2) * Real.exp (-((x.1 + x.2 : ℕ) : ℝ) * t) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    have hexp : Real.exp (-(p : ℝ) * t) * Real.exp (-(q : ℝ) * t) =
        Real.exp (-((p + q : ℕ) : ℝ) * t) := by rw [← Real.exp_add]; push_cast; ring_nf
    calc
      u p * Real.exp (-(p : ℝ) * t) * (v q * Real.exp (-(q : ℝ) * t))
        = (u p * v q) * (Real.exp (-(p : ℝ) * t) * Real.exp (-(q : ℝ) * t)) := by ring
      _ = (u p * v q) * Real.exp (-((p + q : ℕ) : ℝ) * t) := by rw [hexp]
  have hsub : Finset.range (r + 1) ×ˢ Finset.range (k - r + 1) ⊆ T := by
    intro x hx
    simp only [Finset.mem_product, Finset.mem_range] at hx
    simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  have hbox : ∑ x ∈ Finset.range (r + 1) ×ˢ Finset.range (k - r + 1),
      (u x.1 * v x.2) * Real.exp (-((x.1 + x.2 : ℕ) : ℝ) * t) =
      ∑ x ∈ T, (u x.1 * v x.2) * Real.exp (-((x.1 + x.2 : ℕ) : ℝ) * t) := by
    refine Finset.sum_subset hsub fun x _ hxnot ↦ ?_
    simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hxnot
    rcases hxnot with hp | hq
    · rw [hu x.1 (by omega), zero_mul, zero_mul]
    · rw [hv x.2 (by omega), mul_zero, zero_mul]
  have hrhs : ∑ j ∈ Finset.range (k + 1),
      (∑ p ∈ Finset.range (j + 1), u p * v (j - p)) * Real.exp (-(j : ℝ) * t) =
      ∑ y ∈ S, (u y.2 * v (y.1 - y.2)) * Real.exp (-(y.1 : ℝ) * t) := by
    rw [Finset.sum_sigma]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_mul _ _ _
  rw [hlhs, hbox, hrhs]
  refine Finset.sum_nbij' (fun x ↦ ⟨x.1 + x.2, x.1⟩) (fun y ↦ (y.2, y.1 - y.2))
    (fun x hx ↦ ?_) (fun y hy ↦ ?_) (fun x _ ↦ ?_) (fun y hy ↦ ?_) (fun x _ ↦ ?_)
  · simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
    simp only [S, Finset.mem_sigma, Finset.mem_range]; omega
  · simp only [S, Finset.mem_sigma, Finset.mem_range] at hy
    simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
  · simp
  · simp only [S, Finset.mem_sigma, Finset.mem_range] at hy
    exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl)
  · simp

/-- Full range exponential-polynomial expansion
$m_k(t) = \sum_{i = 0}^k C_{k, i} e^{-i t}$ for all $k \in \mathbb{N}$ and $t \in \mathbb{R}$. -/
theorem limitMoment_eq_sum_range (α c : ℝ) (a : ℕ → ℝ) :
    ∀ (k : ℕ) (t : ℝ),
      limitMoment α c a k t =
        ∑ i ∈ Finset.range (k + 1), limitMomentCoeff α c a k i * Real.exp (-(i : ℝ) * t) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => intro t; simp
    | succ k =>
      let g : ℝ → ℝ := fun t ↦
        ∑ j ∈ Finset.range (k + 2), limitMomentCoeff α c a (k + 1) j * Real.exp (-(j : ℝ) * t)
      have hg0 : g 0 = a (k + 1) := by
        simp only [g, mul_zero, Real.exp_zero, mul_one]
        exact sum_limitMomentCoeff_succ α c a k
      have hg_ode : ∀ t : ℝ,
          HasDerivAt g (-((k + 1 : ℕ) : ℝ) * g t + limitMomentForcing α c a (k + 1) t) t := by
        intro t
        have hderiv : HasDerivAt g
            (∑ j ∈ Finset.range (k + 2),
              (-(j : ℝ)) * limitMomentCoeff α c a (k + 1) j * Real.exp (-(j : ℝ) * t)) t := by
          have hterm : ∀ j ∈ Finset.range (k + 2),
              HasDerivAt (fun s ↦ limitMomentCoeff α c a (k + 1) j * Real.exp (-(j : ℝ) * s))
                ((-(j : ℝ)) * limitMomentCoeff α c a (k + 1) j * Real.exp (-(j : ℝ) * t)) t :=
            fun j _ ↦ ((hasDerivAt_exp_mul (-(j : ℝ)) t).const_mul _).congr_deriv (by ring)
          simpa [g] using HasDerivAt.fun_sum hterm
        refine hderiv.congr_deriv ?_
        have hcomb :
            ((k + 1 : ℕ) : ℝ) * g t +
              ∑ j ∈ Finset.range (k + 2),
                (-(j : ℝ)) * limitMomentCoeff α c a (k + 1) j * Real.exp (-(j : ℝ) * t) =
              limitMomentForcing α c a (k + 1) t := by
          simp only [g, Finset.mul_sum, ← Finset.sum_add_distrib]
          rw [Finset.sum_range_succ,
            show ((k + 1 : ℕ) : ℝ) * (limitMomentCoeff α c a (k + 1) (k + 1) *
              Real.exp (-((k + 1 : ℕ) : ℝ) * t)) + (-((k + 1 : ℕ) : ℝ)) *
              limitMomentCoeff α c a (k + 1) (k + 1) * Real.exp (-((k + 1 : ℕ) : ℝ) * t) = 0
              by ring, add_zero]
          have hstep : ∑ j ∈ Finset.range (k + 1),
              (((k + 1 : ℕ) : ℝ) * (limitMomentCoeff α c a (k + 1) j * Real.exp (-(j : ℝ) * t)) +
                (-(j : ℝ)) * limitMomentCoeff α c a (k + 1) j * Real.exp (-(j : ℝ) * t)) =
              ∑ j ∈ Finset.range (k + 1),
                (((k + 1 : ℕ) : ℝ) *
                  ((α + (k : ℝ)) * limitMomentCoeff α c a k j +
                    c * ∑ r ∈ Finset.range (k + 1), ∑ p ∈ Finset.range (j + 1),
                      limitMomentCoeff α c a r p * limitMomentCoeff α c a (k - r) (j - p))) *
                  Real.exp (-(j : ℝ) * t) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            rw [limitMomentCoeff_succ_of_le α c a hjk]
            let B : ℝ := (α + (k : ℝ)) * limitMomentCoeff α c a k j +
              c * ∑ r ∈ Finset.range (k + 1), ∑ p ∈ Finset.range (j + 1),
                limitMomentCoeff α c a r p * limitMomentCoeff α c a (k - r) (j - p)
            have hdiff : ((k + 1 : ℕ) : ℝ) - (j : ℝ) = ((k + 1 - j : ℕ) : ℝ) := by
              rw [Nat.cast_sub (by omega)]
            have hne : ((k + 1 - j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            calc
              ((k + 1 : ℕ) : ℝ) * ((((k + 1 : ℕ) : ℝ) / ((k + 1 - j : ℕ) : ℝ) * B) *
                  Real.exp (-(j : ℝ) * t)) +
                -(j : ℝ) * (((k + 1 : ℕ) : ℝ) / ((k + 1 - j : ℕ) : ℝ) * B) *
                  Real.exp (-(j : ℝ) * t)
                = (((k + 1 : ℕ) : ℝ) - (j : ℝ)) *
                    (((k + 1 : ℕ) : ℝ) / ((k + 1 - j : ℕ) : ℝ)) * B *
                    Real.exp (-(j : ℝ) * t) := by ring
              _ = ((k + 1 : ℕ) : ℝ) * B * Real.exp (-(j : ℝ) * t) := by
                rw [hdiff]; field_simp [hne]
          rw [hstep, limitMomentForcing_succ, ih k (Nat.lt_succ_self k) t]
          have hconv : ∑ r ∈ Finset.range (k + 1),
              limitMoment α c a r t * limitMoment α c a (k - r) t =
              ∑ j ∈ Finset.range (k + 1),
                (∑ r ∈ Finset.range (k + 1), ∑ p ∈ Finset.range (j + 1),
                  limitMomentCoeff α c a r p * limitMomentCoeff α c a (k - r) (j - p)) *
                  Real.exp (-(j : ℝ) * t) := by
            have hinner : ∀ r ∈ Finset.range (k + 1),
                limitMoment α c a r t * limitMoment α c a (k - r) t =
                  ∑ j ∈ Finset.range (k + 1),
                    (∑ p ∈ Finset.range (j + 1),
                      limitMomentCoeff α c a r p * limitMomentCoeff α c a (k - r) (j - p)) *
                      Real.exp (-(j : ℝ) * t) := fun r hr ↦ by
              have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
              rw [ih r (by omega) t, ih (k - r) (by omega) t]
              exact sum_exp_mul_sum_exp_eq_cauchy hrk _ _
                (fun p hp ↦ limitMomentCoeff_eq_zero_of_lt α c a hp)
                (fun q hq ↦ limitMomentCoeff_eq_zero_of_lt α c a hq) t
            rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
          rw [hconv, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        linarith
      intro t
      rw [limitMoment_succ]
      exact (eq_odeFirstOrderSol_of_hasDerivAt
        (continuous_limitMomentForcing α c a (k + 1)) hg_ode hg0 t).symm

/-- Exponential-polynomial representation of the limiting $k$-th moment process:
$$m_k(t) = C_{k, 0} + \sum_{i = 1}^{k} C_{k, i} e^{-i t}.$$ -/
theorem limitMoment_eq_sum_exp (α c : ℝ) (a : ℕ → ℝ) (k : ℕ) (t : ℝ) :
    limitMoment α c a k t =
      stationaryMoment α c k +
        ∑ i ∈ Finset.Icc 1 k, limitMomentCoeff α c a k i * Real.exp (-(i : ℝ) * t) := by
  rw [limitMoment_eq_sum_range, Finset.sum_range_succ']
  simp only [Nat.cast_zero, neg_zero, zero_mul, Real.exp_zero, mul_one,
    limitMomentCoeff_zero_eq_stationaryMoment]
  rw [add_comm]
  congr 1
  refine Finset.sum_bij (fun i _ ↦ i + 1) (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ by omega)
    (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_range] at hi; simp only [Finset.mem_Icc]; omega
  · simp only [Finset.mem_Icc] at hj; exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩

/-- Long-time convergence of the limiting moment process to the stationary beta Laguerre moment:
$\lim_{t \to \infty} m_k(t) = C_{k, 0}$. -/
theorem tendsto_limitMoment_atTop (α c : ℝ) (a : ℕ → ℝ) (k : ℕ) :
    Tendsto (limitMoment α c a k) atTop (𝓝 (stationaryMoment α c k)) := by
  rw [show limitMoment α c a k = fun t ↦ stationaryMoment α c k +
      ∑ i ∈ Finset.Icc 1 k, limitMomentCoeff α c a k i * Real.exp (-(i : ℝ) * t) from
    funext (limitMoment_eq_sum_exp α c a k)]
  have hsum_zero : Tendsto
      (fun t ↦ ∑ i ∈ Finset.Icc 1 k, limitMomentCoeff α c a k i * Real.exp (-(i : ℝ) * t))
      atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ _i ∈ Finset.Icc 1 k, (0 : ℝ) by simp]
    refine tendsto_finsetSum _ fun i hi ↦ ?_
    have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hi).1
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(i : ℝ) * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hi_pos)
        tendsto_id)
    simpa using hexp.const_mul (limitMomentCoeff α c a k i)
  simpa using tendsto_const_nhds.add hsum_zero

/-- Every limiting moment process $m_k(t)$ is bounded above on $[0, \infty)$. -/
theorem bddAbove_image_limitMoment_Ici (α c : ℝ) (a : ℕ → ℝ) (k : ℕ) :
    BddAbove (limitMoment α c a k '' Ici (0 : ℝ)) := by
  refine ⟨∑ i ∈ Finset.range (k + 1), |limitMomentCoeff α c a k i|, ?_⟩
  rintro y ⟨t, ht, rfl⟩
  rw [limitMoment_eq_sum_range]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hexp_le : Real.exp (-(i : ℝ) * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg i)) ht)
  calc
    limitMomentCoeff α c a k i * Real.exp (-(i : ℝ) * t)
      ≤ |limitMomentCoeff α c a k i| * Real.exp (-(i : ℝ) * t) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
    _ ≤ |limitMomentCoeff α c a k i| * 1 := mul_le_mul_of_nonneg_left hexp_le (abs_nonneg _)
    _ = |limitMomentCoeff α c a k i| := mul_one _

end LimitMomentODE

/-! ### Section 4: Recursive Upper Bounds $\Lambda_k$ and Carleman Condition H2 -/

section MomentBoundAndCarleman

/-- Recursive upper-bound sequence $\{\Lambda_k\}$ from Condition H2:
$\Lambda_0 = 1$, $\Lambda_1 = \max(\alpha + c, a_1)$, and
$\Lambda_k = \max((\alpha + k - 1 + c k) \Lambda_{k - 1}, a_k)$ for $k \ge 1$. -/
def momentBoundSeq (α c : ℝ) (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 =>
    max ((α + (k : ℝ) + c * ((k + 1 : ℕ) : ℝ)) * momentBoundSeq α c a k) (a (k + 1))

@[simp, grind =]
lemma momentBoundSeq_zero (α c : ℝ) (a : ℕ → ℝ) :
    momentBoundSeq α c a 0 = 1 := rfl

@[simp, grind =]
lemma momentBoundSeq_succ (α c : ℝ) (a : ℕ → ℝ) (k : ℕ) :
    momentBoundSeq α c a (k + 1) =
      max ((α + (k : ℝ) + c * ((k + 1 : ℕ) : ℝ)) * momentBoundSeq α c a k) (a (k + 1)) := rfl

lemma momentBoundSeq_one (α c : ℝ) (a : ℕ → ℝ) :
    momentBoundSeq α c a 1 = max (α + c) (a 1) := by simp

lemma le_momentBoundSeq (α c : ℝ) (a : ℕ → ℝ) (k : ℕ) :
    a (k + 1) ≤ momentBoundSeq α c a (k + 1) := le_max_right _ _

/-- Nonnegativity of `momentBoundSeq α c a k` for $\alpha \ge 0$ and $c \ge 0$. -/
theorem momentBoundSeq_nonneg {α c : ℝ} (hα : 0 ≤ α) (hc : 0 ≤ c) (a : ℕ → ℝ) :
    ∀ k : ℕ, 0 ≤ momentBoundSeq α c a k
  | 0 => by simp
  | k + 1 =>
    le_trans (mul_nonneg (by positivity) (momentBoundSeq_nonneg hα hc a k)) (le_max_left _ _)

/-- Strict positivity of `momentBoundSeq α c a k` for $\alpha > 0$ and $c \ge 0$. -/
theorem momentBoundSeq_pos {α c : ℝ} (hα : 0 < α) (hc : 0 ≤ c) (a : ℕ → ℝ) :
    ∀ k : ℕ, 0 < momentBoundSeq α c a k
  | 0 => by simp
  | k + 1 =>
    lt_of_lt_of_le (mul_pos (by positivity) (momentBoundSeq_pos hα hc a k)) (le_max_left _ _)

/-- Uniform pointwise upper bound $m_k(t) \le \Lambda_k$ for all $t \ge 0$ whenever $\alpha \ge 0$,
$c \ge 0$, and the limiting moments satisfy the moment-product inequality
$m_i(t) m_j(t) \le m_{i+j}(t)$ for all $t \ge 0$. -/
theorem limitMoment_le_momentBoundSeq {α c : ℝ} {a : ℕ → ℝ}
    (hα : 0 ≤ α) (hc : 0 ≤ c)
    (hmul : ∀ (i j : ℕ) (t : ℝ), 0 ≤ t →
      limitMoment α c a i t * limitMoment α c a j t ≤ limitMoment α c a (i + j) t) :
    ∀ (k : ℕ) (t : ℝ), 0 ≤ t → limitMoment α c a k t ≤ momentBoundSeq α c a k := by
  intro k
  induction k with
  | zero => intro t _; simp
  | succ k ih =>
    intro t ht
    let D : ℝ := (α + (k : ℝ) + c * ((k + 1 : ℕ) : ℝ)) * momentBoundSeq α c a k
    have hF_le : ∀ s ≥ 0,
        limitMomentForcing α c a (k + 1) s ≤ ((k + 1 : ℕ) : ℝ) * D := fun s hs ↦ by
      rw [limitMomentForcing_succ]
      have hsum_le : ∑ i ∈ Finset.range (k + 1),
          limitMoment α c a i s * limitMoment α c a (k - i) s ≤
          ((k + 1 : ℕ) : ℝ) * limitMoment α c a k s := by
        calc
          ∑ i ∈ Finset.range (k + 1), limitMoment α c a i s * limitMoment α c a (k - i) s
            ≤ ∑ _i ∈ Finset.range (k + 1), limitMoment α c a k s :=
              Finset.sum_le_sum fun i hi ↦ by
                have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
                simpa [Nat.add_sub_of_le hik] using hmul i (k - i) s hs
          _ = ((k + 1 : ℕ) : ℝ) * limitMoment α c a k s := by
              simp [Finset.sum_const, nsmul_eq_mul]
      have h1 := mul_le_mul_of_nonneg_left hsum_le hc
      have h2 : (α + (k : ℝ) + c * ((k + 1 : ℕ) : ℝ)) * limitMoment α c a k s ≤ D :=
        mul_le_mul_of_nonneg_left (ih s hs) (by positivity)
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [limitMoment_succ]
    have hcomp := odeFirstOrderSol_mono_of_le (k := ((k + 1 : ℕ) : ℝ))
      (φ₀ := a (k + 1)) (ψ₀ := a (k + 1))
      (continuous_limitMomentForcing α c a (k + 1)) continuous_const hF_le le_rfl t ht
    have hmax := odeFirstOrderSol_const_le_max
      (k := ((k + 1 : ℕ) : ℝ)) (by positivity) (a (k + 1)) D ht
    exact (hcomp.trans hmax).trans_eq (by rw [momentBoundSeq_succ, max_comm])

/-- Supremum upper bound $\sup_{t \ge 0} m_k(t) \le \Lambda_k$. -/
theorem sSup_limitMoment_le_momentBoundSeq {α c : ℝ} {a : ℕ → ℝ}
    (hα : 0 ≤ α) (hc : 0 ≤ c)
    (hmul : ∀ (i j : ℕ) (t : ℝ), 0 ≤ t →
      limitMoment α c a i t * limitMoment α c a j t ≤ limitMoment α c a (i + j) t)
    (k : ℕ) :
    sSup (limitMoment α c a k '' Ici (0 : ℝ)) ≤ momentBoundSeq α c a k := by
  refine csSup_le (Set.Nonempty.image _ ⟨0, le_rfl⟩) ?_
  rintro y ⟨t, ht, rfl⟩
  exact limitMoment_le_momentBoundSeq hα hc hmul k t ht

/-- Carleman growth condition **H2** on the recursive upper-bound sequence $\{\Lambda_k\}$:
$$\sum_{k = 1}^{\infty} \Lambda_k^{-1/(2k)} = \infty.$$ -/
def SatisfiesMomentBoundCarleman (α c : ℝ) (a : ℕ → ℝ) : Prop :=
  ¬ Summable (fun k : ℕ ↦ (momentBoundSeq α c a (k + 1)) ^ (-(1 : ℝ) / (2 * ((k : ℝ) + 1))))

/-- Definitional unfolding of `SatisfiesMomentBoundCarleman`. -/
lemma satisfiesMomentBoundCarleman_def (α c : ℝ) (a : ℕ → ℝ) :
    SatisfiesMomentBoundCarleman α c a =
      ¬ Summable (fun k : ℕ ↦
        (momentBoundSeq α c a (k + 1)) ^ (-(1 : ℝ) / (2 * ((k : ℝ) + 1)))) := rfl

@[simp, grind =]
lemma satisfiesMomentBoundCarleman_iff {α c : ℝ} {a : ℕ → ℝ} :
    SatisfiesMomentBoundCarleman α c a ↔
      ¬ Summable (fun k : ℕ ↦
        (momentBoundSeq α c a (k + 1)) ^ (-(1 : ℝ) / (2 * ((k : ℝ) + 1)))) := Iff.rfl

private lemma sqrt_rpow_neg_inv_eq {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    (Real.sqrt x) ^ (-(1 : ℝ) / ((k : ℝ) + 1)) = x ^ (-(1 : ℝ) / (2 * ((k : ℝ) + 1))) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
  congr 1
  have hne : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hne]

private lemma neg_inv_two_succ_nonpos (k : ℕ) : -(1 : ℝ) / (2 * ((k : ℝ) + 1)) ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)

/-- For $\alpha > 0$ and $c \ge 0$, `SatisfiesMomentBoundCarleman α c a` is equivalent to the
canonical Carleman divergence predicate `ProbabilityTheory.SatisfiesCarlemanSeries` applied to
$k \mapsto \sqrt{\Lambda_k}$. -/
theorem satisfiesMomentBoundCarleman_iff_carlemanSeries {α c : ℝ} (hα : 0 < α) (hc : 0 ≤ c)
    (a : ℕ → ℝ) :
    SatisfiesMomentBoundCarleman α c a ↔
      ProbabilityTheory.SatisfiesCarlemanSeries
        (fun k : ℕ ↦ Real.sqrt (momentBoundSeq α c a k)) := by
  have hpos : ∀ k : ℕ, 0 < Real.sqrt (momentBoundSeq α c a (k + 1)) := fun k ↦
    Real.sqrt_pos.mpr (momentBoundSeq_pos hα hc a (k + 1))
  rw [ProbabilityTheory.satisfiesCarlemanSeries_iff_not_summable hpos,
    satisfiesMomentBoundCarleman_iff]
  exact not_congr <| summable_congr fun k ↦
    (sqrt_rpow_neg_inv_eq (momentBoundSeq_nonneg hα.le hc a (k + 1)) k).symm

/-- Non-vacuity witness for Condition H2: the parameters $\alpha = 1, c = 1$ with trivial initial
moments $a_k = 1$ satisfy `SatisfiesMomentBoundCarleman 1 1 (fun _ ↦ 1)`. -/
theorem satisfiesMomentBoundCarleman_one_one_const_one :
    SatisfiesMomentBoundCarleman 1 1 (fun _ ↦ 1) := by
  have hΛ_eq : ∀ k : ℕ, momentBoundSeq 1 1 (fun _ ↦ 1) k = (2 : ℝ) ^ k * (k.factorial : ℝ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [momentBoundSeq_succ, ih]
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k * (k.factorial : ℝ) := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        have h2 : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
        nlinarith
      have hcoef : (1 : ℝ) + (k : ℝ) + 1 * ((k + 1 : ℕ) : ℝ) = 2 * ((k + 1 : ℕ) : ℝ) := by
        push_cast; ring
      rw [hcoef]
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      rw [max_eq_left (by nlinarith), Nat.factorial_succ]
      push_cast; ring
  have hΛ_le : ∀ k : ℕ,
      momentBoundSeq 1 1 (fun _ ↦ 1) (k + 1) ≤ (2 * ((k : ℝ) + 1)) ^ (k + 1) := fun k ↦ by
    rw [hΛ_eq (k + 1), mul_pow]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.factorial_le_pow (k + 1)) (by positivity)
  rw [satisfiesMomentBoundCarleman_iff]
  intro hsum
  have hharm : Summable (fun k : ℕ ↦ (2 : ℝ) ^ (-(1 : ℝ) / 2) * (1 / ((k : ℝ) + 1))) := by
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hsum
    have h1 := Real.rpow_le_rpow_of_nonpos
      (momentBoundSeq_pos one_pos zero_le_one _ (k + 1)) (hΛ_le k) (neg_inv_two_succ_nonpos k)
    have h2 : ((2 * ((k : ℝ) + 1)) ^ (k + 1)) ^ (-(1 : ℝ) / (2 * ((k : ℝ) + 1))) =
        (2 : ℝ) ^ (-(1 : ℝ) / 2) * ((k : ℝ) + 1) ^ (-(1 : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * ((k : ℝ) + 1))]
      have hne : (k : ℝ) + 1 ≠ 0 := by positivity
      have hex : ((k + 1 : ℕ) : ℝ) * (-(1 : ℝ) / (2 * ((k : ℝ) + 1))) = -(1 : ℝ) / 2 := by
        push_cast; field_simp [hne]
      rw [hex, Real.mul_rpow (by norm_num) (by positivity)]
    have h3 : (1 / ((k : ℝ) + 1)) ≤ ((k : ℝ) + 1) ^ (-(1 : ℝ) / 2) := by
      have hge : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      calc
        1 / ((k : ℝ) + 1) = ((k : ℝ) + 1) ^ (-(1 : ℝ)) := by rw [Real.rpow_neg_one, one_div]
        _ ≤ ((k : ℝ) + 1) ^ (-(1 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_le hge (by norm_num)
    exact (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (h2 ▸ h1)
  have hharm' : Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(1 : ℝ) / 2) := by positivity
    simpa [← mul_assoc, hpos.ne'] using hharm.mul_left ((2 : ℝ) ^ (-(1 : ℝ) / 2))⁻¹
  have hnot : ¬ Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) := by
    simpa [Nat.cast_add, Nat.cast_one] using
      mt (summable_nat_add_iff (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) 1).mp
        Real.not_summable_one_div_natCast
  exact hnot hharm'

/-- Non-tautology witness for Condition H2: rapidly growing initial moments $a_k = 4^{k^2}$ fail
`SatisfiesMomentBoundCarleman 1 1`. -/
theorem not_satisfiesMomentBoundCarleman_one_one_four_pow_sq :
    ¬ SatisfiesMomentBoundCarleman 1 1 (fun k : ℕ ↦ (4 : ℝ) ^ (k ^ 2)) := by
  rw [satisfiesMomentBoundCarleman_iff, not_not]
  have hgeom : Summable (fun k : ℕ ↦ ((1 / 2 : ℝ)) ^ (k + 1)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective Nat.succ_injective
  refine Summable.of_nonneg_of_le (fun k ↦ Real.rpow_nonneg
    (momentBoundSeq_nonneg zero_le_one zero_le_one _ (k + 1)) _) (fun k ↦ ?_) hgeom
  have hstep := Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < (4 : ℝ) ^ ((k + 1) ^ 2))
    (le_momentBoundSeq 1 1 (fun n : ℕ ↦ (4 : ℝ) ^ (n ^ 2)) k) (neg_inv_two_succ_nonpos k)
  refine hstep.trans_eq ?_
  have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4), h4,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hex : (2 : ℝ) * ((((k + 1) ^ 2 : ℕ) : ℝ) * (-(1 : ℝ) / (2 * ((k : ℝ) + 1)))) =
      -((k + 1 : ℕ) : ℝ) := by
    have hne : (k : ℝ) + 1 ≠ 0 := by positivity
    push_cast; field_simp [hne]
  rw [hex, Real.rpow_neg (by norm_num), Real.rpow_natCast, ← inv_pow, one_div]

/-- Comparison theorem for Carleman series: if $0 < m_{k+1} \le \Lambda_{k+1}$ for all $k$ and
Condition H2 holds, then $\sum_{k=1}^\infty m_k^{-1/(2k)} = \infty$. -/
theorem not_summable_of_le_momentBoundSeq {α c : ℝ} {a m : ℕ → ℝ}
    (hα : 0 < α) (hc : 0 ≤ c) (hH2 : SatisfiesMomentBoundCarleman α c a)
    (hm_pos : ∀ k : ℕ, 0 < m (k + 1))
    (hm_le : ∀ k : ℕ, m (k + 1) ≤ momentBoundSeq α c a (k + 1)) :
    ¬ Summable (fun k : ℕ ↦ (m (k + 1)) ^ (-(1 : ℝ) / (2 * ((k : ℝ) + 1)))) := fun hsum ↦
  hH2 <| Summable.of_nonneg_of_le
    (fun k ↦ Real.rpow_nonneg (momentBoundSeq_nonneg hα.le hc a (k + 1)) _)
    (fun k ↦ Real.rpow_le_rpow_of_nonpos (hm_pos k) (hm_le k) (neg_inv_two_succ_nonpos k)) hsum

/-- Condition H2 implies Carleman divergence $\sum_{k=1}^\infty a_k^{-1/(2k)} = \infty$ for the
initial moment sequence $\{a_k\}$ whenever $a_k > 0$. -/
theorem not_summable_initial_of_satisfiesMomentBoundCarleman {α c : ℝ} {a : ℕ → ℝ}
    (hα : 0 < α) (hc : 0 ≤ c) (hH2 : SatisfiesMomentBoundCarleman α c a)
    (ha_pos : ∀ k : ℕ, 0 < a (k + 1)) :
    ¬ Summable (fun k : ℕ ↦ (a (k + 1)) ^ (-(1 : ℝ) / (2 * ((k : ℝ) + 1)))) :=
  not_summable_of_le_momentBoundSeq (m := a) hα hc hH2 ha_pos (le_momentBoundSeq α c a)

/-- Condition H2 implies Carleman divergence $\sum_{k=1}^\infty m_k(t)^{-1/(2k)} = \infty$ for
the limiting moments at every $t \ge 0$ where $m_k(t) > 0$. -/
theorem not_summable_limitMoment_of_satisfiesMomentBoundCarleman {α c : ℝ} {a : ℕ → ℝ}
    (hα : 0 < α) (hc : 0 ≤ c) (hH2 : SatisfiesMomentBoundCarleman α c a)
    (hmul : ∀ (i j : ℕ) (t : ℝ), 0 ≤ t →
      limitMoment α c a i t * limitMoment α c a j t ≤ limitMoment α c a (i + j) t)
    {t : ℝ} (ht : 0 ≤ t) (hm_pos : ∀ k : ℕ, 0 < limitMoment α c a (k + 1) t) :
    ¬ Summable (fun k : ℕ ↦
      (limitMoment α c a (k + 1) t) ^ (-(1 : ℝ) / (2 * ((k : ℝ) + 1)))) :=
  not_summable_of_le_momentBoundSeq (m := fun k ↦ limitMoment α c a k t) hα hc hH2 hm_pos
    (fun k ↦ limitMoment_le_momentBoundSeq hα.le hc hmul (k + 1) t ht)

/-- Canonical `ProbabilityTheory.SatisfiesCarlemanSeries` bridge: any sequence $m$ dominated by
$\Lambda_k$ under Condition H2 satisfies `SatisfiesCarlemanSeries (fun k ↦ √(m k))` (handling the
boundary case $m_k \le 0$ cleanly without totalized-power artifacts). -/
theorem satisfiesCarlemanSeries_sqrt_of_le_momentBoundSeq {α c : ℝ} {a m : ℕ → ℝ}
    (hα : 0 < α) (hc : 0 ≤ c) (hH2 : SatisfiesMomentBoundCarleman α c a)
    (hm_le : ∀ k : ℕ, m (k + 1) ≤ momentBoundSeq α c a (k + 1)) :
    ProbabilityTheory.SatisfiesCarlemanSeries (fun k : ℕ ↦ Real.sqrt (m k)) := by
  by_cases hpos : ∀ k : ℕ, 0 < m (k + 1)
  · rw [ProbabilityTheory.satisfiesCarlemanSeries_iff_not_summable
      (fun k ↦ Real.sqrt_pos.mpr (hpos k))]
    have hnot := not_summable_of_le_momentBoundSeq (m := m) hα hc hH2 hpos hm_le
    exact fun hsum ↦ hnot (hsum.congr fun k ↦ sqrt_rpow_neg_inv_eq (hpos k).le k)
  · push Not at hpos
    rcases hpos with ⟨k, hk⟩
    exact ProbabilityTheory.satisfiesCarlemanSeries_of_exists_nonpos
      ⟨k, by rw [Real.sqrt_eq_zero_of_nonpos hk]⟩

/-- Condition H2 implies `ProbabilityTheory.SatisfiesCarlemanSeries (fun k ↦ √(a k))` for the
initial moments. -/
theorem satisfiesCarlemanSeries_sqrt_initial {α c : ℝ} {a : ℕ → ℝ}
    (hα : 0 < α) (hc : 0 ≤ c) (hH2 : SatisfiesMomentBoundCarleman α c a) :
    ProbabilityTheory.SatisfiesCarlemanSeries (fun k : ℕ ↦ Real.sqrt (a k)) :=
  satisfiesCarlemanSeries_sqrt_of_le_momentBoundSeq (m := a) hα hc hH2 (le_momentBoundSeq α c a)

/-- Condition H2 implies `ProbabilityTheory.SatisfiesCarlemanSeries (fun k ↦ √(m_k(t)))` for the
limiting moments at every $t \ge 0$. -/
theorem satisfiesCarlemanSeries_sqrt_limitMoment {α c : ℝ} {a : ℕ → ℝ}
    (hα : 0 < α) (hc : 0 ≤ c) (hH2 : SatisfiesMomentBoundCarleman α c a)
    (hmul : ∀ (i j : ℕ) (t : ℝ), 0 ≤ t →
      limitMoment α c a i t * limitMoment α c a j t ≤ limitMoment α c a (i + j) t)
    {t : ℝ} (ht : 0 ≤ t) :
    ProbabilityTheory.SatisfiesCarlemanSeries (fun k : ℕ ↦ Real.sqrt (limitMoment α c a k t)) :=
  satisfiesCarlemanSeries_sqrt_of_le_momentBoundSeq (m := fun k ↦ limitMoment α c a k t) hα hc hH2
    (fun k ↦ limitMoment_le_momentBoundSeq hα.le hc hmul (k + 1) t ht)

end MomentBoundAndCarleman

/-! ### Section 5: Explicit Five-Moment Example and Discrepancy Witnesses -/

section ExplicitExample

private lemma exp_neg_mul_eq_pow (n : ℕ) (t : ℝ) :
    Real.exp (-(n : ℝ) * t) = Real.exp (-t) ^ n := by
  rw [← Real.exp_nat_mul]; congr 1; ring

private lemma hasDerivAt_const_mul_exp (c a t : ℝ) :
    HasDerivAt (fun s ↦ c * Real.exp (a * s)) (a * c * Real.exp (a * t)) t :=
  ((hasDerivAt_exp_mul a t).const_mul c).congr_deriv (by ring)

private lemma hasDerivAt_const_mul_exp_neg (c t : ℝ) :
    HasDerivAt (fun s ↦ c * Real.exp (-s)) (-c * Real.exp (-t)) t := by
  have h := hasDerivAt_const_mul_exp c (-1) t
  have hfun : (fun s : ℝ ↦ c * Real.exp (-1 * s)) = fun s ↦ c * Real.exp (-s) := by ext s; simp
  rw [hfun] at h
  exact h.congr_deriv (by simp)

private lemma eq_limitMoment_one_one_of_ode (k : ℕ) (g : ℝ → ℝ)
    (hg0 : g 0 = 1)
    (hg_ode : ∀ t : ℝ, HasDerivAt g
      (-((k + 1 : ℕ) : ℝ) * g t + limitMomentForcing 1 1 (fun _ ↦ 1) (k + 1) t) t)
    (t : ℝ) : limitMoment 1 1 (fun _ ↦ 1) (k + 1) t = g t := by
  rw [limitMoment_succ]
  exact (eq_odeFirstOrderSol_of_hasDerivAt
    (continuous_limitMomentForcing 1 1 (fun _ ↦ 1) (k + 1)) hg_ode hg0 t).symm

/-- Explicit first limiting moment for $\alpha = 1, c = 1, a_k = 1$:
$m_1(t) = 2 - e^{-t}$. -/
theorem limitMoment_one_one_const_one_1 (t : ℝ) :
    limitMoment 1 1 (fun _ ↦ 1) 1 t = 2 - Real.exp (-t) := by
  refine eq_limitMoment_one_one_of_ode 0 (fun s ↦ 2 - Real.exp (-s)) (by norm_num) (fun s ↦ ?_) t
  have h := (hasDerivAt_const s (2 : ℝ)).fun_sub (hasDerivAt_exp_mul (-1) s)
  have h1 : (fun x ↦ 2 - Real.exp (-x)) = fun x ↦ 2 - Real.exp (-1 * x) := by ext x; simp
  rw [h1]
  refine h.congr_deriv ?_
  simp [limitMomentForcing_succ]; ring

/-- Explicit second limiting moment for $\alpha = 1, c = 1, a_k = 1$:
$m_2(t) = 8 - 8 e^{-t} + e^{-2t}$. -/
theorem limitMoment_one_one_const_one_2 (t : ℝ) :
    limitMoment 1 1 (fun _ ↦ 1) 2 t = 8 - 8 * Real.exp (-t) + Real.exp (-2 * t) := by
  refine eq_limitMoment_one_one_of_ode 1
    (fun s ↦ 8 - 8 * Real.exp (-s) + Real.exp (-2 * s)) (by norm_num) (fun s ↦ ?_) t
  have h := ((hasDerivAt_const s (8 : ℝ)).fun_sub
    (hasDerivAt_const_mul_exp_neg 8 s)).fun_add (hasDerivAt_exp_mul (-2) s)
  refine h.congr_deriv ?_
  simp only [limitMomentForcing_succ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, Nat.sub_zero, Nat.sub_self, limitMoment_zero, limitMoment_one_one_const_one_1]
  have h2 : Real.exp (-2 * s) = Real.exp (-s) ^ 2 := by simpa using exp_neg_mul_eq_pow 2 s
  rw [h2]; push_cast; ring

/-- Explicit third limiting moment for $\alpha = 1, c = 1, a_k = 1$:
$m_3(t) = 44 - 66 e^{-t} + 18 e^{-2t} + 5 e^{-3t}$. -/
theorem limitMoment_one_one_const_one_3 (t : ℝ) :
    limitMoment 1 1 (fun _ ↦ 1) 3 t =
      44 - 66 * Real.exp (-t) + 18 * Real.exp (-2 * t) + 5 * Real.exp (-3 * t) := by
  refine eq_limitMoment_one_one_of_ode 2
    (fun s ↦ 44 - 66 * Real.exp (-s) + 18 * Real.exp (-2 * s) + 5 * Real.exp (-3 * s))
    (by norm_num) (fun s ↦ ?_) t
  have h := (((hasDerivAt_const s (44 : ℝ)).fun_sub
    (hasDerivAt_const_mul_exp_neg 66 s)).fun_add
    (hasDerivAt_const_mul_exp 18 (-2) s)).fun_add
    (hasDerivAt_const_mul_exp 5 (-3) s)
  refine h.congr_deriv ?_
  simp only [limitMomentForcing_succ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, Nat.sub_zero, Nat.sub_self, Nat.reduceSub, limitMoment_zero,
    limitMoment_one_one_const_one_1, limitMoment_one_one_const_one_2]
  have h2 : Real.exp (-2 * s) = Real.exp (-s) ^ 2 := by simpa using exp_neg_mul_eq_pow 2 s
  have h3 : Real.exp (-3 * s) = Real.exp (-s) ^ 3 := by simpa using exp_neg_mul_eq_pow 3 s
  rw [h2, h3]; push_cast; ring

/-- Explicit fourth limiting moment for $\alpha = 1, c = 1, a_k = 1$:
$m_4(t) = 296 - 592 e^{-t} + 256 e^{-2t} + 112 e^{-3t} - 71 e^{-4t}$
(correcting the source typographical error $96$ to the true constant term $296$). -/
theorem limitMoment_one_one_const_one_4 (t : ℝ) :
    limitMoment 1 1 (fun _ ↦ 1) 4 t =
      296 - 592 * Real.exp (-t) + 256 * Real.exp (-2 * t) +
        112 * Real.exp (-3 * t) - 71 * Real.exp (-4 * t) := by
  refine eq_limitMoment_one_one_of_ode 3
    (fun s ↦ 296 - 592 * Real.exp (-s) + 256 * Real.exp (-2 * s) +
      112 * Real.exp (-3 * s) - 71 * Real.exp (-4 * s))
    (by norm_num) (fun s ↦ ?_) t
  have h := ((((hasDerivAt_const s (296 : ℝ)).fun_sub
    (hasDerivAt_const_mul_exp_neg 592 s)).fun_add
    (hasDerivAt_const_mul_exp 256 (-2) s)).fun_add
    (hasDerivAt_const_mul_exp 112 (-3) s)).fun_sub
    (hasDerivAt_const_mul_exp 71 (-4) s)
  refine h.congr_deriv ?_
  simp only [limitMomentForcing_succ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, Nat.sub_zero, Nat.sub_self, Nat.reduceSub, limitMoment_zero,
    limitMoment_one_one_const_one_1, limitMoment_one_one_const_one_2,
    limitMoment_one_one_const_one_3]
  have h2 : Real.exp (-2 * s) = Real.exp (-s) ^ 2 := by simpa using exp_neg_mul_eq_pow 2 s
  have h3 : Real.exp (-3 * s) = Real.exp (-s) ^ 3 := by simpa using exp_neg_mul_eq_pow 3 s
  have h4 : Real.exp (-4 * s) = Real.exp (-s) ^ 4 := by simpa using exp_neg_mul_eq_pow 4 s
  rw [h2, h3, h4]; push_cast; ring

/-- Explicit fifth limiting moment for $\alpha = 1, c = 1, a_k = 1$:
$m_5(t) = 2312 - 5780 e^{-t} + 3460 e^{-2t} + 1880 e^{-3t} - 2530 e^{-4t} + 659 e^{-5t}$. -/
theorem limitMoment_one_one_const_one_5 (t : ℝ) :
    limitMoment 1 1 (fun _ ↦ 1) 5 t =
      2312 - 5780 * Real.exp (-t) + 3460 * Real.exp (-2 * t) +
        1880 * Real.exp (-3 * t) - 2530 * Real.exp (-4 * t) + 659 * Real.exp (-5 * t) := by
  refine eq_limitMoment_one_one_of_ode 4
    (fun s ↦ 2312 - 5780 * Real.exp (-s) + 3460 * Real.exp (-2 * s) +
      1880 * Real.exp (-3 * s) - 2530 * Real.exp (-4 * s) + 659 * Real.exp (-5 * s))
    (by norm_num) (fun s ↦ ?_) t
  have h := (((((hasDerivAt_const s (2312 : ℝ)).fun_sub
    (hasDerivAt_const_mul_exp_neg 5780 s)).fun_add
    (hasDerivAt_const_mul_exp 3460 (-2) s)).fun_add
    (hasDerivAt_const_mul_exp 1880 (-3) s)).fun_sub
    (hasDerivAt_const_mul_exp 2530 (-4) s)).fun_add
    (hasDerivAt_const_mul_exp 659 (-5) s)
  refine h.congr_deriv ?_
  simp only [limitMomentForcing_succ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, Nat.sub_zero, Nat.sub_self, Nat.reduceSub, limitMoment_zero,
    limitMoment_one_one_const_one_1, limitMoment_one_one_const_one_2,
    limitMoment_one_one_const_one_3, limitMoment_one_one_const_one_4]
  have h2 : Real.exp (-2 * s) = Real.exp (-s) ^ 2 := by simpa using exp_neg_mul_eq_pow 2 s
  have h3 : Real.exp (-3 * s) = Real.exp (-s) ^ 3 := by simpa using exp_neg_mul_eq_pow 3 s
  have h4 : Real.exp (-4 * s) = Real.exp (-s) ^ 4 := by simpa using exp_neg_mul_eq_pow 4 s
  have h5 : Real.exp (-5 * s) = Real.exp (-s) ^ 5 := by simpa using exp_neg_mul_eq_pow 5 s
  rw [h2, h3, h4, h5]; push_cast; ring

/-- Exact fourth stationary moment for $\alpha = 1, c = 1$: $C_{4, 0} = 296$. -/
theorem stationaryMoment_one_one_four : stationaryMoment 1 1 4 = 296 := by
  simp [Finset.sum_range_succ]; norm_num

/-- Counterexample showing that for $\alpha = 1, c = 1, a_k = 1$, the constant term $C_{4, 0}$
equals $296 \neq 96$, and the expression with leading term $96$ differs from $m_4(t)$ by $200$ at
every $t \in \mathbb{R}$ (in particular evaluating to $-199 \neq 1 = m_4(0)$ at $t = 0$). -/
theorem errata_example_m4_constant_term_ne_96 :
    (∀ t : ℝ, limitMoment 1 1 (fun _ ↦ 1) 4 t ≠
      96 - 592 * Real.exp (-t) + 256 * Real.exp (-2 * t) +
        112 * Real.exp (-3 * t) - 71 * Real.exp (-4 * t)) ∧
      limitMomentCoeff 1 1 (fun _ ↦ 1) 4 0 = 296 ∧
      limitMomentCoeff 1 1 (fun _ ↦ 1) 4 0 ≠ 96 := by
  have hC : limitMomentCoeff 1 1 (fun _ ↦ 1) 4 0 = 296 := by
    rw [limitMomentCoeff_zero_eq_stationaryMoment, stationaryMoment_one_one_four]
  refine ⟨fun t ht ↦ ?_, hC, by rw [hC]; norm_num⟩
  rw [limitMoment_one_one_const_one_4] at ht
  linarith

/-- Counterexample showing that for $k = 1$, $F(t) = 1$, and $\phi_0 = 0$, no differentiable
function $\psi : \mathbb{R} \to \mathbb{R}$ can satisfy both $\psi'(t) = -\psi(t) + 1$ and the
constant condition $\psi(t) = 0$ for all $t \in \mathbb{R}$. -/
theorem errata_lem_ODE1_const_psi_false :
    ¬ ∃ ψ : ℝ → ℝ, (∀ t : ℝ, HasDerivAt ψ (-1 * ψ t + 1) t) ∧ (∀ t : ℝ, ψ t = 0) := by
  rintro ⟨ψ, hd, h0⟩
  have h1 := hd 0
  rw [funext h0] at h1
  linarith [h1.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))]

end ExplicitExample

end Papers.arxiv_2004_14613
end
