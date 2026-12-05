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

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ConfluentAsymptotics
public import Mathlib.MeasureTheory.Measure.ResolventTransform
public import Papers.arxiv_2004_14613.JacobiEquilibrium

import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Tricomi Confluent Hypergeometric Stieltjes Transform of $\nu_{\alpha, c}$

This module derives the Tricomi confluent hypergeometric Stieltjes transform representation of the
high-temperature $\beta$-Laguerre equilibrium measure
`Papers.arxiv_2004_14613.laguerreEquilibriumMeasure` ($\nu_{\alpha, c}$, $\alpha > 0$, $c > 0$):

1. Defines `Papers.arxiv_2004_14613.tricomiStieltjes` in terms of `Complex.kummerU`, proving
   negative-real reality and strict positivity, the complex Riccati ODE
   $w f'(w) - (w + \alpha - 1) f(w) - c w f(w)^2 + 1 = 0$, and the large-argument asymptotic
   $w \cdot f(w) \to 1$.
2. Proves uniqueness of nonnegative decaying solutions to the Riccati ODE on $(0, \infty)$.
3. Derives the Volterra / Laplace-transform equation satisfied by $\nu_{\alpha, c}$ and identifies
   `MeasureTheory.resolventTransform (laguerreEquilibriumMeasure α c hα hc : Measure ℝ) z` with
   `tricomiStieltjes α c z` on the left half-plane $\mathrm{Re}\,z < 0$.

## Main declarations

* `Papers.arxiv_2004_14613.tricomiStieltjes`, `Papers.arxiv_2004_14613.tricomiStieltjes_def`,
  `Papers.arxiv_2004_14613.tricomiStieltjes_neg_ofReal_im`,
  `Papers.arxiv_2004_14613.tricomiStieltjes_neg_ofReal_re_pos`,
  `Papers.arxiv_2004_14613.tricomiStieltjes_riccati_ode`,
  `Papers.arxiv_2004_14613.tendsto_mul_tricomiStieltjes_neg_ofReal_atTop`,
  `Papers.arxiv_2004_14613.eq_of_riccati_ode_of_tendsto_zero`,
  `Papers.arxiv_2004_14613.laplace_volterra_laguerreEquilibriumMeasure`,
  `Papers.arxiv_2004_14613.resolventTransform_laguerreEquilibriumMeasure_neg_ofReal`,
  `Papers.arxiv_2004_14613.kummerU_mul_resolventTransform_laguerreEquilibriumMeasure`,
  `Papers.arxiv_2004_14613.resolventTransform_laguerreEquilibriumMeasure_eq_tricomiStieltjes`,
  `Papers.arxiv_2004_14613.tricomiStieltjes_one_one_neg_one_ne_zero`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2004.14613`), Subsection 3.4, lines 670–675
(Stieltjes transform of $\nu_{\alpha, c}$ via Tricomi's confluent hypergeometric function $\Psi$).
-/

public section

noncomputable section

open MeasureTheory Filter Set
open scoped Nat Topology

namespace Papers.arxiv_2004_14613

/-! ### Part 4: Tricomi Confluent Hypergeometric Stieltjes Transform -/

/-- Tricomi confluent hypergeometric ratio representing the Stieltjes transform of
$\nu_{\alpha, c}$ on the left half-plane $\mathrm{Re}\,z < 0$:
$S_{\alpha, c}(z) = \Psi(c + 1, 2 - \alpha; -z) / \Psi(c, 1 - \alpha; -z)$. -/
def tricomiStieltjes (α c : ℝ) (z : ℂ) : ℂ :=
  Complex.kummerU ((c + 1 : ℝ) : ℂ) ((2 - α : ℝ) : ℂ) (-z) /
    Complex.kummerU (c : ℂ) ((1 - α : ℝ) : ℂ) (-z)

/-- Definitional formula for `tricomiStieltjes`. -/
lemma tricomiStieltjes_def (α c : ℝ) (z : ℂ) :
    tricomiStieltjes α c z =
      Complex.kummerU ((c + 1 : ℝ) : ℂ) ((2 - α : ℝ) : ℂ) (-z) /
        Complex.kummerU (c : ℂ) ((1 - α : ℝ) : ℂ) (-z) := by rfl

/-- Along the negative real axis $z = -w$, `tricomiStieltjes α c (-w)` is real. -/
@[simp]
theorem tricomiStieltjes_neg_ofReal_im (α c w : ℝ) :
    (tricomiStieltjes α c (-(w : ℂ))).im = 0 := by
  rw [tricomiStieltjes_def, neg_neg]
  have h1 : Complex.kummerU ((c + 1 : ℝ) : ℂ) ((2 - α : ℝ) : ℂ) (w : ℂ) =
      ((Complex.kummerU ((c + 1 : ℝ) : ℂ) ((2 - α : ℝ) : ℂ) (w : ℂ)).re : ℂ) :=
    Complex.ext rfl (by simpa using Complex.kummerU_ofReal_im (c + 1) (2 - α) w)
  have h2 : Complex.kummerU (c : ℂ) ((1 - α : ℝ) : ℂ) (w : ℂ) =
      ((Complex.kummerU (c : ℂ) ((1 - α : ℝ) : ℂ) (w : ℂ)).re : ℂ) :=
    Complex.ext rfl (by simpa using Complex.kummerU_ofReal_im c (1 - α) w)
  rw [h1, h2, ← Complex.ofReal_div, Complex.ofReal_im]

/-- Along the negative real axis $z = -w$ ($w > 0$), `tricomiStieltjes α c (-w)` has strictly
positive real part for $c > 0$. -/
theorem tricomiStieltjes_neg_ofReal_re_pos (α : ℝ) {c w : ℝ} (hc : 0 < c) (hw : 0 < w) :
    0 < (tricomiStieltjes α c (-(w : ℂ))).re := by
  rw [tricomiStieltjes_def, neg_neg]
  have h1 : Complex.kummerU ((c + 1 : ℝ) : ℂ) ((2 - α : ℝ) : ℂ) (w : ℂ) =
      ((Complex.kummerU ((c + 1 : ℝ) : ℂ) ((2 - α : ℝ) : ℂ) (w : ℂ)).re : ℂ) :=
    Complex.ext rfl (by simpa using Complex.kummerU_ofReal_im (c + 1) (2 - α) w)
  have h2 : Complex.kummerU (c : ℂ) ((1 - α : ℝ) : ℂ) (w : ℂ) =
      ((Complex.kummerU (c : ℂ) ((1 - α : ℝ) : ℂ) (w : ℂ)).re : ℂ) :=
    Complex.ext rfl (by simpa using Complex.kummerU_ofReal_im c (1 - α) w)
  rw [h1, h2, ← Complex.ofReal_div, Complex.ofReal_re]
  exact div_pos (Complex.kummerU_ofReal_re_pos (by linarith) (2 - α) hw)
    (Complex.kummerU_ofReal_re_pos hc (1 - α) hw)

/-- **Complex Riccati differential equation for the Tricomi ratio**: for $c > 0$ and
$w \in \mathbb{C}$ with $\mathrm{Re}\,w > 0$ and $\Psi(c, 1 - \alpha; w) \ne 0$, the function
$f(w) = \Psi(c + 1, 2 - \alpha; w) / \Psi(c, 1 - \alpha; w)$ is differentiable at $w$ and satisfies
$w f'(w) - (w + \alpha - 1) f(w) - c w f(w)^2 + 1 = 0$. -/
theorem tricomiStieltjes_riccati_ode (α : ℝ) {c : ℝ} (hc : 0 < c) {w : ℂ} (hw : 0 < w.re)
    (hne : Complex.kummerU (c : ℂ) ((1 - α : ℝ) : ℂ) w ≠ 0) :
    let f : ℂ → ℂ := fun ζ ↦ tricomiStieltjes α c (-ζ)
    DifferentiableAt ℂ f w ∧
      w * deriv f w - (w + (α : ℂ) - 1) * f w - (c : ℂ) * w * f w ^ 2 + 1 = 0 := by
  intro f
  let a : ℂ := (c : ℂ); let b : ℂ := ((1 - α : ℝ) : ℂ)
  have ha : 0 < a.re := by simpa [a] using hc
  have ha1 : 0 < (a + 1).re := by simp [a]; linarith
  have ha0 : a ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hf_eq : f = fun ζ ↦ Complex.kummerU (a + 1) (b + 1) ζ / Complex.kummerU a b ζ := by
    ext ζ; simp [f, tricomiStieltjes_def, a, b,
      show ((2 - α : ℝ) : ℂ) = ((1 - α : ℝ) : ℂ) + 1 by push_cast; ring]
  have hf_der : HasDerivAt f
      ((-(a + 1) * Complex.kummerU (a + 1 + 1) (b + 1 + 1) w * Complex.kummerU a b w -
        Complex.kummerU (a + 1) (b + 1) w * (-a * Complex.kummerU (a + 1) (b + 1) w)) /
        Complex.kummerU a b w ^ 2) w := by
    rw [hf_eq]; exact (Complex.hasDerivAt_kummerU ha1 (b + 1) hw).div
      (Complex.hasDerivAt_kummerU ha b hw) hne
  refine ⟨hf_der.differentiableAt, ?_⟩
  have hode := Complex.kummerU_ode ha b hw
  have hd1_ev : deriv (Complex.kummerU a b) =ᶠ[𝓝 w]
      fun ζ ↦ -a * Complex.kummerU (a + 1) (b + 1) ζ := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw] with ζ hζ
    exact Complex.deriv_kummerU ha b hζ
  have hd2 : deriv (deriv (Complex.kummerU a b)) w =
      a * (a + 1) * Complex.kummerU (a + 1 + 1) (b + 1 + 1) w := by
    rw [hd1_ev.deriv_eq, ((Complex.hasDerivAt_kummerU ha1 (b + 1) hw).const_mul (-a)).deriv]; ring
  rw [hd2, Complex.deriv_kummerU ha b hw] at hode
  have hU2 : w * (a + 1) * Complex.kummerU (a + 1 + 1) (b + 1 + 1) w =
      -(w + (α : ℂ) - 1) * Complex.kummerU (a + 1) (b + 1) w + Complex.kummerU a b w := by
    have hbw : b - w = -(w + (α : ℂ) - 1) := by simp [b]; ring
    have hmul : a * (w * (a + 1) * Complex.kummerU (a + 1 + 1) (b + 1 + 1) w -
        ((b - w) * Complex.kummerU (a + 1) (b + 1) w + Complex.kummerU a b w)) = 0 := by
      linear_combination hode
    rw [hbw] at hmul; exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left ha0)
  rw [hf_der.deriv, hf_eq]; dsimp only
  let U0 := Complex.kummerU a b w
  let U1 := Complex.kummerU (a + 1) (b + 1) w
  let U2 := Complex.kummerU (a + 1 + 1) (b + 1 + 1) w
  change w * ((-(a + 1) * U2 * U0 - U1 * (-a * U1)) / U0 ^ 2) -
    (w + (α : ℂ) - 1) * (U1 / U0) - (c : ℂ) * w * (U1 / U0) ^ 2 + 1 = 0
  have hne0 : U0 ≠ 0 := hne
  have hU2' : w * (a + 1) * U2 = -(w + (α : ℂ) - 1) * U1 + U0 := hU2
  have hc_a : (c : ℂ) = a := rfl
  rw [hc_a]
  have hnum : U0 * (-(w * (a + 1) * U2) - (w + (α : ℂ) - 1) * U1 + U0) = 0 := by
    linear_combination -U0 * hU2'
  have halg : w * ((-(a + 1) * U2 * U0 - U1 * (-a * U1)) / U0 ^ 2) -
      (w + (α : ℂ) - 1) * (U1 / U0) - a * w * (U1 / U0) ^ 2 + 1 =
      (U0 * (-(w * (a + 1) * U2) - (w + (α : ℂ) - 1) * U1 + U0)) / U0 ^ 2 := by
    field_simp [hne0]; ring
  rw [halg, hnum, zero_div]

/-- **Large-argument asymptotic of `tricomiStieltjes`**: along the negative real axis $z = -w$,
$w \cdot \mathrm{tricomiStieltjes}(\alpha, c; -w) \to 1$ as $w \to +\infty$. -/
theorem tendsto_mul_tricomiStieltjes_neg_ofReal_atTop (α : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun w : ℝ ↦ (w : ℂ) * tricomiStieltjes α c (-(w : ℂ))) atTop (𝓝 1) := by
  have hdiv := (Complex.tendsto_cpow_mul_kummerU_ofReal_atTop (a := ((c + 1 : ℝ) : ℂ))
      (by simpa using (by linarith : (0 : ℝ) < c + 1)) ((2 - α : ℝ) : ℂ)).div
    (Complex.tendsto_cpow_mul_kummerU_ofReal_atTop (a := (c : ℂ)) (by simpa using hc)
      ((1 - α : ℝ) : ℂ)) one_ne_zero
  rw [div_one] at hdiv; refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with w hw
  have hw0 : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw.ne'
  have hpow : (w : ℂ) ^ ((c + 1 : ℝ) : ℂ) = (w : ℂ) * (w : ℂ) ^ (c : ℂ) := by
    rw [Complex.ofReal_add, Complex.ofReal_one, Complex.cpow_add _ _ hw0,
      Complex.cpow_one, mul_comm]
  have hpow0 : (w : ℂ) ^ (c : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hw0)
  change ((w : ℂ) ^ ((c + 1 : ℝ) : ℂ) *
      Complex.kummerU ((c + 1 : ℝ) : ℂ) ((2 - α : ℝ) : ℂ) (w : ℂ)) /
    ((w : ℂ) ^ (c : ℂ) * Complex.kummerU (c : ℂ) ((1 - α : ℝ) : ℂ) (w : ℂ)) = _
  rw [tricomiStieltjes_def, neg_neg, hpow]; field_simp [hpow0]

/-- **Uniqueness of nonnegative decaying solutions to the Riccati ODE on $(0, \infty)$**:
if $f, g : \mathbb{R} \to \mathbb{R}$ are nonnegative on $(0, \infty)$, tend to $0$ at $+\infty$,
and both satisfy $w y'(w) - (w + \alpha - 1) y(w) - c w y(w)^2 + 1 = 0$ on $(0, \infty)$
($c > 0$), then $f(w) = g(w)$ for all $w > 0$. -/
theorem eq_of_riccati_ode_of_tendsto_zero {α c : ℝ} (hc : 0 < c) {f g : ℝ → ℝ}
    (hf_nn : ∀ w > 0, 0 ≤ f w) (hg_nn : ∀ w > 0, 0 ≤ g w)
    (hf_der : ∀ w > 0, DifferentiableAt ℝ f w) (hg_der : ∀ w > 0, DifferentiableAt ℝ g w)
    (hf_ode : ∀ w > 0, w * deriv f w - (w + α - 1) * f w - c * w * f w ^ 2 + 1 = 0)
    (hg_ode : ∀ w > 0, w * deriv g w - (w + α - 1) * g w - c * w * g w ^ 2 + 1 = 0)
    (hf_lim : Tendsto f atTop (𝓝 0)) (hg_lim : Tendsto g atTop (𝓝 0)) :
    ∀ w > 0, f w = g w := by
  let h : ℝ → ℝ := fun w ↦ f w - g w
  have hh_der : ∀ w > 0, HasDerivAt h (deriv f w - deriv g w) w := fun w hw ↦
    (hf_der w hw).hasDerivAt.sub (hg_der w hw).hasDerivAt
  have hh_ode : ∀ w > 0, deriv h w = (1 + (α - 1) / w + c * (f w + g w)) * h w := fun w hw ↦ by
    have hdiff : w * (deriv f w - deriv g w) = (w + α - 1 + c * w * (f w + g w)) * (f w - g w) := by
      linear_combination hf_ode w hw - hg_ode w hw
    rw [(hh_der w hw).deriv]; field_simp [hw.ne']; linarith
  let W₀ : ℝ := max 1 (2 * |α - 1|)
  have hW₀_pos : 0 < W₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hzero_large : ∀ w ≥ W₀, h w = 0 := by
    have hmono : MonotoneOn (fun w ↦ h w ^ 2) (Ici W₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici W₀)
        (fun w hw ↦ ((hh_der w (lt_of_lt_of_le hW₀_pos hw)).continuousAt.pow 2).continuousWithinAt)
        (fun w hw ↦ ((hh_der w (lt_of_lt_of_le hW₀_pos (interior_subset hw))).pow
          2).differentiableAt.differentiableWithinAt) fun w hw ↦ ?_
      have hw_ge : W₀ ≤ w := interior_subset hw
      have hw_pos : 0 < w := lt_of_lt_of_le hW₀_pos hw_ge
      have hsqd : HasDerivAt (fun t ↦ h t ^ 2) (2 * h w ^ (2 - 1) * (deriv f w - deriv g w)) w :=
        (hh_der w hw_pos).pow 2
      rw [hsqd.deriv, ← (hh_der w hw_pos).deriv, hh_ode w hw_pos]
      have h2a : 2 * |α - 1| ≤ w := (le_max_right _ _).trans hw_ge
      have hcoeff : 0 ≤ 1 + (α - 1) / w + c * (f w + g w) := by
        have habs : -1 / 2 ≤ (α - 1) / w := by
          rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hw_pos]; linarith [neg_abs_le (α - 1)]
        have hcfg : 0 ≤ c * (f w + g w) :=
          mul_nonneg hc.le (add_nonneg (hf_nn w hw_pos) (hg_nn w hw_pos))
        linarith
      have hrew : 2 * h w ^ (2 - 1) * ((1 + (α - 1) / w + c * (f w + g w)) * h w) =
          2 * (1 + (α - 1) / w + c * (f w + g w)) * h w ^ 2 := by ring
      rw [hrew]; exact mul_nonneg (mul_nonneg zero_le_two hcoeff) (sq_nonneg _)
    have hlim0 : Tendsto (fun w ↦ h w ^ 2) atTop (𝓝 0) := by
      simpa [h] using (hf_lim.sub hg_lim).pow 2
    intro w hw
    have hle0 : h w ^ 2 ≤ 0 := ge_of_tendsto hlim0 <| by
      filter_upwards [eventually_ge_atTop w] with u hu; exact hmono hw (hw.trans hu) hu
    exact sq_eq_zero_iff.mp (le_antisymm hle0 (sq_nonneg _))
  intro w hw
  rcases le_total W₀ w with hw_ge | hw_le
  · exact sub_eq_zero.mp (hzero_large w hw_ge)
  · let psi : ℝ → ℝ := fun u ↦ (u ^ (1 - α) * Real.exp (-u) * h u) ^ 2
    have hpsi_mono : MonotoneOn psi (Icc w W₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc w W₀) ?_ ?_ ?_
      · intro u hu
        have hu_pos : 0 < u := lt_of_lt_of_le hw hu.1
        exact (((Real.continuousAt_rpow_const u (1 - α) (Or.inl hu_pos.ne')).mul
          (Real.continuous_exp.comp continuous_neg).continuousAt).mul
          (hh_der u hu_pos).continuousAt |>.pow 2).continuousWithinAt
      · intro u hu
        have hu_pos : 0 < u := lt_of_lt_of_le hw (interior_subset hu).1
        exact ((((Real.hasDerivAt_rpow_const (Or.inl hu_pos.ne')).differentiableAt.mul
          (hasDerivAt_id u).neg.exp.differentiableAt).mul
          (hh_der u hu_pos).differentiableAt).pow 2).differentiableWithinAt
      · intro u hu
        have hu_pos : 0 < u := lt_of_lt_of_le hw (interior_subset hu).1
        have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ (1 - α)) ((1 - α) * u ^ (1 - α - 1)) u :=
          Real.hasDerivAt_rpow_const (Or.inl hu_pos.ne')
        have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-u)) u := by
          simpa using (hasDerivAt_id u).neg.exp
        have hsqd : HasDerivAt psi
            (2 * (u ^ (1 - α) * Real.exp (-u) * h u) ^ (2 - 1) *
              (((1 - α) * u ^ (1 - α - 1) * Real.exp (-u) +
                u ^ (1 - α) * -Real.exp (-u)) * h u +
                u ^ (1 - α) * Real.exp (-u) * (deriv f u - deriv g u))) u :=
          ((hd1.mul hd2).mul (hh_der u hu_pos)).pow 2
        rw [hsqd.deriv, ← (hh_der u hu_pos).deriv, hh_ode u hu_pos]
        have hupow : u ^ (1 - α - 1) = u ^ (1 - α) / u := by
          rw [Real.rpow_sub hu_pos, Real.rpow_one]
        have hfactor :
            ((1 - α) * u ^ (1 - α - 1) * Real.exp (-u) + u ^ (1 - α) * -Real.exp (-u)) * h u +
              u ^ (1 - α) * Real.exp (-u) * ((1 + (α - 1) / u + c * (f u + g u)) * h u) =
            c * (f u + g u) * (u ^ (1 - α) * Real.exp (-u) * h u) := by
          rw [hupow]; field_simp [hu_pos.ne']; ring
        rw [pow_one, hfactor]
        have hrew : 2 * (u ^ (1 - α) * Real.exp (-u) * h u) *
            (c * (f u + g u) * (u ^ (1 - α) * Real.exp (-u) * h u)) =
            2 * c * (f u + g u) * (u ^ (1 - α) * Real.exp (-u) * h u) ^ 2 := by ring
        rw [hrew]
        exact mul_nonneg (mul_nonneg (by positivity)
          (add_nonneg (hf_nn u hu_pos) (hg_nn u hu_pos))) (sq_nonneg _)
    have hpsi_le : psi w ≤ 0 := by
      have := hpsi_mono ⟨le_rfl, hw_le⟩ ⟨hw_le, le_rfl⟩ hw_le
      simpa [psi, hzero_large W₀ le_rfl] using this
    have hprod0 := sq_eq_zero_iff.mp (le_antisymm hpsi_le (sq_nonneg _))
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod0).resolve_left
      (mul_pos (Real.rpow_pos_of_pos hw _) (Real.exp_pos _)).ne')

section ResolventRiccatiBridge

private lemma integrable_inv_add_laguerre {α c : ℝ} (hα : 0 < α) (hc : 0 < c) {w : ℝ}
    (hw : 0 < w) :
    Integrable (fun x : ℝ ↦ (x + w)⁻¹) (laguerreEquilibriumMeasure α c hα hc : Measure ℝ) := by
  refine (integrable_const w⁻¹).mono'
    ((measurable_id.add measurable_const).inv).aestronglyMeasurable ?_
  filter_upwards [ae_nonneg_laguerreEquilibriumMeasure hα hc] with x hx
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
  exact inv_anti₀ hw (by linarith)

private lemma resolventTransform_neg_ofReal_eq {α c : ℝ} (hα : 0 < α) (hc : 0 < c) (w : ℝ) :
    resolventTransform (laguerreEquilibriumMeasure α c hα hc : Measure ℝ) (-(w : ℂ)) =
      ((∫ x : ℝ, (x + w)⁻¹ ∂(laguerreEquilibriumMeasure α c hα hc : Measure ℝ) : ℝ) : ℂ) := by
  rw [resolventTransform_apply]
  have hcongr :
      ∫ x : ℝ, resolvent (-(w : ℂ)) x ∂(laguerreEquilibriumMeasure α c hα hc : Measure ℝ) =
      ∫ x : ℝ, (((x + w)⁻¹ : ℝ) : ℂ) ∂(laguerreEquilibriumMeasure α c hα hc : Measure ℝ) :=
    integral_congr_ae (ae_of_all _ fun x ↦ by
      simp only [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap, sub_neg_eq_add,
        Complex.ofReal_inv, Complex.ofReal_add])
  rw [hcongr]; exact integral_ofReal

private lemma moment_term_le {α c : ℝ} (hα : 0 < α) (hc : 0 < c) {s : ℝ} (hs : 0 ≤ s) (k : ℕ) :
    s ^ k / (k.factorial : ℝ) * selfConvolutiveMoment α c k ≤ (s * (α + c + 1)) ^ k := by
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  calc _ ≤ s ^ k / (k.factorial : ℝ) * ((α + c + 1) ^ k * (k.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left (selfConvolutiveMoment_le_factorial hα hc k) (by positivity)
    _ = (s * (α + c + 1)) ^ k := by rw [mul_pow]; field_simp [hfac.ne']

private lemma laplace_eq_tsum_moments {α c : ℝ} (hα : 0 < α) (hc : 0 < c) {t : ℝ}
    (ht : |t| < (α + c + 1)⁻¹) :
    ∫ x : ℝ, Real.exp (-t * x) ∂(laguerreEquilibriumMeasure α c hα hc : Measure ℝ) =
      ∑' k : ℕ, (-t) ^ k / (k.factorial : ℝ) * selfConvolutiveMoment α c k := by
  let μ : Measure ℝ := laguerreEquilibriumMeasure α c hα hc
  let R : ℝ := α + c + 1; have hR : 0 < R := by positivity
  have htR : |t| * R < 1 := (mul_lt_mul_of_pos_right ht hR).trans_eq (inv_mul_cancel₀ hR.ne')
  have hterm_int : ∀ k : ℕ, Integrable (fun x : ℝ ↦ (-t * x) ^ k / (k.factorial : ℝ)) μ :=
    fun k ↦ by
      have hrew : (fun x : ℝ ↦ (-t * x) ^ k / (k.factorial : ℝ)) =
          fun x : ℝ ↦ ((-t) ^ k / (k.factorial : ℝ)) * x ^ k := by ext x; rw [mul_pow]; ring
      rw [hrew]; exact (integrable_pow_laguerreEquilibriumMeasure hα hc k).const_mul _
  have hterm_norm : ∀ k : ℕ,
      ∫ x : ℝ, ‖(-t * x) ^ k / (k.factorial : ℝ)‖ ∂μ ≤ (|t| * R) ^ k := fun k ↦ by
    have hae : (fun x : ℝ ↦ ‖(-t * x) ^ k / (k.factorial : ℝ)‖) =ᵐ[μ]
        fun x : ℝ ↦ (|t| ^ k / (k.factorial : ℝ)) * x ^ k := by
      filter_upwards [ae_nonneg_laguerreEquilibriumMeasure hα hc] with x hx
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_mul, abs_neg, abs_of_nonneg hx,
        abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ (k.factorial : ℝ)), mul_pow,
        mul_div_right_comm]
    rw [integral_congr_ae hae, integral_const_mul,
      integral_pow_laguerreEquilibriumMeasure_eq_selfConvolutive hα hc k]
    exact moment_term_le hα hc (abs_nonneg t) k
  have hsum_norm : Summable fun k : ℕ ↦ ∫ x : ℝ, ‖(-t * x) ^ k / (k.factorial : ℝ)‖ ∂μ :=
    (summable_geometric_of_lt_one (by positivity) htR).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hterm_norm
  have hswap := integral_tsum_of_summable_integral_norm hterm_int hsum_norm
  have hexp_eq : (fun x : ℝ ↦ ∑' k : ℕ, (-t * x) ^ k / (k.factorial : ℝ)) =
      fun x : ℝ ↦ Real.exp (-t * x) := by
    ext x; rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [hexp_eq] at hswap; rw [← hswap]
  refine tsum_congr fun k ↦ ?_
  have hrew : (fun x : ℝ ↦ (-t * x) ^ k / (k.factorial : ℝ)) =
      fun x : ℝ ↦ ((-t) ^ k / (k.factorial : ℝ)) * x ^ k := by ext x; rw [mul_pow]; ring
  rw [hrew, integral_const_mul, integral_pow_laguerreEquilibriumMeasure_eq_selfConvolutive hα hc k]

private lemma hasDerivAt_sub_id (t u : ℝ) : HasDerivAt (fun x : ℝ ↦ t - x) (-1) u :=
  ((hasDerivAt_const u t).sub (hasDerivAt_id u)).congr_deriv (by ring)

private lemma integral_pow_div_fact_mul_sub {t : ℝ} (ht0 : 0 < t) (i j : ℕ) :
    ∫ u in Ioo (0 : ℝ) t, (u ^ i / (i.factorial : ℝ)) * ((t - u) ^ j / (j.factorial : ℝ)) =
      t ^ (i + j + 1) / ((i + j + 1).factorial : ℝ) := by
  have hdg : ∀ m : ℕ, ∀ u : ℝ,
      HasDerivAt (fun x : ℝ ↦ -((t - x) ^ (m + 1) / ((m + 1).factorial : ℝ)))
        ((t - u) ^ m / (m.factorial : ℝ)) u := fun m u ↦ by
    refine ((((hasDerivAt_sub_id t u).pow (m + 1)).div_const
      ((m + 1).factorial : ℝ)).neg).congr_deriv ?_
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Nat.add_sub_cancel]
    have hm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hm, hm1]
  have hcont_sub : ∀ m : ℕ, Continuous (fun u : ℝ ↦ (t - u) ^ m / (m.factorial : ℝ)) :=
    fun m ↦ by fun_prop
  have hcont_pow : ∀ m : ℕ, Continuous (fun u : ℝ ↦ u ^ m / (m.factorial : ℝ)) :=
    fun m ↦ by fun_prop
  induction i generalizing j with
  | zero =>
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, zero_add]
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht0.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hdg j u)
        ((hcont_sub j).intervalIntegrable 0 t)]
    simp [zero_pow (Nat.succ_ne_zero j)]
  | succ i ih =>
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht0.le]
    have hfu : ∀ u ∈ Set.uIcc 0 t,
        HasDerivAt (fun x : ℝ ↦ x ^ (i + 1) / ((i + 1).factorial : ℝ))
          (u ^ i / (i.factorial : ℝ)) u := fun u _ ↦ by
      refine ((hasDerivAt_pow (i + 1) u).div_const ((i + 1).factorial : ℝ)).congr_deriv ?_
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Nat.add_sub_cancel]
      have hi : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
      have hi1 : ((i : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hi, hi1]
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hfu (fun u _ ↦ hdg j u)
      ((hcont_pow i).intervalIntegrable 0 t) ((hcont_sub j).intervalIntegrable 0 t)
    simp only [sub_self, zero_pow (Nat.succ_ne_zero _), zero_div, neg_zero, mul_zero,
      zero_mul, sub_zero, mul_neg, intervalIntegral.integral_neg, sub_neg_eq_add,
      zero_add] at hibp
    have heq : (∫ x in (0 : ℝ)..t,
        x ^ (i + 1) / ((i + 1).factorial : ℝ) * ((t - x) ^ j / (j.factorial : ℝ))) =
        ∫ x in (0 : ℝ)..t,
          x ^ i / (i.factorial : ℝ) * ((t - x) ^ (j + 1) / ((j + 1).factorial : ℝ)) := by
      simpa only [neg_mul, intervalIntegral.integral_neg, neg_neg] using hibp
    rw [heq, intervalIntegral.integral_of_le ht0.le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ih (j + 1), show i + 1 + j + 1 = i + (j + 1) + 1 by omega]

private lemma laplace_volterra_small {α c : ℝ} (hα : 0 < α) (hc : 0 < c) {t : ℝ}
    (ht0 : 0 < t) (ht : t < (α + c + 1)⁻¹) :
    let L : ℝ → ℝ := fun s ↦
      ∫ x : ℝ, Real.exp (-s * x) ∂(laguerreEquilibriumMeasure α c hα hc : Measure ℝ)
    1 - (1 + t) * L t + (1 - α) * (∫ s in Ioo 0 t, L s) =
      c * ∫ u in Ioo 0 t, L u * L (t - u) := by
  intro L
  let R : ℝ := α + c + 1; have hR : 0 < R := by positivity
  have htR : t * R < 1 := (mul_lt_mul_of_pos_right ht hR).trans_eq (inv_mul_cancel₀ hR.ne')
  have hts : |t| < R⁻¹ := by rwa [abs_of_pos ht0]
  have hsu : ∀ s : ℝ, 0 < s → s < R⁻¹ →
      Summable fun k : ℕ ↦ ‖(-s) ^ k / (k.factorial : ℝ) * selfConvolutiveMoment α c k‖ := by
    intro s hs0 hsR
    have hsR' : s * R < 1 := (mul_lt_mul_of_pos_right hsR hR).trans_eq (inv_mul_cancel₀ hR.ne')
    refine (summable_geometric_of_lt_one (by positivity) hsR').of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_of_pos hs0,
      abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (selfConvolutiveMoment_nonneg hα.le hc.le k)]
    exact moment_term_le hα hc hs0.le k
  have hsumm_u := (hsu t ht0 ht).of_norm
  have hvol_Ioo : volume.real (Ioo (0 : ℝ) t) = t := by
    rw [Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal ht0.le]
  have hint_L : ∫ s in Ioo (0 : ℝ) t, L s =
      ∑' k : ℕ, (-1 : ℝ) ^ k * (t ^ (k + 1) / ((k + 1).factorial : ℝ)) *
        selfConvolutiveMoment α c k := by
    let F : ℕ → ℝ → ℝ := fun k s ↦ (-s) ^ k / (k.factorial : ℝ) * selfConvolutiveMoment α c k
    have hF_int : ∀ k : ℕ, IntegrableOn (F k) (Ioo 0 t) := fun k ↦
      (by fun_prop : Continuous (F k)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hF_norm : ∀ k : ℕ, ∫ s in Ioo (0 : ℝ) t, ‖F k s‖ ≤ t * (t * R) ^ k := fun k ↦ by
      have hbd : ∀ s ∈ Ioo (0 : ℝ) t, ‖F k s‖ ≤ (t * R) ^ k := fun s hs ↦ by
        dsimp only [F]
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg, abs_of_pos hs.1,
          abs_of_nonneg (Nat.cast_nonneg _),
          abs_of_nonneg (selfConvolutiveMoment_nonneg hα.le hc.le k)]
        exact (moment_term_le hα hc hs.1.le k).trans
          (pow_le_pow_left₀ (mul_nonneg hs.1.le hR.le) (mul_le_mul_of_nonneg_right hs.2.le hR.le) k)
      calc _ ≤ ∫ _s in Ioo (0 : ℝ) t, (t * R) ^ k :=
            setIntegral_mono_on (hF_int k).norm (integrableOn_const (by simp))
              measurableSet_Ioo hbd
        _ = t * (t * R) ^ k := by rw [setIntegral_const, hvol_Ioo, smul_eq_mul]
    have hsum_F : Summable fun k : ℕ ↦ ∫ s in Ioo (0 : ℝ) t, ‖F k s‖ :=
      ((summable_geometric_of_lt_one (by positivity) htR).mul_left t).of_nonneg_of_le
        (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_norm
    rw [setIntegral_congr_fun measurableSet_Ioo (fun s hs ↦ laplace_eq_tsum_moments hα hc
        (by rw [abs_of_pos hs.1]; exact hs.2.trans ht)),
      ← integral_tsum_of_summable_integral_norm hF_int hsum_F]
    refine tsum_congr fun k ↦ ?_
    have hrew : (fun s : ℝ ↦ F k s) = fun s : ℝ ↦
        ((-1 : ℝ) ^ k * selfConvolutiveMoment α c k) *
          ((s ^ k / (k.factorial : ℝ)) * ((t - s) ^ 0 / ((0 : ℕ).factorial : ℝ))) := by
      ext s; dsimp only [F]; rw [neg_eq_neg_one_mul, mul_pow]; simp; ring
    rw [hrew, integral_const_mul, integral_pow_div_fact_mul_sub ht0 k 0, add_zero]; ring
  have hconv_L : ∫ u in Ioo (0 : ℝ) t, L u * L (t - u) =
      ∑' k : ℕ, (-1 : ℝ) ^ k * (t ^ (k + 1) / ((k + 1).factorial : ℝ)) *
        ∑ i ∈ Finset.range (k + 1),
          selfConvolutiveMoment α c i * selfConvolutiveMoment α c (k - i) := by
    let F : ℕ → ℝ → ℝ := fun k u ↦
      (-1 : ℝ) ^ k * ∑ i ∈ Finset.range (k + 1),
        (u ^ i / (i.factorial : ℝ) * selfConvolutiveMoment α c i) *
          ((t - u) ^ (k - i) / ((k - i).factorial : ℝ) * selfConvolutiveMoment α c (k - i))
    have hF_pw : ∀ u ∈ Ioo (0 : ℝ) t, L u * L (t - u) = ∑' k : ℕ, F k u := fun u hu ↦ by
      have hLu := laplace_eq_tsum_moments hα hc (by rw [abs_of_pos hu.1]; exact hu.2.trans ht)
      have hLtu := laplace_eq_tsum_moments hα hc
        (by rw [abs_of_pos (sub_pos.mpr hu.2)]; exact (sub_lt_self t hu.1).trans ht)
      change (∫ x : ℝ, Real.exp (-u * x) ∂_) * (∫ x : ℝ, Real.exp (-(t - u) * x) ∂_) = _
      rw [hLu, hLtu, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (hsu u hu.1 (hu.2.trans ht))
        (hsu (t - u) (sub_pos.mpr hu.2) ((sub_lt_self t hu.1).trans ht))]
      refine tsum_congr fun k ↦ ?_; dsimp only [F]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i ≤ k := by rw [Finset.mem_range] at hi; omega
      rw [neg_eq_neg_one_mul u, neg_eq_neg_one_mul (t - u), mul_pow, mul_pow]
      have hp1 : (-1 : ℝ) ^ i * (-1 : ℝ) ^ (k - i) = (-1 : ℝ) ^ k := by
        rw [← pow_add, Nat.add_sub_cancel' hik]
      linear_combination (u ^ i / (i.factorial : ℝ) * selfConvolutiveMoment α c i) *
        ((t - u) ^ (k - i) / ((k - i).factorial : ℝ) * selfConvolutiveMoment α c (k - i)) * hp1
    have hF_int : ∀ k : ℕ, IntegrableOn (F k) (Ioo 0 t) := fun k ↦
      (by fun_prop : Continuous (F k)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hF_norm : ∀ k : ℕ, ∫ u in Ioo (0 : ℝ) t, ‖F k u‖ ≤ t * ((k : ℝ) + 1) * (t * R) ^ k :=
      fun k ↦ by
        have hbd : ∀ u ∈ Ioo (0 : ℝ) t, ‖F k u‖ ≤ ((k : ℝ) + 1) * (t * R) ^ k := fun u hu ↦ by
          dsimp only [F]; rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
          calc _ ≤ ∑ i ∈ Finset.range (k + 1), ‖(u ^ i / (i.factorial : ℝ) *
                  selfConvolutiveMoment α c i) * ((t - u) ^ (k - i) / ((k - i).factorial : ℝ) *
                  selfConvolutiveMoment α c (k - i))‖ := norm_sum_le _ _
            _ ≤ ∑ _i ∈ Finset.range (k + 1), (t * R) ^ k := by
                refine Finset.sum_le_sum fun i hi ↦ ?_
                have hik : i ≤ k := by rw [Finset.mem_range] at hi; omega
                have hnn1 : 0 ≤ u ^ i / (i.factorial : ℝ) * selfConvolutiveMoment α c i :=
                  mul_nonneg (div_nonneg (pow_nonneg hu.1.le i) (Nat.cast_nonneg _))
                    (selfConvolutiveMoment_nonneg hα.le hc.le i)
                have hnn2 : 0 ≤ (t - u) ^ (k - i) / ((k - i).factorial : ℝ) *
                    selfConvolutiveMoment α c (k - i) :=
                  mul_nonneg
                    (div_nonneg (pow_nonneg (sub_nonneg.mpr hu.2.le) _) (Nat.cast_nonneg _))
                    (selfConvolutiveMoment_nonneg hα.le hc.le (k - i))
                rw [Real.norm_of_nonneg (mul_nonneg hnn1 hnn2)]
                have h1 : u ^ i / (i.factorial : ℝ) * selfConvolutiveMoment α c i ≤ (t * R) ^ i :=
                  (moment_term_le hα hc hu.1.le i).trans
                    (pow_le_pow_left₀ (mul_nonneg hu.1.le hR.le)
                      (mul_le_mul_of_nonneg_right hu.2.le hR.le) i)
                have h2 : (t - u) ^ (k - i) / ((k - i).factorial : ℝ) *
                    selfConvolutiveMoment α c (k - i) ≤ (t * R) ^ (k - i) :=
                  (moment_term_le hα hc (sub_nonneg.mpr hu.2.le) (k - i)).trans
                    (pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hu.2.le) hR.le)
                      (mul_le_mul_of_nonneg_right (by linarith [hu.1]) hR.le) (k - i))
                exact (mul_le_mul h1 h2 hnn2 (pow_nonneg (mul_nonneg ht0.le hR.le) i)).trans_eq
                  (by rw [← pow_add, Nat.add_sub_cancel' hik])
            _ = ((k : ℝ) + 1) * (t * R) ^ k := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl
        calc _ ≤ ∫ _u in Ioo (0 : ℝ) t, ((k : ℝ) + 1) * (t * R) ^ k :=
              setIntegral_mono_on (hF_int k).norm (integrableOn_const (by simp))
                measurableSet_Ioo hbd
          _ = t * ((k : ℝ) + 1) * (t * R) ^ k := by
              rw [setIntegral_const, hvol_Ioo, smul_eq_mul]; ring
    have hsum_F : Summable fun k : ℕ ↦ ∫ u in Ioo (0 : ℝ) t, ‖F k u‖ := by
      have h0 := summable_geometric_of_lt_one (by positivity) htR
      have h1 : Summable fun k : ℕ ↦ (k : ℝ) * (t * R) ^ k := by
        simpa using summable_pow_mul_geometric_of_norm_lt_one 1
          (by rw [Real.norm_of_nonneg (by positivity)]; exact htR)
      exact (((h1.add h0).mul_left t).congr fun k ↦ by ring).of_nonneg_of_le
        (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hF_norm
    rw [setIntegral_congr_fun measurableSet_Ioo hF_pw,
      ← integral_tsum_of_summable_integral_norm hF_int hsum_F]
    refine tsum_congr fun k ↦ ?_; dsimp only [F]
    rw [integral_const_mul, integral_finsetSum]
    · rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i ≤ k := by rw [Finset.mem_range] at hi; omega
      have hrew : (fun u : ℝ ↦ (u ^ i / (i.factorial : ℝ) * selfConvolutiveMoment α c i) *
            ((t - u) ^ (k - i) / ((k - i).factorial : ℝ) * selfConvolutiveMoment α c (k - i))) =
          fun u : ℝ ↦ (selfConvolutiveMoment α c i * selfConvolutiveMoment α c (k - i)) *
            ((u ^ i / (i.factorial : ℝ)) * ((t - u) ^ (k - i) / ((k - i).factorial : ℝ))) := by
        ext u; ring
      rw [hrew, integral_const_mul, integral_pow_div_fact_mul_sub ht0 i (k - i),
        Nat.add_sub_cancel' hik]; ring
    · intro i _
      exact (by fun_prop : Continuous fun u : ℝ ↦
        (u ^ i / (i.factorial : ℝ) * selfConvolutiveMoment α c i) *
          ((t - u) ^ (k - i) / ((k - i).factorial : ℝ) *
            selfConvolutiveMoment α c (k - i))).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hL_eq := laplace_eq_tsum_moments hα hc hts
  have h1_sub_L : 1 - L t =
      ∑' k : ℕ, (-1 : ℝ) ^ k * (t ^ (k + 1) / ((k + 1).factorial : ℝ)) *
        selfConvolutiveMoment α c (k + 1) := by
    change 1 - (∫ x : ℝ, Real.exp (-t * x) ∂_) = _
    rw [hL_eq, hsumm_u.tsum_eq_zero_add]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, selfConvolutiveMoment_zero,
      one_mul, sub_add_cancel_left]
    rw [← tsum_neg]; refine tsum_congr fun k ↦ ?_
    rw [neg_eq_neg_one_mul t, mul_pow, pow_succ (-1 : ℝ)]; ring
  have ht_L : -(t * L t) =
      ∑' k : ℕ, (-1 : ℝ) ^ k * (t ^ (k + 1) / ((k + 1).factorial : ℝ)) *
        (-(((k : ℝ) + 1) * selfConvolutiveMoment α c k)) := by
    change -(t * ∫ x : ℝ, Real.exp (-t * x) ∂_) = _
    rw [hL_eq, ← tsum_mul_left, ← tsum_neg]; refine tsum_congr fun k ↦ ?_
    rw [neg_eq_neg_one_mul t, mul_pow, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    have hf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hf, hk1]
  have hS1 : Summable fun k : ℕ ↦
      (-1 : ℝ) ^ k * (t ^ (k + 1) / ((k + 1).factorial : ℝ)) *
        selfConvolutiveMoment α c (k + 1) := by
    refine ((summable_nat_add_iff 1).mpr hsumm_u).neg.congr fun k ↦ ?_
    rw [neg_eq_neg_one_mul t, mul_pow, pow_succ (-1 : ℝ)]; ring
  have hS2 : Summable fun k : ℕ ↦
      (-1 : ℝ) ^ k * (t ^ (k + 1) / ((k + 1).factorial : ℝ)) *
        (-(((k : ℝ) + 1) * selfConvolutiveMoment α c k)) := by
    refine (hsumm_u.mul_left t).neg.congr fun k ↦ ?_
    rw [neg_eq_neg_one_mul t, mul_pow, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    have hf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hf, hk1]
  have hS3 : Summable fun k : ℕ ↦
      (-1 : ℝ) ^ k * (t ^ (k + 1) / ((k + 1).factorial : ℝ)) * selfConvolutiveMoment α c k := by
    refine Summable.of_norm <|
      ((summable_geometric_of_lt_one (by positivity) htR).mul_left t).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (by positivity), abs_of_nonneg (selfConvolutiveMoment_nonneg hα.le hc.le k)]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1ne : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hstep : t ^ (k + 1) / ((k + 1).factorial : ℝ) * selfConvolutiveMoment α c k =
        (t / ((k : ℝ) + 1)) * (t ^ k / (k.factorial : ℝ) * selfConvolutiveMoment α c k) := by
      rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]; field_simp [hf, hk1ne]
    rw [hstep]
    exact mul_le_mul (div_le_self ht0.le hk1) (moment_term_le hα hc ht0.le k)
      (mul_nonneg (by positivity) (selfConvolutiveMoment_nonneg hα.le hc.le k)) ht0.le
  have hLHS : 1 - (1 + t) * L t + (1 - α) * (∫ s in Ioo 0 t, L s) =
      (1 - L t) + -(t * L t) + (1 - α) * (∫ s in Ioo 0 t, L s) := by ring
  rw [hLHS, h1_sub_L, ht_L, hint_L, hconv_L, ← tsum_mul_left, ← tsum_mul_left,
    ← hS1.tsum_add hS2, ← (hS1.add hS2).tsum_add (hS3.mul_left (1 - α))]
  exact tsum_congr fun k ↦ by rw [selfConvolutiveMoment_succ]; ring

private lemma laplace_deriv_bound {α c : ℝ} (hα : 0 < α) (hc : 0 < c) {z : ℂ} (hz : 0 < z.re) :
    let μ : Measure ℝ := laguerreEquilibriumMeasure α c hα hc
    let Lc : ℂ → ℂ := fun w ↦ ∫ x : ℝ, Complex.exp (-w * (x : ℂ)) ∂μ
    HasDerivAt Lc (∫ x : ℝ, -(x : ℂ) * Complex.exp (-z * (x : ℂ)) ∂μ) z ∧
      ‖∫ x : ℝ, -(x : ℂ) * Complex.exp (-z * (x : ℂ)) ∂μ‖ ≤ z.re⁻¹ := by
  intro μ Lc
  let r : ℝ := z.re / 2; have hr : 0 < r := half_pos hz
  have hxe : ∀ a : ℝ, 0 < a → ∀ x : ℝ, 0 ≤ x → x * Real.exp (-(a * x)) ≤ a⁻¹ := fun a ha x hx ↦ by
    have h1 : a * x ≤ Real.exp (a * x) :=
      (le_add_of_nonneg_right zero_le_one).trans
        (by simpa [add_comm] using Real.add_one_le_exp (a * x))
    rw [Real.exp_neg]
    calc x * (Real.exp (a * x))⁻¹ = a⁻¹ * ((a * x) / Real.exp (a * x)) := by
          rw [div_eq_mul_inv]; field_simp [ha.ne']
      _ ≤ a⁻¹ * 1 := by gcongr; exact (div_le_one (Real.exp_pos _)).mpr h1
      _ = a⁻¹ := mul_one _
  have hLc_int : Integrable (fun x : ℝ ↦ Complex.exp (-z * (x : ℂ))) μ := by
    refine (integrable_const (1 : ℝ)).mono'
      (by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (-z * (x : ℂ))).aestronglyMeasurable ?_
    filter_upwards [ae_nonneg_laguerreEquilibriumMeasure hα hc] with x hx
    rw [Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  have hdom : Integrable (fun x : ℝ ↦ x * Real.exp (-(r * x))) μ := by
    refine (integrable_const r⁻¹).mono'
      (by fun_prop : Continuous fun x : ℝ ↦ x * Real.exp (-(r * x))).aestronglyMeasurable ?_
    filter_upwards [ae_nonneg_laguerreEquilibriumMeasure hα hc] with x hx
    rw [Real.norm_of_nonneg (by positivity)]; exact hxe r hr x hx
  have hder := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun w x ↦ Complex.exp (-w * (x : ℂ)))
    (F' := fun w x ↦ -(x : ℂ) * Complex.exp (-w * (x : ℂ)))
    (bound := fun x ↦ x * Real.exp (-(r * x)))
    (Metric.ball_mem_nhds z hr)
    (Eventually.of_forall fun _ ↦
      (by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (-_ * (x : ℂ))).aestronglyMeasurable)
    hLc_int
    (by fun_prop : Continuous fun x : ℝ ↦
      -(x : ℂ) * Complex.exp (-z * (x : ℂ))).aestronglyMeasurable
    ?_ hdom ?_
  · refine ⟨hder.2, ?_⟩
    calc _ ≤ ∫ x : ℝ, ‖-(x : ℂ) * Complex.exp (-z * (x : ℂ))‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _x : ℝ, z.re⁻¹ ∂μ := by
          refine integral_mono_ae hder.1.norm (integrable_const _) ?_
          filter_upwards [ae_nonneg_laguerreEquilibriumMeasure hα hc] with x hx
          rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hx, Complex.norm_exp,
            Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
            mul_zero, sub_zero, neg_mul]
          exact hxe z.re hz x hx
      _ = z.re⁻¹ := by simp [integral_const, probReal_univ]
  · filter_upwards [ae_nonneg_laguerreEquilibriumMeasure hα hc] with x hx w hw
    have hw_re : r ≤ w.re := by
      have hdist : ‖w - z‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      have h1 := (abs_le.mp (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - z))).1
      dsimp [r] at hdist ⊢; linarith
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hx, Complex.norm_exp,
      Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hx
  · filter_upwards with x w _
    have hd : HasDerivAt (fun ζ : ℂ ↦ -ζ * (x : ℂ)) (-(x : ℂ)) w := by
      simpa using (hasDerivAt_id w).neg.mul_const (x : ℂ)
    exact hd.cexp.congr_deriv (by ring)

/-- **Laplace–Volterra equation for the equilibrium measure $\nu_{\alpha, c}$** on $(0, \infty)$. -/
theorem laplace_volterra_laguerreEquilibriumMeasure {α c : ℝ} (hα : 0 < α) (hc : 0 < c)
    {t : ℝ} (ht : 0 < t) :
    let L : ℝ → ℝ := fun s ↦
      ∫ x : ℝ, Real.exp (-s * x) ∂(laguerreEquilibriumMeasure α c hα hc : Measure ℝ)
    1 - (1 + t) * L t + (1 - α) * (∫ s in Ioo 0 t, L s) =
      c * ∫ u in Ioo 0 t, L u * L (t - u) := by
  let μ : Measure ℝ := laguerreEquilibriumMeasure α c hα hc
  let Lc : ℂ → ℂ := fun z ↦ ∫ x : ℝ, Complex.exp (-z * (x : ℂ)) ∂μ
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hLc_diff : DifferentiableOn ℂ Lc U := fun z hz ↦
    (laplace_deriv_bound hα hc hz).1.differentiableAt.differentiableWithinAt
  have hLc_cont : ContinuousOn Lc U := hLc_diff.continuousOn
  have hLc_cont_der : ContinuousOn (deriv Lc) U :=
    ((Complex.analyticOnNhd_iff_differentiableOn hU_open).mpr hLc_diff).deriv.continuousOn
  have hLc_norm_le : ∀ z : ℂ, 0 < z.re → ‖Lc z‖ ≤ 1 := fun z hz ↦ by
    have hint : Integrable (fun x : ℝ ↦ Complex.exp (-z * (x : ℂ))) μ := by
      refine (integrable_const (1 : ℝ)).mono'
        (by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (-z * (x : ℂ))).aestronglyMeasurable ?_
      filter_upwards [ae_nonneg_laguerreEquilibriumMeasure hα hc] with x hx
      rw [Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
      exact Real.exp_le_one_iff.mpr (by nlinarith)
    calc ‖Lc z‖ ≤ ∫ x : ℝ, ‖Complex.exp (-z * (x : ℂ))‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _x : ℝ, (1 : ℝ) ∂μ := by
          refine integral_mono_ae hint.norm (integrable_const 1) ?_
          filter_upwards [ae_nonneg_laguerreEquilibriumMeasure hα hc] with x hx
          rw [Complex.norm_exp, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
            Complex.ofReal_im, mul_zero, sub_zero]
          exact Real.exp_le_one_iff.mpr (by nlinarith)
      _ = 1 := by simp [integral_const, probReal_univ]
  have hre_mul : ∀ (w : ℂ) (s : ℝ), 0 < w.re → 0 < s → 0 < (w * (s : ℂ)).re :=
    fun w s hw hs ↦ by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      exact mul_pos hw hs
  have hscale_der : ∀ (w : ℂ) (s : ℝ), 0 < w.re → 0 < s →
      HasDerivAt (fun ζ : ℂ ↦ Lc (ζ * (s : ℂ))) ((s : ℂ) * deriv Lc (w * (s : ℂ))) w ∧
      ‖(s : ℂ) * deriv Lc (w * (s : ℂ))‖ ≤ w.re⁻¹ := fun w s hw hs ↦ by
    have hbd := laplace_deriv_bound hα hc (hre_mul w s hw hs)
    have h1 : HasDerivAt (fun ζ : ℂ ↦ ζ * (s : ℂ)) (s : ℂ) w := by
      simpa using (hasDerivAt_id w).mul_const (s : ℂ)
    have hc0 : HasDerivAt (fun ζ : ℂ ↦ Lc (ζ * (s : ℂ)))
        (deriv Lc (w * (s : ℂ)) * (s : ℂ)) w := by
      have hbd1 : HasDerivAt Lc (∫ x : ℝ, -(x : ℂ) * Complex.exp (-(w * (s : ℂ)) * (x : ℂ)) ∂μ)
          (w * (s : ℂ)) := hbd.1
      have hcomp := hbd1.comp w h1
      rw [← hbd1.deriv] at hcomp
      exact hcomp
    refine ⟨hc0.congr_deriv (mul_comm _ _), ?_⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le, hbd.1.deriv]
    calc s * ‖∫ x : ℝ, -(x : ℂ) * Complex.exp (-(w * (s : ℂ)) * (x : ℂ)) ∂μ‖
      _ ≤ s * (w * (s : ℂ)).re⁻¹ := mul_le_mul_of_nonneg_left hbd.2 hs.le
      _ = w.re⁻¹ := by
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
          field_simp [hs.ne', hw.ne']
  have hball_re : ∀ (z₀ : ℂ), 0 < z₀.re → ∀ w ∈ Metric.ball z₀ (z₀.re / 2), z₀.re / 2 ≤ w.re :=
    fun z₀ _ w hw ↦ by
      have hdist : ‖w - z₀‖ < z₀.re / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      have h1 := (abs_le.mp (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - z₀))).1
      linarith
  have hvol01 : volume (Ioo (0 : ℝ) 1) ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  let I1 : ℂ → ℂ := fun z ↦ z * ∫ θ in Ioo (0 : ℝ) 1, Lc (z * (θ : ℂ))
  let I2 : ℂ → ℂ := fun z ↦ z * ∫ θ in Ioo (0 : ℝ) 1, Lc (z * (θ : ℂ)) * Lc (z * ((1 - θ : ℝ) : ℂ))
  have hc1 : ∀ w : ℂ, 0 < w.re → ContinuousOn (fun θ : ℝ ↦ Lc (w * (θ : ℂ))) (Ioo 0 1) :=
    fun w hw ↦ hLc_cont.comp (continuous_const.mul Complex.continuous_ofReal).continuousOn
      fun θ hθ ↦ hre_mul w θ hw hθ.1
  have hc2 : ∀ w : ℂ, 0 < w.re →
      ContinuousOn (fun θ : ℝ ↦ Lc (w * ((1 - θ : ℝ) : ℂ))) (Ioo 0 1) :=
    fun w hw ↦ hLc_cont.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.sub continuous_id))).continuousOn
      fun θ hθ ↦ hre_mul w (1 - θ) hw (sub_pos.mpr hθ.2)
  have hI1_diff : DifferentiableOn ℂ I1 U := fun z₀ (hz₀ : 0 < z₀.re) ↦ by
    let r : ℝ := z₀.re / 2; have hr : 0 < r := half_pos hz₀
    have hd1 : ContinuousOn (fun θ : ℝ ↦ deriv Lc (z₀ * (θ : ℂ))) (Ioo 0 1) :=
      hLc_cont_der.comp (continuous_const.mul Complex.continuous_ofReal).continuousOn
        fun θ hθ ↦ hre_mul z₀ θ hz₀ hθ.1
    have hder := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioo 0 1))
      (F := fun w (θ : ℝ) ↦ Lc (w * (θ : ℂ)))
      (F' := fun w (θ : ℝ) ↦ (θ : ℂ) * deriv Lc (w * (θ : ℂ)))
      (bound := fun _ : ℝ ↦ r⁻¹) (Metric.ball_mem_nhds z₀ hr)
      (by filter_upwards [Metric.ball_mem_nhds z₀ hr] with w hw
          exact (hc1 w (lt_of_lt_of_le hr (hball_re z₀ hz₀ w hw))).aestronglyMeasurable
            measurableSet_Ioo)
      ((integrableOn_const (C := (1 : ℝ)) (hs := hvol01)).mono'
        ((hc1 z₀ hz₀).aestronglyMeasurable measurableSet_Ioo)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
            exact hLc_norm_le _ (hre_mul z₀ θ hz₀ hθ.1)))
      ((Complex.continuous_ofReal.continuousOn.mul hd1).aestronglyMeasurable measurableSet_Ioo)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ w hw
          exact (hscale_der w θ (lt_of_lt_of_le hr (hball_re z₀ hz₀ w hw)) hθ.1).2.trans
            (inv_anti₀ hr (hball_re z₀ hz₀ w hw)))
      (integrableOn_const (hs := hvol01))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ w hw
          exact (hscale_der w θ (lt_of_lt_of_le hr (hball_re z₀ hz₀ w hw)) hθ.1).1)
    exact (differentiableAt_id.mul hder.2.differentiableAt).differentiableWithinAt
  have hI2_diff : DifferentiableOn ℂ I2 U := fun z₀ (hz₀ : 0 < z₀.re) ↦ by
    let r : ℝ := z₀.re / 2; have hr : 0 < r := half_pos hz₀
    have hd1 : ContinuousOn (fun θ : ℝ ↦ deriv Lc (z₀ * (θ : ℂ))) (Ioo 0 1) :=
      hLc_cont_der.comp (continuous_const.mul Complex.continuous_ofReal).continuousOn
        fun θ hθ ↦ hre_mul z₀ θ hz₀ hθ.1
    have hd2 : ContinuousOn (fun θ : ℝ ↦ deriv Lc (z₀ * ((1 - θ : ℝ) : ℂ))) (Ioo 0 1) :=
      hLc_cont_der.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.sub continuous_id))).continuousOn
        fun θ hθ ↦ hre_mul z₀ (1 - θ) hz₀ (sub_pos.mpr hθ.2)
    have hder := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioo 0 1))
      (F := fun w (θ : ℝ) ↦ Lc (w * (θ : ℂ)) * Lc (w * ((1 - θ : ℝ) : ℂ)))
      (F' := fun w (θ : ℝ) ↦ (θ : ℂ) * deriv Lc (w * (θ : ℂ)) * Lc (w * ((1 - θ : ℝ) : ℂ)) +
        Lc (w * (θ : ℂ)) * (((1 - θ : ℝ) : ℂ) * deriv Lc (w * ((1 - θ : ℝ) : ℂ))))
      (bound := fun _ : ℝ ↦ 2 * r⁻¹) (Metric.ball_mem_nhds z₀ hr)
      (by filter_upwards [Metric.ball_mem_nhds z₀ hr] with w hw
          have hwp := lt_of_lt_of_le hr (hball_re z₀ hz₀ w hw)
          exact ((hc1 w hwp).mul (hc2 w hwp)).aestronglyMeasurable measurableSet_Ioo)
      ((integrableOn_const (C := (1 : ℝ)) (hs := hvol01)).mono'
        (((hc1 z₀ hz₀).mul (hc2 z₀ hz₀)).aestronglyMeasurable measurableSet_Ioo)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
            rw [norm_mul]
            exact (mul_le_mul (hLc_norm_le _ (hre_mul z₀ θ hz₀ hθ.1))
              (hLc_norm_le _ (hre_mul z₀ (1 - θ) hz₀ (sub_pos.mpr hθ.2)))
              (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)))
      ((((Complex.continuous_ofReal.continuousOn.mul hd1).mul (hc2 z₀ hz₀)).add
        ((hc1 z₀ hz₀).mul ((Complex.continuous_ofReal.comp
          (continuous_const.sub continuous_id)).continuousOn.mul hd2))).aestronglyMeasurable
        measurableSet_Ioo)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ w hw
          have hwp := lt_of_lt_of_le hr (hball_re z₀ hz₀ w hw)
          have hb1 := (hscale_der w θ hwp hθ.1).2.trans (inv_anti₀ hr (hball_re z₀ hz₀ w hw))
          have hb2 := (hscale_der w (1 - θ) hwp (sub_pos.mpr hθ.2)).2.trans
            (inv_anti₀ hr (hball_re z₀ hz₀ w hw))
          calc _ ≤ ‖(θ : ℂ) * deriv Lc (w * (θ : ℂ)) * Lc (w * ((1 - θ : ℝ) : ℂ))‖ +
                  ‖Lc (w * (θ : ℂ)) * (((1 - θ : ℝ) : ℂ) * deriv Lc (w * ((1 - θ : ℝ) : ℂ)))‖ :=
                norm_add_le _ _
            _ = ‖(θ : ℂ) * deriv Lc (w * (θ : ℂ))‖ * ‖Lc (w * ((1 - θ : ℝ) : ℂ))‖ +
                  ‖Lc (w * (θ : ℂ))‖ *
                    ‖((1 - θ : ℝ) : ℂ) * deriv Lc (w * ((1 - θ : ℝ) : ℂ))‖ := by
                rw [norm_mul ((θ : ℂ) * deriv Lc (w * (θ : ℂ))) (Lc (w * ((1 - θ : ℝ) : ℂ))),
                  norm_mul (Lc (w * (θ : ℂ)))
                    (((1 - θ : ℝ) : ℂ) * deriv Lc (w * ((1 - θ : ℝ) : ℂ)))]
            _ ≤ r⁻¹ * 1 + 1 * r⁻¹ := add_le_add
                (mul_le_mul hb1 (hLc_norm_le _ (hre_mul w (1 - θ) hwp (sub_pos.mpr hθ.2)))
                  (norm_nonneg _) (by positivity))
                (mul_le_mul (hLc_norm_le _ (hre_mul w θ hwp hθ.1)) hb2
                  (norm_nonneg _) zero_le_one)
            _ = 2 * r⁻¹ := by ring)
      (integrableOn_const (hs := hvol01))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ w hw
          have hwp := lt_of_lt_of_le hr (hball_re z₀ hz₀ w hw)
          exact (hscale_der w θ hwp hθ.1).1.mul (hscale_der w (1 - θ) hwp (sub_pos.mpr hθ.2)).1)
    exact (differentiableAt_id.mul hder.2.differentiableAt).differentiableWithinAt
  let Φ : ℂ → ℂ := fun z ↦ 1 - (1 + z) * Lc z + ((1 - α : ℝ) : ℂ) * I1 z - (c : ℂ) * I2 z
  have hΦ_an : AnalyticOnNhd ℂ Φ U := (Complex.analyticOnNhd_iff_differentiableOn hU_open).mpr <|
    (((differentiableOn_const 1).sub (((differentiableOn_const 1).add differentiableOn_id).mul
      hLc_diff)).add (hI1_diff.const_mul _)).sub (hI2_diff.const_mul _)
  let L : ℝ → ℝ := fun s ↦ ∫ x : ℝ, Real.exp (-s * x) ∂μ
  have hLc_real : ∀ s : ℝ, Lc (s : ℂ) = (L s : ℂ) := fun s ↦ by
    dsimp only [Lc, L]
    have hcongr : ∫ x : ℝ, Complex.exp (-(s : ℂ) * (x : ℂ)) ∂μ =
        ∫ x : ℝ, ((Real.exp (-s * x) : ℝ) : ℂ) ∂μ :=
      integral_congr_ae (ae_of_all _ fun x ↦ by
        change Complex.exp (-(s : ℂ) * (x : ℂ)) = ((Real.exp (-s * x) : ℝ) : ℂ)
        rw [Complex.ofReal_exp]; congr 1; push_cast; ring)
    rw [hcongr]; exact integral_ofReal
  have hscale_Ioo : ∀ (g : ℝ → ℝ) (s : ℝ), 0 < s →
      ∫ u in Ioo (0 : ℝ) s, g u = s * ∫ θ in Ioo (0 : ℝ) 1, g (s * θ) := fun g s hs ↦ by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.le,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have h := intervalIntegral.integral_comp_mul_left g (a := 0) (b := 1) (c := s) hs.ne'
    rw [mul_zero, mul_one, smul_eq_mul] at h
    have h2 := congrArg (s * ·) h; field_simp [hs.ne'] at h2 ⊢; linarith
  have hΦ_real : ∀ s : ℝ, 0 < s →
      Φ (s : ℂ) = ((1 - (1 + s) * L s + (1 - α) * (∫ u in Ioo 0 s, L u) -
        c * ∫ u in Ioo 0 s, L u * L (s - u) : ℝ) : ℂ) := fun s hs ↦ by
    have h1 : I1 (s : ℂ) = ((∫ u in Ioo (0 : ℝ) s, L u : ℝ) : ℂ) := by
      dsimp only [I1]
      have hcongr : ∫ θ in Ioo (0 : ℝ) 1, Lc ((s : ℂ) * (θ : ℂ)) =
          ∫ θ in Ioo (0 : ℝ) 1, ((L (s * θ) : ℝ) : ℂ) :=
        setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ by rw [← Complex.ofReal_mul, hLc_real]
      have hofR : ∫ θ in Ioo (0 : ℝ) 1, ((L (s * θ) : ℝ) : ℂ) =
          ((∫ θ in Ioo (0 : ℝ) 1, L (s * θ) : ℝ) : ℂ) := integral_ofReal
      rw [hcongr, hofR, ← Complex.ofReal_mul, ← hscale_Ioo L s hs]
    have h2 : I2 (s : ℂ) = ((∫ u in Ioo (0 : ℝ) s, L u * L (s - u) : ℝ) : ℂ) := by
      dsimp only [I2]
      have hcongr : ∫ θ in Ioo (0 : ℝ) 1,
            Lc ((s : ℂ) * (θ : ℂ)) * Lc ((s : ℂ) * ((1 - θ : ℝ) : ℂ)) =
          ∫ θ in Ioo (0 : ℝ) 1, ((L (s * θ) * L (s * (1 - θ)) : ℝ) : ℂ) :=
        setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ by
          rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, hLc_real, hLc_real, Complex.ofReal_mul]
      have hofR : ∫ θ in Ioo (0 : ℝ) 1, ((L (s * θ) * L (s * (1 - θ)) : ℝ) : ℂ) =
          ((∫ θ in Ioo (0 : ℝ) 1, L (s * θ) * L (s * (1 - θ)) : ℝ) : ℂ) := integral_ofReal
      have hsub : ∫ θ in Ioo (0 : ℝ) 1, L (s * θ) * L (s * (1 - θ)) =
          ∫ θ in Ioo (0 : ℝ) 1, L (s * θ) * L (s - s * θ) :=
        setIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ by congr 2; ring
      rw [hcongr, hofR, hsub, ← Complex.ofReal_mul,
        ← hscale_Ioo (fun u ↦ L u * L (s - u)) s hs]
    dsimp only [Φ]; rw [hLc_real s, h1, h2]; push_cast; ring
  let s₀ : ℝ := (2 * (α + c + 1))⁻¹
  have hs₀_pos : 0 < s₀ := by positivity
  have hs₀_lt : s₀ < (α + c + 1)⁻¹ := inv_strictAnti₀ (by positivity) (by linarith)
  have hfreq : ∃ᶠ z in 𝓝[≠] (s₀ : ℂ), Φ z = 0 := by
    rw [Filter.frequently_iff]; intro S hS
    obtain ⟨V, hV_open, hsV, hVS⟩ := mem_nhdsWithin.mp hS
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV_open (s₀ : ℂ) hsV
    let δ : ℝ := min (ε / 2) (((α + c + 1)⁻¹ - s₀) / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hs₀_lt))
    refine ⟨((s₀ + δ : ℝ) : ℂ), hVS ⟨hball ?_, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm,
        show ((s₀ + δ : ℝ) : ℂ) - (s₀ : ℂ) = (δ : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
    · simp only [mem_compl_iff, mem_singleton_iff]
      intro h; have hre := congrArg Complex.re h; simp at hre; linarith
    · rw [hΦ_real (s₀ + δ) (by linarith), sub_eq_zero.mpr (laplace_volterra_small hα hc
        (by linarith) (by linarith [min_le_right (ε / 2) (((α + c + 1)⁻¹ - s₀) / 2)])),
        Complex.ofReal_zero]
  have hΦ_t : Φ (t : ℂ) = 0 :=
    hΦ_an.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_halfSpace_re_gt 0).isPreconnected
      (by simpa [U] using hs₀_pos) hfreq (by simpa [U] using ht)
  rw [hΦ_real t ht, Complex.ofReal_eq_zero] at hΦ_t; exact sub_eq_zero.mp hΦ_t

private lemma stieltjes_riccati_ode {α c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    let g : ℝ → ℝ := fun w ↦
      ∫ x : ℝ, (x + w)⁻¹ ∂(laguerreEquilibriumMeasure α c hα hc : Measure ℝ)
    (∀ w > 0, DifferentiableAt ℝ g w) ∧
    (∀ w > 0, w * deriv g w - (w + α - 1) * g w - c * w * g w ^ 2 + 1 = 0) := by
  intro g
  let μ : Measure ℝ := laguerreEquilibriumMeasure α c hα hc
  let L : ℝ → ℝ := fun s ↦ ∫ x : ℝ, Real.exp (-s * x) ∂μ
  have hL_nonneg : ∀ s : ℝ, 0 ≤ L s := fun s ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have hL_le_one : ∀ s : ℝ, 0 ≤ s → L s ≤ 1 := fun s hs ↦ by
    have hint : Integrable (fun x : ℝ ↦ Real.exp (-s * x)) μ := by
      refine (integrable_const (1 : ℝ)).mono'
        (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-s * x)).aestronglyMeasurable ?_
      filter_upwards [ae_nonneg_laguerreEquilibriumMeasure hα hc] with x hx
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_one_iff.mpr (by nlinarith)
    calc L s ≤ ∫ _x : ℝ, (1 : ℝ) ∂μ := by
          refine integral_mono_ae hint (integrable_const 1) ?_
          filter_upwards [ae_nonneg_laguerreEquilibriumMeasure hα hc] with x hx
          exact Real.exp_le_one_iff.mpr (by nlinarith)
      _ = 1 := by simp [integral_const, probReal_univ]
  have hL_cont : ContinuousOn L (Ici 0) :=
    continuousOn_of_dominated (bound := fun _ ↦ (1 : ℝ))
      (fun s _ ↦ (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-s * x)).aestronglyMeasurable)
      (fun s hs ↦ by
        filter_upwards [ae_nonneg_laguerreEquilibriumMeasure hα hc] with x hx
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (by nlinarith [show (0 : ℝ) ≤ s from hs]))
      (integrable_const 1)
      (ae_of_all _ fun x ↦ (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-s * x)).continuousOn)
  have hg_der : ∀ w > 0, HasDerivAt g (-(∫ x : ℝ, ((x + w) ^ 2)⁻¹ ∂μ)) w := fun w hw ↦ by
    let r : ℝ := w / 2; have hr : 0 < r := half_pos hw
    have hrw : r < w := half_lt_self hw
    have hder := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
      (F := fun u x ↦ (x + u)⁻¹) (F' := fun u x ↦ -((x + u) ^ 2)⁻¹)
      (bound := fun _ ↦ (r ^ 2)⁻¹)
      (Ioo_mem_nhds hrw (lt_add_one w))
      (by filter_upwards [Ioo_mem_nhds hrw (lt_add_one w)] with u hu
          exact (integrable_inv_add_laguerre hα hc (lt_trans hr hu.1)).aestronglyMeasurable)
      (integrable_inv_add_laguerre hα hc hw)
      (((measurable_id.add measurable_const).pow_const 2).inv.neg.aestronglyMeasurable)
      (by filter_upwards [ae_nonneg_laguerreEquilibriumMeasure hα hc] with x hx u hu
          rw [norm_neg, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
          exact inv_anti₀ (sq_pos_of_pos hr)
            (sq_le_sq' (by linarith [hu.1]) (by linarith [hu.1])))
      (integrable_const _)
      (by filter_upwards [ae_nonneg_laguerreEquilibriumMeasure hα hc] with x hx u hu
          have h1 : HasDerivAt (fun ζ : ℝ ↦ x + ζ) 1 u :=
            ((hasDerivAt_const u x).add (hasDerivAt_id u)).congr_deriv (by ring)
          exact (h1.inv (by linarith [hu.1] : x + u ≠ 0)).congr_deriv (by ring))
    rw [integral_neg] at hder; exact hder.2
  refine ⟨fun w hw ↦ (hg_der w hw).differentiableAt, fun w hw ↦ ?_⟩
  have hL_lap_int : ∀ n : ℕ, IntegrableOn (fun t : ℝ ↦ t ^ n * Real.exp (-(w * t)) * L t) (Ioi 0) :=
    fun n ↦ (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi n hw).mono'
      ((((continuous_id.pow n).mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id).neg)).continuousOn.mul
        (hL_cont.mono Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
          rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hL_nonneg t))]
          exact mul_le_of_le_one_right (by positivity) (hL_le_one t ht.le))
  have hprod_int : ∀ n : ℕ, Integrable (Function.uncurry fun t x : ℝ ↦
      t ^ n * Real.exp (-((w + x) * t))) ((volume.restrict (Ioi 0)).prod μ) := fun n ↦ by
    have hmeas : AEStronglyMeasurable (Function.uncurry fun t x : ℝ ↦
        t ^ n * Real.exp (-((w + x) * t))) ((volume.restrict (Ioi 0)).prod μ) :=
      ((continuous_fst.pow n).mul (Real.continuous_exp.comp
        ((continuous_const.add continuous_snd).mul continuous_fst).neg)).aestronglyMeasurable
    have hsep : Integrable (fun p : ℝ × ℝ ↦ (p.1 ^ n * Real.exp (-(w * p.1))) * (1 : ℝ))
        ((volume.restrict (Ioi 0)).prod μ) :=
      (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi n hw).mul_prod (integrable_const (1 : ℝ))
    have hae : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioi 0)).prod μ), 0 < p.1 ∧ 0 ≤ p.2 :=
      (Measure.ae_prod_iff_ae_ae
        ((measurableSet_lt measurable_const measurable_fst).inter
          (measurableSet_le measurable_const measurable_snd))).mpr <| by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        filter_upwards [ae_nonneg_laguerreEquilibriumMeasure hα hc] with x hx
        exact ⟨ht, hx⟩
    refine hsep.mono' hmeas ?_
    filter_upwards [hae] with p hp; simp only [mul_one]
    change ‖p.1 ^ n * Real.exp (-((w + p.2) * p.1))‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hp.1.le n) (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hp.1, hp.2]))
      (pow_nonneg hp.1.le n)
  have hg_lap : ∫ t in Ioi (0 : ℝ), Real.exp (-(w * t)) * L t = g w := by
    have h1 : ∫ t in Ioi (0 : ℝ), Real.exp (-(w * t)) * L t =
        ∫ t in Ioi (0 : ℝ), ∫ x : ℝ, (t ^ 0 * Real.exp (-((w + x) * t))) ∂μ := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      dsimp only [L]; rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp only [pow_zero, one_mul, ← Real.exp_add]; congr 1; ring
    rw [h1, integral_integral_swap (hprod_int 0)]
    refine integral_congr_ae ?_
    filter_upwards [ae_nonneg_laguerreEquilibriumMeasure hα hc] with x hx
    simpa [pow_zero, Nat.factorial_zero, pow_one, add_comm] using
      TauCeti.integral_pow_mul_exp_neg_mul_Ioi 0 (by linarith : 0 < w + x)
  have hg'_lap : ∫ t in Ioi (0 : ℝ), t * Real.exp (-(w * t)) * L t = -deriv g w := by
    rw [(hg_der w hw).deriv, neg_neg]
    have h1 : ∫ t in Ioi (0 : ℝ), t * Real.exp (-(w * t)) * L t =
        ∫ t in Ioi (0 : ℝ), ∫ x : ℝ, (t ^ 1 * Real.exp (-((w + x) * t))) ∂μ := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      dsimp only [L]; rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp only [pow_one, mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [h1, integral_integral_swap (hprod_int 1)]
    refine integral_congr_ae ?_
    filter_upwards [ae_nonneg_laguerreEquilibriumMeasure hα hc] with x hx
    simpa [pow_one, Nat.factorial_one, one_div, add_comm] using
      TauCeti.integral_pow_mul_exp_neg_mul_Ioi 1 (by linarith : 0 < w + x)
  have hpos_prod : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioi (0 : ℝ))).prod
      (volume.restrict (Ioi (0 : ℝ)))), 0 < p.1 ∧ 0 < p.2 :=
    (Measure.ae_prod_iff_ae_ae
      ((measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_const measurable_snd))).mpr <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact ⟨ht, hs⟩
  have hsep_half : Integrable (fun p : ℝ × ℝ ↦
      Real.exp (-((w / 2) * p.1)) * Real.exp (-((w / 2) * p.2)))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) :=
    have h0 : IntegrableOn (fun t : ℝ ↦ Real.exp (-((w / 2) * t))) (Ioi 0) := by
      simpa using TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 (half_pos hw)
    h0.mul_prod h0
  have htri_meas : MeasurableSet {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst)
  have hL_meas : Measurable (fun s : ℝ ↦ L (max s 0)) :=
    (hL_cont.comp_continuous (continuous_id.max continuous_const)
      fun _ ↦ le_max_right _ _).measurable
  have hI1_lap : ∫ t in Ioi (0 : ℝ), Real.exp (-(w * t)) * (∫ s in Ioo 0 t, L s) = g w / w := by
    have hdom : Integrable (Function.uncurry fun t s : ℝ ↦
        Set.indicator (Ioo 0 t) (fun s ↦ Real.exp (-(w * t)) * L s) s)
        ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
      have hfun : (Function.uncurry fun t s : ℝ ↦
          Set.indicator (Ioo 0 t) (fun s ↦ Real.exp (-(w * t)) * L s) s) =
          Set.indicator {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1}
            (fun p : ℝ × ℝ ↦ Real.exp (-(w * p.1)) * L (max p.2 0)) := by
        ext ⟨t, s⟩; by_cases h : 0 < s ∧ s < t
        · simp only [Function.uncurry_apply_pair, Set.indicator_of_mem (show s ∈ Ioo 0 t from h),
            Set.indicator_of_mem (show (t, s) ∈ {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1} from h),
            max_eq_left h.1.le]
        · simp only [Function.uncurry_apply_pair, Set.indicator_of_notMem (show s ∉ Ioo 0 t from h),
            Set.indicator_of_notMem (show (t, s) ∉ {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1} from h)]
      rw [hfun]
      have hmeas : Measurable (Set.indicator {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1}
          (fun p : ℝ × ℝ ↦ Real.exp (-(w * p.1)) * L (max p.2 0))) :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_fst).neg).measurable.mul
          (hL_meas.comp measurable_snd)).indicator htri_meas
      refine hsep_half.mono' hmeas.aestronglyMeasurable ?_
      filter_upwards [hpos_prod] with p hp
      by_cases hmem : p ∈ {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1}
      · rw [Set.indicator_of_mem hmem, max_eq_left hp.2.le,
          Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hL_nonneg p.2)), ← Real.exp_add]
        exact (mul_le_of_le_one_right (Real.exp_pos _).le (hL_le_one p.2 hp.2.le)).trans
          (Real.exp_le_exp.mpr (by nlinarith [hmem.2]))
      · rw [Set.indicator_of_notMem hmem, norm_zero]; positivity
    have hL_side : ∫ t in Ioi (0 : ℝ), Real.exp (-(w * t)) * (∫ s in Ioo 0 t, L s) =
        ∫ t in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ),
          Set.indicator (Ioo 0 t) (fun s ↦ Real.exp (-(w * t)) * L s) s := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [← integral_const_mul, setIntegral_indicator measurableSet_Ioo,
        inter_eq_right.mpr Ioo_subset_Ioi_self]
    rw [hL_side, integral_integral_swap hdom]
    have hR_side : ∫ s in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ),
          Set.indicator (Ioo 0 t) (fun s ↦ Real.exp (-(w * t)) * L s) s =
        ∫ s in Ioi (0 : ℝ), (Real.exp (-(w * s)) * L s) / w := by
      refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
      have hind : (fun t : ℝ ↦ Set.indicator (Ioo 0 t) (fun s ↦ Real.exp (-(w * t)) * L s) s) =
          Set.indicator (Ioi s) (fun t : ℝ ↦ Real.exp (-(w * t)) * L s) := by
        ext t; by_cases ht : s < t <;> simp [Set.indicator, hs, ht]
      rw [hind, setIntegral_indicator measurableSet_Ioi,
        inter_eq_right.mpr (Ioi_subset_Ioi hs.le), integral_mul_const]
      have hexp : ∫ t in Ioi s, Real.exp (-(w * t)) = Real.exp (-(w * s)) / w := by
        have h := integral_exp_mul_Ioi (a := -w) (by linarith) s
        have hcongr : ∫ t in Ioi s, Real.exp (-(w * t)) = ∫ t in Ioi s, Real.exp (-w * t) :=
          setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring_nf
        rw [hcongr, h, neg_mul, neg_div_neg_eq]
      rw [hexp]; ring
    rw [hR_side, integral_div, hg_lap]
  have hI2_lap : ∫ t in Ioi (0 : ℝ), Real.exp (-(w * t)) * (∫ u in Ioo 0 t, L u * L (t - u)) =
      g w ^ 2 := by
    have hdom : Integrable (Function.uncurry fun t u : ℝ ↦
        Set.indicator (Ioo 0 t) (fun u ↦ Real.exp (-(w * t)) * (L u * L (t - u))) u)
        ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
      have hfun : (Function.uncurry fun t u : ℝ ↦
          Set.indicator (Ioo 0 t) (fun u ↦ Real.exp (-(w * t)) * (L u * L (t - u))) u) =
          Set.indicator {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1}
            (fun p : ℝ × ℝ ↦ Real.exp (-(w * p.1)) * (L (max p.2 0) * L (max (p.1 - p.2) 0))) := by
        ext ⟨t, u⟩; by_cases h : 0 < u ∧ u < t
        · simp only [Function.uncurry_apply_pair, Set.indicator_of_mem (show u ∈ Ioo 0 t from h),
            Set.indicator_of_mem (show (t, u) ∈ {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1} from h),
            max_eq_left h.1.le, max_eq_left (sub_nonneg.mpr h.2.le)]
        · simp only [Function.uncurry_apply_pair, Set.indicator_of_notMem (show u ∉ Ioo 0 t from h),
            Set.indicator_of_notMem (show (t, u) ∉ {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1} from h)]
      rw [hfun]
      have hmeas_fun : Measurable (Set.indicator {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1}
          (fun p : ℝ × ℝ ↦ Real.exp (-(w * p.1)) * (L (max p.2 0) * L (max (p.1 - p.2) 0)))) :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_fst).neg).measurable.mul
          ((hL_meas.comp measurable_snd).mul
            (hL_meas.comp (measurable_fst.sub measurable_snd)))).indicator htri_meas
      refine hsep_half.mono' hmeas_fun.aestronglyMeasurable ?_
      filter_upwards [hpos_prod] with p hp
      by_cases hmem : p ∈ {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1}
      · rw [Set.indicator_of_mem hmem, max_eq_left hp.2.le, max_eq_left (sub_nonneg.mpr hmem.2.le),
          Real.norm_of_nonneg
            (mul_nonneg (Real.exp_pos _).le (mul_nonneg (hL_nonneg p.2) (hL_nonneg _))),
          ← Real.exp_add]
        have hle : L p.2 * L (p.1 - p.2) ≤ 1 :=
          (mul_le_mul (hL_le_one p.2 hp.2.le) (hL_le_one _ (sub_nonneg.mpr hmem.2.le))
            (hL_nonneg _) zero_le_one).trans_eq (one_mul 1)
        exact (mul_le_of_le_one_right (Real.exp_pos _).le hle).trans
          (Real.exp_le_exp.mpr (by nlinarith [hmem.2]))
      · rw [Set.indicator_of_notMem hmem, norm_zero]; positivity
    have hL_side : ∫ t in Ioi (0 : ℝ), Real.exp (-(w * t)) * (∫ u in Ioo 0 t, L u * L (t - u)) =
        ∫ t in Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ),
          Set.indicator (Ioo 0 t) (fun u ↦ Real.exp (-(w * t)) * (L u * L (t - u))) u := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [← integral_const_mul, setIntegral_indicator measurableSet_Ioo,
        inter_eq_right.mpr Ioo_subset_Ioi_self]
    rw [hL_side, integral_integral_swap hdom]
    have hR_side : ∫ u in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ),
          Set.indicator (Ioo 0 t) (fun u ↦ Real.exp (-(w * t)) * (L u * L (t - u))) u =
        ∫ u in Ioi (0 : ℝ), (Real.exp (-(w * u)) * L u) * g w := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
      have hind : (fun t : ℝ ↦ Set.indicator (Ioo 0 t)
            (fun u ↦ Real.exp (-(w * t)) * (L u * L (t - u))) u) =
          Set.indicator (Ioi u) (fun t : ℝ ↦ Real.exp (-(w * t)) * (L u * L (t - u))) := by
        ext t; by_cases ht : u < t <;> simp [Set.indicator, hu, ht]
      rw [hind, setIntegral_indicator measurableSet_Ioi,
        inter_eq_right.mpr (Ioi_subset_Ioi hu.le)]
      have htrans : ∫ t in Ioi u, Real.exp (-(w * t)) * (L u * L (t - u)) =
          ∫ s in Ioi (0 : ℝ), Real.exp (-(w * (s + u))) * (L u * L s) := by
        have himg : (fun s : ℝ ↦ s + u) '' Ioi (0 : ℝ) = Ioi u := by
          ext t; simp only [mem_image, mem_Ioi]; exact ⟨fun ⟨s, hs, h⟩ ↦ by linarith,
            fun ht ↦ ⟨t - u, by linarith, by ring⟩⟩
        rw [← himg, (measurePreserving_add_right volume u).setIntegral_image_emb
          (measurableEmbedding_addRight u)]
        exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp [add_sub_cancel_right]
      rw [htrans]
      have hfact : ∫ s in Ioi (0 : ℝ), Real.exp (-(w * (s + u))) * (L u * L s) =
          (Real.exp (-(w * u)) * L u) * ∫ s in Ioi (0 : ℝ), Real.exp (-(w * s)) * L s := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
        rw [show -(w * (s + u)) = -(w * u) + -(w * s) by ring, Real.exp_add]; ring
      rw [hfact, hg_lap]
    rw [hR_side, integral_mul_const, hg_lap, sq]
  have hvol_int :
      ∫ t in Ioi (0 : ℝ), Real.exp (-(w * t)) *
          (1 - (1 + t) * L t + (1 - α) * (∫ s in Ioo 0 t, L s)) =
        ∫ t in Ioi (0 : ℝ), Real.exp (-(w * t)) * (c * ∫ u in Ioo 0 t, L u * L (t - u)) :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ congrArg (Real.exp (-(w * t)) * ·)
      (laplace_volterra_laguerreEquilibriumMeasure hα hc ht)
  have hi_exp : IntegrableOn (fun t : ℝ ↦ Real.exp (-(w * t))) (Ioi 0) := by
    simpa using TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 hw
  have hi_L : IntegrableOn (fun t : ℝ ↦ Real.exp (-(w * t)) * L t) (Ioi 0) := by
    simpa using hL_lap_int 0
  have hi_tL : IntegrableOn (fun t : ℝ ↦ t * Real.exp (-(w * t)) * L t) (Ioi 0) := by
    simpa using hL_lap_int 1
  have hi_I1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-(w * t)) * ∫ s in Ioo 0 t, L s) (Ioi 0) := by
    have hI1_cont : ContinuousOn (fun t : ℝ ↦ ∫ s in Ioo (0 : ℝ) t, L s) (Ioi 0) := by
      have hrew : Set.EqOn (fun t : ℝ ↦ ∫ s in Ioo (0 : ℝ) t, L s)
          (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, L (max s 0)) (Ioi 0) := fun t (ht : 0 < t) ↦ by
        dsimp only
        rw [intervalIntegral.integral_of_le ht.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
        exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by rw [max_eq_left hs.1.le]
      exact (intervalIntegral.continuous_primitive (fun a b ↦
        (hL_cont.comp_continuous (continuous_id.max continuous_const)
          fun _ ↦ le_max_right _ _).intervalIntegrable a b) 0).continuousOn.congr hrew
    refine (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 1 hw).mono'
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn.mul
        hI1_cont).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hnn : 0 ≤ ∫ s in Ioo (0 : ℝ) t, L s :=
      setIntegral_nonneg measurableSet_Ioo fun s _ ↦ hL_nonneg s
    have hle : ∫ s in Ioo (0 : ℝ) t, L s ≤ t := by
      have hL_Icc : IntegrableOn L (Ioo 0 t) :=
        ((hL_cont.mono (fun s (hs : s ∈ Icc 0 t) ↦ hs.1)).integrableOn_Icc).mono_set
          Ioo_subset_Icc_self
      calc _ ≤ ∫ _s in Ioo (0 : ℝ) t, (1 : ℝ) :=
            setIntegral_mono_on hL_Icc (integrableOn_const (by simp)) measurableSet_Ioo
              fun s hs ↦ hL_le_one s hs.1.le
        _ = t := by
            rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
              ENNReal.toReal_ofReal ht.le, smul_eq_mul, mul_one]
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hnn), pow_one, mul_comm t]
    exact mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
  have hLHS_eval :
      ∫ t in Ioi (0 : ℝ), Real.exp (-(w * t)) *
          (1 - (1 + t) * L t + (1 - α) * (∫ s in Ioo 0 t, L s)) =
        w⁻¹ - g w + deriv g w + (1 - α) * (g w / w) := by
    have h3 : IntegrableOn (fun t : ℝ ↦ Real.exp (-(w * t)) - Real.exp (-(w * t)) * L t) (Ioi 0) :=
      hi_exp.sub hi_L
    have h2 : IntegrableOn (fun t : ℝ ↦ Real.exp (-(w * t)) - Real.exp (-(w * t)) * L t -
        t * Real.exp (-(w * t)) * L t) (Ioi 0) := h3.sub hi_tL
    calc _ = ∫ t in Ioi (0 : ℝ), ((Real.exp (-(w * t)) - Real.exp (-(w * t)) * L t -
            t * Real.exp (-(w * t)) * L t) +
            (1 - α) * (Real.exp (-(w * t)) * ∫ s in Ioo 0 t, L s)) := by congr 1; ext t; ring
      _ = (∫ t in Ioi (0 : ℝ), (Real.exp (-(w * t)) - Real.exp (-(w * t)) * L t -
            t * Real.exp (-(w * t)) * L t)) +
            ∫ t in Ioi (0 : ℝ), (1 - α) * (Real.exp (-(w * t)) * ∫ s in Ioo 0 t, L s) :=
          integral_add h2 (hi_I1.const_mul _)
      _ = ((∫ t in Ioi (0 : ℝ), (Real.exp (-(w * t)) - Real.exp (-(w * t)) * L t)) -
            ∫ t in Ioi (0 : ℝ), t * Real.exp (-(w * t)) * L t) +
            (1 - α) * ∫ t in Ioi (0 : ℝ), Real.exp (-(w * t)) * ∫ s in Ioo 0 t, L s := by
          rw [integral_sub h3 hi_tL, integral_const_mul]
      _ = ((∫ t in Ioi (0 : ℝ), Real.exp (-(w * t))) -
            (∫ t in Ioi (0 : ℝ), Real.exp (-(w * t)) * L t) -
            (∫ t in Ioi (0 : ℝ), t * Real.exp (-(w * t)) * L t)) +
            (1 - α) * ∫ t in Ioi (0 : ℝ), Real.exp (-(w * t)) * ∫ s in Ioo 0 t, L s := by
          rw [integral_sub hi_exp hi_L]
      _ = w⁻¹ - g w + deriv g w + (1 - α) * (g w / w) := by
          have hexp0 : ∫ t in Ioi (0 : ℝ), Real.exp (-(w * t)) = w⁻¹ := by
            simpa [pow_zero, Nat.factorial_zero, pow_one, one_div] using
              TauCeti.integral_pow_mul_exp_neg_mul_Ioi 0 hw
          rw [hexp0, hg_lap, hg'_lap, hI1_lap]; ring
  have hRHS_eval :
      ∫ t in Ioi (0 : ℝ), Real.exp (-(w * t)) * (c * ∫ u in Ioo 0 t, L u * L (t - u)) =
        c * g w ^ 2 := by
    have hrew : (fun t : ℝ ↦ Real.exp (-(w * t)) * (c * ∫ u in Ioo 0 t, L u * L (t - u))) =
        fun t : ℝ ↦ c * (Real.exp (-(w * t)) * ∫ u in Ioo 0 t, L u * L (t - u)) := by ext t; ring
    rw [hrew, integral_const_mul, hI2_lap]
  rw [hLHS_eval, hRHS_eval] at hvol_int
  have hmul := congrArg (w * ·) hvol_int
  field_simp [hw.ne'] at hmul; linarith

end ResolventRiccatiBridge

/-- **Tricomi Stieltjes transform formula on the negative real axis**:
for $\alpha > 0$, $c > 0$, and every $w > 0$, the Stieltjes transform of $\nu_{\alpha, c}$ at
$z = -w$ equals the Tricomi confluent hypergeometric ratio
$\Psi(c + 1, 2 - \alpha; w) / \Psi(c, 1 - \alpha; w)$. -/
theorem resolventTransform_laguerreEquilibriumMeasure_neg_ofReal {α c w : ℝ}
    (hα : 0 < α) (hc : 0 < c) (hw : 0 < w) :
    resolventTransform (laguerreEquilibriumMeasure α c hα hc : Measure ℝ) (-(w : ℂ)) =
      tricomiStieltjes α c (-(w : ℂ)) := by
  let g : ℝ → ℝ := fun u ↦
    ∫ x : ℝ, (x + u)⁻¹ ∂(laguerreEquilibriumMeasure α c hα hc : Measure ℝ)
  let f : ℝ → ℝ := fun u ↦ (tricomiStieltjes α c (-(u : ℂ))).re
  have hf_eq : ∀ u : ℝ, tricomiStieltjes α c (-(u : ℂ)) = (f u : ℂ) := fun u ↦
    Complex.ext rfl (by simp)
  have hf_der : ∀ u > 0, DifferentiableAt ℝ f u ∧
      u * deriv f u - (u + α - 1) * f u - c * u * f u ^ 2 + 1 = 0 := fun u hu ↦ by
    have hne : Complex.kummerU (c : ℂ) ((1 - α : ℝ) : ℂ) (u : ℂ) ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0
      have hpos := Complex.kummerU_ofReal_re_pos hc (1 - α) hu
      rw [Complex.zero_re] at hre; linarith
    have ⟨hdiffC, hodeC⟩ := tricomiStieltjes_riccati_ode α hc (by simpa using hu) hne
    have hcomp : HasDerivAt (fun t : ℝ ↦ tricomiStieltjes α c (-(t : ℂ)))
        (deriv (fun ζ : ℂ ↦ tricomiStieltjes α c (-ζ)) (u : ℂ)) u :=
      hdiffC.hasDerivAt.comp_ofReal
    have hder_re : HasDerivAt f
        (deriv (fun ζ : ℂ ↦ tricomiStieltjes α c (-ζ)) (u : ℂ)).re u :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hcomp
    refine ⟨hder_re.differentiableAt, ?_⟩
    have hdim : (deriv (fun ζ : ℂ ↦ tricomiStieltjes α c (-ζ)) (u : ℂ)).im = 0 := by
      have h0 : HasDerivAt (fun t : ℝ ↦ (tricomiStieltjes α c (-(t : ℂ))).im)
          (deriv (fun ζ : ℂ ↦ tricomiStieltjes α c (-ζ)) (u : ℂ)).im u :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt u hcomp
      rw [show (fun t : ℝ ↦ (tricomiStieltjes α c (-(t : ℂ))).im) = fun _ ↦ 0 from
        funext (tricomiStieltjes_neg_ofReal_im α c)] at h0
      exact h0.unique (hasDerivAt_const u (0 : ℝ))
    have hdeq : deriv (fun ζ : ℂ ↦ tricomiStieltjes α c (-ζ)) (u : ℂ) =
        ((deriv f u : ℝ) : ℂ) := Complex.ext (hder_re.deriv.symm) (by simpa using hdim)
    have hodeC' : (u : ℂ) * ((deriv f u : ℝ) : ℂ) - ((u : ℂ) + (α : ℂ) - 1) * (f u : ℂ) -
        (c : ℂ) * (u : ℂ) * (f u : ℂ) ^ 2 + 1 = 0 := by
      rw [← hdeq, ← hf_eq u]; exact hodeC
    have hcast : ((u * deriv f u - (u + α - 1) * f u - c * u * f u ^ 2 + 1 : ℝ) : ℂ) = 0 := by
      push_cast; exact hodeC'
    exact Complex.ofReal_eq_zero.mp hcast
  have hf_lim : Tendsto f atTop (𝓝 0) := by
    have h1re : Tendsto (fun u : ℝ ↦ u * f u) atTop (𝓝 1) := by
      have h := Complex.continuous_re.continuousAt.tendsto.comp
        (tendsto_mul_tricomiStieltjes_neg_ofReal_atTop α hc)
      refine h.congr fun u ↦ ?_
      change ((u : ℂ) * tricomiStieltjes α c (-(u : ℂ))).re = u * f u
      rw [hf_eq u, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hprod : Tendsto (fun u : ℝ ↦ u⁻¹ * (u * f u)) atTop (𝓝 (0 * 1)) :=
      tendsto_inv_atTop_zero.mul h1re
    rw [zero_mul] at hprod
    exact hprod.congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu; field_simp [hu.ne'])
  have hg_lim : Tendsto g atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ tendsto_inv_atTop_zero
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      refine integral_nonneg_of_ae ?_
      filter_upwards [ae_nonneg_laguerreEquilibriumMeasure hα hc] with x hx
      exact inv_nonneg.mpr (by linarith)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      calc g u ≤ ∫ _x : ℝ, u⁻¹ ∂(laguerreEquilibriumMeasure α c hα hc : Measure ℝ) := by
            refine integral_mono_ae (integrable_inv_add_laguerre hα hc hu) (integrable_const _) ?_
            filter_upwards [ae_nonneg_laguerreEquilibriumMeasure hα hc] with x hx
            exact inv_anti₀ hu (by linarith)
        _ = u⁻¹ := by simp [integral_const, probReal_univ]
  have ⟨hg_der, hg_ode⟩ := stieltjes_riccati_ode hα hc
  have hgf : g w = f w := eq_of_riccati_ode_of_tendsto_zero hc
    (fun u hu ↦ integral_nonneg_of_ae <| by
      filter_upwards [ae_nonneg_laguerreEquilibriumMeasure hα hc] with x hx
      exact inv_nonneg.mpr (by linarith))
    (fun u hu ↦ (tricomiStieltjes_neg_ofReal_re_pos α hc hu).le)
    hg_der (fun u hu ↦ (hf_der u hu).1) hg_ode (fun u hu ↦ (hf_der u hu).2) hg_lim hf_lim w hw
  rw [resolventTransform_neg_ofReal_eq hα hc w]
  change (g w : ℂ) = tricomiStieltjes α c (-(w : ℂ))
  rw [hgf, hf_eq]

/-- **Cleared Tricomi Stieltjes transform identity** on the left half-plane $\mathrm{Re}\,z < 0$:
for $\alpha > 0$, $c > 0$, and every $z \in \mathbb{C}$ with $\mathrm{Re}\,z < 0$,
$\Psi(c, 1 - \alpha; -z) \cdot S_{\nu_{\alpha, c}}(z) = \Psi(c + 1, 2 - \alpha; -z)$. -/
theorem kummerU_mul_resolventTransform_laguerreEquilibriumMeasure {α c : ℝ}
    (hα : 0 < α) (hc : 0 < c) {z : ℂ} (hz : z.re < 0) :
    Complex.kummerU (c : ℂ) ((1 - α : ℝ) : ℂ) (-z) *
        resolventTransform (laguerreEquilibriumMeasure α c hα hc : Measure ℝ) z =
      Complex.kummerU ((c + 1 : ℝ) : ℂ) ((2 - α : ℝ) : ℂ) (-z) := by
  let U : Set ℂ := {ζ : ℂ | ζ.re < 0}
  have hU_open : IsOpen U := isOpen_lt Complex.continuous_re continuous_const
  let μ : Measure ℝ := laguerreEquilibriumMeasure α c hα hc
  have hsupp : ∀ ζ ∈ U, ζ ∉ algebraMap ℝ ℂ '' μ.support := by
    intro ζ (hζ : ζ.re < 0) ⟨x, hx, hxz⟩
    have hx_nn : 0 ≤ x := by
      by_contra hlt; push Not at hlt
      have hpos : 0 < μ (Iio 0) := (Measure.mem_support_iff_forall x).mp hx (Iio 0)
        (isOpen_Iio.mem_nhds hlt)
      rw [laguerreEquilibriumMeasure_Iio_zero hα hc] at hpos; exact lt_irrefl _ hpos
    have hre := congrArg Complex.re hxz
    simp only [Complex.coe_algebraMap, Complex.ofReal_re] at hre; linarith
  have hS_diff : DifferentiableOn ℂ (resolventTransform μ) U := fun ζ hζ ↦
    (hasDerivAt_resolventTransform ζ (hsupp ζ hζ)).differentiableAt.differentiableWithinAt
  have hU0_diff : DifferentiableOn ℂ
      (fun ζ : ℂ ↦ Complex.kummerU (c : ℂ) ((1 - α : ℝ) : ℂ) (-ζ)) U := fun ζ (hζ : ζ.re < 0) ↦
    ((Complex.hasDerivAt_kummerU (by simpa using hc) ((1 - α : ℝ) : ℂ)
      (by simpa using neg_pos.mpr hζ)).comp ζ
      (hasDerivAt_id ζ).neg).differentiableAt.differentiableWithinAt
  have hU1_diff : DifferentiableOn ℂ
      (fun ζ : ℂ ↦ Complex.kummerU ((c + 1 : ℝ) : ℂ) ((2 - α : ℝ) : ℂ) (-ζ)) U :=
    fun ζ (hζ : ζ.re < 0) ↦
      ((Complex.hasDerivAt_kummerU (by simpa using (by linarith : (0 : ℝ) < c + 1))
        ((2 - α : ℝ) : ℂ) (by simpa using neg_pos.mpr hζ)).comp ζ
        (hasDerivAt_id ζ).neg).differentiableAt.differentiableWithinAt
  have hfreq : ∃ᶠ ζ in 𝓝[≠] (-1 : ℂ),
      Complex.kummerU (c : ℂ) ((1 - α : ℝ) : ℂ) (-ζ) * resolventTransform μ ζ =
        Complex.kummerU ((c + 1 : ℝ) : ℂ) ((2 - α : ℝ) : ℂ) (-ζ) := by
    rw [Filter.frequently_iff]; intro S hS
    obtain ⟨V, hV_open, h1V, hVS⟩ := mem_nhdsWithin.mp hS
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV_open (-1 : ℂ) h1V
    let w : ℝ := 1 + ε / 2; have hw : 0 < w := by positivity
    refine ⟨-(w : ℂ), hVS ⟨hball ?_, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm,
        show -(w : ℂ) - (-1 : ℂ) = -((ε / 2 : ℝ) : ℂ) by dsimp [w]; push_cast; ring,
        norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact half_lt_self hε
    · simp only [mem_compl_iff, mem_singleton_iff]
      intro h; have hre := congrArg Complex.re h; simp [w] at hre; linarith
    · rw [resolventTransform_laguerreEquilibriumMeasure_neg_ofReal hα hc hw, tricomiStieltjes_def,
        neg_neg]
      have hne : Complex.kummerU (c : ℂ) ((1 - α : ℝ) : ℂ) (w : ℂ) ≠ 0 := fun h0 ↦ by
        have hre := congrArg Complex.re h0
        have hpos := Complex.kummerU_ofReal_re_pos hc (1 - α) hw
        rw [Complex.zero_re] at hre; linarith
      exact mul_div_cancel₀ _ hne
  exact ((Complex.analyticOnNhd_iff_differentiableOn hU_open).mpr
      (hU0_diff.mul hS_diff)).eqOn_of_preconnected_of_frequently_eq
    ((Complex.analyticOnNhd_iff_differentiableOn hU_open).mpr hU1_diff)
    (convex_halfSpace_re_lt 0).isPreconnected (by simp [U] : (-1 : ℂ) ∈ U) hfreq hz

/-- **Nonvanishing of the Kummer denominator** $\Psi(c, 1 - \alpha; w)$ on the right half-plane
$\mathrm{Re}\,w > 0$ for $\alpha > 0$ and $c > 0$: if $\Psi(c, 1 - \alpha; w) = 0$, the cleared
Stieltjes identity forces $\Psi(c + 1, 2 - \alpha; w) = 0$, hence $\Psi'(c, 1 - \alpha; w) = 0$,
and Kummer's second-order linear ODE then forces all derivatives at $w$ to vanish, contradicting
$\Psi(c, 1 - \alpha; 1) > 0$. -/
theorem kummerU_ne_zero_of_re_pos {α c : ℝ} (hα : 0 < α) (hc : 0 < c) {w : ℂ} (hw : 0 < w.re) :
    Complex.kummerU (c : ℂ) ((1 - α : ℝ) : ℂ) w ≠ 0 := by
  intro h0
  let a : ℂ := (c : ℂ); let b : ℂ := ((1 - α : ℝ) : ℂ)
  let V : Set ℂ := {ζ : ℂ | 0 < ζ.re}
  let U : ℂ → ℂ := Complex.kummerU a b
  have ha : 0 < a.re := by simpa [a] using hc
  have hV_open : IsOpen V := isOpen_lt continuous_const Complex.continuous_re
  have hU_diff : DifferentiableOn ℂ U V := fun ζ hζ ↦
    (Complex.hasDerivAt_kummerU ha b hζ).differentiableAt.differentiableWithinAt
  have hU_ana : AnalyticOnNhd ℂ U V :=
    (Complex.analyticOnNhd_iff_differentiableOn hV_open).mpr hU_diff
  have hU1_ana : AnalyticOnNhd ℂ (deriv U) V := hU_ana.deriv
  have hU2_ana : AnalyticOnNhd ℂ (deriv (deriv U)) V := hU1_ana.deriv
  have hU0 : U w = 0 := h0
  have hU1_val : Complex.kummerU ((c + 1 : ℝ) : ℂ) ((2 - α : ℝ) : ℂ) w = 0 := by
    have hmul := kummerU_mul_resolventTransform_laguerreEquilibriumMeasure hα hc (z := -w)
      (by simpa using hw)
    rw [neg_neg, h0, zero_mul] at hmul; exact hmul.symm
  have hU1 : deriv U w = 0 := by
    rw [Complex.deriv_kummerU ha b hw]
    have hcast : Complex.kummerU (a + 1) (b + 1) w = 0 := by
      convert hU1_val using 2 <;> simp [a, b]; ring
    rw [hcast, mul_zero]
  have hiter_zero : ∀ n : ℕ, iteratedDeriv n U w = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      match n with
      | 0 => simpa [iteratedDeriv_zero] using hU0
      | 1 => simpa [iteratedDeriv_one] using hU1
      | m + 2 =>
        let f1 : ℂ → ℂ := id * deriv (deriv U)
        let f2 : ℂ → ℂ := (fun ζ : ℂ ↦ b - ζ) * deriv U
        let f3 : ℂ → ℂ := fun ζ : ℂ ↦ a * U ζ
        have hode_ev : (f1 + f2 - f3) =ᶠ[𝓝 w] (0 : ℂ → ℂ) := by
          filter_upwards [hV_open.mem_nhds hw] with ζ hζ
          exact Complex.kummerU_ode ha b hζ
        have hdm0 : iteratedDeriv m (f1 + f2 - f3) w = 0 := by
          rw [(hode_ev.iteratedDeriv m).eq_of_nhds]; simp
        have hcdU : ContDiffAt ℂ m U w := (hU_ana w hw).contDiffAt
        have hcdU1 : ContDiffAt ℂ m (deriv U) w := (hU1_ana w hw).contDiffAt
        have hcdU2 : ContDiffAt ℂ m (deriv (deriv U)) w := (hU2_ana w hw).contDiffAt
        have hcd1 : ContDiffAt ℂ m f1 w := contDiffAt_id.mul hcdU2
        have hcd2 : ContDiffAt ℂ m f2 w :=
          (contDiffAt_const (c := b) |>.sub contDiffAt_id).mul hcdU1
        have hcd3 : ContDiffAt ℂ m f3 w := contDiffAt_const.mul hcdU
        have h1 : iteratedDeriv m f1 w = w * iteratedDeriv (m + 2) U w := by
          dsimp only [f1]
          rw [iteratedDeriv_mul contDiffAt_id hcdU2]
          refine (Finset.sum_eq_single 0 (fun j hj hj0 ↦ ?_) (by simp)).trans ?_
          · have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            rcases Nat.eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hj0) with rfl | hj1
            · rw [show iteratedDeriv (m - 1) (deriv (deriv U)) w =
                    iteratedDeriv (m - 1 + 2) U w by
                  rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
                    Function.iterate_add_apply]; rfl,
                ih (m - 1 + 2) (by omega), mul_zero]
            · rw [show iteratedDeriv j (id : ℂ → ℂ) w = 0 from by
                  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hj1
                  rw [show 2 + r = r + 1 + 1 by omega, iteratedDeriv_succ', iteratedDeriv_succ']
                  have hid : deriv (id : ℂ → ℂ) = fun _ ↦ (1 : ℂ) := funext deriv_id
                  have hzero : deriv (fun _ : ℂ ↦ (1 : ℂ)) = 0 := funext fun _ ↦ deriv_const _ _
                  rw [hid, hzero]; simp, mul_zero, zero_mul]
          · simp [show iteratedDeriv m (deriv (deriv U)) w = iteratedDeriv (m + 2) U w by
              rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
                Function.iterate_add_apply]; rfl]
        have h2 : iteratedDeriv m f2 w = 0 := by
          dsimp only [f2]
          rw [iteratedDeriv_mul (f := fun ζ : ℂ ↦ b - ζ) (contDiffAt_const.sub contDiffAt_id) hcdU1]
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [show iteratedDeriv (m - j) (deriv U) w = iteratedDeriv (m - j + 1) U w by
                rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
                  Function.iterate_add_apply]; rfl,
            ih (m - j + 1) (by omega), mul_zero]
        have h3 : iteratedDeriv m f3 w = 0 := by
          dsimp only [f3]; rw [iteratedDeriv_const_mul a hcdU, ih m (by omega), mul_zero]
        have hsum : iteratedDeriv m (f1 + f2 - f3) w =
            iteratedDeriv m f1 w + iteratedDeriv m f2 w - iteratedDeriv m f3 w := by
          rw [iteratedDeriv_sub (f := f1 + f2) (hcd1.add hcd2) hcd3,
            iteratedDeriv_add (f := f1) hcd1 hcd2]
        rw [hsum, h1, h2, h3, add_zero, sub_zero] at hdm0
        have hw0 : w ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hw; exact lt_irrefl _ hw
        exact (mul_eq_zero.mp hdm0).resolve_left hw0
  have hev0 : U =ᶠ[𝓝 w] 0 :=
    (analyticOrderAt_eq_top (f := U) (z₀ := w)).mp <| by
      by_contra hne
      lift analyticOrderAt U w to ℕ using hne with k hk
      have hle : ((k + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt U w :=
        (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hU_ana w hw)).mpr
          fun i _ ↦ hiter_zero i
      rw [← hk] at hle
      exact Nat.not_succ_le_self k (Nat.cast_le.mp hle)
  have h1zero : U (1 : ℂ) = 0 :=
    hU_ana.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_halfSpace_re_gt 0).isPreconnected
      hw hev0 (by simp [V] : (1 : ℂ) ∈ V)
  have hpos : 0 < (Complex.kummerU (c : ℂ) ((1 - α : ℝ) : ℂ) (1 : ℂ)).re := by
    simpa only [Complex.ofReal_one] using Complex.kummerU_ofReal_re_pos hc (1 - α) zero_lt_one
  have hre := congrArg Complex.re h1zero
  simp only [U, a, b, Complex.zero_re] at hre
  linarith

/-- **Complex Stieltjes transform formula on the left half-plane** $\mathrm{Re}\,z < 0$:
for $\alpha > 0$, $c > 0$, and every $z \in \mathbb{C}$ with $\mathrm{Re}\,z < 0$,
`MeasureTheory.resolventTransform ν_{α,c} z = tricomiStieltjes α c z`. -/
theorem resolventTransform_laguerreEquilibriumMeasure_eq_tricomiStieltjes {α c : ℝ}
    (hα : 0 < α) (hc : 0 < c) {z : ℂ} (hz : z.re < 0) :
    resolventTransform (laguerreEquilibriumMeasure α c hα hc : Measure ℝ) z =
      tricomiStieltjes α c z := by
  have hne : Complex.kummerU (c : ℂ) ((1 - α : ℝ) : ℂ) (-z) ≠ 0 :=
    kummerU_ne_zero_of_re_pos hα hc (by simpa using hz)
  rw [tricomiStieltjes_def, eq_div_iff hne, mul_comm]
  exact kummerU_mul_resolventTransform_laguerreEquilibriumMeasure hα hc hz


section Witnesses

/-- Concrete evaluation witness: for $\alpha = c = 1$ at $z = -1$, the Tricomi Stieltjes value
is strictly positive real (and hence nonzero). -/
theorem tricomiStieltjes_one_one_neg_one_ne_zero :
    tricomiStieltjes 1 1 (-1 : ℂ) ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  have hpos := tricomiStieltjes_neg_ofReal_re_pos 1 zero_lt_one (w := 1) zero_lt_one
  simp only [Complex.ofReal_one, Complex.zero_re] at hre hpos
  linarith

end Witnesses

end Papers.arxiv_2004_14613
