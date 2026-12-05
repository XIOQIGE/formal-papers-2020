module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juancho A. Collera, "Numerical Continuation
   and Bifurcation Analysis in a Harvested Predator-Prey Model with Time Delay using
   DDE-Biftool", arXiv:2009.12666v2, https://arxiv.org/abs/2009.12666, DOI:
   https://doi.org/10.1007/978-981-32-9832-3_12. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2009_12666.Stability
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Critical Delay Values and Hopf Transversality Conditions

This module formalizes the critical delay formulas and transversality conditions from
Sections 2.3 and 2.4 of Juancho A. Collera, *Numerical Continuation and Bifurcation Analysis
in a Harvested Predator-Prey Model with Time Delay using DDE-Biftool* (`arXiv:2009.12666v2`).

## Main declarations

- `trigNumerator`, `trigDenominator`, `trigDenom_sq_add_trigNum_sq`,
  `trigDenominator_pos_of_isPositiveEquilibrium`: trigonometric inversion numerator
  $\omega(a_3 \omega^2 + a_1 a_4 - a_2 a_3)$ and denominator $(a_4 - a_1 a_3)\omega^2 - a_2 a_4$,
  together with the Pythagorean identity
  $C(\omega)^2 + S(\omega)^2 = (a_4^2 + a_3^2 \omega^2)((\omega^2 - a_2)^2 + a_1^2 \omega^2)$
  and unconditional positivity $C(\omega) > 0$ at every positive equilibrium.
- `tan_freq_delay_eq`: tangent relation $\tan(\omega\tau) = S(\omega)/C(\omega)$ at purely
  imaginary characteristic roots.
- `critDelay`, `critDelayMinus`, `critDelayPlus`, `charPoly_critDelay_eq_zero`,
  `charPoly_critDelayMinus_eq_zero`, `charPoly_critDelayPlus_eq_zero`: critical delay values
  $\tau_k^\pm = \omega_\pm^{-1}(\arctan(S(\omega_\pm)/C(\omega_\pm)) + 2\pi k)$ and verification
  that $\Delta(\pm i\omega_\pm, \tau_k^\pm) = 0$.
- `deriv_charPoly_branch_eq_zero`, `re_deriv_branch_eq`,
  `transversality_sign_critDelayMinus`, `transversality_sign_critDelayPlus`: implicit
  differentiation along a characteristic root branch $\lambda(\tau)$ and proof that
  $\mathrm{sign}(\mathrm{Re}(d\lambda/d\tau)|_{\tau = \tau_k^\pm}) =
  \mathrm{sign}(h'(u_\pm)) = \pm 1$.

## Source correspondence

- `Collera_SEAMS_2018_revised_19_Jan_2019.tex`: Section 2.3 (Eq. (21)) and Section 2.4
  (transversality conditions).
-/

@[expose] public section

namespace Papers.arxiv_2009_12666

/-- Derivative $h'(u) = 2 u + \alpha$ of the auxiliary quadratic $h(u) = u^2 + \alpha u + \beta$. -/
def freqQuadDeriv (α u : ℝ) : ℝ :=
  2 * u + α

lemma freqQuadDeriv_def (α u : ℝ) : freqQuadDeriv α u = 2 * u + α := rfl

/-- Sign of $h'(u_-) = 2 u_- + \alpha$ is $-1$ in the two-root regime $\alpha < 0$, $\beta > 0$,
$h(\overline{u}) < 0$. -/
theorem freqQuadDeriv_posRootMinus_neg {α β : ℝ} (hα : α < 0) (hβ : 0 < β)
    (hv : freqQuad α β (freqVertex α) < 0) :
    freqQuadDeriv α (posRootMinus α β) < 0 := by
  have hm := (posRoots_order_of_vertex_neg hα hβ hv).2.1
  simp only [freqQuadDeriv_def, freqVertex_def] at *
  linarith

/-- Sign of $h'(u_+) = 2 u_+ + \alpha$ is $+1$ in the two-root regime $\alpha < 0$, $\beta > 0$,
$h(\overline{u}) < 0$. -/
theorem freqQuadDeriv_posRootPlus_pos {α β : ℝ} (hα : α < 0) (hβ : 0 < β)
    (hv : freqQuad α β (freqVertex α) < 0) :
    0 < freqQuadDeriv α (posRootPlus α β) := by
  have hp := (posRoots_order_of_vertex_neg hα hβ hv).2.2
  simp only [freqQuadDeriv_def, freqVertex_def] at *
  linarith

namespace HarvestedPredatorPrey

variable (sys : HarvestedPredatorPrey)

/-- Numerator $S(\omega) = \omega (a_3 \omega^2 + a_1 a_4 - a_2 a_3)$ in the critical delay
tangent formula. -/
def trigNumerator (x y ω : ℝ) : ℝ :=
  ω * (sys.coeffA3 x y * ω ^ 2 + sys.coeffA1 x y * sys.coeffA4 x y -
    sys.coeffA2 x y * sys.coeffA3 x y)

lemma trigNumerator_def (x y ω : ℝ) :
    sys.trigNumerator x y ω =
      ω * (sys.coeffA3 x y * ω ^ 2 + sys.coeffA1 x y * sys.coeffA4 x y -
        sys.coeffA2 x y * sys.coeffA3 x y) := rfl

/-- Denominator $C(\omega) = (a_4 - a_1 a_3)\omega^2 - a_2 a_4$ in the critical delay
tangent formula. -/
def trigDenominator (x y ω : ℝ) : ℝ :=
  (sys.coeffA4 x y - sys.coeffA1 x y * sys.coeffA3 x y) * ω ^ 2 -
    sys.coeffA2 x y * sys.coeffA4 x y

lemma trigDenominator_def (x y ω : ℝ) :
    sys.trigDenominator x y ω =
      (sys.coeffA4 x y - sys.coeffA1 x y * sys.coeffA3 x y) * ω ^ 2 -
        sys.coeffA2 x y * sys.coeffA4 x y := rfl

/-- Algebraic Pythagorean identity
$C(\omega)^2 + S(\omega)^2 = (a_4^2 + a_3^2 \omega^2)((\omega^2 - a_2)^2 + a_1^2 \omega^2)$. -/
theorem trigDenom_sq_add_trigNum_sq (x y ω : ℝ) :
    (sys.trigDenominator x y ω) ^ 2 + (sys.trigNumerator x y ω) ^ 2 =
      ((sys.coeffA4 x y) ^ 2 + (sys.coeffA3 x y) ^ 2 * ω ^ 2) *
        ((ω ^ 2 - sys.coeffA2 x y) ^ 2 + (sys.coeffA1 x y) ^ 2 * ω ^ 2) := by
  dsimp [trigDenominator, trigNumerator]
  ring

/-- At every positive equilibrium $(x, y)$ of `sys`, the tangent denominator
$C(\omega) = (a_4 - a_1 a_3)\omega^2 - a_2 a_4$ is strictly positive for all $\omega \in \mathbb{R}$
(since $a_4 - a_1 a_3 = a h > 0$ and $-a_2 a_4 > 0$). Thus the guard $C(\omega_\pm) > 0$ holds
automatically on positive equilibria. -/
theorem trigDenominator_pos_of_isPositiveEquilibrium {x y : ℝ}
    (hpos : sys.IsPositiveEquilibrium x y) (ω : ℝ) :
    0 < sys.trigDenominator x y ω := by
  rcases hpos with ⟨hx, hy, hprey, hpred⟩
  have hp : 0 < sys.r - sys.a * x - sys.b * y := by
    have hpx : (sys.r - sys.a * x - sys.b * y) * x = sys.h := by linarith
    nlinarith [sys.hh]
  have hq : 0 < sys.c * x - sys.d := by
    have hqy : (sys.c * x - sys.d) * y = sys.k := by linarith
    nlinarith [sys.hk]
  have ha2 : 0 < sys.coeffA2 x y := by
    simp only [coeffA2_def]
    have hbc : 0 < sys.b * sys.c * x * y := mul_pos (mul_pos (mul_pos sys.hb sys.hc) hx) hy
    nlinarith
  have hlead : sys.coeffA4 x y - sys.coeffA1 x y * sys.coeffA3 x y = sys.a * sys.h := by
    simp only [coeffA1_def, coeffA3_def, coeffA4_def]
    have hbal : sys.r * x - sys.a * x ^ 2 - sys.b * x * y = sys.h := by linarith
    calc
      -sys.a * x * (sys.c * x - sys.d) -
          (-(sys.r - sys.a * x - sys.b * y) - (sys.c * x - sys.d)) * (sys.a * x)
          = sys.a * (sys.r * x - sys.a * x ^ 2 - sys.b * x * y) := by ring
      _ = sys.a * sys.h := by rw [hbal]
  have hconst : 0 < -(sys.coeffA2 x y * sys.coeffA4 x y) := by
    simp only [coeffA4_def]
    have hprod : 0 < sys.coeffA2 x y * (sys.a * x * (sys.c * x - sys.d)) :=
      mul_pos ha2 (mul_pos (mul_pos sys.ha hx) hq)
    linarith
  rw [trigDenominator_def, hlead]
  have hterm : 0 ≤ sys.a * sys.h * ω ^ 2 :=
    mul_nonneg (le_of_lt (mul_pos sys.ha sys.hh)) (sq_nonneg ω)
  linarith

/-- Tangent formula $\tan(\omega\tau) = S(\omega)/C(\omega)$ whenever $\Delta(i\omega, \tau) = 0$
and $C(\omega) \neq 0$. -/
theorem tan_freq_delay_eq {x y τ ω : ℝ}
    (hroot : sys.charPoly x y τ (Complex.I * (ω : ℂ)) = 0)
    (hden : sys.trigDenominator x y ω ≠ 0) :
    Real.tan (ω * τ) = sys.trigNumerator x y ω / sys.trigDenominator x y ω := by
  obtain ⟨hreal, himag⟩ := (sys.charPoly_pureImag_iff_trig x y τ ω).mp hroot
  have hcos : ((sys.coeffA4 x y) ^ 2 + (sys.coeffA3 x y * ω) ^ 2) * Real.cos (ω * τ) =
      sys.trigDenominator x y ω := by
    dsimp [trigDenominator]
    linear_combination sys.coeffA4 x y * hreal - sys.coeffA3 x y * ω * himag
  have hsin : ((sys.coeffA4 x y) ^ 2 + (sys.coeffA3 x y * ω) ^ 2) * Real.sin (ω * τ) =
      sys.trigNumerator x y ω := by
    dsimp [trigNumerator]
    linear_combination sys.coeffA3 x y * ω * hreal + sys.coeffA4 x y * himag
  have hcos_ne : Real.cos (ω * τ) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hcos
    exact hden hcos.symm
  rw [Real.tan_eq_sin_div_cos, ← hsin, ← hcos]
  have hfactor_ne : (sys.coeffA4 x y) ^ 2 + (sys.coeffA3 x y * ω) ^ 2 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hcos
    exact hden hcos.symm
  exact (mul_div_mul_left _ _ hfactor_ne).symm

/-- Critical time delay sequence
$\tau_k(\omega) = \omega^{-1} (\arctan(S(\omega) / C(\omega)) + 2\pi k)$ for $k \in \mathbb{Z}$. -/
noncomputable def critDelay (x y ω : ℝ) (k : ℤ) : ℝ :=
  (Real.arctan (sys.trigNumerator x y ω / sys.trigDenominator x y ω) + 2 * Real.pi * k) / ω

lemma critDelay_def (x y ω : ℝ) (k : ℤ) :
    sys.critDelay x y ω k =
      (Real.arctan (sys.trigNumerator x y ω / sys.trigDenominator x y ω) + 2 * Real.pi * k) / ω :=
  rfl

/-- Lower critical delay sequence $\tau_k^- = \tau_k(\omega_-)$ ($k \in \mathbb{Z}$). -/
noncomputable def critDelayMinus (x y : ℝ) (k : ℤ) : ℝ :=
  sys.critDelay x y (critFreqMinus (sys.freqCoeffAlpha x y) (sys.freqCoeffBeta x y)) k

lemma critDelayMinus_def (x y : ℝ) (k : ℤ) :
    sys.critDelayMinus x y k =
      sys.critDelay x y (critFreqMinus (sys.freqCoeffAlpha x y) (sys.freqCoeffBeta x y)) k := rfl

/-- Upper critical delay sequence $\tau_k^+ = \tau_k(\omega_+)$ ($k \in \mathbb{Z}$). -/
noncomputable def critDelayPlus (x y : ℝ) (k : ℤ) : ℝ :=
  sys.critDelay x y (critFreqPlus (sys.freqCoeffAlpha x y) (sys.freqCoeffBeta x y)) k

lemma critDelayPlus_def (x y : ℝ) (k : ℤ) :
    sys.critDelayPlus x y k =
      sys.critDelay x y (critFreqPlus (sys.freqCoeffAlpha x y) (sys.freqCoeffBeta x y)) k := rfl

/-- If $\omega \neq 0$, $h(\omega^2) = 0$, and $C(\omega) > 0$, then $\lambda = \pm i\omega$
is a root of $\Delta(\lambda, \tau_k(\omega)) = 0$ for every $k \in \mathbb{Z}$. -/
theorem charPoly_critDelay_eq_zero {x y ω : ℝ} (hω : ω ≠ 0)
    (hquad : freqQuad (sys.freqCoeffAlpha x y) (sys.freqCoeffBeta x y) (ω ^ 2) = 0)
    (hden : 0 < sys.trigDenominator x y ω) (k : ℤ) :
    sys.charPoly x y (sys.critDelay x y ω k) (Complex.I * (ω : ℂ)) = 0 := by
  set C := sys.trigDenominator x y ω
  set S := sys.trigNumerator x y ω
  set D := (sys.coeffA4 x y) ^ 2 + (sys.coeffA3 x y) ^ 2 * ω ^ 2
  have hmod : (ω ^ 2 - sys.coeffA2 x y) ^ 2 + (sys.coeffA1 x y) ^ 2 * ω ^ 2 = D := by
    simp only [freqQuad_def, freqCoeffAlpha_def, freqCoeffBeta_def, D] at hquad ⊢
    linarith
  have hpyth : C ^ 2 + S ^ 2 = D ^ 2 := by
    have := sys.trigDenom_sq_add_trigNum_sq x y ω
    dsimp [C, S, D] at this hmod ⊢
    rw [this, hmod]
    ring
  have hD_pos : 0 < D := by
    have hC2 : 0 < C ^ 2 := sq_pos_of_pos hden
    have hS2 : 0 ≤ S ^ 2 := sq_nonneg S
    have hD_nonneg : 0 ≤ D := add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    nlinarith
  have hsqrt : Real.sqrt (1 + (S / C) ^ 2) = D / C := by
    have h1 : 1 + (S / C) ^ 2 = (D / C) ^ 2 := by
      have hC_ne : C ≠ 0 := ne_of_gt hden
      field_simp [hC_ne]
      linarith
    rw [h1, Real.sqrt_sq (le_of_lt (div_pos hD_pos hden))]
  have harg : ω * sys.critDelay x y ω k = Real.arctan (S / C) + (k : ℝ) * (2 * Real.pi) := by
    dsimp [critDelay, C, S]
    field_simp [hω]
  have hcos_eq : Real.cos (ω * sys.critDelay x y ω k) = C / D := by
    rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_arctan, hsqrt]
    have hC_ne : C ≠ 0 := ne_of_gt hden
    have hD_ne : D ≠ 0 := ne_of_gt hD_pos
    field_simp [hC_ne, hD_ne]
  have hsin_eq : Real.sin (ω * sys.critDelay x y ω k) = S / D := by
    rw [harg, Real.sin_add_int_mul_two_pi, Real.sin_arctan, hsqrt]
    have hC_ne : C ≠ 0 := ne_of_gt hden
    have hD_ne : D ≠ 0 := ne_of_gt hD_pos
    field_simp [hC_ne, hD_ne]
  rw [sys.charPoly_pureImag_iff_trig]
  have hD_ne : D ≠ 0 := ne_of_gt hD_pos
  rw [hcos_eq, hsin_eq]
  simp only [freqQuad_def, freqCoeffAlpha_def, freqCoeffBeta_def] at hquad
  constructor
  · rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hD_ne]
    simp only [C, S, D, trigDenominator_def, trigNumerator_def]
    ring
  · rw [mul_div_assoc', mul_div_assoc', ← sub_div, div_eq_iff hD_ne]
    simp only [C, S, D, trigDenominator_def, trigNumerator_def]
    ring

/-- At $\tau = \tau_k^-$ ($k \in \mathbb{Z}$), $\lambda = \pm i\omega_-$ are roots of the
characteristic equation whenever $\alpha < 0$, $\beta > 0$, $h(\overline{u}) < 0$, and
$C(\omega_-) > 0$. -/
theorem charPoly_critDelayMinus_eq_zero {x y : ℝ}
    (hα : sys.freqCoeffAlpha x y < 0) (hβ : 0 < sys.freqCoeffBeta x y)
    (hv : freqQuad (sys.freqCoeffAlpha x y) (sys.freqCoeffBeta x y)
      (freqVertex (sys.freqCoeffAlpha x y)) < 0)
    (hden : 0 < sys.trigDenominator x y
      (critFreqMinus (sys.freqCoeffAlpha x y) (sys.freqCoeffBeta x y)))
    (k : ℤ) :
    sys.charPoly x y (sys.critDelayMinus x y k)
      (Complex.I * (critFreqMinus (sys.freqCoeffAlpha x y) (sys.freqCoeffBeta x y) : ℂ)) = 0 := by
  set α := sys.freqCoeffAlpha x y
  set β := sys.freqCoeffBeta x y
  obtain ⟨hm_pos, _, _⟩ := posRoots_order_of_vertex_neg hα hβ hv
  have hmem : posRootMinus α β ∈ posRoots α β := by
    rw [(posRoots_eq_pair_of_vertex_neg hα hβ hv).1]
    simp
  have hω_ne : critFreqMinus α β ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hm_pos)
  have hsq : (critFreqMinus α β) ^ 2 = posRootMinus α β := Real.sq_sqrt (le_of_lt hm_pos)
  apply sys.charPoly_critDelay_eq_zero hω_ne _ hden k
  rw [hsq]
  exact hmem.2

/-- At $\tau = \tau_k^+$ ($k \in \mathbb{Z}$), $\lambda = \pm i\omega_+$ are roots of the
characteristic equation whenever $\alpha < 0$, $\beta > 0$, $h(\overline{u}) < 0$, and
$C(\omega_+) > 0$. -/
theorem charPoly_critDelayPlus_eq_zero {x y : ℝ}
    (hα : sys.freqCoeffAlpha x y < 0) (hβ : 0 < sys.freqCoeffBeta x y)
    (hv : freqQuad (sys.freqCoeffAlpha x y) (sys.freqCoeffBeta x y)
      (freqVertex (sys.freqCoeffAlpha x y)) < 0)
    (hden : 0 < sys.trigDenominator x y
      (critFreqPlus (sys.freqCoeffAlpha x y) (sys.freqCoeffBeta x y)))
    (k : ℤ) :
    sys.charPoly x y (sys.critDelayPlus x y k)
      (Complex.I * (critFreqPlus (sys.freqCoeffAlpha x y) (sys.freqCoeffBeta x y) : ℂ)) = 0 := by
  set α := sys.freqCoeffAlpha x y
  set β := sys.freqCoeffBeta x y
  obtain ⟨hm_pos, hm_lt, hp_gt⟩ := posRoots_order_of_vertex_neg hα hβ hv
  have hp_pos : 0 < posRootPlus α β := by linarith
  have hmem : posRootPlus α β ∈ posRoots α β := by
    rw [(posRoots_eq_pair_of_vertex_neg hα hβ hv).1]
    simp
  have hω_ne : critFreqPlus α β ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp_pos)
  have hsq : (critFreqPlus α β) ^ 2 = posRootPlus α β := Real.sq_sqrt (le_of_lt hp_pos)
  apply sys.charPoly_critDelay_eq_zero hω_ne _ hden k
  rw [hsq]
  exact hmem.2

/-- Implicit derivative identity along a differentiable characteristic root branch $\lambda(\tau)$
satisfying $\Delta(\lambda(\tau), \tau) = 0$. -/
theorem deriv_charPoly_branch_eq_zero {x y τ0 : ℝ} {lam : ℝ → ℂ} {lam' : ℂ}
    (hlam : HasDerivAt lam lam' τ0)
    (hbranch : HasDerivAt (fun τ ↦ sys.charPoly x y τ (lam τ)) 0 τ0) :
    ((2 * lam τ0 + (sys.coeffA1 x y : ℂ)) +
        (sys.coeffA3 x y : ℂ) * Complex.exp (-lam τ0 * (τ0 : ℂ)) -
        (τ0 : ℂ) * ((sys.coeffA3 x y : ℂ) * lam τ0 + (sys.coeffA4 x y : ℂ)) *
          Complex.exp (-lam τ0 * (τ0 : ℂ))) * lam' =
      lam τ0 * ((sys.coeffA3 x y : ℂ) * lam τ0 + (sys.coeffA4 x y : ℂ)) *
        Complex.exp (-lam τ0 * (τ0 : ℂ)) := by
  set a1 : ℂ := (sys.coeffA1 x y : ℂ)
  set a2 : ℂ := (sys.coeffA2 x y : ℂ)
  set a3 : ℂ := (sys.coeffA3 x y : ℂ)
  set a4 : ℂ := (sys.coeffA4 x y : ℂ)
  have hpoly1 : HasDerivAt (fun τ ↦ lam τ ^ 2 + a1 * lam τ + a2)
      ((2 * lam τ0 + a1) * lam') τ0 := by
    have hp2 : HasDerivAt (fun τ ↦ lam τ ^ 2) ((2 : ℂ) * lam τ0 ^ (2 - 1) * lam') τ0 :=
      hlam.pow 2
    have hp1 : HasDerivAt (fun τ ↦ a1 * lam τ) (a1 * lam') τ0 := hlam.const_mul a1
    have hp0 : HasDerivAt (fun _ : ℝ ↦ a2) 0 τ0 := hasDerivAt_const τ0 a2
    convert (hp2.add hp1).add hp0 using 1
    ring
  have hlin : HasDerivAt (fun τ ↦ a3 * lam τ + a4) (a3 * lam') τ0 :=
    (hlam.const_mul a3).add_const a4
  have hτ : HasDerivAt (fun τ : ℝ ↦ (τ : ℂ)) 1 τ0 := by
    simpa using (hasDerivAt_id τ0).ofReal_comp
  have harg : HasDerivAt (fun τ : ℝ ↦ -lam τ * (τ : ℂ))
      (-lam' * (τ0 : ℂ) + -lam τ0 * 1) τ0 :=
    (hlam.neg.mul hτ)
  have hexp : HasDerivAt (fun τ : ℝ ↦ Complex.exp (-lam τ * (τ : ℂ)))
      (Complex.exp (-lam τ0 * (τ0 : ℂ)) * (-lam' * (τ0 : ℂ) + -lam τ0 * 1)) τ0 :=
    Complex.hasDerivAt_exp _ |>.comp τ0 harg
  have hprod : HasDerivAt
      (fun τ : ℝ ↦ (a3 * lam τ + a4) * Complex.exp (-lam τ * (τ : ℂ)))
      (a3 * lam' * Complex.exp (-lam τ0 * (τ0 : ℂ)) +
        (a3 * lam τ0 + a4) *
          (Complex.exp (-lam τ0 * (τ0 : ℂ)) * (-lam' * (τ0 : ℂ) + -lam τ0 * 1))) τ0 :=
    hlin.mul hexp
  have htot : HasDerivAt (fun τ : ℝ ↦ sys.charPoly x y τ (lam τ))
      ((2 * lam τ0 + a1) * lam' +
        (a3 * lam' * Complex.exp (-lam τ0 * (τ0 : ℂ)) +
          (a3 * lam τ0 + a4) *
            (Complex.exp (-lam τ0 * (τ0 : ℂ)) * (-lam' * (τ0 : ℂ) + -lam τ0 * 1)))) τ0 :=
    hpoly1.add hprod
  have heq := htot.unique hbranch
  linear_combination heq

/-- Transversality identity at a purely imaginary crossing $\lambda(\tau_0) = i\omega$
($\omega \neq 0$, $a_1 + a_3 > 0$): $\lambda'(\tau_0) \neq 0$ and
$\mathrm{Re}(\lambda'(\tau_0)) = \frac{\|\lambda'(\tau_0)\|^2}{a_4^2 + a_3^2 \omega^2}
h'(\omega^2)$. -/
theorem re_deriv_branch_eq {x y τ0 ω : ℝ} {lam : ℝ → ℂ} {lam' : ℂ}
    (hω : ω ≠ 0) (h13 : 0 < sys.coeffA1 x y + sys.coeffA3 x y)
    (hroot : sys.charPoly x y τ0 (Complex.I * (ω : ℂ)) = 0)
    (hlam0 : lam τ0 = Complex.I * (ω : ℂ))
    (hlam : HasDerivAt lam lam' τ0)
    (hbranch : HasDerivAt (fun τ ↦ sys.charPoly x y τ (lam τ)) 0 τ0) :
    lam' ≠ 0 ∧
      lam'.re =
        (Complex.normSq lam' / ((sys.coeffA4 x y) ^ 2 + (sys.coeffA3 x y) ^ 2 * ω ^ 2)) *
          freqQuadDeriv (sys.freqCoeffAlpha x y) (ω ^ 2) := by
  set a1 := sys.coeffA1 x y
  set a2 := sys.coeffA2 x y
  set a3 := sys.coeffA3 x y
  set a4 := sys.coeffA4 x y
  set D := a4 ^ 2 + a3 ^ 2 * ω ^ 2
  have hquad := sys.charPoly_pureImag_imp_freqQuad hroot
  have hmod : (ω ^ 2 - a2) ^ 2 + a1 ^ 2 * ω ^ 2 = D := by
    simp only [freqQuad_def, freqCoeffAlpha_def, freqCoeffBeta_def, D, a1, a2, a3, a4] at hquad ⊢
    linarith
  have hD_pos : 0 < D := by
    by_contra hle
    push Not at hle
    have hD0 : D = 0 :=
      le_antisymm hle (add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    have ha4 : a4 = 0 := by nlinarith [sq_nonneg a4, sq_nonneg (a3 * ω)]
    have ha3 : a3 = 0 := by
      have : (a3 * ω) ^ 2 = 0 := by dsimp [D] at hD0; nlinarith [sq_nonneg a4]
      exact (mul_eq_zero.mp (sq_eq_zero_iff.mp this)).resolve_right hω
    have hω2a2 : ω ^ 2 = a2 := by
      have : (ω ^ 2 - a2) ^ 2 = 0 := by nlinarith [sq_nonneg (ω ^ 2 - a2), sq_nonneg (a1 * ω)]
      linarith [sq_eq_zero_iff.mp this]
    have ha1 : a1 = 0 := by
      have : (a1 * ω) ^ 2 = 0 := by nlinarith [sq_nonneg (ω ^ 2 - a2), sq_nonneg (a1 * ω)]
      exact (mul_eq_zero.mp (sq_eq_zero_iff.mp this)).resolve_right hω
    dsimp [a1, a3] at ha1 ha3
    linarith
  have himp := sys.deriv_charPoly_branch_eq_zero hlam hbranch
  rw [hlam0] at himp
  have hexp_rel : ((a3 : ℂ) * (Complex.I * (ω : ℂ)) + (a4 : ℂ)) *
      Complex.exp (-(Complex.I * (ω : ℂ)) * (τ0 : ℂ)) =
      -((Complex.I * (ω : ℂ)) ^ 2 + (a1 : ℂ) * (Complex.I * (ω : ℂ)) + (a2 : ℂ)) := by
    simp only [charPoly_def] at hroot
    linear_combination hroot
  have hlam'_ne : lam' ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at himp
    have hrhs : (Complex.I * (ω : ℂ)) *
        (-((Complex.I * (ω : ℂ)) ^ 2 + (a1 : ℂ) * (Complex.I * (ω : ℂ)) + (a2 : ℂ))) = 0 := by
      rw [← hexp_rel]
      linear_combination -himp
    have hIω_ne : Complex.I * (ω : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)
    rcases mul_eq_zero.mp hrhs with h1 | h2
    · exact hIω_ne h1
    · have hnorm_zero : Complex.normSq
          ((Complex.I * (ω : ℂ)) ^ 2 + (a1 : ℂ) * (Complex.I * (ω : ℂ)) + (a2 : ℂ)) = 0 := by
        rw [neg_eq_zero.mp h2, map_zero]
      have hnorm_val : Complex.normSq
          ((Complex.I * (ω : ℂ)) ^ 2 + (a1 : ℂ) * (Complex.I * (ω : ℂ)) + (a2 : ℂ)) =
          (ω ^ 2 - a2) ^ 2 + a1 ^ 2 * ω ^ 2 := by
        simp only [Complex.normSq_apply, sq, Complex.add_re, Complex.add_im, Complex.mul_re,
          Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
        ring
      linarith
  refine ⟨hlam'_ne, ?_⟩
  set P : ℂ := (Complex.I * (ω : ℂ)) ^ 2 + (a1 : ℂ) * (Complex.I * (ω : ℂ)) + (a2 : ℂ)
  set Q : ℂ := (a3 : ℂ) * (Complex.I * (ω : ℂ)) + (a4 : ℂ)
  have hQ_ne : Q ≠ 0 := by
    intro h0
    rw [h0, zero_mul, eq_comm, neg_eq_zero] at hexp_rel
    have hnorm_val : Complex.normSq P = (ω ^ 2 - a2) ^ 2 + a1 ^ 2 * ω ^ 2 := by
      simp only [P, Complex.normSq_apply, sq, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hexp_rel, map_zero] at hnorm_val
    linarith
  have hP_ne : P ≠ 0 := by
    intro h0
    have hnorm_val : Complex.normSq P = (ω ^ 2 - a2) ^ 2 + a1 ^ 2 * ω ^ 2 := by
      simp only [P, Complex.normSq_apply, sq, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [h0, map_zero] at hnorm_val
    linarith
  have hIω_ne : Complex.I * (ω : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)
  have hinv_eq : lam'⁻¹ =
      -(2 * (Complex.I * (ω : ℂ)) + (a1 : ℂ)) / ((Complex.I * (ω : ℂ)) * P) +
        (a3 : ℂ) / ((Complex.I * (ω : ℂ)) * Q) - (τ0 : ℂ) / (Complex.I * (ω : ℂ)) := by
    have hmul_Q : Q * (((2 * (Complex.I * (ω : ℂ)) + (a1 : ℂ)) +
        (a3 : ℂ) * Complex.exp (-(Complex.I * (ω : ℂ)) * (τ0 : ℂ)) -
        (τ0 : ℂ) * Q * Complex.exp (-(Complex.I * (ω : ℂ)) * (τ0 : ℂ))) * lam') =
        Q * ((Complex.I * (ω : ℂ)) * Q * Complex.exp (-(Complex.I * (ω : ℂ)) * (τ0 : ℂ))) :=
      congr_arg (Q * ·) himp
    have hsimp : (((2 * (Complex.I * (ω : ℂ)) + (a1 : ℂ)) * Q - (a3 : ℂ) * P +
        (τ0 : ℂ) * P * Q) * lam') = -(Complex.I * (ω : ℂ)) * P * Q := by
      calc
        (((2 * (Complex.I * (ω : ℂ)) + (a1 : ℂ)) * Q - (a3 : ℂ) * P +
            (τ0 : ℂ) * P * Q) * lam')
            = Q * (((2 * (Complex.I * (ω : ℂ)) + (a1 : ℂ)) +
                (a3 : ℂ) * Complex.exp (-(Complex.I * (ω : ℂ)) * (τ0 : ℂ)) -
                (τ0 : ℂ) * Q * Complex.exp (-(Complex.I * (ω : ℂ)) * (τ0 : ℂ))) * lam') -
              ((a3 : ℂ) * lam' - (τ0 : ℂ) * Q * lam') *
                (Q * Complex.exp (-(Complex.I * (ω : ℂ)) * (τ0 : ℂ)) + P) := by ring
        _ = Q * ((Complex.I * (ω : ℂ)) * Q * Complex.exp (-(Complex.I * (ω : ℂ)) * (τ0 : ℂ))) -
              ((a3 : ℂ) * lam' - (τ0 : ℂ) * Q * lam') *
                (Q * Complex.exp (-(Complex.I * (ω : ℂ)) * (τ0 : ℂ)) + P) := by rw [hmul_Q]
        _ = -(Complex.I * (ω : ℂ)) * P * Q +
              ((Complex.I * (ω : ℂ)) * Q - (a3 : ℂ) * lam' + (τ0 : ℂ) * Q * lam') *
                (Q * Complex.exp (-(Complex.I * (ω : ℂ)) * (τ0 : ℂ)) + P) := by ring
        _ = -(Complex.I * (ω : ℂ)) * P * Q := by
              have hQP0 : Q * Complex.exp (-(Complex.I * (ω : ℂ)) * (τ0 : ℂ)) + P = 0 := by
                dsimp [P, Q]; linear_combination hexp_rel
              rw [hQP0, mul_zero, add_zero]
    have hdenom_ne : (Complex.I * (ω : ℂ)) * P * Q ≠ 0 :=
      mul_ne_zero (mul_ne_zero hIω_ne hP_ne) hQ_ne
    have hinv1 : lam'⁻¹ =
        ((2 * (Complex.I * (ω : ℂ)) + (a1 : ℂ)) * Q - (a3 : ℂ) * P + (τ0 : ℂ) * P * Q) /
          (-(Complex.I * (ω : ℂ)) * P * Q) := by
      rw [eq_div_iff (by intro h0; exact hdenom_ne (by linear_combination -h0)),
        inv_mul_eq_iff_eq_mul₀ hlam'_ne]
      linear_combination hsimp.symm
    rw [hinv1]
    field_simp [hIω_ne, hP_ne, hQ_ne]
    ring
  have hre_inv : (lam'⁻¹).re = freqQuadDeriv (sys.freqCoeffAlpha x y) (ω ^ 2) / D := by
    rw [hinv_eq]
    have hterm1 : (-(2 * (Complex.I * (ω : ℂ)) + (a1 : ℂ)) / ((Complex.I * (ω : ℂ)) * P)).re =
        (2 * ω ^ 2 + a1 ^ 2 - 2 * a2) / D := by
      rw [Complex.div_re, Complex.normSq_mul]
      have hnormIω : Complex.normSq (Complex.I * (ω : ℂ)) = ω ^ 2 := by
        simp [Complex.normSq_apply, sq]
      have hnormP : Complex.normSq P = D := by
        rw [← hmod]
        simp only [P, Complex.normSq_apply, sq, Complex.add_re, Complex.add_im, Complex.mul_re,
          Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [hnormIω, hnormP]
      simp only [P, Complex.neg_re, Complex.neg_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, sq]
      have hω2_ne : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω
      have hD_ne : D ≠ 0 := ne_of_gt hD_pos
      field_simp [hω2_ne, hD_ne]
      ring
    have hterm2 : ((a3 : ℂ) / ((Complex.I * (ω : ℂ)) * Q)).re = -a3 ^ 2 / D := by
      rw [Complex.div_re, Complex.normSq_mul]
      have hnormIω : Complex.normSq (Complex.I * (ω : ℂ)) = ω ^ 2 := by
        simp [Complex.normSq_apply, sq]
      have hnormQ : Complex.normSq Q = D := by
        dsimp [D]
        simp only [Q, Complex.normSq_apply, sq, Complex.add_re, Complex.add_im, Complex.mul_re,
          Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [hnormIω, hnormQ]
      simp only [Q, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, sq]
      have hω2_ne : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω
      have hD_ne : D ≠ 0 := ne_of_gt hD_pos
      field_simp [hω2_ne, hD_ne]
      ring
    have hterm3 : ((τ0 : ℂ) / (Complex.I * (ω : ℂ))).re = 0 := by
      rw [Complex.div_re]
      simp [Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    simp only [Complex.sub_re, Complex.add_re, hterm1, hterm2, hterm3, sub_zero, ← add_div]
    congr 1
    simp only [freqQuadDeriv_def, freqCoeffAlpha_def, a1, a2, a3]
    ring
  have hre_self : lam'.re = Complex.normSq lam' * (lam'⁻¹).re := by
    rw [Complex.inv_re]
    have hns : Complex.normSq lam' ≠ 0 := ne_of_gt (Complex.normSq_pos.mpr hlam'_ne)
    field_simp [hns]
  rw [hre_self, hre_inv]
  ring

/-- Transversality condition at $\tau = \tau_k^-$ ($k \in \mathbb{Z}$): when $a_1 + a_3 > 0$,
$\alpha < 0$, $\beta > 0$, $h(\overline{u}) < 0$, and $C(\omega_-) > 0$, any differentiable
characteristic root branch crossing $i\omega_-$ at $\tau_k^-$ satisfies
$\mathrm{Re}(\lambda'(\tau_k^-)) < 0$ (moving toward the open left half-plane). -/
theorem transversality_sign_critDelayMinus {x y : ℝ}
    (h13 : 0 < sys.coeffA1 x y + sys.coeffA3 x y)
    (hα : sys.freqCoeffAlpha x y < 0) (hβ : 0 < sys.freqCoeffBeta x y)
    (hv : freqQuad (sys.freqCoeffAlpha x y) (sys.freqCoeffBeta x y)
      (freqVertex (sys.freqCoeffAlpha x y)) < 0)
    (hden : 0 < sys.trigDenominator x y
      (critFreqMinus (sys.freqCoeffAlpha x y) (sys.freqCoeffBeta x y)))
    (k : ℤ) {lam : ℝ → ℂ} {lam' : ℂ}
    (hlam0 : lam (sys.critDelayMinus x y k) =
      Complex.I * (critFreqMinus (sys.freqCoeffAlpha x y) (sys.freqCoeffBeta x y) : ℂ))
    (hlam : HasDerivAt lam lam' (sys.critDelayMinus x y k))
    (hbranch : HasDerivAt (fun τ ↦ sys.charPoly x y τ (lam τ)) 0 (sys.critDelayMinus x y k)) :
    lam'.re < 0 := by
  set α := sys.freqCoeffAlpha x y
  set β := sys.freqCoeffBeta x y
  set ωm := critFreqMinus α β
  obtain ⟨hm_pos, _, _⟩ := posRoots_order_of_vertex_neg hα hβ hv
  have hω_ne : ωm ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hm_pos)
  have hroot := sys.charPoly_critDelayMinus_eq_zero hα hβ hv hden k
  obtain ⟨hlam'_ne, hre⟩ := sys.re_deriv_branch_eq hω_ne h13 hroot hlam0 hlam hbranch
  have hsq : ωm ^ 2 = posRootMinus α β := Real.sq_sqrt (le_of_lt hm_pos)
  have hderiv_neg : freqQuadDeriv α (ωm ^ 2) < 0 := by
    rw [hsq]
    exact freqQuadDeriv_posRootMinus_neg hα hβ hv
  have hD_pos : 0 < (sys.coeffA4 x y) ^ 2 + (sys.coeffA3 x y) ^ 2 * ωm ^ 2 := by
    have hpyth := sys.trigDenom_sq_add_trigNum_sq x y ωm
    have hquad : freqQuad α β (ωm ^ 2) = 0 := by
      rw [hsq]
      have hmem : posRootMinus α β ∈ posRoots α β := by
        rw [(posRoots_eq_pair_of_vertex_neg hα hβ hv).1]; simp
      exact hmem.2
    have hmod : (ωm ^ 2 - sys.coeffA2 x y) ^ 2 + (sys.coeffA1 x y) ^ 2 * ωm ^ 2 =
        (sys.coeffA4 x y) ^ 2 + (sys.coeffA3 x y) ^ 2 * ωm ^ 2 := by
      simp only [freqQuad_def, freqCoeffAlpha_def, freqCoeffBeta_def, α, β] at hquad
      linarith
    have hC2 : 0 < (sys.trigDenominator x y ωm) ^ 2 := sq_pos_of_pos hden
    have hS2 : 0 ≤ (sys.trigNumerator x y ωm) ^ 2 := sq_nonneg _
    have hD_nonneg : 0 ≤ (sys.coeffA4 x y) ^ 2 + (sys.coeffA3 x y) ^ 2 * ωm ^ 2 :=
      add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    nlinarith
  have hns_pos : 0 < Complex.normSq lam' := Complex.normSq_pos.mpr hlam'_ne
  rw [hre]
  exact mul_neg_of_pos_of_neg (div_pos hns_pos hD_pos) hderiv_neg

/-- Transversality condition at $\tau = \tau_k^+$ ($k \in \mathbb{Z}$): when $a_1 + a_3 > 0$,
$\alpha < 0$, $\beta > 0$, $h(\overline{u}) < 0$, and $C(\omega_+) > 0$, any differentiable
characteristic root branch crossing $i\omega_+$ at $\tau_k^+$ satisfies
$\mathrm{Re}(\lambda'(\tau_k^+)) > 0$ (moving toward the open right half-plane). -/
theorem transversality_sign_critDelayPlus {x y : ℝ}
    (h13 : 0 < sys.coeffA1 x y + sys.coeffA3 x y)
    (hα : sys.freqCoeffAlpha x y < 0) (hβ : 0 < sys.freqCoeffBeta x y)
    (hv : freqQuad (sys.freqCoeffAlpha x y) (sys.freqCoeffBeta x y)
      (freqVertex (sys.freqCoeffAlpha x y)) < 0)
    (hden : 0 < sys.trigDenominator x y
      (critFreqPlus (sys.freqCoeffAlpha x y) (sys.freqCoeffBeta x y)))
    (k : ℤ) {lam : ℝ → ℂ} {lam' : ℂ}
    (hlam0 : lam (sys.critDelayPlus x y k) =
      Complex.I * (critFreqPlus (sys.freqCoeffAlpha x y) (sys.freqCoeffBeta x y) : ℂ))
    (hlam : HasDerivAt lam lam' (sys.critDelayPlus x y k))
    (hbranch : HasDerivAt (fun τ ↦ sys.charPoly x y τ (lam τ)) 0 (sys.critDelayPlus x y k)) :
    0 < lam'.re := by
  set α := sys.freqCoeffAlpha x y
  set β := sys.freqCoeffBeta x y
  set ωp := critFreqPlus α β
  obtain ⟨hm_pos, hm_lt, hp_gt⟩ := posRoots_order_of_vertex_neg hα hβ hv
  have hp_pos : 0 < posRootPlus α β := by linarith
  have hω_ne : ωp ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp_pos)
  have hroot := sys.charPoly_critDelayPlus_eq_zero hα hβ hv hden k
  obtain ⟨hlam'_ne, hre⟩ := sys.re_deriv_branch_eq hω_ne h13 hroot hlam0 hlam hbranch
  have hsq : ωp ^ 2 = posRootPlus α β := Real.sq_sqrt (le_of_lt hp_pos)
  have hderiv_pos : 0 < freqQuadDeriv α (ωp ^ 2) := by
    rw [hsq]
    exact freqQuadDeriv_posRootPlus_pos hα hβ hv
  have hD_pos : 0 < (sys.coeffA4 x y) ^ 2 + (sys.coeffA3 x y) ^ 2 * ωp ^ 2 := by
    have hpyth := sys.trigDenom_sq_add_trigNum_sq x y ωp
    have hquad : freqQuad α β (ωp ^ 2) = 0 := by
      rw [hsq]
      have hmem : posRootPlus α β ∈ posRoots α β := by
        rw [(posRoots_eq_pair_of_vertex_neg hα hβ hv).1]; simp
      exact hmem.2
    have hmod : (ωp ^ 2 - sys.coeffA2 x y) ^ 2 + (sys.coeffA1 x y) ^ 2 * ωp ^ 2 =
        (sys.coeffA4 x y) ^ 2 + (sys.coeffA3 x y) ^ 2 * ωp ^ 2 := by
      simp only [freqQuad_def, freqCoeffAlpha_def, freqCoeffBeta_def, α, β] at hquad
      linarith
    have hC2 : 0 < (sys.trigDenominator x y ωp) ^ 2 := sq_pos_of_pos hden
    have hS2 : 0 ≤ (sys.trigNumerator x y ωp) ^ 2 := sq_nonneg _
    have hD_nonneg : 0 ≤ (sys.coeffA4 x y) ^ 2 + (sys.coeffA3 x y) ^ 2 * ωp ^ 2 :=
      add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    nlinarith
  have hns_pos : 0 < Complex.normSq lam' := Complex.normSq_pos.mpr hlam'_ne
  rw [hre]
  exact mul_pos (div_pos hns_pos hD_pos) hderiv_pos

end HarvestedPredatorPrey

end Papers.arxiv_2009_12666
