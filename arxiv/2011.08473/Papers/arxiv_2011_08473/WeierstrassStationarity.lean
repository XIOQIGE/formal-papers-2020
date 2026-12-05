module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yutong Zhang, Boya Di, Hongliang Zhang,
   Jinlong Lin, Yonghui Li, Lingyang Song, "Beyond Cell-free MIMO: Energy Efficient
   Reconfigurable Intelligent Surface Aided Cell-free MIMO Communications", arXiv:2011.08473
   (v1), https://arxiv.org/abs/2011.08473. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2011_08473.ShermanMorrisonPhase

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Instances.Matrix

/-!
# Single-Element RIS Stationarity Laurent Polynomial and Weierstrass Quartic

This module formalizes the calculus stationarity condition for single-element RIS phase
optimization of `rationalPhaseObj`, the trigonometric Laurent polynomial, the Weierstrass tangent
half-angle quartic reduction, explicit non-degenerate counterexamples documenting the Appendix B
auxiliary-angle and half-angle discrepancies, and the end-to-end single-element RIS stationarity
equivalence directly on `analogPowerObj` under standard Lean axioms (`arXiv:2011.08473v1`).

## Main declarations

* `rationalPhaseObj`, `coeffB1`–`coeffB5`, `stationaryLaurentPoly`: Single-element rational
  phase objective and its degree-2 complex trigonometric Laurent stationarity polynomial.
* `hasDerivAt_risElementResponse`, `hasDerivAt_rationalPhaseNum`, `hasDerivAt_rationalPhaseDen`,
  `hasDerivAt_rationalPhaseObj`, `deriv_rationalPhaseObj_eq_zero_iff`: Exact derivative of
  `rationalPhaseObj` and exact equivalence between vanishing derivative and vanishing
  `stationaryLaurentPoly`.
* `risElementResponse_eq_cos_add_sin_mul_I`, `risElementResponse_re`, `risElementResponse_im`,
  `stationaryLaurentPoly_re_eq_trig`, `coeffB3_re_of_real`,
  `stationaryLaurentPoly_re_eq_aux_angle`, `exists_counterexample_appendixB_auxAngle`:
  Euler trigonometric expansion, special-case auxiliary-angle reduction, and counterexample to
  Appendix B's omitted $\mathrm{Re}(b_3)$ and inverted $\tan \gamma_1, \tan \gamma_2$.
* `theta_eq_two_arctan_tan_half`, `sin_eq_two_tan_half_div`,
  `sin_pi_div_three_ne_two_tan_half_div_one_add_tan_sq`, `cos_eq_one_sub_tan_half_sq_div`,
  `weierstrassQuarticPoly`, `stationaryLaurentPoly_re_eq_weierstrassQuarticPoly`,
  `stationaryLaurentPoly_re_eq_zero_iff_weierstrassQuarticPoly`: Weierstrass tangent half-angle
  identities and quartic equivalence in $\chi = \tan(\theta / 2)$.
* `weierstrassQuarticPoly_eq_zero_of_deriv_eq_zero`, `im_trace_inv_hermitian_eq_zero`,
  `weierstrassQuarticPoly_eq_zero_of_deriv_re_eq_zero`,
  `deriv_re_rationalPhaseObj_eq_zero_iff_weierstrassQuarticPoly`: Vanishing of
  `weierstrassQuarticPoly` at stationary points of `rationalPhaseObj` and exact equivalence for
  its real part when realized as the inverse-Gram trace of a Hermitian rank-two perturbation.
* `elemConstMatrix_conjTranspose`,
  `deriv_analogPowerObj_equivChannel_eq_zero_iff_weierstrassQuarticPoly`,
  `deriv_analogPowerObj_reflectedChannel_eq_zero_iff_weierstrassQuarticPoly`: End-to-end
  single-element RIS stationarity equivalence directly on `analogPowerObj` (for both
  `equivChannel` and `reflectedChannel`) via `weierstrassQuarticPoly`.

## Source correspondence

* `arXiv:2011.08473v1`, Section IV-B & Algorithm 2, Equations (21)–(24)
  (lines 465–516): stationarity condition $\partial f(\mathbf{Q}) / \partial \theta_{m,l} = 0$
  and $\theta^* = 2 \arctan \chi$.
* `arXiv:2011.08473v1`, Appendix A & B, Table III & Equations (36)–(37)
  (lines 809–864): invariants $E_1$–$E_8$, coefficients $a_1$–$a_8$, Laurent polynomial
  `stationaryLaurentPoly`, auxiliary-angle form, and Weierstrass quartic `weierstrassQuarticPoly`.

## Formalization notes

* `arXiv:2011.08473v1`, Appendix B, Equation (37) and line 861 (lines 858–861): Omits
  $\mathrm{Re}(b_3)$ and swaps numerator/denominator in $\tan\gamma_1$ and $\tan\gamma_2$
  (`exists_counterexample_appendixB_auxAngle`).
* `arXiv:2011.08473v1`, Appendix B, line 862: Writes $1 + \tan^2\alpha$ in place of
  $1 + \tan^2(\alpha / 2)$ in $\sin\alpha = \frac{2\tan(\alpha / 2)}{1 + \tan^2(\alpha / 2)}$
  (`sin_pi_div_three_ne_two_tan_half_div_one_add_tan_sq`).
-/

public section

namespace Papers.arxiv_2011_08473

open scoped Matrix ComplexConjugate Topology

private theorem vecMulVec_conjTranspose_ws {K : ℕ} (u v : Fin K → ℂ) :
    (Matrix.vecMulVec u (star v))ᴴ = Matrix.vecMulVec v (star u) := by
  ext i j; simp [Matrix.vecMulVec_apply, mul_comm]

/-! ### Stationarity Laurent Polynomial and Exact Derivative -/

/-- Single-element RIS rational phase objective
$f(\theta) = \frac{a_1 e^{3j\theta} + a_2 e^{2j\theta} + a_3 e^{j\theta} + a_4}
{a_5 e^{3j\theta} + a_6 e^{2j\theta} + a_7 e^{j\theta} + a_8}$. -/
noncomputable def rationalPhaseObj (a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ : ℂ) (θ : ℝ) : ℂ :=
  rationalPhaseNum a₁ a₂ a₃ a₄ (risElementResponse θ) /
    rationalPhaseDen a₅ a₆ a₇ a₈ (risElementResponse θ)
theorem rationalPhaseObj_def (a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ : ℂ) (θ : ℝ) :
    rationalPhaseObj a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ θ =
      rationalPhaseNum a₁ a₂ a₃ a₄ (risElementResponse θ) /
        rationalPhaseDen a₅ a₆ a₇ a₈ (risElementResponse θ) := by rfl

/-- Stationarity Laurent coefficient $b_1 = j (a_1 a_6 - a_2 a_5)$. -/
def coeffB1 (a₁ a₂ a₅ a₆ : ℂ) : ℂ := Complex.I * (a₁ * a₆ - a₂ * a₅)
theorem coeffB1_def (a₁ a₂ a₅ a₆ : ℂ) :
    coeffB1 a₁ a₂ a₅ a₆ = Complex.I * (a₁ * a₆ - a₂ * a₅) := by rfl
/-- Stationarity Laurent coefficient $b_2 = 2 j (a_1 a_7 - a_3 a_5)$. -/
def coeffB2 (a₁ a₃ a₅ a₇ : ℂ) : ℂ := 2 * Complex.I * (a₁ * a₇ - a₃ * a₅)
theorem coeffB2_def (a₁ a₃ a₅ a₇ : ℂ) :
    coeffB2 a₁ a₃ a₅ a₇ = 2 * Complex.I * (a₁ * a₇ - a₃ * a₅) := by rfl
/-- Stationarity Laurent coefficient $b_3 = j (3 a_1 a_8 + a_2 a_7 - a_3 a_6 - 3 a_4 a_5)$. -/
def coeffB3 (a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ : ℂ) : ℂ :=
  Complex.I * (3 * a₁ * a₈ + a₂ * a₇ - a₃ * a₆ - 3 * a₄ * a₅)
theorem coeffB3_def (a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ : ℂ) :
    coeffB3 a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ =
      Complex.I * (3 * a₁ * a₈ + a₂ * a₇ - a₃ * a₆ - 3 * a₄ * a₅) := by rfl
/-- Stationarity Laurent coefficient $b_4 = 2 j (a_2 a_8 - a_4 a_6)$. -/
def coeffB4 (a₂ a₄ a₆ a₈ : ℂ) : ℂ := 2 * Complex.I * (a₂ * a₈ - a₄ * a₆)
theorem coeffB4_def (a₂ a₄ a₆ a₈ : ℂ) :
    coeffB4 a₂ a₄ a₆ a₈ = 2 * Complex.I * (a₂ * a₈ - a₄ * a₆) := by rfl
/-- Stationarity Laurent coefficient $b_5 = j (a_3 a_8 - a_4 a_7)$. -/
def coeffB5 (a₃ a₄ a₇ a₈ : ℂ) : ℂ := Complex.I * (a₃ * a₈ - a₄ * a₇)
theorem coeffB5_def (a₃ a₄ a₇ a₈ : ℂ) :
    coeffB5 a₃ a₄ a₇ a₈ = Complex.I * (a₃ * a₈ - a₄ * a₇) := by rfl

/-- Stationarity trigonometric Laurent polynomial
$b_1 e^{2j\theta} + b_2 e^{j\theta} + b_3 + b_4 e^{-j\theta} + b_5 e^{-2j\theta}$. -/
noncomputable def stationaryLaurentPoly (b₁ b₂ b₃ b₄ b₅ : ℂ) (θ : ℝ) : ℂ :=
  b₁ * risElementResponse (2 * θ) + b₂ * risElementResponse θ + b₃ +
    b₄ * risElementResponse (-θ) + b₅ * risElementResponse (-2 * θ)
theorem stationaryLaurentPoly_def (b₁ b₂ b₃ b₄ b₅ : ℂ) (θ : ℝ) :
    stationaryLaurentPoly b₁ b₂ b₃ b₄ b₅ θ =
      b₁ * risElementResponse (2 * θ) + b₂ * risElementResponse θ + b₃ +
        b₄ * risElementResponse (-θ) + b₅ * risElementResponse (-2 * θ) := by rfl

/-- Derivative of the unit-modulus RIS element response $e^{j\theta}$ with respect to $\theta$. -/
theorem hasDerivAt_risElementResponse (θ : ℝ) :
    HasDerivAt risElementResponse (Complex.I * risElementResponse θ) θ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 θ := Complex.ofRealCLM.hasDerivAt
  have h3 : HasDerivAt risElementResponse
      (Complex.exp (Complex.I * (θ : ℂ)) * (Complex.I * 1)) θ := by
    rw [show risElementResponse = fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ)) from
      funext risElementResponse_def]
    exact (h1.const_mul Complex.I).cexp
  convert h3 using 1; rw [risElementResponse_def]; ring

/-- Derivative of $a_1 e^{3j\theta} + a_2 e^{2j\theta} + a_3 e^{j\theta} + a_4$ in $\theta$. -/
theorem hasDerivAt_rationalPhaseNum (a₁ a₂ a₃ a₄ : ℂ) (θ : ℝ) :
    HasDerivAt (fun t ↦ rationalPhaseNum a₁ a₂ a₃ a₄ (risElementResponse t))
      (Complex.I * risElementResponse θ *
        (3 * a₁ * (risElementResponse θ) ^ 2 + 2 * a₂ * risElementResponse θ + a₃)) θ := by
  simp_rw [rationalPhaseNum_def]
  have hq := hasDerivAt_risElementResponse θ
  have hsum : HasDerivAt (fun t ↦ a₁ * (risElementResponse t) ^ 3 +
        a₂ * (risElementResponse t) ^ 2 + a₃ * risElementResponse t + a₄)
      (a₁ * ((3 : ℕ) * (risElementResponse θ) ^ (3 - 1) * (Complex.I * risElementResponse θ)) +
        a₂ * ((2 : ℕ) * (risElementResponse θ) ^ (2 - 1) * (Complex.I * risElementResponse θ)) +
        a₃ * (Complex.I * risElementResponse θ) + 0) θ :=
    (((hq.pow 3).const_mul a₁).add ((hq.pow 2).const_mul a₂)).add
      (hq.const_mul a₃) |>.add (hasDerivAt_const θ a₄)
  convert hsum using 1; push_cast; ring

/-- Derivative of $a_5 e^{3j\theta} + a_6 e^{2j\theta} + a_7 e^{j\theta} + a_8$ in $\theta$. -/
theorem hasDerivAt_rationalPhaseDen (a₅ a₆ a₇ a₈ : ℂ) (θ : ℝ) :
    HasDerivAt (fun t ↦ rationalPhaseDen a₅ a₆ a₇ a₈ (risElementResponse t))
      (Complex.I * risElementResponse θ *
        (3 * a₅ * (risElementResponse θ) ^ 2 + 2 * a₆ * risElementResponse θ + a₇)) θ := by
  simp_rw [rationalPhaseDen_def, ← rationalPhaseNum_def]
  exact hasDerivAt_rationalPhaseNum a₅ a₆ a₇ a₈ θ

/-- **Exact derivative of the single-element RIS rational phase objective**: when the denominator
is non-zero, $\frac{d}{d\theta} f(\theta) = e^{3j\theta} P_{\mathrm{Laurent}}(\theta) /
D(\theta)^2$. -/
theorem hasDerivAt_rationalPhaseObj (a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ : ℂ) (θ : ℝ)
    (hDen : rationalPhaseDen a₅ a₆ a₇ a₈ (risElementResponse θ) ≠ 0) :
    HasDerivAt (rationalPhaseObj a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈)
      (((risElementResponse θ) ^ 3 *
        stationaryLaurentPoly (coeffB1 a₁ a₂ a₅ a₆) (coeffB2 a₁ a₃ a₅ a₇)
          (coeffB3 a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈) (coeffB4 a₂ a₄ a₆ a₈) (coeffB5 a₃ a₄ a₇ a₈) θ) /
        (rationalPhaseDen a₅ a₆ a₇ a₈ (risElementResponse θ)) ^ 2) θ := by
  rw [show rationalPhaseObj a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ =
      fun t ↦ rationalPhaseNum a₁ a₂ a₃ a₄ (risElementResponse t) /
        rationalPhaseDen a₅ a₆ a₇ a₈ (risElementResponse t) from
    funext (rationalPhaseObj_def _ _ _ _ _ _ _ _)]
  have hDiv := (hasDerivAt_rationalPhaseNum a₁ a₂ a₃ a₄ θ).div
    (hasDerivAt_rationalPhaseDen a₅ a₆ a₇ a₈ θ) hDen
  have hq2 : risElementResponse (2 * θ) = (risElementResponse θ) ^ 2 := by
    rw [risElementResponse_def, risElementResponse_def, sq, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hqm1 : risElementResponse θ * risElementResponse (-θ) = 1 := by
    rw [risElementResponse_def, risElementResponse_def, ← Complex.exp_add]
    rw [show Complex.I * (θ : ℂ) + Complex.I * ((-θ : ℝ) : ℂ) = 0 by push_cast; ring,
      Complex.exp_zero]
  have hqm2 : (risElementResponse θ) ^ 2 * risElementResponse (-2 * θ) = 1 := by
    rw [← hq2, risElementResponse_def, risElementResponse_def, ← Complex.exp_add]
    rw [show Complex.I * ((2 * θ : ℝ) : ℂ) + Complex.I * ((-2 * θ : ℝ) : ℂ) = 0 by push_cast; ring,
      Complex.exp_zero]
  have hNumEq : (risElementResponse θ) ^ 3 *
        stationaryLaurentPoly (coeffB1 a₁ a₂ a₅ a₆) (coeffB2 a₁ a₃ a₅ a₇)
          (coeffB3 a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈) (coeffB4 a₂ a₄ a₆ a₈) (coeffB5 a₃ a₄ a₇ a₈) θ =
      (Complex.I * risElementResponse θ *
          (3 * a₁ * (risElementResponse θ) ^ 2 + 2 * a₂ * risElementResponse θ + a₃)) *
          rationalPhaseDen a₅ a₆ a₇ a₈ (risElementResponse θ) -
        rationalPhaseNum a₁ a₂ a₃ a₄ (risElementResponse θ) *
          (Complex.I * risElementResponse θ *
            (3 * a₅ * (risElementResponse θ) ^ 2 + 2 * a₆ * risElementResponse θ + a₇)) := by
    calc (risElementResponse θ) ^ 3 *
          stationaryLaurentPoly (coeffB1 a₁ a₂ a₅ a₆) (coeffB2 a₁ a₃ a₅ a₇)
            (coeffB3 a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈) (coeffB4 a₂ a₄ a₆ a₈) (coeffB5 a₃ a₄ a₇ a₈) θ
        = coeffB1 a₁ a₂ a₅ a₆ * ((risElementResponse θ) ^ 3 * risElementResponse (2 * θ)) +
          coeffB2 a₁ a₃ a₅ a₇ * (risElementResponse θ) ^ 4 +
          coeffB3 a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ * (risElementResponse θ) ^ 3 +
          coeffB4 a₂ a₄ a₆ a₈ * (risElementResponse θ) ^ 2 *
            (risElementResponse θ * risElementResponse (-θ)) +
          coeffB5 a₃ a₄ a₇ a₈ * risElementResponse θ *
            ((risElementResponse θ) ^ 2 * risElementResponse (-2 * θ)) := by
          rw [stationaryLaurentPoly]; ring
      _ = _ := by
          rw [hq2, hqm1, hqm2]
          simp only [coeffB1, coeffB2, coeffB3, coeffB4, coeffB5,
            rationalPhaseNum_def, rationalPhaseDen_def]; ring
  rw [hNumEq]; exact hDiv

/-- **Stationarity characterization**: when the denominator is non-zero, the derivative of the
rational phase objective at $\theta$ vanishes if and only if `stationaryLaurentPoly` vanishes. -/
theorem deriv_rationalPhaseObj_eq_zero_iff (a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ : ℂ) (θ : ℝ)
    (hDen : rationalPhaseDen a₅ a₆ a₇ a₈ (risElementResponse θ) ≠ 0) :
    deriv (rationalPhaseObj a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈) θ = 0 ↔
      stationaryLaurentPoly (coeffB1 a₁ a₂ a₅ a₆) (coeffB2 a₁ a₃ a₅ a₇)
        (coeffB3 a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈) (coeffB4 a₂ a₄ a₆ a₈) (coeffB5 a₃ a₄ a₇ a₈) θ = 0 := by
  rw [(hasDerivAt_rationalPhaseObj a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ θ hDen).deriv,
    div_eq_zero_iff, or_iff_left (pow_ne_zero 2 hDen), mul_eq_zero,
    or_iff_right (pow_ne_zero 3 (risElementResponse_ne_zero θ))]

/-! ### Euler Expansion, Auxiliary-Angle Discrepancies, and Weierstrass Quartic -/

/-- Euler's formula for the RIS element response: $e^{j\alpha} = \cos\alpha + j \sin\alpha$. -/
theorem risElementResponse_eq_cos_add_sin_mul_I (α : ℝ) :
    risElementResponse α = (Real.cos α : ℂ) + (Real.sin α : ℂ) * Complex.I := by
  rw [risElementResponse_def, mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

@[simp] theorem risElementResponse_re (α : ℝ) : (risElementResponse α).re = Real.cos α := by
  rw [risElementResponse_eq_cos_add_sin_mul_I]; simp [-Complex.ofReal_cos, -Complex.ofReal_sin]

@[simp] theorem risElementResponse_im (α : ℝ) : (risElementResponse α).im = Real.sin α := by
  rw [risElementResponse_eq_cos_add_sin_mul_I]; simp [-Complex.ofReal_cos, -Complex.ofReal_sin]

/-- Trigonometric expansion of the real part of `stationaryLaurentPoly` via Euler's formula. -/
theorem stationaryLaurentPoly_re_eq_trig (b₁ b₂ b₃ b₄ b₅ : ℂ) (θ : ℝ) :
    (stationaryLaurentPoly b₁ b₂ b₃ b₄ b₅ θ).re =
      (b₁ + b₅).re * Real.cos (2 * θ) + (b₅ - b₁).im * Real.sin (2 * θ) +
        (b₂ + b₄).re * Real.cos θ + (b₄ - b₂).im * Real.sin θ + b₃.re := by
  simp only [stationaryLaurentPoly, show (-2 * θ : ℝ) = -(2 * θ) by ring, Complex.add_re,
    Complex.mul_re, risElementResponse_re, risElementResponse_im, Real.cos_neg, Real.sin_neg,
    Complex.sub_im]; ring

/-- When $a_1, \dots, a_8$ are real, $b_3$ is purely imaginary and has zero real part. -/
theorem coeffB3_re_of_real (a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ : ℝ) :
    (coeffB3 (a₁ : ℂ) (a₂ : ℂ) (a₃ : ℂ) (a₄ : ℂ) (a₅ : ℂ) (a₆ : ℂ) (a₇ : ℂ) (a₈ : ℂ)).re = 0 := by
  simp [coeffB3]

private theorem aux_angle_sin_add {u v R α γ : ℝ} (hcos : R * Real.cos γ = v)
    (hsin : R * Real.sin γ = u) :
    u * Real.cos α + v * Real.sin α = R * Real.sin (α + γ) := by
  rw [Real.sin_add, ← hcos, ← hsin]; ring

/-- Auxiliary-angle combination of the two harmonics $2\theta$ and $\theta$ when
$\mathrm{Re}(b_3) = 0$. -/
theorem stationaryLaurentPoly_re_eq_aux_angle {b₁ b₂ b₃ b₄ b₅ : ℂ} (hb₃ : b₃.re = 0)
    (θ γ₁ γ₂ : ℝ)
    (hcos₁ : Real.sqrt ((b₁ + b₅).re ^ 2 + (b₅ - b₁).im ^ 2) * Real.cos γ₁ = (b₅ - b₁).im)
    (hsin₁ : Real.sqrt ((b₁ + b₅).re ^ 2 + (b₅ - b₁).im ^ 2) * Real.sin γ₁ = (b₁ + b₅).re)
    (hcos₂ : Real.sqrt ((b₂ + b₄).re ^ 2 + (b₄ - b₂).im ^ 2) * Real.cos γ₂ = (b₄ - b₂).im)
    (hsin₂ : Real.sqrt ((b₂ + b₄).re ^ 2 + (b₄ - b₂).im ^ 2) * Real.sin γ₂ = (b₂ + b₄).re) :
    (stationaryLaurentPoly b₁ b₂ b₃ b₄ b₅ θ).re =
      Real.sqrt ((b₁ + b₅).re ^ 2 + (b₅ - b₁).im ^ 2) * Real.sin (2 * θ + γ₁) +
        Real.sqrt ((b₂ + b₄).re ^ 2 + (b₄ - b₂).im ^ 2) * Real.sin (θ + γ₂) := by
  rw [stationaryLaurentPoly_re_eq_trig, hb₃, add_zero,
    ← aux_angle_sin_add hcos₁ hsin₁, ← aux_angle_sin_add hcos₂ hsin₂]; ring

/-- Concrete non-degenerate $K = 2, N = 2, N_a = 1, M = 2, L = 2$ RIS counterexample at element
$(0, 0)$ whose single-element inverse-Gram trace is uniquely minimized on $(-\pi, \pi]$ at
$\theta^\star = \frac{\pi}{4}$ with zero derivative and vanishing `stationaryLaurentPoly`, while
$\mathrm{Re}(b_3) = -\frac{7}{162} \neq 0$, the unshifted harmonic sum equals $\frac{7}{162}
\neq 0$, and for every choice of angles $\gamma_1, \gamma_2$ satisfying the printed tangent ratios,
the printed auxiliary-angle sum is non-zero. -/
theorem exists_counterexample_appendixB_auxAngle :
    ∃ (p : Fin 2 → ℝ) (H_RU : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ)
      (θ₀ : Fin 2 × Fin 2 → ℝ) (H_BR : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 1) ℂ),
      let ml₀ : Fin 2 × Fin 2 := (0, 0)
      let A₀ := risElemResidualMatrix p H_RU (phaseShiftMatrix θ₀) H_BR ml₀
      let B₀ := risElemRankOneMatrix p H_RU H_BR ml₀
      let D₀ := elemConstMatrix A₀ B₀; let C₀ := elemCrossMatrix A₀ B₀
      let E₁ := traceInvE1 D₀⁻¹; let E₂ := traceInvE2 D₀⁻¹ C₀
      let E₃ := traceInvE3 D₀⁻¹ C₀; let E₄ := traceInvE4 D₀⁻¹ C₀
      let E₅ := traceInvE5 D₀⁻¹ C₀; let E₆ := traceInvE6 D₀⁻¹ C₀
      let E₇ := traceInvE7 D₀⁻¹ C₀; let E₈ := traceInvE8 D₀⁻¹ C₀
      let a₁ := coeffA1 E₁ E₄ E₈; let a₂ := coeffA2 E₁ E₂ E₃ E₄ E₅ E₇ E₈
      let a₃ := coeffA3Exact E₁ E₂ E₃ E₄ E₅ E₆ E₇ E₈; let a₄ := coeffA4 E₁ E₂ E₃
      let a₅ := coeffA5 E₈; let a₆ := coeffA6 E₃ E₇ E₈
      let a₇ := coeffA7 E₃ E₇ E₈; let a₈ := coeffA8 E₃
      let b₁ := coeffB1 a₁ a₂ a₅ a₆; let b₂ := coeffB2 a₁ a₃ a₅ a₇
      let b₃ := coeffB3 a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈
      let b₄ := coeffB4 a₂ a₄ a₆ a₈; let b₅ := coeffB5 a₃ a₄ a₇ a₈
      let θ_star : ℝ := Real.pi / 4
      (∀ k : Fin 2, 0 < p k) ∧ IsUnit D₀ ∧
      (∀ θ : ℝ, IsUnit (D₀ + star (risElementResponse θ) • C₀ + risElementResponse θ • C₀ᴴ) ∧
        rationalPhaseDen a₅ a₆ a₇ a₈ (risElementResponse θ) ≠ 0) ∧
      (0 < θ_star ∧ θ_star < 2 * Real.pi) ∧
      (∀ θ : ℝ, -Real.pi < θ → θ ≤ Real.pi → θ ≠ θ_star →
        (rationalPhaseObj a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ θ_star).re <
          (rationalPhaseObj a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ θ).re) ∧
      deriv (rationalPhaseObj a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈) θ_star = 0 ∧
      stationaryLaurentPoly b₁ b₂ b₃ b₄ b₅ θ_star = 0 ∧
      b₃.re = -7 / 162 ∧
      (b₁ + b₅).re = -11 / 162 ∧ (b₅ - b₁).im = 7 / 162 ∧
      (b₂ + b₄).re = -2 / 27 ∧ (b₄ - b₂).im = 2 / 27 ∧
      (b₁ + b₅).re * Real.cos (2 * θ_star) + (b₅ - b₁).im * Real.sin (2 * θ_star) +
        (b₂ + b₄).re * Real.cos θ_star + (b₄ - b₂).im * Real.sin θ_star = 7 / 162 ∧
      (∀ γ₁ γ₂ : ℝ,
        Real.tan γ₁ = (b₅ - b₁).im / (b₁ + b₅).re →
        Real.tan γ₂ = (b₄ - b₂).im / (b₂ + b₄).re →
        Real.sqrt ((b₁ + b₅).re ^ 2 + (b₅ - b₁).im ^ 2) * Real.sin (2 * θ_star + γ₁) +
          Real.sqrt ((b₂ + b₄).re ^ 2 + (b₄ - b₂).im ^ 2) * Real.sin (θ_star + γ₂) ≠ 0) := by
  let p : Fin 2 → ℝ := fun _ ↦ 1
  let H_RU : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ := Matrix.of (fun ml k ↦
    if ml = (0, 0) ∧ k = 0 then 1 else if ml = (0, 1) ∧ k = 0 then 2
    else if ml = (1, 0) ∧ k = 1 then 2 else 0)
  let θ₀ : Fin 2 × Fin 2 → ℝ := fun _ ↦ 0
  let H_BR : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 1) ℂ := Matrix.of (fun ml na ↦
    if ml = (0, 0) ∧ na = (0, 0) then 1 - Complex.I else if ml = (0, 1) ∧ na = (0, 0) then 1
    else if ml = (1, 0) ∧ na = (1, 0) then 1 else 0)
  refine ⟨p, H_RU, θ₀, H_BR, ?_⟩; dsimp only
  set A₀ := risElemResidualMatrix p H_RU (phaseShiftMatrix θ₀) H_BR (0, 0)
  set B₀ := risElemRankOneMatrix p H_RU H_BR (0, 0)
  set D₀ := elemConstMatrix A₀ B₀; set C₀ := elemCrossMatrix A₀ B₀
  let u₀ : Fin 2 → ℂ := fun i ↦ if i = 0 then 2 + 2 * Complex.I else 0
  let v₀ : Fin 2 → ℂ := fun i ↦ if i = 0 then 1 else 0
  have hDiagInv : ∀ (x y : ℂ), x * y = 1 →
      Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then x else 4) *
        Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then y else 4⁻¹) = 1 ∧
      Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then y else 4⁻¹) *
        Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then x else 4) = 1 := by
    intro x y hxy; constructor <;>
    · ext i j; fin_cases i <;> fin_cases j
      · simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
        first | exact hxy | (rw [mul_comm]; exact hxy)
      · simp
      · simp
      · norm_num
  have hD₀ : D₀ = Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (6 : ℂ) else 4) := by
    ext i j
    rw [show D₀ = elemConstMatrix A₀ B₀ from rfl, elemConstMatrix_def]
    simp only [A₀, B₀, risElemResidualMatrix_def, risElemRankOneMatrix_def,
      scaledRISUserChannel_def, eraseDiagElem_def, invSqrtPowerDiag_def, phaseShiftMatrix_def,
      H_RU, H_BR, θ₀, p, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.vecMulVec_apply, Fintype.sum_prod_type]
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two, Complex.ext_iff] <;> norm_num
  have hC₀ : C₀ = Matrix.vecMulVec u₀ (star v₀) := by
    ext i j
    rw [show C₀ = elemCrossMatrix A₀ B₀ from rfl, elemCrossMatrix_def]
    simp only [A₀, B₀, risElemResidualMatrix_def, risElemRankOneMatrix_def,
      scaledRISUserChannel_def, eraseDiagElem_def, invSqrtPowerDiag_def, phaseShiftMatrix_def,
      H_RU, H_BR, θ₀, p, u₀, v₀, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.vecMulVec_apply, Fintype.sum_prod_type]
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two, Complex.ext_iff]
  have hD₀_inv : D₀⁻¹ = Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (6⁻¹ : ℂ) else 4⁻¹) := by
    rw [hD₀]; exact Matrix.inv_eq_right_inv (hDiagInv 6 6⁻¹ (by norm_num)).1
  have hD₀_unit : IsUnit D₀ := by
    rw [hD₀]
    exact ⟨⟨_, _, (hDiagInv 6 6⁻¹ (by norm_num)).1, (hDiagInv 6 6⁻¹ (by norm_num)).2⟩, rfl⟩
  set E₁ := traceInvE1 D₀⁻¹; set E₂ := traceInvE2 D₀⁻¹ C₀
  set E₃ := traceInvE3 D₀⁻¹ C₀; set E₄ := traceInvE4 D₀⁻¹ C₀
  set E₅ := traceInvE5 D₀⁻¹ C₀; set E₆ := traceInvE6 D₀⁻¹ C₀
  set E₇ := traceInvE7 D₀⁻¹ C₀; set E₈ := traceInvE8 D₀⁻¹ C₀
  have hE₁ : E₁ = 5 / 12 := by
    rw [show E₁ = traceInvE1 D₀⁻¹ from rfl, traceInvE1_def, hD₀_inv]
    simp [Matrix.trace, Fin.sum_univ_two]; norm_num
  have hE₂ : E₂ = (1 + Complex.I) / 18 := by
    rw [show E₂ = traceInvE2 D₀⁻¹ C₀ from rfl, traceInvE2_def, hD₀_inv, hC₀]
    simp [u₀, v₀, sq, Matrix.trace, Matrix.mul_apply, Matrix.vecMulVec_apply, Complex.ext_iff]
    norm_num
  have hE₃ : E₃ = (1 + Complex.I) / 3 := by
    rw [show E₃ = traceInvE3 D₀⁻¹ C₀ from rfl, traceInvE3_def, hD₀_inv, hC₀]
    simp [u₀, v₀, Matrix.trace, Matrix.mul_apply, Matrix.vecMulVec_apply, Complex.ext_iff]
    norm_num
  have hE₄ : E₄ = (1 - Complex.I) / 18 := by
    rw [show E₄ = traceInvE4 D₀⁻¹ C₀ from rfl, traceInvE4_def, hD₀_inv, hC₀]
    simp [u₀, v₀, sq, Matrix.trace, Matrix.mul_apply, Matrix.vecMulVec_apply, Complex.ext_iff]
    norm_num
  have hE₅ : E₅ = 2 / 27 := by
    rw [show E₅ = traceInvE5 D₀⁻¹ C₀ from rfl, traceInvE5_def, hD₀_inv, hC₀]
    simp [u₀, v₀, sq, Matrix.trace, Matrix.mul_apply, Matrix.vecMulVec_apply, Complex.ext_iff]
    norm_num
  have hE₆ : E₆ = (1 + Complex.I) / 81 := by
    rw [show E₆ = traceInvE6 D₀⁻¹ C₀ from rfl, traceInvE6_def, hD₀_inv, hC₀]
    simp [u₀, v₀, sq, Matrix.trace, Matrix.mul_apply, Matrix.vecMulVec_apply, Complex.ext_iff]
    norm_num
  have hE₇ : E₇ = 2 / 9 := by
    rw [show E₇ = traceInvE7 D₀⁻¹ C₀ from rfl, traceInvE7_def, hD₀_inv, hC₀]
    simp [u₀, v₀, Matrix.trace, Matrix.mul_apply, Matrix.vecMulVec_apply, Complex.ext_iff]
    norm_num
  have hE₈ : E₈ = (1 - Complex.I) / 3 := by
    rw [show E₈ = traceInvE8 D₀⁻¹ C₀ from rfl, traceInvE8_def, hD₀_inv, hC₀]
    simp [u₀, v₀, Matrix.trace, Matrix.mul_apply, Matrix.vecMulVec_apply, Complex.ext_iff]
    norm_num
  set a₁ := coeffA1 E₁ E₄ E₈; set a₂ := coeffA2 E₁ E₂ E₃ E₄ E₅ E₇ E₈
  set a₃ := coeffA3Exact E₁ E₂ E₃ E₄ E₅ E₆ E₇ E₈; set a₄ := coeffA4 E₁ E₂ E₃
  set a₅ := coeffA5 E₈; set a₆ := coeffA6 E₃ E₇ E₈
  set a₇ := coeffA7 E₃ E₇ E₈; set a₈ := coeffA8 E₃
  have ha₁ : a₁ = (1 - Complex.I) / 12 := by
    rw [show a₁ = coeffA1 E₁ E₄ E₈ from rfl, coeffA1_def, hE₁, hE₄, hE₈]
    apply Complex.ext <;> simp <;> norm_num
  have ha₂ : a₂ = 17 / 36 := by
    rw [show a₂ = coeffA2 E₁ E₂ E₃ E₄ E₅ E₇ E₈ from rfl, coeffA2_def,
      hE₁, hE₂, hE₃, hE₄, hE₅, hE₇, hE₈]
    apply Complex.ext <;> simp <;> norm_num
  have ha₃ : a₃ = 2 * (1 + Complex.I) / 9 := by
    rw [show a₃ = coeffA3Exact E₁ E₂ E₃ E₄ E₅ E₆ E₇ E₈ from rfl, coeffA3Exact_def,
      coeffA3Paper_def, hE₁, hE₂, hE₃, hE₄, hE₅, hE₆, hE₇, hE₈]
    apply Complex.ext <;> simp [sq] <;> norm_num
  have ha₄ : a₄ = Complex.I / 18 := by
    rw [show a₄ = coeffA4 E₁ E₂ E₃ from rfl, coeffA4_def, hE₁, hE₂, hE₃]
    apply Complex.ext
    · simp [sq]
    · simp [sq]; norm_num
  have ha₅ : a₅ = (1 - Complex.I) / 3 := by
    rw [show a₅ = coeffA5 E₈ from rfl, coeffA5_def, hE₈]
  have ha₆ : a₆ = 11 / 9 := by
    rw [show a₆ = coeffA6 E₃ E₇ E₈ from rfl, coeffA6_def, hE₃, hE₇, hE₈]
    apply Complex.ext <;> simp <;> norm_num
  have ha₇ : a₇ = 2 * (1 + Complex.I) / 3 := by
    rw [show a₇ = coeffA7 E₃ E₇ E₈ from rfl, coeffA7_def, hE₃, hE₇, hE₈]
    apply Complex.ext <;> simp [sq] <;> norm_num
  have ha₈ : a₈ = 2 * Complex.I / 9 := by
    rw [show a₈ = coeffA8 E₃ from rfl, coeffA8_def, hE₃]
    apply Complex.ext
    · simp [sq]
    · simp [sq]; norm_num
  set b₁ := coeffB1 a₁ a₂ a₅ a₆; set b₂ := coeffB2 a₁ a₃ a₅ a₇
  set b₃ := coeffB3 a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈
  set b₄ := coeffB4 a₂ a₄ a₆ a₈; set b₅ := coeffB5 a₃ a₄ a₇ a₈
  have hb₁ : b₁ = (-1 - Complex.I) / 18 := by
    simp only [b₁, coeffB1, ha₁, ha₂, ha₅, ha₆, Complex.ext_iff]; simp; norm_num
  have hb₂ : b₂ = -2 * Complex.I / 27 := by
    simp only [b₂, coeffB2, ha₁, ha₃, ha₅, ha₇, Complex.ext_iff]; simp; norm_num
  have hb₃ : b₃ = (-7 + 7 * Complex.I) / 162 := by
    simp only [b₃, coeffB3, ha₁, ha₂, ha₃, ha₄, ha₅, ha₆, ha₇, ha₈, Complex.ext_iff]
    simp; norm_num
  have hb₄ : b₄ = -2 / 27 := by
    simp only [b₄, coeffB4, ha₂, ha₄, ha₆, ha₈, Complex.ext_iff]; simp; norm_num
  have hb₅ : b₅ = (-1 - Complex.I) / 81 := by
    simp only [b₅, coeffB5, ha₃, ha₄, ha₇, ha₈, Complex.ext_iff]; simp; norm_num
  let d : ℝ → ℝ := fun θ ↦ 6 + 4 * (Real.cos θ + Real.sin θ)
  have hDiagPos : ∀ θ : ℝ, 0 < d θ := fun θ ↦ by
    have hsq : (Real.cos θ + Real.sin θ) ^ 2 ≤ 2 := by
      nlinarith [sq_nonneg (Real.cos θ - Real.sin θ), Real.cos_sq_add_sin_sq θ]
    dsimp [d]; nlinarith
  have hM_eq : ∀ θ : ℝ, D₀ + star (risElementResponse θ) • C₀ + risElementResponse θ • C₀ᴴ =
      Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then ((d θ : ℝ) : ℂ) else 4) := by
    intro θ; ext i j; rw [hD₀, hC₀, risElementResponse_eq_cos_add_sin_mul_I]
    fin_cases i <;> fin_cases j <;> simp [d, u₀, v₀, Matrix.vecMulVec_apply, Complex.ext_iff,
      -Complex.ofReal_cos, -Complex.ofReal_sin]
    constructor <;> ring
  have hAllθ : ∀ θ : ℝ,
      IsUnit (D₀ + star (risElementResponse θ) • C₀ + risElementResponse θ • C₀ᴴ) ∧
      rationalPhaseDen a₅ a₆ a₇ a₈ (risElementResponse θ) ≠ 0 ∧
      (rationalPhaseObj a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ θ).re = (d θ)⁻¹ + 4⁻¹ := by
    intro θ
    have hdθ_pos : 0 < d θ := hDiagPos θ
    have hdθ_pair := hDiagInv ((d θ : ℝ) : ℂ) (((d θ)⁻¹ : ℝ) : ℂ)
      (by rw [Complex.ofReal_inv]; exact mul_inv_cancel₀ (by exact_mod_cast hdθ_pos.ne'))
    have hInvM : (D₀ + star (risElementResponse θ) • C₀ + risElementResponse θ • C₀ᴴ)⁻¹ =
        Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (((d θ)⁻¹ : ℝ) : ℂ) else 4⁻¹) := by
      rw [hM_eq θ]; exact Matrix.inv_eq_right_inv hdθ_pair.1
    have hUnitM : IsUnit (D₀ + star (risElementResponse θ) • C₀ + risElementResponse θ • C₀ᴴ) := by
      rw [hM_eq θ]; exact ⟨⟨_, _, hdθ_pair.1, hdθ_pair.2⟩, rfl⟩
    have hd1 : 1 + star (risElementResponse θ) * traceInvE3 D₀⁻¹ (Matrix.vecMulVec u₀ (star v₀)) ≠
        0 := by
      rw [← hC₀]; change 1 + star (risElementResponse θ) * E₃ ≠ 0; intro h0
      have hre := congrArg Complex.re h0
      rw [hE₃, risElementResponse_eq_cos_add_sin_mul_I] at hre
      simp [-Complex.ofReal_cos, -Complex.ofReal_sin] at hre; dsimp [d] at hdθ_pos; linarith
    have hM₁_unit := shermanMorrison_step1_isUnit hD₀_unit (risElementResponse θ) u₀ v₀ hd1
    have hd2 : 1 + risElementResponse θ *
        ((D₀ + star (risElementResponse θ) • Matrix.vecMulVec u₀ (star v₀))⁻¹ *
          (Matrix.vecMulVec u₀ (star v₀))ᴴ).trace ≠ 0 := by
      have hEqM : D₀ + star (risElementResponse θ) • Matrix.vecMulVec u₀ (star v₀) +
          risElementResponse θ • Matrix.vecMulVec v₀ (star u₀) =
          D₀ + star (risElementResponse θ) • C₀ + risElementResponse θ • C₀ᴴ := by
        rw [hC₀, vecMulVec_conjTranspose_ws]
      have hUnitM' : IsUnit (D₀ + star (risElementResponse θ) • Matrix.vecMulVec u₀ (star v₀) +
          risElementResponse θ • Matrix.vecMulVec v₀ (star u₀)) := by rwa [hEqM]
      rw [isUnit_add_smul_vecMulVec_iff hM₁_unit] at hUnitM'
      rwa [vecMulVec_conjTranspose_ws]
    have hSM := shermanMorrison_step2_trace_eq_rationalPhase hD₀_unit
      (risElementResponse_mul_star θ) u₀ v₀ hd1 hd2
    dsimp only at hSM; simp only [← hC₀] at hSM
    have hTrRe : ((D₀ + star (risElementResponse θ) • C₀ +
        risElementResponse θ • C₀ᴴ)⁻¹).trace.re = (d θ)⁻¹ + 4⁻¹ := by
      rw [hInvM, Matrix.trace, Fin.sum_univ_two]; simp
    have hObjEq : rationalPhaseObj a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ θ =
        ((D₀ + star (risElementResponse θ) • C₀ + risElementResponse θ • C₀ᴴ)⁻¹).trace := by
      rw [rationalPhaseObj]; exact hSM.symm
    refine ⟨hUnitM, fun h0 ↦ ?_, by rw [hObjEq, hTrRe]⟩
    have hObj0 : rationalPhaseObj a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ θ = 0 := by
      rw [rationalPhaseObj, h0, div_zero]
    rw [hObjEq] at hObj0
    have hre0 := congrArg Complex.re hObj0
    rw [hTrRe, Complex.zero_re] at hre0; linarith [show 0 < (d θ)⁻¹ + 4⁻¹ by positivity]
  set θ_star : ℝ := Real.pi / 4
  have hLaurent0 : stationaryLaurentPoly b₁ b₂ b₃ b₄ b₅ θ_star = 0 := by
    have h2 : (2 * θ_star : ℝ) = Real.pi / 2 := by dsimp [θ_star]; ring
    have hm2 : (-2 * θ_star : ℝ) = -(Real.pi / 2) := by dsimp [θ_star]; ring
    have hm1 : (-θ_star : ℝ) = -(Real.pi / 4) := by rfl
    apply Complex.ext
    · rw [stationaryLaurentPoly, h2, hm2, hm1, hb₁, hb₂, hb₃, hb₄, hb₅]
      simp only [Complex.add_re, Complex.mul_re, risElementResponse_re, risElementResponse_im,
        Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
      rw [show θ_star = Real.pi / 4 from rfl, Real.cos_pi_div_four, Real.sin_pi_div_four]
      simp; ring
    · rw [stationaryLaurentPoly, h2, hm2, hm1, hb₁, hb₂, hb₃, hb₄, hb₅]
      simp only [Complex.add_im, Complex.mul_im, risElementResponse_re, risElementResponse_im,
        Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
      rw [show θ_star = Real.pi / 4 from rfl, Real.cos_pi_div_four, Real.sin_pi_div_four]
      simp; ring
  have hDeriv0 := (deriv_rationalPhaseObj_eq_zero_iff a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ θ_star
    (hAllθ θ_star).2.1).mpr hLaurent0
  have hu₁ : (b₁ + b₅).re = -11 / 162 := by rw [hb₁, hb₅]; simp; norm_num
  have hv₁ : (b₅ - b₁).im = 7 / 162 := by rw [hb₁, hb₅]; simp; norm_num
  have hu₂ : (b₂ + b₄).re = -2 / 27 := by rw [hb₂, hb₄]; simp
  have hv₂ : (b₄ - b₂).im = 2 / 27 := by rw [hb₂, hb₄]; simp; norm_num
  refine ⟨fun _ ↦ by norm_num [p], hD₀_unit, fun θ ↦ ⟨(hAllθ θ).1, (hAllθ θ).2.1⟩,
    ⟨by positivity, by change Real.pi / 4 < 2 * Real.pi; linarith [Real.pi_pos]⟩,
    ?_, hDeriv0, hLaurent0, by rw [hb₃]; simp, hu₁, hv₁, hu₂, hv₂, ?_, ?_⟩
  · intro θ hgt hle hne; rw [(hAllθ θ_star).2.2, (hAllθ θ).2.2]
    have hcs : ∀ t : ℝ, Real.cos t + Real.sin t = Real.sqrt 2 * Real.cos (t - Real.pi / 4) := by
      intro t; rw [Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
      linear_combination -(Real.cos t + Real.sin t) * (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)) / 2
    have hcos_lt : Real.cos (θ - Real.pi / 4) < 1 :=
      lt_of_le_of_ne (Real.cos_le_one _) (fun hEq ↦ hne (by
        have hsub := (Real.cos_eq_one_iff_of_lt_of_lt
          (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).mp hEq
        change θ = Real.pi / 4; linarith))
    have hStrict : d θ < d θ_star := by
      dsimp [d]; rw [hcs θ, hcs θ_star, show θ_star - Real.pi / 4 = 0 by dsimp [θ_star]; ring,
        Real.cos_zero]
      nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
    linarith [inv_strictAnti₀ (hDiagPos θ) hStrict]
  · rw [hu₁, hv₁, hu₂, hv₂, show (2 * θ_star : ℝ) = Real.pi / 2 by dsimp [θ_star]; ring,
      Real.cos_pi_div_two, Real.sin_pi_div_two, show θ_star = Real.pi / 4 from rfl,
      Real.cos_pi_div_four, Real.sin_pi_div_four]; ring
  · intro γ₁ γ₂ htan₁ htan₂
    rw [hu₁, hv₁] at htan₁ ⊢; rw [hu₂, hv₂] at htan₂ ⊢
    have htan₁' : Real.tan γ₁ = -7 / 11 := by rw [htan₁]; norm_num
    have htan₂' : Real.tan γ₂ = -1 := by rw [htan₂]; norm_num
    have hcos₁_ne : Real.cos γ₁ ≠ 0 := fun h0 ↦ by
      rw [Real.tan_eq_sin_div_cos, h0, div_zero] at htan₁'; norm_num at htan₁'
    have hcos₂_ne : Real.cos γ₂ ≠ 0 := fun h0 ↦ by
      rw [Real.tan_eq_sin_div_cos, h0, div_zero] at htan₂'; norm_num at htan₂'
    have hsin₁ : Real.sin γ₁ = (-7 / 11) * Real.cos γ₁ :=
      (div_eq_iff hcos₁_ne).mp (Real.tan_eq_sin_div_cos γ₁ ▸ htan₁')
    have hsin₂ : Real.sin γ₂ = -Real.cos γ₂ := by
      have h := (div_eq_iff hcos₂_ne).mp (Real.tan_eq_sin_div_cos γ₂ ▸ htan₂'); linarith
    have hsin_term₂ : Real.sin (θ_star + γ₂) = 0 := by
      rw [show θ_star = Real.pi / 4 from rfl, Real.sin_add, Real.sin_pi_div_four,
        Real.cos_pi_div_four, hsin₂]; ring
    rw [show (2 * θ_star + γ₁ : ℝ) = γ₁ + Real.pi / 2 by dsimp [θ_star]; ring,
      Real.sin_add_pi_div_two, hsin_term₂, mul_zero, add_zero]
    have hpyth₁ := Real.cos_sq_add_sin_sq γ₁; rw [hsin₁] at hpyth₁
    intro hZero
    have hSq0 : (Real.sqrt ((-11 / 162 : ℝ) ^ 2 + (7 / 162 : ℝ) ^ 2) * Real.cos γ₁) ^ 2 = 0 := by
      rw [hZero, sq_eq_zero_iff]
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hSq0; nlinarith

/-- Weierstrass tangent half-angle inversion: for $\theta \in (-\pi, \pi)$ and
$\chi = \tan(\theta / 2)$, $\theta = 2 \arctan\chi$. -/
theorem theta_eq_two_arctan_tan_half {θ : ℝ} (h₁ : -Real.pi < θ) (h₂ : θ < Real.pi) :
    θ = 2 * Real.arctan (Real.tan (θ / 2)) := by
  rw [Real.arctan_tan (by linarith) (by linarith)]; ring

/-- Universal Weierstrass sine identity: whenever $\cos(\theta / 2) \neq 0$ and
$\chi = \tan(\theta / 2)$, $\sin\theta = \frac{2\chi}{1 + \chi^2}$. -/
theorem sin_eq_two_tan_half_div {θ : ℝ} (hcos : Real.cos (θ / 2) ≠ 0) :
    Real.sin θ = 2 * Real.tan (θ / 2) / (1 + (Real.tan (θ / 2)) ^ 2) := by
  have hpyth := Real.cos_sq_add_sin_sq (θ / 2)
  conv_lhs => rw [show θ = 2 * (θ / 2) by ring, Real.sin_two_mul]
  rw [Real.tan_eq_sin_div_cos,
    show 1 + (Real.sin (θ / 2) / Real.cos (θ / 2)) ^ 2 = 1 / (Real.cos (θ / 2)) ^ 2 by
      field_simp [hcos]; linarith]
  field_simp [hcos]

/-- Counterexample at $\alpha = \frac{\pi}{3}$ refuting the printed denominator
$1 + \tan^2\alpha$ in $\sin\alpha = \frac{2\tan(\alpha / 2)}{1 + \tan^2\alpha}$. -/
theorem sin_pi_div_three_ne_two_tan_half_div_one_add_tan_sq :
    Real.sin (Real.pi / 3) ≠
      2 * Real.tan (Real.pi / 6) / (1 + (Real.tan (Real.pi / 3)) ^ 2) := by
  have hhalf : (Real.pi / 6 : ℝ) = (Real.pi / 3) / 2 := by ring
  rw [hhalf, sin_eq_two_tan_half_div (by rw [← hhalf, Real.cos_pi_div_six]; positivity),
    ← hhalf, Real.tan_pi_div_six, Real.tan_pi_div_three]
  intro hEq
  have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  field_simp [hrt3_pos.ne'] at hEq; nlinarith

/-- Universal Weierstrass cosine identity: whenever $\cos(\theta / 2) \neq 0$ and
$\chi = \tan(\theta / 2)$, $\cos\theta = \frac{1 - \chi^2}{1 + \chi^2}$. -/
theorem cos_eq_one_sub_tan_half_sq_div {θ : ℝ} (hcos : Real.cos (θ / 2) ≠ 0) :
    Real.cos θ = (1 - (Real.tan (θ / 2)) ^ 2) / (1 + (Real.tan (θ / 2)) ^ 2) := by
  have hpyth := Real.cos_sq_add_sin_sq (θ / 2)
  conv_lhs => rw [show θ = 2 * (θ / 2) by ring, Real.cos_two_mul']
  rw [Real.tan_eq_sin_div_cos,
    show 1 + (Real.sin (θ / 2) / Real.cos (θ / 2)) ^ 2 = 1 / (Real.cos (θ / 2)) ^ 2 by
      field_simp [hcos]; linarith]
  field_simp [hcos]

/-- Degree-4 Weierstrass polynomial in $\chi = \tan(\theta / 2)$ obtained by clearing the
denominator $(1 + \chi^2)^2$ from the real stationarity equation. -/
def weierstrassQuarticPoly (b₁ b₂ b₃ b₄ b₅ : ℂ) (χ : ℝ) : ℝ :=
  ((b₁ + b₅).re - (b₂ + b₄).re + b₃.re) * χ ^ 4 +
    (-4 * (b₅ - b₁).im + 2 * (b₄ - b₂).im) * χ ^ 3 +
    (-6 * (b₁ + b₅).re + 2 * b₃.re) * χ ^ 2 +
    (4 * (b₅ - b₁).im + 2 * (b₄ - b₂).im) * χ +
    ((b₁ + b₅).re + (b₂ + b₄).re + b₃.re)
theorem weierstrassQuarticPoly_def (b₁ b₂ b₃ b₄ b₅ : ℂ) (χ : ℝ) :
    weierstrassQuarticPoly b₁ b₂ b₃ b₄ b₅ χ =
      ((b₁ + b₅).re - (b₂ + b₄).re + b₃.re) * χ ^ 4 +
        (-4 * (b₅ - b₁).im + 2 * (b₄ - b₂).im) * χ ^ 3 +
        (-6 * (b₁ + b₅).re + 2 * b₃.re) * χ ^ 2 +
        (4 * (b₅ - b₁).im + 2 * (b₄ - b₂).im) * χ +
        ((b₁ + b₅).re + (b₂ + b₄).re + b₃.re) := by rfl

/-- Under the Weierstrass tangent half-angle substitution $\chi = \tan(\theta / 2)$ (with
$\cos(\theta / 2) \neq 0$), multiplying the real part of `stationaryLaurentPoly` by
$(1 + \chi^2)^2$ yields `weierstrassQuarticPoly`. -/
theorem stationaryLaurentPoly_re_eq_weierstrassQuarticPoly
    (b₁ b₂ b₃ b₄ b₅ : ℂ) {θ : ℝ} (hcos : Real.cos (θ / 2) ≠ 0) :
    (1 + (Real.tan (θ / 2)) ^ 2) ^ 2 * (stationaryLaurentPoly b₁ b₂ b₃ b₄ b₅ θ).re =
      weierstrassQuarticPoly b₁ b₂ b₃ b₄ b₅ (Real.tan (θ / 2)) := by
  rw [stationaryLaurentPoly_re_eq_trig, Real.cos_two_mul', Real.sin_two_mul,
    sin_eq_two_tan_half_div hcos, cos_eq_one_sub_tan_half_sq_div hcos, weierstrassQuarticPoly]
  have hpos : 0 < 1 + (Real.tan (θ / 2)) ^ 2 := by positivity
  field_simp [hpos.ne']; ring

/-- Equivalence between the real trigonometric stationarity condition and the quartic polynomial
equation `weierstrassQuarticPoly b₁ b₂ b₃ b₄ b₅ (Real.tan (θ / 2)) = 0`. -/
theorem stationaryLaurentPoly_re_eq_zero_iff_weierstrassQuarticPoly
    (b₁ b₂ b₃ b₄ b₅ : ℂ) {θ : ℝ} (hcos : Real.cos (θ / 2) ≠ 0) :
    (stationaryLaurentPoly b₁ b₂ b₃ b₄ b₅ θ).re = 0 ↔
      weierstrassQuarticPoly b₁ b₂ b₃ b₄ b₅ (Real.tan (θ / 2)) = 0 := by
  have hpos : 0 < (1 + (Real.tan (θ / 2)) ^ 2) ^ 2 := by positivity
  rw [← stationaryLaurentPoly_re_eq_weierstrassQuarticPoly b₁ b₂ b₃ b₄ b₅ hcos,
    mul_eq_zero, or_iff_right hpos.ne']

/-- If the rational phase objective has zero derivative at $\theta$ (where the denominator and
$\cos(\theta / 2)$ are non-zero), then $\chi = \tan(\theta / 2)$ is a root of
`weierstrassQuarticPoly`. -/
theorem weierstrassQuarticPoly_eq_zero_of_deriv_eq_zero
    (a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ : ℂ) {θ : ℝ}
    (hDen : rationalPhaseDen a₅ a₆ a₇ a₈ (risElementResponse θ) ≠ 0)
    (hcos : Real.cos (θ / 2) ≠ 0)
    (hderiv : deriv (rationalPhaseObj a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈) θ = 0) :
    weierstrassQuarticPoly (coeffB1 a₁ a₂ a₅ a₆) (coeffB2 a₁ a₃ a₅ a₇)
      (coeffB3 a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈) (coeffB4 a₂ a₄ a₆ a₈) (coeffB5 a₃ a₄ a₇ a₈)
      (Real.tan (θ / 2)) = 0 := by
  have hLaurent := (deriv_rationalPhaseObj_eq_zero_iff a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ θ hDen).mp hderiv
  exact (stationaryLaurentPoly_re_eq_zero_iff_weierstrassQuarticPoly _ _ _ _ _ hcos).mp
    (by rw [hLaurent, Complex.zero_re])

/-- The trace of the inverse of a Hermitian complex matrix has zero imaginary part. -/
theorem im_trace_inv_hermitian_eq_zero {K : ℕ} {M : Matrix (Fin K) (Fin K) ℂ} (hM : Mᴴ = M) :
    (M⁻¹).trace.im = 0 := by
  have hInvH : (M⁻¹)ᴴ = M⁻¹ := by rw [Matrix.conjTranspose_nonsing_inv, hM]
  simp only [Matrix.trace, Matrix.diag_apply, Complex.im_sum]
  refine Finset.sum_eq_zero (fun i _ ↦ ?_)
  have hii : star ((M⁻¹) i i) = (M⁻¹) i i := by
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hInvH i) i
  have him := congrArg Complex.im hii
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

private theorem im_deriv_rationalPhaseObj_eq_zero
    {K : ℕ} {D C : Matrix (Fin K) (Fin K) ℂ} (hD : Dᴴ = D)
    (a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ : ℂ) {θ : ℝ}
    (hObj : ∀ᶠ t in 𝓝 θ, rationalPhaseObj a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ t =
      ((D + star (risElementResponse t) • C + risElementResponse t • Cᴴ)⁻¹).trace)
    (hDen : rationalPhaseDen a₅ a₆ a₇ a₈ (risElementResponse θ) ≠ 0) :
    (deriv (rationalPhaseObj a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈) θ).im = 0 := by
  have hf := hasDerivAt_rationalPhaseObj a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ θ hDen
  have him_ev : (fun t ↦ (rationalPhaseObj a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ t).im) =ᶠ[𝓝 θ]
      fun _ ↦ (0 : ℝ) := by
    refine hObj.mono (fun t ht ↦ ?_)
    have hHerm : (D + star (risElementResponse t) • C + risElementResponse t • Cᴴ)ᴴ =
        D + star (risElementResponse t) • C + risElementResponse t • Cᴴ := by
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, star_star,
        Matrix.conjTranspose_conjTranspose, hD]
      abel
    dsimp only
    rw [ht, im_trace_inv_hermitian_eq_zero hHerm]
  rw [hf.deriv, ← Complex.imCLM_apply, ← (Complex.imCLM.hasFDerivAt.comp_hasDerivAt θ hf).deriv]
  change deriv (fun t ↦ (rationalPhaseObj a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ t).im) θ = 0
  rw [him_ev.deriv_eq]
  simp

/-- If `rationalPhaseObj` agrees in a neighborhood of $\theta$ with $\mathrm{Tr}((D + e^{-j t} C +
e^{j t} C^H)^{-1})$ for Hermitian $D$, and the derivative of its real part vanishes at $\theta$
(with non-zero denominator and $\cos(\theta / 2) \neq 0$), then $\chi = \tan(\theta / 2)$ is a root
of `weierstrassQuarticPoly`. -/
theorem weierstrassQuarticPoly_eq_zero_of_deriv_re_eq_zero
    {K : ℕ} {D C : Matrix (Fin K) (Fin K) ℂ} (hD : Dᴴ = D)
    (a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ : ℂ) {θ : ℝ}
    (hObj : ∀ᶠ t in 𝓝 θ, rationalPhaseObj a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ t =
      ((D + star (risElementResponse t) • C + risElementResponse t • Cᴴ)⁻¹).trace)
    (hDen : rationalPhaseDen a₅ a₆ a₇ a₈ (risElementResponse θ) ≠ 0)
    (hcos : Real.cos (θ / 2) ≠ 0)
    (hderiv : deriv (fun t ↦ (rationalPhaseObj a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ t).re) θ = 0) :
    weierstrassQuarticPoly (coeffB1 a₁ a₂ a₅ a₆) (coeffB2 a₁ a₃ a₅ a₇)
      (coeffB3 a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈) (coeffB4 a₂ a₄ a₆ a₈) (coeffB5 a₃ a₄ a₇ a₈)
      (Real.tan (θ / 2)) = 0 := by
  have hf := hasDerivAt_rationalPhaseObj a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ θ hDen
  have hre : (deriv (rationalPhaseObj a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈) θ).re = 0 := by
    rw [hf.deriv, ← Complex.reCLM_apply, ← (Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ hf).deriv]
    exact hderiv
  have him := im_deriv_rationalPhaseObj_eq_zero hD a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ hObj hDen
  exact weierstrassQuarticPoly_eq_zero_of_deriv_eq_zero a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ hDen hcos
    (Complex.ext hre him)

/-- Exact stationarity equivalence for the real part of `rationalPhaseObj` when realized in a
neighborhood of $\theta$ as $\mathrm{Tr}((D + e^{-j t} C + e^{j t} C^H)^{-1})$ with Hermitian
$D$, non-zero denominator, $\cos(\theta / 2) \neq 0$, and non-zero real scaling factor
$\mathrm{Re}(e^{-3j\theta} D(\theta)^2) \neq 0$. -/
theorem deriv_re_rationalPhaseObj_eq_zero_iff_weierstrassQuarticPoly
    {K : ℕ} {D C : Matrix (Fin K) (Fin K) ℂ} (hD : Dᴴ = D)
    (a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ : ℂ) {θ : ℝ}
    (hObj : ∀ᶠ t in 𝓝 θ, rationalPhaseObj a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ t =
      ((D + star (risElementResponse t) • C + risElementResponse t • Cᴴ)⁻¹).trace)
    (hDen : rationalPhaseDen a₅ a₆ a₇ a₈ (risElementResponse θ) ≠ 0)
    (hcos : Real.cos (θ / 2) ≠ 0)
    (hScale : (risElementResponse (-3 * θ) *
      (rationalPhaseDen a₅ a₆ a₇ a₈ (risElementResponse θ)) ^ 2).re ≠ 0) :
    deriv (fun t ↦ (rationalPhaseObj a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ t).re) θ = 0 ↔
      weierstrassQuarticPoly (coeffB1 a₁ a₂ a₅ a₆) (coeffB2 a₁ a₃ a₅ a₇)
        (coeffB3 a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈) (coeffB4 a₂ a₄ a₆ a₈) (coeffB5 a₃ a₄ a₇ a₈)
        (Real.tan (θ / 2)) = 0 := by
  refine ⟨weierstrassQuarticPoly_eq_zero_of_deriv_re_eq_zero hD
      a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ hObj hDen hcos, fun hQuartic ↦ ?_⟩
  have hLre0 := (stationaryLaurentPoly_re_eq_zero_iff_weierstrassQuarticPoly _ _ _ _ _ hcos).mpr
    hQuartic
  have hf := hasDerivAt_rationalPhaseObj a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ θ hDen
  have hre : (deriv (rationalPhaseObj a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈) θ).re =
      deriv (fun t ↦ (rationalPhaseObj a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ t).re) θ := by
    rw [hf.deriv, ← Complex.reCLM_apply, ← (Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ hf).deriv]
    rfl
  have him := im_deriv_rationalPhaseObj_eq_zero hD a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ hObj hDen
  have hderiv_eq : deriv (rationalPhaseObj a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈) θ =
      ((deriv (fun t ↦ (rationalPhaseObj a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ t).re) θ : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [hre, him]
  have hqm3 : risElementResponse (-3 * θ) * (risElementResponse θ) ^ 3 = 1 := by
    rw [risElementResponse_def, risElementResponse_def, ← Complex.exp_nat_mul, ← Complex.exp_add]
    rw [show Complex.I * ((-3 * θ : ℝ) : ℂ) + (3 : ℕ) * (Complex.I * (θ : ℂ)) = 0 by
      push_cast; ring, Complex.exp_zero]
  have hLaurent_eq : stationaryLaurentPoly (coeffB1 a₁ a₂ a₅ a₆) (coeffB2 a₁ a₃ a₅ a₇)
      (coeffB3 a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈) (coeffB4 a₂ a₄ a₆ a₈) (coeffB5 a₃ a₄ a₇ a₈) θ =
      (risElementResponse (-3 * θ) *
        (rationalPhaseDen a₅ a₆ a₇ a₈ (risElementResponse θ)) ^ 2) *
        ((deriv (fun t ↦ (rationalPhaseObj a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ t).re) θ : ℝ) : ℂ) := by
    calc stationaryLaurentPoly (coeffB1 a₁ a₂ a₅ a₆) (coeffB2 a₁ a₃ a₅ a₇)
          (coeffB3 a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈) (coeffB4 a₂ a₄ a₆ a₈) (coeffB5 a₃ a₄ a₇ a₈) θ
        = (risElementResponse (-3 * θ) * (risElementResponse θ) ^ 3) *
            stationaryLaurentPoly (coeffB1 a₁ a₂ a₅ a₆) (coeffB2 a₁ a₃ a₅ a₇)
              (coeffB3 a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈) (coeffB4 a₂ a₄ a₆ a₈) (coeffB5 a₃ a₄ a₇ a₈) θ := by
          rw [hqm3, one_mul]
      _ = (risElementResponse (-3 * θ) *
            (rationalPhaseDen a₅ a₆ a₇ a₈ (risElementResponse θ)) ^ 2) *
            (((risElementResponse θ) ^ 3 *
              stationaryLaurentPoly (coeffB1 a₁ a₂ a₅ a₆) (coeffB2 a₁ a₃ a₅ a₇)
                (coeffB3 a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈) (coeffB4 a₂ a₄ a₆ a₈) (coeffB5 a₃ a₄ a₇ a₈) θ) /
              (rationalPhaseDen a₅ a₆ a₇ a₈ (risElementResponse θ)) ^ 2) := by
          have hDen2 : (rationalPhaseDen a₅ a₆ a₇ a₈ (risElementResponse θ)) ^ 2 ≠ 0 :=
            pow_ne_zero 2 hDen
          field_simp [hDen2]
      _ = _ := by rw [← hf.deriv, hderiv_eq]
  have hLaurent_re : (stationaryLaurentPoly (coeffB1 a₁ a₂ a₅ a₆) (coeffB2 a₁ a₃ a₅ a₇)
      (coeffB3 a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈) (coeffB4 a₂ a₄ a₆ a₈) (coeffB5 a₃ a₄ a₇ a₈) θ).re =
      (risElementResponse (-3 * θ) *
        (rationalPhaseDen a₅ a₆ a₇ a₈ (risElementResponse θ)) ^ 2).re *
        deriv (fun t ↦ (rationalPhaseObj a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ t).re) θ := by
    rw [congrArg Complex.re hLaurent_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
  rw [hLaurent_re, mul_eq_zero] at hLre0
  exact hLre0.resolve_left hScale

/-- Conjugate-transpose symmetry (Hermiticity) of `elemConstMatrix`. -/
@[simp]
theorem elemConstMatrix_conjTranspose {K : ℕ} {Idx : Type*} [Fintype Idx]
    (A_j B_j : Matrix (Fin K) Idx ℂ) :
    (elemConstMatrix A_j B_j)ᴴ = elemConstMatrix A_j B_j := by
  simp [elemConstMatrix_def, Matrix.conjTranspose_add, Matrix.conjTranspose_mul]

private theorem continuous_risElementResponse : Continuous risElementResponse := by
  rw [show risElementResponse = fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ)) from
    funext risElementResponse_def]
  exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

private theorem continuous_phaseShiftMatrix_update {M L : ℕ}
    (θ₀ : Fin M × Fin L → ℝ) (ml : Fin M × Fin L) :
    Continuous (fun t : ℝ ↦ phaseShiftMatrix (Function.update θ₀ ml t)) := by
  rw [show (fun t : ℝ ↦ phaseShiftMatrix (Function.update θ₀ ml t)) =
      fun t : ℝ ↦ Matrix.diagonal (fun ml' ↦ risElementResponse (Function.update θ₀ ml t ml'))
    from funext fun t ↦ phaseShiftMatrix_def _]
  refine Continuous.matrix_diagonal (continuous_pi fun ml' ↦ ?_)
  by_cases h : ml' = ml
  · subst h; simpa using continuous_risElementResponse
  · simpa [h] using continuous_const

private theorem eventually_isUnit_of_continuous {X : Type*} [TopologicalSpace X] {K : ℕ}
    {M : X → Matrix (Fin K) (Fin K) ℂ} (hM : Continuous M) {x : X} (hx : IsUnit (M x)) :
    ∀ᶠ y in 𝓝 x, IsUnit (M y) := by
  have hdet : (M x).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det (M x)).mp hx)
  exact (hM.matrix_det.continuousAt.eventually_ne hdet).mono fun y hy ↦
    (Matrix.isUnit_iff_isUnit_det (M y)).mpr (isUnit_iff_ne_zero.mpr hy)

private theorem continuousAt_matrix_inv_of_isUnit {X : Type*} [TopologicalSpace X] {K : ℕ}
    {M : X → Matrix (Fin K) (Fin K) ℂ} (hM : Continuous M) {x : X} (hx : IsUnit (M x)) :
    ContinuousAt (fun y ↦ (M y)⁻¹) x := by
  have hdet : (M x).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det (M x)).mp hx)
  have hEq : (fun y ↦ (M y)⁻¹) = fun y ↦ ((M y).det)⁻¹ • (M y).adjugate := by
    ext y i j
    rw [Matrix.inv_def, Ring.inverse_eq_inv]
  rw [hEq]
  exact (hM.matrix_det.continuousAt.inv₀ hdet).smul hM.matrix_adjugate.continuousAt

private theorem eventually_rationalPhaseObj_eq_trace_inv {K : ℕ}
    {D C : Matrix (Fin K) (Fin K) ℂ} (hD : IsUnit D) (u v : Fin K → ℂ)
    (hC : C = Matrix.vecMulVec u (star v)) {θ : ℝ}
    (hd1 : 1 + star (risElementResponse θ) * traceInvE3 D⁻¹ C ≠ 0)
    (hd2 : 1 + risElementResponse θ *
      ((D + star (risElementResponse θ) • C)⁻¹ * Cᴴ).trace ≠ 0) :
    ∀ᶠ t in 𝓝 θ,
      rationalPhaseObj
        (coeffA1 (traceInvE1 D⁻¹) (traceInvE4 D⁻¹ C) (traceInvE8 D⁻¹ C))
        (coeffA2 (traceInvE1 D⁻¹) (traceInvE2 D⁻¹ C) (traceInvE3 D⁻¹ C)
          (traceInvE4 D⁻¹ C) (traceInvE5 D⁻¹ C) (traceInvE7 D⁻¹ C) (traceInvE8 D⁻¹ C))
        (coeffA3Exact (traceInvE1 D⁻¹) (traceInvE2 D⁻¹ C) (traceInvE3 D⁻¹ C)
          (traceInvE4 D⁻¹ C) (traceInvE5 D⁻¹ C) (traceInvE6 D⁻¹ C)
          (traceInvE7 D⁻¹ C) (traceInvE8 D⁻¹ C))
        (coeffA4 (traceInvE1 D⁻¹) (traceInvE2 D⁻¹ C) (traceInvE3 D⁻¹ C))
        (coeffA5 (traceInvE8 D⁻¹ C))
        (coeffA6 (traceInvE3 D⁻¹ C) (traceInvE7 D⁻¹ C) (traceInvE8 D⁻¹ C))
        (coeffA7 (traceInvE3 D⁻¹ C) (traceInvE7 D⁻¹ C) (traceInvE8 D⁻¹ C))
        (coeffA8 (traceInvE3 D⁻¹ C)) t =
      ((D + star (risElementResponse t) • C + risElementResponse t • Cᴴ)⁻¹).trace := by
  let M₁ : ℝ → Matrix (Fin K) (Fin K) ℂ := fun t ↦ D + star (risElementResponse t) • C
  have hM₁_cont : Continuous M₁ :=
    continuous_const.add (continuous_risElementResponse.star.smul continuous_const)
  have hM₁_unit : IsUnit (M₁ θ) := by
    change IsUnit (D + star (risElementResponse θ) • C)
    rw [hC]
    refine shermanMorrison_step1_isUnit hD (risElementResponse θ) u v ?_
    rw [← hC]
    exact hd1
  have hM₁_inv_cont : ContinuousAt (fun t ↦ (M₁ t)⁻¹) θ :=
    continuousAt_matrix_inv_of_isUnit hM₁_cont hM₁_unit
  have hd1_ev : ∀ᶠ t in 𝓝 θ, 1 + star (risElementResponse t) * traceInvE3 D⁻¹ C ≠ 0 :=
    (continuousAt_const.add
      (continuous_risElementResponse.star.continuousAt.mul continuousAt_const)).eventually_ne hd1
  have hd2_ev : ∀ᶠ t in 𝓝 θ, 1 + risElementResponse t * ((M₁ t)⁻¹ * Cᴴ).trace ≠ 0 := by
    have htr_cont : ContinuousAt (fun t ↦ ((M₁ t)⁻¹ * Cᴴ).trace) θ :=
      (continuous_id.matrix_trace.continuousAt).comp (hM₁_inv_cont.mul continuousAt_const)
    exact (continuousAt_const.add
      (continuous_risElementResponse.continuousAt.mul htr_cont)).eventually_ne hd2
  refine (hd1_ev.and hd2_ev).mono fun t ⟨ht1, ht2⟩ ↦ ?_
  change 1 + risElementResponse t *
    ((D + star (risElementResponse t) • C)⁻¹ * Cᴴ).trace ≠ 0 at ht2
  rw [hC] at ht1 ht2
  have hSM := shermanMorrison_step2_trace_eq_rationalPhase hD (risElementResponse_mul_star t)
    u v ht1 ht2
  dsimp only at hSM
  rw [← hC] at hSM
  rw [rationalPhaseObj_def]
  exact hSM.symm

/-- **End-to-end single-element RIS stationarity equivalence (full equivalent channel)**:
for fixed user powers $p_k > 0$ and fixed phase shifts at all RIS elements other than $(m, l)$,
when the equivalent-channel Gram matrix $\mathbf{H}\mathbf{H}^H$, the constant matrix
$\mathbf{D}_{(m,l)}$, both Sherman–Morrison denominators, and the rational phase denominator
are non-singular at $\theta$, with $\cos(\theta / 2) \neq 0$ and
$\mathrm{Re}(e^{-3j\theta} D(\theta)^2) \neq 0$, the derivative of
$\theta \mapsto \mathrm{Re}(f(\mathbf{Q}(\theta)))$ vanishes at $\theta$ if and only if
$\chi = \tan(\theta / 2)$ is a root of `weierstrassQuarticPoly`. -/
theorem deriv_analogPowerObj_equivChannel_eq_zero_iff_weierstrassQuarticPoly
    {K M L N Na : ℕ}
    (p : Fin K → ℝ) (hp : ∀ k, 0 < p k)
    (H_D : Matrix (Fin K) (Fin N × Fin Na) ℂ)
    (H_RU : Matrix (Fin M × Fin L) (Fin K) ℂ)
    (θ₀ : Fin M × Fin L → ℝ)
    (H_BR : Matrix (Fin M × Fin L) (Fin N × Fin Na) ℂ)
    (ml : Fin M × Fin L) (θ : ℝ) :
    let A_ml := invSqrtPowerDiag p * H_D +
      risElemResidualMatrix p H_RU (phaseShiftMatrix θ₀) H_BR ml
    let B_ml := risElemRankOneMatrix p H_RU H_BR ml
    let D_ml := elemConstMatrix A_ml B_ml
    let C_ml := elemCrossMatrix A_ml B_ml
    let E₁ := traceInvE1 D_ml⁻¹
    let E₂ := traceInvE2 D_ml⁻¹ C_ml
    let E₃ := traceInvE3 D_ml⁻¹ C_ml
    let E₄ := traceInvE4 D_ml⁻¹ C_ml
    let E₅ := traceInvE5 D_ml⁻¹ C_ml
    let E₆ := traceInvE6 D_ml⁻¹ C_ml
    let E₇ := traceInvE7 D_ml⁻¹ C_ml
    let E₈ := traceInvE8 D_ml⁻¹ C_ml
    let a₁ := coeffA1 E₁ E₄ E₈
    let a₂ := coeffA2 E₁ E₂ E₃ E₄ E₅ E₇ E₈
    let a₃ := coeffA3Exact E₁ E₂ E₃ E₄ E₅ E₆ E₇ E₈
    let a₄ := coeffA4 E₁ E₂ E₃
    let a₅ := coeffA5 E₈
    let a₆ := coeffA6 E₃ E₇ E₈
    let a₇ := coeffA7 E₃ E₇ E₈
    let a₈ := coeffA8 E₃
    let b₁ := coeffB1 a₁ a₂ a₅ a₆
    let b₂ := coeffB2 a₁ a₃ a₅ a₇
    let b₃ := coeffB3 a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈
    let b₄ := coeffB4 a₂ a₄ a₆ a₈
    let b₅ := coeffB5 a₃ a₄ a₇ a₈
    let q := risElementResponse θ
    (hH : IsUnit (equivChannel H_D H_RU (phaseShiftMatrix (Function.update θ₀ ml θ)) H_BR *
      (equivChannel H_D H_RU (phaseShiftMatrix (Function.update θ₀ ml θ)) H_BR)ᴴ)) →
    (hD : IsUnit D_ml) →
    (hd1 : 1 + star q * traceInvE3 D_ml⁻¹ C_ml ≠ 0) →
    (hd2 : 1 + q * ((D_ml + star q • C_ml)⁻¹ * C_mlᴴ).trace ≠ 0) →
    (hDen : rationalPhaseDen a₅ a₆ a₇ a₈ q ≠ 0) →
    (hcos : Real.cos (θ / 2) ≠ 0) →
    (hScale : (risElementResponse (-3 * θ) *
      (rationalPhaseDen a₅ a₆ a₇ a₈ q) ^ 2).re ≠ 0) →
    (deriv (fun t ↦ (analogPowerObj (zfBeamformer
      (equivChannel H_D H_RU (phaseShiftMatrix (Function.update θ₀ ml t)) H_BR) p)).re) θ = 0 ↔
      weierstrassQuarticPoly b₁ b₂ b₃ b₄ b₅ (Real.tan (θ / 2)) = 0) := by
  intro A_ml B_ml D_ml C_ml E₁ E₂ E₃ E₄ E₅ E₆ E₇ E₈ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ b₁ b₂ b₃ b₄ b₅ q
    hH hD hd1 hd2 hDen hcos hScale
  let u : Fin K → ℂ := A_ml *ᵥ star (H_BR ml)
  let v : Fin K → ℂ := fun k ↦ scaledRISUserChannel p H_RU k ml
  have hC_eq : C_ml = Matrix.vecMulVec u (star v) := by
    rw [show C_ml = elemCrossMatrix A_ml B_ml from rfl,
      show B_ml = risElemRankOneMatrix p H_RU H_BR ml from rfl,
      risElemRankOneMatrix_def, elemCrossMatrix_vecMulVec]
  have hObj : ∀ᶠ t in 𝓝 θ, rationalPhaseObj a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ t =
      ((D_ml + star (risElementResponse t) • C_ml +
        risElementResponse t • C_mlᴴ)⁻¹).trace :=
    eventually_rationalPhaseObj_eq_trace_inv hD u v hC_eq hd1 hd2
  let H : ℝ → Matrix (Fin K) (Fin N × Fin Na) ℂ :=
    fun t ↦ equivChannel H_D H_RU (phaseShiftMatrix (Function.update θ₀ ml t)) H_BR
  have hH_cont : Continuous H := by
    rw [show H = fun t ↦ H_D + H_RUᴴ * phaseShiftMatrix (Function.update θ₀ ml t) * H_BR from
      funext fun t ↦ equivChannel_def _ _ _ _]
    exact continuous_const.add
      ((continuous_const.matrix_mul (continuous_phaseShiftMatrix_update θ₀ ml)).matrix_mul
        continuous_const)
  have hH_ev : ∀ᶠ t in 𝓝 θ, IsUnit (H t * (H t)ᴴ) :=
    eventually_isUnit_of_continuous (hH_cont.matrix_mul hH_cont.matrix_conjTranspose) hH
  have hPower_ev : ∀ᶠ t in 𝓝 θ,
      (analogPowerObj (zfBeamformer (H t) p)).re =
        (rationalPhaseObj a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ t).re := by
    refine (hH_ev.and hObj).mono fun t ⟨hHt, hOt⟩ ↦ ?_
    have hDecomp := analogPowerObj_equivChannel_eq_elemDecomp hHt hp ml
    dsimp only at hDecomp
    rw [risElemResidualMatrix_phaseShiftMatrix_update_self, Function.update_self] at hDecomp
    have hDecomp' : analogPowerObj (zfBeamformer (H t) p) =
        ((D_ml + star (risElementResponse t) • C_ml +
          risElementResponse t • C_mlᴴ)⁻¹).trace := hDecomp
    rw [hDecomp', ← hOt]
  rw [show (fun t ↦ (analogPowerObj (zfBeamformer
    (equivChannel H_D H_RU (phaseShiftMatrix (Function.update θ₀ ml t)) H_BR) p)).re) =
    fun t ↦ (analogPowerObj (zfBeamformer (H t) p)).re from rfl,
    Filter.EventuallyEq.deriv_eq hPower_ev]
  exact deriv_re_rationalPhaseObj_eq_zero_iff_weierstrassQuarticPoly
    (elemConstMatrix_conjTranspose A_ml B_ml) a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ hObj hDen hcos hScale

/-- **End-to-end single-element RIS stationarity equivalence (reflected channel)**:
specialization of `deriv_analogPowerObj_equivChannel_eq_zero_iff_weierstrassQuarticPoly` when
the direct link $\mathbf{H}_D$ is omitted. -/
theorem deriv_analogPowerObj_reflectedChannel_eq_zero_iff_weierstrassQuarticPoly
    {K M L N Na : ℕ}
    (p : Fin K → ℝ) (hp : ∀ k, 0 < p k)
    (H_RU : Matrix (Fin M × Fin L) (Fin K) ℂ)
    (θ₀ : Fin M × Fin L → ℝ)
    (H_BR : Matrix (Fin M × Fin L) (Fin N × Fin Na) ℂ)
    (ml : Fin M × Fin L) (θ : ℝ) :
    let A_ml := risElemResidualMatrix p H_RU (phaseShiftMatrix θ₀) H_BR ml
    let B_ml := risElemRankOneMatrix p H_RU H_BR ml
    let D_ml := elemConstMatrix A_ml B_ml
    let C_ml := elemCrossMatrix A_ml B_ml
    let E₁ := traceInvE1 D_ml⁻¹
    let E₂ := traceInvE2 D_ml⁻¹ C_ml
    let E₃ := traceInvE3 D_ml⁻¹ C_ml
    let E₄ := traceInvE4 D_ml⁻¹ C_ml
    let E₅ := traceInvE5 D_ml⁻¹ C_ml
    let E₆ := traceInvE6 D_ml⁻¹ C_ml
    let E₇ := traceInvE7 D_ml⁻¹ C_ml
    let E₈ := traceInvE8 D_ml⁻¹ C_ml
    let a₁ := coeffA1 E₁ E₄ E₈
    let a₂ := coeffA2 E₁ E₂ E₃ E₄ E₅ E₇ E₈
    let a₃ := coeffA3Exact E₁ E₂ E₃ E₄ E₅ E₆ E₇ E₈
    let a₄ := coeffA4 E₁ E₂ E₃
    let a₅ := coeffA5 E₈
    let a₆ := coeffA6 E₃ E₇ E₈
    let a₇ := coeffA7 E₃ E₇ E₈
    let a₈ := coeffA8 E₃
    let b₁ := coeffB1 a₁ a₂ a₅ a₆
    let b₂ := coeffB2 a₁ a₃ a₅ a₇
    let b₃ := coeffB3 a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈
    let b₄ := coeffB4 a₂ a₄ a₆ a₈
    let b₅ := coeffB5 a₃ a₄ a₇ a₈
    let q := risElementResponse θ
    (hH : IsUnit (reflectedChannel H_RU (phaseShiftMatrix (Function.update θ₀ ml θ)) H_BR *
      (reflectedChannel H_RU (phaseShiftMatrix (Function.update θ₀ ml θ)) H_BR)ᴴ)) →
    (hD : IsUnit D_ml) →
    (hd1 : 1 + star q * traceInvE3 D_ml⁻¹ C_ml ≠ 0) →
    (hd2 : 1 + q * ((D_ml + star q • C_ml)⁻¹ * C_mlᴴ).trace ≠ 0) →
    (hDen : rationalPhaseDen a₅ a₆ a₇ a₈ q ≠ 0) →
    (hcos : Real.cos (θ / 2) ≠ 0) →
    (hScale : (risElementResponse (-3 * θ) *
      (rationalPhaseDen a₅ a₆ a₇ a₈ q) ^ 2).re ≠ 0) →
    (deriv (fun t ↦ (analogPowerObj (zfBeamformer
      (reflectedChannel H_RU (phaseShiftMatrix (Function.update θ₀ ml t)) H_BR) p)).re)
      θ = 0 ↔
      weierstrassQuarticPoly b₁ b₂ b₃ b₄ b₅ (Real.tan (θ / 2)) = 0) := by
  intro A_ml B_ml D_ml C_ml E₁ E₂ E₃ E₄ E₅ E₆ E₇ E₈ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ b₁ b₂ b₃ b₄ b₅ q
    hH hD hd1 hd2 hDen hcos hScale
  have hEqv := deriv_analogPowerObj_equivChannel_eq_zero_iff_weierstrassQuarticPoly
    p hp (0 : Matrix (Fin K) (Fin N × Fin Na) ℂ) H_RU θ₀ H_BR ml θ
  dsimp only at hEqv
  simp only [Matrix.mul_zero, zero_add, equivChannel_zero_direct, ← reflectedChannel_def] at hEqv
  exact hEqv hH hD hd1 hd2 hDen hcos hScale

end Papers.arxiv_2011_08473

end
