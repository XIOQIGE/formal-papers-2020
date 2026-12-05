module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luisiana X. Cundin, "General Solution For
   Generalised Newell-Whitehead-Segel Equations", arXiv:2008.01726 (v1),
   https://arxiv.org/abs/2008.01726v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2008_01726.Defs
public import Papers.arxiv_2008_01726.MultiplicativeNWS
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Papers.arxiv_2008_01726.AppendixConvolution
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

/-!
# Counterexamples for Section 2 and Section 3 Statement Discrepancies

Compiling genuine-carrier counterexamples documenting statement discrepancies in Sections 2 and 3
of Luisiana X. Cundin, *General Solution For Generalised Newell-Whitehead-Segel Equations*
(`arXiv:2008.01726v1`), proved under standard Lean axioms.

## Main declarations

- `counterexample_solnmulti_conv_count_eval`, `counterexample_solnmulti_conv_count_repaired`,
  `counterexample_solnmulti_conv_count`: At `p = 2`, `n = p + 1 = 3` gives `(g')^{*2}(0) = √(3/2)`
  rather than `g(0, t) = 1`, whereas `n = p = 2` recovers `1`.
- `counterexample_solnmulti_nonlocal_product_eval`, `counterexample_solnmulti_nonlocal_product`:
  For `f(s) = exp(-π * s ^ 2)` at `p = 2`, `n = 2`, `((f * g')^{*2})(0) = √(2/3) ≠ 1`.
- `counterexample_gamma_exponent`, `counterexample_gamma_integrand_not_intervalIntegrable`: At
  `p = 3`, exponent `-9 / 8` gives shifted parameter `-1 / 8 ≠ 0` and fails `IntervalIntegrable`.
- `counterexample_corrol_conv_norm`, `counterexample_alter_integrand_conv_norm`: At `p = 2`,
  `(g * g)(0) = (√(8 * π))⁻¹`, differing from both paper normalization formulas.
- `counterexample_singularityTime_subcritical`: For `0 < ε < b` (`ε = 2 / 3`, `b = 1`),
  `singularityTime 1 (2 / 3) 2 = log 2 > 0`, yet `convolutionalSpecificH` stays strictly positive.
- `counterexample_forced_nonlinear_homog`, `counterexample_forced_nonlinear_inhomog`: Both the
  homogeneous `exp(-b * t)` factor and inhomogeneous integral formula (`b = 0`, `k = 1`) fail the
  forced convolutional NWS ODE.
- `counterexample_solnmulti_primed_coeffs`: At `p = 2`, the ansatz solves the `p`-rescaled equation
  but fails the paper's `√(p + 1) = √3` rescaled equation.
- `counterexample_fisher_spatial_weight`, `counterexample_fisher_quadratic`: Both the spatially
  varying linear Fisher ansatz and quadratic Fisher ansatz (`g ⋆ δ` and `g ⋆ 1`) fail their PDEs.

## Source correspondence

Corresponds to `2020_Cundin_Gen_Soln_nonlinear_parabolic_pub.tex`
(`arXiv:2008.01726v1`), Section 2 (, forced eqs.) and Section 3 (,
, , , , ,
Section 3.1).

## Formalization Notes

Provides genuine-carrier counterexamples under standing assumptions (`D > 0`, `t > 0`, `p ≥ 2`) for
the Section 2 and Section 3 statement discrepancies recorded in `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2008_01726

open MeasureTheory Real

public section

/-! ### Private Gaussian Self-Convolution Helpers -/

private lemma conv_const_mul_gaussian_zero (c a : ℝ) :
    iteratedConv 1 (fun s ↦ ((c * Real.exp (-a * s ^ 2) : ℝ) : ℂ)) 0 =
      ((c ^ 2 * Real.sqrt (π / (2 * a)) : ℝ) : ℂ) := by
  rw [iteratedConv_succ, iteratedConv_zero, MeasureTheory.convolution_def]
  have hcongr :
      (fun u : ℝ ↦
        (ContinuousLinearMap.mul ℝ ℂ) ((c * Real.exp (-a * u ^ 2) : ℝ) : ℂ)
          ((c * Real.exp (-a * (0 - u) ^ 2) : ℝ) : ℂ)) =
        fun u : ℝ ↦ ((c ^ 2 * Real.exp (-(2 * a) * u ^ 2) : ℝ) : ℂ) := by
    ext u
    simp only [ContinuousLinearMap.mul_apply']
    rw [← Complex.ofReal_mul]
    congr 1
    calc
      c * Real.exp (-a * u ^ 2) * (c * Real.exp (-a * (0 - u) ^ 2)) =
          c ^ 2 * (Real.exp (-a * u ^ 2) * Real.exp (-a * (0 - u) ^ 2)) := by ring
      _ = c ^ 2 * Real.exp (-a * u ^ 2 + -a * (0 - u) ^ 2) := by rw [← Real.exp_add]
      _ = c ^ 2 * Real.exp (-(2 * a) * u ^ 2) := by congr 2; ring
  rw [hcongr, integral_complex_ofReal, integral_const_mul, integral_gaussian (2 * a)]

private lemma rootedHeatKernelFourier_one_inv_four_pi (n : ℕ) (s : ℝ) :
    rootedHeatKernelFourier 1 n s (4 * π)⁻¹ =
      Real.sqrt n * Real.exp (-((n : ℝ) * π) * s ^ 2) := by
  rw [rootedHeatKernelFourier_apply]
  have h4pi : (4 * π : ℝ) ≠ 0 := by positivity
  have hbase : 4 * π * 1 * (4 * π)⁻¹ = (1 : ℝ) := by rw [mul_one, mul_inv_cancel₀ h4pi]
  rw [hbase, Real.one_rpow, div_one]
  congr 2
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

private lemma heatKernelFourier_zero_freq (D t : ℝ) :
    heatKernelFourier D 0 t = 1 := by
  rw [heatKernelFourier_apply]
  simp

/-! ### 1. Convolution Count `n = p + 1` vs `n = p` for the Rooted Heat Kernel -/

/-- At diffusivity `D = 1` and time `t = (4 * π)⁻¹`, the `2`-fold spatial frequency convolution
of `rootedHeatKernelFourier 1 3 · (4 * π)⁻¹` at zero frequency equals `(√(3 / 2) : ℂ)`, while
`heatKernelFourier 1 0 (4 * π)⁻¹` equals `1`. -/
theorem counterexample_solnmulti_conv_count_eval :
    iteratedConv (2 - 1) (fun s ↦ (rootedHeatKernelFourier 1 3 s (4 * π)⁻¹ : ℂ)) 0 =
      (Real.sqrt (3 / 2) : ℂ) ∧
    (heatKernelFourier 1 0 (4 * π)⁻¹ : ℂ) = 1 := by
  refine ⟨?_, by rw [heatKernelFourier_zero_freq, Complex.ofReal_one]⟩
  have hfun :
      (fun s : ℝ ↦ (rootedHeatKernelFourier 1 3 s (4 * π)⁻¹ : ℂ)) =
        fun s : ℝ ↦ ((Real.sqrt (3 : ℕ) * Real.exp (-(((3 : ℕ) : ℝ) * π) * s ^ 2) : ℝ) : ℂ) := by
    ext s; rw [rootedHeatKernelFourier_one_inv_four_pi]
  change iteratedConv 1 (fun s ↦ (rootedHeatKernelFourier 1 3 s (4 * π)⁻¹ : ℂ)) 0 = _
  rw [hfun, conv_const_mul_gaussian_zero]
  congr 1
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  have hdiv : π / (2 * (((3 : ℕ) : ℝ) * π)) = (1 / 6 : ℝ) := by push_cast; field_simp; ring
  rw [hdiv]
  calc
    Real.sqrt (3 : ℕ) ^ 2 * Real.sqrt (1 / 6) = (3 : ℝ) * Real.sqrt (1 / 6) := by
        push_cast; rw [Real.sq_sqrt (by norm_num)]
    _ = Real.sqrt (3 ^ 2) * Real.sqrt (1 / 6) := by rw [Real.sqrt_sq (by norm_num)]
    _ = Real.sqrt (3 ^ 2 * (1 / 6)) := by rw [← Real.sqrt_mul (by norm_num)]
    _ = Real.sqrt (3 / 2) := by norm_num

/-- With root index `n = 2` matching `p = 2`, the `2`-fold spatial frequency convolution of
`rootedHeatKernelFourier 1 2 · (4 * π)⁻¹` at zero frequency recovers
`heatKernelFourier 1 0 (4 * π)⁻¹ = 1`. -/
theorem counterexample_solnmulti_conv_count_repaired :
    iteratedConv (2 - 1) (fun s ↦ (rootedHeatKernelFourier 1 2 s (4 * π)⁻¹ : ℂ)) 0 =
      (heatKernelFourier 1 0 (4 * π)⁻¹ : ℂ) := by
  have hfun :
      (fun s : ℝ ↦ (rootedHeatKernelFourier 1 2 s (4 * π)⁻¹ : ℂ)) =
        fun s : ℝ ↦ ((Real.sqrt (2 : ℕ) * Real.exp (-(((2 : ℕ) : ℝ) * π) * s ^ 2) : ℝ) : ℂ) := by
    ext s; rw [rootedHeatKernelFourier_one_inv_four_pi]
  change iteratedConv 1 (fun s ↦ (rootedHeatKernelFourier 1 2 s (4 * π)⁻¹ : ℂ)) 0 = _
  rw [hfun, conv_const_mul_gaussian_zero, heatKernelFourier_zero_freq]
  congr 1
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  have hdiv : π / (2 * (((2 : ℕ) : ℝ) * π)) = (1 / 4 : ℝ) := by push_cast; field_simp; ring
  have hsq : Real.sqrt (2 : ℕ) ^ 2 = (2 : ℝ) := by push_cast; exact Real.sq_sqrt (by norm_num)
  have hquarter : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hdiv, hsq, hquarter]
  norm_num

/-- For `p = 2`, `n = p + 1 = 3`, `D = 1 > 0`, and `t = (4 * π)⁻¹ > 0`, the `p`-fold convolution
of `rootedHeatKernelFourier 1 3 · (4 * π)⁻¹` at `s = 0` is not equal to
`heatKernelFourier 1 0 (4 * π)⁻¹`, demonstrating that `n = p` rather than `n = p + 1` is required
for the `p`-fold convolution of the rooted kernel to recover the heat kernel. -/
theorem counterexample_solnmulti_conv_count :
    iteratedConv (2 - 1) (fun s ↦ (rootedHeatKernelFourier 1 3 s (4 * π)⁻¹ : ℂ)) 0 ≠
      (heatKernelFourier 1 0 (4 * π)⁻¹ : ℂ) := by
  rw [counterexample_solnmulti_conv_count_eval.1, counterexample_solnmulti_conv_count_eval.2]
  intro h
  have hreal : Real.sqrt (3 / 2) = (1 : ℝ) := Complex.ofReal_eq_one.mp h
  have hsq : Real.sqrt (3 / 2) ^ 2 = (1 : ℝ) ^ 2 := congrArg (· ^ 2) hreal
  rw [Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-! ### 2. Non-Factorization of Frequency-Dependent Weights in Iterated Convolution -/

/-- For the Gaussian frequency weight `f(s) = exp(-π * s ^ 2)` and parameters `p = 2`, `n = 2`,
`D = 1`, `t = (4 * π)⁻¹`, the `2`-fold convolution of `s ↦ f(s) * g'(s, t)` at `s = 0` equals
`(√(2 / 3) : ℂ)`, whereas `f(0) ^ 2 * ((g')^{*2})(0)` equals `1`. -/
theorem counterexample_solnmulti_nonlocal_product_eval :
    iteratedConv (2 - 1)
      (fun s ↦ (Real.exp (-π * s ^ 2) : ℂ) *
        (rootedHeatKernelFourier 1 2 s (4 * π)⁻¹ : ℂ)) 0 =
      (Real.sqrt (2 / 3) : ℂ) ∧
    ((Real.exp (-π * (0 : ℝ) ^ 2) : ℂ) ^ 2) *
      iteratedConv (2 - 1) (fun s ↦ (rootedHeatKernelFourier 1 2 s (4 * π)⁻¹ : ℂ)) 0 = 1 := by
  refine ⟨?_, ?_⟩
  · have hfun :
        (fun s : ℝ ↦ (Real.exp (-π * s ^ 2) : ℂ) *
          (rootedHeatKernelFourier 1 2 s (4 * π)⁻¹ : ℂ)) =
          fun s : ℝ ↦ ((Real.sqrt (2 : ℕ) * Real.exp (-(3 * π) * s ^ 2) : ℝ) : ℂ) := by
      ext s
      rw [rootedHeatKernelFourier_one_inv_four_pi, ← Complex.ofReal_mul]
      congr 1; push_cast
      calc
        Real.exp (-π * s ^ 2) * (Real.sqrt 2 * Real.exp (-(2 * π) * s ^ 2)) =
            Real.sqrt 2 * (Real.exp (-π * s ^ 2) * Real.exp (-(2 * π) * s ^ 2)) := by ring
        _ = Real.sqrt 2 * Real.exp (-π * s ^ 2 + -(2 * π) * s ^ 2) := by rw [← Real.exp_add]
        _ = Real.sqrt 2 * Real.exp (-(3 * π) * s ^ 2) := by congr 2; ring
    change iteratedConv 1 _ 0 = _
    rw [hfun, conv_const_mul_gaussian_zero]
    congr 1
    have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
    have hdiv : π / (2 * (3 * π)) = (1 / 6 : ℝ) := by field_simp; ring
    rw [hdiv]
    calc
      Real.sqrt (2 : ℕ) ^ 2 * Real.sqrt (1 / 6) = (2 : ℝ) * Real.sqrt (1 / 6) := by
          push_cast; rw [Real.sq_sqrt (by norm_num)]
      _ = Real.sqrt (2 ^ 2) * Real.sqrt (1 / 6) := by rw [Real.sqrt_sq (by norm_num)]
      _ = Real.sqrt (2 ^ 2 * (1 / 6)) := by rw [← Real.sqrt_mul (by norm_num)]
      _ = Real.sqrt (2 / 3) := by norm_num
  · rw [counterexample_solnmulti_conv_count_repaired, heatKernelFourier_zero_freq]
    simp only [sq, mul_zero, Real.exp_zero, Complex.ofReal_one, mul_one]

/-- For `p = 2`, `n = 2`, `D = 1`, `t = (4 * π)⁻¹`, and the non-constant frequency weight
`f(s) = exp(-π * s ^ 2)`, the `2`-fold convolution of `s ↦ f(s) * g'(s, t)` at `s = 0` is not
equal to `f(0) ^ 2` times the `2`-fold convolution of `g'(·, t)` at `s = 0`. -/
theorem counterexample_solnmulti_nonlocal_product :
    iteratedConv (2 - 1)
      (fun s ↦ (Real.exp (-π * s ^ 2) : ℂ) *
        (rootedHeatKernelFourier 1 2 s (4 * π)⁻¹ : ℂ)) 0 ≠
    ((Real.exp (-π * (0 : ℝ) ^ 2) : ℂ) ^ 2) *
      iteratedConv (2 - 1) (fun s ↦ (rootedHeatKernelFourier 1 2 s (4 * π)⁻¹ : ℂ)) 0 := by
  rw [counterexample_solnmulti_nonlocal_product_eval.1,
    counterexample_solnmulti_nonlocal_product_eval.2]
  intro h
  have hreal : Real.sqrt (2 / 3) = (1 : ℝ) := Complex.ofReal_eq_one.mp h
  have hsq : Real.sqrt (2 / 3) ^ 2 = (1 : ℝ) ^ 2 := congrArg (· ^ 2) hreal
  rw [Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-! ### 3. Incomplete Gamma Shape Exponent and Singular Time Integrand at `p = 3` -/

/-- For nonlinearity power `p = 3`, the time-power exponent `-p ^ 2 / (2 * (p + 1))` equals
`-9 / 8`, so its shifted incomplete-gamma shape parameter `1 - p ^ 2 / (2 * (p + 1)) = -1 / 8`
is not equal to `1 - p / 3 = 0`. -/
theorem counterexample_gamma_exponent :
    -(3 : ℝ) ^ 2 / (2 * ((3 : ℝ) + 1)) = -9 / 8 ∧
      1 - (3 : ℝ) ^ 2 / (2 * ((3 : ℝ) + 1)) = -1 / 8 ∧
      1 - (3 : ℝ) / 3 = 0 ∧
      1 - (3 : ℝ) ^ 2 / (2 * ((3 : ℝ) + 1)) ≠ 1 - (3 : ℝ) / 3 := by
  norm_num

/-- At `p = 3`, `D = 1 > 0`, `b = 1 / 8 > 0`, `s = 0`, and `t = 1 > 0`, the time-kernel integrand
`τ ↦ exp(p * D * (2 * π * s) ^ 2 * τ + (1 - p ^ 2) * b * τ) * τ ^ (-p ^ 2 / (2 * (p + 1)))`
fails `IntervalIntegrable` on `[0, 1]` because `-p ^ 2 / (2 * (p + 1)) = -9 / 8 ≤ -1`. -/
theorem counterexample_gamma_integrand_not_intervalIntegrable :
    ¬ IntervalIntegrable
      (fun τ : ℝ ↦
        Real.exp ((3 : ℝ) * 1 * (2 * π * (0 : ℝ)) ^ 2 * τ +
          (1 - (3 : ℝ) ^ 2) * (1 / 8 : ℝ) * τ) *
          τ ^ (-(3 : ℝ) ^ 2 / (2 * ((3 : ℝ) + 1))))
      MeasureTheory.volume 0 1 := by
  have hfun :
      (fun τ : ℝ ↦
        Real.exp ((3 : ℝ) * 1 * (2 * π * (0 : ℝ)) ^ 2 * τ +
          (1 - (3 : ℝ) ^ 2) * (1 / 8 : ℝ) * τ) *
          τ ^ (-(3 : ℝ) ^ 2 / (2 * ((3 : ℝ) + 1)))) =
        fun τ : ℝ ↦ τ ^ (-9 / 8 : ℝ) * Real.exp (-τ) := by
    ext τ
    have hexp1 :
        (3 : ℝ) * 1 * (2 * π * (0 : ℝ)) ^ 2 * τ + (1 - (3 : ℝ) ^ 2) * (1 / 8 : ℝ) * τ = -τ := by
      ring
    have hexp2 : -(3 : ℝ) ^ 2 / (2 * ((3 : ℝ) + 1)) = (-9 / 8 : ℝ) := by norm_num
    rw [hexp1, hexp2, mul_comm]
  rw [hfun]
  exact TauCeti.not_intervalIntegrable_rpow_mul_exp_neg (by norm_num) zero_lt_one

/-! ### 4. Normalization of Iterated Heat Kernel Convolutions -/

private lemma iteratedConv_heatKernelFourier_two_zero :
    iteratedConv (2 - 1) (fun s ↦ (heatKernelFourier 1 s 1 : ℂ)) 0 =
      ((Real.sqrt (8 * π))⁻¹ : ℂ) := by
  have hfun :
      (fun s : ℝ ↦ (heatKernelFourier 1 s 1 : ℂ)) =
        fun s : ℝ ↦ ((1 * Real.exp (-(4 * π ^ 2) * s ^ 2) : ℝ) : ℂ) := by
    ext s; rw [heatKernelFourier_apply, one_mul]; congr 2; ring
  change iteratedConv 1 (fun s ↦ (heatKernelFourier 1 s 1 : ℂ)) 0 = _
  rw [hfun, conv_const_mul_gaussian_zero, ← Complex.ofReal_inv]
  congr 1
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  have hdiv : π / (2 * (4 * π ^ 2)) = (8 * π)⁻¹ := by field_simp; ring
  rw [hdiv, one_pow, one_mul, Real.sqrt_inv]

/-- For `p = 2` (`i = 1`), `D = 1 > 0`, and `t = 1 > 0`, the `2`-fold convolution
`iteratedConv (2 - 1) (fun s ↦ (heatKernelFourier 1 s 1 : ℂ)) 0` equals `((√(8 * π))⁻¹ : ℂ)`,
which is not equal to `((√(4 * π * 1 * 1) / ((4 * π * 1 * 1) ^ 2 * √2) : ℝ) : ℂ)`. -/
theorem counterexample_corrol_conv_norm :
    iteratedConv (2 - 1) (fun s ↦ (heatKernelFourier 1 s 1 : ℂ)) 0 =
      ((Real.sqrt (8 * π))⁻¹ : ℂ) ∧
    iteratedConv (2 - 1) (fun s ↦ (heatKernelFourier 1 s 1 : ℂ)) 0 ≠
      ((Real.sqrt (4 * π * 1 * 1) / ((4 * π * 1 * 1) ^ 2 * Real.sqrt 2) : ℝ) : ℂ) := by
  refine ⟨iteratedConv_heatKernelFourier_two_zero, ?_⟩
  rw [iteratedConv_heatKernelFourier_two_zero]
  intro h
  rw [← Complex.ofReal_inv] at h
  have hreal :
      (Real.sqrt (8 * π))⁻¹ =
        Real.sqrt (4 * π * 1 * 1) / ((4 * π * 1 * 1) ^ 2 * Real.sqrt 2) :=
    Complex.ofReal_inj.mp h
  have h8pi : Real.sqrt (8 * π) = Real.sqrt (4 * π) * Real.sqrt 2 := by
    rw [show (8 * π : ℝ) = (4 * π) * 2 by ring, Real.sqrt_mul (by positivity)]
  have h2_pos : 0 < Real.sqrt 2 := by positivity
  have hdenom : (4 * π) ^ 2 * Real.sqrt 2 ≠ 0 := by positivity
  have hprod : Real.sqrt (4 * π) * Real.sqrt 2 ≠ 0 := by positivity
  rw [mul_one, mul_one, h8pi, inv_eq_one_div, div_eq_div_iff hprod hdenom, one_mul] at hreal
  have hsq : Real.sqrt (4 * π) * Real.sqrt (4 * π) = 4 * π :=
    Real.mul_self_sqrt (by positivity)
  have hreal' : (4 * π) ^ 2 * Real.sqrt 2 = 4 * π * Real.sqrt 2 := by
    calc
      (4 * π) ^ 2 * Real.sqrt 2 =
          Real.sqrt (4 * π) * (Real.sqrt (4 * π) * Real.sqrt 2) := hreal
      _ = Real.sqrt (4 * π) * Real.sqrt (4 * π) * Real.sqrt 2 := by ring
      _ = 4 * π * Real.sqrt 2 := by rw [hsq]
  have hcancel : (4 * π) ^ 2 = 4 * π := mul_right_cancel₀ (ne_of_gt h2_pos) hreal'
  nlinarith [Real.pi_gt_three]

/-- At `p = 2`, `D = 1 > 0`, and `t = 1 > 0`, the `2`-fold convolution
`iteratedConv (2 - 1) (fun s ↦ (heatKernelFourier 1 s 1 : ℂ)) 0` also differs from the shifted
expression `((√(4 * π * 1 * 1) / ((4 * π * 1 * 1) ^ (2 - 1) * √((2 : ℝ) - 1)) : ℝ) : ℂ)`. -/
theorem counterexample_alter_integrand_conv_norm :
    iteratedConv (2 - 1) (fun s ↦ (heatKernelFourier 1 s 1 : ℂ)) 0 ≠
      ((Real.sqrt (4 * π * 1 * 1) /
        ((4 * π * 1 * 1) ^ (2 - 1) * Real.sqrt ((2 : ℝ) - 1)) : ℝ) : ℂ) := by
  rw [iteratedConv_heatKernelFourier_two_zero]
  intro h
  rw [← Complex.ofReal_inv] at h
  have hreal :
      (Real.sqrt (8 * π))⁻¹ =
        Real.sqrt (4 * π * 1 * 1) /
          ((4 * π * 1 * 1) ^ (2 - 1) * Real.sqrt ((2 : ℝ) - 1)) :=
    Complex.ofReal_inj.mp h
  have hrhs :
      Real.sqrt (4 * π * 1 * 1) /
        ((4 * π * 1 * 1) ^ (2 - 1) * Real.sqrt ((2 : ℝ) - 1)) =
        (Real.sqrt (4 * π))⁻¹ := by
    have hsub : ((2 : ℝ) - 1) = 1 := by norm_num
    rw [hsub, Real.sqrt_one, mul_one, mul_one, mul_one, pow_one]
    have h4pi_nonneg : (0 : ℝ) ≤ 4 * π := by positivity
    have h4pi_sqrt_ne : Real.sqrt (4 * π) ≠ 0 := by positivity
    calc
      Real.sqrt (4 * π) / (4 * π) =
          Real.sqrt (4 * π) / (Real.sqrt (4 * π) * Real.sqrt (4 * π)) := by
          rw [Real.mul_self_sqrt h4pi_nonneg]
      _ = (Real.sqrt (4 * π))⁻¹ := by field_simp
  rw [hrhs] at hreal
  have hsq_eq : Real.sqrt (8 * π) = Real.sqrt (4 * π) := inv_inj.mp hreal
  have h84 : 8 * π = 4 * π := by
    calc
      8 * π = Real.sqrt (8 * π) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ = Real.sqrt (4 * π) ^ 2 := by rw [hsq_eq]
      _ = 4 * π := Real.sq_sqrt (by positivity)
  linarith [Real.pi_pos]

/-! ### 5. Spurious Positive `singularityTime` for Subcritical `0 < ε < b` -/

section Extensions

open Filter Set
open scoped FourierTransform Topology

/-- At `D = 1`, `b = 1`, `ε = 2 / 3`, and `p = 2` (`0 < D`, `0 < b`, `2 ≤ p`, `0 < ε < b`),
`singularityTime 1 (2 / 3) 2 = Real.log 2 > 0`, yet
`convolutionalSpecificH 1 1 (2 / 3) 2 0 (singularityTime 1 (2 / 3) 2) = 2 / 3 ≠ 0`, and in fact
`convolutionalSpecificH 1 1 (2 / 3) 2 0 t > 0` for all `t ≥ 0`. -/
theorem counterexample_singularityTime_subcritical :
    singularityTime 1 (2 / 3) 2 = Real.log 2 ∧
      0 < singularityTime 1 (2 / 3) 2 ∧
      convolutionalSpecificH 1 1 (2 / 3) 2 0 (singularityTime 1 (2 / 3) 2) = 2 / 3 ∧
      convolutionalSpecificH 1 1 (2 / 3) 2 0 (singularityTime 1 (2 / 3) 2) ≠ 0 ∧
      ∀ t : ℝ, 0 ≤ t → 0 < convolutionalSpecificH 1 1 (2 / 3) 2 0 t := by
  have ht0 : singularityTime 1 (2 / 3) 2 = Real.log 2 := by rw [singularityTime_apply]; norm_num
  have hspec : ∀ t : ℝ,
      convolutionalSpecificH 1 1 (2 / 3) 2 0 t = 1 / 3 + 2 / 3 * Real.exp (-t) := fun t ↦ by
    rw [convolutionalSpecificH_apply]; ring_nf
  have hat : convolutionalSpecificH 1 1 (2 / 3) 2 0 (singularityTime 1 (2 / 3) 2) = 2 / 3 := by
    rw [ht0, hspec, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  exact ⟨ht0, by rw [ht0]; exact Real.log_pos (by norm_num), hat, by rw [hat]; norm_num,
    fun t _ ↦ by rw [hspec]; positivity⟩

/-! ### 6. Forced Nonlinear Convolutional NWS Formula (Section 2.2) -/

/-- For homogeneous forcing (`k = 0`) with `D = 1`, `b = 1`, `ε = 1`, `p = 2`, `C = 1`, `B = 1`,
and `s = 0`: `convolutionalKernelH 1 1 1 2 (fun _ ↦ 1) 0 t = 1` for all `t`, so `uTrue _ _ := 1`
satisfies `fourierConvolutionalNWS 1 1 1 2 uTrue 0 1`, whereas the claimed forced formula
`uClaim _ τ := (Real.exp (-τ) : ℂ) * (convolutionalKernelH 1 1 1 2 (fun _ ↦ 1) 0 τ)⁻¹` leaves
nonzero residual `-(Real.exp (-1) : ℂ) ^ 2 ≠ 0` and fails `fourierConvolutionalNWS`. -/
theorem counterexample_forced_nonlinear_homog :
    let uTrue : ℝ → ℝ → ℂ := fun _ _ ↦ 1
    let uClaim : ℝ → ℝ → ℂ := fun _ τ ↦
      (Real.exp (-τ) : ℂ) * (convolutionalKernelH 1 1 1 2 (fun _ ↦ 1) 0 τ)⁻¹
    (∀ t : ℝ, convolutionalKernelH 1 1 1 2 (fun _ ↦ 1) 0 t = 1) ∧
      fourierConvolutionalNWS 1 1 1 2 uTrue 0 1 ∧
      deriv (fun τ ↦ uClaim 0 τ) 1 +
          ((1 * (2 * π * 0) ^ 2 + 1 : ℝ) : ℂ) * uClaim 0 1 -
          (1 : ℂ) * (uClaim 0 1) ^ 2 = -(Real.exp (-1) : ℂ) ^ 2 ∧
      ¬ fourierConvolutionalNWS 1 1 1 2 uClaim 0 1 := by
  intro uTrue uClaim
  have hK : ∀ t : ℝ, convolutionalKernelH 1 1 1 2 (fun _ ↦ 1) 0 t = 1 := fun t ↦ by
    rw [convolutionalKernelH_apply]; simp only [Nat.cast_ofNat]
    simp_rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, intervalIntegral.integral_ofReal]
    have hfun : (fun τ : ℝ ↦ (heatKernelFourier 1 0 τ) ^ (2 - 1) *
        Real.exp (-1 * ((2 : ℝ) - 1) * τ)) = fun τ : ℝ ↦ Real.exp (-τ) := by
      ext τ; rw [heatKernelFourier_apply]; simp; ring
    have hprim : ∀ τ ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun x : ℝ ↦ -Real.exp (-x)) (Real.exp (-τ)) τ := fun τ _ ↦ by
      convert (hasDerivAt_neg τ).exp.neg using 1; simp
    have hint : (∫ τ in (0 : ℝ)..t, Real.exp (-τ)) = 1 - Real.exp (-t) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
        ((Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 t)]; simp; ring
    rw [hfun, hint]; push_cast
    rw [show (1 : ℂ) * (2 - 1) * ↑t = ↑t by ring,
      show (1 : ℂ) - (2 - 1) * 1 * (1 - Complex.exp (-↑t)) = Complex.exp (-↑t) by ring,
      ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have htrue : fourierConvolutionalNWS 1 1 1 2 uTrue 0 1 := by
    rw [fourierConvolutionalNWS_iff]; dsimp only [uTrue]; rw [deriv_const]; norm_num
  have hclaim_eq : (fun τ : ℝ ↦ uClaim 0 τ) = fun τ : ℝ ↦ (Real.exp (-τ) : ℂ) := by
    ext τ; dsimp only [uClaim]; rw [hK τ, inv_one, mul_one]
  have hd_claim : deriv (fun τ ↦ uClaim 0 τ) 1 = -(Real.exp (-1) : ℂ) := by
    have hd : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ)) (-Real.exp (-1)) 1 := by
      simpa using (hasDerivAt_neg (1 : ℝ)).exp
    rw [hclaim_eq, (hd.ofReal_comp).deriv, Complex.ofReal_neg]
  have hres : deriv (fun τ ↦ uClaim 0 τ) 1 +
      ((1 * (2 * π * 0) ^ 2 + 1 : ℝ) : ℂ) * uClaim 0 1 -
      (1 : ℂ) * (uClaim 0 1) ^ 2 = -(Real.exp (-1) : ℂ) ^ 2 := by
    rw [hd_claim, congrFun hclaim_eq 1]; push_cast; ring
  refine ⟨hK, htrue, hres, fun hbad ↦ ?_⟩
  rw [fourierConvolutionalNWS_iff, Complex.ofReal_one, hres] at hbad
  exact Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _) (sq_eq_zero_iff.mp (neg_eq_zero.mp hbad))

/-- Even at `b = 0` (where the stray `exp(-b * t)` factor equals `1`), for `D = 1`, `ε = 1`,
`p = 2`, `C = 1`, `B = 0`, constant forcing `k = 1`, and `s = 0`,
`convolutionalKernelH 1 0 1 2 (fun _ ↦ 1) 0 t = (1 - t : ℂ)` for all `t`, so the Section 2.2
forced formula yields `uClaim τ = (1 - τ)⁻¹ * ∫ u in 0..τ, (1 + u)⁻¹ = (1 - τ)⁻¹ * log (1 + τ)`
for `τ > -1`, which fails `u' - u^2 = 1` at `τ = 1 / 2`. -/
theorem counterexample_forced_nonlinear_inhomog :
    let uClaim : ℝ → ℝ := fun τ ↦ (1 - τ)⁻¹ * ∫ u in (0 : ℝ)..τ, (1 + u)⁻¹
    (∀ t : ℝ, convolutionalKernelH 1 0 1 2 (fun _ ↦ 1) 0 t = (1 - t : ℂ)) ∧
      (∀ τ : ℝ, -1 < τ → uClaim τ = (1 - τ)⁻¹ * Real.log (1 + τ)) ∧
      deriv uClaim (1 / 2) - (uClaim (1 / 2)) ^ 2 ≠ 1 := by
  intro uClaim
  have hK : ∀ t : ℝ, convolutionalKernelH 1 0 1 2 (fun _ ↦ 1) 0 t = (1 - t : ℂ) := fun t ↦ by
    rw [convolutionalKernelH_apply]; simp only [Nat.cast_ofNat]
    simp_rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, intervalIntegral.integral_ofReal]
    rw [show (fun τ : ℝ ↦ (heatKernelFourier 1 0 τ) ^ (2 - 1) *
        Real.exp (-0 * ((2 : ℝ) - 1) * τ)) = fun _ : ℝ ↦ (1 : ℝ) from
      funext fun τ ↦ by rw [heatKernelFourier_apply]; simp,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]; simp; ring
  have hlog : ∀ τ : ℝ, -1 < τ → uClaim τ = (1 - τ)⁻¹ * Real.log (1 + τ) := fun τ hτ ↦ by
    dsimp only [uClaim]; congr 1
    have hpos : ∀ u ∈ Set.uIcc (0 : ℝ) τ, 0 < 1 + u := fun u hu ↦ by
      linarith [hu.1, lt_min (by norm_num : (-1 : ℝ) < 0) hτ]
    have hcont : ContinuousOn (fun u : ℝ ↦ (1 + u)⁻¹) (Set.uIcc (0 : ℝ) τ) :=
      fun u hu ↦ ((continuousAt_const.add continuousAt_id).inv₀ (hpos u hu).ne').continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu ↦ by
      simpa using ((hasDerivAt_id u).const_add 1).log (hpos u hu).ne') hcont.intervalIntegrable]
    simp
  have hderiv : deriv uClaim (1 / 2) = 4 * Real.log (3 / 2) + 4 / 3 := by
    have hev : (fun τ : ℝ ↦ (1 - τ)⁻¹ * Real.log (1 + τ)) =ᶠ[𝓝 (1 / 2 : ℝ)] uClaim := by
      filter_upwards [Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 1 / 2)] with τ hτ
      exact (hlog τ hτ).symm
    have hd1 : HasDerivAt (fun τ : ℝ ↦ (1 - τ)⁻¹) 4 (1 / 2) := by
      convert ((hasDerivAt_id' (1 / 2 : ℝ)).const_sub 1).inv
        (by norm_num : (1 - (1 / 2 : ℝ)) ≠ 0) using 1; norm_num
    have hd2 : HasDerivAt (fun τ : ℝ ↦ Real.log (1 + τ)) (2 / 3) (1 / 2) := by
      convert ((hasDerivAt_id' (1 / 2 : ℝ)).const_add 1).log
        (by norm_num : (1 + (1 / 2 : ℝ)) ≠ 0) using 1; norm_num
    rw [((hd1.mul hd2).congr_of_eventuallyEq hev.symm).deriv]
    norm_num [show (1 - (1 / 2 : ℝ))⁻¹ = 2 by norm_num, show (1 + (1 / 2 : ℝ)) = 3 / 2 by norm_num]
  refine ⟨hK, hlog, ?_⟩
  rw [hderiv, hlog (1 / 2) (by norm_num)]
  have hlo := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
  have hhi := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
  norm_num at hlo hhi ⊢; nlinarith

/-! ### 7. Example `\ref{Solnmulti}` Primed Coefficients `√(p + 1)` vs `p` -/

/-- At `p = 2`, `D = 1`, `b = 1`, `ε = 0`, `C = 1`, `t₀ = 1`, `t = 1`, and `s = 0`, the rooted
ansatz `uHat` from `general_solution_multiplicative_nws_repaired` satisfies
`fourierMultiplicativeNWS (2 * 1) (2 * 1) 0 2 uHat 0 1`, whereas with the paper's stated
`√(p + 1) = √3` coefficient rescaling it fails `fourierMultiplicativeNWS (√3 * 1) (√3 * 1) 0 2`. -/
theorem counterexample_solnmulti_primed_coeffs :
    let f : ℝ → ℝ := fun τ ↦ (rootedMultiplicativeKernelH 1 1 0 1 1 2 τ) ^ (1 / (1 - (2 : ℝ)))
    let uHat : ℝ → ℝ → ℂ := fun s τ ↦ ((f τ * rootedHeatKernelFourier 1 2 s τ : ℝ) : ℂ)
    fourierMultiplicativeNWS (2 * 1) (2 * 1) 0 2 uHat 0 1 ∧
      ¬ fourierMultiplicativeNWS (Real.sqrt 3 * 1) (Real.sqrt 3 * 1) 0 2 uHat 0 1 := by
  intro f uHat
  have hh : 0 < rootedMultiplicativeKernelH 1 1 0 1 1 2 1 := by
    rw [rootedMultiplicativeKernelH_apply]; simp only [zero_mul, sub_zero, mul_one]; positivity
  have hrep := general_solution_multiplicative_nws_repaired (D := 1) (b := 1) (ε := 0) (C := 1)
    (t₀ := 1) (t := 1) zero_lt_one zero_lt_one zero_lt_one (le_refl 2) hh
  have hgood : fourierMultiplicativeNWS (2 * 1) (2 * 1) 0 2 uHat 0 1 := by
    simpa [f, uHat] using hrep.2.1
  refine ⟨hgood, fun hbad ↦ ?_⟩
  rw [fourierMultiplicativeNWS_iff] at hgood hbad
  rw [show (2 * π * (0 : ℝ)) ^ 2 = 0 by ring] at hgood hbad
  simp only [mul_zero, zero_add, Complex.ofReal_zero, zero_mul, sub_zero] at hgood hbad
  have hu_ne : uHat 0 1 ≠ 0 := Complex.ofReal_ne_zero.mpr <| mul_ne_zero
    (Real.rpow_pos_of_pos hh _).ne' (by rw [rootedHeatKernelFourier_apply]; positivity)
  have hdiff : ((Real.sqrt 3 - 2 : ℝ) : ℂ) * uHat 0 1 = 0 := by
    push_cast at hgood hbad ⊢; linear_combination hbad - hgood
  have hsqrt3 : Real.sqrt 3 = 2 := by
    linarith [Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hu_ne)]
  have hsq : Real.sqrt 3 ^ 2 = 2 ^ 2 := congrArg (· ^ 2) hsqrt3
  rw [Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq

/-! ### 8. Spatially Varying Linear Fisher and Quadratic Fisher Equations (Section 3.1) -/

private lemma fourierInv_eq_integral (g : ℝ → ℂ) (x : ℝ) :
    𝓕⁻ g x = ∫ s : ℝ, Complex.exp (((2 * π * x * s : ℝ) : ℂ) * Complex.I) * g s := by
  rw [Real.fourierInv_eq']; congr 1 with s
  rw [real_inner_comm, RCLike.inner_apply, conj_trivial, smul_eq_mul]; congr 2; push_cast; ring

private lemma fourierInv_zero (g : ℝ → ℂ) : 𝓕⁻ g 0 = ∫ s : ℝ, g s := by
  rw [fourierInv_eq_integral]; simp

private lemma hasDerivAt_fourierInv_space {g : ℝ → ℂ} (hg_cont : Continuous g)
    (hg_int : Integrable g volume)
    (hsg_int : Integrable (fun s : ℝ ↦ |2 * π * s| * ‖g s‖) volume) (x : ℝ) :
    HasDerivAt (𝓕⁻ g) (𝓕⁻ (fun s ↦ (((2 * π * s : ℝ) : ℂ) * Complex.I) * g s) x) x := by
  have hF_meas : ∀ᶠ ξ in 𝓝 x, AEStronglyMeasurable
      (fun s : ℝ ↦ Complex.exp (((2 * π * ξ * s : ℝ) : ℂ) * Complex.I) * g s) volume :=
    Eventually.of_forall fun ξ ↦
      ((Complex.continuous_exp.comp (by fun_prop)).mul hg_cont).aestronglyMeasurable
  have hF_int : Integrable
      (fun s : ℝ ↦ Complex.exp (((2 * π * x * s : ℝ) : ℂ) * Complex.I) * g s) volume :=
    hg_int.mono (((Complex.continuous_exp.comp (by fun_prop)).mul hg_cont).aestronglyMeasurable)
      (Eventually.of_forall fun s ↦ by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
  have hF'_meas : AEStronglyMeasurable (fun s : ℝ ↦
      Complex.exp (((2 * π * x * s : ℝ) : ℂ) * Complex.I) *
        ((((2 * π * s : ℝ) : ℂ) * Complex.I) * g s)) volume :=
    ((Complex.continuous_exp.comp (by fun_prop)).mul
      ((by fun_prop : Continuous (fun s : ℝ ↦ ((2 * π * s : ℝ) : ℂ) * Complex.I)).mul
        hg_cont)).aestronglyMeasurable
  have hbound : ∀ᵐ s ∂volume, ∀ ξ ∈ (Set.univ : Set ℝ),
      ‖Complex.exp (((2 * π * ξ * s : ℝ) : ℂ) * Complex.I) *
        ((((2 * π * s : ℝ) : ℂ) * Complex.I) * g s)‖ ≤ |2 * π * s| * ‖g s‖ :=
    Eventually.of_forall fun s ξ _ ↦ by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
        Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
  have hdiff : ∀ᵐ s ∂volume, ∀ ξ ∈ (Set.univ : Set ℝ),
      HasDerivAt (fun z : ℝ ↦ Complex.exp (((2 * π * z * s : ℝ) : ℂ) * Complex.I) * g s)
        (Complex.exp (((2 * π * ξ * s : ℝ) : ℂ) * Complex.I) *
          ((((2 * π * s : ℝ) : ℂ) * Complex.I) * g s)) ξ :=
    Eventually.of_forall fun s ξ _ ↦ by
      have hexp : HasDerivAt (fun z : ℝ ↦ Complex.exp (((2 * π * z * s : ℝ) : ℂ) * Complex.I))
          (Complex.exp (((2 * π * ξ * s : ℝ) : ℂ) * Complex.I) *
            (((2 * π * s : ℝ) : ℂ) * Complex.I)) ξ := by
        convert (((hasDerivAt_id ξ).ofReal_comp).const_mul
          (((2 * π * s : ℝ) : ℂ) * Complex.I)).cexp using 1
        · ext z; congr 1; simp only [id_eq]; push_cast; ring
        · simp only [id_eq]; push_cast; ring
      exact (hexp.mul_const (g s)).congr_deriv (by ring)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le univ_mem hF_meas hF_int
    hF'_meas hbound hsg_int hdiff).2
  rw [show (fun ξ : ℝ ↦ ∫ s : ℝ, Complex.exp (((2 * π * ξ * s : ℝ) : ℂ) * Complex.I) * g s) =
      𝓕⁻ g from funext fun ξ ↦ (fourierInv_eq_integral g ξ).symm, ← fourierInv_eq_integral] at hd
  exact hd

private lemma fisher_spatial_bound {s τ : ℝ} (hτ : τ ∈ Set.Icc (1 / 2 : ℝ) (3 / 2)) :
    ((2 * π * s) ^ 2 + 1) * (heatKernelFourier 1 s τ * Real.exp (τ * Real.exp (-π * s ^ 2))) ≤
      5 * Real.exp (3 / 2) * Real.exp (-π ^ 2 * s ^ 2) := by
  have h1 : π ^ 2 * s ^ 2 * Real.exp (-π ^ 2 * s ^ 2) ≤ 1 := by
    have hle : π ^ 2 * s ^ 2 * Real.exp (-π ^ 2 * s ^ 2) ≤
        Real.exp (π ^ 2 * s ^ 2) * Real.exp (-π ^ 2 * s ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (π ^ 2 * s ^ 2)])
        (Real.exp_nonneg _)
    rwa [← Real.exp_add, show π ^ 2 * s ^ 2 + -π ^ 2 * s ^ 2 = 0 by ring, Real.exp_zero] at hle
  have h2 : Real.exp (-π ^ 2 * s ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg π, sq_nonneg s])
  have hpoly : ((2 * π * s) ^ 2 + 1) * Real.exp (-2 * π ^ 2 * s ^ 2) ≤
      5 * Real.exp (-π ^ 2 * s ^ 2) := by
    have hexp : Real.exp (-2 * π ^ 2 * s ^ 2) =
        Real.exp (-π ^ 2 * s ^ 2) * Real.exp (-π ^ 2 * s ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp]; nlinarith [Real.exp_pos (-π ^ 2 * s ^ 2)]
  have hg : heatKernelFourier 1 s τ ≤ Real.exp (-2 * π ^ 2 * s ^ 2) := by
    rw [heatKernelFourier_apply, Real.exp_le_exp]; nlinarith [hτ.1, sq_nonneg (π * s)]
  have hF : Real.exp (τ * Real.exp (-π * s ^ 2)) ≤ Real.exp (3 / 2) := by
    rw [Real.exp_le_exp]
    have he : Real.exp (-π * s ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg s])
    nlinarith [hτ.2, Real.exp_pos (-π * s ^ 2)]
  calc ((2 * π * s) ^ 2 + 1) * (heatKernelFourier 1 s τ * Real.exp (τ * Real.exp (-π * s ^ 2)))
    _ ≤ ((2 * π * s) ^ 2 + 1) * (Real.exp (-2 * π ^ 2 * s ^ 2) * Real.exp (3 / 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hg hF (Real.exp_nonneg _) (Real.exp_nonneg _))
          (by positivity)
    _ ≤ 5 * Real.exp (3 / 2) * Real.exp (-π ^ 2 * s ^ 2) := by nlinarith [Real.exp_pos (3 / 2)]

private lemma iteratedConv_pos_of_le_heatKernel {φ : ℝ → ℝ} (hcont : Continuous φ)
    (hnonneg : ∀ σ, 0 ≤ φ σ) (hpos0 : 0 < φ 0) (hle : ∀ σ, φ σ ≤ heatKernelFourier 1 σ 1) :
    0 < (iteratedConv 1 (fun σ ↦ (φ σ : ℂ)) 0).re := by
  have hconv_eq : iteratedConv 1 (fun σ ↦ (φ σ : ℂ)) 0 = ((∫ y : ℝ, φ y * φ (-y) : ℝ) : ℂ) := by
    rw [iteratedConv_succ, iteratedConv_zero, MeasureTheory.convolution_def]
    simp only [ContinuousLinearMap.mul_apply', zero_sub, ← Complex.ofReal_mul,
      integral_complex_ofReal]
  have hg_eq : (fun y : ℝ ↦ heatKernelFourier 1 y 1 * heatKernelFourier 1 (-y) 1) =
      fun y : ℝ ↦ Real.exp (-(8 * π ^ 2) * y ^ 2) := by
    ext y; rw [heatKernelFourier_apply, heatKernelFourier_apply, ← Real.exp_add]; congr 1; ring
  have hφ_int : Integrable (fun y : ℝ ↦ φ y * φ (-y)) volume := by
    have hg_int : Integrable (fun y : ℝ ↦ heatKernelFourier 1 y 1 * heatKernelFourier 1 (-y) 1)
        volume := by rw [hg_eq]; exact integrable_exp_neg_mul_sq (by positivity)
    refine hg_int.mono' ((hcont.mul (hcont.comp continuous_neg)).aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hnonneg y) (hnonneg (-y)))]
    exact mul_le_mul (hle y) (hle (-y)) (hnonneg (-y)) (heatKernelFourier_pos _ _ _).le
  rw [hconv_eq, Complex.ofReal_re]
  exact (MeasureTheory.integral_pos_iff_support_of_nonneg
    (fun y ↦ mul_nonneg (hnonneg y) (hnonneg (-y))) hφ_int).mpr
    ((isOpen_compl_singleton.preimage (hcont.mul (hcont.comp continuous_neg))).measure_pos
      volume ⟨0, by simp [hpos0.ne']⟩)

/-- For `D = 1`, `ε = 1`, `t = 1`, and Gaussian spatial weight `w x = Real.exp (-π * x ^ 2)`, the
Section 3.1 ansatz `u x τ = 𝓕⁻ (fun s ↦ (heatKernelFourier 1 s τ * Real.exp (τ * w s) : ℂ)) x`
fails `∂_t u - ∂_x^2 u - w(x) u = 0` at `t = 1` (already at `x = 0`). -/
theorem counterexample_fisher_spatial_weight :
    let w : ℝ → ℝ := fun x ↦ Real.exp (-π * x ^ 2)
    let F : ℝ → ℝ → ℝ := fun s τ ↦ Real.exp (τ * Real.exp (-π * s ^ 2))
    let uHat : ℝ → ℝ → ℝ := fun s τ ↦ heatKernelFourier 1 s τ * F s τ
    let u : ℝ → ℝ → ℂ := fun x τ ↦ 𝓕⁻ (fun s ↦ (uHat s τ : ℂ)) x
    ¬ ∀ x : ℝ, deriv (fun τ ↦ u x τ) 1 - deriv (deriv (fun ξ ↦ u ξ 1)) x -
        (w x : ℂ) * u x 1 = 0 := by
  intro w F uHat u hpde
  let B : ℝ → ℝ := fun s ↦ 5 * Real.exp (3 / 2) * Real.exp (-π ^ 2 * s ^ 2)
  have hB_int : Integrable B volume :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < π ^ 2)).const_mul _
  have hu_pos : ∀ s τ, 0 < uHat s τ :=
    fun s τ ↦ mul_pos (heatKernelFourier_pos _ _ _) (Real.exp_pos _)
  have hu_cont : ∀ τ, Continuous (fun s : ℝ ↦ uHat s τ) := fun τ ↦ by
    dsimp only [uHat, F]; simp_rw [heatKernelFourier_apply]; fun_prop
  have huc_cont : ∀ τ, Continuous (fun s : ℝ ↦ (uHat s τ : ℂ)) :=
    fun τ ↦ Complex.continuous_ofReal.comp (hu_cont τ)
  have hint_c : ∀ c : ℝ → ℝ, Continuous c → (∀ s, |c s| ≤ (2 * π * s) ^ 2 + 1) →
      Integrable (fun s : ℝ ↦ c s * uHat s 1) volume := fun c hc hcb ↦ by
    refine hB_int.mono' (hc.mul (hu_cont 1)).aestronglyMeasurable (Eventually.of_forall fun s ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hu_pos s 1)]
    exact (mul_le_mul_of_nonneg_right (hcb s) (hu_pos s 1).le).trans
      (fisher_spatial_bound ⟨by norm_num, by norm_num⟩)
  have hu1_r_int : Integrable (fun s : ℝ ↦ uHat s 1) volume := by
    simpa using hint_c (fun _ ↦ 1) continuous_const fun s ↦ by
      rw [abs_one]; linarith [sq_nonneg (2 * π * s)]
  have hu1_int : Integrable (fun s : ℝ ↦ (uHat s 1 : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp hu1_r_int
  have hs1_int : Integrable (fun s : ℝ ↦ |2 * π * s| * ‖(uHat s 1 : ℂ)‖) volume :=
    (hint_c (fun s ↦ |2 * π * s|) (by fun_prop) fun s ↦ by
      rw [abs_abs]; nlinarith [sq_nonneg (|2 * π * s| - 1), sq_abs (2 * π * s)]).congr
        (Eventually.of_forall fun s ↦ by
          simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hu_pos s 1)])
  have hs2_int : Integrable
      (fun s : ℝ ↦ |2 * π * s| * ‖(((2 * π * s : ℝ) : ℂ) * Complex.I) * (uHat s 1 : ℂ)‖)
      volume :=
    (hint_c (fun s ↦ (2 * π * s) ^ 2) (by fun_prop) fun s ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]; linarith).congr (Eventually.of_forall fun s ↦ by
      dsimp only
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hu_pos s 1), ← mul_assoc (|2 * π * s|),
        ← sq, sq_abs])
  have hcoef_bd : ∀ s : ℝ, |-(2 * π * s) ^ 2 + Real.exp (-π * s ^ 2)| ≤ (2 * π * s) ^ 2 + 1 :=
    fun s ↦ (abs_add_le _ _).trans (by
      have hexp1 : Real.exp (-π * s ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg s])
      rw [abs_neg, abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.exp_pos _)]; linarith)
  have hu0 : ∀ τ, u 0 τ = ((∫ s : ℝ, uHat s τ : ℝ) : ℂ) := fun τ ↦ by
    dsimp only [u]; rw [fourierInv_zero, integral_complex_ofReal]
  let g' : ℝ → ℝ → ℝ := fun s τ ↦ (-(2 * π * s) ^ 2 + Real.exp (-π * s ^ 2)) * uHat s τ
  have hd_t0 : deriv (fun τ ↦ u 0 τ) 1 = ((∫ s : ℝ, g' s 1 : ℝ) : ℂ) := by
    have hg'_cont : Continuous (fun s ↦ g' s 1) :=
      ((by fun_prop : Continuous fun s : ℝ ↦ -(2 * π * s) ^ 2 + Real.exp (-π * s ^ 2)).mul
        (hu_cont 1))
    have hdiff : ∀ᵐ s ∂volume, ∀ τ ∈ Set.Icc (1 / 2 : ℝ) (3 / 2),
        HasDerivAt (fun θ ↦ uHat s θ) (g' s τ) τ :=
      Eventually.of_forall fun s τ _ ↦ by
        have hF_d : HasDerivAt (fun θ ↦ F s θ) (Real.exp (-π * s ^ 2) * F s τ) τ := by
          convert ((hasDerivAt_id' τ).mul_const (Real.exp (-π * s ^ 2))).exp using 1
          dsimp only [F]; ring
        convert (hasDerivAt_heatKernelFourier_t 1 s τ).mul hF_d using 1
        dsimp only [uHat, g']; ring
    have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Icc_mem_nhds (a := (1 / 2 : ℝ)) (b := (3 / 2 : ℝ)) (by norm_num) (by norm_num))
      (Eventually.of_forall fun τ ↦ (hu_cont τ).aestronglyMeasurable) hu1_r_int
      hg'_cont.aestronglyMeasurable
      (Eventually.of_forall fun s τ hτ ↦ by
        dsimp only [g']; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hu_pos s τ)]
        exact (mul_le_mul_of_nonneg_right (hcoef_bd s) (hu_pos s τ).le).trans
          (fisher_spatial_bound hτ))
      hB_int hdiff).2
    rw [funext hu0, (hd.ofReal_comp).deriv]
  have hd_xx0 : deriv (deriv (fun ξ ↦ u ξ 1)) 0 =
      ((∫ s : ℝ, -((2 * π * s) ^ 2 * uHat s 1) : ℝ) : ℂ) := by
    have hc1 : Continuous
        (fun s : ℝ ↦ (((2 * π * s : ℝ) : ℂ) * Complex.I) * (uHat s 1 : ℂ)) :=
      ((Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const).mul (huc_cont 1)
    have hi1 : Integrable
        (fun s : ℝ ↦ (((2 * π * s : ℝ) : ℂ) * Complex.I) * (uHat s 1 : ℂ)) volume :=
      hs1_int.mono' hc1.aestronglyMeasurable (Eventually.of_forall fun s ↦ by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs])
    rw [show deriv (fun ξ ↦ u ξ 1) =
        𝓕⁻ (fun s ↦ (((2 * π * s : ℝ) : ℂ) * Complex.I) * (uHat s 1 : ℂ)) from
      funext fun ξ ↦ (hasDerivAt_fourierInv_space (huc_cont 1) hu1_int hs1_int ξ).deriv,
      (hasDerivAt_fourierInv_space hc1 hi1 hs2_int 0).deriv, fourierInv_zero]
    simp_rw [show ∀ s : ℝ, (((2 * π * s : ℝ) : ℂ) * Complex.I) *
        ((((2 * π * s : ℝ) : ℂ) * Complex.I) * (uHat s 1 : ℂ)) =
        ((-((2 * π * s) ^ 2 * uHat s 1) : ℝ) : ℂ) by
      intro s; push_cast
      linear_combination ((2 * π * (s : ℂ)) ^ 2 * (uHat s 1 : ℂ)) * Complex.I_sq,
      integral_complex_ofReal]
  have h0 := hpde 0
  rw [hd_t0, hd_xx0, hu0 1, show w 0 = 1 by simp [w], Complex.ofReal_one, one_mul,
    ← Complex.ofReal_sub, ← Complex.ofReal_sub] at h0
  have h0r := Complex.ofReal_eq_zero.mp h0
  have hint_a : Integrable (fun s : ℝ ↦ g' s 1) volume := hint_c _ (by fun_prop) hcoef_bd
  have hint_b : Integrable (fun s : ℝ ↦ -((2 * π * s) ^ 2 * uHat s 1)) volume := by
    simpa [neg_mul] using hint_c (fun s ↦ -(2 * π * s) ^ 2) (by fun_prop) fun s ↦ by
      rw [abs_neg, abs_of_nonneg (sq_nonneg _)]; linarith
  have hint_sub : Integrable (fun s : ℝ ↦ g' s 1 - -((2 * π * s) ^ 2 * uHat s 1)) volume :=
    hint_a.sub hint_b
  let diff : ℝ → ℝ := fun s ↦ (1 - Real.exp (-π * s ^ 2)) * uHat s 1
  have hdiff_eq : diff = fun s ↦ uHat s 1 - (g' s 1 - -((2 * π * s) ^ 2 * uHat s 1)) :=
    funext fun s ↦ by dsimp only [diff, g']; ring
  have hdiff_zero : ∫ s : ℝ, diff s = 0 := by
    rw [hdiff_eq, integral_sub hu1_r_int hint_sub, integral_sub hint_a hint_b]; linarith
  have hint_pos : 0 < ∫ s : ℝ, diff s :=
    (MeasureTheory.integral_pos_iff_support_of_nonneg
      (fun s ↦ mul_nonneg (sub_nonneg.mpr <|
        Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg s])) (hu_pos s 1).le)
      (by change Integrable diff volume; rw [hdiff_eq]; exact hu1_r_int.sub hint_sub)).mpr
      ((isOpen_compl_singleton.preimage
        ((continuous_const.sub (Real.continuous_exp.comp (by fun_prop))).mul
          (hu_cont 1))).measure_pos volume ⟨1, (mul_pos (sub_pos.mpr <|
            Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])) (hu_pos 1 1)).ne'⟩)
  linarith

/-- For the quadratic Fisher equation `∂_t u = ∂_x^2 u + u^2` (`D = 1`, `ε = 1`, `p = 2`, unit
weight) at `s = 0`, `t = 1`, the Section 3.1 formula fails under both the distributional reading
`g ⋆ δ = g` and the literal constant-frequency reading `(g ⋆ 1)(s, τ) = (√(4 * π * τ))⁻¹`: in
both readings, the Fourier PDE left-hand side has strictly negative real part while the `2`-fold
convolution right-hand side has strictly positive real part. -/
theorem counterexample_fisher_quadratic :
    let h₁ : ℝ → ℝ → ℝ := fun s τ ↦ Real.exp (∫ u in (0 : ℝ)..τ, heatKernelFourier 1 s u)
    let uHat₁ : ℝ → ℝ → ℂ := fun s τ ↦ ((heatKernelFourier 1 s τ * (h₁ s τ)⁻¹ : ℝ) : ℂ)
    let c : ℝ → ℝ := fun τ ↦ 2 * (√(4 * π))⁻¹ * √τ
    let uHat₂ : ℝ → ℝ → ℂ := fun s τ ↦ ((heatKernelFourier 1 s τ * Real.exp (-c τ) : ℝ) : ℂ)
    (deriv (fun τ ↦ uHat₁ 0 τ) 1 + ((1 * (2 * π * 0) ^ 2 : ℝ) : ℂ) * uHat₁ 0 1 =
        -((Real.exp (-1) : ℝ) : ℂ)) ∧
      (0 < (iteratedConv 1 (fun σ ↦ uHat₁ σ 1) 0).re) ∧
      (deriv (fun τ ↦ uHat₁ 0 τ) 1 + ((1 * (2 * π * 0) ^ 2 : ℝ) : ℂ) * uHat₁ 0 1 -
        iteratedConv 1 (fun σ ↦ uHat₁ σ 1) 0 ≠ 0) ∧
      (∀ τ : ℝ, 0 < τ → (∫ σ : ℝ, heatKernelFourier 1 σ τ) = (√(4 * π * τ))⁻¹) ∧
      (∀ t : ℝ, 0 ≤ t → (∫ τ in (0 : ℝ)..t, (√(4 * π * τ))⁻¹) = c t) ∧
      ((deriv (fun τ ↦ uHat₂ 0 τ) 1).re < 0) ∧
      (0 < (iteratedConv 1 (fun σ ↦ uHat₂ σ 1) 0).re) ∧
      (deriv (fun τ ↦ uHat₂ 0 τ) 1 + ((1 * (2 * π * 0) ^ 2 : ℝ) : ℂ) * uHat₂ 0 1 -
        iteratedConv 1 (fun σ ↦ uHat₂ σ 1) 0 ≠ 0) := by
  intro h₁ uHat₁ c uHat₂
  have hd1 : deriv (fun τ ↦ uHat₁ 0 τ) 1 + ((1 * (2 * π * 0) ^ 2 : ℝ) : ℂ) * uHat₁ 0 1 =
      -((Real.exp (-1) : ℝ) : ℂ) := by
    have hd : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ)) (-Real.exp (-1)) 1 := by
      simpa using (hasDerivAt_neg (1 : ℝ)).exp
    rw [show (fun τ : ℝ ↦ uHat₁ 0 τ) = fun τ : ℝ ↦ (Real.exp (-τ) : ℂ) from
      funext fun τ ↦ by dsimp only [uHat₁, h₁]; simp [Real.exp_neg], (hd.ofReal_comp).deriv]
    simp
  have h1_le : ∀ σ : ℝ, (h₁ σ 1)⁻¹ ≤ 1 := fun σ ↦ by
    dsimp only [h₁]
    have hi_ge : 0 ≤ ∫ u in (0 : ℝ)..1, heatKernelFourier 1 σ u :=
      intervalIntegral.integral_nonneg zero_le_one fun u _ ↦ (heatKernelFourier_pos _ _ _).le
    rw [← Real.exp_neg, Real.exp_le_one_iff]; linarith
  have hconv1_pos : 0 < (iteratedConv 1 (fun σ ↦ uHat₁ σ 1) 0).re := by
    refine iteratedConv_pos_of_le_heatKernel ?_ (fun σ ↦ mul_nonneg (heatKernelFourier_pos _ _ _).le
      (by dsimp only [h₁]; positivity))
      (mul_pos (heatKernelFourier_pos _ _ _) (by dsimp only [h₁]; positivity))
      (fun σ ↦ mul_le_of_le_one_right (heatKernelFourier_pos _ _ _).le (h1_le σ))
    have hh_cont : Continuous (fun σ : ℝ ↦ h₁ σ 1) := by
      dsimp only [h₁]
      refine Real.continuous_exp.comp
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun σ u ↦ heatKernelFourier 1 σ u) ?_ 0 1)
      simp_rw [heatKernelFourier_apply]; fun_prop
    exact (by simp_rw [heatKernelFourier_apply]; fun_prop :
      Continuous (fun σ : ℝ ↦ heatKernelFourier 1 σ 1)).mul
        (hh_cont.inv₀ fun _ ↦ Real.exp_ne_zero _)
  have hne1 : deriv (fun τ ↦ uHat₁ 0 τ) 1 + ((1 * (2 * π * 0) ^ 2 : ℝ) : ℂ) * uHat₁ 0 1 -
      iteratedConv 1 (fun σ ↦ uHat₁ σ 1) 0 ≠ 0 := fun h ↦ by
    have hre := congr_arg Complex.re (sub_eq_zero.mp h)
    rw [hd1, Complex.neg_re, Complex.ofReal_re] at hre; linarith [Real.exp_pos (-1)]
  have hconst_int : ∀ τ : ℝ, 0 < τ → (∫ σ : ℝ, heatKernelFourier 1 σ τ) = (√(4 * π * τ))⁻¹ :=
    fun τ hτ ↦ by
      rw [show (fun σ : ℝ ↦ heatKernelFourier 1 σ τ) =
          fun σ : ℝ ↦ Real.exp (-(4 * π ^ 2 * τ) * σ ^ 2) from
        funext fun σ ↦ by rw [heatKernelFourier_apply]; congr 1; ring,
        integral_gaussian (4 * π ^ 2 * τ)]
      have hpi : π ≠ 0 := Real.pi_ne_zero
      rw [show π / (4 * π ^ 2 * τ) = (4 * π * τ)⁻¹ by field_simp, Real.sqrt_inv]
  have hc_int : ∀ t : ℝ, 0 ≤ t → (∫ τ in (0 : ℝ)..t, (√(4 * π * τ))⁻¹) = c t := fun t ht ↦ by
    have hfun : EqOn (fun τ : ℝ ↦ (√(4 * π * τ))⁻¹)
        (fun τ : ℝ ↦ (√(4 * π))⁻¹ * τ ^ (-1 / 2 : ℝ)) (Set.uIcc 0 t) := fun τ hτ ↦ by
      have hτ0 : 0 ≤ τ := (Set.uIcc_of_le ht ▸ hτ).1
      dsimp only
      rw [Real.sqrt_mul (by positivity), mul_inv, mul_comm, Real.sqrt_eq_rpow, ← Real.rpow_neg hτ0]
      norm_num; ring
    rw [intervalIntegral.integral_congr hfun, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -1 / 2)),
      show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.zero_rpow (by norm_num), sub_zero,
      ← Real.sqrt_eq_rpow]
    dsimp only [c]; ring
  have hd2_re : (deriv (fun τ ↦ uHat₂ 0 τ) 1).re < 0 := by
    have hc_d : HasDerivAt c ((√(4 * π))⁻¹) 1 := by
      convert (Real.hasDerivAt_sqrt one_ne_zero).const_mul (2 * (√(4 * π))⁻¹) using 1
      rw [Real.sqrt_one]; ring
    have hexp_d : HasDerivAt (fun τ ↦ Real.exp (-c τ)) (-((√(4 * π))⁻¹ * Real.exp (-c 1))) 1 := by
      convert hc_d.neg.exp using 1; dsimp only [Pi.neg_apply]; ring
    rw [show (fun τ : ℝ ↦ uHat₂ 0 τ) = fun τ : ℝ ↦ (Real.exp (-c τ) : ℂ) from
      funext fun τ ↦ by dsimp only [uHat₂]; simp, (hexp_d.ofReal_comp).deriv, Complex.ofReal_re]
    linarith [show 0 < (√(4 * π))⁻¹ * Real.exp (-c 1) by positivity]
  have hconv2_pos : 0 < (iteratedConv 1 (fun σ ↦ uHat₂ σ 1) 0).re :=
    iteratedConv_pos_of_le_heatKernel
      ((by simp_rw [heatKernelFourier_apply]; fun_prop :
        Continuous (fun σ : ℝ ↦ heatKernelFourier 1 σ 1)).mul continuous_const)
      (fun σ ↦ mul_nonneg (heatKernelFourier_pos _ _ _).le (Real.exp_nonneg _))
      (mul_pos (heatKernelFourier_pos _ _ _) (Real.exp_pos _))
      (fun σ ↦ mul_le_of_le_one_right (heatKernelFourier_pos _ _ _).le
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by dsimp only [c]; positivity))))
  have hne2 : deriv (fun τ ↦ uHat₂ 0 τ) 1 + ((1 * (2 * π * 0) ^ 2 : ℝ) : ℂ) * uHat₂ 0 1 -
      iteratedConv 1 (fun σ ↦ uHat₂ σ 1) 0 ≠ 0 := fun h ↦ by
    have hre := congr_arg Complex.re (sub_eq_zero.mp h)
    rw [show ((1 * (2 * π * 0) ^ 2 : ℝ) : ℂ) * uHat₂ 0 1 = 0 by simp, add_zero] at hre; linarith
  exact ⟨hd1, hconv1_pos, hne1, hconst_int, hc_int, hd2_re, hconv2_pos, hne2⟩

end Extensions

end

end Papers.arxiv_2008_01726
