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
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The Multiplicative Newell–Whitehead–Segel Equation and Fisher's Equation

Formalization of Section 3 and Section 3.1 of Luisiana X. Cundin, *General Solution For
Generalised Newell-Whitehead-Segel Equations* (`arXiv:2008.01726v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2008_01726.fourier_rootedHeatKernel`,
  `Papers.arxiv_2008_01726.iteratedConv_rootedHeatKernelFourier`, and
  `Papers.arxiv_2008_01726.iteratedConv_heatKernelFourier`: Fourier transform of $G'(x, t)$ and
  iterated Gaussian convolution identities.
- `Papers.arxiv_2008_01726.hasDerivAt_rootedHeatKernelFourier_t`,
  `Papers.arxiv_2008_01726.rooted_fourier_linear_part_cancel`,
  `Papers.arxiv_2008_01726.hasDerivAt_rooted_bernoulli_lowerIncompleteGamma`,
  `Papers.arxiv_2008_01726.rooted_bernoulli_integral_eq_lowerIncompleteGamma`, and
  `Papers.arxiv_2008_01726.rooted_bernoulli_not_intervalIntegrable_of_three_le`: $n$-th root
  Fourier ODE reduction and incomplete gamma evaluation ($p^2 < 2(p + 1)$ vs $p \ge 3$).
- `Papers.arxiv_2008_01726.fourierMultiplicativeNWS`,
  `Papers.arxiv_2008_01726.rootedMultiplicativeKernelH`,
  `Papers.arxiv_2008_01726.unrootedMultiplicativeKernelH`,
  `Papers.arxiv_2008_01726.general_solution_multiplicative_nws_repaired`,
  `Papers.arxiv_2008_01726.general_solution_multiplicative_nws_cor_repaired`,
  `Papers.arxiv_2008_01726.fisher_multiplicative_constant_solution`, and
  `Papers.arxiv_2008_01726.fisher_multiplicative_time_dependent_solution`: Repaired zero-mode
  solutions (Example `\ref{Solnmulti}`, Corollary `\ref{alter}`) and Fisher's equation.

## Source correspondence & errata

Corresponds to `2020_Cundin_Gen_Soln_nonlinear_parabolic_pub.tex`
(`arXiv:2008.01726v1`), Section 3 and Section 3.1 (pp. 11–16); repairs the Section 3
discrepancies recorded in `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2008_01726

open MeasureTheory Real Set Filter
open scoped FourierTransform Topology

public section

/-! ### Section 3: Rooted Green's Kernel and Iterated Gaussian Convolutions -/

private theorem integral_complex_ofReal (f : ℝ → ℝ) :
    (∫ x : ℝ, (f x : ℂ)) = ((∫ x : ℝ, f x : ℝ) : ℂ) := integral_ofReal

private theorem rootedHeatKernel_one (D x t : ℝ) :
    rootedHeatKernel D 1 x t = heatKernel D x t := by rw [rootedHeatKernel_apply]; simp

private theorem rootedHeatKernel_eq_rpow_mul_exp {D t : ℝ} (hD : 0 < D) (ht : 0 < t)
    (n : ℕ) (x : ℝ) : rootedHeatKernel D n x t =
      (4 * π * D * t) ^ (-(1 : ℝ) / (2 * (n : ℝ))) * Real.exp (-x ^ 2 / (4 * (n : ℝ) * D * t)) := by
  have h4 : 0 < 4 * π * D * t := by positivity
  rw [rootedHeatKernel_apply, heatKernel_apply, Real.mul_rpow (by positivity) (Real.exp_nonneg _),
    Real.sqrt_eq_rpow, ← Real.rpow_neg h4.le, ← Real.rpow_mul h4.le, ← Real.exp_mul]
  congr 2 <;> ring

private theorem fourier_const_mul_apply (c : ℂ) (g : ℝ → ℂ) (s : ℝ) :
    𝓕 (fun x : ℝ ↦ c * g x) s = c * 𝓕 g s := by
  rw [Real.fourier_real_eq, Real.fourier_real_eq, ← MeasureTheory.integral_const_mul]
  congr 1 with x; rw [Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul]; ring

/-- Spatial Fourier transform of the $n$-th root Green's kernel $G'(x, t)$ ($D, t > 0$, $n \ge 1$).
-/
theorem fourier_rootedHeatKernel {D t : ℝ} (hD : 0 < D) (ht : 0 < t) {n : ℕ} (hn : 1 ≤ n)
    (s : ℝ) : 𝓕 (fun x : ℝ ↦ (rootedHeatKernel D n x t : ℂ)) s =
      (rootedHeatKernelFourier D n s t : ℂ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.succ_le_iff.mp hn
  have h4 : 0 < 4 * π * D * t := by positivity
  let b : ℝ := (4 * π * (n : ℝ) * D * t)⁻¹
  have hb : 0 < b := by positivity
  have hfun : (fun x : ℝ ↦ (rootedHeatKernel D n x t : ℂ)) = fun x : ℝ ↦
      (((4 * π * D * t) ^ (-(1 : ℝ) / (2 * (n : ℝ))) : ℝ) : ℂ) *
        Complex.exp (-π * (b : ℂ) * (x : ℂ) ^ 2) := by
    ext x; rw [rootedHeatKernel_eq_rpow_mul_exp hD ht n x, Complex.ofReal_mul, Complex.ofReal_exp]
    congr 2; simp only [b]; push_cast
    have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
    have : ((n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn_pos.ne'
    have : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD.ne'
    have : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    field_simp
  rw [hfun, fourier_const_mul_apply,
    congr_fun (fourier_gaussian_pi (b := (b : ℂ)) (by simpa using hb)) s,
    show (b : ℂ) ^ (1 / 2 : ℂ) = ((√b : ℝ) : ℂ) by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow hb.le (1 / 2 : ℝ), ← Real.sqrt_eq_rpow],
    show Complex.exp (-π / (b : ℂ) * (s : ℂ) ^ 2) =
        ((Real.exp (-D * (2 * π * s) ^ 2 * (n : ℝ) * t) : ℝ) : ℂ) by
      rw [Complex.ofReal_exp]; congr 1; simp only [b]; push_cast
      have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero; field_simp; ring,
    one_div, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1; rw [rootedHeatKernelFourier_apply]
  have hsqrt_b : (√b)⁻¹ = √(n : ℝ) * (4 * π * D * t) ^ ((1 : ℝ) / 2) := by
    simp only [b]; rw [Real.sqrt_inv, inv_inv,
      show 4 * π * (n : ℝ) * D * t = (n : ℝ) * (4 * π * D * t) by ring,
      Real.sqrt_mul hn_pos.le, Real.sqrt_eq_rpow (4 * π * D * t)]
  rw [← mul_assoc, hsqrt_b, show (4 * π * D * t) ^ (-(1 : ℝ) / (2 * (n : ℝ))) *
      (√(n : ℝ) * (4 * π * D * t) ^ ((1 : ℝ) / 2)) = √(n : ℝ) *
      ((4 * π * D * t) ^ (-(1 : ℝ) / (2 * (n : ℝ))) * (4 * π * D * t) ^ ((1 : ℝ) / 2)) by ring,
    ← Real.rpow_add h4, show -(1 : ℝ) / (2 * (n : ℝ)) + (1 : ℝ) / 2 =
      -((1 - (n : ℝ)) / (2 * (n : ℝ))) by have : (n : ℝ) ≠ 0 := hn_pos.ne'; field_simp; ring,
    Real.rpow_neg h4.le]; ring

private theorem gaussian_conv_eq {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (c₁ c₂ s : ℝ) :
    MeasureTheory.convolution (fun x : ℝ ↦ ((c₁ * Real.exp (-a₁ * x ^ 2) : ℝ) : ℂ))
        (fun x : ℝ ↦ ((c₂ * Real.exp (-a₂ * x ^ 2) : ℝ) : ℂ))
        (ContinuousLinearMap.mul ℝ ℂ) MeasureTheory.volume s =
      ((c₁ * c₂ * √(π / (a₁ + a₂)) * Real.exp (-(a₁ * a₂ / (a₁ + a₂)) * s ^ 2) : ℝ) : ℂ) := by
  have ha12 : 0 < a₁ + a₂ := add_pos ha₁ ha₂
  rw [MeasureTheory.convolution_def, show (fun t : ℝ ↦ ContinuousLinearMap.mul ℝ ℂ
      ((c₁ * Real.exp (-a₁ * t ^ 2) : ℝ) : ℂ) ((c₂ * Real.exp (-a₂ * (s - t) ^ 2) : ℝ) : ℂ)) =
      fun t : ℝ ↦ (((c₁ * c₂ * Real.exp (-(a₁ * a₂ / (a₁ + a₂)) * s ^ 2)) *
        Real.exp (-(a₁ + a₂) * (t + (-a₂ * s / (a₁ + a₂))) ^ 2) : ℝ) : ℂ) by
    ext x; simp only [ContinuousLinearMap.mul_apply']; norm_cast
    rw [show c₁ * Real.exp (-a₁ * x ^ 2) * (c₂ * Real.exp (-a₂ * (s - x) ^ 2)) =
      c₁ * c₂ * (Real.exp (-a₁ * x ^ 2) * Real.exp (-a₂ * (s - x) ^ 2)) by ring,
      mul_assoc (c₁ * c₂), ← Real.exp_add, ← Real.exp_add]
    congr 2; have : a₁ + a₂ ≠ 0 := ha12.ne'; field_simp; ring, integral_complex_ofReal]; congr 1
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add_right_eq_self
    (fun x : ℝ ↦ Real.exp (-(a₁ + a₂) * x ^ 2)) (-a₂ * s / (a₁ + a₂)),
    integral_gaussian (a₁ + a₂)]; ring

private theorem iteratedConv_gaussian_eq {a : ℝ} (ha : 0 < a) (c : ℝ) :
    ∀ (k : ℕ) (s : ℝ), iteratedConv k (fun x : ℝ ↦ ((c * Real.exp (-a * x ^ 2) : ℝ) : ℂ)) s =
      ((c ^ (k + 1) / √((k : ℝ) + 1) * (√(π / a)) ^ k *
        Real.exp (-(a / ((k : ℝ) + 1)) * s ^ 2) : ℝ) : ℂ)
  | 0, s => by simp
  | k + 1, s => by
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hk2 : (0 : ℝ) < (k : ℝ) + 1 + 1 := by positivity
      rw [iteratedConv_succ, funext (iteratedConv_gaussian_eq ha c k),
        gaussian_conv_eq (div_pos ha hk1) ha]; congr 1
      have ha0 : a ≠ 0 := ha.ne'; have hk10 : (k : ℝ) + 1 ≠ 0 := hk1.ne'
      have hk20 : (k : ℝ) + 1 + 1 ≠ 0 := hk2.ne'
      rw [show a / ((k : ℝ) + 1) * a / (a / ((k : ℝ) + 1) + a) = a / ((k : ℝ) + 1 + 1) by
          field_simp; ring,
        show √(π / (a / ((k : ℝ) + 1) + a)) =
          √(π / a) * √((k : ℝ) + 1) / √((k : ℝ) + 1 + 1) by
          rw [show π / (a / ((k : ℝ) + 1) + a) =
            (π / a) * (((k : ℝ) + 1) / ((k : ℝ) + 1 + 1)) by field_simp; ring,
            Real.sqrt_mul (by positivity), Real.sqrt_div hk1.le]; ring]
      have : √((k : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr hk1).ne'
      have : √((k : ℝ) + 1 + 1) ≠ 0 := (Real.sqrt_pos.mpr hk2).ne'
      push_cast; field_simp; ring

/-- The $n$-fold spatial convolution of $g'(\cdot, t)$ recovers $g(\cdot, t)$. -/
theorem iteratedConv_rootedHeatKernelFourier {D t : ℝ} (hD : 0 < D) (ht : 0 < t)
    {n : ℕ} (hn : 1 ≤ n) (s : ℝ) :
    iteratedConv (n - 1) (fun ξ ↦ (rootedHeatKernelFourier D n ξ t : ℂ)) s =
      (heatKernelFourier D s t : ℂ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.succ_le_iff.mp hn
  have h4 : 0 < 4 * π * D * t := by positivity
  let a : ℝ := 4 * π ^ 2 * D * (n : ℝ) * t
  have ha : 0 < a := by positivity
  let c : ℝ := √(n : ℝ) / (4 * π * D * t) ^ ((1 - (n : ℝ)) / (2 * (n : ℝ)))
  have hfun : (fun ξ : ℝ ↦ (rootedHeatKernelFourier D n ξ t : ℂ)) =
      fun ξ : ℝ ↦ ((c * Real.exp (-a * ξ ^ 2) : ℝ) : ℂ) := by
    ext ξ; congr 1; rw [rootedHeatKernelFourier_apply]; simp only [a, c]
    rw [show -D * (2 * π * ξ) ^ 2 * (n : ℝ) * t = -(4 * π ^ 2 * D * (n : ℝ) * t) * ξ ^ 2 by ring]
    ring
  rw [hfun, iteratedConv_gaussian_eq ha c (n - 1) s]; congr 1; rw [heatKernelFourier_apply]
  have hn_sub : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hn_cast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hn_sub
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  rw [hn_sub, hn_cast, show -(a / (n : ℝ)) * s ^ 2 = -D * (2 * π * s) ^ 2 * t by
    simp only [a]; field_simp; ring,
    show c ^ n = (√(n : ℝ)) ^ n * (√(4 * π * D * t)) ^ (n - 1) by
      simp only [c]; rw [div_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul h4.le,
        show (1 - (n : ℝ)) / (2 * (n : ℝ)) * (n : ℝ) = -(((n : ℝ) - 1) / 2) by field_simp; ring,
        Real.rpow_neg h4.le, div_inv_eq_mul]; congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h4.le]
      congr 1; linarith [hn_cast],
    show √(π / a) = (√(n : ℝ) * √(4 * π * D * t))⁻¹ by
      simp only [a]; rw [show π / (4 * π ^ 2 * D * (n : ℝ) * t) = ((n : ℝ) * (4 * π * D * t))⁻¹ by
        have : π ≠ 0 := pi_ne_zero; field_simp, Real.sqrt_inv, Real.sqrt_mul hn_pos.le],
    inv_pow, mul_pow, show (√(n : ℝ)) ^ n = (√(n : ℝ)) ^ (n - 1) * √(n : ℝ) by
      rw [← pow_succ, hn_sub]]
  have hsn0 : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have : (√(n : ℝ)) ^ (n - 1) ≠ 0 := pow_ne_zero _ hsn0
  have : (√(4 * π * D * t)) ^ (n - 1) ≠ 0 := pow_ne_zero _ (Real.sqrt_pos.mpr h4).ne'
  field_simp

/-- Repaired $p$-fold spatial convolution of `heatKernelFourier`, giving denominator
$\sqrt{p} (4 \pi D t)^{(p - 1) / 2}$. -/
theorem iteratedConv_heatKernelFourier {D t : ℝ} (hD : 0 < D) (ht : 0 < t)
    {p : ℕ} (hp : 1 ≤ p) (s : ℝ) :
    iteratedConv (p - 1) (fun ξ ↦ (heatKernelFourier D ξ t : ℂ)) s =
      ((Real.exp (-D * (2 * π * s) ^ 2 * t / p) /
        (Real.sqrt p * (4 * π * D * t) ^ (((p : ℝ) - 1) / 2)) : ℝ) : ℂ) := by
  have h4 : 0 < 4 * π * D * t := by positivity
  let a : ℝ := 4 * π ^ 2 * D * t
  have ha : 0 < a := by positivity
  rw [show (fun ξ : ℝ ↦ (heatKernelFourier D ξ t : ℂ)) =
      fun ξ : ℝ ↦ (((1 : ℝ) * Real.exp (-a * ξ ^ 2) : ℝ) : ℂ) by
    ext ξ; congr 1; rw [heatKernelFourier_apply, one_mul]; simp only [a]; ring_nf,
    iteratedConv_gaussian_eq ha 1 (p - 1) s]; congr 1
  have hp_sub : p - 1 + 1 = p := Nat.sub_add_cancel hp
  have hp_cast : ((p - 1 : ℕ) : ℝ) + 1 = (p : ℝ) := by exact_mod_cast hp_sub
  rw [hp_sub, hp_cast, one_pow,
    show -(a / (p : ℝ)) * s ^ 2 = -D * (2 * π * s) ^ 2 * t / (p : ℝ) by simp only [a]; ring,
    show (√(π / a)) ^ (p - 1) = ((4 * π * D * t) ^ (((p : ℝ) - 1) / 2))⁻¹ by
      simp only [a]; rw [show π / (4 * π ^ 2 * D * t) = (4 * π * D * t)⁻¹ by
        have : π ≠ 0 := pi_ne_zero; field_simp,
        Real.sqrt_inv, inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h4.le]
      congr 2; linarith [hp_cast]]; ring

/-! ### Differential & Bernoulli ODE Reduction and Incomplete Gamma Representation -/

/-- Exact time derivative of the $n$-th root Fourier heat kernel $g'(s, t)$. -/
theorem hasDerivAt_rootedHeatKernelFourier_t {D t : ℝ} (hD : 0 < D) (ht : 0 < t)
    {n : ℕ} (hn : 1 ≤ n) (s : ℝ) :
    HasDerivAt (fun τ ↦ rootedHeatKernelFourier D n s τ)
      ((1 / (2 * t) - 1 / (2 * t * (n : ℝ)) - D * (2 * π * s) ^ 2 * (n : ℝ)) *
        rootedHeatKernelFourier D n s t) t := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.succ_le_iff.mp hn
  have h4 : 0 < 4 * π * D * t := by positivity
  let α : ℝ := ((n : ℝ) - 1) / (2 * (n : ℝ))
  have hg_eq : ∀ {τ : ℝ}, 0 < τ → rootedHeatKernelFourier D n s τ =
      √(n : ℝ) * (4 * π * D * τ) ^ α * Real.exp ((-D * (2 * π * s) ^ 2 * (n : ℝ)) * τ) := by
    intro τ hτ; have h4τ : 0 < 4 * π * D * τ := by positivity
    rw [rootedHeatKernelFourier_apply, div_eq_mul_inv, ← Real.rpow_neg h4τ.le,
      show -((1 - (n : ℝ)) / (2 * (n : ℝ))) = α by simp only [α]; ring]; ring_nf
  have hrpow : HasDerivAt (fun τ : ℝ ↦ (4 * π * D * τ) ^ α)
      (α * (4 * π * D * t) ^ (α - 1) * (4 * π * D)) t :=
    (((hasDerivAt_id t).const_mul (4 * π * D)).rpow_const (Or.inl h4.ne')).congr_deriv
      (by simp only [id_eq]; ring)
  have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp ((-D * (2 * π * s) ^ 2 * (n : ℝ)) * τ))
      ((-D * (2 * π * s) ^ 2 * (n : ℝ)) * Real.exp ((-D * (2 * π * s) ^ 2 * (n : ℝ)) * t)) t :=
    (((hasDerivAt_id t).const_mul (-D * (2 * π * s) ^ 2 * (n : ℝ))).exp).congr_deriv
      (by simp only [id_eq]; ring)
  refine (((hrpow.const_mul (√(n : ℝ))).mul hexp).congr_of_eventuallyEq
    (by filter_upwards [eventually_gt_nhds ht] with τ hτ; exact hg_eq hτ)).congr_deriv ?_
  rw [hg_eq ht, Real.rpow_sub h4, Real.rpow_one]; simp only [α]
  have : 4 * π * D * t ≠ 0 := h4.ne'; have : (n : ℝ) ≠ 0 := hn_pos.ne'; have : t ≠ 0 := ht.ne'
  field_simp; ring

/-- Cancellation of the spatial diffusion term $(2 \pi s)^2 D$ in the Fourier-transformed linear
part of the $n$-th root ansatz (Section 3, pp. 11–12). -/
theorem rooted_fourier_linear_part_cancel {D b t : ℝ} (hD : 0 < D) (ht : 0 < t)
    {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℂ} {f' : ℂ} (hf : HasDerivAt f f' t) (s : ℝ) :
    (1 / (n : ℂ)) * deriv (fun τ ↦ f τ * (rootedHeatKernelFourier D n s τ : ℂ)) t +
        (D * (2 * π * s) ^ 2 : ℂ) * (f t * (rootedHeatKernelFourier D n s t : ℂ)) +
        (b : ℂ) * (f t * (rootedHeatKernelFourier D n s t : ℂ)) =
      ((1 / (n : ℂ)) * f' +
        ((b + 1 / (2 * t * (n : ℝ)) - 1 / (2 * t * (n : ℝ) ^ 2) : ℝ) : ℂ) * f t) *
        (rootedHeatKernelFourier D n s t : ℂ) := by
  have hd := ((hf.mul (hasDerivAt_rootedHeatKernelFourier_t hD ht hn s).ofReal_comp
    ).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).deriv
  rw [show deriv (fun τ ↦ f τ * (rootedHeatKernelFourier D n s τ : ℂ)) t = _ from hd]; push_cast
  have : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  field_simp; ring

/-- Derivative of the incomplete gamma antiderivative for $p^2 < 2(p + 1)$. -/
theorem hasDerivAt_rooted_bernoulli_lowerIncompleteGamma {α t : ℝ} (hα : α < 0) (ht : 0 < t)
    {p : ℕ} (hp_conv : (p : ℝ) ^ 2 < 2 * ((p : ℝ) + 1)) :
    HasDerivAt (fun τ ↦ (-α) ^ ((p : ℝ) ^ 2 / (2 * ((p : ℝ) + 1)) - 1) *
        TauCeti.lowerIncompleteGamma (1 - (p : ℝ) ^ 2 / (2 * ((p : ℝ) + 1))) (-α * τ))
      (Real.exp (α * t) * t ^ (-(p : ℝ) ^ 2 / (2 * ((p : ℝ) + 1)))) t := by
  let q : ℝ := (p : ℝ) ^ 2 / (2 * ((p : ℝ) + 1))
  have hs : 0 < 1 - q := by
    simp only [q]; linarith [(div_lt_one (by positivity : 0 < 2 * ((p : ℝ) + 1))).mpr hp_conv]
  have hc : 0 < -α := neg_pos.mpr hα
  have hinner : HasDerivAt (fun τ : ℝ ↦ -α * τ) (-α) t := by
    simpa using (hasDerivAt_id t).const_mul (-α)
  refine (((TauCeti.hasDerivAt_lowerIncompleteGamma hs (mul_pos hc ht)).comp t hinner).const_mul
    ((-α) ^ (q - 1))).congr_deriv ?_
  rw [show 1 - q - 1 = -q by ring, show -(-α * t) = α * t by ring, Real.mul_rpow hc.le ht.le]
  have hc_pow : (-α) ^ (q - 1) * ((-α) ^ (-q) * -α) = 1 := by
    rw [← Real.rpow_add_one hc.ne', ← Real.rpow_add hc, show q - 1 + (-q + 1) = 0 by ring,
      Real.rpow_zero]
  rw [show (-α) ^ (q - 1) * (((-α) ^ (-q) * t ^ (-q) * Real.exp (α * t)) * -α) =
    ((-α) ^ (q - 1) * ((-α) ^ (-q) * -α)) * (Real.exp (α * t) * t ^ (-q)) by ring, hc_pow, one_mul]
  simp only [q]; ring_nf

/-- Repaired evaluation and integrability of $\int_0^t e^{\alpha \tau} \tau^{-p^2/(2(p+1))}\, d\tau$
via `TauCeti.lowerIncompleteGamma` for $\alpha < 0$, $t > 0$, and $p^2 < 2(p + 1)$. -/
theorem rooted_bernoulli_integral_eq_lowerIncompleteGamma {α t : ℝ} (hα : α < 0) (ht : 0 < t)
    {p : ℕ} (hp_conv : (p : ℝ) ^ 2 < 2 * ((p : ℝ) + 1)) :
    IntervalIntegrable (fun τ ↦ Real.exp (α * τ) * τ ^ (-(p : ℝ) ^ 2 / (2 * ((p : ℝ) + 1))))
        MeasureTheory.volume 0 t ∧
      (∫ τ in (0 : ℝ)..t, Real.exp (α * τ) * τ ^ (-(p : ℝ) ^ 2 / (2 * ((p : ℝ) + 1)))) =
        (-α) ^ ((p : ℝ) ^ 2 / (2 * ((p : ℝ) + 1)) - 1) *
          TauCeti.lowerIncompleteGamma (1 - (p : ℝ) ^ 2 / (2 * ((p : ℝ) + 1))) (-α * t) := by
  let q : ℝ := (p : ℝ) ^ 2 / (2 * ((p : ℝ) + 1))
  let s : ℝ := 1 - q
  have hc : 0 < -α := neg_pos.mpr hα
  have hlt : -1 < -(p : ℝ) ^ 2 / (2 * ((p : ℝ) + 1)) := by
    have hdiv := (div_lt_one (by positivity : 0 < 2 * ((p : ℝ) + 1))).mpr hp_conv
    linarith [show -(p : ℝ) ^ 2 / (2 * ((p : ℝ) + 1)) =
      -((p : ℝ) ^ 2 / (2 * ((p : ℝ) + 1))) by ring]
  refine ⟨((intervalIntegral.intervalIntegrable_rpow' hlt (a := (0 : ℝ)) (b := t)).mul_continuousOn
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).congr
    fun τ _ ↦ mul_comm _ _, ?_⟩
  have hcongr : EqOn
      (fun τ : ℝ ↦ Real.exp (α * τ) * τ ^ (-(p : ℝ) ^ 2 / (2 * ((p : ℝ) + 1))))
      (fun τ : ℝ ↦ (-α) ^ q * (((-α * τ) ^ (s - 1)) * Real.exp (-(-α * τ)))) (Set.uIoc 0 t) := by
    intro τ hτ; rw [Set.uIoc_of_le ht.le] at hτ; dsimp only
    rw [show s - 1 = -q by simp only [s]; ring,
      show -(p : ℝ) ^ 2 / (2 * ((p : ℝ) + 1)) = -q by simp only [q]; ring,
      Real.mul_rpow hc.le hτ.1.le, show -(-α * τ) = α * τ by ring,
      show (-α) ^ q * ((-α) ^ (-q) * τ ^ (-q) * Real.exp (α * τ)) =
        ((-α) ^ q * (-α) ^ (-q)) * (Real.exp (α * τ) * τ ^ (-q)) by ring,
      ← Real.rpow_add hc, add_neg_cancel, Real.rpow_zero, one_mul]
  rw [intervalIntegral.integral_congr_ae (Eventually.of_forall hcongr),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left (c := -α) hc.ne'
      (f := fun u : ℝ ↦ u ^ (s - 1) * Real.exp (-u)),
    mul_zero, smul_eq_mul, ← mul_assoc, ← div_eq_mul_inv, ← Real.rpow_sub_one hc.ne',
    ← TauCeti.lowerIncompleteGamma_eq_integral (mul_pos hc ht).le]

/-- For $p \ge 3$, $\int_0^t e^{\alpha \tau} \tau^{-p^2 / (2(p + 1))}\, d\tau$ diverges at $0$. -/
theorem rooted_bernoulli_not_intervalIntegrable_of_three_le (α : ℝ) {t : ℝ} (ht : 0 < t)
    {p : ℕ} (hp : 3 ≤ p) : ¬ IntervalIntegrable
      (fun τ : ℝ ↦ Real.exp (α * τ) * τ ^ (-(p : ℝ) ^ 2 / (2 * ((p : ℝ) + 1))))
      MeasureTheory.volume 0 t := by
  intro hint
  have hp_real : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hexp_le : -(p : ℝ) ^ 2 / (2 * ((p : ℝ) + 1)) ≤ -1 := by
    rw [div_le_iff₀ (by positivity : 0 < 2 * ((p : ℝ) + 1))]; nlinarith
  have hmul := hint.mul_continuousOn (g := fun τ : ℝ ↦ Real.exp ((-1 - α) * τ)) (by fun_prop)
  refine TauCeti.not_intervalIntegrable_rpow_mul_exp_neg hexp_le ht (hmul.congr fun τ _ ↦ ?_)
  rw [show Real.exp (α * τ) * τ ^ (-(p : ℝ) ^ 2 / (2 * ((p : ℝ) + 1))) *
      Real.exp ((-1 - α) * τ) = τ ^ (-(p : ℝ) ^ 2 / (2 * ((p : ℝ) + 1))) *
      (Real.exp (α * τ) * Real.exp ((-1 - α) * τ)) by ring, ← Real.exp_add]; congr 2; ring

/-! ### Repaired Theorem `\ref{Solnmulti}` and Corollary `\ref{alter}` -/

/-- Spatial-Fourier form of the multiplicative Newell–Whitehead–Segel PDE (Section 3, p. 11). -/
noncomputable def fourierMultiplicativeNWS
    (D b ε : ℝ) (p : ℕ) (uHat : ℝ → ℝ → ℂ) (s t : ℝ) : Prop :=
  deriv (fun τ ↦ uHat s τ) t + ((D * (2 * π * s) ^ 2 + b : ℝ) : ℂ) * uHat s t -
    (ε : ℂ) * iteratedConv (p - 1) (fun ξ ↦ uHat ξ t) s = 0

@[simp] theorem fourierMultiplicativeNWS_iff
    (D b ε : ℝ) (p : ℕ) (uHat : ℝ → ℝ → ℂ) (s t : ℝ) : fourierMultiplicativeNWS D b ε p uHat s t ↔
      deriv (fun τ ↦ uHat s τ) t + ((D * (2 * π * s) ^ 2 + b : ℝ) : ℂ) * uHat s t -
        (ε : ℂ) * iteratedConv (p - 1) (fun ξ ↦ uHat ξ t) s = 0 := Iff.rfl

/-- Repaired Bernoulli kernel $h(t)$ for the $n = p$ rooted Green's kernel (Example
`\ref{Solnmulti}`). -/
noncomputable def rootedMultiplicativeKernelH (D b ε C t₀ : ℝ) (p : ℕ) (t : ℝ) : ℝ :=
  Real.exp ((p : ℝ) * ((p : ℝ) - 1) * b * t) * t ^ (((p : ℝ) - 1) ^ 2 / (2 * (p : ℝ))) *
    (C - ε * ((p : ℝ) - 1) * √(p : ℝ) * (4 * π * D) ^ ((1 - (p : ℝ)) / (2 * (p : ℝ))) *
      ∫ τ in t₀..t, Real.exp (-(p : ℝ) * ((p : ℝ) - 1) * b * τ) * τ ^ (-(((p : ℝ) - 1) / 2)))

@[simp] theorem rootedMultiplicativeKernelH_apply (D b ε C t₀ : ℝ) (p : ℕ) (t : ℝ) :
    rootedMultiplicativeKernelH D b ε C t₀ p t =
      Real.exp ((p : ℝ) * ((p : ℝ) - 1) * b * t) * t ^ (((p : ℝ) - 1) ^ 2 / (2 * (p : ℝ))) *
        (C - ε * ((p : ℝ) - 1) * √(p : ℝ) * (4 * π * D) ^ ((1 - (p : ℝ)) / (2 * (p : ℝ))) *
          ∫ τ in t₀..t,
            Real.exp (-(p : ℝ) * ((p : ℝ) - 1) * b * τ) * τ ^ (-(((p : ℝ) - 1) / 2))) := by rfl

/-- Repaired Bernoulli kernel $h(t)$ for the unrooted Green's kernel (Corollary `\ref{alter}`). -/
noncomputable def unrootedMultiplicativeKernelH (D b ε C t₀ : ℝ) (p : ℕ) (t : ℝ) : ℝ :=
  Real.exp (((p : ℝ) - 1) * b * t) *
    (C - ε * ((p : ℝ) - 1) * ∫ τ in t₀..t,
      Real.exp (-((p : ℝ) - 1) * b * τ) / (√(p : ℝ) * (4 * π * D * τ) ^ (((p : ℝ) - 1) / 2)))

@[simp] theorem unrootedMultiplicativeKernelH_apply (D b ε C t₀ : ℝ) (p : ℕ) (t : ℝ) :
    unrootedMultiplicativeKernelH D b ε C t₀ p t = Real.exp (((p : ℝ) - 1) * b * t) *
      (C - ε * ((p : ℝ) - 1) * ∫ τ in t₀..t, Real.exp (-((p : ℝ) - 1) * b * τ) /
        (√(p : ℝ) * (4 * π * D * τ) ^ (((p : ℝ) - 1) / 2))) := by rfl

private theorem iteratedConv_const_mul (c : ℂ) (g : ℝ → ℂ) :
    ∀ (k : ℕ) (s : ℝ), iteratedConv k (fun ξ ↦ c * g ξ) s = c ^ (k + 1) * iteratedConv k g s
  | 0, s => by simp
  | k + 1, s => by
      rw [iteratedConv_succ, iteratedConv_succ, funext (iteratedConv_const_mul c g k),
        MeasureTheory.convolution_def, MeasureTheory.convolution_def,
        ← MeasureTheory.integral_const_mul]
      congr 1 with ξ; simp only [ContinuousLinearMap.mul_apply']; ring

private theorem deriv_deriv_ofReal_const_mul (c : ℝ) {g g' : ℝ → ℝ}
    (hg : ∀ y, HasDerivAt g (g' y) y) {g'' x : ℝ} (hg' : HasDerivAt g' g'' x) :
    deriv (deriv (fun ξ ↦ ((c * g ξ : ℝ) : ℂ))) x = ((c * g'' : ℝ) : ℂ) := by
  have hd1 : deriv (fun ξ ↦ ((c * g ξ : ℝ) : ℂ)) = fun y ↦ ((c * g' y : ℝ) : ℂ) := by
    ext y; exact (((hg y).const_mul c).ofReal_comp).deriv
  rw [hd1]; exact ((hg'.const_mul c).ofReal_comp).deriv

private theorem hasDerivAt_bernoulli_rpow {h : ℝ → ℝ} {a q t : ℝ} {p : ℕ} (hp : 2 ≤ p)
    (hh : 0 < h t) (hd : HasDerivAt h (((p : ℝ) - 1) * a * h t - ((p : ℝ) - 1) * q) t) :
    HasDerivAt (fun τ ↦ (h τ) ^ (1 / (1 - (p : ℝ))))
      (-a * (h t) ^ (1 / (1 - (p : ℝ))) + q * ((h t) ^ (1 / (1 - (p : ℝ)))) ^ p) t := by
  have hp_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have h1mp_ne : 1 - (p : ℝ) ≠ 0 := by linarith
  refine (hd.rpow_const (p := 1 / (1 - (p : ℝ))) (Or.inl hh.ne')).congr_deriv ?_
  have hpow1 : (h t) ^ (1 / (1 - (p : ℝ)) - 1) * h t = (h t) ^ (1 / (1 - (p : ℝ))) := by
    rw [← Real.rpow_add_one hh.ne', sub_add_cancel]
  have hpowp : (h t) ^ (1 / (1 - (p : ℝ)) - 1) = ((h t) ^ (1 / (1 - (p : ℝ)))) ^ p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hh.le]; congr 1; field_simp; ring
  have hfrac : 1 / (1 - (p : ℝ)) * ((p : ℝ) - 1) = -1 := by field_simp; ring
  change _ * (1 / (1 - (p : ℝ))) * (h t) ^ (1 / (1 - (p : ℝ)) - 1) = _
  rw [show (((p : ℝ) - 1) * a * h t - ((p : ℝ) - 1) * q) *
        (1 / (1 - (p : ℝ))) * (h t) ^ (1 / (1 - (p : ℝ)) - 1) =
      (1 / (1 - (p : ℝ)) * ((p : ℝ) - 1)) * a * ((h t) ^ (1 / (1 - (p : ℝ)) - 1) * h t) -
        (1 / (1 - (p : ℝ)) * ((p : ℝ) - 1)) * q * (h t) ^ (1 / (1 - (p : ℝ)) - 1) by ring,
    hfrac, hpow1, hpowp]; ring

private theorem hasDerivAt_rootedHeatKernel_t {D t : ℝ} (hD : 0 < D) (ht : 0 < t)
    {n : ℕ} (hn : 1 ≤ n) (x : ℝ) : HasDerivAt (fun τ ↦ rootedHeatKernel D n x τ)
      ((-1 / (2 * (n : ℝ) * t) + x ^ 2 / (4 * (n : ℝ) * D * t ^ 2)) *
        rootedHeatKernel D n x t) t := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.succ_le_iff.mp hn
  have h4 : 0 < 4 * π * D * t := by positivity
  let α : ℝ := -(1 : ℝ) / (2 * (n : ℝ))
  have hrpow : HasDerivAt (fun τ : ℝ ↦ (4 * π * D * τ) ^ α)
      (α * (4 * π * D * t) ^ (α - 1) * (4 * π * D)) t :=
    (((hasDerivAt_id t).const_mul (4 * π * D)).rpow_const (Or.inl h4.ne')).congr_deriv
      (by simp only [id_eq]; ring)
  have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp ((-x ^ 2 / (4 * (n : ℝ) * D)) * τ⁻¹))
      ((-x ^ 2 / (4 * (n : ℝ) * D) * -(t ^ 2)⁻¹) *
        Real.exp ((-x ^ 2 / (4 * (n : ℝ) * D)) * t⁻¹)) t :=
    (((hasDerivAt_inv ht.ne').const_mul (-x ^ 2 / (4 * (n : ℝ) * D))).exp).congr_deriv (by ring)
  refine ((hrpow.mul hexp).congr_of_eventuallyEq (by
    filter_upwards [eventually_gt_nhds ht] with τ hτ
    rw [rootedHeatKernel_eq_rpow_mul_exp hD hτ n x]; simp only [α]; congr 2; ring)).congr_deriv ?_
  rw [rootedHeatKernel_eq_rpow_mul_exp hD ht n x, Real.rpow_sub h4, Real.rpow_one,
    show (-x ^ 2 / (4 * (n : ℝ) * D)) * t⁻¹ = -x ^ 2 / (4 * (n : ℝ) * D * t) by ring]
  simp only [α]
  have : 4 * π * D * t ≠ 0 := h4.ne'; have : (n : ℝ) ≠ 0 := hn_pos.ne'
  have : D ≠ 0 := hD.ne'; have : t ≠ 0 := ht.ne'
  field_simp

private theorem hasDerivAt_rootedHeatKernel_x_twice {D t : ℝ} (hD : 0 < D) (ht : 0 < t)
    {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    (∀ y, HasDerivAt (fun ξ ↦ rootedHeatKernel D n ξ t)
      ((-2 * (4 * (n : ℝ) * D * t)⁻¹ * y) * rootedHeatKernel D n y t) y) ∧
    HasDerivAt (fun y ↦ (-2 * (4 * (n : ℝ) * D * t)⁻¹ * y) * rootedHeatKernel D n y t)
      ((-1 / (2 * (n : ℝ) * D * t) + x ^ 2 / (4 * (n : ℝ) ^ 2 * D ^ 2 * t ^ 2)) *
        rootedHeatKernel D n x t) x := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.succ_le_iff.mp hn
  let c : ℝ := (4 * π * D * t) ^ (-(1 : ℝ) / (2 * (n : ℝ)))
  let a : ℝ := (4 * (n : ℝ) * D * t)⁻¹
  have hd1 : ∀ ξ : ℝ, HasDerivAt (fun y : ℝ ↦ rootedHeatKernel D n y t)
      ((-2 * a * ξ) * rootedHeatKernel D n ξ t) ξ := fun ξ ↦ by
    have hq : HasDerivAt (fun y : ℝ ↦ -a * y ^ 2) (-a * (2 * ξ)) ξ :=
      ((hasDerivAt_pow 2 ξ).const_mul (-a)).congr_deriv (by ring)
    refine ((hq.exp.const_mul c).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
      rw [rootedHeatKernel_eq_rpow_mul_exp hD ht n y]; simp only [c, a]; congr 2; ring)
      ).congr_deriv ?_
    rw [rootedHeatKernel_eq_rpow_mul_exp hD ht n ξ]; simp only [c, a]
    rw [show -(4 * (n : ℝ) * D * t)⁻¹ * ξ ^ 2 = -ξ ^ 2 / (4 * (n : ℝ) * D * t) by ring]; ring
  refine ⟨hd1, (((hasDerivAt_id x).const_mul (-2 * a) |>.congr_deriv (mul_one _)).mul
    (hd1 x)).congr_deriv ?_⟩
  simp only [a, id_eq]
  have : (n : ℝ) ≠ 0 := hn_pos.ne'; have : D ≠ 0 := hD.ne'; have : t ≠ 0 := ht.ne'
  field_simp; ring

private theorem rooted_ansatz_linear_pde {D B t : ℝ} (hD : 0 < D) (ht : 0 < t)
    {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' t) (x : ℝ) :
    let u : ℝ → ℝ → ℂ := fun ξ τ ↦ ((f τ * rootedHeatKernel D n ξ τ : ℝ) : ℂ)
    deriv (fun τ ↦ u x τ) t - (((n : ℝ) * D : ℝ) : ℂ) * deriv (deriv (fun ξ ↦ u ξ t)) x +
      (B : ℂ) * u x t = (((f' + (B + ((n : ℝ) - 1) / (2 * (n : ℝ) * t)) * f t) *
        rootedHeatKernel D n x t : ℝ) : ℂ) := by
  intro u
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.succ_le_iff.mp hn
  have hg_t := hasDerivAt_rootedHeatKernel_t hD ht hn x
  obtain ⟨hg_x1, hg_x2⟩ := hasDerivAt_rootedHeatKernel_x_twice hD ht hn x
  have hu_t : deriv (fun τ ↦ u x τ) t = _ :=
    (((hf.mul hg_t).ofReal_comp).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).deriv
  rw [hu_t, show deriv (deriv (fun ξ ↦ u ξ t)) x = _ from
    deriv_deriv_ofReal_const_mul (f t) hg_x1 hg_x2]
  dsimp only [u, Pi.mul_apply, Function.comp_apply]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_sub]; congr 1
  have : (n : ℝ) ≠ 0 := hn_pos.ne'; have : D ≠ 0 := hD.ne'; have : t ≠ 0 := ht.ne'
  field_simp; ring

private theorem unrooted_ansatz_linear_pde {D B t : ℝ} (hD : 0 < D) (ht : 0 < t)
    {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' t) (x : ℝ) :
    let u : ℝ → ℝ → ℂ := fun ξ τ ↦ ((f τ * heatKernel D ξ τ : ℝ) : ℂ)
    deriv (fun τ ↦ u x τ) t - (D : ℂ) * deriv (deriv (fun ξ ↦ u ξ t)) x +
      (B : ℂ) * u x t = (((f' + B * f t) * heatKernel D x t : ℝ) : ℂ) := by
  simpa [rootedHeatKernel_one] using rooted_ansatz_linear_pde (B := B) hD ht (le_refl 1) hf x

private theorem hasDerivAt_exp_rpow_integral {β α C K t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : 0 < t)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Ioi 0)) :
    let H : ℝ → ℝ := fun y ↦ Real.exp (β * y) * y ^ α * (C - K * ∫ τ in t₀..y, g τ)
    HasDerivAt H ((β + α / t) * H t - Real.exp (β * t) * t ^ α * K * g t) t := by
  intro H
  have huIcc : Set.uIcc t₀ t ⊆ Set.Ioi 0 := fun τ hτ ↦ lt_of_lt_of_le (lt_min ht₀ ht) hτ.1
  have hint : HasDerivAt (fun y ↦ ∫ τ in t₀..y, g τ) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right ((hg.mono huIcc).intervalIntegrable)
      (hg.stronglyMeasurableAtFilter isOpen_Ioi t ht) (hg.continuousAt (isOpen_Ioi.mem_nhds ht))
  have hI : HasDerivAt (fun y ↦ C - K * ∫ τ in t₀..y, g τ) (-(K * g t)) t := by
    simpa using (hint.const_mul K).const_sub C
  have hexp : HasDerivAt (fun y ↦ Real.exp (β * y)) (β * Real.exp (β * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul β).exp
  refine ((hexp.mul (Real.hasDerivAt_rpow_const (Or.inl ht.ne'))).mul hI).congr_deriv ?_
  dsimp only [H, Pi.mul_apply]; rw [Real.rpow_sub ht, Real.rpow_one]
  have : t ≠ 0 := ht.ne'; field_simp; ring

private theorem hasDerivAt_rootedMultiplicativeKernelH {D b ε C t₀ t : ℝ}
    (hD : 0 < D) (ht₀ : 0 < t₀) (ht : 0 < t) {p : ℕ} (hp : 1 ≤ p) :
    HasDerivAt (rootedMultiplicativeKernelH D b ε C t₀ p)
      (((p : ℝ) - 1) * ((p : ℝ) * b + ((p : ℝ) - 1) / (2 * (p : ℝ) * t)) *
          rootedMultiplicativeKernelH D b ε C t₀ p t -
        ((p : ℝ) - 1) * (ε * √(p : ℝ) *
          (4 * π * D * t) ^ ((1 - (p : ℝ)) / (2 * (p : ℝ))))) t := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast Nat.succ_le_iff.mp hp
  have h4D : 0 < 4 * π * D := by positivity
  let pm1 : ℝ := (p : ℝ) - 1
  let g : ℝ → ℝ := fun τ ↦ Real.exp (-(p : ℝ) * pm1 * b * τ) * τ ^ (-(pm1 / 2))
  have hg : ContinuousOn g (Set.Ioi 0) := fun τ hτ ↦
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt.mul
      (Real.continuousAt_rpow_const τ _ (Or.inl (ne_of_gt hτ)))).continuousWithinAt
  have hd := hasDerivAt_exp_rpow_integral (β := (p : ℝ) * pm1 * b) (α := pm1 ^ 2 / (2 * (p : ℝ)))
    (C := C) (K := ε * pm1 * √(p : ℝ) * (4 * π * D) ^ ((1 - (p : ℝ)) / (2 * (p : ℝ)))) ht₀ ht hg
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun y ↦
    (rootedMultiplicativeKernelH_apply D b ε C t₀ p y).symm)).congr_deriv ?_
  dsimp only [g, pm1]; rw [← rootedMultiplicativeKernelH_apply D b ε C t₀ p t, div_div]
  have ht_prod : t ^ (((p : ℝ) - 1) ^ 2 / (2 * (p : ℝ))) * t ^ (-(((p : ℝ) - 1) / 2)) =
      t ^ ((1 - (p : ℝ)) / (2 * (p : ℝ))) := by
    rw [← Real.rpow_add ht]; congr 1; have : (p : ℝ) ≠ 0 := hp_pos.ne'; field_simp; ring
  have hexp_c : Real.exp ((p : ℝ) * ((p : ℝ) - 1) * b * t) *
      Real.exp (-(p : ℝ) * ((p : ℝ) - 1) * b * t) = 1 := by
    rw [← Real.exp_add, show (p : ℝ) * ((p : ℝ) - 1) * b * t +
      -(p : ℝ) * ((p : ℝ) - 1) * b * t = 0 by ring, Real.exp_zero]
  rw [show Real.exp ((p : ℝ) * ((p : ℝ) - 1) * b * t) *
        t ^ (((p : ℝ) - 1) ^ 2 / (2 * (p : ℝ))) *
        (ε * ((p : ℝ) - 1) * √(p : ℝ) * (4 * π * D) ^ ((1 - (p : ℝ)) / (2 * (p : ℝ)))) *
        (Real.exp (-(p : ℝ) * ((p : ℝ) - 1) * b * t) * t ^ (-(((p : ℝ) - 1) / 2))) =
      ((p : ℝ) - 1) * (ε * √(p : ℝ) * (Real.exp ((p : ℝ) * ((p : ℝ) - 1) * b * t) *
        Real.exp (-(p : ℝ) * ((p : ℝ) - 1) * b * t)) *
        ((4 * π * D) ^ ((1 - (p : ℝ)) / (2 * (p : ℝ))) *
          (t ^ (((p : ℝ) - 1) ^ 2 / (2 * (p : ℝ))) * t ^ (-(((p : ℝ) - 1) / 2))))) by ring,
    hexp_c, mul_one, ht_prod, ← Real.mul_rpow h4D.le ht.le]; ring

private theorem hasDerivAt_unrootedMultiplicativeKernelH {D b ε C t₀ t : ℝ}
    (hD : 0 < D) (ht₀ : 0 < t₀) (ht : 0 < t) {p : ℕ} (hp : 1 ≤ p) :
    HasDerivAt (unrootedMultiplicativeKernelH D b ε C t₀ p)
      (((p : ℝ) - 1) * b * unrootedMultiplicativeKernelH D b ε C t₀ p t -
        ((p : ℝ) - 1) * (ε / (√(p : ℝ) * (4 * π * D * t) ^ (((p : ℝ) - 1) / 2)))) t := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast Nat.succ_le_iff.mp hp
  let pm1 : ℝ := (p : ℝ) - 1
  let g : ℝ → ℝ := fun τ ↦ Real.exp (-pm1 * b * τ) / (√(p : ℝ) * (4 * π * D * τ) ^ (pm1 / 2))
  have hg : ContinuousOn g (Set.Ioi 0) := fun τ hτ ↦ by
    have hτ_pos : 0 < τ := hτ; have h4τ : 0 < 4 * π * D * τ := by positivity
    have hden : √(p : ℝ) * (4 * π * D * τ) ^ (pm1 / 2) ≠ 0 :=
      mul_ne_zero (Real.sqrt_pos.mpr hp_pos).ne' (Real.rpow_pos_of_pos h4τ _).ne'
    exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt).div
      (continuousAt_const.mul
        ((Real.continuousAt_rpow_const (4 * π * D * τ) (pm1 / 2) (Or.inl h4τ.ne')).comp
          (continuous_const.mul continuous_id).continuousAt)) hden).continuousWithinAt
  have hd := hasDerivAt_exp_rpow_integral (β := pm1 * b) (α := 0) (C := C) (K := ε * pm1) ht₀ ht hg
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
    simp [unrootedMultiplicativeKernelH_apply, g, pm1])).congr_deriv ?_
  dsimp only [g, pm1]; simp only [Real.rpow_zero, mul_one, zero_div, add_zero]
  rw [← unrootedMultiplicativeKernelH_apply D b ε C t₀ p t]
  have hexp_c : Real.exp (((p : ℝ) - 1) * b * t) * Real.exp (-((p : ℝ) - 1) * b * t) = 1 := by
    rw [← Real.exp_add, show ((p : ℝ) - 1) * b * t + -((p : ℝ) - 1) * b * t = 0 by ring,
      Real.exp_zero]
  rw [show Real.exp (((p : ℝ) - 1) * b * t) * (ε * ((p : ℝ) - 1)) *
        (Real.exp (-((p : ℝ) - 1) * b * t) /
          (√(p : ℝ) * (4 * π * D * t) ^ (((p : ℝ) - 1) / 2))) =
      ((p : ℝ) - 1) * (ε * (Real.exp (((p : ℝ) - 1) * b * t) *
        Real.exp (-((p : ℝ) - 1) * b * t)) /
        (√(p : ℝ) * (4 * π * D * t) ^ (((p : ℝ) - 1) / 2))) by ring, hexp_c, mul_one]

private theorem heatKernel_pow_eq (D t : ℝ) (p : ℕ) : (fun x : ℝ ↦ (heatKernel D x t) ^ p) =
    fun x : ℝ ↦ ((√(4 * π * D * t))⁻¹) ^ p * Real.exp (-((p : ℝ) / (4 * D * t)) * x ^ 2) := by
  ext x; rw [heatKernel_apply, mul_pow, ← Real.exp_nat_mul]; congr 2; ring

private theorem integrable_heatKernel_pow {D t : ℝ} (hD : 0 < D) (ht : 0 < t)
    {p : ℕ} (hp : 1 ≤ p) : Integrable (fun x : ℝ ↦ (heatKernel D x t) ^ p) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast Nat.succ_le_iff.mp hp
  rw [heatKernel_pow_eq]; exact (integrable_exp_neg_mul_sq (by positivity)).const_mul _

private theorem integral_heatKernel_pow {D t : ℝ} (hD : 0 < D) (ht : 0 < t)
    {p : ℕ} (hp : 1 ≤ p) : (∫ x : ℝ, (heatKernel D x t) ^ p) =
      1 / (√(p : ℝ) * (4 * π * D * t) ^ (((p : ℝ) - 1) / 2)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast Nat.succ_le_iff.mp hp
  have h4 : 0 < 4 * π * D * t := by positivity
  rw [heatKernel_pow_eq, MeasureTheory.integral_const_mul,
    integral_gaussian ((p : ℝ) / (4 * D * t)),
    show √(π / ((p : ℝ) / (4 * D * t))) = √(4 * π * D * t) / √(p : ℝ) by
      rw [show π / ((p : ℝ) / (4 * D * t)) = (4 * π * D * t) / (p : ℝ) by
        have : (p : ℝ) ≠ 0 := hp_pos.ne'; have : D ≠ 0 := hD.ne'; have : t ≠ 0 := ht.ne'
        field_simp, Real.sqrt_div h4.le]]
  have hp_sub : p - 1 + 1 = p := Nat.sub_add_cancel hp
  have hp_cast : ((p - 1 : ℕ) : ℝ) + 1 = (p : ℝ) := by exact_mod_cast hp_sub
  rw [show ((√(4 * π * D * t))⁻¹) ^ p * (√(4 * π * D * t) / √(p : ℝ)) =
      (((√(4 * π * D * t))⁻¹) ^ p * √(4 * π * D * t)) / √(p : ℝ) by ring,
    show ((√(4 * π * D * t))⁻¹) ^ p * √(4 * π * D * t) =
        ((4 * π * D * t) ^ (((p : ℝ) - 1) / 2))⁻¹ by
      conv_lhs => rw [← hp_sub, pow_succ]
      rw [mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr h4).ne', mul_one, inv_pow,
        Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h4.le]; congr 2; linarith [hp_cast]]
  ring

private theorem integral_rootedHeatKernel {D t : ℝ} (hD : 0 < D) (ht : 0 < t)
    {n : ℕ} (hn : 1 ≤ n) : (∫ x : ℝ, rootedHeatKernel D n x t) =
      √(n : ℝ) / (4 * π * D * t) ^ ((1 - (n : ℝ)) / (2 * (n : ℝ))) := by
  have h := fourier_rootedHeatKernel hD ht hn 0; rw [Real.fourier_real_eq] at h
  have h1 : (∫ v : ℝ, (rootedHeatKernel D n v t : ℂ)) = (rootedHeatKernelFourier D n 0 t : ℂ) := by
    simpa [Circle.smul_def] using h
  rw [integral_complex_ofReal] at h1
  simpa [rootedHeatKernelFourier_apply] using congr_arg Complex.re h1

/-- Repaired Theorem (Example `\ref{Solnmulti}`): for $D, t_0, t > 0$, $p \ge 2$, and $h(t) > 0$,
$f = h^{1/(1-p)}$ solves the $n = p$ Bernoulli ODE and $u = f G'$ satisfies the $s = 0$ Fourier
equation, the spatially integrated rescaled PDE, and the pointwise residual equivalence. -/
theorem general_solution_multiplicative_nws_repaired
    {D b ε C t₀ t : ℝ} (hD : 0 < D) (ht₀ : 0 < t₀) (ht : 0 < t) {p : ℕ} (hp : 2 ≤ p)
    (hh : 0 < rootedMultiplicativeKernelH D b ε C t₀ p t) :
    let h := rootedMultiplicativeKernelH D b ε C t₀ p
    let f : ℝ → ℝ := fun τ ↦ (h τ) ^ (1 / (1 - (p : ℝ)))
    let u : ℝ → ℝ → ℂ := fun x τ ↦ ((f τ * rootedHeatKernel D p x τ : ℝ) : ℂ)
    let uHat : ℝ → ℝ → ℂ := fun s τ ↦ ((f τ * rootedHeatKernelFourier D p s τ : ℝ) : ℂ)
    HasDerivAt f
        (-((p : ℝ) * b + ((p : ℝ) - 1) / (2 * (p : ℝ) * t)) * f t +
          ε * √(p : ℝ) * (4 * π * D * t) ^ ((1 - (p : ℝ)) / (2 * (p : ℝ))) * (f t) ^ p) t ∧
      fourierMultiplicativeNWS ((p : ℝ) * D) ((p : ℝ) * b) ((p : ℝ) * ε) p uHat 0 t ∧
      (∫ x : ℝ, (deriv (fun τ ↦ u x τ) t -
        (((p : ℝ) * D : ℝ) : ℂ) * deriv (deriv (fun ξ ↦ u ξ t)) x +
        (((p : ℝ) * b : ℝ) : ℂ) * u x t - (((p : ℝ) * ε : ℝ) : ℂ) * (u x t) ^ p)) = 0 ∧
      (∀ x : ℝ, multiplicativeNWS ((p : ℝ) * D) ((p : ℝ) * b) ((p : ℝ) * ε) p u x t ↔
        (ε * (f t) ^ p) * (√(p : ℝ) * (4 * π * D * t) ^ ((1 - (p : ℝ)) / (2 * (p : ℝ))) *
          rootedHeatKernel D p x t - (p : ℝ) * heatKernel D x t) = 0) := by
  intro h f u uHat
  have hp1 : 1 ≤ p := le_trans (by decide) hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast Nat.succ_le_iff.mp hp1
  have hf_deriv : HasDerivAt f
      (-((p : ℝ) * b + ((p : ℝ) - 1) / (2 * (p : ℝ) * t)) * f t +
        ε * √(p : ℝ) * (4 * π * D * t) ^ ((1 - (p : ℝ)) / (2 * (p : ℝ))) * (f t) ^ p) t :=
    hasDerivAt_bernoulli_rpow hp hh
      (hasDerivAt_rootedMultiplicativeKernelH (b := b) (ε := ε) (C := C) hD ht₀ ht hp1)
  let R : ℝ → ℝ := fun x ↦ (ε * (f t) ^ p) *
    (√(p : ℝ) * (4 * π * D * t) ^ ((1 - (p : ℝ)) / (2 * (p : ℝ))) *
      rootedHeatKernel D p x t - (p : ℝ) * heatKernel D x t)
  have hres : ∀ x : ℝ, deriv (fun τ ↦ u x τ) t -
      (((p : ℝ) * D : ℝ) : ℂ) * deriv (deriv (fun ξ ↦ u ξ t)) x +
      (((p : ℝ) * b : ℝ) : ℂ) * u x t - (((p : ℝ) * ε : ℝ) : ℂ) * (u x t) ^ p = (R x : ℂ) := by
    intro x
    have hlin := rooted_ansatz_linear_pde (B := (p : ℝ) * b) hD ht hp1 hf_deriv x
    dsimp only at hlin; rw [show deriv (fun τ ↦ u x τ) t -
      (((p : ℝ) * D : ℝ) : ℂ) * deriv (deriv (fun ξ ↦ u ξ t)) x +
      (((p : ℝ) * b : ℝ) : ℂ) * u x t = _ from hlin]
    have hpow_G : (rootedHeatKernel D p x t) ^ p = heatKernel D x t := by
      rw [rootedHeatKernel_apply, ← Real.rpow_natCast,
        ← Real.rpow_mul (heatKernel_pos hD ht x).le, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    dsimp only [u, R]; simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
    congr 1; rw [mul_pow, hpow_G]; ring
  refine ⟨hf_deriv, ?_, ?_, fun x ↦ by rw [multiplicativeNWS_iff, hres x, Complex.ofReal_eq_zero]⟩
  · rw [fourierMultiplicativeNWS_iff]
    have hu0 : deriv (fun τ ↦ uHat 0 τ) t = _ :=
      (((hf_deriv.mul (hasDerivAt_rootedHeatKernelFourier_t hD ht hp1 0)).ofReal_comp
        ).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).deriv
    have hconv : iteratedConv (p - 1) (fun ξ ↦ uHat ξ t) 0 =
        (((f t) ^ p * heatKernelFourier D 0 t : ℝ) : ℂ) := by
      rw [show (fun ξ ↦ uHat ξ t) = fun ξ ↦ ((f t : ℂ) * (rootedHeatKernelFourier D p ξ t : ℂ)) by
        ext ξ; simp [uHat], iteratedConv_const_mul, Nat.sub_add_cancel hp1,
        iteratedConv_rootedHeatKernelFourier hD ht hp1 0]; simp [Complex.ofReal_pow]
    rw [hu0, hconv]; dsimp only [uHat, Pi.mul_apply, Function.comp_apply]
    simp only [← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_sub]
    rw [Complex.ofReal_eq_zero, rootedHeatKernelFourier_apply, heatKernelFourier_apply,
      show (2 * π * (0 : ℝ)) ^ 2 = 0 by ring]
    simp only [mul_zero, zero_mul, Real.exp_zero, mul_one, zero_add]
    have : (p : ℝ) ≠ 0 := hp_pos.ne'; have : t ≠ 0 := ht.ne'
    have hP0 : (4 * π * D * t) ^ ((1 - (p : ℝ)) / (2 * (p : ℝ))) ≠ 0 := by positivity
    set P : ℝ := (4 * π * D * t) ^ ((1 - (p : ℝ)) / (2 * (p : ℝ)))
    field_simp; ring_nf; rw [Real.sq_sqrt hp_pos.le]; ring
  · have hint1 : Integrable (fun x : ℝ ↦ rootedHeatKernel D p x t) := by
      rw [show (fun x : ℝ ↦ rootedHeatKernel D p x t) = fun x : ℝ ↦
          (4 * π * D * t) ^ (-(1 : ℝ) / (2 * (p : ℝ))) *
            Real.exp (-(4 * (p : ℝ) * D * t)⁻¹ * x ^ 2) by
        ext x; rw [rootedHeatKernel_eq_rpow_mul_exp hD ht p x]; congr 2; ring]
      exact (integrable_exp_neg_mul_sq (by positivity)).const_mul _
    have hint2 : Integrable (fun x : ℝ ↦ heatKernel D x t) := by
      simpa using integrable_heatKernel_pow hD ht (le_refl 1)
    rw [funext hres, integral_complex_ofReal, Complex.ofReal_eq_zero]; dsimp only [R]
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_sub (hint1.const_mul _) (hint2.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      integral_rootedHeatKernel hD ht hp1, show (∫ x : ℝ, heatKernel D x t) = 1 by
        simpa using integral_heatKernel_pow hD ht (le_refl 1), mul_one]
    have hpow0 : (4 * π * D * t) ^ ((1 - (p : ℝ)) / (2 * (p : ℝ))) ≠ 0 := by positivity
    rw [show √(p : ℝ) * (4 * π * D * t) ^ ((1 - (p : ℝ)) / (2 * (p : ℝ))) *
        (√(p : ℝ) / (4 * π * D * t) ^ ((1 - (p : ℝ)) / (2 * (p : ℝ)))) = (√(p : ℝ) * √(p : ℝ)) *
        ((4 * π * D * t) ^ ((1 - (p : ℝ)) / (2 * (p : ℝ))) /
          (4 * π * D * t) ^ ((1 - (p : ℝ)) / (2 * (p : ℝ)))) by ring,
      Real.mul_self_sqrt hp_pos.le, div_self hpow0]; ring

/-- Repaired Corollary (`\ref{alter}`, eq. `\ref{expsoln}`): for $D, t_0, t > 0$, $p \ge 2$, and
$h(t) > 0$, $f = h^{1/(1-p)}$ solves the repaired Bernoulli ODE and $u = f G$ satisfies the $s = 0$
Fourier equation, the spatially integrated PDE, and the pointwise residual equivalence. -/
theorem general_solution_multiplicative_nws_cor_repaired
    {D b ε C t₀ t : ℝ} (hD : 0 < D) (ht₀ : 0 < t₀) (ht : 0 < t) {p : ℕ} (hp : 2 ≤ p)
    (hh : 0 < unrootedMultiplicativeKernelH D b ε C t₀ p t) :
    let h := unrootedMultiplicativeKernelH D b ε C t₀ p
    let f : ℝ → ℝ := fun τ ↦ (h τ) ^ (1 / (1 - (p : ℝ)))
    let u : ℝ → ℝ → ℂ := fun x τ ↦ ((f τ * heatKernel D x τ : ℝ) : ℂ)
    let uHat : ℝ → ℝ → ℂ := fun s τ ↦ ((f τ * heatKernelFourier D s τ : ℝ) : ℂ)
    HasDerivAt f
        (-b * f t + ε / (√(p : ℝ) * (4 * π * D * t) ^ (((p : ℝ) - 1) / 2)) * (f t) ^ p) t ∧
      fourierMultiplicativeNWS D b ε p uHat 0 t ∧
      (∫ x : ℝ, (deriv (fun τ ↦ u x τ) t - (D : ℂ) * deriv (deriv (fun ξ ↦ u ξ t)) x +
        (b : ℂ) * u x t - (ε : ℂ) * (u x t) ^ p)) = 0 ∧
      (∀ x : ℝ, multiplicativeNWS D b ε p u x t ↔
        (ε * (f t) ^ p) *
          (heatKernel D x t / (√(p : ℝ) * (4 * π * D * t) ^ (((p : ℝ) - 1) / 2)) -
            (heatKernel D x t) ^ p) = 0) := by
  intro h f u uHat
  have hp1 : 1 ≤ p := le_trans (by decide) hp
  have hf_deriv : HasDerivAt f
      (-b * f t + ε / (√(p : ℝ) * (4 * π * D * t) ^ (((p : ℝ) - 1) / 2)) * (f t) ^ p) t :=
    hasDerivAt_bernoulli_rpow hp hh
      (hasDerivAt_unrootedMultiplicativeKernelH (b := b) (ε := ε) (C := C) hD ht₀ ht hp1)
  let R : ℝ → ℝ := fun x ↦ (ε * (f t) ^ p) *
    (heatKernel D x t / (√(p : ℝ) * (4 * π * D * t) ^ (((p : ℝ) - 1) / 2)) -
      (heatKernel D x t) ^ p)
  have hres : ∀ x : ℝ, deriv (fun τ ↦ u x τ) t - (D : ℂ) * deriv (deriv (fun ξ ↦ u ξ t)) x +
      (b : ℂ) * u x t - (ε : ℂ) * (u x t) ^ p = (R x : ℂ) := by
    intro x
    have hlin := unrooted_ansatz_linear_pde (B := b) hD ht hf_deriv x
    dsimp only at hlin; rw [show deriv (fun τ ↦ u x τ) t -
      (D : ℂ) * deriv (deriv (fun ξ ↦ u ξ t)) x + (b : ℂ) * u x t = _ from hlin]
    dsimp only [u, R]; simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
    congr 1; rw [mul_pow]; ring
  refine ⟨hf_deriv, ?_, ?_, fun x ↦ by rw [multiplicativeNWS_iff, hres x, Complex.ofReal_eq_zero]⟩
  · rw [fourierMultiplicativeNWS_iff]
    have hg0_eq : (fun τ ↦ uHat 0 τ) = fun τ ↦ (f τ : ℂ) := by
      ext τ; simp [uHat, heatKernelFourier_apply]
    have hconv : iteratedConv (p - 1) (fun ξ ↦ uHat ξ t) 0 =
        ((((f t) ^ p / (√(p : ℝ) * (4 * π * D * t) ^ (((p : ℝ) - 1) / 2)) : ℝ)) : ℂ) := by
      rw [show (fun ξ ↦ uHat ξ t) = fun ξ ↦ ((f t : ℂ) * (heatKernelFourier D ξ t : ℂ)) by
        ext ξ; simp [uHat], iteratedConv_const_mul, Nat.sub_add_cancel hp1,
        iteratedConv_heatKernelFourier hD ht hp1 0]; simp [Complex.ofReal_pow, div_eq_mul_inv]
    rw [hg0_eq, (hf_deriv.ofReal_comp).deriv, hconv]; dsimp only [uHat]
    simp only [← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_sub]
    rw [Complex.ofReal_eq_zero, heatKernelFourier_apply, show (2 * π * (0 : ℝ)) ^ 2 = 0 by ring]
    simp only [mul_zero, zero_mul, Real.exp_zero, mul_one, zero_add]; ring
  · have hint1 : Integrable (fun x : ℝ ↦ heatKernel D x t) := by
      simpa using integrable_heatKernel_pow hD ht (le_refl 1)
    rw [funext hres, integral_complex_ofReal, Complex.ofReal_eq_zero]; dsimp only [R]
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_sub (hint1.div_const _) (integrable_heatKernel_pow hD ht hp1),
      MeasureTheory.integral_div, show (∫ x : ℝ, heatKernel D x t) = 1 by
        simpa using integral_heatKernel_pow hD ht (le_refl 1),
      integral_heatKernel_pow hD ht hp1]; ring

/-! ### Section 3.1: Fisher's Equation -/

private theorem fisher_exponential_factor_solution {D t : ℝ} (hD : 0 < D) (ht : 0 < t)
    {W : ℝ → ℝ} {w₀ : ℝ} (hW : HasDerivAt W w₀ t) (x : ℝ) :
    let u : ℝ → ℝ → ℂ := fun ξ τ ↦ ((heatKernel D ξ τ * Real.exp (W τ) : ℝ) : ℂ)
    deriv (fun τ ↦ u x τ) t - (D : ℂ) * deriv (deriv (fun ξ ↦ u ξ t)) x -
      (w₀ : ℂ) * u x t = 0 := by
  intro u
  have hu : u = fun ξ τ ↦ ((Real.exp (W τ) * heatKernel D ξ τ : ℝ) : ℂ) := by
    ext ξ τ; dsimp only [u]; rw [mul_comm]
  have hlin := unrooted_ansatz_linear_pde (B := -w₀) hD ht hW.exp x; dsimp only at hlin
  rw [hu, sub_eq_add_neg, show -((w₀ : ℂ) * ((Real.exp (W t) * heatKernel D x t : ℝ) : ℂ)) =
    ((-w₀ : ℝ) : ℂ) * ((Real.exp (W t) * heatKernel D x t : ℝ) : ℂ) by push_cast; ring, hlin,
    Complex.ofReal_eq_zero]; ring

/-- Constant-allele Fisher equation solution ($D, t > 0$): $u(x, t) = G(x, t) e^{w t}$. -/
theorem fisher_multiplicative_constant_solution {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (w x : ℝ) :
    let u : ℝ → ℝ → ℂ := fun ξ τ ↦ ((heatKernel D ξ τ * Real.exp (w * τ) : ℝ) : ℂ)
    deriv (fun τ ↦ u x τ) t - (D : ℂ) * deriv (deriv (fun ξ ↦ u ξ t)) x - (w : ℂ) * u x t = 0 :=
  fisher_exponential_factor_solution hD ht (by simpa using (hasDerivAt_id t).const_mul w) x

/-- Time-dependent Fisher equation solution ($D, t > 0$, continuous $w$):
$u(x, t) = G(x, t) \exp(\int_0^t w(\tau)\, d\tau)$. -/
theorem fisher_multiplicative_time_dependent_solution {D t : ℝ} (hD : 0 < D) (ht : 0 < t)
    {w : ℝ → ℝ} (hw : Continuous w) (x : ℝ) :
    let u : ℝ → ℝ → ℂ := fun ξ τ ↦
      ((heatKernel D ξ τ * Real.exp (∫ s in (0 : ℝ)..τ, w s) : ℝ) : ℂ)
    deriv (fun τ ↦ u x τ) t - (D : ℂ) * deriv (deriv (fun ξ ↦ u ξ t)) x - (w t : ℂ) * u x t = 0 :=
  fisher_exponential_factor_solution hD ht
    (intervalIntegral.integral_hasDerivAt_right (hw.intervalIntegrable 0 t)
      (hw.stronglyMeasurableAtFilter volume (𝓝 t)) hw.continuousAt) x

end

end Papers.arxiv_2008_01726
