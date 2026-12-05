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

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2008_01726.AppendixConvolution
public import Papers.arxiv_2008_01726.Defs

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Convolutional Complications and the Convolutional Fisher Equation

Formalizes Section 2.2 ("Further complications") and Section 2.3 ("An illustration") of
Luisiana X. Cundin, *General Solution For Generalised Newell-Whitehead-Segel Equations*
(`arXiv:2008.01726v1`), under standard Lean axioms.

## Main declarations

- `forcedLinearHeatFourier`, `forcedLinearHeatFourier_zero_time`,
  `forcedLinearHeatFourier_solves_ode`, `forcedLinearHeatFourier_after_cutoff`:
  Variation-of-parameters Fourier solution to the forced linear heat equation, initial condition,
  ODE verification, and post-cutoff homogeneous decay.
- `multiKernelConvH`, `multiKernelWeightedH`, `multiKernel_substitution_solves_fourierNWS`,
  `multiKernel_weighted_pde_solves_fourier`: Spatial multi-kernel Bernoulli integrating factors
  and Fourier ODE solutions for product-kernel substitutions and kernel-weighted nonlinear terms.
- `fisherConvFactor`, `exactFisherFourier`, `fisherFirstOrderFourier`,
  `exactFisherFourier_sub_firstOrder_bound`, `exactFisherFourier_sub_firstOrder_le`: Closed-form
  Fourier solution and first-order expansion with `O(ε ^ 2)` remainder bound for the convolutional
  Fisher equation (`p = 2`).
- `fisherFirstOrderSpatial`, `fisherFirstOrderSpatial_eq_erfcResolventKernel`,
  `fourier_fisherFirstOrderSpatial`, `fisherFirstOrderSpatial_zero_eps`,
  `fisherFirstOrderSpatial_nonlinear_tendsto_zero`: Spatial `erfc` first-order approximation,
  exact Fourier transform identity, linear limit, and zero-time cancellation.

## Source correspondence

Corresponds to `2020_Cundin_Gen_Soln_nonlinear_parabolic_pub.tex`
(`arXiv:2008.01726v1`), Section 2.2 (lines 472–540: , ,
$K^{(1)}$ and $K^{(2)}$) and Section 2.3 (lines 545–590: , ,
and the first-order small-$\varepsilon$ expansion). In line 533, $\hat{k}^{(n)}$ denotes the
product multiplier $\hat{k}(s) = \hat{k}_1(s) \cdots \hat{k}_n(s)$ from line 532 (`kProd s`). In
eq. `\ref{fisherceq}` (line 553), evaluating $G_{\mathrm{anti}}(t) = -e^{-(D(2\pi s)^2 + b)t} /
(b + D(2\pi s)^2)$ in $G_{\mathrm{anti}}(0) - G_{\mathrm{anti}}(t) = -\int_0^t g(s, \tau)
e^{-b\tau}\, d\tau$ aligns the sign with eq. `\ref{specificsoln}` and lines 567 and 571.

## Formalization Notes

In Section 2.3 lines 580–582, inverting $-\varepsilon e^{-2 D (2\pi s)^2 t} e^{-2 b t} /
(b + D (2\pi s)^2)$ from line 571 via the Appendix resolvent pair requires substituting
$t \mapsto 2 t$ (`erfcResolventKernel D b x (2 * t)` times $e^{-2 b t}$), rather than
$D \mapsto 2 D$ (`erfcResolventKernel (2 * D) b x t` times $e^{-2 b t}$), which shifts the Fourier
denominator to $b + 2 D (2\pi s)^2$ (`fourier_erfcResolventKernel_two_mul_D_ne`).
`fisherFirstOrderSpatial` formalizes the exact $t \mapsto 2 t$ inverse Fourier pair.
-/

namespace Papers.arxiv_2008_01726

open MeasureTheory Filter Set Real
open scoped Topology FourierTransform

public section

/-! ### Part 1: Inhomogeneous Forced Linear Heat Equation -/

/-- Variation-of-parameters Fourier-space solution to the one-dimensional forced linear heat
equation with diffusivity `D`, linear damping `b`, initial profile `B`, and forcing `k`. -/
noncomputable def forcedLinearHeatFourier
    (D b : ℝ) (B : ℝ → ℂ) (k : ℝ → ℝ → ℂ) (s t : ℝ) : ℂ :=
  (heatKernelFourier D s t * Real.exp (-b * t) : ℂ) *
    (B s + ∫ τ in (0 : ℝ)..t, k s τ * (Real.exp ((D * (2 * π * s) ^ 2 + b) * τ) : ℂ))

/-- Unapplied defining equation for `forcedLinearHeatFourier`. -/
theorem forcedLinearHeatFourier_def (D b : ℝ) (B : ℝ → ℂ) (k : ℝ → ℝ → ℂ) :
    forcedLinearHeatFourier D b B k = fun s t ↦
      (heatKernelFourier D s t * Real.exp (-b * t) : ℂ) *
        (B s + ∫ τ in (0 : ℝ)..t, k s τ * (Real.exp ((D * (2 * π * s) ^ 2 + b) * τ) : ℂ)) := by rfl

@[simp]
theorem forcedLinearHeatFourier_apply (D b : ℝ) (B : ℝ → ℂ) (k : ℝ → ℝ → ℂ) (s t : ℝ) :
    forcedLinearHeatFourier D b B k s t = (heatKernelFourier D s t * Real.exp (-b * t) : ℂ) *
      (B s + ∫ τ in (0 : ℝ)..t, k s τ * (Real.exp ((D * (2 * π * s) ^ 2 + b) * τ) : ℂ)) := by rfl

/-- At `t = 0`, `forcedLinearHeatFourier` recovers the initial frequency profile `B`. -/
theorem forcedLinearHeatFourier_zero_time (D b : ℝ) (B : ℝ → ℂ) (k : ℝ → ℝ → ℂ) (s : ℝ) :
    forcedLinearHeatFourier D b B k s 0 = B s := by
  simp [forcedLinearHeatFourier_apply, heatKernelFourier_apply]

/-- With identically zero forcing, `forcedLinearHeatFourier` reduces to the damped heat propagator
applied to `B`. -/
theorem forcedLinearHeatFourier_zero_forcing (D b : ℝ) (B : ℝ → ℂ) (s t : ℝ) :
    forcedLinearHeatFourier D b B (fun _ _ ↦ 0) s t =
      (heatKernelFourier D s t * Real.exp (-b * t) : ℂ) * B s := by
  simp [forcedLinearHeatFourier_apply]

private lemma heatKernelFourier_mul_exp_neg (D b s t : ℝ) :
    heatKernelFourier D s t * Real.exp (-b * t) = Real.exp (-(D * (2 * π * s) ^ 2 + b) * t) := by
  rw [heatKernelFourier_apply, ← Real.exp_add]; congr 1; ring

private lemma heatKernelFourier_mul_exp_neg_ofReal (D b s t : ℝ) :
    (heatKernelFourier D s t : ℂ) * (Real.exp (-b * t) : ℂ) =
      (Real.exp (-(D * (2 * π * s) ^ 2 + b) * t) : ℂ) := by
  rw [← Complex.ofReal_mul, heatKernelFourier_mul_exp_neg]

/-- For continuous forcing `τ ↦ k s τ`, `forcedLinearHeatFourier` solves the forced linear heat
ordinary differential equation in frequency space. -/
theorem forcedLinearHeatFourier_solves_ode (D b : ℝ) (B : ℝ → ℂ) {k : ℝ → ℝ → ℂ} {s : ℝ}
    (hk : Continuous (fun τ ↦ k s τ)) (t : ℝ) :
    deriv (fun τ ↦ forcedLinearHeatFourier D b B k s τ) t +
      ((D * (2 * π * s) ^ 2 + b : ℝ) : ℂ) * forcedLinearHeatFourier D b B k s t = k s t := by
  let α : ℝ := D * (2 * π * s) ^ 2 + b
  let g : ℝ → ℂ := fun τ ↦ k s τ * (Real.exp (α * τ) : ℂ)
  have hg_cont : Continuous g := by dsimp only [g]; fun_prop
  have hI_deriv : HasDerivAt (fun τ ↦ B s + ∫ u in (0 : ℝ)..τ, g u) (g t) t := by
    simpa using (hg_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add (B s)
  have hE_real : HasDerivAt (fun τ ↦ Real.exp (-α * τ)) (-α * Real.exp (-α * t)) t := by
    convert ((hasDerivAt_id' t).const_mul (-α)).exp using 1; simp [mul_comm]
  have hprod : HasDerivAt (fun τ ↦ forcedLinearHeatFourier D b B k s τ)
      (((-α * Real.exp (-α * t) : ℝ) : ℂ) * (B s + ∫ u in (0 : ℝ)..t, g u) +
        (Real.exp (-α * t) : ℂ) * g t) t := by
    convert hE_real.ofReal_comp.mul hI_deriv using 1
    ext τ; dsimp only [Pi.mul_apply, g, α]
    rw [forcedLinearHeatFourier_apply, heatKernelFourier_mul_exp_neg_ofReal]
  rw [hprod.deriv, forcedLinearHeatFourier_apply, heatKernelFourier_mul_exp_neg_ofReal]
  have hexp_cancel : (Real.exp (-α * t) : ℂ) * (Real.exp (α * t) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
  set I : ℂ := B s + ∫ τ in (0 : ℝ)..t, g τ
  change (((-α * Real.exp (-α * t) : ℝ) : ℂ) * I +
      (Real.exp (-α * t) : ℂ) * (k s t * (Real.exp (α * t) : ℂ))) +
      (α : ℂ) * ((Real.exp (-α * t) : ℂ) * I) = k s t
  rw [Complex.ofReal_mul, Complex.ofReal_neg]
  linear_combination k s t * hexp_cancel

/-- Once forcing vanishes strictly beyond `t₀`, `forcedLinearHeatFourier` evolves for `t₀ ≤ t` by
damped heat propagation from `forcedLinearHeatFourier D b B k s t₀`. -/
theorem forcedLinearHeatFourier_after_cutoff (D b : ℝ) (B : ℝ → ℂ) {k : ℝ → ℝ → ℂ} {s t₀ t : ℝ}
    (hk : Continuous (fun τ ↦ k s τ)) (ht₀ : t₀ ≤ t) (hk_zero : ∀ τ, t₀ < τ → k s τ = 0) :
    forcedLinearHeatFourier D b B k s t =
      (heatKernelFourier D s (t - t₀) * Real.exp (-b * (t - t₀)) : ℂ) *
        forcedLinearHeatFourier D b B k s t₀ := by
  let α : ℝ := D * (2 * π * s) ^ 2 + b
  let g : ℝ → ℂ := fun τ ↦ k s τ * (Real.exp (α * τ) : ℂ)
  have hg_cont : Continuous g := by dsimp only [g]; fun_prop
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable (μ := volume) 0 t₀)
    (hg_cont.intervalIntegrable (μ := volume) t₀ t)
  have htail : ∫ τ in t₀..t, g τ = 0 := by
    rw [intervalIntegral.integral_of_le ht₀]
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ ?_
    dsimp only [g]; rw [hk_zero τ hτ.1, zero_mul]
  rw [forcedLinearHeatFourier_apply, forcedLinearHeatFourier_apply,
    heatKernelFourier_mul_exp_neg_ofReal, heatKernelFourier_mul_exp_neg_ofReal,
    heatKernelFourier_mul_exp_neg_ofReal]
  change (Real.exp (-α * t) : ℂ) * (B s + ∫ τ in (0 : ℝ)..t, g τ) =
    (Real.exp (-α * (t - t₀)) : ℂ) * ((Real.exp (-α * t₀) : ℂ) * (B s + ∫ τ in (0 : ℝ)..t₀, g τ))
  rw [← hsplit, htail, add_zero, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 3; ring

/-! ### Part 2: Spatial Multi-Kernel Extensions -/

/-- Bernoulli integrating-factor kernel `h(s, t)` for a time-independent spatial multiplier
`kHat(s)` entering the convolutional substitution `u = G ⋆ K^{(1)} ⋆ 𝓕⁻¹{F}`. -/
noncomputable def multiKernelConvH (D b ε : ℝ) (p : ℕ) (C kHat : ℝ → ℝ) (s t : ℝ) : ℝ :=
  Real.exp (b * ((p : ℝ) - 1) * t) * (C s - ε * ((p : ℝ) - 1) *
    ∫ τ in (0 : ℝ)..t, (kHat s) ^ (p - 1) * (heatKernelFourier D s τ) ^ (p - 1) *
      Real.exp (-b * ((p : ℝ) - 1) * τ))

/-- Unapplied defining equation for `multiKernelConvH`. -/
theorem multiKernelConvH_def (D b ε : ℝ) (p : ℕ) (C kHat : ℝ → ℝ) :
    multiKernelConvH D b ε p C kHat = fun s t ↦
      Real.exp (b * ((p : ℝ) - 1) * t) * (C s - ε * ((p : ℝ) - 1) *
        ∫ τ in (0 : ℝ)..t, (kHat s) ^ (p - 1) * (heatKernelFourier D s τ) ^ (p - 1) *
          Real.exp (-b * ((p : ℝ) - 1) * τ)) := by rfl

@[simp]
theorem multiKernelConvH_apply (D b ε : ℝ) (p : ℕ) (C kHat : ℝ → ℝ) (s t : ℝ) :
    multiKernelConvH D b ε p C kHat s t =
      Real.exp (b * ((p : ℝ) - 1) * t) * (C s - ε * ((p : ℝ) - 1) *
        ∫ τ in (0 : ℝ)..t, (kHat s) ^ (p - 1) * (heatKernelFourier D s τ) ^ (p - 1) *
          Real.exp (-b * ((p : ℝ) - 1) * τ)) := by rfl

/-- At `t = 0`, `multiKernelConvH` reduces to `C s`. -/
theorem multiKernelConvH_zero_time (D b ε : ℝ) (p : ℕ) (C kHat : ℝ → ℝ) (s : ℝ) :
    multiKernelConvH D b ε p C kHat s 0 = C s := by simp [multiKernelConvH_apply]

/-- Bernoulli integrating-factor kernel `h₂(s, t)` for the kernel-weighted nonlinear PDE whose
nonlinear term in frequency space carries the spatial multiplier `kProd(s)`. -/
noncomputable def multiKernelWeightedH (D b ε : ℝ) (p : ℕ) (C kProd : ℝ → ℝ) (s t : ℝ) : ℝ :=
  Real.exp (b * ((p : ℝ) - 1) * t) * (C s - ε * ((p : ℝ) - 1) *
    ∫ τ in (0 : ℝ)..t, kProd s * (heatKernelFourier D s τ) ^ (p - 1) *
      Real.exp (-b * ((p : ℝ) - 1) * τ))

/-- Unapplied defining equation for `multiKernelWeightedH`. -/
theorem multiKernelWeightedH_def (D b ε : ℝ) (p : ℕ) (C kProd : ℝ → ℝ) :
    multiKernelWeightedH D b ε p C kProd = fun s t ↦
      Real.exp (b * ((p : ℝ) - 1) * t) * (C s - ε * ((p : ℝ) - 1) *
        ∫ τ in (0 : ℝ)..t, kProd s * (heatKernelFourier D s τ) ^ (p - 1) *
          Real.exp (-b * ((p : ℝ) - 1) * τ)) := by rfl

@[simp]
theorem multiKernelWeightedH_apply (D b ε : ℝ) (p : ℕ) (C kProd : ℝ → ℝ) (s t : ℝ) :
    multiKernelWeightedH D b ε p C kProd s t =
      Real.exp (b * ((p : ℝ) - 1) * t) * (C s - ε * ((p : ℝ) - 1) *
        ∫ τ in (0 : ℝ)..t, kProd s * (heatKernelFourier D s τ) ^ (p - 1) *
          Real.exp (-b * ((p : ℝ) - 1) * τ)) := by rfl

/-- At `t = 0`, `multiKernelWeightedH` reduces to `C s`. -/
theorem multiKernelWeightedH_zero_time (D b ε : ℝ) (p : ℕ) (C kProd : ℝ → ℝ) (s : ℝ) :
    multiKernelWeightedH D b ε p C kProd s 0 = C s := by simp [multiKernelWeightedH_apply]

/-- `multiKernelConvH` is the specialization of `multiKernelWeightedH` to `(kHat s) ^ (p - 1)`. -/
theorem multiKernelConvH_eq_multiKernelWeightedH
    (D b ε : ℝ) (p : ℕ) (C kHat : ℝ → ℝ) (s t : ℝ) :
    multiKernelConvH D b ε p C kHat s t =
      multiKernelWeightedH D b ε p C (fun ξ ↦ (kHat ξ) ^ (p - 1)) s t := by rfl

/-- For unit multiplier `kProd = 1`, `multiKernelWeightedH` matches `convolutionalKernelH`. -/
theorem multiKernelWeightedH_one_eq_convolutionalKernelH
    (D b ε : ℝ) (p : ℕ) (C : ℝ → ℝ) (s t : ℝ) :
    (multiKernelWeightedH D b ε p C (fun _ ↦ 1) s t : ℂ) =
      convolutionalKernelH D b ε p (fun ξ ↦ (C ξ : ℂ)) s t := by
  rw [multiKernelWeightedH_apply, convolutionalKernelH_apply]
  simp_rw [one_mul, ← Complex.ofReal_pow, ← Complex.ofReal_mul, intervalIntegral.integral_ofReal]
  simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_one]
  ring

private lemma hasDerivAt_weighted_bernoulli
    (D b ε : ℝ) {p : ℕ} (hp : 2 ≤ p) (C kProd : ℝ → ℝ) (s : ℝ) {t : ℝ}
    (hh : 0 < multiKernelWeightedH D b ε p C kProd s t) :
    let uHat := fun τ ↦ heatKernelFourier D s τ *
      (multiKernelWeightedH D b ε p C kProd s τ) ^ (-(1 : ℝ) / ((p : ℝ) - 1))
    HasDerivAt uHat
      (-(D * (2 * π * s) ^ 2 + b) * uHat t + ε * kProd s * (uHat t) ^ p) t := by
  intro uHat
  let q : ℝ := (p : ℝ) - 1
  have hp_cast : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hp
  have hq_ne : q ≠ 0 := by dsimp only [q]; linarith
  let ψ : ℝ → ℝ := fun τ ↦ kProd s * (heatKernelFourier D s τ) ^ (p - 1) * Real.exp (-b * q * τ)
  have hψ_cont : Continuous ψ := by dsimp only [ψ, heatKernelFourier_apply]; fun_prop
  have hI_deriv : HasDerivAt (fun τ ↦ C s - ε * q * ∫ u in (0 : ℝ)..τ, ψ u)
      (-(ε * q * ψ t)) t := by
    simpa using (((hψ_cont.integral_hasStrictDerivAt 0 t).hasDerivAt).const_mul
      (ε * q)).const_sub (C s)
  have hE_deriv : HasDerivAt (fun τ ↦ Real.exp (b * q * τ))
      (b * q * Real.exp (b * q * t)) t := by
    convert ((hasDerivAt_id' t).const_mul (b * q)).exp using 1; simp [mul_comm]
  set H := multiKernelWeightedH D b ε p C kProd s t
  set G := heatKernelFourier D s t
  have hh_deriv : HasDerivAt (fun τ ↦ multiKernelWeightedH D b ε p C kProd s τ)
      (b * q * H - ε * q * kProd s * G ^ (p - 1)) t := by
    convert hE_deriv.mul hI_deriv using 1
    · ext τ; exact multiKernelWeightedH_apply D b ε p C kProd s τ
    · have hexp : Real.exp (b * q * t) * Real.exp (-b * q * t) = 1 := by
        rw [← Real.exp_add]; simp
      dsimp only [H, G, ψ]; rw [multiKernelWeightedH_apply]
      change b * q * (Real.exp (b * q * t) * (C s - ε * q * ∫ τ in (0 : ℝ)..t, ψ τ)) -
          ε * q * kProd s * (heatKernelFourier D s t) ^ (p - 1) =
        b * q * Real.exp (b * q * t) * (C s - ε * q * ∫ u in (0 : ℝ)..t, ψ u) +
          Real.exp (b * q * t) *
            (-(ε * q * (kProd s * (heatKernelFourier D s t) ^ (p - 1) * Real.exp (-b * q * t))))
      linear_combination ε * q * kProd s * (heatKernelFourier D s t) ^ (p - 1) * hexp
  let m : ℝ := -(1 : ℝ) / q
  have hmq : m * q = -1 := div_mul_cancel₀ (-1) hq_ne
  have hrpow_mul_self : H ^ (m - 1) * H = H ^ m := by
    simpa [Real.rpow_one] using (Real.rpow_add hh (m - 1) 1).symm
  have hrpow_pow : (H ^ m) ^ p = H ^ (m - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hh.le]; congr 1
    have hp_eq : (p : ℝ) = q + 1 := by dsimp only [q]; ring
    rw [hp_eq]; linear_combination hmq
  have hG_pow : G * G ^ (p - 1) = G ^ p := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ p)]
  refine ((hasDerivAt_heatKernelFourier_t D s t).mul
    (hh_deriv.rpow_const (p := m) (Or.inl hh.ne'))).congr_deriv ?_
  change -D * (2 * π * s) ^ 2 * G * H ^ m +
      G * ((b * q * H - ε * q * kProd s * G ^ (p - 1)) * m * H ^ (m - 1)) =
    -(D * (2 * π * s) ^ 2 + b) * (G * H ^ m) + ε * kProd s * (G * H ^ m) ^ p
  rw [mul_pow G (H ^ m) p, hrpow_pow]
  calc
    -D * (2 * π * s) ^ 2 * G * H ^ m +
        G * ((b * q * H - ε * q * kProd s * G ^ (p - 1)) * m * H ^ (m - 1))
      = -D * (2 * π * s) ^ 2 * G * H ^ m +
          G * (b * (m * q) * (H ^ (m - 1) * H) -
            (m * q) * ε * kProd s * G ^ (p - 1) * H ^ (m - 1)) := by ring
    _ = -(D * (2 * π * s) ^ 2 + b) * (G * H ^ m) + ε * kProd s * (G ^ p * H ^ (m - 1)) := by
        rw [hmq, hrpow_mul_self, ← hG_pow]; ring

/-- For `2 ≤ p` and positive kernel `multiKernelWeightedH D b ε p C kProd s t`, the Fourier mode
`uHat(s, t) = g(s, t) * h₂(s, t) ^ (-1 / (p - 1))` solves the `kProd`-weighted Bernoulli ODE. -/
theorem multiKernel_weighted_pde_solves_fourier
    (D b ε : ℝ) {p : ℕ} (hp : 2 ≤ p) (C kProd : ℝ → ℝ) (s : ℝ) {t : ℝ}
    (hh : 0 < multiKernelWeightedH D b ε p C kProd s t) :
    let uHat := fun ξ τ ↦ heatKernelFourier D ξ τ *
      (multiKernelWeightedH D b ε p C kProd ξ τ) ^ (-(1 : ℝ) / ((p : ℝ) - 1))
    deriv (fun τ ↦ uHat s τ) t + (D * (2 * π * s) ^ 2 + b) * uHat s t =
      ε * kProd s * (uHat s t) ^ p := by
  intro uHat
  have hd := hasDerivAt_weighted_bernoulli D b ε hp C kProd s hh
  dsimp only [uHat] at hd ⊢
  rw [hd.deriv]; ring

/-- For `2 ≤ p` and positive kernel `multiKernelConvH D b ε p C kHat s t`, the multi-kernel
substitution `uHat(s, t) = g(s, t) * kHat(s) * h(s, t) ^ (-1 / (p - 1))` solves
`fourierConvolutionalNWS`. -/
theorem multiKernel_substitution_solves_fourierNWS
    (D b ε : ℝ) {p : ℕ} (hp : 2 ≤ p) (C kHat : ℝ → ℝ) (s : ℝ) {t : ℝ}
    (hh : 0 < multiKernelConvH D b ε p C kHat s t) :
    let uHat := fun ξ τ ↦ heatKernelFourier D ξ τ * kHat ξ *
      (multiKernelConvH D b ε p C kHat ξ τ) ^ (-(1 : ℝ) / ((p : ℝ) - 1))
    fourierConvolutionalNWS D b ε p (fun ξ τ ↦ (uHat ξ τ : ℂ)) s t := by
  intro uHat
  rw [fourierConvolutionalNWS_iff]
  let base : ℝ → ℝ := fun τ ↦ heatKernelFourier D s τ *
    (multiKernelConvH D b ε p C kHat s τ) ^ (-(1 : ℝ) / ((p : ℝ) - 1))
  have hd0 : HasDerivAt base
      (-(D * (2 * π * s) ^ 2 + b) * base t + ε * (kHat s) ^ (p - 1) * (base t) ^ p) t :=
    hasDerivAt_weighted_bernoulli D b ε hp C (fun ξ ↦ (kHat ξ) ^ (p - 1)) s hh
  have hfun : (fun τ ↦ uHat s τ) = fun τ ↦ kHat s * base τ := by
    ext τ; dsimp only [uHat, base]; ring
  have hd_real : HasDerivAt (fun τ ↦ uHat s τ)
      (kHat s * (-(D * (2 * π * s) ^ 2 + b) * base t +
        ε * (kHat s) ^ (p - 1) * (base t) ^ p)) t := hfun ▸ hd0.const_mul (kHat s)
  rw [hd_real.ofReal_comp.deriv]
  have hk_pow : kHat s * (kHat s) ^ (p - 1) = (kHat s) ^ p := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ p)]
  have hu_eq : uHat s t = kHat s * base t := congrFun hfun t
  have hreal_eq :
      kHat s * (-(D * (2 * π * s) ^ 2 + b) * base t +
          ε * (kHat s) ^ (p - 1) * (base t) ^ p) +
        (D * (2 * π * s) ^ 2 + b) * uHat s t - ε * (uHat s t) ^ p = 0 := by
    rw [hu_eq, mul_pow (kHat s) (base t) p, ← hk_pow]; ring
  exact_mod_cast hreal_eq

/-! ### Part 3: Convolutional Fisher Equation and Small-Coupling Expansion -/

/-- At `p = 2`, `convolutionalNWS` is the quadratic self-convolutional Fisher PDE. -/
theorem convolutionalNWS_two_iff (D b ε : ℝ) (u : ℝ → ℝ → ℂ) (x t : ℝ) :
    convolutionalNWS D b ε 2 u x t ↔
      deriv (fun τ ↦ u x τ) t - (D : ℂ) * deriv (deriv (fun ξ ↦ u ξ t)) x +
        (b : ℂ) * u x t -
        (ε : ℂ) * MeasureTheory.convolution (fun ξ ↦ u ξ t) (fun ξ ↦ u ξ t)
          (ContinuousLinearMap.mul ℝ ℂ) MeasureTheory.volume x = 0 := by rfl

/-- Reciprocal Bernoulli factor `e^{-bt} / (1 - ε ∫_0^t g(s, τ) e^{-bτ} dτ)` for the convolutional
Fisher equation (`p = 2`, `C = 1`). -/
noncomputable def fisherConvFactor (D b ε s t : ℝ) : ℝ :=
  Real.exp (-b * t) / (1 - ε * ∫ τ in (0 : ℝ)..t, heatKernelFourier D s τ * Real.exp (-b * τ))

/-- Unapplied defining equation for `fisherConvFactor`. -/
theorem fisherConvFactor_def (D b ε : ℝ) :
    fisherConvFactor D b ε = fun s t ↦ Real.exp (-b * t) /
      (1 - ε * ∫ τ in (0 : ℝ)..t, heatKernelFourier D s τ * Real.exp (-b * τ)) := by rfl

@[simp]
theorem fisherConvFactor_apply (D b ε s t : ℝ) :
    fisherConvFactor D b ε s t = Real.exp (-b * t) /
      (1 - ε * ∫ τ in (0 : ℝ)..t, heatKernelFourier D s τ * Real.exp (-b * τ)) := by rfl

/-- At `t = 0`, `fisherConvFactor` equals `1`. -/
theorem fisherConvFactor_zero_time (D b ε s : ℝ) :
    fisherConvFactor D b ε s 0 = 1 := by simp [fisherConvFactor_apply]

/-- `fisherConvFactor` is the reciprocal of `convolutionalKernelH` at `p = 2` and `C = 1`. -/
theorem fisherConvFactor_eq_inv_convolutionalKernelH (D b ε s t : ℝ) :
    (fisherConvFactor D b ε s t : ℂ) = (convolutionalKernelH D b ε 2 (fun _ ↦ 1) s t)⁻¹ := by
  rw [fisherConvFactor_apply, convolutionalKernelH_apply]
  simp_rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, intervalIntegral.integral_ofReal]
  have h_int : (∫ τ in (0 : ℝ)..t,
      (heatKernelFourier D s τ) ^ (2 - 1) * Real.exp (-b * (((2 : ℕ) : ℝ) - 1) * τ)) =
      ∫ τ in (0 : ℝ)..t, heatKernelFourier D s τ * Real.exp (-b * τ) := by
    congr 1 with τ; norm_num
  have hb2 : b * (((2 : ℕ) : ℝ) - 1) * t = b * t := by norm_num
  have he2 : ((((2 : ℕ) : ℝ) - 1) * ε : ℂ) = (ε : ℂ) := by push_cast; ring
  rw [h_int, hb2, he2, ← Complex.ofReal_one, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
    ← Complex.ofReal_mul, ← Complex.ofReal_inv]
  congr 1; rw [mul_inv, ← Real.exp_neg, neg_mul, div_eq_mul_inv]

private lemma integral_heatKernelFourier_mul_exp
    {D b s : ℝ} (h_denom : b + D * (2 * π * s) ^ 2 ≠ 0) (t : ℝ) :
    (∫ τ in (0 : ℝ)..t, heatKernelFourier D s τ * Real.exp (-b * τ)) =
      (1 - Real.exp (-(D * (2 * π * s) ^ 2 + b) * t)) / (b + D * (2 * π * s) ^ 2) := by
  let α : ℝ := D * (2 * π * s) ^ 2 + b
  have hα : α ≠ 0 := by dsimp only [α]; exact add_comm b _ ▸ h_denom
  rw [funext (heatKernelFourier_mul_exp_neg D b s)]
  have hanti : ∀ τ ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun u ↦ -Real.exp (-α * u) / α) (Real.exp (-α * τ)) τ := fun τ _ ↦ by
    convert (((hasDerivAt_id' τ).const_mul (-α)).exp.neg).div_const α using 1; field_simp [hα]
  have hint : IntervalIntegrable (fun τ ↦ Real.exp (-α * τ)) volume 0 t :=
    (by fun_prop : Continuous fun τ ↦ Real.exp (-α * τ)).intervalIntegrable 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hanti hint]
  dsimp only [α]; simp only [mul_zero, Real.exp_zero]; rw [add_comm (D * (2 * π * s) ^ 2) b]; ring

/-- Closed-form evaluation of `fisherConvFactor` whenever `b + D * (2 * π * s) ^ 2 ≠ 0`. -/
theorem fisherConvFactor_eval {D b s : ℝ} (h_denom : b + D * (2 * π * s) ^ 2 ≠ 0) (ε t : ℝ) :
    fisherConvFactor D b ε s t = Real.exp (-b * t) /
      (1 - ε * (1 - Real.exp (-(D * (2 * π * s) ^ 2 + b) * t)) / (b + D * (2 * π * s) ^ 2)) := by
  rw [fisherConvFactor_apply, integral_heatKernelFourier_mul_exp h_denom t, ← mul_div_assoc]

/-- Relation between `fisherConvFactor` and `convolutionalSpecificH` at `p = 2`. -/
theorem fisherConvFactor_eq_div_specificH
    {D b s : ℝ} (h_denom : b + D * (2 * π * s) ^ 2 ≠ 0) (ε t : ℝ) :
    fisherConvFactor D b ε s t = Real.exp (-b * t) / convolutionalSpecificH D b ε 2 s t := by
  rw [fisherConvFactor_eval h_denom, convolutionalSpecificH_apply]; congr 1
  have hp1 : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
  rw [hp1]; field_simp [h_denom]; ring

/-- Exact Fourier-space impulse solution `g(s, t) * fisherConvFactor D b ε s t` for the
convolutional Fisher equation (`p = 2`, `C = 1`). -/
noncomputable def exactFisherFourier (D b ε s t : ℝ) : ℝ :=
  heatKernelFourier D s t * fisherConvFactor D b ε s t

/-- Unapplied defining equation for `exactFisherFourier`. -/
theorem exactFisherFourier_def (D b ε : ℝ) :
    exactFisherFourier D b ε =
      fun s t ↦ heatKernelFourier D s t * fisherConvFactor D b ε s t := by rfl

@[simp]
theorem exactFisherFourier_apply (D b ε s t : ℝ) :
    exactFisherFourier D b ε s t = heatKernelFourier D s t * fisherConvFactor D b ε s t := by rfl

private lemma fisher_ratio_abs_le_denom {D b : ℝ} (hD : 0 < D) (hb : 0 < b) (ε : ℝ) {t : ℝ}
    (ht : 0 ≤ t) (s : ℝ) :
    |ε * (1 - Real.exp (-(D * (2 * π * s) ^ 2 + b) * t)) / (b + D * (2 * π * s) ^ 2)| ≤
      |ε| / (b + D * (2 * π * s) ^ 2) := by
  let α : ℝ := b + D * (2 * π * s) ^ 2
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hexp_le : Real.exp (-(D * (2 * π * s) ^ 2 + b) * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [show 0 ≤ (D * (2 * π * s) ^ 2 + b) * t by positivity])
  have h1_sub_nonneg : 0 ≤ 1 - Real.exp (-(D * (2 * π * s) ^ 2 + b) * t) := by linarith
  have h1_sub_le : 1 - Real.exp (-(D * (2 * π * s) ^ 2 + b) * t) ≤ 1 := by
    linarith [Real.exp_pos (-(D * (2 * π * s) ^ 2 + b) * t)]
  rw [abs_div, abs_mul, abs_of_nonneg h1_sub_nonneg, abs_of_pos hα_pos]
  simpa only [mul_one] using
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1_sub_le (abs_nonneg ε)) hα_pos.le

private lemma fisher_ratio_abs_le {D b : ℝ} (hD : 0 < D) (hb : 0 < b) (ε : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (s : ℝ) :
    |ε * (1 - Real.exp (-(D * (2 * π * s) ^ 2 + b) * t)) / (b + D * (2 * π * s) ^ 2)| ≤
      |ε| / b :=
  (fisher_ratio_abs_le_denom hD hb ε ht s).trans
    (div_le_div_of_nonneg_left (abs_nonneg ε) hb
      (by linarith [show 0 ≤ D * (2 * π * s) ^ 2 by positivity]))

/-- For `0 < D`, `0 < b`, `0 ≤ t`, and `|ε| / b < 1`, `exactFisherFourier` is nonsingular and
satisfies `fourierConvolutionalNWS` at `p = 2`. -/
theorem exactFisherFourier_solves_fourierNWS
    {D b ε : ℝ} (hD : 0 < D) (hb : 0 < b) {t : ℝ} (ht : 0 ≤ t) (hε : |ε| / b < 1) (s : ℝ) :
    fourierConvolutionalNWS D b ε 2 (fun ξ τ ↦ (exactFisherFourier D b ε ξ τ : ℂ)) s t := by
  have h_denom : b + D * (2 * π * s) ^ 2 ≠ 0 := by positivity
  have hy_lt := (fisher_ratio_abs_le hD hb ε ht s).trans_lt hε
  have h_one_sub_pos : 0 < 1 - ε * (1 - Real.exp (-(D * (2 * π * s) ^ 2 + b) * t)) /
      (b + D * (2 * π * s) ^ 2) := by linarith [(abs_lt.mp hy_lt).2]
  have h_int_eq : ∀ ξ τ, (∫ u in (0 : ℝ)..τ,
      (1 : ℝ) ^ (2 - 1) * (heatKernelFourier D ξ u) ^ (2 - 1) *
        Real.exp (-b * (((2 : ℕ) : ℝ) - 1) * u)) =
      ∫ u in (0 : ℝ)..τ, heatKernelFourier D ξ u * Real.exp (-b * u) := fun ξ τ ↦ by
    congr 1 with u; norm_num
  have hh_pos : 0 < multiKernelConvH D b ε 2 (fun _ ↦ 1) (fun _ ↦ 1) s t := by
    rw [multiKernelConvH_apply, h_int_eq s t]
    have hp1 : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
    rw [hp1, mul_one, mul_one, integral_heatKernelFourier_mul_exp h_denom t, ← mul_div_assoc]
    exact mul_pos (Real.exp_pos _) h_one_sub_pos
  have hsol := multiKernel_substitution_solves_fourierNWS D b ε (le_refl 2)
    (fun _ ↦ 1) (fun _ ↦ 1) s hh_pos
  refine (congrArg (fun f ↦ fourierConvolutionalNWS D b ε 2 f s t) ?_).mp hsol
  ext ξ τ; congr 1; dsimp only
  rw [exactFisherFourier_apply, fisherConvFactor_apply, multiKernelConvH_apply, h_int_eq ξ τ]
  have hp1 : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
  rw [hp1, mul_one, mul_one, mul_one, div_one, Real.rpow_neg_one, mul_inv, ← Real.exp_neg,
    neg_mul, div_eq_mul_inv]

/-- First-order small-`ε` approximation in frequency space for the convolutional Fisher
equation. -/
noncomputable def fisherFirstOrderFourier (D b ε s t : ℝ) : ℝ :=
  heatKernelFourier D s t * Real.exp (-b * t) +
    ε * heatKernelFourier D s t * Real.exp (-b * t) / (b + D * (2 * π * s) ^ 2) -
    ε * Real.exp (-2 * D * (2 * π * s) ^ 2 * t) * Real.exp (-2 * b * t) /
      (b + D * (2 * π * s) ^ 2)

/-- Unapplied defining equation for `fisherFirstOrderFourier`. -/
theorem fisherFirstOrderFourier_def (D b ε : ℝ) :
    fisherFirstOrderFourier D b ε = fun s t ↦
      heatKernelFourier D s t * Real.exp (-b * t) +
        ε * heatKernelFourier D s t * Real.exp (-b * t) / (b + D * (2 * π * s) ^ 2) -
        ε * Real.exp (-2 * D * (2 * π * s) ^ 2 * t) * Real.exp (-2 * b * t) /
          (b + D * (2 * π * s) ^ 2) := by rfl

@[simp]
theorem fisherFirstOrderFourier_apply (D b ε s t : ℝ) :
    fisherFirstOrderFourier D b ε s t =
      heatKernelFourier D s t * Real.exp (-b * t) +
        ε * heatKernelFourier D s t * Real.exp (-b * t) / (b + D * (2 * π * s) ^ 2) -
        ε * Real.exp (-2 * D * (2 * π * s) ^ 2 * t) * Real.exp (-2 * b * t) /
          (b + D * (2 * π * s) ^ 2) := by rfl

/-- At `ε = 0`, `fisherFirstOrderFourier` equals `heatKernelFourier D s t * Real.exp (-b * t)`. -/
theorem fisherFirstOrderFourier_zero_eps (D b s t : ℝ) :
    fisherFirstOrderFourier D b 0 s t = heatKernelFourier D s t * Real.exp (-b * t) := by
  simp [fisherFirstOrderFourier_apply]

/-- Convergent geometric-series (negative-binomial `n = 1`) expansion of `fisherConvFactor` for
`|ε| / b < 1`. -/
theorem hasSum_fisherConvFactor_series
    {D b ε : ℝ} (hD : 0 < D) (hb : 0 < b) {t : ℝ} (ht : 0 ≤ t) (hε : |ε| / b < 1) (s : ℝ) :
    HasSum (fun k : ℕ ↦ Real.exp (-b * t) *
        (ε * (1 - Real.exp (-(D * (2 * π * s) ^ 2 + b) * t)) / (b + D * (2 * π * s) ^ 2)) ^ k)
      (fisherConvFactor D b ε s t) := by
  rw [fisherConvFactor_eval (by positivity) ε t, div_eq_mul_inv]
  exact (hasSum_geometric_of_abs_lt_one
    ((fisher_ratio_abs_le hD hb ε ht s).trans_lt hε)).mul_left _

/-- Frequency-resolved quadratic remainder bound between `exactFisherFourier` and
`fisherFirstOrderFourier` for `0 < D`, `0 < b`, `0 ≤ t`, and `|ε| / b < 1`. -/
theorem exactFisherFourier_sub_firstOrder_bound
    {D b ε : ℝ} (hD : 0 < D) (hb : 0 < b) {t : ℝ} (ht : 0 ≤ t) (hε : |ε| / b < 1) (s : ℝ) :
    |exactFisherFourier D b ε s t - fisherFirstOrderFourier D b ε s t| ≤
      heatKernelFourier D s t * Real.exp (-b * t) *
        ((ε / (b + D * (2 * π * s) ^ 2)) ^ 2 / (1 - |ε| / b)) := by
  let α : ℝ := b + D * (2 * π * s) ^ 2
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  let y : ℝ := ε * (1 - Real.exp (-(D * (2 * π * s) ^ 2 + b) * t)) / α
  have hy_lt : |y| < 1 := (fisher_ratio_abs_le hD hb ε ht s).trans_lt hε
  have h1_sub_y_pos : 0 < 1 - y := by linarith [(abs_lt.mp hy_lt).2]
  have h1_sub_eps_pos : 0 < 1 - |ε| / b := by linarith
  have h1_sub_ge : 1 - |ε| / b ≤ 1 - y := by
    linarith [le_abs_self y, fisher_ratio_abs_le hD hb ε ht s]
  have hexact : exactFisherFourier D b ε s t =
      heatKernelFourier D s t * Real.exp (-b * t) / (1 - y) := by
    rw [exactFisherFourier_apply, fisherConvFactor_eval hα_pos.ne']; dsimp only [y, α]; ring
  have hfirst : fisherFirstOrderFourier D b ε s t =
      heatKernelFourier D s t * Real.exp (-b * t) * (1 + y) := by
    rw [fisherFirstOrderFourier_apply]
    have hexp2 : Real.exp (-2 * D * (2 * π * s) ^ 2 * t) * Real.exp (-2 * b * t) =
        heatKernelFourier D s t * Real.exp (-b * t) *
          Real.exp (-(D * (2 * π * s) ^ 2 + b) * t) := by
      rw [heatKernelFourier_apply, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [show ε * Real.exp (-2 * D * (2 * π * s) ^ 2 * t) * Real.exp (-2 * b * t) =
        ε * (Real.exp (-2 * D * (2 * π * s) ^ 2 * t) * Real.exp (-2 * b * t)) by ring, hexp2]
    dsimp only [y, α]; field_simp [hα_pos.ne']; ring
  have hdiff : exactFisherFourier D b ε s t - fisherFirstOrderFourier D b ε s t =
      heatKernelFourier D s t * Real.exp (-b * t) * (y ^ 2 / (1 - y)) := by
    rw [hexact, hfirst]; field_simp [h1_sub_y_pos.ne']; ring
  have hG_pos : 0 < heatKernelFourier D s t * Real.exp (-b * t) := by
    positivity [heatKernelFourier_pos D s t]
  have hy_abs_α : |y| ≤ |ε / α| := by
    rw [abs_div ε α, abs_of_pos hα_pos]; exact fisher_ratio_abs_le_denom hD hb ε ht s
  have hy_sq : y ^ 2 ≤ (ε / α) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg y) hy_abs_α 2
  rw [hdiff, abs_mul, abs_of_pos hG_pos, abs_div, abs_of_nonneg (sq_nonneg y),
    abs_of_pos h1_sub_y_pos]
  exact mul_le_mul_of_nonneg_left
    (div_le_div₀ (sq_nonneg (ε / α)) hy_sq h1_sub_eps_pos h1_sub_ge) hG_pos.le

/-- Uniform `O(ε ^ 2)` remainder bound between `exactFisherFourier` and `fisherFirstOrderFourier`
across all frequencies `s` and nonnegative times `t` when `|ε| / b < 1`. -/
theorem exactFisherFourier_sub_firstOrder_le
    {D b ε : ℝ} (hD : 0 < D) (hb : 0 < b) {t : ℝ} (ht : 0 ≤ t) (hε : |ε| / b < 1) (s : ℝ) :
    |exactFisherFourier D b ε s t - fisherFirstOrderFourier D b ε s t| ≤
      (ε / b) ^ 2 / (1 - |ε| / b) := by
  refine (exactFisherFourier_sub_firstOrder_bound hD hb ht hε s).trans ?_
  have h1_sub_pos : 0 < 1 - |ε| / b := by linarith
  have hG_le : heatKernelFourier D s t * Real.exp (-b * t) ≤ 1 := by
    rw [heatKernelFourier_mul_exp_neg, Real.exp_le_one_iff]
    linarith [show 0 ≤ (D * (2 * π * s) ^ 2 + b) * t by positivity]
  have hα_pos : 0 < b + D * (2 * π * s) ^ 2 := by positivity
  have hα_ge : b ≤ b + D * (2 * π * s) ^ 2 := by
    linarith [show 0 ≤ D * (2 * π * s) ^ 2 by positivity]
  have hsq_le : (ε / (b + D * (2 * π * s) ^ 2)) ^ 2 ≤ (ε / b) ^ 2 := by
    have h1 : |ε / (b + D * (2 * π * s) ^ 2)| ≤ |ε / b| := by
      rw [abs_div, abs_div, abs_of_pos hα_pos, abs_of_pos hb]
      exact div_le_div_of_nonneg_left (abs_nonneg ε) hb hα_ge
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hdiv_le := div_le_div_of_nonneg_right hsq_le h1_sub_pos.le
  simpa only [one_mul] using mul_le_mul hG_le hdiv_le (by positivity) zero_le_one

/-- Spatial closed-form first-order small-`ε` approximation to the convolutional Fisher equation
in terms of `heatKernel` and `TauCeti.Real.erfc`. -/
noncomputable def fisherFirstOrderSpatial (D b ε x t : ℝ) : ℝ :=
  heatKernel D x t * Real.exp (-b * t) +
    ε * (Real.exp (-(x * √(b / D))) / (4 * √(D * b)) *
        TauCeti.Real.erfc ((2 * √(D * b) * t - x) / (2 * √(D * t))) +
      Real.exp (x * √(b / D)) / (4 * √(D * b)) *
        TauCeti.Real.erfc ((2 * √(D * b) * t + x) / (2 * √(D * t)))) -
    ε * (Real.exp (-(x * √(b / D))) / (4 * √(D * b)) *
        TauCeti.Real.erfc ((4 * √(D * b) * t - x) / (2 * √(2 * D * t))) +
      Real.exp (x * √(b / D)) / (4 * √(D * b)) *
        TauCeti.Real.erfc ((4 * √(D * b) * t + x) / (2 * √(2 * D * t))))

/-- Unapplied defining equation for `fisherFirstOrderSpatial`. -/
theorem fisherFirstOrderSpatial_def (D b ε : ℝ) :
    fisherFirstOrderSpatial D b ε = fun x t ↦ heatKernel D x t * Real.exp (-b * t) +
      ε * (Real.exp (-(x * √(b / D))) / (4 * √(D * b)) *
          TauCeti.Real.erfc ((2 * √(D * b) * t - x) / (2 * √(D * t))) +
        Real.exp (x * √(b / D)) / (4 * √(D * b)) *
          TauCeti.Real.erfc ((2 * √(D * b) * t + x) / (2 * √(D * t)))) -
      ε * (Real.exp (-(x * √(b / D))) / (4 * √(D * b)) *
          TauCeti.Real.erfc ((4 * √(D * b) * t - x) / (2 * √(2 * D * t))) +
        Real.exp (x * √(b / D)) / (4 * √(D * b)) *
          TauCeti.Real.erfc ((4 * √(D * b) * t + x) / (2 * √(2 * D * t)))) := by rfl

@[simp]
theorem fisherFirstOrderSpatial_apply (D b ε x t : ℝ) :
    fisherFirstOrderSpatial D b ε x t = heatKernel D x t * Real.exp (-b * t) +
      ε * (Real.exp (-(x * √(b / D))) / (4 * √(D * b)) *
          TauCeti.Real.erfc ((2 * √(D * b) * t - x) / (2 * √(D * t))) +
        Real.exp (x * √(b / D)) / (4 * √(D * b)) *
          TauCeti.Real.erfc ((2 * √(D * b) * t + x) / (2 * √(D * t)))) -
      ε * (Real.exp (-(x * √(b / D))) / (4 * √(D * b)) *
          TauCeti.Real.erfc ((4 * √(D * b) * t - x) / (2 * √(2 * D * t))) +
        Real.exp (x * √(b / D)) / (4 * √(D * b)) *
          TauCeti.Real.erfc ((4 * √(D * b) * t + x) / (2 * √(2 * D * t)))) := by rfl

/-- At `ε = 0`, `fisherFirstOrderSpatial` reduces immediately to the damped linear heat kernel. -/
theorem fisherFirstOrderSpatial_zero_eps (D b x t : ℝ) :
    fisherFirstOrderSpatial D b 0 x t = heatKernel D x t * Real.exp (-b * t) := by
  simp [fisherFirstOrderSpatial_apply]

private lemma mul_sqrt_div_eq_div_sqrt_mul {D b : ℝ} (hD : 0 < D) (hb : 0 < b) (x : ℝ) :
    x * √(b / D) = b * x / √(D * b) := by
  have h1 : √(b / D) * √(D * b) = b := by
    rw [← Real.sqrt_mul (by positivity),
      show b / D * (D * b) = b ^ 2 by field_simp [hD.ne'], Real.sqrt_sq hb.le]
  rw [eq_div_of_mul_eq (by positivity) h1]; ring

/-- Representation of `fisherFirstOrderSpatial` in terms of `erfcResolventKernel` at times `t` and
`2 * t` for `0 < D` and `0 < b`. -/
theorem fisherFirstOrderSpatial_eq_erfcResolventKernel
    {D b : ℝ} (hD : 0 < D) (hb : 0 < b) (ε x t : ℝ) :
    fisherFirstOrderSpatial D b ε x t = heatKernel D x t * Real.exp (-b * t) +
      ε * Real.exp (-b * t) * erfcResolventKernel D b x t -
      ε * Real.exp (-2 * b * t) * erfcResolventKernel D b x (2 * t) := by
  rw [fisherFirstOrderSpatial_apply, erfcResolventKernel_apply, erfcResolventKernel_apply,
    mul_sqrt_div_eq_div_sqrt_mul hD hb x]
  have hexp1 : Real.exp (-b * t) * Real.exp (b * t) = 1 := by rw [← Real.exp_add]; simp
  have hexp2 : Real.exp (-2 * b * t) * Real.exp (b * (2 * t)) = 1 := by
    rw [← Real.exp_add, show -2 * b * t + b * (2 * t) = 0 by ring, Real.exp_zero]
  rw [show 2 * √(D * b) * t = 2 * t * √(D * b) by ring,
    show 4 * √(D * b) * t = 2 * (2 * t) * √(D * b) by ring,
    show D * (2 * t) = 2 * D * t by ring]
  set A := Real.exp (-(b * x / √(D * b))) / (4 * √(D * b))
  set B := Real.exp (b * x / √(D * b)) / (4 * √(D * b))
  linear_combination
    -ε * (A * TauCeti.Real.erfc ((2 * t * √(D * b) - x) / (2 * √(D * t))) +
        B * TauCeti.Real.erfc ((2 * t * √(D * b) + x) / (2 * √(D * t)))) * hexp1 +
    ε * (A * TauCeti.Real.erfc ((2 * (2 * t) * √(D * b) - x) / (2 * √(2 * D * t))) +
        B * TauCeti.Real.erfc ((2 * (2 * t) * √(D * b) + x) / (2 * √(2 * D * t)))) * hexp2

/-- Spatial integrability of `erfcResolventKernel D b · t` for `0 < D`, `0 < b`, and `0 < t`. -/
theorem integrable_erfcResolventKernel {D b t : ℝ} (hD : 0 < D) (hb : 0 < b) (ht : 0 < t) :
    Integrable (fun x ↦ erfcResolventKernel D b x t) := by
  rw [funext (erfcResolventKernel_eq_convolution hD hb ht)]
  exact (integrable_yukawaKernel hD hb).integrable_convolution
    (ContinuousLinearMap.lsmul ℝ ℝ) (integrable_heatKernel hD ht)

/-- Spatial integrability of `fisherFirstOrderSpatial D b ε · t` for `0 < D`, `0 < b`, and
`0 < t`. -/
theorem integrable_fisherFirstOrderSpatial
    {D b t : ℝ} (hD : 0 < D) (hb : 0 < b) (ht : 0 < t) (ε : ℝ) :
    Integrable (fun x ↦ fisherFirstOrderSpatial D b ε x t) := by
  rw [funext fun x ↦ fisherFirstOrderSpatial_eq_erfcResolventKernel hD hb ε x t]
  exact (((integrable_heatKernel hD ht).mul_const (Real.exp (-b * t))).add
    ((integrable_erfcResolventKernel hD hb ht).const_mul (ε * Real.exp (-b * t)))).sub
    ((integrable_erfcResolventKernel hD hb (by positivity : 0 < 2 * t)).const_mul
      (ε * Real.exp (-2 * b * t)))

private lemma fourier_integrand_integrable {f : ℝ → ℂ} (hf : Integrable f) (s : ℝ) :
    Integrable (fun x : ℝ ↦ Complex.exp (↑(-2 * π * x * s) * Complex.I) • f x) := by
  have hpsi : Continuous (fun x : ℝ ↦ Complex.exp (↑(-2 * π * x * s) * Complex.I)) := by fun_prop
  refine hf.mono (hpsi.aestronglyMeasurable.smul hf.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma fourier_add_apply {f₁ f₂ : ℝ → ℂ} (hf₁ : Integrable f₁) (hf₂ : Integrable f₂)
    (s : ℝ) : 𝓕 (fun x ↦ f₁ x + f₂ x) s = 𝓕 f₁ s + 𝓕 f₂ s := by
  simp_rw [Real.fourier_real_eq_integral_exp_smul, smul_add]
  exact MeasureTheory.integral_add
    (fourier_integrand_integrable hf₁ s) (fourier_integrand_integrable hf₂ s)

private lemma fourier_sub_apply {f₁ f₂ : ℝ → ℂ} (hf₁ : Integrable f₁) (hf₂ : Integrable f₂)
    (s : ℝ) : 𝓕 (fun x ↦ f₁ x - f₂ x) s = 𝓕 f₁ s - 𝓕 f₂ s := by
  simp_rw [Real.fourier_real_eq_integral_exp_smul, smul_sub]
  exact MeasureTheory.integral_sub
    (fourier_integrand_integrable hf₁ s) (fourier_integrand_integrable hf₂ s)

private lemma fourier_const_mul_apply (c : ℂ) (f : ℝ → ℂ) (s : ℝ) :
    𝓕 (fun x ↦ c * f x) s = c * 𝓕 f s := by
  simp_rw [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul, mul_left_comm _ c]
  exact MeasureTheory.integral_const_mul c _

/-- Spatial Fourier transform of `fisherFirstOrderSpatial` equals `fisherFirstOrderFourier` for
`0 < D`, `0 < b`, and `0 < t`. -/
theorem fourier_fisherFirstOrderSpatial
    {D b t : ℝ} (hD : 0 < D) (hb : 0 < b) (ht : 0 < t) (ε s : ℝ) :
    𝓕 (fun x ↦ (fisherFirstOrderSpatial D b ε x t : ℂ)) s =
      (fisherFirstOrderFourier D b ε s t : ℂ) := by
  have h2t : 0 < 2 * t := by positivity
  let f₁ : ℝ → ℂ := fun x ↦ (Real.exp (-b * t) : ℂ) * (heatKernel D x t : ℂ)
  let f₂ : ℝ → ℂ := fun x ↦
    ((ε * Real.exp (-b * t) : ℝ) : ℂ) * (erfcResolventKernel D b x t : ℂ)
  let f₃ : ℝ → ℂ := fun x ↦
    ((ε * Real.exp (-2 * b * t) : ℝ) : ℂ) * (erfcResolventKernel D b x (2 * t) : ℂ)
  have hf₁ : Integrable f₁ :=
    (Complex.ofRealCLM.integrable_comp (integrable_heatKernel hD ht)).const_mul _
  have hf₂ : Integrable f₂ :=
    (Complex.ofRealCLM.integrable_comp (integrable_erfcResolventKernel hD hb ht)).const_mul _
  have hf₃ : Integrable f₃ :=
    (Complex.ofRealCLM.integrable_comp (integrable_erfcResolventKernel hD hb h2t)).const_mul _
  have hf₁₂ : Integrable (fun x ↦ f₁ x + f₂ x) := hf₁.add hf₂
  have hfun : (fun x ↦ (fisherFirstOrderSpatial D b ε x t : ℂ)) =
      fun x ↦ (f₁ x + f₂ x) - f₃ x := by
    ext x; dsimp only [f₁, f₂, f₃]
    rw [fisherFirstOrderSpatial_eq_erfcResolventKernel hD hb]; push_cast; ring
  rw [hfun, fourier_sub_apply hf₁₂ hf₃ s, fourier_add_apply hf₁ hf₂ s]
  dsimp only [f₁, f₂, f₃]
  rw [fourier_const_mul_apply, fourier_const_mul_apply, fourier_const_mul_apply,
    fourier_heatKernel hD ht s, fourier_erfcResolventKernel hD hb ht s,
    fourier_erfcResolventKernel hD hb h2t s, fisherFirstOrderFourier_apply,
    show heatKernelFourier D s (2 * t) = Real.exp (-2 * D * (2 * π * s) ^ 2 * t) by
      rw [heatKernelFourier_apply]; congr 1; ring]
  push_cast; ring

/-- As `t → 0⁺`, the two first-order nonlinear resolvent terms in `fisherFirstOrderSpatial` cancel
pointwise. -/
theorem fisherFirstOrderSpatial_nonlinear_tendsto_zero
    {D b : ℝ} (hD : 0 < D) (hb : 0 < b) (ε x : ℝ) :
    Tendsto
      (fun t ↦ fisherFirstOrderSpatial D b ε x t - heatKernel D x t * Real.exp (-b * t))
      (𝓝[>] 0) (𝓝 0) := by
  have hfun : (fun t ↦ fisherFirstOrderSpatial D b ε x t - heatKernel D x t * Real.exp (-b * t)) =
      fun t ↦ ε * Real.exp (-b * t) * erfcResolventKernel D b x t -
        ε * Real.exp (-2 * b * t) * erfcResolventKernel D b x (2 * t) := by
    ext t; rw [fisherFirstOrderSpatial_eq_erfcResolventKernel hD hb]; ring
  rw [hfun]
  have hexp1 : Tendsto (fun t : ℝ ↦ ε * Real.exp (-b * t)) (𝓝[>] 0) (𝓝 ε) := by
    have hc : Continuous (fun t : ℝ ↦ ε * Real.exp (-b * t)) := by fun_prop
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hexp2 : Tendsto (fun t : ℝ ↦ ε * Real.exp (-2 * b * t)) (𝓝[>] 0) (𝓝 ε) := by
    have hc : Continuous (fun t : ℝ ↦ ε * Real.exp (-2 * b * t)) := by fun_prop
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have h2t : Tendsto (fun t : ℝ ↦ 2 * t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun t : ℝ ↦ 2 * t) := by fun_prop
      simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht; exact mul_pos zero_lt_two (mem_Ioi.mp ht)
  simpa [sub_self] using (hexp1.mul (erfcResolventKernel_tendsto_yukawa hD hb x)).sub
    (hexp2.mul ((erfcResolventKernel_tendsto_yukawa hD hb x).comp h2t))

/-- Substituting `2 * D` instead of `2 * t` into `erfcResolventKernel` at `D = 1`, `b = 1`,
`t = 1`, `s = 1` produces denominator `1 + 2 * (2 * π) ^ 2` rather than `1 + (2 * π) ^ 2` in
frequency space. -/
theorem fourier_erfcResolventKernel_two_mul_D_ne :
    𝓕 (fun x ↦ ((Real.exp (-2 * 1 * 1) * erfcResolventKernel (2 * 1) 1 x 1 : ℝ) : ℂ)) 1 =
      ((Real.exp (-2 * (2 * π * 1) ^ 2) * Real.exp (-2) / (1 + 2 * (2 * π * 1) ^ 2) : ℝ) : ℂ) ∧
    𝓕 (fun x ↦ ((Real.exp (-2 * 1 * 1) * erfcResolventKernel (2 * 1) 1 x 1 : ℝ) : ℂ)) 1 ≠
      ((Real.exp (-2 * (2 * π * 1) ^ 2) * Real.exp (-2) / (1 + (2 * π * 1) ^ 2) : ℝ) : ℂ) := by
  have hft :
      𝓕 (fun x ↦ ((Real.exp (-2 * 1 * 1) * erfcResolventKernel (2 * 1) 1 x 1 : ℝ) : ℂ)) 1 =
        ((Real.exp (-2 * (2 * π * 1) ^ 2) * Real.exp (-2) /
          (1 + 2 * (2 * π * 1) ^ 2) : ℝ) : ℂ) := by
    have hfun : (fun x ↦ ((Real.exp (-2 * 1 * 1) * erfcResolventKernel (2 * 1) 1 x 1 : ℝ) : ℂ)) =
        fun x ↦ (Real.exp (-2 * 1 * 1) : ℂ) * (erfcResolventKernel (2 * 1) 1 x 1 : ℂ) := by
      ext x; push_cast; rfl
    rw [hfun, fourier_const_mul_apply,
      fourier_erfcResolventKernel (by norm_num : (0 : ℝ) < 2 * 1) zero_lt_one zero_lt_one 1,
      heatKernelFourier_apply]
    push_cast; ring_nf
  refine ⟨hft, ?_⟩
  rw [hft]; intro h
  have hreal := Complex.ofReal_inj.mp h
  have hnum_pos : 0 < Real.exp (-2 * (2 * π * 1) ^ 2) * Real.exp (-2) := by positivity
  have hd1 : (0 : ℝ) < 1 + 2 * (2 * π * 1) ^ 2 := by positivity
  have hd2 : (0 : ℝ) < 1 + (2 * π * 1) ^ 2 := by positivity
  rw [div_eq_div_iff hd1.ne' hd2.ne'] at hreal
  have heq := mul_left_cancel₀ hnum_pos.ne' hreal
  linarith [show 0 < (2 * π * 1) ^ 2 by positivity]

end

end Papers.arxiv_2008_01726
