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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.PDE.HeatKernel.Basic

/-!
# Core Definitions for Generalized Newell–Whitehead–Segel Equations

Shared definitions and `@[simp]` evaluation lemmas for the formalization of Luisiana X. Cundin,
*General Solution For Generalised Newell-Whitehead-Segel Equations* (`arXiv:2008.01726v1`).

## Main declarations

- `Papers.arxiv_2008_01726.heatKernel`: One-dimensional Green's heat kernel $G(x, t)$
  (Section 1, p. 4).
- `Papers.arxiv_2008_01726.heatKernelFourier`: Spatial Fourier transform $g(s, t)$ of the heat
  kernel in Bracewell's convention (Section 2, eq. `\ref{diffeqconvf}`).
- `Papers.arxiv_2008_01726.iteratedConv`: Iterated spatial convolution $f^{*(n+1)}$ with
  respect to Lebesgue measure (`MeasureTheory.convolution`).
- `Papers.arxiv_2008_01726.convolutionalNWS`: The $p$-fold convolutional Newell–Whitehead–Segel
  partial differential equation (Section 2, eq. `\ref{diffeqconv}`).
- `Papers.arxiv_2008_01726.fourierConvolutionalNWS`: The Fourier-transformed convolutional
  Newell–Whitehead–Segel equation (Section 2, eq. `\ref{diffeqconvf}`).
- `Papers.arxiv_2008_01726.convolutionalKernelH`: The Bernoulli integrating-factor kernel
  $h(s, t)$ (Section 2, eq. `\ref{convansw}` and `\ref{theoremconvsoln}`).
- `Papers.arxiv_2008_01726.convolutionalSpecificH`: Closed-form evaluated nonlinear kernel for
  $C(s) = 1$ (Section 2.1, eq. `\ref{specificsoln}`).
- `Papers.arxiv_2008_01726.singularityTime`: Critical blow-up time $t_0$ where $h(0, t_0) = 0$
  (Section 2.1, eq. `\ref{root}`).
- `Papers.arxiv_2008_01726.rootedHeatKernel` and
  `Papers.arxiv_2008_01726.rootedHeatKernelFourier`: The $n$-th root Green's kernel $G'(x, t)$
  and its spatial Fourier transform $g'(s, t)$ (Section 3, p. 11).
- `Papers.arxiv_2008_01726.multiplicativeNWS`: The classic $p$-th power multiplicative
  Newell–Whitehead–Segel partial differential equation (Section 3, eq. `\ref{classic}`).

## Source correspondence

Corresponds to `2020_Cundin_Gen_Soln_nonlinear_parabolic_pub.tex`
(`arXiv:2008.01726v1`), Sections 1–3.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for Section 3 statement repairs.
-/

namespace Papers.arxiv_2008_01726

open MeasureTheory Real
open scoped NNReal

@[expose] public section

/-- One-dimensional Green's heat kernel $G(x, t) = (4\pi D t)^{-1/2} \exp(-x^2 / (4 D t))$
for diffusivity $D > 0$ and time $t > 0$. -/
noncomputable def heatKernel (D x t : ℝ) : ℝ :=
  (√(4 * π * D * t))⁻¹ * Real.exp (-x ^ 2 / (4 * D * t))

@[simp]
theorem heatKernel_apply (D x t : ℝ) :
    heatKernel D x t = (√(4 * π * D * t))⁻¹ * Real.exp (-x ^ 2 / (4 * D * t)) :=
  rfl

/-- For `0 < D` and `0 < t`, `heatKernel D x t` coincides with `ProbabilityTheory.gaussianPDFReal`
centered at `0` with variance `2 * D * t`. -/
theorem heatKernel_eq_gaussianPDFReal {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (x : ℝ) :
    heatKernel D x t =
      ProbabilityTheory.gaussianPDFReal 0 (⟨2 * D * t, by positivity⟩ : ℝ≥0) x := by
  let v : ℝ≥0 := ⟨2 * D * t, by positivity⟩
  rw [heatKernel_apply, ProbabilityTheory.gaussianPDFReal_def (μ := 0) (v := v)]
  change (√(4 * π * D * t))⁻¹ * Real.exp (-x ^ 2 / (4 * D * t)) =
    (√(2 * π * (2 * D * t)))⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * (2 * D * t)))
  ring_nf

/-- For `0 < D` and `0 < t`, `heatKernel D x t` coincides with `TauCeti.heatKernel (D * t) x`. -/
theorem heatKernel_eq_tauCeti_heatKernel {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (x : ℝ) :
    heatKernel D x t = TauCeti.heatKernel (D * t) x := by
  rw [heatKernel_apply, TauCeti.heatKernel_apply, Module.finrank_self,
    Real.norm_eq_abs, sq_abs]
  have h4 : 0 < 4 * π * (D * t) := by positivity
  rw [Nat.cast_one, show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring, Real.rpow_neg h4.le,
    ← Real.sqrt_eq_rpow]
  congr 2 <;> ring

/-- Positivity of the heat kernel for `0 < D` and `0 < t`. -/
theorem heatKernel_pos {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (x : ℝ) :
    0 < heatKernel D x t := by
  rw [heatKernel_apply]
  positivity

/-- Spatial Fourier transform $g(s, t) = \exp(-D (2 \pi s)^2 t)$ of the 1D heat kernel in
Bracewell's convention $\mathscr{F}\{f\}(s) = \int_{\mathbb{R}} f(x) e^{-2\pi i s x}\, dx$. -/
noncomputable def heatKernelFourier (D s t : ℝ) : ℝ :=
  Real.exp (-D * (2 * π * s) ^ 2 * t)

@[simp]
theorem heatKernelFourier_apply (D s t : ℝ) :
    heatKernelFourier D s t = Real.exp (-D * (2 * π * s) ^ 2 * t) :=
  rfl

/-- Positivity of `heatKernelFourier` for all real parameters. -/
theorem heatKernelFourier_pos (D s t : ℝ) : 0 < heatKernelFourier D s t :=
  Real.exp_pos _

/-- Iterated spatial convolution $f^{*(n+1)}$ on `ℝ` with respect to Lebesgue measure (`volume`),
so `iteratedConv 0 f = f` and `iteratedConv (p - 1) f` is the $p$-fold convolution of $f$. -/
noncomputable def iteratedConv : ℕ → (ℝ → ℂ) → ℝ → ℂ
  | 0, f => f
  | n + 1, f =>
      MeasureTheory.convolution (iteratedConv n f) f
        (ContinuousLinearMap.mul ℝ ℂ) MeasureTheory.volume

@[simp]
theorem iteratedConv_zero (f : ℝ → ℂ) : iteratedConv 0 f = f :=
  rfl

@[simp]
theorem iteratedConv_succ (n : ℕ) (f : ℝ → ℂ) :
    iteratedConv (n + 1) f =
      MeasureTheory.convolution (iteratedConv n f) f
        (ContinuousLinearMap.mul ℝ ℂ) MeasureTheory.volume :=
  rfl

/-- The homogeneous $p$-fold convolutional Newell–Whitehead–Segel PDE (Section 2, eq. (1)):
$\partial_t u(x, t) - D \partial_x^2 u(x, t) + b u(x, t) - \epsilon (u(\cdot, t)^{*p})(x) = 0$,
encoded via spatial and temporal `deriv`. -/
noncomputable def convolutionalNWS (D b ε : ℝ) (p : ℕ) (u : ℝ → ℝ → ℂ) (x t : ℝ) : Prop :=
  deriv (fun τ ↦ u x τ) t - (D : ℂ) * deriv (deriv (fun ξ ↦ u ξ t)) x +
    (b : ℂ) * u x t - (ε : ℂ) * iteratedConv (p - 1) (fun ξ ↦ u ξ t) x = 0

theorem convolutionalNWS_iff (D b ε : ℝ) (p : ℕ) (u : ℝ → ℝ → ℂ) (x t : ℝ) :
    convolutionalNWS D b ε p u x t ↔
      deriv (fun τ ↦ u x τ) t - (D : ℂ) * deriv (deriv (fun ξ ↦ u ξ t)) x +
        (b : ℂ) * u x t - (ε : ℂ) * iteratedConv (p - 1) (fun ξ ↦ u ξ t) x = 0 :=
  Iff.rfl

/-- Fourier-space form of the $p$-fold convolutional Newell–Whitehead–Segel equation (eq. (2)):
$\partial_t \hat{u}(s, t) + (D (2\pi s)^2 + b) \hat{u}(s, t) - \epsilon \hat{u}(s, t)^p = 0$. -/
noncomputable def fourierConvolutionalNWS
    (D b ε : ℝ) (p : ℕ) (uHat : ℝ → ℝ → ℂ) (s t : ℝ) : Prop :=
  deriv (fun τ ↦ uHat s τ) t +
    ((D * (2 * π * s) ^ 2 + b : ℝ) : ℂ) * uHat s t -
    (ε : ℂ) * (uHat s t) ^ p = 0

theorem fourierConvolutionalNWS_iff
    (D b ε : ℝ) (p : ℕ) (uHat : ℝ → ℝ → ℂ) (s t : ℝ) :
    fourierConvolutionalNWS D b ε p uHat s t ↔
      deriv (fun τ ↦ uHat s τ) t +
        ((D * (2 * π * s) ^ 2 + b : ℝ) : ℂ) * uHat s t -
        (ε : ℂ) * (uHat s t) ^ p = 0 :=
  Iff.rfl

/-- Bernoulli integrating-factor kernel $h(s, t)$ for the convolutional NWS equation
(eq. `\ref{convansw}` and Theorem `\ref{theoremconvsoln}`):
$h(s, t) = e^{b(p-1)t} \left(C(s) - (p-1)\epsilon \int_0^t g(s, \tau)^{p-1}
e^{-b(p-1)\tau}\, d\tau\right)$. -/
noncomputable def convolutionalKernelH
    (D b ε : ℝ) (p : ℕ) (C : ℝ → ℂ) (s t : ℝ) : ℂ :=
  (Real.exp (b * ((p : ℝ) - 1) * t) : ℂ) *
    (C s - (((p : ℝ) - 1) * ε : ℂ) *
      ((∫ τ in (0 : ℝ)..t,
        (heatKernelFourier D s τ) ^ (p - 1) * Real.exp (-b * ((p : ℝ) - 1) * τ)) : ℂ))

@[simp]
theorem convolutionalKernelH_apply (D b ε : ℝ) (p : ℕ) (C : ℝ → ℂ) (s t : ℝ) :
    convolutionalKernelH D b ε p C s t =
      (Real.exp (b * ((p : ℝ) - 1) * t) : ℂ) *
        (C s - (((p : ℝ) - 1) * ε : ℂ) *
          ((∫ τ in (0 : ℝ)..t,
            (heatKernelFourier D s τ) ^ (p - 1) *
              Real.exp (-b * ((p : ℝ) - 1) * τ)) : ℂ)) :=
  rfl

/-- Explicitly evaluated normalized kernel $e^{-b(p-1)t} h(s, t)$ for $C(s) = 1$
(Section 2.1, eq. `\ref{specificsoln}`):
$1 - \frac{\epsilon}{b + D(2\pi s)^2} +
\epsilon \frac{e^{-(p-1)(D(2\pi s)^2 t + b t)}}{b + D(2\pi s)^2}$. -/
noncomputable def convolutionalSpecificH (D b ε : ℝ) (p : ℕ) (s t : ℝ) : ℝ :=
  1 - ε / (b + D * (2 * π * s) ^ 2) +
    ε * Real.exp (-((p : ℝ) - 1) * (D * (2 * π * s) ^ 2 * t + b * t)) /
      (b + D * (2 * π * s) ^ 2)

@[simp]
theorem convolutionalSpecificH_apply (D b ε : ℝ) (p : ℕ) (s t : ℝ) :
    convolutionalSpecificH D b ε p s t =
      1 - ε / (b + D * (2 * π * s) ^ 2) +
        ε * Real.exp (-((p : ℝ) - 1) * (D * (2 * π * s) ^ 2 * t + b * t)) /
          (b + D * (2 * π * s) ^ 2) :=
  rfl

/-- Critical zero-frequency singularity time
$t_0 = \frac{\log(|\epsilon / (\epsilon - b)|)}{b p - b}$
at which `convolutionalSpecificH D b ε p 0 t₀ = 0` (Section 2.1, eq. `\ref{root}`). -/
noncomputable def singularityTime (b ε : ℝ) (p : ℕ) : ℝ :=
  Real.log |ε / (ε - b)| / (b * (p : ℝ) - b)

@[simp]
theorem singularityTime_apply (b ε : ℝ) (p : ℕ) :
    singularityTime b ε p = Real.log |ε / (ε - b)| / (b * (p : ℝ) - b) :=
  rfl

/-- The $n$-th root Green's kernel $G'(x, t) = (G(x, t))^{1/n}$ used in Section 3 (p. 11). -/
noncomputable def rootedHeatKernel (D : ℝ) (n : ℕ) (x t : ℝ) : ℝ :=
  (heatKernel D x t) ^ ((1 : ℝ) / (n : ℝ))

@[simp]
theorem rootedHeatKernel_apply (D : ℝ) (n : ℕ) (x t : ℝ) :
    rootedHeatKernel D n x t = (heatKernel D x t) ^ ((1 : ℝ) / (n : ℝ)) :=
  rfl

/-- Spatial Fourier transform
$g'(s, t) = \frac{\sqrt{n}\, e^{-D(2\pi s)^2 n t}}{(4\pi D t)^{(1-n)/(2n)}}$
of the $n$-th root Green's kernel (Section 3, p. 11). -/
noncomputable def rootedHeatKernelFourier (D : ℝ) (n : ℕ) (s t : ℝ) : ℝ :=
  Real.sqrt n * Real.exp (-D * (2 * π * s) ^ 2 * (n : ℝ) * t) /
    (4 * π * D * t) ^ ((1 - (n : ℝ)) / (2 * (n : ℝ)))

@[simp]
theorem rootedHeatKernelFourier_apply (D : ℝ) (n : ℕ) (s t : ℝ) :
    rootedHeatKernelFourier D n s t =
      Real.sqrt n * Real.exp (-D * (2 * π * s) ^ 2 * (n : ℝ) * t) /
        (4 * π * D * t) ^ ((1 - (n : ℝ)) / (2 * (n : ℝ))) :=
  rfl

/-- The classic $p$-th power multiplicative Newell–Whitehead–Segel PDE (Section 3,
eq. `\ref{classic}`):
$\partial_t u(x, t) - D \partial_x^2 u(x, t) + b u(x, t) - \epsilon u(x, t)^p = 0$. -/
noncomputable def multiplicativeNWS (D b ε : ℝ) (p : ℕ) (u : ℝ → ℝ → ℂ) (x t : ℝ) : Prop :=
  deriv (fun τ ↦ u x τ) t - (D : ℂ) * deriv (deriv (fun ξ ↦ u ξ t)) x +
    (b : ℂ) * u x t - (ε : ℂ) * (u x t) ^ p = 0

theorem multiplicativeNWS_iff (D b ε : ℝ) (p : ℕ) (u : ℝ → ℝ → ℂ) (x t : ℝ) :
    multiplicativeNWS D b ε p u x t ↔
      deriv (fun τ ↦ u x τ) t - (D : ℂ) * deriv (deriv (fun ξ ↦ u ξ t)) x +
        (b : ℂ) * u x t - (ε : ℂ) * (u x t) ^ p = 0 :=
  Iff.rfl

end

end Papers.arxiv_2008_01726
