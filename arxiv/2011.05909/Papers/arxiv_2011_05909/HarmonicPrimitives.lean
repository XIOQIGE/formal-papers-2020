module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhangchi Chen, "Directed harmonic currents
   near non-hyperbolic linearized singularities", arXiv:2011.05909v1,
   https://arxiv.org/abs/2011.05909, DOI: https://doi.org/10.1017/etds.2022.46. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Periodic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Complex.UpperHalfPlane.Primitive

import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Harmonic Primitives, Zero-Mode Extractors, and Periodic Holomorphic Gluing

This module develops periodic zero-mode integral extractors, complex Wirtinger gradient and
wedge-integral primitives, trigonometric period-orthogonality identities, and holomorphic periodic
gluing lemmas under standard Lean axioms, supporting Fourier–Laplace expansions and
Poisson–Herglotz representations of leafwise positive harmonic functions.

## Main declarations

* `Papers.arxiv_2011_05909.periodicZeroModeA0`,
  `Papers.arxiv_2011_05909.periodicZeroModeB0`,
  `Papers.arxiv_2011_05909.stripZeroModeB0`,
  `Papers.arxiv_2011_05909.periodicFourierTerm`: explicit integral extractors for zero-mode
  coefficients and nonzero Fourier–Laplace modes of `2πb`-periodic harmonic functions, together
  with joint measurability lemmas.
* `Papers.arxiv_2011_05909.complexWirtingerGrad`,
  `Papers.arxiv_2011_05909.differentiableOn_complexWirtingerGrad`,
  `Papers.arxiv_2011_05909.wedgeIntegral_complexWirtingerGrad_re`: complex Wirtinger gradient of
  a real harmonic function on `ℂ` and recovery of real harmonic increments via axis-parallel
  complex wedge integrals.
* `Papers.arxiv_2011_05909.wedgeIntegral_qParam_zpow`,
  `Papers.arxiv_2011_05909.periodic_glued_holomorphic`: explicit wedge integrals of integer
  powers of `Function.Periodic.qParam` and holomorphic gluing of locally periodic functions across
  vertical strips.

## Source correspondence

* `lelong.tex`, Section 4 (`Lemma 4.1 \label{lem:periodic}`,
  lines 468–498) and Section 6 (`Lemma 6.1`, lines 946–960): zero-mode coefficient definitions,
  nonzero mode terms, and holomorphic primitive infrastructure.
-/

public section

noncomputable section

open Complex Filter InnerProductSpace MeasureTheory Metric Set
open scoped Real Topology ENNReal Interval

namespace Papers.arxiv_2011_05909

/-- Explicit zero-mode constant term `(2πb)⁻¹ ∫ u in 0..(2πb), F u` of a `2πb`-periodic harmonic
function `F` along the boundary line `v = 0`. -/
def periodicZeroModeA0 (b : ℕ) (F : ℂ → ℝ) : ℝ :=
  (2 * Real.pi * (b : ℝ))⁻¹ * ∫ u in (0 : ℝ)..(2 * Real.pi * (b : ℝ)), F u

/-- Unfolding identity for `periodicZeroModeA0`. -/
theorem periodicZeroModeA0_def (b : ℕ) (F : ℂ → ℝ) :
    periodicZeroModeA0 b F =
      (2 * Real.pi * (b : ℝ))⁻¹ * ∫ u in (0 : ℝ)..(2 * Real.pi * (b : ℝ)), F u := by
  rfl

/-- Explicit zero-mode linear slope `(2πb)⁻¹ ∫ u in 0..(2πb), (F (u + i) - F u)` of a
`2πb`-periodic harmonic function `F` on the upper half-plane. -/
def periodicZeroModeB0 (b : ℕ) (F : ℂ → ℝ) : ℝ :=
  (2 * Real.pi * (b : ℝ))⁻¹ *
    ∫ u in (0 : ℝ)..(2 * Real.pi * (b : ℝ)), (F (u + Complex.I) - F u)

/-- Unfolding identity for `periodicZeroModeB0`. -/
theorem periodicZeroModeB0_def (b : ℕ) (F : ℂ → ℝ) :
    periodicZeroModeB0 b F =
      (2 * Real.pi * (b : ℝ))⁻¹ *
        ∫ u in (0 : ℝ)..(2 * Real.pi * (b : ℝ)), (F (u + Complex.I) - F u) := by
  rfl

/-- Explicit upper-boundary zero-mode coefficient
`(2πb C)⁻¹ ∫ u in 0..(2πb), F (u + C i)` of a `2πb`-periodic harmonic function `F` on a horizontal
strip of height `C > 0`. -/
def stripZeroModeB0 (b : ℕ) (C : ℝ) (F : ℂ → ℝ) : ℝ :=
  (2 * Real.pi * (b : ℝ) * C)⁻¹ *
    ∫ u in (0 : ℝ)..(2 * Real.pi * (b : ℝ)), F (u + C * Complex.I)

/-- Unfolding identity for `stripZeroModeB0`. -/
theorem stripZeroModeB0_def (b : ℕ) (C : ℝ) (F : ℂ → ℝ) :
    stripZeroModeB0 b C F =
      (2 * Real.pi * (b : ℝ) * C)⁻¹ *
        ∫ u in (0 : ℝ)..(2 * Real.pi * (b : ℝ)), F (u + C * Complex.I) := by
  rfl

/-- The `k`-th nonzero Fourier–Laplace mode
`a_k exp(k v / b) cos(k u / b) + b_k exp(k v / b) sin(k u / b)` (`k ∈ ℤ \ {0}`). -/
def periodicFourierTerm (b : ℕ) (a b_coeff : {k : ℤ // k ≠ 0} → ℝ) (u v : ℝ)
    (k : {k : ℤ // k ≠ 0}) : ℝ :=
  a k * Real.exp (((k : ℤ) : ℝ) * v / (b : ℝ)) * Real.cos (((k : ℤ) : ℝ) * u / (b : ℝ)) +
    b_coeff k * Real.exp (((k : ℤ) : ℝ) * v / (b : ℝ)) *
      Real.sin (((k : ℤ) : ℝ) * u / (b : ℝ))

/-- Unfolding identity for `periodicFourierTerm`. -/
theorem periodicFourierTerm_def (b : ℕ) (a b_coeff : {k : ℤ // k ≠ 0} → ℝ) (u v : ℝ)
    (k : {k : ℤ // k ≠ 0}) :
    periodicFourierTerm b a b_coeff u v k =
      a k * Real.exp (((k : ℤ) : ℝ) * v / (b : ℝ)) * Real.cos (((k : ℤ) : ℝ) * u / (b : ℝ)) +
        b_coeff k * Real.exp (((k : ℤ) : ℝ) * v / (b : ℝ)) *
          Real.sin (((k : ℤ) : ℝ) * u / (b : ℝ)) := by
  rfl

/-- Evaluation formula for `periodicFourierTerm`. -/
@[simp, grind =]
theorem periodicFourierTerm_apply (b : ℕ) (a b_coeff : {k : ℤ // k ≠ 0} → ℝ) (u v : ℝ)
    (k : {k : ℤ // k ≠ 0}) :
    periodicFourierTerm b a b_coeff u v k =
      a k * Real.exp (((k : ℤ) : ℝ) * v / (b : ℝ)) * Real.cos (((k : ℤ) : ℝ) * u / (b : ℝ)) +
        b_coeff k * Real.exp (((k : ℤ) : ℝ) * v / (b : ℝ)) *
          Real.sin (((k : ℤ) : ℝ) * u / (b : ℝ)) := by
  rfl

/-- Measurability of `α ↦ periodicZeroModeA0 b (F α)` for jointly measurable families `F`. -/
theorem measurable_periodicZeroModeA0 {α : Type*} [MeasurableSpace α] (b : ℕ)
    {F : α → ℂ → ℝ} (hF : Measurable (fun p : α × ℝ ↦ F p.1 p.2)) :
    Measurable (fun x : α ↦ periodicZeroModeA0 b (F x)) := by
  have hle : (0 : ℝ) ≤ 2 * Real.pi * (b : ℝ) := by positivity
  simp only [periodicZeroModeA0, intervalIntegral.integral_of_le hle]
  exact ((hF.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioc 0 (2 * Real.pi * (b : ℝ))))).measurable).const_mul _

/-- Measurability of `α ↦ periodicZeroModeB0 b (F α)` for jointly measurable families `F`. -/
theorem measurable_periodicZeroModeB0 {α : Type*} [MeasurableSpace α] (b : ℕ)
    {F : α → ℂ → ℝ}
    (hF0 : Measurable (fun p : α × ℝ ↦ F p.1 p.2))
    (hF1 : Measurable (fun p : α × ℝ ↦ F p.1 (p.2 + Complex.I))) :
    Measurable (fun x : α ↦ periodicZeroModeB0 b (F x)) := by
  have hle : (0 : ℝ) ≤ 2 * Real.pi * (b : ℝ) := by positivity
  simp only [periodicZeroModeB0, intervalIntegral.integral_of_le hle]
  exact (((hF1.sub hF0).stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioc 0 (2 * Real.pi * (b : ℝ))))).measurable).const_mul _

/-- Measurability of `α ↦ stripZeroModeB0 b C (F α)` for jointly measurable families `F`. -/
theorem measurable_stripZeroModeB0 {α : Type*} [MeasurableSpace α] (b : ℕ) (C : ℝ)
    {F : α → ℂ → ℝ}
    (hFC : Measurable (fun p : α × ℝ ↦ F p.1 (p.2 + C * Complex.I))) :
    Measurable (fun x : α ↦ stripZeroModeB0 b C (F x)) := by
  have hle : (0 : ℝ) ≤ 2 * Real.pi * (b : ℝ) := by positivity
  simp only [stripZeroModeB0, intervalIntegral.integral_of_le hle]
  exact ((hFC.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioc 0 (2 * Real.pi * (b : ℝ))))).measurable).const_mul _

/-- Convexity of a complex rectangle `s ×ℂ t` generated by convex real sets `s` and `t`. -/
theorem convex_reProdIm {s t : Set ℝ} (hs : Convex ℝ s) (ht : Convex ℝ t) :
    Convex ℝ (s ×ℂ t) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  refine ⟨?_, ?_⟩
  · simpa only [mem_preimage, add_re, smul_re, smul_eq_mul] using hs hz₁.1 hz₂.1 ha hb hab
  · simpa only [mem_preimage, add_im, smul_im, smul_eq_mul] using ht hz₁.2 hz₂.2 ha hb hab

/-- Complex Wirtinger gradient `(∂_x F)(z) - i (∂_y F)(z)` associated to a real-valued function
`F : ℂ → ℝ`. -/
def complexWirtingerGrad (F : ℂ → ℝ) (z : ℂ) : ℂ :=
  (fderiv ℝ F z 1 : ℂ) - Complex.I * (fderiv ℝ F z Complex.I : ℂ)

/-- Unfolding identity for `complexWirtingerGrad`. -/
theorem complexWirtingerGrad_def (F : ℂ → ℝ) (z : ℂ) :
    complexWirtingerGrad F z =
      (fderiv ℝ F z 1 : ℂ) - Complex.I * (fderiv ℝ F z Complex.I : ℂ) := by
  rfl

/-- Holomorphicity of `complexWirtingerGrad F` on any set `U` where `F` is harmonic in a
neighborhood of each point. -/
theorem differentiableOn_complexWirtingerGrad {F : ℂ → ℝ} {U : Set ℂ}
    (hF : HarmonicOnNhd F U) : DifferentiableOn ℂ (complexWirtingerGrad F) U := by
  intro z hz
  exact (HarmonicAt.differentiableAt_complex_partial (hF z hz)).differentiableWithinAt

/-- Real part of `complexWirtingerGrad F z`, equal to the horizontal directional derivative
`fderiv ℝ F z 1`. -/
theorem complexWirtingerGrad_re (F : ℂ → ℝ) (z : ℂ) :
    (complexWirtingerGrad F z).re = fderiv ℝ F z 1 := by
  simp [complexWirtingerGrad]

/-- Real part of `i * complexWirtingerGrad F z`, equal to the vertical directional derivative
`fderiv ℝ F z i`. -/
theorem I_mul_complexWirtingerGrad_re (F : ℂ → ℝ) (z : ℂ) :
    (Complex.I * complexWirtingerGrad F z).re = fderiv ℝ F z Complex.I := by
  simp [complexWirtingerGrad, mul_sub, ← mul_assoc]

/-- Horizontal line derivative of `x ↦ F (x + i v)` expressed via `(complexWirtingerGrad F).re`. -/
theorem hasDerivAt_real_line_horiz {F : ℂ → ℝ} {u v : ℝ}
    (hd : DifferentiableAt ℝ F ((u : ℂ) + (v : ℂ) * Complex.I)) :
    HasDerivAt (fun x : ℝ ↦ F ((x : ℂ) + (v : ℂ) * Complex.I))
      ((complexWirtingerGrad F ((u : ℂ) + (v : ℂ) * Complex.I)).re) u := by
  rw [complexWirtingerGrad_re]
  have hmap : HasDerivAt (fun x : ℝ ↦ (x : ℂ) + (v : ℂ) * Complex.I) 1 u := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).add_const ((v : ℂ) * Complex.I)
  exact hd.hasFDerivAt.comp_hasDerivAt u hmap

/-- Vertical line derivative of `y ↦ F (u + i y)` expressed via
`(i * complexWirtingerGrad F).re`. -/
theorem hasDerivAt_real_line_vert {F : ℂ → ℝ} {u v : ℝ}
    (hd : DifferentiableAt ℝ F ((u : ℂ) + (v : ℂ) * Complex.I)) :
    HasDerivAt (fun y : ℝ ↦ F ((u : ℂ) + (y : ℂ) * Complex.I))
      ((Complex.I * complexWirtingerGrad F ((u : ℂ) + (v : ℂ) * Complex.I)).re) v := by
  rw [I_mul_complexWirtingerGrad_re]
  have hmap : HasDerivAt (fun y : ℝ ↦ (u : ℂ) + (y : ℂ) * Complex.I) Complex.I v := by
    have h1 : HasDerivAt (fun y : ℝ ↦ (y : ℂ) * Complex.I) ((1 : ℂ) * Complex.I) v :=
      (Complex.ofRealCLM.hasDerivAt (x := v)).mul_const Complex.I
    simpa using h1.const_add (u : ℂ)
  exact hd.hasFDerivAt.comp_hasDerivAt v hmap

/-- Fundamental theorem of calculus for the real part of the axis-parallel `Complex.wedgeIntegral`
of `complexWirtingerGrad F` between `z₀` and `z`. -/
theorem wedgeIntegral_complexWirtingerGrad_re {F : ℂ → ℝ} {U : Set ℂ}
    (hF : HarmonicOnNhd F U) {z₀ z : ℂ}
    (hh : ∀ x ∈ [[z₀.re, z.re]], (x : ℂ) + (z₀.im : ℂ) * Complex.I ∈ U)
    (hv : ∀ y ∈ [[z₀.im, z.im]], (z.re : ℂ) + (y : ℂ) * Complex.I ∈ U) :
    (Complex.wedgeIntegral z₀ z (complexWirtingerGrad F)).re = F z - F z₀ := by
  have hg_cont : ContinuousOn (complexWirtingerGrad F) U :=
    (differentiableOn_complexWirtingerGrad hF).continuousOn
  have hint_h : IntervalIntegrable
      (fun x : ℝ ↦ complexWirtingerGrad F ((x : ℂ) + (z₀.im : ℂ) * Complex.I))
      volume z₀.re z.re :=
    (hg_cont.comp (by fun_prop) (fun x hx ↦ hh x hx)).intervalIntegrable
  have hint_v : IntervalIntegrable
      (fun y : ℝ ↦ complexWirtingerGrad F ((z.re : ℂ) + (y : ℂ) * Complex.I))
      volume z₀.im z.im :=
    (hg_cont.comp (by fun_prop) (fun y hy ↦ hv y hy)).intervalIntegrable
  have hre_h : (∫ x in z₀.re..z.re,
      complexWirtingerGrad F ((x : ℂ) + (z₀.im : ℂ) * Complex.I)).re =
      F ((z.re : ℂ) + (z₀.im : ℂ) * Complex.I) - F z₀ := by
    have hcomm := Complex.reCLM.intervalIntegral_comp_comm hint_h
    rw [← Complex.reCLM_apply, ← hcomm]
    have hint_re : IntervalIntegrable
        (fun x : ℝ ↦ (complexWirtingerGrad F ((x : ℂ) + (z₀.im : ℂ) * Complex.I)).re)
        volume z₀.re z.re :=
      ⟨Complex.reCLM.integrable_comp hint_h.1, Complex.reCLM.integrable_comp hint_h.2⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ F ((x : ℂ) + (z₀.im : ℂ) * Complex.I))
      (f' := fun x : ℝ ↦ (complexWirtingerGrad F ((x : ℂ) + (z₀.im : ℂ) * Complex.I)).re)
      (fun x hx ↦ hasDerivAt_real_line_horiz
        ((hF _ (hh x hx)).1.differentiableAt two_ne_zero))
      hint_re
    simpa [re_add_im] using hftc
  have hre_v : (Complex.I • ∫ y in z₀.im..z.im,
      complexWirtingerGrad F ((z.re : ℂ) + (y : ℂ) * Complex.I)).re =
      F z - F ((z.re : ℂ) + (z₀.im : ℂ) * Complex.I) := by
    have hint_Iv : IntervalIntegrable
        (fun y : ℝ ↦ Complex.I * complexWirtingerGrad F ((z.re : ℂ) + (y : ℂ) * Complex.I))
        volume z₀.im z.im := hint_v.const_mul Complex.I
    have hsmul : Complex.I • (∫ y in z₀.im..z.im,
        complexWirtingerGrad F ((z.re : ℂ) + (y : ℂ) * Complex.I)) =
        ∫ y in z₀.im..z.im,
          Complex.I * complexWirtingerGrad F ((z.re : ℂ) + (y : ℂ) * Complex.I) := by
      simpa only [smul_eq_mul] using
        (intervalIntegral.integral_const_mul Complex.I
          (fun y : ℝ ↦ complexWirtingerGrad F ((z.re : ℂ) + (y : ℂ) * Complex.I))).symm
    have hint_re : IntervalIntegrable
        (fun y : ℝ ↦ (Complex.I * complexWirtingerGrad F ((z.re : ℂ) + (y : ℂ) * Complex.I)).re)
        volume z₀.im z.im :=
      ⟨Complex.reCLM.integrable_comp hint_Iv.1, Complex.reCLM.integrable_comp hint_Iv.2⟩
    rw [hsmul, ← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hint_Iv]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ ↦ F ((z.re : ℂ) + (y : ℂ) * Complex.I))
      (f' := fun y : ℝ ↦
        (Complex.I * complexWirtingerGrad F ((z.re : ℂ) + (y : ℂ) * Complex.I)).re)
      (fun y hy ↦ hasDerivAt_real_line_vert
        ((hF _ (hv y hy)).1.differentiableAt two_ne_zero))
      hint_re
    simpa [re_add_im] using hftc
  simp only [Complex.wedgeIntegral, add_re, hre_h, hre_v]
  ring

/-- Vanishing of the full-period integral `∫_{0}^{2πb} exp(i n t / b) dt` for nonzero integers `n`
and positive integers `b ≥ 1`. -/
theorem integral_exp_int_mul_period {b : ℕ} (hb : 1 ≤ b) {n : ℤ} (hn : n ≠ 0) :
    ∫ t in (0 : ℝ)..(2 * Real.pi * (b : ℝ)),
      Complex.exp (Complex.I * (n : ℂ) * (t : ℂ) / (b : ℝ)) = 0 := by
  have hb_ne : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
  let c : ℂ := Complex.I * (n : ℂ) / (b : ℂ)
  have hc_ne : c ≠ 0 := div_ne_zero (mul_ne_zero Complex.I_ne_zero hn_ne) hb_ne
  have hderiv : ∀ t ∈ [[(0 : ℝ), 2 * Real.pi * (b : ℝ)]],
      HasDerivAt (fun x : ℝ ↦ c⁻¹ * Complex.exp (c * (x : ℂ)))
        (Complex.exp (Complex.I * (n : ℂ) * (t : ℂ) / (b : ℝ))) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ ↦ c * (x : ℂ)) (c * 1) t :=
      (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
    refine ((h1.cexp).const_mul c⁻¹).congr_deriv ?_
    have hmul : c⁻¹ * (Complex.exp (c * (t : ℂ)) * (c * 1)) = Complex.exp (c * (t : ℂ)) := by
      calc
        c⁻¹ * (Complex.exp (c * (t : ℂ)) * (c * 1))
          = (c⁻¹ * c) * Complex.exp (c * (t : ℂ)) := by ring
        _ = Complex.exp (c * (t : ℂ)) := by rw [inv_mul_cancel₀ hc_ne, one_mul]
    rw [hmul]
    congr 1
    simp only [c, ofReal_natCast]
    ring
  have hint : IntervalIntegrable
      (fun x : ℝ ↦ Complex.exp (Complex.I * (n : ℂ) * (x : ℂ) / (b : ℝ)))
      volume 0 (2 * Real.pi * (b : ℝ)) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hexp : c * ((2 * Real.pi * (b : ℝ) : ℝ) : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
    simp only [c, ofReal_mul, ofReal_ofNat, ofReal_natCast]
    field_simp [hb_ne]
  rw [hexp, Complex.exp_int_mul_two_pi_mul_I, ofReal_zero, mul_zero, Complex.exp_zero, sub_self]

/-- Vanishing of the full-period integral `∫_{0}^{2πb} cos(n u / b) du` for `n ≠ 0` and `b ≥ 1`. -/
theorem integral_cos_int_mul_period {b : ℕ} (hb : 1 ≤ b) {n : ℤ} (hn : n ≠ 0) :
    ∫ u in (0 : ℝ)..(2 * Real.pi * (b : ℝ)),
      Real.cos (((n : ℤ) : ℝ) * u / (b : ℝ)) = 0 := by
  have hexp := congrArg Complex.re (integral_exp_int_mul_period hb hn)
  have hint : IntervalIntegrable
      (fun u : ℝ ↦ Complex.exp (Complex.I * (n : ℂ) * (u : ℂ) / (b : ℝ)))
      volume 0 (2 * Real.pi * (b : ℝ)) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [zero_re, ← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hint] at hexp
  refine (intervalIntegral.integral_congr fun u _ ↦ ?_).trans hexp
  have harg : Complex.I * (n : ℂ) * (u : ℂ) / (b : ℝ) =
      (((n : ℝ) * u / (b : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  change Real.cos ((n : ℝ) * u / (b : ℝ)) =
    (Complex.exp (Complex.I * (n : ℂ) * (u : ℂ) / (b : ℝ))).re
  rw [harg, Complex.exp_ofReal_mul_I_re]

/-- Vanishing of the full-period integral `∫_{0}^{2πb} sin(n u / b) du` for `n ≠ 0` and `b ≥ 1`. -/
theorem integral_sin_int_mul_period {b : ℕ} (hb : 1 ≤ b) {n : ℤ} (hn : n ≠ 0) :
    ∫ u in (0 : ℝ)..(2 * Real.pi * (b : ℝ)),
      Real.sin (((n : ℤ) : ℝ) * u / (b : ℝ)) = 0 := by
  have hexp := congrArg Complex.im (integral_exp_int_mul_period hb hn)
  have hint : IntervalIntegrable
      (fun u : ℝ ↦ Complex.exp (Complex.I * (n : ℂ) * (u : ℂ) / (b : ℝ)))
      volume 0 (2 * Real.pi * (b : ℝ)) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [zero_im, ← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hint] at hexp
  refine (intervalIntegral.integral_congr fun u _ ↦ ?_).trans hexp
  have harg : Complex.I * (n : ℂ) * (u : ℂ) / (b : ℝ) =
      (((n : ℝ) * u / (b : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  change Real.sin ((n : ℝ) * u / (b : ℝ)) =
    (Complex.exp (Complex.I * (n : ℂ) * (u : ℂ) / (b : ℝ))).im
  rw [harg, Complex.exp_ofReal_mul_I_im]

/-- Closed-form evaluation of `Complex.wedgeIntegral 0 (u + i v)` on integer powers of
`Function.Periodic.qParam (2πb)`. -/
theorem wedgeIntegral_qParam_zpow {b : ℕ} (hb : 1 ≤ b) (n : ℤ) (u v : ℝ) :
    Complex.wedgeIntegral 0 ((u : ℂ) + (v : ℂ) * Complex.I)
      (fun z ↦ Function.Periodic.qParam (2 * Real.pi * (b : ℝ)) z ^ n) =
      if n = 0 then (u : ℂ) + (v : ℂ) * Complex.I
      else ((b : ℂ) / (Complex.I * (n : ℂ))) *
        (Complex.exp (Complex.I * (n : ℂ) * ((u : ℂ) + (v : ℂ) * Complex.I) / (b : ℂ)) - 1) := by
  have hb_ne : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi_ne : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
  have hq_eq : ∀ z : ℂ,
      Function.Periodic.qParam (2 * Real.pi * (b : ℝ)) z ^ n =
        Complex.exp (Complex.I * (n : ℂ) * z / (b : ℂ)) := by
    intro z
    rw [Function.Periodic.qParam, ← Complex.exp_int_mul]
    congr 1; push_cast; field_simp [hb_ne, hpi_ne]
  simp_rw [hq_eq]
  split_ifs with hn
  · subst hn; simp [Complex.wedgeIntegral, smul_eq_mul, mul_comm Complex.I]
  · have hn_ne : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
    let c : ℂ := Complex.I * (n : ℂ) / (b : ℂ)
    have hc_ne : c ≠ 0 := div_ne_zero (mul_ne_zero Complex.I_ne_zero hn_ne) hb_ne
    have hcinv : c⁻¹ = (b : ℂ) / (Complex.I * (n : ℂ)) := by simp [c]
    have h_horiz : ∫ x in (0 : ℝ)..u, Complex.exp (Complex.I * (n : ℂ) * (x : ℂ) / (b : ℂ)) =
        c⁻¹ * (Complex.exp (c * (u : ℂ)) - 1) := by
      have hderiv : ∀ x ∈ [[(0 : ℝ), u]],
          HasDerivAt (fun t : ℝ ↦ c⁻¹ * Complex.exp (c * (t : ℂ)))
            (Complex.exp (Complex.I * (n : ℂ) * (x : ℂ) / (b : ℂ))) x := by
        intro x _
        have h1 : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) (c * 1) x :=
          (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
        refine ((h1.cexp).const_mul c⁻¹).congr_deriv ?_
        have hmul : c⁻¹ * (Complex.exp (c * (x : ℂ)) * (c * 1)) = Complex.exp (c * (x : ℂ)) := by
          calc
            c⁻¹ * (Complex.exp (c * (x : ℂ)) * (c * 1))
              = (c⁻¹ * c) * Complex.exp (c * (x : ℂ)) := by ring
            _ = Complex.exp (c * (x : ℂ)) := by rw [inv_mul_cancel₀ hc_ne, one_mul]
        rw [hmul]; congr 1; simp only [c]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      simp [mul_sub]
    have h_vert : Complex.I • (∫ y in (0 : ℝ)..v,
        Complex.exp (Complex.I * (n : ℂ) * ((u : ℂ) + (y : ℂ) * Complex.I) / (b : ℂ))) =
        c⁻¹ * (Complex.exp (c * ((u : ℂ) + (v : ℂ) * Complex.I)) -
          Complex.exp (c * (u : ℂ))) := by
      have hderiv : ∀ y ∈ [[(0 : ℝ), v]],
          HasDerivAt (fun t : ℝ ↦
            (c * Complex.I)⁻¹ * Complex.exp (c * ((u : ℂ) + (t : ℂ) * Complex.I)))
            (Complex.exp (Complex.I * (n : ℂ) * ((u : ℂ) + (y : ℂ) * Complex.I) / (b : ℂ))) y := by
        intro y _
        have hlin : HasDerivAt (fun t : ℝ ↦ c * ((u : ℂ) + (t : ℂ) * Complex.I))
            (c * Complex.I) y := by
          have h0 : HasDerivAt (fun t : ℝ ↦ (u : ℂ) + (t : ℂ) * Complex.I) Complex.I y := by
            simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I).const_add
              (u : ℂ)
          simpa using h0.const_mul c
        refine (hlin.cexp.const_mul (c * Complex.I)⁻¹).congr_deriv ?_
        have hcI_ne : c * Complex.I ≠ 0 := mul_ne_zero hc_ne Complex.I_ne_zero
        have hmul : (c * Complex.I)⁻¹ *
            (Complex.exp (c * ((u : ℂ) + (y : ℂ) * Complex.I)) * (c * Complex.I)) =
            Complex.exp (c * ((u : ℂ) + (y : ℂ) * Complex.I)) := by
          calc
            (c * Complex.I)⁻¹ *
                (Complex.exp (c * ((u : ℂ) + (y : ℂ) * Complex.I)) * (c * Complex.I))
              = ((c * Complex.I)⁻¹ * (c * Complex.I)) *
                  Complex.exp (c * ((u : ℂ) + (y : ℂ) * Complex.I)) := by ring
            _ = Complex.exp (c * ((u : ℂ) + (y : ℂ) * Complex.I)) := by
                  rw [inv_mul_cancel₀ hcI_ne, one_mul]
        rw [hmul]; congr 1; simp only [c]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      simp only [smul_eq_mul, mul_inv_rev, ofReal_zero, zero_mul, add_zero]
      have hI : Complex.I * (Complex.I⁻¹ * c⁻¹) = c⁻¹ := by
        rw [← mul_assoc, mul_inv_cancel₀ Complex.I_ne_zero, one_mul]
      calc
        Complex.I * (Complex.I⁻¹ * c⁻¹ * Complex.exp (c * ((u : ℂ) + (v : ℂ) * Complex.I)) -
            Complex.I⁻¹ * c⁻¹ * Complex.exp (c * (u : ℂ)))
          = (Complex.I * (Complex.I⁻¹ * c⁻¹)) *
              (Complex.exp (c * ((u : ℂ) + (v : ℂ) * Complex.I)) -
                Complex.exp (c * (u : ℂ))) := by ring
        _ = c⁻¹ * (Complex.exp (c * ((u : ℂ) + (v : ℂ) * Complex.I)) -
              Complex.exp (c * (u : ℂ))) := by rw [hI]
    simp only [Complex.wedgeIntegral, zero_re, zero_im, ofReal_zero, zero_mul, add_zero,
      add_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_im, mul_im,
      ofReal_re, zero_add]
    rw [h_horiz, h_vert, ← mul_add, sub_add_sub_cancel', hcinv]
    congr 2; simp only [c]; ring_nf

/-- Holomorphic `P`-periodic extension of a function holomorphic on `(-δ, P + δ) ×ℂ Vim` that
satisfies `g (z + P) = g z` on the overlap strip `(-δ, δ) ×ℂ Vim`. -/
theorem periodic_glued_holomorphic {P δ : ℝ} {Vim : Set ℝ}
    (hP : 0 < P) (hδ : 0 < δ) (hδP : δ < P / 3) (hVim_open : IsOpen Vim)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Ioo (-δ) (P + δ) ×ℂ Vim))
    (hperW : ∀ z ∈ Ioo (-δ) δ ×ℂ Vim, g (z + (P : ℂ)) = g z) :
    let g_per : ℂ → ℂ := fun z ↦ g (z - (⌊z.re / P⌋ : ℂ) * (P : ℂ))
    Function.Periodic g_per (P : ℂ) ∧
      DifferentiableOn ℂ g_per {z : ℂ | z.im ∈ Vim} := by
  intro g_per
  have hP_ne : P ≠ 0 := hP.ne'
  refine ⟨?_, ?_⟩
  · intro z
    have hre : (z + (P : ℂ)).re / P = z.re / P + 1 := by
      simp only [add_re, ofReal_re]; field_simp [hP_ne]
    simp only [g_per, hre, Int.floor_add_one, Int.cast_add, Int.cast_one]
    congr 1; ring_nf
  · intro z₀ hz₀
    have hz₀_im : z₀.im ∈ Vim := hz₀
    let m : ℤ := ⌊z₀.re / P⌋
    have hm_le : (m : ℝ) * P ≤ z₀.re := (le_div_iff₀ hP).mp (Int.floor_le (z₀.re / P))
    have hm_lt : z₀.re < ((m : ℝ) + 1) * P :=
      (div_lt_iff₀ hP).mp (Int.lt_floor_add_one (z₀.re / P))
    have hS_open : IsOpen (Ioo (-δ) (P + δ) ×ℂ Vim) := isOpen_Ioo.reProdIm hVim_open
    have hz₀_in_S : z₀ - (m : ℂ) * (P : ℂ) ∈ Ioo (-δ) (P + δ) ×ℂ Vim := by
      refine ⟨⟨?_, ?_⟩, by simpa using hz₀_im⟩ <;>
      · simp only [sub_re, mul_re, intCast_re, ofReal_re, intCast_im, ofReal_im, mul_zero,
          sub_zero]
        linarith
    have hg_diff_z₀ : DifferentiableAt ℂ (fun w ↦ g (w - (m : ℂ) * (P : ℂ))) z₀ :=
      ((hg _ hz₀_in_S).differentiableAt (hS_open.mem_nhds hz₀_in_S)).comp z₀
        (differentiableAt_id.sub_const _)
    rcases hm_le.lt_or_eq with hm_strict | hm_eq
    · let η : ℝ := min (z₀.re - (m : ℝ) * P) (((m : ℝ) + 1) * P - z₀.re)
      have hη : 0 < η := lt_min (sub_pos.mpr hm_strict) (sub_pos.mpr hm_lt)
      have hev : g_per =ᶠ[𝓝 z₀] fun w ↦ g (w - (m : ℂ) * (P : ℂ)) := by
        filter_upwards [Metric.ball_mem_nhds z₀ hη] with w hw
        have hw_dist : |w.re - z₀.re| < η :=
          (Complex.abs_re_le_norm (w - z₀)).trans_lt (mem_ball_iff_norm.mp hw)
        have hη_l : η ≤ z₀.re - (m : ℝ) * P := min_le_left _ _
        have hη_r : η ≤ ((m : ℝ) + 1) * P - z₀.re := min_le_right _ _
        have hw_lo : (m : ℝ) * P ≤ w.re := by linarith [(abs_lt.mp hw_dist).1]
        have hw_hi : w.re < ((m : ℝ) + 1) * P := by linarith [(abs_lt.mp hw_dist).2]
        have hfl : ⌊w.re / P⌋ = m := Int.floor_eq_iff.mpr
          ⟨(le_div_iff₀ hP).mpr hw_lo, (div_lt_iff₀ hP).mpr hw_hi⟩
        simp only [g_per, hfl]
      exact (hg_diff_z₀.congr_of_eventuallyEq hev).differentiableWithinAt
    · have hV_nhds : {w : ℂ | w.im ∈ Vim} ∈ 𝓝 z₀ :=
        (hVim_open.preimage Complex.continuous_im).mem_nhds hz₀_im
      have hev : g_per =ᶠ[𝓝 z₀] fun w ↦ g (w - (m : ℂ) * (P : ℂ)) := by
        filter_upwards [Metric.ball_mem_nhds z₀ hδ, hV_nhds] with w hw hw_im
        have hw_dist : |w.re - z₀.re| < δ :=
          (Complex.abs_re_le_norm (w - z₀)).trans_lt (mem_ball_iff_norm.mp hw)
        rcases le_or_gt ((m : ℝ) * P) w.re with hge | hlt
        · have hw_hi : w.re < ((m : ℝ) + 1) * P := by linarith [(abs_lt.mp hw_dist).2]
          have hfl : ⌊w.re / P⌋ = m := Int.floor_eq_iff.mpr
            ⟨(le_div_iff₀ hP).mpr hge, (div_lt_iff₀ hP).mpr hw_hi⟩
          simp only [g_per, hfl]
        · have hw_lo : (((m - 1 : ℤ) : ℝ)) * P ≤ w.re := by
            push_cast; linarith [(abs_lt.mp hw_dist).1]
          have hfl : ⌊w.re / P⌋ = m - 1 := Int.floor_eq_iff.mpr
            ⟨(le_div_iff₀ hP).mpr hw_lo, (div_lt_iff₀ hP).mpr (by push_cast; linarith)⟩
          have hwW : w - (m : ℂ) * (P : ℂ) ∈ Ioo (-δ) δ ×ℂ Vim := by
            refine ⟨⟨?_, ?_⟩, by simpa using hw_im⟩
            · simp only [sub_re, mul_re, intCast_re, ofReal_re, intCast_im, ofReal_im, mul_zero,
                sub_zero]; linarith [(abs_lt.mp hw_dist).1]
            · simp only [sub_re, mul_re, intCast_re, ofReal_re, intCast_im, ofReal_im, mul_zero,
                sub_zero]; linarith [(abs_lt.mp hw_dist).2]
          have hshift : w - ((m - 1 : ℤ) : ℂ) * (P : ℂ) = (w - (m : ℂ) * (P : ℂ)) + (P : ℂ) := by
            push_cast; ring
          simp only [g_per, hfl, hshift, hperW _ hwW]
      exact (hg_diff_z₀.congr_of_eventuallyEq hev).differentiableWithinAt

/-- Restricting a summable `ℤ`-indexed series `HasSum f S` to `{k : ℤ // k ≠ 0}` subtracts `f 0`. -/
theorem hasSum_subtype_ne_zero {f : ℤ → ℝ} {S : ℝ} (h : HasSum f S) :
    HasSum (fun k : {k : ℤ // k ≠ 0} ↦ f k.1) (S - f 0) := by
  have h0 : HasSum (fun n : ℤ ↦ if n = 0 then f 0 else 0) (f 0) := hasSum_ite_eq 0 (f 0)
  have hsub : HasSum (fun n : ℤ ↦ if n = 0 then 0 else f n) (S - f 0) := by
    refine (h.sub h0).congr_fun fun n ↦ ?_
    split_ifs with hn <;> simp [hn]
  have hinj : Function.Injective (Subtype.val : {k : ℤ // k ≠ 0} → ℤ) := Subtype.val_injective
  have hiff := hinj.hasSum_iff (f := fun n : ℤ ↦ if n = 0 then 0 else f n) (a := S - f 0) ?_
  · refine (hiff.mpr hsub).congr_fun fun k ↦ ?_
    simp [k.2]
  · intro n hn
    have hn0 : n = 0 := by by_contra hne; exact hn ⟨⟨n, hne⟩, rfl⟩
    simp [hn0]

end Papers.arxiv_2011_05909

end
