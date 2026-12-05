module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anas Dheyab Khalaf, Xiangjun Wang,
   "Stochastic Volterra integral equations with jumps and non-Lipschitz coefficients",
   arXiv:2009.06449v1, https://arxiv.org/abs/2009.06449. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2009_06449.ErrataCounterexamples
public import Papers.arxiv_2009_06449.MainTheorem

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Independence.Basic

/-!
# Example 3.6: Explicit Lognormal-Jump SVIE and Joint Non-Vacuity Witness

Formalizes Example 3.6 (`main.tex` lines 541–551, compiled Eq. (11); second display tagged with
label `9` after the un-`\nonumber`'d line 363 and duplicate label `9` at lines 475 and 544) of
Anas Dheyab Khalaf and Xiangjun Wang, *Stochastic Volterra integral equations with jumps and
non-Lipschitz coefficients* (`arXiv:2009.06449v1`):

* On `(0, ∞)`, defines the density
  `example36Density(ξ) = 2 * (2π ξ)^(-1/2) * exp(-(ln ξ)² / 2)` (`λ = 2`) and pushes forward
  the resulting finite measure onto `JumpSpace 1 = ℝ¹ \ {0}` as `example36JumpMeasure`, proving
  exact total mass `2 * exp(1 / 8) > 0` and exact fourth moment `2 * exp(81 / 8) < ∞` via the
  substitution `ξ = exp u` and Gaussian integration.
* Defines the scalar Eq. (11) coefficients `example36Coefficients c` (`f(t, s, x) = (1/2) x`,
  `g(t, s, x) = 4 cos²(t - s) x`, `h(t, s, x, ξ) = c ξ² x`, `c > 0`) and verifies Assumptions
  $H_1$ and $H_2$ (Lipschitz special case of Remark 3.5).
* Couples standard Brownian motion `W` and an independent Poisson random measure `N` with intensity
  `nnvolume.prod example36JumpMeasure` on a joint product filtered probability space, proves
  `IndepFun (fun p t ↦ W t p) N P`, and deduces existence, uniqueness, and non-triviality
  (`E‖x(0)‖² = 1`) for the Eq. (11) solution on every finite horizon `[0, T]`, providing a concrete
  joint non-vacuity witness for Theorem 3.1 and Remark 3.5.

## Main declarations

* `Papers.arxiv_2009_06449.example36BaseDensity`,
  `Papers.arxiv_2009_06449.example36Density`,
  `Papers.arxiv_2009_06449.example36RealMeasure`,
  `Papers.arxiv_2009_06449.example36JumpMeasure`,
  `Papers.arxiv_2009_06449.isFiniteMeasure_example36JumpMeasure`,
  `Papers.arxiv_2009_06449.example36JumpMeasure_univ`.
* `Papers.arxiv_2009_06449.example36Coefficients`,
  `Papers.arxiv_2009_06449.assumptionsH1_example36Coefficients`,
  `Papers.arxiv_2009_06449.example_3_6_svie_unique_solution`.

## Source correspondence

* `main.tex` (`arXiv:2009.06449v1`):
  * Example 3.6 & compiled Eq. (11) (lines 541–551; duplicate label `9` at lines 475 and 544):
    `example36Density`, `example36JumpMeasure`, `example36Coefficients`,
    `example_3_6_svie_unique_solution`.

## Formalization notes

None (the lognormal-like density `f(ξ) = (2π ξ)^(-1/2) exp(-(ln ξ)² / 2)` has finite total mass
`exp(1 / 8)` and finite fourth moment `exp(81 / 8)`).
-/

namespace Papers.arxiv_2009_06449

public section

noncomputable section

open Filter Function MeasureTheory ODE ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

section Example36

/-! ### Jump measure `ν(dξ) = 2 (2π ξ)^(-1/2) exp(-(ln ξ)² / 2) 1_{(0, ∞)}(ξ) dξ` -/

/-- Base jump density `f(ξ) = (2π ξ)^(-1/2) exp(-(ln ξ)² / 2) 1_{(0, ∞)}(ξ)` (`main.tex` line
541). -/
@[expose] def example36BaseDensity (r : ℝ) : ℝ :=
  if 0 < r then (Real.sqrt (2 * Real.pi * r))⁻¹ * Real.exp (-(Real.log r) ^ 2 / 2) else 0

/-- Scaled jump density `2 f(ξ)` (`λ = 2`, `main.tex` line 541). -/
@[expose] def example36Density (r : ℝ) : ℝ :=
  2 * example36BaseDensity r

/-- Unfolding lemma for `example36BaseDensity`. -/
lemma example36BaseDensity_def (r : ℝ) :
    example36BaseDensity r =
      if 0 < r then (Real.sqrt (2 * Real.pi * r))⁻¹ * Real.exp (-(Real.log r) ^ 2 / 2) else 0 :=
  rfl

/-- Unfolding lemma for `example36Density`. -/
lemma example36Density_def (r : ℝ) :
    example36Density r = 2 * example36BaseDensity r := rfl

/-- Nonnegativity of `example36BaseDensity`. -/
lemma example36BaseDensity_nonneg (r : ℝ) : 0 ≤ example36BaseDensity r := by
  dsimp only [example36BaseDensity]
  split_ifs <;> positivity

/-- Nonnegativity of `example36Density`. -/
lemma example36Density_nonneg (r : ℝ) : 0 ≤ example36Density r := by
  rw [example36Density_def]
  exact mul_nonneg (by norm_num) (example36BaseDensity_nonneg r)

/-- Borel measurability of `example36BaseDensity`. -/
lemma measurable_example36BaseDensity : Measurable example36BaseDensity := by
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  have h1 : Measurable (fun r : ℝ ↦ (Real.sqrt (2 * Real.pi * r))⁻¹) :=
    (Real.continuous_sqrt.measurable.comp (measurable_const.mul measurable_id)).inv
  have h2 : Measurable (fun r : ℝ ↦ Real.exp (-(Real.log r) ^ 2 / 2)) :=
    Real.continuous_exp.measurable.comp
      (((Real.measurable_log.pow_const 2).neg).div_const 2)
  exact h1.mul h2

/-- Borel measurability of `example36Density`. -/
lemma measurable_example36Density : Measurable example36Density :=
  measurable_example36BaseDensity.const_mul 2

private lemma pow_mul_baseDensity_eq_log_comp (k : ℕ) {r : ℝ} (hr : 0 < r) :
    r ^ k * example36BaseDensity r =
      r⁻¹ * (((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (((k : ℝ) + 1 / 2) ^ 2 / 2)) *
        Real.exp (-(1 / 2 : ℝ) * (Real.log r - ((k : ℝ) + 1 / 2)) ^ 2)) := by
  dsimp only [example36BaseDensity]
  simp only [hr, ↓reduceIte]
  have hsqrt_r_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  have hsqrt_mul : Real.sqrt (2 * Real.pi * r) = Real.sqrt (2 * Real.pi) * Real.sqrt r :=
    Real.sqrt_mul (by positivity) r
  have hsqrt_inv : (Real.sqrt r)⁻¹ = r⁻¹ * Real.sqrt r := by
    symm
    nth_rw 1 [← Real.mul_self_sqrt hr.le]
    rw [mul_inv, mul_assoc, inv_mul_cancel₀ hsqrt_r_pos.ne', mul_one]
  have hsqrt_exp : Real.sqrt r = Real.exp ((1 / 2 : ℝ) * Real.log r) := by
    have h1 : Real.exp ((1 / 2 : ℝ) * Real.log r) * Real.exp ((1 / 2 : ℝ) * Real.log r) = r := by
      rw [← Real.exp_add]
      have hexp : (1 / 2 : ℝ) * Real.log r + (1 / 2 : ℝ) * Real.log r = Real.log r := by ring
      rw [hexp, Real.exp_log hr]
    exact (Real.sqrt_eq_iff_mul_self_eq hr.le (Real.exp_pos _).le).mpr h1.symm
  have hrpow_exp : r ^ k = Real.exp ((k : ℝ) * Real.log r) := by
    conv_lhs => rw [← Real.exp_log hr]
    rw [← Real.exp_nat_mul]
  rw [hsqrt_mul, mul_inv, hsqrt_inv, hsqrt_exp, hrpow_exp]
  have hexp_eq :
      Real.exp ((k : ℝ) * Real.log r) * Real.exp ((1 / 2 : ℝ) * Real.log r) *
          Real.exp (-(Real.log r) ^ 2 / 2) =
        Real.exp (((k : ℝ) + 1 / 2) ^ 2 / 2) *
          Real.exp (-(1 / 2 : ℝ) * (Real.log r - ((k : ℝ) + 1 / 2)) ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc Real.exp ((k : ℝ) * Real.log r) *
        ((Real.sqrt (2 * Real.pi))⁻¹ * (r⁻¹ * Real.exp ((1 / 2 : ℝ) * Real.log r)) *
          Real.exp (-(Real.log r) ^ 2 / 2))
      = r⁻¹ * ((Real.sqrt (2 * Real.pi))⁻¹ *
          (Real.exp ((k : ℝ) * Real.log r) * Real.exp ((1 / 2 : ℝ) * Real.log r) *
            Real.exp (-(Real.log r) ^ 2 / 2))) := by ring
    _ = r⁻¹ * (((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (((k : ℝ) + 1 / 2) ^ 2 / 2)) *
          Real.exp (-(1 / 2 : ℝ) * (Real.log r - ((k : ℝ) + 1 / 2)) ^ 2)) := by
        rw [hexp_eq]
        ring

private lemma integrable_and_integral_pow_mul_baseDensity (k : ℕ) :
    Integrable (fun r : ℝ ↦ r ^ k * example36BaseDensity r) ∧
      ∫ r : ℝ, r ^ k * example36BaseDensity r = Real.exp (((k : ℝ) + 1 / 2) ^ 2 / 2) := by
  let c_k : ℝ := (k : ℝ) + 1 / 2
  let C_k : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (c_k ^ 2 / 2)
  let g_k : ℝ → ℝ := fun u ↦ C_k * Real.exp (-(1 / 2 : ℝ) * (u - c_k) ^ 2)
  have hg_int : Integrable g_k :=
    ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).comp_sub_right c_k).const_mul C_k
  have hcomp_int_Ioi : IntegrableOn (fun r : ℝ ↦ r⁻¹ • g_k (Real.log r)) (Set.Ioi 0) :=
    (integrableOn_comp_log_Ioi_zero g_k).mpr hg_int
  have hcongr_Ioi : Set.EqOn (fun r : ℝ ↦ r⁻¹ • g_k (Real.log r))
      (fun r : ℝ ↦ r ^ k * example36BaseDensity r) (Set.Ioi 0) := by
    intro r hr
    dsimp only
    rw [smul_eq_mul]
    exact (pow_mul_baseDensity_eq_log_comp k hr).symm
  have hint_Ioi : IntegrableOn (fun r : ℝ ↦ r ^ k * example36BaseDensity r) (Set.Ioi 0) :=
    hcomp_int_Ioi.congr_fun hcongr_Ioi measurableSet_Ioi
  have hind_eq : (Set.Ioi (0 : ℝ)).indicator (fun r : ℝ ↦ r ^ k * example36BaseDensity r) =
      fun r : ℝ ↦ r ^ k * example36BaseDensity r := by
    ext r
    by_cases hr : 0 < r
    · simp [hr]
    · simp [example36BaseDensity, hr]
  have hint_all : Integrable (fun r : ℝ ↦ r ^ k * example36BaseDensity r) := by
    rw [← hind_eq]
    exact (integrable_indicator_iff measurableSet_Ioi).mpr hint_Ioi
  refine ⟨hint_all, ?_⟩
  rw [← hind_eq, integral_indicator measurableSet_Ioi,
    ← setIntegral_congr_fun measurableSet_Ioi hcongr_Ioi, integral_comp_log_Ioi_zero]
  dsimp only [g_k, C_k]
  rw [integral_const_mul, integral_sub_right_eq_self (fun u ↦ Real.exp (-(1 / 2 : ℝ) * u ^ 2)) c_k,
    integral_gaussian (1 / 2 : ℝ), show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring]
  have hpi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [mul_assoc, mul_comm (Real.exp _), ← mul_assoc, inv_mul_cancel₀ hpi_ne, one_mul]

/-- Exact total mass `∫ example36Density = 2 exp(1 / 8)` and integrability on `ℝ`. -/
lemma integrable_example36Density : Integrable example36Density := by
  have heq : example36Density = fun r : ℝ ↦ 2 * (r ^ 0 * example36BaseDensity r) := by
    ext r
    simp [example36Density_def]
  rw [heq]
  exact (integrable_and_integral_pow_mul_baseDensity 0).1.const_mul 2

/-- Total integral of `example36Density` on `ℝ`. -/
lemma integral_example36Density : ∫ r : ℝ, example36Density r = 2 * Real.exp (1 / 8) := by
  have h0 := (integrable_and_integral_pow_mul_baseDensity 0).2
  have hexp : (((0 : ℕ) : ℝ) + 1 / 2) ^ 2 / 2 = (1 / 8 : ℝ) := by norm_num
  rw [hexp] at h0
  calc ∫ r : ℝ, example36Density r
      = 2 * ∫ r : ℝ, example36BaseDensity r := by
          simp only [example36Density_def, integral_const_mul]
    _ = 2 * ∫ r : ℝ, r ^ 0 * example36BaseDensity r := by simp
    _ = 2 * Real.exp (1 / 8) := by rw [h0]

/-- Exact fourth moment `∫ r^4 example36Density(r) dr = 2 exp(81 / 8)` and integrability on `ℝ`. -/
lemma integrable_pow_four_mul_example36Density :
    Integrable (fun r : ℝ ↦ r ^ 4 * example36Density r) := by
  have heq : (fun r : ℝ ↦ r ^ 4 * example36Density r) =
      fun r ↦ 2 * (r ^ 4 * example36BaseDensity r) := by
    ext r; simp only [example36Density_def]; ring
  rw [heq]
  exact (integrable_and_integral_pow_mul_baseDensity 4).1.const_mul 2

/-- Fourth moment integral of `example36Density` on `ℝ`. -/
lemma integral_pow_four_mul_example36Density :
    ∫ r : ℝ, r ^ 4 * example36Density r = 2 * Real.exp (81 / 8) := by
  have h4 := (integrable_and_integral_pow_mul_baseDensity 4).2
  have hexp : (((4 : ℕ) : ℝ) + 1 / 2) ^ 2 / 2 = (81 / 8 : ℝ) := by norm_num
  rw [hexp] at h4
  calc ∫ r : ℝ, r ^ 4 * example36Density r
      = 2 * ∫ r : ℝ, r ^ 4 * example36BaseDensity r := by
          have heq : (fun r : ℝ ↦ r ^ 4 * example36Density r) =
              fun r ↦ 2 * (r ^ 4 * example36BaseDensity r) := by
            ext r; simp only [example36Density_def]; ring
          rw [heq, integral_const_mul]
    _ = 2 * Real.exp (81 / 8) := by rw [h4]

/-- Measurable embedding of `(0, ∞)` into `JumpSpace 1 = ℝ¹ \ {0}` (sending `r ≤ 0` to `1`). -/
@[expose] def toJumpSpace1 (r : ℝ) : JumpSpace 1 :=
  ⟨(if 0 < r then r else 1) • WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)),
    smul_ne_zero (by split_ifs with hr <;> [exact hr.ne'; exact one_ne_zero]) (by
      intro h
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
      simp at h0)⟩

/-- First coordinate of `toJumpSpace1 r`. -/
@[simp]
lemma toJumpSpace1_apply_zero (r : ℝ) : (toJumpSpace1 r).1 0 = if 0 < r then r else 1 := by
  simp only [toJumpSpace1]
  split_ifs <;> simp

/-- Measurability of `toJumpSpace1`. -/
lemma measurable_toJumpSpace1 : Measurable toJumpSpace1 := by
  refine Measurable.subtype_mk ?_
  exact (Measurable.ite measurableSet_Ioi measurable_id measurable_const).smul_const _

/-- Weighted Lebesgue measure on `ℝ` with density `example36Density`. -/
@[expose] def example36RealMeasure : Measure ℝ :=
  volume.withDensity (fun r ↦ ENNReal.ofReal (example36Density r))

/-- Lévy jump measure `ν(dξ)` on `JumpSpace 1 = ℝ¹ \ {0}` for Example 3.6 (`main.tex` line 541). -/
@[expose] def example36JumpMeasure : Measure (JumpSpace 1) :=
  example36RealMeasure.map toJumpSpace1

/-- Unfolding lemma for `example36RealMeasure`. -/
lemma example36RealMeasure_def :
    example36RealMeasure = volume.withDensity (fun r ↦ ENNReal.ofReal (example36Density r)) := rfl

/-- Unfolding lemma for `example36JumpMeasure`. -/
lemma example36JumpMeasure_def :
    example36JumpMeasure = example36RealMeasure.map toJumpSpace1 := rfl

/-- `example36RealMeasure` is a finite measure on `ℝ`. -/
theorem isFiniteMeasure_example36RealMeasure : IsFiniteMeasure example36RealMeasure :=
  isFiniteMeasure_withDensity_ofReal integrable_example36Density.hasFiniteIntegral

/-- `example36JumpMeasure` is a finite (hence `σ`-finite) measure on `JumpSpace 1`. -/
theorem isFiniteMeasure_example36JumpMeasure : IsFiniteMeasure example36JumpMeasure :=
  have := isFiniteMeasure_example36RealMeasure
  Measure.isFiniteMeasure_map example36RealMeasure toJumpSpace1

/-- `example36JumpMeasure` is `σ`-finite on `JumpSpace 1`. -/
theorem sigmaFinite_example36JumpMeasure : SigmaFinite example36JumpMeasure :=
  have := isFiniteMeasure_example36JumpMeasure
  inferInstance

/-- Exact total mass `example36JumpMeasure univ = ENNReal.ofReal (2 * exp (1 / 8)) > 0`. -/
theorem example36JumpMeasure_univ :
    example36JumpMeasure Set.univ = ENNReal.ofReal (2 * Real.exp (1 / 8)) := by
  rw [example36JumpMeasure_def, Measure.map_apply measurable_toJumpSpace1 MeasurableSet.univ,
    Set.preimage_univ, example36RealMeasure_def,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal integrable_example36Density
      (.of_forall example36Density_nonneg),
    integral_example36Density]

/-- Non-degeneracy: `0 < example36JumpMeasure Set.univ`. -/
theorem example36JumpMeasure_pos : 0 < example36JumpMeasure Set.univ := by
  rw [example36JumpMeasure_univ, ENNReal.ofReal_pos]
  positivity

/-! ### Example 3.6 SVIE coefficients Eq. (11) and verification of $H_1$–$H_2$ -/

/-- Coefficients `(f, g, h)` of compiled Eq. (11) (`main.tex` lines 544–549):
`f(t, s, x) = (1/2) x`, `g(t, s, x) = 4 cos²(t - s) x`, `h(t, s, x, ξ) = c ξ² x`. -/
@[expose] def example36Coefficients (c : ℝ) : SVIECoefficients 1 where
  f _ _ x := (1 / 2 : ℝ) • x
  g t s x := (4 * Real.cos ((t : ℝ) - (s : ℝ)) ^ 2) • x
  h _ _ x ξ := (c * (ξ.1 0) ^ 2) • x
  measurable_f := by
    have hc : Continuous (fun _ : ℝ≥0 × ℝ≥0 × EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ)) :=
      continuous_const
    exact (hc.smul (continuous_snd.comp continuous_snd)).stronglyMeasurable
  measurable_g := by
    have htrig : Continuous (fun p : ℝ≥0 × ℝ≥0 × EuclideanSpace ℝ (Fin 1) ↦
        4 * Real.cos ((p.1 : ℝ) - (p.2.1 : ℝ)) ^ 2) :=
      continuous_const.mul
        ((Real.continuous_cos.comp ((NNReal.continuous_coe.comp continuous_fst).sub
          (NNReal.continuous_coe.comp (continuous_fst.comp continuous_snd)))).pow 2)
    exact (htrig.smul (continuous_snd.comp continuous_snd)).stronglyMeasurable
  measurable_h := by
    have hξ0 : Continuous (fun p : ℝ≥0 × ℝ≥0 × EuclideanSpace ℝ (Fin 1) × JumpSpace 1 ↦
        p.2.2.2.1 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp
        (continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))
    have hcoef : Continuous (fun p : ℝ≥0 × ℝ≥0 × EuclideanSpace ℝ (Fin 1) × JumpSpace 1 ↦
        c * (p.2.2.2.1 0) ^ 2) :=
      continuous_const.mul (hξ0.pow 2)
    have hx : Continuous (fun p : ℝ≥0 × ℝ≥0 × EuclideanSpace ℝ (Fin 1) × JumpSpace 1 ↦
        p.2.2.1) :=
      continuous_fst.comp (continuous_snd.comp continuous_snd)
    exact (hcoef.smul hx).stronglyMeasurable

/-- Drift coefficient of `example36Coefficients`. -/
@[simp]
lemma example36Coefficients_f (c : ℝ) (t s : ℝ≥0) (x : EuclideanSpace ℝ (Fin 1)) :
    (example36Coefficients c).f t s x = (1 / 2 : ℝ) • x := rfl

/-- Diffusion coefficient of `example36Coefficients`. -/
@[simp]
lemma example36Coefficients_g (c : ℝ) (t s : ℝ≥0) (x : EuclideanSpace ℝ (Fin 1)) :
    (example36Coefficients c).g t s x = (4 * Real.cos ((t : ℝ) - (s : ℝ)) ^ 2) • x := rfl

/-- Jump coefficient of `example36Coefficients`. -/
@[simp]
lemma example36Coefficients_h (c : ℝ) (t s : ℝ≥0) (x : EuclideanSpace ℝ (Fin 1))
    (ξ : JumpSpace 1) :
    (example36Coefficients c).h t s x ξ = (c * (ξ.1 0) ^ 2) • x := rfl

private lemma example36_jump_integrable_and_integral (c : ℝ)
    (v : EuclideanSpace ℝ (Fin 1)) :
    Integrable (fun ξ : JumpSpace 1 ↦ ‖(c * (ξ.1 0) ^ 2) • v‖ ^ 2) example36JumpMeasure ∧
      ∫ ξ : JumpSpace 1, ‖(c * (ξ.1 0) ^ 2) • v‖ ^ 2 ∂example36JumpMeasure =
        2 * c ^ 2 * Real.exp (81 / 8) * ‖v‖ ^ 2 := by
  let F : JumpSpace 1 → ℝ := fun ξ ↦ ‖(c * (ξ.1 0) ^ 2) • v‖ ^ 2
  have hF_cont : Continuous F := by
    have hξ0 : Continuous (fun ξ : JumpSpace 1 ↦ ξ.1 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp continuous_subtype_val
    exact (((continuous_const.mul (hξ0.pow 2)).smul continuous_const).norm).pow 2
  have hF_sm : StronglyMeasurable F := hF_cont.stronglyMeasurable
  have hF_comp : (fun r : ℝ ↦ example36Density r * F (toJumpSpace1 r)) =
      fun r : ℝ ↦ (c ^ 2 * ‖v‖ ^ 2) * (r ^ 4 * example36Density r) := by
    ext r
    dsimp only [F]
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_pow, toJumpSpace1_apply_zero]
    by_cases hr : 0 < r
    · simp only [hr, ↓reduceIte]
      ring
    · simp only [example36Density_def, example36BaseDensity_def, hr, ↓reduceIte, mul_zero,
        zero_mul]
  have hreal_int : Integrable (fun r : ℝ ↦ example36Density r * F (toJumpSpace1 r)) := by
    rw [hF_comp]
    exact integrable_pow_four_mul_example36Density.const_mul (c ^ 2 * ‖v‖ ^ 2)
  have hint_withDensity : Integrable (fun r : ℝ ↦ F (toJumpSpace1 r)) example36RealMeasure := by
    rw [example36RealMeasure_def,
      integrable_withDensity_iff measurable_example36Density.ennreal_ofReal
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine hreal_int.congr (.of_forall fun r ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (example36Density_nonneg r), mul_comm]
  have hjump_int : Integrable F example36JumpMeasure := by
    rw [example36JumpMeasure_def]
    exact (integrable_map_measure hF_sm.aestronglyMeasurable
      measurable_toJumpSpace1.aemeasurable).mpr hint_withDensity
  refine ⟨hjump_int, ?_⟩
  rw [example36JumpMeasure_def, integral_map measurable_toJumpSpace1.aemeasurable
    hF_sm.aestronglyMeasurable, example36RealMeasure_def,
    integral_withDensity_eq_integral_toReal_smul measurable_example36Density.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have heq2 : (fun r : ℝ ↦ (ENNReal.ofReal (example36Density r)).toReal • F (toJumpSpace1 r)) =
      fun r ↦ (c ^ 2 * ‖v‖ ^ 2) * (r ^ 4 * example36Density r) := by
    ext r
    rw [smul_eq_mul, ENNReal.toReal_ofReal (example36Density_nonneg r)]
    exact congrFun hF_comp r
  rw [heq2, integral_const_mul, integral_pow_four_mul_example36Density]
  ring

private lemma example36_norm_f_sq_le (t s : ℝ≥0) (v : EuclideanSpace ℝ (Fin 1)) (c : ℝ) :
    ‖(example36Coefficients c).f t s v‖ ^ 2 ≤ (16 + 2 * c ^ 2 * Real.exp (81 / 8)) * ‖v‖ ^ 2 := by
  simp only [example36Coefficients_f, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hc_nn : 0 ≤ c ^ 2 * Real.exp (81 / 8) := mul_nonneg (sq_nonneg c) (Real.exp_pos _).le
  have hcoeff : (1 / 2 : ℝ) ^ 2 ≤ 16 + 2 * c ^ 2 * Real.exp (81 / 8) := by linarith
  exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ‖v‖)

private lemma example36_norm_g_sq_le (t s : ℝ≥0) (v : EuclideanSpace ℝ (Fin 1)) (c : ℝ) :
    ‖(example36Coefficients c).g t s v‖ ^ 2 ≤ (16 + 2 * c ^ 2 * Real.exp (81 / 8)) * ‖v‖ ^ 2 := by
  simp only [example36Coefficients_g, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hcos : Real.cos ((t : ℝ) - (s : ℝ)) ^ 2 ≤ 1 := Real.cos_sq_le_one _
  have hcos4 : 4 ^ 2 * (Real.cos ((t : ℝ) - (s : ℝ)) ^ 2) ^ 2 ≤ 16 := by
    have hle : 0 ≤ Real.cos ((t : ℝ) - (s : ℝ)) ^ 2 := sq_nonneg _
    nlinarith
  have hc_nn : 0 ≤ c ^ 2 * Real.exp (81 / 8) := mul_nonneg (sq_nonneg c) (Real.exp_pos _).le
  have hcoeff : 4 ^ 2 * (Real.cos ((t : ℝ) - (s : ℝ)) ^ 2) ^ 2 ≤
      16 + 2 * c ^ 2 * Real.exp (81 / 8) := by linarith
  exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ‖v‖)

/-- Example 3.6 coefficients satisfy Assumption $H_1$ with `C = 16 + 2 * c² * exp(81 / 8)`. -/
theorem assumptionsH1_example36Coefficients (c : ℝ) (T : ℝ≥0) :
    AssumptionsH1 (example36Coefficients c) example36JumpMeasure T
      (16 + 2 * c ^ 2 * Real.exp (81 / 8)) where
  C_pos := by positivity
  integrable_h_sq _ _ _ _ x := by
    simpa only [example36Coefficients_h] using (example36_jump_integrable_and_integral c x).1
  norm_f_sq_le t s _ _ x := by
    have hle : ‖x‖ ^ 2 ≤ 1 + ‖x‖ ^ 2 := le_add_of_nonneg_left zero_le_one
    exact (example36_norm_f_sq_le t s x c).trans
      (mul_le_mul_of_nonneg_left hle (by positivity))
  norm_g_sq_le t s _ _ x := by
    have hle : ‖x‖ ^ 2 ≤ 1 + ‖x‖ ^ 2 := le_add_of_nonneg_left zero_le_one
    exact (example36_norm_g_sq_le t s x c).trans
      (mul_le_mul_of_nonneg_left hle (by positivity))
  integral_h_sq_le _ _ _ _ x := by
    simp only [example36Coefficients_h, (example36_jump_integrable_and_integral c x).2]
    have hc_nn : 0 ≤ c ^ 2 * Real.exp (81 / 8) := mul_nonneg (sq_nonneg c) (Real.exp_pos _).le
    have hx_le : ‖x‖ ^ 2 ≤ 1 + ‖x‖ ^ 2 := le_add_of_nonneg_left zero_le_one
    have h1 : 2 * c ^ 2 * Real.exp (81 / 8) * ‖x‖ ^ 2 ≤
        (16 + 2 * c ^ 2 * Real.exp (81 / 8)) * ‖x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ‖x‖)
    exact h1.trans (mul_le_mul_of_nonneg_left hx_le (by positivity))

/-- **Example 3.6 (`main.tex` lines 541–551, compiled Eq. (11)) and Joint Non-Vacuity Witness for
Theorem 3.1 & Remark 3.5**:
for every jump-intensity parameter `c > 0` and finite horizon `T : ℝ≥0`, on the product filtered
probability space coupling standard Brownian motion `W` and an independent Poisson random measure
`N` with Lognormal-like Lévy measure `ν = example36JumpMeasure` (`0 < ν univ = 2 exp(1 / 8) < ∞`):
1. `W` and `N` are independent (`IndepFun`),
2. `example36Coefficients c` satisfies Assumptions $H_1$–$H_2$ (via Remark 3.5 with linear Lipschitz
   modulus `L = 16 + 2 c² exp(81 / 8)` and `λ = 1`),
3. Eq. (11) with `φ(t) = 1` admits a strong $L^2$-progressive solution `x` on `[0, T]` with
   `x(0) =ᵐ[P] φ(0)` (`∫ ω, ‖x(0, ω)‖² dP = 1`), unique up to fixed-time `P`-almost-sure
   equality on `[0, T]`. -/
theorem example_3_6_svie_unique_solution {c : ℝ} (hc_pos : 0 < c) (T : ℝ≥0) :
    let Ω₁ := ℕ → C(unitInterval, ℝ)
    let P₁ := stdWienerInfinitePi
    let hW_sm : ∀ t : ℝ≥0, StronglyMeasurable (gluedWienerProcess t) :=
      fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
    let ℱ₁ := Filtration.natural gluedWienerProcess hW_sm
    let ν := example36JumpMeasure
    let _ := sigmaFinite_example36JumpMeasure
    let Ω₂ := Measure (ℝ≥0 × JumpSpace 1)
    let P₂ := (TauCeti.nnvolume.prod ν).poissonLaw
    let ℱ₂ := poissonProductFiltration (JumpSpace 1)
    let Ω := Ω₁ × Ω₂
    let P := P₁.prod P₂
    let ℱ := productFiltration ℱ₁ ℱ₂
    let W : ℝ≥0 → Ω → ℝ := fun t p ↦ gluedWienerProcess t p.1
    let N : Ω → Measure (ℝ≥0 × JumpSpace 1) := fun p ↦ p.2
    let coef := example36Coefficients c
    let φ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let C := 16 + 2 * c ^ 2 * Real.exp (81 / 8)
    ∃ (hW : IsFilteredPreBrownianReal ℱ W P)
      (hc : ∀ᵐ p ∂P, Continuous (fun t ↦ W t p))
      (hN : IsFilteredPoissonRandomMeasure ℱ N ν P),
      IsProbabilityMeasure P ∧
      IsFiniteMeasure ν ∧
      0 < ν Set.univ ∧
      0 < ∫ ξ, ‖coef.h 0 0 (WithLp.toLp 2 fun _ ↦ (1 : ℝ)) ξ‖ ^ 2 ∂ν ∧
      IndepFun (fun p t ↦ W t p) N P ∧
      AssumptionsH1H2 coef ν T C (fun _ ↦ 1) (fun r ↦ C * max r 0) ∧
      ∃ x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1),
        IsVolterraJumpSDESolution hW hc hN coef T φ x ∧
        (∀ y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1),
          IsVolterraJumpSDESolution hW hc hN coef T φ y → ∀ t ≤ T, y t =ᵐ[P] x t) ∧
        (x 0 =ᵐ[P] φ 0) ∧
        ∫ p, ‖x 0 p‖ ^ 2 ∂P = 1 := by
  intro Ω₁ P₁ hW_sm ℱ₁ ν _ Ω₂ P₂ ℱ₂ Ω P ℱ W N coef φ C
  have hW₁ := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hW_sm
  have _ : IsProbabilityMeasure P₁ := (hW₁.hasLaw_eval 0).isProbabilityMeasure
  have hN₂ := isFilteredPoissonRandomMeasure_poissonLaw (JumpSpace 1) ν
  have _ : IsProbabilityMeasure P₂ := hN₂.isProbabilityMeasure
  have hP : IsProbabilityMeasure P := inferInstance
  have hW : IsFilteredPreBrownianReal ℱ W P := isFilteredPreBrownianReal_fst ℱ₂ P₂ hW₁
  have hc : ∀ᵐ p : Ω ∂P, Continuous (fun t ↦ W t p) :=
    .of_forall fun p ↦ continuous_gluedWienerProcess p.1
  have hN : IsFilteredPoissonRandomMeasure ℱ N ν P := isFilteredPoissonRandomMeasure_snd ℱ₁ P₁ hN₂
  have hind : IndepFun (fun p t ↦ W t p) N P := by
    have mW : Measurable (fun (ω₁ : Ω₁) (t : ℝ≥0) ↦ gluedWienerProcess t ω₁) :=
      measurable_pi_iff.mpr measurable_gluedWienerProcess
    have mN : Measurable (id : Ω₂ → Measure (ℝ≥0 × JumpSpace 1)) := measurable_id
    exact indepFun_prod mW mN
  have hH1 : AssumptionsH1 coef ν T C := assumptionsH1_example36Coefficients c T
  have hC_pos : 0 < C := hH1.C_pos
  have hlam : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict (Set.Icc (0 : ℝ) (T : ℝ))) :=
    memLp_const (1 : ℝ)
  have hh_int : ∀ ⦃t s : ℝ≥0⦄, s ≤ t → t ≤ T → ∀ x y : EuclideanSpace ℝ (Fin 1),
      Integrable (fun ξ : JumpSpace 1 ↦ ‖coef.h t s x ξ - coef.h t s y ξ‖ ^ 2) ν := by
    intro t s _ _ x y
    have heq : (fun ξ : JumpSpace 1 ↦ ‖coef.h t s x ξ - coef.h t s y ξ‖ ^ 2) =
        fun ξ ↦ ‖(c * (ξ.1 0) ^ 2) • (x - y)‖ ^ 2 := by
      ext ξ
      simp only [coef, example36Coefficients_h, smul_sub]
    rw [heq]
    exact (example36_jump_integrable_and_integral c (x - y)).1
  have hf_lip : ∀ ⦃t s : ℝ≥0⦄, s ≤ t → t ≤ T → ∀ x y : EuclideanSpace ℝ (Fin 1),
      ‖coef.f t s x - coef.f t s y‖ ^ 2 ≤ (1 : ℝ) * (C * ‖x - y‖ ^ 2) := by
    intro t s _ _ x y
    have heq : coef.f t s x - coef.f t s y = coef.f t s (x - y) := by
      simp [coef, smul_sub]
    rw [heq, one_mul]
    exact example36_norm_f_sq_le t s (x - y) c
  have hg_lip : ∀ ⦃t s : ℝ≥0⦄, s ≤ t → t ≤ T → ∀ x y : EuclideanSpace ℝ (Fin 1),
      ‖coef.g t s x - coef.g t s y‖ ^ 2 ≤ (1 : ℝ) * (C * ‖x - y‖ ^ 2) := by
    intro t s _ _ x y
    have heq : coef.g t s x - coef.g t s y = coef.g t s (x - y) := by
      simp [coef, smul_sub]
    rw [heq, one_mul]
    exact example36_norm_g_sq_le t s (x - y) c
  have hh_lip : ∀ ⦃t s : ℝ≥0⦄, s ≤ t → t ≤ T → ∀ x y : EuclideanSpace ℝ (Fin 1),
      ∫ ξ, ‖coef.h t s x ξ - coef.h t s y ξ‖ ^ 2 ∂ν ≤ (1 : ℝ) * (C * ‖x - y‖ ^ 2) := by
    intro t s _ _ x y
    have heq : (fun ξ : JumpSpace 1 ↦ ‖coef.h t s x ξ - coef.h t s y ξ‖ ^ 2) =
        fun ξ ↦ ‖(c * (ξ.1 0) ^ 2) • (x - y)‖ ^ 2 := by
      ext ξ
      simp only [coef, example36Coefficients_h, smul_sub]
    rw [heq, one_mul, (example36_jump_integrable_and_integral c (x - y)).2]
    have hc_nn : 0 ≤ c ^ 2 * Real.exp (81 / 8) := mul_nonneg (sq_nonneg c) (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (sq_nonneg ‖x - y‖)
  have hconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun r ↦ C * max r 0) := by
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb _ ↦ ?_⟩
    have hx0 : 0 ≤ x := hx
    have hy0 : 0 ≤ y := hy
    have hcomb0 : 0 ≤ a * x + b * y := add_nonneg (mul_nonneg ha hx0) (mul_nonneg hb hy0)
    simp only [smul_eq_mul, max_eq_left hx0, max_eq_left hy0, max_eq_left hcomb0]
    linarith
  have hH2 : AssumptionsH2 coef ν T (fun _ ↦ 1) (fun r ↦ C * max r 0) :=
    { memLp_lam := hlam
      concave_κ := hconc
      osgood_κ := ODE.isOsgoodModulus_mul_max_zero hC_pos
      integrable_h_sub_sq := hh_int
      norm_f_sub_sq_le := fun _ _ hst ht x y ↦ by
        simpa [max_eq_left (sq_nonneg ‖x - y‖)] using hf_lip hst ht x y
      norm_g_sub_sq_le := fun _ _ hst ht x y ↦ by
        simpa [max_eq_left (sq_nonneg ‖x - y‖)] using hg_lip hst ht x y
      integral_h_sub_sq_le := fun _ _ hst ht x y ↦ by
        simpa [max_eq_left (sq_nonneg ‖x - y‖)] using hh_lip hst ht x y }
  have hφ_prog : IsStronglyProgressive ℱ φ := fun _ ↦ stronglyMeasurable_const
  have hφ_lp (s : ℝ≥0) (_ : s ≤ T) : MemLp (φ s) 2 P := memLp_const _
  have hφ_bdd (s : ℝ≥0) (_ : s ≤ T) : ∫ p, ‖φ s p‖ ^ 2 ∂P ≤ 1 := by
    have hnorm : ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp
    simp only [φ, hnorm, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
      smul_eq_mul, mul_one, le_rfl]
  obtain ⟨x, hx_sol, hx_uniq⟩ := remark_3_5_lipschitz_special_case hW hc hN hH1 hC_pos hlam
    hh_int hf_lip hg_lip hh_lip φ hφ_prog hφ_lp hφ_bdd
  have hx0_ae : x 0 =ᵐ[P] φ 0 := by
    obtain ⟨v, hv_pred, hv_ae⟩ :=
      hx_sol.progressive.exists_isStronglyPredictable_ae_eq_euclideanSpace (P := P)
    obtain ⟨hbi, hpi, heq0⟩ := hx_sol.eq_ae v hv_pred (hv_ae T) 0 zero_le
    have hito_sq : ∫ p, ‖euclideanItoIntegral hW
        (fun s ω' ↦ if s ≤ 0 then coef.g 0 s (v s ω') else 0) 0 p‖ ^ 2 ∂P = 0 := by
      rw [integral_norm_sq_euclideanItoIntegral hW hc hbi 0]
      simp
    have hpois_sq : ∫ p, ‖euclideanCompensatedPoissonIntegral ℱ N ν P
        (fun s ω' ξ ↦ if s ≤ 0 then coef.h 0 s (v s ω') ξ else 0) 0 p‖ ^ 2 ∂P = 0 := by
      rw [integral_norm_sq_euclideanCompensatedPoissonIntegral hN hpi 0]
      simp
    have hito_ae : euclideanItoIntegral hW
        (fun s ω' ↦ if s ≤ 0 then coef.g 0 s (v s ω') else 0) 0 =ᵐ[P] 0 := by
      have hae_sq := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
        ((memLp_euclideanItoIntegral hW hc hbi 0).norm.integrable_sq)).mp hito_sq
      exact hae_sq.mono fun p hp ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp hp)
    have hpois_ae : euclideanCompensatedPoissonIntegral ℱ N ν P
        (fun s ω' ξ ↦ if s ≤ 0 then coef.h 0 s (v s ω') ξ else 0) 0 =ᵐ[P] 0 := by
      have hae_sq := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
        ((memLp_euclideanCompensatedPoissonIntegral hN hpi 0).norm.integrable_sq)).mp hpois_sq
      exact hae_sq.mono fun p hp ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp hp)
    filter_upwards [heq0, hito_ae, hpois_ae] with p h1 h2 h3
    dsimp only [Pi.zero_apply] at h2 h3
    have hdr0 : (∫ s in Set.Ioc (0 : ℝ≥0) 0, coef.f 0 s (x s p) ∂TauCeti.nnvolume) = 0 := by
      simp
    rw [h1, hdr0, h2, h3, add_zero, add_zero, add_zero]
  have hx0_norm : ∫ p, ‖x 0 p‖ ^ 2 ∂P = 1 := by
    have hae : (fun p ↦ ‖x 0 p‖ ^ 2) =ᵐ[P] fun p ↦ ‖φ 0 p‖ ^ 2 :=
      hx0_ae.mono fun p hp ↦ by dsimp only; rw [hp]
    rw [integral_congr_ae hae]
    have hnorm : ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp
    simp only [φ, hnorm, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
      smul_eq_mul, mul_one]
  have hjump_pos : 0 < ∫ ξ, ‖coef.h 0 0 (WithLp.toLp 2 fun _ ↦ (1 : ℝ)) ξ‖ ^ 2 ∂ν := by
    dsimp only [coef, ν]
    simp_rw [example36Coefficients_h]
    rw [(example36_jump_integrable_and_integral c _).2]
    have hnorm : ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp
    rw [hnorm, mul_one]
    positivity
  refine ⟨hW, hc, hN, hP, isFiniteMeasure_example36JumpMeasure, example36JumpMeasure_pos,
    hjump_pos, hind, ⟨hH1, hH2⟩, x, hx_sol, hx_uniq, hx0_ae, hx0_norm⟩

end Example36

end

end

end arxiv_2009_06449

end Papers
