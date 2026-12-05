module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James T. Wilson, Viacheslav Borovitskiy,
   Alexander Terenin, Peter Mostowsky, Marc Peter Deisenroth, "Pathwise Conditioning of Gaussian
   Processes", Journal of Machine Learning Research 22(105):1-47 (2021), arXiv:2011.04026v1,
   https://arxiv.org/abs/2011.04026. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Random Fourier Features: Definitions, Unbiasedness, and Bernstein Finite-Maximum Bound

This module defines real random Fourier feature (RFF) basis functions, empirical RFF kernels,
stationary spectral kernels, and the joint RFF sampling distribution, proves unbiasedness of the
empirical RFF kernel, and establishes the finite-maximum Bernstein expectation bound used in
uniform RFF convergence.

## Main declarations

* `Papers.arxiv_2011_04026.rffFeature`: real cosine RFF basis function `ϕⱼ(x)`.
* `Papers.arxiv_2011_04026.rffKernel`: empirical RFF kernel `k̃(x, x') = ∑_{j=1}^ℓ ϕⱼ(x) ϕⱼ(x')`.
* `Papers.arxiv_2011_04026.uniformPhase`: uniform probability measure on `(0, 2π]`.
* `Papers.arxiv_2011_04026.spectralKernel`: stationary kernel `k(z) = ∫ cos(2 π ⟨ω, z⟩) dρ(ω)`.
* `Papers.arxiv_2011_04026.rffLaw`: joint i.i.d. sampling law of `(ω, τ)`.
* `Papers.arxiv_2011_04026.integral_rffKernel_eq_stationaryKernel`: `𝔼[k̃(x, x')] = k(x - x')`.
* `Papers.arxiv_2011_04026.bernstein_finset_sup_expectation_le`: Bernstein expectation bound for
  the maximum of sample averages over a nonempty finite family.

## Source correspondence

* Section 4.2: `rffFeature`, `rffKernel`, `spectralKernel`,
  `integral_rffKernel_eq_stationaryKernel`.
* Section 6.1: `bernstein_finset_sup_expectation_le`.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2011_04026

/-! ### RFF Basis Functions, Kernels, and Sampling Law -/

/-- The `j`-th real random Fourier feature basis function
`ϕⱼ(x) = √(2 / ℓ) cos(2 π ⟨ωⱼ, x⟩ + τⱼ)` (Wilson et al., 2021). -/
@[expose] noncomputable def rffFeature {d : ℕ} (ℓ : ℕ) (ω : Fin ℓ → EuclideanSpace ℝ (Fin d))
    (τ : Fin ℓ → ℝ) (j : Fin ℓ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (2 / (ℓ : ℝ)) * Real.cos (2 * Real.pi * ⟪ω j, x⟫ + τ j)

/-- Unfolding lemma for `rffFeature`. -/
lemma rffFeature_def {d : ℕ} (ℓ : ℕ) (ω : Fin ℓ → EuclideanSpace ℝ (Fin d)) (τ : Fin ℓ → ℝ)
    (j : Fin ℓ) (x : EuclideanSpace ℝ (Fin d)) :
    rffFeature ℓ ω τ j x =
      Real.sqrt (2 / (ℓ : ℝ)) * Real.cos (2 * Real.pi * ⟪ω j, x⟫ + τ j) := rfl

/-- Empirical kernel `k̃(x, x') = ∑_{j=1}^ℓ ϕⱼ(x) ϕⱼ(x')` induced by `ℓ` real random Fourier
features (Wilson et al., 2021). -/
@[expose] noncomputable def rffKernel {d : ℕ} (ℓ : ℕ) (ω : Fin ℓ → EuclideanSpace ℝ (Fin d))
    (τ : Fin ℓ → ℝ) (x x' : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin ℓ, rffFeature ℓ ω τ j x * rffFeature ℓ ω τ j x'

/-- Unfolding lemma for `rffKernel`. -/
lemma rffKernel_def {d : ℕ} (ℓ : ℕ) (ω : Fin ℓ → EuclideanSpace ℝ (Fin d)) (τ : Fin ℓ → ℝ)
    (x x' : EuclideanSpace ℝ (Fin d)) :
    rffKernel ℓ ω τ x x' = ∑ j : Fin ℓ, rffFeature ℓ ω τ j x * rffFeature ℓ ω τ j x' := rfl

/-- Uniform probability measure on `(0, 2π]` used for random Fourier feature phases. -/
@[expose] noncomputable def uniformPhase : Measure ℝ :=
  ENNReal.ofReal (2 * Real.pi)⁻¹ • MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi))

/-- Unfolding lemma for `uniformPhase`. -/
lemma uniformPhase_def :
    uniformPhase =
      ENNReal.ofReal (2 * Real.pi)⁻¹ • MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi)) :=
  rfl

instance instIsProbabilityMeasureUniformPhase : IsProbabilityMeasure uniformPhase where
  measure_univ := by
    have hpi : 0 < 2 * Real.pi := by positivity
    simp only [uniformPhase, smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
      smul_eq_mul]
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hpi.le), inv_mul_cancel₀ hpi.ne', ENNReal.ofReal_one]

/-- Stationary shift-invariant kernel `k(z) = ∫ cos(2 π ⟨ω, z⟩) dρ(ω)` determined by a spectral
probability measure `ρ` on `ℝ^d` (Wilson et al., 2021). -/
@[expose] noncomputable def spectralKernel {d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ w, Real.cos (2 * Real.pi * ⟪w, z⟫) ∂ρ

/-- Unfolding lemma for `spectralKernel`. -/
lemma spectralKernel_def {d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin d)) :
    spectralKernel ρ z = ∫ w, Real.cos (2 * Real.pi * ⟪w, z⟫) ∂ρ := rfl

/-- Joint sampling distribution of `ℓ` i.i.d. RFF parameter pairs `(ω, τ)` where `ωⱼ ~ ρ` and
`τⱼ ~ Uniform(0, 2π]` independently across `j : Fin ℓ`. -/
@[expose] noncomputable def rffLaw {d : ℕ} (ℓ : ℕ) (ρ : Measure (EuclideanSpace ℝ (Fin d))) :
    Measure ((Fin ℓ → EuclideanSpace ℝ (Fin d)) × (Fin ℓ → ℝ)) :=
  (Measure.pi fun _ : Fin ℓ ↦ ρ).prod (Measure.pi fun _ : Fin ℓ ↦ uniformPhase)

/-- Unfolding lemma for `rffLaw`. -/
lemma rffLaw_def {d : ℕ} (ℓ : ℕ) (ρ : Measure (EuclideanSpace ℝ (Fin d))) :
    rffLaw ℓ ρ =
      (Measure.pi fun _ : Fin ℓ ↦ ρ).prod (Measure.pi fun _ : Fin ℓ ↦ uniformPhase) := rfl

instance instIsProbabilityMeasureRffLaw {d : ℕ} (ℓ : ℕ)
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ] :
    IsProbabilityMeasure (rffLaw ℓ ρ) := by unfold rffLaw; infer_instance

/-- Expresses the empirical RFF kernel as the sample average of `ℓ` individual feature
products `2 cos(2 π ⟨ωⱼ, x⟩ + τⱼ) cos(2 π ⟨ωⱼ, x'⟩ + τⱼ)`. -/
lemma rffKernel_eq_average {d ℓ : ℕ} (ω : Fin ℓ → EuclideanSpace ℝ (Fin d))
    (τ : Fin ℓ → ℝ) (x x' : EuclideanSpace ℝ (Fin d)) :
    rffKernel ℓ ω τ x x' =
      (ℓ : ℝ)⁻¹ * ∑ j : Fin ℓ,
        2 * Real.cos (2 * Real.pi * ⟪ω j, x⟫ + τ j) *
          Real.cos (2 * Real.pi * ⟪ω j, x'⟫ + τ j) := by
  simp only [rffKernel, rffFeature, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsq := Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ 2 / (ℓ : ℝ))
  calc
    Real.sqrt (2 / (ℓ : ℝ)) * Real.cos (2 * Real.pi * ⟪ω j, x⟫ + τ j) *
        (Real.sqrt (2 / (ℓ : ℝ)) * Real.cos (2 * Real.pi * ⟪ω j, x'⟫ + τ j))
      = (Real.sqrt (2 / (ℓ : ℝ)) * Real.sqrt (2 / (ℓ : ℝ))) *
          (Real.cos (2 * Real.pi * ⟪ω j, x⟫ + τ j) *
            Real.cos (2 * Real.pi * ⟪ω j, x'⟫ + τ j)) := by ring
    _ = (ℓ : ℝ)⁻¹ * (2 * Real.cos (2 * Real.pi * ⟪ω j, x⟫ + τ j) *
          Real.cos (2 * Real.pi * ⟪ω j, x'⟫ + τ j)) := by rw [hsq]; ring

/-- Pointwise bound `|k(z)| ≤ 1` for the stationary kernel of a spectral probability measure. -/
lemma spectralKernel_abs_le_one {d : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure ρ] (z : EuclideanSpace ℝ (Fin d)) :
    |spectralKernel ρ z| ≤ 1 := by
  rw [spectralKernel]
  calc
    |∫ w, Real.cos (2 * Real.pi * ⟪w, z⟫) ∂ρ|
      ≤ ∫ w, ‖Real.cos (2 * Real.pi * ⟪w, z⟫)‖ ∂ρ := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun w ↦ Real.cos (2 * Real.pi * ⟪w, z⟫))
    _ ≤ ∫ _ : EuclideanSpace ℝ (Fin d), (1 : ℝ) ∂ρ :=
      integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const 1)
        (ae_of_all _ fun _ ↦ by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)
    _ = 1 := by simp

private lemma two_mul_cos_mul_cos_abs_le_two (a b : ℝ) : |2 * Real.cos a * Real.cos b| ≤ 2 := by
  rw [abs_mul, abs_mul, abs_of_pos (by positivity)]
  have h1 := Real.abs_cos_le_one a; have h2 := Real.abs_cos_le_one b
  nlinarith [abs_nonneg (Real.cos a), abs_nonneg (Real.cos b)]

/-- Pointwise bound `|k̃(x, x')| ≤ 2` for the empirical RFF kernel. -/
lemma rffKernel_abs_le_two {d ℓ : ℕ} (ω : Fin ℓ → EuclideanSpace ℝ (Fin d))
    (τ : Fin ℓ → ℝ) (x x' : EuclideanSpace ℝ (Fin d)) :
    |rffKernel ℓ ω τ x x'| ≤ 2 := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · simp [rffKernel]
  rw [rffKernel_eq_average, abs_mul, abs_of_nonneg (by positivity)]
  have hsum :
      |∑ j : Fin ℓ, 2 * Real.cos (2 * Real.pi * ⟪ω j, x⟫ + τ j) *
        Real.cos (2 * Real.pi * ⟪ω j, x'⟫ + τ j)| ≤ ∑ _ : Fin ℓ, (2 : ℝ) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
      two_mul_cos_mul_cos_abs_le_two _ _)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  calc
    (ℓ : ℝ)⁻¹ * |∑ j : Fin ℓ, 2 * Real.cos (2 * Real.pi * ⟪ω j, x⟫ + τ j) *
        Real.cos (2 * Real.pi * ⟪ω j, x'⟫ + τ j)|
      ≤ (ℓ : ℝ)⁻¹ * ((ℓ : ℝ) * 2) := by gcongr
    _ = 2 := by field_simp [(Nat.cast_ne_zero.2 hℓ.ne' : (ℓ : ℝ) ≠ 0)]

/-! ### Unbiasedness of Random Fourier Features -/

private lemma two_mul_cos_mul_cos (α β : ℝ) :
    2 * Real.cos α * Real.cos β = Real.cos (α - β) + Real.cos (α + β) := by
  rw [Real.cos_sub, Real.cos_add]; ring

private lemma integral_cos_add_two_mul_uniformPhase (c : ℝ) :
    ∫ t, Real.cos (c + 2 * t) ∂uniformPhase = 0 := by
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [uniformPhase, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.2 hpi.le),
    ← intervalIntegral.integral_of_le hpi.le]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun s ↦ Real.sin (c + 2 * s) / 2) (Real.cos (c + 2 * t)) t := fun t _ ↦ by
    have h2 : HasDerivAt (fun s ↦ Real.sin (c + 2 * s)) (Real.cos (c + 2 * t) * 2) t :=
      HasDerivAt.comp (h₂ := Real.sin) t (Real.hasDerivAt_sin (c + 2 * t))
        (by simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).const_add c)
    convert h2.div_const (2 : ℝ) using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have harg : c + 2 * (2 * Real.pi) = (c + 2 * 0 + 2 * Real.pi) + 2 * Real.pi := by ring
  rw [harg, Real.sin_add_two_pi, Real.sin_add_two_pi]; simp

/-- Expectation of a single unscaled RFF feature product
`2 cos(2 π ⟨ω, x⟩ + τ) cos(2 π ⟨ω, x'⟩ + τ)` under `ρ × uniformPhase` equals
`spectralKernel ρ (x - x')`. -/
theorem integral_single_rffFeature_prod_eq_spectralKernel {d : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ]
    (x x' : EuclideanSpace ℝ (Fin d)) :
    ∫ p, 2 * Real.cos (2 * Real.pi * ⟪p.1, x⟫ + p.2) *
        Real.cos (2 * Real.pi * ⟪p.1, x'⟫ + p.2) ∂(ρ.prod uniformPhase) =
      spectralKernel ρ (x - x') := by
  have htrig (p : EuclideanSpace ℝ (Fin d) × ℝ) :
      2 * Real.cos (2 * Real.pi * ⟪p.1, x⟫ + p.2) *
          Real.cos (2 * Real.pi * ⟪p.1, x'⟫ + p.2) =
        Real.cos (2 * Real.pi * ⟪p.1, x - x'⟫) +
          Real.cos (2 * Real.pi * ⟪p.1, x + x'⟫ + 2 * p.2) := by
    rw [two_mul_cos_mul_cos, inner_sub_right, inner_add_right]; congr 1 <;> congr 1 <;> ring
  simp_rw [htrig]
  have hcont : Continuous fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      Real.cos (2 * Real.pi * ⟪p.1, x - x'⟫) +
        Real.cos (2 * Real.pi * ⟪p.1, x + x'⟫ + 2 * p.2) := by fun_prop
  have hint : Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        Real.cos (2 * Real.pi * ⟪p.1, x - x'⟫) +
          Real.cos (2 * Real.pi * ⟪p.1, x + x'⟫ + 2 * p.2))
      (ρ.prod uniformPhase) :=
    Integrable.of_bound hcont.aestronglyMeasurable 2 (ae_of_all _ fun p ↦ by
      rw [Real.norm_eq_abs, ← htrig p]; exact two_mul_cos_mul_cos_abs_le_two _ _)
  rw [integral_prod _ hint]
  have hcont_t (w : EuclideanSpace ℝ (Fin d)) :
      Continuous fun t : ℝ ↦ Real.cos (2 * Real.pi * ⟪w, x + x'⟫ + 2 * t) := by fun_prop
  have hint_cos (w : EuclideanSpace ℝ (Fin d)) :
      Integrable (fun t : ℝ ↦ Real.cos (2 * Real.pi * ⟪w, x + x'⟫ + 2 * t)) uniformPhase :=
    Integrable.of_bound (hcont_t w).aestronglyMeasurable 1
      (ae_of_all _ fun _ ↦ by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)
  simp_rw [integral_add (integrable_const _) (hint_cos _), integral_const, Measure.real,
    measure_univ, ENNReal.toReal_one, one_smul, integral_cos_add_two_mul_uniformPhase,
    add_zero, spectralKernel]

/-- Unbiasedness of the empirical RFF kernel: for every `ℓ > 0`, the expectation of
`rffKernel ℓ ω τ x x'` under `rffLaw ℓ ρ` equals `spectralKernel ρ (x - x')`. -/
theorem integral_rffKernel_eq_stationaryKernel {d ℓ : ℕ} (hℓ : 0 < ℓ)
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ]
    (x x' : EuclideanSpace ℝ (Fin d)) :
    ∫ param, rffKernel ℓ param.1 param.2 x x' ∂(rffLaw ℓ ρ) = spectralKernel ρ (x - x') := by
  simp_rw [rffKernel_eq_average]; rw [integral_const_mul]
  have hcont_param (j : Fin ℓ) :
      Continuous fun param : (Fin ℓ → EuclideanSpace ℝ (Fin d)) × (Fin ℓ → ℝ) ↦
        2 * Real.cos (2 * Real.pi * ⟪param.1 j, x⟫ + param.2 j) *
          Real.cos (2 * Real.pi * ⟪param.1 j, x'⟫ + param.2 j) := by fun_prop
  have hint (j : Fin ℓ) :
      Integrable
        (fun param : (Fin ℓ → EuclideanSpace ℝ (Fin d)) × (Fin ℓ → ℝ) ↦
          2 * Real.cos (2 * Real.pi * ⟪param.1 j, x⟫ + param.2 j) *
            Real.cos (2 * Real.pi * ⟪param.1 j, x'⟫ + param.2 j))
        (rffLaw ℓ ρ) :=
    Integrable.of_bound (hcont_param j).aestronglyMeasurable 2 (ae_of_all _ fun param ↦ by
      rw [Real.norm_eq_abs]; exact two_mul_cos_mul_cos_abs_le_two _ _)
  rw [integral_finsetSum _ fun j _ ↦ hint j]
  have hcont_single : Continuous fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      2 * Real.cos (2 * Real.pi * ⟪p.1, x⟫ + p.2) *
        Real.cos (2 * Real.pi * ⟪p.1, x'⟫ + p.2) := by fun_prop
  have hterm (j : Fin ℓ) :
      ∫ param, 2 * Real.cos (2 * Real.pi * ⟪param.1 j, x⟫ + param.2 j) *
          Real.cos (2 * Real.pi * ⟪param.1 j, x'⟫ + param.2 j) ∂(rffLaw ℓ ρ) =
        spectralKernel ρ (x - x') := by
    let proj : (Fin ℓ → EuclideanSpace ℝ (Fin d)) × (Fin ℓ → ℝ) →
        EuclideanSpace ℝ (Fin d) × ℝ := fun param ↦ (param.1 j, param.2 j)
    have hmap : (rffLaw ℓ ρ).map proj = ρ.prod uniformPhase := by
      change ((Measure.pi fun _ : Fin ℓ ↦ ρ).prod (Measure.pi fun _ : Fin ℓ ↦ uniformPhase)).map
        (Prod.map (Function.eval j) (Function.eval j)) = ρ.prod uniformPhase
      rw [← Measure.map_prod_map _ _ (measurable_pi_apply j) (measurable_pi_apply j),
        (measurePreserving_eval (fun _ : Fin ℓ ↦ ρ) j).map_eq,
        (measurePreserving_eval (fun _ : Fin ℓ ↦ uniformPhase) j).map_eq]
    rw [← integral_single_rffFeature_prod_eq_spectralKernel ρ x x', ← hmap,
      integral_map (by fun_prop : Measurable proj).aemeasurable
        hcont_single.aestronglyMeasurable]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [(Nat.cast_ne_zero.2 hℓ.ne' : (ℓ : ℝ) ≠ 0)]

/-! ### Bernstein Moment Generating Function and Finite-Maximum Expectation Bound -/

private lemma exp_le_one_add_add_sq {x : ℝ} (hx : |x| ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 := by
  have hb := Real.exp_bound hx (by decide : 0 < 2)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial_zero,
    Nat.factorial_one, Nat.cast_one, pow_zero, pow_one, div_one, zero_add] at hb
  have hfac : |x| ^ 2 * ((2 : ℕ).succ / ((2 : ℕ).factorial * 2)) ≤ x ^ 2 := by
    rw [sq_abs]; norm_num; nlinarith [sq_nonneg x]
  linarith [(abs_sub_le_iff.1 hb).1]

private lemma mgf_le_exp_of_bounded_zero_mean {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {W : Ω → ℝ} {B₀ v_sq t : ℝ}
    (hW_meas : AEMeasurable W μ) (hB₀ : 0 < B₀) (hW_bdd : ∀ ω, |W ω| ≤ B₀)
    (hW_mean : ∫ ω, W ω ∂μ = 0) (hW_var : ∫ ω, (W ω) ^ 2 ∂μ ≤ v_sq)
    (ht0 : 0 ≤ t) (ht1 : t ≤ B₀⁻¹) :
    ∫ ω, Real.exp (t * W ω) ∂μ ≤ Real.exp (t ^ 2 * v_sq) := by
  have hint_W : Integrable W μ :=
    Integrable.of_bound hW_meas.aestronglyMeasurable B₀
      (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hW_bdd ω)
  have hint_W2 : Integrable (fun ω ↦ (W ω) ^ 2) μ :=
    Integrable.of_bound (hW_meas.pow_const 2).aestronglyMeasurable (B₀ ^ 2)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hW_bdd ω) 2)
  have hint_exp : Integrable (fun ω ↦ Real.exp (t * W ω)) μ :=
    Integrable.of_bound ((hW_meas.const_mul t).exp).aestronglyMeasurable (Real.exp (t * B₀))
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
        exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hW_bdd ω)) ht0)
  have hpt : ∀ ω, Real.exp (t * W ω) ≤ 1 + t * W ω + t ^ 2 * (W ω) ^ 2 := fun ω ↦ by
    have hx : |t * W ω| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg ht0]
      exact (mul_le_mul ht1 (hW_bdd ω) (abs_nonneg _) (inv_nonneg.2 hB₀.le)).trans_eq
        (inv_mul_cancel₀ hB₀.ne')
    exact (exp_le_one_add_add_sq hx).trans_eq (by ring)
  calc
    ∫ ω, Real.exp (t * W ω) ∂μ ≤ ∫ ω, (1 + t * W ω + t ^ 2 * (W ω) ^ 2) ∂μ :=
      integral_mono hint_exp (((integrable_const 1).add (hint_W.const_mul t)).add
        (hint_W2.const_mul (t ^ 2))) hpt
    _ = 1 + t * (∫ ω, W ω ∂μ) + t ^ 2 * (∫ ω, (W ω) ^ 2 ∂μ) := by
        rw [integral_add (f := fun ω ↦ 1 + t * W ω) (g := fun ω ↦ t ^ 2 * (W ω) ^ 2)
              ((integrable_const (1 : ℝ)).add (hint_W.const_mul t)) (hint_W2.const_mul (t ^ 2)),
          integral_add (f := fun _ ↦ (1 : ℝ)) (g := fun ω ↦ t * W ω)
              (integrable_const (1 : ℝ)) (hint_W.const_mul t),
          integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul,
          integral_const_mul, integral_const_mul]
    _ ≤ 1 + t ^ 2 * v_sq := by rw [hW_mean, mul_zero, add_zero]; gcongr
    _ ≤ Real.exp (t ^ 2 * v_sq) := by linarith [Real.add_one_le_exp (t ^ 2 * v_sq)]

private lemma integrable_rffLaw_exp_sum {d ℓ : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure ρ] {W : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    {B₀ t : ℝ} (hW_meas : Measurable W) (hW_bdd : ∀ p, |W p| ≤ B₀) (ht0 : 0 ≤ t) :
    Integrable
      (fun param : (Fin ℓ → EuclideanSpace ℝ (Fin d)) × (Fin ℓ → ℝ) ↦
        Real.exp (t * ∑ j : Fin ℓ, W (param.1 j, param.2 j)))
      (rffLaw ℓ ρ) := by
  have hm : Measurable
      (fun param : (Fin ℓ → EuclideanSpace ℝ (Fin d)) × (Fin ℓ → ℝ) ↦
        Real.exp (t * ∑ j : Fin ℓ, W (param.1 j, param.2 j))) :=
    Real.measurable_exp.comp (measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun j _ ↦
      hW_meas.comp (((measurable_pi_apply j).comp measurable_fst).prodMk
        ((measurable_pi_apply j).comp measurable_snd))))
  refine Integrable.of_bound hm.aestronglyMeasurable (Real.exp ((ℓ : ℝ) * t * B₀))
    (ae_of_all _ fun param ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  have hsum : ∑ j : Fin ℓ, W (param.1 j, param.2 j) ≤ (ℓ : ℝ) * B₀ :=
    (Finset.sum_le_sum fun j _ ↦ (le_abs_self _).trans (hW_bdd _)).trans (by simp)
  nlinarith

private lemma rffLaw_mgf_sum_le {d ℓ : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure ρ] {W : EuclideanSpace ℝ (Fin d) × ℝ → ℝ}
    {B₀ v_sq t : ℝ} (hW_meas : Measurable W) (hB₀ : 0 < B₀)
    (hW_bdd : ∀ p, |W p| ≤ B₀) (hW_mean : ∫ p, W p ∂(ρ.prod uniformPhase) = 0)
    (hW_var : ∫ p, (W p) ^ 2 ∂(ρ.prod uniformPhase) ≤ v_sq)
    (ht0 : 0 ≤ t) (ht1 : t ≤ B₀⁻¹) :
    ∫ param, Real.exp (t * ∑ j : Fin ℓ, W (param.1 j, param.2 j)) ∂(rffLaw ℓ ρ) ≤
      Real.exp ((ℓ : ℝ) * t ^ 2 * v_sq) := by
  rw [rffLaw, integral_prod _ (integrable_rffLaw_exp_sum ρ hW_meas hW_bdd ht0)]
  have hinner (ω : Fin ℓ → EuclideanSpace ℝ (Fin d)) :
      ∫ τ, Real.exp (t * ∑ j : Fin ℓ, W (ω j, τ j)) ∂(Measure.pi fun _ : Fin ℓ ↦ uniformPhase) =
        ∏ j : Fin ℓ, ∫ s, Real.exp (t * W (ω j, s)) ∂uniformPhase := by
    simp_rw [Finset.mul_sum, Real.exp_sum]
    exact MeasureTheory.integral_fintype_prod_eq_prod (fun j s ↦ Real.exp (t * W (ω j, s)))
  simp_rw [hinner]
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (fun _ w ↦ ∫ s, Real.exp (t * W (w, s)) ∂uniformPhase)]
  have hsingle :
      ∫ w, (∫ s, Real.exp (t * W (w, s)) ∂uniformPhase) ∂ρ ≤ Real.exp (t ^ 2 * v_sq) := by
    have hm1 : Measurable fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ Real.exp (t * W p) :=
      Real.measurable_exp.comp (measurable_const.mul hW_meas)
    have hint1 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ Real.exp (t * W p))
        (ρ.prod uniformPhase) :=
      Integrable.of_bound hm1.aestronglyMeasurable (Real.exp (t * B₀)) (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
        exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hW_bdd p)) ht0)
    rw [← integral_prod _ hint1]
    exact mgf_le_exp_of_bounded_zero_mean hW_meas.aemeasurable hB₀ hW_bdd hW_mean hW_var ht0 ht1
  have hprod_le : ∀ n : ℕ,
      (∏ _ : Fin n, ∫ w, (∫ s, Real.exp (t * W (w, s)) ∂uniformPhase) ∂ρ) ≤
        (Real.exp (t ^ 2 * v_sq)) ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Fin.prod_univ_succ, pow_succ']
      exact mul_le_mul hsingle ih
        (Finset.prod_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ integral_nonneg fun _ ↦
          (Real.exp_pos _).le) (Real.exp_pos _).le
  calc
    ∏ j : Fin ℓ, ∫ w, (∫ s, Real.exp (t * W (w, s)) ∂uniformPhase) ∂ρ
      ≤ (Real.exp (t ^ 2 * v_sq)) ^ ℓ := hprod_le ℓ
    _ = Real.exp ((ℓ : ℝ) * t ^ 2 * v_sq) := by rw [← Real.exp_nat_mul]; ring_nf

private lemma measurable_finset_sup' {Ω α : Type*} [MeasurableSpace Ω]
    (E : Finset α) (hE : E.Nonempty) (f : α → Ω → ℝ) (hf : ∀ e ∈ E, Measurable (f e)) :
    Measurable (fun ω ↦ E.sup' hE (fun e ↦ f e ω)) := by
  refine measurable_of_Ioi fun c ↦ ?_
  change MeasurableSet {ω | c < E.sup' hE (fun e ↦ f e ω)}
  have hset : {ω | c < E.sup' hE (fun e ↦ f e ω)} = ⋃ e ∈ E, {ω | c < f e ω} := by
    ext ω; simp [Finset.lt_sup'_iff]
  rw [hset]
  exact E.measurableSet_biUnion fun e he ↦ measurableSet_lt measurable_const (hf e he)

private lemma bernstein_exp_moment_bound {d ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ]
    {α : Type*} (E : Finset α) (hE : E.Nonempty)
    (W : α → EuclideanSpace ℝ (Fin d) × ℝ → ℝ) {B₀ v lam : ℝ}
    (hB₀ : 0 < B₀) (hlam0 : 0 < lam) (hlam1 : lam ≤ (ℓ : ℝ) * B₀⁻¹)
    (hW_meas : ∀ e ∈ E, Measurable (W e))
    (hW_bdd : ∀ e ∈ E, ∀ p, |W e p| ≤ B₀)
    (hW_mean : ∀ e ∈ E, ∫ p, W e p ∂(ρ.prod uniformPhase) = 0)
    (hW_var : ∀ e ∈ E, ∫ p, (W e p) ^ 2 ∂(ρ.prod uniformPhase) ≤ v ^ 2) :
    ∫ param, E.sup' hE
        (fun e ↦ |(ℓ : ℝ)⁻¹ * ∑ j : Fin ℓ, W e (param.1 j, param.2 j)|)
      ∂(rffLaw ℓ ρ) ≤
      Real.log (2 * (E.card : ℝ)) / lam + lam * v ^ 2 / (ℓ : ℝ) := by
  classical
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.2 (Nat.succ_le_iff.1 hℓ)
  have hℓ_ne : (ℓ : ℝ) ≠ 0 := hℓ_pos.ne'
  let M : ((Fin ℓ → EuclideanSpace ℝ (Fin d)) × (Fin ℓ → ℝ)) → ℝ :=
    fun param ↦ E.sup' hE (fun e ↦ |(ℓ : ℝ)⁻¹ * ∑ j : Fin ℓ, W e (param.1 j, param.2 j)|)
  have hM_meas : Measurable M := by
    refine measurable_finset_sup' E hE _ fun e he ↦
      continuous_abs.measurable.comp (measurable_const.mul ?_)
    refine Finset.measurable_fun_sum Finset.univ fun j _ ↦ ?_
    exact (hW_meas e he).comp (((measurable_pi_apply j).comp measurable_fst).prodMk
      ((measurable_pi_apply j).comp measurable_snd))
  have hM_bdd : ∀ param, |M param| ≤ B₀ := by
    intro param
    have hE' := hE; rcases hE' with ⟨e₀, he₀⟩
    have hnonneg : 0 ≤ M param := (abs_nonneg _).trans
      (Finset.le_sup' (fun e ↦ |(ℓ : ℝ)⁻¹ * ∑ j : Fin ℓ, W e (param.1 j, param.2 j)|) he₀)
    rw [abs_of_nonneg hnonneg]
    refine Finset.sup'_le hE _ fun e he ↦ ?_
    rw [abs_mul, abs_of_nonneg (inv_nonneg.2 hℓ_pos.le)]
    have hsum : |∑ j : Fin ℓ, W e (param.1 j, param.2 j)| ≤ ∑ _ : Fin ℓ, B₀ :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hW_bdd e he _)
    calc
      (ℓ : ℝ)⁻¹ * |∑ j : Fin ℓ, W e (param.1 j, param.2 j)|
        ≤ (ℓ : ℝ)⁻¹ * ∑ _ : Fin ℓ, B₀ := by gcongr
      _ = B₀ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← mul_assoc, inv_mul_cancel₀ hℓ_ne, one_mul]
  have hint_M : Integrable M (rffLaw ℓ ρ) :=
    Integrable.of_bound hM_meas.aestronglyMeasurable B₀
      (ae_of_all _ fun param ↦ by simpa [Real.norm_eq_abs] using hM_bdd param)
  generalize ht_def : lam * (ℓ : ℝ)⁻¹ = t
  have ht0 : 0 ≤ t := ht_def ▸ mul_nonneg hlam0.le (inv_nonneg.2 hℓ_pos.le)
  have ht1 : t ≤ B₀⁻¹ :=
    ht_def ▸ (mul_le_mul_of_nonneg_right hlam1 (inv_nonneg.2 hℓ_pos.le)).trans_eq
      (by field_simp [hℓ_ne])
  have hint_expM : Integrable (fun param ↦ Real.exp (lam * M param)) (rffLaw ℓ ρ) :=
    Integrable.of_bound
      ((Real.measurable_exp.comp (measurable_const.mul hM_meas)).aestronglyMeasurable)
      (Real.exp (lam * B₀)) (ae_of_all _ fun param ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
        exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hM_bdd param)) hlam0.le)
  have hjensen : Real.exp (lam * ∫ param, M param ∂(rffLaw ℓ ρ)) ≤
      ∫ param, Real.exp (lam * M param) ∂(rffLaw ℓ ρ) := by
    simpa only [Function.comp_def, integral_const_mul] using
      ConvexOn.map_integral_le convexOn_exp Real.continuous_exp.continuousOn
        isClosed_univ (ae_of_all _ fun _ ↦ Set.mem_univ _) (hint_M.const_mul lam) hint_expM
  have hpt_exp : ∀ param, Real.exp (lam * M param) ≤
      ∑ e ∈ E,
        (Real.exp (t * ∑ j : Fin ℓ, W e (param.1 j, param.2 j)) +
          Real.exp (t * ∑ j : Fin ℓ, (-W e (param.1 j, param.2 j)))) := by
    intro param
    rcases Finset.exists_mem_eq_sup' hE
        (fun e ↦ |(ℓ : ℝ)⁻¹ * ∑ j : Fin ℓ, W e (param.1 j, param.2 j)|) with
      ⟨e0, he0, heq⟩
    have harg : lam * |(ℓ : ℝ)⁻¹ * ∑ j : Fin ℓ, W e0 (param.1 j, param.2 j)| =
        |t * ∑ j : Fin ℓ, W e0 (param.1 j, param.2 j)| := by
      rw [abs_mul, abs_of_nonneg (inv_nonneg.2 hℓ_pos.le), abs_mul, abs_of_nonneg ht0, ← ht_def]
      ring
    have hle_sum :
        Real.exp (lam * M param) ≤
          Real.exp (t * ∑ j : Fin ℓ, W e0 (param.1 j, param.2 j)) +
            Real.exp (t * ∑ j : Fin ℓ, (-W e0 (param.1 j, param.2 j))) := by
      dsimp only [M]; rw [heq, harg]
      rcases le_total 0 (t * ∑ j : Fin ℓ, W e0 (param.1 j, param.2 j)) with hpos | hneg
      · rw [abs_of_nonneg hpos]
        linarith [Real.exp_pos (t * ∑ j : Fin ℓ, (-W e0 (param.1 j, param.2 j)))]
      · rw [abs_of_nonpos hneg]
        have hneg_eq : -(t * ∑ j : Fin ℓ, W e0 (param.1 j, param.2 j)) =
            t * ∑ j : Fin ℓ, (-W e0 (param.1 j, param.2 j)) := by simp [Finset.sum_neg_distrib]
        rw [hneg_eq]; linarith [Real.exp_pos (t * ∑ j : Fin ℓ, W e0 (param.1 j, param.2 j))]
    exact hle_sum.trans (Finset.single_le_sum
      (f := fun e ↦ Real.exp (t * ∑ j : Fin ℓ, W e (param.1 j, param.2 j)) +
        Real.exp (t * ∑ j : Fin ℓ, (-W e (param.1 j, param.2 j))))
      (fun _ _ ↦ by positivity) he0)
  have hint_pos (e : α) (he : e ∈ E) :
      Integrable
        (fun param : (Fin ℓ → EuclideanSpace ℝ (Fin d)) × (Fin ℓ → ℝ) ↦
          Real.exp (t * ∑ j : Fin ℓ, W e (param.1 j, param.2 j))) (rffLaw ℓ ρ) :=
    integrable_rffLaw_exp_sum (ℓ := ℓ) ρ (hW_meas e he) (hW_bdd e he) ht0
  have hneg_bdd (e : α) (he : e ∈ E) (p : EuclideanSpace ℝ (Fin d) × ℝ) :
      |(fun q ↦ -W e q) p| ≤ B₀ := by
    simpa only [abs_neg] using hW_bdd e he p
  have hint_neg (e : α) (he : e ∈ E) :
      Integrable
        (fun param : (Fin ℓ → EuclideanSpace ℝ (Fin d)) × (Fin ℓ → ℝ) ↦
          Real.exp (t * ∑ j : Fin ℓ, (-W e (param.1 j, param.2 j)))) (rffLaw ℓ ρ) :=
    integrable_rffLaw_exp_sum (ℓ := ℓ) ρ (W := fun q ↦ -W e q)
      (measurable_neg.comp (hW_meas e he)) (hneg_bdd e he) ht0
  have hint_pair (e : α) (he : e ∈ E) :
      Integrable
        (fun param : (Fin ℓ → EuclideanSpace ℝ (Fin d)) × (Fin ℓ → ℝ) ↦
          Real.exp (t * ∑ j : Fin ℓ, W e (param.1 j, param.2 j)) +
            Real.exp (t * ∑ j : Fin ℓ, (-W e (param.1 j, param.2 j)))) (rffLaw ℓ ρ) :=
    (hint_pos e he).add (hint_neg e he)
  have hneg_mean (e : α) (he : e ∈ E) :
      ∫ p, (fun q ↦ -W e q) p ∂(ρ.prod uniformPhase) = 0 := by
    simp [integral_neg, hW_mean e he]
  have hneg_var (e : α) (he : e ∈ E) :
      ∫ p, ((fun q ↦ -W e q) p) ^ 2 ∂(ρ.prod uniformPhase) ≤ v ^ 2 := by
    simpa only [neg_sq] using hW_var e he
  have hpos_le (e : α) (he : e ∈ E) :
      ∫ param, Real.exp (t * ∑ j : Fin ℓ, W e (param.1 j, param.2 j)) ∂(rffLaw ℓ ρ) ≤
        Real.exp ((ℓ : ℝ) * t ^ 2 * v ^ 2) :=
    rffLaw_mgf_sum_le (ℓ := ℓ) ρ (hW_meas e he) hB₀ (hW_bdd e he) (hW_mean e he)
      (hW_var e he) ht0 ht1
  have hneg_le (e : α) (he : e ∈ E) :
      ∫ param, Real.exp (t * ∑ j : Fin ℓ, (-W e (param.1 j, param.2 j))) ∂(rffLaw ℓ ρ) ≤
        Real.exp ((ℓ : ℝ) * t ^ 2 * v ^ 2) :=
    rffLaw_mgf_sum_le (ℓ := ℓ) ρ (W := fun q ↦ -W e q)
      (measurable_neg.comp (hW_meas e he)) hB₀ (hneg_bdd e he)
      (hneg_mean e he) (hneg_var e he) ht0 ht1
  have hpair_le (e : α) (he : e ∈ E) :
      ∫ param,
          (Real.exp (t * ∑ j : Fin ℓ, W e (param.1 j, param.2 j)) +
            Real.exp (t * ∑ j : Fin ℓ, (-W e (param.1 j, param.2 j)))) ∂(rffLaw ℓ ρ) ≤
        Real.exp ((ℓ : ℝ) * t ^ 2 * v ^ 2) + Real.exp ((ℓ : ℝ) * t ^ 2 * v ^ 2) := by
    rw [integral_add (hint_pos e he) (hint_neg e he)]
    exact add_le_add (hpos_le e he) (hneg_le e he)
  have hmgf_sum :
      ∫ param, Real.exp (lam * M param) ∂(rffLaw ℓ ρ) ≤
        2 * (E.card : ℝ) * Real.exp (lam ^ 2 * v ^ 2 / (ℓ : ℝ)) := by
    calc
      ∫ param, Real.exp (lam * M param) ∂(rffLaw ℓ ρ)
        ≤ ∫ param, ∑ e ∈ E,
            (Real.exp (t * ∑ j : Fin ℓ, W e (param.1 j, param.2 j)) +
              Real.exp (t * ∑ j : Fin ℓ, (-W e (param.1 j, param.2 j)))) ∂(rffLaw ℓ ρ) :=
          integral_mono hint_expM (integrable_finsetSum E hint_pair) hpt_exp
      _ = ∑ e ∈ E, ∫ param,
            (Real.exp (t * ∑ j : Fin ℓ, W e (param.1 j, param.2 j)) +
              Real.exp (t * ∑ j : Fin ℓ, (-W e (param.1 j, param.2 j)))) ∂(rffLaw ℓ ρ) :=
          integral_finsetSum E hint_pair
      _ ≤ ∑ _ ∈ E, (Real.exp ((ℓ : ℝ) * t ^ 2 * v ^ 2) + Real.exp ((ℓ : ℝ) * t ^ 2 * v ^ 2)) :=
          Finset.sum_le_sum fun e he ↦ hpair_le e he
      _ = 2 * (E.card : ℝ) * Real.exp (lam ^ 2 * v ^ 2 / (ℓ : ℝ)) := by
          simp only [Finset.sum_const, nsmul_eq_mul, ← ht_def]
          have hexp_eq : (ℓ : ℝ) * (lam * (ℓ : ℝ)⁻¹) ^ 2 * v ^ 2 =
              lam ^ 2 * v ^ 2 / (ℓ : ℝ) := by field_simp [hℓ_ne]
          rw [hexp_eq]; ring
  have hcard_pos : (0 : ℝ) < 2 * (E.card : ℝ) := by
    have : 1 ≤ E.card := Finset.card_pos.2 hE; positivity
  have hlog := Real.log_le_log (Real.exp_pos _) (hjensen.trans hmgf_sum)
  rw [Real.log_exp, Real.log_mul hcard_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  calc
    ∫ param, M param ∂(rffLaw ℓ ρ)
      = (lam * ∫ param, M param ∂(rffLaw ℓ ρ)) / lam := by field_simp [hlam0.ne']
    _ ≤ (Real.log (2 * (E.card : ℝ)) + lam ^ 2 * v ^ 2 / (ℓ : ℝ)) / lam := by gcongr
    _ = Real.log (2 * (E.card : ℝ)) / lam + lam * v ^ 2 / (ℓ : ℝ) := by field_simp [hlam0.ne']

/-- Bernstein finite-maximum expectation bound for i.i.d. bounded zero-mean RFF sample averages:
for any nonempty finite family `E` of centered observables `W e` bounded by `B₀ > 0` with second
moments at most `v ^ 2`, the expected supremum over `e ∈ E` of `|ℓ⁻¹ ∑_{j=1}^ℓ W e (ωⱼ, τⱼ)|`
is bounded by `2 v √(log(2 |E|) / ℓ) + 2 B₀ log(2 |E|) / ℓ`. -/
theorem bernstein_finset_sup_expectation_le {d ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ]
    {α : Type*} (E : Finset α) (hE : E.Nonempty)
    (W : α → EuclideanSpace ℝ (Fin d) × ℝ → ℝ) {B₀ v : ℝ}
    (hB₀ : 0 < B₀) (hv : 0 ≤ v)
    (hW_meas : ∀ e ∈ E, Measurable (W e))
    (hW_bdd : ∀ e ∈ E, ∀ p, |W e p| ≤ B₀)
    (hW_mean : ∀ e ∈ E, ∫ p, W e p ∂(ρ.prod uniformPhase) = 0)
    (hW_var : ∀ e ∈ E, ∫ p, (W e p) ^ 2 ∂(ρ.prod uniformPhase) ≤ v ^ 2) :
    ∫ param, E.sup' hE
        (fun e ↦ |(ℓ : ℝ)⁻¹ * ∑ j : Fin ℓ, W e (param.1 j, param.2 j)|)
      ∂(rffLaw ℓ ρ) ≤
      2 * v * Real.sqrt (Real.log (2 * (E.card : ℝ)) / (ℓ : ℝ)) +
        2 * B₀ * Real.log (2 * (E.card : ℝ)) / (ℓ : ℝ) := by
  classical
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.2 (Nat.succ_le_iff.1 hℓ)
  have hℓ_ne : (ℓ : ℝ) ≠ 0 := hℓ_pos.ne'
  let M : ((Fin ℓ → EuclideanSpace ℝ (Fin d)) × (Fin ℓ → ℝ)) → ℝ :=
    fun param ↦ E.sup' hE (fun e ↦ |(ℓ : ℝ)⁻¹ * ∑ j : Fin ℓ, W e (param.1 j, param.2 j)|)
  have hkey (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam ≤ (ℓ : ℝ) * B₀⁻¹) :
      ∫ param, M param ∂(rffLaw ℓ ρ) ≤
        Real.log (2 * (E.card : ℝ)) / lam + lam * v ^ 2 / (ℓ : ℝ) :=
    bernstein_exp_moment_bound hℓ ρ E hE W hB₀ hlam0 hlam1 hW_meas hW_bdd hW_mean hW_var
  have hcard1 : (1 : ℝ) ≤ (E.card : ℝ) := Nat.one_le_cast.2 (Finset.card_pos.2 hE)
  have hlog_pos : 0 < Real.log (2 * (E.card : ℝ)) := Real.log_pos (by linarith)
  rcases hv.eq_or_lt with rfl | hv_pos
  · have hk := hkey ((ℓ : ℝ) * B₀⁻¹) (by positivity) le_rfl
    simp only [sq, mul_zero, zero_div, add_zero] at hk
    have hpos_b : 0 ≤ B₀ * Real.log (2 * (E.card : ℝ)) / (ℓ : ℝ) := by positivity
    have h0 : 2 * (0 : ℝ) * Real.sqrt (Real.log (2 * (E.card : ℝ)) / (ℓ : ℝ)) = 0 := by ring
    have h2 : 2 * B₀ * Real.log (2 * (E.card : ℝ)) / (ℓ : ℝ) =
        2 * (B₀ * Real.log (2 * (E.card : ℝ)) / (ℓ : ℝ)) := by ring
    calc
      ∫ param, M param ∂(rffLaw ℓ ρ)
        ≤ Real.log (2 * (E.card : ℝ)) / ((ℓ : ℝ) * B₀⁻¹) := hk
      _ = B₀ * Real.log (2 * (E.card : ℝ)) / (ℓ : ℝ) := by field_simp [hℓ_ne, hB₀.ne']
      _ ≤ 2 * 0 * Real.sqrt (Real.log (2 * (E.card : ℝ)) / (ℓ : ℝ)) +
            2 * B₀ * Real.log (2 * (E.card : ℝ)) / (ℓ : ℝ) := by rw [h0, h2]; linarith
  · set lam₂ : ℝ := Real.sqrt ((ℓ : ℝ) * Real.log (2 * (E.card : ℝ))) / v
    have hlam₂_pos : 0 < lam₂ := div_pos (Real.sqrt_pos.2 (by positivity)) hv_pos
    have hk := hkey (min ((ℓ : ℝ) * B₀⁻¹) lam₂) (lt_min (by positivity) hlam₂_pos) (min_le_left _ _)
    rcases le_total ((ℓ : ℝ) * B₀⁻¹) lam₂ with hle | hge
    · rw [min_eq_left hle] at hk
      have h1 : (ℓ : ℝ) * B₀⁻¹ * v ≤ Real.sqrt ((ℓ : ℝ) * Real.log (2 * (E.card : ℝ))) :=
        (le_div_iff₀ hv_pos).1 hle
      have hsq1 : ((ℓ : ℝ) * B₀⁻¹ * v) ^ 2 ≤ (ℓ : ℝ) * Real.log (2 * (E.card : ℝ)) :=
        (pow_le_pow_left₀ (by positivity) h1 2).trans_eq (Real.sq_sqrt (by positivity))
      have hv2_bound : ((ℓ : ℝ) * B₀⁻¹) * v ^ 2 / (ℓ : ℝ) ≤
          B₀ * Real.log (2 * (E.card : ℝ)) / (ℓ : ℝ) := by
        have hmul_l : v ^ 2 * (ℓ : ℝ) ≤ B₀ ^ 2 * Real.log (2 * (E.card : ℝ)) := by
          have hmul := mul_le_mul_of_nonneg_right hsq1 (sq_nonneg B₀)
          have hident : ((ℓ : ℝ) * B₀⁻¹ * v) ^ 2 * B₀ ^ 2 = (v ^ 2 * (ℓ : ℝ)) * (ℓ : ℝ) := by
            calc
              ((ℓ : ℝ) * B₀⁻¹ * v) ^ 2 * B₀ ^ 2
                = (v ^ 2 * (ℓ : ℝ)) * (ℓ : ℝ) * (B₀⁻¹ * B₀) ^ 2 := by ring
              _ = (v ^ 2 * (ℓ : ℝ)) * (ℓ : ℝ) := by rw [inv_mul_cancel₀ hB₀.ne']; ring
          exact le_of_mul_le_mul_right (by linarith) hℓ_pos
        calc
          ((ℓ : ℝ) * B₀⁻¹) * v ^ 2 / (ℓ : ℝ) = v ^ 2 * B₀⁻¹ := by field_simp [hℓ_ne]
          _ ≤ (B₀ ^ 2 * (Real.log (2 * (E.card : ℝ)) / (ℓ : ℝ))) * B₀⁻¹ := by
              gcongr; rw [mul_div_assoc', le_div_iff₀ hℓ_pos]; exact hmul_l
          _ = B₀ * Real.log (2 * (E.card : ℝ)) / (ℓ : ℝ) := by field_simp [hB₀.ne']
      have hfirst : Real.log (2 * (E.card : ℝ)) / ((ℓ : ℝ) * B₀⁻¹) =
          B₀ * Real.log (2 * (E.card : ℝ)) / (ℓ : ℝ) := by field_simp [hℓ_ne, hB₀.ne']
      rw [hfirst] at hk
      have hnonneg_first : 0 ≤ 2 * v * Real.sqrt (Real.log (2 * (E.card : ℝ)) / (ℓ : ℝ)) := by
        positivity
      have h2 : 2 * B₀ * Real.log (2 * (E.card : ℝ)) / (ℓ : ℝ) =
          B₀ * Real.log (2 * (E.card : ℝ)) / (ℓ : ℝ) +
            B₀ * Real.log (2 * (E.card : ℝ)) / (ℓ : ℝ) := by ring
      calc
        ∫ param, M param ∂(rffLaw ℓ ρ)
          ≤ B₀ * Real.log (2 * (E.card : ℝ)) / (ℓ : ℝ) + ((ℓ : ℝ) * B₀⁻¹) * v ^ 2 / (ℓ : ℝ) := hk
        _ ≤ B₀ * Real.log (2 * (E.card : ℝ)) / (ℓ : ℝ) +
              B₀ * Real.log (2 * (E.card : ℝ)) / (ℓ : ℝ) :=
            add_le_add le_rfl hv2_bound
        _ ≤ 2 * v * Real.sqrt (Real.log (2 * (E.card : ℝ)) / (ℓ : ℝ)) +
              2 * B₀ * Real.log (2 * (E.card : ℝ)) / (ℓ : ℝ) := by rw [h2]; linarith
    · rw [min_eq_right hge] at hk
      have hsq_s :=
        Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (ℓ : ℝ) * Real.log (2 * (E.card : ℝ)))
      have hsqrt_div : Real.sqrt ((ℓ : ℝ) * Real.log (2 * (E.card : ℝ))) / (ℓ : ℝ) =
          Real.sqrt (Real.log (2 * (E.card : ℝ)) / (ℓ : ℝ)) := by
        rw [Real.sqrt_mul hℓ_pos.le, Real.sqrt_div hlog_pos.le,
          div_eq_div_iff hℓ_ne (Real.sqrt_pos.2 hℓ_pos).ne']
        have hsq_l := Real.mul_self_sqrt hℓ_pos.le
        calc
          Real.sqrt (ℓ : ℝ) * Real.sqrt (Real.log (2 * (E.card : ℝ))) * Real.sqrt (ℓ : ℝ)
            = (Real.sqrt (ℓ : ℝ) * Real.sqrt (ℓ : ℝ)) *
                Real.sqrt (Real.log (2 * (E.card : ℝ))) := by ring
          _ = Real.sqrt (Real.log (2 * (E.card : ℝ))) * (ℓ : ℝ) := by rw [hsq_l]; ring
      have heq_two : Real.log (2 * (E.card : ℝ)) / lam₂ + lam₂ * v ^ 2 / (ℓ : ℝ) =
          2 * v * Real.sqrt (Real.log (2 * (E.card : ℝ)) / (ℓ : ℝ)) := by
        simp only [lam₂]
        have hs_ne : Real.sqrt ((ℓ : ℝ) * Real.log (2 * (E.card : ℝ))) ≠ 0 :=
          (Real.sqrt_pos.2 (by positivity)).ne'
        calc
          Real.log (2 * (E.card : ℝ)) / (Real.sqrt ((ℓ : ℝ) * Real.log (2 * (E.card : ℝ))) / v) +
            (Real.sqrt ((ℓ : ℝ) * Real.log (2 * (E.card : ℝ))) / v) * v ^ 2 / (ℓ : ℝ)
            = (Real.log (2 * (E.card : ℝ)) * v *
                  Real.sqrt ((ℓ : ℝ) * Real.log (2 * (E.card : ℝ)))) /
                (Real.sqrt ((ℓ : ℝ) * Real.log (2 * (E.card : ℝ))) *
                  Real.sqrt ((ℓ : ℝ) * Real.log (2 * (E.card : ℝ)))) +
              v * (Real.sqrt ((ℓ : ℝ) * Real.log (2 * (E.card : ℝ))) / (ℓ : ℝ)) := by
              field_simp [hv_pos.ne', hs_ne, hℓ_ne]
          _ = v * (Real.sqrt ((ℓ : ℝ) * Real.log (2 * (E.card : ℝ))) / (ℓ : ℝ)) +
              v * Real.sqrt (Real.log (2 * (E.card : ℝ)) / (ℓ : ℝ)) := by
              have hcancel : Real.log (2 * (E.card : ℝ)) * v *
                    Real.sqrt ((ℓ : ℝ) * Real.log (2 * (E.card : ℝ))) /
                    ((ℓ : ℝ) * Real.log (2 * (E.card : ℝ))) =
                  v * (Real.sqrt ((ℓ : ℝ) * Real.log (2 * (E.card : ℝ))) / (ℓ : ℝ)) := by
                field_simp [hlog_pos.ne', hℓ_ne]
              rw [hsq_s, hcancel, hsqrt_div]
          _ = 2 * v * Real.sqrt (Real.log (2 * (E.card : ℝ)) / (ℓ : ℝ)) := by rw [hsqrt_div]; ring
      have hnonneg_sec : 0 ≤ 2 * B₀ * Real.log (2 * (E.card : ℝ)) / (ℓ : ℝ) := by positivity
      linarith

end Papers.arxiv_2011_04026
