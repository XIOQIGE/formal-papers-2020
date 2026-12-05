module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangqin Zhang, Yisong Yang, "Yang–Mills
   monopoles in extremal Reissner–Nordström black hole metric", arXiv:2012.12452,
   https://arxiv.org/abs/2012.12452, DOI: https://doi.org/10.1063/5.0046290. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2012_12452.GaugeCurvature

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Curved-Spacetime Yang–Mills Action Density and Reduced Lagrangians

Curved-spacetime four-dimensional Yang–Mills action density `ℒ`, exterior and interior reduced 2D
Lagrangian densities, angular `(θ, φ)` reduction, wave equation predicates `IsExtWaveSol` and
`IsIntWaveSol`, and rectangular first-variation calculus lemmas under standard Lean axioms.

## Main declarations
`ymActionDensity4D`, `extReducedLag`, `intReducedLag`, `ymActionDensity4D_extMetric`,
`angular_integral_ymActionDensity4D_extMetric`, `ymActionDensity4D_intMetric`,
`angular_integral_ymActionDensity4D_intMetric`, `IsExtWaveSol`, `IsIntWaveSol`,
`reducedLag_variation_rect`, `bump_rect_exists_pos`, `reducedEL_eq_zero_of_firstVariation_eq_zero`.

## Source correspondence & errata
`black-hole-ym.tex` (`arXiv:2012.12452`): Section 2 lines 236–263
(`\label{x2.12}`, `\label{x2.21}`).
Source discrepancies: None.
-/
public section
namespace Papers.arxiv_2012_12452

open MeasureTheory Set Filter
open scoped BigOperators Matrix Topology Interval

section ActionAndWaveEquations

/-- Curved-spacetime four-dimensional Yang–Mills Lagrangian action density
`ℒ = (1 / 4) F^a_{μν} g^{μα} g^{νβ} F^a_{αβ} √|det g|`. -/
noncomputable def ymActionDensity4D
    (g gInv : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (F : Fin 3 → (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (y : Fin 4 → ℝ) : ℝ :=
  (1 / 4 : ℝ) * (∑ a : Fin 3, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
    F a y μ ν * gInv y μ α * gInv y ν β * F a y α β) * Real.sqrt |(g y).det|

theorem ymActionDensity4D_def
    (g gInv : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (F : Fin 3 → (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ) (y : Fin 4 → ℝ) :
    ymActionDensity4D g gInv F y =
      (1 / 4 : ℝ) * (∑ a : Fin 3, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        F a y μ ν * gInv y μ α * gInv y ν β * F a y α β) * Real.sqrt |(g y).det| := by rfl

/-- Reduced exterior 2D Yang–Mills Lagrangian density
`ℒ_W = -(C² / 2) W_τ² + (2 C²)⁻¹ W_x² + (4 C²)⁻¹ (1 - W²)²`. -/
noncomputable def extReducedLag (u : ℝ → ℝ → ℝ) (τ x : ℝ) : ℝ :=
  -(extC x ^ 2 / 2) * deriv (fun s ↦ u s x) τ ^ 2 +
    (2 * extC x ^ 2)⁻¹ * deriv (u τ) x ^ 2 +
    (4 * extC x ^ 2)⁻¹ * (1 - u τ x ^ 2) ^ 2

theorem extReducedLag_def (u : ℝ → ℝ → ℝ) (τ x : ℝ) :
    extReducedLag u τ x =
      -(extC x ^ 2 / 2) * deriv (fun s ↦ u s x) τ ^ 2 +
        (2 * extC x ^ 2)⁻¹ * deriv (u τ) x ^ 2 +
        (4 * extC x ^ 2)⁻¹ * (1 - u τ x ^ 2) ^ 2 := by rfl

/-- Reduced interior 2D Yang–Mills Lagrangian density
`ℒ_W = -(S² / 2) W_τ² + (2 S²)⁻¹ W_x² + (4 S²)⁻¹ (1 - W²)²`. -/
noncomputable def intReducedLag (u : ℝ → ℝ → ℝ) (τ x : ℝ) : ℝ :=
  -(intS x ^ 2 / 2) * deriv (fun s ↦ u s x) τ ^ 2 +
    (2 * intS x ^ 2)⁻¹ * deriv (u τ) x ^ 2 +
    (4 * intS x ^ 2)⁻¹ * (1 - u τ x ^ 2) ^ 2

theorem intReducedLag_def (u : ℝ → ℝ → ℝ) (τ x : ℝ) :
    intReducedLag u τ x =
      -(intS x ^ 2 / 2) * deriv (fun s ↦ u s x) τ ^ 2 +
        (2 * intS x ^ 2)⁻¹ * deriv (u τ) x ^ 2 +
        (4 * intS x ^ 2)⁻¹ * (1 - u τ x ^ 2) ^ 2 := by rfl

theorem diag4_curvature_contract {F : Fin 3 → Fin 4 → Fin 4 → ℝ}
    (hanti : ∀ a μ ν, F a ν μ = -F a μ ν) (hself : ∀ a μ, F a μ μ = 0)
    {d0 d1 d2 d3 : ℝ} :
    let gInv : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![d0, d1, d2, d3]
    (∑ a : Fin 3, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
        F a μ ν * gInv μ α * gInv ν β * F a α β) =
      2 * ∑ a : Fin 3,
        (d0 * d1 * F a 0 1 ^ 2 + d0 * d2 * F a 0 2 ^ 2 + d0 * d3 * F a 0 3 ^ 2 +
          d1 * d2 * F a 1 2 ^ 2 + d1 * d3 * F a 1 3 ^ 2 + d2 * d3 * F a 2 3 ^ 2) := by
  intro gInv
  let d : Fin 4 → ℝ := ![d0, d1, d2, d3]
  have hd : d 0 = d0 ∧ d 1 = d1 ∧ d 2 = d2 ∧ d 3 = d3 := ⟨rfl, rfl, rfl, rfl⟩
  have hterm : ∀ a : Fin 3, ∀ μ ν : Fin 4,
      (∑ α : Fin 4, ∑ β : Fin 4, F a μ ν * gInv μ α * gInv ν β * F a α β) =
        F a μ ν ^ 2 * (d μ * d ν) := fun a μ ν ↦ by
    have hg : ∀ i j : Fin 4, gInv i j = if i = j then d i else 0 := Matrix.diagonal_apply d
    simp [hg, Finset.sum_ite_eq, Finset.mem_univ]; ring
  simp_rw [hterm, Fin.sum_univ_four]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2, hself a 0, hself a 1, hself a 2, hself a 3,
    hanti a 0 1, hanti a 0 2, hanti a 0 3, hanti a 1 2, hanti a 1 3, hanti a 2 3]
  ring

private theorem diag4_sqrt_abs_det {ω w s : ℝ} (hω : 0 < ω) (hs : 0 < s) :
    Real.sqrt |(Matrix.diagonal ![-ω, ω * w ^ 4, ω * w ^ 4, ω * w ^ 4 * s ^ 2]).det| =
      ω ^ 2 * |w| ^ 6 * s := by
  have hdet0 : (Matrix.diagonal ![-ω, ω * w ^ 4, ω * w ^ 4, ω * w ^ 4 * s ^ 2]).det =
      -(ω ^ 4 * w ^ 12 * s ^ 2) := by
    rw [Matrix.det_diagonal]; simp [Fin.prod_univ_four]; ring
  have hnn : 0 ≤ ω ^ 2 * |w| ^ 6 * s := by positivity
  rw [hdet0, abs_neg, abs_of_nonneg (by positivity),
    show ω ^ 4 * w ^ 12 * s ^ 2 = (ω ^ 2 * |w| ^ 6 * s) ^ 2 by
      rw [mul_pow, mul_pow, show (|w| ^ 6) ^ 2 = (|w| ^ 2) ^ 6 by ring, sq_abs]; ring,
    Real.sqrt_sq hnn]

private theorem diag4_monopole_action_identity
    {u : ℝ → ℝ → ℝ} {y : Fin 4 → ℝ}
    (hu0 : DifferentiableAt ℝ (fun s ↦ u s (y 1)) (y 0))
    (hu1 : DifferentiableAt ℝ (u (y 0)) (y 1))
    {ω w : ℝ} (hω : 0 < ω) (hw : w ≠ 0) (hs : 0 < Real.sin (y 2)) :
    let g := Matrix.diagonal ![-ω, ω * w ^ 4, ω * w ^ 4, ω * w ^ 4 * Real.sin (y 2) ^ 2]
    let gInv := Matrix.diagonal ![-(ω⁻¹), (ω * w ^ 4)⁻¹, (ω * w ^ 4)⁻¹,
      (ω * w ^ 4 * Real.sin (y 2) ^ 2)⁻¹]
    ymActionDensity4D (fun _ ↦ g) (fun _ ↦ gInv) (ymCurvatureComp (ymGaugeConn u)) y =
      (-(w ^ 2 / 4) * deriv (fun s ↦ u s (y 1)) (y 0) ^ 2 +
        (4 * w ^ 2)⁻¹ * deriv (u (y 0)) (y 1) ^ 2 +
        (8 * w ^ 2)⁻¹ * (1 - u (y 0) (y 1) ^ 2) ^ 2) * Real.sin (y 2) := by
  intro g gInv
  rw [ymActionDensity4D_def, diag4_sqrt_abs_det hω hs,
    diag4_curvature_contract (fun a μ ν ↦ ymCurvatureComp_swap _ a y μ ν)
      (fun a μ ↦ ymCurvatureComp_self _ a y μ), Fin.sum_univ_three]
  have hcomp := (ymCurvatureComp_ymGaugeConn hu0 hu1).1
  simp only [hcomp, monopoleCurvatureFormula_def]
  have hw2 : |w| ^ 6 = w ^ 6 := by
    rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, sq_abs, ← pow_mul]
  rw [hw2]
  have hω0 := hω.ne'; have hs0 := hs.ne'
  field_simp [hω0, hw, hs0]
  ring

/-- Closed-form exterior 4D Yang–Mills action density `ℒ` under `extMetric M`. -/
theorem ymActionDensity4D_extMetric {M : ℝ} (hM : 0 < M) {u : ℝ → ℝ → ℝ} {y : Fin 4 → ℝ}
    (hu0 : DifferentiableAt ℝ (fun s ↦ u s (y 1)) (y 0))
    (hu1 : DifferentiableAt ℝ (u (y 0)) (y 1))
    (hθ : y 2 ∈ Set.Ioo 0 Real.pi) :
    ymActionDensity4D (extMetric M) (extInvMetric M) (ymCurvatureComp (ymGaugeConn u)) y =
      (-(extC (y 1) ^ 2 / 4) * deriv (fun s ↦ u s (y 1)) (y 0) ^ 2 +
        (4 * extC (y 1) ^ 2)⁻¹ * deriv (u (y 0)) (y 1) ^ 2 +
        (8 * extC (y 1) ^ 2)⁻¹ * (1 - u (y 0) (y 1) ^ 2) ^ 2) * Real.sin (y 2) := by
  have h0 := diag4_monopole_action_identity hu0 hu1
    (extOmega_pos hM.ne' (y 1)) (extC_pos (y 1)).ne' (Real.sin_pos_of_mem_Ioo hθ)
  simpa [ymActionDensity4D_def, extMetric_def, extInvMetric_def] using h0

/-- Closed-form interior 4D Yang–Mills action density `ℒ` under `intMetric M`. -/
theorem ymActionDensity4D_intMetric {M : ℝ} (hM : 0 < M) {u : ℝ → ℝ → ℝ} {y : Fin 4 → ℝ}
    (hu0 : DifferentiableAt ℝ (fun s ↦ u s (y 1)) (y 0))
    (hu1 : DifferentiableAt ℝ (u (y 0)) (y 1))
    (hx : y 1 < 0) (hθ : y 2 ∈ Set.Ioo 0 Real.pi) :
    ymActionDensity4D (intMetric M) (intInvMetric M) (ymCurvatureComp (ymGaugeConn u)) y =
      (-(intS (y 1) ^ 2 / 4) * deriv (fun s ↦ u s (y 1)) (y 0) ^ 2 +
        (4 * intS (y 1) ^ 2)⁻¹ * deriv (u (y 0)) (y 1) ^ 2 +
        (8 * intS (y 1) ^ 2)⁻¹ * (1 - u (y 0) (y 1) ^ 2) ^ 2) * Real.sin (y 2) := by
  have h0 := diag4_monopole_action_identity hu0 hu1
    (intOmega_pos hM.ne' hx.ne) (intS_ne_zero hx.ne) (Real.sin_pos_of_mem_Ioo hθ)
  simpa [ymActionDensity4D_def, intMetric_def, intInvMetric_def] using h0

theorem intervalIntegral_eq_sin_of_Ioo
    {F : ℝ → ℝ → ℝ} {K : ℝ}
    (hF : ∀ φ : ℝ, ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi, F φ θ = (K / 2) * Real.sin θ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..Real.pi, F φ θ = 2 * Real.pi * K := by
  have hθ_int : ∀ φ : ℝ, ∫ θ in (0 : ℝ)..Real.pi, F φ θ = K := fun φ ↦ by
    have hcongr : ∫ θ in (0 : ℝ)..Real.pi, F φ θ =
        ∫ θ in (0 : ℝ)..Real.pi, (K / 2) * Real.sin θ := by
      rw [intervalIntegral.integral_of_le Real.pi_pos.le,
        intervalIntegral.integral_of_le Real.pi_pos.le,
        MeasureTheory.Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (hF φ)
    rw [hcongr, intervalIntegral.integral_const_mul, integral_sin, Real.cos_zero, Real.cos_pi]
    ring
  simp_rw [hθ_int]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]

/-- Angular `(θ, φ)` integral of the exterior 4D action density reduces to
`2π ℒ_W(τ, x)`. -/
theorem angular_integral_ymActionDensity4D_extMetric {M : ℝ} (hM : 0 < M) {u : ℝ → ℝ → ℝ}
    {τ x : ℝ} (hu0 : DifferentiableAt ℝ (fun s ↦ u s x) τ) (hu1 : DifferentiableAt ℝ (u τ) x) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..Real.pi,
        ymActionDensity4D (extMetric M) (extInvMetric M) (ymCurvatureComp (ymGaugeConn u))
          ![τ, x, θ, φ] =
      2 * Real.pi * extReducedLag u τ x := by
  refine intervalIntegral_eq_sin_of_Ioo fun φ θ hθ ↦ ?_
  have hpt := ymActionDensity4D_extMetric hM (u := u) (y := ![τ, x, θ, φ])
    hu0 hu1 hθ
  change ymActionDensity4D (extMetric M) (extInvMetric M) (ymCurvatureComp (ymGaugeConn u))
      ![τ, x, θ, φ] = _ at hpt
  rw [hpt, extReducedLag_def]
  have h0 : (![τ, x, θ, φ] : Fin 4 → ℝ) 0 = τ := rfl
  have h1 : (![τ, x, θ, φ] : Fin 4 → ℝ) 1 = x := rfl
  have h2 : (![τ, x, θ, φ] : Fin 4 → ℝ) 2 = θ := rfl
  rw [h0, h1, h2]; ring

/-- Angular `(θ, φ)` integral of the interior 4D action density reduces to
`2π ℒ_W(τ, x)`. -/
theorem angular_integral_ymActionDensity4D_intMetric {M : ℝ} (hM : 0 < M) {u : ℝ → ℝ → ℝ}
    {τ x : ℝ} (hu0 : DifferentiableAt ℝ (fun s ↦ u s x) τ) (hu1 : DifferentiableAt ℝ (u τ) x)
    (hx : x < 0) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..Real.pi,
        ymActionDensity4D (intMetric M) (intInvMetric M) (ymCurvatureComp (ymGaugeConn u))
          ![τ, x, θ, φ] =
      2 * Real.pi * intReducedLag u τ x := by
  refine intervalIntegral_eq_sin_of_Ioo fun φ θ hθ ↦ ?_
  have hpt := ymActionDensity4D_intMetric hM (u := u) (y := ![τ, x, θ, φ])
    hu0 hu1 hx hθ
  change ymActionDensity4D (intMetric M) (intInvMetric M) (ymCurvatureComp (ymGaugeConn u))
      ![τ, x, θ, φ] = _ at hpt
  rw [hpt, intReducedLag_def]
  have h0 : (![τ, x, θ, φ] : Fin 4 → ℝ) 0 = τ := rfl
  have h1 : (![τ, x, θ, φ] : Fin 4 → ℝ) 1 = x := rfl
  have h2 : (![τ, x, θ, φ] : Fin 4 → ℝ) 2 = θ := rfl
  rw [h0, h1, h2]; ring

/-- Exterior curved-spacetime Yang–Mills wave equation
`W_{ττ} = C⁻² (C⁻² W_x)_x + C⁻⁴ W (1 - W²)` on `ℝ × ℝ`. -/
def IsExtWaveSol (u : ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 (Function.uncurry u) ∧
    ∀ τ x : ℝ,
      deriv (deriv (fun s ↦ u s x)) τ =
        (extC x ^ 2)⁻¹ * deriv (fun z ↦ (extC z ^ 2)⁻¹ * deriv (u τ) z) x +
          (extC x ^ 4)⁻¹ * u τ x * (1 - u τ x ^ 2)

theorem isExtWaveSol_def (u : ℝ → ℝ → ℝ) :
    IsExtWaveSol u = (ContDiff ℝ 2 (Function.uncurry u) ∧
      ∀ τ x : ℝ,
        deriv (deriv (fun s ↦ u s x)) τ =
          (extC x ^ 2)⁻¹ * deriv (fun z ↦ (extC z ^ 2)⁻¹ * deriv (u τ) z) x +
            (extC x ^ 4)⁻¹ * u τ x * (1 - u τ x ^ 2)) := by rfl

@[simp, grind =] theorem isExtWaveSol_iff {u : ℝ → ℝ → ℝ} :
    IsExtWaveSol u ↔ ContDiff ℝ 2 (Function.uncurry u) ∧
      ∀ τ x : ℝ,
        deriv (deriv (fun s ↦ u s x)) τ =
          (extC x ^ 2)⁻¹ * deriv (fun z ↦ (extC z ^ 2)⁻¹ * deriv (u τ) z) x +
            (extC x ^ 4)⁻¹ * u τ x * (1 - u τ x ^ 2) := by rfl

/-- Interior curved-spacetime Yang–Mills wave equation
`W_{ττ} = S⁻² (S⁻² W_x)_x + S⁻⁴ (1 - W²) W` on `ℝ × (-∞, 0)`. -/
def IsIntWaveSol (u : ℝ → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 (Function.uncurry u) (Set.univ ×ˢ Set.Iio 0) ∧
    ∀ τ : ℝ, ∀ x < (0 : ℝ),
      deriv (deriv (fun s ↦ u s x)) τ =
        (intS x ^ 2)⁻¹ * deriv (fun z ↦ (intS z ^ 2)⁻¹ * deriv (u τ) z) x +
          (intS x ^ 4)⁻¹ * (1 - u τ x ^ 2) * u τ x

theorem isIntWaveSol_def (u : ℝ → ℝ → ℝ) :
    IsIntWaveSol u = (ContDiffOn ℝ 2 (Function.uncurry u) (Set.univ ×ˢ Set.Iio 0) ∧
      ∀ τ : ℝ, ∀ x < (0 : ℝ),
        deriv (deriv (fun s ↦ u s x)) τ =
          (intS x ^ 2)⁻¹ * deriv (fun z ↦ (intS z ^ 2)⁻¹ * deriv (u τ) z) x +
            (intS x ^ 4)⁻¹ * (1 - u τ x ^ 2) * u τ x) := by rfl

@[simp, grind =] theorem isIntWaveSol_iff {u : ℝ → ℝ → ℝ} :
    IsIntWaveSol u ↔ ContDiffOn ℝ 2 (Function.uncurry u) (Set.univ ×ˢ Set.Iio 0) ∧
      ∀ τ : ℝ, ∀ x < (0 : ℝ),
        deriv (deriv (fun s ↦ u s x)) τ =
          (intS x ^ 2)⁻¹ * deriv (fun z ↦ (intS z ^ 2)⁻¹ * deriv (u τ) z) x +
            (intS x ^ 4)⁻¹ * (1 - u τ x ^ 2) * u τ x := by rfl

private theorem fderivWithin_slice_eq {u : ℝ → ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S)
    {p : ℝ × ℝ} (hp : p ∈ Set.univ ×ˢ S)
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Set.univ ×ˢ S)) :
    HasDerivAt (fun s ↦ u s p.2) (fderiv ℝ (Function.uncurry u) p (1, 0)) p.1 ∧
      HasDerivAt (u p.1) (fderiv ℝ (Function.uncurry u) p (0, 1)) p.2 := by
  have hd : HasFDerivAt (Function.uncurry u) (fderiv ℝ (Function.uncurry u) p) p :=
    ((hu.differentiableOn (by norm_num) p hp).differentiableAt
      ((isOpen_univ.prod hS).mem_nhds hp)).hasFDerivAt
  have hp1 : HasDerivAt (fun s : ℝ ↦ (s, p.2)) (1, 0) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have hp2 : HasDerivAt (fun x : ℝ ↦ (p.1, x)) (0, 1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  exact ⟨hd.comp_hasDerivAt (l := Function.uncurry u) p.1 hp1,
    hd.comp_hasDerivAt (l := Function.uncurry u) p.2 hp2⟩

private theorem contDiffOn_fderiv_dir {u : ℝ → ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S)
    (v : ℝ × ℝ) (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Set.univ ×ˢ S)) :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry u) p v) (Set.univ ×ˢ S) :=
  (hu.fderiv_of_isOpen (isOpen_univ.prod hS) (by norm_num)).clm_apply contDiffOn_const

private theorem contDiffOn_deriv_slice_tau {u : ℝ → ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S)
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Set.univ ×ˢ S)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (u p.1) p.2) (Set.univ ×ˢ S) :=
  (contDiffOn_fderiv_dir hS (0, 1) hu).continuousOn.congr fun _ hp ↦
    (fderivWithin_slice_eq hS hp hu).2.deriv

private theorem contDiffOn_deriv_slice_x {u : ℝ → ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S)
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Set.univ ×ˢ S)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun s ↦ u s p.2) p.1) (Set.univ ×ˢ S) :=
  (contDiffOn_fderiv_dir hS (1, 0) hu).continuousOn.congr fun _ hp ↦
    (fderivWithin_slice_eq hS hp hu).1.deriv

private theorem contDiffOn_deriv2_slice_x {u : ℝ → ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S)
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Set.univ ×ˢ S)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (fun s ↦ u s p.2)) p.1) (Set.univ ×ˢ S) := by
  have hclm := contDiffOn_fderiv_dir hS (1, 0) hu
  have hcont_f : ContinuousOn (fun p : ℝ × ℝ ↦
      fderiv ℝ (fun q : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry u) q (1, 0)) p (1, 0))
      (Set.univ ×ˢ S) :=
    (hclm.continuousOn_fderiv_of_isOpen (isOpen_univ.prod hS) le_rfl).clm_apply continuousOn_const
  refine hcont_f.congr fun p hp ↦ ?_
  have hev : (fun t : ℝ ↦ deriv (fun s ↦ u s p.2) t) =
      (fun t : ℝ ↦ fderiv ℝ (Function.uncurry u) (t, p.2) (1, 0)) := by
    ext t
    exact (fderivWithin_slice_eq hS (p := (t, p.2)) ⟨Set.mem_univ t, hp.2⟩ hu).1.deriv
  rw [show deriv (deriv fun s ↦ u s p.2) p.1 =
      deriv (fun t ↦ fderiv ℝ (Function.uncurry u) (t, p.2) (1, 0)) p.1 from
    congrArg (fun g : ℝ → ℝ ↦ deriv g p.1) hev]
  have hd_q := (hclm.differentiableOn (by norm_num) p hp).differentiableAt
    ((isOpen_univ.prod hS).mem_nhds hp)
  have hp1 : HasDerivAt (fun t : ℝ ↦ (t, p.2)) (1, 0) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact (hd_q.hasFDerivAt.comp_hasDerivAt p.1 hp1).deriv

private theorem contDiffOn_deriv2_slice_tau {u : ℝ → ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S)
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Set.univ ×ˢ S)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (u p.1)) p.2) (Set.univ ×ˢ S) := by
  have hclm := contDiffOn_fderiv_dir hS (0, 1) hu
  have hcont_f : ContinuousOn (fun p : ℝ × ℝ ↦
      fderiv ℝ (fun q : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry u) q (0, 1)) p (0, 1))
      (Set.univ ×ˢ S) :=
    (hclm.continuousOn_fderiv_of_isOpen (isOpen_univ.prod hS) le_rfl).clm_apply continuousOn_const
  refine hcont_f.congr fun p hp ↦ ?_
  have hev : (fun x : ℝ ↦ deriv (u p.1) x) =ᶠ[𝓝 p.2]
      (fun x : ℝ ↦ fderiv ℝ (Function.uncurry u) (p.1, x) (0, 1)) := by
    filter_upwards [hS.mem_nhds hp.2] with x hx
    exact (fderivWithin_slice_eq hS (p := (p.1, x)) ⟨Set.mem_univ p.1, hx⟩ hu).2.deriv
  rw [hev.deriv_eq]
  have hd_q := (hclm.differentiableOn (by norm_num) p hp).differentiableAt
    ((isOpen_univ.prod hS).mem_nhds hp)
  have hp2 : HasDerivAt (fun x : ℝ ↦ (p.1, x)) (0, 1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  exact (hd_q.hasFDerivAt.comp_hasDerivAt p.2 hp2).deriv

private theorem hasDerivAt_inv_w_sq_mul_deriv {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w)
    {u : ℝ → ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S)
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Set.univ ×ˢ S))
    {τ x : ℝ} (hx : x ∈ S) (hwx : w x ≠ 0) :
    HasDerivAt (fun z ↦ (w z ^ 2)⁻¹ * deriv (u τ) z)
      (deriv (fun z ↦ (w z ^ 2)⁻¹ * deriv (u τ) z) x) x := by
  have hdx : DifferentiableAt ℝ (deriv (u τ)) x := by
    have hclm := contDiffOn_fderiv_dir hS (0, 1) hu
    have hd_q := (hclm.differentiableOn (by norm_num) (τ, x) ⟨Set.mem_univ τ, hx⟩).differentiableAt
      ((isOpen_univ.prod hS).mem_nhds ⟨Set.mem_univ τ, hx⟩)
    have hp2 : DifferentiableAt ℝ (fun z : ℝ ↦ (τ, z)) x :=
      (differentiableAt_const τ).prodMk differentiableAt_id
    refine (hd_q.comp x hp2).congr_of_eventuallyEq ?_
    filter_upwards [hS.mem_nhds hx] with z hz
    exact (fderivWithin_slice_eq hS (p := (τ, z)) ⟨Set.mem_univ τ, hz⟩ hu).2.deriv
  have hw2 : DifferentiableAt ℝ (fun z ↦ (w z ^ 2)⁻¹) x :=
    ((hw.differentiable (by norm_num) x).pow 2).inv (pow_ne_zero 2 hwx)
  exact (hw2.mul hdx).hasDerivAt

private theorem continuousOn_deriv_inv_w_sq_mul_deriv {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w)
    {u : ℝ → ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S) (hw_ne : ∀ x ∈ S, w x ≠ 0)
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Set.univ ×ˢ S)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun z ↦ (w z ^ 2)⁻¹ * deriv (u p.1) z) p.2)
      (Set.univ ×ˢ S) := by
  have hw_inv : ContDiffOn ℝ 1 (fun z ↦ (w z ^ 2)⁻¹) S :=
    ((hw.contDiffOn.pow 2).inv fun z hz ↦ pow_ne_zero 2 (hw_ne z hz)).of_le (by norm_num)
  have hdw_c : ContinuousOn (fun z ↦ deriv (fun y ↦ (w y ^ 2)⁻¹) z) S := by
    refine ((hw_inv.continuousOn_fderiv_of_isOpen hS le_rfl).clm_apply
      (continuousOn_const (c := (1 : ℝ)))).congr fun z hz ↦ ?_
    have hdz := (hw_inv.differentiableOn (by norm_num) z hz).differentiableAt (hS.mem_nhds hz)
    have h1 : fderiv ℝ (fun y ↦ (w y ^ 2)⁻¹) z (1 : ℝ) = deriv (fun y ↦ (w y ^ 2)⁻¹) z := by
      rw [hdz.hasDerivAt.hasFDerivAt.fderiv]; simp
    exact h1
  have hwinv_c : ContinuousOn (fun z ↦ (w z ^ 2)⁻¹) S :=
    (hw.continuous.pow 2).continuousOn.inv₀ fun z hz ↦ pow_ne_zero 2 (hw_ne z hz)
  have hprod : ContinuousOn (fun p : ℝ × ℝ ↦
      deriv (fun y ↦ (w y ^ 2)⁻¹) p.2 * deriv (u p.1) p.2 +
        (w p.2 ^ 2)⁻¹ * deriv (deriv (u p.1)) p.2) (Set.univ ×ˢ S) :=
    ((hdw_c.comp (continuousOn_snd (s := (Set.univ : Set ℝ) ×ˢ S))
      fun _ hp ↦ hp.2).mul (contDiffOn_deriv_slice_tau hS hu)).add
      ((hwinv_c.comp (continuousOn_snd (s := (Set.univ : Set ℝ) ×ˢ S))
        fun _ hp ↦ hp.2).mul (contDiffOn_deriv2_slice_tau hS hu))
  refine hprod.congr fun p hp ↦ ?_
  have hw2 : DifferentiableAt ℝ (fun y ↦ (w y ^ 2)⁻¹) p.2 :=
    ((hw.differentiable (by norm_num) p.2).pow 2).inv (pow_ne_zero 2 (hw_ne p.2 hp.2))
  have hdx : DifferentiableAt ℝ (deriv (u p.1)) p.2 := by
    have hclm := contDiffOn_fderiv_dir hS (0, 1) hu
    have hd_q := (hclm.differentiableOn (by norm_num) p hp).differentiableAt
      ((isOpen_univ.prod hS).mem_nhds hp)
    have hp2 : DifferentiableAt ℝ (fun z : ℝ ↦ (p.1, z)) p.2 :=
      (differentiableAt_const p.1).prodMk differentiableAt_id
    refine (hd_q.comp p.2 hp2).congr_of_eventuallyEq ?_
    filter_upwards [hS.mem_nhds hp.2] with z hz
    exact (fderivWithin_slice_eq hS (p := (p.1, z)) ⟨Set.mem_univ p.1, hz⟩ hu).2.deriv
  exact (hw2.hasDerivAt.mul hdx.hasDerivAt).deriv

private theorem continuousOn_reducedELResidual {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w)
    {u : ℝ → ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S) (hw_ne : ∀ x ∈ S, w x ≠ 0)
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Set.univ ×ˢ S)) :
    ContinuousOn (fun p : ℝ × ℝ ↦
      w p.2 ^ 2 * deriv (deriv (fun s ↦ u s p.2)) p.1 -
        deriv (fun z ↦ (w z ^ 2)⁻¹ * deriv (u p.1) z) p.2 -
        (w p.2 ^ 2)⁻¹ * u p.1 p.2 * (1 - u p.1 p.2 ^ 2)) (Set.univ ×ˢ S) := by
  have hw2 : ContinuousOn (fun p : ℝ × ℝ ↦ w p.2 ^ 2) (Set.univ ×ˢ S) :=
    ((hw.continuous.pow 2).comp continuous_snd).continuousOn
  have hw2inv : ContinuousOn (fun p : ℝ × ℝ ↦ (w p.2 ^ 2)⁻¹) (Set.univ ×ˢ S) :=
    hw2.inv₀ fun p hp ↦ pow_ne_zero 2 (hw_ne p.2 hp.2)
  exact ((hw2.mul (contDiffOn_deriv2_slice_x hS hu)).sub
    (continuousOn_deriv_inv_w_sq_mul_deriv hw hS hw_ne hu)).sub
    ((hw2inv.mul hu.continuousOn).mul (continuousOn_const.sub (hu.continuousOn.pow 2)))

private theorem reducedLag_parametric_hasDerivAt
    (G G' : ℝ → ℝ × ℝ → ℝ) {S : Set ℝ} {τ₁ τ₂ x₁ x₂ : ℝ}
    (hxS : Set.Icc x₁ x₂ ⊆ S) (hx12 : x₁ < x₂)
    (hG_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ G q.1 q.2) (Set.univ ×ˢ (Set.univ ×ˢ S)))
    (hG'_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ G' q.1 q.2) (Set.univ ×ˢ (Set.univ ×ˢ S)))
    (hG_deriv : ∀ ε : ℝ, ∀ p ∈ Set.univ ×ˢ S, HasDerivAt (fun e : ℝ ↦ G e p) (G' ε p) ε) :
    HasDerivAt
      (fun ε : ℝ ↦ ∫ τ in τ₁..τ₂, ∫ x in x₁..x₂, G ε (τ, x))
      (∫ τ in τ₁..τ₂, ∫ x in x₁..x₂, G' 0 (τ, x)) 0 := by
  have hbox_sub : ∀ {τ}, τ ∈ [[τ₁, τ₂]] → ∀ {x}, x ∈ [[x₁, x₂]] → (τ, x) ∈ Set.univ ×ˢ S := by
    intro τ _ x hx; rw [Set.uIcc_of_le hx12.le] at hx; exact ⟨Set.mem_univ τ, hxS hx⟩
  have hinner_diff : ∀ ε : ℝ, ∀ τ ∈ [[τ₁, τ₂]],
      HasDerivAt (fun x0 ↦ ∫ x in x₁..x₂, G x0 (τ, x)) (∫ x in x₁..x₂, G' ε (τ, x)) ε := by
    intro ε τ hτ
    have hF1 : ContinuousOn (Function.uncurry fun e x ↦ G e (τ, x)) (Set.univ ×ˢ [[x₁, x₂]]) :=
      hG_cont.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)).continuousOn
        fun p hp ↦ ⟨Set.mem_univ _, hbox_sub hτ hp.2⟩
    have hF2 : ∀ x ∈ [[x₁, x₂]], DifferentiableOn ℝ (fun e ↦ G e (τ, x)) Set.univ :=
      fun x hx e _ ↦ (hG_deriv e (τ, x) (hbox_sub hτ hx)).differentiableAt.differentiableWithinAt
    have hF3 : ContinuousOn (fun p : ℝ × ℝ ↦ fderiv ℝ (fun e ↦ G e (τ, p.2)) p.1)
        (Set.univ ×ˢ [[x₁, x₂]]) := by
      have hfd_c : ContinuousOn (fun p : ℝ × ℝ ↦
          G' p.1 (τ, p.2) • (1 : ℝ →L[ℝ] ℝ)) (Set.univ ×ˢ [[x₁, x₂]]) :=
        (hG'_cont.comp
          (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)).continuousOn
          (fun p (hp : p ∈ Set.univ ×ˢ [[x₁, x₂]]) ↦
            ⟨Set.mem_univ _, hbox_sub hτ hp.2⟩)).smul continuousOn_const
      refine hfd_c.congr fun p hp ↦ ?_
      rw [(hG_deriv p.1 (τ, p.2) (hbox_sub hτ hp.2)).hasFDerivAt.fderiv]
      ext; simp
    have hfd := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
      (μ := (volume : Measure ℝ)) (x₀ := ε) (u := Set.univ) Filter.univ_mem hF1 hF2 hF3
    refine (hfd.hasDerivAt).congr_deriv ?_
    have hi : IntervalIntegrable (fun x ↦ fderiv ℝ (fun e ↦ G e (τ, x)) ε) volume x₁ x₂ := by
      have hfd_eq : ContinuousOn (fun x ↦ G' ε (τ, x) • (1 : ℝ →L[ℝ] ℝ)) [[x₁, x₂]] :=
        (hG'_cont.comp
          (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
          fun x hx ↦ ⟨Set.mem_univ _, hbox_sub hτ hx⟩).smul continuousOn_const
      refine ContinuousOn.intervalIntegrable (hfd_eq.congr fun x hx ↦ ?_)
      rw [(hG_deriv ε (τ, x) (hbox_sub hτ hx)).hasFDerivAt.fderiv]
      ext; simp
    rw [ContinuousLinearMap.intervalIntegral_apply hi (1 : ℝ)]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [(hG_deriv ε (τ, x) (hbox_sub hτ hx)).hasFDerivAt.fderiv]
    simp
  let H : ℝ → ℝ → ℝ := fun ε τ ↦ ∫ x in x₁..x₂, G ε (τ, x)
  let H' : ℝ → ℝ → ℝ := fun ε τ ↦ ∫ x in x₁..x₂, G' ε (τ, x)
  have hF1 : ContinuousOn H.uncurry (Set.univ ×ˢ [[τ₁, τ₂]]) := by
    let J : (ℝ × ℝ) → ℝ → ℝ := fun p x ↦ G p.1 (p.2, Set.projIcc x₁ x₂ hx12.le x)
    have hJ_cont : Continuous J.uncurry := by
      have himg : ∀ q : (ℝ × ℝ) × ℝ,
          (q.1.1, (q.1.2, (Set.projIcc x₁ x₂ hx12.le q.2 : ℝ))) ∈ Set.univ ×ˢ (Set.univ ×ˢ S) :=
        fun q ↦ ⟨Set.mem_univ _, Set.mem_univ _, hxS (Set.projIcc x₁ x₂ hx12.le q.2).2⟩
      have hcomp : Continuous (fun q : (ℝ × ℝ) × ℝ ↦
          (q.1.1, (q.1.2, (Set.projIcc x₁ x₂ hx12.le q.2 : ℝ)))) :=
        (continuous_fst.fst).prodMk ((continuous_fst.snd).prodMk
          (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd)))
      exact hG_cont.comp_continuous hcomp himg
    have hpara : Continuous (fun p : ℝ × ℝ ↦ ∫ x in x₁..x₂, J p x) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hJ_cont x₁ x₂
    refine (hpara.continuousOn).congr fun p _ ↦ ?_
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hx12.le] at hx
    dsimp [H, Function.uncurry, J]
    rw [Set.projIcc_of_mem hx12.le hx]
  have hF2 : ∀ τ ∈ [[τ₁, τ₂]], DifferentiableOn ℝ (fun e ↦ H e τ) Set.univ :=
    fun τ hτ e _ ↦ (hinner_diff e τ hτ).differentiableAt.differentiableWithinAt
  have hF3 : ContinuousOn (fun p : ℝ × ℝ ↦ fderiv ℝ (fun e ↦ H e p.2) p.1)
      (Set.univ ×ˢ [[τ₁, τ₂]]) := by
    let J' : (ℝ × ℝ) → ℝ → ℝ := fun p x ↦ G' p.1 (p.2, Set.projIcc x₁ x₂ hx12.le x)
    have hJ'_cont : Continuous J'.uncurry := by
      have himg : ∀ q : (ℝ × ℝ) × ℝ,
          (q.1.1, (q.1.2, (Set.projIcc x₁ x₂ hx12.le q.2 : ℝ))) ∈ Set.univ ×ˢ (Set.univ ×ˢ S) :=
        fun q ↦ ⟨Set.mem_univ _, Set.mem_univ _, hxS (Set.projIcc x₁ x₂ hx12.le q.2).2⟩
      have hcomp : Continuous (fun q : (ℝ × ℝ) × ℝ ↦
          (q.1.1, (q.1.2, (Set.projIcc x₁ x₂ hx12.le q.2 : ℝ)))) :=
        (continuous_fst.fst).prodMk ((continuous_fst.snd).prodMk
          (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd)))
      exact hG'_cont.comp_continuous hcomp himg
    have hpara' : Continuous (fun p : ℝ × ℝ ↦ ∫ x in x₁..x₂, J' p x) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hJ'_cont x₁ x₂
    have hH'_c : ContinuousOn H'.uncurry (Set.univ ×ˢ [[τ₁, τ₂]]) := by
      refine (hpara'.continuousOn).congr fun p _ ↦ ?_
      change (∫ x in x₁..x₂, G' p.1 (p.2, x)) = ∫ x in x₁..x₂, J' p x
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le hx12.le] at hx
      dsimp [J']; rw [Set.projIcc_of_mem hx12.le hx]
    refine (hH'_c.smul (continuousOn_const (c := (1 : ℝ →L[ℝ] ℝ)))).congr fun p hp ↦ ?_
    rw [(hinner_diff p.1 p.2 hp.2).hasFDerivAt.fderiv]
    ext
    dsimp [H', Function.uncurry]
    simp
  have hfd := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
    (μ := (volume : Measure ℝ)) (x₀ := (0 : ℝ)) (u := Set.univ) Filter.univ_mem hF1 hF2 hF3
  refine hfd.hasDerivAt.congr_deriv ?_
  have hi : IntervalIntegrable (fun τ ↦ fderiv ℝ (fun e ↦ H e τ) 0) volume τ₁ τ₂ := by
    have hH0_c : ContinuousOn (fun τ ↦ H' 0 τ • (1 : ℝ →L[ℝ] ℝ)) [[τ₁, τ₂]] := by
      have hsub := hF3
      have h1 : ContinuousOn (fun τ ↦ H' 0 τ) [[τ₁, τ₂]] := by
        let J0 : ℝ → ℝ → ℝ := fun τ x ↦ G' 0 (τ, Set.projIcc x₁ x₂ hx12.le x)
        have hJ0_c : Continuous J0.uncurry := by
          have himg : ∀ q : ℝ × ℝ,
              ((0 : ℝ), (q.1, (Set.projIcc x₁ x₂ hx12.le q.2 : ℝ))) ∈ Set.univ ×ˢ (Set.univ ×ˢ S) :=
            fun q ↦ ⟨Set.mem_univ _, Set.mem_univ _, hxS (Set.projIcc x₁ x₂ hx12.le q.2).2⟩
          have hcomp : Continuous (fun q : ℝ × ℝ ↦
              ((0 : ℝ), (q.1, (Set.projIcc x₁ x₂ hx12.le q.2 : ℝ)))) :=
            continuous_const.prodMk (continuous_fst.prodMk
              (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd)))
          exact hG'_cont.comp_continuous hcomp himg
        exact ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hJ0_c x₁ x₂
          ).continuousOn).congr fun τ _ ↦ by
            change H' 0 τ = ∫ x in x₁..x₂, J0 τ x
            refine intervalIntegral.integral_congr fun x hx ↦ ?_
            rw [Set.uIcc_of_le hx12.le] at hx
            dsimp [H', J0]; rw [Set.projIcc_of_mem hx12.le hx]
      exact h1.smul continuousOn_const
    refine ContinuousOn.intervalIntegrable (hH0_c.congr fun τ hτ ↦ ?_)
    rw [(hinner_diff 0 τ hτ).hasFDerivAt.fderiv]
    ext; simp [H']
  rw [ContinuousLinearMap.intervalIntegral_apply hi (1 : ℝ)]
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [(hinner_diff 0 τ hτ).hasFDerivAt.fderiv]
  simp

theorem reducedLag_variation_rect
    {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w)
    {u η : ℝ → ℝ → ℝ} {S : Set ℝ} {τ₁ τ₂ x₁ x₂ : ℝ} (hS : IsOpen S)
    (hxS : Set.Icc x₁ x₂ ⊆ S) (hx12 : x₁ < x₂) (hτ12 : τ₁ < τ₂)
    (hw_ne : ∀ x ∈ S, w x ≠ 0)
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Set.univ ×ˢ S))
    (hη : ContDiff ℝ 2 (Function.uncurry η))
    (hη_bdry_τ : ∀ x ∈ Set.Icc x₁ x₂, η τ₁ x = 0 ∧ η τ₂ x = 0)
    (hη_bdry_x : ∀ τ ∈ Set.Icc τ₁ τ₂, η τ x₁ = 0 ∧ η τ x₂ = 0) :
    let lag : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ := fun v τ x ↦
      -(w x ^ 2 / 2) * deriv (fun s ↦ v s x) τ ^ 2 +
        (2 * w x ^ 2)⁻¹ * deriv (v τ) x ^ 2 +
        (4 * w x ^ 2)⁻¹ * (1 - v τ x ^ 2) ^ 2
    HasDerivAt
      (fun ε : ℝ ↦ ∫ τ in τ₁..τ₂, ∫ x in x₁..x₂, lag (fun t z ↦ u t z + ε * η t z) τ x)
      (∫ τ in τ₁..τ₂, ∫ x in x₁..x₂,
        (w x ^ 2 * deriv (deriv (fun s ↦ u s x)) τ -
          deriv (fun z ↦ (w z ^ 2)⁻¹ * deriv (u τ) z) x -
          (w x ^ 2)⁻¹ * u τ x * (1 - u τ x ^ 2)) * η τ x) 0 := by
  intro lag
  let G : ℝ → ℝ × ℝ → ℝ := fun ε p ↦ lag (fun t z ↦ u t z + ε * η t z) p.1 p.2
  let Dτu : ℝ × ℝ → ℝ := fun p ↦ deriv (fun s ↦ u s p.2) p.1
  let Dxu : ℝ × ℝ → ℝ := fun p ↦ deriv (u p.1) p.2
  let Dτη : ℝ × ℝ → ℝ := fun p ↦ deriv (fun s ↦ η s p.2) p.1
  let Dxη : ℝ × ℝ → ℝ := fun p ↦ deriv (η p.1) p.2
  let dG : ℝ → ℝ → ℝ := fun τ x ↦
    -(w x ^ 2) * Dτu (τ, x) * Dτη (τ, x) +
      (w x ^ 2)⁻¹ * Dxu (τ, x) * Dxη (τ, x) -
      (w x ^ 2)⁻¹ * u τ x * (1 - u τ x ^ 2) * η τ x
  have h_open : IsOpen ((Set.univ : Set ℝ) ×ˢ S) := isOpen_univ.prod hS
  have hDτu_c : ContinuousOn Dτu (Set.univ ×ˢ S) := contDiffOn_deriv_slice_x hS hu
  have hDxu_c : ContinuousOn Dxu (Set.univ ×ˢ S) := contDiffOn_deriv_slice_tau hS hu
  have hDτη_c : ContinuousOn Dτη (Set.univ ×ˢ S) := contDiffOn_deriv_slice_x hS hη.contDiffOn
  have hDxη_c : ContinuousOn Dxη (Set.univ ×ˢ S) := contDiffOn_deriv_slice_tau hS hη.contDiffOn
  have hlin_pt : ∀ (p : ℝ × ℝ), p ∈ Set.univ ×ˢ S → ∀ e : ℝ,
      deriv (fun s ↦ u s p.2 + e * η s p.2) p.1 = Dτu p + e * Dτη p ∧
        deriv (fun z ↦ u p.1 z + e * η p.1 z) p.2 = Dxu p + e * Dxη p := by
    intro p hp e
    have hmem : Set.univ ×ˢ S ∈ 𝓝 p := h_open.mem_nhds hp
    have hdu0 : DifferentiableAt ℝ (fun s ↦ u s p.2) p.1 :=
      show DifferentiableAt ℝ (Function.uncurry u ∘ fun s ↦ (s, p.2)) p.1 from
        ((hu.differentiableOn (by norm_num) p hp).differentiableAt hmem).comp p.1
          ((differentiableAt_id).prodMk (differentiableAt_const p.2))
    have hdη0 : DifferentiableAt ℝ (fun s ↦ η s p.2) p.1 :=
      show DifferentiableAt ℝ (Function.uncurry η ∘ fun s ↦ (s, p.2)) p.1 from
        (hη.differentiable (by norm_num) p).comp p.1
          ((differentiableAt_id).prodMk (differentiableAt_const p.2))
    have hdu1 : DifferentiableAt ℝ (u p.1) p.2 :=
      show DifferentiableAt ℝ (Function.uncurry u ∘ fun z ↦ (p.1, z)) p.2 from
        ((hu.differentiableOn (by norm_num) p hp).differentiableAt hmem).comp p.2
          ((differentiableAt_const p.1).prodMk differentiableAt_id)
    have hdη1 : DifferentiableAt ℝ (η p.1) p.2 :=
      show DifferentiableAt ℝ (Function.uncurry η ∘ fun z ↦ (p.1, z)) p.2 from
        (hη.differentiable (by norm_num) p).comp p.2
          ((differentiableAt_const p.1).prodMk differentiableAt_id)
    exact ⟨((hdu0.hasDerivAt.add ((hdη0.hasDerivAt).const_mul e)).deriv),
      ((hdu1.hasDerivAt.add ((hdη1.hasDerivAt).const_mul e)).deriv)⟩
  let G' : ℝ → ℝ × ℝ → ℝ := fun ε p ↦
    -(w p.2 ^ 2) * (Dτu p + ε * Dτη p) * Dτη p +
      (w p.2 ^ 2)⁻¹ * (Dxu p + ε * Dxη p) * Dxη p -
      (w p.2 ^ 2)⁻¹ * (u p.1 p.2 + ε * η p.1 p.2) *
        (1 - (u p.1 p.2 + ε * η p.1 p.2) ^ 2) * η p.1 p.2
  have hG_deriv : ∀ ε : ℝ, ∀ p ∈ Set.univ ×ˢ S,
      HasDerivAt (fun e : ℝ ↦ G e p) (G' ε p) ε := by
    intro ε p hp
    have hGe : (fun e : ℝ ↦ G e p) = fun e ↦
        -(w p.2 ^ 2 / 2) * (Dτu p + e * Dτη p) ^ 2 +
          (2 * w p.2 ^ 2)⁻¹ * (Dxu p + e * Dxη p) ^ 2 +
          (4 * w p.2 ^ 2)⁻¹ * (1 - (u p.1 p.2 + e * η p.1 p.2) ^ 2) ^ 2 := by
      ext e; dsimp [G, lag]; rw [(hlin_pt p hp e).1, (hlin_pt p hp e).2]
    rw [hGe]
    have h1 : HasDerivAt (fun e : ℝ ↦ Dτu p + e * Dτη p) (Dτη p) ε :=
      ((hasDerivAt_const ε (Dτu p)).fun_add ((hasDerivAt_id ε).mul_const (Dτη p))).congr_deriv
        (by ring)
    have h2 : HasDerivAt (fun e : ℝ ↦ Dxu p + e * Dxη p) (Dxη p) ε :=
      ((hasDerivAt_const ε (Dxu p)).fun_add ((hasDerivAt_id ε).mul_const (Dxη p))).congr_deriv
        (by ring)
    have h3 : HasDerivAt (fun e : ℝ ↦ u p.1 p.2 + e * η p.1 p.2) (η p.1 p.2) ε :=
      ((hasDerivAt_const ε (u p.1 p.2)).fun_add
        ((hasDerivAt_id ε).mul_const (η p.1 p.2))).congr_deriv (by ring)
    refine (((h1.pow 2).const_mul (-(w p.2 ^ 2 / 2))).add
      ((h2.pow 2).const_mul ((2 * w p.2 ^ 2)⁻¹))).add
      ((((hasDerivAt_const ε (1 : ℝ)).sub (h3.pow 2)).pow 2).const_mul
        ((4 * w p.2 ^ 2)⁻¹)) |>.congr_deriv ?_
    dsimp [G']; ring
  have hw_c : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ w q.2.2) (Set.univ ×ˢ (Set.univ ×ˢ S)) :=
    (hw.continuous.comp (continuous_snd.comp continuous_snd)).continuousOn
  have hu_c : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ u q.2.1 q.2.2) (Set.univ ×ˢ (Set.univ ×ˢ S)) :=
    hu.continuousOn.comp continuous_snd.continuousOn (fun _ hq ↦ hq.2)
  have hη_c : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ η q.2.1 q.2.2) (Set.univ ×ˢ (Set.univ ×ˢ S)) :=
    (hη.continuous.comp continuous_snd).continuousOn
  have hDτu_c' : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ Dτu q.2) (Set.univ ×ˢ (Set.univ ×ˢ S)) :=
    hDτu_c.comp continuous_snd.continuousOn (fun _ hq ↦ hq.2)
  have hDτη_c' : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ Dτη q.2) (Set.univ ×ˢ (Set.univ ×ˢ S)) :=
    hDτη_c.comp continuous_snd.continuousOn (fun _ hq ↦ hq.2)
  have hDxu_c' : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ Dxu q.2) (Set.univ ×ˢ (Set.univ ×ˢ S)) :=
    hDxu_c.comp continuous_snd.continuousOn (fun _ hq ↦ hq.2)
  have hDxη_c' : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ Dxη q.2) (Set.univ ×ˢ (Set.univ ×ˢ S)) :=
    hDxη_c.comp continuous_snd.continuousOn (fun _ hq ↦ hq.2)
  have hG_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ G q.1 q.2) (Set.univ ×ˢ (Set.univ ×ˢ S)) := by
    have heq : Set.EqOn (fun q : ℝ × ℝ × ℝ ↦ G q.1 q.2)
        (fun q : ℝ × ℝ × ℝ ↦
          -(w q.2.2 ^ 2 / 2) * (Dτu q.2 + q.1 * Dτη q.2) ^ 2 +
            (2 * w q.2.2 ^ 2)⁻¹ * (Dxu q.2 + q.1 * Dxη q.2) ^ 2 +
            (4 * w q.2.2 ^ 2)⁻¹ * (1 - (u q.2.1 q.2.2 + q.1 * η q.2.1 q.2.2) ^ 2) ^ 2)
        (Set.univ ×ˢ (Set.univ ×ˢ S)) := fun q hq ↦ by
      dsimp [G, lag]; rw [(hlin_pt q.2 hq.2 q.1).1, (hlin_pt q.2 hq.2 q.1).2]
    refine ContinuousOn.congr ?_ heq
    have hw2_ne : ∀ q ∈ Set.univ ×ˢ (Set.univ ×ˢ S), 2 * w q.2.2 ^ 2 ≠ 0 :=
      fun (q : ℝ × ℝ × ℝ) hq ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 (hw_ne q.2.2 hq.2.2))
    have hw4_ne : ∀ q ∈ (Set.univ : Set ℝ) ×ˢ (Set.univ ×ˢ S), 4 * w q.2.2 ^ 2 ≠ 0 :=
      fun (q : ℝ × ℝ × ℝ) hq ↦ mul_ne_zero four_ne_zero (pow_ne_zero 2 (hw_ne q.2.2 hq.2.2))
    exact ((((hw_c.pow 2).div_const 2).neg.mul
        ((hDτu_c'.add (continuousOn_fst.mul hDτη_c')).pow 2)).add
      ((((continuousOn_const (c := (2 : ℝ)).mul (hw_c.pow 2)).inv₀ hw2_ne).mul
        ((hDxu_c'.add (continuousOn_fst.mul hDxη_c')).pow 2)))).add
      ((((continuousOn_const (c := (4 : ℝ)).mul (hw_c.pow 2)).inv₀ hw4_ne).mul
        ((continuousOn_const (c := (1 : ℝ)).sub
          ((hu_c.add (continuousOn_fst.mul hη_c)).pow 2)).pow 2)))
  have hG'_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ G' q.1 q.2)
      (Set.univ ×ˢ (Set.univ ×ˢ S)) := by
    have hw_inv : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ (w q.2.2 ^ 2)⁻¹)
        (Set.univ ×ˢ (Set.univ ×ˢ S)) :=
      (hw_c.pow 2).inv₀ fun q hq ↦ pow_ne_zero 2 (hw_ne q.2.2 hq.2.2)
    exact ((((hw_c.pow 2).neg.mul (hDτu_c'.add (continuousOn_fst.mul hDτη_c'))).mul hDτη_c').add
      ((hw_inv.mul (hDxu_c'.add (continuousOn_fst.mul hDxη_c'))).mul hDxη_c')).sub
      (((hw_inv.mul (hu_c.add (continuousOn_fst.mul hη_c))).mul
        (continuousOn_const (c := (1 : ℝ)).sub
          ((hu_c.add (continuousOn_fst.mul hη_c)).pow 2))).mul hη_c)
  have houter_diff : HasDerivAt
      (fun ε : ℝ ↦ ∫ τ in τ₁..τ₂, ∫ x in x₁..x₂, G ε (τ, x))
      (∫ τ in τ₁..τ₂, ∫ x in x₁..x₂, G' 0 (τ, x)) 0 :=
    reducedLag_parametric_hasDerivAt G G' hxS hx12 hG_cont hG'_cont hG_deriv
  refine houter_diff.congr_deriv ?_
  have hG0_eq : ∀ τ x, G' 0 (τ, x) = dG τ x := fun τ x ↦ by
    dsimp [G', dG]; ring
  simp_rw [hG0_eq]
  have hw2_inv_c : ContinuousOn (fun p : ℝ × ℝ ↦ (w p.2 ^ 2)⁻¹) (Set.univ ×ˢ S) :=
    ((hw.continuous.pow 2).comp continuous_snd).continuousOn.inv₀
      fun p hp ↦ pow_ne_zero 2 (hw_ne p.2 hp.2)
  have h1_c : ContinuousOn (fun p : ℝ × ℝ ↦ -(w p.2 ^ 2) * Dτu p * Dτη p)
      (Set.univ ×ˢ S) :=
    ((hw.continuous.pow 2).comp continuous_snd |>.continuousOn.neg.mul hDτu_c).mul hDτη_c
  have h2_c : ContinuousOn (fun p : ℝ × ℝ ↦ (w p.2 ^ 2)⁻¹ * Dxu p * Dxη p)
      (Set.univ ×ˢ S) :=
    (hw2_inv_c.mul hDxu_c).mul hDxη_c
  have h3_c : ContinuousOn (fun p : ℝ × ℝ ↦
      (w p.2 ^ 2)⁻¹ * u p.1 p.2 * (1 - u p.1 p.2 ^ 2) * η p.1 p.2) (Set.univ ×ˢ S) :=
    ((hw2_inv_c.mul hu.continuousOn).mul
      (continuousOn_const.sub (hu.continuousOn.pow 2))).mul hη.continuous.continuousOn
  have hint_box : ∀ {f : ℝ × ℝ → ℝ}, ContinuousOn f (Set.univ ×ˢ S) →
      ∀ τ ∈ [[τ₁, τ₂]], IntervalIntegrable (fun x ↦ f (τ, x)) volume x₁ x₂ := fun hf τ _ ↦
    ContinuousOn.intervalIntegrable (hf.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x hx ↦ ⟨Set.mem_univ τ, hxS (Set.uIcc_of_le hx12.le ▸ hx)⟩)
  have hsplit_in : ∀ τ ∈ [[τ₁, τ₂]],
      (∫ x in x₁..x₂, dG τ x) =
        (∫ x in x₁..x₂, -(w x ^ 2) * Dτu (τ, x) * Dτη (τ, x)) +
          (∫ x in x₁..x₂, (w x ^ 2)⁻¹ * Dxu (τ, x) * Dxη (τ, x)) -
          (∫ x in x₁..x₂, (w x ^ 2)⁻¹ * u τ x * (1 - u τ x ^ 2) * η τ x) := by
    intro τ hτ
    have hi1 := hint_box h1_c τ hτ
    have hi2 := hint_box h2_c τ hτ
    have hi3 := hint_box h3_c τ hτ
    change (∫ x in x₁..x₂, (-(w x ^ 2) * Dτu (τ, x) * Dτη (τ, x) +
      (w x ^ 2)⁻¹ * Dxu (τ, x) * Dxη (τ, x)) -
      (w x ^ 2)⁻¹ * u τ x * (1 - u τ x ^ 2) * η τ x) = _
    rw [intervalIntegral.integral_sub (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2]
  have hint_outer : ∀ {f : ℝ × ℝ → ℝ}, ContinuousOn f (Set.univ ×ˢ S) →
      IntervalIntegrable (fun τ ↦ ∫ x in x₁..x₂, f (τ, x)) volume τ₁ τ₂ := fun {f} hf ↦ by
    refine ContinuousOn.intervalIntegrable ?_
    let J' : ℝ → ℝ → ℝ := fun τ x ↦ f (τ, (Set.projIcc x₁ x₂ hx12.le x : ℝ))
    have hJ' : Continuous J'.uncurry := by
      have hcont_m : Continuous (fun p : ℝ × ℝ ↦
          (p.1, (Set.projIcc x₁ x₂ hx12.le p.2 : ℝ))) :=
        continuous_fst.prodMk (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))
      exact hf.comp_continuous hcont_m fun q ↦
        ⟨Set.mem_univ _, hxS (Set.projIcc x₁ x₂ hx12.le q.2).2⟩
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hJ' x₁ x₂
      |>.continuousOn).congr fun τ _ ↦ by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le hx12.le] at hx
      dsimp [J']; rw [Set.projIcc_of_mem hx12.le hx]
  have hswap : (∫ τ in τ₁..τ₂, ∫ x in x₁..x₂, -(w x ^ 2) * Dτu (τ, x) * Dτη (τ, x)) =
      ∫ x in x₁..x₂, ∫ τ in τ₁..τ₂, -(w x ^ 2) * Dτu (τ, x) * Dτη (τ, x) := by
    refine MeasureTheory.intervalIntegral_intervalIntegral_swap ?_
    have hint_icc : IntegrableOn (fun p : ℝ × ℝ ↦ -(w p.2 ^ 2) * Dτu p * Dτη p)
        (Set.Icc τ₁ τ₂ ×ˢ Set.Icc x₁ x₂) :=
      (h1_c.mono fun (p : ℝ × ℝ) (hp : p ∈ Set.Icc τ₁ τ₂ ×ˢ Set.Icc x₁ x₂) ↦
        ⟨Set.mem_univ _, hxS hp.2⟩).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
    rw [Set.uIoc_of_le hτ12.le, Set.uIoc_of_le hx12.le]
    exact hint_icc.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hibp_τ : ∀ x ∈ [[x₁, x₂]],
      (∫ τ in τ₁..τ₂, -(w x ^ 2) * Dτu (τ, x) * Dτη (τ, x)) =
        ∫ τ in τ₁..τ₂, w x ^ 2 * deriv (deriv (fun s ↦ u s x)) τ * η τ x := by
    intro x hx
    rw [Set.uIcc_of_le hx12.le] at hx
    have hDτ_d : ∀ τ ∈ [[τ₁, τ₂]],
        HasDerivAt (fun t ↦ -(w x ^ 2) * Dτu (t, x))
          (-(w x ^ 2 * deriv (deriv (fun s ↦ u s x)) τ)) τ := by
      intro τ _
      have hd2 : DifferentiableAt ℝ (fun t ↦ deriv (fun s ↦ u s x) t) τ := by
        have hclm := contDiffOn_fderiv_dir hS (1, 0) hu
        have hd_q := (hclm.differentiableOn (by norm_num) (τ, x) ⟨Set.mem_univ τ, hxS hx⟩)
          |>.differentiableAt ((isOpen_univ.prod hS).mem_nhds ⟨Set.mem_univ τ, hxS hx⟩)
        refine (hd_q.comp τ ((differentiableAt_id).prodMk (differentiableAt_const x)))
          |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
        exact (fderivWithin_slice_eq hS (p := (t, x)) ⟨Set.mem_univ t, hxS hx⟩ hu).1.deriv
      have hd' : HasDerivAt (fun t ↦ Dτu (t, x)) (deriv (deriv (fun s ↦ u s x)) τ) τ :=
        hd2.hasDerivAt
      simpa [mul_neg, neg_mul] using hd'.const_mul (-(w x ^ 2))
    have hη_d : ∀ τ ∈ [[τ₁, τ₂]], HasDerivAt (fun t ↦ η t x) (Dτη (τ, x)) τ := fun τ _ ↦
      (show DifferentiableAt ℝ (Function.uncurry η ∘ fun t ↦ (t, x)) τ from
        (hη.differentiable (by norm_num) (τ, x)).comp τ
          ((differentiableAt_id).prodMk (differentiableAt_const x))).hasDerivAt
    have hiA : IntervalIntegrable (fun τ ↦ -(w x ^ 2 * deriv (deriv (fun s ↦ u s x)) τ))
        volume τ₁ τ₂ := by
      refine ContinuousOn.intervalIntegrable (a := τ₁) (b := τ₂) ?_
      have hc : ContinuousOn (fun τ : ℝ ↦ -(w x ^ 2 * deriv (deriv (fun s ↦ u s x)) τ))
          [[τ₁, τ₂]] :=
        (((continuousOn_const (c := w x ^ 2)).mul
          ((contDiffOn_deriv2_slice_x hS hu).comp
            (continuous_id.prodMk continuous_const).continuousOn
            fun τ _ ↦ ⟨Set.mem_univ τ, hxS hx⟩)).neg)
      exact hc
    have hiB : IntervalIntegrable (fun τ ↦ Dτη (τ, x)) volume τ₁ τ₂ :=
      ContinuousOn.intervalIntegrable (a := τ₁) (b := τ₂) (hDτη_c.comp
        (continuous_id.prodMk continuous_const).continuousOn
        fun τ _ ↦ ⟨Set.mem_univ τ, hxS hx⟩)
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hDτ_d hη_d hiA hiB
    rw [show (∫ τ in τ₁..τ₂, -(w x ^ 2) * Dτu (τ, x) * Dτη (τ, x)) =
        ∫ τ in τ₁..τ₂, (-(w x ^ 2) * Dτu (τ, x)) * Dτη (τ, x) by rfl, hibp]
    rw [(hη_bdry_τ x hx).1, (hη_bdry_τ x hx).2, mul_zero, mul_zero, sub_zero, zero_sub,
      ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    ring
  have hibp_x : ∀ τ ∈ [[τ₁, τ₂]],
      (∫ x in x₁..x₂, (w x ^ 2)⁻¹ * Dxu (τ, x) * Dxη (τ, x)) =
        ∫ x in x₁..x₂, -deriv (fun z ↦ (w z ^ 2)⁻¹ * deriv (u τ) z) x * η τ x := by
    intro τ hτ
    rw [Set.uIcc_of_le hτ12.le] at hτ
    have hDx_d : ∀ x ∈ [[x₁, x₂]],
        HasDerivAt (fun z ↦ (w z ^ 2)⁻¹ * Dxu (τ, z))
          (deriv (fun z ↦ (w z ^ 2)⁻¹ * deriv (u τ) z) x) x := fun x hx ↦ by
      rw [Set.uIcc_of_le hx12.le] at hx
      exact hasDerivAt_inv_w_sq_mul_deriv hw hS hu (hxS hx) (hw_ne x (hxS hx))
    have hη_d : ∀ x ∈ [[x₁, x₂]], HasDerivAt (fun z ↦ η τ z) (Dxη (τ, x)) x := fun x _ ↦
      (show DifferentiableAt ℝ (Function.uncurry η ∘ fun z ↦ (τ, z)) x from
        (hη.differentiable (by norm_num) (τ, x)).comp x
          ((differentiableAt_const τ).prodMk differentiableAt_id)).hasDerivAt
    have hiA : IntervalIntegrable (fun x ↦ deriv (fun z ↦ (w z ^ 2)⁻¹ * deriv (u τ) z) x)
        volume x₁ x₂ :=
      ContinuousOn.intervalIntegrable (a := x₁) (b := x₂)
        ((continuousOn_deriv_inv_w_sq_mul_deriv hw hS hw_ne hu).comp
          (continuous_const.prodMk continuous_id).continuousOn
          fun x hx ↦ ⟨Set.mem_univ τ, hxS (Set.uIcc_of_le hx12.le ▸ hx)⟩)
    have hiB : IntervalIntegrable (fun x ↦ Dxη (τ, x)) volume x₁ x₂ :=
      ContinuousOn.intervalIntegrable (a := x₁) (b := x₂) (hDxη_c.comp
        (continuous_const.prodMk continuous_id).continuousOn
        fun x hx ↦ ⟨Set.mem_univ τ, hxS (Set.uIcc_of_le hx12.le ▸ hx)⟩)
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hDx_d hη_d hiA hiB
    rw [show (∫ x in x₁..x₂, (w x ^ 2)⁻¹ * Dxu (τ, x) * Dxη (τ, x)) =
        ∫ x in x₁..x₂, ((w x ^ 2)⁻¹ * Dxu (τ, x)) * Dxη (τ, x) by rfl, hibp]
    rw [(hη_bdry_x τ hτ).1, (hη_bdry_x τ hτ).2, mul_zero, mul_zero, sub_zero, zero_sub,
      ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    ring
  have hEL_c : ContinuousOn (fun p : ℝ × ℝ ↦
      (w p.2 ^ 2 * deriv (deriv (fun s ↦ u s p.2)) p.1 -
        deriv (fun z ↦ (w z ^ 2)⁻¹ * deriv (u p.1) z) p.2 -
        (w p.2 ^ 2)⁻¹ * u p.1 p.2 * (1 - u p.1 p.2 ^ 2)) * η p.1 p.2) (Set.univ ×ˢ S) :=
    (continuousOn_reducedELResidual hw hS hw_ne hu).mul hη.continuous.continuousOn
  have hEL_split_1 : ContinuousOn (fun p : ℝ × ℝ ↦
      w p.2 ^ 2 * deriv (deriv (fun s ↦ u s p.2)) p.1 * η p.1 p.2) (Set.univ ×ˢ S) :=
    (((hw.continuous.pow 2).comp continuous_snd |>.continuousOn).mul
      (contDiffOn_deriv2_slice_x hS hu)).mul hη.continuous.continuousOn
  have hEL_split_2 : ContinuousOn (fun p : ℝ × ℝ ↦
      -deriv (fun z ↦ (w z ^ 2)⁻¹ * deriv (u p.1) z) p.2 * η p.1 p.2) (Set.univ ×ˢ S) :=
    (continuousOn_deriv_inv_w_sq_mul_deriv hw hS hw_ne hu).neg.mul hη.continuous.continuousOn
  have hswap2 : (∫ x in x₁..x₂, ∫ τ in τ₁..τ₂,
        w x ^ 2 * deriv (deriv (fun s ↦ u s x)) τ * η τ x) =
      ∫ τ in τ₁..τ₂, ∫ x in x₁..x₂,
        w x ^ 2 * deriv (deriv (fun s ↦ u s x)) τ * η τ x := by
    refine (MeasureTheory.intervalIntegral_intervalIntegral_swap ?_).symm
    have hint_icc : IntegrableOn
        (fun p : ℝ × ℝ ↦ w p.2 ^ 2 * deriv (deriv (fun s ↦ u s p.2)) p.1 * η p.1 p.2)
        (Set.Icc τ₁ τ₂ ×ˢ Set.Icc x₁ x₂) :=
      (hEL_split_1.mono fun (p : ℝ × ℝ) (hp : p ∈ Set.Icc τ₁ τ₂ ×ˢ Set.Icc x₁ x₂) ↦
        ⟨Set.mem_univ _, hxS hp.2⟩).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
    rw [Set.uIoc_of_le hτ12.le, Set.uIoc_of_le hx12.le]
    exact hint_icc.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  rw [intervalIntegral.integral_congr hsplit_in,
    intervalIntegral.integral_sub ((hint_outer h1_c).add (hint_outer h2_c)) (hint_outer h3_c),
    intervalIntegral.integral_add (hint_outer h1_c) (hint_outer h2_c),
    hswap, intervalIntegral.integral_congr hibp_τ, hswap2,
    intervalIntegral.integral_congr hibp_x,
    ← intervalIntegral.integral_add (hint_outer hEL_split_1) (hint_outer hEL_split_2),
    ← intervalIntegral.integral_sub ((hint_outer hEL_split_1).add (hint_outer hEL_split_2))
      (hint_outer h3_c)]
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  have hi1 := hint_box hEL_split_1 τ hτ
  have hi2 := hint_box hEL_split_2 τ hτ
  have hi3 := hint_box h3_c τ hτ
  rw [← intervalIntegral.integral_add hi1 hi2, ← intervalIntegral.integral_sub (hi1.add hi2) hi3]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  ring

theorem bump_rect_exists_pos {τ₁ τ₂ x₁ x₂ τ₀ x₀ : ℝ}
    (hτ : (τ₀, x₀) ∈ Set.Ioo τ₁ τ₂ ×ˢ Set.Ioo x₁ x₂) :
    ∃ η : ℝ → ℝ → ℝ, ContDiff ℝ 2 (Function.uncurry η) ∧
      (∀ τ x, (τ, x) ∉ Set.Ioo τ₁ τ₂ ×ˢ Set.Ioo x₁ x₂ → η τ x = 0) ∧
      (∀ τ x, 0 ≤ η τ x) ∧ 0 < η τ₀ x₀ := by
  let Rτ := min (τ₀ - τ₁) (τ₂ - τ₀)
  let Rx := min (x₀ - x₁) (x₂ - x₀)
  have hRτ : 0 < Rτ := lt_min (sub_pos.mpr hτ.1.1) (sub_pos.mpr hτ.1.2)
  have hRx : 0 < Rx := lt_min (sub_pos.mpr hτ.2.1) (sub_pos.mpr hτ.2.2)
  let bτ : ContDiffBump τ₀ := ⟨Rτ / 2, Rτ, half_pos hRτ, half_lt_self hRτ⟩
  let bx : ContDiffBump x₀ := ⟨Rx / 2, Rx, half_pos hRx, half_lt_self hRx⟩
  refine ⟨fun τ x ↦ bτ τ * bx x, ?_, ?_, ?_, ?_⟩
  · exact (bτ.contDiff.comp contDiff_fst).mul (bx.contDiff.comp contDiff_snd)
  · intro τ x hnot
    by_cases hτmem : τ ∈ Set.Ioo τ₁ τ₂
    · have hxnot : x ∉ Set.Ioo x₁ x₂ := fun hx ↦ hnot ⟨hτmem, hx⟩
      have hdist : bx.rOut ≤ dist x x₀ := by
        rw [Real.dist_eq]
        rcases le_or_gt x x₁ with hx1 | hx1
        · have h1 : x ≤ x₀ := hx1.trans hτ.2.1.le
          rw [abs_of_nonpos (sub_nonpos.mpr h1)]
          exact le_trans (min_le_left _ _) (by linarith)
        · have hx2 : x₂ ≤ x := not_lt.mp (fun h ↦ hxnot ⟨hx1, h⟩)
          have h2 : x₀ ≤ x := hτ.2.2.le.trans hx2
          rw [abs_of_nonneg (sub_nonneg.mpr h2)]
          exact le_trans (min_le_right _ _) (by linarith)
      simp [bx.zero_of_le_dist hdist]
    · have hdist : bτ.rOut ≤ dist τ τ₀ := by
        rw [Real.dist_eq]
        rcases le_or_gt τ τ₁ with h1 | h1
        · have hle : τ ≤ τ₀ := h1.trans hτ.1.1.le
          rw [abs_of_nonpos (sub_nonpos.mpr hle)]
          exact le_trans (min_le_left _ _) (by linarith)
        · have h2 : τ₂ ≤ τ := not_lt.mp (fun h ↦ hτmem ⟨h1, h⟩)
          have hge : τ₀ ≤ τ := hτ.1.2.le.trans h2
          rw [abs_of_nonneg (sub_nonneg.mpr hge)]
          exact le_trans (min_le_right _ _) (by linarith)
      simp [bτ.zero_of_le_dist hdist]
  · intro τ x; exact mul_nonneg (bτ.nonneg' τ) (bx.nonneg' x)
  · exact mul_pos (bτ.pos_of_mem_ball (Metric.mem_ball_self bτ.rOut_pos))
      (bx.pos_of_mem_ball (Metric.mem_ball_self bx.rOut_pos))

theorem reducedEL_eq_zero_of_firstVariation_eq_zero
    {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w)
    {u : ℝ → ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S) (hw_ne : ∀ x ∈ S, w x ≠ 0)
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Set.univ ×ˢ S))
    (hvar : ∀ (τ₁ τ₂ x₁ x₂ : ℝ), τ₁ < τ₂ → x₁ < x₂ → Set.Icc x₁ x₂ ⊆ S →
      ∀ η : ℝ → ℝ → ℝ, ContDiff ℝ 2 (Function.uncurry η) →
        (∀ τ x, (τ, x) ∉ Set.Ioo τ₁ τ₂ ×ˢ Set.Ioo x₁ x₂ → η τ x = 0) →
        ∫ τ in τ₁..τ₂, ∫ x in x₁..x₂,
          (w x ^ 2 * deriv (deriv (fun s ↦ u s x)) τ -
            deriv (fun z ↦ (w z ^ 2)⁻¹ * deriv (u τ) z) x -
            (w x ^ 2)⁻¹ * u τ x * (1 - u τ x ^ 2)) * η τ x = 0)
    {τ₀ x₀ : ℝ} (hx₀ : x₀ ∈ S) :
    w x₀ ^ 2 * deriv (deriv (fun s ↦ u s x₀)) τ₀ -
      deriv (fun z ↦ (w z ^ 2)⁻¹ * deriv (u τ₀) z) x₀ -
      (w x₀ ^ 2)⁻¹ * u τ₀ x₀ * (1 - u τ₀ x₀ ^ 2) = 0 := by
  let R : ℝ × ℝ → ℝ := fun p ↦
    w p.2 ^ 2 * deriv (deriv (fun s ↦ u s p.2)) p.1 -
      deriv (fun z ↦ (w z ^ 2)⁻¹ * deriv (u p.1) z) p.2 -
      (w p.2 ^ 2)⁻¹ * u p.1 p.2 * (1 - u p.1 p.2 ^ 2)
  change R (τ₀, x₀) = 0
  by_contra hne
  have hRc : ContinuousOn R (Set.univ ×ˢ S) := continuousOn_reducedELResidual hw hS hw_ne hu
  have hRat : ContinuousAt R (τ₀, x₀) :=
    hRc.continuousAt ((isOpen_univ.prod hS).mem_nhds ⟨Set.mem_univ τ₀, hx₀⟩)
  have hS_nhds : S ∈ 𝓝 x₀ := hS.mem_nhds hx₀
  have hsign : ∀ (s : ℝ) (_hs_ne : s ≠ 0) (hs_sign : s * R (τ₀, x₀) > 0), False := by
    intro s _hs_ne hs_sign
    have hev : ∀ᶠ p : ℝ × ℝ in 𝓝 (τ₀, x₀), 0 < s * R p ∧ p.2 ∈ S :=
      ((continuousAt_const.mul hRat).eventually (Ioi_mem_nhds hs_sign)).and
        (continuous_snd.continuousAt.eventually hS_nhds)
    rw [nhds_prod_eq] at hev
    obtain ⟨U, hU, V, hV, hUV⟩ := Filter.eventually_prod_iff.mp hev
    obtain ⟨δ₁, hδ₁, hUδ⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨δ₂, hδ₂, hVδ⟩ := Metric.mem_nhds_iff.mp hV
    let τ₁ := τ₀ - δ₁ / 2; let τ₂ := τ₀ + δ₁ / 2
    let x₁ := x₀ - δ₂ / 2; let x₂ := x₀ + δ₂ / 2
    have hτ12 : τ₁ < τ₂ := by dsimp [τ₁, τ₂]; linarith
    have hx12 : x₁ < x₂ := by dsimp [x₁, x₂]; linarith
    have hbox : ∀ τ ∈ Set.Icc τ₁ τ₂, ∀ x ∈ Set.Icc x₁ x₂, 0 < s * R (τ, x) ∧ x ∈ S := by
      intro τ hτ x hx
      refine hUV ?_ ?_
      · refine hUδ ?_
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have hτ1 : τ₀ - δ₁ / 2 ≤ τ := hτ.1
        have hτ2 : τ ≤ τ₀ + δ₁ / 2 := hτ.2
        exact ⟨by linarith, by linarith⟩
      · refine hVδ ?_
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have hx1 : x₀ - δ₂ / 2 ≤ x := hx.1
        have hx2 : x ≤ x₀ + δ₂ / 2 := hx.2
        exact ⟨by linarith, by linarith⟩
    obtain ⟨η, hη_cd, hη_supp, hη_nn, hη_pos⟩ := bump_rect_exists_pos
      (τ₁ := τ₁) (τ₂ := τ₂) (x₁ := x₁) (x₂ := x₂) (τ₀ := τ₀) (x₀ := x₀)
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hzero := hvar τ₁ τ₂ x₁ x₂ hτ12 hx12
      (fun x hx ↦ (hbox τ₀ (Set.mem_Icc.mpr ⟨by linarith, by linarith⟩) x hx).2) η hη_cd hη_supp
    have hzero_s : ∫ τ in τ₁..τ₂, ∫ x in x₁..x₂, s * R (τ, x) * η τ x = 0 := by
      have hcongr1 : (∫ τ in τ₁..τ₂, ∫ x in x₁..x₂, s * R (τ, x) * η τ x) =
          ∫ τ in τ₁..τ₂, s * ∫ x in x₁..x₂, R (τ, x) * η τ x := by
        refine intervalIntegral.integral_congr fun τ _ ↦ ?_
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        dsimp [R]; ring
      rw [hcongr1, intervalIntegral.integral_const_mul, hzero, mul_zero]
    let I : ℝ → ℝ := fun τ ↦ ∫ x in x₁..x₂, s * R (τ, x) * η τ x
    have hJ_c : Continuous (fun p : ℝ × ℝ ↦
        s * R (Set.projIcc τ₁ τ₂ hτ12.le p.1, Set.projIcc x₁ x₂ hx12.le p.2) *
          η (Set.projIcc τ₁ τ₂ hτ12.le p.1) (Set.projIcc x₁ x₂ hx12.le p.2)) := by
      have hRc' : ContinuousOn (fun p : ℝ × ℝ ↦ s * R p * η p.1 p.2)
          (Set.Icc τ₁ τ₂ ×ˢ Set.Icc x₁ x₂) :=
        ((continuousOn_const.mul (hRc.mono fun (p : ℝ × ℝ)
            (hp : p ∈ Set.Icc τ₁ τ₂ ×ˢ Set.Icc x₁ x₂) ↦
          ⟨Set.mem_univ _, (hbox p.1 hp.1 p.2 hp.2).2⟩)).mul
          hη_cd.continuous.continuousOn)
      exact hRc'.comp_continuous
        ((continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk
          (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd)))
        fun p ↦ ⟨(Set.projIcc τ₁ τ₂ hτ12.le p.1).2,
          (Set.projIcc x₁ x₂ hx12.le p.2).2⟩
    have hI_cont : ContinuousOn I (Set.Icc τ₁ τ₂) := by
      have hpara : Continuous (fun τ : ℝ ↦ ∫ x in x₁..x₂,
          s * R (Set.projIcc τ₁ τ₂ hτ12.le τ, Set.projIcc x₁ x₂ hx12.le x) *
            η (Set.projIcc τ₁ τ₂ hτ12.le τ) (Set.projIcc x₁ x₂ hx12.le x)) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hJ_c x₁ x₂
      refine hpara.continuousOn.congr fun τ hτ ↦ ?_
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [Set.uIcc_of_le hx12.le] at hx
      rw [Set.projIcc_of_mem hτ12.le hτ, Set.projIcc_of_mem hx12.le hx]
    have hI_nn : ∀ τ ∈ Set.Ioc τ₁ τ₂, 0 ≤ I τ := fun τ hτ ↦ by
      refine intervalIntegral.integral_nonneg hx12.le fun x hx ↦ ?_
      exact mul_nonneg (hbox τ (Set.Ioc_subset_Icc_self hτ) x hx).1.le (hη_nn τ x)
    have hI_pos0 : 0 < I τ₀ := by
      refine intervalIntegral.integral_pos hx12
        (ContinuousOn.congr (f := fun x ↦ s * R (Set.projIcc τ₁ τ₂ hτ12.le τ₀,
          Set.projIcc x₁ x₂ hx12.le x) *
            η (Set.projIcc τ₁ τ₂ hτ12.le τ₀) (Set.projIcc x₁ x₂ hx12.le x))
          (hJ_c.comp (continuous_const.prodMk continuous_id)).continuousOn fun x hx ↦ ?_)
        (fun x hx ↦ mul_nonneg
          (hbox τ₀ (Set.mem_Icc.mpr ⟨by linarith, by linarith⟩) x
            (Set.Ioc_subset_Icc_self hx)).1.le
          (hη_nn τ₀ x))
        ⟨x₀, Set.mem_Icc.mpr ⟨by linarith, by linarith⟩,
          mul_pos (hbox τ₀ (Set.mem_Icc.mpr ⟨by linarith, by linarith⟩) x₀
            (Set.mem_Icc.mpr ⟨by linarith, by linarith⟩)).1 hη_pos⟩
      change s * R (τ₀, x) * η τ₀ x =
        s * R (↑(Set.projIcc τ₁ τ₂ hτ12.le τ₀), ↑(Set.projIcc x₁ x₂ hx12.le x)) *
          η (↑(Set.projIcc τ₁ τ₂ hτ12.le τ₀)) (↑(Set.projIcc x₁ x₂ hx12.le x))
      rw [Set.projIcc_of_mem hτ12.le (Set.mem_Icc.mpr ⟨by linarith, by linarith⟩),
        Set.projIcc_of_mem hx12.le hx]
    have hI_int_pos : 0 < ∫ τ in τ₁..τ₂, I τ :=
      intervalIntegral.integral_pos hτ12 hI_cont hI_nn
        ⟨τ₀, Set.mem_Icc.mpr ⟨by linarith, by linarith⟩, hI_pos0⟩
    exact hI_int_pos.ne' hzero_s
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hsign (-1) (by norm_num) (by linarith)
  · exact hsign 1 one_ne_zero (by linarith)


end ActionAndWaveEquations

end Papers.arxiv_2012_12452
