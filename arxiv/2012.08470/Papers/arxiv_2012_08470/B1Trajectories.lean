module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Osetrin, Evgeny Osetrin, Altair
   Filippov, "Exact models of pure radiation in R2 gravity for spatially homogeneous wave-like
   Shapovalov spacetimes type II", arXiv:2012.08470, https://arxiv.org/abs/2012.08470v1, DOI:
   https://doi.org/10.1063/5.0054684. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2012_08470.B1FieldSolution
public import Papers.arxiv_2012_08470.B1HamiltonJacobi
public import Papers.arxiv_2012_08470.WaveSynchronous

import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Model Type B1: Geodesic Trajectories, Turning Points, Singularities, and Synchronous Coordinates

This module completes Subsection 2.1 of `arXiv:2012.08470` for the spatially homogeneous wave-like
Shapovalov type II model **B1** on `b1Domain α` with metric `b1Metric α β`.

## Main declarations

- `Papers.arxiv_2012_08470.b1GeodesicPosCoord`, `b1GeodesicPos`,
  `isPseudoGeodesicCurveOn_b1GeodesicPos`, `b1GeodesicPos_satisfies_hj_eqs`,
  `b1GeodesicPos_witness`, `b1GeodesicPosZero`, `isPseudoGeodesicCurveOn_b1GeodesicPosZero`,
  `b1GeodesicPosZero_satisfies_hj_eqs`:
  bounded-regime (`λ₃ > 0`) global unit-speed Levi-Civita geodesics for `α β ≠ 0` and `β = 0`.
- `Papers.arxiv_2012_08470.b1PrintedGeodesicPos`, `b1Metric_b1PrintedGeodesicPos_speed`,
  `b1_printed_eq20_21_counterexample`: genuine-carrier counterexample showing that the printed
  trajectory equations (20)–(21) (`2 α β λ₁²`, `α β λ₁`) yield a non-geodesic curve failing unit
  speed.
- `Papers.arxiv_2012_08470.b1GeodesicNegCoord`, `b1GeodesicNeg`,
  `isPseudoGeodesicCurveOn_b1GeodesicNeg`, `tendsto_b1GeodesicNeg_x3_atTop`: unbounded-regime
  (`λ₃ < 0`) unit-speed Levi-Civita geodesics escaping to `x³ → +∞` as `τ → 0⁻`.
- `Papers.arxiv_2012_08470.b1GeodesicPos_x3_bounds`, `b1GeodesicPos_x0_mem_Ioo`,
  `b1GeodesicPos_turning_points`, `b1GeodesicPosZero_turning_points`,
  `b1GeodesicPosZero_x1_turning_point_iff`, `b1_x0_turning_point_counterexample`,
  `b1_beta_zero_x0_bound_counterexample`: turning-point analysis for `λ₃ > 0` (`β ≠ 0` and
  `β = 0`) and counterexamples to the printed `x⁰` turning-point and `β = 0` bound claims.
- `Papers.arxiv_2012_08470.b1RicciComponent_00_tendsto_atTop`,
  `b1WeylComponent_0303_tendsto_atTop`, `b1RiemannComponent_0101_tendsto_atTop`,
  `b1Matrix_det_tendsto_zero`: curvature and metric singularity blowup as `x⁰ → |α|⁺` and `x³ → 0`.
- `Papers.arxiv_2012_08470.b1GeodesicPos_x0_param`, `b1_x0_param_tau_dependence`: explicit
  `x⁰ = t` trajectory parameterization `x^k(t)` and proper-time dependence `τ(t)`.
- `Papers.arxiv_2012_08470.b1SyncDomain`, `b1SyncCoord`, `b1SyncDomain_nonempty`,
  `b1SyncCoord_defining_eqs`, `b1SyncCoord_pullback_metric`, `fderiv_b1SyncCoord_injective`:
  nondegenerate synchronous coordinate system (`g̃₀₀ = 1`, `g̃₀_a = 0`).

## Source correspondence

- `main.tex` (`arXiv:2012.08470`): Subsection 2.1 (lines 278–333,
  Equations (20)–(22)) and Section 4 (lines 541–542).

## Formalization notes

- Printed Eqs. (20)–(21) (lines 281–292) omit a factor of `2` in the `λ₂` denominators (`2 α β λ₁²`
  and `α β λ₁` instead of `4 α β λ₁²` and `2 α β λ₁`), producing a curve `b1PrintedGeodesicPos`
  that fails both unit speed and the geodesic equation; `b1_printed_eq20_21_counterexample` refutes
  it on `b1Metric 1 (1/2)`.
- Lines 308–313 attribute turning points to `x⁰` as roots of
  `λ₂² ((x⁰ - α)/(x⁰ + α))^β = λ₃ ((x⁰)² - α²)`, and lines 314–318 deduce
  `|α| < x⁰ ≤ √(α² + λ₂² / λ₃)` for `β = 0`. In reality `ẋ⁰(τ) ≠ 0` everywhere, the displayed
  relation characterizes turning points of `x¹` (`ẋ¹(τ) = 0`), and `x⁰(τ)` ranges over
  `(-2 λ₁ c₃, -2 λ₁ c₃ + 2 λ₁ m / λ₃)`; `b1_x0_turning_point_counterexample` and
  `b1_beta_zero_x0_bound_counterexample` refute both printed claims on `b1Metric`.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module PseudoRiemannian Set
  TauCeti.Manifold TopologicalSpace VectorField
open scoped BigOperators ContDiff Manifold Matrix Topology

noncomputable section

namespace Papers.arxiv_2012_08470

private theorem hj_eq1_of_b1 {α β lam₁ lam₂ lam₃ c₁ : ℝ} {x : Fin 4 → ℝ}
    (h : -(lam₃ * x 0 - lam₂ ^ 2 * b1AntiderivG α β (x 0)) / (2 * lam₁ ^ 2) + x 1 + c₁ = 0) :
    lam₂ ^ 2 * (x 0 - α) ^ β * (x 0 + α) ^ (-β) / (4 * α * β * lam₁ ^ 2) -
      lam₃ * x 0 / (2 * lam₁ ^ 2) + x 1 + c₁ = 0 := by
  have heq : -(lam₃ * x 0 - lam₂ ^ 2 * b1AntiderivG α β (x 0)) / (2 * lam₁ ^ 2) + x 1 + c₁ =
      lam₂ ^ 2 * (x 0 - α) ^ β * (x 0 + α) ^ (-β) / (4 * α * β * lam₁ ^ 2) -
        lam₃ * x 0 / (2 * lam₁ ^ 2) + x 1 + c₁ := by
    rw [b1AntiderivG_apply]; ring
  rw [← heq]; exact h

private theorem hj_eq2_of_b1 {α β lam₁ lam₂ c₂ : ℝ} {x : Fin 4 → ℝ}
    (h : -(lam₂ * b1AntiderivG α β (x 0)) / lam₁ + x 2 + c₂ = 0) :
    -lam₂ * (x 0 - α) ^ β * (x 0 + α) ^ (-β) / (2 * α * β * lam₁) + x 2 + c₂ = 0 := by
  have heq : -(lam₂ * b1AntiderivG α β (x 0)) / lam₁ + x 2 + c₂ =
      -lam₂ * (x 0 - α) ^ β * (x 0 + α) ^ (-β) / (2 * α * β * lam₁) + x 2 + c₂ := by
    rw [b1AntiderivG_apply]; ring
  rw [← heq]; exact h

private theorem hj_eq1_of_b1Zero {α lam₁ lam₂ lam₃ c₁ : ℝ} {x : Fin 4 → ℝ}
    (h : -(lam₃ * x 0 - lam₂ ^ 2 * b1AntiderivGZero α (x 0)) / (2 * lam₁ ^ 2) + x 1 + c₁ = 0) :
    lam₂ ^ 2 * Real.log ((x 0 - α) / (x 0 + α)) / (4 * α * lam₁ ^ 2) -
      lam₃ * x 0 / (2 * lam₁ ^ 2) + x 1 + c₁ = 0 := by
  have heq : -(lam₃ * x 0 - lam₂ ^ 2 * b1AntiderivGZero α (x 0)) / (2 * lam₁ ^ 2) + x 1 + c₁ =
      lam₂ ^ 2 * Real.log ((x 0 - α) / (x 0 + α)) / (4 * α * lam₁ ^ 2) -
        lam₃ * x 0 / (2 * lam₁ ^ 2) + x 1 + c₁ := by
    rw [b1AntiderivGZero_apply]; ring
  rw [← heq]; exact h

private theorem hj_eq2_of_b1Zero {α lam₁ lam₂ c₂ : ℝ} {x : Fin 4 → ℝ}
    (h : -(lam₂ * b1AntiderivGZero α (x 0)) / lam₁ + x 2 + c₂ = 0) :
    -lam₂ * Real.log ((x 0 - α) / (x 0 + α)) / (2 * α * lam₁) + x 2 + c₂ = 0 := by
  have heq : -(lam₂ * b1AntiderivGZero α (x 0)) / lam₁ + x 2 + c₂ =
      -lam₂ * Real.log ((x 0 - α) / (x 0 + α)) / (2 * α * lam₁) + x 2 + c₂ := by
    rw [b1AntiderivGZero_apply]; ring
  rw [← heq]; exact h

private theorem waveGeodesicPosCoord_mem_b1Domain {α : ℝ} (G : ℝ → ℝ)
    (m lam₁ lam₂ lam₃ c₁ c₂ c₃ : ℝ)
    (hm : 0 < m) (hlam₁ : 0 < lam₁) (hlam₃ : 0 < lam₃) (hc₃ : |α| ≤ -2 * lam₁ * c₃) (τ : ℝ) :
    waveGeodesicPosCoord G m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ ∈ b1Domain α := by
  have hx0 := waveGeodesicPosCoord_x0_mem_Ioo G m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁ hlam₃ τ
  have hx3 : 0 < waveGeodesicPosCoord G m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ 3 := by
    rw [waveGeodesicPosCoord_three]
    exact div_pos hm (mul_pos (Real.sqrt_pos.mpr hlam₃) (Real.cosh_pos τ))
  rw [mem_b1Domain]; exact ⟨lt_of_le_of_lt hc₃ hx0.1, hx3.ne'⟩

private theorem waveGeodesicNegCoord_mem_b1Domain {α : ℝ} (G : ℝ → ℝ)
    (m lam₁ lam₂ lam₃ c₁ c₂ c₃ : ℝ)
    (hm : 0 < m) (hlam₁ : 0 < lam₁) (hlam₃ : lam₃ < 0) (hc₃ : |α| ≤ -2 * lam₁ * c₃)
    {τ : ℝ} (hτ : τ < 0) :
    waveGeodesicNegCoord G m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ ∈ b1Domain α := by
  have hexp : 1 < Real.exp (-2 * τ) := Real.one_lt_exp_iff.mpr (by linarith)
  have hden : 0 < -lam₃ * (Real.exp (-2 * τ) - 1) := mul_pos (neg_pos.mpr hlam₃) (by linarith)
  have hnum : 0 < 2 * lam₁ * m := mul_pos (mul_pos two_pos hlam₁) hm
  have hx0 : |α| < waveGeodesicNegCoord G m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ 0 := by
    rw [waveGeodesicNegCoord_zero]; linarith [div_pos hnum hden]
  have hx3 : 0 < waveGeodesicNegCoord G m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ 3 := by
    rw [waveGeodesicNegCoord_three]
    exact div_pos hm (mul_pos (Real.sqrt_pos.mpr (neg_pos.mpr hlam₃))
      (Real.sinh_pos_iff.mpr (neg_pos.mpr hτ)))
  rw [mem_b1Domain]; exact ⟨hx0, hx3.ne'⟩

/-! ### 1. Bounded-Regime (`λ₃ > 0`) Geodesics for `α β ≠ 0` and `β = 0` -/

/-- Repaired proper-time geodesic coordinates for model B1 (`α β ≠ 0`) in the bounded regime
`λ₃ > 0`. -/
def b1GeodesicPosCoord (α β m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ : ℝ) : Fin 4 → ℝ :=
  waveGeodesicPosCoord (b1AntiderivG α β) m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ

theorem b1GeodesicPosCoord_def (α β m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ : ℝ) :
    b1GeodesicPosCoord α β m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ =
      waveGeodesicPosCoord (b1AntiderivG α β) m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ := by
  rw [b1GeodesicPosCoord]

/-- Every point of `b1GeodesicPosCoord` lies inside `b1Domain α` for all `τ ∈ ℝ` whenever
`m > 0`, `λ₁ > 0`, `λ₃ > 0`, and `|α| ≤ -2 λ₁ c₃`. -/
theorem b1GeodesicPosCoord_mem_b1Domain (α β m lam₁ lam₂ lam₃ c₁ c₂ c₃ : ℝ)
    (hm : 0 < m) (hlam₁ : 0 < lam₁) (hlam₃ : 0 < lam₃) (hc₃ : |α| ≤ -2 * lam₁ * c₃) (τ : ℝ) :
    b1GeodesicPosCoord α β m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ ∈ b1Domain α :=
  waveGeodesicPosCoord_mem_b1Domain (b1AntiderivG α β) m lam₁ lam₂ lam₃ c₁ c₂ c₃
    hm hlam₁ hlam₃ hc₃ τ

/-- Global proper-time geodesic curve `γ : ℝ → b1Domain α` for model B1 (`α β ≠ 0`, `λ₃ > 0`). -/
def b1GeodesicPos (α β m lam₁ lam₂ lam₃ c₁ c₂ c₃ : ℝ)
    (hm : 0 < m) (hlam₁ : 0 < lam₁) (hlam₃ : 0 < lam₃) (hc₃ : |α| ≤ -2 * lam₁ * c₃) (τ : ℝ) :
    b1Domain α :=
  ⟨b1GeodesicPosCoord α β m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ,
    b1GeodesicPosCoord_mem_b1Domain α β m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁ hlam₃ hc₃ τ⟩

@[simp] theorem b1GeodesicPos_coe (α β m lam₁ lam₂ lam₃ c₁ c₂ c₃ : ℝ)
    (hm : 0 < m) (hlam₁ : 0 < lam₁) (hlam₃ : 0 < lam₃) (hc₃ : |α| ≤ -2 * lam₁ * c₃) (τ : ℝ) :
    (b1GeodesicPos α β m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁ hlam₃ hc₃ τ : Fin 4 → ℝ) =
      b1GeodesicPosCoord α β m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ := by
  rw [b1GeodesicPos]

/-- Global unit-speed Levi-Civita geodesic theorem for `b1GeodesicPos` on `b1Metric α β`
(`α ≠ 0`, `β ≠ 0`). -/
theorem isPseudoGeodesicCurveOn_b1GeodesicPos {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (m lam₁ lam₂ lam₃ c₁ c₂ c₃ : ℝ)
    (hm : 0 < m) (hlam₁ : 0 < lam₁) (hlam₃ : 0 < lam₃) (hc₃ : |α| ≤ -2 * lam₁ * c₃) :
    let γ := b1GeodesicPos α β m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁ hlam₃ hc₃
    (b1Metric α β).IsPseudoGeodesicCurveOn γ univ ∧
      ∀ τ : ℝ, b1Metric α β (γ τ) (curveVelocity 𝓘(ℝ, Fin 4 → ℝ) γ τ)
        (curveVelocity 𝓘(ℝ, Fin 4 → ℝ) γ τ) = 1 := by
  rw [b1Metric_def]
  exact isPseudoGeodesicCurveOn_waveGeodesicPos isOpen_Ioi (f := b1Profile α β)
    (G := b1AntiderivG α β)
    (fun _ hx ↦ contDiffAt_b1Profile (mem_b1Domain.mp hx).1)
    (fun _ hx ↦ b1Profile_pos (mem_b1Domain.mp hx).1)
    (fun _ hx ↦ (mem_b1Domain.mp hx).2)
    (contDiffOn_b1AntiderivG α β) (fun _ ht ↦ hasDerivAt_b1AntiderivG hα hβ ht)
    m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁.ne' hlam₃
    (fun τ ↦ b1GeodesicPosCoord_mem_b1Domain α β m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁ hlam₃ hc₃ τ)
    (fun τ ↦ (mem_b1Domain.mp
      (b1GeodesicPosCoord_mem_b1Domain α β m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁ hlam₃ hc₃ τ)).1)

/-- Along `τ < 0`, `b1GeodesicPos` satisfies all three repaired Hamilton–Jacobi trajectory
equations `∂S/∂λ_a = 0` (`4 α β λ₁²`, `2 α β λ₁`). -/
theorem b1GeodesicPos_satisfies_hj_eqs (α β m lam₁ lam₂ lam₃ c₁ c₂ c₃ : ℝ)
    (hm : 0 < m) (hlam₁ : 0 < lam₁) (hlam₃ : 0 < lam₃) (hc₃ : |α| ≤ -2 * lam₁ * c₃)
    {τ : ℝ} (hτ : τ < 0) :
    let x := (b1GeodesicPos α β m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁ hlam₃ hc₃ τ : Fin 4 → ℝ)
    0 < m ^ 2 - lam₃ * (x 3) ^ 2 ∧
      lam₂ ^ 2 * (x 0 - α) ^ β * (x 0 + α) ^ (-β) / (4 * α * β * lam₁ ^ 2) -
        lam₃ * x 0 / (2 * lam₁ ^ 2) + x 1 + c₁ = 0 ∧
      -lam₂ * (x 0 - α) ^ β * (x 0 + α) ^ (-β) / (2 * α * β * lam₁) + x 2 + c₂ = 0 ∧
      x 0 / (2 * lam₁) - (x 3) ^ 2 / (2 * (m + Real.sqrt (m ^ 2 - lam₃ * (x 3) ^ 2))) + c₃ = 0 := by
  intro x
  have hhj := waveGeodesicPosCoord_satisfies_hj_eqs (b1AntiderivG α β) m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ
    hm hlam₁.ne' hlam₃ hτ
  exact ⟨hhj.1, hj_eq1_of_b1 hhj.2.1, hj_eq2_of_b1 hhj.2.2.1, hhj.2.2.2⟩

/-- Non-vacuous witness for `b1GeodesicPos` on `b1Metric 1 (1/2)` with parameters
`(m, λ₁, λ₂, λ₃, c₁, c₂, c₃) = (1, 1, 1, 1, 0, 0, -1)`. -/
theorem b1GeodesicPos_witness :
    let α : ℝ := 1
    let β : ℝ := 1 / 2
    let γ := b1GeodesicPos α β 1 1 1 1 0 0 (-1) one_pos one_pos one_pos (by norm_num [α])
    α ≠ 0 ∧ -1 < β ∧ β < 1 ∧
      (b1Metric α β).IsPseudoGeodesicCurveOn γ univ ∧
      (∀ τ : ℝ, b1Metric α β (γ τ) (curveVelocity 𝓘(ℝ, Fin 4 → ℝ) γ τ)
        (curveVelocity 𝓘(ℝ, Fin 4 → ℝ) γ τ) = 1) := by
  intro α β γ
  have hgeo := isPseudoGeodesicCurveOn_b1GeodesicPos (α := α) (β := β) (by norm_num [α])
    (by norm_num [β]) 1 1 1 1 0 0 (-1) one_pos one_pos one_pos (by norm_num [α])
  exact ⟨by norm_num [α], by norm_num [β], by norm_num [β], hgeo.1, hgeo.2⟩

/-- Proper-time geodesic coordinates for the degenerate exponent `β = 0` (`α ≠ 0`, `λ₃ > 0`). -/
def b1GeodesicPosZeroCoord (α m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ : ℝ) : Fin 4 → ℝ :=
  waveGeodesicPosCoord (b1AntiderivGZero α) m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ

theorem b1GeodesicPosZeroCoord_def (α m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ : ℝ) :
    b1GeodesicPosZeroCoord α m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ =
      waveGeodesicPosCoord (b1AntiderivGZero α) m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ := by
  rw [b1GeodesicPosZeroCoord]

theorem b1GeodesicPosZeroCoord_mem_b1Domain (α m lam₁ lam₂ lam₃ c₁ c₂ c₃ : ℝ)
    (hm : 0 < m) (hlam₁ : 0 < lam₁) (hlam₃ : 0 < lam₃) (hc₃ : |α| ≤ -2 * lam₁ * c₃) (τ : ℝ) :
    b1GeodesicPosZeroCoord α m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ ∈ b1Domain α :=
  waveGeodesicPosCoord_mem_b1Domain (b1AntiderivGZero α) m lam₁ lam₂ lam₃ c₁ c₂ c₃
    hm hlam₁ hlam₃ hc₃ τ

/-- Global proper-time geodesic curve `γ : ℝ → b1Domain α` for `β = 0` (`α ≠ 0`, `λ₃ > 0`). -/
def b1GeodesicPosZero (α m lam₁ lam₂ lam₃ c₁ c₂ c₃ : ℝ)
    (hm : 0 < m) (hlam₁ : 0 < lam₁) (hlam₃ : 0 < lam₃) (hc₃ : |α| ≤ -2 * lam₁ * c₃) (τ : ℝ) :
    b1Domain α :=
  ⟨b1GeodesicPosZeroCoord α m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ,
    b1GeodesicPosZeroCoord_mem_b1Domain α m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁ hlam₃ hc₃ τ⟩

@[simp] theorem b1GeodesicPosZero_coe (α m lam₁ lam₂ lam₃ c₁ c₂ c₃ : ℝ)
    (hm : 0 < m) (hlam₁ : 0 < lam₁) (hlam₃ : 0 < lam₃) (hc₃ : |α| ≤ -2 * lam₁ * c₃) (τ : ℝ) :
    (b1GeodesicPosZero α m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁ hlam₃ hc₃ τ : Fin 4 → ℝ) =
      b1GeodesicPosZeroCoord α m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ := by
  rw [b1GeodesicPosZero]

/-- Global unit-speed Levi-Civita geodesic theorem for `b1GeodesicPosZero` on `b1Metric α 0`
(`α ≠ 0`). -/
theorem isPseudoGeodesicCurveOn_b1GeodesicPosZero {α : ℝ} (hα : α ≠ 0)
    (m lam₁ lam₂ lam₃ c₁ c₂ c₃ : ℝ)
    (hm : 0 < m) (hlam₁ : 0 < lam₁) (hlam₃ : 0 < lam₃) (hc₃ : |α| ≤ -2 * lam₁ * c₃) :
    let γ := b1GeodesicPosZero α m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁ hlam₃ hc₃
    (b1Metric α 0).IsPseudoGeodesicCurveOn γ univ ∧
      ∀ τ : ℝ, b1Metric α 0 (γ τ) (curveVelocity 𝓘(ℝ, Fin 4 → ℝ) γ τ)
        (curveVelocity 𝓘(ℝ, Fin 4 → ℝ) γ τ) = 1 := by
  rw [b1Metric_def]
  exact isPseudoGeodesicCurveOn_waveGeodesicPos isOpen_Ioi (f := b1Profile α 0)
    (G := b1AntiderivGZero α)
    (fun _ hx ↦ contDiffAt_b1Profile (mem_b1Domain.mp hx).1)
    (fun _ hx ↦ b1Profile_pos (mem_b1Domain.mp hx).1)
    (fun _ hx ↦ (mem_b1Domain.mp hx).2)
    (contDiffOn_b1AntiderivGZero α) (fun _ ht ↦ hasDerivAt_b1AntiderivGZero hα ht)
    m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁.ne' hlam₃
    (fun τ ↦ b1GeodesicPosZeroCoord_mem_b1Domain α m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁ hlam₃ hc₃ τ)
    (fun τ ↦ (mem_b1Domain.mp
      (b1GeodesicPosZeroCoord_mem_b1Domain α m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁ hlam₃ hc₃ τ)).1)

/-- Along `τ < 0`, `b1GeodesicPosZero` satisfies all three separated Hamilton–Jacobi trajectory
equations `∂S₀/∂λ_a = 0` (`4 α λ₁²`, `2 α λ₁`). -/
theorem b1GeodesicPosZero_satisfies_hj_eqs (α m lam₁ lam₂ lam₃ c₁ c₂ c₃ : ℝ)
    (hm : 0 < m) (hlam₁ : 0 < lam₁) (hlam₃ : 0 < lam₃) (hc₃ : |α| ≤ -2 * lam₁ * c₃)
    {τ : ℝ} (hτ : τ < 0) :
    let x := (b1GeodesicPosZero α m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁ hlam₃ hc₃ τ : Fin 4 → ℝ)
    0 < m ^ 2 - lam₃ * (x 3) ^ 2 ∧
      lam₂ ^ 2 * Real.log ((x 0 - α) / (x 0 + α)) / (4 * α * lam₁ ^ 2) -
        lam₃ * x 0 / (2 * lam₁ ^ 2) + x 1 + c₁ = 0 ∧
      -lam₂ * Real.log ((x 0 - α) / (x 0 + α)) / (2 * α * lam₁) + x 2 + c₂ = 0 ∧
      x 0 / (2 * lam₁) - (x 3) ^ 2 / (2 * (m + Real.sqrt (m ^ 2 - lam₃ * (x 3) ^ 2))) + c₃ = 0 := by
  intro x
  have hhj := waveGeodesicPosCoord_satisfies_hj_eqs (b1AntiderivGZero α) m lam₁ lam₂ lam₃
    c₁ c₂ c₃ τ hm hlam₁.ne' hlam₃ hτ
  exact ⟨hhj.1, hj_eq1_of_b1Zero hhj.2.1, hj_eq2_of_b1Zero hhj.2.2.1, hhj.2.2.2⟩

/-! ### 2. Counterexample to the Printed Trajectory Equations (20)–(21) -/

/-- Trajectory curve obtained by solving the printed Eqs. (20)–(22) (`2 α β λ₁²`, `α β λ₁`). -/
def b1PrintedGeodesicPosCoord (α β m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ : ℝ) : Fin 4 → ℝ :=
  waveGeodesicPosCoord (fun t ↦ 2 * b1AntiderivG α β t) m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ

theorem b1PrintedGeodesicPosCoord_mem_b1Domain (α β m lam₁ lam₂ lam₃ c₁ c₂ c₃ : ℝ)
    (hm : 0 < m) (hlam₁ : 0 < lam₁) (hlam₃ : 0 < lam₃) (hc₃ : |α| ≤ -2 * lam₁ * c₃) (τ : ℝ) :
    b1PrintedGeodesicPosCoord α β m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ ∈ b1Domain α :=
  waveGeodesicPosCoord_mem_b1Domain (fun t ↦ 2 * b1AntiderivG α β t) m lam₁ lam₂ lam₃ c₁ c₂ c₃
    hm hlam₁ hlam₃ hc₃ τ

/-- Curve on `b1Domain α` solving printed Eqs. (20)–(22) on `τ < 0`. -/
def b1PrintedGeodesicPos (α β m lam₁ lam₂ lam₃ c₁ c₂ c₃ : ℝ)
    (hm : 0 < m) (hlam₁ : 0 < lam₁) (hlam₃ : 0 < lam₃) (hc₃ : |α| ≤ -2 * lam₁ * c₃) (τ : ℝ) :
    b1Domain α :=
  ⟨b1PrintedGeodesicPosCoord α β m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ,
    b1PrintedGeodesicPosCoord_mem_b1Domain α β m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁ hlam₃ hc₃ τ⟩

@[simp] theorem b1PrintedGeodesicPos_coe (α β m lam₁ lam₂ lam₃ c₁ c₂ c₃ : ℝ)
    (hm : 0 < m) (hlam₁ : 0 < lam₁) (hlam₃ : 0 < lam₃) (hc₃ : |α| ≤ -2 * lam₁ * c₃) (τ : ℝ) :
    (b1PrintedGeodesicPos α β m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁ hlam₃ hc₃ τ : Fin 4 → ℝ) =
      b1PrintedGeodesicPosCoord α β m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ := by
  rw [b1PrintedGeodesicPos]

/-- On `τ < 0`, `b1PrintedGeodesicPos` satisfies the printed Eqs. (20)–(22) verbatim. -/
theorem b1PrintedGeodesicPos_satisfies_printed_eqs (α β m lam₁ lam₂ lam₃ c₁ c₂ c₃ : ℝ)
    (hm : 0 < m) (hlam₁ : 0 < lam₁) (hlam₃ : 0 < lam₃) (hc₃ : |α| ≤ -2 * lam₁ * c₃)
    {τ : ℝ} (hτ : τ < 0) :
    let x := (b1PrintedGeodesicPos α β m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁ hlam₃ hc₃ τ :
      Fin 4 → ℝ)
    lam₂ ^ 2 * (x 0 - α) ^ β * (x 0 + α) ^ (-β) / (2 * α * β * lam₁ ^ 2) -
        lam₃ * x 0 / (2 * lam₁ ^ 2) + x 1 + c₁ = 0 ∧
      -lam₂ * (x 0 - α) ^ β * (x 0 + α) ^ (-β) / (α * β * lam₁) + x 2 + c₂ = 0 ∧
      x 0 / (2 * lam₁) - (x 3) ^ 2 / (2 * (m + Real.sqrt (m ^ 2 - lam₃ * (x 3) ^ 2))) + c₃ = 0 := by
  intro x
  have hhj := waveGeodesicPosCoord_satisfies_hj_eqs (fun t ↦ 2 * b1AntiderivG α β t)
    m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ hm hlam₁.ne' hlam₃ hτ
  refine ⟨?_, ?_, hhj.2.2.2⟩
  · have he1 := hhj.2.1
    change -(lam₃ * x 0 - lam₂ ^ 2 * (2 * b1AntiderivG α β (x 0))) / (2 * lam₁ ^ 2) + x 1 + c₁ = 0
      at he1
    rw [b1AntiderivG_apply] at he1
    linear_combination he1
  · have he2 := hhj.2.2.1
    change -(lam₂ * (2 * b1AntiderivG α β (x 0))) / lam₁ + x 2 + c₂ = 0 at he2
    rw [b1AntiderivG_apply] at he2
    linear_combination he2

/-- Exact squared speed `1 + 2 (x³)² λ₂² / (m² f(x⁰))` along `b1PrintedGeodesicPos` on
`b1Metric α β`. -/
theorem b1Metric_b1PrintedGeodesicPos_speed {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (m lam₁ lam₂ lam₃ c₁ c₂ c₃ : ℝ)
    (hm : 0 < m) (hlam₁ : 0 < lam₁) (hlam₃ : 0 < lam₃) (hc₃ : |α| ≤ -2 * lam₁ * c₃) (τ : ℝ) :
    let γ := b1PrintedGeodesicPos α β m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁ hlam₃ hc₃
    b1Metric α β (γ τ) (curveVelocity 𝓘(ℝ, Fin 4 → ℝ) γ τ)
        (curveVelocity 𝓘(ℝ, Fin 4 → ℝ) γ τ) =
      1 + 2 * ((γ τ : Fin 4 → ℝ) 3) ^ 2 * lam₂ ^ 2 /
        (m ^ 2 * b1Profile α β ((γ τ : Fin 4 → ℝ) 0)) := by
  intro γ
  let γc := waveGeodesicPosCoord (fun t ↦ 2 * b1AntiderivG α β t) m lam₁ lam₂ lam₃ c₁ c₂ c₃
  have hcoe : (γ τ : Fin 4 → ℝ) = γc τ := by
    rw [b1PrintedGeodesicPos_coe, b1PrintedGeodesicPosCoord]
  have hx0 : |α| < γc τ 0 := by rw [← hcoe]; exact (mem_b1Domain.mp (γ τ).2).1
  have hG2 : HasDerivAt (fun t ↦ 2 * b1AntiderivG α β t)
      (1 / (b1Profile α β (γc τ 0) / 2)) (γc τ 0) := by
    refine ((hasDerivAt_b1AntiderivG hα hβ hx0).const_mul 2).congr_deriv ?_
    ring
  have hd := hasDerivAt_waveGeodesicPosCoord (G := fun t ↦ 2 * b1AntiderivG α β t)
    (f := fun t ↦ b1Profile α β t / 2) m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ hm hlam₁.ne' hlam₃ hG2
  have hvel : curveVelocity 𝓘(ℝ, Fin 4 → ℝ) γ τ =
      ![(γc τ 3) ^ 2 * lam₁ / m,
        (γc τ 3) ^ 2 * ((lam₃ - lam₂ ^ 2 / (b1Profile α β (γc τ 0) / 2)) / (2 * lam₁)) / m,
        (γc τ 3) ^ 2 * lam₂ / (m * (b1Profile α β (γc τ 0) / 2)),
        -m * Real.sinh τ / (Real.sqrt lam₃ * Real.cosh τ ^ 2)] := by
    rw [← curveVelocityWithin_univ]
    exact curveVelocityWithin_open_eq isOpen_univ (mem_univ τ) hd
  rw [hvel, b1Metric_apply_profile, hcoe]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hsq : Real.sqrt lam₃ ≠ 0 := (Real.sqrt_pos.mpr hlam₃).ne'
  have hsq2 : Real.sqrt lam₃ ^ 2 = lam₃ := Real.sq_sqrt hlam₃.le
  have hcp : Real.cosh τ ≠ 0 := (Real.cosh_pos τ).ne'
  have hsh : Real.sinh τ ^ 2 = Real.cosh τ ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq τ]
  have hfne : b1Profile α β (γc τ 0) ≠ 0 := (b1Profile_pos hx0).ne'
  dsimp only [γc]
  rw [waveGeodesicPosCoord_three]
  field_simp [hm.ne', hlam₁.ne', hlam₃.ne', hsq, hcp, hfne]
  rw [hsq2, hsh]; ring

/-- **Genuine-carrier counterexample to printed Eqs. (20)–(21)**: on `b1Metric 1 (1/2)` with
`(m, λ₁, λ₂, λ₃, c₁, c₂, c₃) = (1, 1, 1, 1, 0, 0, -1)`, `b1PrintedGeodesicPos` satisfies printed
Eqs. (20)–(22) for all `τ < 0`, yet fails unit proper-time speed AND is not a Levi-Civita
geodesic on `Iio 0`. -/
theorem b1_printed_eq20_21_counterexample :
    let α : ℝ := 1
    let β : ℝ := 1 / 2
    let γ := b1PrintedGeodesicPos α β 1 1 1 1 0 0 (-1) one_pos one_pos one_pos
      (by norm_num [α])
    α ≠ 0 ∧ -1 < β ∧ β < 1 ∧
      (∀ τ < 0,
        let x := (γ τ : Fin 4 → ℝ)
        1 ^ 2 * (x 0 - α) ^ β * (x 0 + α) ^ (-β) / (2 * α * β * 1 ^ 2) -
            1 * x 0 / (2 * 1 ^ 2) + x 1 + 0 = 0 ∧
          -1 * (x 0 - α) ^ β * (x 0 + α) ^ (-β) / (α * β * 1) + x 2 + 0 = 0 ∧
          x 0 / (2 * 1) -
            (x 3) ^ 2 / (2 * (1 + Real.sqrt (1 ^ 2 - 1 * (x 3) ^ 2))) + (-1) = 0) ∧
      b1Metric α β (γ (-1)) (curveVelocity 𝓘(ℝ, Fin 4 → ℝ) γ (-1))
        (curveVelocity 𝓘(ℝ, Fin 4 → ℝ) γ (-1)) ≠ 1 ∧
      ¬ (b1Metric α β).IsPseudoGeodesicCurveOn γ (Iio 0) := by
  intro α β γ
  have hspeed := fun τ ↦ b1Metric_b1PrintedGeodesicPos_speed (α := α) (β := β) (by norm_num [α])
    (by norm_num [β]) 1 1 1 1 0 0 (-1) one_pos one_pos one_pos (by norm_num [α]) τ
  refine ⟨by norm_num [α], by norm_num [β], by norm_num [β],
    fun τ hτ ↦ b1PrintedGeodesicPos_satisfies_printed_eqs α β 1 1 1 1 0 0 (-1)
      one_pos one_pos one_pos (by norm_num [α]) hτ, ?_, ?_⟩
  · rw [hspeed (-1)]
    have hx0 : |α| < (γ (-1) : Fin 4 → ℝ) 0 := (mem_b1Domain.mp (γ (-1)).2).1
    have hpos : 0 < 2 * ((γ (-1) : Fin 4 → ℝ) 3) ^ 2 * (1 : ℝ) ^ 2 /
        ((1 : ℝ) ^ 2 * b1Profile α β ((γ (-1) : Fin 4 → ℝ) 0)) := by
      have hx3 : (γ (-1) : Fin 4 → ℝ) 3 ≠ 0 := (mem_b1Domain.mp (γ (-1)).2).2
      exact div_pos (mul_pos (mul_pos two_pos (sq_pos_of_ne_zero hx3)) (by norm_num))
        (mul_pos (by norm_num) (b1Profile_pos hx0))
    linarith
  · intro hgeo
    have heq := hgeo.apply_curveVelocityWithin_eq_of_isPreconnected isPreconnected_Iio
      (show (-100 : ℝ) ∈ Iio 0 by norm_num) (show (-1 : ℝ) ∈ Iio 0 by norm_num)
    rw [curveVelocityWithin_of_mem_nhds (isOpen_Iio.mem_nhds (by norm_num : (-100 : ℝ) < 0)),
      curveVelocityWithin_of_mem_nhds (isOpen_Iio.mem_nhds (by norm_num : (-1 : ℝ) < 0)),
      hspeed (-100), hspeed (-1)] at heq
    have hx0_bounds : ∀ τ : ℝ, 2 < (γ τ : Fin 4 → ℝ) 0 ∧ (γ τ : Fin 4 → ℝ) 0 < 4 := fun τ ↦ by
      have hm := waveGeodesicPosCoord_x0_mem_Ioo (fun t ↦ 2 * b1AntiderivG α β t)
        1 1 1 1 0 0 (-1) one_pos one_pos one_pos τ
      rw [b1PrintedGeodesicPos_coe, b1PrintedGeodesicPosCoord]
      rw [waveGeodesicPosCoord_zero] at hm ⊢
      norm_num at hm
      constructor <;> linarith
    have hx3_val : ∀ τ : ℝ, (γ τ : Fin 4 → ℝ) 3 = 1 / Real.cosh τ := fun τ ↦ by
      simp [γ, b1PrintedGeodesicPos_coe, b1PrintedGeodesicPosCoord, waveGeodesicPosCoord_three]
    have hf_ge1 : 1 ≤ b1Profile α β ((γ (-100) : Fin 4 → ℝ) 0) := by
      have h2 := (hx0_bounds (-100)).1
      rw [b1Profile_apply]
      have h1 : (1 : ℝ) ≤ ((γ (-100) : Fin 4 → ℝ) 0 - 1) ^ (1 - β) :=
        Real.one_le_rpow (by linarith) (by norm_num [β])
      have h3 : (1 : ℝ) ≤ ((γ (-100) : Fin 4 → ℝ) 0 + 1) ^ (1 + β) :=
        Real.one_le_rpow (by linarith) (by norm_num [β])
      nlinarith
    have hf_le54 : b1Profile α β ((γ (-1) : Fin 4 → ℝ) 0) ≤ 54 := by
      have h4 := (hx0_bounds (-1)).2
      have h2 := (hx0_bounds (-1)).1
      rw [b1Profile_apply]
      have h1 : ((γ (-1) : Fin 4 → ℝ) 0 - 1) ^ (1 - β) ≤ 2 := by
        calc ((γ (-1) : Fin 4 → ℝ) 0 - 1) ^ (1 - β)
            ≤ (4 : ℝ) ^ (1 - β) := Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num [β])
          _ = 2 := by norm_num [β, show (4 : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt 4 from
              (Real.sqrt_eq_rpow 4).symm, show (4 : ℝ) = 2 ^ 2 by norm_num]
      have h3 : ((γ (-1) : Fin 4 → ℝ) 0 + 1) ^ (1 + β) ≤ 27 := by
        calc ((γ (-1) : Fin 4 → ℝ) 0 + 1) ^ (1 + β)
            ≤ (9 : ℝ) ^ (1 + β) := Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num [β])
          _ = 27 := by
            rw [show 1 + β = 1 + (1 / 2 : ℝ) by norm_num [β], Real.rpow_add (by norm_num),
              Real.rpow_one, ← Real.sqrt_eq_rpow, show (9 : ℝ) = 3 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)]
            norm_num
      have hp1 : 0 ≤ ((γ (-1) : Fin 4 → ℝ) 0 - 1) ^ (1 - β) :=
        Real.rpow_nonneg (by linarith) _
      nlinarith
    have hcosh1 : Real.cosh (-1) ^ 2 ≤ 25 / 4 := by
      have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
      have hqm1 : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
        have hm := mul_le_mul hhalf hhalf (by norm_num) (Real.exp_pos (-1 / 2 : ℝ)).le
        rw [← Real.exp_add, show (-1 / 2 : ℝ) + (-1 / 2) = -1 by ring] at hm
        linarith
      have hexp1 : Real.exp 1 ≤ 4 := by
        rw [show (1 : ℝ) = -(-1) by ring, Real.exp_neg]
        exact (inv_le_iff_one_le_mul₀ (Real.exp_pos (-1 : ℝ))).mpr (by linarith)
      have hexpm1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      have hc : Real.cosh (-1) ≤ 5 / 2 := by
        rw [Real.cosh_eq, neg_neg]
        linarith
      have hcp := Real.cosh_pos (-1 : ℝ)
      nlinarith
    have hcosh100 : 2500 < Real.cosh (-100) ^ 2 := by
      have hexp100 : 101 ≤ Real.exp 100 := by linarith [Real.add_one_le_exp (100 : ℝ)]
      have hc : 50.5 ≤ Real.cosh (-100) := by
        rw [Real.cosh_eq, neg_neg]
        linarith [Real.exp_pos (-100 : ℝ)]
      nlinarith
    have h100_lt : 2 * ((γ (-100) : Fin 4 → ℝ) 3) ^ 2 * 1 ^ 2 /
        (1 ^ 2 * b1Profile α β ((γ (-100) : Fin 4 → ℝ) 0)) < 1 / 1200 := by
      rw [hx3_val (-100), div_pow, one_pow]
      have hden_pos : 0 < Real.cosh (-100) ^ 2 * b1Profile α β ((γ (-100) : Fin 4 → ℝ) 0) :=
        mul_pos (sq_pos_of_ne_zero (Real.cosh_pos _).ne') (by linarith)
      have hden_gt : 2500 < Real.cosh (-100) ^ 2 * b1Profile α β ((γ (-100) : Fin 4 → ℝ) 0) := by
        nlinarith [sq_pos_of_ne_zero (Real.cosh_pos (-100 : ℝ)).ne']
      rw [show 2 * (1 / Real.cosh (-100) ^ 2) * 1 /
            (1 * b1Profile α β ((γ (-100) : Fin 4 → ℝ) 0)) =
          2 / (Real.cosh (-100) ^ 2 * b1Profile α β ((γ (-100) : Fin 4 → ℝ) 0)) by ring]
      rw [div_lt_div_iff₀ hden_pos (by norm_num)]
      linarith
    have h1_gt : (1 / 175 : ℝ) < 2 * ((γ (-1) : Fin 4 → ℝ) 3) ^ 2 * 1 ^ 2 /
        (1 ^ 2 * b1Profile α β ((γ (-1) : Fin 4 → ℝ) 0)) := by
      rw [hx3_val (-1), div_pow, one_pow]
      have hf1_pos : 0 < b1Profile α β ((γ (-1) : Fin 4 → ℝ) 0) :=
        b1Profile_pos (mem_b1Domain.mp (γ (-1)).2).1
      have hden_pos : 0 < Real.cosh (-1) ^ 2 * b1Profile α β ((γ (-1) : Fin 4 → ℝ) 0) :=
        mul_pos (sq_pos_of_ne_zero (Real.cosh_pos _).ne') hf1_pos
      have hden_lt : Real.cosh (-1) ^ 2 * b1Profile α β ((γ (-1) : Fin 4 → ℝ) 0) < 350 := by
        nlinarith [sq_pos_of_ne_zero (Real.cosh_pos (-1 : ℝ)).ne']
      rw [show 2 * (1 / Real.cosh (-1) ^ 2) * 1 /
            (1 * b1Profile α β ((γ (-1) : Fin 4 → ℝ) 0)) =
          2 / (Real.cosh (-1) ^ 2 * b1Profile α β ((γ (-1) : Fin 4 → ℝ) 0)) by ring]
      rw [div_lt_div_iff₀ (by norm_num) hden_pos]
      linarith
    linarith

/-! ### 3. Unbounded-Regime (`λ₃ < 0`) Geodesics -/

/-- Unbounded-regime proper-time geodesic coordinates for model B1 (`α β ≠ 0`, `λ₃ < 0`, `τ < 0`).
-/
def b1GeodesicNegCoord (α β m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ : ℝ) : Fin 4 → ℝ :=
  waveGeodesicNegCoord (b1AntiderivG α β) m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ

theorem b1GeodesicNegCoord_def (α β m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ : ℝ) :
    b1GeodesicNegCoord α β m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ =
      waveGeodesicNegCoord (b1AntiderivG α β) m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ := by
  rw [b1GeodesicNegCoord]

theorem b1GeodesicNegCoord_mem_b1Domain (α β m lam₁ lam₂ lam₃ c₁ c₂ c₃ : ℝ)
    (hm : 0 < m) (hlam₁ : 0 < lam₁) (hlam₃ : lam₃ < 0) (hc₃ : |α| ≤ -2 * lam₁ * c₃)
    {τ : ℝ} (hτ : τ < 0) :
    b1GeodesicNegCoord α β m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ ∈ b1Domain α :=
  waveGeodesicNegCoord_mem_b1Domain (b1AntiderivG α β) m lam₁ lam₂ lam₃ c₁ c₂ c₃
    hm hlam₁ hlam₃ hc₃ hτ

/-- Unbounded-regime (`λ₃ < 0`) geodesic curve `γ : ℝ → b1Domain α` (valid on `Iio 0`). -/
def b1GeodesicNeg (α β m lam₁ lam₂ lam₃ c₁ c₂ c₃ : ℝ)
    (hm : 0 < m) (hlam₁ : 0 < lam₁) (hlam₃ : lam₃ < 0) (hc₃ : |α| ≤ -2 * lam₁ * c₃)
    (τ : ℝ) : b1Domain α :=
  if hτ : τ < 0 then
    ⟨b1GeodesicNegCoord α β m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ,
      b1GeodesicNegCoord_mem_b1Domain α β m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁ hlam₃ hc₃ hτ⟩
  else
    ⟨b1GeodesicNegCoord α β m lam₁ lam₂ lam₃ c₁ c₂ c₃ (-1),
      b1GeodesicNegCoord_mem_b1Domain α β m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁ hlam₃ hc₃
        (by norm_num)⟩

theorem b1GeodesicNeg_coe_of_neg (α β m lam₁ lam₂ lam₃ c₁ c₂ c₃ : ℝ)
    (hm : 0 < m) (hlam₁ : 0 < lam₁) (hlam₃ : lam₃ < 0) (hc₃ : |α| ≤ -2 * lam₁ * c₃)
    {τ : ℝ} (hτ : τ < 0) :
    (b1GeodesicNeg α β m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁ hlam₃ hc₃ τ : Fin 4 → ℝ) =
      b1GeodesicNegCoord α β m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ := by
  simp [b1GeodesicNeg, hτ]

/-- On `τ < 0` with `λ₃ < 0` and `α β ≠ 0`, `b1GeodesicNeg` satisfies all three repaired
Hamilton–Jacobi trajectory equations and is a unit-speed Levi-Civita geodesic of `b1Metric α β`
on `Iio 0`. -/
theorem isPseudoGeodesicCurveOn_b1GeodesicNeg {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (m lam₁ lam₂ lam₃ c₁ c₂ c₃ : ℝ)
    (hm : 0 < m) (hlam₁ : 0 < lam₁) (hlam₃ : lam₃ < 0) (hc₃ : |α| ≤ -2 * lam₁ * c₃) :
    let γ := b1GeodesicNeg α β m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁ hlam₃ hc₃
    (∀ τ < 0,
        let x := (γ τ : Fin 4 → ℝ)
        lam₂ ^ 2 * (x 0 - α) ^ β * (x 0 + α) ^ (-β) / (4 * α * β * lam₁ ^ 2) -
            lam₃ * x 0 / (2 * lam₁ ^ 2) + x 1 + c₁ = 0 ∧
          -lam₂ * (x 0 - α) ^ β * (x 0 + α) ^ (-β) / (2 * α * β * lam₁) + x 2 + c₂ = 0 ∧
          x 0 / (2 * lam₁) -
            (x 3) ^ 2 / (2 * (m + Real.sqrt (m ^ 2 - lam₃ * (x 3) ^ 2))) + c₃ = 0) ∧
      (b1Metric α β).IsPseudoGeodesicCurveOn γ (Iio 0) ∧
      ∀ τ ∈ Iio (0 : ℝ),
        b1Metric α β (γ τ) (curveVelocityWithin 𝓘(ℝ, Fin 4 → ℝ) γ (Iio 0) τ)
          (curveVelocityWithin 𝓘(ℝ, Fin 4 → ℝ) γ (Iio 0) τ) = 1 := by
  have hgeo := isPseudoGeodesicCurveOn_waveGeodesicNeg isOpen_Ioi (f := b1Profile α β)
    (G := b1AntiderivG α β)
    (fun _ hx ↦ contDiffAt_b1Profile (mem_b1Domain.mp hx).1)
    (fun _ hx ↦ b1Profile_pos (mem_b1Domain.mp hx).1)
    (fun _ hx ↦ (mem_b1Domain.mp hx).2)
    ((contDiffOn_b1AntiderivG α β).of_le (by simp))
    (fun _ ht ↦ hasDerivAt_b1AntiderivG hα hβ ht)
    m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁.ne' hlam₃
    (fun τ hτ ↦ b1GeodesicNegCoord_mem_b1Domain α β m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁ hlam₃ hc₃ hτ)
    (fun τ hτ ↦ (mem_b1Domain.mp
      (b1GeodesicNegCoord_mem_b1Domain α β m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁ hlam₃ hc₃ hτ)).1)
  refine ⟨fun τ hτ ↦ ?_, ?_, ?_⟩
  · rcases hgeo.1 τ hτ with ⟨he1, he2, he3⟩
    rw [b1GeodesicNeg_coe_of_neg α β m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁ hlam₃ hc₃ hτ,
      b1GeodesicNegCoord_def]
    exact ⟨hj_eq1_of_b1 he1, hj_eq2_of_b1 he2, he3⟩
  · rw [b1Metric_def]; exact hgeo.2.1
  · intro τ hτ; rw [b1Metric_def]; exact hgeo.2.2 τ hτ

/-- Infinite radial escape `x³(τ) → +∞` as `τ → 0⁻` in the unbounded regime `λ₃ < 0`. -/
theorem tendsto_b1GeodesicNeg_x3_atTop (α β m lam₁ lam₂ lam₃ c₁ c₂ c₃ : ℝ)
    (hm : 0 < m) (hlam₁ : 0 < lam₁) (hlam₃ : lam₃ < 0) (hc₃ : |α| ≤ -2 * lam₁ * c₃) :
    Tendsto
      (fun τ ↦ (b1GeodesicNeg α β m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁ hlam₃ hc₃ τ : Fin 4 → ℝ) 3)
      (𝓝[<] 0) atTop := by
  have ht := tendsto_waveGeodesicNegCoord_x3_atTop (b1AntiderivG α β) m lam₁ lam₂ lam₃ c₁ c₂ c₃
    hm hlam₃
  refine ht.congr' (eventually_nhdsWithin_of_forall fun τ (hτ : τ < 0) ↦ ?_)
  dsimp only
  rw [b1GeodesicNeg_coe_of_neg α β m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁ hlam₃ hc₃ hτ,
    b1GeodesicNegCoord_def]

/-! ### 4. Turning Points (`λ₃ > 0`), Counterexamples, and Curvature Singularities -/

/-- Radial turning-point bound `0 < |x³(τ)| ≤ m / √λ₃` attaining `m / √λ₃` at `τ = 0`. -/
theorem b1GeodesicPos_x3_bounds (α β m lam₁ lam₂ lam₃ c₁ c₂ c₃ : ℝ)
    (hm : 0 < m) (hlam₁ : 0 < lam₁) (hlam₃ : 0 < lam₃) (hc₃ : |α| ≤ -2 * lam₁ * c₃) :
    let γ := b1GeodesicPos α β m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁ hlam₃ hc₃
    (∀ τ : ℝ, 0 < |(γ τ : Fin 4 → ℝ) 3| ∧ |(γ τ : Fin 4 → ℝ) 3| ≤ m / Real.sqrt lam₃) ∧
      (γ 0 : Fin 4 → ℝ) 3 = m / Real.sqrt lam₃ :=
  waveGeodesicPosCoord_abs_x3_bounds (b1AntiderivG α β) m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₃

/-- Exact open range `(-2 λ₁ c₃, -2 λ₁ c₃ + 2 λ₁ m / λ₃)` of `x⁰(τ)` along `b1GeodesicPos`. -/
theorem b1GeodesicPos_x0_mem_Ioo (α β m lam₁ lam₂ lam₃ c₁ c₂ c₃ : ℝ)
    (hm : 0 < m) (hlam₁ : 0 < lam₁) (hlam₃ : 0 < lam₃) (hc₃ : |α| ≤ -2 * lam₁ * c₃) (τ : ℝ) :
    (b1GeodesicPos α β m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁ hlam₃ hc₃ τ : Fin 4 → ℝ) 0 ∈
      Ioo (-2 * lam₁ * c₃) (-2 * lam₁ * c₃ + 2 * lam₁ * m / lam₃) :=
  waveGeodesicPosCoord_x0_mem_Ioo (b1AntiderivG α β) m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁ hlam₃ τ

/-- Along `b1GeodesicPos` (`α β ≠ 0`), `x⁰` has no turning point (`ẋ⁰(τ) ≠ 0`), `x³` has its unique
turning point at `τ = 0`, and `x¹` has a turning point iff
`λ₂² ((x⁰ - α)/(x⁰ + α))^β = λ₃ ((x⁰)² - α²)`. -/
theorem b1GeodesicPos_turning_points {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (m lam₁ lam₂ lam₃ c₁ c₂ c₃ : ℝ)
    (hm : 0 < m) (hlam₁ : 0 < lam₁) (hlam₃ : 0 < lam₃) (hc₃ : |α| ≤ -2 * lam₁ * c₃) (τ : ℝ) :
    let γ := b1GeodesicPos α β m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁ hlam₃ hc₃
    deriv (fun t ↦ (γ t : Fin 4 → ℝ) 0) τ ≠ 0 ∧
      (deriv (fun t ↦ (γ t : Fin 4 → ℝ) 1) τ = 0 ↔
        lam₂ ^ 2 * (((γ τ : Fin 4 → ℝ) 0 - α) / ((γ τ : Fin 4 → ℝ) 0 + α)) ^ β =
          lam₃ * (((γ τ : Fin 4 → ℝ) 0) ^ 2 - α ^ 2)) ∧
      (deriv (fun t ↦ (γ t : Fin 4 → ℝ) 3) τ = 0 ↔ τ = 0) := by
  intro γ
  have hx0 : |α| < b1GeodesicPosCoord α β m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ 0 :=
    (mem_b1Domain.mp
      (b1GeodesicPosCoord_mem_b1Domain α β m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁ hlam₃ hc₃ τ)).1
  have htp := waveGeodesicPosCoord_turning_points (G := b1AntiderivG α β) (f := b1Profile α β)
    m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ hm hlam₁.ne' hlam₃ (b1Profile_pos hx0)
    (hasDerivAt_b1AntiderivG hα hβ hx0)
  simp only [b1Profile_apply] at htp
  have hcoe (i : Fin 4) : (fun t ↦ (γ t : Fin 4 → ℝ) i) =
      fun t ↦ waveGeodesicPosCoord (b1AntiderivG α β) m lam₁ lam₂ lam₃ c₁ c₂ c₃ t i :=
    funext fun t ↦ by rw [b1GeodesicPos_coe, b1GeodesicPosCoord_def]
  have hτ0 : waveGeodesicPosCoord (b1AntiderivG α β) m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ 0 =
      (γ τ : Fin 4 → ℝ) 0 := by rw [← b1GeodesicPosCoord_def, ← b1GeodesicPos_coe]
  rw [hτ0] at htp
  rw [hcoe 0, hcoe 1, hcoe 3]
  refine ⟨htp.1, ?_, htp.2.2⟩
  have hsub : 0 < (γ τ : Fin 4 → ℝ) 0 - α := b1Domain_x0_sub_pos (γ τ).2
  have hadd : 0 < (γ τ : Fin 4 → ℝ) 0 + α := b1Domain_x0_add_pos (γ τ).2
  have hpow : (((γ τ : Fin 4 → ℝ) 0 - α) / ((γ τ : Fin 4 → ℝ) 0 + α)) ^ β =
      ((γ τ : Fin 4 → ℝ) 0 - α) ^ β / ((γ τ : Fin 4 → ℝ) 0 + α) ^ β :=
    Real.div_rpow hsub.le hadd.le β
  have h1m : ((γ τ : Fin 4 → ℝ) 0 - α) ^ (1 - β) =
      ((γ τ : Fin 4 → ℝ) 0 - α) / ((γ τ : Fin 4 → ℝ) 0 - α) ^ β := by
    rw [Real.rpow_sub hsub, Real.rpow_one]
  have h1p : ((γ τ : Fin 4 → ℝ) 0 + α) ^ (1 + β) =
      ((γ τ : Fin 4 → ℝ) 0 + α) * ((γ τ : Fin 4 → ℝ) 0 + α) ^ β := by
    rw [Real.rpow_add hadd, Real.rpow_one]
  have hb1 : ((γ τ : Fin 4 → ℝ) 0 - α) ^ β ≠ 0 := (Real.rpow_pos_of_pos hsub β).ne'
  have hb2 : ((γ τ : Fin 4 → ℝ) 0 + α) ^ β ≠ 0 := (Real.rpow_pos_of_pos hadd β).ne'
  have heq : lam₂ ^ 2 = lam₃ * (((γ τ : Fin 4 → ℝ) 0 - α) ^ (1 - β) *
        ((γ τ : Fin 4 → ℝ) 0 + α) ^ (1 + β)) ↔
      lam₂ ^ 2 * (((γ τ : Fin 4 → ℝ) 0 - α) / ((γ τ : Fin 4 → ℝ) 0 + α)) ^ β =
        lam₃ * (((γ τ : Fin 4 → ℝ) 0) ^ 2 - α ^ 2) := by
    rw [hpow, h1m, h1p]
    constructor <;> intro h
    · rw [h]; field_simp [hb1, hb2]; ring
    · field_simp [hb1, hb2] at h
      have hmul : lam₂ ^ 2 * ((γ τ : Fin 4 → ℝ) 0 - α) ^ β =
          lam₃ * (((γ τ : Fin 4 → ℝ) 0) ^ 2 - α ^ 2) * ((γ τ : Fin 4 → ℝ) 0 + α) ^ β := by
        linarith
      calc lam₂ ^ 2
          = (lam₂ ^ 2 * ((γ τ : Fin 4 → ℝ) 0 - α) ^ β) / ((γ τ : Fin 4 → ℝ) 0 - α) ^ β := by
            field_simp [hb1]
        _ = (lam₃ * (((γ τ : Fin 4 → ℝ) 0) ^ 2 - α ^ 2) * ((γ τ : Fin 4 → ℝ) 0 + α) ^ β) /
            ((γ τ : Fin 4 → ℝ) 0 - α) ^ β := by rw [hmul]
        _ = lam₃ * ((((γ τ : Fin 4 → ℝ) 0 - α) / ((γ τ : Fin 4 → ℝ) 0 - α) ^ β) *
            (((γ τ : Fin 4 → ℝ) 0 + α) * ((γ τ : Fin 4 → ℝ) 0 + α) ^ β)) := by
            field_simp [hb1]; ring
  exact htp.2.1.trans heq

/-- Along `b1GeodesicPosZero` (`α ≠ 0`, `β = 0`), `x⁰` has no turning point (`ẋ⁰(τ) ≠ 0`),
`x³` has its unique turning point at `τ = 0`, and `x¹` has a turning point iff
`λ₂² = λ₃ ((x⁰)² - α²)`. -/
theorem b1GeodesicPosZero_turning_points {α : ℝ} (hα : α ≠ 0)
    (m lam₁ lam₂ lam₃ c₁ c₂ c₃ : ℝ)
    (hm : 0 < m) (hlam₁ : 0 < lam₁) (hlam₃ : 0 < lam₃) (hc₃ : |α| ≤ -2 * lam₁ * c₃) (τ : ℝ) :
    let γ := b1GeodesicPosZero α m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁ hlam₃ hc₃
    deriv (fun t ↦ (γ t : Fin 4 → ℝ) 0) τ ≠ 0 ∧
      (deriv (fun t ↦ (γ t : Fin 4 → ℝ) 1) τ = 0 ↔
        lam₂ ^ 2 = lam₃ * (((γ τ : Fin 4 → ℝ) 0) ^ 2 - α ^ 2)) ∧
      (deriv (fun t ↦ (γ t : Fin 4 → ℝ) 3) τ = 0 ↔ τ = 0) := by
  intro γ
  have hx0 : |α| < b1GeodesicPosZeroCoord α m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ 0 :=
    (mem_b1Domain.mp
      (b1GeodesicPosZeroCoord_mem_b1Domain α m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁ hlam₃ hc₃ τ)).1
  have htp := waveGeodesicPosCoord_turning_points (G := b1AntiderivGZero α) (f := b1Profile α 0)
    m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ hm hlam₁.ne' hlam₃ (b1Profile_pos hx0)
    (hasDerivAt_b1AntiderivGZero hα hx0)
  dsimp only at htp
  rw [b1Profile_eq_of_beta_eq_zero] at htp
  have hcoe (i : Fin 4) : (fun t ↦ (γ t : Fin 4 → ℝ) i) =
      fun t ↦ waveGeodesicPosCoord (b1AntiderivGZero α) m lam₁ lam₂ lam₃ c₁ c₂ c₃ t i :=
    funext fun t ↦ by rw [b1GeodesicPosZero_coe, b1GeodesicPosZeroCoord_def]
  have hτ0 : waveGeodesicPosCoord (b1AntiderivGZero α) m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ 0 =
      (γ τ : Fin 4 → ℝ) 0 := by rw [← b1GeodesicPosZeroCoord_def, ← b1GeodesicPosZero_coe]
  rw [hτ0] at htp
  rw [hcoe 0, hcoe 1, hcoe 3]
  exact htp

/-- For `β = 0` and `α ≠ 0`, the `x¹` turning-point condition `ẋ¹(τ) = 0` holds if and only if
`x⁰(τ) = √(α² + λ₂² / λ₃)`. -/
theorem b1GeodesicPosZero_x1_turning_point_iff {α : ℝ} (hα : α ≠ 0)
    (m lam₁ lam₂ lam₃ c₁ c₂ c₃ : ℝ)
    (hm : 0 < m) (hlam₁ : 0 < lam₁) (hlam₃ : 0 < lam₃) (hc₃ : |α| ≤ -2 * lam₁ * c₃)
    (τ : ℝ) :
    let γ := b1GeodesicPosZero α m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁ hlam₃ hc₃
    deriv (fun t ↦ (γ t : Fin 4 → ℝ) 1) τ = 0 ↔
      (γ τ : Fin 4 → ℝ) 0 = Real.sqrt (α ^ 2 + lam₂ ^ 2 / lam₃) := by
  intro γ
  rw [(b1GeodesicPosZero_turning_points hα m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁ hlam₃ hc₃ τ).2.1]
  have hx0_nonneg : 0 ≤ (γ τ : Fin 4 → ℝ) 0 :=
    le_trans (abs_nonneg α) (mem_b1Domain.mp (γ τ).2).1.le
  have hnonneg : 0 ≤ α ^ 2 + lam₂ ^ 2 / lam₃ := by positivity
  constructor
  · intro h
    have hsum : α ^ 2 + lam₂ ^ 2 / lam₃ = ((γ τ : Fin 4 → ℝ) 0) ^ 2 := by
      rw [h]
      field_simp [hlam₃.ne']
      ring
    rw [hsum, Real.sqrt_sq hx0_nonneg]
  · intro h
    have hsq : ((γ τ : Fin 4 → ℝ) 0) ^ 2 = α ^ 2 + lam₂ ^ 2 / lam₃ := by
      rw [h, Real.sq_sqrt hnonneg]
    rw [hsq]
    field_simp [hlam₃.ne']
    ring

/-- **Genuine-carrier counterexample to lines 308–313**: on `b1Metric 3 (1/2)` with
`(m, λ₁, λ₂, λ₃, c₁, c₂, c₃) = (1, 1, 4, 1/2, 0, 0, -3/2)`, `b1GeodesicPos` is a global unit-speed
geodesic satisfying all three repaired Hamilton–Jacobi trajectory equations on `τ < 0`, and the
equation `λ₂² ((x⁰ - α)/(x⁰ + α))^β = λ₃ ((x⁰)² - α²)` holds at `τ = 0` (`x⁰(0) = 5`) and
characterizes `ẋ¹(0) = 0`, whereas `ẋ⁰(τ) ≠ 0` everywhere and `x⁰(1) > 5`. -/
theorem b1_x0_turning_point_counterexample :
    let α : ℝ := 3
    let β : ℝ := 1 / 2
    let γ := b1GeodesicPos α β 1 1 4 (1 / 2) 0 0 (-3 / 2)
      one_pos one_pos (by norm_num) (by norm_num [α])
    α ≠ 0 ∧ -1 < β ∧ β < 1 ∧
      (b1Metric α β).IsPseudoGeodesicCurveOn γ univ ∧
      (∀ τ : ℝ, b1Metric α β (γ τ) (curveVelocity 𝓘(ℝ, Fin 4 → ℝ) γ τ)
        (curveVelocity 𝓘(ℝ, Fin 4 → ℝ) γ τ) = 1) ∧
      (∀ τ < 0,
        let x := (γ τ : Fin 4 → ℝ)
        (4 : ℝ) ^ 2 * (x 0 - α) ^ β * (x 0 + α) ^ (-β) / (4 * α * β * 1 ^ 2) -
            (1 / 2 : ℝ) * x 0 / (2 * 1 ^ 2) + x 1 + 0 = 0 ∧
          -(4 : ℝ) * (x 0 - α) ^ β * (x 0 + α) ^ (-β) / (2 * α * β * 1) + x 2 + 0 = 0 ∧
          x 0 / (2 * 1) -
            (x 3) ^ 2 / (2 * (1 + Real.sqrt (1 ^ 2 - (1 / 2 : ℝ) * (x 3) ^ 2))) +
            (-3 / 2) = 0) ∧
      (γ 0 : Fin 4 → ℝ) 0 = 5 ∧
      (4 : ℝ) ^ 2 * (((γ 0 : Fin 4 → ℝ) 0 - α) / ((γ 0 : Fin 4 → ℝ) 0 + α)) ^ β =
        (1 / 2 : ℝ) * (((γ 0 : Fin 4 → ℝ) 0) ^ 2 - α ^ 2) ∧
      deriv (fun t ↦ (γ t : Fin 4 → ℝ) 1) 0 = 0 ∧
      (∀ τ : ℝ, deriv (fun t ↦ (γ t : Fin 4 → ℝ) 0) τ ≠ 0) ∧
      5 < (γ 1 : Fin 4 → ℝ) 0 := by
  intro α β γ
  have hgeo := isPseudoGeodesicCurveOn_b1GeodesicPos (α := α) (β := β) (by norm_num [α])
    (by norm_num [β]) 1 1 4 (1 / 2) 0 0 (-3 / 2) one_pos one_pos (by norm_num) (by norm_num [α])
  have hx0_0 : (γ 0 : Fin 4 → ℝ) 0 = 5 := by
    simp [γ, b1GeodesicPosCoord, waveGeodesicPosCoord_zero]; norm_num
  have heq : (4 : ℝ) ^ 2 * (((γ 0 : Fin 4 → ℝ) 0 - α) / ((γ 0 : Fin 4 → ℝ) 0 + α)) ^ β =
      (1 / 2 : ℝ) * (((γ 0 : Fin 4 → ℝ) 0) ^ 2 - α ^ 2) := by
    rw [hx0_0]
    have hpow : ((5 - α) / (5 + α)) ^ β = 1 / 2 := by
      have hq : (5 - α) / (5 + α) = (1 / 2 : ℝ) ^ 2 := by norm_num [α]
      rw [hq, ← Real.rpow_natCast (1 / 2 : ℝ) 2, ← Real.rpow_mul (by norm_num)]
      norm_num [β]
    rw [hpow]; norm_num [α]
  have htp0 := b1GeodesicPos_turning_points (α := α) (β := β) (by norm_num [α]) (by norm_num [β])
    1 1 4 (1 / 2) 0 0 (-3 / 2) one_pos one_pos (by norm_num) (by norm_num [α]) 0
  have hx0_1 : 5 < (γ 1 : Fin 4 → ℝ) 0 := by
    simp only [γ, b1GeodesicPos_coe, b1GeodesicPosCoord_def, waveGeodesicPosCoord_zero]
    have ht : 0 < Real.tanh 1 := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.mpr one_pos) (Real.cosh_pos 1)
    linarith
  refine ⟨by norm_num [α], by norm_num [β], by norm_num [β], hgeo.1, hgeo.2,
    fun τ hτ ↦ (b1GeodesicPos_satisfies_hj_eqs α β 1 1 4 (1 / 2) 0 0 (-3 / 2)
      one_pos one_pos (by norm_num) (by norm_num [α]) hτ).2,
    hx0_0, heq, htp0.2.1.mpr heq,
    fun τ ↦ (b1GeodesicPos_turning_points (by norm_num [α]) (by norm_num [β])
      1 1 4 (1 / 2) 0 0 (-3 / 2) one_pos one_pos (by norm_num) (by norm_num [α]) τ).1, hx0_1⟩

/-- **Genuine-carrier counterexample to lines 314–318 (`β = 0` bound)**: on `b1Metric 1 0` with
`(m, λ₁, λ₂, λ₃, c₁, c₂, c₃) = (2, 1, 1, 1, 0, 0, -2)`, `b1GeodesicPosZero` is a global unit-speed
geodesic satisfying all three `β = 0` Hamilton–Jacobi trajectory equations on `τ < 0`, yet
`√(α² + λ₂² / λ₃) < x⁰(τ)` for every `τ : ℝ`. -/
theorem b1_beta_zero_x0_bound_counterexample :
    let α : ℝ := 1
    let γ := b1GeodesicPosZero α 2 1 1 1 0 0 (-2) (by norm_num) one_pos one_pos
      (by norm_num [α])
    α ≠ 0 ∧
      (b1Metric α 0).IsPseudoGeodesicCurveOn γ univ ∧
      (∀ τ : ℝ, b1Metric α 0 (γ τ) (curveVelocity 𝓘(ℝ, Fin 4 → ℝ) γ τ)
        (curveVelocity 𝓘(ℝ, Fin 4 → ℝ) γ τ) = 1) ∧
      (∀ τ < 0,
        let x := (γ τ : Fin 4 → ℝ)
        (1 : ℝ) ^ 2 * Real.log ((x 0 - α) / (x 0 + α)) / (4 * α * 1 ^ 2) -
            1 * x 0 / (2 * 1 ^ 2) + x 1 + 0 = 0 ∧
          -(1 : ℝ) * Real.log ((x 0 - α) / (x 0 + α)) / (2 * α * 1) + x 2 + 0 = 0 ∧
          x 0 / (2 * 1) -
            (x 3) ^ 2 / (2 * (2 + Real.sqrt (2 ^ 2 - 1 * (x 3) ^ 2))) + (-2) = 0) ∧
      (∀ τ : ℝ, deriv (fun t ↦ (γ t : Fin 4 → ℝ) 0) τ ≠ 0) ∧
      ∀ τ : ℝ, Real.sqrt (α ^ 2 + (1 : ℝ) ^ 2 / 1) < (γ τ : Fin 4 → ℝ) 0 := by
  intro α γ
  have hgeo := isPseudoGeodesicCurveOn_b1GeodesicPosZero (α := α) (by norm_num [α])
    2 1 1 1 0 0 (-2) (by norm_num) one_pos one_pos (by norm_num [α])
  refine ⟨by norm_num [α], hgeo.1, hgeo.2,
    fun τ hτ ↦ (b1GeodesicPosZero_satisfies_hj_eqs α 2 1 1 1 0 0 (-2)
      (by norm_num) one_pos one_pos (by norm_num [α]) hτ).2,
    fun τ ↦ (b1GeodesicPosZero_turning_points (by norm_num [α]) 2 1 1 1 0 0 (-2)
      (by norm_num) one_pos one_pos (by norm_num [α]) τ).1,
    fun τ ↦ ?_⟩
  have hmem := waveGeodesicPosCoord_x0_mem_Ioo (b1AntiderivGZero α) 2 1 1 1 0 0 (-2)
    (by norm_num) one_pos one_pos τ
  have hsq : Real.sqrt (α ^ 2 + (1 : ℝ) ^ 2 / 1) < 4 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num [α]
  rw [b1GeodesicPosZero_coe, b1GeodesicPosZeroCoord_def]
  change _ ∈ Ioo _ _ at hmem
  linarith [hmem.1]

/-- Ricci singularity blowup `|R₀₀| → +∞` as `x⁰ → |α|⁺` whenever `α ≠ 0` and `β ≠ ±1`. -/
theorem b1RicciComponent_00_tendsto_atTop {α β : ℝ} (hα : α ≠ 0) (hβ1 : β ≠ 1) (hβm1 : β ≠ -1) :
    Tendsto (fun t : ℝ ↦ if ht : |α| < t then
        |b1RicciComponent α β ⟨![t, 0, 0, 1], by simp [mem_b1Domain, ht]⟩ 0 0| else 0)
      (𝓝[>] |α|) atTop := by
  have hc : 0 < α ^ 2 * |1 - β ^ 2| := by
    have hβ : 1 - β ^ 2 ≠ 0 := fun h ↦ by
      rcases mul_eq_zero.mp (show (1 - β) * (1 + β) = 0 by linarith) with h1 | h2
      · exact hβ1 (by linarith)
      · exact hβm1 (by linarith)
    exact mul_pos (sq_pos_of_ne_zero hα) (abs_pos.mpr hβ)
  have hden : Tendsto (fun t : ℝ ↦ (t ^ 2 - α ^ 2) ^ 2) (𝓝[>] |α|) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun t (ht : |α| < t) ↦ ?_⟩
    · have hcont : Continuous (fun t : ℝ ↦ (t ^ 2 - α ^ 2) ^ 2) :=
        ((continuous_pow 2).sub continuous_const).pow 2
      simpa [sq_abs] using hcont.tendsto |α| |>.mono_left nhdsWithin_le_nhds
    · have h1 : 0 < t - |α| := sub_pos.mpr ht
      have h2 : 0 < t + |α| := by linarith [abs_nonneg α]
      have hsq : t ^ 2 - α ^ 2 = (t - |α|) * (t + |α|) := by rw [← sq_abs α]; ring
      rw [hsq]; exact sq_pos_of_ne_zero (mul_pos h1 h2).ne'
  have hlim : Tendsto (fun t : ℝ ↦ (α ^ 2 * |1 - β ^ 2|) * ((t ^ 2 - α ^ 2) ^ 2)⁻¹)
      (𝓝[>] |α|) atTop := Filter.Tendsto.const_mul_atTop hc (tendsto_inv_nhdsGT_zero.comp hden)
  refine hlim.congr' (eventually_nhdsWithin_of_forall fun t (ht : |α| < t) ↦ ?_)
  simp only [ht, ↓reduceDIte, b1RicciComponent_00, Matrix.cons_val_zero, div_eq_mul_inv,
    abs_mul, abs_inv]
  rw [abs_of_nonneg (sq_nonneg α), abs_of_nonneg (sq_nonneg (t ^ 2 - α ^ 2))]

/-- Weyl singularity blowup `|C₀₃₀₃| → +∞` as `x⁰ → |α|⁺` whenever `α ≠ 0` and `β ≠ ±1`. -/
theorem b1WeylComponent_0303_tendsto_atTop {α β : ℝ} (hα : α ≠ 0) (hβ1 : β ≠ 1) (hβm1 : β ≠ -1) :
    Tendsto (fun t : ℝ ↦ if ht : |α| < t then
        |b1WeylComponent α β ⟨![t, 0, 0, 1], by simp [mem_b1Domain, ht]⟩ 0 3 0 3| else 0)
      (𝓝[>] |α|) atTop := by
  have hc : 0 < α ^ 2 * |1 - β ^ 2| / 2 := by
    have hβ : 1 - β ^ 2 ≠ 0 := fun h ↦ by
      rcases mul_eq_zero.mp (show (1 - β) * (1 + β) = 0 by linarith) with h1 | h2
      · exact hβ1 (by linarith)
      · exact hβm1 (by linarith)
    exact div_pos (mul_pos (sq_pos_of_ne_zero hα) (abs_pos.mpr hβ)) two_pos
  have hden : Tendsto (fun t : ℝ ↦ (t - α) ^ 2 * (t + α) ^ 2) (𝓝[>] |α|) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun t (ht : |α| < t) ↦ ?_⟩
    · have hcont : Continuous (fun t : ℝ ↦ (t - α) ^ 2 * (t + α) ^ 2) :=
        ((continuous_id.sub continuous_const).pow 2).mul
          ((continuous_id.add continuous_const).pow 2)
      have h0 : (|α| - α) ^ 2 * (|α| + α) ^ 2 = 0 := by
        rcases le_or_gt 0 α with h | h <;> simp [abs_of_nonneg, abs_of_neg, *]
      simpa [h0] using hcont.tendsto |α| |>.mono_left nhdsWithin_le_nhds
    · have h1 : 0 < t - α := sub_pos.mpr (lt_of_le_of_lt (le_abs_self α) ht)
      have h2 : 0 < t + α := by linarith [lt_of_le_of_lt (neg_le_abs α) ht]
      exact mul_pos (sq_pos_of_ne_zero h1.ne') (sq_pos_of_ne_zero h2.ne')
  have hlim : Tendsto (fun t : ℝ ↦ (α ^ 2 * |1 - β ^ 2| / 2) * (((t - α) ^ 2 * (t + α) ^ 2)⁻¹))
      (𝓝[>] |α|) atTop := Filter.Tendsto.const_mul_atTop hc (tendsto_inv_nhdsGT_zero.comp hden)
  refine hlim.congr' (eventually_nhdsWithin_of_forall fun t (ht : |α| < t) ↦ ?_)
  simp only [ht, ↓reduceDIte, b1WeylComponent_0303, Matrix.cons_val_zero, Matrix.cons_val,
    one_pow, mul_one, abs_div, abs_neg, abs_mul, abs_two]
  rw [abs_of_nonneg (sq_nonneg α), abs_of_nonneg (sq_nonneg (t - α)),
    abs_of_nonneg (sq_nonneg (t + α))]
  have h1 : (t - α) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_pos.mpr (lt_of_le_of_lt (le_abs_self α) ht)).ne'
  have h2 : (t + α) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith [lt_of_le_of_lt (neg_le_abs α) ht])
  field_simp [h1, h2]

/-- Riemann curvature singularity blowup `R₀₁₀₁ = 1 / (x³)⁴ → +∞` as `x³ → 0`. -/
theorem b1RiemannComponent_0101_tendsto_atTop (α β : ℝ) :
    Tendsto (fun z : ℝ ↦ if hz : z ≠ 0 then
        b1RiemannComponent α β ⟨![|α| + 1, 0, 0, z], by simp [mem_b1Domain, hz]⟩ 0 1 0 1 else 0)
      (𝓝[≠] 0) atTop := by
  have hz4 : Tendsto (fun z : ℝ ↦ z ^ 4) (𝓝[≠] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun z (hz : z ≠ 0) ↦ ?_⟩
    · simpa using ((continuous_pow 4).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · rw [show z ^ 4 = (z ^ 2) ^ 2 by ring]
      exact sq_pos_of_ne_zero (sq_pos_of_ne_zero hz).ne'
  have hlim : Tendsto (fun z : ℝ ↦ (z ^ 4)⁻¹) (𝓝[≠] 0) atTop := tendsto_inv_nhdsGT_zero.comp hz4
  refine hlim.congr' (eventually_nhdsWithin_of_forall fun z (hz : z ≠ 0) ↦ ?_)
  simp [hz, b1RiemannComponent_0101, -b1RiemannComponent_apply]

/-- Metric determinant degeneration `det(g_{ij}) → 0` as `x⁰ → |α|⁺` in the pure-radiation
parameter range `-1 < β < 1`. -/
theorem b1Matrix_det_tendsto_zero {α β : ℝ} (hβm : -1 < β) (hβp : β < 1) :
    Tendsto (fun t : ℝ ↦ (b1Matrix α β ![t, 0, 0, 1]).det) (𝓝[>] |α|) (𝓝 0) := by
  have heq : (fun t : ℝ ↦ (b1Matrix α β ![t, 0, 0, 1]).det) =
      fun t : ℝ ↦ -((t - α) ^ (1 - β) * (t + α) ^ (1 + β)) := by
    funext t; rw [b1Matrix_det]; simp
  rw [heq]
  have h1 : Tendsto (fun t : ℝ ↦ (t - α) ^ (1 - β)) (𝓝 |α|) (𝓝 ((|α| - α) ^ (1 - β))) :=
    (continuousAt_id.sub continuousAt_const).rpow_const (Or.inr (by linarith))
  have h2 : Tendsto (fun t : ℝ ↦ (t + α) ^ (1 + β)) (𝓝 |α|) (𝓝 ((|α| + α) ^ (1 + β))) :=
    (continuousAt_id.add continuousAt_const).rpow_const (Or.inr (by linarith))
  have hprod : (|α| - α) ^ (1 - β) * (|α| + α) ^ (1 + β) = 0 := by
    rcases le_or_gt 0 α with h | h
    · rw [abs_of_nonneg h, sub_self, Real.zero_rpow (by linarith), zero_mul]
    · rw [abs_of_neg h, neg_add_cancel, Real.zero_rpow (by linarith), mul_zero]
  have hlim := (h1.mul h2).neg
  rw [hprod, neg_zero] at hlim
  exact hlim.mono_left nhdsWithin_le_nhds

/-! ### 5. Synchronous Coordinate System (`α β ≠ 0`) and `x⁰ = t` Parameterization -/

/-- Synchronous coordinate map `y = (τ, λ₁, λ₂, λ₃) ↦ x` for unit-mass test particles in model B1
(`α β ≠ 0`). -/
def b1SyncCoord (α β c₁ c₂ c₃ : ℝ) (y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  waveSyncCoord (b1AntiderivG α β) c₁ c₂ c₃ y

theorem b1SyncCoord_def (α β c₁ c₂ c₃ : ℝ) (y : Fin 4 → ℝ) :
    b1SyncCoord α β c₁ c₂ c₃ y = waveSyncCoord (b1AntiderivG α β) c₁ c₂ c₃ y := by
  rw [b1SyncCoord]

/-- Open domain of synchronous coordinates `y = (τ, λ₁, λ₂, λ₃)` for model B1 (`α β ≠ 0`). -/
def b1SyncDomain (α β c₁ c₂ c₃ : ℝ) : Set (Fin 4 → ℝ) :=
  waveSyncDomain (Ioi |α|) (b1AntiderivG α β) c₁ c₂ c₃

theorem b1SyncDomain_def (α β c₁ c₂ c₃ : ℝ) :
    b1SyncDomain α β c₁ c₂ c₃ = waveSyncDomain (Ioi |α|) (b1AntiderivG α β) c₁ c₂ c₃ := by
  rw [b1SyncDomain]

@[simp] theorem mem_b1SyncDomain {α β c₁ c₂ c₃ : ℝ} {y : Fin 4 → ℝ} :
    y ∈ b1SyncDomain α β c₁ c₂ c₃ ↔
      0 < y 1 ∧ 0 < y 3 ∧ waveSyncSigma c₃ y < 0 ∧
        |α| < b1SyncCoord α β c₁ c₂ c₃ y 0 := by
  rw [b1SyncDomain_def, mem_waveSyncDomain, b1SyncCoord_def, mem_Ioi]

theorem isOpen_b1SyncDomain (α β c₁ c₂ c₃ : ℝ) : IsOpen (b1SyncDomain α β c₁ c₂ c₃) := by
  rw [b1SyncDomain_def]; exact isOpen_waveSyncDomain isOpen_Ioi (b1AntiderivG α β) c₁ c₂ c₃

/-- The synchronous coordinate domain `b1SyncDomain α β c₁ c₂ c₃` is nonempty for all
parameters. -/
theorem b1SyncDomain_nonempty (α β c₁ c₂ c₃ : ℝ) : (b1SyncDomain α β c₁ c₂ c₃).Nonempty := by
  let y₃ : ℝ := (1 + Real.tanh (-1)) / (2 * (|α| + |c₃| + 1))
  let y₀ : ℝ := -(1 / 2 : ℝ) * Real.log y₃ - y₃ * c₃
  let y : Fin 4 → ℝ := ![y₀, 1, 0, y₃]
  have htanh_gt : -1 < Real.tanh (-1) := by
    rw [Real.tanh_eq_sinh_div_cosh, lt_div_iff₀ (Real.cosh_pos (-1)), Real.sinh_eq, Real.cosh_eq]
    have hexp : 0 < Real.exp (-1) := Real.exp_pos (-1)
    linarith
  have hden_pos : 0 < 2 * (|α| + |c₃| + 1) := by positivity
  have hy₃_pos : 0 < y₃ := div_pos (by linarith) hden_pos
  have hσ : waveSyncSigma c₃ y = -1 := by
    simp only [waveSyncSigma_def, y, y₀, Matrix.cons_val_zero, Matrix.cons_val]
    ring
  have hx0_gt : |α| < waveSyncCoord (b1AntiderivG α β) c₁ c₂ c₃ y 0 := by
    simp only [waveSyncCoord_def, waveGeodesicPosCoord_zero, hσ, y, Matrix.cons_val_one,
      Matrix.cons_val]
    have hq : 1 * 1 / y₃ * (1 + Real.tanh (-1)) = 2 * (|α| + |c₃| + 1) := by
      dsimp only [y₃]
      field_simp [hden_pos.ne', (show 1 + Real.tanh (-1) ≠ 0 by linarith)]
      exact div_self (by linarith)
    rw [hq]
    linarith [abs_nonneg α, le_abs_self c₃]
  refine ⟨y, ?_⟩
  rw [b1SyncDomain_def, mem_waveSyncDomain]
  exact ⟨by simp [y], by simpa [y] using hy₃_pos, by rw [hσ]; norm_num, hx0_gt⟩

/-- Image of `b1SyncDomain α β c₁ c₂ c₃` under `b1SyncCoord α β c₁ c₂ c₃` lies in `b1Domain α`. -/
theorem b1SyncCoord_mem_b1Domain {α β c₁ c₂ c₃ : ℝ} {y : Fin 4 → ℝ}
    (hy : y ∈ b1SyncDomain α β c₁ c₂ c₃) : b1SyncCoord α β c₁ c₂ c₃ y ∈ b1Domain α := by
  rw [b1SyncDomain_def, mem_waveSyncDomain] at hy
  rcases hy with ⟨_, hy3, _, hx0⟩
  rw [mem_b1Domain]
  refine ⟨hx0, ?_⟩
  rw [b1SyncCoord_def, waveSyncCoord_def, waveGeodesicPosCoord_three]
  exact div_ne_zero one_ne_zero (mul_ne_zero (Real.sqrt_pos.mpr hy3).ne' (Real.cosh_pos _).ne')

/-- Smoothness (`C^∞`) of the synchronous coordinate transformation `b1SyncCoord` on
`b1SyncDomain`. -/
theorem contDiffOn_b1SyncCoord (α β c₁ c₂ c₃ : ℝ) :
    ContDiffOn ℝ ∞ (b1SyncCoord α β c₁ c₂ c₃) (b1SyncDomain α β c₁ c₂ c₃) := by
  have h : b1SyncCoord α β c₁ c₂ c₃ = waveSyncCoord (b1AntiderivG α β) c₁ c₂ c₃ :=
    funext (b1SyncCoord_def α β c₁ c₂ c₃)
  rw [h, b1SyncDomain_def]
  exact contDiffOn_waveSyncCoord isOpen_Ioi (contDiffOn_b1AntiderivG α β) c₁ c₂ c₃

/-- Repaired defining Hamilton–Jacobi equations `S(x, λ) = τ` and `∂S/∂λ_a = 0` (`a = 1, 2, 3`)
for `b1SyncCoord`. -/
theorem b1SyncCoord_defining_eqs {α β c₁ c₂ c₃ : ℝ} {y : Fin 4 → ℝ}
    (hy : y ∈ b1SyncDomain α β c₁ c₂ c₃) :
    let x := b1SyncCoord α β c₁ c₂ c₃ y
    0 < 1 - y 3 * (x 3) ^ 2 ∧
      b1Action α β 1 (y 1) (y 2) (y 3) (c₁ * y 1 + c₂ * y 2 + c₃ * y 3) x = y 0 ∧
      y 2 ^ 2 * (x 0 - α) ^ β * (x 0 + α) ^ (-β) / (4 * α * β * y 1 ^ 2) -
          y 3 * x 0 / (2 * y 1 ^ 2) + x 1 + c₁ = 0 ∧
      -y 2 * (x 0 - α) ^ β * (x 0 + α) ^ (-β) / (2 * α * β * y 1) + x 2 + c₂ = 0 ∧
      x 0 / (2 * y 1) - (x 3) ^ 2 / (2 * (1 + Real.sqrt (1 - y 3 * (x 3) ^ 2))) + c₃ = 0 := by
  intro x
  rw [b1SyncDomain_def] at hy
  have hdef := waveSyncCoord_defining_eqs hy
  dsimp only at hdef
  rw [← b1SyncCoord_def α β c₁ c₂ c₃ y] at hdef
  rw [b1Action_def]
  exact ⟨hdef.1, hdef.2.1, hj_eq1_of_b1 hdef.2.2.1, hj_eq2_of_b1 hdef.2.2.2.1, hdef.2.2.2.2⟩

/-- Synchronous pullback metric identities (`g̃₀₀ = 1` and `g̃₀_a = 0` for `a ≠ 0`) on
`b1Metric α β` for `α ≠ 0` and `β ≠ 0`. -/
theorem b1SyncCoord_pullback_metric {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (c₁ c₂ c₃ : ℝ) {y : Fin 4 → ℝ} (hy : y ∈ b1SyncDomain α β c₁ c₂ c₃) :
    let Φ := b1SyncCoord α β c₁ c₂ c₃
    let x : b1Domain α := ⟨Φ y, b1SyncCoord_mem_b1Domain hy⟩
    b1Metric α β x (fderiv ℝ Φ y (Pi.single 0 1)) (fderiv ℝ Φ y (Pi.single 0 1)) = 1 ∧
      ∀ a : Fin 4, a ≠ 0 →
        b1Metric α β x (fderiv ℝ Φ y (Pi.single 0 1)) (fderiv ℝ Φ y (Pi.single a 1)) = 0 := by
  intro Φ x
  have hy' : y ∈ waveSyncDomain (Ioi |α|) (b1AntiderivG α β) c₁ c₂ c₃ := by
    rw [b1SyncDomain_def] at hy; exact hy
  have hp := waveSyncCoord_pullback_metric isOpen_Ioi (f := b1Profile α β)
    (G := b1AntiderivG α β) (fun _ ht ↦ b1Profile_pos ht) (contDiffOn_b1AntiderivG α β)
    (fun _ ht ↦ hasDerivAt_b1AntiderivG hα hβ ht) hy'
  have hΦ : Φ = waveSyncCoord (b1AntiderivG α β) c₁ c₂ c₃ :=
    funext (b1SyncCoord_def α β c₁ c₂ c₃)
  dsimp only [x] at hp ⊢
  simp only [b1Metric_apply_profile, waveBilin_apply] at hp ⊢
  rw [hΦ]
  exact hp

/-- Nonvanishing Jacobian (`fderiv` injectivity) of `b1SyncCoord α β c₁ c₂ c₃` everywhere on
`b1SyncDomain α β c₁ c₂ c₃` for `α ≠ 0` and `β ≠ 0`. -/
theorem fderiv_b1SyncCoord_injective {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (c₁ c₂ c₃ : ℝ) {y : Fin 4 → ℝ} (hy : y ∈ b1SyncDomain α β c₁ c₂ c₃) :
    Function.Injective (fderiv ℝ (b1SyncCoord α β c₁ c₂ c₃) y) := by
  rw [b1SyncDomain_def] at hy
  have hx0 : |α| < waveSyncCoord (b1AntiderivG α β) c₁ c₂ c₃ y 0 :=
    (mem_waveSyncDomain.mp hy).2.2.2
  have hx0_pos : 0 < waveSyncCoord (b1AntiderivG α β) c₁ c₂ c₃ y 0 :=
    lt_of_le_of_lt (abs_nonneg α) hx0
  have hΦ : b1SyncCoord α β c₁ c₂ c₃ = waveSyncCoord (b1AntiderivG α β) c₁ c₂ c₃ :=
    funext (b1SyncCoord_def α β c₁ c₂ c₃)
  rw [hΦ]
  exact fderiv_waveSyncCoord_injective isOpen_Ioi (f := b1Profile α β) (G := b1AntiderivG α β)
    (fun _ ht ↦ b1Profile_pos ht) (contDiffOn_b1AntiderivG α β)
    (fun _ ht ↦ hasDerivAt_b1AntiderivG hα hβ ht) hy hx0_pos (b1AntiderivG_ne_zero hα hβ hx0)

/-- Explicit `x⁰ = t` trajectory parameterization `x^k(t)` and proper-time dependence `τ(t)` for
unit-mass (`m = 1`) particles in model B1 (`α β ≠ 0`, `λ₁ > 0`, `λ₃ > 0`). -/
def b1GeodesicPos_x0_param (α β lam₁ lam₂ lam₃ c₁ c₂ c₃ t : ℝ) : Fin 4 → ℝ :=
  ![t,
    (lam₃ * t - lam₂ ^ 2 * b1AntiderivG α β t) / (2 * lam₁ ^ 2) - c₁,
    lam₂ * b1AntiderivG α β t / lam₁ - c₂,
    Real.sqrt (1 - (lam₃ * (t + 2 * lam₁ * c₃) / lam₁ - 1) ^ 2) / Real.sqrt lam₃]

@[simp] theorem b1GeodesicPos_x0_param_zero (α β lam₁ lam₂ lam₃ c₁ c₂ c₃ t : ℝ) :
    b1GeodesicPos_x0_param α β lam₁ lam₂ lam₃ c₁ c₂ c₃ t 0 = t := by
  rw [b1GeodesicPos_x0_param]; rfl

@[simp] theorem b1GeodesicPos_x0_param_one (α β lam₁ lam₂ lam₃ c₁ c₂ c₃ t : ℝ) :
    b1GeodesicPos_x0_param α β lam₁ lam₂ lam₃ c₁ c₂ c₃ t 1 =
      (lam₃ * t - lam₂ ^ 2 * b1AntiderivG α β t) / (2 * lam₁ ^ 2) - c₁ := by
  rw [b1GeodesicPos_x0_param]; rfl

@[simp] theorem b1GeodesicPos_x0_param_two (α β lam₁ lam₂ lam₃ c₁ c₂ c₃ t : ℝ) :
    b1GeodesicPos_x0_param α β lam₁ lam₂ lam₃ c₁ c₂ c₃ t 2 =
      lam₂ * b1AntiderivG α β t / lam₁ - c₂ := by
  rw [b1GeodesicPos_x0_param]; rfl

@[simp] theorem b1GeodesicPos_x0_param_three (α β lam₁ lam₂ lam₃ c₁ c₂ c₃ t : ℝ) :
    b1GeodesicPos_x0_param α β lam₁ lam₂ lam₃ c₁ c₂ c₃ t 3 =
      Real.sqrt (1 - (lam₃ * (t + 2 * lam₁ * c₃) / lam₁ - 1) ^ 2) / Real.sqrt lam₃ := by
  rw [b1GeodesicPos_x0_param]; rfl

/-- Along `x⁰ = t` in `(-2 λ₁ c₃, -2 λ₁ c₃ + 2 λ₁ / λ₃)` with turning-point-centered proper
time `σ(t) = (1/2) log((1 + u)/(1 - u)) < 0` (`t < -2 λ₁ c₃ + λ₁ / λ₃`), the `x⁰ = t`
parameterization recovers the synchronous coordinate point `x(t) = b1GeodesicPos_x0_param ... t`
and `x(t) = b1GeodesicPosCoord ... σ(t)`, with action proper time
`y 0 = b1ProperTime α β λ₁ λ₂ λ₃ x(t) + c₁ λ₁ + c₂ λ₂ + c₃ λ₃ = σ(t) + 1 - (1/2) log λ₃ - λ₃ c₃`. -/
theorem b1_x0_param_tau_dependence (α β lam₁ lam₂ lam₃ c₁ c₂ c₃ t : ℝ)
    (hlam₁ : 0 < lam₁) (hlam₃ : 0 < lam₃) (hc₃ : |α| ≤ -2 * lam₁ * c₃)
    (ht_lo : -2 * lam₁ * c₃ < t) (ht_hi : t < -2 * lam₁ * c₃ + lam₁ / lam₃) :
    let u : ℝ := lam₃ * (t + 2 * lam₁ * c₃) / lam₁ - 1
    let σ : ℝ := (1 / 2 : ℝ) * Real.log ((1 + u) / (1 - u))
    let y : Fin 4 → ℝ := ![σ + 1 - (1 / 2 : ℝ) * Real.log lam₃ - lam₃ * c₃, lam₁, lam₂, lam₃]
    let x := b1SyncCoord α β c₁ c₂ c₃ y
    x 0 = t ∧ y ∈ b1SyncDomain α β c₁ c₂ c₃ ∧ x ∈ b1Domain α ∧
      x = b1GeodesicPos_x0_param α β lam₁ lam₂ lam₃ c₁ c₂ c₃ t ∧
      b1ProperTime α β lam₁ lam₂ lam₃ x + c₁ * lam₁ + c₂ * lam₂ + c₃ * lam₃ = y 0 ∧
      x = b1GeodesicPosCoord α β 1 lam₁ lam₂ lam₃ c₁ c₂ c₃ σ := by
  intro u σ y x
  have hu_gt : -1 < u := by
    dsimp only [u]
    have hp : 0 < t + 2 * lam₁ * c₃ := by linarith
    have hmul : 0 < lam₃ * (t + 2 * lam₁ * c₃) / lam₁ := div_pos (mul_pos hlam₃ hp) hlam₁
    linarith
  have hu_lt : u < 0 := by
    dsimp only [u]
    rw [sub_lt_zero, div_lt_one hlam₁]
    have hmul : lam₃ * (t + 2 * lam₁ * c₃) < lam₃ * (lam₁ / lam₃) :=
      mul_lt_mul_of_pos_left (by linarith) hlam₃
    rwa [mul_div_cancel₀ _ hlam₃.ne'] at hmul
  have hq_pos : 0 < (1 + u) / (1 - u) := div_pos (by linarith) (by linarith)
  have hq_lt_one : (1 + u) / (1 - u) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have htanh_u : Real.tanh σ = u := by
    have he_pos : 0 < Real.exp σ := Real.exp_pos σ
    have he_sq : Real.exp σ ^ 2 = (1 + u) / (1 - u) := by
      rw [sq, ← Real.exp_add,
        show σ + σ = Real.log ((1 + u) / (1 - u)) by dsimp only [σ]; ring,
        Real.exp_log hq_pos]
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
    have hmul : ((Real.exp σ - (Real.exp σ)⁻¹) / 2) / ((Real.exp σ + (Real.exp σ)⁻¹) / 2) =
        (Real.exp σ ^ 2 - 1) / (Real.exp σ ^ 2 + 1) := by
      field_simp [he_pos.ne']
    have hden_ne : (1 + u) / (1 - u) + 1 ≠ 0 := by positivity
    rw [hmul, he_sq]
    field_simp [show (1 - u) ≠ 0 by linarith, hden_ne]
    ring
  have hσ : waveSyncSigma c₃ y = σ := by
    simp only [waveSyncSigma_def, y, Matrix.cons_val_zero, Matrix.cons_val]
    ring
  have hx_geo : x = b1GeodesicPosCoord α β 1 lam₁ lam₂ lam₃ c₁ c₂ c₃ σ := by
    dsimp only [x]
    rw [b1SyncCoord_def, waveSyncCoord_def, b1GeodesicPosCoord_def, hσ]
    simp only [y, Matrix.cons_val_one, Matrix.cons_val]
  have hx0 : x 0 = t := by
    rw [hx_geo, b1GeodesicPosCoord_def, waveGeodesicPosCoord_zero, htanh_u]
    dsimp only [u]
    field_simp [hlam₁.ne', hlam₃.ne']
    ring
  have hσ_neg : σ < 0 := by
    dsimp only [σ]
    nlinarith [Real.log_neg hq_pos hq_lt_one]
  have hy_mem : y ∈ b1SyncDomain α β c₁ c₂ c₃ := by
    rw [mem_b1SyncDomain]
    refine ⟨by simp [y, hlam₁], by simp [y, hlam₃], by rw [hσ]; exact hσ_neg, ?_⟩
    change |α| < x 0
    rw [hx0]
    exact lt_of_le_of_lt hc₃ ht_lo
  have hdef := b1SyncCoord_defining_eqs hy_mem
  dsimp only at hdef
  have hx_dom : x ∈ b1Domain α := b1SyncCoord_mem_b1Domain hy_mem
  have hx_param : x = b1GeodesicPos_x0_param α β lam₁ lam₂ lam₃ c₁ c₂ c₃ t := by
    have hcosh_inv : (Real.cosh σ)⁻¹ = Real.sqrt (1 - u ^ 2) := by
      have hsq : Real.cosh σ ^ 2 * (1 - Real.tanh σ ^ 2) = 1 := by
        rw [Real.tanh_eq_sinh_div_cosh, div_pow]
        have hc := (Real.cosh_pos σ).ne'
        field_simp [hc]
        linarith [Real.cosh_sq_sub_sinh_sq σ]
      have hc_inv : (Real.cosh σ)⁻¹ ^ 2 = 1 - u ^ 2 := by
        rw [← htanh_u]
        have hc := (Real.cosh_pos σ).ne'
        field_simp [hc]
        linarith
      rw [← Real.sqrt_sq (inv_nonneg.mpr (Real.cosh_pos σ).le), hc_inv]
    have ht_val : (lam₁ * 1 / lam₃) * (1 + u) - 2 * lam₁ * c₃ = t := by
      dsimp only [u]; field_simp [hlam₁.ne', hlam₃.ne']; ring
    funext i
    fin_cases i
    · exact hx0
    · change x 1 = b1GeodesicPos_x0_param α β lam₁ lam₂ lam₃ c₁ c₂ c₃ t 1
      rw [hx_geo, b1GeodesicPosCoord_def, waveGeodesicPosCoord_one, waveGeodesicPosCoord_zero,
        htanh_u, ht_val, b1GeodesicPos_x0_param_one]
    · change x 2 = b1GeodesicPos_x0_param α β lam₁ lam₂ lam₃ c₁ c₂ c₃ t 2
      rw [hx_geo, b1GeodesicPosCoord_def, waveGeodesicPosCoord_two, waveGeodesicPosCoord_zero,
        htanh_u, ht_val, b1GeodesicPos_x0_param_two]
    · change x 3 = b1GeodesicPos_x0_param α β lam₁ lam₂ lam₃ c₁ c₂ c₃ t 3
      rw [hx_geo, b1GeodesicPosCoord_def, waveGeodesicPosCoord_three,
        b1GeodesicPos_x0_param_three, div_eq_mul_inv, mul_inv, one_mul, hcosh_inv, mul_comm,
        ← div_eq_mul_inv]
  have hτ_eq : b1ProperTime α β lam₁ lam₂ lam₃ x + c₁ * lam₁ + c₂ * lam₂ + c₃ * lam₃ = y 0 := by
    have hact := hdef.2.1
    simp only [y, Matrix.cons_val_one, Matrix.cons_val] at hact
    rw [b1ProperTime_def]
    have hF : b1Action α β 1 lam₁ lam₂ lam₃ (c₁ * lam₁ + c₂ * lam₂ + c₃ * lam₃) x =
        b1Action α β 1 lam₁ lam₂ lam₃ 0 x + (c₁ * lam₁ + c₂ * lam₂ + c₃ * lam₃) := by
      simp only [b1Action_eq_repaired, add_zero]
    rw [hF] at hact
    have hy0 : y 0 = σ + 1 - (1 / 2 : ℝ) * Real.log lam₃ - lam₃ * c₃ := rfl
    rw [hy0]
    linarith
  exact ⟨hx0, hy_mem, hx_dom, hx_param, hτ_eq, hx_geo⟩

end Papers.arxiv_2012_08470

end
