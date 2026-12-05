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

public import Papers.arxiv_2012_08470.B2Geometry
public import Papers.arxiv_2012_08470.WaveSynchronous

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Model Type B2: Hamilton–Jacobi Action, Geodesics, Turning Points, and Eikonal

This module formalizes Subsection 3.1 (and the synchronous coordinate construction of Section 4) of
`arXiv:2012.08470` for the spatially homogeneous wave-like Shapovalov type II model **B2** on
`b2Domain` with metric `b2Metric α`.

## Main declarations

- `Papers.arxiv_2012_08470.b2AntiderivG`, `hasDerivAt_b2AntiderivG`, `b2AntiderivGOne`,
  `hasDerivAt_b2AntiderivGOne`, `tendsto_b2AntiderivG_alpha_one`: wave-profile antiderivatives for
  `α ≠ 1` and `α = 1`, and the smooth `α → 1` limit `(t^(1-α) - 1) / (1 - α) → log t`.
- `Papers.arxiv_2012_08470.b2Action`, `b2Action_eq_printed`, `eikonalNorm_b2Action`,
  `b2ActionOne`, `eikonalNorm_b2ActionOne`, `hasDerivAt_b2Action_lam₁`,
  `hasDerivAt_b2Action_lam₂`, `hasDerivAt_b2Action_lam₃`: complete integral of the Hamilton–Jacobi
  equation and its parameter derivatives `∂S/∂λ_a`.
- `Papers.arxiv_2012_08470.b2ProperTime`, `eikonalNorm_b2ProperTime`, `b2PrintedProperTime`,
  `eikonalNorm_b2PrintedProperTime_one`, `b2_printed_eq36_counterexample`: repaired `m = 1` proper
  time for `α ≠ 1`, exactness of the printed `log x⁰` formula at `α = 1`, and a counterexample on
  `b2Metric (1/2)`.
- `Papers.arxiv_2012_08470.b2GeodesicPosCoord`, `b2GeodesicPos`,
  `isPseudoGeodesicCurveOn_b2GeodesicPos`, `b2GeodesicPos_satisfies_hj_eqs`,
  `b2GeodesicPos_witness`, `b2GeodesicPosOne`, `isPseudoGeodesicCurveOn_b2GeodesicPosOne`:
  bounded-regime (`λ₃ > 0`) global unit-speed Levi-Civita geodesics.
- `Papers.arxiv_2012_08470.b2GeodesicNegCoord`, `b2GeodesicNeg`,
  `isPseudoGeodesicCurveOn_b2GeodesicNeg`, `tendsto_b2GeodesicNeg_x3_atTop`, `b2GeodesicNegOne`:
  unbounded-regime (`λ₃ < 0`) unit-speed Levi-Civita geodesics escaping to `x³ → +∞` as `τ → 0⁻`.
- `Papers.arxiv_2012_08470.b2GeodesicPos_x3_bounds`, `b2GeodesicPos_x0_mem_Ioo`,
  `b2GeodesicPos_turning_points`, `b2GeodesicPos_x1_turning_point_iff`,
  `b2_x0_turning_point_counterexample`: turning-point analysis for `λ₃ > 0` and counterexample to
  the printed upper bound on `x⁰`.
- `Papers.arxiv_2012_08470.b2SyncDomain`, `b2SyncCoord`, `b2SyncDomain_nonempty`,
  `b2SyncCoord_defining_eqs`, `b2SyncCoord_pullback_metric`, `fderiv_b2SyncCoord_injective`,
  `b2GeodesicPos_x0_param`, `b2_x0_param_tau_dependence`: nondegenerate synchronous coordinate
  system (`g̃₀₀ = 1`, `g̃₀_a = 0`) and explicit `x⁰ = t` parameterization `x^k(t)` with proper time
  `τ(t)`.
- `Papers.arxiv_2012_08470.b2Eikonal`, `eikonalNorm_b2Eikonal`, `b2EikonalOne`,
  `eikonalNorm_b2EikonalOne`, `b2PrintedEikonal`, `eikonalNorm_b2PrintedEikonal_eq`,
  `b2_printed_eq38_counterexample`: repaired eikonal function (`-λ₃²`) and counterexample to the
  printed `+λ₃²` sign.

## Source correspondence

- `main.tex` (`arXiv:2012.08470`): Subsection 3.1 (lines 441–533,
  Equations (32)–(38)) and Section 4 (lines 541–542).

## Formalization notes

- Printed Eq. (36) (lines 497–508) substitutes the `α = 1` antiderivative `log x⁰` into the proper
  time `τ = S / m` (`m = 1`), omitting the general `α ≠ 1` antiderivative
  `-(x⁰)^(1 - α) / (α - 1)`. It is exact for `α = 1`, whereas for `α ≠ 1` the repaired proper time
  is `b2ProperTime` and `b2_printed_eq36_counterexample` refutes the printed formula on
  `b2Metric (1/2)`.
- Eq. (37) (lines 512–518) claims `0 < x⁰ ≤ (λ₂² / λ₃)^{1/α}` and attributes turning points to
  `x⁰` when `λ₃ > 0`. In fact `ẋ⁰(τ) ≠ 0` everywhere (no `x⁰` turning point), `x⁰(τ)` ranges over
  `(-2 λ₁ c₃, -2 λ₁ c₃ + 2 λ₁ m / λ₃)`, and `(λ₂² / λ₃)^{1/α}` is instead the value of `x⁰` at
  the turning point of `x¹` (`ẋ¹(τ) = 0`); `b2_x0_turning_point_counterexample` refutes the
  printed `x⁰` upper bound on `b2Metric (1/2)`.
- Printed Eq. (38) (lines 519–532) writes `+λ₃²` instead of `-λ₃²` in the eikonal function `Ψ`,
  giving `g(∇Ψ, ∇Ψ) = 2 (x³)² λ₃² ≠ 0` whenever `λ₃ ≠ 0`; `b2Eikonal` supplies the repaired `-λ₃²`
  term and `b2_printed_eq38_counterexample` refutes the printed formula on `b2Metric (1/2)`.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module PseudoRiemannian Set
  TauCeti.Manifold TopologicalSpace VectorField
open scoped BigOperators ContDiff Manifold Matrix Topology

noncomputable section

namespace Papers.arxiv_2012_08470

/-! ### 1. B2 Wave-Profile Antiderivatives (`α ≠ 1`, `α = 1`, and Smooth Limit) -/

/-- Wave-profile antiderivative `G(t) = -t^(1 - α) / (α - 1)` for model B2 (`α ≠ 1`). -/
def b2AntiderivG (α t : ℝ) : ℝ := -t ^ (1 - α) / (α - 1)

theorem b2AntiderivG_def (α t : ℝ) : b2AntiderivG α t = -t ^ (1 - α) / (α - 1) := by
  rw [b2AntiderivG]

@[simp] theorem b2AntiderivG_apply (α t : ℝ) : b2AntiderivG α t = -t ^ (1 - α) / (α - 1) := by
  rw [b2AntiderivG]

theorem b2AntiderivG_ne_zero {α t : ℝ} (hα : α ≠ 1) (ht : 0 < t) : b2AntiderivG α t ≠ 0 := by
  rw [b2AntiderivG_apply]
  exact div_ne_zero (neg_ne_zero.mpr (Real.rpow_pos_of_pos ht (1 - α)).ne') (sub_ne_zero.mpr hα)

/-- Smoothness (`C^∞`) of `b2AntiderivG α` on `(0, ∞)`. -/
theorem contDiffOn_b2AntiderivG (α : ℝ) : ContDiffOn ℝ ∞ (b2AntiderivG α) (Ioi 0) := by
  intro t (ht : 0 < t)
  have hr : ContDiffAt ℝ ∞ (fun s : ℝ ↦ -s ^ (1 - α) / (α - 1)) t :=
    (Real.contDiffAt_rpow_const_of_ne ht.ne').neg.div_const (α - 1)
  exact (hr.congr_of_eventuallyEq (Eventually.of_forall fun s ↦
    (b2AntiderivG_apply α s).symm)).contDiffWithinAt

/-- Derivative `G'(t) = 1 / t^α = 1 / b2Profile α t` for `α ≠ 1` and `t > 0`. -/
theorem hasDerivAt_b2AntiderivG {α t : ℝ} (hα : α ≠ 1) (ht : 0 < t) :
    HasDerivAt (b2AntiderivG α) (1 / b2Profile α t) t := by
  have hr := (Real.hasDerivAt_rpow_const (p := 1 - α) (Or.inl ht.ne')).neg.div_const (α - 1)
  have hα1 : α - 1 ≠ 0 := sub_ne_zero.mpr hα
  have hrpow : t ^ (1 - α - 1) = 1 / b2Profile α t := by
    rw [show 1 - α - 1 = -α by ring, Real.rpow_neg ht.le, one_div, b2Profile_apply]
  refine (hr.congr_of_eventuallyEq (Eventually.of_forall fun s ↦
    (b2AntiderivG_apply α s).symm)).congr_deriv ?_
  rw [hrpow]; field_simp [hα1]; ring

/-- Logarithmic wave-profile antiderivative `G₁(t) = log t` for the exceptional exponent `α = 1`. -/
def b2AntiderivGOne (t : ℝ) : ℝ := Real.log t

theorem b2AntiderivGOne_def (t : ℝ) : b2AntiderivGOne t = Real.log t := by rw [b2AntiderivGOne]

@[simp] theorem b2AntiderivGOne_apply (t : ℝ) : b2AntiderivGOne t = Real.log t := by
  rw [b2AntiderivGOne]

/-- Smoothness (`C^∞`) of `b2AntiderivGOne` on `(0, ∞)`. -/
theorem contDiffOn_b2AntiderivGOne : ContDiffOn ℝ ∞ b2AntiderivGOne (Ioi 0) := by
  intro t (ht : 0 < t)
  exact ((Real.contDiffAt_log.mpr ht.ne').congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ (b2AntiderivGOne_apply s).symm)).contDiffWithinAt

/-- Derivative `G₁'(t) = 1 / t = 1 / b2Profile 1 t` for `t > 0`. -/
theorem hasDerivAt_b2AntiderivGOne {t : ℝ} (ht : 0 < t) :
    HasDerivAt b2AntiderivGOne (1 / b2Profile 1 t) t := by
  refine ((Real.hasDerivAt_log ht.ne').congr_of_eventuallyEq (Eventually.of_forall fun s ↦
    (b2AntiderivGOne_apply s).symm)).congr_deriv ?_
  rw [b2Profile_apply, Real.rpow_one, one_div]

/-- Algebraic identity connecting the normalized `α ≠ 1` antiderivative `G(t) - G(1)` to the
difference quotient `(t^(1 - α) - 1) / (1 - α)`. -/
theorem b2AntiderivG_sub_one (α t : ℝ) :
    b2AntiderivG α t - b2AntiderivG α 1 = (t ^ (1 - α) - 1) / (1 - α) := by
  have hneg : α - 1 = -(1 - α) := by ring
  simp only [b2AntiderivG_apply, Real.one_rpow, hneg, div_neg]; ring

/-- Smooth `α → 1` limit `(t^(1 - α) - 1) / (1 - α) → log t` for `t > 0`. -/
theorem tendsto_b2AntiderivG_alpha_one {t : ℝ} (ht : 0 < t) :
    Tendsto (fun α ↦ (t ^ (1 - α) - 1) / (1 - α)) (𝓝[≠] 1) (𝓝 (Real.log t)) := by
  have hexp : (fun α : ℝ ↦ t ^ (1 - α)) = fun α ↦ Real.exp (Real.log t * (1 - α)) :=
    funext fun α ↦ Real.rpow_def_of_pos ht (1 - α)
  have hlin : HasDerivAt (fun α : ℝ ↦ Real.log t * (1 - α)) (-Real.log t) 1 := by
    have h1 : HasDerivAt (fun α : ℝ ↦ 1 - α) (-1) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).const_sub 1
    simpa using h1.const_mul (Real.log t)
  have hdr : HasDerivAt (fun α : ℝ ↦ t ^ (1 - α)) (-Real.log t) 1 := by
    rw [hexp]; simpa [sub_self, mul_zero, Real.exp_zero] using hlin.exp
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hdr).neg
  rw [neg_neg] at hslope
  refine hslope.congr' (eventually_nhdsWithin_of_forall fun α (hα : α ≠ 1) ↦ ?_)
  have hα1 : α - 1 ≠ 0 := sub_ne_zero.mpr hα
  simp only [slope_def_field, sub_self, Real.rpow_zero]
  field_simp [hα1]; ring

/-- Smooth `α → 1` limit of the normalized antiderivative `G(t) - G(1) → G₁(t)` for `t > 0`. -/
theorem tendsto_b2AntiderivG_sub_one_alpha_one {t : ℝ} (ht : 0 < t) :
    Tendsto (fun α ↦ b2AntiderivG α t - b2AntiderivG α 1) (𝓝[≠] 1) (𝓝 (b2AntiderivGOne t)) := by
  simpa only [b2AntiderivG_sub_one, b2AntiderivGOne_apply] using tendsto_b2AntiderivG_alpha_one ht

private theorem mul_rpow_neg_eq {t α : ℝ} (ht : 0 < t) : t * t ^ (-α) = t ^ (1 - α) := by
  simpa only [Real.rpow_one, sub_eq_add_neg] using (Real.rpow_add ht 1 (-α)).symm

private theorem hj_eq1_of_b2 {α lam₁ lam₂ lam₃ c₁ : ℝ} {x : Fin 4 → ℝ} (hx0 : 0 < x 0)
    (h : -(lam₃ * x 0 - lam₂ ^ 2 * b2AntiderivG α (x 0)) / (2 * lam₁ ^ 2) + x 1 + c₁ = 0) :
    x 1 - (x 0 / (2 * lam₁ ^ 2)) * (lam₃ + lam₂ ^ 2 * (x 0) ^ (-α) / (α - 1)) + c₁ = 0 := by
  have heq : -(lam₃ * x 0 - lam₂ ^ 2 * (-x 0 ^ (1 - α) / (α - 1))) / (2 * lam₁ ^ 2) + x 1 + c₁ =
      x 1 - (x 0 / (2 * lam₁ ^ 2)) * (lam₃ + lam₂ ^ 2 * (x 0) ^ (-α) / (α - 1)) + c₁ := by
    rw [← mul_rpow_neg_eq hx0]; ring
  rw [← heq]; exact h

private theorem hj_eq2_of_b2 {α lam₁ lam₂ c₂ : ℝ} {x : Fin 4 → ℝ}
    (h : -(lam₂ * b2AntiderivG α (x 0)) / lam₁ + x 2 + c₂ = 0) :
    x 2 + (lam₂ / (lam₁ * (α - 1))) * (x 0) ^ (1 - α) + c₂ = 0 := by
  have heq : -(lam₂ * (-x 0 ^ (1 - α) / (α - 1))) / lam₁ + x 2 + c₂ =
      x 2 + (lam₂ / (lam₁ * (α - 1))) * (x 0) ^ (1 - α) + c₂ := by
    simp only [div_eq_mul_inv, mul_inv]; ring
  rw [← heq]; exact h

/-! ### 2. Complete Integral of Hamilton–Jacobi Equation and Trajectory Derivatives -/

/-- Complete separated test-particle Hamilton–Jacobi action `S` for model B2 (`α ≠ 1`). -/
def b2Action (α m lam₁ lam₂ lam₃ F₀ : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  waveSeparatedAction (b2AntiderivG α) m lam₁ lam₂ lam₃ F₀ x

theorem b2Action_def (α m lam₁ lam₂ lam₃ F₀ : ℝ) (x : Fin 4 → ℝ) :
    b2Action α m lam₁ lam₂ lam₃ F₀ x =
      waveSeparatedAction (b2AntiderivG α) m lam₁ lam₂ lam₃ F₀ x := by rw [b2Action]

/-- Exact printed form of the complete test-particle Hamilton–Jacobi action `S` on `x⁰ > 0`. -/
theorem b2Action_eq_printed (α m lam₁ lam₂ lam₃ F₀ : ℝ) {x : Fin 4 → ℝ} (hx0 : 0 < x 0) :
    b2Action α m lam₁ lam₂ lam₃ F₀ x =
      (x 0 / (2 * lam₁)) * (lam₃ + lam₂ ^ 2 * (x 0) ^ (-α) / (α - 1)) +
        lam₁ * x 1 + lam₂ * x 2 + m * Real.log (x 3) +
        Real.sqrt (m ^ 2 - lam₃ * (x 3) ^ 2) -
        m * Real.log (m + Real.sqrt (m ^ 2 - lam₃ * (x 3) ^ 2)) + F₀ := by
  rw [b2Action_def, waveSeparatedAction_def, waveRadialS₃_def, b2AntiderivG_apply,
    ← mul_rpow_neg_eq hx0]; ring

/-- `b2Action` solves the Hamilton–Jacobi PDE `g(∇S, ∇S) = m²` on `b2Metric α` for `α ≠ 1`. -/
theorem eikonalNorm_b2Action {α m lam₁ lam₂ lam₃ F₀ : ℝ}
    (hα : α ≠ 1) (hm : 0 < m) (hlam₁ : lam₁ ≠ 0) (x : b2Domain)
    (hx3 : 0 < (x : Fin 4 → ℝ) 3) (hD : 0 < m ^ 2 - lam₃ * ((x : Fin 4 → ℝ) 3) ^ 2) :
    (b2Metric α).eikonalNorm
        (fun y : b2Domain ↦ b2Action α m lam₁ lam₂ lam₃ F₀ (y : Fin 4 → ℝ)) x = m ^ 2 := by
  rw [b2Metric_def]
  exact eikonalNorm_waveSeparatedAction _ _ _ hm hlam₁ x
    (hasDerivAt_b2AntiderivG hα (mem_b2Domain_iff.mp x.2).1) hx3 hD

/-- Complete separated test-particle Hamilton–Jacobi action `S₁` for model B2 at `α = 1`. -/
def b2ActionOne (m lam₁ lam₂ lam₃ F₀ : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  waveSeparatedAction b2AntiderivGOne m lam₁ lam₂ lam₃ F₀ x

theorem b2ActionOne_def (m lam₁ lam₂ lam₃ F₀ : ℝ) (x : Fin 4 → ℝ) :
    b2ActionOne m lam₁ lam₂ lam₃ F₀ x =
      waveSeparatedAction b2AntiderivGOne m lam₁ lam₂ lam₃ F₀ x := by rw [b2ActionOne]

/-- `b2ActionOne` solves the Hamilton–Jacobi PDE `g(∇S₁, ∇S₁) = m²` on `b2Metric 1`. -/
theorem eikonalNorm_b2ActionOne {m lam₁ lam₂ lam₃ F₀ : ℝ}
    (hm : 0 < m) (hlam₁ : lam₁ ≠ 0) (x : b2Domain)
    (hx3 : 0 < (x : Fin 4 → ℝ) 3) (hD : 0 < m ^ 2 - lam₃ * ((x : Fin 4 → ℝ) 3) ^ 2) :
    (b2Metric 1).eikonalNorm
        (fun y : b2Domain ↦ b2ActionOne m lam₁ lam₂ lam₃ F₀ (y : Fin 4 → ℝ)) x = m ^ 2 := by
  rw [b2Metric_def]
  exact eikonalNorm_waveSeparatedAction _ _ _ hm hlam₁ x
    (hasDerivAt_b2AntiderivGOne (mem_b2Domain_iff.mp x.2).1) hx3 hD

/-- Derivative of `b2Action` with respect to `λ₁` (`∂S/∂λ₁`). -/
theorem hasDerivAt_b2Action_lam₁ {α m lam₁ lam₂ lam₃ c₁ : ℝ} {F : ℝ → ℝ}
    (hlam₁ : lam₁ ≠ 0) (hF : HasDerivAt F c₁ lam₁) {x : Fin 4 → ℝ} (hx0 : 0 < x 0) :
    HasDerivAt (fun l₁ ↦ b2Action α m l₁ lam₂ lam₃ (F l₁) x)
      (x 1 - (x 0 / (2 * lam₁ ^ 2)) * (lam₃ + lam₂ ^ 2 * (x 0) ^ (-α) / (α - 1)) + c₁)
      lam₁ := by
  have hd := hasDerivAt_waveSeparatedAction_lam₁ (G := b2AntiderivG α) (m := m) (lam₂ := lam₂)
    (lam₃ := lam₃) hlam₁ hF x
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun l₁ ↦
    (b2Action_def α m l₁ lam₂ lam₃ (F l₁) x).symm)).congr_deriv ?_
  rw [b2AntiderivG_apply, ← mul_rpow_neg_eq hx0]; ring

/-- Derivative of `b2Action` with respect to `λ₂` (`∂S/∂λ₂`). -/
theorem hasDerivAt_b2Action_lam₂ {α m lam₁ lam₂ lam₃ c₂ : ℝ} {F : ℝ → ℝ}
    (hlam₁ : lam₁ ≠ 0) (hF : HasDerivAt F c₂ lam₂) (x : Fin 4 → ℝ) :
    HasDerivAt (fun l₂ ↦ b2Action α m lam₁ l₂ lam₃ (F l₂) x)
      (x 2 + (lam₂ / (lam₁ * (α - 1))) * (x 0) ^ (1 - α) + c₂) lam₂ := by
  have hd := hasDerivAt_waveSeparatedAction_lam₂ (G := b2AntiderivG α) (m := m) (lam₁ := lam₁)
    (lam₃ := lam₃) hlam₁ hF x
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun l₂ ↦
    (b2Action_def α m lam₁ l₂ lam₃ (F l₂) x).symm)).congr_deriv ?_
  rw [b2AntiderivG_apply]; simp only [div_eq_mul_inv, mul_inv]; ring

/-- Derivative of `b2Action` with respect to `λ₃` (`∂S/∂λ₃`). -/
theorem hasDerivAt_b2Action_lam₃ {α m lam₁ lam₂ lam₃ c₃ : ℝ} {F : ℝ → ℝ}
    (hm : 0 < m) (x : Fin 4 → ℝ) (hD : 0 < m ^ 2 - lam₃ * (x 3) ^ 2)
    (hF : HasDerivAt F c₃ lam₃) :
    HasDerivAt (fun l₃ ↦ b2Action α m lam₁ lam₂ l₃ (F l₃) x)
      (x 0 / (2 * lam₁) - (x 3) ^ 2 / (2 * (m + Real.sqrt (m ^ 2 - lam₃ * (x 3) ^ 2))) + c₃)
      lam₃ :=
  (hasDerivAt_waveSeparatedAction_lam₃ (G := b2AntiderivG α) (lam₁ := lam₁) (lam₂ := lam₂)
    hm x hD hF).congr_of_eventuallyEq (Eventually.of_forall fun l₃ ↦
      (b2Action_def α m lam₁ lam₂ l₃ (F l₃) x).symm)

/-! ### 3. Repaired Proper Time, Printed `α = 1` Formula, and Counterexample -/

/-- Repaired unit-mass (`m = 1`) proper-time integral `τ = S` for model B2 with `α ≠ 1`. -/
def b2ProperTime (α lam₁ lam₂ lam₃ : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  b2Action α 1 lam₁ lam₂ lam₃ 0 x

theorem b2ProperTime_def (α lam₁ lam₂ lam₃ : ℝ) (x : Fin 4 → ℝ) :
    b2ProperTime α lam₁ lam₂ lam₃ x = b2Action α 1 lam₁ lam₂ lam₃ 0 x := by rw [b2ProperTime]

/-- The repaired proper-time integral `b2ProperTime` satisfies unit eikonal norm `1` on
`b2Metric α` for every `α ≠ 1`. -/
theorem eikonalNorm_b2ProperTime {α lam₁ lam₂ lam₃ : ℝ} (hα : α ≠ 1) (hlam₁ : lam₁ ≠ 0)
    (x : b2Domain) (hx3 : 0 < (x : Fin 4 → ℝ) 3)
    (hD : 0 < 1 - lam₃ * ((x : Fin 4 → ℝ) 3) ^ 2) :
    (b2Metric α).eikonalNorm
        (fun y : b2Domain ↦ b2ProperTime α lam₁ lam₂ lam₃ (y : Fin 4 → ℝ)) x = 1 := by
  simpa [b2ProperTime_def] using eikonalNorm_b2Action (α := α) (m := 1) (lam₁ := lam₁)
    (lam₂ := lam₂) (lam₃ := lam₃) (F₀ := 0) hα one_pos hlam₁ x hx3 (by simpa using hD)

/-- Rescaled action `b2Action / m` also has unit eikonal norm `1` on `b2Metric α` (`α ≠ 1`). -/
theorem eikonalNorm_b2Action_div_m {α m lam₁ lam₂ lam₃ F₀ : ℝ}
    (hα : α ≠ 1) (hm : 0 < m) (hlam₁ : lam₁ ≠ 0) (x : b2Domain)
    (hx3 : 0 < (x : Fin 4 → ℝ) 3) (hD : 0 < m ^ 2 - lam₃ * ((x : Fin 4 → ℝ) 3) ^ 2) :
    (b2Metric α).eikonalNorm
        (fun y : b2Domain ↦ b2Action α m lam₁ lam₂ lam₃ F₀ (y : Fin 4 → ℝ) / m) x = 1 := by
  have heq : (fun y : b2Domain ↦ b2Action α m lam₁ lam₂ lam₃ F₀ (y : Fin 4 → ℝ) / m) =
      fun y : b2Domain ↦
        waveSeparatedActionBranch 1 (b2AntiderivG α) m lam₁ lam₂ lam₃ F₀ (y : Fin 4 → ℝ) / m :=
    funext fun y ↦ by rw [b2Action_def, waveSeparatedAction_def, waveSeparatedActionBranch_def,
      one_mul]
  rw [b2Metric_def, heq]
  exact eikonalNorm_waveSeparatedActionBranch_div_m (σ := 1) _ _ _ (by norm_num) hm hlam₁ x
    (hasDerivAt_b2AntiderivG hα (mem_b2Domain_iff.mp x.2).1) hx3 hD

/-- Printed unit-mass proper-time expression using `log x⁰`. -/
def b2PrintedProperTime (lam₁ lam₂ lam₃ : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  (1 / (2 * lam₁)) * (lam₃ * x 0 - lam₂ ^ 2 * Real.log (x 0)) +
    lam₁ * x 1 + lam₂ * x 2 + Real.sqrt (1 - lam₃ * (x 3) ^ 2) + Real.log (x 3) -
    Real.log (1 + Real.sqrt (1 - lam₃ * (x 3) ^ 2))

theorem b2PrintedProperTime_def (lam₁ lam₂ lam₃ : ℝ) (x : Fin 4 → ℝ) :
    b2PrintedProperTime lam₁ lam₂ lam₃ x =
      (1 / (2 * lam₁)) * (lam₃ * x 0 - lam₂ ^ 2 * Real.log (x 0)) +
        lam₁ * x 1 + lam₂ * x 2 + Real.sqrt (1 - lam₃ * (x 3) ^ 2) + Real.log (x 3) -
        Real.log (1 + Real.sqrt (1 - lam₃ * (x 3) ^ 2)) := by rw [b2PrintedProperTime]

/-- The printed proper-time expression coincides identically with `b2ActionOne 1 ... 0`. -/
theorem b2ActionOne_one_eq_b2PrintedProperTime (lam₁ lam₂ lam₃ : ℝ) (x : Fin 4 → ℝ) :
    b2ActionOne 1 lam₁ lam₂ lam₃ 0 x = b2PrintedProperTime lam₁ lam₂ lam₃ x := by
  rw [b2ActionOne_def, waveSeparatedAction_def, waveRadialS₃_def, b2AntiderivGOne_apply,
    b2PrintedProperTime_def]
  simp only [one_pow, one_mul, add_zero]; ring

/-- Exact eikonal norm of `b2PrintedProperTime` on `b2Metric α` for any exponent `α`. -/
theorem eikonalNorm_b2PrintedProperTime_eq {α lam₁ lam₂ lam₃ : ℝ} (hlam₁ : lam₁ ≠ 0)
    (x : b2Domain) (hx3 : 0 < (x : Fin 4 → ℝ) 3)
    (hD : 0 < 1 - lam₃ * ((x : Fin 4 → ℝ) 3) ^ 2) :
    (b2Metric α).eikonalNorm
        (fun y : b2Domain ↦ b2PrintedProperTime lam₁ lam₂ lam₃ (y : Fin 4 → ℝ)) x =
      1 + ((x : Fin 4 → ℝ) 3) ^ 2 * lam₂ ^ 2 *
        (1 / ((x : Fin 4 → ℝ) 0) ^ α - 1 / (x : Fin 4 → ℝ) 0) := by
  have hx0 : 0 < (x : Fin 4 → ℝ) 0 := (mem_b2Domain_iff.mp x.2).1
  have hS : HasFDerivAt (b2PrintedProperTime lam₁ lam₂ lam₃)
      (((lam₃ - lam₂ ^ 2 / b2Profile 1 (x.1 0)) / (2 * lam₁)) • waveCoordProj 0 +
        lam₁ • waveCoordProj 1 + lam₂ • waveCoordProj 2 +
        (1 * (Real.sqrt (1 ^ 2 - lam₃ * (x.1 3) ^ 2) / x.1 3)) • waveCoordProj 3) x.1 := by
    have h0 := hasFDerivAt_waveSeparatedActionBranch (σ := 1) (G := b2AntiderivGOne)
      (f := b2Profile 1) (m := 1) (lam₁ := lam₁) (lam₂ := lam₂) (lam₃ := lam₃) (F₀ := 0)
      one_pos (hasDerivAt_b2AntiderivGOne hx0) hx3 (by simpa using hD)
    refine h0.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
    rw [b2PrintedProperTime_def, waveSeparatedActionBranch_def, waveRadialS₃_def,
      b2AntiderivGOne_apply]
    simp only [one_pow, one_mul, add_zero]; ring
  rw [b2Metric_def, eikonalNorm_waveMetric_eq, hS.fderiv]
  simp only [add_apply, smul_apply, waveCoordProj_apply, smul_eq_mul, b2Profile_apply,
    Real.rpow_one, one_pow, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    mul_one, mul_zero, add_zero, zero_add]
  have hsq : Real.sqrt (1 - (x.1 3) ^ 2 * lam₃) ^ 2 = 1 - lam₃ * (x.1 3) ^ 2 := by
    rw [mul_comm ((x.1 3) ^ 2) lam₃]; exact Real.sq_sqrt hD.le
  have hf_ne : ((x : Fin 4 → ℝ) 0) ^ α ≠ 0 := (Real.rpow_pos_of_pos hx0 α).ne'
  field_simp [hlam₁, hx0.ne', hx3.ne', hf_ne]; rw [hsq]; ring

/-- For `α = 1`, `b2PrintedProperTime` is the exact unit-eikonal-norm proper-time integral on
`b2Metric 1`. -/
theorem eikonalNorm_b2PrintedProperTime_one {lam₁ lam₂ lam₃ : ℝ} (hlam₁ : lam₁ ≠ 0)
    (x : b2Domain) (hx3 : 0 < (x : Fin 4 → ℝ) 3)
    (hD : 0 < 1 - lam₃ * ((x : Fin 4 → ℝ) 3) ^ 2) :
    (b2Metric 1).eikonalNorm
        (fun y : b2Domain ↦ b2PrintedProperTime lam₁ lam₂ lam₃ (y : Fin 4 → ℝ)) x = 1 := by
  rw [eikonalNorm_b2PrintedProperTime_eq hlam₁ x hx3 hD, Real.rpow_one]; ring

/-- **Genuine-carrier counterexample to the printed proper-time formula for `α ≠ 1`**: on
`b2Metric (1/2)` (satisfying the radiation bound `0 < α < 2`) at `x = (4, 0, 0, 1) ∈ b2Domain`
with `(λ₁, λ₂, λ₃) = (1, 1, 1/2)`, `b2PrintedProperTime` has eikonal norm `5 / 4 ≠ 1`. -/
theorem b2_printed_eq36_counterexample :
    let α : ℝ := 1 / 2
    let x : Fin 4 → ℝ := ![4, 0, 0, 1]
    0 < α ∧ α < 2 ∧ α ≠ 1 ∧ 0 < x 3 ∧ 0 < 1 - (1 / 2 : ℝ) * (x 3) ^ 2 ∧
      (b2Metric α).eikonalNorm
        (fun y : b2Domain ↦ b2PrintedProperTime 1 1 (1 / 2) (y : Fin 4 → ℝ))
        ⟨x, by simp [x]⟩ ≠ 1 := by
  intro α x
  refine ⟨by norm_num [α], by norm_num [α], by norm_num [α], by simp [x], by norm_num [x], ?_⟩
  have he := eikonalNorm_b2PrintedProperTime_eq (α := α) (lam₁ := 1) (lam₂ := 1) (lam₃ := 1 / 2)
    one_ne_zero ⟨x, by simp [x]⟩ (by simp [x]) (by norm_num [x])
  have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
    rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [x, α, Matrix.cons_val_zero, Matrix.cons_val] at he
  rw [h4] at he; rw [he]; norm_num

/-! ### 4. Proper-Time Geodesics in Bounded (`λ₃ > 0`) and Unbounded (`λ₃ < 0`) Regimes -/

private theorem waveGeodesicPosCoord_mem_b2Domain (G : ℝ → ℝ) (m lam₁ lam₂ lam₃ c₁ c₂ c₃ : ℝ)
    (hm : 0 < m) (hlam₁ : 0 < lam₁) (hlam₃ : 0 < lam₃) (hc₃ : c₃ ≤ 0) (τ : ℝ) :
    waveGeodesicPosCoord G m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ ∈ b2Domain := by
  have hx0 := waveGeodesicPosCoord_x0_mem_Ioo G m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁ hlam₃ τ
  have hneg : 0 ≤ -2 * lam₁ * c₃ := by nlinarith
  have hx3 : 0 < waveGeodesicPosCoord G m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ 3 := by
    rw [waveGeodesicPosCoord_three]
    exact div_pos hm (mul_pos (Real.sqrt_pos.mpr hlam₃) (Real.cosh_pos τ))
  rw [mem_b2Domain_iff]; exact ⟨by linarith [hx0.1], hx3.ne'⟩

private theorem waveGeodesicNegCoord_mem_b2Domain (G : ℝ → ℝ) (m lam₁ lam₂ lam₃ c₁ c₂ c₃ : ℝ)
    (hm : 0 < m) (hlam₁ : 0 < lam₁) (hlam₃ : lam₃ < 0) (hc₃ : c₃ ≤ 0) {τ : ℝ} (hτ : τ < 0) :
    waveGeodesicNegCoord G m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ ∈ b2Domain := by
  have hexp : 1 < Real.exp (-2 * τ) := Real.one_lt_exp_iff.mpr (by linarith)
  have hden : 0 < -lam₃ * (Real.exp (-2 * τ) - 1) := mul_pos (neg_pos.mpr hlam₃) (by linarith)
  have hnum : 0 < 2 * lam₁ * m := mul_pos (mul_pos two_pos hlam₁) hm
  have hneg : 0 ≤ -2 * lam₁ * c₃ := by nlinarith
  have hx0 : 0 < waveGeodesicNegCoord G m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ 0 := by
    rw [waveGeodesicNegCoord_zero]; linarith [div_pos hnum hden]
  have hx3 : 0 < waveGeodesicNegCoord G m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ 3 := by
    rw [waveGeodesicNegCoord_three]
    exact div_pos hm (mul_pos (Real.sqrt_pos.mpr (neg_pos.mpr hlam₃))
      (Real.sinh_pos_iff.mpr (neg_pos.mpr hτ)))
  rw [mem_b2Domain_iff]; exact ⟨hx0, hx3.ne'⟩

/-- Proper-time geodesic coordinates for model B2 (`α ≠ 1`) in the bounded regime `λ₃ > 0`. -/
def b2GeodesicPosCoord (α m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ : ℝ) : Fin 4 → ℝ :=
  waveGeodesicPosCoord (b2AntiderivG α) m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ

theorem b2GeodesicPosCoord_def (α m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ : ℝ) :
    b2GeodesicPosCoord α m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ =
      waveGeodesicPosCoord (b2AntiderivG α) m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ := by
  rw [b2GeodesicPosCoord]

/-- Every point of `b2GeodesicPosCoord` lies inside `b2Domain` for all `τ ∈ ℝ` whenever
`m > 0`, `λ₁ > 0`, `λ₃ > 0`, and `c₃ ≤ 0`. -/
theorem b2GeodesicPosCoord_mem_b2Domain (α m lam₁ lam₂ lam₃ c₁ c₂ c₃ : ℝ)
    (hm : 0 < m) (hlam₁ : 0 < lam₁) (hlam₃ : 0 < lam₃) (hc₃ : c₃ ≤ 0) (τ : ℝ) :
    b2GeodesicPosCoord α m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ ∈ b2Domain :=
  waveGeodesicPosCoord_mem_b2Domain (b2AntiderivG α) m lam₁ lam₂ lam₃ c₁ c₂ c₃
    hm hlam₁ hlam₃ hc₃ τ

/-- Global proper-time geodesic curve `γ : ℝ → b2Domain` for model B2 (`α ≠ 1`, `λ₃ > 0`). -/
def b2GeodesicPos (α m lam₁ lam₂ lam₃ c₁ c₂ c₃ : ℝ)
    (hm : 0 < m) (hlam₁ : 0 < lam₁) (hlam₃ : 0 < lam₃) (hc₃ : c₃ ≤ 0) (τ : ℝ) : b2Domain :=
  ⟨b2GeodesicPosCoord α m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ,
    b2GeodesicPosCoord_mem_b2Domain α m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁ hlam₃ hc₃ τ⟩

@[simp] theorem b2GeodesicPos_coe (α m lam₁ lam₂ lam₃ c₁ c₂ c₃ : ℝ)
    (hm : 0 < m) (hlam₁ : 0 < lam₁) (hlam₃ : 0 < lam₃) (hc₃ : c₃ ≤ 0) (τ : ℝ) :
    (b2GeodesicPos α m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁ hlam₃ hc₃ τ : Fin 4 → ℝ) =
      b2GeodesicPosCoord α m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ := by rw [b2GeodesicPos]

/-- Global unit-speed Levi-Civita geodesic theorem for `b2GeodesicPos` on `b2Metric α`
(`α ≠ 1`). -/
theorem isPseudoGeodesicCurveOn_b2GeodesicPos {α : ℝ} (hα : α ≠ 1)
    (m lam₁ lam₂ lam₃ c₁ c₂ c₃ : ℝ)
    (hm : 0 < m) (hlam₁ : 0 < lam₁) (hlam₃ : 0 < lam₃) (hc₃ : c₃ ≤ 0) :
    let γ := b2GeodesicPos α m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁ hlam₃ hc₃
    (b2Metric α).IsPseudoGeodesicCurveOn γ univ ∧
      ∀ τ : ℝ, b2Metric α (γ τ) (curveVelocity 𝓘(ℝ, Fin 4 → ℝ) γ τ)
        (curveVelocity 𝓘(ℝ, Fin 4 → ℝ) γ τ) = 1 := by
  rw [b2Metric_def]
  exact isPseudoGeodesicCurveOn_waveGeodesicPos isOpen_Ioi (f := b2Profile α) (G := b2AntiderivG α)
    (fun _ hx ↦ contDiffAt_b2Profile (mem_b2Domain_iff.mp hx).1)
    (fun _ hx ↦ b2Profile_pos (mem_b2Domain_iff.mp hx).1)
    (fun _ hx ↦ (mem_b2Domain_iff.mp hx).2)
    (contDiffOn_b2AntiderivG α) (fun _ ht ↦ hasDerivAt_b2AntiderivG hα ht)
    m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁.ne' hlam₃
    (fun τ ↦ b2GeodesicPosCoord_mem_b2Domain α m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁ hlam₃ hc₃ τ)
    (fun τ ↦ (mem_b2Domain_iff.mp
      (b2GeodesicPosCoord_mem_b2Domain α m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁ hlam₃ hc₃ τ)).1)

/-- Along `τ < 0`, `b2GeodesicPos` satisfies all three exact Hamilton–Jacobi trajectory relations
`∂S/∂λ_a = 0` (`a = 1, 2, 3`). -/
theorem b2GeodesicPos_satisfies_hj_eqs (α m lam₁ lam₂ lam₃ c₁ c₂ c₃ : ℝ)
    (hm : 0 < m) (hlam₁ : 0 < lam₁) (hlam₃ : 0 < lam₃) (hc₃ : c₃ ≤ 0) {τ : ℝ} (hτ : τ < 0) :
    let x := (b2GeodesicPos α m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁ hlam₃ hc₃ τ : Fin 4 → ℝ)
    0 < m ^ 2 - lam₃ * (x 3) ^ 2 ∧
      x 1 - (x 0 / (2 * lam₁ ^ 2)) * (lam₃ + lam₂ ^ 2 * (x 0) ^ (-α) / (α - 1)) + c₁ = 0 ∧
      x 2 + (lam₂ / (lam₁ * (α - 1))) * (x 0) ^ (1 - α) + c₂ = 0 ∧
      x 0 / (2 * lam₁) - (x 3) ^ 2 / (2 * (m + Real.sqrt (m ^ 2 - lam₃ * (x 3) ^ 2))) + c₃ = 0 := by
  intro x
  have hhj := waveGeodesicPosCoord_satisfies_hj_eqs (b2AntiderivG α) m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ
    hm hlam₁.ne' hlam₃ hτ
  have hx0 : 0 < x 0 :=
    (mem_b2Domain_iff.mp (b2GeodesicPos α m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁ hlam₃ hc₃ τ).2).1
  exact ⟨hhj.1, hj_eq1_of_b2 hx0 hhj.2.1, hj_eq2_of_b2 hhj.2.2.1, hhj.2.2.2⟩

/-- Non-vacuous witness for `b2GeodesicPos` on `b2Metric (1/2)` with parameters
`(m, λ₁, λ₂, λ₃, c₁, c₂, c₃) = (1, 1, 1, 1, 0, 0, -1)`. -/
theorem b2GeodesicPos_witness :
    let α : ℝ := 1 / 2
    let γ := b2GeodesicPos α 1 1 1 1 0 0 (-1) one_pos one_pos one_pos (by norm_num)
    0 < α ∧ α < 2 ∧ α ≠ 1 ∧
      (b2Metric α).IsPseudoGeodesicCurveOn γ univ ∧
      (∀ τ : ℝ, b2Metric α (γ τ) (curveVelocity 𝓘(ℝ, Fin 4 → ℝ) γ τ)
        (curveVelocity 𝓘(ℝ, Fin 4 → ℝ) γ τ) = 1) ∧
      (∀ τ < 0,
        let x := (γ τ : Fin 4 → ℝ)
        x 1 - (x 0 / (2 * 1 ^ 2)) * (1 + 1 ^ 2 * (x 0) ^ (-α) / (α - 1)) + 0 = 0 ∧
          x 2 + (1 / (1 * (α - 1))) * (x 0) ^ (1 - α) + 0 = 0 ∧
          x 0 / (2 * 1) -
            (x 3) ^ 2 / (2 * (1 + Real.sqrt (1 ^ 2 - 1 * (x 3) ^ 2))) + (-1) = 0) := by
  intro α γ
  have hgeo := isPseudoGeodesicCurveOn_b2GeodesicPos (α := α) (by norm_num [α])
    1 1 1 1 0 0 (-1) one_pos one_pos one_pos (by norm_num)
  exact ⟨by norm_num [α], by norm_num [α], by norm_num [α], hgeo.1, hgeo.2,
    fun τ hτ ↦ (b2GeodesicPos_satisfies_hj_eqs α 1 1 1 1 0 0 (-1)
      one_pos one_pos one_pos (by norm_num) hτ).2⟩

/-- Bounded-regime proper-time geodesic coordinates for `α = 1`. -/
def b2GeodesicPosOneCoord (m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ : ℝ) : Fin 4 → ℝ :=
  waveGeodesicPosCoord b2AntiderivGOne m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ

theorem b2GeodesicPosOneCoord_mem_b2Domain (m lam₁ lam₂ lam₃ c₁ c₂ c₃ : ℝ)
    (hm : 0 < m) (hlam₁ : 0 < lam₁) (hlam₃ : 0 < lam₃) (hc₃ : c₃ ≤ 0) (τ : ℝ) :
    b2GeodesicPosOneCoord m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ ∈ b2Domain :=
  waveGeodesicPosCoord_mem_b2Domain b2AntiderivGOne m lam₁ lam₂ lam₃ c₁ c₂ c₃
    hm hlam₁ hlam₃ hc₃ τ

/-- Global proper-time geodesic curve `γ : ℝ → b2Domain` for `α = 1` and `λ₃ > 0`. -/
def b2GeodesicPosOne (m lam₁ lam₂ lam₃ c₁ c₂ c₃ : ℝ)
    (hm : 0 < m) (hlam₁ : 0 < lam₁) (hlam₃ : 0 < lam₃) (hc₃ : c₃ ≤ 0) (τ : ℝ) : b2Domain :=
  ⟨b2GeodesicPosOneCoord m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ,
    b2GeodesicPosOneCoord_mem_b2Domain m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁ hlam₃ hc₃ τ⟩

/-- Global unit-speed Levi-Civita geodesic theorem for `b2GeodesicPosOne` on `b2Metric 1`. -/
theorem isPseudoGeodesicCurveOn_b2GeodesicPosOne (m lam₁ lam₂ lam₃ c₁ c₂ c₃ : ℝ)
    (hm : 0 < m) (hlam₁ : 0 < lam₁) (hlam₃ : 0 < lam₃) (hc₃ : c₃ ≤ 0) :
    let γ := b2GeodesicPosOne m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁ hlam₃ hc₃
    (b2Metric 1).IsPseudoGeodesicCurveOn γ univ ∧
      ∀ τ : ℝ, b2Metric 1 (γ τ) (curveVelocity 𝓘(ℝ, Fin 4 → ℝ) γ τ)
        (curveVelocity 𝓘(ℝ, Fin 4 → ℝ) γ τ) = 1 := by
  rw [b2Metric_def]
  exact isPseudoGeodesicCurveOn_waveGeodesicPos isOpen_Ioi (f := b2Profile 1) (G := b2AntiderivGOne)
    (fun _ hx ↦ contDiffAt_b2Profile (mem_b2Domain_iff.mp hx).1)
    (fun _ hx ↦ b2Profile_pos (mem_b2Domain_iff.mp hx).1)
    (fun _ hx ↦ (mem_b2Domain_iff.mp hx).2)
    contDiffOn_b2AntiderivGOne (fun _ ht ↦ hasDerivAt_b2AntiderivGOne ht)
    m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁.ne' hlam₃
    (fun τ ↦ b2GeodesicPosOneCoord_mem_b2Domain m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁ hlam₃ hc₃ τ)
    (fun τ ↦ (mem_b2Domain_iff.mp
      (b2GeodesicPosOneCoord_mem_b2Domain m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁ hlam₃ hc₃ τ)).1)

/-- Unbounded-regime proper-time geodesic coordinates for model B2 (`λ₃ < 0`, `τ < 0`). -/
def b2GeodesicNegCoord (α m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ : ℝ) : Fin 4 → ℝ :=
  waveGeodesicNegCoord (b2AntiderivG α) m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ

theorem b2GeodesicNegCoord_def (α m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ : ℝ) :
    b2GeodesicNegCoord α m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ =
      waveGeodesicNegCoord (b2AntiderivG α) m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ := by
  rw [b2GeodesicNegCoord]

/-- On `τ < 0`, `b2GeodesicNegCoord` stays inside `b2Domain` when `m > 0`, `λ₁ > 0`, `λ₃ < 0`,
and `c₃ ≤ 0`. -/
theorem b2GeodesicNegCoord_mem_b2Domain (α m lam₁ lam₂ lam₃ c₁ c₂ c₃ : ℝ)
    (hm : 0 < m) (hlam₁ : 0 < lam₁) (hlam₃ : lam₃ < 0) (hc₃ : c₃ ≤ 0) {τ : ℝ} (hτ : τ < 0) :
    b2GeodesicNegCoord α m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ ∈ b2Domain :=
  waveGeodesicNegCoord_mem_b2Domain (b2AntiderivG α) m lam₁ lam₂ lam₃ c₁ c₂ c₃
    hm hlam₁ hlam₃ hc₃ hτ

/-- Unbounded-regime (`λ₃ < 0`) geodesic curve `γ : ℝ → b2Domain` (valid on `Iio 0`). -/
def b2GeodesicNeg (α m lam₁ lam₂ lam₃ c₁ c₂ c₃ : ℝ)
    (hm : 0 < m) (hlam₁ : 0 < lam₁) (hlam₃ : lam₃ < 0) (hc₃ : c₃ ≤ 0) (τ : ℝ) : b2Domain :=
  if hτ : τ < 0 then
    ⟨b2GeodesicNegCoord α m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ,
      b2GeodesicNegCoord_mem_b2Domain α m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁ hlam₃ hc₃ hτ⟩
  else
    ⟨b2GeodesicNegCoord α m lam₁ lam₂ lam₃ c₁ c₂ c₃ (-1),
      b2GeodesicNegCoord_mem_b2Domain α m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁ hlam₃ hc₃
        (by norm_num)⟩

theorem b2GeodesicNeg_coe_of_neg (α m lam₁ lam₂ lam₃ c₁ c₂ c₃ : ℝ)
    (hm : 0 < m) (hlam₁ : 0 < lam₁) (hlam₃ : lam₃ < 0) (hc₃ : c₃ ≤ 0) {τ : ℝ} (hτ : τ < 0) :
    (b2GeodesicNeg α m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁ hlam₃ hc₃ τ : Fin 4 → ℝ) =
      b2GeodesicNegCoord α m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ := by simp [b2GeodesicNeg, hτ]

/-- On `τ < 0` with `λ₃ < 0` and `α ≠ 1`, `b2GeodesicNeg` satisfies all three exact Hamilton–Jacobi
trajectory equations and is a unit-speed Levi-Civita geodesic of `b2Metric α` on `Iio 0`. -/
theorem isPseudoGeodesicCurveOn_b2GeodesicNeg {α : ℝ} (hα : α ≠ 1)
    (m lam₁ lam₂ lam₃ c₁ c₂ c₃ : ℝ)
    (hm : 0 < m) (hlam₁ : 0 < lam₁) (hlam₃ : lam₃ < 0) (hc₃ : c₃ ≤ 0) :
    let γ := b2GeodesicNeg α m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁ hlam₃ hc₃
    (∀ τ < 0,
        let x := (γ τ : Fin 4 → ℝ)
        x 1 - (x 0 / (2 * lam₁ ^ 2)) * (lam₃ + lam₂ ^ 2 * (x 0) ^ (-α) / (α - 1)) + c₁ = 0 ∧
          x 2 + (lam₂ / (lam₁ * (α - 1))) * (x 0) ^ (1 - α) + c₂ = 0 ∧
          x 0 / (2 * lam₁) -
            (x 3) ^ 2 / (2 * (m + Real.sqrt (m ^ 2 - lam₃ * (x 3) ^ 2))) + c₃ = 0) ∧
      (b2Metric α).IsPseudoGeodesicCurveOn γ (Iio 0) ∧
      ∀ τ ∈ Iio (0 : ℝ),
        b2Metric α (γ τ) (curveVelocityWithin 𝓘(ℝ, Fin 4 → ℝ) γ (Iio 0) τ)
          (curveVelocityWithin 𝓘(ℝ, Fin 4 → ℝ) γ (Iio 0) τ) = 1 := by
  have hgeo := isPseudoGeodesicCurveOn_waveGeodesicNeg isOpen_Ioi (f := b2Profile α)
    (G := b2AntiderivG α) (fun _ hx ↦ contDiffAt_b2Profile (mem_b2Domain_iff.mp hx).1)
    (fun _ hx ↦ b2Profile_pos (mem_b2Domain_iff.mp hx).1)
    (fun _ hx ↦ (mem_b2Domain_iff.mp hx).2)
    ((contDiffOn_b2AntiderivG α).of_le (by simp)) (fun _ ht ↦ hasDerivAt_b2AntiderivG hα ht)
    m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁.ne' hlam₃
    (fun τ hτ ↦ b2GeodesicNegCoord_mem_b2Domain α m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁ hlam₃ hc₃ hτ)
    (fun τ hτ ↦ (mem_b2Domain_iff.mp
      (b2GeodesicNegCoord_mem_b2Domain α m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁ hlam₃ hc₃ hτ)).1)
  refine ⟨fun τ hτ ↦ ?_, ?_, ?_⟩
  · have hx0 : 0 < b2GeodesicNegCoord α m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ 0 :=
      (mem_b2Domain_iff.mp (b2GeodesicNegCoord_mem_b2Domain α m lam₁ lam₂ lam₃ c₁ c₂ c₃
        hm hlam₁ hlam₃ hc₃ hτ)).1
    rcases hgeo.1 τ hτ with ⟨he1, he2, he3⟩
    rw [b2GeodesicNeg_coe_of_neg α m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁ hlam₃ hc₃ hτ,
      b2GeodesicNegCoord_def]
    exact ⟨hj_eq1_of_b2 hx0 he1, hj_eq2_of_b2 he2, he3⟩
  · rw [b2Metric_def]; exact hgeo.2.1
  · intro τ hτ; rw [b2Metric_def]; exact hgeo.2.2 τ hτ

/-- Infinite radial escape `x³(τ) → +∞` as `τ → 0⁻` in the unbounded regime `λ₃ < 0`. -/
theorem tendsto_b2GeodesicNeg_x3_atTop (α m lam₁ lam₂ lam₃ c₁ c₂ c₃ : ℝ)
    (hm : 0 < m) (hlam₁ : 0 < lam₁) (hlam₃ : lam₃ < 0) (hc₃ : c₃ ≤ 0) :
    Tendsto
      (fun τ ↦ (b2GeodesicNeg α m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁ hlam₃ hc₃ τ : Fin 4 → ℝ) 3)
      (𝓝[<] 0) atTop := by
  have ht := tendsto_waveGeodesicNegCoord_x3_atTop (b2AntiderivG α) m lam₁ lam₂ lam₃ c₁ c₂ c₃
    hm hlam₃
  refine ht.congr' (eventually_nhdsWithin_of_forall fun τ (hτ : τ < 0) ↦ ?_)
  dsimp only
  rw [b2GeodesicNeg_coe_of_neg α m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁ hlam₃ hc₃ hτ,
    b2GeodesicNegCoord_def]

/-- Unbounded-regime proper-time geodesic coordinates for `α = 1` (`λ₃ < 0`). -/
def b2GeodesicNegOneCoord (m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ : ℝ) : Fin 4 → ℝ :=
  waveGeodesicNegCoord b2AntiderivGOne m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ

theorem b2GeodesicNegOneCoord_mem_b2Domain (m lam₁ lam₂ lam₃ c₁ c₂ c₃ : ℝ)
    (hm : 0 < m) (hlam₁ : 0 < lam₁) (hlam₃ : lam₃ < 0) (hc₃ : c₃ ≤ 0) {τ : ℝ} (hτ : τ < 0) :
    b2GeodesicNegOneCoord m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ ∈ b2Domain :=
  waveGeodesicNegCoord_mem_b2Domain b2AntiderivGOne m lam₁ lam₂ lam₃ c₁ c₂ c₃
    hm hlam₁ hlam₃ hc₃ hτ

/-- Unbounded-regime (`λ₃ < 0`) geodesic curve `γ : ℝ → b2Domain` for `α = 1`. -/
def b2GeodesicNegOne (m lam₁ lam₂ lam₃ c₁ c₂ c₃ : ℝ)
    (hm : 0 < m) (hlam₁ : 0 < lam₁) (hlam₃ : lam₃ < 0) (hc₃ : c₃ ≤ 0) (τ : ℝ) : b2Domain :=
  if hτ : τ < 0 then
    ⟨b2GeodesicNegOneCoord m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ,
      b2GeodesicNegOneCoord_mem_b2Domain m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁ hlam₃ hc₃ hτ⟩
  else
    ⟨b2GeodesicNegOneCoord m lam₁ lam₂ lam₃ c₁ c₂ c₃ (-1),
      b2GeodesicNegOneCoord_mem_b2Domain m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁ hlam₃ hc₃
        (by norm_num)⟩

/-- Unit-speed Levi-Civita geodesic theorem on `Iio 0` for `b2GeodesicNegOne` on `b2Metric 1`. -/
theorem isPseudoGeodesicCurveOn_b2GeodesicNegOne (m lam₁ lam₂ lam₃ c₁ c₂ c₃ : ℝ)
    (hm : 0 < m) (hlam₁ : 0 < lam₁) (hlam₃ : lam₃ < 0) (hc₃ : c₃ ≤ 0) :
    let γ := b2GeodesicNegOne m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁ hlam₃ hc₃
    (b2Metric 1).IsPseudoGeodesicCurveOn γ (Iio 0) ∧
      ∀ τ ∈ Iio (0 : ℝ),
        b2Metric 1 (γ τ) (curveVelocityWithin 𝓘(ℝ, Fin 4 → ℝ) γ (Iio 0) τ)
          (curveVelocityWithin 𝓘(ℝ, Fin 4 → ℝ) γ (Iio 0) τ) = 1 := by
  have hgeo := isPseudoGeodesicCurveOn_waveGeodesicNeg isOpen_Ioi (f := b2Profile 1)
    (G := b2AntiderivGOne) (fun _ hx ↦ contDiffAt_b2Profile (mem_b2Domain_iff.mp hx).1)
    (fun _ hx ↦ b2Profile_pos (mem_b2Domain_iff.mp hx).1)
    (fun _ hx ↦ (mem_b2Domain_iff.mp hx).2)
    (contDiffOn_b2AntiderivGOne.of_le (by simp)) (fun _ ht ↦ hasDerivAt_b2AntiderivGOne ht)
    m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁.ne' hlam₃
    (fun τ hτ ↦ b2GeodesicNegOneCoord_mem_b2Domain m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁ hlam₃ hc₃ hτ)
    (fun τ hτ ↦ (mem_b2Domain_iff.mp
      (b2GeodesicNegOneCoord_mem_b2Domain m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁ hlam₃ hc₃ hτ)).1)
  rw [b2Metric_def]; exact ⟨hgeo.2.1, hgeo.2.2⟩

/-! ### 5. Turning Points (`λ₃ > 0`) and Counterexample to the Printed `x⁰` Bound -/

/-- Radial turning-point bound `0 < |x³(τ)| ≤ m / √λ₃` attaining `m / √λ₃` at `τ = 0`. -/
theorem b2GeodesicPos_x3_bounds (α m lam₁ lam₂ lam₃ c₁ c₂ c₃ : ℝ)
    (hm : 0 < m) (hlam₁ : 0 < lam₁) (hlam₃ : 0 < lam₃) (hc₃ : c₃ ≤ 0) :
    let γ := b2GeodesicPos α m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁ hlam₃ hc₃
    (∀ τ : ℝ, 0 < |(γ τ : Fin 4 → ℝ) 3| ∧ |(γ τ : Fin 4 → ℝ) 3| ≤ m / Real.sqrt lam₃) ∧
      (γ 0 : Fin 4 → ℝ) 3 = m / Real.sqrt lam₃ :=
  waveGeodesicPosCoord_abs_x3_bounds (b2AntiderivG α) m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₃

/-- Exact open range `(-2 λ₁ c₃, -2 λ₁ c₃ + 2 λ₁ m / λ₃)` of `x⁰(τ)` along `b2GeodesicPos`. -/
theorem b2GeodesicPos_x0_mem_Ioo (α m lam₁ lam₂ lam₃ c₁ c₂ c₃ : ℝ)
    (hm : 0 < m) (hlam₁ : 0 < lam₁) (hlam₃ : 0 < lam₃) (hc₃ : c₃ ≤ 0) (τ : ℝ) :
    (b2GeodesicPos α m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁ hlam₃ hc₃ τ : Fin 4 → ℝ) 0 ∈
      Ioo (-2 * lam₁ * c₃) (-2 * lam₁ * c₃ + 2 * lam₁ * m / lam₃) :=
  waveGeodesicPosCoord_x0_mem_Ioo (b2AntiderivG α) m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁ hlam₃ τ

/-- Along `b2GeodesicPos` (`α ≠ 1`), `x⁰` has no turning point (`ẋ⁰(τ) ≠ 0`), `x³` has its unique
turning point at `τ = 0`, and `x¹` has a turning point iff `λ₂² = λ₃ (x⁰(τ))^α`. -/
theorem b2GeodesicPos_turning_points {α : ℝ} (hα : α ≠ 1)
    (m lam₁ lam₂ lam₃ c₁ c₂ c₃ : ℝ)
    (hm : 0 < m) (hlam₁ : 0 < lam₁) (hlam₃ : 0 < lam₃) (hc₃ : c₃ ≤ 0) (τ : ℝ) :
    let γ := b2GeodesicPos α m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁ hlam₃ hc₃
    deriv (fun t ↦ (γ t : Fin 4 → ℝ) 0) τ ≠ 0 ∧
      (deriv (fun t ↦ (γ t : Fin 4 → ℝ) 1) τ = 0 ↔
        lam₂ ^ 2 = lam₃ * ((γ τ : Fin 4 → ℝ) 0) ^ α) ∧
      (deriv (fun t ↦ (γ t : Fin 4 → ℝ) 3) τ = 0 ↔ τ = 0) := by
  have hx0 : 0 < b2GeodesicPosCoord α m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ 0 :=
    (mem_b2Domain_iff.mp
      (b2GeodesicPosCoord_mem_b2Domain α m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁ hlam₃ hc₃ τ)).1
  have htp := waveGeodesicPosCoord_turning_points (G := b2AntiderivG α) (f := b2Profile α)
    m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ hm hlam₁.ne' hlam₃ (b2Profile_pos hx0)
    (hasDerivAt_b2AntiderivG hα hx0)
  simpa only [b2Profile_apply, b2GeodesicPos_coe, b2GeodesicPosCoord_def] using htp

/-- For `α ≠ 0`, `α ≠ 1`, and `λ₂ ≠ 0`, the turning point condition `ẋ¹(τ) = 0` holds if and only
if `x⁰(τ) = (λ₂² / λ₃)^{1/α}`. -/
theorem b2GeodesicPos_x1_turning_point_iff {α : ℝ} (hα : α ≠ 1) (hα0 : α ≠ 0)
    (m lam₁ lam₂ lam₃ c₁ c₂ c₃ : ℝ)
    (hm : 0 < m) (hlam₁ : 0 < lam₁) (hlam₂ : lam₂ ≠ 0) (hlam₃ : 0 < lam₃) (hc₃ : c₃ ≤ 0)
    (τ : ℝ) :
    let γ := b2GeodesicPos α m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁ hlam₃ hc₃
    deriv (fun t ↦ (γ t : Fin 4 → ℝ) 1) τ = 0 ↔
      (γ τ : Fin 4 → ℝ) 0 = (lam₂ ^ 2 / lam₃) ^ (1 / α) := by
  intro γ
  rw [(b2GeodesicPos_turning_points hα m lam₁ lam₂ lam₃ c₁ c₂ c₃ hm hlam₁ hlam₃ hc₃ τ).2.1]
  have hx0 : 0 < (γ τ : Fin 4 → ℝ) 0 := (mem_b2Domain_iff.mp (γ τ).2).1
  have hq : 0 < lam₂ ^ 2 / lam₃ := div_pos (sq_pos_of_ne_zero hlam₂) hlam₃
  constructor
  · intro h
    have hpow : ((γ τ : Fin 4 → ℝ) 0) ^ α = lam₂ ^ 2 / lam₃ := by
      field_simp [hlam₃.ne']; linarith
    calc (γ τ : Fin 4 → ℝ) 0 = ((γ τ : Fin 4 → ℝ) 0) ^ (α * (1 / α)) := by
          rw [mul_one_div_cancel hα0, Real.rpow_one]
      _ = (((γ τ : Fin 4 → ℝ) 0) ^ α) ^ (1 / α) := Real.rpow_mul hx0.le α (1 / α)
      _ = (lam₂ ^ 2 / lam₃) ^ (1 / α) := by rw [hpow]
  · intro h
    have hpow : ((γ τ : Fin 4 → ℝ) 0) ^ α = lam₂ ^ 2 / lam₃ := by
      rw [h, ← Real.rpow_mul hq.le, one_div_mul_cancel hα0, Real.rpow_one]
    rw [hpow]; field_simp [hlam₃.ne']

/-- **Genuine-carrier counterexample to the printed `x⁰` upper bound**: on `b2Metric (1/2)`
with `(m, λ₁, λ₂, λ₃, c₁, c₂, c₃) = (2, 1, 1, 1, 0, 0, -1)`, `b2GeodesicPos` is a global unit-speed
geodesic satisfying all three trajectory relations on `τ < 0`, yet `x⁰(0) = 4 > 1 = (1²/1)²` (and
`x⁰(τ) > 1` for every `τ : ℝ`). -/
theorem b2_x0_turning_point_counterexample :
    let α : ℝ := 1 / 2
    let γ := b2GeodesicPos α 2 1 1 1 0 0 (-1) (by norm_num) one_pos one_pos (by norm_num)
    0 < α ∧ α < 2 ∧ α ≠ 1 ∧
      (b2Metric α).IsPseudoGeodesicCurveOn γ univ ∧
      (∀ τ : ℝ, b2Metric α (γ τ) (curveVelocity 𝓘(ℝ, Fin 4 → ℝ) γ τ)
        (curveVelocity 𝓘(ℝ, Fin 4 → ℝ) γ τ) = 1) ∧
      (∀ τ < 0,
        let x := (γ τ : Fin 4 → ℝ)
        x 1 - (x 0 / (2 * 1 ^ 2)) * (1 + 1 ^ 2 * (x 0) ^ (-α) / (α - 1)) + 0 = 0 ∧
          x 2 + (1 / (1 * (α - 1))) * (x 0) ^ (1 - α) + 0 = 0 ∧
          x 0 / (2 * 1) -
            (x 3) ^ 2 / (2 * (2 + Real.sqrt (2 ^ 2 - 1 * (x 3) ^ 2))) + (-1) = 0) ∧
      (γ 0 : Fin 4 → ℝ) 0 = 4 ∧ ((1 : ℝ) ^ 2 / 1) ^ (1 / α) = 1 ∧
      ∀ τ : ℝ, ((1 : ℝ) ^ 2 / 1) ^ (1 / α) < (γ τ : Fin 4 → ℝ) 0 := by
  intro α γ
  have hgeo := isPseudoGeodesicCurveOn_b2GeodesicPos (α := α) (by norm_num [α])
    2 1 1 1 0 0 (-1) (by norm_num) one_pos one_pos (by norm_num)
  have hx0_0 : (γ 0 : Fin 4 → ℝ) 0 = 4 := by
    simp only [γ, b2GeodesicPos_coe, b2GeodesicPosCoord_def, waveGeodesicPosCoord_zero,
      Real.tanh_zero]
    norm_num
  have hrhs : ((1 : ℝ) ^ 2 / 1) ^ (1 / α) = 1 := by norm_num [α]
  refine ⟨by norm_num [α], by norm_num [α], by norm_num [α], hgeo.1, hgeo.2,
    fun τ hτ ↦ (b2GeodesicPos_satisfies_hj_eqs α 2 1 1 1 0 0 (-1)
      (by norm_num) one_pos one_pos (by norm_num) hτ).2,
    hx0_0, hrhs, fun τ ↦ ?_⟩
  have hmem := b2GeodesicPos_x0_mem_Ioo α 2 1 1 1 0 0 (-1)
    (by norm_num) one_pos one_pos (by norm_num) τ
  rw [hrhs]; linarith [hmem.1]

/-! ### 6. Synchronous Coordinate System (`α ≠ 1`) -/

/-- Open domain of synchronous coordinates `y = (τ, λ₁, λ₂, λ₃)` for model B2 (`α ≠ 1`). -/
def b2SyncDomain (α c₁ c₂ c₃ : ℝ) : Set (Fin 4 → ℝ) :=
  waveSyncDomain (Ioi 0) (b2AntiderivG α) c₁ c₂ c₃

theorem b2SyncDomain_def (α c₁ c₂ c₃ : ℝ) :
    b2SyncDomain α c₁ c₂ c₃ = waveSyncDomain (Ioi 0) (b2AntiderivG α) c₁ c₂ c₃ := by
  rw [b2SyncDomain]

@[simp] theorem mem_b2SyncDomain {α c₁ c₂ c₃ : ℝ} {y : Fin 4 → ℝ} :
    y ∈ b2SyncDomain α c₁ c₂ c₃ ↔
      0 < y 1 ∧ 0 < y 3 ∧ waveSyncSigma c₃ y < 0 ∧
        0 < waveSyncCoord (b2AntiderivG α) c₁ c₂ c₃ y 0 := by
  rw [b2SyncDomain_def, mem_waveSyncDomain, mem_Ioi]

/-- Synchronous coordinate map `y = (τ, λ₁, λ₂, λ₃) ↦ x` for unit-mass test particles in model B2
(`α ≠ 1`). -/
def b2SyncCoord (α c₁ c₂ c₃ : ℝ) (y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  waveSyncCoord (b2AntiderivG α) c₁ c₂ c₃ y

theorem b2SyncCoord_def (α c₁ c₂ c₃ : ℝ) (y : Fin 4 → ℝ) :
    b2SyncCoord α c₁ c₂ c₃ y = waveSyncCoord (b2AntiderivG α) c₁ c₂ c₃ y := by
  rw [b2SyncCoord]

theorem isOpen_b2SyncDomain (α c₁ c₂ c₃ : ℝ) : IsOpen (b2SyncDomain α c₁ c₂ c₃) := by
  rw [b2SyncDomain_def]; exact isOpen_waveSyncDomain isOpen_Ioi (b2AntiderivG α) c₁ c₂ c₃

/-- The synchronous coordinate domain `b2SyncDomain α c₁ c₂ c₃` is nonempty for all parameters. -/
theorem b2SyncDomain_nonempty (α c₁ c₂ c₃ : ℝ) : (b2SyncDomain α c₁ c₂ c₃).Nonempty := by
  let y₃ : ℝ := (1 + Real.tanh (-1)) / (2 * |c₃| + 2)
  let y₀ : ℝ := -(1 / 2 : ℝ) * Real.log y₃ - y₃ * c₃
  let y : Fin 4 → ℝ := ![y₀, 1, 0, y₃]
  have htanh_gt : -1 < Real.tanh (-1) := by
    rw [Real.tanh_eq_sinh_div_cosh, lt_div_iff₀ (Real.cosh_pos (-1)), Real.sinh_eq, Real.cosh_eq]
    have hexp : 0 < Real.exp (-1) := Real.exp_pos (-1)
    linarith
  have hden_pos : 0 < 2 * |c₃| + 2 := by positivity
  have hy₃_pos : 0 < y₃ := div_pos (by linarith) hden_pos
  have hσ : waveSyncSigma c₃ y = -1 := by
    simp only [waveSyncSigma_def, y, y₀, Matrix.cons_val_zero, Matrix.cons_val]
    ring
  have hx0_ge : 2 ≤ waveSyncCoord (b2AntiderivG α) c₁ c₂ c₃ y 0 := by
    simp only [waveSyncCoord_def, waveGeodesicPosCoord_zero, hσ, y, Matrix.cons_val_one,
      Matrix.cons_val]
    have hq : 1 * 1 / y₃ * (1 + Real.tanh (-1)) = 2 * |c₃| + 2 := by
      dsimp only [y₃]
      field_simp [hden_pos.ne', (show 1 + Real.tanh (-1) ≠ 0 by linarith)]
      exact div_self (by linarith)
    rw [hq]
    linarith [le_abs_self c₃]
  refine ⟨y, ?_⟩
  rw [mem_b2SyncDomain]
  exact ⟨by simp [y], by simpa [y] using hy₃_pos, by rw [hσ]; norm_num, by linarith⟩

/-- Image of `b2SyncDomain α c₁ c₂ c₃` under `b2SyncCoord α c₁ c₂ c₃` lies in `b2Domain`. -/
theorem b2SyncCoord_mem_b2Domain {α c₁ c₂ c₃ : ℝ} {y : Fin 4 → ℝ}
    (hy : y ∈ b2SyncDomain α c₁ c₂ c₃) : b2SyncCoord α c₁ c₂ c₃ y ∈ b2Domain := by
  rw [b2SyncDomain_def, mem_waveSyncDomain] at hy
  rcases hy with ⟨_, hy3, _, hx0⟩
  rw [mem_b2Domain_iff]
  refine ⟨hx0, ?_⟩
  rw [b2SyncCoord_def, waveSyncCoord_def, waveGeodesicPosCoord_three]
  exact div_ne_zero one_ne_zero (mul_ne_zero (Real.sqrt_pos.mpr hy3).ne' (Real.cosh_pos _).ne')

/-- Smoothness (`C^∞`) of the synchronous coordinate transformation `b2SyncCoord` on
`b2SyncDomain`. -/
theorem contDiffOn_b2SyncCoord (α c₁ c₂ c₃ : ℝ) :
    ContDiffOn ℝ ∞ (b2SyncCoord α c₁ c₂ c₃) (b2SyncDomain α c₁ c₂ c₃) := by
  have h : b2SyncCoord α c₁ c₂ c₃ = waveSyncCoord (b2AntiderivG α) c₁ c₂ c₃ :=
    funext (b2SyncCoord_def α c₁ c₂ c₃)
  rw [h, b2SyncDomain_def]
  exact contDiffOn_waveSyncCoord isOpen_Ioi (contDiffOn_b2AntiderivG α) c₁ c₂ c₃

/-- Defining Hamilton–Jacobi equations `S(x, λ) = τ` and `∂S/∂λ_a = 0` (`a = 1, 2, 3`) for
`b2SyncCoord`. -/
theorem b2SyncCoord_defining_eqs {α c₁ c₂ c₃ : ℝ} {y : Fin 4 → ℝ}
    (hy : y ∈ b2SyncDomain α c₁ c₂ c₃) :
    let x := b2SyncCoord α c₁ c₂ c₃ y
    0 < 1 - y 3 * (x 3) ^ 2 ∧
      b2Action α 1 (y 1) (y 2) (y 3) (c₁ * y 1 + c₂ * y 2 + c₃ * y 3) x = y 0 ∧
      x 1 - (x 0 / (2 * y 1 ^ 2)) * (y 3 + y 2 ^ 2 * (x 0) ^ (-α) / (α - 1)) + c₁ = 0 ∧
      x 2 + (y 2 / (y 1 * (α - 1))) * (x 0) ^ (1 - α) + c₂ = 0 ∧
      x 0 / (2 * y 1) - (x 3) ^ 2 / (2 * (1 + Real.sqrt (1 - y 3 * (x 3) ^ 2))) + c₃ = 0 := by
  intro x
  rw [b2SyncDomain_def] at hy
  have hdef := waveSyncCoord_defining_eqs hy
  have hx0 : 0 < x 0 := (mem_waveSyncDomain.mp hy).2.2.2
  dsimp only at hdef
  rw [← b2SyncCoord_def α c₁ c₂ c₃ y] at hdef
  exact ⟨hdef.1, hdef.2.1, hj_eq1_of_b2 hx0 hdef.2.2.1, hj_eq2_of_b2 hdef.2.2.2.1, hdef.2.2.2.2⟩

/-- Synchronous pullback metric identities (`g̃₀₀ = 1` and `g̃₀_a = 0` for `a ≠ 0`) on `b2Metric α`
for `α ≠ 1`. -/
theorem b2SyncCoord_pullback_metric {α : ℝ} (hα : α ≠ 1) (c₁ c₂ c₃ : ℝ) {y : Fin 4 → ℝ}
    (hy : y ∈ b2SyncDomain α c₁ c₂ c₃) :
    let Φ := b2SyncCoord α c₁ c₂ c₃
    let x : b2Domain := ⟨Φ y, b2SyncCoord_mem_b2Domain hy⟩
    b2Metric α x (fderiv ℝ Φ y (Pi.single 0 1)) (fderiv ℝ Φ y (Pi.single 0 1)) = 1 ∧
      ∀ a : Fin 4, a ≠ 0 →
        b2Metric α x (fderiv ℝ Φ y (Pi.single 0 1)) (fderiv ℝ Φ y (Pi.single a 1)) = 0 := by
  intro Φ x
  have hy' : y ∈ waveSyncDomain (Ioi 0) (b2AntiderivG α) c₁ c₂ c₃ := by
    rw [b2SyncDomain_def] at hy; exact hy
  have hp := waveSyncCoord_pullback_metric isOpen_Ioi (f := b2Profile α) (G := b2AntiderivG α)
    (fun _ ht ↦ b2Profile_pos ht) (contDiffOn_b2AntiderivG α)
    (fun _ ht ↦ hasDerivAt_b2AntiderivG hα ht) hy'
  have hΦ : Φ = waveSyncCoord (b2AntiderivG α) c₁ c₂ c₃ :=
    funext (b2SyncCoord_def α c₁ c₂ c₃)
  dsimp only [x] at hp ⊢
  simp only [b2Metric_apply, waveBilin_apply, b2Profile_apply] at hp ⊢
  rw [hΦ]
  exact hp

/-- Nonvanishing Jacobian (`fderiv` injectivity) of `b2SyncCoord α c₁ c₂ c₃` everywhere on
`b2SyncDomain α c₁ c₂ c₃` for `α ≠ 1`. -/
theorem fderiv_b2SyncCoord_injective {α : ℝ} (hα : α ≠ 1) (c₁ c₂ c₃ : ℝ) {y : Fin 4 → ℝ}
    (hy : y ∈ b2SyncDomain α c₁ c₂ c₃) :
    Function.Injective (fderiv ℝ (b2SyncCoord α c₁ c₂ c₃) y) := by
  rw [b2SyncDomain_def] at hy
  have hx0 : 0 < waveSyncCoord (b2AntiderivG α) c₁ c₂ c₃ y 0 :=
    (mem_waveSyncDomain.mp hy).2.2.2
  have hΦ : b2SyncCoord α c₁ c₂ c₃ = waveSyncCoord (b2AntiderivG α) c₁ c₂ c₃ :=
    funext (b2SyncCoord_def α c₁ c₂ c₃)
  rw [hΦ]
  exact fderiv_waveSyncCoord_injective isOpen_Ioi (f := b2Profile α) (G := b2AntiderivG α)
    (fun _ ht ↦ b2Profile_pos ht) (contDiffOn_b2AntiderivG α)
    (fun _ ht ↦ hasDerivAt_b2AntiderivG hα ht) hy hx0 (b2AntiderivG_ne_zero hα hx0)

/-- Explicit `x⁰ = t` trajectory parameterization `x^k(t)` for unit-mass (`m = 1`) particles in
model B2 (`α ≠ 1`, `λ₁ > 0`, `λ₃ > 0`). -/
def b2GeodesicPos_x0_param (α lam₁ lam₂ lam₃ c₁ c₂ c₃ t : ℝ) : Fin 4 → ℝ :=
  ![t,
    (lam₃ * t - lam₂ ^ 2 * b2AntiderivG α t) / (2 * lam₁ ^ 2) - c₁,
    lam₂ * b2AntiderivG α t / lam₁ - c₂,
    Real.sqrt (1 - (lam₃ * (t + 2 * lam₁ * c₃) / lam₁ - 1) ^ 2) / Real.sqrt lam₃]

@[simp] theorem b2GeodesicPos_x0_param_zero (α lam₁ lam₂ lam₃ c₁ c₂ c₃ t : ℝ) :
    b2GeodesicPos_x0_param α lam₁ lam₂ lam₃ c₁ c₂ c₃ t 0 = t := by
  rw [b2GeodesicPos_x0_param]; rfl

@[simp] theorem b2GeodesicPos_x0_param_one (α lam₁ lam₂ lam₃ c₁ c₂ c₃ t : ℝ) :
    b2GeodesicPos_x0_param α lam₁ lam₂ lam₃ c₁ c₂ c₃ t 1 =
      (lam₃ * t - lam₂ ^ 2 * b2AntiderivG α t) / (2 * lam₁ ^ 2) - c₁ := by
  rw [b2GeodesicPos_x0_param]; rfl

@[simp] theorem b2GeodesicPos_x0_param_two (α lam₁ lam₂ lam₃ c₁ c₂ c₃ t : ℝ) :
    b2GeodesicPos_x0_param α lam₁ lam₂ lam₃ c₁ c₂ c₃ t 2 =
      lam₂ * b2AntiderivG α t / lam₁ - c₂ := by
  rw [b2GeodesicPos_x0_param]; rfl

@[simp] theorem b2GeodesicPos_x0_param_three (α lam₁ lam₂ lam₃ c₁ c₂ c₃ t : ℝ) :
    b2GeodesicPos_x0_param α lam₁ lam₂ lam₃ c₁ c₂ c₃ t 3 =
      Real.sqrt (1 - (lam₃ * (t + 2 * lam₁ * c₃) / lam₁ - 1) ^ 2) / Real.sqrt lam₃ := by
  rw [b2GeodesicPos_x0_param]; rfl

/-- Along `x⁰ = t` in `(-2 λ₁ c₃, -2 λ₁ c₃ + 2 λ₁ / λ₃)` with turning-point-centered proper
time `σ(t) = (1/2) log((1 + u)/(1 - u)) < 0` (`t < -2 λ₁ c₃ + λ₁ / λ₃`) and `c₃ ≤ 0`, the `x⁰ = t`
parameterization recovers the synchronous coordinate point `x(t) = b2GeodesicPos_x0_param ... t`
and `x(t) = b2GeodesicPosCoord ... σ(t)`, with action proper time
`y 0 = b2ProperTime α λ₁ λ₂ λ₃ x(t) + c₁ λ₁ + c₂ λ₂ + c₃ λ₃ = σ(t) + 1 - (1/2) log λ₃ - λ₃ c₃`. -/
theorem b2_x0_param_tau_dependence (α lam₁ lam₂ lam₃ c₁ c₂ c₃ t : ℝ)
    (hlam₁ : 0 < lam₁) (hlam₃ : 0 < lam₃) (hc₃ : c₃ ≤ 0)
    (ht_lo : -2 * lam₁ * c₃ < t) (ht_hi : t < -2 * lam₁ * c₃ + lam₁ / lam₃) :
    let u : ℝ := lam₃ * (t + 2 * lam₁ * c₃) / lam₁ - 1
    let σ : ℝ := (1 / 2 : ℝ) * Real.log ((1 + u) / (1 - u))
    let y : Fin 4 → ℝ := ![σ + 1 - (1 / 2 : ℝ) * Real.log lam₃ - lam₃ * c₃, lam₁, lam₂, lam₃]
    let x := b2SyncCoord α c₁ c₂ c₃ y
    x 0 = t ∧ y ∈ b2SyncDomain α c₁ c₂ c₃ ∧ x ∈ b2Domain ∧
      x = b2GeodesicPos_x0_param α lam₁ lam₂ lam₃ c₁ c₂ c₃ t ∧
      b2ProperTime α lam₁ lam₂ lam₃ x + c₁ * lam₁ + c₂ * lam₂ + c₃ * lam₃ = y 0 ∧
      x = b2GeodesicPosCoord α 1 lam₁ lam₂ lam₃ c₁ c₂ c₃ σ := by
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
  have hx_geo : x = b2GeodesicPosCoord α 1 lam₁ lam₂ lam₃ c₁ c₂ c₃ σ := by
    dsimp only [x]
    rw [b2SyncCoord_def, waveSyncCoord_def, b2GeodesicPosCoord_def, hσ]
    simp only [y, Matrix.cons_val_one, Matrix.cons_val]
  have hx0 : x 0 = t := by
    rw [hx_geo, b2GeodesicPosCoord_def, waveGeodesicPosCoord_zero, htanh_u]
    dsimp only [u]
    field_simp [hlam₁.ne', hlam₃.ne']
    ring
  have ht_pos : 0 < t := by
    have hneg : 0 ≤ -2 * lam₁ * c₃ := by nlinarith
    linarith
  have hx0_pos : 0 < x 0 := by rw [hx0]; exact ht_pos
  have hσ_neg : σ < 0 := by
    dsimp only [σ]
    nlinarith [Real.log_neg hq_pos hq_lt_one]
  have hy_mem : y ∈ b2SyncDomain α c₁ c₂ c₃ := by
    rw [mem_b2SyncDomain, ← b2SyncCoord_def]
    refine ⟨by simp [y, hlam₁], by simp [y, hlam₃], by rw [hσ]; exact hσ_neg, ?_⟩
    change 0 < x 0
    exact hx0_pos
  have hdef := b2SyncCoord_defining_eqs hy_mem
  dsimp only at hdef
  have hx_dom : x ∈ b2Domain := b2SyncCoord_mem_b2Domain hy_mem
  have hx_param : x = b2GeodesicPos_x0_param α lam₁ lam₂ lam₃ c₁ c₂ c₃ t := by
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
    · change x 1 = b2GeodesicPos_x0_param α lam₁ lam₂ lam₃ c₁ c₂ c₃ t 1
      rw [hx_geo, b2GeodesicPosCoord_def, waveGeodesicPosCoord_one, waveGeodesicPosCoord_zero,
        htanh_u, ht_val, b2GeodesicPos_x0_param_one]
    · change x 2 = b2GeodesicPos_x0_param α lam₁ lam₂ lam₃ c₁ c₂ c₃ t 2
      rw [hx_geo, b2GeodesicPosCoord_def, waveGeodesicPosCoord_two, waveGeodesicPosCoord_zero,
        htanh_u, ht_val, b2GeodesicPos_x0_param_two]
    · change x 3 = b2GeodesicPos_x0_param α lam₁ lam₂ lam₃ c₁ c₂ c₃ t 3
      rw [hx_geo, b2GeodesicPosCoord_def, waveGeodesicPosCoord_three,
        b2GeodesicPos_x0_param_three, div_eq_mul_inv, mul_inv, one_mul, hcosh_inv, mul_comm,
        ← div_eq_mul_inv]
  have hτ_eq : b2ProperTime α lam₁ lam₂ lam₃ x + c₁ * lam₁ + c₂ * lam₂ + c₃ * lam₃ = y 0 := by
    have hact := hdef.2.1
    simp only [y, Matrix.cons_val_one, Matrix.cons_val] at hact
    rw [b2ProperTime_def]
    rw [b2Action_eq_printed α 1 lam₁ lam₂ lam₃ (c₁ * lam₁ + c₂ * lam₂ + c₃ * lam₃) hx0_pos] at hact
    rw [b2Action_eq_printed α 1 lam₁ lam₂ lam₃ 0 hx0_pos]
    have hy0 : y 0 = σ + 1 - (1 / 2 : ℝ) * Real.log lam₃ - lam₃ * c₃ := rfl
    rw [hy0]
    linarith
  exact ⟨hx0, hy_mem, hx_dom, hx_param, hτ_eq, hx_geo⟩

/-! ### 7. Repaired Eikonal Function and Counterexample to the Printed `+λ₃²` Sign -/

/-- Repaired separated eikonal function `Ψ` (`-λ₃²` sign) for model B2 (`α ≠ 1`). -/
def b2Eikonal (α lam₁ lam₂ lam₃ F₀ : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  waveSeparatedEikonal (b2AntiderivG α) lam₁ lam₂ lam₃ F₀ x

theorem b2Eikonal_def (α lam₁ lam₂ lam₃ F₀ : ℝ) (x : Fin 4 → ℝ) :
    b2Eikonal α lam₁ lam₂ lam₃ F₀ x =
      waveSeparatedEikonal (b2AntiderivG α) lam₁ lam₂ lam₃ F₀ x := by rw [b2Eikonal]

/-- Explicit repaired coordinate form of `b2Eikonal` on `x⁰ > 0`. -/
theorem b2Eikonal_eq_repaired (α lam₁ lam₂ lam₃ F₀ : ℝ) {x : Fin 4 → ℝ} (hx0 : 0 < x 0) :
    b2Eikonal α lam₁ lam₂ lam₃ F₀ x =
      (x 0 / (2 * lam₁)) * (-lam₃ ^ 2 + lam₂ ^ 2 * (x 0) ^ (-α) / (α - 1)) +
        lam₁ * x 1 + lam₂ * x 2 + lam₃ * x 3 + F₀ := by
  rw [b2Eikonal_def, waveSeparatedEikonal_def, b2AntiderivG_apply, ← mul_rpow_neg_eq hx0]; ring

/-- `b2Eikonal` solves the eikonal PDE `g(∇Ψ, ∇Ψ) = 0` everywhere on `b2Domain` for `α ≠ 1` and
`λ₁ ≠ 0`. -/
theorem eikonalNorm_b2Eikonal {α lam₁ lam₂ lam₃ F₀ : ℝ}
    (hα : α ≠ 1) (hlam₁ : lam₁ ≠ 0) (x : b2Domain) :
    (b2Metric α).eikonalNorm
        (fun y : b2Domain ↦ b2Eikonal α lam₁ lam₂ lam₃ F₀ (y : Fin 4 → ℝ)) x = 0 := by
  rw [b2Metric_def]
  exact eikonalNorm_waveSeparatedEikonal _ _ _ hlam₁ x
    (hasDerivAt_b2AntiderivG hα (mem_b2Domain_iff.mp x.2).1)

/-- Separated eikonal function `Ψ₁` for the exceptional exponent `α = 1`. -/
def b2EikonalOne (lam₁ lam₂ lam₃ F₀ : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  waveSeparatedEikonal b2AntiderivGOne lam₁ lam₂ lam₃ F₀ x

theorem b2EikonalOne_def (lam₁ lam₂ lam₃ F₀ : ℝ) (x : Fin 4 → ℝ) :
    b2EikonalOne lam₁ lam₂ lam₃ F₀ x =
      waveSeparatedEikonal b2AntiderivGOne lam₁ lam₂ lam₃ F₀ x := by rw [b2EikonalOne]

/-- `b2EikonalOne` solves the eikonal PDE `g(∇Ψ₁, ∇Ψ₁) = 0` everywhere on `b2Metric 1` for
`λ₁ ≠ 0`. -/
theorem eikonalNorm_b2EikonalOne {lam₁ lam₂ lam₃ F₀ : ℝ} (hlam₁ : lam₁ ≠ 0) (x : b2Domain) :
    (b2Metric 1).eikonalNorm
        (fun y : b2Domain ↦ b2EikonalOne lam₁ lam₂ lam₃ F₀ (y : Fin 4 → ℝ)) x = 0 := by
  rw [b2Metric_def]
  exact eikonalNorm_waveSeparatedEikonal _ _ _ hlam₁ x
    (hasDerivAt_b2AntiderivGOne (mem_b2Domain_iff.mp x.2).1)

/-- Printed eikonal expression with the `+λ₃²` sign error. -/
def b2PrintedEikonal (α lam₁ lam₂ lam₃ F₀ : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  (x 0 / (2 * lam₁)) * (lam₃ ^ 2 + lam₂ ^ 2 * (x 0) ^ (-α) / (α - 1)) +
    lam₁ * x 1 + lam₂ * x 2 + lam₃ * x 3 + F₀

theorem b2PrintedEikonal_def (α lam₁ lam₂ lam₃ F₀ : ℝ) (x : Fin 4 → ℝ) :
    b2PrintedEikonal α lam₁ lam₂ lam₃ F₀ x =
      (x 0 / (2 * lam₁)) * (lam₃ ^ 2 + lam₂ ^ 2 * (x 0) ^ (-α) / (α - 1)) +
        lam₁ * x 1 + lam₂ * x 2 + lam₃ * x 3 + F₀ := by rw [b2PrintedEikonal]

/-- Exact eikonal norm `2 (x³)² λ₃²` of the printed `+λ₃²` eikonal expression on `b2Metric α`. -/
theorem eikonalNorm_b2PrintedEikonal_eq {α lam₁ lam₂ lam₃ F₀ : ℝ}
    (hα : α ≠ 1) (hlam₁ : lam₁ ≠ 0) (x : b2Domain) :
    (b2Metric α).eikonalNorm
        (fun y : b2Domain ↦ b2PrintedEikonal α lam₁ lam₂ lam₃ F₀ (y : Fin 4 → ℝ)) x =
      2 * ((x : Fin 4 → ℝ) 3) ^ 2 * lam₃ ^ 2 := by
  have hx0 : 0 < (x : Fin 4 → ℝ) 0 := (mem_b2Domain_iff.mp x.2).1
  have hΨ₀ : HasDerivAt (fun t : ℝ ↦ (lam₃ ^ 2 * t - lam₂ ^ 2 * b2AntiderivG α t) / (2 * lam₁))
      ((lam₃ ^ 2 - lam₂ ^ 2 / b2Profile α (x.1 0)) / (2 * lam₁)) (x.1 0) := by
    have h1 := ((hasDerivAt_id (x.1 0)).const_mul (lam₃ ^ 2)).sub
      ((hasDerivAt_b2AntiderivG hα hx0).const_mul (lam₂ ^ 2))
    refine (h1.div_const (2 * lam₁)).congr_deriv ?_; ring
  have hproj0 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ y 0) (waveCoordProj 0) x.1 :=
    (waveCoordProj 0).hasFDerivAt.congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ (waveCoordProj_apply 0 z).symm)
  have d0 := hΨ₀.comp_hasFDerivAt x.1 hproj0
  have d1 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ lam₁ * y 1) (lam₁ • waveCoordProj 1) x.1 := by
    simpa using (waveCoordProj 1).hasFDerivAt.const_mul lam₁
  have d2 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ lam₂ * y 2) (lam₂ • waveCoordProj 2) x.1 := by
    simpa using (waveCoordProj 2).hasFDerivAt.const_mul lam₂
  have d3 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ lam₃ * y 3) (lam₃ • waveCoordProj 3) x.1 := by
    simpa using (waveCoordProj 3).hasFDerivAt.const_mul lam₃
  have hfd : HasFDerivAt (b2PrintedEikonal α lam₁ lam₂ lam₃ F₀)
      (((lam₃ ^ 2 - lam₂ ^ 2 / b2Profile α (x.1 0)) / (2 * lam₁)) • waveCoordProj 0 +
        lam₁ • waveCoordProj 1 + lam₂ • waveCoordProj 2 + lam₃ • waveCoordProj 3) x.1 := by
    refine ((((d0.add d1).add d2).add d3).add_const F₀).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const (continuous_apply 0)).mem_nhds hx0] with y hy0
    change b2PrintedEikonal α lam₁ lam₂ lam₃ F₀ y =
      (lam₃ ^ 2 * y 0 - lam₂ ^ 2 * b2AntiderivG α (y 0)) / (2 * lam₁) +
        lam₁ * y 1 + lam₂ * y 2 + lam₃ * y 3 + F₀
    rw [b2PrintedEikonal_def, b2AntiderivG_apply, ← mul_rpow_neg_eq hy0]
    ring
  rw [b2Metric_def, eikonalNorm_waveMetric_eq, hfd.fderiv]
  simp only [add_apply, smul_apply, waveCoordProj_apply, smul_eq_mul, b2Profile_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one, mul_zero,
    add_zero, zero_add]
  have hf_ne : ((x : Fin 4 → ℝ) 0) ^ α ≠ 0 := (Real.rpow_pos_of_pos hx0 α).ne'
  field_simp [hlam₁, hf_ne]; ring

/-- Whenever `λ₃ ≠ 0`, `b2PrintedEikonal` fails the eikonal equation everywhere on `b2Domain`. -/
theorem eikonalNorm_b2PrintedEikonal_ne_zero {α lam₁ lam₂ lam₃ F₀ : ℝ}
    (hα : α ≠ 1) (hlam₁ : lam₁ ≠ 0) (hlam₃ : lam₃ ≠ 0) (x : b2Domain) :
    (b2Metric α).eikonalNorm
        (fun y : b2Domain ↦ b2PrintedEikonal α lam₁ lam₂ lam₃ F₀ (y : Fin 4 → ℝ)) x ≠ 0 := by
  rw [eikonalNorm_b2PrintedEikonal_eq hα hlam₁ x]
  exact mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 (mem_b2Domain_iff.mp x.2).2))
    (pow_ne_zero 2 hlam₃)

/-- **Genuine-carrier counterexample to the printed `+λ₃²` eikonal function**: on `b2Metric (1/2)`
at `(1, 0, 0, 1) ∈ b2Domain` with `(λ₁, λ₂, λ₃, F₀) = (1, 1, 1, 0)`, `b2PrintedEikonal` has
eikonal norm `2 ≠ 0`. -/
theorem b2_printed_eq38_counterexample :
    let α : ℝ := 1 / 2
    let x : Fin 4 → ℝ := ![1, 0, 0, 1]
    0 < α ∧ α < 2 ∧ α ≠ 1 ∧
      (b2Metric α).eikonalNorm
        (fun y : b2Domain ↦ b2PrintedEikonal α 1 1 1 0 (y : Fin 4 → ℝ)) ⟨x, by simp [x]⟩ ≠ 0 :=
  ⟨by norm_num, by norm_num, by norm_num,
    eikonalNorm_b2PrintedEikonal_ne_zero (by norm_num) one_ne_zero one_ne_zero
      ⟨![1, 0, 0, 1], by simp⟩⟩

end Papers.arxiv_2012_08470

end
