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

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Papers.arxiv_2012_08470.WaveSeparation

import TauCeti.Geometry.Manifold.MFDeriv.Opens

/-!
# Proper-Time Geodesic Trajectories, Turning Points, and Unbounded Motion

This module integrates the separated Hamilton–Jacobi trajectory equations on `waveMetric U f` in
explicit proper-time closed form for both signs of the separation constant `λ₃`:

1. **Bounded radial regime (`λ₃ > 0`)**: `waveGeodesicPosCoord` defines a globally smooth curve
   across all `τ ∈ ℝ` passing through the radial turning point `x³(0) = m / √λ₃` (`ẋ³(0) = 0`),
   satisfying `0 < |x³(τ)| ≤ m / √λ₃`, bounded monotonic `x⁰(τ)` (`ẋ⁰(τ) ≠ 0` everywhere), the
   exact `x¹` turning-point characterization `ẋ¹(τ) = 0 ↔ λ₂² = λ₃ f(x⁰(τ))`, all three
   Hamilton–Jacobi trajectory equations `∂S/∂λ_a = 0` on `τ < 0`, and the global unit-speed
   Levi-Civita geodesic equation `IsPseudoGeodesicCurveOn γ univ` across all `τ ∈ ℝ`.
2. **Unbounded radial regime (`λ₃ < 0`)**: `waveGeodesicNegCoord` defines a smooth proper-time
   trajectory on `(-∞, 0)` satisfying all three Hamilton–Jacobi trajectory equations
   `∂S/∂λ_a = 0`, the unit-speed Levi-Civita geodesic equation `IsPseudoGeodesicCurveOn γ (Iio 0)`,
   and unbounded radial escape `x³(τ) → +∞` as `τ → 0⁻`.

## Main declarations

- `Papers.arxiv_2012_08470.curveVelocityWithin_open_eq`,
  `isMIntegralCurveOn_open_of_hasDerivAt`: open-chart curve velocity and integral-curve lemmas.
- `Papers.arxiv_2012_08470.waveGeodesicPosCoord`, `waveGeodesicPosCoord_abs_x3_bounds`,
  `waveGeodesicPosCoord_x0_mem_Ioo`, `waveGeodesicPosCoord_turning_points`,
  `waveGeodesicPosCoord_satisfies_hj_eqs`, `isPseudoGeodesicCurveOn_waveGeodesicPos`:
  complete `λ₃ > 0` proper-time geodesic and turning-point analysis.
- `Papers.arxiv_2012_08470.waveGeodesicNegCoord`, `tendsto_waveGeodesicNegCoord_x3_atTop`,
  `isPseudoGeodesicCurveOn_waveGeodesicNeg`: complete `λ₃ < 0` proper-time geodesic and infinite
  motion.

## Source correspondence

- `main.tex` (`arXiv:2012.08470`): Subsection 2.1 (lines 261–331,
  Equations (19)–(22)) and Subsection 3.1 (lines 473–518, Equations (33)–(37)).

## Formalization notes

None (provides the exact proper-time geodesic and turning-point theorems instantiated in
`B1HamiltonJacobi` and `B2HamiltonJacobi`).
-/

public section

open Bundle CovariantDerivative Filter Function Manifold Module PseudoRiemannian Set
  TauCeti.Manifold TopologicalSpace VectorField
open scoped BigOperators ContDiff Manifold Matrix Topology

noncomputable section

namespace Papers.arxiv_2012_08470

/-! ### 1. Open-Chart Integral Curves and Rescaled Lorentzian Gradient -/

/-- Coordinate-level velocity of a curve `γ : ℝ → U` on an open set `s : Set ℝ`. -/
theorem curveVelocityWithin_open_eq {U : Opens (Fin 4 → ℝ)} {γ : ℝ → U} {s : Set ℝ}
    (hs : IsOpen s) {r : ℝ} (hr : r ∈ s) {v : Fin 4 → ℝ}
    (hd : HasDerivAt (fun t ↦ (γ t : Fin 4 → ℝ)) v r) :
    curveVelocityWithin 𝓘(ℝ, Fin 4 → ℝ) γ s r = v := by
  rw [curveVelocityWithin_of_mem_nhds (hs.mem_nhds hr), curveVelocity_apply]
  let oneT : TangentSpace 𝓘(ℝ, ℝ) r := (1 : ℝ)
  have hm := TauCeti.Manifold.mfderiv_subtype_val_comp_apply (J := 𝓘(ℝ, ℝ))
    (I := 𝓘(ℝ, Fin 4 → ℝ)) (f := γ) (x := r) oneT
  change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 4 → ℝ) γ r oneT = v
  rw [← hm, ← mvfderiv_apply_eq_mfderiv_apply, TauCeti.mvfderiv_eq_fderiv_apply]
  change (fderiv ℝ (fun t ↦ (γ t : Fin 4 → ℝ)) r) (1 : ℝ) = v
  rw [hd.hasFDerivAt.fderiv]
  simp

/-- A curve `γ : ℝ → U` on an open set `s ⊆ ℝ` whose ambient coordinate derivative equals `V (γ r)`
is a manifold integral curve `IsMIntegralCurveOn γ V s`. -/
theorem isMIntegralCurveOn_open_of_hasDerivAt {U : Opens (Fin 4 → ℝ)}
    {V : Π x : U, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x} {γ : ℝ → U} {s : Set ℝ} (hs : IsOpen s)
    (hd : ∀ r ∈ s, HasDerivAt (fun t ↦ (γ t : Fin 4 → ℝ)) (V (γ r)) r) :
    IsMIntegralCurveOn γ V s := by
  intro r hr
  have hmd_sub : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 4 → ℝ)
      ((Subtype.val : U → Fin 4 → ℝ) ∘ γ) r :=
    (hd r hr).differentiableAt.mdifferentiableAt
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 4 → ℝ) γ r :=
    (TauCeti.Manifold.mdifferentiableAt_subtype_val_comp_iff).mp hmd_sub
  have hvel := hasMFDerivWithinAt_curveVelocityWithin (s := s) hmd.mdifferentiableWithinAt
  rwa [curveVelocityWithin_open_eq hs hr (hd r hr)] at hvel

/-- Lorentzian gradient of `y ↦ waveSeparatedActionBranch σ G m lam₁ lam₂ lam₃ F₀ y / m` on
`waveMetric U f`. -/
theorem lorentzGrad_waveSeparatedActionBranch_div_m {U : Opens (Fin 4 → ℝ)} {f G : ℝ → ℝ}
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 0))
    (hf_pos : ∀ x ∈ U, 0 < f (x 0)) (hx3 : ∀ x ∈ U, x 3 ≠ 0)
    (σ m lam₁ lam₂ lam₃ F₀ : ℝ) (hm : 0 < m)
    (x : U) (hG : HasDerivAt G (1 / f ((x : Fin 4 → ℝ) 0)) ((x : Fin 4 → ℝ) 0))
    (hx3_pos : 0 < (x : Fin 4 → ℝ) 3)
    (hD : 0 < m ^ 2 - lam₃ * ((x : Fin 4 → ℝ) 3) ^ 2) :
    let p : Fin 4 → ℝ := x.1
    lorentzGrad (waveMetric U f hf hf_pos hx3)
        (fun y : U ↦ waveSeparatedActionBranch σ G m lam₁ lam₂ lam₃ F₀ (y : Fin 4 → ℝ) / m) x =
      (![(p 3) ^ 2 * lam₁ / m,
        (p 3) ^ 2 * ((lam₃ - lam₂ ^ 2 / f (p 0)) / (2 * lam₁)) / m,
        (p 3) ^ 2 * lam₂ / (m * f (p 0)),
        σ * p 3 * Real.sqrt (m ^ 2 - lam₃ * (p 3) ^ 2) / m] :
        TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) := by
  intro p
  have hS := (hasFDerivAt_waveSeparatedActionBranch (σ := σ) (lam₁ := lam₁) (lam₂ := lam₂)
    (F₀ := F₀) hm hG hx3_pos hD).const_mul m⁻¹
  have hSm : HasFDerivAt
      (fun y : Fin 4 → ℝ ↦ waveSeparatedActionBranch σ G m lam₁ lam₂ lam₃ F₀ y / m)
      (m⁻¹ • (((lam₃ - lam₂ ^ 2 / f (p 0)) / (2 * lam₁)) • waveCoordProj 0 +
        lam₁ • waveCoordProj 1 + lam₂ • waveCoordProj 2 +
        (σ * (Real.sqrt (m ^ 2 - lam₃ * (p 3) ^ 2) / p 3)) • waveCoordProj 3)) p :=
    hS.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by ring)
  refine Eq.trans (lorentzGrad_waveMetric_open_apply hf hf_pos hx3
    (fun z ↦ waveSeparatedActionBranch σ G m lam₁ lam₂ lam₃ F₀ z / m) x) ?_
  funext i
  change (![(p 3) ^ 2 * fderiv ℝ
        (fun z ↦ waveSeparatedActionBranch σ G m lam₁ lam₂ lam₃ F₀ z / m) p ![0, 1, 0, 0],
      (p 3) ^ 2 * fderiv ℝ
        (fun z ↦ waveSeparatedActionBranch σ G m lam₁ lam₂ lam₃ F₀ z / m) p ![1, 0, 0, 0],
      ((p 3) ^ 2 / f (p 0)) * fderiv ℝ
        (fun z ↦ waveSeparatedActionBranch σ G m lam₁ lam₂ lam₃ F₀ z / m) p ![0, 0, 1, 0],
      (p 3) ^ 2 * fderiv ℝ
        (fun z ↦ waveSeparatedActionBranch σ G m lam₁ lam₂ lam₃ F₀ z / m) p ![0, 0, 0, 1]] :
      Fin 4 → ℝ) i =
    (![(p 3) ^ 2 * lam₁ / m,
      (p 3) ^ 2 * ((lam₃ - lam₂ ^ 2 / f (p 0)) / (2 * lam₁)) / m,
      (p 3) ^ 2 * lam₂ / (m * f (p 0)),
      σ * p 3 * Real.sqrt (m ^ 2 - lam₃ * (p 3) ^ 2) / m] : Fin 4 → ℝ) i
  rw [hSm.fderiv]
  fin_cases i <;>
    simp [waveCoordProj_apply, p] <;>
    field_simp [hm.ne', (hf_pos x.1 x.2).ne', hx3_pos.ne']

/-! ### 2. Bounded Radial Regime (`λ₃ > 0`): Turning Points and Global Geodesic -/

/-- Proper-time geodesic coordinates for `λ₃ > 0`, defined for all `τ ∈ ℝ` (passing smoothly
through the radial turning point at `τ = 0`). -/
def waveGeodesicPosCoord (G : ℝ → ℝ) (m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ : ℝ) : Fin 4 → ℝ :=
  let x0 := (lam₁ * m / lam₃) * (1 + Real.tanh τ) - 2 * lam₁ * c₃
  ![x0,
    (lam₃ * x0 - lam₂ ^ 2 * G x0) / (2 * lam₁ ^ 2) - c₁,
    lam₂ * G x0 / lam₁ - c₂,
    m / (Real.sqrt lam₃ * Real.cosh τ)]

@[simp] theorem waveGeodesicPosCoord_zero (G : ℝ → ℝ) (m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ : ℝ) :
    waveGeodesicPosCoord G m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ 0 =
      (lam₁ * m / lam₃) * (1 + Real.tanh τ) - 2 * lam₁ * c₃ := by
  rw [waveGeodesicPosCoord]
  rfl

@[simp] theorem waveGeodesicPosCoord_one (G : ℝ → ℝ) (m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ : ℝ) :
    waveGeodesicPosCoord G m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ 1 =
      (lam₃ * waveGeodesicPosCoord G m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ 0 -
        lam₂ ^ 2 * G (waveGeodesicPosCoord G m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ 0)) /
          (2 * lam₁ ^ 2) - c₁ := by
  rw [waveGeodesicPosCoord_zero, waveGeodesicPosCoord]
  rfl

@[simp] theorem waveGeodesicPosCoord_two (G : ℝ → ℝ) (m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ : ℝ) :
    waveGeodesicPosCoord G m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ 2 =
      lam₂ * G (waveGeodesicPosCoord G m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ 0) / lam₁ - c₂ := by
  rw [waveGeodesicPosCoord_zero, waveGeodesicPosCoord]
  rfl

@[simp] theorem waveGeodesicPosCoord_three (G : ℝ → ℝ) (m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ : ℝ) :
    waveGeodesicPosCoord G m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ 3 =
      m / (Real.sqrt lam₃ * Real.cosh τ) := by
  rw [waveGeodesicPosCoord]
  rfl

/-- **Radial turning-point bound (`λ₃ > 0`)**: for every `τ ∈ ℝ`,
`0 < |x³(τ)| ≤ m / √λ₃`, attaining the turning-point maximum `m / √λ₃` at `τ = 0`. -/
theorem waveGeodesicPosCoord_abs_x3_bounds (G : ℝ → ℝ) (m lam₁ lam₂ lam₃ c₁ c₂ c₃ : ℝ)
    (hm : 0 < m) (hlam₃ : 0 < lam₃) :
    (∀ τ : ℝ, 0 < |waveGeodesicPosCoord G m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ 3| ∧
        |waveGeodesicPosCoord G m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ 3| ≤ m / Real.sqrt lam₃) ∧
      waveGeodesicPosCoord G m lam₁ lam₂ lam₃ c₁ c₂ c₃ 0 3 = m / Real.sqrt lam₃ := by
  have hsq : 0 < Real.sqrt lam₃ := Real.sqrt_pos.mpr hlam₃
  refine ⟨fun τ ↦ ?_, by simp⟩
  have hpos : 0 < m / (Real.sqrt lam₃ * Real.cosh τ) :=
    div_pos hm (mul_pos hsq (Real.cosh_pos τ))
  rw [waveGeodesicPosCoord_three, abs_of_pos hpos]
  refine ⟨hpos, ?_⟩
  rw [div_le_div_iff₀ (mul_pos hsq (Real.cosh_pos τ)) hsq]
  have h1 : m * Real.sqrt lam₃ * 1 ≤ m * Real.sqrt lam₃ * Real.cosh τ :=
    mul_le_mul_of_nonneg_left (Real.one_le_cosh τ) (mul_pos hm hsq).le
  linarith

/-- **Bounded monotonic `x⁰` motion (`λ₃ > 0`, `λ₁ > 0`)**: `x⁰(τ)` stays strictly inside the
finite interval `(-2 λ₁ c₃, -2 λ₁ c₃ + 2 λ₁ m / λ₃)`. -/
theorem waveGeodesicPosCoord_x0_mem_Ioo (G : ℝ → ℝ) (m lam₁ lam₂ lam₃ c₁ c₂ c₃ : ℝ)
    (hm : 0 < m) (hlam₁ : 0 < lam₁) (hlam₃ : 0 < lam₃) (τ : ℝ) :
    waveGeodesicPosCoord G m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ 0 ∈
      Ioo (-2 * lam₁ * c₃) (-2 * lam₁ * c₃ + 2 * lam₁ * m / lam₃) := by
  have ht1 : -1 < Real.tanh τ := by
    rw [Real.tanh_eq_sinh_div_cosh, lt_div_iff₀ (Real.cosh_pos τ)]
    have hexp : 0 < Real.exp τ := Real.exp_pos τ
    rw [Real.sinh_eq, Real.cosh_eq]
    linarith
  have ht2 : Real.tanh τ < 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_lt_iff₀ (Real.cosh_pos τ)]
    have hexp : 0 < Real.exp (-τ) := Real.exp_pos (-τ)
    rw [Real.sinh_eq, Real.cosh_eq]
    linarith
  have hc : 0 < lam₁ * m / lam₃ := div_pos (mul_pos hlam₁ hm) hlam₃
  simp only [waveGeodesicPosCoord_zero, mem_Ioo]
  constructor
  · nlinarith
  · have hmul : (lam₁ * m / lam₃) * (1 + Real.tanh τ) < (lam₁ * m / lam₃) * 2 :=
      mul_lt_mul_of_pos_left (by linarith) hc
    linarith [show (lam₁ * m / lam₃) * 2 = 2 * lam₁ * m / lam₃ by ring]

theorem hasDerivAt_waveTanh (τ : ℝ) : HasDerivAt Real.tanh ((Real.cosh τ) ^ 2)⁻¹ τ := by
  have h := (Real.hasDerivAt_sinh τ).div (Real.hasDerivAt_cosh τ) (Real.cosh_pos τ).ne'
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · rw [Pi.div_apply, Real.tanh_eq_sinh_div_cosh]
  · have hcs : Real.cosh τ ^ 2 - Real.sinh τ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq τ
    field_simp [(Real.cosh_pos τ).ne']
    linarith

theorem contDiff_waveTanh : ContDiff ℝ ∞ Real.tanh := by
  have h : Real.tanh = fun t ↦ Real.sinh t / Real.cosh t := funext Real.tanh_eq_sinh_div_cosh
  rw [h]
  exact Real.contDiff_sinh.div Real.contDiff_cosh fun t ↦ (Real.cosh_pos t).ne'

/-- Coordinate velocity of `waveGeodesicPosCoord` at any `τ ∈ ℝ`. -/
theorem hasDerivAt_waveGeodesicPosCoord {G f : ℝ → ℝ}
    (m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ : ℝ)
    (hm : 0 < m) (hlam₁ : lam₁ ≠ 0) (hlam₃ : 0 < lam₃)
    (hG : HasDerivAt G (1 / f (waveGeodesicPosCoord G m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ 0))
      (waveGeodesicPosCoord G m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ 0)) :
    let p := waveGeodesicPosCoord G m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ
    HasDerivAt (waveGeodesicPosCoord G m lam₁ lam₂ lam₃ c₁ c₂ c₃)
      ![(p 3) ^ 2 * lam₁ / m,
        (p 3) ^ 2 * ((lam₃ - lam₂ ^ 2 / f (p 0)) / (2 * lam₁)) / m,
        (p 3) ^ 2 * lam₂ / (m * f (p 0)),
        -m * Real.sinh τ / (Real.sqrt lam₃ * Real.cosh τ ^ 2)] τ := by
  intro p
  have hsq : Real.sqrt lam₃ ≠ 0 := (Real.sqrt_pos.mpr hlam₃).ne'
  have hsq2 : Real.sqrt lam₃ ^ 2 = lam₃ := Real.sq_sqrt hlam₃.le
  have hcp : Real.cosh τ ≠ 0 := (Real.cosh_pos τ).ne'
  have hx0 : HasDerivAt (fun t ↦ waveGeodesicPosCoord G m lam₁ lam₂ lam₃ c₁ c₂ c₃ t 0)
      ((p 3) ^ 2 * lam₁ / m) τ := by
    have ht := (((hasDerivAt_waveTanh τ).const_add 1).const_mul (lam₁ * m / lam₃)).sub_const
      (2 * lam₁ * c₃)
    refine (ht.congr_of_eventuallyEq (Eventually.of_forall fun t ↦
      (waveGeodesicPosCoord_zero G m lam₁ lam₂ lam₃ c₁ c₂ c₃ t).symm)).congr_deriv ?_
    simp only [p, waveGeodesicPosCoord_three]
    field_simp [hm.ne', hlam₃.ne', hsq, hcp]
    rw [hsq2]
  have hGx0 : HasDerivAt (fun t ↦ G (waveGeodesicPosCoord G m lam₁ lam₂ lam₃ c₁ c₂ c₃ t 0))
      ((1 / f (p 0)) * ((p 3) ^ 2 * lam₁ / m)) τ := hG.comp τ hx0
  have hx1 : HasDerivAt (fun t ↦ waveGeodesicPosCoord G m lam₁ lam₂ lam₃ c₁ c₂ c₃ t 1)
      ((p 3) ^ 2 * ((lam₃ - lam₂ ^ 2 / f (p 0)) / (2 * lam₁)) / m) τ := by
    have ht := (((hx0.const_mul lam₃).sub (hGx0.const_mul (lam₂ ^ 2))).div_const
      (2 * lam₁ ^ 2)).sub_const c₁
    refine (ht.congr_of_eventuallyEq (Eventually.of_forall fun t ↦
      (waveGeodesicPosCoord_one G m lam₁ lam₂ lam₃ c₁ c₂ c₃ t).symm)).congr_deriv ?_
    field_simp [hm.ne', hlam₁]
  have hx2 : HasDerivAt (fun t ↦ waveGeodesicPosCoord G m lam₁ lam₂ lam₃ c₁ c₂ c₃ t 2)
      ((p 3) ^ 2 * lam₂ / (m * f (p 0))) τ := by
    have ht := ((hGx0.const_mul lam₂).div_const lam₁).sub_const c₂
    refine (ht.congr_of_eventuallyEq (Eventually.of_forall fun t ↦
      (waveGeodesicPosCoord_two G m lam₁ lam₂ lam₃ c₁ c₂ c₃ t).symm)).congr_deriv ?_
    field_simp [hm.ne', hlam₁]
  have hx3 : HasDerivAt (fun t ↦ waveGeodesicPosCoord G m lam₁ lam₂ lam₃ c₁ c₂ c₃ t 3)
      (-m * Real.sinh τ / (Real.sqrt lam₃ * Real.cosh τ ^ 2)) τ := by
    have hd := ((Real.hasDerivAt_cosh τ).const_mul (Real.sqrt lam₃)).inv (mul_ne_zero hsq hcp)
    refine (hd.const_mul m).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
      simp only [waveGeodesicPosCoord_three, div_eq_mul_inv, Pi.inv_apply]) |>.congr_deriv ?_
    field_simp [hsq, hcp]
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · exact hx0
  · exact hx1
  · exact hx2
  · exact hx3

/-- **Absence of `x⁰` turning points and exact `x¹` turning-point characterization**:
along `waveGeodesicPosCoord`, `ẋ⁰(τ) ≠ 0` everywhere (for `λ₁ ≠ 0`), while
`ẋ¹(τ) = 0 ↔ λ₂² = λ₃ f(x⁰(τ))` and `ẋ³(τ) = 0 ↔ τ = 0`. -/
theorem waveGeodesicPosCoord_turning_points {G f : ℝ → ℝ}
    (m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ : ℝ)
    (hm : 0 < m) (hlam₁ : lam₁ ≠ 0) (hlam₃ : 0 < lam₃)
    (hf_pos : 0 < f (waveGeodesicPosCoord G m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ 0))
    (hG : HasDerivAt G (1 / f (waveGeodesicPosCoord G m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ 0))
      (waveGeodesicPosCoord G m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ 0)) :
    let γ := waveGeodesicPosCoord G m lam₁ lam₂ lam₃ c₁ c₂ c₃
    deriv (fun t ↦ γ t 0) τ ≠ 0 ∧
      (deriv (fun t ↦ γ t 1) τ = 0 ↔ lam₂ ^ 2 = lam₃ * f (γ τ 0)) ∧
      (deriv (fun t ↦ γ t 3) τ = 0 ↔ τ = 0) := by
  intro γ
  have hd := hasDerivAt_waveGeodesicPosCoord m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ hm hlam₁ hlam₃ hG
  rw [hasDerivAt_pi] at hd
  have d0 := (hd 0).deriv
  have d1 := (hd 1).deriv
  have d3 := (hd 3).deriv
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at d0 d1 d3
  have hx3_pos : 0 < γ τ 3 := by
    dsimp only [γ]
    rw [waveGeodesicPosCoord_three]
    exact div_pos hm (mul_pos (Real.sqrt_pos.mpr hlam₃) (Real.cosh_pos τ))
  refine ⟨?_, ?_, ?_⟩
  · rw [d0]
    dsimp only [γ] at hx3_pos
    exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 hx3_pos.ne') hlam₁) hm.ne'
  · rw [d1, div_eq_zero_iff, mul_eq_zero, div_eq_zero_iff]
    dsimp only [γ] at hx3_pos ⊢
    have hx3_2 : (waveGeodesicPosCoord G m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ 3) ^ 2 ≠ 0 :=
      pow_ne_zero 2 hx3_pos.ne'
    have h2l : 2 * lam₁ ≠ 0 := mul_ne_zero two_ne_zero hlam₁
    constructor
    · rintro ((h | (h | h)) | h)
      · exact (hx3_2 h).elim
      · rw [sub_eq_zero, eq_div_iff hf_pos.ne'] at h
        linarith
      · exact (h2l h).elim
      · exact (hm.ne' h).elim
    · intro h
      left; right; left
      rw [sub_eq_zero, eq_div_iff hf_pos.ne']
      linarith
  · rw [d3, div_eq_zero_iff]
    have hden : Real.sqrt lam₃ * Real.cosh τ ^ 2 ≠ 0 :=
      mul_ne_zero (Real.sqrt_pos.mpr hlam₃).ne' (pow_ne_zero 2 (Real.cosh_pos τ).ne')
    constructor
    · rintro (h | h)
      · have hs : Real.sinh τ = 0 := by
          have : (-m) * Real.sinh τ = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_left (neg_ne_zero.mpr hm.ne')
        exact Real.sinh_eq_zero.mp hs
      · exact (hden h).elim
    · intro hτ
      left
      rw [hτ, Real.sinh_zero, mul_zero]

/-- On `τ < 0`, `waveGeodesicPosCoord` satisfies all three Hamilton–Jacobi trajectory equations
`∂S/∂λ₁ = 0`, `∂S/∂λ₂ = 0`, `∂S/∂λ₃ = 0` as well as `0 < m² - λ₃ (x³)²`. -/
theorem waveGeodesicPosCoord_satisfies_hj_eqs (G : ℝ → ℝ)
    (m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ : ℝ)
    (hm : 0 < m) (hlam₁ : lam₁ ≠ 0) (hlam₃ : 0 < lam₃) (hτ : τ < 0) :
    let x := waveGeodesicPosCoord G m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ
    0 < m ^ 2 - lam₃ * (x 3) ^ 2 ∧
      -(lam₃ * x 0 - lam₂ ^ 2 * G (x 0)) / (2 * lam₁ ^ 2) + x 1 + c₁ = 0 ∧
      -(lam₂ * G (x 0)) / lam₁ + x 2 + c₂ = 0 ∧
      x 0 / (2 * lam₁) - (x 3) ^ 2 / (2 * (m + Real.sqrt (m ^ 2 - lam₃ * (x 3) ^ 2))) + c₃ = 0 := by
  intro x
  have hsq : Real.sqrt lam₃ ≠ 0 := (Real.sqrt_pos.mpr hlam₃).ne'
  have hsq2 : Real.sqrt lam₃ ^ 2 = lam₃ := Real.sq_sqrt hlam₃.le
  have hcp : Real.cosh τ ≠ 0 := (Real.cosh_pos τ).ne'
  have hsinh_neg : Real.sinh τ < 0 := by simpa using Real.sinh_lt_sinh.mpr hτ
  have htanh_neg : Real.tanh τ < 0 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_neg_of_neg_of_pos hsinh_neg (Real.cosh_pos τ)
  have hsh : Real.sinh τ ^ 2 = Real.cosh τ ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq τ]
  have hD_eq : m ^ 2 - lam₃ * (x 3) ^ 2 = (m * (-Real.tanh τ)) ^ 2 := by
    simp only [x, waveGeodesicPosCoord_three, Real.tanh_eq_sinh_div_cosh]
    field_simp [hsq, hcp]
    rw [hsq2, hsh]
    ring
  have hmt_pos : 0 < m * (-Real.tanh τ) := mul_pos hm (neg_pos.mpr htanh_neg)
  have hD_pos : 0 < m ^ 2 - lam₃ * (x 3) ^ 2 := by rw [hD_eq]; positivity
  have hsqrt : Real.sqrt (m ^ 2 - lam₃ * (x 3) ^ 2) = -m * Real.tanh τ := by
    rw [hD_eq, Real.sqrt_sq hmt_pos.le]
    ring
  refine ⟨hD_pos, ?_, ?_, ?_⟩
  · simp only [x, waveGeodesicPosCoord_zero, waveGeodesicPosCoord_one]
    ring
  · simp only [x, waveGeodesicPosCoord_zero, waveGeodesicPosCoord_two]
    ring
  · rw [hsqrt]
    simp only [x, waveGeodesicPosCoord_zero, waveGeodesicPosCoord_three]
    have hcsub : Real.cosh τ + -Real.sinh τ ≠ 0 := by
      rw [Real.cosh_eq, Real.sinh_eq]
      have := Real.exp_pos (-τ)
      linarith
    have hrad : (m / (Real.sqrt lam₃ * Real.cosh τ)) ^ 2 / (2 * (m + -m * Real.tanh τ)) =
        m * (1 + Real.tanh τ) / (2 * lam₃) := by
      rw [Real.tanh_eq_sinh_div_cosh]
      field_simp [hm.ne', hlam₃.ne', hsq, hcp, hcsub]
      rw [hsq2]
      linear_combination -lam₃ * Real.cosh_sq_sub_sinh_sq τ
    rw [hrad]
    field_simp [hlam₁, hlam₃.ne']
    ring

/-- **Global `λ₃ > 0` Levi-Civita Geodesic Theorem**: whenever `waveGeodesicPosCoord` stays in `U`
with `x⁰(τ) ∈ I₀` (where `I₀` is open and `G` is `C^∞` on `I₀` with `G' = 1 / f`), the curve
`γ(τ) = ⟨waveGeodesicPosCoord ... τ, ...⟩` is a `C^∞` unit-speed Levi-Civita geodesic of
`waveMetric U f` across **all** `τ ∈ ℝ` (including through the turning point `τ = 0`). -/
theorem isPseudoGeodesicCurveOn_waveGeodesicPos {U : Opens (Fin 4 → ℝ)} {I₀ : Set ℝ}
    (hI₀ : IsOpen I₀) {f G : ℝ → ℝ}
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 0))
    (hf_pos : ∀ x ∈ U, 0 < f (x 0)) (hx3 : ∀ x ∈ U, x 3 ≠ 0)
    (hG_smooth : ContDiffOn ℝ ∞ G I₀)
    (hG_deriv : ∀ t ∈ I₀, HasDerivAt G (1 / f t) t)
    (m lam₁ lam₂ lam₃ c₁ c₂ c₃ : ℝ)
    (hm : 0 < m) (hlam₁ : lam₁ ≠ 0) (hlam₃ : 0 < lam₃)
    (hmemU : ∀ τ : ℝ, waveGeodesicPosCoord G m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ ∈ U)
    (hmemI₀ : ∀ τ : ℝ, waveGeodesicPosCoord G m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ 0 ∈ I₀) :
    let γ : ℝ → U := fun τ ↦ ⟨waveGeodesicPosCoord G m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ, hmemU τ⟩
    (waveMetric U f hf hf_pos hx3).IsPseudoGeodesicCurveOn γ univ ∧
      ∀ τ : ℝ,
        waveMetric U f hf hf_pos hx3 (γ τ)
          (curveVelocity 𝓘(ℝ, Fin 4 → ℝ) γ τ)
          (curveVelocity 𝓘(ℝ, Fin 4 → ℝ) γ τ) = 1 := by
  intro γ
  let γc := waveGeodesicPosCoord G m lam₁ lam₂ lam₃ c₁ c₂ c₃
  have hγc_smooth : ContDiff ℝ ∞ γc := by
    rw [contDiff_pi]
    intro i
    have hx0 : ContDiff ℝ ∞ (fun τ ↦ γc τ 0) := by
      have h : (fun τ ↦ γc τ 0) = fun τ ↦ (lam₁ * m / lam₃) * (1 + Real.tanh τ) - 2 * lam₁ * c₃ :=
        funext fun τ ↦ waveGeodesicPosCoord_zero G m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ
      rw [h]
      exact (contDiff_const.mul (contDiff_const.add contDiff_waveTanh)).sub contDiff_const
    have hGx0 : ContDiff ℝ ∞ (fun τ ↦ G (γc τ 0)) := by
      rw [contDiff_iff_contDiffAt]
      intro τ
      exact (hG_smooth.contDiffAt (hI₀.mem_nhds (hmemI₀ τ))).comp τ hx0.contDiffAt
    fin_cases i
    · exact hx0
    · change ContDiff ℝ ∞ (fun τ ↦ γc τ 1)
      have h : (fun τ ↦ γc τ 1) =
          fun τ ↦ (lam₃ * γc τ 0 - lam₂ ^ 2 * G (γc τ 0)) * (2 * lam₁ ^ 2)⁻¹ - c₁ :=
        funext fun τ ↦ by
          dsimp only [γc]
          rw [waveGeodesicPosCoord_one G m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ, div_eq_mul_inv]
      rw [h]
      exact (((contDiff_const.mul hx0).sub (contDiff_const.mul hGx0)).mul contDiff_const).sub
        contDiff_const
    · change ContDiff ℝ ∞ (fun τ ↦ γc τ 2)
      have h : (fun τ ↦ γc τ 2) = fun τ ↦ (lam₂ * G (γc τ 0)) * lam₁⁻¹ - c₂ :=
        funext fun τ ↦ by
          dsimp only [γc]
          rw [waveGeodesicPosCoord_two G m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ, div_eq_mul_inv]
      rw [h]
      exact ((contDiff_const.mul hGx0).mul contDiff_const).sub contDiff_const
    · change ContDiff ℝ ∞ (fun τ ↦ γc τ 3)
      have h : (fun τ ↦ γc τ 3) = fun τ ↦ m / (Real.sqrt lam₃ * Real.cosh τ) :=
        funext fun τ ↦ waveGeodesicPosCoord_three G m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ
      rw [h]
      exact contDiff_const.div (contDiff_const.mul Real.contDiff_cosh) fun τ ↦
        mul_ne_zero (Real.sqrt_pos.mpr hlam₃).ne' (Real.cosh_pos τ).ne'
  let W : Set (Fin 4 → ℝ) := {y | y 0 ∈ I₀ ∧ 0 < y 3 ∧ 0 < m ^ 2 - lam₃ * (y 3) ^ 2}
  have hW_open : IsOpen W := by
    have h1 : IsOpen {y : Fin 4 → ℝ | y 0 ∈ I₀} := hI₀.preimage (continuous_apply 0)
    have h2 : IsOpen {y : Fin 4 → ℝ | 0 < y 3} := isOpen_lt continuous_const (continuous_apply 3)
    have h3 : IsOpen {y : Fin 4 → ℝ | 0 < m ^ 2 - lam₃ * (y 3) ^ 2} :=
      isOpen_lt continuous_const
        (continuous_const.sub (continuous_const.mul ((continuous_apply 3).pow 2)))
    exact h1.inter (h2.inter h3)
  let V : Set U := Subtype.val ⁻¹' W
  have hV_open : IsOpen V := hW_open.preimage continuous_subtype_val
  have hSV : ∀ σ : ℝ, ContDiffOn ℝ 2
      (fun y : Fin 4 → ℝ ↦ waveSeparatedActionBranch σ G m lam₁ lam₂ lam₃ 0 y / m)
      (Subtype.val '' V) :=
    fun σ ↦ (contDiffOn_waveSeparatedActionBranch_div_m hI₀ (hG_smooth.of_le (by simp))
      σ m lam₁ lam₂ lam₃ 0 hm).mono (image_preimage_subset Subtype.val W)
  have hγV_ne : ∀ {τ : ℝ}, τ ≠ 0 → γ τ ∈ V := by
    intro τ hτ
    have hsq2 : Real.sqrt lam₃ ^ 2 = lam₃ := Real.sq_sqrt hlam₃.le
    have hcp : Real.cosh τ ≠ 0 := (Real.cosh_pos τ).ne'
    have hsh : Real.sinh τ ^ 2 = Real.cosh τ ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq τ]
    have hsinh_ne : Real.sinh τ ≠ 0 := mt Real.sinh_eq_zero.mp hτ
    have hD_eq : m ^ 2 - lam₃ * (γc τ 3) ^ 2 = m ^ 2 * (Real.sinh τ / Real.cosh τ) ^ 2 := by
      simp only [γc, waveGeodesicPosCoord_three]
      field_simp [(Real.sqrt_pos.mpr hlam₃).ne', hcp]
      rw [hsq2, hsh]
      ring
    refine ⟨hmemI₀ τ, ?_, ?_⟩
    · simp only [γ, waveGeodesicPosCoord_three]
      exact div_pos hm (mul_pos (Real.sqrt_pos.mpr hlam₃) (Real.cosh_pos τ))
    · simp only [γ]
      rw [hD_eq]
      have hq_ne : Real.sinh τ / Real.cosh τ ≠ 0 := div_ne_zero hsinh_ne hcp
      positivity
  have hbranch : ∀ (s : Set ℝ) (σ : ℝ), IsOpen s → σ ^ 2 = 1 →
      (∀ τ ∈ s, τ ≠ 0 ∧ σ * Real.sqrt (m ^ 2 - lam₃ * (γc τ 3) ^ 2) = -m * Real.tanh τ) →
      (waveMetric U f hf hf_pos hx3).IsPseudoGeodesicCurveOn γ s := by
    intro s σ hs hσ hsign
    have heik : ∀ y ∈ V,
        (waveMetric U f hf hf_pos hx3).eikonalNorm
          (fun z : U ↦ waveSeparatedActionBranch σ G m lam₁ lam₂ lam₃ 0 (z : Fin 4 → ℝ) / m) y =
          1 := by
      intro y hy
      exact eikonalNorm_waveSeparatedActionBranch_div_m hf hf_pos hx3 hσ hm hlam₁ y
        (hG_deriv _ hy.1) hy.2.1 hy.2.2
    have hint : IsMIntegralCurveOn γ
        (lorentzGrad (waveMetric U f hf hf_pos hx3)
          (fun z : U ↦ waveSeparatedActionBranch σ G m lam₁ lam₂ lam₃ 0 (z : Fin 4 → ℝ) / m))
        s := by
      refine isMIntegralCurveOn_open_of_hasDerivAt hs fun τ hτ ↦ ?_
      rcases hsign τ hτ with ⟨hτ0, hrad_sign⟩
      have hyV := hγV_ne hτ0
      rw [lorentzGrad_waveSeparatedActionBranch_div_m hf hf_pos hx3 σ m lam₁ lam₂ lam₃ 0 hm (γ τ)
        (hG_deriv _ hyV.1) hyV.2.1 hyV.2.2]
      refine (hasDerivAt_waveGeodesicPosCoord m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ hm hlam₁ hlam₃
        (hG_deriv _ hyV.1)).congr_deriv ?_
      funext i
      fin_cases i
      · rfl
      · rfl
      · rfl
      · change -m * Real.sinh τ / (Real.sqrt lam₃ * Real.cosh τ ^ 2) =
          σ * γc τ 3 * Real.sqrt (m ^ 2 - lam₃ * (γc τ 3) ^ 2) / m
        have hmul : σ * γc τ 3 * Real.sqrt (m ^ 2 - lam₃ * (γc τ 3) ^ 2) =
            γc τ 3 * (-m * Real.tanh τ) := by
          calc
            σ * γc τ 3 * Real.sqrt (m ^ 2 - lam₃ * (γc τ 3) ^ 2)
              = γc τ 3 * (σ * Real.sqrt (m ^ 2 - lam₃ * (γc τ 3) ^ 2)) := by ring
            _ = γc τ 3 * (-m * Real.tanh τ) := by rw [hrad_sign]
        rw [hmul]
        simp only [γc, waveGeodesicPosCoord_three, Real.tanh_eq_sinh_div_cosh]
        field_simp [hm.ne', (Real.sqrt_pos.mpr hlam₃).ne', (Real.cosh_pos τ).ne']
    exact ((isPseudoGeodesicCurveOn_waveMetric_of_separated_hj hf hf_pos hx3 hV_open (hSV σ)
      (m := 1) (fun y hy ↦ by simpa using heik y hy) hs (fun τ hτ ↦ hγV_ne (hsign τ hτ).1)
      hint)).1
  have hneg_geo : (waveMetric U f hf hf_pos hx3).IsPseudoGeodesicCurveOn γ (Iio 0) := by
    refine hbranch (Iio 0) 1 isOpen_Iio (by norm_num) fun τ hτ ↦ ⟨ne_of_lt hτ, ?_⟩
    have htanh_neg : Real.tanh τ < 0 := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_neg_of_neg_of_pos (by simpa using Real.sinh_lt_sinh.mpr hτ) (Real.cosh_pos τ)
    have hD_eq : m ^ 2 - lam₃ * (γc τ 3) ^ 2 = (m * (-Real.tanh τ)) ^ 2 := by
      have hsq2 : Real.sqrt lam₃ ^ 2 = lam₃ := Real.sq_sqrt hlam₃.le
      have hsh : Real.sinh τ ^ 2 = Real.cosh τ ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq τ]
      simp only [γc, waveGeodesicPosCoord_three, Real.tanh_eq_sinh_div_cosh]
      field_simp [(Real.sqrt_pos.mpr hlam₃).ne', (Real.cosh_pos τ).ne']
      rw [hsq2, hsh]
      ring
    rw [one_mul, hD_eq, Real.sqrt_sq (mul_nonneg hm.le (by linarith))]
    ring
  have hpos_geo : (waveMetric U f hf hf_pos hx3).IsPseudoGeodesicCurveOn γ (Ioi 0) := by
    refine hbranch (Ioi 0) (-1) isOpen_Ioi (by norm_num) fun τ hτ ↦ ⟨ne_of_gt hτ, ?_⟩
    have htanh_pos : 0 < Real.tanh τ := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.mpr hτ) (Real.cosh_pos τ)
    have hD_eq : m ^ 2 - lam₃ * (γc τ 3) ^ 2 = (m * Real.tanh τ) ^ 2 := by
      have hsq2 : Real.sqrt lam₃ ^ 2 = lam₃ := Real.sq_sqrt hlam₃.le
      have hsh : Real.sinh τ ^ 2 = Real.cosh τ ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq τ]
      simp only [γc, waveGeodesicPosCoord_three, Real.tanh_eq_sinh_div_cosh]
      field_simp [(Real.sqrt_pos.mpr hlam₃).ne', (Real.cosh_pos τ).ne']
      rw [hsq2, hsh]
      ring
    rw [hD_eq, Real.sqrt_sq (mul_nonneg hm.le htanh_pos.le)]
    ring
  have hg_open : ∀ x : U, ∀ u v : Fin 4 → ℝ,
      waveMetric U f hf hf_pos hx3 x u v = waveBilin f (x : Fin 4 → ℝ) u v :=
    fun _ _ _ ↦ by rw [waveMetric_apply, waveBilin_apply]
  have hΓs : ∀ y ∈ U, ∀ u v : Fin 4 → ℝ, waveGamma f y u v = waveGamma f y v u :=
    fun y _ u v ↦ waveGamma_symm f y u v
  have hΓc : ∀ y ∈ U, ∀ u v w : Fin 4 → ℝ,
      fderiv ℝ (waveBilin f) y u v w =
        waveBilin f y (waveGamma f y u v) w + waveBilin f y v (waveGamma f y u w) :=
    fun y hy u v w ↦ waveGamma_compat (hf y hy) (hf_pos y hy).ne' (hx3 y hy) u v w
  rw [(waveMetric U f hf hf_pos hx3).isPseudoGeodesicCurveOn_ofOpen_iff hg_open hΓs hΓc
    uniqueDiffOn_univ]
  rw [(waveMetric U f hf hf_pos hx3).isPseudoGeodesicCurveOn_ofOpen_iff hg_open hΓs hΓc
    isOpen_Iio.uniqueDiffOn] at hneg_geo
  rw [(waveMetric U f hf hf_pos hx3).isPseudoGeodesicCurveOn_ofOpen_iff hg_open hΓs hΓc
    isOpen_Ioi.uniqueDiffOn] at hpos_geo
  let acc : ℝ → (Fin 4 → ℝ) := fun r ↦
    deriv (deriv γc) r + waveGamma f (γc r) (deriv γc r) (deriv γc r)
  have hacc_ne : ∀ r : ℝ, r ≠ 0 → acc r = 0 := by
    intro r hr
    rcases lt_or_gt_of_ne hr with hlt | hgt
    · have h2 := hneg_geo.2 r hlt
      have hd1 : derivWithin γc (Iio 0) =ᶠ[𝓝 r] deriv γc := by
        filter_upwards [isOpen_Iio.mem_nhds hlt] with t ht
        exact derivWithin_of_mem_nhds (isOpen_Iio.mem_nhds ht)
      have hd2 : derivWithin (derivWithin γc (Iio 0)) (Iio 0) r = deriv (deriv γc) r := by
        rw [derivWithin_of_mem_nhds (isOpen_Iio.mem_nhds hlt), hd1.deriv_eq]
      rw [hd2, derivWithin_of_mem_nhds (isOpen_Iio.mem_nhds hlt)] at h2
      exact h2
    · have h2 := hpos_geo.2 r hgt
      have hd1 : derivWithin γc (Ioi 0) =ᶠ[𝓝 r] deriv γc := by
        filter_upwards [isOpen_Ioi.mem_nhds hgt] with t ht
        exact derivWithin_of_mem_nhds (isOpen_Ioi.mem_nhds ht)
      have hd2 : derivWithin (derivWithin γc (Ioi 0)) (Ioi 0) r = deriv (deriv γc) r := by
        rw [derivWithin_of_mem_nhds (isOpen_Ioi.mem_nhds hgt), hd1.deriv_eq]
      rw [hd2, derivWithin_of_mem_nhds (isOpen_Ioi.mem_nhds hgt)] at h2
      exact h2
  have hacc_cont : Continuous acc := by
    have hd1 : Continuous (deriv γc) := hγc_smooth.continuous_deriv (by simp)
    have hd2 : Continuous (deriv (deriv γc)) := (hγc_smooth.iterate_deriv 2).continuous
    have hΓ_cont : Continuous (fun r ↦ waveGamma f (γc r) (deriv γc r) (deriv γc r)) := by
      rw [continuous_iff_continuousAt]
      intro r
      have hfr : ContDiffAt ℝ ∞ f (γc r 0) := hf (γc r) (hmemU r)
      have hγ0_cont : ContinuousAt (fun t ↦ γc t 0) r :=
        ((continuous_apply 0).comp hγc_smooth.continuous).continuousAt
      have hf0_cont : ContinuousAt (fun t ↦ f (γc t 0)) r :=
        ContinuousAt.comp (x := r) hfr.continuousAt hγ0_cont
      have hf'd : DifferentiableAt ℝ (deriv f) (γc r 0) :=
        (hfr.derivWithin (m := 1) (by simp)).differentiableAt (by simp)
      have hf'0_cont : ContinuousAt (fun t ↦ deriv f (γc t 0)) r :=
        Filter.Tendsto.comp hf'd.continuousAt hγ0_cont
      have hx3_cont : ContinuousAt (fun t ↦ γc t 3) r :=
        ((continuous_apply 3).comp hγc_smooth.continuous).continuousAt
      rw [continuousAt_pi]
      intro i
      have h_eq : (fun t ↦ waveGamma f (γc t) (deriv γc t) (deriv γc t) i) = fun t ↦
          (![-(deriv γc t 0 * deriv γc t 3 + deriv γc t 3 * deriv γc t 0) / γc t 3,
            -(deriv γc t 1 * deriv γc t 3 + deriv γc t 3 * deriv γc t 1) / γc t 3 -
              (deriv f (γc t 0) / 2) * (deriv γc t 2 * deriv γc t 2),
            (deriv f (γc t 0) / (2 * f (γc t 0))) *
                (deriv γc t 0 * deriv γc t 2 + deriv γc t 2 * deriv γc t 0) -
              (deriv γc t 2 * deriv γc t 3 + deriv γc t 3 * deriv γc t 2) / γc t 3,
            (deriv γc t 0 * deriv γc t 1 + deriv γc t 1 * deriv γc t 0 +
                f (γc t 0) * (deriv γc t 2 * deriv γc t 2) -
                deriv γc t 3 * deriv γc t 3) / γc t 3] : Fin 4 → ℝ) i :=
        funext fun t ↦ congrFun (waveGamma_apply f (γc t) (deriv γc t) (deriv γc t)) i
      rw [h_eq]
      have hd0c : ContinuousAt (fun t ↦ deriv γc t 0) r :=
        ((continuous_apply 0).comp hd1).continuousAt
      have hd1c : ContinuousAt (fun t ↦ deriv γc t 1) r :=
        ((continuous_apply 1).comp hd1).continuousAt
      have hd2c : ContinuousAt (fun t ↦ deriv γc t 2) r :=
        ((continuous_apply 2).comp hd1).continuousAt
      have hd3c : ContinuousAt (fun t ↦ deriv γc t 3) r :=
        ((continuous_apply 3).comp hd1).continuousAt
      have hx3ne : γc r 3 ≠ 0 := hx3 (γc r) (hmemU r)
      have hfne : 2 * f (γc r 0) ≠ 0 := mul_ne_zero two_ne_zero (hf_pos (γc r) (hmemU r)).ne'
      fin_cases i
      · exact (((hd0c.mul hd3c).add (hd3c.mul hd0c)).neg).div hx3_cont hx3ne
      · exact ((((hd1c.mul hd3c).add (hd3c.mul hd1c)).neg).div hx3_cont hx3ne).sub
          ((hf'0_cont.div_const 2).mul (hd2c.mul hd2c))
      · exact ((hf'0_cont.div (continuousAt_const.mul hf0_cont) hfne).mul
          ((hd0c.mul hd2c).add (hd2c.mul hd0c))).sub
          (((hd2c.mul hd3c).add (hd3c.mul hd2c)).div hx3_cont hx3ne)
      · exact ((((hd0c.mul hd1c).add (hd1c.mul hd0c)).add (hf0_cont.mul (hd2c.mul hd2c))).sub
          (hd3c.mul hd3c)).div hx3_cont hx3ne
    exact hd2.add hΓ_cont
  have hacc_all : ∀ r : ℝ, acc r = 0 := by
    have hd : Dense ({0}ᶜ : Set ℝ) := dense_compl_singleton 0
    have heq : acc = fun _ ↦ 0 :=
      Continuous.ext_on hd hacc_cont continuous_const fun r hr ↦ hacc_ne r hr
    exact fun r ↦ congrFun heq r
  refine ⟨⟨(hγc_smooth.of_le (by simp)).contDiffOn, fun r _ ↦ ?_⟩, fun τ ↦ ?_⟩
  · change derivWithin (derivWithin γc univ) univ r +
        waveGamma f (γc r) (derivWithin γc univ r) (derivWithin γc univ r) = 0
    rw [derivWithin_univ, derivWithin_univ]
    exact hacc_all r
  · have hd := hasDerivAt_waveGeodesicPosCoord m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ
      hm hlam₁ hlam₃ (hG_deriv _ (hmemI₀ τ))
    have hvel : curveVelocity 𝓘(ℝ, Fin 4 → ℝ) γ τ =
        ![(γc τ 3) ^ 2 * lam₁ / m,
          (γc τ 3) ^ 2 * ((lam₃ - lam₂ ^ 2 / f (γc τ 0)) / (2 * lam₁)) / m,
          (γc τ 3) ^ 2 * lam₂ / (m * f (γc τ 0)),
          -m * Real.sinh τ / (Real.sqrt lam₃ * Real.cosh τ ^ 2)] := by
      rw [← curveVelocityWithin_univ]
      exact curveVelocityWithin_open_eq isOpen_univ (mem_univ τ) hd
    rw [hvel, waveMetric_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hsq : Real.sqrt lam₃ ≠ 0 := (Real.sqrt_pos.mpr hlam₃).ne'
    have hsq2 : Real.sqrt lam₃ ^ 2 = lam₃ := Real.sq_sqrt hlam₃.le
    have hcp : Real.cosh τ ≠ 0 := (Real.cosh_pos τ).ne'
    have hsh : Real.sinh τ ^ 2 = Real.cosh τ ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq τ]
    have hfne : f (γc τ 0) ≠ 0 := (hf_pos (γc τ) (hmemU τ)).ne'
    change _ = 1
    simp only [γ, γc, waveGeodesicPosCoord_three]
    field_simp [hm.ne', hlam₁, hlam₃.ne', hsq, hcp, hfne]
    rw [hsq2, hsh]
    ring

/-! ### 3. Unbounded Radial Regime (`λ₃ < 0`): Infinite Motion and Geodesic -/

/-- Proper-time geodesic coordinates for `λ₃ < 0` on `τ ∈ (-∞, 0)` (unbounded motion). -/
def waveGeodesicNegCoord (G : ℝ → ℝ) (m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ : ℝ) : Fin 4 → ℝ :=
  let x0 := 2 * lam₁ * m / (-lam₃ * (Real.exp (-2 * τ) - 1)) - 2 * lam₁ * c₃
  ![x0,
    (lam₃ * x0 - lam₂ ^ 2 * G x0) / (2 * lam₁ ^ 2) - c₁,
    lam₂ * G x0 / lam₁ - c₂,
    m / (Real.sqrt (-lam₃) * Real.sinh (-τ))]

@[simp] theorem waveGeodesicNegCoord_zero (G : ℝ → ℝ) (m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ : ℝ) :
    waveGeodesicNegCoord G m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ 0 =
      2 * lam₁ * m / (-lam₃ * (Real.exp (-2 * τ) - 1)) - 2 * lam₁ * c₃ := by
  rw [waveGeodesicNegCoord]
  rfl

@[simp] theorem waveGeodesicNegCoord_one (G : ℝ → ℝ) (m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ : ℝ) :
    waveGeodesicNegCoord G m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ 1 =
      (lam₃ * waveGeodesicNegCoord G m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ 0 -
        lam₂ ^ 2 * G (waveGeodesicNegCoord G m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ 0)) /
          (2 * lam₁ ^ 2) - c₁ := by
  rw [waveGeodesicNegCoord_zero, waveGeodesicNegCoord]
  rfl

@[simp] theorem waveGeodesicNegCoord_two (G : ℝ → ℝ) (m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ : ℝ) :
    waveGeodesicNegCoord G m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ 2 =
      lam₂ * G (waveGeodesicNegCoord G m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ 0) / lam₁ - c₂ := by
  rw [waveGeodesicNegCoord_zero, waveGeodesicNegCoord]
  rfl

@[simp] theorem waveGeodesicNegCoord_three (G : ℝ → ℝ) (m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ : ℝ) :
    waveGeodesicNegCoord G m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ 3 =
      m / (Real.sqrt (-lam₃) * Real.sinh (-τ)) := by
  rw [waveGeodesicNegCoord]
  rfl

/-- **Unbounded / infinite radial motion (`λ₃ < 0`)**: as `τ → 0⁻`, `x³(τ) → +∞`. -/
theorem tendsto_waveGeodesicNegCoord_x3_atTop (G : ℝ → ℝ) (m lam₁ lam₂ lam₃ c₁ c₂ c₃ : ℝ)
    (hm : 0 < m) (hlam₃ : lam₃ < 0) :
    Tendsto (fun τ ↦ waveGeodesicNegCoord G m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ 3) (𝓝[<] 0) atTop := by
  have hsq : 0 < Real.sqrt (-lam₃) := Real.sqrt_pos.mpr (neg_pos.mpr hlam₃)
  have hsinh0 : Tendsto (fun τ : ℝ ↦ Real.sinh (-τ)) (𝓝[<] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun τ (hτ : τ < 0) ↦
      Real.sinh_pos_iff.mpr (neg_pos.mpr hτ)⟩
    have hcont : Continuous (fun τ : ℝ ↦ Real.sinh (-τ)) := Real.continuous_sinh.comp continuous_neg
    simpa using hcont.tendsto 0 |>.mono_left nhdsWithin_le_nhds
  have hden : Tendsto (fun τ : ℝ ↦ Real.sqrt (-lam₃) * Real.sinh (-τ)) (𝓝[<] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun τ (hτ : τ < 0) ↦
      mul_pos hsq (Real.sinh_pos_iff.mpr (neg_pos.mpr hτ))⟩
    simpa using (tendsto_const_nhds.mul (hsinh0.mono_right nhdsWithin_le_nhds))
  have hinv : Tendsto (fun τ : ℝ ↦ (Real.sqrt (-lam₃) * Real.sinh (-τ))⁻¹) (𝓝[<] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp hden
  simpa only [waveGeodesicNegCoord_three, div_eq_mul_inv] using
    Filter.Tendsto.const_mul_atTop hm hinv

/-- On `τ < 0` with `λ₃ < 0`, `waveGeodesicNegCoord` satisfies all three Hamilton–Jacobi trajectory
equations `∂S/∂λ_a = 0` (`a = 1, 2, 3`) and is a unit-speed Levi-Civita geodesic of
`waveMetric U f` on `Iio 0`. -/
theorem isPseudoGeodesicCurveOn_waveGeodesicNeg {U : Opens (Fin 4 → ℝ)} {I₀ : Set ℝ}
    (hI₀ : IsOpen I₀) {f G : ℝ → ℝ}
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 0))
    (hf_pos : ∀ x ∈ U, 0 < f (x 0)) (hx3 : ∀ x ∈ U, x 3 ≠ 0)
    (hG_smooth : ContDiffOn ℝ 2 G I₀)
    (hG_deriv : ∀ t ∈ I₀, HasDerivAt G (1 / f t) t)
    (m lam₁ lam₂ lam₃ c₁ c₂ c₃ : ℝ)
    (hm : 0 < m) (hlam₁ : lam₁ ≠ 0) (hlam₃ : lam₃ < 0)
    (hmemU : ∀ τ < 0, waveGeodesicNegCoord G m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ ∈ U)
    (hmemI₀ : ∀ τ < 0, waveGeodesicNegCoord G m lam₁ lam₂ lam₃ c₁ c₂ c₃ τ 0 ∈ I₀) :
    let γc := waveGeodesicNegCoord G m lam₁ lam₂ lam₃ c₁ c₂ c₃
    let γ : ℝ → U := fun τ ↦
      if hτ : τ < 0 then ⟨γc τ, hmemU τ hτ⟩ else ⟨γc (-1), hmemU (-1) (by norm_num)⟩
    (∀ τ < 0,
        -(lam₃ * γc τ 0 - lam₂ ^ 2 * G (γc τ 0)) / (2 * lam₁ ^ 2) + γc τ 1 + c₁ = 0 ∧
        -(lam₂ * G (γc τ 0)) / lam₁ + γc τ 2 + c₂ = 0 ∧
        γc τ 0 / (2 * lam₁) -
            (γc τ 3) ^ 2 / (2 * (m + Real.sqrt (m ^ 2 - lam₃ * (γc τ 3) ^ 2))) + c₃ = 0) ∧
      (waveMetric U f hf hf_pos hx3).IsPseudoGeodesicCurveOn γ (Iio 0) ∧
      ∀ τ ∈ Iio (0 : ℝ),
        waveMetric U f hf hf_pos hx3 (γ τ)
          (curveVelocityWithin 𝓘(ℝ, Fin 4 → ℝ) γ (Iio 0) τ)
          (curveVelocityWithin 𝓘(ℝ, Fin 4 → ℝ) γ (Iio 0) τ) = 1 := by
  intro γc γ
  have hμ : 0 < -lam₃ := neg_pos.mpr hlam₃
  have hsq : Real.sqrt (-lam₃) ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
  have hsq2 : Real.sqrt (-lam₃) ^ 2 = -lam₃ := Real.sq_sqrt hμ.le
  have h2sinh_exp : ∀ τ : ℝ,
      2 * Real.sinh (-τ) * Real.exp (-τ) = Real.exp (-2 * τ) - 1 := by
    intro τ
    rw [Real.sinh_eq]
    have h1 : Real.exp (-τ) * Real.exp (-τ) = Real.exp (-2 * τ) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (- -τ) * Real.exp (-τ) = 1 := by
      rw [← Real.exp_add, show - -τ + -τ = 0 by ring, Real.exp_zero]
    linarith
  have hsqrt_neg : ∀ τ < 0,
      Real.sqrt (m ^ 2 - lam₃ * (γc τ 3) ^ 2) = m * Real.cosh (-τ) / Real.sinh (-τ) := by
    intro τ hτ
    have hsp : 0 < Real.sinh (-τ) := Real.sinh_pos_iff.mpr (neg_pos.mpr hτ)
    have hch : Real.cosh (-τ) ^ 2 = Real.sinh (-τ) ^ 2 + 1 := by
      linarith [Real.cosh_sq_sub_sinh_sq (-τ)]
    have hD_eq : m ^ 2 - lam₃ * (γc τ 3) ^ 2 = (m * Real.cosh (-τ) / Real.sinh (-τ)) ^ 2 := by
      simp only [γc, waveGeodesicNegCoord_three]
      field_simp [hsq, hsp.ne']
      rw [hsq2, hch]
      ring
    rw [hD_eq, Real.sqrt_sq (div_pos (mul_pos hm (Real.cosh_pos (-τ))) hsp).le]
  have heqs : ∀ τ < 0,
      -(lam₃ * γc τ 0 - lam₂ ^ 2 * G (γc τ 0)) / (2 * lam₁ ^ 2) + γc τ 1 + c₁ = 0 ∧
      -(lam₂ * G (γc τ 0)) / lam₁ + γc τ 2 + c₂ = 0 ∧
      γc τ 0 / (2 * lam₁) -
          (γc τ 3) ^ 2 / (2 * (m + Real.sqrt (m ^ 2 - lam₃ * (γc τ 3) ^ 2))) + c₃ = 0 := by
    intro τ hτ
    have hsp : 0 < Real.sinh (-τ) := Real.sinh_pos_iff.mpr (neg_pos.mpr hτ)
    have hexp_gt : 1 < Real.exp (-2 * τ) := Real.one_lt_exp_iff.mpr (by linarith)
    have he1 : Real.exp (-2 * τ) - 1 ≠ 0 := by linarith
    refine ⟨by simp only [γc, waveGeodesicNegCoord_zero, waveGeodesicNegCoord_one]; ring,
      by simp only [γc, waveGeodesicNegCoord_zero, waveGeodesicNegCoord_two]; ring, ?_⟩
    rw [hsqrt_neg τ hτ]
    have hsc : Real.sinh (-τ) + Real.cosh (-τ) = Real.exp (-τ) := by
      rw [Real.sinh_eq, Real.cosh_eq]; ring
    have hm_add : m + m * Real.cosh (-τ) / Real.sinh (-τ) =
        m * Real.exp (-τ) / Real.sinh (-τ) := by
      rw [← hsc]
      field_simp [hsp.ne']
    have hrad : (γc τ 3) ^ 2 / (2 * (m + m * Real.cosh (-τ) / Real.sinh (-τ))) =
        m / (-lam₃ * (Real.exp (-2 * τ) - 1)) := by
      rw [hm_add, ← h2sinh_exp τ]
      dsimp only [γc]
      rw [waveGeodesicNegCoord_three]
      have h2se : 2 * Real.sinh (-τ) * Real.exp (-τ) ≠ 0 := by
        rw [h2sinh_exp τ]; exact he1
      field_simp [hm.ne', hsq, hsp.ne', (Real.exp_pos (-τ)).ne', hlam₃.ne, hμ.ne', h2se]
      rw [hsq2]
      ring
    rw [hrad]
    dsimp only [γc]
    rw [waveGeodesicNegCoord_zero]
    field_simp [hlam₁, hlam₃.ne, hμ.ne', he1]
    ring
  let W : Set (Fin 4 → ℝ) := {y | y 0 ∈ I₀ ∧ 0 < y 3 ∧ 0 < m ^ 2 - lam₃ * (y 3) ^ 2}
  have hW_open : IsOpen W := by
    have h1 : IsOpen {y : Fin 4 → ℝ | y 0 ∈ I₀} := hI₀.preimage (continuous_apply 0)
    have h2 : IsOpen {y : Fin 4 → ℝ | 0 < y 3} := isOpen_lt continuous_const (continuous_apply 3)
    have h3 : IsOpen {y : Fin 4 → ℝ | 0 < m ^ 2 - lam₃ * (y 3) ^ 2} :=
      isOpen_lt continuous_const
        (continuous_const.sub (continuous_const.mul ((continuous_apply 3).pow 2)))
    exact h1.inter (h2.inter h3)
  let V : Set U := Subtype.val ⁻¹' W
  have hV_open : IsOpen V := hW_open.preimage continuous_subtype_val
  have hSV : ContDiffOn ℝ 2
      (fun y : Fin 4 → ℝ ↦ waveSeparatedActionBranch 1 G m lam₁ lam₂ lam₃ 0 y / m)
      (Subtype.val '' V) :=
    (contDiffOn_waveSeparatedActionBranch_div_m hI₀ hG_smooth 1 m lam₁ lam₂ lam₃ 0 hm).mono
      (image_preimage_subset Subtype.val W)
  have hγ_coe : ∀ {t : ℝ}, t < 0 → (γ t : Fin 4 → ℝ) = γc t := by
    intro t ht
    simp [γ, ht]
  have hγV : ∀ τ ∈ Iio (0 : ℝ), γ τ ∈ V := by
    intro τ hτ
    have hτ' : τ < 0 := hτ
    have hsp : 0 < Real.sinh (-τ) := Real.sinh_pos_iff.mpr (neg_pos.mpr hτ')
    have hx3_pos : 0 < γc τ 3 := by
      dsimp only [γc]
      rw [waveGeodesicNegCoord_three]
      exact div_pos hm (mul_pos (Real.sqrt_pos.mpr hμ) hsp)
    have hD_pos : 0 < m ^ 2 - lam₃ * (γc τ 3) ^ 2 := by
      have : 0 ≤ -lam₃ * (γc τ 3) ^ 2 := mul_nonneg hμ.le (sq_nonneg _)
      linarith [pow_pos hm 2]
    change (γ τ : Fin 4 → ℝ) ∈ W
    rw [hγ_coe hτ']
    exact ⟨hmemI₀ τ hτ', hx3_pos, hD_pos⟩
  have heik : ∀ y ∈ V,
      (waveMetric U f hf hf_pos hx3).eikonalNorm
        (fun z : U ↦ waveSeparatedActionBranch 1 G m lam₁ lam₂ lam₃ 0 (z : Fin 4 → ℝ) / m) y =
        1 := by
    intro y hy
    exact eikonalNorm_waveSeparatedActionBranch_div_m hf hf_pos hx3 (by norm_num) hm hlam₁ y
      (hG_deriv _ hy.1) hy.2.1 hy.2.2
  have hint : IsMIntegralCurveOn γ
      (lorentzGrad (waveMetric U f hf hf_pos hx3)
        (fun z : U ↦ waveSeparatedActionBranch 1 G m lam₁ lam₂ lam₃ 0 (z : Fin 4 → ℝ) / m))
      (Iio 0) := by
    refine isMIntegralCurveOn_open_of_hasDerivAt isOpen_Iio fun τ (hτ : τ < 0) ↦ ?_
    have hyV := hγV τ hτ
    have hγ_eq : (fun t ↦ (γ t : Fin 4 → ℝ)) =ᶠ[𝓝 τ] γc := by
      filter_upwards [isOpen_Iio.mem_nhds hτ] with t (ht : t < 0)
      exact hγ_coe ht
    rw [lorentzGrad_waveSeparatedActionBranch_div_m hf hf_pos hx3 1 m lam₁ lam₂ lam₃ 0 hm (γ τ)
      (hG_deriv _ hyV.1) hyV.2.1 hyV.2.2]
    change HasDerivAt (fun t ↦ (γ t : Fin 4 → ℝ))
      ![((γ τ : Fin 4 → ℝ) 3) ^ 2 * lam₁ / m,
        ((γ τ : Fin 4 → ℝ) 3) ^ 2 * ((lam₃ - lam₂ ^ 2 / f ((γ τ : Fin 4 → ℝ) 0)) / (2 * lam₁)) / m,
        ((γ τ : Fin 4 → ℝ) 3) ^ 2 * lam₂ / (m * f ((γ τ : Fin 4 → ℝ) 0)),
        1 * (γ τ : Fin 4 → ℝ) 3 * Real.sqrt (m ^ 2 - lam₃ * ((γ τ : Fin 4 → ℝ) 3) ^ 2) / m] τ
    rw [hγ_coe hτ]
    have hsp : 0 < Real.sinh (-τ) := Real.sinh_pos_iff.mpr (neg_pos.mpr hτ)
    have hexp_gt : 1 < Real.exp (-2 * τ) := Real.one_lt_exp_iff.mpr (by linarith)
    have he1 : Real.exp (-2 * τ) - 1 ≠ 0 := by linarith
    have hd_exp : HasDerivAt (fun t : ℝ ↦ Real.exp (-2 * t) - 1)
        (-2 * Real.exp (-2 * τ)) τ := by
      have hlin : HasDerivAt (fun t : ℝ ↦ -2 * t) (-2) τ := by
        simpa using (hasDerivAt_id τ).const_mul (-2)
      simpa [mul_comm] using ((Real.hasDerivAt_exp (-2 * τ)).comp τ hlin).sub_const 1
    have hx0 : HasDerivAt (fun t ↦ γc t 0) ((γc τ 3) ^ 2 * lam₁ / m) τ := by
      have hinv := (hd_exp.const_mul (-lam₃)).inv (mul_ne_zero hμ.ne' he1)
      have hmul := (hinv.const_mul (2 * lam₁ * m)).sub_const (2 * lam₁ * c₃)
      refine (hmul.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
      · dsimp only [γc]
        simp only [waveGeodesicNegCoord_zero, div_eq_mul_inv, Pi.inv_apply]
      · dsimp only [γc]
        rw [waveGeodesicNegCoord_three]
        have hexp2 : Real.exp (-2 * τ) = Real.exp (-τ) ^ 2 := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        have hsq_rel : (Real.exp (-2 * τ) - 1) ^ 2 =
            4 * Real.sinh (-τ) ^ 2 * Real.exp (-τ) ^ 2 := by
          rw [← h2sinh_exp τ]
          ring
        rw [mul_pow, hsq_rel, hexp2]
        field_simp [hm.ne', hlam₃.ne, hμ.ne', hsq, hsp.ne', (Real.exp_pos (-τ)).ne']
        rw [hsq2]
        ring
    have hGx0 : HasDerivAt (fun t ↦ G (γc t 0))
        ((1 / f (γc τ 0)) * ((γc τ 3) ^ 2 * lam₁ / m)) τ :=
      (hG_deriv _ (hmemI₀ τ hτ)).comp τ hx0
    have hx1 : HasDerivAt (fun t ↦ γc t 1)
        ((γc τ 3) ^ 2 * ((lam₃ - lam₂ ^ 2 / f (γc τ 0)) / (2 * lam₁)) / m) τ := by
      have ht := (((hx0.const_mul lam₃).sub (hGx0.const_mul (lam₂ ^ 2))).div_const
        (2 * lam₁ ^ 2)).sub_const c₁
      refine (ht.congr_of_eventuallyEq (Eventually.of_forall fun t ↦
        (waveGeodesicNegCoord_one G m lam₁ lam₂ lam₃ c₁ c₂ c₃ t).symm)).congr_deriv ?_
      field_simp [hm.ne', hlam₁]
    have hx2 : HasDerivAt (fun t ↦ γc t 2)
        ((γc τ 3) ^ 2 * lam₂ / (m * f (γc τ 0))) τ := by
      have ht := ((hGx0.const_mul lam₂).div_const lam₁).sub_const c₂
      refine (ht.congr_of_eventuallyEq (Eventually.of_forall fun t ↦
        (waveGeodesicNegCoord_two G m lam₁ lam₂ lam₃ c₁ c₂ c₃ t).symm)).congr_deriv ?_
      field_simp [hm.ne', hlam₁]
    have hx3 : HasDerivAt (fun t ↦ γc t 3)
        (1 * γc τ 3 * Real.sqrt (m ^ 2 - lam₃ * (γc τ 3) ^ 2) / m) τ := by
      have hsinh_neg : HasDerivAt (fun t : ℝ ↦ Real.sinh (-t)) (-Real.cosh (-τ)) τ :=
        (((Real.hasDerivAt_sinh (-τ)).comp τ (hasDerivAt_id τ).neg).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
      have hd := (hsinh_neg.const_mul (Real.sqrt (-lam₃))).inv (mul_ne_zero hsq hsp.ne')
      refine (hd.const_mul m).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
          |>.congr_deriv ?_
      · dsimp only [γc]
        simp only [waveGeodesicNegCoord_three, div_eq_mul_inv, Pi.inv_apply]
      · rw [hsqrt_neg τ hτ]
        dsimp only [γc]
        rw [waveGeodesicNegCoord_three]
        field_simp [hm.ne', hsq, hsp.ne']
    have hγc_d : HasDerivAt γc
        ![(γc τ 3) ^ 2 * lam₁ / m,
          (γc τ 3) ^ 2 * ((lam₃ - lam₂ ^ 2 / f (γc τ 0)) / (2 * lam₁)) / m,
          (γc τ 3) ^ 2 * lam₂ / (m * f (γc τ 0)),
          1 * γc τ 3 * Real.sqrt (m ^ 2 - lam₃ * (γc τ 3) ^ 2) / m] τ := by
      rw [hasDerivAt_pi]
      intro i
      fin_cases i
      · exact hx0
      · exact hx1
      · exact hx2
      · exact hx3
    exact hγc_d.congr_of_eventuallyEq hγ_eq
  have hgeo := isPseudoGeodesicCurveOn_waveMetric_of_separated_hj hf hf_pos hx3 hV_open hSV
    (m := 1) (fun y hy ↦ by simpa using heik y hy) isOpen_Iio hγV hint
  exact ⟨heqs, hgeo.1, fun τ hτ ↦ by simpa using hgeo.2 τ hτ⟩

end Papers.arxiv_2012_08470

end
