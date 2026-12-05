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

public import Papers.arxiv_2012_08470.UnifiedShapovalov

/-!
# Unified Radial Primitive and Separated Hamilton–Jacobi & Eikonal Integrals

This module formalizes the universal radial primitive `waveRadialS₃` and the unified separated
complete integrals of the Hamilton–Jacobi (`g(∇S, ∇S) = m²`) and eikonal (`g(∇Ψ, ∇Ψ) = 0`)
equations shared by the Shapovalov type II wave-like spacetime models B1 and B2 in
`arXiv:2012.08470`.

Given an open wave-coordinate domain `I₀ ⊆ ℝ` on which `f(t) > 0` and an antiderivative `G`
satisfying `G'(t) = 1 / f(t)` on `I₀`, the separated test-particle action
`S(x) = (λ₃ x⁰ - λ₂² G(x⁰)) / (2 λ₁) + λ₁ x¹ + λ₂ x² + S₃(m, λ₃, x³) + F(λ₁, λ₂, λ₃)`
and separated eikonal function
`Ψ(x) = -(λ₃² x⁰ + λ₂² G(x⁰)) / (2 λ₁) + λ₁ x¹ + λ₂ x² + λ₃ x³ + F(λ₁, λ₂, λ₃)`
solve the Hamilton–Jacobi and eikonal partial differential equations on `waveMetric U f`, and
their derivatives with respect to `λ₁, λ₂, λ₃` yield the three trajectory relations `∂S/∂λ_a = 0`.

## Main declarations

- `Papers.arxiv_2012_08470.waveRadialS₃`, `waveRadialS₃_def`, `hasDerivAt_waveRadialS₃_z`,
  `hasDerivAt_waveRadialS₃_lam₃`: radial primitive
  `m log z + √(m² - λ₃ z²) - m log(m + √(m² - λ₃ z²))` and its spatial and parameter derivatives.
- `Papers.arxiv_2012_08470.waveSeparatedActionBranch`, `waveSeparatedAction`,
  `waveSeparatedAction_def`, `eikonalNorm_waveSeparatedAction`,
  `eikonalNorm_waveSeparatedActionBranch_div_m`: separated action and proper-time rescaling.
- `Papers.arxiv_2012_08470.waveSeparatedEikonal`, `waveSeparatedEikonal_def`,
  `eikonalNorm_waveSeparatedEikonal`: separated eikonal solution.
- `Papers.arxiv_2012_08470.hasDerivAt_waveSeparatedAction_lam₁`,
  `hasDerivAt_waveSeparatedAction_lam₂`, `hasDerivAt_waveSeparatedAction_lam₃`: partial
  derivatives `∂S/∂λ₁`, `∂S/∂λ₂`, and `∂S/∂λ₃`.

## Source correspondence

- `main.tex` (`arXiv:2012.08470`): Section 1 Equations (4)–(5),
  Subsection 2.1 Equations (18)–(23), and Subsection 3.1 Equations (32)–(38).

## Formalization notes

None (provides the exact unified separated action and eikonal integrals instantiated in
`B1HamiltonJacobi` and `B2HamiltonJacobi`).
-/

public section

open Bundle CovariantDerivative Filter Function Manifold Module PseudoRiemannian Set
  TauCeti.Manifold TopologicalSpace VectorField
open scoped BigOperators ContDiff Manifold Matrix Topology

noncomputable section

namespace Papers.arxiv_2012_08470

/-! ### 1. Universal Radial Action Primitive `waveRadialS₃` -/

/-- Universal radial Hamilton–Jacobi primitive
`S₃(m, λ₃, z) = m log z + √(m² - λ₃ z²) - m log(m + √(m² - λ₃ z²))`. -/
def waveRadialS₃ (m lam₃ z : ℝ) : ℝ :=
  m * Real.log z + Real.sqrt (m ^ 2 - lam₃ * z ^ 2) -
    m * Real.log (m + Real.sqrt (m ^ 2 - lam₃ * z ^ 2))

theorem waveRadialS₃_def (m lam₃ z : ℝ) :
    waveRadialS₃ m lam₃ z =
      m * Real.log z + Real.sqrt (m ^ 2 - lam₃ * z ^ 2) -
        m * Real.log (m + Real.sqrt (m ^ 2 - lam₃ * z ^ 2)) := by
  rw [waveRadialS₃]

/-- Radial derivative `∂_z S₃(m, λ₃, z) = √(m² - λ₃ z²) / z` on `z > 0`, `m > 0`,
`m² - λ₃ z² > 0`. -/
theorem hasDerivAt_waveRadialS₃_z {m lam₃ z : ℝ}
    (hm : 0 < m) (hz : 0 < z) (hD : 0 < m ^ 2 - lam₃ * z ^ 2) :
    HasDerivAt (waveRadialS₃ m lam₃) (Real.sqrt (m ^ 2 - lam₃ * z ^ 2) / z) z := by
  set w := Real.sqrt (m ^ 2 - lam₃ * z ^ 2)
  have hw_pos : 0 < w := Real.sqrt_pos.mpr hD
  have hmw_pos : 0 < m + w := add_pos hm hw_pos
  have hquad : HasDerivAt (fun t : ℝ ↦ m ^ 2 - lam₃ * t ^ 2) (-2 * lam₃ * z) z := by
    have hp := (hasDerivAt_pow 2 z).const_mul lam₃
    refine (hp.const_sub (m ^ 2)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  have hw_deriv : HasDerivAt (fun t : ℝ ↦ Real.sqrt (m ^ 2 - lam₃ * t ^ 2))
      ((-lam₃ * z) / w) z := by
    refine (hquad.sqrt hD.ne').congr_deriv ?_
    change -2 * lam₃ * z / (2 * w) = (-lam₃ * z) / w
    field_simp [hw_pos.ne']
  have hlog1 : HasDerivAt (fun t : ℝ ↦ m * Real.log t) (m / z) z := by
    simpa [div_eq_mul_inv] using (Real.hasDerivAt_log hz.ne').const_mul m
  have hlog2 : HasDerivAt (fun t : ℝ ↦ m * Real.log (m + Real.sqrt (m ^ 2 - lam₃ * t ^ 2)))
      (m * ((-lam₃ * z / w) / (m + w))) z := by
    have h1 := hw_deriv.const_add m
    have h2 := (Real.hasDerivAt_log hmw_pos.ne').comp z h1
    simpa [div_eq_inv_mul, mul_comm] using h2.const_mul m
  have htot := (hlog1.add hw_deriv).sub hlog2
  refine (htot.congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ (waveRadialS₃_def m lam₃ t).symm)).congr_deriv ?_
  have hw_sq : w ^ 2 = m ^ 2 - lam₃ * z ^ 2 := Real.sq_sqrt hD.le
  field_simp [hz.ne', hw_pos.ne', hmw_pos.ne']
  linear_combination -w * hw_sq

theorem deriv_waveRadialS₃_z {m lam₃ z : ℝ}
    (hm : 0 < m) (hz : 0 < z) (hD : 0 < m ^ 2 - lam₃ * z ^ 2) :
    deriv (waveRadialS₃ m lam₃) z = Real.sqrt (m ^ 2 - lam₃ * z ^ 2) / z :=
  (hasDerivAt_waveRadialS₃_z hm hz hD).deriv

theorem deriv_waveRadialS₃_z_sq {m lam₃ z : ℝ}
    (hm : 0 < m) (hz : 0 < z) (hD : 0 < m ^ 2 - lam₃ * z ^ 2) :
    (deriv (waveRadialS₃ m lam₃) z) ^ 2 = m ^ 2 / z ^ 2 - lam₃ := by
  rw [deriv_waveRadialS₃_z hm hz hD, div_pow, Real.sq_sqrt hD.le]
  field_simp [hz.ne']

/-- Smoothness (`C^∞`) of `z ↦ waveRadialS₃ m lam₃ z` at any `z > 0` with `m > 0` and
`m² - lam₃ z² > 0`. -/
theorem contDiffAt_waveRadialS₃_z {m lam₃ z : ℝ}
    (hm : 0 < m) (hz : 0 < z) (hD : 0 < m ^ 2 - lam₃ * z ^ 2) :
    ContDiffAt ℝ ∞ (waveRadialS₃ m lam₃) z := by
  unfold waveRadialS₃
  have hquad : ContDiffAt ℝ ∞ (fun t : ℝ ↦ m ^ 2 - lam₃ * t ^ 2) z :=
    contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_id.pow 2))
  have hw : ContDiffAt ℝ ∞ (fun t : ℝ ↦ Real.sqrt (m ^ 2 - lam₃ * t ^ 2)) z :=
    hquad.sqrt hD.ne'
  have hmw : m + Real.sqrt (m ^ 2 - lam₃ * z ^ 2) ≠ 0 :=
    (add_pos hm (Real.sqrt_pos.mpr hD)).ne'
  exact ((contDiffAt_const.mul (Real.contDiffAt_log.mpr hz.ne')).add hw).sub
    (contDiffAt_const.mul ((contDiffAt_const.add hw).log hmw))

/-- Parameter derivative `∂_{λ₃} S₃(m, λ₃, z) = -z² / (2 (m + √(m² - λ₃ z²)))` for `m > 0` and
`m² - λ₃ z² > 0`. -/
theorem hasDerivAt_waveRadialS₃_lam₃ {m lam₃ z : ℝ}
    (hm : 0 < m) (hD : 0 < m ^ 2 - lam₃ * z ^ 2) :
    HasDerivAt (fun l₃ ↦ waveRadialS₃ m l₃ z)
      (-z ^ 2 / (2 * (m + Real.sqrt (m ^ 2 - lam₃ * z ^ 2)))) lam₃ := by
  set w := Real.sqrt (m ^ 2 - lam₃ * z ^ 2)
  have hw_pos : 0 < w := Real.sqrt_pos.mpr hD
  have hmw_pos : 0 < m + w := add_pos hm hw_pos
  have hlin : HasDerivAt (fun l₃ : ℝ ↦ m ^ 2 - l₃ * z ^ 2) (-z ^ 2) lam₃ := by
    refine ((hasDerivAt_id lam₃).mul_const (z ^ 2)).const_sub (m ^ 2) |>.congr_deriv ?_
    ring
  have hw_deriv : HasDerivAt (fun l₃ : ℝ ↦ Real.sqrt (m ^ 2 - l₃ * z ^ 2))
      (-z ^ 2 / (2 * w)) lam₃ := hlin.sqrt hD.ne'
  have hlog2 : HasDerivAt (fun l₃ : ℝ ↦ m * Real.log (m + Real.sqrt (m ^ 2 - l₃ * z ^ 2)))
      (m * ((-z ^ 2 / (2 * w)) / (m + w))) lam₃ := by
    have h2 := (Real.hasDerivAt_log hmw_pos.ne').comp lam₃ (hw_deriv.const_add m)
    simpa [div_eq_inv_mul, mul_comm] using h2.const_mul m
  have htot := ((hasDerivAt_const lam₃ (m * Real.log z)).add hw_deriv).sub hlog2
  refine (htot.congr_of_eventuallyEq
    (Eventually.of_forall fun l₃ ↦ (waveRadialS₃_def m l₃ z).symm)).congr_deriv ?_
  field_simp [hw_pos.ne', hmw_pos.ne']
  ring

/-! ### 2. Unified Separated Action, Eikonal, and Parameter-Derivative Equations -/

/-- Coordinate projection `x ↦ x i` as a continuous linear functional on `Fin 4 → ℝ`. -/
def waveCoordProj (i : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i

@[simp] theorem waveCoordProj_apply (i : Fin 4) (x : Fin 4 → ℝ) :
    waveCoordProj i x = x i := by
  rw [waveCoordProj]
  rfl

/-- Unified separated test-particle action on `Fin 4 → ℝ` with radial sign `σ ∈ {1, -1}`:
`S_σ(x) = (λ₃ x⁰ - λ₂² G(x⁰)) / (2 λ₁) + λ₁ x¹ + λ₂ x² + σ S₃(m, λ₃, x³) + F₀`. -/
def waveSeparatedActionBranch (σ : ℝ) (G : ℝ → ℝ) (m lam₁ lam₂ lam₃ F₀ : ℝ)
    (x : Fin 4 → ℝ) : ℝ :=
  (lam₃ * x 0 - lam₂ ^ 2 * G (x 0)) / (2 * lam₁) +
    lam₁ * x 1 + lam₂ * x 2 + σ * waveRadialS₃ m lam₃ (x 3) + F₀

theorem waveSeparatedActionBranch_def (σ : ℝ) (G : ℝ → ℝ) (m lam₁ lam₂ lam₃ F₀ : ℝ)
    (x : Fin 4 → ℝ) :
    waveSeparatedActionBranch σ G m lam₁ lam₂ lam₃ F₀ x =
      (lam₃ * x 0 - lam₂ ^ 2 * G (x 0)) / (2 * lam₁) +
        lam₁ * x 1 + lam₂ * x 2 + σ * waveRadialS₃ m lam₃ (x 3) + F₀ := by
  rw [waveSeparatedActionBranch]

/-- Positive-branch separated test-particle action (`σ = 1`) matching Subsections 2.1 and 3.1. -/
def waveSeparatedAction (G : ℝ → ℝ) (m lam₁ lam₂ lam₃ F₀ : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  waveSeparatedActionBranch 1 G m lam₁ lam₂ lam₃ F₀ x

theorem waveSeparatedAction_def (G : ℝ → ℝ) (m lam₁ lam₂ lam₃ F₀ : ℝ) (x : Fin 4 → ℝ) :
    waveSeparatedAction G m lam₁ lam₂ lam₃ F₀ x =
      (lam₃ * x 0 - lam₂ ^ 2 * G (x 0)) / (2 * lam₁) +
        lam₁ * x 1 + lam₂ * x 2 + waveRadialS₃ m lam₃ (x 3) + F₀ := by
  simp [waveSeparatedAction, waveSeparatedActionBranch]

/-- Unified separated eikonal function
`Ψ(x) = -(λ₃² x⁰ + λ₂² G(x⁰)) / (2 λ₁) + λ₁ x¹ + λ₂ x² + λ₃ x³ + F₀`. -/
def waveSeparatedEikonal (G : ℝ → ℝ) (lam₁ lam₂ lam₃ F₀ : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  -(lam₃ ^ 2 * x 0 + lam₂ ^ 2 * G (x 0)) / (2 * lam₁) +
    lam₁ * x 1 + lam₂ * x 2 + lam₃ * x 3 + F₀

theorem waveSeparatedEikonal_def (G : ℝ → ℝ) (lam₁ lam₂ lam₃ F₀ : ℝ) (x : Fin 4 → ℝ) :
    waveSeparatedEikonal G lam₁ lam₂ lam₃ F₀ x =
      -(lam₃ ^ 2 * x 0 + lam₂ ^ 2 * G (x 0)) / (2 * lam₁) +
        lam₁ * x 1 + lam₂ * x 2 + lam₃ * x 3 + F₀ := by
  rw [waveSeparatedEikonal]

/-- Spatial Fréchet derivative of `waveSeparatedActionBranch`. -/
theorem hasFDerivAt_waveSeparatedActionBranch {σ : ℝ} {G f : ℝ → ℝ}
    {m lam₁ lam₂ lam₃ F₀ : ℝ} {x : Fin 4 → ℝ}
    (hm : 0 < m) (hG : HasDerivAt G (1 / f (x 0)) (x 0))
    (hx3 : 0 < x 3) (hD : 0 < m ^ 2 - lam₃ * (x 3) ^ 2) :
    HasFDerivAt (waveSeparatedActionBranch σ G m lam₁ lam₂ lam₃ F₀)
      (((lam₃ - lam₂ ^ 2 / f (x 0)) / (2 * lam₁)) • waveCoordProj 0 +
        lam₁ • waveCoordProj 1 + lam₂ • waveCoordProj 2 +
        (σ * (Real.sqrt (m ^ 2 - lam₃ * (x 3) ^ 2) / x 3)) • waveCoordProj 3) x := by
  have hS₀ : HasDerivAt (fun t : ℝ ↦ (lam₃ * t - lam₂ ^ 2 * G t) / (2 * lam₁))
      ((lam₃ - lam₂ ^ 2 / f (x 0)) / (2 * lam₁)) (x 0) := by
    have h1 := ((hasDerivAt_id (x 0)).const_mul lam₃).sub (hG.const_mul (lam₂ ^ 2))
    refine (h1.div_const (2 * lam₁)).congr_deriv ?_
    ring
  have d0 := hS₀.comp_hasFDerivAt x (waveCoordProj 0).hasFDerivAt
  have d1 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ lam₁ * y 1) (lam₁ • waveCoordProj 1) x := by
    simpa using (waveCoordProj 1).hasFDerivAt.const_mul lam₁
  have d2 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ lam₂ * y 2) (lam₂ • waveCoordProj 2) x := by
    simpa using (waveCoordProj 2).hasFDerivAt.const_mul lam₂
  have d3 := ((hasDerivAt_waveRadialS₃_z hm hx3 hD).const_mul σ).comp_hasFDerivAt x
    (waveCoordProj 3).hasFDerivAt
  have htot := (((d0.add d1).add d2).add d3).add_const F₀
  exact htot.congr_of_eventuallyEq (Eventually.of_forall fun y ↦
    (waveSeparatedActionBranch_def σ G m lam₁ lam₂ lam₃ F₀ y).symm)

/-- Both radial branches (`σ² = 1`) of `waveSeparatedActionBranch` solve the Hamilton–Jacobi
equation `g.eikonalNorm S x = m²` on `waveMetric U f`. -/
theorem eikonalNorm_waveSeparatedActionBranch {U : Opens (Fin 4 → ℝ)} {f G : ℝ → ℝ}
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 0))
    (hf_pos : ∀ x ∈ U, 0 < f (x 0)) (hx3 : ∀ x ∈ U, x 3 ≠ 0)
    {σ m lam₁ lam₂ lam₃ F₀ : ℝ} (hσ : σ ^ 2 = 1) (hm : 0 < m) (hlam₁ : lam₁ ≠ 0)
    (x : U) (hG : HasDerivAt G (1 / f ((x : Fin 4 → ℝ) 0)) ((x : Fin 4 → ℝ) 0))
    (hx3_pos : 0 < (x : Fin 4 → ℝ) 3)
    (hD : 0 < m ^ 2 - lam₃ * ((x : Fin 4 → ℝ) 3) ^ 2) :
    (waveMetric U f hf hf_pos hx3).eikonalNorm
      (fun y : U ↦ waveSeparatedActionBranch σ G m lam₁ lam₂ lam₃ F₀ (y : Fin 4 → ℝ)) x =
      m ^ 2 := by
  have hS₀ : HasDerivAt (fun t : ℝ ↦ (lam₃ * t - lam₂ ^ 2 * G t) / (2 * lam₁))
      ((lam₃ - lam₂ ^ 2 / f ((x : Fin 4 → ℝ) 0)) / (2 * lam₁)) ((x : Fin 4 → ℝ) 0) := by
    have h1 := ((hasDerivAt_id ((x : Fin 4 → ℝ) 0)).const_mul lam₃).sub
      (hG.const_mul (lam₂ ^ 2))
    refine (h1.div_const (2 * lam₁)).congr_deriv ?_
    ring
  have hS₃ := (hasDerivAt_waveRadialS₃_z hm hx3_pos hD).const_mul σ
  have heik := eikonalNorm_waveMetric_separated_hj hf hf_pos hx3
    (fun t ↦ (lam₃ * t - lam₂ ^ 2 * G t) / (2 * lam₁))
    (fun z ↦ σ * waveRadialS₃ m lam₃ z)
    lam₁ lam₂ lam₃ F₀ m hlam₁ x hS₀.differentiableAt hS₃.differentiableAt hS₀.deriv ?_
  · simpa [waveSeparatedActionBranch_def] using heik
  · rw [hS₃.deriv, mul_pow, hσ, one_mul, div_pow, Real.sq_sqrt hD.le]
    field_simp [hx3_pos.ne']

/-- The positive-branch separated action `waveSeparatedAction` solves `g.eikonalNorm S x = m²`. -/
theorem eikonalNorm_waveSeparatedAction {U : Opens (Fin 4 → ℝ)} {f G : ℝ → ℝ}
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 0))
    (hf_pos : ∀ x ∈ U, 0 < f (x 0)) (hx3 : ∀ x ∈ U, x 3 ≠ 0)
    {m lam₁ lam₂ lam₃ F₀ : ℝ} (hm : 0 < m) (hlam₁ : lam₁ ≠ 0)
    (x : U) (hG : HasDerivAt G (1 / f ((x : Fin 4 → ℝ) 0)) ((x : Fin 4 → ℝ) 0))
    (hx3_pos : 0 < (x : Fin 4 → ℝ) 3)
    (hD : 0 < m ^ 2 - lam₃ * ((x : Fin 4 → ℝ) 3) ^ 2) :
    (waveMetric U f hf hf_pos hx3).eikonalNorm
      (fun y : U ↦ waveSeparatedAction G m lam₁ lam₂ lam₃ F₀ (y : Fin 4 → ℝ)) x = m ^ 2 :=
  eikonalNorm_waveSeparatedActionBranch hf hf_pos hx3 (by norm_num) hm hlam₁ x hG hx3_pos hD

/-- Rescaling `waveSeparatedActionBranch` by `1 / m` gives unit eikonal norm `1` (proper time). -/
theorem eikonalNorm_waveSeparatedActionBranch_div_m {U : Opens (Fin 4 → ℝ)} {f G : ℝ → ℝ}
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 0))
    (hf_pos : ∀ x ∈ U, 0 < f (x 0)) (hx3 : ∀ x ∈ U, x 3 ≠ 0)
    {σ m lam₁ lam₂ lam₃ F₀ : ℝ} (hσ : σ ^ 2 = 1) (hm : 0 < m) (hlam₁ : lam₁ ≠ 0)
    (x : U) (hG : HasDerivAt G (1 / f ((x : Fin 4 → ℝ) 0)) ((x : Fin 4 → ℝ) 0))
    (hx3_pos : 0 < (x : Fin 4 → ℝ) 3)
    (hD : 0 < m ^ 2 - lam₃ * ((x : Fin 4 → ℝ) 3) ^ 2) :
    (waveMetric U f hf hf_pos hx3).eikonalNorm
      (fun y : U ↦ waveSeparatedActionBranch σ G m lam₁ lam₂ lam₃ F₀ (y : Fin 4 → ℝ) / m) x =
      1 := by
  let S := waveSeparatedActionBranch σ G m lam₁ lam₂ lam₃ F₀
  have hfd : fderiv ℝ (fun y : Fin 4 → ℝ ↦ S y / m) (x : Fin 4 → ℝ) =
      (1 / m) • fderiv ℝ S (x : Fin 4 → ℝ) := by
    have hS := hasFDerivAt_waveSeparatedActionBranch (σ := σ) (lam₁ := lam₁) (lam₂ := lam₂)
      (F₀ := F₀) hm hG hx3_pos hD
    have hSm : HasFDerivAt (fun y : Fin 4 → ℝ ↦ (1 / m) * S y)
        ((1 / m) • fderiv ℝ S (x : Fin 4 → ℝ)) (x : Fin 4 → ℝ) :=
      hS.differentiableAt.hasFDerivAt.const_mul (1 / m)
    refine (hSm.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).fderiv
    ring
  have heik := eikonalNorm_waveSeparatedActionBranch (lam₂ := lam₂) (F₀ := F₀) hf hf_pos hx3
    hσ hm hlam₁ x hG hx3_pos hD
  rw [eikonalNorm_waveMetric_eq] at heik
  rw [eikonalNorm_waveMetric_eq (S := fun z ↦ S z / m)]
  change _ = m ^ 2 at heik
  rw [hfd]
  simp only [smul_apply, smul_eq_mul]
  have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm.ne'
  calc
    ((x : Fin 4 → ℝ) 3) ^ 2 *
        (2 * (1 / m * (fderiv ℝ S ↑x) ![1, 0, 0, 0]) *
            (1 / m * (fderiv ℝ S ↑x) ![0, 1, 0, 0]) +
          (1 / m * (fderiv ℝ S ↑x) ![0, 0, 1, 0]) ^ 2 / f ((x : Fin 4 → ℝ) 0) +
          (1 / m * (fderiv ℝ S ↑x) ![0, 0, 0, 1]) ^ 2)
      = (1 / m ^ 2) * (((x : Fin 4 → ℝ) 3) ^ 2 *
          (2 * (fderiv ℝ S ↑x) ![1, 0, 0, 0] * (fderiv ℝ S ↑x) ![0, 1, 0, 0] +
            ((fderiv ℝ S ↑x) ![0, 0, 1, 0]) ^ 2 / f ((x : Fin 4 → ℝ) 0) +
            ((fderiv ℝ S ↑x) ![0, 0, 0, 1]) ^ 2)) := by ring
    _ = (1 / m ^ 2) * m ^ 2 := by rw [heik]
    _ = 1 := one_div_mul_cancel hm2

/-- Smoothness (`C²`) of `y ↦ waveSeparatedActionBranch σ G m lam₁ lam₂ lam₃ F₀ y / m` on an open
region where `G` is `C²`, `y 3 > 0`, and `m² - lam₃ (y 3)² > 0`. -/
theorem contDiffOn_waveSeparatedActionBranch_div_m {I₀ : Set ℝ} (hI₀ : IsOpen I₀)
    {G : ℝ → ℝ} (hG : ContDiffOn ℝ 2 G I₀)
    (σ m lam₁ lam₂ lam₃ F₀ : ℝ) (hm : 0 < m) :
    ContDiffOn ℝ 2
      (fun y : Fin 4 → ℝ ↦ waveSeparatedActionBranch σ G m lam₁ lam₂ lam₃ F₀ y / m)
      {y : Fin 4 → ℝ | y 0 ∈ I₀ ∧ 0 < y 3 ∧ 0 < m ^ 2 - lam₃ * (y 3) ^ 2} := by
  intro y hy
  rcases hy with ⟨hy0, hy3, hyD⟩
  have hGy : ContDiffAt ℝ 2 G (y 0) := hG.contDiffAt (hI₀.mem_nhds hy0)
  have hG4 : ContDiffAt ℝ 2 (fun z : Fin 4 → ℝ ↦ G (z 0)) y :=
    hGy.comp y (waveCoordProj 0).contDiff.contDiffAt
  have hS3 : ContDiffAt ℝ 2 (fun z : Fin 4 → ℝ ↦ waveRadialS₃ m lam₃ (z 3)) y :=
    ((contDiffAt_waveRadialS₃_z hm hy3 hyD).of_le (by simp)).comp y
      (waveCoordProj 3).contDiff.contDiffAt
  have hlin0 : ContDiffAt ℝ 2 (fun z : Fin 4 → ℝ ↦ z 0) y := (waveCoordProj 0).contDiff.contDiffAt
  have hlin1 : ContDiffAt ℝ 2 (fun z : Fin 4 → ℝ ↦ z 1) y := (waveCoordProj 1).contDiff.contDiffAt
  have hlin2 : ContDiffAt ℝ 2 (fun z : Fin 4 → ℝ ↦ z 2) y := (waveCoordProj 2).contDiff.contDiffAt
  have hS : ContDiffAt ℝ 2 (waveSeparatedActionBranch σ G m lam₁ lam₂ lam₃ F₀) y := by
    unfold waveSeparatedActionBranch
    exact ((((((contDiffAt_const.mul hlin0).sub (contDiffAt_const.mul hG4)).mul
      contDiffAt_const).add (contDiffAt_const.mul hlin1)).add
      (contDiffAt_const.mul hlin2)).add (contDiffAt_const.mul hS3)).add contDiffAt_const
  exact (hS.mul contDiffAt_const).contDiffWithinAt

/-- The unified separated eikonal function `waveSeparatedEikonal` solves `g.eikonalNorm Ψ x = 0`. -/
theorem eikonalNorm_waveSeparatedEikonal {U : Opens (Fin 4 → ℝ)} {f G : ℝ → ℝ}
    (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f (x 0))
    (hf_pos : ∀ x ∈ U, 0 < f (x 0)) (hx3 : ∀ x ∈ U, x 3 ≠ 0)
    {lam₁ lam₂ lam₃ F₀ : ℝ} (hlam₁ : lam₁ ≠ 0)
    (x : U) (hG : HasDerivAt G (1 / f ((x : Fin 4 → ℝ) 0)) ((x : Fin 4 → ℝ) 0)) :
    (waveMetric U f hf hf_pos hx3).eikonalNorm
      (fun y : U ↦ waveSeparatedEikonal G lam₁ lam₂ lam₃ F₀ (y : Fin 4 → ℝ)) x = 0 := by
  have hΨ₀ : HasDerivAt (fun t : ℝ ↦ -(lam₃ ^ 2 * t + lam₂ ^ 2 * G t) / (2 * lam₁))
      (-(lam₃ ^ 2 + lam₂ ^ 2 / f ((x : Fin 4 → ℝ) 0)) / (2 * lam₁)) ((x : Fin 4 → ℝ) 0) := by
    have h1 := (((hasDerivAt_id ((x : Fin 4 → ℝ) 0)).const_mul (lam₃ ^ 2)).add
      (hG.const_mul (lam₂ ^ 2))).neg
    refine (h1.div_const (2 * lam₁)).congr_deriv ?_
    ring
  have heik := eikonalNorm_waveMetric_separated_eikonal hf hf_pos hx3
    (fun t ↦ -(lam₃ ^ 2 * t + lam₂ ^ 2 * G t) / (2 * lam₁))
    lam₁ lam₂ lam₃ F₀ hlam₁ x hΨ₀.differentiableAt hΨ₀.deriv
  simpa [waveSeparatedEikonal_def] using heik

/-- Derivative of `S` with respect to `λ₁` (`∂S/∂λ₁`). -/
theorem hasDerivAt_waveSeparatedAction_lam₁ {G : ℝ → ℝ} {m lam₁ lam₂ lam₃ c₁ : ℝ}
    {F : ℝ → ℝ} (hlam₁ : lam₁ ≠ 0) (hF : HasDerivAt F c₁ lam₁) (x : Fin 4 → ℝ) :
    HasDerivAt (fun l₁ ↦ waveSeparatedAction G m l₁ lam₂ lam₃ (F l₁) x)
      (-(lam₃ * x 0 - lam₂ ^ 2 * G (x 0)) / (2 * lam₁ ^ 2) + x 1 + c₁) lam₁ := by
  set A := lam₃ * x 0 - lam₂ ^ 2 * G (x 0)
  have h1 : HasDerivAt (fun l₁ : ℝ ↦ (A / 2) * l₁⁻¹) (-(A / (2 * lam₁ ^ 2))) lam₁ := by
    refine ((hasDerivAt_inv hlam₁).const_mul (A / 2)).congr_deriv ?_
    field_simp [hlam₁]
  have h1' : HasDerivAt (fun l₁ : ℝ ↦ A / (2 * l₁)) (-(A / (2 * lam₁ ^ 2))) lam₁ :=
    h1.congr_of_eventuallyEq (Eventually.of_forall fun l₁ ↦ by ring)
  have h2 : HasDerivAt (fun l₁ : ℝ ↦ l₁ * x 1) (x 1) lam₁ := by
    simpa using (hasDerivAt_id lam₁).mul_const (x 1)
  have h3 := (((h1'.add h2).add_const (lam₂ * x 2)).add_const (waveRadialS₃ m lam₃ (x 3))).add hF
  refine (h3.congr_of_eventuallyEq (Eventually.of_forall fun l₁ ↦ ?_)).congr_deriv ?_
  · simp only [Pi.add_apply, A, waveSeparatedAction_def]
  · ring

/-- Derivative of `S` with respect to `λ₂` (`∂S/∂λ₂`). -/
theorem hasDerivAt_waveSeparatedAction_lam₂ {G : ℝ → ℝ} {m lam₁ lam₂ lam₃ c₂ : ℝ}
    {F : ℝ → ℝ} (hlam₁ : lam₁ ≠ 0) (hF : HasDerivAt F c₂ lam₂) (x : Fin 4 → ℝ) :
    HasDerivAt (fun l₂ ↦ waveSeparatedAction G m lam₁ l₂ lam₃ (F l₂) x)
      (-(lam₂ * G (x 0)) / lam₁ + x 2 + c₂) lam₂ := by
  have hsq : HasDerivAt (fun l₂ : ℝ ↦ (lam₃ * x 0 - l₂ ^ 2 * G (x 0)) / (2 * lam₁))
      (-(lam₂ * G (x 0)) / lam₁) lam₂ := by
    have hp := ((hasDerivAt_pow 2 lam₂).mul_const (G (x 0))).const_sub (lam₃ * x 0)
    refine (hp.div_const (2 * lam₁)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp [hlam₁]
  have hlin : HasDerivAt (fun l₂ : ℝ ↦ l₂ * x 2) (x 2) lam₂ := by
    simpa using (hasDerivAt_id lam₂).mul_const (x 2)
  have hsum := (((hsq.add_const (lam₁ * x 1)).add hlin).add_const
    (waveRadialS₃ m lam₃ (x 3))).add hF
  refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun l₂ ↦ ?_)
  simp only [Pi.add_apply, waveSeparatedAction_def]

/-- Derivative of `S` with respect to `λ₃` (`∂S/∂λ₃`). -/
theorem hasDerivAt_waveSeparatedAction_lam₃ {G : ℝ → ℝ} {m lam₁ lam₂ lam₃ c₃ : ℝ}
    {F : ℝ → ℝ} (hm : 0 < m) (x : Fin 4 → ℝ) (hD : 0 < m ^ 2 - lam₃ * (x 3) ^ 2)
    (hF : HasDerivAt F c₃ lam₃) :
    HasDerivAt (fun l₃ ↦ waveSeparatedAction G m lam₁ lam₂ l₃ (F l₃) x)
      (x 0 / (2 * lam₁) - (x 3) ^ 2 / (2 * (m + Real.sqrt (m ^ 2 - lam₃ * (x 3) ^ 2))) + c₃)
      lam₃ := by
  have h0 : HasDerivAt (fun l₃ : ℝ ↦ (l₃ * x 0 - lam₂ ^ 2 * G (x 0)) / (2 * lam₁))
      (x 0 / (2 * lam₁)) lam₃ := by
    have hp := ((hasDerivAt_id lam₃).mul_const (x 0)).sub_const (lam₂ ^ 2 * G (x 0))
    refine (hp.div_const (2 * lam₁)).congr_deriv ?_
    ring
  have h3 := hasDerivAt_waveRadialS₃_lam₃ hm hD
  have hsum := (((h0.add_const (lam₁ * x 1)).add_const (lam₂ * x 2)).add h3).add hF
  refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun l₃ ↦ ?_)).congr_deriv ?_
  · simp only [Pi.add_apply, waveSeparatedAction_def]
  · ring

end Papers.arxiv_2012_08470

end
