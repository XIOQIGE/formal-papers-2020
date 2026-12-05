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

public import Papers.arxiv_2012_08470.WaveTrajectory

/-!
# Synchronous Coordinate System Associated with Freely Falling Test Particles

This module constructs and verifies the explicit synchronous coordinate transformation
`y = (τ, λ₁, λ₂, λ₃) ↦ x = waveSyncCoord G c₁ c₂ c₃ y` associated with unit-mass (`m = 1`)
test particles on `waveMetric U f` in `arXiv:2012.08470` (Subsection 2.1 line 332 and
Conclusion line 541).

On the open synchronous domain `waveSyncDomain I₀ G c₁ c₂ c₃`:
1. `x = waveSyncCoord G c₁ c₂ c₃ y` solves the four defining implicit Hamilton–Jacobi equations
   `S(x, λ) = τ` and `∂S/∂λ₁ = ∂S/∂λ₂ = ∂S/∂λ₃ = 0`.
2. Along each fixed `(λ₁, λ₂, λ₃)`, the coordinate curve `τ ↦ waveSyncCoord G c₁ c₂ c₃ (τ, λ)`
   moves at unit proper-time speed (`g̃₀₀ = 1`) and is metric-orthogonal to all three spatial
   coordinate directions (`g̃₀₁ = g̃₀₂ = g̃₀₃ = 0`), establishing synchronous form `ds² = dτ² + …`
   in which the freely falling observer is at rest.
3. Whenever `0 < x⁰(y)` and `G(x⁰(y)) ≠ 0` (which holds everywhere on the chart domain for both
   Model B1 and Model B2 with `α ≠ 1`), the Jacobian `fderiv ℝ (waveSyncCoord G c₁ c₂ c₃) y` is
   injective (hence a linear isomorphism on `Fin 4 → ℝ`).

## Main declarations

- `Papers.arxiv_2012_08470.waveSyncSigma`, `waveSyncCoord`, `waveSyncDomain`,
  `isOpen_waveSyncDomain`, `contDiffOn_waveSyncCoord`: synchronous coordinate map and smoothness.
- `Papers.arxiv_2012_08470.waveSyncCoord_defining_eqs`: verification of `S(x, λ) = τ` and
  `∂S/∂λ_a = 0` (`a = 1, 2, 3`).
- `Papers.arxiv_2012_08470.waveSyncCoord_pullback_apply`, `waveSyncCoord_pullback_metric`:
  synchronous metric components `g̃₀₀ = 1` and `g̃₀_a = 0` (`a ≠ 0`).
- `Papers.arxiv_2012_08470.fderiv_waveSyncCoord_injective`: nonvanishing Jacobian / local
  invertibility of synchronous coordinates.

## Source correspondence

- `main.tex` (`arXiv:2012.08470`): Subsection 2.1 (lines 261–302,
  328–333, Equations (19)–(22)), Subsection 3.1 (lines 473–510, Equations (33)–(36)), and Section 4
  (lines 541–542).

## Formalization notes

None (instantiated with the repaired action and proper-time formulas in `B1HamiltonJacobi` and
`B2HamiltonJacobi`).
-/

public section

open Bundle CovariantDerivative Filter Function Manifold Module PseudoRiemannian Set
  TauCeti.Manifold TopologicalSpace VectorField
open scoped BigOperators ContDiff Manifold Matrix Topology

noncomputable section

namespace Papers.arxiv_2012_08470

/-- Shifted proper-time parameter `σ(y) = τ - 1 + (1/2) log λ₃ + λ₃ c₃` for unit-mass (`m = 1`)
synchronous coordinates `y = (τ, λ₁, λ₂, λ₃)`. -/
def waveSyncSigma (c₃ : ℝ) (y : Fin 4 → ℝ) : ℝ :=
  y 0 - 1 + (1 / 2 : ℝ) * Real.log (y 3) + y 3 * c₃

theorem waveSyncSigma_def (c₃ : ℝ) (y : Fin 4 → ℝ) :
    waveSyncSigma c₃ y = y 0 - 1 + (1 / 2 : ℝ) * Real.log (y 3) + y 3 * c₃ := by
  rw [waveSyncSigma]

/-- Explicit closed-form synchronous coordinate transformation
`y = (τ, λ₁, λ₂, λ₃) ↦ x = waveSyncCoord G c₁ c₂ c₃ y` for unit mass `m = 1`. -/
def waveSyncCoord (G : ℝ → ℝ) (c₁ c₂ c₃ : ℝ) (y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  waveGeodesicPosCoord G 1 (y 1) (y 2) (y 3) c₁ c₂ c₃ (waveSyncSigma c₃ y)

theorem waveSyncCoord_def (G : ℝ → ℝ) (c₁ c₂ c₃ : ℝ) (y : Fin 4 → ℝ) :
    waveSyncCoord G c₁ c₂ c₃ y =
      waveGeodesicPosCoord G 1 (y 1) (y 2) (y 3) c₁ c₂ c₃ (waveSyncSigma c₃ y) := by
  rw [waveSyncCoord]

/-- Open domain of synchronous coordinates `y = (τ, λ₁, λ₂, λ₃)`:
`λ₁ > 0`, `λ₃ > 0`, `σ(y) < 0`, and `x⁰(y) ∈ I₀`. -/
def waveSyncDomain (I₀ : Set ℝ) (G : ℝ → ℝ) (c₁ c₂ c₃ : ℝ) : Set (Fin 4 → ℝ) :=
  {y : Fin 4 → ℝ |
    0 < y 1 ∧ 0 < y 3 ∧ waveSyncSigma c₃ y < 0 ∧ waveSyncCoord G c₁ c₂ c₃ y 0 ∈ I₀}

theorem waveSyncDomain_def (I₀ : Set ℝ) (G : ℝ → ℝ) (c₁ c₂ c₃ : ℝ) :
    waveSyncDomain I₀ G c₁ c₂ c₃ =
      {y : Fin 4 → ℝ |
        0 < y 1 ∧ 0 < y 3 ∧ waveSyncSigma c₃ y < 0 ∧ waveSyncCoord G c₁ c₂ c₃ y 0 ∈ I₀} := by
  rw [waveSyncDomain]

@[simp] theorem mem_waveSyncDomain {I₀ : Set ℝ} {G : ℝ → ℝ} {c₁ c₂ c₃ : ℝ} {y : Fin 4 → ℝ} :
    y ∈ waveSyncDomain I₀ G c₁ c₂ c₃ ↔
      0 < y 1 ∧ 0 < y 3 ∧ waveSyncSigma c₃ y < 0 ∧ waveSyncCoord G c₁ c₂ c₃ y 0 ∈ I₀ := by
  rw [waveSyncDomain_def]; rfl

theorem isOpen_waveSyncDomain {I₀ : Set ℝ} (hI₀ : IsOpen I₀) (G : ℝ → ℝ) (c₁ c₂ c₃ : ℝ) :
    IsOpen (waveSyncDomain I₀ G c₁ c₂ c₃) := by
  let Spos : Set (Fin 4 → ℝ) := {y | 0 < y 1 ∧ 0 < y 3}
  have hSpos : IsOpen Spos :=
    (isOpen_lt continuous_const (continuous_apply 1)).inter
      (isOpen_lt continuous_const (continuous_apply 3))
  have hσ_at : ∀ {y : Fin 4 → ℝ}, y ∈ Spos → ContinuousAt (waveSyncSigma c₃) y := by
    intro y hy
    have h0 : ContinuousAt (fun z : Fin 4 → ℝ ↦ z 0 - 1) y :=
      (continuous_apply 0).continuousAt.sub continuousAt_const
    have h1 : ContinuousAt (fun z : Fin 4 → ℝ ↦ (1 / 2 : ℝ) * Real.log (z 3)) y :=
      continuousAt_const.mul ((continuous_apply 3).continuousAt.log hy.2.ne')
    have h2 : ContinuousAt (fun z : Fin 4 → ℝ ↦ z 3 * c₃) y :=
      (continuous_apply 3).continuousAt.mul continuousAt_const
    have hsum := (h0.add h1).add h2
    exact hsum.congr (Eventually.of_forall fun z ↦ (waveSyncSigma_def c₃ z).symm)
  have hx0_at : ∀ {y : Fin 4 → ℝ}, y ∈ Spos →
      ContinuousAt (fun z ↦ waveSyncCoord G c₁ c₂ c₃ z 0) y := by
    intro y hy
    have h1 : ContinuousAt (fun z : Fin 4 → ℝ ↦ z 1 * 1 / z 3) y :=
      ((continuous_apply 1).continuousAt.mul continuousAt_const).div
        (continuous_apply 3).continuousAt hy.2.ne'
    have h2 : ContinuousAt (fun z : Fin 4 → ℝ ↦ 1 + Real.tanh (waveSyncSigma c₃ z)) y :=
      continuousAt_const.add (contDiff_waveTanh.continuous.continuousAt.comp (hσ_at hy))
    have h3 : ContinuousAt (fun z : Fin 4 → ℝ ↦ 2 * z 1 * c₃) y :=
      (continuousAt_const.mul (continuous_apply 1).continuousAt).mul continuousAt_const
    refine ((h1.mul h2).sub h3).congr (Eventually.of_forall fun z ↦ ?_)
    simp [waveSyncCoord_def]
  rw [isOpen_iff_mem_nhds]
  intro y hy
  rcases hy with ⟨hy1, hy3, hσlt, hx0I₀⟩
  have hnhds : Spos ∈ 𝓝 y := hSpos.mem_nhds ⟨hy1, hy3⟩
  filter_upwards [hnhds, (hσ_at ⟨hy1, hy3⟩).eventually (isOpen_Iio.mem_nhds hσlt),
    (hx0_at ⟨hy1, hy3⟩).eventually (hI₀.mem_nhds hx0I₀)] with z hz13 hzσ hzx0
  exact ⟨hz13.1, hz13.2, hzσ, hzx0⟩

theorem contDiffOn_waveSyncCoord {I₀ : Set ℝ} (hI₀ : IsOpen I₀) {G : ℝ → ℝ}
    (hG : ContDiffOn ℝ ∞ G I₀) (c₁ c₂ c₃ : ℝ) :
    ContDiffOn ℝ ∞ (waveSyncCoord G c₁ c₂ c₃) (waveSyncDomain I₀ G c₁ c₂ c₃) := by
  intro y hy
  rcases hy with ⟨hy1, hy3, _, hx0I₀⟩
  have hproj : ∀ i : Fin 4, ContDiffAt ℝ ∞ (fun z : Fin 4 → ℝ ↦ z i) y :=
    fun i ↦ (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) i).contDiffAt
  have hσ : ContDiffAt ℝ ∞ (waveSyncSigma c₃) y := by
    unfold waveSyncSigma
    exact (((hproj 0).sub contDiffAt_const).add
      (contDiffAt_const.mul ((Real.contDiffAt_log.mpr hy3.ne').comp y (hproj 3)))).add
      ((hproj 3).mul contDiffAt_const)
  have hx0 : ContDiffAt ℝ ∞ (fun z ↦ waveSyncCoord G c₁ c₂ c₃ z 0) y := by
    have h1 : ContDiffAt ℝ ∞ (fun z : Fin 4 → ℝ ↦
        (z 1 * 1 / z 3) * (1 + Real.tanh (waveSyncSigma c₃ z)) - 2 * z 1 * c₃) y :=
      ((((hproj 1).mul contDiffAt_const).div (hproj 3) hy3.ne').mul
        (contDiffAt_const.add (contDiff_waveTanh.contDiffAt.comp y hσ))).sub
        ((contDiffAt_const.mul (hproj 1)).mul contDiffAt_const)
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by simp [waveSyncCoord_def])
  have hGx0 : ContDiffAt ℝ ∞ (fun z ↦ G (waveSyncCoord G c₁ c₂ c₃ z 0)) y :=
    (hG.contDiffAt (hI₀.mem_nhds hx0I₀)).comp y hx0
  have hx1 : ContDiffAt ℝ ∞ (fun z ↦ waveSyncCoord G c₁ c₂ c₃ z 1) y := by
    have h1 : ContDiffAt ℝ ∞ (fun z : Fin 4 → ℝ ↦
        (z 3 * waveSyncCoord G c₁ c₂ c₃ z 0 -
          z 2 ^ 2 * G (waveSyncCoord G c₁ c₂ c₃ z 0)) / (2 * z 1 ^ 2) - c₁) y :=
      ((((hproj 3).mul hx0).sub
        (((hproj 2).pow 2).mul hGx0)).div
        (contDiffAt_const.mul ((hproj 1).pow 2))
        (mul_ne_zero two_ne_zero (pow_ne_zero 2 hy1.ne'))).sub contDiffAt_const
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by simp [waveSyncCoord_def])
  have hx2 : ContDiffAt ℝ ∞ (fun z ↦ waveSyncCoord G c₁ c₂ c₃ z 2) y := by
    have h1 : ContDiffAt ℝ ∞ (fun z : Fin 4 → ℝ ↦
        z 2 * G (waveSyncCoord G c₁ c₂ c₃ z 0) / z 1 - c₂) y :=
      (((hproj 2).mul hGx0).div (hproj 1) hy1.ne').sub contDiffAt_const
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by simp [waveSyncCoord_def])
  have hx3 : ContDiffAt ℝ ∞ (fun z ↦ waveSyncCoord G c₁ c₂ c₃ z 3) y := by
    have hsqrt3 : ContDiffAt ℝ ∞ (fun z : Fin 4 → ℝ ↦ Real.sqrt (z 3)) y :=
      (hproj 3).sqrt hy3.ne'
    have hcosh : ContDiffAt ℝ ∞ (fun z : Fin 4 → ℝ ↦ Real.cosh (waveSyncSigma c₃ z)) y :=
      (Real.contDiff_cosh (n := ∞)).contDiffAt.comp y hσ
    have h1 : ContDiffAt ℝ ∞ (fun z : Fin 4 → ℝ ↦
        1 / (Real.sqrt (z 3) * Real.cosh (waveSyncSigma c₃ z))) y :=
      contDiffAt_const.div (hsqrt3.mul hcosh)
        (mul_ne_zero (Real.sqrt_pos.mpr hy3).ne' (Real.cosh_pos _).ne')
    exact h1.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by simp [waveSyncCoord_def])
  rw [contDiffWithinAt_pi]
  intro i
  fin_cases i
  · exact hx0.contDiffWithinAt
  · exact hx1.contDiffWithinAt
  · exact hx2.contDiffWithinAt
  · exact hx3.contDiffWithinAt

/-- **Defining Hamilton–Jacobi equations of `waveSyncCoord`**: on `waveSyncDomain`,
`x = waveSyncCoord G c₁ c₂ c₃ y` satisfies `S(x, λ) = τ` (`y 0`) together with all three
trajectory equations `∂S/∂λ₁ = 0`, `∂S/∂λ₂ = 0`, and `∂S/∂λ₃ = 0`. -/
theorem waveSyncCoord_defining_eqs {I₀ : Set ℝ} {G : ℝ → ℝ} {c₁ c₂ c₃ : ℝ}
    {y : Fin 4 → ℝ} (hy : y ∈ waveSyncDomain I₀ G c₁ c₂ c₃) :
    let x := waveSyncCoord G c₁ c₂ c₃ y
    0 < 1 - y 3 * (x 3) ^ 2 ∧
      waveSeparatedAction G 1 (y 1) (y 2) (y 3) (c₁ * y 1 + c₂ * y 2 + c₃ * y 3) x = y 0 ∧
      -(y 3 * x 0 - y 2 ^ 2 * G (x 0)) / (2 * y 1 ^ 2) + x 1 + c₁ = 0 ∧
      -(y 2 * G (x 0)) / y 1 + x 2 + c₂ = 0 ∧
      x 0 / (2 * y 1) - (x 3) ^ 2 / (2 * (1 + Real.sqrt (1 - y 3 * (x 3) ^ 2))) + c₃ = 0 := by
  intro x
  rcases hy with ⟨hy1, hy3, hσlt, _⟩
  set σ := waveSyncSigma c₃ y
  have hhj := waveGeodesicPosCoord_satisfies_hj_eqs G 1 (y 1) (y 2) (y 3) c₁ c₂ c₃ σ
    one_pos hy1.ne' hy3 hσlt
  dsimp only at hhj
  simp only [one_pow] at hhj
  rcases hhj with ⟨hD, he1, he2, he3⟩
  refine ⟨hD, ?_, he1, he2, he3⟩
  have hsq : 0 < Real.sqrt (y 3) := Real.sqrt_pos.mpr hy3
  have hsq2 : Real.sqrt (y 3) ^ 2 = y 3 := Real.sq_sqrt hy3.le
  have hcp : 0 < Real.cosh σ := Real.cosh_pos σ
  have htanh_neg : Real.tanh σ < 0 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_neg_of_neg_of_pos (by simpa using Real.sinh_lt_sinh.mpr hσlt) hcp
  have hsh : Real.sinh σ ^ 2 = Real.cosh σ ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq σ]
  have hD_eq : 1 - y 3 * (x 3) ^ 2 = (-Real.tanh σ) ^ 2 := by
    simp only [x, waveSyncCoord_def, waveGeodesicPosCoord_three, Real.tanh_eq_sinh_div_cosh]
    field_simp [hsq.ne', hcp.ne']
    rw [hsq2, hsh]
    ring
  have hsqrt : Real.sqrt (1 - y 3 * (x 3) ^ 2) = -Real.tanh σ := by
    rw [hD_eq, Real.sqrt_sq (by linarith)]
  have h1mt : 1 + -Real.tanh σ = Real.exp (-σ) / Real.cosh σ := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [hcp.ne']
    rw [Real.cosh_eq, Real.sinh_eq]
    ring
  have hS3 : waveRadialS₃ 1 (y 3) (x 3) = σ - Real.tanh σ - (1 / 2 : ℝ) * Real.log (y 3) := by
    rw [waveRadialS₃_def, one_pow, hsqrt, one_mul, one_mul, h1mt]
    simp only [x, waveSyncCoord_def, waveGeodesicPosCoord_three]
    rw [Real.log_div one_ne_zero (mul_pos hsq hcp).ne', Real.log_one,
      Real.log_mul hsq.ne' hcp.ne', Real.log_sqrt hy3.le,
      Real.log_div (Real.exp_pos (-σ)).ne' hcp.ne', Real.log_exp]
    ring
  rw [waveSeparatedAction_def, hS3]
  simp only [x, waveSyncCoord_def, waveGeodesicPosCoord_zero, waveGeodesicPosCoord_one,
    waveGeodesicPosCoord_two, σ, waveSyncSigma_def]
  field_simp [hy1.ne', hy3.ne']
  ring

/-- Key synchronous orthogonality identity: for every tangent vector `u : Fin 4 → ℝ` in
`(τ, λ₁, λ₂, λ₃)`-coordinates, `g(∂_τ Φ, DΦ_y(u)) = u 0`. -/
theorem waveSyncCoord_pullback_apply {I₀ : Set ℝ} (hI₀ : IsOpen I₀) {f G : ℝ → ℝ}
    (hf_pos : ∀ t ∈ I₀, 0 < f t)
    (hG_smooth : ContDiffOn ℝ ∞ G I₀)
    (hG_deriv : ∀ t ∈ I₀, HasDerivAt G (1 / f t) t)
    {c₁ c₂ c₃ : ℝ} {y : Fin 4 → ℝ} (hy : y ∈ waveSyncDomain I₀ G c₁ c₂ c₃)
    (u : Fin 4 → ℝ) :
    let Φ := waveSyncCoord G c₁ c₂ c₃
    waveBilin f (Φ y) (fderiv ℝ Φ y (Pi.single 0 1)) (fderiv ℝ Φ y u) = u 0 := by
  intro Φ
  set x := Φ y
  have hy_mem := hy
  rcases hy with ⟨hy1, hy3, hσlt, hx0I₀⟩
  have hdef := waveSyncCoord_defining_eqs hy_mem
  rcases hdef with ⟨hD, _, he1, he2, he3⟩
  have hx3_pos : 0 < x 3 := by
    simp only [x, Φ, waveSyncCoord_def, waveGeodesicPosCoord_three]
    exact div_pos one_pos (mul_pos (Real.sqrt_pos.mpr hy3) (Real.cosh_pos _))
  have hΦ_diff : DifferentiableAt ℝ Φ y :=
    ((contDiffOn_waveSyncCoord hI₀ hG_smooth c₁ c₂ c₃).contDiffAt
      ((isOpen_waveSyncDomain hI₀ G c₁ c₂ c₃).mem_nhds hy_mem)).differentiableAt (by simp)
  -- 1. Compute ∂_τ Φ = fderiv ℝ Φ y (Pi.single 0 1)
  have hslice_fderiv : HasDerivAt (fun t ↦ Φ (Function.update y 0 t))
      (fderiv ℝ Φ y (Pi.single 0 1)) (y 0) := by
    have hupd : HasFDerivAt (fun t : ℝ ↦ Function.update y 0 t)
        ((1 : ℝ →L[ℝ] ℝ).smulRight (Pi.single 0 1)) (y 0) := by
      have hlin : HasFDerivAt (fun t : ℝ ↦ y + (t - y 0) • Pi.single (M := fun _ : Fin 4 ↦ ℝ) 0 1)
          ((1 : ℝ →L[ℝ] ℝ).smulRight (Pi.single 0 1)) (y 0) := by
        have hsub : HasFDerivAt (fun t : ℝ ↦ t - y 0) (1 : ℝ →L[ℝ] ℝ) (y 0) :=
          (hasFDerivAt_id (y 0)).sub_const (y 0)
        simpa using (hsub.smul_const (Pi.single 0 1)).const_add y
      refine hlin.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
      funext i
      fin_cases i <;> simp [Function.update]
    have hΦ_at : HasFDerivAt Φ (fderiv ℝ Φ y) (Function.update y 0 (y 0)) := by
      rw [Function.update_eq_self]
      exact hΦ_diff.hasFDerivAt
    refine ((hΦ_at.comp (y 0) hupd).hasDerivAt.congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    simp
  set σ := waveSyncSigma c₃ y
  have hslice_geo : HasDerivAt (fun t ↦ Φ (Function.update y 0 t))
      ![(x 3) ^ 2 * y 1,
        (x 3) ^ 2 * ((y 3 - y 2 ^ 2 / f (x 0)) / (2 * y 1)),
        (x 3) ^ 2 * y 2 / f (x 0),
        -Real.sinh σ / (Real.sqrt (y 3) * Real.cosh σ ^ 2)] (y 0) := by
    let sh : ℝ → ℝ := fun t ↦ t - 1 + (1 / 2 : ℝ) * Real.log (y 3) + y 3 * c₃
    have hsh_d : HasDerivAt sh 1 (y 0) :=
      (((hasDerivAt_id (y 0)).sub_const 1).add_const
        ((1 / 2 : ℝ) * Real.log (y 3))).add_const (y 3 * c₃)
    have hsh_eq : sh (y 0) = σ := (waveSyncSigma_def c₃ y).symm
    have hgeo := hasDerivAt_waveGeodesicPosCoord (G := G) (f := f)
      1 (y 1) (y 2) (y 3) c₁ c₂ c₃ (sh (y 0))
      one_pos hy1.ne' hy3
      (by rw [hsh_eq, ← waveSyncCoord_def]; exact hG_deriv _ hx0I₀)
    dsimp only at hgeo
    have hcomp := hgeo.scomp (y 0) hsh_d
    refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
    · simp [Φ, waveSyncCoord_def, waveSyncSigma_def, sh, Function.update]
    · rw [one_smul, hsh_eq]
      funext i
      fin_cases i <;> simp [x, Φ, waveSyncCoord_def, σ]
  have hdτ : fderiv ℝ Φ y (Pi.single 0 1) =
      ![(x 3) ^ 2 * y 1,
        (x 3) ^ 2 * ((y 3 - y 2 ^ 2 / f (x 0)) / (2 * y 1)),
        (x 3) ^ 2 * y 2 / f (x 0),
        x 3 * Real.sqrt (1 - y 3 * (x 3) ^ 2)] := by
    rw [hslice_fderiv.unique hslice_geo]
    funext i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · change -Real.sinh σ / (Real.sqrt (y 3) * Real.cosh σ ^ 2) =
        x 3 * Real.sqrt (1 - y 3 * (x 3) ^ 2)
      have htanh_neg : Real.tanh σ < 0 := by
        rw [Real.tanh_eq_sinh_div_cosh]
        exact div_neg_of_neg_of_pos (by simpa using Real.sinh_lt_sinh.mpr hσlt) (Real.cosh_pos σ)
      have hsh : Real.sinh σ ^ 2 = Real.cosh σ ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq σ]
      have hD_eq : 1 - y 3 * (x 3) ^ 2 = (-Real.tanh σ) ^ 2 := by
        simp only [x, Φ, waveSyncCoord_def, waveGeodesicPosCoord_three, Real.tanh_eq_sinh_div_cosh]
        field_simp [(Real.sqrt_pos.mpr hy3).ne', (Real.cosh_pos σ).ne']
        rw [Real.sq_sqrt hy3.le, hsh]
        ring
      rw [hD_eq, Real.sqrt_sq (by linarith)]
      simp only [x, Φ, waveSyncCoord_def, waveGeodesicPosCoord_three, Real.tanh_eq_sinh_div_cosh]
      field_simp [(Real.sqrt_pos.mpr hy3).ne', (Real.cosh_pos σ).ne']
      ring
  -- 2. Differentiate z ↦ S(Φ z, z) = z 0 directly on Fin 4 → ℝ
  let dz : Fin 4 → ((Fin 4 → ℝ) →L[ℝ] ℝ) := waveCoordProj
  let dx : Fin 4 → ((Fin 4 → ℝ) →L[ℝ] ℝ) := fun i ↦ (waveCoordProj i).comp (fderiv ℝ Φ y)
  have hdz : ∀ i : Fin 4, HasFDerivAt (fun z : Fin 4 → ℝ ↦ z i) (dz i) y :=
    fun i ↦ (waveCoordProj i).hasFDerivAt.congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ (waveCoordProj_apply i z).symm)
  have hdx : ∀ i : Fin 4, HasFDerivAt (fun z : Fin 4 → ℝ ↦ Φ z i) (dx i) y :=
    fun i ↦ ((waveCoordProj i).hasFDerivAt.comp y hΦ_diff.hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ (waveCoordProj_apply i (Φ z)).symm)
  have hG_fd : HasFDerivAt (fun z : Fin 4 → ℝ ↦ G (Φ z 0)) ((1 / f (x 0)) • dx 0) y :=
    (hG_deriv _ hx0I₀).comp_hasFDerivAt y (hdx 0)
  have hterm0 : HasFDerivAt
      (fun z : Fin 4 → ℝ ↦ (z 3 * Φ z 0 - z 2 ^ 2 * G (Φ z 0)) / (2 * z 1))
      ((-(y 3 * x 0 - y 2 ^ 2 * G (x 0)) / (2 * y 1 ^ 2)) • dz 1 +
        (-(y 2 * G (x 0)) / y 1) • dz 2 +
        (x 0 / (2 * y 1)) • dz 3 +
        ((y 3 - y 2 ^ 2 / f (x 0)) / (2 * y 1)) • dx 0) y := by
    have hnum : HasFDerivAt (fun z : Fin 4 → ℝ ↦ z 3 * Φ z 0 - z 2 ^ 2 * G (Φ z 0))
        (x 0 • dz 3 + y 3 • dx 0 -
          ((2 * y 2 * G (x 0)) • dz 2 + (y 2 ^ 2 / f (x 0)) • dx 0)) y := by
      have hm1 := (hdz 3).mul (hdx 0)
      have hsq2 : HasFDerivAt (fun z : Fin 4 → ℝ ↦ z 2 ^ 2) ((2 * y 2) • dz 2) y := by
        refine (((hdz 2).mul (hdz 2)).congr_of_eventuallyEq
          (Eventually.of_forall fun z ↦ by rw [Pi.mul_apply, sq])).congr_fderiv ?_
        ext q
        simp only [add_apply, smul_apply, dz, waveCoordProj_apply, smul_eq_mul]
        ring
      refine (hm1.sub (hsq2.mul hG_fd)).congr_fderiv ?_
      ext q
      simp only [add_apply, sub_apply, smul_apply, dz, dx, ContinuousLinearMap.comp_apply,
        waveCoordProj_apply, smul_eq_mul, x]
      ring
    have hinv : HasFDerivAt (fun z : Fin 4 → ℝ ↦ (2 * z 1)⁻¹)
        ((-((2 * y 1) ^ 2)⁻¹ * 2) • dz 1) y := by
      have h2 : HasFDerivAt (fun z : Fin 4 → ℝ ↦ 2 * z 1) ((2 : ℝ) • dz 1) y :=
        (hdz 1).const_mul 2
      refine ((hasDerivAt_inv (mul_ne_zero two_ne_zero hy1.ne')).comp_hasFDerivAt y h2).congr_fderiv
        ?_
      ext q
      simp only [smul_apply, dz, waveCoordProj_apply, smul_eq_mul]
      ring
    refine ((hnum.mul hinv).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ (div_eq_mul_inv _ _).symm)).congr_fderiv ?_
    ext q
    simp only [add_apply, sub_apply, smul_apply, dz, dx, ContinuousLinearMap.comp_apply,
      waveCoordProj_apply, smul_eq_mul, x]
    field_simp [hy1.ne']
    ring
  have hS3_fd : HasFDerivAt (fun z : Fin 4 → ℝ ↦ waveRadialS₃ 1 (z 3) (Φ z 3))
      ((-(x 3) ^ 2 / (2 * (1 + Real.sqrt (1 - y 3 * (x 3) ^ 2)))) • dz 3 +
        (Real.sqrt (1 - y 3 * (x 3) ^ 2) / x 3) • dx 3) y := by
    set w := Real.sqrt (1 - y 3 * (x 3) ^ 2)
    have hw_pos : 0 < w := Real.sqrt_pos.mpr hD
    have h1w_pos : 0 < 1 + w := by linarith
    have hsq3 : HasFDerivAt (fun z : Fin 4 → ℝ ↦ Φ z 3 ^ 2) ((2 * x 3) • dx 3) y := by
      refine (((hdx 3).mul (hdx 3)).congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ by rw [Pi.mul_apply, sq])).congr_fderiv ?_
      ext q
      simp only [add_apply, smul_apply, dx, ContinuousLinearMap.comp_apply, waveCoordProj_apply,
        smul_eq_mul, x]
      ring
    have hquad : HasFDerivAt (fun z : Fin 4 → ℝ ↦ 1 - z 3 * Φ z 3 ^ 2)
        ((-(x 3) ^ 2) • dz 3 + (-2 * y 3 * x 3) • dx 3) y := by
      refine (((hdz 3).mul hsq3).const_sub 1).congr_fderiv ?_
      ext q
      simp only [add_apply, neg_apply, smul_apply, dz, dx, ContinuousLinearMap.comp_apply,
        waveCoordProj_apply, smul_eq_mul, x]
      ring
    have hw_fd : HasFDerivAt (fun z : Fin 4 → ℝ ↦ Real.sqrt (1 - z 3 * Φ z 3 ^ 2))
        ((2 * w)⁻¹ • ((-(x 3) ^ 2) • dz 3 + (-2 * y 3 * x 3) • dx 3)) y := by
      refine ((Real.hasDerivAt_sqrt hD.ne').comp_hasFDerivAt y hquad).congr_fderiv ?_
      ext q
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, dz, dx,
        waveCoordProj_apply, smul_eq_mul, div_eq_inv_mul, mul_one, w, x, Φ]
    have hlog1 : HasFDerivAt (fun z : Fin 4 → ℝ ↦ 1 * Real.log (Φ z 3)) ((x 3)⁻¹ • dx 3) y := by
      have hl := (Real.hasDerivAt_log hx3_pos.ne').comp_hasFDerivAt y (hdx 3)
      simpa [Function.comp_def] using hl.const_mul (1 : ℝ)
    have hlog2 : HasFDerivAt
        (fun z : Fin 4 → ℝ ↦ 1 * Real.log (1 + Real.sqrt (1 - z 3 * Φ z 3 ^ 2)))
        ((1 + w)⁻¹ • ((2 * w)⁻¹ • ((-(x 3) ^ 2) • dz 3 + (-2 * y 3 * x 3) • dx 3))) y := by
      have hl := (Real.hasDerivAt_log h1w_pos.ne').comp_hasFDerivAt y (hw_fd.const_add 1)
      refine (hl.const_mul (1 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl) |>.congr_fderiv ?_
      ext q
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, dz, dx,
        waveCoordProj_apply, smul_eq_mul, one_mul]
    have htot := (hlog1.add hw_fd).sub hlog2
    refine (htot.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
      simp [waveRadialS₃_def])).congr_fderiv ?_
    ext q
    have hw_sq : w ^ 2 = 1 - y 3 * (x 3) ^ 2 := Real.sq_sqrt hD.le
    simp only [add_apply, sub_apply, smul_apply, dz, dx, ContinuousLinearMap.comp_apply,
      waveCoordProj_apply, smul_eq_mul]
    field_simp [hx3_pos.ne', hw_pos.ne', h1w_pos.ne']
    linear_combination -2 * w * fderiv ℝ Φ y q 3 * hw_sq
  have hlin1 : HasFDerivAt (fun z : Fin 4 → ℝ ↦ z 1 * Φ z 1) (x 1 • dz 1 + y 1 • dx 1) y := by
    refine ((hdz 1).mul (hdx 1)).congr_fderiv ?_
    ext q
    simp only [add_apply, smul_apply, dz, dx, ContinuousLinearMap.comp_apply, waveCoordProj_apply,
      smul_eq_mul, x]
    ring
  have hlin2 : HasFDerivAt (fun z : Fin 4 → ℝ ↦ z 2 * Φ z 2) (x 2 • dz 2 + y 2 • dx 2) y := by
    refine ((hdz 2).mul (hdx 2)).congr_fderiv ?_
    ext q
    simp only [add_apply, smul_apply, dz, dx, ContinuousLinearMap.comp_apply, waveCoordProj_apply,
      smul_eq_mul, x]
    ring
  have hFlin : HasFDerivAt (fun z : Fin 4 → ℝ ↦ c₁ * z 1 + c₂ * z 2 + c₃ * z 3)
      (c₁ • dz 1 + c₂ • dz 2 + c₃ • dz 3) y :=
    (((hdz 1).const_mul c₁).add ((hdz 2).const_mul c₂)).add ((hdz 3).const_mul c₃)
  let Ψact : (Fin 4 → ℝ) → ℝ := fun z ↦
    waveSeparatedAction G 1 (z 1) (z 2) (z 3) (c₁ * z 1 + c₂ * z 2 + c₃ * z 3) (Φ z)
  have hΨ_fd : HasFDerivAt Ψact
      (((y 3 - y 2 ^ 2 / f (x 0)) / (2 * y 1)) • dx 0 +
        y 1 • dx 1 + y 2 • dx 2 +
        (Real.sqrt (1 - y 3 * (x 3) ^ 2) / x 3) • dx 3) y := by
    have hsum := (((hterm0.add hlin1).add hlin2).add hS3_fd).add hFlin
    refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)).congr_fderiv ?_
    · simp only [Ψact, waveSeparatedAction_def, Pi.add_apply]
    · ext q
      simp only [add_apply, smul_apply, dz, dx, ContinuousLinearMap.comp_apply,
        waveCoordProj_apply, smul_eq_mul, x]
      linear_combination q 1 * he1 + q 2 * he2 + q 3 * he3
  have hev : Ψact =ᶠ[𝓝 y] waveCoordProj 0 := by
    filter_upwards [(isOpen_waveSyncDomain hI₀ G c₁ c₂ c₃).mem_nhds hy_mem] with z hz
    exact (waveSyncCoord_defining_eqs hz).2.1.trans (waveCoordProj_apply 0 z).symm
  have hproj : HasFDerivAt Ψact (waveCoordProj 0) y :=
    (waveCoordProj 0).hasFDerivAt.congr_of_eventuallyEq hev
  have hu_eq := DFunLike.congr_fun (hΨ_fd.unique hproj) u
  simp only [add_apply, smul_apply, dx, ContinuousLinearMap.comp_apply, waveCoordProj_apply,
    smul_eq_mul] at hu_eq
  rw [hdτ, waveBilin_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hx3_ne : x 3 ≠ 0 := hx3_pos.ne'
  have hf_ne : f (x 0) ≠ 0 := (hf_pos _ hx0I₀).ne'
  calc
    (x 3 ^ 2 * y 1 * fderiv ℝ Φ y u 1 +
        x 3 ^ 2 * ((y 3 - y 2 ^ 2 / f (x 0)) / (2 * y 1)) * fderiv ℝ Φ y u 0 +
        f (x 0) * (x 3 ^ 2 * y 2 / f (x 0) * fderiv ℝ Φ y u 2) +
        x 3 * Real.sqrt (1 - y 3 * x 3 ^ 2) * fderiv ℝ Φ y u 3) / x 3 ^ 2
      = (y 3 - y 2 ^ 2 / f (x 0)) / (2 * y 1) * fderiv ℝ Φ y u 0 +
          y 1 * fderiv ℝ Φ y u 1 + y 2 * fderiv ℝ Φ y u 2 +
          Real.sqrt (1 - y 3 * x 3 ^ 2) / x 3 * fderiv ℝ Φ y u 3 := by
        field_simp [hx3_ne, hf_ne]
        ring
    _ = u 0 := hu_eq

/-- **Synchronous Pullback Metric Theorem (`g̃₀₀ = 1` and `g̃₀_a = 0` for `a ≠ 0`)**:
in synchronous coordinates `y = (τ, λ₁, λ₂, λ₃)`, the test particle at fixed `(λ₁, λ₂, λ₃)` is at
rest with unit proper-time metric component `g̃₀₀ = 1` and vanishing time-space cross terms
`g̃₀₁ = g̃₀₂ = g̃₀₃ = 0`. -/
theorem waveSyncCoord_pullback_metric {I₀ : Set ℝ} (hI₀ : IsOpen I₀) {f G : ℝ → ℝ}
    (hf_pos : ∀ t ∈ I₀, 0 < f t)
    (hG_smooth : ContDiffOn ℝ ∞ G I₀)
    (hG_deriv : ∀ t ∈ I₀, HasDerivAt G (1 / f t) t)
    {c₁ c₂ c₃ : ℝ} {y : Fin 4 → ℝ} (hy : y ∈ waveSyncDomain I₀ G c₁ c₂ c₃) :
    let Φ := waveSyncCoord G c₁ c₂ c₃
    waveBilin f (Φ y) (fderiv ℝ Φ y (Pi.single 0 1)) (fderiv ℝ Φ y (Pi.single 0 1)) = 1 ∧
      ∀ a : Fin 4, a ≠ 0 →
        waveBilin f (Φ y) (fderiv ℝ Φ y (Pi.single 0 1)) (fderiv ℝ Φ y (Pi.single a 1)) = 0 := by
  refine ⟨?_, fun a ha ↦ ?_⟩
  · simpa using waveSyncCoord_pullback_apply hI₀ hf_pos hG_smooth hG_deriv hy (Pi.single 0 1)
  · simpa [Pi.single_eq_of_ne' ha] using
      waveSyncCoord_pullback_apply hI₀ hf_pos hG_smooth hG_deriv hy (Pi.single a 1)

/-- **Nondegeneracy (Jacobian Injectivity) of Synchronous Coordinates**: whenever additionally
`0 < x⁰(y)` and `G(x⁰(y)) ≠ 0` (which holds everywhere on the chart domain for both Model B1 and
Model B2 with `α ≠ 1`), `fderiv ℝ (waveSyncCoord G c₁ c₂ c₃) y` is injective. -/
theorem fderiv_waveSyncCoord_injective {I₀ : Set ℝ} (hI₀ : IsOpen I₀) {f G : ℝ → ℝ}
    (hf_pos : ∀ t ∈ I₀, 0 < f t)
    (hG_smooth : ContDiffOn ℝ ∞ G I₀)
    (hG_deriv : ∀ t ∈ I₀, HasDerivAt G (1 / f t) t)
    {c₁ c₂ c₃ : ℝ} {y : Fin 4 → ℝ} (hy : y ∈ waveSyncDomain I₀ G c₁ c₂ c₃)
    (hx0_pos : 0 < waveSyncCoord G c₁ c₂ c₃ y 0)
    (hG_ne : G (waveSyncCoord G c₁ c₂ c₃ y 0) ≠ 0) :
    Function.Injective (fderiv ℝ (waveSyncCoord G c₁ c₂ c₃) y) := by
  let Φ := waveSyncCoord G c₁ c₂ c₃
  set x := Φ y
  have hy_mem := hy
  rcases hy with ⟨hy1, hy3, _, hx0I₀⟩
  have hD : 0 < 1 - y 3 * (x 3) ^ 2 := (waveSyncCoord_defining_eqs hy_mem).1
  have hx3_pos : 0 < x 3 := by
    simp only [x, Φ, waveSyncCoord_def, waveGeodesicPosCoord_three]
    exact div_pos one_pos (mul_pos (Real.sqrt_pos.mpr hy3) (Real.cosh_pos _))
  have hΦ_diff : DifferentiableAt ℝ Φ y :=
    ((contDiffOn_waveSyncCoord hI₀ hG_smooth c₁ c₂ c₃).contDiffAt
      ((isOpen_waveSyncDomain hI₀ G c₁ c₂ c₃).mem_nhds hy_mem)).differentiableAt (by simp)
  intro u₁ u₂ huv
  let u := u₁ - u₂
  have hu : fderiv ℝ Φ y u = 0 := by rw [map_sub, huv, sub_self]
  -- Step 1: u 0 = 0 from synchronous pullback identity
  have hu0 : u 0 = 0 := by
    have hp := waveSyncCoord_pullback_apply hI₀ hf_pos hG_smooth hG_deriv hy_mem u
    dsimp only at hp
    change waveBilin f (Φ y) (fderiv ℝ Φ y (Pi.single 0 1)) (fderiv ℝ Φ y u) = u 0 at hp
    rw [hu, map_zero] at hp
    exact hp.symm
  let dz : Fin 4 → ((Fin 4 → ℝ) →L[ℝ] ℝ) := waveCoordProj
  let dx : Fin 4 → ((Fin 4 → ℝ) →L[ℝ] ℝ) := fun i ↦ (waveCoordProj i).comp (fderiv ℝ Φ y)
  have hdz : ∀ i : Fin 4, HasFDerivAt (fun z : Fin 4 → ℝ ↦ z i) (dz i) y :=
    fun i ↦ (waveCoordProj i).hasFDerivAt.congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ (waveCoordProj_apply i z).symm)
  have hdx : ∀ i : Fin 4, HasFDerivAt (fun z : Fin 4 → ℝ ↦ Φ z i) (dx i) y :=
    fun i ↦ ((waveCoordProj i).hasFDerivAt.comp y hΦ_diff.hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ (waveCoordProj_apply i (Φ z)).symm)
  have hG_fd : HasFDerivAt (fun z : Fin 4 → ℝ ↦ G (Φ z 0)) ((1 / f (x 0)) • dx 0) y :=
    (hG_deriv _ hx0I₀).comp_hasFDerivAt y (hdx 0)
  -- Step 2: Differentiate E₂(z) = -(z 2 * G(Φ z 0)) / z 1 + Φ z 2 + c₂ = 0
  have hrel2 : (y 2 * G (x 0) / y 1 ^ 2) * u 1 - (G (x 0) / y 1) * u 2 = 0 := by
    let E₂ : (Fin 4 → ℝ) → ℝ := fun z ↦ -(z 2 * G (Φ z 0)) / z 1 + Φ z 2 + c₂
    have hinv1 : HasFDerivAt (fun z : Fin 4 → ℝ ↦ (z 1)⁻¹) ((-(y 1 ^ 2)⁻¹) • dz 1) y := by
      refine ((hasDerivAt_inv hy1.ne').comp_hasFDerivAt y (hdz 1)).congr_fderiv ?_
      ext q
      simp [dz]
    have hE₂_fd : HasFDerivAt E₂
        ((y 2 * G (x 0) / y 1 ^ 2) • dz 1 - (G (x 0) / y 1) • dz 2 -
          (y 2 / (y 1 * f (x 0))) • dx 0 + dx 2) y := by
      have hm := (((hdz 2).mul hG_fd).neg).mul hinv1
      refine (((hm.add (hdx 2)).add_const c₂).congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ by
          simp only [E₂, Pi.add_apply, Pi.mul_apply, Pi.neg_apply,
            div_eq_mul_inv])).congr_fderiv ?_
      ext q
      simp only [add_apply, sub_apply, neg_apply, smul_apply, Pi.neg_apply, Pi.mul_apply, dz, dx,
        ContinuousLinearMap.comp_apply, waveCoordProj_apply, smul_eq_mul, x]
      field_simp [hy1.ne', (hf_pos _ hx0I₀).ne']
      ring
    have hev : E₂ =ᶠ[𝓝 y] fun _ ↦ 0 := by
      filter_upwards [(isOpen_waveSyncDomain hI₀ G c₁ c₂ c₃).mem_nhds hy_mem] with z hz
      exact (waveSyncCoord_defining_eqs hz).2.2.2.1
    have h0 := hE₂_fd.unique ((hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq hev)
    have hu_eq := DFunLike.congr_fun h0 u
    simp only [add_apply, sub_apply, smul_apply, dz, dx, ContinuousLinearMap.comp_apply,
      zero_apply, waveCoordProj_apply, hu, Pi.zero_apply, smul_eq_mul,
      mul_zero, sub_zero, add_zero] at hu_eq
    exact hu_eq
  -- Step 3: Differentiate E₁(z) = 0 (first trajectory equation ∂S/∂λ₁ = 0)
  have hrel1 : ((y 3 * x 0 - y 2 ^ 2 * G (x 0)) / y 1 ^ 3) * u 1 +
      (y 2 * G (x 0) / y 1 ^ 2) * u 2 - (x 0 / (2 * y 1 ^ 2)) * u 3 = 0 := by
    let E₁ : (Fin 4 → ℝ) → ℝ := fun z ↦
      -(z 3 * Φ z 0 - z 2 ^ 2 * G (Φ z 0)) / (2 * z 1 ^ 2) + Φ z 1 + c₁
    have hnum : HasFDerivAt (fun z : Fin 4 → ℝ ↦ -(z 3 * Φ z 0 - z 2 ^ 2 * G (Φ z 0)))
        ((-x 0) • dz 3 + (2 * y 2 * G (x 0)) • dz 2 +
          (y 2 ^ 2 / f (x 0) - y 3) • dx 0) y := by
      have hm1 := (hdz 3).mul (hdx 0)
      have hsq2 : HasFDerivAt (fun z : Fin 4 → ℝ ↦ z 2 ^ 2) ((2 * y 2) • dz 2) y := by
        refine (((hdz 2).mul (hdz 2)).congr_of_eventuallyEq
          (Eventually.of_forall fun z ↦ by rw [Pi.mul_apply, sq])).congr_fderiv ?_
        ext q
        simp only [add_apply, smul_apply, dz, waveCoordProj_apply, smul_eq_mul]
        ring
      refine ((hm1.sub (hsq2.mul hG_fd)).neg).congr_fderiv ?_
      ext q
      simp only [add_apply, sub_apply, neg_apply, smul_apply, dz, dx,
        ContinuousLinearMap.comp_apply, waveCoordProj_apply, smul_eq_mul, x]
      ring
    have hinv2 : HasFDerivAt (fun z : Fin 4 → ℝ ↦ (2 * z 1 ^ 2)⁻¹)
        ((-((2 * y 1 ^ 2) ^ 2)⁻¹ * (4 * y 1)) • dz 1) y := by
      have hd2 : HasFDerivAt (fun z : Fin 4 → ℝ ↦ 2 * z 1 ^ 2) ((4 * y 1) • dz 1) y := by
        have hp := (hasDerivAt_pow 2 (y 1)).comp_hasFDerivAt y (hdz 1)
        refine (hp.const_mul 2).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl) |>.congr_fderiv ?_
        ext q
        simp only [smul_apply, dz, waveCoordProj_apply,
          smul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
        ring
      refine ((hasDerivAt_inv (mul_ne_zero two_ne_zero (pow_ne_zero 2 hy1.ne'))).comp_hasFDerivAt
        y hd2).congr_fderiv ?_
      ext q
      simp only [smul_apply, dz, waveCoordProj_apply, smul_eq_mul]
      ring
    have hE₁_fd : HasFDerivAt E₁
        (((y 3 * x 0 - y 2 ^ 2 * G (x 0)) / y 1 ^ 3) • dz 1 +
          (y 2 * G (x 0) / y 1 ^ 2) • dz 2 -
          (x 0 / (2 * y 1 ^ 2)) • dz 3 +
          ((y 2 ^ 2 / f (x 0) - y 3) / (2 * y 1 ^ 2)) • dx 0 + dx 1) y := by
      have hm := (hnum.mul hinv2).congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ (div_eq_mul_inv _ _).symm)
      refine ((hm.add (hdx 1)).add_const c₁).congr_fderiv ?_
      ext q
      simp only [add_apply, sub_apply, smul_apply, dz, dx, ContinuousLinearMap.comp_apply,
        waveCoordProj_apply, smul_eq_mul, x]
      field_simp [hy1.ne', (hf_pos _ hx0I₀).ne']
      ring
    have hev : E₁ =ᶠ[𝓝 y] fun _ ↦ 0 := by
      filter_upwards [(isOpen_waveSyncDomain hI₀ G c₁ c₂ c₃).mem_nhds hy_mem] with z hz
      exact (waveSyncCoord_defining_eqs hz).2.2.1
    have h0 := hE₁_fd.unique ((hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq hev)
    have hu_eq := DFunLike.congr_fun h0 u
    simp only [add_apply, sub_apply, smul_apply, dz, dx, ContinuousLinearMap.comp_apply,
      zero_apply, waveCoordProj_apply, hu, Pi.zero_apply, smul_eq_mul,
      mul_zero, add_zero] at hu_eq
    exact hu_eq
  -- Step 4: Differentiate E₃(z) = 0 (third trajectory equation ∂S/∂λ₃ = 0)
  set w := Real.sqrt (1 - y 3 * (x 3) ^ 2)
  have hw_pos : 0 < w := Real.sqrt_pos.mpr hD
  have h1w_pos : 0 < 1 + w := by linarith
  have hrel3 : -(x 0 / (2 * y 1 ^ 2)) * u 1 -
      ((x 3) ^ 4 / (4 * w * (1 + w) ^ 2)) * u 3 = 0 := by
    let E₃ : (Fin 4 → ℝ) → ℝ := fun z ↦
      Φ z 0 / (2 * z 1) - Φ z 3 ^ 2 / (2 * (1 + Real.sqrt (1 - z 3 * Φ z 3 ^ 2))) + c₃
    have ht1 : HasFDerivAt (fun z : Fin 4 → ℝ ↦ Φ z 0 / (2 * z 1))
        ((-(x 0 / (2 * y 1 ^ 2))) • dz 1 + (2 * y 1)⁻¹ • dx 0) y := by
      have hinv : HasFDerivAt (fun z : Fin 4 → ℝ ↦ (2 * z 1)⁻¹)
          ((-((2 * y 1) ^ 2)⁻¹ * 2) • dz 1) y := by
        have h2 : HasFDerivAt (fun z : Fin 4 → ℝ ↦ 2 * z 1) ((2 : ℝ) • dz 1) y :=
          (hdz 1).const_mul 2
        refine ((hasDerivAt_inv (mul_ne_zero two_ne_zero hy1.ne')).comp_hasFDerivAt
          y h2).congr_fderiv ?_
        ext q
        simp only [smul_apply, dz, waveCoordProj_apply, smul_eq_mul]
        ring
      refine (((hdx 0).mul hinv).congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ (div_eq_mul_inv _ _).symm)).congr_fderiv ?_
      ext q
      simp only [add_apply, smul_apply, dz, dx, ContinuousLinearMap.comp_apply,
        waveCoordProj_apply, smul_eq_mul, x]
      field_simp [hy1.ne']
    have hsq3 : HasFDerivAt (fun z : Fin 4 → ℝ ↦ Φ z 3 ^ 2) ((2 * x 3) • dx 3) y := by
      refine (((hdx 3).mul (hdx 3)).congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ by rw [Pi.mul_apply, sq])).congr_fderiv ?_
      ext q
      simp only [add_apply, smul_apply, dx, ContinuousLinearMap.comp_apply, waveCoordProj_apply,
        smul_eq_mul, x]
      ring
    have hquad : HasFDerivAt (fun z : Fin 4 → ℝ ↦ 1 - z 3 * Φ z 3 ^ 2)
        ((-(x 3) ^ 2) • dz 3 + (-2 * y 3 * x 3) • dx 3) y := by
      refine (((hdz 3).mul hsq3).const_sub 1).congr_fderiv ?_
      ext q
      simp only [add_apply, neg_apply, smul_apply, dz, dx, ContinuousLinearMap.comp_apply,
        waveCoordProj_apply, smul_eq_mul, x]
      ring
    have hw_fd : HasFDerivAt (fun z : Fin 4 → ℝ ↦ Real.sqrt (1 - z 3 * Φ z 3 ^ 2))
        ((2 * w)⁻¹ • ((-(x 3) ^ 2) • dz 3 + (-2 * y 3 * x 3) • dx 3)) y := by
      refine ((Real.hasDerivAt_sqrt hD.ne').comp_hasFDerivAt y hquad).congr_fderiv ?_
      ext q
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, dz, dx,
        waveCoordProj_apply, smul_eq_mul, div_eq_inv_mul, mul_one, w, x, Φ]
    have hden_fd : HasFDerivAt
        (fun z : Fin 4 → ℝ ↦ (2 * (1 + Real.sqrt (1 - z 3 * Φ z 3 ^ 2)))⁻¹)
        ((-((2 * (1 + w)) ^ 2)⁻¹ * 2) •
          ((2 * w)⁻¹ • ((-(x 3) ^ 2) • dz 3 + (-2 * y 3 * x 3) • dx 3))) y := by
      have h2 := (hw_fd.const_add 1).const_mul 2
      refine ((hasDerivAt_inv (mul_ne_zero two_ne_zero h1w_pos.ne')).comp_hasFDerivAt
        y h2).congr_fderiv ?_
      ext q
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, dz, dx,
        waveCoordProj_apply, smul_eq_mul]
      ring
    have ht2 := (hsq3.mul hden_fd).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ (div_eq_mul_inv _ _).symm)
    have hE₃_fd := (ht1.sub ht2).add_const c₃
    have hev : E₃ =ᶠ[𝓝 y] fun _ ↦ 0 := by
      filter_upwards [(isOpen_waveSyncDomain hI₀ G c₁ c₂ c₃).mem_nhds hy_mem] with z hz
      exact (waveSyncCoord_defining_eqs hz).2.2.2.2
    have h0 := hE₃_fd.unique ((hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq hev)
    have hu_eq := DFunLike.congr_fun h0 u
    simp only [add_apply, sub_apply, smul_apply, dz, dx, ContinuousLinearMap.comp_apply,
      zero_apply, waveCoordProj_apply, hu, Pi.zero_apply, smul_eq_mul,
      mul_zero, add_zero, x] at hu_eq
    have hsimp : -(x 0 / (2 * y 1 ^ 2)) * u 1 -
        x 3 ^ 2 * (-((2 * (1 + w)) ^ 2)⁻¹ * 2 * ((2 * w)⁻¹ * (-(x 3 ^ 2) * u 3))) =
        -(x 0 / (2 * y 1 ^ 2)) * u 1 - ((x 3) ^ 4 / (4 * w * (1 + w) ^ 2)) * u 3 := by
      field_simp [hw_pos.ne', h1w_pos.ne']
      ring
    rwa [hsimp] at hu_eq
  -- Step 5: Solve linear system for u 1, u 2, u 3
  have hu2_eq : u 2 = (y 2 / y 1) * u 1 := by
    have h : (G (x 0) / y 1) * (u 2 - (y 2 / y 1) * u 1) = 0 := by
      field_simp [hy1.ne'] at hrel2 ⊢
      linarith
    have hGdiv : G (x 0) / y 1 ≠ 0 := div_ne_zero hG_ne hy1.ne'
    linarith [(mul_eq_zero.mp h).resolve_left hGdiv]
  have hu13 : y 3 * u 1 = (y 1 / 2) * u 3 := by
    rw [hu2_eq] at hrel1
    have h1 : (x 0 / y 1 ^ 3) * (y 3 * u 1 - (y 1 / 2) * u 3) = 0 := by
      field_simp [hy1.ne'] at hrel1 ⊢
      linarith
    have hx0y1 : x 0 / y 1 ^ 3 ≠ 0 := div_ne_zero hx0_pos.ne' (pow_ne_zero 3 hy1.ne')
    linarith [(mul_eq_zero.mp h1).resolve_left hx0y1]
  have hu3_eq : u 3 = (2 * y 3 / y 1) * u 1 := by
    field_simp [hy1.ne']
    linarith
  rw [hu3_eq] at hrel3
  have hc1_pos : 0 < x 0 / (2 * y 1 ^ 2) := div_pos hx0_pos (by positivity)
  have hc3_pos : 0 < (x 3) ^ 4 / (4 * w * (1 + w) ^ 2) * (2 * y 3 / y 1) :=
    mul_pos (div_pos (pow_pos hx3_pos 4) (by positivity)) (div_pos (by linarith) hy1)
  have hu1 : u 1 = 0 := by
    have hcomb : (x 0 / (2 * y 1 ^ 2) +
        (x 3) ^ 4 / (4 * w * (1 + w) ^ 2) * (2 * y 3 / y 1)) * u 1 = 0 := by linarith
    exact (mul_eq_zero.mp hcomb).resolve_left (by linarith)
  have hu2 : u 2 = 0 := by rw [hu2_eq, hu1, mul_zero]
  have hu3 : u 3 = 0 := by rw [hu3_eq, hu1, mul_zero]
  have hu_zero : u = 0 := by
    funext i
    fin_cases i <;> assumption
  exact sub_eq_zero.mp hu_zero

end Papers.arxiv_2012_08470

end
