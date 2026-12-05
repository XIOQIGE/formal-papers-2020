module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas J. Russell, Louis F. Rossi,
   "Analysis and Simulation of a Novel Run-and-Tumble Model with Autochemotaxis",
   arXiv:2009.03221 (v2), https://arxiv.org/abs/2009.03221. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2009_03221.Defs
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Two-Dimensional Fourier Linear Stability Analysis

Constant steady states, first-order perturbation linearization, angular Fourier mode ODEs, the
truncated $(2N + 2) \times (2N + 2)$ stability matrix, rotational invariance, and zero-wavevector
spectrum for the 2D run-and-tumble autochemotaxis model under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2009_03221.isSol2D_const_iff`, `Papers.arxiv_2009_03221.IsLinearizedSol2D`,
  `Papers.arxiv_2009_03221.isLinearizedSol2D_iff_perturb_slope`: steady states & linearization.
- `Papers.arxiv_2009_03221.complexWaveNumber`,
  `Papers.arxiv_2009_03221.integral_angularFourierSum`,
  `Papers.arxiv_2009_03221.integral_fourierModeRHS2D_mode`: angular Fourier mode hierarchy.
- `Papers.arxiv_2009_03221.fourierMatrix2D`, `Papers.arxiv_2009_03221.maxRealRoot2D`,
  `Papers.arxiv_2009_03221.charpoly_fourierMatrix2D_of_norm_eq`,
  `Papers.arxiv_2009_03221.charpoly_fourierMatrix2D_zero`,
  `Papers.arxiv_2009_03221.maxRealRoot2D_zero`: rotational invariance and $\vec{k} = \vec{0}$
  spectrum.

## Source correspondence

`ARXIV_MS.tex` (`arXiv:2009.03221v2`), Section 5.1, lines 406–488 (Eqs. (23)–(32)).
-/

public section

namespace Papers.arxiv_2009_03221

open Filter Matrix MeasureTheory
open scoped Topology

/-! ### Constant Steady States and Angular Trigonometric Integrals -/

private lemma integral_cos_two_pi : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ = 0 := by
  rw [integral_cos, Real.sin_two_pi, Real.sin_zero, sub_self]
private lemma integral_sin_two_pi : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ = 0 := by
  rw [integral_sin, Real.cos_two_pi, Real.cos_zero, sub_self]
/-- Angular integral of $\nabla \mu \cdot \vec{e}_\theta$ over $[0, 2\pi]$ vanishes. -/
theorem integral_directionalChemDeriv2D_eq_zero
    (μ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), directionalChemDeriv2D μ x θ t = 0 := by
  simp only [directionalChemDeriv2D_apply]
  rw [intervalIntegral.integral_add ((Real.continuous_cos.intervalIntegrable _ _).const_mul _)
      ((Real.continuous_sin.intervalIntegrable _ _).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_two_pi, integral_sin_two_pi, mul_zero, mul_zero, add_zero]
/-- Total plankton density of constant $\overline{\psi}$ equals $2\pi \overline{\psi}$. -/
theorem totalDensity2D_const (ψBar : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    totalDensity2D (fun _ _ _ ↦ ψBar) x t = 2 * Real.pi * ψBar := by
  rw [totalDensity2D_apply, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
/-- Constant profiles $(\overline{c}, \overline{\psi})$ solve `IsSol2D` iff
$d_2 \overline{c} = f(\overline{c}) (2\pi \overline{\psi})$. -/
theorem isSol2D_const_iff {d₁ d₂ δ : ℝ} {f : ℝ → ℝ} {cBar ψBar : ℝ} :
    IsSol2D d₁ d₂ δ f (fun _ _ ↦ cBar) (fun _ _ _ ↦ ψBar) ↔
      IsConstSteadyState2D d₂ f cBar ψBar := by
  rw [isSol2D_iff, isConstSteadyState2D_iff]; have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  refine ⟨fun ⟨_, _, hc, _⟩ ↦ ?_, fun hss ↦ ⟨contDiff_const, contDiff_const, ?_, ?_⟩⟩
  · have h0 := hc 0 0; simp only [partialT2D_apply, deriv_const, spatialLaplacian2D_apply,
      partialX₁2D_apply, partialX₂2D_apply, totalDensity2D_const] at h0; linarith
  · intro x t; simp only [partialT2D_apply, deriv_const, spatialLaplacian2D_apply,
      partialX₁2D_apply, partialX₂2D_apply, totalDensity2D_const]; linarith
  · intro x θ t; simp only [deriv_const, directionalAdvection2D_apply, mul_zero, zero_mul,
      add_zero, directionalChemDeriv2D_apply, partialX₁2D_apply, partialX₂2D_apply,
      tumbleResponse_zero, sub_zero, one_mul, intervalIntegral.integral_const, smul_eq_mul]
    field_simp [hpi]; ring

/-! ### First-Order Perturbation Linearization -/

/-- Classical solution of the linearized 2D perturbation PDE system around
$(\overline{c}, \overline{\psi})$. -/
def IsLinearizedSol2D (d₁ d₃ fBar ψBar δ : ℝ)
    (μ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (φ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ μ p.1 p.2) ∧
    ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦ φ p.1 p.2.1 p.2.2) ∧
    (∀ x t, partialT2D μ x t =
      d₁ * spatialLaplacian2D μ x t + d₃ * μ x t + fBar * totalDensity2D φ x t) ∧
    (∀ x θ t, deriv (fun s ↦ φ x θ s) t = -directionalAdvection2D φ x θ t -
      (1 / 2 : ℝ) * φ x θ t + (ψBar / (2 * δ)) * directionalChemDeriv2D μ x θ t +
      (1 / (4 * Real.pi)) * totalDensity2D φ x t)
theorem isLinearizedSol2D_def (d₁ d₃ fBar ψBar δ : ℝ)
    (μ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (φ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ) :
    IsLinearizedSol2D d₁ d₃ fBar ψBar δ μ φ =
      (ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ μ p.1 p.2) ∧
        ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦ φ p.1 p.2.1 p.2.2) ∧
        (∀ x t, partialT2D μ x t =
          d₁ * spatialLaplacian2D μ x t + d₃ * μ x t + fBar * totalDensity2D φ x t) ∧
        (∀ x θ t, deriv (fun s ↦ φ x θ s) t = -directionalAdvection2D φ x θ t -
          (1 / 2 : ℝ) * φ x θ t + (ψBar / (2 * δ)) * directionalChemDeriv2D μ x θ t +
          (1 / (4 * Real.pi)) * totalDensity2D φ x t)) := by rfl
@[simp] theorem isLinearizedSol2D_iff {d₁ d₃ fBar ψBar δ : ℝ}
    {μ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} {φ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ} :
    IsLinearizedSol2D d₁ d₃ fBar ψBar δ μ φ ↔
      ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ μ p.1 p.2) ∧
        ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦ φ p.1 p.2.1 p.2.2) ∧
        (∀ x t, partialT2D μ x t =
          d₁ * spatialLaplacian2D μ x t + d₃ * μ x t + fBar * totalDensity2D φ x t) ∧
        (∀ x θ t, deriv (fun s ↦ φ x θ s) t = -directionalAdvection2D φ x θ t -
          (1 / 2 : ℝ) * φ x θ t + (ψBar / (2 * δ)) * directionalChemDeriv2D μ x θ t +
          (1 / (4 * Real.pi)) * totalDensity2D φ x t) := by exact Iff.rfl
/-- Pointwise PDE residual of the 2D nonlinear chemical concentration equation. -/
noncomputable def chemResidual2D (d₁ d₂ : ℝ) (f : ℝ → ℝ)
    (c : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  partialT2D c x t -
    (d₁ * spatialLaplacian2D c x t - d₂ * c x t + f (c x t) * totalDensity2D ψ x t)
@[simp] theorem chemResidual2D_apply (d₁ d₂ : ℝ) (f : ℝ → ℝ)
    (c : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    chemResidual2D d₁ d₂ f c ψ x t = partialT2D c x t -
      (d₁ * spatialLaplacian2D c x t - d₂ * c x t + f (c x t) * totalDensity2D ψ x t) := by rfl
/-- Pointwise PDE residual of the 2D nonlinear angular Fokker–Planck equation. -/
noncomputable def plankResidual2D (δ : ℝ)
    (c : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (θ t : ℝ) : ℝ :=
  deriv (fun s ↦ ψ x θ s) t - (-directionalAdvection2D ψ x θ t -
    (1 / 2 : ℝ) * (1 - tumbleResponse δ (directionalChemDeriv2D c x θ t)) * ψ x θ t +
    (1 / (4 * Real.pi)) * ∫ θ' in (0 : ℝ)..(2 * Real.pi),
      (1 - tumbleResponse δ (directionalChemDeriv2D c x θ' t)) * ψ x θ' t)
@[simp] theorem plankResidual2D_apply (δ : ℝ)
    (c : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (θ t : ℝ) :
    plankResidual2D δ c ψ x θ t = deriv (fun s ↦ ψ x θ s) t - (-directionalAdvection2D ψ x θ t -
      (1 / 2 : ℝ) * (1 - tumbleResponse δ (directionalChemDeriv2D c x θ t)) * ψ x θ t +
      (1 / (4 * Real.pi)) * ∫ θ' in (0 : ℝ)..(2 * Real.pi),
        (1 - tumbleResponse δ (directionalChemDeriv2D c x θ' t)) * ψ x θ' t) := by rfl
private theorem deriv_affine {g : ℝ → ℝ} (a ε s : ℝ) :
    deriv (fun y ↦ a + ε * g y) s = ε * deriv g s := by
  rw [deriv_const_add, deriv_const_mul_field]
private theorem hasDerivAt_tumbleResponse_zero' {δ : ℝ} (hδ : 0 < δ) :
    HasDerivAt (tumbleResponse δ) (1 / δ) 0 := by
  rw [tumbleResponse_def]; have hsqrt := ((hasDerivAt_pow 2 (0 : ℝ)).add_const (δ ^ 2)).sqrt
    (by positivity : (0 : ℝ) ^ 2 + δ ^ 2 ≠ 0)
  have hval : Real.sqrt ((0 : ℝ) ^ 2 + δ ^ 2) = δ := by
    rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq hδ.le]
  refine (((hasDerivAt_id (0 : ℝ)).div hsqrt (by rw [hval]; exact hδ.ne')).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ (rfl : s / Real.sqrt (s ^ 2 + δ ^ 2) = _))).congr_deriv ?_
  dsimp only [id_eq]; rw [hval]; field_simp [hδ.ne']; ring
private theorem contDiff_tumbleResponse {δ : ℝ} {n : WithTop ℕ∞} (hδ : 0 < δ) :
    ContDiff ℝ n (tumbleResponse δ) := by
  rw [tumbleResponse_def]; exact contDiff_id.div
    (((contDiff_id.pow 2).add contDiff_const).sqrt fun s ↦ by positivity)
    fun s ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
private theorem hasDerivAt_intervalIntegral_of_contDiff {F : ℝ → ℝ → ℝ} {a b x₀ : ℝ}
    (hF : ContDiff ℝ 1 (Function.uncurry F)) :
    HasDerivAt (fun x ↦ ∫ θ in a..b, F x θ) (∫ θ in a..b, deriv (fun y ↦ F y θ) x₀) x₀ := by
  let F' : ℝ → ℝ → ℝ := fun x θ ↦ deriv (fun y ↦ F y θ) x
  have hF'_cont : Continuous (Function.uncurry F') := by
    have h_eq : Function.uncurry F' = fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry F) p (1, 0) := by
      ext ⟨x, θ⟩
      have hd := ((hF.contDiffAt.differentiableAt one_ne_zero).hasFDerivAt.comp x
        ((hasFDerivAt_id x).prodMk (hasFDerivAt_const θ x))).hasDerivAt
      have hval : ((fderiv ℝ (Function.uncurry F) (x, θ)).comp
          ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ))) 1 =
          fderiv ℝ (Function.uncurry F) (x, θ) (1, 0) := by simp
      exact (hval ▸ hd).deriv
    rw [h_eq]; exact (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
  let s : Set ℝ := Set.Icc (x₀ - 1) (x₀ + 1)
  have hs : s ∈ 𝓝 x₀ := Icc_mem_nhds (by linarith) (by linarith)
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc.prod (isCompact_uIcc (a := a) (b := b))).exists_bound_of_continuousOn
      (s := s ×ˢ Set.uIcc a b) hF'_cont.continuousOn
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (a := a) (b := b) (μ := volume) (bound := fun _ ↦ C) hs
    (Eventually.of_forall fun x ↦
      (hF.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((hF.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
    ((hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun θ hθ x hx ↦ hC (x, θ) ⟨hx, Set.uIoc_subset_uIcc hθ⟩)
    intervalIntegrable_const (Eventually.of_forall fun θ _ x _ ↦
      ((hF.differentiable one_ne_zero).differentiableAt.comp x
        (differentiableAt_id.prodMk (differentiableAt_const θ))).hasDerivAt)).2
/-- Zeroth-order chemical residual vanishes at $\epsilon = 0$ around a constant steady state. -/
theorem chemResidual2D_perturb_zero {d₁ d₂ : ℝ} {f : ℝ → ℝ} {cBar ψBar : ℝ}
    (hss : IsConstSteadyState2D d₂ f cBar ψBar)
    (μ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (φ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    chemResidual2D d₁ d₂ f (fun y s ↦ cBar + (0 : ℝ) * μ y s)
      (fun y θ s ↦ ψBar + (0 : ℝ) * φ y θ s) x t = 0 := by
  rw [isConstSteadyState2D_iff] at hss
  simp only [chemResidual2D_apply, zero_mul, add_zero, partialT2D_apply, deriv_const,
    spatialLaplacian2D_apply, partialX₁2D_apply, partialX₂2D_apply, totalDensity2D_const]
  linarith
/-- First-order $\epsilon$-derivative at $\epsilon = 0$ of the 2D chemical PDE residual. -/
theorem hasDerivAt_chemResidual2D_perturb {d₁ d₂ : ℝ} {f : ℝ → ℝ} {cBar ψBar : ℝ}
    {μ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} {φ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ}
    (hf : DifferentiableAt ℝ f cBar)
    (hφ : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦ φ p.1 p.2.1 p.2.2))
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt (fun ε ↦ chemResidual2D d₁ d₂ f (fun y s ↦ cBar + ε * μ y s)
        (fun y θ s ↦ ψBar + ε * φ y θ s) x t)
      (partialT2D μ x t - (d₁ * spatialLaplacian2D μ x t +
        linearizedChemRate (2 * Real.pi * ψBar) d₂ f cBar * μ x t +
        f cBar * totalDensity2D φ x t)) 0 := by
  have hlin := (hasDerivAt_const (0 : ℝ) cBar).add ((hasDerivAt_id (0 : ℝ)).mul_const (μ x t))
  have hf_eps := ((by ring : cBar + (0 : ℝ) * μ x t = cBar) ▸ hf.hasDerivAt).comp (0 : ℝ) hlin
  have hρ_eps := (hasDerivAt_const (0 : ℝ) (2 * Real.pi * ψBar)).add
    ((hasDerivAt_id (0 : ℝ)).mul_const (totalDensity2D φ x t))
  have ht_eps := (hasDerivAt_id (0 : ℝ)).mul_const (partialT2D μ x t)
  have hlap_eps := ((hasDerivAt_id (0 : ℝ)).mul_const (spatialLaplacian2D μ x t)).const_mul d₁
  refine ((ht_eps.sub ((hlap_eps.sub (hlin.const_mul d₂)).add
    (hf_eps.mul hρ_eps))).congr_of_eventuallyEq (Eventually.of_forall fun ε ↦ ?_)).congr_deriv ?_
  · dsimp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Function.comp_apply, id_eq]
    have hcont : Continuous (fun θ ↦ φ x θ t) :=
      hφ.continuous.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
    rw [chemResidual2D_apply, partialT2D_apply, deriv_affine, ← partialT2D_apply,
      totalDensity2D_apply, totalDensity2D_apply,
      intervalIntegral.integral_add intervalIntegrable_const
        ((hcont.intervalIntegrable _ _).const_mul ε),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, intervalIntegral.integral_const_mul]
    simp only [spatialLaplacian2D_apply, partialX₁2D_apply, partialX₂2D_apply, deriv_affine,
      deriv_const_mul_field, mul_add]
  · dsimp only [Pi.add_apply, Function.comp_apply, id_eq]
    simp only [zero_mul, add_zero, linearizedChemRate_apply]; ring
/-- Zeroth-order Fokker–Planck residual vanishes identically at $\epsilon = 0$. -/
theorem plankResidual2D_perturb_zero (δ cBar ψBar : ℝ)
    (μ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (φ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (θ t : ℝ) :
    plankResidual2D δ (fun y s ↦ cBar + (0 : ℝ) * μ y s)
      (fun y θ' s ↦ ψBar + (0 : ℝ) * φ y θ' s) x θ t = 0 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  simp only [plankResidual2D_apply, zero_mul, add_zero, deriv_const, directionalAdvection2D_apply,
    mul_zero, neg_zero, directionalChemDeriv2D_apply, partialX₁2D_apply, partialX₂2D_apply,
    tumbleResponse_zero, sub_zero, one_mul, intervalIntegral.integral_const, smul_eq_mul]
  field_simp [hpi]; ring
/-- First-order $\epsilon$-derivative at $\epsilon = 0$ of the 2D Fokker–Planck residual. -/
theorem hasDerivAt_plankResidual2D_perturb {δ cBar ψBar : ℝ}
    {μ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} {φ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ}
    (hδ : 0 < δ)
    (hφ : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦ φ p.1 p.2.1 p.2.2))
    (x : EuclideanSpace ℝ (Fin 2)) (θ t : ℝ) :
    HasDerivAt (fun ε ↦ plankResidual2D δ (fun y s ↦ cBar + ε * μ y s)
        (fun y θ' s ↦ ψBar + ε * φ y θ' s) x θ t)
      (deriv (fun s ↦ φ x θ s) t - (-directionalAdvection2D φ x θ t - (1 / 2 : ℝ) * φ x θ t +
        (ψBar / (2 * δ)) * directionalChemDeriv2D μ x θ t +
        (1 / (4 * Real.pi)) * totalDensity2D φ x t)) 0 := by
  let g : ℝ → ℝ := fun θ' ↦ directionalChemDeriv2D μ x θ' t
  let F : ℝ → ℝ → ℝ := fun ε θ' ↦ (1 - tumbleResponse δ (ε * g θ')) * (ψBar + ε * φ x θ' t)
  have hg_smooth : ContDiff ℝ 1 g := by
    rw [show g = fun θ' ↦ partialX₁2D μ x t * Real.cos θ' + partialX₂2D μ x t * Real.sin θ' from
      funext fun θ' ↦ directionalChemDeriv2D_apply μ x θ' t]
    exact (contDiff_const.mul Real.contDiff_cos).add (contDiff_const.mul Real.contDiff_sin)
  have hF_smooth : ContDiff ℝ 1 (Function.uncurry F) := (contDiff_const.sub
    ((contDiff_tumbleResponse hδ).comp (contDiff_fst.mul (hg_smooth.comp contDiff_snd)))).mul
    (contDiff_const.add (contDiff_fst.mul
      (hφ.comp (contDiff_const.prodMk (contDiff_snd.prodMk contDiff_const)))))
  have hPoint (θ' : ℝ) : HasDerivAt (fun ε ↦ F ε θ') (-(g θ' / δ) * ψBar + φ x θ' t) 0 := by
    have h1 := ((zero_mul (g θ')) ▸ hasDerivAt_tumbleResponse_zero' hδ).comp (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).mul_const (g θ'))
    refine ((((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h1).mul
      ((hasDerivAt_const (0 : ℝ) ψBar).add
        ((hasDerivAt_id (0 : ℝ)).mul_const (φ x θ' t)))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    dsimp only [Pi.sub_apply, Pi.add_apply, Function.comp_apply, id_eq]
    simp only [zero_mul, tumbleResponse_zero]; ring
  have hInt : HasDerivAt (fun ε ↦ ∫ θ' in (0 : ℝ)..(2 * Real.pi), F ε θ')
      (totalDensity2D φ x t) 0 := by
    refine (hasDerivAt_intervalIntegral_of_contDiff hF_smooth).congr_deriv ?_
    have hcongr : (fun θ' ↦ deriv (fun ε ↦ F ε θ') 0) =
        fun θ' ↦ (-(ψBar / δ)) * directionalChemDeriv2D μ x θ' t + φ x θ' t := by
      ext θ'; rw [(hPoint θ').deriv]; dsimp [g]; ring
    have hi1 : IntervalIntegrable (fun θ' ↦ (-(ψBar / δ)) * directionalChemDeriv2D μ x θ' t)
        volume 0 (2 * Real.pi) := (hg_smooth.continuous.intervalIntegrable _ _).const_mul _
    have hcφ : Continuous (fun θ' ↦ φ x θ' t) :=
      hφ.continuous.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
    rw [hcongr, intervalIntegral.integral_add hi1 (hcφ.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, integral_directionalChemDeriv2D_eq_zero,
      mul_zero, zero_add, totalDensity2D_apply]
  have ht_eps := (hasDerivAt_id (0 : ℝ)).mul_const (deriv (fun s ↦ φ x θ s) t)
  have hadv_eps := ((hasDerivAt_id (0 : ℝ)).mul_const (directionalAdvection2D φ x θ t)).neg
  refine ((ht_eps.sub ((hadv_eps.sub ((hPoint θ).const_mul (1 / 2 : ℝ))).add
    (hInt.const_mul (1 / (4 * Real.pi))))).congr_of_eventuallyEq
    (Eventually.of_forall fun ε ↦ ?_)).congr_deriv (by dsimp [g]; ring)
  dsimp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, id_eq]
  have hdir (θ' : ℝ) : directionalChemDeriv2D (fun y s ↦ cBar + ε * μ y s) x θ' t = ε * g θ' := by
    simp only [directionalChemDeriv2D_apply, partialX₁2D_apply, partialX₂2D_apply,
      deriv_affine, g]; ring
  rw [plankResidual2D_apply]
  simp only [hdir, directionalAdvection2D_apply, deriv_affine, F]; ring
private theorem tendsto_div_zero_of_hasDerivAt {g : ℝ → ℝ} {g' : ℝ}
    (hg0 : g 0 = 0) (hd : HasDerivAt g g' 0) : Tendsto (fun ε ↦ g ε / ε) (𝓝[≠] 0) (𝓝 g') :=
  (hasDerivAt_iff_tendsto_slope_zero.mp hd).congr fun ε ↦ by
    simp only [zero_add, hg0, sub_zero, smul_eq_mul, inv_mul_eq_div]
/-- Smooth perturbations $(\mu, \phi)$ around $(\overline{c}, \overline{\psi})$ satisfy
`IsLinearizedSol2D` iff both nonlinear PDE residuals vanish to first order as $\epsilon \to 0$. -/
theorem isLinearizedSol2D_iff_perturb_slope {d₁ d₂ δ : ℝ} {f : ℝ → ℝ} {cBar ψBar : ℝ}
    {μ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} {φ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ}
    (hδ : 0 < δ) (hf : DifferentiableAt ℝ f cBar) (hss : IsConstSteadyState2D d₂ f cBar ψBar)
    (hμ : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ μ p.1 p.2))
    (hφ : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦ φ p.1 p.2.1 p.2.2)) :
    IsLinearizedSol2D d₁ (linearizedChemRate (2 * Real.pi * ψBar) d₂ f cBar)
        (f cBar) ψBar δ μ φ ↔
      (∀ x t, Tendsto (fun ε ↦ chemResidual2D d₁ d₂ f (fun y s ↦ cBar + ε * μ y s)
        (fun y θ' s ↦ ψBar + ε * φ y θ' s) x t / ε) (𝓝[≠] 0) (𝓝 0)) ∧
      (∀ x θ t, Tendsto (fun ε ↦ plankResidual2D δ (fun y s ↦ cBar + ε * μ y s)
        (fun y θ' s ↦ ψBar + ε * φ y θ' s) x θ t / ε) (𝓝[≠] 0) (𝓝 0)) := by
  rw [isLinearizedSol2D_iff]
  have hc0 (x t) := tendsto_div_zero_of_hasDerivAt (chemResidual2D_perturb_zero hss μ φ x t)
    (hasDerivAt_chemResidual2D_perturb (d₁ := d₁) (d₂ := d₂) (ψBar := ψBar) (μ := μ) hf hφ x t)
  have hp0 (x θ t) := tendsto_div_zero_of_hasDerivAt (plankResidual2D_perturb_zero δ cBar ψBar
    μ φ x θ t) (hasDerivAt_plankResidual2D_perturb (cBar := cBar) (ψBar := ψBar) (μ := μ)
      hδ hφ x θ t)
  exact ⟨fun ⟨_, _, hc, hp⟩ ↦ ⟨fun x t ↦ sub_eq_zero.mpr (hc x t) ▸ hc0 x t,
      fun x θ t ↦ sub_eq_zero.mpr (hp x θ t) ▸ hp0 x θ t⟩,
    fun ⟨hc, hp⟩ ↦ ⟨hμ, hφ, fun x t ↦ sub_eq_zero.mp (tendsto_nhds_unique (hc0 x t) (hc x t)),
      fun x θ t ↦ sub_eq_zero.mp (tendsto_nhds_unique (hp0 x θ t) (hp x θ t))⟩⟩

/-! ### Complexified Wave Vector and Angular Fourier Modes -/

/-- Complexification $\omega = k_1 + i k_2 \in \mathbb{C}$ of a 2D wave vector. -/
noncomputable def complexWaveNumber (k : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (k 0 : ℂ) + Complex.I * (k 1 : ℂ)
theorem complexWaveNumber_def :
    complexWaveNumber = fun k : EuclideanSpace ℝ (Fin 2) ↦ (k 0 : ℂ) + Complex.I * (k 1 : ℂ) := by
  rfl
@[simp] theorem complexWaveNumber_apply (k : EuclideanSpace ℝ (Fin 2)) :
    complexWaveNumber k = (k 0 : ℂ) + Complex.I * (k 1 : ℂ) := by rfl
theorem complexWaveNumber_zero : complexWaveNumber 0 = 0 := by simp
/-- Squared modulus of $\omega = k_1 + i k_2$ equals $\|\vec{k}\|^2$. -/
theorem normSq_complexWaveNumber (k : EuclideanSpace ℝ (Fin 2)) :
    Complex.normSq (complexWaveNumber k) = ‖k‖ ^ 2 := by
  have hre : (complexWaveNumber k).re = k 0 := by simp
  have him : (complexWaveNumber k).im = k 1 := by simp
  rw [Complex.normSq_apply, hre, him, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _), Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]; ring
/-- Exponential identity $\vec{k} \cdot \vec{e}_\theta = \frac{1}{2}(\overline{\omega} e^{i\theta}
+ \omega e^{-i\theta})$. -/
theorem inner_headingVec_eq_complexWaveNumber (k : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    ((inner ℝ k (headingVec θ) : ℝ) : ℂ) =
      (1 / 2 : ℂ) * (starRingEnd ℂ (complexWaveNumber k) * Complex.exp (Complex.I * (θ : ℂ)) +
        complexWaveNumber k * Complex.exp (-Complex.I * (θ : ℂ))) := by
  have hinner : inner ℝ k (headingVec θ) = k 0 * Real.cos θ + k 1 * Real.sin θ := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]
  have hexp_pos : Complex.exp (Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) := by
    rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]; ring
  have hexp_neg : Complex.exp (-Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) := by
    rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [hinner, hexp_pos, hexp_neg, complexWaveNumber_apply]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring_nf; rw [Complex.I_sq]; ring
/-- Angular orthogonality of complex Fourier harmonics $e^{i n \theta}$ over $[0, 2\pi]$. -/
theorem integral_exp_int_mul_two_pi (n : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) =
      if n = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hn : n = 0
  · subst hn; simp [Complex.real_smul]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn,
      integral_exp_mul_complex (mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hn)),
      show Complex.I * (n : ℂ) * ((2 * Real.pi : ℝ) : ℂ) = (n : ℂ) * (2 * ↑Real.pi * Complex.I) by
        push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]; simp
/-- Truncated angular Fourier series $H(t, \theta) = \sum_{n = -N}^{N} h_n(t) e^{i n \theta}$. -/
noncomputable def angularFourierSum (N : ℕ) (h : ℤ → ℝ → ℂ) (t θ : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), h n t * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))
@[simp] theorem angularFourierSum_apply (N : ℕ) (h : ℤ → ℝ → ℂ) (t θ : ℝ) :
    angularFourierSum N h t θ = ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      h n t * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) := by rfl
private theorem intervalIntegrable_fourierTerm (c : ℂ) (m : ℤ) :
    IntervalIntegrable (fun θ : ℝ ↦ c * Complex.exp (Complex.I * (m : ℂ) * (θ : ℂ)))
      volume 0 (2 * Real.pi) := ((Complex.continuous_exp.comp
    (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _).const_mul c
/-- Integrating a truncated angular Fourier series over $[0, 2\pi]$ extracts $2\pi h_0(t)$. -/
theorem integral_angularFourierSum (N : ℕ) (h : ℤ → ℝ → ℂ) (t : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), angularFourierSum N h t θ = (2 * Real.pi : ℂ) * h 0 t := by
  simp only [angularFourierSum_apply]
  rw [intervalIntegral.integral_finsetSum fun n _ ↦ intervalIntegrable_fourierTerm (h n t) n]
  simp_rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_two_pi, mul_ite, mul_zero]
  have hmem : (0 : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by simp
  rw [Finset.sum_ite_eq' _ _ _, ite_eq_left_iff.mpr fun h ↦ absurd hmem h, mul_comm]
/-- Right-hand side of the spatially Fourier-transformed 2D linearized Fokker–Planck equation. -/
noncomputable def fourierModeRHS2D (ψBar δ : ℝ) (k : EuclideanSpace ℝ (Fin 2))
    (H : ℝ → ℂ) (M T : ℂ) (θ : ℝ) : ℂ :=
  Complex.I * ((inner ℝ k (headingVec θ) : ℝ) : ℂ) * H θ - (1 / 2 : ℂ) * H θ -
    ((ψBar : ℂ) * Complex.I / (2 * (δ : ℂ))) * ((inner ℝ k (headingVec θ) : ℝ) : ℂ) * M +
    (1 / (4 * (Real.pi : ℂ))) * T
@[simp] theorem fourierModeRHS2D_apply (ψBar δ : ℝ) (k : EuclideanSpace ℝ (Fin 2))
    (H : ℝ → ℂ) (M T : ℂ) (θ : ℝ) :
    fourierModeRHS2D ψBar δ k H M T θ =
      Complex.I * ((inner ℝ k (headingVec θ) : ℝ) : ℂ) * H θ - (1 / 2 : ℂ) * H θ -
        ((ψBar : ℂ) * Complex.I / (2 * (δ : ℂ))) * ((inner ℝ k (headingVec θ) : ℝ) : ℂ) * M +
        (1 / (4 * (Real.pi : ℂ))) * T := by rfl
private theorem integral_angularFourierSum_shift (N : ℕ) (h : ℤ → ℝ → ℂ) (t : ℝ) (s j : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), angularFourierSum N h t θ *
        Complex.exp (Complex.I * (s : ℂ) * (θ : ℂ)) *
        Complex.exp (-Complex.I * (j : ℂ) * (θ : ℂ)) =
      (2 * (Real.pi : ℂ)) *
        (if j - s ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then h (j - s) t else 0) := by
  have hcongr : (fun θ : ℝ ↦ angularFourierSum N h t θ *
        Complex.exp (Complex.I * (s : ℂ) * (θ : ℂ)) *
        Complex.exp (-Complex.I * (j : ℂ) * (θ : ℂ))) =
      fun θ : ℝ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        h n t * Complex.exp (Complex.I * ((n + s - j : ℤ) : ℂ) * (θ : ℂ)) := by
    ext θ; rw [angularFourierSum_apply, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [mul_assoc, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [hcongr,
    intervalIntegral.integral_finsetSum fun n _ ↦ intervalIntegrable_fourierTerm _ (n + s - j)]
  simp_rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_two_pi]
  have hiff : ∀ n : ℤ, (n + s - j = 0) ↔ n = j - s := fun n ↦ by omega
  simp_rw [hiff, mul_ite, mul_zero, Finset.sum_ite_eq']; split_ifs <;> ring
private theorem integral_exp_shift_two_pi (s j : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (s : ℂ) * (θ : ℂ)) *
        Complex.exp (-Complex.I * (j : ℂ) * (θ : ℂ)) =
      if s - j = 0 then (2 * Real.pi : ℂ) else 0 := by
  rw [show (fun θ : ℝ ↦ Complex.exp (Complex.I * (s : ℂ) * (θ : ℂ)) *
        Complex.exp (-Complex.I * (j : ℂ) * (θ : ℂ))) =
      fun θ : ℝ ↦ Complex.exp (Complex.I * ((s - j : ℤ) : ℂ) * (θ : ℂ)) from
    funext fun θ ↦ by rw [← Complex.exp_add]; congr 1; push_cast; ring]
  exact integral_exp_int_mul_two_pi (s - j)
/-- Projecting `fourierModeRHS2D` onto $\frac{1}{2\pi} e^{-i j \theta}$ yields the coupled angular
mode ODE hierarchy for $j = 0$, $j = 1$, $j = -1$, and $|j| > 1$ with truncated boundary modes. -/
theorem integral_fourierModeRHS2D_mode (N : ℕ) (ψBar δ : ℝ) (k : EuclideanSpace ℝ (Fin 2))
    (h : ℤ → ℝ → ℂ) (M : ℂ) (t : ℝ) (j : ℤ) :
    (1 / (2 * (Real.pi : ℂ))) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        fourierModeRHS2D ψBar δ k (angularFourierSum N h t) M
          ((2 * (Real.pi : ℂ)) * h 0 t) θ * Complex.exp (-Complex.I * (j : ℂ) * (θ : ℂ)) =
      (Complex.I / 2) * (starRingEnd ℂ (complexWaveNumber k) *
          (if j - 1 ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then h (j - 1) t else 0) +
        complexWaveNumber k *
          (if j + 1 ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then h (j + 1) t else 0)) -
      (if j = 0 then 0 else (1 / 2 : ℂ) *
        (if j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then h j t else 0)) -
      (if j = 1 then
        ((ψBar : ℂ) * Complex.I * starRingEnd ℂ (complexWaveNumber k) / (4 * (δ : ℂ))) * M
      else if j = -1 then
        ((ψBar : ℂ) * Complex.I * complexWaveNumber k / (4 * (δ : ℂ))) * M else 0) := by
  let w := complexWaveNumber k; let wBar := starRingEnd ℂ w; let S := angularFourierSum N h t
  let ep : ℤ → ℝ → ℂ := fun s θ ↦ Complex.exp (Complex.I * (s : ℂ) * (θ : ℂ))
  let ej : ℝ → ℂ := fun θ ↦ Complex.exp (-Complex.I * (j : ℂ) * (θ : ℂ))
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hdecomp : (fun θ : ℝ ↦ fourierModeRHS2D ψBar δ k (angularFourierSum N h t) M
        ((2 * (Real.pi : ℂ)) * h 0 t) θ * Complex.exp (-Complex.I * (j : ℂ) * (θ : ℂ))) =
      fun θ : ℝ ↦ ((Complex.I / 2 * wBar) * (S θ * ep 1 θ * ej θ) +
          (Complex.I / 2 * w) * (S θ * ep (-1) θ * ej θ) - (1 / 2 : ℂ) * (S θ * ep 0 θ * ej θ)) +
        (-((ψBar : ℂ) * Complex.I * wBar * M / (4 * (δ : ℂ))) * (ep 1 θ * ej θ) -
          ((ψBar : ℂ) * Complex.I * w * M / (4 * (δ : ℂ))) * (ep (-1) θ * ej θ) +
          ((1 / 2 : ℂ) * h 0 t) * (ep 0 θ * ej θ)) := by
    ext θ; rw [fourierModeRHS2D_apply, inner_headingVec_eq_complexWaveNumber]
    dsimp only [S, ep, ej, w, wBar]
    simp only [Int.cast_one, Int.cast_neg, Int.cast_zero, mul_one, mul_zero, zero_mul,
      Complex.exp_zero, neg_mul]; field_simp [hpi]; ring
  rw [hdecomp]; have hcontS : Continuous S := by
    rw [show S = fun θ : ℝ ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      h n t * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) from
      funext (angularFourierSum_apply _ _ _)]
    refine Finset.induction_on (Finset.Icc (-(N : ℤ)) (N : ℤ)) (by simpa using continuous_const)
      fun n s hns ih ↦ ?_
    simp_rw [Finset.sum_insert hns]; exact (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).add ih
  have hexpC (a : ℂ) : Continuous (fun θ : ℝ ↦ Complex.exp (a * (θ : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have iS (s : ℤ) (c : ℂ) :
      IntervalIntegrable (fun θ ↦ c * (S θ * ep s θ * ej θ)) volume 0 (2 * Real.pi) :=
    (((hcontS.mul (hexpC _)).mul (hexpC _)).intervalIntegrable _ _).const_mul c
  have iE (s : ℤ) (c : ℂ) :
      IntervalIntegrable (fun θ ↦ c * (ep s θ * ej θ)) volume 0 (2 * Real.pi) :=
    (((hexpC _).mul (hexpC _)).intervalIntegrable _ _).const_mul c
  rw [intervalIntegral.integral_add (((iS 1 _).add (iS (-1) _)).sub (iS 0 _))
      (((iE 1 _).sub (iE (-1) _)).add (iE 0 _)),
    intervalIntegral.integral_sub ((iS 1 _).add (iS (-1) _)) (iS 0 _),
    intervalIntegral.integral_add (iS 1 _) (iS (-1) _),
    intervalIntegral.integral_add ((iE 1 _).sub (iE (-1) _)) (iE 0 _),
    intervalIntegral.integral_sub (iE 1 _) (iE (-1) _)]
  simp only [intervalIntegral.integral_const_mul]; dsimp [S, ep, ej]
  rw [integral_angularFourierSum_shift N h t 1 j, integral_angularFourierSum_shift N h t (-1) j,
    integral_angularFourierSum_shift N h t 0 j, integral_exp_shift_two_pi 1 j,
    integral_exp_shift_two_pi (-1) j, integral_exp_shift_two_pi 0 j]
  simp only [sub_neg_eq_add, sub_zero, zero_sub]
  have hj0_mem : (0 : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by simp
  by_cases hj0 : j = 0
  · subst hj0
    have h1 : (1 - (0 : ℤ)) ≠ 0 ∧ (-1 - (0 : ℤ)) ≠ 0 ∧ (0 : ℤ) ≠ 1 ∧ (0 : ℤ) ≠ -1 := by omega
    simp only [hj0_mem, h1, neg_zero, zero_add, ite_true, ite_false]
    field_simp [hpi]; dsimp [w, wBar]; ring
  · by_cases hj1 : j = 1
    · subst hj1; have h1 : (-1 - (1 : ℤ)) ≠ 0 ∧ (-(1 : ℤ)) ≠ 0 := by omega
      simp only [hj0, h1, sub_self, hj0_mem, ite_true, ite_false]
      field_simp [hpi]; dsimp [w, wBar]; ring
    · by_cases hjm1 : j = -1
      · subst hjm1
        have h1 : (1 - (-1 : ℤ)) ≠ 0 ∧ (-(-1 : ℤ)) ≠ 0 ∧ (-1 + 1 : ℤ) = 0 := by omega
        simp only [hj0, hj1, h1, sub_self, hj0_mem, ite_true, ite_false]
        field_simp [hpi]; dsimp [w, wBar]; ring
      · have h1 : (1 - j : ℤ) ≠ 0 ∧ (-1 - j : ℤ) ≠ 0 ∧ (-j : ℤ) ≠ 0 := by omega
        simp only [hj0, hj1, hjm1, h1, ite_false, mul_zero, sub_zero, add_zero]
        field_simp [hpi]; dsimp [w, wBar]; ring

/-! ### Truncated Stability Matrix, Rotational Invariance, and Zero-Wavevector Spectrum -/

/-- Slot map on `Fin (2 * N + 2)` sending $0 \le \mathrm{idx} \le N$ to `some (idx - N)`,
$N + 1$ to `none`, and $N + 2 \le \mathrm{idx}$ to `some (idx - N - 1)`. -/
def fourierSlot2D (N : ℕ) (idx : Fin (2 * N + 2)) : Option ℤ :=
  if idx.val ≤ N then some ((idx.val : ℤ) - (N : ℤ))
  else if idx.val = N + 1 then none else some ((idx.val : ℤ) - (N : ℤ) - 1)
@[simp] theorem fourierSlot2D_apply (N : ℕ) (idx : Fin (2 * N + 2)) : fourierSlot2D N idx =
    if idx.val ≤ N then some ((idx.val : ℤ) - (N : ℤ))
    else if idx.val = N + 1 then none else some ((idx.val : ℤ) - (N : ℤ) - 1) := by rfl
private theorem fourierSlot2D_injective (N : ℕ) : Function.Injective (fourierSlot2D N) := by
  intro i j hij; ext
  simp only [fourierSlot2D_apply] at hij; split_ifs at hij <;> simp_all <;> omega
private theorem fourierSlot2D_mem_Icc {N : ℕ} {idx : Fin (2 * N + 2)} {m : ℤ}
    (h : fourierSlot2D N idx = some m) : m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
  simp only [fourierSlot2D_apply] at h; rw [Finset.mem_Icc]; split_ifs at h <;> simp_all <;> omega
private theorem exists_fourierSlot2D_eq_some {N : ℕ} {m : ℤ}
    (hm : m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)) :
    ∃ idx : Fin (2 * N + 2), fourierSlot2D N idx = some m := by
  rw [Finset.mem_Icc] at hm; by_cases hm0 : m ≤ 0
  · refine ⟨⟨(m + (N : ℤ)).toNat, by omega⟩, ?_⟩
    rw [fourierSlot2D_apply]; simp only; split_ifs <;> [ (congr 1; omega); omega; omega ]
  · refine ⟨⟨(m + (N : ℤ) + 1).toNat, by omega⟩, ?_⟩
    rw [fourierSlot2D_apply]; simp only; split_ifs <;> [ omega; omega; (congr 1; omega) ]
/-- Entry of the 2D Fourier stability matrix indexed by row/column slot values in `Option ℤ`. -/
noncomputable def fourierEntry2D (d₁ d₃ fBar ψBar δ : ℝ)
    (k : EuclideanSpace ℝ (Fin 2)) (si sj : Option ℤ) : ℂ :=
  let w := complexWaveNumber k; let wBar := starRingEnd ℂ w
  match si, sj with
  | none, none => ((d₃ - d₁ * ‖k‖ ^ 2 : ℝ) : ℂ)
  | none, some n => if n = 0 then ((2 * Real.pi * fBar : ℝ) : ℂ) else 0
  | some m, none => if m = 1 then -((ψBar : ℂ) * Complex.I * wBar / (4 * (δ : ℂ)))
    else if m = -1 then -((ψBar : ℂ) * Complex.I * w / (4 * (δ : ℂ))) else 0
  | some m, some n => if n = m - 1 then (Complex.I / 2) * wBar
    else if n = m + 1 then (Complex.I / 2) * w
    else if n = m then (if m = 0 then 0 else -(1 / 2 : ℂ)) else 0
/-- Truncated $(2N + 2) \times (2N + 2)$ linear stability matrix ordered along
$\{h_{-N}, \dots, h_{-1}, h_0, M, h_1, \dots, h_N\}$. -/
noncomputable def fourierMatrix2D (N : ℕ) (d₁ d₃ fBar ψBar δ : ℝ)
    (k : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin (2 * N + 2)) (Fin (2 * N + 2)) ℂ :=
  Matrix.of fun i j ↦ fourierEntry2D d₁ d₃ fBar ψBar δ k (fourierSlot2D N i) (fourierSlot2D N j)
theorem fourierMatrix2D_def (N : ℕ) (d₁ d₃ fBar ψBar δ : ℝ) (k : EuclideanSpace ℝ (Fin 2)) :
    fourierMatrix2D N d₁ d₃ fBar ψBar δ k = Matrix.of fun i j ↦
      fourierEntry2D d₁ d₃ fBar ψBar δ k (fourierSlot2D N i) (fourierSlot2D N j) := by rfl
/-- Truncated $(2N + 2)$-component Fourier state vector. -/
def fourierStateVec2D (N : ℕ) (h : ℤ → ℂ) (M : ℂ) (idx : Fin (2 * N + 2)) : ℂ :=
  match fourierSlot2D N idx with | none => M | some m => h m
@[simp] theorem fourierStateVec2D_apply (N : ℕ) (h : ℤ → ℂ) (M : ℂ) (idx : Fin (2 * N + 2)) :
    fourierStateVec2D N h M idx =
      match fourierSlot2D N idx with | none => M | some m => h m := by rfl
/-- Action of `fourierMatrix2D` on `fourierStateVec2D` at the chemical mode index $N + 1$. -/
theorem fourierMatrix2D_mulVec_chem (N : ℕ) (d₁ d₃ fBar ψBar δ : ℝ)
    (k : EuclideanSpace ℝ (Fin 2)) (h : ℤ → ℂ) (M : ℂ) :
    (fourierMatrix2D N d₁ d₃ fBar ψBar δ k *ᵥ fourierStateVec2D N h M) ⟨N + 1, by omega⟩ =
      ((d₃ - d₁ * ‖k‖ ^ 2 : ℝ) : ℂ) * M + ((2 * Real.pi * fBar : ℝ) : ℂ) * h 0 := by
  let idxM : Fin (2 * N + 2) := ⟨N + 1, by omega⟩; let idx0 : Fin (2 * N + 2) := ⟨N, by omega⟩
  have hslotM : fourierSlot2D N idxM = none := by simp [idxM]
  have hslot0 : fourierSlot2D N idx0 = some 0 := by simp [idx0]
  have hne : idx0 ≠ idxM := fun heq ↦ by rw [heq, hslotM] at hslot0; cases hslot0
  change (fourierMatrix2D N d₁ d₃ fBar ψBar δ k *ᵥ fourierStateVec2D N h M) idxM = _
  rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ idxM),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ idx0⟩)]
  have hrest : ∑ j ∈ (Finset.univ.erase idxM).erase idx0,
      fourierMatrix2D N d₁ d₃ fBar ψBar δ k idxM j * fourierStateVec2D N h M j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_; rw [Finset.mem_erase, Finset.mem_erase] at hj
    rw [fourierMatrix2D_def, Matrix.of_apply]; dsimp only [fourierEntry2D]; rw [hslotM]
    cases hsj : fourierSlot2D N j with
    | none => exact absurd (fourierSlot2D_injective N (hsj.trans hslotM.symm)) hj.2.1
    | some n =>
      have hn0 : n ≠ 0 := fun hn ↦ hj.1 (fourierSlot2D_injective N (by rw [hsj, hn, hslot0]))
      dsimp only; rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hn0, zero_mul]
  rw [hrest, add_zero, fourierMatrix2D_def, Matrix.of_apply, Matrix.of_apply,
    fourierStateVec2D_apply, fourierStateVec2D_apply, hslotM, hslot0]
  dsimp only [fourierEntry2D]; rw [ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc]
/-- Action of `fourierMatrix2D` on `fourierStateVec2D` at any angular harmonic slot `some m`. -/
theorem fourierMatrix2D_mulVec_mode (N : ℕ) (d₁ d₃ fBar ψBar δ : ℝ)
    (k : EuclideanSpace ℝ (Fin 2)) (h : ℤ → ℂ) (M : ℂ)
    {idx : Fin (2 * N + 2)} {m : ℤ} (hm : fourierSlot2D N idx = some m) :
    (fourierMatrix2D N d₁ d₃ fBar ψBar δ k *ᵥ fourierStateVec2D N h M) idx =
      (1 / (2 * (Real.pi : ℂ))) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        fourierModeRHS2D ψBar δ k (angularFourierSum N (fun n _ ↦ h n) 0) M
          ((2 * (Real.pi : ℂ)) * h 0) θ * Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)) := by
  rw [integral_fourierModeRHS2D_mode]
  have hm_mem : m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := fourierSlot2D_mem_Icc hm
  rw [ite_eq_left_iff.mpr fun hc ↦ absurd hm_mem hc]
  let idxM : Fin (2 * N + 2) := ⟨N + 1, by omega⟩
  have hslotM : fourierSlot2D N idxM = none := by simp [idxM]
  have hsome_of_erase : ∀ j ∈ Finset.univ.erase idxM,
      fourierSlot2D N j = some ((fourierSlot2D N j).getD 0) := fun j hj ↦ by
    rw [Finset.mem_erase] at hj; cases hsj : fourierSlot2D N j with
    | none => exact absurd (fourierSlot2D_injective N (hsj.trans hslotM.symm)) hj.1
    | some _ => rfl
  rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ idxM)]
  have hMterm : fourierMatrix2D N d₁ d₃ fBar ψBar δ k idx idxM *
      fourierStateVec2D N h M idxM = -(if m = 1 then
          ((ψBar : ℂ) * Complex.I * starRingEnd ℂ (complexWaveNumber k) / (4 * (δ : ℂ))) * M
        else if m = -1 then
          ((ψBar : ℂ) * Complex.I * complexWaveNumber k / (4 * (δ : ℂ))) * M else 0) := by
    rw [fourierMatrix2D_def, Matrix.of_apply, fourierStateVec2D_apply]
    dsimp only [fourierEntry2D]; rw [hm, hslotM]; dsimp only; split_ifs <;> ring
  have hsum_modes : ∑ j ∈ Finset.univ.erase idxM,
      fourierMatrix2D N d₁ d₃ fBar ψBar δ k idx j * fourierStateVec2D N h M j =
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (if n = m - 1 then (Complex.I / 2) * starRingEnd ℂ (complexWaveNumber k)
          else if n = m + 1 then (Complex.I / 2) * complexWaveNumber k
          else if n = m then (if m = 0 then 0 else -(1 / 2 : ℂ)) else 0) * h n := by
    refine Finset.sum_bij (fun j _ ↦ (fourierSlot2D N j).getD 0)
      (fun j hj ↦ fourierSlot2D_mem_Icc (hsome_of_erase j hj))
      (fun j₁ hj₁ j₂ hj₂ heq ↦ fourierSlot2D_injective N
        ((hsome_of_erase j₁ hj₁).trans (heq ▸ (hsome_of_erase j₂ hj₂).symm))) ?_ ?_
    · intro n hn; obtain ⟨j, hj⟩ := exists_fourierSlot2D_eq_some hn
      have hjM : j ≠ idxM := fun heq ↦ by rw [heq, hslotM] at hj; cases hj
      exact ⟨j, Finset.mem_erase.mpr ⟨hjM, Finset.mem_univ j⟩, by rw [hj, Option.getD_some]⟩
    · intro j hj; rw [fourierMatrix2D_def, Matrix.of_apply, fourierStateVec2D_apply]
      dsimp only [fourierEntry2D]; conv_lhs => rw [hm, hsome_of_erase j hj]
  have hsplit (n : ℤ) : (if n = m - 1 then (Complex.I / 2) * starRingEnd ℂ (complexWaveNumber k)
      else if n = m + 1 then (Complex.I / 2) * complexWaveNumber k
      else if n = m then (if m = 0 then 0 else -(1 / 2 : ℂ)) else 0) * h n =
      (if n = m - 1 then (Complex.I / 2) * starRingEnd ℂ (complexWaveNumber k) * h n else 0) +
      (if n = m + 1 then (Complex.I / 2) * complexWaveNumber k * h n else 0) +
      (if n = m then (if m = 0 then 0 else -(1 / 2 : ℂ)) * h n else 0) := by
    split_ifs <;> try omega
    all_goals ring
  rw [hMterm, hsum_modes]; simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
  rw [ite_eq_left_iff.mpr fun hc ↦ absurd hm_mem hc]; split_ifs <;> ring
/-- Largest real part $R_N(\vec{k})$ among eigenvalues of `fourierMatrix2D`. -/
noncomputable def maxRealRoot2D (N : ℕ) (d₁ d₃ fBar ψBar δ : ℝ)
    (k : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sSup (Complex.re '' {z : ℂ | (fourierMatrix2D N d₁ d₃ fBar ψBar δ k).charpoly.eval z = 0})
@[simp] theorem maxRealRoot2D_apply (N : ℕ) (d₁ d₃ fBar ψBar δ : ℝ)
    (k : EuclideanSpace ℝ (Fin 2)) : maxRealRoot2D N d₁ d₃ fBar ψBar δ k =
    sSup (Complex.re '' {z : ℂ | (fourierMatrix2D N d₁ d₃ fBar ψBar δ k).charpoly.eval z = 0}) := by
  rfl
/-- Characteristic polynomial root set of `fourierMatrix2D` is nonempty. -/
theorem charpoly_fourierMatrix2D_roots_nonempty (N : ℕ) (d₁ d₃ fBar ψBar δ : ℝ)
    (k : EuclideanSpace ℝ (Fin 2)) :
    {z : ℂ | (fourierMatrix2D N d₁ d₃ fBar ψBar δ k).charpoly.eval z = 0}.Nonempty := by
  have hdeg : 0 < (fourierMatrix2D N d₁ d₃ fBar ψBar δ k).charpoly.degree := by
    rw [Matrix.charpoly_degree_eq_dim, Fintype.card_fin]; exact Nat.cast_pos.mpr (by omega)
  obtain ⟨z, hz⟩ := Complex.exists_root hdeg; exact ⟨z, hz⟩
/-- Characteristic polynomial root set of `fourierMatrix2D` is finite. -/
theorem charpoly_fourierMatrix2D_roots_finite (N : ℕ) (d₁ d₃ fBar ψBar δ : ℝ)
    (k : EuclideanSpace ℝ (Fin 2)) :
    {z : ℂ | (fourierMatrix2D N d₁ d₃ fBar ψBar δ k).charpoly.eval z = 0}.Finite :=
  (fourierMatrix2D N d₁ d₃ fBar ψBar δ k).charpoly.roots.toFinset.finite_toSet.subset
    fun _ hz ↦ Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mpr hz))
/-- Diagonal angular phase-rotation vector scaling mode $h_m$ by $u^m$ and $M$ by $1$. -/
noncomputable def fourierRotationDiag2D (N : ℕ) (u : ℂ) (idx : Fin (2 * N + 2)) : ℂ :=
  match fourierSlot2D N idx with | none => 1 | some m => u ^ m
/-- Explicit diagonal intertwining identity $A_N(\vec{k}) D(u) = D(u) A_N(\vec{k}')$. -/
theorem fourierMatrix2D_mul_diagonal_rotation (N : ℕ) (d₁ d₃ fBar ψBar δ : ℝ)
    {k k' : EuclideanSpace ℝ (Fin 2)} {u : ℂ} (hnorm : ‖k‖ = ‖k'‖) (hu_ne : u ≠ 0)
    (hw : complexWaveNumber k' = u * complexWaveNumber k) (hconj : starRingEnd ℂ u = u⁻¹) :
    fourierMatrix2D N d₁ d₃ fBar ψBar δ k * Matrix.diagonal (fourierRotationDiag2D N u) =
      Matrix.diagonal (fourierRotationDiag2D N u) * fourierMatrix2D N d₁ d₃ fBar ψBar δ k' := by
  have hwBar : starRingEnd ℂ (complexWaveNumber k') =
      u⁻¹ * starRingEnd ℂ (complexWaveNumber k) := by rw [hw, map_mul, hconj]
  ext i j; rw [Matrix.mul_diagonal, Matrix.diagonal_mul, fourierMatrix2D_def, fourierMatrix2D_def,
    Matrix.of_apply, Matrix.of_apply]; dsimp only [fourierRotationDiag2D, fourierEntry2D]
  cases fourierSlot2D N i with
  | none =>
    cases fourierSlot2D N j with
    | none => dsimp only; rw [hnorm]; ring
    | some n =>
      dsimp only
      by_cases hn : n = 0
      · subst hn; simp
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn]; ring
  | some m =>
    cases fourierSlot2D N j with
    | none =>
      dsimp only; rw [hwBar, hw]
      by_cases hm1 : m = 1
      · subst hm1; simp only [ite_true, zpow_one]; field_simp [hu_ne]
      · by_cases hmm1 : m = -1
        · subst hmm1; norm_num; field_simp [hu_ne]
        · simp only [hm1, hmm1, ite_false]; ring
    | some n =>
      dsimp only; rw [hwBar, hw]
      by_cases h1 : n = m - 1
      · subst h1; simp only [ite_true, zpow_sub₀ hu_ne, zpow_one]; field_simp [hu_ne]
      · by_cases h2 : n = m + 1
        · subst h2; simp only [h1, ite_false, ite_true, zpow_add₀ hu_ne, zpow_one]; ring
        · by_cases h3 : n = m
          · subst h3; simp only [h1, h2, ite_false, ite_true]; split_ifs <;> ring
          · simp only [h1, h2, h3, ite_false]; ring
/-- Rotational invariance of the characteristic polynomial of `fourierMatrix2D`. -/
theorem charpoly_fourierMatrix2D_of_norm_eq (N : ℕ) (d₁ d₃ fBar ψBar δ : ℝ)
    {k k' : EuclideanSpace ℝ (Fin 2)} (hnorm : ‖k‖ = ‖k'‖) :
    (fourierMatrix2D N d₁ d₃ fBar ψBar δ k).charpoly =
      (fourierMatrix2D N d₁ d₃ fBar ψBar δ k').charpoly := by
  by_cases hk0 : k = 0
  · rw [hk0, norm_eq_zero.mp (by rw [← hnorm, hk0, norm_zero] : ‖k'‖ = 0)]
  · have hnsq_pos : 0 < Complex.normSq (complexWaveNumber k) := by
      rw [normSq_complexWaveNumber]; exact sq_pos_of_pos (norm_pos_iff.mpr hk0)
    have hw_ne : complexWaveNumber k ≠ 0 := Complex.normSq_pos.mp hnsq_pos
    have hnsq_eq : Complex.normSq (complexWaveNumber k') =
        Complex.normSq (complexWaveNumber k) := by
      rw [normSq_complexWaveNumber, normSq_complexWaveNumber, hnorm]
    let u : ℂ := complexWaveNumber k' / complexWaveNumber k
    have hu_ne : u ≠ 0 := div_ne_zero (Complex.normSq_pos.mp (hnsq_eq.symm ▸ hnsq_pos)) hw_ne
    have hconj : starRingEnd ℂ u = u⁻¹ := mul_left_cancel₀ hu_ne (by
      rw [Complex.mul_conj, Complex.normSq_div, hnsq_eq, div_self hnsq_pos.ne',
        Complex.ofReal_one, mul_inv_cancel₀ hu_ne])
    have hPdet : (Matrix.diagonal (fourierRotationDiag2D N u)).det ≠ 0 := by
      rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff]; intro idx _
      dsimp only [fourierRotationDiag2D]; cases fourierSlot2D N idx with
      | none => exact one_ne_zero | some m => exact zpow_ne_zero m hu_ne
    exact Matrix.charpoly_eq_of_mul_eq_mul hPdet
      (fourierMatrix2D_mul_diagonal_rotation N d₁ d₃ fBar ψBar δ hnorm hu_ne
        (div_mul_cancel₀ _ hw_ne).symm hconj)
/-- Rotational invariance of $R_N(\vec{k})$ for wave vectors of equal norm. -/
theorem maxRealRoot2D_of_norm_eq (N : ℕ) (d₁ d₃ fBar ψBar δ : ℝ)
    {k k' : EuclideanSpace ℝ (Fin 2)} (hnorm : ‖k‖ = ‖k'‖) :
    maxRealRoot2D N d₁ d₃ fBar ψBar δ k = maxRealRoot2D N d₁ d₃ fBar ψBar δ k' := by
  simp only [maxRealRoot2D_apply, charpoly_fourierMatrix2D_of_norm_eq N d₁ d₃ fBar ψBar δ hnorm]
/-- Radial reduction $R_N(\vec{k}) = R_N(\|\vec{k}\|, 0)$ onto the horizontal wave-vector axis. -/
theorem maxRealRoot2D_eq_radial (N : ℕ) (d₁ d₃ fBar ψBar δ : ℝ) (k : EuclideanSpace ℝ (Fin 2)) :
    maxRealRoot2D N d₁ d₃ fBar ψBar δ k = maxRealRoot2D N d₁ d₃ fBar ψBar δ (point2D ‖k‖ 0) := by
  refine maxRealRoot2D_of_norm_eq N d₁ d₃ fBar ψBar δ ?_
  symm; rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
/-- Exact characteristic polynomial of `fourierMatrix2D` at zero wave vector. -/
theorem charpoly_fourierMatrix2D_zero (N : ℕ) (d₁ d₃ fBar ψBar δ : ℝ) :
    (fourierMatrix2D N d₁ d₃ fBar ψBar δ 0).charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C (d₃ : ℂ)) *
        (Polynomial.X + Polynomial.C (1 / 2 : ℂ)) ^ (2 * N) := by
  let A := fourierMatrix2D N d₁ d₃ fBar ψBar δ 0
  have htri : Aᵀ.IsUpperTriangular := fun i j hij ↦ by
    have hlt : j.val < i.val := hij; change fourierMatrix2D N d₁ d₃ fBar ψBar δ 0 j i = 0
    rw [fourierMatrix2D_def, Matrix.of_apply]; dsimp only [fourierEntry2D]
    rw [complexWaveNumber_zero, map_zero]; simp only [fourierSlot2D_apply]
    split_ifs <;> simp_all <;> omega
  rw [← Matrix.charpoly_transpose A, Matrix.charpoly_of_isUpperTriangular Aᵀ htri]
  let idx0 : Fin (2 * N + 2) := ⟨N, by omega⟩; let idxM : Fin (2 * N + 2) := ⟨N + 1, by omega⟩
  have hslot0 : fourierSlot2D N idx0 = some 0 := by simp [idx0]
  have hslotM : fourierSlot2D N idxM = none := by simp [idxM]
  have hne : idx0 ≠ idxM := fun heq ↦ by rw [heq, hslotM] at hslot0; cases hslot0
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ idx0),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ idxM⟩)]
  have hdiag0 : Aᵀ idx0 idx0 = 0 := by
    change fourierMatrix2D N d₁ d₃ fBar ψBar δ 0 idx0 idx0 = 0
    rw [fourierMatrix2D_def, Matrix.of_apply]; simp [fourierEntry2D, idx0]
  have hdiagM : Aᵀ idxM idxM = (d₃ : ℂ) := by
    change fourierMatrix2D N d₁ d₃ fBar ψBar δ 0 idxM idxM = (d₃ : ℂ)
    rw [fourierMatrix2D_def, Matrix.of_apply]; simp [fourierEntry2D, idxM]
  have hrest : ∀ idx ∈ (Finset.univ.erase idx0).erase idxM,
      Polynomial.X - Polynomial.C (Aᵀ idx idx) = Polynomial.X + Polynomial.C (1 / 2 : ℂ) := by
    intro idx hidx; rw [Finset.mem_erase, Finset.mem_erase] at hidx
    have hval : Aᵀ idx idx = -(1 / 2 : ℂ) := by
      change fourierMatrix2D N d₁ d₃ fBar ψBar δ 0 idx idx = -(1 / 2 : ℂ)
      rw [fourierMatrix2D_def, Matrix.of_apply]; dsimp only [fourierEntry2D]
      cases hs : fourierSlot2D N idx with
      | none => exact absurd (fourierSlot2D_injective N (hs.trans hslotM.symm)) hidx.1
      | some m =>
        have hm : m ≠ 0 ∧ m ≠ m - 1 ∧ m ≠ m + 1 :=
          ⟨fun hm ↦ hidx.2.1 (fourierSlot2D_injective N (by rw [hs, hm, hslot0])),
            by omega, by omega⟩
        simp only [hm, ite_false, ite_true]
    rw [hval, map_neg, sub_neg_eq_add]
  rw [Finset.prod_congr rfl hrest, Finset.prod_const]
  have hcard : ((Finset.univ.erase idx0).erase idxM).card = 2 * N := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ idxM⟩),
      Finset.card_erase_of_mem (Finset.mem_univ idx0), Finset.card_fin]; omega
  rw [hcard, hdiag0, hdiagM, map_zero, sub_zero, mul_assoc]
/-- Exact maximum real eigenvalue part $R_N(\vec{0}) = \max(0, d_3)$ at zero wave vector. -/
theorem maxRealRoot2D_zero (N : ℕ) (d₁ d₃ fBar ψBar δ : ℝ) :
    maxRealRoot2D N d₁ d₃ fBar ψBar δ 0 = max 0 d₃ := by
  rw [maxRealRoot2D_apply, charpoly_fourierMatrix2D_zero]; by_cases hN : N = 0
  · subst hN; have hset : {z : ℂ | (Polynomial.X * (Polynomial.X - Polynomial.C (d₃ : ℂ)) *
        (Polynomial.X + Polynomial.C (1 / 2 : ℂ)) ^ (2 * 0)).eval z = 0} =
        {(0 : ℂ), (d₃ : ℂ)} := by ext z; simp [sub_eq_zero]
    rw [hset, Set.image_pair, Complex.zero_re, Complex.ofReal_re, csSup_pair]
  · have h2N : 2 * N ≠ 0 := by omega
    have hset : {z : ℂ | (Polynomial.X * (Polynomial.X - Polynomial.C (d₃ : ℂ)) *
        (Polynomial.X + Polynomial.C (1 / 2 : ℂ)) ^ (2 * N)).eval z = 0} =
        {(0 : ℂ), (d₃ : ℂ), -(1 / 2 : ℂ)} := by
      ext z; change (Polynomial.X * (Polynomial.X - Polynomial.C (d₃ : ℂ)) *
        (Polynomial.X + Polynomial.C (1 / 2 : ℂ)) ^ (2 * N)).eval z = 0 ↔
        z ∈ ({(0 : ℂ), (d₃ : ℂ), -(1 / 2 : ℂ)} : Set ℂ)
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_C, mul_eq_zero,
        pow_eq_zero_iff h2N, sub_eq_zero, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.elim Or.inl (Or.inr ∘ Or.inl))
          (Or.inr ∘ Or.inr ∘ eq_neg_of_add_eq_zero_left),
        fun h ↦ h.elim (Or.inl ∘ Or.inl)
          (fun h1 ↦ h1.elim (Or.inl ∘ Or.inr) fun hz ↦ Or.inr (by rw [hz]; ring))⟩
    rw [hset, show Complex.re '' {(0 : ℂ), (d₃ : ℂ), -(1 / 2 : ℂ)} =
        insert (0 : ℝ) {d₃, -(1 / 2 : ℝ)} by ext r; simp,
      csSup_insert ((Set.finite_singleton _).insert _).bddAbove (Set.insert_nonempty _ _),
      csSup_pair]
    change max 0 (max d₃ (-(1 / 2 : ℝ))) = max 0 d₃
    rw [max_comm d₃ (-(1 / 2 : ℝ)), ← max_assoc, max_eq_left (by norm_num : -(1 / 2 : ℝ) ≤ 0)]

end Papers.arxiv_2009_03221

end
