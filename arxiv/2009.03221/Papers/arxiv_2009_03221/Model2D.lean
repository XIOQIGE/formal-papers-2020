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

public import Papers.arxiv_2009_03221.Defs
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Two-Dimensional Run-and-Tumble Model Equivalence, Periodic Calculus, and Mass Conservation

This module formalizes the dimensional two-dimensional continuum run-and-tumble autochemotaxis PDE
system, its exact equivalence with the non-dimensional system under uniform turning kernel
$T(\theta, \theta') = 1 / (2\pi)$, periodic 2D spatial integration identities, differentiation
under the 2D spatial integral, and conservation of total Eulerian plankton mass on
$D = [0, \ell] \times [0, \ell]$, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2009_03221.IsSol2DDim`, `Papers.arxiv_2009_03221.rescaleField2D`,
  `Papers.arxiv_2009_03221.rescaleAngularField2D`,
  `Papers.arxiv_2009_03221.isSol2DDim_iff_isSol2D`: dimensional 2D Fokker–Planck /
  reaction-diffusion system and its exact equivalence with `IsSol2D`.
- `Papers.arxiv_2009_03221.norm_particleStep2D_sub`: Euclidean displacement length $|\Delta t|$
  of a single 2D Lagrangian particle update step.
- `Papers.arxiv_2009_03221.continuous_spatialLaplacian2D`,
  `Papers.arxiv_2009_03221.integral_spatialLaplacian2D_eq_zero`,
  `Papers.arxiv_2009_03221.totalChemical2D_linear_add`,
  `Papers.arxiv_2009_03221.hasDerivAt_totalChemical2D`: continuity and vanishing periodic integral
  of the 2D Laplacian, linearity of `totalChemical2D`, and differentiation under the 2D spatial
  integral.
- `Papers.arxiv_2009_03221.IsSpatiallyPeriodicAngular2D`,
  `Papers.arxiv_2009_03221.totalPlankton2D`,
  `Papers.arxiv_2009_03221.contDiff_totalDensity2D`,
  `Papers.arxiv_2009_03221.partialT2D_totalDensity2D_of_isSol2D`,
  `Papers.arxiv_2009_03221.hasDerivAt_totalPlankton2D_eq_zero`,
  `Papers.arxiv_2009_03221.totalPlankton2D_eq`: 2D continuum continuity equation and conservation
  of total Eulerian plankton mass on $[0, \ell] \times [0, \ell]$.

## Source correspondence

- `ARXIV_MS.tex` (`arXiv:2009.03221v2`), Section 3.1 (Eqs. (4)–(6), (7a)–(7c)) and Section 5.2
  (Eqs. (35), (37)).
-/

public section

namespace Papers.arxiv_2009_03221

open Filter MeasureTheory Topology
open scoped ContDiff

/-! ### Dimensional 2D Continuum Model and Non-Dimensionalization Equivalence -/

/-- Classical solution of the dimensional 2D continuum run-and-tumble autochemotaxis system with
chemical diffusion $\kappa$, decay $\beta$, swimming speed $v$, tumbling rate $\lambda_0$,
gradient sensitivity $\delta$, turning kernel $T(\theta, \theta')$, and deposition function $f$. -/
def IsSol2DDim (κ β v lam₀ δ : ℝ) (T : ℝ → ℝ → ℝ) (f : ℝ → ℝ)
    (c : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ c p.1 p.2) ∧
    ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦ ψ p.1 p.2.1 p.2.2) ∧
    (∀ x t, partialT2D c x t =
      κ * spatialLaplacian2D c x t - β * c x t + f (c x t) * totalDensity2D ψ x t) ∧
    (∀ x θ t, deriv (fun s ↦ ψ x θ s) t =
      -v * directionalAdvection2D ψ x θ t -
        (lam₀ / 2) * (1 - tumbleResponse δ (v * directionalChemDeriv2D c x θ t)) * ψ x θ t +
        (lam₀ / 2) *
          ∫ θ' in (0 : ℝ)..(2 * Real.pi),
            (1 - tumbleResponse δ (v * directionalChemDeriv2D c x θ' t)) *
              T θ θ' * ψ x θ' t)

theorem isSol2DDim_def (κ β v lam₀ δ : ℝ) (T : ℝ → ℝ → ℝ) (f : ℝ → ℝ)
    (c : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ) :
    IsSol2DDim κ β v lam₀ δ T f c ψ =
      (ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ c p.1 p.2) ∧
        ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦ ψ p.1 p.2.1 p.2.2) ∧
        (∀ x t, partialT2D c x t =
          κ * spatialLaplacian2D c x t - β * c x t + f (c x t) * totalDensity2D ψ x t) ∧
        (∀ x θ t, deriv (fun s ↦ ψ x θ s) t =
          -v * directionalAdvection2D ψ x θ t -
            (lam₀ / 2) * (1 - tumbleResponse δ (v * directionalChemDeriv2D c x θ t)) * ψ x θ t +
            (lam₀ / 2) *
              ∫ θ' in (0 : ℝ)..(2 * Real.pi),
                (1 - tumbleResponse δ (v * directionalChemDeriv2D c x θ' t)) *
                  T θ θ' * ψ x θ' t)) := by rfl

@[simp]
theorem isSol2DDim_iff {κ β v lam₀ δ : ℝ} {T : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    {c : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ} :
    IsSol2DDim κ β v lam₀ δ T f c ψ ↔
      ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ c p.1 p.2) ∧
        ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦ ψ p.1 p.2.1 p.2.2) ∧
        (∀ x t, partialT2D c x t =
          κ * spatialLaplacian2D c x t - β * c x t + f (c x t) * totalDensity2D ψ x t) ∧
        (∀ x θ t, deriv (fun s ↦ ψ x θ s) t =
          -v * directionalAdvection2D ψ x θ t -
            (lam₀ / 2) * (1 - tumbleResponse δ (v * directionalChemDeriv2D c x θ t)) * ψ x θ t +
            (lam₀ / 2) *
              ∫ θ' in (0 : ℝ)..(2 * Real.pi),
                (1 - tumbleResponse δ (v * directionalChemDeriv2D c x θ' t)) *
                  T θ θ' * ψ x θ' t) := by exact Iff.rfl

/-- Non-dimensional rescaling $u^\star(\vec{x}^\star, t^\star) = u((v / \lambda_0)\vec{x}^\star,
(1 / \lambda_0) t^\star)$ of a 2D space-time scalar field. -/
noncomputable def rescaleField2D (lam₀ v : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (xStar : EuclideanSpace ℝ (Fin 2)) (tStar : ℝ) : ℝ :=
  u ((v / lam₀) • xStar) ((1 / lam₀) * tStar)

theorem rescaleField2D_def (lam₀ v : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) :
    rescaleField2D lam₀ v u = fun xStar tStar ↦ u ((v / lam₀) • xStar) ((1 / lam₀) * tStar) := by
  rfl

@[simp]
theorem rescaleField2D_apply (lam₀ v : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (xStar : EuclideanSpace ℝ (Fin 2)) (tStar : ℝ) :
    rescaleField2D lam₀ v u xStar tStar = u ((v / lam₀) • xStar) ((1 / lam₀) * tStar) := by rfl

/-- Non-dimensional rescaling $\psi^\star(\vec{x}^\star, \theta, t^\star) =
\psi((v / \lambda_0)\vec{x}^\star, \theta, (1 / \lambda_0) t^\star)$ of a 2D angular density. -/
noncomputable def rescaleAngularField2D (lam₀ v : ℝ)
    (ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ)
    (xStar : EuclideanSpace ℝ (Fin 2)) (θ tStar : ℝ) : ℝ :=
  ψ ((v / lam₀) • xStar) θ ((1 / lam₀) * tStar)

theorem rescaleAngularField2D_def (lam₀ v : ℝ) (ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ) :
    rescaleAngularField2D lam₀ v ψ =
      fun xStar θ tStar ↦ ψ ((v / lam₀) • xStar) θ ((1 / lam₀) * tStar) := by rfl

@[simp]
theorem rescaleAngularField2D_apply (lam₀ v : ℝ) (ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ)
    (xStar : EuclideanSpace ℝ (Fin 2)) (θ tStar : ℝ) :
    rescaleAngularField2D lam₀ v ψ xStar θ tStar =
      ψ ((v / lam₀) • xStar) θ ((1 / lam₀) * tStar) := by rfl

private lemma point2D_eq_smul_basis (x₁ x₂ : ℝ) :
    point2D x₁ x₂ = x₁ • point2D 1 0 + x₂ • point2D 0 1 := by
  ext i; fin_cases i <;> simp

private lemma smul_point2D (a x₁ x₂ : ℝ) :
    a • point2D x₁ x₂ = point2D (a * x₁) (a * x₂) := by
  ext i; fin_cases i <;> simp

private lemma deriv_comp_const_mul_2D (g : ℝ → ℝ) (a x : ℝ) :
    deriv (fun y : ℝ ↦ g (a * y)) x = a * deriv g (a * x) := by
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases hg : DifferentiableAt ℝ g (a * x)
    · exact ((hg.hasDerivAt.comp x (hasDerivAt_const_mul a)).deriv).trans (mul_comm _ _)
    · rw [deriv_zero_of_not_differentiableAt hg, mul_zero]
      refine deriv_zero_of_not_differentiableAt fun h ↦ hg ?_
      have hcomp : DifferentiableAt ℝ ((fun y ↦ g (a * y)) ∘ fun z ↦ a⁻¹ * z) (a * x) :=
        DifferentiableAt.comp (a * x) (by simpa [inv_mul_cancel_left₀ ha x] using h)
          (differentiableAt_id.const_mul a⁻¹)
      rwa [show ((fun y ↦ g (a * y)) ∘ fun z ↦ a⁻¹ * z) = g by
        ext z; simp [← mul_assoc, mul_inv_cancel₀ ha]] at hcomp

private lemma partials_rescaleField2D (lam₀ v : ℝ) (u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (xS : EuclideanSpace ℝ (Fin 2)) (tS : ℝ) :
    partialT2D (rescaleField2D lam₀ v u) xS tS =
        (1 / lam₀) * partialT2D u ((v / lam₀) • xS) ((1 / lam₀) * tS) ∧
      partialX₁2D (rescaleField2D lam₀ v u) xS tS =
        (v / lam₀) * partialX₁2D u ((v / lam₀) • xS) ((1 / lam₀) * tS) ∧
      partialX₂2D (rescaleField2D lam₀ v u) xS tS =
        (v / lam₀) * partialX₂2D u ((v / lam₀) • xS) ((1 / lam₀) * tS) ∧
      spatialLaplacian2D (rescaleField2D lam₀ v u) xS tS =
        (v / lam₀) ^ 2 * spatialLaplacian2D u ((v / lam₀) • xS) ((1 / lam₀) * tS) := by
  let a := v / lam₀
  let b := 1 / lam₀
  have hX₁ : ∀ y : EuclideanSpace ℝ (Fin 2),
      partialX₁2D (rescaleField2D lam₀ v u) y tS = a * partialX₁2D u (a • y) (b * tS) := fun y ↦ by
    simp only [partialX₁2D_apply, rescaleField2D_apply, smul_point2D]
    have hpt : ∀ z, point2D z ((a • y) 1) = point2D z (a * y 1) := fun _ ↦ rfl
    simp_rw [hpt]
    exact deriv_comp_const_mul_2D (fun z ↦ u (point2D z (a * y 1)) (b * tS)) a (y 0)
  have hX₂ : ∀ y : EuclideanSpace ℝ (Fin 2),
      partialX₂2D (rescaleField2D lam₀ v u) y tS = a * partialX₂2D u (a • y) (b * tS) := fun y ↦ by
    simp only [partialX₂2D_apply, rescaleField2D_apply, smul_point2D]
    have hpt : ∀ z, point2D ((a • y) 0) z = point2D (a * y 0) z := fun _ ↦ rfl
    simp_rw [hpt]
    exact deriv_comp_const_mul_2D (fun z ↦ u (point2D (a * y 0) z) (b * tS)) a (y 1)
  refine ⟨?_, hX₁ xS, hX₂ xS, ?_⟩
  · simp only [partialT2D_apply, rescaleField2D_apply]
    exact deriv_comp_const_mul_2D (fun s ↦ u (a • xS) s) b tS
  · simp only [spatialLaplacian2D_apply, hX₁, hX₂, smul_point2D]
    rw [deriv_const_mul_field, deriv_const_mul_field,
      deriv_comp_const_mul_2D (fun z ↦ partialX₁2D u (point2D z (a * xS 1)) (b * tS)) a (xS 0),
      deriv_comp_const_mul_2D (fun z ↦ partialX₂2D u (point2D (a * xS 0) z) (b * tS)) a (xS 1)]
    have hp1 : a * xS 1 = (a • xS) 1 := rfl
    have hp0 : a * xS 0 = (a • xS) 0 := rfl
    rw [hp1, hp0]; ring

private lemma tumbleResponse_div_pos {a : ℝ} (ha : 0 < a) (δ s : ℝ) :
    tumbleResponse δ (a * s) = tumbleResponse (δ / a) s := by
  have hne : a ≠ 0 := ha.ne'
  simp only [tumbleResponse_apply]
  have hsq : (a * s) ^ 2 + δ ^ 2 = a ^ 2 * (s ^ 2 + (δ / a) ^ 2) := by field_simp [hne]
  rw [hsq, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le, mul_div_mul_left _ _ hne]

/-- Exact equivalence between the dimensional 2D continuum system `IsSol2DDim` with uniform turning
kernel $T(\theta, \theta') = 1 / (2\pi)$ and the non-dimensional 2D system `IsSol2D` for
$\lambda_0 > 0$ and $v > 0$. -/
theorem isSol2DDim_iff_isSol2D {κ β v lam₀ δ : ℝ} (hlam : 0 < lam₀) (hv : 0 < v)
    (f : ℝ → ℝ) (c : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ) :
    IsSol2DDim κ β v lam₀ δ (fun _ _ ↦ 1 / (2 * Real.pi)) f c ψ ↔
      IsSol2D (nondimDiffusion κ lam₀ v) (nondimDecay β lam₀) (δ / lam₀) (fun u ↦ f u / lam₀)
        (rescaleField2D lam₀ v c) (rescaleAngularField2D lam₀ v ψ) := by
  have hlam_ne : lam₀ ≠ 0 := hlam.ne'
  have hv_ne : v ≠ 0 := hv.ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hc_iff : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      rescaleField2D lam₀ v c p.1 p.2) ↔
      ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ c p.1 p.2) := by
    simp only [rescaleField2D_apply]
    refine ⟨fun h ↦ ?_, fun h ↦ h.comp
      ((contDiff_fst.const_smul (v / lam₀)).prodMk
        ((contDiff_const (c := 1 / lam₀)).mul contDiff_snd))⟩
    have hid : (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ c p.1 p.2) =
        (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ c ((v / lam₀) • p.1) ((1 / lam₀) * p.2)) ∘
          fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ ((lam₀ / v) • p.1, lam₀ * p.2) := by
      ext ⟨x, t⟩; simp only [Function.comp_apply, smul_smul]
      have h1 : v / lam₀ * (lam₀ / v) = 1 := by field_simp [hlam_ne, hv_ne]
      have h2 : 1 / lam₀ * (lam₀ * t) = t := by field_simp [hlam_ne]
      rw [h1, one_smul, h2]
    rw [hid]
    exact h.comp ((contDiff_fst.const_smul (lam₀ / v)).prodMk
      ((contDiff_const (c := lam₀)).mul contDiff_snd))
  have hψ_iff : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦
      rescaleAngularField2D lam₀ v ψ p.1 p.2.1 p.2.2) ↔
      ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦ ψ p.1 p.2.1 p.2.2) := by
    simp only [rescaleAngularField2D_apply]
    refine ⟨fun h ↦ ?_, fun h ↦ h.comp ((contDiff_fst.const_smul (v / lam₀)).prodMk
      ((contDiff_fst.comp contDiff_snd).prodMk
        ((contDiff_const (c := 1 / lam₀)).mul (contDiff_snd.comp contDiff_snd))))⟩
    have hid : (fun p : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦ ψ p.1 p.2.1 p.2.2) =
        (fun p : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦
          ψ ((v / lam₀) • p.1) p.2.1 ((1 / lam₀) * p.2.2)) ∘
          fun p : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦
            ((lam₀ / v) • p.1, (p.2.1, lam₀ * p.2.2)) := by
      ext ⟨x, θ, t⟩; simp only [Function.comp_apply, smul_smul]
      have h1 : v / lam₀ * (lam₀ / v) = 1 := by field_simp [hlam_ne, hv_ne]
      have h2 : 1 / lam₀ * (lam₀ * t) = t := by field_simp [hlam_ne]
      rw [h1, one_smul, h2]
    rw [hid]; exact h.comp ((contDiff_fst.const_smul (lam₀ / v)).prodMk
      ((contDiff_fst.comp contDiff_snd).prodMk
        ((contDiff_const (c := lam₀)).mul (contDiff_snd.comp contDiff_snd))))
  rw [isSol2DDim_iff, isSol2D_iff, hc_iff, hψ_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hbij2 : ∀ P : EuclideanSpace ℝ (Fin 2) → ℝ → Prop,
      (∀ x t, P x t) ↔ ∀ xS tS, P ((v / lam₀) • xS) ((1 / lam₀) * tS) := fun P ↦
    ⟨fun h xS tS ↦ h _ _, fun h x t ↦ by
      have hx : (v / lam₀) • ((lam₀ / v) • x) = x := by
        rw [smul_smul, show v / lam₀ * (lam₀ / v) = 1 by field_simp [hlam_ne, hv_ne], one_smul]
      have ht : 1 / lam₀ * (lam₀ * t) = t := by field_simp [hlam_ne]
      exact hx ▸ ht ▸ h ((lam₀ / v) • x) (lam₀ * t)⟩
  have hbij3 : ∀ P : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → Prop,
      (∀ x θ t, P x θ t) ↔ ∀ xS θ tS, P ((v / lam₀) • xS) θ ((1 / lam₀) * tS) := fun P ↦
    ⟨fun h xS θ tS ↦ h _ _ _, fun h x θ t ↦ by
      have hx : (v / lam₀) • ((lam₀ / v) • x) = x := by
        rw [smul_smul, show v / lam₀ * (lam₀ / v) = 1 by field_simp [hlam_ne, hv_ne], one_smul]
      have ht : 1 / lam₀ * (lam₀ * t) = t := by field_simp [hlam_ne]
      exact hx ▸ ht ▸ h ((lam₀ / v) • x) θ (lam₀ * t)⟩
  refine and_congr ((hbij2 _).trans (forall₂_congr fun xS tS ↦ ?_))
    ((hbij3 _).trans (forall₃_congr fun xS θ tS ↦ ?_))
  · obtain ⟨hTc, _, _, hLap⟩ := partials_rescaleField2D lam₀ v c xS tS
    rw [hTc, hLap, nondimDiffusion_apply, nondimDecay_apply, rescaleField2D_apply,
      totalDensity2D_apply, totalDensity2D_apply]
    simp only [rescaleAngularField2D_apply]
    set x := (v / lam₀) • xS; set t := (1 / lam₀) * tS
    refine ⟨fun h ↦ by rw [h]; field_simp [hlam_ne, hv_ne], fun h ↦ ?_⟩
    calc partialT2D c x t = lam₀ * (1 / lam₀ * partialT2D c x t) := by field_simp [hlam_ne]
      _ = _ := by rw [h]; field_simp [hlam_ne, hv_ne]
  · obtain ⟨_, hX₁c, hX₂c, _⟩ := partials_rescaleField2D lam₀ v c xS tS
    have hdir_c : ∀ θ', directionalChemDeriv2D (rescaleField2D lam₀ v c) xS θ' tS =
        (v / lam₀) * directionalChemDeriv2D c ((v / lam₀) • xS) θ' ((1 / lam₀) * tS) :=
      fun θ' ↦ by
        rw [directionalChemDeriv2D_apply, directionalChemDeriv2D_apply, hX₁c, hX₂c]; ring
    have htr : ∀ θ', tumbleResponse (δ / lam₀)
        (directionalChemDeriv2D (rescaleField2D lam₀ v c) xS θ' tS) =
        tumbleResponse δ
          (v * directionalChemDeriv2D c ((v / lam₀) • xS) θ' ((1 / lam₀) * tS)) := fun θ' ↦ by
      rw [hdir_c θ', ← tumbleResponse_div_pos hlam]
      congr 1; field_simp [hlam_ne]
    have hadv : directionalAdvection2D (rescaleAngularField2D lam₀ v ψ) xS θ tS =
        (v / lam₀) * directionalAdvection2D ψ ((v / lam₀) • xS) θ ((1 / lam₀) * tS) := by
      simp only [directionalAdvection2D_apply, rescaleAngularField2D_apply, smul_point2D]
      have hp1 : ∀ s, point2D s (((v / lam₀) • xS) 1) = point2D s (v / lam₀ * xS 1) := fun _ ↦ rfl
      have hp0 : ∀ s, point2D (((v / lam₀) • xS) 0) s = point2D (v / lam₀ * xS 0) s := fun _ ↦ rfl
      simp_rw [hp1, hp0]
      rw [deriv_comp_const_mul_2D
          (fun z ↦ ψ (point2D z (v / lam₀ * xS 1)) θ ((1 / lam₀) * tS)) (v / lam₀) (xS 0),
        deriv_comp_const_mul_2D
          (fun z ↦ ψ (point2D (v / lam₀ * xS 0) z) θ ((1 / lam₀) * tS)) (v / lam₀) (xS 1)]
      have hx0 : ((v / lam₀) • xS) 0 = v / lam₀ * xS 0 := rfl
      have hx1 : ((v / lam₀) • xS) 1 = v / lam₀ * xS 1 := rfl
      rw [hx0, hx1]; ring
    have ht_ψ : deriv (fun s ↦ rescaleAngularField2D lam₀ v ψ xS θ s) tS =
        (1 / lam₀) * deriv (fun s ↦ ψ ((v / lam₀) • xS) θ s) ((1 / lam₀) * tS) :=
      deriv_comp_const_mul_2D (fun s ↦ ψ ((v / lam₀) • xS) θ s) (1 / lam₀) tS
    have hint_eq : ∫ θ' in (0 : ℝ)..(2 * Real.pi),
          (1 - tumbleResponse δ
            (v * directionalChemDeriv2D c ((v / lam₀) • xS) θ' ((1 / lam₀) * tS))) *
            (1 / (2 * Real.pi)) * ψ ((v / lam₀) • xS) θ' ((1 / lam₀) * tS) =
        (1 / (2 * Real.pi)) * ∫ θ' in (0 : ℝ)..(2 * Real.pi),
          (1 - tumbleResponse (δ / lam₀)
            (directionalChemDeriv2D (rescaleField2D lam₀ v c) xS θ' tS)) *
            rescaleAngularField2D lam₀ v ψ xS θ' tS := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ' _ ↦ ?_
      rw [htr θ', rescaleAngularField2D_apply]; ring
    rw [ht_ψ, hadv, htr θ, hint_eq, rescaleAngularField2D_apply]
    set dψt := deriv (fun s ↦ ψ ((v / lam₀) • xS) θ s) ((1 / lam₀) * tS)
    set adv := directionalAdvection2D ψ ((v / lam₀) • xS) θ ((1 / lam₀) * tS)
    set tr :=
      tumbleResponse δ (v * directionalChemDeriv2D c ((v / lam₀) • xS) θ ((1 / lam₀) * tS))
    set ψval := ψ ((v / lam₀) • xS) θ ((1 / lam₀) * tS)
    set intVal := ∫ θ' in (0 : ℝ)..(2 * Real.pi),
      (1 - tumbleResponse (δ / lam₀)
        (directionalChemDeriv2D (rescaleField2D lam₀ v c) xS θ' tS)) *
        rescaleAngularField2D lam₀ v ψ xS θ' tS
    refine ⟨fun h ↦ by rw [h]; field_simp [hlam_ne, hpi_ne]; ring, fun h ↦ ?_⟩
    calc dψt = lam₀ * (1 / lam₀ * dψt) := by field_simp [hlam_ne]
      _ = _ := by rw [h]; field_simp [hlam_ne, hpi_ne]; ring

/-- Euclidean displacement length $\|\vec{x}(t + \Delta t) - \vec{x}(t)\| = |\Delta t|$ of a single
non-dimensional 2D Lagrangian particle Euler update step `particleStep2D`. -/
theorem norm_particleStep2D_sub (Δt : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    ‖particleStep2D Δt x θ - x‖ = |Δt| := by
  rw [particleStep2D_apply, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, norm_headingVec,
    mul_one]

/-! ### Periodic 2D Spatial Calculus and Continuum Plankton Mass Conservation -/

private lemma contDiff_point2D (n : ℕ∞ω) :
    ContDiff ℝ n (fun p : ℝ × ℝ ↦ point2D p.1 p.2) := by
  have h : (fun p : ℝ × ℝ ↦ point2D p.1 p.2) =
      fun p : ℝ × ℝ ↦ p.1 • point2D 1 0 + p.2 • point2D 0 1 :=
    funext fun ⟨x₁, x₂⟩ ↦ point2D_eq_smul_basis x₁ x₂
  rw [h]
  exact (contDiff_fst.smul contDiff_const).add (contDiff_snd.smul contDiff_const)

private lemma continuous_point2D : Continuous (fun p : ℝ × ℝ ↦ point2D p.1 p.2) :=
  (contDiff_point2D 1).continuous

private lemma hasDerivAt_point2D_fst (x₁ x₂ : ℝ) :
    HasDerivAt (fun s ↦ point2D s x₂) (point2D 1 0) x₁ := by
  have h : (fun s ↦ point2D s x₂) = fun s ↦ s • point2D 1 0 + x₂ • point2D 0 1 :=
    funext fun s ↦ point2D_eq_smul_basis s x₂
  rw [h]
  exact (((hasDerivAt_id x₁).smul_const (point2D 1 0)).add_const
    (x₂ • point2D 0 1)).congr_deriv (by simp)

private lemma hasDerivAt_point2D_snd (x₁ x₂ : ℝ) :
    HasDerivAt (fun s ↦ point2D x₁ s) (point2D 0 1) x₂ := by
  have h : (fun s ↦ point2D x₁ s) = fun s ↦ x₁ • point2D 1 0 + s • point2D 0 1 :=
    funext fun s ↦ point2D_eq_smul_basis x₁ s
  rw [h]
  exact (((hasDerivAt_id x₂).smul_const (point2D 0 1)).const_add
    (x₁ • point2D 1 0)).congr_deriv (by simp)

private lemma partials2D_eq_fderiv {u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (hu : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ u p.1 p.2))
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt (fun s ↦ u (point2D s (x 1)) t)
        (fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ u p.1 p.2) (x, t) (point2D 1 0, 0))
        (x 0) ∧
      HasDerivAt (fun s ↦ u (point2D (x 0) s) t)
        (fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ u p.1 p.2) (x, t) (point2D 0 1, 0))
        (x 1) ∧
      HasDerivAt (fun s ↦ u x s)
        (fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ u p.1 p.2) (x, t) (0, 1)) t := by
  have hdf : ∀ y s, HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ u p.1 p.2)
      (fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ u p.1 p.2) (y, s)) (y, s) := fun y s ↦
    (hu.contDiffAt.differentiableAt one_ne_zero).hasFDerivAt
  refine ⟨?_, ?_, ?_⟩
  · have hc1 := (hdf (point2D (x 0) (x 1)) t).comp_hasDerivAt (x 0)
      ((hasDerivAt_point2D_fst (x 0) (x 1)).prodMk (hasDerivAt_const (x 0) t))
    rwa [point2D_eta] at hc1
  · have hc2 := (hdf (point2D (x 0) (x 1)) t).comp_hasDerivAt (x 1)
      ((hasDerivAt_point2D_snd (x 0) (x 1)).prodMk (hasDerivAt_const (x 1) t))
    rwa [point2D_eta] at hc2
  · exact (hdf x t).comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))

/-- Continuity of the spatial Laplacian $\Delta c$ for any $C^2$ space-time field $c$. -/
theorem continuous_spatialLaplacian2D {c : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (hc : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ c p.1 p.2)) :
    Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ spatialLaplacian2D c p.1 p.2) := by
  let U : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun p ↦ c p.1 p.2
  have hc1 : ContDiff ℝ 1 U := hc.of_le (by norm_num)
  have hdU_diff : ∀ q, DifferentiableAt ℝ (fderiv ℝ U) q := fun q ↦
    (hc.fderiv_right (le_rfl : (1 : ℕ∞ω) + 1 ≤ 2)).contDiffAt.differentiableAt one_ne_zero
  have hdU_cont : Continuous (fderiv ℝ (fderiv ℝ U)) :=
    (hc.fderiv_right (le_rfl : (1 : ℕ∞ω) + 1 ≤ 2)).continuous_fderiv one_ne_zero
  let v₁ : EuclideanSpace ℝ (Fin 2) × ℝ := (point2D 1 0, 0)
  let v₂ : EuclideanSpace ℝ (Fin 2) × ℝ := (point2D 0 1, 0)
  have hX₁_eq : ∀ y t, partialX₁2D c y t = fderiv ℝ U (y, t) v₁ := fun y t ↦ by
    rw [partialX₁2D_apply]; exact (partials2D_eq_fderiv hc1 y t).1.deriv
  have hX₂_eq : ∀ y t, partialX₂2D c y t = fderiv ℝ U (y, t) v₂ := fun y t ↦ by
    rw [partialX₂2D_apply]; exact (partials2D_eq_fderiv hc1 y t).2.1.deriv
  have heq : (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ spatialLaplacian2D c p.1 p.2) =
      fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        fderiv ℝ (fderiv ℝ U) p v₁ v₁ + fderiv ℝ (fderiv ℝ U) p v₂ v₂ := by
    ext ⟨y, t⟩
    rw [spatialLaplacian2D_apply]
    simp_rw [hX₁_eq, hX₂_eq]
    let ev₁ : (EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v₁
    let ev₂ : (EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v₂
    have hd1 : HasDerivAt (fun s ↦ fderiv ℝ U (point2D s (y 1), t) v₁)
        (fderiv ℝ (fderiv ℝ U) (y, t) v₁ v₁) (y 0) := by
      have h := ev₁.hasFDerivAt.comp_hasDerivAt (y 0)
        ((hdU_diff (point2D (y 0) (y 1), t)).hasFDerivAt.comp_hasDerivAt (y 0)
          ((hasDerivAt_point2D_fst (y 0) (y 1)).prodMk (hasDerivAt_const (y 0) t)))
      rwa [point2D_eta] at h
    have hd2 : HasDerivAt (fun s ↦ fderiv ℝ U (point2D (y 0) s, t) v₂)
        (fderiv ℝ (fderiv ℝ U) (y, t) v₂ v₂) (y 1) := by
      have h := ev₂.hasFDerivAt.comp_hasDerivAt (y 1)
        ((hdU_diff (point2D (y 0) (y 1), t)).hasFDerivAt.comp_hasDerivAt (y 1)
          ((hasDerivAt_point2D_snd (y 0) (y 1)).prodMk (hasDerivAt_const (y 1) t)))
      rwa [point2D_eta] at h
    rw [hd1.deriv, hd2.deriv]
  rw [heq]
  exact ((hdU_cont.clm_apply continuous_const).clm_apply continuous_const).add
    ((hdU_cont.clm_apply continuous_const).clm_apply continuous_const)

private lemma integrableOn_uIoc_prod_of_continuous {F : ℝ → ℝ → ℝ}
    (hF : Continuous (Function.uncurry F)) (a b c d : ℝ) :
    IntegrableOn (Function.uncurry F) (Set.uIoc a b ×ˢ Set.uIoc c d) :=
  (hF.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)

private lemma deriv_periodic_endpoints {g : ℝ → ℝ} {ℓ : ℝ} (hper : ∀ s, g (s + ℓ) = g s) :
    deriv g ℓ = deriv g 0 := by
  have hsh : (fun s ↦ g (s + ℓ)) = g := funext hper
  calc
    deriv g ℓ = deriv g (0 + ℓ) := by rw [zero_add]
    _ = deriv (fun s ↦ g (s + ℓ)) 0 := (deriv_comp_add_const g ℓ 0).symm
    _ = deriv g 0 := by rw [hsh]

/-- On a periodic square $D = [0, \ell] \times [0, \ell]$, the integral of the spatial Laplacian
$\Delta c$ vanishes at every time $t$ for any $C^2$ spatially $\ell$-periodic field $c$. -/
theorem integral_spatialLaplacian2D_eq_zero {ℓ : ℝ} {c : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (hc : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ c p.1 p.2))
    (hper : IsSpatiallyPeriodic2D ℓ c) (t : ℝ) :
    ∫ x₁ in (0 : ℝ)..ℓ, ∫ x₂ in (0 : ℝ)..ℓ,
      spatialLaplacian2D c (point2D x₁ x₂) t = 0 := by
  obtain ⟨hper₁, hper₂⟩ := isSpatiallyPeriodic2D_iff.mp hper
  let U : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun p ↦ c p.1 p.2
  have hc1 : ContDiff ℝ 1 U := hc.of_le (by norm_num)
  have hdU_diff : ∀ q, DifferentiableAt ℝ (fderiv ℝ U) q := fun q ↦
    (hc.fderiv_right (le_rfl : (1 : ℕ∞ω) + 1 ≤ 2)).contDiffAt.differentiableAt one_ne_zero
  have hdU_cont : Continuous (fderiv ℝ (fderiv ℝ U)) :=
    (hc.fderiv_right (le_rfl : (1 : ℕ∞ω) + 1 ≤ 2)).continuous_fderiv one_ne_zero
  let v₁ : EuclideanSpace ℝ (Fin 2) × ℝ := (point2D 1 0, 0)
  let v₂ : EuclideanSpace ℝ (Fin 2) × ℝ := (point2D 0 1, 0)
  have hX₁_eq : ∀ y, partialX₁2D c y t = fderiv ℝ U (y, t) v₁ := fun y ↦ by
    rw [partialX₁2D_apply]; exact (partials2D_eq_fderiv hc1 y t).1.deriv
  have hX₂_eq : ∀ y, partialX₂2D c y t = fderiv ℝ U (y, t) v₂ := fun y ↦ by
    rw [partialX₂2D_apply]; exact (partials2D_eq_fderiv hc1 y t).2.1.deriv
  have hdX₁ : ∀ x₁ x₂, HasDerivAt (fun s ↦ partialX₁2D c (point2D s x₂) t)
      (fderiv ℝ (fderiv ℝ U) (point2D x₁ x₂, t) v₁ v₁) x₁ := fun x₁ x₂ ↦ by
    simp_rw [hX₁_eq]
    let ev₁ : (EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ v₁
    exact ev₁.hasFDerivAt.comp_hasDerivAt x₁
      ((hdU_diff (point2D x₁ x₂, t)).hasFDerivAt.comp_hasDerivAt x₁
        ((hasDerivAt_point2D_fst x₁ x₂).prodMk (hasDerivAt_const x₁ t)))
  have hdX₂ : ∀ x₁ x₂, HasDerivAt (fun s ↦ partialX₂2D c (point2D x₁ s) t)
      (fderiv ℝ (fderiv ℝ U) (point2D x₁ x₂, t) v₂ v₂) x₂ := fun x₁ x₂ ↦ by
    simp_rw [hX₂_eq]
    let ev₂ : (EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ v₂
    exact ev₂.hasFDerivAt.comp_hasDerivAt x₂
      ((hdU_diff (point2D x₁ x₂, t)).hasFDerivAt.comp_hasDerivAt x₂
        ((hasDerivAt_point2D_snd x₁ x₂).prodMk (hasDerivAt_const x₂ t)))
  let F₁ : ℝ → ℝ → ℝ := fun x₁ x₂ ↦ deriv (fun s ↦ partialX₁2D c (point2D s x₂) t) x₁
  let F₂ : ℝ → ℝ → ℝ := fun x₁ x₂ ↦ deriv (fun s ↦ partialX₂2D c (point2D x₁ s) t) x₂
  have hF₁_cont : Continuous (Function.uncurry F₁) := by
    have heq : Function.uncurry F₁ = fun p : ℝ × ℝ ↦
        fderiv ℝ (fderiv ℝ U) (point2D p.1 p.2, t) v₁ v₁ :=
      funext fun ⟨x₁, x₂⟩ ↦ (hdX₁ x₁ x₂).deriv
    rw [heq]
    exact ((hdU_cont.comp (continuous_point2D.prodMk continuous_const)).clm_apply
      continuous_const).clm_apply continuous_const
  have hF₂_cont : Continuous (Function.uncurry F₂) := by
    have heq : Function.uncurry F₂ = fun p : ℝ × ℝ ↦
        fderiv ℝ (fderiv ℝ U) (point2D p.1 p.2, t) v₂ v₂ :=
      funext fun ⟨x₁, x₂⟩ ↦ (hdX₂ x₁ x₂).deriv
    rw [heq]
    exact ((hdU_cont.comp (continuous_point2D.prodMk continuous_const)).clm_apply
      continuous_const).clm_apply continuous_const
  have hF₁_int : ∀ x₁, IntervalIntegrable (fun x₂ ↦ F₁ x₁ x₂) volume 0 ℓ := fun x₁ ↦
    (show Continuous fun x₂ ↦ F₁ x₁ x₂ from
      hF₁_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 ℓ
  have hF₂_int : ∀ x₁, IntervalIntegrable (fun x₂ ↦ F₂ x₁ x₂) volume 0 ℓ := fun x₁ ↦
    (show Continuous fun x₂ ↦ F₂ x₁ x₂ from
      hF₂_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 ℓ
  have hsplit : ∀ x₁, ∫ x₂ in (0 : ℝ)..ℓ, spatialLaplacian2D c (point2D x₁ x₂) t =
      (∫ x₂ in (0 : ℝ)..ℓ, F₁ x₁ x₂) + (∫ x₂ in (0 : ℝ)..ℓ, F₂ x₁ x₂) := fun x₁ ↦ by
    simp_rw [spatialLaplacian2D_apply, point2D_zero, point2D_one]
    exact intervalIntegral.integral_add (hF₁_int x₁) (hF₂_int x₁)
  simp_rw [hsplit]
  have hint₂_zero : ∀ x₁, ∫ x₂ in (0 : ℝ)..ℓ, F₂ x₁ x₂ = 0 := fun x₁ ↦ by
    dsimp only [F₂]
    rw [intervalIntegral.integral_deriv_eq_sub
      (fun x₂ _ ↦ (hdX₂ x₁ x₂).differentiableAt) (hF₂_int x₁)]
    simp only [partialX₂2D_apply, point2D_zero, point2D_one]
    exact sub_eq_zero.mpr (deriv_periodic_endpoints fun s ↦ hper₂ x₁ s t)
  simp_rw [hint₂_zero, add_zero]
  rw [intervalIntegral_intervalIntegral_swap
    (integrableOn_uIoc_prod_of_continuous hF₁_cont 0 ℓ 0 ℓ)]
  have hint₁_zero : ∀ x₂, ∫ x₁ in (0 : ℝ)..ℓ, F₁ x₁ x₂ = 0 := fun x₂ ↦ by
    have hF₁_x₁ : IntervalIntegrable (fun x₁ ↦ F₁ x₁ x₂) volume 0 ℓ :=
      (show Continuous fun x₁ ↦ F₁ x₁ x₂ from
        hF₁_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 ℓ
    dsimp only [F₁]
    rw [intervalIntegral.integral_deriv_eq_sub
      (fun x₁ _ ↦ (hdX₁ x₁ x₂).differentiableAt) hF₁_x₁]
    simp only [partialX₁2D_apply, point2D_zero, point2D_one]
    exact sub_eq_zero.mpr (deriv_periodic_endpoints fun s ↦ hper₁ s x₂ t)
  simp_rw [hint₁_zero, intervalIntegral.integral_zero]

/-- Linearity of `totalChemical2D` on linear combinations of continuous 2D space-time fields. -/
theorem totalChemical2D_linear_add (ℓ a b : ℝ)
    {u v : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (hu : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ u p.1 p.2))
    (hv : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ v p.1 p.2)) (t : ℝ) :
    (∫ x₁ in (0 : ℝ)..ℓ, ∫ x₂ in (0 : ℝ)..ℓ,
        (a * u (point2D x₁ x₂) t + b * v (point2D x₁ x₂) t)) =
      a * totalChemical2D ℓ u t + b * totalChemical2D ℓ v t := by
  have hu2 : Continuous (Function.uncurry fun x₁ x₂ ↦ u (point2D x₁ x₂) t) :=
    hu.comp (continuous_point2D.prodMk continuous_const)
  have hv2 : Continuous (Function.uncurry fun x₁ x₂ ↦ v (point2D x₁ x₂) t) :=
    hv.comp (continuous_point2D.prodMk continuous_const)
  have hinner : ∀ x₁, ∫ x₂ in (0 : ℝ)..ℓ,
      (a * u (point2D x₁ x₂) t + b * v (point2D x₁ x₂) t) =
      a * (∫ x₂ in (0 : ℝ)..ℓ, u (point2D x₁ x₂) t) +
        b * (∫ x₂ in (0 : ℝ)..ℓ, v (point2D x₁ x₂) t) := fun x₁ ↦ by
    have h1 : Continuous fun x₂ ↦ a * u (point2D x₁ x₂) t :=
      continuous_const.mul (hu2.comp (continuous_const.prodMk continuous_id))
    have h2 : Continuous fun x₂ ↦ b * v (point2D x₁ x₂) t :=
      continuous_const.mul (hv2.comp (continuous_const.prodMk continuous_id))
    rw [intervalIntegral.integral_add (h1.intervalIntegrable 0 ℓ) (h2.intervalIntegrable 0 ℓ),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  simp_rw [hinner]
  have hIu : Continuous (fun x₁ ↦ ∫ x₂ in (0 : ℝ)..ℓ, u (point2D x₁ x₂) t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hu2 0 ℓ
  have hIv : Continuous (fun x₁ ↦ ∫ x₂ in (0 : ℝ)..ℓ, v (point2D x₁ x₂) t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hv2 0 ℓ
  rw [intervalIntegral.integral_add
    ((hIu.const_mul a).intervalIntegrable 0 ℓ) ((hIv.const_mul b).intervalIntegrable 0 ℓ),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    totalChemical2D_apply, totalChemical2D_apply]

private lemma hasDerivAt_single_integral_2D {G : ℝ → ℝ → ℝ} {a b t : ℝ}
    (hG : ContDiff ℝ 1 (Function.uncurry G)) :
    HasDerivAt (fun s ↦ ∫ y in a..b, G s y)
      (∫ y in a..b, deriv (fun s ↦ G s y) t) t := by
  have hswap : ContDiffOn ℝ 1 (Function.uncurry G) (Set.univ ×ˢ Set.uIcc a b) := hG.contDiffOn
  have hFD := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume) (x₀ := t)
    Filter.univ_mem hswap
  convert hFD.hasDerivAt using 1
  let ev1 : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ 1
  have hf_eq : ∀ y, fderiv ℝ (fun s ↦ G s y) t =
      (fderiv ℝ (Function.uncurry G) (t, y)).comp
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) := fun y ↦
    ((hG.contDiffAt.differentiableAt one_ne_zero).hasFDerivAt.comp t
      ((hasFDerivAt_id t).prodMk (hasFDerivAt_const y t))).fderiv
  have hf_cont : Continuous (fun y : ℝ ↦ fderiv ℝ (fun s ↦ G s y) t) := by
    rw [funext hf_eq]
    exact ((ContinuousLinearMap.apply ℝ (ℝ →L[ℝ] ℝ)
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ))).comp
        (ContinuousLinearMap.compL ℝ ℝ (ℝ × ℝ) ℝ)).continuous.comp
      ((hG.continuous_fderiv one_ne_zero).comp (continuous_const.prodMk continuous_id))
  change (∫ y in a..b, deriv (fun s ↦ G s y) t) = ev1 (∫ y in a..b, fderiv ℝ (fun s ↦ G s y) t)
  rw [← ev1.intervalIntegral_comp_comm (hf_cont.intervalIntegrable a b)]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  have hd : HasDerivAt (fun s ↦ G s y) (fderiv ℝ (Function.uncurry G) (t, y) (1, 0)) t :=
    ((hG.contDiffAt.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t y)))
  rw [hd.deriv]; simp [ev1, hf_eq y]

/-- Differentiation under the two-dimensional spatial integral for `totalChemical2D` on any $C^1$
space-time field $u$. -/
theorem hasDerivAt_totalChemical2D (ℓ : ℝ) {u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (hu : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ u p.1 p.2)) (t : ℝ) :
    HasDerivAt (totalChemical2D ℓ u)
      (∫ x₁ in (0 : ℝ)..ℓ, ∫ x₂ in (0 : ℝ)..ℓ, partialT2D u (point2D x₁ x₂) t) t := by
  let H : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ u (point2D q.1.2 q.2) q.1.1
  have hH : ContDiff ℝ 1 H := hu.comp
    (((contDiff_point2D 1).comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)).prodMk
      (contDiff_fst.comp contDiff_fst))
  let G : ℝ → ℝ → ℝ := fun s x₁ ↦ ∫ x₂ in (0 : ℝ)..ℓ, H ((s, x₁), x₂)
  have hG : ContDiff ℝ 1 (Function.uncurry G) :=
    hH.parametric_intervalIntegral (μ := volume) (a := 0) (b := ℓ) (n := 1)
  rw [totalChemical2D_def]
  refine (hasDerivAt_single_integral_2D hG).congr_deriv ?_
  refine intervalIntegral.integral_congr fun x₁ _ ↦ ?_
  have hGx₁ : ContDiff ℝ 1 (Function.uncurry fun s x₂ ↦ u (point2D x₁ x₂) s) :=
    hu.comp (((contDiff_point2D 1).comp (contDiff_const.prodMk contDiff_snd)).prodMk contDiff_fst)
  rw [(hasDerivAt_single_integral_2D hGx₁).deriv]
  simp_rw [partialT2D_apply]

/-- Spatial $\ell$-periodicity in both horizontal coordinates for a 2D angular plankton density
$\psi(\vec{x}, \theta, t)$. -/
def IsSpatiallyPeriodicAngular2D (ℓ : ℝ)
    (ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ) : Prop :=
  (∀ x₁ x₂ θ t, ψ (point2D (x₁ + ℓ) x₂) θ t = ψ (point2D x₁ x₂) θ t) ∧
    (∀ x₁ x₂ θ t, ψ (point2D x₁ (x₂ + ℓ)) θ t = ψ (point2D x₁ x₂) θ t)

theorem isSpatiallyPeriodicAngular2D_def (ℓ : ℝ) (ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ) :
    IsSpatiallyPeriodicAngular2D ℓ ψ =
      ((∀ x₁ x₂ θ t, ψ (point2D (x₁ + ℓ) x₂) θ t = ψ (point2D x₁ x₂) θ t) ∧
        (∀ x₁ x₂ θ t, ψ (point2D x₁ (x₂ + ℓ)) θ t = ψ (point2D x₁ x₂) θ t)) := by rfl

@[simp]
theorem isSpatiallyPeriodicAngular2D_iff {ℓ : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ} :
    IsSpatiallyPeriodicAngular2D ℓ ψ ↔
      (∀ x₁ x₂ θ t, ψ (point2D (x₁ + ℓ) x₂) θ t = ψ (point2D x₁ x₂) θ t) ∧
        (∀ x₁ x₂ θ t, ψ (point2D x₁ (x₂ + ℓ)) θ t = ψ (point2D x₁ x₂) θ t) := by exact Iff.rfl

/-- Total Eulerian plankton mass $\iint_D \rho(\vec{x}, t)\,d\vec{x}$ on
$D = [0, \ell] \times [0, \ell]$. -/
noncomputable def totalPlankton2D (ℓ : ℝ) (ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ) (t : ℝ) :
    ℝ :=
  totalChemical2D ℓ (totalDensity2D ψ) t

theorem totalPlankton2D_def (ℓ : ℝ) (ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ) :
    totalPlankton2D ℓ ψ = totalChemical2D ℓ (totalDensity2D ψ) := by rfl

@[simp]
theorem totalPlankton2D_apply (ℓ : ℝ) (ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ) (t : ℝ) :
    totalPlankton2D ℓ ψ t = totalChemical2D ℓ (totalDensity2D ψ) t := by rfl

/-- $C^1$ smoothness of `totalDensity2D ψ` inherited from $C^1$ smoothness of the angular density
$\psi$. -/
theorem contDiff_totalDensity2D {ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ}
    (hψ : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦ ψ p.1 p.2.1 p.2.2)) :
    ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ totalDensity2D ψ p.1 p.2) := by
  simp only [totalDensity2D_apply]
  let F : (EuclideanSpace ℝ (Fin 2) × ℝ) × ℝ → ℝ := fun q ↦ ψ q.1.1 q.2 q.1.2
  have hF : ContDiff ℝ 1 F := hψ.comp
    ((contDiff_fst.comp contDiff_fst).prodMk
      (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst)))
  exact hF.parametric_intervalIntegral (μ := volume) (a := 0) (b := 2 * Real.pi) (n := 1)

private lemma angular_partials_of_contDiff {ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ}
    (hψ : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦ ψ p.1 p.2.1 p.2.2))
    (x : EuclideanSpace ℝ (Fin 2)) (θ t : ℝ) :
    HasDerivAt (fun s ↦ ψ (point2D s (x 1)) θ t)
        (fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦ ψ p.1 p.2.1 p.2.2)
          (x, (θ, t)) (point2D 1 0, (0, 0))) (x 0) ∧
      HasDerivAt (fun s ↦ ψ (point2D (x 0) s) θ t)
        (fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦ ψ p.1 p.2.1 p.2.2)
          (x, (θ, t)) (point2D 0 1, (0, 0))) (x 1) ∧
      HasDerivAt (fun s ↦ ψ x θ s)
        (fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦ ψ p.1 p.2.1 p.2.2)
          (x, (θ, t)) (0, (0, 1))) t := by
  let Ψ : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ → ℝ := fun p ↦ ψ p.1 p.2.1 p.2.2
  have hdf : ∀ y α s, HasFDerivAt Ψ (fderiv ℝ Ψ (y, (α, s))) (y, (α, s)) := fun y α s ↦
    (hψ.contDiffAt.differentiableAt one_ne_zero).hasFDerivAt
  refine ⟨?_, ?_, ?_⟩
  · have h1 := (hdf (point2D (x 0) (x 1)) θ t).comp_hasDerivAt (x 0)
      ((hasDerivAt_point2D_fst (x 0) (x 1)).prodMk (hasDerivAt_const (x 0) (θ, t)))
    rwa [point2D_eta] at h1
  · have h2 := (hdf (point2D (x 0) (x 1)) θ t).comp_hasDerivAt (x 1)
      ((hasDerivAt_point2D_snd (x 0) (x 1)).prodMk (hasDerivAt_const (x 1) (θ, t)))
    rwa [point2D_eta] at h2
  · exact (hdf x θ t).comp_hasDerivAt t
      ((hasDerivAt_const t x).prodMk ((hasDerivAt_const t θ).prodMk (hasDerivAt_id t)))

/-- Continuum 2D Fokker–Planck continuity equation $\partial_t \rho(\vec{x}, t) =
-\int_0^{2\pi} \vec{e}_\theta \cdot \nabla \psi(\vec{x}, \theta, t)\,d\theta$ for solutions of
`IsSol2D`. -/
theorem partialT2D_totalDensity2D_of_isSol2D {d₁ d₂ δ : ℝ} {f : ℝ → ℝ}
    {c : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ}
    (hSol : IsSol2D d₁ d₂ δ f c ψ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    partialT2D (totalDensity2D ψ) x t =
      -∫ θ in (0 : ℝ)..(2 * Real.pi), directionalAdvection2D ψ x θ t := by
  obtain ⟨_, hψ1, _, heqψ⟩ := isSol2D_iff.mp hSol
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hGx : ContDiff ℝ 1 (Function.uncurry fun s θ ↦ ψ x θ s) :=
    hψ1.comp (contDiff_const.prodMk (contDiff_snd.prodMk contDiff_fst))
  rw [partialT2D_apply]
  simp_rw [totalDensity2D_apply]
  rw [(hasDerivAt_single_integral_2D hGx).deriv]
  let Ψ : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ → ℝ := fun p ↦ ψ p.1 p.2.1 p.2.2
  have hdΨ_cont : Continuous (fderiv ℝ Ψ) := hψ1.continuous_fderiv one_ne_zero
  have hdt_cont : Continuous (fun θ ↦ deriv (fun s ↦ ψ x θ s) t) := by
    have heq : (fun θ ↦ deriv (fun s ↦ ψ x θ s) t) =
        fun θ ↦ fderiv ℝ Ψ (x, (θ, t)) (0, (0, 1)) :=
      funext fun θ ↦ (angular_partials_of_contDiff hψ1 x θ t).2.2.deriv
    rw [heq]
    exact (hdΨ_cont.comp (continuous_const.prodMk
      (continuous_id.prodMk continuous_const))).clm_apply continuous_const
  have hadv_cont : Continuous (fun θ ↦ directionalAdvection2D ψ x θ t) := by
    have heq : (fun θ ↦ directionalAdvection2D ψ x θ t) = fun θ ↦
        Real.cos θ * fderiv ℝ Ψ (x, (θ, t)) (point2D 1 0, (0, 0)) +
          Real.sin θ * fderiv ℝ Ψ (x, (θ, t)) (point2D 0 1, (0, 0)) := funext fun θ ↦ by
      rw [directionalAdvection2D_apply,
        (angular_partials_of_contDiff hψ1 x θ t).1.deriv,
        (angular_partials_of_contDiff hψ1 x θ t).2.1.deriv]
    rw [heq]
    exact (Real.continuous_cos.mul ((hdΨ_cont.comp (continuous_const.prodMk
        (continuous_id.prodMk continuous_const))).clm_apply continuous_const)).add
      (Real.continuous_sin.mul ((hdΨ_cont.comp (continuous_const.prodMk
        (continuous_id.prodMk continuous_const))).clm_apply continuous_const))
  let g : ℝ → ℝ := fun θ ↦ (1 - tumbleResponse δ (directionalChemDeriv2D c x θ t)) * ψ x θ t
  let I : ℝ := ∫ θ' in (0 : ℝ)..(2 * Real.pi), g θ'
  have hg_eq : g = fun θ ↦
      2 * (-deriv (fun s ↦ ψ x θ s) t - directionalAdvection2D ψ x θ t +
        (1 / (4 * Real.pi)) * I) := funext fun θ ↦ by
    have hθ := heqψ x θ t
    dsimp only [g, I] at hθ ⊢
    linarith
  have hg_cont : Continuous g := by
    rw [hg_eq]
    exact continuous_const.mul ((hdt_cont.neg.sub hadv_cont).add continuous_const)
  have hrhs_eq : (fun θ ↦ deriv (fun s ↦ ψ x θ s) t) = fun θ ↦
      (-directionalAdvection2D ψ x θ t - (1 / 2 : ℝ) * g θ) + (1 / (4 * Real.pi)) * I :=
    funext fun θ ↦ by have hθ := heqψ x θ t; dsimp only [g, I] at hθ ⊢; linarith
  have hint_neg_adv : IntervalIntegrable (fun θ ↦ -directionalAdvection2D ψ x θ t)
      volume 0 (2 * Real.pi) :=
    (show Continuous fun θ ↦ -directionalAdvection2D ψ x θ t from hadv_cont.neg).intervalIntegrable
      0 (2 * Real.pi)
  have hint_g : IntervalIntegrable (fun θ ↦ (1 / 2 : ℝ) * g θ) volume 0 (2 * Real.pi) :=
    (hg_cont.const_mul (1 / 2 : ℝ)).intervalIntegrable 0 (2 * Real.pi)
  have hint_sub : IntervalIntegrable
      (fun θ ↦ -directionalAdvection2D ψ x θ t - (1 / 2 : ℝ) * g θ) volume 0 (2 * Real.pi) :=
    hint_neg_adv.sub hint_g
  rw [hrhs_eq,
    intervalIntegral.integral_add hint_sub intervalIntegrable_const,
    intervalIntegral.integral_sub hint_neg_adv hint_g,
    intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  change (-∫ θ in (0 : ℝ)..(2 * Real.pi), directionalAdvection2D ψ x θ t) - (1 / 2 : ℝ) * I +
      2 * Real.pi * (1 / (4 * Real.pi) * I) =
    -∫ θ in (0 : ℝ)..(2 * Real.pi), directionalAdvection2D ψ x θ t
  field_simp [hpi]; ring

/-- Zero time derivative of `totalPlankton2D` for any spatially $\ell$-periodic classical solution
of `IsSol2D`. -/
theorem hasDerivAt_totalPlankton2D_eq_zero {d₁ d₂ δ ℓ : ℝ} {f : ℝ → ℝ}
    {c : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ}
    (hSol : IsSol2D d₁ d₂ δ f c ψ) (hper : IsSpatiallyPeriodicAngular2D ℓ ψ) (t : ℝ) :
    HasDerivAt (totalPlankton2D ℓ ψ) 0 t := by
  obtain ⟨_, hψ1, _, _⟩ := isSol2D_iff.mp hSol
  obtain ⟨hper₁, hper₂⟩ := isSpatiallyPeriodicAngular2D_iff.mp hper
  rw [totalPlankton2D_def]
  refine (hasDerivAt_totalChemical2D ℓ (contDiff_totalDensity2D hψ1) t).congr_deriv ?_
  simp_rw [partialT2D_totalDensity2D_of_isSol2D hSol]
  let Ψ : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ → ℝ := fun p ↦ ψ p.1 p.2.1 p.2.2
  have hdΨ_cont : Continuous (fderiv ℝ Ψ) := hψ1.continuous_fderiv one_ne_zero
  let A₁ : ℝ → ℝ → ℝ → ℝ := fun x₁ x₂ θ ↦
    Real.cos θ * deriv (fun s ↦ ψ (point2D s x₂) θ t) x₁
  let A₂ : ℝ → ℝ → ℝ → ℝ := fun x₁ x₂ θ ↦
    Real.sin θ * deriv (fun s ↦ ψ (point2D x₁ s) θ t) x₂
  have hA₁_cont : Continuous (fun q : ℝ × ℝ × ℝ ↦ A₁ q.1 q.2.1 q.2.2) := by
    have heq : (fun q : ℝ × ℝ × ℝ ↦ A₁ q.1 q.2.1 q.2.2) = fun q : ℝ × ℝ × ℝ ↦
        Real.cos q.2.2 *
          fderiv ℝ Ψ (point2D q.1 q.2.1, (q.2.2, t)) (point2D 1 0, (0, 0)) :=
      funext fun ⟨x₁, x₂, θ⟩ ↦ by
        dsimp [A₁]
        have hd := (angular_partials_of_contDiff hψ1 (point2D x₁ x₂) θ t).1
        simp only [point2D_zero, point2D_one] at hd
        rw [hd.deriv]
    rw [heq]
    exact (Real.continuous_cos.comp (continuous_snd.comp continuous_snd)).mul
      ((hdΨ_cont.comp ((continuous_point2D.comp
          (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        ((continuous_snd.comp continuous_snd).prodMk continuous_const))).clm_apply
        continuous_const)
  have hA₂_cont : Continuous (fun q : ℝ × ℝ × ℝ ↦ A₂ q.1 q.2.1 q.2.2) := by
    have heq : (fun q : ℝ × ℝ × ℝ ↦ A₂ q.1 q.2.1 q.2.2) = fun q : ℝ × ℝ × ℝ ↦
        Real.sin q.2.2 *
          fderiv ℝ Ψ (point2D q.1 q.2.1, (q.2.2, t)) (point2D 0 1, (0, 0)) :=
      funext fun ⟨x₁, x₂, θ⟩ ↦ by
        dsimp [A₂]
        have hd := (angular_partials_of_contDiff hψ1 (point2D x₁ x₂) θ t).2.1
        simp only [point2D_zero, point2D_one] at hd
        rw [hd.deriv]
    rw [heq]
    exact (Real.continuous_sin.comp (continuous_snd.comp continuous_snd)).mul
      ((hdΨ_cont.comp ((continuous_point2D.comp
          (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        ((continuous_snd.comp continuous_snd).prodMk continuous_const))).clm_apply
        continuous_const)
  let I₁ : ℝ → ℝ → ℝ := fun x₁ x₂ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), A₁ x₁ x₂ θ
  let I₂ : ℝ → ℝ → ℝ := fun x₁ x₂ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), A₂ x₁ x₂ θ
  have hinner_split : ∀ x₁ x₂,
      -∫ θ in (0 : ℝ)..(2 * Real.pi), directionalAdvection2D ψ (point2D x₁ x₂) θ t =
        -I₁ x₁ x₂ - I₂ x₁ x₂ := fun x₁ x₂ ↦ by
    simp_rw [directionalAdvection2D_apply, point2D_zero, point2D_one]
    have h1 : Continuous fun θ ↦ A₁ x₁ x₂ θ :=
      hA₁_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    have h2 : Continuous fun θ ↦ A₂ x₁ x₂ θ :=
      hA₂_cont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    change -∫ θ in (0 : ℝ)..(2 * Real.pi), (A₁ x₁ x₂ θ + A₂ x₁ x₂ θ) = -I₁ x₁ x₂ - I₂ x₁ x₂
    rw [intervalIntegral.integral_add (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _)]
    dsimp only [I₁, I₂]; ring
  simp_rw [hinner_split]
  have hint₂_A₂ : ∀ x₁, ∫ x₂ in (0 : ℝ)..ℓ, I₂ x₁ x₂ = 0 :=
    fun x₁ ↦ by
      dsimp only [I₂]
      have hswap : Continuous (Function.uncurry fun x₂ θ ↦ A₂ x₁ x₂ θ) :=
        hA₂_cont.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))
      rw [intervalIntegral_intervalIntegral_swap
        (integrableOn_uIoc_prod_of_continuous hswap 0 ℓ 0 (2 * Real.pi))]
      have hzero : ∀ θ, ∫ x₂ in (0 : ℝ)..ℓ, A₂ x₁ x₂ θ = 0 := fun θ ↦ by
        dsimp only [A₂]
        have hd_cont : Continuous (fun x₂ ↦ deriv (fun s ↦ ψ (point2D x₁ s) θ t) x₂) := by
          have heq : (fun x₂ ↦ deriv (fun s ↦ ψ (point2D x₁ s) θ t) x₂) =
              fun x₂ ↦ fderiv ℝ Ψ (point2D x₁ x₂, (θ, t)) (point2D 0 1, (0, 0)) :=
            funext fun x₂ ↦ by
              have hd := (angular_partials_of_contDiff hψ1 (point2D x₁ x₂) θ t).2.1
              simp only [point2D_zero, point2D_one] at hd
              exact hd.deriv
          rw [heq]
          exact (hdΨ_cont.comp ((continuous_point2D.comp
              (continuous_const.prodMk continuous_id)).prodMk continuous_const)).clm_apply
              continuous_const
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_deriv_eq_sub
          (fun x₂ _ ↦ by
            have hd := (angular_partials_of_contDiff hψ1 (point2D x₁ x₂) θ t).2.1
            simp only [point2D_zero, point2D_one] at hd
            exact hd.differentiableAt)
          (hd_cont.intervalIntegrable 0 ℓ)]
        have hp : ψ (point2D x₁ ℓ) θ t = ψ (point2D x₁ 0) θ t := by
          simpa only [zero_add] using hper₂ x₁ 0 θ t
        rw [hp, sub_self, mul_zero]
      simp_rw [hzero, intervalIntegral.integral_zero]
  have hI₁_cont : Continuous (Function.uncurry I₁) := by
    let F1 : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ A₁ q.1.1 q.1.2 q.2
    have hF1 : Continuous F1 := hA₁_cont.comp
      ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF1 0 (2 * Real.pi)
  have hI₂_cont : Continuous (Function.uncurry I₂) := by
    let F2 : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ A₂ q.1.1 q.1.2 q.2
    have hF2 : Continuous F2 := hA₂_cont.comp
      ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF2 0 (2 * Real.pi)
  have hsub_x₂ : ∀ x₁, ∫ x₂ in (0 : ℝ)..ℓ, (-I₁ x₁ x₂ - I₂ x₁ x₂) =
      -(∫ x₂ in (0 : ℝ)..ℓ, I₁ x₁ x₂) := fun x₁ ↦ by
    have h1 : Continuous fun x₂ ↦ -I₁ x₁ x₂ :=
      (hI₁_cont.comp (continuous_const.prodMk continuous_id)).neg
    have h2 : Continuous fun x₂ ↦ -I₂ x₁ x₂ :=
      (hI₂_cont.comp (continuous_const.prodMk continuous_id)).neg
    rw [show (fun x₂ ↦ -I₁ x₁ x₂ - I₂ x₁ x₂) = fun x₂ ↦ -I₁ x₁ x₂ + -I₂ x₁ x₂ by ext; ring,
      intervalIntegral.integral_add (h1.intervalIntegrable 0 ℓ) (h2.intervalIntegrable 0 ℓ),
      intervalIntegral.integral_neg, intervalIntegral.integral_neg, hint₂_A₂ x₁, neg_zero,
      add_zero]
  simp_rw [hsub_x₂]
  rw [intervalIntegral.integral_neg,
    intervalIntegral_intervalIntegral_swap
      (integrableOn_uIoc_prod_of_continuous hI₁_cont 0 ℓ 0 ℓ)]
  have hint₁_A₁ : ∀ x₂, ∫ x₁ in (0 : ℝ)..ℓ, I₁ x₁ x₂ = 0 := fun x₂ ↦ by
    dsimp only [I₁]
    have hswap : Continuous (Function.uncurry fun x₁ θ ↦ A₁ x₁ x₂ θ) :=
      hA₁_cont.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
    rw [intervalIntegral_intervalIntegral_swap
      (integrableOn_uIoc_prod_of_continuous hswap 0 ℓ 0 (2 * Real.pi))]
    have hzero : ∀ θ, ∫ x₁ in (0 : ℝ)..ℓ, A₁ x₁ x₂ θ = 0 := fun θ ↦ by
      dsimp only [A₁]
      have hd_cont : Continuous (fun x₁ ↦ deriv (fun s ↦ ψ (point2D s x₂) θ t) x₁) := by
        have heq : (fun x₁ ↦ deriv (fun s ↦ ψ (point2D s x₂) θ t) x₁) =
            fun x₁ ↦ fderiv ℝ Ψ (point2D x₁ x₂, (θ, t)) (point2D 1 0, (0, 0)) :=
          funext fun x₁ ↦ by
            have hd := (angular_partials_of_contDiff hψ1 (point2D x₁ x₂) θ t).1
            simp only [point2D_zero, point2D_one] at hd
            exact hd.deriv
        rw [heq]
        exact (hdΨ_cont.comp ((continuous_point2D.comp
            (continuous_id.prodMk continuous_const)).prodMk continuous_const)).clm_apply
            continuous_const
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_deriv_eq_sub
        (fun x₁ _ ↦ by
          have hd := (angular_partials_of_contDiff hψ1 (point2D x₁ x₂) θ t).1
          simp only [point2D_zero, point2D_one] at hd
          exact hd.differentiableAt)
        (hd_cont.intervalIntegrable 0 ℓ)]
      have hp : ψ (point2D ℓ x₂) θ t = ψ (point2D 0 x₂) θ t := by
        simpa only [zero_add] using hper₁ 0 x₂ θ t
      rw [hp, sub_self, mul_zero]
    simp_rw [hzero, intervalIntegral.integral_zero]
  simp_rw [hint₁_A₁, intervalIntegral.integral_zero, neg_zero]

/-- Conservation of total 2D Eulerian plankton mass across all times $t$ on a periodic square
$D = [0, \ell] \times [0, \ell]$. -/
theorem totalPlankton2D_eq {d₁ d₂ δ ℓ : ℝ} {f : ℝ → ℝ}
    {c : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ}
    (hSol : IsSol2D d₁ d₂ δ f c ψ) (hper : IsSpatiallyPeriodicAngular2D ℓ ψ) (t : ℝ) :
    totalPlankton2D ℓ ψ t = totalPlankton2D ℓ ψ 0 := by
  have hd := hasDerivAt_totalPlankton2D_eq_zero hSol hper
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0

end Papers.arxiv_2009_03221

end
