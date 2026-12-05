module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Surendra Nepal, Robert Meyer, Nils Hendrik
   Kröger, Toyohiko Aiki, Adrian Muntean, Yosief Wondmagegne, Ulrich Giese, "A moving boundary
   approach of capturing diffusants penetration into rubber: FEM approximation and comparison
   with laboratory measurements", arXiv:2012.07591, https://arxiv.org/abs/2012.07591. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Moving-Boundary Diffusion PDE Model and Non-Dimensionalization

Formalization of the one-dimensional moving-boundary diffusion and swelling model for diffusant
penetration into rubber and its non-dimensionalization:

1. **Moving domains**: the diffusant-penetrated region `Ω₁(t) = (0, s(t))`, the diffusant-free
   region `Ω₂(t) = (s(t), ℓ)`, the non-cylindrical open space-time domain
   `Q_s(T) = {(t, x) | t ∈ (0, T), x ∈ (0, s(t))}`, and its closure `closedMovingDomain s T`.
2. **Dimensional moving-boundary PDE system**: 1D diffusion equation with constant diffusivity
   `D > 0`, left Robin/Henry absorption boundary condition (`β`, `H`, `b`), right Rankine–Hugoniot
   mass-conservation condition at `x = s(t)`, kinetic interface ODE (`a₀`, `σ`), and initial
   conditions `(m₀, s₀)`.
3. **Non-dimensionalization**: Biot number `Bi = β x_ref / D`, Thiele modulus (second Damköhler
   number) `A₀ = (x_ref / D) m_ref a₀`, dimensionless time `T* = T D / x_ref²`, rescaled field
   `u(τ, z)` and front `h(τ)`, and the exact equivalence theorem between dimensional and
   dimensionless solutions.

## Main declarations
- `Papers.arxiv_2012_07591.penetratedRegion`
- `Papers.arxiv_2012_07591.diffusantFreeRegion`
- `Papers.arxiv_2012_07591.movingDomain`
- `Papers.arxiv_2012_07591.closedMovingDomain`
- `Papers.arxiv_2012_07591.disjoint_penetratedRegion_diffusantFreeRegion`
- `Papers.arxiv_2012_07591.IsMovingDomainRegular`
- `Papers.arxiv_2012_07591.SolvesDimensionalModel`
- `Papers.arxiv_2012_07591.biotNumber`
- `Papers.arxiv_2012_07591.thieleModulus`
- `Papers.arxiv_2012_07591.dimensionlessTime`
- `Papers.arxiv_2012_07591.rescaleConc`
- `Papers.arxiv_2012_07591.rescaleFront`
- `Papers.arxiv_2012_07591.SolvesDimensionlessModel`
- `Papers.arxiv_2012_07591.solvesDimensionlessModel_iff_solvesDimensionalModel`
- `Papers.arxiv_2012_07591.rescaleConc_init_eq_one`
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2012_07591

open Set

/-! ### Moving Spatial Regions and Space-Time Domain -/

/-- Diffusant-penetrated spatial region `Ω₁(t) = (0, s(t))` at time `t`. -/
def penetratedRegion (s : ℝ → ℝ) (t : ℝ) : Set ℝ :=
  Set.Ioo 0 (s t)

/-- Definitional expansion of `penetratedRegion`. -/
theorem penetratedRegion_def (s : ℝ → ℝ) (t : ℝ) :
    penetratedRegion s t = Set.Ioo 0 (s t) :=
  rfl

@[simp, grind =]
theorem mem_penetratedRegion_iff {s : ℝ → ℝ} {t x : ℝ} :
    x ∈ penetratedRegion s t ↔ 0 < x ∧ x < s t :=
  Iff.rfl

/-- Diffusant-free spatial region `Ω₂(t) = (s(t), ℓ)` in a sample of length `ℓ` at time `t`. -/
def diffusantFreeRegion (s : ℝ → ℝ) (ℓ t : ℝ) : Set ℝ :=
  Set.Ioo (s t) ℓ

/-- Definitional expansion of `diffusantFreeRegion`. -/
theorem diffusantFreeRegion_def (s : ℝ → ℝ) (ℓ t : ℝ) :
    diffusantFreeRegion s ℓ t = Set.Ioo (s t) ℓ :=
  rfl

@[simp, grind =]
theorem mem_diffusantFreeRegion_iff {s : ℝ → ℝ} {ℓ t x : ℝ} :
    x ∈ diffusantFreeRegion s ℓ t ↔ s t < x ∧ x < ℓ :=
  Iff.rfl

/-- The diffusant-penetrated region `Ω₁(t)` and diffusant-free region `Ω₂(t)` are disjoint. -/
theorem disjoint_penetratedRegion_diffusantFreeRegion (s : ℝ → ℝ) (ℓ t : ℝ) :
    Disjoint (penetratedRegion s t) (diffusantFreeRegion s ℓ t) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  rw [mem_penetratedRegion_iff] at hx1
  rw [mem_diffusantFreeRegion_iff] at hx2
  linarith

/-- Non-cylindrical open space-time domain `Q_s(T) = {(t, x) | t ∈ (0, T) ∧ x ∈ (0, s(t))}`. -/
def movingDomain (s : ℝ → ℝ) (T : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Ioo 0 T ∧ p.2 ∈ Set.Ioo 0 (s p.1)}

/-- Definitional expansion of `movingDomain`. -/
theorem movingDomain_def (s : ℝ → ℝ) (T : ℝ) :
    movingDomain s T = {p | p.1 ∈ Set.Ioo 0 T ∧ p.2 ∈ Set.Ioo 0 (s p.1)} :=
  rfl

@[simp, grind =]
theorem mem_movingDomain_iff {s : ℝ → ℝ} {T : ℝ} {p : ℝ × ℝ} :
    p ∈ movingDomain s T ↔ (0 < p.1 ∧ p.1 < T) ∧ (0 < p.2 ∧ p.2 < s p.1) :=
  Iff.rfl

/-- Closed space-time domain `{(t, x) | t ∈ [0, T] ∧ x ∈ [0, s(t)]}`. -/
def closedMovingDomain (s : ℝ → ℝ) (T : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc 0 T ∧ p.2 ∈ Set.Icc 0 (s p.1)}

/-- Definitional expansion of `closedMovingDomain`. -/
theorem closedMovingDomain_def (s : ℝ → ℝ) (T : ℝ) :
    closedMovingDomain s T = {p | p.1 ∈ Set.Icc 0 T ∧ p.2 ∈ Set.Icc 0 (s p.1)} :=
  rfl

@[simp, grind =]
theorem mem_closedMovingDomain_iff {s : ℝ → ℝ} {T : ℝ} {p : ℝ × ℝ} :
    p ∈ closedMovingDomain s T ↔ (0 ≤ p.1 ∧ p.1 ≤ T) ∧ (0 ≤ p.2 ∧ p.2 ≤ s p.1) :=
  Iff.rfl

/-! ### Classical Regularity and Dimensional Moving-Boundary Model -/

/-- Classical `C^{1,2}` space-time regularity of concentration `f` and `C¹` regularity of a
strictly positive moving interface `L` on `[0, T]`. Spatial boundary derivatives at `0` and `L(t)`
are taken within `[0, L(t)]` so they depend only on the physical domain. -/
def IsMovingDomainRegular (L : ℝ → ℝ) (T : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  0 < L 0 ∧
  (∀ t ∈ Set.Icc 0 T, 0 < L t) ∧
  ContinuousOn L (Set.Icc 0 T) ∧
  DifferentiableOn ℝ L (Set.Ioo 0 T) ∧
  ContinuousOn (Function.uncurry f) (closedMovingDomain L T) ∧
  (∀ t ∈ Set.Ioo 0 T, DifferentiableOn ℝ (f t) (Set.Icc 0 (L t))) ∧
  (∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Set.Ioo 0 (L t),
    DifferentiableAt ℝ (Function.uncurry f) (t, x) ∧
    DifferentiableAt ℝ (derivWithin (f t) (Set.Icc 0 (L t))) x)

/-- Definitional expansion of `IsMovingDomainRegular`. -/
theorem isMovingDomainRegular_def (L : ℝ → ℝ) (T : ℝ) (f : ℝ → ℝ → ℝ) :
    IsMovingDomainRegular L T f =
      (0 < L 0 ∧
      (∀ t ∈ Set.Icc 0 T, 0 < L t) ∧
      ContinuousOn L (Set.Icc 0 T) ∧
      DifferentiableOn ℝ L (Set.Ioo 0 T) ∧
      ContinuousOn (Function.uncurry f) (closedMovingDomain L T) ∧
      (∀ t ∈ Set.Ioo 0 T, DifferentiableOn ℝ (f t) (Set.Icc 0 (L t))) ∧
      (∀ t ∈ Set.Ioo 0 T, ∀ x ∈ Set.Ioo 0 (L t),
        DifferentiableAt ℝ (Function.uncurry f) (t, x) ∧
        DifferentiableAt ℝ (derivWithin (f t) (Set.Icc 0 (L t))) x)) :=
  rfl

/-- Classical solution predicate for the dimensional one-phase moving-boundary diffusion problem:
- diffusion equation `∂_t m - D ∂_x² m = 0` in `Q_s(T)`,
- left Robin/Henry inflow boundary condition `-D ∂_x m(t, 0) = β (b(t) - H m(t, 0))`,
- right Rankine–Hugoniot mass conservation `-D ∂_x m(t, s(t)) = s'(t) m(t, s(t))`,
- kinetic moving-front ODE `s'(t) = a₀ (m(t, s(t)) - σ(s(t)))`,
- initial conditions `m(0, x) = m₀(x)` on `[0, s(0)]` and `s(0) = s₀`. -/
def SolvesDimensionalModel (D β a₀ H s₀ T : ℝ) (b σ m₀ : ℝ → ℝ)
    (m : ℝ → ℝ → ℝ) (s : ℝ → ℝ) : Prop :=
  IsMovingDomainRegular s T m ∧
  (∀ t x : ℝ, (t, x) ∈ movingDomain s T →
    deriv (fun τ ↦ m τ x) t -
      D * deriv (derivWithin (m t) (Set.Icc 0 (s t))) x = 0) ∧
  (∀ t ∈ Set.Ioo 0 T,
    -D * derivWithin (m t) (Set.Icc 0 (s t)) 0 = β * (b t - H * m t 0)) ∧
  (∀ t ∈ Set.Ioo 0 T,
    -D * derivWithin (m t) (Set.Icc 0 (s t)) (s t) = deriv s t * m t (s t)) ∧
  (∀ t ∈ Set.Ioo 0 T,
    deriv s t = a₀ * (m t (s t) - σ (s t))) ∧
  (∀ x ∈ Set.Icc 0 (s 0), m 0 x = m₀ x) ∧
  s 0 = s₀

/-- Definitional expansion of `SolvesDimensionalModel`. -/
theorem solvesDimensionalModel_def (D β a₀ H s₀ T : ℝ) (b σ m₀ : ℝ → ℝ)
    (m : ℝ → ℝ → ℝ) (s : ℝ → ℝ) :
    SolvesDimensionalModel D β a₀ H s₀ T b σ m₀ m s =
      (IsMovingDomainRegular s T m ∧
      (∀ t x : ℝ, (t, x) ∈ movingDomain s T →
        deriv (fun τ ↦ m τ x) t -
          D * deriv (derivWithin (m t) (Set.Icc 0 (s t))) x = 0) ∧
      (∀ t ∈ Set.Ioo 0 T,
        -D * derivWithin (m t) (Set.Icc 0 (s t)) 0 = β * (b t - H * m t 0)) ∧
      (∀ t ∈ Set.Ioo 0 T,
        -D * derivWithin (m t) (Set.Icc 0 (s t)) (s t) = deriv s t * m t (s t)) ∧
      (∀ t ∈ Set.Ioo 0 T,
        deriv s t = a₀ * (m t (s t) - σ (s t))) ∧
      (∀ x ∈ Set.Icc 0 (s 0), m 0 x = m₀ x) ∧
      s 0 = s₀) :=
  rfl

/-! ### Non-Dimensionalization -/

/-- Mass transfer Biot number `Bi = β x_ref / D`. -/
def biotNumber (β xRef D : ℝ) : ℝ :=
  β * xRef / D

/-- Definitional expansion of `biotNumber`. -/
theorem biotNumber_def (β xRef D : ℝ) :
    biotNumber β xRef D = β * xRef / D :=
  rfl

/-- Thiele modulus (second Damköhler number) `A₀ = (x_ref / D) m_ref a₀`. -/
def thieleModulus (xRef D mRef a₀ : ℝ) : ℝ :=
  (xRef / D) * mRef * a₀

/-- Definitional expansion of `thieleModulus`. -/
theorem thieleModulus_def (xRef D mRef a₀ : ℝ) :
    thieleModulus xRef D mRef a₀ = (xRef / D) * mRef * a₀ :=
  rfl

/-- Dimensionless observation time `T* = T D / x_ref²`. -/
def dimensionlessTime (T D xRef : ℝ) : ℝ :=
  T * D / xRef ^ 2

/-- Definitional expansion of `dimensionlessTime`. -/
theorem dimensionlessTime_def (T D xRef : ℝ) :
    dimensionlessTime T D xRef = T * D / xRef ^ 2 :=
  rfl

/-- Dimensionless diffusant concentration `u(τ, z) = m(x_ref² τ / D, x_ref z) / m_ref`. -/
def rescaleConc (m : ℝ → ℝ → ℝ) (xRef D mRef : ℝ) (τ z : ℝ) : ℝ :=
  m (xRef ^ 2 / D * τ) (xRef * z) / mRef

/-- Definitional expansion of `rescaleConc`. -/
theorem rescaleConc_def (m : ℝ → ℝ → ℝ) (xRef D mRef : ℝ) (τ z : ℝ) :
    rescaleConc m xRef D mRef τ z = m (xRef ^ 2 / D * τ) (xRef * z) / mRef :=
  rfl

@[simp, grind =]
theorem rescaleConc_apply (m : ℝ → ℝ → ℝ) (xRef D mRef : ℝ) (τ z : ℝ) :
    rescaleConc m xRef D mRef τ z = m (xRef ^ 2 / D * τ) (xRef * z) / mRef :=
  rfl

/-- Dimensionless moving front `h(τ) = s(x_ref² τ / D) / x_ref`. -/
def rescaleFront (s : ℝ → ℝ) (xRef D : ℝ) (τ : ℝ) : ℝ :=
  s (xRef ^ 2 / D * τ) / xRef

/-- Definitional expansion of `rescaleFront`. -/
theorem rescaleFront_def (s : ℝ → ℝ) (xRef D : ℝ) (τ : ℝ) :
    rescaleFront s xRef D τ = s (xRef ^ 2 / D * τ) / xRef :=
  rfl

@[simp, grind =]
theorem rescaleFront_apply (s : ℝ → ℝ) (xRef D : ℝ) (τ : ℝ) :
    rescaleFront s xRef D τ = s (xRef ^ 2 / D * τ) / xRef :=
  rfl

/-- Classical solution predicate for the dimensionless moving-boundary problem on `Q_h(T*)`:
- diffusion equation `∂_τ u - ∂_z² u = 0` in `Q_h(T*)`,
- left Robin condition `-∂_z u(τ, 0) = Bi (bDim(τ) - H u(τ, 0))`,
- right Stefan condition `-∂_z u(τ, h(τ)) = h'(τ) u(τ, h(τ))`,
- kinetic ODE `h'(τ) = A₀ (u(τ, h(τ)) - σDim(h(τ)))`,
- initial conditions `u(0, z) = u₀(z)` on `[0, h(0)]` and `h(0) = h₀`. -/
def SolvesDimensionlessModel (Bi A₀ H h₀ Tstar : ℝ) (bDim σDim u₀ : ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) (h : ℝ → ℝ) : Prop :=
  IsMovingDomainRegular h Tstar u ∧
  (∀ τ z : ℝ, (τ, z) ∈ movingDomain h Tstar →
    deriv (fun τ' ↦ u τ' z) τ -
      deriv (derivWithin (u τ) (Set.Icc 0 (h τ))) z = 0) ∧
  (∀ τ ∈ Set.Ioo 0 Tstar,
    -derivWithin (u τ) (Set.Icc 0 (h τ)) 0 = Bi * (bDim τ - H * u τ 0)) ∧
  (∀ τ ∈ Set.Ioo 0 Tstar,
    -derivWithin (u τ) (Set.Icc 0 (h τ)) (h τ) = deriv h τ * u τ (h τ)) ∧
  (∀ τ ∈ Set.Ioo 0 Tstar,
    deriv h τ = A₀ * (u τ (h τ) - σDim (h τ))) ∧
  (∀ z ∈ Set.Icc 0 (h 0), u 0 z = u₀ z) ∧
  h 0 = h₀

/-- Definitional expansion of `SolvesDimensionlessModel`. -/
theorem solvesDimensionlessModel_def (Bi A₀ H h₀ Tstar : ℝ) (bDim σDim u₀ : ℝ → ℝ)
    (u : ℝ → ℝ → ℝ) (h : ℝ → ℝ) :
    SolvesDimensionlessModel Bi A₀ H h₀ Tstar bDim σDim u₀ u h =
      (IsMovingDomainRegular h Tstar u ∧
      (∀ τ z : ℝ, (τ, z) ∈ movingDomain h Tstar →
        deriv (fun τ' ↦ u τ' z) τ -
          deriv (derivWithin (u τ) (Set.Icc 0 (h τ))) z = 0) ∧
      (∀ τ ∈ Set.Ioo 0 Tstar,
        -derivWithin (u τ) (Set.Icc 0 (h τ)) 0 = Bi * (bDim τ - H * u τ 0)) ∧
      (∀ τ ∈ Set.Ioo 0 Tstar,
        -derivWithin (u τ) (Set.Icc 0 (h τ)) (h τ) = deriv h τ * u τ (h τ)) ∧
      (∀ τ ∈ Set.Ioo 0 Tstar,
        deriv h τ = A₀ * (u τ (h τ) - σDim (h τ))) ∧
      (∀ z ∈ Set.Icc 0 (h 0), u 0 z = u₀ z) ∧
      h 0 = h₀) :=
  rfl

/-! ### Private Rescaling Chain-Rule Helpers -/

private def scaleField (f : ℝ → ℝ → ℝ) (α β γ : ℝ) (τ z : ℝ) : ℝ :=
  γ * f (α * τ) (β * z)

private def scaleBoundary (L : ℝ → ℝ) (α β : ℝ) (τ : ℝ) : ℝ :=
  L (α * τ) / β

private lemma scaleField_inv (f : ℝ → ℝ → ℝ) {α β γ : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hγ : γ ≠ 0) :
    scaleField (scaleField f α β γ) α⁻¹ β⁻¹ γ⁻¹ = f := by
  ext t x
  simp only [scaleField]
  rw [← mul_assoc, inv_mul_cancel₀ hγ, one_mul, mul_inv_cancel_left₀ hα, mul_inv_cancel_left₀ hβ]

private lemma scaleBoundary_inv (L : ℝ → ℝ) {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    scaleBoundary (scaleBoundary L α β) α⁻¹ β⁻¹ = L := by
  ext t
  simp [scaleBoundary, mul_inv_cancel_left₀ hα, div_inv_eq_mul, div_mul_cancel₀ _ hβ]

private lemma hasDerivAt_linear_mul {c : ℝ} (t : ℝ) :
    HasDerivAt (fun τ ↦ c * τ) c t := by
  simpa using (hasDerivAt_id t).const_mul c

private lemma deriv_comp_linear_time (g : ℝ → ℝ) {α : ℝ} (hα : α ≠ 0) (τ : ℝ) :
    deriv (fun τ' ↦ g (α * τ')) τ = α * deriv g (α * τ) := by
  by_cases hg : DifferentiableAt ℝ g (α * τ)
  · have hd : HasDerivAt (fun τ' ↦ g (α * τ')) (deriv g (α * τ) * α) τ :=
      hg.hasDerivAt.comp τ (hasDerivAt_linear_mul τ)
    rw [hd.deriv, mul_comm]
  · have hng : ¬ DifferentiableAt ℝ (fun τ' ↦ g (α * τ')) τ := by
      intro hcomp
      let g₁ : ℝ → ℝ := fun τ' ↦ g (α * τ')
      have hinv : g = fun t ↦ g₁ (α⁻¹ * t) := by
        ext t; simp [g₁, mul_inv_cancel_left₀ hα]
      have hlin : HasDerivAt (fun t : ℝ ↦ α⁻¹ * t) α⁻¹ (α * τ) := hasDerivAt_linear_mul (α * τ)
      have hcomp' : DifferentiableAt ℝ g₁ (α⁻¹ * (α * τ)) := by
        rw [inv_mul_cancel_left₀ hα]
        exact hcomp
      exact hg (hinv ▸ hcomp'.comp (α * τ) hlin.differentiableAt)
    rw [deriv_zero_of_not_differentiableAt hg, deriv_zero_of_not_differentiableAt hng, mul_zero]

private lemma derivWithin_scale_space (f : ℝ → ℝ → ℝ) (L : ℝ → ℝ)
    {α β γ : ℝ} (hβ : 0 < β) (τ : ℝ) (hL : 0 < L (α * τ))
    (hd : DifferentiableOn ℝ (f (α * τ)) (Set.Icc 0 (L (α * τ))))
    {z : ℝ} (hz : z ∈ Set.Icc 0 (scaleBoundary L α β τ)) :
    derivWithin (scaleField f α β γ τ) (Set.Icc 0 (scaleBoundary L α β τ)) z =
      (γ * β) * derivWithin (f (α * τ)) (Set.Icc 0 (L (α * τ))) (β * z) := by
  rw [scaleBoundary] at hz ⊢
  have hz_mem : β * z ∈ Set.Icc 0 (L (α * τ)) :=
    ⟨mul_nonneg hβ.le hz.1,
      (mul_le_mul_of_nonneg_left hz.2 hβ.le).trans_eq (mul_div_cancel₀ _ hβ.ne')⟩
  have hdf : HasDerivWithinAt (f (α * τ))
      (derivWithin (f (α * τ)) (Set.Icc 0 (L (α * τ))) (β * z))
      (Set.Icc 0 (L (α * τ))) (β * z) :=
    (hd (β * z) hz_mem).hasDerivWithinAt
  have hlin : HasDerivWithinAt (fun y : ℝ ↦ β * y) β (Set.Icc 0 (L (α * τ) / β)) z := by
    simpa using (hasDerivWithinAt_id z (Set.Icc 0 (L (α * τ) / β))).const_mul β
  have hcomp : HasDerivWithinAt (scaleField f α β γ τ)
      (γ * (derivWithin (f (α * τ)) (Set.Icc 0 (L (α * τ))) (β * z) * β))
      (Set.Icc 0 (L (α * τ) / β)) z :=
    (hdf.comp z hlin (fun y hy ↦
      ⟨mul_nonneg hβ.le hy.1,
        (mul_le_mul_of_nonneg_left hy.2 hβ.le).trans_eq (mul_div_cancel₀ _ hβ.ne')⟩)).const_mul γ
  rw [hcomp.derivWithin (uniqueDiffOn_Icc (div_pos hL hβ) z hz)]
  ring

private lemma second_deriv_scale_space (f : ℝ → ℝ → ℝ) (L : ℝ → ℝ)
    {α β γ : ℝ} (hβ : 0 < β) (τ : ℝ) (hL : 0 < L (α * τ))
    (hd : DifferentiableOn ℝ (f (α * τ)) (Set.Icc 0 (L (α * τ))))
    {z : ℝ} (hz : z ∈ Set.Ioo 0 (scaleBoundary L α β τ)) :
    deriv (derivWithin (scaleField f α β γ τ) (Set.Icc 0 (scaleBoundary L α β τ))) z =
      (γ * β ^ 2) * deriv (derivWithin (f (α * τ)) (Set.Icc 0 (L (α * τ)))) (β * z) := by
  have hnhds : Set.Icc 0 (scaleBoundary L α β τ) ∈ nhds z :=
    mem_nhds_iff.mpr ⟨Set.Ioo 0 (scaleBoundary L α β τ), Ioo_subset_Icc_self, isOpen_Ioo, hz⟩
  have hev : (fun y ↦ derivWithin (scaleField f α β γ τ) (Set.Icc 0 (scaleBoundary L α β τ)) y)
      =ᶠ[nhds z]
      (fun y ↦ (γ * β) * derivWithin (f (α * τ)) (Set.Icc 0 (L (α * τ))) (β * y)) := by
    filter_upwards [hnhds] with y hy
    exact derivWithin_scale_space f L hβ τ hL hd hy
  rw [hev.deriv.eq_of_nhds, deriv_const_mul_field, deriv_comp_linear_time _ hβ.ne' z]
  ring

private lemma isMovingDomainRegular_scale_of (f : ℝ → ℝ → ℝ) (L : ℝ → ℝ)
    {α β γ T : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hR : IsMovingDomainRegular L T f) :
    IsMovingDomainRegular (scaleBoundary L α β) (T / α) (scaleField f α β γ) := by
  obtain ⟨hL0, hLpos, hLcont, hLdiff, hfCont, hfDiff, hfInt⟩ := hR
  have hSpace : ∀ τ ∈ Set.Ioo 0 (T / α),
      DifferentiableOn ℝ (scaleField f α β γ τ) (Set.Icc 0 (scaleBoundary L α β τ)) := by
    intro τ hτ z hz
    have ht : α * τ ∈ Set.Ioo 0 T :=
      ⟨mul_pos hα hτ.1, (mul_lt_mul_of_pos_left hτ.2 hα).trans_eq (mul_div_cancel₀ T hα.ne')⟩
    refine DifferentiableWithinAt.const_mul ?_ γ
    refine (hfDiff (α * τ) ht (β * z) ?_).comp z (differentiableWithinAt_id.const_mul β) ?_
    · rw [scaleBoundary] at hz
      exact ⟨mul_nonneg hβ.le hz.1,
        (mul_le_mul_of_nonneg_left hz.2 hβ.le).trans_eq (mul_div_cancel₀ _ hβ.ne')⟩
    · intro y hy
      rw [scaleBoundary] at hy
      exact ⟨mul_nonneg hβ.le hy.1,
        (mul_le_mul_of_nonneg_left hy.2 hβ.le).trans_eq (mul_div_cancel₀ _ hβ.ne')⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, hSpace, ?_⟩
  · simpa [scaleBoundary] using div_pos hL0 hβ
  · intro τ hτ
    have ht : α * τ ∈ Set.Icc 0 T := ⟨mul_nonneg hα.le hτ.1,
      (mul_le_mul_of_nonneg_left hτ.2 hα.le).trans_eq (mul_div_cancel₀ T hα.ne')⟩
    simpa [scaleBoundary] using div_pos (hLpos (α * τ) ht) hβ
  · have hmap : Continuous (fun τ : ℝ ↦ α * τ) := continuous_const.mul continuous_id
    have hc : ContinuousOn (fun τ : ℝ ↦ L (α * τ)) (Set.Icc 0 (T / α)) :=
      hLcont.comp hmap.continuousOn fun τ hτ ↦ ⟨mul_nonneg hα.le hτ.1,
        (mul_le_mul_of_nonneg_left hτ.2 hα.le).trans_eq (mul_div_cancel₀ T hα.ne')⟩
    exact hc.div_const β
  · intro τ hτ
    have ht : α * τ ∈ Set.Ioo 0 T :=
      ⟨mul_pos hα hτ.1, (mul_lt_mul_of_pos_left hτ.2 hα).trans_eq (mul_div_cancel₀ T hα.ne')⟩
    have hd : DifferentiableAt ℝ L (α * τ) :=
      (hLdiff (α * τ) ht).differentiableAt (isOpen_Ioo.mem_nhds ht)
    have hcomp : DifferentiableAt ℝ (fun τ' ↦ L (α * τ') / β) τ :=
      (hd.comp τ ((differentiableAt_id).const_mul α)).div_const β
    exact hcomp.differentiableWithinAt
  · have hmap : Continuous (fun p : ℝ × ℝ ↦ (α * p.1, β * p.2)) :=
      (continuous_const.mul continuous_fst).prodMk (continuous_const.mul continuous_snd)
    have hc : ContinuousOn (fun p : ℝ × ℝ ↦ Function.uncurry f (α * p.1, β * p.2))
        (closedMovingDomain (scaleBoundary L α β) (T / α)) := by
      refine hfCont.comp hmap.continuousOn fun p hp ↦ ?_
      rw [mem_closedMovingDomain_iff] at hp ⊢
      simp only [scaleBoundary] at hp
      exact ⟨⟨mul_nonneg hα.le hp.1.1,
          (mul_le_mul_of_nonneg_left hp.1.2 hα.le).trans_eq (mul_div_cancel₀ T hα.ne')⟩,
        ⟨mul_nonneg hβ.le hp.2.1,
          (mul_le_mul_of_nonneg_left hp.2.2 hβ.le).trans_eq (mul_div_cancel₀ _ hβ.ne')⟩⟩
    have hfun : Function.uncurry (scaleField f α β γ) =
        fun p : ℝ × ℝ ↦ γ * Function.uncurry f (α * p.1, β * p.2) := by
      ext ⟨τ', z'⟩; rfl
    rw [hfun]
    exact continuousOn_const.mul hc
  · intro τ hτ z hz
    have ht : α * τ ∈ Set.Ioo 0 T :=
      ⟨mul_pos hα hτ.1, (mul_lt_mul_of_pos_left hτ.2 hα).trans_eq (mul_div_cancel₀ T hα.ne')⟩
    have hx : β * z ∈ Set.Ioo 0 (L (α * τ)) := by
      rw [scaleBoundary] at hz
      exact ⟨mul_pos hβ hz.1,
        (mul_lt_mul_of_pos_left hz.2 hβ).trans_eq (mul_div_cancel₀ _ hβ.ne')⟩
    obtain ⟨hdu, hdw⟩ := hfInt (α * τ) ht (β * z) hx
    refine ⟨?_, ?_⟩
    · let A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
        (α • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (β • ContinuousLinearMap.snd ℝ ℝ ℝ)
      have hfun : Function.uncurry (scaleField f α β γ) =
          fun p : ℝ × ℝ ↦ γ * Function.uncurry f (A p) := by
        ext ⟨τ', z'⟩; simp [scaleField, A]
      rw [hfun]
      exact (hdu.comp (τ, z) A.differentiableAt).const_mul γ
    · have hLs : 0 < L (α * τ) := hLpos (α * τ) (Ioo_subset_Icc_self ht)
      have hnhds : Set.Icc 0 (scaleBoundary L α β τ) ∈ nhds z :=
        mem_nhds_iff.mpr ⟨Set.Ioo 0 (scaleBoundary L α β τ), Ioo_subset_Icc_self, isOpen_Ioo, hz⟩
      have hhev : (fun y ↦ derivWithin (scaleField f α β γ τ)
          (Set.Icc 0 (scaleBoundary L α β τ)) y) =ᶠ[nhds z]
          (fun y ↦ (γ * β) * derivWithin (f (α * τ)) (Set.Icc 0 (L (α * τ))) (β * y)) := by
        filter_upwards [hnhds] with y hy
        exact derivWithin_scale_space f L hβ τ hLs (hfDiff (α * τ) ht) hy
      exact ((hdw.comp z ((differentiableAt_id).const_mul β)).const_mul
        (γ * β)).congr_of_eventuallyEq (by simpa [Function.comp_def] using hhev)

private lemma isMovingDomainRegular_scale (f : ℝ → ℝ → ℝ) (L : ℝ → ℝ)
    {α β γ T : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : γ ≠ 0) :
    IsMovingDomainRegular (scaleBoundary L α β) (T / α) (scaleField f α β γ) ↔
      IsMovingDomainRegular L T f := by
  refine ⟨fun hR ↦ ?_, isMovingDomainRegular_scale_of f L hα hβ⟩
  have hback := isMovingDomainRegular_scale_of (scaleField f α β γ) (scaleBoundary L α β)
    (inv_pos.mpr hα) (inv_pos.mpr hβ) (γ := γ⁻¹) hR
  rwa [scaleField_inv f hα.ne' hβ.ne' hγ, scaleBoundary_inv L hα.ne' hβ.ne',
    div_inv_eq_mul, div_mul_cancel₀ T hα.ne'] at hback

/-- **Non-dimensionalization equivalence theorem**: for `D > 0`, `x_ref > 0`, `m_ref > 0`,
`(m, s)` solves the dimensional moving-boundary problem on `(0, T)` if and only if the rescaled
pair `(rescaleConc m xRef D mRef, rescaleFront s xRef D)` solves the dimensionless moving-boundary
problem on `(0, T*)` with Biot number `Bi = β x_ref / D` and Thiele modulus
`A₀ = (x_ref / D) m_ref a₀`. -/
theorem solvesDimensionlessModel_iff_solvesDimensionalModel
    {D β a₀ H s₀ T xRef mRef : ℝ} (hD : 0 < D) (hxRef : 0 < xRef) (hmRef : 0 < mRef)
    (b σ m₀ : ℝ → ℝ) (m : ℝ → ℝ → ℝ) (s : ℝ → ℝ) :
    SolvesDimensionlessModel (biotNumber β xRef D) (thieleModulus xRef D mRef a₀) H
        (s₀ / xRef) (dimensionlessTime T D xRef)
        (fun τ ↦ b (xRef ^ 2 / D * τ) / mRef) (fun η ↦ σ (xRef * η) / mRef)
        (fun z ↦ m₀ (xRef * z) / mRef)
        (rescaleConc m xRef D mRef) (rescaleFront s xRef D) ↔
      SolvesDimensionalModel D β a₀ H s₀ T b σ m₀ m s := by
  let α : ℝ := xRef ^ 2 / D
  have hα : 0 < α := div_pos (sq_pos_of_pos hxRef) hD
  have hT_eq : dimensionlessTime T D xRef = T / α := by
    simp only [dimensionlessTime_def, α]; field_simp [hD.ne', hxRef.ne']
  have hField_eq : rescaleConc m xRef D mRef = scaleField m α xRef mRef⁻¹ := by
    ext τ z; simp [rescaleConc_apply, scaleField, α, div_eq_inv_mul, mul_comm]
  have hFront_eq : rescaleFront s xRef D = scaleBoundary s α xRef := by
    ext τ; simp [rescaleFront_apply, scaleBoundary, α]
  rw [solvesDimensionlessModel_def, solvesDimensionalModel_def, hT_eq, hField_eq, hFront_eq]
  have hReg := isMovingDomainRegular_scale m s (T := T) hα hxRef (inv_pos.mpr hmRef).ne'
  constructor
  · rintro ⟨hR, hPDE, hBC0, hBCs, hODE, hInitM, hInitS⟩
    have hR' : IsMovingDomainRegular s T m := hReg.mp hR
    have hLpos := hR'.2.1
    have hfDiff := hR'.2.2.2.2.2.1
    refine ⟨hR', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t x htx
      rw [mem_movingDomain_iff] at htx
      have hτ : t / α ∈ Set.Ioo 0 (T / α) :=
        ⟨div_pos htx.1.1 hα, div_lt_div_of_pos_right htx.1.2 hα⟩
      have hz : x / xRef ∈ Set.Ioo 0 (scaleBoundary s α xRef (t / α)) := by
        simp only [scaleBoundary, mul_div_cancel₀ _ hα.ne']
        exact ⟨div_pos htx.2.1 hxRef, div_lt_div_of_pos_right htx.2.2 hxRef⟩
      have hpde := hPDE (t / α) (x / xRef) ⟨hτ, hz⟩
      have hdt : deriv (fun τ' ↦ scaleField m α xRef mRef⁻¹ τ' (x / xRef)) (t / α) =
          (α / mRef) * deriv (fun t' ↦ m t' x) t := by
        have hfn : (fun τ' ↦ scaleField m α xRef mRef⁻¹ τ' (x / xRef)) =
            fun τ' ↦ mRef⁻¹ * m (α * τ') x := by
          ext τ'; simp [scaleField, mul_div_cancel₀ _ hxRef.ne']
        rw [hfn, deriv_const_mul_field, deriv_comp_linear_time (fun t' ↦ m t' x) hα.ne' (t / α),
          mul_div_cancel₀ _ hα.ne']
        ring
      have hLs : 0 < s t := hLpos t (Ioo_subset_Icc_self htx.1)
      have hdxx := second_deriv_scale_space m s (α := α) (β := xRef) (γ := mRef⁻¹)
        hxRef (t / α) (by rwa [mul_div_cancel₀ _ hα.ne'])
        (by rw [mul_div_cancel₀ _ hα.ne']; exact hfDiff t htx.1) hz
      rw [mul_div_cancel₀ _ hα.ne', mul_div_cancel₀ _ hxRef.ne'] at hdxx
      rw [hdt, hdxx] at hpde
      have hfac : (α / mRef) * deriv (fun t' ↦ m t' x) t -
          (mRef⁻¹ * xRef ^ 2) * deriv (derivWithin (m t) (Set.Icc 0 (s t))) x =
          (α / mRef) * (deriv (fun t' ↦ m t' x) t -
            D * deriv (derivWithin (m t) (Set.Icc 0 (s t))) x) := by
        simp only [α]; field_simp [hD.ne', hmRef.ne']
      rw [hfac, mul_eq_zero] at hpde
      exact hpde.resolve_left (div_pos hα hmRef).ne'
    · intro t ht
      have hτ : t / α ∈ Set.Ioo 0 (T / α) := ⟨div_pos ht.1 hα, div_lt_div_of_pos_right ht.2 hα⟩
      have hbc := hBC0 (t / α) hτ
      have hLs : 0 < s t := hLpos t (Ioo_subset_Icc_self ht)
      have hdx0 := derivWithin_scale_space m s (α := α) (β := xRef) (γ := mRef⁻¹)
        hxRef (t / α) (by rwa [mul_div_cancel₀ _ hα.ne'])
        (by rw [mul_div_cancel₀ _ hα.ne']; exact hfDiff t ht)
        ⟨le_rfl, by rw [scaleBoundary, mul_div_cancel₀ _ hα.ne']; exact div_nonneg hLs.le hxRef.le⟩
      rw [mul_div_cancel₀ _ hα.ne', mul_zero] at hdx0
      rw [hdx0] at hbc
      simp only [biotNumber_def, scaleField, α, mul_div_cancel₀ _ hα.ne', mul_zero] at hbc
      have hlhs : -(mRef⁻¹ * xRef * derivWithin (m t) (Set.Icc 0 (s t)) 0) =
          (xRef / (D * mRef)) * (-D * derivWithin (m t) (Set.Icc 0 (s t)) 0) := by
        field_simp [hD.ne', hmRef.ne']
      have hrhs : β * xRef / D * (b t / mRef - H * (mRef⁻¹ * m t 0)) =
          (xRef / (D * mRef)) * (β * (b t - H * m t 0)) := by
        field_simp [hD.ne', hmRef.ne']
      rw [hlhs, hrhs] at hbc
      exact mul_left_cancel₀ (div_pos hxRef (mul_pos hD hmRef)).ne' hbc
    · intro t ht
      have hτ : t / α ∈ Set.Ioo 0 (T / α) := ⟨div_pos ht.1 hα, div_lt_div_of_pos_right ht.2 hα⟩
      have hbc := hBCs (t / α) hτ
      have hLs : 0 < s t := hLpos t (Ioo_subset_Icc_self ht)
      have hsc : scaleBoundary s α xRef (t / α) = s t / xRef := by
        simp [scaleBoundary, mul_div_cancel₀ _ hα.ne']
      have hdxs := derivWithin_scale_space m s (α := α) (β := xRef) (γ := mRef⁻¹)
        hxRef (t / α) (by rwa [mul_div_cancel₀ _ hα.ne'])
        (by rw [mul_div_cancel₀ _ hα.ne']; exact hfDiff t ht)
        ⟨by rw [hsc]; exact div_nonneg hLs.le hxRef.le, le_rfl⟩
      rw [mul_div_cancel₀ _ hα.ne', hsc, mul_div_cancel₀ _ hxRef.ne'] at hdxs
      have hds : deriv (scaleBoundary s α xRef) (t / α) = (α / xRef) * deriv s t := by
        have hfn : scaleBoundary s α xRef = fun τ' ↦ xRef⁻¹ * s (α * τ') := by
          ext τ'; simp [scaleBoundary, div_eq_inv_mul, mul_comm]
        rw [hfn, deriv_const_mul_field, deriv_comp_linear_time s hα.ne' (t / α),
          mul_div_cancel₀ _ hα.ne']
        ring
      rw [hsc, hdxs, hds] at hbc
      simp only [scaleField, α, mul_div_cancel₀ _ hα.ne', mul_div_cancel₀ _ hxRef.ne'] at hbc
      have hlhs : -(mRef⁻¹ * xRef * derivWithin (m t) (Set.Icc 0 (s t)) (s t)) =
          (xRef / (D * mRef)) * (-D * derivWithin (m t) (Set.Icc 0 (s t)) (s t)) := by
        field_simp [hD.ne', hmRef.ne']
      have hrhs : α / xRef * deriv s t * (mRef⁻¹ * m t (s t)) =
          (xRef / (D * mRef)) * (deriv s t * m t (s t)) := by
        simp only [α]; field_simp [hD.ne', hxRef.ne', hmRef.ne']
      rw [hlhs, hrhs] at hbc
      exact mul_left_cancel₀ (div_pos hxRef (mul_pos hD hmRef)).ne' hbc
    · intro t ht
      have hτ : t / α ∈ Set.Ioo 0 (T / α) := ⟨div_pos ht.1 hα, div_lt_div_of_pos_right ht.2 hα⟩
      have hode := hODE (t / α) hτ
      have hds : deriv (scaleBoundary s α xRef) (t / α) = (α / xRef) * deriv s t := by
        have hfn : scaleBoundary s α xRef = fun τ' ↦ xRef⁻¹ * s (α * τ') := by
          ext τ'; simp [scaleBoundary, div_eq_inv_mul, mul_comm]
        rw [hfn, deriv_const_mul_field, deriv_comp_linear_time s hα.ne' (t / α),
          mul_div_cancel₀ _ hα.ne']
        ring
      rw [hds] at hode
      simp only [thieleModulus_def, scaleField, scaleBoundary, α,
        mul_div_cancel₀ _ hα.ne', mul_div_cancel₀ _ hxRef.ne'] at hode
      have hrhs : xRef / D * mRef * a₀ * (mRef⁻¹ * m t (s t) - σ (s t) / mRef) =
          (α / xRef) * (a₀ * (m t (s t) - σ (s t))) := by
        simp only [α]; field_simp [hD.ne', hxRef.ne', hmRef.ne']
      rw [hrhs] at hode
      exact mul_left_cancel₀ (div_pos hα hxRef).ne' hode
    · intro x hx
      have hz : x / xRef ∈ Set.Icc 0 (scaleBoundary s α xRef 0) := by
        simp only [scaleBoundary, mul_zero]
        exact ⟨div_nonneg hx.1 hxRef.le, div_le_div_of_nonneg_right hx.2 hxRef.le⟩
      have hi := hInitM (x / xRef) hz
      simp only [scaleField, mul_zero, mul_div_cancel₀ _ hxRef.ne'] at hi
      exact mul_left_cancel₀ (inv_ne_zero hmRef.ne') (hi.trans (div_eq_inv_mul (m₀ x) mRef))
    · simp only [scaleBoundary, mul_zero] at hInitS
      exact mul_right_cancel₀ hxRef.ne' ((div_eq_div_iff hxRef.ne' hxRef.ne').mp hInitS)
  · rintro ⟨hR, hPDE, hBC0, hBCs, hODE, hInitM, hInitS⟩
    have hR' := hReg.mpr hR
    have hLpos := hR.2.1
    have hfDiff := hR.2.2.2.2.2.1
    refine ⟨hR', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro τ z hτz
      rw [mem_movingDomain_iff] at hτz
      have ht : α * τ ∈ Set.Ioo 0 T :=
        ⟨mul_pos hα hτz.1.1,
          (mul_lt_mul_of_pos_left hτz.1.2 hα).trans_eq (mul_div_cancel₀ T hα.ne')⟩
      have hx : xRef * z ∈ Set.Ioo 0 (s (α * τ)) := by
        rw [scaleBoundary] at hτz
        exact ⟨mul_pos hxRef hτz.2.1,
          (mul_lt_mul_of_pos_left hτz.2.2 hxRef).trans_eq (mul_div_cancel₀ _ hxRef.ne')⟩
      have hpde := hPDE (α * τ) (xRef * z) ⟨ht, hx⟩
      have hdt : deriv (fun τ' ↦ scaleField m α xRef mRef⁻¹ τ' z) τ =
          (α / mRef) * deriv (fun t' ↦ m t' (xRef * z)) (α * τ) := by
        have hfn : (fun τ' ↦ scaleField m α xRef mRef⁻¹ τ' z) =
            fun τ' ↦ mRef⁻¹ * m (α * τ') (xRef * z) := by
          ext τ'; simp [scaleField]
        rw [hfn, deriv_const_mul_field, deriv_comp_linear_time (fun t' ↦ m t' (xRef * z)) hα.ne' τ]
        ring
      have hLs : 0 < s (α * τ) := hLpos (α * τ) (Ioo_subset_Icc_self ht)
      have hdxx := second_deriv_scale_space m s (α := α) (β := xRef) (γ := mRef⁻¹)
        hxRef τ hLs (hfDiff (α * τ) ht) hτz.2
      rw [hdt, hdxx]
      have hfac : (α / mRef) * deriv (fun t' ↦ m t' (xRef * z)) (α * τ) -
          (mRef⁻¹ * xRef ^ 2) * deriv (derivWithin (m (α * τ)) (Set.Icc 0 (s (α * τ)))) (xRef * z) =
          (α / mRef) * (deriv (fun t' ↦ m t' (xRef * z)) (α * τ) -
            D * deriv (derivWithin (m (α * τ)) (Set.Icc 0 (s (α * τ)))) (xRef * z)) := by
        simp only [α]; field_simp [hD.ne', hmRef.ne']
      rw [hfac, hpde, mul_zero]
    · intro τ hτ
      have ht : α * τ ∈ Set.Ioo 0 T :=
        ⟨mul_pos hα hτ.1, (mul_lt_mul_of_pos_left hτ.2 hα).trans_eq (mul_div_cancel₀ T hα.ne')⟩
      have hbc := hBC0 (α * τ) ht
      have hLs : 0 < s (α * τ) := hLpos (α * τ) (Ioo_subset_Icc_self ht)
      have hdx0 := derivWithin_scale_space m s (α := α) (β := xRef) (γ := mRef⁻¹)
        hxRef τ hLs (hfDiff (α * τ) ht)
        ⟨le_rfl, by rw [scaleBoundary]; exact div_nonneg hLs.le hxRef.le⟩
      rw [mul_zero] at hdx0
      rw [hdx0]
      simp only [biotNumber_def, scaleField, α, mul_zero]
      have hlhs : -(mRef⁻¹ * xRef * derivWithin (m (α * τ)) (Set.Icc 0 (s (α * τ))) 0) =
          (xRef / (D * mRef)) * (-D * derivWithin (m (α * τ)) (Set.Icc 0 (s (α * τ))) 0) := by
        field_simp [hD.ne', hmRef.ne']
      have hrhs : β * xRef / D * (b (α * τ) / mRef - H * (mRef⁻¹ * m (α * τ) 0)) =
          (xRef / (D * mRef)) * (β * (b (α * τ) - H * m (α * τ) 0)) := by
        field_simp [hD.ne', hmRef.ne']
      rw [hlhs, hrhs, hbc]
    · intro τ hτ
      have ht : α * τ ∈ Set.Ioo 0 T :=
        ⟨mul_pos hα hτ.1, (mul_lt_mul_of_pos_left hτ.2 hα).trans_eq (mul_div_cancel₀ T hα.ne')⟩
      have hbc := hBCs (α * τ) ht
      have hLs : 0 < s (α * τ) := hLpos (α * τ) (Ioo_subset_Icc_self ht)
      have hdxs := derivWithin_scale_space m s (α := α) (β := xRef) (γ := mRef⁻¹)
        hxRef τ hLs (hfDiff (α * τ) ht)
        ⟨by rw [scaleBoundary]; exact div_nonneg hLs.le hxRef.le, le_rfl⟩
      have hsc : xRef * scaleBoundary s α xRef τ = s (α * τ) := by
        rw [scaleBoundary]; exact mul_div_cancel₀ _ hxRef.ne'
      rw [hsc] at hdxs
      have hds : deriv (scaleBoundary s α xRef) τ = (α / xRef) * deriv s (α * τ) := by
        have hfn : scaleBoundary s α xRef = fun τ' ↦ xRef⁻¹ * s (α * τ') := by
          ext τ'; simp [scaleBoundary, div_eq_inv_mul, mul_comm]
        rw [hfn, deriv_const_mul_field, deriv_comp_linear_time s hα.ne' τ]
        ring
      rw [hdxs, hds]
      simp only [scaleField, α, hsc]
      have hlhs :
          -(mRef⁻¹ * xRef * derivWithin (m (α * τ)) (Set.Icc 0 (s (α * τ))) (s (α * τ))) =
          (xRef / (D * mRef)) *
            (-D * derivWithin (m (α * τ)) (Set.Icc 0 (s (α * τ))) (s (α * τ))) := by
        field_simp [hD.ne', hmRef.ne']
      have hrhs : α / xRef * deriv s (α * τ) * (mRef⁻¹ * m (α * τ) (s (α * τ))) =
          (xRef / (D * mRef)) * (deriv s (α * τ) * m (α * τ) (s (α * τ))) := by
        simp only [α]; field_simp [hD.ne', hxRef.ne', hmRef.ne']
      rw [hlhs, hrhs, hbc]
    · intro τ hτ
      have ht : α * τ ∈ Set.Ioo 0 T :=
        ⟨mul_pos hα hτ.1, (mul_lt_mul_of_pos_left hτ.2 hα).trans_eq (mul_div_cancel₀ T hα.ne')⟩
      have hode := hODE (α * τ) ht
      have hds : deriv (scaleBoundary s α xRef) τ = (α / xRef) * deriv s (α * τ) := by
        have hfn : scaleBoundary s α xRef = fun τ' ↦ xRef⁻¹ * s (α * τ') := by
          ext τ'; simp [scaleBoundary, div_eq_inv_mul, mul_comm]
        rw [hfn, deriv_const_mul_field, deriv_comp_linear_time s hα.ne' τ]
        ring
      rw [hds]
      have hsc : xRef * scaleBoundary s α xRef τ = s (α * τ) := by
        rw [scaleBoundary]; exact mul_div_cancel₀ _ hxRef.ne'
      simp only [thieleModulus_def, scaleField, α, hsc]
      have hrhs : xRef / D * mRef * a₀ * (mRef⁻¹ * m (α * τ) (s (α * τ)) - σ (s (α * τ)) / mRef) =
          (α / xRef) * (a₀ * (m (α * τ) (s (α * τ)) - σ (s (α * τ)))) := by
        simp only [α]; field_simp [hD.ne', hxRef.ne', hmRef.ne']
      rw [hrhs, hode]
    · intro z hz
      simp only [scaleBoundary, mul_zero] at hz
      have hx : xRef * z ∈ Set.Icc 0 (s 0) :=
        ⟨mul_nonneg hxRef.le hz.1,
          (mul_le_mul_of_nonneg_left hz.2 hxRef.le).trans_eq (mul_div_cancel₀ _ hxRef.ne')⟩
      simp only [scaleField, mul_zero, hInitM (xRef * z) hx, inv_mul_eq_div]
    · simp only [scaleBoundary, mul_zero, hInitS]

/-- When the initial concentration `m₀` is spatially uniform (`m₀(x) = m₀_const > 0`) and
`m_ref = m₀_const`, the dimensionless initial concentration equals `1` identically. -/
theorem rescaleConc_init_eq_one {m : ℝ → ℝ → ℝ} {xRef D m₀Const : ℝ}
    (hm₀ : m₀Const ≠ 0) (hinit : ∀ x, m 0 x = m₀Const) (z : ℝ) :
    rescaleConc m xRef D m₀Const 0 z = 1 := by
  simp [rescaleConc_apply, hinit, div_self hm₀]

end Papers.arxiv_2012_07591
end
