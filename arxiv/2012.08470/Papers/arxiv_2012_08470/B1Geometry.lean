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

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Model B1 Geometry, Bianchi III Killing Algebra, and Coordinate Degenerations

This module formalizes the Lorentzian geometry, Killing vector fields, Bianchi type III spatial
homogeneity subalgebra, and degenerations of the spatially homogeneous wave-like Shapovalov type II
spacetime model B1 from `arXiv:2012.08470` (Osetrin, Osetrin, and Filippov, *J. Math. Phys.* 2021):
$$ds^2 = \frac{1}{(x^3)^2}
  \left(2\,dx^0 dx^1 + (x^0 - \alpha)^{1-\beta}(x^0 + \alpha)^{1+\beta}(dx^2)^2 + (dx^3)^2\right)$$
on the open coordinate chart $x^0 > |\alpha|$, $x^3 \ne 0$.

## Main declarations

- `Papers.arxiv_2012_08470.b1Domain`, `b1Profile`, `b1Matrix`, `b1Metric`, `b1Matrix_det`,
  `isLorentzianMetric_b1Metric`: open chart `{x | |α| < x 0 ∧ x 3 ≠ 0}`, smooth positive wave
  profile `(t - α) ^ (1 - β) * (t + α) ^ (1 + β)` and its derivative, metric determinant
  `-(x 0 - α)^(1 - β) (x 0 + α)^(1 + β) / (x 3)^8`, and signature `(3, 1)`.
- `Papers.arxiv_2012_08470.b1KillingX₀`, `b1KillingX₁`, `b1KillingX₂`, `b1KillingX₃`
  (`b1KillingX₀_def`, `b1KillingX₁_def`, `b1KillingX₂_def`, `b1KillingX₃_def`),
  `isKillingField_b1KillingX₀`, `isKillingField_b1KillingX₁`, `isKillingField_b1KillingX₂`,
  `isKillingField_b1KillingX₃`, `isBianchiIIIKillingFrame_b1`,
  `b1SpatialHomogeneitySubalgebra`, `b1SpatialHomogeneityEquiv`,
  `b1SpatialOrbit_finrank_eq_three`, `b1SpatialOrbitWitness_spacelike`: four Killing fields,
  pointwise linear independence, coordinate and manifold Lie brackets, genuine `KillingAlgebra`
  spatial-homogeneity Lie subalgebra and Bianchi III `LieEquiv ℝ`, 3D tangent orbit rank, and a
  strictly spacelike 3D spatial-homogeneity orbit witness for `α ≠ 0`.
- `Papers.arxiv_2012_08470.b1_commuting_degeneration`, `b1AbelianKillingSubalgebra`,
  `isLieAbelian_b1AbelianKillingSubalgebra`, `b1DegenerateCoordSq`, `b1DegenerateCoordZero`,
  `exists_oneVarCoordTransform_b1`: commuting degeneration and abelian Killing subalgebra when
  `α β = 0`, and explicit coordinate transformations reducing the metric to a single-variable
  metric depending only on `y 3` whenever `α = 0` or `β ∈ {0, 1, -1}`.

## Source correspondence

- `main.tex` (`arXiv:2012.08470`): Section 2 Equation (6)
  (lines 101–116), Equations (7)–(8) (lines 131–160), and degeneration remarks (lines 159–160,
  228–231).

## Formalization notes

None.
-/

public section

open Bundle CovariantDerivative Filter Function Manifold Module PseudoRiemannian Set
  TauCeti.Manifold TopologicalSpace VectorField
open scoped ContDiff Manifold Matrix Topology

noncomputable section

namespace Papers.arxiv_2012_08470

private def b1CoordProj (i : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i
@[simp] private theorem b1CoordProj_apply (i : Fin 4) (v : Fin 4 → ℝ) :
    b1CoordProj i v = v i := rfl

private def mkCoordCLM4 (L : (Fin 4 → ℝ) → (Fin 4 → ℝ))
    (hadd : ∀ u v, L (u + v) = L u + L v) (hsmul : ∀ (r : ℝ) u, L (r • u) = r • L u) :
    (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  LinearMap.toContinuousLinearMap { toFun := L, map_add' := hadd, map_smul' := hsmul }
@[simp] private theorem mkCoordCLM4_apply (L : (Fin 4 → ℝ) → (Fin 4 → ℝ))
    (hadd : ∀ u v, L (u + v) = L u + L v) (hsmul : ∀ (r : ℝ) u, L (r • u) = r • L u)
    (u : Fin 4 → ℝ) : mkCoordCLM4 L hadd hsmul u = L u := rfl

private theorem hasFDerivAt_div4 {f g : (Fin 4 → ℝ) → ℝ} {df dg : (Fin 4 → ℝ) →L[ℝ] ℝ}
    {x : Fin 4 → ℝ} (hf : HasFDerivAt f df x) (hg : HasFDerivAt g dg x) (hg0 : g x ≠ 0) :
    HasFDerivAt (fun y ↦ f y / g y) ((1 / g x) • df - (f x / (g x) ^ 2) • dg) x := by
  have hinv : HasFDerivAt (fun y ↦ (g y)⁻¹) ((-(g x)⁻¹ ^ 2) • dg) x :=
    ((hasDerivAt_inv hg0).comp_hasFDerivAt x hg).congr_fderiv (by ext u; simp)
  refine ((hf.mul hinv).congr_of_eventuallyEq (Eventually.of_forall fun y ↦
    (div_eq_mul_inv (f y) (g y)).symm)).congr_fderiv ?_
  ext u; simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]; field_simp [hg0]; ring

private theorem hasFDerivAt_vec4 {f₀ f₁ f₂ f₃ : (Fin 4 → ℝ) → ℝ}
    {d₀ d₁ d₂ d₃ : (Fin 4 → ℝ) →L[ℝ] ℝ} {x : Fin 4 → ℝ}
    (h₀ : HasFDerivAt f₀ d₀ x) (h₁ : HasFDerivAt f₁ d₁ x)
    (h₂ : HasFDerivAt f₂ d₂ x) (h₃ : HasFDerivAt f₃ d₃ x)
    {D : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ)} (hD : ∀ u, D u = ![d₀ u, d₁ u, d₂ u, d₃ u]) :
    HasFDerivAt (fun y ↦ ![f₀ y, f₁ y, f₂ y, f₃ y]) D x := by
  have hsum := (((h₀.smul_const (![1, 0, 0, 0] : Fin 4 → ℝ)).add (h₁.smul_const ![0, 1, 0, 0])).add
      (h₂.smul_const ![0, 0, 1, 0])).add (h₃.smul_const ![0, 0, 0, 1])
  refine (hsum.congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by funext i; fin_cases i <;> simp)).congr_fderiv ?_
  ext u i; rw [hD u]; fin_cases i <;> simp

private theorem contDiffAt_vec4 {f₀ f₁ f₂ f₃ : (Fin 4 → ℝ) → ℝ} {x : Fin 4 → ℝ}
    (h₀ : ContDiffAt ℝ ∞ f₀ x) (h₁ : ContDiffAt ℝ ∞ f₁ x)
    (h₂ : ContDiffAt ℝ ∞ f₂ x) (h₃ : ContDiffAt ℝ ∞ f₃ x) :
    ContDiffAt ℝ ∞ (fun y ↦ ![f₀ y, f₁ y, f₂ y, f₃ y]) x := by
  have hsm := (((h₀.smul (contDiffAt_const (c := (![1, 0, 0, 0] : Fin 4 → ℝ)))).add
      (h₁.smul (contDiffAt_const (c := (![0, 1, 0, 0] : Fin 4 → ℝ))))).add
      (h₂.smul (contDiffAt_const (c := (![0, 0, 1, 0] : Fin 4 → ℝ))))).add
      (h₃.smul (contDiffAt_const (c := (![0, 0, 0, 1] : Fin 4 → ℝ))))
  exact hsm.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by funext i; fin_cases i <;> simp)

/-! ### 1. Model B1 Open Chart, Profile Function, Metric, and Lorentzian Signature -/

/-- Open coordinate chart `{x : Fin 4 → ℝ | |α| < x 0 ∧ x 3 ≠ 0}` for model B1. -/
def b1Domain (α : ℝ) : Opens (Fin 4 → ℝ) where
  carrier := {x : Fin 4 → ℝ | |α| < x 0 ∧ x 3 ≠ 0}
  is_open' :=
    (isOpen_Ioi.preimage (continuous_apply 0)).inter (isOpen_ne.preimage (continuous_apply 3))

theorem b1Domain_def (α : ℝ) :
    (b1Domain α : Set (Fin 4 → ℝ)) = {x : Fin 4 → ℝ | |α| < x 0 ∧ x 3 ≠ 0} := by
  rw [b1Domain]; rfl

@[simp] theorem mem_b1Domain {α : ℝ} {x : Fin 4 → ℝ} :
    x ∈ b1Domain α ↔ |α| < x 0 ∧ x 3 ≠ 0 := by
  change x ∈ (b1Domain α : Set (Fin 4 → ℝ)) ↔ _; rw [b1Domain_def]; rfl

/-- The open coordinate chart `b1Domain α` is nonempty for every `α : ℝ`. -/
theorem b1Domain_nonempty (α : ℝ) : (b1Domain α : Set (Fin 4 → ℝ)).Nonempty :=
  ⟨![|α| + 1, 0, 0, 1], by rw [SetLike.mem_coe, mem_b1Domain]; simp⟩

private theorem sub_pos_of_abs_lt {α t : ℝ} (ht : |α| < t) : 0 < t - α :=
  sub_pos.mpr (lt_of_le_of_lt (le_abs_self α) ht)
private theorem add_pos_of_abs_lt {α t : ℝ} (ht : |α| < t) : 0 < t + α := by
  linarith [lt_of_le_of_lt (neg_le_abs α) ht]
private theorem sq_sub_sq_pos_of_abs_lt {α t : ℝ} (ht : |α| < t) : 0 < t ^ 2 - α ^ 2 := by
  nlinarith [sub_pos_of_abs_lt ht, add_pos_of_abs_lt ht]

theorem b1Domain_x0_sub_pos {α : ℝ} {x : Fin 4 → ℝ} (hx : x ∈ b1Domain α) : 0 < x 0 - α :=
  sub_pos_of_abs_lt (mem_b1Domain.mp hx).1
theorem b1Domain_x0_add_pos {α : ℝ} {x : Fin 4 → ℝ} (hx : x ∈ b1Domain α) : 0 < x 0 + α :=
  add_pos_of_abs_lt (mem_b1Domain.mp hx).1
theorem b1Domain_x0_sq_sub_pos {α : ℝ} {x : Fin 4 → ℝ} (hx : x ∈ b1Domain α) :
    0 < (x 0) ^ 2 - α ^ 2 := sq_sub_sq_pos_of_abs_lt (mem_b1Domain.mp hx).1
theorem b1Domain_x3_ne_zero {α : ℝ} {x : Fin 4 → ℝ} (hx : x ∈ b1Domain α) : x 3 ≠ 0 :=
  (mem_b1Domain.mp hx).2

/-- Wave-profile metric coefficient `f(t) = (t - α) ^ (1 - β) * (t + α) ^ (1 + β)` of model B1. -/
def b1Profile (α β t : ℝ) : ℝ := (t - α) ^ (1 - β) * (t + α) ^ (1 + β)
theorem b1Profile_def (α β t : ℝ) :
    b1Profile α β t = (t - α) ^ (1 - β) * (t + α) ^ (1 + β) := by rw [b1Profile]
@[simp] theorem b1Profile_apply (α β t : ℝ) :
    b1Profile α β t = (t - α) ^ (1 - β) * (t + α) ^ (1 + β) := by rw [b1Profile]

/-- Positivity of `b1Profile α β t` on `|α| < t`. -/
theorem b1Profile_pos {α β t : ℝ} (ht : |α| < t) : 0 < b1Profile α β t := by
  rw [b1Profile_apply]
  exact mul_pos (Real.rpow_pos_of_pos (sub_pos_of_abs_lt ht) _)
    (Real.rpow_pos_of_pos (add_pos_of_abs_lt ht) _)

/-- Smoothness (`C^∞`) of `b1Profile α β` at every `t > |α|`. -/
theorem contDiffAt_b1Profile {α β t : ℝ} (ht : |α| < t) : ContDiffAt ℝ ∞ (b1Profile α β) t := by
  rw [show b1Profile α β = fun s : ℝ ↦ (s - α) ^ (1 - β) * (s + α) ^ (1 + β) from
    funext (b1Profile_apply α β)]
  exact ((contDiffAt_id.sub contDiffAt_const).rpow_const_of_ne (sub_pos_of_abs_lt ht).ne').mul
    ((contDiffAt_id.add contDiffAt_const).rpow_const_of_ne (add_pos_of_abs_lt ht).ne')

/-- Explicit derivative `f'(t) = 2 (t - α β) / (t² - α²) * f(t)` of `b1Profile α β` on `|α| < t`. -/
theorem hasDerivAt_b1Profile {α β t : ℝ} (ht : |α| < t) :
    HasDerivAt (b1Profile α β) (2 * (t - α * β) / (t ^ 2 - α ^ 2) * b1Profile α β t) t := by
  have hm : 0 < t - α := sub_pos_of_abs_lt ht
  have hp : 0 < t + α := add_pos_of_abs_lt ht
  have d1 := ((hasDerivAt_id t).sub_const α).rpow_const (p := 1 - β) (Or.inl hm.ne')
  have d2 := ((hasDerivAt_id t).add_const α).rpow_const (p := 1 + β) (Or.inl hp.ne')
  refine ((d1.mul d2).congr_of_eventuallyEq (Eventually.of_forall fun s ↦
    (b1Profile_apply α β s).symm)).congr_deriv ?_
  dsimp only [id_eq]
  have hr1 : (t - α) ^ (1 - β) = (t - α) ^ ((1 - β) - 1) * (t - α) := by
    rw [← Real.rpow_add_one hm.ne', sub_add_cancel]
  have hr2 : (t + α) ^ (1 + β) = (t + α) ^ ((1 + β) - 1) * (t + α) := by
    rw [← Real.rpow_add_one hp.ne', sub_add_cancel]
  rw [b1Profile_apply, hr1, hr2]
  field_simp [hm.ne', hp.ne', (sq_sub_sq_pos_of_abs_lt ht).ne']; ring

theorem deriv_b1Profile {α β t : ℝ} (ht : |α| < t) :
    deriv (b1Profile α β) t = 2 * (t - α * β) / (t ^ 2 - α ^ 2) * b1Profile α β t :=
  (hasDerivAt_b1Profile ht).deriv

/-- Coordinate metric matrix `g_{ij}(x)` of model B1. -/
def b1Matrix (α β : ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ := waveMatrix (b1Profile α β) x
theorem b1Matrix_def (α β : ℝ) (x : Fin 4 → ℝ) :
    b1Matrix α β x = waveMatrix (b1Profile α β) x := by rw [b1Matrix]
theorem b1Matrix_isSymm (α β : ℝ) (x : Fin 4 → ℝ) : (b1Matrix α β x).IsSymm := by
  rw [b1Matrix_def]; exact waveMatrix_isSymm (b1Profile α β) x
/-- Metric determinant `det(g_{ij}) = -(x⁰ - α)^{1-β} (x⁰ + α)^{1+β} / (x³)⁸` of model B1. -/
theorem b1Matrix_det (α β : ℝ) (x : Fin 4 → ℝ) :
    (b1Matrix α β x).det = -(x 0 - α) ^ (1 - β) * (x 0 + α) ^ (1 + β) / (x 3) ^ 8 := by
  rw [b1Matrix_def, waveMatrix_det, b1Profile_apply]; ring

/-- Smooth nondegenerate Lorentzian metric of model B1 on `b1Domain α`. -/
def b1Metric (α β : ℝ) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := b1Domain α) :=
  waveMetric (b1Domain α) (b1Profile α β)
    (fun _ hx ↦ contDiffAt_b1Profile (mem_b1Domain.mp hx).1)
    (fun _ hx ↦ b1Profile_pos (mem_b1Domain.mp hx).1) (fun _ hx ↦ (mem_b1Domain.mp hx).2)
theorem b1Metric_def (α β : ℝ) :
    b1Metric α β = waveMetric (b1Domain α) (b1Profile α β)
      (fun _ hx ↦ contDiffAt_b1Profile (mem_b1Domain.mp hx).1)
      (fun _ hx ↦ b1Profile_pos (mem_b1Domain.mp hx).1)
      (fun _ hx ↦ (mem_b1Domain.mp hx).2) := by rw [b1Metric]
instance instContMDiffCovariantDerivativeB1Metric (α β : ℝ) :
    ContMDiffCovariantDerivative (b1Metric α β).leviCivitaConnection ∞ :=
  (b1Metric α β).isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
@[simp] theorem b1Metric_apply (α β : ℝ) (x : b1Domain α) (u v : Fin 4 → ℝ) :
    b1Metric α β x u v = (u 0 * v 1 + u 1 * v 0 + ((x : Fin 4 → ℝ) 0 - α) ^ (1 - β) *
      ((x : Fin 4 → ℝ) 0 + α) ^ (1 + β) * (u 2 * v 2) + u 3 * v 3) / ((x : Fin 4 → ℝ) 3) ^ 2 := by
  rw [b1Metric_def, waveMetric_apply, b1Profile_apply]
theorem b1Metric_apply_profile (α β : ℝ) (x : b1Domain α) (u v : Fin 4 → ℝ) :
    b1Metric α β x u v = (u 0 * v 1 + u 1 * v 0 + b1Profile α β ((x : Fin 4 → ℝ) 0) * (u 2 * v 2) +
      u 3 * v 3) / ((x : Fin 4 → ℝ) 3) ^ 2 := by rw [b1Metric_def, waveMetric_apply]
/-- Model B1 has Lorentzian signature `(3, 1)` everywhere on `b1Domain α`. -/
theorem isLorentzianMetric_b1Metric (α β : ℝ) : IsLorentzianMetric 3 (b1Metric α β) := by
  rw [b1Metric_def]; exact isLorentzianMetric_waveMetric (b1Domain α) (b1Profile α β) _ _ _

/-! ### 2. Killing Vector Fields, Bianchi III Structure, and Spacelike 3D Orbit -/

/-- First Killing vector field `X₀ = ∂₁` of model B1. -/
def b1KillingX₀ (x : Fin 4 → ℝ) : Fin 4 → ℝ := waveKillingX₀ x
theorem b1KillingX₀_def (x : Fin 4 → ℝ) : b1KillingX₀ x = waveKillingX₀ x := by rw [b1KillingX₀]
@[simp] theorem b1KillingX₀_apply (x : Fin 4 → ℝ) : b1KillingX₀ x = ![0, 1, 0, 0] := by
  rw [b1KillingX₀_def]; rfl

/-- Second Killing vector field `X₁ = ∂₂` of model B1. -/
def b1KillingX₁ (x : Fin 4 → ℝ) : Fin 4 → ℝ := waveKillingX₁ x
theorem b1KillingX₁_def (x : Fin 4 → ℝ) : b1KillingX₁ x = waveKillingX₁ x := by rw [b1KillingX₁]
@[simp] theorem b1KillingX₁_apply (x : Fin 4 → ℝ) : b1KillingX₁ x = ![0, 0, 1, 0] := by
  rw [b1KillingX₁_def]; rfl

/-- Third Killing vector field `X₂ = 2 x¹ ∂₁ + x² ∂₂ + x³ ∂₃` of model B1. -/
def b1KillingX₂ (x : Fin 4 → ℝ) : Fin 4 → ℝ := waveKillingX₂ x
theorem b1KillingX₂_def (x : Fin 4 → ℝ) : b1KillingX₂ x = waveKillingX₂ x := by rw [b1KillingX₂]
@[simp] theorem b1KillingX₂_apply (x : Fin 4 → ℝ) : b1KillingX₂ x = ![0, 2 * x 1, x 2, x 3] := by
  rw [b1KillingX₂_def]; rfl

/-- Fourth Killing vector field
`X₃ = ((x⁰)² - α²) ∂₀ - (1/2) (x³)² ∂₁ + α β x² ∂₂ + x⁰ x³ ∂₃` of model B1. -/
def b1KillingX₃ (α β : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![(x 0) ^ 2 - α ^ 2, -(x 3) ^ 2 / 2, α * β * x 2, x 0 * x 3]
theorem b1KillingX₃_def (α β : ℝ) (x : Fin 4 → ℝ) :
    b1KillingX₃ α β x = ![(x 0) ^ 2 - α ^ 2, -(x 3) ^ 2 / 2, α * β * x 2, x 0 * x 3] := by
  rw [b1KillingX₃]
@[simp] theorem b1KillingX₃_apply (α β : ℝ) (x : Fin 4 → ℝ) :
    b1KillingX₃ α β x = ![(x 0) ^ 2 - α ^ 2, -(x 3) ^ 2 / 2, α * β * x 2, x 0 * x 3] := by
  rw [b1KillingX₃]

private theorem fderiv_b1KillingX₀ (x : Fin 4 → ℝ) : fderiv ℝ b1KillingX₀ x = 0 := by
  rw [show b1KillingX₀ = fun _ ↦ ![0, 1, 0, 0] from funext b1KillingX₀_apply, fderiv_const_apply]
private theorem fderiv_b1KillingX₁ (x : Fin 4 → ℝ) : fderiv ℝ b1KillingX₁ x = 0 := by
  rw [show b1KillingX₁ = fun _ ↦ ![0, 0, 1, 0] from funext b1KillingX₁_apply, fderiv_const_apply]

private def b1KillingX₂CLM : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  mkCoordCLM4 b1KillingX₂ (fun _ _ ↦ by funext i; fin_cases i <;> simp; ring)
    (fun _ _ ↦ by funext i; fin_cases i <;> simp; ring)

private def b1KillingX₃DerivCLM (α β : ℝ) (x : Fin 4 → ℝ) : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  mkCoordCLM4 (fun u ↦ ![2 * x 0 * u 0, -(x 3) * u 3, α * β * u 2, x 3 * u 0 + x 0 * u 3])
    (fun _ _ ↦ by funext i; fin_cases i <;> simp <;> ring)
    (fun _ _ ↦ by funext i; fin_cases i <;> simp <;> ring)

private theorem hasFDerivAt_b1KillingX₃ (α β : ℝ) (x : Fin 4 → ℝ) :
    HasFDerivAt (b1KillingX₃ α β) (b1KillingX₃DerivCLM α β x) x := by
  have h0 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ (y 0) ^ 2 - α ^ 2) ((2 * x 0) • b1CoordProj 0) x :=
    (((hasDerivAt_pow 2 (x 0)).comp_hasFDerivAt x (b1CoordProj 0).hasFDerivAt).sub_const
      (α ^ 2)).congr_fderiv (by ext u; simp [Nat.add_one_sub_one])
  have h1 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ -(y 3) ^ 2 / 2) (-(x 3) • b1CoordProj 3) x :=
    ((((hasDerivAt_pow 2 (x 3)).comp_hasFDerivAt x (b1CoordProj 3).hasFDerivAt).const_mul
      (-1 / 2 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
        simp only [Function.comp_apply, b1CoordProj_apply]; ring)).congr_fderiv
      (by ext u; simp [Nat.add_one_sub_one]; ring)
  have h2 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ α * β * y 2) ((α * β) • b1CoordProj 2) x := by
    simpa using (b1CoordProj 2).hasFDerivAt.const_mul (α * β)
  have h3 : HasFDerivAt (fun y : Fin 4 → ℝ ↦ y 0 * y 3)
      (x 3 • b1CoordProj 0 + x 0 • b1CoordProj 3) x :=
    ((b1CoordProj 0).hasFDerivAt.mul (b1CoordProj 3).hasFDerivAt).congr_fderiv
      (by ext u; simp only [add_apply, smul_apply, b1CoordProj_apply, smul_eq_mul]; ring)
  exact (hasFDerivAt_vec4 h0 h1 h2 h3 (D := b1KillingX₃DerivCLM α β x) fun u ↦ by
    funext i; fin_cases i <;> simp [b1KillingX₃DerivCLM]).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ (b1KillingX₃_apply α β y).symm)

/-- `X₀ = ∂₁` is a Killing vector field of `b1Metric α β`. -/
theorem isKillingField_b1KillingX₀ (α β : ℝ) :
    (b1Metric α β).IsKillingField (b1Metric α β).leviCivitaConnection
      (openVectorField (b1Domain α) b1KillingX₀) := by
  rw [b1Metric_def, show b1KillingX₀ = waveKillingX₀ from funext b1KillingX₀_def]
  exact isKillingField_waveKillingX₀ (b1Domain α) (b1Profile α β) _ _ _

/-- `X₁ = ∂₂` is a Killing vector field of `b1Metric α β`. -/
theorem isKillingField_b1KillingX₁ (α β : ℝ) :
    (b1Metric α β).IsKillingField (b1Metric α β).leviCivitaConnection
      (openVectorField (b1Domain α) b1KillingX₁) := by
  rw [b1Metric_def, show b1KillingX₁ = waveKillingX₁ from funext b1KillingX₁_def]
  exact isKillingField_waveKillingX₁ (b1Domain α) (b1Profile α β) _ _ _

/-- `X₂ = 2 x¹ ∂₁ + x² ∂₂ + x³ ∂₃` is a Killing vector field of `b1Metric α β`. -/
theorem isKillingField_b1KillingX₂ (α β : ℝ) :
    (b1Metric α β).IsKillingField (b1Metric α β).leviCivitaConnection
      (openVectorField (b1Domain α) b1KillingX₂) := by
  rw [b1Metric_def, show b1KillingX₂ = waveKillingX₂ from funext b1KillingX₂_def]
  exact isKillingField_waveKillingX₂ (b1Domain α) (b1Profile α β) _ _ _

/-- `X₃` is a Killing vector field of `b1Metric α β`. -/
theorem isKillingField_b1KillingX₃ (α β : ℝ) :
    (b1Metric α β).IsKillingField (b1Metric α β).leviCivitaConnection
      (openVectorField (b1Domain α) (b1KillingX₃ α β)) := by
  have heq : (fun x : Fin 4 → ℝ ↦ ![(x 0) ^ 2 - α ^ 2, (-1 / 2 : ℝ) * (x 3) ^ 2,
      (α * β) * x 2, id (x 0) * x 3]) = b1KillingX₃ α β := by
    funext x i; fin_cases i <;> simp [b1KillingX₃_apply]; ring
  have hk := isKillingField_waveMetric_ansatz (b1Domain α) (b1Profile α β)
    (fun _ hx ↦ contDiffAt_b1Profile (mem_b1Domain.mp hx).1)
    (fun _ hx ↦ b1Profile_pos (mem_b1Domain.mp hx).1) (fun _ hx ↦ (mem_b1Domain.mp hx).2)
    (fun t ↦ t ^ 2 - α ^ 2) id (-1 / 2) (α * β)
    (fun _ _ ↦ (differentiableAt_id.pow 2).sub_const _) (fun _ _ ↦ differentiableAt_id)
    (fun x _ ↦ ((hasDerivAt_pow 2 (x 0)).sub_const (α ^ 2) |>.congr_deriv (by simp)).deriv)
    (fun x _ ↦ by rw [(hasDerivAt_id (x 0)).deriv]; ring)
    (fun x hx ↦ by
      rw [deriv_b1Profile (mem_b1Domain.mp hx).1]
      dsimp only [id_eq]; field_simp [(b1Domain_x0_sq_sub_pos hx).ne']; ring)
  rw [b1Metric_def, ← heq]; exact hk

private theorem fderiv_b1KillingX₂ (x : Fin 4 → ℝ) :
    fderiv ℝ b1KillingX₂ x = b1KillingX₂CLM := (b1KillingX₂CLM.hasFDerivAt (x := x)).fderiv

/-- `(b1KillingX₀, b1KillingX₁, b1KillingX₂, b1KillingX₃ α β)` forms a Bianchi type III Killing
frame with structure constant `α * β` on `b1Domain α`. -/
theorem isBianchiIIIKillingFrame_b1 (α β : ℝ) :
    IsBianchiIIIKillingFrame (b1Domain α) (α * β)
      b1KillingX₀ b1KillingX₁ b1KillingX₂ (b1KillingX₃ α β) where
  smooth_X₀ := by
    rw [show b1KillingX₀ = fun _ ↦ ![0, 1, 0, 0] from funext b1KillingX₀_apply]
    exact contDiffOn_const
  smooth_X₁ := by
    rw [show b1KillingX₁ = fun _ ↦ ![0, 0, 1, 0] from funext b1KillingX₁_apply]
    exact contDiffOn_const
  smooth_X₂ := b1KillingX₂CLM.contDiff.contDiffOn
  smooth_X₃ x _ := by
    have p0 : ContDiffAt ℝ ∞ (b1CoordProj 0) x := (b1CoordProj 0).contDiff.contDiffAt
    have p2 : ContDiffAt ℝ ∞ (b1CoordProj 2) x := (b1CoordProj 2).contDiff.contDiffAt
    have p3 : ContDiffAt ℝ ∞ (b1CoordProj 3) x := (b1CoordProj 3).contDiff.contDiffAt
    have c0 : ContDiffAt ℝ ∞ (fun y : Fin 4 → ℝ ↦ (y 0) ^ 2 - α ^ 2) x :=
      (p0.pow 2).sub contDiffAt_const
    have c1 : ContDiffAt ℝ ∞ (fun y : Fin 4 → ℝ ↦ -(y 3) ^ 2 / 2) x :=
      (p3.pow 2).neg.div contDiffAt_const two_ne_zero
    have c2 : ContDiffAt ℝ ∞ (fun y : Fin 4 → ℝ ↦ α * β * y 2) x :=
      contDiffAt_const.mul p2
    have c3 : ContDiffAt ℝ ∞ (fun y : Fin 4 → ℝ ↦ y 0 * y 3) x := p0.mul p3
    exact ((contDiffAt_vec4 c0 c1 c2 c3).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ (b1KillingX₃_apply α β y).symm)).contDiffWithinAt
  linearIndependent x hx := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have h0 := congrFun hc 0; have h1 := congrFun hc 1
    have h2 := congrFun hc 2; have h3 := congrFun hc 3
    simp only [Finset.sum_apply, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, b1KillingX₀_apply,
      b1KillingX₁_apply, b1KillingX₂_apply, b1KillingX₃_apply, mul_zero, zero_add, add_zero,
      mul_one, Pi.zero_apply] at h0 h1 h2 h3
    have hc3 : c 3 = 0 := (mul_eq_zero.mp h0).resolve_right (b1Domain_x0_sq_sub_pos hx).ne'
    rw [hc3, zero_mul, add_zero] at h3
    have hc2 : c 2 = 0 := (mul_eq_zero.mp h3).resolve_right (mem_b1Domain.mp hx).2
    rw [hc2, hc3, zero_mul, zero_mul, add_zero, add_zero] at h2 h1
    intro i; fin_cases i <;> assumption
  bracket_X₀_X₁ _ _ := by rw [coordBracket_def, fderiv_b1KillingX₀, fderiv_b1KillingX₁]; simp
  bracket_X₀_X₂ _ _ := by
    rw [coordBracket_def, fderiv_b1KillingX₀, fderiv_b1KillingX₂]
    funext i; fin_cases i <;> simp [b1KillingX₂CLM]
  bracket_X₀_X₃ x _ := by
    rw [coordBracket_def, fderiv_b1KillingX₀, (hasFDerivAt_b1KillingX₃ α β x).fderiv]
    funext i; fin_cases i <;> simp [b1KillingX₃DerivCLM]
  bracket_X₁_X₂ _ _ := by
    rw [coordBracket_def, fderiv_b1KillingX₁, fderiv_b1KillingX₂]
    funext i; fin_cases i <;> simp [b1KillingX₂CLM]
  bracket_X₁_X₃ x _ := by
    rw [coordBracket_def, fderiv_b1KillingX₁, (hasFDerivAt_b1KillingX₃ α β x).fderiv]
    funext i; fin_cases i <;> simp [b1KillingX₃DerivCLM]
  bracket_X₂_X₃ x _ := by
    rw [coordBracket_def, fderiv_b1KillingX₂, (hasFDerivAt_b1KillingX₃ α β x).fderiv]
    funext i; fin_cases i <;> simp [b1KillingX₂CLM, b1KillingX₃DerivCLM]; ring

/-- Manifold Lie bracket commutators (`mlieBracket`) of the Killing vector fields of model B1 on
`b1Domain α`. -/
theorem mlieBracket_b1Killing_eq (α β : ℝ) (x : b1Domain α) :
    let U := b1Domain α; let O := openVectorField U
    mlieBracket 𝓘(ℝ, Fin 4 → ℝ) (O b1KillingX₀) (O b1KillingX₁) x = 0 ∧
      mlieBracket 𝓘(ℝ, Fin 4 → ℝ) (O b1KillingX₀) (O b1KillingX₂) x = (2 : ℝ) • b1KillingX₀ x.1 ∧
      mlieBracket 𝓘(ℝ, Fin 4 → ℝ) (O b1KillingX₀) (O (b1KillingX₃ α β)) x = 0 ∧
      mlieBracket 𝓘(ℝ, Fin 4 → ℝ) (O b1KillingX₁) (O b1KillingX₂) x = b1KillingX₁ x.1 ∧
      mlieBracket 𝓘(ℝ, Fin 4 → ℝ) (O b1KillingX₁) (O (b1KillingX₃ α β)) x =
        (α * β) • b1KillingX₁ x.1 ∧
      mlieBracket 𝓘(ℝ, Fin 4 → ℝ) (O b1KillingX₂) (O (b1KillingX₃ α β)) x = 0 := by
  have hf := isBianchiIIIKillingFrame_b1 α β
  exact ⟨(mlieBracket_openVectorField_eq_coordBracket (hf.diff_X₀ x.1 x.2)
      (hf.diff_X₁ x.1 x.2)).trans (hf.bracket_X₀_X₁ x.1 x.2),
    (mlieBracket_openVectorField_eq_coordBracket (hf.diff_X₀ x.1 x.2)
      (hf.diff_X₂ x.1 x.2)).trans (hf.bracket_X₀_X₂ x.1 x.2),
    (mlieBracket_openVectorField_eq_coordBracket (hf.diff_X₀ x.1 x.2)
      (hf.diff_X₃ x.1 x.2)).trans (hf.bracket_X₀_X₃ x.1 x.2),
    (mlieBracket_openVectorField_eq_coordBracket (hf.diff_X₁ x.1 x.2)
      (hf.diff_X₂ x.1 x.2)).trans (hf.bracket_X₁_X₂ x.1 x.2),
    (mlieBracket_openVectorField_eq_coordBracket (hf.diff_X₁ x.1 x.2)
      (hf.diff_X₃ x.1 x.2)).trans (hf.bracket_X₁_X₃ x.1 x.2),
    (mlieBracket_openVectorField_eq_coordBracket (hf.diff_X₂ x.1 x.2)
      (hf.diff_X₃ x.1 x.2)).trans (hf.bracket_X₂_X₃ x.1 x.2)⟩

/-- Genuine three-dimensional spatial-homogeneity Lie subalgebra spanned by `(X₁, X₂, X₃)`
inside `(b1Metric α β).KillingAlgebra`. -/
def b1SpatialHomogeneitySubalgebra (α β : ℝ) :
    LieSubalgebra ℝ (b1Metric α β).KillingAlgebra :=
  spatialHomogeneityKillingSubalgebra (b1Metric α β)
    (isBianchiIIIKillingFrame_b1 α β).smooth_X₁
    (isBianchiIIIKillingFrame_b1 α β).smooth_X₂
    (isBianchiIIIKillingFrame_b1 α β).smooth_X₃
    (isKillingField_b1KillingX₁ α β)
    (isKillingField_b1KillingX₂ α β)
    (isKillingField_b1KillingX₃ α β)

theorem b1SpatialHomogeneitySubalgebra_def (α β : ℝ) :
    b1SpatialHomogeneitySubalgebra α β =
      spatialHomogeneityKillingSubalgebra (b1Metric α β)
        (isBianchiIIIKillingFrame_b1 α β).smooth_X₁
        (isBianchiIIIKillingFrame_b1 α β).smooth_X₂
        (isBianchiIIIKillingFrame_b1 α β).smooth_X₃
        (isKillingField_b1KillingX₁ α β)
        (isKillingField_b1KillingX₂ α β)
        (isKillingField_b1KillingX₃ α β) := by
  rw [b1SpatialHomogeneitySubalgebra]

/-- Lie algebra isomorphism of the model B1 spatial-homogeneity subalgebra
`b1SpatialHomogeneitySubalgebra α β` onto `LieAlgebra.AffineLineProdReal` (Bianchi type III). -/
def b1SpatialHomogeneityEquiv (α β : ℝ) :
    ↥(b1SpatialHomogeneitySubalgebra α β) ≃ₗ⁅ℝ⁆ LieAlgebra.AffineLineProdReal :=
  bianchiIIIKillingSubalgebraEquiv (b1Metric α β) (isBianchiIIIKillingFrame_b1 α β)
    (b1Domain_nonempty α)
    (isKillingField_b1KillingX₁ α β)
    (isKillingField_b1KillingX₂ α β)
    (isKillingField_b1KillingX₃ α β)

/-- Everywhere on `b1Domain α`, the spatial-homogeneity Killing subalgebra
`b1SpatialHomogeneitySubalgebra α β` spans a three-dimensional tangent subspace. -/
theorem b1SpatialOrbit_finrank_eq_three (α β : ℝ) (x : b1Domain α) :
    Module.finrank ℝ
      (ContMDiffNondegenerateMetric.KillingAlgebra.orbitSubmodule (b1Metric α β)
        (b1SpatialHomogeneitySubalgebra α β) x) = 3 :=
  finrank_spatialHomogeneityOrbit_eq_three (b1Metric α β) (isBianchiIIIKillingFrame_b1 α β)
    (isKillingField_b1KillingX₁ α β)
    (isKillingField_b1KillingX₂ α β)
    (isKillingField_b1KillingX₃ α β)
    x

/-- Witness point in `b1Domain α` at which the 3D spatial-homogeneity span `span(X₁, X₂, X₃)`
is strictly spacelike whenever `α ≠ 0`. -/
def b1SpatialOrbitWitnessPoint (α : ℝ) : Fin 4 → ℝ :=
  ![|α| + 1, -(|α| + 1) / (2 * ((|α| + 1) ^ 2 - α ^ 2)), 0, 1]
theorem b1SpatialOrbitWitnessPoint_def (α : ℝ) : b1SpatialOrbitWitnessPoint α =
    ![|α| + 1, -(|α| + 1) / (2 * ((|α| + 1) ^ 2 - α ^ 2)), 0, 1] := by
  rw [b1SpatialOrbitWitnessPoint]
theorem b1SpatialOrbitWitnessPoint_mem (α : ℝ) : b1SpatialOrbitWitnessPoint α ∈ b1Domain α := by
  simp [b1SpatialOrbitWitnessPoint_def, mem_b1Domain]

/-- Linear independence of `(X₁, X₂, X₃)` at `b1SpatialOrbitWitnessPoint α`. -/
theorem b1SpatialOrbitWitness_linearIndependent (α β : ℝ) :
    LinearIndependent ℝ
      ![b1KillingX₁ (b1SpatialOrbitWitnessPoint α), b1KillingX₂ (b1SpatialOrbitWitnessPoint α),
        b1KillingX₃ α β (b1SpatialOrbitWitnessPoint α)] := by
  have hf := (isBianchiIIIKillingFrame_b1 α β).linearIndependent
    (b1SpatialOrbitWitnessPoint α) (b1SpatialOrbitWitnessPoint_mem α)
  have hcomp : (fun i : Fin 3 ↦ ![b1KillingX₀ (b1SpatialOrbitWitnessPoint α),
      b1KillingX₁ (b1SpatialOrbitWitnessPoint α), b1KillingX₂ (b1SpatialOrbitWitnessPoint α),
      b1KillingX₃ α β (b1SpatialOrbitWitnessPoint α)] i.succ) =
    ![b1KillingX₁ (b1SpatialOrbitWitnessPoint α), b1KillingX₂ (b1SpatialOrbitWitnessPoint α),
      b1KillingX₃ α β (b1SpatialOrbitWitnessPoint α)] := by funext i; fin_cases i <;> rfl
  rw [← hcomp]; exact hf.comp Fin.succ (Fin.succ_injective 3)

/-- Induced metric on the 3D spatial-homogeneity orbit at `b1SpatialOrbitWitnessPoint α`. -/
theorem b1SpatialOrbitWitness_metric_apply (α β c₁ c₂ c₃ : ℝ) :
    let x : b1Domain α := ⟨b1SpatialOrbitWitnessPoint α, b1SpatialOrbitWitnessPoint_mem α⟩
    let v : Fin 4 → ℝ := c₁ • b1KillingX₁ x.1 + c₂ • b1KillingX₂ x.1 + c₃ • b1KillingX₃ α β x.1
    b1Metric α β x v v = b1Profile α β (|α| + 1) * c₁ ^ 2 + c₂ ^ 2 + α ^ 2 * c₃ ^ 2 := by
  intro x v; rw [b1Metric_apply_profile]; dsimp only [v, x]
  simp only [b1SpatialOrbitWitnessPoint_def, b1KillingX₁_apply, b1KillingX₂_apply,
    b1KillingX₃_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  field_simp [(sq_sub_sq_pos_of_abs_lt (lt_add_one |α|)).ne']; ring

private theorem b1SpatialOrbitWitness_poly_pos {α : ℝ} (β : ℝ) (hα : α ≠ 0)
    {c₁ c₂ c₃ : ℝ} (hc : (c₁, c₂, c₃) ≠ (0, 0, 0)) :
    0 < b1Profile α β (|α| + 1) * c₁ ^ 2 + c₂ ^ 2 + α ^ 2 * c₃ ^ 2 := by
  have hf : 0 < b1Profile α β (|α| + 1) := b1Profile_pos (lt_add_one |α|)
  have ha : 0 < α ^ 2 := sq_pos_of_ne_zero hα
  have hcases : c₁ ≠ 0 ∨ c₂ ≠ 0 ∨ c₃ ≠ 0 := by
    by_contra h; push Not at h; exact hc (Prod.ext h.1 (Prod.ext h.2.1 h.2.2))
  rcases hcases with hc1 | hc2 | hc3
  · nlinarith [mul_pos hf (sq_pos_of_ne_zero hc1), sq_nonneg c₂, sq_nonneg c₃]
  · nlinarith [mul_nonneg hf.le (sq_nonneg c₁), sq_pos_of_ne_zero hc2, sq_nonneg c₃]
  · nlinarith [mul_nonneg hf.le (sq_nonneg c₁), sq_nonneg c₂, mul_pos ha (sq_pos_of_ne_zero hc3)]

/-- Coordinate form of the spacelike 3D spatial-homogeneity orbit witness: whenever `α ≠ 0`, every
nonzero linear combination `c₁ • X₁ + c₂ • X₂ + c₃ • X₃` at `b1SpatialOrbitWitnessPoint α` is
strictly spacelike. -/
theorem b1SpatialOrbitWitness_coords_spacelike {α : ℝ} (β : ℝ) (hα : α ≠ 0)
    {c₁ c₂ c₃ : ℝ} (hc : (c₁, c₂, c₃) ≠ (0, 0, 0)) :
    let x : b1Domain α := ⟨b1SpatialOrbitWitnessPoint α, b1SpatialOrbitWitnessPoint_mem α⟩
    let v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x :=
      c₁ • b1KillingX₁ x.1 + c₂ • b1KillingX₂ x.1 + c₃ • b1KillingX₃ α β x.1
    IsSpacelikeVector (b1Metric α β) x v := by
  intro x v; rw [isSpacelikeVector_iff]
  change 0 < b1Metric α β x
    (c₁ • b1KillingX₁ x.1 + c₂ • b1KillingX₂ x.1 + c₃ • b1KillingX₃ α β x.1 : Fin 4 → ℝ)
    (c₁ • b1KillingX₁ x.1 + c₂ • b1KillingX₂ x.1 + c₃ • b1KillingX₃ α β x.1 : Fin 4 → ℝ)
  rw [b1SpatialOrbitWitness_metric_apply]
  exact b1SpatialOrbitWitness_poly_pos β hα hc

/-- **Spacelike 3D spatial-homogeneity orbit witness**: whenever `α ≠ 0`, every nonzero tangent
vector in the spatial-homogeneity Killing orbit at `b1SpatialOrbitWitnessPoint α` is strictly
spacelike. -/
theorem b1SpatialOrbitWitness_spacelike {α : ℝ} (β : ℝ) (hα : α ≠ 0) :
    let x : b1Domain α := ⟨b1SpatialOrbitWitnessPoint α, b1SpatialOrbitWitnessPoint_mem α⟩
    ∀ v ∈ ContMDiffNondegenerateMetric.KillingAlgebra.orbitSubmodule (b1Metric α β)
        (b1SpatialHomogeneitySubalgebra α β) x,
      v ≠ 0 → IsSpacelikeVector (b1Metric α β) x v := by
  intro x v hv hv0
  rw [b1SpatialHomogeneitySubalgebra_def,
    (isBianchiIIIKillingFrame_b1 α β).mem_spatialHomogeneityOrbit_iff (b1Metric α β)
      (isKillingField_b1KillingX₁ α β) (isKillingField_b1KillingX₂ α β)
      (isKillingField_b1KillingX₃ α β) x v] at hv
  rcases hv with ⟨c₁, c₂, c₃, hv_eq⟩
  let w : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x :=
    c₁ • b1KillingX₁ x.1 + c₂ • b1KillingX₂ x.1 + c₃ • b1KillingX₃ α β x.1
  have hvw : v = w := hv_eq
  rw [hvw] at hv0 ⊢
  have hc : (c₁, c₂, c₃) ≠ (0, 0, 0) := by
    rintro h
    have h1 : c₁ = 0 := congrArg Prod.fst h
    have h2 : c₂ = 0 := congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.1) h
    have h3 : c₃ = 0 := congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.2) h
    apply hv0
    simp only [w, h1, h2, h3, zero_smul, add_zero]
    rfl
  rw [isSpacelikeVector_iff]
  change 0 < b1Metric α β x
    (c₁ • b1KillingX₁ x.1 + c₂ • b1KillingX₂ x.1 + c₃ • b1KillingX₃ α β x.1 : Fin 4 → ℝ)
    (c₁ • b1KillingX₁ x.1 + c₂ • b1KillingX₂ x.1 + c₃ • b1KillingX₃ α β x.1 : Fin 4 → ℝ)
  rw [b1SpatialOrbitWitness_metric_apply]
  exact b1SpatialOrbitWitness_poly_pos β hα hc

/-! ### 3. Commuting Degeneration and One-Variable Coordinate Reductions -/

/-- When `α * β = 0`, `X₃` commutes with `X₀, X₁, X₂`, yielding a 3D abelian Killing family
`(X₀, X₁, X₃)` on `b1Domain α`. -/
theorem b1_commuting_degeneration {α β : ℝ} (hαβ : α * β = 0) :
    (∀ x ∈ b1Domain α, coordBracket b1KillingX₀ b1KillingX₁ x = 0) ∧
      (∀ x ∈ b1Domain α, coordBracket b1KillingX₀ (b1KillingX₃ α β) x = 0) ∧
      (∀ x ∈ b1Domain α, coordBracket b1KillingX₁ (b1KillingX₃ α β) x = 0) ∧
      (∀ x ∈ b1Domain α, coordBracket b1KillingX₂ (b1KillingX₃ α β) x = 0) :=
  (isBianchiIIIKillingFrame_b1 α β).commuting_degeneration_of_c_eq_zero hαβ

/-- Genuine three-dimensional Killing Lie subalgebra spanned by `(X₀, X₁, X₃)` inside
`(b1Metric α β).KillingAlgebra`. -/
def b1AbelianKillingSubalgebra (α β : ℝ) :
    LieSubalgebra ℝ (b1Metric α β).KillingAlgebra :=
  abelianKillingSubalgebra (b1Metric α β)
    (isBianchiIIIKillingFrame_b1 α β).smooth_X₀
    (isBianchiIIIKillingFrame_b1 α β).smooth_X₁
    (isBianchiIIIKillingFrame_b1 α β).smooth_X₃
    (isKillingField_b1KillingX₀ α β)
    (isKillingField_b1KillingX₁ α β)
    (isKillingField_b1KillingX₃ α β)

theorem b1AbelianKillingSubalgebra_def (α β : ℝ) :
    b1AbelianKillingSubalgebra α β =
      abelianKillingSubalgebra (b1Metric α β)
        (isBianchiIIIKillingFrame_b1 α β).smooth_X₀
        (isBianchiIIIKillingFrame_b1 α β).smooth_X₁
        (isBianchiIIIKillingFrame_b1 α β).smooth_X₃
        (isKillingField_b1KillingX₀ α β)
        (isKillingField_b1KillingX₁ α β)
        (isKillingField_b1KillingX₃ α β) := by
  rw [b1AbelianKillingSubalgebra]

/-- When `α * β = 0`, the Killing Lie subalgebra `b1AbelianKillingSubalgebra α β` spanned by
`(X₀, X₁, X₃)` is abelian (`IsLieAbelian`). -/
theorem isLieAbelian_b1AbelianKillingSubalgebra {α β : ℝ} (hαβ : α * β = 0) :
    IsLieAbelian (b1AbelianKillingSubalgebra α β) :=
  isLieAbelian_killingSubalgebra_of_c_eq_zero (b1Metric α β) (isBianchiIIIKillingFrame_b1 α β) hαβ
    (isKillingField_b1KillingX₀ α β)
    (isKillingField_b1KillingX₁ α β)
    (isKillingField_b1KillingX₃ α β)

theorem b1Profile_eq_sq_of_alpha_eq_zero {β t : ℝ} (ht : 0 < t) : b1Profile 0 β t = t ^ 2 := by
  rw [b1Profile_apply, sub_zero, add_zero, ← Real.rpow_add ht]; norm_num
theorem b1Profile_eq_sq_of_beta_eq_one {α t : ℝ} (_ht : |α| < t) :
    b1Profile α 1 t = (t + α) ^ 2 := by
  rw [b1Profile_apply, sub_self, Real.rpow_zero, one_mul]; norm_num [Real.rpow_ofNat]
theorem b1Profile_eq_sq_of_beta_eq_neg_one {α t : ℝ} (_ht : |α| < t) :
    b1Profile α (-1) t = (t - α) ^ 2 := by
  rw [b1Profile_apply]
  have h1 : 1 - (-1 : ℝ) = (2 : ℕ) := by norm_num
  have h2 : 1 + (-1 : ℝ) = 0 := by norm_num
  rw [h1, h2, Real.rpow_natCast, Real.rpow_zero, mul_one]
theorem b1Profile_eq_of_beta_eq_zero (α t : ℝ) : b1Profile α 0 t = t ^ 2 - α ^ 2 := by
  rw [b1Profile_apply, sub_zero, add_zero, Real.rpow_one, Real.rpow_one]; ring

/-- Open coordinate domain for the square-profile degeneration (`α = 0`, `β = 1`, or `β = -1`). -/
def b1DegenerateDomainSq (α c : ℝ) : Opens (Fin 4 → ℝ) where
  carrier := {y : Fin 4 → ℝ | 0 < y 0 ∧ |α| < c + 1 / y 0 ∧ 0 < y 3}
  is_open' := by
    have h0 : IsOpen {y : Fin 4 → ℝ | 0 < y 0} := isOpen_Ioi.preimage (continuous_apply 0)
    have h3 : IsOpen {y : Fin 4 → ℝ | 0 < y 3} := isOpen_Ioi.preimage (continuous_apply 3)
    have hc : ContinuousOn (fun y : Fin 4 → ℝ ↦ c + 1 / y 0) {y : Fin 4 → ℝ | 0 < y 0} :=
      continuousOn_const.add (continuousOn_const.div (continuous_apply 0).continuousOn
        fun _ hy ↦ ne_of_gt hy)
    have h1 : IsOpen {y : Fin 4 → ℝ | 0 < y 0 ∧ |α| < c + 1 / y 0} :=
      hc.isOpen_inter_preimage h0 isOpen_Ioi
    have heq : {y : Fin 4 → ℝ | 0 < y 0 ∧ |α| < c + 1 / y 0 ∧ 0 < y 3} =
        {y : Fin 4 → ℝ | 0 < y 0 ∧ |α| < c + 1 / y 0} ∩ {y : Fin 4 → ℝ | 0 < y 3} := by
      ext; exact and_assoc.symm
    rw [heq]; exact h1.inter h3

@[simp] theorem mem_b1DegenerateDomainSq {α c : ℝ} {y : Fin 4 → ℝ} :
    y ∈ b1DegenerateDomainSq α c ↔ 0 < y 0 ∧ |α| < c + 1 / y 0 ∧ 0 < y 3 := by
  change y ∈ (b1DegenerateDomainSq α c : Set (Fin 4 → ℝ)) ↔ _; rw [b1DegenerateDomainSq]; rfl

theorem b1DegenerateDomainSq_nonempty (α c : ℝ) :
    (b1DegenerateDomainSq α c : Set (Fin 4 → ℝ)).Nonempty := by
  refine ⟨![1 / (|α| + |c| + 1), 0, 0, 1], ?_⟩; rw [SetLike.mem_coe, mem_b1DegenerateDomainSq]
  have hpos : 0 < |α| + |c| + 1 := by positivity
  simp only [Matrix.cons_val_zero, Matrix.cons_val, one_div, inv_pos, hpos, inv_inv, zero_lt_one,
    and_true, true_and]; linarith [neg_le_abs c]

/-- Explicit coordinate map reducing model B1 to a single-variable (`y 3`) metric when
`b1Profile α β t = (t - c)²`. -/
def b1DegenerateCoordSq (c : ℝ) (y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![c + 1 / y 0, -y 1 - (y 3) ^ 2 / (2 * y 0), y 2, y 3 / y 0]
theorem b1DegenerateCoordSq_def (c : ℝ) (y : Fin 4 → ℝ) :
    b1DegenerateCoordSq c y = ![c + 1 / y 0, -y 1 - (y 3) ^ 2 / (2 * y 0), y 2, y 3 / y 0] := by
  rw [b1DegenerateCoordSq]
@[simp] theorem b1DegenerateCoordSq_apply (c : ℝ) (y : Fin 4 → ℝ) :
    b1DegenerateCoordSq c y = ![c + 1 / y 0, -y 1 - (y 3) ^ 2 / (2 * y 0), y 2, y 3 / y 0] := by
  rw [b1DegenerateCoordSq]

private def b1DegenerateCoordSqDerivCLM (y : Fin 4 → ℝ) : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  mkCoordCLM4 (fun u ↦ ![-(1 / (y 0) ^ 2) * u 0,
      -u 1 + ((y 3) ^ 2 / (2 * (y 0) ^ 2)) * u 0 - (y 3 / y 0) * u 3,
      u 2, (1 / y 0) * u 3 - (y 3 / (y 0) ^ 2) * u 0])
    (fun _ _ ↦ by funext i; fin_cases i <;> simp <;> ring)
    (fun _ _ ↦ by funext i; fin_cases i <;> simp <;> ring)

private theorem hasFDerivAt_b1DegenerateCoordSq (c : ℝ) {y : Fin 4 → ℝ} (hy0 : y 0 ≠ 0) :
    HasFDerivAt (b1DegenerateCoordSq c) (b1DegenerateCoordSqDerivCLM y) y := by
  have hinv : HasFDerivAt (fun z : Fin 4 → ℝ ↦ 1 / z 0) (-(1 / (y 0) ^ 2) • b1CoordProj 0) y :=
    (((hasDerivAt_inv hy0).comp_hasFDerivAt y (b1CoordProj 0).hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [one_div])).congr_fderiv (by ext u; simp [one_div])
  have hz3 : HasFDerivAt (fun z : Fin 4 → ℝ ↦ (z 3) ^ 2) ((2 * y 3) • b1CoordProj 3) y := by
    refine ((hasDerivAt_pow 2 (y 3)).comp_hasFDerivAt y (b1CoordProj 3).hasFDerivAt).congr_fderiv ?_
    ext u; simp [Nat.add_one_sub_one]
  have h1 : HasFDerivAt (fun z : Fin 4 → ℝ ↦ -z 1 - (z 3) ^ 2 / (2 * z 0))
      (-b1CoordProj 1 + ((y 3) ^ 2 / (2 * (y 0) ^ 2)) • b1CoordProj 0 -
        (y 3 / y 0) • b1CoordProj 3) y := by
    refine ((b1CoordProj 1).hasFDerivAt.neg.sub
      (hasFDerivAt_div4 hz3 ((b1CoordProj 0).hasFDerivAt.const_mul 2)
        (mul_ne_zero two_ne_zero hy0))).congr_fderiv ?_
    ext u; simp only [sub_apply, add_apply, neg_apply, smul_apply, b1CoordProj_apply, smul_eq_mul]
    field_simp [hy0]; ring
  have h3 : HasFDerivAt (fun z : Fin 4 → ℝ ↦ z 3 / z 0)
      ((1 / y 0) • b1CoordProj 3 - (y 3 / (y 0) ^ 2) • b1CoordProj 0) y :=
    (hasFDerivAt_div4 (b1CoordProj 3).hasFDerivAt (b1CoordProj 0).hasFDerivAt hy0).congr_fderiv
      (by ext u; simp only [sub_apply, smul_apply, b1CoordProj_apply, smul_eq_mul])
  exact (hasFDerivAt_vec4 (hinv.const_add c) h1 (b1CoordProj 2).hasFDerivAt h3
    (D := b1DegenerateCoordSqDerivCLM y) fun u ↦ by
      funext i; fin_cases i <;> simp [b1DegenerateCoordSqDerivCLM]).congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ (b1DegenerateCoordSq_apply c z).symm)

/-- Properties and single-variable pullback of `b1DegenerateCoordSq` when `b1Profile α β t =
(t - c)²` for `|α| < t`. -/
theorem b1DegenerateCoordSq_pullback {α β c : ℝ}
    (hprof : ∀ t : ℝ, |α| < t → b1Profile α β t = (t - c) ^ 2) :
    ContDiffOn ℝ ∞ (b1DegenerateCoordSq c) (b1DegenerateDomainSq α c) ∧
      (∀ y ∈ b1DegenerateDomainSq α c, b1DegenerateCoordSq c y ∈ b1Domain α) ∧
      (∀ y ∈ b1DegenerateDomainSq α c, Function.Injective (fderiv ℝ (b1DegenerateCoordSq c) y)) ∧
      (∀ y ∈ b1DegenerateDomainSq α c, ∀ u v : Fin 4 → ℝ,
        waveBilin (b1Profile α β) (b1DegenerateCoordSq c y)
            (fderiv ℝ (b1DegenerateCoordSq c) y u) (fderiv ℝ (b1DegenerateCoordSq c) y v) =
          waveBilin (fun _ ↦ 1) ![0, 0, 0, y 3] u v) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y hy; obtain ⟨hy0, _, _⟩ := mem_b1DegenerateDomainSq.mp hy
    have p0 : ContDiffAt ℝ ∞ (b1CoordProj 0) y := (b1CoordProj 0).contDiff.contDiffAt
    have p3 : ContDiffAt ℝ ∞ (b1CoordProj 3) y := (b1CoordProj 3).contDiff.contDiffAt
    have c0 : ContDiffAt ℝ ∞ (fun z : Fin 4 → ℝ ↦ c + 1 / z 0) y :=
      contDiffAt_const.add (contDiffAt_const.div p0 hy0.ne')
    have c1 : ContDiffAt ℝ ∞ (fun z : Fin 4 → ℝ ↦ -z 1 - (z 3) ^ 2 / (2 * z 0)) y :=
      (b1CoordProj 1).contDiff.contDiffAt.neg.sub ((p3.pow 2).div
        (contDiffAt_const.mul p0) (mul_ne_zero two_ne_zero hy0.ne'))
    exact ((contDiffAt_vec4 c0 c1 (b1CoordProj 2).contDiff.contDiffAt (p3.div p0 hy0.ne')
      ).congr_of_eventuallyEq (Eventually.of_forall fun z ↦
        (b1DegenerateCoordSq_apply c z).symm)).contDiffWithinAt
  · intro y hy; obtain ⟨hy0, hyc, hy3⟩ := mem_b1DegenerateDomainSq.mp hy
    rw [mem_b1Domain, b1DegenerateCoordSq_apply]; exact ⟨hyc, div_ne_zero hy3.ne' hy0.ne'⟩
  · intro y hy u v huv; obtain ⟨hy0, _, _⟩ := mem_b1DegenerateDomainSq.mp hy
    rw [(hasFDerivAt_b1DegenerateCoordSq c hy0.ne').fderiv] at huv
    have h0 := congrFun huv 0; have h1 := congrFun huv 1
    have h2 := congrFun huv 2; have h3 := congrFun huv 3
    simp only [b1DegenerateCoordSqDerivCLM, mkCoordCLM4_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
    have hu0 : u 0 = v 0 :=
      mul_left_cancel₀ (neg_ne_zero.mpr (one_div_ne_zero (pow_ne_zero 2 hy0.ne'))) h0
    have hu3 : u 3 = v 3 := by
      rw [hu0] at h3; exact mul_left_cancel₀ (one_div_ne_zero hy0.ne') (by linarith)
    have hu1 : u 1 = v 1 := by rw [hu0, hu3] at h1; linarith
    funext i; fin_cases i <;> assumption
  · intro y hy u v; obtain ⟨hy0, hyc, hy3⟩ := mem_b1DegenerateDomainSq.mp hy
    rw [(hasFDerivAt_b1DegenerateCoordSq c hy0.ne').fderiv, waveBilin_apply, waveBilin_apply]
    simp only [b1DegenerateCoordSq_apply, hprof (c + 1 / y 0) hyc, b1DegenerateCoordSqDerivCLM,
      mkCoordCLM4_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hy0.ne', hy3.ne']; ring

/-- Open coordinate domain `{y | 0 < y 0 ∧ 0 < y 3}` for the `β = 0` (`α ≠ 0`) degeneration. -/
def b1DegenerateDomainZero : Opens (Fin 4 → ℝ) where
  carrier := {y : Fin 4 → ℝ | 0 < y 0 ∧ 0 < y 3}
  is_open' :=
    (isOpen_Ioi.preimage (continuous_apply 0)).inter (isOpen_Ioi.preimage (continuous_apply 3))

@[simp] theorem mem_b1DegenerateDomainZero {y : Fin 4 → ℝ} :
    y ∈ b1DegenerateDomainZero ↔ 0 < y 0 ∧ 0 < y 3 := by
  change y ∈ (b1DegenerateDomainZero : Set (Fin 4 → ℝ)) ↔ _; rw [b1DegenerateDomainZero]; rfl

theorem b1DegenerateDomainZero_nonempty : (b1DegenerateDomainZero : Set (Fin 4 → ℝ)).Nonempty :=
  ⟨![1, 0, 0, 1], by rw [SetLike.mem_coe, mem_b1DegenerateDomainZero]; simp⟩

/-- Explicit coordinate map reducing model B1 with `β = 0` (`a = |α| > 0`) to a single-variable
(`y 3`) metric. -/
def b1DegenerateCoordZero (a : ℝ) (y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![a * Real.cosh (a * y 0) / Real.sinh (a * y 0),
    -y 1 - (y 3) ^ 2 * Real.cosh (a * y 0) / (2 * a * Real.sinh (a * y 0)),
    y 2, y 3 / Real.sinh (a * y 0)]
theorem b1DegenerateCoordZero_def (a : ℝ) (y : Fin 4 → ℝ) :
    b1DegenerateCoordZero a y = ![a * Real.cosh (a * y 0) / Real.sinh (a * y 0),
      -y 1 - (y 3) ^ 2 * Real.cosh (a * y 0) / (2 * a * Real.sinh (a * y 0)),
      y 2, y 3 / Real.sinh (a * y 0)] := by rw [b1DegenerateCoordZero]
@[simp] theorem b1DegenerateCoordZero_apply (a : ℝ) (y : Fin 4 → ℝ) :
    b1DegenerateCoordZero a y = ![a * Real.cosh (a * y 0) / Real.sinh (a * y 0),
      -y 1 - (y 3) ^ 2 * Real.cosh (a * y 0) / (2 * a * Real.sinh (a * y 0)),
      y 2, y 3 / Real.sinh (a * y 0)] := by rw [b1DegenerateCoordZero]

private def b1DegenerateCoordZeroDerivCLM (a : ℝ) (y : Fin 4 → ℝ) :
    (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  mkCoordCLM4 (fun u ↦ ![-(a ^ 2 / Real.sinh (a * y 0) ^ 2) * u 0,
      -u 1 + ((y 3) ^ 2 / (2 * Real.sinh (a * y 0) ^ 2)) * u 0 -
        (y 3 * Real.cosh (a * y 0) / (a * Real.sinh (a * y 0))) * u 3,
      u 2, (1 / Real.sinh (a * y 0)) * u 3 -
        (y 3 * a * Real.cosh (a * y 0) / Real.sinh (a * y 0) ^ 2) * u 0])
    (fun _ _ ↦ by funext i; fin_cases i <;> simp <;> ring)
    (fun _ _ ↦ by funext i; fin_cases i <;> simp <;> ring)

private theorem hasFDerivAt_b1DegenerateCoordZero {a : ℝ} (ha : a ≠ 0) {y : Fin 4 → ℝ}
    (hs : Real.sinh (a * y 0) ≠ 0) :
    HasFDerivAt (b1DegenerateCoordZero a) (b1DegenerateCoordZeroDerivCLM a y) y := by
  have hz : HasFDerivAt (fun z : Fin 4 → ℝ ↦ a * z 0) (a • b1CoordProj 0) y :=
    (b1CoordProj 0).hasFDerivAt.const_mul a
  have hc : HasFDerivAt (fun z : Fin 4 → ℝ ↦ Real.cosh (a * z 0))
      ((a * Real.sinh (a * y 0)) • b1CoordProj 0) y :=
    hz.cosh.congr_fderiv (by ext u; simp; ring)
  have hsh : HasFDerivAt (fun z : Fin 4 → ℝ ↦ Real.sinh (a * z 0))
      ((a * Real.cosh (a * y 0)) • b1CoordProj 0) y :=
    hz.sinh.congr_fderiv (by ext u; simp; ring)
  have hc2 : Real.cosh (a * y 0) ^ 2 = Real.sinh (a * y 0) ^ 2 + 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq (a * y 0)]
  have hquot : HasFDerivAt (fun z : Fin 4 → ℝ ↦ Real.cosh (a * z 0) / Real.sinh (a * z 0))
      ((-(a / Real.sinh (a * y 0) ^ 2)) • b1CoordProj 0) y := by
    refine (hasFDerivAt_div4 hc hsh hs).congr_fderiv ?_
    ext u; simp only [sub_apply, smul_apply, b1CoordProj_apply, smul_eq_mul]
    field_simp [hs]; rw [hc2]; ring
  have h0 : HasFDerivAt (fun z : Fin 4 → ℝ ↦ a * Real.cosh (a * z 0) / Real.sinh (a * z 0))
      ((-(a ^ 2 / Real.sinh (a * y 0) ^ 2)) • b1CoordProj 0) y :=
    ((hquot.const_mul a).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by ring)).congr_fderiv
      (by ext u; simp; ring)
  have hz3 : HasFDerivAt (fun z : Fin 4 → ℝ ↦ (z 3) ^ 2 / (2 * a)) ((y 3 / a) • b1CoordProj 3) y :=
    ((((hasDerivAt_pow 2 (y 3)).comp_hasFDerivAt y (b1CoordProj 3).hasFDerivAt).const_mul (2 * a)⁻¹
      ).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
        simp only [Function.comp_apply, b1CoordProj_apply]; ring)).congr_fderiv (by
      ext u; simp only [smul_apply, b1CoordProj_apply, smul_eq_mul, Nat.cast_ofNat,
        Nat.add_one_sub_one, pow_one]; field_simp [ha])
  have h1 : HasFDerivAt
      (fun z : Fin 4 → ℝ ↦ -z 1 - (z 3) ^ 2 * Real.cosh (a * z 0) / (2 * a * Real.sinh (a * z 0)))
      (-b1CoordProj 1 + ((y 3) ^ 2 / (2 * Real.sinh (a * y 0) ^ 2)) • b1CoordProj 0 -
        (y 3 * Real.cosh (a * y 0) / (a * Real.sinh (a * y 0))) • b1CoordProj 3) y := by
    refine (((b1CoordProj 1).hasFDerivAt.neg.sub (hz3.mul hquot)).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by
        simp only [Pi.sub_apply, Pi.neg_apply, Pi.mul_apply, b1CoordProj_apply]; ring)).congr_fderiv
      ?_
    ext u; simp only [sub_apply, add_apply, neg_apply, smul_apply, b1CoordProj_apply, smul_eq_mul]
    field_simp [ha, hs]; ring
  have h3 : HasFDerivAt (fun z : Fin 4 → ℝ ↦ z 3 / Real.sinh (a * z 0))
      ((1 / Real.sinh (a * y 0)) • b1CoordProj 3 -
        (y 3 * a * Real.cosh (a * y 0) / Real.sinh (a * y 0) ^ 2) • b1CoordProj 0) y :=
    (hasFDerivAt_div4 (b1CoordProj 3).hasFDerivAt hsh hs).congr_fderiv
      (by ext u; simp only [sub_apply, smul_apply, b1CoordProj_apply, smul_eq_mul]; ring)
  exact (hasFDerivAt_vec4 h0 h1 (b1CoordProj 2).hasFDerivAt h3
    (D := b1DegenerateCoordZeroDerivCLM a y) fun u ↦ by
      funext i; fin_cases i <;> simp [b1DegenerateCoordZeroDerivCLM]).congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ (b1DegenerateCoordZero_apply a z).symm)

/-- Properties and single-variable pullback of `b1DegenerateCoordZero |α|` for `β = 0` and
`α ≠ 0`. -/
theorem b1DegenerateCoordZero_pullback {α : ℝ} (hα : α ≠ 0) :
    ContDiffOn ℝ ∞ (b1DegenerateCoordZero |α|) b1DegenerateDomainZero ∧
      (∀ y ∈ b1DegenerateDomainZero, b1DegenerateCoordZero |α| y ∈ b1Domain α) ∧
      (∀ y ∈ b1DegenerateDomainZero, Function.Injective (fderiv ℝ (b1DegenerateCoordZero |α|) y)) ∧
      (∀ y ∈ b1DegenerateDomainZero, ∀ u v : Fin 4 → ℝ,
        waveBilin (b1Profile α 0) (b1DegenerateCoordZero |α| y)
            (fderiv ℝ (b1DegenerateCoordZero |α|) y u)
            (fderiv ℝ (b1DegenerateCoordZero |α|) y v) =
          (α ^ 2 * (u 0 * v 1 + u 1 * v 0 + u 2 * v 2) + u 3 * v 3) / (y 3) ^ 2 +
            α ^ 2 * (u 0 * v 0)) := by
  set a : ℝ := |α|; have ha : 0 < a := abs_pos.mpr hα
  have hsh_pos : ∀ y ∈ b1DegenerateDomainZero, 0 < Real.sinh (a * y 0) := fun y hy ↦
    Real.sinh_pos_iff.mpr (mul_pos ha (mem_b1DegenerateDomainZero.mp hy).1)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y hy; have hs : Real.sinh (a * y 0) ≠ 0 := (hsh_pos y hy).ne'
    have hcz : ContDiffAt ℝ ∞ (fun z : Fin 4 → ℝ ↦ a * z 0) y :=
      contDiffAt_const.mul (b1CoordProj 0).contDiff.contDiffAt
    have p3 : ContDiffAt ℝ ∞ (b1CoordProj 3) y := (b1CoordProj 3).contDiff.contDiffAt
    have c0 : ContDiffAt ℝ ∞ (fun z : Fin 4 → ℝ ↦ a * Real.cosh (a * z 0) / Real.sinh (a * z 0))
        y := (contDiffAt_const.mul hcz.cosh).div hcz.sinh hs
    have c1 : ContDiffAt ℝ ∞
        (fun z : Fin 4 → ℝ ↦ -z 1 - (z 3) ^ 2 * Real.cosh (a * z 0) / (2 * a * Real.sinh (a * z 0)))
        y := (b1CoordProj 1).contDiff.contDiffAt.neg.sub (((p3.pow 2).mul hcz.cosh).div
      (contDiffAt_const.mul hcz.sinh) (mul_ne_zero (mul_ne_zero two_ne_zero ha.ne') hs))
    exact ((contDiffAt_vec4 c0 c1 (b1CoordProj 2).contDiff.contDiffAt (p3.div hcz.sinh hs)
      ).congr_of_eventuallyEq (Eventually.of_forall fun z ↦
        (b1DegenerateCoordZero_apply a z).symm)).contDiffWithinAt
  · intro y hy; have hs : 0 < Real.sinh (a * y 0) := hsh_pos y hy
    have hdiv := (one_lt_div hs).mpr (Real.sinh_lt_cosh (a * y 0))
    rw [mem_b1Domain, b1DegenerateCoordZero_apply]
    refine ⟨?_, div_ne_zero (mem_b1DegenerateDomainZero.mp hy).2.ne' hs.ne'⟩
    calc |α| = a * 1 := by ring
      _ < a * (Real.cosh (a * y 0) / Real.sinh (a * y 0)) := mul_lt_mul_of_pos_left hdiv ha
      _ = a * Real.cosh (a * y 0) / Real.sinh (a * y 0) := by ring
  · intro y hy u v huv; have hs : Real.sinh (a * y 0) ≠ 0 := (hsh_pos y hy).ne'
    rw [(hasFDerivAt_b1DegenerateCoordZero ha.ne' hs).fderiv] at huv
    have h0 := congrFun huv 0; have h1 := congrFun huv 1
    have h2 := congrFun huv 2; have h3 := congrFun huv 3
    simp only [b1DegenerateCoordZeroDerivCLM, mkCoordCLM4_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
    have hu0 : u 0 = v 0 := mul_left_cancel₀
      (neg_ne_zero.mpr (div_ne_zero (pow_ne_zero 2 ha.ne') (pow_ne_zero 2 hs))) h0
    have hu3 : u 3 = v 3 := by
      rw [hu0] at h3; exact mul_left_cancel₀ (one_div_ne_zero hs) (by linarith)
    have hu1 : u 1 = v 1 := by rw [hu0, hu3] at h1; linarith
    funext i; fin_cases i <;> assumption
  · intro y hy u v; have hs : Real.sinh (a * y 0) ≠ 0 := (hsh_pos y hy).ne'
    have hy3 : y 3 ≠ 0 := (mem_b1DegenerateDomainZero.mp hy).2.ne'
    rw [(hasFDerivAt_b1DegenerateCoordZero ha.ne' hs).fderiv, waveBilin_apply]
    simp only [b1DegenerateCoordZero_apply, b1Profile_eq_of_beta_eq_zero,
      b1DegenerateCoordZeroDerivCLM, mkCoordCLM4_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    rw [(sq_abs α).symm]; field_simp [ha.ne', hs, hy3]
    linear_combination
      (2 * a ^ 2 * u 0 * v 0 * (y 3) ^ 2 + 2 * a ^ 2 * Real.sinh (a * y 0) ^ 2 * u 2 * v 2) *
        Real.cosh_sq_sub_sinh_sq (a * y 0)

/-- **One-variable coordinate degeneration**: whenever `α = 0` or `β ∈ {0, 1, -1}`, model B1
admits an explicit smooth coordinate transformation `Φ` on a nonempty open domain `V` landing in
`b1Domain α` with injective Jacobian whose pulled-back metric depends solely on `y 3`. -/
theorem exists_oneVarCoordTransform_b1 {α β : ℝ} (hdeg : α = 0 ∨ β = 0 ∨ β = 1 ∨ β = -1) :
    ∃ (V : Opens (Fin 4 → ℝ)) (Φ : (Fin 4 → ℝ) → (Fin 4 → ℝ))
      (G : ℝ → (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ),
      (V : Set (Fin 4 → ℝ)).Nonempty ∧ ContDiffOn ℝ ∞ Φ V ∧
      (∀ y ∈ V, Φ y ∈ b1Domain α) ∧ (∀ y ∈ V, Function.Injective (fderiv ℝ Φ y)) ∧
      (∀ y ∈ V, ∀ u v : Fin 4 → ℝ,
        waveBilin (b1Profile α β) (Φ y) (fderiv ℝ Φ y u) (fderiv ℝ Φ y v) = G (y 3) u v) := by
  have hcases : (∃ c : ℝ, ∀ t : ℝ, |α| < t → b1Profile α β t = (t - c) ^ 2) ∨ (β = 0 ∧ α ≠ 0) := by
    rcases hdeg with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨0, fun t ht ↦ by
        rw [b1Profile_eq_sq_of_alpha_eq_zero (by rw [abs_zero] at ht; exact ht), sub_zero]⟩
    · by_cases hα : α = 0
      · subst hα; exact Or.inl ⟨0, fun t ht ↦ by
          rw [b1Profile_eq_sq_of_alpha_eq_zero (by rw [abs_zero] at ht; exact ht), sub_zero]⟩
      · exact Or.inr ⟨rfl, hα⟩
    · exact Or.inl ⟨-α, fun t ht ↦ by rw [b1Profile_eq_sq_of_beta_eq_one ht, sub_neg_eq_add]⟩
    · exact Or.inl ⟨α, fun t ht ↦ b1Profile_eq_sq_of_beta_eq_neg_one ht⟩
  rcases hcases with ⟨c, hprof⟩ | ⟨rfl, hα⟩
  · obtain ⟨hcd, hmap, hinj, hpull⟩ := b1DegenerateCoordSq_pullback hprof
    exact ⟨b1DegenerateDomainSq α c, b1DegenerateCoordSq c,
      fun z ↦ waveBilin (fun _ ↦ 1) ![0, 0, 0, z],
      b1DegenerateDomainSq_nonempty α c, hcd, hmap, hinj, hpull⟩
  · obtain ⟨hcd, hmap, hinj, hpull⟩ := b1DegenerateCoordZero_pullback hα
    let G : ℝ → (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ := fun z ↦
      (α ^ 2 * (z ^ 2)⁻¹) • ((b1CoordProj 0).smulRight (b1CoordProj 1) +
        (b1CoordProj 1).smulRight (b1CoordProj 0) + (b1CoordProj 2).smulRight (b1CoordProj 2)) +
      ((z ^ 2)⁻¹) • (b1CoordProj 3).smulRight (b1CoordProj 3) +
      (α ^ 2) • (b1CoordProj 0).smulRight (b1CoordProj 0)
    refine ⟨b1DegenerateDomainZero, b1DegenerateCoordZero |α|, G,
      b1DegenerateDomainZero_nonempty, hcd, hmap, hinj, fun y hy u v ↦ ?_⟩
    rw [hpull y hy u v]; simp only [G, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      b1CoordProj_apply, smul_eq_mul, div_eq_mul_inv]; ring

end Papers.arxiv_2012_08470
end
