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

/-!
# Spatially Homogeneous Wave-Like Model Type B2: Geometry and Bianchi III Symmetries

This module formalizes the spacetime geometry and symmetry algebra of the spatially homogeneous
wave-like Shapovalov type II model **B2** in `arXiv:2012.08470` (Osetrin, Osetrin, and
Filippov, *J. Math. Phys.* 2021):
$$ds^2 = \frac{1}{(x^3)^2}\left(2\,dx^0 dx^1 + (x^0)^\alpha\,(dx^2)^2 + (dx^3)^2\right)$$
on the open chart `b2Domain = {x : Fin 4 → ℝ | 0 < x 0 ∧ x 3 ≠ 0}`.

## Main declarations

- `Papers.arxiv_2012_08470.b2Domain`, `b2Domain_def`, `mem_b2Domain_iff`, `b2Domain_nonempty`:
  open coordinate domain `x⁰ > 0`, `x³ ≠ 0`.
- `Papers.arxiv_2012_08470.b2Profile`, `b2Profile_def`, `contDiffAt_b2Profile`,
  `hasDerivAt_b2Profile`, `deriv_b2Profile`: power wave profile `t ↦ t ^ α` and its smoothness
  and derivative on `(0, ∞)`.
- `Papers.arxiv_2012_08470.b2Matrix`, `b2Matrix_def`, `b2Matrix_det`, `b2Metric`,
  `b2Metric_def`, `isLorentzianMetric_b2Metric`: coordinate metric matrix with determinant
  `-(x⁰)^α / (x³)⁸` and smooth nondegenerate Lorentzian metric of signature `(3, 1)`.
- `Papers.arxiv_2012_08470.b2KillingX₀`, `b2KillingX₀_def`, `b2KillingX₁`, `b2KillingX₁_def`,
  `b2KillingX₂`, `b2KillingX₂_def`, `b2KillingX₃`, `b2KillingX₃_def`,
  `isKillingField_b2KillingX₀`, `isKillingField_b2KillingX₁`, `isKillingField_b2KillingX₂`,
  `isKillingField_b2KillingX₃`: the four independent Killing vector fields of model B2.
- `Papers.arxiv_2012_08470.isBianchiIIIKillingFrame_b2`,
  `b2SpatialHomogeneitySubalgebra`, `b2SpatialAlgebraEquivAffineLineProdReal`,
  `b2SpatialOrbit_finrank_eq_three`, `b2SpatialOrbit_linearIndependent`,
  `b2SpatialOrbit_spacelike`, `b2SpatialOrbitWitness_spacelike`: Bianchi type III symmetry
  subalgebra inside `KillingAlgebra`, `LieEquiv ℝ` onto `LieAlgebra.AffineLineProdReal`,
  three-dimensional orbit finrank, and a non-vacuous spacelike spatial-homogeneity orbit witness.
- `Papers.arxiv_2012_08470.b2AbelianKillingSubalgebra`,
  `isLieAbelian_b2AbelianKillingSubalgebra`, `b2_commuting_degeneration_of_alpha_eq_one`,
  `b2DegenerateChartOne`, `b2DegenerateChartTwo`, `exists_oneVarCoordTransform_b2`: commuting
  abelian Killing subalgebra at `α = 1` and explicit smooth coordinate charts reducing the metric
  to a single coordinate `y³` for `α ∈ {0, 1, 2}`.

## Source correspondence

- `main.tex` (`arXiv:2012.08470`): Section 3 (lines 347–392,
  436–439, Equations (24)–(26)).

## Formalization notes

None.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module PseudoRiemannian Set
  TauCeti.Manifold TopologicalSpace VectorField
open scoped BigOperators ContDiff Manifold Matrix Topology

noncomputable section

namespace Papers.arxiv_2012_08470

/-! ### 1. Chart Domain, Wave Profile, Matrix, and Lorentzian Metric -/

/-- Open coordinate chart `{x : Fin 4 → ℝ | 0 < x 0 ∧ x 3 ≠ 0}` for model B2. -/
def b2Domain : Opens (Fin 4 → ℝ) :=
  ⟨{x : Fin 4 → ℝ | 0 < x 0 ∧ x 3 ≠ 0},
    (isOpen_lt continuous_const (continuous_apply 0)).inter
      (isOpen_ne.preimage (continuous_apply 3))⟩
theorem b2Domain_def :
    (b2Domain : Set (Fin 4 → ℝ)) = {x : Fin 4 → ℝ | 0 < x 0 ∧ x 3 ≠ 0} := by
  rw [b2Domain]; rfl
@[simp] theorem mem_b2Domain_iff {x : Fin 4 → ℝ} :
    x ∈ b2Domain ↔ 0 < x 0 ∧ x 3 ≠ 0 := by
  change x ∈ (b2Domain : Set (Fin 4 → ℝ)) ↔ _; rw [b2Domain_def]; rfl

/-- The coordinate chart `b2Domain` is nonempty, witnessed by `(1, 0, 0, 1)`. -/
theorem b2Domain_nonempty : (b2Domain : Set (Fin 4 → ℝ)).Nonempty :=
  ⟨![1, 0, 0, 1], by simp⟩

/-- Wave-profile function `t ↦ t ^ α` (`Real.rpow`) of model B2. -/
def b2Profile (α t : ℝ) : ℝ := t ^ α
theorem b2Profile_def (α t : ℝ) : b2Profile α t = t ^ α := by rw [b2Profile]
@[simp] theorem b2Profile_apply (α t : ℝ) : b2Profile α t = t ^ α := by rw [b2Profile]
theorem b2Profile_pos {α t : ℝ} (ht : 0 < t) : 0 < b2Profile α t :=
  Real.rpow_pos_of_pos ht α
theorem b2Profile_ne_zero {α t : ℝ} (ht : 0 < t) : b2Profile α t ≠ 0 :=
  (b2Profile_pos ht).ne'

/-- Smoothness (`C^∞`) of `b2Profile α` at any positive wave coordinate `t > 0`. -/
theorem contDiffAt_b2Profile {α t : ℝ} (ht : 0 < t) : ContDiffAt ℝ ∞ (b2Profile α) t := by
  rw [show b2Profile α = fun s : ℝ ↦ s ^ α from funext (b2Profile_def α)]
  exact Real.contDiffAt_rpow_const_of_ne ht.ne'

/-- Explicit derivative `HasDerivAt (b2Profile α) (α * t ^ (α - 1)) t` for `t > 0`. -/
theorem hasDerivAt_b2Profile {α t : ℝ} (ht : 0 < t) :
    HasDerivAt (b2Profile α) (α * t ^ (α - 1)) t := by
  rw [show b2Profile α = fun s : ℝ ↦ s ^ α from funext (b2Profile_def α)]
  exact Real.hasDerivAt_rpow_const (Or.inl ht.ne')

/-- Explicit derivative `deriv (b2Profile α) t = α * t ^ (α - 1)`. -/
theorem deriv_b2Profile (α t : ℝ) : deriv (b2Profile α) t = α * t ^ (α - 1) := by
  rw [show b2Profile α = fun s : ℝ ↦ s ^ α from funext (b2Profile_def α)]
  exact Real.deriv_rpow_const t α

/-- Coordinate metric matrix `g_{ij}(x)` of model B2. -/
def b2Matrix (α : ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  waveMatrix (b2Profile α) x
theorem b2Matrix_def (α : ℝ) (x : Fin 4 → ℝ) :
    b2Matrix α x = waveMatrix (b2Profile α) x := by rw [b2Matrix]
@[simp] theorem b2Matrix_apply (α : ℝ) (x : Fin 4 → ℝ) (i j : Fin 4) :
    b2Matrix α x i j = waveMatrix (b2Profile α) x i j := by rw [b2Matrix]
theorem b2Matrix_isSymm (α : ℝ) (x : Fin 4 → ℝ) : (b2Matrix α x).IsSymm :=
  waveMatrix_isSymm (b2Profile α) x

/-- Determinant formula `det(g_{ij}) = -(x⁰)^α / (x³)⁸` for model B2. -/
theorem b2Matrix_det (α : ℝ) (x : Fin 4 → ℝ) :
    (b2Matrix α x).det = -((x 0) ^ α) / (x 3) ^ 8 := by
  simpa [b2Matrix_def, b2Profile_apply] using waveMatrix_det (b2Profile α) x

/-- Nonvanishing of `det(g_{ij})` everywhere on `b2Domain`. -/
theorem b2Matrix_det_ne_zero {α : ℝ} {x : Fin 4 → ℝ} (hx : x ∈ b2Domain) :
    (b2Matrix α x).det ≠ 0 := by
  rw [mem_b2Domain_iff] at hx
  exact waveMatrix_det_ne_zero (b2Profile_ne_zero hx.1) hx.2

/-- Smooth nondegenerate Lorentzian metric `b2Metric α` on `b2Domain`. -/
def b2Metric (α : ℝ) : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := b2Domain) :=
  waveMetric b2Domain (b2Profile α)
    (fun _ hx ↦ contDiffAt_b2Profile (mem_b2Domain_iff.mp hx).1)
    (fun _ hx ↦ b2Profile_pos (mem_b2Domain_iff.mp hx).1)
    (fun _ hx ↦ (mem_b2Domain_iff.mp hx).2)

theorem b2Metric_def (α : ℝ) :
    b2Metric α = waveMetric b2Domain (b2Profile α)
      (fun _ hx ↦ contDiffAt_b2Profile (mem_b2Domain_iff.mp hx).1)
      (fun _ hx ↦ b2Profile_pos (mem_b2Domain_iff.mp hx).1)
      (fun _ hx ↦ (mem_b2Domain_iff.mp hx).2) := by rw [b2Metric]
/-- Smoothness instance for the Levi-Civita connection of `b2Metric α`. -/
instance instContMDiffCovariantDerivativeB2Metric (α : ℝ) :
    ContMDiffCovariantDerivative (b2Metric α).leviCivitaConnection ∞ :=
  (b2Metric α).isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
@[simp] theorem b2Metric_apply (α : ℝ) (x : b2Domain) (u v : Fin 4 → ℝ) :
    b2Metric α x u v =
      (u 0 * v 1 + u 1 * v 0 + ((x : Fin 4 → ℝ) 0) ^ α * (u 2 * v 2) + u 3 * v 3) /
        ((x : Fin 4 → ℝ) 3) ^ 2 := by
  rw [b2Metric_def, waveMetric_apply, b2Profile_apply]
/-- Every model B2 metric has Lorentzian signature `(3, 1)` (`IsLorentzianMetric 3`). -/
theorem isLorentzianMetric_b2Metric (α : ℝ) : IsLorentzianMetric 3 (b2Metric α) := by
  rw [b2Metric_def]
  exact isLorentzianMetric_waveMetric b2Domain (b2Profile α)
    (fun _ hx ↦ contDiffAt_b2Profile (mem_b2Domain_iff.mp hx).1)
    (fun _ hx ↦ b2Profile_pos (mem_b2Domain_iff.mp hx).1)
    (fun _ hx ↦ (mem_b2Domain_iff.mp hx).2)

/-! ### 2. Killing Vector Fields, Bianchi III Frame, and Spacelike 3D Orbit -/

/-- First Killing vector field `X₀ = ∂₁` of model B2. -/
def b2KillingX₀ : (Fin 4 → ℝ) → (Fin 4 → ℝ) := waveKillingX₀
theorem b2KillingX₀_def : b2KillingX₀ = waveKillingX₀ := by rw [b2KillingX₀]
@[simp] theorem b2KillingX₀_apply (x : Fin 4 → ℝ) : b2KillingX₀ x = ![0, 1, 0, 0] := by
  rw [b2KillingX₀_def]; rfl

/-- Second Killing vector field `X₁ = ∂₂` of model B2. -/
def b2KillingX₁ : (Fin 4 → ℝ) → (Fin 4 → ℝ) := waveKillingX₁
theorem b2KillingX₁_def : b2KillingX₁ = waveKillingX₁ := by rw [b2KillingX₁]
@[simp] theorem b2KillingX₁_apply (x : Fin 4 → ℝ) : b2KillingX₁ x = ![0, 0, 1, 0] := by
  rw [b2KillingX₁_def]; rfl

/-- Third Killing vector field `X₂ = 2 x¹ ∂₁ + x² ∂₂ + x³ ∂₃` of model B2. -/
def b2KillingX₂ : (Fin 4 → ℝ) → (Fin 4 → ℝ) := waveKillingX₂
theorem b2KillingX₂_def : b2KillingX₂ = waveKillingX₂ := by rw [b2KillingX₂]
@[simp] theorem b2KillingX₂_apply (x : Fin 4 → ℝ) :
    b2KillingX₂ x = ![0, 2 * x 1, x 2, x 3] := by
  rw [b2KillingX₂_def]; rfl

/-- Fourth Killing vector field `X₃ = x⁰ ∂₀ + ((1 - α)/2) x² ∂₂ + (x³/2) ∂₃` of model B2. -/
def b2KillingX₃ (α : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![x 0, 0, ((1 - α) / 2) * x 2, x 3 / 2]
theorem b2KillingX₃_def (α : ℝ) (x : Fin 4 → ℝ) :
    b2KillingX₃ α x = ![x 0, 0, ((1 - α) / 2) * x 2, x 3 / 2] := by rw [b2KillingX₃]
@[simp] theorem b2KillingX₃_apply (α : ℝ) (x : Fin 4 → ℝ) :
    b2KillingX₃ α x = ![x 0, 0, ((1 - α) / 2) * x 2, x 3 / 2] := by rw [b2KillingX₃]

private def b2CLM4 (L : (Fin 4 → ℝ) → (Fin 4 → ℝ))
    (hadd : ∀ u v, L (u + v) = L u + L v) (hsmul : ∀ (r : ℝ) u, L (r • u) = r • L u) :
    (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  LinearMap.toContinuousLinearMap { toFun := L, map_add' := hadd, map_smul' := hsmul }
@[simp] private theorem b2CLM4_apply (L : (Fin 4 → ℝ) → (Fin 4 → ℝ))
    (hadd : ∀ u v, L (u + v) = L u + L v) (hsmul : ∀ (r : ℝ) u, L (r • u) = r • L u)
    (u : Fin 4 → ℝ) : b2CLM4 L hadd hsmul u = L u := rfl

private def b2KillingX₂CLM : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  b2CLM4 b2KillingX₂ (fun _ _ ↦ by funext i; fin_cases i <;> simp; ring)
    (fun _ _ ↦ by funext i; fin_cases i <;> simp; ring)

private def b2KillingX₃CLM (α : ℝ) : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  b2CLM4 (b2KillingX₃ α) (fun _ _ ↦ by funext i; fin_cases i <;> simp <;> ring)
    (fun _ _ ↦ by funext i; fin_cases i <;> simp <;> ring)

private theorem fderiv_b2KillingX₀ (x : Fin 4 → ℝ) : fderiv ℝ b2KillingX₀ x = 0 := by
  rw [show b2KillingX₀ = fun _ : Fin 4 → ℝ ↦ (![0, 1, 0, 0] : Fin 4 → ℝ) from
    funext b2KillingX₀_apply, fderiv_const_apply]

private theorem fderiv_b2KillingX₁ (x : Fin 4 → ℝ) : fderiv ℝ b2KillingX₁ x = 0 := by
  rw [show b2KillingX₁ = fun _ : Fin 4 → ℝ ↦ (![0, 0, 1, 0] : Fin 4 → ℝ) from
    funext b2KillingX₁_apply, fderiv_const_apply]

private theorem fderiv_b2KillingX₂ (x : Fin 4 → ℝ) :
    fderiv ℝ b2KillingX₂ x = b2KillingX₂CLM := b2KillingX₂CLM.hasFDerivAt.fderiv

private theorem fderiv_b2KillingX₃ (α : ℝ) (x : Fin 4 → ℝ) :
    fderiv ℝ (b2KillingX₃ α) x = b2KillingX₃CLM α := (b2KillingX₃CLM α).hasFDerivAt.fderiv

/-- `b2KillingX₀` is a Killing vector field of `b2Metric α`. -/
theorem isKillingField_b2KillingX₀ (α : ℝ) :
    (b2Metric α).IsKillingField (b2Metric α).leviCivitaConnection
      (openVectorField b2Domain b2KillingX₀) := by
  rw [b2Metric_def, b2KillingX₀_def]
  exact isKillingField_waveKillingX₀ b2Domain (b2Profile α) _ _ _

/-- `b2KillingX₁` is a Killing vector field of `b2Metric α`. -/
theorem isKillingField_b2KillingX₁ (α : ℝ) :
    (b2Metric α).IsKillingField (b2Metric α).leviCivitaConnection
      (openVectorField b2Domain b2KillingX₁) := by
  rw [b2Metric_def, b2KillingX₁_def]
  exact isKillingField_waveKillingX₁ b2Domain (b2Profile α) _ _ _

/-- `b2KillingX₂` is a Killing vector field of `b2Metric α`. -/
theorem isKillingField_b2KillingX₂ (α : ℝ) :
    (b2Metric α).IsKillingField (b2Metric α).leviCivitaConnection
      (openVectorField b2Domain b2KillingX₂) := by
  rw [b2Metric_def, b2KillingX₂_def]
  exact isKillingField_waveKillingX₂ b2Domain (b2Profile α) _ _ _

/-- `b2KillingX₃ α` is a Killing vector field of `b2Metric α`. -/
theorem isKillingField_b2KillingX₃ (α : ℝ) :
    (b2Metric α).IsKillingField (b2Metric α).leviCivitaConnection
      (openVectorField b2Domain (b2KillingX₃ α)) := by
  have heq : (fun x : Fin 4 → ℝ ↦
        ![id (x 0), (0 : ℝ) * (x 3) ^ 2, ((1 - α) / 2) * x 2, (1 / 2 : ℝ) * x 3]) =
      b2KillingX₃ α := by
    funext x i; fin_cases i <;> simp [div_eq_mul_inv, mul_comm]
  have hk := isKillingField_waveMetric_ansatz b2Domain (b2Profile α)
    (fun _ hx ↦ contDiffAt_b2Profile (mem_b2Domain_iff.mp hx).1)
    (fun _ hx ↦ b2Profile_pos (mem_b2Domain_iff.mp hx).1)
    (fun _ hx ↦ (mem_b2Domain_iff.mp hx).2)
    id (fun _ ↦ (1 / 2 : ℝ)) 0 ((1 - α) / 2)
    (fun _ _ ↦ differentiableAt_id) (fun _ _ ↦ differentiableAt_const _)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
    (fun x hx ↦ by
      rw [mem_b2Domain_iff] at hx
      rw [id_eq, deriv_b2Profile, b2Profile_apply]
      have hxt : (x 0) ^ (α - 1) * x 0 = (x 0) ^ α := by
        simpa only [Real.rpow_one, sub_add_cancel] using (Real.rpow_add hx.1 (α - 1) 1).symm
      calc
        x 0 * (α * (x 0) ^ (α - 1)) + 2 * ((1 - α) / 2 - 1 / 2) * (x 0) ^ α
          = α * ((x 0) ^ (α - 1) * x 0) - α * (x 0) ^ α := by ring
        _ = 0 := by rw [hxt]; ring)
  rw [b2Metric_def]; rwa [heq] at hk

theorem coordBracket_b2Killing_X₀_X₁ (x : Fin 4 → ℝ) :
    coordBracket b2KillingX₀ b2KillingX₁ x = 0 := by
  rw [coordBracket_def, fderiv_b2KillingX₀, fderiv_b2KillingX₁]; simp

theorem coordBracket_b2Killing_X₀_X₂ (x : Fin 4 → ℝ) :
    coordBracket b2KillingX₀ b2KillingX₂ x = (2 : ℝ) • b2KillingX₀ x := by
  rw [coordBracket_def, fderiv_b2KillingX₀, fderiv_b2KillingX₂]
  funext i; fin_cases i <;> simp [b2KillingX₂CLM]

theorem coordBracket_b2Killing_X₀_X₃ (α : ℝ) (x : Fin 4 → ℝ) :
    coordBracket b2KillingX₀ (b2KillingX₃ α) x = 0 := by
  rw [coordBracket_def, fderiv_b2KillingX₀, fderiv_b2KillingX₃]
  funext i; fin_cases i <;> simp [b2KillingX₃CLM]

theorem coordBracket_b2Killing_X₁_X₂ (x : Fin 4 → ℝ) :
    coordBracket b2KillingX₁ b2KillingX₂ x = b2KillingX₁ x := by
  rw [coordBracket_def, fderiv_b2KillingX₁, fderiv_b2KillingX₂]
  funext i; fin_cases i <;> simp [b2KillingX₂CLM]

theorem coordBracket_b2Killing_X₁_X₃ (α : ℝ) (x : Fin 4 → ℝ) :
    coordBracket b2KillingX₁ (b2KillingX₃ α) x = ((1 - α) / 2) • b2KillingX₁ x := by
  rw [coordBracket_def, fderiv_b2KillingX₁, fderiv_b2KillingX₃]
  funext i; fin_cases i <;> simp [b2KillingX₃CLM]

theorem coordBracket_b2Killing_X₂_X₃ (α : ℝ) (x : Fin 4 → ℝ) :
    coordBracket b2KillingX₂ (b2KillingX₃ α) x = 0 := by
  rw [coordBracket_def, fderiv_b2KillingX₂, fderiv_b2KillingX₃]
  funext i; fin_cases i <;> simp [b2KillingX₂CLM, b2KillingX₃CLM]

/-- Pointwise linear independence of the four Killing vectors `(X₀, X₁, X₂, X₃)` everywhere on
`b2Domain`. -/
theorem b2Killing_linearIndependent (α : ℝ) {x : Fin 4 → ℝ} (hx : x ∈ b2Domain) :
    LinearIndependent ℝ ![b2KillingX₀ x, b2KillingX₁ x, b2KillingX₂ x, b2KillingX₃ α x] := by
  rw [mem_b2Domain_iff] at hx; rw [Fintype.linearIndependent_iff]; intro c hc i
  have h0 := congrFun hc 0; have h1 := congrFun hc 1
  have h2 := congrFun hc 2; have h3 := congrFun hc 3
  simp only [Fin.sum_univ_four, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    b2KillingX₀_apply, b2KillingX₁_apply, b2KillingX₂_apply, b2KillingX₃_apply,
    mul_zero, mul_one, zero_add, add_zero] at h0 h1 h2 h3
  have hc3 : c 3 = 0 := (mul_eq_zero.mp h0).resolve_right hx.1.ne'
  simp only [hc3, zero_mul, add_zero] at h3
  have hc2 : c 2 = 0 := (mul_eq_zero.mp h3).resolve_right hx.2
  have hc0 : c 0 = 0 := by linear_combination h1 - 2 * x 1 * hc2
  have hc1 : c 1 = 0 := by linear_combination h2 - x 2 * hc2 - ((1 - α) / 2 * x 2) * hc3
  fin_cases i <;> assumption

/-- The four Killing vector fields `(X₀, X₁, X₂, X₃)` of model B2 form a Bianchi type III
Killing frame on `b2Domain` with structure parameter `(1 - α) / 2`. -/
theorem isBianchiIIIKillingFrame_b2 (α : ℝ) :
    IsBianchiIIIKillingFrame b2Domain ((1 - α) / 2)
      b2KillingX₀ b2KillingX₁ b2KillingX₂ (b2KillingX₃ α) where
  smooth_X₀ := by
    rw [show b2KillingX₀ = fun _ : Fin 4 → ℝ ↦ (![0, 1, 0, 0] : Fin 4 → ℝ) from
      funext b2KillingX₀_apply]
    exact contDiffOn_const
  smooth_X₁ := by
    rw [show b2KillingX₁ = fun _ : Fin 4 → ℝ ↦ (![0, 0, 1, 0] : Fin 4 → ℝ) from
      funext b2KillingX₁_apply]
    exact contDiffOn_const
  smooth_X₂ := b2KillingX₂CLM.contDiff.contDiffOn
  smooth_X₃ := (b2KillingX₃CLM α).contDiff.contDiffOn
  linearIndependent := fun _ hx ↦ b2Killing_linearIndependent α hx
  bracket_X₀_X₁ := fun x _ ↦ coordBracket_b2Killing_X₀_X₁ x
  bracket_X₀_X₂ := fun x _ ↦ coordBracket_b2Killing_X₀_X₂ x
  bracket_X₀_X₃ := fun x _ ↦ coordBracket_b2Killing_X₀_X₃ α x
  bracket_X₁_X₂ := fun x _ ↦ coordBracket_b2Killing_X₁_X₂ x
  bracket_X₁_X₃ := fun x _ ↦ coordBracket_b2Killing_X₁_X₃ α x
  bracket_X₂_X₃ := fun x _ ↦ coordBracket_b2Killing_X₂_X₃ α x

/-- Manifold Lie bracket form of all six Killing commutator relations on `b2Domain`. -/
theorem mlieBracket_b2Killing_eq (α : ℝ) (x : b2Domain) :
    mlieBracket 𝓘(ℝ, Fin 4 → ℝ) (openVectorField b2Domain b2KillingX₀)
        (openVectorField b2Domain b2KillingX₁) x = 0 ∧
      mlieBracket 𝓘(ℝ, Fin 4 → ℝ) (openVectorField b2Domain b2KillingX₀)
        (openVectorField b2Domain b2KillingX₂) x = (2 : ℝ) • b2KillingX₀ x ∧
      mlieBracket 𝓘(ℝ, Fin 4 → ℝ) (openVectorField b2Domain b2KillingX₀)
        (openVectorField b2Domain (b2KillingX₃ α)) x = 0 ∧
      mlieBracket 𝓘(ℝ, Fin 4 → ℝ) (openVectorField b2Domain b2KillingX₁)
        (openVectorField b2Domain b2KillingX₂) x = b2KillingX₁ x ∧
      mlieBracket 𝓘(ℝ, Fin 4 → ℝ) (openVectorField b2Domain b2KillingX₁)
        (openVectorField b2Domain (b2KillingX₃ α)) x = ((1 - α) / 2) • b2KillingX₁ x ∧
      mlieBracket 𝓘(ℝ, Fin 4 → ℝ) (openVectorField b2Domain b2KillingX₂)
        (openVectorField b2Domain (b2KillingX₃ α)) x = 0 := by
  have hf := isBianchiIIIKillingFrame_b2 α
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | exact (mlieBracket_openVectorField_eq_coordBracket (hf.diff_X₀ x.1 x.2)
        (hf.diff_X₁ x.1 x.2)).trans (coordBracket_b2Killing_X₀_X₁ x.1)
    | exact (mlieBracket_openVectorField_eq_coordBracket (hf.diff_X₀ x.1 x.2)
        (hf.diff_X₂ x.1 x.2)).trans (coordBracket_b2Killing_X₀_X₂ x.1)
    | exact (mlieBracket_openVectorField_eq_coordBracket (hf.diff_X₀ x.1 x.2)
        (hf.diff_X₃ x.1 x.2)).trans (coordBracket_b2Killing_X₀_X₃ α x.1)
    | exact (mlieBracket_openVectorField_eq_coordBracket (hf.diff_X₁ x.1 x.2)
        (hf.diff_X₂ x.1 x.2)).trans (coordBracket_b2Killing_X₁_X₂ x.1)
    | exact (mlieBracket_openVectorField_eq_coordBracket (hf.diff_X₁ x.1 x.2)
        (hf.diff_X₃ x.1 x.2)).trans (coordBracket_b2Killing_X₁_X₃ α x.1)
    | exact (mlieBracket_openVectorField_eq_coordBracket (hf.diff_X₂ x.1 x.2)
        (hf.diff_X₃ x.1 x.2)).trans (coordBracket_b2Killing_X₂_X₃ α x.1)

/-- Genuine three-dimensional spatial-homogeneity Lie subalgebra spanned by `(X₁, X₂, X₃)`
inside `(b2Metric α).KillingAlgebra`. -/
def b2SpatialHomogeneitySubalgebra (α : ℝ) : LieSubalgebra ℝ (b2Metric α).KillingAlgebra :=
  spatialHomogeneityKillingSubalgebra (b2Metric α)
    (isBianchiIIIKillingFrame_b2 α).smooth_X₁
    (isBianchiIIIKillingFrame_b2 α).smooth_X₂
    (isBianchiIIIKillingFrame_b2 α).smooth_X₃
    (isKillingField_b2KillingX₁ α)
    (isKillingField_b2KillingX₂ α)
    (isKillingField_b2KillingX₃ α)

theorem b2SpatialHomogeneitySubalgebra_def (α : ℝ) :
    b2SpatialHomogeneitySubalgebra α =
      spatialHomogeneityKillingSubalgebra (b2Metric α)
        (isBianchiIIIKillingFrame_b2 α).smooth_X₁
        (isBianchiIIIKillingFrame_b2 α).smooth_X₂
        (isBianchiIIIKillingFrame_b2 α).smooth_X₃
        (isKillingField_b2KillingX₁ α)
        (isKillingField_b2KillingX₂ α)
        (isKillingField_b2KillingX₃ α) := by rw [b2SpatialHomogeneitySubalgebra]

/-- **Bianchi type III classification of model B2**: the genuine spatial-homogeneity Lie
subalgebra `b2SpatialHomogeneitySubalgebra α` inside `(b2Metric α).KillingAlgebra` is
Lie-isomorphic (`≃ₗ⁅ℝ⁆`) to `LieAlgebra.AffineLineProdReal`. -/
def b2SpatialAlgebraEquivAffineLineProdReal (α : ℝ) :
    ↥(b2SpatialHomogeneitySubalgebra α) ≃ₗ⁅ℝ⁆ LieAlgebra.AffineLineProdReal :=
  bianchiIIIKillingSubalgebraEquiv (b2Metric α) (isBianchiIIIKillingFrame_b2 α)
    b2Domain_nonempty (isKillingField_b2KillingX₁ α)
    (isKillingField_b2KillingX₂ α) (isKillingField_b2KillingX₃ α)

/-- Everywhere on `b2Domain`, the spatial-homogeneity Killing subalgebra spans a
three-dimensional tangent orbit subspace. -/
theorem b2SpatialOrbit_finrank_eq_three (α : ℝ) (x : b2Domain) :
    Module.finrank ℝ
      (ContMDiffNondegenerateMetric.KillingAlgebra.orbitSubmodule
        (b2Metric α) (b2SpatialHomogeneitySubalgebra α) x) = 3 := by
  rw [b2SpatialHomogeneitySubalgebra_def]
  exact finrank_spatialHomogeneityOrbit_eq_three (b2Metric α) (isBianchiIIIKillingFrame_b2 α)
    (isKillingField_b2KillingX₁ α) (isKillingField_b2KillingX₂ α)
    (isKillingField_b2KillingX₃ α) x

/-- Explicit basepoint `(1, -1/4, 0, 1) ∈ b2Domain` witnessing a spacelike 3D spatial-homogeneity
orbit for every parameter `α : ℝ`. -/
def b2SpatialWitnessPt : Fin 4 → ℝ := ![1, -1 / 4, 0, 1]
private theorem b2SpatialWitnessPt_def : b2SpatialWitnessPt = ![1, -1 / 4, 0, 1] := by
  rw [b2SpatialWitnessPt]
theorem b2SpatialWitnessPt_mem : b2SpatialWitnessPt ∈ b2Domain := by
  simp [b2SpatialWitnessPt_def]

/-- At `b2SpatialWitnessPt`, the three spatial-homogeneity generators `(X₁, X₂, X₃)` are linearly
independent for every `α : ℝ`. -/
theorem b2SpatialOrbit_linearIndependent (α : ℝ) :
    LinearIndependent ℝ
      ![b2KillingX₁ b2SpatialWitnessPt, b2KillingX₂ b2SpatialWitnessPt,
        b2KillingX₃ α b2SpatialWitnessPt] := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  have h0 := congrFun hc 0; have h1 := congrFun hc 1; have h2 := congrFun hc 2
  simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    b2SpatialWitnessPt_def, b2KillingX₁_apply, b2KillingX₂_apply, b2KillingX₃_apply] at h0 h1 h2
  have hc2 : c 2 = 0 := by linarith
  have hc1 : c 1 = 0 := by linarith
  have hc0 : c 0 = 0 := by linarith
  fin_cases i <;> assumption

/-- Exact squared-norm formula `g(c₁ X₁ + c₂ X₂ + c₃ X₃) = c₁² + c₂² + c₃² / 4` at
`b2SpatialWitnessPt`. -/
theorem b2SpatialOrbit_metric_apply (α c₁ c₂ c₃ : ℝ) :
    b2Metric α ⟨b2SpatialWitnessPt, b2SpatialWitnessPt_mem⟩
        (c₁ • b2KillingX₁ b2SpatialWitnessPt + c₂ • b2KillingX₂ b2SpatialWitnessPt +
          c₃ • b2KillingX₃ α b2SpatialWitnessPt)
        (c₁ • b2KillingX₁ b2SpatialWitnessPt + c₂ • b2KillingX₂ b2SpatialWitnessPt +
          c₃ • b2KillingX₃ α b2SpatialWitnessPt) =
      c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2 / 4 := by
  let v : Fin 4 → ℝ :=
    c₁ • b2KillingX₁ b2SpatialWitnessPt + c₂ • b2KillingX₂ b2SpatialWitnessPt +
      c₃ • b2KillingX₃ α b2SpatialWitnessPt
  rw [b2Metric_apply α ⟨b2SpatialWitnessPt, b2SpatialWitnessPt_mem⟩ v v]
  simp [v, b2SpatialWitnessPt_def]; ring

/-- **Spacelike 3D spatial-homogeneity orbit witness**: at `b2SpatialWitnessPt`, every nonzero
linear combination of `(X₁, X₂, X₃)` is strictly spacelike for `b2Metric α`. -/
theorem b2SpatialOrbit_spacelike (α c₁ c₂ c₃ : ℝ) (hc : (c₁, c₂, c₃) ≠ (0, 0, 0)) :
    0 < b2Metric α ⟨b2SpatialWitnessPt, b2SpatialWitnessPt_mem⟩
      (c₁ • b2KillingX₁ b2SpatialWitnessPt + c₂ • b2KillingX₂ b2SpatialWitnessPt +
        c₃ • b2KillingX₃ α b2SpatialWitnessPt)
      (c₁ • b2KillingX₁ b2SpatialWitnessPt + c₂ • b2KillingX₂ b2SpatialWitnessPt +
        c₃ • b2KillingX₃ α b2SpatialWitnessPt) := by
  rw [b2SpatialOrbit_metric_apply]
  by_contra hle; push Not at hle
  exact hc (Prod.ext (by nlinarith [sq_nonneg c₂, sq_nonneg c₃])
    (Prod.ext (by nlinarith [sq_nonneg c₁, sq_nonneg c₃])
      (by nlinarith [sq_nonneg c₁, sq_nonneg c₂])))

/-- **Spacelike 3D spatial-homogeneity orbit witness**: at `b2SpatialWitnessPt`, every nonzero
vector in the spatial-homogeneity Killing orbit `orbitSubmodule` is strictly spacelike
(`IsSpacelikeVector`). -/
theorem b2SpatialOrbitWitness_spacelike (α : ℝ) :
    ∀ v ∈ ContMDiffNondegenerateMetric.KillingAlgebra.orbitSubmodule
      (b2Metric α) (b2SpatialHomogeneitySubalgebra α)
      ⟨b2SpatialWitnessPt, b2SpatialWitnessPt_mem⟩,
      v ≠ 0 →
        IsSpacelikeVector (b2Metric α) ⟨b2SpatialWitnessPt, b2SpatialWitnessPt_mem⟩ v := by
  intro v hv hv0
  let x : b2Domain := ⟨b2SpatialWitnessPt, b2SpatialWitnessPt_mem⟩
  rw [b2SpatialHomogeneitySubalgebra_def,
    (isBianchiIIIKillingFrame_b2 α).mem_spatialHomogeneityOrbit_iff
      (b2Metric α) (isKillingField_b2KillingX₁ α)
      (isKillingField_b2KillingX₂ α) (isKillingField_b2KillingX₃ α) x v] at hv
  rcases hv with ⟨c₁, c₂, c₃, hv_eq⟩
  let w : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x :=
    c₁ • b2KillingX₁ b2SpatialWitnessPt + c₂ • b2KillingX₂ b2SpatialWitnessPt +
      c₃ • b2KillingX₃ α b2SpatialWitnessPt
  have hvw : v = w := hv_eq
  have hc : (c₁, c₂, c₃) ≠ (0, 0, 0) := by
    intro hzero
    have hc1 : c₁ = 0 := congrArg Prod.fst hzero
    have hc2 : c₂ = 0 := congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.1) hzero
    have hc3 : c₃ = 0 := congrArg (fun p : ℝ × ℝ × ℝ ↦ p.2.2) hzero
    apply hv0
    rw [hvw]
    change (w : Fin 4 → ℝ) = 0
    simp only [w, hc1, hc2, hc3, zero_smul, add_zero]
    rfl
  rw [isSpacelikeVector_iff, hvw]
  exact b2SpatialOrbit_spacelike α c₁ c₂ c₃ hc

/-! ### 3. Commuting Degeneration (`α = 1`) and One-Variable Degeneration (`α ∈ {0, 1, 2}`) -/

/-- Genuine three-dimensional abelian Killing Lie subalgebra spanned by `(X₀, X₁, X₃)` inside
`(b2Metric α).KillingAlgebra`. -/
def b2AbelianKillingSubalgebra (α : ℝ) : LieSubalgebra ℝ (b2Metric α).KillingAlgebra :=
  abelianKillingSubalgebra (b2Metric α)
    (isBianchiIIIKillingFrame_b2 α).smooth_X₀
    (isBianchiIIIKillingFrame_b2 α).smooth_X₁
    (isBianchiIIIKillingFrame_b2 α).smooth_X₃
    (isKillingField_b2KillingX₀ α)
    (isKillingField_b2KillingX₁ α)
    (isKillingField_b2KillingX₃ α)

theorem b2AbelianKillingSubalgebra_def (α : ℝ) :
    b2AbelianKillingSubalgebra α =
      abelianKillingSubalgebra (b2Metric α)
        (isBianchiIIIKillingFrame_b2 α).smooth_X₀
        (isBianchiIIIKillingFrame_b2 α).smooth_X₁
        (isBianchiIIIKillingFrame_b2 α).smooth_X₃
        (isKillingField_b2KillingX₀ α)
        (isKillingField_b2KillingX₁ α)
        (isKillingField_b2KillingX₃ α) := by rw [b2AbelianKillingSubalgebra]

/-- When `α = 1`, the Killing Lie subalgebra `b2AbelianKillingSubalgebra α` spanned by
`(X₀, X₁, X₃)` is abelian (`IsLieAbelian`). -/
theorem isLieAbelian_b2AbelianKillingSubalgebra {α : ℝ} (hα : α = 1) :
    IsLieAbelian (b2AbelianKillingSubalgebra α) := by
  rw [b2AbelianKillingSubalgebra_def]
  exact isLieAbelian_killingSubalgebra_of_c_eq_zero (b2Metric α) (isBianchiIIIKillingFrame_b2 α)
    (by rw [hα]; ring)
    (isKillingField_b2KillingX₀ α)
    (isKillingField_b2KillingX₁ α)
    (isKillingField_b2KillingX₃ α)

/-- **Commuting Killing-vector degeneration at `α = 1`**: when `α = 1`, `(1 - α) / 2 = 0`, so
`X₃` commutes with `X₀, X₁, X₂` and `(X₀, X₁, X₃)` spans a 3D abelian Killing subalgebra on
`b2Domain`. -/
theorem b2_commuting_degeneration_of_alpha_eq_one {α : ℝ} (hα : α = 1) :
    (∀ x ∈ b2Domain, coordBracket b2KillingX₀ b2KillingX₁ x = 0) ∧
      (∀ x ∈ b2Domain, coordBracket b2KillingX₀ (b2KillingX₃ α) x = 0) ∧
      (∀ x ∈ b2Domain, coordBracket b2KillingX₁ (b2KillingX₃ α) x = 0) ∧
      (∀ x ∈ b2Domain, coordBracket b2KillingX₂ (b2KillingX₃ α) x = 0) ∧
      (∀ x ∈ b2Domain,
        LinearIndependent ℝ ![b2KillingX₀ x, b2KillingX₁ x, b2KillingX₃ α x]) := by
  have hc : (1 - α) / 2 = 0 := by rw [hα]; ring
  have hcomm := (isBianchiIIIKillingFrame_b2 α).commuting_degeneration_of_c_eq_zero hc
  refine ⟨hcomm.1, hcomm.2.1, hcomm.2.2.1, hcomm.2.2.2, fun x hx ↦ ?_⟩
  have h4 := b2Killing_linearIndependent α hx
  rw [Fintype.linearIndependent_iff] at h4 ⊢
  intro c hsum i
  let c4 : Fin 4 → ℝ := ![c 0, c 1, 0, c 2]
  have hsum4 : ∑ j : Fin 4,
      c4 j • ![b2KillingX₀ x, b2KillingX₁ x, b2KillingX₂ x, b2KillingX₃ α x] j = 0 := by
    simpa [c4, Fin.sum_univ_four, Fin.sum_univ_three] using hsum
  fin_cases i
  · exact h4 c4 hsum4 0
  · exact h4 c4 hsum4 1
  · exact h4 c4 hsum4 3

/-- **One-variable degeneration for `α = 0`**: `waveBilin (b2Profile 0) y u v` already depends
solely on the single coordinate `y 3` on `b2Domain` (with `Φ = id`). -/
theorem b2_degenerate_alpha_zero (y u v : Fin 4 → ℝ) :
    waveBilin (b2Profile 0) y u v =
      (u 0 * v 1 + u 1 * v 0 + u 2 * v 2 + u 3 * v 3) / (y 3) ^ 2 := by
  rw [waveBilin_apply, b2Profile_apply, Real.rpow_zero]; ring

theorem b2_degenerate_alpha_zero_depends_only_on_y3 {y y' : Fin 4 → ℝ} (hy3 : y 3 = y' 3)
    (u v : Fin 4 → ℝ) :
    waveBilin (b2Profile 0) (id y) (fderiv ℝ id y u) (fderiv ℝ id y v) =
      waveBilin (b2Profile 0) (id y') (fderiv ℝ id y' u) (fderiv ℝ id y' v) := by
  rw [(hasFDerivAt_id y).fderiv, (hasFDerivAt_id y').fderiv, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.id_apply, id_eq, id_eq, b2_degenerate_alpha_zero,
    b2_degenerate_alpha_zero, hy3]

/-- Open domain `{y : Fin 4 → ℝ | y 3 ≠ 0}` for the one-variable coordinate chart at `α = 1`. -/
def b2DegenerateDomainOne : Set (Fin 4 → ℝ) := {y : Fin 4 → ℝ | y 3 ≠ 0}
private theorem b2DegenerateDomainOne_def :
    b2DegenerateDomainOne = {y : Fin 4 → ℝ | y 3 ≠ 0} := by rw [b2DegenerateDomainOne]
theorem isOpen_b2DegenerateDomainOne : IsOpen b2DegenerateDomainOne := by
  rw [b2DegenerateDomainOne_def]; exact isOpen_ne.preimage (continuous_apply 3)
theorem b2DegenerateDomainOne_nonempty : b2DegenerateDomainOne.Nonempty :=
  ⟨![0, 0, 0, 1], by simp [b2DegenerateDomainOne_def]⟩

/-- Smooth coordinate transformation reducing the `α = 1` B2 metric to depend only on `y 3`. -/
def b2DegenerateChartOne (y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![Real.exp (2 * y 0), y 1 - (y 3) ^ 2 / 4, y 2, y 3 * Real.exp (y 0)]
@[simp] theorem b2DegenerateChartOne_apply (y : Fin 4 → ℝ) :
    b2DegenerateChartOne y =
      ![Real.exp (2 * y 0), y 1 - (y 3) ^ 2 / 4, y 2, y 3 * Real.exp (y 0)] := by
  rw [b2DegenerateChartOne]

theorem b2DegenerateChartOne_mem_b2Domain {y : Fin 4 → ℝ} (hy : y ∈ b2DegenerateDomainOne) :
    b2DegenerateChartOne y ∈ b2Domain := by
  rw [b2DegenerateDomainOne_def] at hy
  simp only [mem_b2Domain_iff, b2DegenerateChartOne_apply, Matrix.cons_val_zero, Matrix.cons_val]
  exact ⟨Real.exp_pos _, mul_ne_zero hy (Real.exp_pos _).ne'⟩

theorem contDiff_b2DegenerateChartOne : ContDiff ℝ ∞ b2DegenerateChartOne := by
  rw [show b2DegenerateChartOne = fun y : Fin 4 → ℝ ↦
      ![Real.exp (2 * y 0), y 1 - (y 3) ^ 2 / 4, y 2, y 3 * Real.exp (y 0)] from
    funext b2DegenerateChartOne_apply, contDiff_pi]
  intro i; fin_cases i
  · exact (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 0)).exp
  · exact (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 1).sub
      (((contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 3).pow 2).div_const 4)
  · exact contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 2
  · exact (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 3).mul
      (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 0).exp

private def b2ChartOneDerivCLM (y : Fin 4 → ℝ) : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  b2CLM4 (fun u ↦ ![2 * Real.exp (2 * y 0) * u 0, u 1 - (y 3 / 2) * u 3, u 2,
      y 3 * Real.exp (y 0) * u 0 + Real.exp (y 0) * u 3])
    (fun _ _ ↦ by funext i; fin_cases i <;> simp <;> ring)
    (fun _ _ ↦ by funext i; fin_cases i <;> simp <;> ring)

private theorem hasFDerivAt_b2DegenerateChartOne (y : Fin 4 → ℝ) :
    HasFDerivAt b2DegenerateChartOne (b2ChartOneDerivCLM y) y := by
  let p : Fin 4 → (Fin 4 → ℝ) →L[ℝ] ℝ :=
    fun i ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i
  have d0 : HasFDerivAt (fun z : Fin 4 → ℝ ↦ Real.exp (2 * z 0))
      ((2 * Real.exp (2 * y 0)) • p 0) y :=
    (((p 0).hasFDerivAt.const_mul 2).exp).congr_fderiv (by ext u; simp [p]; ring)
  have d1 : HasFDerivAt (fun z : Fin 4 → ℝ ↦ z 1 - (z 3) ^ 2 / 4)
      (p 1 - (y 3 / 2) • p 3) y := by
    have hd := ((hasDerivAt_pow 2 (y 3)).div_const 4).comp_hasFDerivAt y (p 3).hasFDerivAt
    refine ((p 1).hasFDerivAt.sub
      (hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl))).congr_fderiv ?_
    ext u; simp only [sub_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, p]; ring
  have d3 : HasFDerivAt (fun z : Fin 4 → ℝ ↦ z 3 * Real.exp (z 0))
      ((y 3 * Real.exp (y 0)) • p 0 + (Real.exp (y 0)) • p 3) y :=
    ((p 3).hasFDerivAt.mul (p 0).hasFDerivAt.exp).congr_fderiv (by ext u; simp [p]; ring)
  have hpi : HasFDerivAt b2DegenerateChartOne
      (ContinuousLinearMap.pi
        ![((2 * Real.exp (2 * y 0)) • p 0), p 1 - (y 3 / 2) • p 3, p 2,
          (y 3 * Real.exp (y 0)) • p 0 + (Real.exp (y 0)) • p 3]) y := by
    rw [show b2DegenerateChartOne = fun z : Fin 4 → ℝ ↦
        ![Real.exp (2 * z 0), z 1 - (z 3) ^ 2 / 4, z 2, z 3 * Real.exp (z 0)] from
      funext b2DegenerateChartOne_apply, hasFDerivAt_pi]
    intro i; fin_cases i <;> first | exact d0 | exact d1 | exact (p 2).hasFDerivAt | exact d3
  exact hpi.congr_fderiv (by ext u i; fin_cases i <;> simp [b2ChartOneDerivCLM, p])

/-- Nonvanishing Jacobian of `b2DegenerateChartOne` everywhere on `Fin 4 → ℝ`. -/
theorem fderiv_b2DegenerateChartOne_injective (y : Fin 4 → ℝ) :
    Function.Injective (fderiv ℝ b2DegenerateChartOne y) := by
  rw [(hasFDerivAt_b2DegenerateChartOne y).fderiv]
  intro u v huv
  have hsub : b2ChartOneDerivCLM y (u - v) = 0 := by rw [map_sub, huv, sub_self]
  have h0 := congrFun hsub 0; have h1 := congrFun hsub 1
  have h2 := congrFun hsub 2; have h3 := congrFun hsub 3
  simp only [b2ChartOneDerivCLM, b2CLM4_apply, Pi.sub_apply, Pi.zero_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
  have hu0 : u 0 - v 0 = 0 :=
    (mul_eq_zero.mp h0).resolve_left (mul_ne_zero two_ne_zero (Real.exp_pos _).ne')
  rw [hu0, mul_zero, zero_add] at h3
  have hu3 : u 3 - v 3 = 0 := (mul_eq_zero.mp h3).resolve_left (Real.exp_pos _).ne'
  rw [hu3, mul_zero, sub_zero] at h1
  funext i; fin_cases i <;> dsimp <;> linarith

/-- **One-variable degeneration for `α = 1`**: the pulled-back metric along `b2DegenerateChartOne`
depends solely on `y 3`. -/
theorem b2DegenerateChartOne_pullback_eq {y : Fin 4 → ℝ} (hy : y ∈ b2DegenerateDomainOne)
    (u v : Fin 4 → ℝ) :
    waveBilin (b2Profile 1) (b2DegenerateChartOne y)
        (fderiv ℝ b2DegenerateChartOne y u) (fderiv ℝ b2DegenerateChartOne y v) =
      u 0 * v 0 + (2 * (u 0 * v 1 + u 1 * v 0) + u 2 * v 2 + u 3 * v 3) / (y 3) ^ 2 := by
  rw [b2DegenerateDomainOne_def] at hy; have hy3 : y 3 ≠ 0 := hy
  rw [(hasFDerivAt_b2DegenerateChartOne y).fderiv, waveBilin_apply, b2Profile_apply, Real.rpow_one]
  simp only [b2DegenerateChartOne_apply, b2ChartOneDerivCLM, b2CLM4_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  have hexp1 : Real.exp (y 0) ≠ 0 := (Real.exp_pos _).ne'
  have hexp2 : Real.exp (2 * y 0) = Real.exp (y 0) ^ 2 := by rw [two_mul, Real.exp_add, sq]
  rw [hexp2]; field_simp [hexp1, hy3]; ring

theorem b2DegenerateChartOne_pullback_depends_only_on_y3 {y y' : Fin 4 → ℝ}
    (hy : y ∈ b2DegenerateDomainOne) (hy' : y' ∈ b2DegenerateDomainOne)
    (hy3 : y 3 = y' 3) (u v : Fin 4 → ℝ) :
    waveBilin (b2Profile 1) (b2DegenerateChartOne y)
        (fderiv ℝ b2DegenerateChartOne y u) (fderiv ℝ b2DegenerateChartOne y v) =
      waveBilin (b2Profile 1) (b2DegenerateChartOne y')
        (fderiv ℝ b2DegenerateChartOne y' u) (fderiv ℝ b2DegenerateChartOne y' v) := by
  rw [b2DegenerateChartOne_pullback_eq hy, b2DegenerateChartOne_pullback_eq hy', hy3]

/-- Open domain `{y : Fin 4 → ℝ | 0 < y 0 ∧ 0 < y 3}` for the one-variable chart at `α = 2`. -/
def b2DegenerateDomainTwo : Set (Fin 4 → ℝ) := {y : Fin 4 → ℝ | 0 < y 0 ∧ 0 < y 3}
private theorem b2DegenerateDomainTwo_def :
    b2DegenerateDomainTwo = {y : Fin 4 → ℝ | 0 < y 0 ∧ 0 < y 3} := by rw [b2DegenerateDomainTwo]
theorem isOpen_b2DegenerateDomainTwo : IsOpen b2DegenerateDomainTwo := by
  rw [b2DegenerateDomainTwo_def]
  exact (isOpen_lt continuous_const (continuous_apply 0)).inter
    (isOpen_lt continuous_const (continuous_apply 3))
theorem b2DegenerateDomainTwo_nonempty : b2DegenerateDomainTwo.Nonempty :=
  ⟨![1, 0, 0, 1], by simp [b2DegenerateDomainTwo_def]⟩

/-- Smooth coordinate transformation reducing the `α = 2` B2 metric to depend only on `y 3`. -/
def b2DegenerateChartTwo (y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![1 / y 0, -y 1 - (y 3) ^ 2 / (2 * y 0), y 2, y 3 / y 0]
@[simp] theorem b2DegenerateChartTwo_apply (y : Fin 4 → ℝ) :
    b2DegenerateChartTwo y = ![1 / y 0, -y 1 - (y 3) ^ 2 / (2 * y 0), y 2, y 3 / y 0] := by
  rw [b2DegenerateChartTwo]

theorem b2DegenerateChartTwo_mem_b2Domain {y : Fin 4 → ℝ} (hy : y ∈ b2DegenerateDomainTwo) :
    b2DegenerateChartTwo y ∈ b2Domain := by
  rw [b2DegenerateDomainTwo_def] at hy
  simp only [mem_b2Domain_iff, b2DegenerateChartTwo_apply, Matrix.cons_val_zero, Matrix.cons_val]
  exact ⟨one_div_pos.mpr hy.1, div_ne_zero hy.2.ne' hy.1.ne'⟩

theorem contDiffOn_b2DegenerateChartTwo :
    ContDiffOn ℝ ∞ b2DegenerateChartTwo b2DegenerateDomainTwo := by
  intro y hy; rw [b2DegenerateDomainTwo_def] at hy; have hy0 : y 0 ≠ 0 := hy.1.ne'
  let hp (i : Fin 4) : ContDiffAt ℝ ∞ (fun z : Fin 4 → ℝ ↦ z i) y :=
    (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) i).contDiffAt
  refine ContDiffAt.contDiffWithinAt ?_
  rw [show b2DegenerateChartTwo = fun z : Fin 4 → ℝ ↦
      ![1 / z 0, -z 1 - (z 3) ^ 2 / (2 * z 0), z 2, z 3 / z 0] from
    funext b2DegenerateChartTwo_apply, contDiffAt_pi]
  intro i; fin_cases i
  · exact contDiffAt_const.div (hp 0) hy0
  · exact (hp 1).neg.sub (((hp 3).pow 2).div (contDiffAt_const.mul (hp 0))
      (mul_ne_zero two_ne_zero hy0))
  · exact hp 2
  · exact (hp 3).div (hp 0) hy0

private def b2ChartTwoDerivCLM (y : Fin 4 → ℝ) : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  b2CLM4 (fun u ↦ ![-u 0 / (y 0) ^ 2,
      -u 1 - (y 3 / y 0) * u 3 + ((y 3) ^ 2 / (2 * (y 0) ^ 2)) * u 0,
      u 2, u 3 / y 0 - (y 3 / (y 0) ^ 2) * u 0])
    (fun _ _ ↦ by funext i; fin_cases i <;> simp <;> ring)
    (fun _ _ ↦ by funext i; fin_cases i <;> simp <;> ring)

private theorem hasFDerivAt_b2DegenerateChartTwo {y : Fin 4 → ℝ} (hy0 : y 0 ≠ 0) :
    HasFDerivAt b2DegenerateChartTwo (b2ChartTwoDerivCLM y) y := by
  let p : Fin 4 → (Fin 4 → ℝ) →L[ℝ] ℝ :=
    fun i ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i
  have hinv : HasFDerivAt (fun z : Fin 4 → ℝ ↦ (z 0)⁻¹) (-((y 0) ^ 2)⁻¹ • p 0) y :=
    (hasDerivAt_inv hy0).comp_hasFDerivAt y (p 0).hasFDerivAt
  have d0 : HasFDerivAt (fun z : Fin 4 → ℝ ↦ 1 / z 0) (-((y 0) ^ 2)⁻¹ • p 0) y :=
    hinv.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ one_div (z 0))
  have d1 : HasFDerivAt (fun z : Fin 4 → ℝ ↦ -z 1 - (z 3) ^ 2 / (2 * z 0))
      (-p 1 - (y 3 / y 0) • p 3 + ((y 3) ^ 2 / (2 * (y 0) ^ 2)) • p 0) y := by
    have hsq : HasFDerivAt (fun z : Fin 4 → ℝ ↦ (z 3) ^ 2) ((2 * y 3) • p 3) y :=
      ((p 3).hasFDerivAt.pow 2).congr_fderiv
        (by ext u; simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, p]; ring)
    have hinv2 : HasFDerivAt (fun z : Fin 4 → ℝ ↦ (2 * z 0)⁻¹)
        ((-((2 * y 0) ^ 2)⁻¹ * 2) • p 0) y :=
      ((hasDerivAt_inv (mul_ne_zero two_ne_zero hy0)).comp_hasFDerivAt y
        ((p 0).hasFDerivAt.const_mul 2)).congr_fderiv (by ext u; simp [p]; ring)
    have hmul := (hsq.mul hinv2).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ (div_eq_mul_inv (z 3 ^ 2) (2 * z 0)).symm)
    refine ((p 1).hasFDerivAt.neg.sub hmul).congr_fderiv ?_
    ext u; simp only [add_apply, sub_apply, neg_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, p]; field_simp [hy0]; ring
  have d3 : HasFDerivAt (fun z : Fin 4 → ℝ ↦ z 3 / z 0)
      ((y 0)⁻¹ • p 3 - (y 3 / (y 0) ^ 2) • p 0) y := by
    have hmul := ((p 3).hasFDerivAt.mul hinv).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ (div_eq_mul_inv (z 3) (z 0)).symm)
    refine hmul.congr_fderiv ?_
    ext u; simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, p]; field_simp [hy0]; ring
  have hpi : HasFDerivAt b2DegenerateChartTwo
      (ContinuousLinearMap.pi
        ![(-((y 0) ^ 2)⁻¹ • p 0),
          -p 1 - (y 3 / y 0) • p 3 + ((y 3) ^ 2 / (2 * (y 0) ^ 2)) • p 0,
          p 2, (y 0)⁻¹ • p 3 - (y 3 / (y 0) ^ 2) • p 0]) y := by
    rw [show b2DegenerateChartTwo = fun z : Fin 4 → ℝ ↦
        ![1 / z 0, -z 1 - (z 3) ^ 2 / (2 * z 0), z 2, z 3 / z 0] from
      funext b2DegenerateChartTwo_apply, hasFDerivAt_pi]
    intro i; fin_cases i <;> first | exact d0 | exact d1 | exact (p 2).hasFDerivAt | exact d3
  exact hpi.congr_fderiv (by ext u i; fin_cases i <;> simp [b2ChartTwoDerivCLM, p, div_eq_inv_mul])

/-- Nonvanishing Jacobian of `b2DegenerateChartTwo` everywhere on `b2DegenerateDomainTwo`. -/
theorem fderiv_b2DegenerateChartTwo_injective {y : Fin 4 → ℝ} (hy : y ∈ b2DegenerateDomainTwo) :
    Function.Injective (fderiv ℝ b2DegenerateChartTwo y) := by
  rw [b2DegenerateDomainTwo_def] at hy; have hy0 : y 0 ≠ 0 := hy.1.ne'
  rw [(hasFDerivAt_b2DegenerateChartTwo hy0).fderiv]
  intro u v huv
  have hsub : b2ChartTwoDerivCLM y (u - v) = 0 := by rw [map_sub, huv, sub_self]
  have h0 := congrFun hsub 0; have h1 := congrFun hsub 1
  have h2 := congrFun hsub 2; have h3 := congrFun hsub 3
  simp only [b2ChartTwoDerivCLM, b2CLM4_apply, Pi.sub_apply, Pi.zero_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
  have hu0 : u 0 - v 0 = 0 := by
    have hdiv := (div_eq_zero_iff.mp h0).resolve_right (pow_ne_zero 2 hy0); linarith
  rw [hu0, mul_zero, sub_zero] at h3
  have hu3 : u 3 - v 3 = 0 := (div_eq_zero_iff.mp h3).resolve_right hy0
  rw [hu0, hu3, mul_zero, mul_zero, sub_zero, add_zero] at h1
  funext i; fin_cases i <;> dsimp <;> linarith

/-- **One-variable degeneration for `α = 2`**: the pulled-back metric along `b2DegenerateChartTwo`
depends solely on `y 3` (reproducing the constant-profile `AdS₄` metric form). -/
theorem b2DegenerateChartTwo_pullback_eq {y : Fin 4 → ℝ} (hy : y ∈ b2DegenerateDomainTwo)
    (u v : Fin 4 → ℝ) :
    waveBilin (b2Profile 2) (b2DegenerateChartTwo y)
        (fderiv ℝ b2DegenerateChartTwo y u) (fderiv ℝ b2DegenerateChartTwo y v) =
      (u 0 * v 1 + u 1 * v 0 + u 2 * v 2 + u 3 * v 3) / (y 3) ^ 2 := by
  rw [b2DegenerateDomainTwo_def] at hy
  have hy0 : y 0 ≠ 0 := hy.1.ne'; have hy3 : y 3 ≠ 0 := hy.2.ne'
  rw [(hasFDerivAt_b2DegenerateChartTwo hy0).fderiv, waveBilin_apply, b2Profile_apply,
    Real.rpow_two]
  simp only [b2DegenerateChartTwo_apply, b2ChartTwoDerivCLM, b2CLM4_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hy0, hy3]; ring

theorem b2DegenerateChartTwo_pullback_depends_only_on_y3 {y y' : Fin 4 → ℝ}
    (hy : y ∈ b2DegenerateDomainTwo) (hy' : y' ∈ b2DegenerateDomainTwo)
    (hy3 : y 3 = y' 3) (u v : Fin 4 → ℝ) :
    waveBilin (b2Profile 2) (b2DegenerateChartTwo y)
        (fderiv ℝ b2DegenerateChartTwo y u) (fderiv ℝ b2DegenerateChartTwo y v) =
      waveBilin (b2Profile 2) (b2DegenerateChartTwo y')
        (fderiv ℝ b2DegenerateChartTwo y' u) (fderiv ℝ b2DegenerateChartTwo y' v) := by
  rw [b2DegenerateChartTwo_pullback_eq hy, b2DegenerateChartTwo_pullback_eq hy', hy3]

/-- **One-variable coordinate degeneration**: whenever `α ∈ {0, 1, 2}`, model B2 admits an
explicit smooth coordinate transformation `Φ` on a nonempty open domain `V` landing in `b2Domain`
with injective Jacobian whose pulled-back metric depends solely on `y 3`. -/
theorem exists_oneVarCoordTransform_b2 {α : ℝ} (hdeg : α = 0 ∨ α = 1 ∨ α = 2) :
    ∃ (V : Opens (Fin 4 → ℝ)) (Φ : (Fin 4 → ℝ) → (Fin 4 → ℝ))
      (G : ℝ → (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ),
      (V : Set (Fin 4 → ℝ)).Nonempty ∧ ContDiffOn ℝ ∞ Φ V ∧
      (∀ y ∈ V, Φ y ∈ b2Domain) ∧ (∀ y ∈ V, Function.Injective (fderiv ℝ Φ y)) ∧
      (∀ y ∈ V, ∀ u v : Fin 4 → ℝ,
        waveBilin (b2Profile α) (Φ y) (fderiv ℝ Φ y u) (fderiv ℝ Φ y v) = G (y 3) u v) := by
  rcases hdeg with rfl | rfl | rfl
  · refine ⟨b2Domain, id, fun z ↦ waveBilin (b2Profile 0) ![0, 0, 0, z],
      b2Domain_nonempty, contDiff_id.contDiffOn, fun _ hy ↦ hy, fun y _ u v huv ↦ ?_,
      fun y _ u v ↦ ?_⟩
    · rw [(hasFDerivAt_id y).fderiv] at huv; simpa using huv
    · rw [(hasFDerivAt_id y).fderiv]; simp
  · let p : Fin 4 → (Fin 4 → ℝ) →L[ℝ] ℝ :=
      fun i ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i
    let G₁ : ℝ → (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ := fun z ↦
      (p 0).smulRight (p 0) +
        (z ^ 2)⁻¹ • ((2 : ℝ) • ((p 0).smulRight (p 1) + (p 1).smulRight (p 0)) +
          (p 2).smulRight (p 2) + (p 3).smulRight (p 3))
    refine ⟨⟨b2DegenerateDomainOne, isOpen_b2DegenerateDomainOne⟩, b2DegenerateChartOne, G₁,
      b2DegenerateDomainOne_nonempty, contDiff_b2DegenerateChartOne.contDiffOn,
      fun _ hy ↦ b2DegenerateChartOne_mem_b2Domain hy,
      fun y _ ↦ fderiv_b2DegenerateChartOne_injective y, fun y hy u v ↦ ?_⟩
    rw [b2DegenerateChartOne_pullback_eq hy]
    simp only [G₁, p, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      div_eq_mul_inv]
    ring
  · refine ⟨⟨b2DegenerateDomainTwo, isOpen_b2DegenerateDomainTwo⟩, b2DegenerateChartTwo,
      fun z ↦ waveBilin (fun _ ↦ 1) ![0, 0, 0, z], b2DegenerateDomainTwo_nonempty,
      contDiffOn_b2DegenerateChartTwo, fun _ hy ↦ b2DegenerateChartTwo_mem_b2Domain hy,
      fun _ hy ↦ fderiv_b2DegenerateChartTwo_injective hy, fun y hy u v ↦ ?_⟩
    rw [b2DegenerateChartTwo_pullback_eq hy, waveBilin_apply]; simp

end Papers.arxiv_2012_08470

end
