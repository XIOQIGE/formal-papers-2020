module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Miguel de Oliveira Vilaca, Bryan
   Gomez-Vargas, Sarvesh Kumar, Ricardo Ruiz-Baier, Nitesh Verma, "Stability analysis for a new
   model of multispecies convection-diffusion-reaction in poroelastic tissue", arXiv:2001.00370,
   https://arxiv.org/abs/2001.00370, DOI: https://doi.org/10.1016/j.apm.2020.04.014. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.BiotPoroelasticity
public import PaperLib.Analysis.Elasticity.Poromechanics
public import PaperLib.Analysis.PDE.Biharmonic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Three-Field Poroelasticity Coupled with Two-Species Schnakenberg Reactions

Formalizes Section 1 of De Oliveira Vilaca, Gomez-Vargas, Kumar, Ruiz-Baier, and Verma
(`arXiv:2001.00370`): the three-field linear Biot poroelasticity equations with inertia, total
pressure `ψ = α p^f - λ div u^s`, active stress `-τ r k ⊗ k`, modified Schnakenberg
convection-diffusion-reaction kinetics, homogeneous steady-state verification, the `2 × 2`
chemical Jacobian, and boundary-condition predicates.

## Main declarations

* `totalPressure`, `cauchyStress`, `cauchyStress_eq_biotStressField`,
  `activeStressMatrix`, `totalCauchyStress`.
* `massStorageRate`, `massStorageRate_eq`.
* `schnakenbergF`, `schnakenbergG`, `steadyStateW1`, `steadyStateW2`,
  `schnakenbergF_steadyState`, `schnakenbergG_steadyState`,
  `homogeneous_steadyState_equilibrium`.
* `chemicalJacobian`, `trace_chemicalJacobian`, `det_chemicalJacobian`.
* `RobinPoroelasticBC`, `MixedPoroelasticBC`.
* Baseline Section 2 / Tests 1–4 constants (`baselineD1`, `baselineD2`, `baselineBeta1`,
  `baselineBeta2`, `baselineBeta3`, `baselineE`, `baselineNu`, `baselineRho`, `baselineC0`,
  `baselineKappa`, `baselineAlpha`, `baselineEta`, `baselineGamma`) and `baseline_parameters_pos`.

## Source correspondence

- `z-for-arxiv.tex`, Section 1 (`eq:defphi`, `eq1:mass`,
  `eq1:sigma`, `eq1:momentum`, `eq:ADR1`, `eq:ADR2`, `eq:total-stress`, `eq:active-stress`,
  `eq:Robin`, `bc:Gamma`, `bc:Sigma`) and Section 2 (`sec:stability`, steady state and baseline
  constants).

## Formalization Notes

None for Section 1 definitions (Section 2 and Section 3 discrepancies are tracked in
`Dispersion.lean`, `HomogeneousStability.lean`, `UncoupledStability.lean`, `DegenerateCases.lean`,
`DiscreteMatrix.lean`, `DiscreteWitness.lean`, and `README.md#formalization-notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2001_00370

open Elasticity Matrix PaperLib.Analysis.PDE
open scoped InnerProductSpace Matrix

/-! ### 1. Total Pressure, Biot Cauchy Stress, and Mass Storage -/

section PoroelasticConstitutive

/-- Total pressure `ψ = α * p(x) - λ * div u(x)` from equation `(1.1)` (`eq:defphi`). -/
def totalPressure {d : ℕ} (α lam : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  α * p x - lam * spatialDiv u x

/-- Definitional unfolding of `totalPressure`. -/
theorem totalPressure_def {d : ℕ} (α lam : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    totalPressure α lam u p x = α * p x - lam * spatialDiv u x := by rfl

/-- Three-field Cauchy stress `σ = 2 μ ε(u) - ψ I` from equation `(1.3)` (`eq1:sigma`). -/
def cauchyStress {d : ℕ} (μ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  (2 * μ) • symmGrad u x - (ψ x) • (1 : Matrix (Fin d) (Fin d) ℝ)

/-- Definitional unfolding of `cauchyStress`. -/
theorem cauchyStress_def {d : ℕ} (μ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    cauchyStress μ u ψ x = (2 * μ) • symmGrad u x - (ψ x) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rfl

/-- Entrywise evaluation of `cauchyStress`. -/
@[simp, grind =]
theorem cauchyStress_apply {d : ℕ} (μ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    cauchyStress μ u ψ x i j =
      (2 * μ) * symmGrad u x i j - ψ x * (1 : Matrix (Fin d) (Fin d) ℝ) i j := by rfl

/-- Eliminating `ψ = α p - λ div u` identifies the three-field Cauchy stress `(1.3)` with the
canonical two-field Biot effective total stress `Elasticity.biotStressField`. -/
theorem cauchyStress_eq_biotStressField {d : ℕ} (μ lam α : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    cauchyStress μ u (totalPressure α lam u p) x = biotStressField lam μ α u p x := by
  ext i j
  rw [cauchyStress_apply, totalPressure_def, biotStressField_apply, hookeStressField_apply]
  ring

/-- The three-field Cauchy stress tensor is symmetric. -/
theorem isSymm_cauchyStress {d : ℕ} (μ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (cauchyStress μ u ψ x).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, cauchyStress_apply]
  have hε := (isSymm_symmGrad u x).apply i j
  have h1 : (1 : Matrix (Fin d) (Fin d) ℝ) j i = (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
    simp [Matrix.one_apply, eq_comm]
  rw [hε, h1]

/-- Active stress tensor `σ_act = -τ * r * (k ⊗ k)` from equation `(1.8)` (`eq:active-stress`). -/
def activeStressMatrix {d : ℕ} (τ r : ℝ) (k : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  -(τ * r) • Matrix.vecMulVec k k

/-- Definitional unfolding of `activeStressMatrix`. -/
theorem activeStressMatrix_def {d : ℕ} (τ r : ℝ) (k : Fin d → ℝ) :
    activeStressMatrix τ r k = -(τ * r) • Matrix.vecMulVec k k := by rfl

/-- Entrywise evaluation of `activeStressMatrix`. -/
@[simp, grind =]
theorem activeStressMatrix_apply {d : ℕ} (τ r : ℝ) (k : Fin d → ℝ) (i j : Fin d) :
    activeStressMatrix τ r k i j = -(τ * r) * (k i * k j) := by rfl

/-- Symmetry of the rank-one active stress tensor `-τ r k ⊗ k`. -/
theorem isSymm_activeStressMatrix {d : ℕ} (τ r : ℝ) (k : Fin d → ℝ) :
    (activeStressMatrix τ r k).IsSymm := by
  ext i j
  simp [mul_comm]

/-- Total Cauchy stress `σ_total = σ + σ_act` from equation `(1.7)` (`eq:total-stress`). -/
def totalCauchyStress {d : ℕ} (μ τ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (r : EuclideanSpace ℝ (Fin d) → ℝ)
    (k : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  cauchyStress μ u ψ x + activeStressMatrix τ (r x) (k x)

/-- Definitional unfolding of `totalCauchyStress`. -/
theorem totalCauchyStress_def {d : ℕ} (μ τ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (r : EuclideanSpace ℝ (Fin d) → ℝ)
    (k : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    totalCauchyStress μ τ u ψ r k x = cauchyStress μ u ψ x + activeStressMatrix τ (r x) (k x) :=
  by rfl

/-- Symmetry of `totalCauchyStress`. -/
theorem isSymm_totalCauchyStress {d : ℕ} (μ τ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (r : EuclideanSpace ℝ (Fin d) → ℝ)
    (k : EuclideanSpace ℝ (Fin d) → Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (totalCauchyStress μ τ u ψ r k x).IsSymm :=
  (isSymm_cauchyStress μ u ψ x).add (isSymm_activeStressMatrix τ (r x) (k x))

/-- Time-rate pore fluid storage term `(c₀ + α² / λ) ∂_t p - (α / λ) ∂_t ψ` from `(1.2)`. -/
def massStorageRate (c₀ α lam dtP dtPsi : ℝ) : ℝ :=
  (c₀ + α ^ 2 / lam) * dtP - (α / lam) * dtPsi

/-- Definitional unfolding of `massStorageRate`. -/
theorem massStorageRate_def (c₀ α lam dtP dtPsi : ℝ) :
    massStorageRate c₀ α lam dtP dtPsi = (c₀ + α ^ 2 / lam) * dtP - (α / lam) * dtPsi := by
  rfl

/-- When `∂_t ψ = α ∂_t p - λ ∂_t div u` and `λ ≠ 0`, `massStorageRate` simplifies to
`c₀ ∂_t p + α ∂_t div u`. -/
theorem massStorageRate_eq {c₀ α lam dtP dtDivU : ℝ} (hlam : lam ≠ 0) :
    massStorageRate c₀ α lam dtP (α * dtP - lam * dtDivU) = c₀ * dtP + α * dtDivU := by
  rw [massStorageRate_def]
  field_simp
  ring

end PoroelasticConstitutive

/-! ### 2. Modified Schnakenberg Kinetics, Steady State, and Chemical Jacobian -/

section SchnakenbergKinetics

/-- Modified Schnakenberg source term `f(w₁, w₂, div u_t)` for activator `w₁` (Section 1.3):
`β₁ (β₂ - w₁ + w₁² w₂) + γ w₁ div(u_t)`. -/
def schnakenbergF (β₁ β₂ γ w₁ w₂ dtDivU : ℝ) : ℝ :=
  β₁ * (β₂ - w₁ + w₁ ^ 2 * w₂) + γ * w₁ * dtDivU

/-- Definitional unfolding of `schnakenbergF`. -/
theorem schnakenbergF_def (β₁ β₂ γ w₁ w₂ dtDivU : ℝ) :
    schnakenbergF β₁ β₂ γ w₁ w₂ dtDivU = β₁ * (β₂ - w₁ + w₁ ^ 2 * w₂) + γ * w₁ * dtDivU := by
  rfl

/-- Modified Schnakenberg source term `g(w₁, w₂, div u_t)` for inhibitor `w₂` (Section 1.3):
`β₁ (β₃ - w₁² w₂) + γ w₂ div(u_t)`. -/
def schnakenbergG (β₁ β₃ γ w₁ w₂ dtDivU : ℝ) : ℝ :=
  β₁ * (β₃ - w₁ ^ 2 * w₂) + γ * w₂ * dtDivU

/-- Definitional unfolding of `schnakenbergG`. -/
theorem schnakenbergG_def (β₁ β₃ γ w₁ w₂ dtDivU : ℝ) :
    schnakenbergG β₁ β₃ γ w₁ w₂ dtDivU = β₁ * (β₃ - w₁ ^ 2 * w₂) + γ * w₂ * dtDivU := by
  rfl

/-- Homogeneous steady-state activator concentration `w₁₀ = β₂ + β₃` (Section 2). -/
def steadyStateW1 (β₂ β₃ : ℝ) : ℝ := β₂ + β₃

/-- Definitional unfolding of `steadyStateW1`. -/
theorem steadyStateW1_def (β₂ β₃ : ℝ) : steadyStateW1 β₂ β₃ = β₂ + β₃ := by rfl

/-- Homogeneous steady-state inhibitor concentration `w₂₀ = β₃ / (β₂ + β₃)²` (Section 2). -/
def steadyStateW2 (β₂ β₃ : ℝ) : ℝ := β₃ / (β₂ + β₃) ^ 2

/-- Definitional unfolding of `steadyStateW2`. -/
theorem steadyStateW2_def (β₂ β₃ : ℝ) : steadyStateW2 β₂ β₃ = β₃ / (β₂ + β₃) ^ 2 := by rfl

/-- The steady state `(w₁₀, w₂₀)` annihilates `schnakenbergF` at rest (`div u_t = 0`) whenever
`β₂ + β₃ ≠ 0`. -/
theorem schnakenbergF_steadyState (β₁ γ : ℝ) {β₂ β₃ : ℝ} (hs : β₂ + β₃ ≠ 0) :
    schnakenbergF β₁ β₂ γ (steadyStateW1 β₂ β₃) (steadyStateW2 β₂ β₃) 0 = 0 := by
  rw [schnakenbergF_def, steadyStateW1_def, steadyStateW2_def]
  field_simp
  ring

/-- The steady state `(w₁₀, w₂₀)` annihilates `schnakenbergG` at rest (`div u_t = 0`) whenever
`β₂ + β₃ ≠ 0`. -/
theorem schnakenbergG_steadyState (β₁ γ : ℝ) {β₂ β₃ : ℝ} (hs : β₂ + β₃ ≠ 0) :
    schnakenbergG β₁ β₃ γ (steadyStateW1 β₂ β₃) (steadyStateW2 β₂ β₃) 0 = 0 := by
  rw [schnakenbergG_def, steadyStateW1_def, steadyStateW2_def]
  field_simp
  ring

/-- Every spatially constant displacement `u = 0`, constant pressure `p = p₀`, constant total
pressure `ψ = α p₀`, constant direction `k`, and steady concentrations `(w₁₀, w₂₀)` yield zero
total stress divergence `tensorDiv`, zero Darcy velocity, and vanishing reaction rates. -/
theorem homogeneous_steadyState_equilibrium {d : ℕ} (μ lam α τ β₁ β₂ β₃ γ p₀ r₀ : ℝ)
    (k : Fin d → ℝ) (hs : β₂ + β₃ ≠ 0) :
    (∀ x, totalPressure α lam (fun _ : EuclideanSpace ℝ (Fin d) ↦ 0) (fun _ ↦ p₀) x = α * p₀) ∧
    (∀ x, tensorDiv (totalCauchyStress μ τ (fun _ ↦ 0) (fun _ ↦ α * p₀)
      (fun _ ↦ r₀) (fun _ ↦ k)) x = 0) ∧
    (∀ κ η x, darcyVelocity κ η (fun _ : EuclideanSpace ℝ (Fin d) ↦ p₀) x = 0) ∧
    schnakenbergF β₁ β₂ γ (steadyStateW1 β₂ β₃) (steadyStateW2 β₂ β₃) 0 = 0 ∧
    schnakenbergG β₁ β₃ γ (steadyStateW1 β₂ β₃) (steadyStateW2 β₂ β₃) 0 = 0 := by
  have hpartial_zero : ∀ (c : ℝ) (i : Fin d) (x : EuclideanSpace ℝ (Fin d)),
      partialDeriv i (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) x = 0 := by
    intro c i x
    rw [partialDeriv_def]
    simp [fderiv_const_apply]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun κ η x ↦ ?_,
    schnakenbergF_steadyState β₁ γ hs, schnakenbergG_steadyState β₁ γ hs⟩
  · have hdiv : spatialDiv (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : EuclideanSpace ℝ (Fin d))) x =
        0 := by
      rw [spatialDiv_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simpa only [PiLp.zero_apply] using hpartial_zero 0 i x
    rw [totalPressure_def, hdiv, mul_zero, sub_zero]
  · ext i
    rw [tensorDiv_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hconst : (fun y : EuclideanSpace ℝ (Fin d) ↦
        totalCauchyStress μ τ (fun _ ↦ 0) (fun _ ↦ α * p₀) (fun _ ↦ r₀) (fun _ ↦ k) y i j) =
        fun _ ↦ (-(α * p₀) * (1 : Matrix (Fin d) (Fin d) ℝ) i j -
          τ * r₀ * (k i * k j)) := by
      funext y
      have hsymm : symmGrad (fun _ : EuclideanSpace ℝ (Fin d) ↦
          (0 : EuclideanSpace ℝ (Fin d))) y i j = 0 := by
        rw [symmGrad_apply]
        simp only [PiLp.zero_apply]
        rw [hpartial_zero 0 j y, hpartial_zero 0 i y]
        ring
      rw [totalCauchyStress_def, Matrix.add_apply, cauchyStress_apply, activeStressMatrix_apply,
        hsymm]
      ring
    rw [hconst]
    simp [fderiv_const_apply]
  · rw [darcyVelocity_def]
    have hgrad : spatialGrad (fun _ : EuclideanSpace ℝ (Fin d) ↦ p₀) x = 0 := by
      ext i
      rw [spatialGrad_apply, hpartial_zero p₀ i x]
      rfl
    rw [hgrad, smul_zero]

/-- The `2 × 2` Jacobian matrix `∂(f, g)/∂(w₁, w₂)` evaluated at the homogeneous steady state
`(w₁₀, w₂₀)` with `div(u_t) = 0`. -/
def chemicalJacobian (β₁ β₂ β₃ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => β₁ * (β₃ - β₂) / (β₂ + β₃)
    | 0, 1 => β₁ * (β₂ + β₃) ^ 2
    | 1, 0 => -(2 * β₁ * β₃) / (β₂ + β₃)
    | 1, 1 => -β₁ * (β₂ + β₃) ^ 2

/-- Definitional unfolding of `chemicalJacobian`. -/
theorem chemicalJacobian_def (β₁ β₂ β₃ : ℝ) :
    chemicalJacobian β₁ β₂ β₃ =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => β₁ * (β₃ - β₂) / (β₂ + β₃)
        | 0, 1 => β₁ * (β₂ + β₃) ^ 2
        | 1, 0 => -(2 * β₁ * β₃) / (β₂ + β₃)
        | 1, 1 => -β₁ * (β₂ + β₃) ^ 2 := by rfl

/-- Trace of the steady-state chemical Jacobian:
`tr(J) = β₁ (β₃ - β₂ - (β₂ + β₃)³) / (β₂ + β₃)`. -/
theorem trace_chemicalJacobian (β₁ : ℝ) {β₂ β₃ : ℝ} (hs : β₂ + β₃ ≠ 0) :
    (chemicalJacobian β₁ β₂ β₃).trace =
      β₁ * (β₃ - β₂ - (β₂ + β₃) ^ 3) / (β₂ + β₃) := by
  rw [chemicalJacobian_def, Matrix.trace_fin_two]
  simp only [Matrix.of_apply]
  field_simp
  ring

/-- Determinant of the steady-state chemical Jacobian: `det(J) = β₁² (β₂ + β₃)²`. -/
theorem det_chemicalJacobian (β₁ : ℝ) {β₂ β₃ : ℝ} (hs : β₂ + β₃ ≠ 0) :
    (chemicalJacobian β₁ β₂ β₃).det = β₁ ^ 2 * (β₂ + β₃) ^ 2 := by
  rw [chemicalJacobian_def, Matrix.det_fin_two]
  simp only [Matrix.of_apply]
  field_simp
  ring

end SchnakenbergKinetics

/-! ### 3. Boundary Condition Predicates and Baseline Parameters -/

section BoundaryConditionsAndBaseline

/-- Robin solid-traction and zero fluid-flux boundary predicate `(1.9)` (`eq:Robin`) on `∂Ω`:
`[2 μ ε(u) - ψ I + σ_act] n + ζ u = 0` and `(κ / η) ∇p · n = 0`. -/
def RobinPoroelasticBC {d : ℕ} (μ κ η ζ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (σAct : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (bd : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ x ∈ bd,
    (cauchyStress μ u ψ x + σAct x).toEuclideanLin (n x) + ζ • u x = 0 ∧
      ⟪hydraulicMobility κ η • spatialGrad p x, n x⟫_ℝ = 0

/-- Definitional unfolding of `RobinPoroelasticBC`. -/
theorem robinPoroelasticBC_def {d : ℕ} (μ κ η ζ : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (σAct : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (bd : Set (EuclideanSpace ℝ (Fin d))) :
    RobinPoroelasticBC μ κ η ζ u ψ p σAct n bd =
      ∀ x ∈ bd,
        (cauchyStress μ u ψ x + σAct x).toEuclideanLin (n x) + ζ • u x = 0 ∧
          ⟪hydraulicMobility κ η • spatialGrad p x, n x⟫_ℝ = 0 := by rfl

/-- Mixed Dirichlet/Neumann boundary predicate `(1.10)`–`(1.11)` (`bc:Gamma`, `bc:Sigma`) on
clamped part `bdGamma` and traction-free part `bdSigma`. -/
def MixedPoroelasticBC {d : ℕ} (μ κ η : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (σAct : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (bdGamma bdSigma : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ x ∈ bdGamma, u x = 0 ∧ ⟪hydraulicMobility κ η • spatialGrad p x, n x⟫_ℝ = 0) ∧
    (∀ x ∈ bdSigma, (cauchyStress μ u ψ x + σAct x).toEuclideanLin (n x) = 0 ∧ p x = 0)

/-- Definitional unfolding of `MixedPoroelasticBC`. -/
theorem mixedPoroelasticBC_def {d : ℕ} (μ κ η : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (σAct : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (n : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (bdGamma bdSigma : Set (EuclideanSpace ℝ (Fin d))) :
    MixedPoroelasticBC μ κ η u ψ p σAct n bdGamma bdSigma =
      ((∀ x ∈ bdGamma, u x = 0 ∧ ⟪hydraulicMobility κ η • spatialGrad p x, n x⟫_ℝ = 0) ∧
        (∀ x ∈ bdSigma, (cauchyStress μ u ψ x + σAct x).toEuclideanLin (n x) = 0 ∧ p x = 0)) := by
  rfl

/-- Baseline activator diffusivity `D₁ = 0.05` from Section 2 / Test 2. -/
def baselineD1 : ℝ := 1 / 20

/-- Baseline inhibitor diffusivity `D₂ = 1.0` from Section 2 / Test 2. -/
def baselineD2 : ℝ := 1

/-- Baseline Schnakenberg rate constant `β₁ = 170` from Section 2 / Test 2. -/
def baselineBeta1 : ℝ := 170

/-- Baseline Schnakenberg activator basal rate `β₂ = 0.1305` from Section 2 / Test 2. -/
def baselineBeta2 : ℝ := 1305 / 10000

/-- Baseline Schnakenberg inhibitor basal rate `β₃ = 0.7695` from Section 2 / Test 2. -/
def baselineBeta3 : ℝ := 7695 / 10000

/-- Baseline Young modulus `E = 3 × 10⁴` from Section 2 / Test 2. -/
def baselineE : ℝ := 30000

/-- Baseline Poisson ratio `ν = 0.495` from Section 2 / Test 2. -/
def baselineNu : ℝ := 495 / 1000

/-- Baseline solid-fluid density `ρ = 1` from Section 2 / Test 2. -/
def baselineRho : ℝ := 1

/-- Baseline constrained specific storage `c₀ = 10⁻³` from Section 2 / Test 2. -/
def baselineC0 : ℝ := 1 / 1000

/-- Baseline permeability `κ = 10⁻⁴` from Section 2 / Test 2. -/
def baselineKappa : ℝ := 1 / 10000

/-- Baseline Biot–Willis coupling `α = 0.1` from Section 2 / Test 2. -/
def baselineAlpha : ℝ := 1 / 10

/-- Baseline fluid viscosity `η = 1` from Section 2 / Test 2. -/
def baselineEta : ℝ := 1

/-- Baseline volume-change reaction feedback `γ = 10⁻⁴` from Section 2 / Test 2. -/
def baselineGamma : ℝ := 1 / 10000

/-- Definitional unfolding of `baselineD1`. -/
theorem baselineD1_def : baselineD1 = 1 / 20 := by rfl

/-- Definitional unfolding of `baselineD2`. -/
theorem baselineD2_def : baselineD2 = 1 := by rfl

/-- Definitional unfolding of `baselineBeta1`. -/
theorem baselineBeta1_def : baselineBeta1 = 170 := by rfl

/-- Definitional unfolding of `baselineBeta2`. -/
theorem baselineBeta2_def : baselineBeta2 = 1305 / 10000 := by rfl

/-- Definitional unfolding of `baselineBeta3`. -/
theorem baselineBeta3_def : baselineBeta3 = 7695 / 10000 := by rfl

/-- Definitional unfolding of `baselineE`. -/
theorem baselineE_def : baselineE = 30000 := by rfl

/-- Definitional unfolding of `baselineNu`. -/
theorem baselineNu_def : baselineNu = 495 / 1000 := by rfl

/-- Definitional unfolding of `baselineRho`. -/
theorem baselineRho_def : baselineRho = 1 := by rfl

/-- Definitional unfolding of `baselineC0`. -/
theorem baselineC0_def : baselineC0 = 1 / 1000 := by rfl

/-- Definitional unfolding of `baselineKappa`. -/
theorem baselineKappa_def : baselineKappa = 1 / 10000 := by rfl

/-- Definitional unfolding of `baselineAlpha`. -/
theorem baselineAlpha_def : baselineAlpha = 1 / 10 := by rfl

/-- Definitional unfolding of `baselineEta`. -/
theorem baselineEta_def : baselineEta = 1 := by rfl

/-- Definitional unfolding of `baselineGamma`. -/
theorem baselineGamma_def : baselineGamma = 1 / 10000 := by rfl

/-- All baseline physical parameters are strictly positive, with positive Lamé shear and dilation
moduli `Elasticity.shearModulus baselineE baselineNu` and
`Elasticity.lameFirstParam baselineE baselineNu`. -/
theorem baseline_parameters_pos :
    0 < baselineD1 ∧ 0 < baselineD2 ∧ 0 < baselineBeta1 ∧ 0 < baselineBeta2 ∧
      0 < baselineBeta3 ∧ 0 < shearModulus baselineE baselineNu ∧
      0 < lameFirstParam baselineE baselineNu ∧ 0 < baselineRho ∧ 0 < baselineC0 ∧
      0 < baselineKappa ∧ 0 < baselineAlpha ∧ 0 < baselineEta ∧ 0 < baselineGamma := by
  refine ⟨by norm_num [baselineD1], by norm_num [baselineD2], by norm_num [baselineBeta1],
    by norm_num [baselineBeta2], by norm_num [baselineBeta3], ?_, ?_,
    by norm_num [baselineRho], by norm_num [baselineC0], by norm_num [baselineKappa],
    by norm_num [baselineAlpha], by norm_num [baselineEta], by norm_num [baselineGamma]⟩
  · exact shearModulus_pos (by norm_num [baselineE]) (by norm_num [baselineNu])
  · exact lameFirstParam_pos (by norm_num [baselineE]) (by norm_num [baselineNu])
      (by norm_num [baselineNu])

end BoundaryConditionsAndBaseline

end Papers.arxiv_2001_00370
