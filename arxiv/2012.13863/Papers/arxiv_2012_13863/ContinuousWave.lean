module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Longfei Gao, Omar Ghattas, and David Keyes, "Nonuniform 3D finite difference elastic wave
simulation on staggered grids", arXiv:2012.13863 (v1), https://arxiv.org/abs/2012.13863v1.
Original paper copyright (c) 2020 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases

/-!
# Continuous Elastic Wave Systems, Constitutive Tensors, and 1D Energy Conservation

Continuous 1D and 3D velocity-stress elastic wave PDEs, isotropic stiffness and compliance
tensors with strict positive definiteness, 1D continuous energy-rate identity and free-surface
conservation, and elastic interface jump conditions.

## Main declarations

* `Papers.arxiv_2012_13863.timeDerivField`, `spacePartial`, `strainRate`,
  `AnisotropicWavePDE`, `isotropicStiffness`, `VerboseIsotropicWavePDE`,
  `anisotropicWavePDE_isotropic_iff_verbose`
* `Papers.arxiv_2012_13863.isotropicCompliance`, `complianceQuadForm`,
  `compliance_stiffness_cancel_left`, `stiffness_compliance_cancel_right`,
  `complianceQuadForm_nonneg`, `complianceQuadForm_eq_zero_iff`, `lame_pos_of_waveSpeeds`
* `Papers.arxiv_2012_13863.compressibility1D`, `WaveSystem1D`,
  `continuousEnergy1D`, `hasDerivAt_continuousEnergy1D`,
  `hasDerivAt_continuousEnergy1D_freeSurface`, `continuousEnergy1D_const_of_freeSurface`,
  `waveSystem1D_standingWave_witness`
* `Papers.arxiv_2012_13863.InterfaceJumpCondition`,
  `interfaceJumpCondition_horizontal_iff`

## Source correspondence

`main.tex`: `\eqref{Elastic_wave_equation_succinct}`,
`\eqref{Elastic_wave_equation_succinct_isotropic}`, `\eqref{Elastic_wave_equation_verbose}`,
`\eqref{1D_wave_system}`–`\eqref{1D_continuous_energy_time_derivative}`, and
`\eqref{interface_conditions}`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set

open scoped BigOperators Interval Topology

namespace Papers.arxiv_2012_13863

section PartialDerivatives

/-- Temporal partial derivative of a scalar field `f : ℝ → (Fin 3 → ℝ) → ℝ` at time `t` and
spatial point `x`. -/
noncomputable def timeDerivField (f : ℝ → (Fin 3 → ℝ) → ℝ) (t : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  deriv (fun s ↦ f s x) t

/-- Spatial partial derivative of a scalar field `g : (Fin 3 → ℝ) → ℝ` along coordinate axis
`j : Fin 3` at `x : Fin 3 → ℝ`. -/
noncomputable def spacePartial (j : Fin 3) (g : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  deriv (fun s ↦ g (Function.update x j s)) (x j)

/-- Definitional equation for `timeDerivField`. -/
theorem timeDerivField_def (f : ℝ → (Fin 3 → ℝ) → ℝ) (t : ℝ) (x : Fin 3 → ℝ) :
    timeDerivField f t x = deriv (fun s ↦ f s x) t := rfl

/-- Definitional equation for `spacePartial`. -/
theorem spacePartial_def (j : Fin 3) (g : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    spacePartial j g x = deriv (fun s ↦ g (Function.update x j s)) (x j) := rfl

/-- Updating coordinate `j` of `x` with `x j` leaves `x` unchanged, so `HasDerivAt` of a
differentiable scalar field along axis `j` agrees with evaluating its Fréchet derivative on the
`j`-th standard basis vector `Pi.single j 1`. -/
theorem hasDerivAt_comp_update {g : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ} (j : Fin 3)
    (hg : DifferentiableAt ℝ g x) :
    HasDerivAt (fun s ↦ g (Function.update x j s)) (fderiv ℝ g x (Pi.single j 1)) (x j) := by
  have hup : HasDerivAt (Function.update x j) (Pi.single j 1) (x j) := hasDerivAt_update x j (x j)
  have hg' : HasFDerivAt g (fderiv ℝ g (Function.update x j (x j)))
      (Function.update x j (x j)) := by
    simpa [Function.update_eq_self] using hg.hasFDerivAt
  simpa [Function.comp_def, Function.update_eq_self] using hg'.comp_hasDerivAt (x j) hup

/-- For a Fréchet-differentiable scalar field `g : (Fin 3 → ℝ) → ℝ` at `x`, `spacePartial j g x`
equals `fderiv ℝ g x (Pi.single j 1)`. -/
theorem fderiv_single_eq_deriv_update {g : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ} (j : Fin 3)
    (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ g x (Pi.single j 1) = spacePartial j g x :=
  (hasDerivAt_comp_update j hg).deriv.symm

end PartialDerivatives

section WaveEquations

/-- Strain-rate tensor `(∂_l u_k + ∂_k u_l) / 2` of a 3D velocity field
`u : (Fin 3 → ℝ) → Fin 3 → ℝ` at spatial point `x`. -/
noncomputable def strainRate (u : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) (k l : Fin 3) : ℝ :=
  (spacePartial l (fun y ↦ u y k) x + spacePartial k (fun y ↦ u y l) x) / 2

/-- Definitional formula for `strainRate`. -/
theorem strainRate_def (u : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) (k l : Fin 3) :
    strainRate u x k l =
      (spacePartial l (fun y ↦ u y k) x + spacePartial k (fun y ↦ u y l) x) / 2 := rfl

/-- Symmetry of the strain-rate tensor in its two indices. -/
theorem strainRate_symm (u : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) (k l : Fin 3) :
    strainRate u x k l = strainRate u x l k := by
  simp only [strainRate, add_comm]

/-- General anisotropic 3D velocity-stress elastic wave PDE at time `t` and spatial point `x`, with
density `ρ`, stiffness tensor `C`, velocity field `v`, and stress tensor field `σ`. -/
def AnisotropicWavePDE (ρ : (Fin 3 → ℝ) → ℝ)
    (C : (Fin 3 → ℝ) → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (v : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (σ : ℝ → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (t : ℝ) (x : Fin 3 → ℝ) : Prop :=
  (∀ i : Fin 3, ρ x * timeDerivField (fun s y ↦ v s y i) t x =
      ∑ j : Fin 3, spacePartial j (fun y ↦ σ t y i j) x) ∧
    (∀ i j : Fin 3, timeDerivField (fun s y ↦ σ s y i j) t x =
      ∑ k : Fin 3, ∑ l : Fin 3, C x i j k l * strainRate (v t) x k l)

/-- Unfolding lemma for `AnisotropicWavePDE`. -/
theorem anisotropicWavePDE_iff (ρ : (Fin 3 → ℝ) → ℝ)
    (C : (Fin 3 → ℝ) → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (v : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (σ : ℝ → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (t : ℝ) (x : Fin 3 → ℝ) :
    AnisotropicWavePDE ρ C v σ t x ↔
      (∀ i : Fin 3, ρ x * timeDerivField (fun s y ↦ v s y i) t x =
          ∑ j : Fin 3, spacePartial j (fun y ↦ σ t y i j) x) ∧
        (∀ i j : Fin 3, timeDerivField (fun s y ↦ σ s y i j) t x =
          ∑ k : Fin 3, ∑ l : Fin 3, C x i j k l * strainRate (v t) x k l) := Iff.rfl

/-- Isotropic fourth-order stiffness tensor `λ δ_{ij} δ_{kl} + μ (δ_{ik} δ_{jl} + δ_{il} δ_{jk})`
with Lamé parameters `lam` and `mu`. -/
def isotropicStiffness (lam mu : ℝ) (i j k l : Fin 3) : ℝ :=
  (if i = j ∧ k = l then lam else 0) +
    mu * ((if i = k ∧ j = l then 1 else 0) + (if i = l ∧ j = k then 1 else 0))

/-- Definitional formula for `isotropicStiffness`. -/
theorem isotropicStiffness_def (lam mu : ℝ) (i j k l : Fin 3) :
    isotropicStiffness lam mu i j k l =
      (if i = j ∧ k = l then lam else 0) +
        mu * ((if i = k ∧ j = l then 1 else 0) + (if i = l ∧ j = k then 1 else 0)) := rfl

/-- Reduction of the isotropic stiffness contraction with `strainRate` to the succinct isotropic
constitutive law `λ δ_{ij} (∑_k ∂_k u_k) + μ (∂_j u_i + ∂_i u_j)`. -/
theorem isotropicStiffness_contract_strainRate (lam mu : ℝ)
    (u : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) (i j : Fin 3) :
    ∑ k : Fin 3, ∑ l : Fin 3, isotropicStiffness lam mu i j k l * strainRate u x k l =
      (if i = j then lam * ∑ k : Fin 3, spacePartial k (fun y ↦ u y k) x else 0) +
        mu * (spacePartial j (fun y ↦ u y i) x + spacePartial i (fun y ↦ u y j) x) := by
  fin_cases i <;> fin_cases j <;>
    simp [isotropicStiffness, strainRate, Fin.sum_univ_three] <;> ring

/-- Verbose nine-equation isotropic 3D velocity-stress elastic wave PDE at time `t` and spatial
point `x`, for `(v_x, v_y, v_z)` and `(σ_{xx}, σ_{yy}, σ_{zz}, σ_{xy}, σ_{yz}, σ_{xz})`. -/
def VerboseIsotropicWavePDE (ρ lam mu : (Fin 3 → ℝ) → ℝ)
    (v : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (σ : ℝ → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (t : ℝ) (x : Fin 3 → ℝ) : Prop :=
  (timeDerivField (fun s y ↦ v s y 0) t x =
      (1 / ρ x) * (spacePartial 0 (fun y ↦ σ t y 0 0) x +
        spacePartial 1 (fun y ↦ σ t y 0 1) x + spacePartial 2 (fun y ↦ σ t y 0 2) x)) ∧
    (timeDerivField (fun s y ↦ v s y 1) t x =
      (1 / ρ x) * (spacePartial 0 (fun y ↦ σ t y 0 1) x +
        spacePartial 1 (fun y ↦ σ t y 1 1) x + spacePartial 2 (fun y ↦ σ t y 1 2) x)) ∧
    (timeDerivField (fun s y ↦ v s y 2) t x =
      (1 / ρ x) * (spacePartial 0 (fun y ↦ σ t y 0 2) x +
        spacePartial 1 (fun y ↦ σ t y 1 2) x + spacePartial 2 (fun y ↦ σ t y 2 2) x)) ∧
    (timeDerivField (fun s y ↦ σ s y 0 0) t x =
      (lam x + 2 * mu x) * spacePartial 0 (fun y ↦ v t y 0) x +
        lam x * spacePartial 1 (fun y ↦ v t y 1) x +
        lam x * spacePartial 2 (fun y ↦ v t y 2) x) ∧
    (timeDerivField (fun s y ↦ σ s y 1 1) t x =
      lam x * spacePartial 0 (fun y ↦ v t y 0) x +
        (lam x + 2 * mu x) * spacePartial 1 (fun y ↦ v t y 1) x +
        lam x * spacePartial 2 (fun y ↦ v t y 2) x) ∧
    (timeDerivField (fun s y ↦ σ s y 2 2) t x =
      lam x * spacePartial 0 (fun y ↦ v t y 0) x +
        lam x * spacePartial 1 (fun y ↦ v t y 1) x +
        (lam x + 2 * mu x) * spacePartial 2 (fun y ↦ v t y 2) x) ∧
    (timeDerivField (fun s y ↦ σ s y 0 1) t x =
      mu x * (spacePartial 0 (fun y ↦ v t y 1) x + spacePartial 1 (fun y ↦ v t y 0) x)) ∧
    (timeDerivField (fun s y ↦ σ s y 1 2) t x =
      mu x * (spacePartial 1 (fun y ↦ v t y 2) x + spacePartial 2 (fun y ↦ v t y 1) x)) ∧
    (timeDerivField (fun s y ↦ σ s y 0 2) t x =
      mu x * (spacePartial 2 (fun y ↦ v t y 0) x + spacePartial 0 (fun y ↦ v t y 2) x))

/-- Unfolding lemma for `VerboseIsotropicWavePDE`. -/
theorem verboseIsotropicWavePDE_iff (ρ lam mu : (Fin 3 → ℝ) → ℝ)
    (v : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (σ : ℝ → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (t : ℝ) (x : Fin 3 → ℝ) :
    VerboseIsotropicWavePDE ρ lam mu v σ t x ↔
      (timeDerivField (fun s y ↦ v s y 0) t x =
          (1 / ρ x) * (spacePartial 0 (fun y ↦ σ t y 0 0) x +
            spacePartial 1 (fun y ↦ σ t y 0 1) x + spacePartial 2 (fun y ↦ σ t y 0 2) x)) ∧
        (timeDerivField (fun s y ↦ v s y 1) t x =
          (1 / ρ x) * (spacePartial 0 (fun y ↦ σ t y 0 1) x +
            spacePartial 1 (fun y ↦ σ t y 1 1) x + spacePartial 2 (fun y ↦ σ t y 1 2) x)) ∧
        (timeDerivField (fun s y ↦ v s y 2) t x =
          (1 / ρ x) * (spacePartial 0 (fun y ↦ σ t y 0 2) x +
            spacePartial 1 (fun y ↦ σ t y 1 2) x + spacePartial 2 (fun y ↦ σ t y 2 2) x)) ∧
        (timeDerivField (fun s y ↦ σ s y 0 0) t x =
          (lam x + 2 * mu x) * spacePartial 0 (fun y ↦ v t y 0) x +
            lam x * spacePartial 1 (fun y ↦ v t y 1) x +
            lam x * spacePartial 2 (fun y ↦ v t y 2) x) ∧
        (timeDerivField (fun s y ↦ σ s y 1 1) t x =
          lam x * spacePartial 0 (fun y ↦ v t y 0) x +
            (lam x + 2 * mu x) * spacePartial 1 (fun y ↦ v t y 1) x +
            lam x * spacePartial 2 (fun y ↦ v t y 2) x) ∧
        (timeDerivField (fun s y ↦ σ s y 2 2) t x =
          lam x * spacePartial 0 (fun y ↦ v t y 0) x +
            lam x * spacePartial 1 (fun y ↦ v t y 1) x +
            (lam x + 2 * mu x) * spacePartial 2 (fun y ↦ v t y 2) x) ∧
        (timeDerivField (fun s y ↦ σ s y 0 1) t x =
          mu x * (spacePartial 0 (fun y ↦ v t y 1) x + spacePartial 1 (fun y ↦ v t y 0) x)) ∧
        (timeDerivField (fun s y ↦ σ s y 1 2) t x =
          mu x * (spacePartial 1 (fun y ↦ v t y 2) x + spacePartial 2 (fun y ↦ v t y 1) x)) ∧
        (timeDerivField (fun s y ↦ σ s y 0 2) t x =
          mu x * (spacePartial 2 (fun y ↦ v t y 0) x + spacePartial 0 (fun y ↦ v t y 2) x)) :=
  Iff.rfl

/-- Exact equivalence between the succinct anisotropic PDE specialized to `isotropicStiffness` and
the 9-equation verbose isotropic PDE when `ρ x ≠ 0` and `σ` is symmetric everywhere. -/
theorem anisotropicWavePDE_isotropic_iff_verbose (ρ lam mu : (Fin 3 → ℝ) → ℝ)
    (v : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (σ : ℝ → (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (t : ℝ) (x : Fin 3 → ℝ) (hρ : ρ x ≠ 0)
    (hsym : ∀ s y, (σ s y).IsSymm) :
    AnisotropicWavePDE ρ (fun y ↦ isotropicStiffness (lam y) (mu y)) v σ t x ↔
      VerboseIsotropicWavePDE ρ lam mu v σ t x := by
  have hσ_sym : ∀ s y (i j : Fin 3), σ s y j i = σ s y i j :=
    fun s y i j ↦ by simpa using congr_fun (congr_fun (hsym s y) i) j
  have hσ10 : (fun y ↦ σ t y 1 0) = (fun y ↦ σ t y 0 1) := funext fun y ↦ hσ_sym t y 0 1
  have hσ20 : (fun y ↦ σ t y 2 0) = (fun y ↦ σ t y 0 2) := funext fun y ↦ hσ_sym t y 0 2
  have hσ21 : (fun y ↦ σ t y 2 1) = (fun y ↦ σ t y 1 2) := funext fun y ↦ hσ_sym t y 1 2
  have hdt10 : (fun s ↦ σ s x 1 0) = (fun s ↦ σ s x 0 1) := funext fun s ↦ hσ_sym s x 0 1
  have hdt20 : (fun s ↦ σ s x 2 0) = (fun s ↦ σ s x 0 2) := funext fun s ↦ hσ_sym s x 0 2
  have hdt21 : (fun s ↦ σ s x 2 1) = (fun s ↦ σ s x 1 2) := funext fun s ↦ hσ_sym s x 1 2
  have hC := isotropicStiffness_contract_strainRate (lam x) (mu x) (v t) x
  rw [anisotropicWavePDE_iff, verboseIsotropicWavePDE_iff]
  simp only [Fin.forall_fin_succ, Fin.isValue, IsEmpty.forall_iff]
  simp_rw [hC, timeDerivField]
  simp only [and_true, Fin.sum_univ_three, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    hσ10, hσ20, hσ21, hdt10, hdt20, hdt21, ↓reduceIte, zero_ne_one, one_ne_zero,
    Fin.reduceEq, zero_add]
  have hd0 : lam x * (spacePartial 0 (fun y ↦ v t y 0) x + spacePartial 1 (fun y ↦ v t y 1) x +
      spacePartial 2 (fun y ↦ v t y 2) x) + mu x * (spacePartial 0 (fun y ↦ v t y 0) x +
      spacePartial 0 (fun y ↦ v t y 0) x) =
      (lam x + 2 * mu x) * spacePartial 0 (fun y ↦ v t y 0) x +
        lam x * spacePartial 1 (fun y ↦ v t y 1) x +
        lam x * spacePartial 2 (fun y ↦ v t y 2) x := by ring
  have hd1 : lam x * (spacePartial 0 (fun y ↦ v t y 0) x + spacePartial 1 (fun y ↦ v t y 1) x +
      spacePartial 2 (fun y ↦ v t y 2) x) + mu x * (spacePartial 1 (fun y ↦ v t y 1) x +
      spacePartial 1 (fun y ↦ v t y 1) x) =
      lam x * spacePartial 0 (fun y ↦ v t y 0) x +
        (lam x + 2 * mu x) * spacePartial 1 (fun y ↦ v t y 1) x +
        lam x * spacePartial 2 (fun y ↦ v t y 2) x := by ring
  have hd2 : lam x * (spacePartial 0 (fun y ↦ v t y 0) x + spacePartial 1 (fun y ↦ v t y 1) x +
      spacePartial 2 (fun y ↦ v t y 2) x) + mu x * (spacePartial 2 (fun y ↦ v t y 2) x +
      spacePartial 2 (fun y ↦ v t y 2) x) =
      lam x * spacePartial 0 (fun y ↦ v t y 0) x +
        lam x * spacePartial 1 (fun y ↦ v t y 1) x +
        (lam x + 2 * mu x) * spacePartial 2 (fun y ↦ v t y 2) x := by ring
  have h10 : spacePartial 1 (fun y ↦ v t y 0) x + spacePartial 0 (fun y ↦ v t y 1) x =
      spacePartial 0 (fun y ↦ v t y 1) x + spacePartial 1 (fun y ↦ v t y 0) x := add_comm _ _
  have h21 : spacePartial 2 (fun y ↦ v t y 1) x + spacePartial 1 (fun y ↦ v t y 2) x =
      spacePartial 1 (fun y ↦ v t y 2) x + spacePartial 2 (fun y ↦ v t y 1) x := add_comm _ _
  have h02 : spacePartial 0 (fun y ↦ v t y 2) x + spacePartial 2 (fun y ↦ v t y 0) x =
      spacePartial 2 (fun y ↦ v t y 0) x + spacePartial 0 (fun y ↦ v t y 2) x := add_comm _ _
  rw [hd0, hd1, hd2]
  constructor
  · rintro ⟨⟨hv0, hv1, hv2⟩, ⟨h0, h1, h2⟩, ⟨-, h3, h4⟩, ⟨-, -, h5⟩⟩
    exact ⟨by rw [← hv0]; field_simp [hρ], by rw [← hv1]; field_simp [hρ],
      by rw [← hv2]; field_simp [hρ], h0, h3, h5, by rw [h1, h10], by rw [h4, h21], h2⟩
  · rintro ⟨hv0, hv1, hv2, h0, h3, h5, h1, h4, h2⟩
    exact ⟨⟨by rw [hv0]; field_simp [hρ], by rw [hv1]; field_simp [hρ],
      by rw [hv2]; field_simp [hρ]⟩, ⟨h0, by rw [h1, h10], h2⟩,
      ⟨h1, h3, by rw [h4, h21]⟩, ⟨by rw [h2, h02], h4, h5⟩⟩

end WaveEquations

section ComplianceTensor

/-- Isotropic fourth-order compliance tensor inverting `isotropicStiffness lam mu` on symmetric
`3 × 3` matrices. -/
noncomputable def isotropicCompliance (lam mu : ℝ) (i j k l : Fin 3) : ℝ :=
  (-lam / (2 * mu * (3 * lam + 2 * mu))) * (if i = j ∧ k = l then 1 else 0) +
    (1 / (4 * mu)) * ((if i = k ∧ j = l then 1 else 0) + (if i = l ∧ j = k then 1 else 0))

/-- Definitional formula for `isotropicCompliance`. -/
theorem isotropicCompliance_def (lam mu : ℝ) (i j k l : Fin 3) :
    isotropicCompliance lam mu i j k l =
      (-lam / (2 * mu * (3 * lam + 2 * mu))) * (if i = j ∧ k = l then 1 else 0) +
        (1 / (4 * mu)) * ((if i = k ∧ j = l then 1 else 0) +
          (if i = l ∧ j = k then 1 else 0)) := rfl

/-- Minor left symmetry `C_{ijkl} = C_{jikl}` of `isotropicStiffness`. -/
theorem isotropicStiffness_minor_left (lam mu : ℝ) (i j k l : Fin 3) :
    isotropicStiffness lam mu i j k l = isotropicStiffness lam mu j i k l := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [isotropicStiffness]

/-- Major symmetry `C_{ijkl} = C_{klij}` of `isotropicStiffness`. -/
theorem isotropicStiffness_major_symm (lam mu : ℝ) (i j k l : Fin 3) :
    isotropicStiffness lam mu i j k l = isotropicStiffness lam mu k l i j := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [isotropicStiffness]

/-- Minor left symmetry `S_{ijkl} = S_{jikl}` of `isotropicCompliance`. -/
theorem isotropicCompliance_minor_left (lam mu : ℝ) (i j k l : Fin 3) :
    isotropicCompliance lam mu i j k l = isotropicCompliance lam mu j i k l := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [isotropicCompliance]

/-- Major symmetry `S_{ijkl} = S_{klij}` of `isotropicCompliance`. -/
theorem isotropicCompliance_major_symm (lam mu : ℝ) (i j k l : Fin 3) :
    isotropicCompliance lam mu i j k l = isotropicCompliance lam mu k l i j := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [isotropicCompliance]

private lemma isotropicStiffness_apply_symm (lam mu : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hM : M.IsSymm) (k l : Fin 3) :
    (∑ p : Fin 3, ∑ q : Fin 3, isotropicStiffness lam mu k l p q * M p q) =
      (if k = l then lam * (M 0 0 + M 1 1 + M 2 2) else 0) + 2 * mu * M k l := by
  have hsym : ∀ p q, M q p = M p q := fun p q ↦ by
    simpa using congr_fun (congr_fun hM p) q
  fin_cases k <;> fin_cases l <;>
    simp [isotropicStiffness, Fin.sum_univ_three, hsym 1 0, hsym 2 0, hsym 2 1] <;> ring

private lemma isotropicCompliance_apply_symm (lam mu : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hM : M.IsSymm) (i j : Fin 3) :
    (∑ k : Fin 3, ∑ l : Fin 3, isotropicCompliance lam mu i j k l * M k l) =
      (if i = j then (-lam / (2 * mu * (3 * lam + 2 * mu))) * (M 0 0 + M 1 1 + M 2 2) else 0) +
        (1 / (2 * mu)) * M i j := by
  have hsym : ∀ p q, M q p = M p q := fun p q ↦ by
    simpa using congr_fun (congr_fun hM p) q
  fin_cases i <;> fin_cases j <;>
    simp [isotropicCompliance, Fin.sum_univ_three, hsym 1 0, hsym 2 0, hsym 2 1] <;> ring

/-- Contracting `isotropicCompliance` with `isotropicStiffness` on any symmetric `3 × 3` matrix
`M` recovers `M i j`. -/
theorem compliance_stiffness_cancel_left (lam mu : ℝ) (hmu : mu ≠ 0) (hbulk : 3 * lam + 2 * mu ≠ 0)
    (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : M.IsSymm) (i j : Fin 3) :
    ∑ k : Fin 3, ∑ l : Fin 3, isotropicCompliance lam mu i j k l *
        (∑ p : Fin 3, ∑ q : Fin 3, isotropicStiffness lam mu k l p q * M p q) = M i j := by
  let N : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun k l ↦ ∑ p : Fin 3, ∑ q : Fin 3, isotropicStiffness lam mu k l p q * M p q
  have hN : N.IsSymm := by
    ext k l
    change (∑ p, ∑ q, isotropicStiffness lam mu l k p q * M p q) =
      ∑ p, ∑ q, isotropicStiffness lam mu k l p q * M p q
    simp_rw [isotropicStiffness_minor_left]
  change (∑ k, ∑ l, isotropicCompliance lam mu i j k l * N k l) = M i j
  rw [isotropicCompliance_apply_symm lam mu N hN i j]
  simp only [N, Matrix.of_apply, isotropicStiffness_apply_symm lam mu M hM]
  set trM : ℝ := M 0 0 + M 1 1 + M 2 2
  have htr : ((if (0 : Fin 3) = 0 then lam * trM else 0) + 2 * mu * M 0 0) +
      ((if (1 : Fin 3) = 1 then lam * trM else 0) + 2 * mu * M 1 1) +
      ((if (2 : Fin 3) = 2 then lam * trM else 0) + 2 * mu * M 2 2) =
      (3 * lam + 2 * mu) * trM := by
    simp only [↓reduceIte]; dsimp [trM]; ring
  simp only [↓reduceIte] at htr ⊢
  rw [show lam * trM + 2 * mu * M 0 0 + (lam * trM + 2 * mu * M 1 1) +
      (lam * trM + 2 * mu * M 2 2) = (3 * lam + 2 * mu) * trM from by dsimp [trM]; ring]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hμ2 : 2 * mu ≠ 0 := mul_ne_zero two_ne_zero hmu
    have hden : 2 * mu * (3 * lam + 2 * mu) ≠ 0 := mul_ne_zero hμ2 hbulk
    have hterm1 : -lam / (2 * mu * (3 * lam + 2 * mu)) * ((3 * lam + 2 * mu) * trM) =
        (-lam * trM) / (2 * mu) := by
      rw [div_mul_eq_mul_div, div_eq_div_iff hden hμ2]; ring
    rw [hterm1, show 1 / (2 * mu) * (lam * trM + 2 * mu * M i i) =
        (lam * trM + 2 * mu * M i i) / (2 * mu) by ring, ← add_div,
      show -lam * trM + (lam * trM + 2 * mu * M i i) = 2 * mu * M i i by ring]
    exact mul_div_cancel_left₀ (M i i) hμ2
  · simp only [hij, ↓reduceIte, zero_add]; field_simp [hmu]

/-- Contracting `isotropicStiffness` with `isotropicCompliance` on any symmetric `3 × 3` matrix
`M` recovers `M i j`. -/
theorem stiffness_compliance_cancel_right (lam mu : ℝ) (hmu : mu ≠ 0) (hbulk : 3 * lam + 2 * mu ≠ 0)
    (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : M.IsSymm) (i j : Fin 3) :
    ∑ k : Fin 3, ∑ l : Fin 3, isotropicStiffness lam mu i j k l *
        (∑ p : Fin 3, ∑ q : Fin 3, isotropicCompliance lam mu k l p q * M p q) = M i j := by
  let N : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun k l ↦ ∑ p : Fin 3, ∑ q : Fin 3, isotropicCompliance lam mu k l p q * M p q
  have hN : N.IsSymm := by
    ext k l; change (∑ p, ∑ q, isotropicCompliance lam mu l k p q * M p q) =
      ∑ p, ∑ q, isotropicCompliance lam mu k l p q * M p q
    simp_rw [isotropicCompliance_minor_left]
  change (∑ k, ∑ l, isotropicStiffness lam mu i j k l * N k l) = M i j
  rw [isotropicStiffness_apply_symm lam mu N hN i j]
  simp only [N, Matrix.of_apply, isotropicCompliance_apply_symm lam mu M hM]
  set trM : ℝ := M 0 0 + M 1 1 + M 2 2
  have hμ2 : 2 * mu ≠ 0 := mul_ne_zero two_ne_zero hmu
  have hden : 2 * mu * (3 * lam + 2 * mu) ≠ 0 := mul_ne_zero hμ2 hbulk
  have hsum : ((if (0 : Fin 3) = 0 then -lam / (2 * mu * (3 * lam + 2 * mu)) * trM else 0) +
        1 / (2 * mu) * M 0 0) +
      ((if (1 : Fin 3) = 1 then -lam / (2 * mu * (3 * lam + 2 * mu)) * trM else 0) +
        1 / (2 * mu) * M 1 1) +
      ((if (2 : Fin 3) = 2 then -lam / (2 * mu * (3 * lam + 2 * mu)) * trM else 0) +
        1 / (2 * mu) * M 2 2) = trM / (3 * lam + 2 * mu) := by
    simp only [↓reduceIte]
    rw [show (-lam / (2 * mu * (3 * lam + 2 * mu)) * trM + 1 / (2 * mu) * M 0 0) +
          (-lam / (2 * mu * (3 * lam + 2 * mu)) * trM + 1 / (2 * mu) * M 1 1) +
          (-lam / (2 * mu * (3 * lam + 2 * mu)) * trM + 1 / (2 * mu) * M 2 2) =
        (-3 * lam * trM) / (2 * mu * (3 * lam + 2 * mu)) + trM / (2 * mu) by dsimp [trM]; ring,
      div_add_div _ _ hden hμ2, div_eq_div_iff (mul_ne_zero hden hμ2) hbulk]; ring
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte] at hsum ⊢
    rw [show (-lam / (2 * mu * (3 * lam + 2 * mu)) * trM + 1 / (2 * mu) * M 0 0) +
          (-lam / (2 * mu * (3 * lam + 2 * mu)) * trM + 1 / (2 * mu) * M 1 1) +
          (-lam / (2 * mu * (3 * lam + 2 * mu)) * trM + 1 / (2 * mu) * M 2 2) =
        trM / (3 * lam + 2 * mu) from hsum]
    have hb : 2 * mu * (-lam / (2 * mu * (3 * lam + 2 * mu)) * trM + 1 / (2 * mu) * M i i) =
        (-lam * trM) / (3 * lam + 2 * mu) + M i i := by
      have h1 : 2 * mu * (-lam / (2 * mu * (3 * lam + 2 * mu))) * trM =
          (-lam * trM) / (3 * lam + 2 * mu) := by
        field_simp [hmu, hbulk]
      rw [mul_add, ← mul_assoc, ← mul_assoc, mul_one_div_cancel hμ2, one_mul, h1]
    rw [show lam * (trM / (3 * lam + 2 * mu)) = (lam * trM) / (3 * lam + 2 * mu) by ring,
      hb, ← add_assoc, ← add_div, show lam * trM + -lam * trM = 0 by ring, zero_div, zero_add]
  · simp only [hij, ↓reduceIte, zero_add]; field_simp [hmu]

/-- Quadratic form `∑_{i,j,k,l} M_{ij} S_{ijkl} M_{kl}` induced by a fourth-order tensor `S` on
a `3 × 3` matrix `M`. -/
def complianceQuadForm (S : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (M : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, M i j * S i j k l * M k l

/-- Definitional formula for `complianceQuadForm`. -/
theorem complianceQuadForm_def (S : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (M : Matrix (Fin 3) (Fin 3) ℝ) :
    complianceQuadForm S M =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, M i j * S i j k l * M k l := rfl

private theorem isotropic_complianceQuadForm_eq (lam mu : ℝ) (hmu : mu ≠ 0)
    (hbulk : 3 * lam + 2 * mu ≠ 0) (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : M.IsSymm) :
    complianceQuadForm (isotropicCompliance lam mu) M =
      ((M 0 0 + M 1 1 + M 2 2) ^ 2) / (3 * (3 * lam + 2 * mu)) +
        (((M 0 0 - M 1 1) ^ 2 + (M 1 1 - M 2 2) ^ 2 + (M 2 2 - M 0 0) ^ 2) / 3 +
          2 * ((M 0 1) ^ 2 + (M 0 2) ^ 2 + (M 1 2) ^ 2)) / (2 * mu) := by
  have h1 : complianceQuadForm (isotropicCompliance lam mu) M =
      ∑ i : Fin 3, ∑ j : Fin 3, M i j *
        (∑ k : Fin 3, ∑ l : Fin 3, isotropicCompliance lam mu i j k l * M k l) := by
    simp only [complianceQuadForm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [h1]
  simp_rw [isotropicCompliance_apply_symm lam mu M hM]
  have h01 : M 1 0 = M 0 1 := by simpa using congr_fun (congr_fun hM 0) 1
  have h02 : M 2 0 = M 0 2 := by simpa using congr_fun (congr_fun hM 0) 2
  have h12 : M 2 1 = M 1 2 := by simpa using congr_fun (congr_fun hM 1) 2
  simp only [Fin.sum_univ_three, Fin.isValue, ↓reduceIte, Fin.reduceEq, zero_add, h01, h02, h12]
  set tr : ℝ := M 0 0 + M 1 1 + M 2 2
  set off : ℝ := M 0 1 ^ 2 + M 0 2 ^ 2 + M 1 2 ^ 2
  set diag : ℝ := M 0 0 ^ 2 + M 1 1 ^ 2 + M 2 2 ^ 2
  have hden2 : 2 * mu * (3 * lam + 2 * mu) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hmu) hbulk
  rw [show (M 0 0 * (-lam / (2 * mu * (3 * lam + 2 * mu)) * tr + 1 / (2 * mu) * M 0 0) +
          M 0 1 * (1 / (2 * mu) * M 0 1) + M 0 2 * (1 / (2 * mu) * M 0 2)) +
        (M 0 1 * (1 / (2 * mu) * M 0 1) +
          M 1 1 * (-lam / (2 * mu * (3 * lam + 2 * mu)) * tr + 1 / (2 * mu) * M 1 1) +
          M 1 2 * (1 / (2 * mu) * M 1 2)) +
        (M 0 2 * (1 / (2 * mu) * M 0 2) + M 1 2 * (1 / (2 * mu) * M 1 2) +
          M 2 2 * (-lam / (2 * mu * (3 * lam + 2 * mu)) * tr + 1 / (2 * mu) * M 2 2)) =
      (-lam * tr ^ 2) / (2 * mu * (3 * lam + 2 * mu)) + (diag + 2 * off) / (2 * mu) by
        dsimp [tr, off, diag]; ring,
    show (M 0 0 - M 1 1) ^ 2 + (M 1 1 - M 2 2) ^ 2 + (M 2 2 - M 0 0) ^ 2 =
      3 * diag - tr ^ 2 by dsimp [tr, diag]; ring,
    div_add_div _ _ hden2 (mul_ne_zero two_ne_zero hmu),
    div_add_div _ _ (mul_ne_zero (by norm_num) hbulk) (mul_ne_zero two_ne_zero hmu),
    div_eq_div_iff (mul_ne_zero hden2 (mul_ne_zero two_ne_zero hmu))
      (mul_ne_zero (mul_ne_zero (by norm_num) hbulk) (mul_ne_zero two_ne_zero hmu))]
  ring

/-- Nonnegativity of the isotropic compliance quadratic form on symmetric `3 × 3` matrices under
physical positivity conditions `0 < mu` and `0 < 3 * lam + 2 * mu`. -/
theorem complianceQuadForm_nonneg (lam mu : ℝ) (hmu : 0 < mu) (hbulk : 0 < 3 * lam + 2 * mu)
    (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : M.IsSymm) :
    0 ≤ complianceQuadForm (isotropicCompliance lam mu) M := by
  rw [isotropic_complianceQuadForm_eq lam mu hmu.ne' hbulk.ne' M hM]; positivity

/-- Strict positive definiteness of the isotropic compliance quadratic form on symmetric `3 × 3`
matrices: `complianceQuadForm (isotropicCompliance lam mu) M = 0 ↔ M = 0` when `0 < mu` and
`0 < 3 * lam + 2 * mu`. -/
theorem complianceQuadForm_eq_zero_iff (lam mu : ℝ) (hmu : 0 < mu) (hbulk : 0 < 3 * lam + 2 * mu)
    (M : Matrix (Fin 3) (Fin 3) ℝ) (hM : M.IsSymm) :
    complianceQuadForm (isotropicCompliance lam mu) M = 0 ↔ M = 0 := by
  refine ⟨fun hzero ↦ ?_, by rintro rfl; simp [complianceQuadForm]⟩
  rw [isotropic_complianceQuadForm_eq lam mu hmu.ne' hbulk.ne' M hM] at hzero
  have htr_nn : 0 ≤ (M 0 0 + M 1 1 + M 2 2) ^ 2 / (3 * (3 * lam + 2 * mu)) := by positivity
  have hdev_nn : 0 ≤ (((M 0 0 - M 1 1) ^ 2 + (M 1 1 - M 2 2) ^ 2 + (M 2 2 - M 0 0) ^ 2) / 3 +
      2 * ((M 0 1) ^ 2 + (M 0 2) ^ 2 + (M 1 2) ^ 2)) / (2 * mu) := by positivity
  obtain ⟨htr0, hdev0⟩ := (add_eq_zero_iff_of_nonneg htr_nn hdev_nn).mp hzero
  have htr : M 0 0 + M 1 1 + M 2 2 = 0 :=
    sq_eq_zero_iff.mp ((div_eq_zero_iff.mp htr0).resolve_right (by positivity))
  have hdev_num : ((M 0 0 - M 1 1) ^ 2 + (M 1 1 - M 2 2) ^ 2 + (M 2 2 - M 0 0) ^ 2) / 3 +
      2 * ((M 0 1) ^ 2 + (M 0 2) ^ 2 + (M 1 2) ^ 2) = 0 :=
    (div_eq_zero_iff.mp hdev0).resolve_right (by positivity)
  have hdiff1 : M 0 0 - M 1 1 = 0 := by
    have hsq : (M 0 0 - M 1 1) ^ 2 = 0 := by
      nlinarith [sq_nonneg (M 1 1 - M 2 2), sq_nonneg (M 2 2 - M 0 0),
        sq_nonneg (M 0 1), sq_nonneg (M 0 2), sq_nonneg (M 1 2)]
    exact sq_eq_zero_iff.mp hsq
  have hdiff2 : M 1 1 - M 2 2 = 0 := by
    have hsq : (M 1 1 - M 2 2) ^ 2 = 0 := by
      nlinarith [sq_nonneg (M 0 0 - M 1 1), sq_nonneg (M 2 2 - M 0 0),
        sq_nonneg (M 0 1), sq_nonneg (M 0 2), sq_nonneg (M 1 2)]
    exact sq_eq_zero_iff.mp hsq
  have h01 : M 0 1 = 0 := by
    have hsq : (M 0 1) ^ 2 = 0 := by
      nlinarith [sq_nonneg (M 0 0 - M 1 1), sq_nonneg (M 1 1 - M 2 2),
        sq_nonneg (M 2 2 - M 0 0), sq_nonneg (M 0 2), sq_nonneg (M 1 2)]
    exact sq_eq_zero_iff.mp hsq
  have h02 : M 0 2 = 0 := by
    have hsq : (M 0 2) ^ 2 = 0 := by
      nlinarith [sq_nonneg (M 0 0 - M 1 1), sq_nonneg (M 1 1 - M 2 2),
        sq_nonneg (M 2 2 - M 0 0), sq_nonneg (M 0 1), sq_nonneg (M 1 2)]
    exact sq_eq_zero_iff.mp hsq
  have h12 : M 1 2 = 0 := by
    have hsq : (M 1 2) ^ 2 = 0 := by
      nlinarith [sq_nonneg (M 0 0 - M 1 1), sq_nonneg (M 1 1 - M 2 2),
        sq_nonneg (M 2 2 - M 0 0), sq_nonneg (M 0 1), sq_nonneg (M 0 2)]
    exact sq_eq_zero_iff.mp hsq
  have h10 : M 1 0 = 0 := by simpa [h01] using congr_fun (congr_fun hM 0) 1
  have h20 : M 2 0 = 0 := by simpa [h02] using congr_fun (congr_fun hM 0) 2
  have h21 : M 2 1 = 0 := by simpa [h12] using congr_fun (congr_fun hM 1) 2
  ext a b; fin_cases a <;> fin_cases b <;> simp <;> linarith

/-- Wave-speed parametrization of Lamé parameters: `μ = ρ c_s²` and `λ = ρ (c_p² - 2 c_s²)`
satisfy `0 < μ` and `0 < 3 λ + 2 μ` whenever `0 < ρ`, `0 < c_s`, and `2 * c_s ^ 2 < c_p ^ 2`. -/
theorem lame_pos_of_waveSpeeds {cp cs rho : ℝ} (hρ : 0 < rho) (hcs : 0 < cs)
    (hcp : 2 * cs ^ 2 < cp ^ 2) :
    0 < rho * cs ^ 2 ∧ 0 < 3 * (rho * (cp ^ 2 - 2 * cs ^ 2)) + 2 * (rho * cs ^ 2) := by
  refine ⟨by positivity, ?_⟩
  have hlin : 0 < 3 * cp ^ 2 - 4 * cs ^ 2 := by nlinarith [sq_pos_of_pos hcs]
  nlinarith

end ComplianceTensor

section ContinuousWave1D

/-- 1D acoustic/elastic compressibility `β = 1 / (ρ c²)`. -/
noncomputable def compressibility1D (ρ c : ℝ) : ℝ := 1 / (ρ * c ^ 2)

/-- Definitional formula for `compressibility1D`. -/
theorem compressibility1D_def (ρ c : ℝ) : compressibility1D ρ c = 1 / (ρ * c ^ 2) := rfl

/-- Positivity of `compressibility1D` when `0 < ρ` and `c ≠ 0`. -/
theorem compressibility1D_pos {ρ c : ℝ} (hρ : 0 < ρ) (hc : c ≠ 0) :
    0 < compressibility1D ρ c := by
  rw [compressibility1D_def]
  positivity

/-- 1D velocity-stress wave system `ρ ∂_t v = ∂_x σ` and `β ∂_t σ = ∂_x v` at `(t, x)`. -/
def WaveSystem1D (ρ β : ℝ → ℝ) (v σ : ℝ → ℝ → ℝ) (t x : ℝ) : Prop :=
  ρ x * deriv (fun s ↦ v s x) t = deriv (σ t) x ∧
    β x * deriv (fun s ↦ σ s x) t = deriv (v t) x

/-- Unfolding lemma for `WaveSystem1D`. -/
theorem waveSystem1D_iff (ρ β : ℝ → ℝ) (v σ : ℝ → ℝ → ℝ) (t x : ℝ) :
    WaveSystem1D ρ β v σ t x ↔
      ρ x * deriv (fun s ↦ v s x) t = deriv (σ t) x ∧
        β x * deriv (fun s ↦ σ s x) t = deriv (v t) x := Iff.rfl

/-- Continuous 1D physical energy `(1 / 2) * ∫ x in xL..xR, (ρ x * (v t x) ^ 2 + β x * (σ t x) ^ 2)`
on interval `(xL, xR)`. -/
noncomputable def continuousEnergy1D (xL xR : ℝ) (ρ β : ℝ → ℝ) (v σ : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in xL..xR, (ρ x * (v t x) ^ 2 + β x * (σ t x) ^ 2)

/-- Definitional formula for `continuousEnergy1D`. -/
theorem continuousEnergy1D_def (xL xR : ℝ) (ρ β : ℝ → ℝ) (v σ : ℝ → ℝ → ℝ) (t : ℝ) :
    continuousEnergy1D xL xR ρ β v σ t =
      (1 / 2 : ℝ) * ∫ x in xL..xR, (ρ x * (v t x) ^ 2 + β x * (σ t x) ^ 2) := rfl

private lemma contDiffOn_uncurry_deriv_left_continuous {f : ℝ → ℝ → ℝ} {u s : Set ℝ}
    (hu : IsOpen u) (hf : ContDiffOn ℝ 1 (Function.uncurry f) (u ×ˢ s)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun t ↦ f t p.2) p.1) (u ×ˢ s) := by
  have hfd := (hf.fderiv_left hu (n := 0)).continuousOn
  have hclm : Continuous (fun L : ℝ →L[ℝ] ℝ ↦ L 1) :=
    ContinuousLinearMap.apply ℝ ℝ 1 |>.continuous
  refine (hclm.comp_continuousOn hfd).congr fun p _ ↦ ?_
  change fderiv ℝ (fun y ↦ f y p.2) p.1 1 = deriv (fun t ↦ f t p.2) p.1
  rw [← fderiv_apply_one_eq_deriv]

/-- Time derivative of the continuous 1D physical energy reduces strictly to boundary fluxes:
`dℰ/dt = - σ(t, xL) * v(t, xL) + σ(t, xR) * v(t, xR)`. -/
theorem hasDerivAt_continuousEnergy1D {xL xR t₀ : ℝ} {u : Set ℝ} (hu : IsOpen u) (ht₀ : t₀ ∈ u)
    {ρ β : ℝ → ℝ} (hρ : ContinuousOn ρ [[xL, xR]]) (hβ : ContinuousOn β [[xL, xR]])
    {v σ : ℝ → ℝ → ℝ}
    (hv : ContDiffOn ℝ 1 (Function.uncurry v) (u ×ˢ [[xL, xR]]))
    (hσ : ContDiffOn ℝ 1 (Function.uncurry σ) (u ×ˢ [[xL, xR]]))
    (hv_x : ContDiffOn ℝ 1 (v t₀) [[xL, xR]])
    (hσ_x : ContDiffOn ℝ 1 (σ t₀) [[xL, xR]])
    (hpde : ∀ x ∈ [[xL, xR]], WaveSystem1D ρ β v σ t₀ x) :
    HasDerivAt (continuousEnergy1D xL xR ρ β v σ)
      (- σ t₀ xL * v t₀ xL + σ t₀ xR * v t₀ xR) t₀ := by
  let E : ℝ → ℝ → ℝ := fun t x ↦ ρ x * (v t x) ^ 2 + β x * (σ t x) ^ 2
  let dE : ℝ → ℝ → ℝ := fun t x ↦
    2 * (ρ x * v t x * deriv (fun s ↦ v s x) t + β x * σ t x * deriv (fun s ↦ σ s x) t)
  have hρp : ContinuousOn (fun p : ℝ × ℝ ↦ ρ p.2) (u ×ˢ [[xL, xR]]) :=
    hρ.comp continuousOn_snd fun _ hp ↦ hp.2
  have hβp : ContinuousOn (fun p : ℝ × ℝ ↦ β p.2) (u ×ˢ [[xL, xR]]) :=
    hβ.comp continuousOn_snd fun _ hp ↦ hp.2
  have hE_cont : ContinuousOn (Function.uncurry E) (u ×ˢ [[xL, xR]]) :=
    (hρp.mul (hv.continuousOn.pow 2)).add (hβp.mul (hσ.continuousOn.pow 2))
  have hdE_cont : ContinuousOn (Function.uncurry dE) (u ×ˢ [[xL, xR]]) :=
    continuousOn_const.mul
      (((hρp.mul hv.continuousOn).mul (contDiffOn_uncurry_deriv_left_continuous hu hv)).add
        ((hβp.mul hσ.continuousOn).mul (contDiffOn_uncurry_deriv_left_continuous hu hσ)))
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds ht₀)
  let s_ball : Set ℝ := Metric.closedBall t₀ (r / 2)
  have hs_mem : s_ball ∈ 𝓝 t₀ := Metric.closedBall_mem_nhds t₀ (half_pos hr_pos)
  have hs_sub : s_ball ⊆ u :=
    fun _ ht ↦ hr_sub ((Metric.mem_closedBall.mp ht).trans_lt (half_lt_self hr_pos))
  obtain ⟨p₀, -, hp₀_max⟩ := ((isCompact_closedBall t₀ (r / 2)).prod isCompact_uIcc).exists_isMaxOn
    ⟨(t₀, xL), Metric.mem_closedBall_self (half_pos hr_pos).le, left_mem_uIcc⟩
    (continuous_norm.comp_continuousOn (hdE_cont.mono (prod_mono_left hs_sub)))
  have hint_deriv : HasDerivAt (fun t ↦ ∫ x in xL..xR, E t x) (∫ x in xL..xR, dE t₀ x) t₀ :=
    (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := E) (F' := dE) (bound := fun _ ↦ ‖Function.uncurry dE p₀‖) hs_mem
      (by filter_upwards [hs_mem] with t ht
          exact (hE_cont.uncurry_left t (hs_sub ht)).intervalIntegrable
            |>.aestronglyMeasurable_restrict_uIoc)
      (hE_cont.uncurry_left t₀ ht₀).intervalIntegrable
      (hdE_cont.uncurry_left t₀ ht₀).intervalIntegrable.aestronglyMeasurable_restrict_uIoc
      (ae_of_all _ fun x hx t ht ↦
        hp₀_max (show (t, x) ∈ s_ball ×ˢ [[xL, xR]] from ⟨ht, uIoc_subset_uIcc hx⟩))
      intervalIntegrable_const
      (ae_of_all _ fun x hx t ht ↦ by
        have hxI : x ∈ [[xL, xR]] := uIoc_subset_uIcc hx
        have hvt : HasDerivAt (fun s ↦ v s x) (deriv (fun s ↦ v s x) t) t :=
          (((hv.comp (contDiff_id.prodMk contDiff_const).contDiffOn
            fun _ hs ↦ ⟨hs, hxI⟩).differentiableOn one_ne_zero t (hs_sub ht)).differentiableAt
              (hu.mem_nhds (hs_sub ht))).hasDerivAt
        have hσt : HasDerivAt (fun s ↦ σ s x) (deriv (fun s ↦ σ s x) t) t :=
          (((hσ.comp (contDiff_id.prodMk contDiff_const).contDiffOn
            fun _ hs ↦ ⟨hs, hxI⟩).differentiableOn one_ne_zero t (hs_sub ht)).differentiableAt
              (hu.mem_nhds (hs_sub ht))).hasDerivAt
        convert ((hvt.pow 2).const_mul (ρ x)).add ((hσt.pow 2).const_mul (β x)) using 1
        dsimp only [dE]; ring)).2
  have hcongr_pt : ∀ x ∈ uIoo xL xR, dE t₀ x = deriv (fun y ↦ 2 * (v t₀ y * σ t₀ y)) x := by
    intro x hx
    have hmem : x ∈ [[xL, xR]] := ⟨hx.1.le, hx.2.le⟩
    have hnhds : [[xL, xR]] ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
    have hdv : DifferentiableAt ℝ (v t₀) x :=
      (hv_x.differentiableOn one_ne_zero x hmem).differentiableAt hnhds
    have hdσ : DifferentiableAt ℝ (σ t₀) x :=
      (hσ_x.differentiableOn one_ne_zero x hmem).differentiableAt hnhds
    obtain ⟨hpv, hpσ⟩ := hpde x hmem
    have hd1 : HasDerivAt (fun y ↦ 2 * (v t₀ y * σ t₀ y))
        (2 * (deriv (v t₀) x * σ t₀ x + v t₀ x * deriv (σ t₀) x)) x :=
      (hdv.hasDerivAt.mul hdσ.hasDerivAt).const_mul 2
    rw [hd1.deriv]
    dsimp only [dE]
    calc 2 * (ρ x * v t₀ x * deriv (fun s ↦ v s x) t₀ + β x * σ t₀ x * deriv (fun s ↦ σ s x) t₀)
        = 2 * (v t₀ x * (ρ x * deriv (fun s ↦ v s x) t₀) +
            σ t₀ x * (β x * deriv (fun s ↦ σ s x) t₀)) := by ring
      _ = 2 * (deriv (v t₀) x * σ t₀ x + v t₀ x * deriv (σ t₀) x) := by rw [hpv, hpσ]; ring
  have hcongr :
      ∫ x in xL..xR, dE t₀ x = ∫ x in xL..xR, deriv (fun y ↦ 2 * (v t₀ y * σ t₀ y)) x := by
    rcases le_or_gt xL xR with hle | hlt
    · rcases hle.eq_or_lt with rfl | hlt'
      · simp
      · rw [intervalIntegral.integral_of_le hlt'.le, intervalIntegral.integral_of_le hlt'.le,
          ← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
        exact MeasureTheory.integral_congr_ae (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
          exact hcongr_pt x (by simpa [uIoo_of_le hlt'.le] using hx))
    · rw [intervalIntegral.integral_symm xR xL, intervalIntegral.integral_symm xR xL]
      congr 1
      rw [intervalIntegral.integral_of_le hlt.le, intervalIntegral.integral_of_le hlt.le,
        ← MeasureTheory.restrict_Ioo_eq_restrict_Ioc]
      exact MeasureTheory.integral_congr_ae (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        exact hcongr_pt x (by simpa [uIoo_of_ge hlt.le] using hx))
  have hflux_ftc : ∫ x in xL..xR, dE t₀ x = 2 * (- σ t₀ xL * v t₀ xL + σ t₀ xR * v t₀ xR) := by
    rw [hcongr, intervalIntegral.integral_deriv_of_contDiffOn_uIcc
      (contDiffOn_const.mul (hv_x.mul hσ_x))]; ring
  have hhalf := hint_deriv.const_mul (1 / 2 : ℝ)
  rw [show (1 / 2 : ℝ) * ∫ x in xL..xR, dE t₀ x = - σ t₀ xL * v t₀ xL + σ t₀ xR * v t₀ xR by
    rw [hflux_ftc]; ring] at hhalf
  exact hhalf

/-- Free-surface 1D energy conservation: when `σ(t₀, xL) = 0` and `σ(t₀, xR) = 0`, the time
derivative of the continuous 1D physical energy vanishes (`HasDerivAt ... 0 t₀`). -/
theorem hasDerivAt_continuousEnergy1D_freeSurface {xL xR t₀ : ℝ} {u : Set ℝ} (hu : IsOpen u)
    (ht₀ : t₀ ∈ u) {ρ β : ℝ → ℝ} (hρ : ContinuousOn ρ [[xL, xR]])
    (hβ : ContinuousOn β [[xL, xR]]) {v σ : ℝ → ℝ → ℝ}
    (hv : ContDiffOn ℝ 1 (Function.uncurry v) (u ×ˢ [[xL, xR]]))
    (hσ : ContDiffOn ℝ 1 (Function.uncurry σ) (u ×ˢ [[xL, xR]]))
    (hv_x : ContDiffOn ℝ 1 (v t₀) [[xL, xR]])
    (hσ_x : ContDiffOn ℝ 1 (σ t₀) [[xL, xR]])
    (hpde : ∀ x ∈ [[xL, xR]], WaveSystem1D ρ β v σ t₀ x)
    (hL : σ t₀ xL = 0) (hR : σ t₀ xR = 0) :
    HasDerivAt (continuousEnergy1D xL xR ρ β v σ) 0 t₀ := by
  simpa [hL, hR] using hasDerivAt_continuousEnergy1D hu ht₀ hρ hβ hv hσ hv_x hσ_x hpde

/-- A real function with zero derivative throughout `Icc t₁ t₂` takes equal values at `t₁` and
`t₂`. -/
theorem is_const_on_Icc_of_hasDerivAt_zero {f : ℝ → ℝ} {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (hf : ∀ t ∈ Icc t₁ t₂, HasDerivAt f 0 t) : f t₂ = f t₁ := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht' ↦ hf t (uIcc_of_le ht ▸ ht')) intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hftc; linarith

/-- Global energy conservation for the 1D wave system under free-surface boundary conditions on
an interval `Icc t₁ t₂`. -/
theorem continuousEnergy1D_const_of_freeSurface {xL xR t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    {u : Set ℝ} (hu : IsOpen u) (hsub : Icc t₁ t₂ ⊆ u)
    {ρ β : ℝ → ℝ} (hρ : ContinuousOn ρ [[xL, xR]]) (hβ : ContinuousOn β [[xL, xR]])
    {v σ : ℝ → ℝ → ℝ}
    (hv : ContDiffOn ℝ 1 (Function.uncurry v) (u ×ˢ [[xL, xR]]))
    (hσ : ContDiffOn ℝ 1 (Function.uncurry σ) (u ×ˢ [[xL, xR]]))
    (hv_x : ∀ t ∈ Icc t₁ t₂, ContDiffOn ℝ 1 (v t) [[xL, xR]])
    (hσ_x : ∀ t ∈ Icc t₁ t₂, ContDiffOn ℝ 1 (σ t) [[xL, xR]])
    (hpde : ∀ t ∈ Icc t₁ t₂, ∀ x ∈ [[xL, xR]], WaveSystem1D ρ β v σ t x)
    (hfs : ∀ t ∈ Icc t₁ t₂, σ t xL = 0 ∧ σ t xR = 0) :
    continuousEnergy1D xL xR ρ β v σ t₂ = continuousEnergy1D xL xR ρ β v σ t₁ :=
  is_const_on_Icc_of_hasDerivAt_zero ht fun t ht' ↦
    hasDerivAt_continuousEnergy1D_freeSurface hu (hsub ht') hρ hβ hv hσ
      (hv_x t ht') (hσ_x t ht') (hpde t ht') (hfs t ht').1 (hfs t ht').2

/-- Non-vacuity witness for the 1D free-surface wave system on `[0, 1]` with `ρ = 1`, `β = 1`:
`v(t, x) = cos (π * x) * cos (π * t)` and `σ(t, x) = - (sin (π * x) * sin (π * t))` satisfy
`WaveSystem1D`, free-surface stress conditions at `x = 0` and `x = 1`, and constant physical
energy across time. -/
theorem waveSystem1D_standingWave_witness (t₁ t₂ : ℝ) (ht : t₁ ≤ t₂) :
    let v : ℝ → ℝ → ℝ := fun t x ↦ Real.cos (Real.pi * x) * Real.cos (Real.pi * t)
    let σ : ℝ → ℝ → ℝ := fun t x ↦ - (Real.sin (Real.pi * x) * Real.sin (Real.pi * t))
    (∀ t x, WaveSystem1D (fun _ ↦ 1) (fun _ ↦ 1) v σ t x) ∧
      (∀ t, σ t 0 = 0 ∧ σ t 1 = 0) ∧
      continuousEnergy1D 0 1 (fun _ ↦ 1) (fun _ ↦ 1) v σ t₂ =
        continuousEnergy1D 0 1 (fun _ ↦ 1) (fun _ ↦ 1) v σ t₁ := by
  intro v σ
  have hpde : ∀ t x, WaveSystem1D (fun _ ↦ 1) (fun _ ↦ 1) v σ t x := fun t x ↦ by
    have hvt : HasDerivAt (fun s ↦ v s x)
        (- Real.pi * Real.cos (Real.pi * x) * Real.sin (Real.pi * t)) t := by
      convert ((Real.hasDerivAt_cos (Real.pi * t)).comp t
        (hasDerivAt_const_mul Real.pi)).const_mul (Real.cos (Real.pi * x)) using 1
      · ext s; simp [v]
      · ring
    have hσx : HasDerivAt (σ t)
        (- (Real.pi * Real.cos (Real.pi * x) * Real.sin (Real.pi * t))) x := by
      convert (((Real.hasDerivAt_sin (Real.pi * x)).comp x
        (hasDerivAt_const_mul Real.pi)).mul_const (Real.sin (Real.pi * t))).neg using 1
      · ext y; simp [σ]
      · ring
    have hσt : HasDerivAt (fun s ↦ σ s x)
        (- (Real.pi * Real.sin (Real.pi * x) * Real.cos (Real.pi * t))) t := by
      convert (((Real.hasDerivAt_sin (Real.pi * t)).comp t
        (hasDerivAt_const_mul Real.pi)).const_mul (Real.sin (Real.pi * x))).neg using 1
      · ext s; simp [σ]
      · ring
    have hvx : HasDerivAt (v t)
        (- Real.pi * Real.sin (Real.pi * x) * Real.cos (Real.pi * t)) x := by
      convert ((Real.hasDerivAt_cos (Real.pi * x)).comp x
        (hasDerivAt_const_mul Real.pi)).mul_const (Real.cos (Real.pi * t)) using 1
      · ext y; simp [v]
      · ring
    exact ⟨by rw [hvt.deriv, hσx.deriv, one_mul]; ring,
      by rw [hσt.deriv, hvx.deriv, one_mul]; ring⟩
  have hfs : ∀ t, σ t 0 = 0 ∧ σ t 1 = 0 := fun t ↦ by simp [σ, Real.sin_zero, Real.sin_pi]
  refine ⟨hpde, hfs, continuousEnergy1D_const_of_freeSurface ht isOpen_univ (subset_univ _)
    continuousOn_const continuousOn_const
    ((ContDiff.cos (contDiff_const.mul contDiff_snd)).mul
      (ContDiff.cos (contDiff_const.mul contDiff_fst))).contDiffOn
    (((ContDiff.sin (contDiff_const.mul contDiff_snd)).mul
      (ContDiff.sin (contDiff_const.mul contDiff_fst))).neg).contDiffOn
    (fun t _ ↦ ((ContDiff.cos (contDiff_const.mul contDiff_id)).mul contDiff_const).contDiffOn)
    (fun t _ ↦
      (((ContDiff.sin (contDiff_const.mul contDiff_id)).mul contDiff_const).neg).contDiffOn)
    (fun t _ x _ ↦ hpde t x) (fun t _ ↦ hfs t)⟩

end ContinuousWave1D

section InterfaceConditions

/-- Elastic interface jump conditions at an interface between `+` and `-` sides with outward
unit normals `nPlus` and `nMinus`: continuity of particle velocity (`v⁺ = v⁻`) and continuity
of normal traction (`σ⁺ n⁺ + σ⁻ n⁻ = 0`). -/
def InterfaceJumpCondition (vPlus vMinus : Fin 3 → ℝ)
    (σPlus σMinus : Matrix (Fin 3) (Fin 3) ℝ) (nPlus nMinus : Fin 3 → ℝ) : Prop :=
  (∀ i : Fin 3, vPlus i = vMinus i) ∧
    (∀ i : Fin 3, (∑ j : Fin 3, σPlus i j * nPlus j) +
      (∑ j : Fin 3, σMinus i j * nMinus j) = 0)

/-- Unfolding lemma for `InterfaceJumpCondition`. -/
theorem interfaceJumpCondition_iff (vPlus vMinus : Fin 3 → ℝ)
    (σPlus σMinus : Matrix (Fin 3) (Fin 3) ℝ) (nPlus nMinus : Fin 3 → ℝ) :
    InterfaceJumpCondition vPlus vMinus σPlus σMinus nPlus nMinus ↔
      (∀ i : Fin 3, vPlus i = vMinus i) ∧
        (∀ i : Fin 3, (∑ j : Fin 3, σPlus i j * nPlus j) +
          (∑ j : Fin 3, σMinus i j * nMinus j) = 0) := Iff.rfl

/-- Horizontal interface reduction: when `n⁺ = ![0, 0, -1]` and `n⁻ = ![0, 0, 1]`,
`InterfaceJumpCondition` is equivalent to continuity of the six solution components
`(v_x, v_y, v_z, σ_{xz}, σ_{yz}, σ_{zz})` (leaving `σ_{xx}, σ_{yy}, σ_{xy}` unconstrained). -/
theorem interfaceJumpCondition_horizontal_iff (vPlus vMinus : Fin 3 → ℝ)
    (σPlus σMinus : Matrix (Fin 3) (Fin 3) ℝ) :
    InterfaceJumpCondition vPlus vMinus σPlus σMinus ![0, 0, -1] ![0, 0, 1] ↔
      vPlus 0 = vMinus 0 ∧ vPlus 1 = vMinus 1 ∧ vPlus 2 = vMinus 2 ∧
        σPlus 0 2 = σMinus 0 2 ∧ σPlus 1 2 = σMinus 1 2 ∧ σPlus 2 2 = σMinus 2 2 := by
  have hm0 : (![0, 0, -1] : Fin 3 → ℝ) 0 = 0 := rfl
  have hm1 : (![0, 0, -1] : Fin 3 → ℝ) 1 = 0 := rfl
  have hm2 : (![0, 0, -1] : Fin 3 → ℝ) 2 = -1 := rfl
  have hp0 : (![0, 0, 1] : Fin 3 → ℝ) 0 = 0 := rfl
  have hp1 : (![0, 0, 1] : Fin 3 → ℝ) 1 = 0 := rfl
  have hp2 : (![0, 0, 1] : Fin 3 → ℝ) 2 = 1 := rfl
  rw [interfaceJumpCondition_iff]
  simp only [Fin.forall_fin_succ, Fin.isValue, IsEmpty.forall_iff, and_true, Fin.sum_univ_three,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hm0, hm1, hm2, hp0, hp1, hp2]
  exact ⟨fun ⟨⟨hv0, hv1, hv2⟩, ha0, ha1, ha2⟩ ↦
      ⟨hv0, hv1, hv2, by linarith, by linarith, by linarith⟩,
    fun ⟨hv0, hv1, hv2, ha0, ha1, ha2⟩ ↦
      ⟨⟨hv0, hv1, hv2⟩, by linarith, by linarith, by linarith⟩⟩

end InterfaceConditions

end Papers.arxiv_2012_13863
