module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravi G. Patel, Indu Manickam, Nathaniel A.
   Trask, Mitchell A. Wood, Myoungkyu Lee, Ignacio Tomas, Eric C. Cyr, "Thermodynamically
   consistent physics-informed neural networks for hyperbolic systems", arXiv:2012.05343,
   https://arxiv.org/abs/2012.05343. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ThermodynamicEntropy
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 1D Euler Equations with Complete Equations of State and Hyperbolicity

Formalization under standard Lean axioms of the complete-EOS 1D compressible Euler equations,
Harten mathematical entropy pair and flux compatibility, strict perspective convexity, thermodynamic
admissibility constraints, acoustic sound speed, and hyperbolicity vs. ellipticity from Section 4
of Patel et al. (`arXiv:2012.05343v1`).

## Main declarations

- `Papers.«arxiv-2012.05343».eulerDensity`, `eulerMomentum`, `eulerTotalEnergy`,
  `eulerVelocity`, `eulerSpecInternalEnergy`, `eulerStateOfPrim`, `eulerEOSTemp`,
  `eulerEOSPressure`, `eulerCompleteFlux`, `eulerMathEntropyEOS`, `eulerMathEntropyFluxEOS`,
  `fderiv_eulerMathEntropyEOS_comp_fderiv_eulerCompleteFlux`, `strictConvexOn_eulerMathEntropyEOS`.
- `Papers.«arxiv-2012.05343».IsThermoAdmissibleAt`, `eosSoundSpeedSq`, `eosSoundSpeedSq_eq`,
  `eosSoundSpeedSq_pos_of_isConvexThermoState`, `eulerFluxJacobian`, `eulerPrimFluxMat`,
  `charpoly_eulerFluxJacobian`, `eulerFluxJacobian_hyperbolic_of_soundSpeedSq_pos`,
  `eulerFluxJacobian_elliptic_of_soundSpeedSq_neg`, `ellipticViolation_witness`.

## Source correspondence

Corresponds to Section 4 (`\label{sec:inv}`) of `main.tex`
(`arXiv:2012.05343v1`):
- `\label{eq:euler}` & Gibbs relations: `eulerCompleteFlux`, `eulerEOSTemp`, `eulerEOSPressure`.
- `\label{eq:eulerEnt}`: `eulerMathEntropyEOS`, `eulerMathEntropyFluxEOS`,
  `fderiv_eulerMathEntropyEOS_comp_fderiv_eulerCompleteFlux`, `strictConvexOn_eulerMathEntropyEOS`.
- `\label{eq:EOSconst}`: `IsThermoAdmissibleAt`, `eosSoundSpeedSq`, `eulerFluxJacobian`,
  `eulerFluxJacobian_hyperbolic_of_soundSpeedSq_pos`,
  `eulerFluxJacobian_elliptic_of_soundSpeedSq_neg`, `ellipticViolation_witness`.

## Formalization notes

See `Papers/arxiv-2012.05343/CompleteEOS.lean` and `README.md` for the Section 4 $\gamma > 0$
vs. $\gamma > 1$ note on the perfect-gas EOS.
-/

@[expose] public section

noncomputable section

open Filter Set Polynomial
open scoped Matrix Topology

namespace Papers.arxiv_2012_05343

/-! ### 1. 1D Compressible Euler Equations with Complete EOS -/

section EulerCompleteEOS

/-- Conservative mass density $\rho = U_0$ of a 1D Euler state $U \in \mathbb{R}^3$. -/
def eulerDensity (U : Fin 3 → ℝ) : ℝ := U 0
lemma eulerDensity_def (U : Fin 3 → ℝ) : eulerDensity U = U 0 := rfl
@[simp, grind =] lemma eulerDensity_apply (ρ M E : ℝ) : eulerDensity ![ρ, M, E] = ρ := rfl
/-- Conservative momentum density $M = U_1$ of a 1D Euler state $U \in \mathbb{R}^3$. -/
def eulerMomentum (U : Fin 3 → ℝ) : ℝ := U 1
lemma eulerMomentum_def (U : Fin 3 → ℝ) : eulerMomentum U = U 1 := rfl
@[simp, grind =] lemma eulerMomentum_apply (ρ M E : ℝ) : eulerMomentum ![ρ, M, E] = M := rfl
/-- Conservative total energy density $E = U_2$ of a 1D Euler state $U \in \mathbb{R}^3$. -/
def eulerTotalEnergy (U : Fin 3 → ℝ) : ℝ := U 2
lemma eulerTotalEnergy_def (U : Fin 3 → ℝ) : eulerTotalEnergy U = U 2 := rfl
@[simp, grind =] lemma eulerTotalEnergy_apply (ρ M E : ℝ) : eulerTotalEnergy ![ρ, M, E] = E := rfl
/-- Fluid velocity $u = M / \rho$ recovered from conservative state $U$. -/
def eulerVelocity (U : Fin 3 → ℝ) : ℝ := U 1 / U 0
lemma eulerVelocity_def (U : Fin 3 → ℝ) : eulerVelocity U = U 1 / U 0 := rfl
@[simp, grind =] lemma eulerVelocity_apply (ρ M E : ℝ) : eulerVelocity ![ρ, M, E] = M / ρ := rfl
/-- Specific internal energy $e = E / \rho - \frac{1}{2}(M / \rho)^2$ recovered from $U$. -/
def eulerSpecInternalEnergy (U : Fin 3 → ℝ) : ℝ := U 2 / U 0 - (1 / 2) * (U 1 / U 0) ^ 2
lemma eulerSpecInternalEnergy_def (U : Fin 3 → ℝ) :
    eulerSpecInternalEnergy U = U 2 / U 0 - (1 / 2) * (U 1 / U 0) ^ 2 := rfl
@[simp, grind =] lemma eulerSpecInternalEnergy_apply (ρ M E : ℝ) :
    eulerSpecInternalEnergy ![ρ, M, E] = E / ρ - (1 / 2) * (M / ρ) ^ 2 := rfl
/-- Total energy identity $E = \rho (e + \frac{1}{2} u^2)$ whenever $\rho = U_0 \ne 0$. -/
theorem eulerTotalEnergy_eq {U : Fin 3 → ℝ} (hρ : U 0 ≠ 0) :
    eulerTotalEnergy U =
      eulerDensity U * (eulerSpecInternalEnergy U + (1 / 2) * eulerVelocity U ^ 2) := by
  rw [eulerTotalEnergy_def, eulerDensity_def, eulerSpecInternalEnergy_def, eulerVelocity_def]
  field_simp [hρ]; ring
/-- Conservative 1D Euler state $(\rho, \rho u, \rho (e + \frac{1}{2} u^2))$ from $(\rho, u, e)$.
-/
def eulerStateOfPrim (ρ u e : ℝ) : Fin 3 → ℝ := ![ρ, ρ * u, ρ * (e + (1 / 2) * u ^ 2)]
lemma eulerStateOfPrim_def (ρ u e : ℝ) :
    eulerStateOfPrim ρ u e = ![ρ, ρ * u, ρ * (e + (1 / 2) * u ^ 2)] := rfl
@[simp, grind =] lemma eulerDensity_eulerStateOfPrim (ρ u e : ℝ) :
    eulerDensity (eulerStateOfPrim ρ u e) = ρ := rfl
@[simp, grind =] lemma eulerMomentum_eulerStateOfPrim (ρ u e : ℝ) :
    eulerMomentum (eulerStateOfPrim ρ u e) = ρ * u := rfl
@[simp, grind =] lemma eulerTotalEnergy_eulerStateOfPrim (ρ u e : ℝ) :
    eulerTotalEnergy (eulerStateOfPrim ρ u e) = ρ * (e + (1 / 2) * u ^ 2) := rfl
@[simp, grind =] theorem eulerVelocity_eulerStateOfPrim {ρ : ℝ} (hρ : ρ ≠ 0) (u e : ℝ) :
    eulerVelocity (eulerStateOfPrim ρ u e) = u := by change (ρ * u) / ρ = u; field_simp [hρ]
@[simp, grind =] theorem eulerSpecInternalEnergy_eulerStateOfPrim {ρ : ℝ} (hρ : ρ ≠ 0)
    (u e : ℝ) : eulerSpecInternalEnergy (eulerStateOfPrim ρ u e) = e := by
  change (ρ * (e + (1 / 2) * u ^ 2)) / ρ - (1 / 2) * ((ρ * u) / ρ) ^ 2 = e; field_simp [hρ]; ring
/-- Gibbs temperature $T(U) = (\partial_e s(\rho, e))^{-1}$ evaluated at conservative state $U$. -/
def eulerEOSTemp (s : ℝ → ℝ → ℝ) (U : Fin 3 → ℝ) : ℝ :=
  Thermodynamics.tempOfEntropy s (U 0) (eulerSpecInternalEnergy U)
lemma eulerEOSTemp_def (s : ℝ → ℝ → ℝ) (U : Fin 3 → ℝ) :
    eulerEOSTemp s U = Thermodynamics.tempOfEntropy s (U 0) (eulerSpecInternalEnergy U) := rfl
/-- Gibbs pressure $p(U) = -\rho^2 \partial_\rho s / \partial_e s$ at conservative state $U$. -/
def eulerEOSPressure (s : ℝ → ℝ → ℝ) (U : Fin 3 → ℝ) : ℝ :=
  Thermodynamics.pressureOfEntropy s (U 0) (eulerSpecInternalEnergy U)
lemma eulerEOSPressure_def (s : ℝ → ℝ → ℝ) (U : Fin 3 → ℝ) :
    eulerEOSPressure s U =
      Thermodynamics.pressureOfEntropy s (U 0) (eulerSpecInternalEnergy U) := rfl
/-- 1D compressible Euler flux $\bm{F}(U) = (M,\; M^2/\rho + p,\; (E + p) M/\rho)$ closed by a
complete EOS specific entropy $s(\rho, e)$. -/
def eulerCompleteFlux (s : ℝ → ℝ → ℝ) (U : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![U 1, U 1 ^ 2 / U 0 + eulerEOSPressure s U, (U 2 + eulerEOSPressure s U) * (U 1 / U 0)]
lemma eulerCompleteFlux_def (s : ℝ → ℝ → ℝ) (U : Fin 3 → ℝ) : eulerCompleteFlux s U =
    ![U 1, U 1 ^ 2 / U 0 + eulerEOSPressure s U, (U 2 + eulerEOSPressure s U) * (U 1 / U 0)] := rfl
@[simp, grind =] lemma eulerCompleteFlux_zero (s : ℝ → ℝ → ℝ) (U : Fin 3 → ℝ) :
    eulerCompleteFlux s U 0 = U 1 := rfl
@[simp, grind =] lemma eulerCompleteFlux_one (s : ℝ → ℝ → ℝ) (U : Fin 3 → ℝ) :
    eulerCompleteFlux s U 1 = U 1 ^ 2 / U 0 + eulerEOSPressure s U := rfl
@[simp, grind =] lemma eulerCompleteFlux_two (s : ℝ → ℝ → ℝ) (U : Fin 3 → ℝ) :
    eulerCompleteFlux s U 2 = (U 2 + eulerEOSPressure s U) * (U 1 / U 0) := rfl
/-- Harten mathematical entropy $\eta(U) = -\rho\, s(\rho, e)$ for complete-EOS Euler. -/
def eulerMathEntropyEOS (s : ℝ → ℝ → ℝ) (U : Fin 3 → ℝ) : ℝ :=
  -U 0 * s (U 0) (eulerSpecInternalEnergy U)
lemma eulerMathEntropyEOS_def (s : ℝ → ℝ → ℝ) (U : Fin 3 → ℝ) :
    eulerMathEntropyEOS s U = -U 0 * s (U 0) (eulerSpecInternalEnergy U) := rfl
/-- Harten mathematical entropy flux $q(U) = -M\, s(\rho, e)$ for complete-EOS Euler. -/
def eulerMathEntropyFluxEOS (s : ℝ → ℝ → ℝ) (U : Fin 3 → ℝ) : ℝ :=
  -U 1 * s (U 0) (eulerSpecInternalEnergy U)
lemma eulerMathEntropyFluxEOS_def (s : ℝ → ℝ → ℝ) (U : Fin 3 → ℝ) :
    eulerMathEntropyFluxEOS s U = -U 1 * s (U 0) (eulerSpecInternalEnergy U) := rfl
/-- Coordinate projection functional $U \mapsto U_i$ on $\mathbb{R}^3$. -/
abbrev eulerProj (i : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i
private lemma hasFDerivAt_proj (i : Fin 3) (U : Fin 3 → ℝ) :
    HasFDerivAt (fun V : Fin 3 → ℝ ↦ V i) (eulerProj i) U := (eulerProj i).hasFDerivAt
private lemma hasFDerivAt_div_fn {f g : (Fin 3 → ℝ) → ℝ} {f' g' : (Fin 3 → ℝ) →L[ℝ] ℝ}
    {U : Fin 3 → ℝ} (hf : HasFDerivAt f f' U) (hg : HasFDerivAt g g' U) (hg0 : g U ≠ 0) :
    HasFDerivAt (fun V ↦ f V / g V) ((g U)⁻¹ • f' + (-f U / g U ^ 2) • g') U := by
  refine (hf.mul ((hasDerivAt_inv hg0).comp_hasFDerivAt U hg)).congr_fderiv
    (ContinuousLinearMap.ext fun W ↦ ?_)
  simp [div_eq_mul_inv]; ring

/-- Fréchet derivative of velocity $U \mapsto U_1 / U_0$ at any state with $U_0 \ne 0$. -/
theorem hasFDerivAt_eulerVelocity {U : Fin 3 → ℝ} (hρ : U 0 ≠ 0) :
    HasFDerivAt eulerVelocity ((-U 1 / U 0 ^ 2) • eulerProj 0 + (1 / U 0) • eulerProj 1) U := by
  refine (hasFDerivAt_div_fn (hasFDerivAt_proj 1 U) (hasFDerivAt_proj 0 U) hρ).congr_fderiv
    (ContinuousLinearMap.ext fun W ↦ ?_)
  simp [eulerProj]; field_simp [hρ]; ring

/-- Fréchet derivative of specific internal energy $U \mapsto e(U)$ at $U_0 \ne 0$. -/
theorem hasFDerivAt_eulerSpecInternalEnergy {U : Fin 3 → ℝ} (hρ : U 0 ≠ 0) :
    HasFDerivAt eulerSpecInternalEnergy
      (((1 / 2 * eulerVelocity U ^ 2 - eulerSpecInternalEnergy U) / U 0) • eulerProj 0 +
        (-eulerVelocity U / U 0) • eulerProj 1 + (1 / U 0) • eulerProj 2) U := by
  have hdiv := hasFDerivAt_div_fn (hasFDerivAt_proj 2 U) (hasFDerivAt_proj 0 U) hρ
  have hke := ((hasDerivAt_pow 2 (eulerVelocity U)).comp_hasFDerivAt U
    (hasFDerivAt_eulerVelocity hρ)).const_mul (1 / 2)
  refine (hdiv.sub hke).congr_fderiv (ContinuousLinearMap.ext fun W ↦ ?_)
  simp [eulerProj, eulerSpecInternalEnergy_def, eulerVelocity_def]; field_simp [hρ]; ring

/-- Gradient linear functional $\nabla_U \eta(U)$ of Harten's entropy $\eta = -\rho s$. -/
def eulerEntropyGradCLM (s : ℝ → ℝ → ℝ) (U : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  let ρ := U 0; let u := eulerVelocity U; let e := eulerSpecInternalEnergy U
  (-s ρ e - ρ * Thermodynamics.sRho s ρ e +
      (e - 1 / 2 * u ^ 2) * Thermodynamics.sE s ρ e) • eulerProj 0 +
    (u * Thermodynamics.sE s ρ e) • eulerProj 1 + (-Thermodynamics.sE s ρ e) • eulerProj 2

lemma eulerEntropyGradCLM_def (s : ℝ → ℝ → ℝ) (U : Fin 3 → ℝ) :
    eulerEntropyGradCLM s U =
      let ρ := U 0; let u := eulerVelocity U; let e := eulerSpecInternalEnergy U
      (-s ρ e - ρ * Thermodynamics.sRho s ρ e +
          (e - 1 / 2 * u ^ 2) * Thermodynamics.sE s ρ e) • eulerProj 0 +
        (u * Thermodynamics.sE s ρ e) • eulerProj 1 +
        (-Thermodynamics.sE s ρ e) • eulerProj 2 := rfl

/-- Fréchet derivative of Harten's entropy $\eta(U) = -\rho s(\rho, e)$ at $U_0 \ne 0$. -/
theorem hasFDerivAt_eulerMathEntropyEOS {s : ℝ → ℝ → ℝ} {U : Fin 3 → ℝ} (hρ : U 0 ≠ 0)
    (hs : DifferentiableAt ℝ (Function.uncurry s) (U 0, eulerSpecInternalEnergy U)) :
    HasFDerivAt (eulerMathEntropyEOS s) (eulerEntropyGradCLM s U) U := by
  have hscomp := Thermodynamics.hasFDerivAt_comp_space hs (hasFDerivAt_proj 0 U)
    (hasFDerivAt_eulerSpecInternalEnergy hρ)
  refine (((hasFDerivAt_proj 0 U).neg).mul hscomp).congr_fderiv (ContinuousLinearMap.ext fun W ↦ ?_)
  simp [eulerEntropyGradCLM, eulerProj, eulerVelocity_def]; field_simp [hρ]; ring

/-- Gradient linear functional $\nabla_U q(U)$ of Harten's entropy flux $q = -M s$. -/
def eulerEntropyFluxGradCLM (s : ℝ → ℝ → ℝ) (U : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  let ρ := U 0; let u := eulerVelocity U; let e := eulerSpecInternalEnergy U
  (-ρ * u * Thermodynamics.sRho s ρ e +
      u * (e - 1 / 2 * u ^ 2) * Thermodynamics.sE s ρ e) • eulerProj 0 +
    (-s ρ e + u ^ 2 * Thermodynamics.sE s ρ e) • eulerProj 1 +
    (-u * Thermodynamics.sE s ρ e) • eulerProj 2

lemma eulerEntropyFluxGradCLM_def (s : ℝ → ℝ → ℝ) (U : Fin 3 → ℝ) :
    eulerEntropyFluxGradCLM s U =
      let ρ := U 0; let u := eulerVelocity U; let e := eulerSpecInternalEnergy U
      (-ρ * u * Thermodynamics.sRho s ρ e +
          u * (e - 1 / 2 * u ^ 2) * Thermodynamics.sE s ρ e) • eulerProj 0 +
        (-s ρ e + u ^ 2 * Thermodynamics.sE s ρ e) • eulerProj 1 +
        (-u * Thermodynamics.sE s ρ e) • eulerProj 2 := rfl

/-- Fréchet derivative of Harten's entropy flux $q(U) = -M s(\rho, e)$ at $U_0 \ne 0$. -/
theorem hasFDerivAt_eulerMathEntropyFluxEOS {s : ℝ → ℝ → ℝ} {U : Fin 3 → ℝ} (hρ : U 0 ≠ 0)
    (hs : DifferentiableAt ℝ (Function.uncurry s) (U 0, eulerSpecInternalEnergy U)) :
    HasFDerivAt (eulerMathEntropyFluxEOS s) (eulerEntropyFluxGradCLM s U) U := by
  have hscomp := Thermodynamics.hasFDerivAt_comp_space hs (hasFDerivAt_proj 0 U)
    (hasFDerivAt_eulerSpecInternalEnergy hρ)
  refine (((hasFDerivAt_proj 1 U).neg).mul hscomp).congr_fderiv (ContinuousLinearMap.ext fun W ↦ ?_)
  simp [eulerEntropyFluxGradCLM, eulerProj, eulerVelocity_def]; field_simp [hρ]; ring

/-- Fréchet differentiability of the Gibbs pressure $U \mapsto p(U)$ at $U_0 \ne 0$. -/
theorem differentiableAt_eulerEOSPressure {s : ℝ → ℝ → ℝ} {U : Fin 3 → ℝ} (hρ : U 0 ≠ 0)
    (hs : ContDiffAt ℝ 2 (Function.uncurry s) (U 0, eulerSpecInternalEnergy U))
    (hsE : Thermodynamics.sE s (U 0) (eulerSpecInternalEnergy U) ≠ 0) :
    DifferentiableAt ℝ (eulerEOSPressure s) U := by
  have h0 := (hasFDerivAt_proj 0 U).differentiableAt
  have hsr := (Thermodynamics.hasFDerivAt_sRho_comp_space hs (hasFDerivAt_proj 0 U)
    (hasFDerivAt_eulerSpecInternalEnergy hρ)).differentiableAt
  have hse := (Thermodynamics.hasFDerivAt_sE_comp_space hs (hasFDerivAt_proj 0 U)
    (hasFDerivAt_eulerSpecInternalEnergy hρ)).differentiableAt
  change DifferentiableAt ℝ (fun V : Fin 3 → ℝ ↦
    -(V 0 ^ 2 * Thermodynamics.sRho s (V 0) (eulerSpecInternalEnergy V)) *
      (Thermodynamics.sE s (V 0) (eulerSpecInternalEnergy V))⁻¹) U
  exact (((h0.pow 2).fun_mul hsr).fun_neg).fun_mul (hse.fun_inv hsE)

private lemma hasFDerivAt_eulerCompleteFlux_of_pressure {s : ℝ → ℝ → ℝ} {U : Fin 3 → ℝ}
    (hρ : U 0 ≠ 0) {p' : (Fin 3 → ℝ) →L[ℝ] ℝ} (hp : HasFDerivAt (eulerEOSPressure s) p' U) :
    HasFDerivAt (eulerCompleteFlux s)
      (ContinuousLinearMap.pi fun i : Fin 3 ↦ match i with
        | 0 => eulerProj 1
        | 1 => (-U 1 ^ 2 / U 0 ^ 2) • eulerProj 0 + (2 * U 1 / U 0) • eulerProj 1 + p'
        | 2 => (-(U 2 + eulerEOSPressure s U) * U 1 / U 0 ^ 2) • eulerProj 0 +
            ((U 2 + eulerEOSPressure s U) / U 0) • eulerProj 1 +
            (U 1 / U 0) • eulerProj 2 + (U 1 / U 0) • p') U := by
  have hF1 : HasFDerivAt (fun V : Fin 3 → ℝ ↦ eulerCompleteFlux s V 1)
      ((-U 1 ^ 2 / U 0 ^ 2) • eulerProj 0 + (2 * U 1 / U 0) • eulerProj 1 + p') U := by
    have hdiv := hasFDerivAt_div_fn ((hasFDerivAt_proj 1 U).pow 2) (hasFDerivAt_proj 0 U) hρ
    refine (hdiv.add hp).congr_fderiv (ContinuousLinearMap.ext fun W ↦ ?_)
    simp [eulerProj]; field_simp [hρ]; ring
  have hF2 : HasFDerivAt (fun V : Fin 3 → ℝ ↦ eulerCompleteFlux s V 2)
      ((-(U 2 + eulerEOSPressure s U) * U 1 / U 0 ^ 2) • eulerProj 0 +
        ((U 2 + eulerEOSPressure s U) / U 0) • eulerProj 1 +
        (U 1 / U 0) • eulerProj 2 + (U 1 / U 0) • p') U := by
    have hmul := ((hasFDerivAt_proj 2 U).add hp).mul (hasFDerivAt_eulerVelocity hρ)
    refine hmul.congr_fderiv (ContinuousLinearMap.ext fun W ↦ ?_)
    simp [eulerProj, eulerVelocity_def]; field_simp [hρ]; ring
  refine hasFDerivAt_pi.mpr fun i ↦ ?_; fin_cases i
  · exact hasFDerivAt_proj 1 U
  · exact hF1
  · exact hF2

/-- **Exact Entropy-Flux Compatibility Theorem (Harten 1998)**:
at any state $U$ with $\rho = U_0 \ne 0$, $s$ $C^2$ at $(\rho, e)$, and $\partial_e s \ne 0$,
$\nabla_U \eta(U) \circ \nabla_U \bm{F}(U) = \nabla_U q(U)$. -/
theorem fderiv_eulerMathEntropyEOS_comp_fderiv_eulerCompleteFlux {s : ℝ → ℝ → ℝ} {U : Fin 3 → ℝ}
    (hρ : U 0 ≠ 0) (hs : ContDiffAt ℝ 2 (Function.uncurry s) (U 0, eulerSpecInternalEnergy U))
    (hsE : Thermodynamics.sE s (U 0) (eulerSpecInternalEnergy U) ≠ 0) :
    (fderiv ℝ (eulerMathEntropyEOS s) U).comp (fderiv ℝ (eulerCompleteFlux s) U) =
      fderiv ℝ (eulerMathEntropyFluxEOS s) U := by
  have hs1 := hs.differentiableAt (by norm_num)
  have hη := hasFDerivAt_eulerMathEntropyEOS hρ hs1
  have hq := hasFDerivAt_eulerMathEntropyFluxEOS hρ hs1
  have hF := hasFDerivAt_eulerCompleteFlux_of_pressure hρ
    (differentiableAt_eulerEOSPressure hρ hs hsE).hasFDerivAt
  rw [hη.fderiv, hF.fderiv, hq.fderiv]; ext W
  have hgibbs := Thermodynamics.pressure_mul_sE_add_sq_mul_sRho hsE
  rw [← eulerEOSPressure_def, eulerSpecInternalEnergy_def] at hgibbs
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.pi_apply, eulerEntropyGradCLM,
    eulerEntropyFluxGradCLM, eulerProj, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, eulerVelocity_def, eulerSpecInternalEnergy_def]
  set dp := fderiv ℝ (eulerEOSPressure s) U W; set p := eulerEOSPressure s U
  set sE0 := Thermodynamics.sE s (U 0) (U 2 / U 0 - 1 / 2 * (U 1 / U 0) ^ 2)
  set sR0 := Thermodynamics.sRho s (U 0) (U 2 / U 0 - 1 / 2 * (U 1 / U 0) ^ 2)
  have hsE0 : sE0 ≠ 0 := hsE
  rw [show p = -(U 0 ^ 2 * sR0) / sE0 from eq_div_of_mul_eq hsE0 (by linarith)]
  field_simp [hρ, hsE0]; ring

/-- Pointwise evaluation form of the exact entropy-flux compatibility identity. -/
theorem fderiv_eulerMathEntropyEOS_fderiv_eulerCompleteFlux_apply {s : ℝ → ℝ → ℝ}
    {U : Fin 3 → ℝ} (hρ : U 0 ≠ 0)
    (hs : ContDiffAt ℝ 2 (Function.uncurry s) (U 0, eulerSpecInternalEnergy U))
    (hsE : Thermodynamics.sE s (U 0) (eulerSpecInternalEnergy U) ≠ 0) (W : Fin 3 → ℝ) :
    fderiv ℝ (eulerMathEntropyEOS s) U (fderiv ℝ (eulerCompleteFlux s) U W) =
      fderiv ℝ (eulerMathEntropyFluxEOS s) U W :=
  DFunLike.congr_fun (fderiv_eulerMathEntropyEOS_comp_fderiv_eulerCompleteFlux hρ hs hsE) W

private lemma internalEnergy_convexity_diff {a b : ℝ} {U₁ U₂ : Fin 3 → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hρ₁ : 0 < U₁ 0) (hρ₂ : 0 < U₂ 0) :
    (a • U₁ + b • U₂) 0 * eulerSpecInternalEnergy (a • U₁ + b • U₂) -
        (a * (U₁ 0 * eulerSpecInternalEnergy U₁) + b * (U₂ 0 * eulerSpecInternalEnergy U₂)) =
      (a * b) / (2 * U₁ 0 * U₂ 0 * (a * U₁ 0 + b * U₂ 0)) *
        (U₂ 0 * U₁ 1 - U₁ 0 * U₂ 1) ^ 2 := by
  have hρ : 0 < a * U₁ 0 + b * U₂ 0 := by positivity
  simp only [eulerSpecInternalEnergy_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [hρ₁.ne', hρ₂.ne', hρ.ne']; ring

/-- Concavity of volumetric internal energy $\rho e(U)$ on positive-density states. -/
theorem eulerSpecInternalEnergy_convex_ineq {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {U₁ U₂ : Fin 3 → ℝ} (hρ₁ : 0 < U₁ 0) (hρ₂ : 0 < U₂ 0) :
    a * (U₁ 0 * eulerSpecInternalEnergy U₁) + b * (U₂ 0 * eulerSpecInternalEnergy U₂) ≤
      (a • U₁ + b • U₂) 0 * eulerSpecInternalEnergy (a • U₁ + b • U₂) := by
  have hdiff := internalEnergy_convexity_diff ha hb hρ₁ hρ₂
  have hnonneg : 0 ≤ (a * b) / (2 * U₁ 0 * U₂ 0 * (a * U₁ 0 + b * U₂ 0)) *
      (U₂ 0 * U₁ 1 - U₁ 0 * U₂ 1) ^ 2 := by positivity
  linarith

/-- Strict concavity of volumetric internal energy $\rho e(U)$ when $\rho_2 M_1 \ne \rho_1 M_2$. -/
theorem eulerSpecInternalEnergy_strict_convex_ineq {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {U₁ U₂ : Fin 3 → ℝ} (hρ₁ : 0 < U₁ 0) (hρ₂ : 0 < U₂ 0)
    (hvel : U₂ 0 * U₁ 1 ≠ U₁ 0 * U₂ 1) :
    a * (U₁ 0 * eulerSpecInternalEnergy U₁) + b * (U₂ 0 * eulerSpecInternalEnergy U₂) <
      (a • U₁ + b • U₂) 0 * eulerSpecInternalEnergy (a • U₁ + b • U₂) := by
  have hdiff := internalEnergy_convexity_diff ha hb hρ₁ hρ₂
  have hsq : 0 < (U₂ 0 * U₁ 1 - U₁ 0 * U₂ 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hvel)
  have hpos : 0 < (a * b) / (2 * U₁ 0 * U₂ 0 * (a * U₁ 0 + b * U₂ 0)) *
      (U₂ 0 * U₁ 1 - U₁ 0 * U₂ 1) ^ 2 := by positivity
  linarith

private lemma negEntropyInvVol_strictAntiOn_vertical {s : ℝ → ℝ → ℝ} {V : Set (ℝ × ℝ)}
    (hVconv : Convex ℝ V) (hVstate : ∀ q ∈ V, Thermodynamics.IsConvexThermoState s q.1⁻¹ q.2)
    {τ e₁ e₂ : ℝ} (hq₁ : (τ, e₁) ∈ V) (hq₂ : (τ, e₂) ∈ V) (hlt : e₁ < e₂) :
    Thermodynamics.negEntropyInvVol s (τ, e₂) < Thermodynamics.negEntropyInvVol s (τ, e₁) := by
  have hsAnti :
      StrictAntiOn (fun t : ℝ ↦ Thermodynamics.negEntropyInvVol s (τ, t)) (Icc e₁ e₂) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc e₁ e₂) ?_ ?_
    · intro t ht; obtain ⟨u, v, hu, hv, huv, rfl⟩ := Icc_subset_segment ht
      have htV : (τ, u * e₁ + v * e₂) ∈ V := by
        simpa [smul_eq_mul, show u * τ + v * τ = τ by rw [← add_mul, huv, one_mul]] using
          hVconv hq₁ hq₂ hu hv huv
      have hcd := (hVstate (τ, u * e₁ + v * e₂) htV).2.1.differentiableAt (by norm_num)
      exact ((hcd.continuousAt.comp
        (continuousAt_const.prodMk continuousAt_id)).neg).continuousWithinAt
    · intro t ht; rw [interior_Icc] at ht
      obtain ⟨u, v, hu, hv, huv, rfl⟩ := Icc_subset_segment ⟨ht.1.le, ht.2.le⟩
      have htV : (τ, u * e₁ + v * e₂) ∈ V := by
        simpa [smul_eq_mul, show u * τ + v * τ = τ by rw [← add_mul, huv, one_mul]] using
          hVconv hq₁ hq₂ hu hv huv
      have hst := hVstate _ htV
      have hfd := (Thermodynamics.hasFDerivAt_uncurry
        (hst.2.1.differentiableAt (by norm_num))).comp_hasDerivAt (u * e₁ + v * e₂)
        (HasDerivAt.prodMk (hasDerivAt_const _ τ⁻¹) (hasDerivAt_id' _))
      have hd : HasDerivAt (fun w : ℝ ↦ Thermodynamics.negEntropyInvVol s (τ, w))
          (-Thermodynamics.sE s τ⁻¹ (u * e₁ + v * e₂)) (u * e₁ + v * e₂) := by
        change HasDerivAt (fun w : ℝ ↦ -s τ⁻¹ w) _ _
        convert hfd.fun_neg using 2 <;> [rfl; simp [add_apply, smul_apply, smul_eq_mul]]
      simpa [smul_eq_mul, hd.deriv] using neg_neg_of_pos hst.2.2.1
  exact hsAnti ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt

/-- **Perspective Strict Convexity of Harten's Mathematical Entropy**:
if $S \subseteq \{U \in \mathbb{R}^3 \mid U_0 > 0\}$ is convex and $U \mapsto (U_0^{-1}, e(U))$
maps $S$ into an open convex set $V \subseteq (0, \infty) \times \mathbb{R}$ satisfying
`Thermodynamics.IsConvexThermoState`, then `eulerMathEntropyEOS s` is strictly convex on $S$. -/
theorem strictConvexOn_eulerMathEntropyEOS {s : ℝ → ℝ → ℝ} {S : Set (Fin 3 → ℝ)}
    {V : Set (ℝ × ℝ)} (hSconv : Convex ℝ S) (hVopen : IsOpen V) (hVconv : Convex ℝ V)
    (hSρ : ∀ U ∈ S, 0 < U 0) (hVτ : ∀ q ∈ V, 0 < q.1)
    (hSV : ∀ U ∈ S, ((U 0)⁻¹, eulerSpecInternalEnergy U) ∈ V)
    (hVstate : ∀ q ∈ V, Thermodynamics.IsConvexThermoState s q.1⁻¹ q.2) :
    StrictConvexOn ℝ S (eulerMathEntropyEOS s) := by
  have hsc_inv : StrictConvexOn ℝ V (Thermodynamics.negEntropyInvVol s) :=
    Thermodynamics.strictConvexOn_negEntropyInvVol_of_open_convex hVopen hVconv hVτ
      (fun q hq ↦ (hVstate q hq).2.1) (fun q hq ↦ (hVstate q hq).2.2.2.1)
      (fun q hq ↦ (hVstate q hq).2.2.2.2.1) (fun q hq ↦ (hVstate q hq).2.2.2.2.2)
  refine ⟨hSconv, fun U₁ hU₁ U₂ hU₂ hne a b ha hb hab ↦ ?_⟩
  have hρ₁ : 0 < U₁ 0 := hSρ U₁ hU₁; have hρ₂ : 0 < U₂ 0 := hSρ U₂ hU₂
  set U := a • U₁ + b • U₂
  have hUS : U ∈ S := hSconv hU₁ hU₂ ha.le hb.le hab
  have hρ : 0 < U 0 := hSρ U hUS
  have hρ_eq : U 0 = a * U₁ 0 + b * U₂ 0 := by simp [U, smul_eq_mul]
  set l₁ := a * U₁ 0 / U 0; set l₂ := b * U₂ 0 / U 0
  have hl₁ : 0 < l₁ := by positivity
  have hl₂ : 0 < l₂ := by positivity
  have hl : l₁ + l₂ = 1 := by simp only [l₁, l₂]; rw [← add_div, ← hρ_eq, div_self hρ.ne']
  set q₁ : ℝ × ℝ := ((U₁ 0)⁻¹, eulerSpecInternalEnergy U₁)
  set q₂ : ℝ × ℝ := ((U₂ 0)⁻¹, eulerSpecInternalEnergy U₂)
  set qU : ℝ × ℝ := ((U 0)⁻¹, eulerSpecInternalEnergy U)
  set qmid : ℝ × ℝ := l₁ • q₁ + l₂ • q₂
  have hq₁V : q₁ ∈ V := hSV U₁ hU₁; have hq₂V : q₂ ∈ V := hSV U₂ hU₂
  have hqUV : qU ∈ V := hSV U hUS
  have hqmid_fst : qmid.1 = qU.1 := by
    simp only [qmid, qU, q₁, q₂, Prod.fst_add, Prod.smul_fst, smul_eq_mul, l₁, l₂]
    field_simp [hρ₁.ne', hρ₂.ne', hρ.ne']; linarith [hab]
  have hqmid_snd : qmid.2 = (a * (U₁ 0 * eulerSpecInternalEnergy U₁) +
      b * (U₂ 0 * eulerSpecInternalEnergy U₂)) / U 0 := by
    simp only [qmid, q₁, q₂, Prod.snd_add, Prod.smul_snd, smul_eq_mul, l₁, l₂]; ring
  have hqmidV : qmid ∈ V := hVconv hq₁V hq₂V hl₁.le hl₂.le hl
  have he_le : qmid.2 ≤ qU.2 := by
    rw [hqmid_snd, div_le_iff₀ hρ]
    simpa [U, qU, mul_comm (eulerSpecInternalEnergy (a • U₁ + b • U₂)) (a * U₁ 0 + b * U₂ 0)]
      using eulerSpecInternalEnergy_convex_ineq ha hb hρ₁ hρ₂
  have hη_eq : ∀ V₀ : Fin 3 → ℝ, eulerMathEntropyEOS s V₀ =
      V₀ 0 * Thermodynamics.negEntropyInvVol s ((V₀ 0)⁻¹, eulerSpecInternalEnergy V₀) := fun V₀ ↦ by
    rw [eulerMathEntropyEOS_def, Thermodynamics.negEntropyInvVol_def, inv_inv]; ring
  have hstep1 : Thermodynamics.negEntropyInvVol s qU ≤ Thermodynamics.negEntropyInvVol s qmid := by
    rcases he_le.eq_or_lt with h_eq | h_lt
    · rw [Prod.ext hqmid_fst.symm h_eq.symm]
    · have hqU_eq : qU = (qmid.1, qU.2) := Prod.ext hqmid_fst.symm rfl
      rw [hqU_eq]
      exact (negEntropyInvVol_strictAntiOn_vertical hVconv hVstate hqmidV
        (hqU_eq ▸ hqUV) h_lt).le
  have hstep2 : Thermodynamics.negEntropyInvVol s qmid ≤
      l₁ * Thermodynamics.negEntropyInvVol s q₁ + l₂ * Thermodynamics.negEntropyInvVol s q₂ := by
    rcases eq_or_ne q₁ q₂ with hq_eq | hq_ne
    · rw [show qmid = q₁ by simp [qmid, ← hq_eq, ← add_smul, hl], ← hq_eq, ← add_mul, hl, one_mul]
    · exact (hsc_inv.2 hq₁V hq₂V hq_ne hl₁ hl₂ hl).le
  have hstrict : Thermodynamics.negEntropyInvVol s qU <
      l₁ * Thermodynamics.negEntropyInvVol s q₁ + l₂ * Thermodynamics.negEntropyInvVol s q₂ := by
    by_cases hq_ne : q₁ ≠ q₂
    · exact lt_of_le_of_lt hstep1 (hsc_inv.2 hq₁V hq₂V hq_ne hl₁ hl₂ hl)
    · push Not at hq_ne
      have hρ_eq12 : U₁ 0 = U₂ 0 := inv_injective (congrArg Prod.fst hq_ne)
      have he_eq12 : eulerSpecInternalEnergy U₁ = eulerSpecInternalEnergy U₂ :=
        congrArg Prod.snd hq_ne
      have hvel : U₂ 0 * U₁ 1 ≠ U₁ 0 * U₂ 1 := fun hvm ↦ by
        have hM_eq : U₁ 1 = U₂ 1 := mul_left_cancel₀ hρ₁.ne' (by rwa [← hρ_eq12] at hvm)
        have hE_eq : U₁ 2 = U₂ 2 := by
          have hE1 := eulerTotalEnergy_eq hρ₁.ne'; have hE2 := eulerTotalEnergy_eq hρ₂.ne'
          simp only [eulerTotalEnergy_def, eulerDensity_def, eulerVelocity_def] at hE1 hE2
          rw [hE1, hE2, hρ_eq12, hM_eq, he_eq12]
        exact hne (funext fun i ↦ by fin_cases i <;> assumption)
      have he_lt : qmid.2 < qU.2 := by
        rw [hqmid_snd, div_lt_iff₀ hρ]
        simpa [U, qU, mul_comm (eulerSpecInternalEnergy (a • U₁ + b • U₂)) (a * U₁ 0 + b * U₂ 0)]
          using eulerSpecInternalEnergy_strict_convex_ineq ha hb hρ₁ hρ₂ hvel
      have hqU_eq : qU = (qmid.1, qU.2) := Prod.ext hqmid_fst.symm rfl
      have hlt_q : Thermodynamics.negEntropyInvVol s qU <
          Thermodynamics.negEntropyInvVol s qmid := by
        rw [hqU_eq]
        exact negEntropyInvVol_strictAntiOn_vertical hVconv hVstate hqmidV (hqU_eq ▸ hqUV) he_lt
      exact lt_of_lt_of_le hlt_q hstep2
  have hmul := mul_lt_mul_of_pos_left hstrict hρ
  rw [hη_eq U, hη_eq U₁, hη_eq U₂]
  have hrhs : U 0 * (l₁ * Thermodynamics.negEntropyInvVol s q₁ +
      l₂ * Thermodynamics.negEntropyInvVol s q₂) =
      a * (U₁ 0 * Thermodynamics.negEntropyInvVol s q₁) +
        b * (U₂ 0 * Thermodynamics.negEntropyInvVol s q₂) := by
    simp only [l₁, l₂]; field_simp [hρ.ne']
  simpa [smul_eq_mul, qU, q₁, q₂, hrhs] using hmul

/-- Open convex physical state space
$\{U \in \mathbb{R}^3 \mid \rho > 0 \text{ and } e(U) > 0\}$. -/
def eulerPosDomain : Set (Fin 3 → ℝ) := {U | 0 < U 0 ∧ 0 < eulerSpecInternalEnergy U}
lemma eulerPosDomain_def :
    eulerPosDomain = {U : Fin 3 → ℝ | 0 < U 0 ∧ 0 < eulerSpecInternalEnergy U} := rfl
@[simp, grind =] lemma mem_eulerPosDomain_iff {U : Fin 3 → ℝ} :
    U ∈ eulerPosDomain ↔ 0 < U 0 ∧ 0 < eulerSpecInternalEnergy U := Iff.rfl

/-- `eulerPosDomain` is open in $\mathbb{R}^3$. -/
theorem isOpen_eulerPosDomain : IsOpen eulerPosDomain := by
  have h1 : IsOpen {U : Fin 3 → ℝ | 0 < U 0} := isOpen_lt continuous_const (continuous_apply 0)
  have hcont : ContinuousOn eulerSpecInternalEnergy {U : Fin 3 → ℝ | 0 < U 0} := fun U hU ↦
    (((continuous_apply 2).continuousAt.div (continuous_apply 0).continuousAt hU.ne').sub
      (continuousAt_const.mul (((continuous_apply 1).continuousAt.div
        (continuous_apply 0).continuousAt hU.ne').pow 2))).continuousWithinAt
  have heq : eulerPosDomain = {U : Fin 3 → ℝ | 0 < U 0} ∩ eulerSpecInternalEnergy ⁻¹' Ioi 0 := by
    ext U; simp
  rw [heq]; exact hcont.isOpen_inter_preimage h1 isOpen_Ioi

/-- `eulerPosDomain` is convex in $\mathbb{R}^3$. -/
theorem convex_eulerPosDomain : Convex ℝ eulerPosDomain := by
  intro U₁ hU₁ U₂ hU₂ a b ha hb hab
  rcases ha.eq_or_lt with rfl | ha'
  · simpa [show b = 1 by linarith] using hU₂
  · rcases hb.eq_or_lt with rfl | hb'
    · simpa [show a = 1 by linarith] using hU₁
    · have hρ : 0 < (a • U₁ + b • U₂) 0 := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_pos (mul_pos ha' hU₁.1) (mul_pos hb' hU₂.1)
      have hpos : 0 < a * (U₁ 0 * eulerSpecInternalEnergy U₁) +
          b * (U₂ 0 * eulerSpecInternalEnergy U₂) :=
        add_pos (mul_pos ha' (mul_pos hU₁.1 hU₁.2)) (mul_pos hb' (mul_pos hU₂.1 hU₂.2))
      exact ⟨hρ, pos_of_mul_pos_right
        (hpos.trans_le (eulerSpecInternalEnergy_convex_ineq ha' hb' hU₁.1 hU₂.1)) hρ.le⟩

/-- Strict convexity of `eulerMathEntropyEOS s` on `eulerPosDomain` for any EOS satisfying
`Thermodynamics.IsConvexThermoState` on $(0, \infty)^2$. -/
theorem strictConvexOn_eulerMathEntropyEOS_of_Ioi {s : ℝ → ℝ → ℝ}
    (hs : ∀ ρ e : ℝ, 0 < ρ → 0 < e → Thermodynamics.IsConvexThermoState s ρ e) :
    StrictConvexOn ℝ eulerPosDomain (eulerMathEntropyEOS s) :=
  strictConvexOn_eulerMathEntropyEOS convex_eulerPosDomain
    (isOpen_Ioi.prod isOpen_Ioi) ((convex_Ioi 0).prod (convex_Ioi 0))
    (fun _ hU ↦ hU.1) (fun _ hq ↦ hq.1)
    (fun _ hU ↦ ⟨inv_pos.mpr hU.1, hU.2⟩) (fun _ hq ↦ hs _ _ (inv_pos.mpr hq.1) hq.2)

end EulerCompleteEOS

/-! ### 2. Thermodynamic Admissibility Constraints, Sound Speed, and Hyperbolicity -/

section AdmissibilityAndHyperbolicity

/-- Thermodynamic admissibility constraints on a complete EOS $s(\rho, e)$:
$\partial_e s > 0$, $\partial_e^2 s \le 0$, and $\partial_\rho(\rho^2 \partial_\rho s) < 0$. -/
def IsThermoAdmissibleAt (s : ℝ → ℝ → ℝ) (ρ e : ℝ) : Prop :=
  0 < Thermodynamics.sE s ρ e ∧ Thermodynamics.sEE s ρ e ≤ 0 ∧
    deriv (fun r ↦ r ^ 2 * Thermodynamics.sRho s r e) ρ < 0

@[simp, grind =] theorem isThermoAdmissibleAt_iff (s : ℝ → ℝ → ℝ) (ρ e : ℝ) :
    IsThermoAdmissibleAt s ρ e ↔ 0 < Thermodynamics.sE s ρ e ∧ Thermodynamics.sEE s ρ e ≤ 0 ∧
      deriv (fun r ↦ r ^ 2 * Thermodynamics.sRho s r e) ρ < 0 := Iff.rfl

/-- At any $C^2$ point of $s$, `IsThermoAdmissibleAt` agrees with the convexity coefficients
`entropyConvexC ≤ 0` and `entropyConvexA < 0`. -/
theorem isThermoAdmissibleAt_iff_convexCoeff {s : ℝ → ℝ → ℝ} {ρ e : ℝ}
    (hs : ContDiffAt ℝ 2 (Function.uncurry s) (ρ, e)) :
    IsThermoAdmissibleAt s ρ e ↔
      0 < Thermodynamics.sE s ρ e ∧ Thermodynamics.entropyConvexC s ρ e ≤ 0 ∧
        Thermodynamics.entropyConvexA s ρ e < 0 := by
  rw [isThermoAdmissibleAt_iff, Thermodynamics.entropyConvexC_def,
    Thermodynamics.entropyConvexA_eq_deriv hs]

/-- Every `Thermodynamics.IsConvexThermoState` satisfies `IsThermoAdmissibleAt`. -/
theorem isThermoAdmissibleAt_of_isConvexThermoState {s : ℝ → ℝ → ℝ} {ρ e : ℝ}
    (hs : Thermodynamics.IsConvexThermoState s ρ e) : IsThermoAdmissibleAt s ρ e := by
  rw [isThermoAdmissibleAt_iff_convexCoeff hs.2.1]; exact ⟨hs.2.2.1, hs.2.2.2.2.1.le, hs.2.2.2.1⟩

/-- When mixed derivative `sRhoE s ρ e = 0`, `IsThermoAdmissibleAt` together with `0 < ρ`, $C^2$
regularity, and strict `sEE < 0` yields full `IsConvexThermoState`. -/
theorem isConvexThermoState_of_isThermoAdmissibleAt_of_sRhoE_eq_zero {s : ℝ → ℝ → ℝ} {ρ e : ℝ}
    (hρ : 0 < ρ) (hcd : ContDiffAt ℝ 2 (Function.uncurry s) (ρ, e))
    (hB : Thermodynamics.sRhoE s ρ e = 0) (hadm : IsThermoAdmissibleAt s ρ e)
    (hEE : Thermodynamics.sEE s ρ e < 0) :
    Thermodynamics.IsConvexThermoState s ρ e := by
  rw [isThermoAdmissibleAt_iff_convexCoeff hcd] at hadm
  refine ⟨hρ, hcd, hadm.1, hadm.2.2, hEE, ?_⟩
  rw [Thermodynamics.entropyConvexDet_def, Thermodynamics.entropyConvexB_def, hB, mul_zero,
    zero_pow two_ne_zero, sub_zero]
  exact mul_pos_of_neg_of_neg hadm.2.2 hEE

/-- Isentropic squared sound speed
$c^2 = (\partial_\rho p)_e + (p / \rho^2)(\partial_e p)_\rho = (\partial_\rho p)_s$. -/
def eosSoundSpeedSq (s : ℝ → ℝ → ℝ) (ρ e : ℝ) : ℝ :=
  deriv (fun r ↦ Thermodynamics.pressureOfEntropy s r e) ρ +
    (Thermodynamics.pressureOfEntropy s ρ e / ρ ^ 2) *
      deriv (fun u ↦ Thermodynamics.pressureOfEntropy s ρ u) e
lemma eosSoundSpeedSq_def (s : ℝ → ℝ → ℝ) (ρ e : ℝ) :
    eosSoundSpeedSq s ρ e =
      deriv (fun r ↦ Thermodynamics.pressureOfEntropy s r e) ρ +
        (Thermodynamics.pressureOfEntropy s ρ e / ρ ^ 2) *
          deriv (fun u ↦ Thermodynamics.pressureOfEntropy s ρ u) e := rfl

private lemma hasDerivAt_sRho_rho {s : ℝ → ℝ → ℝ} {ρ e : ℝ}
    (hs : ContDiffAt ℝ 2 (Function.uncurry s) (ρ, e)) :
    HasDerivAt (fun r ↦ Thermodynamics.sRho s r e) (Thermodynamics.sRhoRho s ρ e) ρ := by
  refine ((Thermodynamics.hasFDerivAt_sRho hs).comp_hasDerivAt ρ
    (HasDerivAt.prodMk (hasDerivAt_id' ρ) (hasDerivAt_const ρ e))).congr_deriv ?_
  simp [add_apply, smul_apply, smul_eq_mul]
private lemma hasDerivAt_sE_rho {s : ℝ → ℝ → ℝ} {ρ e : ℝ}
    (hs : ContDiffAt ℝ 2 (Function.uncurry s) (ρ, e)) :
    HasDerivAt (fun r ↦ Thermodynamics.sE s r e) (Thermodynamics.sRhoE s ρ e) ρ := by
  refine ((Thermodynamics.hasFDerivAt_sE hs).comp_hasDerivAt ρ
    (HasDerivAt.prodMk (hasDerivAt_id' ρ) (hasDerivAt_const ρ e))).congr_deriv ?_
  simp [add_apply, smul_apply, smul_eq_mul]
private lemma hasDerivAt_sRho_e {s : ℝ → ℝ → ℝ} {ρ e : ℝ}
    (hs : ContDiffAt ℝ 2 (Function.uncurry s) (ρ, e)) :
    HasDerivAt (fun u ↦ Thermodynamics.sRho s ρ u) (Thermodynamics.sRhoE s ρ e) e := by
  refine ((Thermodynamics.hasFDerivAt_sRho hs).comp_hasDerivAt e
    (HasDerivAt.prodMk (hasDerivAt_const e ρ) (hasDerivAt_id' e))).congr_deriv ?_
  simp [add_apply, smul_apply, smul_eq_mul]
private lemma hasDerivAt_sE_e {s : ℝ → ℝ → ℝ} {ρ e : ℝ}
    (hs : ContDiffAt ℝ 2 (Function.uncurry s) (ρ, e)) :
    HasDerivAt (fun u ↦ Thermodynamics.sE s ρ u) (Thermodynamics.sEE s ρ e) e := by
  refine ((Thermodynamics.hasFDerivAt_sE hs).comp_hasDerivAt e
    (HasDerivAt.prodMk (hasDerivAt_const e ρ) (hasDerivAt_id' e))).congr_deriv ?_
  simp [add_apply, smul_apply, smul_eq_mul]
private lemma hasDerivAt_pressure_rho {s : ℝ → ℝ → ℝ} {ρ e : ℝ}
    (hs : ContDiffAt ℝ 2 (Function.uncurry s) (ρ, e)) (hsE : Thermodynamics.sE s ρ e ≠ 0) :
    HasDerivAt (fun r ↦ Thermodynamics.pressureOfEntropy s r e)
      (-(Thermodynamics.entropyConvexA s ρ e * Thermodynamics.sE s ρ e -
          ρ * Thermodynamics.sRho s ρ e * Thermodynamics.entropyConvexB s ρ e) /
        Thermodynamics.sE s ρ e ^ 2) ρ := by
  refine ((((hasDerivAt_pow 2 ρ).fun_mul (hasDerivAt_sRho_rho hs)).fun_neg).fun_div
    (hasDerivAt_sE_rho hs) hsE).congr_deriv ?_
  rw [Thermodynamics.entropyConvexA_def, Thermodynamics.entropyConvexB_def]; field_simp [hsE]; ring
private lemma hasDerivAt_pressure_e {s : ℝ → ℝ → ℝ} {ρ e : ℝ}
    (hs : ContDiffAt ℝ 2 (Function.uncurry s) (ρ, e)) (hsE : Thermodynamics.sE s ρ e ≠ 0) :
    HasDerivAt (fun u ↦ Thermodynamics.pressureOfEntropy s ρ u)
      (-(ρ * Thermodynamics.entropyConvexB s ρ e * Thermodynamics.sE s ρ e -
          ρ ^ 2 * Thermodynamics.sRho s ρ e * Thermodynamics.entropyConvexC s ρ e) /
        Thermodynamics.sE s ρ e ^ 2) e := by
  refine ((((hasDerivAt_const e (ρ ^ 2)).fun_mul (hasDerivAt_sRho_e hs)).fun_neg).fun_div
    (hasDerivAt_sE_e hs) hsE).congr_deriv ?_
  rw [Thermodynamics.entropyConvexB_def, Thermodynamics.entropyConvexC_def]; field_simp [hsE]; ring

/-- Exact quadratic-form formula for `eosSoundSpeedSq` at any $C^2$ point with $\rho \ne 0$ and
$s_e \ne 0$. -/
theorem eosSoundSpeedSq_eq {s : ℝ → ℝ → ℝ} {ρ e : ℝ}
    (hs : ContDiffAt ℝ 2 (Function.uncurry s) (ρ, e)) (hsE : Thermodynamics.sE s ρ e ≠ 0) :
    eosSoundSpeedSq s ρ e =
      -(Thermodynamics.entropyConvexA s ρ e * Thermodynamics.sE s ρ e ^ 2 -
          2 * ρ * Thermodynamics.sRho s ρ e * Thermodynamics.sE s ρ e *
            Thermodynamics.entropyConvexB s ρ e +
          ρ ^ 2 * Thermodynamics.sRho s ρ e ^ 2 * Thermodynamics.entropyConvexC s ρ e) /
        Thermodynamics.sE s ρ e ^ 3 := by
  rw [eosSoundSpeedSq_def, (hasDerivAt_pressure_rho hs hsE).deriv,
    (hasDerivAt_pressure_e hs hsE).deriv, Thermodynamics.pressureOfEntropy_def]
  by_cases hρ : ρ = 0
  · subst hρ; simp [Thermodynamics.entropyConvexA_def, Thermodynamics.entropyConvexB_def]
  · field_simp [hρ, hsE]; ring

/-- Exact identity relating `eosSoundSpeedSq` to `Thermodynamics.specificHeatCp` and
`Thermodynamics.entropyConvexDet`. -/
theorem eosSoundSpeedSq_eq_specificHeatCp_mul_det {s : ℝ → ℝ → ℝ} {ρ e : ℝ}
    (hs : ContDiffAt ℝ 2 (Function.uncurry s) (ρ, e)) (hsE : Thermodynamics.sE s ρ e ≠ 0)
    (hdet : Thermodynamics.entropyConvexDet s ρ e ≠ 0) :
    eosSoundSpeedSq s ρ e =
      Thermodynamics.specificHeatCp s ρ e * Thermodynamics.entropyConvexDet s ρ e /
        Thermodynamics.sE s ρ e ^ 3 := by
  rw [eosSoundSpeedSq_eq hs hsE, Thermodynamics.specificHeatCp_def]; field_simp [hdet, hsE]

/-- Strict positivity of `eosSoundSpeedSq` at any convex thermodynamic state. -/
theorem eosSoundSpeedSq_pos_of_isConvexThermoState {s : ℝ → ℝ → ℝ} {ρ e : ℝ}
    (hs : Thermodynamics.IsConvexThermoState s ρ e) : 0 < eosSoundSpeedSq s ρ e := by
  rw [eosSoundSpeedSq_eq_specificHeatCp_mul_det hs.2.1 hs.2.2.1.ne' hs.2.2.2.2.2.ne']
  exact div_pos (mul_pos (Thermodynamics.specificHeatCp_pos hs) hs.2.2.2.2.2) (pow_pos hs.2.2.1 3)

/-- Strict positivity of `eosSoundSpeedSq` at any admissible state with $s_{\rho e} = 0$. -/
theorem eosSoundSpeedSq_pos_of_isThermoAdmissibleAt_of_sRhoE_eq_zero {s : ℝ → ℝ → ℝ} {ρ e : ℝ}
    (hcd : ContDiffAt ℝ 2 (Function.uncurry s) (ρ, e))
    (hB : Thermodynamics.sRhoE s ρ e = 0) (hadm : IsThermoAdmissibleAt s ρ e) :
    0 < eosSoundSpeedSq s ρ e := by
  rw [isThermoAdmissibleAt_iff_convexCoeff hcd] at hadm
  rw [eosSoundSpeedSq_eq hcd hadm.1.ne', Thermodynamics.entropyConvexB_def, hB, mul_zero]
  have h1 : 0 < -Thermodynamics.entropyConvexA s ρ e * Thermodynamics.sE s ρ e ^ 2 :=
    mul_pos (neg_pos.mpr hadm.2.2) (sq_pos_of_pos hadm.1)
  have h2 : 0 ≤ -(ρ ^ 2 * Thermodynamics.sRho s ρ e ^ 2 * Thermodynamics.entropyConvexC s ρ e) :=
    neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) hadm.2.1)
  exact div_pos (by linarith) (pow_pos hadm.1 3)

/-- Conservative $3 \times 3$ 1D Euler flux Jacobian matrix $J_{\mathrm{Euler}}(s, U)$. -/
def eulerFluxJacobian (s : ℝ → ℝ → ℝ) (U : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let ρ := U 0; let u := eulerVelocity U; let e := eulerSpecInternalEnergy U
  let p := eulerEOSPressure s U
  let pρ := deriv (fun r ↦ Thermodynamics.pressureOfEntropy s r e) ρ
  let pe := deriv (fun v ↦ Thermodynamics.pressureOfEntropy s ρ v) e
  let H := (U 2 + p) / ρ
  Matrix.of ![![0, 1, 0],
    ![-u ^ 2 + pρ + (pe / ρ) * ((1 / 2) * u ^ 2 - e), 2 * u - u * pe / ρ, pe / ρ],
    ![u * (-H + pρ + (pe / ρ) * ((1 / 2) * u ^ 2 - e)), H - u ^ 2 * pe / ρ, u * (1 + pe / ρ)]]
lemma eulerFluxJacobian_def (s : ℝ → ℝ → ℝ) (U : Fin 3 → ℝ) :
    eulerFluxJacobian s U = let ρ := U 0; let u := eulerVelocity U
      let e := eulerSpecInternalEnergy U; let p := eulerEOSPressure s U
      let pρ := deriv (fun r ↦ Thermodynamics.pressureOfEntropy s r e) ρ
      let pe := deriv (fun v ↦ Thermodynamics.pressureOfEntropy s ρ v) e
      let H := (U 2 + p) / ρ
      Matrix.of ![![0, 1, 0],
        ![-u ^ 2 + pρ + (pe / ρ) * ((1 / 2) * u ^ 2 - e), 2 * u - u * pe / ρ, pe / ρ],
        ![u * (-H + pρ + (pe / ρ) * ((1 / 2) * u ^ 2 - e)), H - u ^ 2 * pe / ρ,
          u * (1 + pe / ρ)]] := rfl

/-- Primitive $(\rho, u, e)$ 1D Euler flux Jacobian matrix $A_{\mathrm{prim}}$. -/
def eulerPrimFluxMat (s : ℝ → ℝ → ℝ) (ρ u e : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let p := Thermodynamics.pressureOfEntropy s ρ e
  let pρ := deriv (fun r ↦ Thermodynamics.pressureOfEntropy s r e) ρ
  let pe := deriv (fun v ↦ Thermodynamics.pressureOfEntropy s ρ v) e
  Matrix.of ![![u, ρ, 0], ![pρ / ρ, u, pe / ρ], ![0, p / ρ, u]]
lemma eulerPrimFluxMat_def (s : ℝ → ℝ → ℝ) (ρ u e : ℝ) :
    eulerPrimFluxMat s ρ u e = Matrix.of ![![u, ρ, 0],
      ![deriv (fun r ↦ Thermodynamics.pressureOfEntropy s r e) ρ / ρ, u,
        deriv (fun v ↦ Thermodynamics.pressureOfEntropy s ρ v) e / ρ],
      ![0, Thermodynamics.pressureOfEntropy s ρ e / ρ, u]] := rfl

/-- Change-of-variables Jacobian $P = \partial (\rho, M, E) / \partial (\rho, u, e)$. -/
def eulerPrimToConsMat (U : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let ρ := U 0; let u := eulerVelocity U; let e := eulerSpecInternalEnergy U
  Matrix.of ![![1, 0, 0], ![u, ρ, 0], ![e + (1 / 2) * u ^ 2, ρ * u, ρ]]
lemma eulerPrimToConsMat_def (U : Fin 3 → ℝ) :
    eulerPrimToConsMat U = Matrix.of ![![1, 0, 0], ![eulerVelocity U, U 0, 0],
      ![eulerSpecInternalEnergy U + (1 / 2) * eulerVelocity U ^ 2,
        U 0 * eulerVelocity U, U 0]] := rfl

/-- Determinant of `eulerPrimToConsMat U` is $\rho^2$. -/
theorem eulerPrimToConsMat_det (U : Fin 3 → ℝ) : (eulerPrimToConsMat U).det = U 0 ^ 2 := by
  rw [eulerPrimToConsMat_def, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]; ring

/-- Fréchet derivative of `eulerCompleteFlux s` equals left-multiplication by
`eulerFluxJacobian`. -/
theorem fderiv_eulerCompleteFlux_apply {s : ℝ → ℝ → ℝ} {U : Fin 3 → ℝ} (hρ : U 0 ≠ 0)
    (hs : ContDiffAt ℝ 2 (Function.uncurry s) (U 0, eulerSpecInternalEnergy U))
    (hsE : Thermodynamics.sE s (U 0) (eulerSpecInternalEnergy U) ≠ 0) (W : Fin 3 → ℝ) :
    fderiv ℝ (eulerCompleteFlux s) U W = eulerFluxJacobian s U *ᵥ W := by
  have hp_diff : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ Thermodynamics.pressureOfEntropy s q.1 q.2)
      (U 0, eulerSpecInternalEnergy U) := by
    have h1 : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ q.1 ^ 2) (U 0, eulerSpecInternalEnergy U) :=
      (differentiableAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).pow 2
    change DifferentiableAt ℝ (fun q : ℝ × ℝ ↦
      -(q.1 ^ 2 * Thermodynamics.sRho s q.1 q.2) * (Thermodynamics.sE s q.1 q.2)⁻¹) _
    exact ((h1.fun_mul (Thermodynamics.hasFDerivAt_sRho hs).differentiableAt).fun_neg).fun_mul
      ((Thermodynamics.hasFDerivAt_sE hs).differentiableAt.fun_inv hsE)
  have hp_fderiv : HasFDerivAt (fun q : ℝ × ℝ ↦ Thermodynamics.pressureOfEntropy s q.1 q.2)
      (deriv (fun r ↦ Thermodynamics.pressureOfEntropy s r (eulerSpecInternalEnergy U)) (U 0) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        deriv (fun v ↦ Thermodynamics.pressureOfEntropy s (U 0) v) (eulerSpecInternalEnergy U) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) (U 0, eulerSpecInternalEnergy U) := by
    have hdr : deriv (fun r ↦ Thermodynamics.pressureOfEntropy s r (eulerSpecInternalEnergy U))
        (U 0) = fderiv ℝ (fun q : ℝ × ℝ ↦ Thermodynamics.pressureOfEntropy s q.1 q.2)
          (U 0, eulerSpecInternalEnergy U) (1, 0) := by
      convert (hp_diff.hasFDerivAt.comp_hasDerivAt (U 0)
        (HasDerivAt.prodMk (hasDerivAt_id' (U 0))
          (hasDerivAt_const _ (eulerSpecInternalEnergy U)))).deriv; rfl
    have hde : deriv (fun v ↦ Thermodynamics.pressureOfEntropy s (U 0) v)
        (eulerSpecInternalEnergy U) =
        fderiv ℝ (fun q : ℝ × ℝ ↦ Thermodynamics.pressureOfEntropy s q.1 q.2)
          (U 0, eulerSpecInternalEnergy U) (0, 1) := by
      convert (hp_diff.hasFDerivAt.comp_hasDerivAt (eulerSpecInternalEnergy U)
        (HasDerivAt.prodMk (hasDerivAt_const _ (U 0)) (hasDerivAt_id' _))).deriv; rfl
    refine hp_diff.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    have hv : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hv, map_add, map_smul, map_smul, ← hdr, ← hde]
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]; ring
  have hp : HasFDerivAt (eulerEOSPressure s)
      (deriv (fun r ↦ Thermodynamics.pressureOfEntropy s r (eulerSpecInternalEnergy U)) (U 0) •
          eulerProj 0 +
        deriv (fun v ↦ Thermodynamics.pressureOfEntropy s (U 0) v) (eulerSpecInternalEnergy U) •
          (((1 / 2 * eulerVelocity U ^ 2 - eulerSpecInternalEnergy U) / U 0) • eulerProj 0 +
            (-eulerVelocity U / U 0) • eulerProj 1 + (1 / U 0) • eulerProj 2)) U := by
    refine (hp_fderiv.comp U ((hasFDerivAt_proj 0 U).prodMk
      (hasFDerivAt_eulerSpecInternalEnergy hρ))).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp [eulerProj]
  rw [(hasFDerivAt_eulerCompleteFlux_of_pressure hρ hp).fderiv]; ext i
  fin_cases i <;>
    simp [eulerProj, eulerFluxJacobian_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      eulerVelocity_def, eulerEOSPressure_def] <;> field_simp [hρ] <;> ring

/-- Similarity relation $J_{\mathrm{Euler}}(s, U)\, P = P\, A_{\mathrm{prim}}$ for $\rho \ne 0$. -/
theorem eulerFluxJacobian_mul_eulerPrimToConsMat {s : ℝ → ℝ → ℝ} {U : Fin 3 → ℝ} (hρ : U 0 ≠ 0) :
    eulerFluxJacobian s U * eulerPrimToConsMat U =
      eulerPrimToConsMat U *
        eulerPrimFluxMat s (U 0) (eulerVelocity U) (eulerSpecInternalEnergy U) := by
  ext i j; rw [eulerFluxJacobian_def, eulerPrimToConsMat_def, eulerPrimFluxMat_def]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, eulerVelocity_def,
      eulerSpecInternalEnergy_def, eulerEOSPressure_def] <;> field_simp [hρ] <;> ring

/-- Characteristic polynomial of `eulerPrimFluxMat`: $(X - u)\bigl((X - u)^2 - c^2\bigr)$. -/
theorem charpoly_eulerPrimFluxMat (s : ℝ → ℝ → ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (u e : ℝ) :
    (eulerPrimFluxMat s ρ u e).charpoly =
      (X - C u) * ((X - C u) ^ 2 - C (eosSoundSpeedSq s ρ e)) := by
  rw [Matrix.charpoly, eulerPrimFluxMat_def, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, ne_eq, Fin.reduceEq,
    not_false_eq_true, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, C_0, neg_zero,
    zero_mul, mul_zero, sub_zero, add_zero, neg_mul, mul_neg, neg_neg]
  have h1 : C (deriv (fun v ↦ Thermodynamics.pressureOfEntropy s ρ v) e / ρ) *
      C (Thermodynamics.pressureOfEntropy s ρ e / ρ) =
      C ((Thermodynamics.pressureOfEntropy s ρ e / ρ ^ 2) *
        deriv (fun v ↦ Thermodynamics.pressureOfEntropy s ρ v) e) := by
    rw [← map_mul]; congr 1; field_simp [hρ]
  have h2 : C ρ * C (deriv (fun r ↦ Thermodynamics.pressureOfEntropy s r e) ρ / ρ) =
      C (deriv (fun r ↦ Thermodynamics.pressureOfEntropy s r e) ρ) := by
    rw [← map_mul]; congr 1; field_simp [hρ]
  rw [mul_assoc (X - C u) (C _) (C _), h1, h2, eosSoundSpeedSq_def, map_add]; ring

/-- Characteristic polynomial of `eulerFluxJacobian s U` at any state with $U_0 \ne 0$. -/
theorem charpoly_eulerFluxJacobian (s : ℝ → ℝ → ℝ) {U : Fin 3 → ℝ} (hρ : U 0 ≠ 0) :
    (eulerFluxJacobian s U).charpoly =
      (X - C (eulerVelocity U)) *
        ((X - C (eulerVelocity U)) ^ 2 -
          C (eosSoundSpeedSq s (U 0) (eulerSpecInternalEnergy U))) := by
  have hdet : (eulerPrimToConsMat U).det ≠ 0 := by
    rw [eulerPrimToConsMat_det]; exact pow_ne_zero 2 hρ
  rw [Matrix.charpoly_eq_of_mul_eq_mul hdet (eulerFluxJacobian_mul_eulerPrimToConsMat hρ),
    charpoly_eulerPrimFluxMat s hρ]

/-- **Strict Hyperbolicity Theorem**: whenever $U_0 \ne 0$ and $c^2 > 0$,
$J_{\mathrm{Euler}}(s, U)$ has three strictly ordered real eigenvalues $u - c < u < u + c$ and a
linearly independent basis of three real eigenvectors in $\mathbb{R}^3$. -/
theorem eulerFluxJacobian_hyperbolic_of_soundSpeedSq_pos {s : ℝ → ℝ → ℝ} {U : Fin 3 → ℝ}
    (hρ : U 0 ≠ 0) (hc2 : 0 < eosSoundSpeedSq s (U 0) (eulerSpecInternalEnergy U)) :
    let u := eulerVelocity U
    let c := Real.sqrt (eosSoundSpeedSq s (U 0) (eulerSpecInternalEnergy U))
    (u - c < u ∧ u < u + c) ∧
      ((eulerFluxJacobian s U).charpoly.IsRoot (u - c) ∧
        (eulerFluxJacobian s U).charpoly.IsRoot u ∧
        (eulerFluxJacobian s U).charpoly.IsRoot (u + c)) ∧
      ∃ w₁ w₂ w₃ : Fin 3 → ℝ,
        eulerFluxJacobian s U *ᵥ w₁ = (u - c) • w₁ ∧
        eulerFluxJacobian s U *ᵥ w₂ = u • w₂ ∧
        eulerFluxJacobian s U *ᵥ w₃ = (u + c) • w₃ ∧
        LinearIndependent ℝ ![w₁, w₂, w₃] := by
  intro u c
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hc2
  have hc_sq : c ^ 2 = eosSoundSpeedSq s (U 0) (eulerSpecInternalEnergy U) := Real.sq_sqrt hc2.le
  refine ⟨⟨by linarith, by linarith⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [Polynomial.IsRoot, charpoly_eulerFluxJacobian s hρ]; simp [u, ← hc_sq]
  · rw [Polynomial.IsRoot, charpoly_eulerFluxJacobian s hρ]; simp [u]
  · rw [Polynomial.IsRoot, charpoly_eulerFluxJacobian s hρ]; simp [u, ← hc_sq]
  set ρ := U 0; set e := eulerSpecInternalEnergy U
  set p := Thermodynamics.pressureOfEntropy s ρ e
  set pρ := deriv (fun r ↦ Thermodynamics.pressureOfEntropy s r e) ρ
  set pe := deriv (fun v ↦ Thermodynamics.pressureOfEntropy s ρ v) e
  let P := eulerPrimToConsMat U
  let v₁ : Fin 3 → ℝ := ![ρ ^ 2, -ρ * c, p]
  let v₂ : Fin 3 → ℝ := ![-pe, 0, pρ]
  let v₃ : Fin 3 → ℝ := ![ρ ^ 2, ρ * c, p]
  have hpush : ∀ (v : Fin 3 → ℝ) (lam : ℝ), eulerPrimFluxMat s ρ u e *ᵥ v = lam • v →
      eulerFluxJacobian s U *ᵥ (P *ᵥ v) = lam • (P *ᵥ v) := fun v lam hlam ↦ by
    calc eulerFluxJacobian s U *ᵥ (P *ᵥ v)
        = (eulerFluxJacobian s U * P) *ᵥ v := Matrix.mulVec_mulVec v (eulerFluxJacobian s U) P
      _ = P *ᵥ (eulerPrimFluxMat s ρ u e *ᵥ v) := by
          rw [eulerFluxJacobian_mul_eulerPrimToConsMat hρ, Matrix.mulVec_mulVec]
      _ = lam • (P *ᵥ v) := by rw [hlam, Matrix.mulVec_smul]
  have hv₁ : eulerPrimFluxMat s ρ u e *ᵥ v₁ = (u - c) • v₁ := by
    ext i; fin_cases i
    · suffices u * ρ ^ 2 + ρ * (-ρ * c) + 0 * p = (u - c) * ρ ^ 2 by
        simpa [eulerPrimFluxMat_def, v₁, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring
    · suffices pρ / ρ * ρ ^ 2 + u * (-ρ * c) + pe / ρ * p = (u - c) * (-ρ * c) by
        simpa [eulerPrimFluxMat_def, v₁, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      have hid : pρ / ρ * ρ ^ 2 + u * (-ρ * c) + pe / ρ * p =
          ρ * (pρ + p / ρ ^ 2 * pe) - u * ρ * c := by field_simp [hρ]; ring
      rw [hid, show pρ + p / ρ ^ 2 * pe = c ^ 2 by rw [hc_sq, eosSoundSpeedSq_def]]; ring
    · suffices 0 * ρ ^ 2 + p / ρ * (-ρ * c) + u * p = (u - c) * p by
        simpa [eulerPrimFluxMat_def, v₁, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      field_simp [hρ]; ring
  have hv₂ : eulerPrimFluxMat s ρ u e *ᵥ v₂ = u • v₂ := by
    ext i; fin_cases i
    · simp [eulerPrimFluxMat_def, v₂, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · suffices pρ / ρ * (-pe) + u * 0 + pe / ρ * pρ = u * 0 by
        simpa [eulerPrimFluxMat_def, v₂, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      field_simp [hρ]; ring
    · simp [eulerPrimFluxMat_def, v₂, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hv₃ : eulerPrimFluxMat s ρ u e *ᵥ v₃ = (u + c) • v₃ := by
    ext i; fin_cases i
    · suffices u * ρ ^ 2 + ρ * (ρ * c) + 0 * p = (u + c) * ρ ^ 2 by
        simpa [eulerPrimFluxMat_def, v₃, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring
    · suffices pρ / ρ * ρ ^ 2 + u * (ρ * c) + pe / ρ * p = (u + c) * (ρ * c) by
        simpa [eulerPrimFluxMat_def, v₃, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      have hid : pρ / ρ * ρ ^ 2 + u * (ρ * c) + pe / ρ * p =
          ρ * (pρ + p / ρ ^ 2 * pe) + u * ρ * c := by field_simp [hρ]; ring
      rw [hid, show pρ + p / ρ ^ 2 * pe = c ^ 2 by rw [hc_sq, eosSoundSpeedSq_def]]; ring
    · suffices 0 * ρ ^ 2 + p / ρ * (ρ * c) + u * p = (u + c) * p by
        simpa [eulerPrimFluxMat_def, v₃, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      field_simp [hρ]; ring
  refine ⟨P *ᵥ v₁, P *ᵥ v₂, P *ᵥ v₃, hpush v₁ (u - c) hv₁, hpush v₂ u hv₂, hpush v₃ (u + c) hv₃,
      ?_⟩
  let V : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![v₁, v₂, v₃]
  have hVdet : V.det ≠ 0 := by
    have hdet : V.det = -2 * ρ ^ 3 * c * (pρ + p / ρ ^ 2 * pe) := by
      rw [Matrix.det_fin_three]
      simp only [V, v₁, v₂, v₃, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      field_simp [hρ]; ring
    rw [hdet, show pρ + p / ρ ^ 2 * pe = c ^ 2 by rw [hc_sq, eosSoundSpeedSq_def]]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hρ)) hc_pos.ne')
      (pow_ne_zero 2 hc_pos.ne')
  have hPV_det : (V * Pᵀ).det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_transpose, eulerPrimToConsMat_det]
    exact mul_ne_zero hVdet (pow_ne_zero 2 hρ)
  convert Matrix.linearIndependent_rows_of_det_ne_zero hPV_det using 1; ext i k
  fin_cases i <;>
    simp [V, P, Matrix.mulVec, Matrix.vecMul, dotProduct, Fin.sum_univ_three] <;> ring

/-- **Elliptic / Non-Hyperbolic Regime Theorem**: whenever $U_0 \ne 0$ and $c^2 < 0$, the real
characteristic polynomial has $u$ as its unique real root, while over $\mathbb{C}$ it has strictly
non-real eigenvalues $u \pm i \sqrt{-c^2}$ (purely imaginary when $u = 0$). -/
theorem eulerFluxJacobian_elliptic_of_soundSpeedSq_neg {s : ℝ → ℝ → ℝ} {U : Fin 3 → ℝ}
    (hρ : U 0 ≠ 0) (hc2 : eosSoundSpeedSq s (U 0) (eulerSpecInternalEnergy U) < 0) :
    (∀ r : ℝ, (eulerFluxJacobian s U).charpoly.IsRoot r → r = eulerVelocity U) ∧
      let uC : ℂ := eulerVelocity U
      let cC : ℂ := Complex.I * Real.sqrt (-eosSoundSpeedSq s (U 0) (eulerSpecInternalEnergy U))
      (uC + cC).im ≠ 0 ∧ (uC - cC).im ≠ 0 ∧
        ((eulerFluxJacobian s U).map (algebraMap ℝ ℂ)).charpoly.IsRoot (uC + cC) ∧
        ((eulerFluxJacobian s U).map (algebraMap ℝ ℂ)).charpoly.IsRoot (uC - cC) := by
  refine ⟨fun r hr ↦ ?_, ?_⟩
  · rw [Polynomial.IsRoot, charpoly_eulerFluxJacobian s hρ] at hr
    simp only [eval_mul, eval_sub, eval_X, eval_C, eval_pow] at hr
    rcases mul_eq_zero.mp hr with h1 | h2
    · exact sub_eq_zero.mp h1
    · exfalso; have hsq : 0 ≤ (r - eulerVelocity U) ^ 2 := sq_nonneg _; linarith
  · intro uC cC
    have hsqrt_pos : 0 < Real.sqrt (-eosSoundSpeedSq s (U 0) (eulerSpecInternalEnergy U)) :=
      Real.sqrt_pos.mpr (neg_pos.mpr hc2)
    have hcsq : cC ^ 2 = ((eosSoundSpeedSq s (U 0) (eulerSpecInternalEnergy U) : ℝ) : ℂ) := by
      calc cC ^ 2 = Complex.I ^ 2 *
          ((Real.sqrt (-eosSoundSpeedSq s (U 0) (eulerSpecInternalEnergy U)) : ℝ) : ℂ) ^ 2 :=
            mul_pow _ _ 2
        _ = -1 * ((-eosSoundSpeedSq s (U 0) (eulerSpecInternalEnergy U) : ℝ) : ℂ) := by
            rw [Complex.I_sq]; norm_cast; rw [Real.sq_sqrt (neg_pos.mpr hc2).le]
        _ = _ := by push_cast; ring
    have hmap : ((eulerFluxJacobian s U).map (algebraMap ℝ ℂ)).charpoly =
        (X - C uC) * ((X - C uC) ^ 2 -
          C ((eosSoundSpeedSq s (U 0) (eulerSpecInternalEnergy U) : ℝ) : ℂ)) := by
      rw [Matrix.charpoly_map, charpoly_eulerFluxJacobian s hρ]; simp [uC]
    exact ⟨by simp [uC, cC, hsqrt_pos.ne'], by simp [uC, cC, hsqrt_pos.ne'],
      by rw [Polynomial.IsRoot, hmap]; simp [hcsq],
      by rw [Polynomial.IsRoot, hmap]; simp [hcsq]⟩

/-- Separable logarithmic partial-derivative formula on $(0, \infty)^2$. -/
lemma separable_log_partials {s : ℝ → ℝ → ℝ} {a b : ℝ}
    (hsep : ∀ r > 0, ∀ u > 0, s r u = a * Real.log r + b * Real.log u)
    {ρ e : ℝ} (hρ : 0 < ρ) (he : 0 < e) :
    ContDiffAt ℝ 2 (Function.uncurry s) (ρ, e) ∧
      Thermodynamics.sRho s ρ e = a * ρ⁻¹ ∧ Thermodynamics.sE s ρ e = b * e⁻¹ ∧
      Thermodynamics.sRhoE s ρ e = 0 ∧ Thermodynamics.sEE s ρ e = -b / e ^ 2 ∧
      deriv (fun r ↦ r ^ 2 * Thermodynamics.sRho s r e) ρ = a := by
  have hev : Function.uncurry s =ᶠ[𝓝 (ρ, e)]
      fun q : ℝ × ℝ ↦ a * Real.log q.1 + b * Real.log q.2 := by
    filter_upwards [(isOpen_Ioi.preimage continuous_fst).mem_nhds hρ,
      (isOpen_Ioi.preimage continuous_snd).mem_nhds he] with q hq1 hq2
    exact hsep q.1 hq1 q.2 hq2
  have hcd : ContDiffAt ℝ 2 (Function.uncurry s) (ρ, e) :=
    ((contDiffAt_const.mul (contDiffAt_fst.log hρ.ne')).add
      (contDiffAt_const.mul (contDiffAt_snd.log he.ne'))).congr_of_eventuallyEq hev
  have hsRho_fn : ∀ r > 0, ∀ u > 0, Thermodynamics.sRho s r u = a * r⁻¹ := fun r hr u hu ↦ by
    have h : (fun t ↦ s t u) =ᶠ[𝓝 r] fun t ↦ a * Real.log t + b * Real.log u :=
      (eventually_gt_nhds hr).mono fun t ht ↦ hsep t ht u hu
    rw [Thermodynamics.sRho_def, h.deriv_eq,
      (((Real.hasDerivAt_log hr.ne').const_mul a).add_const _).deriv]
  have hsE_fn : ∀ r > 0, ∀ u > 0, Thermodynamics.sE s r u = b * u⁻¹ := fun r hr u hu ↦ by
    have h : (fun t ↦ s r t) =ᶠ[𝓝 u] fun t ↦ a * Real.log r + b * Real.log t :=
      (eventually_gt_nhds hu).mono fun t ht ↦ hsep r hr t ht
    rw [Thermodynamics.sE_def, h.deriv_eq,
      (((Real.hasDerivAt_log hu.ne').const_mul b).const_add _).deriv]
  have hsRhoE : Thermodynamics.sRhoE s ρ e = 0 := by
    have h : (fun u ↦ Thermodynamics.sRho s ρ u) =ᶠ[𝓝 e] fun _ ↦ a * ρ⁻¹ :=
      (eventually_gt_nhds he).mono fun u hu ↦ hsRho_fn ρ hρ u hu
    rw [Thermodynamics.sRhoE_def, h.deriv_eq, deriv_const]
  have hsEE : Thermodynamics.sEE s ρ e = -b / e ^ 2 := by
    have h : (fun u ↦ Thermodynamics.sE s ρ u) =ᶠ[𝓝 e] fun u ↦ b * u⁻¹ :=
      (eventually_gt_nhds he).mono fun u hu ↦ hsE_fn ρ hρ u hu
    rw [Thermodynamics.sEE_def, h.deriv_eq, ((hasDerivAt_inv he.ne').const_mul b).deriv]
    field_simp [he.ne']
  have hA : deriv (fun r ↦ r ^ 2 * Thermodynamics.sRho s r e) ρ = a := by
    have h : (fun r ↦ r ^ 2 * Thermodynamics.sRho s r e) =ᶠ[𝓝 ρ] fun r ↦ a * r :=
      (eventually_gt_nhds hρ).mono fun r hr ↦ by
        dsimp only; rw [hsRho_fn r hr e he]; field_simp [hr.ne']
    rw [h.deriv_eq, ((hasDerivAt_id' ρ).const_mul a).deriv]; ring
  exact ⟨hcd, hsRho_fn ρ hρ e he, hsE_fn ρ hρ e he, hsRhoE, hsEE, hA⟩

/-- Separable EOS $s(\rho, e) = \log e + \frac{1}{2} \log \rho$ violating only
$\partial_\rho(\rho^2 \partial_\rho s) < 0$. -/
def ellipticViolationEntropy (ρ e : ℝ) : ℝ := Real.log e + (1 / 2) * Real.log ρ

lemma ellipticViolationEntropy_def (ρ e : ℝ) :
    ellipticViolationEntropy ρ e = Real.log e + (1 / 2) * Real.log ρ := rfl

/-- Witness at $(\rho, M, E) = (1, 0, 1)$ for `ellipticViolationEntropy`: $\partial_e s > 0$ and
$\partial_e^2 s \le 0$ hold, $\partial_\rho(\rho^2 \partial_\rho s) = \frac{1}{2} > 0$,
$c^2 = -\frac{1}{4} < 0$, and the Euler flux Jacobian has purely imaginary eigenvalues
$\pm \frac{1}{2} i$. -/
theorem ellipticViolation_witness :
    let U : Fin 3 → ℝ := ![1, 0, 1]
    0 < Thermodynamics.sE ellipticViolationEntropy 1 1 ∧
      Thermodynamics.sEE ellipticViolationEntropy 1 1 ≤ 0 ∧
      0 < deriv (fun r ↦ r ^ 2 * Thermodynamics.sRho ellipticViolationEntropy r 1) 1 ∧
      eosSoundSpeedSq ellipticViolationEntropy 1 1 = -(1 / 4) ∧
      ((eulerFluxJacobian ellipticViolationEntropy U).map (algebraMap ℝ ℂ)).charpoly.IsRoot
        ((1 / 2 : ℝ) * Complex.I) ∧
      ((eulerFluxJacobian ellipticViolationEntropy U).map (algebraMap ℝ ℂ)).charpoly.IsRoot
        (-(1 / 2 : ℝ) * Complex.I) := by
  intro U
  have hp : ∀ r > 0, ∀ e > 0,
      ContDiffAt ℝ 2 (Function.uncurry ellipticViolationEntropy) (r, e) ∧
        Thermodynamics.sRho ellipticViolationEntropy r e = (1 / 2) * r⁻¹ ∧
        Thermodynamics.sE ellipticViolationEntropy r e = 1 * e⁻¹ ∧
        Thermodynamics.sRhoE ellipticViolationEntropy r e = 0 ∧
        Thermodynamics.sEE ellipticViolationEntropy r e = -1 / e ^ 2 ∧
        deriv (fun x ↦ x ^ 2 * Thermodynamics.sRho ellipticViolationEntropy x e) r = 1 / 2 :=
    fun r hr e he ↦ separable_log_partials (s := ellipticViolationEntropy) (a := 1 / 2) (b := 1)
      (fun r' _ e' _ ↦ by simp [ellipticViolationEntropy]; ring) hr he
  obtain ⟨_, _, hsE, _, hsEE, hA⟩ := hp 1 one_pos 1 one_pos
  have hp_eq : ∀ r > 0, ∀ e > 0,
      Thermodynamics.pressureOfEntropy ellipticViolationEntropy r e = -(1 / 2) * r * e :=
    fun r hr e he ↦ by
      obtain ⟨_, hsRr, hsEr, _, _, _⟩ := hp r hr e he
      rw [Thermodynamics.pressureOfEntropy_def, hsRr, hsEr]; field_simp [hr.ne', he.ne']
  have hc2 : eosSoundSpeedSq ellipticViolationEntropy 1 1 = -(1 / 4) := by
    have hpr : deriv (fun r ↦ Thermodynamics.pressureOfEntropy ellipticViolationEntropy r 1) 1 =
        -(1 / 2) := by
      have hev : (fun r ↦ Thermodynamics.pressureOfEntropy ellipticViolationEntropy r 1) =ᶠ[𝓝 1]
          fun r ↦ -(1 / 2) * r := (eventually_gt_nhds zero_lt_one).mono fun r hr ↦ by
        dsimp only; rw [hp_eq r hr 1 one_pos]; ring
      rw [hev.deriv_eq, ((hasDerivAt_id' (1 : ℝ)).const_mul (-(1 / 2 : ℝ))).deriv]; norm_num
    have hpe : deriv (fun u ↦ Thermodynamics.pressureOfEntropy ellipticViolationEntropy 1 u) 1 =
        -(1 / 2) := by
      have hev : (fun u ↦ Thermodynamics.pressureOfEntropy ellipticViolationEntropy 1 u) =ᶠ[𝓝 1]
          fun u ↦ -(1 / 2) * u := (eventually_gt_nhds zero_lt_one).mono fun u hu ↦ by
        dsimp only; rw [hp_eq 1 one_pos u hu]; ring
      rw [hev.deriv_eq, ((hasDerivAt_id' (1 : ℝ)).const_mul (-(1 / 2 : ℝ))).deriv]; norm_num
    rw [eosSoundSpeedSq_def, hpr, hpe, hp_eq 1 one_pos 1 one_pos]; norm_num
  have hel := (eulerFluxJacobian_elliptic_of_soundSpeedSq_neg (s := ellipticViolationEntropy)
    (U := U) (by norm_num [U]) (by simp [U, hc2])).2
  have hc_val : Real.sqrt (-eosSoundSpeedSq ellipticViolationEntropy (U 0)
      (eulerSpecInternalEnergy U)) = 1 / 2 := by
    have he_eq : eulerSpecInternalEnergy U = 1 := by simp [U]
    rw [show U 0 = 1 from rfl, he_eq, hc2]
    norm_num; rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hu_val : (eulerVelocity U : ℂ) = 0 := by simp [U, eulerVelocity_apply]
  refine ⟨by rw [hsE]; norm_num, by rw [hsEE]; norm_num, by rw [hA]; norm_num, hc2, ?_, ?_⟩
  · convert hel.2.2.1 using 1; rw [hu_val, hc_val, zero_add, mul_comm]
  · convert hel.2.2.2 using 1; rw [hu_val, hc_val, zero_sub, mul_comm]; norm_num

end AdmissibilityAndHyperbolicity

end Papers.arxiv_2012_05343
