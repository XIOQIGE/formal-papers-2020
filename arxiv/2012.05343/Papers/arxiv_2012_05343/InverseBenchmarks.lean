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

public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2012_05343.CompleteEOS
public import Papers.arxiv_2012_05343.ControlVolumePINNPenalties
public import Papers.arxiv_2012_05343.SpaceTimeBalance

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inverse Shock-Physics Benchmarks, Appendix C FD Solver & End-to-End Argon Witness

Formalization under standard Lean axioms of Section 6 and Appendices B–C of Patel, Manickam,
Trask, Wood, Lee, Tomas, and Cyr (*Thermodynamically consistent physics-informed neural networks
for hyperbolic systems*, `arXiv:2012.05343`, 2020-12-09):

1. **DSMC Argon & LAMMPS copper shock hydrodynamics (Section 6.1–6.2 & Appendix B)**:
   Table 7 (`tab:dsmc`) Argon Shock-tube parameters ($\gamma = 5/3$) with admissibility and strict
   hyperbolicity, Table 8 (`tab:lammps`) copper impact parameters, rigid-wall ghost state and flux
   computation (Eqn. (31)), and the 1D Euler reverse-ballistic IBVP predicate (Eqn. (30)).
2. **Appendix C finite-difference solver & Eqn. (32) analysis (Appendix C)**:
   4000-point stencil parameters ($\nu = 10^{-3}$, $\Delta t = \Delta x / 32$), exact literal
   Eqn. (32) predicate vs. repaired conservative FTCS viscous scheme, periodic conservation on
   `ZMod N`, constant-state preservation, exact evolution of an Argon contact wave, explicit
   falsification of literal Eqn. (32), and Taylor consistency + vanishing-viscosity convergence.
3. **End-to-end Argon inverse-cvPINN witness**:
   Full verification of `IsEntropyFluxPairOn eulerPosDomain` for `perfectGasEntropy`, coupled with
   a genuine `NeuralNetwork.ANN` space-time field on `unitTwoByTwoMesh` using Table 6 (`tab:inv`)
   weights ($\varepsilon_R = 100$, $\varepsilon_{\mathrm{data}} = 0.1$) achieving global minimum `0`
   at $\gamma = 5/3$ while strictly penalizing $\gamma = 1/2$ and $\gamma = 7/5$.

## Source correspondence

Corresponds to `main.tex` (lines 572–689, 816–895):
- Section 6.1 & Table `tab:dsmc`: `argonGamma`, `dsmcArgonCases`, `dsmcArgonState`,
  `dsmcArgonCases_admissible_hyperbolic`.
- Section 6.2 & Table `tab:lammps` (Eqns. (30)–(31)): `lammpsCopperCases`, `copperWallGhostState`,
  `eulerCompleteFlux_copperWallGhost`, `IsCopperImpactIBVP`, `lammpsCopperCases_neg_momentum`.
- Appendix C (`\label{app:fd}`, Eqn. (32)): `appCNx`, `appCNu`, `appCDt`, `IsLiteralAppCFDStep`,
  `repairedAppCFDStep`, `appCFD_const_preservation`, `sum_repairedAppCFDStep_zmod`,
  `eulerContactWave`, `repairedAppCFDStep_eulerContactWave`, `literalAppCFDStep_fails_vs_repaired`,
  `tendsto_repairedAppCFD_residual`, `tendsto_repairedAppCFD_residual_inviscid`.
- Joint inverse witness (Section 4 & Table `tab:inv`): `isEntropyFluxPairOn_eulerCompleteFlux`,
  `argon_inverse_cvpinn_end_to_end_witness`.

## Formalization notes

- Appendix C, Equation (32) (lines 887–894): the printed finite-difference update
  omits $\Delta t$ on both right-hand-side increments, uses `$+$` instead of `$-$` on the centered
  flux difference, and writes a time-difference viscous stencil
  $(\bm{u}_{i,n+1} - 2\bm{u}_{i,n} + \bm{u}_{i,n-1})$ instead of the spatial Laplacian
  $(\bm{u}_{i+1,n} - 2\bm{u}_{i,n} + \bm{u}_{i-1,n})$. See `literalAppCFDStep_fails_vs_repaired`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology intervalIntegral
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2012_05343

private lemma fin3_forall {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ p : Fin 3, P p := by
  intro p
  rcases p with ⟨_ | _ | _ | k, hk⟩
  · exact h0
  · exact h1
  · exact h2
  · omega

private lemma fin3_funext {f g : Fin 3 → ℝ} (h0 : f 0 = g 0) (h1 : f 1 = g 1)
    (h2 : f 2 = g 2) : f = g :=
  funext (fin3_forall h0 h1 h2)

/-! ### 1. DSMC Argon & LAMMPS Copper Shock Hydrodynamics (Section 6 & Appendix B) -/

section DSMCAndCopper

/-- Argon monatomic calorically perfect gas ratio of specific heats $\gamma = 5/3$
(Section 6.1). -/
def argonGamma : ℝ := 5 / 3
lemma argonGamma_def : argonGamma = 5 / 3 := rfl

/-- Reference normalization density for Argon at STP: $1.449\,\mathrm{kg/m^3}$ (Section 6.1). -/
def dsmcArgonRefDensity : ℝ := 1449 / 1000
lemma dsmcArgonRefDensity_def : dsmcArgonRefDensity = 1449 / 1000 := rfl

/-- Table 7 (`tab:dsmc`) DSMC Argon shock-tube left/right parameters
`((\rho_l, T_l), (\rho_r, T_r))` in $\mathrm{kg/m^3}$ and $\mathrm{K}$.
Cases 0–3 form the training set and Case 4 is the test case. -/
def dsmcArgonCases : Fin 5 → (ℝ × ℝ) × (ℝ × ℝ)
  | 0 => ((11 / 10, 4805), (5 / 10, 3844))
  | 1 => ((8 / 10, 1922), (2 / 10, 1922))
  | 2 => ((12 / 10, 7047), (7 / 10, 5766))
  | 3 => ((8 / 10, 5125), (5 / 10, 2562))
  | 4 => ((13 / 10, 3523), (7 / 10, 3523))

lemma dsmcArgonCases_def : dsmcArgonCases = fun k : Fin 5 ↦ match k with
    | 0 => ((11 / 10, 4805), (5 / 10, 3844))
    | 1 => ((8 / 10, 1922), (2 / 10, 1922))
    | 2 => ((12 / 10, 7047), (7 / 10, 5766))
    | 3 => ((8 / 10, 5125), (5 / 10, 2562))
    | 4 => ((13 / 10, 3523), (7 / 10, 3523)) := rfl

/-- Rest conservative 1D Euler state $(\rho, 0, \rho e)$ corresponding to density $\rho$ and
temperature $T$ in normalized unit-gas-constant units $e = T / (\gamma_{\mathrm{Ar}} - 1)$. -/
def dsmcArgonState (ρ T : ℝ) : Fin 3 → ℝ :=
  eulerStateOfPrim ρ 0 (T / (argonGamma - 1))

lemma dsmcArgonState_def (ρ T : ℝ) :
    dsmcArgonState ρ T = eulerStateOfPrim ρ 0 (T / (argonGamma - 1)) := rfl

/-- **DSMC Argon thermodynamic admissibility and strict hyperbolicity**: every left and right
state across all five Table 7 (`tab:dsmc`) cases lies in `eulerPosDomain`, recovers the exact
table temperature via Gibbs `eulerEOSTemp`, satisfies `IsThermoAdmissibleAt` and
`Thermodynamics.IsConvexThermoState` for `perfectGasEntropy argonGamma`, has positive sound speed
squared, and yields three distinct real Euler eigenvalues with a linearly independent eigenbasis. -/
theorem dsmcArgonCases_admissible_hyperbolic (k : Fin 5) (isLeft : Bool) :
    let pair := if isLeft then (dsmcArgonCases k).1 else (dsmcArgonCases k).2
    let U := dsmcArgonState pair.1 pair.2
    let s := perfectGasEntropy argonGamma
    0 < pair.1 ∧ 0 < pair.2 ∧ U ∈ eulerPosDomain ∧
      eulerEOSTemp s U = pair.2 ∧
      IsThermoAdmissibleAt s (U 0) (eulerSpecInternalEnergy U) ∧
      Thermodynamics.IsConvexThermoState s (U 0) (eulerSpecInternalEnergy U) ∧
      0 < eosSoundSpeedSq s (U 0) (eulerSpecInternalEnergy U) ∧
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
  intro pair U s
  have hpos : 0 < pair.1 ∧ 0 < pair.2 := by
    dsimp only [pair]; fin_cases k <;> cases isLeft <;> simp [dsmcArgonCases_def]
  have hγ : 1 < argonGamma := by norm_num [argonGamma_def]
  have hρ_pos : 0 < U 0 := hpos.1
  have he_eq : eulerSpecInternalEnergy U = pair.2 / (argonGamma - 1) :=
    eulerSpecInternalEnergy_eulerStateOfPrim hρ_pos.ne' 0 (pair.2 / (argonGamma - 1))
  have he_pos : 0 < eulerSpecInternalEnergy U := by
    rw [he_eq]; exact div_pos hpos.2 (sub_pos.mpr hγ)
  obtain ⟨_, _, _, _, _, _, hT, _, hc2⟩ :=
    perfectGasEntropy_partials hγ.ne' hρ_pos he_pos
  have hT_eq : eulerEOSTemp s U = pair.2 := by
    rw [eulerEOSTemp_def, hT, he_eq]
    have hγ1 : argonGamma - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
    field_simp [hγ1]
  have hc2_pos : 0 < eosSoundSpeedSq s (U 0) (eulerSpecInternalEnergy U) := by
    rw [hc2]; exact mul_pos (mul_pos (by linarith) (sub_pos.mpr hγ)) he_pos
  exact ⟨hpos.1, hpos.2, ⟨hρ_pos, he_pos⟩, hT_eq,
    (isThermoAdmissibleAt_perfectGasEntropy_iff hρ_pos he_pos).mpr hγ,
    isConvexThermoState_perfectGasEntropy hγ hρ_pos he_pos, hc2_pos,
    eulerFluxJacobian_hyperbolic_of_soundSpeedSq_pos hρ_pos.ne' hc2_pos⟩

/-- Copper reference STP sound speed ($3933\,\mathrm{m/s}$) from Section 6.2. -/
def lammpsCopperRefSpeed : ℝ := 3933
lemma lammpsCopperRefSpeed_def : lammpsCopperRefSpeed = 3933 := rfl
/-- Copper reference STP density ($8960\,\mathrm{kg/m^3}$) from Section 6.2. -/
def lammpsCopperRefDensity : ℝ := 8960
lemma lammpsCopperRefDensity_def : lammpsCopperRefDensity = 8960 := rfl

/-- Table 8 (`tab:lammps`) LAMMPS copper reverse-ballistic impact cases `(v₀, T₀)` in
$\mathrm{km/s}$ and $\mathrm{K}$. -/
def lammpsCopperCases : Fin 9 → ℝ × ℝ
  | 0 => (1, 300)
  | 1 => (3 / 2, 300)
  | 2 => (2, 300)
  | 3 => (1, 600)
  | 4 => (3 / 2, 600)
  | 5 => (2, 600)
  | 6 => (1, 1000)
  | 7 => (3 / 2, 1000)
  | 8 => (2, 1000)

lemma lammpsCopperCases_def : lammpsCopperCases = fun k : Fin 9 ↦ match k with
    | 0 => (1, 300)
    | 1 => (3 / 2, 300)
    | 2 => (2, 300)
    | 3 => (1, 600)
    | 4 => (3 / 2, 600)
    | 5 => (2, 600)
    | 6 => (1, 1000)
    | 7 => (3 / 2, 1000)
    | 8 => (2, 1000) := rfl

/-- Positivity of Table 8 `(v₀, T₀)` parameters and strict negativity of incoming momentum
$M_0 = -\rho_0 v_0 < 0$ for every $\rho_0 > 0$ (Section 6.2 & Table `tab:lammps`). -/
theorem lammpsCopperCases_neg_momentum (k : Fin 9) {ρ₀ : ℝ} (hρ : 0 < ρ₀) :
    0 < (lammpsCopperCases k).1 ∧ 0 < (lammpsCopperCases k).2 ∧
      -(ρ₀ * (lammpsCopperCases k).1) < 0 := by
  have hvt : 0 < (lammpsCopperCases k).1 ∧ 0 < (lammpsCopperCases k).2 := by
    fin_cases k <;> norm_num [lammpsCopperCases_def]
  exact ⟨hvt.1, hvt.2, neg_neg_of_pos (mul_pos hρ hvt.1)⟩

/-- Rigid-wall boundary state $U_{\frac12, n} = (\rho_{1,n}, 0, \rho_{1,n} e_{1,n})$
constructed from the first interior cell state $U_{1,n}$ via Equation (31):
$\rho_{\frac12,n} = \rho_{1,n}$, $e_{\frac12,n} = e_{1,n}$, and $M|_{x=0} = 0$. -/
def copperWallGhostState (U₁ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  eulerStateOfPrim (U₁ 0) 0 (eulerSpecInternalEnergy U₁)

lemma copperWallGhostState_def (U₁ : Fin 3 → ℝ) :
    copperWallGhostState U₁ = eulerStateOfPrim (U₁ 0) 0 (eulerSpecInternalEnergy U₁) := rfl

/-- Exact rigid-wall boundary conditions and wall flux for `copperWallGhostState`: mass flux and
energy flux vanish identically at $x = 0$, leaving purely the wall normal pressure
$(0, p(\rho_1, e_1), 0)$. -/
theorem eulerCompleteFlux_copperWallGhost (s : ℝ → ℝ → ℝ) {U₁ : Fin 3 → ℝ} (hρ : U₁ 0 ≠ 0) :
    copperWallGhostState U₁ 0 = U₁ 0 ∧
      copperWallGhostState U₁ 1 = 0 ∧
      eulerVelocity (copperWallGhostState U₁) = 0 ∧
      eulerSpecInternalEnergy (copperWallGhostState U₁) = eulerSpecInternalEnergy U₁ ∧
      eulerCompleteFlux s (copperWallGhostState U₁) =
        ![0, eulerEOSPressure s (copperWallGhostState U₁), 0] := by
  have h0 : copperWallGhostState U₁ 0 = U₁ 0 := rfl
  have h1 : copperWallGhostState U₁ 1 = 0 := by
    simp [copperWallGhostState_def, eulerStateOfPrim_def]
  have hu : eulerVelocity (copperWallGhostState U₁) = 0 := by
    simp [copperWallGhostState_def, eulerVelocity_def, eulerStateOfPrim_def]
  have he : eulerSpecInternalEnergy (copperWallGhostState U₁) = eulerSpecInternalEnergy U₁ := by
    rw [copperWallGhostState_def, eulerSpecInternalEnergy_eulerStateOfPrim hρ]
  refine ⟨h0, h1, hu, he, fin3_funext ?_ ?_ ?_⟩
  · rw [eulerCompleteFlux_zero, h1]; rfl
  · rw [eulerCompleteFlux_one, h1]; simp
  · rw [eulerCompleteFlux_two, h1]; simp

/-- 1D Euler reverse-ballistic copper impact IBVP predicate from Equation (30):
uniform incoming initial state $(\rho_0, M_0, E_0)$ with $M_0 < 0$, stationary reflective wall
conditions $\partial_x \rho|_{x=0} = 0$, $M|_{x=0} = 0$, $\partial_x e|_{x=0} = 0$ for $t > 0$,
and fixed inflow state $(\rho_0, M_0, E_0)$ at $x = L$. -/
def IsCopperImpactIBVP (U : ℝ → ℝ → Fin 3 → ℝ) (L ρ₀ M₀ E₀ : ℝ) : Prop :=
  M₀ < 0 ∧
    (∀ x : ℝ, U 0 x = ![ρ₀, M₀, E₀]) ∧
    (∀ t : ℝ, 0 < t → deriv (fun x ↦ U t x 0) 0 = 0 ∧ U t 0 1 = 0 ∧
      deriv (fun x ↦ eulerSpecInternalEnergy (U t x)) 0 = 0) ∧
    (∀ t : ℝ, U t L = ![ρ₀, M₀, E₀])

lemma isCopperImpactIBVP_def (U : ℝ → ℝ → Fin 3 → ℝ) (L ρ₀ M₀ E₀ : ℝ) :
    IsCopperImpactIBVP U L ρ₀ M₀ E₀ ↔
      M₀ < 0 ∧
        (∀ x : ℝ, U 0 x = ![ρ₀, M₀, E₀]) ∧
        (∀ t : ℝ, 0 < t → deriv (fun x ↦ U t x 0) 0 = 0 ∧ U t 0 1 = 0 ∧
          deriv (fun x ↦ eulerSpecInternalEnergy (U t x)) 0 = 0) ∧
        (∀ t : ℝ, U t L = ![ρ₀, M₀, E₀]) := Iff.rfl

end DSMCAndCopper

/-! ### 2. Appendix C Finite-Difference Solver & Eqn. (32) Analysis -/

section AppendixCFD

/-- Appendix C spatial grid size $N_x = 4000$. -/
def appCNx : ℕ := 4000
lemma appCNx_def : appCNx = 4000 := rfl

/-- Appendix C artificial viscosity coefficient $\nu = 10^{-3}$. -/
def appCNu : ℝ := 1 / 1000
lemma appCNu_def : appCNu = 1 / 1000 := rfl

/-- Appendix C uniform spatial mesh size $\Delta x = L / 4000$. -/
def appCDx (L : ℝ) : ℝ := L / appCNx
lemma appCDx_def (L : ℝ) : appCDx L = L / appCNx := rfl

/-- Appendix C time step $\Delta t = \Delta x / 32$. -/
def appCDt (Δx : ℝ) : ℝ := Δx / 32
lemma appCDt_def (Δx : ℝ) : appCDt Δx = Δx / 32 := rfl

/-- Parabolic CFL ratio $\nu \Delta t / \Delta x^2$ for the Appendix C parameters. -/
def parabolicCFL_appC (Δx : ℝ) : ℝ := appCNu * appCDt Δx / Δx ^ 2
lemma parabolicCFL_appC_def (Δx : ℝ) :
    parabolicCFL_appC Δx = appCNu * appCDt Δx / Δx ^ 2 := rfl

/-- Simplified Appendix C parabolic CFL ratio $\nu \Delta t / \Delta x^2 = 1 / (32000 \Delta x)$
for $\Delta x \ne 0$. -/
theorem parabolicCFL_appC_eq {Δx : ℝ} (hΔ : Δx ≠ 0) :
    parabolicCFL_appC Δx = 1 / (32000 * Δx) := by
  rw [parabolicCFL_appC_def, appCNu_def, appCDt_def]; field_simp [hΔ]; ring

/-- Exact predicate for Equation (32) as printed in Appendix C (lines 887–892):
$\bm{u}_{i,n+1} = \bm{u}_{i,n} + \frac{1}{2\Delta x}(\bm{F}(\bm{u}_{i+1,n}) -
\bm{F}(\bm{u}_{i-1,n})) + \frac{\nu}{\Delta x^2}(\bm{u}_{i,n+1} - 2\bm{u}_{i,n} +
\bm{u}_{i,n-1})$. -/
def IsLiteralAppCFDStep {ι : Type*} [Add ι] [Sub ι] [OfNat ι 1] {P : ℕ}
    (F : (Fin P → ℝ) → Fin P → ℝ) (Δx ν : ℝ) (uPrev uCurr uNext : ι → Fin P → ℝ) : Prop :=
  ∀ i p, uNext i p = uCurr i p + (1 / (2 * Δx)) * (F (uCurr (i + 1)) p - F (uCurr (i - 1)) p) +
    (ν / Δx ^ 2) * (uNext i p - 2 * uCurr i p + uPrev i p)

lemma isLiteralAppCFDStep_def {ι : Type*} [Add ι] [Sub ι] [OfNat ι 1] {P : ℕ}
    (F : (Fin P → ℝ) → Fin P → ℝ) (Δx ν : ℝ) (uPrev uCurr uNext : ι → Fin P → ℝ) :
    IsLiteralAppCFDStep F Δx ν uPrev uCurr uNext ↔
      ∀ i p, uNext i p =
        uCurr i p + (1 / (2 * Δx)) * (F (uCurr (i + 1)) p - F (uCurr (i - 1)) p) +
          (ν / Δx ^ 2) * (uNext i p - 2 * uCurr i p + uPrev i p) := Iff.rfl

/-- Repaired explicit conservative FTCS viscous finite-difference update for
$\partial_t \bm{u} + \partial_x \bm{F}(\bm{u}) = \nu \partial_x^2 \bm{u}$:
$\bm{u}_{i,n+1} = \bm{u}_{i,n} - \frac{\Delta t}{2\Delta x}(\bm{F}(\bm{u}_{i+1,n}) -
\bm{F}(\bm{u}_{i-1,n})) + \frac{\nu \Delta t}{\Delta x^2}(\bm{u}_{i+1,n} - 2\bm{u}_{i,n} +
\bm{u}_{i-1,n})$. -/
def repairedAppCFDStep {ι : Type*} [Add ι] [Sub ι] [OfNat ι 1] {P : ℕ}
    (F : (Fin P → ℝ) → Fin P → ℝ) (Δx Δt ν : ℝ) (uCurr : ι → Fin P → ℝ)
    (i : ι) (p : Fin P) : ℝ :=
  uCurr i p - (Δt / (2 * Δx)) * (F (uCurr (i + 1)) p - F (uCurr (i - 1)) p) +
    (ν * Δt / Δx ^ 2) * (uCurr (i + 1) p - 2 * uCurr i p + uCurr (i - 1) p)

lemma repairedAppCFDStep_def {ι : Type*} [Add ι] [Sub ι] [OfNat ι 1] {P : ℕ}
    (F : (Fin P → ℝ) → Fin P → ℝ) (Δx Δt ν : ℝ) (uCurr : ι → Fin P → ℝ)
    (i : ι) (p : Fin P) :
    repairedAppCFDStep F Δx Δt ν uCurr i p =
      uCurr i p - (Δt / (2 * Δx)) * (F (uCurr (i + 1)) p - F (uCurr (i - 1)) p) +
        (ν * Δt / Δx ^ 2) * (uCurr (i + 1) p - 2 * uCurr i p + uCurr (i - 1) p) := rfl

/-- Spatially constant states are exact fixed points of `repairedAppCFDStep`. -/
theorem appCFD_const_preservation {ι : Type*} [Add ι] [Sub ι] [OfNat ι 1] {P : ℕ}
    (F : (Fin P → ℝ) → Fin P → ℝ) (Δx Δt ν : ℝ) (c : Fin P → ℝ) (i : ι) (p : Fin P) :
    repairedAppCFDStep F Δx Δt ν (fun _ ↦ c) i p = c p := by
  rw [repairedAppCFDStep_def]; ring

/-- Exact discrete conservation of `repairedAppCFDStep` on any periodic grid `ZMod N` (`N ≥ 1`). -/
theorem sum_repairedAppCFDStep_zmod {N P : ℕ} [NeZero N] (F : (Fin P → ℝ) → Fin P → ℝ)
    (Δx Δt ν : ℝ) (uCurr : ZMod N → Fin P → ℝ) (p : Fin P) :
    ∑ i : ZMod N, repairedAppCFDStep F Δx Δt ν uCurr i p = ∑ i : ZMod N, uCurr i p := by
  have hF1 : ∑ i : ZMod N, F (uCurr (i + 1)) p = ∑ i : ZMod N, F (uCurr i) p :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) (fun j ↦ F (uCurr j) p)
  have hFm : ∑ i : ZMod N, F (uCurr (i - 1)) p = ∑ i : ZMod N, F (uCurr i) p :=
    Equiv.sum_comp (Equiv.subRight (1 : ZMod N)) (fun j ↦ F (uCurr j) p)
  have hu1 : ∑ i : ZMod N, uCurr (i + 1) p = ∑ i : ZMod N, uCurr i p :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) (fun j ↦ uCurr j p)
  have hum : ∑ i : ZMod N, uCurr (i - 1) p = ∑ i : ZMod N, uCurr i p :=
    Equiv.sum_comp (Equiv.subRight (1 : ZMod N)) (fun j ↦ uCurr j p)
  simp only [repairedAppCFDStep_def, mul_sub, mul_add, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hF1, hFm, hu1, hum]
  ring

/-- Smooth affine 1D Euler contact wave with constant velocity $u \equiv 1$ and constant pressure
$p \equiv 1$ on $4 + x - t > 0$:
$\rho(t, x) = 4 + x - t$, $M(t, x) = 4 + x - t$, $e(t, x) = \frac{1}{(\gamma - 1)(4 + x - t)}$. -/
def eulerContactWave (γ t x : ℝ) : Fin 3 → ℝ :=
  eulerStateOfPrim (4 + x - t) 1 (1 / ((γ - 1) * (4 + x - t)))

lemma eulerContactWave_def (γ t x : ℝ) :
    eulerContactWave γ t x = eulerStateOfPrim (4 + x - t) 1 (1 / ((γ - 1) * (4 + x - t))) := rfl

/-- Exact physical invariants and affine Euler flux of `eulerContactWave` on $4 + x - t > 0$. -/
theorem eulerContactWave_props {γ t x : ℝ} (hγ : 1 < γ) (htx : 0 < 4 + x - t) :
    eulerContactWave γ t x ∈ eulerPosDomain ∧
      eulerContactWave γ t x 0 = 4 + x - t ∧
      eulerContactWave γ t x 1 = 4 + x - t ∧
      eulerContactWave γ t x 2 = 1 / (γ - 1) + (4 + x - t) / 2 ∧
      eulerVelocity (eulerContactWave γ t x) = 1 ∧
      eulerEOSPressure (perfectGasEntropy γ) (eulerContactWave γ t x) = 1 ∧
      eulerCompleteFlux (perfectGasEntropy γ) (eulerContactWave γ t x) =
        ![4 + x - t, 5 + x - t, γ / (γ - 1) + (4 + x - t) / 2] := by
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  have h0 : eulerContactWave γ t x 0 = 4 + x - t := rfl
  have h1 : eulerContactWave γ t x 1 = 4 + x - t := by
    simp [eulerContactWave_def, eulerStateOfPrim_def]
  have h2 : eulerContactWave γ t x 2 = 1 / (γ - 1) + (4 + x - t) / 2 := by
    change eulerTotalEnergy (eulerContactWave γ t x) = 1 / (γ - 1) + (4 + x - t) / 2
    rw [eulerContactWave_def, eulerTotalEnergy_eulerStateOfPrim]
    field_simp [hγ1, htx.ne']
  have hu : eulerVelocity (eulerContactWave γ t x) = 1 :=
    eulerVelocity_eulerStateOfPrim htx.ne' 1 _
  have he : eulerSpecInternalEnergy (eulerContactWave γ t x) = 1 / ((γ - 1) * (4 + x - t)) :=
    eulerSpecInternalEnergy_eulerStateOfPrim htx.ne' 1 _
  have he_pos : 0 < eulerSpecInternalEnergy (eulerContactWave γ t x) := by
    rw [he]; exact div_pos one_pos (mul_pos (sub_pos.mpr hγ) htx)
  obtain ⟨_, _, _, _, _, _, _, hp, _⟩ :=
    perfectGasEntropy_partials hγ.ne' htx he_pos
  have hp_eq : eulerEOSPressure (perfectGasEntropy γ) (eulerContactWave γ t x) = 1 := by
    rw [eulerEOSPressure_def, h0, hp, he]
    field_simp [hγ1, htx.ne']
  have hF : eulerCompleteFlux (perfectGasEntropy γ) (eulerContactWave γ t x) =
      ![4 + x - t, 5 + x - t, γ / (γ - 1) + (4 + x - t) / 2] := by
    refine fin3_funext ?_ ?_ ?_
    · rw [eulerCompleteFlux_zero, h1]; rfl
    · rw [eulerCompleteFlux_one, h0, h1, hp_eq]
      change (4 + x - t) ^ 2 / (4 + x - t) + 1 = 5 + x - t
      field_simp [htx.ne']; ring
    · rw [eulerCompleteFlux_two, h0, h1, h2, hp_eq]
      change (1 / (γ - 1) + (4 + x - t) / 2 + 1) * ((4 + x - t) / (4 + x - t)) =
        γ / (γ - 1) + (4 + x - t) / 2
      field_simp [hγ1, htx.ne']; ring
  exact ⟨⟨htx, he_pos⟩, h0, h1, h2, hu, hp_eq, hF⟩

/-- `repairedAppCFDStep` advances `eulerContactWave` **exactly** for every step size and
artificial viscosity $\nu$ inside the positivity region $4 + x - t > 0$. -/
theorem repairedAppCFDStep_eulerContactWave {γ Δx Δt ν : ℝ} (hγ : 1 < γ) (hΔx : 0 < Δx)
    (n i : ℤ) (hleft : 0 < 4 + ((i : ℝ) - 1) * Δx - (n : ℝ) * Δt)
    (hnext : 0 < 4 + (i : ℝ) * Δx - ((n : ℝ) + 1) * Δt) (p : Fin 3) :
    let uGrid : ℤ → ℤ → Fin 3 → ℝ :=
      fun k m ↦ eulerContactWave γ ((k : ℝ) * Δt) ((m : ℝ) * Δx)
    repairedAppCFDStep (eulerCompleteFlux (perfectGasEntropy γ)) Δx Δt ν (uGrid n) i p =
      uGrid (n + 1) i p := by
  intro uGrid
  have hm : 0 < 4 + ((i - 1 : ℤ) : ℝ) * Δx - (n : ℝ) * Δt := by push_cast; exact hleft
  have hc : 0 < 4 + ((i : ℤ) : ℝ) * Δx - (n : ℝ) * Δt := by linarith
  have hp : 0 < 4 + ((i + 1 : ℤ) : ℝ) * Δx - (n : ℝ) * Δt := by push_cast; linarith
  have hn1 : 0 < 4 + (i : ℝ) * Δx - ((n + 1 : ℤ) : ℝ) * Δt := by push_cast; exact hnext
  obtain ⟨_, h0m, h1m, h2m, _, _, hFm⟩ := eulerContactWave_props hγ hm
  obtain ⟨_, h0c, h1c, h2c, _, _, _⟩ := eulerContactWave_props hγ hc
  obtain ⟨_, h0p, h1p, h2p, _, _, hFp⟩ := eulerContactWave_props hγ hp
  obtain ⟨_, h0n, h1n, h2n, _, _, _⟩ := eulerContactWave_props hγ hn1
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  rw [repairedAppCFDStep_def]
  change uGrid n i p - (Δt / (2 * Δx)) *
      (eulerCompleteFlux (perfectGasEntropy γ) (uGrid n (i + 1)) p -
       eulerCompleteFlux (perfectGasEntropy γ) (uGrid n (i - 1)) p) +
      (ν * Δt / Δx ^ 2) * (uGrid n (i + 1) p - 2 * uGrid n i p + uGrid n (i - 1) p) =
    uGrid (n + 1) i p
  revert p; refine fin3_forall ?_ ?_ ?_
  · dsimp only [uGrid]; rw [h0c, h0p, h0m, h0n, hFp, hFm]; push_cast
    change (4 + ↑i * Δx - ↑n * Δt) - Δt / (2 * Δx) *
        ((4 + (↑i + 1) * Δx - ↑n * Δt) - (4 + (↑i - 1) * Δx - ↑n * Δt)) +
      ν * Δt / Δx ^ 2 * ((4 + (↑i + 1) * Δx - ↑n * Δt) - 2 * (4 + ↑i * Δx - ↑n * Δt) +
        (4 + (↑i - 1) * Δx - ↑n * Δt)) = 4 + ↑i * Δx - (↑n + 1) * Δt
    field_simp [hΔx.ne']; ring
  · dsimp only [uGrid]; rw [h1c, h1p, h1m, h1n, hFp, hFm]; push_cast
    change (4 + ↑i * Δx - ↑n * Δt) - Δt / (2 * Δx) *
        ((5 + (↑i + 1) * Δx - ↑n * Δt) - (5 + (↑i - 1) * Δx - ↑n * Δt)) +
      ν * Δt / Δx ^ 2 * ((4 + (↑i + 1) * Δx - ↑n * Δt) - 2 * (4 + ↑i * Δx - ↑n * Δt) +
        (4 + (↑i - 1) * Δx - ↑n * Δt)) = 4 + ↑i * Δx - (↑n + 1) * Δt
    field_simp [hΔx.ne']; ring
  · dsimp only [uGrid]; rw [h2c, h2p, h2m, h2n, hFp, hFm]; push_cast
    change (1 / (γ - 1) + (4 + ↑i * Δx - ↑n * Δt) / 2) - Δt / (2 * Δx) *
        ((γ / (γ - 1) + (4 + (↑i + 1) * Δx - ↑n * Δt) / 2) -
         (γ / (γ - 1) + (4 + (↑i - 1) * Δx - ↑n * Δt) / 2)) +
      ν * Δt / Δx ^ 2 *
        ((1 / (γ - 1) + (4 + (↑i + 1) * Δx - ↑n * Δt) / 2) -
         2 * (1 / (γ - 1) + (4 + ↑i * Δx - ↑n * Δt) / 2) +
         (1 / (γ - 1) + (4 + (↑i - 1) * Δx - ↑n * Δt) / 2)) =
      1 / (γ - 1) + (4 + ↑i * Δx - (↑n + 1) * Δt) / 2
    field_simp [hΔx.ne', hγ1]; ring

/-- **Explicit falsification of printed Eqn. (32) vs. repaired Appendix C FTCS**:
1. On `eulerContactWave argonGamma`, `repairedAppCFDStep` is exact across all stencil cells.
2. On the same exact solution, `IsLiteralAppCFDStep` fails.
3. Even on spatially uniform `eulerPosDomain` states in `ZMod 3`, `IsLiteralAppCFDStep` admits
   steps failing discrete conservation ($\sum u_{\mathrm{next}} \ne \sum u_{\mathrm{curr}}$). -/
theorem literalAppCFDStep_fails_vs_repaired :
    let F := eulerCompleteFlux (perfectGasEntropy argonGamma)
    let Δx : ℝ := 1 / 2
    let Δt : ℝ := appCDt Δx
    let ν : ℝ := appCNu
    let uGrid : ℤ → ℤ → Fin 3 → ℝ :=
      fun k m ↦ eulerContactWave argonGamma ((k : ℝ) * Δt) ((m : ℝ) * Δx)
    (∀ n i : ℤ, -1 ≤ n → n ≤ 1 → -1 ≤ i → i ≤ 1 → ∀ p : Fin 3,
      uGrid (n + 1) i p = repairedAppCFDStep F Δx Δt ν (uGrid n) i p) ∧
    ¬ IsLiteralAppCFDStep F Δx ν (uGrid (-1)) (uGrid 0) (uGrid 1) ∧
    ∃ uPrev uCurr uNext : ZMod 3 → Fin 3 → ℝ,
      (∀ i : ZMod 3,
        uPrev i ∈ eulerPosDomain ∧ uCurr i ∈ eulerPosDomain ∧ uNext i ∈ eulerPosDomain) ∧
      IsLiteralAppCFDStep F Δx ν uPrev uCurr uNext ∧
      ∑ i : ZMod 3, uNext i 0 ≠ ∑ i : ZMod 3, uCurr i 0 := by
  intro F Δx Δt ν uGrid
  have hγ : 1 < argonGamma := by norm_num [argonGamma_def]
  have hΔx : (0 : ℝ) < Δx := by norm_num [Δx]
  have hΔt : Δt = 1 / 64 := by norm_num [Δt, Δx, appCDt_def]
  have hrep : ∀ n i : ℤ, -1 ≤ n → n ≤ 1 → -1 ≤ i → i ≤ 1 → ∀ p : Fin 3,
      uGrid (n + 1) i p = repairedAppCFDStep F Δx Δt ν (uGrid n) i p := by
    intro n i hn1 hn2 hi1 hi2 p
    have hn1' : (-1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hn2' : (n : ℝ) ≤ 1 := by exact_mod_cast hn2
    have hi1' : (-1 : ℝ) ≤ i := by exact_mod_cast hi1
    have hi2' : (i : ℝ) ≤ 1 := by exact_mod_cast hi2
    have hL : 0 < 4 + ((i : ℝ) - 1) * Δx - (n : ℝ) * Δt := by
      dsimp only [Δx]; rw [hΔt]; linarith
    have hN : 0 < 4 + (i : ℝ) * Δx - ((n : ℝ) + 1) * Δt := by
      dsimp only [Δx]; rw [hΔt]; linarith
    exact (repairedAppCFDStep_eulerContactWave hγ hΔx n i hL hN p).symm
  have hlit_fails : ¬ IsLiteralAppCFDStep F Δx ν (uGrid (-1)) (uGrid 0) (uGrid 1) := by
    intro hlit
    have h00 := hlit 0 0
    have hFp : 0 < 4 + ((0 + 1 : ℤ) : ℝ) * Δx - (0 : ℝ) * Δt := by dsimp [Δx]; rw [hΔt]; norm_num
    have hFm : 0 < 4 + ((0 - 1 : ℤ) : ℝ) * Δx - (0 : ℝ) * Δt := by dsimp [Δx]; rw [hΔt]; norm_num
    have hF_p := (eulerContactWave_props hγ hFp).2.2.2.2.2.2
    have hF_m := (eulerContactWave_props hγ hFm).2.2.2.2.2.2
    have hu_prev : uGrid (-1) 0 0 = 4 + 1 / 64 := by
      simp [uGrid, eulerContactWave_def, eulerStateOfPrim_def, hΔt]
    have hu_curr : uGrid 0 0 0 = 4 := by
      simp [uGrid, eulerContactWave_def, eulerStateOfPrim_def]
    have hu_next : uGrid 1 0 0 = 4 - 1 / 64 := by
      simp [uGrid, eulerContactWave_def, eulerStateOfPrim_def, hΔt]
    have hF_p0 : F (uGrid 0 (0 + 1)) 0 = 4 + 1 / 2 := by
      dsimp only [F, uGrid]
      rw [Int.cast_zero, hF_p]
      push_cast; dsimp only [Δx]; rw [hΔt]; norm_num
    have hF_m0 : F (uGrid 0 (0 - 1)) 0 = 4 - 1 / 2 := by
      dsimp only [F, uGrid]
      rw [Int.cast_zero, hF_m]
      push_cast; dsimp only [Δx]; rw [hΔt]; norm_num
    rw [hu_next, hu_curr, hu_prev, hF_p0, hF_m0] at h00
    dsimp only [Δx, ν] at h00; rw [appCNu_def] at h00; norm_num at h00
  refine ⟨hrep, hlit_fails, fun _ ↦ ![2, 0, 2], fun _ ↦ ![1, 0, 1],
    fun _ ↦ ![250 / 249, 0, 250 / 249], ?_, ?_, ?_⟩
  · intro i; refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ?_⟩
    exact ⟨by norm_num, by norm_num⟩
  · intro i p
    have hFdiff : F ![1, 0, 1] p - F ![1, 0, 1] p = 0 := sub_self _
    rw [hFdiff, mul_zero, add_zero]
    revert p; refine fin3_forall ?_ ?_ ?_
    · simp [Δx, ν, appCNu_def]; norm_num
    · simp [Δx, ν, appCNu_def]
    · simp [Δx, ν, appCNu_def]; norm_num
  · simp; norm_num

private lemma tendsto_secondDiff_of_contDiff_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x : ℝ) :
    Tendsto (fun h : ℝ ↦ (f (x + h) - 2 * f x + f (x - h)) / h ^ 2) (𝓝[≠] 0)
      (nhds (iteratedDeriv 2 f x)) := by
  have ho : (fun y ↦ f y - taylorWithinEval f 2 Set.univ x y) =o[𝓝 x] fun y ↦ (y - x) ^ 2 :=
    taylor_isLittleO_univ hf
  have hplus : Tendsto (fun h : ℝ ↦ x + h) (𝓝[≠] 0) (𝓝 x) :=
    ((continuousAt_const.add continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds).trans_eq
      (by simp)
  have hminus : Tendsto (fun h : ℝ ↦ x - h) (𝓝[≠] 0) (𝓝 x) :=
    ((continuousAt_const.sub continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds).trans_eq
      (by simp)
  have hop := (ho.comp_tendsto hplus).tendsto_div_nhds_zero
  have hom := (ho.comp_tendsto hminus).tendsto_div_nhds_zero
  have heval : ∀ y : ℝ, taylorWithinEval f 2 Set.univ x y =
      f x + deriv f x * (y - x) + (iteratedDeriv 2 f x / 2) * (y - x) ^ 2 := fun y ↦ by
    rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval]
    simp [iteratedDerivWithin_univ, iteratedDeriv_one, smul_eq_mul]
    ring
  have hid : (fun h : ℝ ↦ (f (x + h) - 2 * f x + f (x - h)) / h ^ 2) =ᶠ[𝓝[≠] 0]
      fun h ↦ iteratedDeriv 2 f x +
        ((f (x + h) - taylorWithinEval f 2 Set.univ x (x + h)) / ((x + h - x) ^ 2) +
         (f (x - h) - taylorWithinEval f 2 Set.univ x (x - h)) / ((x - h - x) ^ 2)) := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    rw [heval (x + h), heval (x - h)]
    field_simp [hh]; ring
  refine Tendsto.congr' hid.symm ?_
  simpa using tendsto_const_nhds.add (hop.add hom)

private lemma tendsto_centeredDiff_of_differentiableAt {g : ℝ → ℝ} {x : ℝ}
    (hg : DifferentiableAt ℝ g x) :
    Tendsto (fun h : ℝ ↦ (g (x + h) - g (x - h)) / (2 * h)) (𝓝[≠] 0) (nhds (deriv g x)) := by
  have hadd : Tendsto (fun k : ℝ ↦ x + k) (𝓝[≠] 0) (𝓝[≠] x) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨((continuousAt_const.add continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds).trans_eq
        (by simp),
        eventually_nhdsWithin_of_forall fun k (hk : k ≠ 0) ↦ by simp [hk]⟩
  have hsl : Tendsto (fun k : ℝ ↦ (g (x + k) - g x) / k) (𝓝[≠] 0) (nhds (deriv g x)) :=
    ((hasDerivAt_iff_tendsto_slope.mp hg.hasDerivAt).comp hadd).congr fun k ↦ by
      simp [slope_def_field, div_eq_inv_mul]
  have hneg : Tendsto (fun h : ℝ ↦ -h) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(continuousAt_neg.tendsto.mono_left nhdsWithin_le_nhds).trans_eq (by simp),
        eventually_nhdsWithin_of_forall fun _ (hh : _ ≠ 0) ↦ neg_ne_zero.mpr hh⟩
  have havg : Tendsto (fun h : ℝ ↦ (1 / 2 : ℝ) * ((g (x + h) - g x) / h +
      (g (x + (-h)) - g x) / (-h))) (𝓝[≠] 0) (nhds (deriv g x)) :=
    ((hsl.add (hsl.comp hneg)).const_mul (1 / 2 : ℝ)).trans_eq (congrArg nhds (by ring))
  have hid : (fun h : ℝ ↦ (g (x + h) - g (x - h)) / (2 * h)) =ᶠ[𝓝[≠] 0]
      fun h ↦ (1 / 2 : ℝ) * ((g (x + h) - g x) / h + (g (x + (-h)) - g x) / (-h)) := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    rw [sub_eq_add_neg x h]; field_simp [hh]; ring
  exact Tendsto.congr' hid.symm havg

/-- **Second-order consistency of `repairedAppCFDStep`**: with $\Delta t = c h$ ($c \ne 0$) and
viscosity $\nu(h) \to \nu_0$, the local truncation residual converges to
$\partial_t u + \partial_x (F(u)) - \nu_0 \partial_x^2 u$. -/
theorem tendsto_repairedAppCFD_residual {P : ℕ} (F : (Fin P → ℝ) → Fin P → ℝ)
    (u : ℝ → ℝ → Fin P → ℝ) (t x : ℝ) (p : Fin P) {c : ℝ} (hc : c ≠ 0)
    (ν : ℝ → ℝ) {ν₀ : ℝ} (hν : Tendsto ν (𝓝[≠] 0) (nhds ν₀))
    (hut : DifferentiableAt ℝ (fun τ ↦ u τ x p) t)
    (hux : ContDiff ℝ 2 (fun ξ ↦ u t ξ p))
    (hFx : DifferentiableAt ℝ (fun ξ ↦ F (u t ξ) p) x) :
    Tendsto (fun h : ℝ ↦ (u (t + c * h) x p -
        repairedAppCFDStep F h (c * h) (ν h) (fun k : ℤ ↦ u t (x + (k : ℝ) * h)) 0 p) /
        (c * h))
      (𝓝[≠] 0)
      (nhds (deriv (fun τ ↦ u τ x p) t + deriv (fun ξ ↦ F (u t ξ) p) x -
        ν₀ * iteratedDeriv 2 (fun ξ ↦ u t ξ p) x)) := by
  have hcmul : Tendsto (fun h : ℝ ↦ c * h) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(continuous_const.mul continuous_id).continuousWithinAt.tendsto.trans_eq (by simp),
        eventually_nhdsWithin_of_forall fun _ (hh : _ ≠ 0) ↦ mul_ne_zero hc hh⟩
  have hT : Tendsto (fun h : ℝ ↦ (u (t + c * h) x p - u t x p) / (c * h)) (𝓝[≠] 0)
      (nhds (deriv (fun τ ↦ u τ x p) t)) := by
    have hadd : Tendsto (fun k : ℝ ↦ t + k) (𝓝[≠] 0) (𝓝[≠] t) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨((continuousAt_const.add continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds).trans_eq
          (by simp),
          eventually_nhdsWithin_of_forall fun k (hk : k ≠ 0) ↦ by simp [hk]⟩
    have hsl : Tendsto (fun k : ℝ ↦ (u (t + k) x p - u t x p) / k) (𝓝[≠] 0)
        (nhds (deriv (fun τ ↦ u τ x p) t)) :=
      ((hasDerivAt_iff_tendsto_slope.mp hut.hasDerivAt).comp hadd).congr fun k ↦ by
        simp [slope_def_field, div_eq_inv_mul]
    exact hsl.comp hcmul
  have hF := tendsto_centeredDiff_of_differentiableAt hFx
  have hD2 := hν.mul (tendsto_secondDiff_of_contDiff_two hux x)
  have hcomb := (hT.add hF).sub hD2
  have hid : (fun h : ℝ ↦ (u (t + c * h) x p -
      repairedAppCFDStep F h (c * h) (ν h) (fun k : ℤ ↦ u t (x + (k : ℝ) * h)) 0 p) / (c * h)) =ᶠ[
      𝓝[≠] 0]
      fun h ↦ (u (t + c * h) x p - u t x p) / (c * h) +
        (F (u t (x + h)) p - F (u t (x - h)) p) / (2 * h) -
        ν h * ((u t (x + h) p - 2 * u t x p + u t (x - h) p) / h ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    simp only [repairedAppCFDStep_def, Int.cast_zero, zero_mul, add_zero, zero_add, Int.cast_one,
      one_mul, zero_sub, Int.cast_neg, neg_one_mul, ← sub_eq_add_neg]
    field_simp [hc, hh]; ring
  exact Tendsto.congr' hid.symm hcomb

/-- Vanishing-viscosity consistency: when $\nu(h) \to 0$ and $u$ solves
$\partial_t u + \partial_x (F(u)) = 0$ at `(t, x, p)`, the `repairedAppCFDStep` local truncation
residual tends to `0`. -/
theorem tendsto_repairedAppCFD_residual_inviscid {P : ℕ} (F : (Fin P → ℝ) → Fin P → ℝ)
    (u : ℝ → ℝ → Fin P → ℝ) (t x : ℝ) (p : Fin P) {c : ℝ} (hc : c ≠ 0)
    (ν : ℝ → ℝ) (hν : Tendsto ν (𝓝[≠] 0) (nhds 0))
    (hut : DifferentiableAt ℝ (fun τ ↦ u τ x p) t)
    (hux : ContDiff ℝ 2 (fun ξ ↦ u t ξ p))
    (hFx : DifferentiableAt ℝ (fun ξ ↦ F (u t ξ) p) x)
    (hpde : deriv (fun τ ↦ u τ x p) t + deriv (fun ξ ↦ F (u t ξ) p) x = 0) :
    Tendsto (fun h : ℝ ↦ (u (t + c * h) x p -
        repairedAppCFDStep F h (c * h) (ν h) (fun k : ℤ ↦ u t (x + (k : ℝ) * h)) 0 p) /
        (c * h))
      (𝓝[≠] 0) (nhds 0) := by
  simpa [hpde] using tendsto_repairedAppCFD_residual F u t x p hc ν hν hut hux hFx

end AppendixCFD

/-! ### 3. End-to-End Joint Argon Inverse-cvPINN Witness -/

section EndToEndArgonWitness

/-- Exact `IsEntropyFluxPairOn eulerPosDomain` verification for complete-EOS 1D Euler closed by
`perfectGasEntropy γ` ($\gamma > 1$). -/
theorem isEntropyFluxPairOn_eulerCompleteFlux_perfectGas {γ : ℝ} (hγ : 1 < γ) :
    IsEntropyFluxPairOn eulerPosDomain
      (fun v (_ : Fin 1) ↦ eulerCompleteFlux (perfectGasEntropy γ) v)
      (eulerMathEntropyEOS (perfectGasEntropy γ))
      (fun v (_ : Fin 1) ↦ eulerMathEntropyFluxEOS (perfectGasEntropy γ) v) := by
  refine ⟨convex_eulerPosDomain, (strictConvexOn_eulerMathEntropyEOS_perfectGas hγ).convexOn,
    ?_, ?_⟩
  · intro v hv
    obtain ⟨hcd, _, hsE_eq, _, _, _, _, _, _⟩ :=
      perfectGasEntropy_partials hγ.ne' hv.1 hv.2
    have hcd1 := hcd.differentiableAt (by norm_num)
    have hsE_ne :
        Thermodynamics.sE (perfectGasEntropy γ) (v 0) (eulerSpecInternalEnergy v) ≠ 0 := by
      rw [hsE_eq]; exact one_div_ne_zero (mul_ne_zero (sub_pos.mpr hγ).ne' hv.2.ne')
    have hη_d := (hasFDerivAt_eulerMathEntropyEOS hv.1.ne' hcd1).differentiableAt
    have hq1_d := (hasFDerivAt_eulerMathEntropyFluxEOS hv.1.ne' hcd1).differentiableAt
    have hp_d := differentiableAt_eulerEOSPressure hv.1.ne' hcd hsE_ne
    have hv_d := (hasFDerivAt_eulerVelocity hv.1.ne').differentiableAt
    have hF1_d : DifferentiableAt ℝ (eulerCompleteFlux (perfectGasEntropy γ)) v := by
      rw [differentiableAt_pi]
      have hdiv_d : DifferentiableAt ℝ (fun V : Fin 3 → ℝ ↦ V 1 ^ 2 / V 0) v :=
        ((((eulerProj 1).differentiableAt (x := v)).pow 2).fun_mul
          (((eulerProj 0).differentiableAt (x := v)).fun_inv hv.1.ne')).congr_of_eventuallyEq
          (Eventually.of_forall fun V ↦ (div_eq_mul_inv (V 1 ^ 2) (V 0)).symm)
      refine fin3_forall (eulerProj 1).differentiableAt (hdiv_d.add hp_d)
        (((eulerProj 2).differentiableAt.add hp_d).mul hv_d)
    exact ⟨hη_d, differentiableAt_pi.mpr fun _ ↦ hF1_d, differentiableAt_pi.mpr fun _ ↦ hq1_d⟩
  · intro v hv _ w
    obtain ⟨hcd, _, hsE_eq, _, _, _, _, _, _⟩ :=
      perfectGasEntropy_partials hγ.ne' hv.1 hv.2
    have hsE_ne :
        Thermodynamics.sE (perfectGasEntropy γ) (v 0) (eulerSpecInternalEnergy v) ≠ 0 := by
      rw [hsE_eq]; exact one_div_ne_zero (mul_ne_zero (sub_pos.mpr hγ).ne' hv.2.ne')
    exact fderiv_eulerMathEntropyEOS_fderiv_eulerCompleteFlux_apply hv.1.ne' hcd hsE_ne w

private def argonContactLayer : NeuralNetwork.AffineLayer 2 3 :=
  ⟨Matrix.of ![![-1, 1], ![-1, 1], ![-(1 / 2), 1 / 2]], ![4, 4, 7 / 2]⟩

private lemma argonContactNN_eval (t x : ℝ) :
    annSpaceTimeField (NeuralNetwork.ANN.single argonContactLayer) Real.tanh (d := 1)
      (NeuralNetwork.ANN.inDim_single argonContactLayer)
      (NeuralNetwork.ANN.outDim_single argonContactLayer) (t, fun _ ↦ x) =
      ![4 + x - t, 4 + x - t, 3 / 2 + (4 + x - t) / 2] := by
  have h0 : Fin.cons (α := fun _ ↦ ℝ) t (fun _ : Fin 1 ↦ x) 0 = t := rfl
  have h1 : Fin.cons (α := fun _ ↦ ℝ) t (fun _ : Fin 1 ↦ x) 1 = x := rfl
  ext p
  rw [annSpaceTimeField_def, NeuralNetwork.ANN.realizeAt_apply]
  have hreal := congr_fun (NeuralNetwork.ANN.realize_single argonContactLayer Real.tanh
    (NeuralNetwork.castVec (NeuralNetwork.ANN.inDim_single argonContactLayer)
      (Fin.cons (α := fun _ ↦ ℝ) t (fun _ ↦ x))))
    (Fin.cast (NeuralNetwork.ANN.outDim_single argonContactLayer).symm p)
  refine hreal.trans ?_
  have hcast : argonContactLayer.eval (NeuralNetwork.castVec
        (NeuralNetwork.ANN.inDim_single argonContactLayer)
        (Fin.cons (α := fun _ ↦ ℝ) t (fun _ ↦ x)))
      (Fin.cast (NeuralNetwork.ANN.outDim_single argonContactLayer).symm p) =
      argonContactLayer.eval (Fin.cons (α := fun _ ↦ ℝ) t (fun _ ↦ x)) p := rfl
  refine hcast.trans ?_
  fin_cases p <;>
    simp [argonContactLayer, NeuralNetwork.AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, h0, h1] <;> ring

private lemma integral_affine_one (α β a b : ℝ) :
    ∫ r in a..b, (α * r + β) = α * (b ^ 2 - a ^ 2) / 2 + β * (b - a) := by
  have hd : ∀ r ∈ uIcc a b,
      HasDerivAt (fun s : ℝ ↦ α * (s * s / 2) + β * s) (α * r + β) r := fun r _ ↦ by
    have hid := hasDerivAt_id' r
    convert (((hid.mul hid).div_const 2).const_mul α).add (hid.const_mul β) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_const.mul continuous_id).add continuous_const |>.intervalIntegrable a b)]
  ring

private lemma eulerCompleteFlux_argon_contact {γ t x : ℝ} (hγ : 1 < γ) (htx : 0 < 4 + x - t) :
    eulerCompleteFlux (perfectGasEntropy γ) (eulerContactWave argonGamma t x) =
      ![4 + x - t, 4 + x - t + (γ - 1) * (3 / 2), (4 + x - t) / 2 + 3 / 2 * γ] := by
  have hρ : 0 < 4 + x - t := htx
  have h0 : eulerContactWave argonGamma t x 0 = 4 + x - t := by
    simp [eulerContactWave_def, eulerStateOfPrim_def]
  have h1 : eulerContactWave argonGamma t x 1 = 4 + x - t := by
    simp [eulerContactWave_def, eulerStateOfPrim_def]
  have h2 : eulerContactWave argonGamma t x 2 = 3 / 2 + (4 + x - t) / 2 := by
    change eulerTotalEnergy (eulerContactWave argonGamma t x) = 3 / 2 + (4 + x - t) / 2
    rw [eulerContactWave_def, eulerTotalEnergy_eulerStateOfPrim, argonGamma_def]
    field_simp [hρ.ne']; ring
  have he : eulerSpecInternalEnergy (eulerContactWave argonGamma t x) =
      3 / (2 * (4 + x - t)) := by
    rw [eulerContactWave_def, eulerSpecInternalEnergy_eulerStateOfPrim hρ.ne' 1 _, argonGamma_def]
    field_simp [hρ.ne']; ring
  have he_pos : 0 < eulerSpecInternalEnergy (eulerContactWave argonGamma t x) := by
    rw [he]; positivity
  obtain ⟨_, _, _, _, _, _, _, hp, _⟩ :=
    perfectGasEntropy_partials hγ.ne' hρ he_pos
  have hp_eq : eulerEOSPressure (perfectGasEntropy γ) (eulerContactWave argonGamma t x) =
      (γ - 1) * (3 / 2) := by
    rw [eulerEOSPressure_def, h0, hp, he]; field_simp [hρ.ne']
  refine fin3_funext ?_ ?_ ?_
  · rw [eulerCompleteFlux_zero, h1]; rfl
  · rw [eulerCompleteFlux_one, h0, h1, hp_eq]
    change (4 + x - t) ^ 2 / (4 + x - t) + (γ - 1) * (3 / 2) = 4 + x - t + (γ - 1) * (3 / 2)
    field_simp [hρ.ne']
  · rw [eulerCompleteFlux_two, h0, h1, h2, hp_eq]
    change (3 / 2 + (4 + x - t) / 2 + (γ - 1) * (3 / 2)) * ((4 + x - t) / (4 + x - t)) =
      (4 + x - t) / 2 + 3 / 2 * γ
    field_simp [hρ.ne']; ring

/-- **End-to-end joint Argon inverse-cvPINN witness**:
On `unitTwoByTwoMesh` with complete-EOS 1D Euler closed by `perfectGasEntropy`, partial state
observations `(ρ, M)` (`obsProj`), and the Table 6 (`tab:inv`) weights $\varepsilon_R = 100$ and
$\varepsilon_{\mathrm{data}} = 0.1$:
1. `(perfectGasEntropy argonGamma, eulerCompleteFlux ...)` forms a genuine `IsEntropyFluxPairOn`
   on `eulerPosDomain`.
2. A genuine non-constant `NeuralNetwork.ANN` solution field `u_NN` stays in `eulerPosDomain` on
   $[0, 1] \times [0, 1]$.
3. Together `(u_NN, perfectGasEntropy argonGamma)` achieves exact global minimum `0` (`IsMinOn`)
   across ALL components of `regularizedInverseCvPINNLossOn` (conservation residuals, Gauss-theorem
   entropy balance integrals, discrete TVD, partial observations, and thermodynamic EOS penalty).
4. Both the inadmissible $\gamma = 1/2$ EOS and the wrong-admissible $\gamma = 7/5$ EOS incur
   strictly positive regularized inverse loss. -/
theorem argon_inverse_cvpinn_end_to_end_witness :
    ∃ (Φ_u : NeuralNetwork.ANN) (hin : Φ_u.inDim = 2) (hout : Φ_u.outDim = 3),
      let m := unitTwoByTwoMesh
      let s_ar := perfectGasEntropy argonGamma
      let u_true : ℝ → ℝ → Fin 3 → ℝ := eulerContactWave argonGamma
      let u_NN : ℝ → ℝ → Fin 3 → ℝ :=
        fun t x ↦ annSpaceTimeField Φ_u Real.tanh (d := 1) hin hout (t, fun _ ↦ x)
      let u_field : (ℝ × ℝ) → Fin 3 → ℝ := fun tx ↦ u_NN tx.1 tx.2
      let u₀ : ℝ → Fin 3 → ℝ := fun x ↦ u_true 0 x
      let gEast : ℝ → Fin 3 → ℝ := fun t ↦ eulerCompleteFlux s_ar (u_true t 1)
      let gWest : ℝ → Fin 3 → ℝ := fun t ↦ -eulerCompleteFlux s_ar (u_true t 0)
      let qEast : ℝ → ℝ := fun t ↦ eulerMathEntropyFluxEOS s_ar (u_true t 1)
      let qWest : ℝ → ℝ := fun t ↦ -eulerMathEntropyFluxEOS s_ar (u_true t 0)
      let forwardLoss : ((ℝ × ℝ) → Fin 3 → ℝ) → (ℝ → ℝ → ℝ) → ℝ := fun v s ↦
        cartesianForwardCvPINNLoss m (eulerCompleteFlux s) (eulerMathEntropyEOS s)
          (eulerMathEntropyFluxEOS s) u₀ true true gEast gWest qEast qWest 1 1
          (fun t x ↦ v (t, x))
      let obsProj : (Fin 3 → ℝ) → (Fin 2 → ℝ) := fun U ↦ ![U 0, U 1]
      let obs_x : Fin m.Nx × Fin m.Nt → ℝ × ℝ := fun c ↦ (m.tCenter c.2, m.xCenter c.1)
      let obs_u : Fin m.Nx × Fin m.Nt → EuclideanSpace ℝ (Fin 2) :=
        fun c ↦ WithLp.toLp 2 (obsProj (u_true (m.tCenter c.2) (m.xCenter c.1)))
      let pts_eos : Fin m.Nx × Fin m.Nt → ℝ × ℝ := fun c ↦
        let U := u_true (m.tCenter c.2) (m.xCenter c.1)
        (U 0, eulerSpecInternalEnergy U)
      IsEntropyFluxPairOn eulerPosDomain
        (fun v (_ : Fin 1) ↦ eulerCompleteFlux s_ar v)
        (eulerMathEntropyEOS s_ar)
        (fun v (_ : Fin 1) ↦ eulerMathEntropyFluxEOS s_ar v) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1, u_field (t, x) ∈ eulerPosDomain) ∧
      regularizedInverseCvPINNLossOn 100 (1 / 10) forwardLoss obsProj obs_x obs_u pts_eos
        u_field s_ar = 0 ∧
      IsMinOn (fun p : ((ℝ × ℝ → Fin 3 → ℝ) × (ℝ → ℝ → ℝ)) ↦
        regularizedInverseCvPINNLossOn 100 (1 / 10) forwardLoss obsProj obs_x obs_u pts_eos
          p.1 p.2) Set.univ (u_field, s_ar) ∧
      0 < regularizedInverseCvPINNLossOn 100 (1 / 10) forwardLoss obsProj obs_x obs_u pts_eos
        u_field (perfectGasEntropy (1 / 2)) ∧
      0 < regularizedInverseCvPINNLossOn 100 (1 / 10) forwardLoss obsProj obs_x obs_u pts_eos
        u_field (perfectGasEntropy (7 / 5)) := by
  refine ⟨NeuralNetwork.ANN.single argonContactLayer,
    NeuralNetwork.ANN.inDim_single argonContactLayer,
    NeuralNetwork.ANN.outDim_single argonContactLayer, ?_⟩
  intro m s_ar u_true u_NN u_field u₀ gEast gWest qEast qWest forwardLoss
    obsProj obs_x obs_u pts_eos
  have hγ_ar : 1 < argonGamma := by norm_num [argonGamma_def]
  have hu_match : ∀ t x : ℝ, 0 < 4 + x - t → u_NN t x = u_true t x := fun t x htx ↦ by
    rw [show u_NN t x = ![4 + x - t, 4 + x - t, 3 / 2 + (4 + x - t) / 2] from
      argonContactNN_eval t x]
    refine fin3_funext rfl (by simp [u_true, eulerContactWave_def, eulerStateOfPrim_def]) ?_
    change 3 / 2 + (4 + x - t) / 2 = eulerTotalEnergy (u_true t x)
    rw [show u_true t x = eulerContactWave argonGamma t x from rfl, eulerContactWave_def,
      eulerTotalEnergy_eulerStateOfPrim, argonGamma_def]
    field_simp [htx.ne']; ring
  have hu_Icc : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1, u_field (t, x) = u_true t x :=
    fun t ht x hx ↦ hu_match t x (by linarith [ht.2, hx.1])
  have hx_int : ∀ (f : (Fin 3 → ℝ) → ℝ) {τ a b : ℝ},
      τ ∈ Icc (0 : ℝ) 1 → a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
      ∫ x in a..b, f (u_field (τ, x)) = ∫ x in a..b, f (u_true τ x) := by
    intro f τ a b hτ ha hb
    exact intervalIntegral.integral_congr fun x hx ↦ by
      rw [hu_Icc τ hτ x (uIcc_subset_Icc ha hb hx)]
  have ht_int : ∀ (f : (Fin 3 → ℝ) → ℝ) {ξ a b : ℝ},
      ξ ∈ Icc (0 : ℝ) 1 → a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
      ∫ t in a..b, f (u_field (t, ξ)) = ∫ t in a..b, f (u_true t ξ) := by
    intro f ξ a b hξ ha hb
    exact intervalIntegral.integral_congr fun t ht ↦ by
      rw [hu_Icc t (uIcc_subset_Icc ha hb ht) ξ hξ]
  have hu_pos : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1, u_field (t, x) ∈ eulerPosDomain := by
    intro t ht x hx
    rw [hu_Icc t ht x hx]
    exact (eulerContactWave_props hγ_ar (by linarith [ht.2, hx.1])).1
  have hcons : ∀ (i : Fin m.Nx) (n : Fin m.Nt) (p : Fin 3),
      cartesianCellResidual m (eulerCompleteFlux s_ar) u₀ true true gEast gWest
        (fun t x ↦ u_field (t, x)) i n p = 0 := by
    have hF_exact : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1,
        eulerCompleteFlux s_ar (u_true t x) =
          ![4 + x - t, 5 + x - t, argonGamma / (argonGamma - 1) + (4 + x - t) / 2] :=
      fun t ht x hx ↦ (eulerContactWave_props hγ_ar (by linarith [ht.2, hx.1])).2.2.2.2.2.2
    have h_ux : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
        (∫ x in a..b, u_true τ x 0 = (b ^ 2 - a ^ 2) / 2 + (4 - τ) * (b - a)) ∧
        (∫ x in a..b, u_true τ x 1 = (b ^ 2 - a ^ 2) / 2 + (4 - τ) * (b - a)) ∧
        (∫ x in a..b, u_true τ x 2 =
          (1 / 2) * (b ^ 2 - a ^ 2) / 2 + (1 / (argonGamma - 1) + (4 - τ) / 2) * (b - a)) := by
      intro τ hτ a ha b hb
      refine ⟨?_, ?_, ?_⟩
      · have heq : (fun x ↦ u_true τ x 0) = fun x ↦ 1 * x + (4 - τ) := funext fun x ↦ by
          simp [u_true, eulerContactWave_def, eulerStateOfPrim_def]; ring
        rw [heq, integral_affine_one]; ring
      · have heq : (fun x ↦ u_true τ x 1) = fun x ↦ 1 * x + (4 - τ) := funext fun x ↦ by
          simp [u_true, eulerContactWave_def, eulerStateOfPrim_def]; ring
        rw [heq, integral_affine_one]; ring
      · have heq : Set.EqOn (fun x ↦ u_true τ x 2)
            (fun x ↦ (1 / 2 : ℝ) * x + (1 / (argonGamma - 1) + (4 - τ) / 2)) (uIcc a b) :=
          fun x hx ↦ by
            have hxI := uIcc_subset_Icc ha hb hx
            dsimp only [u_true]
            rw [(eulerContactWave_props hγ_ar (by linarith [hτ.2, hxI.1])).2.2.2.1]; ring
        rw [intervalIntegral.integral_congr heq, integral_affine_one]
    have h_Ft : ∀ ξ ∈ Icc (0 : ℝ) 1, ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
        (∫ t in a..b, eulerCompleteFlux s_ar (u_true t ξ) 0 =
          (-1) * (b ^ 2 - a ^ 2) / 2 + (4 + ξ) * (b - a)) ∧
        (∫ t in a..b, eulerCompleteFlux s_ar (u_true t ξ) 1 =
          (-1) * (b ^ 2 - a ^ 2) / 2 + (5 + ξ) * (b - a)) ∧
        (∫ t in a..b, eulerCompleteFlux s_ar (u_true t ξ) 2 =
          (-1 / 2) * (b ^ 2 - a ^ 2) / 2 +
            (argonGamma / (argonGamma - 1) + (4 + ξ) / 2) * (b - a)) := by
      intro ξ hξ a ha b hb
      refine ⟨?_, ?_, ?_⟩
      · have heq : Set.EqOn (fun t ↦ eulerCompleteFlux s_ar (u_true t ξ) 0)
            (fun t ↦ (-1 : ℝ) * t + (4 + ξ)) (uIcc a b) := fun t ht ↦ by
          have htI := uIcc_subset_Icc ha hb ht
          dsimp only; rw [hF_exact t htI ξ hξ]; simp; ring
        rw [intervalIntegral.integral_congr heq, integral_affine_one]
      · have heq : Set.EqOn (fun t ↦ eulerCompleteFlux s_ar (u_true t ξ) 1)
            (fun t ↦ (-1 : ℝ) * t + (5 + ξ)) (uIcc a b) := fun t ht ↦ by
          have htI := uIcc_subset_Icc ha hb ht
          dsimp only; rw [hF_exact t htI ξ hξ]; simp; ring
        rw [intervalIntegral.integral_congr heq, integral_affine_one]
      · have heq : Set.EqOn (fun t ↦ eulerCompleteFlux s_ar (u_true t ξ) 2)
            (fun t ↦ (-1 / 2 : ℝ) * t + (argonGamma / (argonGamma - 1) + (4 + ξ) / 2))
            (uIcc a b) := fun t ht ↦ by
          have htI := uIcc_subset_Icc ha hb ht
          dsimp only; rw [hF_exact t htI ξ hξ]; simp; ring
        rw [intervalIntegral.integral_congr heq, integral_affine_one]
    intro i n p
    have hxi0 : m.xFace i ∈ Icc (0 : ℝ) 1 := m.xFace_mem_Icc i.isLt.le
    have hxi1 : m.xFace (i + 1) ∈ Icc (0 : ℝ) 1 := m.xFace_mem_Icc (Nat.succ_le_of_lt i.isLt)
    have htn0 : m.tFace n ∈ Icc (0 : ℝ) 1 := m.tFace_mem_Icc n.isLt.le
    have htn1 : m.tFace (n + 1) ∈ Icc (0 : ℝ) 1 := m.tFace_mem_Icc (Nat.succ_le_of_lt n.isLt)
    have hN_eq : ∫ x in (m.xFace i)..(m.xFace (i + 1)), u_field (m.tFace (n + 1), x) p =
        ∫ x in (m.xFace i)..(m.xFace (i + 1)), u_true (m.tFace (n + 1)) x p :=
      hx_int (fun v ↦ v p) htn1 hxi0 hxi1
    have hS_eq : (if n.val = 0 then
          ∫ x in (m.xFace i)..(m.xFace (i + 1)), u₀ x p
        else ∫ x in (m.xFace i)..(m.xFace (i + 1)), u_field (m.tFace n, x) p) =
        ∫ x in (m.xFace i)..(m.xFace (i + 1)), u_true (m.tFace n) x p := by
      split_ifs with h
      · simp_rw [u₀, h, m.tFace_zero]
      · exact hx_int (fun v ↦ v p) htn0 hxi0 hxi1
    have hE_eq : (if i.val + 1 = m.Nx ∧ true then
          ∫ t in (m.tFace n)..(m.tFace (n + 1)), gEast t p
        else ∫ t in (m.tFace n)..(m.tFace (n + 1)),
          eulerCompleteFlux s_ar (u_field (t, m.xFace (i + 1))) p) =
        ∫ t in (m.tFace n)..(m.tFace (n + 1)),
          eulerCompleteFlux s_ar (u_true t (m.xFace (i + 1))) p := by
      split_ifs with h
      · have hxN : m.xFace (i + 1) = 1 := by rw [h.1]; exact m.xFace_Nx
        simp_rw [gEast, hxN]
      · exact ht_int (fun v ↦ eulerCompleteFlux s_ar v p) hxi1 htn0 htn1
    have hW_eq : (if i.val = 0 ∧ true then
          ∫ t in (m.tFace n)..(m.tFace (n + 1)), gWest t p
        else -(∫ t in (m.tFace n)..(m.tFace (n + 1)),
          eulerCompleteFlux s_ar (u_field (t, m.xFace i)) p)) =
        -(∫ t in (m.tFace n)..(m.tFace (n + 1)),
          eulerCompleteFlux s_ar (u_true t (m.xFace i)) p) := by
      split_ifs with h
      · have hx0 : m.xFace i = 0 := by rw [h.1]; exact m.xFace_zero
        simp_rw [gWest, hx0, Pi.neg_apply, intervalIntegral.integral_neg]
      · exact congrArg Neg.neg (ht_int (fun v ↦ eulerCompleteFlux s_ar v p) hxi0 htn0 htn1)
    rw [cartesianCellResidual_def, hN_eq, hS_eq, hE_eq, hW_eq]
    clear hN_eq hS_eq hE_eq hW_eq
    obtain ⟨hxN0, hxN1, hxN2⟩ :=
      h_ux (m.tFace (n + 1)) htn1 (m.xFace i) hxi0 (m.xFace (i + 1)) hxi1
    obtain ⟨hxS0, hxS1, hxS2⟩ :=
      h_ux (m.tFace n) htn0 (m.xFace i) hxi0 (m.xFace (i + 1)) hxi1
    obtain ⟨htE0, htE1, htE2⟩ :=
      h_Ft (m.xFace (i + 1)) hxi1 (m.tFace n) htn0 (m.tFace (n + 1)) htn1
    obtain ⟨htW0, htW1, htW2⟩ :=
      h_Ft (m.xFace i) hxi0 (m.tFace n) htn0 (m.tFace (n + 1)) htn1
    revert p; refine fin3_forall ?_ ?_ ?_
    · rw [hxN0, hxS0, htE0, htW0]; ring
    · rw [hxN1, hxS1, htE1, htW1]; ring
    · rw [hxN2, hxS2, htE2, htW2]; ring
  have hent : ∀ (i : Fin m.Nx) (n : Fin m.Nt),
      cartesianCellEntropyIntegral m (eulerMathEntropyEOS s_ar) (eulerMathEntropyFluxEOS s_ar)
        u₀ true true qEast qWest (fun t x ↦ u_field (t, x)) i n ≤ 0 := by
    intro i n
    have ht_lt : m.tFace n < m.tFace (n + 1) := m.tFace_strictMono (Nat.lt_succ_self _)
    have hx_lt : m.xFace i < m.xFace (i + 1) := m.xFace_strictMono (Nat.lt_succ_self _)
    let L := cartesianCell1DEquiv ht_lt hx_lt
    let p₀ := spaceTimeCoord (m.tFace n) ![m.xFace i]
    let uVec : (Fin 2 → ℝ) → Fin 3 → ℝ := fun z ↦ u_true (z 0) (z 1)
    let uAff : (Fin 2 → ℝ) → Fin 3 → ℝ :=
      fun z ↦ ![4 + z 1 - z 0, 4 + z 1 - z 0, 3 / 2 + (4 + z 1 - z 0) / 2]
    let η := eulerMathEntropyEOS s_ar
    let q : (Fin 3 → ℝ) → Fin 1 → ℝ := fun v _ ↦ eulerMathEntropyFluxEOS s_ar v
    let F : (Fin 3 → ℝ) → Fin 1 → Fin 3 → ℝ := fun v _ ↦ eulerCompleteFlux s_ar v
    have hpair := isEntropyFluxPairOn_eulerCompleteFlux_perfectGas hγ_ar
    have hcell_sub : ∀ z ∈ (fun v ↦ p₀ + L v) '' Set.Icc (0 : Fin 2 → ℝ) 1,
        z 0 ∈ Icc (0 : ℝ) 1 ∧ z 1 ∈ Icc (0 : ℝ) 1 := by
      rintro z ⟨v, hv, rfl⟩
      have htn0 : m.tFace n ∈ Icc (0 : ℝ) 1 := m.tFace_mem_Icc n.isLt.le
      have htn1 : m.tFace (n + 1) ∈ Icc (0 : ℝ) 1 := m.tFace_mem_Icc (Nat.succ_le_of_lt n.isLt)
      have hxi0 : m.xFace i ∈ Icc (0 : ℝ) 1 := m.xFace_mem_Icc i.isLt.le
      have hxi1 : m.xFace (i + 1) ∈ Icc (0 : ℝ) 1 := m.xFace_mem_Icc (Nat.succ_le_of_lt i.isLt)
      have hv0 : v 0 ∈ Icc (0 : ℝ) 1 := ⟨hv.1 0, hv.2 0⟩
      have hv1 : v 1 ∈ Icc (0 : ℝ) 1 := ⟨hv.1 1, hv.2 1⟩
      have hp1 : p₀ 1 = m.xFace i := spaceTimeCoord_succ (m.tFace n) ![m.xFace i] 0
      constructor
      · simp only [Pi.add_apply, p₀, spaceTimeCoord_zero, L, cartesianCell1DEquiv_apply,
          Matrix.cons_val_zero]
        constructor <;> nlinarith [htn0.1, htn1.2, hv0.1, hv0.2, ht_lt]
      · simp only [Pi.add_apply, hp1, L, cartesianCell1DEquiv_apply, Matrix.cons_val_one,
          Matrix.cons_val_zero]
        constructor <;> nlinarith [hxi0.1, hxi1.2, hv1.1, hv1.2, hx_lt]
    have huVec_eqOn : ∀ z : Fin 2 → ℝ, 0 < 4 + z 1 - z 0 → uVec z = uAff z := fun z hz ↦ by
      have hp' := eulerContactWave_props hγ_ar hz
      refine fin3_funext ?_ ?_ ?_
      · exact hp'.2.1
      · exact hp'.2.2.1
      · rw [show uVec z 2 = eulerContactWave argonGamma (z 0) (z 1) 2 from rfl, hp'.2.2.2.1,
          argonGamma_def]
        change 1 / (5 / 3 - 1) + (4 + z 1 - z 0) / 2 = 3 / 2 + (4 + z 1 - z 0) / 2
        norm_num
    have huAff_diff : ∀ z : Fin 2 → ℝ, DifferentiableAt ℝ uAff z := by
      intro z; rw [differentiableAt_pi]
      let proj0 : (Fin 2 → ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
      let proj1 : (Fin 2 → ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
      have hd0 : DifferentiableAt ℝ proj0 z := proj0.differentiableAt
      have hd1 : DifferentiableAt ℝ proj1 z := proj1.differentiableAt
      have hlin : DifferentiableAt ℝ (fun w : Fin 2 → ℝ ↦ 4 + w 1 - w 0) z :=
        ((differentiableAt_const (4 : ℝ)).add hd1).sub hd0
      have h2 : DifferentiableAt ℝ (fun w : Fin 2 → ℝ ↦ 3 / 2 + (4 + w 1 - w 0) / 2) z :=
        ((differentiableAt_const (3 / 2 : ℝ)).add (hlin.mul_const (1 / 2 : ℝ)))
          |>.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
            simp only [Pi.add_apply]; ring)
      exact fin3_forall hlin hlin h2
    have huVec_diff : ∀ z : Fin 2 → ℝ, 0 < 4 + z 1 - z 0 → DifferentiableAt ℝ uVec z := by
      intro z htx
      have hcont : Continuous (fun w : Fin 2 → ℝ ↦ 4 + w 1 - w 0) :=
        (continuous_const.add (continuous_apply 1)).sub (continuous_apply 0)
      have hopen : ∀ᶠ w in 𝓝 z, 0 < 4 + w 1 - w 0 := (isOpen_Ioi.preimage hcont).mem_nhds htx
      exact (huAff_diff z).congr_of_eventuallyEq (hopen.mono fun w hw ↦ huVec_eqOn w hw)
    have hU_mem : ∀ z : Fin 2 → ℝ, 0 < 4 + z 1 - z 0 → uVec z ∈ eulerPosDomain := fun z hz ↦
      (eulerContactWave_props hγ_ar hz).1
    have hdiv_zero : ∀ z : Fin 2 → ℝ, z 0 ∈ Ioo (-1 : ℝ) 2 → z 1 ∈ Ioo (-1 : ℝ) 2 →
        spaceTimeDiv (extendedEntropyFlux η q uVec) z = 0 := by
      intro z hz0 hz1
      have htx : 0 < 4 + z 1 - z 0 := by linarith [hz0.2, hz1.1]
      have hopen : ∀ᶠ w : Fin 2 → ℝ in 𝓝 z, 0 < 4 + w 1 - w 0 := by
        have hcont : Continuous (fun w : Fin 2 → ℝ ↦ 4 + w 1 - w 0) :=
          (continuous_const.add (continuous_apply 1)).sub (continuous_apply 0)
        exact (isOpen_Ioi.preimage hcont).mem_nhds htx
      have hc' : spaceTimeCoord (timeOfCoord z) (spaceOfCoord z) = z :=
        spaceTimeCoord_timeOfCoord_spaceOfCoord z
      have hF_z := (hpair.2.2.1 (uVec z) (hU_mem z htx)).2.1
      have hclaw : spaceTimeFluxDiv (extendedFlux F uVec) z = 0 := by
        rw [← hc', spaceTimeFluxDiv_extendedFlux_eq (by simpa only [hc'] using huVec_diff z htx)
          (by simpa only [hc'] using hF_z)]
        have ht_nh : ∀ᶠ s in 𝓝 (timeOfCoord z),
            0 < 4 + spaceTimeCoord s (spaceOfCoord z) 1 -
              spaceTimeCoord s (spaceOfCoord z) 0 :=
          (hasDerivAt_spaceTimeCoord_time (timeOfCoord z) (spaceOfCoord z)).continuousAt.tendsto
            |>.eventually (by rwa [hc'])
        have hx_nh : ∀ᶠ y : Fin 1 → ℝ in 𝓝 (spaceOfCoord z),
            0 < 4 + spaceTimeCoord (timeOfCoord z) y 1 -
              spaceTimeCoord (timeOfCoord z) y 0 :=
          (hasFDerivAt_spaceTimeCoord_space (timeOfCoord z)
            (spaceOfCoord z)).continuousAt.tendsto |>.eventually (by rwa [hc'])
        let r0 : (Fin 1 → ℝ) →L[ℝ] ℝ :=
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
        have hr0 : HasFDerivAt (fun y : Fin 1 → ℝ ↦ y 0) r0 (spaceOfCoord z) := r0.hasFDerivAt
        refine funext (fin3_forall ?_ ?_ ?_)
        · rw [Pi.zero_apply, spatialFluxDiv_apply, Fin.sum_univ_one]
          have htu0 : (fun s ↦ uVec (spaceTimeCoord s (spaceOfCoord z)) 0) =ᶠ[𝓝 (timeOfCoord z)]
              fun s ↦ 4 + z 1 - s := ht_nh.mono fun s hs ↦ by
            have hp' := eulerContactWave_props hγ_ar hs
            exact hp'.2.1
          have hxF0 : (fun y : Fin 1 → ℝ ↦ F (uVec (spaceTimeCoord (timeOfCoord z) y)) 0 0) =ᶠ[
              𝓝 (spaceOfCoord z)] fun y ↦ 4 + y 0 - z 0 := hx_nh.mono fun y hy ↦ by
            dsimp only [F, uVec]; rw [(eulerContactWave_props hγ_ar hy).2.2.2.2.2.2]; rfl
          rw [htu0.deriv_eq, hxF0.fderiv_eq]
          have hd1 : HasDerivAt (fun s : ℝ ↦ 4 + z 1 - s) (-1) (timeOfCoord z) :=
            ((hasDerivAt_id' _).const_sub _).congr_deriv (by ring)
          have hf1 : HasFDerivAt (fun y : Fin 1 → ℝ ↦ 4 + y 0 - z 0) r0 (spaceOfCoord z) :=
            (((hasFDerivAt_const (4 : ℝ) (spaceOfCoord z)).add hr0).sub
              (hasFDerivAt_const (z 0) (spaceOfCoord z))).congr_fderiv
              (ContinuousLinearMap.ext fun w ↦ by simp [r0])
          rw [hd1.deriv, hf1.fderiv]; simp [r0]
        · rw [Pi.zero_apply, spatialFluxDiv_apply, Fin.sum_univ_one]
          have htu1 : (fun s ↦ uVec (spaceTimeCoord s (spaceOfCoord z)) 1) =ᶠ[𝓝 (timeOfCoord z)]
              fun s ↦ 4 + z 1 - s := ht_nh.mono fun s hs ↦ by
            have hp' := eulerContactWave_props hγ_ar hs
            exact hp'.2.2.1
          have hxF1 : (fun y : Fin 1 → ℝ ↦ F (uVec (spaceTimeCoord (timeOfCoord z) y)) 0 1) =ᶠ[
              𝓝 (spaceOfCoord z)] fun y ↦ 5 + y 0 - z 0 := hx_nh.mono fun y hy ↦ by
            dsimp only [F, uVec]; rw [(eulerContactWave_props hγ_ar hy).2.2.2.2.2.2]; rfl
          rw [htu1.deriv_eq, hxF1.fderiv_eq]
          have hd1 : HasDerivAt (fun s : ℝ ↦ 4 + z 1 - s) (-1) (timeOfCoord z) :=
            ((hasDerivAt_id' _).const_sub _).congr_deriv (by ring)
          have hf1 : HasFDerivAt (fun y : Fin 1 → ℝ ↦ 5 + y 0 - z 0) r0 (spaceOfCoord z) :=
            (((hasFDerivAt_const (5 : ℝ) (spaceOfCoord z)).add hr0).sub
              (hasFDerivAt_const (z 0) (spaceOfCoord z))).congr_fderiv
              (ContinuousLinearMap.ext fun w ↦ by simp [r0])
          rw [hd1.deriv, hf1.fderiv]; simp [r0]
        · rw [Pi.zero_apply, spatialFluxDiv_apply, Fin.sum_univ_one]
          have htu2 : (fun s ↦ uVec (spaceTimeCoord s (spaceOfCoord z)) 2) =ᶠ[𝓝 (timeOfCoord z)]
              fun s ↦ 1 / (argonGamma - 1) + (4 + z 1 - s) / 2 := ht_nh.mono fun s hs ↦ by
            exact (eulerContactWave_props hγ_ar hs).2.2.2.1
          have hxF2 : (fun y : Fin 1 → ℝ ↦ F (uVec (spaceTimeCoord (timeOfCoord z) y)) 0 2) =ᶠ[
              𝓝 (spaceOfCoord z)] fun y ↦ argonGamma / (argonGamma - 1) + (4 + y 0 - z 0) / 2 :=
            hx_nh.mono fun y hy ↦ by
              dsimp only [F, uVec]; rw [(eulerContactWave_props hγ_ar hy).2.2.2.2.2.2]; rfl
          rw [htu2.deriv_eq, hxF2.fderiv_eq]
          have hd1 : HasDerivAt (fun s : ℝ ↦ 1 / (argonGamma - 1) + (4 + z 1 - s) / 2) (-1 / 2)
              (timeOfCoord z) := by
            have h := (((hasDerivAt_id' (timeOfCoord z)).const_sub (4 + z 1)).div_const 2).const_add
              (1 / (argonGamma - 1))
            simpa using h.congr_deriv (by ring)
          have hsub : HasFDerivAt (fun y : Fin 1 → ℝ ↦ 4 + y 0 - z 0) r0 (spaceOfCoord z) :=
            (((hasFDerivAt_const (4 : ℝ) (spaceOfCoord z)).add hr0).sub
              (hasFDerivAt_const (z 0) (spaceOfCoord z))).congr_fderiv
              (ContinuousLinearMap.ext fun w ↦ by simp [r0])
          have hf0 : HasFDerivAt
              (fun y : Fin 1 → ℝ ↦ argonGamma / (argonGamma - 1) + (4 + y 0 - z 0) * (1 / 2))
              (0 + (1 / 2 : ℝ) • r0) (spaceOfCoord z) :=
            (hasFDerivAt_const (argonGamma / (argonGamma - 1)) (spaceOfCoord z)).add
              ((hsub.mul_const (1 / 2 : ℝ)).congr_fderiv
                (ContinuousLinearMap.ext fun w ↦ by simp [r0]))
          have hf1 : HasFDerivAt
              (fun y : Fin 1 → ℝ ↦ argonGamma / (argonGamma - 1) + (4 + y 0 - z 0) / 2)
              ((1 / 2 : ℝ) • r0) (spaceOfCoord z) :=
            (hf0.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by ring)).congr_fderiv
              (ContinuousLinearMap.ext fun w ↦ by simp [r0])
          rw [hd1.deriv, hf1.fderiv]; simp [r0]; ring
      exact spaceTimeDiv_extendedEntropyFlux_eq_zero_of_fluxDiv_eq_zero hpair
        (hU_mem z htx) (huVec_diff z htx) hclaw
    have hQ_cont : ContinuousOn (extendedEntropyFlux η q uVec)
        ((fun v ↦ p₀ + L v) '' Set.Icc (0 : Fin 2 → ℝ) 1) := by
      have hU_cont : ContinuousOn uVec ((fun v ↦ p₀ + L v) '' Set.Icc (0 : Fin 2 → ℝ) 1) :=
        fun z hz ↦ (huVec_diff z (by
          have hzb := hcell_sub z hz; linarith [hzb.1.2, hzb.2.1])).continuousAt.continuousWithinAt
      have hU_maps : MapsTo uVec ((fun v ↦ p₀ + L v) '' Set.Icc (0 : Fin 2 → ℝ) 1)
          eulerPosDomain := fun z hz ↦ by
        have hzb := hcell_sub z hz
        exact hU_mem z (by linarith [hzb.1.2, hzb.2.1])
      have hη_c : ContinuousOn η eulerPosDomain := fun v hv ↦
        (hpair.2.2.1 v hv).1.continuousAt.continuousWithinAt
      have hq_c : ContinuousOn q eulerPosDomain := fun v hv ↦
        (hpair.2.2.1 v hv).2.2.continuousAt.continuousWithinAt
      exact continuousOn_pi.mpr fun k ↦ Fin.cases (hη_c.comp hU_cont hU_maps)
        (fun j ↦ ((continuous_apply j).comp_continuousOn hq_c).comp hU_cont hU_maps) k
    have hQ_diff : ∀ v ∈ (Set.univ.pi fun _ : Fin 2 ↦ Set.Ioo (0 : ℝ) 1) \ (∅ : Set (Fin 2 → ℝ)),
        ∀ k : Fin 2, DifferentiableAt ℝ (fun w ↦ extendedEntropyFlux η q uVec w k) (p₀ + L v) := by
      intro v hv k
      have hv_icc : v ∈ Set.Icc (0 : Fin 2 → ℝ) 1 :=
        ⟨fun j ↦ (hv.1 j (Set.mem_univ _) |>.1).le, fun j ↦ (hv.1 j (Set.mem_univ _) |>.2).le⟩
      have hzb := hcell_sub (p₀ + L v) ⟨v, hv_icc, rfl⟩
      have hpos : 0 < 4 + (p₀ + L v) 1 - (p₀ + L v) 0 := by linarith [hzb.1.2, hzb.2.1]
      have hdz := hpair.2.2.1 (uVec (p₀ + L v)) (hU_mem (p₀ + L v) hpos)
      exact Fin.cases (hdz.1.comp _ (huVec_diff _ hpos))
        (fun j ↦ ((differentiableAt_pi.mp hdz.2.2) j).comp _ (huVec_diff _ hpos)) k
    have hmeas : MeasurableSet ((fun v ↦ p₀ + L v) '' Set.Icc (0 : Fin 2 → ℝ) 1) :=
      (isCompact_Icc.image (continuous_const.add L.continuous)).measurableSet
    have hi_ent : IntegrableOn (spaceTimeDiv (extendedEntropyFlux η q uVec))
        ((fun v ↦ p₀ + L v) '' Set.Icc (0 : Fin 2 → ℝ) 1) := by
      refine integrableOn_zero.congr_fun (fun z hz ↦ ?_) hmeas
      have hzb := hcell_sub z hz
      exact (hdiv_zero z ⟨by linarith [hzb.1.1], by linarith [hzb.1.2]⟩
        ⟨by linarith [hzb.2.1], by linarith [hzb.2.2]⟩).symm
    have hgauss : cellBoundaryFluxInt L p₀ (extendedEntropyFlux η q uVec) = 0 := by
      rw [cellBoundaryFluxInt_eq_integral_spaceTimeDiv L p₀ _ ∅ countable_empty hQ_cont hQ_diff
        hi_ent, setIntegral_congr_fun hmeas fun z hz ↦ by
        have hzb := hcell_sub z hz
        exact hdiv_zero z ⟨by linarith [hzb.1.1], by linarith [hzb.1.2]⟩
          ⟨by linarith [hzb.2.1], by linarith [hzb.2.2]⟩]
      simp
    have hcart : cartesianCellEntropyIntegral m η (eulerMathEntropyFluxEOS s_ar) u₀ true true
        qEast qWest (fun t x ↦ u_field (t, x)) i n =
        cellBoundaryFluxInt L p₀ (extendedEntropyFlux η q uVec) := by
      have hxi0 : m.xFace i ∈ Icc (0 : ℝ) 1 := m.xFace_mem_Icc i.isLt.le
      have hxi1 : m.xFace (i + 1) ∈ Icc (0 : ℝ) 1 := m.xFace_mem_Icc (Nat.succ_le_of_lt i.isLt)
      have htn0 : m.tFace n ∈ Icc (0 : ℝ) 1 := m.tFace_mem_Icc n.isLt.le
      have htn1 : m.tFace (n + 1) ∈ Icc (0 : ℝ) 1 := m.tFace_mem_Icc (Nat.succ_le_of_lt n.isLt)
      rw [cellBoundaryFluxInt_cartesian1D ht_lt hx_lt (extendedEntropyFlux η q uVec),
        cartesianCellEntropyIntegral_def, cartesianCellQuad_def]
      have hN : ∫ x in (m.xFace i)..(m.xFace (i + 1)), η (u_field (m.tFace (n + 1), x)) =
          ∫ x in (m.xFace i)..(m.xFace (i + 1)), η (u_true (m.tFace (n + 1)) x) :=
        hx_int η htn1 hxi0 hxi1
      have hS : (if n.val = 0 then ∫ x in (m.xFace i)..(m.xFace (i + 1)), η (u₀ x)
          else ∫ x in (m.xFace i)..(m.xFace (i + 1)), η (u_field (m.tFace n, x))) =
          ∫ x in (m.xFace i)..(m.xFace (i + 1)), η (u_true (m.tFace n) x) := by
        split_ifs with h
        · simp_rw [u₀, h, m.tFace_zero]
        · exact hx_int η htn0 hxi0 hxi1
      have hE : (if i.val + 1 = m.Nx ∧ true then ∫ t in (m.tFace n)..(m.tFace (n + 1)), qEast t
          else ∫ t in (m.tFace n)..(m.tFace (n + 1)),
            eulerMathEntropyFluxEOS s_ar (u_field (t, m.xFace (i + 1)))) =
          ∫ t in (m.tFace n)..(m.tFace (n + 1)), q (u_true t (m.xFace (i + 1))) 0 := by
        split_ifs with h
        · have hxN : m.xFace (i + 1) = 1 := by rw [h.1]; exact m.xFace_Nx
          simp_rw [qEast, q, hxN]
        · exact ht_int (eulerMathEntropyFluxEOS s_ar) hxi1 htn0 htn1
      have hW : (if i.val = 0 ∧ true then ∫ t in (m.tFace n)..(m.tFace (n + 1)), qWest t
          else -(∫ t in (m.tFace n)..(m.tFace (n + 1)),
            eulerMathEntropyFluxEOS s_ar (u_field (t, m.xFace i)))) =
          -(∫ t in (m.tFace n)..(m.tFace (n + 1)), q (u_true t (m.xFace i)) 0) := by
        split_ifs with h
        · have hx0 : m.xFace i = 0 := by rw [h.1]; exact m.xFace_zero
          simp_rw [qWest, q, hx0, intervalIntegral.integral_neg]
        · exact congrArg Neg.neg (ht_int (eulerMathEntropyFluxEOS s_ar) hxi0 htn0 htn1)
      have hex0 : ∀ τ : ℝ, (fun x : ℝ ↦ extendedEntropyFlux η q uVec (Fin.cons τ ![x]) 0) =
          fun x ↦ η (u_true τ x) := fun τ ↦ funext fun x ↦ by
        rw [extendedEntropyFlux_zero]; rfl
      have hex1 : ∀ x : ℝ, (fun t : ℝ ↦ extendedEntropyFlux η q uVec (Fin.cons t ![x]) 1) =
          fun t ↦ q (u_true t x) 0 := fun x ↦ funext fun t ↦ by
        rw [show (1 : Fin 2) = Fin.succ (0 : Fin 1) from rfl, extendedEntropyFlux_succ]; rfl
      rw [hN, hS, hE, hW, hex0, hex0, hex1, hex1]
      ring
    rw [hcart, hgauss]
  have htvd : ∀ (n : Fin (m.Nt - 1)) (p : Fin 3),
      discreteTV1D (fun i : Fin ((m.Nx - 1) + 1) ↦
        u_field (m.tCenter ⟨n.succ.val, by have := m.hNt; omega⟩,
          m.xCenter ⟨i.val, by have := m.hNx; omega⟩) p) ≤
      discreteTV1D (fun i : Fin ((m.Nx - 1) + 1) ↦
        u_field (m.tCenter ⟨n.castSucc.val, by have := m.hNt; omega⟩,
          m.xCenter ⟨i.val, by have := m.hNx; omega⟩) p) := by
    intro n p
    have hu_eval : ∀ t x : ℝ,
        u_field (t, x) = ![4 + x - t, 4 + x - t, 3 / 2 + (4 + x - t) / 2] :=
      fun t x ↦ argonContactNN_eval t x
    have hdiff : ∀ (t₁ t₀ x₁ x₀ : ℝ) (q : Fin 3),
        |u_field (t₁, x₁) q - u_field (t₁, x₀) q| =
          |u_field (t₀, x₁) q - u_field (t₀, x₀) q| := fun t₁ t₀ x₁ x₀ q ↦ by
      rw [hu_eval t₁ x₁, hu_eval t₁ x₀, hu_eval t₀ x₁, hu_eval t₀ x₀]
      revert q
      refine fin3_forall (congrArg abs ?_) (congrArg abs ?_) (congrArg abs ?_)
      · change (4 + x₁ - t₁) - (4 + x₀ - t₁) = (4 + x₁ - t₀) - (4 + x₀ - t₀); ring
      · change (4 + x₁ - t₁) - (4 + x₀ - t₁) = (4 + x₁ - t₀) - (4 + x₀ - t₀); ring
      · change (3 / 2 + (4 + x₁ - t₁) / 2) - (3 / 2 + (4 + x₀ - t₁) / 2) =
          (3 / 2 + (4 + x₁ - t₀) / 2) - (3 / 2 + (4 + x₀ - t₀) / 2); ring
    rw [discreteTV1D_def, discreteTV1D_def]
    exact le_of_eq (Finset.sum_congr rfl fun i _ ↦ hdiff _ _ _ _ p)
  have hfwd_zero : forwardLoss u_field s_ar = 0 :=
    (cartesianForwardCvPINNLoss_eq_zero_iff m (eulerCompleteFlux s_ar) (eulerMathEntropyEOS s_ar)
      (eulerMathEntropyFluxEOS s_ar) u₀ true true gEast gWest qEast qWest zero_lt_one zero_lt_one
      (fun t x ↦ u_field (t, x))).mpr ⟨hcons, hent, htvd⟩
  have hdata_zero : partialObsDataLoss obsProj obs_x obs_u u_field = 0 := by
    have : Nonempty (Fin m.Nx × Fin m.Nt) := ⟨(⟨0, m.hNx⟩, ⟨0, m.hNt⟩)⟩
    rw [partialObsDataLoss_eq_zero_iff]
    intro c q
    have htm := m.tCenter_mem_Icc c.2
    have hxm := m.xCenter_mem_Icc c.1
    change obsProj (u_field (m.tCenter c.2, m.xCenter c.1)) q = _
    rw [hu_Icc (m.tCenter c.2) htm (m.xCenter c.1) hxm]
  have heos_pos : ∀ c : Fin m.Nx × Fin m.Nt, 0 < (pts_eos c).1 ∧ 0 < (pts_eos c).2 := fun c ↦ by
    have htm := m.tCenter_mem_Icc c.2
    have hxm := m.xCenter_mem_Icc c.1
    have hup := hu_pos (m.tCenter c.2) htm (m.xCenter c.1) hxm
    have hU := hu_Icc (m.tCenter c.2) htm (m.xCenter c.1) hxm
    simpa [pts_eos, hU] using hup
  have heos_zero : eosThermoPenaltyLoss pts_eos s_ar = 0 :=
    eosThermoPenaltyLoss_perfectGasEntropy_eq_zero pts_eos hγ_ar heos_pos
  have hL_zero : regularizedInverseCvPINNLossOn 100 (1 / 10) forwardLoss obsProj obs_x obs_u
      pts_eos u_field s_ar = 0 := by
    rw [regularizedInverseCvPINNLossOn_def, regularizedInverseCvPINNLoss_def,
      inverseCvPINNLossOn_def, inverseCvPINNLoss_def, hfwd_zero, hdata_zero, heos_zero]
    ring
  have hL_min : IsMinOn (fun p : ((ℝ × ℝ → Fin 3 → ℝ) × (ℝ → ℝ → ℝ)) ↦
      regularizedInverseCvPINNLossOn 100 (1 / 10) forwardLoss obsProj obs_x obs_u pts_eos
        p.1 p.2) Set.univ (u_field, s_ar) := by
    rintro ⟨v, s⟩ _
    change regularizedInverseCvPINNLossOn 100 (1 / 10) forwardLoss obsProj obs_x obs_u pts_eos
        u_field s_ar ≤
      regularizedInverseCvPINNLossOn 100 (1 / 10) forwardLoss obsProj obs_x obs_u pts_eos v s
    rw [hL_zero, regularizedInverseCvPINNLossOn_def, regularizedInverseCvPINNLoss_def,
      inverseCvPINNLossOn_def, inverseCvPINNLoss_def]
    exact add_nonneg (add_nonneg
      (cartesianForwardCvPINNLoss_nonneg _ _ _ _ _ _ _ _ _ _ _ zero_le_one zero_le_one _)
      (mul_nonneg (by norm_num) (partialObsDataLoss_nonneg _ _ _ _)))
      (mul_nonneg (by norm_num) (eosThermoPenaltyLoss_nonneg _ _))
  have h_half_pos : 0 < regularizedInverseCvPINNLossOn 100 (1 / 10) forwardLoss obsProj obs_x
      obs_u pts_eos u_field (perfectGasEntropy (1 / 2)) := by
    have : Nonempty (Fin m.Nx × Fin m.Nt) := ⟨(⟨0, m.hNx⟩, ⟨0, m.hNt⟩)⟩
    have heos_p : 0 < eosThermoPenaltyLoss pts_eos (perfectGasEntropy (1 / 2)) :=
      eosThermoPenaltyLoss_perfectGasEntropy_pos pts_eos (by norm_num) (by norm_num) heos_pos
    have hfwd_nn := cartesianForwardCvPINNLoss_nonneg m
      (eulerCompleteFlux (perfectGasEntropy (1 / 2)))
      (eulerMathEntropyEOS (perfectGasEntropy (1 / 2)))
      (eulerMathEntropyFluxEOS (perfectGasEntropy (1 / 2))) u₀ true true gEast gWest qEast qWest
      zero_le_one zero_le_one (fun t x ↦ u_field (t, x))
    rw [regularizedInverseCvPINNLossOn_def, regularizedInverseCvPINNLoss_def,
      inverseCvPINNLossOn_def, inverseCvPINNLoss_def, hdata_zero, mul_zero, add_zero]
    linarith
  have h_air_pos : 0 < regularizedInverseCvPINNLossOn 100 (1 / 10) forwardLoss obsProj obs_x
      obs_u pts_eos u_field (perfectGasEntropy (7 / 5)) := by
    have hm_Nx : m.Nx = 2 := by dsimp only [m]; rw [unitTwoByTwoMesh_def]
    have hm_Nt : m.Nt = 2 := by dsimp only [m]; rw [unitTwoByTwoMesh_def]
    have hm_xa : m.xa = 0 := by dsimp only [m]; rw [unitTwoByTwoMesh_def]
    have hm_xb : m.xb = 1 := by dsimp only [m]; rw [unitTwoByTwoMesh_def]
    have hm_T : m.T = 1 := by dsimp only [m]; rw [unitTwoByTwoMesh_def]
    let i1 : Fin m.Nx := ⟨1, by omega⟩
    let n0 : Fin m.Nt := ⟨0, by omega⟩
    have hi1_val : (i1 : ℕ) = 1 := rfl
    have hn0_val : (n0 : ℕ) = 0 := rfl
    have hm1 : m.xFace i1 = 1 / 2 := by
      rw [CartesianSpaceTimeMesh.xFace_def, CartesianSpaceTimeMesh.dx_def, hi1_val, hm_xa, hm_xb,
        hm_Nx]
      norm_num
    have hm2 : m.xFace (i1 + 1) = 1 := by
      rw [CartesianSpaceTimeMesh.xFace_def, CartesianSpaceTimeMesh.dx_def, hi1_val, hm_xa, hm_xb,
        hm_Nx]
      norm_num
    have ht1 : m.tFace (n0 + 1) = 1 / 2 := by
      rw [CartesianSpaceTimeMesh.tFace_def, CartesianSpaceTimeMesh.dt_def, hn0_val, hm_T, hm_Nt]
      norm_num
    have hxi0 : m.xFace i1 ∈ Icc (0 : ℝ) 1 := m.xFace_mem_Icc i1.isLt.le
    have hxi1 : m.xFace (i1 + 1) ∈ Icc (0 : ℝ) 1 := m.xFace_mem_Icc (Nat.succ_le_of_lt i1.isLt)
    have htn0 : m.tFace n0 ∈ Icc (0 : ℝ) 1 := m.tFace_mem_Icc n0.isLt.le
    have htn1 : m.tFace (n0 + 1) ∈ Icc (0 : ℝ) 1 := m.tFace_mem_Icc (Nat.succ_le_of_lt n0.isLt)
    have hres_ne : cartesianCellResidual m (eulerCompleteFlux (perfectGasEntropy (7 / 5))) u₀
        true true gEast gWest (fun t x ↦ u_field (t, x)) i1 n0 1 ≠ 0 := by
      have hF75 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1,
          eulerCompleteFlux (perfectGasEntropy (7 / 5)) (u_true t x) 1 =
            4 + x - t + (7 / 5 - 1) * (3 / 2) := fun t ht x hx ↦ by
        rw [eulerCompleteFlux_argon_contact (by norm_num : (1 : ℝ) < 7 / 5)
          (by linarith [ht.2, hx.1])]; rfl
      have hFar : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1,
          eulerCompleteFlux s_ar (u_true t x) 1 = 4 + x - t + 1 := fun t ht x hx ↦ by
        rw [eulerContactWave_props hγ_ar (by linarith [ht.2, hx.1]) |>.2.2.2.2.2.2]; simp; ring
      have hN : ∫ x in (m.xFace i1)..(m.xFace (i1 + 1)), u_true (m.tFace (n0 + 1)) x 1 =
          1 / 2 * (1 ^ 2 - (1 / 2) ^ 2) + (4 - 1 / 2) * (1 - 1 / 2) := by
        rw [hm1, hm2, ht1]
        have heq : Set.EqOn (fun x ↦ u_true (1 / 2) x 1) (fun x ↦ 1 * x + (4 - 1 / 2))
            (uIcc (1 / 2) 1) := fun x _ ↦ by
          simp [u_true, eulerContactWave_def, eulerStateOfPrim_def]; ring
        rw [intervalIntegral.integral_congr heq, integral_affine_one]; ring
      have hS : ∫ x in (m.xFace i1)..(m.xFace (i1 + 1)), u₀ x 1 =
          1 / 2 * (1 ^ 2 - (1 / 2) ^ 2) + 4 * (1 - 1 / 2) := by
        rw [hm1, hm2]
        have heq : Set.EqOn (fun x ↦ u₀ x 1) (fun x ↦ 1 * x + 4) (uIcc (1 / 2) 1) :=
          fun x _ ↦ by simp [u₀, u_true, eulerContactWave_def, eulerStateOfPrim_def]; ring
        rw [intervalIntegral.integral_congr heq, integral_affine_one]; ring
      have hE : ∫ t in (m.tFace n0)..(m.tFace (n0 + 1)), gEast t 1 =
          -1 / 2 * ((1 / 2) ^ 2 - 0 ^ 2) + 6 * (1 / 2 - 0) := by
        have ht0 : m.tFace n0 = 0 := m.tFace_zero
        rw [ht0, ht1]
        have heq : Set.EqOn (fun t ↦ gEast t 1) (fun t ↦ (-1 : ℝ) * t + 6) (uIcc 0 (1 / 2)) :=
          fun t ht ↦ by
            rw [uIcc_of_le (by norm_num)] at ht
            change eulerCompleteFlux s_ar (u_true t 1) 1 = _
            rw [hFar t ⟨ht.1, ht.2.trans (by norm_num)⟩ 1 ⟨zero_le_one, le_rfl⟩]; ring
        rw [intervalIntegral.integral_congr heq, integral_affine_one]; ring
      have hW : ∫ t in (m.tFace n0)..(m.tFace (n0 + 1)),
          eulerCompleteFlux (perfectGasEntropy (7 / 5)) (u_true t (m.xFace i1)) 1 =
          -1 / 2 * ((1 / 2) ^ 2 - 0 ^ 2) + (9 / 2 + (7 / 5 - 1) * (3 / 2)) * (1 / 2 - 0) := by
        have ht0 : m.tFace n0 = 0 := m.tFace_zero
        rw [ht0, ht1, hm1]
        have heq : Set.EqOn
            (fun t ↦ eulerCompleteFlux (perfectGasEntropy (7 / 5)) (u_true t (1 / 2)) 1)
            (fun t ↦ (-1 : ℝ) * t + (9 / 2 + (7 / 5 - 1) * (3 / 2))) (uIcc 0 (1 / 2)) :=
          fun t ht ↦ by
            rw [uIcc_of_le (by norm_num)] at ht
            dsimp only
            rw [hF75 t ⟨ht.1, ht.2.trans (by norm_num)⟩ (1 / 2) ⟨by norm_num, by norm_num⟩]; ring
        rw [intervalIntegral.integral_congr heq, integral_affine_one]; ring
      rw [cartesianCellResidual_def]
      have hN_eq : ∫ x in (m.xFace i1)..(m.xFace (i1 + 1)), u_field (m.tFace (n0 + 1), x) 1 =
          ∫ x in (m.xFace i1)..(m.xFace (i1 + 1)), u_true (m.tFace (n0 + 1)) x 1 :=
        hx_int (fun v ↦ v 1) htn1 hxi0 hxi1
      have hcondS : (if n0.val = 0 then ∫ x in (m.xFace i1)..(m.xFace (i1 + 1)), u₀ x 1
          else ∫ x in (m.xFace i1)..(m.xFace (i1 + 1)), u_field (m.tFace n0, x) 1) =
          ∫ x in (m.xFace i1)..(m.xFace (i1 + 1)), u₀ x 1 := by simp [n0]
      have hcondE : (if i1.val + 1 = m.Nx ∧ true then
            ∫ t in (m.tFace n0)..(m.tFace (n0 + 1)), gEast t 1
          else ∫ t in (m.tFace n0)..(m.tFace (n0 + 1)),
            eulerCompleteFlux (perfectGasEntropy (7 / 5)) (u_field (t, m.xFace (i1 + 1))) 1) =
          ∫ t in (m.tFace n0)..(m.tFace (n0 + 1)), gEast t 1 := by
        simp [i1, hm_Nx]
      have hcondW : (if i1.val = 0 ∧ true then
            ∫ t in (m.tFace n0)..(m.tFace (n0 + 1)), gWest t 1
          else -(∫ t in (m.tFace n0)..(m.tFace (n0 + 1)),
            eulerCompleteFlux (perfectGasEntropy (7 / 5)) (u_field (t, m.xFace i1)) 1)) =
          -(∫ t in (m.tFace n0)..(m.tFace (n0 + 1)),
            eulerCompleteFlux (perfectGasEntropy (7 / 5)) (u_true t (m.xFace i1)) 1) := by
        have hif : (if i1.val = 0 ∧ true then
              ∫ t in (m.tFace n0)..(m.tFace (n0 + 1)), gWest t 1
            else -(∫ t in (m.tFace n0)..(m.tFace (n0 + 1)),
              eulerCompleteFlux (perfectGasEntropy (7 / 5)) (u_field (t, m.xFace i1)) 1)) =
            -(∫ t in (m.tFace n0)..(m.tFace (n0 + 1)),
              eulerCompleteFlux (perfectGasEntropy (7 / 5)) (u_field (t, m.xFace i1)) 1) := by
          simp [i1]
        rw [hif]
        exact congrArg Neg.neg
          (ht_int (fun v ↦ eulerCompleteFlux (perfectGasEntropy (7 / 5)) v 1) hxi0 htn0 htn1)
      rw [hN_eq, hcondS, hcondE, hcondW, hN, hS, hE, hW]
      norm_num
    have hcv_pos : 0 < cvPINNLoss (fun c : Fin m.Nx × Fin m.Nt ↦
        cartesianCellResidual m (eulerCompleteFlux (perfectGasEntropy (7 / 5))) u₀ true true
          gEast gWest (fun t x ↦ u_field (t, x)) c.1 c.2) := by
      refine lt_of_le_of_ne (cvPINNLoss_nonneg _) ?_
      intro h0
      exact hres_ne ((cvPINNLoss_eq_zero_iff _).mp h0.symm (i1, n0) 1)
    rw [regularizedInverseCvPINNLossOn_def, regularizedInverseCvPINNLoss_def,
      inverseCvPINNLossOn_def, inverseCvPINNLoss_def]
    change 0 < forwardLoss u_field (perfectGasEntropy (7 / 5)) + _ + _
    dsimp only [forwardLoss]
    rw [cartesianForwardCvPINNLoss_def, forwardCvPINNLoss_def]
    have hent_nn := entropyPenaltyLoss_nonneg (fun c : Fin m.Nx × Fin m.Nt ↦
      cartesianCellEntropyIntegral m (eulerMathEntropyEOS (perfectGasEntropy (7 / 5)))
        (eulerMathEntropyFluxEOS (perfectGasEntropy (7 / 5))) u₀ true true qEast qWest
        (fun t x ↦ u_field (t, x)) c.1 c.2)
    have htvd_nn := cartesianTvdPenaltyLoss_nonneg m (fun t x ↦ u_field (t, x))
    have hdata_nn := partialObsDataLoss_nonneg obsProj obs_x obs_u u_field
    have heos_nn := eosThermoPenaltyLoss_nonneg pts_eos (perfectGasEntropy (7 / 5))
    linarith
  exact ⟨isEntropyFluxPairOn_eulerCompleteFlux_perfectGas hγ_ar, hu_pos, hL_zero, hL_min,
    h_half_pos, h_air_pos⟩

end EndToEndArgonWitness

end Papers.arxiv_2012_05343
