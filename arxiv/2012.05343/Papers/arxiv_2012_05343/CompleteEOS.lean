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
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
public import Papers.arxiv_2012_05343.EulerCompleteEOS
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complete Equations of State and Inverse cvPINN Losses

Formalization under standard Lean axioms of the perfect-gas and $\varepsilon$-stabilized
perfect-gas equations of state, sharp $\gamma > 1$ admissibility vs. $0 < \gamma < 1$
ellipticity, thermodynamically regularized inverse cvPINN losses, and smooth neural-network EOS
realizations from Section 4 of Patel et al. (`arXiv:2012.05343v1`), building on
`Papers.«arxiv-2012.05343».EulerCompleteEOS`.

## Main declarations

- `Papers.«arxiv-2012.05343».perfectGasEntropy`, `stabilizedPerfectGasEntropy`,
  `isThermoAdmissibleAt_perfectGasEntropy_iff`,
  `isThermoAdmissibleAt_stabilizedPerfectGasEntropy_iff`,
  `strictConvexOn_eulerMathEntropyEOS_perfectGas`,
  `not_isThermoAdmissibleAt_perfectGasEntropy_of_le_one`, `counterexample_perfectGasEntropy_half`.
- `Papers.«arxiv-2012.05343».rmsNormSq`, `partialObsDataLoss`, `inverseCvPINNLoss`,
  `inverseCvPINNLossOn`, `eosThermoPenaltyLoss`, `regularizedInverseCvPINNLoss`,
  `regularizedInverseCvPINNLossOn`, `eosThermoPenaltyLoss_eq_zero_iff`, `nnEntropy`,
  `contDiff_nnEntropy_tanh`, `exists_tanh_ann_admissible_and_zero_penalty`,
  `exists_tanh_ann_inadmissible_and_pos_penalty`.

## Source correspondence

Corresponds to Section 4 (`\label{sec:inv}`) of `main.tex`
(lines 320–419, `arXiv:2012.05343v1`):
- `\label{inverse}`: `partialObsDataLoss`, `inverseCvPINNLoss`, `inverseCvPINNLossOn`.
- `\label{eq:eosPgas}` & `\label{eq:eosIdeal}`: `perfectGasEntropy`,
  `stabilizedPerfectGasEntropy`, `isThermoAdmissibleAt_perfectGasEntropy_iff`.
- `\label{eq:resIR}` & `\label{eq:resR}`: `eosThermoPenaltyLoss`, `regularizedInverseCvPINNLoss`,
  `regularizedInverseCvPINNLossOn`, `nnEntropy`.
- Complete-EOS Euler and hyperbolicity machinery: exported from
  `Papers.«arxiv-2012.05343».EulerCompleteEOS`.

## Formalization notes

In Section 4 (line 399 of `main.tex`, `arXiv:2012.05343v1`), the
manuscript writes regarding `\label{eq:eosIdeal}`: *"It is easy to see that this model satisfies
Eqns. (19) for $\gamma > 0$, and therefore will always provide a well-posed model."* Under the
model's own definitions, for positive $(\rho, e)$ (and $0 < \varepsilon < \min(\rho, e)$), the
admissibility inequalities `\label{eq:EOSconst}` hold if and only if $\gamma > 1$. When
$0 < \gamma < 1$, one has $\partial_e s = ((\gamma - 1)e)^{-1} < 0$,
$\partial_e^2 s = -((\gamma - 1)e^2)^{-1} > 0$, negative Gibbs temperature and pressure, and
negative squared sound speed $c^2 = \gamma(\gamma - 1)e < 0$ (producing non-real eigenvalues at
$u = 0$), while at $\gamma = 1$ the exponent $1/(\gamma - 1)$ is undefined (or gives
$\partial_e s = 0$ under totalized division). See
`not_isThermoAdmissibleAt_perfectGasEntropy_of_le_one` and `counterexample_perfectGasEntropy_half`.
-/

@[expose] public section

noncomputable section

open Filter Set Polynomial
open scoped Topology

namespace Papers.arxiv_2012_05343

/-! ### 1. Perfect Gas, $\varepsilon$-Stabilized Perfect Gas, and $\gamma > 1$ vs. $\gamma > 0$ -/

section PerfectGasEOS

/-- Perfect-gas specific entropy $s(\rho, e) = \log(e^{1/(\gamma - 1)} / \rho)$. -/
def perfectGasEntropy (γ ρ e : ℝ) : ℝ := Real.log (e ^ (1 / (γ - 1)) / ρ)
lemma perfectGasEntropy_def (γ ρ e : ℝ) :
    perfectGasEntropy γ ρ e = Real.log (e ^ (1 / (γ - 1)) / ρ) := rfl

/-- $\varepsilon$-stabilized perfect-gas specific entropy
$s_\varepsilon(\rho, e) = \log(\max(\varepsilon, e)^{1/(\gamma - 1)} / \max(\varepsilon, \rho))$.
-/
def stabilizedPerfectGasEntropy (ε γ ρ e : ℝ) : ℝ :=
  Real.log ((max ε e) ^ (1 / (γ - 1)) / max ε ρ)
lemma stabilizedPerfectGasEntropy_def (ε γ ρ e : ℝ) :
    stabilizedPerfectGasEntropy ε γ ρ e =
      Real.log ((max ε e) ^ (1 / (γ - 1)) / max ε ρ) := rfl

/-- On $\rho \ge \varepsilon$ and $e \ge \varepsilon$, `stabilizedPerfectGasEntropy` equals
`perfectGasEntropy`. -/
theorem stabilizedPerfectGasEntropy_eq_perfectGasEntropy {ε γ ρ e : ℝ}
    (hρ : ε ≤ ρ) (he : ε ≤ e) :
    stabilizedPerfectGasEntropy ε γ ρ e = perfectGasEntropy γ ρ e := by
  rw [stabilizedPerfectGasEntropy_def, perfectGasEntropy_def, max_eq_right hρ, max_eq_right he]

/-- On $\rho > \varepsilon$ and $e > \varepsilon$, `stabilizedPerfectGasEntropy` agrees with
`perfectGasEntropy` in a neighborhood of $(\rho, e)$. -/
theorem stabilizedPerfectGasEntropy_eventuallyEq {ε γ ρ e : ℝ} (hρ : ε < ρ) (he : ε < e) :
    Function.uncurry (stabilizedPerfectGasEntropy ε γ) =ᶠ[𝓝 (ρ, e)]
      Function.uncurry (perfectGasEntropy γ) := by
  filter_upwards [(isOpen_Ioi.preimage continuous_fst).mem_nhds hρ,
    (isOpen_Ioi.preimage continuous_snd).mem_nhds he] with q hq1 hq2
  exact stabilizedPerfectGasEntropy_eq_perfectGasEntropy hq1.le hq2.le

/-- Exact partial derivatives, Gibbs temperature and pressure, and sound speed squared for
`perfectGasEntropy γ` on $(0, \infty)^2$ with $\gamma \ne 1$. -/
theorem perfectGasEntropy_partials {γ ρ e : ℝ} (hγ : γ ≠ 1) (hρ : 0 < ρ) (he : 0 < e) :
    ContDiffAt ℝ 2 (Function.uncurry (perfectGasEntropy γ)) (ρ, e) ∧
      Thermodynamics.sRho (perfectGasEntropy γ) ρ e = -ρ⁻¹ ∧
      Thermodynamics.sE (perfectGasEntropy γ) ρ e = 1 / ((γ - 1) * e) ∧
      Thermodynamics.sRhoE (perfectGasEntropy γ) ρ e = 0 ∧
      Thermodynamics.sEE (perfectGasEntropy γ) ρ e = -1 / ((γ - 1) * e ^ 2) ∧
      deriv (fun r ↦ r ^ 2 * Thermodynamics.sRho (perfectGasEntropy γ) r e) ρ = -1 ∧
      Thermodynamics.tempOfEntropy (perfectGasEntropy γ) ρ e = (γ - 1) * e ∧
      Thermodynamics.pressureOfEntropy (perfectGasEntropy γ) ρ e = (γ - 1) * ρ * e ∧
      eosSoundSpeedSq (perfectGasEntropy γ) ρ e = γ * (γ - 1) * e := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  have hsep : ∀ r > 0, ∀ u > 0,
      perfectGasEntropy γ r u = (-1) * Real.log r + (1 / (γ - 1)) * Real.log u :=
    fun r hr u hu ↦ by
      rw [perfectGasEntropy_def, Real.log_div (Real.rpow_pos_of_pos hu _).ne' hr.ne',
        Real.log_rpow hu]; ring
  have hp : ∀ r > 0, ∀ u > 0,
      ContDiffAt ℝ 2 (Function.uncurry (perfectGasEntropy γ)) (r, u) ∧
        Thermodynamics.sRho (perfectGasEntropy γ) r u = (-1) * r⁻¹ ∧
        Thermodynamics.sE (perfectGasEntropy γ) r u = (1 / (γ - 1)) * u⁻¹ ∧
        Thermodynamics.sRhoE (perfectGasEntropy γ) r u = 0 ∧
        Thermodynamics.sEE (perfectGasEntropy γ) r u = -(1 / (γ - 1)) / u ^ 2 ∧
        deriv (fun x ↦ x ^ 2 * Thermodynamics.sRho (perfectGasEntropy γ) x u) r = -1 :=
    fun r hr u hu ↦ separable_log_partials hsep hr hu
  obtain ⟨hcd, hsRho, hsE, hsRhoE, hsEE, hA⟩ := hp ρ hρ e he
  have hp_fn : ∀ r > 0, ∀ u > 0,
      Thermodynamics.pressureOfEntropy (perfectGasEntropy γ) r u = (γ - 1) * r * u :=
    fun r hr u hu ↦ by
      obtain ⟨_, hsRr, hsEr, _, _, _⟩ := hp r hr u hu
      rw [Thermodynamics.pressureOfEntropy_def, hsRr, hsEr]; field_simp [hγ1, hr.ne', hu.ne']
  have hpr : deriv (fun r ↦ Thermodynamics.pressureOfEntropy (perfectGasEntropy γ) r e) ρ =
      (γ - 1) * e := by
    have h : (fun r ↦ Thermodynamics.pressureOfEntropy (perfectGasEntropy γ) r e) =ᶠ[𝓝 ρ]
        fun r ↦ ((γ - 1) * e) * r := (eventually_gt_nhds hρ).mono fun r hr ↦ by
      dsimp only; rw [hp_fn r hr e he]; ring
    rw [h.deriv_eq, ((hasDerivAt_id' ρ).const_mul ((γ - 1) * e)).deriv]; ring
  have hpe : deriv (fun u ↦ Thermodynamics.pressureOfEntropy (perfectGasEntropy γ) ρ u) e =
      (γ - 1) * ρ := by
    have h : (fun u ↦ Thermodynamics.pressureOfEntropy (perfectGasEntropy γ) ρ u) =ᶠ[𝓝 e]
        fun u ↦ ((γ - 1) * ρ) * u := (eventually_gt_nhds he).mono fun u hu ↦ by
      dsimp only; rw [hp_fn ρ hρ u hu]
    rw [h.deriv_eq, ((hasDerivAt_id' e).const_mul ((γ - 1) * ρ)).deriv]; ring
  have hc2 : eosSoundSpeedSq (perfectGasEntropy γ) ρ e = γ * (γ - 1) * e := by
    rw [eosSoundSpeedSq_def, hpr, hpe, hp_fn ρ hρ e he]; field_simp [hρ.ne']; ring
  exact ⟨hcd, by simpa using hsRho, by rw [hsE]; field_simp [hγ1, he.ne'], hsRhoE,
    by rw [hsEE]; field_simp [hγ1, he.ne'], hA,
    by rw [Thermodynamics.tempOfEntropy_def, hsE]; field_simp [hγ1, he.ne'],
    hp_fn ρ hρ e he, hc2⟩

/-- At $\gamma = 1$, real division gives $1 / (\gamma - 1) = 0$, so $\partial_e s = 0$. -/
theorem perfectGasEntropy_eq_one_sE {ρ e : ℝ} :
    Thermodynamics.sE (perfectGasEntropy 1) ρ e = 0 := by
  have hfun : (fun u ↦ perfectGasEntropy 1 ρ u) = fun _ ↦ Real.log (1 / ρ) := by
    ext u; simp [perfectGasEntropy_def]
  rw [Thermodynamics.sE_def, hfun, deriv_const]

/-- **Repaired Sharp Admissibility Theorem**: on $(\rho, e) \in (0, \infty)^2$,
`perfectGasEntropy γ` satisfies `IsThermoAdmissibleAt` if and only if $\gamma > 1$. -/
theorem isThermoAdmissibleAt_perfectGasEntropy_iff {γ ρ e : ℝ} (hρ : 0 < ρ) (he : 0 < e) :
    IsThermoAdmissibleAt (perfectGasEntropy γ) ρ e ↔ 1 < γ := by
  constructor
  · intro hadm
    by_contra hle; push Not at hle
    rcases hle.eq_or_lt with rfl | hlt
    · linarith [hadm.1, perfectGasEntropy_eq_one_sE (ρ := ρ) (e := e)]
    · obtain ⟨_, _, hsE, _, _, _, _, _, _⟩ := perfectGasEntropy_partials hlt.ne hρ he
      have hneg : Thermodynamics.sE (perfectGasEntropy γ) ρ e < 0 := by
        rw [hsE]; exact div_neg_of_pos_of_neg one_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hlt) he)
      linarith [hadm.1]
  · intro hγ
    obtain ⟨_, _, hsE, _, hsEE, hA, _, _, _⟩ := perfectGasEntropy_partials hγ.ne' hρ he
    refine ⟨by rw [hsE]; positivity, ?_, by rw [hA]; norm_num⟩
    rw [hsEE]
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num)
      (mul_nonneg (sub_pos.mpr hγ).le (sq_nonneg e))

/-- **Repaired Sharp Admissibility Theorem for $\varepsilon$-Stabilized Perfect Gas**: whenever
$\varepsilon < \rho$, $\varepsilon < e$, and $\rho, e > 0$, `stabilizedPerfectGasEntropy ε γ`
satisfies `IsThermoAdmissibleAt` if and only if $\gamma > 1$. -/
theorem isThermoAdmissibleAt_stabilizedPerfectGasEntropy_iff {ε γ ρ e : ℝ}
    (hερ : ε < ρ) (hεe : ε < e) (hρ : 0 < ρ) (he : 0 < e) :
    IsThermoAdmissibleAt (stabilizedPerfectGasEntropy ε γ) ρ e ↔ 1 < γ := by
  have hsE_fn : ∀ r > ε, ∀ u > ε, Thermodynamics.sE (stabilizedPerfectGasEntropy ε γ) r u =
      Thermodynamics.sE (perfectGasEntropy γ) r u := fun r hr u hu ↦ by
    have hev : (fun t ↦ stabilizedPerfectGasEntropy ε γ r t) =ᶠ[𝓝 u]
        fun t ↦ perfectGasEntropy γ r t :=
      (eventually_gt_nhds hu).mono fun t ht ↦
        stabilizedPerfectGasEntropy_eq_perfectGasEntropy hr.le (le_of_lt ht)
    rw [Thermodynamics.sE_def, Thermodynamics.sE_def, hev.deriv_eq]
  have hsRho_fn : ∀ r > ε, Thermodynamics.sRho (stabilizedPerfectGasEntropy ε γ) r e =
      Thermodynamics.sRho (perfectGasEntropy γ) r e := fun r hr ↦ by
    have hev : (fun t ↦ stabilizedPerfectGasEntropy ε γ t e) =ᶠ[𝓝 r]
        fun t ↦ perfectGasEntropy γ t e :=
      (eventually_gt_nhds hr).mono fun t ht ↦
        stabilizedPerfectGasEntropy_eq_perfectGasEntropy (le_of_lt ht) hεe.le
    rw [Thermodynamics.sRho_def, Thermodynamics.sRho_def, hev.deriv_eq]
  have hsEE_eq : Thermodynamics.sEE (stabilizedPerfectGasEntropy ε γ) ρ e =
      Thermodynamics.sEE (perfectGasEntropy γ) ρ e := by
    have hev : (fun u ↦ Thermodynamics.sE (stabilizedPerfectGasEntropy ε γ) ρ u) =ᶠ[𝓝 e]
        fun u ↦ Thermodynamics.sE (perfectGasEntropy γ) ρ u :=
      (eventually_gt_nhds hεe).mono fun u hu ↦ hsE_fn ρ hερ u hu
    rw [Thermodynamics.sEE_def, Thermodynamics.sEE_def, hev.deriv_eq]
  have hA_eq : deriv (fun r ↦ r ^ 2 * Thermodynamics.sRho (stabilizedPerfectGasEntropy ε γ) r e) ρ =
      deriv (fun r ↦ r ^ 2 * Thermodynamics.sRho (perfectGasEntropy γ) r e) ρ := by
    have hev : (fun r ↦ r ^ 2 * Thermodynamics.sRho (stabilizedPerfectGasEntropy ε γ) r e) =ᶠ[𝓝 ρ]
        fun r ↦ r ^ 2 * Thermodynamics.sRho (perfectGasEntropy γ) r e :=
      (eventually_gt_nhds hερ).mono fun r hr ↦ by dsimp only; rw [hsRho_fn r hr]
    exact hev.deriv_eq
  rw [isThermoAdmissibleAt_iff, hsE_fn ρ hερ e hεe, hsEE_eq, hA_eq, ← isThermoAdmissibleAt_iff]
  exact isThermoAdmissibleAt_perfectGasEntropy_iff hρ he

/-- For $\gamma > 1$ and $(\rho, e) \in (0, \infty)^2$, `perfectGasEntropy γ` satisfies full
`Thermodynamics.IsConvexThermoState`. -/
theorem isConvexThermoState_perfectGasEntropy {γ ρ e : ℝ} (hγ : 1 < γ) (hρ : 0 < ρ)
    (he : 0 < e) : Thermodynamics.IsConvexThermoState (perfectGasEntropy γ) ρ e := by
  obtain ⟨hcd, _, _, hsRhoE, hsEE, _⟩ := perfectGasEntropy_partials hγ.ne' hρ he
  refine isConvexThermoState_of_isThermoAdmissibleAt_of_sRhoE_eq_zero hρ hcd hsRhoE
    ((isThermoAdmissibleAt_perfectGasEntropy_iff hρ he).mpr hγ) ?_
  rw [hsEE]; exact div_neg_of_neg_of_pos (by norm_num) (mul_pos (sub_pos.mpr hγ) (sq_pos_of_pos he))

/-- Strict convexity of `eulerMathEntropyEOS (perfectGasEntropy γ)` on `eulerPosDomain` for
$\gamma > 1$. -/
theorem strictConvexOn_eulerMathEntropyEOS_perfectGas {γ : ℝ} (hγ : 1 < γ) :
    StrictConvexOn ℝ eulerPosDomain (eulerMathEntropyEOS (perfectGasEntropy γ)) :=
  strictConvexOn_eulerMathEntropyEOS_of_Ioi fun _ _ hρ he ↦
    isConvexThermoState_perfectGasEntropy hγ hρ he

/-- **Disproof of Unrepaired $\gamma > 0$ Claim**: for every $\gamma \le 1$ and $\rho, e > 0$,
`perfectGasEntropy γ` fails `IsThermoAdmissibleAt`. -/
theorem not_isThermoAdmissibleAt_perfectGasEntropy_of_le_one {γ ρ e : ℝ}
    (hρ : 0 < ρ) (he : 0 < e) (hγ : γ ≤ 1) :
    ¬ IsThermoAdmissibleAt (perfectGasEntropy γ) ρ e := by
  rw [isThermoAdmissibleAt_perfectGasEntropy_iff hρ he]; linarith

/-- For every $0 < \gamma < 1$ and $\rho, e > 0$, `perfectGasEntropy γ` violates $\partial_e s > 0$
and $\partial_e^2 s \le 0$, gives negative temperature and pressure, and has $c^2 < 0$. -/
theorem perfectGasEntropy_nonphysical_of_pos_lt_one {γ ρ e : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hρ : 0 < ρ) (he : 0 < e) :
    Thermodynamics.sE (perfectGasEntropy γ) ρ e < 0 ∧
      0 < Thermodynamics.sEE (perfectGasEntropy γ) ρ e ∧
      Thermodynamics.tempOfEntropy (perfectGasEntropy γ) ρ e < 0 ∧
      Thermodynamics.pressureOfEntropy (perfectGasEntropy γ) ρ e < 0 ∧
      eosSoundSpeedSq (perfectGasEntropy γ) ρ e < 0 := by
  obtain ⟨_, _, hsE, _, hsEE, _, hT, hp, hc2⟩ := perfectGasEntropy_partials hγ1.ne hρ he
  have hneg : γ - 1 < 0 := sub_neg.mpr hγ1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hsE]; exact div_neg_of_pos_of_neg one_pos (mul_neg_of_neg_of_pos hneg he)
  · rw [hsEE]
    exact div_pos_of_neg_of_neg (by norm_num) (mul_neg_of_neg_of_pos hneg (sq_pos_of_pos he))
  · rw [hT]; exact mul_neg_of_neg_of_pos hneg he
  · rw [hp]; exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg hρ) he
  · rw [hc2]; exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hγ0 hneg) he

/-- Concrete counterexample at $\gamma = 1/2 > 0$, $\rho = 1$, $e = 1$, $\varepsilon = 1/4$:
both `perfectGasEntropy (1/2)` and `stabilizedPerfectGasEntropy (1/4) (1/2)` fail
`IsThermoAdmissibleAt`, have $c^2 = -1/4 < 0$, and at $U = (1, 0, 1)$ have purely imaginary
flux Jacobian eigenvalues $\pm \frac{1}{2} i$. -/
theorem counterexample_perfectGasEntropy_half :
    let γ : ℝ := 1 / 2; let ε : ℝ := 1 / 4; let ρ : ℝ := 1; let e : ℝ := 1
    let U : Fin 3 → ℝ := ![ρ, 0, e]
    0 < γ ∧ 0 < ε ∧ ε < min ρ e ∧
      ¬ IsThermoAdmissibleAt (perfectGasEntropy γ) ρ e ∧
      ¬ IsThermoAdmissibleAt (stabilizedPerfectGasEntropy ε γ) ρ e ∧
      Thermodynamics.sE (perfectGasEntropy γ) ρ e = -2 ∧
      Thermodynamics.sEE (perfectGasEntropy γ) ρ e = 2 ∧
      Thermodynamics.pressureOfEntropy (perfectGasEntropy γ) ρ e = -(1 / 2) ∧
      eosSoundSpeedSq (perfectGasEntropy γ) ρ e = -(1 / 4) ∧
      ((eulerFluxJacobian (perfectGasEntropy γ) U).map (algebraMap ℝ ℂ)).charpoly.IsRoot
        ((1 / 2 : ℝ) * Complex.I) ∧
      ((eulerFluxJacobian (perfectGasEntropy γ) U).map (algebraMap ℝ ℂ)).charpoly.IsRoot
        (-(1 / 2 : ℝ) * Complex.I) := by
  intro γ ε ρ e U
  obtain ⟨_, _, hsE, _, hsEE, _, _, hp, hc2⟩ :=
    perfectGasEntropy_partials (by norm_num [γ] : γ ≠ 1) one_pos one_pos
  have hc2_U : eosSoundSpeedSq (perfectGasEntropy γ) (U 0) (eulerSpecInternalEnergy U) =
      -(1 / 4) := by
    have he_eq : eulerSpecInternalEnergy U = 1 := by simp [U, e, ρ]
    rw [show U 0 = 1 from rfl, he_eq, hc2]; norm_num [γ]
  have hel := (eulerFluxJacobian_elliptic_of_soundSpeedSq_neg (s := perfectGasEntropy γ)
    (U := U) (by norm_num [U, ρ]) (by rw [hc2_U]; norm_num)).2
  have hc_val : Real.sqrt (-eosSoundSpeedSq (perfectGasEntropy γ) (U 0)
      (eulerSpecInternalEnergy U)) = 1 / 2 := by
    rw [hc2_U]; norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hu_val : (eulerVelocity U : ℂ) = 0 := by simp [U, eulerVelocity_apply]
  refine ⟨by norm_num, by norm_num, by norm_num,
    not_isThermoAdmissibleAt_perfectGasEntropy_of_le_one one_pos one_pos (by norm_num [γ]),
    fun hadm ↦ by
      have := (isThermoAdmissibleAt_stabilizedPerfectGasEntropy_iff
        (ε := ε) (γ := γ) (ρ := ρ) (e := e) (by norm_num) (by norm_num) one_pos one_pos).mp hadm
      norm_num [γ] at this,
    by rw [hsE]; norm_num [γ, e], by rw [hsEE]; norm_num [γ, e],
    by rw [hp]; norm_num [γ, ρ, e], by rw [hc2]; norm_num [γ, e], ?_, ?_⟩
  · convert hel.2.2.1 using 1; rw [hu_val, hc_val, zero_add, mul_comm]
  · convert hel.2.2.2 using 1; rw [hu_val, hc_val, zero_sub, mul_comm]; norm_num

end PerfectGasEOS

/-! ### 2. Inverse Problem Losses and Neural-Network EOS Parameterization -/

section InverseLossesAndNN

/-- Mean-squared discrete $\ell_2$ norm $\|f\|_{\ell_2(\mathcal{D})}^2 =
\frac{1}{|\iota|} \sum_{i \in \iota} \|f(i)\|^2$. -/
def rmsNormSq {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E] (f : ι → E) : ℝ :=
  (∑ i : ι, ‖f i‖ ^ 2) / (Fintype.card ι : ℝ)
lemma rmsNormSq_def {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E] (f : ι → E) :
    rmsNormSq f = (∑ i : ι, ‖f i‖ ^ 2) / (Fintype.card ι : ℝ) := rfl
theorem rmsNormSq_nonneg {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E] (f : ι → E) :
    0 ≤ rmsNormSq f := div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)
theorem rmsNormSq_eq_zero_iff {ι E : Type*} [Fintype ι] [Nonempty ι] [NormedAddCommGroup E]
    (f : ι → E) : rmsNormSq f = 0 ↔ ∀ i, f i = 0 := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  rw [rmsNormSq_def, div_eq_zero_iff, or_iff_left hcard,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, forall_const, sq_eq_zero_iff, norm_eq_zero]

/-- Scattered-observation $\ell_2$ data loss allowing partial component observations via
`obsProj : (Fin P → ℝ) → (Fin Q → ℝ)`. -/
def partialObsDataLoss {X : Type*} {P Q : ℕ} {ι_d : Type*} [Fintype ι_d]
    (obsProj : (Fin P → ℝ) → (Fin Q → ℝ)) (obs_x : ι_d → X)
    (obs_u : ι_d → EuclideanSpace ℝ (Fin Q)) (u : X → Fin P → ℝ) : ℝ :=
  NeuralNetwork.dataLoss obs_x obs_u (fun x ↦ WithLp.toLp 2 (obsProj (u x)))
lemma partialObsDataLoss_def {X : Type*} {P Q : ℕ} {ι_d : Type*} [Fintype ι_d]
    (obsProj : (Fin P → ℝ) → (Fin Q → ℝ)) (obs_x : ι_d → X)
    (obs_u : ι_d → EuclideanSpace ℝ (Fin Q)) (u : X → Fin P → ℝ) :
    partialObsDataLoss obsProj obs_x obs_u u =
      NeuralNetwork.dataLoss obs_x obs_u (fun x ↦ WithLp.toLp 2 (obsProj (u x))) := rfl

/-- Coordinate-sum expansion of `partialObsDataLoss`. -/
theorem partialObsDataLoss_eq_sum {X : Type*} {P Q : ℕ} {ι_d : Type*} [Fintype ι_d]
    (obsProj : (Fin P → ℝ) → (Fin Q → ℝ)) (obs_x : ι_d → X)
    (obs_u : ι_d → EuclideanSpace ℝ (Fin Q)) (u : X → Fin P → ℝ) :
    partialObsDataLoss obsProj obs_x obs_u u =
      (∑ i : ι_d, ∑ q : Fin Q, (obsProj (u (obs_x i)) q - obs_u i q) ^ 2) /
        (Fintype.card ι_d : ℝ) := by
  rw [partialObsDataLoss_def, NeuralNetwork.dataLoss_def]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [EuclideanSpace.real_norm_sq_eq]; rfl

theorem partialObsDataLoss_nonneg {X : Type*} {P Q : ℕ} {ι_d : Type*} [Fintype ι_d]
    (obsProj : (Fin P → ℝ) → (Fin Q → ℝ)) (obs_x : ι_d → X)
    (obs_u : ι_d → EuclideanSpace ℝ (Fin Q)) (u : X → Fin P → ℝ) :
    0 ≤ partialObsDataLoss obsProj obs_x obs_u u := NeuralNetwork.dataLoss_nonneg obs_x obs_u _

/-- Exact-match characterization of `partialObsDataLoss` on nonempty observation sets. -/
theorem partialObsDataLoss_eq_zero_iff {X : Type*} {P Q : ℕ} {ι_d : Type*} [Fintype ι_d]
    [Nonempty ι_d] (obsProj : (Fin P → ℝ) → (Fin Q → ℝ)) (obs_x : ι_d → X)
    (obs_u : ι_d → EuclideanSpace ℝ (Fin Q)) (u : X → Fin P → ℝ) :
    partialObsDataLoss obsProj obs_x obs_u u = 0 ↔
      ∀ i q, obsProj (u (obs_x i)) q = obs_u i q := by
  rw [partialObsDataLoss_def, NeuralNetwork.dataLoss_eq_zero_iff]
  exact ⟨fun h i q ↦ congrArg (fun v : EuclideanSpace ℝ (Fin Q) ↦ v q) (h i),
    fun h i ↦ by ext q; exact h i q⟩

/-- Unregularized inverse cvPINN loss $\mathcal{L}_I = \mathcal{L}_{\mathrm{fwd}} +
\varepsilon_{\mathrm{data}} \|\mathcal{NN} - \bm{u}_{\mathrm{data}}\|^2_{\ell_2(\mathcal{D})}$. -/
def inverseCvPINNLoss (ε_data L_fwd dataLossVal : ℝ) : ℝ := L_fwd + ε_data * dataLossVal
lemma inverseCvPINNLoss_def (ε_data L_fwd dataLossVal : ℝ) :
    inverseCvPINNLoss ε_data L_fwd dataLossVal = L_fwd + ε_data * dataLossVal := rfl

/-- Unregularized inverse cvPINN loss evaluated on `forwardLoss`, `obsProj`, and
`(obs_x, obs_u)`. -/
def inverseCvPINNLossOn {X : Type*} {P Q : ℕ} {ι_d : Type*} [Fintype ι_d]
    (ε_data : ℝ) (forwardLoss : (X → Fin P → ℝ) → (ℝ → ℝ → ℝ) → ℝ)
    (obsProj : (Fin P → ℝ) → (Fin Q → ℝ)) (obs_x : ι_d → X)
    (obs_u : ι_d → EuclideanSpace ℝ (Fin Q)) (u : X → Fin P → ℝ) (s : ℝ → ℝ → ℝ) : ℝ :=
  inverseCvPINNLoss ε_data (forwardLoss u s) (partialObsDataLoss obsProj obs_x obs_u u)

lemma inverseCvPINNLossOn_def {X : Type*} {P Q : ℕ} {ι_d : Type*} [Fintype ι_d]
    (ε_data : ℝ) (forwardLoss : (X → Fin P → ℝ) → (ℝ → ℝ → ℝ) → ℝ)
    (obsProj : (Fin P → ℝ) → (Fin Q → ℝ)) (obs_x : ι_d → X)
    (obs_u : ι_d → EuclideanSpace ℝ (Fin Q)) (u : X → Fin P → ℝ) (s : ℝ → ℝ → ℝ) :
    inverseCvPINNLossOn ε_data forwardLoss obsProj obs_x obs_u u s =
      inverseCvPINNLoss ε_data (forwardLoss u s) (partialObsDataLoss obsProj obs_x obs_u u) := rfl

theorem inverseCvPINNLoss_nonneg {ε_data L_fwd dataLossVal : ℝ}
    (hε : 0 ≤ ε_data) (hfwd : 0 ≤ L_fwd) (hdata : 0 ≤ dataLossVal) :
    0 ≤ inverseCvPINNLoss ε_data L_fwd dataLossVal := add_nonneg hfwd (mul_nonneg hε hdata)

/-- Thermodynamic admissibility regularization penalty
$\mathcal{L}_R = \|\max(0, -\partial_e s)\|^2_{\ell_2(\mathcal{D}_{\mathrm{EOS}})} +
\|\max(0, \partial_e^2 s)\|^2_{\ell_2(\mathcal{D}_{\mathrm{EOS}})} +
\|\max(0, \partial_\rho(\rho^2 \partial_\rho s))\|^2_{\ell_2(\mathcal{D}_{\mathrm{EOS}})}$. -/
def eosThermoPenaltyLoss {ι_eos : Type*} [Fintype ι_eos]
    (pts_eos : ι_eos → ℝ × ℝ) (s : ℝ → ℝ → ℝ) : ℝ :=
  rmsNormSq (fun i ↦ max 0 (-Thermodynamics.sE s (pts_eos i).1 (pts_eos i).2)) +
    rmsNormSq (fun i ↦ max 0 (Thermodynamics.sEE s (pts_eos i).1 (pts_eos i).2)) +
    rmsNormSq (fun i ↦ max 0
      (deriv (fun r ↦ r ^ 2 * Thermodynamics.sRho s r (pts_eos i).2) (pts_eos i).1))
lemma eosThermoPenaltyLoss_def {ι_eos : Type*} [Fintype ι_eos]
    (pts_eos : ι_eos → ℝ × ℝ) (s : ℝ → ℝ → ℝ) :
    eosThermoPenaltyLoss pts_eos s =
      rmsNormSq (fun i ↦ max 0 (-Thermodynamics.sE s (pts_eos i).1 (pts_eos i).2)) +
        rmsNormSq (fun i ↦ max 0 (Thermodynamics.sEE s (pts_eos i).1 (pts_eos i).2)) +
        rmsNormSq (fun i ↦ max 0
          (deriv (fun r ↦ r ^ 2 * Thermodynamics.sRho s r (pts_eos i).2) (pts_eos i).1)) := rfl

/-- Explicit sum expansion of `eosThermoPenaltyLoss`. -/
theorem eosThermoPenaltyLoss_eq {ι_eos : Type*} [Fintype ι_eos]
    (pts_eos : ι_eos → ℝ × ℝ) (s : ℝ → ℝ → ℝ) :
    eosThermoPenaltyLoss pts_eos s =
      (∑ i : ι_eos, (max 0 (-Thermodynamics.sE s (pts_eos i).1 (pts_eos i).2)) ^ 2) /
          (Fintype.card ι_eos : ℝ) +
        (∑ i : ι_eos, (max 0 (Thermodynamics.sEE s (pts_eos i).1 (pts_eos i).2)) ^ 2) /
          (Fintype.card ι_eos : ℝ) +
        (∑ i : ι_eos, (max 0 (deriv (fun r ↦ r ^ 2 * Thermodynamics.sRho s r (pts_eos i).2)
          (pts_eos i).1)) ^ 2) / (Fintype.card ι_eos : ℝ) := by
  simp only [eosThermoPenaltyLoss_def, rmsNormSq_def, Real.norm_eq_abs, sq_abs]

theorem eosThermoPenaltyLoss_nonneg {ι_eos : Type*} [Fintype ι_eos]
    (pts_eos : ι_eos → ℝ × ℝ) (s : ℝ → ℝ → ℝ) : 0 ≤ eosThermoPenaltyLoss pts_eos s :=
  add_nonneg (add_nonneg (rmsNormSq_nonneg _) (rmsNormSq_nonneg _)) (rmsNormSq_nonneg _)

/-- Exact zero-penalty characterization on nonempty finite collocation sets. -/
theorem eosThermoPenaltyLoss_eq_zero_iff {ι_eos : Type*} [Fintype ι_eos] [Nonempty ι_eos]
    (pts_eos : ι_eos → ℝ × ℝ) (s : ℝ → ℝ → ℝ) :
    eosThermoPenaltyLoss pts_eos s = 0 ↔ ∀ i : ι_eos,
      0 ≤ Thermodynamics.sE s (pts_eos i).1 (pts_eos i).2 ∧
      Thermodynamics.sEE s (pts_eos i).1 (pts_eos i).2 ≤ 0 ∧
      deriv (fun r ↦ r ^ 2 * Thermodynamics.sRho s r (pts_eos i).2) (pts_eos i).1 ≤ 0 := by
  rw [eosThermoPenaltyLoss_def,
    add_eq_zero_iff_of_nonneg (add_nonneg (rmsNormSq_nonneg _) (rmsNormSq_nonneg _))
      (rmsNormSq_nonneg _),
    add_eq_zero_iff_of_nonneg (rmsNormSq_nonneg _) (rmsNormSq_nonneg _),
    rmsNormSq_eq_zero_iff, rmsNormSq_eq_zero_iff, rmsNormSq_eq_zero_iff]
  simp only [max_eq_left_iff, neg_nonpos]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ i ↦ ⟨h1 i, h2 i, h3 i⟩,
    fun h ↦ ⟨⟨fun i ↦ (h i).1, fun i ↦ (h i).2.1⟩, fun i ↦ (h i).2.2⟩⟩

/-- Any EOS satisfying `IsThermoAdmissibleAt` on all collocation points has zero penalty. -/
theorem eosThermoPenaltyLoss_eq_zero_of_isThermoAdmissibleAt {ι_eos : Type*} [Fintype ι_eos]
    (pts_eos : ι_eos → ℝ × ℝ) {s : ℝ → ℝ → ℝ}
    (hadm : ∀ i : ι_eos, IsThermoAdmissibleAt s (pts_eos i).1 (pts_eos i).2) :
    eosThermoPenaltyLoss pts_eos s = 0 := by
  rcases isEmpty_or_nonempty ι_eos with h_empty | _
  · simp [eosThermoPenaltyLoss_eq]
  · exact (eosThermoPenaltyLoss_eq_zero_iff pts_eos s).mpr fun i ↦
      ⟨(hadm i).1.le, (hadm i).2.1, (hadm i).2.2.le⟩

/-- Thermodynamically regularized inverse cvPINN loss
$\mathcal{L}_{\mathrm{inv}} = \mathcal{L}_I + \varepsilon_R \mathcal{L}_R$. -/
def regularizedInverseCvPINNLoss (ε_R L_I L_R : ℝ) : ℝ := L_I + ε_R * L_R
lemma regularizedInverseCvPINNLoss_def (ε_R L_I L_R : ℝ) :
    regularizedInverseCvPINNLoss ε_R L_I L_R = L_I + ε_R * L_R := rfl

/-- Full regularized inverse cvPINN loss evaluated on forward loss, observation loss, and
thermodynamic EOS penalty `eosThermoPenaltyLoss`. -/
def regularizedInverseCvPINNLossOn {X : Type*} {P Q : ℕ} {ι_d ι_eos : Type*}
    [Fintype ι_d] [Fintype ι_eos]
    (ε_R ε_data : ℝ) (forwardLoss : (X → Fin P → ℝ) → (ℝ → ℝ → ℝ) → ℝ)
    (obsProj : (Fin P → ℝ) → (Fin Q → ℝ)) (obs_x : ι_d → X)
    (obs_u : ι_d → EuclideanSpace ℝ (Fin Q)) (pts_eos : ι_eos → ℝ × ℝ)
    (u : X → Fin P → ℝ) (s : ℝ → ℝ → ℝ) : ℝ :=
  regularizedInverseCvPINNLoss ε_R
    (inverseCvPINNLossOn ε_data forwardLoss obsProj obs_x obs_u u s)
    (eosThermoPenaltyLoss pts_eos s)

lemma regularizedInverseCvPINNLossOn_def {X : Type*} {P Q : ℕ} {ι_d ι_eos : Type*}
    [Fintype ι_d] [Fintype ι_eos]
    (ε_R ε_data : ℝ) (forwardLoss : (X → Fin P → ℝ) → (ℝ → ℝ → ℝ) → ℝ)
    (obsProj : (Fin P → ℝ) → (Fin Q → ℝ)) (obs_x : ι_d → X)
    (obs_u : ι_d → EuclideanSpace ℝ (Fin Q)) (pts_eos : ι_eos → ℝ × ℝ)
    (u : X → Fin P → ℝ) (s : ℝ → ℝ → ℝ) :
    regularizedInverseCvPINNLossOn ε_R ε_data forwardLoss obsProj obs_x obs_u pts_eos u s =
      regularizedInverseCvPINNLoss ε_R
        (inverseCvPINNLossOn ε_data forwardLoss obsProj obs_x obs_u u s)
        (eosThermoPenaltyLoss pts_eos s) := rfl

theorem regularizedInverseCvPINNLoss_nonneg {ε_R L_I L_R : ℝ}
    (hε : 0 ≤ ε_R) (hI : 0 ≤ L_I) (hR : 0 ≤ L_R) :
    0 ≤ regularizedInverseCvPINNLoss ε_R L_I L_R := add_nonneg hI (mul_nonneg hε hR)

/-- On positive collocation points, `perfectGasEntropy γ` has zero penalty for $\gamma > 1$. -/
theorem eosThermoPenaltyLoss_perfectGasEntropy_eq_zero {ι_eos : Type*} [Fintype ι_eos]
    (pts_eos : ι_eos → ℝ × ℝ) {γ : ℝ} (hγ : 1 < γ)
    (hpos : ∀ i : ι_eos, 0 < (pts_eos i).1 ∧ 0 < (pts_eos i).2) :
    eosThermoPenaltyLoss pts_eos (perfectGasEntropy γ) = 0 :=
  eosThermoPenaltyLoss_eq_zero_of_isThermoAdmissibleAt pts_eos fun i ↦
    (isThermoAdmissibleAt_perfectGasEntropy_iff (hpos i).1 (hpos i).2).mpr hγ

/-- On nonempty positive collocation sets, `perfectGasEntropy γ` has positive penalty for
$0 < \gamma < 1$. -/
theorem eosThermoPenaltyLoss_perfectGasEntropy_pos {ι_eos : Type*} [Fintype ι_eos] [Nonempty ι_eos]
    (pts_eos : ι_eos → ℝ × ℝ) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hpos : ∀ i : ι_eos, 0 < (pts_eos i).1 ∧ 0 < (pts_eos i).2) :
    0 < eosThermoPenaltyLoss pts_eos (perfectGasEntropy γ) := by
  refine lt_of_le_of_ne (eosThermoPenaltyLoss_nonneg pts_eos (perfectGasEntropy γ)) ?_
  intro hzero; obtain ⟨i₀⟩ := ‹Nonempty ι_eos›
  have hs := ((eosThermoPenaltyLoss_eq_zero_iff pts_eos (perfectGasEntropy γ)).mp hzero.symm i₀).1
  linarith [(perfectGasEntropy_nonphysical_of_pos_lt_one hγ0 hγ1 (hpos i₀).1 (hpos i₀).2).1]

/-- Neural-network complete-EOS parameterization $s(\rho, e) = \mathcal{NN}(\rho, e; \sigma)$. -/
def nnEntropy (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ) (h_in : Φ.inDim = 2) (h_out : Φ.outDim = 1)
    (ρ e : ℝ) : ℝ := Φ.realizeAt a h_in h_out ![ρ, e] 0
lemma nnEntropy_def (Φ : NeuralNetwork.ANN) (a : ℝ → ℝ) (h_in : Φ.inDim = 2)
    (h_out : Φ.outDim = 1) (ρ e : ℝ) :
    nnEntropy Φ a h_in h_out ρ e = Φ.realizeAt a h_in h_out ![ρ, e] 0 := rfl

/-- Every `Real.tanh`-activated `nnEntropy` is $C^k$ smooth on $\mathbb{R}^2$ for all $k$. -/
theorem contDiff_nnEntropy_tanh (Φ : NeuralNetwork.ANN) (h_in : Φ.inDim = 2)
    (h_out : Φ.outDim = 1) {k : WithTop ℕ∞} :
    ContDiff ℝ k (Function.uncurry (nnEntropy Φ Real.tanh h_in h_out)) := by
  let vecMap : ℝ × ℝ → Fin 2 → ℝ := fun q i ↦ match i with | 0 => q.1 | 1 => q.2
  have hvec : ContDiff ℝ k vecMap := contDiff_pi.mpr fun i ↦ by
    fin_cases i; exacts [contDiff_fst, contDiff_snd]
  have heval : Function.uncurry (nnEntropy Φ Real.tanh h_in h_out) =
      fun q : ℝ × ℝ ↦ Φ.realizeAt Real.tanh h_in h_out (vecMap q) 0 := by
    ext q; rw [Function.uncurry_apply_pair, nnEntropy_def]; congr 1; ext i; fin_cases i <;> rfl
  rw [heval]
  exact (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).comp
    ((Φ.contDiff_realizeAt NeuralNetwork.contDiff_tanh h_in h_out).comp hvec)

/-- For any `Real.tanh`-activated `nnEntropy`, `IsThermoAdmissibleAt` agrees with the
second-order convexity coefficient inequalities. -/
theorem isThermoAdmissibleAt_nnEntropy_tanh_iff (Φ : NeuralNetwork.ANN) (h_in : Φ.inDim = 2)
    (h_out : Φ.outDim = 1) (ρ e : ℝ) :
    IsThermoAdmissibleAt (nnEntropy Φ Real.tanh h_in h_out) ρ e ↔
      0 < Thermodynamics.sE (nnEntropy Φ Real.tanh h_in h_out) ρ e ∧
        Thermodynamics.entropyConvexC (nnEntropy Φ Real.tanh h_in h_out) ρ e ≤ 0 ∧
        Thermodynamics.entropyConvexA (nnEntropy Φ Real.tanh h_in h_out) ρ e < 0 :=
  isThermoAdmissibleAt_iff_convexCoeff
    ((contDiff_nnEntropy_tanh Φ h_in h_out (k := 2)).contDiffAt)

private def nnEye2 : NeuralNetwork.AffineLayer 2 2 := ⟨1, 0⟩
private def nnOutLayer (w₀ w₁ : ℝ) : NeuralNetwork.AffineLayer 2 1 := ⟨Matrix.of ![![w₀, w₁]], 0⟩
private def nnTanhSigned (w₀ w₁ : ℝ) : NeuralNetwork.ANN :=
  ⟨2, 1, NeuralNetwork.ANNChain.cons nnEye2 (NeuralNetwork.ANNChain.single (nnOutLayer w₀ w₁))⟩

private lemma nnEntropy_nnTanhSigned_eq (w₀ w₁ ρ e : ℝ) :
    nnEntropy (nnTanhSigned w₀ w₁) Real.tanh rfl rfl ρ e = w₀ * Real.tanh ρ + w₁ * Real.tanh e := by
  dsimp only [nnEntropy, nnTanhSigned]
  rw [NeuralNetwork.ANN.realizeAt_rfl]
  simp only [NeuralNetwork.ANN.realize_mk, NeuralNetwork.ANNChain.realize_cons,
    NeuralNetwork.ANNChain.realize_single, NeuralNetwork.AffineLayer.eval_apply,
    NeuralNetwork.multidimAct_apply, nnEye2, nnOutLayer, Pi.zero_apply, add_zero, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, Fin.reduceEq,
    not_false_eq_true, one_mul, zero_mul, zero_add]

private lemma hasDerivAt_tanh_real (x : ℝ) : HasDerivAt Real.tanh (Real.cosh x ^ 2)⁻¹ x := by
  rw [show Real.tanh = fun t ↦ Real.sinh t / Real.cosh t from funext Real.tanh_eq_sinh_div_cosh]
  refine ((Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x)
    (Real.cosh_pos x).ne').congr_deriv ?_
  have hch := Real.cosh_sq_sub_sinh_sq x; field_simp [(Real.cosh_pos x).ne']; linarith

private lemma abs_tanh_lt_one (x : ℝ) : |Real.tanh x| < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos x),
    div_lt_one (Real.cosh_pos x), abs_lt]
  have hp := Real.exp_pos x; have hn := Real.exp_pos (-x)
  rw [Real.sinh_eq, Real.cosh_eq]; constructor <;> linarith

/-- Concrete positive witness: a `Real.tanh`-activated `NeuralNetwork.ANN` satisfying
`IsThermoAdmissibleAt`, full `IsConvexThermoState`, positive `eosSoundSpeedSq`, and zero
`eosThermoPenaltyLoss` at $(\frac{1}{2}, \frac{1}{2})$. -/
theorem exists_tanh_ann_admissible_and_zero_penalty :
    ∃ (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = 2) (hout : Φ.outDim = 1),
      let s := nnEntropy Φ Real.tanh hin hout
      IsThermoAdmissibleAt s (1 / 2) (1 / 2) ∧
        Thermodynamics.IsConvexThermoState s (1 / 2) (1 / 2) ∧
        0 < eosSoundSpeedSq s (1 / 2) (1 / 2) ∧
        eosThermoPenaltyLoss (fun _ : Fin 1 ↦ (1 / 2, 1 / 2)) s = 0 := by
  refine ⟨nnTanhSigned (-1) 1, rfl, rfl, ?_⟩
  intro s
  have hs_eq : ∀ ρ e : ℝ, s ρ e = -Real.tanh ρ + Real.tanh e := fun ρ e ↦ by
    simpa [s] using (nnEntropy_nnTanhSigned_eq (-1) 1 ρ e).trans (by ring)
  have hsE_fn : ∀ ρ e : ℝ, Thermodynamics.sE s ρ e = (Real.cosh e ^ 2)⁻¹ := fun ρ e ↦
    (by simpa [hs_eq] using (hasDerivAt_tanh_real e).const_add (-Real.tanh ρ) :
      HasDerivAt (fun u ↦ s ρ u) (Real.cosh e ^ 2)⁻¹ e).deriv
  have hsRho_fn : ∀ ρ e : ℝ, Thermodynamics.sRho s ρ e = -(Real.cosh ρ ^ 2)⁻¹ := fun ρ e ↦
    (by simpa [hs_eq] using ((hasDerivAt_tanh_real ρ).neg).add_const (Real.tanh e) :
      HasDerivAt (fun r ↦ s r e) (-(Real.cosh ρ ^ 2)⁻¹) ρ).deriv
  have hsRhoE : Thermodynamics.sRhoE s (1 / 2) (1 / 2) = 0 := by
    rw [Thermodynamics.sRhoE_def, show (fun u ↦ Thermodynamics.sRho s (1 / 2) u) =
      fun _ ↦ -(Real.cosh (1 / 2) ^ 2)⁻¹ from funext fun u ↦ hsRho_fn (1 / 2) u, deriv_const]
  have hcosh_inv : HasDerivAt (fun r ↦ (Real.cosh r ^ 2)⁻¹)
      (-2 * Real.sinh (1 / 2) / Real.cosh (1 / 2) ^ 3) (1 / 2) := by
    have hpow : HasDerivAt (fun r ↦ Real.cosh r ^ 2)
        (2 * Real.cosh (1 / 2) * Real.sinh (1 / 2)) (1 / 2) := by
      simpa [mul_comm, mul_assoc] using (Real.hasDerivAt_cosh (1 / 2)).fun_pow 2
    refine (hpow.inv (pow_ne_zero 2 (Real.cosh_pos (1 / 2)).ne')).congr_deriv ?_
    field_simp [(Real.cosh_pos (1 / 2)).ne']
  have hsEE_neg : Thermodynamics.sEE s (1 / 2) (1 / 2) < 0 := by
    rw [Thermodynamics.sEE_def, show (fun u ↦ Thermodynamics.sE s (1 / 2) u) =
      fun u ↦ (Real.cosh u ^ 2)⁻¹ from funext fun u ↦ hsE_fn (1 / 2) u, hcosh_inv.deriv]
    exact div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (by norm_num) (Real.sinh_pos_iff.mpr (by norm_num)))
      (pow_pos (Real.cosh_pos _) 3)
  have hA_neg : deriv (fun r ↦ r ^ 2 * Thermodynamics.sRho s r (1 / 2)) (1 / 2) < 0 := by
    rw [show (fun r ↦ r ^ 2 * Thermodynamics.sRho s r (1 / 2)) =
      fun r ↦ -(r ^ 2 * (Real.cosh r ^ 2)⁻¹) from funext fun r ↦ by
        rw [hsRho_fn r (1 / 2)]; ring,
      ((hasDerivAt_pow 2 (1 / 2)).fun_mul hcosh_inv).fun_neg.deriv]
    have hcosh := Real.cosh_pos (1 / 2)
    have htanh : Real.tanh (1 / 2) < 1 := (abs_lt.mp (abs_tanh_lt_one (1 / 2))).2
    have hval : -(2 * (1 / 2 : ℝ) * (Real.cosh (1 / 2) ^ 2)⁻¹ +
        (1 / 2) ^ 2 * (-2 * Real.sinh (1 / 2) / Real.cosh (1 / 2) ^ 3)) =
        -(1 - (1 / 2) * Real.tanh (1 / 2)) / Real.cosh (1 / 2) ^ 2 := by
      rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hcosh.ne']; ring
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    rw [hval]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (by linarith)) (sq_pos_of_pos hcosh)
  have hadm : IsThermoAdmissibleAt s (1 / 2) (1 / 2) :=
    ⟨by rw [hsE_fn]; positivity, hsEE_neg.le, hA_neg⟩
  have hconv := isConvexThermoState_of_isThermoAdmissibleAt_of_sRhoE_eq_zero (by norm_num)
    ((contDiff_nnEntropy_tanh (nnTanhSigned (-1) 1) rfl rfl (k := 2)).contDiffAt)
    hsRhoE hadm hsEE_neg
  exact ⟨hadm, hconv, eosSoundSpeedSq_pos_of_isConvexThermoState hconv,
    eosThermoPenaltyLoss_eq_zero_of_isThermoAdmissibleAt _ fun _ ↦ hadm⟩

/-- Concrete negative witness: flipping the output weights of the `Real.tanh` network produces an
inadmissible EOS with $\partial_e s < 0$ and strictly positive `eosThermoPenaltyLoss`. -/
theorem exists_tanh_ann_inadmissible_and_pos_penalty :
    ∃ (Φ : NeuralNetwork.ANN) (hin : Φ.inDim = 2) (hout : Φ.outDim = 1),
      let s := nnEntropy Φ Real.tanh hin hout
      ¬ IsThermoAdmissibleAt s (1 / 2) (1 / 2) ∧
        0 < eosThermoPenaltyLoss (fun _ : Fin 1 ↦ (1 / 2, 1 / 2)) s := by
  refine ⟨nnTanhSigned 1 (-1), rfl, rfl, ?_⟩
  intro s
  have hs_eq : ∀ ρ e : ℝ, s ρ e = Real.tanh ρ - Real.tanh e := fun ρ e ↦ by
    simpa [s] using (nnEntropy_nnTanhSigned_eq 1 (-1) ρ e).trans (by ring)
  have hsE : Thermodynamics.sE s (1 / 2) (1 / 2) = -(Real.cosh (1 / 2) ^ 2)⁻¹ := by
    have hd : HasDerivAt (fun u ↦ Real.tanh (1 / 2) - Real.tanh u)
        (-(Real.cosh (1 / 2) ^ 2)⁻¹) (1 / 2) := by
      simpa [sub_eq_add_neg] using
        ((hasDerivAt_tanh_real (1 / 2)).neg).const_add (Real.tanh (1 / 2))
    rw [Thermodynamics.sE_def, show (fun u ↦ s (1 / 2) u) = fun u ↦ Real.tanh (1 / 2) - Real.tanh u
      from funext (hs_eq (1 / 2)), hd.deriv]
  have hsE_neg : Thermodynamics.sE s (1 / 2) (1 / 2) < 0 := by
    rw [hsE]; exact neg_neg_of_pos (inv_pos.mpr (sq_pos_of_pos (Real.cosh_pos _)))
  refine ⟨fun hadm ↦ by linarith [hadm.1], lt_of_le_of_ne (eosThermoPenaltyLoss_nonneg _ s) ?_⟩
  intro hzero
  linarith [((eosThermoPenaltyLoss_eq_zero_iff (fun _ : Fin 1 ↦ (1 / 2, 1 / 2)) s).mp
    hzero.symm 0).1]

end InverseLossesAndNN

end Papers.arxiv_2012_05343
