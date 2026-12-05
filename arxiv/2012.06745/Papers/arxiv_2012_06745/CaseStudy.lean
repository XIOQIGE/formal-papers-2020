module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yao Xuan, Robert Balkin, Jiequn Han, Ruimeng Hu, Hector D. Ceniceros,
"Optimal Policies for a Pandemic: A Stochastic Game Approach and a Deep Learning Algorithm",
arXiv:2012.06745 (v1), https://arxiv.org/abs/2012.06745v1. Original paper copyright (c) 2020
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.GameTheory.Basic
public import Papers.arxiv_2012_06745.Model
public import Papers.arxiv_2012_06745.Transmission

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# NY-NJ-PA COVID-19 Case Study, Comparative Statics, Multiple Nash Equilibria, and Appendix A.1

Formalizes Section 4,
Appendix A.1 (, `\eqref{app:Xt}`), and Appendix B.3
of Xuan–Balkin–Han–Hu–Ceniceros (arXiv:2012.06745v1):
1. NY-NJ-PA COVID-19 parameters (`nyNjPaParams`), admissibility, dominance, and symmetry.
2. Comparative statics in `deathWeight = a`, policy threshold `a₀`, and NY-NJ-PA step witnesses.
3. Compliance `θ = 0` collapse and target-attenuation statics (`θ = 0.99` vs `θ = 0.90`).
4. Two distinct Nash equilibria (`ℓ^*_ctrl = 2/5` vs `ℓ^*_zero = 0`) in the continuous `[0, 1]`
   two-region two-step discrete SEIR game (`GameTheory.IsNashEquilibriumOn`).
5. Appendix A.1 `j mod N` indexing discrepancy (`N = 1, 3`) and `(j - 1) mod N + 1` repair.

## Main declarations

- `Papers.arxiv_2012_06745.nyNjPaParams`,
  `Papers.arxiv_2012_06745.isAdmissibleSeirParams_nyNjPaParams`,
  `Papers.arxiv_2012_06745.nyNjPaParams_beta_dominance`,
  `Papers.arxiv_2012_06745.nyNjPaParams_beta_symm`.
- `Papers.arxiv_2012_06745.seirEconomicRunningCost`,
  `Papers.arxiv_2012_06745.seirInfectiousRunningCost`,
  `Papers.arxiv_2012_06745.seirEconomicCost`, `Papers.arxiv_2012_06745.seirInfectiousCost`,
  `Papers.arxiv_2012_06745.seirRunningCost_mono_deathWeight`,
  `Papers.arxiv_2012_06745.seirExpectedCost_mono_deathWeight`,
  `Papers.arxiv_2012_06745.seirExpectedCost_strictMono_deathWeight`,
  `Papers.arxiv_2012_06745.seirExpectedCost_diff_deathWeight_threshold`,
  `Papers.arxiv_2012_06745.nyNjPaStepTraj`, `Papers.arxiv_2012_06745.nyNjPaStepLockdown`,
  `Papers.arxiv_2012_06745.nyNjPa_step_threshold_bounds`,
  `Papers.arxiv_2012_06745.nyNjPa_step_cost_lt_at_6p25`,
  `Papers.arxiv_2012_06745.nyNjPa_step_cost_lt_at_100`.
- `Papers.arxiv_2012_06745.seirDrift_theta_zero`,
  `Papers.arxiv_2012_06745.isSeirVectorProcess_theta_zero`,
  `Papers.arxiv_2012_06745.seirExpectedCost_theta_zero_le_zero_lockdown`,
  `Papers.arxiv_2012_06745.seirExpectedCost_theta_zero_lt_zero_lockdown`,
  `Papers.arxiv_2012_06745.effectiveLockdownRate_strictAntiOn_theta`,
  `Papers.arxiv_2012_06745.target_attenuation_lockdown_lt`,
  `Papers.arxiv_2012_06745.nyNjPa_theta_comparison_witness`.
- `Papers.arxiv_2012_06745.discreteSeirCost`, `Papers.arxiv_2012_06745.discreteSeirCost_symm`,
  `Papers.arxiv_2012_06745.discreteSeirStates_bounds_on_Icc`,
  `Papers.arxiv_2012_06745.isNashEquilibriumOn_discreteSeirCtrlEq`,
  `Papers.arxiv_2012_06745.isNashEquilibriumOn_discreteSeirZeroEq`,
  `Papers.arxiv_2012_06745.exists_multiple_discreteSeirNashEquilibria`.
- `Papers.arxiv_2012_06745.appA1RawIndex`, `Papers.arxiv_2012_06745.appA1CorrectedIndex`,
  `Papers.arxiv_2012_06745.appA1RawIndex_not_mem_Icc_of_dvd`,
  `Papers.arxiv_2012_06745.appA1RepairedDrift_eq_seirDrift`.

## Source correspondence & errata

- `main.tex` (`arXiv:2012.06745v1`): Section 4, Appendix B.3, and Appendix A.1
  (`\eqref{app:Xt}`, line 548).
- **Appendix A.1 indexing discrepancy**: for `j ∈ {N+1, ..., 2N}` and `j ∈ {2N+1, ..., 3N}` under
  1-based labels `{1, ..., N}`, `j' = j mod N` gives `0 ∉ {1, ..., N}` at `j = 2N, 3N`
  (`appA1RawIndex_not_mem_Icc_of_dvd` for `N = 1, 3`); `(j - 1) mod N + 1` stays in `{1, ..., N}`
  and agrees with `seirDrift` (`appA1RepairedDrift_eq_seirDrift`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal

namespace Papers.arxiv_2012_06745

/-! ### 1. NY-NJ-PA COVID-19 Parameters -/

/-- COVID-19 case-study parameters for New York (`0`), New Jersey (`1`), and Pennsylvania (`2`)
from Section 4, parameterized by attention weight `a`, compliance `θ`, and horizon `T`. -/
def nyNjPaParams (a θ : ℝ) (T : ℝ≥0) : SeirParams 3 where
  horizon := T
  beta := effectiveTransmissionRate 3 nyNjPaBeta0 nyNjPaTravelFraction nyNjPaPopulations
  theta := θ; vacc := fun _ ↦ 0; recov := fun _ ↦ 1 / 13; gamma := 1 / 5
  sigmaS := fun _ ↦ 0.0002; sigmaE := fun _ ↦ 0.0002; discount := 0
  pop := nyNjPaPopulations; wage := 172.6; deathRate := 0.0005; deathCost := 1.95e6
  hospRate := 228.7e-5; hospCost := 73300 / 13; deathWeight := a; healthCost := 0

theorem nyNjPaParams_def (a θ : ℝ) (T : ℝ≥0) : nyNjPaParams a θ T = {
    horizon := T,
    beta := effectiveTransmissionRate 3 nyNjPaBeta0 nyNjPaTravelFraction nyNjPaPopulations,
    theta := θ, vacc := fun _ ↦ 0, recov := fun _ ↦ 1 / 13, gamma := 1 / 5,
    sigmaS := fun _ ↦ 0.0002, sigmaE := fun _ ↦ 0.0002, discount := 0,
    pop := nyNjPaPopulations, wage := 172.6, deathRate := 0.0005, deathCost := 1.95e6,
    hospRate := 228.7e-5, hospCost := 73300 / 13, deathWeight := a, healthCost := 0 } := rfl

section NyNjPaFields
variable (a θ : ℝ) (T : ℝ≥0)
@[simp, grind =] theorem nyNjPaParams_horizon : (nyNjPaParams a θ T).horizon = T := rfl
@[simp, grind =] theorem nyNjPaParams_beta : (nyNjPaParams a θ T).beta =
    effectiveTransmissionRate 3 nyNjPaBeta0 nyNjPaTravelFraction nyNjPaPopulations := rfl
@[simp, grind =] theorem nyNjPaParams_theta : (nyNjPaParams a θ T).theta = θ := rfl
@[simp, grind =] theorem nyNjPaParams_vacc : (nyNjPaParams a θ T).vacc = fun _ ↦ 0 := rfl
@[simp, grind =] theorem nyNjPaParams_recov : (nyNjPaParams a θ T).recov = fun _ ↦ 1 / 13 := rfl
@[simp, grind =] theorem nyNjPaParams_gamma : (nyNjPaParams a θ T).gamma = 1 / 5 := rfl
@[simp, grind =] theorem nyNjPaParams_sigmaS : (nyNjPaParams a θ T).sigmaS = fun _ ↦ 0.0002 := rfl
@[simp, grind =] theorem nyNjPaParams_sigmaE : (nyNjPaParams a θ T).sigmaE = fun _ ↦ 0.0002 := rfl
@[simp, grind =] theorem nyNjPaParams_discount : (nyNjPaParams a θ T).discount = 0 := rfl
@[simp, grind =] theorem nyNjPaParams_pop : (nyNjPaParams a θ T).pop = nyNjPaPopulations := rfl
@[simp, grind =] theorem nyNjPaParams_wage : (nyNjPaParams a θ T).wage = 172.6 := rfl
@[simp, grind =] theorem nyNjPaParams_deathRate : (nyNjPaParams a θ T).deathRate = 0.0005 := rfl
@[simp, grind =] theorem nyNjPaParams_deathCost : (nyNjPaParams a θ T).deathCost = 1.95e6 := rfl
@[simp, grind =] theorem nyNjPaParams_hospRate : (nyNjPaParams a θ T).hospRate = 228.7e-5 := rfl
@[simp, grind =] theorem nyNjPaParams_hospCost : (nyNjPaParams a θ T).hospCost = 73300 / 13 := rfl
@[simp, grind =] theorem nyNjPaParams_deathWeight : (nyNjPaParams a θ T).deathWeight = a := rfl
@[simp, grind =] theorem nyNjPaParams_healthCost : (nyNjPaParams a θ T).healthCost = 0 := rfl
end NyNjPaFields

/-- Admissibility of `nyNjPaParams a θ T` whenever `0 < T`, `0 ≤ a`, and `θ ∈ [0, 1]`. -/
theorem isAdmissibleSeirParams_nyNjPaParams {a θ : ℝ} {T : ℝ≥0}
    (hT : 0 < T) (ha : 0 ≤ a) (hθ : θ ∈ Set.Icc 0 1) :
    IsAdmissibleSeirParams (nyNjPaParams a θ T) := by
  rw [isAdmissibleSeirParams_iff]
  refine ⟨by norm_num, hT, nyNjPa_effectiveTransmissionRate_pos, hθ,
    ⟨fun _ _ _ _ _ ↦ le_rfl, fun _ _ ↦ le_rfl⟩, fun _ _ ↦ by norm_num, by norm_num,
    fun _ ↦ ⟨by norm_num, by norm_num⟩, by norm_num, nyNjPaPopulations_pos, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, ha, by norm_num⟩

/-- Within-state transmission dominance for `nyNjPaParams`: `4 * β^{nk} < β^{nn}` for `n ≠ k`. -/
theorem nyNjPaParams_beta_dominance {a θ : ℝ} {T : ℝ≥0} {n k : Fin 3} (hnk : n ≠ k) :
    4 * (nyNjPaParams a θ T).beta n k < (nyNjPaParams a θ T).beta n n := by
  rw [nyNjPaParams_beta]; exact nyNjPa_effectiveTransmissionRate_dominance n k hnk

/-- Population-squared symmetry of the NY-NJ-PA transmission matrix on `nyNjPaParams`. -/
theorem nyNjPaParams_beta_symm (a θ : ℝ) (T : ℝ≥0) (n k : Fin 3) :
    (nyNjPaPopulations n) ^ 2 * (nyNjPaParams a θ T).beta n k =
      (nyNjPaPopulations k) ^ 2 * (nyNjPaParams a θ T).beta k n := by
  rw [nyNjPaParams_beta]
  exact effectiveTransmissionRate_mul_sq_comm
    (nyNjPaPopulations_pos n).ne' (nyNjPaPopulations_pos k).ne'

/-! ### 2. Comparative Statics in `a` (`deathWeight`) and NY-NJ-PA Threshold -/

/-- Economic and health-grant component of the discounted running cost for region `n`. -/
def seirEconomicRunningCost {N : ℕ} (p : SeirParams N) (n : Fin N) (t : ℝ)
    (x : Fin (3 * N) → ℝ) (ℓn hn : ℝ) : ℝ :=
  Real.exp (-p.discount * t) * p.pop n *
      ((x (sStateIdx n) + x (eStateIdx n) + x (iStateIdx n)) * ℓn * p.wage) +
    Real.exp (-p.discount * t) * p.healthCost * hn ^ 2

theorem seirEconomicRunningCost_def {N : ℕ} (p : SeirParams N) (n : Fin N) :
    seirEconomicRunningCost p n = fun t x ℓn hn ↦ Real.exp (-p.discount * t) * p.pop n *
      ((x (sStateIdx n) + x (eStateIdx n) + x (iStateIdx n)) * ℓn * p.wage) +
      Real.exp (-p.discount * t) * p.healthCost * hn ^ 2 := rfl

@[simp, grind =] theorem seirEconomicRunningCost_apply {N : ℕ} (p : SeirParams N) (n : Fin N)
    (t : ℝ) (x : Fin (3 * N) → ℝ) (ℓn hn : ℝ) : seirEconomicRunningCost p n t x ℓn hn =
    Real.exp (-p.discount * t) * p.pop n *
      ((x (sStateIdx n) + x (eStateIdx n) + x (iStateIdx n)) * ℓn * p.wage) +
      Real.exp (-p.discount * t) * p.healthCost * hn ^ 2 := rfl

/-- Unit-weight (`a = 1`) discounted death and hospitalization running cost for region `n`. -/
def seirInfectiousRunningCost {N : ℕ} (p : SeirParams N) (n : Fin N) (t : ℝ)
    (x : Fin (3 * N) → ℝ) : ℝ :=
  Real.exp (-p.discount * t) * p.pop n *
    (p.deathRate * x (iStateIdx n) * p.deathCost + p.hospRate * x (iStateIdx n) * p.hospCost)

theorem seirInfectiousRunningCost_def {N : ℕ} (p : SeirParams N) (n : Fin N) :
    seirInfectiousRunningCost p n = fun t x ↦ Real.exp (-p.discount * t) * p.pop n *
      (p.deathRate * x (iStateIdx n) * p.deathCost + p.hospRate * x (iStateIdx n) * p.hospCost) :=
  rfl

@[simp, grind =] theorem seirInfectiousRunningCost_apply {N : ℕ} (p : SeirParams N) (n : Fin N)
    (t : ℝ) (x : Fin (3 * N) → ℝ) : seirInfectiousRunningCost p n t x =
    Real.exp (-p.discount * t) * p.pop n *
      (p.deathRate * x (iStateIdx n) * p.deathCost + p.hospRate * x (iStateIdx n) * p.hospCost) :=
  rfl

/-- Affine decomposition of `seirRunningCost` in `deathWeight`. -/
theorem seirRunningCost_eq_economic_add_deathWeight {N : ℕ} (p : SeirParams N) (a : ℝ)
    (n : Fin N) (t : ℝ) (x : Fin (3 * N) → ℝ) (ℓn hn : ℝ) :
    seirRunningCost { p with deathWeight := a } n t x ℓn hn =
      seirEconomicRunningCost p n t x ℓn hn + a * seirInfectiousRunningCost p n t x := by
  simp only [seirRunningCost_apply, seirEconomicRunningCost_apply, seirInfectiousRunningCost_apply]
  ring

/-- Expected cumulative discounted economic and health-grant cost over `[0, p.horizon]`. -/
def seirEconomicCost {N : ℕ} (p : SeirParams N)
    (X : ℝ≥0 → MultiWienerSpace (Fin (2 * N)) → Fin (3 * N) → ℝ)
    (ℓ h : Fin N → ℝ → (Fin (3 * N) → ℝ) → ℝ) (n : Fin N) : ℝ :=
  ∫ ω, (∫ s in Set.Ioc 0 p.horizon, seirEconomicRunningCost p n (s : ℝ) (X s ω)
    (ℓ n (s : ℝ) (X s ω)) (h n (s : ℝ) (X s ω)) ∂nnvolume) ∂(multiWienerMeasure (Fin (2 * N)))

theorem seirEconomicCost_def {N : ℕ} (p : SeirParams N)
    (X : ℝ≥0 → MultiWienerSpace (Fin (2 * N)) → Fin (3 * N) → ℝ)
    (ℓ h : Fin N → ℝ → (Fin (3 * N) → ℝ) → ℝ) (n : Fin N) : seirEconomicCost p X ℓ h n =
    ∫ ω, (∫ s in Set.Ioc 0 p.horizon, seirEconomicRunningCost p n (s : ℝ) (X s ω)
      (ℓ n (s : ℝ) (X s ω)) (h n (s : ℝ) (X s ω)) ∂nnvolume)
      ∂(multiWienerMeasure (Fin (2 * N))) := rfl

@[simp, grind =] theorem seirEconomicCost_apply {N : ℕ} (p : SeirParams N)
    (X : ℝ≥0 → MultiWienerSpace (Fin (2 * N)) → Fin (3 * N) → ℝ)
    (ℓ h : Fin N → ℝ → (Fin (3 * N) → ℝ) → ℝ) (n : Fin N) : seirEconomicCost p X ℓ h n =
    ∫ ω, (∫ s in Set.Ioc 0 p.horizon, seirEconomicRunningCost p n (s : ℝ) (X s ω)
      (ℓ n (s : ℝ) (X s ω)) (h n (s : ℝ) (X s ω)) ∂nnvolume)
      ∂(multiWienerMeasure (Fin (2 * N))) := rfl

/-- Expected cumulative discounted death and hospitalization load integral at `a = 1`. -/
def seirInfectiousCost {N : ℕ} (p : SeirParams N)
    (X : ℝ≥0 → MultiWienerSpace (Fin (2 * N)) → Fin (3 * N) → ℝ) (n : Fin N) : ℝ :=
  ∫ ω, (∫ s in Set.Ioc 0 p.horizon,
    seirInfectiousRunningCost p n (s : ℝ) (X s ω) ∂nnvolume) ∂(multiWienerMeasure (Fin (2 * N)))

theorem seirInfectiousCost_def {N : ℕ} (p : SeirParams N)
    (X : ℝ≥0 → MultiWienerSpace (Fin (2 * N)) → Fin (3 * N) → ℝ) (n : Fin N) :
    seirInfectiousCost p X n = ∫ ω, (∫ s in Set.Ioc 0 p.horizon,
      seirInfectiousRunningCost p n (s : ℝ) (X s ω) ∂nnvolume)
      ∂(multiWienerMeasure (Fin (2 * N))) := rfl

@[simp, grind =] theorem seirInfectiousCost_apply {N : ℕ} (p : SeirParams N)
    (X : ℝ≥0 → MultiWienerSpace (Fin (2 * N)) → Fin (3 * N) → ℝ) (n : Fin N) :
    seirInfectiousCost p X n = ∫ ω, (∫ s in Set.Ioc 0 p.horizon,
      seirInfectiousRunningCost p n (s : ℝ) (X s ω) ∂nnvolume)
      ∂(multiWienerMeasure (Fin (2 * N))) := rfl

/-- Vector SDE drift is invariant under changing `deathWeight`. -/
theorem seirDrift_with_deathWeight {N : ℕ} (p : SeirParams N) (a : ℝ)
    (x : Fin (3 * N) → ℝ) (ℓ h : Fin N → ℝ) :
    seirDrift { p with deathWeight := a } x ℓ h = seirDrift p x ℓ h := by
  ext j; rcases finThreeMul_cases j with ⟨n, rfl⟩ | ⟨n, rfl⟩ | ⟨n, rfl⟩ <;>
    simp only [seirDrift_sStateIdx, seirDrift_eStateIdx, seirDrift_iStateIdx]

/-- Vector SDE diffusion is invariant under changing `deathWeight`. -/
theorem seirDiffusion_with_deathWeight {N : ℕ} (p : SeirParams N) (a : ℝ)
    (x : Fin (3 * N) → ℝ) : seirDiffusion { p with deathWeight := a } x = seirDiffusion p x := by
  ext j k; rcases finThreeMul_cases j with ⟨n, rfl⟩ | ⟨n, rfl⟩ | ⟨n, rfl⟩ <;>
    rcases finTwoMul_cases k with ⟨m, rfl⟩ | ⟨m, rfl⟩ <;>
    simp only [seirDiffusion_sStateIdx_sNoiseIdx, seirDiffusion_sStateIdx_eNoiseIdx,
      seirDiffusion_eStateIdx_sNoiseIdx, seirDiffusion_eStateIdx_eNoiseIdx,
      seirDiffusion_iStateIdx_sNoiseIdx, seirDiffusion_iStateIdx_eNoiseIdx]

/-- Changing `deathWeight` leaves the vector SEIR SDE solution condition invariant. -/
theorem isSeirVectorProcess_with_deathWeight {N : ℕ} (p : SeirParams N) (a : ℝ)
    (ℓ h : Fin N → ℝ → (Fin (3 * N) → ℝ) → ℝ)
    (X : ℝ≥0 → MultiWienerSpace (Fin (2 * N)) → Fin (3 * N) → ℝ) :
    IsSeirVectorProcess { p with deathWeight := a } ℓ h X ↔ IsSeirVectorProcess p ℓ h X := by
  simp only [isSeirVectorProcess_iff, seirDrift_with_deathWeight, seirDiffusion_with_deathWeight]

/-- Monotonicity of `seirRunningCost` in `deathWeight` when `i_n ≥ 0` and cost coefficients are
nonnegative. -/
theorem seirRunningCost_mono_deathWeight {N : ℕ} {p : SeirParams N} {n : Fin N} {t : ℝ}
    {x : Fin (3 * N) → ℝ} {ℓn hn a₁ a₂ : ℝ} (hP : 0 ≤ p.pop n) (hκ : 0 ≤ p.deathRate)
    (hχ : 0 ≤ p.deathCost) (hpr : 0 ≤ p.hospRate) (hc : 0 ≤ p.hospCost)
    (hi : 0 ≤ x (iStateIdx n)) (ha : a₁ ≤ a₂) :
    seirRunningCost { p with deathWeight := a₁ } n t x ℓn hn ≤
      seirRunningCost { p with deathWeight := a₂ } n t x ℓn hn := by
  rw [seirRunningCost_eq_economic_add_deathWeight, seirRunningCost_eq_economic_add_deathWeight]
  have hinf : 0 ≤ seirInfectiousRunningCost p n t x := by
    rw [seirInfectiousRunningCost_apply]; positivity
  linarith [mul_le_mul_of_nonneg_right ha hinf]

/-- Nonnegativity of `seirInfectiousCost` under nonnegative infectious proportions and cost
parameters. -/
theorem seirInfectiousCost_nonneg {N : ℕ} {p : SeirParams N}
    {X : ℝ≥0 → MultiWienerSpace (Fin (2 * N)) → Fin (3 * N) → ℝ} {n : Fin N}
    (hP : 0 ≤ p.pop n) (hκ : 0 ≤ p.deathRate) (hχ : 0 ≤ p.deathCost)
    (hpr : 0 ≤ p.hospRate) (hc : 0 ≤ p.hospCost)
    (hi : ∀ᵐ ω ∂(multiWienerMeasure (Fin (2 * N))),
      ∀ s ∈ Set.Ioc 0 p.horizon, 0 ≤ X s ω (iStateIdx n)) :
    0 ≤ seirInfectiousCost p X n := by
  rw [seirInfectiousCost_apply]; refine integral_nonneg_of_ae ?_
  filter_upwards [hi] with ω hω
  refine setIntegral_nonneg measurableSet_Ioc fun s hs ↦ ?_
  have hsi := hω s hs; rw [seirInfectiousRunningCost_apply]; positivity

private lemma setIntegral_Ioc_pos_of_pos {T : ℝ≥0} {f : ℝ≥0 → ℝ} (hT : 0 < T)
    (hf_int : IntegrableOn f (Set.Ioc 0 T) nnvolume) (hf_pos : ∀ s ∈ Set.Ioc 0 T, 0 < f s) :
    0 < ∫ s in Set.Ioc 0 T, f s ∂nnvolume := by
  have hnn : 0 ≤ᵐ[nnvolume.restrict (Set.Ioc 0 T)] f :=
    (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ (hf_pos s hs).le
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hf_int,
    Set.inter_eq_right.mpr fun s hs ↦ (hf_pos s hs).ne', nnvolume_Ioc, tsub_zero]
  exact ENNReal.coe_pos.mpr hT

private lemma integral_pos_of_ae_pos {κ : Type*} [Fintype κ] {F : MultiWienerSpace κ → ℝ}
    (hF_int : Integrable F (multiWienerMeasure κ))
    (hF_pos : ∀ᵐ ω ∂(multiWienerMeasure κ), 0 < F ω) :
    0 < ∫ ω, F ω ∂(multiWienerMeasure κ) := by
  rw [integral_pos_iff_support_of_nonneg_ae (hF_pos.mono fun _ h ↦ h.le) hF_int]
  refine pos_iff_ne_zero.mpr fun h0 ↦ ?_
  obtain ⟨ω, hpos, hzero⟩ := (hF_pos.and (measure_eq_zero_iff_ae_notMem.mp h0)).exists
  simp only [Function.mem_support, not_not] at hzero; exact hpos.ne' hzero

/-- Strict positivity of `seirInfectiousCost` when `0 < T`, `0 < P^n`, `0 < κ χ + p c`, and
`I^n > 0` on `(0, T]` almost surely. -/
theorem seirInfectiousCost_pos_of_pos {N : ℕ} {p : SeirParams N}
    {X : ℝ≥0 → MultiWienerSpace (Fin (2 * N)) → Fin (3 * N) → ℝ} {n : Fin N}
    (hT : 0 < p.horizon) (hP : 0 < p.pop n)
    (hrate : 0 < p.deathRate * p.deathCost + p.hospRate * p.hospCost)
    (hi : ∀ᵐ ω ∂(multiWienerMeasure (Fin (2 * N))),
      ∀ s ∈ Set.Ioc 0 p.horizon, 0 < X s ω (iStateIdx n))
    (hInf_in : ∀ᵐ ω ∂(multiWienerMeasure (Fin (2 * N))), IntegrableOn (fun s : ℝ≥0 ↦
      seirInfectiousRunningCost p n (s : ℝ) (X s ω)) (Set.Ioc 0 p.horizon) nnvolume)
    (hInf_out : Integrable (fun ω ↦ ∫ s in Set.Ioc 0 p.horizon,
      seirInfectiousRunningCost p n (s : ℝ) (X s ω) ∂nnvolume)
      (multiWienerMeasure (Fin (2 * N)))) : 0 < seirInfectiousCost p X n := by
  rw [seirInfectiousCost_apply]; refine integral_pos_of_ae_pos hInf_out ?_
  filter_upwards [hi, hInf_in] with ω hω hi_int
  refine setIntegral_Ioc_pos_of_pos hT hi_int fun s hs ↦ ?_
  have hsi := hω s hs; rw [seirInfectiousRunningCost_apply]
  have hfac : p.deathRate * X s ω (iStateIdx n) * p.deathCost +
      p.hospRate * X s ω (iStateIdx n) * p.hospCost =
      (p.deathRate * p.deathCost + p.hospRate * p.hospCost) * X s ω (iStateIdx n) := by ring
  rw [hfac]; exact mul_pos (mul_pos (Real.exp_pos _) hP) (mul_pos hrate hsi)

section DeathWeightExpected

variable {N : ℕ} {p : SeirParams N}
  {X : ℝ≥0 → MultiWienerSpace (Fin (2 * N)) → Fin (3 * N) → ℝ}
  {ℓ h : Fin N → ℝ → (Fin (3 * N) → ℝ) → ℝ} {n : Fin N}
  (hEcon_in : ∀ᵐ ω ∂(multiWienerMeasure (Fin (2 * N))), IntegrableOn (fun s : ℝ≥0 ↦
    seirEconomicRunningCost p n (s : ℝ) (X s ω) (ℓ n (s : ℝ) (X s ω)) (h n (s : ℝ) (X s ω)))
    (Set.Ioc 0 p.horizon) nnvolume)
  (hInf_in : ∀ᵐ ω ∂(multiWienerMeasure (Fin (2 * N))), IntegrableOn (fun s : ℝ≥0 ↦
    seirInfectiousRunningCost p n (s : ℝ) (X s ω)) (Set.Ioc 0 p.horizon) nnvolume)
  (hEcon_out : Integrable (fun ω ↦ ∫ s in Set.Ioc 0 p.horizon, seirEconomicRunningCost p n
    (s : ℝ) (X s ω) (ℓ n (s : ℝ) (X s ω)) (h n (s : ℝ) (X s ω)) ∂nnvolume)
    (multiWienerMeasure (Fin (2 * N))))
  (hInf_out : Integrable (fun ω ↦ ∫ s in Set.Ioc 0 p.horizon,
    seirInfectiousRunningCost p n (s : ℝ) (X s ω) ∂nnvolume) (multiWienerMeasure (Fin (2 * N))))

include hEcon_in hInf_in hEcon_out hInf_out

/-- Affine decomposition of `seirExpectedCost` as economic cost plus `a * seirInfectiousCost`. -/
theorem seirExpectedCost_eq_economic_add_deathWeight (a : ℝ) :
    seirExpectedCost { p with deathWeight := a } X ℓ h n =
      seirEconomicCost p X ℓ h n + a * seirInfectiousCost p X n := by
  rw [seirExpectedCost_apply, seirEconomicCost_apply, seirInfectiousCost_apply]
  have hinner : ∀ᵐ ω ∂(multiWienerMeasure (Fin (2 * N))),
      (∫ s in Set.Ioc 0 p.horizon, seirRunningCost { p with deathWeight := a } n (s : ℝ) (X s ω)
        (ℓ n (s : ℝ) (X s ω)) (h n (s : ℝ) (X s ω)) ∂nnvolume) =
      (∫ s in Set.Ioc 0 p.horizon, seirEconomicRunningCost p n (s : ℝ) (X s ω)
        (ℓ n (s : ℝ) (X s ω)) (h n (s : ℝ) (X s ω)) ∂nnvolume) +
        a * (∫ s in Set.Ioc 0 p.horizon, seirInfectiousRunningCost p n (s : ℝ) (X s ω)
          ∂nnvolume) := by
    filter_upwards [hEcon_in, hInf_in] with ω he hi
    simp_rw [seirRunningCost_eq_economic_add_deathWeight]
    rw [integral_add he (hi.const_mul a), integral_const_mul]
  rw [integral_congr_ae hinner, integral_add hEcon_out (hInf_out.const_mul a), integral_const_mul]

/-- Monotonicity of `seirExpectedCost` in `deathWeight` when `i_n ≥ 0` and cost parameters are
nonnegative. -/
theorem seirExpectedCost_mono_deathWeight {a₁ a₂ : ℝ} (hP : 0 ≤ p.pop n) (hκ : 0 ≤ p.deathRate)
    (hχ : 0 ≤ p.deathCost) (hpr : 0 ≤ p.hospRate) (hc : 0 ≤ p.hospCost)
    (hi : ∀ᵐ ω ∂(multiWienerMeasure (Fin (2 * N))),
      ∀ s ∈ Set.Ioc 0 p.horizon, 0 ≤ X s ω (iStateIdx n)) (ha : a₁ ≤ a₂) :
    seirExpectedCost { p with deathWeight := a₁ } X ℓ h n ≤
      seirExpectedCost { p with deathWeight := a₂ } X ℓ h n := by
  rw [seirExpectedCost_eq_economic_add_deathWeight hEcon_in hInf_in hEcon_out hInf_out a₁,
    seirExpectedCost_eq_economic_add_deathWeight hEcon_in hInf_in hEcon_out hInf_out a₂]
  linarith [mul_le_mul_of_nonneg_right ha (seirInfectiousCost_nonneg hP hκ hχ hpr hc hi)]

/-- Strict monotonicity of `seirExpectedCost` in `deathWeight` whenever the discounted
infectious-load cost `seirInfectiousCost p X n` is strictly positive. -/
theorem seirExpectedCost_strictMono_deathWeight {a₁ a₂ : ℝ}
    (hinf_pos : 0 < seirInfectiousCost p X n) (ha : a₁ < a₂) :
    seirExpectedCost { p with deathWeight := a₁ } X ℓ h n <
      seirExpectedCost { p with deathWeight := a₂ } X ℓ h n := by
  rw [seirExpectedCost_eq_economic_add_deathWeight hEcon_in hInf_in hEcon_out hInf_out a₁,
    seirExpectedCost_eq_economic_add_deathWeight hEcon_in hInf_in hEcon_out hInf_out a₂]
  nlinarith

end DeathWeightExpected

/-- Critical `deathWeight` threshold separating two policies `(X₁, ℓ₁, h₁)` and `(X₂, ℓ₂, h₂)`
with `seirInfectiousCost p X₂ n < seirInfectiousCost p X₁ n`: for `a > a₀` policy 2 has strictly
lower expected cost, while for `a < a₀` policy 1 has strictly lower expected cost. -/
theorem seirExpectedCost_diff_deathWeight_threshold {N : ℕ} {p : SeirParams N}
    {X₁ X₂ : ℝ≥0 → MultiWienerSpace (Fin (2 * N)) → Fin (3 * N) → ℝ}
    {ℓ₁ ℓ₂ h₁ h₂ : Fin N → ℝ → (Fin (3 * N) → ℝ) → ℝ} {n : Fin N}
    (hEcon1_in : ∀ᵐ ω ∂(multiWienerMeasure (Fin (2 * N))), IntegrableOn (fun s : ℝ≥0 ↦
      seirEconomicRunningCost p n (s : ℝ) (X₁ s ω) (ℓ₁ n (s : ℝ) (X₁ s ω)) (h₁ n (s : ℝ) (X₁ s ω)))
      (Set.Ioc 0 p.horizon) nnvolume)
    (hInf1_in : ∀ᵐ ω ∂(multiWienerMeasure (Fin (2 * N))), IntegrableOn (fun s : ℝ≥0 ↦
      seirInfectiousRunningCost p n (s : ℝ) (X₁ s ω)) (Set.Ioc 0 p.horizon) nnvolume)
    (hEcon1_out : Integrable (fun ω ↦ ∫ s in Set.Ioc 0 p.horizon, seirEconomicRunningCost p n
      (s : ℝ) (X₁ s ω) (ℓ₁ n (s : ℝ) (X₁ s ω)) (h₁ n (s : ℝ) (X₁ s ω)) ∂nnvolume)
      (multiWienerMeasure (Fin (2 * N))))
    (hInf1_out : Integrable (fun ω ↦ ∫ s in Set.Ioc 0 p.horizon,
      seirInfectiousRunningCost p n (s : ℝ) (X₁ s ω) ∂nnvolume) (multiWienerMeasure (Fin (2 * N))))
    (hEcon2_in : ∀ᵐ ω ∂(multiWienerMeasure (Fin (2 * N))), IntegrableOn (fun s : ℝ≥0 ↦
      seirEconomicRunningCost p n (s : ℝ) (X₂ s ω) (ℓ₂ n (s : ℝ) (X₂ s ω)) (h₂ n (s : ℝ) (X₂ s ω)))
      (Set.Ioc 0 p.horizon) nnvolume)
    (hInf2_in : ∀ᵐ ω ∂(multiWienerMeasure (Fin (2 * N))), IntegrableOn (fun s : ℝ≥0 ↦
      seirInfectiousRunningCost p n (s : ℝ) (X₂ s ω)) (Set.Ioc 0 p.horizon) nnvolume)
    (hEcon2_out : Integrable (fun ω ↦ ∫ s in Set.Ioc 0 p.horizon, seirEconomicRunningCost p n
      (s : ℝ) (X₂ s ω) (ℓ₂ n (s : ℝ) (X₂ s ω)) (h₂ n (s : ℝ) (X₂ s ω)) ∂nnvolume)
      (multiWienerMeasure (Fin (2 * N))))
    (hInf2_out : Integrable (fun ω ↦ ∫ s in Set.Ioc 0 p.horizon,
      seirInfectiousRunningCost p n (s : ℝ) (X₂ s ω) ∂nnvolume) (multiWienerMeasure (Fin (2 * N))))
    (hinf : seirInfectiousCost p X₂ n < seirInfectiousCost p X₁ n) :
    let a₀ := (seirEconomicCost p X₂ ℓ₂ h₂ n - seirEconomicCost p X₁ ℓ₁ h₁ n) /
      (seirInfectiousCost p X₁ n - seirInfectiousCost p X₂ n)
    (∀ a, a₀ < a → seirExpectedCost { p with deathWeight := a } X₂ ℓ₂ h₂ n <
      seirExpectedCost { p with deathWeight := a } X₁ ℓ₁ h₁ n) ∧
    (∀ a, a < a₀ → seirExpectedCost { p with deathWeight := a } X₁ ℓ₁ h₁ n <
      seirExpectedCost { p with deathWeight := a } X₂ ℓ₂ h₂ n) := by
  intro a₀
  have hdiff : 0 < seirInfectiousCost p X₁ n - seirInfectiousCost p X₂ n := sub_pos.mpr hinf
  have ha₀_mul : a₀ * (seirInfectiousCost p X₁ n - seirInfectiousCost p X₂ n) =
      seirEconomicCost p X₂ ℓ₂ h₂ n - seirEconomicCost p X₁ ℓ₁ h₁ n :=
    div_mul_cancel₀ _ hdiff.ne'
  refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩ <;>
    rw [seirExpectedCost_eq_economic_add_deathWeight hEcon1_in hInf1_in hEcon1_out hInf1_out a,
      seirExpectedCost_eq_economic_add_deathWeight hEcon2_in hInf2_in hEcon2_out hInf2_out a] <;>
    nlinarith

section NyNjPaStepWitness

/-- Two-phase constant-on-`[0, 90]` / `(90, 180]` state trajectory for the NY-NJ-PA step witness. -/
def nyNjPaStepTraj (s₁ e₁ i₁ s₂ e₂ i₂ : ℝ) (s : ℝ≥0)
    (_ω : MultiWienerSpace (Fin (2 * 3))) : Fin (3 * 3) → ℝ :=
  if (s : ℝ) ≤ 90 then packState (fun _ ↦ s₁) (fun _ ↦ e₁) (fun _ ↦ i₁)
  else packState (fun _ ↦ s₂) (fun _ ↦ e₂) (fun _ ↦ i₂)

theorem nyNjPaStepTraj_def (s₁ e₁ i₁ s₂ e₂ i₂ : ℝ) :
    nyNjPaStepTraj s₁ e₁ i₁ s₂ e₂ i₂ = fun (s : ℝ≥0) (_ω : MultiWienerSpace (Fin (2 * 3))) ↦
      if (s : ℝ) ≤ 90 then packState (fun _ ↦ s₁) (fun _ ↦ e₁) (fun _ ↦ i₁)
      else packState (fun _ ↦ s₂) (fun _ ↦ e₂) (fun _ ↦ i₂) := rfl

@[simp, grind =] theorem nyNjPaStepTraj_apply (s₁ e₁ i₁ s₂ e₂ i₂ : ℝ) (s : ℝ≥0)
    (ω : MultiWienerSpace (Fin (2 * 3))) : nyNjPaStepTraj s₁ e₁ i₁ s₂ e₂ i₂ s ω =
    if (s : ℝ) ≤ 90 then packState (fun _ ↦ s₁) (fun _ ↦ e₁) (fun _ ↦ i₁)
    else packState (fun _ ↦ s₂) (fun _ ↦ e₂) (fun _ ↦ i₂) := rfl

/-- Two-phase lockdown control (`ℓ₁` on `[0, 90]`, `ℓ₂` on `(90, 180]`) for the NY-NJ-PA
step witness. -/
def nyNjPaStepLockdown (ℓ₁ ℓ₂ : ℝ) (_n : Fin 3) (t : ℝ) (_x : Fin (3 * 3) → ℝ) : ℝ :=
  if t ≤ 90 then ℓ₁ else ℓ₂

theorem nyNjPaStepLockdown_def (ℓ₁ ℓ₂ : ℝ) : nyNjPaStepLockdown ℓ₁ ℓ₂ =
    fun (_n : Fin 3) (t : ℝ) (_x : Fin (3 * 3) → ℝ) ↦ if t ≤ 90 then ℓ₁ else ℓ₂ := rfl

@[simp, grind =] theorem nyNjPaStepLockdown_apply (ℓ₁ ℓ₂ : ℝ) (n : Fin 3) (t : ℝ)
    (x : Fin (3 * 3) → ℝ) : nyNjPaStepLockdown ℓ₁ ℓ₂ n t x = if t ≤ 90 then ℓ₁ else ℓ₂ := rfl

/-- Positivity of compartments along the mild and strict NY-NJ-PA step trajectories. -/
theorem nyNjPa_stepTraj_pos (s : ℝ≥0) (ω : MultiWienerSpace (Fin (2 * 3))) (n : Fin 3) :
    let X₁ := nyNjPaStepTraj 0.98 0.005 0.005 0.90 0.02 0.025
    let X₂ := nyNjPaStepTraj 0.98 0.004 0.004 0.97 0.002 0.002
    (0 < X₁ s ω (sStateIdx n) ∧ 0 < X₁ s ω (eStateIdx n) ∧ 0 < X₁ s ω (iStateIdx n) ∧
      X₁ s ω (sStateIdx n) + X₁ s ω (eStateIdx n) + X₁ s ω (iStateIdx n) < 1) ∧
    (0 < X₂ s ω (sStateIdx n) ∧ 0 < X₂ s ω (eStateIdx n) ∧ 0 < X₂ s ω (iStateIdx n) ∧
      X₂ s ω (sStateIdx n) + X₂ s ω (eStateIdx n) + X₂ s ω (iStateIdx n) < 1) := by
  by_cases hs : (s : ℝ) ≤ 90 <;>
    simp only [nyNjPaStepTraj_apply, hs, ↓reduceIte,
      packState_sStateIdx, packState_eStateIdx, packState_iStateIdx] <;> norm_num

private lemma integrableOn_two_step_Ioc (c₁ c₂ : ℝ) :
    IntegrableOn (fun s : ℝ≥0 ↦ if (s : ℝ) ≤ 90 then c₁ else c₂) (Set.Ioc 0 180) nnvolume := by
  have hm : Measurable (fun s : ℝ≥0 ↦ if (s : ℝ) ≤ 90 then c₁ else c₂) :=
    Measurable.ite (measurableSet_le NNReal.continuous_coe.measurable measurable_const)
      measurable_const measurable_const
  refine (integrableOn_const (by simp [nnvolume_Ioc] : nnvolume (Set.Ioc 0 180) ≠ ⊤)
    (C := max |c₁| |c₂|)).mono' hm.aestronglyMeasurable ?_
  filter_upwards with s; by_cases hs : (s : ℝ) ≤ 90 <;> simp [hs, Real.norm_eq_abs]

private lemma setIntegral_two_step_Ioc (c₁ c₂ : ℝ) :
    (∫ s in Set.Ioc (0 : ℝ≥0) 180, (if (s : ℝ) ≤ 90 then c₁ else c₂) ∂nnvolume) =
      90 * c₁ + 90 * c₂ := by
  have hle1 : (0 : ℝ≥0) ≤ 90 := by norm_num
  have hle2 : (90 : ℝ≥0) ≤ 180 := by norm_num
  have hint1 := (integrableOn_two_step_Ioc c₁ c₂).mono_set (Set.Ioc_subset_Ioc_right hle2)
  have hint2 := (integrableOn_two_step_Ioc c₁ c₂).mono_set (Set.Ioc_subset_Ioc_left hle1)
  rw [(Set.Ioc_union_Ioc_eq_Ioc hle1 hle2).symm,
    setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hint1 hint2]
  have h1 : (∫ s in Set.Ioc (0 : ℝ≥0) 90, (if (s : ℝ) ≤ 90 then c₁ else c₂) ∂nnvolume) =
      ∫ _ in Set.Ioc (0 : ℝ≥0) 90, c₁ ∂nnvolume := setIntegral_congr_fun measurableSet_Ioc
    fun s hs ↦ by have hs' : (s : ℝ) ≤ 90 := (by exact_mod_cast hs.2); simp [hs']
  have h2 : (∫ s in Set.Ioc (90 : ℝ≥0) 180, (if (s : ℝ) ≤ 90 then c₁ else c₂) ∂nnvolume) =
      ∫ _ in Set.Ioc (90 : ℝ≥0) 180, c₂ ∂nnvolume := setIntegral_congr_fun measurableSet_Ioc
    fun s hs ↦ by have hs' : ¬ (s : ℝ) ≤ 90 := not_le.mpr (by exact_mod_cast hs.1); simp [hs']
  rw [h1, h2, setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, Measure.real,
    Measure.real, nnvolume_Ioc, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal, ENNReal.coe_toReal,
    NNReal.coe_sub hle2]; norm_num

private lemma nyNjPa_step_cost_formula (s₁ e₁ i₁ ℓ₁ s₂ e₂ i₂ ℓ₂ a θ : ℝ) :
    let X := nyNjPaStepTraj s₁ e₁ i₁ s₂ e₂ i₂
    let ℓ := nyNjPaStepLockdown ℓ₁ ℓ₂
    let h : Fin 3 → ℝ → (Fin 9 → ℝ) → ℝ := fun _ _ _ ↦ 0
    let ec1 := 19.54 * ((s₁ + e₁ + i₁) * ℓ₁ * 172.6)
    let ec2 := 19.54 * ((s₂ + e₂ + i₂) * ℓ₂ * 172.6)
    let ic1 := 19.54 * (0.0005 * i₁ * 1.95e6 + 228.7e-5 * i₁ * (73300 / 13))
    let ic2 := 19.54 * (0.0005 * i₂ * 1.95e6 + 228.7e-5 * i₂ * (73300 / 13))
    seirEconomicCost (nyNjPaParams 0 θ 180) X ℓ h 0 = 90 * ec1 + 90 * ec2 ∧
    seirInfectiousCost (nyNjPaParams 0 θ 180) X 0 = 90 * ic1 + 90 * ic2 ∧
    seirExpectedCost (nyNjPaParams a θ 180) X ℓ h 0 =
      (90 * ec1 + 90 * ec2) + a * (90 * ic1 + 90 * ic2) := by
  intro X ℓ h ec1 ec2 ic1 ic2
  have he_eq : ∀ (s : ℝ≥0) ω, seirEconomicRunningCost (nyNjPaParams 0 θ 180) 0 (s : ℝ) (X s ω)
      (ℓ 0 (s : ℝ) (X s ω)) (h 0 (s : ℝ) (X s ω)) = if (s : ℝ) ≤ 90 then ec1 else ec2 := by
    intro s ω; by_cases hs : (s : ℝ) ≤ 90 <;>
      simp [X, ℓ, h, ec1, ec2, nyNjPaPopulations_apply, hs]
  have hi_eq : ∀ (s : ℝ≥0) ω, seirInfectiousRunningCost (nyNjPaParams 0 θ 180) 0 (s : ℝ) (X s ω) =
      if (s : ℝ) ≤ 90 then ic1 else ic2 := by
    intro s ω; by_cases hs : (s : ℝ) ≤ 90 <;> simp [X, ic1, ic2, nyNjPaPopulations_apply, hs]
  have he_val : seirEconomicCost (nyNjPaParams 0 θ 180) X ℓ h 0 = 90 * ec1 + 90 * ec2 := by
    rw [seirEconomicCost_apply, nyNjPaParams_horizon]
    simp_rw [he_eq, setIntegral_two_step_Ioc, integral_const, smul_eq_mul, Measure.real_def,
      measure_univ, ENNReal.toReal_one, one_mul]
  have hi_val : seirInfectiousCost (nyNjPaParams 0 θ 180) X 0 = 90 * ic1 + 90 * ic2 := by
    rw [seirInfectiousCost_apply, nyNjPaParams_horizon]
    simp_rw [hi_eq, setIntegral_two_step_Ioc, integral_const, smul_eq_mul, Measure.real_def,
      measure_univ, ENNReal.toReal_one, one_mul]
  have he_in : ∀ᵐ ω ∂(multiWienerMeasure (Fin (2 * 3))), IntegrableOn (fun s : ℝ≥0 ↦
      seirEconomicRunningCost (nyNjPaParams 0 θ 180) 0 (s : ℝ) (X s ω)
        (ℓ 0 (s : ℝ) (X s ω)) (h 0 (s : ℝ) (X s ω)))
      (Set.Ioc 0 (nyNjPaParams 0 θ 180).horizon) nnvolume := .of_forall fun ω ↦ by
    simp_rw [he_eq _ ω, nyNjPaParams_horizon]; exact integrableOn_two_step_Ioc _ _
  have hi_in : ∀ᵐ ω ∂(multiWienerMeasure (Fin (2 * 3))), IntegrableOn (fun s : ℝ≥0 ↦
      seirInfectiousRunningCost (nyNjPaParams 0 θ 180) 0 (s : ℝ) (X s ω))
      (Set.Ioc 0 (nyNjPaParams 0 θ 180).horizon) nnvolume := .of_forall fun ω ↦ by
    simp_rw [hi_eq _ ω, nyNjPaParams_horizon]; exact integrableOn_two_step_Ioc _ _
  have he_out : Integrable (fun ω ↦ ∫ s in Set.Ioc 0 (nyNjPaParams 0 θ 180).horizon,
      seirEconomicRunningCost (nyNjPaParams 0 θ 180) 0 (s : ℝ) (X s ω)
        (ℓ 0 (s : ℝ) (X s ω)) (h 0 (s : ℝ) (X s ω)) ∂nnvolume)
      (multiWienerMeasure (Fin (2 * 3))) := by
    simp_rw [nyNjPaParams_horizon, he_eq, setIntegral_two_step_Ioc]; exact integrable_const _
  have hi_out : Integrable (fun ω ↦ ∫ s in Set.Ioc 0 (nyNjPaParams 0 θ 180).horizon,
      seirInfectiousRunningCost (nyNjPaParams 0 θ 180) 0 (s : ℝ) (X s ω) ∂nnvolume)
      (multiWienerMeasure (Fin (2 * 3))) := by
    simp_rw [nyNjPaParams_horizon, hi_eq, setIntegral_two_step_Ioc]; exact integrable_const _
  have hp : { nyNjPaParams 0 θ 180 with deathWeight := a } = nyNjPaParams a θ 180 := rfl
  refine ⟨he_val, hi_val, ?_⟩
  rw [← hp, seirExpectedCost_eq_economic_add_deathWeight he_in hi_in he_out hi_out a,
    he_val, hi_val]

/-- Critical `deathWeight` threshold for the NY-NJ-PA step witness lies strictly in
`(6.25, 100)`. -/
theorem nyNjPa_step_threshold_bounds (θ : ℝ) :
    let X₁ := nyNjPaStepTraj 0.98 0.005 0.005 0.90 0.02 0.025
    let ℓ₁ := nyNjPaStepLockdown 0.05 0.05
    let X₂ := nyNjPaStepTraj 0.98 0.004 0.004 0.97 0.002 0.002
    let ℓ₂ := nyNjPaStepLockdown 0.9 0.6
    let h : Fin 3 → ℝ → (Fin 9 → ℝ) → ℝ := fun _ _ _ ↦ 0
    let a₀ := (seirEconomicCost (nyNjPaParams 0 θ 180) X₂ ℓ₂ h 0 -
        seirEconomicCost (nyNjPaParams 0 θ 180) X₁ ℓ₁ h 0) /
      (seirInfectiousCost (nyNjPaParams 0 θ 180) X₁ 0 -
        seirInfectiousCost (nyNjPaParams 0 θ 180) X₂ 0)
    a₀ = 2574480025 / 256852742 ∧ (6.25 : ℝ) < a₀ ∧ a₀ < 100 := by
  obtain ⟨he1, hi1, _⟩ := nyNjPa_step_cost_formula 0.98 0.005 0.005 0.05 0.90 0.02 0.025 0.05 0 θ
  obtain ⟨he2, hi2, _⟩ := nyNjPa_step_cost_formula 0.98 0.004 0.004 0.9 0.97 0.002 0.002 0.6 0 θ
  dsimp only; rw [he1, he2, hi1, hi2]; exact ⟨by norm_num, by norm_num, by norm_num⟩

/-- At `a = 6.25`, the mild-lockdown NY-NJ-PA step policy has strictly lower expected cost than
the strict-lockdown policy. -/
theorem nyNjPa_step_cost_lt_at_6p25 (θ : ℝ) :
    let h : Fin 3 → ℝ → (Fin 9 → ℝ) → ℝ := fun _ _ _ ↦ 0
    seirExpectedCost (nyNjPaParams 6.25 θ 180)
        (nyNjPaStepTraj 0.98 0.005 0.005 0.90 0.02 0.025) (nyNjPaStepLockdown 0.05 0.05) h 0 <
      seirExpectedCost (nyNjPaParams 6.25 θ 180)
        (nyNjPaStepTraj 0.98 0.004 0.004 0.97 0.002 0.002) (nyNjPaStepLockdown 0.9 0.6) h 0 := by
  obtain ⟨_, _, hc1⟩ := nyNjPa_step_cost_formula 0.98 0.005 0.005 0.05 0.90 0.02 0.025 0.05 6.25 θ
  obtain ⟨_, _, hc2⟩ := nyNjPa_step_cost_formula 0.98 0.004 0.004 0.9 0.97 0.002 0.002 0.6 6.25 θ
  dsimp only; rw [hc1, hc2]; norm_num

/-- At `a = 100`, the strict-lockdown NY-NJ-PA step policy has strictly lower expected cost than
the mild-lockdown policy. -/
theorem nyNjPa_step_cost_lt_at_100 (θ : ℝ) :
    let h : Fin 3 → ℝ → (Fin 9 → ℝ) → ℝ := fun _ _ _ ↦ 0
    seirExpectedCost (nyNjPaParams 100 θ 180)
        (nyNjPaStepTraj 0.98 0.004 0.004 0.97 0.002 0.002) (nyNjPaStepLockdown 0.9 0.6) h 0 <
      seirExpectedCost (nyNjPaParams 100 θ 180)
        (nyNjPaStepTraj 0.98 0.005 0.005 0.90 0.02 0.025) (nyNjPaStepLockdown 0.05 0.05) h 0 := by
  obtain ⟨_, _, hc1⟩ := nyNjPa_step_cost_formula 0.98 0.005 0.005 0.05 0.90 0.02 0.025 0.05 100 θ
  obtain ⟨_, _, hc2⟩ := nyNjPa_step_cost_formula 0.98 0.004 0.004 0.9 0.97 0.002 0.002 0.6 100 θ
  dsimp only; rw [hc1, hc2]; norm_num

end NyNjPaStepWitness

/-! ### 3. Compliance `θ`, `θ = 0` Collapse, and Target-Attenuation Comparative Statics -/

/-- When compliance `p.theta = 0`, `seirDrift p x ℓ h` is independent of the lockdown policy `ℓ`. -/
theorem seirDrift_theta_zero {N : ℕ} {p : SeirParams N} (hθ : p.theta = 0)
    (x : Fin (3 * N) → ℝ) (ℓ ℓ' h : Fin N → ℝ) : seirDrift p x ℓ h = seirDrift p x ℓ' h := by
  ext j; rcases finThreeMul_cases j with ⟨n, rfl⟩ | ⟨n, rfl⟩ | ⟨n, rfl⟩
  · simp only [seirDrift_sStateIdx, hθ, effectiveLockdownRate_theta_zero]
  · simp only [seirDrift_eStateIdx, hθ, effectiveLockdownRate_theta_zero]
  · simp only [seirDrift_iStateIdx]

/-- When `p.theta = 0`, any solution of the vector SEIR SDE under lockdown policy `ℓ` also solves
the same SDE under every alternative lockdown policy `ℓ'`. -/
theorem isSeirVectorProcess_theta_zero {N : ℕ} {p : SeirParams N} (hθ : p.theta = 0)
    {ℓ ℓ' h : Fin N → ℝ → (Fin (3 * N) → ℝ) → ℝ}
    {X : ℝ≥0 → MultiWienerSpace (Fin (2 * N)) → Fin (3 * N) → ℝ}
    (hX : IsSeirVectorProcess p ℓ h X) : IsSeirVectorProcess p ℓ' h X := by
  rw [isSeirVectorProcess_iff] at hX ⊢; intro j
  have hdrift : (fun t ω ↦ seirDrift p (X t ω)
        (fun k ↦ ℓ k (t : ℝ) (X t ω)) (fun k ↦ h k (t : ℝ) (X t ω)) j) =
      (fun t ω ↦ seirDrift p (X t ω)
        (fun k ↦ ℓ' k (t : ℝ) (X t ω)) (fun k ↦ h k (t : ℝ) (X t ω)) j) := by
    ext t ω; exact congr_fun (seirDrift_theta_zero hθ (X t ω) _ _ _) j
  rw [← hdrift]; exact hX j

section ThetaZeroExpected

variable {N : ℕ} {p : SeirParams N}
  {X : ℝ≥0 → MultiWienerSpace (Fin (2 * N)) → Fin (3 * N) → ℝ}
  {ℓ₀ ℓ' h : Fin N → ℝ → (Fin (3 * N) → ℝ) → ℝ} {n : Fin N}
  (hℓ₀ : ∀ t : ℝ≥0, ∀ ω, ℓ₀ n (t : ℝ) (X t ω) = 0)
  (h0_in : ∀ᵐ ω ∂(multiWienerMeasure (Fin (2 * N))), IntegrableOn (fun s : ℝ≥0 ↦
    seirRunningCost p n (s : ℝ) (X s ω) (ℓ₀ n (s : ℝ) (X s ω)) (h n (s : ℝ) (X s ω)))
    (Set.Ioc 0 p.horizon) nnvolume)
  (h1_in : ∀ᵐ ω ∂(multiWienerMeasure (Fin (2 * N))), IntegrableOn (fun s : ℝ≥0 ↦
    seirRunningCost p n (s : ℝ) (X s ω) (ℓ' n (s : ℝ) (X s ω)) (h n (s : ℝ) (X s ω)))
    (Set.Ioc 0 p.horizon) nnvolume)
  (h0_out : Integrable (fun ω ↦ ∫ s in Set.Ioc 0 p.horizon, seirRunningCost p n (s : ℝ) (X s ω)
    (ℓ₀ n (s : ℝ) (X s ω)) (h n (s : ℝ) (X s ω)) ∂nnvolume) (multiWienerMeasure (Fin (2 * N))))
  (h1_out : Integrable (fun ω ↦ ∫ s in Set.Ioc 0 p.horizon, seirRunningCost p n (s : ℝ) (X s ω)
    (ℓ' n (s : ℝ) (X s ω)) (h n (s : ℝ) (X s ω)) ∂nnvolume) (multiWienerMeasure (Fin (2 * N))))

include hℓ₀ h0_in h1_in h0_out h1_out

/-- Along any nonnegative trajectory `X` with `0 ≤ p.wage` and `0 < p.pop n`, zero lockdown in
region `n` achieves expected cost no greater than any nonnegative lockdown policy `ℓ'`. -/
theorem seirExpectedCost_zero_lockdown_le (hℓ' : ∀ t : ℝ≥0, ∀ ω, 0 ≤ ℓ' n (t : ℝ) (X t ω))
    (hX_nonneg : ∀ᵐ ω ∂(multiWienerMeasure (Fin (2 * N))), ∀ s ∈ Set.Ioc 0 p.horizon,
      0 ≤ X s ω (sStateIdx n) ∧ 0 ≤ X s ω (eStateIdx n) ∧ 0 ≤ X s ω (iStateIdx n))
    (hw : 0 ≤ p.wage) (hpop : 0 < p.pop n) :
    seirExpectedCost p X ℓ₀ h n ≤ seirExpectedCost p X ℓ' h n := by
  rw [seirExpectedCost_apply, seirExpectedCost_apply]; refine integral_mono_ae h0_out h1_out ?_
  filter_upwards [hX_nonneg, h0_in, h1_in] with ω hω hi0 hi1
  refine setIntegral_mono_on hi0 hi1 measurableSet_Ioc fun s hs ↦ ?_
  obtain ⟨hsS, hsE, hsI⟩ := hω s hs
  have hℓ0 := hℓ₀ s ω; have hℓp := hℓ' s ω; have hpn := hpop.le
  simp only [seirRunningCost_apply, hℓ0, mul_zero, zero_mul, zero_add]
  have hecon : 0 ≤ Real.exp (-p.discount * (s : ℝ)) * p.pop n *
      ((X s ω (sStateIdx n) + X s ω (eStateIdx n) + X s ω (iStateIdx n)) *
        ℓ' n (s : ℝ) (X s ω) * p.wage) := by positivity
  linarith [mul_add (Real.exp (-p.discount * (s : ℝ)) * p.pop n)
    ((X s ω (sStateIdx n) + X s ω (eStateIdx n) + X s ω (iStateIdx n)) *
      ℓ' n (s : ℝ) (X s ω) * p.wage)
    (p.deathWeight * (p.deathRate * X s ω (iStateIdx n) * p.deathCost +
      p.hospRate * X s ω (iStateIdx n) * p.hospCost))]

/-- **`θ = 0` natural-spread collapse**: when `p.theta = 0`, any vector SEIR solution `X` under
nonnegative lockdown `ℓ'` also solves the zero-lockdown SDE (`ℓ₀`), and zero lockdown achieves
no higher expected cost than `ℓ'`. -/
theorem seirExpectedCost_theta_zero_le_zero_lockdown (hθ : p.theta = 0)
    (hX : IsSeirVectorProcess p ℓ' h X) (hℓ' : ∀ t : ℝ≥0, ∀ ω, 0 ≤ ℓ' n (t : ℝ) (X t ω))
    (hX_nonneg : ∀ᵐ ω ∂(multiWienerMeasure (Fin (2 * N))), ∀ s ∈ Set.Ioc 0 p.horizon,
      0 ≤ X s ω (sStateIdx n) ∧ 0 ≤ X s ω (eStateIdx n) ∧ 0 ≤ X s ω (iStateIdx n))
    (hw : 0 ≤ p.wage) (hpop : 0 < p.pop n) :
    IsSeirVectorProcess p ℓ₀ h X ∧ seirExpectedCost p X ℓ₀ h n ≤ seirExpectedCost p X ℓ' h n :=
  ⟨isSeirVectorProcess_theta_zero hθ hX,
    seirExpectedCost_zero_lockdown_le hℓ₀ h0_in h1_in h0_out h1_out hℓ' hX_nonneg hw hpop⟩

/-- Strict cost gap under `θ = 0` when `0 < p.horizon`, `0 < p.wage`, `0 < p.pop n`, active
population `S^n + E^n + I^n > 0`, and lockdown `ℓ' n > 0` on `(0, T]` almost surely. -/
theorem seirExpectedCost_theta_zero_lt_zero_lockdown (hθ : p.theta = 0)
    (hX : IsSeirVectorProcess p ℓ' h X) (hT : 0 < p.horizon)
    (hℓ'_pos : ∀ᵐ ω ∂(multiWienerMeasure (Fin (2 * N))),
      ∀ s ∈ Set.Ioc 0 p.horizon, 0 < ℓ' n (s : ℝ) (X s ω))
    (hX_pos : ∀ᵐ ω ∂(multiWienerMeasure (Fin (2 * N))), ∀ s ∈ Set.Ioc 0 p.horizon,
      0 < X s ω (sStateIdx n) + X s ω (eStateIdx n) + X s ω (iStateIdx n))
    (hw : 0 < p.wage) (hpop : 0 < p.pop n) :
    IsSeirVectorProcess p ℓ₀ h X ∧ seirExpectedCost p X ℓ₀ h n < seirExpectedCost p X ℓ' h n := by
  refine ⟨isSeirVectorProcess_theta_zero hθ hX, ?_⟩
  rw [seirExpectedCost_apply, seirExpectedCost_apply, ← sub_pos, ← integral_sub h1_out h0_out]
  refine integral_pos_of_ae_pos (h1_out.sub h0_out) ?_
  filter_upwards [hℓ'_pos, hX_pos, h0_in, h1_in] with ω hℓω hXω hi0 hi1
  rw [← integral_sub hi1 hi0]
  refine setIntegral_Ioc_pos_of_pos hT (hi1.sub hi0) fun s hs ↦ ?_
  have hℓs := hℓω s hs; have hXs := hXω s hs; have h0s := hℓ₀ s ω
  have hsub :
      seirRunningCost p n (s : ℝ) (X s ω) (ℓ' n (s : ℝ) (X s ω)) (h n (s : ℝ) (X s ω)) -
        seirRunningCost p n (s : ℝ) (X s ω) (ℓ₀ n (s : ℝ) (X s ω)) (h n (s : ℝ) (X s ω)) =
      Real.exp (-p.discount * (s : ℝ)) * p.pop n *
        ((X s ω (sStateIdx n) + X s ω (eStateIdx n) + X s ω (iStateIdx n)) *
          ℓ' n (s : ℝ) (X s ω) * p.wage) := by simp only [seirRunningCost_apply, h0s]; ring
  rw [hsub]; positivity

end ThetaZeroExpected

/-- Strict antitonicity of `effectiveLockdownRate` in `θ ∈ [0, 1]` whenever `0 < βnk`,
`ℓn, ℓk ∈ [0, 1]`, and at least one region applies positive lockdown (`0 < ℓn ∨ 0 < ℓk`). -/
theorem effectiveLockdownRate_strictAntiOn_theta {βnk ℓn ℓk θ₁ θ₂ : ℝ} (hβ : 0 < βnk)
    (hℓn : ℓn ∈ Set.Icc 0 1) (hℓk : ℓk ∈ Set.Icc 0 1) (hpos : 0 < ℓn ∨ 0 < ℓk)
    (hθ₁ : θ₁ ∈ Set.Icc 0 1) (hθ₂ : θ₂ ∈ Set.Icc 0 1) (hθ : θ₁ < θ₂) :
    effectiveLockdownRate βnk θ₂ ℓn ℓk < effectiveLockdownRate βnk θ₁ ℓn ℓk := by
  refine lt_of_le_of_ne (effectiveLockdownRate_antitoneOn_theta hβ.le hℓn hℓk hθ₁ hθ₂ hθ.le) ?_
  rw [effectiveLockdownRate_apply, effectiveLockdownRate_apply]
  have hn2 : 0 ≤ 1 - θ₂ * ℓn :=
    sub_nonneg.mpr ((mul_le_mul_of_nonneg_right hθ₂.2 hℓn.1).trans (by simpa using hℓn.2))
  have hk2 : 0 ≤ 1 - θ₂ * ℓk :=
    sub_nonneg.mpr ((mul_le_mul_of_nonneg_right hθ₂.2 hℓk.1).trans (by simpa using hℓk.2))
  intro heq
  rcases hpos with hn | hk
  · have hstrict_n : 1 - θ₂ * ℓn < 1 - θ₁ * ℓn := by nlinarith
    have hk21 : 1 - θ₂ * ℓk ≤ 1 - θ₁ * ℓk := by nlinarith [hℓk.1]
    have hpos_k1 : 0 < 1 - θ₁ * ℓk := by nlinarith [hθ₁.2, hθ, hℓk.1, hℓk.2]
    exact ((mul_le_mul_of_nonneg_left hk21 (mul_nonneg hβ.le hn2)).trans_lt
      (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hstrict_n hβ) hpos_k1)).ne heq
  · have hstrict_k : 1 - θ₂ * ℓk < 1 - θ₁ * ℓk := by nlinarith
    have hn21 : 1 - θ₂ * ℓn ≤ 1 - θ₁ * ℓn := by nlinarith [hℓn.1]
    have hpos_n1 : 0 < 1 - θ₁ * ℓn := by nlinarith [hθ₁.2, hθ, hℓn.1, hℓn.2]
    exact ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn21 hβ.le) hk2).trans_lt
      (mul_lt_mul_of_pos_left hstrict_k (mul_pos hβ hpos_n1))).ne heq

/-- Target-attenuation comparison: if `0 < θ₁ < θ₂` achieve the same residual transmission
factor `ρ < 1` via `1 - θ_i * ℓ_i = ρ`, then `ℓ₂ < ℓ₁` with identical attenuated rate. -/
theorem target_attenuation_lockdown_lt {βnk θ₁ θ₂ ℓ₁ ℓ₂ ρ : ℝ}
    (hθ₁ : 0 < θ₁) (hθ₁₂ : θ₁ < θ₂) (hρ : ρ < 1)
    (h1 : 1 - θ₁ * ℓ₁ = ρ) (h2 : 1 - θ₂ * ℓ₂ = ρ) :
    ℓ₂ < ℓ₁ ∧ effectiveLockdownRate βnk θ₁ ℓ₁ ℓ₁ = effectiveLockdownRate βnk θ₂ ℓ₂ ℓ₂ := by
  have hθ₂ : 0 < θ₂ := hθ₁.trans hθ₁₂
  have heq1 : θ₁ * ℓ₁ = 1 - ρ := by linarith
  have heq2 : θ₂ * ℓ₂ = 1 - ρ := by linarith
  have hℓ₁_pos : 0 < ℓ₁ := by nlinarith
  exact ⟨lt_of_mul_lt_mul_left (by nlinarith) hθ₂.le,
    by simp only [effectiveLockdownRate_apply, h1, h2]⟩

/-- Constructive target-attenuation witness: for `0 < θ₁ < θ₂` and `ρ ∈ [1 - θ₁, 1)`,
`ℓ₂ = (1 - ρ) / θ₂ < (1 - ρ) / θ₁ = ℓ₁` achieves identical residual transmission `ρ`. -/
theorem target_attenuation_exists_strictly_lower_lockdown {βnk θ₁ θ₂ ρ : ℝ}
    (hθ₁ : 0 < θ₁) (hθ₁₂ : θ₁ < θ₂) (hρ : ρ ∈ Set.Ico (1 - θ₁) 1) :
    let ℓ₁ := (1 - ρ) / θ₁; let ℓ₂ := (1 - ρ) / θ₂
    ℓ₁ ∈ Set.Ioc 0 1 ∧ ℓ₂ ∈ Set.Ioo 0 1 ∧ ℓ₂ < ℓ₁ ∧
      1 - θ₁ * ℓ₁ = ρ ∧ 1 - θ₂ * ℓ₂ = ρ ∧
      effectiveLockdownRate βnk θ₁ ℓ₁ ℓ₁ = effectiveLockdownRate βnk θ₂ ℓ₂ ℓ₂ := by
  intro ℓ₁ ℓ₂
  have hθ₂ : 0 < θ₂ := hθ₁.trans hθ₁₂; have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ.2
  have hℓ₁_le : ℓ₁ ≤ 1 := (div_le_one hθ₁).mpr (by linarith [hρ.1])
  have hlt : ℓ₂ < ℓ₁ := div_lt_div_of_pos_left h1ρ hθ₁ hθ₁₂
  have h1 : 1 - θ₁ * ℓ₁ = ρ := by dsimp only [ℓ₁]; rw [mul_div_cancel₀ _ hθ₁.ne']; ring
  have h2 : 1 - θ₂ * ℓ₂ = ρ := by dsimp only [ℓ₂]; rw [mul_div_cancel₀ _ hθ₂.ne']; ring
  exact ⟨⟨div_pos h1ρ hθ₁, hℓ₁_le⟩, ⟨div_pos h1ρ hθ₂, hlt.trans_le hℓ₁_le⟩, hlt, h1, h2,
    by simp only [effectiveLockdownRate_apply, h1, h2]⟩

/-- Concrete NY-NJ-PA target-attenuation comparison for `θ₁ = 0.9` vs `θ₂ = 0.99` at `ρ = 0.28`:
`ℓ₂ = 8 / 11 < 0.8 = ℓ₁` achieves identical transmission control with strictly lower cost. -/
theorem nyNjPa_theta_comparison_witness (a : ℝ) (T : ℝ≥0) (hT : 0 < T) (n k : Fin 3)
    {X : ℝ≥0 → MultiWienerSpace (Fin (2 * 3)) → Fin (3 * 3) → ℝ}
    {h : Fin 3 → ℝ → (Fin (3 * 3) → ℝ) → ℝ}
    (hX_pos : ∀ᵐ ω ∂(multiWienerMeasure (Fin (2 * 3))), ∀ s ∈ Set.Ioc 0 T,
      0 < X s ω (sStateIdx n) + X s ω (eStateIdx n) + X s ω (iStateIdx n))
    (h1_in : ∀ᵐ ω ∂(multiWienerMeasure (Fin (2 * 3))), IntegrableOn (fun s : ℝ≥0 ↦
      seirRunningCost (nyNjPaParams a 0.9 T) n (s : ℝ) (X s ω) 0.8 (h n (s : ℝ) (X s ω)))
      (Set.Ioc 0 T) nnvolume)
    (h2_in : ∀ᵐ ω ∂(multiWienerMeasure (Fin (2 * 3))), IntegrableOn (fun s : ℝ≥0 ↦
      seirRunningCost (nyNjPaParams a 0.99 T) n (s : ℝ) (X s ω) (8 / 11) (h n (s : ℝ) (X s ω)))
      (Set.Ioc 0 T) nnvolume)
    (h1_out : Integrable (fun ω ↦ ∫ s in Set.Ioc 0 T, seirRunningCost (nyNjPaParams a 0.9 T) n
      (s : ℝ) (X s ω) 0.8 (h n (s : ℝ) (X s ω)) ∂nnvolume) (multiWienerMeasure (Fin (2 * 3))))
    (h2_out : Integrable (fun ω ↦ ∫ s in Set.Ioc 0 T, seirRunningCost (nyNjPaParams a 0.99 T) n
      (s : ℝ) (X s ω) (8 / 11) (h n (s : ℝ) (X s ω)) ∂nnvolume)
      (multiWienerMeasure (Fin (2 * 3)))) :
    (8 / 11 : ℝ) < 0.8 ∧
    effectiveLockdownRate ((nyNjPaParams a 0.9 T).beta n k) 0.9 0.8 0.8 =
      effectiveLockdownRate ((nyNjPaParams a 0.99 T).beta n k) 0.99 (8 / 11) (8 / 11) ∧
    seirExpectedCost (nyNjPaParams a 0.99 T) X (fun _ _ _ ↦ 8 / 11) h n <
      seirExpectedCost (nyNjPaParams a 0.9 T) X (fun _ _ _ ↦ 0.8) h n := by
  have hcomp := target_attenuation_lockdown_lt (βnk := (nyNjPaParams a 0.9 T).beta n k)
    (θ₁ := 0.9) (θ₂ := 0.99) (ℓ₁ := 0.8) (ℓ₂ := 8 / 11) (ρ := 0.28)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hcomp.1, hcomp.2, ?_⟩
  rw [seirExpectedCost_apply, seirExpectedCost_apply, nyNjPaParams_horizon, nyNjPaParams_horizon,
    ← sub_pos, ← integral_sub h1_out h2_out]
  refine integral_pos_of_ae_pos (h1_out.sub h2_out) ?_
  filter_upwards [hX_pos, h1_in, h2_in] with ω hXω hi1 hi2
  rw [← integral_sub hi1 hi2]
  refine setIntegral_Ioc_pos_of_pos hT (hi1.sub hi2) fun s hs ↦ ?_
  have hXs := hXω s hs
  have hsub :
      seirRunningCost (nyNjPaParams a 0.9 T) n (s : ℝ) (X s ω) 0.8 (h n (s : ℝ) (X s ω)) -
        seirRunningCost (nyNjPaParams a 0.99 T) n (s : ℝ) (X s ω) (8 / 11)
          (h n (s : ℝ) (X s ω)) =
      Real.exp (-(0 : ℝ) * (s : ℝ)) * nyNjPaPopulations n *
        ((X s ω (sStateIdx n) + X s ω (eStateIdx n) + X s ω (iStateIdx n)) *
          (0.8 - 8 / 11) * 172.6) := by
    simp only [seirRunningCost_apply, nyNjPaParams_discount, nyNjPaParams_pop, nyNjPaParams_wage,
      nyNjPaParams_deathWeight, nyNjPaParams_deathRate, nyNjPaParams_deathCost,
      nyNjPaParams_hospRate, nyNjPaParams_hospCost, nyNjPaParams_healthCost]; ring
  rw [hsub]
  have hpop := nyNjPaPopulations_pos n; have hgap : (0 : ℝ) < 0.8 - 8 / 11 := by norm_num
  positivity

/-! ### 4. Discrete Two-Region Two-Step SEIR Game and Multiple Nash Equilibria -/

/-- Symmetric two-region baseline transmission rates (`b11 = 3/2`, `b12 = 1/2`). -/
def discreteSeirBeta (n k : Fin 2) : ℝ := if n = k then 3 / 2 else 1 / 2
theorem discreteSeirBeta_def :
    discreteSeirBeta = fun n k : Fin 2 ↦ if n = k then (3 / 2 : ℝ) else 1 / 2 := rfl
@[simp, grind =] theorem discreteSeirBeta_apply (n k : Fin 2) :
    discreteSeirBeta n k = if n = k then (3 / 2 : ℝ) else 1 / 2 := rfl

/-- Productivity rate `w = 37191675885786508779 / 120603576171875000`. -/
def discreteSeirWage : ℝ := 37191675885786508779 / 120603576171875000
theorem discreteSeirWage_def :
    discreteSeirWage = 37191675885786508779 / 120603576171875000 := rfl

/-- One-step new-infection incidence for region `n` (`dt = 1`, `θ = 99 / 100`). -/
def discreteSeirInf (S I ℓ : Fin 2 → ℝ) (n : Fin 2) : ℝ :=
  S n * ∑ k : Fin 2, effectiveLockdownRate (discreteSeirBeta n k) (99 / 100) (ℓ n) (ℓ k) * I k
theorem discreteSeirInf_def : discreteSeirInf = fun S I ℓ n ↦ S n * ∑ k : Fin 2,
    effectiveLockdownRate (discreteSeirBeta n k) (99 / 100) (ℓ n) (ℓ k) * I k := rfl
@[simp, grind =] theorem discreteSeirInf_apply (S I ℓ : Fin 2 → ℝ) (n : Fin 2) :
    discreteSeirInf S I ℓ n = S n * ∑ k : Fin 2,
      effectiveLockdownRate (discreteSeirBeta n k) (99 / 100) (ℓ n) (ℓ k) * I k := rfl

/-- Semi-implicit Euler susceptible update `S' n = S n - inf_n`. -/
def discreteSeirNextS (S I ℓ : Fin 2 → ℝ) (n : Fin 2) : ℝ := S n - discreteSeirInf S I ℓ n
theorem discreteSeirNextS_def :
    discreteSeirNextS = fun S I ℓ n ↦ S n - discreteSeirInf S I ℓ n := rfl
@[simp, grind =] theorem discreteSeirNextS_apply (S I ℓ : Fin 2 → ℝ) (n : Fin 2) :
    discreteSeirNextS S I ℓ n = S n - discreteSeirInf S I ℓ n := rfl

/-- Semi-implicit Euler exposed update `E' n = E n + inf_n - (2 / 5) * E n`. -/
def discreteSeirNextE (S E I ℓ : Fin 2 → ℝ) (n : Fin 2) : ℝ :=
  E n + discreteSeirInf S I ℓ n - (2 / 5) * E n
theorem discreteSeirNextE_def :
    discreteSeirNextE = fun S E I ℓ n ↦ E n + discreteSeirInf S I ℓ n - (2 / 5) * E n := rfl
@[simp, grind =] theorem discreteSeirNextE_apply (S E I ℓ : Fin 2 → ℝ) (n : Fin 2) :
    discreteSeirNextE S E I ℓ n = E n + discreteSeirInf S I ℓ n - (2 / 5) * E n := rfl

/-- Semi-implicit Euler infectious update `I' n = I n + (2 / 5) * E' n - (1 / 20) * I n`. -/
def discreteSeirNextI (S E I ℓ : Fin 2 → ℝ) (n : Fin 2) : ℝ :=
  I n + (2 / 5) * discreteSeirNextE S E I ℓ n - (1 / 20) * I n
theorem discreteSeirNextI_def : discreteSeirNextI = fun S E I ℓ n ↦
    I n + (2 / 5) * discreteSeirNextE S E I ℓ n - (1 / 20) * I n := rfl
@[simp, grind =] theorem discreteSeirNextI_apply (S E I ℓ : Fin 2 → ℝ) (n : Fin 2) :
    discreteSeirNextI S E I ℓ n =
      I n + (2 / 5) * discreteSeirNextE S E I ℓ n - (1 / 20) * I n := rfl

/-- Coupled semi-implicit Euler triple `(S_t, E_t, I_t)` at discrete step `t`. -/
def discreteSeirTriple (ℓ : Fin 2 → ℝ) : ℕ → (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ)
  | 0 => (fun _ ↦ 7 / 10, fun _ ↦ 0, fun _ ↦ 3 / 10)
  | t + 1 => let c := discreteSeirTriple ℓ t
    (discreteSeirNextS c.1 c.2.2 ℓ, discreteSeirNextE c.1 c.2.1 c.2.2 ℓ,
      discreteSeirNextI c.1 c.2.1 c.2.2 ℓ)

theorem discreteSeirTriple_zero (ℓ : Fin 2 → ℝ) :
    discreteSeirTriple ℓ 0 = (fun _ ↦ 7 / 10, fun _ ↦ 0, fun _ ↦ 3 / 10) := rfl
theorem discreteSeirTriple_succ (ℓ : Fin 2 → ℝ) (t : ℕ) :
    discreteSeirTriple ℓ (t + 1) = let c := discreteSeirTriple ℓ t
      (discreteSeirNextS c.1 c.2.2 ℓ, discreteSeirNextE c.1 c.2.1 c.2.2 ℓ,
        discreteSeirNextI c.1 c.2.1 c.2.2 ℓ) := rfl

/-- Susceptible trajectory `S_t n` in the discrete two-region two-step SEIR game. -/
def discreteSeirS (ℓ : Fin 2 → ℝ) (t : ℕ) (n : Fin 2) : ℝ := (discreteSeirTriple ℓ t).1 n
/-- Exposed trajectory `E_t n` in the discrete two-region two-step SEIR game. -/
def discreteSeirE (ℓ : Fin 2 → ℝ) (t : ℕ) (n : Fin 2) : ℝ := (discreteSeirTriple ℓ t).2.1 n
/-- Infectious trajectory `I_t n` in the discrete two-region two-step SEIR game. -/
def discreteSeirI (ℓ : Fin 2 → ℝ) (t : ℕ) (n : Fin 2) : ℝ := (discreteSeirTriple ℓ t).2.2 n
theorem discreteSeirS_def : discreteSeirS = fun ℓ t n ↦ (discreteSeirTriple ℓ t).1 n := rfl
theorem discreteSeirE_def : discreteSeirE = fun ℓ t n ↦ (discreteSeirTriple ℓ t).2.1 n := rfl
theorem discreteSeirI_def : discreteSeirI = fun ℓ t n ↦ (discreteSeirTriple ℓ t).2.2 n := rfl
@[simp, grind =] theorem discreteSeirS_zero (ℓ : Fin 2 → ℝ) (n : Fin 2) :
    discreteSeirS ℓ 0 n = 7 / 10 := rfl
@[simp, grind =] theorem discreteSeirS_succ (ℓ : Fin 2 → ℝ) (t : ℕ) (n : Fin 2) :
    discreteSeirS ℓ (t + 1) n =
      discreteSeirNextS (discreteSeirS ℓ t) (discreteSeirI ℓ t) ℓ n := rfl
@[simp, grind =] theorem discreteSeirE_zero (ℓ : Fin 2 → ℝ) (n : Fin 2) :
    discreteSeirE ℓ 0 n = 0 := rfl
@[simp, grind =] theorem discreteSeirE_succ (ℓ : Fin 2 → ℝ) (t : ℕ) (n : Fin 2) :
    discreteSeirE ℓ (t + 1) n =
      discreteSeirNextE (discreteSeirS ℓ t) (discreteSeirE ℓ t) (discreteSeirI ℓ t) ℓ n := rfl
@[simp, grind =] theorem discreteSeirI_zero (ℓ : Fin 2 → ℝ) (n : Fin 2) :
    discreteSeirI ℓ 0 n = 3 / 10 := rfl
@[simp, grind =] theorem discreteSeirI_succ (ℓ : Fin 2 → ℝ) (t : ℕ) (n : Fin 2) :
    discreteSeirI ℓ (t + 1) n =
      discreteSeirNextI (discreteSeirS ℓ t) (discreteSeirE ℓ t) (discreteSeirI ℓ t) ℓ n := rfl

/-- Two-step discrete SEIR objective `J_n(ℓ)` with running lockdown + infection cost (`K = 10`)
over `t ∈ {0, 1}` and terminal exposed/infectious penalty (`K_T = 600`) at `t = 2`. -/
def discreteSeirCost (n : Fin 2) (ℓ : Fin 2 → ℝ) : ℝ :=
  (∑ t ∈ ({0, 1} : Finset ℕ), (discreteSeirWage *
    (discreteSeirS ℓ t n + discreteSeirE ℓ t n + discreteSeirI ℓ t n) * ℓ n +
      10 * discreteSeirI ℓ t n)) + 600 * (discreteSeirE ℓ 2 n + discreteSeirI ℓ 2 n)

theorem discreteSeirCost_def :
    discreteSeirCost = fun n ℓ ↦ (∑ t ∈ ({0, 1} : Finset ℕ), (discreteSeirWage *
      (discreteSeirS ℓ t n + discreteSeirE ℓ t n + discreteSeirI ℓ t n) * ℓ n +
        10 * discreteSeirI ℓ t n)) + 600 * (discreteSeirE ℓ 2 n + discreteSeirI ℓ 2 n) := rfl

@[simp, grind =] theorem discreteSeirCost_apply (n : Fin 2) (ℓ : Fin 2 → ℝ) :
    discreteSeirCost n ℓ = (∑ t ∈ ({0, 1} : Finset ℕ), (discreteSeirWage *
      (discreteSeirS ℓ t n + discreteSeirE ℓ t n + discreteSeirI ℓ t n) * ℓ n +
        10 * discreteSeirI ℓ t n)) + 600 * (discreteSeirE ℓ 2 n + discreteSeirI ℓ 2 n) := rfl

private lemma discreteSeirStates_symm (ℓ : Fin 2 → ℝ) (t : ℕ) :
    (∀ n : Fin 2, discreteSeirS (fun i ↦ ℓ (1 - i)) t n = discreteSeirS ℓ t (1 - n)) ∧
    (∀ n : Fin 2, discreteSeirE (fun i ↦ ℓ (1 - i)) t n = discreteSeirE ℓ t (1 - n)) ∧
    (∀ n : Fin 2, discreteSeirI (fun i ↦ ℓ (1 - i)) t n = discreteSeirI ℓ t (1 - n)) := by
  induction t with
  | zero => exact ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
  | succ t ih =>
    obtain ⟨ihS, ihE, ihI⟩ := ih
    have hinf : ∀ n : Fin 2,
        discreteSeirInf (discreteSeirS (fun i ↦ ℓ (1 - i)) t)
          (discreteSeirI (fun i ↦ ℓ (1 - i)) t) (fun i ↦ ℓ (1 - i)) n =
        discreteSeirInf (discreteSeirS ℓ t) (discreteSeirI ℓ t) ℓ (1 - n) := by
      intro n
      have h10 : (1 - (0 : Fin 2)) = 1 := rfl; have h11 : (1 - (1 : Fin 2)) = 0 := rfl
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      have h10_ne : (1 : Fin 2) ≠ 0 := by decide
      rcases Fin.exists_fin_two.mp ⟨n, rfl⟩ with rfl | rfl <;>
        simp only [discreteSeirInf_apply, Fin.sum_univ_two, ihS, ihI, discreteSeirBeta_apply,
          effectiveLockdownRate_apply, h10, h11, h01, h10_ne, ↓reduceIte] <;> ring
    refine ⟨fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩
    · rw [discreteSeirS_succ, discreteSeirS_succ, discreteSeirNextS_apply, discreteSeirNextS_apply,
        ihS n, hinf n]
    · rw [discreteSeirE_succ, discreteSeirE_succ, discreteSeirNextE_apply, discreteSeirNextE_apply,
        ihE n, hinf n]
    · rw [discreteSeirI_succ, discreteSeirI_succ, discreteSeirNextI_apply, discreteSeirNextI_apply,
        discreteSeirNextE_apply, discreteSeirNextE_apply, ihI n, ihE n, hinf n]

/-- Symmetry of the two-region discrete SEIR cost under swapping regions `0 ↔ 1`. -/
theorem discreteSeirCost_symm (ℓ : Fin 2 → ℝ) :
    discreteSeirCost 1 (fun i ↦ ℓ (1 - i)) = discreteSeirCost 0 ℓ := by
  have hs0 := discreteSeirStates_symm ℓ 0; have hs1 := discreteSeirStates_symm ℓ 1
  have hs2 := discreteSeirStates_symm ℓ 2; have hsub : (1 - (1 : Fin 2)) = 0 := rfl
  simp only [discreteSeirCost_apply, Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1),
    hs0.1, hs0.2.1, hs0.2.2, hs1.1, hs1.2.1, hs1.2.2, hs2.2.1, hs2.2.2, hsub]

/-- Across all admissible controls `ℓ : Fin 2 → [0, 1]`, every compartment remains nonnegative
and `S_1, I_1, S_2, I_2` remain strictly positive (`S_2 ≥ 329 / 12500 > 0`). -/
theorem discreteSeirStates_bounds_on_Icc {ℓ : Fin 2 → ℝ} (hℓ : ∀ n : Fin 2, ℓ n ∈ Set.Icc 0 1) :
    ∀ n : Fin 2, (7 / 25 : ℝ) ≤ discreteSeirS ℓ 1 n ∧ discreteSeirS ℓ 1 n ≤ 7 / 10 ∧
      0 ≤ discreteSeirE ℓ 1 n ∧ discreteSeirE ℓ 1 n ≤ 21 / 50 ∧
      (57 / 200 : ℝ) ≤ discreteSeirI ℓ 1 n ∧ discreteSeirI ℓ 1 n ≤ 453 / 1000 ∧
      (329 / 12500 : ℝ) ≤ discreteSeirS ℓ 2 n ∧ 0 ≤ discreteSeirE ℓ 2 n ∧
      (1083 / 4000 : ℝ) ≤ discreteSeirI ℓ 2 n := by
  have hθ : (99 / 100 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
  have hrate : ∀ n k : Fin 2,
      0 ≤ effectiveLockdownRate (discreteSeirBeta n k) (99 / 100) (ℓ n) (ℓ k) ∧
      effectiveLockdownRate (discreteSeirBeta n k) (99 / 100) (ℓ n) (ℓ k) ≤
        discreteSeirBeta n k := fun n k ↦ by
    have hβ : 0 ≤ discreteSeirBeta n k := by fin_cases n <;> fin_cases k <;> norm_num
    exact ⟨effectiveLockdownRate_nonneg hβ hθ (hℓ n) (hℓ k),
      effectiveLockdownRate_le hβ hθ (hℓ n) (hℓ k)⟩
  have hstep1 : ∀ n : Fin 2, (7 / 25 : ℝ) ≤ discreteSeirS ℓ 1 n ∧ discreteSeirS ℓ 1 n ≤ 7 / 10 ∧
      0 ≤ discreteSeirE ℓ 1 n ∧ discreteSeirE ℓ 1 n ≤ 21 / 50 ∧
      (57 / 200 : ℝ) ≤ discreteSeirI ℓ 1 n ∧ discreteSeirI ℓ 1 n ≤ 453 / 1000 := by
    intro n; have h00 := hrate n 0; have h01 := hrate n 1
    have hβsum : discreteSeirBeta n 0 + discreteSeirBeta n 1 = 2 := by fin_cases n <;> norm_num
    have hinf_lo : 0 ≤ discreteSeirInf (discreteSeirS ℓ 0) (discreteSeirI ℓ 0) ℓ n := by
      simp only [discreteSeirInf_apply, Fin.sum_univ_two, discreteSeirS_zero, discreteSeirI_zero]
      nlinarith [h00.1, h01.1]
    have hinf_hi : discreteSeirInf (discreteSeirS ℓ 0) (discreteSeirI ℓ 0) ℓ n ≤ 21 / 50 := by
      simp only [discreteSeirInf_apply, Fin.sum_univ_two, discreteSeirS_zero, discreteSeirI_zero]
      nlinarith [h00.2, h01.2, hβsum]
    have hS : discreteSeirS ℓ 1 n =
        7 / 10 - discreteSeirInf (discreteSeirS ℓ 0) (discreteSeirI ℓ 0) ℓ n := by
      rw [discreteSeirS_succ _ 0 n, discreteSeirNextS_apply, discreteSeirS_zero]
    have hE : discreteSeirE ℓ 1 n =
        discreteSeirInf (discreteSeirS ℓ 0) (discreteSeirI ℓ 0) ℓ n := by
      rw [discreteSeirE_succ _ 0 n, discreteSeirNextE_apply, discreteSeirE_zero]; ring
    have hI : discreteSeirI ℓ 1 n = 57 / 200 + (2 / 5) * discreteSeirE ℓ 1 n := by
      rw [discreteSeirI_succ _ 0 n, discreteSeirNextI_apply, discreteSeirI_zero,
        ← discreteSeirE_succ _ 0 n]; ring
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  intro n
  obtain ⟨hS1_lo, hS1_hi, hE1_lo, hE1_hi, hI1_lo, hI1_hi⟩ := hstep1 n
  obtain ⟨_, _, _, _, hI10_lo, hI10_hi⟩ := hstep1 0
  obtain ⟨_, _, _, _, hI11_lo, hI11_hi⟩ := hstep1 1
  have h00 := hrate n 0; have h01 := hrate n 1
  have hβ0 : 0 ≤ discreteSeirBeta n 0 := by fin_cases n <;> norm_num
  have hβ1 : 0 ≤ discreteSeirBeta n 1 := by fin_cases n <;> norm_num
  have hβsum : discreteSeirBeta n 0 + discreteSeirBeta n 1 = 2 := by fin_cases n <;> norm_num
  have hrate_I :
      effectiveLockdownRate (discreteSeirBeta n 0) (99 / 100) (ℓ n) (ℓ 0) * discreteSeirI ℓ 1 0 +
        effectiveLockdownRate (discreteSeirBeta n 1) (99 / 100) (ℓ n) (ℓ 1) * discreteSeirI ℓ 1 1 ≤
        906 / 1000 := by
    have ha0 := mul_le_mul h00.2 hI10_hi (by linarith) hβ0
    have ha1 := mul_le_mul h01.2 hI11_hi (by linarith) hβ1; nlinarith
  have hinf2_lo : 0 ≤ discreteSeirInf (discreteSeirS ℓ 1) (discreteSeirI ℓ 1) ℓ n := by
    simp only [discreteSeirInf_apply, Fin.sum_univ_two]
    exact mul_nonneg (by linarith)
      (add_nonneg (mul_nonneg h00.1 (by linarith)) (mul_nonneg h01.1 (by linarith)))
  have hinf2_hi : discreteSeirInf (discreteSeirS ℓ 1) (discreteSeirI ℓ 1) ℓ n ≤
      discreteSeirS ℓ 1 n * (906 / 1000) := by
    simp only [discreteSeirInf_apply, Fin.sum_univ_two]
    exact mul_le_mul_of_nonneg_left hrate_I (by linarith)
  have hS2 : discreteSeirS ℓ 2 n =
      discreteSeirS ℓ 1 n - discreteSeirInf (discreteSeirS ℓ 1) (discreteSeirI ℓ 1) ℓ n := by
    rw [discreteSeirS_succ _ 1 n, discreteSeirNextS_apply]
  have hE2 : discreteSeirE ℓ 2 n = (3 / 5) * discreteSeirE ℓ 1 n +
      discreteSeirInf (discreteSeirS ℓ 1) (discreteSeirI ℓ 1) ℓ n := by
    rw [discreteSeirE_succ _ 1 n, discreteSeirNextE_apply]; ring
  have hI2 : discreteSeirI ℓ 2 n =
      (19 / 20) * discreteSeirI ℓ 1 n + (2 / 5) * discreteSeirE ℓ 2 n := by
    rw [discreteSeirI_succ _ 1 n, discreteSeirNextI_apply, ← discreteSeirE_succ _ 1 n]; ring
  exact ⟨hS1_lo, hS1_hi, hE1_lo, hE1_hi, hI1_lo, hI1_hi,
    by nlinarith, by linarith, by linarith⟩

/-- Interior-control equilibrium candidate `ℓ^*_ctrl = (2/5, 2/5)`. -/
def discreteSeirCtrlEq : Fin 2 → ℝ := fun _ ↦ 2 / 5
theorem discreteSeirCtrlEq_def : discreteSeirCtrlEq = fun _ : Fin 2 ↦ (2 / 5 : ℝ) := rfl
@[simp, grind =] theorem discreteSeirCtrlEq_apply (n : Fin 2) : discreteSeirCtrlEq n = 2 / 5 := rfl

/-- Zero-control equilibrium candidate `ℓ^*_zero = (0, 0)`. -/
def discreteSeirZeroEq : Fin 2 → ℝ := fun _ ↦ 0
theorem discreteSeirZeroEq_def : discreteSeirZeroEq = fun _ : Fin 2 ↦ (0 : ℝ) := rfl
@[simp, grind =] theorem discreteSeirZeroEq_apply (n : Fin 2) : discreteSeirZeroEq n = 0 := rfl

private lemma discreteSeirStates_ctrl_step1 (x : ℝ) :
    let ℓ := Function.update discreteSeirCtrlEq 0 x
    discreteSeirS ℓ 1 0 = 16079 / 50000 + 3432429 / 5000000 * x - 617463 / 2000000 * x ^ 2 ∧
    discreteSeirS ℓ 1 1 = 6520787 / 12500000 + 313929 / 5000000 * x ∧
    discreteSeirE ℓ 1 0 = 18921 / 50000 - 3432429 / 5000000 * x + 617463 / 2000000 * x ^ 2 ∧
    discreteSeirE ℓ 1 1 = 2229213 / 12500000 - 313929 / 5000000 * x ∧
    discreteSeirI ℓ 1 0 = 27273 / 62500 - 3432429 / 12500000 * x + 617463 / 5000000 * x ^ 2 ∧
    discreteSeirI ℓ 1 1 = 11135463 / 31250000 - 313929 / 12500000 * x := by
  intro ℓ
  simp only [discreteSeirS_succ, discreteSeirE_succ, discreteSeirI_succ, discreteSeirNextS_apply,
    discreteSeirNextE_apply, discreteSeirNextI_apply, discreteSeirInf_apply, Fin.sum_univ_two,
    discreteSeirS_zero, discreteSeirE_zero, discreteSeirI_zero, discreteSeirBeta_apply,
    effectiveLockdownRate_apply, ℓ, Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), discreteSeirCtrlEq_apply]
  norm_num; refine ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

private lemma discreteSeirStates_zero_step1 (x : ℝ) :
    let ℓ := Function.update discreteSeirZeroEq 0 x
    discreteSeirS ℓ 1 0 = 7 / 25 + 14553 / 20000 * x - 617463 / 2000000 * x ^ 2 ∧
    discreteSeirS ℓ 1 1 = 7 / 25 + 2079 / 20000 * x ∧
    discreteSeirE ℓ 1 0 = 21 / 50 - 14553 / 20000 * x + 617463 / 2000000 * x ^ 2 ∧
    discreteSeirE ℓ 1 1 = 21 / 50 - 2079 / 20000 * x ∧
    discreteSeirI ℓ 1 0 = 453 / 1000 - 14553 / 50000 * x + 617463 / 5000000 * x ^ 2 ∧
    discreteSeirI ℓ 1 1 = 453 / 1000 - 2079 / 50000 * x := by
  intro ℓ
  simp only [discreteSeirS_succ, discreteSeirE_succ, discreteSeirI_succ, discreteSeirNextS_apply,
    discreteSeirNextE_apply, discreteSeirNextI_apply, discreteSeirInf_apply, Fin.sum_univ_two,
    discreteSeirS_zero, discreteSeirE_zero, discreteSeirI_zero, discreteSeirBeta_apply,
    effectiveLockdownRate_apply, ℓ, Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), discreteSeirZeroEq_apply]
  norm_num; refine ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

private lemma discreteSeirCost_zero_expand (ℓ : Fin 2 → ℝ) :
    discreteSeirCost 0 ℓ =
      discreteSeirWage * (7 / 10 + 0 + 3 / 10) * ℓ 0 + 10 * (3 / 10) +
      (discreteSeirWage * (discreteSeirS ℓ 1 0 + discreteSeirE ℓ 1 0 + discreteSeirI ℓ 1 0) *
          ℓ 0 + 10 * discreteSeirI ℓ 1 0) +
      600 * ((3 / 5 * discreteSeirE ℓ 1 0 + discreteSeirS ℓ 1 0 *
          (3 / 2 * (1 - 99 / 100 * ℓ 0) * (1 - 99 / 100 * ℓ 0) * discreteSeirI ℓ 1 0 +
           1 / 2 * (1 - 99 / 100 * ℓ 0) * (1 - 99 / 100 * ℓ 1) * discreteSeirI ℓ 1 1)) +
        (19 / 20 * discreteSeirI ℓ 1 0 + 2 / 5 * (3 / 5 * discreteSeirE ℓ 1 0 +
          discreteSeirS ℓ 1 0 *
            (3 / 2 * (1 - 99 / 100 * ℓ 0) * (1 - 99 / 100 * ℓ 0) * discreteSeirI ℓ 1 0 +
             1 / 2 * (1 - 99 / 100 * ℓ 0) * (1 - 99 / 100 * ℓ 1) * discreteSeirI ℓ 1 1)))) := by
  rw [discreteSeirCost_apply, Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1),
    discreteSeirS_zero, discreteSeirE_zero, discreteSeirI_zero,
    discreteSeirE_succ _ 1 0, discreteSeirI_succ _ 1 0, discreteSeirNextI_apply,
    discreteSeirNextE_apply, discreteSeirInf_apply, Fin.sum_univ_two,
    discreteSeirBeta_apply, discreteSeirBeta_apply,
    effectiveLockdownRate_apply, effectiveLockdownRate_apply]
  norm_num; ring

private lemma discreteSeirCost_ctrl_diff_eq (x : ℝ) :
    discreteSeirCost 0 (Function.update discreteSeirCtrlEq 0 x) -
        discreteSeirCost 0 discreteSeirCtrlEq = (x - 2 / 5) ^ 2 *
      ((59673260321855861889987009 / 3015089404296875000000000 : ℝ) +
        (1228833618885192022048929429 / 9648286093750000000000000 : ℝ) * x +
        (18815641950062741553 / 31250000000000000 : ℝ) * x * (1 - x) +
        (5493792668766367581 / 25000000000000000 : ℝ) * x ^ 3 +
        (235414286917271847 / 5000000000000000 : ℝ) * x ^ 3 * (1 - x)) := by
  obtain ⟨hS10, _, hE10, _, hI10, hI11⟩ := discreteSeirStates_ctrl_step1 x
  have hself : discreteSeirCtrlEq = Function.update discreteSeirCtrlEq 0 (2 / 5) := by
    ext i; fin_cases i <;> simp
  have h1 := discreteSeirStates_ctrl_step1 (2 / 5); rw [← hself] at h1
  obtain ⟨hS10_eq, _, hE10_eq, _, hI10_eq, hI11_eq⟩ := h1
  rw [discreteSeirCost_zero_expand, discreteSeirCost_zero_expand, hS10, hE10, hI10, hI11,
    hS10_eq, hE10_eq, hI10_eq, hI11_eq, discreteSeirWage_def]
  simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
    discreteSeirCtrlEq_apply]; ring

private lemma discreteSeirCost_zero_diff_eq (x : ℝ) :
    discreteSeirCost 0 (Function.update discreteSeirZeroEq 0 x) -
        discreteSeirCost 0 discreteSeirZeroEq =
      x * (let t := x - 1 / 2
        ((398698270435648953 / 2000000000000000 : ℝ) * t ^ 4 +
          (-(235414286917271847 / 5000000000000000 : ℝ)) * t ^ 5) +
        ((79483740941077412635937004687 / 154372577500000000000000000 : ℝ) * t ^ 2 +
          (-(753776139356564247 / 2000000000000000 : ℝ)) * t ^ 3) +
        ((9342482078802572806015839699 / 1234980620000000000000000000 : ℝ) +
          (-(9976242739127870168971338177 / 617490310000000000000000000 : ℝ)) * t)) := by
  obtain ⟨hS10, _, hE10, _, hI10, hI11⟩ := discreteSeirStates_zero_step1 x
  have hself : discreteSeirZeroEq = Function.update discreteSeirZeroEq 0 0 := by
    ext i; fin_cases i <;> simp
  have h1 := discreteSeirStates_zero_step1 0; rw [← hself] at h1
  obtain ⟨hS10_eq, _, hE10_eq, _, hI10_eq, hI11_eq⟩ := h1
  rw [discreteSeirCost_zero_expand, discreteSeirCost_zero_expand, hS10, hE10, hI10, hI11,
    hS10_eq, hE10_eq, hI10_eq, hI11_eq, discreteSeirWage_def]
  simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
    discreteSeirZeroEq_apply]; ring

/-- Player `0` cannot improve by deviating from `ℓ^*_ctrl = (2/5, 2/5)` on `[0, 1]`. -/
theorem discreteSeirCost_ctrl_le {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    discreteSeirCost 0 discreteSeirCtrlEq ≤
      discreteSeirCost 0 (Function.update discreteSeirCtrlEq 0 x) := by
  rw [← sub_nonneg, discreteSeirCost_ctrl_diff_eq]
  have hx0 : 0 ≤ x := hx.1; have hx1 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2; positivity

private lemma even_odd_half_bound {t : ℝ} (ht : |t| ≤ 1 / 2) (k : ℕ) (a b : ℝ) :
    (a - |b| / 2) * t ^ (2 * k) ≤ a * t ^ (2 * k) + b * t ^ (2 * k + 1) := by
  have h1 : |b * t| ≤ |b| * (1 / 2) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)
  have hbd : a - |b| / 2 ≤ a + b * t := by linarith [(abs_le.mp h1).1]
  have ht2k : 0 ≤ t ^ (2 * k) := by rw [pow_mul]; positivity
  calc (a - |b| / 2) * t ^ (2 * k) = t ^ (2 * k) * (a - |b| / 2) := by ring
    _ ≤ t ^ (2 * k) * (a + b * t) := mul_le_mul_of_nonneg_left hbd ht2k
    _ = a * t ^ (2 * k) + b * t ^ (2 * k + 1) := by ring

/-- Player `0` cannot improve by deviating from `ℓ^*_zero = (0, 0)` on `[0, 1]`. -/
theorem discreteSeirCost_zero_le {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    discreteSeirCost 0 discreteSeirZeroEq ≤
      discreteSeirCost 0 (Function.update discreteSeirZeroEq 0 x) := by
  rw [← sub_nonneg, discreteSeirCost_zero_diff_eq]
  let t : ℝ := x - 1 / 2; have ht_def : t = x - 1 / 2 := rfl
  have ht_abs : |t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hx.1, ht_def], by linarith [hx.2, ht_def]⟩
  let c0 : ℝ := 9342482078802572806015839699 / 1234980620000000000000000000
  let c1 : ℝ := -(9976242739127870168971338177 / 617490310000000000000000000)
  let c2 : ℝ := 79483740941077412635937004687 / 154372577500000000000000000
  let c3 : ℝ := -(753776139356564247 / 2000000000000000)
  let c4 : ℝ := 398698270435648953 / 2000000000000000
  let c5 : ℝ := -(235414286917271847 / 5000000000000000)
  let A4 : ℝ := c4 - |c5| / 2; let A2 : ℝ := c2 - |c3| / 2; let A0 : ℝ := c0 - c1 ^ 2 / (4 * A2)
  have hA4 : 0 < A4 := by norm_num [A4, c4, c5]
  have hA2 : 0 < A2 := by norm_num [A2, c2, c3]
  have hA0 : 0 < A0 := by norm_num [A0, A2, c0, c1, c2, c3]
  have ht5 : A4 * t ^ 4 ≤ c4 * t ^ 4 + c5 * t ^ 5 := even_odd_half_bound ht_abs 2 c4 c5
  have ht3 : A2 * t ^ 2 ≤ c2 * t ^ 2 + c3 * t ^ 3 := even_odd_half_bound ht_abs 1 c2 c3
  have hsq : A2 * (t + c1 / (2 * A2)) ^ 2 + A0 = A2 * t ^ 2 + (c0 + c1 * t) := by
    have hne : A2 ≠ 0 := hA2.ne'; dsimp only [A0]; field_simp; ring
  have hQ0 : 0 ≤ (c4 * t ^ 4 + c5 * t ^ 5) + (c2 * t ^ 2 + c3 * t ^ 3) + (c0 + c1 * t) :=
    calc 0 ≤ A4 * t ^ 4 + (A2 * (t + c1 / (2 * A2)) ^ 2 + A0) :=
          add_nonneg (by positivity) (by positivity)
      _ = A4 * t ^ 4 + (A2 * t ^ 2 + (c0 + c1 * t)) := by rw [hsq]
      _ ≤ (c4 * t ^ 4 + c5 * t ^ 5) + (c2 * t ^ 2 + c3 * t ^ 3 + (c0 + c1 * t)) :=
          add_le_add ht5 (add_le_add ht3 le_rfl)
      _ = (c4 * t ^ 4 + c5 * t ^ 5) + (c2 * t ^ 2 + c3 * t ^ 3) + (c0 + c1 * t) := by ring
  exact mul_nonneg hx.1 hQ0

private lemma discreteSeir_isNash_of_symm {c : ℝ} (hc : c ∈ Set.Icc 0 1)
    (h0 : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      discreteSeirCost 0 (fun _ ↦ c) ≤ discreteSeirCost 0 (Function.update (fun _ ↦ c) 0 x)) :
    GameTheory.IsNashEquilibriumOn (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1)
      (fun n ℓ ↦ -discreteSeirCost n ℓ) (fun _ ↦ c) := by
  rw [GameTheory.isNashEquilibriumOn_iff]; refine ⟨fun _ ↦ hc, fun i y hy ↦ ?_⟩; rw [neg_le_neg_iff]
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · exact h0 y hy
  · have hswap : Function.update (fun _ : Fin 2 ↦ c) 1 y =
        fun j ↦ Function.update (fun _ : Fin 2 ↦ c) 0 y (1 - j) := by
      ext j; fin_cases j <;> simp
    have hbase : discreteSeirCost 1 (fun _ : Fin 2 ↦ c) =
        discreteSeirCost 0 (fun _ : Fin 2 ↦ c) := discreteSeirCost_symm (fun _ ↦ c)
    rw [hswap, discreteSeirCost_symm, hbase]; exact h0 y hy

/-- `discreteSeirCtrlEq = (2/5, 2/5)` is a constrained Nash equilibrium of the continuous
`[0, 1]` two-region two-step discrete SEIR game. -/
theorem isNashEquilibriumOn_discreteSeirCtrlEq :
    GameTheory.IsNashEquilibriumOn (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1)
      (fun n ℓ ↦ -discreteSeirCost n ℓ) discreteSeirCtrlEq := by
  rw [discreteSeirCtrlEq_def]
  exact discreteSeir_isNash_of_symm ⟨by norm_num, by norm_num⟩
    fun _ hx ↦ discreteSeirCost_ctrl_le hx

/-- `discreteSeirZeroEq = (0, 0)` is a constrained Nash equilibrium of the continuous `[0, 1]`
two-region two-step discrete SEIR game. -/
theorem isNashEquilibriumOn_discreteSeirZeroEq :
    GameTheory.IsNashEquilibriumOn (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1)
      (fun n ℓ ↦ -discreteSeirCost n ℓ) discreteSeirZeroEq := by
  rw [discreteSeirZeroEq_def]
  exact discreteSeir_isNash_of_symm ⟨by norm_num, by norm_num⟩
    fun _ hx ↦ discreteSeirCost_zero_le hx

/-- **Multiplicity of Nash equilibria**: the continuous `[0, 1]` two-region
two-step discrete SEIR game admits two strictly distinct Nash equilibria (`ℓ^*_ctrl = 2/5` and
`ℓ^*_zero = 0`), along both of which all compartment trajectories remain nonnegative (`S_2 > 0`). -/
theorem exists_multiple_discreteSeirNashEquilibria :
    ∃ ℓ₁ ℓ₂ : Fin 2 → ℝ, ℓ₁ ≠ ℓ₂ ∧
      GameTheory.IsNashEquilibriumOn (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1)
        (fun n ℓ ↦ -discreteSeirCost n ℓ) ℓ₁ ∧
      GameTheory.IsNashEquilibriumOn (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1)
        (fun n ℓ ↦ -discreteSeirCost n ℓ) ℓ₂ ∧
      (∀ n : Fin 2, ∀ t ∈ ({0, 1, 2} : Set ℕ),
        0 ≤ discreteSeirS ℓ₁ t n ∧ 0 ≤ discreteSeirE ℓ₁ t n ∧ 0 ≤ discreteSeirI ℓ₁ t n ∧
        0 ≤ discreteSeirS ℓ₂ t n ∧ 0 ≤ discreteSeirE ℓ₂ t n ∧ 0 ≤ discreteSeirI ℓ₂ t n) := by
  refine ⟨discreteSeirCtrlEq, discreteSeirZeroEq, ?_,
    isNashEquilibriumOn_discreteSeirCtrlEq, isNashEquilibriumOn_discreteSeirZeroEq, ?_⟩
  · intro heq; have h0 := congr_fun heq 0
    simp only [discreteSeirCtrlEq_apply, discreteSeirZeroEq_apply] at h0; norm_num at h0
  · have hb1 := discreteSeirStates_bounds_on_Icc (ℓ := discreteSeirCtrlEq)
      (fun _ ↦ ⟨by norm_num, by norm_num⟩)
    have hb2 := discreteSeirStates_bounds_on_Icc (ℓ := discreteSeirZeroEq)
      (fun _ ↦ ⟨by norm_num, by norm_num⟩)
    intro n t ht; rcases ht with rfl | rfl | rfl
    · simp only [discreteSeirS_zero, discreteSeirE_zero, discreteSeirI_zero]; norm_num
    · obtain ⟨hS1, _, hE1, _, hI1, _, _⟩ := hb1 n; obtain ⟨hS2, _, hE2, _, hI2, _, _⟩ := hb2 n
      exact ⟨by linarith, hE1, by linarith, by linarith, hE2, by linarith⟩
    · obtain ⟨_, _, _, _, _, _, hS1, hE1, hI1⟩ := hb1 n
      obtain ⟨_, _, _, _, _, _, hS2, hE2, hI2⟩ := hb2 n
      exact ⟨by linarith, hE1, by linarith, by linarith, hE2, by linarith⟩

/-! ### 5. Appendix A.1 `j mod N` Indexing Discrepancy and Repair -/

/-- Literal 1-based region index `j' = j mod N` in Appendix A.1 (`\eqref{app:Xt}`, line 548). -/
def appA1RawIndex (N j : ℕ) : ℕ := j % N
theorem appA1RawIndex_def (N j : ℕ) : appA1RawIndex N j = j % N := rfl
@[simp, grind =] theorem appA1RawIndex_apply (N j : ℕ) : appA1RawIndex N j = j % N := rfl

/-- Repaired 1-based region index `j' = (j - 1) mod N + 1` mapping `N + k ↦ k` and
`2 * N + k ↦ k` for `k ∈ {1, ..., N}`. -/
def appA1CorrectedIndex (N j : ℕ) : ℕ := (j - 1) % N + 1
theorem appA1CorrectedIndex_def (N j : ℕ) : appA1CorrectedIndex N j = (j - 1) % N + 1 := rfl
@[simp, grind =] theorem appA1CorrectedIndex_apply (N j : ℕ) :
    appA1CorrectedIndex N j = (j - 1) % N + 1 := rfl

/-- For every `N > 0`, `j mod N` fails at `j = 2 * N ∈ [N + 1, 2 * N]` and
`j = 3 * N ∈ [2 * N + 1, 3 * N]`, returning `0 ∉ Set.Icc 1 N`. -/
theorem appA1RawIndex_not_mem_Icc_of_dvd {N j : ℕ} (hN : 0 < N) (hj : j = 2 * N ∨ j = 3 * N) :
    ((j = 2 * N ∧ j ∈ Set.Icc (N + 1) (2 * N)) ∨
      (j = 3 * N ∧ j ∈ Set.Icc (2 * N + 1) (3 * N))) ∧
      appA1RawIndex N j = 0 ∧ appA1RawIndex N j ∉ Set.Icc 1 N := by
  rcases hj with rfl | rfl
  · refine ⟨Or.inl ⟨rfl, ⟨by omega, le_rfl⟩⟩, by simp [appA1RawIndex_apply], ?_⟩
    simp only [appA1RawIndex_apply, Nat.mul_mod_left, Set.mem_Icc, not_and]; intro h; omega
  · refine ⟨Or.inr ⟨rfl, ⟨by omega, le_rfl⟩⟩, by simp [appA1RawIndex_apply], ?_⟩
    simp only [appA1RawIndex_apply, Nat.mul_mod_left, Set.mem_Icc, not_and]; intro h; omega

/-- Concrete `N = 1` disproof of the raw `j mod N` formula at `j = 2` and `j = 3`. -/
theorem appA1RawIndex_counterexample_one :
    (2 ∈ Set.Icc (1 + 1) (2 * 1) ∧ appA1RawIndex 1 2 = 0 ∧ appA1RawIndex 1 2 ∉ Set.Icc 1 1) ∧
    (3 ∈ Set.Icc (2 * 1 + 1) (3 * 1) ∧ appA1RawIndex 1 3 = 0 ∧
      appA1RawIndex 1 3 ∉ Set.Icc 1 1) :=
  ⟨⟨by decide, (appA1RawIndex_not_mem_Icc_of_dvd (N := 1) (j := 2) (by decide) (Or.inl rfl)).2⟩,
    ⟨by decide, (appA1RawIndex_not_mem_Icc_of_dvd (N := 1) (j := 3) (by decide) (Or.inr rfl)).2⟩⟩

/-- Concrete NY-NJ-PA (`N = 3`, Pennsylvania) disproof of `j mod N` at `j = 6` and `j = 9`. -/
theorem appA1RawIndex_counterexample_nyNjPa :
    (6 ∈ Set.Icc (3 + 1) (2 * 3) ∧ appA1RawIndex 3 6 = 0 ∧ appA1RawIndex 3 6 ∉ Set.Icc 1 3) ∧
    (9 ∈ Set.Icc (2 * 3 + 1) (3 * 3) ∧ appA1RawIndex 3 9 = 0 ∧
      appA1RawIndex 3 9 ∉ Set.Icc 1 3) :=
  ⟨⟨by decide, (appA1RawIndex_not_mem_Icc_of_dvd (N := 3) (j := 6) (by decide) (Or.inl rfl)).2⟩,
    ⟨by decide, (appA1RawIndex_not_mem_Icc_of_dvd (N := 3) (j := 9) (by decide) (Or.inr rfl)).2⟩⟩

/-- For every `N > 0` and every `j : ℕ`, `appA1CorrectedIndex N j` lies in `Set.Icc 1 N`. -/
theorem appA1CorrectedIndex_mem_Icc {N : ℕ} (hN : 0 < N) (j : ℕ) :
    appA1CorrectedIndex N j ∈ Set.Icc 1 N := by
  simp only [appA1CorrectedIndex_apply, Set.mem_Icc]
  have hlt := Nat.mod_lt (j - 1) hN; omega

/-- Strict upper bound `appA1CorrectedIndex N j - 1 < N` for `0 < N`. -/
theorem appA1CorrectedIndex_sub_one_lt {N : ℕ} (hN : 0 < N) (j : ℕ) :
    appA1CorrectedIndex N j - 1 < N := by
  obtain ⟨h1, hN'⟩ := Set.mem_Icc.mp (appA1CorrectedIndex_mem_Icc hN j); omega

/-- For `k ∈ Set.Icc 1 N`, `appA1CorrectedIndex` maps `N + k ↦ k` and `2 * N + k ↦ k`. -/
theorem appA1CorrectedIndex_block_eq {N k : ℕ} (hk : k ∈ Set.Icc 1 N) :
    appA1CorrectedIndex N k = k ∧ appA1CorrectedIndex N (N + k) = k ∧
    appA1CorrectedIndex N (2 * N + k) = k := by
  have hk1 : 1 ≤ k := hk.1; have hkN : k ≤ N := hk.2; have hlt : k - 1 < N := by omega
  simp only [appA1CorrectedIndex_apply]
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.mod_eq_of_lt hlt]; omega
  · have hadd : N + k - 1 = N + (k - 1) := by omega
    rw [hadd, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]; omega
  · have hadd : 2 * N + k - 1 = N * 2 + (k - 1) := by omega
    rw [hadd, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]; omega

/-- Compatibility of `appA1CorrectedIndex` (shifted to 0-based `Fin N`) with `eStateIdx` and
`iStateIdx`. -/
theorem appA1CorrectedIndex_stateIdx {N : ℕ} (n : Fin N) :
    appA1CorrectedIndex N ((eStateIdx n).1 + 1) - 1 = n.1 ∧
    appA1CorrectedIndex N ((iStateIdx n).1 + 1) - 1 = n.1 := by
  obtain ⟨_, he, hi⟩ := appA1CorrectedIndex_block_eq (N := N) (k := n.1 + 1) ⟨by omega, n.isLt⟩
  have he_idx : (eStateIdx n).1 + 1 = N + (n.1 + 1) := by simp [eStateIdx_val]; omega
  have hi_idx : (iStateIdx n).1 + 1 = 2 * N + (n.1 + 1) := by simp [iStateIdx_val]; omega
  rw [he_idx, hi_idx, he, hi]; omega

/-- Repaired 1-based Appendix A.1 drift on `j ∈ {1, ..., 3N}` using `appA1CorrectedIndex` on the
exposed and infectious blocks. -/
def appA1RepairedDrift {N : ℕ} (p : SeirParams N) (x : Fin (3 * N) → ℝ)
    (ℓ h : Fin N → ℝ) (j1 : ℕ) : ℝ :=
  if hj1 : 1 ≤ j1 ∧ j1 ≤ N then let n : Fin N := ⟨j1 - 1, by omega⟩
    (-(∑ k : Fin N, effectiveLockdownRate (p.beta n k) p.theta (ℓ n) (ℓ k) *
        x (sStateIdx n) * x (iStateIdx k)) - p.vacc (h n) * x (sStateIdx n))
  else if hj2 : N + 1 ≤ j1 ∧ j1 ≤ 2 * N then
    let n : Fin N := ⟨appA1CorrectedIndex N j1 - 1, appA1CorrectedIndex_sub_one_lt (by omega) j1⟩
    ((∑ k : Fin N, effectiveLockdownRate (p.beta n k) p.theta (ℓ n) (ℓ k) *
        x (sStateIdx n) * x (iStateIdx k)) - p.gamma * x (eStateIdx n))
  else if hj3 : 2 * N + 1 ≤ j1 ∧ j1 ≤ 3 * N then
    let n : Fin N := ⟨appA1CorrectedIndex N j1 - 1, appA1CorrectedIndex_sub_one_lt (by omega) j1⟩
    (p.gamma * x (eStateIdx n) - p.recov (h n) * x (iStateIdx n))
  else 0

theorem appA1RepairedDrift_def {N : ℕ} (p : SeirParams N) (x : Fin (3 * N) → ℝ)
    (ℓ h : Fin N → ℝ) : appA1RepairedDrift p x ℓ h = fun j1 ↦
  if hj1 : 1 ≤ j1 ∧ j1 ≤ N then let n : Fin N := ⟨j1 - 1, by omega⟩
    (-(∑ k : Fin N, effectiveLockdownRate (p.beta n k) p.theta (ℓ n) (ℓ k) *
        x (sStateIdx n) * x (iStateIdx k)) - p.vacc (h n) * x (sStateIdx n))
  else if hj2 : N + 1 ≤ j1 ∧ j1 ≤ 2 * N then
    let n : Fin N := ⟨appA1CorrectedIndex N j1 - 1, appA1CorrectedIndex_sub_one_lt (by omega) j1⟩
    ((∑ k : Fin N, effectiveLockdownRate (p.beta n k) p.theta (ℓ n) (ℓ k) *
        x (sStateIdx n) * x (iStateIdx k)) - p.gamma * x (eStateIdx n))
  else if hj3 : 2 * N + 1 ≤ j1 ∧ j1 ≤ 3 * N then
    let n : Fin N := ⟨appA1CorrectedIndex N j1 - 1, appA1CorrectedIndex_sub_one_lt (by omega) j1⟩
    (p.gamma * x (eStateIdx n) - p.recov (h n) * x (iStateIdx n))
  else 0 := rfl

/-- The repaired 1-based Appendix A.1 drift coincides everywhere on `1 ≤ j ≤ 3N` with the
0-based vector drift `seirDrift`. -/
theorem appA1RepairedDrift_eq_seirDrift {N : ℕ} (p : SeirParams N) (x : Fin (3 * N) → ℝ)
    (ℓ h : Fin N → ℝ) (j : Fin (3 * N)) :
    appA1RepairedDrift p x ℓ h (j.1 + 1) = seirDrift p x ℓ h j := by
  rcases finThreeMul_cases j with ⟨n, rfl⟩ | ⟨n, rfl⟩ | ⟨n, rfl⟩
  · have hj1 : 1 ≤ (sStateIdx n).1 + 1 ∧ (sStateIdx n).1 + 1 ≤ N := by
      simp only [sStateIdx_val]; omega
    dsimp only [appA1RepairedDrift]; rw [dite_eq_left hj1, seirDrift_sStateIdx]
    have hn : (⟨(sStateIdx n).1 + 1 - 1, by omega⟩ : Fin N) = n :=
      Fin.ext (by simp [sStateIdx_val])
    rw [hn]
  · have hn1 : ¬ (1 ≤ (eStateIdx n).1 + 1 ∧ (eStateIdx n).1 + 1 ≤ N) := by
      simp only [eStateIdx_val]; omega
    have hj2 : N + 1 ≤ (eStateIdx n).1 + 1 ∧ (eStateIdx n).1 + 1 ≤ 2 * N := by
      simp only [eStateIdx_val]; omega
    dsimp only [appA1RepairedDrift]
    rw [dite_eq_right hn1, dite_eq_left hj2, seirDrift_eStateIdx]
    have hn : (⟨appA1CorrectedIndex N ((eStateIdx n).1 + 1) - 1,
        appA1CorrectedIndex_sub_one_lt (by omega) ((eStateIdx n).1 + 1)⟩ : Fin N) = n :=
      Fin.ext (appA1CorrectedIndex_stateIdx n).1
    rw [hn]
  · have hn1 : ¬ (1 ≤ (iStateIdx n).1 + 1 ∧ (iStateIdx n).1 + 1 ≤ N) := by
      simp only [iStateIdx_val]; omega
    have hn2 : ¬ (N + 1 ≤ (iStateIdx n).1 + 1 ∧ (iStateIdx n).1 + 1 ≤ 2 * N) := by
      simp only [iStateIdx_val]; omega
    have hj3 : 2 * N + 1 ≤ (iStateIdx n).1 + 1 ∧ (iStateIdx n).1 + 1 ≤ 3 * N := by
      simp only [iStateIdx_val]; omega
    dsimp only [appA1RepairedDrift]
    rw [dite_eq_right hn1, dite_eq_right hn2, dite_eq_left hj3, seirDrift_iStateIdx]
    have hn : (⟨appA1CorrectedIndex N ((iStateIdx n).1 + 1) - 1,
        appA1CorrectedIndex_sub_one_lt (by omega) ((iStateIdx n).1 + 1)⟩ : Fin N) = n :=
      Fin.ext (appA1CorrectedIndex_stateIdx n).2
    rw [hn]

end Papers.arxiv_2012_06745

end
end
