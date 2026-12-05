module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bolin Gao, Lacra Pavel, "Continuous-Time
   Convergence Rates in Potential and Monotone Games", arXiv:2011.10682v3,
   https://arxiv.org/abs/2011.10682, DOI: https://doi.org/10.1137/20m1381873. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_10682.MirrorDescentRates

import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Discounted Mirror Descent Dynamics, Perturbed Equilibria, and Convergence Rates

Continuous-time Discounted Mirror Descent (DMD) on `GameTheory.piLpStrategySet Ω` in `PiLp 2 E`
from Section 4.2 of Gao and Pavel (`arXiv:2011.10682v3`), with perturbed-game equilibria,
hypomonotonicity shift, Remark 4.11 accelerated rates, and the Note 2 DMD counterexample.

## Main declarations

- `perturbedPayoff`, `IsDMDFixedPt`, `IsDMDSolution`, `dmdSolution`: DMD ODE and fixed points.
- `isDMDFixedPt_iff_isNashEquilibriumOn_perturbed`, `exists_isDMDFixedPt`,
  `exists_subseq_tendsto_isDMDFixedPt`, `tendsto_isDMDFixedPt_nhdsGT_zero`,
  `eq_of_isDMDFixedPt_of_isRelHypoMonotoneGameOn`,
  `existsUnique_isDMDFixedPt_of_isRelHypoMonotoneGameOn_of_isSteepRegularizerOn`: Lemma 4.8,
  Proposition 4.9, and perturbed-equilibrium existence/uniqueness.
- `dmd_dual_rate_of_nonneg_hypo`, `dmd_bregman_rate_of_nonneg_hypo_le_dual`,
  `dmd_rate_norm_sq_of_nonneg_hypo`, `dmd_tendsto_of_nonneg_hypo`,
  `dmd_rate_bregman_of_mem_intrinsicInterior`, `dmd_rate_norm_sq_of_mem_intrinsicInterior`,
  `dmd_tendsto_of_mem_intrinsicInterior`, `dmd_rate_bregman_of_isSteepRegularizerOn`,
  `dmd_rate_norm_sq_of_isSteepRegularizerOn`, `dmd_tendsto_of_isSteepRegularizerOn`,
  `dmd_rate_exponent_gt_md_rate_exponent`: Corollary 4.10 and Remark 4.11 rates.
- `erratum_dmd_nonsteep_boundary_counterexample`: Formalization Note 2 counterexample.

## Source correspondence

Anchored to `Continuous_Time_Rates_In_Potential_Monotone_Game.tex`:
Equations (3.3), (DMD), and (4.6); Lemma 4.8; Equation (4.7); Proposition 4.9; Corollary 4.10.

## Formalization notes

- **Formalization Note 2 (non-steep DMD Lyapunov identification)**: Identifying
  `D_{ψ_ε^⋆}(z, z^⋆)` with `(ε / γ) D_h(x^⋆, x)` fails on `∂Ω`
  (`erratum_dmd_nonsteep_boundary_counterexample`, `[-1, 1]`). For `0 ≤ μ < ε`,
  `dmd_dual_rate_of_nonneg_hypo`, `dmd_rate_norm_sq_of_nonneg_hypo`, and
  `dmd_tendsto_of_nonneg_hypo` hold without interiority.
- **Lemma 4.8 (`ε → 0⁺` limit qualification)**: Under standing continuity and compactness
  alone, DMD fixed points converge subsequentially along `εₖ → 0⁺` to Nash equilibria
  (`exists_subseq_tendsto_isDMDFixedPt`); full net convergence
  `Tendsto xBar (𝓝[>] 0) (𝓝 xStar)` holds when the Nash equilibrium `xStar` is unique
  (`tendsto_isDMDFixedPt_nhdsGT_zero`,
  `tendsto_isDMDFixedPt_nhdsGT_zero_of_isStrictlyMonotoneGameOn`).
-/

@[expose] public section

namespace Papers.arxiv_2011_10682

open Filter GameTheory Set
open scoped Topology NNReal

/-! ### Section 4.2a: Perturbed Payoffs, Fixed Points, and DMD Global ODE -/

section PerturbedFixedPtDefs

variable {ι : Type*} {E : ι → Type*}

/-- Perturbed payoff `u p x - ε * ϑ p (x p)` for Discounted Mirror Descent. -/
def perturbedPayoff (ε : ℝ) (ϑ : ∀ p, E p → ℝ) (u : ι → (∀ j, E j) → ℝ)
    (p : ι) (x : ∀ j, E j) : ℝ := u p x - ε * ϑ p (x p)

/-- Definitional equality for `Papers.arxiv_2011_10682.perturbedPayoff`. -/
theorem perturbedPayoff_def (ε : ℝ) (ϑ : ∀ p, E p → ℝ) (u : ι → (∀ j, E j) → ℝ) :
    perturbedPayoff ε ϑ u = fun p x ↦ u p x - ε * ϑ p (x p) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2011_10682.perturbedPayoff`. -/
@[simp, grind =]
theorem perturbedPayoff_apply (ε : ℝ) (ϑ : ∀ p, E p → ℝ)
    (u : ι → (∀ j, E j) → ℝ) (p : ι) (x : ∀ j, E j) :
    perturbedPayoff ε ϑ u p x = u p x - ε * ϑ p (x p) := rfl

section FixedPt

variable [∀ p, NormedAddCommGroup (E p)] [∀ p, InnerProductSpace ℝ (E p)]

/-- Fixed-point rest condition `xBar = productMirrorMap Ω ε ϑ (U xBar)` for DMD. -/
def IsDMDFixedPt (Ω : ∀ p, Set (E p)) (ε : ℝ) (ϑ : ∀ p, E p → ℝ)
    (U : PiLp 2 E → PiLp 2 E) (xBar : PiLp 2 E) : Prop := xBar = productMirrorMap Ω ε ϑ (U xBar)

/-- Definitional equality for `Papers.arxiv_2011_10682.IsDMDFixedPt`. -/
theorem isDMDFixedPt_def (Ω : ∀ p, Set (E p)) (ε : ℝ) (ϑ : ∀ p, E p → ℝ)
    (U : PiLp 2 E → PiLp 2 E) (xBar : PiLp 2 E) :
    IsDMDFixedPt Ω ε ϑ U xBar = (xBar = productMirrorMap Ω ε ϑ (U xBar)) := rfl

/-- Logical characterization of `Papers.arxiv_2011_10682.IsDMDFixedPt`. -/
@[simp, grind =]
theorem isDMDFixedPt_iff {Ω : ∀ p, Set (E p)} {ε : ℝ} {ϑ : ∀ p, E p → ℝ}
    {U : PiLp 2 E → PiLp 2 E} {xBar : PiLp 2 E} :
    IsDMDFixedPt Ω ε ϑ U xBar ↔ xBar = productMirrorMap Ω ε ϑ (U xBar) := Iff.rfl

end FixedPt

end PerturbedFixedPtDefs

section DiscountedMirrorDescentDefs

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ p, NormedAddCommGroup (E p)] [∀ p, InnerProductSpace ℝ (E p)]
  (Ω : ∀ p, Set (E p)) (ε γ : ℝ) (ϑ : ∀ p, E p → ℝ) (U : PiLp 2 E → PiLp 2 E)

/-- Continuous-time Discounted Mirror Descent (DMD) ODE in stacked dual coordinates:
`z'(t) = γ • (-z t + U (productMirrorMap Ω ε ϑ (z t)))`. -/
def IsDMDSolution (z : ℝ → PiLp 2 E) : Prop :=
  ∀ t, HasDerivAt z (γ • (-z t + U (productMirrorMap Ω ε ϑ (z t)))) t

/-- Definitional equality for `Papers.arxiv_2011_10682.IsDMDSolution`. -/
theorem isDMDSolution_def (z : ℝ → PiLp 2 E) : IsDMDSolution Ω ε γ ϑ U z =
    (∀ t, HasDerivAt z (γ • (-z t + U (productMirrorMap Ω ε ϑ (z t)))) t) := rfl

/-- Logical characterization of `Papers.arxiv_2011_10682.IsDMDSolution`. -/
@[simp, grind =]
theorem isDMDSolution_iff {z : ℝ → PiLp 2 E} : IsDMDSolution Ω ε γ ϑ U z ↔
    ∀ t, HasDerivAt z (γ • (-z t + U (productMirrorMap Ω ε ϑ (z t)))) t := Iff.rfl

/-- Coordinatewise player characterization of `Papers.arxiv_2011_10682.IsDMDSolution`. -/
theorem isDMDSolution_iff_forall {z : ℝ → PiLp 2 E} : IsDMDSolution Ω ε γ ϑ U z ↔
    ∀ t p, HasDerivAt (fun s ↦ z s p)
      (γ • (-(z t p) + U (productMirrorMap Ω ε ϑ (z t)) p)) t := by
  rw [isDMDSolution_iff]; refine forall_congr' fun t ↦ ⟨fun hz p ↦ ?_, fun h ↦ ?_⟩
  · simpa only [Function.comp_def, PiLp.proj_apply, PiLp.smul_apply, PiLp.add_apply,
      PiLp.neg_apply] using (PiLp.proj 2 E p).hasFDerivAt.comp_hasDerivAt t hz
  · let L : (∀ p, E p) →L[ℝ] PiLp 2 E :=
      (PiLp.continuousLinearEquiv 2 ℝ E).symm.toContinuousLinearMap
    convert L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mpr h) using 1
    · ext x p; rfl
    · ext p; rfl

/-- Lipschitz bound for the Discounted Mirror Descent vector field. -/
theorem lipschitzWith_dmdField {Ω : ∀ p, Set (E p)} {ρ ε γ : ℝ} {ϑ : ∀ p, E p → ℝ}
    {U : PiLp 2 E → PiLp 2 E} {K : ℝ≥0} (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p))
    (hρ : 0 < ρ) (hε : 0 < ε) (hU : LipschitzWith K U) :
    LipschitzWith (‖γ‖₊ * (1 + K * Real.toNNReal (ε * ρ)⁻¹))
      (fun z ↦ γ • (-z + U (productMirrorMap Ω ε ϑ z))) := by
  have hcomp : LipschitzWith (1 + K * Real.toNNReal (ε * ρ)⁻¹)
      (fun z ↦ -z + U (productMirrorMap Ω ε ϑ z)) :=
    LipschitzWith.id.neg.add (hU.comp (lipschitzWith_productMirrorMap hϑ hρ hε))
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul]
  have hc := hcomp.dist_le_mul x y; rw [dist_eq_norm, dist_eq_norm] at hc
  simpa only [NNReal.coe_mul, coe_nnNorm, mul_assoc] using
    mul_le_mul_of_nonneg_left hc (norm_nonneg γ)

end DiscountedMirrorDescentDefs

section DiscountedMirrorDescentGlobalODE

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ p, NormedAddCommGroup (E p)] [∀ p, InnerProductSpace ℝ (E p)] [∀ p, CompleteSpace (E p)]
  {Ω : ∀ p, Set (E p)} {ρ ε γ : ℝ} {ϑ : ∀ p, E p → ℝ} {U : PiLp 2 E → PiLp 2 E} {K : ℝ≥0}

/-- Closed-form integrating-factor representation of any `IsDMDSolution`. -/
theorem isDMDSolution_eq_integral (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p))
    (hρ : 0 < ρ) (hε : 0 < ε) (hU_cont : ContinuousOn U (piLpStrategySet Ω))
    {z : ℝ → PiLp 2 E} (hz : IsDMDSolution Ω ε γ ϑ U z) (t : ℝ) :
    z t = Real.exp (-(γ * t)) • z 0 + γ • ∫ τ in (0 : ℝ)..t,
        Real.exp (-(γ * (t - τ))) • U (productMirrorMap Ω ε ϑ (z τ)) := by
  have hg_deriv : ∀ τ : ℝ, HasDerivAt (fun s ↦ Real.exp (γ * s) • z s)
      (γ • (Real.exp (γ * τ) • U (productMirrorMap Ω ε ϑ (z τ)))) τ := fun τ ↦ by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (γ * s)) (γ * Real.exp (γ * τ)) τ := by
      simpa only [Function.comp_def, mul_comm] using (Real.hasDerivAt_exp (γ * τ)).comp τ
        (by simpa only [mul_one] using (hasDerivAt_id' τ).const_mul γ)
    convert hexp.smul (hz τ) using 1
    simp only [smul_add, smul_neg, smul_smul, mul_comm (Real.exp (γ * τ)) γ]; abel
  have hU_comp : Continuous fun τ ↦ U (productMirrorMap Ω ε ϑ (z τ)) :=
    hU_cont.comp_continuous ((continuous_productMirrorMap hϑ hρ hε).comp
      (continuous_iff_continuousAt.mpr fun τ ↦ (hz τ).continuousAt))
      fun τ ↦ productMirrorMap_mem hϑ hε (z τ)
  have hint : Continuous fun τ ↦ γ • (Real.exp (γ * τ) • U (productMirrorMap Ω ε ϑ (z τ))) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id')).smul hU_comp).const_smul γ
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ _ ↦ hg_deriv τ) (hint.intervalIntegrable 0 t)
  simp only [mul_zero, Real.exp_zero, one_smul] at hftc
  have hmul := congrArg (fun v : PiLp 2 E ↦ Real.exp (-(γ * t)) • v) hftc
  have hlhs : Real.exp (-(γ * t)) •
      ∫ τ in (0 : ℝ)..t, γ • (Real.exp (γ * τ) • U (productMirrorMap Ω ε ϑ (z τ))) =
      γ • ∫ τ in (0 : ℝ)..t, Real.exp (-(γ * (t - τ))) • U (productMirrorMap Ω ε ϑ (z τ)) := by
    rw [← intervalIntegral.integral_smul, ← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [smul_smul, smul_smul, mul_right_comm (Real.exp _) γ, ← Real.exp_add,
      show -(γ * t) + γ * τ = -(γ * (t - τ)) by ring, ← smul_smul, smul_comm (Real.exp _) γ]
  rw [hlhs, smul_sub, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul] at hmul
  exact eq_add_of_sub_eq' hmul.symm

/-- Global unique solution of Discounted Mirror Descent starting at `z₀ : PiLp 2 E`. -/
noncomputable def dmdSolution (Ω : ∀ p, Set (E p)) (ε γ : ℝ) (ϑ : ∀ p, E p → ℝ)
    (U : PiLp 2 E → PiLp 2 E) {ρ : ℝ} {K : ℝ≥0}
    (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p)) (hρ : 0 < ρ) (hε : 0 < ε)
    (hU : LipschitzWith K U) (z₀ : PiLp 2 E) : ℝ → PiLp 2 E :=
  ODE.globalSolution (fun z ↦ γ • (-z + U (productMirrorMap Ω ε ϑ z)))
    (lipschitzWith_dmdField hϑ hρ hε hU) z₀

/-- Definitional equality for `Papers.arxiv_2011_10682.dmdSolution`. -/
theorem dmdSolution_def (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p)) (hρ : 0 < ρ)
    (hε : 0 < ε) (hU : LipschitzWith K U) (z₀ : PiLp 2 E) :
    dmdSolution Ω ε γ ϑ U hϑ hρ hε hU z₀ = ODE.globalSolution
      (fun z ↦ γ • (-z + U (productMirrorMap Ω ε ϑ z)))
      (lipschitzWith_dmdField hϑ hρ hε hU) z₀ := rfl

/-- Initial value of `Papers.arxiv_2011_10682.dmdSolution` at `t = 0`. -/
@[simp]
theorem dmdSolution_zero (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p)) (hρ : 0 < ρ)
    (hε : 0 < ε) (hU : LipschitzWith K U) (z₀ : PiLp 2 E) :
    dmdSolution Ω ε γ ϑ U hϑ hρ hε hU z₀ 0 = z₀ := by
  rw [dmdSolution_def, ODE.globalSolution_zero]

/-- `Papers.arxiv_2011_10682.dmdSolution` solves the Discounted Mirror Descent ODE. -/
theorem isDMDSolution_dmdSolution (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p)) (hρ : 0 < ρ)
    (hε : 0 < ε) (hU : LipschitzWith K U) (z₀ : PiLp 2 E) :
    IsDMDSolution Ω ε γ ϑ U (dmdSolution Ω ε γ ϑ U hϑ hρ hε hU z₀) := by
  rw [dmdSolution_def, isDMDSolution_iff]; exact ODE.hasDerivAt_globalSolution _ _ z₀

/-- Global ODE uniqueness for DMD. -/
theorem eq_dmdSolution (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p)) (hρ : 0 < ρ)
    (hε : 0 < ε) (hU : LipschitzWith K U) {z : ℝ → PiLp 2 E} (hz : IsDMDSolution Ω ε γ ϑ U z) :
    z = dmdSolution Ω ε γ ϑ U hϑ hρ hε hU (z 0) := by
  rw [dmdSolution_def]; exact ODE.eq_globalSolution _ (lipschitzWith_dmdField hϑ hρ hε hU) hz

/-- Integral formula for `Papers.arxiv_2011_10682.dmdSolution`. -/
theorem dmdSolution_eq_integral (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p)) (hρ : 0 < ρ)
    (hε : 0 < ε) (hU : LipschitzWith K U) (z₀ : PiLp 2 E) (t : ℝ) :
    dmdSolution Ω ε γ ϑ U hϑ hρ hε hU z₀ t = Real.exp (-(γ * t)) • z₀ +
        γ • ∫ τ in (0 : ℝ)..t, Real.exp (-(γ * (t - τ))) •
          U (productMirrorMap Ω ε ϑ (dmdSolution Ω ε γ ϑ U hϑ hρ hε hU z₀ τ)) := by
  simpa only [dmdSolution_zero] using
    isDMDSolution_eq_integral hϑ hρ hε hU.continuous.continuousOn
      (isDMDSolution_dmdSolution hϑ hρ hε hU z₀) t

end DiscountedMirrorDescentGlobalODE

/-! ### Section 4.2b: Perturbed Nash Equilibria and Zero-Regularization Limits (Lemma 4.8) -/

section PerturbedEquilibriaAndLemmaEquilibria

variable {ι : Type*} {E : ι → Type*}
  [∀ p, NormedAddCommGroup (E p)] [∀ p, InnerProductSpace ℝ (E p)]
  {Ω : ∀ p, Set (E p)} {ρ ε : ℝ} {ϑ : ∀ p, E p → ℝ} {U : PiLp 2 E → PiLp 2 E}

private lemma sub_le_inner_gradient_of_concaveOn
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {C : Set F} {f : F → ℝ} {x y : F}
    (hconc : ConcaveOn ℝ C f) (hx : x ∈ C) (hy : y ∈ C) (hdiff : DifferentiableAt ℝ f x) :
    f y - f x ≤ inner ℝ (gradient f x) (y - x) := by
  have hb := bregmanDivergence_nonneg_of_convexOn hconc.neg hy hx hdiff.neg
  have hfn : (-f : F → ℝ) = fun z ↦ -f z := rfl
  rw [hfn, bregmanDivergence_neg, bregmanDivergence_eq_inner_gradient hdiff y] at hb; linarith

/-- Perturbed-game equilibrium equivalence: `xBar` is a DMD fixed point
`xBar = productMirrorMap Ω ε ϑ (gamePseudogradient u xBar)` iff `WithLp.ofLp xBar` is a pure
Nash equilibrium of `perturbedPayoff ε ϑ u`. -/
theorem isDMDFixedPt_iff_isNashEquilibriumOn_perturbed [DecidableEq ι]
    [∀ p, CompleteSpace (E p)] {u : ι → (∀ j, E j) → ℝ}
    (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p)) (hε : 0 < ε)
    (hconc : ∀ i, ∀ x ∈ piLpStrategySet Ω,
      ConcaveOn ℝ (Ω i) (fun y ↦ u i (Function.update (WithLp.ofLp x) i y)))
    (hdiff : ∀ i, ∀ x ∈ piLpStrategySet Ω,
      DifferentiableAt ℝ (fun y ↦ u i (Function.update (WithLp.ofLp x) i y)) (x i))
    {xBar : PiLp 2 E} : IsDMDFixedPt Ω ε ϑ (gamePseudogradient u) xBar ↔
      IsNashEquilibriumOn Ω (perturbedPayoff ε ϑ u) (WithLp.ofLp xBar) := by
  rw [isDMDFixedPt_iff, isNashEquilibriumOn_iff]; refine ⟨fun hfix ↦ ?_, fun ⟨hxBar, hne⟩ ↦ ?_⟩
  · have hxBar_mem : xBar ∈ piLpStrategySet Ω := hfix ▸ productMirrorMap_mem hϑ hε _
    refine ⟨fun p ↦ mem_piLpStrategySet_iff.mp hxBar_mem p, fun p y hy ↦ ?_⟩
    have hmax := isMaxOn_mirrorMap (hϑ p) hε (gamePseudogradient u xBar p) hy
    have heq_p : mirrorMap (Ω p) ε (ϑ p) (gamePseudogradient u xBar p) = xBar p := by
      simpa only [productMirrorMap_apply] using congrArg (fun w : PiLp 2 E ↦ w p) hfix.symm
    rw [heq_p] at hmax
    have hgrad_le := sub_le_inner_gradient_of_concaveOn (hconc p xBar hxBar_mem)
      (mem_piLpStrategySet_iff.mp hxBar_mem p) hy (hdiff p xBar hxBar_mem)
    rw [Function.update_eq_self, inner_sub_right, ← gamePseudogradient_apply u xBar p] at hgrad_le
    change inner ℝ y (gamePseudogradient u xBar p) - ε * ϑ p y ≤
      inner ℝ (xBar p) (gamePseudogradient u xBar p) - ε * ϑ p (xBar p) at hmax
    rw [real_inner_comm ((gamePseudogradient u xBar).ofLp p) y,
      real_inner_comm ((gamePseudogradient u xBar).ofLp p) (xBar p)] at hmax
    simp only [perturbedPayoff_apply, Function.update_self]; linarith
  · have hxBar_mem : xBar ∈ piLpStrategySet Ω := mem_piLpStrategySet_iff.mpr hxBar
    ext p; rw [productMirrorMap_apply]
    refine ((mirrorMap_eq_iff (hϑ p) hε).mpr ⟨hxBar p, fun y hy ↦ ?_⟩).symm
    let g : E p → ℝ := fun w ↦ u p (Function.update (WithLp.ofLp xBar) p w)
    let φ : ℝ → ℝ := fun t ↦ g (xBar p + t • (y - xBar p))
    have hpath : HasDerivAt (fun t : ℝ ↦ xBar p + t • (y - xBar p)) (y - xBar p) 0 := by
      simpa only [one_smul] using
        ((hasDerivAt_id' (0 : ℝ)).smul_const (y - xBar p)).const_add (xBar p)
    have hderiv_φ : HasDerivAt φ (inner ℝ (gamePseudogradient u xBar p) (y - xBar p)) 0 := by
      have hf0 : HasFDerivAt g (InnerProductSpace.toDual ℝ (E p) (gamePseudogradient u xBar p))
          (xBar p + (0 : ℝ) • (y - xBar p)) := by
        simpa only [zero_smul, add_zero, gamePseudogradient_apply] using
          (hdiff p xBar hxBar_mem).hasGradientAt.hasFDerivAt
      refine (hf0.comp_hasDerivAt (0 : ℝ) hpath).congr_deriv ?_
      simp only [InnerProductSpace.toDual_apply_apply]
    have hbound : inner ℝ (gamePseudogradient u xBar p) (y - xBar p) ≤
        ε * (ϑ p y - ϑ p (xBar p)) := by
      refine le_of_tendsto
        ((hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi).mp hderiv_φ.hasDerivWithinAt) ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hconv_pt : xBar p + t • (y - xBar p) = (1 - t) • xBar p + t • y := by module
      have hopt := hne p (xBar p + t • (y - xBar p))
        (hconv_pt ▸ (hϑ p).convex (hxBar p) hy (sub_nonneg.mpr ht.2.le) ht.1.le
          (sub_add_cancel 1 t))
      simp only [perturbedPayoff_apply, Function.update_self] at hopt
      have hϑ_conv : ϑ p (xBar p + t • (y - xBar p)) ≤ (1 - t) * ϑ p (xBar p) + t * ϑ p y := by
        rw [hconv_pt]; simpa only [smul_eq_mul] using
          (hϑ p).convexOn.2 (hxBar p) hy (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
      have hφ0 : φ 0 = u p (WithLp.ofLp xBar) := by
        simp only [φ, g, zero_smul, add_zero]; rw [Function.update_eq_self]
      simp only [slope_def_field, hφ0, sub_zero]; rw [div_le_iff₀ ht.1]
      have hm := mul_le_mul_of_nonneg_left hϑ_conv hε.le; dsimp only [φ, g]; linarith
    change inner ℝ y (gamePseudogradient u xBar p) - ε * ϑ p y ≤
      inner ℝ (xBar p) (gamePseudogradient u xBar p) - ε * ϑ p (xBar p)
    rw [inner_sub_right] at hbound; rw [real_inner_comm ((gamePseudogradient u xBar).ofLp p) y,
      real_inner_comm ((gamePseudogradient u xBar).ofLp p) (xBar p)]; linarith

/-- Brouwer fixed-point existence of a DMD fixed point on compact convex strategy products in
finite dimensions. -/
theorem exists_isDMDFixedPt [Finite ι] [∀ p, FiniteDimensional ℝ (E p)]
    (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p)) (hρ : 0 < ρ) (hε : 0 < ε)
    (hU : ContinuousOn U (piLpStrategySet Ω)) :
    ∃ xBar, xBar ∈ piLpStrategySet Ω ∧ IsDMDFixedPt Ω ε ϑ U xBar := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let F : PiLp 2 E → PiLp 2 E := fun x ↦ productMirrorMap Ω ε ϑ (U x)
  have hmaps : Set.MapsTo F (piLpStrategySet Ω) (piLpStrategySet Ω) :=
    fun x _ ↦ productMirrorMap_mem hϑ hε (U x)
  obtain ⟨xBar, hxBar⟩ := TauCeti.brouwerFixedPoint_compactConvex
    (isCompact_piLpStrategySet fun p ↦ (hϑ p).isCompact)
    (convex_piLpStrategySet fun p ↦ (hϑ p).convex)
    (nonempty_piLpStrategySet fun p ↦ (hϑ p).nonempty)
    ⟨hmaps.restrict F (piLpStrategySet Ω) (piLpStrategySet Ω),
      ((continuous_productMirrorMap hϑ hρ hε).comp_continuousOn hU).mapsToRestrict hmaps⟩
  exact ⟨xBar.1, xBar.2, (congrArg Subtype.val hxBar).symm⟩

private lemma exists_forall_le_productRegularizer (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p)) :
    ∃ m : ι → ℝ, ∀ p, ∀ x ∈ Ω p, m p ≤ ϑ p x := by
  choose x0 _ hx0_min using fun p ↦
    (hϑ p).lowerSemicontinuousOn.exists_isMinOn (hϑ p).nonempty (hϑ p).isCompact
  exact ⟨fun p ↦ ϑ p (x0 p), fun p x hx ↦ hx0_min p hx⟩

section AsymptoticEquilibria

variable [Fintype ι]

private lemma inner_sub_le_of_isDMDFixedPt_min
    (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p)) {m : ι → ℝ} (hm : ∀ p, ∀ x ∈ Ω p, m p ≤ ϑ p x)
    (hε : 0 < ε) {xBar : PiLp 2 E} (hfix : IsDMDFixedPt Ω ε ϑ U xBar)
    {y : PiLp 2 E} (hy : y ∈ piLpStrategySet Ω) :
    inner ℝ (y - xBar) (U xBar) ≤ ε * ∑ p, (ϑ p (y p) - m p) := by
  have hxBar_mem : xBar ∈ piLpStrategySet Ω := hfix ▸ productMirrorMap_mem hϑ hε _
  have hsum := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) ↦ show
      inner ℝ (y p - xBar p) (U xBar p) ≤ ε * (ϑ p (y p) - m p) from by
    have hmax := isMaxOn_mirrorMap (hϑ p) hε (U xBar p) (mem_piLpStrategySet_iff.mp hy p)
    have heq_p : mirrorMap (Ω p) ε (ϑ p) (U xBar p) = xBar p := by
      simpa only [productMirrorMap_apply] using congrArg (fun w : PiLp 2 E ↦ w p) hfix.symm
    rw [heq_p] at hmax
    have hm_le := mul_le_mul_of_nonneg_left
      (hm p (xBar p) (mem_piLpStrategySet_iff.mp hxBar_mem p)) hε.le
    rw [inner_sub_left]; change inner ℝ (y p) (U xBar p) - ε * ϑ p (y p) ≤
      inner ℝ (xBar p) (U xBar p) - ε * ϑ p (xBar p) at hmax; linarith
  rw [← Finset.mul_sum] at hsum; simpa only [PiLp.inner_apply, PiLp.sub_apply] using hsum

private lemma isVariationalInequalitySol_neg_of_tendsto_isDMDFixedPt
    (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p)) (hU : ContinuousOn U (piLpStrategySet Ω))
    {α : Type*} {l : Filter α} [NeBot l] {ε : α → ℝ} {xBar : α → PiLp 2 E}
    (hε_lim : Tendsto ε l (𝓝[>] 0)) (hfix : ∀ᶠ a in l, IsDMDFixedPt Ω (ε a) ϑ U (xBar a))
    {xStar : PiLp 2 E} (hx_lim : Tendsto xBar l (𝓝 xStar)) :
    IsVariationalInequalitySol (piLpStrategySet Ω) (-U) xStar := by
  have hmem : ∀ᶠ a in l, xBar a ∈ piLpStrategySet Ω := by
    filter_upwards [hε_lim.eventually_mem self_mem_nhdsWithin, hfix] with a hpos ha
    exact ha ▸ productMirrorMap_mem hϑ hpos _
  have hxStar_mem : xStar ∈ piLpStrategySet Ω :=
    (isClosed_piLpStrategySet fun p ↦ (hϑ p).isCompact.isClosed).mem_of_tendsto hx_lim hmem
  refine ⟨hxStar_mem, fun y hy ↦ ?_⟩; obtain ⟨m, hm⟩ := exists_forall_le_productRegularizer hϑ
  have hle : ∀ᶠ a in l, inner ℝ (y - xBar a) (U (xBar a)) ≤ ε a * ∑ p, (ϑ p (y p) - m p) := by
    filter_upwards [hε_lim.eventually_mem self_mem_nhdsWithin, hfix] with a hpos ha
    exact inner_sub_le_of_isDMDFixedPt_min hϑ hm hpos ha hy
  have hlim_le := le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub hx_lim).inner
      ((hU xStar hxStar_mem).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hx_lim, hmem⟩)))
    (by simpa only [zero_mul] using (hε_lim.mono_right nhdsWithin_le_nhds).mul_const _) hle
  simpa only [Pi.neg_apply, inner_neg_left, real_inner_comm, neg_nonneg] using hlim_le

/-- Subsequential convergence of DMD fixed points to a variational-inequality solution as
`ε → 0⁺`. -/
theorem exists_subseq_tendsto_isDMDFixedPt
    (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p))
    (hU : ContinuousOn U (piLpStrategySet Ω)) {xBar : ℝ → PiLp 2 E}
    (hxBar : ∀ᶠ ε in 𝓝[>] 0, IsDMDFixedPt Ω ε ϑ U (xBar ε))
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝[>] 0)) :
    ∃ xStar ∈ piLpStrategySet Ω, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k ↦ xBar (ε (φ k))) atTop (𝓝 xStar) ∧
      IsVariationalInequalitySol (piLpStrategySet Ω) (-U) xStar := by
  have hev_mem : ∀ᶠ k in atTop, xBar (ε k) ∈ piLpStrategySet Ω := by
    filter_upwards [hε.eventually_mem self_mem_nhdsWithin, hε.eventually hxBar] with k hpos hk
    exact hk ▸ productMirrorMap_mem hϑ hpos _
  rw [eventually_atTop] at hev_mem; obtain ⟨k₀, hk₀⟩ := hev_mem
  obtain ⟨xStar, hxStar_mem, ψ, hψ_mono, hψ_lim⟩ :=
    (isCompact_piLpStrategySet fun p ↦ (hϑ p).isCompact).tendsto_subseq
      (x := fun m ↦ xBar (ε (m + k₀))) fun m ↦ hk₀ (m + k₀) (Nat.le_add_left k₀ m)
  let φ : ℕ → ℕ := fun m ↦ ψ m + k₀
  have hφ_mono : StrictMono φ := fun a b hab ↦ Nat.add_lt_add_right (hψ_mono hab) k₀
  have hεφ : Tendsto (fun m ↦ ε (φ m)) atTop (𝓝[>] 0) := hε.comp hφ_mono.tendsto_atTop
  exact ⟨xStar, hxStar_mem, φ, hφ_mono, hψ_lim,
    isVariationalInequalitySol_neg_of_tendsto_isDMDFixedPt hϑ hU hεφ (hεφ.eventually hxBar) hψ_lim⟩

/-- Convergence of DMD fixed points to the unique variational-inequality solution as `ε → 0⁺`. -/
theorem tendsto_isDMDFixedPt_nhdsGT_zero
    (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p))
    (hU : ContinuousOn U (piLpStrategySet Ω)) {xBar : ℝ → PiLp 2 E}
    (hxBar : ∀ᶠ ε in 𝓝[>] 0, IsDMDFixedPt Ω ε ϑ U (xBar ε)) {xStar : PiLp 2 E}
    (huniq : ∀ x, IsVariationalInequalitySol (piLpStrategySet Ω) (-U) x → x = xStar) :
    Tendsto xBar (𝓝[>] 0) (𝓝 xStar) := by
  have hmem : ∀ᶠ ε in 𝓝[>] 0, xBar ε ∈ piLpStrategySet Ω := by
    filter_upwards [self_mem_nhdsWithin, hxBar] with ε hpos hfix
    exact hfix ▸ productMirrorMap_mem hϑ hpos _
  refine (isCompact_piLpStrategySet fun p ↦ (hϑ p).isCompact).tendsto_nhds_of_unique_mapClusterPt
    hmem fun x _ hx_cl ↦ ?_
  let l' : Filter ℝ := Filter.comap xBar (𝓝 x) ⊓ 𝓝[>] 0
  have : l'.NeBot := by
    refine Filter.inf_neBot_iff.mpr fun s hs t ht ↦ ?_
    rcases Filter.mem_comap.mp hs with ⟨u, hu, hus⟩
    obtain ⟨a, hau, hat⟩ := ((mapClusterPt_iff_frequently.mp hx_cl u hu).and_eventually
      (eventually_mem_set.mpr ht)).exists
    exact ⟨a, hus hau, hat⟩
  exact huniq x (isVariationalInequalitySol_neg_of_tendsto_isDMDFixedPt hϑ hU
    (tendsto_id.mono_right inf_le_right) (hxBar.filter_mono inf_le_right)
    (tendsto_comap.mono_left inf_le_left))

/-- Smooth strictly-monotone game version of `tendsto_isDMDFixedPt_nhdsGT_zero`. -/
theorem tendsto_isDMDFixedPt_nhdsGT_zero_of_isStrictlyMonotoneGameOn [DecidableEq ι]
    [∀ p, CompleteSpace (E p)] {u : ι → (∀ j, E j) → ℝ}
    (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p))
    (hconc : ∀ i, ∀ x ∈ piLpStrategySet Ω,
      ConcaveOn ℝ (Ω i) (fun y ↦ u i (Function.update (WithLp.ofLp x) i y)))
    (hdiff : ∀ i, ∀ x ∈ piLpStrategySet Ω,
      DifferentiableAt ℝ (fun y ↦ u i (Function.update (WithLp.ofLp x) i y)) (x i))
    (hU : ContinuousOn (gamePseudogradient u) (piLpStrategySet Ω))
    (hstrict : IsStrictlyMonotoneGameOn (piLpStrategySet Ω) (gamePseudogradient u))
    {xBar : ℝ → PiLp 2 E}
    (hxBar : ∀ᶠ ε in 𝓝[>] 0, IsDMDFixedPt Ω ε ϑ (gamePseudogradient u) (xBar ε))
    {xStar : PiLp 2 E} (hxStar : IsNashEquilibriumOn Ω u (WithLp.ofLp xStar)) :
    Tendsto xBar (𝓝[>] 0) (𝓝 xStar) := by
  refine tendsto_isDMDFixedPt_nhdsGT_zero hϑ hU hxBar fun x hvi ↦ ?_
  have hx_ne := (isNashEquilibriumOn_iff_isVariationalInequalitySol_neg_gamePseudogradient
    hconc hdiff).mpr hvi
  exact eq_of_isNashEquilibriumOn_of_isStrictlyMonotoneGameOn hconc hdiff hstrict hx_ne hxStar

end AsymptoticEquilibria

end PerturbedEquilibriaAndLemmaEquilibria

/-! ### Section 4.2c: Hypomonotonicity Shift, Perturbed-NE Uniqueness, and DMD Rates -/

section PerturbedPseudogradientAndDMDRates

/-- Perturbation-shift bridge: subtracting `ε • gradient h` turns `μ`-relative hypomonotonicity
into `(ε - μ)`-relative strong monotonicity. -/
theorem IsRelHypoMonotoneGameOn.sub_smul_gradient_isRelStronglyMonotoneGameOn
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {D : Set F} {μ ε : ℝ} {h : F → ℝ} {U : F → F}
    (hU : IsRelHypoMonotoneGameOn D μ h U) (hμε : μ < ε) (hdiff : ∀ x ∈ D, DifferentiableAt ℝ h x) :
    IsRelStronglyMonotoneGameOn D (ε - μ) h (fun x ↦ U x - ε • gradient h x) := by
  refine ⟨sub_pos.mpr hμε, fun x hx y hy ↦ ?_⟩
  have hsymm : inner ℝ (gradient h x - gradient h y) (x - y) =
      bregmanDivergence h x y + bregmanDivergence h y x := by
    rw [real_inner_comm]
    exact (bregmanDivergence_add_symm_eq_inner_gradient (hdiff x hx) (hdiff y hy)).symm
  have hinner : inner ℝ ((U x - ε • gradient h x) - (U y - ε • gradient h y)) (x - y) =
      inner ℝ (U x - U y) (x - y) - ε * inner ℝ (gradient h x - gradient h y) (x - y) := by
    rw [show (U x - ε • gradient h x) - (U y - ε • gradient h y) =
        (U x - U y) - ε • (gradient h x - gradient h y) by rw [smul_sub]; abel,
      inner_sub_left, real_inner_smul_left]
  rw [hinner, hsymm]; linarith [hU x hx y hy]

section DMDComplete

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ p, NormedAddCommGroup (E p)] [∀ p, InnerProductSpace ℝ (E p)] [∀ p, CompleteSpace (E p)]
  {Ω : ∀ p, Set (E p)} {ρ ε γ μ η : ℝ} {ϑ : ∀ p, E p → ℝ}
  {D : Set (PiLp 2 E)} {U : PiLp 2 E → PiLp 2 E}

/-- Pseudo-gradient of the perturbed game `perturbedPayoff ε ϑ u`. -/
theorem gamePseudogradient_perturbedPayoff_eq [DecidableEq ι] {u : ι → (∀ j, E j) → ℝ}
    {x : PiLp 2 E}
    (hu_diff : ∀ p, DifferentiableAt ℝ (fun y ↦ u p (Function.update (WithLp.ofLp x) p y)) (x p))
    (hϑ_diff : ∀ p, DifferentiableAt ℝ (ϑ p) (x p)) :
    gamePseudogradient (perturbedPayoff ε ϑ u) x =
      gamePseudogradient u x - ε • gradient (productRegularizer ϑ) x := by
  ext p; rw [gamePseudogradient_apply, PiLp.sub_apply, PiLp.smul_apply, gamePseudogradient_apply,
    gradient_productRegularizer hϑ_diff, PiLp.toLp_apply]
  have hfun : (fun y ↦ perturbedPayoff ε ϑ u p (Function.update (WithLp.ofLp x) p y)) =
      fun y ↦ u p (Function.update (WithLp.ofLp x) p y) - ε • ϑ p y := by
    ext y; simp only [perturbedPayoff_apply, Function.update_self, smul_eq_mul]
  have hgrad : HasGradientAt (fun y ↦ u p (Function.update (WithLp.ofLp x) p y) - ε • ϑ p y)
      (gradient (fun y ↦ u p (Function.update (WithLp.ofLp x) p y)) (x p) -
        ε • gradient (ϑ p) (x p)) (x p) := by
    rw [hasGradientAt_iff_hasFDerivAt, map_sub, map_smul]
    exact (hu_diff p).hasGradientAt.hasFDerivAt.sub
      ((hϑ_diff p).hasGradientAt.hasFDerivAt.const_smul ε)
  rw [hfun, hgrad.gradient]

/-- Game pseudo-gradient monotonicity shift for `perturbedPayoff ε ϑ u`. -/
theorem IsRelHypoMonotoneGameOn.isRelStronglyMonotoneGameOn_perturbedPayoff [DecidableEq ι]
    {u : ι → (∀ j, E j) → ℝ}
    (hU : IsRelHypoMonotoneGameOn D μ (productRegularizer ϑ) (gamePseudogradient u)) (hμε : μ < ε)
    (hu_diff : ∀ x ∈ D, ∀ p,
      DifferentiableAt ℝ (fun y ↦ u p (Function.update (WithLp.ofLp x) p y)) (x p))
    (hϑ_diff : ∀ x ∈ D, ∀ p, DifferentiableAt ℝ (ϑ p) (x p)) :
    IsRelStronglyMonotoneGameOn D (ε - μ) (productRegularizer ϑ)
      (gamePseudogradient (perturbedPayoff ε ϑ u)) := by
  have hsub := hU.sub_smul_gradient_isRelStronglyMonotoneGameOn hμε
    fun x hx ↦ differentiableAt_productRegularizer (hϑ_diff x hx)
  refine ⟨hsub.1, fun x hx y hy ↦ ?_⟩
  rw [gamePseudogradient_perturbedPayoff_eq (hu_diff x hx) (hϑ_diff x hx),
    gamePseudogradient_perturbedPayoff_eq (hu_diff y hy) (hϑ_diff y hy)]
  exact hsub.2 x hx y hy

/-- Uniqueness of DMD fixed points in `D` when `U` is `μ`-relatively hypomonotone on `D` with
`μ < ε` and `ϑ` is Fréchet differentiable at both fixed points. -/
theorem eq_of_isDMDFixedPt_of_isRelHypoMonotoneGameOn
    (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p)) (hρ : 0 < ρ) (hε : 0 < ε) (hμε : μ < ε)
    (hrel : IsRelHypoMonotoneGameOn D μ (productRegularizer ϑ) U)
    {xBar₁ xBar₂ : PiLp 2 E} (hx₁_D : xBar₁ ∈ D) (hx₂_D : xBar₂ ∈ D)
    (hfix₁ : IsDMDFixedPt Ω ε ϑ U xBar₁) (hfix₂ : IsDMDFixedPt Ω ε ϑ U xBar₂)
    (hx₁_diff : ∀ p, DifferentiableAt ℝ (ϑ p) (xBar₁ p))
    (hx₂_diff : ∀ p, DifferentiableAt ℝ (ϑ p) (xBar₂ p)) :
    xBar₁ = xBar₂ := by
  have hreg := isMirrorRegularizerOn_productRegularizer hϑ hρ
  have hx₁_mem : xBar₁ ∈ piLpStrategySet Ω :=
    (isDMDFixedPt_iff.mp hfix₁) ▸ productMirrorMap_mem hϑ hε _
  have hx₂_mem : xBar₂ ∈ piLpStrategySet Ω :=
    (isDMDFixedPt_iff.mp hfix₂) ▸ productMirrorMap_mem hϑ hε _
  have hkkt₁ := (mirrorMap_eq_iff_kkt hreg hε hx₁_mem
    (differentiableAt_productRegularizer hx₁_diff)).mp
    (by rw [← productMirrorMap_eq_mirrorMap hϑ hρ hε (U xBar₁), ← isDMDFixedPt_iff.mp hfix₁])
    xBar₂ hx₂_mem
  have hkkt₂ := (mirrorMap_eq_iff_kkt hreg hε hx₂_mem
    (differentiableAt_productRegularizer hx₂_diff)).mp
    (by rw [← productMirrorMap_eq_mirrorMap hϑ hρ hε (U xBar₂), ← isDMDFixedPt_iff.mp hfix₂])
    xBar₁ hx₁_mem
  rw [show xBar₂ - xBar₁ = -(xBar₁ - xBar₂) by abel, inner_neg_right, inner_sub_left,
    real_inner_smul_left] at hkkt₁
  rw [inner_sub_left, real_inner_smul_left] at hkkt₂
  have hsymm : inner ℝ (gradient (productRegularizer ϑ) xBar₁ -
      gradient (productRegularizer ϑ) xBar₂) (xBar₁ - xBar₂) =
      bregmanDivergence (productRegularizer ϑ) xBar₁ xBar₂ +
      bregmanDivergence (productRegularizer ϑ) xBar₂ xBar₁ := by
    rw [real_inner_comm]
    exact (bregmanDivergence_add_symm_eq_inner_gradient
      (differentiableAt_productRegularizer hx₁_diff)
      (differentiableAt_productRegularizer hx₂_diff)).symm
  have hcomb : ε * (bregmanDivergence (productRegularizer ϑ) xBar₁ xBar₂ +
      bregmanDivergence (productRegularizer ϑ) xBar₂ xBar₁) ≤
      inner ℝ (U xBar₁ - U xBar₂) (xBar₁ - xBar₂) := by
    rw [← hsymm, inner_sub_left, inner_sub_left]; linarith
  have hhypo := hrel xBar₁ hx₁_D xBar₂ hx₂_D
  have hsc := mul_norm_sub_sq_le_bregmanDivergence_add_symm_of_strongConvexOn hreg.strongConvexOn
    hx₁_mem hx₂_mem (differentiableAt_productRegularizer hx₁_diff)
    (differentiableAt_productRegularizer hx₂_diff)
  have hb_nonpos : bregmanDivergence (productRegularizer ϑ) xBar₁ xBar₂ +
      bregmanDivergence (productRegularizer ϑ) xBar₂ xBar₁ ≤ 0 := by
    nlinarith [sub_pos.mpr hμε]
  have hnorm_sq : ‖xBar₁ - xBar₂‖ ^ 2 ≤ 0 := by nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm_sq (sq_nonneg _))))

/-- Dual Lyapunov derivative identity along Discounted Mirror Descent (`IsDMDSolution`). -/
theorem hasDerivAt_dmdDualLyapunov (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p))
    (hε : 0 < ε) (hγ : 0 < γ) {z : ℝ → PiLp 2 E} (hz : IsDMDSolution Ω ε γ ϑ U z)
    {xBar : PiLp 2 E} (hfix : IsDMDFixedPt Ω ε ϑ U xBar) (t : ℝ) :
    HasDerivAt (fun s ↦ mdDualLyapunov Ω ε γ ϑ (z s) (U xBar))
      (inner ℝ (productMirrorMap Ω ε ϑ (z t) - xBar)
        (-z t + U (productMirrorMap Ω ε ϑ (z t)))) t := by
  simpa only [← isDMDFixedPt_iff.mp hfix] using
    hasDerivAt_mdDualLyapunov_of_hasDerivAt hϑ hε hγ.ne' (hz t) (U xBar)

private lemma dmd_deriv_le_neg_sub_mul_bregmanDivergence
    (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p)) (hρ : 0 < ρ) (hε : 0 < ε) (hμε : μ < ε)
    (hrel : IsRelHypoMonotoneGameOn D μ (productRegularizer ϑ) U)
    {xBar z : PiLp 2 E} (hfix : IsDMDFixedPt Ω ε ϑ U xBar)
    (hxBar_D : xBar ∈ D) (hxBar_diff : ∀ p, DifferentiableAt ℝ (ϑ p) (xBar p))
    (hx_D : productMirrorMap Ω ε ϑ z ∈ D)
    (hx_diff : ∀ p, DifferentiableAt ℝ (ϑ p) (productMirrorMap Ω ε ϑ z p)) :
    inner ℝ (productMirrorMap Ω ε ϑ z - xBar) (-z + U (productMirrorMap Ω ε ϑ z)) ≤
      -(ε - μ) * bregmanDivergence (productRegularizer ϑ) xBar (productMirrorMap Ω ε ϑ z) := by
  have hreg := isMirrorRegularizerOn_productRegularizer hϑ hρ
  set x := productMirrorMap Ω ε ϑ z
  have hx_mem : x ∈ piLpStrategySet Ω := productMirrorMap_mem hϑ hε z
  have hxBar_mem : xBar ∈ piLpStrategySet Ω :=
    (isDMDFixedPt_iff.mp hfix) ▸ productMirrorMap_mem hϑ hε _
  have hx_kkt :=
    (mirrorMap_eq_iff_kkt hreg hε hx_mem (differentiableAt_productRegularizer hx_diff)).mp
      (by rw [← productMirrorMap_eq_mirrorMap hϑ hρ hε z]) xBar hxBar_mem
  have hxBar_kkt := (mirrorMap_eq_iff_kkt hreg hε hxBar_mem
    (differentiableAt_productRegularizer hxBar_diff)).mp
    (by rw [← productMirrorMap_eq_mirrorMap hϑ hρ hε (U xBar), ← isDMDFixedPt_iff.mp hfix])
    x hx_mem
  rw [show xBar - x = -(x - xBar) by abel, inner_neg_right, inner_sub_left,
    real_inner_smul_left] at hx_kkt
  rw [inner_sub_left, real_inner_smul_left] at hxBar_kkt
  have hsymm : inner ℝ (gradient (productRegularizer ϑ) x - gradient (productRegularizer ϑ) xBar)
      (x - xBar) = bregmanDivergence (productRegularizer ϑ) x xBar +
      bregmanDivergence (productRegularizer ϑ) xBar x := by
    rw [real_inner_comm]; exact (bregmanDivergence_add_symm_eq_inner_gradient
      (differentiableAt_productRegularizer hx_diff)
      (differentiableAt_productRegularizer hxBar_diff)).symm
  have hcomb : -inner ℝ (z - U xBar) (x - xBar) + ε * (bregmanDivergence (productRegularizer ϑ) x
      xBar + bregmanDivergence (productRegularizer ϑ) xBar x) ≤ 0 := by
    rw [← hsymm, inner_sub_left, inner_sub_left]; linarith
  have hsplit : inner ℝ (x - xBar) (-z + U x) =
      inner ℝ (U x - U xBar) (x - xBar) - inner ℝ (z - U xBar) (x - xBar) := by
    rw [show -z + U x = (U x - U xBar) - (z - U xBar) by abel, inner_sub_right,
      real_inner_comm (x - xBar) (U x - U xBar), real_inner_comm (x - xBar) (z - U xBar)]
  have hhypo := hrel x hx_D xBar hxBar_D
  have hb_nn := bregmanDivergence_productRegularizer_nonneg_of_differentiableAt hϑ hρ hx_mem
    hxBar_mem hxBar_diff
  nlinarith [sub_pos.mpr hμε]

section DMDRateSection

variable (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p)) (hρ : 0 < ρ) (hε : 0 < ε) (hγ : 0 < γ)
include hϑ hρ hε hγ

/-- Unconditional exponential dual Lyapunov rate along Discounted Mirror Descent for
`0 ≤ μ < ε`, valid without interiority assumptions. -/
theorem dmd_dual_rate_of_nonneg_hypo
    (hμ₀ : 0 ≤ μ) (hμε : μ < ε) (hrel : IsRelHypoMonotoneGameOn D μ (productRegularizer ϑ) U)
    {z : ℝ → PiLp 2 E} (hz : IsDMDSolution Ω ε γ ϑ U z) {xBar : PiLp 2 E}
    (hfix : IsDMDFixedPt Ω ε ϑ U xBar) (hxBar_D : xBar ∈ D)
    (hxBar_diff : ∀ p, DifferentiableAt ℝ (ϑ p) (xBar p)) {t₀ t : ℝ} (ht : t₀ ≤ t)
    (hx_D : ∀ s ∈ Icc t₀ t, productMirrorMap Ω ε ϑ (z s) ∈ D)
    (hx_diff : ∀ s ∈ Icc t₀ t, ∀ p, DifferentiableAt ℝ (ϑ p) (productMirrorMap Ω ε ϑ (z s) p)) :
    mdDualLyapunov Ω ε γ ϑ (z t) (U xBar) ≤
      Real.exp (-(γ * (ε - μ) * ε⁻¹ * (t - t₀))) *
        mdDualLyapunov Ω ε γ ϑ (z t₀) (U xBar) := by
  have hreg := isMirrorRegularizerOn_productRegularizer hϑ hρ
  have hfix' : xBar = productMirrorMap Ω ε ϑ (U xBar) := isDMDFixedPt_iff.mp hfix
  let ψc := mirrorConj (piLpStrategySet Ω) ε (productRegularizer ϑ)
  have hgron := le_mul_exp_of_hasDerivAt_le_neg_mul_Icc
    (fun s _ ↦ hasDerivAt_dmdDualLyapunov hϑ hε hγ hz hfix s) (fun s hs ↦ by
      set xs := productMirrorMap Ω ε ϑ (z s)
      have hsplit : inner ℝ (xs - xBar) (-z s + U xs) =
          inner ℝ (U xs - U xBar) (xs - xBar) - inner ℝ (xs - xBar) (z s - U xBar) := by
        rw [show -z s + U xs = (U xs - U xBar) - (z s - U xBar) by abel, inner_sub_right,
          real_inner_comm (xs - xBar) (U xs - U xBar)]
      have hsymm : inner ℝ (xs - xBar) (z s - U xBar) =
          bregmanDivergence ψc (z s) (U xBar) + bregmanDivergence ψc (U xBar) (z s) := by
        have hs' : inner ℝ (productMirrorMap Ω ε ϑ (z s) - productMirrorMap Ω ε ϑ (U xBar))
            (z s - U xBar) = bregmanDivergence ψc (z s) (U xBar) +
              bregmanDivergence ψc (U xBar) (z s) := by
          rw [productMirrorMap_eq_mirrorMap hϑ hρ hε (z s),
            productMirrorMap_eq_mirrorMap hϑ hρ hε (U xBar), ← gradient_mirrorConj hreg hε (z s),
            ← gradient_mirrorConj hreg hε (U xBar), real_inner_comm]
          exact (bregmanDivergence_add_symm_eq_inner_gradient
            (differentiable_mirrorConj hreg hε (z s))
            (differentiable_mirrorConj hreg hε (U xBar))).symm
        simpa only [← hfix'] using hs'
      have hcmp₁ : ε * bregmanDivergence (productRegularizer ϑ) xBar xs ≤
          bregmanDivergence ψc (z s) (U xBar) := by
        simpa only [← hfix'] using
          mul_bregman_productMirrorMap_le_dual hϑ hρ hε (hx_diff s hs) (zStar := U xBar)
      have hcmp₂ : ε * bregmanDivergence (productRegularizer ϑ) xs xBar ≤
          bregmanDivergence ψc (U xBar) (z s) := by
        have hm := mul_bregman_productMirrorMap_le_dual hϑ hρ hε
          (show ∀ p, DifferentiableAt ℝ (ϑ p) (productMirrorMap Ω ε ϑ (U xBar) p) from
            hfix' ▸ hxBar_diff) (zStar := z s)
        rwa [← hfix'] at hm
      have hdiv : bregmanDivergence (productRegularizer ϑ) xs xBar +
          bregmanDivergence (productRegularizer ϑ) xBar xs ≤
          ε⁻¹ * (bregmanDivergence ψc (z s) (U xBar) + bregmanDivergence ψc (U xBar) (z s)) := by
        have hsum := mul_le_mul_of_nonneg_left (add_le_add hcmp₂ hcmp₁) (inv_nonneg.mpr hε.le)
        rw [← mul_add, ← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul] at hsum; linarith
      have hμ_step : inner ℝ (U xs - U xBar) (xs - xBar) ≤ (μ * ε⁻¹) *
          (bregmanDivergence ψc (z s) (U xBar) + bregmanDivergence ψc (U xBar) (z s)) :=
        (hrel xs (hx_D s hs) xBar hxBar_D).trans
          (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hdiv hμ₀)
      have hconj_nn := bregmanDivergence_mirrorConj_nonneg hreg hε (U xBar) (z s)
      have hV_eq : -(γ * (ε - μ) * ε⁻¹) * mdDualLyapunov Ω ε γ ϑ (z s) (U xBar) =
          -((ε - μ) * ε⁻¹) * bregmanDivergence ψc (z s) (U xBar) := by
        rw [mdDualLyapunov_eq_bregmanDivergence_mirrorConj hϑ hρ hε, ← mul_assoc,
          show -(γ * (ε - μ) * ε⁻¹) * γ⁻¹ = -((ε - μ) * ε⁻¹) by field_simp [hγ.ne', hε.ne']]
      have h1 : 1 - μ * ε⁻¹ = (ε - μ) * ε⁻¹ := by field_simp [hε.ne']
      have hpos : 0 < (ε - μ) * ε⁻¹ := mul_pos (sub_pos.mpr hμε) (inv_pos.mpr hε)
      have hstep : inner ℝ (xs - xBar) (-z s + U xs) ≤ -(1 - μ * ε⁻¹) *
          (bregmanDivergence ψc (z s) (U xBar) + bregmanDivergence ψc (U xBar) (z s)) := by linarith
      rw [h1] at hstep; rw [hV_eq]; nlinarith) ht
  simpa only [mul_comm (mdDualLyapunov Ω ε γ ϑ (z t₀) (U xBar))] using hgron

/-- Unconditional exponential Bregman-vs-dual bound along Discounted Mirror Descent for
`0 ≤ μ < ε`, valid without interiority assumptions. -/
theorem dmd_bregman_rate_of_nonneg_hypo_le_dual
    (hμ₀ : 0 ≤ μ) (hμε : μ < ε) (hrel : IsRelHypoMonotoneGameOn D μ (productRegularizer ϑ) U)
    {z : ℝ → PiLp 2 E} (hz : IsDMDSolution Ω ε γ ϑ U z) {xBar : PiLp 2 E}
    (hfix : IsDMDFixedPt Ω ε ϑ U xBar) (hxBar_D : xBar ∈ D)
    (hxBar_diff : ∀ p, DifferentiableAt ℝ (ϑ p) (xBar p)) {t₀ t : ℝ} (ht : t₀ ≤ t)
    (hx_D : ∀ s ∈ Icc t₀ t, productMirrorMap Ω ε ϑ (z s) ∈ D)
    (hx_diff : ∀ s ∈ Icc t₀ t, ∀ p, DifferentiableAt ℝ (ϑ p) (productMirrorMap Ω ε ϑ (z s) p)) :
    ε * bregmanDivergence (productRegularizer ϑ) xBar (productMirrorMap Ω ε ϑ (z t)) ≤
      Real.exp (-(γ * (ε - μ) * ε⁻¹ * (t - t₀))) *
        ∑ p, bregmanDivergence (mirrorConj (Ω p) ε (ϑ p)) (z t₀ p) (U xBar p) := by
  have hm := mul_le_mul_of_nonneg_left (dmd_dual_rate_of_nonneg_hypo hϑ hρ hε hγ hμ₀ hμε hrel hz
    hfix hxBar_D hxBar_diff ht hx_D hx_diff) hγ.le
  simp only [mdDualLyapunov_apply] at hm
  rw [← mul_assoc, mul_inv_cancel₀ hγ.ne', one_mul, mul_left_comm γ (Real.exp _) _,
    ← mul_assoc γ γ⁻¹ _, mul_inv_cancel₀ hγ.ne', one_mul] at hm
  have hcmp := mul_bregman_productMirrorMap_le_dual hϑ hρ hε (hx_diff t ⟨ht, le_rfl⟩)
    (zStar := U xBar)
  rw [← isDMDFixedPt_iff.mp hfix, bregmanDivergence_mirrorConj_productRegularizer_eq_sum hϑ hρ hε]
    at hcmp
  exact hcmp.trans hm

/-- Unconditional exponential squared-norm convergence rate along Discounted Mirror Descent for
`0 ≤ μ < ε` and globally differentiable `ϑ`, valid on `[0, t]` without interiority
assumptions. -/
theorem dmd_rate_norm_sq_of_nonneg_hypo
    (hμ₀ : 0 ≤ μ) (hμε : μ < ε) (hrel : IsRelHypoMonotoneGameOn D μ (productRegularizer ϑ) U)
    {z : ℝ → PiLp 2 E} (hz : IsDMDSolution Ω ε γ ϑ U z) {xBar : PiLp 2 E}
    (hfix : IsDMDFixedPt Ω ε ϑ U xBar) (hxBar_D : xBar ∈ D)
    (hϑ_diff : ∀ p x, DifferentiableAt ℝ (ϑ p) x) {t : ℝ} (ht : 0 ≤ t)
    (hx_D : ∀ s ∈ Icc 0 t, productMirrorMap Ω ε ϑ (z s) ∈ D) :
    ‖xBar - productMirrorMap Ω ε ϑ (z t)‖ ^ 2 ≤
      2 * (ρ * ε)⁻¹ * Real.exp (-(γ * (ε - μ) * ε⁻¹ * t)) *
        ∑ p, bregmanDivergence (mirrorConj (Ω p) ε (ϑ p)) (z 0 p) (U xBar p) := by
  have hbd := dmd_bregman_rate_of_nonneg_hypo_le_dual hϑ hρ hε hγ hμ₀ hμε hrel hz hfix hxBar_D
    (fun p ↦ hϑ_diff p (xBar p)) ht hx_D (fun s _ p ↦ hϑ_diff p _)
  rw [sub_zero] at hbd
  have hbd' : bregmanDivergence (productRegularizer ϑ) xBar (productMirrorMap Ω ε ϑ (z t)) ≤
      ε⁻¹ * Real.exp (-(γ * (ε - μ) * ε⁻¹ * t)) *
        ∑ p, bregmanDivergence (mirrorConj (Ω p) ε (ϑ p)) (z 0 p) (U xBar p) := by
    have hm := mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hε.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul, ← mul_assoc] at hm
  have hxBar_mem : xBar ∈ piLpStrategySet Ω := by
    rw [isDMDFixedPt_iff.mp hfix]
    exact productMirrorMap_mem hϑ hε (U xBar)
  have hsc := half_mul_norm_sub_sq_le_bregmanDivergence_of_strongConvexOn
    (isMirrorRegularizerOn_productRegularizer hϑ hρ).strongConvexOn hxBar_mem
    (productMirrorMap_mem hϑ hε (z t))
    (differentiableAt_productRegularizer fun p ↦ hϑ_diff p _)
  have hmul := mul_le_mul_of_nonneg_left (hsc.trans hbd')
    (mul_nonneg zero_le_two (inv_nonneg.mpr hρ.le))
  convert hmul using 1
  · field_simp [hρ.ne']
  · rw [mul_inv]; ring

/-- Unconditional convergence `productMirrorMap Ω ε ϑ (z t) → xBar` as `t → ∞` along Discounted
Mirror Descent for `0 ≤ μ < ε` and globally differentiable `ϑ`, without interiority. -/
theorem dmd_tendsto_of_nonneg_hypo
    (hμ₀ : 0 ≤ μ) (hμε : μ < ε) (hrel : IsRelHypoMonotoneGameOn D μ (productRegularizer ϑ) U)
    {z : ℝ → PiLp 2 E} (hz : IsDMDSolution Ω ε γ ϑ U z) {xBar : PiLp 2 E}
    (hfix : IsDMDFixedPt Ω ε ϑ U xBar) (hxBar_D : xBar ∈ D)
    (hϑ_diff : ∀ p x, DifferentiableAt ℝ (ϑ p) x)
    (hx_D : ∀ s ∈ Ici (0 : ℝ), productMirrorMap Ω ε ϑ (z s) ∈ D) :
    Tendsto (fun t ↦ productMirrorMap Ω ε ϑ (z t)) atTop (𝓝 xBar) := by
  have hα : 0 < γ * (ε - μ) * ε⁻¹ :=
    mul_pos (mul_pos hγ (sub_pos.mpr hμε)) (inv_pos.mpr hε)
  refine tendsto_of_norm_sub_sq_le_exp
    (C := 2 * (ρ * ε)⁻¹ *
      ∑ p, bregmanDivergence (mirrorConj (Ω p) ε (ϑ p)) (z 0 p) (U xBar p)) hα ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hbd := dmd_rate_norm_sq_of_nonneg_hypo hϑ hρ hε hγ hμ₀ hμε hrel hz hfix hxBar_D
    hϑ_diff ht (fun s hs ↦ hx_D s hs.1)
  exact hbd.trans_eq (by ring)

/-- Exponential Bregman divergence convergence rate along Discounted Mirror Descent on guarded
interior trajectories for `μ < ε`. -/
theorem dmd_rate_bregman_of_mem_intrinsicInterior
    (hμε : μ < ε) (hrel : IsRelHypoMonotoneGameOn D μ (productRegularizer ϑ) U)
    {z : ℝ → PiLp 2 E} (hz : IsDMDSolution Ω ε γ ϑ U z) {xBar : PiLp 2 E}
    (hfix : IsDMDFixedPt Ω ε ϑ U xBar) (hxBar_D : xBar ∈ D)
    (hxBar_diff : ∀ p, DifferentiableAt ℝ (ϑ p) (xBar p)) {t₀ t : ℝ} (ht : t₀ ≤ t)
    (hx_mem : ∀ s ∈ Icc t₀ t,
      productMirrorMap Ω ε ϑ (z s) ∈ D ∩ intrinsicInterior ℝ (piLpStrategySet Ω))
    (hx_diff : ∀ s ∈ Icc t₀ t, ∀ p, DifferentiableAt ℝ (ϑ p) (productMirrorMap Ω ε ϑ (z s) p)) :
    bregmanDivergence (productRegularizer ϑ) xBar (productMirrorMap Ω ε ϑ (z t)) ≤
      Real.exp (-(γ * (ε - μ) * ε⁻¹ * (t - t₀))) *
        bregmanDivergence (productRegularizer ϑ) xBar (productMirrorMap Ω ε ϑ (z t₀)) :=
  bregman_rate_of_lyapunov_deriv_le hϑ hρ hε hγ (isDMDFixedPt_iff.mp hfix) ht
    (fun s _ ↦ hasDerivAt_dmdDualLyapunov hϑ hε hγ hz hfix s) (fun s hs ↦ (hx_mem s hs).2) hx_diff
    (fun s hs ↦ dmd_deriv_le_neg_sub_mul_bregmanDivergence hϑ hρ hε hμε hrel hfix hxBar_D
      hxBar_diff (hx_mem s hs).1 (hx_diff s hs))

/-- Exponential squared-norm convergence rate along Discounted Mirror Descent on guarded interior
trajectories for `μ < ε`. -/
theorem dmd_rate_norm_sq_of_mem_intrinsicInterior
    (hμε : μ < ε) (hrel : IsRelHypoMonotoneGameOn D μ (productRegularizer ϑ) U)
    {z : ℝ → PiLp 2 E} (hz : IsDMDSolution Ω ε γ ϑ U z) {xBar : PiLp 2 E}
    (hfix : IsDMDFixedPt Ω ε ϑ U xBar) (hxBar_D : xBar ∈ D)
    (hxBar_diff : ∀ p, DifferentiableAt ℝ (ϑ p) (xBar p)) {t₀ t : ℝ} (ht : t₀ ≤ t)
    (hx_mem : ∀ s ∈ Icc t₀ t,
      productMirrorMap Ω ε ϑ (z s) ∈ D ∩ intrinsicInterior ℝ (piLpStrategySet Ω))
    (hx_diff : ∀ s ∈ Icc t₀ t, ∀ p, DifferentiableAt ℝ (ϑ p) (productMirrorMap Ω ε ϑ (z s) p)) :
    ‖xBar - productMirrorMap Ω ε ϑ (z t)‖ ^ 2 ≤
      2 * ρ⁻¹ * Real.exp (-(γ * (ε - μ) * ε⁻¹ * (t - t₀))) *
        bregmanDivergence (productRegularizer ϑ) xBar (productMirrorMap Ω ε ϑ (z t₀)) :=
  norm_sq_rate_of_bregman_rate hϑ hρ hε
    ((isDMDFixedPt_iff.mp hfix) ▸ productMirrorMap_mem hϑ hε (U xBar)) (hx_diff t ⟨ht, le_rfl⟩)
    (dmd_rate_bregman_of_mem_intrinsicInterior hϑ hρ hε hγ hμε hrel hz hfix hxBar_D hxBar_diff
      ht hx_mem hx_diff)

/-- Explicit convergence `productMirrorMap Ω ε ϑ (z t) → xBar` as `t → ∞` along Discounted
Mirror Descent on guarded interior trajectories for `μ < ε`. -/
theorem dmd_tendsto_of_mem_intrinsicInterior
    (hμε : μ < ε) (hrel : IsRelHypoMonotoneGameOn D μ (productRegularizer ϑ) U)
    {z : ℝ → PiLp 2 E} (hz : IsDMDSolution Ω ε γ ϑ U z) {xBar : PiLp 2 E}
    (hfix : IsDMDFixedPt Ω ε ϑ U xBar) (hxBar_D : xBar ∈ D)
    (hxBar_diff : ∀ p, DifferentiableAt ℝ (ϑ p) (xBar p))
    (hx_mem : ∀ s ∈ Ici (0 : ℝ),
      productMirrorMap Ω ε ϑ (z s) ∈ D ∩ intrinsicInterior ℝ (piLpStrategySet Ω))
    (hx_diff : ∀ s ∈ Ici (0 : ℝ), ∀ p,
      DifferentiableAt ℝ (ϑ p) (productMirrorMap Ω ε ϑ (z s) p)) :
    Tendsto (fun t ↦ productMirrorMap Ω ε ϑ (z t)) atTop (𝓝 xBar) := by
  have hα : 0 < γ * (ε - μ) * ε⁻¹ :=
    mul_pos (mul_pos hγ (sub_pos.mpr hμε)) (inv_pos.mpr hε)
  refine tendsto_of_norm_sub_sq_le_exp
    (C := 2 * ρ⁻¹ * bregmanDivergence (productRegularizer ϑ) xBar (productMirrorMap Ω ε ϑ (z 0)))
    hα ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hbd := dmd_rate_norm_sq_of_mem_intrinsicInterior hϑ hρ hε hγ hμε hrel hz hfix hxBar_D
    hxBar_diff ht (fun s hs ↦ hx_mem s hs.1) (fun s hs ↦ hx_diff s hs.1)
  rw [sub_zero] at hbd; exact hbd.trans_eq (by ring)

/-- Exponential squared-norm convergence rate along Discounted Mirror Descent in `0`-relatively
hypomonotone (null-monotone) games on guarded interior trajectories. -/
theorem dmd_rate_norm_sq_null_monotone_of_mem_intrinsicInterior
    (hrel : IsRelHypoMonotoneGameOn D 0 (productRegularizer ϑ) U)
    {z : ℝ → PiLp 2 E} (hz : IsDMDSolution Ω ε γ ϑ U z) {xBar : PiLp 2 E}
    (hfix : IsDMDFixedPt Ω ε ϑ U xBar) (hxBar_D : xBar ∈ D)
    (hxBar_diff : ∀ p, DifferentiableAt ℝ (ϑ p) (xBar p)) {t : ℝ} (ht : 0 ≤ t)
    (hx_mem : ∀ s ∈ Icc 0 t,
      productMirrorMap Ω ε ϑ (z s) ∈ D ∩ intrinsicInterior ℝ (piLpStrategySet Ω))
    (hx_diff : ∀ s ∈ Icc 0 t, ∀ p, DifferentiableAt ℝ (ϑ p) (productMirrorMap Ω ε ϑ (z s) p)) :
    ‖xBar - productMirrorMap Ω ε ϑ (z t)‖ ^ 2 ≤ 2 * ρ⁻¹ * Real.exp (-(γ * t)) *
        bregmanDivergence (productRegularizer ϑ) xBar (productMirrorMap Ω ε ϑ (z 0)) := by
  have h := dmd_rate_norm_sq_of_mem_intrinsicInterior hϑ hρ hε hγ hε hrel hz hfix hxBar_D
    hxBar_diff ht hx_mem hx_diff
  rwa [show γ * (ε - 0) * ε⁻¹ * (t - 0) = γ * t by field_simp [hε.ne']; ring] at h

/-- Relatively strongly monotone (`μ = -η`) specialization: exponential Bregman divergence rate
along Discounted Mirror Descent on guarded interior trajectories in `η`-relatively strongly
monotone games (`η > 0`). -/
theorem dmd_rate_bregman_of_isRelStronglyMonotoneGameOn
    (hrel : IsRelStronglyMonotoneGameOn D η (productRegularizer ϑ) U)
    {z : ℝ → PiLp 2 E} (hz : IsDMDSolution Ω ε γ ϑ U z) {xBar : PiLp 2 E}
    (hfix : IsDMDFixedPt Ω ε ϑ U xBar) (hxBar_D : xBar ∈ D)
    (hxBar_diff : ∀ p, DifferentiableAt ℝ (ϑ p) (xBar p)) {t₀ t : ℝ} (ht : t₀ ≤ t)
    (hx_mem : ∀ s ∈ Icc t₀ t,
      productMirrorMap Ω ε ϑ (z s) ∈ D ∩ intrinsicInterior ℝ (piLpStrategySet Ω))
    (hx_diff : ∀ s ∈ Icc t₀ t, ∀ p, DifferentiableAt ℝ (ϑ p) (productMirrorMap Ω ε ϑ (z s) p)) :
    bregmanDivergence (productRegularizer ϑ) xBar (productMirrorMap Ω ε ϑ (z t)) ≤
      Real.exp (-(γ * (ε + η) * ε⁻¹ * (t - t₀))) *
        bregmanDivergence (productRegularizer ϑ) xBar (productMirrorMap Ω ε ϑ (z t₀)) := by
  have h := dmd_rate_bregman_of_mem_intrinsicInterior hϑ hρ hε hγ (by linarith [hε, hrel.1])
    hrel.isRelHypoMonotoneGameOn_neg hz hfix hxBar_D hxBar_diff ht hx_mem hx_diff
  rwa [sub_neg_eq_add] at h

/-- Relatively strongly monotone (`μ = -η`) specialization: exponential squared-norm rate along
Discounted Mirror Descent on guarded interior trajectories in `η`-relatively strongly monotone
games (`η > 0`). -/
theorem dmd_rate_norm_sq_of_isRelStronglyMonotoneGameOn
    (hrel : IsRelStronglyMonotoneGameOn D η (productRegularizer ϑ) U)
    {z : ℝ → PiLp 2 E} (hz : IsDMDSolution Ω ε γ ϑ U z) {xBar : PiLp 2 E}
    (hfix : IsDMDFixedPt Ω ε ϑ U xBar) (hxBar_D : xBar ∈ D)
    (hxBar_diff : ∀ p, DifferentiableAt ℝ (ϑ p) (xBar p)) {t₀ t : ℝ} (ht : t₀ ≤ t)
    (hx_mem : ∀ s ∈ Icc t₀ t,
      productMirrorMap Ω ε ϑ (z s) ∈ D ∩ intrinsicInterior ℝ (piLpStrategySet Ω))
    (hx_diff : ∀ s ∈ Icc t₀ t, ∀ p, DifferentiableAt ℝ (ϑ p) (productMirrorMap Ω ε ϑ (z s) p)) :
    ‖xBar - productMirrorMap Ω ε ϑ (z t)‖ ^ 2 ≤
      2 * ρ⁻¹ * Real.exp (-(γ * (ε + η) * ε⁻¹ * (t - t₀))) *
        bregmanDivergence (productRegularizer ϑ) xBar (productMirrorMap Ω ε ϑ (z t₀)) := by
  have h := dmd_rate_norm_sq_of_mem_intrinsicInterior hϑ hρ hε hγ (by linarith [hε, hrel.1])
    hrel.isRelHypoMonotoneGameOn_neg hz hfix hxBar_D hxBar_diff ht hx_mem hx_diff
  rwa [sub_neg_eq_add] at h

/-- Relatively strongly monotone (`μ = -η`) specialization: explicit convergence
`productMirrorMap Ω ε ϑ (z t) → xBar` as `t → ∞` along Discounted Mirror Descent on guarded
interior trajectories in `η`-relatively strongly monotone games. -/
theorem dmd_tendsto_of_isRelStronglyMonotoneGameOn
    (hrel : IsRelStronglyMonotoneGameOn D η (productRegularizer ϑ) U)
    {z : ℝ → PiLp 2 E} (hz : IsDMDSolution Ω ε γ ϑ U z) {xBar : PiLp 2 E}
    (hfix : IsDMDFixedPt Ω ε ϑ U xBar) (hxBar_D : xBar ∈ D)
    (hxBar_diff : ∀ p, DifferentiableAt ℝ (ϑ p) (xBar p))
    (hx_mem : ∀ s ∈ Ici (0 : ℝ),
      productMirrorMap Ω ε ϑ (z s) ∈ D ∩ intrinsicInterior ℝ (piLpStrategySet Ω))
    (hx_diff : ∀ s ∈ Ici (0 : ℝ), ∀ p,
      DifferentiableAt ℝ (ϑ p) (productMirrorMap Ω ε ϑ (z s) p)) :
    Tendsto (fun t ↦ productMirrorMap Ω ε ϑ (z t)) atTop (𝓝 xBar) :=
  dmd_tendsto_of_mem_intrinsicInterior hϑ hρ hε hγ (by linarith [hε, hrel.1])
    hrel.isRelHypoMonotoneGameOn_neg hz hfix hxBar_D hxBar_diff hx_mem hx_diff

end DMDRateSection

/-- DMD vs. MD convergence-rate exponent comparison: for `ε, γ > 0` and any `η : ℝ`, the DMD
exponential rate `γ * (ε - (-η)) * ε⁻¹` strictly exceeds the MD rate `γ * η * ε⁻¹`. -/
theorem dmd_rate_exponent_gt_md_rate_exponent (hε : 0 < ε) (hγ : 0 < γ) (η : ℝ) :
    γ * η * ε⁻¹ < γ * (ε - (-η)) * ε⁻¹ := by
  have hlt : η < ε - (-η) := by linarith
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hlt hγ) (inv_pos.mpr hε)

end DMDComplete

section DMDSteepRates

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ p, NormedAddCommGroup (E p)] [∀ p, InnerProductSpace ℝ (E p)] [∀ p, FiniteDimensional ℝ (E p)]
  {Ω : ∀ p, Set (E p)} {ρ ε γ μ η : ℝ} {ϑ : ∀ p, E p → ℝ}
  {D : Set (PiLp 2 E)} {U : PiLp 2 E → PiLp 2 E}

/-- Existence and uniqueness of the DMD fixed point in finite dimensions for steep regularizers
when `U` is continuous on `piLpStrategySet Ω` and `μ`-relatively hypomonotone on
`D ⊇ intrinsicInterior ℝ (piLpStrategySet Ω)` with `μ < ε`. -/
theorem existsUnique_isDMDFixedPt_of_isRelHypoMonotoneGameOn_of_isSteepRegularizerOn
    (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p)) (hρ : 0 < ρ) (hε : 0 < ε)
    (hsteep : ∀ p, IsSteepRegularizerOn (Ω p) (ϑ p))
    (hD : intrinsicInterior ℝ (piLpStrategySet Ω) ⊆ D)
    (hU : ContinuousOn U (piLpStrategySet Ω)) (hμε : μ < ε)
    (hrel : IsRelHypoMonotoneGameOn D μ (productRegularizer ϑ) U) :
    ∃! xBar : PiLp 2 E, IsDMDFixedPt Ω ε ϑ U xBar := by
  obtain ⟨xBar, _, hfix⟩ := exists_isDMDFixedPt hϑ hρ hε hU
  refine ⟨xBar, hfix, fun y hy ↦ ?_⟩
  have hy_D : y ∈ D := hD ((isDMDFixedPt_iff.mp hy) ▸
    productMirrorMap_mem_intrinsicInterior_of_isSteepRegularizerOn hϑ hε hsteep (U y))
  have hx_D : xBar ∈ D := hD ((isDMDFixedPt_iff.mp hfix) ▸
    productMirrorMap_mem_intrinsicInterior_of_isSteepRegularizerOn hϑ hε hsteep (U xBar))
  have hy_diff : ∀ p, DifferentiableAt ℝ (ϑ p) (y p) := fun p ↦ (isDMDFixedPt_iff.mp hy) ▸
    differentiableAt_productRegularizer_mirrorMap_of_isSteepRegularizerOn hϑ hε hsteep (U y) p
  have hx_diff : ∀ p, DifferentiableAt ℝ (ϑ p) (xBar p) := fun p ↦ (isDMDFixedPt_iff.mp hfix) ▸
    differentiableAt_productRegularizer_mirrorMap_of_isSteepRegularizerOn hϑ hε hsteep (U xBar) p
  exact eq_of_isDMDFixedPt_of_isRelHypoMonotoneGameOn hϑ hρ hε hμε hrel hy_D hx_D hy hfix
    hy_diff hx_diff

/-- Unconditional exponential Bregman divergence convergence rate along Discounted Mirror Descent
for steep regularizers in finite dimensions when `μ < ε`. -/
theorem dmd_rate_bregman_of_isSteepRegularizerOn
    (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p)) (hρ : 0 < ρ) (hε : 0 < ε) (hγ : 0 < γ)
    (hsteep : ∀ p, IsSteepRegularizerOn (Ω p) (ϑ p))
    (hD : intrinsicInterior ℝ (piLpStrategySet Ω) ⊆ D) (hμε : μ < ε)
    (hrel : IsRelHypoMonotoneGameOn D μ (productRegularizer ϑ) U) {z : ℝ → PiLp 2 E}
    (hz : IsDMDSolution Ω ε γ ϑ U z) {xBar : PiLp 2 E} (hfix : IsDMDFixedPt Ω ε ϑ U xBar)
    {t : ℝ} (ht : 0 ≤ t) :
    bregmanDivergence (productRegularizer ϑ) xBar (productMirrorMap Ω ε ϑ (z t)) ≤
      Real.exp (-(γ * (ε - μ) * ε⁻¹ * t)) *
        bregmanDivergence (productRegularizer ϑ) xBar (productMirrorMap Ω ε ϑ (z 0)) := by
  have hxBar_int : xBar ∈ intrinsicInterior ℝ (piLpStrategySet Ω) :=
    (isDMDFixedPt_iff.mp hfix) ▸ productMirrorMap_mem_intrinsicInterior_of_isSteepRegularizerOn
      hϑ hε hsteep (U xBar)
  have hxBar_diff : ∀ p, DifferentiableAt ℝ (ϑ p) (xBar p) :=
    fun p ↦ (isDMDFixedPt_iff.mp hfix) ▸
      differentiableAt_productRegularizer_mirrorMap_of_isSteepRegularizerOn hϑ hε hsteep (U xBar) p
  simpa only [sub_zero] using dmd_rate_bregman_of_mem_intrinsicInterior hϑ hρ hε hγ hμε hrel hz hfix
    (hD hxBar_int) hxBar_diff ht
    (fun s _ ↦ ⟨hD (productMirrorMap_mem_intrinsicInterior_of_isSteepRegularizerOn hϑ hε hsteep
      (z s)), productMirrorMap_mem_intrinsicInterior_of_isSteepRegularizerOn hϑ hε hsteep (z s)⟩)
    (fun s _ ↦ differentiableAt_productRegularizer_mirrorMap_of_isSteepRegularizerOn hϑ hε hsteep
      (z s))

/-- Unconditional exponential squared-norm convergence rate along Discounted Mirror Descent for
steep regularizers in finite dimensions when `μ < ε`. -/
theorem dmd_rate_norm_sq_of_isSteepRegularizerOn
    (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p)) (hρ : 0 < ρ) (hε : 0 < ε) (hγ : 0 < γ)
    (hsteep : ∀ p, IsSteepRegularizerOn (Ω p) (ϑ p))
    (hD : intrinsicInterior ℝ (piLpStrategySet Ω) ⊆ D) (hμε : μ < ε)
    (hrel : IsRelHypoMonotoneGameOn D μ (productRegularizer ϑ) U) {z : ℝ → PiLp 2 E}
    (hz : IsDMDSolution Ω ε γ ϑ U z) {xBar : PiLp 2 E} (hfix : IsDMDFixedPt Ω ε ϑ U xBar)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖xBar - productMirrorMap Ω ε ϑ (z t)‖ ^ 2 ≤ 2 * ρ⁻¹ * Real.exp (-(γ * (ε - μ) * ε⁻¹ * t)) *
        bregmanDivergence (productRegularizer ϑ) xBar (productMirrorMap Ω ε ϑ (z 0)) :=
  norm_sq_rate_of_bregman_rate hϑ hρ hε ((isDMDFixedPt_iff.mp hfix) ▸ productMirrorMap_mem hϑ hε
      (U xBar)) (differentiableAt_productRegularizer_mirrorMap_of_isSteepRegularizerOn hϑ hε
      hsteep (z t)) (dmd_rate_bregman_of_isSteepRegularizerOn hϑ hρ hε hγ hsteep hD hμε hrel hz
      hfix ht)

/-- Unconditional convergence `productMirrorMap Ω ε ϑ (z t) → xBar` as `t → ∞` along Discounted
Mirror Descent for steep regularizers in finite dimensions when `μ < ε`. -/
theorem dmd_tendsto_of_isSteepRegularizerOn
    (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p)) (hρ : 0 < ρ) (hε : 0 < ε) (hγ : 0 < γ)
    (hsteep : ∀ p, IsSteepRegularizerOn (Ω p) (ϑ p))
    (hD : intrinsicInterior ℝ (piLpStrategySet Ω) ⊆ D) (hμε : μ < ε)
    (hrel : IsRelHypoMonotoneGameOn D μ (productRegularizer ϑ) U) {z : ℝ → PiLp 2 E}
    (hz : IsDMDSolution Ω ε γ ϑ U z) {xBar : PiLp 2 E} (hfix : IsDMDFixedPt Ω ε ϑ U xBar) :
    Tendsto (fun t ↦ productMirrorMap Ω ε ϑ (z t)) atTop (𝓝 xBar) := by
  have hα : 0 < γ * (ε - μ) * ε⁻¹ :=
    mul_pos (mul_pos hγ (sub_pos.mpr hμε)) (inv_pos.mpr hε)
  refine tendsto_of_norm_sub_sq_le_exp
    (C := 2 * ρ⁻¹ * bregmanDivergence (productRegularizer ϑ) xBar (productMirrorMap Ω ε ϑ (z 0)))
    hα ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hbd := dmd_rate_norm_sq_of_isSteepRegularizerOn hϑ hρ hε hγ hsteep hD hμε hrel hz hfix ht
  exact hbd.trans_eq (by ring)

/-- Unconditional exponential squared-norm convergence rate along Discounted Mirror Descent for
steep regularizers in finite dimensions in `0`-relatively hypomonotone games. -/
theorem dmd_rate_norm_sq_null_monotone_of_isSteepRegularizerOn
    (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p)) (hρ : 0 < ρ) (hε : 0 < ε) (hγ : 0 < γ)
    (hsteep : ∀ p, IsSteepRegularizerOn (Ω p) (ϑ p))
    (hD : intrinsicInterior ℝ (piLpStrategySet Ω) ⊆ D)
    (hrel : IsRelHypoMonotoneGameOn D 0 (productRegularizer ϑ) U) {z : ℝ → PiLp 2 E}
    (hz : IsDMDSolution Ω ε γ ϑ U z) {xBar : PiLp 2 E} (hfix : IsDMDFixedPt Ω ε ϑ U xBar)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖xBar - productMirrorMap Ω ε ϑ (z t)‖ ^ 2 ≤ 2 * ρ⁻¹ * Real.exp (-(γ * t)) *
        bregmanDivergence (productRegularizer ϑ) xBar (productMirrorMap Ω ε ϑ (z 0)) := by
  have h := dmd_rate_norm_sq_of_isSteepRegularizerOn hϑ hρ hε hγ hsteep hD hε hrel hz hfix ht
  rwa [show γ * (ε - 0) * ε⁻¹ * t = γ * t by field_simp [hε.ne']; ring] at h

/-- Relatively strongly monotone (`μ = -η`) specialization: unconditional exponential Bregman
divergence rate along Discounted Mirror Descent for steep regularizers in finite dimensions in
`η`-relatively strongly monotone games. -/
theorem dmd_rate_bregman_of_isRelStronglyMonotoneGameOn_of_isSteepRegularizerOn
    (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p)) (hρ : 0 < ρ) (hε : 0 < ε) (hγ : 0 < γ)
    (hsteep : ∀ p, IsSteepRegularizerOn (Ω p) (ϑ p))
    (hD : intrinsicInterior ℝ (piLpStrategySet Ω) ⊆ D)
    (hrel : IsRelStronglyMonotoneGameOn D η (productRegularizer ϑ) U) {z : ℝ → PiLp 2 E}
    (hz : IsDMDSolution Ω ε γ ϑ U z) {xBar : PiLp 2 E} (hfix : IsDMDFixedPt Ω ε ϑ U xBar)
    {t : ℝ} (ht : 0 ≤ t) :
    bregmanDivergence (productRegularizer ϑ) xBar (productMirrorMap Ω ε ϑ (z t)) ≤
      Real.exp (-(γ * (ε + η) * ε⁻¹ * t)) *
        bregmanDivergence (productRegularizer ϑ) xBar (productMirrorMap Ω ε ϑ (z 0)) := by
  have h := dmd_rate_bregman_of_isSteepRegularizerOn hϑ hρ hε hγ hsteep hD
    (by linarith [hε, hrel.1]) hrel.isRelHypoMonotoneGameOn_neg hz hfix ht
  rwa [sub_neg_eq_add] at h

/-- Relatively strongly monotone (`μ = -η`) specialization: unconditional exponential squared-norm
rate along Discounted Mirror Descent for steep regularizers in finite dimensions in
`η`-relatively strongly monotone games. -/
theorem dmd_rate_norm_sq_of_isRelStronglyMonotoneGameOn_of_isSteepRegularizerOn
    (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p)) (hρ : 0 < ρ) (hε : 0 < ε) (hγ : 0 < γ)
    (hsteep : ∀ p, IsSteepRegularizerOn (Ω p) (ϑ p))
    (hD : intrinsicInterior ℝ (piLpStrategySet Ω) ⊆ D)
    (hrel : IsRelStronglyMonotoneGameOn D η (productRegularizer ϑ) U) {z : ℝ → PiLp 2 E}
    (hz : IsDMDSolution Ω ε γ ϑ U z) {xBar : PiLp 2 E} (hfix : IsDMDFixedPt Ω ε ϑ U xBar)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖xBar - productMirrorMap Ω ε ϑ (z t)‖ ^ 2 ≤ 2 * ρ⁻¹ * Real.exp (-(γ * (ε + η) * ε⁻¹ * t)) *
        bregmanDivergence (productRegularizer ϑ) xBar (productMirrorMap Ω ε ϑ (z 0)) := by
  have h := dmd_rate_norm_sq_of_isSteepRegularizerOn hϑ hρ hε hγ hsteep hD
    (by linarith [hε, hrel.1]) hrel.isRelHypoMonotoneGameOn_neg hz hfix ht
  rwa [sub_neg_eq_add] at h

/-- Relatively strongly monotone (`μ = -η`) specialization: unconditional convergence
`productMirrorMap Ω ε ϑ (z t) → xBar` as `t → ∞` along Discounted Mirror Descent for steep
regularizers in finite dimensions in `η`-relatively strongly monotone games. -/
theorem dmd_tendsto_of_isRelStronglyMonotoneGameOn_of_isSteepRegularizerOn
    (hϑ : ∀ p, IsMirrorRegularizerOn (Ω p) ρ (ϑ p)) (hρ : 0 < ρ) (hε : 0 < ε) (hγ : 0 < γ)
    (hsteep : ∀ p, IsSteepRegularizerOn (Ω p) (ϑ p))
    (hD : intrinsicInterior ℝ (piLpStrategySet Ω) ⊆ D)
    (hrel : IsRelStronglyMonotoneGameOn D η (productRegularizer ϑ) U) {z : ℝ → PiLp 2 E}
    (hz : IsDMDSolution Ω ε γ ϑ U z) {xBar : PiLp 2 E} (hfix : IsDMDFixedPt Ω ε ϑ U xBar) :
    Tendsto (fun t ↦ productMirrorMap Ω ε ϑ (z t)) atTop (𝓝 xBar) :=
  dmd_tendsto_of_isSteepRegularizerOn hϑ hρ hε hγ hsteep hD (by linarith [hε, hrel.1])
    hrel.isRelHypoMonotoneGameOn_neg hz hfix

end DMDSteepRates

/-- Counterexample showing exponential DMD convergence fails on the boundary of non-steep
regularizers (`Ω = [-1, 1]`, quadratic regularizer) at `t = 1`. -/
theorem erratum_dmd_nonsteep_boundary_counterexample :
    let Ω : Fin 1 → Set ℝ := fun _ ↦ Set.Icc (-1 : ℝ) 1
    let ϑ : Fin 1 → ℝ → ℝ := fun _ ↦ euclideanRegularizer
    let U : PiLp 2 (fun _ : Fin 1 ↦ ℝ) → PiLp 2 (fun _ : Fin 1 ↦ ℝ) := 0
    let z : ℝ → PiLp 2 (fun _ : Fin 1 ↦ ℝ) := fun t ↦ WithLp.toLp 2 fun _ ↦ 10 * Real.exp (-t)
    (∀ p, IsMirrorRegularizerOn (Ω p) 1 (ϑ p)) ∧
      IsRelHypoMonotoneGameOn (piLpStrategySet Ω) 0 (productRegularizer ϑ) U ∧
      IsDMDFixedPt Ω 1 ϑ U 0 ∧
      (0 : PiLp 2 (fun _ : Fin 1 ↦ ℝ)) ∈ intrinsicInterior ℝ (piLpStrategySet Ω) ∧
      IsDMDSolution Ω 1 1 ϑ U z ∧ Real.exp (-(1 * (1 - 0) * 1⁻¹ * 1)) *
          bregmanDivergence (productRegularizer ϑ) 0 (productMirrorMap Ω 1 ϑ (z 0)) <
        bregmanDivergence (productRegularizer ϑ) 0 (productMirrorMap Ω 1 ϑ (z 1)) := by
  intro Ω ϑ U z
  refine ⟨fun _ ↦ isMirrorRegularizerOn_Icc_neg_one_one, fun x _ y _ ↦ by simp [U], ?_,
    zero_mem_intrinsicInterior_fin1_Icc, ?_, ?_⟩
  · ext p; dsimp only [U]
    rw [PiLp.zero_apply, productMirrorMap_apply, Pi.zero_apply, PiLp.zero_apply,
      mirrorMap_Icc_one_euclideanRegularizer_of_mem_Icc ⟨by norm_num, zero_le_one⟩]
  · rw [isDMDSolution_iff_forall]; intro t _
    have hexp : HasDerivAt (fun r : ℝ ↦ 10 * Real.exp (-r)) (10 * (Real.exp (-t) * (-1))) t := by
      simpa [Function.comp_def] using
        ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id' t).neg).const_mul (10 : ℝ)
    convert hexp using 1; simp [z, U]
  · have hx0 : productMirrorMap Ω 1 ϑ (z 0) 0 = 1 :=
      mirrorMap_Icc_one_euclideanRegularizer_of_one_le (by change 1 ≤ 10 * Real.exp (-0); norm_num)
    have hx1 : productMirrorMap Ω 1 ϑ (z 1) 0 = 1 := by
      refine mirrorMap_Icc_one_euclideanRegularizer_of_one_le ?_; change 1 ≤ 10 * Real.exp (-1)
      have hm := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))] :
          (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ))) 2
      rw [← Real.exp_nat_mul] at hm; norm_num at hm; linarith
    rw [bregmanDivergence_fin1_euclidean, bregmanDivergence_fin1_euclidean, hx0, hx1]
    simp only [PiLp.zero_apply, zero_sub, neg_sq, one_pow, mul_one, inv_one, sub_zero]
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]

end PerturbedPseudogradientAndDMDRates

end Papers.arxiv_2011_10682

end
