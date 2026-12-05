module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Peng Chen and Omar Ghattas, "Taylor approximation for chance constrained optimization problems
governed by partial differential equations with high-dimensional random parameters",
arXiv:2011.09985 (v1), https://arxiv.org/abs/2011.09985v1. Original paper copyright (c) 2020 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2011_09985.TaylorLagrangian

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# Constraint-Block Variations, Multiplier Stationarity, and Eigenvector Sensitivity

This module formalizes the constraint-block (`f`-block) variations and multiplier equations in
Section 4.4.2 of Chen and Ghattas (`arXiv:2011.09985v1`), together with the two statement
discrepancies in the constraint-block optimality conditions:

1. **Penalty-gap chain rules and constraint-block weights**: reusable Fréchet chain rules for
   `quadPenalty γ (saaMean mSamples (logisticSmooth β ∘ g) - α)` and `taylorSmoothChanceGap`,
   spectral weights `taylorEigenWeightF` (`c_n^f`), parameter-space sample direction
   `taylorSampleDirectionF` (`m^f`), scalar mean weight `taylorMeanWeightF` (`d^f`), and cost-side
   eigenvector sensitivity functional `taylorPsiFCostGrad`.
2. **Constraint-block multiplier variations (`lamF`, `vHatF`, `uHatF`, `vF`)**: exact partial
   derivatives of `taylorLagrangian` with respect to `eigF.lam n`, `eigF.vHat n`, `eigF.uHat n`,
   and `vF`, proportional multiplier identities `(ψ_n^f, û_n^f, v̂_n^f)^* = c_n^f •
   (ψ_n^f, û_n^f, v̂_n^f)`, and the linearized state-like multiplier equation for `(u^f)^*`.
3. **Eigenvector variation (`psiF`) and non-stationarity under proportional multipliers**: exact
   partial Fréchet derivative of `taylorLagrangian` with respect to `eigF.psi n`, reduction under
   proportional multipliers, vanishing when `eigF.lam n = 0` and `eigFStar.lamStar = 0`, and
   non-stationarity whenever sample deviations carry components orthogonal to `{ψ_k^f}`.

## Main declarations

- `Papers.arxiv_2011_09985.hasFDerivAt_quadPenalty_saaMean_logisticSmooth`,
  `Papers.arxiv_2011_09985.hasFDerivAt_quadPenalty_taylorSmoothChanceGap`,
  `Papers.arxiv_2011_09985.taylorEigenWeightF`,
  `Papers.arxiv_2011_09985.taylorSampleDirectionF`,
  `Papers.arxiv_2011_09985.taylorMeanWeightF`, `Papers.arxiv_2011_09985.taylorPsiFCostGrad`.
- `Papers.arxiv_2011_09985.hasDerivAt_taylorLagrangian_lamF`,
  `Papers.arxiv_2011_09985.deriv_taylorLagrangian_lamF_eq_zero_of_weight`,
  `Papers.arxiv_2011_09985.hasFDerivAt_taylorLagrangian_vHatF`,
  `Papers.arxiv_2011_09985.fderiv_taylorLagrangian_vHatF_eq_zero_iff`,
  `Papers.arxiv_2011_09985.fderiv_taylorLagrangian_vHatF_eq_zero_of_weight`,
  `Papers.arxiv_2011_09985.hasFDerivAt_taylorLagrangian_uHatF`,
  `Papers.arxiv_2011_09985.fderiv_taylorLagrangian_uHatF_eq_zero_iff`,
  `Papers.arxiv_2011_09985.fderiv_taylorLagrangian_uHatF_eq_zero_of_weight`,
  `Papers.arxiv_2011_09985.uHatF_variation_stated_typo_counterexample`,
  `Papers.arxiv_2011_09985.hasFDerivAt_taylorLagrangian_vF`,
  `Papers.arxiv_2011_09985.fderiv_taylorLagrangian_vF_eq_zero_iff`.
- `Papers.arxiv_2011_09985.hasFDerivAt_taylorLagrangian_psiF`,
  `Papers.arxiv_2011_09985.fderiv_taylorLagrangian_psiF_of_proportional`,
  `Papers.arxiv_2011_09985.fderiv_taylorLagrangian_psiF_eq_zero_of_lamF_eq_zero`,
  `Papers.arxiv_2011_09985.fderiv_taylorLagrangian_psiF_ne_zero_of_ortho_dir`,
  `Papers.arxiv_2011_09985.psiF_proportional_ansatz_nonstationary_counterexample`.

## Source correspondence

- `arXiv:2011.09985v1` (`article.tex`, Section 4.4.2,
  lines 832–872 and 916–920):  (`taylorEigenWeightF`,
  `deriv_taylorLagrangian_lamF_eq_zero_of_weight`),
  (`fderiv_taylorLagrangian_vHatF_eq_zero_of_weight`),
  (`fderiv_taylorLagrangian_uHatF_eq_zero_of_weight`),
  (`taylorSampleDirectionF`, `fderiv_taylorLagrangian_vF_eq_zero_iff`), and `d^f`
  (`taylorMeanWeightF`).

## Formalization Notes

1. In the `û_n^f` variation equation (`article.tex` line 852) of `arXiv:2011.09985v1`, the second
   right-hand term is printed as `∂_{uu} q̄ (û_n^f)^*` instead of `∂_{uu} f̄ (û_n^f)^*`
   (`fderiv_taylorLagrangian_uHatF_eq_zero_iff`, `uHatF_variation_stated_typo_counterexample`).
2. Section 4.4.2 (`article.tex` lines 832–970) omits the variation of `L_2` with respect to
   `ψ_n^f`. Because `T_2^{LR} f(m_i, z)` depends explicitly on `ψ_n^f`, the `ψ_n^f` variation has
   an extra term `taylorPsiFCostGrad` (`hasFDerivAt_taylorLagrangian_psiF`), and `L_2` is not
   stationary with respect to `ψ_n^f` under `(ψ_n^f, û_n^f, v̂_n^f)^* = c_n^f
   (ψ_n^f, û_n^f, v̂_n^f)` for any `(λ_{nn'}^f)^*`
   (`psiF_proportional_ansatz_nonstationary_counterexample`).
-/

public section
noncomputable section

open Filter Topology ContinuousLinearMap

namespace Papers.arxiv_2011_09985

/-! ### 1. Penalty-Gap Chain Rules and Constraint-Block Weights -/

section ChainRulesAndWeights

variable {U V M Z : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup M] [NormedSpace ℝ M]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Fréchet chain rule for the exterior quadratic penalty applied to a smoothed sample-averaged
exceedance gap `x ↦ quadPenalty γ (saaMean mSamples (fun m ↦ logisticSmooth β (g x m)) - α)`. -/
theorem hasFDerivAt_quadPenalty_saaMean_logisticSmooth {X M₀ : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {Mf : ℕ}
    (mSamples : Fin Mf → M₀) (β γ α : ℝ) {g : X → M₀ → ℝ} {Dg : Fin Mf → StrongDual ℝ X} {x₀ : X}
    (hg : ∀ i : Fin Mf, HasFDerivAt (fun x ↦ g x (mSamples i)) (Dg i) x₀) :
    HasFDerivAt
      (fun x ↦ quadPenalty γ (saaMean mSamples (fun m ↦ logisticSmooth β (g x m)) - α))
      ((quadPenaltyDeriv γ (saaMean mSamples (fun m ↦ logisticSmooth β (g x₀ m)) - α) *
          (Mf : ℝ)⁻¹) • ∑ i : Fin Mf, logisticSmoothDeriv β (g x₀ (mSamples i)) • Dg i) x₀ := by
  have hsum : HasFDerivAt (fun x ↦ ∑ i : Fin Mf, logisticSmooth β (g x (mSamples i)))
      (∑ i : Fin Mf, logisticSmoothDeriv β (g x₀ (mSamples i)) • Dg i) x₀ :=
    HasFDerivAt.fun_sum fun i _ ↦
      (hasDerivAt_logisticSmooth β (g x₀ (mSamples i))).comp_hasFDerivAt x₀ (hg i)
  have hgap : HasFDerivAt (fun x ↦ saaMean mSamples (fun m ↦ logisticSmooth β (g x m)) - α)
      ((Mf : ℝ)⁻¹ • ∑ i : Fin Mf, logisticSmoothDeriv β (g x₀ (mSamples i)) • Dg i) x₀ :=
    ((hsum.const_mul ((Mf : ℝ)⁻¹)).sub_const α).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by dsimp only; rw [saaMean_def])
  exact ((hasDerivAt_quadPenalty γ
    (saaMean mSamples (fun m ↦ logisticSmooth β (g x₀ m)) - α)).comp_hasFDerivAt
    x₀ hgap).congr_fderiv (smul_smul _ _ _)

/-- Fréchet chain rule for `quadPenalty γ (taylorSmoothChanceGap ...)` along arbitrary maps
`u`, `vF`, `lamF`, `psiF`, and `z` into the primal arguments of `taylorLRValue`. -/
theorem hasFDerivAt_quadPenalty_taylorSmoothChanceGap {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {Mf Nf : ℕ}
    (f : U × M × Z → ℝ) (R : U × M × Z → StrongDual ℝ V) (Cinv : M →L[ℝ] StrongDual ℝ M)
    (mBar : M) (mSamples : Fin Mf → M) (β γ α : ℝ) (u : X → U) (vF : X → V)
    (lamF : X → Fin Nf → ℝ) (psiF : X → Fin Nf → M) (z : X → Z)
    {Dg : Fin Mf → StrongDual ℝ X} {x₀ : X}
    (hg : ∀ i : Fin Mf, HasFDerivAt
      (fun x ↦ taylorLRValue f R Cinv mBar (u x) (vF x) (lamF x) (psiF x) (z x) (mSamples i))
      (Dg i) x₀) :
    HasFDerivAt
      (fun x ↦ quadPenalty γ
        (taylorSmoothChanceGap f R Cinv mBar mSamples β α (u x) (vF x) (lamF x) (psiF x) (z x)))
      ((quadPenaltyDeriv γ (taylorSmoothChanceGap f R Cinv mBar mSamples β α
          (u x₀) (vF x₀) (lamF x₀) (psiF x₀) (z x₀)) * (Mf : ℝ)⁻¹) •
        ∑ i : Fin Mf, logisticSmoothDeriv β
          (taylorLRValue f R Cinv mBar (u x₀) (vF x₀) (lamF x₀) (psiF x₀) (z x₀)
            (mSamples i)) • Dg i) x₀ := by
  refine ((hasFDerivAt_quadPenalty_saaMean_logisticSmooth mSamples β γ α hg).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by dsimp only; rw [taylorSmoothChanceGap_def])).congr_fderiv ?_
  rw [taylorSmoothChanceGap_def]

/-- Constraint-block spectral multiplier weight `c_n^f` arising from differentiating the penalized
smoothed chance-constraint term with respect to `lamF n`. -/
def taylorEigenWeightF {Mf Nf : ℕ} (f : U × M × Z → ℝ) (R : U × M × Z → StrongDual ℝ V)
    (Cinv : M →L[ℝ] StrongDual ℝ M) (mBar : M) (mSamples : Fin Mf → M) (β γ α : ℝ)
    (u : U) (vF : V) (lamF : Fin Nf → ℝ) (psiF : Fin Nf → M) (z : Z) (n : Fin Nf) : ℝ :=
  quadPenaltyDeriv γ (taylorSmoothChanceGap f R Cinv mBar mSamples β α u vF lamF psiF z) *
    ((2 * (Mf : ℝ))⁻¹ * ∑ i : Fin Mf,
      logisticSmoothDeriv β (taylorLRValue f R Cinv mBar u vF lamF psiF z (mSamples i)) *
        (Cinv (psiF n) (mSamples i - mBar)) ^ 2)

/-- Definitional unfolding of `taylorEigenWeightF`. -/
theorem taylorEigenWeightF_def {Mf Nf : ℕ} (f : U × M × Z → ℝ) (R : U × M × Z → StrongDual ℝ V)
    (Cinv : M →L[ℝ] StrongDual ℝ M) (mBar : M) (mSamples : Fin Mf → M) (β γ α : ℝ)
    (u : U) (vF : V) (lamF : Fin Nf → ℝ) (psiF : Fin Nf → M) (z : Z) (n : Fin Nf) :
    taylorEigenWeightF f R Cinv mBar mSamples β γ α u vF lamF psiF z n =
      quadPenaltyDeriv γ (taylorSmoothChanceGap f R Cinv mBar mSamples β α u vF lamF psiF z) *
        ((2 * (Mf : ℝ))⁻¹ * ∑ i : Fin Mf,
          logisticSmoothDeriv β (taylorLRValue f R Cinv mBar u vF lamF psiF z (mSamples i)) *
            (Cinv (psiF n) (mSamples i - mBar)) ^ 2) := by rfl

/-- Constraint-block weighted sample deviation vector `m^f ∈ M` arising from differentiating the
linear gradient term in `taylorLRValue` with respect to `vF`, `u`, and `z`. -/
def taylorSampleDirectionF {Mf Nf : ℕ} (f : U × M × Z → ℝ) (R : U × M × Z → StrongDual ℝ V)
    (Cinv : M →L[ℝ] StrongDual ℝ M) (mBar : M) (mSamples : Fin Mf → M) (β γ α : ℝ)
    (u : U) (vF : V) (lamF : Fin Nf → ℝ) (psiF : Fin Nf → M) (z : Z) : M :=
  quadPenaltyDeriv γ (taylorSmoothChanceGap f R Cinv mBar mSamples β α u vF lamF psiF z) •
    ((Mf : ℝ)⁻¹ • ∑ i : Fin Mf,
      logisticSmoothDeriv β (taylorLRValue f R Cinv mBar u vF lamF psiF z (mSamples i)) •
        (mSamples i - mBar))

/-- Definitional unfolding of `taylorSampleDirectionF`. -/
theorem taylorSampleDirectionF_def {Mf Nf : ℕ} (f : U × M × Z → ℝ) (R : U × M × Z → StrongDual ℝ V)
    (Cinv : M →L[ℝ] StrongDual ℝ M) (mBar : M) (mSamples : Fin Mf → M) (β γ α : ℝ)
    (u : U) (vF : V) (lamF : Fin Nf → ℝ) (psiF : Fin Nf → M) (z : Z) :
    taylorSampleDirectionF f R Cinv mBar mSamples β γ α u vF lamF psiF z =
      quadPenaltyDeriv γ (taylorSmoothChanceGap f R Cinv mBar mSamples β α u vF lamF psiF z) •
        ((Mf : ℝ)⁻¹ • ∑ i : Fin Mf,
          logisticSmoothDeriv β (taylorLRValue f R Cinv mBar u vF lamF psiF z (mSamples i)) •
            (mSamples i - mBar)) := by rfl

/-- Action of any continuous linear map `T : M →L[ℝ] W` on `taylorSampleDirectionF`. -/
theorem map_taylorSampleDirectionF {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {Mf Nf : ℕ} (T : M →L[ℝ] W) (f : U × M × Z → ℝ) (R : U × M × Z → StrongDual ℝ V)
    (Cinv : M →L[ℝ] StrongDual ℝ M) (mBar : M) (mSamples : Fin Mf → M) (β γ α : ℝ)
    (u : U) (vF : V) (lamF : Fin Nf → ℝ) (psiF : Fin Nf → M) (z : Z) :
    T (taylorSampleDirectionF f R Cinv mBar mSamples β γ α u vF lamF psiF z) =
      (quadPenaltyDeriv γ (taylorSmoothChanceGap f R Cinv mBar mSamples β α u vF lamF psiF z) *
          (Mf : ℝ)⁻¹) • ∑ i : Fin Mf,
        logisticSmoothDeriv β (taylorLRValue f R Cinv mBar u vF lamF psiF z (mSamples i)) •
          T (mSamples i - mBar) := by
  rw [taylorSampleDirectionF_def, map_smul, map_smul, map_sum, smul_smul]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ map_smul T _ _)

/-- Continuous linear functional pairing identity for `taylorSampleDirectionF`. -/
theorem dual_apply_taylorSampleDirectionF {Mf Nf : ℕ} (L : StrongDual ℝ M)
    (f : U × M × Z → ℝ) (R : U × M × Z → StrongDual ℝ V) (Cinv : M →L[ℝ] StrongDual ℝ M)
    (mBar : M) (mSamples : Fin Mf → M) (β γ α : ℝ)
    (u : U) (vF : V) (lamF : Fin Nf → ℝ) (psiF : Fin Nf → M) (z : Z) :
    L (taylorSampleDirectionF f R Cinv mBar mSamples β γ α u vF lamF psiF z) =
      quadPenaltyDeriv γ (taylorSmoothChanceGap f R Cinv mBar mSamples β α u vF lamF psiF z) *
        ((Mf : ℝ)⁻¹ * ∑ i : Fin Mf,
          logisticSmoothDeriv β (taylorLRValue f R Cinv mBar u vF lamF psiF z (mSamples i)) *
            L (mSamples i - mBar)) := by
  rw [map_taylorSampleDirectionF L]; simp only [smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- Constraint-block scalar mean weight `d^f ∈ ℝ` arising from differentiating the zeroth-order
mean term `f (u, mBar, z)` in `taylorLRValue` with respect to `u` and `z`. -/
def taylorMeanWeightF {Mf Nf : ℕ} (f : U × M × Z → ℝ) (R : U × M × Z → StrongDual ℝ V)
    (Cinv : M →L[ℝ] StrongDual ℝ M) (mBar : M) (mSamples : Fin Mf → M) (β γ α : ℝ)
    (u : U) (vF : V) (lamF : Fin Nf → ℝ) (psiF : Fin Nf → M) (z : Z) : ℝ :=
  quadPenaltyDeriv γ (taylorSmoothChanceGap f R Cinv mBar mSamples β α u vF lamF psiF z) *
    ((Mf : ℝ)⁻¹ * ∑ i : Fin Mf,
      logisticSmoothDeriv β (taylorLRValue f R Cinv mBar u vF lamF psiF z (mSamples i)))

/-- Definitional unfolding of `taylorMeanWeightF`. -/
theorem taylorMeanWeightF_def {Mf Nf : ℕ} (f : U × M × Z → ℝ) (R : U × M × Z → StrongDual ℝ V)
    (Cinv : M →L[ℝ] StrongDual ℝ M) (mBar : M) (mSamples : Fin Mf → M) (β γ α : ℝ)
    (u : U) (vF : V) (lamF : Fin Nf → ℝ) (psiF : Fin Nf → M) (z : Z) :
    taylorMeanWeightF f R Cinv mBar mSamples β γ α u vF lamF psiF z =
      quadPenaltyDeriv γ (taylorSmoothChanceGap f R Cinv mBar mSamples β α u vF lamF psiF z) *
        ((Mf : ℝ)⁻¹ * ∑ i : Fin Mf,
          logisticSmoothDeriv β (taylorLRValue f R Cinv mBar u vF lamF psiF z (mSamples i))) := by
  rfl

/-- Partial Fréchet derivative functional of the penalized chance-constraint cost term
`psi' ↦ quadPenalty γ (taylorSmoothChanceGap ... (Function.update psiF n psi') z)` at `psiF n`. -/
def taylorPsiFCostGrad {Mf Nf : ℕ} (f : U × M × Z → ℝ) (R : U × M × Z → StrongDual ℝ V)
    (Cinv : M →L[ℝ] StrongDual ℝ M) (mBar : M) (mSamples : Fin Mf → M) (β γ α : ℝ)
    (u : U) (vF : V) (lamF : Fin Nf → ℝ) (psiF : Fin Nf → M) (z : Z) (n : Fin Nf) :
    StrongDual ℝ M :=
  (lamF n * quadPenaltyDeriv γ
      (taylorSmoothChanceGap f R Cinv mBar mSamples β α u vF lamF psiF z) * (Mf : ℝ)⁻¹) •
    ∑ i : Fin Mf,
      (logisticSmoothDeriv β (taylorLRValue f R Cinv mBar u vF lamF psiF z (mSamples i)) *
        Cinv (psiF n) (mSamples i - mBar)) • ((apply ℝ ℝ (mSamples i - mBar)).comp Cinv)

/-- Definitional unfolding of `taylorPsiFCostGrad`. -/
theorem taylorPsiFCostGrad_def {Mf Nf : ℕ} (f : U × M × Z → ℝ) (R : U × M × Z → StrongDual ℝ V)
    (Cinv : M →L[ℝ] StrongDual ℝ M) (mBar : M) (mSamples : Fin Mf → M) (β γ α : ℝ)
    (u : U) (vF : V) (lamF : Fin Nf → ℝ) (psiF : Fin Nf → M) (z : Z) (n : Fin Nf) :
    taylorPsiFCostGrad f R Cinv mBar mSamples β γ α u vF lamF psiF z n =
      (lamF n * quadPenaltyDeriv γ
          (taylorSmoothChanceGap f R Cinv mBar mSamples β α u vF lamF psiF z) * (Mf : ℝ)⁻¹) •
        ∑ i : Fin Mf,
          (logisticSmoothDeriv β (taylorLRValue f R Cinv mBar u vF lamF psiF z (mSamples i)) *
            Cinv (psiF n) (mSamples i - mBar)) •
            ((apply ℝ ℝ (mSamples i - mBar)).comp Cinv) := by rfl

@[simp]
theorem taylorPsiFCostGrad_apply {Mf Nf : ℕ} (f : U × M × Z → ℝ) (R : U × M × Z → StrongDual ℝ V)
    (Cinv : M →L[ℝ] StrongDual ℝ M) (mBar : M) (mSamples : Fin Mf → M) (β γ α : ℝ)
    (u : U) (vF : V) (lamF : Fin Nf → ℝ) (psiF : Fin Nf → M) (z : Z) (n : Fin Nf) (psiTilde : M) :
    taylorPsiFCostGrad f R Cinv mBar mSamples β γ α u vF lamF psiF z n psiTilde =
      (lamF n * quadPenaltyDeriv γ
          (taylorSmoothChanceGap f R Cinv mBar mSamples β α u vF lamF psiF z) * (Mf : ℝ)⁻¹) *
        ∑ i : Fin Mf,
          logisticSmoothDeriv β (taylorLRValue f R Cinv mBar u vF lamF psiF z (mSamples i)) *
            Cinv (psiF n) (mSamples i - mBar) * Cinv psiTilde (mSamples i - mBar) := by
  simp [taylorPsiFCostGrad_def, smul_eq_mul, mul_assoc]

private lemma hasFDerivAt_sum_update_local {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Fin N → E → ℝ) (v : Fin N → E) (n : Fin N) {L : StrongDual ℝ E}
    (hFn : HasFDerivAt (F n) L (v n)) :
    HasFDerivAt (fun x' ↦ ∑ k : Fin N, F k (Function.update v n x' k)) L (v n) := by
  classical
  refine (hFn.add_const (∑ k ∈ Finset.univ.erase n, F k (v k))).congr_of_eventuallyEq
    (Eventually.of_forall fun x' ↦ ?_)
  dsimp only; rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n), Function.update_self]
  exact congrArg (F n x' + ·) (Finset.sum_congr rfl fun k hk ↦ by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)])

end ChainRulesAndWeights

/-! ### 2. Constraint-Block Multiplier Variations (`lamF`, `vHatF`, `uHatF`, `vF`) -/

section FBlockVariations

variable {U V M Z : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup M] [NormedSpace ℝ M]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Partial derivative of `taylorLagrangian` with respect to `eigF.lam n`, equal to
`taylorEigenWeightF ... n - Cinv (eigF.psi n) (eigFStar.psiStar n)`. -/
theorem hasDerivAt_taylorLagrangian_lamF {Mf Nq Nf : ℕ} (q f : U × M × Z → ℝ) (P : Z → ℝ)
    (R : U × M × Z → StrongDual ℝ V) (Cinv : M →L[ℝ] StrongDual ℝ M) (mBar : M)
    (mSamples : Fin Mf → M) (β γ α : ℝ) (z : Z) (u : U) (vStar vQ : V) (uQStar : U)
    (eigQ : EigenBlockPrimal U V M Nq) (eigQStar : EigenBlockDual U V M Nq) (vF : V) (uFStar : U)
    (eigF : EigenBlockPrimal U V M Nf) (eigFStar : EigenBlockDual U V M Nf) (n : Fin Nf) :
    HasDerivAt
      (fun lam' ↦ taylorLagrangian q f P R Cinv mBar mSamples β γ α z u vStar vQ uQStar
        eigQ eigQStar vF uFStar { eigF with lam := Function.update eigF.lam n lam' } eigFStar)
      (taylorEigenWeightF f R Cinv mBar mSamples β γ α u vF eigF.lam eigF.psi z n -
        Cinv (eigF.psi n) (eigFStar.psiStar n)) (eigF.lam n) := by
  have hg : ∀ i : Fin Mf, HasFDerivAt
      (fun lam' : ℝ ↦ taylorLRValue f R Cinv mBar u vF
        (Function.update eigF.lam n lam') eigF.psi z (mSamples i))
      (((1 / 2 : ℝ) * (Cinv (eigF.psi n) (mSamples i - mBar)) ^ 2) • ContinuousLinearMap.id ℝ ℝ)
      (eigF.lam n) := fun i ↦ by
    let c := (Cinv (eigF.psi n) (mSamples i - mBar)) ^ 2
    have hsum := hasFDerivAt_sum_update_local
      (fun k lam' ↦ lam' * (Cinv (eigF.psi k) (mSamples i - mBar)) ^ 2) eigF.lam n
      ((c • ContinuousLinearMap.id ℝ ℝ).hasFDerivAt.congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by
          dsimp only; rw [smul_apply, id_apply, smul_eq_mul, mul_comm]))
    refine (((hsum.const_mul (1 / 2 : ℝ)).const_add
      (f (u, mBar, z) + reducedGradM f R u vF mBar z (mSamples i - mBar))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ ?_)).congr_fderiv (smul_smul _ _ _)
    dsimp only; rw [taylorLRValue_def, taylorLowRankQuad_def]
  have hpen : HasDerivAt
      (fun lam' ↦ quadPenalty γ (taylorSmoothChanceGap f R Cinv mBar mSamples β α u vF
        (Function.update eigF.lam n lam') eigF.psi z))
      (taylorEigenWeightF f R Cinv mBar mSamples β γ α u vF eigF.lam eigF.psi z n)
      (eigF.lam n) := by
    refine (hasFDerivAt_quadPenalty_taylorSmoothChanceGap f R Cinv mBar mSamples β γ α
      (fun _ ↦ u) (fun _ ↦ vF) (fun lam' ↦ Function.update eigF.lam n lam') (fun _ ↦ eigF.psi)
      (fun _ ↦ z) hg).hasDerivAt.congr_deriv ?_
    simp only [Function.update_eq_self, smul_apply, sum_apply, id_apply, smul_eq_mul, mul_one]
    rw [taylorEigenWeightF_def, mul_inv]; simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hblock := hasDerivAt_eigenBlockPairing_lam f R Cinv u mBar z vF uFStar eigF eigFStar n
  refine (((hpen.add hblock).add_const
    (q (u, mBar, z) + (1 / 2 : ℝ) * (∑ k : Fin Nq, eigQ.lam k) + P z + R (u, mBar, z) vStar +
      eigenBlockPairing q R Cinv u mBar z vQ uQStar eigQ eigQStar)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ ?_)).congr_deriv (by ring)
  simp only [Pi.add_apply, taylorLagrangian_def, taylorCostApprox_def]; ring

/-- Proportional multiplier condition `(ψ_n^f)^* = c_n^f • ψ_n^f`: when
`Cinv (eigF.psi n) (eigF.psi n) = 1`, the `lamF n` derivative of `taylorLagrangian` vanishes. -/
theorem deriv_taylorLagrangian_lamF_eq_zero_of_weight {Mf Nq Nf : ℕ} (q f : U × M × Z → ℝ)
    (P : Z → ℝ) (R : U × M × Z → StrongDual ℝ V) (Cinv : M →L[ℝ] StrongDual ℝ M) (mBar : M)
    (mSamples : Fin Mf → M) (β γ α : ℝ) (z : Z) (u : U) (vStar vQ : V) (uQStar : U)
    (eigQ : EigenBlockPrimal U V M Nq) (eigQStar : EigenBlockDual U V M Nq) (vF : V) (uFStar : U)
    (eigF : EigenBlockPrimal U V M Nf) (eigFStar : EigenBlockDual U V M Nf) (n : Fin Nf)
    (hnorm : Cinv (eigF.psi n) (eigF.psi n) = 1)
    (hpsiStar : eigFStar.psiStar n =
      taylorEigenWeightF f R Cinv mBar mSamples β γ α u vF eigF.lam eigF.psi z n • eigF.psi n) :
    deriv (fun lam' ↦ taylorLagrangian q f P R Cinv mBar mSamples β γ α z u vStar vQ uQStar
      eigQ eigQStar vF uFStar { eigF with lam := Function.update eigF.lam n lam' } eigFStar)
      (eigF.lam n) = 0 := by
  rw [(hasDerivAt_taylorLagrangian_lamF q f P R Cinv mBar mSamples β γ α z u vStar
    vQ uQStar eigQ eigQStar vF uFStar eigF eigFStar n).deriv, hpsiStar, map_smul, smul_eq_mul,
    hnorm, mul_one, sub_self]

/-- Partial Fréchet derivative of `taylorLagrangian` with respect to `eigF.vHat n`. -/
theorem hasFDerivAt_taylorLagrangian_vHatF {Mf Nq Nf : ℕ} (q f : U × M × Z → ℝ) (P : Z → ℝ)
    (R : U × M × Z → StrongDual ℝ V) (Cinv : M →L[ℝ] StrongDual ℝ M) (mBar : M)
    (mSamples : Fin Mf → M) (β γ α : ℝ) (z : Z) (u : U) (vStar vQ : V) (uQStar : U)
    (eigQ : EigenBlockPrimal U V M Nq) (eigQStar : EigenBlockDual U V M Nq) (vF : V) (uFStar : U)
    (eigF : EigenBlockPrimal U V M Nf) (eigFStar : EigenBlockDual U V M Nf) (n : Fin Nf) :
    HasFDerivAt
      (fun vHat' ↦ taylorLagrangian q f P R Cinv mBar mSamples β γ α z u vStar vQ uQStar
        eigQ eigQStar vF uFStar { eigF with vHat := Function.update eigF.vHat n vHat' } eigFStar)
      (partial3M R u mBar z (eigFStar.psiStar n) + partial3U R u mBar z (eigFStar.uHatStar n))
      (eigF.vHat n) := by
  have hblock := hasFDerivAt_eigenBlockPairing_vHat f R Cinv u mBar z vF uFStar eigF eigFStar n
  exact (hblock.const_add (taylorCostApprox q f P R Cinv mBar mSamples β γ α u vF eigQ.lam
    eigF.lam eigF.psi z + R (u, mBar, z) vStar +
    eigenBlockPairing q R Cinv u mBar z vQ uQStar eigQ eigQStar)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by dsimp only; rw [taylorLagrangian_def])

/-- Stationarity of `taylorLagrangian` with respect to `eigF.vHat n` is equivalent to the
incremental forward multiplier equation
`∀ vTilde, ∂_u R(u, mBar, z) (û_n^f)^* vTilde = - ∂_m R(u, mBar, z) (ψ_n^f)^* vTilde`. -/
theorem fderiv_taylorLagrangian_vHatF_eq_zero_iff {Mf Nq Nf : ℕ} (q f : U × M × Z → ℝ)
    (P : Z → ℝ) (R : U × M × Z → StrongDual ℝ V) (Cinv : M →L[ℝ] StrongDual ℝ M) (mBar : M)
    (mSamples : Fin Mf → M) (β γ α : ℝ) (z : Z) (u : U) (vStar vQ : V) (uQStar : U)
    (eigQ : EigenBlockPrimal U V M Nq) (eigQStar : EigenBlockDual U V M Nq) (vF : V) (uFStar : U)
    (eigF : EigenBlockPrimal U V M Nf) (eigFStar : EigenBlockDual U V M Nf) (n : Fin Nf) :
    fderiv ℝ (fun vHat' ↦ taylorLagrangian q f P R Cinv mBar mSamples β γ α z u vStar vQ uQStar
        eigQ eigQStar vF uFStar { eigF with vHat := Function.update eigF.vHat n vHat' } eigFStar)
        (eigF.vHat n) = 0 ↔
      ∀ vTilde : V, partial3U R u mBar z (eigFStar.uHatStar n) vTilde =
        -partial3M R u mBar z (eigFStar.psiStar n) vTilde := by
  rw [(hasFDerivAt_taylorLagrangian_vHatF q f P R Cinv mBar mSamples β γ α z u vStar
    vQ uQStar eigQ eigQStar vF uFStar eigF eigFStar n).fderiv]
  refine ⟨fun h vTilde ↦ ?_, fun h ↦ ?_⟩
  · have hv := congrArg (fun L : StrongDual ℝ V ↦ L vTilde) h
    simp only [add_apply, zero_apply] at hv; linarith
  · ext vTilde; simp only [add_apply, zero_apply, h vTilde, add_neg_cancel]

/-- Proportional multiplier condition `(û_n^f)^* = c_n^f • û_n^f`: when
`(ψ_n^f)^* = c_n^f • ψ_n^f` and `û_n^f` solves the incremental forward state equation, the
`vHatF n` variation vanishes. -/
theorem fderiv_taylorLagrangian_vHatF_eq_zero_of_weight {Mf Nq Nf : ℕ} (q f : U × M × Z → ℝ)
    (P : Z → ℝ) (R : U × M × Z → StrongDual ℝ V) (Cinv : M →L[ℝ] StrongDual ℝ M) (mBar : M)
    (mSamples : Fin Mf → M) (β γ α : ℝ) (z : Z) (u : U) (vStar vQ : V) (uQStar : U)
    (eigQ : EigenBlockPrimal U V M Nq) (eigQStar : EigenBlockDual U V M Nq) (vF : V) (uFStar : U)
    (eigF : EigenBlockPrimal U V M Nf) (eigFStar : EigenBlockDual U V M Nf) (n : Fin Nf)
    (hincFwd : ∀ vTilde : V,
      partial3U R u mBar z (eigF.uHat n) vTilde = -partial3M R u mBar z (eigF.psi n) vTilde)
    (hpsiStar : eigFStar.psiStar n =
      taylorEigenWeightF f R Cinv mBar mSamples β γ α u vF eigF.lam eigF.psi z n • eigF.psi n)
    (huHatStar : eigFStar.uHatStar n =
      taylorEigenWeightF f R Cinv mBar mSamples β γ α u vF eigF.lam eigF.psi z n • eigF.uHat n) :
    fderiv ℝ (fun vHat' ↦ taylorLagrangian q f P R Cinv mBar mSamples β γ α z u vStar vQ uQStar
      eigQ eigQStar vF uFStar { eigF with vHat := Function.update eigF.vHat n vHat' } eigFStar)
      (eigF.vHat n) = 0 := by
  rw [fderiv_taylorLagrangian_vHatF_eq_zero_iff]
  intro vTilde
  rw [hpsiStar, huHatStar, map_smul, map_smul, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    hincFwd vTilde]; ring

/-- Partial Fréchet derivative of `taylorLagrangian` with respect to `eigF.uHat n` for `C²` maps
`f` and `R`. -/
theorem hasFDerivAt_taylorLagrangian_uHatF {Mf Nq Nf : ℕ} (q : U × M × Z → ℝ)
    {f : U × M × Z → ℝ} (P : Z → ℝ) {R : U × M × Z → StrongDual ℝ V}
    (Cinv : M →L[ℝ] StrongDual ℝ M) (mBar : M) (mSamples : Fin Mf → M) (β γ α : ℝ)
    {z : Z} {u : U} (vStar vQ : V) (uQStar : U)
    (eigQ : EigenBlockPrimal U V M Nq) (eigQStar : EigenBlockDual U V M Nq) (vF : V) (uFStar : U)
    (eigF : EigenBlockPrimal U V M Nf) (eigFStar : EigenBlockDual U V M Nf) (n : Fin Nf)
    (hf : ContDiffAt ℝ 2 f (u, mBar, z)) (hR : ContDiffAt ℝ 2 R (u, mBar, z)) :
    HasFDerivAt
      (fun uHat' ↦ taylorLagrangian q f P R Cinv mBar mSamples β γ α z u vStar vQ uQStar
        eigQ eigQStar vF uFStar { eigF with uHat := Function.update eigF.uHat n uHat' } eigFStar)
      (eigenBlockUHatGrad f R u vF mBar z (eigFStar.psiStar n) (eigFStar.uHatStar n)
        (eigFStar.vHatStar n)) (eigF.uHat n) := by
  have hblock := hasFDerivAt_eigenBlockPairing_uHat Cinv vF uFStar eigF eigFStar n hf hR
  exact (hblock.const_add (taylorCostApprox q f P R Cinv mBar mSamples β γ α u vF eigQ.lam
    eigF.lam eigF.psi z + R (u, mBar, z) vStar +
    eigenBlockPairing q R Cinv u mBar z vQ uQStar eigQ eigQStar)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ by dsimp only; rw [taylorLagrangian_def])

/-- Stationarity of `taylorLagrangian` with respect to `eigF.uHat n` is equivalent to the
incremental adjoint multiplier equation for `(v̂_n^f)^*`, involving `secondDir f` (rather than
`secondDir q`) on `(eigFStar.uHatStar n, 0, 0)`. -/
theorem fderiv_taylorLagrangian_uHatF_eq_zero_iff {Mf Nq Nf : ℕ} (q : U × M × Z → ℝ)
    {f : U × M × Z → ℝ} (P : Z → ℝ) {R : U × M × Z → StrongDual ℝ V}
    (Cinv : M →L[ℝ] StrongDual ℝ M) (mBar : M) (mSamples : Fin Mf → M) (β γ α : ℝ)
    {z : Z} {u : U} (vStar vQ : V) (uQStar : U)
    (eigQ : EigenBlockPrimal U V M Nq) (eigQStar : EigenBlockDual U V M Nq) (vF : V) (uFStar : U)
    (eigF : EigenBlockPrimal U V M Nf) (eigFStar : EigenBlockDual U V M Nf) (n : Fin Nf)
    (hf : ContDiffAt ℝ 2 f (u, mBar, z)) (hR : ContDiffAt ℝ 2 R (u, mBar, z)) :
    fderiv ℝ (fun uHat' ↦ taylorLagrangian q f P R Cinv mBar mSamples β γ α z u vStar vQ uQStar
        eigQ eigQStar vF uFStar { eigF with uHat := Function.update eigF.uHat n uHat' } eigFStar)
        (eigF.uHat n) = 0 ↔
      ∀ uTilde : U, partial3U R u mBar z uTilde (eigFStar.vHatStar n) =
        -(secondDir R (u, mBar, z) (eigFStar.uHatStar n, 0, 0) (uTilde, 0, 0) vF +
          secondDir f (u, mBar, z) (eigFStar.uHatStar n, 0, 0) (uTilde, 0, 0) +
          secondDir R (u, mBar, z) (0, eigFStar.psiStar n, 0) (uTilde, 0, 0) vF +
          secondDir f (u, mBar, z) (0, eigFStar.psiStar n, 0) (uTilde, 0, 0)) := by
  rw [(hasFDerivAt_taylorLagrangian_uHatF q P Cinv mBar mSamples β γ α vStar
    vQ uQStar eigQ eigQStar vF uFStar eigF eigFStar n hf hR).fderiv]
  refine ⟨fun h uTilde ↦ ?_, fun h ↦ ?_⟩
  · have hu := congrArg (fun L : StrongDual ℝ U ↦ L uTilde) h
    rw [eigenBlockUHatGrad_apply, zero_apply] at hu; linarith
  · ext uTilde; rw [eigenBlockUHatGrad_apply, zero_apply, h uTilde]; ring

/-- Proportional multiplier condition `(v̂_n^f)^* = c_n^f • v̂_n^f`: when
`(ψ_n^f)^* = c_n^f • ψ_n^f`, `(û_n^f)^* = c_n^f • û_n^f`, and `v̂_n^f` solves the incremental
adjoint equation for `f`, the `uHatF n` variation vanishes. -/
theorem fderiv_taylorLagrangian_uHatF_eq_zero_of_weight {Mf Nq Nf : ℕ} (q : U × M × Z → ℝ)
    {f : U × M × Z → ℝ} (P : Z → ℝ) {R : U × M × Z → StrongDual ℝ V}
    (Cinv : M →L[ℝ] StrongDual ℝ M) (mBar : M) (mSamples : Fin Mf → M) (β γ α : ℝ)
    {z : Z} {u : U} (vStar vQ : V) (uQStar : U)
    (eigQ : EigenBlockPrimal U V M Nq) (eigQStar : EigenBlockDual U V M Nq) (vF : V) (uFStar : U)
    (eigF : EigenBlockPrimal U V M Nf) (eigFStar : EigenBlockDual U V M Nf) (n : Fin Nf)
    (hf : ContDiffAt ℝ 2 f (u, mBar, z)) (hR : ContDiffAt ℝ 2 R (u, mBar, z))
    (hincAdj : ∀ uTilde : U, partial3U R u mBar z uTilde (eigF.vHat n) =
      -(secondDir R (u, mBar, z) (eigF.uHat n, 0, 0) (uTilde, 0, 0) vF +
        secondDir f (u, mBar, z) (eigF.uHat n, 0, 0) (uTilde, 0, 0) +
        secondDir R (u, mBar, z) (0, eigF.psi n, 0) (uTilde, 0, 0) vF +
        secondDir f (u, mBar, z) (0, eigF.psi n, 0) (uTilde, 0, 0)))
    (hpsiStar : eigFStar.psiStar n =
      taylorEigenWeightF f R Cinv mBar mSamples β γ α u vF eigF.lam eigF.psi z n • eigF.psi n)
    (huHatStar : eigFStar.uHatStar n =
      taylorEigenWeightF f R Cinv mBar mSamples β γ α u vF eigF.lam eigF.psi z n • eigF.uHat n)
    (hvHatStar : eigFStar.vHatStar n =
      taylorEigenWeightF f R Cinv mBar mSamples β γ α u vF eigF.lam eigF.psi z n • eigF.vHat n) :
    fderiv ℝ (fun uHat' ↦ taylorLagrangian q f P R Cinv mBar mSamples β γ α z u vStar vQ uQStar
      eigQ eigQStar vF uFStar { eigF with uHat := Function.update eigF.uHat n uHat' } eigFStar)
      (eigF.uHat n) = 0 := by
  set c := taylorEigenWeightF f R Cinv mBar mSamples β γ α u vF eigF.lam eigF.psi z n
  rw [fderiv_taylorLagrangian_uHatF_eq_zero_iff q P Cinv mBar mSamples β γ α vStar
    vQ uQStar eigQ eigQStar vF uFStar eigF eigFStar n hf hR]
  intro uTilde
  rw [hpsiStar, huHatStar, hvHatStar, map_smul, smul_eq_mul]
  have hu0 : ((c • eigF.uHat n : U), (0 : M), (0 : Z)) = c • (eigF.uHat n, 0, 0) := by ext <;> simp
  have hp0 : ((0 : U), (c • eigF.psi n : M), (0 : Z)) = c • (0, eigF.psi n, 0) := by ext <;> simp
  rw [hu0, hp0]; simp only [secondDir_smul_left, smul_apply, smul_eq_mul, hincAdj uTilde]; ring

/-- Partial Fréchet derivative of `taylorLagrangian` with respect to the constraint adjoint `vF`,
combining `partial3M R u mBar z (taylorSampleDirectionF ...)` and `eigenBlockVGrad`. -/
theorem hasFDerivAt_taylorLagrangian_vF {Mf Nq Nf : ℕ} (q f : U × M × Z → ℝ) (P : Z → ℝ)
    (R : U × M × Z → StrongDual ℝ V) (Cinv : M →L[ℝ] StrongDual ℝ M) (mBar : M)
    (mSamples : Fin Mf → M) (β γ α : ℝ) (z : Z) (u : U) (vStar vQ : V) (uQStar : U)
    (eigQ : EigenBlockPrimal U V M Nq) (eigQStar : EigenBlockDual U V M Nq) (vF : V) (uFStar : U)
    (eigF : EigenBlockPrimal U V M Nf) (eigFStar : EigenBlockDual U V M Nf) :
    HasFDerivAt
      (fun vF' ↦ taylorLagrangian q f P R Cinv mBar mSamples β γ α z u vStar vQ uQStar
        eigQ eigQStar vF' uFStar eigF eigFStar)
      (partial3M R u mBar z
          (taylorSampleDirectionF f R Cinv mBar mSamples β γ α u vF eigF.lam eigF.psi z) +
        eigenBlockVGrad R u mBar z uFStar eigF eigFStar) vF := by
  have hg : ∀ i : Fin Mf, HasFDerivAt
      (fun vF' ↦ taylorLRValue f R Cinv mBar u vF' eigF.lam eigF.psi z (mSamples i))
      (partial3M R u mBar z (mSamples i - mBar)) vF := fun i ↦
    ((partial3M R u mBar z (mSamples i - mBar)).hasFDerivAt.add_const
      (f (u, mBar, z) + partial3M f u mBar z (mSamples i - mBar) + (1 / 2 : ℝ) * ∑ k : Fin Nf,
        eigF.lam k * (Cinv (eigF.psi k) (mSamples i - mBar)) ^ 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by
        dsimp only; rw [taylorLRValue_def, taylorLowRankQuad_def, reducedGradM_apply]; ring)
  have hpen := (hasFDerivAt_quadPenalty_taylorSmoothChanceGap f R Cinv mBar mSamples β γ α
    (fun _ ↦ u) (fun vF' ↦ vF') (fun _ ↦ eigF.lam) (fun _ ↦ eigF.psi) (fun _ ↦ z)
    hg).congr_fderiv (map_taylorSampleDirectionF (partial3M R u mBar z) f R Cinv mBar mSamples
      β γ α u vF eigF.lam eigF.psi z).symm
  have hblock := hasFDerivAt_eigenBlockPairing_v f R Cinv u mBar z vF uFStar eigF eigFStar
  refine ((hpen.fun_add hblock).add_const
    (q (u, mBar, z) + (1 / 2 : ℝ) * (∑ k : Fin Nq, eigQ.lam k) + P z + R (u, mBar, z) vStar +
      eigenBlockPairing q R Cinv u mBar z vQ uQStar eigQ eigQStar)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ ?_)
  dsimp only; rw [taylorLagrangian_def, taylorCostApprox_def]; ring

/-- Stationarity of `taylorLagrangian` with respect to `vF` recovers the linearized state-like
multiplier equation for `(u^f)^*` driven by `taylorSampleDirectionF`. -/
theorem fderiv_taylorLagrangian_vF_eq_zero_iff {Mf Nq Nf : ℕ} (q f : U × M × Z → ℝ) (P : Z → ℝ)
    (R : U × M × Z → StrongDual ℝ V) (Cinv : M →L[ℝ] StrongDual ℝ M) (mBar : M)
    (mSamples : Fin Mf → M) (β γ α : ℝ) (z : Z) (u : U) (vStar vQ : V) (uQStar : U)
    (eigQ : EigenBlockPrimal U V M Nq) (eigQStar : EigenBlockDual U V M Nq) (vF : V) (uFStar : U)
    (eigF : EigenBlockPrimal U V M Nf) (eigFStar : EigenBlockDual U V M Nf) :
    fderiv ℝ (fun vF' ↦ taylorLagrangian q f P R Cinv mBar mSamples β γ α z u vStar vQ uQStar
        eigQ eigQStar vF' uFStar eigF eigFStar) vF = 0 ↔
      ∀ vTilde : V, partial3U R u mBar z uFStar vTilde =
        -(∑ n : Fin Nf,
            (secondDir R (u, mBar, z) (eigF.uHat n, 0, 0) (0, eigFStar.psiStar n, 0) vTilde +
              secondDir R (u, mBar, z) (0, eigF.psi n, 0) (0, eigFStar.psiStar n, 0) vTilde)) -
          (∑ n : Fin Nf,
            (secondDir R (u, mBar, z) (eigF.uHat n, 0, 0) (eigFStar.uHatStar n, 0, 0) vTilde +
              secondDir R (u, mBar, z) (0, eigF.psi n, 0) (eigFStar.uHatStar n, 0, 0) vTilde)) -
          partial3M R u mBar z
            (taylorSampleDirectionF f R Cinv mBar mSamples β γ α u vF eigF.lam eigF.psi z)
            vTilde := by
  rw [(hasFDerivAt_taylorLagrangian_vF q f P R Cinv mBar mSamples β γ α z u vStar
    vQ uQStar eigQ eigQStar vF uFStar eigF eigFStar).fderiv]
  refine ⟨fun h vTilde ↦ ?_, fun h ↦ ?_⟩
  · have hv := congrArg (fun L : StrongDual ℝ V ↦ L vTilde) h
    simp only [add_apply, eigenBlockVGrad_apply, zero_apply] at hv; linarith
  · ext vTilde; simp only [add_apply, eigenBlockVGrad_apply, zero_apply, h vTilde]; ring

end FBlockVariations

/-! ### 3. Constraint Eigenvector Variation (`psiF`) and Counterexamples -/

section PsiFAndCounterexamples

variable {U V M Z : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup M] [NormedSpace ℝ M]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Partial Fréchet derivative of `taylorLagrangian` with respect to `eigF.psi n` for `C²` maps
`f` and `R`, equal to the sum of `taylorPsiFCostGrad` and `eigenBlockPsiGrad`. -/
theorem hasFDerivAt_taylorLagrangian_psiF {Mf Nq Nf : ℕ} (q : U × M × Z → ℝ)
    {f : U × M × Z → ℝ} (P : Z → ℝ) {R : U × M × Z → StrongDual ℝ V}
    (Cinv : M →L[ℝ] StrongDual ℝ M) (mBar : M) (mSamples : Fin Mf → M) (β γ α : ℝ)
    {z : Z} {u : U} (vStar vQ : V) (uQStar : U)
    (eigQ : EigenBlockPrimal U V M Nq) (eigQStar : EigenBlockDual U V M Nq) (vF : V) (uFStar : U)
    (eigF : EigenBlockPrimal U V M Nf) (eigFStar : EigenBlockDual U V M Nf) (n : Fin Nf)
    (hf : ContDiffAt ℝ 2 f (u, mBar, z)) (hR : ContDiffAt ℝ 2 R (u, mBar, z)) :
    HasFDerivAt
      (fun psi' ↦ taylorLagrangian q f P R Cinv mBar mSamples β γ α z u vStar vQ uQStar
        eigQ eigQStar vF uFStar { eigF with psi := Function.update eigF.psi n psi' } eigFStar)
      (taylorPsiFCostGrad f R Cinv mBar mSamples β γ α u vF eigF.lam eigF.psi z n +
        eigenBlockPsiGrad f R Cinv u vF mBar z eigF eigFStar n) (eigF.psi n) := by
  have hg : ∀ i : Fin Mf, HasFDerivAt
      (fun psi' ↦ taylorLRValue f R Cinv mBar u vF eigF.lam
        (Function.update eigF.psi n psi') z (mSamples i))
      ((eigF.lam n * Cinv (eigF.psi n) (mSamples i - mBar)) •
        ((apply ℝ ℝ (mSamples i - mBar)).comp Cinv)) (eigF.psi n) := fun i ↦ by
    let Li : StrongDual ℝ M := (apply ℝ ℝ (mSamples i - mBar)).comp Cinv
    have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * Li (eigF.psi n)) (Li (eigF.psi n)) := by
      simpa [pow_one] using hasDerivAt_pow 2 (Li (eigF.psi n))
    have hsq : HasFDerivAt (fun psi' : M ↦ eigF.lam n * (Li psi') ^ 2)
        ((eigF.lam n * (2 * Li (eigF.psi n))) • Li) (eigF.psi n) :=
      ((hp.const_mul (eigF.lam n)).comp_hasFDerivAt (eigF.psi n) Li.hasFDerivAt).congr_fderiv
        (by ext; simp [mul_assoc])
    have hsum := hasFDerivAt_sum_update_local
      (fun k psi' ↦ eigF.lam k * (Cinv psi' (mSamples i - mBar)) ^ 2) eigF.psi n hsq
    refine (((hsum.const_mul (1 / 2 : ℝ)).const_add
      (f (u, mBar, z) + reducedGradM f R u vF mBar z (mSamples i - mBar))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ ?_)).congr_fderiv ?_
    · dsimp only; rw [taylorLRValue_def, taylorLowRankQuad_def]
    · ext psiTilde; dsimp only [Li]; simp only [smul_apply, comp_apply, apply_apply, smul_eq_mul]
      ring
  have hpen : HasFDerivAt
      (fun psi' ↦ quadPenalty γ (taylorSmoothChanceGap f R Cinv mBar mSamples β α u vF eigF.lam
        (Function.update eigF.psi n psi') z))
      (taylorPsiFCostGrad f R Cinv mBar mSamples β γ α u vF eigF.lam eigF.psi z n)
      (eigF.psi n) := by
    refine (hasFDerivAt_quadPenalty_taylorSmoothChanceGap f R Cinv mBar mSamples β γ α
      (fun _ ↦ u) (fun _ ↦ vF) (fun _ ↦ eigF.lam) (fun psi' ↦ Function.update eigF.psi n psi')
      (fun _ ↦ z) hg).congr_fderiv ?_
    ext psiTilde
    simp only [Function.update_eq_self, taylorPsiFCostGrad_apply, smul_apply, sum_apply,
      comp_apply, apply_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hblock := hasFDerivAt_eigenBlockPairing_psi Cinv vF uFStar eigF eigFStar n hf hR
  refine ((hpen.fun_add hblock).add_const
    (q (u, mBar, z) + (1 / 2 : ℝ) * (∑ k : Fin Nq, eigQ.lam k) + P z + R (u, mBar, z) vStar +
      eigenBlockPairing q R Cinv u mBar z vQ uQStar eigQ eigQStar)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ ?_)
  dsimp only; rw [taylorLagrangian_def, taylorCostApprox_def]; ring

/-- Under proportional multipliers `c • (eig.psi n, eig.uHat n, eig.vHat n)`, symmetric `Cinv`, and
the generalized eigenproblem, `eigenBlockPsiGrad` reduces to the `lamStar` combination. -/
theorem eigenBlockPsiGrad_apply_of_scaled {N : ℕ} {g : U × M × Z → ℝ}
    {R : U × M × Z → StrongDual ℝ V} {Cinv : M →L[ℝ] StrongDual ℝ M}
    {u : U} {v : V} {mBar : M} {z : Z}
    {eig : EigenBlockPrimal U V M N} {eigStar : EigenBlockDual U V M N} {n : Fin N} {c : ℝ}
    (hCinv : ∀ m₁ m₂ : M, Cinv m₁ m₂ = Cinv m₂ m₁)
    (heig : ∀ mTilde : M,
      hessianAction3 g R u v mBar z (eig.uHat n) (eig.vHat n) (eig.psi n) mTilde =
        eig.lam n * Cinv (eig.psi n) mTilde)
    (hpsi : eigStar.psiStar n = c • eig.psi n) (huHat : eigStar.uHatStar n = c • eig.uHat n)
    (hvHat : eigStar.vHatStar n = c • eig.vHat n) (psiTilde : M) :
    eigenBlockPsiGrad g R Cinv u v mBar z eig eigStar n psiTilde =
      ∑ k : Fin N, (eigStar.lamStar k n + eigStar.lamStar n k) * Cinv (eig.psi k) psiTilde := by
  rw [eigenBlockPsiGrad_apply, hpsi, huHat, hvHat]; simp only [map_smul, smul_eq_mul]
  have hu0 : ((c • eig.uHat n : U), (0 : M), (0 : Z)) = c • (eig.uHat n, 0, 0) := by ext <;> simp
  have hp0 : ((0 : U), (c • eig.psi n : M), (0 : Z)) = c • (0, eig.psi n, 0) := by ext <;> simp
  rw [hu0, hp0]; simp only [secondDir_smul_left, smul_apply, smul_eq_mul]
  rw [hCinv psiTilde (eig.psi n), show (∑ k : Fin N,
      (eigStar.lamStar k n * Cinv psiTilde (eig.psi k) +
        eigStar.lamStar n k * Cinv (eig.psi k) psiTilde)) =
    ∑ k : Fin N, (eigStar.lamStar k n + eigStar.lamStar n k) * Cinv (eig.psi k) psiTilde from
    Finset.sum_congr rfl fun k _ ↦ by rw [hCinv psiTilde (eig.psi k)]; ring]
  have he := heig psiTilde; rw [hessianAction3_def] at he; linear_combination c * he

/-- **Residual `psiF` variation under proportional constraint multipliers.**
When `(eigF.lam n, eigF.psi n)` solves the `f`-generalized eigenproblem, `Cinv` is symmetric, and
`(eigFStar.psiStar n, eigFStar.uHatStar n, eigFStar.vHatStar n)` equals
`taylorEigenWeightF ... n • (eigF.psi n, eigF.uHat n, eigF.vHat n)`, the partial Fréchet
derivative of `taylorLagrangian` with respect to `eigF.psi n` reduces to `taylorPsiFCostGrad` plus
the `lamStar` linear combination along `{Cinv (eigF.psi k)}`. -/
theorem fderiv_taylorLagrangian_psiF_of_proportional {Mf Nq Nf : ℕ} (q : U × M × Z → ℝ)
    {f : U × M × Z → ℝ} (P : Z → ℝ) {R : U × M × Z → StrongDual ℝ V}
    {Cinv : M →L[ℝ] StrongDual ℝ M} (mBar : M) (mSamples : Fin Mf → M) (β γ α : ℝ)
    {z : Z} {u : U} (vStar vQ : V) (uQStar : U)
    (eigQ : EigenBlockPrimal U V M Nq) (eigQStar : EigenBlockDual U V M Nq) (vF : V) (uFStar : U)
    (eigF : EigenBlockPrimal U V M Nf) (eigFStar : EigenBlockDual U V M Nf) (n : Fin Nf)
    (hf : ContDiffAt ℝ 2 f (u, mBar, z)) (hR : ContDiffAt ℝ 2 R (u, mBar, z))
    (hCinv : ∀ m₁ m₂ : M, Cinv m₁ m₂ = Cinv m₂ m₁)
    (heigF : ∀ mTilde : M,
      hessianAction3 f R u vF mBar z (eigF.uHat n) (eigF.vHat n) (eigF.psi n) mTilde =
        eigF.lam n * Cinv (eigF.psi n) mTilde)
    (hpsiStar : eigFStar.psiStar n =
      taylorEigenWeightF f R Cinv mBar mSamples β γ α u vF eigF.lam eigF.psi z n • eigF.psi n)
    (huHatStar : eigFStar.uHatStar n =
      taylorEigenWeightF f R Cinv mBar mSamples β γ α u vF eigF.lam eigF.psi z n • eigF.uHat n)
    (hvHatStar : eigFStar.vHatStar n =
      taylorEigenWeightF f R Cinv mBar mSamples β γ α u vF eigF.lam eigF.psi z n • eigF.vHat n)
    (psiTilde : M) :
    fderiv ℝ (fun psi' ↦ taylorLagrangian q f P R Cinv mBar mSamples β γ α z u vStar vQ uQStar
        eigQ eigQStar vF uFStar { eigF with psi := Function.update eigF.psi n psi' } eigFStar)
        (eigF.psi n) psiTilde =
      taylorPsiFCostGrad f R Cinv mBar mSamples β γ α u vF eigF.lam eigF.psi z n psiTilde +
        ∑ k : Fin Nf,
          (eigFStar.lamStar k n + eigFStar.lamStar n k) * Cinv (eigF.psi k) psiTilde := by
  rw [(hasFDerivAt_taylorLagrangian_psiF q P Cinv mBar mSamples β γ α vStar
    vQ uQStar eigQ eigQStar vF uFStar eigF eigFStar n hf hR).fderiv, add_apply,
    eigenBlockPsiGrad_apply_of_scaled hCinv heigF hpsiStar huHatStar hvHatStar]

/-- Degenerate vanishing case: when `eigF.lam n = 0` and `eigFStar.lamStar = 0`, the `psiF n`
variation of `taylorLagrangian` under proportional multipliers vanishes. -/
theorem fderiv_taylorLagrangian_psiF_eq_zero_of_lamF_eq_zero {Mf Nq Nf : ℕ} (q : U × M × Z → ℝ)
    {f : U × M × Z → ℝ} (P : Z → ℝ) {R : U × M × Z → StrongDual ℝ V}
    {Cinv : M →L[ℝ] StrongDual ℝ M} (mBar : M) (mSamples : Fin Mf → M) (β γ α : ℝ)
    {z : Z} {u : U} (vStar vQ : V) (uQStar : U)
    (eigQ : EigenBlockPrimal U V M Nq) (eigQStar : EigenBlockDual U V M Nq) (vF : V) (uFStar : U)
    (eigF : EigenBlockPrimal U V M Nf) (eigFStar : EigenBlockDual U V M Nf) (n : Fin Nf)
    (hf : ContDiffAt ℝ 2 f (u, mBar, z)) (hR : ContDiffAt ℝ 2 R (u, mBar, z))
    (hCinv : ∀ m₁ m₂ : M, Cinv m₁ m₂ = Cinv m₂ m₁)
    (heigF : ∀ mTilde : M,
      hessianAction3 f R u vF mBar z (eigF.uHat n) (eigF.vHat n) (eigF.psi n) mTilde =
        eigF.lam n * Cinv (eigF.psi n) mTilde)
    (hpsiStar : eigFStar.psiStar n =
      taylorEigenWeightF f R Cinv mBar mSamples β γ α u vF eigF.lam eigF.psi z n • eigF.psi n)
    (huHatStar : eigFStar.uHatStar n =
      taylorEigenWeightF f R Cinv mBar mSamples β γ α u vF eigF.lam eigF.psi z n • eigF.uHat n)
    (hvHatStar : eigFStar.vHatStar n =
      taylorEigenWeightF f R Cinv mBar mSamples β γ α u vF eigF.lam eigF.psi z n • eigF.vHat n)
    (hlam : eigF.lam n = 0) (hlamStar : eigFStar.lamStar = 0) :
    fderiv ℝ (fun psi' ↦ taylorLagrangian q f P R Cinv mBar mSamples β γ α z u vStar vQ uQStar
      eigQ eigQStar vF uFStar { eigF with psi := Function.update eigF.psi n psi' } eigFStar)
      (eigF.psi n) = 0 := by
  ext psiTilde
  rw [fderiv_taylorLagrangian_psiF_of_proportional q P mBar mSamples β γ α vStar
    vQ uQStar eigQ eigQStar vF uFStar eigF eigFStar n hf hR hCinv heigF hpsiStar huHatStar
    hvHatStar psiTilde, taylorPsiFCostGrad_apply, hlam, hlamStar]; simp

/-- **General non-stationarity criterion for `psiF` under proportional multipliers.**
Whenever a direction `psiPerp` is `C⁻¹`-orthogonal to every retained eigenvector `eigF.psi k` while
`taylorPsiFCostGrad ... n psiPerp ≠ 0`, the `psiF n` variation of `taylorLagrangian` is nonzero for
every choice of orthonormality multipliers `eigFStar.lamStar`. -/
theorem fderiv_taylorLagrangian_psiF_ne_zero_of_ortho_dir {Mf Nq Nf : ℕ} (q : U × M × Z → ℝ)
    {f : U × M × Z → ℝ} (P : Z → ℝ) {R : U × M × Z → StrongDual ℝ V}
    {Cinv : M →L[ℝ] StrongDual ℝ M} (mBar : M) (mSamples : Fin Mf → M) (β γ α : ℝ)
    {z : Z} {u : U} (vStar vQ : V) (uQStar : U)
    (eigQ : EigenBlockPrimal U V M Nq) (eigQStar : EigenBlockDual U V M Nq) (vF : V) (uFStar : U)
    (eigF : EigenBlockPrimal U V M Nf) (eigFStar : EigenBlockDual U V M Nf) (n : Fin Nf)
    (hf : ContDiffAt ℝ 2 f (u, mBar, z)) (hR : ContDiffAt ℝ 2 R (u, mBar, z))
    (hCinv : ∀ m₁ m₂ : M, Cinv m₁ m₂ = Cinv m₂ m₁)
    (heigF : ∀ mTilde : M,
      hessianAction3 f R u vF mBar z (eigF.uHat n) (eigF.vHat n) (eigF.psi n) mTilde =
        eigF.lam n * Cinv (eigF.psi n) mTilde)
    (hpsiStar : eigFStar.psiStar n =
      taylorEigenWeightF f R Cinv mBar mSamples β γ α u vF eigF.lam eigF.psi z n • eigF.psi n)
    (huHatStar : eigFStar.uHatStar n =
      taylorEigenWeightF f R Cinv mBar mSamples β γ α u vF eigF.lam eigF.psi z n • eigF.uHat n)
    (hvHatStar : eigFStar.vHatStar n =
      taylorEigenWeightF f R Cinv mBar mSamples β γ α u vF eigF.lam eigF.psi z n • eigF.vHat n)
    {psiPerp : M} (hortho : ∀ k : Fin Nf, Cinv (eigF.psi k) psiPerp = 0)
    (hcost : taylorPsiFCostGrad f R Cinv mBar mSamples β γ α u vF eigF.lam eigF.psi z n
      psiPerp ≠ 0) :
    fderiv ℝ (fun psi' ↦ taylorLagrangian q f P R Cinv mBar mSamples β γ α z u vStar vQ uQStar
      eigQ eigQStar vF uFStar { eigF with psi := Function.update eigF.psi n psi' } eigFStar)
      (eigF.psi n) ≠ 0 := by
  intro hzero; have heval := congrArg (fun L : StrongDual ℝ M ↦ L psiPerp) hzero
  rw [zero_apply, fderiv_taylorLagrangian_psiF_of_proportional q P mBar mSamples β γ α vStar
    vQ uQStar eigQ eigQStar vF uFStar eigF eigFStar n hf hR hCinv heigF hpsiStar huHatStar
    hvHatStar psiPerp, Finset.sum_eq_zero fun k _ ↦ by rw [hortho k, mul_zero], add_zero] at heval
  exact hcost heval

private lemma contDiffAt_quad_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a c : ℝ) (L : StrongDual ℝ E) (x : E) : ContDiffAt ℝ 2 (fun y : E ↦ a * (L y) ^ 2 + c) x :=
  (((contDiff_const.mul (L.contDiff.pow 2)).add contDiff_const).of_le le_top).contDiffAt

private lemma fderiv_quad_const_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a c : ℝ) (L : StrongDual ℝ E) :
    fderiv ℝ (fun x : E ↦ a * (L x) ^ 2 + c) =
      (((2 * a) • L).smulRight L : E →L[ℝ] StrongDual ℝ E) := by
  ext x d
  have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * L x) (L x) := by
    simpa [pow_one] using hasDerivAt_pow 2 (L x)
  have h1 : HasFDerivAt (fun y : E ↦ a * (L y) ^ 2) ((a * (2 * L x)) • L) x :=
    (hp.const_mul a).comp_hasFDerivAt x L.hasFDerivAt
  have h2 : HasFDerivAt (fun y : E ↦ a * (L y) ^ 2 + c) ((a * (2 * L x)) • L) x :=
    h1.add_const c
  rw [h2.fderiv]
  simp only [smulRight_apply, smul_apply, smul_eq_mul]; ring

private lemma secondDir_quad_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a c : ℝ) (L : StrongDual ℝ E) (x d₁ d₂ : E) :
    secondDir (fun y : E ↦ a * (L y) ^ 2 + c) x d₁ d₂ = 2 * a * L d₁ * L d₂ := by
  rw [secondDir_def, fderiv_quad_const_eq, ContinuousLinearMap.fderiv]
  simp only [smulRight_apply, smul_apply, smul_eq_mul]

private lemma secondDir_clm_zero {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) (x d₁ d₂ : E) : secondDir T x d₁ d₂ = 0 := by
  have hf : fderiv ℝ (T : E → F) = fun _ ↦ T := funext fun _ ↦ T.fderiv
  rw [secondDir_def, hf, (hasFDerivAt_const T x).fderiv]; simp

private lemma quadPenaltyDeriv_one_saaOne_pos {M₀ : Type*} (g : M₀ → ℝ) (m : M₀) (hg : 0 < g m) :
    0 < quadPenaltyDeriv 1
      (saaMean (fun _ : Fin 1 ↦ m) (fun y ↦ logisticSmooth 1 (g y)) - 1 / 2) := by
  have hgt := strictMono_logisticSmooth zero_lt_one hg; rw [logisticSmooth_zero] at hgt
  have hgap : 0 < saaMean (fun _ : Fin 1 ↦ m) (fun y ↦ logisticSmooth 1 (g y)) - 1 / 2 := by
    rw [saaMean_def, Fin.sum_univ_one]; norm_num; linarith
  rw [quadPenaltyDeriv_def, max_eq_right hgap.le, one_mul]; exact hgap

/-- **Counterexample to the stated `uHatF` second-derivative term.**
On `U = V = M = Z = ℝ` with `Mf = Nf = 1`, `0 < α < 1`, `0 < β`, `0 < γ`, symmetric positive
definite `Cinv`, satisfied state, adjoint, generalized eigenpair, `C⁻¹`-orthonormality, and
incremental equations, and nonzero proportional multipliers `c_0^f • (ψ_0^f, û_0^f, v̂_0^f)`, the
`uHatF` variation of `taylorLagrangian` vanishes, whereas replacing `secondDir f` by `secondDir q`
on `(eigFStar.uHatStar 0, 0, 0)` violates equality. -/
theorem uHatF_variation_stated_typo_counterexample :
    ∃ (q f : ℝ × ℝ × ℝ → ℝ) (P : ℝ → ℝ) (R : ℝ × ℝ × ℝ → StrongDual ℝ ℝ)
      (Cinv : ℝ →L[ℝ] StrongDual ℝ ℝ) (mBar : ℝ) (mSamples : Fin 1 → ℝ) (β γ α : ℝ)
      (z u vStar vQ uQStar vF uFStar : ℝ)
      (eigQ : EigenBlockPrimal ℝ ℝ ℝ 1) (eigQStar : EigenBlockDual ℝ ℝ ℝ 1)
      (eigF : EigenBlockPrimal ℝ ℝ ℝ 1) (eigFStar : EigenBlockDual ℝ ℝ ℝ 1),
      0 < α ∧ α < 1 ∧ 0 < β ∧ 0 < γ ∧ ContDiffAt ℝ 2 q (u, mBar, z) ∧
      ContDiffAt ℝ 2 f (u, mBar, z) ∧ ContDiffAt ℝ 2 R (u, mBar, z) ∧
      (∀ m₁ m₂ : ℝ, Cinv m₁ m₂ = Cinv m₂ m₁) ∧ (∀ m : ℝ, m ≠ 0 → 0 < Cinv m m) ∧
      R (u, mBar, z) = 0 ∧
      (∀ uTilde : ℝ, partial3U R u mBar z uTilde vF = -partial3U f u mBar z uTilde) ∧
      (∀ (n : Fin 1) (mTilde : ℝ),
        hessianAction3 f R u vF mBar z (eigF.uHat n) (eigF.vHat n) (eigF.psi n) mTilde =
          eigF.lam n * Cinv (eigF.psi n) mTilde) ∧
      IsCInvOrthonormal Cinv eigF.psi ∧
      (∀ (n : Fin 1) (vTilde : ℝ),
        partial3U R u mBar z (eigF.uHat n) vTilde = -partial3M R u mBar z (eigF.psi n) vTilde) ∧
      (∀ (n : Fin 1) (uTilde : ℝ), partial3U R u mBar z uTilde (eigF.vHat n) =
        -(secondDir R (u, mBar, z) (eigF.uHat n, 0, 0) (uTilde, 0, 0) vF +
          secondDir f (u, mBar, z) (eigF.uHat n, 0, 0) (uTilde, 0, 0) +
          secondDir R (u, mBar, z) (0, eigF.psi n, 0) (uTilde, 0, 0) vF +
          secondDir f (u, mBar, z) (0, eigF.psi n, 0) (uTilde, 0, 0))) ∧
      taylorEigenWeightF f R Cinv mBar mSamples β γ α u vF eigF.lam eigF.psi z 0 ≠ 0 ∧
      eigFStar.psiStar 0 =
        taylorEigenWeightF f R Cinv mBar mSamples β γ α u vF eigF.lam eigF.psi z 0 • eigF.psi 0 ∧
      eigFStar.uHatStar 0 =
        taylorEigenWeightF f R Cinv mBar mSamples β γ α u vF eigF.lam eigF.psi z 0 • eigF.uHat 0 ∧
      eigFStar.vHatStar 0 =
        taylorEigenWeightF f R Cinv mBar mSamples β γ α u vF eigF.lam eigF.psi z 0 • eigF.vHat 0 ∧
      fderiv ℝ (fun uHat' ↦ taylorLagrangian q f P R Cinv mBar mSamples β γ α z u vStar vQ uQStar
        eigQ eigQStar vF uFStar { eigF with uHat := Function.update eigF.uHat 0 uHat' } eigFStar)
        (eigF.uHat 0) = 0 ∧
      ∃ uTilde : ℝ, partial3U R u mBar z uTilde (eigFStar.vHatStar 0) ≠
        -(secondDir R (u, mBar, z) (eigFStar.uHatStar 0, 0, 0) (uTilde, 0, 0) vF +
          secondDir q (u, mBar, z) (eigFStar.uHatStar 0, 0, 0) (uTilde, 0, 0) +
          secondDir R (u, mBar, z) (0, eigFStar.psiStar 0, 0) (uTilde, 0, 0) vF +
          secondDir f (u, mBar, z) (0, eigFStar.psiStar 0, 0) (uTilde, 0, 0)) := by
  let Lu : StrongDual ℝ (ℝ × ℝ × ℝ) := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let Lm : StrongDual ℝ (ℝ × ℝ × ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let RL : (ℝ × ℝ × ℝ) →L[ℝ] StrongDual ℝ ℝ := (Lu - Lm).smulRight (ContinuousLinearMap.id ℝ ℝ)
  let q : ℝ × ℝ × ℝ → ℝ := fun x ↦ 1 * (Lu x) ^ 2 + 0
  let f : ℝ × ℝ × ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * (Lu x) ^ 2 + 1
  let Cinv : ℝ →L[ℝ] StrongDual ℝ ℝ := ContinuousLinearMap.mul ℝ ℝ
  let mSamples : Fin 1 → ℝ := fun _ ↦ 1
  let eigQ : EigenBlockPrimal ℝ ℝ ℝ 1 := ⟨fun _ ↦ 2, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ -2⟩
  let eigQStar : EigenBlockDual ℝ ℝ ℝ 1 := ⟨0, fun _ ↦ 1 / 2, fun _ ↦ 1 / 2, fun _ ↦ -1⟩
  let eigF : EigenBlockPrimal ℝ ℝ ℝ 1 := ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ -1⟩
  let cF : ℝ := taylorEigenWeightF f RL Cinv 0 mSamples 1 1 (1 / 2) 0 0 eigF.lam eigF.psi 0 0
  let eigFStar : EigenBlockDual ℝ ℝ ℝ 1 := ⟨0, fun _ ↦ cF, fun _ ↦ cF, fun _ ↦ -cF⟩
  have hqC : ContDiffAt ℝ 2 q (0, 0, 0) := contDiffAt_quad_const 1 0 Lu _
  have hfC : ContDiffAt ℝ 2 f (0, 0, 0) := contDiffAt_quad_const (1 / 2) 1 Lu _
  have hRC : ContDiffAt ℝ 2 (RL : ℝ × ℝ × ℝ → StrongDual ℝ ℝ) (0, 0, 0) :=
    (RL.contDiff.of_le le_top).contDiffAt
  have hf_fd0 : fderiv ℝ f (0, 0, 0) = 0 := by
    change fderiv ℝ (fun x ↦ (1 / 2 : ℝ) * (Lu x) ^ 2 + 1) 0 = 0
    rw [fderiv_quad_const_eq]; exact ContinuousLinearMap.ext fun _ ↦ by simp
  have hR_u : ∀ uTilde v : ℝ, partial3U (RL : ℝ × ℝ × ℝ → StrongDual ℝ ℝ) 0 0 0 uTilde v =
      uTilde * v := fun uTilde v ↦ by rw [partial3U_apply, RL.fderiv]; simp [RL, Lu, Lm]
  have hR_m : ∀ mTilde v : ℝ, partial3M (RL : ℝ × ℝ × ℝ → StrongDual ℝ ℝ) 0 0 0 mTilde v =
      -mTilde * v := fun mTilde v ↦ by rw [partial3M_apply, RL.fderiv]; simp [RL, Lu, Lm]
  have hincAdj : ∀ (n : Fin 1) (uTilde : ℝ),
      partial3U (RL : ℝ × ℝ × ℝ → StrongDual ℝ ℝ) 0 0 0 uTilde (eigF.vHat n) =
        -(secondDir (RL : ℝ × ℝ × ℝ → StrongDual ℝ ℝ) (0, 0, 0) (eigF.uHat n, 0, 0)
            (uTilde, 0, 0) 0 + secondDir f (0, 0, 0) (eigF.uHat n, 0, 0) (uTilde, 0, 0) +
          secondDir (RL : ℝ × ℝ × ℝ → StrongDual ℝ ℝ) (0, 0, 0) (0, eigF.psi n, 0)
            (uTilde, 0, 0) 0 + secondDir f (0, 0, 0) (0, eigF.psi n, 0) (uTilde, 0, 0)) :=
    fun n uTilde ↦ by
      rw [hR_u, secondDir_clm_zero, secondDir_clm_zero, secondDir_quad_const, secondDir_quad_const]
      simp [eigF, Lu]
  have hcF_pos : 0 < cF := by
    dsimp only [cF]; rw [taylorEigenWeightF_def, Fin.sum_univ_one]
    have hval : taylorLRValue f RL Cinv 0 0 0 eigF.lam eigF.psi 0 (mSamples 0) = 3 / 2 := by
      rw [taylorLRValue_def, taylorLowRankQuad_def, reducedGradM_apply, partial3M_apply,
        hf_fd0, hR_m]; simp [f, Lu, Cinv, mSamples, eigF]; norm_num
    have hqd := quadPenaltyDeriv_one_saaOne_pos
      (taylorLRValue f RL Cinv 0 0 0 eigF.lam eigF.psi 0) (mSamples 0) (by rw [hval]; norm_num)
    have hld : 0 < logisticSmoothDeriv 1 (3 / 2) := by rw [logisticSmoothDeriv_def]; positivity
    have hci : (Cinv (eigF.psi 0) (mSamples 0 - 0)) ^ 2 = 1 := by simp [Cinv, eigF, mSamples]
    rw [taylorSmoothChanceGap_def, hval, hci]; positivity
  refine ⟨q, f, fun z ↦ z ^ 2, RL, Cinv, 0, mSamples, 1, 1, 1 / 2, 0, 0, 0, 0, 0, 0, 0,
    eigQ, eigQStar, eigF, eigFStar, by norm_num, by norm_num, zero_lt_one, zero_lt_one,
    hqC, hfC, hRC, fun m₁ m₂ ↦ by simp [Cinv, mul_comm],
    fun m hm ↦ by simp only [Cinv]; exact mul_self_pos.mpr hm,
    ContinuousLinearMap.ext fun _ ↦ by simp [RL, Lu, Lm],
    fun uTilde ↦ by rw [hR_u, partial3U_apply, hf_fd0]; simp,
    fun n mTilde ↦ by
      rw [hessianAction3_def, hR_m, secondDir_clm_zero, secondDir_clm_zero, secondDir_quad_const,
        secondDir_quad_const]; simp [eigF, Cinv, Lu],
    by rw [isCInvOrthonormal_iff]; intro i j; fin_cases i; fin_cases j; simp [Cinv, eigF],
    fun n vTilde ↦ by rw [hR_u, hR_m]; simp [eigF],
    hincAdj, hcF_pos.ne', by simp [eigFStar, eigF, cF], by simp [eigFStar, eigF, cF],
    by simp [eigFStar, eigF, cF],
    fderiv_taylorLagrangian_uHatF_eq_zero_of_weight q _ Cinv 0 mSamples 1 1 (1 / 2)
      0 0 0 eigQ eigQStar 0 0 eigF eigFStar 0 hfC hRC (hincAdj 0)
      (by simp [eigFStar, eigF, cF]) (by simp [eigFStar, eigF, cF]) (by simp [eigFStar, eigF, cF]),
    ⟨1, ?_⟩⟩
  rw [hR_u, secondDir_clm_zero, secondDir_clm_zero, secondDir_quad_const, secondDir_quad_const]
  simp [eigFStar, Lu]
  linarith

/-- **Counterexample to `psiF` stationarity under the proportional multiplier ansatz.**
On `M = EuclideanSpace ℝ (Fin 2)` and `U = V = Z = ℝ` with `Nf = 1`, `Mf = 1`, `0 < α < 1`,
`0 < β`, `0 < γ`, symmetric positive definite precision operator `Cinv x y = ⟪x, y⟫_ℝ`, satisfied
state, adjoint, incremental, and generalized eigenpair equations with `eigF.lam 0 ≠ 0`, there exist
a nonzero `C⁻¹`-orthogonal direction `psiPerp` and a sample `mSamples 0` having nonzero components
along both `eigF.psi 0` and `psiPerp` such that under proportional multipliers
`c_0^f • (ψ_0^f, û_0^f, v̂_0^f)`, the `psiF 0` variation of `taylorLagrangian` is nonzero for every
`lamStar : Fin 1 → Fin 1 → ℝ`. -/
theorem psiF_proportional_ansatz_nonstationary_counterexample :
    ∃ (q f : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) (P : ℝ → ℝ)
      (R : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ → StrongDual ℝ ℝ)
      (Cinv : EuclideanSpace ℝ (Fin 2) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))
      (mBar : EuclideanSpace ℝ (Fin 2)) (mSamples : Fin 1 → EuclideanSpace ℝ (Fin 2))
      (β γ α : ℝ) (z u vStar vQ uQStar vF uFStar : ℝ)
      (eigQ : EigenBlockPrimal ℝ ℝ (EuclideanSpace ℝ (Fin 2)) 1)
      (eigQStar : EigenBlockDual ℝ ℝ (EuclideanSpace ℝ (Fin 2)) 1)
      (eigF : EigenBlockPrimal ℝ ℝ (EuclideanSpace ℝ (Fin 2)) 1)
      (psiPerp : EuclideanSpace ℝ (Fin 2)),
      0 < α ∧ α < 1 ∧ 0 < β ∧ 0 < γ ∧ ContDiffAt ℝ 2 q (u, mBar, z) ∧
      ContDiffAt ℝ 2 f (u, mBar, z) ∧ ContDiffAt ℝ 2 R (u, mBar, z) ∧
      (∀ m₁ m₂, Cinv m₁ m₂ = Cinv m₂ m₁) ∧ (∀ m, m ≠ 0 → 0 < Cinv m m) ∧
      R (u, mBar, z) = 0 ∧
      (∀ uTilde : ℝ, partial3U R u mBar z uTilde vF = -partial3U f u mBar z uTilde) ∧
      (∀ (n : Fin 1) (mTilde : EuclideanSpace ℝ (Fin 2)),
        hessianAction3 f R u vF mBar z (eigF.uHat n) (eigF.vHat n) (eigF.psi n) mTilde =
          eigF.lam n * Cinv (eigF.psi n) mTilde) ∧
      IsCInvOrthonormal Cinv eigF.psi ∧ eigF.lam 0 ≠ 0 ∧
      (∀ (n : Fin 1) (vTilde : ℝ),
        partial3U R u mBar z (eigF.uHat n) vTilde = -partial3M R u mBar z (eigF.psi n) vTilde) ∧
      (∀ (n : Fin 1) (uTilde : ℝ), partial3U R u mBar z uTilde (eigF.vHat n) =
        -(secondDir R (u, mBar, z) (eigF.uHat n, 0, 0) (uTilde, 0, 0) vF +
          secondDir f (u, mBar, z) (eigF.uHat n, 0, 0) (uTilde, 0, 0) +
          secondDir R (u, mBar, z) (0, eigF.psi n, 0) (uTilde, 0, 0) vF +
          secondDir f (u, mBar, z) (0, eigF.psi n, 0) (uTilde, 0, 0))) ∧
      psiPerp ≠ 0 ∧ Cinv (eigF.psi 0) psiPerp = 0 ∧
      Cinv (eigF.psi 0) (mSamples 0 - mBar) ≠ 0 ∧ Cinv psiPerp (mSamples 0 - mBar) ≠ 0 ∧
      ∀ lamStar : Fin 1 → Fin 1 → ℝ,
        let cF := taylorEigenWeightF f R Cinv mBar mSamples β γ α u vF eigF.lam eigF.psi z
        let eigFStar : EigenBlockDual ℝ ℝ (EuclideanSpace ℝ (Fin 2)) 1 :=
          ⟨lamStar, fun n ↦ cF n • eigF.psi n, fun n ↦ cF n • eigF.uHat n,
            fun n ↦ cF n • eigF.vHat n⟩
        fderiv ℝ (fun psi' ↦ taylorLagrangian q f P R Cinv mBar mSamples β γ α z u vStar vQ uQStar
          eigQ eigQStar vF uFStar { eigF with psi := Function.update eigF.psi 0 psi' } eigFStar)
          (eigF.psi 0) ≠ 0 := by
  let H := EuclideanSpace ℝ (Fin 2)
  let e₀ : H := EuclideanSpace.single 0 1; let e₁ : H := EuclideanSpace.single 1 1
  let Cinv : H →L[ℝ] StrongDual ℝ H :=
    (InnerProductSpace.toDual ℝ H).toLinearIsometry.toContinuousLinearMap
  let Lu : StrongDual ℝ (ℝ × H × ℝ) := ContinuousLinearMap.fst ℝ ℝ (H × ℝ)
  let projM : (ℝ × H × ℝ) →L[ℝ] H :=
    (ContinuousLinearMap.fst ℝ H ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (H × ℝ))
  let Lm0 : StrongDual ℝ (ℝ × H × ℝ) := (EuclideanSpace.proj (𝕜 := ℝ) 0).comp projM
  let RL : (ℝ × H × ℝ) →L[ℝ] StrongDual ℝ ℝ := (Lu - Lm0).smulRight (ContinuousLinearMap.id ℝ ℝ)
  let q : ℝ × H × ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * (Lu x) ^ 2 + 0
  let f : ℝ × H × ℝ → ℝ := fun x ↦ 1 * (Lu x) ^ 2 + 1
  let mSamples : Fin 1 → H := fun _ ↦ e₀ + e₁
  let eigQ : EigenBlockPrimal ℝ ℝ H 1 := ⟨fun _ ↦ 1, fun _ ↦ e₀, fun _ ↦ 1, fun _ ↦ -1⟩
  let eigQStar : EigenBlockDual ℝ ℝ H 1 :=
    ⟨0, fun _ ↦ (1 / 2 : ℝ) • e₀, fun _ ↦ 1 / 2, fun _ ↦ -1 / 2⟩
  let eigF : EigenBlockPrimal ℝ ℝ H 1 := ⟨fun _ ↦ 2, fun _ ↦ e₀, fun _ ↦ 1, fun _ ↦ -2⟩
  have hCinv_e0 : ∀ y : H, Cinv e₀ y = y 0 := fun y ↦ by
    change inner ℝ e₀ y = y 0; rw [EuclideanSpace.inner_single_left]; simp
  have hCinv_e1 : ∀ y : H, Cinv e₁ y = y 1 := fun y ↦ by
    change inner ℝ e₁ y = y 1; rw [EuclideanSpace.inner_single_left]; simp
  have he0_0 : e₀ 0 = 1 := by simp [e₀]
  have he1_0 : e₁ 0 = 0 := by simp [e₁]
  have he0_1 : e₀ 1 = 0 := by simp [e₀]
  have he1_1 : e₁ 1 = 1 := by simp [e₁]
  have hqC : ContDiffAt ℝ 2 q (0, 0, 0) := contDiffAt_quad_const (1 / 2) 0 Lu _
  have hfC : ContDiffAt ℝ 2 f (0, 0, 0) := contDiffAt_quad_const 1 1 Lu _
  have hRC : ContDiffAt ℝ 2 (RL : ℝ × H × ℝ → StrongDual ℝ ℝ) (0, 0, 0) :=
    (RL.contDiff.of_le le_top).contDiffAt
  have hf_fd0 : fderiv ℝ f (0, 0, 0) = 0 := by
    change fderiv ℝ (fun x ↦ 1 * (Lu x) ^ 2 + 1) 0 = 0
    rw [fderiv_quad_const_eq]; exact ContinuousLinearMap.ext fun _ ↦ by simp
  have hR_u : ∀ uTilde v : ℝ, partial3U (RL : ℝ × H × ℝ → StrongDual ℝ ℝ) 0 0 0 uTilde v =
      uTilde * v := fun uTilde v ↦ by rw [partial3U_apply, RL.fderiv]; simp [RL, Lu, Lm0, projM]
  have hR_m : ∀ (mTilde : H) (v : ℝ),
      partial3M (RL : ℝ × H × ℝ → StrongDual ℝ ℝ) 0 0 0 mTilde v = -(mTilde 0) * v :=
    fun mTilde v ↦ by rw [partial3M_apply, RL.fderiv]; simp [RL, Lu, Lm0, projM]
  have hCinv_symm : ∀ m₁ m₂ : H, Cinv m₁ m₂ = Cinv m₂ m₁ := fun m₁ m₂ ↦ real_inner_comm m₂ m₁
  have heigF : ∀ (n : Fin 1) (mTilde : H),
      hessianAction3 f RL 0 0 0 0 (eigF.uHat n) (eigF.vHat n) (eigF.psi n) mTilde =
        eigF.lam n * Cinv (eigF.psi n) mTilde := fun n mTilde ↦ by
    rw [hessianAction3_def, hR_m, secondDir_clm_zero, secondDir_clm_zero, secondDir_quad_const,
      secondDir_quad_const]; simp [eigF, hCinv_e0, Lu]; ring
  have hc0 : Cinv (eigF.psi 0) (mSamples 0 - 0) = 1 := by
    rw [sub_zero, hCinv_e0]; dsimp only [mSamples]; rw [PiLp.add_apply, he0_0, he1_0, add_zero]
  have hc1 : Cinv e₁ (mSamples 0 - 0) = 1 := by
    rw [sub_zero, hCinv_e1]; dsimp only [mSamples]; rw [PiLp.add_apply, he0_1, he1_1, zero_add]
  have horth01 : Cinv (eigF.psi 0) e₁ = 0 := by dsimp only [eigF]; rw [hCinv_e0, he1_0]
  refine ⟨q, f, fun z ↦ z ^ 2, RL, Cinv, 0, mSamples, 1, 1, 1 / 2, 0, 0, 0, 0, 0, 0, 0,
    eigQ, eigQStar, eigF, e₁, by norm_num, by norm_num, zero_lt_one, zero_lt_one,
    hqC, hfC, hRC, hCinv_symm, fun m hm ↦ real_inner_self_pos.mpr hm,
    ContinuousLinearMap.ext fun _ ↦ by simp [RL, Lu, Lm0, projM],
    fun uTilde ↦ by rw [hR_u, partial3U_apply, hf_fd0]; simp,
    heigF, by rw [isCInvOrthonormal_iff]; intro i j; fin_cases i; fin_cases j
              simp [eigF, hCinv_e0, he0_0],
    by simp [eigF], fun n vTilde ↦ by rw [hR_u, hR_m]; simp [eigF, he0_0],
    fun n uTilde ↦ by
      rw [hR_u, secondDir_clm_zero, secondDir_clm_zero, secondDir_quad_const, secondDir_quad_const]
      simp [eigF, Lu]; ring,
    fun he1 ↦ by have h1 : (e₁ : H) 1 = 0 := by rw [he1]; simp
                 linarith [he1_1],
    horth01, by rw [hc0]; exact one_ne_zero, by rw [hc1]; exact one_ne_zero, fun lamStar ↦ ?_⟩
  refine fderiv_taylorLagrangian_psiF_ne_zero_of_ortho_dir (psiPerp := e₁) q _ 0 mSamples
    1 1 (1 / 2) 0 0 0 eigQ eigQStar 0 0 eigF _ 0 hfC hRC hCinv_symm (heigF 0) rfl rfl rfl
    (fun k ↦ by fin_cases k; exact horth01) ?_
  rw [taylorPsiFCostGrad_apply, Fin.sum_univ_one]
  have hval : taylorLRValue f RL Cinv 0 0 0 eigF.lam eigF.psi 0 (mSamples 0) = 2 := by
    rw [taylorLRValue_def, taylorLowRankQuad_def, reducedGradM_apply, partial3M_apply,
      hf_fd0, hR_m, Fin.sum_univ_one, hc0]; simp [f, Lu, eigF]; norm_num
  have hqd := quadPenaltyDeriv_one_saaOne_pos
    (taylorLRValue f RL Cinv 0 0 0 eigF.lam eigF.psi 0) (mSamples 0) (by rw [hval]; norm_num)
  have hld : 0 < logisticSmoothDeriv 1 2 := by rw [logisticSmoothDeriv_def]; positivity
  rw [taylorSmoothChanceGap_def, hval, hc0, hc1]; change _ * _ ≠ 0
  have hlam2 : eigF.lam 0 = 2 := rfl; rw [hlam2]
  exact (show 0 < (2 * quadPenaltyDeriv 1 (saaMean mSamples (fun m ↦ logisticSmooth 1
      (taylorLRValue f RL Cinv 0 0 0 eigF.lam eigF.psi 0 m)) - 1 / 2) * ((1 : ℕ) : ℝ)⁻¹) *
    (logisticSmoothDeriv 1 2 * 1 * 1) by positivity).ne'

end PsiFAndCounterexamples

end Papers.arxiv_2011_09985

end
