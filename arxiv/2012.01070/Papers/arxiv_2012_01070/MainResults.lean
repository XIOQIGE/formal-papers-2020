module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonid Zelenko, "Criterion of holomorphy
   with respect to a coupling constant of continuous functions of a perturbed self-adjoint
   operator", arXiv:2012.01070v1, https://arxiv.org/abs/2012.01070v1. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2012_01070.BorelBTB
public import Papers.arxiv_2012_01070.Defs
public import Papers.arxiv_2012_01070.FriedrichsEquations
public import Papers.arxiv_2012_01070.FriedrichsInverses
public import Papers.arxiv_2012_01070.GammaTransformer
public import Papers.arxiv_2012_01070.Section3
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Final Results of `arXiv:2012.01070`: `tuneq`, `cntfnct`, `crholom`, and `tfin`

Formalization of Section 4 (`Final results`, lines 1193–1341) of Leonid Zelenko,
*Criterion of holomorphy with respect to a coupling constant of continuous functions of a perturbed
self-adjoint operator* (`arXiv:2012.01070v1`).

## Main Results

- **Holomorphy and derivatives of Friedrichs operators**: `differentiableOn_friedrichsUPlus`,
  `differentiableOn_friedrichsUMinus`, `hasDerivAt_friedrichsUPlus_zero`, and
  `hasDerivAt_friedrichsUMinus_zero`.
- **Unitary equivalence (`tuneq` / `uniteq`)**: `friedrichsUPlus_mem_unitary`,
  `add_smul_eq_friedrichsUMinus_mul_friedrichsUPlus`, `tuneq_of_hasBTBProperty`, and
  `hasHUEProperty_of_hasBTBProperty`.
- **Multiplication functional calculus bridge**: `zeroExtIcc`, `zeroExtIccLp`, `zeroExtIccLinf`,
  and `cfcC_clampExt_eq_multiplicationOperator`.
- **Perturbed functional calculus (`cntfnct` / `rprphiAgm`)**: `cfcC_clampExt_add_smul_eq` and
  `cfcC_clampExt_add_smul_expanded`.
- **Functional holomorphy and operator derivative (`crholom` / `frmdf`)**:
  `hasFHProperty_of_hasBTBProperty`, `hasDerivAt_holoConj_clampExt_zero`,
  `hasDerivAt_cfcC_clampExt_zero`, and `hasDerivAt_cfcC_clampExt_zero_hilbertTransform`.
- **Four-way equivalence criterion (`tfin`)**: `tfin` establishing `List.TFAE` for HUE, FH, CLI,
  and BTB, together with pairwise equivalences.
-/

public section

noncomputable section

open scoped ComplexInnerProductSpace ContinuousFunctionalCalculus ENNReal Topology
open Complex ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Set

namespace Papers.arxiv_2012_01070

/-! ### Part 1: Holomorphy and Derivatives of `friedrichsUPlus` and `friedrichsUMinus` -/

section FriedrichsHolomorphy

private def mulOpCLM (μ : Measure ℝ) :
    Lp ℂ ∞ μ →L[ℂ] (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :=
  LinearMap.mkContinuous
    { toFun := fun a ↦ Lp.multiplicationOperator a
      map_add' := fun a b ↦ Lp.multiplicationOperator_add a b
      map_smul' := fun c a ↦ Lp.multiplicationOperator_smul c a }
    1 fun a ↦ by
      simpa only [LinearMap.coe_mk, AddHom.coe_mk, one_mul] using
        Lp.norm_multiplicationOperator_le a

private lemma mulOpCLM_apply (μ : Measure ℝ) (a : Lp ℂ ∞ μ) :
    mulOpCLM μ a = Lp.multiplicationOperator a := rfl

private def sandwichCLM {D E F G : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    (L : F →L[ℂ] G) (R : D →L[ℂ] E) : (E →L[ℂ] F) →L[ℂ] (D →L[ℂ] G) :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ L ∘L T ∘L R
      map_add' := fun T₁ T₂ ↦ by ext x; simp
      map_smul' := fun c T ↦ by ext x; simp }
    (‖L‖ * ‖R‖) fun T ↦ by
      calc ‖L ∘L T ∘L R‖ ≤ ‖L‖ * ‖T ∘L R‖ := opNorm_comp_le L _
        _ ≤ ‖L‖ * (‖T‖ * ‖R‖) := mul_le_mul_of_nonneg_left (opNorm_comp_le T R) (norm_nonneg L)
        _ = (‖L‖ * ‖R‖) * ‖T‖ := by ring

private lemma sandwichCLM_apply {D E F G : Type*}
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    (L : F →L[ℂ] G) (R : D →L[ℂ] E) (T : E →L[ℂ] F) :
    sandwichCLM L R T = L ∘L T ∘L R := rfl

private lemma mulOp_one_eq_id (μ : Measure ℝ) :
    Lp.multiplicationOperator (1 : Lp ℂ ∞ μ) = ContinuousLinearMap.id ℂ (Lp ℂ 2 μ) := by
  rw [← map_one (algebraMap ℂ (Lp ℂ ∞ μ)), Lp.multiplicationOperator_algebraMap, one_smul]

@[simp]
theorem friedrichsUPlus_zero (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hcomp : IsCompact ρ.support) (hBTB : HasBTBProperty ρ) :
    friedrichsUPlus ρ hcomp hBTB 0 = 1 := by
  rw [friedrichsUPlus_eq, mul_zero, zero_smul, sub_zero]

@[simp]
theorem friedrichsUMinus_zero (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hcomp : IsCompact ρ.support) (hBTB : HasBTBProperty ρ) :
    friedrichsUMinus ρ hcomp hBTB 0 = 1 := by
  rw [friedrichsUMinus_eq, mul_zero, zero_smul, add_zero]

private lemma friedrichsUPlus_eq_sandwich (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hcomp : IsCompact ρ.support) (hBTB : HasBTBProperty ρ) (γ : ℂ) :
    friedrichsUPlus ρ hcomp hBTB γ =
      1 - (2 * (Real.pi : ℂ) * Complex.I) •
        (sandwichCLM
            (embedL2ToRho ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
              (memLp_btbDensity_top_of_hasBTBProperty ρ hBTB))
            (hardyRieszProj ∘L mulDensityToL2 ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
              (memLp_btbDensity_top_of_hasBTBProperty ρ hBTB))
            (mulOpCLM volume (γ • psiGamma ρ hBTB γ))) := by
  rw [friedrichsUPlus_eq, sandwichCLM_apply, mulOpCLM_apply, Lp.multiplicationOperator_smul,
    smul_comp, comp_smul, smul_smul]

private lemma friedrichsUMinus_eq_sandwich (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hcomp : IsCompact ρ.support) (hBTB : HasBTBProperty ρ) (γ : ℂ) :
    friedrichsUMinus ρ hcomp hBTB γ =
      1 + (2 * (Real.pi : ℂ) * Complex.I) •
        (sandwichCLM
            (embedL2ToRho ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
                (memLp_btbDensity_top_of_hasBTBProperty ρ hBTB) ∘L hardyRieszProj)
            (mulDensityToL2 ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
              (memLp_btbDensity_top_of_hasBTBProperty ρ hBTB))
            (mulOpCLM volume (γ • psiGammaConjStar ρ hBTB γ))) := by
  rw [friedrichsUMinus_eq, sandwichCLM_apply, mulOpCLM_apply, Lp.multiplicationOperator_smul,
    smul_comp, comp_smul, smul_smul, comp_assoc]

/-- Holomorphy of `U_γ⁺` on `ball 0 (btbSmallRadius ρ hBTB)`
(`tuneq` in `arXiv:2012.01070v1`). -/
theorem differentiableOn_friedrichsUPlus (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hcomp : IsCompact ρ.support) (hBTB : HasBTBProperty ρ) :
    DifferentiableOn ℂ (friedrichsUPlus ρ hcomp hBTB)
      (Metric.ball (0 : ℂ) (btbSmallRadius ρ hBTB)) := by
  have hAC := absolutelyContinuous_of_hasBTBProperty ρ hBTB
  have hden := memLp_btbDensity_top_of_hasBTBProperty ρ hBTB
  let K : Lp ℂ ∞ (volume : Measure ℝ) →L[ℂ] (Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ) :=
    (sandwichCLM (embedL2ToRho ρ hAC hden) (hardyRieszProj ∘L mulDensityToL2 ρ hAC hden)).comp
      (mulOpCLM volume)
  have hfun : friedrichsUPlus ρ hcomp hBTB =
      fun γ : ℂ ↦ 1 - (2 * (Real.pi : ℂ) * Complex.I) • K (γ • psiGamma ρ hBTB γ) :=
    funext (friedrichsUPlus_eq_sandwich ρ hcomp hBTB)
  have hK : DifferentiableOn ℂ (fun γ : ℂ ↦ K (γ • psiGamma ρ hBTB γ))
      (Metric.ball (0 : ℂ) (btbSmallRadius ρ hBTB)) :=
    K.differentiable.comp_differentiableOn
      (differentiableOn_id.smul (differentiableOn_psiGamma ρ hBTB))
  rw [hfun]
  exact (differentiableOn_const _).sub (hK.const_smul (2 * (Real.pi : ℂ) * Complex.I))

/-- Holomorphy of `U_γ⁺` on `ball 0 (friedrichsUnitaryRadius ρ hBTB)`. -/
theorem differentiableOn_friedrichsUPlus_unitaryBall (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hcomp : IsCompact ρ.support) (hBTB : HasBTBProperty ρ) :
    DifferentiableOn ℂ (friedrichsUPlus ρ hcomp hBTB)
      (Metric.ball (0 : ℂ) (friedrichsUnitaryRadius ρ hBTB)) :=
  (differentiableOn_friedrichsUPlus ρ hcomp hBTB).mono
    (Metric.ball_subset_ball (friedrichsUnitaryRadius_lt_btbSmallRadius ρ hBTB).le)

/-- Holomorphy of `U_γ⁻` on `ball 0 (btbSmallRadius ρ hBTB)`. -/
theorem differentiableOn_friedrichsUMinus (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hcomp : IsCompact ρ.support) (hBTB : HasBTBProperty ρ) :
    DifferentiableOn ℂ (friedrichsUMinus ρ hcomp hBTB)
      (Metric.ball (0 : ℂ) (btbSmallRadius ρ hBTB)) := by
  have hAC := absolutelyContinuous_of_hasBTBProperty ρ hBTB
  have hden := memLp_btbDensity_top_of_hasBTBProperty ρ hBTB
  let K : Lp ℂ ∞ (volume : Measure ℝ) →L[ℂ] (Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ) :=
    (sandwichCLM (embedL2ToRho ρ hAC hden ∘L hardyRieszProj) (mulDensityToL2 ρ hAC hden)).comp
      (mulOpCLM volume)
  have hfun : friedrichsUMinus ρ hcomp hBTB =
      fun γ : ℂ ↦ 1 + (2 * (Real.pi : ℂ) * Complex.I) • K (γ • psiGammaConjStar ρ hBTB γ) :=
    funext (friedrichsUMinus_eq_sandwich ρ hcomp hBTB)
  have hK : DifferentiableOn ℂ (fun γ : ℂ ↦ K (γ • psiGammaConjStar ρ hBTB γ))
      (Metric.ball (0 : ℂ) (btbSmallRadius ρ hBTB)) :=
    K.differentiable.comp_differentiableOn
      (differentiableOn_id.smul (differentiableOn_psiGammaConjStar ρ hBTB))
  rw [hfun]
  exact (differentiableOn_const _).add (hK.const_smul (2 * (Real.pi : ℂ) * Complex.I))

/-- Holomorphy of `U_γ⁻` on `ball 0 (friedrichsUnitaryRadius ρ hBTB)`. -/
theorem differentiableOn_friedrichsUMinus_unitaryBall (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hcomp : IsCompact ρ.support) (hBTB : HasBTBProperty ρ) :
    DifferentiableOn ℂ (friedrichsUMinus ρ hcomp hBTB)
      (Metric.ball (0 : ℂ) (friedrichsUnitaryRadius ρ hBTB)) :=
  (differentiableOn_friedrichsUMinus ρ hcomp hBTB).mono
    (Metric.ball_subset_ball (friedrichsUnitaryRadius_lt_btbSmallRadius ρ hBTB).le)

/-- Complex derivative of `γ ↦ U_γ⁺` at `γ = 0`. -/
theorem hasDerivAt_friedrichsUPlus_zero (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hcomp : IsCompact ρ.support) (hBTB : HasBTBProperty ρ) :
    HasDerivAt (friedrichsUPlus ρ hcomp hBTB)
      (-(2 * (Real.pi : ℂ) * Complex.I) •
        (embedL2ToRho ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
            (memLp_btbDensity_top_of_hasBTBProperty ρ hBTB) ∘L
          hardyRieszProj ∘L
          mulDensityToL2 ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
            (memLp_btbDensity_top_of_hasBTBProperty ρ hBTB)))
      0 := by
  have hAC := absolutelyContinuous_of_hasBTBProperty ρ hBTB
  have hden := memLp_btbDensity_top_of_hasBTBProperty ρ hBTB
  let K : Lp ℂ ∞ (volume : Measure ℝ) →L[ℂ] (Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ) :=
    (sandwichCLM (embedL2ToRho ρ hAC hden) (hardyRieszProj ∘L mulDensityToL2 ρ hAC hden)).comp
      (mulOpCLM volume)
  have hfun : friedrichsUPlus ρ hcomp hBTB =
      fun γ : ℂ ↦ 1 - (2 * (Real.pi : ℂ) * Complex.I) • K (γ • psiGamma ρ hBTB γ) :=
    funext (friedrichsUPlus_eq_sandwich ρ hcomp hBTB)
  have hK1 : K 1 =
      embedL2ToRho ρ hAC hden ∘L hardyRieszProj ∘L mulDensityToL2 ρ hAC hden := by
    simp only [K, comp_apply, mulOpCLM_apply, mulOp_one_eq_id, sandwichCLM_apply, id_comp]
  have hK_deriv : HasDerivAt (fun γ : ℂ ↦ K (γ • psiGamma ρ hBTB γ)) (K 1) 0 :=
    K.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_id_smul_psiGamma_zero ρ hBTB)
  have hd : HasDerivAt
      (fun γ : ℂ ↦ 1 - (2 * (Real.pi : ℂ) * Complex.I) • K (γ • psiGamma ρ hBTB γ))
      (0 - (2 * (Real.pi : ℂ) * Complex.I) • K 1) 0 :=
    (hasDerivAt_const 0 (1 : Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ)).sub
      (hK_deriv.const_smul (2 * (Real.pi : ℂ) * Complex.I))
  rw [hfun]
  simpa only [zero_sub, ← neg_smul, hK1] using hd

/-- Complex derivative of `γ ↦ U_γ⁻` at `γ = 0`. -/
theorem hasDerivAt_friedrichsUMinus_zero (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hcomp : IsCompact ρ.support) (hBTB : HasBTBProperty ρ) :
    HasDerivAt (friedrichsUMinus ρ hcomp hBTB)
      ((2 * (Real.pi : ℂ) * Complex.I) •
        (embedL2ToRho ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
            (memLp_btbDensity_top_of_hasBTBProperty ρ hBTB) ∘L
          hardyRieszProj ∘L
          mulDensityToL2 ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
            (memLp_btbDensity_top_of_hasBTBProperty ρ hBTB)))
      0 := by
  have hAC := absolutelyContinuous_of_hasBTBProperty ρ hBTB
  have hden := memLp_btbDensity_top_of_hasBTBProperty ρ hBTB
  let K : Lp ℂ ∞ (volume : Measure ℝ) →L[ℂ] (Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ) :=
    (sandwichCLM (embedL2ToRho ρ hAC hden ∘L hardyRieszProj) (mulDensityToL2 ρ hAC hden)).comp
      (mulOpCLM volume)
  have hfun : friedrichsUMinus ρ hcomp hBTB =
      fun γ : ℂ ↦ 1 + (2 * (Real.pi : ℂ) * Complex.I) • K (γ • psiGammaConjStar ρ hBTB γ) :=
    funext (friedrichsUMinus_eq_sandwich ρ hcomp hBTB)
  have hK1 : K 1 =
      embedL2ToRho ρ hAC hden ∘L hardyRieszProj ∘L mulDensityToL2 ρ hAC hden := by
    simp only [K, comp_apply, mulOpCLM_apply, mulOp_one_eq_id, sandwichCLM_apply, id_comp,
      comp_assoc]
  have hK_deriv : HasDerivAt (fun γ : ℂ ↦ K (γ • psiGammaConjStar ρ hBTB γ)) (K 1) 0 :=
    K.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_id_smul_psiGammaConjStar_zero ρ hBTB)
  have hd : HasDerivAt
      (fun γ : ℂ ↦ 1 + (2 * (Real.pi : ℂ) * Complex.I) • K (γ • psiGammaConjStar ρ hBTB γ))
      (0 + (2 * (Real.pi : ℂ) * Complex.I) • K 1) 0 :=
    (hasDerivAt_const 0 (1 : Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ)).add
      (hK_deriv.const_smul (2 * (Real.pi : ℂ) * Complex.I))
  rw [hfun]
  simpa only [zero_add, hK1] using hd

end FriedrichsHolomorphy

/-! ### Part 2: Unitary Equivalence and HUE (`tuneq` / `uniteq`) -/

section Tuneq

/-- For real `γ`, `(U_γ⁺)⋆ = U_γ⁻`. -/
theorem adjoint_friedrichsUPlus_of_real (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hcomp : IsCompact ρ.support) (hBTB : HasBTBProperty ρ) (γ : ℝ) :
    ContinuousLinearMap.adjoint (friedrichsUPlus ρ hcomp hBTB (γ : ℂ)) =
      friedrichsUMinus ρ hcomp hBTB (γ : ℂ) := by
  have hAC := absolutelyContinuous_of_hasBTBProperty ρ hBTB
  have hden := memLp_btbDensity_top_of_hasBTBProperty ρ hBTB
  have hadj1 : ContinuousLinearMap.adjoint (1 : Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ) = 1 :=
    ContinuousLinearMap.adjoint_id
  have hconj : starRingEnd ℂ (2 * (Real.pi : ℂ) * Complex.I * (γ : ℂ)) =
      -(2 * (Real.pi : ℂ) * Complex.I * (γ : ℂ)) := by
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [friedrichsUPlus_eq, friedrichsUMinus_eq, map_sub, hadj1, map_smulₛₗ, hconj, neg_smul,
    sub_neg_eq_add, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, adjoint_embedL2ToRho ρ hAC hden,
    adjoint_mulDensityToL2 ρ hAC hden, isSelfAdjoint_hardyRieszProj.adjoint_eq,
    Lp.adjoint_multiplicationOperator, psiGammaConjStar_of_real, comp_assoc, comp_assoc]

/-- For real `γ` with `|γ| < friedrichsUnitaryRadius ρ hBTB`, `U_γ⁺` is unitary. -/
theorem friedrichsUPlus_mem_unitary (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hcomp : IsCompact ρ.support) (hBTB : HasBTBProperty ρ) {γ : ℝ}
    (hγ : |γ| < friedrichsUnitaryRadius ρ hBTB) :
    friedrichsUPlus ρ hcomp hBTB (γ : ℂ) ∈ unitary (Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ) := by
  have hγ_ball : (γ : ℂ) ∈ Metric.ball (0 : ℂ) (friedrichsUnitaryRadius ρ hBTB) := by
    simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using hγ
  obtain ⟨hpm, hmp⟩ := friedrichsUPlus_and_UMinus_mul_eq_one ρ hcomp hBTB hγ_ball
  have hstar : star (friedrichsUPlus ρ hcomp hBTB (γ : ℂ)) =
      friedrichsUMinus ρ hcomp hBTB (γ : ℂ) := by
    rw [ContinuousLinearMap.star_eq_adjoint, adjoint_friedrichsUPlus_of_real]
  rw [Unitary.mem_iff, hstar]
  exact ⟨hmp, hpm⟩

/-- Friedrichs similarity identity on the full complex disk
`ball 0 (friedrichsUnitaryRadius ρ hBTB)`: `A + γ B = U_γ⁻ A U_γ⁺`. -/
theorem add_smul_eq_friedrichsUMinus_mul_friedrichsUPlus (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hcomp : IsCompact ρ.support) (hBTB : HasBTBProperty ρ) {γ : ℂ}
    (hγ : γ ∈ Metric.ball (0 : ℂ) (friedrichsUnitaryRadius ρ hBTB)) :
    multIdOp ρ hcomp + γ • rankOneUnitPerturb ρ =
      friedrichsUMinus ρ hcomp hBTB γ * multIdOp ρ hcomp * friedrichsUPlus ρ hcomp hBTB γ := by
  have hγ_small : γ ∈ Metric.ball (0 : ℂ) (btbSmallRadius ρ hBTB) :=
    Metric.ball_subset_ball (friedrichsUnitaryRadius_lt_btbSmallRadius ρ hBTB).le hγ
  have hinter := friedrichs_intertwine_plus (isSelfAdjoint_multIdOp ρ hcomp)
    (memDomGamma_friedrichsRPlus ρ hcomp hBTB γ) (friedrichsRPlus_eq ρ hcomp hBTB hγ_small)
  rw [← friedrichsUPlus_def ρ hcomp hBTB γ] at hinter
  calc multIdOp ρ hcomp + γ • rankOneUnitPerturb ρ
      = (friedrichsUMinus ρ hcomp hBTB γ * friedrichsUPlus ρ hcomp hBTB γ) *
          (multIdOp ρ hcomp + γ • rankOneUnitPerturb ρ) := by
          rw [friedrichsUMinus_mul_friedrichsUPlus ρ hcomp hBTB hγ, one_mul]
    _ = friedrichsUMinus ρ hcomp hBTB γ *
          (friedrichsUPlus ρ hcomp hBTB γ * (multIdOp ρ hcomp + γ • rankOneUnitPerturb ρ)) := by
          rw [mul_assoc]
    _ = friedrichsUMinus ρ hcomp hBTB γ * multIdOp ρ hcomp * friedrichsUPlus ρ hcomp hBTB γ := by
          rw [← hinter, mul_assoc]

/-- The unitary operator family `U : ℝ → unitary (L²(ℝ, ρ) →L[ℂ] L²(ℝ, ρ))` extending to
`friedrichsUPlus` on `(-friedrichsUnitaryRadius ρ hBTB, friedrichsUnitaryRadius ρ hBTB)`. -/
def friedrichsUnitary (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hcomp : IsCompact ρ.support)
    (hBTB : HasBTBProperty ρ) (γ : ℝ) : unitary (Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ) := by
  classical
  exact if hγ : |γ| < friedrichsUnitaryRadius ρ hBTB then
    ⟨friedrichsUPlus ρ hcomp hBTB (γ : ℂ), friedrichsUPlus_mem_unitary ρ hcomp hBTB hγ⟩
  else 1

theorem friedrichsUnitary_coe_of_lt (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hcomp : IsCompact ρ.support) (hBTB : HasBTBProperty ρ) {γ : ℝ}
    (hγ : |γ| < friedrichsUnitaryRadius ρ hBTB) :
    (friedrichsUnitary ρ hcomp hBTB γ : Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ) =
      friedrichsUPlus ρ hcomp hBTB (γ : ℂ) := by
  classical
  rw [friedrichsUnitary, dite_eq_left hγ]

theorem friedrichsUnitary_inv_coe_of_lt (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hcomp : IsCompact ρ.support) (hBTB : HasBTBProperty ρ) {γ : ℝ}
    (hγ : |γ| < friedrichsUnitaryRadius ρ hBTB) :
    (((friedrichsUnitary ρ hcomp hBTB γ)⁻¹ : unitary (Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ)) :
        Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ) =
      friedrichsUMinus ρ hcomp hBTB (γ : ℂ) := by
  change star (friedrichsUnitary ρ hcomp hBTB γ : Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ) = _
  rw [friedrichsUnitary_coe_of_lt ρ hcomp hBTB hγ, ContinuousLinearMap.star_eq_adjoint,
    adjoint_friedrichsUPlus_of_real]

/-- Unitary equivalence result (`tuneq` / `uniteq` in `arXiv:2012.01070v1`): if `ρ` has the BTB
property, then for `δ = friedrichsUnitaryRadius ρ hBTB > 0`, `U_γ⁺` is holomorphic on `ball 0 δ`,
unitary for real `|γ| < δ`, and satisfies `A + γ B = (U_γ⁺)⁻¹ A U_γ⁺ = U_γ⁻ A U_γ⁺`. -/
theorem tuneq_of_hasBTBProperty (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hcomp : IsCompact ρ.support) (hBTB : HasBTBProperty ρ) :
    0 < friedrichsUnitaryRadius ρ hBTB ∧
      DifferentiableOn ℂ (friedrichsUPlus ρ hcomp hBTB)
        (Metric.ball (0 : ℂ) (friedrichsUnitaryRadius ρ hBTB)) ∧
      (∀ γ : ℝ, |γ| < friedrichsUnitaryRadius ρ hBTB →
        friedrichsUPlus ρ hcomp hBTB (γ : ℂ) ∈ unitary (Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ)) ∧
      (∀ γ : ℝ, |γ| < friedrichsUnitaryRadius ρ hBTB →
        multIdOp ρ hcomp + (γ : ℂ) • rankOneUnitPerturb ρ =
          friedrichsUMinus ρ hcomp hBTB (γ : ℂ) * multIdOp ρ hcomp *
            friedrichsUPlus ρ hcomp hBTB (γ : ℂ)) := by
  refine ⟨friedrichsUnitaryRadius_pos ρ hBTB,
    differentiableOn_friedrichsUPlus_unitaryBall ρ hcomp hBTB,
    fun γ hγ ↦ friedrichsUPlus_mem_unitary ρ hcomp hBTB hγ, fun γ hγ ↦ ?_⟩
  have hγ_ball : (γ : ℂ) ∈ Metric.ball (0 : ℂ) (friedrichsUnitaryRadius ρ hBTB) := by
    simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using hγ
  exact add_smul_eq_friedrichsUMinus_mul_friedrichsUPlus ρ hcomp hBTB hγ_ball

/-- HUE conclusion of `tuneq` (`arXiv:2012.01070v1`): if `ρ` has the BTB property, then
`(multIdOp ρ hcomp, rankOneUnitPerturb ρ)` has the Holomorphic Unitary Equivalence property. -/
theorem hasHUEProperty_of_hasBTBProperty (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hcomp : IsCompact ρ.support) (hBTB : HasBTBProperty ρ) :
    HasHUEProperty (multIdOp ρ hcomp) (rankOneUnitPerturb ρ) := by
  rw [hasHUEProperty_iff]
  refine ⟨friedrichsUnitaryRadius ρ hBTB, friedrichsUnitaryRadius_pos ρ hBTB,
    friedrichsUnitary ρ hcomp hBTB, friedrichsUPlus ρ hcomp hBTB,
    differentiableOn_friedrichsUPlus_unitaryBall ρ hcomp hBTB,
    fun γ hγ ↦ (friedrichsUnitary_coe_of_lt ρ hcomp hBTB hγ).symm, fun γ hγ ↦ ?_⟩
  rw [friedrichsUnitary_coe_of_lt ρ hcomp hBTB hγ, friedrichsUnitary_inv_coe_of_lt ρ hcomp hBTB hγ]
  have hγ_ball : (γ : ℂ) ∈ Metric.ball (0 : ℂ) (friedrichsUnitaryRadius ρ hBTB) := by
    simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using hγ
  exact add_smul_eq_friedrichsUMinus_mul_friedrichsUPlus ρ hcomp hBTB hγ_ball

end Tuneq

/-! ### Part 3: Link Between `cfcC` on `multIdOp ρ hcomp` and `Lp.multiplicationOperator` -/

section FunctionalCalculusBridge

/-- Zero extension `φ₀ : ℝ → ℂ` of `φ ∈ C([-M, M], ℂ)` outside `[-M, M]`. -/
def zeroExtIcc (M : ℝ) (φ : C(Set.Icc (-M) M, ℂ)) (t : ℝ) : ℂ :=
  if ht : t ∈ Set.Icc (-M) M then φ ⟨t, ht⟩ else 0

theorem zeroExtIcc_def (M : ℝ) (φ : C(Set.Icc (-M) M, ℂ)) (t : ℝ) :
    zeroExtIcc M φ t = if ht : t ∈ Set.Icc (-M) M then φ ⟨t, ht⟩ else 0 := by
  rw [zeroExtIcc]

@[simp]
theorem zeroExtIcc_of_mem {M : ℝ} (φ : C(Set.Icc (-M) M, ℂ)) {t : ℝ}
    (ht : t ∈ Set.Icc (-M) M) : zeroExtIcc M φ t = φ ⟨t, ht⟩ := by
  rw [zeroExtIcc_def, dite_eq_left ht]

@[simp]
theorem zeroExtIcc_of_notMem {M : ℝ} (φ : C(Set.Icc (-M) M, ℂ)) {t : ℝ}
    (ht : t ∉ Set.Icc (-M) M) : zeroExtIcc M φ t = 0 := by
  rw [zeroExtIcc_def, dite_eq_right ht]

theorem measurable_zeroExtIcc (M : ℝ) (φ : C(Set.Icc (-M) M, ℂ)) :
    Measurable (zeroExtIcc M φ) := by
  by_cases hM : 0 ≤ M
  · have heq : zeroExtIcc M φ = (Set.Icc (-M) M).indicator (clampExt hM φ) := by
      ext t
      by_cases ht : t ∈ Set.Icc (-M) M
      · rw [zeroExtIcc_of_mem φ ht, Set.indicator_of_mem ht, clampExt_eq_of_mem hM φ ht]
      · rw [zeroExtIcc_of_notMem φ ht, Set.indicator_of_notMem ht]
    rw [heq]
    exact (continuous_clampExt hM φ).measurable.indicator measurableSet_Icc
  · have hemp : Set.Icc (-M) M = ∅ := Set.Icc_eq_empty (by linarith)
    have heq : zeroExtIcc M φ = 0 := by
      ext t
      have ht : t ∉ Set.Icc (-M) M := by rw [hemp]; exact Set.notMem_empty t
      rw [zeroExtIcc_of_notMem φ ht, Pi.zero_apply]
    rw [heq]
    exact measurable_const

theorem norm_zeroExtIcc_le (M : ℝ) (φ : C(Set.Icc (-M) M, ℂ)) (t : ℝ) :
    ‖zeroExtIcc M φ t‖ ≤ ‖φ‖ := by
  by_cases ht : t ∈ Set.Icc (-M) M
  · rw [zeroExtIcc_of_mem φ ht]; exact φ.norm_coe_le_norm ⟨t, ht⟩
  · rw [zeroExtIcc_of_notMem φ ht, norm_zero]; exact norm_nonneg φ

theorem memLp_zeroExtIcc (μ : Measure ℝ) (M : ℝ) (φ : C(Set.Icc (-M) M, ℂ)) :
    MemLp (zeroExtIcc M φ) ∞ μ :=
  memLp_top_of_bound (measurable_zeroExtIcc M φ).aestronglyMeasurable ‖φ‖
    (.of_forall (norm_zeroExtIcc_le M φ))

theorem memLp_zeroExtIcc_of_nonneg (μ : Measure ℝ) {M : ℝ} (hM : 0 ≤ M)
    (φ : C(Set.Icc (-M) M, ℂ)) : MemLp (zeroExtIcc M φ) ∞ μ := by
  have heq : zeroExtIcc M φ = (Set.Icc (-M) M).indicator (clampExt hM φ) := by
    ext t
    by_cases ht : t ∈ Set.Icc (-M) M
    · rw [zeroExtIcc_of_mem φ ht, Set.indicator_of_mem ht, clampExt_eq_of_mem hM φ ht]
    · rw [zeroExtIcc_of_notMem φ ht, Set.indicator_of_notMem ht]
  rw [heq]
  exact memLp_top_of_bound
    ((continuous_clampExt hM φ).measurable.indicator measurableSet_Icc).aestronglyMeasurable
    ‖φ‖ (.of_forall fun t ↦ by
      by_cases ht : t ∈ Set.Icc (-M) M
      · rw [Set.indicator_of_mem ht, clampExt_eq_of_mem hM φ ht]
        exact φ.norm_coe_le_norm ⟨t, ht⟩
      · rw [Set.indicator_of_notMem ht, norm_zero]
        exact norm_nonneg φ)

/-- Zero extension `φ₀` as an element of `L∞(ℝ, ρ)`. -/
def zeroExtIccLp (ρ : Measure ℝ) {M : ℝ} (hM : 0 ≤ M) (φ : C(Set.Icc (-M) M, ℂ)) :
    Lp ℂ ∞ ρ :=
  (memLp_zeroExtIcc_of_nonneg ρ hM φ).toLp (zeroExtIcc M φ)

theorem zeroExtIccLp_def (ρ : Measure ℝ) {M : ℝ} (hM : 0 ≤ M) (φ : C(Set.Icc (-M) M, ℂ)) :
    zeroExtIccLp ρ hM φ = (memLp_zeroExtIcc_of_nonneg ρ hM φ).toLp (zeroExtIcc M φ) := by
  rw [zeroExtIccLp]

theorem coeFn_zeroExtIccLp (ρ : Measure ℝ) {M : ℝ} (hM : 0 ≤ M) (φ : C(Set.Icc (-M) M, ℂ)) :
    ⇑(zeroExtIccLp ρ hM φ) =ᵐ[ρ] zeroExtIcc M φ := by
  rw [zeroExtIccLp_def]
  exact (memLp_zeroExtIcc_of_nonneg ρ hM φ).coeFn_toLp

/-- Zero extension `φ₀` as an element of `L∞(ℝ)` with respect to Lebesgue measure. -/
def zeroExtIccLinf (M : ℝ) (φ : C(Set.Icc (-M) M, ℂ)) : Lp ℂ ∞ (volume : Measure ℝ) :=
  (memLp_zeroExtIcc volume M φ).toLp (zeroExtIcc M φ)

theorem zeroExtIccLinf_def (M : ℝ) (φ : C(Set.Icc (-M) M, ℂ)) :
    zeroExtIccLinf M φ = (memLp_zeroExtIcc volume M φ).toLp (zeroExtIcc M φ) := by
  rw [zeroExtIccLinf]

theorem coeFn_zeroExtIccLinf (M : ℝ) (φ : C(Set.Icc (-M) M, ℂ)) :
    ⇑(zeroExtIccLinf M φ) =ᵐ[volume] zeroExtIcc M φ := by
  rw [zeroExtIccLinf_def]
  exact (memLp_zeroExtIcc volume M φ).coeFn_toLp

/-- Under `ρ ≪ volume`, restricting `zeroExtIccLinf M φ` to `L∞(ℝ, ρ)` recovers
`zeroExtIccLp ρ hM φ`. -/
theorem embedLinfToLinfRho_zeroExtIccLinf (ρ : Measure ℝ) (hAC : ρ ≪ volume)
    {M : ℝ} (hM : 0 ≤ M) (φ : C(Set.Icc (-M) M, ℂ)) :
    embedLinfToLinfRho ρ hAC (zeroExtIccLinf M φ) = zeroExtIccLp ρ hM φ := by
  apply Lp.ext
  filter_upwards [coeFn_embedLinfToLinfRho ρ hAC (zeroExtIccLinf M φ),
    hAC.ae_eq (coeFn_zeroExtIccLinf M φ), coeFn_zeroExtIccLp ρ hM φ] with t h1 h2 h3
  rw [h1, h2, h3]

private def specFun (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hcomp : IsCompact ρ.support)
    (f : C(spectrum ℂ (multIdOp ρ hcomp), ℂ)) (t : ℝ) : ℂ := by
  classical
  exact if ht : t ∈ ρ.support then
    f ⟨(t : ℂ), by rw [spectrum_multIdOp ρ hcomp]; exact ⟨t, ht, rfl⟩⟩ else 0

private lemma specFun_of_mem {ρ : Measure ℝ} [IsFiniteMeasure ρ] (hcomp : IsCompact ρ.support)
    (f : C(spectrum ℂ (multIdOp ρ hcomp), ℂ)) {t : ℝ} (ht : t ∈ ρ.support) :
    specFun ρ hcomp f t = f ⟨(t : ℂ), by rw [spectrum_multIdOp ρ hcomp]; exact ⟨t, ht, rfl⟩⟩ := by
  classical
  rw [specFun, dite_eq_left ht]

private lemma measurable_specFun (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hcomp : IsCompact ρ.support) (f : C(spectrum ℂ (multIdOp ρ hcomp), ℂ)) :
    Measurable (specFun ρ hcomp f) := by
  classical
  have hpiece : specFun ρ hcomp f = ρ.support.piecewise (specFun ρ hcomp f) 0 := by
    ext t
    by_cases ht : t ∈ ρ.support
    · rw [Set.piecewise_eq_of_mem _ _ _ ht]
    · rw [Set.piecewise_eq_of_notMem _ _ _ ht, specFun, dite_eq_right ht, Pi.zero_apply]
  have hcont_on : ContinuousOn (specFun ρ hcomp f) ρ.support := by
    rw [continuousOn_iff_continuous_domRestrict]
    let g : ρ.support → spectrum ℂ (multIdOp ρ hcomp) := fun t ↦
      ⟨(t.1 : ℂ), by rw [spectrum_multIdOp ρ hcomp]; exact ⟨t.1, t.2, rfl⟩⟩
    have hg : Continuous g :=
      (Complex.continuous_ofReal.comp continuous_subtype_val).subtype_mk _
    exact (f.continuous.comp hg).congr fun t ↦ (specFun_of_mem hcomp f t.2).symm
  rw [hpiece]
  exact hcont_on.measurable_piecewise continuousOn_const hcomp.isClosed.measurableSet

private lemma memLp_specFun (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hcomp : IsCompact ρ.support) (f : C(spectrum ℂ (multIdOp ρ hcomp), ℂ)) :
    MemLp (specFun ρ hcomp f) ∞ ρ := by
  classical
  refine memLp_top_of_bound (measurable_specFun ρ hcomp f).aestronglyMeasurable ‖f‖
    (.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ ρ.support
  · rw [specFun_of_mem hcomp f ht]; exact f.norm_coe_le_norm _
  · rw [specFun, dite_eq_right ht, norm_zero]; exact norm_nonneg f

private def toSpecLp (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hcomp : IsCompact ρ.support)
    (f : C(spectrum ℂ (multIdOp ρ hcomp), ℂ)) : Lp ℂ ∞ ρ :=
  (memLp_specFun ρ hcomp f).toLp (specFun ρ hcomp f)

private lemma coeFn_toSpecLp (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hcomp : IsCompact ρ.support) (f : C(spectrum ℂ (multIdOp ρ hcomp), ℂ)) :
    ⇑(toSpecLp ρ hcomp f) =ᵐ[ρ] specFun ρ hcomp f :=
  (memLp_specFun ρ hcomp f).coeFn_toLp

private lemma norm_toSpecLp_le (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hcomp : IsCompact ρ.support) (f : C(spectrum ℂ (multIdOp ρ hcomp), ℂ)) :
    ‖toSpecLp ρ hcomp f‖ ≤ ‖f‖ := by
  rw [toSpecLp, Lp.norm_toLp, eLpNorm_exponent_top (memLp_specFun ρ hcomp f).aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal (norm_nonneg f) (eLpNormEssSup_le_of_ae_bound ?_)
  filter_upwards [ae_iff.mpr ρ.measure_compl_support] with t ht
  have ht' : t ∈ ρ.support := by simpa only [Set.mem_compl_iff, not_not] using ht
  rw [specFun_of_mem hcomp f ht']
  exact f.norm_coe_le_norm _

private def multIdCfcHom (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hcomp : IsCompact ρ.support) :
    C(spectrum ℂ (multIdOp ρ hcomp), ℂ) →⋆ₐ[ℂ] (Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ) where
  toFun f := Lp.multiplicationOperator (toSpecLp ρ hcomp f)
  map_one' := by
    change Lp.multiplicationOperator (toSpecLp ρ hcomp 1) = ContinuousLinearMap.id ℂ (Lp ℂ 2 ρ)
    rw [← mulOp_one_eq_id ρ]
    congr 1; apply Lp.ext
    filter_upwards [coeFn_toSpecLp ρ hcomp 1, Lp.coeFn_one (E := ℂ) (μ := ρ),
      ae_iff.mpr ρ.measure_compl_support] with t h1 h2 hsupp
    have ht : t ∈ ρ.support := by simpa only [Set.mem_compl_iff, not_not] using hsupp
    rw [h1, h2, specFun_of_mem hcomp 1 ht, ContinuousMap.one_apply, Pi.one_apply]
  map_mul' f₁ f₂ := by
    rw [ContinuousLinearMap.mul_def, Lp.multiplicationOperator_comp_multiplicationOperator]
    congr 1; apply Lp.ext
    filter_upwards [coeFn_toSpecLp ρ hcomp (f₁ * f₂),
      Lp.coeFn_mul (toSpecLp ρ hcomp f₁) (toSpecLp ρ hcomp f₂),
      coeFn_toSpecLp ρ hcomp f₁, coeFn_toSpecLp ρ hcomp f₂,
      ae_iff.mpr ρ.measure_compl_support] with t h12 hmul h1 h2 hsupp
    have ht : t ∈ ρ.support := by simpa only [Set.mem_compl_iff, not_not] using hsupp
    rw [h12, hmul, Pi.mul_apply, h1, h2, specFun_of_mem hcomp (f₁ * f₂) ht,
      specFun_of_mem hcomp f₁ ht, specFun_of_mem hcomp f₂ ht, ContinuousMap.mul_apply]
  map_zero' := by
    rw [← Lp.multiplicationOperator_zero (E := ℂ) (μ := ρ)]
    congr 1; apply Lp.ext
    filter_upwards [coeFn_toSpecLp ρ hcomp 0, Lp.coeFn_zero ℂ ∞ ρ,
      ae_iff.mpr ρ.measure_compl_support] with t h1 h2 hsupp
    have ht : t ∈ ρ.support := by simpa only [Set.mem_compl_iff, not_not] using hsupp
    rw [h1, h2, specFun_of_mem hcomp 0 ht, ContinuousMap.zero_apply, Pi.zero_apply]
  map_add' f₁ f₂ := by
    rw [← Lp.multiplicationOperator_add]
    congr 1; apply Lp.ext
    filter_upwards [coeFn_toSpecLp ρ hcomp (f₁ + f₂),
      Lp.coeFn_add (toSpecLp ρ hcomp f₁) (toSpecLp ρ hcomp f₂),
      coeFn_toSpecLp ρ hcomp f₁, coeFn_toSpecLp ρ hcomp f₂,
      ae_iff.mpr ρ.measure_compl_support] with t h12 hadd h1 h2 hsupp
    have ht : t ∈ ρ.support := by simpa only [Set.mem_compl_iff, not_not] using hsupp
    rw [h12, hadd, Pi.add_apply, h1, h2, specFun_of_mem hcomp (f₁ + f₂) ht,
      specFun_of_mem hcomp f₁ ht, specFun_of_mem hcomp f₂ ht, ContinuousMap.add_apply]
  commutes' c := by
    change Lp.multiplicationOperator (toSpecLp ρ hcomp (algebraMap ℂ _ c)) =
      c • ContinuousLinearMap.id ℂ (Lp ℂ 2 ρ)
    rw [← Lp.multiplicationOperator_algebraMap (E := ℂ) (μ := ρ) c]
    congr 1; apply Lp.ext
    filter_upwards [coeFn_toSpecLp ρ hcomp (algebraMap ℂ _ c),
      Lp.coeFn_algebraMap (R := ℂ) (μ := ρ) c,
      ae_iff.mpr ρ.measure_compl_support] with t h1 h2 hsupp
    have ht : t ∈ ρ.support := by simpa only [Set.mem_compl_iff, not_not] using hsupp
    rw [h1, h2, specFun_of_mem hcomp (algebraMap ℂ _ c) ht]
    rfl
  map_star' f := by
    rw [ContinuousLinearMap.star_eq_adjoint, Lp.adjoint_multiplicationOperator]
    congr 1; apply Lp.ext
    filter_upwards [coeFn_toSpecLp ρ hcomp (star f), Lp.coeFn_star (toSpecLp ρ hcomp f),
      coeFn_toSpecLp ρ hcomp f, ae_iff.mpr ρ.measure_compl_support] with t h1 h2 h3 hsupp
    have ht : t ∈ ρ.support := by simpa only [Set.mem_compl_iff, not_not] using hsupp
    rw [h1, h2, Pi.star_apply, h3, specFun_of_mem hcomp (star f) ht, specFun_of_mem hcomp f ht]
    rfl

private lemma cfcHom_multIdOp_eq (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hcomp : IsCompact ρ.support) :
    cfcHom (isSelfAdjoint_multIdOp ρ hcomp).isStarNormal = multIdCfcHom ρ hcomp := by
  refine cfcHom_eq_of_continuous_of_map_id (isSelfAdjoint_multIdOp ρ hcomp).isStarNormal
    (multIdCfcHom ρ hcomp) ?_ ?_
  · refine AddMonoidHomClass.continuous_of_bound (multIdCfcHom ρ hcomp) 1 fun f ↦ ?_
    rw [one_mul]
    exact (Lp.norm_multiplicationOperator_le (toSpecLp ρ hcomp f)).trans
      (norm_toSpecLp_le ρ hcomp f)
  · conv_rhs => rw [multIdOp_def]
    change Lp.multiplicationOperator (toSpecLp ρ hcomp ((ContinuousMap.id ℂ).restrict _)) =
      Lp.multiplicationOperator (specVarLp ρ hcomp)
    congr 1; apply Lp.ext
    filter_upwards [coeFn_toSpecLp ρ hcomp ((ContinuousMap.id ℂ).restrict _),
      coeFn_specVarLp ρ hcomp, ae_iff.mpr ρ.measure_compl_support] with t h1 h2 hsupp
    have ht : t ∈ ρ.support := by simpa only [Set.mem_compl_iff, not_not] using hsupp
    rw [h1, h2, specFun_of_mem hcomp _ ht]
    rfl

/-- **Multiplication functional calculus bridge (`Icc` form)**: for `ρ.support ⊆ [-M, M]`,
`cfcC (clampExt hM φ) (multIdOp ρ hcomp) = Lp.multiplicationOperator (zeroExtIccLp ρ hM φ)`. -/
theorem cfcC_clampExt_eq_multiplicationOperator_of_support_subset_Icc
    (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hcomp : IsCompact ρ.support)
    {M : ℝ} (hM : 0 ≤ M) (hsupp : ρ.support ⊆ Set.Icc (-M) M)
    (φ : C(Set.Icc (-M) M, ℂ)) :
    cfcC (clampExt hM φ) (multIdOp ρ hcomp) =
      Lp.multiplicationOperator (zeroExtIccLp ρ hM φ) := by
  have hcont : ContinuousOn (fun z : ℂ ↦ clampExt hM φ z.re)
      (spectrum ℂ (multIdOp ρ hcomp)) :=
    continuousOn_re_comp_of_continuous (continuous_clampExt hM φ) _
  rw [cfcC_def, cfc_apply (fun z : ℂ ↦ clampExt hM φ z.re) (multIdOp ρ hcomp)
    (isSelfAdjoint_multIdOp ρ hcomp).isStarNormal hcont, cfcHom_multIdOp_eq ρ hcomp]
  change Lp.multiplicationOperator (toSpecLp ρ hcomp _) =
    Lp.multiplicationOperator (zeroExtIccLp ρ hM φ)
  congr 1; apply Lp.ext
  filter_upwards [coeFn_toSpecLp ρ hcomp ⟨_, hcont.domRestrict⟩, coeFn_zeroExtIccLp ρ hM φ,
    ae_iff.mpr ρ.measure_compl_support] with t h1 h2 hsupp_t
  have ht : t ∈ ρ.support := by simpa only [Set.mem_compl_iff, not_not] using hsupp_t
  rw [h1, h2, specFun_of_mem hcomp _ ht, zeroExtIcc_of_mem φ (hsupp ht)]
  exact clampExt_eq_of_mem hM φ (hsupp ht)

/-- **Multiplication functional calculus bridge (`Ioo` form)**: for `M > 0` with
`ρ.support ⊆ (-M, M)`,
`cfcC (clampExt hM.le φ) (multIdOp ρ hcomp)` equals
`Lp.multiplicationOperator (zeroExtIccLp ρ hM.le φ)`. -/
theorem cfcC_clampExt_eq_multiplicationOperator
    (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hcomp : IsCompact ρ.support)
    {M : ℝ} (hM : 0 < M) (hsupp : ρ.support ⊆ Set.Ioo (-M) M)
    (φ : C(Set.Icc (-M) M, ℂ)) :
    cfcC (clampExt hM.le φ) (multIdOp ρ hcomp) =
      Lp.multiplicationOperator (zeroExtIccLp ρ hM.le φ) :=
  cfcC_clampExt_eq_multiplicationOperator_of_support_subset_Icc ρ hcomp hM.le
    (hsupp.trans Set.Ioo_subset_Icc_self) φ

/-- Functional calculus on `multIdOp ρ hcomp` expressed via restriction of `zeroExtIccLinf M φ`
from `L∞(ℝ)` to `L∞(ℝ, ρ)`. -/
theorem cfcC_clampExt_eq_multiplicationOperator_embedLinf
    (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hcomp : IsCompact ρ.support) (hAC : ρ ≪ volume)
    {M : ℝ} (hM : 0 ≤ M) (hsupp : ρ.support ⊆ Set.Icc (-M) M)
    (φ : C(Set.Icc (-M) M, ℂ)) :
    cfcC (clampExt hM φ) (multIdOp ρ hcomp) =
      Lp.multiplicationOperator (embedLinfToLinfRho ρ hAC (zeroExtIccLinf M φ)) := by
  rw [embedLinfToLinfRho_zeroExtIccLinf ρ hAC hM φ]
  exact cfcC_clampExt_eq_multiplicationOperator_of_support_subset_Icc ρ hcomp hM hsupp φ

end FunctionalCalculusBridge

/-! ### Part 4: Perturbed Functional Calculus Representation (`cntfnct` / `rprphiAgm`) -/

section Cntfnct

/-- Perturbed functional calculus (`cntfnct`, `Icc` form in `arXiv:2012.01070v1`): for `|γ| < δ`,
`φ(A_γ) = U_γ⁻ M_{φ₀} U_γ⁺`. -/
theorem cfcC_clampExt_add_smul_eq_of_support_subset_Icc
    (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hcomp : IsCompact ρ.support) (hBTB : HasBTBProperty ρ)
    {M : ℝ} (hM : 0 ≤ M) (hsupp : ρ.support ⊆ Set.Icc (-M) M)
    (φ : C(Set.Icc (-M) M, ℂ)) {γ : ℝ} (hγ : |γ| < friedrichsUnitaryRadius ρ hBTB) :
    cfcC (clampExt hM φ) (multIdOp ρ hcomp + (γ : ℂ) • rankOneUnitPerturb ρ) =
      friedrichsUMinus ρ hcomp hBTB (γ : ℂ) *
        Lp.multiplicationOperator (zeroExtIccLp ρ hM φ) *
        friedrichsUPlus ρ hcomp hBTB (γ : ℂ) := by
  let u : unitary (Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ) :=
    ⟨friedrichsUPlus ρ hcomp hBTB (γ : ℂ), friedrichsUPlus_mem_unitary ρ hcomp hBTB hγ⟩
  have hu_inv : ((u⁻¹ : unitary (Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ)) : Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ) =
      friedrichsUMinus ρ hcomp hBTB (γ : ℂ) := by
    change star (friedrichsUPlus ρ hcomp hBTB (γ : ℂ)) = _
    rw [ContinuousLinearMap.star_eq_adjoint, adjoint_friedrichsUPlus_of_real]
  have hγ_ball : (γ : ℂ) ∈ Metric.ball (0 : ℂ) (friedrichsUnitaryRadius ρ hBTB) := by
    simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs] using hγ
  have hsim := add_smul_eq_friedrichsUMinus_mul_friedrichsUPlus ρ hcomp hBTB hγ_ball
  rw [← hu_inv] at hsim
  rw [hsim, ← unitary_conj_cfcC u (clampExt hM φ) (multIdOp ρ hcomp)
    (isSelfAdjoint_multIdOp ρ hcomp) (continuous_clampExt hM φ),
    cfcC_clampExt_eq_multiplicationOperator_of_support_subset_Icc ρ hcomp hM hsupp φ, hu_inv]

/-- Perturbed functional calculus (`cntfnct` in `arXiv:2012.01070v1`): for `M > 0` with
`ρ.support ⊆ (-M, M)` and real `|γ| < friedrichsUnitaryRadius ρ hBTB`,
`φ(A_γ) = U_γ⁻ M_{φ₀} U_γ⁺`. -/
theorem cfcC_clampExt_add_smul_eq
    (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hcomp : IsCompact ρ.support) (hBTB : HasBTBProperty ρ)
    {M : ℝ} (hM : 0 < M) (hsupp : ρ.support ⊆ Set.Ioo (-M) M)
    (φ : C(Set.Icc (-M) M, ℂ)) {γ : ℝ} (hγ : |γ| < friedrichsUnitaryRadius ρ hBTB) :
    cfcC (clampExt hM.le φ) (multIdOp ρ hcomp + (γ : ℂ) • rankOneUnitPerturb ρ) =
      friedrichsUMinus ρ hcomp hBTB (γ : ℂ) *
        Lp.multiplicationOperator (zeroExtIccLp ρ hM.le φ) *
        friedrichsUPlus ρ hcomp hBTB (γ : ℂ) :=
  cfcC_clampExt_add_smul_eq_of_support_subset_Icc ρ hcomp hBTB hM.le
    (hsupp.trans Set.Ioo_subset_Icc_self) φ hγ

/-- Expanded perturbed functional calculus (`rprphiAgm` in `arXiv:2012.01070v1`):
`φ(A_γ) = (1 + 2πi γ J P_+ M_{ψ_γ⋆} M_{ρ̃}) M_{φ₀} (1 - 2πi γ J M_{ψ_γ} P_+ M_{ρ̃})`
for real `|γ| < friedrichsUnitaryRadius ρ hBTB`. -/
theorem cfcC_clampExt_add_smul_expanded
    (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hcomp : IsCompact ρ.support) (hBTB : HasBTBProperty ρ)
    {M : ℝ} (hM : 0 < M) (hsupp : ρ.support ⊆ Set.Ioo (-M) M)
    (φ : C(Set.Icc (-M) M, ℂ)) {γ : ℝ} (hγ : |γ| < friedrichsUnitaryRadius ρ hBTB) :
    cfcC (clampExt hM.le φ) (multIdOp ρ hcomp + (γ : ℂ) • rankOneUnitPerturb ρ) =
      (1 + (2 * (Real.pi : ℂ) * Complex.I * (γ : ℂ)) •
        (embedL2ToRho ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
            (memLp_btbDensity_top_of_hasBTBProperty ρ hBTB) ∘L
          hardyRieszProj ∘L
          Lp.multiplicationOperator (star (psiGamma ρ hBTB (γ : ℂ))) ∘L
          mulDensityToL2 ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
            (memLp_btbDensity_top_of_hasBTBProperty ρ hBTB))) *
        Lp.multiplicationOperator (zeroExtIccLp ρ hM.le φ) *
      (1 - (2 * (Real.pi : ℂ) * Complex.I * (γ : ℂ)) •
        (embedL2ToRho ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
            (memLp_btbDensity_top_of_hasBTBProperty ρ hBTB) ∘L
          Lp.multiplicationOperator (psiGamma ρ hBTB (γ : ℂ)) ∘L
          hardyRieszProj ∘L
          mulDensityToL2 ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
            (memLp_btbDensity_top_of_hasBTBProperty ρ hBTB))) := by
  rw [cfcC_clampExt_add_smul_eq ρ hcomp hBTB hM hsupp φ hγ, friedrichsUMinus_eq,
    friedrichsUPlus_eq, psiGammaConjStar_of_real]

end Cntfnct

/-! ### Part 5: Functional Holomorphy and Operator Derivative (`crholom` / `frmdf`) -/

section Crholom

/-- Part (i) of `crholom` (`arXiv:2012.01070v1`): BTB implies Functional Holomorphy for
`(multIdOp ρ hcomp, rankOneUnitPerturb ρ)`. -/
theorem hasFHProperty_of_hasBTBProperty (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hcomp : IsCompact ρ.support) (hBTB : HasBTBProperty ρ) :
    HasFHProperty (multIdOp ρ hcomp) (rankOneUnitPerturb ρ) :=
  (hasHUEProperty_of_hasBTBProperty ρ hcomp hBTB).hasFHProperty (isSelfAdjoint_multIdOp ρ hcomp)

private lemma deriv_holoConj_eq_hilbert (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hcomp : IsCompact ρ.support) (hBTB : HasBTBProperty ρ)
    {M : ℝ} (hM : 0 ≤ M) (hsupp : ρ.support ⊆ Set.Icc (-M) M)
    (φ : C(Set.Icc (-M) M, ℂ)) :
    (2 * (Real.pi : ℂ) * Complex.I) •
        (embedL2ToRho ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
            (memLp_btbDensity_top_of_hasBTBProperty ρ hBTB) ∘L
          hardyRieszProj ∘L
          mulDensityToL2 ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
            (memLp_btbDensity_top_of_hasBTBProperty ρ hBTB)) *
        cfcC (clampExt hM φ) (multIdOp ρ hcomp) * 1 +
      (1 * cfcC (clampExt hM φ) (multIdOp ρ hcomp)) *
        (-(2 * (Real.pi : ℂ) * Complex.I) •
          (embedL2ToRho ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
              (memLp_btbDensity_top_of_hasBTBProperty ρ hBTB) ∘L
            hardyRieszProj ∘L
            mulDensityToL2 ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
              (memLp_btbDensity_top_of_hasBTBProperty ρ hBTB))) =
      ((Real.pi : ℂ) * Complex.I) •
        (embedL2ToRho ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
            (memLp_btbDensity_top_of_hasBTBProperty ρ hBTB) ∘L
          (zelenkoHilbertTransform ∘L Lp.multiplicationOperator (zeroExtIccLinf M φ) -
            Lp.multiplicationOperator (zeroExtIccLinf M φ) ∘L zelenkoHilbertTransform) ∘L
          mulDensityToL2 ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
            (memLp_btbDensity_top_of_hasBTBProperty ρ hBTB)) := by
  have hAC := absolutelyContinuous_of_hasBTBProperty ρ hBTB
  have hden := memLp_btbDensity_top_of_hasBTBProperty ρ hBTB
  set J := embedL2ToRho ρ hAC hden
  set Mρ := mulDensityToL2 ρ hAC hden
  set Mφ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    Lp.multiplicationOperator (zeroExtIccLinf M φ)
  set Mφ_rho : Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ :=
    Lp.multiplicationOperator (embedLinfToLinfRho ρ hAC (zeroExtIccLinf M φ))
  have hcfc : cfcC (clampExt hM φ) (multIdOp ρ hcomp) = Mφ_rho :=
    cfcC_clampExt_eq_multiplicationOperator_embedLinf ρ hcomp hAC hM hsupp φ
  have hcomm_left : Mρ ∘L Mφ_rho = Mφ ∘L Mρ := mulDensityToL2_mulOp_comm ρ hAC hden _
  have hcomm_right : Mφ_rho ∘L J = J ∘L Mφ := embedL2ToRho_mulOp_comm ρ hAC hden _
  have hP_comm : hardyRieszProj ∘L Mφ - Mφ ∘L hardyRieszProj =
      (2 : ℂ)⁻¹ • (zelenkoHilbertTransform ∘L Mφ - Mφ ∘L zelenkoHilbertTransform) := by
    rw [hardyRieszProj_eq_half_id_add_zelenkoHilbertTransform, smul_comp, comp_smul, add_comp,
      comp_add, show (1 : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) ∘L Mφ =
        Mφ from id_comp Mφ,
      show Mφ ∘L (1 : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) =
        Mφ from comp_id Mφ, ← smul_sub]
    congr 1
    abel
  rw [hcfc, mul_one, one_mul]
  change (2 * (Real.pi : ℂ) * Complex.I) • (J ∘L hardyRieszProj ∘L Mρ ∘L Mφ_rho) +
      Mφ_rho ∘L (-(2 * (Real.pi : ℂ) * Complex.I) • (J ∘L hardyRieszProj ∘L Mρ)) = _
  rw [comp_smul, neg_smul, ← sub_eq_add_neg, hcomm_left,
    ← comp_assoc Mφ_rho J (hardyRieszProj ∘L Mρ), hcomm_right,
    comp_assoc J Mφ (hardyRieszProj ∘L Mρ), ← comp_assoc hardyRieszProj Mφ Mρ,
    ← comp_assoc Mφ hardyRieszProj Mρ, ← smul_sub, ← comp_assoc J (hardyRieszProj ∘L Mφ) Mρ,
    ← comp_assoc J (Mφ ∘L hardyRieszProj) Mρ, ← sub_comp, ← comp_sub, hP_comm,
    comp_smul, smul_comp, smul_smul, comp_assoc]
  congr 1
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  field_simp [h2]

/-- Complex derivative at `γ = 0` of the holomorphic continuation
`γ ↦ U_γ⁻ φ(A) U_γ⁺` (`crholom` / `frmdf`). -/
theorem hasDerivAt_holoConj_clampExt_zero (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hcomp : IsCompact ρ.support) (hBTB : HasBTBProperty ρ)
    {M : ℝ} (hM : 0 ≤ M) (hsupp : ρ.support ⊆ Set.Icc (-M) M)
    (φ : C(Set.Icc (-M) M, ℂ)) :
    HasDerivAt
      (fun γ : ℂ ↦
        friedrichsUMinus ρ hcomp hBTB γ * cfcC (clampExt hM φ) (multIdOp ρ hcomp) *
          friedrichsUPlus ρ hcomp hBTB γ)
      (((Real.pi : ℂ) * Complex.I) •
        (embedL2ToRho ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
            (memLp_btbDensity_top_of_hasBTBProperty ρ hBTB) ∘L
          (zelenkoHilbertTransform ∘L Lp.multiplicationOperator (zeroExtIccLinf M φ) -
            Lp.multiplicationOperator (zeroExtIccLinf M φ) ∘L zelenkoHilbertTransform) ∘L
          mulDensityToL2 ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
            (memLp_btbDensity_top_of_hasBTBProperty ρ hBTB)))
      0 := by
  have hd_left : HasDerivAt
      (fun γ : ℂ ↦ friedrichsUMinus ρ hcomp hBTB γ * cfcC (clampExt hM φ) (multIdOp ρ hcomp))
      ((2 * (Real.pi : ℂ) * Complex.I) •
        (embedL2ToRho ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
            (memLp_btbDensity_top_of_hasBTBProperty ρ hBTB) ∘L
          hardyRieszProj ∘L
          mulDensityToL2 ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
            (memLp_btbDensity_top_of_hasBTBProperty ρ hBTB)) *
        cfcC (clampExt hM φ) (multIdOp ρ hcomp))
      0 :=
    (hasDerivAt_friedrichsUMinus_zero ρ hcomp hBTB).mul_const _
  have hd := hd_left.fun_mul (hasDerivAt_friedrichsUPlus_zero ρ hcomp hBTB)
  simpa only [friedrichsUPlus_zero, friedrichsUMinus_zero,
    deriv_holoConj_eq_hilbert ρ hcomp hBTB hM hsupp φ] using hd

/-- Operator derivative (`crholom` / `frmdf` in `arXiv:2012.01070v1`, `Icc` form):
`(∂/∂γ φ(A_γ))|_{γ=0} = π i J [H, M_{φ₀}] M_{ρ̃}`, where `H = P_+ - P_-`. -/
theorem hasDerivAt_cfcC_clampExt_zero_of_support_subset_Icc
    (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hcomp : IsCompact ρ.support) (hBTB : HasBTBProperty ρ)
    {M : ℝ} (hM : 0 ≤ M) (hsupp : ρ.support ⊆ Set.Icc (-M) M)
    (φ : C(Set.Icc (-M) M, ℂ)) :
    HasDerivAt
      (fun γ : ℝ ↦ cfcC (clampExt hM φ) (multIdOp ρ hcomp + (γ : ℂ) • rankOneUnitPerturb ρ))
      (((Real.pi : ℂ) * Complex.I) •
        (embedL2ToRho ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
            (memLp_btbDensity_top_of_hasBTBProperty ρ hBTB) ∘L
          (zelenkoHilbertTransform ∘L Lp.multiplicationOperator (zeroExtIccLinf M φ) -
            Lp.multiplicationOperator (zeroExtIccLinf M φ) ∘L zelenkoHilbertTransform) ∘L
          mulDensityToL2 ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
            (memLp_btbDensity_top_of_hasBTBProperty ρ hBTB)))
      0 := by
  have hd0 := hasDerivAt_holoConj_clampExt_zero ρ hcomp hBTB hM hsupp φ
  have hd_real : HasDerivAt
      (fun γ : ℝ ↦
        friedrichsUMinus ρ hcomp hBTB (γ : ℂ) * cfcC (clampExt hM φ) (multIdOp ρ hcomp) *
          friedrichsUPlus ρ hcomp hBTB (γ : ℂ))
      (((Real.pi : ℂ) * Complex.I) •
        (embedL2ToRho ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
            (memLp_btbDensity_top_of_hasBTBProperty ρ hBTB) ∘L
          (zelenkoHilbertTransform ∘L Lp.multiplicationOperator (zeroExtIccLinf M φ) -
            Lp.multiplicationOperator (zeroExtIccLinf M φ) ∘L zelenkoHilbertTransform) ∘L
          mulDensityToL2 ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
            (memLp_btbDensity_top_of_hasBTBProperty ρ hBTB)))
      0 := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul] using
      hd0.scomp_of_eq (0 : ℝ) (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ)))
        (by simp only [Complex.ofRealCLM_apply, Complex.ofReal_zero])
  refine hd_real.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (friedrichsUnitaryRadius_pos ρ hBTB)] with γ hγ
  have hγ_abs : |γ| < friedrichsUnitaryRadius ρ hBTB := by
    simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hγ
  rw [cfcC_clampExt_add_smul_eq_of_support_subset_Icc ρ hcomp hBTB hM hsupp φ hγ_abs,
    cfcC_clampExt_eq_multiplicationOperator_of_support_subset_Icc ρ hcomp hM hsupp φ]

/-- Operator derivative (`crholom` / `frmdf` in `arXiv:2012.01070v1`): for `M > 0` with
`ρ.support ⊆ (-M, M)` and `φ ∈ C[-M, M]`,
`(∂/∂γ φ(A_γ))|_{γ=0} = π i J [H, M_{φ₀}] M_{ρ̃}`, where `H = P_+ - P_-`. -/
theorem hasDerivAt_cfcC_clampExt_zero
    (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hcomp : IsCompact ρ.support) (hBTB : HasBTBProperty ρ)
    {M : ℝ} (hM : 0 < M) (hsupp : ρ.support ⊆ Set.Ioo (-M) M)
    (φ : C(Set.Icc (-M) M, ℂ)) :
    HasDerivAt
      (fun γ : ℝ ↦ cfcC (clampExt hM.le φ) (multIdOp ρ hcomp + (γ : ℂ) • rankOneUnitPerturb ρ))
      (((Real.pi : ℂ) * Complex.I) •
        (embedL2ToRho ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
            (memLp_btbDensity_top_of_hasBTBProperty ρ hBTB) ∘L
          (zelenkoHilbertTransform ∘L Lp.multiplicationOperator (zeroExtIccLinf M φ) -
            Lp.multiplicationOperator (zeroExtIccLinf M φ) ∘L zelenkoHilbertTransform) ∘L
          mulDensityToL2 ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
            (memLp_btbDensity_top_of_hasBTBProperty ρ hBTB)))
      0 :=
  hasDerivAt_cfcC_clampExt_zero_of_support_subset_Icc ρ hcomp hBTB hM.le
    (hsupp.trans Set.Ioo_subset_Icc_self) φ

/-- Operator derivative (`frmdf` via `MeasureTheory.hilbertTransform`):
`(∂/∂γ φ(A_γ))|_{γ=0} = -π J [MeasureTheory.hilbertTransform, M_{φ₀}] M_{ρ̃}`. -/
theorem hasDerivAt_cfcC_clampExt_zero_hilbertTransform
    (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hcomp : IsCompact ρ.support) (hBTB : HasBTBProperty ρ)
    {M : ℝ} (hM : 0 < M) (hsupp : ρ.support ⊆ Set.Ioo (-M) M)
    (φ : C(Set.Icc (-M) M, ℂ)) :
    HasDerivAt
      (fun γ : ℝ ↦ cfcC (clampExt hM.le φ) (multIdOp ρ hcomp + (γ : ℂ) • rankOneUnitPerturb ρ))
      ((-(Real.pi : ℂ)) •
        (embedL2ToRho ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
            (memLp_btbDensity_top_of_hasBTBProperty ρ hBTB) ∘L
          (MeasureTheory.hilbertTransform ∘L Lp.multiplicationOperator (zeroExtIccLinf M φ) -
            Lp.multiplicationOperator (zeroExtIccLinf M φ) ∘L MeasureTheory.hilbertTransform) ∘L
          mulDensityToL2 ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
            (memLp_btbDensity_top_of_hasBTBProperty ρ hBTB)))
      0 := by
  have hd := hasDerivAt_cfcC_clampExt_zero ρ hcomp hBTB hM hsupp φ
  have hcomm :
      ((Real.pi : ℂ) * Complex.I) •
          (embedL2ToRho ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
              (memLp_btbDensity_top_of_hasBTBProperty ρ hBTB) ∘L
            (zelenkoHilbertTransform ∘L Lp.multiplicationOperator (zeroExtIccLinf M φ) -
              Lp.multiplicationOperator (zeroExtIccLinf M φ) ∘L zelenkoHilbertTransform) ∘L
            mulDensityToL2 ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
              (memLp_btbDensity_top_of_hasBTBProperty ρ hBTB)) =
        (-(Real.pi : ℂ)) •
          (embedL2ToRho ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
              (memLp_btbDensity_top_of_hasBTBProperty ρ hBTB) ∘L
            (MeasureTheory.hilbertTransform ∘L Lp.multiplicationOperator (zeroExtIccLinf M φ) -
              Lp.multiplicationOperator (zeroExtIccLinf M φ) ∘L MeasureTheory.hilbertTransform) ∘L
            mulDensityToL2 ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
              (memLp_btbDensity_top_of_hasBTBProperty ρ hBTB)) := by
    rw [zelenkoHilbertTransform_eq_I_smul_hilbertTransform, smul_comp, comp_smul, ← smul_sub,
      smul_comp, comp_smul, smul_smul, mul_assoc, Complex.I_mul_I, mul_neg_one]
  rwa [hcomm] at hd

end Crholom

/-! ### Part 6: Four-Way Criterion (`tfin`) -/

section Tfin

/-- **Four-way equivalence criterion (`tfin` in `arXiv:2012.01070v1`)**: for
`A = multIdOp ρ hcomp` and `B = rankOneUnitPerturb ρ` on `L²(ℝ, ρ)`, the following four
properties are equivalent:
(i) Holomorphic Unitary Equivalence (`HasHUEProperty A B`),
(ii) Functional Holomorphy (`HasFHProperty A B`),
(iii) Complex Local Isospectrality (`HasCLIProperty A B`), and
(iv) Borel Transform Boundedness (`HasBTBProperty ρ`). -/
theorem tfin (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hcomp : IsCompact ρ.support) :
    List.TFAE
      [HasHUEProperty (multIdOp ρ hcomp) (rankOneUnitPerturb ρ),
       HasFHProperty (multIdOp ρ hcomp) (rankOneUnitPerturb ρ),
       HasCLIProperty (multIdOp ρ hcomp) (rankOneUnitPerturb ρ),
       HasBTBProperty ρ] := by
  have h12 : HasHUEProperty (multIdOp ρ hcomp) (rankOneUnitPerturb ρ) →
      HasFHProperty (multIdOp ρ hcomp) (rankOneUnitPerturb ρ) := fun h ↦
    h.hasFHProperty (isSelfAdjoint_multIdOp ρ hcomp)
  have h23 : HasFHProperty (multIdOp ρ hcomp) (rankOneUnitPerturb ρ) →
      HasCLIProperty (multIdOp ρ hcomp) (rankOneUnitPerturb ρ) := fun h ↦
    h.hasCLIProperty_of_isCompactOperator (isSelfAdjoint_multIdOp ρ hcomp)
      (isSelfAdjoint_rankOneUnitPerturb ρ) (isCompactOperator_rankOneUnitPerturb ρ)
  have h34 : HasCLIProperty (multIdOp ρ hcomp) (rankOneUnitPerturb ρ) →
      HasBTBProperty ρ :=
    hasBTBProperty_of_hasCLIProperty ρ hcomp
  have h41 : HasBTBProperty ρ →
      HasHUEProperty (multIdOp ρ hcomp) (rankOneUnitPerturb ρ) :=
    hasHUEProperty_of_hasBTBProperty ρ hcomp
  refine List.tfae_of_forall (b := HasBTBProperty ρ) ?_
  intro P hP
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl
  · exact ⟨fun h ↦ h34 (h23 (h12 h)), h41⟩
  · exact ⟨fun h ↦ h34 (h23 h), fun h ↦ h12 (h41 h)⟩
  · exact ⟨h34, fun h ↦ h23 (h12 (h41 h))⟩
  · exact Iff.rfl

theorem hasHUEProperty_iff_hasBTBProperty (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hcomp : IsCompact ρ.support) :
    HasHUEProperty (multIdOp ρ hcomp) (rankOneUnitPerturb ρ) ↔ HasBTBProperty ρ :=
  (tfin ρ hcomp).out 1 4

theorem hasFHProperty_iff_hasBTBProperty (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hcomp : IsCompact ρ.support) :
    HasFHProperty (multIdOp ρ hcomp) (rankOneUnitPerturb ρ) ↔ HasBTBProperty ρ :=
  (tfin ρ hcomp).out 2 4

theorem hasCLIProperty_iff_hasBTBProperty (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hcomp : IsCompact ρ.support) :
    HasCLIProperty (multIdOp ρ hcomp) (rankOneUnitPerturb ρ) ↔ HasBTBProperty ρ :=
  (tfin ρ hcomp).out 3 4

theorem hasHUEProperty_iff_hasFHProperty (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hcomp : IsCompact ρ.support) :
    HasHUEProperty (multIdOp ρ hcomp) (rankOneUnitPerturb ρ) ↔
      HasFHProperty (multIdOp ρ hcomp) (rankOneUnitPerturb ρ) :=
  (tfin ρ hcomp).out 1 2

theorem hasFHProperty_iff_hasCLIProperty (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hcomp : IsCompact ρ.support) :
    HasFHProperty (multIdOp ρ hcomp) (rankOneUnitPerturb ρ) ↔
      HasCLIProperty (multIdOp ρ hcomp) (rankOneUnitPerturb ρ) :=
  (tfin ρ hcomp).out 2 3

theorem hasHUEProperty_iff_hasCLIProperty (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hcomp : IsCompact ρ.support) :
    HasHUEProperty (multIdOp ρ hcomp) (rankOneUnitPerturb ρ) ↔
      HasCLIProperty (multIdOp ρ hcomp) (rankOneUnitPerturb ρ) :=
  (tfin ρ hcomp).out 1 3

end Tfin

end Papers.arxiv_2012_01070
