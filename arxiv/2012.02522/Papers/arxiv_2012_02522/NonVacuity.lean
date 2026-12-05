module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ching-pei Lee, "Accelerating Inexact
   Successive Quadratic Approximation for Regularized Optimization Through Manifold
   Identification", arXiv:2012.02522 (v5), https://arxiv.org/abs/2012.02522v5, DOI:
   https://doi.org/10.1007/s10107-022-01916-2. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2012_02522.Defs
public import Papers.arxiv_2012_02522.Examples
public import Papers.arxiv_2012_02522.GlobalConvergence
public import Papers.arxiv_2012_02522.ManifoldIdentification
public import Papers.arxiv_2012_02522.SuperlinearConvergence
public import Papers.arxiv_2012_02522.TwoStageConvergence

import PaperLib.Optimization.FirstOrder.SemismoothCalculus
import PaperLib.Optimization.VariationalAnalysis.ClarkeJacobian
import Papers.arxiv_2012_02522.SubproblemBounds

/-!
# Joint Non-Vacuity Witnesses for Theorems 1–6, Lemmas 4–5, Stage 2, and Remark 1

Joint non-vacuity witnesses inhabiting every standing and local hypothesis of Theorems 1–6,
Lemmas 4–5, the Stage-2 alternating PG/TSSN framework, and Remark 1 of `arXiv:2012.02522v5` on
genuine Euclidean carriers, proved under standard Lean axioms.

## Main declarations

- `nonvacuity_thm_identify1`: joint non-vacuity of `thm_identify1` on `(ex1Smooth, ex1Reg)`.
- `nonvacuity_thm_identify2`: joint non-vacuity of `thm_identify2` on `(ex1Smooth, ex1Reg)`.
- `nonvacuity_thm_iterate_and_rate`: joint non-vacuity of `thm_iterate`, `thm_rate_part2`, and
  `thm_rate_part3` on `(ex1Smooth, ex1Reg)`.
- `nonvacuity_thm_rate_part1`: joint non-vacuity of `thm_rate_part1` (`θ = 1`).
- `nonvacuity_thm_rate2`: joint non-vacuity of `thm_rate2_part1`, `thm_rate2_part2`, and
  `thm_rate2_part3` on `(ex1Smooth, ex1Reg)`.
- `nonvacuity_lemma4_and_stage2`: joint non-vacuity of `manifoldGrad_eq_zero_of_stationary`,
  `convexOn_of_isGeneralizedHessianPSD`, `norm_grad_ge_of_sharpness`, Lemma 4
  (`tssn_step_error_bound`, `tssn_step_norm_bound`), `IsLocalParam`, `IsStage2Iterates`,
  `norm_pgStep_sub_le`, `eventually_pgStep_mem_manifold`, and Remark 1
  (`pcg_newton_exact_in_dim_steps`).
- `nonvacuity_lemma5_and_thm_super`: joint non-vacuity of Lemma 5 (`lemma_yt_part1`,
  `lemma_yt_part2`) and Theorem 6 (`thm_super_part1`, `thm_super_part2`) on `(ex1Smooth, ex1Reg)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2012_02522

open Filter Set Topology
open scoped InnerProductSpace Manifold NNReal

/-- Joint non-vacuity of Theorem 1 (`thm_identify1`) on the 2D carrier `(ex1Smooth, ex1Reg)`
at `ex1Sol = (2, 0)` relative to the 1D active manifold `ex1Manifold`. -/
theorem nonvacuity_thm_identify1 :
    ∃ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ (x p r : EuclideanSpace ℝ (Fin 2))
        (H : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
        MonotoneOperator.IsMetricOperator H 1 2 →
        ‖x - ex1Sol‖ ≤ δ → r ∈ quadApproxSubdiff ex1Grad ex1Reg H x p → ‖r‖ ≤ ε →
        x + p ∈ ex1Manifold :=
  thm_identify1 isGammaZero_ex1Reg isEmbeddedPartlySmoothAt_ex1Reg
    satisfiesNondegeneracy_ex1
    (isLocallyLSmoothAt_of_hasLipschitzGrad hasLipschitzGrad_ex1Smooth (by norm_num) ex1Sol)
    (by norm_num) (by norm_num)

/-- Joint non-vacuity of Theorem 2 (`thm_identify2`) on the 2D carrier `(ex1Smooth, ex1Reg)`
at `ex1Sol = (2, 0)` relative to `ex1Manifold`. -/
theorem nonvacuity_thm_identify2 :
    ∃ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ (x p y s : EuclideanSpace ℝ (Fin 2))
        (H Λ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (lMinΛ : ℝ)
        (hΛ : MonotoneOperator.IsMetricOperator Λ lMinΛ 2),
        MonotoneOperator.IsMetricOperator H 1 2 →
        ‖x - ex1Sol‖ ≤ ε →
        |quadApproxMinVal ex1Grad ex1Reg H x| ≤ δ →
        SatisfiesMultiplicativeInexact ex1Grad ex1Reg H x p (1 / 2) →
        x + p = weightedProx ex1Reg Λ 1 (y - metricOpInv hΛ (ex1Grad x + H (y - x) + s)) →
        ‖s‖ ≤ ‖y - (x + quadApproxMinimizer ex1Grad ex1Reg H x)‖ →
        ‖(y - x) - quadApproxMinimizer ex1Grad ex1Reg H x‖ ≤
          1 * (-quadApproxMinVal ex1Grad ex1Reg H x) ^ (1 / 2 : ℝ) →
        x + p ∈ ex1Manifold :=
  thm_identify2 (R := id) isGammaZero_ex1Reg isEmbeddedPartlySmoothAt_ex1Reg
    satisfiesNondegeneracy_ex1
    (isLocallyLSmoothAt_of_hasLipschitzGrad hasLipschitzGrad_ex1Smooth (by norm_num) ex1Sol)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) continuousWithinAt_id rfl

/-- `ex1Reg` never takes the value `⊤`. -/
private lemma ex1Reg_ne_top (x : EuclideanSpace ℝ (Fin 2)) : ex1Reg x ≠ ⊤ := by
  rw [ex1Reg_apply]
  exact EReal.coe_ne_top _

/-- Along `x t = (2 + (1/2)^t, 0)` and `p t = (-(1/2)^(t+1), 0)` with `H₀ = 2 I`,
`x (t+1) = x t + p t` and `(x t, p t)` satisfies multiplicative inexactness (`η = 1/2`),
unit-step Armijo (`γ = 1/2`), and unit-step backtracking (`β = 1/2`). -/
private lemma ex1_half_step_props (t : ℕ) :
    let H₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (2 : ℝ) • ContinuousLinearMap.id ℝ _
    let xt : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2 + (1 / 2 : ℝ) ^ t, 0]
    let pt : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(1 / 2 : ℝ) ^ (t + 1), 0]
    WithLp.toLp 2 ![2 + (1 / 2 : ℝ) ^ (t + 1), 0] = xt + (1 : ℝ) • pt ∧
    SatisfiesMultiplicativeInexact ex1Grad ex1Reg H₀ xt pt (1 / 2) ∧
    SatisfiesArmijo ex1Smooth ex1Reg ex1Grad H₀ (1 / 2) xt pt 1 ∧
    IsBacktrackingStep ex1Smooth ex1Reg ex1Grad H₀ (1 / 2) (1 / 2) xt pt 1 := by
  intro H₀ xt pt
  have hH₀ : MonotoneOperator.IsMetricOperator H₀ 2 2 :=
    isMetricOperator_smul_id (by norm_num : (0 : ℝ) < 2)
  have hstep : WithLp.toLp 2 ![2 + (1 / 2 : ℝ) ^ (t + 1), 0] = xt + (1 : ℝ) • pt := by
    ext i; fin_cases i
    · simp [xt, pt]; ring
    · simp [xt, pt]
  have hadd : xt + pt = WithLp.toLp 2 ![2 + (1 / 2 : ℝ) ^ (t + 1), 0] := by
    simpa [one_smul] using hstep.symm
  have ha0 : (0 : ℝ) < (1 / 2 : ℝ) ^ t := by positivity
  have ha1 : (0 : ℝ) < (1 / 2 : ℝ) ^ (t + 1) := by positivity
  have hQ_val : quadApproxReal ex1Grad ex1Reg H₀ xt pt =
      -(3 / 4 : ℝ) * ((1 / 2 : ℝ) ^ t) ^ 2 := by
    rw [ex1_quadApproxReal_twoId, hadd, TauCeti.compositeObj_def, TauCeti.compositeObj_def]
    simp only [ex1Smooth_apply, ex1Reg_apply, EReal.toReal_coe, xt, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, abs_zero, add_zero]
    rw [abs_of_pos (by linarith), abs_of_pos (by linarith), pow_succ']
    ring
  have hQ_star : quadApproxMinVal ex1Grad ex1Reg H₀ xt = -((1 / 2 : ℝ) ^ t) ^ 2 := by
    rw [quadApproxMinVal_def, ex1_quadApproxMinimizer_twoId, ex1_quadApproxReal_twoId,
      add_sub_cancel, TauCeti.compositeObj_def, TauCeti.compositeObj_def]
    simp only [ex1Smooth_apply, ex1Reg_apply, EReal.toReal_coe, xt, ex1Sol_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, abs_zero, add_zero]
    rw [abs_of_pos (by norm_num), abs_of_pos (by linarith)]
    ring
  have hinex : SatisfiesMultiplicativeInexact ex1Grad ex1Reg H₀ xt pt (1 / 2) := by
    rw [satisfiesMultiplicativeInexact_iff]
    refine ⟨ex1Reg_ne_top xt, ex1Reg_ne_top (xt + pt), ?_⟩
    rw [hQ_val, hQ_star]
    nlinarith [sq_nonneg ((1 / 2 : ℝ) ^ t)]
  have hQ_np : quadApproxReal ex1Grad ex1Reg H₀ xt pt ≤ 0 := by
    rw [hQ_val]; nlinarith [sq_nonneg ((1 / 2 : ℝ) ^ t)]
  have harm : SatisfiesArmijo ex1Smooth ex1Reg ex1Grad H₀ (1 / 2) xt pt 1 :=
    satisfiesArmijo_one_of_le hasLipschitzGrad_ex1Smooth isGammaZero_ex1Reg hH₀ (by norm_num)
      le_rfl (ex1Reg_ne_top xt) (ex1Reg_ne_top (xt + pt)) hQ_np
  have hbt : IsBacktrackingStep ex1Smooth ex1Reg ex1Grad H₀ (1 / 2) (1 / 2) xt pt 1 := by
    rw [isBacktrackingStep_iff]
    exact ⟨0, by simp, harm, fun m hm ↦ (Nat.not_lt_zero m hm).elim⟩
  exact ⟨hstep, hinex, harm, hbt⟩

private lemma ex1_half_ne_sol (t : ℕ) :
    WithLp.toLp 2 ![2 + (1 / 2 : ℝ) ^ t, 0] ≠ ex1Sol := fun h ↦ by
  have h0 := congr_fun (congr_arg WithLp.ofLp h) 0
  simp only [ex1Sol_def, Matrix.cons_val_zero] at h0
  linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ t by positivity]

private lemma ex1_half_x0_mem_levelSet :
    WithLp.toLp 2 ![2 + (1 / 2 : ℝ) ^ 0, 0] ∈ levelSet ex1Smooth ex1Reg 4 := by
  rw [mem_levelSet_iff, objGap_apply,
    compositeMinVal_eq_of_mem_solutionSet isGammaZero_ex1Reg (by rw [solutionSet_ex1]; rfl)]
  refine ⟨ex1Reg_ne_top _, ?_⟩
  simp only [pow_zero, TauCeti.compositeObj_def, ex1Smooth_apply, ex1Reg_apply, EReal.toReal_coe,
    ex1Sol_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num

private lemma ex1_sharpness_quarter : SatisfiesSharpness ex1Smooth ex1Reg (1 / 4) 4 (1 / 4) := by
  have hΩ : (solutionSet ex1Smooth ex1Reg).Nonempty := ⟨ex1Sol, by rw [solutionSet_ex1]; rfl⟩
  have hsharp_half : SatisfiesSharpness ex1Smooth ex1Reg 1 4 (1 / 2) :=
    satisfiesSharpness_ex1 (by norm_num)
  rw [satisfiesSharpness_iff]
  refine ⟨by norm_num, by norm_num, fun z hz ↦ ?_⟩
  have hhalf : Metric.infDist z (solutionSet ex1Smooth ex1Reg) ≤
      (objGap ex1Smooth ex1Reg z) ^ (1 / 2 : ℝ) := by
    simpa using (satisfiesSharpness_iff.mp hsharp_half).2.2 z hz
  have hgap_le : objGap ex1Smooth ex1Reg z ≤ 4 := (mem_levelSet_iff.mp hz).2
  have hgap_nn : 0 ≤ objGap ex1Smooth ex1Reg z :=
    objGap_nonneg isGammaZero_ex1Reg hΩ (ex1Reg_ne_top z)
  have hpow : (objGap ex1Smooth ex1Reg z) ^ (1 / 2 : ℝ) ≤
      (4 : ℝ) ^ (1 / 4 : ℝ) * (objGap ex1Smooth ex1Reg z) ^ (1 / 4 : ℝ) := by
    rw [show (1 / 2 : ℝ) = (1 / 4 : ℝ) + (1 / 4 : ℝ) by norm_num,
      Real.rpow_add' hgap_nn (by norm_num)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hgap_nn hgap_le (by norm_num)) (Real.rpow_nonneg hgap_nn _)
  have h4 : (4 : ℝ) ^ (1 / 4 : ℝ) ≤ 4 := by
    calc (4 : ℝ) ^ (1 / 4 : ℝ) ≤ (4 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 4 := Real.rpow_one 4
  calc (1 / 4 : ℝ) * Metric.infDist z (solutionSet ex1Smooth ex1Reg)
      ≤ (1 / 4 : ℝ) * ((4 : ℝ) ^ (1 / 4 : ℝ) * (objGap ex1Smooth ex1Reg z) ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (hhalf.trans hpow) (by norm_num)
    _ = ((1 / 4 : ℝ) * (4 : ℝ) ^ (1 / 4 : ℝ)) * (objGap ex1Smooth ex1Reg z) ^ (1 / 4 : ℝ) := by
        ring
    _ ≤ 1 * (objGap ex1Smooth ex1Reg z) ^ (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hgap_nn _)
    _ = (objGap ex1Smooth ex1Reg z) ^ (1 / 4 : ℝ) := one_mul _

/-- Joint non-vacuity of Theorems 3 and 4 (`thm_iterate`, `thm_rate_part2`, `thm_rate_part3`)
on `(ex1Smooth, ex1Reg)` along the non-collapsing trajectory `x t = (2 + (1/2)^t, 0)`. -/
theorem nonvacuity_thm_iterate_and_rate :
    let H₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (2 : ℝ) • ContinuousLinearMap.id ℝ _
    let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![2 + (1 / 2 : ℝ) ^ t, 0]
    let p : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![-(1 / 2 : ℝ) ^ (t + 1), 0]
    MonotoneOperator.IsMetricOperator H₀ 2 2 ∧
    (∀ t, SatisfiesMultiplicativeInexact ex1Grad ex1Reg H₀ (x t) (p t) (1 / 2)) ∧
    (∀ t, IsBacktrackingStep ex1Smooth ex1Reg ex1Grad H₀ (1 / 2) (1 / 2) (x t) (p t) 1) ∧
    (∀ t, x (t + 1) = x t + (1 : ℝ) • p t) ∧
    SatisfiesSharpness ex1Smooth ex1Reg 1 4 (1 / 2) ∧
    SatisfiesSharpness ex1Smooth ex1Reg (1 / 4) 4 (1 / 4) ∧
    x 0 ∈ levelSet ex1Smooth ex1Reg 4 ∧
    (∀ t, x t ≠ ex1Sol) ∧
    (∃ xStar ∈ solutionSet ex1Smooth ex1Reg, Tendsto x atTop (𝓝 xStar)) ∧
    ((∀ t, objGap ex1Smooth ex1Reg (x (t + 1)) ≤ objGap ex1Smooth ex1Reg (x t) *
      (1 - (1 - (1 / 2 : ℝ)) * 1 * (1 / 2) *
        (if (1 : ℝ) ^ 2 ≤ ‖H₀‖ then (1 : ℝ) ^ 2 / (2 * ‖H₀‖)
          else 1 - ‖H₀‖ / (2 * (1 : ℝ) ^ 2)))) ∧
     (∀ t, 0 < objGap ex1Smooth ex1Reg (x t) →
       objGap ex1Smooth ex1Reg (x (t + 1)) / objGap ex1Smooth ex1Reg (x t) ≤
         1 - (1 - (1 / 2 : ℝ)) * 1 * (1 / 2) *
           (if (1 : ℝ) ^ 2 ≤ ‖H₀‖ then (1 : ℝ) ^ 2 / (2 * ‖H₀‖)
             else 1 - ‖H₀‖ / (2 * (1 : ℝ) ^ 2)))) ∧
    ((∀ t, ((1 / 4 : ℝ) ^ 2 / 2) ^ (1 / (2 * (1 / 4 : ℝ) - 1)) < objGap ex1Smooth ex1Reg (x t) →
      objGap ex1Smooth ex1Reg (x (t + 1)) ≤
        objGap ex1Smooth ex1Reg (x t) * (1 - (1 - (1 / 2 : ℝ)) * 1 * (1 / 2) / 2)) ∧
     ∃ t₀ : ℕ,
      objGap ex1Smooth ex1Reg (x t₀) ≤ ((1 / 4 : ℝ) ^ 2 / 2) ^ (1 / (2 * (1 / 4 : ℝ) - 1)) ∧
      (∀ j < t₀, ((1 / 4 : ℝ) ^ 2 / 2) ^ (1 / (2 * (1 / 4 : ℝ) - 1)) <
        objGap ex1Smooth ex1Reg (x j)) ∧
      (∀ t ≥ t₀, objGap ex1Smooth ex1Reg (x t) ≤ objGap ex1Smooth ex1Reg (x t₀) *
        (1 + (1 - 2 * (1 / 4 : ℝ)) * ((1 - (1 / 2 : ℝ)) * (1 / 2) * (1 / 4) ^ 2 / (2 * 2)) *
          (objGap ex1Smooth ex1Reg (x t₀)) ^ (1 - 2 * (1 / 4 : ℝ)) *
          ∑ _ ∈ Finset.Ico t₀ t, (1 : ℝ)) ^ (-(1 / (1 - 2 * (1 / 4 : ℝ))))) ∧
      ∀ t > t₀,
        objGap ex1Smooth ex1Reg (x t) ≤
          ((1 - 2 * (1 / 4 : ℝ)) * ((1 - (1 / 2 : ℝ)) * (1 / 2) * (1 / 4) ^ 2 / (2 * 2)) *
            ∑ _ ∈ Finset.Ico t₀ t, (1 : ℝ)) ^ (-(1 / (1 - 2 * (1 / 4 : ℝ)))) ∧
        ((1 - 2 * (1 / 4 : ℝ)) * ((1 - (1 / 2 : ℝ)) * (1 / 2) * (1 / 4) ^ 2 / (2 * 2)) *
            ∑ _ ∈ Finset.Ico t₀ t, (1 : ℝ)) ^ (-(1 / (1 - 2 * (1 / 4 : ℝ)))) ≤
          ((1 - 2 * (1 / 4 : ℝ)) * ((1 - (1 / 2 : ℝ)) * (1 / 2) * (1 / 4) ^ 2 / (2 * 2)) *
            ((t - t₀ : ℕ) : ℝ) * min 1 ((1 / 2 : ℝ) * 2 / 2)) ^
            (-(1 / (1 - 2 * (1 / 4 : ℝ))))) := by
  let H₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (2 : ℝ) • ContinuousLinearMap.id ℝ _
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![2 + (1 / 2 : ℝ) ^ t, 0]
  let p : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![-(1 / 2 : ℝ) ^ (t + 1), 0]
  have hΩ : (solutionSet ex1Smooth ex1Reg).Nonempty := ⟨ex1Sol, by rw [solutionSet_ex1]; rfl⟩
  have hH₀ : MonotoneOperator.IsMetricOperator H₀ 2 2 :=
    isMetricOperator_smul_id (by norm_num : (0 : ℝ) < 2)
  have hinex : ∀ t, SatisfiesMultiplicativeInexact ex1Grad ex1Reg H₀ (x t) (p t) (1 / 2) :=
    fun t ↦ (ex1_half_step_props t).2.1
  have hbt : ∀ t, IsBacktrackingStep ex1Smooth ex1Reg ex1Grad H₀ (1 / 2) (1 / 2) (x t) (p t) 1 :=
    fun t ↦ (ex1_half_step_props t).2.2.2
  have hstep : ∀ t, x (t + 1) = x t + (1 : ℝ) • p t := fun t ↦ (ex1_half_step_props t).1
  have hsharp_half : SatisfiesSharpness ex1Smooth ex1Reg 1 4 (1 / 2) :=
    satisfiesSharpness_ex1 (by norm_num)
  have hsharp_quarter : SatisfiesSharpness ex1Smooth ex1Reg (1 / 4) 4 (1 / 4) :=
    ex1_sharpness_quarter
  have hx0_lev : x 0 ∈ levelSet ex1Smooth ex1Reg 4 := ex1_half_x0_mem_levelSet
  have h1 := thm_iterate hΩ convexOn_ex1Smooth hasLipschitzGrad_ex1Smooth (by norm_num)
    isGammaZero_ex1Reg (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun _ ↦ hH₀) hinex hbt hstep hsharp_half
    (by norm_num) (by norm_num)
  have h2 := thm_rate_part2 hΩ convexOn_ex1Smooth hasLipschitzGrad_ex1Smooth isGammaZero_ex1Reg
    (by norm_num) (by norm_num) (by norm_num) (fun _ ↦ hH₀) hinex hbt hstep hsharp_half hx0_lev
  have h3 := thm_rate_part3 hΩ convexOn_ex1Smooth hasLipschitzGrad_ex1Smooth (by norm_num)
    isGammaZero_ex1Reg (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun _ ↦ hH₀) hinex hbt hstep hsharp_quarter
    hx0_lev ⟨by norm_num, by norm_num⟩
  exact ⟨hH₀, hinex, hbt, hstep, hsharp_half, hsharp_quarter, hx0_lev, ex1_half_ne_sol, h1, h2, h3⟩

/-- Joint non-vacuity of Theorem 4, Part 1 (`thm_rate_part1`, sharp regime `θ = 1 ∈ (1/2, 1]`)
on `f(z) = (1/2) ‖z‖²`, `ψ = ex1Reg` along the non-collapsing trajectory `x t = (4 (1/2)^t, 0)`
with `objGap f ex1Reg (x 0) = 12 > 1/2` (giving `t₀ > 0`). -/
theorem nonvacuity_thm_rate_part1 :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (1 / 2 : ℝ) * (z 0 ^ 2 + z 1 ^ 2)
    let grad : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z ↦ z
    let H₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (2 : ℝ) • ContinuousLinearMap.id ℝ _
    let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![4 * (1 / 2 : ℝ) ^ t, 0]
    let p : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ -(1 / 2 : ℝ) • x t
    ConvexOn ℝ Set.univ f ∧
    TauCeti.HasLipschitzGrad 1 f grad ∧
    MonotoneOperator.IsMetricOperator H₀ 2 2 ∧
    (∀ t, SatisfiesMultiplicativeInexact grad ex1Reg H₀ (x t) (p t) (1 / 2)) ∧
    (∀ t, IsBacktrackingStep f ex1Reg grad H₀ (1 / 2) (1 / 2) (x t) (p t) 1) ∧
    (∀ t, x (t + 1) = x t + (1 : ℝ) • p t) ∧
    SatisfiesSharpness f ex1Reg 1 12 1 ∧
    x 0 ∈ levelSet f ex1Reg 12 ∧
    (∀ t, x t ≠ 0) ∧
    1 / 2 < objGap f ex1Reg (x 0) ∧
    (∀ t, ((1 : ℝ) ^ 2 / 2) ^ (1 / (2 * (1 : ℝ) - 1)) < objGap f ex1Reg (x t) →
      objGap f ex1Reg (x (t + 1)) ≤ objGap f ex1Reg (x t) *
        (1 - (1 - (1 / 2 : ℝ)) * 1 * (1 / 2) * (1 : ℝ) ^ 2 * (12 : ℝ) ^ (1 - 2 * (1 : ℝ)) /
          (2 * 2))) ∧
    ∃ t₀ : ℕ,
      0 < t₀ ∧
      objGap f ex1Reg (x t₀) ≤ ((1 : ℝ) ^ 2 / 2) ^ (1 / (2 * (1 : ℝ) - 1)) ∧
      (∀ j < t₀, ((1 : ℝ) ^ 2 / 2) ^ (1 / (2 * (1 : ℝ) - 1)) < objGap f ex1Reg (x j)) ∧
      ∀ t ≥ t₀,
        objGap f ex1Reg (x (t + 1)) ≤
          objGap f ex1Reg (x t) * (1 - (1 - (1 / 2 : ℝ)) * 1 * (1 / 2) / 2) := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (1 / 2 : ℝ) * (z 0 ^ 2 + z 1 ^ 2)
  let grad : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z ↦ z
  let H₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (2 : ℝ) • ContinuousLinearMap.id ℝ _
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![4 * (1 / 2 : ℝ) ^ t, 0]
  let p : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ -(1 / 2 : ℝ) • x t
  have hf_conv : ConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    simp only [f]
    have hsq0 : (a * u 0 + b * v 0) ^ 2 ≤ a * u 0 ^ 2 + b * v 0 ^ 2 := by
      have h1 : a * u 0 ^ 2 + b * v 0 ^ 2 - (a * u 0 + b * v 0) ^ 2 =
          a * b * (u 0 - v 0) ^ 2 := by
        calc a * u 0 ^ 2 + b * v 0 ^ 2 - (a * u 0 + b * v 0) ^ 2
            = (a + b) * (a * u 0 ^ 2 + b * v 0 ^ 2) - (a * u 0 + b * v 0) ^ 2 := by
                rw [hab, one_mul]
          _ = a * b * (u 0 - v 0) ^ 2 := by ring
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u 0 - v 0))]
    have hsq1 : (a * u 1 + b * v 1) ^ 2 ≤ a * u 1 ^ 2 + b * v 1 ^ 2 := by
      have h1 : a * u 1 ^ 2 + b * v 1 ^ 2 - (a * u 1 + b * v 1) ^ 2 =
          a * b * (u 1 - v 1) ^ 2 := by
        calc a * u 1 ^ 2 + b * v 1 ^ 2 - (a * u 1 + b * v 1) ^ 2
            = (a + b) * (a * u 1 ^ 2 + b * v 1 ^ 2) - (a * u 1 + b * v 1) ^ 2 := by
                rw [hab, one_mul]
          _ = a * b * (u 1 - v 1) ^ 2 := by ring
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u 1 - v 1))]
    change (1 / 2 : ℝ) * ((a * u 0 + b * v 0) ^ 2 + (a * u 1 + b * v 1) ^ 2) ≤
      a * ((1 / 2 : ℝ) * (u 0 ^ 2 + u 1 ^ 2)) + b * ((1 / 2 : ℝ) * (v 0 ^ 2 + v 1 ^ 2))
    linarith
  have hf_smooth : TauCeti.HasLipschitzGrad 1 f grad := by
    rw [TauCeti.hasLipschitzGrad_iff]
    refine ⟨zero_le_one, fun z ↦ ?_, fun u v ↦ by simp [grad]⟩
    let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
    let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
    have h0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * w 0 ^ 2)
        ((z 0) • p0) z := by
      refine ((p0.hasFDerivAt (x := z).pow 2).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
      ext v
      simp only [p0, smul_apply, PiLp.proj_apply, smul_eq_mul]
      ring
    have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * w 1 ^ 2)
        ((z 1) • p1) z := by
      refine ((p1.hasFDerivAt (x := z).pow 2).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
      ext v
      simp only [p1, smul_apply, PiLp.proj_apply, smul_eq_mul]
      ring
    have hlin : (z 0) • p0 + (z 1) • p1 = innerSL ℝ (grad z) := by
      ext v
      simp only [p0, p1, grad, add_apply, smul_apply, PiLp.proj_apply, innerSL_apply_apply,
        PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, smul_eq_mul]
      ring
    have hf_eq : f = fun w : EuclideanSpace ℝ (Fin 2) ↦
        (1 / 2 : ℝ) * w 0 ^ 2 + (1 / 2 : ℝ) * w 1 ^ 2 := by
      ext w; simp only [f]; ring
    rw [hf_eq, ← hlin]
    exact h0.add h1
  have hsol : solutionSet f ex1Reg = {0} := by
    ext z
    rw [mem_solutionSet_iff, mem_singleton_iff]
    constructor
    · intro hz
      have h0 : TauCeti.erealCompositeObj f ex1Reg z ≤
          TauCeti.erealCompositeObj f ex1Reg (0 : EuclideanSpace ℝ (Fin 2)) :=
        hz (mem_univ _)
      simp only [TauCeti.erealCompositeObj_def, f, ex1Reg_apply, ← EReal.coe_add,
        EReal.coe_le_coe_iff, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero, mul_zero, abs_zero] at h0
      ext i; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · exact abs_eq_zero.mp (le_antisymm
          (by linarith [sq_nonneg (z 0), sq_nonneg (z 1), abs_nonneg (z 1)]) (abs_nonneg _))
      · exact abs_eq_zero.mp (le_antisymm
          (by linarith [sq_nonneg (z 0), sq_nonneg (z 1), abs_nonneg (z 0)]) (abs_nonneg _))
    · rintro rfl y _
      change TauCeti.erealCompositeObj f ex1Reg (0 : EuclideanSpace ℝ (Fin 2)) ≤
        TauCeti.erealCompositeObj f ex1Reg y
      simp only [TauCeti.erealCompositeObj_def, f, ex1Reg_apply, ← EReal.coe_add,
        EReal.coe_le_coe_iff, PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, add_zero, mul_zero, abs_zero]
      linarith [sq_nonneg (y 0), sq_nonneg (y 1), abs_nonneg (y 0), abs_nonneg (y 1)]
  have hΩ : (solutionSet f ex1Reg).Nonempty := ⟨0, by rw [hsol]; rfl⟩
  have hH₀ : MonotoneOperator.IsMetricOperator H₀ 2 2 :=
    isMetricOperator_smul_id (by norm_num : (0 : ℝ) < 2)
  have hQ_val : ∀ t, quadApproxReal grad ex1Reg H₀ (x t) (p t) =
      -((4 * (1 / 2 : ℝ) ^ t) ^ 2 / 4 + (4 * (1 / 2 : ℝ) ^ t) / 2) := fun t ↦ by
    set a : ℝ := 4 * (1 / 2 : ℝ) ^ t
    have ha : 0 < a := by positivity
    rw [quadApproxReal_def]
    have h1 : ⟪grad (x t), p t⟫_ℝ = -(a ^ 2 / 2) := by
      simp only [grad, p, x, PiLp.inner_apply, Fin.sum_univ_two, PiLp.smul_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul,
        RCLike.inner_apply, conj_trivial]
      dsimp only [a]; ring
    have h2 : (1 / 2 : ℝ) * ⟪p t, H₀ (p t)⟫_ℝ = a ^ 2 / 4 := by
      simp only [H₀, p, x, smul_apply, ContinuousLinearMap.id_apply, PiLp.inner_apply,
        Fin.sum_univ_two, PiLp.smul_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, RCLike.inner_apply,
        conj_trivial]
      dsimp only [a]; ring
    have h3 : (ex1Reg (x t + p t)).toReal = a / 2 := by
      simp only [ex1Reg_apply, EReal.toReal_coe, p, x, PiLp.add_apply,
        PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        smul_eq_mul]
      have ha2 : 4 * (1 / 2 : ℝ) ^ t + -(1 / 2 : ℝ) * (4 * (1 / 2) ^ t) = a / 2 := by
        dsimp only [a]; ring
      rw [ha2, abs_of_pos (by linarith), show (0 : ℝ) + -(1 / 2 : ℝ) * 0 = 0 by ring, abs_zero,
        add_zero]
    have h4 : (ex1Reg (x t)).toReal = a := by
      simp only [ex1Reg_apply, EReal.toReal_coe, x, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, abs_zero, add_zero]
      exact abs_of_pos ha
    rw [h1, h2, h3, h4]
    dsimp only [a]; ring
  have hinex : ∀ t, SatisfiesMultiplicativeInexact grad ex1Reg H₀ (x t) (p t) (1 / 2) := fun t ↦ by
    rw [satisfiesMultiplicativeInexact_iff]
    refine ⟨ex1Reg_ne_top (x t), ex1Reg_ne_top (x t + p t), ?_⟩
    set a : ℝ := 4 * (1 / 2 : ℝ) ^ t
    have ha : 0 < a := by positivity
    set q := quadApproxMinimizer grad ex1Reg H₀ (x t)
    have h1 : ⟪grad (x t), q⟫_ℝ = a * q 0 := by
      simp only [grad, x, PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial]
      dsimp only [a]; ring
    have h2 : (1 / 2 : ℝ) * ⟪q, H₀ q⟫_ℝ = q 0 ^ 2 + q 1 ^ 2 := by
      simp only [H₀, smul_apply, ContinuousLinearMap.id_apply, PiLp.inner_apply, Fin.sum_univ_two,
        PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
      ring
    have h3 : (ex1Reg (x t + q)).toReal = |a + q 0| + |q 1| := by
      simp only [ex1Reg_apply, EReal.toReal_coe, x, PiLp.add_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_add]
      rfl
    have h4 : (ex1Reg (x t)).toReal = a := by
      simp only [ex1Reg_apply, EReal.toReal_coe, x, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, abs_zero, add_zero]
      exact abs_of_pos ha
    have hQ_star : quadApproxMinVal grad ex1Reg H₀ (x t) =
        a * q 0 + q 0 ^ 2 + q 1 ^ 2 + |a + q 0| + |q 1| - a := by
      rw [quadApproxMinVal_def, quadApproxReal_def, h1, h2, h3, h4]
      ring
    rw [hQ_val t, hQ_star]
    dsimp only [a]
    nlinarith [sq_nonneg (q 0 + a / 2), sq_nonneg (q 1), sq_nonneg a,
      abs_nonneg (a + q 0), abs_nonneg (q 1)]
  have hbt : ∀ t, IsBacktrackingStep f ex1Reg grad H₀ (1 / 2) (1 / 2) (x t) (p t) 1 := fun t ↦ by
    have hQ_np : quadApproxReal grad ex1Reg H₀ (x t) (p t) ≤ 0 := by
      rw [hQ_val t]
      have ha : (0 : ℝ) < 4 * (1 / 2 : ℝ) ^ t := by positivity
      nlinarith [sq_nonneg (4 * (1 / 2 : ℝ) ^ t)]
    have harm : SatisfiesArmijo f ex1Reg grad H₀ (1 / 2) (x t) (p t) 1 :=
      satisfiesArmijo_one_of_le hf_smooth isGammaZero_ex1Reg hH₀ (by norm_num)
        (by norm_num : (1 : ℝ) ≤ 2) (ex1Reg_ne_top (x t)) (ex1Reg_ne_top (x t + p t)) hQ_np
    rw [isBacktrackingStep_iff]
    exact ⟨0, by simp, harm, fun m hm ↦ (Nat.not_lt_zero m hm).elim⟩
  have hstep : ∀ t, x (t + 1) = x t + (1 : ℝ) • p t := fun t ↦ by
    ext i; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · simp only [x, p, one_smul, PiLp.add_apply, PiLp.smul_apply,
        Matrix.cons_val_zero, smul_eq_mul, pow_succ']
      ring
    · simp [x, p]
  have hsharp : SatisfiesSharpness f ex1Reg 1 12 1 := by
    rw [satisfiesSharpness_iff]
    refine ⟨zero_lt_one, by norm_num, fun z _ ↦ ?_⟩
    rw [hsol, Metric.infDist_singleton, dist_zero_right, one_mul, Real.rpow_one,
      objGap_apply, compositeMinVal_eq_of_mem_solutionSet isGammaZero_ex1Reg (by rw [hsol]; rfl)]
    simp only [TauCeti.compositeObj_def, f, ex1Reg_apply, EReal.toReal_coe, PiLp.zero_apply,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_zero, abs_zero,
      sub_zero]
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have hsq : ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 ≤ (|z 0| + |z 1|) ^ 2 := by
      simp only [Real.norm_eq_abs]; nlinarith [abs_nonneg (z 0), abs_nonneg (z 1)]
    have hnorm_le : Real.sqrt (‖z 0‖ ^ 2 + ‖z 1‖ ^ 2) ≤ |z 0| + |z 1| :=
      (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
  have hx0_gap : objGap f ex1Reg (x 0) = 12 := by
    rw [objGap_apply, compositeMinVal_eq_of_mem_solutionSet isGammaZero_ex1Reg (by rw [hsol]; rfl)]
    simp only [x, pow_zero, mul_one, TauCeti.compositeObj_def, f, ex1Reg_apply, EReal.toReal_coe,
      PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      mul_zero, abs_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hx0_lev : x 0 ∈ levelSet f ex1Reg 12 :=
    mem_levelSet_iff.mpr ⟨ex1Reg_ne_top (x 0), hx0_gap.le⟩
  have hx_ne : ∀ t, x t ≠ 0 := fun t ht ↦ by
    have h0 := congr_fun (congr_arg WithLp.ofLp ht) 0
    simp only [x, PiLp.zero_apply, Matrix.cons_val_zero] at h0
    linarith [show (0 : ℝ) < 4 * (1 / 2 : ℝ) ^ t by positivity]
  have hx0_gt : (1 / 2 : ℝ) < objGap f ex1Reg (x 0) := by rw [hx0_gap]; norm_num
  obtain ⟨h1, t₀, ht₀_le, ht₀_min, ht₀_rate⟩ := thm_rate_part1 hΩ hf_conv hf_smooth zero_lt_one
    isGammaZero_ex1Reg (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun _ ↦ hH₀) hinex hbt hstep hsharp hx0_lev
    ⟨by norm_num, le_rfl⟩
  have ht₀_pos : 0 < t₀ := Nat.pos_of_ne_zero fun h0 ↦ by
    have hle : objGap f ex1Reg (x 0) ≤ 1 / 2 := by
      have hpow : ((1 : ℝ) ^ 2 / 2) ^ (1 / (2 * (1 : ℝ) - 1)) = 1 / 2 := by norm_num
      rw [h0, hpow] at ht₀_le
      exact ht₀_le
    linarith
  exact ⟨hf_conv, hf_smooth, hH₀, hinex, hbt, hstep, hsharp, hx0_lev, hx_ne, hx0_gt, h1,
    t₀, ht₀_pos, ht₀_le, ht₀_min, ht₀_rate⟩

/-- Joint non-vacuity of Theorem 5 (`thm_rate2_part1`, `thm_rate2_part2`, `thm_rate2_part3`)
on `(ex1Smooth, ex1Reg)` with alternating `isMO s = decide (Odd s)` along the non-collapsing
trajectory `x t = (2 + (1/2)^t, 0)`. -/
theorem nonvacuity_thm_rate2 :
    let H : ℕ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ (2 : ℝ) • ContinuousLinearMap.id ℝ _
    let isMO : ℕ → Bool := fun s ↦ decide (Odd s)
    let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![2 + (1 / 2 : ℝ) ^ t, 0]
    let p : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![-(1 / 2 : ℝ) ^ (t + 1), 0]
    isMO 0 = false ∧
    (∃ s, isMO s = true) ∧
    (∀ s, isMO s = true → isMO (s + 1) = false) ∧
    (∀ s, isMO s = true →
      TauCeti.erealCompositeObj ex1Smooth ex1Reg (x (s + 1)) ≤
        TauCeti.erealCompositeObj ex1Smooth ex1Reg (x s)) ∧
    (∀ s, isMO s = false →
      MonotoneOperator.IsMetricOperator (H s) (min (2 : ℝ) 2) (max (2 : ℝ) 2) ∧
      SatisfiesMultiplicativeInexact ex1Grad ex1Reg (H s) (x s) (p s) (1 / 2) ∧
      SatisfiesArmijo ex1Smooth ex1Reg ex1Grad (H s) (1 / 2) (x s) (p s) 1 ∧
      x (s + 1) = x s + p s) ∧
    (∀ z, ex1Reg z ≠ ⊤ →
      TauCeti.compositeObj ex1Smooth ex1Reg z ≤ TauCeti.compositeObj ex1Smooth ex1Reg (x 0) →
      Metric.infDist z (solutionSet ex1Smooth ex1Reg) ≤ 1) ∧
    SatisfiesSharpness ex1Smooth ex1Reg 1 4 (1 / 2) ∧
    x 0 ∈ levelSet ex1Smooth ex1Reg 4 ∧
    (∀ t, x t ≠ ex1Sol) ∧
    (Tendsto (fun t ↦ unitProxStep ex1Grad ex1Reg (x (nonMOIndex isMO t))) atTop (𝓝 0) ∧
     (∀ t : ℕ, ∃ i ≤ t,
       ‖unitProxStep ex1Grad ex1Reg (x (nonMOIndex isMO i))‖ ^ 2 ≤
         (objGap ex1Smooth ex1Reg (x 0) / ((1 / 2 : ℝ) * ((t : ℝ) + 1))) *
           ((max (2 : ℝ) 2) ^ 2 *
             (1 + (min (2 : ℝ) 2)⁻¹ +
               Real.sqrt (1 - 2 * (max (2 : ℝ) 2)⁻¹ + (min (2 : ℝ) 2)⁻¹ ^ 2)) ^ 2 /
             (2 * (1 - (1 / 2 : ℝ)) * min (2 : ℝ) 2))) ∧
     ∀ xBar : EuclideanSpace ℝ (Fin 2), MapClusterPt xBar atTop (fun t ↦ x (nonMOIndex isMO t)) →
       (0 : EuclideanSpace ℝ (Fin 2)) ∈ compositeSubdiff ex1Grad ex1Reg xBar) ∧
    ((∀ t, max (2 : ℝ) 2 * (1 : ℝ) ^ 2 ≤ objGap ex1Smooth ex1Reg (x (nonMOIndex isMO t)) →
       objGap ex1Smooth ex1Reg (x (nonMOIndex isMO t + 1)) ≤
         (1 - (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) / 2) *
           objGap ex1Smooth ex1Reg (x (nonMOIndex isMO t))) ∧
     (∃ t₀ : ℕ, objGap ex1Smooth ex1Reg (x (nonMOIndex isMO t₀)) < max (2 : ℝ) 2 * (1 : ℝ) ^ 2 ∧
       (∀ j < t₀, max (2 : ℝ) 2 * (1 : ℝ) ^ 2 ≤ objGap ex1Smooth ex1Reg (x (nonMOIndex isMO j))) ∧
       (∀ t ≥ t₀, objGap ex1Smooth ex1Reg (x (nonMOIndex isMO t)) ≤
         (2 * max (2 : ℝ) 2 * (1 : ℝ) ^ 2) /
           ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)) * ((t - t₀ : ℕ) : ℝ) + 2)) ∧
       (t₀ : ℝ) ≤ max 0 (1 + (2 / ((1 / 2 : ℝ) * (1 - (1 / 2 : ℝ)))) *
         Real.log (objGap ex1Smooth ex1Reg (x 0) / (max (2 : ℝ) 2 * (1 : ℝ) ^ 2)))) ∧
     ∃ C > (0 : ℝ), ∀ t ≥ 1, objGap ex1Smooth ex1Reg (x t) ≤ C / (t : ℝ)) ∧
    ((∀ t, objGap ex1Smooth ex1Reg (x (nonMOIndex isMO t + 1)) ≤
       objGap ex1Smooth ex1Reg (x (nonMOIndex isMO t)) * (1 - (1 - (1 / 2 : ℝ)) * (1 / 2) *
         (if (1 : ℝ) ^ 2 ≤ max (2 : ℝ) 2 then (1 : ℝ) ^ 2 / (2 * max (2 : ℝ) 2)
           else 1 - max (2 : ℝ) 2 / (2 * (1 : ℝ) ^ 2)))) ∧
     (∀ t, 0 < objGap ex1Smooth ex1Reg (x (nonMOIndex isMO t)) →
       objGap ex1Smooth ex1Reg (x (nonMOIndex isMO t + 1)) /
           objGap ex1Smooth ex1Reg (x (nonMOIndex isMO t)) ≤
         1 - (1 - (1 / 2 : ℝ)) * (1 / 2) *
           (if (1 : ℝ) ^ 2 ≤ max (2 : ℝ) 2 then (1 : ℝ) ^ 2 / (2 * max (2 : ℝ) 2)
             else 1 - max (2 : ℝ) 2 / (2 * (1 : ℝ) ^ 2)))) := by
  let H : ℕ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    fun _ ↦ (2 : ℝ) • ContinuousLinearMap.id ℝ _
  let isMO : ℕ → Bool := fun s ↦ decide (Odd s)
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![2 + (1 / 2 : ℝ) ^ t, 0]
  let p : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![-(1 / 2 : ℝ) ^ (t + 1), 0]
  have hΩ : (solutionSet ex1Smooth ex1Reg).Nonempty := ⟨ex1Sol, by rw [solutionSet_ex1]; rfl⟩
  have hisMO0 : isMO 0 = false := by decide
  have hisMO_ex : ∃ s, isMO s = true := ⟨1, by decide⟩
  have hno_consec : ∀ s, isMO s = true → isMO (s + 1) = false := fun s hs ↦ by
    simp only [isMO, decide_eq_true_eq, decide_eq_false_iff_not, Nat.odd_add_one] at hs ⊢
    exact not_not.mpr hs
  have hMO : ∀ s, isMO s = true →
      TauCeti.erealCompositeObj ex1Smooth ex1Reg (x (s + 1)) ≤
        TauCeti.erealCompositeObj ex1Smooth ex1Reg (x s) := fun s _ ↦ by
    simp only [TauCeti.erealCompositeObj_def, ex1Smooth_apply, ex1Reg_apply, ← EReal.coe_add,
      EReal.coe_le_coe_iff, x, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, abs_zero, add_zero]
    have ha0 : (0 : ℝ) < (1 / 2 : ℝ) ^ s := by positivity
    have ha1 : (0 : ℝ) < (1 / 2 : ℝ) ^ (s + 1) := by positivity
    rw [abs_of_pos (by linarith), abs_of_pos (by linarith),
      show (1 / 2 : ℝ) ^ (s + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ s by rw [pow_succ']]
    nlinarith [sq_nonneg ((1 / 2 : ℝ) ^ s)]
  have hH₀ : MonotoneOperator.IsMetricOperator (H 0) (min (2 : ℝ) 2) (max (2 : ℝ) 2) := by
    simpa using isMetricOperator_smul_id (E := EuclideanSpace ℝ (Fin 2)) (by norm_num : (0 : ℝ) < 2)
  have hnonMO : ∀ s, isMO s = false →
      MonotoneOperator.IsMetricOperator (H s) (min (2 : ℝ) 2) (max (2 : ℝ) 2) ∧
      SatisfiesMultiplicativeInexact ex1Grad ex1Reg (H s) (x s) (p s) (1 / 2) ∧
      SatisfiesArmijo ex1Smooth ex1Reg ex1Grad (H s) (1 / 2) (x s) (p s) 1 ∧
      x (s + 1) = x s + p s := fun s _ ↦
    ⟨hH₀, (ex1_half_step_props s).2.1, (ex1_half_step_props s).2.2.1,
      by have h := (ex1_half_step_props s).1; rw [one_smul] at h; exact h⟩
  have hR0 : ∀ z, ex1Reg z ≠ ⊤ →
      TauCeti.compositeObj ex1Smooth ex1Reg z ≤ TauCeti.compositeObj ex1Smooth ex1Reg (x 0) →
      Metric.infDist z (solutionSet ex1Smooth ex1Reg) ≤ 1 := fun z _ hz ↦ by
    rw [solutionSet_ex1, Metric.infDist_singleton, dist_eq_norm]
    have hsq := ex1_compositeObj_sub_ge_norm_sq z
    have h0val : TauCeti.compositeObj ex1Smooth ex1Reg (x 0) -
        TauCeti.compositeObj ex1Smooth ex1Reg ex1Sol ≤ 1 := by
      simp only [x, pow_zero, TauCeti.compositeObj_def, ex1Smooth_apply, ex1Reg_apply,
        EReal.toReal_coe, ex1Sol_def, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      norm_num
    nlinarith [norm_nonneg (z - ex1Sol)]
  have hsharp : SatisfiesSharpness ex1Smooth ex1Reg 1 4 (1 / 2) :=
    satisfiesSharpness_ex1 (by norm_num)
  have hx0_lev : x 0 ∈ levelSet ex1Smooth ex1Reg 4 := ex1_half_x0_mem_levelSet
  have hp1 := thm_rate2_part1 (M_H := 2) hΩ hasLipschitzGrad_ex1Smooth (by norm_num) le_rfl
    isGammaZero_ex1Reg (by norm_num) (by norm_num) (by norm_num) hisMO0 hno_consec hMO hnonMO
  have hp2 := thm_rate2_part2 (m := 2) (M_H := 2) hΩ convexOn_ex1Smooth hasLipschitzGrad_ex1Smooth
    (by norm_num) le_rfl isGammaZero_ex1Reg (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hisMO0 hno_consec hMO hnonMO zero_lt_one hR0
  have hp3 := (thm_rate2_part3 (m := 2) (M_H := 2) hΩ convexOn_ex1Smooth hasLipschitzGrad_ex1Smooth
    (by norm_num) le_rfl isGammaZero_ex1Reg (by norm_num) (by norm_num) hisMO0 hno_consec hMO
    hnonMO hsharp hx0_lev).2.1 rfl
  exact ⟨hisMO0, hisMO_ex, hno_consec, hMO, hnonMO, hR0, hsharp, hx0_lev, ex1_half_ne_sol,
    hp1, hp2, hp3⟩

private abbrev ex1Phi : ℝ → EuclideanSpace ℝ (Fin 2) := fun y ↦ WithLp.toLp 2 ![y, 0]
private abbrev ex1GPhi : ℝ → ℝ := fun y ↦ 2 * (y - 2)
private abbrev ex1BPhi : ℝ → (ℝ →L[ℝ] ℝ) := fun _ ↦ (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ

private lemma ex1_stage2_isLocalParam :
    IsLocalParam ex1Phi ex1Manifold (Set.Ioi 1) 2 ex1Sol := by
  let φLin : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := ex1Phi
      map_add' := fun a b ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c a ↦ by ext i; fin_cases i <;> simp }
  let φCLM : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := φLin.toContinuousLinearMap
  have h2U : (2 : ℝ) ∈ Set.Ioi (1 : ℝ) := show (1 : ℝ) < 2 by norm_num
  have hφ_eq : ex1Phi = φCLM := rfl
  have hφ_inj : Function.Injective ex1Phi := fun a b hab ↦ by
    have h0 := congr_fun (congr_arg WithLp.ofLp hab) 0
    simpa [ex1Phi] using h0
  rw [isLocalParam_iff]
  refine ⟨isOpen_Ioi, h2U, ex1Sol_def.symm, ?_, ?_, hφ_inj.injOn,
    fun y _ ↦ by simp [mem_ex1Manifold_iff, ex1Phi], fun U' hU' ↦ ?_⟩
  · rw [hφ_eq]; exact φCLM.contDiff.contDiffAt
  · rw [hφ_eq, φCLM.fderiv]; exact hφ_inj
  · let V' : Set (EuclideanSpace ℝ (Fin 2)) :=
      (EuclideanSpace.proj (0 : Fin 2)) ⁻¹' (Set.Ioi 1 ∩ U')
    have hsol0 : EuclideanSpace.proj (0 : Fin 2) ex1Sol = (2 : ℝ) := by simp [ex1Sol_def]
    have hV' : V' ∈ 𝓝 ex1Sol := by
      refine (EuclideanSpace.proj (0 : Fin 2)).continuous.continuousAt.preimage_mem_nhds ?_
      rw [hsol0]
      exact Filter.inter_mem (isOpen_Ioi.mem_nhds h2U) hU'
    refine ⟨V', hV', fun z hz ↦ ⟨z 0, hz.1, ?_⟩⟩
    ext i; fin_cases i
    · simp
    · simpa [ex1Phi] using (mem_ex1Manifold_iff.mp hz.2).symm

private lemma ex1_stage2_obj_eq : ∀ z ∈ Set.Ioi (1 : ℝ),
    TauCeti.compositeObj ex1Smooth ex1Reg (ex1Phi z) = (z - 2) ^ 2 + (9 / 4 + (3 / 10 : ℝ) ^ 2) :=
  fun z hz ↦ by
    have hz_pos : 0 < z := lt_trans zero_lt_one hz
    simp only [TauCeti.compositeObj_def, ex1Smooth_apply, ex1Reg_apply, EReal.toReal_coe, ex1Phi,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, abs_of_pos hz_pos,
      abs_zero, add_zero]
    ring

private lemma ex1_stage2_hasFDeriv_obj : ∀ y ∈ Set.Ioi (1 : ℝ),
    HasFDerivAt (fun z ↦ TauCeti.compositeObj ex1Smooth ex1Reg (ex1Phi z))
      (innerSL ℝ (ex1GPhi y)) y := fun y hy ↦ by
  have hd : HasDerivAt (fun z : ℝ ↦ (z - 2) ^ 2 + (9 / 4 + (3 / 10 : ℝ) ^ 2))
      (ex1GPhi y) y := by
    simpa [ex1GPhi] using
      (((hasDerivAt_id y).sub_const (2 : ℝ)).pow 2).add_const (9 / 4 + (3 / 10 : ℝ) ^ 2)
  have hfderiv : HasFDerivAt (fun z : ℝ ↦ (z - 2) ^ 2 + (9 / 4 + (3 / 10 : ℝ) ^ 2))
      (innerSL ℝ (ex1GPhi y)) y := by
    convert hd.hasFDerivAt using 1
    ext; simp [innerSL_apply_apply]
  exact hfderiv.congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hy) ex1_stage2_obj_eq)

private lemma ex1_stage2_hasFDeriv_grad :
    ∀ y ∈ Set.Ioi (1 : ℝ), HasFDerivAt ex1GPhi (ex1BPhi y) y := fun y _ ↦ by
  have hg_aff : ex1GPhi = fun z ↦ ex1BPhi 0 z + (-4 : ℝ) := by
    ext z; simp only [ex1GPhi, ex1BPhi, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]; ring
  rw [hg_aff]
  exact (ex1BPhi 0).hasFDerivAt.add_const (-4 : ℝ)

private lemma ex1_stage2_quad_approx :
    ∃ C_H ≥ (0 : ℝ), ∀ y₁ ∈ Set.Ioi (1 : ℝ), ∀ y₂ ∈ Set.Ioi (1 : ℝ),
      ‖ex1GPhi y₁ - ex1GPhi y₂ - ex1BPhi y₂ (y₁ - y₂)‖ ≤ C_H * ‖y₁ - y₂‖ ^ 2 := by
  refine ⟨0, le_rfl, fun y₁ _ y₂ _ ↦ ?_⟩
  have hzero : ex1GPhi y₁ - ex1GPhi y₂ - ex1BPhi y₂ (y₁ - y₂) = 0 := by
    simp only [ex1GPhi, ex1BPhi, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]; ring
  rw [hzero, norm_zero, zero_mul]

private lemma ex1_stage2_psd :
    ∀ y ∈ Set.Ioi (1 : ℝ), ∀ v : ℝ, 0 ≤ ⟪v, ex1BPhi y v⟫_ℝ := fun _ _ v ↦ by
  simp only [ex1BPhi, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    RCLike.inner_apply, conj_trivial]
  nlinarith [sq_nonneg v]

private lemma ex1_stage2_sharpness : SatisfiesManifoldSharpness
    (fun z ↦ TauCeti.compositeObj ex1Smooth ex1Reg (ex1Phi z)) 2 (Set.Ioi 1) 1 (1 / 2) := by
  have h2U : (2 : ℝ) ∈ Set.Ioi (1 : ℝ) := show (1 : ℝ) < 2 by norm_num
  rw [satisfiesManifoldSharpness_iff]
  refine ⟨zero_lt_one, by norm_num, le_rfl, fun y hy ↦ ?_⟩
  rw [ex1_stage2_obj_eq y hy, ex1_stage2_obj_eq 2 h2U]
  refine ⟨by nlinarith, ?_⟩
  rw [Real.one_rpow, one_mul, ← Real.sqrt_eq_rpow]
  have hsub : (y - 2) ^ 2 + (9 / 4 + (3 / 10 : ℝ) ^ 2) -
      ((2 - 2) ^ 2 + (9 / 4 + (3 / 10 : ℝ) ^ 2)) = (y - 2) ^ 2 := by ring
  rw [hsub, Real.sqrt_sq_eq_abs, Real.norm_eq_abs]

private lemma ex1_stage2_clarke :
    VariationalAnalysis.clarkeJacobian ex1GPhi = fun _ ↦ {ex1BPhi 0} := by
  have hg_aff : ex1GPhi = fun y ↦ ex1BPhi 0 y + (-4 : ℝ) := by
    ext y; simp only [ex1GPhi, ex1BPhi, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]; ring
  ext y B
  have hstrict : HasStrictFDerivAt ex1GPhi (ex1BPhi 0) y := by
    rw [hg_aff]; exact (ex1BPhi 0).hasStrictFDerivAt.add_const (-4 : ℝ)
  rw [hstrict.clarkeJacobian_eq_singleton]

private lemma ex1_stage2_hessianPSD : IsGeneralizedHessianPSD ex1GPhi (Set.Ioi 1) := by
  rw [isGeneralizedHessianPSD_iff, ex1_stage2_clarke]
  intro y hy B hB
  rw [mem_singleton_iff] at hB; subst hB
  refine ⟨fun u v ↦ ?_, fun v ↦ ex1_stage2_psd y hy v⟩
  simp only [ex1BPhi, ContinuousLinearMap.coe_coe, smul_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul, RCLike.inner_apply, conj_trivial]
  ring

private def ex1Stage2Seq (a₀ ρ : ℝ) : ℕ → ℝ :=
  Nat.rec a₀ fun t a_t ↦
    if Even t then (a_t * (2 * a_t) ^ ρ) / (2 + (2 * a_t) ^ ρ) else a_t / 2

private lemma ex1Stage2Seq_bounds {a₀ ρ : ℝ} (ha₀ : 0 < a₀) (t : ℕ) :
    0 < ex1Stage2Seq a₀ ρ t ∧ ex1Stage2Seq a₀ ρ t ≤ a₀ * (1 / 2 : ℝ) ^ (t / 2) := by
  induction t with
  | zero => exact ⟨ha₀, by simp [ex1Stage2Seq]⟩
  | succ m ih =>
    have hsucc : ex1Stage2Seq a₀ ρ (m + 1) =
        if Even m then (ex1Stage2Seq a₀ ρ m * (2 * ex1Stage2Seq a₀ ρ m) ^ ρ) /
          (2 + (2 * ex1Stage2Seq a₀ ρ m) ^ ρ) else ex1Stage2Seq a₀ ρ m / 2 := rfl
    rw [hsucc]
    by_cases hev : Even m
    · simp only [hev, ↓reduceIte]
      have hr : 0 < (2 * ex1Stage2Seq a₀ ρ m) ^ ρ := Real.rpow_pos_of_pos (by linarith [ih.1]) ρ
      have hden : 0 < 2 + (2 * ex1Stage2Seq a₀ ρ m) ^ ρ := by linarith
      have hstep : (ex1Stage2Seq a₀ ρ m * (2 * ex1Stage2Seq a₀ ρ m) ^ ρ) /
          (2 + (2 * ex1Stage2Seq a₀ ρ m) ^ ρ) ≤ ex1Stage2Seq a₀ ρ m := by
        rw [div_le_iff₀ hden]; nlinarith [ih.1]
      obtain ⟨k, rfl⟩ := hev
      rw [show (k + k + 1) / 2 = (k + k) / 2 by omega]
      exact ⟨div_pos (mul_pos ih.1 hr) hden, hstep.trans ih.2⟩
    · simp only [hev, ↓reduceIte]
      have hev_succ : Even (m + 1) := by simpa [Nat.even_add_one] using hev
      obtain ⟨k, hk⟩ := hev_succ
      rw [show (m + 1) / 2 = m / 2 + 1 by omega, pow_succ']
      exact ⟨half_pos ih.1, by linarith [ih.2]⟩

private lemma ex1Stage2Seq_isStage2Iterates {a₀ ρ : ℝ} (ha₀ : 0 < a₀) (t₀ : ℕ) (ht₀ : Even t₀) :
    IsStage2Iterates ex1Grad ex1Reg 4 ex1Phi ex1GPhi (Set.Ioi 1) 2 1 ρ t₀ false
      (fun t ↦ ex1Phi (2 + ex1Stage2Seq a₀ ρ t)) := by
  let a := ex1Stage2Seq a₀ ρ
  let y : ℕ → ℝ := fun t ↦ 2 + a t
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ ex1Phi (y t)
  rw [isStage2Iterates_iff]; intro t ht; rw [isStage2Step_iff]
  have hev_iff : Even (t - t₀) ↔ Even t := by
    conv_rhs => rw [← Nat.add_sub_cancel' ht, Nat.even_add]
    simp [ht₀]
  by_cases hev : Even t
  · have hbeq : (decide (Even (t - t₀)) == false) = false := by simp [hev_iff.2 hev]
    rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte]
    have ha_pos := (ex1Stage2Seq_bounds (ρ := ρ) ha₀ t).1
    have hyU : y t ∈ Set.Ioi (1 : ℝ) := show 1 < 2 + a t by linarith
    have hyne : y t ≠ 2 := by linarith
    let r : ℝ := (2 * a t) ^ ρ
    have hr_pos : 0 < r := Real.rpow_pos_of_pos (by linarith) ρ
    have hden : 2 + r ≠ 0 := by linarith
    have ha_t1 : a (t + 1) = (a t * r) / (2 + r) := by
      change (if Even t then (a t * r) / (2 + r) else a t / 2) = _
      split_ifs; rfl
    let q : ℝ := y (t + 1) - y t
    have hq_eq : q = -2 * a t / (2 + r) := by
      dsimp only [q, y]; rw [ha_t1]; field_simp [hden]; ring
    refine ⟨y t, hyU, rfl, Or.inr ⟨hyne, ex1BPhi 0,
      by rw [ex1_stage2_clarke]; exact mem_singleton (ex1BPhi 0), q, ?_, by
        dsimp only [x, y, q]; rw [add_sub_cancel]⟩⟩
    rw [satisfiesTSSNStop_iff, newtonOp_apply]
    have hnorm_g : ‖ex1GPhi (y t)‖ = 2 * a t := by
      simp only [ex1GPhi, y, Real.norm_eq_abs]; rw [abs_of_pos (by linarith)]; ring
    have hzero : ex1BPhi 0 q + (1 * ‖ex1GPhi (y t)‖ ^ ρ) • q + ex1GPhi (y t) = 0 := by
      rw [hnorm_g, one_mul, hq_eq]
      change 2 * (-2 * a t / (2 + r)) + r * (-2 * a t / (2 + r)) + 2 * (y t - 2) = 0
      dsimp only [y]; field_simp [hden]; ring
    rw [hzero, norm_zero]
    exact mul_nonneg (by norm_num) (le_min (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
  · have hbeq : (decide (Even (t - t₀)) == false) = true := by simp [hev_iff, hev]
    rw [hbeq]; simp only [↓reduceIte]
    have ha_pos := (ex1Stage2Seq_bounds (ρ := ρ) ha₀ t).1
    have ha_t1 : a (t + 1) = a t / 2 := by
      change (if Even t then (a t * (2 * a t) ^ ρ) / (2 + (2 * a t) ^ ρ) else a t / 2) = _
      split_ifs; rfl
    have hx0 : (x t) 0 = 2 + a t := rfl
    have hx1 : (x t) 1 = 0 := rfl
    have hx0' : (x (t + 1)) 0 = 2 + a t / 2 := by
      simp only [x, y, ha_t1, Matrix.cons_val_zero]
    have hx1' : (x (t + 1)) 1 = 0 := rfl
    have hg0_t : (ex1Grad (x t)) 0 = 2 * (2 + a t - 5 / 2) := by simp [ex1Grad_apply, hx0]
    have hg1_t : (ex1Grad (x t)) 1 = 2 * (0 - 3 / 10) := by simp [ex1Grad_apply, hx1]
    have hv0 : ((1 / 1 : ℝ) • ((4 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
        (x t - (4 : ℝ)⁻¹ • ex1Grad (x t) - x (t + 1))) 0 = 1 := by
      simp only [one_div, inv_one, one_smul, smul_apply, ContinuousLinearMap.id_apply,
        PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      rw [hx0, hx0', hg0_t]; ring
    have hv1 : ((1 / 1 : ℝ) • ((4 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
        (x t - (4 : ℝ)⁻¹ • ex1Grad (x t) - x (t + 1))) 1 = 3 / 5 := by
      simp only [one_div, inv_one, one_smul, smul_apply, ContinuousLinearMap.id_apply,
        PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      rw [hx1, hx1', hg1_t]; ring
    rw [pgStep_def, eq_weightedProx_iff isGammaZero_ex1Reg
      (isMetricOperator_smul_id (E := EuclideanSpace ℝ (Fin 2)) (by norm_num : (0 : ℝ) < 4))
      zero_lt_one, ex1Reg_eq_l1NormReg, mem_subdifferential_l1NormReg_iff zero_le_one]
    intro i; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · refine ⟨fun _ ↦ hv0, fun hlt ↦ absurd hlt ?_, fun heq ↦ absurd heq ?_⟩ <;>
        (rw [hx0']; linarith)
    · refine ⟨fun hgt ↦ absurd hgt (by rw [hx1']; exact lt_irrefl 0),
        fun hlt ↦ absurd hlt (by rw [hx1']; exact lt_irrefl 0), fun _ ↦ by rw [hv1]; norm_num⟩

private lemma ex1Stage2Seq_tendsto {a₀ ρ : ℝ} (ha₀ : 0 < a₀) :
    Tendsto (fun t ↦ ex1Phi (2 + ex1Stage2Seq a₀ ρ t)) atTop (𝓝 ex1Sol) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm_eq : ∀ t : ℕ, ‖ex1Phi (2 + ex1Stage2Seq a₀ ρ t) - ex1Sol‖ =
      ex1Stage2Seq a₀ ρ t := fun t ↦ by
    rw [ex1Sol_def, ← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [ex1Phi, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs, sub_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, add_sub_cancel_left]
    rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (ex1Stage2Seq_bounds ha₀ t).1.le]
  have hdiv : Tendsto (fun t : ℕ ↦ t / 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun t ht ↦ by omega⟩
  have hpow : Tendsto (fun t : ℕ ↦ (1 / 2 : ℝ) ^ (t / 2)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).comp hdiv
  have hbound : Tendsto (fun t : ℕ ↦ a₀ * (1 / 2 : ℝ) ^ (t / 2)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := a₀)).mul hpow
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun t ↦ by rw [hnorm_eq]; exact (ex1Stage2Seq_bounds ha₀ t).2) hbound

private lemma ex1Stage2Seq_ne {a₀ ρ : ℝ} (ha₀ : 0 < a₀) (t : ℕ) :
    ex1Phi (2 + ex1Stage2Seq a₀ ρ t) ≠ ex1Sol := fun hxt ↦ by
  have h0 := congr_fun (congr_arg WithLp.ofLp hxt) 0
  simp only [ex1Sol_def, Matrix.cons_val_zero] at h0
  linarith [(ex1Stage2Seq_bounds (ρ := ρ) ha₀ t).1]

/-- Joint non-vacuity of Lemma 4 (`tssn_step_error_bound`, `tssn_step_norm_bound`), manifold
convexity and sharpness gradient lower bounds, `IsLocalParam`, `IsStage2Iterates` (with a
non-trivial strictly converging alternating TSSN/PG trajectory), Stage-2 PG identification, and
Remark 1 (`pcg_newton_exact_in_dim_steps`) on `(ex1Smooth, ex1Reg)`. -/
theorem nonvacuity_lemma4_and_stage2 :
    let φ : ℝ → EuclideanSpace ℝ (Fin 2) := fun y ↦ WithLp.toLp 2 ![y, 0]
    let gφ : ℝ → ℝ := fun y ↦ 2 * (y - 2)
    let U : Set ℝ := Set.Ioi 1
    gφ 2 = 0 ∧
    ConvexOn ℝ U (fun z ↦ TauCeti.compositeObj ex1Smooth ex1Reg (φ z)) ∧
    (∀ y ∈ U, 1 * ‖y - 2‖ ^ ((1 - (1 / 2 : ℝ)) / (1 / 2 : ℝ)) ≤ ‖gφ y‖) ∧
    (∃ C_s ≥ (0 : ℝ), ∃ U' ⊆ U, IsOpen U' ∧ (2 : ℝ) ∈ U' ∧
      ∀ y ∈ U', gφ y ≠ 0 → ∀ B ∈ VariationalAnalysis.clarkeJacobian gφ y, ∀ q : ℝ,
        SatisfiesTSSNStop B 1 1 (gφ y) q →
        ‖y + q - 2‖ ≤ ‖y - 2‖ + (1 * ‖gφ y‖ ^ (1 : ℝ))⁻¹ * (C_s * ‖y - 2‖ ^ 2) +
          (1 / 10 : ℝ) * (1 * ‖gφ y‖ ^ (1 : ℝ))⁻¹ * ‖gφ y‖ ^ ((1 : ℝ) + 1) ∧
        ‖q‖ ≤ 2 * ‖y - 2‖ + (1 * ‖gφ y‖ ^ (1 : ℝ))⁻¹ * (C_s * ‖y - 2‖ ^ 2) +
          (1 / 10 : ℝ) * (1 * ‖gφ y‖ ^ (1 : ℝ))⁻¹ * ‖gφ y‖ ^ ((1 : ℝ) + 1)) ∧
    IsLocalParam φ ex1Manifold U 2 ex1Sol ∧
    (∃ U_pg ∈ 𝓝 ex1Sol,
      ∀ x ∈ U_pg, ‖pgStep ex1Grad ex1Reg 4 x - ex1Sol‖ ≤ (1 + (4 : ℝ)⁻¹ * 2) * ‖x - ex1Sol‖) ∧
    (∀ᶠ x in 𝓝 ex1Sol, pgStep ex1Grad ex1Reg 4 x ∈ ex1Manifold) ∧
    (∃ x : ℕ → EuclideanSpace ℝ (Fin 2),
      IsStage2Iterates ex1Grad ex1Reg 4 φ gφ U 2 1 1 0 false x ∧
      (∀ t, x t ≠ ex1Sol) ∧ Tendsto x atTop (𝓝 ex1Sol)) ∧
    (let H₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
     let g₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -2]
     let q_d := H₁.pcgIterate H₁ (-g₁) 0 2
     H₁.toEuclideanLin q_d + g₁ = 0 ∧
       ∀ ρ : ℝ, ‖H₁.toEuclideanLin q_d + g₁‖ ≤ (1 / 10 : ℝ) * min ‖g₁‖ (‖g₁‖ ^ (1 + ρ))) := by
  let U : Set ℝ := Set.Ioi 1
  have h2U : (2 : ℝ) ∈ U := show (1 : ℝ) < 2 by norm_num
  have hparam := ex1_stage2_isLocalParam
  have hF := ex1_stage2_hasFDeriv_obj
  have hg_lip : ∀ y ∈ U, ∀ z ∈ U, ‖ex1GPhi y - ex1GPhi z‖ ≤ 2 * ‖y - z‖ := fun y _ z _ ↦ by
    rw [show ex1GPhi y - ex1GPhi z = 2 * (y - z) by simp only [ex1GPhi]; ring, norm_mul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hg_aff : ex1GPhi = fun y ↦ ex1BPhi 0 y + (-4 : ℝ) := by
    ext y; simp only [ex1GPhi, ex1BPhi, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]; ring
  have hss :
      Optimization.IsStronglySemismoothWrtAt ex1GPhi
        (VariationalAnalysis.clarkeJacobian ex1GPhi) 2 := by
    rw [ex1_stage2_clarke, hg_aff]
    exact Optimization.isStronglySemismoothWrtAt_affine (ex1BPhi 0) (-4 : ℝ) 2
  have hnod : -ex1Grad ex1Sol ∈
      intrinsicInterior ℝ (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        ex1Reg ex1Sol) :=
    satisfiesNondegeneracy_iff_neg_grad_mem_intrinsicInterior.mp satisfiesNondegeneracy_ex1
  have hloc :=
    isLocallyLSmoothAt_of_hasLipschitzGrad hasLipschitzGrad_ex1Smooth (by norm_num) ex1Sol
  have hparam' := isLocalParam_iff.mp hparam
  have hg0 : ex1GPhi 2 = 0 := manifoldGrad_eq_zero_of_stationary
    (zero_mem_compositeSubdiff_iff.mpr (intrinsicInterior_subset hnod)) hloc.hasFDerivAt_self
    isEmbeddedPartlySmoothAt_ex1Reg hparam'.2.2.1 (eventually_of_mem (hparam'.1.mem_nhds h2U)
      hparam'.2.2.2.2.2.2.1) (hparam'.2.2.2.1.differentiableAt (by decide)) (hF 2 h2U)
  have hconv : ConvexOn ℝ U (fun z ↦ TauCeti.compositeObj ex1Smooth ex1Reg (ex1Phi z)) :=
    convexOn_of_isGeneralizedHessianPSD isOpen_Ioi (convex_Ioi 1) hF (fun y hy ↦
      ⟨2, U, isOpen_Ioi.mem_nhds hy, lipschitzOnWith_iff_dist_le_mul.2 fun a ha b hb ↦ by
        simpa [dist_eq_norm] using hg_lip a ha b hb⟩) ex1_stage2_hessianPSD
  have hgrad_low := norm_grad_ge_of_sharpness h2U hconv hF ex1_stage2_sharpness
  obtain ⟨C_s, hCs, U₁, hU₁_sub, hU₁_open, hy₁, hbd1⟩ := tssn_step_error_bound (c := 1) (ρ := 1)
    hg0 hss ex1_stage2_hessianPSD (isOpen_Ioi.mem_nhds h2U) zero_lt_one
  obtain ⟨C_s2, _, U₂, _, hU₂_open, hy₂, hbd2⟩ := tssn_step_norm_bound (c := 1) (ρ := 1)
    hg0 hss ex1_stage2_hessianPSD (isOpen_Ioi.mem_nhds h2U) zero_lt_one
  let C' := max C_s C_s2
  have hU_inter : U₁ ∩ U₂ ⊆ U := Set.inter_subset_left.trans hU₁_sub
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ ex1Phi (2 + ex1Stage2Seq 1 1 t)
  refine ⟨hg0, hconv, hgrad_low,
    ⟨C', le_trans hCs (le_max_left _ _), U₁ ∩ U₂, hU_inter, hU₁_open.inter hU₂_open, ⟨hy₁, hy₂⟩,
      fun y hy hyne B hB q hstop ↦ ?_⟩,
    hparam,
    norm_pgStep_sub_le isGammaZero_ex1Reg (by norm_num) hloc
      (zero_mem_compositeSubdiff_iff.mpr (intrinsicInterior_subset hnod)),
    eventually_pgStep_mem_manifold isGammaZero_ex1Reg (by norm_num) hloc
      isEmbeddedPartlySmoothAt_ex1Reg hnod,
    ⟨x, ex1Stage2Seq_isStage2Iterates (a₀ := 1) zero_lt_one 0 Even.zero,
      ex1Stage2Seq_ne zero_lt_one, ex1Stage2Seq_tendsto zero_lt_one⟩,
    pcg_newton_exact_in_dim_steps (d := 2) Matrix.PosDef.one Matrix.PosDef.one _ _⟩
  have h1 := hbd1 y hy.1 hyne B hB q hstop
  have h2 := hbd2 y hy.2 hyne B hB q hstop
  exact ⟨h1.trans (by gcongr; exact le_max_left _ _),
    h2.trans (by gcongr; exact le_max_right _ _)⟩

/-- Joint non-vacuity of Lemma 5 (`lemma_yt_part1`, `lemma_yt_part2`) and Theorem 6
(`thm_super_part1`, `thm_super_part2`) on `(ex1Smooth, ex1Reg)` at `ex1Sol = (2, 0)` with
non-trivial alternating Stage-2 trajectories (`ρ = 1` and `ρ = 69 / 100`). -/
theorem nonvacuity_lemma5_and_thm_super :
    let φ : ℝ → EuclideanSpace ℝ (Fin 2) := fun y ↦ WithLp.toLp 2 ![y, 0]
    let gφ : ℝ → ℝ := fun y ↦ 2 * (y - 2)
    let Bφ : ℝ → (ℝ →L[ℝ] ℝ) := fun _ ↦ (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    let U : Set ℝ := Set.Ioi 1
    (∃ C_d > (0 : ℝ), ∃ C_g > (0 : ℝ), ∃ U' ⊆ U, IsOpen U' ∧ (2 : ℝ) ∈ U' ∧
      ∀ y ∈ U', y ≠ 2 → ∀ q : ℝ, SatisfiesTSSNStop (Bφ y) 1 1 (gφ y) q →
        y + q ∈ U ∧
        ‖y + q - 2‖ ≤ C_d * ‖y - 2‖ ^ (1 + (1 : ℝ)) ∧
        ‖gφ (y + q)‖ ≤ C_g * ‖gφ y‖ ^ (1 + (1 : ℝ))) ∧
    ((∃ C_d > (0 : ℝ), ∃ C_g > (0 : ℝ), ∃ U' ⊆ U, IsOpen U' ∧ (2 : ℝ) ∈ U' ∧
      ∀ y ∈ U', y ≠ 2 → ∀ q : ℝ, SatisfiesTSSNStop (Bφ y) 1 (69 / 100) (gφ y) q →
        y + q ∈ U ∧
        ‖y + q - 2‖ ≤ C_d * ‖y - 2‖ ^ (1014 / 1000 : ℝ) ∧
        ‖gφ (y + q)‖ ≤ C_g * ‖gφ y‖ ^ (1014 / 1000 : ℝ)) ∧
     (∀ ε > (0 : ℝ), ∃ U_ε ⊆ U, IsOpen U_ε ∧ (2 : ℝ) ∈ U_ε ∧
      ∀ y ∈ U_ε, y ≠ 2 → ∀ q : ℝ, SatisfiesTSSNStop (Bφ y) 1 (69 / 100) (gφ y) q →
        ‖y + q - 2‖ ≤ ε * ‖y - 2‖ ∧ ‖gφ (y + q)‖ ≤ ε * ‖gφ y‖)) ∧
    (∃ V₁ ∈ 𝓝 ex1Sol, ∃ t₀ > 0, Even t₀ ∧ ∃ x₁ : ℕ → EuclideanSpace ℝ (Fin 2),
      x₁ t₀ ∈ V₁ ∧ x₁ t₀ ∈ ex1Manifold ∧
      IsStage2Iterates ex1Grad ex1Reg 4 φ gφ U 2 1 1 t₀ false x₁ ∧
      (∀ t, x₁ t ≠ ex1Sol) ∧ Tendsto x₁ atTop (𝓝 ex1Sol) ∧
      (∀ t ≥ t₀, x₁ t ∈ ex1Manifold) ∧
      (∃ C_x > (0 : ℝ), ∀ t ≥ t₀,
        ‖x₁ (t + 2) - ex1Sol‖ ≤ C_x * ‖x₁ t - ex1Sol‖ ^ (1 + (1 : ℝ))) ∧
      (∃ C_g > (0 : ℝ), ∃ y : ℕ → ℝ, (∀ t ≥ t₀, y t ∈ U ∧ φ (y t) = x₁ t) ∧
        ∀ t ≥ t₀, ‖gφ (y (t + 2))‖ ≤ C_g * ‖gφ (y t)‖ ^ (1 + (1 : ℝ)))) ∧
    (∃ V₂ ∈ 𝓝 ex1Sol, ∃ t₀ > 0, Even t₀ ∧ ∃ x₂ : ℕ → EuclideanSpace ℝ (Fin 2),
      x₂ t₀ ∈ V₂ ∧
      IsStage2Iterates ex1Grad ex1Reg 4 φ gφ U 2 1 (69 / 100) t₀ false x₂ ∧
      (∀ t, x₂ t ≠ ex1Sol) ∧ Tendsto x₂ atTop (𝓝 ex1Sol) ∧
      (∀ t ≥ t₀ + 1, x₂ t ∈ ex1Manifold) ∧
      Asymptotics.IsLittleO atTop (fun t ↦ x₂ (t + 2) - ex1Sol) (fun t ↦ x₂ t - ex1Sol)) := by
  dsimp only
  have h2U : (2 : ℝ) ∈ Set.Ioi (1 : ℝ) := show (1 : ℝ) < 2 by norm_num
  have hparam := ex1_stage2_isLocalParam
  have hparam' := isLocalParam_iff.mp hparam
  have hloc :=
    isLocallyLSmoothAt_of_hasLipschitzGrad hasLipschitzGrad_ex1Smooth (by norm_num) ex1Sol
  have hnod := satisfiesNondegeneracy_ex1
  have hstat := hnod.zero_mem_compositeSubdiff
  have hf_deriv := hloc.hasFDerivAt_self
  have hps := isEmbeddedPartlySmoothAt_ex1Reg
  have hφ_M := hparam'.2.2.2.2.2.2.1
  have hφ_diff := hparam'.2.2.2.1.differentiableAt (by decide)
  have hF := ex1_stage2_hasFDeriv_obj
  have hB := ex1_stage2_hasFDeriv_grad
  have hquad := ex1_stage2_quad_approx
  have hpsd := ex1_stage2_psd
  have hsharp := ex1_stage2_sharpness
  have hyt1 := lemma_yt_part1 hstat hf_deriv hps isOpen_Ioi h2U ex1Sol_def.symm hφ_M hφ_diff
    hF hB hquad hpsd zero_lt_one zero_lt_one le_rfl hsharp
  have hyt2 := lemma_yt_part2 hstat hf_deriv hps isOpen_Ioi h2U ex1Sol_def.symm hφ_M hφ_diff
    hF hB hquad hpsd zero_lt_one (by norm_num : (3 / 8 : ℝ) ≤ 1 / 2) hsharp
  obtain ⟨V₁, hV₁, hsuper1⟩ := thm_super_part1 isGammaZero_ex1Reg (by norm_num : (0 : ℝ) < 4)
    hloc hps hnod hparam hF hB hquad hpsd zero_lt_one zero_lt_one le_rfl hsharp
  let x₁ : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ ex1Phi (2 + ex1Stage2Seq 1 1 t)
  have hx₁_lim : Tendsto x₁ atTop (𝓝 ex1Sol) := ex1Stage2Seq_tendsto zero_lt_one
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hx₁_lim.eventually hV₁)
  let t₁ : ℕ := 2 * (N₁ + 1)
  have ht₁_pos : 0 < t₁ := by omega
  have ht₁_even : Even t₁ := ⟨N₁ + 1, by ring⟩
  have hx₁_V : x₁ t₁ ∈ V₁ := hN₁ t₁ (by omega)
  have hx₁_M : x₁ t₁ ∈ ex1Manifold := by simp [x₁, mem_ex1Manifold_iff, ex1Phi]
  have hx₁_iter := ex1Stage2Seq_isStage2Iterates (a₀ := 1) (ρ := 1) zero_lt_one t₁ ht₁_even
  obtain ⟨hx₁_lim', hx₁_M_all, hx₁_rate, hg₁_rate⟩ :=
    hsuper1 t₁ false x₁ hx₁_V hx₁_M hx₁_iter
  obtain ⟨V₂, hV₂, hsuper2⟩ := thm_super_part2 isGammaZero_ex1Reg (by norm_num : (0 : ℝ) < 4)
    hloc hps hnod hparam hF hB hquad hpsd zero_lt_one (by norm_num : (3 / 8 : ℝ) ≤ 1 / 2) hsharp
  let x₂ : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ ex1Phi (2 + ex1Stage2Seq (1 / 2) (69 / 100) t)
  have hx₂_lim : Tendsto x₂ atTop (𝓝 ex1Sol) := ex1Stage2Seq_tendsto (by norm_num)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (hx₂_lim.eventually hV₂)
  let t₂ : ℕ := 2 * (N₂ + 1)
  have ht₂_pos : 0 < t₂ := by omega
  have ht₂_even : Even t₂ := ⟨N₂ + 1, by ring⟩
  have hx₂_V : x₂ t₂ ∈ V₂ := hN₂ t₂ (by omega)
  have hx₂_iter :=
    ex1Stage2Seq_isStage2Iterates (a₀ := 1 / 2) (ρ := 69 / 100) (by norm_num) t₂ ht₂_even
  obtain ⟨hx₂_lim', hx₂_M_succ, hx₂_littleo⟩ := hsuper2 t₂ false x₂ hx₂_V hx₂_iter
  refine ⟨hyt1, hyt2,
    ⟨V₁, hV₁, t₁, ht₁_pos, ht₁_even, x₁, hx₁_V, hx₁_M, hx₁_iter,
      ex1Stage2Seq_ne zero_lt_one, hx₁_lim', hx₁_M_all, hx₁_rate, hg₁_rate⟩,
    ⟨V₂, hV₂, t₂, ht₂_pos, ht₂_even, x₂, hx₂_V, hx₂_iter,
      ex1Stage2Seq_ne (by norm_num), hx₂_lim', hx₂_M_succ, hx₂_littleo⟩⟩

end Papers.arxiv_2012_02522
