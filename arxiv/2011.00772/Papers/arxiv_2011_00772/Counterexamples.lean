module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashish Verma, Ravi Dwivedi, Vivek Sahai,
   "Some extended hypergeometric matrix functions and their fractional calculus",
   arXiv:2011.00772, https://arxiv.org/abs/2011.00772. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_00772.IntegralReps

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Counterexamples to Source Discrepancies and Non-Vacuity Witnesses

Rigorous Lean 4 disproofs (under standard Lean axioms) of the literal compiled statements in
Verma–Dwivedi–Sahai (arXiv:2011.00772) where missing commutation hypotheses, a matrix factor
ordering error, an omitted confluent factor, an extraneous Gamma ratio, or an insufficient
convergence region cause the literal claim to fail, together with a non-diagonal `2 × 2` Jordan
block non-vacuity witness showing joint satisfiability of all standing hypotheses.

## Main declarations

* `counterexample_extKummerHyp_eq_2_15`: disproof of eq. (2.15).
* `counterexample_thm_3_1_factor_order`: disproof of literal Theorem 3.1.
* `counterexample_thm_4_2_noncommuting`: disproof of Theorem 4.2 without
  `Commute A X`.
* `counterexample_thm_4_3_noncommuting`: disproof of Theorem 4.3 without
  `Commute B X`.
* `counterexample_thm_4_4_noncommuting`: disproof of Theorem 4.4 without
  `Commute B X`.
* `counterexample_thm_4_5_scalar`: disproof of literal Theorem 4.5 in `1 × 1`.
* `counterexample_thm_5_1_divergence`: disproof of Theorem 5.1 under only
  `‖z‖ < ‖1 - t‖`.
* `counterexample_thm_5_2_noncommuting`: disproof of Theorem 5.2 without
  `Commute A X`.
* `nonvacuity_nondiagonal_2x2`: concrete non-diagonal `2 × 2` Jordan-block matrices and analytic
  parameters jointly satisfying all hypotheses of Theorems 3.1–3.3, 4.1–4.5, and 5.1–5.2.

## Source correspondence

Corresponds to the source discrepancies documented in `README.md#formalization-notes` for
`main.tex` (arXiv:2011.00772).
-/

public section

open Complex Filter MeasureTheory Set Topology
open scoped Matrix.Norms.L2Operator
open PaperLib

namespace Papers.arxiv_2011_00772

section Helpers

private lemma intervalIntegral_entry_re {n : Type*} [Fintype n] [DecidableEq n]
    {f : ℝ → Matrix n n ℂ} {a b : ℝ} (hf : IntervalIntegrable f volume a b) (i j : n) :
    ((∫ u in a..b, f u) i j).re = ∫ u in a..b, ((f u) i j).re := by
  let e : Matrix n n ℂ →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact ((Complex.reCLM.comp (e.restrictScalars ℝ)).intervalIntegral_comp_comm hf).symm

private lemma intervalIntegral_entry_im {n : Type*} [Fintype n] [DecidableEq n]
    {f : ℝ → Matrix n n ℂ} {a b : ℝ} (hf : IntervalIntegrable f volume a b) (i j : n) :
    ((∫ u in a..b, f u) i j).im = ∫ u in a..b, ((f u) i j).im := by
  let e : Matrix n n ℂ →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact ((Complex.imCLM.comp (e.restrictScalars ℝ)).intervalIntegral_comp_comm hf).symm

private lemma intervalIntegrable_entry_re {n : Type*} [Fintype n] [DecidableEq n]
    {f : ℝ → Matrix n n ℂ} {a b : ℝ} (hf : IntervalIntegrable f volume a b) (i j : n) :
    IntervalIntegrable (fun u ↦ ((f u) i j).re) volume a b := by
  let e : Matrix n n ℂ →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let L : Matrix n n ℂ →L[ℝ] ℝ := Complex.reCLM.comp (e.restrictScalars ℝ)
  exact ⟨L.integrable_comp hf.1, L.integrable_comp hf.2⟩

private lemma intervalIntegrable_of_continuousOn_bounded {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf_cont : ContinuousOn f (Set.Ioo (0 : ℝ) 1))
    {M : ℝ} (hf_bound : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ‖f u‖ ≤ M) :
    IntervalIntegrable f volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  refine IntegrableOn.of_bound (by simp) (hf_cont.aestronglyMeasurable measurableSet_Ioo) M ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  exact hf_bound u hu

private lemma intervalIntegral_pos_of_pos_on_Ioo {g : ℝ → ℝ}
    (hg_int : IntervalIntegrable g volume 0 1)
    (hg_pos : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 < g u) : 0 < ∫ u in (0 : ℝ)..1, g u := by
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu; exact (hg_pos u hu).le
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hnonneg
    (hg_int.1.mono_set Set.Ioo_subset_Ioc_self)]
  exact lt_of_lt_of_le (by simp)
    (measure_mono fun u hu ↦ ⟨(hg_pos u hu).ne', hu⟩)

private lemma fin1_integral_pos_real {f : ℝ → Matrix (Fin 1) (Fin 1) ℂ} {g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1)
    (hfg : ∀ u ∈ Set.Ioo (0 : ℝ) 1, (f u) 0 0 = (g u : ℂ))
    (hg_pos : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 < g u) :
    0 < ((∫ u in (0 : ℝ)..1, f u) 0 0).re ∧ ((∫ u in (0 : ℝ)..1, f u) 0 0).im = 0 := by
  refine ⟨?_, ?_⟩
  · rw [intervalIntegral_entry_re hf 0 0]
    exact intervalIntegral_pos_of_pos_on_Ioo (intervalIntegrable_entry_re hf 0 0) fun u hu ↦ by
      rw [hfg u hu, Complex.ofReal_re]; exact hg_pos u hu
  · rw [intervalIntegral_entry_im hf 0 0, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hzero : ∫ u in Set.Ioo (0 : ℝ) 1, ((f u) 0 0).im =
        ∫ _u in Set.Ioo (0 : ℝ) 1, (0 : ℝ) :=
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
        rw [hfg u hu, Complex.ofReal_im]
    simpa using hzero

private lemma smul_one_sub_one {n : Type*} [DecidableEq n] (c : ℂ) :
    c • (1 : Matrix n n ℂ) - 1 = (c - 1) • (1 : Matrix n n ℂ) := by rw [sub_smul, one_smul]

private lemma one_add_smul_one {n : Type*} [DecidableEq n] (c : ℂ) :
    (1 : Matrix n n ℂ) + c • (1 : Matrix n n ℂ) = (1 + c) • (1 : Matrix n n ℂ) := by
  rw [add_smul, one_smul]

private lemma isPositiveStable_one {n : Type*} [Fintype n] [DecidableEq n] :
    IsPositiveStable (1 : Matrix n n ℂ) := by
  rw [← one_smul ℂ (1 : Matrix n n ℂ)]; exact IsPositiveStable.smul_one (by norm_num)

private lemma exp_diag2 (c a d : ℂ) :
    NormedSpace.exp (c • Matrix.diagonal ![a, d]) =
      Matrix.diagonal ![Complex.exp (c * a), Complex.exp (c * d)] := by
  rw [exp_smul_eq_analyticCalc]
  have hdiff : DifferentiableOn ℂ (fun μ ↦ Complex.exp (c * μ)) Set.univ :=
    (Complex.differentiable_exp.comp
      ((differentiable_const c).mul differentiable_id)).differentiableOn
  rw [Matrix.analyticCalc_eq_holoCalc isOpen_univ (subset_univ _) hdiff,
    Matrix.holoCalc_diagonal isOpen_univ (fun _ ↦ mem_univ _) hdiff]
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma exp_upperTri2 (c a b : ℂ) :
    NormedSpace.exp (c • !![a, b; 0, a]) = Complex.exp (c * a) • !![1, c * b; 0, 1] := by
  let E : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
  have hsplit : c • !![a, b; 0, a] = (c * a) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (c * b) • E := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E]
  have hE2 : E ^ 2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E, pow_two, Matrix.mul_apply]
  have hexp_E : NormedSpace.exp ((c * b) • E) = 1 + (c * b) • E := by
    rw [← (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((c * b) • E)).tsum_eq,
      tsum_eq_sum (s := Finset.range 2)]
    · simp [Finset.sum_range_succ]
    · intro k hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ k by rw [Finset.mem_range] at hk; omega)
      rw [smul_pow, pow_add E 2 m, hE2, zero_mul, smul_zero, smul_zero]
  have hexp_1 : NormedSpace.exp ((c * a) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      Complex.exp (c * a) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [show (1 : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal ![1, 1] by
      ext i j; fin_cases i <;> fin_cases j <;> simp, exp_diag2]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℂ) :=
    NormedAlgebra.restrictScalars ℚ ℂ (Matrix (Fin 2) (Fin 2) ℂ)
  rw [hsplit, NormedSpace.exp_add_of_commute (((Commute.one_left _).smul_left _).smul_right _),
    hexp_1, hexp_E, smul_mul_assoc, one_mul]
  congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [E]

private lemma matrixPow_upperTri2 (z a b : ℂ) :
    matrixPow z !![a, b; 0, a] =
      Complex.exp (Complex.log z * a) • !![1, Complex.log z * b; 0, 1] := by
  rw [matrixPow_def, exp_upperTri2]

private lemma matrixPow_diag2 {z : ℂ} (hz : z ≠ 0) (a d : ℂ) :
    matrixPow z (Matrix.diagonal ![a, d]) = Matrix.diagonal ![z ^ a, z ^ d] := by
  rw [matrixPow_def, exp_diag2]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.cpow_def_of_ne_zero hz]

private lemma isPositiveStable_upperTri2 {a : ℂ} (ha : 0 < a.re) (b : ℂ) :
    IsPositiveStable !![a, b; 0, a] := by
  rw [isPositiveStable_iff]; intro μ hμ
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det] at hμ
  have hdet : (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - !![a, b; 0, a]).det = (μ - a) * (μ - a) := by
    rw [Matrix.det_fin_two]; simp
  rw [hdet, isUnit_iff_ne_zero, not_not, mul_self_eq_zero, sub_eq_zero] at hμ
  rwa [hμ]

private lemma isPositiveStable_diag2 {a d : ℂ} (ha : 0 < a.re) (hd : 0 < d.re) :
    IsPositiveStable (Matrix.diagonal ![a, d]) := by
  rw [isPositiveStable_iff]; intro μ hμ
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det] at hμ
  have hdet : (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Matrix.diagonal ![a, d]).det =
      (μ - a) * (μ - d) := by rw [Matrix.det_fin_two]; simp
  rw [hdet, isUnit_iff_ne_zero, not_not, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hμ
  rcases hμ with rfl | rfl <;> assumption

private lemma commute_upperTri2 (a₁ b₁ a₂ b₂ : ℂ) :
    Commute !![a₁, b₁; 0, a₁] !![a₂, b₂; 0, a₂] := by
  rw [Commute, SemiconjBy]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> ring

private lemma differentiableOn_gamma_re_pos' :
    DifferentiableOn ℂ Complex.Gamma {z : ℂ | 0 < z.re} := fun z hz ↦
  (Complex.differentiableAt_Gamma z fun m hm ↦ by
    have hre : z.re = -(m : ℝ) := by simpa using congrArg Complex.re hm
    linarith [hz.out, Nat.cast_nonneg (α := ℝ) m]).differentiableWithinAt

private lemma differentiableOn_gammaInv_re_pos' :
    DifferentiableOn ℂ (fun z ↦ (Complex.Gamma z)⁻¹) {z : ℂ | 0 < z.re} := fun z hz ↦
  (differentiableOn_gamma_re_pos' z hz).inv (Complex.Gamma_ne_zero_of_re_pos hz.out)

private lemma matrixGamma_diag2 {a d : ℂ} (ha : 0 < a.re) (hd : 0 < d.re) :
    matrixGamma (Matrix.diagonal ![a, d]) =
      Matrix.diagonal ![Complex.Gamma a, Complex.Gamma d] := by
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  rw [matrixGamma_def, Matrix.analyticCalc_eq_holoCalc hU
      (isPositiveStable_iff.mp (isPositiveStable_diag2 ha hd)) differentiableOn_gamma_re_pos',
    Matrix.holoCalc_diagonal hU (fun i ↦ by fin_cases i <;> assumption)
      differentiableOn_gamma_re_pos']
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma matrixGammaInv_diag2 {a d : ℂ} (ha : 0 < a.re) (hd : 0 < d.re) :
    matrixGammaInv (Matrix.diagonal ![a, d]) =
      Matrix.diagonal ![(Complex.Gamma a)⁻¹, (Complex.Gamma d)⁻¹] := by
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  rw [matrixGammaInv_def, Matrix.analyticCalc_eq_holoCalc hU
      (isPositiveStable_iff.mp (isPositiveStable_diag2 ha hd)) differentiableOn_gammaInv_re_pos',
    Matrix.holoCalc_diagonal hU (fun i ↦ by fin_cases i <;> assumption)
      differentiableOn_gammaInv_re_pos']
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma gamma_two : Complex.Gamma (2 : ℂ) = 1 := by simp

private lemma gamma_three : Complex.Gamma (3 : ℂ) = 2 := by
  rw [show (3 : ℂ) = ((2 : ℕ) : ℂ) + 1 by norm_num, Complex.Gamma_nat_eq_factorial]
  norm_num [Nat.factorial]

private lemma matrixGamma_one {n : Type*} [Fintype n] [DecidableEq n] :
    matrixGamma (1 : Matrix n n ℂ) = 1 := by
  rw [← one_smul ℂ (1 : Matrix n n ℂ), matrixGamma_smul_one (by norm_num),
    Complex.Gamma_one, one_smul]

private lemma matrixGammaInv_one {n : Type*} [Fintype n] [DecidableEq n] :
    matrixGammaInv (1 : Matrix n n ℂ) = 1 := by
  rw [← one_smul ℂ (1 : Matrix n n ℂ), matrixGammaInv_smul_one (by norm_num),
    Complex.Gamma_one, inv_one, one_smul]

private lemma gammaRatio_two_one {n : Type*} [Fintype n] [DecidableEq n] :
    gammaRatio ((2 : ℂ) • (1 : Matrix n n ℂ)) 1 = 1 := by
  rw [gammaRatio_def, smul_one_sub_one, show (2 : ℂ) - 1 = 1 by norm_num, one_smul,
    matrixGamma_smul_one (by norm_num), gamma_two, one_smul, matrixGammaInv_one, mul_one, mul_one]

private lemma extRLDeriv_neg_one {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℂ) (f : ℂ → Matrix n n ℂ) {z : ℂ} (hz : z ≠ 0) :
    extRLDeriv ((1 : ℂ) - 2) X f z =
      z • ∫ u in (0 : ℝ)..1, f ((u : ℂ) * z) * NormedSpace.exp ((-(u * (1 - u) : ℂ)⁻¹) • X) := by
  rw [extRLDeriv_of_re_neg (by norm_num), extRLDerivNeg_def,
    show -((1 : ℂ) - 2) = 1 by ring, sub_self, Complex.Gamma_one, inv_one, one_smul,
    ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [Complex.cpow_zero, mul_one]; congr 3
  by_cases hu0 : (u : ℂ) = 0
  · simp [hu0]
  · by_cases hu1 : (1 : ℂ) - (u : ℂ) = 0
    · simp [show (u : ℂ) = 1 by linear_combination -hu1]
    · rw [show z - (u : ℂ) * z = (1 - (u : ℂ)) * z by ring]; field_simp [hz, hu0, hu1]

private lemma exp_smul_one_eq {n : Type*} [Fintype n] [DecidableEq n] (c : ℂ) :
    NormedSpace.exp (c • (1 : Matrix n n ℂ)) = Complex.exp c • (1 : Matrix n n ℂ) := by
  rw [exp_smul_eq_analyticCalc]
  have hdiff : DifferentiableOn ℂ (fun μ ↦ Complex.exp (c * μ)) Set.univ :=
    (Complex.differentiable_exp.comp
      ((differentiable_const c).mul differentiable_id)).differentiableOn
  rw [Matrix.analyticCalc_eq_holoCalc isOpen_univ (subset_univ _) hdiff,
    show (1 : Matrix n n ℂ) = Matrix.diagonal (fun _ : n ↦ (1 : ℂ)) by
      ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply],
    Matrix.holoCalc_diagonal isOpen_univ (fun _ ↦ mem_univ _) hdiff]
  ext i j; by_cases h : i = j <;> simp [h]

private lemma continuousOn_matrixPow_half_Icc {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) :
    ContinuousOn (fun u : ℝ ↦ matrixPow (1 - (1 / 2 : ℂ) * (u : ℂ)) M) (Set.Icc (0 : ℝ) 1) := by
  intro u hu
  have hre : 0 < (1 - (1 / 2 : ℂ) * (u : ℂ)).re := by
    have : (1 - (1 / 2 : ℂ) * (u : ℂ)).re = 1 - u / 2 := by simp; ring
    linarith [hu.2]
  have hlin : Continuous (fun s : ℝ ↦ (1 : ℂ) - (1 / 2 : ℂ) * (s : ℂ)) :=
    continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)
  have hlog : ContinuousAt (fun s : ℝ ↦ Complex.log (1 - (1 / 2 : ℂ) * (s : ℂ))) u :=
    ContinuousAt.comp (g := Complex.log)
      (f := fun s : ℝ ↦ (1 : ℂ) - (1 / 2 : ℂ) * (s : ℂ))
      (Complex.hasDerivAt_log (Or.inl hre)).continuousAt hlin.continuousAt
  have : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ (Matrix n n ℂ)
  have hexp : ContinuousAt
      (fun s : ℝ ↦ NormedSpace.exp (Complex.log (1 - (1 / 2 : ℂ) * (s : ℂ)) • M)) u :=
    NormedSpace.exp_continuous.continuousAt.comp (hlog.smul continuousAt_const)
  simpa only [matrixPow_def] using hexp.continuousWithinAt

private lemma exists_bound_matrixPow_half {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u ∈ Set.Ioo (0 : ℝ) 1, ‖matrixPow (1 - (1 / 2 : ℂ) * (u : ℂ)) M‖ ≤ K := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (continuousOn_matrixPow_half_Icc M)
  exact ⟨max K 0, le_max_right _ _, fun u hu ↦
    le_trans (hK u (Set.Ioo_subset_Icc_self hu)) (le_max_left _ _)⟩

private lemma intervalIntegrable_pow_half_mul_beta {n : Type*} [Fintype n] [DecidableEq n]
    (M A B : Matrix n n ℂ) {X : Matrix n n ℂ} (hX : IsPositiveStable X) :
    IntervalIntegrable
      (fun u : ℝ ↦ matrixPow (1 - (1 / 2 : ℂ) * (u : ℂ)) M * extMatrixBetaIntegrand A B X u)
      volume 0 1 := by
  obtain ⟨M₀, _, hM₀⟩ := hX.exists_bound_extMatrixBetaIntegrand A B
  obtain ⟨K, hK0, hK⟩ := exists_bound_matrixPow_half M
  exact intervalIntegrable_of_continuousOn_bounded
    (((continuousOn_matrixPow_half_Icc M).mono Set.Ioo_subset_Icc_self).mul
      (continuousOn_extMatrixBetaIntegrand A B X)) (M := K * M₀) fun u hu ↦
      le_trans (norm_mul_le _ _) (mul_le_mul (hK u hu) (hM₀ u hu) (norm_nonneg _) hK0)

private lemma noncomm_BX_posStable :
    let B : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, 1]
    let C : Matrix (Fin 2) (Fin 2) ℂ := (2 : ℂ) • 1
    let X : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 2]
    IsPositiveStable (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧ IsPositiveStable B ∧ IsPositiveStable C ∧
      IsPositiveStable X ∧ C - 1 = 1 :=
  ⟨isPositiveStable_one, isPositiveStable_upperTri2 (by norm_num) 1,
    IsPositiveStable.smul_one (by norm_num), isPositiveStable_diag2 (by norm_num) (by norm_num),
    by rw [smul_one_sub_one]; norm_num⟩

/-- Shared non-commutation integral inequality used by Theorems 3.1, 4.3, and 4.4. -/
private lemma integral_exp_pow_ne_pow_exp :
    (∫ u in (0 : ℝ)..1,
        NormedSpace.exp ((-(u * (1 - u) : ℂ)⁻¹) • Matrix.diagonal ![(1 : ℂ), 2]) *
          matrixPow (1 - (1 / 2 : ℂ) * (u : ℂ)) (-!![(1 : ℂ), 1; 0, 1])) ≠
      ∫ u in (0 : ℝ)..1,
        matrixPow (1 - (1 / 2 : ℂ) * (u : ℂ)) (-!![(1 : ℂ), 1; 0, 1]) *
          NormedSpace.exp ((-(u * (1 - u) : ℂ)⁻¹) • Matrix.diagonal ![(1 : ℂ), 2]) := by
  set X : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 2]
  set B : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, 1]
  intro heq
  have hX : IsPositiveStable X := noncomm_BX_posStable.2.2.2.1
  have hX_eq : (fun u : ℝ ↦ NormedSpace.exp ((-(u * (1 - u) : ℂ)⁻¹) • X)) =
      extMatrixBetaIntegrand 1 1 X := by ext u i j; simp [extMatrixBetaIntegrand_def]
  obtain ⟨M, hM0, hM⟩ := hX.exists_bound_extMatrixBetaIntegrand 1 1
  obtain ⟨K, _, hK⟩ := exists_bound_matrixPow_half (-B)
  have hf1_int : IntervalIntegrable
      (fun u : ℝ ↦ NormedSpace.exp ((-(u * (1 - u) : ℂ)⁻¹) • X) *
        matrixPow (1 - (1 / 2 : ℂ) * (u : ℂ)) (-B)) volume 0 1 :=
    intervalIntegrable_of_continuousOn_bounded
      ((hX_eq ▸ continuousOn_extMatrixBetaIntegrand 1 1 X).mul
        ((continuousOn_matrixPow_half_Icc (-B)).mono Set.Ioo_subset_Icc_self)) (M := M * K)
      fun u hu ↦ le_trans (norm_mul_le _ _)
        (mul_le_mul (by simpa [extMatrixBetaIntegrand_def] using hM u hu)
          (hK u hu) (norm_nonneg _) hM0)
  have hf2_int : IntervalIntegrable
      (fun u : ℝ ↦ matrixPow (1 - (1 / 2 : ℂ) * (u : ℂ)) (-B) *
        NormedSpace.exp ((-(u * (1 - u) : ℂ)⁻¹) • X)) volume 0 1 := by
    convert intervalIntegrable_pow_half_mul_beta (-B) 1 1 hX using 1
    ext u i j; exact congrArg (fun f : ℝ → Matrix (Fin 2) (Fin 2) ℂ ↦
      (matrixPow (1 - (1 / 2 : ℂ) * (u : ℂ)) (-B) * f u) i j) hX_eq
  have hdiff_zero : ((∫ u in (0 : ℝ)..1,
      (NormedSpace.exp ((-(u * (1 - u) : ℂ)⁻¹) • X) *
          matrixPow (1 - (1 / 2 : ℂ) * (u : ℂ)) (-B) -
        matrixPow (1 - (1 / 2 : ℂ) * (u : ℂ)) (-B) *
          NormedSpace.exp ((-(u * (1 - u) : ℂ)⁻¹) • X))) 0 1).re = 0 := by
    rw [intervalIntegral.integral_sub hf1_int hf2_int, heq, sub_self]; simp
  rw [intervalIntegral_entry_re (hf1_int.sub hf2_int) 0 1] at hdiff_zero
  have hpos : 0 < ∫ u in (0 : ℝ)..1,
      ((NormedSpace.exp ((-(u * (1 - u) : ℂ)⁻¹) • X) *
          matrixPow (1 - (1 / 2 : ℂ) * (u : ℂ)) (-B) -
        matrixPow (1 - (1 / 2 : ℂ) * (u : ℂ)) (-B) *
          NormedSpace.exp ((-(u * (1 - u) : ℂ)⁻¹) • X)) 0 1).re := by
    refine intervalIntegral_pos_of_pos_on_Ioo
      (intervalIntegrable_entry_re (hf1_int.sub hf2_int) 0 1) fun u hu ↦ ?_
    set c : ℝ := -(u * (1 - u))⁻¹
    set r : ℝ := 1 - u / 2
    have hc_neg : c < 0 := neg_lt_zero.mpr (inv_pos.mpr (mul_pos hu.1 (sub_pos.mpr hu.2)))
    have hr_pos : 0 < r := by dsimp [r]; linarith [hu.2]
    have hlog_neg : Real.log r < 0 := Real.log_neg hr_pos (by dsimp [r]; linarith [hu.1])
    have hcr : (-(u * (1 - u) : ℂ)⁻¹) = (c : ℂ) := by simp [c]
    have hrr : (1 - (1 / 2 : ℂ) * (u : ℂ)) = (r : ℂ) := by
      simp only [r, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div,
        Complex.ofReal_ofNat]; ring
    have hnegB : -B = !![(-1 : ℂ), -1; 0, -1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [B]
    rw [hcr, hrr, hnegB, exp_diag2, matrixPow_upperTri2, ← Complex.ofReal_log hr_pos.le,
      show Complex.exp ((c : ℂ) * 1) = (Real.exp c : ℂ) by rw [mul_one, ← Complex.ofReal_exp],
      show Complex.exp ((c : ℂ) * 2) = (Real.exp (2 * c) : ℂ) by
        rw [show (c : ℂ) * 2 = ((2 * c : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp],
      show Complex.exp ((Real.log r : ℂ) * -1) = (Real.exp (-Real.log r) : ℂ) by
        rw [show (Real.log r : ℂ) * -1 = ((-Real.log r : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_exp]]
    have hentry :
        ((Matrix.diagonal ![(Real.exp c : ℂ), (Real.exp (2 * c) : ℂ)] *
            ((Real.exp (-Real.log r) : ℂ) • !![1, (Real.log r : ℂ) * -1; 0, 1]) -
          ((Real.exp (-Real.log r) : ℂ) • !![1, (Real.log r : ℂ) * -1; 0, 1]) *
            Matrix.diagonal ![(Real.exp c : ℂ), (Real.exp (2 * c) : ℂ)]) 0 1).re =
        (Real.exp c - Real.exp (2 * c)) * (Real.exp (-Real.log r) * (-Real.log r)) := by
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
        Matrix.diagonal_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue,
        zero_ne_one, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, mul_one, mul_neg,
        Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
        Complex.ofReal_im, sub_zero]
      ring
    rw [hentry]
    exact mul_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith)))
      (mul_pos (Real.exp_pos _) (neg_pos.mpr hlog_neg))
  linarith

/-- Shared strict negativity of the `(0, 1)` entry used by Theorems 4.2 and 5.2. -/
private lemma integral_diag_upperTri_entry01_re_neg :
    ((∫ u in (0 : ℝ)..1,
        matrixPow (1 - (1 / 2 : ℂ) * (u : ℂ)) (-(1 : Matrix (Fin 2) (Fin 2) ℂ)) *
          extMatrixBetaIntegrand (Matrix.diagonal ![(1 : ℂ), 2]) 1 !![(1 : ℂ), 1; 0, 1] u)
      0 1).re < 0 := by
  set A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 2]
  set X : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, 1]
  have hf_int := intervalIntegrable_pow_half_mul_beta (-(1 : Matrix (Fin 2) (Fin 2) ℂ)) A 1
    (isPositiveStable_upperTri2 (a := (1 : ℂ)) (by norm_num) 1)
  rw [intervalIntegral_entry_re hf_int 0 1]
  have hneg_pos : 0 < ∫ u in (0 : ℝ)..1,
      -((matrixPow (1 - (1 / 2 : ℂ) * (u : ℂ)) (-(1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        extMatrixBetaIntegrand A 1 X u) 0 1).re := by
    refine intervalIntegral_pos_of_pos_on_Ioo
      (intervalIntegrable_entry_re hf_int 0 1).neg fun u hu ↦ ?_
    set c : ℝ := -(u * (1 - u))⁻¹
    set r : ℝ := 1 - u / 2
    have hc_neg : c < 0 := neg_lt_zero.mpr (inv_pos.mpr (mul_pos hu.1 (sub_pos.mpr hu.2)))
    have hr_pos : 0 < r := by dsimp [r]; linarith [hu.2]
    have hcr : (-(u * (1 - u) : ℂ)⁻¹) = (c : ℂ) := by simp [c]
    have hrr : (1 - (1 / 2 : ℂ) * (u : ℂ)) = (r : ℂ) := by
      simp only [r, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div,
        Complex.ofReal_ofNat]; ring
    have hpow_neg1 : matrixPow (r : ℂ) (-(1 : Matrix (Fin 2) (Fin 2) ℂ)) =
        ((r⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [show -(1 : Matrix (Fin 2) (Fin 2) ℂ) = (-1 : ℂ) • 1 by simp,
        matrixPow_smul_one_of_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne'),
        Complex.cpow_neg_one, Complex.ofReal_inv]
    have hA_sub : A - 1 = Matrix.diagonal ![(0 : ℂ), 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A]; norm_num
    rw [extMatrixBetaIntegrand_def, hrr, hcr, hpow_neg1, hA_sub,
      matrixPow_diag2 (Complex.ofReal_ne_zero.mpr hu.1.ne'), sub_self, matrixPow_zero, mul_one,
      exp_upperTri2, show Complex.exp ((c : ℂ) * 1) = (Real.exp c : ℂ) by
        rw [mul_one, ← Complex.ofReal_exp], smul_mul_assoc, one_mul, mul_smul_comm]
    have hentry :
        -((((r⁻¹ : ℝ) : ℂ) • ((Real.exp c : ℂ) •
            (Matrix.diagonal ![(u : ℂ) ^ (0 : ℂ), (u : ℂ) ^ (1 : ℂ)] *
              !![1, (c : ℂ) * 1; 0, 1]))) 0 1).re = r⁻¹ * Real.exp c * (-c) := by
      simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
        smul_eq_mul, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Fin.isValue, zero_ne_one, ↓reduceIte, Complex.cpow_zero, add_zero,
        mul_one, one_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      ring
    rw [hentry]
    exact mul_pos (mul_pos (inv_pos.mpr hr_pos) (Real.exp_pos c)) (neg_pos.mpr hc_neg)
  rw [intervalIntegral.integral_neg] at hneg_pos; linarith

private lemma gammaRatio_diag23_diag12 :
    gammaRatio (Matrix.diagonal ![(2 : ℂ), 3]) (Matrix.diagonal ![1, 2]) =
      Matrix.diagonal ![1, 2] := by
  have hsub : Matrix.diagonal ![(2 : ℂ), 3] - Matrix.diagonal ![1, 2] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hgammaInvA : matrixGammaInv (Matrix.diagonal ![(1 : ℂ), 2]) = 1 := by
    rw [matrixGammaInv_diag2 (by norm_num) (by norm_num), Complex.Gamma_one, gamma_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [gammaRatio_def, hsub, matrixGamma_diag2 (by norm_num) (by norm_num), gamma_two, gamma_three,
    hgammaInvA, matrixGammaInv_one, mul_one, mul_one]

end Helpers

/-! ### Counterexamples to literal statements in `main.tex` -/

section Counterexamples

/-- **Counterexample to eq. (2.15):** on `1 × 1` matrices with `B = 1`, `C = 2`,
`X = 1`, and `z = 1`, all standing hypotheses hold, yet `extKummerHyp B C X z` strictly exceeds
`extMatrixBeta B (C - B) X * gammaRatio C B` because the confluent factor `e^(z t)` was omitted
from the integral in eq. (2.15). -/
theorem counterexample_extKummerHyp_eq_2_15 :
    let B : Matrix (Fin 1) (Fin 1) ℂ := 1
    let C : Matrix (Fin 1) (Fin 1) ℂ := (2 : ℂ) • 1
    let X : Matrix (Fin 1) (Fin 1) ℂ := 1
    let z : ℂ := 1
    IsPositiveStable B ∧ IsPositiveStable C ∧ IsPositiveStable (C - B) ∧ IsPositiveStable X ∧
      Commute C B ∧ Commute C X ∧ Commute B X ∧
      extKummerHyp B C X z ≠ extMatrixBeta B (C - B) X * gammaRatio C B := by
  intro B C X z
  have h1 : IsPositiveStable (1 : Matrix (Fin 1) (Fin 1) ℂ) := isPositiveStable_one
  have hCB_eq : C - B = 1 := by dsimp [C, B]; rw [smul_one_sub_one]; norm_num
  refine ⟨h1, IsPositiveStable.smul_one (by norm_num), by rw [hCB_eq]; exact h1, h1,
    Commute.one_right _, Commute.one_right _, Commute.one_right _, ?_⟩
  rw [extKummerHyp_eq_integral B C h1 z, hCB_eq, gammaRatio_two_one, mul_one, mul_one,
    extMatrixBeta_def]
  intro heq
  obtain ⟨M, _, hM⟩ := h1.exists_bound_extMatrixBetaIntegrand 1 1
  have hf1_int : IntervalIntegrable
      (fun t : ℝ ↦ Complex.exp (z * (t : ℂ)) •
        extMatrixBetaIntegrand (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 1 t) volume 0 1 := by
    refine intervalIntegrable_of_continuousOn_bounded
      (((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).continuousOn).smul
        (continuousOn_extMatrixBetaIntegrand 1 1 1)) (M := Real.exp 1 * M) fun t ht ↦ ?_
    rw [norm_smul]
    exact mul_le_mul (by
      simp only [z, one_mul, Complex.norm_exp, Complex.ofReal_re]
      exact Real.exp_le_exp.mpr ht.2.le) (hM t ht) (norm_nonneg _) (Real.exp_pos 1).le
  have hf2_int := h1.intervalIntegrable_extMatrixBetaIntegrand 1 1
  have hpos := (fin1_integral_pos_real (hf1_int.sub hf2_int)
    (g := fun t ↦ (Real.exp t - 1) * Real.exp (-(t * (1 - t))⁻¹))
    (fun t _ ↦ by
      set c : ℝ := -(t * (1 - t))⁻¹
      have hcr : (-(t * (1 - t) : ℂ)⁻¹) = (c : ℂ) := by simp [c]
      simp only [z, one_mul, extMatrixBetaIntegrand_def, sub_self, matrixPow_zero, hcr,
        exp_smul_one_eq, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one, ← Complex.ofReal_exp]
      push_cast; ring)
    (fun t ht ↦ mul_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht.1)) (Real.exp_pos _))).1
  rw [intervalIntegral.integral_sub hf1_int hf2_int, heq, sub_self] at hpos; simp at hpos

/-- **Counterexample to the literal factor order of Theorem 3.1:** on `2 × 2`
matrices with `A = B' = 1`, `C = 2 • 1`, `X = diag(1, 2)`, `B = !![1, 1; 0, 1]`, `z = 1/2`,
and `w = 0`, all literal hypotheses of Theorem 3.1 hold, yet `extAppellF1` disagrees with the
literal statement integral because `B` and `X` do not commute. -/
theorem counterexample_thm_3_1_factor_order :
    let A : Matrix (Fin 2) (Fin 2) ℂ := 1
    let C : Matrix (Fin 2) (Fin 2) ℂ := (2 : ℂ) • 1
    let B' : Matrix (Fin 2) (Fin 2) ℂ := 1
    let X : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 2]
    let B : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, 1]
    let z : ℂ := 1 / 2
    let w : ℂ := 0
    IsPositiveStable A ∧ IsPositiveStable B ∧ IsPositiveStable B' ∧ IsPositiveStable C ∧
      IsPositiveStable (C - A) ∧ IsPositiveStable X ∧
      Commute A C ∧ Commute A X ∧ Commute C X ∧ Commute C B ∧ Commute C B' ∧
      ‖z‖ < 1 ∧ ‖w‖ < 1 ∧
      extAppellF1 A B B' C X z w ≠
        gammaRatio C A *
          ∫ u in (0 : ℝ)..1,
            matrixPow (u : ℂ) (A - 1) * matrixPow ((1 - u : ℝ) : ℂ) (C - A - 1) *
              matrixPow (1 - z * (u : ℂ)) (-B) * matrixPow (1 - w * (u : ℂ)) (-B') *
              NormedSpace.exp ((-(u * (1 - u) : ℂ)⁻¹) • X) := by
  intro A C B' X B z w
  obtain ⟨h1, hB, hC, hX, hCA⟩ := noncomm_BX_posStable
  have hz : ‖z‖ < 1 := by norm_num [z]
  have hw : ‖w‖ < 1 := by norm_num [w]
  refine ⟨h1, hB, h1, hC, by rw [hCA]; exact h1, hX, Commute.one_left _, Commute.one_left _,
    (Commute.one_left _).smul_left _, (Commute.one_left _).smul_left _,
    (Commute.one_left _).smul_left _, hz, hw, ?_⟩
  rw [extAppellF1_eq_integral A B B' C hX hz hw, hCA, gammaRatio_two_one, one_mul, one_mul]
  intro heq; apply integral_exp_pow_ne_pow_exp
  convert heq using 2
  · ext u i j
    simp only [A, B', w, extMatrixBetaIntegrand_def, sub_self, matrixPow_zero, one_mul, zero_mul,
      sub_zero, matrixPow_one_left, mul_one]; rfl
  · ext u i j
    simp only [A, B', w, sub_self, matrixPow_zero, one_mul, zero_mul, sub_zero,
      matrixPow_one_left, mul_one]; rfl

/-- **Counterexample to Theorem 4.2 without `Commute A X`:** on `2 × 2` matrices
with `A = diag(1, 2)`, `B = 1`, `X = !![1, 1; 0, 1]`, `lam = 1`, `μ = 2`, and `z = 1/2`, all
literal hypotheses of Theorem 4.2 hold, yet the `(0, 1)` entry of the LHS is half that of the RHS
(and nonzero). -/
theorem counterexample_thm_4_2_noncommuting :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 2]
    let B : Matrix (Fin 2) (Fin 2) ℂ := 1
    let X : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, 1]
    let lam : ℂ := 1
    let μ : ℂ := 2
    let z : ℂ := 1 / 2
    IsPositiveStable A ∧ IsPositiveStable B ∧ IsPositiveStable X ∧
      0 < lam.re ∧ lam.re < μ.re ∧ z ≠ 0 ∧ ‖z‖ < 1 ∧
      extRLDeriv (lam - μ) X (fun t ↦ matrixPow t (A - 1) * matrixPow (1 - t) (-B)) z ≠
        matrixGamma A * matrixGammaInv (A + (μ - lam) • 1) *
          matrixPow z (A + (μ - lam - 1) • 1) *
          extGaussHyp B A (A + (μ - lam) • 1) X z := by
  intro A B X lam μ z
  have hX : IsPositiveStable X := isPositiveStable_upperTri2 (by norm_num) 1
  have hz0 : z ≠ 0 := by norm_num [z]
  have hz1 : ‖z‖ < 1 := by norm_num [z]
  refine ⟨isPositiveStable_diag2 (by norm_num) (by norm_num), isPositiveStable_one, hX,
    by norm_num [lam], by norm_num [lam, μ], hz0, hz1, ?_⟩
  have hmu_lam : μ - lam = 1 := by norm_num [lam, μ]
  have hA1 : A + (μ - lam) • (1 : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal ![2, 3] := by
    rw [hmu_lam, one_smul]; ext i j; fin_cases i <;> fin_cases j <;> simp [A] <;> norm_num
  have hA1_sub : A + (μ - lam) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A = 1 := by
    rw [hmu_lam, one_smul, add_sub_cancel_left]
  set M : Matrix (Fin 2) (Fin 2) ℂ :=
    ∫ u in (0 : ℝ)..1,
      matrixPow (1 - (1 / 2 : ℂ) * (u : ℂ)) (-(1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        extMatrixBetaIntegrand A 1 X u
  have hM01_neg : (M 0 1).re < 0 := integral_diag_upperTri_entry01_re_neg
  have hLHS : extRLDeriv (lam - μ) X (fun t ↦ matrixPow t (A - 1) * matrixPow (1 - t) (-B)) z =
      z • (matrixPow z (A - 1) * M) := by
    rw [extRLDeriv_neg_one X _ hz0,
      intervalIntegral_matrix_mul_left _ (intervalIntegrable_pow_half_mul_beta _ A 1 hX)]
    congr 1
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    rw [matrixPow_mul_pos_real hu.1 hz0 (A - 1), extMatrixBetaIntegrand_def, sub_self,
      matrixPow_zero, mul_one]
    have hre : 0 < (1 - (1 / 2 : ℂ) * (u : ℂ)).re := by
      have : (1 - (1 / 2 : ℂ) * (u : ℂ)).re = 1 - u / 2 := by simp; ring
      linarith [hu.2]
    have hne : (1 : ℂ) - (1 / 2 : ℂ) * (u : ℂ) ≠ 0 := fun h ↦ by
      rw [h, Complex.zero_re] at hre; exact lt_irrefl _ hre
    have hpow_scal' : matrixPow (1 - (1 / 2 : ℂ) * (u : ℂ)) (-(1 : Matrix (Fin 2) (Fin 2) ℂ)) =
        ((1 - (1 / 2 : ℂ) * (u : ℂ))⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [show -(1 : Matrix (Fin 2) (Fin 2) ℂ) = (-1 : ℂ) • 1 by simp,
        matrixPow_smul_one_of_ne_zero hne, Complex.cpow_neg_one]
    have hpow_scal : matrixPow (1 - (u : ℂ) * z) (-B) =
        ((1 - (1 / 2 : ℂ) * (u : ℂ))⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [show (u : ℂ) * z = (1 / 2 : ℂ) * (u : ℂ) by dsimp [z]; ring]; exact hpow_scal'
    have hcomm_zA : Commute (matrixPow (u : ℂ) (A - 1)) (matrixPow z (A - 1)) :=
      commute_matrixPow_right (commute_matrixPow_left (Commute.refl (A - 1)) _) _
    rw [hpow_scal, hpow_scal', hcomm_zA.eq]
    simp only [smul_mul_assoc, mul_smul_comm, mul_one, one_mul, mul_assoc]
  have hRHS : matrixGamma A * matrixGammaInv (A + (μ - lam) • 1) *
        matrixPow z (A + (μ - lam - 1) • 1) * extGaussHyp B A (A + (μ - lam) • 1) X z =
      Matrix.diagonal ![(1 / 2 : ℂ), 1 / 8] * M * Matrix.diagonal ![(1 : ℂ), 2] := by
    rw [extGaussHyp_eq_integral B A (A + (μ - lam) • 1) hX hz1,
      show A + (μ - lam - 1) • (1 : Matrix (Fin 2) (Fin 2) ℂ) = A by rw [hmu_lam]; simp,
      hA1_sub, hA1, gammaRatio_diag23_diag12]
    have hgammaA : matrixGamma A = 1 := by
      dsimp [A]; rw [matrixGamma_diag2 (by norm_num) (by norm_num), Complex.Gamma_one, gamma_two]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hpow_zA : matrixPow z A = Matrix.diagonal ![1 / 2, 1 / 4] := by
      dsimp [A]; rw [matrixPow_diag2 hz0]
      ext i j; fin_cases i <;> fin_cases j <;> simp [z]; norm_num
    have hleft : matrixGamma A * matrixGammaInv (Matrix.diagonal ![(2 : ℂ), 3]) * matrixPow z A =
        Matrix.diagonal ![(1 / 2 : ℂ), 1 / 8] := by
      rw [hgammaA, matrixGammaInv_diag2 (by norm_num) (by norm_num), gamma_two, gamma_three,
        inv_one, hpow_zA, one_mul]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]; norm_num
    rw [hleft, mul_assoc]
  intro heq; rw [hLHS, hRHS] at heq
  have h01 := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ ↦ (N 0 1).re) heq
  have hpow_zAsub : matrixPow z (A - 1) = Matrix.diagonal ![1, 1 / 2] := by
    rw [show A - 1 = Matrix.diagonal ![(0 : ℂ), 1] by
        ext i j; fin_cases i <;> fin_cases j <;> simp [A]; norm_num, matrixPow_diag2 hz0]
    ext i j; fin_cases i <;> fin_cases j <;> simp [z]
  rw [hpow_zAsub] at h01
  have hLHS_01 : ((z • (Matrix.diagonal ![(1 : ℂ), 1 / 2] * M)) 0 1).re =
      (1 / 2 : ℝ) * (M 0 1).re := by
    simp only [z, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply,
      smul_eq_mul, Matrix.cons_val_zero, Fin.isValue, zero_ne_one, ↓reduceIte, zero_mul,
      add_zero, one_mul]
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  have hRHS_01 : ((Matrix.diagonal ![(1 / 2 : ℂ), 1 / 8] * M * Matrix.diagonal ![(1 : ℂ), 2])
      0 1).re = (M 0 1).re := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue, zero_ne_one, ↓reduceIte, zero_mul, mul_zero, add_zero,
      zero_add]
    rw [show (1 / 2 : ℂ) * M 0 1 * 2 = M 0 1 by ring]
  rw [hLHS_01, hRHS_01] at h01; linarith

/-- **Counterexample to Theorem 4.3 without `Commute B X`:** on `2 × 2` matrices
with `A = B' = 1`, `C = 2 • 1`, `X = diag(1, 2)`, `B = !![1, 1; 0, 1]`, `lam = 1`, `μ = 2`,
`a = 1`, `b = 0`, and `z = 1/2`, all literal hypotheses of Theorem 4.3 hold, yet LHS ≠ RHS. -/
theorem counterexample_thm_4_3_noncommuting :
    let A : Matrix (Fin 2) (Fin 2) ℂ := 1
    let C : Matrix (Fin 2) (Fin 2) ℂ := (2 : ℂ) • 1
    let B' : Matrix (Fin 2) (Fin 2) ℂ := 1
    let X : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 2]
    let B : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, 1]
    let lam : ℂ := 1
    let μ : ℂ := 2
    let a : ℂ := 1
    let b : ℂ := 0
    let z : ℂ := 1 / 2
    Commute A B ∧ Commute A B' ∧ Commute A C ∧
      IsPositiveStable A ∧ IsPositiveStable B ∧ IsPositiveStable B' ∧ IsPositiveStable C ∧
      IsPositiveStable (C - A) ∧ IsPositiveStable X ∧
      0 < lam.re ∧ lam.re < μ.re ∧ ‖a * z‖ < 1 ∧ ‖b * z‖ < 1 ∧ z ≠ 0 ∧
      extRLDeriv (lam - μ) X
          (fun t ↦ matrixPow t (A - 1) * matrixPow (1 - a * t) (-B) *
            matrixPow (1 - b * t) (-B')) z ≠
        matrixGamma A * matrixGammaInv (A + (μ - lam) • 1) *
          matrixPow z (A + (μ - lam - 1) • 1) *
          extAppellF1 A B B' (A + (μ - lam) • 1) X (a * z) (b * z) := by
  intro A C B' X B lam μ a b z
  obtain ⟨h1, hB, hC, hX, hCA⟩ := noncomm_BX_posStable
  have haz : ‖a * z‖ < 1 := by norm_num [a, z]
  have hbz : ‖b * z‖ < 1 := by norm_num [b, z]
  have hz0 : z ≠ 0 := by norm_num [z]
  refine ⟨Commute.one_left _, Commute.one_left _, Commute.one_left _, h1, hB, h1, hC,
    by rw [hCA]; exact h1, hX, by norm_num [lam], by norm_num [lam, μ], haz, hbz, hz0, ?_⟩
  rw [extRLDeriv_neg_one X _ hz0,
    show A + (μ - lam) • (1 : Matrix (Fin 2) (Fin 2) ℂ) = (2 : ℂ) • 1 by
      dsimp [A, lam, μ]; rw [one_add_smul_one]; norm_num,
    show A + (μ - lam - 1) • (1 : Matrix (Fin 2) (Fin 2) ℂ) = (1 : ℂ) • 1 by
      dsimp [A, lam, μ]; rw [show (2 : ℂ) - 1 - 1 = 0 by norm_num]; simp,
    matrixPow_smul_one_of_ne_zero hz0, Complex.cpow_one, matrixGamma_one,
    matrixGammaInv_smul_one (by norm_num), gamma_two, inv_one, one_smul, one_mul, one_mul,
    extAppellF1_eq_integral A B B' ((2 : ℂ) • 1) hX haz hbz, gammaRatio_two_one, one_mul,
    smul_mul_assoc, one_mul]
  intro heq; apply integral_exp_pow_ne_pow_exp; symm
  convert smul_right_injective (Matrix (Fin 2) (Fin 2) ℂ) hz0 heq using 2
  · ext u i j
    have hcomm : (u : ℂ) * z = (1 / 2 : ℂ) * (u : ℂ) := by dsimp [z]; ring
    simp only [A, B', a, b, hcomm, sub_self, matrixPow_zero, one_mul, zero_mul, sub_zero,
      matrixPow_one_left, mul_one]; rfl
  · ext u i j
    simp only [A, B', a, b, z, extMatrixBetaIntegrand_def, smul_one_sub_one,
      show (2 : ℂ) - 1 = 1 by norm_num, one_smul, sub_self, matrixPow_zero, one_mul, zero_mul,
      sub_zero, matrixPow_one_left, mul_one]; rfl

/-- **Counterexample to Theorem 4.4 without `Commute B X`:** on `2 × 2` matrices
with `A = B' = B'' = 1`, `C = 2 • 1`, `X = diag(1, 2)`, `B = !![1, 1; 0, 1]`, `lam = 1`, `μ = 2`,
`a = 1`, `b = 0`, `c = 0`, and `z = 1/2`, all literal hypotheses of Theorem 4.4 hold, yet
LHS ≠ RHS. -/
theorem counterexample_thm_4_4_noncommuting :
    let A : Matrix (Fin 2) (Fin 2) ℂ := 1
    let C : Matrix (Fin 2) (Fin 2) ℂ := (2 : ℂ) • 1
    let B' : Matrix (Fin 2) (Fin 2) ℂ := 1
    let B'' : Matrix (Fin 2) (Fin 2) ℂ := 1
    let X : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 2]
    let B : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, 1]
    let lam : ℂ := 1
    let μ : ℂ := 2
    let a : ℂ := 1
    let b : ℂ := 0
    let c : ℂ := 0
    let z : ℂ := 1 / 2
    Commute A C ∧ Commute A B ∧ Commute A B' ∧ Commute A B'' ∧ Commute A X ∧
      Commute C B ∧ Commute C B' ∧ Commute C B'' ∧ Commute C X ∧
      IsPositiveStable A ∧ IsPositiveStable B ∧ IsPositiveStable B' ∧ IsPositiveStable B'' ∧
      IsPositiveStable C ∧ IsPositiveStable (C - A) ∧ IsPositiveStable X ∧
      0 < lam.re ∧ lam.re < μ.re ∧ ‖a * z‖ < 1 ∧ ‖b * z‖ < 1 ∧ ‖c * z‖ < 1 ∧ z ≠ 0 ∧
      extRLDeriv (lam - μ) X
          (fun t ↦ matrixPow t (A - 1) * matrixPow (1 - a * t) (-B) *
            matrixPow (1 - b * t) (-B') * matrixPow (1 - c * t) (-B'')) z ≠
        matrixGamma A * matrixGammaInv (A + (μ - lam) • 1) *
          matrixPow z (A + (μ - lam - 1) • 1) *
          extLauricellaFD3 A B B' B'' (A + (μ - lam) • 1) X (a * z) (b * z) (c * z) := by
  intro A C B' B'' X B lam μ a b c z
  obtain ⟨h1, hB, hC, hX, hCA⟩ := noncomm_BX_posStable
  have haz : ‖a * z‖ < 1 := by norm_num [a, z]
  have hbz : ‖b * z‖ < 1 := by norm_num [b, z]
  have hcz : ‖c * z‖ < 1 := by norm_num [c, z]
  have hz0 : z ≠ 0 := by norm_num [z]
  refine ⟨Commute.one_left _, Commute.one_left _, Commute.one_left _, Commute.one_left _,
    Commute.one_left _, (Commute.one_left _).smul_left _, (Commute.one_left _).smul_left _,
    (Commute.one_left _).smul_left _, (Commute.one_left _).smul_left _,
    h1, hB, h1, h1, hC, by rw [hCA]; exact h1, hX, by norm_num [lam], by norm_num [lam, μ],
    haz, hbz, hcz, hz0, ?_⟩
  rw [extRLDeriv_neg_one X _ hz0,
    show A + (μ - lam) • (1 : Matrix (Fin 2) (Fin 2) ℂ) = (2 : ℂ) • 1 by
      dsimp [A, lam, μ]; rw [one_add_smul_one]; norm_num,
    show A + (μ - lam - 1) • (1 : Matrix (Fin 2) (Fin 2) ℂ) = (1 : ℂ) • 1 by
      dsimp [A, lam, μ]; rw [show (2 : ℂ) - 1 - 1 = 0 by norm_num]; simp,
    matrixPow_smul_one_of_ne_zero hz0, Complex.cpow_one, matrixGamma_one,
    matrixGammaInv_smul_one (by norm_num), gamma_two, inv_one, one_smul, one_mul, one_mul,
    extLauricellaFD3_eq_integral A B B' B'' ((2 : ℂ) • 1) hX haz hbz hcz, gammaRatio_two_one,
    one_mul, smul_mul_assoc, one_mul]
  intro heq; apply integral_exp_pow_ne_pow_exp; symm
  convert smul_right_injective (Matrix (Fin 2) (Fin 2) ℂ) hz0 heq using 2
  · ext u i j
    have hcomm : (u : ℂ) * z = (1 / 2 : ℂ) * (u : ℂ) := by dsimp [z]; ring
    simp only [A, B', B'', a, b, c, hcomm, sub_self, matrixPow_zero, one_mul, zero_mul, sub_zero,
      matrixPow_one_left, mul_one]; rfl
  · ext u i j
    simp only [A, B', B'', a, b, c, z, extMatrixBetaIntegrand_def, smul_one_sub_one,
      show (2 : ℂ) - 1 = 1 by norm_num, one_smul, sub_self, matrixPow_zero, one_mul, zero_mul,
      sub_zero, matrixPow_one_left, mul_one]; rfl

/-- **Counterexample to literal Theorem 4.5:** on `1 × 1` matrices with
`A = B = B' = X = 1`, `C = 3 • 1`, `lam = 1`, `μ = 2`, `x = 0`, and `z = 1/2`, all literal
hypotheses hold, yet the RHS equals `2` times the nonzero LHS due to the extraneous `gammaRatio C B`
factor. -/
theorem counterexample_thm_4_5_scalar :
    let A : Matrix (Fin 1) (Fin 1) ℂ := 1
    let B : Matrix (Fin 1) (Fin 1) ℂ := 1
    let B' : Matrix (Fin 1) (Fin 1) ℂ := 1
    let C : Matrix (Fin 1) (Fin 1) ℂ := (3 : ℂ) • 1
    let X : Matrix (Fin 1) (Fin 1) ℂ := 1
    let lam : ℂ := 1
    let μ : ℂ := 2
    let x : ℂ := 0
    let z : ℂ := 1 / 2
    Commute B B' ∧ Commute B C ∧ Commute B' C ∧
      IsPositiveStable A ∧ IsPositiveStable B ∧ IsPositiveStable B' ∧ IsPositiveStable C ∧
      IsPositiveStable (C - B) ∧ IsPositiveStable (μ • (1 : Matrix (Fin 1) (Fin 1) ℂ) - B') ∧
      IsPositiveStable X ∧ 0 < lam.re ∧ lam.re < μ.re ∧ ‖x / (1 - z)‖ < 1 ∧ z ≠ 0 ∧
      extRLDeriv (lam - μ) X
          (fun t ↦ matrixPow t (B' - 1) * matrixPow (1 - t) (-A) *
            extGaussHyp A B C X (x / (1 - t))) z ≠
        ((Complex.Gamma (μ - lam))⁻¹ • matrixPow z (B' + (μ - lam - 1) • 1)) *
          extAppellF2 A B B' C (μ • 1) X x z * gammaRatio C B := by
  intro A B B' C X lam μ x z
  have h1 : IsPositiveStable (1 : Matrix (Fin 1) (Fin 1) ℂ) := isPositiveStable_one
  have hCB : C - B = (2 : ℂ) • 1 := by dsimp [C, B]; rw [smul_one_sub_one]; norm_num
  have hmuB' : μ • (1 : Matrix (Fin 1) (Fin 1) ℂ) - B' = 1 := by
    dsimp [μ, B']; rw [smul_one_sub_one]; norm_num
  have hz0 : z ≠ 0 := by norm_num [z]
  refine ⟨Commute.one_left _, Commute.one_left _, Commute.one_left _, h1, h1, h1,
    IsPositiveStable.smul_one (by norm_num),
    by rw [hCB]; exact IsPositiveStable.smul_one (by norm_num),
    by rw [hmuB']; exact h1, h1, by norm_num [lam], by norm_num [lam, μ],
    by norm_num [x, z], hz0, ?_⟩
  have hgrCB : gammaRatio C B = (2 : ℂ) • 1 := by
    rw [gammaRatio_def, hCB, matrixGamma_smul_one (by norm_num), gamma_three, matrixGammaInv_one,
      matrixGammaInv_smul_one (by norm_num), gamma_two, inv_one, one_smul, mul_one, mul_one]
  set B12 : Matrix (Fin 1) (Fin 1) ℂ := extMatrixBeta 1 ((2 : ℂ) • 1) 1
  have hgauss0 : extGaussHyp A B C X 0 = (2 : ℂ) • B12 := by
    rw [extGaussHyp_def, hCB, hgrCB, tsum_eq_single 0]
    · simp [A, B, X, B12]
    · intro m hm; simp [zero_pow hm]
  set J : Matrix (Fin 1) (Fin 1) ℂ :=
    ∫ u in (0 : ℝ)..1,
      matrixPow (1 - (1 / 2 : ℂ) * (u : ℂ)) (-(1 : Matrix (Fin 1) (Fin 1) ℂ)) *
        NormedSpace.exp ((-(u * (1 - u) : ℂ)⁻¹) • (1 : Matrix (Fin 1) (Fin 1) ℂ))
  have hJ_int : IntervalIntegrable
      (fun u : ℝ ↦ matrixPow (1 - (1 / 2 : ℂ) * (u : ℂ)) (-(1 : Matrix (Fin 1) (Fin 1) ℂ)) *
        NormedSpace.exp ((-(u * (1 - u) : ℂ)⁻¹) • (1 : Matrix (Fin 1) (Fin 1) ℂ))) volume 0 1 := by
    simpa [extMatrixBetaIntegrand_def] using
      intervalIntegrable_pow_half_mul_beta (-(1 : Matrix (Fin 1) (Fin 1) ℂ)) 1 1 h1
  have hLHS : extRLDeriv (lam - μ) X
      (fun t ↦ matrixPow t (B' - 1) * matrixPow (1 - t) (-A) *
        extGaussHyp A B C X (x / (1 - t))) z = B12 * J := by
    rw [extRLDeriv_neg_one X _ hz0]
    have hcongr : (∫ u in (0 : ℝ)..1,
        matrixPow ((u : ℂ) * z) (B' - 1) * matrixPow (1 - (u : ℂ) * z) (-A) *
          extGaussHyp A B C X (x / (1 - (u : ℂ) * z)) *
          NormedSpace.exp ((-(u * (1 - u) : ℂ)⁻¹) • X)) = ((2 : ℂ) • B12) * J := by
      rw [intervalIntegral_matrix_mul_left _ hJ_int]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [show x / (1 - (u : ℂ) * z) = 0 by simp [x], hgauss0,
        show (u : ℂ) * z = (1 / 2 : ℂ) * (u : ℂ) by dsimp [z]; ring]
      dsimp [A, B', X, B12]; rw [sub_self, matrixPow_zero, one_mul]
      ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]; ring
    rw [hcongr, smul_mul_assoc, smul_smul]; norm_num [z]
  have hF2 : extAppellF2 A B B' C (μ • 1) X x z = (2 : ℂ) • (B12 * J) := by
    rw [extAppellF2_eq_integral A B B' C (μ • 1) h1 (Commute.one_left _)
      ((Commute.one_left _).smul_left _) (by norm_num [x, z]), hCB, hmuB',
      matrixGamma_smul_one (by norm_num), matrixGamma_smul_one (by norm_num), gamma_three,
      gamma_two, one_smul, matrixGammaInv_one, matrixGammaInv_smul_one (by norm_num), gamma_two,
      inv_one, one_smul]
    simp only [mul_one, mul_smul_comm]
    congr 1
    have hsep : (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
        matrixPow (1 - x * (u : ℂ) - z * (v : ℂ)) (-A) *
          matrixPow (u : ℂ) (B - 1) * matrixPow ((1 - u : ℝ) : ℂ) 1 *
          matrixPow (v : ℂ) (B' - 1) * matrixPow ((1 - v : ℝ) : ℂ) (1 - 1) *
          NormedSpace.exp ((-(u * (1 - u) : ℂ)⁻¹ - (v * (1 - v) : ℂ)⁻¹) • 1)) =
        ∫ u in (0 : ℝ)..1, extMatrixBetaIntegrand 1 ((2 : ℂ) • 1) 1 u * J := by
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [intervalIntegral_matrix_mul_left _ hJ_int]
      refine intervalIntegral.integral_congr fun v _ ↦ ?_
      rw [extMatrixBetaIntegrand_def,
        show (2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) - 1 = 1 by rw [smul_one_sub_one]; norm_num]
      dsimp [A, B, B', x, z]
      simp only [sub_self, matrixPow_zero, zero_mul, mul_one, one_mul, exp_smul_one_eq,
        sub_eq_add_neg, Complex.exp_add]
      ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]; ring
    rw [hsep, ← intervalIntegral_matrix_mul_right J
      (h1.intervalIntegrable_extMatrixBetaIntegrand 1 ((2 : ℂ) • 1)), ← extMatrixBeta_def]
  have hRHS : ((Complex.Gamma (μ - lam))⁻¹ • matrixPow z (B' + (μ - lam - 1) • 1)) *
      extAppellF2 A B B' C (μ • 1) X x z * gammaRatio C B = (2 : ℂ) • (B12 * J) := by
    rw [hF2, hgrCB, show μ - lam = 1 by norm_num [lam, μ], Complex.Gamma_one, inv_one, one_smul,
      sub_self, zero_smul, add_zero, show B' = (1 : ℂ) • 1 from (one_smul _ _).symm,
      matrixPow_smul_one_of_ne_zero hz0, Complex.cpow_one]
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul]; norm_num [z]
  have hB12_pos : 0 < (B12 0 0).re ∧ (B12 0 0).im = 0 := by
    dsimp only [B12]; rw [extMatrixBeta_def]
    refine fin1_integral_pos_real (h1.intervalIntegrable_extMatrixBetaIntegrand 1 ((2 : ℂ) • 1))
      (g := fun u ↦ (1 - u) * Real.exp (-(u * (1 - u))⁻¹)) (fun u hu ↦ ?_)
      (fun u hu ↦ mul_pos (sub_pos.mpr hu.2) (Real.exp_pos _))
    have hcr : (-(u * (1 - u) : ℂ)⁻¹) = ((-(u * (1 - u))⁻¹ : ℝ) : ℂ) := by simp
    have h1u : ((1 - u : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hu.2).ne'
    rw [extMatrixBetaIntegrand_def, sub_self, matrixPow_zero, one_mul,
      show (2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) - 1 = (1 : ℂ) • 1 by
        rw [smul_one_sub_one]; norm_num,
      matrixPow_smul_one_of_ne_zero h1u, Complex.cpow_one, hcr, exp_smul_one_eq,
      ← Complex.ofReal_exp]
    simp [Matrix.mul_apply]
  have hJ_pos : 0 < (J 0 0).re ∧ (J 0 0).im = 0 := by
    dsimp only [J]
    refine fin1_integral_pos_real hJ_int
      (g := fun u ↦ (1 - u / 2)⁻¹ * Real.exp (-(u * (1 - u))⁻¹)) (fun u hu ↦ ?_)
      (fun u hu ↦ mul_pos (inv_pos.mpr (by linarith [hu.2])) (Real.exp_pos _))
    have hcr : (-(u * (1 - u) : ℂ)⁻¹) = ((-(u * (1 - u))⁻¹ : ℝ) : ℂ) := by simp
    have hrr : (1 - (1 / 2 : ℂ) * (u : ℂ)) = ((1 - u / 2 : ℝ) : ℂ) := by
      simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_ofNat]
      ring
    have hr_ne : ((1 - u / 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by linarith [hu.2] : (0 : ℝ) < 1 - u / 2).ne'
    rw [hrr, hcr, show -(1 : Matrix (Fin 1) (Fin 1) ℂ) = (-1 : ℂ) • 1 by simp,
      matrixPow_smul_one_of_ne_zero hr_ne, Complex.cpow_neg_one, exp_smul_one_eq,
      ← Complex.ofReal_exp, ← Complex.ofReal_inv]
    simp [Matrix.mul_apply]
  have hprod_pos : 0 < ((B12 * J) 0 0).re := by
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Complex.mul_re, hB12_pos.2, hJ_pos.2, mul_zero,
      sub_zero]
    exact mul_pos hB12_pos.1 hJ_pos.1
  rw [hLHS, hRHS]; intro heq
  have h00 := congrArg (fun N : Matrix (Fin 1) (Fin 1) ℂ ↦ (N 0 0).re) heq
  simp only [Matrix.smul_apply, smul_eq_mul, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    zero_mul, sub_zero] at h00
  linarith

/-- **Counterexample to Theorem 5.1 under only `‖z‖ < ‖1 - t‖`:** on `1 × 1`
matrices with `A = B = X = 1`, `lam = 1`, `μ = 2`, `z = 0`, and `t = 2`, we have `‖z‖ = 0 < 1 =
‖1 - t‖`, yet the LHS series diverges (`k`-th term is `2^k • c₀` with `c₀ ≠ 0`) and its `tsum`
disagrees with the nonzero RHS. -/
theorem counterexample_thm_5_1_divergence :
    let A : Matrix (Fin 1) (Fin 1) ℂ := 1
    let B : Matrix (Fin 1) (Fin 1) ℂ := 1
    let X : Matrix (Fin 1) (Fin 1) ℂ := 1
    let lam : ℂ := 1
    let μ : ℂ := 2
    let z : ℂ := 0
    let t : ℂ := 2
    IsPositiveStable A ∧ IsPositiveStable B ∧ IsPositiveStable X ∧
      0 < lam.re ∧ lam.re < μ.re ∧ ‖z‖ < ‖1 - t‖ ∧
      ¬ Summable (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹ * t ^ k) •
          (matrixPochhammer A k * extGaussHyp (A + (k : ℂ) • 1) B (B + (μ - lam) • 1) X z)) ∧
      (∑' k : ℕ, ((k.factorial : ℂ)⁻¹ * t ^ k) •
          (matrixPochhammer A k * extGaussHyp (A + (k : ℂ) • 1) B (B + (μ - lam) • 1) X z)) ≠
        matrixPow (1 - t) (-A) * extGaussHyp A B (B + (μ - lam) • 1) X (z / (1 - t)) := by
  intro A B X lam μ z t
  have h1 : IsPositiveStable (1 : Matrix (Fin 1) (Fin 1) ℂ) := isPositiveStable_one
  have hB1 : B + (μ - lam) • (1 : Matrix (Fin 1) (Fin 1) ℂ) = (2 : ℂ) • 1 := by
    dsimp [B, lam, μ]; rw [one_add_smul_one]; norm_num
  set c₀ : Matrix (Fin 1) (Fin 1) ℂ := extMatrixBeta 1 1 1
  have hc₀_pos : 0 < (c₀ 0 0).re := by
    dsimp only [c₀]; rw [extMatrixBeta_def]
    exact (fin1_integral_pos_real (h1.intervalIntegrable_extMatrixBetaIntegrand 1 1)
      (g := fun u ↦ Real.exp (-(u * (1 - u))⁻¹))
      (fun u _ ↦ by
        have hcr : (-(u * (1 - u) : ℂ)⁻¹) = ((-(u * (1 - u))⁻¹ : ℝ) : ℂ) := by simp
        simp only [extMatrixBetaIntegrand_def, sub_self, matrixPow_zero, one_mul, hcr,
          exp_smul_one_eq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
          ← Complex.ofReal_exp])
      (fun _ _ ↦ Real.exp_pos _)).1
  have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ by rw [h0] at hc₀_pos; simp at hc₀_pos
  have hpoch1 : ∀ k : ℕ, matrixPochhammer (1 : Matrix (Fin 1) (Fin 1) ℂ) k =
      (k.factorial : ℂ) • 1 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [matrixPochhammer_succ_right, ih, smul_mul_assoc, one_mul, Nat.factorial_succ,
        Nat.cast_mul, one_add_smul_one, smul_smul]; congr 1; push_cast; ring
  have hgauss0 : ∀ M : Matrix (Fin 1) (Fin 1) ℂ,
      extGaussHyp M B (B + (μ - lam) • 1) X 0 = c₀ := fun M ↦ by
    rw [hB1, extGaussHyp_def, gammaRatio_two_one, mul_one, tsum_eq_single 0]
    · simp [B, X, show (2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) - 1 = 1 by
        rw [smul_one_sub_one]; norm_num, c₀]
    · intro m hm; simp [zero_pow hm]
  have hnot_sum : ¬ Summable (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹ * t ^ k) •
      (matrixPochhammer A k * extGaussHyp (A + (k : ℂ) • 1) B (B + (μ - lam) • 1) X z)) := by
    have hterm : ∀ k : ℕ, ((k.factorial : ℂ)⁻¹ * t ^ k) •
        (matrixPochhammer A k * extGaussHyp (A + (k : ℂ) • 1) B (B + (μ - lam) • 1) X z) =
        (t ^ k) • c₀ := fun k ↦ by
      rw [hgauss0, hpoch1 k, smul_mul_assoc, one_mul, smul_smul]; congr 1
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
    simp_rw [hterm]; intro hsum
    have hlim := hsum.tendsto_atTop_zero.norm; rw [norm_zero] at hlim
    obtain ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds (norm_pos_iff.mpr hc₀_ne))).exists
    rw [norm_smul, norm_pow] at hk
    have hle : ‖c₀‖ ≤ ‖t‖ ^ k * ‖c₀‖ :=
      le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by norm_num [t]))
    linarith
  refine ⟨h1, h1, h1, by norm_num [lam], by norm_num [lam, μ],
    by rw [show (1 : ℂ) - t = -1 by norm_num [t]]; norm_num [z], hnot_sum, ?_⟩
  rw [tsum_eq_zero_of_not_summable hnot_sum, show z / (1 - t) = 0 by simp [z], hgauss0,
    show -A = (-1 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) by simp [A],
    matrixPow_smul_one, smul_mul_assoc, one_mul]
  exact (smul_ne_zero (Complex.exp_ne_zero _) hc₀_ne).symm

/-- **Counterexample to Theorem 5.2 without `Commute A X`:** on `2 × 2` matrices
with `A = diag(1, 2)`, `B = B' = 1`, `X = !![1, 1; 0, 1]`, `lam = 1`, `μ = 2`, `z = 1/2`, and
`t = 0`, all literal hypotheses of Theorem 5.2 hold, yet at `t = 0` the LHS has `gammaRatio` on
the right while the RHS has `gammaRatio` on the left, yielding `(LHS) 0 1 = 2 * (RHS) 0 1 ≠ 0`. -/
theorem counterexample_thm_5_2_noncommuting :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 2]
    let B : Matrix (Fin 2) (Fin 2) ℂ := 1
    let B' : Matrix (Fin 2) (Fin 2) ℂ := 1
    let X : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, 1]
    let lam : ℂ := 1
    let μ : ℂ := 2
    let z : ℂ := 1 / 2
    let t : ℂ := 0
    IsPositiveStable A ∧ IsPositiveStable B ∧ IsPositiveStable B' ∧ IsPositiveStable X ∧
      0 < lam.re ∧ lam.re < μ.re ∧ ‖t‖ < (1 + ‖z‖)⁻¹ ∧
      (∑' k : ℕ, ((k.factorial : ℂ)⁻¹ * t ^ k) •
          (matrixPochhammer B' k *
            extGaussHyp (B - (k : ℂ) • 1) A (A + (μ - lam) • 1) X z)) ≠
        matrixPow (1 - t) (-B') *
          extAppellF1 A B B' (A + (μ - lam) • 1) X z (-(z * t) / (1 - t)) := by
  intro A B B' X lam μ z t
  have hX : IsPositiveStable X := isPositiveStable_upperTri2 (by norm_num) 1
  refine ⟨isPositiveStable_diag2 (by norm_num) (by norm_num), isPositiveStable_one,
    isPositiveStable_one, hX, by norm_num [lam], by norm_num [lam, μ], by norm_num [t, z], ?_⟩
  have hmu_lam : μ - lam = 1 := by norm_num [lam, μ]
  have hA1 : A + (μ - lam) • (1 : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal ![2, 3] := by
    rw [hmu_lam, one_smul]; ext i j; fin_cases i <;> fin_cases j <;> simp [A] <;> norm_num
  have hA1_sub : A + (μ - lam) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A = 1 := by
    rw [hmu_lam, one_smul, add_sub_cancel_left]
  set M : Matrix (Fin 2) (Fin 2) ℂ :=
    ∫ u in (0 : ℝ)..1,
      matrixPow (1 - (1 / 2 : ℂ) * (u : ℂ)) (-(1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        extMatrixBetaIntegrand A 1 X u
  have hM01_neg : (M 0 1).re < 0 := integral_diag_upperTri_entry01_re_neg
  have hz1 : ‖z‖ < 1 := by norm_num [z]
  have hLHS : (∑' k : ℕ, ((k.factorial : ℂ)⁻¹ * t ^ k) •
      (matrixPochhammer B' k * extGaussHyp (B - (k : ℂ) • 1) A (A + (μ - lam) • 1) X z)) =
      M * Matrix.diagonal ![1, 2] := by
    rw [tsum_eq_single 0]
    · simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one, one_smul,
        matrixPochhammer_zero, one_mul, Nat.cast_zero, zero_smul, sub_zero]
      rw [extGaussHyp_eq_integral B A (A + (μ - lam) • 1) hX hz1, hA1_sub, hA1,
        gammaRatio_diag23_diag12]
    · intro k hk; simp [t, zero_pow hk]
  have hRHS : matrixPow (1 - t) (-B') *
      extAppellF1 A B B' (A + (μ - lam) • 1) X z (-(z * t) / (1 - t)) =
      Matrix.diagonal ![1, 2] * M := by
    simp only [t, sub_zero, matrixPow_one_left, one_mul, mul_zero, neg_zero, zero_div]
    rw [extAppellF1_eq_integral A B B' (A + (μ - lam) • 1) hX hz1 (by norm_num), hA1_sub, hA1,
      gammaRatio_diag23_diag12]
    congr 1; refine intervalIntegral.integral_congr fun u _ ↦ ?_
    simp only [zero_mul, sub_zero, matrixPow_one_left, mul_one]
    exact (commute_matrixPow_right (Commute.one_right _).neg_right _).eq
  rw [hLHS, hRHS]; intro heq
  have h01 := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ ↦ (N 0 1).re) heq
  have hLHS_01 : ((M * Matrix.diagonal ![(1 : ℂ), 2]) 0 1).re = 2 * (M 0 1).re := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue, zero_ne_one, ↓reduceIte, mul_zero, zero_add]
    simp [Complex.mul_re]; ring
  have hRHS_01 : ((Matrix.diagonal ![(1 : ℂ), 2] * M) 0 1).re = (M 0 1).re := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.cons_val_zero,
      Fin.isValue, zero_ne_one, ↓reduceIte, zero_mul, add_zero, one_mul]
  rw [hLHS_01, hRHS_01] at h01; linarith

/-- **Non-vacuity witness on non-diagonal `2 × 2` Jordan blocks:** exhibits concrete non-diagonal,
non-scalar upper-triangular Jordan-block matrices and complex parameters jointly satisfying all
positive-stability, pairwise commutation, non-diagonality, and analytic-domain hypotheses of
Theorems 3.1–3.3, 4.1–4.5, and 5.1–5.2. -/
theorem nonvacuity_nondiagonal_2x2 :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![2, 1; 0, 2]
    let B : Matrix (Fin 2) (Fin 2) ℂ := !![3, 1; 0, 3]
    let B' : Matrix (Fin 2) (Fin 2) ℂ := !![2, 3; 0, 2]
    let B'' : Matrix (Fin 2) (Fin 2) ℂ := !![1, 2; 0, 1]
    let C : Matrix (Fin 2) (Fin 2) ℂ := !![5, 1; 0, 5]
    let C' : Matrix (Fin 2) (Fin 2) ℂ := !![4, 1; 0, 4]
    let X : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, 1]
    let lam : ℂ := 1
    let μ : ℂ := 2
    let a : ℂ := 1
    let b : ℂ := 1
    let c : ℂ := 1
    let x : ℂ := 1 / 4
    let z : ℂ := 1 / 4
    let w : ℂ := 1 / 4
    let v : ℂ := 1 / 4
    let t : ℂ := 1 / 4
    IsPositiveStable A ∧ IsPositiveStable B ∧ IsPositiveStable B' ∧ IsPositiveStable B'' ∧
      IsPositiveStable C ∧ IsPositiveStable C' ∧ IsPositiveStable (C - A) ∧
      IsPositiveStable (C - B) ∧ IsPositiveStable (C' - B') ∧ IsPositiveStable X ∧
      Commute A B ∧ Commute A B' ∧ Commute A B'' ∧ Commute A C ∧ Commute A C' ∧ Commute A X ∧
      Commute B B' ∧ Commute B B'' ∧ Commute B C ∧ Commute B C' ∧ Commute B X ∧
      Commute B' B'' ∧ Commute B' C ∧ Commute B' C' ∧ Commute B' X ∧
      Commute B'' C ∧ Commute B'' C' ∧ Commute B'' X ∧
      Commute C C' ∧ Commute C X ∧ Commute C' X ∧
      A 0 1 ≠ 0 ∧ X 0 1 ≠ 0 ∧
      0 < lam.re ∧ lam.re < μ.re ∧ z ≠ 0 ∧
      ‖z‖ + ‖w‖ < 1 ∧ ‖x‖ + ‖z‖ < 1 ∧ ‖z‖ + ‖t‖ < 1 ∧ ‖t‖ < (1 + ‖z‖)⁻¹ ∧
      ‖a * z‖ < 1 ∧ ‖b * z‖ < 1 ∧ ‖c * z‖ < 1 ∧ ‖v‖ < 1 := by
  intro A B B' B'' C C' X lam μ a b c x z w v t
  have hCA : C - A = !![3, 0; 0, 3] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [C, A] <;> norm_num
  have hCB : C - B = !![2, 0; 0, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [C, B] <;> norm_num
  have hC'B' : C' - B' = !![2, -2; 0, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [C', B'] <;> norm_num
  refine ⟨isPositiveStable_upperTri2 (by norm_num) 1, isPositiveStable_upperTri2 (by norm_num) 1,
    isPositiveStable_upperTri2 (by norm_num) 3, isPositiveStable_upperTri2 (by norm_num) 2,
    isPositiveStable_upperTri2 (by norm_num) 1, isPositiveStable_upperTri2 (by norm_num) 1,
    hCA ▸ isPositiveStable_upperTri2 (by norm_num) 0,
    hCB ▸ isPositiveStable_upperTri2 (by norm_num) 0,
    hC'B' ▸ isPositiveStable_upperTri2 (by norm_num) (-2),
    isPositiveStable_upperTri2 (by norm_num) 1,
    commute_upperTri2 _ _ _ _, commute_upperTri2 _ _ _ _, commute_upperTri2 _ _ _ _,
    commute_upperTri2 _ _ _ _, commute_upperTri2 _ _ _ _, commute_upperTri2 _ _ _ _,
    commute_upperTri2 _ _ _ _, commute_upperTri2 _ _ _ _, commute_upperTri2 _ _ _ _,
    commute_upperTri2 _ _ _ _, commute_upperTri2 _ _ _ _,
    commute_upperTri2 _ _ _ _, commute_upperTri2 _ _ _ _, commute_upperTri2 _ _ _ _,
    commute_upperTri2 _ _ _ _, commute_upperTri2 _ _ _ _, commute_upperTri2 _ _ _ _,
    commute_upperTri2 _ _ _ _, commute_upperTri2 _ _ _ _, commute_upperTri2 _ _ _ _,
    commute_upperTri2 _ _ _ _, by simp [A], by simp [X],
    by norm_num [lam], by norm_num [lam, μ], by norm_num [z],
    by norm_num [z, w], by norm_num [x, z], by norm_num [z, t], by norm_num [t, z],
    by norm_num [a, z], by norm_num [b, z], by norm_num [c, z], by norm_num [v]⟩

end Counterexamples

end Papers.arxiv_2011_00772
