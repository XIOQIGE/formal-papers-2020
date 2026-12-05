module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Kamm, Stefano Pagliarani, Andrea
   Pascucci, "On the Stochastic Magnus Expansion and Its Application to SPDEs",
   arXiv:2001.01098v5 (2022-05-19), https://arxiv.org/abs/2001.01098, DOI:
   https://doi.org/10.1007/s10915-021-01633-6. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2001_01098.ParametricFlowRegularity

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import PaperLib.Probability.StochasticCalculus.MultiIto
import Mathlib.Data.NNRat.Encodable
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2001_01098.MaximalInequalities
import TauCeti.Probability.Process.StochasticInterval

/-!
# Strong Existence for the Complex-Parameter Linear Matrix SDE

Establishes strong existence (`paramFlow_isParamLinearSDESolution`) on `[0, T]` for the
complex-parameter linear matrix Itô SDE `\label{eq:SDE_linear_eps}` in Kamm, Pagliarani, and
Pascucci (`arXiv:2001.01098v5`), together with shared matrix, time-integral, and stochastic-integral
helpers used in `Papers.arxiv_2001_01098.ParametricFlowUniqueness`.

## Main declarations

- `Papers.arxiv_2001_01098.paramFlow_isParamLinearSDESolution`
- Shared helpers: `isFiniteMeasure_nnvolume_Ioc`,
  `isFiniteMeasure_nnvolume_Iic`, `frobNorm_mul_le`, `frobNorm_re_le`, `frobNorm_im_le`,
  `isStronglyPredictable_ite_le_const`, `isStronglyPredictable_ite_le_stopping`,
  `matTimeIntegral_sub`, `frobNorm_sq_matTimeIntegral_le`, `multiLocalItoIntegral_sub_indist`,
  `multiLocalItoIntegral_congr_indist`, `locallyBrownianIntegrable_paramDiff_clm`.

## Source correspondence

- `magnus_final.tex` (`arXiv:2001.01098v5`, Lemma 2.10
  `\label{lem:preliminary}` strong existence, lines 1733–1735 and 1798–1806).
-/

public section

noncomputable section

namespace Papers.arxiv_2001_01098

open Filter Matrix MeasureTheory NormedSpace ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology Matrix.Norms.L2Operator

/-! ### 1. Matrix, Time-Integral, and Stochastic-Integral Helpers -/

private lemma nnvolume_restrict_Iic_eq_Ioc (t : ℝ≥0) :
    nnvolume.restrict (Iic t) = nnvolume.restrict (Ioc 0 t) := by
  rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl

/-- `nnvolume` restricted to `Ioc 0 t` is a finite measure. -/
theorem isFiniteMeasure_nnvolume_Ioc (t : ℝ≥0) :
    IsFiniteMeasure (nnvolume.restrict (Ioc 0 t)) :=
  ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩

/-- `nnvolume` restricted to `Iic t` is a finite measure. -/
theorem isFiniteMeasure_nnvolume_Iic (t : ℝ≥0) :
    IsFiniteMeasure (nnvolume.restrict (Iic t)) :=
  ⟨by rw [Measure.restrict_apply_univ, nnvolume_Iic]; exact ENNReal.coe_lt_top⟩

/-- Submultiplicativity of the Frobenius norm on square matrices. -/
theorem frobNorm_mul_le {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (M N : Matrix (Fin d) (Fin d) 𝕜) :
    Matrix.matrixFrobNorm (M * N) ≤ Matrix.matrixFrobNorm M * Matrix.matrixFrobNorm N :=
  (Matrix.matrixFrobNorm_mul_le_l2_opNorm_mul M N).trans
    (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_le_matrixFrobNorm M)
      (Matrix.matrixFrobNorm_nonneg N))

/-- Triangle inequality in Frobenius norm for matrix subtraction. -/
theorem frobNorm_sub_le {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    (M N : Matrix (Fin d) (Fin d) 𝕜) :
    Matrix.matrixFrobNorm (M - N) ≤ Matrix.matrixFrobNorm M + Matrix.matrixFrobNorm N := by
  rw [sub_eq_add_neg]
  exact (Matrix.matrixFrobNorm_add_le M (-N)).trans_eq (by rw [Matrix.matrixFrobNorm_neg])

/-- Frobenius norm of the entrywise real part is bounded by the matrix Frobenius norm. -/
theorem frobNorm_re_le {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    Matrix.matrixFrobNorm (M.map Complex.re) ≤ Matrix.matrixFrobNorm M :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
    pow_le_pow_left₀ (norm_nonneg _) (by simpa using Complex.abs_re_le_norm (M i j)) 2)

/-- Frobenius norm of the entrywise imaginary part is bounded by the matrix Frobenius norm. -/
theorem frobNorm_im_le {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    Matrix.matrixFrobNorm (M.map Complex.im) ≤ Matrix.matrixFrobNorm M :=
  Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
    pow_le_pow_left₀ (norm_nonneg _) (by simpa using Complex.abs_im_le_norm (M i j)) 2)

private lemma frobNorm_sq_eq_re_add_im {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    Matrix.matrixFrobNorm M ^ 2 =
      Matrix.matrixFrobNorm (M.map Complex.re) ^ 2 +
        Matrix.matrixFrobNorm (M.map Complex.im) ^ 2 := by
  rw [Matrix.matrixFrobNorm_sq, Matrix.matrixFrobNorm_sq, Matrix.matrixFrobNorm_sq,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.map_apply, Real.norm_eq_abs, sq_abs]
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

private lemma frobNorm_le_re_add_im {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    Matrix.matrixFrobNorm M ≤
      Matrix.matrixFrobNorm (M.map Complex.re) + Matrix.matrixFrobNorm (M.map Complex.im) := by
  have h0 := Matrix.matrixFrobNorm_nonneg M
  have hr := Matrix.matrixFrobNorm_nonneg (M.map Complex.re)
  have hi := Matrix.matrixFrobNorm_nonneg (M.map Complex.im)
  have hsq : Matrix.matrixFrobNorm M ^ 2 ≤
      (Matrix.matrixFrobNorm (M.map Complex.re) +
        Matrix.matrixFrobNorm (M.map Complex.im)) ^ 2 := by
    rw [frobNorm_sq_eq_re_add_im]; nlinarith
  nlinarith

private lemma measurableSet_predictable_Iic_univ {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) :
    MeasurableSet[ℱ.predictable] ((Iic T : Set ℝ≥0) ×ˢ (Set.univ : Set Ω)) := by
  have heq : ((Iic T : Set ℝ≥0) ×ˢ (Set.univ : Set Ω)) =
      ({(0 : ℝ≥0)} ×ˢ Set.univ) ∪ (Ioc 0 T ×ˢ Set.univ) := by
    ext ⟨s, ω⟩; simp only [mem_prod, mem_Iic, mem_univ, and_true, mem_union, mem_singleton_iff,
      mem_Ioc]
    exact ⟨fun hs ↦ (eq_or_lt_of_le (zero_le : 0 ≤ s)).imp (·.symm) fun h0 ↦ ⟨h0, hs⟩,
      fun h ↦ h.elim (fun h0 ↦ h0 ▸ (zero_le : 0 ≤ T)) (fun h1 ↦ h1.2)⟩
  rw [heq]
  exact (measurableSet_predictable_singleton_bot_prod (𝓕 := ℱ) MeasurableSet.univ).union
    (measurableSet_predictable_Ioc_prod (𝓕 := ℱ) 0 T MeasurableSet.univ)

/-- Truncating a strongly predictable process at a deterministic time `T` preserves
predictability. -/
theorem isStronglyPredictable_ite_le_const {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (T : ℝ≥0) {f : ℝ≥0 → Ω → ℝ}
    (hf : IsStronglyPredictable ℱ f) :
    IsStronglyPredictable ℱ (fun s ω ↦ if s ≤ T then f s ω else 0) := by
  have heq : Function.uncurry (fun s ω ↦ if s ≤ T then f s ω else 0) =
      ((Iic T : Set ℝ≥0) ×ˢ (Set.univ : Set Ω)).indicator (Function.uncurry f) := by
    ext ⟨s, ω⟩; by_cases hs : s ≤ T <;> simp [Function.uncurry, hs]
  change StronglyMeasurable[ℱ.predictable] _
  rw [heq]
  exact hf.indicator (measurableSet_predictable_Iic_univ ℱ T)

/-- Truncating a strongly predictable process at an `ℱ`-stopping time `τ` preserves
predictability. -/
theorem isStronglyPredictable_ite_le_stopping {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    {f : ℝ≥0 → Ω → ℝ} (hf : IsStronglyPredictable ℱ f) :
    IsStronglyPredictable ℱ (fun s ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then f s ω else 0) :=
  hf.ite_le hτ

private lemma matTimeIntegral_sum {𝕜 ι : Type*} [RCLike 𝕜] {d : ℕ} (S : Finset ι)
    (F : ι → ℝ≥0 → Matrix (Fin d) (Fin d) 𝕜) (t : ℝ≥0)
    (hF : ∀ p ∈ S, ∀ a b, IntegrableOn (fun s ↦ F p s a b) (Iic t) nnvolume) :
    ∑ p ∈ S, matTimeIntegral (F p) t = matTimeIntegral (fun s ↦ ∑ p ∈ S, F p s) t := by
  classical
  induction S using Finset.induction_on with
  | empty => ext a b; simp
  | insert p S hp ih =>
    rw [Finset.sum_insert hp, ih (fun q hq ↦ hF q (Finset.mem_insert_of_mem hq))]
    have hsum_int : ∀ a b, IntegrableOn (fun s ↦ (∑ q ∈ S, F q s) a b) (Iic t) nnvolume := by
      intro a b
      have h1 : (fun s ↦ (∑ q ∈ S, F q s) a b) = fun s ↦ ∑ q ∈ S, F q s a b := by
        ext s; simp [Matrix.sum_apply]
      rw [h1]
      exact integrable_finsetSum S fun q hq ↦ hF q (Finset.mem_insert_of_mem hq) a b
    rw [← matTimeIntegral_add (hF p (Finset.mem_insert_self p S)) hsum_int]
    exact matTimeIntegral_congr_ae (.of_forall fun s ↦
      (Finset.sum_insert (f := fun q ↦ F q s) hp).symm)

/-- Subtraction of integrable matrix paths commutes with `matTimeIntegral`. -/
theorem matTimeIntegral_sub {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {M₁ M₂ : ℝ≥0 → Matrix (Fin d) (Fin d) 𝕜} {t : ℝ≥0}
    (h₁ : ∀ a b, IntegrableOn (fun s ↦ M₁ s a b) (Iic t) nnvolume)
    (h₂ : ∀ a b, IntegrableOn (fun s ↦ M₂ s a b) (Iic t) nnvolume) :
    matTimeIntegral (fun s ↦ M₁ s - M₂ s) t = matTimeIntegral M₁ t - matTimeIntegral M₂ t := by
  ext a b
  simp only [matTimeIntegral_apply, Matrix.sub_apply]
  exact integral_sub (h₁ a b) (h₂ a b)

/-- Cauchy-Schwarz inequality in Frobenius norm for `matTimeIntegral`. -/
theorem frobNorm_sq_matTimeIntegral_le {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {M : ℝ≥0 → Matrix (Fin d) (Fin d) 𝕜} {t : ℝ≥0}
    (hM : ∀ a b, IntegrableOn (fun s ↦ ‖M s a b‖ ^ 2) (Ioc 0 t) nnvolume)
    (hM_aem : ∀ a b, AEStronglyMeasurable (fun s ↦ M s a b) (nnvolume.restrict (Ioc 0 t))) :
    Matrix.matrixFrobNorm (matTimeIntegral M t) ^ 2 ≤
      (t : ℝ) * ∫ s in Ioc 0 t, Matrix.matrixFrobNorm (M s) ^ 2 ∂nnvolume := by
  have := isFiniteMeasure_nnvolume_Ioc t
  have hcs (a b : Fin d) :
      ‖∫ s in Ioc 0 t, M s a b ∂nnvolume‖ ^ 2 ≤
        (t : ℝ) * ∫ s in Ioc 0 t, ‖M s a b‖ ^ 2 ∂nnvolume := by
    have hnorm : ‖∫ s in Ioc 0 t, M s a b ∂nnvolume‖ ≤ ∫ s in Ioc 0 t, ‖M s a b‖ ∂nnvolume :=
      norm_integral_le_integral_norm _
    have h1 : MemLp (fun _ : ℝ≥0 ↦ (1 : ℝ)) (ENNReal.ofReal 2) (nnvolume.restrict (Ioc 0 t)) :=
      by simpa using (memLp_const (1 : ℝ) : MemLp (fun _ : ℝ≥0 ↦ (1 : ℝ)) 2 _)
    have h2 : MemLp (fun s : ℝ≥0 ↦ ‖M s a b‖) (ENNReal.ofReal 2) (nnvolume.restrict (Ioc 0 t)) :=
      by simpa using (memLp_two_iff_integrable_sq (hM_aem a b).norm).mpr (hM a b)
    have hholder := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two h1 h2
    have h1_int : ∫ _ in Ioc 0 t, (1 : ℝ) ^ (2 : ℝ) ∂nnvolume = (t : ℝ) := by
      simp [Measure.real, nnvolume_Ioc]
    have h2_int : ∫ s in Ioc 0 t, ‖M s a b‖ ^ (2 : ℝ) ∂nnvolume =
        ∫ s in Ioc 0 t, ‖M s a b‖ ^ 2 ∂nnvolume :=
      integral_congr_ae (.of_forall fun s ↦ Real.rpow_two _)
    have h_lhs : ∫ s in Ioc 0 t, ‖M s a b‖ ∂nnvolume ≤
        (t : ℝ) ^ (1 / 2 : ℝ) * (∫ s in Ioc 0 t, ‖M s a b‖ ^ 2 ∂nnvolume) ^ (1 / 2 : ℝ) := by
      have h3 := hholder
      simp only [norm_one, one_mul, Real.norm_of_nonneg (norm_nonneg _)] at h3
      rwa [h1_int, h2_int] at h3
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (hnorm.trans h_lhs) 2
    have hrhs_sq :
        ((t : ℝ) ^ (1 / 2 : ℝ) * (∫ s in Ioc 0 t, ‖M s a b‖ ^ 2 ∂nnvolume) ^ (1 / 2 : ℝ)) ^ 2 =
          (t : ℝ) * ∫ s in Ioc 0 t, ‖M s a b‖ ^ 2 ∂nnvolume := by
      rw [mul_pow, ← Real.rpow_natCast ((t : ℝ) ^ _), ← Real.rpow_mul t.coe_nonneg,
        ← Real.rpow_natCast ((∫ s in Ioc 0 t, ‖M s a b‖ ^ 2 ∂nnvolume) ^ _),
        ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
      norm_num
    exact hsq.trans_eq hrhs_sq
  rw [Matrix.matrixFrobNorm_sq]
  calc ∑ a : Fin d, ∑ b : Fin d, ‖matTimeIntegral M t a b‖ ^ 2
      = ∑ a : Fin d, ∑ b : Fin d, ‖∫ s in Ioc 0 t, M s a b ∂nnvolume‖ ^ 2 := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [matTimeIntegral_apply, nnvolume_restrict_Iic_eq_Ioc]
    _ ≤ ∑ a : Fin d, ∑ b : Fin d, (t : ℝ) * ∫ s in Ioc 0 t, ‖M s a b‖ ^ 2 ∂nnvolume :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hcs a b
    _ = (t : ℝ) * ∫ s in Ioc 0 t, (∑ a : Fin d, ∑ b : Fin d, ‖M s a b‖ ^ 2) ∂nnvolume := by
          simp_rw [← Finset.mul_sum]
          rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hM a b]
          congr 1
          exact Finset.sum_congr rfl fun a _ ↦ (integral_finsetSum _ fun b _ ↦ hM a b).symm
    _ = (t : ℝ) * ∫ s in Ioc 0 t, Matrix.matrixFrobNorm (M s) ^ 2 ∂nnvolume := by
          congr 1; exact integral_congr_ae (.of_forall fun s ↦ (Matrix.matrixFrobNorm_sq _).symm)

private lemma frobNorm_matTimeIntegral_le_mul_sup {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}
    {M : ℝ≥0 → Matrix (Fin d) (Fin d) 𝕜} {t : ℝ≥0} {C : ℝ} (hC : 0 ≤ C)
    (hM_aem : ∀ a b, AEStronglyMeasurable (fun s ↦ M s a b) (nnvolume.restrict (Ioc 0 t)))
    (hM_bd : ∀ᵐ s ∂(nnvolume.restrict (Ioc 0 t)), Matrix.matrixFrobNorm (M s) ≤ C) :
    Matrix.matrixFrobNorm (matTimeIntegral M t) ≤ (t : ℝ) * C := by
  have := isFiniteMeasure_nnvolume_Ioc t
  have hM_sq (a b : Fin d) : IntegrableOn (fun s ↦ ‖M s a b‖ ^ 2) (Ioc 0 t) nnvolume := by
    refine (integrable_const (C ^ 2)).mono' ((hM_aem a b).norm.pow 2) (hM_bd.mono fun s hs ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hab : ‖M s a b‖ ≤ C :=
      ((Matrix.norm_apply_le_l2_opNorm (M s) a b).trans
        (Matrix.l2_opNorm_le_matrixFrobNorm _)).trans hs
    exact pow_le_pow_left₀ (norm_nonneg _) hab 2
  have hsq := frobNorm_sq_matTimeIntegral_le hM_sq hM_aem
  have hint_le : ∫ s in Ioc 0 t, Matrix.matrixFrobNorm (M s) ^ 2 ∂nnvolume ≤ (t : ℝ) * C ^ 2 := by
    have hbd2 : (fun s ↦ Matrix.matrixFrobNorm (M s) ^ 2) ≤ᵐ[nnvolume.restrict (Ioc 0 t)]
        fun _ ↦ C ^ 2 :=
      hM_bd.mono fun s hs ↦ pow_le_pow_left₀ (Matrix.matrixFrobNorm_nonneg _) hs 2
    have hint1 : IntegrableOn (fun s ↦ Matrix.matrixFrobNorm (M s) ^ 2) (Ioc 0 t) nnvolume := by
      have heq : (fun s ↦ Matrix.matrixFrobNorm (M s) ^ 2) =
          fun s ↦ ∑ a : Fin d, ∑ b : Fin d, ‖M s a b‖ ^ 2 :=
        funext fun s ↦ Matrix.matrixFrobNorm_sq (M s)
      rw [heq]
      exact integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hM_sq a b
    exact (integral_mono_ae hint1 (integrable_const _) hbd2).trans_eq (by
      simp [Measure.real, nnvolume_Ioc])
  have hsq2 : Matrix.matrixFrobNorm (matTimeIntegral M t) ^ 2 ≤ ((t : ℝ) * C) ^ 2 :=
    hsq.trans ((mul_le_mul_of_nonneg_left hint_le t.coe_nonneg).trans_eq (by ring))
  nlinarith [Matrix.matrixFrobNorm_nonneg (matTimeIntegral M t), mul_nonneg t.coe_nonneg hC]

private lemma indepMultiIto_sum_const_mul_indist {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (S : Finset ι) (c : ι → ℝ) (H : ι → Fin q → ℝ≥0 → Ω → ℝ)
    (hH : ∀ p ∈ S, ∀ j, BrownianIntegrable ℱ P (H p j)) :
    indepMultiIto hW (fun j s ω ↦ ∑ p ∈ S, c p * H p j s ω) ≡ᵐ[P]
      fun t ω ↦ ∑ p ∈ S, c p * indepMultiIto hW (H p) t ω := by
  classical
  have hcoord (j : Fin q) :
      (hW.coord_isFilteredPreBrownianReal j).itoIntegral (fun s ω ↦ ∑ p ∈ S, c p * H p j s ω) ≡ᵐ[P]
        fun t ω ↦ ∑ p ∈ S, c p *
          (hW.coord_isFilteredPreBrownianReal j).itoIntegral (H p j) t ω := by
    have hHj : ∀ p ∈ S, BrownianIntegrable ℱ P (H p j) := fun p hp ↦ hH p hp j
    clear hH
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      rw [show (fun s ω ↦ (0 : ℝ)) = 0 from rfl]
      exact (hW.coord_isFilteredPreBrownianReal j).itoIntegral_zero_indist (hc j)
    | insert a S ha ih =>
      have hHa := hHj a (Finset.mem_insert_self a S)
      have hHS : ∀ p ∈ S, BrownianIntegrable ℱ P (H p j) :=
        fun p hp ↦ hHj p (Finset.mem_insert_of_mem hp)
      have h_bi_a : BrownianIntegrable ℱ P (fun s ω ↦ c a * H a j s ω) := by
        refine ⟨(continuous_const_mul (c a)).comp_stronglyMeasurable hHa.1, fun T ↦ ?_⟩
        exact (hHa.2 T).const_mul (c a)
      have h_bi_S : BrownianIntegrable ℱ P (fun s ω ↦ ∑ p ∈ S, c p * H p j s ω) := by
        have hpred : IsStronglyPredictable ℱ (fun s ω ↦ ∑ p ∈ S, c p * H p j s ω) := by
          let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
          have heq : Function.uncurry (fun s ω ↦ ∑ p ∈ S, c p * H p j s ω) =
              ∑ p ∈ S, fun x : ℝ≥0 × Ω ↦ c p * Function.uncurry (H p j) x := by
            ext ⟨s, ω⟩; simp [Function.uncurry]
          change StronglyMeasurable[ℱ.predictable] _
          rw [heq]
          exact Finset.stronglyMeasurable_sum S fun p hp ↦
            (continuous_const_mul (c p)).comp_stronglyMeasurable (hHS p hp).1
        refine ⟨hpred, fun T ↦ ?_⟩
        exact memLp_finsetSum S fun p hp ↦ ((hHS p hp).2 T).const_mul (c p)
      have hadd := (hW.coord_isFilteredPreBrownianReal j).itoIntegral_add_indist (hc j)
        h_bi_a h_bi_S
      have hmul := (hW.coord_isFilteredPreBrownianReal j).itoIntegral_const_mul_indist (hc j)
        hHa (c a)
      have hsum_eq : (fun s ω ↦ ∑ p ∈ insert a S, c p * H p j s ω) =
          (fun s ω ↦ c a * H a j s ω) + (fun s ω ↦ ∑ p ∈ S, c p * H p j s ω) := by
        ext s ω; simp [Finset.sum_insert ha]
      filter_upwards [hadd, hmul, ih hHS] with ω h1 h2 h3
      intro t
      rw [hsum_eq, h1 t, Pi.add_apply, Pi.add_apply, h2 t, h3 t, Finset.sum_insert ha]
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω
  intro t
  simp only [indepMultiIto_apply, hω, Finset.mul_sum]
  exact Finset.sum_comm

private lemma brownianIntegrable_of_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {H G : ℝ≥0 → Ω → ℝ}
    (hH : BrownianIntegrable ℱ P H) (hG_pred : IsStronglyPredictable ℱ G)
    (heq : ∀ S : ℝ≥0, Function.uncurry H =ᵐ[(timeMeasure S).prod P] Function.uncurry G) :
    BrownianIntegrable ℱ P G :=
  ⟨hG_pred, fun S ↦ (hH.2 S).ae_eq (by
    rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]; exact heq S)⟩

private lemma indepMultiIto_sub_indist {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {H K : Fin q → ℝ≥0 → Ω → ℝ}
    (hH : ∀ j, BrownianIntegrable ℱ P (H j)) (hK : ∀ j, BrownianIntegrable ℱ P (K j)) :
    indepMultiIto hW (fun j s ω ↦ H j s ω - K j s ω) ≡ᵐ[P]
      fun t ω ↦ indepMultiIto hW H t ω - indepMultiIto hW K t ω := by
  have hcoord (j : Fin q) :=
    (hW.coord_isFilteredPreBrownianReal j).itoIntegral_sub_indist (hc j) (hH j) (hK j)
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω t
  simp only [indepMultiIto_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show (fun s ω ↦ H j s ω - K j s ω) = H j - K j from rfl]
  exact hω j t

private lemma indepMultiIto_congr_indist {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {H K : Fin q → ℝ≥0 → Ω → ℝ}
    (hH : ∀ j, BrownianIntegrable ℱ P (H j)) (hK_pred : ∀ j, IsStronglyPredictable ℱ (K j))
    (heq : ∀ j (S : ℝ≥0), Function.uncurry (H j) =ᵐ[(timeMeasure S).prod P]
      Function.uncurry (K j)) :
    indepMultiIto hW H ≡ᵐ[P] indepMultiIto hW K := by
  have hcoord (j : Fin q) :=
    (hW.coord_isFilteredPreBrownianReal j).itoIntegral_congr_indist (hc j) (hH j) (hK_pred j)
      (heq j)
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω t
  simp only [indepMultiIto_apply]
  exact Finset.sum_congr rfl fun j _ ↦ hω j t

/-- Linearity of `multiLocalItoIntegral` under subtraction up to indistinguishability. -/
theorem multiLocalItoIntegral_sub_indist {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {H K : Fin q → ℝ≥0 → Ω → ℝ}
    (hH : ∀ j, LocallyBrownianIntegrable ℱ P (H j))
    (hK : ∀ j, LocallyBrownianIntegrable ℱ P (K j)) :
    multiLocalItoIntegral hW (fun j s ω ↦ H j s ω - K j s ω) ≡ᵐ[P]
      fun t ω ↦ multiLocalItoIntegral hW H t ω - multiLocalItoIntegral hW K t ω := by
  have hcoord (j : Fin q) :=
    (hW.coord_isFilteredPreBrownianReal j).localItoIntegral_sub_indist (hc j) (hH j) (hK j)
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω t
  simp only [multiLocalItoIntegral_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show (fun s ω ↦ H j s ω - K j s ω) = H j - K j from rfl]
  exact hω j t

/-- Congruence of `multiLocalItoIntegral` under `P`-a.s. `nnvolume`-a.e. integrand equality. -/
theorem multiLocalItoIntegral_congr_indist {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {H K : Fin q → ℝ≥0 → Ω → ℝ}
    (hH : ∀ j, LocallyBrownianIntegrable ℱ P (H j))
    (hK_pred : ∀ j, IsStronglyPredictable ℱ (K j))
    (heq : ∀ j (S : ℝ≥0), ∀ᵐ ω ∂P, ∀ᵐ s ∂(nnvolume.restrict (Ioc 0 S)), H j s ω = K j s ω) :
    multiLocalItoIntegral hW H ≡ᵐ[P] multiLocalItoIntegral hW K := by
  have hcoord (j : Fin q) :=
    (hW.coord_isFilteredPreBrownianReal j).localItoIntegral_congr_indist (hc j) (hH j) (hK_pred j)
      (heq j)
  filter_upwards [ae_all_iff.mpr hcoord] with ω hω t
  simp only [multiLocalItoIntegral_apply]
  exact Finset.sum_congr rfl fun j _ ↦ hω j t

/-- Local Brownian integrability of an `ℝ`-linear functional applied to `paramDiffIntegrand`. -/
theorem locallyBrownianIntegrable_paramDiff_clm {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [SFinite P] {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {d q : ℕ}
    {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j, IsBoundedProgMatrixProcess ℱ P T (A j)) (ε : ℂ)
    {X : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℂ}
    (hX_ad : ∀ t ≤ T, Measurable[ℱ t] (X t))
    (hX_cont : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ X t ω) (Icc 0 T))
    (φ : ℂ →L[ℝ] ℝ) (hφ : ∀ z : ℂ, ‖φ z‖ ≤ ‖z‖) (j : Fin q) (r col : Fin d) :
    LocallyBrownianIntegrable ℱ P
      (fun s ω ↦ φ (paramDiffIntegrand ℱ T A ε X j s ω r col)) := by
  have hAj := (isBoundedProgMatrixProcess_def ℱ P T (A j) ▸ hA j).1
  let Xcap : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℂ := fun u ω ↦ X (min u T) ω
  have hXleft_pred : IsStronglyPredictable ℱ (predictableLeftSample Xcap) :=
    isStronglyPredictable_predictableLeftSample fun t ↦
      ((hX_ad (min t T) (min_le_right t T)).mono
        (ℱ.mono (min_le_left t T)) le_rfl).stronglyMeasurable
  have hA_pred := continuous_map_ofRealMatrix.comp_stronglyMeasurable
    (isStronglyPredictable_progToPredMatrix hAj)
  have hbase : IsStronglyPredictable ℱ (fun s ω ↦
      φ ((ε • (progToPredMatrix ℱ (A j) s ω).map Complex.ofRealHom *
        predictableLeftSample Xcap s ω) r col)) :=
    (φ.continuous.comp ((continuous_apply col).comp (continuous_apply r :
      Continuous (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M r)))).comp_stronglyMeasurable
      (continuous_mul.comp_stronglyMeasurable
        (((continuous_const_smul ε).comp_stronglyMeasurable hA_pred).prodMk hXleft_pred))
  have hfun_eq : (fun s ω ↦ φ (paramDiffIntegrand ℱ T A ε X j s ω r col)) =
      fun s ω ↦ if s ≤ T then φ ((ε • (progToPredMatrix ℱ (A j) s ω).map Complex.ofRealHom *
        predictableLeftSample Xcap s ω) r col) else 0 := by
    ext s ω; rw [paramDiffIntegrand_def]; split_ifs with hs <;> simp [Xcap]
  have hpred : IsStronglyPredictable ℱ
      (fun s ω ↦ φ (paramDiffIntegrand ℱ T A ε X j s ω r col)) :=
    hfun_eq ▸ isStronglyPredictable_ite_le_const T hbase
  refine ⟨hpred, ?_⟩
  filter_upwards [hX_cont, ae_progToPred_eq_clamped_and_self (hA j)] with ω hcX hAeq S
  have hc_cap : Continuous (fun u : ℝ≥0 ↦ Xcap u ω) :=
    hcX.comp_continuous (continuous_id.min continuous_const) fun u ↦ ⟨zero_le, min_le_right u T⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc_cap.continuousOn (s := Icc 0 T))
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, zero_le⟩)
  have : IsFiniteMeasure ((volume.restrict (Ioc 0 (S : ℝ))).comap ((↑) : ℝ≥0 → ℝ)) := by
    rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]; exact isFiniteMeasure_nnvolume_Ioc S
  refine (memLp_top_of_bound (((hpred.mono ℱ.predictable_le_prod).measurable.comp
    (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
    (‖ε‖ * procFrobSupNorm P T (A j) * M) ?_).mono_exponent le_top
  rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
  rw [ae_restrict_iff' measurableSet_Icc] at hAeq
  filter_upwards [hAeq.filter_mono (ae_mono Measure.restrict_le_self)] with s hAs
  change ‖φ (paramDiffIntegrand ℱ T A ε X j s ω r col)‖ ≤ ‖ε‖ * procFrobSupNorm P T (A j) * M
  rw [paramDiffIntegrand_def]
  by_cases hs : s ≤ T
  · simp only [hs, ↓reduceIte]
    have hle_A : Matrix.matrixFrobNorm (progToPredMatrix ℱ (A j) s ω) ≤
        procFrobSupNorm P T (A j) := by
      have ⟨h1, h2⟩ := hAs ⟨zero_le, hs⟩
      rw [h1, ← h2]; exact (frobNorm_clampedPredMatrix_le ℱ P T (A j) s ω).1
    have hXeq : predictableLeftSample Xcap s ω = Xcap s ω :=
      predictableLeftSample_eq_of_continuous hc_cap s
    rw [show predictableLeftSample (fun u ω' ↦ X (min u T) ω') s ω = Xcap s ω from hXeq]
    calc ‖φ ((ε • (progToPredMatrix ℱ (A j) s ω).map Complex.ofRealHom * Xcap s ω) r col)‖
        ≤ ‖(ε • (progToPredMatrix ℱ (A j) s ω).map Complex.ofRealHom * Xcap s ω) r col‖ := hφ _
      _ ≤ ‖ε • (progToPredMatrix ℱ (A j) s ω).map Complex.ofRealHom * Xcap s ω‖ :=
          Matrix.norm_apply_le_l2_opNorm _ r col
      _ ≤ ‖ε • (progToPredMatrix ℱ (A j) s ω).map Complex.ofRealHom‖ * ‖Xcap s ω‖ :=
          norm_mul_le _ _
      _ = ‖ε‖ * ‖(progToPredMatrix ℱ (A j) s ω).map Complex.ofRealHom‖ * ‖Xcap s ω‖ := by
          rw [norm_smul]
      _ ≤ ‖ε‖ * procFrobSupNorm P T (A j) * M := mul_le_mul (mul_le_mul_of_nonneg_left
            ((Matrix.l2_opNorm_le_matrixFrobNorm _).trans
              ((frobNorm_ofReal_matrix _).symm ▸ hle_A)) (norm_nonneg ε))
          (hM s ⟨zero_le, hs⟩) (norm_nonneg _)
          (mul_nonneg (norm_nonneg ε) (procFrobSupNorm_nonneg P T (A j)))
  · simp only [hs, ↓reduceIte, Matrix.zero_apply, map_zero, norm_zero]
    exact mul_nonneg (mul_nonneg (norm_nonneg ε) (procFrobSupNorm_nonneg P T (A j))) hM_nn

/-! ### 2. Strong Existence for the Complex-Parameter Linear Matrix SDE -/

private lemma partialSum_succ_algebra {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (T : ℝ≥0)
    (A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (N : ℕ) (ε δ : ℂ) {t : ℝ≥0} (ht : t ≤ T) (ω : Ω) :
    let SN := (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun p ↦ p.1 + p.2 ≤ N)
    paramFlowPartialSum hW T A B (N + 1) ε δ t ω =
      1 +
      (∑ p ∈ SN, (ε * (ε ^ p.1 * δ ^ p.2)) •
        (matItoIntegral hW (fun j s ω' ↦ clampedPredMatrix ℱ P T (A j) s ω' *
          picardBivCoeff hW T A B p.1 p.2 s ω') t ω).map Complex.ofRealHom) +
      (∑ p ∈ SN, (δ * (ε ^ p.1 * δ ^ p.2)) •
        (matTimeIntegral (fun s ↦ clampedPredMatrix ℱ P T B s ω *
          picardBivCoeff hW T A B p.1 p.2 s ω) t).map Complex.ofRealHom) := by
  intro SN
  let SN1 := (Finset.range (N + 2) ×ˢ Finset.range (N + 2)).filter (fun p ↦ p.1 + p.2 ≤ N + 1)
  let Iterm (p : ℕ × ℕ) : Matrix (Fin d) (Fin d) ℂ :=
    (ε ^ (p.1 + 1) * δ ^ p.2) •
      (matItoIntegral hW (fun j s ω' ↦ clampedPredMatrix ℱ P T (A j) s ω' *
        picardBivCoeff hW T A B p.1 p.2 s ω') t ω).map Complex.ofRealHom
  let Dterm (p : ℕ × ℕ) : Matrix (Fin d) (Fin d) ℂ :=
    (ε ^ p.1 * δ ^ (p.2 + 1)) •
      (matTimeIntegral (fun s ↦ clampedPredMatrix ℱ P T B s ω *
        picardBivCoeff hW T A B p.1 p.2 s ω) t).map Complex.ofRealHom
  let f1 (p : ℕ × ℕ) : Matrix (Fin d) (Fin d) ℂ := if p = (0, 0) then 1 else 0
  let f2 (p : ℕ × ℕ) : Matrix (Fin d) (Fin d) ℂ := match p.1 with | 0 => 0 | a + 1 => Iterm (a, p.2)
  let f3 (p : ℕ × ℕ) : Matrix (Fin d) (Fin d) ℂ := match p.2 with | 0 => 0 | b + 1 => Dterm (p.1, b)
  have hsplit (p : ℕ × ℕ) :
      (ε ^ p.1 * δ ^ p.2) •
        (picardBivCoeff hW T A B p.1 p.2 (min t T) ω).map Complex.ofRealHom =
        f1 p + f2 p + f3 p := by
    rw [min_eq_left ht]
    rcases p with ⟨a, b⟩; rcases a with _ | a <;> rcases b with _ | b
    · simp [f1, f2, f3, picardBivCoeff_zero_zero]
    · simp [f1, f2, f3, Dterm, picardBivCoeff_zero_succ]
    · simp [f1, f2, f3, Iterm, picardBivCoeff_succ_zero]
    · simp only [f1, f2, f3, Iterm, Dterm, picardBivCoeff_succ_succ, Prod.mk.injEq,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_add]
      ext r c; simp [mul_add]
  have h00 : (0, 0) ∈ SN1 := Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩,
      by omega⟩
  have hsum1 : ∑ p ∈ SN1, f1 p = 1 := by
    rw [Finset.sum_eq_single (0, 0) (fun p _ hp ↦ by simp [f1, hp]) (fun h ↦ absurd h00 h)]
    simp [f1]
  have hsum2 : ∑ p ∈ SN1, f2 p = ∑ p ∈ SN, Iterm p := by
    refine Finset.sum_bij_ne_zero (fun p _ _ ↦ (p.1 - 1, p.2)) ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ hp hne; rcases a with _ | a; · exact absurd rfl hne
      have hle := (Finset.mem_filter.mp hp).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by omega⟩
    · rintro ⟨a₁, b₁⟩ _ h1 ⟨a₂, b₂⟩ _ h2 heq
      rcases a₁ with _ | a₁; · exact absurd rfl h1
      rcases a₂ with _ | a₂; · exact absurd rfl h2
      simp only [Nat.add_sub_cancel, Prod.mk.injEq] at heq; exact Prod.ext (by omega) heq.2
    · rintro ⟨a, b⟩ hp hne; have hle := (Finset.mem_filter.mp hp).2
      exact ⟨(a + 1, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by omega⟩, hne, by simp⟩
    · rintro ⟨a, b⟩ _ hne; rcases a with _ | a; · exact absurd rfl hne
      simp [f2]
  have hsum3 : ∑ p ∈ SN1, f3 p = ∑ p ∈ SN, Dterm p := by
    refine Finset.sum_bij_ne_zero (fun p _ _ ↦ (p.1, p.2 - 1)) ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ hp hne; rcases b with _ | b; · exact absurd rfl hne
      have hle := (Finset.mem_filter.mp hp).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by omega⟩
    · rintro ⟨a₁, b₁⟩ _ h1 ⟨a₂, b₂⟩ _ h2 heq
      rcases b₁ with _ | b₁; · exact absurd rfl h1
      rcases b₂ with _ | b₂; · exact absurd rfl h2
      simp only [Nat.add_sub_cancel, Prod.mk.injEq] at heq; exact Prod.ext heq.1 (by omega)
    · rintro ⟨a, b⟩ hp hne; have hle := (Finset.mem_filter.mp hp).2
      exact ⟨(a, b + 1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by omega⟩, hne, by simp⟩
    · rintro ⟨a, b⟩ _ hne; rcases b with _ | b; · exact absurd rfl hne
      simp [f3]
  rw [paramFlowPartialSum_def]
  change ∑ p ∈ SN1, (ε ^ p.1 * δ ^ p.2) •
    (picardBivCoeff hW T A B p.1 p.2 (min t T) ω).map Complex.ofRealHom = _
  simp_rw [hsplit, Finset.sum_add_distrib, hsum1, hsum2, hsum3]
  congr 1
  · congr 1; exact Finset.sum_congr rfl fun p _ ↦ by dsimp [Iterm]; rw [pow_succ]; ring_nf
  · exact Finset.sum_congr rfl fun p _ ↦ by dsimp [Dterm]; rw [pow_succ]; ring_nf

private lemma ae_partialSum_succ_clamped_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j, IsBoundedProgMatrixProcess ℱ P T (A j))
    (hB : IsBoundedProgMatrixProcess ℱ P T B) (N : ℕ) (ε δ : ℂ) :
    ∀ᵐ ω ∂P, ∀ t ≤ T,
      paramFlowPartialSum hW T A B (N + 1) ε δ t ω =
        1 +
        matTimeIntegral (fun s ↦ δ • (clampedPredMatrix ℱ P T B s ω).map Complex.ofRealHom *
          paramFlowPartialSum hW T A B N ε δ s ω) t +
        matItoIntegralComplex hW (fun j s ω' ↦
          ε • (clampedPredMatrix ℱ P T (A j) s ω').map Complex.ofRealHom *
            paramFlowPartialSum hW T A B N ε δ s ω') t ω := by
  have := hW.isProbabilityMeasure
  let SN := (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun p ↦ p.1 + p.2 ≤ N)
  have hB1 := (isBoundedProgMatrixProcess_def ℱ P T B ▸ hB).1
  have hB_meas : Measurable (Function.uncurry (clampedPredMatrix ℱ P T B)) :=
    ((isStronglyPredictable_clampedPredMatrix P T hB1).mono ℱ.predictable_le_prod).measurable
  have hbi_p (p : ℕ × ℕ) (j : Fin q) (r c : Fin d) :
      BrownianIntegrable ℱ P (fun s ω ↦
        (clampedPredMatrix ℱ P T (A j) s ω * picardBivCoeff hW T A B p.1 p.2 s ω) r c) :=
    brownianIntegrable_clamped_mul T (hA j)
      (isStronglyPredictable_picardBivCoeff hW hc hA hB p.1 p.2)
      ((ae_continuous_picardBivCoeff hW hc hA hB p.1 p.2).mono fun _ h ↦ h.continuousOn)
      (integral_pow_sSup_frobNorm_picardBivCoeff_le hW hc hA hB p.1 p.2 (m := 1) le_rfl le_rfl).1
      r c
  have hito_re (r c : Fin d) := indepMultiIto_sum_const_mul_indist hW hc SN
    (fun p ↦ (ε * (ε ^ p.1 * δ ^ p.2)).re)
    (fun p j s ω ↦ (clampedPredMatrix ℱ P T (A j) s ω * picardBivCoeff hW T A B p.1 p.2 s ω) r c)
    (fun p _ j ↦ hbi_p p j r c)
  have hito_im (r c : Fin d) := indepMultiIto_sum_const_mul_indist hW hc SN
    (fun p ↦ (ε * (ε ^ p.1 * δ ^ p.2)).im)
    (fun p j s ω ↦ (clampedPredMatrix ℱ P T (A j) s ω * picardBivCoeff hW T A B p.1 p.2 s ω) r c)
    (fun p _ j ↦ hbi_p p j r c)
  have h_integrand_eq (j : Fin q) (s : ℝ≥0) (ω : Ω) :
      ε • (clampedPredMatrix ℱ P T (A j) s ω).map Complex.ofRealHom *
        paramFlowPartialSum hW T A B N ε δ s ω =
      ∑ p ∈ SN, (ε * (ε ^ p.1 * δ ^ p.2)) •
        (clampedPredMatrix ℱ P T (A j) s ω * picardBivCoeff hW T A B p.1 p.2 s ω).map
          Complex.ofRealHom := by
    by_cases hs : s ≤ T
    · rw [paramFlowPartialSum_def, Matrix.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [min_eq_left hs, Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← Matrix.map_mul,
        mul_comm (ε ^ p.1 * δ ^ p.2) ε]
    · simp [(frobNorm_clampedPredMatrix_le ℱ P T (A j) s ω).2 (not_le.mp hs)]
  have hre_eq (r c : Fin d) :
      (fun j s ω ↦ ∑ p ∈ SN, (ε * (ε ^ p.1 * δ ^ p.2)).re *
        (clampedPredMatrix ℱ P T (A j) s ω * picardBivCoeff hW T A B p.1 p.2 s ω) r c) =
      fun j s ω ↦ ((ε • (clampedPredMatrix ℱ P T (A j) s ω).map Complex.ofRealHom *
        paramFlowPartialSum hW T A B N ε δ s ω) r c).re := by
    ext j s ω; rw [h_integrand_eq j s ω, Matrix.sum_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Matrix.smul_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have him_eq (r c : Fin d) :
      (fun j s ω ↦ ∑ p ∈ SN, (ε * (ε ^ p.1 * δ ^ p.2)).im *
        (clampedPredMatrix ℱ P T (A j) s ω * picardBivCoeff hW T A B p.1 p.2 s ω) r c) =
      fun j s ω ↦ ((ε • (clampedPredMatrix ℱ P T (A j) s ω).map Complex.ofRealHom *
        paramFlowPartialSum hW T A B N ε δ s ω) r c).im := by
    ext j s ω; rw [h_integrand_eq j s ω, Matrix.sum_apply, Complex.im_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Matrix.smul_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe, smul_eq_mul,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
  have hcont_Z : ∀ᵐ ω ∂P, ∀ p ∈ SN, Continuous (fun s ↦ picardBivCoeff hW T A B p.1 p.2 s ω) :=
    (ae_all_iff.mpr fun p : ℕ × ℕ ↦ ae_continuous_picardBivCoeff hW hc hA hB p.1 p.2).mono
      fun _ h p _ ↦ h p
  filter_upwards [ae_all_iff.mpr fun r ↦ ae_all_iff.mpr fun c ↦ hito_re r c,
    ae_all_iff.mpr fun r ↦ ae_all_iff.mpr fun c ↦ hito_im r c, hcont_Z] with ω hre_ω him_ω hcont_ω
  intro t ht
  have halg := partialSum_succ_algebra hW T A B N ε δ ht ω
  have h_ito_eq :
      (∑ p ∈ SN, (ε * (ε ^ p.1 * δ ^ p.2)) •
        (matItoIntegral hW (fun j s ω' ↦ clampedPredMatrix ℱ P T (A j) s ω' *
          picardBivCoeff hW T A B p.1 p.2 s ω') t ω).map Complex.ofRealHom) =
      matItoIntegralComplex hW (fun j s ω' ↦
        ε • (clampedPredMatrix ℱ P T (A j) s ω').map Complex.ofRealHom *
          paramFlowPartialSum hW T A B N ε δ s ω') t ω := by
    ext r c
    rw [matItoIntegralComplex_apply, ← hre_eq r c, ← him_eq r c, hre_ω r c t, him_ω r c t,
      Matrix.sum_apply]
    simp only [Matrix.smul_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe, matItoIntegral_apply,
      smul_eq_mul, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    set z := ε * (ε ^ p.1 * δ ^ p.2)
    set x := indepMultiIto hW (fun j s ω' ↦
      (clampedPredMatrix ℱ P T (A j) s ω' * picardBivCoeff hW T A B p.1 p.2 s ω') r c) t ω
    apply Complex.ext <;> simp [z, x]
  have h_drift_eq :
      (∑ p ∈ SN, (δ * (ε ^ p.1 * δ ^ p.2)) •
        (matTimeIntegral (fun s ↦ clampedPredMatrix ℱ P T B s ω *
          picardBivCoeff hW T A B p.1 p.2 s ω) t).map Complex.ofRealHom) =
      matTimeIntegral (fun s ↦ δ • (clampedPredMatrix ℱ P T B s ω).map Complex.ofRealHom *
        paramFlowPartialSum hW T A B N ε δ s ω) t := by
    have := isFiniteMeasure_nnvolume_Iic t
    have h_int (p : ℕ × ℕ) (hp : p ∈ SN) (r c : Fin d) :
        IntegrableOn (fun s ↦ ((δ * (ε ^ p.1 * δ ^ p.2)) •
          (clampedPredMatrix ℱ P T B s ω * picardBivCoeff hW T A B p.1 p.2 s ω).map
            Complex.ofRealHom) r c) (Iic t) nnvolume := by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (Matrix.continuous_matrixFrobNorm.comp_continuousOn
          ((hcont_ω p hp).continuousOn (s := Icc 0 t)))
      have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, zero_le⟩)
      have hmeas_B : Measurable (fun s : ℝ≥0 ↦ clampedPredMatrix ℱ P T B s ω) :=
        hB_meas.comp (measurable_id.prodMk measurable_const)
      have hmeas : Measurable (fun s : ℝ≥0 ↦ ((δ * (ε ^ p.1 * δ ^ p.2)) •
          (clampedPredMatrix ℱ P T B s ω * picardBivCoeff hW T A B p.1 p.2 s ω).map
            Complex.ofRealHom) r c) :=
        ((continuous_apply c).comp (continuous_apply r :
          Continuous (fun X : Matrix (Fin d) (Fin d) ℂ ↦ X r))).measurable.comp
          (((continuous_const_smul (δ * (ε ^ p.1 * δ ^ p.2))).comp
            continuous_map_ofRealMatrix).measurable.comp (hmeas_B.mul (hcont_ω p hp).measurable))
      refine (integrable_const (‖δ * (ε ^ p.1 * δ ^ p.2)‖ * procFrobSupNorm P T B * M)).mono'
        hmeas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Iic] with s hs
      calc ‖((δ * (ε ^ p.1 * δ ^ p.2)) •
              (clampedPredMatrix ℱ P T B s ω * picardBivCoeff hW T A B p.1 p.2 s ω).map
                Complex.ofRealHom) r c‖
          ≤ ‖(δ * (ε ^ p.1 * δ ^ p.2)) •
              (clampedPredMatrix ℱ P T B s ω * picardBivCoeff hW T A B p.1 p.2 s ω).map
                Complex.ofRealHom‖ := Matrix.norm_apply_le_l2_opNorm _ r c
        _ = ‖δ * (ε ^ p.1 * δ ^ p.2)‖ *
              ‖(clampedPredMatrix ℱ P T B s ω * picardBivCoeff hW T A B p.1 p.2 s ω).map
                Complex.ofRealHom‖ := norm_smul _ _
        _ ≤ ‖δ * (ε ^ p.1 * δ ^ p.2)‖ *
              (Matrix.matrixFrobNorm (clampedPredMatrix ℱ P T B s ω) *
                Matrix.matrixFrobNorm (picardBivCoeff hW T A B p.1 p.2 s ω)) := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            rw [Matrix.map_mul]
            exact (norm_mul_le _ _).trans (mul_le_mul
              ((Matrix.l2_opNorm_le_matrixFrobNorm _).trans_eq (frobNorm_ofReal_matrix _))
              ((Matrix.l2_opNorm_le_matrixFrobNorm _).trans_eq (frobNorm_ofReal_matrix _))
              (norm_nonneg _) (Matrix.matrixFrobNorm_nonneg _))
        _ ≤ ‖δ * (ε ^ p.1 * δ ^ p.2)‖ * procFrobSupNorm P T B * M := by
            rw [mul_assoc (‖δ * (ε ^ p.1 * δ ^ p.2)‖)]
            exact mul_le_mul_of_nonneg_left (mul_le_mul
              (frobNorm_clampedPredMatrix_le ℱ P T B s ω).1
              (by simpa [Real.norm_of_nonneg (Matrix.matrixFrobNorm_nonneg _)] using
                hM s ⟨zero_le, hs⟩)
              (Matrix.matrixFrobNorm_nonneg _) (procFrobSupNorm_nonneg P T B)) (norm_nonneg _)
    have hstep :
        (∑ p ∈ SN, (δ * (ε ^ p.1 * δ ^ p.2)) •
          (matTimeIntegral (fun s ↦ clampedPredMatrix ℱ P T B s ω *
            picardBivCoeff hW T A B p.1 p.2 s ω) t).map Complex.ofRealHom) =
        ∑ p ∈ SN, matTimeIntegral (fun s ↦ (δ * (ε ^ p.1 * δ ^ p.2)) •
          (clampedPredMatrix ℱ P T B s ω *
            picardBivCoeff hW T A B p.1 p.2 s ω).map Complex.ofRealHom) t :=
      Finset.sum_congr rfl fun p _ ↦ by
        rw [matTimeIntegral_map_ofReal, ← matTimeIntegral_smul]
    rw [hstep, matTimeIntegral_sum SN _ t h_int]
    refine matTimeIntegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with s hs
    have hsT : s ≤ T := le_trans hs ht
    rw [paramFlowPartialSum_def, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [min_eq_left hsT, Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← Matrix.map_mul,
      mul_comm (ε ^ p.1 * δ ^ p.2) δ]
  rw [halg, h_ito_eq, h_drift_eq, add_right_comm]

private lemma sSup_frobNorm_image_congr {d : ℕ} {T : ℝ≥0}
    {f g : ℝ≥0 → Matrix (Fin d) (Fin d) ℂ} (hfg : ∀ u ∈ Icc 0 T, f u = g u) :
    sSup ((fun u ↦ Matrix.matrixFrobNorm (f u)) '' Icc 0 T) =
      sSup ((fun u ↦ Matrix.matrixFrobNorm (g u)) '' Icc 0 T) := by
  congr 1; exact Set.image_congr fun u hu ↦ by rw [hfg u hu]

private lemma aestronglyMeasurable_sSup_matIto {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (T : ℝ≥0) (σ : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (hσ : ∀ j r c, BrownianIntegrable ℱ P (fun s ω ↦ σ j s ω r c)) :
    AEStronglyMeasurable
      (fun ω ↦ sSup ((fun r ↦ Matrix.matrixFrobNorm (matItoIntegral hW σ r ω)) '' Icc 0 T))
      P :=
  aestronglyMeasurable_sSup_frob_Icc
    (fun r _ ↦ by
      have heq : (fun ω ↦ matItoIntegral hW σ r ω) =
          fun ω ↦ Matrix.of fun a b ↦ indepMultiIto hW (fun j s ω' ↦ σ j s ω' a b) r ω :=
        funext fun ω ↦ matItoIntegral_def hW σ r ω
      rw [heq]
      exact measurable_pi_iff.mpr fun a ↦ measurable_pi_iff.mpr fun b ↦
        ((hW.isStronglyPredictable_indepMultiIto hc (hσ · a b)).stronglyAdapted r).mono
          (ℱ.le r) |>.measurable)
    ((ae_all_iff.mpr fun a : Fin d ↦ ae_all_iff.mpr fun b : Fin d ↦
      hW.ae_continuous_indepMultiIto hc (hσ · a b)).mono fun ω hω ↦ by
        have heq : (fun r ↦ matItoIntegral hW σ r ω) =
            fun r ↦ Matrix.of fun a b ↦ indepMultiIto hW (fun j s ω' ↦ σ j s ω' a b) r ω :=
          funext fun r ↦ matItoIntegral_def hW σ r ω
        rw [heq]
        exact (continuous_matrix fun a b ↦ hω a b).continuousOn)

private lemma σD_frob_bound {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d : ℕ} (T : ℝ≥0)
    (A_j : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (ε : ℂ)
    {X XN : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℂ}
    {X_pred XN_raw : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℂ}
    {s : ℝ≥0} (hs : s ≤ T) {ω : Ω}
    (hcX : ContinuousOn (fun t ↦ X t ω) (Icc 0 T))
    (hcXN : ContinuousOn (fun t ↦ XN t ω) (Icc 0 T))
    (hD_eq : X_pred s ω - XN_raw s ω = X s ω - XN s ω) (isRe : Bool) :
    let M := ε • (clampedPredMatrix ℱ P T A_j s ω).map Complex.ofRealHom *
      (X_pred s ω - XN_raw s ω)
    let σ_val := if isRe then M.map Complex.re else M.map Complex.im
    Matrix.matrixFrobNorm σ_val ≤
      (‖ε‖ * procFrobSupNorm P T A_j) *
        sSup ((fun u ↦ Matrix.matrixFrobNorm (X u ω - XN u ω)) '' Icc 0 T) := by
  intro M σ_val
  have hpart : Matrix.matrixFrobNorm σ_val ≤ Matrix.matrixFrobNorm M := by
    cases isRe
    · exact frobNorm_im_le _
    · exact frobNorm_re_le _
  have hfrob : Matrix.matrixFrobNorm M ≤
      (‖ε‖ * procFrobSupNorm P T A_j) *
        sSup ((fun u ↦ Matrix.matrixFrobNorm (X u ω - XN u ω)) '' Icc 0 T) := by
    dsimp only [M]; rw [hD_eq, Matrix.smul_mul, Matrix.matrixFrobNorm_smul]
    refine (mul_le_mul_of_nonneg_left ((frobNorm_mul_le _ _).trans (mul_le_mul
      ((frobNorm_ofReal_matrix _).symm ▸ (frobNorm_clampedPredMatrix_le ℱ P T A_j s ω).1)
      (le_csSup (isCompact_Icc.image_of_continuousOn
        (Matrix.continuous_matrixFrobNorm.comp_continuousOn (hcX.sub hcXN))).bddAbove
        ⟨s, ⟨zero_le, hs⟩, rfl⟩)
      (Matrix.matrixFrobNorm_nonneg _) (procFrobSupNorm_nonneg P T A_j)))
      (norm_nonneg ε)).trans_eq (mul_assoc _ _ _).symm
  exact hpart.trans hfrob

private lemma sup_matIto_sq_tendsto_zero {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (T : ℝ≥0) (K : Fin q → ℝ) (Dsup : ℕ → Ω → ℝ)
    (hD_sq_int : ∀ N, Integrable (fun ω ↦ Dsup N ω ^ 2) P)
    (hD_int_tendsto : Tendsto (fun N ↦ ∫ ω, Dsup N ω ^ 2 ∂P) atTop (𝓝 0))
    (σ : ℕ → Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (hσ_bi : ∀ N j r c, BrownianIntegrable ℱ P (fun s ω ↦ σ N j s ω r c))
    (hσ_bd : ∀ N j, ∀ᵐ p : ℝ≥0 × Ω ∂((nnvolume.restrict (Ioc 0 T)).prod P),
      Matrix.matrixFrobNorm (σ N j p.1 p.2) ≤ K j * Dsup N p.2) :
    (∀ N, Integrable (fun ω ↦
      sSup ((fun r ↦ Matrix.matrixFrobNorm (matItoIntegral hW (σ N) r ω)) '' Icc 0 T) ^ 2) P) ∧
    Tendsto (fun N ↦ eLpNorm (fun ω ↦
      sSup ((fun r ↦ Matrix.matrixFrobNorm (matItoIntegral hW (σ N) r ω)) '' Icc 0 T)) 2 P)
      atTop (𝓝 0) := by
  have := hW.isProbabilityMeasure
  have := isFiniteMeasure_nnvolume_Ioc T
  have hpart (N : ℕ) :
      Integrable (fun ω ↦
        sSup ((fun r ↦ Matrix.matrixFrobNorm (matItoIntegral hW (σ N) r ω)) '' Icc 0 T) ^ 2) P ∧
      ∫ ω, sSup ((fun r ↦ Matrix.matrixFrobNorm (matItoIntegral hW (σ N) r ω)) '' Icc 0 T) ^ 2 ∂P ≤
        (4 * (q : ℝ) * (T : ℝ) * ∑ j : Fin q, K j ^ 2) * ∫ ω, Dsup N ω ^ 2 ∂P := by
    have hσ_int (j : Fin q) :
        Integrable (fun p : ℝ≥0 × Ω ↦ Matrix.matrixFrobNorm (σ N j p.1 p.2) ^ 2)
          ((nnvolume.restrict (Ioc 0 T)).prod P) := by
      have hdom : Integrable (fun p : ℝ≥0 × Ω ↦ K j ^ 2 * Dsup N p.2 ^ 2)
          ((nnvolume.restrict (Ioc 0 T)).prod P) :=
        ((integrable_const (1 : ℝ)).mul_prod ((hD_sq_int N).const_mul (K j ^ 2))).congr
          (.of_forall fun p ↦ by simp)
      have haesm : AEStronglyMeasurable
          (fun p : ℝ≥0 × Ω ↦ Matrix.matrixFrobNorm (σ N j p.1 p.2) ^ 2)
          ((nnvolume.restrict (Ioc 0 T)).prod P) := by
        have heq : (fun p : ℝ≥0 × Ω ↦ Matrix.matrixFrobNorm (σ N j p.1 p.2) ^ 2) =
            fun p ↦ ∑ r : Fin d, ∑ c : Fin d, (σ N j p.1 p.2 r c) ^ 2 := by
          ext p; rw [Matrix.matrixFrobNorm_sq]
          exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by
            simp [Real.norm_eq_abs]
        rw [heq]
        exact (Finset.measurable_sum _ fun r _ ↦ Finset.measurable_sum _ fun c _ ↦
          (((hσ_bi N j r c).1.mono
            ℱ.predictable_le_prod).measurable.pow_const 2)).aestronglyMeasurable
      refine hdom.mono' haesm ((hσ_bd N j).mono fun p hp ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact (pow_le_pow_left₀ (Matrix.matrixFrobNorm_nonneg _) hp 2).trans_eq (mul_pow _ _ 2)
    have hmax := integral_pow_two_mul_sSup_frobNorm_matItoIntegral_le hW hc (hσ_bi N) (m := 1)
      le_rfl T hσ_int
    refine ⟨by simpa only [Nat.mul_one] using hmax.1, ?_⟩
    have hconst : (((d * d : ℕ) : ℝ) ^ (1 - 1) * (q : ℝ) ^ (2 * 1 - 1) *
        ((2 * (1 : ℕ) : ℝ) / (2 * (1 : ℕ) - 1)) ^ (2 * 1) *
        ((1 : ℕ) * (2 * (1 : ℕ) - 1) : ℝ) ^ 1) * (T : ℝ) ^ (1 - 1) = 4 * (q : ℝ) := by
      norm_num; ring
    have hmax2 := hmax.2
    simp only [Nat.mul_one] at hmax2
    rw [hconst] at hmax2
    have hj_le (j : Fin q) :
        ∫ u in Ioc 0 T, (∫ ω, Matrix.matrixFrobNorm (σ N j u ω) ^ 2 ∂P) ∂nnvolume ≤
          (T : ℝ) * K j ^ 2 * ∫ ω, Dsup N ω ^ 2 ∂P := by
      rw [← integral_prod _ (hσ_int j)]
      have hdom : Integrable (fun p : ℝ≥0 × Ω ↦ K j ^ 2 * Dsup N p.2 ^ 2)
          ((nnvolume.restrict (Ioc 0 T)).prod P) :=
        ((integrable_const (1 : ℝ)).mul_prod ((hD_sq_int N).const_mul (K j ^ 2))).congr
          (.of_forall fun p ↦ by simp)
      have hle := integral_mono_ae (hσ_int j) hdom ((hσ_bd N j).mono fun p hp ↦
        (pow_le_pow_left₀ (Matrix.matrixFrobNorm_nonneg _) hp 2).trans_eq (mul_pow _ _ 2))
      have heq_dom : ∫ p : ℝ≥0 × Ω, K j ^ 2 * Dsup N p.2 ^ 2
          ∂((nnvolume.restrict (Ioc 0 T)).prod P) =
          (T : ℝ) * K j ^ 2 * ∫ ω, Dsup N ω ^ 2 ∂P := by
        rw [integral_prod _ hdom]
        simp_rw [integral_const_mul]
        simp [Measure.real, nnvolume_Ioc]; ring
      exact hle.trans_eq heq_dom
    refine hmax2.trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hj_le j)
      (by positivity)).trans_eq ?_)
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
  refine ⟨fun N ↦ (hpart N).1, ?_⟩
  have h_int_t : Tendsto (fun N ↦ ∫ ω, sSup ((fun r ↦ Matrix.matrixFrobNorm
      (matItoIntegral hW (σ N) r ω)) '' Icc 0 T) ^ 2 ∂P) atTop (𝓝 0) :=
    squeeze_zero (fun N ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun N ↦ (hpart N).2)
      (by simpa using hD_int_tendsto.const_mul (4 * (q : ℝ) * (T : ℝ) * ∑ j : Fin q, K j ^ 2))
  have heq (N : ℕ) : eLpNorm (fun ω ↦ sSup ((fun r ↦ Matrix.matrixFrobNorm
      (matItoIntegral hW (σ N) r ω)) '' Icc 0 T)) 2 P =
      (ENNReal.ofReal (∫ ω, sSup ((fun r ↦ Matrix.matrixFrobNorm
        (matItoIntegral hW (σ N) r ω)) '' Icc 0 T) ^ 2 ∂P)) ^ (1 / 2 : ℝ) := by
    have haesm := aestronglyMeasurable_sSup_matIto hW hc T (σ N) (hσ_bi N)
    have hnn (ω : Ω) : 0 ≤ sSup ((fun r ↦ Matrix.matrixFrobNorm
        (matItoIntegral hW (σ N) r ω)) '' Icc 0 T) := by
      by_cases hb : BddAbove ((fun r ↦ Matrix.matrixFrobNorm
          (matItoIntegral hW (σ N) r ω)) '' Icc 0 T)
      · exact (Matrix.matrixFrobNorm_nonneg _).trans
          (le_csSup hb ⟨0, left_mem_Icc.mpr zero_le, rfl⟩)
      · rw [Real.sSup_of_not_bddAbove hb]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top haesm,
      show (2 : ℝ≥0∞).toReal = 2 from rfl]
    congr 1
    rw [ofReal_integral_eq_lintegral_ofReal (hpart N).1 (.of_forall fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun ω ↦ by
      rw [Real.eNorm_eq_ofReal (hnn ω), ENNReal.rpow_two,
        ← ENNReal.ofReal_pow (hnn ω)]
  simp_rw [heq]
  rw [show (0 : ℝ≥0∞) = (ENNReal.ofReal 0) ^ (1 / 2 : ℝ) by
    rw [ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos (by positivity)]]
  exact (ENNReal.continuous_rpow_const.tendsto _).comp
    ((ENNReal.continuous_ofReal.tendsto 0).comp h_int_t)

private lemma ito_err_tendsto_of_eLpNorm {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (T : ℝ≥0) (K : Fin q → ℝ) (Dsup : ℕ → Ω → ℝ)
    (hD_nn : ∀ N ω, 0 ≤ Dsup N ω) (hD_aem : ∀ N, AEStronglyMeasurable (Dsup N) P)
    (hD_sq_int : ∀ N, Integrable (fun ω ↦ Dsup N ω ^ 2) P)
    (hD_tendsto : Tendsto (fun N : ℕ ↦ eLpNorm (Dsup N) 2 P) atTop (𝓝 0))
    (σ_re σ_im : ℕ → Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (hσ_re_bi : ∀ N j r c, BrownianIntegrable ℱ P (fun s ω ↦ σ_re N j s ω r c))
    (hσ_im_bi : ∀ N j r c, BrownianIntegrable ℱ P (fun s ω ↦ σ_im N j s ω r c))
    (hσ_re_bd : ∀ N j, ∀ᵐ p : ℝ≥0 × Ω ∂((nnvolume.restrict (Ioc 0 T)).prod P),
      Matrix.matrixFrobNorm (σ_re N j p.1 p.2) ≤ K j * Dsup N p.2)
    (hσ_im_bd : ∀ N j, ∀ᵐ p : ℝ≥0 × Ω ∂((nnvolume.restrict (Ioc 0 T)).prod P),
      Matrix.matrixFrobNorm (σ_im N j p.1 p.2) ≤ K j * Dsup N p.2) :
    Tendsto (fun N : ℕ ↦
      eLpNorm (fun ω ↦
        sSup ((fun r ↦ Matrix.matrixFrobNorm
          (matItoIntegral hW (σ_re N) r ω)) '' Icc 0 T) +
        sSup ((fun r ↦ Matrix.matrixFrobNorm
          (matItoIntegral hW (σ_im N) r ω)) '' Icc 0 T))
      2 P) atTop (𝓝 0) := by
  have hD_int_tendsto : Tendsto (fun N : ℕ ↦ ∫ ω, Dsup N ω ^ 2 ∂P) atTop (𝓝 0) := by
    have h0 : Tendsto (fun N ↦ (eLpNorm (Dsup N) 2 P).toReal ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N ↦ (eLpNorm (Dsup N) 2 P).toReal) atTop (𝓝 0) :=
        ENNReal.toReal_zero ▸ (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hD_tendsto
      simpa using h1.pow 2
    refine h0.congr fun N ↦ ?_
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top (hD_aem N)]
    have hlint : ∫⁻ ω, ‖Dsup N ω‖ₑ ^ (2 : ℝ) ∂P = ENNReal.ofReal (∫ ω, Dsup N ω ^ 2 ∂P) := by
      rw [ofReal_integral_eq_lintegral_ofReal (hD_sq_int N) (.of_forall fun ω ↦ sq_nonneg _)]
      exact lintegral_congr fun ω ↦ by
        rw [Real.eNorm_eq_ofReal (hD_nn N ω), ENNReal.rpow_two,
          ← ENNReal.ofReal_pow (hD_nn N ω)]
    rw [show (2 : ℝ≥0∞).toReal = 2 from rfl, hlint, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _),
      ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
    norm_num
  have hre_t := (sup_matIto_sq_tendsto_zero hW hc T K Dsup hD_sq_int hD_int_tendsto
    σ_re hσ_re_bi hσ_re_bd).2
  have him_t := (sup_matIto_sq_tendsto_zero hW hc T K Dsup hD_sq_int hD_int_tendsto
    σ_im hσ_im_bi hσ_im_bd).2
  have hle_sum (N : ℕ) : eLpNorm (fun ω ↦
      sSup ((fun r ↦ Matrix.matrixFrobNorm (matItoIntegral hW (σ_re N) r ω)) '' Icc 0 T) +
      sSup ((fun r ↦ Matrix.matrixFrobNorm (matItoIntegral hW (σ_im N) r ω)) '' Icc 0 T)) 2 P ≤
      eLpNorm (fun ω ↦ sSup ((fun r ↦ Matrix.matrixFrobNorm
        (matItoIntegral hW (σ_re N) r ω)) '' Icc 0 T)) 2 P +
      eLpNorm (fun ω ↦ sSup ((fun r ↦ Matrix.matrixFrobNorm
        (matItoIntegral hW (σ_im N) r ω)) '' Icc 0 T)) 2 P :=
    eLpNorm_add_le one_le_two
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (zero_add (0 : ℝ≥0∞) ▸ hre_t.add him_t) (fun _ ↦ zero_le) hle_sum

private lemma paramFlow_local_ito_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j, IsBoundedProgMatrixProcess ℱ P T (A j)) (ε δ : ℂ)
    (hX_ad : ∀ t ≤ T, Measurable[ℱ t] (paramFlow hW T A B ε δ t))
    (hX_cont : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ paramFlow hW T A B ε δ t ω) (Icc 0 T))
    (hbi_X : ∀ j : Fin q, ∀ φ : ℂ →L[ℝ] ℝ, (∀ z, ‖φ z‖ ≤ ‖z‖) → ∀ r c : Fin d,
      BrownianIntegrable ℱ P (fun s ω ↦ φ ((ε • (clampedPredMatrix ℱ P T (A j) s ω).map
        Complex.ofRealHom * predictableLeftSample (fun u ω' ↦
          paramFlow hW T A B ε δ (min u T) ω') s ω) r c))) :
    let X := paramFlow hW T A B ε δ
    let X_pred := predictableLeftSample (fun u ω ↦ X (min u T) ω)
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      matItoIntegralComplex hW (fun j s ω' ↦
        ε • (clampedPredMatrix ℱ P T (A j) s ω').map Complex.ofRealHom * X_pred s ω') t ω =
      matLocalItoIntegralComplex hW (paramDiffIntegrand ℱ T A ε X) t ω := by
  have := hW.isProbabilityMeasure
  intro X X_pred
  have hcomp (φ : ℂ →L[ℝ] ℝ) (hφ : ∀ z, ‖φ z‖ ≤ ‖z‖) (r c : Fin d) :
      indepMultiIto hW (fun j s ω ↦
        φ ((ε • (clampedPredMatrix ℱ P T (A j) s ω).map Complex.ofRealHom * X_pred s ω) r c)) ≡ᵐ[P]
      multiLocalItoIntegral hW (fun j s ω ↦
        φ (paramDiffIntegrand ℱ T A ε X j s ω r c)) := by
    have hG_loc (j : Fin q) := locallyBrownianIntegrable_paramDiff_clm hA ε hX_ad hX_cont φ hφ j r c
    have heq_prod (j : Fin q) (S : ℝ≥0) :
        Function.uncurry (fun s ω ↦
          φ ((ε • (clampedPredMatrix ℱ P T (A j) s ω).map Complex.ofRealHom * X_pred s ω) r c))
        =ᵐ[(timeMeasure S).prod P]
        Function.uncurry (fun s ω ↦ φ (paramDiffIntegrand ℱ T A ε X j s ω r c)) := by
      have hAeq := ae_progToPred_eq_clamped_and_self (hA j)
      have hmset : MeasurableSet {p : ℝ≥0 × Ω |
          φ ((ε • (clampedPredMatrix ℱ P T (A j) p.1 p.2).map Complex.ofRealHom *
            X_pred p.1 p.2) r c) =
          φ (paramDiffIntegrand ℱ T A ε X j p.1 p.2 r c)} :=
        measurableSet_eq_fun
          (((hbi_X j φ hφ r c).1.mono ℱ.predictable_le_prod).measurable)
          (((hG_loc j).1.mono ℱ.predictable_le_prod).measurable)
      refine (Measure.ae_prod_iff_ae_ae hmset).mpr ((Measure.ae_ae_comm hmset).mpr ?_)
      filter_upwards [hAeq] with ω hω
      rw [timeMeasure_def, ← nnvolume_def]
      rw [ae_restrict_iff' measurableSet_Icc] at hω
      filter_upwards [hω.filter_mono (ae_mono Measure.restrict_le_self)] with s hs
      rw [paramDiffIntegrand_def]
      by_cases hsT : s ≤ T
      · simp only [hsT, ↓reduceIte]
        have ⟨h1, h2⟩ := hs ⟨zero_le, hsT⟩
        rw [h2, ← h1]
      · have h0 := (frobNorm_clampedPredMatrix_le ℱ P T (A j) s ω).2 (not_le.mp hsT)
        simp [hsT, h0]
    have hG_bi (j : Fin q) :=
      brownianIntegrable_of_ae_eq (hbi_X j φ hφ r c) (hG_loc j).1 (heq_prod j)
    have h1 := indepMultiIto_congr_indist hW hc (fun j ↦ hbi_X j φ hφ r c)
      (fun j ↦ (hG_loc j).1) heq_prod
    have h2 := hW.multiLocalItoIntegral_eq_indepMultiIto_indist hc hG_bi
    filter_upwards [h1, h2] with ω hω1 hω2 t
    exact (hω1 t).trans (hω2 t).symm
  filter_upwards [ae_all_iff.mpr fun r ↦ ae_all_iff.mpr fun c ↦
      hcomp Complex.reCLM Complex.abs_re_le_norm r c,
    ae_all_iff.mpr fun r ↦ ae_all_iff.mpr fun c ↦
      hcomp Complex.imCLM Complex.abs_im_le_norm r c] with ω hre him t
  simp only [Complex.reCLM_apply, Complex.imCLM_apply] at hre him
  ext r c
  rw [matItoIntegralComplex_apply, matLocalItoIntegralComplex_apply, hre r c t, him r c t]

private lemma paramFlow_drift_tendsto {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) {T : ℝ≥0}
    {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hB : IsBoundedProgMatrixProcess ℱ P T B) (ε δ : ℂ) {t : ℝ≥0} (ht : t ≤ T) {ω : Ω}
    {idx : ℕ → ℕ}
    (hcX : ContinuousOn (fun s ↦ paramFlow hW T A B ε δ s ω) (Icc 0 T))
    (hcXN : ∀ N : ℕ, ContinuousOn (fun s ↦ paramFlowPartialSum hW T A B N ε δ s ω) (Icc 0 T))
    (hlim_sup : Tendsto (fun k ↦ sSup ((fun r ↦ Matrix.matrixFrobNorm
      (paramFlow hW T A B ε δ r ω - paramFlowPartialSum hW T A B (idx k) ε δ r ω)) '' Icc 0 T))
      atTop (𝓝 0)) :
    Tendsto (fun k ↦
      matTimeIntegral (fun s ↦ δ • (clampedPredMatrix ℱ P T B s ω).map Complex.ofRealHom *
        paramFlowPartialSum hW T A B (idx k) ε δ s ω) t) atTop
      (𝓝 (matTimeIntegral (fun s ↦ δ • (clampedPredMatrix ℱ P T B s ω).map Complex.ofRealHom *
        paramFlow hW T A B ε δ s ω) t)) := by
  let X := paramFlow hW T A B ε δ
  let XN (N : ℕ) := paramFlowPartialSum hW T A B N ε δ
  have hB1 := (isBoundedProgMatrixProcess_def ℱ P T B ▸ hB).1
  have hB_meas : Measurable (Function.uncurry (clampedPredMatrix ℱ P T B)) :=
    ((isStronglyPredictable_clampedPredMatrix P T hB1).mono ℱ.predictable_le_prod).measurable
  have hmeas_B : Measurable (fun s : ℝ≥0 ↦ clampedPredMatrix ℱ P T B s ω) :=
    hB_meas.comp (measurable_id.prodMk measurable_const)
  have := isFiniteMeasure_nnvolume_Iic t
  have hint_Z (Z : ℝ≥0 → Matrix (Fin d) (Fin d) ℂ) (hZc : ContinuousOn Z (Icc 0 T)) :
      ∀ r c, IntegrableOn (fun s ↦
        (δ • (clampedPredMatrix ℱ P T B s ω).map Complex.ofRealHom * Z s) r c)
        (Iic t) nnvolume := by
    intro r c
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (Matrix.continuous_matrixFrobNorm.comp_continuousOn hZc)
    have hZc_meas : AEMeasurable (fun s : ℝ≥0 ↦ Z s) (nnvolume.restrict (Iic t)) :=
      (hZc.mono fun (s : ℝ≥0) (hs : s ∈ Iic t) ↦ ⟨zero_le, hs.trans ht⟩).aemeasurable
        measurableSet_Iic
    have hprod_meas : AEMeasurable (fun s : ℝ≥0 ↦
        (δ • (clampedPredMatrix ℱ P T B s ω).map Complex.ofRealHom * Z s) r c)
        (nnvolume.restrict (Iic t)) :=
      ((continuous_apply c).comp (continuous_apply r :
        Continuous (fun X : Matrix (Fin d) (Fin d) ℂ ↦ X r))).measurable.comp_aemeasurable
        (continuous_mul.measurable.comp_aemeasurable
          (((continuous_const_smul δ).comp continuous_map_ofRealMatrix).measurable.comp_aemeasurable
            hmeas_B.aemeasurable |>.prodMk hZc_meas))
    refine (integrable_const (‖δ‖ * procFrobSupNorm P T B * M)).mono'
      hprod_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with s hs
    calc ‖(δ • (clampedPredMatrix ℱ P T B s ω).map Complex.ofRealHom * Z s) r c‖
        ≤ Matrix.matrixFrobNorm (δ • (clampedPredMatrix ℱ P T B s ω).map Complex.ofRealHom * Z s) :=
          (Matrix.norm_apply_le_l2_opNorm _ r c).trans (Matrix.l2_opNorm_le_matrixFrobNorm _)
      _ ≤ ‖δ‖ * procFrobSupNorm P T B * M := by
          rw [Matrix.smul_mul, Matrix.matrixFrobNorm_smul]
          refine (mul_le_mul_of_nonneg_left ((frobNorm_mul_le _ _).trans (mul_le_mul
            ((frobNorm_ofReal_matrix _).symm ▸ (frobNorm_clampedPredMatrix_le ℱ P T B s ω).1)
            (by simpa [Real.norm_of_nonneg (Matrix.matrixFrobNorm_nonneg _)] using
              hM s ⟨zero_le, hs.trans ht⟩)
            (Matrix.matrixFrobNorm_nonneg _) (procFrobSupNorm_nonneg P T B)))
            (norm_nonneg δ)).trans_eq (mul_assoc _ _ _).symm
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hconst_lim : Tendsto (fun k ↦ ((t : ℝ) * (‖δ‖ * procFrobSupNorm P T B)) *
      sSup ((fun r ↦ Matrix.matrixFrobNorm (X r ω - XN (idx k) r ω)) '' Icc 0 T))
      atTop (𝓝 0) := by
    simpa using hlim_sup.const_mul ((t : ℝ) * (‖δ‖ * procFrobSupNorm P T B))
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hconst_lim
  rw [norm_sub_rev, ← matTimeIntegral_sub (hint_Z (fun s ↦ X s ω) hcX)
    (hint_Z (fun s ↦ XN (idx k) s ω) (hcXN (idx k)))]
  refine (Matrix.l2_opNorm_le_matrixFrobNorm _).trans ?_
  have hsub_eq : (fun s ↦ δ • (clampedPredMatrix ℱ P T B s ω).map Complex.ofRealHom * X s ω -
      δ • (clampedPredMatrix ℱ P T B s ω).map Complex.ofRealHom * XN (idx k) s ω) =
      fun s ↦ δ • (clampedPredMatrix ℱ P T B s ω).map Complex.ofRealHom *
        (X s ω - XN (idx k) s ω) := funext fun s ↦ (Matrix.mul_sub _ _ _).symm
  rw [hsub_eq]
  have hC_nn : 0 ≤ (‖δ‖ * procFrobSupNorm P T B) *
      sSup ((fun r ↦ Matrix.matrixFrobNorm (X r ω - XN (idx k) r ω)) '' Icc 0 T) :=
    mul_nonneg (mul_nonneg (norm_nonneg δ) (procFrobSupNorm_nonneg P T B))
      ((Matrix.matrixFrobNorm_nonneg _).trans (le_csSup (isCompact_Icc.image_of_continuousOn
        (Matrix.continuous_matrixFrobNorm.comp_continuousOn (hcX.sub (hcXN (idx k))))).bddAbove
        ⟨0, left_mem_Icc.mpr zero_le, rfl⟩))
  have hle := frobNorm_matTimeIntegral_le_mul_sup hC_nn
    (fun r c ↦ by
      rw [← nnvolume_restrict_Iic_eq_Ioc]
      exact (hint_Z (fun s ↦ X s ω - XN (idx k) s ω)
        (hcX.sub (hcXN (idx k))) r c).aestronglyMeasurable)
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
      rw [Matrix.smul_mul, Matrix.matrixFrobNorm_smul]
      refine (mul_le_mul_of_nonneg_left ((frobNorm_mul_le _ _).trans (mul_le_mul
        ((frobNorm_ofReal_matrix _).symm ▸ (frobNorm_clampedPredMatrix_le ℱ P T B s ω).1)
        (le_csSup (isCompact_Icc.image_of_continuousOn
          (Matrix.continuous_matrixFrobNorm.comp_continuousOn (hcX.sub (hcXN (idx k))))).bddAbove
          ⟨s, ⟨zero_le, hs.2.trans ht⟩, rfl⟩)
        (Matrix.matrixFrobNorm_nonneg _) (procFrobSupNorm_nonneg P T B)))
        (norm_nonneg δ)).trans_eq (mul_assoc _ _ _).symm)
  exact hle.trans_eq (mul_assoc _ _ _).symm

private lemma paramFlow_ito_tendsto {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    {T : ℝ≥0} {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (ε : ℂ)
    {X_pred : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℂ}
    {XN XN_raw : ℕ → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℂ}
    (hXN_clamped_eq : ∀ N j s ω,
      ε • (clampedPredMatrix ℱ P T (A j) s ω).map Complex.ofRealHom * XN N s ω =
      ε • (clampedPredMatrix ℱ P T (A j) s ω).map Complex.ofRealHom * XN_raw N s ω)
    {idx : ℕ → ℕ} {t : ℝ≥0} (ht : t ≤ T) {ω : Ω}
    (hdiff_re : ∀ N r c t,
      indepMultiIto hW (fun j s ω' ↦ Complex.reCLM ((ε • (clampedPredMatrix ℱ P T (A j) s ω').map
        Complex.ofRealHom * X_pred s ω') r c)) t ω -
      indepMultiIto hW (fun j s ω' ↦ Complex.reCLM ((ε • (clampedPredMatrix ℱ P T (A j) s ω').map
        Complex.ofRealHom * XN_raw N s ω') r c)) t ω =
      indepMultiIto hW (fun j s ω' ↦ Complex.reCLM ((ε • (clampedPredMatrix ℱ P T (A j) s ω').map
        Complex.ofRealHom * (X_pred s ω' - XN_raw N s ω')) r c)) t ω)
    (hdiff_im : ∀ N r c t,
      indepMultiIto hW (fun j s ω' ↦ Complex.imCLM ((ε • (clampedPredMatrix ℱ P T (A j) s ω').map
        Complex.ofRealHom * X_pred s ω') r c)) t ω -
      indepMultiIto hW (fun j s ω' ↦ Complex.imCLM ((ε • (clampedPredMatrix ℱ P T (A j) s ω').map
        Complex.ofRealHom * XN_raw N s ω') r c)) t ω =
      indepMultiIto hW (fun j s ω' ↦ Complex.imCLM ((ε • (clampedPredMatrix ℱ P T (A j) s ω').map
        Complex.ofRealHom * (X_pred s ω' - XN_raw N s ω')) r c)) t ω)
    (hc_re : ∀ N r c, Continuous fun s ↦ indepMultiIto hW (fun j s' ω' ↦
      Complex.reCLM ((ε • (clampedPredMatrix ℱ P T (A j) s' ω').map Complex.ofRealHom *
        (X_pred s' ω' - XN_raw N s' ω')) r c)) s ω)
    (hc_im : ∀ N r c, Continuous fun s ↦ indepMultiIto hW (fun j s' ω' ↦
      Complex.imCLM ((ε • (clampedPredMatrix ℱ P T (A j) s' ω').map Complex.ofRealHom *
        (X_pred s' ω' - XN_raw N s' ω')) r c)) s ω)
    (hlim0 : Tendsto (fun k ↦
      sSup ((fun r ↦ Matrix.matrixFrobNorm (matItoIntegral hW (fun j s ω' ↦
        ((ε • (clampedPredMatrix ℱ P T (A j) s ω').map Complex.ofRealHom *
          (X_pred s ω' - XN_raw (idx k) s ω')).map Complex.re)) r ω)) '' Icc 0 T) +
      sSup ((fun r ↦ Matrix.matrixFrobNorm (matItoIntegral hW (fun j s ω' ↦
        ((ε • (clampedPredMatrix ℱ P T (A j) s ω').map Complex.ofRealHom *
          (X_pred s ω' - XN_raw (idx k) s ω')).map Complex.im)) r ω)) '' Icc 0 T))
      atTop (𝓝 0)) :
    Tendsto (fun k ↦
      matItoIntegralComplex hW (fun j s ω' ↦
        ε • (clampedPredMatrix ℱ P T (A j) s ω').map Complex.ofRealHom *
          XN (idx k) s ω') t ω) atTop
      (𝓝 (matItoIntegralComplex hW (fun j s ω' ↦
        ε • (clampedPredMatrix ℱ P T (A j) s ω').map Complex.ofRealHom * X_pred s ω') t ω)) := by
  let σD (N : ℕ) (j : Fin q) (s : ℝ≥0) (ω' : Ω) : Matrix (Fin d) (Fin d) ℂ :=
    ε • (clampedPredMatrix ℱ P T (A j) s ω').map Complex.ofRealHom * (X_pred s ω' - XN_raw N s ω')
  let σD_re (N : ℕ) (j : Fin q) (s : ℝ≥0) (ω' : Ω) := (σD N j s ω').map Complex.re
  let σD_im (N : ℕ) (j : Fin q) (s : ℝ≥0) (ω' : Ω) := (σD N j s ω').map Complex.im
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hlim0
  rw [norm_sub_rev]
  refine (Matrix.l2_opNorm_le_matrixFrobNorm _).trans ?_
  have hsub_part (isRe : Bool) : (matItoIntegralComplex hW (fun j s ω' ↦
      ε • (clampedPredMatrix ℱ P T (A j) s ω').map Complex.ofRealHom * X_pred s ω') t ω -
      matItoIntegralComplex hW (fun j s ω' ↦
        ε • (clampedPredMatrix ℱ P T (A j) s ω').map Complex.ofRealHom *
          XN (idx k) s ω') t ω).map (if isRe then Complex.re else Complex.im) =
      matItoIntegral hW (if isRe then σD_re (idx k) else σD_im (idx k)) t ω := by
    ext r c
    simp only [Matrix.map_apply, Matrix.sub_apply, matItoIntegralComplex_apply,
      matItoIntegral_apply]
    have heq1 (φ : ℂ →L[ℝ] ℝ) : (fun j s ω' ↦ φ ((ε • (clampedPredMatrix ℱ P T (A j) s ω').map
        Complex.ofRealHom * XN (idx k) s ω') r c)) =
        fun j s ω' ↦ φ ((ε • (clampedPredMatrix ℱ P T (A j) s ω').map
          Complex.ofRealHom * XN_raw (idx k) s ω') r c) := by
      ext j s ω'; rw [hXN_clamped_eq (idx k) j s ω']
    cases isRe
    · simp only [Bool.false_eq_true, ↓reduceIte, Complex.sub_im, Complex.add_im, Complex.ofReal_im,
        Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add]
      simp_rw [← Complex.imCLM_apply]; rw [heq1, hdiff_im (idx k) r c t]
      simp only [σD_im, σD, Matrix.map_apply, Complex.imCLM_apply]
    · simp only [↓reduceIte, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_self, add_zero]
      simp_rw [← Complex.reCLM_apply]; rw [heq1, hdiff_re (idx k) r c t]
      simp only [σD_re, σD, Matrix.map_apply, Complex.reCLM_apply]
  refine (frobNorm_le_re_add_im _).trans ?_
  have hre_sub := hsub_part true
  have him_sub := hsub_part false
  simp only [↓reduceIte, Bool.false_eq_true] at hre_sub him_sub
  rw [hre_sub, him_sub]
  have hc_m (φ : ℂ →L[ℝ] ℝ) (σ : ℕ → Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
      (hσ : ∀ N a b j s ω', σ N j s ω' a b = φ ((ε • (clampedPredMatrix ℱ P T (A j) s ω').map
        Complex.ofRealHom * (X_pred s ω' - XN_raw N s ω')) a b))
      (hcφ : ∀ N r c, Continuous fun s ↦ indepMultiIto hW (fun j s' ω' ↦
        φ ((ε • (clampedPredMatrix ℱ P T (A j) s' ω').map Complex.ofRealHom *
          (X_pred s' ω' - XN_raw N s' ω')) r c)) s ω) :
      Continuous fun r ↦ matItoIntegral hW (σ (idx k)) r ω := by
    have heq : (fun r ↦ matItoIntegral hW (σ (idx k)) r ω) = fun r ↦ Matrix.of fun a b ↦
        indepMultiIto hW (fun j s ω' ↦ φ ((ε • (clampedPredMatrix ℱ P T (A j) s ω').map
          Complex.ofRealHom * (X_pred s ω' - XN_raw (idx k) s ω')) a b)) r ω := by
      ext r a b; simp [matItoIntegral_apply, hσ]
    rw [heq]; exact continuous_matrix fun a b ↦ hcφ (idx k) a b
  have hc_re_m := hc_m Complex.reCLM σD_re (fun _ _ _ _ _ _ ↦ rfl) hc_re
  have hc_im_m := hc_m Complex.imCLM σD_im (fun _ _ _ _ _ _ ↦ rfl) hc_im
  exact add_le_add
    (le_csSup (isCompact_Icc.image (Matrix.continuous_matrixFrobNorm.comp hc_re_m)).bddAbove
      ⟨t, ⟨zero_le, ht⟩, rfl⟩)
    (le_csSup (isCompact_Icc.image (Matrix.continuous_matrixFrobNorm.comp hc_im_m)).bddAbove
      ⟨t, ⟨zero_le, ht⟩, rfl⟩)

private lemma paramFlow_ae_integral_eq_aux {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j, IsBoundedProgMatrixProcess ℱ P T (A j))
    (hB : IsBoundedProgMatrixProcess ℱ P T B) (ε δ : ℂ)
    (X X_pred : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℂ)
    (XN XN_raw : ℕ → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℂ)
    (hX_cont : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ X t ω) (Icc 0 T))
    (hX_pred_sp : IsStronglyPredictable ℱ X_pred)
    (hXN_pred_sp : ∀ N, IsStronglyPredictable ℱ (XN_raw N))
    (hXN_eq_raw : ∀ N s ω, s ≤ T → XN N s ω = XN_raw N s ω)
    (hXN_clamped_eq : ∀ N j s ω,
      ε • (clampedPredMatrix ℱ P T (A j) s ω).map Complex.ofRealHom * XN N s ω =
      ε • (clampedPredMatrix ℱ P T (A j) s ω).map Complex.ofRealHom * XN_raw N s ω)
    (hX_lp2 : MemLp (fun ω ↦ sSup ((fun r ↦ Matrix.matrixFrobNorm (X r ω)) '' Icc 0 T)) 2 P)
    (hXN_lp2 : ∀ N, MemLp (fun ω ↦
      sSup ((fun r ↦ Matrix.matrixFrobNorm (XN N r ω)) '' Icc 0 T)) 2 P)
    (hD_tendsto2 : Tendsto (fun N ↦ eLpNorm (fun ω ↦
      sSup ((fun r ↦ Matrix.matrixFrobNorm (X r ω - XN N r ω)) '' Icc 0 T)) 2 P) atTop (𝓝 0))
    (hXp_eq : ∀ {ω}, ContinuousOn (fun t ↦ X t ω) (Icc 0 T) → ∀ {u}, u ≤ T → X_pred u ω = X u ω)
    (hXN_cont : ∀ N, ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ XN N t ω) (Icc 0 T))
    (hX_meas : ∀ r, Measurable (fun ω ↦ X r ω))
    (hXN_meas : ∀ N r, Measurable (fun ω ↦ XN N r ω))
    (hrec : ∀ N, ∀ᵐ ω ∂P, ∀ t ≤ T, XN (N + 1) t ω =
      1 + matTimeIntegral (fun s ↦ δ • (clampedPredMatrix ℱ P T B s ω).map Complex.ofRealHom *
        XN N s ω) t +
      matItoIntegralComplex hW (fun j s ω' ↦
        ε • (clampedPredMatrix ℱ P T (A j) s ω').map Complex.ofRealHom * XN N s ω') t ω)
    (h_local_eq :
      (∀ j : Fin q, ∀ φ : ℂ →L[ℝ] ℝ, (∀ z, ‖φ z‖ ≤ ‖z‖) → ∀ r c : Fin d,
        BrownianIntegrable ℱ P (fun s ω ↦ φ ((ε • (clampedPredMatrix ℱ P T (A j) s ω).map
          Complex.ofRealHom * X_pred s ω) r c))) →
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        matItoIntegralComplex hW (fun j s ω' ↦
          ε • (clampedPredMatrix ℱ P T (A j) s ω').map Complex.ofRealHom * X_pred s ω') t ω =
        matLocalItoIntegralComplex hW (paramDiffIntegrand ℱ T A ε X) t ω)
    (h_drift_tendsto : ∀ {ω : Ω} {idx : ℕ → ℕ} {t : ℝ≥0}, t ≤ T →
      ContinuousOn (fun s ↦ X s ω) (Icc 0 T) →
      (∀ N, ContinuousOn (fun s ↦ XN N s ω) (Icc 0 T)) →
      Tendsto (fun k ↦ sSup ((fun r ↦ Matrix.matrixFrobNorm
        (X r ω - XN (idx k) r ω)) '' Icc 0 T)) atTop (𝓝 0) →
      Tendsto (fun k ↦
        matTimeIntegral (fun s ↦ δ • (clampedPredMatrix ℱ P T B s ω).map Complex.ofRealHom *
          XN (idx k) s ω) t) atTop
        (𝓝 (matTimeIntegral (fun s ↦ δ • (clampedPredMatrix ℱ P T B s ω).map Complex.ofRealHom *
          X s ω) t))) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, X t ω =
      1 + matTimeIntegral (fun s ↦ δ • (B s ω).map Complex.ofRealHom * X s ω) t +
      matLocalItoIntegralComplex hW (paramDiffIntegrand ℱ T A ε X) t ω := by
  have := hW.isProbabilityMeasure
  let Dsup (N : ℕ) (ω : Ω) : ℝ :=
    sSup ((fun u ↦ Matrix.matrixFrobNorm (X u ω - XN N u ω)) '' Icc 0 T)
  have hD_nn (N : ℕ) (ω : Ω) : 0 ≤ Dsup N ω := by
    by_cases hb : BddAbove ((fun u ↦ Matrix.matrixFrobNorm (X u ω - XN N u ω)) '' Icc 0 T)
    · exact (Matrix.matrixFrobNorm_nonneg _).trans (le_csSup hb ⟨0, left_mem_Icc.mpr zero_le, rfl⟩)
    · dsimp only [Dsup]; rw [Real.sSup_of_not_bddAbove hb]
  have hD_aem (N : ℕ) : AEStronglyMeasurable (Dsup N) P := aestronglyMeasurable_sSup_frob_Icc
    (fun r _ ↦ (hX_meas r).sub (hXN_meas N r))
    ((hX_cont.and (hXN_cont N)).mono fun _ ⟨h1, h2⟩ ↦ h1.sub h2)
  have hD_lp (N : ℕ) : MemLp (Dsup N) 2 P := by
    refine (hX_lp2.add (hXN_lp2 N)).mono (hD_aem N) ?_
    filter_upwards [hX_cont, hXN_cont N] with ω hc1 hc2
    have hle : Dsup N ω ≤ sSup ((fun u ↦ Matrix.matrixFrobNorm (X u ω)) '' Icc 0 T) +
        sSup ((fun u ↦ Matrix.matrixFrobNorm (XN N u ω)) '' Icc 0 T) :=
      csSup_le ⟨_, ⟨0, left_mem_Icc.mpr zero_le, rfl⟩⟩ fun _ ⟨u, hu, hy⟩ ↦ hy ▸
        (frobNorm_sub_le _ _).trans (add_le_add
          (le_csSup (isCompact_Icc.image_of_continuousOn
            (Matrix.continuous_matrixFrobNorm.comp_continuousOn hc1)).bddAbove ⟨u, hu, rfl⟩)
          (le_csSup (isCompact_Icc.image_of_continuousOn
            (Matrix.continuous_matrixFrobNorm.comp_continuousOn hc2)).bddAbove ⟨u, hu, rfl⟩))
    rw [Pi.add_apply, Real.norm_of_nonneg (hD_nn N ω), Real.norm_of_nonneg ((hD_nn N ω).trans hle)]
    exact hle
  have hD_sq_int (N : ℕ) : Integrable (fun ω ↦ Dsup N ω ^ 2) P :=
    (memLp_two_iff_integrable_sq (hD_aem N)).mp (hD_lp N)
  have halg_eq : (⇑(algebraMap ℝ ℂ) : ℝ → ℂ) = ⇑Complex.ofRealHom := by ext x; simp
  have hbi_of {Z : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℂ}
      (hZ_sp : IsStronglyPredictable ℱ Z)
      (hZ_cont : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ Z t ω) (Icc 0 T))
      (hZ_sq : Integrable (fun ω ↦ sSup ((fun u ↦ Matrix.matrixFrobNorm (Z u ω)) '' Icc 0 T) ^ 2) P)
      (j : Fin q) (φ : ℂ →L[ℝ] ℝ) (hφ : ∀ z, ‖φ z‖ ≤ ‖z‖) (r c : Fin d) :
      BrownianIntegrable ℱ P (fun s ω ↦ φ ((ε • (clampedPredMatrix ℱ P T (A j) s ω).map
        Complex.ofRealHom * Z s ω) r c)) := by
    simpa only [halg_eq] using
      brownianIntegrable_clamped_mul_clm T (hA j) hZ_sp hZ_cont hZ_sq ε φ hφ r c
  have hX_pred_cont : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ X_pred t ω) (Icc 0 T) :=
    hX_cont.mono fun ω hcω ↦ hcω.congr fun u hu ↦ hXp_eq hcω hu.2
  have hXN_raw_cont (N : ℕ) : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ XN_raw N t ω) (Icc 0 T) :=
    (hXN_cont N).mono fun ω hω ↦ hω.congr fun u hu ↦ (hXN_eq_raw N u ω hu.2).symm
  have hbi_X := hbi_of (Z := X_pred) hX_pred_sp hX_pred_cont
    (((memLp_two_iff_integrable_sq hX_lp2.aestronglyMeasurable).mp hX_lp2).congr
      (hX_cont.mono fun ω hcω ↦ by
        dsimp only; congr 1; exact sSup_frobNorm_image_congr fun u hu ↦ (hXp_eq hcω hu.2).symm))
  have hbi_XN (N : ℕ) := hbi_of (Z := XN_raw N) (hXN_pred_sp N) (hXN_raw_cont N)
    (((memLp_two_iff_integrable_sq (hXN_lp2 N).aestronglyMeasurable).mp (hXN_lp2 N)).congr
      (.of_forall fun ω ↦ by
        dsimp only; congr 1; exact sSup_frobNorm_image_congr fun u hu ↦ hXN_eq_raw N u ω hu.2))
  have hD_pred_sp (N : ℕ) : IsStronglyPredictable ℱ (fun s ω ↦ X_pred s ω - XN_raw N s ω) :=
    hX_pred_sp.sub (hXN_pred_sp N)
  have hbi_D (N : ℕ) := hbi_of (Z := fun s ω ↦ X_pred s ω - XN_raw N s ω) (hD_pred_sp N)
    ((hX_pred_cont.and (hXN_raw_cont N)).mono fun _ ⟨h1, h2⟩ ↦ h1.sub h2)
    ((hD_sq_int N).congr (hX_cont.mono fun ω hcω ↦ by
      dsimp only; congr 1
      exact sSup_frobNorm_image_congr fun u hu ↦ by rw [hXp_eq hcω hu.2, hXN_eq_raw N u ω hu.2]))
  let σD (N : ℕ) (j : Fin q) (s : ℝ≥0) (ω : Ω) : Matrix (Fin d) (Fin d) ℂ :=
    ε • (clampedPredMatrix ℱ P T (A j) s ω).map Complex.ofRealHom * (X_pred s ω - XN_raw N s ω)
  let σD_re (N : ℕ) (j : Fin q) (s : ℝ≥0) (ω : Ω) := (σD N j s ω).map Complex.re
  let σD_im (N : ℕ) (j : Fin q) (s : ℝ≥0) (ω : Ω) := (σD N j s ω).map Complex.im
  have hσ_bd (isRe : Bool) (N : ℕ) (j : Fin q) :
      ∀ᵐ p : ℝ≥0 × Ω ∂((nnvolume.restrict (Ioc 0 T)).prod P),
        Matrix.matrixFrobNorm (if isRe then σD_re N j p.1 p.2 else σD_im N j p.1 p.2) ≤
          (‖ε‖ * procFrobSupNorm P T (A j)) * Dsup N p.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc),
      Measure.quasiMeasurePreserving_snd.ae (hX_cont.and (hXN_cont N))] with ⟨s, ω⟩ hs ⟨hc1, hc2⟩
    exact σD_frob_bound T (A j) ε hs.2 hc1 hc2 (by rw [hXp_eq hc1 hs.2, hXN_eq_raw N s ω hs.2]) isRe
  have hσD_re_bi (N : ℕ) (j : Fin q) (r c : Fin d) :
      BrownianIntegrable ℱ P (fun s ω ↦ σD_re N j s ω r c) := by
    simpa only [σD_re, σD, Matrix.map_apply, Complex.reCLM_apply] using
      hbi_D N j Complex.reCLM Complex.abs_re_le_norm r c
  have hσD_im_bi (N : ℕ) (j : Fin q) (r c : Fin d) :
      BrownianIntegrable ℱ P (fun s ω ↦ σD_im N j s ω r c) := by
    simpa only [σD_im, σD, Matrix.map_apply, Complex.imCLM_apply] using
      hbi_D N j Complex.imCLM Complex.abs_im_le_norm r c
  have hIto_err_tendsto := ito_err_tendsto_of_eLpNorm hW hc T
    (fun j ↦ ‖ε‖ * procFrobSupNorm P T (A j)) Dsup hD_nn hD_aem hD_sq_int hD_tendsto2
    σD_re σD_im hσD_re_bi hσD_im_bi
    (fun N j ↦ by simpa only [↓reduceIte] using hσ_bd true N j)
    (fun N j ↦ by simpa only [Bool.false_eq_true, ↓reduceIte] using hσ_bd false N j)
  have hIto_meas : TendstoInMeasure P (fun N ω ↦
      sSup ((fun r ↦ Matrix.matrixFrobNorm (matItoIntegral hW (σD_re N) r ω)) '' Icc 0 T) +
      sSup ((fun r ↦ Matrix.matrixFrobNorm (matItoIntegral hW (σD_im N) r ω)) '' Icc 0 T))
      atTop (0 : Ω → ℝ) :=
    tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero
      (by simpa only [sub_zero] using hIto_err_tendsto)
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := hIto_meas.exists_seq_tendsto_ae
  have hD_sub : TendstoInMeasure P (fun k ↦ Dsup (φ k)) atTop (0 : Ω → ℝ) :=
    tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (by
      dsimp only [Dsup]; simp only [sub_zero]; exact hD_tendsto2.comp hφ_mono.tendsto_atTop)
  obtain ⟨ψ, hψ_mono, hψ_ae⟩ := hD_sub.exists_seq_tendsto_ae
  have hD_sub1 : TendstoInMeasure P (fun k ↦ Dsup (φ (ψ k) + 1)) atTop (0 : Ω → ℝ) :=
    tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (by
      dsimp only [Dsup]; simp only [sub_zero]
      exact hD_tendsto2.comp ((tendsto_add_atTop_nat 1).comp (hφ_mono.comp hψ_mono).tendsto_atTop))
  obtain ⟨ρ, hρ_mono, hρ_ae⟩ := hD_sub1.exists_seq_tendsto_ae
  let idx (k : ℕ) : ℕ := φ (ψ (ρ k))
  have hIto_diff (ψL : ℂ →L[ℝ] ℝ) (hψL : ∀ z, ‖ψL z‖ ≤ ‖z‖) (N : ℕ) (r c : Fin d) :
      indepMultiIto hW (fun j s ω' ↦ ψL ((ε • (clampedPredMatrix ℱ P T (A j) s ω').map
        Complex.ofRealHom * (X_pred s ω' - XN_raw N s ω')) r c)) ≡ᵐ[P]
      fun t ω ↦ indepMultiIto hW (fun j s ω' ↦ ψL ((ε • (clampedPredMatrix ℱ P T (A j) s ω').map
        Complex.ofRealHom * X_pred s ω') r c)) t ω -
      indepMultiIto hW (fun j s ω' ↦ ψL ((ε • (clampedPredMatrix ℱ P T (A j) s ω').map
        Complex.ofRealHom * XN_raw N s ω') r c)) t ω := by
    have heq : (fun j s ω' ↦ ψL ((ε • (clampedPredMatrix ℱ P T (A j) s ω').map
        Complex.ofRealHom * (X_pred s ω' - XN_raw N s ω')) r c)) =
        fun j s ω' ↦ ψL ((ε • (clampedPredMatrix ℱ P T (A j) s ω').map Complex.ofRealHom *
          X_pred s ω') r c) - ψL ((ε • (clampedPredMatrix ℱ P T (A j) s ω').map
            Complex.ofRealHom * XN_raw N s ω') r c) := by
      ext j s ω'; rw [Matrix.mul_sub]; simp only [Matrix.sub_apply, map_sub]
    exact (indepMultiIto_sub_indist hW hc (fun j ↦ hbi_X j ψL hψL r c)
      (fun j ↦ hbi_XN N j ψL hψL r c)).mono fun ω h t ↦ by rw [heq]; exact h t
  have hdiff_all (ψL : ℂ →L[ℝ] ℝ) (hψL : ∀ z, ‖ψL z‖ ≤ ‖z‖) := ae_all_iff.mpr fun N ↦
    ae_all_iff.mpr fun r ↦ ae_all_iff.mpr fun c ↦ hIto_diff ψL hψL N r c
  have hc_all (ψL : ℂ →L[ℝ] ℝ) (hψL : ∀ z, ‖ψL z‖ ≤ ‖z‖) := ae_all_iff.mpr fun N ↦
    ae_all_iff.mpr fun r ↦ ae_all_iff.mpr fun c ↦
      hW.ae_continuous_indepMultiIto hc (fun j ↦ hbi_D N j ψL hψL r c)
  filter_upwards [ae_all_iff.mpr hrec,
    hdiff_all Complex.reCLM Complex.abs_re_le_norm, hdiff_all Complex.imCLM Complex.abs_im_le_norm,
    hc_all Complex.reCLM Complex.abs_re_le_norm, hc_all Complex.imCLM Complex.abs_im_le_norm,
    h_local_eq hbi_X, ae_progToPred_eq_clamped_and_self hB, hX_cont,
    ae_all_iff.mpr hXN_cont, hφ_ae, hψ_ae, hρ_ae]
    with ω hrec_ω hdiff_re hdiff_im hc_re hc_im hloc_ω hBeq hcX hcXN hφ_ω hψ_ω hρ_ω
  intro t ht
  have hdrift_swap : matTimeIntegral (fun s ↦ δ • (B s ω).map Complex.ofRealHom * X s ω) t =
      matTimeIntegral (fun s ↦ δ • (clampedPredMatrix ℱ P T B s ω).map Complex.ofRealHom *
        X s ω) t := by
    refine matTimeIntegral_congr_ae ?_
    rw [ae_restrict_iff' measurableSet_Icc] at hBeq
    change ∀ᵐ s ∂(nnvolume.restrict (Iic t)), _
    rw [ae_restrict_iff' measurableSet_Iic]
    filter_upwards [hBeq] with s hs hst; rw [(hs ⟨zero_le, hst.trans ht⟩).2]
  rw [hdrift_swap, ← hloc_ω t]
  have hρ_lim : Tendsto (fun k ↦ sSup ((fun u ↦ Matrix.matrixFrobNorm
      (X u ω - XN (idx k + 1) u ω)) '' Icc 0 T)) atTop (𝓝 0) := by
    simpa only [Dsup, idx, Pi.zero_apply] using hρ_ω
  have hψ_lim : Tendsto (fun k ↦ sSup ((fun u ↦ Matrix.matrixFrobNorm
      (X u ω - XN (idx k) u ω)) '' Icc 0 T)) atTop (𝓝 0) := by
    simpa only [Dsup, idx, Pi.zero_apply, Function.comp_def] using
      hψ_ω.comp hρ_mono.tendsto_atTop
  have hφ_lim : Tendsto (fun k ↦
      sSup ((fun r ↦ Matrix.matrixFrobNorm (matItoIntegral hW (fun j s ω' ↦
        ((ε • (clampedPredMatrix ℱ P T (A j) s ω').map Complex.ofRealHom *
          (X_pred s ω' - XN_raw (idx k) s ω')).map Complex.re)) r ω)) '' Icc 0 T) +
      sSup ((fun r ↦ Matrix.matrixFrobNorm (matItoIntegral hW (fun j s ω' ↦
        ((ε • (clampedPredMatrix ℱ P T (A j) s ω').map Complex.ofRealHom *
          (X_pred s ω' - XN_raw (idx k) s ω')).map Complex.im)) r ω)) '' Icc 0 T))
      atTop (𝓝 0) := by
    simpa only [σD_re, σD_im, σD, idx, Pi.zero_apply, Function.comp_def] using
      (hφ_ω.comp hψ_mono.tendsto_atTop).comp hρ_mono.tendsto_atTop
  have hlim_lhs : Tendsto (fun k ↦ XN (idx k + 1) t ω) atTop (𝓝 (X t ω)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hρ_lim
    rw [norm_sub_rev]
    refine (Matrix.l2_opNorm_le_matrixFrobNorm _).trans (le_csSup ?_ ⟨t, ⟨zero_le, ht⟩, rfl⟩)
    exact (isCompact_Icc.image_of_continuousOn
      (Matrix.continuous_matrixFrobNorm.comp_continuousOn (hcX.sub (hcXN (idx k + 1))))).bddAbove
  have hlim_drift := h_drift_tendsto ht hcX hcXN hψ_lim
  have hlim_ito := paramFlow_ito_tendsto hW ε hXN_clamped_eq ht
    (fun N r c t ↦ (hdiff_re N r c t).symm) (fun N r c t ↦ (hdiff_im N r c t).symm)
    hc_re hc_im hφ_lim
  have hlim_rhs :=
    ((tendsto_const_nhds (x := (1 : Matrix (Fin d) (Fin d) ℂ))).add hlim_drift).add hlim_ito
  have heq_seq : (fun k ↦ XN (idx k + 1) t ω) = fun k ↦
      1 + matTimeIntegral (fun s ↦ δ • (clampedPredMatrix ℱ P T B s ω).map Complex.ofRealHom *
        XN (idx k) s ω) t +
      matItoIntegralComplex hW (fun j s ω' ↦
        ε • (clampedPredMatrix ℱ P T (A j) s ω').map Complex.ofRealHom * XN (idx k) s ω') t ω :=
    funext fun k ↦ hrec_ω (idx k) t ht
  rw [heq_seq] at hlim_lhs
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

/-- Strong existence for the complex-parameter linear matrix Itô SDE
`\label{eq:SDE_linear_eps}`: `paramFlow hW T A B ε δ` satisfies `IsParamLinearSDESolution`. -/
theorem paramFlow_isParamLinearSDESolution {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {d q : ℕ} {W : Fin q → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P) (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {T : ℝ≥0} {A : Fin q → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ j, IsBoundedProgMatrixProcess ℱ P T (A j))
    (hB : IsBoundedProgMatrixProcess ℱ P T B) (ε δ : ℂ) :
    IsParamLinearSDESolution ℱ P hW T A B ε δ (paramFlow hW T A B ε δ) := by
  let X := paramFlow hW T A B ε δ
  let X_pred := predictableLeftSample (fun u ω ↦ X (min u T) ω)
  let XN (N : ℕ) := paramFlowPartialSum hW T A B N ε δ
  let SN (N : ℕ) := (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun p ↦ p.1 + p.2 ≤ N)
  let XN_raw (N : ℕ) (s : ℝ≥0) (ω : Ω) : Matrix (Fin d) (Fin d) ℂ :=
    ∑ p ∈ SN N, (ε ^ p.1 * δ ^ p.2) •
      (picardBivCoeff hW T A B p.1 p.2 s ω).map Complex.ofRealHom
  have hX_ad : ∀ t ≤ T, Measurable[ℱ t] (X t) := fun t _ ↦ measurable_paramFlow hW hc hA hB ε δ t
  have hae_reg := ae_summable_and_continuous_paramFlow hW hc hA hB
  have hX_cont : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ X t ω) (Icc 0 T) :=
    hae_reg.mono fun ω hω ↦ (hω.2.2.1.comp (continuous_id.prodMk
      (continuous_const (y := WithLp.toLp 2 (ε, δ))))).continuousOn
  refine ⟨hX_ad, hX_cont, ?_⟩
  obtain ⟨hX_lp, hXN_lp, hD_tendsto⟩ :=
    paramFlow_memLp_partialSum_tendsto hW hc hA hB (m := 1) le_rfl le_rfl ε δ
  have hXN_eq_raw (N : ℕ) (s : ℝ≥0) (ω : Ω) (hs : s ≤ T) : XN N s ω = XN_raw N s ω := by
    simp only [XN, XN_raw, SN, paramFlowPartialSum_def, min_eq_left hs]
  exact paramFlow_ae_integral_eq_aux hW hc hA hB ε δ X X_pred XN XN_raw hX_cont
    (isStronglyPredictable_predictableLeftSample fun t ↦
      ((measurable_paramFlow hW hc hA hB ε δ (min t T)).mono
        (ℱ.mono (min_le_left t T)) le_rfl).stronglyMeasurable)
    (fun N ↦ by
      let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      change StronglyMeasurable[ℱ.predictable] fun x : ℝ≥0 × Ω ↦ ∑ p ∈ SN N,
        (ε ^ p.1 * δ ^ p.2) • (picardBivCoeff hW T A B p.1 p.2 x.1 x.2).map Complex.ofRealHom
      exact Finset.stronglyMeasurable_fun_sum (SN N) fun (p : ℕ × ℕ) _ ↦
        ((continuous_const_smul (ε ^ p.1 * δ ^ p.2)).comp
          continuous_map_ofRealMatrix).comp_stronglyMeasurable
          (isStronglyPredictable_picardBivCoeff hW hc hA hB p.1 p.2))
    hXN_eq_raw
    (fun N j s ω ↦ by
      by_cases hs : s ≤ T
      · rw [hXN_eq_raw N s ω hs]
      · simp [(frobNorm_clampedPredMatrix_le ℱ P T (A j) s ω).2 (not_le.mp hs)])
    (by dsimp only [X]; simpa only [Nat.mul_one, Nat.cast_ofNat] using hX_lp)
    (fun N ↦ by dsimp only [XN]; simpa only [Nat.mul_one, Nat.cast_ofNat] using hXN_lp N)
    (by dsimp only [X, XN]; simpa only [Nat.mul_one, Nat.cast_ofNat] using hD_tendsto)
    (fun {ω} hcω {u} hu ↦ by
      have hc_cap : Continuous (fun v : ℝ≥0 ↦ X (min v T) ω) :=
        hcω.comp_continuous (continuous_id.min continuous_const) fun v ↦ ⟨zero_le, min_le_right v T⟩
      dsimp only [X_pred]; rw [predictableLeftSample_eq_of_continuous hc_cap u, min_eq_left hu])
    (fun N ↦ by
      simp_rw [XN, paramFlowPartialSum_def]
      exact hae_reg.mono fun ω hω ↦ (continuous_finsetSum _ fun p _ ↦
        ((continuous_const_smul (ε ^ p.1 * δ ^ p.2)).comp continuous_map_ofRealMatrix).comp
          ((hω.2.1 p.1 p.2).comp (continuous_id.min continuous_const))).continuousOn)
    (fun r ↦ (measurable_paramFlow hW hc hA hB ε δ r).mono (ℱ.le r) le_rfl)
    (fun N r ↦ by
      rw [show XN N r = fun ω ↦ ∑ p ∈ SN N, (ε ^ p.1 * δ ^ p.2) •
          (picardBivCoeff hW T A B p.1 p.2 (min r T) ω).map Complex.ofRealHom from
        funext fun ω ↦ paramFlowPartialSum_def hW T A B N ε δ r ω]
      exact Finset.measurable_fun_sum _ fun p _ ↦
        (continuous_const_smul (ε ^ p.1 * δ ^ p.2)).measurable.comp
          (continuous_map_ofRealMatrix.measurable.comp
            (((isStronglyPredictable_picardBivCoeff hW hc hA hB p.1 p.2).stronglyAdapted
              (min r T)).mono (ℱ.le _) |>.measurable)))
    (fun N ↦ ae_partialSum_succ_clamped_eq hW hc hA hB N ε δ)
    (paramFlow_local_ito_eq hW hc hA ε δ hX_ad hX_cont)
    (fun {_ _ _} ht hcX hcXN hlim ↦ paramFlow_drift_tendsto hW hB ε δ ht hcX hcXN hlim)

end Papers.arxiv_2001_01098

end
end
