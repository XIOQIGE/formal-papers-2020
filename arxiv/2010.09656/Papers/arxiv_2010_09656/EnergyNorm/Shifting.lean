module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Philip A. Etter and Lexing Ying, "Operator shifting for noisy elliptic systems" (preprint
   title "Operator Augmentation for Noisy Elliptic Systems"), arXiv:2010.09656,
   https://arxiv.org/abs/2010.09656, DOI https://doi.org/10.1007/s40687-023-00414-x. Original
   paper copyright (c) 2023 Philip A. Etter and Lexing Ying, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2010_09656.Defs
public import Papers.arxiv_2010_09656.LoewnerInversion
public import Papers.arxiv_2010_09656.SemiBayesian

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Operator Shifting in the Energy Norm (Section 6: Theorem 6.1 & Corollary 6.2)

Formalization of Section 6 (Operator Shifting in the Energy Norm) of Philip A. Etter and Lexing
Ying, *Operator Shifting for Noisy Elliptic Systems* (`arXiv:2010.09656v5`):

1. **General energy-norm operator shifting** (Theorem 6.1, `full_operator_augmentation_energy`):
   For any matrix `C` satisfying the energy-norm compatibility conditions $\mathbf{R} \mathbf{C}^T$
   symmetric PSD and nonzero, the shift $\hat{\mathbf{K}} = \hat{\mathbf{A}}^{-1} \mathbf{C}$ has
   optimal factor $\beta^*$ satisfying
   $$0 \le \frac{\mathcal{E}_{\mathbf{A}, \mathbf{R}\mathbf{C}^T}(\hat{\mathbf{A}}^{-1})}
   {\mathbb{E}\|\hat{\mathbf{A}}^{-1}\|^2_{\mathbf{A}, \mathbf{C}\mathbf{R}\mathbf{C}^T}}
   \le \beta^* \le
   \sqrt{\frac{\mathcal{E}_{\mathbf{A}, \mathbf{R}}(\hat{\mathbf{A}}^{-1})}
   {\mathbb{E}\|\hat{\mathbf{A}}^{-1}\|^2_{\mathbf{A}, \mathbf{C}\mathbf{R}\mathbf{C}^T}}},$$
   and achieves the optimal relative energy error reduction bound.
2. **Identity shift specialization** (Corollary 6.2, `energy_operator_augmentation_id`):
   When $\mathbf{C} = \mathbf{I}$ ($\hat{\mathbf{K}} = \hat{\mathbf{A}}^{-1}$), the full chain
   $$0 \le \frac{\mathcal{E}_{\mathbf{A}, \mathbf{R}}(\hat{\mathbf{A}}^{-1})}
   {\mathbb{E}\|\hat{\mathbf{A}}^{-1}\|^2_{\mathbf{A}, \mathbf{R}}}
   \le \beta^* \le
   \sqrt{\frac{\mathcal{E}_{\mathbf{A}, \mathbf{R}}(\hat{\mathbf{A}}^{-1})}
   {\mathbb{E}\|\hat{\mathbf{A}}^{-1}\|^2_{\mathbf{A}, \mathbf{R}}}} \le 1$$
   and relative energy error reduction hold unconditionally.
3. **Counterexamples to local defects in literal Theorem 6.1**:
   - `literalThm6_1_scaling_counterexample`: scaling $\mathbf{C} = \frac{1}{10}\mathbf{I}$ gives
     $\beta^* = 4 > 1$, showing the leftmost $1 \ge \sqrt{\cdots}$ bound holds for
     $\mathbf{C} = \mathbf{I}$ (Corollary 6.2) but fails for general compatible $\mathbf{C}$.
   - `literalThm6_1_transpose_counterexample`: non-symmetric compatible $\mathbf{C}$ on
     $\mathbb{R}^{2 \times 2}$ witnesses $\mathbf{C}\mathbf{R}\mathbf{C}^T \neq
     \mathbf{C}^T\mathbf{R}\mathbf{C}$ and $\|\hat{\mathbf{A}}^{-1}\mathbf{C}\|^2_{\mathbf{A},
     \mathbf{R}} = \|\hat{\mathbf{A}}^{-1}\|^2_{\mathbf{A}, \mathbf{C}\mathbf{R}\mathbf{C}^T}
     \neq \|\hat{\mathbf{A}}^{-1}\|^2_{\mathbf{A}, \mathbf{C}^T\mathbf{R}\mathbf{C}}$.

## Source correspondence

- `ex_article.tex` (`arXiv:2010.09656v5`):
  Section 6 (lines 585–653), Theorem 6.1 (lines 605–638), Corollary 6.2 (lines 642–652).

## Formalization notes

- Theorem 6.1 (`ex_article.tex:608, 612`) writes $\mathbf{C}^T \mathbf{R} \mathbf{C}$ in the
  denominator subscript where the identity $\|\hat{\mathbf{A}}^{-1}\mathbf{C}\|^2_{\mathbf{A},
  \mathbf{R}} = \|\hat{\mathbf{A}}^{-1}\|^2_{\mathbf{A}, \mathbf{C}\mathbf{R}\mathbf{C}^T}$
  yields $\mathbf{C} \mathbf{R} \mathbf{C}^T$ (`literalThm6_1_transpose_counterexample`), and
  includes a leftmost $1 \ge \sqrt{\cdots}$ bound that fails for scaled $\mathbf{C} \neq \mathbf{I}$
  (`literalThm6_1_scaling_counterexample`). Both hold verbatim when $\mathbf{C} = \mathbf{I}$
  (Corollary 6.2).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped MatrixOrder Matrix.Norms.Frobenius

namespace Papers.arxiv_2010_09656

section EnergyShifting

variable {Ω ι : Type*} [Fintype ι] [MeasurableSpace Ω]

omit [Fintype ι] in
private lemma hermitian_transpose_eq_self' {M : Matrix ι ι ℝ} (hM : M.IsHermitian) : Mᵀ = M := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hM.eq

private lemma memLp_mul_right' {μ : Measure Ω} {M : Ω → Matrix ι ι ℝ}
    (hM : ∀ i j, MemLp (fun ω ↦ M ω i j) 2 μ) (C : Matrix ι ι ℝ) (i j : ι) :
    MemLp (fun ω ↦ (M ω * C) i j) 2 μ := by
  simp only [Matrix.mul_apply]
  exact memLp_finsetSum _ fun l _ ↦ (hM i l).mul_const (C l j)

private lemma memLp_left_mul_right' {μ : Measure Ω} {M : Ω → Matrix ι ι ℝ}
    (hM : ∀ i j, MemLp (fun ω ↦ M ω i j) 2 μ) (L K : Matrix ι ι ℝ) (i j : ι) :
    MemLp (fun ω ↦ (L * M ω * K) i j) 2 μ := by
  simp only [Matrix.mul_apply]
  refine memLp_finsetSum _ fun l _ ↦ ?_
  simp_rw [Finset.sum_mul]
  exact memLp_finsetSum _ fun k _ ↦ ((hM k l).const_mul (L i k)).mul_const (K l j)

private lemma opNormSq_energy_compat_pos_of_posDef {R A C X : Matrix ι ι ℝ}
    (hR : R.PosSemidef) (hA : A.PosDef) (hM_psd : (R * Cᵀ).PosSemidef) (hM_ne : R * Cᵀ ≠ 0)
    (hX : X.PosDef) :
    0 < opNormSq A (C * R * Cᵀ) X := by
  classical
  have hpull : opNormSq A (C * R * Cᵀ) X = opNormSq A R (X * C) := by
    have h := opNormSq_mul_left_right A R 1 C X
    simpa only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one] using h.symm
  rw [hpull, opNormSq_eq_frobeniusNorm_sq hA.posSemidef hR]
  refine sq_pos_of_pos (norm_pos_iff.mpr ?_)
  intro hF0
  have h1 : CFC.sqrt A * X * (C * R) = 0 := by
    have hmul := congrArg (· * CFC.sqrt R) hF0
    rw [Matrix.zero_mul] at hmul
    calc CFC.sqrt A * X * (C * R)
        = CFC.sqrt A * (X * C) * (CFC.sqrt R * CFC.sqrt R) := by
            rw [CFC.sqrt_mul_sqrt_self R hR.nonneg]; simp only [Matrix.mul_assoc]
      _ = (CFC.sqrt A * (X * C) * CFC.sqrt R) * CFC.sqrt R := by simp only [Matrix.mul_assoc]
      _ = 0 := hmul
  obtain ⟨uA, huA⟩ := hA.isStrictlyPositive.isUnit_cfcSqrt A
  obtain ⟨uX, huX⟩ := hX.isUnit
  have h2 : X * (C * R) = 0 := by
    have hmul := congrArg ((↑uA⁻¹ : Matrix ι ι ℝ) * ·) h1
    simp only [Matrix.mul_zero, ← Matrix.mul_assoc] at hmul
    rw [← huA, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul] at hmul
    simpa only [Matrix.mul_assoc] using hmul
  have hCR0 : C * R = 0 := by
    have hmul := congrArg ((↑uX⁻¹ : Matrix ι ι ℝ) * ·) h2
    rwa [Matrix.mul_zero, ← Matrix.mul_assoc, ← huX, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, Matrix.one_mul] at hmul
  have hRt : Rᵀ = R := hermitian_transpose_eq_self' hR.isHermitian
  have hMt : (R * Cᵀ)ᵀ = R * Cᵀ := hermitian_transpose_eq_self' hM_psd.isHermitian
  have hM_eq : R * Cᵀ = C * R := by
    calc R * Cᵀ = (R * Cᵀ)ᵀ := hMt.symm
      _ = C * R := by rw [Matrix.transpose_mul, Matrix.transpose_transpose, hRt]
  exact hM_ne (hM_eq.trans hCR0)

variable [DecidableEq ι]

/-- Strict positivity of the energy-norm denominator
$\mathbb{E}[\|\hat{\mathbf{A}}^{-1}\|^2_{\mathbf{A}, \mathbf{C}\mathbf{R}\mathbf{C}^T}]$ under
the compatibility conditions of Theorem 6.1 ($\mathbf{R}\mathbf{C}^T \succeq \mathbf{0}$,
$\mathbf{R}\mathbf{C}^T \neq \mathbf{0}$). -/
theorem integral_opNormSq_energy_compat_pos {μ : Measure Ω} [IsProbabilityMeasure μ]
    {R A C : Matrix ι ι ℝ} (hR : R.PosSemidef) (hA : A.PosDef)
    (hM_psd : (R * Cᵀ).PosSemidef) (hM_ne : R * Cᵀ ≠ 0)
    {Ahat : Ω → Matrix ι ι ℝ} (hAhat_ae : ∀ᵐ ω ∂μ, (Ahat ω).PosDef)
    (hAhat_inv_memLp : ∀ i j, MemLp (fun ω ↦ (Ahat ω)⁻¹ i j) 2 μ) :
    0 < ∫ ω, opNormSq A (C * R * Cᵀ) (Ahat ω)⁻¹ ∂μ := by
  let F : Ω → Matrix ι ι ℝ := fun ω ↦ CFC.sqrt A * ((Ahat ω)⁻¹ * C) * CFC.sqrt R
  have hpt_eq : (fun ω ↦ opNormSq A (C * R * Cᵀ) (Ahat ω)⁻¹) = fun ω ↦ ‖F ω‖ ^ 2 :=
    funext fun ω ↦ by
      have h := opNormSq_mul_left_right A R 1 C (Ahat ω)⁻¹
      simp only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one] at h
      rw [← h, opNormSq_eq_frobeniusNorm_sq hA.posSemidef hR]
  have hden_int : Integrable (fun ω ↦ opNormSq A (C * R * Cᵀ) (Ahat ω)⁻¹) μ := by
    rw [hpt_eq]
    have hF_memLp := memLp_left_mul_right' (memLp_mul_right' hAhat_inv_memLp C)
      (CFC.sqrt A) (CFC.sqrt R)
    have hFtF := fun i j ↦ integrable_transpose_mul_mul_of_memLp (1 : Matrix ι ι ℝ)
      hF_memLp hF_memLp i j
    simp_rw [frobeniusNorm_sq_eq_trace_transpose_mul]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_one] at hFtF ⊢
    exact integrable_finsetSum _ fun i _ ↦ hFtF i i
  have hpos_ae : ∀ᵐ ω ∂μ, 0 < opNormSq A (C * R * Cᵀ) (Ahat ω)⁻¹ :=
    hAhat_ae.mono fun ω hω ↦ opNormSq_energy_compat_pos_of_posDef hR hA hM_psd hM_ne hω.inv
  rw [integral_pos_iff_support_of_nonneg_ae (hpos_ae.mono fun _ h ↦ h.le) hden_int]
  set S : Set Ω := Function.support fun ω ↦ opNormSq A (C * R * Cᵀ) (Ahat ω)⁻¹
  have hcompl : μ Sᶜ = 0 := by
    rw [ae_iff] at hpos_ae
    refine measure_mono_null (fun ω hω ↦ ?_) hpos_ae
    simp only [S, Set.mem_compl_iff, Function.mem_support, not_not] at hω
    change ¬0 < opNormSq A (C * R * Cᵀ) (Ahat ω)⁻¹
    rw [hω]; exact lt_irrefl 0
  have h1 : (1 : ENNReal) ≤ μ S := by
    calc (1 : ENNReal) = μ Set.univ := measure_univ.symm
      _ ≤ μ S + μ Sᶜ := by simpa only [Set.union_compl_self] using measure_union_le S Sᶜ
      _ = μ S := by rw [hcompl, add_zero]
  exact lt_of_lt_of_le zero_lt_one h1

/-- **Operator Shifting in the Energy Norm** (Theorem 6.1, `ex_article.tex:605-638`):
Under the assumptions of Section 3 (`A` positive definite, `Ahat` a.s. positive definite with
$\mathbb{E}[\hat{\mathbf{A}}] \preceq \mathbf{A}$ and entrywise $L^2$ inverse), square-integrable
prior `P` with autocorrelation $\mathbf{R} = \mathrm{autoCorMatrix}(P)$, and matrix `C` satisfying
$\mathbf{R}\mathbf{C}^T \succeq \mathbf{0}$ and $\mathbf{R}\mathbf{C}^T \neq \mathbf{0}$, the
energy-norm shift $\hat{\mathbf{K}} = \hat{\mathbf{A}}^{-1}\mathbf{C}$ has optimal shift factor
$\beta^* = \mathrm{optAugFacBayes}$ satisfying:
$$0 \le \frac{\mathcal{E}_{\mathbf{A}, \mathbf{R}\mathbf{C}^T}(\hat{\mathbf{A}}^{-1})}
{\mathbb{E}\|\hat{\mathbf{A}}^{-1}\|^2_{\mathbf{A}, \mathbf{C}\mathbf{R}\mathbf{C}^T}}
\le \beta^* \le
\sqrt{\frac{\mathcal{E}_{\mathbf{A}, \mathbf{R}}(\hat{\mathbf{A}}^{-1})}
{\mathbb{E}\|\hat{\mathbf{A}}^{-1}\|^2_{\mathbf{A}, \mathbf{C}\mathbf{R}\mathbf{C}^T}}},$$
minimizing energy-norm `bayesError` (equivalently `opMSE`), and achieving the relative energy
error reduction bound. (See `literalThm6_1_transpose_counterexample` and
`literalThm6_1_scaling_counterexample` for the $\mathbf{C}\mathbf{R}\mathbf{C}^T$ denominator
subscript repair and the failure of $1 \ge \sqrt{\cdots}$ for scaled $\mathbf{C} \neq \mathbf{I}$.)
-/
theorem full_operator_augmentation_energy {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Measure (EuclideanSpace ℝ ι)} (hP : MemLp id 2 P)
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {Ahat : Ω → Matrix ι ι ℝ}
    (hAhat_ae : ∀ᵐ ω ∂μ, (Ahat ω).PosDef)
    (hAhat_int : ∀ i j, Integrable (fun ω ↦ Ahat ω i j) μ)
    (hAhat_inv_memLp : ∀ i j, MemLp (fun ω ↦ (Ahat ω)⁻¹ i j) 2 μ)
    (hle : expectedMatrix μ Ahat ≤ A)
    {C : Matrix ι ι ℝ}
    (hM_psd : (autoCorMatrix P * Cᵀ).PosSemidef)
    (hM_ne : autoCorMatrix P * Cᵀ ≠ 0) :
    let R := autoCorMatrix P
    let Khat : Ω → Matrix ι ι ℝ := fun ω ↦ (Ahat ω)⁻¹ * C
    let den : ℝ := ∫ ω, opNormSq A (C * R * Cᵀ) (Ahat ω)⁻¹ ∂μ
    let errM : ℝ := opMSE μ (fun ω ↦ (Ahat ω)⁻¹) A⁻¹ A (R * Cᵀ)
    let err0 : ℝ := opMSE μ (fun ω ↦ (Ahat ω)⁻¹) A⁻¹ A R
    let β_opt : ℝ := optAugFacBayes P μ Ahat Khat A A
    0 < den ∧
      0 ≤ errM / den ∧
      errM / den ≤ β_opt ∧
      β_opt ≤ Real.sqrt (err0 / den) ∧
      IsLeast (Set.range fun beta ↦ bayesError P μ Ahat Khat A A beta)
        (bayesError P μ Ahat Khat A A β_opt) ∧
      IsGreatest
        (Set.range fun beta ↦
          (bayesError P μ Ahat Khat A A 0 - bayesError P μ Ahat Khat A A beta) /
            bayesError P μ Ahat Khat A A 0)
        ((bayesError P μ Ahat Khat A A 0 - bayesError P μ Ahat Khat A A β_opt) /
          bayesError P μ Ahat Khat A A 0) ∧
      errM ^ 2 / (den * err0) ≤
        (err0 - opMSE μ (fun ω ↦ augInverse (Ahat ω) (Khat ω) β_opt) A⁻¹ A R) / err0 := by
  intro R Khat den errM err0 β_opt
  set M := R * Cᵀ
  let _ : Invertible A := hA.isUnit.invertible
  have hR_psd := posSemidef_autoCorMatrix hP
  have hAhat_inv_int : ∀ i j, Integrable (fun ω ↦ (Ahat ω)⁻¹ i j) μ := fun i j ↦
    (hAhat_inv_memLp i j).integrable one_le_two
  have hKhat_memLp := memLp_mul_right' hAhat_inv_memLp C
  have hdiff_memLp : ∀ i j, MemLp (fun ω ↦ ((Ahat ω)⁻¹ - A⁻¹) i j) 2 μ := fun i j ↦
    (hAhat_inv_memLp i j).sub (memLp_const _)
  have hden_pos : 0 < den :=
    integral_opNormSq_energy_compat_pos hR_psd hA hM_psd hM_ne hAhat_ae hAhat_inv_memLp
  have hden_eq :
      ∫ ω, (CFC.sqrt R * (Khat ω)ᵀ * A * Khat ω * CFC.sqrt R).trace ∂μ = den := by
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only
    have hpull := opNormSq_mul_left_right A R 1 C (Ahat ω)⁻¹
    simp only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one] at hpull
    rw [← hpull, opNormSq_def, ← hR_psd.trace_sqrt_mul_mul_sqrt]
    simp only [R, Khat, Matrix.mul_assoc]
  have hden_bayes_pos :
      0 < ∫ ω, (CFC.sqrt R * (Khat ω)ᵀ * A * Khat ω * CFC.sqrt R).trace ∂μ := by rwa [hden_eq]
  have hnum_eq_opInner :
      ∫ ω, (CFC.sqrt R * (Khat ω)ᵀ * A * ((Ahat ω)⁻¹ - A⁻¹) * CFC.sqrt R).trace ∂μ =
        ∫ ω, opInner A M (Ahat ω)⁻¹ ((Ahat ω)⁻¹ - A⁻¹) ∂μ := by
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only
    have hpull := opInner_mul_left_right A R 1 C (Ahat ω)⁻¹ ((Ahat ω)⁻¹ - A⁻¹)
    simp only [Matrix.one_mul, Matrix.transpose_one] at hpull
    calc (CFC.sqrt R * (Khat ω)ᵀ * A * ((Ahat ω)⁻¹ - A⁻¹) * CFC.sqrt R).trace
        = opInner A R (Khat ω) ((Ahat ω)⁻¹ - A⁻¹) := by
            rw [opInner_def, ← hR_psd.trace_sqrt_mul_mul_sqrt]
            simp only [R, Matrix.mul_assoc]
      _ = opInner A M (Ahat ω)⁻¹ ((Ahat ω)⁻¹ - A⁻¹) := hpull
  have hcross_int : Integrable (fun ω ↦ opInner A M A⁻¹ ((Ahat ω)⁻¹ - A⁻¹)) μ := by
    have hAinv_t : (A⁻¹)ᵀ = A⁻¹ := hermitian_transpose_eq_self' hA.inv.isHermitian
    have hpt : (fun ω ↦ opInner A M A⁻¹ ((Ahat ω)⁻¹ - A⁻¹)) =
        fun ω ↦ (((Ahat ω)⁻¹ - A⁻¹) * M).trace := funext fun ω ↦ by
      simp only [opInner_def, hAinv_t, Matrix.inv_mul_of_invertible, Matrix.one_mul]
    rw [hpt]
    have h1 : ∀ i j, Integrable (fun ω ↦ (((Ahat ω)⁻¹ - A⁻¹) * M) i j) μ := fun i j ↦ by
      simp only [Matrix.mul_apply]
      exact integrable_finsetSum _ fun l _ ↦
        ((hdiff_memLp i l).integrable one_le_two).mul_const (M l j)
    simp only [Matrix.trace, Matrix.diag_apply]
    exact integrable_finsetSum _ fun i _ ↦ h1 i i
  have hnormM_int : Integrable (fun ω ↦ opNormSq A M ((Ahat ω)⁻¹ - A⁻¹)) μ := by
    have h1 := fun i j ↦ integrable_transpose_mul_mul_of_memLp A hdiff_memLp hdiff_memLp i j
    have h2 : ∀ i j, Integrable (fun ω ↦
        (((Ahat ω)⁻¹ - A⁻¹)ᵀ * A * ((Ahat ω)⁻¹ - A⁻¹) * M) i j) μ := fun i j ↦ by
      simp only [Matrix.mul_apply]
      exact integrable_finsetSum _ fun l _ ↦ (h1 i l).mul_const (M l j)
    simp only [opNormSq_def, Matrix.trace, Matrix.diag_apply]
    exact integrable_finsetSum _ fun i _ ↦ h2 i i
  have hcross_nonneg : 0 ≤ ∫ ω, opInner A M A⁻¹ ((Ahat ω)⁻¹ - A⁻¹) ∂μ := by
    have hloewner : A⁻¹ ≤ expectedMatrix μ (fun ω ↦ (Ahat ω)⁻¹) :=
      loewner_inv_expectation hA hAhat_ae hAhat_int hAhat_inv_int hle
    have hAinv_t : (A⁻¹)ᵀ = A⁻¹ := hermitian_transpose_eq_self' hA.inv.isHermitian
    have hdiff_int : ∀ i j, Integrable (fun ω ↦ ((Ahat ω)⁻¹ - A⁻¹) i j) μ := fun i j ↦
      (hAhat_inv_int i j).sub (integrable_const _)
    have hR_int : ∀ i j, Integrable (fun ω ↦ (((Ahat ω)⁻¹ - A⁻¹) * M) i j) μ := fun i j ↦ by
      simp only [Matrix.mul_apply]
      exact integrable_finsetSum _ fun l _ ↦ (hdiff_int i l).mul_const _
    have hsub_em : expectedMatrix μ (fun ω ↦ (Ahat ω)⁻¹ - A⁻¹) =
        expectedMatrix μ (fun ω ↦ (Ahat ω)⁻¹) - A⁻¹ := by
      have h1 := expectedMatrix_sub hAhat_inv_int (N := fun _ ↦ A⁻¹) (fun _ _ ↦ integrable_const _)
      rwa [expectedMatrix_const] at h1
    have hpt : (fun ω ↦ opInner A M A⁻¹ ((Ahat ω)⁻¹ - A⁻¹)) =
        fun ω ↦ (((Ahat ω)⁻¹ - A⁻¹) * M).trace := funext fun ω ↦ by
      simp only [opInner_def, hAinv_t, Matrix.inv_mul_of_invertible, Matrix.one_mul]
    rw [hpt, ← expectedMatrix_trace hR_int, expectedMatrix_mul_right _ M hdiff_int, hsub_em,
      ← hM_psd.trace_sqrt_mul_mul_sqrt]
    have hSM_herm : (CFC.sqrt M).IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian
    have hconj : (CFC.sqrt M * (expectedMatrix μ (fun ω ↦ (Ahat ω)⁻¹) - A⁻¹) *
        CFC.sqrt M).PosSemidef := by
      simpa only [hSM_herm.eq] using
        (Matrix.le_iff.mp hloewner).conjTranspose_mul_mul_same (CFC.sqrt M)
    exact hconj.trace_nonneg
  have herrM_nn : 0 ≤ errM := opMSE_nonneg μ _ A⁻¹ hA.posSemidef hM_psd
  have herrM_le_num :
      errM ≤ ∫ ω, (CFC.sqrt R * (Khat ω)ᵀ * A * ((Ahat ω)⁻¹ - A⁻¹) * CFC.sqrt R).trace ∂μ := by
    rw [hnum_eq_opInner]
    have hpt : (fun ω ↦ opInner A M (Ahat ω)⁻¹ ((Ahat ω)⁻¹ - A⁻¹)) =
        fun ω ↦ opNormSq A M ((Ahat ω)⁻¹ - A⁻¹) + opInner A M A⁻¹ ((Ahat ω)⁻¹ - A⁻¹) :=
      funext fun ω ↦ by
        simp only [opInner_def, opNormSq_def, ← Matrix.trace_add]
        congr 1
        simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub]
        abel
    rw [hpt, integral_add hnormM_int hcross_int]
    change opMSE μ (fun ω ↦ (Ahat ω)⁻¹) A⁻¹ A M ≤ _
    rw [opMSE_def]
    linarith
  have hlow_nn : 0 ≤ errM / den := div_nonneg herrM_nn hden_pos.le
  have hlow_le_opt : errM / den ≤ β_opt := by
    change errM / den ≤ optAugFacBayes P μ Ahat Khat A A
    rw [optAugFacBayes_def, hden_eq]
    exact div_le_div_of_nonneg_right herrM_le_num hden_pos.le
  have hE_eq (beta : ℝ) :
      bayesError P μ Ahat Khat A A beta =
        opMSE μ (fun ω ↦ augInverse (Ahat ω) (Khat ω) beta) A⁻¹ A R :=
    bayesError_eq_opMSE hP (fun i j ↦ integrable_transpose_mul_mul_of_memLp A
      (memLp_augInverse_sub_inv hAhat_inv_memLp hKhat_memLp A beta)
      (memLp_augInverse_sub_inv hAhat_inv_memLp hKhat_memLp A beta) i j)
  have herr0_eq : bayesError P μ Ahat Khat A A 0 = err0 := by
    simpa only [augInverse_zero] using hE_eq 0
  have hopt_eq := bayesError_optAugFacBayes_eq hP (A := A) hA.isHermitian hAhat_inv_memLp
    hKhat_memLp hden_bayes_pos
  have hopt_nn : 0 ≤ bayesError P μ Ahat Khat A A β_opt :=
    bayesError_nonneg P μ Ahat Khat A hA.posSemidef β_opt
  have hopt_le_sqrt : β_opt ≤ Real.sqrt (err0 / den) := by
    refine Real.le_sqrt_of_sq_le ?_
    set num := ∫ ω, (CFC.sqrt R * (Khat ω)ᵀ * A * ((Ahat ω)⁻¹ - A⁻¹) * CFC.sqrt R).trace ∂μ
    have hnum2_le : num ^ 2 / den ≤ err0 := by
      have h1 : 0 ≤ err0 - num ^ 2 / den := by
        rw [← herr0_eq, ← hden_eq, ← hopt_eq]; exact hopt_nn
      linarith
    have hβ_def : β_opt = num / den := by
      change optAugFacBayes P μ Ahat Khat A A = num / den
      rw [optAugFacBayes_def, hden_eq]
    rw [hβ_def, div_pow]
    calc num ^ 2 / den ^ 2 = (num ^ 2 / den) / den := by rw [div_div, ← sq]
      _ ≤ err0 / den := div_le_div_of_nonneg_right hnum2_le hden_pos.le
  have hleast := isLeast_bayesError_optAugFacBayes hP (A := A) hA.isHermitian hAhat_inv_memLp
    hKhat_memLp hden_bayes_pos
  have herr0_nn : 0 ≤ err0 := herr0_eq ▸ bayesError_nonneg P μ Ahat Khat A hA.posSemidef 0
  have hgreatest :
      IsGreatest
        (Set.range fun beta ↦
          (bayesError P μ Ahat Khat A A 0 - bayesError P μ Ahat Khat A A beta) /
            bayesError P μ Ahat Khat A A 0)
        ((bayesError P μ Ahat Khat A A 0 - bayesError P μ Ahat Khat A A β_opt) /
          bayesError P μ Ahat Khat A A 0) := by
    refine ⟨⟨β_opt, rfl⟩, ?_⟩
    rintro _ ⟨beta, rfl⟩
    have hle_b : bayesError P μ Ahat Khat A A β_opt ≤ bayesError P μ Ahat Khat A A beta :=
      hleast.2 ⟨beta, rfl⟩
    exact div_le_div_of_nonneg_right (sub_le_sub_left hle_b _) (herr0_eq ▸ herr0_nn)
  have hrel_red :
      errM ^ 2 / (den * err0) ≤
        (err0 - opMSE μ (fun ω ↦ augInverse (Ahat ω) (Khat ω) β_opt) A⁻¹ A R) / err0 := by
    rw [← hE_eq β_opt, ← herr0_eq, hopt_eq, hden_eq, herr0_eq]
    set num := ∫ ω, (CFC.sqrt R * (Khat ω)ᵀ * A * ((Ahat ω)⁻¹ - A⁻¹) * CFC.sqrt R).trace ∂μ
    have hsub : err0 - (err0 - num ^ 2 / den) = num ^ 2 / den := by ring
    rw [hsub, div_div]
    have hsq : errM ^ 2 ≤ num ^ 2 := by nlinarith
    exact div_le_div_of_nonneg_right hsq (mul_nonneg hden_pos.le herr0_nn)
  exact ⟨hden_pos, hlow_nn, hlow_le_opt, hopt_le_sqrt, hleast, hgreatest, hrel_red⟩

/-- **Energy-Norm Operator Shifting with $\hat{\mathbf{K}} = \hat{\mathbf{A}}^{-1}$**
(Corollary 6.2, `ex_article.tex:642-652`):
Specializing Theorem 6.1 to $\mathbf{C} = \mathbf{I}$ (shift $\hat{\mathbf{K}} =
\hat{\mathbf{A}}^{-1}$) with nonzero autocorrelation $\mathbf{R} = \mathrm{autoCorMatrix}(P)$,
the optimal shift factor $\beta^*$ satisfies the complete chain
$$0 \le \frac{\mathcal{E}_{\mathbf{A}, \mathbf{R}}(\hat{\mathbf{A}}^{-1})}
{\mathbb{E}\|\hat{\mathbf{A}}^{-1}\|^2_{\mathbf{A}, \mathbf{R}}}
\le \beta^* \le
\sqrt{\frac{\mathcal{E}_{\mathbf{A}, \mathbf{R}}(\hat{\mathbf{A}}^{-1})}
{\mathbb{E}\|\hat{\mathbf{A}}^{-1}\|^2_{\mathbf{A}, \mathbf{R}}}} \le 1$$
and achieves relative energy-norm error reduction at least
$\mathcal{E}_{\mathbf{A}, \mathbf{R}}(\hat{\mathbf{A}}^{-1}) /
\mathbb{E}\|\hat{\mathbf{A}}^{-1}\|^2_{\mathbf{A}, \mathbf{R}}$. -/
theorem energy_operator_augmentation_id {μ : Measure Ω} [IsProbabilityMeasure μ]
    {P : Measure (EuclideanSpace ℝ ι)} (hP : MemLp id 2 P)
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {Ahat : Ω → Matrix ι ι ℝ}
    (hAhat_ae : ∀ᵐ ω ∂μ, (Ahat ω).PosDef)
    (hAhat_int : ∀ i j, Integrable (fun ω ↦ Ahat ω i j) μ)
    (hAhat_inv_memLp : ∀ i j, MemLp (fun ω ↦ (Ahat ω)⁻¹ i j) 2 μ)
    (hle : expectedMatrix μ Ahat ≤ A)
    (hR_ne : autoCorMatrix P ≠ 0) :
    let R := autoCorMatrix P
    let Khat : Ω → Matrix ι ι ℝ := fun ω ↦ (Ahat ω)⁻¹
    let den : ℝ := ∫ ω, opNormSq A R (Ahat ω)⁻¹ ∂μ
    let err0 : ℝ := opMSE μ (fun ω ↦ (Ahat ω)⁻¹) A⁻¹ A R
    let β_opt : ℝ := optAugFacBayes P μ Ahat Khat A A
    0 < den ∧
      0 ≤ err0 / den ∧
      err0 / den ≤ β_opt ∧
      β_opt ≤ Real.sqrt (err0 / den) ∧
      Real.sqrt (err0 / den) ≤ 1 ∧
      IsLeast (Set.range fun beta ↦ bayesError P μ Ahat Khat A A beta)
        (bayesError P μ Ahat Khat A A β_opt) ∧
      IsGreatest
        (Set.range fun beta ↦
          (bayesError P μ Ahat Khat A A 0 - bayesError P μ Ahat Khat A A beta) /
            bayesError P μ Ahat Khat A A 0)
        ((bayesError P μ Ahat Khat A A 0 - bayesError P μ Ahat Khat A A β_opt) /
          bayesError P μ Ahat Khat A A 0) ∧
      err0 / den ≤
        (err0 - opMSE μ (fun ω ↦ augInverse (Ahat ω) (Khat ω) β_opt) A⁻¹ A R) / err0 := by
  intro R Khat den err0 β_opt
  let _ : Invertible A := hA.isUnit.invertible
  have hR_psd := posSemidef_autoCorMatrix hP
  have hmain := full_operator_augmentation_energy hP hA hAhat_ae hAhat_int hAhat_inv_memLp hle
    (C := (1 : Matrix ι ι ℝ))
    (by simpa only [Matrix.transpose_one, Matrix.mul_one] using hR_psd)
    (by simpa only [Matrix.transpose_one, Matrix.mul_one] using hR_ne)
  have hKhat_eq : (fun ω ↦ (Ahat ω)⁻¹ * (1 : Matrix ι ι ℝ)) = Khat := funext fun ω ↦ by
    simp [Khat]
  have hden_eq : ∫ ω, opNormSq A ((1 : Matrix ι ι ℝ) * R * (1 : Matrix ι ι ℝ)ᵀ) (Ahat ω)⁻¹ ∂μ =
      den := by
    simp only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, den]
  have herrM_eq : opMSE μ (fun ω ↦ (Ahat ω)⁻¹) A⁻¹ A (R * (1 : Matrix ι ι ℝ)ᵀ) = err0 := by
    simp only [Matrix.transpose_one, Matrix.mul_one, err0]
  have hden_pos : 0 < den := hden_eq ▸ hmain.1
  have herr0_le_den : err0 ≤ den := by
    have hAhat_inv_int : ∀ i j, Integrable (fun ω ↦ (Ahat ω)⁻¹ i j) μ := fun i j ↦
      (hAhat_inv_memLp i j).integrable one_le_two
    have hloewner : A⁻¹ ≤ expectedMatrix μ (fun ω ↦ (Ahat ω)⁻¹) :=
      loewner_inv_expectation hA hAhat_ae hAhat_int hAhat_inv_int hle
    have hSR_herm : (CFC.sqrt R).IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg R)).isHermitian
    have htr_ge : (A⁻¹ * R).trace ≤ (expectedMatrix μ (fun ω ↦ (Ahat ω)⁻¹) * R).trace := by
      have htr_nn : 0 ≤ ((expectedMatrix μ (fun ω ↦ (Ahat ω)⁻¹) - A⁻¹) * R).trace := by
        rw [← hR_psd.trace_sqrt_mul_mul_sqrt]
        have hconj : (CFC.sqrt R * (expectedMatrix μ (fun ω ↦ (Ahat ω)⁻¹) - A⁻¹) *
            CFC.sqrt R).PosSemidef := by
          simpa only [hSR_herm.eq] using
            (Matrix.le_iff.mp hloewner).conjTranspose_mul_mul_same (CFC.sqrt R)
        exact hconj.trace_nonneg
      rw [Matrix.sub_mul, Matrix.trace_sub] at htr_nn
      linarith
    have hAinvR_nn : 0 ≤ (A⁻¹ * R).trace := by
      rw [← hR_psd.trace_sqrt_mul_mul_sqrt]
      have hconj : (CFC.sqrt R * A⁻¹ * CFC.sqrt R).PosSemidef := by
        simpa only [hSR_herm.eq] using hA.inv.posSemidef.conjTranspose_mul_mul_same (CFC.sqrt R)
      exact hconj.trace_nonneg
    have hden_int : Integrable (fun ω ↦ opNormSq A R (Ahat ω)⁻¹) μ := by
      have h1 := fun i j ↦ integrable_transpose_mul_mul_of_memLp A hAhat_inv_memLp hAhat_inv_memLp
        i j
      have h2 : ∀ i j, Integrable (fun ω ↦ (((Ahat ω)⁻¹)ᵀ * A * (Ahat ω)⁻¹ * R) i j) μ :=
        fun i j ↦ by
          simp only [Matrix.mul_apply]
          exact integrable_finsetSum _ fun l _ ↦ (h1 i l).mul_const (R l j)
      simp only [opNormSq_def, Matrix.trace, Matrix.diag_apply]
      exact integrable_finsetSum _ fun i _ ↦ h2 i i
    have hlin_int : Integrable (fun ω ↦ ((Ahat ω)⁻¹ * R).trace) μ := by
      have h1 : ∀ i j, Integrable (fun ω ↦ ((Ahat ω)⁻¹ * R) i j) μ := fun i j ↦ by
        simp only [Matrix.mul_apply]
        exact integrable_finsetSum _ fun l _ ↦ (hAhat_inv_int i l).mul_const (R l j)
      simp only [Matrix.trace, Matrix.diag_apply]
      exact integrable_finsetSum _ fun i _ ↦ h1 i i
    have hlin_val : ∫ ω, ((Ahat ω)⁻¹ * R).trace ∂μ =
        (expectedMatrix μ (fun ω ↦ (Ahat ω)⁻¹) * R).trace := by
      have h1 : ∀ i j, Integrable (fun ω ↦ ((Ahat ω)⁻¹ * R) i j) μ := fun i j ↦ by
        simp only [Matrix.mul_apply]
        exact integrable_finsetSum _ fun l _ ↦ (hAhat_inv_int i l).mul_const (R l j)
      rw [← expectedMatrix_trace h1, expectedMatrix_mul_right _ R hAhat_inv_int]
    have hpt : (fun ω ↦ opNormSq A R ((Ahat ω)⁻¹ - A⁻¹)) =ᵐ[μ]
        fun ω ↦ (opNormSq A R (Ahat ω)⁻¹ - 2 * ((Ahat ω)⁻¹ * R).trace) + (A⁻¹ * R).trace := by
      filter_upwards [hAhat_ae] with ω hω
      have hAinv_t : (A⁻¹)ᵀ = A⁻¹ := hermitian_transpose_eq_self' hA.inv.isHermitian
      have hω_t : ((Ahat ω)⁻¹)ᵀ = (Ahat ω)⁻¹ := hermitian_transpose_eq_self' hω.inv.isHermitian
      have hsym : ((Ahat ω)⁻¹ * A * A⁻¹ * R).trace = ((Ahat ω)⁻¹ * R).trace := by
        rw [Matrix.mul_assoc (Ahat ω)⁻¹ A A⁻¹, Matrix.mul_inv_of_invertible, Matrix.mul_one]
      have hsym2 : (A⁻¹ * A * (Ahat ω)⁻¹ * R).trace = ((Ahat ω)⁻¹ * R).trace := by
        rw [Matrix.inv_mul_of_invertible, Matrix.one_mul]
      have hsym3 : (A⁻¹ * A * A⁻¹ * R).trace = (A⁻¹ * R).trace := by
        rw [Matrix.inv_mul_of_invertible, Matrix.one_mul]
      rw [opNormSq_def, opNormSq_def, Matrix.transpose_sub, hω_t, hAinv_t]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, hsym, hsym2, hsym3]
      ring
    have hsub_int : Integrable (fun ω ↦ opNormSq A R (Ahat ω)⁻¹ - 2 * ((Ahat ω)⁻¹ * R).trace) μ :=
      hden_int.sub (hlin_int.const_mul 2)
    have herr0_expand : err0 = den - 2 * (expectedMatrix μ (fun ω ↦ (Ahat ω)⁻¹) * R).trace +
        (A⁻¹ * R).trace := by
      change ∫ ω, opNormSq A R ((Ahat ω)⁻¹ - A⁻¹) ∂μ = _
      rw [integral_congr_ae hpt, integral_add hsub_int (integrable_const _),
        integral_sub hden_int (hlin_int.const_mul 2), integral_const_mul, integral_const,
        probReal_univ, one_smul, hlin_val]
    linarith
  have hsqrt_le_one : Real.sqrt (err0 / den) ≤ 1 := by
    rw [Real.sqrt_le_one]
    exact (div_le_one hden_pos).mpr herr0_le_den
  have hrel_red :
      err0 / den ≤
        (err0 - opMSE μ (fun ω ↦ augInverse (Ahat ω) (Khat ω) β_opt) A⁻¹ A R) / err0 := by
    by_cases hE0 : err0 = 0
    · simp [hE0]
    · have hE0_pos : 0 < err0 :=
        lt_of_le_of_ne (opMSE_nonneg μ _ A⁻¹ hA.posSemidef hR_psd) (Ne.symm hE0)
      have hraw := hmain.2.2.2.2.2.2
      dsimp only at hraw
      rw [hKhat_eq, hden_eq, herrM_eq] at hraw
      have hsimp : err0 ^ 2 / (den * err0) = err0 / den := by
        field_simp [hden_pos.ne', hE0_pos.ne']
      rw [hsimp] at hraw
      simpa only [Matrix.mul_one] using hraw
  refine ⟨hden_pos, ?_, ?_, ?_, hsqrt_le_one, ?_, ?_, hrel_red⟩
  · simpa only [Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul] using hmain.2.1
  · simpa only [hKhat_eq, Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul] using hmain.2.2.1
  · simpa only [hKhat_eq, Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul] using hmain.2.2.2.1
  · simpa only [hKhat_eq] using hmain.2.2.2.2.1
  · simpa only [hKhat_eq] using hmain.2.2.2.2.2.1

end EnergyShifting

/-! ### Counterexamples to Local Defects in Literal Theorem 6.1 -/

section Theorem61Counterexamples

/-- **Counterexample to the leftmost `1 ≥ √(...)` bound in literal Theorem 6.1**
(`ex_article.tex:608`):
For `n = 1`, `A = 1`, unbiased `Ahat ~ U{1/2, 3/2}`, standard Gaussian prior `P` (`R = 1`), and
compatible shift `C = (1 / 10) • 1` (`R * Cᵀ = (1 / 10) • 1 ≻ 0`), the optimal energy-norm shift
factor is `β* = 4 > 1`, so `1 ≥ √(E_{A,R} / E‖Ahat⁻¹‖²_{A, C R Cᵀ}) ≥ β*` fails. -/
theorem literalThm6_1_scaling_counterexample :
    let D : Measure Bool :=
      (1 / 2 : ENNReal) • Measure.dirac true + (1 / 2 : ENNReal) • Measure.dirac false
    let P : Measure (EuclideanSpace ℝ (Fin 1)) := stdGaussian (EuclideanSpace ℝ (Fin 1))
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Ahat : Bool → Matrix (Fin 1) (Fin 1) ℝ :=
      fun b ↦ if b then (1 / 2 : ℝ) • 1 else (3 / 2 : ℝ) • 1
    let C : Matrix (Fin 1) (Fin 1) ℝ := (1 / 10 : ℝ) • 1
    let Khat : Bool → Matrix (Fin 1) (Fin 1) ℝ := fun b ↦ (Ahat b)⁻¹ * C
    IsProbabilityMeasure D ∧ A.PosDef ∧ (∀ b, (Ahat b).PosDef) ∧
      expectedMatrix D Ahat = A ∧ (autoCorMatrix P * Cᵀ).PosDef ∧
      optAugFacBayes P D Ahat Khat A A = 4 ∧
      (1 : ℝ) < optAugFacBayes P D Ahat Khat A A := by
  intro D P A Ahat C Khat
  have hD_prob : IsProbabilityMeasure D := by
    refine ⟨?_⟩
    simp only [D, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1
  have hR_one : autoCorMatrix P = 1 := autoCorMatrix_stdGaussian
  have hA : A.PosDef := Matrix.PosDef.one
  have hAhat_pd : ∀ b, (Ahat b).PosDef := fun b ↦ by
    cases b <;> exact Matrix.PosDef.one.smul (by norm_num)
  have hIntBool : ∀ f : Bool → ℝ, ∫ b, f b ∂D = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
    intro f
    have h12_ne : (1 / 2 : ENNReal) ≠ ⊤ := by simp
    have h1 : Integrable f ((1 / 2 : ENNReal) • Measure.dirac true) :=
      (integrable_dirac (by simp)).smul_measure h12_ne
    have h2 : Integrable f ((1 / 2 : ENNReal) • Measure.dirac false) :=
      (integrable_dirac (by simp)).smul_measure h12_ne
    rw [show D = (1 / 2 : ENNReal) • Measure.dirac true +
        (1 / 2 : ENNReal) • Measure.dirac false from rfl,
      integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp [smul_eq_mul]
  have hE : expectedMatrix D Ahat = A := by
    ext i j; fin_cases i; fin_cases j
    rw [expectedMatrix_apply, hIntBool]
    simp only [Ahat, A, ↓reduceIte, Bool.false_eq_true, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul]
    norm_num
  have hRC_pd : (autoCorMatrix P * Cᵀ).PosDef := by
    rw [hR_one, Matrix.one_mul]
    simpa only [C, Matrix.transpose_smul, Matrix.transpose_one] using
      Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 10)
  have hInv_true : (Ahat true)⁻¹ = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    apply Matrix.inv_eq_right_inv
    simp only [Ahat, ↓reduceIte, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    norm_num
  have hInv_false : (Ahat false)⁻¹ = (2 / 3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    apply Matrix.inv_eq_right_inv
    simp only [Ahat, Bool.false_eq_true, ↓reduceIte, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, smul_smul]
    norm_num
  have hopt : optAugFacBayes P D Ahat Khat A A = 4 := by
    rw [optAugFacBayes_def, hR_one, CFC.sqrt_one, hIntBool, hIntBool]
    simp only [Khat, C, A, inv_one, hInv_true, hInv_false, Matrix.mul_one,
      Matrix.mul_smul, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.mul_sub, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin,
      Nat.cast_one, smul_eq_mul]
    norm_num
  exact ⟨hD_prob, hA, hAhat_pd, hE, hRC_pd, hopt, by linarith⟩

/-- **Counterexample to the `Cᵀ R C` denominator subscript typo in literal Theorem 6.1**
(`ex_article.tex:608, 612`):
For `R = diag(1, 2)` and non-symmetric `C = [[2, 1], [2, 2]]`, the compatibility matrix
`R * Cᵀ = [[2, 2], [2, 4]]` is symmetric positive definite, yet `C * R * Cᵀ ≠ Cᵀ * R * C`, and
at `A = 1`, `Ahat = diag(1, 1/2)` the true squared norm `‖Ahat⁻¹ C‖²_{A, R} = 54` equals
`‖Ahat⁻¹‖²_{A, C R Cᵀ}` rather than `‖Ahat⁻¹‖²_{A, Cᵀ R C} = 48`. -/
theorem literalThm6_1_transpose_counterexample :
    let R : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 2]
    let C : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 2, 2]
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Ahat : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 1 / 2]
    R.PosDef ∧ (R * Cᵀ).PosDef ∧ C ≠ Cᵀ ∧ C * R * Cᵀ ≠ Cᵀ * R * C ∧
      opNormSq A R (Ahat⁻¹ * C) = 54 ∧
      opNormSq A (C * R * Cᵀ) Ahat⁻¹ = 54 ∧
      opNormSq A (Cᵀ * R * C) Ahat⁻¹ = 48 := by
  intro R C A Ahat
  have hR : R.PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr
      ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [R], ?_⟩
    intro x hx
    have hq : star x ⬝ᵥ R *ᵥ x = (x 0) ^ 2 + 2 * (x 1) ^ 2 := by
      simp [R, dotProduct, mulVec, Fin.sum_univ_two]; ring
    rw [hq]
    by_cases h0 : x 0 = 0
    · have h1 : x 1 ≠ 0 := fun h1 ↦ hx (by ext i; fin_cases i <;> assumption)
      have : 0 < (x 1) ^ 2 := sq_pos_of_ne_zero h1
      nlinarith
    · have : 0 < (x 0) ^ 2 := sq_pos_of_ne_zero h0
      nlinarith [sq_nonneg (x 1)]
  have hRC_eq : R * Cᵀ = !![2, 2; 2, 4] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [R, C, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hRC : (R * Cᵀ).PosDef := by
    rw [hRC_eq]
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr
      ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, ?_⟩
    intro x hx
    have hq : star x ⬝ᵥ (!![2, 2; 2, 4] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x =
        2 * (x 0 + x 1) ^ 2 + 2 * (x 1) ^ 2 := by
      simp [dotProduct, mulVec, Fin.sum_univ_two]; ring
    rw [hq]
    by_cases h1 : x 1 = 0
    · have h0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i <;> assumption)
      simp [h1, mul_pos (by norm_num : (0 : ℝ) < 2) (sq_pos_of_ne_zero h0)]
    · have : 0 < (x 1) ^ 2 := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (x 0 + x 1)]
  have hAhat_inv : Ahat⁻¹ = !![1, 0; 0, 2] := by
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Ahat, Matrix.mul_apply, Fin.sum_univ_two]
  have hCRC : C * R * Cᵀ = !![6, 8; 8, 12] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [R, C, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hCtRC : Cᵀ * R * C = !![12, 10; 10, 9] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [R, C, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  refine ⟨hR, hRC, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [C] at h01
  · intro h
    rw [hCRC, hCtRC] at h
    have h00 := congrFun (congrFun h 0) 0
    norm_num at h00
  · rw [opNormSq_def, hAhat_inv]
    simp [A, R, C, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  · rw [opNormSq_def, hAhat_inv, hCRC]
    simp [A, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  · rw [opNormSq_def, hAhat_inv, hCtRC]
    simp [A, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num

end Theorem61Counterexamples

end Papers.arxiv_2010_09656
