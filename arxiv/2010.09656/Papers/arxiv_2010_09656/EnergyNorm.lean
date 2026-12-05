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

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Papers.arxiv_2010_09656.Defs
public import Papers.arxiv_2010_09656.EnergyNorm.Moments
public import Papers.arxiv_2010_09656.EnergyNorm.Shifting
public import Papers.arxiv_2010_09656.SemiBayesian

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Operator Shifting in the Energy Norm and Region of Convergence

Unified entry point for Section 6 (Operator Shifting in the Energy Norm), Section 9 Lemma 9.1
(Region of Convergence), and Appendix A Lemma A.1 (Moments Lemma) of Philip A. Etter and Lexing
Ying, *Operator Shifting for Noisy Elliptic Systems* (`arXiv:2010.09656v5`), re-exporting
`EnergyNorm.Shifting` and `EnergyNorm.Moments` and establishing:

1. **Exact energy-norm quadratic expansion**: For $\hat{\mathbf{K}} = \hat{\mathbf{A}}^{-1}
   \mathbf{C}$ with PSD $\mathbf{C}$ commuting with $\mathbf{R} = \mathrm{autoCorMatrix}(P)$ and
   $\mathbf{L} = \mathbf{C}\mathbf{R}$, `bayesError_energy_eq_quadratic_general` expands
   $\mathcal{E}^{\mathrm{Bayes}}_{\mathbf{A}}(\tilde{\mathbf{x}}_\beta)$ with linear weight
   $\mathbf{L}$ and quadratic weight $\mathbf{C}\mathbf{L}$. When $\mathbf{C}^2 = \mathbf{C}$
   (in particular $\mathbf{C} = \mathbf{I}$, the unique SPD solution), this reduces to
   `bayesError_energy_eq_quadratic` and `optAugFacBayes_energy_eq_energyOptRatio`.
2. **Deterministic Neumann series (`region_of_convergence`, `hasSum_energy_denom_series`,
   `hasSum_energy_num_series`)**: For $\mathbf{X}, \mathbf{Y} \in S(\mathbb{R}^n)_+$ with
   $\mathbf{X} \prec 2\mathbf{Y}$, the Neumann expansions for $\mathbf{X}^{-1}$,
   $\mathbf{X}^{-1}\mathbf{Y}\mathbf{X}^{-1}$, and
   $\mathbf{X}^{-1}\mathbf{Y}\mathbf{X}^{-1} - \mathbf{X}^{-1}$ converge absolutely in the $L^2$
   operator norm with exponentially vanishing tail.
3. **Cauchy-product energy-norm Taylor series (`eq:normA_optBeta`)**:
   `energyOptRatio_eq_tsum_series` and `energy_trace_eq_precond`.
4. **General energy-norm shifting and random-matrix $L^2_F$/$L^1_F$ convergence**:
   Re-exported from `EnergyNorm.Shifting` (Theorem 6.1, Corollary 6.2, and counterexamples) and
   `EnergyNorm.Moments` (Appendix Lemma A.1, Lemma 9.1 $L^2_F$/$L^1_F$ convergence, and
   counterexamples).

## Main declarations

- `energyOptRatio`, `energyOptRatio_eq_sub`, `bayesError_energy_eq_quadratic_general`,
  `bayesError_energy_eq_quadratic`, `optAugFacBayes_energy_eq_energyOptRatio`,
  `integral_energy_denom_pos`, `isLeast_bayesError_energy_opt`,
  `bayesError_energy_antitoneOn_Iic`.
- `energyXMat`, `l2_opNorm_energyXMat_lt_one`, `region_of_convergence`,
  `hasSum_energy_denom_series`, `hasSum_energy_num_series`, `energyOptRatio_eq_tsum_series`.
- Re-exported from `EnergyNorm.Shifting`: `full_operator_augmentation_energy`,
  `energy_operator_augmentation_id`, `literalThm6_1_scaling_counterexample`,
  `literalThm6_1_transpose_counterexample`.
- Re-exported from `EnergyNorm.Moments`: `moments_lemma`, `region_of_convergence_L2`,
  `region_of_convergence_denom_L1`, `region_of_convergence_denom_L2`,
  `literalLem9_1_lhs_counterexample`, `literalLem9_1_fourthMoment_counterexample`.

## Source correspondence

- `ex_article.tex` (`arXiv:2010.09656v5`):
  Section 6 (lines 585–653), Section 9 (lines 732–813, including Lemma 9.1 at lines 762–771 and
  eq. `eq:normA_optBeta` at line 811), and Appendix A (Lemma A.1 at lines 1692–1769, Lemma 9.1
  proof at lines 1771–1799).

## Formalization notes

- See `EnergyNorm/Shifting.lean` for Theorem 6.1 denominator subscript and scaling notes, and
  `EnergyNorm/Moments.lean` for Lemma A.1 and Lemma 9.1 notes.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators MatrixOrder Topology

namespace Papers.arxiv_2010_09656

/-! ### Section 6: Energy-Norm Quadratic Expansion and Optimal Factor -/

section EnergyQuadratic

variable {Ω ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]

omit [Fintype ι] [DecidableEq ι] in
private lemma hermitian_transpose_self {M : Matrix ι ι ℝ} (hM : M.IsHermitian) : Mᵀ = M := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.eq

omit [DecidableEq ι] in
private lemma memLp_mul_right {D : Measure Ω} {M : Ω → Matrix ι ι ℝ}
    (hM : ∀ i j, MemLp (fun ω ↦ M ω i j) 2 D) (C : Matrix ι ι ℝ) :
    ∀ i j, MemLp (fun ω ↦ (M ω * C) i j) 2 D := fun i j ↦ by
  simp only [Matrix.mul_apply]
  exact memLp_finsetSum _ fun l _ ↦ (hM i l).mul_const (C l j)

private lemma trace_energy_linear_eq {R C A Ahat : Matrix ι ι ℝ}
    (hR : R.PosSemidef) (hC : C.PosSemidef) (hcomm : C * R = R * C)
    (hAhat : Ahat.IsHermitian) :
    (CFC.sqrt R * (Ahat⁻¹ * C)ᵀ * A * (Ahat⁻¹ - A⁻¹) * CFC.sqrt R).trace =
      (CFC.sqrt (C * R) * Ahat⁻¹ * A * (Ahat⁻¹ - A⁻¹) * CFC.sqrt (C * R)).trace := by
  have hL : (C * R).PosSemidef := posSemidef_mul_of_commute hC hR hcomm
  have hCt : Cᵀ = C := hermitian_transpose_self hC.isHermitian
  have hAinv_t : (Ahat⁻¹)ᵀ = Ahat⁻¹ := hermitian_transpose_self hAhat.inv
  calc (CFC.sqrt R * (Ahat⁻¹ * C)ᵀ * A * (Ahat⁻¹ - A⁻¹) * CFC.sqrt R).trace
      = (CFC.sqrt R * ((Ahat⁻¹ * C)ᵀ * A * (Ahat⁻¹ - A⁻¹)) * CFC.sqrt R).trace := by
          simp only [Matrix.mul_assoc]
    _ = ((Ahat⁻¹ * C)ᵀ * A * (Ahat⁻¹ - A⁻¹) * R).trace := hR.trace_sqrt_mul_mul_sqrt _
    _ = (C * Ahat⁻¹ * A * (Ahat⁻¹ - A⁻¹) * R).trace := by rw [Matrix.transpose_mul, hCt, hAinv_t]
    _ = (C * (Ahat⁻¹ * A * (Ahat⁻¹ - A⁻¹) * R)).trace := by simp only [Matrix.mul_assoc]
    _ = (Ahat⁻¹ * A * (Ahat⁻¹ - A⁻¹) * R * C).trace := Matrix.trace_mul_comm _ _
    _ = (Ahat⁻¹ * A * (Ahat⁻¹ - A⁻¹) * (C * R)).trace := by
          rw [Matrix.mul_assoc _ R C, ← hcomm]
    _ = (CFC.sqrt (C * R) * (Ahat⁻¹ * A * (Ahat⁻¹ - A⁻¹)) * CFC.sqrt (C * R)).trace :=
          (hL.trace_sqrt_mul_mul_sqrt _).symm
    _ = (CFC.sqrt (C * R) * Ahat⁻¹ * A * (Ahat⁻¹ - A⁻¹) * CFC.sqrt (C * R)).trace := by
          simp only [Matrix.mul_assoc]

private lemma trace_energy_quad_eq {R C A Ahat : Matrix ι ι ℝ}
    (hR : R.PosSemidef) (hC : C.PosSemidef) (hcomm : C * R = R * C)
    (hAhat : Ahat.IsHermitian) :
    (CFC.sqrt R * (Ahat⁻¹ * C)ᵀ * A * (Ahat⁻¹ * C) * CFC.sqrt R).trace =
      (CFC.sqrt (C * (C * R)) * Ahat⁻¹ * A * Ahat⁻¹ * CFC.sqrt (C * (C * R))).trace := by
  have hL : (C * R).PosSemidef := posSemidef_mul_of_commute hC hR hcomm
  have hCcommL : C * (C * R) = (C * R) * C := by
    calc C * (C * R) = C * (R * C) := by rw [hcomm]
      _ = (C * R) * C := (Matrix.mul_assoc _ _ _).symm
  have hCL : (C * (C * R)).PosSemidef := posSemidef_mul_of_commute hC hL hCcommL
  have hCt : Cᵀ = C := hermitian_transpose_self hC.isHermitian
  have hAinv_t : (Ahat⁻¹)ᵀ = Ahat⁻¹ := hermitian_transpose_self hAhat.inv
  calc (CFC.sqrt R * (Ahat⁻¹ * C)ᵀ * A * (Ahat⁻¹ * C) * CFC.sqrt R).trace
      = (CFC.sqrt R * ((Ahat⁻¹ * C)ᵀ * A * (Ahat⁻¹ * C)) * CFC.sqrt R).trace := by
          simp only [Matrix.mul_assoc]
    _ = ((Ahat⁻¹ * C)ᵀ * A * (Ahat⁻¹ * C) * R).trace := hR.trace_sqrt_mul_mul_sqrt _
    _ = (C * (Ahat⁻¹ * A * Ahat⁻¹ * C * R)).trace := by
          rw [Matrix.transpose_mul, hCt, hAinv_t]; simp only [Matrix.mul_assoc]
    _ = (Ahat⁻¹ * A * Ahat⁻¹ * C * R * C).trace := Matrix.trace_mul_comm _ _
    _ = (Ahat⁻¹ * A * Ahat⁻¹ * (C * R * C)).trace := by simp only [Matrix.mul_assoc]
    _ = (Ahat⁻¹ * A * Ahat⁻¹ * (C * (C * R))).trace := by
          rw [Matrix.mul_assoc C R C, ← hcomm]
    _ = (CFC.sqrt (C * (C * R)) * (Ahat⁻¹ * A * Ahat⁻¹) * CFC.sqrt (C * (C * R))).trace :=
          (hCL.trace_sqrt_mul_mul_sqrt _).symm
    _ = (CFC.sqrt (C * (C * R)) * Ahat⁻¹ * A * Ahat⁻¹ * CFC.sqrt (C * (C * R))).trace := by
          simp only [Matrix.mul_assoc]

/-- The energy-norm ratio
$\frac{\mathbb{E}[\mathrm{tr}(\mathbf{L}^{1/2} \hat{\mathbf{A}}^{-1} \mathbf{A}
(\hat{\mathbf{A}}^{-1} - \mathbf{A}^{-1}) \mathbf{L}^{1/2})]}
{\mathbb{E}[\mathrm{tr}(\mathbf{L}^{1/2} \hat{\mathbf{A}}^{-1} \mathbf{A}
\hat{\mathbf{A}}^{-1} \mathbf{L}^{1/2})]}$ (`\label{eq:normA_optBetaBasE}`, line 591). -/
@[expose] def energyOptRatio (D : Measure Ω) (A : Matrix ι ι ℝ) (Ahat : Ω → Matrix ι ι ℝ)
    (L : Matrix ι ι ℝ) : ℝ :=
  (∫ ω, (CFC.sqrt L * (Ahat ω)⁻¹ * A * ((Ahat ω)⁻¹ - A⁻¹) * CFC.sqrt L).trace ∂D) /
    (∫ ω, (CFC.sqrt L * (Ahat ω)⁻¹ * A * (Ahat ω)⁻¹ * CFC.sqrt L).trace ∂D)

/-- Definitional expansion of `energyOptRatio`. -/
theorem energyOptRatio_def (D : Measure Ω) (A : Matrix ι ι ℝ) (Ahat : Ω → Matrix ι ι ℝ)
    (L : Matrix ι ι ℝ) :
    energyOptRatio D A Ahat L =
      (∫ ω, (CFC.sqrt L * (Ahat ω)⁻¹ * A * ((Ahat ω)⁻¹ - A⁻¹) * CFC.sqrt L).trace ∂D) /
        (∫ ω, (CFC.sqrt L * (Ahat ω)⁻¹ * A * (Ahat ω)⁻¹ * CFC.sqrt L).trace ∂D) := rfl

/-- Splitting the numerator of `energyOptRatio` (`\label{eq:normA_numerator}`, lines 594–599):
when `A` is positive definite, `A * (Ahat⁻¹ - A⁻¹) = A * Ahat⁻¹ - 1`. -/
theorem energyOptRatio_eq_sub {D : Measure Ω} [IsFiniteMeasure D]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {Ahat : Ω → Matrix ι ι ℝ}
    (hAhat_inv_memLp : ∀ i j, MemLp (fun ω ↦ (Ahat ω)⁻¹ i j) 2 D)
    (L : Matrix ι ι ℝ) :
    energyOptRatio D A Ahat L =
      ((∫ ω, (CFC.sqrt L * (Ahat ω)⁻¹ * A * (Ahat ω)⁻¹ * CFC.sqrt L).trace ∂D) -
        (∫ ω, (CFC.sqrt L * (Ahat ω)⁻¹ * CFC.sqrt L).trace ∂D)) /
      (∫ ω, (CFC.sqrt L * (Ahat ω)⁻¹ * A * (Ahat ω)⁻¹ * CFC.sqrt L).trace ∂D) := by
  let _ : Invertible A := hA.isUnit.invertible
  have h1 : Integrable (fun ω ↦
      (CFC.sqrt L * (Ahat ω)⁻¹ * A * (Ahat ω)⁻¹ * CFC.sqrt L).trace) D := by
    have hM := fun i j ↦ memLp_mul_right hAhat_inv_memLp (CFC.sqrt L) i j
    have hL1 : ∀ i j, MemLp (fun ω ↦ (CFC.sqrt L * (Ahat ω)⁻¹) i j) 2 D := fun i j ↦ by
      simp only [Matrix.mul_apply]
      exact memLp_finsetSum _ fun l _ ↦ (hAhat_inv_memLp l j).const_mul _
    have hL2 : ∀ i j, MemLp (fun ω ↦ (CFC.sqrt L * (Ahat ω)⁻¹ * A) i j) 2 D :=
      memLp_mul_right hL1 A
    have hpt : (fun ω ↦ (CFC.sqrt L * (Ahat ω)⁻¹ * A * (Ahat ω)⁻¹ * CFC.sqrt L).trace) =
        fun ω ↦ ∑ i, ∑ k, (CFC.sqrt L * (Ahat ω)⁻¹ * A) i k * ((Ahat ω)⁻¹ * CFC.sqrt L) k i := by
      funext ω
      rw [show CFC.sqrt L * (Ahat ω)⁻¹ * A * (Ahat ω)⁻¹ * CFC.sqrt L =
        (CFC.sqrt L * (Ahat ω)⁻¹ * A) * ((Ahat ω)⁻¹ * CFC.sqrt L) by simp only [Matrix.mul_assoc]]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [hpt]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun k _ ↦
      (hL2 i k).integrable_mul (hM k i)
  have h2 : Integrable (fun ω ↦ (CFC.sqrt L * (Ahat ω)⁻¹ * CFC.sqrt L).trace) D := by
    have hL1 : ∀ i j, MemLp (fun ω ↦ (CFC.sqrt L * (Ahat ω)⁻¹) i j) 2 D := fun i j ↦ by
      simp only [Matrix.mul_apply]
      exact memLp_finsetSum _ fun l _ ↦ (hAhat_inv_memLp l j).const_mul _
    have hL2 := memLp_mul_right hL1 (CFC.sqrt L)
    simp only [Matrix.trace, Matrix.diag_apply]
    exact integrable_finsetSum _ fun i _ ↦ (hL2 i i).integrable one_le_two
  rw [energyOptRatio_def, ← integral_sub h1 h2]
  congr 1
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [← Matrix.trace_sub]
  congr 1
  calc CFC.sqrt L * (Ahat ω)⁻¹ * A * ((Ahat ω)⁻¹ - A⁻¹) * CFC.sqrt L
      = CFC.sqrt L * (Ahat ω)⁻¹ * (A * (Ahat ω)⁻¹ - A * A⁻¹) * CFC.sqrt L := by
          simp only [Matrix.mul_sub, Matrix.mul_assoc]
    _ = CFC.sqrt L * (Ahat ω)⁻¹ * (A * (Ahat ω)⁻¹ - 1) * CFC.sqrt L := by
          rw [Matrix.mul_inv_of_invertible]
    _ = CFC.sqrt L * (Ahat ω)⁻¹ * A * (Ahat ω)⁻¹ * CFC.sqrt L -
          CFC.sqrt L * (Ahat ω)⁻¹ * CFC.sqrt L := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]

/-- Exact quadratic expansion of the energy-norm semi-Bayesian error for general PSD `C` commuting
with `R = autoCorMatrix P` (`L = C * R`). The linear term carries weight `L` while the quadratic
term carries weight `C * L = C² * R`. -/
theorem bayesError_energy_eq_quadratic_general {P : Measure (EuclideanSpace ℝ ι)}
    (hP : MemLp id 2 P) {D : Measure Ω} [IsFiniteMeasure D]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {Ahat : Ω → Matrix ι ι ℝ}
    (hAhat_ae : ∀ᵐ ω ∂D, (Ahat ω).PosDef)
    (hAhat_inv_memLp : ∀ i j, MemLp (fun ω ↦ (Ahat ω)⁻¹ i j) 2 D)
    {C : Matrix ι ι ℝ} (hC : C.PosSemidef)
    (hcomm : C * autoCorMatrix P = autoCorMatrix P * C) (beta : ℝ) :
    let L := C * autoCorMatrix P
    bayesError P D Ahat (fun ω ↦ (Ahat ω)⁻¹ * C) A A beta =
      bayesError P D Ahat (fun ω ↦ (Ahat ω)⁻¹ * C) A A 0 -
        2 * beta * ∫ ω, (CFC.sqrt L * (Ahat ω)⁻¹ * A * ((Ahat ω)⁻¹ - A⁻¹) *
          CFC.sqrt L).trace ∂D +
        beta ^ 2 * ∫ ω, (CFC.sqrt (C * L) * (Ahat ω)⁻¹ * A * (Ahat ω)⁻¹ *
          CFC.sqrt (C * L)).trace ∂D := by
  intro L
  have hR := posSemidef_autoCorMatrix hP
  have hK_memLp := memLp_mul_right hAhat_inv_memLp C
  rw [bayesError_eq_integral_trace_quadratic hP hA.isHermitian hAhat_inv_memLp hK_memLp beta]
  congr 1
  · congr 1
    refine congrArg (2 * beta * ·) (integral_congr_ae (hAhat_ae.mono fun ω hω ↦ ?_))
    exact trace_energy_linear_eq hR hC hcomm hω.isHermitian
  · refine congrArg (beta ^ 2 * ·) (integral_congr_ae (hAhat_ae.mono fun ω hω ↦ ?_))
    exact trace_energy_quad_eq hR hC hcomm hω.isHermitian

/-- Energy-norm quadratic expansion (lines 584–588) under the idempotence condition `C * C = C`
(for example `C = 1`, the unique positive definite solution, or any orthogonal projection `C`
commuting with `autoCorMatrix P`). -/
theorem bayesError_energy_eq_quadratic {P : Measure (EuclideanSpace ℝ ι)}
    (hP : MemLp id 2 P) {D : Measure Ω} [IsFiniteMeasure D]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {Ahat : Ω → Matrix ι ι ℝ}
    (hAhat_ae : ∀ᵐ ω ∂D, (Ahat ω).PosDef)
    (hAhat_inv_memLp : ∀ i j, MemLp (fun ω ↦ (Ahat ω)⁻¹ i j) 2 D)
    {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (hC_idem : C * C = C)
    (hcomm : C * autoCorMatrix P = autoCorMatrix P * C) (beta : ℝ) :
    let L := C * autoCorMatrix P
    bayesError P D Ahat (fun ω ↦ (Ahat ω)⁻¹ * C) A A beta =
      bayesError P D Ahat (fun ω ↦ (Ahat ω)⁻¹ * C) A A 0 -
        2 * beta * ∫ ω, (CFC.sqrt L * (Ahat ω)⁻¹ * A * ((Ahat ω)⁻¹ - A⁻¹) *
          CFC.sqrt L).trace ∂D +
        beta ^ 2 * ∫ ω, (CFC.sqrt L * (Ahat ω)⁻¹ * A * (Ahat ω)⁻¹ *
          CFC.sqrt L).trace ∂D := by
  intro L
  have hCL : C * L = L := by rw [← Matrix.mul_assoc, hC_idem]
  have h := bayesError_energy_eq_quadratic_general hP hA hAhat_ae hAhat_inv_memLp hC hcomm beta
  dsimp only at h
  change _ = _ - _ + beta ^ 2 * ∫ ω, (CFC.sqrt L * (Ahat ω)⁻¹ * A * (Ahat ω)⁻¹ *
    CFC.sqrt L).trace ∂D
  rwa [show C * (C * autoCorMatrix P) = L from hCL] at h

/-- Under `C * C = C`, the optimal semi-Bayesian factor `optAugFacBayes` in the energy norm equals
`energyOptRatio D A Ahat (C * autoCorMatrix P)` (`\label{eq:normA_optBetaBasE}`, line 591). -/
theorem optAugFacBayes_energy_eq_energyOptRatio {P : Measure (EuclideanSpace ℝ ι)}
    (hP : MemLp id 2 P) {D : Measure Ω} {A : Matrix ι ι ℝ} {Ahat : Ω → Matrix ι ι ℝ}
    (hAhat_ae : ∀ᵐ ω ∂D, (Ahat ω).PosDef)
    {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (hC_idem : C * C = C)
    (hcomm : C * autoCorMatrix P = autoCorMatrix P * C) :
    optAugFacBayes P D Ahat (fun ω ↦ (Ahat ω)⁻¹ * C) A A =
      energyOptRatio D A Ahat (C * autoCorMatrix P) := by
  have hR := posSemidef_autoCorMatrix hP
  have hCL : C * (C * autoCorMatrix P) = C * autoCorMatrix P := by
    rw [← Matrix.mul_assoc, hC_idem]
  rw [optAugFacBayes_def, energyOptRatio_def]
  congr 1
  · exact integral_congr_ae (hAhat_ae.mono fun ω hω ↦
      trace_energy_linear_eq hR hC hcomm hω.isHermitian)
  · refine integral_congr_ae (hAhat_ae.mono fun ω hω ↦ ?_)
    dsimp only
    rw [trace_energy_quad_eq hR hC hcomm hω.isHermitian, hCL]

/-- For scalar `C = c • 1` with `c > 0`, `optAugFacBayes` in the energy norm rescales
`energyOptRatio` by `c⁻¹`. -/
theorem optAugFacBayes_energy_smul_one {P : Measure (EuclideanSpace ℝ ι)}
    {D : Measure Ω} {A : Matrix ι ι ℝ} {Ahat : Ω → Matrix ι ι ℝ}
    (hAhat_ae : ∀ᵐ ω ∂D, (Ahat ω).PosDef) {c : ℝ} (hc : 0 < c) :
    optAugFacBayes P D Ahat (fun ω ↦ (Ahat ω)⁻¹ * (c • (1 : Matrix ι ι ℝ))) A A =
      c⁻¹ * energyOptRatio D A Ahat (autoCorMatrix P) := by
  have hnum :
      ∫ ω, (CFC.sqrt (autoCorMatrix P) * ((Ahat ω)⁻¹ * (c • 1))ᵀ * A *
        ((Ahat ω)⁻¹ - A⁻¹) * CFC.sqrt (autoCorMatrix P)).trace ∂D =
      c * ∫ ω, (CFC.sqrt (autoCorMatrix P) * (Ahat ω)⁻¹ * A *
        ((Ahat ω)⁻¹ - A⁻¹) * CFC.sqrt (autoCorMatrix P)).trace ∂D := by
    rw [← integral_const_mul]
    refine integral_congr_ae (hAhat_ae.mono fun ω hω ↦ ?_)
    have hAinv_t : ((Ahat ω)⁻¹)ᵀ = (Ahat ω)⁻¹ := hermitian_transpose_self hω.inv.isHermitian
    simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.transpose_smul, hAinv_t, Matrix.smul_mul,
      Matrix.trace_smul, smul_eq_mul]
  have hden :
      ∫ ω, (CFC.sqrt (autoCorMatrix P) * ((Ahat ω)⁻¹ * (c • 1))ᵀ * A *
        ((Ahat ω)⁻¹ * (c • 1)) * CFC.sqrt (autoCorMatrix P)).trace ∂D =
      c ^ 2 * ∫ ω, (CFC.sqrt (autoCorMatrix P) * (Ahat ω)⁻¹ * A *
        (Ahat ω)⁻¹ * CFC.sqrt (autoCorMatrix P)).trace ∂D := by
    rw [← integral_const_mul]
    refine integral_congr_ae (hAhat_ae.mono fun ω hω ↦ ?_)
    have hAinv_t : ((Ahat ω)⁻¹)ᵀ = (Ahat ω)⁻¹ := hermitian_transpose_self hω.inv.isHermitian
    simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.transpose_smul, hAinv_t, Matrix.smul_mul,
      Matrix.trace_smul, smul_eq_mul, smul_smul, sq]
  rw [optAugFacBayes_def, energyOptRatio_def, hnum, hden]
  have hc0 : c ≠ 0 := hc.ne'
  field_simp [hc0]

/-- Strict positivity of the energy-norm denominator
$\mathbb{E}[\mathrm{tr}(\mathbf{L}^{1/2} \hat{\mathbf{A}}^{-1} \mathbf{A}
\hat{\mathbf{A}}^{-1} \mathbf{L}^{1/2})]$ whenever `A` is positive definite, `Ahat` is a.s.
positive definite with entrywise $L^2$ inverse, and `L` is nonzero PSD. -/
theorem integral_energy_denom_pos {D : Measure Ω} [IsProbabilityMeasure D]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {Ahat : Ω → Matrix ι ι ℝ}
    (hAhat_ae : ∀ᵐ ω ∂D, (Ahat ω).PosDef)
    (hAhat_inv_memLp : ∀ i j, MemLp (fun ω ↦ (Ahat ω)⁻¹ i j) 2 D)
    {L : Matrix ι ι ℝ} (hL : L.PosSemidef) (hL_ne : L ≠ 0) :
    0 < ∫ ω, (CFC.sqrt L * (Ahat ω)⁻¹ * A * (Ahat ω)⁻¹ * CFC.sqrt L).trace ∂D := by
  have hS_t : (CFC.sqrt L)ᵀ = CFC.sqrt L :=
    hermitian_transpose_self (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg L)).isHermitian
  have hSA_t : (CFC.sqrt A)ᵀ = CFC.sqrt A :=
    hermitian_transpose_self (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hS_ne : CFC.sqrt L ≠ 0 := fun h0 ↦ hL_ne <| by
    have hsq := CFC.sqrt_mul_sqrt_self L hL.nonneg
    rw [h0, Matrix.zero_mul] at hsq
    exact hsq.symm
  have hint : Integrable (fun ω ↦
      (CFC.sqrt L * (Ahat ω)⁻¹ * A * (Ahat ω)⁻¹ * CFC.sqrt L).trace) D := by
    have h1 : ∀ i j, MemLp (fun ω ↦ (CFC.sqrt A * (Ahat ω)⁻¹ * CFC.sqrt L) i j) 2 D := by
      have hM : ∀ i j, MemLp (fun ω ↦ (CFC.sqrt A * (Ahat ω)⁻¹) i j) 2 D := fun i j ↦ by
        simp only [Matrix.mul_apply]
        exact memLp_finsetSum _ fun l _ ↦ (hAhat_inv_memLp l j).const_mul _
      exact memLp_mul_right hM (CFC.sqrt L)
    have hpt : (fun ω ↦ (CFC.sqrt L * (Ahat ω)⁻¹ * A * (Ahat ω)⁻¹ * CFC.sqrt L).trace) =ᵐ[D]
        fun ω ↦ ∑ i, ∑ k, (CFC.sqrt A * (Ahat ω)⁻¹ * CFC.sqrt L) k i *
          (CFC.sqrt A * (Ahat ω)⁻¹ * CFC.sqrt L) k i := by
      filter_upwards [hAhat_ae] with ω hω
      have hAinv_t : ((Ahat ω)⁻¹)ᵀ = (Ahat ω)⁻¹ := hermitian_transpose_self hω.inv.isHermitian
      have heq : CFC.sqrt L * (Ahat ω)⁻¹ * A * (Ahat ω)⁻¹ * CFC.sqrt L =
          (CFC.sqrt A * (Ahat ω)⁻¹ * CFC.sqrt L)ᵀ * (CFC.sqrt A * (Ahat ω)⁻¹ * CFC.sqrt L) := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, hS_t, hAinv_t, hSA_t]
        simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt A) (CFC.sqrt A),
          CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
      rw [heq, Matrix.trace]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    refine (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun k _ ↦
      (h1 k i).integrable_mul (h1 k i)).congr hpt.symm
  have hpos_ae : ∀ᵐ ω ∂D,
      0 < (CFC.sqrt L * (Ahat ω)⁻¹ * A * (Ahat ω)⁻¹ * CFC.sqrt L).trace := by
    filter_upwards [hAhat_ae] with ω hω
    have hAinv_t : ((Ahat ω)⁻¹)ᵀ = (Ahat ω)⁻¹ := hermitian_transpose_self hω.inv.isHermitian
    have hM_ne : CFC.sqrt A * (Ahat ω)⁻¹ * CFC.sqrt L ≠ 0 := by
      intro h0
      have h1 : (CFC.sqrt A)⁻¹ * (CFC.sqrt A * (Ahat ω)⁻¹ * CFC.sqrt L) = 0 := by
        rw [h0, Matrix.mul_zero]
      have hinvL : (CFC.sqrt A)⁻¹ * CFC.sqrt A = 1 :=
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
          (hA.isStrictlyPositive.isUnit_cfcSqrt A))
      have h2 : (Ahat ω)⁻¹ * CFC.sqrt L = 0 := by
        simpa only [← Matrix.mul_assoc, hinvL, Matrix.one_mul] using h1
      have h3 : Ahat ω * ((Ahat ω)⁻¹ * CFC.sqrt L) = 0 := by rw [h2, Matrix.mul_zero]
      let _ : Invertible (Ahat ω) := hω.isUnit.invertible
      rw [← Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.one_mul] at h3
      exact hS_ne h3
    have heq : CFC.sqrt L * (Ahat ω)⁻¹ * A * (Ahat ω)⁻¹ * CFC.sqrt L =
        (CFC.sqrt A * (Ahat ω)⁻¹ * CFC.sqrt L)ᵀ * (CFC.sqrt A * (Ahat ω)⁻¹ * CFC.sqrt L) := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, hS_t, hAinv_t, hSA_t]
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt A) (CFC.sqrt A),
        CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
    rw [heq]
    have hne_entry : ∃ i j, (CFC.sqrt A * (Ahat ω)⁻¹ * CFC.sqrt L) i j ≠ 0 := by
      by_contra h
      push Not at h
      exact hM_ne (Matrix.ext h)
    obtain ⟨k₀, i₀, hki⟩ := hne_entry
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _)
      ⟨i₀, Finset.mem_univ _, Finset.sum_pos' (fun k _ ↦ mul_self_nonneg _)
        ⟨k₀, Finset.mem_univ _, mul_self_pos.mpr hki⟩⟩
  rw [integral_pos_iff_support_of_nonneg_ae (hpos_ae.mono fun _ h ↦ h.le) hint]
  set S : Set Ω := Function.support fun ω ↦
    (CFC.sqrt L * (Ahat ω)⁻¹ * A * (Ahat ω)⁻¹ * CFC.sqrt L).trace
  have hcompl : D Sᶜ = 0 := by
    rw [ae_iff] at hpos_ae
    refine measure_mono_null (fun ω hω ↦ ?_) hpos_ae
    simp only [S, Set.mem_compl_iff, Function.mem_support, not_not] at hω
    change ¬0 < (CFC.sqrt L * (Ahat ω)⁻¹ * A * (Ahat ω)⁻¹ * CFC.sqrt L).trace
    rw [hω]; exact lt_irrefl 0
  have h1 : (1 : ENNReal) ≤ D S := by
    calc (1 : ENNReal) = D Set.univ := measure_univ.symm
      _ ≤ D S + D Sᶜ := by simpa only [Set.union_compl_self] using measure_union_le S Sᶜ
      _ = D S := by rw [hcompl, add_zero]
  exact lt_of_lt_of_le zero_lt_one h1

/-- Under `C * C = C` and `C * autoCorMatrix P ≠ 0`, `energyOptRatio` minimizes the energy-norm
semi-Bayesian error functional `bayesError`. -/
theorem isLeast_bayesError_energy_opt {P : Measure (EuclideanSpace ℝ ι)} (hP : MemLp id 2 P)
    {D : Measure Ω} [IsProbabilityMeasure D]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {Ahat : Ω → Matrix ι ι ℝ}
    (hAhat_ae : ∀ᵐ ω ∂D, (Ahat ω).PosDef)
    (hAhat_inv_memLp : ∀ i j, MemLp (fun ω ↦ (Ahat ω)⁻¹ i j) 2 D)
    {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (hC_idem : C * C = C)
    (hcomm : C * autoCorMatrix P = autoCorMatrix P * C)
    (hL_ne : C * autoCorMatrix P ≠ 0) :
    IsLeast (Set.range fun beta ↦ bayesError P D Ahat (fun ω ↦ (Ahat ω)⁻¹ * C) A A beta)
      (bayesError P D Ahat (fun ω ↦ (Ahat ω)⁻¹ * C) A A
        (energyOptRatio D A Ahat (C * autoCorMatrix P))) := by
  have hR := posSemidef_autoCorMatrix hP
  have hL := posSemidef_mul_of_commute hC hR hcomm
  have hden_pos := integral_energy_denom_pos hA hAhat_ae hAhat_inv_memLp hL hL_ne
  have hden_eq :
      ∫ ω, (CFC.sqrt (autoCorMatrix P) * ((Ahat ω)⁻¹ * C)ᵀ * A * ((Ahat ω)⁻¹ * C) *
        CFC.sqrt (autoCorMatrix P)).trace ∂D =
      ∫ ω, (CFC.sqrt (C * autoCorMatrix P) * (Ahat ω)⁻¹ * A * (Ahat ω)⁻¹ *
        CFC.sqrt (C * autoCorMatrix P)).trace ∂D := by
    have hCL : C * (C * autoCorMatrix P) = C * autoCorMatrix P := by
      rw [← Matrix.mul_assoc, hC_idem]
    refine integral_congr_ae (hAhat_ae.mono fun ω hω ↦ ?_)
    dsimp only
    rw [trace_energy_quad_eq hR hC hcomm hω.isHermitian, hCL]
  rw [← optAugFacBayes_energy_eq_energyOptRatio hP hAhat_ae hC hC_idem hcomm]
  exact isLeast_bayesError_optAugFacBayes hP hA.isHermitian hAhat_inv_memLp
    (memLp_mul_right hAhat_inv_memLp C) (hden_eq ▸ hden_pos)

/-- Under `C * C = C` and `C * autoCorMatrix P ≠ 0`, `beta ↦ bayesError ... beta` is antitone on
`(-∞, energyOptRatio D A Ahat (C * autoCorMatrix P)]`. -/
theorem bayesError_energy_antitoneOn_Iic {P : Measure (EuclideanSpace ℝ ι)} (hP : MemLp id 2 P)
    {D : Measure Ω} [IsProbabilityMeasure D]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {Ahat : Ω → Matrix ι ι ℝ}
    (hAhat_ae : ∀ᵐ ω ∂D, (Ahat ω).PosDef)
    (hAhat_inv_memLp : ∀ i j, MemLp (fun ω ↦ (Ahat ω)⁻¹ i j) 2 D)
    {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (hC_idem : C * C = C)
    (hcomm : C * autoCorMatrix P = autoCorMatrix P * C)
    (hL_ne : C * autoCorMatrix P ≠ 0) :
    AntitoneOn (fun beta ↦ bayesError P D Ahat (fun ω ↦ (Ahat ω)⁻¹ * C) A A beta)
      (Set.Iic (energyOptRatio D A Ahat (C * autoCorMatrix P))) := by
  intro β₁ _ β₂ hβ₂ hle
  have hR := posSemidef_autoCorMatrix hP
  have hL := posSemidef_mul_of_commute hC hR hcomm
  have hc₂ : 0 < ∫ ω, (CFC.sqrt (C * autoCorMatrix P) * (Ahat ω)⁻¹ * A * (Ahat ω)⁻¹ *
      CFC.sqrt (C * autoCorMatrix P)).trace ∂D :=
    integral_energy_denom_pos hA hAhat_ae hAhat_inv_memLp hL hL_ne
  dsimp only
  rw [bayesError_energy_eq_quadratic hP hA hAhat_ae hAhat_inv_memLp hC hC_idem hcomm β₁,
    bayesError_energy_eq_quadratic hP hA hAhat_ae hAhat_inv_memLp hC hC_idem hcomm β₂]
  set c₁ := ∫ ω, (CFC.sqrt (C * autoCorMatrix P) * (Ahat ω)⁻¹ * A * ((Ahat ω)⁻¹ - A⁻¹) *
    CFC.sqrt (C * autoCorMatrix P)).trace ∂D
  set c₂ := ∫ ω, (CFC.sqrt (C * autoCorMatrix P) * (Ahat ω)⁻¹ * A * (Ahat ω)⁻¹ *
    CFC.sqrt (C * autoCorMatrix P)).trace ∂D
  have hβ₂' : β₂ ≤ c₁ / c₂ := by simpa only [Set.mem_Iic, energyOptRatio_def] using hβ₂
  have h2 : c₂ * (β₁ + β₂) - 2 * c₁ ≤ 0 := by
    have hsum : β₁ + β₂ ≤ 2 * (c₁ / c₂) := by linarith
    calc c₂ * (β₁ + β₂) - 2 * c₁
        ≤ c₂ * (2 * (c₁ / c₂)) - 2 * c₁ := by linarith [mul_le_mul_of_nonneg_left hsum hc₂.le]
      _ = 0 := by field_simp [hc₂.ne']; ring
  have hdiff : (bayesError P D Ahat (fun ω ↦ (Ahat ω)⁻¹ * C) A A 0 - 2 * β₂ * c₁ + β₂ ^ 2 * c₂) -
      (bayesError P D Ahat (fun ω ↦ (Ahat ω)⁻¹ * C) A A 0 - 2 * β₁ * c₁ + β₁ ^ 2 * c₂) =
      (β₂ - β₁) * (c₂ * (β₁ + β₂) - 2 * c₁) := by ring
  linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hle) h2]

end EnergyQuadratic

/-! ### Section 6: Region of Convergence (`\label{lem:regionofconvergence}`) and Taylor Series -/

section RegionOfConvergence

open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma inv_sqrt_mul_sqrt_eq_one {Y : Matrix ι ι ℝ} (hY : Y.PosDef) :
    (CFC.sqrt Y)⁻¹ * CFC.sqrt Y = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
    (hY.isStrictlyPositive.isUnit_cfcSqrt Y))

private lemma sqrt_mul_inv_sqrt_eq_one {Y : Matrix ι ι ℝ} (hY : Y.PosDef) :
    CFC.sqrt Y * (CFC.sqrt Y)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
    (hY.isStrictlyPositive.isUnit_cfcSqrt Y))

private lemma inv_sqrt_mul_inv_sqrt_eq_inv {Y : Matrix ι ι ℝ} (hY : Y.PosDef) :
    (CFC.sqrt Y)⁻¹ * (CFC.sqrt Y)⁻¹ = Y⁻¹ := by
  let _ : Invertible (CFC.sqrt Y) := (hY.isStrictlyPositive.isUnit_cfcSqrt Y).invertible
  let _ : Invertible Y := hY.isUnit.invertible
  symm
  apply Matrix.inv_eq_right_inv
  calc Y * ((CFC.sqrt Y)⁻¹ * (CFC.sqrt Y)⁻¹)
      = (CFC.sqrt Y * CFC.sqrt Y) * ((CFC.sqrt Y)⁻¹ * (CFC.sqrt Y)⁻¹) := by
          rw [CFC.sqrt_mul_sqrt_self Y hY.posSemidef.nonneg]
    _ = CFC.sqrt Y * (CFC.sqrt Y * (CFC.sqrt Y)⁻¹) * (CFC.sqrt Y)⁻¹ := by
          simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.mul_inv_of_invertible, Matrix.mul_one, Matrix.mul_inv_of_invertible]

/-- Normalized error matrix $\hat{\mathbf{X}} = \mathbf{I} - \mathbf{Y}^{-1/2}\mathbf{X}
\mathbf{Y}^{-1/2} = -\mathbf{Y}^{-1/2}(\mathbf{X} - \mathbf{Y})\mathbf{Y}^{-1/2}$. -/
@[expose] def energyXMat (Y X : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  1 - (CFC.sqrt Y)⁻¹ * X * (CFC.sqrt Y)⁻¹

/-- Definitional expansion of `energyXMat`. -/
theorem energyXMat_def (Y X : Matrix ι ι ℝ) :
    energyXMat Y X = 1 - (CFC.sqrt Y)⁻¹ * X * (CFC.sqrt Y)⁻¹ := rfl

/-- When `Y` is positive definite, `energyXMat Y X = -(Y⁻¹/² * (X - Y) * Y⁻¹/²)`. -/
theorem energyXMat_eq_neg_conj_sub {Y : Matrix ι ι ℝ} (hY : Y.PosDef) (X : Matrix ι ι ℝ) :
    energyXMat Y X = -((CFC.sqrt Y)⁻¹ * (X - Y) * (CFC.sqrt Y)⁻¹) := by
  have hYeq : (CFC.sqrt Y)⁻¹ * Y * (CFC.sqrt Y)⁻¹ = 1 := by
    calc (CFC.sqrt Y)⁻¹ * Y * (CFC.sqrt Y)⁻¹
        = (CFC.sqrt Y)⁻¹ * (CFC.sqrt Y * CFC.sqrt Y) * (CFC.sqrt Y)⁻¹ := by
            rw [CFC.sqrt_mul_sqrt_self Y hY.posSemidef.nonneg]
      _ = ((CFC.sqrt Y)⁻¹ * CFC.sqrt Y) * (CFC.sqrt Y * (CFC.sqrt Y)⁻¹) := by
            simp only [Matrix.mul_assoc]
      _ = 1 := by rw [inv_sqrt_mul_sqrt_eq_one hY, sqrt_mul_inv_sqrt_eq_one hY, Matrix.mul_one]
  rw [energyXMat_def, Matrix.mul_sub, Matrix.sub_mul, hYeq, neg_sub]

/-- `energyXMat Y X` is Hermitian whenever `X` is Hermitian. -/
theorem energyXMat_isHermitian {Y X : Matrix ι ι ℝ} (hX : X.IsHermitian) :
    (energyXMat Y X).IsHermitian := by
  have hS : (CFC.sqrt Y)⁻¹.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Y)).isHermitian.inv
  rw [energyXMat_def]
  have hconj : ((CFC.sqrt Y)⁻¹ * X * (CFC.sqrt Y)⁻¹).IsHermitian := by
    simpa only [hS.eq] using Matrix.isHermitian_conjTranspose_mul_mul (CFC.sqrt Y)⁻¹ hX
  exact Matrix.isHermitian_one.sub hconj

/-- Spectral contraction: if `X` and `Y` are positive definite with `X ≺ 2 • Y`, then the
eigenvalues of `energyXMat Y X` lie strictly in `(-1, 1)` and its $L^2$ operator norm is
strictly less than `1`. -/
theorem l2_opNorm_energyXMat_lt_one {X Y : Matrix ι ι ℝ} (hX : X.PosDef) (hY : Y.PosDef)
    (hXY : (2 • Y - X).PosDef) :
    ‖energyXMat Y X‖ < 1 := by
  have hZ_herm : (energyXMat Y X).IsHermitian := energyXMat_isHermitian hX.isHermitian
  have hS_inv_herm : (CFC.sqrt Y)⁻¹.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Y)).isHermitian.inv
  have hS_inj : Function.Injective (CFC.sqrt Y)⁻¹.mulVec := by
    intro u v huv
    have h1 := congrArg (CFC.sqrt Y).mulVec huv
    simpa only [Matrix.mulVec_mulVec, sqrt_mul_inv_sqrt_eq_one hY, Matrix.one_mulVec] using h1
  have h1_sub_Z : (1 - energyXMat Y X).PosDef := by
    have heq : 1 - energyXMat Y X = (CFC.sqrt Y)⁻¹ᴴ * X * (CFC.sqrt Y)⁻¹ := by
      rw [energyXMat_def, sub_sub_cancel, hS_inv_herm.eq]
    rw [heq]
    exact hX.conjTranspose_mul_mul_same hS_inj
  have h1_add_Z : (1 + energyXMat Y X).PosDef := by
    have hYeq : (CFC.sqrt Y)⁻¹ * Y * (CFC.sqrt Y)⁻¹ = 1 := by
      calc (CFC.sqrt Y)⁻¹ * Y * (CFC.sqrt Y)⁻¹
          = (CFC.sqrt Y)⁻¹ * (CFC.sqrt Y * CFC.sqrt Y) * (CFC.sqrt Y)⁻¹ := by
              rw [CFC.sqrt_mul_sqrt_self Y hY.posSemidef.nonneg]
        _ = ((CFC.sqrt Y)⁻¹ * CFC.sqrt Y) * (CFC.sqrt Y * (CFC.sqrt Y)⁻¹) := by
              simp only [Matrix.mul_assoc]
        _ = 1 := by rw [inv_sqrt_mul_sqrt_eq_one hY, sqrt_mul_inv_sqrt_eq_one hY, Matrix.mul_one]
    have heq : 1 + energyXMat Y X = (CFC.sqrt Y)⁻¹ᴴ * (2 • Y - X) * (CFC.sqrt Y)⁻¹ := by
      rw [energyXMat_def, hS_inv_herm.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
        Matrix.smul_mul, hYeq, two_smul]
      abel
    rw [heq]
    exact hXY.conjTranspose_mul_mul_same hS_inj
  rw [hZ_herm.l2_opNorm_eq_norm_eigenvalues]
  rw [pi_norm_lt_iff zero_lt_one]
  intro i
  rw [Real.norm_eq_abs, abs_lt]
  let v : ι → ℝ := (hZ_herm.eigenvectorBasis i).ofLp
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have h1 : ‖hZ_herm.eigenvectorBasis i‖ = 1 := hZ_herm.eigenvectorBasis.orthonormal.1 i
    have h2 : hZ_herm.eigenvectorBasis i = 0 := WithLp.ofLp_injective 2 h0
    rw [h2, norm_zero] at h1
    exact zero_ne_one h1
  have hv_norm : v ⬝ᵥ v = 1 := by
    have h1 : ‖hZ_herm.eigenvectorBasis i‖ ^ 2 = 1 := by
      rw [hZ_herm.eigenvectorBasis.orthonormal.1 i, one_pow]
    rwa [← quadForm_one_eq_norm_sq, quadForm_one] at h1
  have hv_eig : energyXMat Y X *ᵥ v = hZ_herm.eigenvalues i • v := by
    simpa only [v, RCLike.ofReal_real_eq_id, id_eq] using hZ_herm.mulVec_eigenvectorBasis i
  have hlt1 : hZ_herm.eigenvalues i < 1 := by
    have hpos := h1_sub_Z.dotProduct_mulVec_pos hv_ne
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, hv_eig, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, hv_norm, mul_one] at hpos
    linarith
  have hgt1 : -1 < hZ_herm.eigenvalues i := by
    have hpos := h1_add_Z.dotProduct_mulVec_pos hv_ne
    simp only [star_trivial, Matrix.add_mulVec, Matrix.one_mulVec, hv_eig, dotProduct_add,
      dotProduct_smul, smul_eq_mul, hv_norm, mul_one] at hpos
    linarith
  exact ⟨hgt1, hlt1⟩

private lemma one_sub_energyXMat_mul_inv {X Y : Matrix ι ι ℝ} (hX : X.PosDef) (hY : Y.PosDef) :
    (1 - energyXMat Y X) * (CFC.sqrt Y * X⁻¹ * CFC.sqrt Y) = 1 := by
  let _ : Invertible X := hX.isUnit.invertible
  rw [energyXMat_def, sub_sub_cancel]
  calc (CFC.sqrt Y)⁻¹ * X * (CFC.sqrt Y)⁻¹ * (CFC.sqrt Y * X⁻¹ * CFC.sqrt Y)
      = (CFC.sqrt Y)⁻¹ * X * ((CFC.sqrt Y)⁻¹ * CFC.sqrt Y) * X⁻¹ * CFC.sqrt Y := by
          simp only [Matrix.mul_assoc]
    _ = (CFC.sqrt Y)⁻¹ * (X * X⁻¹) * CFC.sqrt Y := by
          rw [inv_sqrt_mul_sqrt_eq_one hY, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.mul_inv_of_invertible, Matrix.mul_one, inv_sqrt_mul_sqrt_eq_one hY]

private lemma inv_mul_one_sub_energyXMat {X Y : Matrix ι ι ℝ} (hX : X.PosDef) (hY : Y.PosDef) :
    (CFC.sqrt Y * X⁻¹ * CFC.sqrt Y) * (1 - energyXMat Y X) = 1 := by
  let _ : Invertible X := hX.isUnit.invertible
  rw [energyXMat_def, sub_sub_cancel]
  calc (CFC.sqrt Y * X⁻¹ * CFC.sqrt Y) * ((CFC.sqrt Y)⁻¹ * X * (CFC.sqrt Y)⁻¹)
      = CFC.sqrt Y * X⁻¹ * (CFC.sqrt Y * (CFC.sqrt Y)⁻¹) * X * (CFC.sqrt Y)⁻¹ := by
          simp only [Matrix.mul_assoc]
    _ = CFC.sqrt Y * (X⁻¹ * X) * (CFC.sqrt Y)⁻¹ := by
          rw [sqrt_mul_inv_sqrt_eq_one hY, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.inv_mul_of_invertible, Matrix.mul_one, sqrt_mul_inv_sqrt_eq_one hY]

private lemma inv_sub_partial_sum_eq {X Y : Matrix ι ι ℝ} (hX : X.PosDef) (hY : Y.PosDef)
    (k : ℕ) :
    X⁻¹ - ∑ j ∈ Finset.range k, (CFC.sqrt Y)⁻¹ * energyXMat Y X ^ j * (CFC.sqrt Y)⁻¹ =
      (CFC.sqrt Y)⁻¹ * (energyXMat Y X ^ k * (CFC.sqrt Y * X⁻¹ * CFC.sqrt Y)) *
        (CFC.sqrt Y)⁻¹ := by
  set Z := energyXMat Y X
  set W := CFC.sqrt Y * X⁻¹ * CFC.sqrt Y
  have hgeom : (1 - Z) * ∑ j ∈ Finset.range k, Z ^ j = 1 - Z ^ k := by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Matrix.mul_add, ih, Matrix.sub_mul, Matrix.one_mul, ← pow_succ']
      abel
  have hrem : W - ∑ j ∈ Finset.range k, Z ^ j = Z ^ k * W := by
    have hmul := congrArg (W * ·) hgeom
    rw [← Matrix.mul_assoc, inv_mul_one_sub_energyXMat hX hY, Matrix.one_mul, Matrix.mul_sub,
      Matrix.mul_one] at hmul
    have hcomm : W * Z ^ k = Z ^ k * W := by
      have hWZ : W * Z = Z * W := by
        have h1 : W * (1 - Z) = 1 := inv_mul_one_sub_energyXMat hX hY
        have h2 : (1 - Z) * W = 1 := one_sub_energyXMat_mul_inv hX hY
        rw [Matrix.mul_sub, Matrix.mul_one] at h1
        rw [Matrix.sub_mul, Matrix.one_mul] at h2
        have hsub : W - W * Z = W - Z * W := h1.trans h2.symm
        exact (sub_right_inj.mp hsub)
      exact Commute.pow_right hWZ k
    rw [hcomm] at hmul
    rw [hmul, sub_sub_cancel]
  have hXinv : (CFC.sqrt Y)⁻¹ * W * (CFC.sqrt Y)⁻¹ = X⁻¹ := by
    simp only [W, ← Matrix.mul_assoc]
    rw [inv_sqrt_mul_sqrt_eq_one hY, Matrix.one_mul, Matrix.mul_assoc, sqrt_mul_inv_sqrt_eq_one hY,
      Matrix.mul_one]
  rw [← hXinv, ← Matrix.sum_mul, ← Matrix.mul_sum, ← Matrix.sub_mul, ← Matrix.mul_sub, hrem]

/-- **Region of Convergence Lemma** (`\label{lem:regionofconvergence}`, lines 608–614 and Appendix
lines 1547–1556): for positive definite matrices `X` and `Y` with `X ≺ 2 • Y`, the Taylor series
$\mathbf{Y}^{-1/2} [\sum_{k=0}^\infty (-\mathbf{Y}^{-1/2}(\mathbf{X} - \mathbf{Y})
\mathbf{Y}^{-1/2})^k] \mathbf{Y}^{-1/2}$ converges absolutely in the $L^2$ operator norm to
`X⁻¹`, and the remainder vanishes exponentially in `k` at rate `‖Z‖ < 1`. -/
theorem region_of_convergence {X Y : Matrix ι ι ℝ} (hX : X.PosDef) (hY : Y.PosDef)
    (hXY : (2 • Y - X).PosDef) :
    let Z : Matrix ι ι ℝ := -((CFC.sqrt Y)⁻¹ * (X - Y) * (CFC.sqrt Y)⁻¹)
    ‖Z‖ < 1 ∧
      Summable (fun k : ℕ ↦ ‖(CFC.sqrt Y)⁻¹ * Z ^ k * (CFC.sqrt Y)⁻¹‖) ∧
      HasSum (fun k : ℕ ↦ (CFC.sqrt Y)⁻¹ * Z ^ k * (CFC.sqrt Y)⁻¹) X⁻¹ ∧
      ∃ C ≥ 0, ∀ k : ℕ,
        ‖X⁻¹ - ∑ j ∈ Finset.range k, (CFC.sqrt Y)⁻¹ * Z ^ j * (CFC.sqrt Y)⁻¹‖ ≤ C * ‖Z‖ ^ k := by
  intro Z
  have hZ_eq : Z = energyXMat Y X := (energyXMat_eq_neg_conj_sub hY X).symm
  have hZ_lt : ‖Z‖ < 1 := hZ_eq ▸ l2_opNorm_energyXMat_lt_one hX hY hXY
  have hterm_le : ∀ k : ℕ, ‖(CFC.sqrt Y)⁻¹ * Z ^ k * (CFC.sqrt Y)⁻¹‖ ≤
      ‖(CFC.sqrt Y)⁻¹‖ ^ 2 * ‖Z‖ ^ k := fun k ↦ by
    calc ‖(CFC.sqrt Y)⁻¹ * Z ^ k * (CFC.sqrt Y)⁻¹‖
        ≤ ‖(CFC.sqrt Y)⁻¹ * Z ^ k‖ * ‖(CFC.sqrt Y)⁻¹‖ := norm_mul_le _ _
      _ ≤ (‖(CFC.sqrt Y)⁻¹‖ * ‖Z ^ k‖) * ‖(CFC.sqrt Y)⁻¹‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (‖(CFC.sqrt Y)⁻¹‖ * ‖Z‖ ^ k) * ‖(CFC.sqrt Y)⁻¹‖ := by
            have hpow : ‖Z ^ k‖ ≤ ‖Z‖ ^ k := by
              cases k with
              | zero => simpa only [pow_zero] using Matrix.l2_opNorm_one_le (n := ι) (𝕜 := ℝ)
              | succ m => exact norm_pow_le' Z (Nat.succ_pos m)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow (norm_nonneg _)) (norm_nonneg _)
      _ = ‖(CFC.sqrt Y)⁻¹‖ ^ 2 * ‖Z‖ ^ k := by ring
  have hsum_norm : Summable (fun k : ℕ ↦ ‖(CFC.sqrt Y)⁻¹ * Z ^ k * (CFC.sqrt Y)⁻¹‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
      ((summable_geometric_of_lt_one (norm_nonneg Z) hZ_lt).mul_left _)
  have htail : ∀ k : ℕ,
      ‖X⁻¹ - ∑ j ∈ Finset.range k, (CFC.sqrt Y)⁻¹ * Z ^ j * (CFC.sqrt Y)⁻¹‖ ≤
        (‖(CFC.sqrt Y)⁻¹‖ ^ 2 * ‖CFC.sqrt Y * X⁻¹ * CFC.sqrt Y‖) * ‖Z‖ ^ k := fun k ↦ by
    rw [hZ_eq, inv_sub_partial_sum_eq hX hY k, ← hZ_eq]
    have hpow : ‖Z ^ k‖ ≤ ‖Z‖ ^ k := by
      cases k with
      | zero => simpa only [pow_zero] using Matrix.l2_opNorm_one_le (n := ι) (𝕜 := ℝ)
      | succ m => exact norm_pow_le' Z (Nat.succ_pos m)
    calc ‖(CFC.sqrt Y)⁻¹ * (Z ^ k * (CFC.sqrt Y * X⁻¹ * CFC.sqrt Y)) * (CFC.sqrt Y)⁻¹‖
        ≤ ‖(CFC.sqrt Y)⁻¹ * (Z ^ k * (CFC.sqrt Y * X⁻¹ * CFC.sqrt Y))‖ * ‖(CFC.sqrt Y)⁻¹‖ :=
            norm_mul_le _ _
      _ ≤ (‖(CFC.sqrt Y)⁻¹‖ * ‖Z ^ k * (CFC.sqrt Y * X⁻¹ * CFC.sqrt Y)‖) * ‖(CFC.sqrt Y)⁻¹‖ :=
            mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (‖(CFC.sqrt Y)⁻¹‖ * (‖Z ^ k‖ * ‖CFC.sqrt Y * X⁻¹ * CFC.sqrt Y‖)) *
            ‖(CFC.sqrt Y)⁻¹‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)) (norm_nonneg _)
      _ ≤ (‖(CFC.sqrt Y)⁻¹‖ * (‖Z‖ ^ k * ‖CFC.sqrt Y * X⁻¹ * CFC.sqrt Y‖)) *
            ‖(CFC.sqrt Y)⁻¹‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)) (norm_nonneg _)) (norm_nonneg _)
      _ = (‖(CFC.sqrt Y)⁻¹‖ ^ 2 * ‖CFC.sqrt Y * X⁻¹ * CFC.sqrt Y‖) * ‖Z‖ ^ k := by ring
  have hhasSum : HasSum (fun k : ℕ ↦ (CFC.sqrt Y)⁻¹ * Z ^ k * (CFC.sqrt Y)⁻¹) X⁻¹ := by
    have hlim : Tendsto (fun k ↦ ∑ j ∈ Finset.range k,
        (CFC.sqrt Y)⁻¹ * Z ^ j * (CFC.sqrt Y)⁻¹) atTop (𝓝 X⁻¹) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero
        (g := fun k ↦ (‖(CFC.sqrt Y)⁻¹‖ ^ 2 * ‖CFC.sqrt Y * X⁻¹ * CFC.sqrt Y‖) * ‖Z‖ ^ k)
        (fun _ ↦ norm_nonneg _) (fun k ↦ by rw [norm_sub_rev]; exact htail k) ?_
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg Z) hZ_lt).const_mul _
    have hsum : Summable (fun k : ℕ ↦ (CFC.sqrt Y)⁻¹ * Z ^ k * (CFC.sqrt Y)⁻¹) :=
      hsum_norm.of_norm
    have heq : (∑' k : ℕ, (CFC.sqrt Y)⁻¹ * Z ^ k * (CFC.sqrt Y)⁻¹) = X⁻¹ :=
      tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat hlim
    exact heq ▸ hsum.hasSum
  exact ⟨hZ_lt, hsum_norm, hhasSum, _, by positivity, htail⟩

private lemma sq_one_sub_mul_sum_succ_smul_pow {R : Type*} [Ring R] [Algebra ℝ R]
    (Z : R) (k : ℕ) :
    (1 - Z) ^ 2 * ∑ j ∈ Finset.range k, ((j + 1 : ℝ) • Z ^ j) =
      1 - ((k + 1 : ℝ) • Z ^ k) + (k : ℝ) • Z ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hsq : (1 - Z) ^ 2 = 1 - (2 : ℝ) • Z + Z ^ 2 := by
      simp only [sq, sub_mul, mul_sub, mul_one, one_mul, two_smul]
      abel
    have hstep : (1 - Z) ^ 2 * (((m : ℝ) + 1) • Z ^ m) =
        ((m : ℝ) + 1) • Z ^ m - (2 * ((m : ℝ) + 1)) • Z ^ (m + 1) +
          ((m : ℝ) + 1) • Z ^ (m + 2) := by
      rw [hsq, mul_smul_comm]
      have hmul : (1 - (2 : ℝ) • Z + Z ^ 2) * Z ^ m =
          Z ^ m - (2 : ℝ) • Z ^ (m + 1) + Z ^ (m + 2) := by
        rw [add_mul, sub_mul, one_mul, smul_mul_assoc, ← pow_succ', sq, mul_assoc,
          ← pow_succ', ← pow_succ']
      rw [hmul, smul_add, smul_sub, smul_smul]
      ring_nf
    rw [hstep]
    push_cast
    module

private lemma energy_denom_sub_partial_sum_eq {X Y : Matrix ι ι ℝ} (hX : X.PosDef) (hY : Y.PosDef)
    (k : ℕ) :
    X⁻¹ * Y * X⁻¹ -
        ∑ j ∈ Finset.range k,
          ((j + 1 : ℝ) • ((CFC.sqrt Y)⁻¹ * energyXMat Y X ^ j * (CFC.sqrt Y)⁻¹)) =
      (CFC.sqrt Y)⁻¹ *
        ((((k + 1 : ℝ) • energyXMat Y X ^ k) - (k : ℝ) • energyXMat Y X ^ (k + 1)) *
          (CFC.sqrt Y * X⁻¹ * CFC.sqrt Y) ^ 2) * (CFC.sqrt Y)⁻¹ := by
  set Z := energyXMat Y X
  set W := CFC.sqrt Y * X⁻¹ * CFC.sqrt Y
  have hWZ : W * Z = Z * W := by
    have h1 : W * (1 - Z) = 1 := inv_mul_one_sub_energyXMat hX hY
    have h2 : (1 - Z) * W = 1 := one_sub_energyXMat_mul_inv hX hY
    rw [Matrix.mul_sub, Matrix.mul_one] at h1
    rw [Matrix.sub_mul, Matrix.one_mul] at h2
    exact sub_right_inj.mp (h1.trans h2.symm)
  have hW2_inv : W ^ 2 * (1 - Z) ^ 2 = 1 := by
    rw [sq, sq, Matrix.mul_assoc, ← Matrix.mul_assoc W (1 - Z),
      inv_mul_one_sub_energyXMat hX hY, Matrix.one_mul, inv_mul_one_sub_energyXMat hX hY]
  have hrem : W ^ 2 - ∑ j ∈ Finset.range k, ((j + 1 : ℝ) • Z ^ j) =
      (((k + 1 : ℝ) • Z ^ k) - (k : ℝ) • Z ^ (k + 1)) * W ^ 2 := by
    have hmul := congrArg (W ^ 2 * ·) (sq_one_sub_mul_sum_succ_smul_pow Z k)
    rw [← Matrix.mul_assoc, hW2_inv, Matrix.one_mul, Matrix.mul_add, Matrix.mul_sub,
      Matrix.mul_one] at hmul
    have hc1 : W ^ 2 * ((k + 1 : ℝ) • Z ^ k) = ((k + 1 : ℝ) • Z ^ k) * W ^ 2 := by
      rw [mul_smul_comm, smul_mul_assoc, (Commute.pow_right (Commute.pow_left hWZ 2) k)]
    have hc2 : W ^ 2 * ((k : ℝ) • Z ^ (k + 1)) = ((k : ℝ) • Z ^ (k + 1)) * W ^ 2 := by
      rw [mul_smul_comm, smul_mul_assoc, (Commute.pow_right (Commute.pow_left hWZ 2) (k + 1))]
    rw [hc1, hc2] at hmul
    rw [hmul, Matrix.sub_mul]
    abel
  have hXinv2 : (CFC.sqrt Y)⁻¹ * W ^ 2 * (CFC.sqrt Y)⁻¹ = X⁻¹ * Y * X⁻¹ := by
    simp only [W, sq]
    calc (CFC.sqrt Y)⁻¹ * (CFC.sqrt Y * X⁻¹ * CFC.sqrt Y * (CFC.sqrt Y * X⁻¹ * CFC.sqrt Y)) *
          (CFC.sqrt Y)⁻¹
        = ((CFC.sqrt Y)⁻¹ * CFC.sqrt Y) * X⁻¹ * (CFC.sqrt Y * CFC.sqrt Y) * X⁻¹ *
            (CFC.sqrt Y * (CFC.sqrt Y)⁻¹) := by simp only [Matrix.mul_assoc]
      _ = X⁻¹ * Y * X⁻¹ := by
          rw [inv_sqrt_mul_sqrt_eq_one hY, sqrt_mul_inv_sqrt_eq_one hY,
            CFC.sqrt_mul_sqrt_self Y hY.posSemidef.nonneg, Matrix.one_mul, Matrix.mul_one]
  have hsum_eq :
      ∑ j ∈ Finset.range k, ((j + 1 : ℝ) • ((CFC.sqrt Y)⁻¹ * Z ^ j * (CFC.sqrt Y)⁻¹)) =
        (CFC.sqrt Y)⁻¹ * (∑ j ∈ Finset.range k, ((j + 1 : ℝ) • Z ^ j)) * (CFC.sqrt Y)⁻¹ := by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.mul_smul, Matrix.smul_mul]
  rw [← hXinv2, hsum_eq, ← Matrix.sub_mul, ← Matrix.mul_sub, hrem]

private lemma summable_coe_add_one_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℕ ↦ ((k : ℝ) + 1) * r ^ k) := by
  have h1 : Summable (fun k : ℕ ↦ (k : ℝ) * r ^ k) := by
    have hnorm : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
    exact (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable
  have h2 : Summable (fun k : ℕ ↦ r ^ k) := summable_geometric_of_lt_one hr0 hr1
  simpa only [add_mul, one_mul] using h1.add h2

/-- Cauchy-product Neumann series for $\mathbf{X}^{-1} \mathbf{Y} \mathbf{X}^{-1}$
(lines 619–624): for `X, Y` positive definite with `X ≺ 2 • Y`,
$\sum_{k=0}^\infty (k + 1) \mathbf{Y}^{-1/2} \hat{\mathbf{X}}^k \mathbf{Y}^{-1/2} =
\mathbf{X}^{-1} \mathbf{Y} \mathbf{X}^{-1}$ absolutely in the $L^2$ operator norm. -/
theorem hasSum_energy_denom_series {X Y : Matrix ι ι ℝ} (hX : X.PosDef) (hY : Y.PosDef)
    (hXY : (2 • Y - X).PosDef) :
    let Z : Matrix ι ι ℝ := energyXMat Y X
    Summable (fun k : ℕ ↦ ‖((k + 1 : ℝ) • ((CFC.sqrt Y)⁻¹ * Z ^ k * (CFC.sqrt Y)⁻¹))‖) ∧
      HasSum (fun k : ℕ ↦ ((k + 1 : ℝ) • ((CFC.sqrt Y)⁻¹ * Z ^ k * (CFC.sqrt Y)⁻¹)))
        (X⁻¹ * Y * X⁻¹) := by
  intro Z
  have hZ_lt : ‖Z‖ < 1 := l2_opNorm_energyXMat_lt_one hX hY hXY
  have hpow_le : ∀ k : ℕ, ‖Z ^ k‖ ≤ ‖Z‖ ^ k := fun k ↦ by
    cases k with
    | zero => simpa only [pow_zero] using Matrix.l2_opNorm_one_le (n := ι) (𝕜 := ℝ)
    | succ m => exact norm_pow_le' Z (Nat.succ_pos m)
  have hterm_le : ∀ k : ℕ, ‖((k + 1 : ℝ) • ((CFC.sqrt Y)⁻¹ * Z ^ k * (CFC.sqrt Y)⁻¹))‖ ≤
      ‖(CFC.sqrt Y)⁻¹‖ ^ 2 * (((k : ℝ) + 1) * ‖Z‖ ^ k) := fun k ↦ by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hm : ‖(CFC.sqrt Y)⁻¹ * Z ^ k * (CFC.sqrt Y)⁻¹‖ ≤ ‖(CFC.sqrt Y)⁻¹‖ ^ 2 * ‖Z‖ ^ k := by
      calc ‖(CFC.sqrt Y)⁻¹ * Z ^ k * (CFC.sqrt Y)⁻¹‖
          ≤ ‖(CFC.sqrt Y)⁻¹ * Z ^ k‖ * ‖(CFC.sqrt Y)⁻¹‖ := norm_mul_le _ _
        _ ≤ (‖(CFC.sqrt Y)⁻¹‖ * ‖Z ^ k‖) * ‖(CFC.sqrt Y)⁻¹‖ :=
              mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ (‖(CFC.sqrt Y)⁻¹‖ * ‖Z‖ ^ k) * ‖(CFC.sqrt Y)⁻¹‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hpow_le k) (norm_nonneg _)) (norm_nonneg _)
        _ = ‖(CFC.sqrt Y)⁻¹‖ ^ 2 * ‖Z‖ ^ k := by ring
    calc ((k : ℝ) + 1) * ‖(CFC.sqrt Y)⁻¹ * Z ^ k * (CFC.sqrt Y)⁻¹‖
        ≤ ((k : ℝ) + 1) * (‖(CFC.sqrt Y)⁻¹‖ ^ 2 * ‖Z‖ ^ k) :=
            mul_le_mul_of_nonneg_left hm (by positivity)
      _ = ‖(CFC.sqrt Y)⁻¹‖ ^ 2 * (((k : ℝ) + 1) * ‖Z‖ ^ k) := by ring
  have hsum_norm :
      Summable (fun k : ℕ ↦ ‖((k + 1 : ℝ) • ((CFC.sqrt Y)⁻¹ * Z ^ k * (CFC.sqrt Y)⁻¹))‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
      ((summable_coe_add_one_mul_pow (norm_nonneg Z) hZ_lt).mul_left _)
  have hlim : Tendsto (fun k ↦ ∑ j ∈ Finset.range k,
      ((j + 1 : ℝ) • ((CFC.sqrt Y)⁻¹ * Z ^ j * (CFC.sqrt Y)⁻¹))) atTop (𝓝 (X⁻¹ * Y * X⁻¹)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    set C0 := ‖(CFC.sqrt Y)⁻¹‖ ^ 2 * ‖(CFC.sqrt Y * X⁻¹ * CFC.sqrt Y) ^ 2‖
    apply squeeze_zero
      (g := fun k : ℕ ↦ C0 * (((k : ℝ) + 1) * ‖Z‖ ^ k + (k : ℝ) * ‖Z‖ ^ (k + 1)))
    · intro _; exact norm_nonneg _
    · intro k
      rw [norm_sub_rev, energy_denom_sub_partial_sum_eq hX hY k]
      have hmid :
          ‖((k + 1 : ℝ) • Z ^ k) - (k : ℝ) • Z ^ (k + 1)‖ ≤
            ((k : ℝ) + 1) * ‖Z‖ ^ k + (k : ℝ) * ‖Z‖ ^ (k + 1) := by
        calc ‖((k + 1 : ℝ) • Z ^ k) - (k : ℝ) • Z ^ (k + 1)‖
            ≤ ‖(k + 1 : ℝ) • Z ^ k‖ + ‖(k : ℝ) • Z ^ (k + 1)‖ := norm_sub_le _ _
          _ = ((k : ℝ) + 1) * ‖Z ^ k‖ + (k : ℝ) * ‖Z ^ (k + 1)‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
                Real.norm_of_nonneg (by positivity)]
          _ ≤ ((k : ℝ) + 1) * ‖Z‖ ^ k + (k : ℝ) * ‖Z‖ ^ (k + 1) :=
              add_le_add (mul_le_mul_of_nonneg_left (hpow_le k) (by positivity))
                (mul_le_mul_of_nonneg_left (hpow_le (k + 1)) (by positivity))
      calc ‖(CFC.sqrt Y)⁻¹ * ((((k + 1 : ℝ) • Z ^ k) - (k : ℝ) • Z ^ (k + 1)) *
              (CFC.sqrt Y * X⁻¹ * CFC.sqrt Y) ^ 2) * (CFC.sqrt Y)⁻¹‖
          ≤ ‖(CFC.sqrt Y)⁻¹‖ *
              (‖((k + 1 : ℝ) • Z ^ k) - (k : ℝ) • Z ^ (k + 1)‖ *
                ‖(CFC.sqrt Y * X⁻¹ * CFC.sqrt Y) ^ 2‖) * ‖(CFC.sqrt Y)⁻¹‖ := by
              have h1 := norm_mul_le ((CFC.sqrt Y)⁻¹ * ((((k + 1 : ℝ) • Z ^ k) -
                (k : ℝ) • Z ^ (k + 1)) * (CFC.sqrt Y * X⁻¹ * CFC.sqrt Y) ^ 2)) (CFC.sqrt Y)⁻¹
              have h2 := norm_mul_le (CFC.sqrt Y)⁻¹ ((((k + 1 : ℝ) • Z ^ k) -
                (k : ℝ) • Z ^ (k + 1)) * (CFC.sqrt Y * X⁻¹ * CFC.sqrt Y) ^ 2)
              have h3 := norm_mul_le (((k + 1 : ℝ) • Z ^ k) - (k : ℝ) • Z ^ (k + 1))
                ((CFC.sqrt Y * X⁻¹ * CFC.sqrt Y) ^ 2)
              calc _ ≤ _ := h1
                _ ≤ _ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
                _ ≤ _ := mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left h3 (norm_nonneg _)) (norm_nonneg _)
        _ ≤ ‖(CFC.sqrt Y)⁻¹‖ *
              ((((k : ℝ) + 1) * ‖Z‖ ^ k + (k : ℝ) * ‖Z‖ ^ (k + 1)) *
                ‖(CFC.sqrt Y * X⁻¹ * CFC.sqrt Y) ^ 2‖) * ‖(CFC.sqrt Y)⁻¹‖ := by
              gcongr
        _ = C0 * (((k : ℝ) + 1) * ‖Z‖ ^ k + (k : ℝ) * ‖Z‖ ^ (k + 1)) := by
              simp only [C0]; ring
    · have ht1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) * ‖Z‖ ^ k) atTop (𝓝 0) :=
        (summable_coe_add_one_mul_pow (norm_nonneg Z) hZ_lt).tendsto_atTop_zero
      have ht2 : Tendsto (fun k : ℕ ↦ (k : ℝ) * ‖Z‖ ^ (k + 1)) atTop (𝓝 0) := by
        have hsum_k : Summable (fun k : ℕ ↦ (k : ℝ) * ‖Z‖ ^ k) :=
          (hasSum_coe_mul_geometric_of_norm_lt_one (by rwa [Real.norm_of_nonneg (norm_nonneg Z)]))
            |>.summable
        have ht := hsum_k.tendsto_atTop_zero.mul_const ‖Z‖
        simpa only [zero_mul, pow_succ, mul_assoc] using ht
      simpa only [add_zero, mul_zero] using (ht1.add ht2).const_mul C0
  have hsum : Summable (fun k : ℕ ↦ ((k + 1 : ℝ) • ((CFC.sqrt Y)⁻¹ * Z ^ k * (CFC.sqrt Y)⁻¹))) :=
    hsum_norm.of_norm
  have heq : (∑' k : ℕ, ((k + 1 : ℝ) • ((CFC.sqrt Y)⁻¹ * Z ^ k * (CFC.sqrt Y)⁻¹))) =
      X⁻¹ * Y * X⁻¹ :=
    tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat hlim
  exact ⟨hsum_norm, heq ▸ hsum.hasSum⟩

/-- Numerator Neumann series for $\mathbf{X}^{-1} \mathbf{Y} \mathbf{X}^{-1} - \mathbf{X}^{-1}$
(lines 626–634): for `X, Y` positive definite with `X ≺ 2 • Y`,
$\sum_{k=0}^\infty k \mathbf{Y}^{-1/2} \hat{\mathbf{X}}^k \mathbf{Y}^{-1/2} =
\mathbf{X}^{-1} \mathbf{Y} \mathbf{X}^{-1} - \mathbf{X}^{-1}$ absolutely in $L^2$ operator norm. -/
theorem hasSum_energy_num_series {X Y : Matrix ι ι ℝ} (hX : X.PosDef) (hY : Y.PosDef)
    (hXY : (2 • Y - X).PosDef) :
    let Z : Matrix ι ι ℝ := energyXMat Y X
    Summable (fun k : ℕ ↦ ‖((k : ℝ) • ((CFC.sqrt Y)⁻¹ * Z ^ k * (CFC.sqrt Y)⁻¹))‖) ∧
      HasSum (fun k : ℕ ↦ ((k : ℝ) • ((CFC.sqrt Y)⁻¹ * Z ^ k * (CFC.sqrt Y)⁻¹)))
        (X⁻¹ * Y * X⁻¹ - X⁻¹) := by
  intro Z
  have h1 := region_of_convergence hX hY hXY
  have h2 := hasSum_energy_denom_series hX hY hXY
  have hZ_eq : -((CFC.sqrt Y)⁻¹ * (X - Y) * (CFC.sqrt Y)⁻¹) = Z :=
    (energyXMat_eq_neg_conj_sub hY X).symm
  have hhas1 : HasSum (fun k : ℕ ↦ (CFC.sqrt Y)⁻¹ * Z ^ k * (CFC.sqrt Y)⁻¹) X⁻¹ := by
    simpa only [hZ_eq] using h1.2.2.1
  have hsub := h2.2.sub hhas1
  have hpt : (fun k : ℕ ↦ ((k + 1 : ℝ) • ((CFC.sqrt Y)⁻¹ * Z ^ k * (CFC.sqrt Y)⁻¹)) -
      (CFC.sqrt Y)⁻¹ * Z ^ k * (CFC.sqrt Y)⁻¹) =
      fun k : ℕ ↦ (k : ℝ) • ((CFC.sqrt Y)⁻¹ * Z ^ k * (CFC.sqrt Y)⁻¹) := by
    funext k; rw [add_smul, one_smul, add_sub_cancel_right]
  rw [hpt] at hsub
  have hsum_norm : Summable (fun k : ℕ ↦ ‖((k : ℝ) • ((CFC.sqrt Y)⁻¹ * Z ^ k * (CFC.sqrt Y)⁻¹))‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity)]
      gcongr; linarith) h2.1
  exact ⟨hsum_norm, hsub⟩

/-- Infinite series expression for `energyOptRatio` (`\label{eq:normA_optBeta}`, line 637):
when `A` is positive definite and `0 ≺ Ahat ≺ 2 • A` almost surely, both numerator and denominator
of `energyOptRatio` expand as expectations of convergent matrix-trace series in `energyXMat`. -/
theorem energyOptRatio_eq_tsum_series {Ω : Type*} [MeasurableSpace Ω] {D : Measure Ω}
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {Ahat : Ω → Matrix ι ι ℝ}
    (hAhat_ae : ∀ᵐ ω ∂D, (Ahat ω).PosDef)
    (hAhat_lt : ∀ᵐ ω ∂D, (2 • A - Ahat ω).PosDef)
    (L : Matrix ι ι ℝ) :
    energyOptRatio D A Ahat L =
      (∫ ω, ∑' k : ℕ, (k : ℝ) * (CFC.sqrt L * (CFC.sqrt A)⁻¹ *
          energyXMat A (Ahat ω) ^ k * (CFC.sqrt A)⁻¹ * CFC.sqrt L).trace ∂D) /
      (∫ ω, ∑' k : ℕ, ((k : ℝ) + 1) * (CFC.sqrt L * (CFC.sqrt A)⁻¹ *
          energyXMat A (Ahat ω) ^ k * (CFC.sqrt A)⁻¹ * CFC.sqrt L).trace ∂D) := by
  let _ : Invertible A := hA.isUnit.invertible
  let φ : Matrix ι ι ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ (CFC.sqrt L * M * CFC.sqrt L).trace
        map_add' := fun M₁ M₂ ↦ by simp [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c M ↦ by simp }
  rw [energyOptRatio_def]
  congr 1
  · refine integral_congr_ae ?_
    filter_upwards [hAhat_ae, hAhat_lt] with ω hω hlt
    have hnum := (hasSum_energy_num_series hω hA hlt).2
    have hφ := hnum.map φ φ.continuous
    have htsum : (∑' k : ℕ, (k : ℝ) * (CFC.sqrt L * (CFC.sqrt A)⁻¹ *
        energyXMat A (Ahat ω) ^ k * (CFC.sqrt A)⁻¹ * CFC.sqrt L).trace) =
        φ ((Ahat ω)⁻¹ * A * (Ahat ω)⁻¹ - (Ahat ω)⁻¹) := by
      have hterm : (fun k : ℕ ↦ (k : ℝ) * (CFC.sqrt L * (CFC.sqrt A)⁻¹ *
          energyXMat A (Ahat ω) ^ k * (CFC.sqrt A)⁻¹ * CFC.sqrt L).trace) =
          fun k : ℕ ↦ φ ((k : ℝ) • ((CFC.sqrt A)⁻¹ * energyXMat A (Ahat ω) ^ k *
            (CFC.sqrt A)⁻¹)) := by
        funext k
        simp only [φ, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc]
      rw [hterm]
      exact hφ.tsum_eq
    rw [htsum]
    simp only [φ, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    congr 1
    calc CFC.sqrt L * (Ahat ω)⁻¹ * A * ((Ahat ω)⁻¹ - A⁻¹) * CFC.sqrt L
        = CFC.sqrt L * ((Ahat ω)⁻¹ * (A * (Ahat ω)⁻¹ - A * A⁻¹)) * CFC.sqrt L := by
            simp only [Matrix.mul_sub, Matrix.mul_assoc]
      _ = CFC.sqrt L * ((Ahat ω)⁻¹ * A * (Ahat ω)⁻¹ - (Ahat ω)⁻¹) * CFC.sqrt L := by
            rw [Matrix.mul_inv_of_invertible]; simp only [Matrix.mul_sub, Matrix.mul_one,
              Matrix.mul_assoc]
  · refine integral_congr_ae ?_
    filter_upwards [hAhat_ae, hAhat_lt] with ω hω hlt
    have hden := (hasSum_energy_denom_series hω hA hlt).2
    have hφ := hden.map φ φ.continuous
    have htsum : (∑' k : ℕ, ((k : ℝ) + 1) * (CFC.sqrt L * (CFC.sqrt A)⁻¹ *
        energyXMat A (Ahat ω) ^ k * (CFC.sqrt A)⁻¹ * CFC.sqrt L).trace) =
        φ ((Ahat ω)⁻¹ * A * (Ahat ω)⁻¹) := by
      have hterm : (fun k : ℕ ↦ ((k : ℝ) + 1) * (CFC.sqrt L * (CFC.sqrt A)⁻¹ *
          energyXMat A (Ahat ω) ^ k * (CFC.sqrt A)⁻¹ * CFC.sqrt L).trace) =
          fun k : ℕ ↦ φ (((k + 1 : ℝ)) • ((CFC.sqrt A)⁻¹ * energyXMat A (Ahat ω) ^ k *
            (CFC.sqrt A)⁻¹)) := by
        funext k
        simp only [φ, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc]
      rw [hterm]
      exact hφ.tsum_eq
    rw [htsum]
    simp only [φ, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.mul_assoc]

/-- Trace congruence bridge to the preconditioned matrix `B = A⁻¹/² * Ahat * A⁻¹/²` and
`S = A⁻¹/² * L¹/²`. -/
theorem energy_trace_eq_precond {A Ahat L : Matrix ι ι ℝ} (hA : A.PosDef) (hAhat : Ahat.PosDef) :
    let S := (CFC.sqrt A)⁻¹ * CFC.sqrt L
    let B := (CFC.sqrt A)⁻¹ * Ahat * (CFC.sqrt A)⁻¹
    (CFC.sqrt L * Ahat⁻¹ * CFC.sqrt L).trace = (Sᵀ * B⁻¹ * S).trace ∧
      (CFC.sqrt L * Ahat⁻¹ * A * Ahat⁻¹ * CFC.sqrt L).trace = (Sᵀ * B⁻¹ ^ 2 * S).trace := by
  intro S B
  let _ : Invertible Ahat := hAhat.isUnit.invertible
  let _ : Invertible (CFC.sqrt A) := (hA.isStrictlyPositive.isUnit_cfcSqrt A).invertible
  have hSL_t : (CFC.sqrt L)ᵀ = CFC.sqrt L :=
    hermitian_transpose_self (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg L)).isHermitian
  have hSAinv_t : ((CFC.sqrt A)⁻¹)ᵀ = (CFC.sqrt A)⁻¹ :=
    hermitian_transpose_self
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.inv
  have hS_t : Sᵀ = CFC.sqrt L * (CFC.sqrt A)⁻¹ := by
    simp only [S, Matrix.transpose_mul, hSL_t, hSAinv_t]
  have hB_inv : B⁻¹ = CFC.sqrt A * Ahat⁻¹ * CFC.sqrt A := by
    apply Matrix.inv_eq_right_inv
    calc B * (CFC.sqrt A * Ahat⁻¹ * CFC.sqrt A)
        = (CFC.sqrt A)⁻¹ * Ahat * ((CFC.sqrt A)⁻¹ * CFC.sqrt A) * Ahat⁻¹ * CFC.sqrt A := by
            simp only [B, Matrix.mul_assoc]
      _ = (CFC.sqrt A)⁻¹ * (Ahat * Ahat⁻¹) * CFC.sqrt A := by
            rw [inv_sqrt_mul_sqrt_eq_one hA, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_inv_of_invertible, Matrix.mul_one, inv_sqrt_mul_sqrt_eq_one hA]
  constructor
  · congr 1
    rw [hS_t, hB_inv]
    calc CFC.sqrt L * Ahat⁻¹ * CFC.sqrt L
        = CFC.sqrt L * ((CFC.sqrt A)⁻¹ * CFC.sqrt A) * Ahat⁻¹ *
            (CFC.sqrt A * (CFC.sqrt A)⁻¹) * CFC.sqrt L := by
            simp only [inv_sqrt_mul_sqrt_eq_one hA, sqrt_mul_inv_sqrt_eq_one hA, Matrix.mul_one]
      _ = CFC.sqrt L * (CFC.sqrt A)⁻¹ * (CFC.sqrt A * Ahat⁻¹ * CFC.sqrt A) *
            ((CFC.sqrt A)⁻¹ * CFC.sqrt L) := by simp only [Matrix.mul_assoc]
  · congr 1
    rw [hS_t, hB_inv, sq]
    calc CFC.sqrt L * Ahat⁻¹ * A * Ahat⁻¹ * CFC.sqrt L
        = CFC.sqrt L * ((CFC.sqrt A)⁻¹ * CFC.sqrt A) * Ahat⁻¹ *
            (CFC.sqrt A * CFC.sqrt A) * Ahat⁻¹ * (CFC.sqrt A * (CFC.sqrt A)⁻¹) * CFC.sqrt L := by
            simp only [inv_sqrt_mul_sqrt_eq_one hA, sqrt_mul_inv_sqrt_eq_one hA,
              CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg, Matrix.mul_one]
      _ = CFC.sqrt L * (CFC.sqrt A)⁻¹ *
            (CFC.sqrt A * Ahat⁻¹ * CFC.sqrt A * (CFC.sqrt A * Ahat⁻¹ * CFC.sqrt A)) *
            ((CFC.sqrt A)⁻¹ * CFC.sqrt L) := by simp only [Matrix.mul_assoc]

end RegionOfConvergence

end Papers.arxiv_2010_09656

