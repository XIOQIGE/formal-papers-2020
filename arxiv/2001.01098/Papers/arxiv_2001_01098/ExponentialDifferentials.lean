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

public import Papers.arxiv_2001_01098.AdjointOperators

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.SpecialFunctions.Exponential

/-!
# Second Differential Operator and Fréchet Differentials of the Matrix Exponential

This module develops the second-order operator calculus and Fréchet differentials of the matrix
exponential underlying the Itô-stochastic Magnus expansion over real or complex scalars
(`[RCLike 𝕜]`):

1. **Second differential bilinear operator (`Papers.arxiv_2001_01098.ddExpOp`)**: bundled
   continuous bilinear operator combining `dExpOp` and the parametric commutator integral, together
   with its convergent double power-series expansion, operator-norm bounds, joint continuity, and
   real-to-complex compatibility.
2. **First and second Fréchet differentials of the matrix exponential**: identification of the
   first Fréchet derivative with `M ↦ dExpOp 𝕜 A M * exp A = exp A * dExpOp 𝕜 (-A) M` and of the
   second Fréchet derivative with `(N, M) ↦ ddExpOp 𝕜 A N M * exp A`, plus symmetry of `ddExpOp`.

## Main declarations

- `Papers.arxiv_2001_01098.ddExpOp`, `Papers.arxiv_2001_01098.ddExpOp_apply_eq_tsum`,
  `Papers.arxiv_2001_01098.norm_ddExpOp_le`,
  `Papers.arxiv_2001_01098.continuous_ddExpOp_uncurry`,
  `Papers.arxiv_2001_01098.map_ofReal_ddExpOp`, `Papers.arxiv_2001_01098.ddExpOp_symm`.
- `Papers.arxiv_2001_01098.fderiv_exp_eq_dExpOp_mul_exp`,
  `Papers.arxiv_2001_01098.dExpOp_mul_exp_eq_exp_mul_dExpOp_neg`,
  `Papers.arxiv_2001_01098.fderiv_exp_eq_exp_mul_dExpOp_neg`,
  `Papers.arxiv_2001_01098.fderiv_two_exp_eq_ddExpOp_mul_exp`.

## Source correspondence

- `magnus_final.tex` (`arXiv:2001.01098v5`), `\label{sec:prel}`:
  - `\label{eq:operator_ddeB}`, `\label{eq:operator_ddeB_bis}`:
    `Papers.arxiv_2001_01098.ddExpOp`, `Papers.arxiv_2001_01098.ddExpOp_apply_eq_tsum`.
  - `\label{eq:lemm_diff}`, `\label{eq:first_diff}`, `\label{eq:second_derivatives}`:
    `Papers.arxiv_2001_01098.fderiv_exp_eq_dExpOp_mul_exp`,
    `Papers.arxiv_2001_01098.dExpOp_mul_exp_eq_exp_mul_dExpOp_neg`,
    `Papers.arxiv_2001_01098.fderiv_two_exp_eq_ddExpOp_mul_exp`,
    `Papers.arxiv_2001_01098.ddExpOp_symm`.
-/

public section

namespace Papers.arxiv_2001_01098

open Matrix NormedSpace MeasureTheory
open scoped Matrix.Norms.L2Operator ContDiff

/-! ### 1. Second Differential Bilinear Operator (`ddExpOp`) -/

section DDExpOp

section Helpers

variable {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}

attribute [local instance] Matrix.l2OpNormedAlgebraReal

private lemma isScalarTower_real_matrix : IsScalarTower ℝ 𝕜 (Matrix (Fin d) (Fin d) 𝕜) :=
  IsScalarTower.of_algebraMap_smul fun r M ↦ (RCLike.real_smul_eq_coe_smul (K := 𝕜) r M).symm

private lemma unit_intervalIntegral_pow (k : ℕ) : (∫ τ in (0 : ℝ)..1, τ ^ k) = ((k + 1 : ℝ)⁻¹) := by
  have hk0 : (k + 1 : ℝ) ≠ 0 := by positivity
  have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ s ^ (k + 1) / (k + 1 : ℝ)) (τ ^ k) τ := fun τ _ ↦ by
    refine ((hasDerivAt_pow (k + 1) τ).div_const (k + 1 : ℝ)).congr_deriv ?_
    push_cast; rw [mul_div_cancel_left₀ _ hk0]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]; simp [one_div]

private lemma hasSum_unit_intervalIntegral_pow_smul {ι E : Type*} [Countable ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {c : ι → E}
    (hc : Summable fun i ↦ ‖c i‖) (k : ι → ℕ) :
    HasSum (fun i ↦ ((k i + 1 : ℝ)⁻¹) • c i) (∫ τ in (0 : ℝ)..1, ∑' i, (τ ^ k i : ℝ) • c i) := by
  have hterm_int (i : ι) : (∫ τ in (0 : ℝ)..1, (τ ^ k i : ℝ) • c i) = ((k i + 1 : ℝ)⁻¹) • c i := by
    rw [intervalIntegral.integral_smul_const, unit_intervalIntegral_pow]
  simp_rw [← hterm_int]
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun i _ ↦ ‖c i‖) (fun i ↦ Continuous.aestronglyMeasurable (by fun_prop))
    ?_ (ae_of_all _ fun _ _ ↦ hc) intervalIntegrable_const ?_
  · intro i; refine ae_of_all _ fun τ hτ ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at hτ
    rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_of_pos hτ.1]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hτ.1.le hτ.2)
  · refine ae_of_all _ fun τ hτ ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at hτ
    refine (Summable.of_norm_bounded hc fun i ↦ ?_).hasSum
    rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_of_pos hτ.1]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hτ.1.le hτ.2)

private lemma continuous_ddExpIntegrand (A M N : Matrix (Fin d) (Fin d) 𝕜) :
    Continuous (fun τ : ℝ ↦
      (τ : ℝ) • matComm (dExpOp 𝕜 ((τ : 𝕜) • A) N) (expAd 𝕜 ((τ : 𝕜) • A) M)) := by
  have h1 : Continuous (fun τ : ℝ ↦ dExpOp 𝕜 ((τ : 𝕜) • A) N) :=
    continuous_dExpOp_comp (by fun_prop) continuous_const
  have h2 : Continuous (fun τ : ℝ ↦ expAd 𝕜 ((τ : 𝕜) • A) M) :=
    continuous_expAd_comp (by fun_prop) continuous_const
  refine continuous_id.smul ?_
  simp only [matComm_def]; exact (h1.mul h2).sub (h2.mul h1)

private lemma intervalIntegrable_ddExpIntegrand (A M N : Matrix (Fin d) (Fin d) 𝕜) :
    IntervalIntegrable
      (fun τ : ℝ ↦ (τ : ℝ) • matComm (dExpOp 𝕜 ((τ : 𝕜) • A) N) (expAd 𝕜 ((τ : 𝕜) • A) M))
      volume 0 1 :=
  (continuous_ddExpIntegrand A M N).intervalIntegrable 0 1

private lemma intervalIntegral_smul_scalar (c : 𝕜)
    {f : ℝ → Matrix (Fin d) (Fin d) 𝕜} (hf : IntervalIntegrable f volume 0 1) :
    (∫ τ in (0 : ℝ)..1, c • f τ) = c • ∫ τ in (0 : ℝ)..1, f τ := by
  let : IsScalarTower ℝ 𝕜 (Matrix (Fin d) (Fin d) 𝕜) := isScalarTower_real_matrix
  let L : Matrix (Fin d) (Fin d) 𝕜 →L[ℝ] Matrix (Fin d) (Fin d) 𝕜 :=
    (ContinuousLinearMap.mul 𝕜 (Matrix (Fin d) (Fin d) 𝕜) (c • 1)).restrictScalars ℝ
  have hL (X : Matrix (Fin d) (Fin d) 𝕜) : L X = c • X := by simp [L]
  simp_rw [← hL]; exact L.intervalIntegral_comp_comm hf

private noncomputable def ddExpLinear (A : Matrix (Fin d) (Fin d) 𝕜) :
    Matrix (Fin d) (Fin d) 𝕜 →ₗ[𝕜] Matrix (Fin d) (Fin d) 𝕜 →ₗ[𝕜] Matrix (Fin d) (Fin d) 𝕜 :=
  LinearMap.mk₂ 𝕜
    (fun M N ↦ dExpOp 𝕜 A M * dExpOp 𝕜 A N +
      ∫ τ in (0 : ℝ)..1, (τ : ℝ) • matComm (dExpOp 𝕜 ((τ : 𝕜) • A) N) (expAd 𝕜 ((τ : 𝕜) • A) M))
    (fun M₁ M₂ N ↦ by
      have hi1 := intervalIntegrable_ddExpIntegrand A M₁ N
      have hi2 := intervalIntegrable_ddExpIntegrand A M₂ N
      have hcongr : (fun τ : ℝ ↦ (τ : ℝ) • matComm (dExpOp 𝕜 ((τ : 𝕜) • A) N)
            (expAd 𝕜 ((τ : 𝕜) • A) (M₁ + M₂))) =
          fun τ ↦ (τ : ℝ) • matComm (dExpOp 𝕜 ((τ : 𝕜) • A) N) (expAd 𝕜 ((τ : 𝕜) • A) M₁) +
            (τ : ℝ) • matComm (dExpOp 𝕜 ((τ : 𝕜) • A) N) (expAd 𝕜 ((τ : 𝕜) • A) M₂) := by
        ext τ : 1; rw [map_add, matComm_add_right, smul_add]
      rw [map_add, add_mul, hcongr, intervalIntegral.integral_add hi1 hi2]; abel)
    (fun c M N ↦ by
      have hi := intervalIntegrable_ddExpIntegrand A M N
      have hcongr : (fun τ : ℝ ↦ (τ : ℝ) • matComm (dExpOp 𝕜 ((τ : 𝕜) • A) N)
            (expAd 𝕜 ((τ : 𝕜) • A) (c • M))) =
          fun τ ↦ c • ((τ : ℝ) • matComm (dExpOp 𝕜 ((τ : 𝕜) • A) N)
            (expAd 𝕜 ((τ : 𝕜) • A) M)) := by
        ext τ : 1
        rw [_root_.map_smul (expAd 𝕜 ((τ : 𝕜) • A)), matComm_smul_right,
          RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_comm]
      rw [_root_.map_smul (dExpOp 𝕜 A), Algebra.smul_mul_assoc, hcongr,
        intervalIntegral_smul_scalar c hi, smul_add])
    (fun M N₁ N₂ ↦ by
      have hi1 := intervalIntegrable_ddExpIntegrand A M N₁
      have hi2 := intervalIntegrable_ddExpIntegrand A M N₂
      have hcongr : (fun τ : ℝ ↦ (τ : ℝ) • matComm (dExpOp 𝕜 ((τ : 𝕜) • A) (N₁ + N₂))
            (expAd 𝕜 ((τ : 𝕜) • A) M)) =
          fun τ ↦ (τ : ℝ) • matComm (dExpOp 𝕜 ((τ : 𝕜) • A) N₁) (expAd 𝕜 ((τ : 𝕜) • A) M) +
            (τ : ℝ) • matComm (dExpOp 𝕜 ((τ : 𝕜) • A) N₂) (expAd 𝕜 ((τ : 𝕜) • A) M) := by
        ext τ : 1; rw [map_add, matComm_add_left, smul_add]
      rw [map_add, mul_add, hcongr, intervalIntegral.integral_add hi1 hi2]; abel)
    (fun c M N ↦ by
      have hi := intervalIntegrable_ddExpIntegrand A M N
      have hcongr : (fun τ : ℝ ↦ (τ : ℝ) • matComm (dExpOp 𝕜 ((τ : 𝕜) • A) (c • N))
            (expAd 𝕜 ((τ : 𝕜) • A) M)) =
          fun τ ↦ c • ((τ : ℝ) • matComm (dExpOp 𝕜 ((τ : 𝕜) • A) N)
            (expAd 𝕜 ((τ : 𝕜) • A) M)) := by
        ext τ : 1
        rw [_root_.map_smul (dExpOp 𝕜 ((τ : 𝕜) • A)), matComm_smul_left,
          RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_comm]
      rw [_root_.map_smul (dExpOp 𝕜 A), Algebra.mul_smul_comm, hcongr,
        intervalIntegral_smul_scalar c hi, smul_add])

private lemma norm_ddExpIntegrand_le {X M N : Matrix (Fin d) (Fin d) 𝕜} {R τ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hX : ‖X‖ ≤ R) :
    ‖(τ : ℝ) • matComm (dExpOp 𝕜 ((τ : 𝕜) • X) N) (expAd 𝕜 ((τ : 𝕜) • X) M)‖ ≤
      2 * Real.exp (4 * R) * ‖M‖ * ‖N‖ := by
  have hτX : ‖(τ : 𝕜) • X‖ ≤ R := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos hτ0]
    exact (mul_le_of_le_one_left (norm_nonneg X) hτ1).trans hX
  have hexpτ : Real.exp (2 * ‖(τ : 𝕜) • X‖) ≤ Real.exp (2 * R) := Real.exp_le_exp.mpr (by linarith)
  have hdN : ‖dExpOp 𝕜 ((τ : 𝕜) • X) N‖ ≤ Real.exp (2 * R) * ‖N‖ :=
    (norm_dExpOp_apply_le _ N).trans (mul_le_mul_of_nonneg_right hexpτ (norm_nonneg N))
  have heM : ‖expAd 𝕜 ((τ : 𝕜) • X) M‖ ≤ Real.exp (2 * R) * ‖M‖ :=
    (norm_expAd_apply_le _ M).trans (mul_le_mul_of_nonneg_right hexpτ (norm_nonneg M))
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hτ0]
  refine (mul_le_of_le_one_left (norm_nonneg _) hτ1).trans ?_
  calc
    ‖matComm (dExpOp 𝕜 ((τ : 𝕜) • X) N) (expAd 𝕜 ((τ : 𝕜) • X) M)‖
        ≤ 2 * ‖dExpOp 𝕜 ((τ : 𝕜) • X) N‖ * ‖expAd 𝕜 ((τ : 𝕜) • X) M‖ := norm_matComm_le _ _
    _ ≤ 2 * (Real.exp (2 * R) * ‖N‖) * (Real.exp (2 * R) * ‖M‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hdN zero_le_two) heM (norm_nonneg _) (by positivity)
    _ = 2 * (Real.exp (2 * R) * Real.exp (2 * R)) * ‖M‖ * ‖N‖ := by ring
    _ = 2 * Real.exp (4 * R) * ‖M‖ * ‖N‖ := by rw [← Real.exp_add]; ring_nf

private lemma ddExpLinear_bound (A M N : Matrix (Fin d) (Fin d) 𝕜) :
    ‖ddExpLinear A M N‖ ≤ (3 * Real.exp (4 * ‖A‖)) * ‖M‖ * ‖N‖ := by
  have h1 : ‖dExpOp 𝕜 A M * dExpOp 𝕜 A N‖ ≤ Real.exp (4 * ‖A‖) * ‖M‖ * ‖N‖ := by
    calc
      ‖dExpOp 𝕜 A M * dExpOp 𝕜 A N‖ ≤ ‖dExpOp 𝕜 A M‖ * ‖dExpOp 𝕜 A N‖ := norm_mul_le _ _
      _ ≤ (Real.exp (2 * ‖A‖) * ‖M‖) * (Real.exp (2 * ‖A‖) * ‖N‖) :=
        mul_le_mul (norm_dExpOp_apply_le A M) (norm_dExpOp_apply_le A N)
          (norm_nonneg _) (by positivity)
      _ = (Real.exp (2 * ‖A‖) * Real.exp (2 * ‖A‖)) * ‖M‖ * ‖N‖ := by ring
      _ = Real.exp (4 * ‖A‖) * ‖M‖ * ‖N‖ := by rw [← Real.exp_add]; ring_nf
  have h2 : ‖∫ τ in (0 : ℝ)..1,
      (τ : ℝ) • matComm (dExpOp 𝕜 ((τ : 𝕜) • A) N) (expAd 𝕜 ((τ : 𝕜) • A) M)‖ ≤
      2 * Real.exp (4 * ‖A‖) * ‖M‖ * ‖N‖ := by
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := 1) (C := 2 * Real.exp (4 * ‖A‖) * ‖M‖ * ‖N‖)
      (f := fun τ : ℝ ↦ (τ : ℝ) • matComm (dExpOp 𝕜 ((τ : 𝕜) • A) N) (expAd 𝕜 ((τ : 𝕜) • A) M))
      fun τ hτ ↦ by
        rw [Set.uIoc_of_le zero_le_one] at hτ; exact norm_ddExpIntegrand_le hτ.1 hτ.2 le_rfl
  calc
    ‖ddExpLinear A M N‖ ≤ ‖dExpOp 𝕜 A M * dExpOp 𝕜 A N‖ +
        ‖∫ τ in (0 : ℝ)..1,
          (τ : ℝ) • matComm (dExpOp 𝕜 ((τ : 𝕜) • A) N) (expAd 𝕜 ((τ : 𝕜) • A) M)‖ := norm_add_le _ _
    _ ≤ Real.exp (4 * ‖A‖) * ‖M‖ * ‖N‖ + 2 * Real.exp (4 * ‖A‖) * ‖M‖ * ‖N‖ := add_le_add h1 h2
    _ = (3 * Real.exp (4 * ‖A‖)) * ‖M‖ * ‖N‖ := by ring

end Helpers

/-- The second differential operator `𝒬_A` of the matrix exponential as a bundled continuous
`𝕜`-bilinear operator on `(d × d)` matrices, satisfying
`ddExpOp 𝕜 A M N = dExpOp 𝕜 A M * dExpOp 𝕜 A N +
  ∫ τ in (0 : ℝ)..1, τ • [dExpOp 𝕜 ((τ : 𝕜) • A) N, expAd 𝕜 ((τ : 𝕜) • A) M]`. -/
noncomputable def ddExpOp (𝕜 : Type*) [RCLike 𝕜] {d : ℕ} (A : Matrix (Fin d) (Fin d) 𝕜) :
    Matrix (Fin d) (Fin d) 𝕜 →L[𝕜] Matrix (Fin d) (Fin d) 𝕜 →L[𝕜] Matrix (Fin d) (Fin d) 𝕜 :=
  LinearMap.mkContinuous₂ (ddExpLinear A) (3 * Real.exp (4 * ‖A‖)) (ddExpLinear_bound A)

section DDExpOpAPI

variable {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}

attribute [local instance] Matrix.l2OpNormedAlgebraReal

/-- Definitional integral-operator formula for `ddExpOp`. -/
theorem ddExpOp_def (A M N : Matrix (Fin d) (Fin d) 𝕜) :
    ddExpOp 𝕜 A M N = dExpOp 𝕜 A M * dExpOp 𝕜 A N +
      ∫ τ in (0 : ℝ)..1,
        (τ : ℝ) • matComm (dExpOp 𝕜 ((τ : 𝕜) • A) N) (expAd 𝕜 ((τ : 𝕜) • A) M) := by rfl

/-- Pointwise evaluation of `ddExpOp` via its integral representation. -/
theorem ddExpOp_apply (A M N : Matrix (Fin d) (Fin d) 𝕜) :
    ddExpOp 𝕜 A M N = dExpOp 𝕜 A M * dExpOp 𝕜 A N +
      ∫ τ in (0 : ℝ)..1,
        (τ : ℝ) • matComm (dExpOp 𝕜 ((τ : 𝕜) • A) N) (expAd 𝕜 ((τ : 𝕜) • A) M) := by rfl

@[simp, grind =]
theorem ddExpOp_zero_apply (M N : Matrix (Fin d) (Fin d) 𝕜) :
    ddExpOp 𝕜 (0 : Matrix (Fin d) (Fin d) 𝕜) M N = (2⁻¹ : 𝕜) • (M * N + N * M) := by
  rw [ddExpOp_apply]
  have hint :
      (∫ τ in (0 : ℝ)..1,
          (τ : ℝ) • matComm (dExpOp 𝕜 ((τ : 𝕜) • (0 : Matrix (Fin d) (Fin d) 𝕜)) N)
            (expAd 𝕜 ((τ : 𝕜) • (0 : Matrix (Fin d) (Fin d) 𝕜)) M)) =
        ((2 : ℝ)⁻¹) • matComm N M := by
    simp only [smul_zero, dExpOp_zero, expAd_zero, ContinuousLinearMap.id_apply]
    simpa only [pow_one, Nat.cast_one, one_add_one_eq_two] using
      intervalIntegral.integral_smul_const (f := fun τ : ℝ ↦ τ ^ 1) (matComm N M) |>.trans
        (congrArg (· • matComm N M) (unit_intervalIntegral_pow 1))
  rw [dExpOp_zero, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, hint,
    RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  push_cast; ext i j
  change (M * N) i j + (2⁻¹ : 𝕜) * ((N * M) i j - (M * N) i j) =
    (2⁻¹ : 𝕜) * ((M * N) i j + (N * M) i j)
  ring

/-- Operator-norm bound `‖ddExpOp 𝕜 A‖ ≤ 3 * Real.exp (4 * ‖A‖)`. -/
theorem norm_ddExpOp_le (A : Matrix (Fin d) (Fin d) 𝕜) :
    ‖ddExpOp 𝕜 A‖ ≤ 3 * Real.exp (4 * ‖A‖) :=
  LinearMap.mkContinuous₂_norm_le (ddExpLinear A) (by positivity) (ddExpLinear_bound A)

/-- Pointwise spectral-norm bound `‖ddExpOp 𝕜 A M N‖ ≤ 3 * Real.exp (4 * ‖A‖) * ‖M‖ * ‖N‖`. -/
theorem norm_ddExpOp_apply_le (A M N : Matrix (Fin d) (Fin d) 𝕜) :
    ‖ddExpOp 𝕜 A M N‖ ≤ 3 * Real.exp (4 * ‖A‖) * ‖M‖ * ‖N‖ :=
  ddExpLinear_bound A M N

/-- Joint continuity of `(A, (M, N)) ↦ ddExpOp 𝕜 A M N` on `(d × d)` matrices. -/
theorem continuous_ddExpOp_uncurry :
    Continuous (fun p : Matrix (Fin d) (Fin d) 𝕜 ×
        (Matrix (Fin d) (Fin d) 𝕜 × Matrix (Fin d) (Fin d) 𝕜) ↦
      ddExpOp 𝕜 p.1 p.2.1 p.2.2) := by
  let E := Matrix (Fin d) (Fin d) 𝕜
  rw [show (fun p : E × (E × E) ↦ ddExpOp 𝕜 p.1 p.2.1 p.2.2) =
      fun p ↦ dExpOp 𝕜 p.1 p.2.1 * dExpOp 𝕜 p.1 p.2.2 +
        ∫ τ in (0 : ℝ)..1,
          (τ : ℝ) • matComm (dExpOp 𝕜 ((τ : 𝕜) • p.1) p.2.2)
            (expAd 𝕜 ((τ : 𝕜) • p.1) p.2.1) from
    funext fun p ↦ ddExpOp_apply p.1 p.2.1 p.2.2]
  have h1 : Continuous (fun p : E × (E × E) ↦ dExpOp 𝕜 p.1 p.2.1 * dExpOp 𝕜 p.1 p.2.2) :=
    (continuous_dExpOp_comp (f := fun p : E × (E × E) ↦ p.1)
        (g := fun p : E × (E × E) ↦ p.2.1) continuous_fst
        (continuous_fst.comp continuous_snd)).mul
      (continuous_dExpOp_comp (f := fun p : E × (E × E) ↦ p.1)
        (g := fun p : E × (E × E) ↦ p.2.2) continuous_fst
        (continuous_snd.comp continuous_snd))
  refine h1.add ?_
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  have hτY : Continuous (fun q : (E × (E × E)) × ℝ ↦ ((q.2 : 𝕜) • q.1.1 : E)) :=
    Continuous.smul (f := fun q : (E × (E × E)) × ℝ ↦ (q.2 : 𝕜))
      (RCLike.continuous_ofReal.comp continuous_snd) (continuous_fst.comp continuous_fst)
  have hd : Continuous (fun q : (E × (E × E)) × ℝ ↦ dExpOp 𝕜 ((q.2 : 𝕜) • q.1.1) q.1.2.2) :=
    continuous_dExpOp_comp hτY
      (g := fun q : (E × (E × E)) × ℝ ↦ q.1.2.2)
      (continuous_snd.comp (continuous_snd.comp continuous_fst))
  have he : Continuous (fun q : (E × (E × E)) × ℝ ↦ expAd 𝕜 ((q.2 : 𝕜) • q.1.1) q.1.2.1) :=
    continuous_expAd_comp hτY
      (g := fun q : (E × (E × E)) × ℝ ↦ q.1.2.1)
      (continuous_fst.comp (continuous_snd.comp continuous_fst))
  have hcomm : Continuous (fun q : (E × (E × E)) × ℝ ↦
      matComm (dExpOp 𝕜 ((q.2 : 𝕜) • q.1.1) q.1.2.2)
        (expAd 𝕜 ((q.2 : 𝕜) • q.1.1) q.1.2.1)) := by
    simp only [matComm_def]; exact (hd.mul he).sub (he.mul hd)
  exact Continuous.smul (f := fun q : (E × (E × E)) × ℝ ↦ q.2) continuous_snd hcomm

/-- Unconditional joint summability on `ℕ × ℕ` of the product double series in `ddExpOp`. -/
theorem summable_ddExpOp_mul_uncurry (A M N : Matrix (Fin d) (Fin d) 𝕜) :
    Summable (fun p : ℕ × ℕ ↦
      (((p.1 + 1).factorial : 𝕜)⁻¹ • adPow 𝕜 A p.1 M) *
        (((p.2 + 1).factorial : 𝕜)⁻¹ • adPow 𝕜 A p.2 N)) := by
  have h1 : Summable (fun n : ℕ ↦ ‖(((n + 1).factorial : 𝕜)⁻¹) • adPow 𝕜 A n M‖) :=
    ((summable_dExpOp_term A).mapL (ContinuousLinearMap.apply 𝕜 _ M)).norm
  have h2 : Summable (fun m : ℕ ↦ ‖(((m + 1).factorial : 𝕜)⁻¹) • adPow 𝕜 A m N‖) :=
    ((summable_dExpOp_term A).mapL (ContinuousLinearMap.apply 𝕜 _ N)).norm
  have hprod : Summable (fun p : ℕ × ℕ ↦
      ‖(((p.1 + 1).factorial : 𝕜)⁻¹) • adPow 𝕜 A p.1 M‖ *
        ‖(((p.2 + 1).factorial : 𝕜)⁻¹) • adPow 𝕜 A p.2 N‖) :=
    h1.mul_of_nonneg h2 (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  exact Summable.of_norm_bounded hprod fun p ↦ norm_mul_le _ _

/-- Inner `m`-summability of the product double series in `ddExpOp`. -/
theorem summable_ddExpOp_mul_inner (A M N : Matrix (Fin d) (Fin d) 𝕜) (n : ℕ) :
    Summable (fun m : ℕ ↦
      (((n + 1).factorial : 𝕜)⁻¹ • adPow 𝕜 A n M) *
        (((m + 1).factorial : 𝕜)⁻¹ • adPow 𝕜 A m N)) :=
  (summable_ddExpOp_mul_uncurry A M N).prod_factor n

/-- Outer `n`-summability of the product double series in `ddExpOp`. -/
theorem summable_ddExpOp_mul_outer (A M N : Matrix (Fin d) (Fin d) 𝕜) :
    Summable (fun n : ℕ ↦ ∑' m : ℕ,
      (((n + 1).factorial : 𝕜)⁻¹ • adPow 𝕜 A n M) *
        (((m + 1).factorial : 𝕜)⁻¹ • adPow 𝕜 A m N)) :=
  (summable_ddExpOp_mul_uncurry A M N).prod

private lemma summable_norm_ddExpOp_comm_base (A M N : Matrix (Fin d) (Fin d) 𝕜) :
    Summable (fun p : ℕ × ℕ ↦
      ‖(((p.1 + 1).factorial * p.2.factorial : ℕ) : 𝕜)⁻¹ •
        matComm (adPow 𝕜 A p.1 N) (adPow 𝕜 A p.2 M)‖) := by
  have h1 : Summable (fun n : ℕ ↦ ‖(((n + 1).factorial : 𝕜)⁻¹) • adPow 𝕜 A n N‖) :=
    ((summable_dExpOp_term A).mapL (ContinuousLinearMap.apply 𝕜 _ N)).norm
  have h2 : Summable (fun m : ℕ ↦ ‖((m.factorial : 𝕜)⁻¹) • adPow 𝕜 A m M‖) :=
    ((summable_expAd_term A).mapL (ContinuousLinearMap.apply 𝕜 _ M)).norm
  have hprod : Summable (fun p : ℕ × ℕ ↦
      2 * (‖(((p.1 + 1).factorial : 𝕜)⁻¹) • adPow 𝕜 A p.1 N‖ *
        ‖((p.2.factorial : 𝕜)⁻¹) • adPow 𝕜 A p.2 M‖)) :=
    (h1.mul_of_nonneg h2 (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).mul_left 2
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hprod
  rw [norm_smul, norm_inv, RCLike.norm_natCast, norm_smul, norm_inv, RCLike.norm_natCast,
    norm_smul, norm_inv, RCLike.norm_natCast]
  calc
    (((p.1 + 1).factorial * p.2.factorial : ℕ) : ℝ)⁻¹ *
        ‖matComm (adPow 𝕜 A p.1 N) (adPow 𝕜 A p.2 M)‖
        ≤ (((p.1 + 1).factorial * p.2.factorial : ℕ) : ℝ)⁻¹ *
            (2 * ‖adPow 𝕜 A p.1 N‖ * ‖adPow 𝕜 A p.2 M‖) :=
      mul_le_mul_of_nonneg_left (norm_matComm_le _ _) (by positivity)
    _ = 2 * ((((p.1 + 1).factorial : ℝ)⁻¹ * ‖adPow 𝕜 A p.1 N‖) *
          ((p.2.factorial : ℝ)⁻¹ * ‖adPow 𝕜 A p.2 M‖)) := by
      push_cast; rw [mul_inv]; ring

/-- Unconditional joint summability on `ℕ × ℕ` of the commutator double series in `ddExpOp`. -/
theorem summable_ddExpOp_comm_uncurry (A M N : Matrix (Fin d) (Fin d) 𝕜) :
    Summable (fun p : ℕ × ℕ ↦
      (((p.1 + p.2 + 2) * (p.1 + 1).factorial * p.2.factorial : ℕ) : 𝕜)⁻¹ •
        matComm (adPow 𝕜 A p.1 N) (adPow 𝕜 A p.2 M)) := by
  refine Summable.of_norm_bounded (summable_norm_ddExpOp_comm_base A M N) fun p ↦ ?_
  rw [norm_smul, norm_inv, RCLike.norm_natCast, norm_smul, norm_inv, RCLike.norm_natCast]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hpos : (0 : ℝ) < (((p.1 + 1).factorial * p.2.factorial : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  refine inv_anti₀ hpos ?_
  exact_mod_cast (show (p.1 + 1).factorial * p.2.factorial ≤
      (p.1 + p.2 + 2) * (p.1 + 1).factorial * p.2.factorial by
    rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega))

/-- Inner `m`-summability of the commutator double series in `ddExpOp`. -/
theorem summable_ddExpOp_comm_inner (A M N : Matrix (Fin d) (Fin d) 𝕜) (n : ℕ) :
    Summable (fun m : ℕ ↦
      (((n + m + 2) * (n + 1).factorial * m.factorial : ℕ) : 𝕜)⁻¹ •
        matComm (adPow 𝕜 A n N) (adPow 𝕜 A m M)) :=
  (summable_ddExpOp_comm_uncurry A M N).prod_factor n

/-- Outer `n`-summability of the commutator double series in `ddExpOp`. -/
theorem summable_ddExpOp_comm_outer (A M N : Matrix (Fin d) (Fin d) 𝕜) :
    Summable (fun n : ℕ ↦ ∑' m : ℕ,
      (((n + m + 2) * (n + 1).factorial * m.factorial : ℕ) : 𝕜)⁻¹ •
        matComm (adPow 𝕜 A n N) (adPow 𝕜 A m M)) :=
  (summable_ddExpOp_comm_uncurry A M N).prod

/-- **Double power-series representation of `ddExpOp`**:
`ddExpOp 𝕜 A M N` equals the sum of the Cauchy product of `dExpOp 𝕜 A M` and `dExpOp 𝕜 A N` plus
the double commutator series with denominators `(n + m + 2) * (n + 1)! * m!`. -/
theorem ddExpOp_apply_eq_tsum (A M N : Matrix (Fin d) (Fin d) 𝕜) :
    ddExpOp 𝕜 A M N =
      (∑' n : ℕ, ∑' m : ℕ,
        (((n + 1).factorial : 𝕜)⁻¹ • adPow 𝕜 A n M) *
          (((m + 1).factorial : 𝕜)⁻¹ • adPow 𝕜 A m N)) +
      (∑' n : ℕ, ∑' m : ℕ,
        (((n + m + 2) * (n + 1).factorial * m.factorial : ℕ) : 𝕜)⁻¹ •
          matComm (adPow 𝕜 A n N) (adPow 𝕜 A m M)) := by
  let E := Matrix (Fin d) (Fin d) 𝕜
  rw [ddExpOp_apply]
  congr 1
  · have hsumM : Summable (fun n : ℕ ↦ (((n + 1).factorial : 𝕜)⁻¹) • adPow 𝕜 A n M) :=
      (summable_dExpOp_term A).mapL (ContinuousLinearMap.apply 𝕜 E M)
    have hsumN : Summable (fun m : ℕ ↦ (((m + 1).factorial : 𝕜)⁻¹) • adPow 𝕜 A m N) :=
      (summable_dExpOp_term A).mapL (ContinuousLinearMap.apply 𝕜 E N)
    rw [dExpOp_apply_eq_tsum A M]
    change ((ContinuousLinearMap.mul 𝕜 E).flip (dExpOp 𝕜 A N))
      (∑' n : ℕ, (((n + 1).factorial : 𝕜)⁻¹) • adPow 𝕜 A n M) = _
    rw [((ContinuousLinearMap.mul 𝕜 E).flip (dExpOp 𝕜 A N)).map_tsum hsumM]
    refine tsum_congr fun n ↦ ?_
    change (ContinuousLinearMap.mul 𝕜 E (((n + 1).factorial : 𝕜)⁻¹ • adPow 𝕜 A n M))
      (dExpOp 𝕜 A N) = _
    rw [dExpOp_apply_eq_tsum A N,
      (ContinuousLinearMap.mul 𝕜 E (((n + 1).factorial : 𝕜)⁻¹ • adPow 𝕜 A n M)).map_tsum hsumN]
    rfl
  · let c : ℕ × ℕ → E := fun p ↦
      (((p.1 + 1).factorial * p.2.factorial : ℕ) : 𝕜)⁻¹ •
        matComm (adPow 𝕜 A p.1 N) (adPow 𝕜 A p.2 M)
    have hc : Summable fun p ↦ ‖c p‖ := summable_norm_ddExpOp_comm_base A M N
    have hint := hasSum_unit_intervalIntegral_pow_smul hc (fun p : ℕ × ℕ ↦ p.1 + p.2 + 1)
    have hterm (p : ℕ × ℕ) :
        (((p.1 + p.2 + 1 : ℕ) + 1 : ℝ)⁻¹) • c p =
          (((p.1 + p.2 + 2) * (p.1 + 1).factorial * p.2.factorial : ℕ) : 𝕜)⁻¹ •
            matComm (adPow 𝕜 A p.1 N) (adPow 𝕜 A p.2 M) := by
      dsimp only [c]
      rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_smul]
      congr 1; push_cast; rw [mul_assoc, mul_inv, mul_inv]; ring
    have hfun (τ : ℝ) :
        (∑' p : ℕ × ℕ, (τ ^ (p.1 + p.2 + 1) : ℝ) • c p) =
          (τ : ℝ) • matComm (dExpOp 𝕜 ((τ : 𝕜) • A) N) (expAd 𝕜 ((τ : 𝕜) • A) M) := by
      have hτN : Summable (fun n : ℕ ↦ (((n + 1).factorial : 𝕜)⁻¹) • adPow 𝕜 ((τ : 𝕜) • A) n N) :=
        (summable_dExpOp_term ((τ : 𝕜) • A)).mapL (ContinuousLinearMap.apply 𝕜 E N)
      have hτM : Summable (fun m : ℕ ↦ ((m.factorial : 𝕜)⁻¹) • adPow 𝕜 ((τ : 𝕜) • A) m M) :=
        (summable_expAd_term ((τ : 𝕜) • A)).mapL (ContinuousLinearMap.apply 𝕜 E M)
      have hterm_τ (n m : ℕ) :
          (τ ^ (n + m + 1) : ℝ) • c (n, m) =
            matComm ((τ : 𝕜) • ((((n + 1).factorial : 𝕜)⁻¹) • adPow 𝕜 ((τ : 𝕜) • A) n N))
              (((m.factorial : 𝕜)⁻¹) • adPow 𝕜 ((τ : 𝕜) • A) m M) := by
        dsimp only [c]
        rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), adPow_smul, adPow_smul,
          FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply,
          Pi.smul_apply, matComm_smul_left, matComm_smul_left, matComm_smul_left,
          matComm_smul_right, matComm_smul_right]
        simp only [smul_smul]
        congr 1; push_cast [pow_add, pow_one]; rw [mul_inv]; ring
      have hprod_τ : Summable (fun p : ℕ × ℕ ↦ (τ ^ (p.1 + p.2 + 1) : ℝ) • c p) := by
        have h1 : Summable (fun n : ℕ ↦
            ‖(τ : 𝕜) • (((n + 1).factorial : 𝕜)⁻¹ • adPow 𝕜 ((τ : 𝕜) • A) n N)‖) :=
          (hτN.mapL (ContinuousLinearMap.lsmul 𝕜 𝕜 (τ : 𝕜))).norm
        have h2 : Summable (fun m : ℕ ↦
            ‖((m.factorial : 𝕜)⁻¹) • adPow 𝕜 ((τ : 𝕜) • A) m M‖) := hτM.norm
        have hb := (h1.mul_of_nonneg h2 (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).mul_left 2
        refine Summable.of_norm_bounded hb fun p ↦ ?_
        rw [hterm_τ p.1 p.2]
        exact (norm_matComm_le _ _).trans (by rw [mul_assoc])
      have hcomm_left (X : E) : matComm X (expAd 𝕜 ((τ : 𝕜) • A) M) =
          (-adOp 𝕜 (expAd 𝕜 ((τ : 𝕜) • A) M)) X := by
        simp only [FunLike.coe_neg, Pi.neg_apply, adOp_apply]
        exact matComm_anticomm _ _
      symm
      calc
        (τ : ℝ) • matComm (dExpOp 𝕜 ((τ : 𝕜) • A) N) (expAd 𝕜 ((τ : 𝕜) • A) M)
            = matComm ((τ : 𝕜) • dExpOp 𝕜 ((τ : 𝕜) • A) N) (expAd 𝕜 ((τ : 𝕜) • A) M) := by
          rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), matComm_smul_left]
        _ = (-adOp 𝕜 (expAd 𝕜 ((τ : 𝕜) • A) M))
              ((ContinuousLinearMap.lsmul 𝕜 𝕜 (τ : 𝕜))
                (∑' n : ℕ, (((n + 1).factorial : 𝕜)⁻¹) • adPow 𝕜 ((τ : 𝕜) • A) n N)) := by
          rw [hcomm_left, dExpOp_apply_eq_tsum]; rfl
        _ = ∑' n : ℕ,
              matComm ((τ : 𝕜) • ((((n + 1).factorial : 𝕜)⁻¹) • adPow 𝕜 ((τ : 𝕜) • A) n N))
                (expAd 𝕜 ((τ : 𝕜) • A) M) := by
          rw [(ContinuousLinearMap.lsmul 𝕜 𝕜 (τ : 𝕜)).map_tsum hτN,
            (-adOp 𝕜 (expAd 𝕜 ((τ : 𝕜) • A) M)).map_tsum
              (hτN.mapL (ContinuousLinearMap.lsmul 𝕜 𝕜 (τ : 𝕜)))]
          exact tsum_congr fun n ↦ (hcomm_left _).symm
        _ = ∑' n : ℕ, ∑' m : ℕ, (τ ^ (n + m + 1) : ℝ) • c (n, m) := by
          refine tsum_congr fun n ↦ ?_
          let Un := (τ : 𝕜) • ((((n + 1).factorial : 𝕜)⁻¹) • adPow 𝕜 ((τ : 𝕜) • A) n N)
          change adOp 𝕜 Un (expAd 𝕜 ((τ : 𝕜) • A) M) = _
          rw [expAd_apply_eq_tsum, (adOp 𝕜 Un).map_tsum hτM]
          exact tsum_congr fun m ↦ (hterm_τ n m).symm
        _ = ∑' p : ℕ × ℕ, (τ ^ (p.1 + p.2 + 1) : ℝ) • c p := hprod_τ.tsum_prod.symm
    simp_rw [hterm, hfun] at hint
    rw [← (summable_ddExpOp_comm_uncurry A M N).tsum_prod]
    exact hint.tsum_eq.symm

end DDExpOpAPI

private noncomputable def mapOfRealCLM {d : ℕ} :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℂ :=
  let : NormedAlgebra ℝ (Matrix (Fin d) (Fin d) ℂ) := Matrix.l2OpNormedAlgebraReal
  { toLinearMap :=
      { toFun := fun A ↦ A.map Complex.ofRealHom
        map_add' := fun A B ↦ by ext i j; simp
        map_smul' := fun r A ↦ by ext i j; simp [Complex.real_smul] }
    cont := by
      change Continuous (fun (A : Matrix (Fin d) (Fin d) ℝ) i j ↦ (A i j : ℂ))
      fun_prop }

/-- Compatibility of `ddExpOp` with complexification `Complex.ofRealHom`. -/
theorem map_ofReal_ddExpOp {d : ℕ} (A M N : Matrix (Fin d) (Fin d) ℝ) :
    (ddExpOp ℝ A M N).map Complex.ofRealHom =
      ddExpOp ℂ (A.map Complex.ofRealHom) (M.map Complex.ofRealHom) (N.map Complex.ofRealHom) := by
  let : NormedAlgebra ℝ (Matrix (Fin d) (Fin d) ℝ) := Matrix.l2OpNormedAlgebraReal
  let : NormedAlgebra ℝ (Matrix (Fin d) (Fin d) ℂ) := Matrix.l2OpNormedAlgebraReal
  have hi : IntervalIntegrable
      (fun τ : ℝ ↦ (τ : ℝ) • matComm (dExpOp ℝ (τ • A) N) (expAd ℝ (τ • A) M)) volume 0 1 :=
    intervalIntegrable_ddExpIntegrand A M N
  rw [ddExpOp_apply, ddExpOp_apply]
  have hmul :
      (dExpOp ℝ A M * dExpOp ℝ A N).map Complex.ofRealHom =
        dExpOp ℂ (A.map Complex.ofRealHom) (M.map Complex.ofRealHom) *
          dExpOp ℂ (A.map Complex.ofRealHom) (N.map Complex.ofRealHom) := by
    have hm : ∀ X Y : Matrix (Fin d) (Fin d) ℝ,
        (X * Y).map Complex.ofRealHom = X.map Complex.ofRealHom * Y.map Complex.ofRealHom := by
      intro X Y; ext i j
      change (((∑ k, X i k * Y k j : ℝ) : ℂ)) = ∑ k, (X i k : ℂ) * (Y k j : ℂ)
      push_cast; rfl
    rw [hm, map_ofReal_dExpOp, map_ofReal_dExpOp]
  have hadd : ∀ X Y : Matrix (Fin d) (Fin d) ℝ,
      (X + Y).map Complex.ofRealHom = X.map Complex.ofRealHom + Y.map Complex.ofRealHom :=
    mapOfRealCLM.map_add
  rw [hadd, hmul]
  congr 1
  change mapOfRealCLM (∫ τ in (0 : ℝ)..1,
    (τ : ℝ) • matComm (dExpOp ℝ (τ • A) N) (expAd ℝ (τ • A) M)) = _
  rw [← mapOfRealCLM.intervalIntegral_comp_comm hi]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  rw [_root_.map_smul mapOfRealCLM]
  change (τ : ℝ) • (matComm (dExpOp ℝ (τ • A) N) (expAd ℝ (τ • A) M)).map Complex.ofRealHom = _
  have hsmulA : (τ • A).map Complex.ofRealHom = (τ : ℂ) • A.map Complex.ofRealHom := by
    ext i j; simp
  rw [map_matComm, map_ofReal_dExpOp, map_ofReal_expAd, hsmulA]; rfl

end DDExpOp

/-! ### 2. First and Second Fréchet Differentials of the Matrix Exponential -/

section Differentials

variable {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}

/-- **First Fréchet differential of the matrix exponential**:
`fderiv 𝕜 exp A M = dExpOp 𝕜 A M * exp A`. -/
theorem fderiv_exp_eq_dExpOp_mul_exp (A M : Matrix (Fin d) (Fin d) 𝕜) :
    fderiv 𝕜 (NormedSpace.exp : Matrix (Fin d) (Fin d) 𝕜 → Matrix (Fin d) (Fin d) 𝕜) A M =
      dExpOp 𝕜 A M * exp A := by
  let E := Matrix (Fin d) (Fin d) 𝕜
  let : NormedAlgebra ℝ E := Matrix.l2OpNormedAlgebraReal
  let : NormedAlgebra ℚ E := TauCeti.normedAlgebraRatOfReal
  let : IsScalarTower ℝ 𝕜 E := isScalarTower_real_matrix
  rw [TauCeti.fderiv_exp, TauCeti.expFDeriv_apply_eq_integral]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun τ : ℝ ↦ exp ((1 - τ) • A) * M * exp (τ • A)) (1 : ℝ) (a := 0) (b := 1)
  simp only [sub_zero, sub_self, sub_sub_cancel] at hsub
  rw [← hsub]
  let Rexp : E →L[ℝ] E :=
    ContinuousLinearMap.restrictScalars ℝ ((ContinuousLinearMap.mul 𝕜 E).flip (exp A))
  have hcongr :
      (fun τ : ℝ ↦ exp (τ • A) * M * exp ((1 - τ) • A)) =
        fun τ : ℝ ↦ Rexp (expAd 𝕜 ((τ : 𝕜) • A) M) := by
    ext τ : 1
    have hsplit : ((1 - τ : ℝ) • A) = (-((τ : 𝕜) • A)) + (1 : 𝕜) • A := by
      rw [RCLike.real_smul_eq_coe_smul (K := 𝕜)]
      push_cast; rw [sub_eq_neg_add, add_smul, neg_smul]
    have hcomm : Commute (-((τ : 𝕜) • A)) ((1 : 𝕜) • A) :=
      (((Commute.refl A).smul_left _).neg_left).smul_right _
    change exp (τ • A) * M * exp ((1 - τ) • A) = expAd 𝕜 ((τ : 𝕜) • A) M * exp A
    rw [hsplit, NormedSpace.exp_add_of_commute hcomm, one_smul, expAd_apply_eq_conj,
      RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    simp only [mul_assoc]
  have hint : IntervalIntegrable (fun τ : ℝ ↦ expAd 𝕜 ((τ : 𝕜) • A) M) volume 0 1 :=
    (continuous_expAd_comp (by fun_prop) continuous_const).intervalIntegrable 0 1
  rw [hcongr, Rexp.intervalIntegral_comp_comm hint, ← dExpOp_apply_eq_integral]; rfl

/-- **Intertwining identity for `dExpOp` and `exp`**:
`dExpOp 𝕜 A M * exp A = exp A * dExpOp 𝕜 (-A) M`. -/
theorem dExpOp_mul_exp_eq_exp_mul_dExpOp_neg (A M : Matrix (Fin d) (Fin d) 𝕜) :
    dExpOp 𝕜 A M * exp A = exp A * dExpOp 𝕜 (-A) M := by
  let E := Matrix (Fin d) (Fin d) 𝕜
  let : NormedAlgebra ℝ E := Matrix.l2OpNormedAlgebraReal
  let : NormedAlgebra ℚ E := TauCeti.normedAlgebraRatOfReal
  let : IsScalarTower ℝ 𝕜 E := isScalarTower_real_matrix
  rw [← fderiv_exp_eq_dExpOp_mul_exp, TauCeti.fderiv_exp, TauCeti.expFDeriv_apply_eq_integral]
  let Lexp : E →L[ℝ] E :=
    ContinuousLinearMap.restrictScalars ℝ (ContinuousLinearMap.mul 𝕜 E (exp A))
  have hcongr :
      (fun τ : ℝ ↦ exp ((1 - τ) • A) * M * exp (τ • A)) =
        fun τ : ℝ ↦ Lexp (expAd 𝕜 ((τ : 𝕜) • (-A)) M) := by
    ext τ : 1
    have hsplit : ((1 - τ : ℝ) • A) = (1 : 𝕜) • A + (τ : 𝕜) • (-A) := by
      rw [RCLike.real_smul_eq_coe_smul (K := 𝕜)]
      push_cast; rw [sub_eq_add_neg, add_smul, smul_neg, neg_smul]
    have hcomm : Commute ((1 : 𝕜) • A) ((τ : 𝕜) • (-A)) :=
      (((Commute.refl A).neg_right).smul_left _).smul_right _
    change exp ((1 - τ) • A) * M * exp (τ • A) = exp A * expAd 𝕜 ((τ : 𝕜) • (-A)) M
    rw [hsplit, NormedSpace.exp_add_of_commute hcomm, one_smul, expAd_apply_eq_conj, smul_neg,
      neg_neg, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    simp only [mul_assoc]
  have hint : IntervalIntegrable (fun τ : ℝ ↦ expAd 𝕜 ((τ : 𝕜) • (-A)) M) volume 0 1 :=
    (continuous_expAd_comp (by fun_prop) continuous_const).intervalIntegrable 0 1
  rw [hcongr, Lexp.intervalIntegral_comp_comm hint, ← dExpOp_apply_eq_integral]; rfl

/-- **Alternative right-multiplied first Fréchet differential**:
`fderiv 𝕜 exp A M = exp A * dExpOp 𝕜 (-A) M`. -/
theorem fderiv_exp_eq_exp_mul_dExpOp_neg (A M : Matrix (Fin d) (Fin d) 𝕜) :
    fderiv 𝕜 (NormedSpace.exp : Matrix (Fin d) (Fin d) 𝕜 → Matrix (Fin d) (Fin d) 𝕜) A M =
      exp A * dExpOp 𝕜 (-A) M :=
  (fderiv_exp_eq_dExpOp_mul_exp A M).trans (dExpOp_mul_exp_eq_exp_mul_dExpOp_neg A M)

section SecondDerivHelpers

attribute [local instance] Matrix.l2OpNormedAlgebraReal

private lemma hasDerivAt_const_add_coe_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] (X V : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ X + (s : 𝕜) • V) V t := by
  have heq : (fun s : ℝ ↦ X + (s : 𝕜) • V) = fun s : ℝ ↦ X + s • V := by
    ext s : 1; rw [RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  rw [heq]
  simpa only [one_smul, id_eq] using ((hasDerivAt_id t).smul_const V).const_add X

private lemma hasDerivAt_exp_line (X V : Matrix (Fin d) (Fin d) 𝕜) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ exp (X + (s : 𝕜) • V))
      (dExpOp 𝕜 (X + (t : 𝕜) • V) V * exp (X + (t : 𝕜) • V)) t := by
  let E := Matrix (Fin d) (Fin d) 𝕜
  let : NormedAlgebra ℚ E := TauCeti.normedAlgebraRatOfReal
  let : IsScalarTower ℝ 𝕜 E := isScalarTower_real_matrix
  have hline := hasDerivAt_const_add_coe_smul (𝕜 := 𝕜) X V t
  have hcomp := ((TauCeti.hasFDerivAt_exp (𝕂 := 𝕜) (X + (t : 𝕜) • V)).restrictScalars ℝ
    ).comp_hasDerivAt t hline
  refine hcomp.congr_deriv ?_
  change TauCeti.expFDeriv 𝕜 (X + (t : 𝕜) • V) V = _
  rw [← TauCeti.fderiv_exp, fderiv_exp_eq_dExpOp_mul_exp]

private lemma hasDerivAt_dExpOp_line (A M N : Matrix (Fin d) (Fin d) 𝕜) :
    HasDerivAt (fun t : ℝ ↦ dExpOp 𝕜 (A + (t : 𝕜) • N) M)
      (∫ τ in (0 : ℝ)..1,
        (τ : ℝ) • matComm (dExpOp 𝕜 ((τ : 𝕜) • A) N) (expAd 𝕜 ((τ : 𝕜) • A) M)) 0 := by
  let E := Matrix (Fin d) (Fin d) 𝕜
  let : NormedAlgebra ℚ E := TauCeti.normedAlgebraRatOfReal
  let F : ℝ → ℝ → E := fun t τ ↦
    exp ((τ : 𝕜) • (A + (t : 𝕜) • N)) * M * exp (-((τ : 𝕜) • (A + (t : 𝕜) • N)))
  let F' : ℝ → ℝ → E := fun t τ ↦
    (τ : ℝ) • matComm (dExpOp 𝕜 ((τ : 𝕜) • (A + (t : 𝕜) • N)) N)
      (expAd 𝕜 ((τ : 𝕜) • (A + (t : 𝕜) • N)) M)
  have hF_eq (t : ℝ) : dExpOp 𝕜 (A + (t : 𝕜) • N) M = ∫ τ in (0 : ℝ)..1, F t τ := by
    rw [dExpOp_apply_eq_integral]
    exact intervalIntegral.integral_congr fun τ _ ↦ expAd_apply_eq_conj _ M
  simp_rw [hF_eq]
  have hF0_eq : F' 0 = fun τ : ℝ ↦
      (τ : ℝ) • matComm (dExpOp 𝕜 ((τ : 𝕜) • A) N) (expAd 𝕜 ((τ : 𝕜) • A) M) := by
    ext τ : 1; simp [F']
  have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := (0 : ℝ)) (b := 1)
    (F := F) (F' := F') (x₀ := (0 : ℝ)) (s := Metric.ball (0 : ℝ) 1)
    (bound := fun _ ↦ 2 * Real.exp (4 * (‖A‖ + ‖N‖)) * ‖M‖ * ‖N‖)
    (Metric.ball_mem_nhds 0 zero_lt_one)
    (Filter.Eventually.of_forall fun t ↦ Continuous.aestronglyMeasurable (by fun_prop))
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
    (by rw [hF0_eq]; exact (continuous_ddExpIntegrand A M N).aestronglyMeasurable)
    (by
      refine ae_of_all _ fun τ hτ t ht ↦ ?_
      rw [Set.uIoc_of_le zero_le_one] at hτ
      rw [Metric.mem_ball, Real.dist_0_eq_abs] at ht
      have hX : ‖A + (t : 𝕜) • N‖ ≤ ‖A‖ + ‖N‖ := by
        refine (norm_add_le _ _).trans (add_le_add_right ?_ ‖A‖)
        rw [norm_smul, RCLike.norm_ofReal]
        exact mul_le_of_le_one_left (norm_nonneg N) ht.le
      exact norm_ddExpIntegrand_le hτ.1 hτ.2 hX)
    intervalIntegrable_const
    (by
      refine ae_of_all _ fun τ _ t _ ↦ ?_
      have hlin1 (s : ℝ) :
          (τ : 𝕜) • (A + (s : 𝕜) • N) = (τ : 𝕜) • A + (s : 𝕜) • ((τ : 𝕜) • N) := by
        rw [smul_add, smul_comm]
      have hlin2 (s : ℝ) :
          -((τ : 𝕜) • (A + (s : 𝕜) • N)) = -((τ : 𝕜) • A) + (s : 𝕜) • (-((τ : 𝕜) • N)) := by
        rw [smul_add, neg_add, smul_neg, smul_comm]
      have hd1 : HasDerivAt (fun s : ℝ ↦ exp ((τ : 𝕜) • (A + (s : 𝕜) • N)))
          (dExpOp 𝕜 ((τ : 𝕜) • (A + (t : 𝕜) • N)) ((τ : 𝕜) • N) *
            exp ((τ : 𝕜) • (A + (t : 𝕜) • N))) t := by
        simpa only [← hlin1] using hasDerivAt_exp_line ((τ : 𝕜) • A) ((τ : 𝕜) • N) t
      have hd2 : HasDerivAt (fun s : ℝ ↦ exp (-((τ : 𝕜) • (A + (s : 𝕜) • N))))
          (dExpOp 𝕜 (-((τ : 𝕜) • (A + (t : 𝕜) • N))) (-((τ : 𝕜) • N)) *
            exp (-((τ : 𝕜) • (A + (t : 𝕜) • N)))) t := by
        simpa only [← hlin2] using hasDerivAt_exp_line (-((τ : 𝕜) • A)) (-((τ : 𝕜) • N)) t
      refine ((hd1.mul_const M).mul hd2).congr_deriv ?_
      dsimp only [F']
      rw [dExpOp_mul_exp_eq_exp_mul_dExpOp_neg (-((τ : 𝕜) • (A + (t : 𝕜) • N))),
        neg_neg, map_neg, _root_.map_smul (dExpOp 𝕜 ((τ : 𝕜) • (A + (t : 𝕜) • N))),
        expAd_apply_eq_conj, RCLike.real_smul_eq_coe_smul (K := 𝕜), matComm_def]
      simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_neg, smul_sub, mul_assoc]
      abel)
  rw [← hF0_eq]; exact hmain.2

private lemma fderiv_two_exp_eq_ddExpOp_rev_mul_exp (A M N : Matrix (Fin d) (Fin d) 𝕜) :
    fderiv 𝕜 (fderiv 𝕜 (NormedSpace.exp :
      Matrix (Fin d) (Fin d) 𝕜 → Matrix (Fin d) (Fin d) 𝕜)) A N M =
      ddExpOp 𝕜 A M N * exp A := by
  let E := Matrix (Fin d) (Fin d) 𝕜
  let : NormedAlgebra ℚ E := TauCeti.normedAlgebraRatOfReal
  let : IsScalarTower ℝ 𝕜 E := isScalarTower_real_matrix
  let : IsScalarTower ℝ 𝕜 (E →L[𝕜] E) :=
    IsScalarTower.of_algebraMap_smul fun r L ↦ by
      ext X : 1; exact (RCLike.real_smul_eq_coe_smul (K := 𝕜) r (L X)).symm
  have hd_fderiv : DifferentiableAt 𝕜 (fderiv 𝕜 (NormedSpace.exp : E → E)) A := by
    have hc2 : ContDiff 𝕜 (2 : ℕ∞ω) (NormedSpace.exp : E → E) :=
      NormedSpace.contDiff_exp 𝕜
    exact (hc2.fderiv_right (m := (1 : ℕ∞ω)) (by norm_num)).differentiable (by simp) A
  have hline := hasDerivAt_const_add_coe_smul (𝕜 := 𝕜) A N 0
  have hlhs : HasDerivAt
      (fun t : ℝ ↦ fderiv 𝕜 (NormedSpace.exp : E → E) (A + (t : 𝕜) • N) M)
      (fderiv 𝕜 (fderiv 𝕜 (NormedSpace.exp : E → E)) A N M) 0 :=
    (((ContinuousLinearMap.apply 𝕜 E M).hasFDerivAt.comp A hd_fderiv.hasFDerivAt
      ).restrictScalars ℝ).comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  have hrhs : HasDerivAt (fun t : ℝ ↦ fderiv 𝕜 (NormedSpace.exp : E → E) (A + (t : 𝕜) • N) M)
      (ddExpOp 𝕜 A M N * exp A) 0 := by
    rw [show (fun t : ℝ ↦ fderiv 𝕜 (NormedSpace.exp : E → E) (A + (t : 𝕜) • N) M) =
        fun t : ℝ ↦ dExpOp 𝕜 (A + (t : 𝕜) • N) M * exp (A + (t : 𝕜) • N) from
      funext fun _ ↦ fderiv_exp_eq_dExpOp_mul_exp _ M]
    have h1 := hasDerivAt_dExpOp_line A M N
    have h2 : HasDerivAt (fun t : ℝ ↦ exp (A + (t : 𝕜) • N)) (dExpOp 𝕜 A N * exp A) 0 :=
      (hasDerivAt_exp_line A N 0).congr_deriv (by simp)
    refine (h1.mul h2).congr_deriv ?_
    have hA0 : A + ((0 : ℝ) : 𝕜) • N = A := by simp
    rw [hA0, ddExpOp_apply, add_mul, mul_assoc]; abel
  exact hlhs.unique hrhs

end SecondDerivHelpers

/-- **Symmetry of `ddExpOp`**: `ddExpOp 𝕜 A M N = ddExpOp 𝕜 A N M`. -/
theorem ddExpOp_symm (A M N : Matrix (Fin d) (Fin d) 𝕜) :
    ddExpOp 𝕜 A M N = ddExpOp 𝕜 A N M := by
  let E := Matrix (Fin d) (Fin d) 𝕜
  let : NormedAlgebra ℝ E := Matrix.l2OpNormedAlgebraReal
  let : NormedAlgebra ℚ E := TauCeti.normedAlgebraRatOfReal
  have hsymm : IsSymmSndFDerivAt 𝕜 (NormedSpace.exp : E → E) A :=
    (NormedSpace.contDiff_exp 𝕜 (k := ω)).contDiffAt.isSymmSndFDerivAt_of_omega
  have heq_mul : ddExpOp 𝕜 A M N * exp A = ddExpOp 𝕜 A N M * exp A := by
    rw [← fderiv_two_exp_eq_ddExpOp_rev_mul_exp A M N,
      ← fderiv_two_exp_eq_ddExpOp_rev_mul_exp A N M]; exact hsymm.eq N M
  have hcancel (X : E) : X * exp A * exp (-A) = X := by
    rw [mul_assoc, ← NormedSpace.exp_add_of_commute (Commute.refl A).neg_right,
      add_neg_cancel, exp_zero, mul_one]
  calc
    ddExpOp 𝕜 A M N = ddExpOp 𝕜 A M N * exp A * exp (-A) := (hcancel _).symm
    _ = ddExpOp 𝕜 A N M * exp A * exp (-A) := by rw [heq_mul]
    _ = ddExpOp 𝕜 A N M := hcancel _

/-- **Second Fréchet differential of the matrix exponential**:
`fderiv 𝕜 (fderiv 𝕜 exp) A N M = ddExpOp 𝕜 A N M * exp A`. -/
theorem fderiv_two_exp_eq_ddExpOp_mul_exp (A M N : Matrix (Fin d) (Fin d) 𝕜) :
    fderiv 𝕜 (fderiv 𝕜 (NormedSpace.exp :
      Matrix (Fin d) (Fin d) 𝕜 → Matrix (Fin d) (Fin d) 𝕜)) A N M =
      ddExpOp 𝕜 A N M * exp A := by
  rw [fderiv_two_exp_eq_ddExpOp_rev_mul_exp, ddExpOp_symm]

end Differentials

end Papers.arxiv_2001_01098
