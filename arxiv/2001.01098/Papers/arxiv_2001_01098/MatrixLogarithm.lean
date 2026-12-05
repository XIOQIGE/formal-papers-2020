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

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Algebra.Logarithm
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Matrix.L2OpNorm

import PaperLib.Analysis.BanachAlgebra.ExponentialLogarithm
import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import PaperLib.Analysis.Matrix.SchurTriangular
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Logarithm.Naturality
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Normed.Algebra.NilpotentExponential

/-!
# Matrix Logarithm on the Spectral Unit Ball

This module formalizes the algebraic, spectral, and integral representations of the matrix
logarithm from Section 2.3 of Kamm, Pagliarani, and Pascucci, *On the Stochastic Magnus Expansion
and Its Application to SPDEs* (`arXiv:2001.01098v5`), including the Mercator power series and
improper resolvent integral representations, spectral norm bounds, multi-valuedness witnesses, and
principal-strip uniqueness.

All operator norms use `Matrix.Norms.L2Operator` (the Euclidean spectral norm $\|M\|$).

## Main declarations

* `Papers.arxiv_2001_01098.isUnit_of_opNorm_sub_one_lt_one`,
  `Papers.arxiv_2001_01098.hasSum_mercator_log_matrix`,
  `Papers.arxiv_2001_01098.summable_mercator_log_matrix`,
  `Papers.arxiv_2001_01098.log_eq_tsum_mercator`,
  `Papers.arxiv_2001_01098.exp_log_of_opNorm_sub_one_lt_one`: nonsingularity, Mercator series
  convergence, and exponential inversion $\exp(\log M) = M$ for $\|M - I_d\| < 1$ over
  $\mathbb{R}$ and $\mathbb{C}$.
* `Papers.arxiv_2001_01098.isUnit_smul_one_add_of_opNorm_sub_one_lt_one`,
  `Papers.arxiv_2001_01098.opNorm_inv_smul_one_add_le`,
  `Papers.arxiv_2001_01098.integrableOn_and_integral_inv_one_add_pow`,
  `Papers.arxiv_2001_01098.integrableOn_resolvent_log`,
  `Papers.arxiv_2001_01098.log_eq_mul_resolvent_integral`: shifted resolvent invertibility,
  spectral norm decay, Bochner integrability on $[0, \infty)$, and the improper integral formula
  $\log M = (M - I_d) \int_0^\infty (1 + \mu)^{-1} (\mu I_d + M)^{-1} \, d\mu$.
* `Papers.arxiv_2001_01098.one_sub_opNorm_sub_one_pos`,
  `Papers.arxiv_2001_01098.opNorm_log_le_neg_log_one_sub`,
  `Papers.arxiv_2001_01098.opNorm_log_lt_pi_of_sub_one_lt`: spectral norm bound
  $\|\log M\| \le -\log(1 - \|M - I_d\|)$ and the threshold
  $\|M - I_d\| < 1 - e^{-\pi} \implies \|\log M\| < \pi$.
* `Papers.arxiv_2001_01098.exists_ne_zero_complex_exp_eq_one_fin_two`,
  `Papers.arxiv_2001_01098.exists_ne_zero_real_exp_eq_one_fin_two`,
  `Papers.arxiv_2001_01098.spectrum_log_im_mem_Ioo`,
  `Papers.arxiv_2001_01098.eq_log_of_exp_eq_of_spectrum_im_mem_Ioo`,
  `Papers.arxiv_2001_01098.eq_log_of_exp_eq_of_opNorm_lt_pi`,
  `Papers.arxiv_2001_01098.existsUnique_principal_log_matrix`: multi-valuedness witnesses over
  $\mathbb{C}$ and $\mathbb{R}$, together with sharp uniqueness of the principal logarithm in the
  strip $\{\lambda \in \mathbb{C} : |\mathrm{Im}\,\lambda| < \pi\}$.

## Source correspondence

* `magnus_final.tex` (`arXiv:2001.01098v5`):
  - `\label{lem:log_matrix}` and `\label{eq:log_M}` (lines 1701–1708):
    `Papers.arxiv_2001_01098.isUnit_of_opNorm_sub_one_lt_one`,
    `Papers.arxiv_2001_01098.hasSum_mercator_log_matrix`,
    `Papers.arxiv_2001_01098.log_eq_tsum_mercator`,
    `Papers.arxiv_2001_01098.exp_log_of_opNorm_sub_one_lt_one`,
    `Papers.arxiv_2001_01098.integrableOn_resolvent_log`,
    `Papers.arxiv_2001_01098.log_eq_mul_resolvent_integral`,
    `Papers.arxiv_2001_01098.eq_log_of_exp_eq_of_spectrum_im_mem_Ioo`,
    `Papers.arxiv_2001_01098.existsUnique_principal_log_matrix`.
  - `\label{estimate_log}` and `\label{eq:def_tau}` (lines 1709–1711, 1831, 1904–1905):
    `Papers.arxiv_2001_01098.opNorm_log_le_neg_log_one_sub`,
    `Papers.arxiv_2001_01098.opNorm_log_lt_pi_of_sub_one_lt`.

## Formalization notes

* Statement clarification on `\label{lem:log_matrix}` (`magnus_final.tex`, lines 1701–1704): an
  invertible matrix $M$ satisfying $\|M - I_d\| < 1$ admits infinitely many solutions $Y$ to
  $e^Y = M$ for $d \ge 1$ over $\mathbb{C}$ (for example $M = I_2$ with $Y = 2\pi i I_2$, recorded
  in `Papers.arxiv_2001_01098.exists_ne_zero_complex_exp_eq_one_fin_two`) and for $d \ge 2$ over
  $\mathbb{R}$ (for example $M = I_2$ with the $2\pi$-rotation generator, recorded in
  `Papers.arxiv_2001_01098.exists_ne_zero_real_exp_eq_one_fin_two`). Uniqueness holds for the
  principal branch whose eigenvalues have imaginary parts in $(-\pi, \pi)$ (and in particular
  whenever $\|Y\| < \pi$), established in
  `Papers.arxiv_2001_01098.eq_log_of_exp_eq_of_spectrum_im_mem_Ioo`,
  `Papers.arxiv_2001_01098.eq_log_of_exp_eq_of_opNorm_lt_pi`, and
  `Papers.arxiv_2001_01098.existsUnique_principal_log_matrix`.
-/

public section

noncomputable section

namespace Papers.arxiv_2001_01098

open Filter Matrix MeasureTheory NormedSpace Set
open scoped Matrix Matrix.Norms.L2Operator Topology

/-! ### 1. Mercator Series and Exponential Inverse on the Spectral Unit Ball -/

section MercatorAndInverse

variable {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}

/-- Every square matrix `M : Matrix (Fin d) (Fin d) 𝕜` within spectral norm `1` of the identity
(`‖M - 1‖ < 1`) is nonsingular (`IsUnit M`). -/
theorem isUnit_of_opNorm_sub_one_lt_one {M : Matrix (Fin d) (Fin d) 𝕜} (hM : ‖M - 1‖ < 1) :
    IsUnit M :=
  isUnit_of_l2_opNorm_sub_one_lt_one hM

/-- Positive domain guard for the scalar logarithm bound: `‖M - 1‖ < 1` implies
`0 < 1 - ‖M - 1‖`. -/
theorem one_sub_opNorm_sub_one_pos {M : Matrix (Fin d) (Fin d) 𝕜} (hM : ‖M - 1‖ < 1) :
    0 < 1 - ‖M - 1‖ :=
  sub_pos.mpr hM

/-- When `‖M - 1‖ < 1` in spectral norm, the reindexed Mercator series
`∑_{n=0}^∞ ((-1)^(n+2) / (n + 1)) • (M - 1)^(n + 1)` converges unconditionally to
`NormedSpace.log M`. -/
theorem hasSum_mercator_log_matrix {M : Matrix (Fin d) (Fin d) 𝕜} (hM : ‖M - 1‖ < 1) :
    HasSum (fun n : ℕ ↦ ((-1 : 𝕜) ^ (n + 2) / ((n + 1 : ℕ) : 𝕜)) • (M - 1) ^ (n + 1))
      (NormedSpace.log M) := by
  have hsum : HasSum (fun n : ℕ ↦ ((-1 : 𝕜) ^ (n + 1) / (n : 𝕜)) • (M - 1) ^ n)
      (NormedSpace.log M) := by
    rw [NormedSpace.log_eq_tsum 𝕜]
    exact (NormedSpace.logSeries_summable_of_norm_lt_one 𝕜 (Matrix (Fin d) (Fin d) 𝕜) hM).hasSum
  have hshift := (hasSum_nat_add_iff' 1).mpr hsum
  simpa only [Finset.sum_range_one, Nat.cast_zero, div_zero, zero_smul, sub_zero,
    Nat.cast_add, Nat.cast_one] using hshift

/-- When `‖M - 1‖ < 1` in spectral norm, the Mercator series for `NormedSpace.log M` is
summable. -/
theorem summable_mercator_log_matrix {M : Matrix (Fin d) (Fin d) 𝕜} (hM : ‖M - 1‖ < 1) :
    Summable (fun n : ℕ ↦ ((-1 : 𝕜) ^ (n + 2) / ((n + 1 : ℕ) : 𝕜)) • (M - 1) ^ (n + 1)) :=
  (hasSum_mercator_log_matrix hM).summable

/-- Mercator `tsum` representation `log M = ∑' n, ((-1)^(n+2) / (n + 1)) • (M - 1)^(n + 1)` for
`‖M - 1‖ < 1`. -/
theorem log_eq_tsum_mercator {M : Matrix (Fin d) (Fin d) 𝕜} (hM : ‖M - 1‖ < 1) :
    NormedSpace.log M =
      ∑' n : ℕ, ((-1 : 𝕜) ^ (n + 2) / ((n + 1 : ℕ) : 𝕜)) • (M - 1) ^ (n + 1) :=
  (hasSum_mercator_log_matrix hM).tsum_eq.symm

/-- On the open spectral unit ball `‖M - 1‖ < 1`, the matrix exponential inverts
`NormedSpace.log`: `exp (log M) = M`. -/
theorem exp_log_of_opNorm_sub_one_lt_one {M : Matrix (Fin d) (Fin d) 𝕜} (hM : ‖M - 1‖ < 1) :
    NormedSpace.exp (NormedSpace.log M) = M := by
  let : NormedAlgebra ℝ (Matrix (Fin d) (Fin d) 𝕜) := Matrix.l2OpNormedAlgebraReal
  let : NormedAlgebra ℚ (Matrix (Fin d) (Fin d) 𝕜) := TauCeti.normedAlgebraRatOfReal
  have hball : M ∈ Metric.ball (1 : Matrix (Fin d) (Fin d) 𝕜) 1 := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hM
  exact NormedSpace.exp_log_of_mem_ball hball

end MercatorAndInverse

/-! ### 2. Shifted Resolvent Bounds and Improper Integral Representation -/

section ResolventIntegral

variable {d : ℕ}

private lemma smul_one_add_eq_smul_one_sub (M : Matrix (Fin d) (Fin d) ℂ) {μ : ℝ}
    (hμ : 0 ≤ μ) :
    (μ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + M =
      ((1 + μ : ℝ) : ℂ) • (1 - (-(((1 + μ)⁻¹ : ℝ) : ℂ) • (M - 1))) := by
  have hpos : (0 : ℝ) < 1 + μ := by linarith
  rw [smul_sub, neg_smul, smul_neg, sub_neg_eq_add, smul_smul, ← Complex.ofReal_mul,
    mul_inv_cancel₀ hpos.ne', Complex.ofReal_one, one_smul, Complex.ofReal_add,
    Complex.ofReal_one, add_smul, one_smul]
  abel

private lemma norm_neg_inv_one_add_smul_sub_one_le (M : Matrix (Fin d) (Fin d) ℂ) {μ : ℝ}
    (hμ : 0 ≤ μ) :
    ‖-(((1 + μ)⁻¹ : ℝ) : ℂ) • (M - 1)‖ ≤ (1 + μ)⁻¹ * ‖M - 1‖ := by
  have hpos : (0 : ℝ) < 1 + μ := by linarith
  rw [neg_smul, norm_neg, norm_smul, Complex.norm_of_nonneg (inv_nonneg.mpr hpos.le)]

private lemma inv_one_add_mul_norm_lt_one {M : Matrix (Fin d) (Fin d) ℂ} (hM : ‖M - 1‖ < 1)
    {μ : ℝ} (hμ : 0 ≤ μ) :
    (1 + μ)⁻¹ * ‖M - 1‖ < 1 := by
  have h1 : (1 + μ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans_lt hM

private lemma smul_matrix_inv {A : Matrix (Fin d) (Fin d) ℂ} (hA : IsUnit A) {c : ℂ}
    (hc : c ≠ 0) : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  have hdetA : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  have hright : (c • A) * (c⁻¹ • A⁻¹) = 1 := by
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, mul_nonsing_inv A hdetA, one_smul]
  exact inv_eq_right_inv hright

/-- For `M : Matrix (Fin d) (Fin d) ℂ` with `‖M - 1‖ < 1` and every `μ ≥ 0`, the shifted matrix
`(μ : ℂ) • 1 + M` is invertible. -/
theorem isUnit_smul_one_add_of_opNorm_sub_one_lt_one {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : ‖M - 1‖ < 1) {μ : ℝ} (hμ : 0 ≤ μ) :
    IsUnit ((μ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + M) := by
  rw [smul_one_add_eq_smul_one_sub M hμ]
  have hpos : (0 : ℝ) < 1 + μ := by linarith
  have hc : IsUnit ((1 + μ : ℝ) : ℂ) := Ne.isUnit (Complex.ofReal_ne_zero.mpr hpos.ne')
  have hu : ‖-(((1 + μ)⁻¹ : ℝ) : ℂ) • (M - 1)‖ < 1 :=
    (norm_neg_inv_one_add_smul_sub_one_le M hμ).trans_lt (inv_one_add_mul_norm_lt_one hM hμ)
  have h1 : IsUnit (1 - (-(((1 + μ)⁻¹ : ℝ) : ℂ) • (M - 1))) := isUnit_one_sub_of_norm_lt_one hu
  rw [Algebra.smul_def]
  exact (hc.map _).mul h1

/-- Explicit spectral norm bound on the shifted resolvent: for `‖M - 1‖ < 1` and `μ ≥ 0`,
`0 < (1 + μ) * (1 - ‖M - 1‖)` and `‖((μ : ℂ) • 1 + M)⁻¹‖ ≤ ((1 + μ) * (1 - ‖M - 1‖))⁻¹`. -/
theorem opNorm_inv_smul_one_add_le {M : Matrix (Fin d) (Fin d) ℂ} (hM : ‖M - 1‖ < 1)
    {μ : ℝ} (hμ : 0 ≤ μ) :
    0 < (1 + μ) * (1 - ‖M - 1‖) ∧
      ‖((μ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + M)⁻¹‖ ≤ ((1 + μ) * (1 - ‖M - 1‖))⁻¹ := by
  have hpos : (0 : ℝ) < 1 + μ := by linarith
  have h1r : 0 < 1 - ‖M - 1‖ := sub_pos.mpr hM
  refine ⟨mul_pos hpos h1r, ?_⟩
  let u : Matrix (Fin d) (Fin d) ℂ := -(((1 + μ)⁻¹ : ℝ) : ℂ) • (M - 1)
  have hu_le : ‖u‖ ≤ (1 + μ)⁻¹ * ‖M - 1‖ := norm_neg_inv_one_add_smul_sub_one_le M hμ
  have hu_lt : (1 + μ)⁻¹ * ‖M - 1‖ < 1 := inv_one_add_mul_norm_lt_one hM hμ
  have hu1 : ‖1 - (1 - u)‖ ≤ (1 + μ)⁻¹ * ‖M - 1‖ := by simpa only [sub_sub_cancel] using hu_le
  have hunit1 : IsUnit (1 - u) := isUnit_one_sub_of_norm_lt_one (hu_le.trans_lt hu_lt)
  have hinv_le : ‖(1 - u)⁻¹‖ ≤ (1 - (1 + μ)⁻¹ * ‖M - 1‖)⁻¹ :=
    l2_opNorm_inv_le_of_l2_opNorm_sub_one_lt hu1 hu_lt
  have hne : ((1 + μ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  rw [smul_one_add_eq_smul_one_sub M hμ, smul_matrix_inv hunit1 hne, norm_smul,
     norm_inv, Complex.norm_of_nonneg hpos.le]
  calc
    (1 + μ)⁻¹ * ‖(1 - u)⁻¹‖
        ≤ (1 + μ)⁻¹ * (1 - (1 + μ)⁻¹ * ‖M - 1‖)⁻¹ :=
          mul_le_mul_of_nonneg_left hinv_le (inv_nonneg.mpr hpos.le)
    _ ≤ (1 + μ)⁻¹ * (1 - ‖M - 1‖)⁻¹ :=
          mul_le_mul_of_nonneg_left
            (inv_anti₀ h1r (sub_le_sub_left
              (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (by linarith))) 1))
            (inv_nonneg.mpr hpos.le)
    _ = ((1 + μ) * (1 - ‖M - 1‖))⁻¹ := (mul_inv (1 + μ) (1 - ‖M - 1‖)).symm

/-- Integrability on `[0, ∞)` and exact improper integral value `((k + 1) : ℝ)⁻¹` of the scalar
resolvent-majorant weight `μ ↦ ((1 + μ) ^ (k + 2))⁻¹` for every `k : ℕ`. -/
theorem integrableOn_and_integral_inv_one_add_pow (k : ℕ) :
    IntegrableOn (fun μ : ℝ ↦ ((1 + μ) ^ (k + 2))⁻¹) (Ici (0 : ℝ)) volume ∧
      (∫ μ in Ici (0 : ℝ), ((1 + μ) ^ (k + 2))⁻¹) = ((k + 1 : ℝ))⁻¹ := by
  let F : ℝ → ℝ := fun μ ↦ -(((k + 1 : ℝ))⁻¹ * ((1 + μ) ^ (k + 1))⁻¹)
  have hkpos : (0 : ℝ) < k + 1 := by positivity
  have hd : ∀ μ ∈ Ici (0 : ℝ), HasDerivAt F (((1 + μ) ^ (k + 2))⁻¹) μ := fun μ hμ ↦ by
    have h1μ : (0 : ℝ) < 1 + μ := by linarith [mem_Ici.mp hμ]
    have hpow := ((hasDerivAt_id μ).const_add 1).pow (k + 1)
    have hinv : HasDerivAt (fun t : ℝ ↦ ((1 + t) ^ (k + 1))⁻¹)
        (-(((k + 1 : ℕ) * (1 + μ) ^ k * 1) / ((1 + μ) ^ (k + 1)) ^ 2)) μ := by
      simpa only [Pi.inv_apply, neg_div] using! hpow.inv (pow_ne_zero _ h1μ.ne')
    refine ((hinv.const_mul ((k + 1 : ℝ))⁻¹).neg).congr_deriv ?_
    push_cast
    have hk_ne : (k + 1 : ℝ) ≠ 0 := hkpos.ne'
    have h1_ne : 1 + μ ≠ 0 := h1μ.ne'
    field_simp; ring
  have ht : Tendsto F atTop (𝓝 0) := by
    have htop : Tendsto (fun μ : ℝ ↦ (1 + μ) ^ (k + 1)) atTop atTop :=
      (tendsto_pow_atTop (Nat.succ_ne_zero k)).comp (tendsto_atTop_add_const_left _ 1 tendsto_id)
    have h0 : Tendsto (fun μ : ℝ ↦ ((k + 1 : ℝ))⁻¹ * ((1 + μ) ^ (k + 1))⁻¹) atTop
        (𝓝 (((k + 1 : ℝ))⁻¹ * 0)) := tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp htop)
    simpa only [F, mul_zero, neg_zero] using h0.neg
  have hint_Ioi : IntegrableOn (fun μ : ℝ ↦ ((1 + μ) ^ (k + 2))⁻¹) (Ioi (0 : ℝ)) volume :=
    integrableOn_Ioi_deriv_of_nonneg' hd
      (fun μ hμ ↦ inv_nonneg.mpr (pow_nonneg (by linarith [mem_Ioi.mp hμ]) _)) ht
  have hint_Ici := (integrableOn_Ici_iff_integrableOn_Ioi).mpr hint_Ioi
  refine ⟨hint_Ici, ?_⟩
  rw [integral_Ici_eq_integral_Ioi, integral_Ioi_of_hasDerivAt_of_tendsto' hd hint_Ioi ht]
  simp [F]

/-- Bochner integrability of the resolvent integrand
`μ ↦ ((1 + μ)⁻¹ : ℂ) • ((μ : ℂ) • 1 + M)⁻¹` on `[0, ∞)` whenever `‖M - 1‖ < 1`. -/
theorem integrableOn_resolvent_log {M : Matrix (Fin d) (Fin d) ℂ} (hM : ‖M - 1‖ < 1) :
    IntegrableOn
      (fun μ : ℝ ↦ (((1 + μ)⁻¹ : ℝ) : ℂ) • ((μ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + M)⁻¹)
      (Ici 0) volume := by
  let : NormedSpace ℝ (Matrix (Fin d) (Fin d) ℂ) := Matrix.l2OpNormedAlgebraReal.toNormedSpace
  have hmeas : Measurable (fun μ : ℝ ↦ (((1 + μ)⁻¹ : ℝ) : ℂ) • ((μ : ℂ) • 1 + M)⁻¹) := by fun_prop
  refine ((integrableOn_and_integral_inv_one_add_pow 0).1.const_mul
      (1 - ‖M - 1‖)⁻¹).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with μ hμ
  have hpos : (0 : ℝ) < 1 + μ := by linarith [mem_Ici.mp hμ]
  rw [norm_smul, Complex.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
  calc
    (1 + μ)⁻¹ * ‖((μ : ℂ) • 1 + M)⁻¹‖
        ≤ (1 + μ)⁻¹ * ((1 + μ) * (1 - ‖M - 1‖))⁻¹ :=
          mul_le_mul_of_nonneg_left (opNorm_inv_smul_one_add_le hM hμ).2 (inv_nonneg.mpr hpos.le)
    _ = (1 - ‖M - 1‖)⁻¹ * ((1 + μ) ^ 2)⁻¹ := by
          have h1r_ne : 1 - ‖M - 1‖ ≠ 0 := (sub_pos.mpr hM).ne'
          have h1μ_ne : 1 + μ ≠ 0 := hpos.ne'
          field_simp

private lemma hasSum_resolvent_integrand {M : Matrix (Fin d) (Fin d) ℂ} (hM : ‖M - 1‖ < 1)
    {μ : ℝ} (hμ : 0 ≤ μ) :
    HasSum (fun k : ℕ ↦ (((1 + μ) ^ (k + 2))⁻¹ : ℝ) • ((-1 : ℂ) ^ k • (M - 1) ^ k))
      ((((1 + μ)⁻¹ : ℝ) : ℂ) • ((μ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + M)⁻¹) := by
  have hpos : (0 : ℝ) < 1 + μ := by linarith
  have hne : ((1 + μ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  let u : Matrix (Fin d) (Fin d) ℂ := -(((1 + μ)⁻¹ : ℝ) : ℂ) • (M - 1)
  have hu : ‖u‖ < 1 :=
    (norm_neg_inv_one_add_smul_sub_one_le M hμ).trans_lt (inv_one_add_mul_norm_lt_one hM hμ)
  have hunit1 : IsUnit (1 - u) := isUnit_one_sub_of_norm_lt_one hu
  have hgeom : HasSum (fun k : ℕ ↦ u ^ k) (1 - u)⁻¹ := by
    simpa only [nonsing_inv_eq_ringInverse] using hasSum_geom_series_inverse u hu
  rw [smul_one_add_eq_smul_one_sub M hμ, smul_matrix_inv hunit1 hne, smul_smul,
    ← Complex.ofReal_inv]
  have hmap := hgeom.const_smul ((((1 + μ)⁻¹ : ℝ) : ℂ) * (((1 + μ)⁻¹ : ℝ) : ℂ))
  refine hmap.congr_fun fun k ↦ ?_
  have hupow : u ^ k = ((-(((1 + μ)⁻¹ : ℝ) : ℂ)) ^ k) • (M - 1) ^ k := smul_pow _ _ k
  rw [hupow, smul_smul, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
  congr 1
  have hne' : (1 : ℂ) + (μ : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  push_cast
  rw [pow_add, neg_pow ((1 + (μ : ℂ))⁻¹), inv_pow]
  field_simp
  exact mul_div_cancel_left₀ _ (pow_ne_zero 2 hne')

/-- Improper resolvent integral representation of the matrix logarithm (`\label{eq:log_M}`):
for `M : Matrix (Fin d) (Fin d) ℂ` with `‖M - 1‖ < 1`,
`NormedSpace.log M = (M - 1) * ∫ μ in Set.Ici 0, ((1 + μ)⁻¹ : ℂ) • ((μ : ℂ) • 1 + M)⁻¹`. -/
theorem log_eq_mul_resolvent_integral {M : Matrix (Fin d) (Fin d) ℂ} (hM : ‖M - 1‖ < 1) :
    NormedSpace.log M =
      (M - 1) * ∫ μ in Ici (0 : ℝ),
        (((1 + μ)⁻¹ : ℝ) : ℂ) • ((μ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + M)⁻¹ := by
  let : NormedAlgebra ℝ (Matrix (Fin d) (Fin d) ℂ) := Matrix.l2OpNormedAlgebraReal
  let F : ℕ → ℝ → Matrix (Fin d) (Fin d) ℂ :=
    fun k μ ↦ (((1 + μ) ^ (k + 2))⁻¹ : ℝ) • ((-1 : ℂ) ^ k • (M - 1) ^ k)
  let ν : Measure ℝ := volume.restrict (Ici (0 : ℝ))
  have hF_int : ∀ k : ℕ, Integrable (F k) ν := fun k ↦
    (integrableOn_and_integral_inv_one_add_pow k).1.smul_const _
  have hnorm_le : ∀ k : ℕ, (∫ μ, ‖F k μ‖ ∂ν) ≤ ‖M - 1‖ ^ k := fun k ↦ by
    have hcongr : (∫ μ, ‖F k μ‖ ∂ν) =
        ∫ μ in Ici (0 : ℝ), ((1 + μ) ^ (k + 2))⁻¹ * ‖(-1 : ℂ) ^ k • (M - 1) ^ k‖ := by
      refine setIntegral_congr_fun measurableSet_Ici fun μ hμ ↦ ?_
      have hpos : (0 : ℝ) ≤ ((1 + μ) ^ (k + 2))⁻¹ :=
        inv_nonneg.mpr (pow_nonneg (by linarith [mem_Ici.mp hμ]) _)
      rw [norm_smul, Real.norm_of_nonneg hpos]
    rw [hcongr, integral_mul_const, (integrableOn_and_integral_inv_one_add_pow k).2]
    have hinv1 : ((k + 1 : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos k)
    have hpow_le : ‖(-1 : ℂ) ^ k • (M - 1) ^ k‖ ≤ ‖M - 1‖ ^ k := by
      rw [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      cases k with
      | zero => simp only [pow_zero, l2_opNorm_one_le]
      | succ m => exact norm_pow_le' (M - 1) m.succ_pos
    exact (mul_le_of_le_one_left (norm_nonneg _) hinv1).trans hpow_le
  have hF_sum : Summable (fun k : ℕ ↦ ∫ μ, ‖F k μ‖ ∂ν) :=
    .of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _) hnorm_le
      (summable_geometric_of_lt_one (norm_nonneg _) hM)
  have hsum_int := hasSum_integral_of_summable_integral_norm hF_int hF_sum
  have htsum_eq : (∫ μ, (∑' k : ℕ, F k μ) ∂ν) =
      ∫ μ in Ici (0 : ℝ),
        (((1 + μ)⁻¹ : ℝ) : ℂ) • ((μ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + M)⁻¹ := by
    refine setIntegral_congr_fun measurableSet_Ici fun μ hμ ↦ ?_
    exact (hasSum_resolvent_integrand hM hμ).tsum_eq
  rw [htsum_eq] at hsum_int
  let mulLeftAdd : Matrix (Fin d) (Fin d) ℂ →+ Matrix (Fin d) (Fin d) ℂ :=
    AddMonoidHom.mk' (fun X ↦ (M - 1) * X) (fun X Y ↦ mul_add (M - 1) X Y)
  have hmul_cont : Continuous mulLeftAdd := continuous_const.mul continuous_id
  have hsum_mul := hsum_int.map mulLeftAdd hmul_cont
  rw [Function.comp_def] at hsum_mul
  have hterm : (fun k : ℕ ↦ mulLeftAdd (∫ μ, F k μ ∂ν)) =
      fun k : ℕ ↦ ((-1 : ℂ) ^ (k + 2) / ((k + 1 : ℕ) : ℂ)) • (M - 1) ^ (k + 1) := by
    funext k
    change (M - 1) * (∫ μ in Ici (0 : ℝ), F k μ) = _
    rw [integral_smul_const, (integrableOn_and_integral_inv_one_add_pow k).2,
      RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, mul_smul_comm, ← pow_succ']
    congr 1
    push_cast
    rw [pow_add (-1 : ℂ) k 2, show (-1 : ℂ) ^ 2 = 1 by norm_num, mul_one, div_eq_inv_mul,
      mul_comm]
  rw [hterm] at hsum_mul
  exact (hasSum_mercator_log_matrix hM).unique hsum_mul

end ResolventIntegral

/-! ### 3. Spectral Norm Estimate and `< π` Threshold -/

section SpectralNormEstimate

variable {𝕜 : Type*} [RCLike 𝕜] {d : ℕ}

/-- Spectral norm estimate (`\label{estimate_log}`): for `M : Matrix (Fin d) (Fin d) 𝕜` with
`‖M - 1‖ < 1`, `‖NormedSpace.log M‖ ≤ -Real.log (1 - ‖M - 1‖)`. -/
theorem opNorm_log_le_neg_log_one_sub {M : Matrix (Fin d) (Fin d) 𝕜} (hM : ‖M - 1‖ < 1) :
    ‖NormedSpace.log M‖ ≤ -Real.log (1 - ‖M - 1‖) := by
  have habs : |‖M - 1‖| < 1 := by rwa [abs_of_nonneg (norm_nonneg _)]
  have hlog := Real.hasSum_pow_div_log_of_abs_lt_one habs
  rw [log_eq_tsum_mercator hM]
  refine tsum_of_norm_bounded hlog fun n ↦ ?_
  rw [norm_smul, norm_div, norm_pow, norm_neg, norm_one, one_pow, RCLike.norm_natCast, one_div]
  have hpow : ‖(M - 1) ^ (n + 1)‖ ≤ ‖M - 1‖ ^ (n + 1) := norm_pow_le' (M - 1) n.succ_pos
  have hinv_nonneg : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ)⁻¹ := by positivity
  calc
    (((n + 1 : ℕ) : ℝ))⁻¹ * ‖(M - 1) ^ (n + 1)‖
        ≤ (((n + 1 : ℕ) : ℝ))⁻¹ * ‖M - 1‖ ^ (n + 1) :=
          mul_le_mul_of_nonneg_left hpow hinv_nonneg
    _ = ‖M - 1‖ ^ (n + 1) / (n + 1) := by
          rw [Nat.cast_add, Nat.cast_one, div_eq_inv_mul]

/-- Spectral-radius threshold corollary (`\label{eq:def_tau}`): if
`‖M - 1‖ < 1 - Real.exp (-Real.pi)`, then `‖NormedSpace.log M‖ < Real.pi`. -/
theorem opNorm_log_lt_pi_of_sub_one_lt {M : Matrix (Fin d) (Fin d) 𝕜}
    (hM : ‖M - 1‖ < 1 - Real.exp (-Real.pi)) :
    ‖NormedSpace.log M‖ < Real.pi := by
  have hexp_pos : 0 < Real.exp (-Real.pi) := Real.exp_pos _
  have hM1 : ‖M - 1‖ < 1 := hM.trans (by linarith)
  have hexp_lt : Real.exp (-Real.pi) < 1 - ‖M - 1‖ := by linarith
  have hlog_lt : -Real.pi < Real.log (1 - ‖M - 1‖) := by
    simpa only [Real.log_exp] using Real.log_lt_log hexp_pos hexp_lt
  exact (opNorm_log_le_neg_log_one_sub hM1).trans_lt (by linarith)

end SpectralNormEstimate

/-! ### 4. Non-Uniqueness Counterexamples and Principal-Strip Uniqueness -/

section UniquenessAndCounterexamples

/-- Complex multi-valuedness witness on `Fin 2`: `M = 1` satisfies `IsUnit M` and `‖M - 1‖ < 1`,
and `NormedSpace.exp 0 = M`, yet `Y = (2 * Real.pi * Complex.I) • 1 ≠ 0` also satisfies
`NormedSpace.exp Y = M`. -/
theorem exists_ne_zero_complex_exp_eq_one_fin_two :
    let M : Matrix (Fin 2) (Fin 2) ℂ := 1
    IsUnit M ∧ ‖M - 1‖ < 1 ∧ NormedSpace.exp (0 : Matrix (Fin 2) (Fin 2) ℂ) = M ∧
      ∃ Y : Matrix (Fin 2) (Fin 2) ℂ, Y ≠ 0 ∧ NormedSpace.exp Y = M := by
  refine ⟨isUnit_one, by rw [sub_self, norm_zero]; exact zero_lt_one, NormedSpace.exp_zero,
    ((2 * Real.pi : ℂ) * Complex.I) • (1 : Matrix (Fin 2) (Fin 2) ℂ), ?_, ?_⟩
  · intro h0
    have h00 := congrFun (congrFun h0 0) 0
    simp only [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, Matrix.zero_apply,
      mul_eq_zero, OfNat.ofNat_ne_zero, Complex.ofReal_eq_zero, Real.pi_ne_zero,
      Complex.I_ne_zero, or_self] at h00
  · rw [← Algebra.algebraMap_eq_smul_one, ← NormedSpace.algebraMap_exp_comm,
      ← Complex.exp_eq_exp_ℂ, Complex.exp_two_pi_mul_I, map_one]

/-- Real multi-valuedness witness on `Fin 2`: `M = 1` satisfies `IsUnit M` and `‖M - 1‖ < 1`,
and `NormedSpace.exp 0 = M`, yet the skew-symmetric `2π`-rotation generator
`Y = Matrix.of ![![0, -2 * Real.pi], ![2 * Real.pi, 0]] ≠ 0` also satisfies
`NormedSpace.exp Y = M`. -/
theorem exists_ne_zero_real_exp_eq_one_fin_two :
    let M : Matrix (Fin 2) (Fin 2) ℝ := 1
    IsUnit M ∧ ‖M - 1‖ < 1 ∧ NormedSpace.exp (0 : Matrix (Fin 2) (Fin 2) ℝ) = M ∧
      ∃ Y : Matrix (Fin 2) (Fin 2) ℝ, Y ≠ 0 ∧ NormedSpace.exp Y = M := by
  let : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℝ) := TauCeti.normedAlgebraRatOfReal
  let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -1], ![1, 0]]
  let Y : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -2 * Real.pi], ![2 * Real.pi, 0]]
  let φ : ℂ →+* Matrix (Fin 2) (Fin 2) ℝ :=
    { toFun := fun z ↦ z.re • (1 : Matrix (Fin 2) (Fin 2) ℝ) + z.im • J
      map_one' := by simp
      map_zero' := by simp
      map_add' := fun z w ↦ by
        simp only [Complex.add_re, Complex.add_im, add_smul]
        abel
      map_mul' := fun z w ↦ by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two] <;> ring }
  have hφ_cont : Continuous φ :=
    (Complex.continuous_re.smul continuous_const).add
      (Complex.continuous_im.smul continuous_const)
  have hφ_two_pi : φ ((2 * Real.pi : ℂ) * Complex.I) = Y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [φ, J, Y]
  refine ⟨isUnit_one, by rw [sub_self, norm_zero]; exact zero_lt_one, NormedSpace.exp_zero,
    Y, ?_, ?_⟩
  · intro h0
    have h10 := congrFun (congrFun h0 1) 0
    simp only [Y, of_apply, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.zero_apply,
      mul_eq_zero, OfNat.ofNat_ne_zero, Real.pi_ne_zero, or_self] at h10
  · rw [← hφ_two_pi, ← NormedSpace.map_exp φ hφ_cont, ← Complex.exp_eq_exp_ℂ,
      Complex.exp_two_pi_mul_I, map_one]

private lemma commute_of_hasSum {d : ℕ} {Y S : Matrix (Fin d) (Fin d) ℂ}
    {f : ℕ → Matrix (Fin d) (Fin d) ℂ} (hf : HasSum f S) (hcomm : ∀ n, Commute Y (f n)) :
    Commute Y S := by
  rw [commute_iff_eq]
  let mulL : Matrix (Fin d) (Fin d) ℂ →+ Matrix (Fin d) (Fin d) ℂ :=
    AddMonoidHom.mk' (fun X ↦ Y * X) (mul_add Y)
  let mulR : Matrix (Fin d) (Fin d) ℂ →+ Matrix (Fin d) (Fin d) ℂ :=
    AddMonoidHom.mk' (fun X ↦ X * Y) (fun X₁ X₂ ↦ add_mul X₁ X₂ Y)
  refine (hf.map mulL (continuous_const.mul continuous_id)).unique
    ((hf.map mulR (continuous_id.mul continuous_const)).congr_fun fun n ↦ (hcomm n).eq)

private lemma commute_self_exp {d : ℕ} (Y : Matrix (Fin d) (Fin d) ℂ) :
    Commute Y (NormedSpace.exp Y) := by
  let +nondep : NormedAlgebra ℚ (Matrix (Fin d) (Fin d) ℂ) := .restrictScalars ℚ ℂ _
  exact commute_of_hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) Y) fun n ↦
    ((Commute.refl Y).pow_right n).smul_right _

private lemma commute_log_of_commute {d : ℕ} {M Y : Matrix (Fin d) (Fin d) ℂ}
    (hM : ‖M - 1‖ < 1) (hYM : Commute Y M) :
    Commute Y (NormedSpace.log M) :=
  commute_of_hasSum (hasSum_mercator_log_matrix hM) fun n ↦
    (((hYM.sub_right (Commute.one_right Y)).pow_right (n + 1)).smul_right _)

private def unitaryConjRingEquiv {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ unitaryGroup (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ ≃+* Matrix (Fin d) (Fin d) ℂ where
  toFun X := star U * X * U
  invFun X := U * X * star U
  left_inv X := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U (star U), mem_unitaryGroup_iff.mp hU, Matrix.one_mul, Matrix.mul_one]
  right_inv X := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star U) U, mem_unitaryGroup_iff'.mp hU, Matrix.one_mul, Matrix.mul_one]
  map_mul' X Y := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U (star U), mem_unitaryGroup_iff.mp hU, Matrix.one_mul]
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]

private lemma normedSpaceLog_complex_eq_log {w : ℂ} (hw : ‖w - 1‖ < 1) :
    NormedSpace.log w = Complex.log w := by
  have h1 : HasSum (fun n : ℕ ↦ ((-1 : ℂ) ^ (n + 1) / (n : ℂ)) • (w - 1) ^ n)
      (NormedSpace.log w) := by
    rw [NormedSpace.log_eq_tsum ℂ]
    exact (NormedSpace.logSeries_summable_of_norm_lt_one ℂ ℂ hw).hasSum
  have h2 : HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ (n + 1) * (w - 1) ^ n / (n : ℂ)) (Complex.log w) := by
    simpa only [add_sub_cancel] using Complex.hasSum_taylorSeries_log hw
  exact h1.unique (h2.congr_fun fun n ↦ by rw [smul_eq_mul, div_mul_eq_mul_div])

private lemma isUpperTriangular_exp_of_isUpperTriangular {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsUpperTriangular) :
    (NormedSpace.exp A).IsUpperTriangular := fun i j hji ↦
  (exp_series_hasSum_exp_apply A i j).unique
    (hasSum_zero.congr_fun fun k ↦ by rw [(hA.pow k) hji, smul_zero])

private lemma hasSum_mercator_log_matrix_apply {d : ℕ} {T : Matrix (Fin d) (Fin d) ℂ}
    (hnorm : ‖T - 1‖ < 1) (i j : Fin d) :
    HasSum (fun n : ℕ ↦ ((-1 : ℂ) ^ (n + 2) / ((n + 1 : ℕ) : ℂ)) * ((T - 1) ^ (n + 1)) i j)
      ((NormedSpace.log T) i j) := by
  let ev : Matrix (Fin d) (Fin d) ℂ →+ ℂ := AddMonoidHom.mk' (fun X ↦ X i j) (fun _ _ ↦ rfl)
  refine ((hasSum_mercator_log_matrix hnorm).map ev (continuous_id.matrix_elem i j)).congr_fun
    fun n ↦ ?_
  change _ = (((-1 : ℂ) ^ (n + 2) / ((n + 1 : ℕ) : ℂ)) • (T - 1) ^ (n + 1)) i j
  rw [Matrix.smul_apply, smul_eq_mul]

private lemma log_apply_diag_of_isUpperTriangular {d : ℕ} {T : Matrix (Fin d) (Fin d) ℂ}
    (hT : T.IsUpperTriangular) (hnorm : ‖T - 1‖ < 1) (i : Fin d) :
    (NormedSpace.log T) i i = Complex.log (T i i) ∧ |(Complex.log (T i i)).im| < Real.pi / 2 := by
  have hsub_tri : (T - 1).IsUpperTriangular := hT.sub blockTriangular_one
  have hTi_norm : ‖T i i - 1‖ < 1 := by
    simpa only [Matrix.sub_apply, one_apply_eq] using
      (norm_apply_le_l2_opNorm (T - 1) i i).trans_lt hnorm
  have hdiag_sum : HasSum
      (fun n : ℕ ↦ ((-1 : ℂ) ^ (n + 2) / ((n + 1 : ℕ) : ℂ)) * (T i i - 1) ^ (n + 1))
      ((NormedSpace.log T) i i) :=
    (hasSum_mercator_log_matrix_apply hnorm i i).congr_fun fun n ↦ by
      rw [pow_apply_diag_of_isUpperTriangular hsub_tri, Matrix.sub_apply, one_apply_eq]
  have hscalar_sum : HasSum
      (fun n : ℕ ↦ ((-1 : ℂ) ^ (n + 2) / ((n + 1 : ℕ) : ℂ)) * (T i i - 1) ^ (n + 1))
      (NormedSpace.log (T i i)) := by
    have hs : HasSum (fun n : ℕ ↦ ((-1 : ℂ) ^ (n + 1) / (n : ℂ)) • (T i i - 1) ^ n)
        (NormedSpace.log (T i i)) := by
      rw [NormedSpace.log_eq_tsum ℂ]
      exact (NormedSpace.logSeries_summable_of_norm_lt_one ℂ ℂ hTi_norm).hasSum
    simpa only [Finset.sum_range_one, Nat.cast_zero, div_zero, zero_smul, zero_mul, sub_zero,
      Nat.cast_add, Nat.cast_one, smul_eq_mul] using (hasSum_nat_add_iff' 1).mpr hs
  have heq : (NormedSpace.log T) i i = Complex.log (T i i) :=
    (hdiag_sum.unique hscalar_sum).trans (normedSpaceLog_complex_eq_log hTi_norm)
  have hre : 0 < (T i i).re := by
    have habs : |(T i i - 1).re| < 1 := (Complex.abs_re_le_norm (T i i - 1)).trans_lt hTi_norm
    rw [Complex.sub_re, Complex.one_re] at habs
    linarith [(abs_lt.mp habs).1]
  exact ⟨heq, by rw [Complex.log_im, Complex.abs_arg_lt_pi_div_two_iff]; exact Or.inl hre⟩

private lemma mem_spectrum_iff_eval_charpoly_eq_zero {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (z : ℂ) : z ∈ spectrum ℂ A ↔ A.charpoly.eval z = 0 := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Classical.not_not,
    Matrix.eval_charpoly]
  rfl

private lemma diag_mem_spectrum_of_unitary_upperTriangular {d : ℕ}
    {A U : Matrix (Fin d) (Fin d) ℂ} (hU : U ∈ unitaryGroup (Fin d) ℂ)
    (hT : (star U * A * U).IsUpperTriangular) (i : Fin d) :
    (star U * A * U) i i ∈ spectrum ℂ A := by
  rw [mem_spectrum_iff_eval_charpoly_eq_zero,
    charpoly_eq_prod_of_mem_unitaryGroup_isUpperTriangular hU hT, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

private lemma exists_diag_eq_of_mem_spectrum_of_unitary_upperTriangular {d : ℕ}
    {A U : Matrix (Fin d) (Fin d) ℂ} (hU : U ∈ unitaryGroup (Fin d) ℂ)
    (hT : (star U * A * U).IsUpperTriangular) {z : ℂ} (hz : z ∈ spectrum ℂ A) :
    ∃ i : Fin d, z = (star U * A * U) i i := by
  rw [mem_spectrum_iff_eval_charpoly_eq_zero,
    charpoly_eq_prod_of_mem_unitaryGroup_isUpperTriangular hU hT, Polynomial.eval_prod,
    Finset.prod_eq_zero_iff] at hz
  obtain ⟨i, _, hi⟩ := hz
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi
  exact ⟨i, hi⟩

private lemma opNorm_star_unitary_conj {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ unitaryGroup (Fin d) ℂ) (A : Matrix (Fin d) (Fin d) ℂ) :
    ‖star U * A * U‖ = ‖A‖ := by
  have hrew : star U * A * U =
      ((star ⟨U, hU⟩ : unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) * A *
        (((star ⟨U, hU⟩ : unitaryGroup (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ)ᴴ) := by
    change star U * A * U = star U * A * (star U)ᴴ
    rw [star_eq_conjTranspose, conjTranspose_conjTranspose]
  rw [hrew, l2_opNorm_unitary_conj]

/-- Every eigenvalue `z ∈ spectrum ℂ (NormedSpace.log M)` of a complex matrix `M` with
`‖M - 1‖ < 1` has imaginary part in `(-π / 2, π / 2)` (and hence in the principal strip
`(-π, π)`). -/
theorem spectrum_log_im_mem_Ioo {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ} (hM : ‖M - 1‖ < 1) :
    ∀ z ∈ spectrum ℂ (NormedSpace.log M),
      z.im ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧ z.im ∈ Ioo (-Real.pi) Real.pi := by
  obtain ⟨U, hU, hTM⟩ := exists_mem_unitaryGroup_isUpperTriangular M
  let φ := unitaryConjRingEquiv hU
  have hφ_cont : Continuous φ := (continuous_const.mul continuous_id).mul continuous_const
  have hφ_symm_cont : Continuous φ.symm :=
    (continuous_const.mul continuous_id).mul continuous_const
  have hTL_eq : star U * NormedSpace.log M * U = NormedSpace.log (star U * M * U) :=
    φ.map_log_of_continuous hφ_cont hφ_symm_cont M
  have hTM_norm : ‖star U * M * U - 1‖ < 1 := by
    have hsub : star U * M * U - 1 = star U * (M - 1) * U := by
      change φ M - 1 = φ (M - 1)
      rw [map_sub, map_one]
    rwa [hsub, opNorm_star_unitary_conj hU]
  have hTL_tri : (star U * NormedSpace.log M * U).IsUpperTriangular := by
    rw [hTL_eq]
    intro i j hji
    have hsub_tri : (star U * M * U - 1).IsUpperTriangular := hTM.sub blockTriangular_one
    exact (hasSum_mercator_log_matrix_apply hTM_norm i j).unique
      (hasSum_zero.congr_fun fun n ↦ by rw [(hsub_tri.pow (n + 1)) hji, mul_zero])
  intro z hz
  obtain ⟨i, rfl⟩ := exists_diag_eq_of_mem_spectrum_of_unitary_upperTriangular hU hTL_tri hz
  rw [hTL_eq]
  obtain ⟨hdiag_eq, him_lt⟩ := log_apply_diag_of_isUpperTriangular hTM hTM_norm i
  rw [hdiag_eq]
  have h1 : (Complex.log ((star U * M * U) i i)).im ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    abs_lt.mp him_lt
  exact ⟨h1, ⟨by linarith [Real.pi_pos, h1.1], by linarith [Real.pi_pos, h1.2]⟩⟩

/-- **Sharp principal-strip uniqueness of the matrix logarithm**: if `M : Matrix (Fin d) (Fin d) ℂ`
satisfies `‖M - 1‖ < 1`, `NormedSpace.exp Y = M`, and every eigenvalue of `Y` has imaginary part
in `(-π, π)`, then `Y = NormedSpace.log M`. -/
theorem eq_log_of_exp_eq_of_spectrum_im_mem_Ioo {d : ℕ} {M Y : Matrix (Fin d) (Fin d) ℂ}
    (hM : ‖M - 1‖ < 1) (hexp : NormedSpace.exp Y = M)
    (him : ∀ z ∈ spectrum ℂ Y, z.im ∈ Ioo (-Real.pi) Real.pi) :
    Y = NormedSpace.log M := by
  let L : Matrix (Fin d) (Fin d) ℂ := NormedSpace.log M
  have hYM : Commute Y M := hexp ▸ commute_self_exp Y
  have hYL : Commute Y L := commute_log_of_commute hM hYM
  let D : Matrix (Fin d) (Fin d) ℂ := Y - L
  have hexpD : NormedSpace.exp D = 1 := by
    let +nondep : NormedAlgebra ℚ (Matrix (Fin d) (Fin d) ℂ) := .restrictScalars ℚ ℂ _
    rw [show D = Y + (-L) from sub_eq_add_neg Y L,
      NormedSpace.exp_add_of_commute hYL.neg_right, hexp,
      ← exp_log_of_opNorm_sub_one_lt_one hM]
    exact exp_mul_exp_neg L
  let fam : Bool → Matrix (Fin d) (Fin d) ℂ := fun b ↦ if b then L else Y
  have hpair : Pairwise fun b₁ b₂ : Bool ↦ Commute (fam b₁) (fam b₂) := by
    intro b₁ b₂ hne
    cases b₁ <;> cases b₂
    · exact absurd rfl hne
    · exact hYL
    · exact hYL.symm
    · exact absurd rfl hne
  obtain ⟨U, hU, htri⟩ :=
    exists_mem_unitaryGroup_forall_isUpperTriangular_of_pairwise_commute fam hpair
  have hTY : (star U * Y * U).IsUpperTriangular := htri false
  have hTL : (star U * L * U).IsUpperTriangular := htri true
  let φ := unitaryConjRingEquiv hU
  have hφ_cont : Continuous φ := (continuous_const.mul continuous_id).mul continuous_const
  have hφ_symm_cont : Continuous φ.symm :=
    (continuous_const.mul continuous_id).mul continuous_const
  let TM : Matrix (Fin d) (Fin d) ℂ := star U * M * U
  have hTM_exp : TM = NormedSpace.exp (star U * Y * U) := by
    let +nondep : NormedAlgebra ℚ (Matrix (Fin d) (Fin d) ℂ) := .restrictScalars ℚ ℂ _
    change φ M = NormedSpace.exp (φ Y)
    rw [← hexp, NormedSpace.map_exp φ hφ_cont Y]
  have hTM_tri : TM.IsUpperTriangular := hTM_exp ▸ isUpperTriangular_exp_of_isUpperTriangular hTY
  have hTM_norm : ‖TM - 1‖ < 1 := by
    have hsub : TM - 1 = star U * (M - 1) * U := by
      change φ M - 1 = φ (M - 1)
      rw [map_sub, map_one]
    rwa [hsub, opNorm_star_unitary_conj hU]
  have hTL_eq : star U * L * U = NormedSpace.log TM :=
    φ.map_log_of_continuous hφ_cont hφ_symm_cont M
  let TD : Matrix (Fin d) (Fin d) ℂ := star U * D * U
  have hTD_eq : TD = star U * Y * U - star U * L * U := map_sub φ Y L
  have hTD_tri : TD.IsUpperTriangular := hTD_eq ▸ hTY.sub hTL
  have hTD_exp : NormedSpace.exp TD = 1 := by
    let +nondep : NormedAlgebra ℚ (Matrix (Fin d) (Fin d) ℂ) := .restrictScalars ℚ ℂ _
    change NormedSpace.exp (φ D) = 1
    rw [← NormedSpace.map_exp φ hφ_cont D, hexpD, map_one]
  have hTD_diag : ∀ i : Fin d, TD i i = 0 := fun i ↦ by
    have hexp_diag : Complex.exp (TD i i) = 1 := by
      rw [Complex.exp_eq_exp_ℂ, ← hTD_tri.exp_apply_diag i, hTD_exp, one_apply_eq]
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp_diag
    have hy_mem : (star U * Y * U) i i ∈ spectrum ℂ Y :=
      diag_mem_spectrum_of_unitary_upperTriangular hU hTY i
    have hy_im : |((star U * Y * U) i i).im| < Real.pi := abs_lt.mpr (him _ hy_mem)
    obtain ⟨hL_diag, hL_im⟩ := log_apply_diag_of_isUpperTriangular hTM_tri hTM_norm i
    have hTD_im : |(TD i i).im| < 2 * Real.pi := by
      rw [hTD_eq, Matrix.sub_apply, Complex.sub_im, hTL_eq, hL_diag]
      calc
        |((star U * Y * U) i i).im - (Complex.log (TM i i)).im|
            ≤ |((star U * Y * U) i i).im| + |(Complex.log (TM i i)).im| := abs_sub _ _
        _ < Real.pi + Real.pi / 2 := add_lt_add hy_im hL_im
        _ < 2 * Real.pi := by linarith [Real.pi_pos]
    have hm_im : (TD i i).im = (m : ℝ) * (2 * Real.pi) := by rw [hm]; simp [mul_assoc]
    have htwo_pi : 0 < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
    rw [hm_im, abs_mul, abs_of_pos htwo_pi] at hTD_im
    have hm_abs : |(m : ℝ)| < 1 := (mul_lt_iff_lt_one_left htwo_pi).mp hTD_im
    have hm_zero : m = 0 := by
      obtain ⟨h1, h2⟩ := abs_lt.mp hm_abs
      have h1' : (-1 : ℤ) < m := by exact_mod_cast h1
      have h2' : m < (1 : ℤ) := by exact_mod_cast h2
      omega
    rw [hm, hm_zero, Int.cast_zero, zero_mul]
  have hnil : IsNilpotent TD := isNilpotent_of_isUpperTriangular_of_diag_eq_zero hTD_tri hTD_diag
  have hTD_nil_exp : IsNilpotent.exp TD = 1 := by rw [← hnil.normedSpace_exp_eq_exp, hTD_exp]
  have hTD_zero : TD = 0 := by
    have hlog := congrArg IsNilpotent.log hTD_nil_exp
    rwa [IsNilpotent.log_exp hnil, IsNilpotent.log_one] at hlog
  have hφD_zero : φ D = φ 0 := by rw [map_zero]; exact hTD_zero
  exact sub_eq_zero.mp (φ.injective hφD_zero)

/-- Uniqueness of the matrix logarithm on the spectral ball `‖Y‖ < π`: if `‖M - 1‖ < 1`,
`‖Y‖ < Real.pi`, and `NormedSpace.exp Y = M`, then `Y = NormedSpace.log M`. -/
theorem eq_log_of_exp_eq_of_opNorm_lt_pi {d : ℕ} {M Y : Matrix (Fin d) (Fin d) ℂ}
    (hM : ‖M - 1‖ < 1) (hY : ‖Y‖ < Real.pi) (hexp : NormedSpace.exp Y = M) :
    Y = NormedSpace.log M := by
  refine eq_log_of_exp_eq_of_spectrum_im_mem_Ioo hM hexp fun z hz ↦ ?_
  obtain ⟨U, hU, hTY⟩ := exists_mem_unitaryGroup_isUpperTriangular Y
  obtain ⟨i, rfl⟩ := exists_diag_eq_of_mem_spectrum_of_unitary_upperTriangular hU hTY hz
  have hlt : ‖(star U * Y * U) i i‖ < Real.pi :=
    (norm_apply_le_l2_opNorm _ i i).trans_lt ((opNorm_star_unitary_conj hU Y).trans_lt hY)
  exact abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt hlt)

/-- **Principal-strip existence, uniqueness, representations, and norm bound for the matrix
logarithm** (`\label{lem:log_matrix}`): if `M : Matrix (Fin d) (Fin d) ℂ` is nonsingular
(`IsUnit M`) and `‖M - 1‖ < 1`, there exists a unique matrix `Y` with eigenvalues in the principal
strip `{z : ℂ | z.im ∈ (-π, π)}` and `NormedSpace.exp Y = M`, namely `Y = NormedSpace.log M`,
which simultaneously satisfies both representations in `\label{eq:log_M}` and the spectral norm
estimate `\label{estimate_log}`. -/
theorem existsUnique_principal_log_matrix {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hns : IsUnit M) (hM : ‖M - 1‖ < 1) :
    M * M⁻¹ = 1 ∧
      (∃! Y : Matrix (Fin d) (Fin d) ℂ,
        (∀ z ∈ spectrum ℂ Y, z.im ∈ Ioo (-Real.pi) Real.pi) ∧ NormedSpace.exp Y = M) ∧
      NormedSpace.log M =
        (∑' n : ℕ, ((-1 : ℂ) ^ (n + 2) / ((n + 1 : ℕ) : ℂ)) • (M - 1) ^ (n + 1)) ∧
      NormedSpace.log M =
        (M - 1) * ∫ μ in Ici (0 : ℝ),
          (((1 + μ)⁻¹ : ℝ) : ℂ) • ((μ : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + M)⁻¹ ∧
      ‖NormedSpace.log M‖ ≤ -Real.log (1 - ‖M - 1‖) := by
  refine ⟨mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hns),
    ⟨NormedSpace.log M,
      ⟨fun z hz ↦ (spectrum_log_im_mem_Ioo hM z hz).2, exp_log_of_opNorm_sub_one_lt_one hM⟩,
      fun Y ⟨him, hexp⟩ ↦ eq_log_of_exp_eq_of_spectrum_im_mem_Ioo hM hexp him⟩,
    log_eq_tsum_mercator hM, log_eq_mul_resolvent_integral hM, opNorm_log_le_neg_log_one_sub hM⟩

end UniquenessAndCounterexamples

end Papers.arxiv_2001_01098
