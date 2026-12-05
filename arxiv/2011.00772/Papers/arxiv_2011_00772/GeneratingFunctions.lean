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

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Generating Functions for Extended Hypergeometric Matrix Functions

Formalization of Section 5 of Verma–Dwivedi–Sahai (arXiv:2011.00772): generating relations for the
extended Gauss hypergeometric matrix function `extGaussHyp` expressing linear generating series in
terms of `extGaussHyp` and the extended Appell matrix function `extAppellF1`.

## Main declarations

* `hasSum_extGaussHyp_generating_general`: general generating relation for `extGaussHyp` valid for
  arbitrary `A, B, C : Matrix n n ℂ`, positive stable `X`, and `‖z‖ + ‖t‖ < 1`.
* `hasSum_extGaussHyp_generating`, `tsum_extGaussHyp_generating`: Theorem 5.1 under
  the repaired convergence domain `‖z‖ + ‖t‖ < 1`.
* `hasSum_extGaussHyp_generating_F1`, `tsum_extGaussHyp_generating_F1`: Theorem 5.2
  expressing the generating series in terms of `extAppellF1`, under the repaired convergence domain
  `‖z‖ < 1`, `‖t‖ < (1 + ‖z‖)⁻¹`, and pairwise commutation of `A, B, B', X`.

## Source correspondence

Corresponds to `main.tex` (arXiv:2011.00772), Section 5:
- Theorem 5.1: `hasSum_extGaussHyp_generating`, `tsum_extGaussHyp_generating`.
- Theorem 5.2: `hasSum_extGaussHyp_generating_F1`,
  `tsum_extGaussHyp_generating_F1`.

## Formalization Notes

See `README.md#formalization-notes` for the convergence-domain repairs in Theorems 5.1 and 5.2
and the pairwise commutation hypotheses in Theorem 5.2.
-/

public section

open Complex Filter MeasureTheory Set Topology
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2011_00772

section GeneratingFunctions

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma re_one_sub_pos {w : ℂ} (hw : ‖w‖ < 1) : 0 < (1 - w).re := by
  simp only [Complex.sub_re, Complex.one_re]
  linarith [Complex.abs_re_le_norm w, le_abs_self w.re]

private lemma one_sub_ne_zero {w : ℂ} (hw : ‖w‖ < 1) : (1 : ℂ) - w ≠ 0 := by
  intro h
  have hre := re_one_sub_pos hw
  rw [h, Complex.zero_re] at hre
  exact lt_irrefl _ hre

private lemma continuousOn_matrixPow_one_sub_mul (A : Matrix n n ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    ContinuousOn (fun u : ℝ ↦ matrixPow (1 - z * (u : ℂ)) A) (Set.Icc (0 : ℝ) 1) := by
  intro u hu
  have hzu : ‖z * (u : ℂ)‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg z) hu.2) hz
  have hre : 0 < (1 - z * (u : ℂ)).re := re_one_sub_pos hzu
  have hlin : Continuous (fun s : ℝ ↦ (1 : ℂ) - z * (s : ℂ)) :=
    continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)
  have hlog : ContinuousAt (fun s : ℝ ↦ Complex.log ((1 : ℂ) - z * (s : ℂ))) u :=
    ContinuousAt.comp (g := Complex.log) (f := fun s : ℝ ↦ (1 : ℂ) - z * (s : ℂ))
      (Complex.hasDerivAt_log (Or.inl hre)).continuousAt hlin.continuousAt
  have : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ (Matrix n n ℂ)
  have hexp : ContinuousAt (fun s : ℝ ↦ NormedSpace.exp (Complex.log (1 - z * (s : ℂ)) • A)) u :=
    NormedSpace.exp_continuous.continuousAt.comp (hlog.smul continuousAt_const)
  simpa only [matrixPow_def] using hexp.continuousWithinAt

private lemma exists_bound_matrixPow_one_sub_mul (A : Matrix n n ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ Set.Ioo (0 : ℝ) 1, ‖matrixPow (1 - z * (u : ℂ)) A‖ ≤ M := by
  obtain ⟨C, hC⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (continuousOn_matrixPow_one_sub_mul A hz)
  exact ⟨max C 0, le_max_right _ _, fun u hu ↦
    le_trans (hC u (Set.Ioo_subset_Icc_self hu)) (le_max_left _ _)⟩

private lemma integrableOn_matrixPow_mul_extMatrixBetaIntegrand (A B C : Matrix n n ℂ)
    {X : Matrix n n ℂ} (hX : IsPositiveStable X) {z : ℂ} (hz : ‖z‖ < 1) :
    IntegrableOn
      (fun u : ℝ ↦ matrixPow (1 - z * (u : ℂ)) A * extMatrixBetaIntegrand B C X u)
      (Set.Ioo (0 : ℝ) 1) volume := by
  obtain ⟨M₁, _, hM₁⟩ := exists_bound_matrixPow_one_sub_mul A hz
  obtain ⟨M₂, _, hM₂⟩ := hX.exists_bound_extMatrixBetaIntegrand B C
  have hcont : ContinuousOn
      (fun u : ℝ ↦ matrixPow (1 - z * (u : ℂ)) A * extMatrixBetaIntegrand B C X u)
      (Set.Ioo (0 : ℝ) 1) :=
    ((continuousOn_matrixPow_one_sub_mul A hz).mono Set.Ioo_subset_Icc_self).mul
      (continuousOn_extMatrixBetaIntegrand B C X)
  refine IntegrableOn.of_bound (by simp) (hcont.aestronglyMeasurable measurableSet_Ioo)
    (M₁ * M₂) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  exact le_trans (norm_mul_le _ _)
    (mul_le_mul (hM₁ u hu) (hM₂ u hu) (norm_nonneg _) (le_trans (norm_nonneg _) (hM₁ u hu)))

private lemma commute_gammaRatio_add_smul_one_left {A M : Matrix n n ℂ}
    (hA : IsPositiveStable A) {c : ℂ} (hc : 0 < c.re) (hAM : Commute A M) :
    Commute (gammaRatio (A + c • 1) A) M := by
  rw [gammaRatio_def, add_sub_cancel_left, matrixGammaInv_smul_one hc]
  have hAc : IsPositiveStable (A + c • 1) := hA.add_smul_one hc.le
  have hAcM : Commute (A + c • 1) M := hAM.add_left ((Commute.one_left M).smul_left c)
  have h1 : Commute (matrixGamma (A + c • 1)) M := commute_matrixGamma_left hAc hAcM
  have h2 : Commute (matrixGammaInv A) M := commute_matrixGammaInv_left hA hAM
  have h3 : Commute ((Complex.Gamma c)⁻¹ • (1 : Matrix n n ℂ)) M :=
    (Commute.one_left M).smul_left _
  exact (h1.mul_left h2).mul_left h3

private lemma commute_matrixPow_extMatrixBetaIntegrand {A B M X : Matrix n n ℂ}
    (hMA : Commute M A) (hMB : Commute M B) (hMX : Commute M X) (z : ℂ) (u : ℝ) :
    Commute (matrixPow z M) (extMatrixBetaIntegrand A B X u) := by
  rw [extMatrixBetaIntegrand_def]
  have h1 : Commute (matrixPow z M) (matrixPow (u : ℂ) (A - 1)) :=
    commute_matrixPow_right
      ((commute_matrixPow_left hMA z).sub_right (Commute.one_right _)) _
  have h2 : Commute (matrixPow z M) (matrixPow ((1 - u : ℝ) : ℂ) (B - 1)) :=
    commute_matrixPow_right
      ((commute_matrixPow_left hMB z).sub_right (Commute.one_right _)) _
  have h3 : Commute (matrixPow z M) (NormedSpace.exp ((-(u * (1 - u) : ℂ)⁻¹) • X)) :=
    commute_exp_smul_right (commute_matrixPow_left hMX z) _
  exact (h1.mul_right h2).mul_right h3

/-- General generating relation for the extended Gauss hypergeometric matrix function: for
arbitrary matrices `A, B, C`, positive stable `X`, and `‖z‖ + ‖t‖ < 1`,
`∑_{k=0}^∞ (A)_k F^(X)(A + k I, B; C; z) t^k / k! = (1 - t)^(-A) F^(X)(A, B; C; z / (1 - t))`. -/
theorem hasSum_extGaussHyp_generating_general (A B C : Matrix n n ℂ) {X : Matrix n n ℂ}
    (hX : IsPositiveStable X) {z t : ℂ} (hzt : ‖z‖ + ‖t‖ < 1) :
    HasSum
      (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹ * t ^ k) •
        (matrixPochhammer A k * extGaussHyp (A + (k : ℂ) • 1) B C X z))
      (matrixPow (1 - t) (-A) * extGaussHyp A B C X (z / (1 - t))) := by
  have hz : ‖z‖ < 1 := by linarith [norm_nonneg t]
  have ht : ‖t‖ < 1 := by linarith [norm_nonneg z]
  have h1t_re : 0 < (1 - t).re := re_one_sub_pos ht
  have h1t_ne : (1 : ℂ) - t ≠ 0 := one_sub_ne_zero ht
  have h1t_norm : 1 - ‖t‖ ≤ ‖(1 : ℂ) - t‖ := by
    have := norm_sub_norm_le (1 : ℂ) t
    simpa only [norm_one] using this
  have hzt_div : ‖z / (1 - t)‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr h1t_ne)]
    linarith
  have h1z_pos : 0 < 1 - ‖z‖ := sub_pos.mpr hz
  let r : ℝ := ‖t‖ / (1 - ‖z‖)
  have hr0 : 0 ≤ r := div_nonneg (norm_nonneg t) h1z_pos.le
  have hr1 : r < 1 := (div_lt_one h1z_pos).mpr (by linarith)
  obtain ⟨M_pow, hM_pow0, hM_pow⟩ := exists_bound_matrixPow_one_sub_mul (-A) hz
  obtain ⟨M_beta, hM_beta0, hM_beta⟩ := hX.exists_bound_extMatrixBetaIntegrand B (C - B)
  let F : ℕ → ℝ → Matrix n n ℂ := fun k u ↦
    ((k.factorial : ℂ)⁻¹ * (t / (1 - z * (u : ℂ))) ^ k) •
      (matrixPochhammer A k *
        (matrixPow (1 - z * (u : ℂ)) (-A) * extMatrixBetaIntegrand B (C - B) X u))
  have hzu_lt : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ‖z * (u : ℂ)‖ < 1 := fun u hu ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1.le]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg z) hu.2.le) hz
  have hshift_eq : ∀ (k : ℕ) (u : ℝ), u ∈ Set.Ioo (0 : ℝ) 1 →
      ((k.factorial : ℂ)⁻¹ * t ^ k) •
          (matrixPochhammer A k *
            (matrixPow (1 - z * (u : ℂ)) (-(A + (k : ℂ) • 1)) *
              extMatrixBetaIntegrand B (C - B) X u)) = F k u := by
    intro k u hu
    have hne : (1 : ℂ) - z * (u : ℂ) ≠ 0 := one_sub_ne_zero (hzu_lt u hu)
    have hexp : -(A + (k : ℂ) • (1 : Matrix n n ℂ)) = (-A) + (-(k : ℂ)) • 1 := by
      rw [neg_add, neg_smul]
    rw [hexp, matrixPow_add_smul_one hne (-A) (-(k : ℂ)), Complex.cpow_neg, Complex.cpow_natCast,
      ← inv_pow]
    dsimp only [F]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, div_eq_mul_inv, mul_pow]
    congr 1; ring
  have hF_int : ∀ k : ℕ, Integrable (F k) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    intro k
    have hint := integrableOn_matrixPow_mul_extMatrixBetaIntegrand
      (-(A + (k : ℂ) • 1)) B (C - B) hX hz
    have hscaled := (hint.const_mul (matrixPochhammer A k)).smul ((k.factorial : ℂ)⁻¹ * t ^ k)
    refine hscaled.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact hshift_eq k u hu
  have hterm_eq : ∀ k : ℕ,
      ((k.factorial : ℂ)⁻¹ * t ^ k) •
          (matrixPochhammer A k * extGaussHyp (A + (k : ℂ) • 1) B C X z) =
        (∫ u in Set.Ioo (0 : ℝ) 1, F k u) * gammaRatio C B := by
    intro k
    have hint := integrableOn_matrixPow_mul_extMatrixBetaIntegrand
      (-(A + (k : ℂ) • 1)) B (C - B) hX hz
    rw [extGaussHyp_eq_integral _ B C hX hz, ← mul_assoc, ← smul_mul_assoc,
      intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      integral_matrix_mul_left _ hint, ← MeasureTheory.integral_smul]
    congr 1
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (fun u hu ↦ hshift_eq k u hu)
  have hF_sum : Summable (fun k : ℕ ↦ ∫ u in Set.Ioo (0 : ℝ) 1, ‖F k u‖) := by
    have hmaj : Summable (fun k : ℕ ↦
        ((k.factorial : ℝ)⁻¹ * r ^ k * ‖matrixPochhammer A k‖) * (M_pow * M_beta)) :=
      (summable_norm_matrixPochhammer_mul_pow A hr0 hr1).mul_right (M_pow * M_beta)
    refine Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) hmaj
    calc ∫ u in Set.Ioo (0 : ℝ) 1, ‖F k u‖
        ≤ ∫ _u in Set.Ioo (0 : ℝ) 1,
            ((k.factorial : ℝ)⁻¹ * r ^ k * ‖matrixPochhammer A k‖) * (M_pow * M_beta) := by
          refine MeasureTheory.setIntegral_mono_on (hF_int k).norm (integrableOn_const (by simp))
            measurableSet_Ioo fun u hu ↦ ?_
          have h1zu_norm : 1 - ‖z‖ ≤ ‖(1 : ℂ) - z * (u : ℂ)‖ := by
            have h1 := norm_sub_norm_le (1 : ℂ) (z * (u : ℂ))
            rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1.le] at h1
            have hzu_le : ‖z‖ * u ≤ ‖z‖ := mul_le_of_le_one_right (norm_nonneg z) hu.2.le
            linarith
          have hquot : ‖t / (1 - z * (u : ℂ))‖ ≤ r := by
            rw [norm_div]
            exact div_le_div_of_nonneg_left (norm_nonneg t) h1z_pos h1zu_norm
          have hmat : ‖matrixPochhammer A k *
              (matrixPow (1 - z * (u : ℂ)) (-A) * extMatrixBetaIntegrand B (C - B) X u)‖ ≤
              ‖matrixPochhammer A k‖ * (M_pow * M_beta) :=
            le_trans (norm_mul_le _ _)
              (mul_le_mul_of_nonneg_left
                (le_trans (norm_mul_le _ _)
                  (mul_le_mul (hM_pow u hu) (hM_beta u hu) (norm_nonneg _) hM_pow0))
                (norm_nonneg _))
          dsimp only [F]
          rw [norm_smul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow]
          calc (k.factorial : ℝ)⁻¹ * ‖t / (1 - z * (u : ℂ))‖ ^ k *
                ‖matrixPochhammer A k *
                  (matrixPow (1 - z * (u : ℂ)) (-A) * extMatrixBetaIntegrand B (C - B) X u)‖
              ≤ (k.factorial : ℝ)⁻¹ * r ^ k * (‖matrixPochhammer A k‖ * (M_pow * M_beta)) := by
                exact mul_le_mul
                  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hquot k)
                    (by positivity))
                  hmat (norm_nonneg _) (by positivity)
            _ = ((k.factorial : ℝ)⁻¹ * r ^ k * ‖matrixPochhammer A k‖) * (M_pow * M_beta) := by
                ring
      _ = ((k.factorial : ℝ)⁻¹ * r ^ k * ‖matrixPochhammer A k‖) * (M_pow * M_beta) := by simp
  have hsum_int := MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hF_sum
  have hrhs_int : (∫ u in Set.Ioo (0 : ℝ) 1, ∑' k : ℕ, F k u) =
      matrixPow (1 - t) (-A) *
        ∫ u in Set.Ioo (0 : ℝ) 1,
          matrixPow (1 - z / (1 - t) * (u : ℂ)) (-A) * extMatrixBetaIntegrand B (C - B) X u := by
    rw [integral_matrix_mul_left _
      (integrableOn_matrixPow_mul_extMatrixBetaIntegrand (-A) B (C - B) hX hzt_div)]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hzu : ‖z * (u : ℂ)‖ < 1 := hzu_lt u hu
    have h1zu_re : 0 < (1 - z * (u : ℂ)).re := re_one_sub_pos hzu
    have h1zu_ne : (1 : ℂ) - z * (u : ℂ) ≠ 0 := one_sub_ne_zero hzu
    have h1zu_norm : 1 - ‖z‖ ≤ ‖(1 : ℂ) - z * (u : ℂ)‖ := by
      have h1 := norm_sub_norm_le (1 : ℂ) (z * (u : ℂ))
      rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1.le] at h1
      have hzu_le : ‖z‖ * u ≤ ‖z‖ := mul_le_of_le_one_right (norm_nonneg z) hu.2.le
      linarith
    have hquot_lt : ‖t / (1 - z * (u : ℂ))‖ < 1 := by
      rw [norm_div]
      exact lt_of_le_of_lt (div_le_div_of_nonneg_left (norm_nonneg t) h1z_pos h1zu_norm) hr1
    have h1q_re : 0 < (1 - t / (1 - z * (u : ℂ))).re := re_one_sub_pos hquot_lt
    have hdivu_lt : ‖z / (1 - t) * (u : ℂ)‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1.le]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hu.2.le) hzt_div
    have h1du_re : 0 < (1 - z / (1 - t) * (u : ℂ)).re := re_one_sub_pos hdivu_lt
    have hsum_u := (hasSum_matrixPochhammer_mul_pow A hquot_lt).mul_right
      (matrixPow (1 - z * (u : ℂ)) (-A) * extMatrixBetaIntegrand B (C - B) X u)
    have htsum_u : (∑' k : ℕ, F k u) =
        matrixPow (1 - t / (1 - z * (u : ℂ))) (-A) *
          (matrixPow (1 - z * (u : ℂ)) (-A) * extMatrixBetaIntegrand B (C - B) X u) := by
      simpa only [F, smul_mul_assoc] using hsum_u.tsum_eq
    have halg : (1 - t / (1 - z * (u : ℂ))) * (1 - z * (u : ℂ)) =
        (1 - t) * (1 - z / (1 - t) * (u : ℂ)) := by
      field_simp [h1zu_ne, h1t_ne]
      ring
    rw [htsum_u, ← mul_assoc, ← matrixPow_mul_of_re_pos h1q_re h1zu_re (-A), halg,
      matrixPow_mul_of_re_pos h1t_re h1du_re (-A), mul_assoc]
  have hsum_full := hsum_int.mul_right (gammaRatio C B)
  rw [hrhs_int, mul_assoc] at hsum_full
  have htarget : matrixPow (1 - t) (-A) *
      ((∫ u in Set.Ioo (0 : ℝ) 1,
          matrixPow (1 - z / (1 - t) * (u : ℂ)) (-A) * extMatrixBetaIntegrand B (C - B) X u) *
        gammaRatio C B) =
      matrixPow (1 - t) (-A) * extGaussHyp A B C X (z / (1 - t)) := by
    rw [extGaussHyp_eq_integral A B C hX hzt_div, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [htarget] at hsum_full
  simpa only [hterm_eq] using hsum_full

/-- Linear generating relation (`HasSum` form) for the extended Gauss hypergeometric matrix
function with third parameter `B + (μ - λ) I` on the convergence domain `‖z‖ + ‖t‖ < 1`. -/
theorem hasSum_extGaussHyp_generating (A B : Matrix n n ℂ) {X : Matrix n n ℂ}
    (hX : IsPositiveStable X) (lam μ : ℂ) {z t : ℂ} (hzt : ‖z‖ + ‖t‖ < 1) :
    HasSum
      (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹ * t ^ k) •
        (matrixPochhammer A k *
          extGaussHyp (A + (k : ℂ) • 1) B (B + (μ - lam) • 1) X z))
      (matrixPow (1 - t) (-A) *
        extGaussHyp A B (B + (μ - lam) • 1) X (z / (1 - t))) :=
  hasSum_extGaussHyp_generating_general A B (B + (μ - lam) • 1) hX hzt

/-- Linear generating relation (`tsum` form) for the extended Gauss hypergeometric matrix
function with third parameter `B + (μ - λ) I` on the convergence domain `‖z‖ + ‖t‖ < 1`. -/
theorem tsum_extGaussHyp_generating (A B : Matrix n n ℂ) {X : Matrix n n ℂ}
    (hX : IsPositiveStable X) (lam μ : ℂ) {z t : ℂ} (hzt : ‖z‖ + ‖t‖ < 1) :
    (∑' k : ℕ, ((k.factorial : ℂ)⁻¹ * t ^ k) •
        (matrixPochhammer A k *
          extGaussHyp (A + (k : ℂ) • 1) B (B + (μ - lam) • 1) X z)) =
      matrixPow (1 - t) (-A) *
        extGaussHyp A B (B + (μ - lam) • 1) X (z / (1 - t)) :=
  (hasSum_extGaussHyp_generating A B hX lam μ hzt).tsum_eq

/-- Generating relation (`HasSum` form) expressing a Pochhammer-weighted series of extended Gauss
hypergeometric matrix functions in terms of the extended Appell matrix function `extAppellF1`,
under positive stability of `A` and `X`, pairwise commutation of `A, B, B', X`, `Re(λ) < Re(μ)`,
`‖z‖ < 1`, and `‖t‖ < (1 + ‖z‖)⁻¹`. -/
theorem hasSum_extGaussHyp_generating_F1 {A B B' X : Matrix n n ℂ}
    (hA : IsPositiveStable A) (hX : IsPositiveStable X)
    (hAB : Commute A B) (hAB' : Commute A B') (hAX : Commute A X)
    (hBB' : Commute B B') (hBX : Commute B X) (hB'X : Commute B' X)
    {lam μ z t : ℂ} (hμlam : lam.re < μ.re)
    (hz : ‖z‖ < 1) (ht : ‖t‖ < (1 + ‖z‖)⁻¹) :
    HasSum
      (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹ * t ^ k) •
        (matrixPochhammer B' k *
          extGaussHyp (B - (k : ℂ) • 1) A (A + (μ - lam) • 1) X z))
      (matrixPow (1 - t) (-B') *
        extAppellF1 A B B' (A + (μ - lam) • 1) X z (-(z * t) / (1 - t))) := by
  let C : Matrix n n ℂ := A + (μ - lam) • 1
  let w : ℂ := -(z * t) / (1 - t)
  have h1z_pos : 0 < 1 + ‖z‖ := by positivity
  let r : ℝ := ‖t‖ * (1 + ‖z‖)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    calc r = ‖t‖ * (1 + ‖z‖) := rfl
      _ < (1 + ‖z‖)⁻¹ * (1 + ‖z‖) := mul_lt_mul_of_pos_right ht h1z_pos
      _ = 1 := inv_mul_cancel₀ h1z_pos.ne'
  have ht1 : ‖t‖ < 1 := by
    have hle : ‖t‖ ≤ ‖t‖ * (1 + ‖z‖) := by
      have : 1 ≤ 1 + ‖z‖ := by linarith [norm_nonneg z]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left this (norm_nonneg t)
    exact lt_of_le_of_lt hle hr1
  have h1t_re : 0 < (1 - t).re := re_one_sub_pos ht1
  have h1t_ne : (1 : ℂ) - t ≠ 0 := one_sub_ne_zero ht1
  have h1t_norm : 1 - ‖t‖ ≤ ‖(1 : ℂ) - t‖ := by
    have := norm_sub_norm_le (1 : ℂ) t
    simpa only [norm_one] using this
  have hw : ‖w‖ < 1 := by
    dsimp only [w]
    rw [norm_div, norm_neg, norm_mul, div_lt_one (norm_pos_iff.mpr h1t_ne)]
    have hmul : ‖t‖ + ‖z‖ * ‖t‖ < 1 := by linarith [hr1]
    linarith
  have hμlam_re : 0 < (μ - lam).re := by
    simpa only [Complex.sub_re] using sub_pos.mpr hμlam
  obtain ⟨M_pow, hM_pow0, hM_pow⟩ := exists_bound_matrixPow_one_sub_mul (-B) hz
  obtain ⟨M_pow', hM_pow'0, hM_pow'⟩ := exists_bound_matrixPow_one_sub_mul (-B') hw
  obtain ⟨M_beta, hM_beta0, hM_beta⟩ := hX.exists_bound_extMatrixBetaIntegrand A (C - A)
  let F : ℕ → ℝ → Matrix n n ℂ := fun k u ↦
    ((k.factorial : ℂ)⁻¹ * (t * (1 - z * (u : ℂ))) ^ k) •
      (matrixPochhammer B' k *
        (matrixPow (1 - z * (u : ℂ)) (-B) * extMatrixBetaIntegrand A (C - A) X u))
  have hzu_lt : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ‖z * (u : ℂ)‖ < 1 := fun u hu ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1.le]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg z) hu.2.le) hz
  have hshift_eq : ∀ (k : ℕ) (u : ℝ), u ∈ Set.Ioo (0 : ℝ) 1 →
      ((k.factorial : ℂ)⁻¹ * t ^ k) •
          (matrixPochhammer B' k *
            (matrixPow (1 - z * (u : ℂ)) (-(B - (k : ℂ) • 1)) *
              extMatrixBetaIntegrand A (C - A) X u)) = F k u := by
    intro k u hu
    have hne : (1 : ℂ) - z * (u : ℂ) ≠ 0 := one_sub_ne_zero (hzu_lt u hu)
    have hexp : -(B - (k : ℂ) • (1 : Matrix n n ℂ)) = (-B) + (k : ℂ) • 1 := by abel
    rw [hexp, matrixPow_nat_add hne (-B) k]
    dsimp only [F]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_pow]
    congr 1; ring
  have hF_int : ∀ k : ℕ, Integrable (F k) (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    intro k
    have hint := integrableOn_matrixPow_mul_extMatrixBetaIntegrand
      (-(B - (k : ℂ) • 1)) A (C - A) hX hz
    have hscaled := (hint.const_mul (matrixPochhammer B' k)).smul ((k.factorial : ℂ)⁻¹ * t ^ k)
    refine hscaled.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact hshift_eq k u hu
  have hterm_eq : ∀ k : ℕ,
      ((k.factorial : ℂ)⁻¹ * t ^ k) •
          (matrixPochhammer B' k * extGaussHyp (B - (k : ℂ) • 1) A C X z) =
        (∫ u in Set.Ioo (0 : ℝ) 1, F k u) * gammaRatio C A := by
    intro k
    have hint := integrableOn_matrixPow_mul_extMatrixBetaIntegrand
      (-(B - (k : ℂ) • 1)) A (C - A) hX hz
    rw [extGaussHyp_eq_integral _ A C hX hz, ← mul_assoc, ← smul_mul_assoc,
      intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      integral_matrix_mul_left _ hint, ← MeasureTheory.integral_smul]
    congr 1
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo (fun u hu ↦ hshift_eq k u hu)
  have h1zu_le : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ‖t * (1 - z * (u : ℂ))‖ ≤ r := fun u hu ↦ by
    rw [norm_mul]
    have hle1 : ‖(1 : ℂ) - z * (u : ℂ)‖ ≤ 1 + ‖z‖ := by
      calc ‖(1 : ℂ) - z * (u : ℂ)‖
          ≤ ‖(1 : ℂ)‖ + ‖z * (u : ℂ)‖ := norm_sub_le _ _
        _ = 1 + ‖z‖ * u := by
            rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1.le]
        _ ≤ 1 + ‖z‖ := by linarith [mul_le_of_le_one_right (norm_nonneg z) hu.2.le]
    exact mul_le_mul_of_nonneg_left hle1 (norm_nonneg t)
  have hF_sum : Summable (fun k : ℕ ↦ ∫ u in Set.Ioo (0 : ℝ) 1, ‖F k u‖) := by
    have hmaj : Summable (fun k : ℕ ↦
        ((k.factorial : ℝ)⁻¹ * r ^ k * ‖matrixPochhammer B' k‖) * (M_pow * M_beta)) :=
      (summable_norm_matrixPochhammer_mul_pow B' hr0 hr1).mul_right (M_pow * M_beta)
    refine Summable.of_nonneg_of_le (fun k ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) hmaj
    calc ∫ u in Set.Ioo (0 : ℝ) 1, ‖F k u‖
        ≤ ∫ _u in Set.Ioo (0 : ℝ) 1,
            ((k.factorial : ℝ)⁻¹ * r ^ k * ‖matrixPochhammer B' k‖) * (M_pow * M_beta) := by
          refine MeasureTheory.setIntegral_mono_on (hF_int k).norm (integrableOn_const (by simp))
            measurableSet_Ioo fun u hu ↦ ?_
          have hmat : ‖matrixPochhammer B' k *
              (matrixPow (1 - z * (u : ℂ)) (-B) * extMatrixBetaIntegrand A (C - A) X u)‖ ≤
              ‖matrixPochhammer B' k‖ * (M_pow * M_beta) :=
            le_trans (norm_mul_le _ _)
              (mul_le_mul_of_nonneg_left
                (le_trans (norm_mul_le _ _)
                  (mul_le_mul (hM_pow u hu) (hM_beta u hu) (norm_nonneg _) hM_pow0))
                (norm_nonneg _))
          dsimp only [F]
          rw [norm_smul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow]
          calc (k.factorial : ℝ)⁻¹ * ‖t * (1 - z * (u : ℂ))‖ ^ k *
                ‖matrixPochhammer B' k *
                  (matrixPow (1 - z * (u : ℂ)) (-B) * extMatrixBetaIntegrand A (C - A) X u)‖
              ≤ (k.factorial : ℝ)⁻¹ * r ^ k * (‖matrixPochhammer B' k‖ * (M_pow * M_beta)) := by
                exact mul_le_mul
                  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h1zu_le u hu) k)
                    (by positivity))
                  hmat (norm_nonneg _) (by positivity)
            _ = ((k.factorial : ℝ)⁻¹ * r ^ k * ‖matrixPochhammer B' k‖) * (M_pow * M_beta) := by
                ring
      _ = ((k.factorial : ℝ)⁻¹ * r ^ k * ‖matrixPochhammer B' k‖) * (M_pow * M_beta) := by simp
  let G : ℝ → Matrix n n ℂ := fun u ↦
    extMatrixBetaIntegrand A (C - A) X u *
      matrixPow (1 - z * (u : ℂ)) (-B) * matrixPow (1 - w * (u : ℂ)) (-B')
  have hG_int : IntegrableOn G (Set.Ioo (0 : ℝ) 1) volume := by
    have hcont : ContinuousOn G (Set.Ioo (0 : ℝ) 1) :=
      ((continuousOn_extMatrixBetaIntegrand A (C - A) X).mul
        ((continuousOn_matrixPow_one_sub_mul (-B) hz).mono Set.Ioo_subset_Icc_self)).mul
        ((continuousOn_matrixPow_one_sub_mul (-B') hw).mono Set.Ioo_subset_Icc_self)
    refine IntegrableOn.of_bound (by simp) (hcont.aestronglyMeasurable measurableSet_Ioo)
      (M_beta * M_pow * M_pow') ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    dsimp only [G]
    exact le_trans (norm_mul_le _ _)
      (mul_le_mul
        (le_trans (norm_mul_le _ _)
          (mul_le_mul (hM_beta u hu) (hM_pow u hu) (norm_nonneg _) hM_beta0))
        (hM_pow' u hu) (norm_nonneg _) (mul_nonneg hM_beta0 hM_pow0))
  have hsum_int := MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hF_sum
  have hrhs_int : (∫ u in Set.Ioo (0 : ℝ) 1, ∑' k : ℕ, F k u) =
      matrixPow (1 - t) (-B') * ∫ u in Set.Ioo (0 : ℝ) 1, G u := by
    rw [integral_matrix_mul_left _ hG_int]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have htu_lt : ‖t * (1 - z * (u : ℂ))‖ < 1 := lt_of_le_of_lt (h1zu_le u hu) hr1
    have hwu_lt : ‖w * (u : ℂ)‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1.le]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg w) hu.2.le) hw
    have h1wu_re : 0 < (1 - w * (u : ℂ)).re := re_one_sub_pos hwu_lt
    have hsum_u := (hasSum_matrixPochhammer_mul_pow B' htu_lt).mul_right
      (matrixPow (1 - z * (u : ℂ)) (-B) * extMatrixBetaIntegrand A (C - A) X u)
    have htsum_u : (∑' k : ℕ, F k u) =
        matrixPow (1 - t * (1 - z * (u : ℂ))) (-B') *
          (matrixPow (1 - z * (u : ℂ)) (-B) * extMatrixBetaIntegrand A (C - A) X u) := by
      simpa only [F, smul_mul_assoc] using hsum_u.tsum_eq
    have halg : (1 : ℂ) - t * (1 - z * (u : ℂ)) = (1 - t) * (1 - w * (u : ℂ)) := by
      dsimp only [w]
      field_simp [h1t_ne]
      ring
    have hCA : C - A = (μ - lam) • (1 : Matrix n n ℂ) := add_sub_cancel_left A _
    have hcomm_beta_B : Commute (matrixPow (1 - z * (u : ℂ)) (-B))
        (extMatrixBetaIntegrand A (C - A) X u) := by
      refine commute_matrixPow_extMatrixBetaIntegrand hAB.symm.neg_left ?_ hBX.neg_left _ u
      rw [hCA]
      exact (Commute.one_right (-B)).smul_right _
    have hcomm_beta_B' : Commute (matrixPow (1 - w * (u : ℂ)) (-B'))
        (extMatrixBetaIntegrand A (C - A) X u) := by
      refine commute_matrixPow_extMatrixBetaIntegrand hAB'.symm.neg_left ?_ hB'X.neg_left _ u
      rw [hCA]
      exact (Commute.one_right (-B')).smul_right _
    have hcomm_B'_B : Commute (matrixPow (1 - w * (u : ℂ)) (-B'))
        (matrixPow (1 - z * (u : ℂ)) (-B)) :=
      commute_matrixPow_right (commute_matrixPow_left hBB'.symm.neg_left.neg_right _) _
    rw [htsum_u, halg, matrixPow_mul_of_re_pos h1t_re h1wu_re (-B'), mul_assoc]
    congr 1
    dsimp only [G]
    calc matrixPow (1 - w * (u : ℂ)) (-B') *
          (matrixPow (1 - z * (u : ℂ)) (-B) * extMatrixBetaIntegrand A (C - A) X u)
        = matrixPow (1 - w * (u : ℂ)) (-B') *
          (extMatrixBetaIntegrand A (C - A) X u * matrixPow (1 - z * (u : ℂ)) (-B)) := by
            rw [hcomm_beta_B.eq]
      _ = (matrixPow (1 - w * (u : ℂ)) (-B') * extMatrixBetaIntegrand A (C - A) X u) *
          matrixPow (1 - z * (u : ℂ)) (-B) := by rw [← mul_assoc]
      _ = extMatrixBetaIntegrand A (C - A) X u *
          (matrixPow (1 - w * (u : ℂ)) (-B') * matrixPow (1 - z * (u : ℂ)) (-B)) := by
            rw [hcomm_beta_B'.eq, mul_assoc]
      _ = extMatrixBetaIntegrand A (C - A) X u *
          matrixPow (1 - z * (u : ℂ)) (-B) * matrixPow (1 - w * (u : ℂ)) (-B') := by
            rw [hcomm_B'_B.eq, ← mul_assoc]
  have hcomm_gamma_int : (∫ u in Set.Ioo (0 : ℝ) 1, G u) * gammaRatio C A =
      gammaRatio C A * ∫ u in Set.Ioo (0 : ℝ) 1, G u := by
    rw [integral_matrix_mul_right _ hG_int, integral_matrix_mul_left _ hG_int]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    have hCA : C - A = (μ - lam) • (1 : Matrix n n ℂ) := add_sub_cancel_left A _
    have hA_beta : Commute A (extMatrixBetaIntegrand A (C - A) X u) := by
      rw [extMatrixBetaIntegrand_def, hCA]
      have h1 : Commute A (matrixPow (u : ℂ) (A - 1)) :=
        commute_matrixPow_right ((Commute.refl A).sub_right (Commute.one_right A)) _
      have h2 : Commute A (matrixPow ((1 - u : ℝ) : ℂ) ((μ - lam) • 1 - 1)) :=
        commute_matrixPow_right
          (((Commute.one_right A).smul_right _).sub_right (Commute.one_right A)) _
      have h3 : Commute A (NormedSpace.exp ((-(u * (1 - u) : ℂ)⁻¹) • X)) :=
        commute_exp_smul_right hAX _
      exact (h1.mul_right h2).mul_right h3
    have hA_G : Commute A (G u) := by
      dsimp only [G]
      exact (hA_beta.mul_right (commute_matrixPow_right hAB.neg_right _)).mul_right
        (commute_matrixPow_right hAB'.neg_right _)
    exact (commute_gammaRatio_add_smul_one_left hA hμlam_re hA_G).symm.eq
  have hsum_full := hsum_int.mul_right (gammaRatio C A)
  rw [hrhs_int, mul_assoc, hcomm_gamma_int] at hsum_full
  have htarget : matrixPow (1 - t) (-B') *
      (gammaRatio C A * ∫ u in Set.Ioo (0 : ℝ) 1, G u) =
      matrixPow (1 - t) (-B') * extAppellF1 A B B' C X z w := by
    rw [extAppellF1_eq_integral A B B' C hX hz hw, intervalIntegral.integral_of_le zero_le_one,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [htarget] at hsum_full
  change HasSum
    (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹ * t ^ k) •
      (matrixPochhammer B' k * extGaussHyp (B - (k : ℂ) • 1) A C X z))
    (matrixPow (1 - t) (-B') * extAppellF1 A B B' C X z w)
  simpa only [hterm_eq] using hsum_full

/-- Generating relation (`tsum` form) expressing a Pochhammer-weighted series of extended Gauss
hypergeometric matrix functions in terms of the extended Appell matrix function `extAppellF1`,
under positive stability of `A` and `X`, pairwise commutation of `A, B, B', X`, `Re(λ) < Re(μ)`,
`‖z‖ < 1`, and `‖t‖ < (1 + ‖z‖)⁻¹`. -/
theorem tsum_extGaussHyp_generating_F1 {A B B' X : Matrix n n ℂ}
    (hA : IsPositiveStable A) (hX : IsPositiveStable X)
    (hAB : Commute A B) (hAB' : Commute A B') (hAX : Commute A X)
    (hBB' : Commute B B') (hBX : Commute B X) (hB'X : Commute B' X)
    {lam μ z t : ℂ} (hμlam : lam.re < μ.re)
    (hz : ‖z‖ < 1) (ht : ‖t‖ < (1 + ‖z‖)⁻¹) :
    (∑' k : ℕ, ((k.factorial : ℂ)⁻¹ * t ^ k) •
        (matrixPochhammer B' k *
          extGaussHyp (B - (k : ℂ) • 1) A (A + (μ - lam) • 1) X z)) =
      matrixPow (1 - t) (-B') *
        extAppellF1 A B B' (A + (μ - lam) • 1) X z (-(z * t) / (1 - t)) :=
  (hasSum_extGaussHyp_generating_F1 hA hX hAB hAB' hAX hBB' hBX hB'X hμlam hz ht).tsum_eq

end GeneratingFunctions

end Papers.arxiv_2011_00772
