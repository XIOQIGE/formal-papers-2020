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
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Extended Riemann–Liouville Fractional Calculus of Hypergeometric Matrix Functions

Formalization of Section 4 of Verma–Dwivedi–Sahai (arXiv:2011.00772): action of the extended
Riemann–Liouville fractional derivative operator `extRLDeriv` on matrix powers, products of matrix
powers with binomial factors, and the extended Gauss hypergeometric matrix function.

## Main declarations

* `extRLDerivNeg_eq_integral_unit`: unit-interval substitution `t = u z` for `extRLDerivNeg`.
* `extRLDeriv_matrixPow`: Theorem 4.1.
* `extRLDeriv_pow_mul_oneSubPow`: Theorem 4.2 (, eq. , repaired with
  `Commute A B` and `Commute A X`).
* `extRLDeriv_pow_mul_twoBinomial`: Theorem 4.3 (, eq. , repaired with
  `IsPositiveStable X`, `Commute B X`, and `Commute B' X`).
* `extRLDeriv_pow_mul_threeBinomial`: Theorem 4.4 (, repaired with
  `IsPositiveStable X`, `Commute B X`, `Commute B' X`, and `Commute B'' X`).
* `extRLDeriv_extGaussHyp`: Theorem 4.5 (, repaired with fifth argument
  `B' + (μ - lam) • 1`, Gamma prefactor `* matrixGamma B' * matrixGammaInv (B' + (μ - lam) • 1)`,
  domain `‖x‖ + ‖z‖ < 1`, and commutation hypotheses).

## Source correspondence

Corresponds to `main.tex` (arXiv:2011.00772), Section 4:
- Theorem 4.1: `extRLDeriv_matrixPow`.
- Theorem 4.2: `extRLDeriv_pow_mul_oneSubPow`.
- Theorem 4.3: `extRLDeriv_pow_mul_twoBinomial`.
- Theorem 4.4: `extRLDeriv_pow_mul_threeBinomial`.
- Theorem 4.5: `extRLDeriv_extGaussHyp`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

open Complex Filter MeasureTheory Set Topology
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2011_00772

section FractionalCalculus

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma intervalIntegral_eq_of_eqOn_Ioo {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : ℝ → E}
    (h : ∀ u ∈ Set.Ioo (0 : ℝ) 1, f u = g u) :
    (∫ u in (0 : ℝ)..1, f u) = ∫ u in (0 : ℝ)..1, g u := by
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo h

private lemma matrixPow_mul_pos_real_comm {u : ℝ} (hu : 0 < u) {z : ℂ} (hz : z ≠ 0)
    (A : Matrix n n ℂ) :
    matrixPow ((u : ℂ) * z) A = matrixPow z A * matrixPow (u : ℂ) A := by
  rw [matrixPow_mul_pos_real hu hz A]
  exact (commute_matrixPow_left (commute_matrixPow_right (Commute.refl A) z) (u : ℂ)).eq

private lemma matrixPow_add_sub_one {z : ℂ} (hz : z ≠ 0) (A : Matrix n n ℂ) (c : ℂ) :
    (z ^ c) • matrixPow z (A - 1) = matrixPow z (A + (c - 1) • 1) := by
  rw [← matrixPow_add_smul_one hz (A - 1) c]
  congr 1
  rw [sub_smul, one_smul]
  abel

private lemma extMatrixBetaIntegrand_smul_one_right (A X : Matrix n n ℂ) (c : ℂ) {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    extMatrixBetaIntegrand A (c • 1) X u =
      ((1 - (u : ℂ)) ^ (c - 1)) •
        (matrixPow (u : ℂ) (A - 1) * NormedSpace.exp ((-(u * (1 - u) : ℂ)⁻¹) • X)) := by
  have h1u : ((1 - u : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hu.2).ne'
  have hsub : c • (1 : Matrix n n ℂ) - 1 = (c - 1) • 1 := by rw [sub_smul, one_smul]
  rw [extMatrixBetaIntegrand_def, hsub, matrixPow_smul_one_of_ne_zero h1u,
    Complex.ofReal_sub, Complex.ofReal_one, mul_smul_comm, mul_one, smul_mul_assoc]

private lemma commute_exp_neg_matrixPow {B X : Matrix n n ℂ} (hBX : Commute B X)
    (u : ℝ) (w : ℂ) :
    Commute (NormedSpace.exp ((-(u * (1 - u) : ℂ)⁻¹) • X)) (matrixPow w (-B)) :=
  commute_matrixPow_right (commute_exp_smul_left hBX.symm _).neg_right _

private lemma continuousOn_matrixPow_oneSub_mul (B : Matrix n n ℂ) {w : ℂ} (hw : ‖w‖ < 1) :
    ContinuousOn (fun u : ℝ ↦ matrixPow (1 - w * (u : ℂ)) (-B)) (Set.Icc (0 : ℝ) 1) := by
  intro u hu
  have hlt : ‖w * (u : ℂ)‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg w) hu.2) hw
  have hre : 0 < (1 - w * (u : ℂ)).re := by
    simp only [Complex.sub_re, Complex.one_re]
    linarith [Complex.abs_re_le_norm (w * (u : ℂ)), le_abs_self (w * (u : ℂ)).re]
  have hlin : Continuous (fun s : ℝ ↦ 1 - w * (s : ℂ)) :=
    continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)
  have hlog : ContinuousAt (fun s : ℝ ↦ Complex.log (1 - w * (s : ℂ))) u :=
    ContinuousAt.comp (g := Complex.log) (f := fun s : ℝ ↦ 1 - w * (s : ℂ))
      (Complex.hasDerivAt_log (Or.inl hre)).continuousAt hlin.continuousAt
  have : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ (Matrix n n ℂ)
  have hexp : ContinuousAt
      (fun s : ℝ ↦ NormedSpace.exp (Complex.log (1 - w * (s : ℂ)) • (-B))) u :=
    NormedSpace.exp_continuous.continuousAt.comp (hlog.smul continuousAt_const)
  simpa only [matrixPow_def] using hexp.continuousWithinAt

private lemma exists_bound_matrixPow_oneSub_mul (B : Matrix n n ℂ) {w : ℂ} (hw : ‖w‖ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖matrixPow (1 - w * (u : ℂ)) (-B)‖ ≤ K := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (continuousOn_matrixPow_oneSub_mul B hw)
  exact ⟨max 0 K, le_max_left 0 K, fun u hu ↦ le_trans (hK u hu) (le_max_right 0 K)⟩

private lemma integrableOn_Ioo_mul_oneSubPow {f : ℝ → Matrix n n ℂ}
    (hf : IntegrableOn f (Set.Ioo (0 : ℝ) 1) volume) (B : Matrix n n ℂ)
    {w : ℂ} (hw : ‖w‖ < 1) :
    IntegrableOn (fun u : ℝ ↦ f u * matrixPow (1 - w * (u : ℂ)) (-B))
      (Set.Ioo (0 : ℝ) 1) volume := by
  obtain ⟨K, _, hK⟩ := exists_bound_matrixPow_oneSub_mul B hw
  have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ f u * matrixPow (1 - w * (u : ℂ)) (-B))
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    hf.aestronglyMeasurable.mul
      (((continuousOn_matrixPow_oneSub_mul B hw).mono Set.Ioo_subset_Icc_self).aestronglyMeasurable
        measurableSet_Ioo)
  refine (hf.norm.const_mul K).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  calc ‖f u * matrixPow (1 - w * (u : ℂ)) (-B)‖
      ≤ ‖f u‖ * ‖matrixPow (1 - w * (u : ℂ)) (-B)‖ := norm_mul_le _ _
    _ ≤ ‖f u‖ * K := mul_le_mul_of_nonneg_left (hK u (Set.Ioo_subset_Icc_self hu)) (norm_nonneg _)
    _ = K * ‖f u‖ := mul_comm _ _

private lemma integrableOn_Ioo_oneSubPow_mul {f : ℝ → Matrix n n ℂ}
    (hf : IntegrableOn f (Set.Ioo (0 : ℝ) 1) volume) (B : Matrix n n ℂ)
    {w : ℂ} (hw : ‖w‖ < 1) :
    IntegrableOn (fun u : ℝ ↦ matrixPow (1 - w * (u : ℂ)) (-B) * f u)
      (Set.Ioo (0 : ℝ) 1) volume := by
  obtain ⟨K, _, hK⟩ := exists_bound_matrixPow_oneSub_mul B hw
  have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ matrixPow (1 - w * (u : ℂ)) (-B) * f u)
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    (((continuousOn_matrixPow_oneSub_mul B hw).mono Set.Ioo_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioo).mul hf.aestronglyMeasurable
  refine (hf.norm.const_mul K).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  exact le_trans (norm_mul_le _ _)
    (mul_le_mul_of_nonneg_right (hK u (Set.Ioo_subset_Icc_self hu)) (norm_nonneg _))

private lemma integrableOn_Ioo_extMatrixBetaIntegrand (A B : Matrix n n ℂ)
    {X : Matrix n n ℂ} (hX : IsPositiveStable X) :
    IntegrableOn (extMatrixBetaIntegrand A B X) (Set.Ioo (0 : ℝ) 1) volume :=
  (hX.intervalIntegrable_extMatrixBetaIntegrand A B).1.mono_set Set.Ioo_subset_Ioc_self

private lemma gamma_cancel_left {A : Matrix n n ℂ} (hA : IsPositiveStable A)
    {c : ℂ} (hc : 0 < c.re) (z : ℂ) :
    matrixGamma A * matrixGammaInv (A + c • 1) *
        matrixPow z (A + (c - 1) • 1) * gammaRatio (A + c • 1) A =
      (Complex.Gamma c)⁻¹ • matrixPow z (A + (c - 1) • 1) := by
  have hAc : IsPositiveStable (A + c • 1) := hA.add_smul_one hc.le
  have hsub : A + c • (1 : Matrix n n ℂ) - A = c • 1 := by abel
  have hcomm_A : Commute (A + (c - 1) • (1 : Matrix n n ℂ)) A :=
    (Commute.refl A).add_left ((Commute.one_left A).smul_left (c - 1))
  have hcomm_Ac : Commute (A + (c - 1) • (1 : Matrix n n ℂ)) (A + c • (1 : Matrix n n ℂ)) :=
    hcomm_A.add_right ((Commute.one_right _).smul_right c)
  have hpow_prod : Commute (matrixPow z (A + (c - 1) • 1))
      (matrixGamma (A + c • 1) * matrixGammaInv A) :=
    (commute_matrixPow_left (commute_matrixGamma_right hAc hcomm_Ac) z).mul_right
      (commute_matrixPow_left (commute_matrixGammaInv_right hA hcomm_A) z)
  rw [gammaRatio_def, hsub, matrixGammaInv_smul_one hc, mul_smul_comm, mul_one, mul_smul_comm]
  congr 1
  calc matrixGamma A * matrixGammaInv (A + c • 1) * matrixPow z (A + (c - 1) • 1) *
          (matrixGamma (A + c • 1) * matrixGammaInv A)
      = matrixGamma A * matrixGammaInv (A + c • 1) *
          (matrixPow z (A + (c - 1) • 1) * (matrixGamma (A + c • 1) * matrixGammaInv A)) := by
        simp only [mul_assoc]
    _ = (matrixGamma A * (matrixGammaInv (A + c • 1) * matrixGamma (A + c • 1)) *
          matrixGammaInv A) * matrixPow z (A + (c - 1) • 1) := by
        rw [hpow_prod.eq]; simp only [mul_assoc]
    _ = matrixPow z (A + (c - 1) • 1) := by
        rw [hAc.matrixGammaInv_mul, mul_one, hA.matrixGamma_mul_inv, one_mul]

/-- Substitution `t = u z` rewriting the integral branch `extRLDerivNeg μ X f z` as a
unit-interval integral with prefactor `(Γ(-μ))⁻¹ * z ^ (-μ)` for any `z ≠ 0`. -/
theorem extRLDerivNeg_eq_integral_unit (μ : ℂ) (X : Matrix n n ℂ)
    (f : ℂ → Matrix n n ℂ) {z : ℂ} (hz : z ≠ 0) :
    extRLDerivNeg μ X f z =
      ((Complex.Gamma (-μ))⁻¹ * z ^ (-μ)) •
        ∫ u in (0 : ℝ)..1,
          ((1 - (u : ℂ)) ^ (-μ - 1)) •
            (f ((u : ℂ) * z) * NormedSpace.exp ((-(u * (1 - u) : ℂ)⁻¹) • X)) := by
  rw [extRLDerivNeg_def, mul_smul, ← intervalIntegral.integral_smul (z ^ (-μ))]
  congr 1
  refine intervalIntegral_eq_of_eqOn_Ioo fun u hu ↦ ?_
  have hzsub : z - (u : ℂ) * z = ((1 - u : ℝ) : ℂ) * z := by
    rw [Complex.ofReal_sub, Complex.ofReal_one]; ring
  have hcpow : z * (z - (u : ℂ) * z) ^ (-μ - 1) = z ^ (-μ) * (1 - (u : ℂ)) ^ (-μ - 1) := by
    rw [hzsub, cpow_ofReal_mul_of_pos (sub_pos.mpr hu.2) hz (-μ - 1),
      Complex.ofReal_sub, Complex.ofReal_one]
    have hzpow : z * z ^ (-μ - 1) = z ^ (-μ) := by
      calc z * z ^ (-μ - 1) = z ^ (1 : ℂ) * z ^ (-μ - 1) := by rw [Complex.cpow_one]
        _ = z ^ (1 + (-μ - 1)) := (Complex.cpow_add 1 (-μ - 1) hz).symm
        _ = z ^ (-μ) := by congr 1; ring
    calc z * ((1 - (u : ℂ)) ^ (-μ - 1) * z ^ (-μ - 1))
        = (z * z ^ (-μ - 1)) * (1 - (u : ℂ)) ^ (-μ - 1) := by ring
      _ = z ^ (-μ) * (1 - (u : ℂ)) ^ (-μ - 1) := by rw [hzpow]
  have hfrac : z ^ 2 / (((u : ℂ) * z) * (z - (u : ℂ) * z)) = ((u : ℂ) * (1 - (u : ℂ)))⁻¹ := by
    have hden : ((u : ℂ) * z) * (z - (u : ℂ) * z) = z ^ 2 * ((u : ℂ) * (1 - (u : ℂ))) := by ring
    rw [hden, div_mul_eq_div_div, div_self (pow_ne_zero 2 hz), one_div]
  rw [hcpow, hfrac, mul_smul]

/-- Extended Riemann–Liouville fractional derivative of a matrix power `t ↦ t^A` for `Re(μ) < 0`
and positive stable `X`. -/
theorem extRLDeriv_matrixPow (A : Matrix n n ℂ) {X : Matrix n n ℂ}
    (hX : IsPositiveStable X) {μ : ℂ} (hμ : μ.re < 0) {z : ℂ} (hz : z ≠ 0) :
    extRLDeriv μ X (fun t ↦ matrixPow t A) z =
      (Complex.Gamma (-μ))⁻¹ •
        (matrixPow z (A - μ • 1) * extMatrixBeta (A + 1) ((-μ) • 1) X) := by
  rw [extRLDeriv_of_re_neg hμ, extRLDerivNeg_eq_integral_unit μ X _ hz]
  have hint := hX.intervalIntegrable_extMatrixBetaIntegrand (A + 1) ((-μ) • 1)
  have hI : (∫ u in (0 : ℝ)..1,
        ((1 - (u : ℂ)) ^ (-μ - 1)) •
          (matrixPow ((u : ℂ) * z) A * NormedSpace.exp ((-(u * (1 - u) : ℂ)⁻¹) • X))) =
      matrixPow z A * extMatrixBeta (A + 1) ((-μ) • 1) X := by
    rw [extMatrixBeta_def, intervalIntegral_matrix_mul_left (matrixPow z A) hint]
    refine intervalIntegral_eq_of_eqOn_Ioo fun u hu ↦ ?_
    rw [extMatrixBetaIntegrand_smul_one_right (A + 1) X (-μ) hu, add_sub_cancel_right,
      matrixPow_mul_pos_real_comm hu.1 hz A, mul_smul_comm, mul_assoc]
  rw [hI, mul_smul, ← smul_mul_assoc]
  congr 1
  rw [← matrixPow_add_smul_one hz A (-μ), neg_smul, ← sub_eq_add_neg]

/-- Extended Riemann–Liouville fractional derivative of `t^(A - I) (1 - t)^(-B)` expressed via the
extended Gauss hypergeometric matrix function `extGaussHyp`. -/
theorem extRLDeriv_pow_mul_oneSubPow {A B X : Matrix n n ℂ}
    (hA : IsPositiveStable A) (hX : IsPositiveStable X)
    (hAB : Commute A B) (hAX : Commute A X)
    {lam μ : ℂ} (hlamμ : lam.re < μ.re)
    {z : ℂ} (hz0 : z ≠ 0) (hz1 : ‖z‖ < 1) :
    extRLDeriv (lam - μ) X (fun t ↦ matrixPow t (A - 1) * matrixPow (1 - t) (-B)) z =
      matrixGamma A * matrixGammaInv (A + (μ - lam) • 1) *
        matrixPow z (A + (μ - lam - 1) • 1) *
        extGaussHyp B A (A + (μ - lam) • 1) X z := by
  have hneg : (lam - μ).re < 0 := by simp only [Complex.sub_re]; linarith
  have hc : 0 < (μ - lam).re := by simp only [Complex.sub_re]; linarith
  have hneg_eq : -(lam - μ) = μ - lam := by ring
  have hAc : IsPositiveStable (A + (μ - lam) • 1) := hA.add_smul_one hc.le
  have hsubA : A + (μ - lam) • (1 : Matrix n n ℂ) - A = (μ - lam) • 1 := by abel
  rw [extRLDeriv_of_re_neg hneg, extRLDerivNeg_eq_integral_unit (lam - μ) X _ hz0, hneg_eq,
    extGaussHyp_eq_integral B A (A + (μ - lam) • 1) hX hz1, hsubA]
  set I : Matrix n n ℂ :=
    ∫ u in (0 : ℝ)..1,
      matrixPow (1 - z * (u : ℂ)) (-B) * extMatrixBetaIntegrand A ((μ - lam) • 1) X u
  have hI_int : IntervalIntegrable
      (fun u : ℝ ↦ matrixPow (1 - z * (u : ℂ)) (-B) *
        extMatrixBetaIntegrand A ((μ - lam) • 1) X u) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
      (integrableOn_Ioo_oneSubPow_mul
        (integrableOn_Ioo_extMatrixBetaIntegrand A ((μ - lam) • 1) hX) B hz1)
  have hLHS_I : (∫ u in (0 : ℝ)..1,
        ((1 - (u : ℂ)) ^ (μ - lam - 1)) •
          (matrixPow ((u : ℂ) * z) (A - 1) * matrixPow (1 - (u : ℂ) * z) (-B) *
            NormedSpace.exp ((-(u * (1 - u) : ℂ)⁻¹) • X))) =
      matrixPow z (A - 1) * I := by
    rw [intervalIntegral_matrix_mul_left (matrixPow z (A - 1)) hI_int]
    refine intervalIntegral_eq_of_eqOn_Ioo fun u hu ↦ ?_
    have hcomm_uB : Commute (matrixPow (u : ℂ) (A - 1)) (matrixPow (1 - z * (u : ℂ)) (-B)) :=
      commute_matrixPow_right
        (commute_matrixPow_left (hAB.sub_left (Commute.one_left B)) (u : ℂ)).neg_right _
    rw [extMatrixBetaIntegrand_smul_one_right A X (μ - lam) hu,
      matrixPow_mul_pos_real_comm hu.1 hz0 (A - 1), mul_comm (u : ℂ) z,
      mul_smul_comm, mul_smul_comm]
    congr 1
    simp only [mul_assoc]
    rw [← mul_assoc (matrixPow (u : ℂ) (A - 1)), hcomm_uB.eq, mul_assoc]
  have hcomm_I : Commute I (gammaRatio (A + (μ - lam) • 1) A) := by
    have hcomm_M : ∀ M : Matrix n n ℂ, Commute A M →
        Commute M (gammaRatio (A + (μ - lam) • 1) A) := fun M hAM ↦ by
      have hAcM : Commute (A + (μ - lam) • 1) M :=
        hAM.add_left ((Commute.one_left M).smul_left (μ - lam))
      rw [gammaRatio_def, hsubA, matrixGammaInv_smul_one hc, mul_smul_comm, mul_one]
      exact ((commute_matrixGamma_right hAc hAcM.symm).mul_right
        (commute_matrixGammaInv_right hA hAM.symm)).smul_right _
    dsimp only [Commute, SemiconjBy, I]
    rw [intervalIntegral_matrix_mul_right _ hI_int, intervalIntegral_matrix_mul_left _ hI_int]
    refine intervalIntegral_eq_of_eqOn_Ioo fun u hu ↦ ?_
    have hpt : Commute (matrixPow (1 - z * (u : ℂ)) (-B) *
          extMatrixBetaIntegrand A ((μ - lam) • 1) X u)
        (gammaRatio (A + (μ - lam) • 1) A) := by
      rw [extMatrixBetaIntegrand_smul_one_right A X (μ - lam) hu, mul_smul_comm]
      exact (((hcomm_M _ (commute_matrixPow_right hAB.neg_right _)).mul_left
        ((hcomm_M _ (commute_matrixPow_right
            ((Commute.refl A).sub_right (Commute.one_right A)) _)).mul_left
          (hcomm_M _ (commute_exp_smul_right hAX _)))).smul_left _)
    exact hpt.eq
  rw [hLHS_I, mul_smul, ← smul_mul_assoc, matrixPow_add_sub_one hz0 A (μ - lam), hcomm_I.eq]
  symm
  rw [← mul_assoc, gamma_cancel_left hA hc z, smul_mul_assoc]

/-- Extended Riemann–Liouville fractional derivative of
`t^(A - I) (1 - a t)^(-B) (1 - b t)^(-B')` expressed via the extended Appell function `F₁`. -/
theorem extRLDeriv_pow_mul_twoBinomial {A B B' X : Matrix n n ℂ}
    (hA : IsPositiveStable A) (hX : IsPositiveStable X)
    (hBX : Commute B X) (hB'X : Commute B' X)
    {lam μ a b z : ℂ} (hlamμ : lam.re < μ.re)
    (hz0 : z ≠ 0) (haz : ‖a * z‖ < 1) (hbz : ‖b * z‖ < 1) :
    extRLDeriv (lam - μ) X
        (fun t ↦ matrixPow t (A - 1) * matrixPow (1 - a * t) (-B) *
          matrixPow (1 - b * t) (-B')) z =
      matrixGamma A * matrixGammaInv (A + (μ - lam) • 1) *
        matrixPow z (A + (μ - lam - 1) • 1) *
        extAppellF1 A B B' (A + (μ - lam) • 1) X (a * z) (b * z) := by
  have hneg : (lam - μ).re < 0 := by simp only [Complex.sub_re]; linarith
  have hc : 0 < (μ - lam).re := by simp only [Complex.sub_re]; linarith
  have hneg_eq : -(lam - μ) = μ - lam := by ring
  have hsubA : A + (μ - lam) • (1 : Matrix n n ℂ) - A = (μ - lam) • 1 := by abel
  rw [extRLDeriv_of_re_neg hneg, extRLDerivNeg_eq_integral_unit (lam - μ) X _ hz0, hneg_eq,
    extAppellF1_eq_integral A B B' (A + (μ - lam) • 1) hX haz hbz, hsubA]
  set g : ℝ → Matrix n n ℂ := fun u ↦
    extMatrixBetaIntegrand A ((μ - lam) • 1) X u *
      matrixPow (1 - a * z * (u : ℂ)) (-B) * matrixPow (1 - b * z * (u : ℂ)) (-B')
  have hg_int : IntervalIntegrable g volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
      (integrableOn_Ioo_mul_oneSubPow
        (integrableOn_Ioo_mul_oneSubPow
          (integrableOn_Ioo_extMatrixBetaIntegrand A ((μ - lam) • 1) hX) B haz) B' hbz)
  have hLHS_I : (∫ u in (0 : ℝ)..1,
        ((1 - (u : ℂ)) ^ (μ - lam - 1)) •
          (matrixPow ((u : ℂ) * z) (A - 1) * matrixPow (1 - a * ((u : ℂ) * z)) (-B) *
            matrixPow (1 - b * ((u : ℂ) * z)) (-B') *
            NormedSpace.exp ((-(u * (1 - u) : ℂ)⁻¹) • X))) =
      matrixPow z (A - 1) * ∫ u in (0 : ℝ)..1, g u := by
    rw [intervalIntegral_matrix_mul_left (matrixPow z (A - 1)) hg_int]
    refine intervalIntegral_eq_of_eqOn_Ioo fun u hu ↦ ?_
    have haz_eq : a * ((u : ℂ) * z) = a * z * (u : ℂ) := by ring
    have hbz_eq : b * ((u : ℂ) * z) = b * z * (u : ℂ) := by ring
    dsimp only [g]
    rw [extMatrixBetaIntegrand_smul_one_right A X (μ - lam) hu,
      matrixPow_mul_pos_real_comm hu.1 hz0 (A - 1), haz_eq, hbz_eq]
    simp only [smul_mul_assoc, mul_smul_comm]
    congr 1
    have hc1 := (commute_exp_neg_matrixPow hBX u (1 - a * z * (u : ℂ))).eq
    have hc2 := (commute_exp_neg_matrixPow hB'X u (1 - b * z * (u : ℂ))).eq
    symm
    simp only [mul_assoc] at hc1 hc2 ⊢
    rw [← mul_assoc (NormedSpace.exp _), hc1, mul_assoc, hc2]
  rw [hLHS_I, mul_smul, ← smul_mul_assoc, matrixPow_add_sub_one hz0 A (μ - lam)]
  symm
  rw [← mul_assoc, gamma_cancel_left hA hc z, smul_mul_assoc]

/-- Extended Riemann–Liouville fractional derivative of
`t^(A - I) (1 - a t)^(-B) (1 - b t)^(-B') (1 - c t)^(-B'')` expressed via the extended Lauricella
function `F_D^(3)`. -/
theorem extRLDeriv_pow_mul_threeBinomial {A B B' B'' X : Matrix n n ℂ}
    (hA : IsPositiveStable A) (hX : IsPositiveStable X)
    (hBX : Commute B X) (hB'X : Commute B' X) (hB''X : Commute B'' X)
    {lam μ a b c z : ℂ} (hlamμ : lam.re < μ.re)
    (hz0 : z ≠ 0) (haz : ‖a * z‖ < 1) (hbz : ‖b * z‖ < 1) (hcz : ‖c * z‖ < 1) :
    extRLDeriv (lam - μ) X
        (fun t ↦ matrixPow t (A - 1) * matrixPow (1 - a * t) (-B) *
          matrixPow (1 - b * t) (-B') * matrixPow (1 - c * t) (-B'')) z =
      matrixGamma A * matrixGammaInv (A + (μ - lam) • 1) *
        matrixPow z (A + (μ - lam - 1) • 1) *
        extLauricellaFD3 A B B' B'' (A + (μ - lam) • 1) X (a * z) (b * z) (c * z) := by
  have hneg : (lam - μ).re < 0 := by simp only [Complex.sub_re]; linarith
  have hc : 0 < (μ - lam).re := by simp only [Complex.sub_re]; linarith
  have hneg_eq : -(lam - μ) = μ - lam := by ring
  have hsubA : A + (μ - lam) • (1 : Matrix n n ℂ) - A = (μ - lam) • 1 := by abel
  rw [extRLDeriv_of_re_neg hneg, extRLDerivNeg_eq_integral_unit (lam - μ) X _ hz0, hneg_eq,
    extLauricellaFD3_eq_integral A B B' B'' (A + (μ - lam) • 1) hX haz hbz hcz, hsubA]
  set g : ℝ → Matrix n n ℂ := fun u ↦
    extMatrixBetaIntegrand A ((μ - lam) • 1) X u *
      matrixPow (1 - a * z * (u : ℂ)) (-B) *
      matrixPow (1 - b * z * (u : ℂ)) (-B') *
      matrixPow (1 - c * z * (u : ℂ)) (-B'')
  have hg_int : IntervalIntegrable g volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
      (integrableOn_Ioo_mul_oneSubPow
        (integrableOn_Ioo_mul_oneSubPow
          (integrableOn_Ioo_mul_oneSubPow
            (integrableOn_Ioo_extMatrixBetaIntegrand A ((μ - lam) • 1) hX) B haz) B' hbz) B'' hcz)
  have hLHS_I : (∫ u in (0 : ℝ)..1,
        ((1 - (u : ℂ)) ^ (μ - lam - 1)) •
          (matrixPow ((u : ℂ) * z) (A - 1) * matrixPow (1 - a * ((u : ℂ) * z)) (-B) *
            matrixPow (1 - b * ((u : ℂ) * z)) (-B') *
            matrixPow (1 - c * ((u : ℂ) * z)) (-B'') *
            NormedSpace.exp ((-(u * (1 - u) : ℂ)⁻¹) • X))) =
      matrixPow z (A - 1) * ∫ u in (0 : ℝ)..1, g u := by
    rw [intervalIntegral_matrix_mul_left (matrixPow z (A - 1)) hg_int]
    refine intervalIntegral_eq_of_eqOn_Ioo fun u hu ↦ ?_
    have haz_eq : a * ((u : ℂ) * z) = a * z * (u : ℂ) := by ring
    have hbz_eq : b * ((u : ℂ) * z) = b * z * (u : ℂ) := by ring
    have hcz_eq : c * ((u : ℂ) * z) = c * z * (u : ℂ) := by ring
    dsimp only [g]
    rw [extMatrixBetaIntegrand_smul_one_right A X (μ - lam) hu,
      matrixPow_mul_pos_real_comm hu.1 hz0 (A - 1), haz_eq, hbz_eq, hcz_eq]
    simp only [smul_mul_assoc, mul_smul_comm]
    congr 1
    have hc1 := (commute_exp_neg_matrixPow hBX u (1 - a * z * (u : ℂ))).eq
    have hc2 := (commute_exp_neg_matrixPow hB'X u (1 - b * z * (u : ℂ))).eq
    have hc3 := (commute_exp_neg_matrixPow hB''X u (1 - c * z * (u : ℂ))).eq
    symm
    simp only [mul_assoc] at hc1 hc2 hc3 ⊢
    rw [← mul_assoc (NormedSpace.exp _), hc1, mul_assoc,
      ← mul_assoc (NormedSpace.exp _), hc2, mul_assoc, hc3]
  rw [hLHS_I, mul_smul, ← smul_mul_assoc, matrixPow_add_sub_one hz0 A (μ - lam)]
  symm
  rw [← mul_assoc, gamma_cancel_left hA hc z, smul_mul_assoc]

/-- Extended Riemann–Liouville fractional derivative of
`t^(B' - I) (1 - t)^(-A) F^(X)(A, B; C; x / (1 - t))` expressed via the extended Appell
function `F₂`. -/
theorem extRLDeriv_extGaussHyp {A B B' C X : Matrix n n ℂ}
    (hB : IsPositiveStable B) (hB' : IsPositiveStable B')
    (hC : IsPositiveStable C) (hCB : IsPositiveStable (C - B))
    (hX : IsPositiveStable X)
    (hAB' : Commute A B') (hBB' : Commute B B') (hB'C : Commute B' C)
    (hBX : Commute B X) (hB'X : Commute B' X) (hCX : Commute C X)
    {lam μ x z : ℂ} (hlamμ : lam.re < μ.re) (hz0 : z ≠ 0) (hxz : ‖x‖ + ‖z‖ < 1) :
    extRLDeriv (lam - μ) X
        (fun t ↦ matrixPow t (B' - 1) * matrixPow (1 - t) (-A) *
          extGaussHyp A B C X (x / (1 - t))) z =
      matrixPow z (B' + (μ - lam - 1) • 1) *
        extAppellF2 A B B' C (B' + (μ - lam) • 1) X x z *
        matrixGamma B' * matrixGammaInv (B' + (μ - lam) • 1) := by
  have hneg : (lam - μ).re < 0 := by simp only [Complex.sub_re]; linarith
  have hc : 0 < (μ - lam).re := by simp only [Complex.sub_re]; linarith
  have hneg_eq : -(lam - μ) = μ - lam := by ring
  set C' : Matrix n n ℂ := B' + (μ - lam) • 1
  have hC' : IsPositiveStable C' := hB'.add_smul_one hc.le
  have hC'sub : C' - B' = (μ - lam) • 1 := by dsimp only [C']; abel
  have hC'X : Commute C' X := hB'X.add_left ((Commute.one_left X).smul_left (μ - lam))
  rw [extRLDeriv_of_re_neg hneg, extRLDerivNeg_eq_integral_unit (lam - μ) X _ hz0, hneg_eq,
    extAppellF2_eq_integral A B B' C C' hX hB'X hC'X hxz]
  let μI : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hprod_eq : μI.prod μI =
      (volume.prod volume).restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo 0 1) :=
    Measure.prod_restrict _ _
  let G : ℝ × ℝ → Matrix n n ℂ := fun uv ↦
    matrixPow (1 - x * (uv.1 : ℂ) - z * (uv.2 : ℂ)) (-A) *
      matrixPow (uv.1 : ℂ) (B - 1) * matrixPow ((1 - uv.1 : ℝ) : ℂ) (C - B - 1) *
      matrixPow (uv.2 : ℂ) (B' - 1) * matrixPow ((1 - uv.2 : ℝ) : ℂ) (C' - B' - 1) *
      NormedSpace.exp ((-(uv.1 * (1 - uv.1) : ℂ)⁻¹ - (uv.2 * (1 - uv.2) : ℂ)⁻¹) • X)
  have hG_beta : ∀ uv : ℝ × ℝ,
      G uv = matrixPow (1 - x * (uv.1 : ℂ) - z * (uv.2 : ℂ)) (-A) *
        (extMatrixBetaIntegrand B (C - B) X uv.1 *
          extMatrixBetaIntegrand B' (C' - B') X uv.2) := by
    intro uv
    dsimp only [G]
    rw [extMatrixBetaIntegrand_def, extMatrixBetaIntegrand_def]
    have hcomm_B' : Commute (NormedSpace.exp ((-(uv.1 * (1 - uv.1) : ℂ)⁻¹) • X))
        (matrixPow (uv.2 : ℂ) (B' - 1)) :=
      commute_matrixPow_right
        ((commute_exp_smul_left hB'X.symm _).sub_right (Commute.one_right _)) _
    have hcomm_C'B' : Commute (NormedSpace.exp ((-(uv.1 * (1 - uv.1) : ℂ)⁻¹) • X))
        (matrixPow ((1 - uv.2 : ℝ) : ℂ) (C' - B' - 1)) :=
      commute_matrixPow_right
        (((commute_exp_smul_left hC'X.symm _).sub_right
          (commute_exp_smul_left hB'X.symm _)).sub_right (Commute.one_right _)) _
    have hexp_mul : NormedSpace.exp ((-(uv.1 * (1 - uv.1) : ℂ)⁻¹) • X) *
        NormedSpace.exp ((-(uv.2 * (1 - uv.2) : ℂ)⁻¹) • X) =
        NormedSpace.exp ((-(uv.1 * (1 - uv.1) : ℂ)⁻¹ - (uv.2 * (1 - uv.2) : ℂ)⁻¹) • X) := by
      have : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ (Matrix n n ℂ)
      rw [← NormedSpace.exp_add_of_commute (((Commute.refl X).smul_left _).smul_right _),
        ← add_smul, ← sub_eq_add_neg]
    symm
    simp only [mul_assoc]
    rw [← mul_assoc (NormedSpace.exp _), hcomm_B'.eq, mul_assoc,
      ← mul_assoc (NormedSpace.exp _), hcomm_C'B'.eq, mul_assoc, hexp_mul]
  have hG_int : Integrable G (μI.prod μI) := by
    have hcont_pow : ContinuousOn
        (fun uv : ℝ × ℝ ↦ matrixPow (1 - x * (uv.1 : ℂ) - z * (uv.2 : ℂ)) (-A))
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc 0 1) := by
      intro uv huv
      have hlt : ‖x * (uv.1 : ℂ) + z * (uv.2 : ℂ)‖ < 1 := by
        calc ‖x * (uv.1 : ℂ) + z * (uv.2 : ℂ)‖
            ≤ ‖x * (uv.1 : ℂ)‖ + ‖z * (uv.2 : ℂ)‖ := norm_add_le _ _
          _ = ‖x‖ * uv.1 + ‖z‖ * uv.2 := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg huv.1.1, Real.norm_of_nonneg huv.2.1]
          _ ≤ ‖x‖ + ‖z‖ := add_le_add
            (mul_le_of_le_one_right (norm_nonneg x) huv.1.2)
            (mul_le_of_le_one_right (norm_nonneg z) huv.2.2)
          _ < 1 := hxz
      have hre : 0 < (1 - x * (uv.1 : ℂ) - z * (uv.2 : ℂ)).re := by
        have hsub : 1 - x * (uv.1 : ℂ) - z * (uv.2 : ℂ) =
            1 - (x * (uv.1 : ℂ) + z * (uv.2 : ℂ)) := by ring
        rw [hsub, Complex.sub_re, Complex.one_re]
        linarith [Complex.abs_re_le_norm (x * (uv.1 : ℂ) + z * (uv.2 : ℂ)),
          le_abs_self (x * (uv.1 : ℂ) + z * (uv.2 : ℂ)).re]
      have hlin : Continuous (fun p : ℝ × ℝ ↦ 1 - x * (p.1 : ℂ) - z * (p.2 : ℂ)) :=
        (continuous_const.sub (continuous_const.mul (Complex.continuous_ofReal.comp
          continuous_fst))).sub (continuous_const.mul (Complex.continuous_ofReal.comp
            continuous_snd))
      have hlog : ContinuousAt
          (fun p : ℝ × ℝ ↦ Complex.log (1 - x * (p.1 : ℂ) - z * (p.2 : ℂ))) uv :=
        ContinuousAt.comp (g := Complex.log)
          (f := fun p : ℝ × ℝ ↦ 1 - x * (p.1 : ℂ) - z * (p.2 : ℂ))
          (Complex.hasDerivAt_log (Or.inl hre)).continuousAt hlin.continuousAt
      have : NormedAlgebra ℚ (Matrix n n ℂ) := NormedAlgebra.restrictScalars ℚ ℂ (Matrix n n ℂ)
      have hexp : ContinuousAt
          (fun p : ℝ × ℝ ↦ NormedSpace.exp
            (Complex.log (1 - x * (p.1 : ℂ) - z * (p.2 : ℂ)) • (-A))) uv :=
        NormedSpace.exp_continuous.continuousAt.comp (hlog.smul continuousAt_const)
      simpa only [matrixPow_def] using hexp.continuousWithinAt
    obtain ⟨M_A, hM_A⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcont_pow
    obtain ⟨M₁, hM₁0, hM₁⟩ := hX.exists_bound_extMatrixBetaIntegrand B (C - B)
    obtain ⟨M₂, _, hM₂⟩ := hX.exists_bound_extMatrixBetaIntegrand B' (C' - B')
    rw [hprod_eq]
    have hcont_G : ContinuousOn G (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo 0 1) := by
      have hfun : G = fun uv : ℝ × ℝ ↦
          matrixPow (1 - x * (uv.1 : ℂ) - z * (uv.2 : ℂ)) (-A) *
            (extMatrixBetaIntegrand B (C - B) X uv.1 *
              extMatrixBetaIntegrand B' (C' - B') X uv.2) := funext hG_beta
      rw [hfun]
      exact (hcont_pow.mono (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)).mul
        (((continuousOn_extMatrixBetaIntegrand B (C - B) X).comp continuous_fst.continuousOn
            Set.mapsTo_fst_prod).mul
          ((continuousOn_extMatrixBetaIntegrand B' (C' - B') X).comp continuous_snd.continuousOn
            Set.mapsTo_snd_prod))
    refine IntegrableOn.of_bound (by simp [Measure.prod_prod])
      (hcont_G.aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_Ioo))
      (max 0 M_A * (M₁ * M₂)) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with uv huv
    rw [hG_beta uv]
    have hpow_le : ‖matrixPow (1 - x * (uv.1 : ℂ) - z * (uv.2 : ℂ)) (-A)‖ ≤ max 0 M_A :=
      le_trans (hM_A uv ⟨Set.Ioo_subset_Icc_self huv.1, Set.Ioo_subset_Icc_self huv.2⟩)
        (le_max_right 0 M_A)
    exact le_trans (norm_mul_le _ _)
      (mul_le_mul hpow_le
        (le_trans (norm_mul_le _ _)
          (mul_le_mul (hM₁ uv.1 huv.1) (hM₂ uv.2 huv.2) (norm_nonneg _) hM₁0))
        (norm_nonneg _) (le_max_left 0 M_A))
  have hcomm_gX : Commute (gammaRatio C B) X := by
    rw [gammaRatio_def]
    exact ((commute_matrixGamma_left hC hCX).mul_left
      (commute_matrixGammaInv_left hB hBX)).mul_left
      (commute_matrixGammaInv_left hCB (hCX.sub_left hBX))
  have hLHS_eq : (∫ v in (0 : ℝ)..1,
        ((1 - (v : ℂ)) ^ (μ - lam - 1)) •
          (matrixPow ((v : ℂ) * z) (B' - 1) * matrixPow (1 - (v : ℂ) * z) (-A) *
            extGaussHyp A B C X (x / (1 - (v : ℂ) * z)) *
            NormedSpace.exp ((-(v * (1 - v) : ℂ)⁻¹) • X))) =
      matrixPow z (B' - 1) *
        (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, G (u, v)) * gammaRatio C B := by
    rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hinner : ∀ v ∈ Set.Ioo (0 : ℝ) 1,
        ((1 - (v : ℂ)) ^ (μ - lam - 1)) •
          (matrixPow ((v : ℂ) * z) (B' - 1) * matrixPow (1 - (v : ℂ) * z) (-A) *
            extGaussHyp A B C X (x / (1 - (v : ℂ) * z)) *
            NormedSpace.exp ((-(v * (1 - v) : ℂ)⁻¹) • X)) =
        matrixPow z (B' - 1) * (∫ u, G (u, v) ∂μI) * gammaRatio C B := by
      intro v hv
      have hvz_lt : ‖(v : ℂ) * z‖ < 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hv.1.le]
        linarith [mul_le_of_le_one_left (norm_nonneg z) hv.2.le, norm_nonneg x]
      have h1vz_norm : 1 - ‖z‖ ≤ ‖1 - (v : ℂ) * z‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) ((v : ℂ) * z)
        rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hv.1.le] at htri
        linarith [mul_le_of_le_one_left (norm_nonneg z) hv.2.le]
      have h1vz_pos : 0 < ‖1 - (v : ℂ) * z‖ := by linarith [norm_nonneg x]
      have h1vz_ne : (1 - (v : ℂ) * z) ≠ 0 := norm_ne_zero_iff.mp h1vz_pos.ne'
      have harg_lt : ‖x / (1 - (v : ℂ) * z)‖ < 1 := by rw [norm_div, div_lt_one h1vz_pos]; linarith
      rw [extGaussHyp_eq_integral A B C hX harg_lt,
        intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      have hint_u : Integrable
          (fun u : ℝ ↦ matrixPow (1 - x / (1 - (v : ℂ) * z) * (u : ℂ)) (-A) *
            extMatrixBetaIntegrand B (C - B) X u) μI :=
        integrableOn_Ioo_oneSubPow_mul
          (integrableOn_Ioo_extMatrixBetaIntegrand B (C - B) hX) A harg_lt
      have hcomm_ge := (commute_exp_smul_right hcomm_gX (-(v * (1 - v) : ℂ)⁻¹)).eq
      rw [matrixPow_mul_pos_real_comm hv.1 hz0 (B' - 1)]
      set Iu := ∫ u, matrixPow (1 - x / (1 - (v : ℂ) * z) * (u : ℂ)) (-A) *
        extMatrixBetaIntegrand B (C - B) X u ∂μI
      have hreassoc : ((1 - (v : ℂ)) ^ (μ - lam - 1)) •
          (matrixPow z (B' - 1) * matrixPow (v : ℂ) (B' - 1) *
            matrixPow (1 - (v : ℂ) * z) (-A) * (Iu * gammaRatio C B) *
            NormedSpace.exp ((-(v * (1 - v) : ℂ)⁻¹) • X)) =
          matrixPow z (B' - 1) * (((1 - (v : ℂ)) ^ (μ - lam - 1)) •
            ((matrixPow (v : ℂ) (B' - 1) * matrixPow (1 - (v : ℂ) * z) (-A)) * Iu *
              NormedSpace.exp ((-(v * (1 - v) : ℂ)⁻¹) • X))) * gammaRatio C B := by
        simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]; congr 1; rw [hcomm_ge]
      rw [hreassoc]; congr 2; dsimp only [Iu]
      rw [integral_matrix_mul_left _ hint_u,
        integral_matrix_mul_right _ (hint_u.const_mul _), ← MeasureTheory.integral_smul]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hw₁ : 0 < (1 - (v : ℂ) * z).re := by
        simp only [Complex.sub_re, Complex.one_re]
        linarith [Complex.abs_re_le_norm ((v : ℂ) * z), le_abs_self ((v : ℂ) * z).re]
      have hw₂ : 0 < (1 - x / (1 - (v : ℂ) * z) * (u : ℂ)).re := by
        have hlt2 : ‖x / (1 - (v : ℂ) * z) * (u : ℂ)‖ < 1 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1.le]
          exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hu.2.le) harg_lt
        simp only [Complex.sub_re, Complex.one_re]
        linarith [Complex.abs_re_le_norm (x / (1 - (v : ℂ) * z) * (u : ℂ)),
          le_abs_self (x / (1 - (v : ℂ) * z) * (u : ℂ)).re]
      have hpowA : matrixPow (1 - (v : ℂ) * z) (-A) *
          matrixPow (1 - x / (1 - (v : ℂ) * z) * (u : ℂ)) (-A) =
          matrixPow (1 - x * (u : ℂ) - z * (v : ℂ)) (-A) := by
        rw [← matrixPow_mul_of_re_pos hw₁ hw₂ (-A)]
        congr 1; field_simp [h1vz_ne]; ring
      have hcomm_B'A : Commute (matrixPow (v : ℂ) (B' - 1))
          (matrixPow (1 - x * (u : ℂ) - z * (v : ℂ)) (-A)) :=
        commute_matrixPow_right
          (commute_matrixPow_left (hAB'.symm.sub_left (Commute.one_left A)) _).neg_right _
      have hcomm_B'beta : Commute (matrixPow (v : ℂ) (B' - 1))
          (extMatrixBetaIntegrand B (C - B) X u) := by
        rw [extMatrixBetaIntegrand_def]
        refine ((commute_matrixPow_right
            ((commute_matrixPow_left (hBB'.symm.sub_left (Commute.one_left B)) _).sub_right
              (Commute.one_right _)) _).mul_right
          (commute_matrixPow_right
            (((commute_matrixPow_left (hB'C.sub_left (Commute.one_left C)) _).sub_right
              (commute_matrixPow_left (hBB'.symm.sub_left (Commute.one_left B)) _)).sub_right
              (Commute.one_right _)) _)).mul_right
          (commute_exp_smul_right
            (commute_matrixPow_left (hB'X.sub_left (Commute.one_left X)) _) _)
      rw [hG_beta (u, v), hC'sub, extMatrixBetaIntegrand_smul_one_right B' X (μ - lam) hv]
      simp only [mul_smul_comm]; congr 1; simp only [mul_assoc]
      rw [← mul_assoc (matrixPow (1 - (v : ℂ) * z) (-A)), hpowA,
        ← mul_assoc (matrixPow (v : ℂ) (B' - 1)), hcomm_B'A.eq, mul_assoc,
        ← mul_assoc (matrixPow (v : ℂ) (B' - 1)), hcomm_B'beta.eq, mul_assoc]
    have hswap : (∫ v, ∫ u, G (u, v) ∂μI ∂μI) =
        ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, G (u, v) := by
      rw [← MeasureTheory.integral_integral_swap hG_int,
        intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u _
      rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have houter_int : Integrable (fun v : ℝ ↦ ∫ u, G (u, v) ∂μI) μI := hG_int.integral_prod_right
    calc (∫ v, ((1 - (v : ℂ)) ^ (μ - lam - 1)) •
              (matrixPow ((v : ℂ) * z) (B' - 1) * matrixPow (1 - (v : ℂ) * z) (-A) *
                extGaussHyp A B C X (x / (1 - (v : ℂ) * z)) *
                NormedSpace.exp ((-(v * (1 - v) : ℂ)⁻¹) • X)) ∂μI)
        = ∫ v, matrixPow z (B' - 1) * (∫ u, G (u, v) ∂μI) * gammaRatio C B ∂μI := by
          refine MeasureTheory.integral_congr_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
          exact hinner v hv
      _ = matrixPow z (B' - 1) * (∫ v, ∫ u, G (u, v) ∂μI ∂μI) * gammaRatio C B := by
          rw [← integral_matrix_mul_right _ (houter_int.const_mul _),
            ← integral_matrix_mul_left _ houter_int]
      _ = _ := by rw [hswap]
  have hgamma_rhs :
      matrixGamma C * matrixGamma C' * matrixGammaInv B * matrixGammaInv B' *
          matrixGammaInv (C - B) * matrixGammaInv (C' - B') *
          matrixGamma B' * matrixGammaInv C' =
        (Complex.Gamma (μ - lam))⁻¹ • gammaRatio C B := by
    have hC'B : Commute B C' := hBB'.add_right ((Commute.one_right B).smul_right _)
    have hC'CB : Commute (C - B) C' :=
      (hB'C.symm.sub_left hBB').add_right ((Commute.one_right _).smul_right _)
    have hc_CB_B' := (commute_matrixGamma_right hB'
      (commute_matrixGammaInv_left hCB (hB'C.symm.sub_left hBB'))).eq
    have hc_CB_C'i := (commute_matrixGammaInv_right hC'
      (commute_matrixGammaInv_left hCB hC'CB)).eq
    have hc_B_C'i := (commute_matrixGammaInv_right hC'
      (commute_matrixGammaInv_left hB hC'B)).eq
    rw [hC'sub, matrixGammaInv_smul_one hc, gammaRatio_def]
    simp only [mul_smul_comm, smul_mul_assoc, mul_one]; congr 1; simp only [mul_assoc]
    rw [← mul_assoc (matrixGammaInv (C - B)) (matrixGamma B'), hc_CB_B',
      mul_assoc (matrixGamma B'), ← mul_assoc (matrixGammaInv B') (matrixGamma B'),
      hB'.matrixGammaInv_mul, one_mul, hc_CB_C'i,
      ← mul_assoc (matrixGammaInv B) (matrixGammaInv C'), hc_B_C'i,
      mul_assoc (matrixGammaInv C'), ← mul_assoc (matrixGamma C') (matrixGammaInv C'),
      hC'.matrixGamma_mul_inv, one_mul]
  rw [hLHS_eq]
  calc ((Complex.Gamma (μ - lam))⁻¹ * z ^ (μ - lam)) •
          (matrixPow z (B' - 1) * (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, G (u, v)) *
            gammaRatio C B)
      = ((z ^ (μ - lam)) • matrixPow z (B' - 1)) *
          (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, G (u, v)) *
          ((Complex.Gamma (μ - lam))⁻¹ • gammaRatio C B) := by
        simp only [mul_smul, smul_mul_assoc, mul_smul_comm]
    _ = matrixPow z (B' + (μ - lam - 1) • 1) *
          (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, G (u, v)) *
          (matrixGamma C * matrixGamma C' * matrixGammaInv B * matrixGammaInv B' *
            matrixGammaInv (C - B) * matrixGammaInv (C' - B') *
            matrixGamma B' * matrixGammaInv C') := by
        rw [matrixPow_add_sub_one hz0 B' (μ - lam), ← hgamma_rhs]
    _ = _ := by simp only [G, mul_assoc]

end FractionalCalculus

end Papers.arxiv_2011_00772
