module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Yang, Yong Zeng, Shi Jin, Chao-Kai Wen,
   Pingping Xu, "Communication and Localization with Extremely Large Lens Antenna Array",
   arXiv:2012.11161 (v1), https://arxiv.org/abs/2012.11161. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FisherInformation.GaussianModel
public import Papers.arxiv_2012_11161.MultiUser
public import Papers.arxiv_2012_11161.ResponseAnalysis
public import Papers.arxiv_2012_11161.ResponseDerivatives
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Three-Stage Near-Field ExLens Location Parameter Estimation

This module formalizes Section IV-B ("Location Parameter Estimation Method", `\label{Loc}`,
`\eqref{ml1}`–`\eqref{newton4}`, lines 704–858) and Erratum 4 (`\eqref{newton2}` and
`\eqref{newton3}`, lines 829–841) of `arXiv:2012.11161v1`, under standard Lean axioms.

## Main declarations

* Maximum likelihood objective: `mlResidualNormSq`, `mlSelectedResidualNormSq`,
  `antennaMaskedVec`, `norm_antennaMaskedVec_sub_sq_eq_mlSelectedResidualNormSq`,
  `properComplexGaussianPDFReal_le_iff_mlResidualNormSq_ge`,
  `properComplexGaussianPDF_le_iff_mlResidualNormSq_ge`,
  `properComplexGaussianPDF_lt_iff_mlResidualNormSq_gt`,
  `properComplexGaussianPDF_selected_le_iff_mlSelectedResidualNormSq_ge`.
* Window-edge coarse initialization: `windowEdgeFeatureVec`, `windowEdgeDesignMatrix`,
  `windowParamVec`, `windowNoisyFeatureVec`, `det_windowEdgeDesignMatrix`,
  `windowEdgeFeatureVec_exact_eq_mulVec`, `windowLSQEstimator`,
  `windowLSQEstimator_eq_inv_mulVec`, `windowLSQEstimator_apply_zero`,
  `windowLSQEstimator_apply_one`, `norm_mulVec_windowLSQEstimator_le`, `windowCoarseAngle`,
  `windowCoarseDistance`, `windowCoarseAngle_exact`, `windowCoarseDistance_exact`,
  `windowSearchIntervalD`, `windowSearchIntervalPhi`, `windowTotalSearchSetD`,
  `windowTotalSearchSetPhi`, `uniformIntervalGrid`, `windowUnionGrid`.
* DOMP detection: `dompResidual`, `dompScore`, `norm_sub_smul_sq_eq_sub_dompScore`,
  `dompOptimalGain`, `dompConcentratedScore`, `dompScore_eq_concentrated_sub`,
  `dompScore_le_dompOptimalGain`, `dompScore_eq_dompOptimalGain_iff`,
  `dompScore_dompOptimalGain_eq`, `exists_dompGridMax`, `exists_dompGridMinResidual`.
* NOMP Newton refinement & Erratum 4: `paperNewtonGradFormula`, `paperNewtonHessFormula`,
  `trueNewtonGradFormula`, `trueNewtonHessFormula`, `hasDerivAt_dompScore`,
  `hasDerivAt_dompScore_second`, `trueNewtonGradVec`, `paperNewtonGradVec`, `trueNewtonHessMat`,
  `paperNewtonHessMat`, `hasDerivAt_dompScore_arrayResponseVec_d`,
  `hasDerivAt_dompScore_arrayResponseVec_phi`, `hasDerivAt_deriv_dompScore_arrayResponseVec_dd`,
  `hasDerivAt_deriv_dompScore_arrayResponseVec_dphi`,
  `hasDerivAt_deriv_dompScore_arrayResponseVec_phid`,
  `hasDerivAt_deriv_dompScore_arrayResponseVec_phiphi`, `paperNewtonGradFormula_ne_deriv`,
  `exists_exLens_paperNewtonGradFormula_ne_deriv`, `paperNewtonHessFormula_ne_second_deriv`,
  `exists_exLens_paperNewtonHessFormula_ne_second_deriv`, `newtonRefineStep`,
  `newtonRefineStep_two_smul`, `newtonRefineStep_true_eq_paper`, `nompOptimalGain`, `nompAccept`,
  `nompRefineOrKeep`, `nompRefineOrKeep_residual_le`,
  `mlResidualNormSq_update_nompRefineOrKeep_le`.

## Source correspondence

* `paper.tex` (`arXiv:2012.11161v1`), Section IV-B (`\label{Loc}`,
  lines 704–858): `\eqref{ml1}` & fn. 3 (`mlResidualNormSq`–`mlSelectedResidualNormSq`),
  `\eqref{wl1}`–`\eqref{wl5}` (`windowEdgeFeatureVec`–`windowUnionGrid`),
  `\eqref{ml2}`–`\eqref{ml5}` (`dompResidual`–`exists_dompGridMinResidual`), and
  `\eqref{newton1}`–`\eqref{newton4}`
  (`paperNewtonGradFormula`–`mlResidualNormSq_update_nompRefineOrKeep_le`).

## Formalization Notes

* Note 4 (`paper.tex` `arXiv:2012.11161v1`, Section IV-B3,
  eqs. (33) and (34), lines 830 and 837): both partial-derivative formulas
  for `S(d, φ, g) = 2 Re{r_rᴴ g a(d, φ)} - ‖g a(d, φ)‖²` omit the leading factor of `2`.
  Counterexamples on genuine ExLens parameters are given in `paperNewtonGradFormula_ne_deriv` and
  `paperNewtonHessFormula_ne_second_deriv`, while `newtonRefineStep_two_smul` and
  `newtonRefineStep_true_eq_paper` prove that the factor of `2` cancels in eq. (32).
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped Topology Matrix ComplexOrder Interval

namespace Papers.arxiv_2012_11161

/-! ### 1. Maximum Likelihood Objective and Proper Complex Gaussian Likelihood -/

/-- Multi-path least-squares residual norm squared `‖r - ∑_{l=1}^L g_l a(d_l, φ_l)‖²`. -/
def mlResidualNormSq {L : ℕ} (design : LensDesign) (lam F Dy : ℝ)
    (r : EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam))) (d φ : Fin L → ℝ) (g : Fin L → ℂ) :
    ℝ := ‖r - singleUEChannel design lam F Dy g d φ‖ ^ 2
/-- Defining formula for `mlResidualNormSq`. -/
theorem mlResidualNormSq_def {L : ℕ} (design : LensDesign) (lam F Dy : ℝ)
    (r : EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam))) (d φ : Fin L → ℝ) (g : Fin L → ℂ) :
    mlResidualNormSq design lam F Dy r d φ g =
      ‖r - singleUEChannel design lam F Dy g d φ‖ ^ 2 := by rfl
/-- Nonnegativity of `mlResidualNormSq`. -/
theorem mlResidualNormSq_nonneg {L : ℕ} (design : LensDesign) (lam F Dy : ℝ)
    (r : EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam))) (d φ : Fin L → ℝ) (g : Fin L → ℂ) :
    0 ≤ mlResidualNormSq design lam F Dy r d φ g := sq_nonneg _

/-- Multi-path residual norm squared after RF-chain antenna selection `W_RFᴴ`. -/
def mlSelectedResidualNormSq {L M_RF : ℕ} (design : LensDesign) (lam F Dy : ℝ)
    (sel : Fin M_RF → Fin (discreteNumAntennas Dy lam))
    (r : EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam))) (d φ : Fin L → ℝ) (g : Fin L → ℂ) :
    ℝ := ‖selectedChannel sel r - selectedChannel sel (singleUEChannel design lam F Dy g d φ)‖ ^ 2
/-- Defining formula for `mlSelectedResidualNormSq`. -/
theorem mlSelectedResidualNormSq_def {L M_RF : ℕ} (design : LensDesign) (lam F Dy : ℝ)
    (sel : Fin M_RF → Fin (discreteNumAntennas Dy lam))
    (r : EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam))) (d φ : Fin L → ℝ) (g : Fin L → ℂ) :
    mlSelectedResidualNormSq design lam F Dy sel r d φ g =
      ‖selectedChannel sel r - selectedChannel sel (singleUEChannel design lam F Dy g d φ)‖ ^ 2 :=
  by rfl
/-- Nonnegativity of `mlSelectedResidualNormSq`. -/
theorem mlSelectedResidualNormSq_nonneg {L M_RF : ℕ} (design : LensDesign) (lam F Dy : ℝ)
    (sel : Fin M_RF → Fin (discreteNumAntennas Dy lam))
    (r : EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam))) (d φ : Fin L → ℝ) (g : Fin L → ℂ) :
    0 ≤ mlSelectedResidualNormSq design lam F Dy sel r d φ g := sq_nonneg _

/-- Under `sel = id`, `mlSelectedResidualNormSq` coincides with `mlResidualNormSq`. -/
@[simp, grind =] theorem mlSelectedResidualNormSq_id {L : ℕ} (design : LensDesign) (lam F Dy : ℝ)
    (r : EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam))) (d φ : Fin L → ℝ) (g : Fin L → ℂ) :
    mlSelectedResidualNormSq design lam F Dy id r d φ g =
      mlResidualNormSq design lam F Dy r d φ g := by
  rw [mlSelectedResidualNormSq_def, mlResidualNormSq_def]
  have hid : ∀ v : EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam)), selectedChannel id v = v :=
    fun v ↦ by ext k; simp [selectedChannel_apply]
  rw [hid, hid]

/-- Full-dimension zero-padded antenna-selected vector `W_RF W_RFᴴ v ∈ ℂ^{N_a}`. -/
def antennaMaskedVec {Na M_RF : ℕ} (sel : Fin M_RF → Fin Na)
    (v : EuclideanSpace ℂ (Fin Na)) : EuclideanSpace ℂ (Fin Na) :=
  WithLp.toLp 2 (antennaSelectionMatrixC sel *ᵥ (selectedChannel sel v).ofLp)
/-- Defining formula for `antennaMaskedVec`. -/
theorem antennaMaskedVec_def {Na M_RF : ℕ} (sel : Fin M_RF → Fin Na)
    (v : EuclideanSpace ℂ (Fin Na)) :
    antennaMaskedVec sel v =
      WithLp.toLp 2 (antennaSelectionMatrixC sel *ᵥ (selectedChannel sel v).ofLp) := by rfl
/-- Entrywise evaluation of `antennaMaskedVec`. -/
theorem antennaMaskedVec_apply {Na M_RF : ℕ} (sel : Fin M_RF → Fin Na)
    (v : EuclideanSpace ℂ (Fin Na)) (i : Fin Na) :
    antennaMaskedVec sel v i = ∑ j : Fin M_RF, if i = sel j then v (sel j) else 0 := by
  rw [antennaMaskedVec_def]
  change (antennaSelectionMatrixC sel *ᵥ (selectedChannel sel v).ofLp) i = _
  simp only [Matrix.mulVec, dotProduct, antennaSelectionMatrixC_apply, ite_mul, one_mul, zero_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [selectedChannel_apply]

/-- For injective `sel`, the zero-padded `N_a`-dimensional residual norm squared equals
`mlSelectedResidualNormSq`. -/
theorem norm_antennaMaskedVec_sub_sq_eq_mlSelectedResidualNormSq {L M_RF : ℕ}
    (design : LensDesign) (lam F Dy : ℝ)
    {sel : Fin M_RF → Fin (discreteNumAntennas Dy lam)} (hsel : Function.Injective sel)
    (r : EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam))) (d φ : Fin L → ℝ) (g : Fin L → ℂ) :
    ‖antennaMaskedVec sel r -
        antennaMaskedVec sel (singleUEChannel design lam F Dy g d φ)‖ ^ 2 =
      mlSelectedResidualNormSq design lam F Dy sel r d φ g := by
  set h := singleUEChannel design lam F Dy g d φ
  rw [mlSelectedResidualNormSq_def, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hsub : ∀ i, (antennaMaskedVec sel r - antennaMaskedVec sel h) i =
      ∑ j : Fin M_RF, if i = sel j then r (sel j) - h (sel j) else 0 := fun i ↦ by
    rw [PiLp.sub_apply, antennaMaskedVec_apply, antennaMaskedVec_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  have hterm : ∀ i, ‖(antennaMaskedVec sel r - antennaMaskedVec sel h) i‖ ^ 2 =
      ∑ j : Fin M_RF, if i = sel j then ‖r (sel j) - h (sel j)‖ ^ 2 else 0 := fun i ↦ by
    rw [hsub i]; by_cases hex : ∃ j, i = sel j
    · rcases hex with ⟨j₀, rfl⟩
      rw [Finset.sum_eq_single j₀, Finset.sum_eq_single j₀]
      · simp
      · intro j _ hj; simp [hsel.eq_iff, Ne.symm hj]
      · intro hm; exact absurd (Finset.mem_univ j₀) hm
      · intro j _ hj; simp [hsel.eq_iff, Ne.symm hj]
      · intro hm; exact absurd (Finset.mem_univ j₀) hm
    · push Not at hex
      rw [Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun hij ↦ absurd hij (hex j),
        Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun hij ↦ absurd hij (hex j),
        norm_zero, sq, zero_mul]
  simp_rw [hterm]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_ite_eq' Finset.univ (sel j),
    ite_eq_left_iff.mpr fun hm ↦ absurd (Finset.mem_univ _) hm, PiLp.sub_apply,
    selectedChannel_apply, selectedChannel_apply]

private lemma inv_sq_smul_one_complex {κ : Type*} [Fintype κ] [DecidableEq κ] {σ : ℝ}
    (hσ : 0 < σ) :
    (((σ ^ 2 : ℂ) • (1 : Matrix κ κ ℂ)))⁻¹ = (((σ ^ 2 : ℂ)⁻¹) • (1 : Matrix κ κ ℂ)) :=
  Matrix.inv_eq_right_inv (by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      mul_inv_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hσ.ne')), one_smul])

private lemma quadForm_sq_smul_one_eq_norm_sq {N : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (z m : EuclideanSpace ℂ (Fin N)) :
    (star (z.ofLp - m.ofLp) ⬝ᵥ
      ((((σ ^ 2 : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)))⁻¹ *ᵥ (z.ofLp - m.ofLp))).re =
      ‖z - m‖ ^ 2 / σ ^ 2 := by
  rw [inv_sq_smul_one_complex hσ, Matrix.smul_mulVec, Matrix.one_mulVec]
  simp only [dotProduct, Pi.star_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  have hsum : (∑ k : Fin N, star (z k - m k) * (((σ ^ 2 : ℂ)⁻¹) * (z k - m k))).re =
      ∑ k : Fin N, ‖z k - m k‖ ^ 2 / σ ^ 2 := by
    rw [Complex.re_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmul : star (z k - m k) * (((σ ^ 2 : ℂ)⁻¹) * (z k - m k)) =
        ((‖z k - m k‖ ^ 2 / σ ^ 2 : ℝ) : ℂ) := by
      rw [show star (z k - m k) * (((σ ^ 2 : ℂ)⁻¹) * (z k - m k)) =
        (star (z k - m k) * (z k - m k)) * ((σ ^ 2 : ℂ)⁻¹) by ring,
        Complex.star_def, Complex.conj_mul']; push_cast; ring
    rw [hmul, Complex.ofReal_re]
  rw [hsum, ← Finset.sum_div, EuclideanSpace.norm_sq_eq]; rfl

private lemma properComplexGaussianPDFReal_isotropic_le_iff {N : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (z m₁ m₂ : EuclideanSpace ℂ (Fin N)) :
    properComplexGaussianPDFReal m₁.ofLp ((σ ^ 2 : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) z.ofLp ≤
      properComplexGaussianPDFReal m₂.ofLp ((σ ^ 2 : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) z.ofLp ↔
      ‖z - m₂‖ ^ 2 ≤ ‖z - m₁‖ ^ 2 := by
  set C : Matrix (Fin N) (Fin N) ℂ := (σ ^ 2 : ℂ) • 1
  have hC : C.PosDef := posDef_sq_smul_one_complex hσ
  have hpos₁ := properComplexGaussianPDFReal_pos m₁.ofLp z.ofLp hC
  rw [properComplexGaussianPDFReal_of_posDef m₁.ofLp z.ofLp hC] at hpos₁ ⊢
  rw [properComplexGaussianPDFReal_of_posDef m₂.ofLp z.ofLp hC]
  set D : ℝ := Real.pi ^ Fintype.card (Fin N) * C.det.re
  have hD : 0 < D := by
    by_contra hle; push Not at hle
    linarith [div_nonpos_of_nonneg_of_nonpos
      (Real.exp_pos (-(star (z.ofLp - m₁.ofLp) ⬝ᵥ C⁻¹ *ᵥ (z.ofLp - m₁.ofLp)).re)).le hle]
  rw [div_le_div_iff_of_pos_right hD, Real.exp_le_exp, neg_le_neg_iff,
    quadForm_sq_smul_one_eq_norm_sq hσ z m₁, quadForm_sq_smul_one_eq_norm_sq hσ z m₂,
    div_le_div_iff_of_pos_right (sq_pos_of_pos hσ)]

/-- Order-reversing equivalence between `properComplexGaussianPDFReal` and `mlResidualNormSq`
for `0 < σ`. -/
theorem properComplexGaussianPDFReal_le_iff_mlResidualNormSq_ge {L : ℕ}
    (design : LensDesign) (lam F Dy : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (r : EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam)))
    (d₁ φ₁ d₂ φ₂ : Fin L → ℝ) (g₁ g₂ : Fin L → ℂ) :
    properComplexGaussianPDFReal (fun k ↦ singleUEChannel design lam F Dy g₁ d₁ φ₁ k)
        ((σ ^ 2 : ℂ) • (1 : Matrix (Fin (discreteNumAntennas Dy lam))
          (Fin (discreteNumAntennas Dy lam)) ℂ)) (fun k ↦ r k) ≤
      properComplexGaussianPDFReal (fun k ↦ singleUEChannel design lam F Dy g₂ d₂ φ₂ k)
        ((σ ^ 2 : ℂ) • (1 : Matrix (Fin (discreteNumAntennas Dy lam))
          (Fin (discreteNumAntennas Dy lam)) ℂ)) (fun k ↦ r k) ↔
      mlResidualNormSq design lam F Dy r d₂ φ₂ g₂ ≤
        mlResidualNormSq design lam F Dy r d₁ φ₁ g₁ :=
  properComplexGaussianPDFReal_isotropic_le_iff hσ r
    (singleUEChannel design lam F Dy g₁ d₁ φ₁) (singleUEChannel design lam F Dy g₂ d₂ φ₂)

/-- Maximizing `properComplexGaussianPDF` over `(d, φ, g)` is order-reversing equivalent to
minimizing `mlResidualNormSq`. -/
theorem properComplexGaussianPDF_le_iff_mlResidualNormSq_ge {L : ℕ}
    (design : LensDesign) (lam F Dy : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (r : EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam)))
    (d₁ φ₁ d₂ φ₂ : Fin L → ℝ) (g₁ g₂ : Fin L → ℂ) :
    properComplexGaussianPDF (fun k ↦ singleUEChannel design lam F Dy g₁ d₁ φ₁ k)
        ((σ ^ 2 : ℂ) • (1 : Matrix (Fin (discreteNumAntennas Dy lam))
          (Fin (discreteNumAntennas Dy lam)) ℂ)) (fun k ↦ r k) ≤
      properComplexGaussianPDF (fun k ↦ singleUEChannel design lam F Dy g₂ d₂ φ₂ k)
        ((σ ^ 2 : ℂ) • (1 : Matrix (Fin (discreteNumAntennas Dy lam))
          (Fin (discreteNumAntennas Dy lam)) ℂ)) (fun k ↦ r k) ↔
      mlResidualNormSq design lam F Dy r d₂ φ₂ g₂ ≤
        mlResidualNormSq design lam F Dy r d₁ φ₁ g₁ := by
  rw [properComplexGaussianPDF_eq_ofReal, properComplexGaussianPDF_eq_ofReal,
    ENNReal.ofReal_le_ofReal_iff (properComplexGaussianPDFReal_nonneg _ _ _),
    properComplexGaussianPDFReal_le_iff_mlResidualNormSq_ge design lam F Dy hσ r d₁ φ₁ d₂ φ₂ g₁ g₂]

/-- Strict likelihood increase in `properComplexGaussianPDF` is equivalent to strict decrease in
`mlResidualNormSq` for `0 < σ`. -/
theorem properComplexGaussianPDF_lt_iff_mlResidualNormSq_gt {L : ℕ}
    (design : LensDesign) (lam F Dy : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (r : EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam)))
    (d₁ φ₁ d₂ φ₂ : Fin L → ℝ) (g₁ g₂ : Fin L → ℂ) :
    properComplexGaussianPDF (fun k ↦ singleUEChannel design lam F Dy g₁ d₁ φ₁ k)
        ((σ ^ 2 : ℂ) • (1 : Matrix (Fin (discreteNumAntennas Dy lam))
          (Fin (discreteNumAntennas Dy lam)) ℂ)) (fun k ↦ r k) <
      properComplexGaussianPDF (fun k ↦ singleUEChannel design lam F Dy g₂ d₂ φ₂ k)
        ((σ ^ 2 : ℂ) • (1 : Matrix (Fin (discreteNumAntennas Dy lam))
          (Fin (discreteNumAntennas Dy lam)) ℂ)) (fun k ↦ r k) ↔
      mlResidualNormSq design lam F Dy r d₂ φ₂ g₂ <
        mlResidualNormSq design lam F Dy r d₁ φ₁ g₁ := by
  rw [← not_le, properComplexGaussianPDF_le_iff_mlResidualNormSq_ge design lam F Dy hσ, not_le]

/-- Proper complex Gaussian likelihood monotonicity on `selectedChannel sel r`. -/
theorem properComplexGaussianPDF_selected_le_iff_mlSelectedResidualNormSq_ge {L M_RF : ℕ}
    (design : LensDesign) (lam F Dy : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (sel : Fin M_RF → Fin (discreteNumAntennas Dy lam))
    (r : EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam)))
    (d₁ φ₁ d₂ φ₂ : Fin L → ℝ) (g₁ g₂ : Fin L → ℂ) :
    properComplexGaussianPDF
        (fun j ↦ selectedChannel sel (singleUEChannel design lam F Dy g₁ d₁ φ₁) j)
        ((σ ^ 2 : ℂ) • (1 : Matrix (Fin M_RF) (Fin M_RF) ℂ)) (fun j ↦ selectedChannel sel r j) ≤
      properComplexGaussianPDF
        (fun j ↦ selectedChannel sel (singleUEChannel design lam F Dy g₂ d₂ φ₂) j)
        ((σ ^ 2 : ℂ) • (1 : Matrix (Fin M_RF) (Fin M_RF) ℂ)) (fun j ↦ selectedChannel sel r j) ↔
      mlSelectedResidualNormSq design lam F Dy sel r d₂ φ₂ g₂ ≤
        mlSelectedResidualNormSq design lam F Dy sel r d₁ φ₁ g₁ := by
  rw [properComplexGaussianPDF_eq_ofReal, properComplexGaussianPDF_eq_ofReal,
    ENNReal.ofReal_le_ofReal_iff (properComplexGaussianPDFReal_nonneg _ _ _)]
  exact properComplexGaussianPDFReal_isotropic_le_iff hσ (selectedChannel sel r)
    (selectedChannel sel (singleUEChannel design lam F Dy g₁ d₁ φ₁))
    (selectedChannel sel (singleUEChannel design lam F Dy g₂ d₂ φ₂))

/-! ### 2. Window-Edge Coarse Initialization and Search Grids -/

/-- Two-dimensional quadratic window-edge feature vector from `vHat1` and `vHat2`. -/
def windowEdgeFeatureVec (design : LensDesign) (F Dy vHat1 vHat2 : ℝ) : Fin 2 → ℝ :=
  ![(vHat1 + F / Dy) ^ 2 - (F / Dy) ^ 2 + F * lensCurvatureParam design,
    (vHat2 - F / Dy) ^ 2 - (F / Dy) ^ 2 + F * lensCurvatureParam design]
/-- Defining formula for `windowEdgeFeatureVec`. -/
theorem windowEdgeFeatureVec_def (design : LensDesign) (F Dy vHat1 vHat2 : ℝ) :
    windowEdgeFeatureVec design F Dy vHat1 vHat2 =
      ![(vHat1 + F / Dy) ^ 2 - (F / Dy) ^ 2 + F * lensCurvatureParam design,
        (vHat2 - F / Dy) ^ 2 - (F / Dy) ^ 2 + F * lensCurvatureParam design] := by rfl
@[simp, grind =] theorem windowEdgeFeatureVec_zero (design : LensDesign) (F Dy vHat1 vHat2 : ℝ) :
    windowEdgeFeatureVec design F Dy vHat1 vHat2 0 =
      (vHat1 + F / Dy) ^ 2 - (F / Dy) ^ 2 + F * lensCurvatureParam design := by rfl
@[simp, grind =] theorem windowEdgeFeatureVec_one (design : LensDesign) (F Dy vHat1 vHat2 : ℝ) :
    windowEdgeFeatureVec design F Dy vHat1 vHat2 1 =
      (vHat2 - F / Dy) ^ 2 - (F / Dy) ^ 2 + F * lensCurvatureParam design := by rfl

/-- Specialization of `windowEdgeFeatureVec` to Design 2 (`F * lensCurvatureParam = F / F₀`). -/
theorem windowEdgeFeatureVec_design2 (F₀ F Dy vHat1 vHat2 : ℝ) :
    windowEdgeFeatureVec (.design2 F₀) F Dy vHat1 vHat2 =
      ![(vHat1 + F / Dy) ^ 2 - (F / Dy) ^ 2 + F / F₀,
        (vHat2 - F / Dy) ^ 2 - (F / Dy) ^ 2 + F / F₀] := by
  ext i; fin_cases i <;> simp [lensCurvatureParam_design2] <;> ring

/-- Linear design matrix `G = [[2 F / D_y, F], [-2 F / D_y, F]]`. -/
def windowEdgeDesignMatrix (F Dy : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![2 * F / Dy, F], ![-2 * F / Dy, F] ]
/-- Defining formula for `windowEdgeDesignMatrix`. -/
theorem windowEdgeDesignMatrix_def (F Dy : ℝ) :
    windowEdgeDesignMatrix F Dy = Matrix.of ![![2 * F / Dy, F], ![-2 * F / Dy, F] ] := by rfl
@[simp, grind =] theorem windowEdgeDesignMatrix_zero_zero (F Dy : ℝ) :
    windowEdgeDesignMatrix F Dy 0 0 = 2 * F / Dy := by rfl
@[simp, grind =] theorem windowEdgeDesignMatrix_zero_one (F Dy : ℝ) :
    windowEdgeDesignMatrix F Dy 0 1 = F := by rfl
@[simp, grind =] theorem windowEdgeDesignMatrix_one_zero (F Dy : ℝ) :
    windowEdgeDesignMatrix F Dy 1 0 = -2 * F / Dy := by rfl
@[simp, grind =] theorem windowEdgeDesignMatrix_one_one (F Dy : ℝ) :
    windowEdgeDesignMatrix F Dy 1 1 = F := by rfl
/-- Over `ℝ`, the conjugate transpose of `windowEdgeDesignMatrix` coincides with its transpose. -/
theorem conjTranspose_windowEdgeDesignMatrix (F Dy : ℝ) :
    (windowEdgeDesignMatrix F Dy)ᴴ = (windowEdgeDesignMatrix F Dy)ᵀ := by ext i j; simp

/-- Transformed location parameter vector `q = [sin φ, cos²φ / d]ᵀ`. -/
def windowParamVec (d φ : ℝ) : Fin 2 → ℝ := ![Real.sin φ, Real.cos φ ^ 2 / d]
/-- Defining formula for `windowParamVec`. -/
theorem windowParamVec_def (d φ : ℝ) :
    windowParamVec d φ = ![Real.sin φ, Real.cos φ ^ 2 / d] := by rfl
@[simp, grind =] theorem windowParamVec_zero (d φ : ℝ) :
    windowParamVec d φ 0 = Real.sin φ := by rfl
@[simp, grind =] theorem windowParamVec_one (d φ : ℝ) :
    windowParamVec d φ 1 = Real.cos φ ^ 2 / d := by rfl

/-- Noisy linear measurement model `g_l = G q_l + e_l` for the window-edge feature vector. -/
def windowNoisyFeatureVec (F Dy d φ : ℝ) (el : Fin 2 → ℝ) : Fin 2 → ℝ :=
  (windowEdgeDesignMatrix F Dy).mulVec (windowParamVec d φ) + el
/-- Defining formula for `windowNoisyFeatureVec`. -/
theorem windowNoisyFeatureVec_def (F Dy d φ : ℝ) (el : Fin 2 → ℝ) :
    windowNoisyFeatureVec F Dy d φ el =
      (windowEdgeDesignMatrix F Dy).mulVec (windowParamVec d φ) + el := by rfl
@[simp, grind =] theorem windowNoisyFeatureVec_zero (F Dy d φ : ℝ) :
    windowNoisyFeatureVec F Dy d φ 0 =
      (windowEdgeDesignMatrix F Dy).mulVec (windowParamVec d φ) := add_zero _

/-- Determinant formula `det G = 4 F² / D_y` for `windowEdgeDesignMatrix`. -/
theorem det_windowEdgeDesignMatrix (F Dy : ℝ) :
    (windowEdgeDesignMatrix F Dy).det = 4 * F ^ 2 / Dy := by
  rw [Matrix.det_fin_two, windowEdgeDesignMatrix_zero_zero, windowEdgeDesignMatrix_zero_one,
    windowEdgeDesignMatrix_one_zero, windowEdgeDesignMatrix_one_one]; ring
/-- `det (windowEdgeDesignMatrix F Dy)` is a unit whenever `F ≠ 0` and `Dy ≠ 0`. -/
theorem isUnit_det_windowEdgeDesignMatrix {F Dy : ℝ} (hF : F ≠ 0) (hDy : Dy ≠ 0) :
    IsUnit (windowEdgeDesignMatrix F Dy).det := by
  rw [det_windowEdgeDesignMatrix]
  exact IsUnit.mk0 _ (div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hF)) hDy)
/-- `windowEdgeDesignMatrix F Dy` is invertible whenever `F ≠ 0` and `Dy ≠ 0`. -/
theorem isUnit_windowEdgeDesignMatrix {F Dy : ℝ} (hF : F ≠ 0) (hDy : Dy ≠ 0) :
    IsUnit (windowEdgeDesignMatrix F Dy) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_det_windowEdgeDesignMatrix hF hDy)

/-- Exact noiseless quadratic root identity: evaluating `windowEdgeFeatureVec` at `windowLeftEdge`
and `windowRightEdge` yields `G q_l` whenever both window discriminants are nonnegative. -/
theorem windowEdgeFeatureVec_exact_eq_mulVec (design : LensDesign) (F Dy d φ : ℝ)
    (h1 : 0 ≤ windowDisc1 design F Dy d φ) (h2 : 0 ≤ windowDisc2 design F Dy d φ) :
    windowEdgeFeatureVec design F Dy
        (windowLeftEdge design F Dy d φ) (windowRightEdge design F Dy d φ) =
      (windowEdgeDesignMatrix F Dy).mulVec (windowParamVec d φ) := by
  ext i; fin_cases i
  · simp only [Fin.zero_eta, windowEdgeFeatureVec_zero, windowLeftEdge_def, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Fin.isValue, windowEdgeDesignMatrix_zero_zero,
      windowEdgeDesignMatrix_zero_one, windowParamVec_zero, windowParamVec_one]
    rw [show -(F / Dy) + Real.sqrt (windowDisc1 design F Dy d φ) + F / Dy =
        Real.sqrt (windowDisc1 design F Dy d φ) by ring, Real.sq_sqrt h1, windowDisc1_def]; ring
  · simp only [Fin.mk_one, windowEdgeFeatureVec_one, windowRightEdge_def, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Fin.isValue, windowEdgeDesignMatrix_one_zero,
      windowEdgeDesignMatrix_one_one, windowParamVec_zero, windowParamVec_one]
    rw [show F / Dy - Real.sqrt (windowDisc2 design F Dy d φ) - F / Dy =
        -Real.sqrt (windowDisc2 design F Dy d φ) by ring, neg_sq, Real.sq_sqrt h2,
      windowDisc2_def]; ring

/-- Under the physical focusing-window uniqueness condition, `windowEdgeFeatureVec` at the exact
window edges equals `G q_l`. -/
theorem windowEdgeFeatureVec_exact_of_cond (design : LensDesign) {F Dy d φ : ℝ}
    (hDy : 0 < Dy) (hF : 0 < F)
    (hcond : F * |lensCurvatureParam design - Real.cos φ ^ 2 / d| + 1 <
      2 * F * (1 - |Real.sin φ|) / Dy) :
    windowEdgeFeatureVec design F Dy
        (windowLeftEdge design F Dy d φ) (windowRightEdge design F Dy d φ) =
      (windowEdgeDesignMatrix F Dy).mulVec (windowParamVec d φ) :=
  windowEdgeFeatureVec_exact_eq_mulVec design F Dy d φ
    (windowDisc1_pos_of_cond design hDy hF hcond).le
    (windowDisc2_pos_of_cond design hDy hF hcond).le

/-- Least-squares window parameter estimator `q̂_l = (Gᵀ G)⁻¹ Gᵀ g_l`. -/
def windowLSQEstimator (F Dy : ℝ) (gl : Fin 2 → ℝ) : Fin 2 → ℝ :=
  (((windowEdgeDesignMatrix F Dy)ᵀ * windowEdgeDesignMatrix F Dy)⁻¹ *
    (windowEdgeDesignMatrix F Dy)ᵀ).mulVec gl
/-- Defining formula for `windowLSQEstimator`. -/
theorem windowLSQEstimator_def (F Dy : ℝ) (gl : Fin 2 → ℝ) :
    windowLSQEstimator F Dy gl =
      (((windowEdgeDesignMatrix F Dy)ᵀ * windowEdgeDesignMatrix F Dy)⁻¹ *
        (windowEdgeDesignMatrix F Dy)ᵀ).mulVec gl := by rfl
/-- Conjugate-transpose formulation `(Gᴴ G)⁻¹ Gᴴ g_l` of `windowLSQEstimator`. -/
theorem windowLSQEstimator_eq_conjTranspose (F Dy : ℝ) (gl : Fin 2 → ℝ) :
    windowLSQEstimator F Dy gl =
      (((windowEdgeDesignMatrix F Dy)ᴴ * windowEdgeDesignMatrix F Dy)⁻¹ *
        (windowEdgeDesignMatrix F Dy)ᴴ).mulVec gl := by
  rw [conjTranspose_windowEdgeDesignMatrix, windowLSQEstimator_def]

private lemma inv_windowEdgeDesignMatrix {F Dy : ℝ} (hF : F ≠ 0) (hDy : Dy ≠ 0) :
    (windowEdgeDesignMatrix F Dy)⁻¹ =
      Matrix.of ![![Dy / (4 * F), -Dy / (4 * F)], ![1 / (2 * F), 1 / (2 * F)] ] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [windowEdgeDesignMatrix_def, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp [hF, hDy] <;> ring

/-- When `F ≠ 0` and `Dy ≠ 0`, `(Gᵀ G)⁻¹ Gᵀ g_l` simplifies to `G⁻¹ g_l`. -/
theorem windowLSQEstimator_eq_inv_mulVec {F Dy : ℝ} (hF : F ≠ 0) (hDy : Dy ≠ 0) (gl : Fin 2 → ℝ) :
    windowLSQEstimator F Dy gl = (windowEdgeDesignMatrix F Dy)⁻¹.mulVec gl := by
  set G := windowEdgeDesignMatrix F Dy
  have hdetT : IsUnit Gᵀ.det := by
    rw [Matrix.det_transpose]; exact isUnit_det_windowEdgeDesignMatrix hF hDy
  have hmul : (Gᵀ * G)⁻¹ * Gᵀ = G⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdetT, Matrix.mul_one]
  rw [windowLSQEstimator_def, hmul]
/-- Closed-form first entry `(g_{l,0} - g_{l,1}) D_y / (4 F)` of `windowLSQEstimator`. -/
theorem windowLSQEstimator_apply_zero {F Dy : ℝ} (hF : F ≠ 0) (hDy : Dy ≠ 0) (gl : Fin 2 → ℝ) :
    windowLSQEstimator F Dy gl 0 = (gl 0 - gl 1) * Dy / (4 * F) := by
  rw [windowLSQEstimator_eq_inv_mulVec hF hDy, inv_windowEdgeDesignMatrix hF hDy]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]; ring
/-- Closed-form second entry `q̂_{2,l} = (g_{l,0} + g_{l,1}) / (2 F)` of `windowLSQEstimator`. -/
theorem windowLSQEstimator_apply_one {F Dy : ℝ} (hF : F ≠ 0) (hDy : Dy ≠ 0) (gl : Fin 2 → ℝ) :
    windowLSQEstimator F Dy gl 1 = (gl 0 + gl 1) / (2 * F) := by
  rw [windowLSQEstimator_eq_inv_mulVec hF hDy, inv_windowEdgeDesignMatrix hF hDy]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]; ring
/-- Exact linear reconstruction `G q̂_l = g_l` when `F ≠ 0` and `Dy ≠ 0`. -/
theorem mulVec_windowLSQEstimator {F Dy : ℝ} (hF : F ≠ 0) (hDy : Dy ≠ 0) (gl : Fin 2 → ℝ) :
    (windowEdgeDesignMatrix F Dy).mulVec (windowLSQEstimator F Dy gl) = gl := by
  rw [windowLSQEstimator_eq_inv_mulVec hF hDy, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_det_windowEdgeDesignMatrix hF hDy), Matrix.one_mulVec]
/-- Exact left-inverse property `windowLSQEstimator F Dy (G q) = q` when `F ≠ 0` and `Dy ≠ 0`. -/
theorem windowLSQEstimator_mulVec {F Dy : ℝ} (hF : F ≠ 0) (hDy : Dy ≠ 0) (q : Fin 2 → ℝ) :
    windowLSQEstimator F Dy ((windowEdgeDesignMatrix F Dy).mulVec q) = q := by
  rw [windowLSQEstimator_eq_inv_mulVec hF hDy, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_det_windowEdgeDesignMatrix hF hDy), Matrix.one_mulVec]

/-- Euclidean least-squares optimality `‖G q̂_l - g_l‖₂² ≤ ‖G q - g_l‖₂²` of `windowLSQEstimator`
for all `q : Fin 2 → ℝ` when `F ≠ 0` and `Dy ≠ 0`. -/
theorem norm_mulVec_windowLSQEstimator_le {F Dy : ℝ} (hF : F ≠ 0) (hDy : Dy ≠ 0)
    (gl q : Fin 2 → ℝ) :
    ‖WithLp.toLp 2 ((windowEdgeDesignMatrix F Dy).mulVec (windowLSQEstimator F Dy gl) - gl)‖ ^ 2 ≤
      ‖WithLp.toLp 2 ((windowEdgeDesignMatrix F Dy).mulVec q - gl)‖ ^ 2 := by
  rw [mulVec_windowLSQEstimator hF hDy gl, sub_self, WithLp.toLp_zero, norm_zero,
    zero_pow two_ne_zero]; exact sq_nonneg _

/-- Coarse angle estimator `φ̂_l = arcsin(q̂_{1,l})`. -/
def windowCoarseAngle (qHat : Fin 2 → ℝ) : ℝ := Real.arcsin (qHat 0)
/-- Defining formula for `windowCoarseAngle`. -/
theorem windowCoarseAngle_def (qHat : Fin 2 → ℝ) : windowCoarseAngle qHat = Real.arcsin (qHat 0) :=
  by rfl
/-- Coarse distance estimator `d̂_l = (1 - q̂_{1,l}²) / q̂_{2,l}`. -/
def windowCoarseDistance (qHat : Fin 2 → ℝ) : ℝ := (1 - qHat 0 ^ 2) / qHat 1
/-- Defining formula for `windowCoarseDistance`. -/
theorem windowCoarseDistance_def (qHat : Fin 2 → ℝ) :
    windowCoarseDistance qHat = (1 - qHat 0 ^ 2) / qHat 1 := by rfl

/-- Exact noiseless angle recovery from `windowLeftEdge` and `windowRightEdge` when `F ≠ 0`,
`Dy ≠ 0`, `φ ∈ [-π / 2, π / 2]`, and both window discriminants are nonnegative. -/
theorem windowCoarseAngle_exact (design : LensDesign) {F Dy : ℝ} (hF : F ≠ 0) (hDy : Dy ≠ 0)
    (d : ℝ) {φ : ℝ} (hφ : φ ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2))
    (h1 : 0 ≤ windowDisc1 design F Dy d φ) (h2 : 0 ≤ windowDisc2 design F Dy d φ) :
    windowCoarseAngle (windowLSQEstimator F Dy (windowEdgeFeatureVec design F Dy
      (windowLeftEdge design F Dy d φ) (windowRightEdge design F Dy d φ))) = φ := by
  rw [windowEdgeFeatureVec_exact_eq_mulVec design F Dy d φ h1 h2,
    windowLSQEstimator_mulVec hF hDy, windowCoarseAngle_def, windowParamVec_zero]
  exact Real.arcsin_sin (by linarith [hφ.1]) hφ.2

/-- Exact noiseless distance recovery from `windowLeftEdge` and `windowRightEdge` when `F ≠ 0`,
`Dy ≠ 0`, `d ≠ 0`, `φ ∈ (-π / 2, π / 2)`, and both window discriminants are nonnegative. -/
theorem windowCoarseDistance_exact (design : LensDesign) {F Dy d : ℝ} (hF : F ≠ 0)
    (hDy : Dy ≠ 0) (hd : d ≠ 0) {φ : ℝ} (hφ : φ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2))
    (h1 : 0 ≤ windowDisc1 design F Dy d φ) (h2 : 0 ≤ windowDisc2 design F Dy d φ) :
    windowCoarseDistance (windowLSQEstimator F Dy (windowEdgeFeatureVec design F Dy
      (windowLeftEdge design F Dy d φ) (windowRightEdge design F Dy d φ))) = d := by
  have hcos : Real.cos φ ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1], hφ.2⟩).ne'
  have hsin : 1 - Real.sin φ ^ 2 = Real.cos φ ^ 2 := by
    linear_combination -Real.sin_sq_add_cos_sq φ
  rw [windowEdgeFeatureVec_exact_eq_mulVec design F Dy d φ h1 h2,
    windowLSQEstimator_mulVec hF hDy, windowCoarseDistance_def, windowParamVec_zero,
    windowParamVec_one, hsin]; field_simp [hcos, hd]

/-- Per-path candidate distance interval `[d̂_l - Δd, d̂_l + Δd]`. -/
def windowSearchIntervalD (dHat Δd : ℝ) : Set ℝ := Set.Icc (dHat - Δd) (dHat + Δd)
/-- Defining formula for `windowSearchIntervalD`. -/
theorem windowSearchIntervalD_def (dHat Δd : ℝ) :
    windowSearchIntervalD dHat Δd = Set.Icc (dHat - Δd) (dHat + Δd) := by rfl
@[simp, grind =] theorem mem_windowSearchIntervalD_iff {dHat Δd d : ℝ} :
    d ∈ windowSearchIntervalD dHat Δd ↔ dHat - Δd ≤ d ∧ d ≤ dHat + Δd := Iff.rfl
/-- Per-path candidate angle interval `[φ̂_l - Δφ, φ̂_l + Δφ]`. -/
def windowSearchIntervalPhi (φHat Δφ : ℝ) : Set ℝ := Set.Icc (φHat - Δφ) (φHat + Δφ)
/-- Defining formula for `windowSearchIntervalPhi`. -/
theorem windowSearchIntervalPhi_def (φHat Δφ : ℝ) :
    windowSearchIntervalPhi φHat Δφ = Set.Icc (φHat - Δφ) (φHat + Δφ) := by rfl
@[simp, grind =] theorem mem_windowSearchIntervalPhi_iff {φHat Δφ φ : ℝ} :
    φ ∈ windowSearchIntervalPhi φHat Δφ ↔ φHat - Δφ ≤ φ ∧ φ ≤ φHat + Δφ := Iff.rfl

/-- Union distance search region `⋃_{l=1}^L [d̂_l - Δd, d̂_l + Δd]`. -/
def windowTotalSearchSetD {L : ℕ} (dHat : Fin L → ℝ) (Δd : ℝ) : Set ℝ :=
  ⋃ l : Fin L, windowSearchIntervalD (dHat l) Δd
/-- Defining formula for `windowTotalSearchSetD`. -/
theorem windowTotalSearchSetD_def {L : ℕ} (dHat : Fin L → ℝ) (Δd : ℝ) :
    windowTotalSearchSetD dHat Δd = ⋃ l : Fin L, windowSearchIntervalD (dHat l) Δd := by rfl
/-- Any true path distance `d_l` within error `Δd` of `d̂_l` belongs to `windowTotalSearchSetD`. -/
theorem mem_windowTotalSearchSetD_of_abs_sub_le {L : ℕ} {dHat : Fin L → ℝ} {Δd : ℝ}
    (l : Fin L) {d : ℝ} (hd : |d - dHat l| ≤ Δd) : d ∈ windowTotalSearchSetD dHat Δd :=
  Set.mem_iUnion.mpr ⟨l, by linarith [(abs_le.mp hd).1], by linarith [(abs_le.mp hd).2]⟩

/-- Union angle search region `⋃_{l=1}^L [φ̂_l - Δφ, φ̂_l + Δφ]`. -/
def windowTotalSearchSetPhi {L : ℕ} (φHat : Fin L → ℝ) (Δφ : ℝ) : Set ℝ :=
  ⋃ l : Fin L, windowSearchIntervalPhi (φHat l) Δφ
/-- Defining formula for `windowTotalSearchSetPhi`. -/
theorem windowTotalSearchSetPhi_def {L : ℕ} (φHat : Fin L → ℝ) (Δφ : ℝ) :
    windowTotalSearchSetPhi φHat Δφ = ⋃ l : Fin L, windowSearchIntervalPhi (φHat l) Δφ := by rfl
/-- Any true path angle `φ_l` within error `Δφ` of `φ̂_l` belongs to `windowTotalSearchSetPhi`. -/
theorem mem_windowTotalSearchSetPhi_of_abs_sub_le {L : ℕ} {φHat : Fin L → ℝ} {Δφ : ℝ}
    (l : Fin L) {φ : ℝ} (hφ : |φ - φHat l| ≤ Δφ) : φ ∈ windowTotalSearchSetPhi φHat Δφ :=
  Set.mem_iUnion.mpr ⟨l, by linarith [(abs_le.mp hφ).1], by linarith [(abs_le.mp hφ).2]⟩

/-- Uniform `N`-point midpoint grid `{a + (k + 1/2) / N * (b - a) | 0 ≤ k < N}` on `[a, b]`. -/
def uniformIntervalGrid (a b : ℝ) (N : ℕ) : Finset ℝ :=
  (Finset.range N).image fun k : ℕ ↦ a + ((k : ℝ) + 1 / 2) / (N : ℝ) * (b - a)
/-- Defining formula for `uniformIntervalGrid`. -/
theorem uniformIntervalGrid_def (a b : ℝ) (N : ℕ) :
    uniformIntervalGrid a b N =
      (Finset.range N).image fun k : ℕ ↦ a + ((k : ℝ) + 1 / 2) / (N : ℝ) * (b - a) := by rfl
/-- `uniformIntervalGrid a b N` is nonempty whenever `0 < N`. -/
theorem uniformIntervalGrid_nonempty (a b : ℝ) {N : ℕ} (hN : 0 < N) :
    (uniformIntervalGrid a b N).Nonempty := by
  rw [uniformIntervalGrid_def]; exact (Finset.nonempty_range_iff.mpr hN.ne').image _

/-- Every point of `uniformIntervalGrid a b N` lies in `Set.Icc a b` whenever `a ≤ b`. -/
theorem uniformIntervalGrid_subset_Icc {a b : ℝ} (hab : a ≤ b) (N : ℕ) :
    (uniformIntervalGrid a b N : Set ℝ) ⊆ Set.Icc a b := by
  intro x hx; rw [uniformIntervalGrid_def, Finset.coe_image, Set.mem_image] at hx
  rcases hx with ⟨k, hk, rfl⟩; rw [Finset.mem_coe, Finset.mem_range] at hk
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_le k |>.trans_lt hk)
  have hk_lt : (k : ℝ) + 1 / 2 ≤ (N : ℝ) := by
    have hk1 : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hk
    linarith
  have ht0 : 0 ≤ ((k : ℝ) + 1 / 2) / (N : ℝ) := div_nonneg (by positivity) hNpos.le
  have ht1 : ((k : ℝ) + 1 / 2) / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr hk_lt
  exact ⟨by nlinarith, by linarith [mul_le_mul_of_nonneg_right ht1 (sub_nonneg.mpr hab)]⟩

/-- For `a < b`, `uniformIntervalGrid a b N` has exact cardinality `N`. -/
theorem card_uniformIntervalGrid {a b : ℝ} (hab : a < b) (N : ℕ) :
    (uniformIntervalGrid a b N).card = N := by
  rw [uniformIntervalGrid_def]; rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    rw [Finset.card_image_of_injective]
    · exact Finset.card_range N
    · intro j k hjk; dsimp only at hjk
      have h1 := mul_right_cancel₀ hba (add_left_cancel hjk)
      field_simp [hNne] at h1; exact Nat.cast_injective (R := ℝ) (by linarith)

/-- Multi-path finite discrete search grid formed as the union of uniform `N`-point grids across
all `L` coarse intervals `[center l - halfWidth, center l + halfWidth]`. -/
def windowUnionGrid {L : ℕ} (center : Fin L → ℝ) (halfWidth : ℝ) (N : ℕ) : Finset ℝ :=
  Finset.univ.biUnion fun l : Fin L ↦
    uniformIntervalGrid (center l - halfWidth) (center l + halfWidth) N
/-- Defining formula for `windowUnionGrid`. -/
theorem windowUnionGrid_def {L : ℕ} (center : Fin L → ℝ) (halfWidth : ℝ) (N : ℕ) :
    windowUnionGrid center halfWidth N = Finset.univ.biUnion fun l : Fin L ↦
      uniformIntervalGrid (center l - halfWidth) (center l + halfWidth) N := by rfl
/-- `windowUnionGrid` is nonempty whenever `0 < L` and `0 < N`. -/
theorem windowUnionGrid_nonempty {L : ℕ} (hL : 0 < L) (center : Fin L → ℝ) (halfWidth : ℝ)
    {N : ℕ} (hN : 0 < N) : (windowUnionGrid center halfWidth N).Nonempty := by
  rw [windowUnionGrid_def, Finset.biUnion_nonempty]
  exact ⟨⟨0, hL⟩, Finset.mem_univ _, uniformIntervalGrid_nonempty _ _ hN⟩
/-- Every point of `windowUnionGrid dHat Δd Nd` belongs to `windowTotalSearchSetD dHat Δd` when
`0 ≤ Δd`. -/
theorem windowUnionGrid_subset_totalSearchSetD {L : ℕ} (dHat : Fin L → ℝ) {Δd : ℝ}
    (hΔd : 0 ≤ Δd) (Nd : ℕ) :
    (windowUnionGrid dHat Δd Nd : Set ℝ) ⊆ windowTotalSearchSetD dHat Δd := by
  intro x hx; rw [windowUnionGrid_def, Finset.coe_biUnion] at hx
  rcases Set.mem_iUnion₂.mp hx with ⟨l, _, hxl⟩
  exact Set.mem_iUnion.mpr ⟨l, uniformIntervalGrid_subset_Icc (by linarith) Nd hxl⟩
/-- Every point of `windowUnionGrid φHat Δφ Nφ` belongs to `windowTotalSearchSetPhi φHat Δφ` when
`0 ≤ Δφ`. -/
theorem windowUnionGrid_subset_totalSearchSetPhi {L : ℕ} (φHat : Fin L → ℝ) {Δφ : ℝ}
    (hΔφ : 0 ≤ Δφ) (Nφ : ℕ) :
    (windowUnionGrid φHat Δφ Nφ : Set ℝ) ⊆ windowTotalSearchSetPhi φHat Δφ := by
  intro x hx; rw [windowUnionGrid_def, Finset.coe_biUnion] at hx
  rcases Set.mem_iUnion₂.mp hx with ⟨l, _, hxl⟩
  exact Set.mem_iUnion.mpr ⟨l, uniformIntervalGrid_subset_Icc (by linarith) Nφ hxl⟩

/-! ### 3. Discrete Orthogonal Matching Pursuit (DOMP) Detection -/

/-- Deflated DOMP residual measurement `r_r = r - ∑_{l < l'} ĝ_l a(d̂_l, φ̂_l)` after cancelling
`l'` previously estimated paths. -/
def dompResidual {l' : ℕ} (design : LensDesign) (lam F Dy : ℝ)
    (r : EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam)))
    (dHat φHat : Fin l' → ℝ) (gHat : Fin l' → ℂ) :
    EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam)) :=
  r - ∑ l : Fin l', gHat l • arrayResponseVec design lam F Dy (dHat l) (φHat l)
/-- Defining formula for `dompResidual`. -/
theorem dompResidual_def {l' : ℕ} (design : LensDesign) (lam F Dy : ℝ)
    (r : EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam)))
    (dHat φHat : Fin l' → ℝ) (gHat : Fin l' → ℂ) :
    dompResidual design lam F Dy r dHat φHat gHat =
      r - ∑ l : Fin l', gHat l • arrayResponseVec design lam F Dy (dHat l) (φHat l) := by rfl
/-- `dompResidual` equals `r - singleUEChannel` on the `l'` cancelled paths. -/
theorem dompResidual_eq_sub_singleUEChannel {l' : ℕ} (design : LensDesign) (lam F Dy : ℝ)
    (r : EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam)))
    (dHat φHat : Fin l' → ℝ) (gHat : Fin l' → ℂ) :
    dompResidual design lam F Dy r dHat φHat gHat =
      r - singleUEChannel design lam F Dy gHat dHat φHat := by
  rw [dompResidual_def, singleUEChannel_def]
@[simp, grind =] theorem dompResidual_zero (design : LensDesign) (lam F Dy : ℝ)
    (r : EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam)))
    (dHat φHat : Fin 0 → ℝ) (gHat : Fin 0 → ℂ) :
    dompResidual design lam F Dy r dHat φHat gHat = r := by
  rw [dompResidual_def, Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
/-- Squared Euclidean norm of `dompResidual` equals `mlResidualNormSq`. -/
theorem norm_dompResidual_sq_eq_mlResidualNormSq {l' : ℕ} (design : LensDesign) (lam F Dy : ℝ)
    (r : EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam)))
    (dHat φHat : Fin l' → ℝ) (gHat : Fin l' → ℂ) :
    ‖dompResidual design lam F Dy r dHat φHat gHat‖ ^ 2 =
      mlResidualNormSq design lam F Dy r dHat φHat gHat := by
  rw [dompResidual_eq_sub_singleUEChannel, mlResidualNormSq_def]

/-- Single-path correlation objective `S(d, φ, g) = 2 Re⟨r_r, g • a⟩ - ‖g • a‖²`. -/
def dompScore {Na : ℕ} (rr a : EuclideanSpace ℂ (Fin Na)) (g : ℂ) : ℝ :=
  2 * (inner ℂ rr (g • a)).re - ‖g • a‖ ^ 2
/-- Defining formula for `dompScore`. -/
theorem dompScore_def {Na : ℕ} (rr a : EuclideanSpace ℂ (Fin Na)) (g : ℂ) :
    dompScore rr a g = 2 * (inner ℂ rr (g • a)).re - ‖g • a‖ ^ 2 := by rfl
/-- Exact single-path residual power identity `‖r_r - g • a‖² = ‖r_r‖² - S(d, φ, g)`. -/
theorem norm_sub_smul_sq_eq_sub_dompScore {Na : ℕ} (rr a : EuclideanSpace ℂ (Fin Na)) (g : ℂ) :
    ‖rr - g • a‖ ^ 2 = ‖rr‖ ^ 2 - dompScore rr a g := by
  rw [@norm_sub_sq ℂ, dompScore_def]; simp only [RCLike.re_to_complex]; ring

/-- Closed-form optimal path gain `ĝ = ⟨a, r_r⟩ / ‖a‖² = (aᴴ r_r) / ‖a‖²`. -/
def dompOptimalGain {Na : ℕ} (rr a : EuclideanSpace ℂ (Fin Na)) : ℂ :=
  inner ℂ a rr / (‖a‖ ^ 2 : ℂ)
/-- Defining formula for `dompOptimalGain`. -/
theorem dompOptimalGain_def {Na : ℕ} (rr a : EuclideanSpace ℂ (Fin Na)) :
    dompOptimalGain rr a = inner ℂ a rr / (‖a‖ ^ 2 : ℂ) := by rfl

/-- Concentrated GLRT objective `|⟨a, r_r⟩|² / ‖a‖² = |aᴴ r_r|² / ‖a‖²`. -/
def dompConcentratedScore {Na : ℕ} (rr a : EuclideanSpace ℂ (Fin Na)) : ℝ :=
  ‖inner ℂ a rr‖ ^ 2 / ‖a‖ ^ 2
/-- Defining formula for `dompConcentratedScore`. -/
theorem dompConcentratedScore_def {Na : ℕ} (rr a : EuclideanSpace ℂ (Fin Na)) :
    dompConcentratedScore rr a = ‖inner ℂ a rr‖ ^ 2 / ‖a‖ ^ 2 := by rfl
/-- Nonnegativity of `dompConcentratedScore`. -/
theorem dompConcentratedScore_nonneg {Na : ℕ} (rr a : EuclideanSpace ℂ (Fin Na)) :
    0 ≤ dompConcentratedScore rr a := div_nonneg (sq_nonneg _) (sq_nonneg _)
/-- Cauchy–Schwarz upper bound `dompConcentratedScore rr a ≤ ‖rr‖²`. -/
theorem dompConcentratedScore_le_norm_sq {Na : ℕ} (rr a : EuclideanSpace ℂ (Fin Na)) :
    dompConcentratedScore rr a ≤ ‖rr‖ ^ 2 := by
  rw [dompConcentratedScore_def]; by_cases ha : a = 0
  · subst ha; simp
  · rw [div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr ha))]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm a rr) 2).trans_eq (by ring)

/-- Exact orthogonal completion of squares for `dompScore`:
`dompScore rr a g = dompConcentratedScore rr a - ‖a‖² ‖g - dompOptimalGain rr a‖²`. -/
theorem dompScore_eq_concentrated_sub {Na : ℕ} (rr a : EuclideanSpace ℂ (Fin Na)) (g : ℂ) :
    dompScore rr a g = dompConcentratedScore rr a - ‖a‖ ^ 2 * ‖g - dompOptimalGain rr a‖ ^ 2 := by
  by_cases ha : a = 0
  · subst ha; simp [dompScore_def, dompConcentratedScore_def]
  · set A : ℝ := ‖a‖ ^ 2
    have hA : 0 < A := sq_pos_of_pos (norm_pos_iff.mpr ha)
    set s : ℂ := inner ℂ a rr
    set gHat : ℂ := s / (A : ℂ)
    have hs : s = (A : ℂ) * gHat := by
      dsimp only [gHat]; rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hA.ne')]
    have hinner : (inner ℂ rr (g • a)).re = A * (g.re * gHat.re + g.im * gHat.im) := by
      rw [inner_smul_right, ← inner_conj_symm rr a]
      change (g * star s).re = _; rw [hs]; simp [Complex.mul_re]; ring
    have hnorm_ga : ‖g • a‖ ^ 2 = ‖g‖ ^ 2 * A := by rw [norm_smul, mul_pow]
    have hnorm_diff : ‖g - gHat‖ ^ 2 =
        ‖g‖ ^ 2 - 2 * (g.re * gHat.re + g.im * gHat.im) + ‖gHat‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
        Complex.normSq_apply, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring
    have hnorm_gHat : A * ‖gHat‖ ^ 2 = ‖s‖ ^ 2 / A := by
      dsimp only [gHat]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hA.le, div_pow]
      field_simp [hA.ne']
    rw [dompScore_def, dompConcentratedScore_def, dompOptimalGain_def,
      show (‖a‖ : ℂ) ^ 2 = (A : ℂ) by dsimp only [A]; push_cast; rfl]
    change 2 * (inner ℂ rr (g • a)).re - ‖g • a‖ ^ 2 = ‖s‖ ^ 2 / A - A * ‖g - gHat‖ ^ 2
    rw [hinner, hnorm_ga, hnorm_diff, ← hnorm_gHat]; ring

/-- Evaluating `dompScore` at `dompOptimalGain rr a` yields `dompConcentratedScore rr a`. -/
@[simp, grind =] theorem dompScore_dompOptimalGain_eq {Na : ℕ} (rr a : EuclideanSpace ℂ (Fin Na)) :
    dompScore rr a (dompOptimalGain rr a) = dompConcentratedScore rr a := by
  rw [dompScore_eq_concentrated_sub]; simp
/-- Global maximization of `dompScore rr a` at `dompOptimalGain rr a`. -/
theorem dompScore_le_dompOptimalGain {Na : ℕ} (rr a : EuclideanSpace ℂ (Fin Na)) (g : ℂ) :
    dompScore rr a g ≤ dompScore rr a (dompOptimalGain rr a) := by
  rw [dompScore_dompOptimalGain_eq, dompScore_eq_concentrated_sub]
  linarith [mul_nonneg (sq_nonneg ‖a‖) (sq_nonneg ‖g - dompOptimalGain rr a‖)]
/-- For `a ≠ 0`, `dompOptimalGain rr a` uniquely maximizes `dompScore rr a`. -/
theorem dompScore_eq_dompOptimalGain_iff {Na : ℕ} {rr a : EuclideanSpace ℂ (Fin Na)}
    (ha : a ≠ 0) (g : ℂ) :
    dompScore rr a g = dompScore rr a (dompOptimalGain rr a) ↔ g = dompOptimalGain rr a := by
  have hA : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  rw [dompScore_dompOptimalGain_eq, dompScore_eq_concentrated_sub, sub_eq_self, mul_eq_zero,
    or_iff_right hA, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]
/-- Residual norm squared at the optimal path gain equals `‖rr‖² - dompConcentratedScore rr a`. -/
theorem norm_sub_dompOptimalGain_smul_sq {Na : ℕ} (rr a : EuclideanSpace ℂ (Fin Na)) :
    ‖rr - dompOptimalGain rr a • a‖ ^ 2 = ‖rr‖ ^ 2 - dompConcentratedScore rr a := by
  rw [norm_sub_smul_sq_eq_sub_dompScore, dompScore_dompOptimalGain_eq]
/-- `dompOptimalGain rr a` minimizes `‖rr - g • a‖²` over all `g ∈ ℂ`. -/
theorem norm_sub_dompOptimalGain_smul_sq_le {Na : ℕ} (rr a : EuclideanSpace ℂ (Fin Na)) (g : ℂ) :
    ‖rr - dompOptimalGain rr a • a‖ ^ 2 ≤ ‖rr - g • a‖ ^ 2 := by
  rw [norm_sub_smul_sq_eq_sub_dompScore, norm_sub_smul_sq_eq_sub_dompScore]
  linarith [dompScore_le_dompOptimalGain rr a g]

/-- Existence of a discrete grid GLRT maximizer `(dStar, φStar) ∈ Sd × Sphi` maximizing
`dompConcentratedScore` over any nonempty finite grids `Sd` and `Sphi`. -/
theorem exists_dompGridMax (design : LensDesign) (lam F Dy : ℝ)
    (rr : EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam)))
    {Sd Sphi : Finset ℝ} (hd : Sd.Nonempty) (hphi : Sphi.Nonempty) :
    ∃ dStar ∈ Sd, ∃ φStar ∈ Sphi, ∀ d ∈ Sd, ∀ φ ∈ Sphi,
      dompConcentratedScore rr (arrayResponseVec design lam F Dy d φ) ≤
        dompConcentratedScore rr (arrayResponseVec design lam F Dy dStar φStar) := by
  obtain ⟨⟨dStar, φStar⟩, hmem, hmax⟩ := Finset.exists_max_image (Sd ×ˢ Sphi)
    (fun p : ℝ × ℝ ↦ dompConcentratedScore rr (arrayResponseVec design lam F Dy p.1 p.2))
    (hd.product hphi)
  rw [Finset.mem_product] at hmem
  exact ⟨dStar, hmem.1, φStar, hmem.2,
    fun d hd' φ hφ' ↦ hmax (d, φ) (Finset.mem_product.mpr ⟨hd', hφ'⟩)⟩

/-- Joint grid residual optimality: `(dStar, φStar)` paired with `dompOptimalGain` minimizes
`‖rr - g • a(d, φ)‖²` over all `(d, φ) ∈ Sd × Sphi` and all `g ∈ ℂ`. -/
theorem exists_dompGridMinResidual (design : LensDesign) (lam F Dy : ℝ)
    (rr : EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam)))
    {Sd Sphi : Finset ℝ} (hd : Sd.Nonempty) (hphi : Sphi.Nonempty) :
    ∃ dStar ∈ Sd, ∃ φStar ∈ Sphi,
      let gStar := dompOptimalGain rr (arrayResponseVec design lam F Dy dStar φStar)
      ∀ d ∈ Sd, ∀ φ ∈ Sphi, ∀ g : ℂ,
        ‖rr - gStar • arrayResponseVec design lam F Dy dStar φStar‖ ^ 2 ≤
          ‖rr - g • arrayResponseVec design lam F Dy d φ‖ ^ 2 := by
  obtain ⟨dStar, hdS, φStar, hφS, hmax⟩ := exists_dompGridMax design lam F Dy rr hd hphi
  refine ⟨dStar, hdS, φStar, hφS, fun d hd' φ hφ' g ↦ ?_⟩
  calc ‖rr - dompOptimalGain rr (arrayResponseVec design lam F Dy dStar φStar) •
          arrayResponseVec design lam F Dy dStar φStar‖ ^ 2
      = ‖rr‖ ^ 2 - dompConcentratedScore rr (arrayResponseVec design lam F Dy dStar φStar) :=
          norm_sub_dompOptimalGain_smul_sq _ _
    _ ≤ ‖rr‖ ^ 2 - dompConcentratedScore rr (arrayResponseVec design lam F Dy d φ) :=
          sub_le_sub_left (hmax d hd' φ hφ') _
    _ = ‖rr - dompOptimalGain rr (arrayResponseVec design lam F Dy d φ) •
          arrayResponseVec design lam F Dy d φ‖ ^ 2 := (norm_sub_dompOptimalGain_smul_sq _ _).symm
    _ ≤ ‖rr - g • arrayResponseVec design lam F Dy d φ‖ ^ 2 :=
          norm_sub_dompOptimalGain_smul_sq_le _ _ g

/-! ### 4. NOMP Newton Refinement, Derivative Identities, and Erratum 4 -/

private lemma re_inner_self_eq_norm_sq {Na : ℕ} (v : EuclideanSpace ℂ (Fin Na)) :
    (inner ℂ v v).re = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Complex.re_sum,
    EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Complex.sq_norm, Complex.normSq_apply]; simp [Pi.star_apply, Complex.mul_re]
private lemma hasDerivAt_coord_of_euclideanSpace {Na : ℕ}
    {u : ℝ → EuclideanSpace ℂ (Fin Na)} {u' : EuclideanSpace ℂ (Fin Na)} {x₀ : ℝ}
    (hu : HasDerivAt u u' x₀) (k : Fin Na) : HasDerivAt (fun x ↦ u x k) (u' k) x₀ :=
  ((ContinuousLinearMap.proj (R := ℝ) k).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin Na ↦ ℂ)).toContinuousLinearMap).hasFDerivAt
    |>.comp_hasDerivAt x₀ hu
private lemma hasDerivAt_re_inner {Na : ℕ} {u v : ℝ → EuclideanSpace ℂ (Fin Na)}
    {u' v' : EuclideanSpace ℂ (Fin Na)} {x₀ : ℝ}
    (hu : HasDerivAt u u' x₀) (hv : HasDerivAt v v' x₀) :
    HasDerivAt (fun x ↦ (inner ℂ (u x) (v x)).re)
      ((inner ℂ u' (v x₀)).re + (inner ℂ (u x₀) v').re) x₀ := by
  let f : Fin Na → ℝ → ℝ := fun k x ↦ (u x k).re * (v x k).re + (u x k).im * (v x k).im
  let f' : Fin Na → ℝ := fun k ↦
    ((u' k).re * (v x₀ k).re + (u x₀ k).re * (v' k).re) +
      ((u' k).im * (v x₀ k).im + (u x₀ k).im * (v' k).im)
  have heq : (fun x ↦ (inner ℂ (u x) (v x)).re) = fun x ↦ ∑ k : Fin Na, f k x := by
    ext x; rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Complex.re_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      dsimp only [f]; simp [Pi.star_apply, Complex.mul_re]; ring
  have hval : (inner ℂ u' (v x₀)).re + (inner ℂ (u x₀) v').re = ∑ k : Fin Na, f' k := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, dotProduct, Complex.re_sum, Complex.re_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by
      dsimp only [f']; simp [Pi.star_apply, Complex.mul_re]; ring
  have hterm : ∀ k : Fin Na, HasDerivAt (f k) (f' k) x₀ := fun k ↦ by
    have huk := hasDerivAt_coord_of_euclideanSpace hu k
    have hvk := hasDerivAt_coord_of_euclideanSpace hv k
    exact ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt x₀ huk).mul
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x₀ hvk)).add
      ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt x₀ huk).mul
        (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x₀ hvk))
  have hsum : ∀ s : Finset (Fin Na),
      HasDerivAt (fun x ↦ ∑ k ∈ s, f k x) (∑ k ∈ s, f' k) x₀ := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using hasDerivAt_const x₀ (0 : ℝ)
    | insert k s hk ih =>
      have hins : (fun x ↦ ∑ j ∈ insert k s, f j x) = fun x ↦ f k x + ∑ j ∈ s, f j x :=
        funext fun x ↦ Finset.sum_insert hk
      rw [hins, Finset.sum_insert hk]; exact (hterm k).add ih
  rw [heq, hval]; exact hsum Finset.univ
private lemma hasDerivAt_smul_euclideanSpace {Na : ℕ} (g : ℂ)
    {u : ℝ → EuclideanSpace ℂ (Fin Na)} {u' : EuclideanSpace ℂ (Fin Na)} {x₀ : ℝ}
    (hu : HasDerivAt u u' x₀) : HasDerivAt (fun x ↦ g • u x) (g • u') x₀ := by
  let L : EuclideanSpace ℂ (Fin Na) →L[ℝ] EuclideanSpace ℂ (Fin Na) :=
    { toLinearMap :=
        { toFun := fun v ↦ g • v
          map_add' := fun x y ↦ smul_add g x y
          map_smul' := fun r x ↦ smul_comm g r x }
      cont := continuous_id.const_smul g }
  exact L.hasFDerivAt.comp_hasDerivAt x₀ hu

/-- Unscaled first-order partial-derivative expression `Re⟨r_r - g • a, g • ∂_x a⟩` omitting the
leading factor of `2`. -/
def paperNewtonGradFormula {Na : ℕ} (rr a da_dx : EuclideanSpace ℂ (Fin Na)) (g : ℂ) : ℝ :=
  (inner ℂ (rr - g • a) (g • da_dx)).re
/-- Defining formula for `paperNewtonGradFormula`. -/
theorem paperNewtonGradFormula_def {Na : ℕ} (rr a da_dx : EuclideanSpace ℂ (Fin Na)) (g : ℂ) :
    paperNewtonGradFormula rr a da_dx g = (inner ℂ (rr - g • a) (g • da_dx)).re := by rfl
/-- Unscaled second-order partial-derivative expression
`Re⟨r_r - g • a, g • ∂²_{xy} a⟩ - ‖g‖² Re⟨∂_x a, ∂_y a⟩` omitting the leading factor of `2`. -/
def paperNewtonHessFormula {Na : ℕ}
    (rr a da_dx da_dy d2a_dxdy : EuclideanSpace ℂ (Fin Na)) (g : ℂ) : ℝ :=
  (inner ℂ (rr - g • a) (g • d2a_dxdy)).re - ‖g‖ ^ 2 * (inner ℂ da_dx da_dy).re
/-- Defining formula for `paperNewtonHessFormula`. -/
theorem paperNewtonHessFormula_def {Na : ℕ}
    (rr a da_dx da_dy d2a_dxdy : EuclideanSpace ℂ (Fin Na)) (g : ℂ) :
    paperNewtonHessFormula rr a da_dx da_dy d2a_dxdy g =
      (inner ℂ (rr - g • a) (g • d2a_dxdy)).re - ‖g‖ ^ 2 * (inner ℂ da_dx da_dy).re := by rfl
/-- Exact first-order partial-derivative expression `2 Re⟨r_r - g • a, g • ∂_x a⟩` of
`dompScore`. -/
def trueNewtonGradFormula {Na : ℕ} (rr a da_dx : EuclideanSpace ℂ (Fin Na)) (g : ℂ) : ℝ :=
  2 * (inner ℂ (rr - g • a) (g • da_dx)).re
/-- Defining formula for `trueNewtonGradFormula`. -/
theorem trueNewtonGradFormula_def {Na : ℕ} (rr a da_dx : EuclideanSpace ℂ (Fin Na)) (g : ℂ) :
    trueNewtonGradFormula rr a da_dx g = 2 * (inner ℂ (rr - g • a) (g • da_dx)).re := by rfl
/-- `trueNewtonGradFormula` equals twice `paperNewtonGradFormula`. -/
theorem trueNewtonGradFormula_eq_two_mul_paper {Na : ℕ}
    (rr a da_dx : EuclideanSpace ℂ (Fin Na)) (g : ℂ) :
    trueNewtonGradFormula rr a da_dx g = 2 * paperNewtonGradFormula rr a da_dx g := by rfl
/-- Exact second-order partial-derivative expression
`2 (Re⟨r_r - g • a, g • ∂²_{xy} a⟩ - ‖g‖² Re⟨∂_x a, ∂_y a⟩)` of `dompScore`. -/
def trueNewtonHessFormula {Na : ℕ}
    (rr a da_dx da_dy d2a_dxdy : EuclideanSpace ℂ (Fin Na)) (g : ℂ) : ℝ :=
  2 * ((inner ℂ (rr - g • a) (g • d2a_dxdy)).re - ‖g‖ ^ 2 * (inner ℂ da_dx da_dy).re)
/-- Defining formula for `trueNewtonHessFormula`. -/
theorem trueNewtonHessFormula_def {Na : ℕ}
    (rr a da_dx da_dy d2a_dxdy : EuclideanSpace ℂ (Fin Na)) (g : ℂ) :
    trueNewtonHessFormula rr a da_dx da_dy d2a_dxdy g =
      2 * ((inner ℂ (rr - g • a) (g • d2a_dxdy)).re - ‖g‖ ^ 2 * (inner ℂ da_dx da_dy).re) := by
  rfl
/-- `trueNewtonHessFormula` equals twice `paperNewtonHessFormula`. -/
theorem trueNewtonHessFormula_eq_two_mul_paper {Na : ℕ}
    (rr a da_dx da_dy d2a_dxdy : EuclideanSpace ℂ (Fin Na)) (g : ℂ) :
    trueNewtonHessFormula rr a da_dx da_dy d2a_dxdy g =
      2 * paperNewtonHessFormula rr a da_dx da_dy d2a_dxdy g := by rfl

/-- Exact first-order differentiation of `x ↦ dompScore rr (a x) g`. -/
theorem hasDerivAt_dompScore {Na : ℕ} (rr : EuclideanSpace ℂ (Fin Na)) (g : ℂ)
    {a : ℝ → EuclideanSpace ℂ (Fin Na)} {da_dx : EuclideanSpace ℂ (Fin Na)} {x₀ : ℝ}
    (ha : HasDerivAt a da_dx x₀) :
    HasDerivAt (fun x ↦ dompScore rr (a x) g)
      (trueNewtonGradFormula rr (a x₀) da_dx g) x₀ := by
  have hga := hasDerivAt_smul_euclideanSpace g ha
  have h1 := (hasDerivAt_re_inner (hasDerivAt_const x₀ rr) hga).const_mul 2
  have h2 := hasDerivAt_re_inner hga hga
  have heq : (fun x ↦ dompScore rr (a x) g) =
      fun x ↦ 2 * (inner ℂ rr (g • a x)).re - (inner ℂ (g • a x) (g • a x)).re := by
    ext x; rw [dompScore_def, re_inner_self_eq_norm_sq]
  rw [heq]; refine (h1.sub h2).congr_deriv ?_
  have hsymm : (inner ℂ (g • da_dx) (g • a x₀)).re = (inner ℂ (g • a x₀) (g • da_dx)).re := by
    simpa using inner_re_symm (𝕜 := ℂ) (g • da_dx) (g • a x₀)
  rw [inner_zero_left, Complex.zero_re, zero_add, hsymm, trueNewtonGradFormula_def,
    inner_sub_left, Complex.sub_re]; ring

/-- Exact second-order differentiation of `y ↦ trueNewtonGradFormula rr (a y) (da_dx y) g`. -/
theorem hasDerivAt_dompScore_second {Na : ℕ} (rr : EuclideanSpace ℂ (Fin Na)) (g : ℂ)
    {a da_dx : ℝ → EuclideanSpace ℂ (Fin Na)}
    {da_dy d2a_dxdy : EuclideanSpace ℂ (Fin Na)} {y₀ : ℝ}
    (ha : HasDerivAt a da_dy y₀) (hda : HasDerivAt da_dx d2a_dxdy y₀) :
    HasDerivAt (fun y ↦ trueNewtonGradFormula rr (a y) (da_dx y) g)
      (trueNewtonHessFormula rr (a y₀) (da_dx y₀) da_dy d2a_dxdy g) y₀ := by
  have hu : HasDerivAt (fun y ↦ rr - g • a y) (-(g • da_dy)) y₀ :=
    (((hasDerivAt_const y₀ rr).sub (hasDerivAt_smul_euclideanSpace g ha)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (zero_sub _)
  have hv : HasDerivAt (fun y ↦ g • da_dx y) (g • d2a_dxdy) y₀ :=
    hasDerivAt_smul_euclideanSpace g hda
  have hre := (hasDerivAt_re_inner hu hv).const_mul 2
  rw [funext fun y ↦ trueNewtonGradFormula_def rr (a y) (da_dx y) g]
  refine hre.congr_deriv ?_
  have hterm : (inner ℂ (-(g • da_dy)) (g • da_dx y₀)).re =
      -‖g‖ ^ 2 * (inner ℂ (da_dx y₀) da_dy).re := by
    have hsymm : (inner ℂ da_dy (da_dx y₀)).re = (inner ℂ (da_dx y₀) da_dy).re := by
      simpa using inner_re_symm (𝕜 := ℂ) da_dy (da_dx y₀)
    rw [inner_neg_left, inner_smul_left, inner_smul_right, Complex.neg_re,
      show starRingEnd ℂ g * (g * inner ℂ da_dy (da_dx y₀)) =
        ((‖g‖ ^ 2 : ℝ) : ℂ) * inner ℂ da_dy (da_dx y₀) by
        rw [← mul_assoc, Complex.conj_mul']; push_cast; rfl,
      Complex.re_ofReal_mul, hsymm]; ring
  rw [hterm, trueNewtonHessFormula_def]; ring

/-- True two-coordinate gradient vector `[∂S / ∂d, ∂S / ∂φ]ᵀ` of `dompScore` on
`arrayResponseVec`. -/
def trueNewtonGradVec (design : LensDesign) (lam F Dy : ℝ)
    (rr : EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam))) (d φ : ℝ) (g : ℂ) : Fin 2 → ℝ :=
  ![trueNewtonGradFormula rr (arrayResponseVec design lam F Dy d φ)
      (arrayResponseFirstDerivVecD design lam F Dy d φ) g,
    trueNewtonGradFormula rr (arrayResponseVec design lam F Dy d φ)
      (arrayResponseFirstDerivVecPhi design lam F Dy d φ) g]
/-- Defining formula for `trueNewtonGradVec`. -/
theorem trueNewtonGradVec_def (design : LensDesign) (lam F Dy : ℝ)
    (rr : EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam))) (d φ : ℝ) (g : ℂ) :
    trueNewtonGradVec design lam F Dy rr d φ g =
      ![trueNewtonGradFormula rr (arrayResponseVec design lam F Dy d φ)
          (arrayResponseFirstDerivVecD design lam F Dy d φ) g,
        trueNewtonGradFormula rr (arrayResponseVec design lam F Dy d φ)
          (arrayResponseFirstDerivVecPhi design lam F Dy d φ) g] := by rfl
@[simp, grind =] theorem trueNewtonGradVec_zero (design : LensDesign) (lam F Dy : ℝ)
    (rr : EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam))) (d φ : ℝ) (g : ℂ) :
    trueNewtonGradVec design lam F Dy rr d φ g 0 =
      trueNewtonGradFormula rr (arrayResponseVec design lam F Dy d φ)
        (arrayResponseFirstDerivVecD design lam F Dy d φ) g := by rfl
@[simp, grind =] theorem trueNewtonGradVec_one (design : LensDesign) (lam F Dy : ℝ)
    (rr : EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam))) (d φ : ℝ) (g : ℂ) :
    trueNewtonGradVec design lam F Dy rr d φ g 1 =
      trueNewtonGradFormula rr (arrayResponseVec design lam F Dy d φ)
        (arrayResponseFirstDerivVecPhi design lam F Dy d φ) g := by rfl
/-- Unscaled two-coordinate gradient vector omitting the factor of `2` on `arrayResponseVec`. -/
def paperNewtonGradVec (design : LensDesign) (lam F Dy : ℝ)
    (rr : EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam))) (d φ : ℝ) (g : ℂ) : Fin 2 → ℝ :=
  ![paperNewtonGradFormula rr (arrayResponseVec design lam F Dy d φ)
      (arrayResponseFirstDerivVecD design lam F Dy d φ) g,
    paperNewtonGradFormula rr (arrayResponseVec design lam F Dy d φ)
      (arrayResponseFirstDerivVecPhi design lam F Dy d φ) g]
/-- Defining formula for `paperNewtonGradVec`. -/
theorem paperNewtonGradVec_def (design : LensDesign) (lam F Dy : ℝ)
    (rr : EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam))) (d φ : ℝ) (g : ℂ) :
    paperNewtonGradVec design lam F Dy rr d φ g =
      ![paperNewtonGradFormula rr (arrayResponseVec design lam F Dy d φ)
          (arrayResponseFirstDerivVecD design lam F Dy d φ) g,
        paperNewtonGradFormula rr (arrayResponseVec design lam F Dy d φ)
          (arrayResponseFirstDerivVecPhi design lam F Dy d φ) g] := by rfl
/-- `trueNewtonGradVec` equals `(2 : ℝ) • paperNewtonGradVec`. -/
theorem trueNewtonGradVec_eq_two_smul (design : LensDesign) (lam F Dy : ℝ)
    (rr : EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam))) (d φ : ℝ) (g : ℂ) :
    trueNewtonGradVec design lam F Dy rr d φ g =
      (2 : ℝ) • paperNewtonGradVec design lam F Dy rr d φ g := by ext i; fin_cases i <;> rfl

/-- True `2 × 2` Hessian matrix of `dompScore` on `arrayResponseVec`. -/
def trueNewtonHessMat (design : LensDesign) (lam F Dy : ℝ)
    (rr : EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam))) (d φ : ℝ) (g : ℂ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let a := arrayResponseVec design lam F Dy d φ
  let dad := arrayResponseFirstDerivVecD design lam F Dy d φ
  let dap := arrayResponseFirstDerivVecPhi design lam F Dy d φ
  Matrix.of
    ![![trueNewtonHessFormula rr a dad dad (arrayResponseSecondDerivVecDD design lam F Dy d φ) g,
        trueNewtonHessFormula rr a dad dap
          (arrayResponseSecondDerivVecDPhi design lam F Dy d φ) g],
      ![trueNewtonHessFormula rr a dap dad
          (arrayResponseSecondDerivVecPhiD design lam F Dy d φ) g,
        trueNewtonHessFormula rr a dap dap
          (arrayResponseSecondDerivVecPhiPhi design lam F Dy d φ) g] ]
/-- Defining formula for `trueNewtonHessMat`. -/
theorem trueNewtonHessMat_def (design : LensDesign) (lam F Dy : ℝ)
    (rr : EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam))) (d φ : ℝ) (g : ℂ) :
    trueNewtonHessMat design lam F Dy rr d φ g =
      let a := arrayResponseVec design lam F Dy d φ
      let dad := arrayResponseFirstDerivVecD design lam F Dy d φ
      let dap := arrayResponseFirstDerivVecPhi design lam F Dy d φ
      Matrix.of
        ![![trueNewtonHessFormula rr a dad dad
              (arrayResponseSecondDerivVecDD design lam F Dy d φ) g,
            trueNewtonHessFormula rr a dad dap
              (arrayResponseSecondDerivVecDPhi design lam F Dy d φ) g],
          ![trueNewtonHessFormula rr a dap dad
              (arrayResponseSecondDerivVecPhiD design lam F Dy d φ) g,
            trueNewtonHessFormula rr a dap dap
              (arrayResponseSecondDerivVecPhiPhi design lam F Dy d φ) g] ] := by rfl
/-- Symmetry `(trueNewtonHessMat ...)ᵀ = trueNewtonHessMat ...` of the Hessian matrix. -/
theorem trueNewtonHessMat_isSymm (design : LensDesign) (lam F Dy : ℝ)
    (rr : EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam))) (d φ : ℝ) (g : ℂ) :
    (trueNewtonHessMat design lam F Dy rr d φ g).IsSymm := by
  have hsymm : (inner ℂ (arrayResponseFirstDerivVecPhi design lam F Dy d φ)
      (arrayResponseFirstDerivVecD design lam F Dy d φ)).re =
    (inner ℂ (arrayResponseFirstDerivVecD design lam F Dy d φ)
      (arrayResponseFirstDerivVecPhi design lam F Dy d φ)).re := by
    simpa using inner_re_symm (𝕜 := ℂ) (arrayResponseFirstDerivVecPhi design lam F Dy d φ)
      (arrayResponseFirstDerivVecD design lam F Dy d φ)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.transpose_apply, trueNewtonHessMat_def, trueNewtonHessFormula_def,
      arrayResponseSecondDerivVecDPhi_eq_PhiD, hsymm]

/-- Unscaled `2 × 2` Hessian matrix omitting the factor of `2` on `arrayResponseVec`. -/
def paperNewtonHessMat (design : LensDesign) (lam F Dy : ℝ)
    (rr : EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam))) (d φ : ℝ) (g : ℂ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let a := arrayResponseVec design lam F Dy d φ
  let dad := arrayResponseFirstDerivVecD design lam F Dy d φ
  let dap := arrayResponseFirstDerivVecPhi design lam F Dy d φ
  Matrix.of
    ![![paperNewtonHessFormula rr a dad dad (arrayResponseSecondDerivVecDD design lam F Dy d φ) g,
        paperNewtonHessFormula rr a dad dap
          (arrayResponseSecondDerivVecDPhi design lam F Dy d φ) g],
      ![paperNewtonHessFormula rr a dap dad
          (arrayResponseSecondDerivVecPhiD design lam F Dy d φ) g,
        paperNewtonHessFormula rr a dap dap
          (arrayResponseSecondDerivVecPhiPhi design lam F Dy d φ) g] ]
/-- Defining formula for `paperNewtonHessMat`. -/
theorem paperNewtonHessMat_def (design : LensDesign) (lam F Dy : ℝ)
    (rr : EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam))) (d φ : ℝ) (g : ℂ) :
    paperNewtonHessMat design lam F Dy rr d φ g =
      let a := arrayResponseVec design lam F Dy d φ
      let dad := arrayResponseFirstDerivVecD design lam F Dy d φ
      let dap := arrayResponseFirstDerivVecPhi design lam F Dy d φ
      Matrix.of
        ![![paperNewtonHessFormula rr a dad dad
              (arrayResponseSecondDerivVecDD design lam F Dy d φ) g,
            paperNewtonHessFormula rr a dad dap
              (arrayResponseSecondDerivVecDPhi design lam F Dy d φ) g],
          ![paperNewtonHessFormula rr a dap dad
              (arrayResponseSecondDerivVecPhiD design lam F Dy d φ) g,
            paperNewtonHessFormula rr a dap dap
              (arrayResponseSecondDerivVecPhiPhi design lam F Dy d φ) g] ] := by rfl
/-- `trueNewtonHessMat` equals `(2 : ℝ) • paperNewtonHessMat`. -/
theorem trueNewtonHessMat_eq_two_smul (design : LensDesign) (lam F Dy : ℝ)
    (rr : EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam))) (d φ : ℝ) (g : ℂ) :
    trueNewtonHessMat design lam F Dy rr d φ g =
      (2 : ℝ) • paperNewtonHessMat design lam F Dy rr d φ g := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Exact `d`-partial derivative of `dompScore` on `arrayResponseVec` for `lam ≠ 0`, `d ≠ 0`. -/
theorem hasDerivAt_dompScore_arrayResponseVec_d (design : LensDesign) {lam : ℝ} (hlam : lam ≠ 0)
    (F Dy : ℝ) (rr : EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam)))
    {d : ℝ} (hd : d ≠ 0) (φ : ℝ) (g : ℂ) :
    HasDerivAt (fun d' : ℝ ↦ dompScore rr (arrayResponseVec design lam F Dy d' φ) g)
      (trueNewtonGradVec design lam F Dy rr d φ g 0) d :=
  hasDerivAt_dompScore rr g (hasDerivAt_arrayResponseVec_d_all design hlam F Dy hd φ)
/-- Evaluation of `deriv` with respect to `d` for `dompScore` on `arrayResponseVec`. -/
theorem deriv_dompScore_arrayResponseVec_d (design : LensDesign) {lam : ℝ} (hlam : lam ≠ 0)
    (F Dy : ℝ) (rr : EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam)))
    {d : ℝ} (hd : d ≠ 0) (φ : ℝ) (g : ℂ) :
    deriv (fun d' : ℝ ↦ dompScore rr (arrayResponseVec design lam F Dy d' φ) g) d =
      trueNewtonGradVec design lam F Dy rr d φ g 0 :=
  (hasDerivAt_dompScore_arrayResponseVec_d design hlam F Dy rr hd φ g).deriv
/-- Exact `φ`-partial derivative of `dompScore` on `arrayResponseVec`. -/
theorem hasDerivAt_dompScore_arrayResponseVec_phi (design : LensDesign) (lam F Dy : ℝ)
    (rr : EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam))) (d φ : ℝ) (g : ℂ) :
    HasDerivAt (fun φ' : ℝ ↦ dompScore rr (arrayResponseVec design lam F Dy d φ') g)
      (trueNewtonGradVec design lam F Dy rr d φ g 1) φ :=
  hasDerivAt_dompScore rr g (hasDerivAt_arrayResponseVec_phi_all design lam F Dy d φ)
/-- Evaluation of `deriv` with respect to `φ` for `dompScore` on `arrayResponseVec`. -/
theorem deriv_dompScore_arrayResponseVec_phi (design : LensDesign) (lam F Dy : ℝ)
    (rr : EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam))) (d φ : ℝ) (g : ℂ) :
    deriv (fun φ' : ℝ ↦ dompScore rr (arrayResponseVec design lam F Dy d φ') g) φ =
      trueNewtonGradVec design lam F Dy rr d φ g 1 :=
  (hasDerivAt_dompScore_arrayResponseVec_phi design lam F Dy rr d φ g).deriv

/-- Exact second partial derivative `∂²S / ∂d²` of `dompScore` on `arrayResponseVec`. -/
theorem hasDerivAt_deriv_dompScore_arrayResponseVec_dd (design : LensDesign)
    {lam : ℝ} (hlam : lam ≠ 0) (F Dy : ℝ)
    (rr : EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam)))
    {d : ℝ} (hd : d ≠ 0) (φ : ℝ) (g : ℂ) :
    HasDerivAt
      (fun d' : ℝ ↦ deriv (fun u : ℝ ↦ dompScore rr (arrayResponseVec design lam F Dy u φ) g) d')
      (trueNewtonHessMat design lam F Dy rr d φ g 0 0) d := by
  have hev : (fun d' : ℝ ↦
      deriv (fun u : ℝ ↦ dompScore rr (arrayResponseVec design lam F Dy u φ) g) d') =ᶠ[𝓝 d]
      fun d' : ℝ ↦ trueNewtonGradVec design lam F Dy rr d' φ g 0 := by
    filter_upwards [isOpen_ne.mem_nhds hd] with d' hd'
    exact deriv_dompScore_arrayResponseVec_d design hlam F Dy rr hd' φ g
  exact (hasDerivAt_dompScore_second rr g
    (hasDerivAt_arrayResponseVec_d_all design hlam F Dy hd φ)
    (hasDerivAt_arrayResponseFirstDerivVecD_d design hlam F Dy hd φ)).congr_of_eventuallyEq hev
/-- Exact mixed second partial derivative `∂/∂φ (∂S / ∂d)` on `arrayResponseVec`. -/
theorem hasDerivAt_deriv_dompScore_arrayResponseVec_dphi (design : LensDesign)
    {lam : ℝ} (hlam : lam ≠ 0) (F Dy : ℝ)
    (rr : EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam)))
    {d : ℝ} (hd : d ≠ 0) (φ : ℝ) (g : ℂ) :
    HasDerivAt
      (fun φ' : ℝ ↦ deriv (fun u : ℝ ↦ dompScore rr (arrayResponseVec design lam F Dy u φ') g) d)
      (trueNewtonHessMat design lam F Dy rr d φ g 0 1) φ := by
  rw [funext fun φ' ↦ deriv_dompScore_arrayResponseVec_d design hlam F Dy rr hd φ' g]
  exact hasDerivAt_dompScore_second rr g
    (hasDerivAt_arrayResponseVec_phi_all design lam F Dy d φ)
    (hasDerivAt_arrayResponseFirstDerivVecD_phi design lam F Dy d φ)
/-- Exact mixed second partial derivative `∂/∂d (∂S / ∂φ)` on `arrayResponseVec`. -/
theorem hasDerivAt_deriv_dompScore_arrayResponseVec_phid (design : LensDesign)
    {lam : ℝ} (hlam : lam ≠ 0) (F Dy : ℝ)
    (rr : EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam)))
    {d : ℝ} (hd : d ≠ 0) (φ : ℝ) (g : ℂ) :
    HasDerivAt
      (fun d' : ℝ ↦ deriv (fun ψ : ℝ ↦ dompScore rr (arrayResponseVec design lam F Dy d' ψ) g) φ)
      (trueNewtonHessMat design lam F Dy rr d φ g 1 0) d := by
  rw [funext fun d' ↦ deriv_dompScore_arrayResponseVec_phi design lam F Dy rr d' φ g]
  exact hasDerivAt_dompScore_second rr g
    (hasDerivAt_arrayResponseVec_d_all design hlam F Dy hd φ)
    (hasDerivAt_arrayResponseFirstDerivVecPhi_d design hlam F Dy hd φ)
/-- Exact second partial derivative `∂²S / ∂φ²` of `dompScore` on `arrayResponseVec`. -/
theorem hasDerivAt_deriv_dompScore_arrayResponseVec_phiphi (design : LensDesign) (lam F Dy : ℝ)
    (rr : EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam))) (d φ : ℝ) (g : ℂ) :
    HasDerivAt
      (fun φ' : ℝ ↦ deriv (fun ψ : ℝ ↦ dompScore rr (arrayResponseVec design lam F Dy d ψ) g) φ')
      (trueNewtonHessMat design lam F Dy rr d φ g 1 1) φ := by
  rw [funext fun φ' ↦ deriv_dompScore_arrayResponseVec_phi design lam F Dy rr d φ' g]
  exact hasDerivAt_dompScore_second rr g
    (hasDerivAt_arrayResponseVec_phi_all design lam F Dy d φ)
    (hasDerivAt_arrayResponseFirstDerivVecPhi_phi design lam F Dy d φ)

/-- Strict positivity of the imaginary part of `∂_d a_0(d, 0)` whenever `0 < lam`, `0 < Dy`,
`d ≠ 0`, and `|α_0| (Dy / 2)² < π / 2`. -/
theorem arrayResponseFirstDerivEntryD_zero_im_pos (design : LensDesign) {lam F Dy d : ℝ}
    (hlam : 0 < lam) (hDy : 0 < Dy) (hd : d ≠ 0)
    (hα : |alphaParamOfSin design lam F 0 d 0| * (Dy / 2) ^ 2 < Real.pi / 2) :
    0 < (arrayResponseFirstDerivEntryD design lam F Dy d 0 0).im := by
  rw [arrayResponseFirstDerivEntryD_def, discreteSinTheta_def, Int.cast_zero, zero_div,
    betaParamOfSin_def, Real.sin_zero, sub_self, zero_div, mul_zero]
  set α := alphaParamOfSin design lam F 0 d 0
  set c := Real.pi / (lam * d ^ 2)
  have hc : 0 < c := div_pos Real.pi_pos (mul_pos hlam (sq_pos_of_ne_zero hd))
  have hint_cont : Continuous fun y : ℝ ↦ Complex.I * ((c * y ^ 2 : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((α * y ^ 2 : ℝ) : ℂ)) := by fun_prop
  have heq : (∫ y in (-Dy / 2)..(Dy / 2),
      Complex.I * ((Real.pi * Real.cos 0 ^ 2 / (lam * d ^ 2) * y ^ 2 : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((α * y ^ 2 - 0 * y : ℝ) : ℂ))).im =
      ∫ y in (-Dy / 2)..(Dy / 2), c * y ^ 2 * Real.cos (α * y ^ 2) := by
    have hcongr : (∫ y in (-Dy / 2)..(Dy / 2),
        Complex.I * ((Real.pi * Real.cos 0 ^ 2 / (lam * d ^ 2) * y ^ 2 : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((α * y ^ 2 - 0 * y : ℝ) : ℂ))) =
        ∫ y in (-Dy / 2)..(Dy / 2),
          Complex.I * ((c * y ^ 2 : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((α * y ^ 2 : ℝ) : ℂ)) :=
      intervalIntegral.integral_congr fun y _ ↦ by
        rw [Real.cos_zero, one_pow, mul_one, zero_mul, sub_zero]
    rw [hcongr, ← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm
      (hint_cont.intervalIntegrable (-Dy / 2) (Dy / 2))]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    simp only [Complex.imCLM_apply]
    rw [show Complex.I * ((α * y ^ 2 : ℝ) : ℂ) = ((α * y ^ 2 : ℝ) : ℂ) * Complex.I by ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_im, Complex.mul_re, Complex.add_im, Complex.add_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  rw [heq]
  have hcos_pos : ∀ y ∈ Set.Icc (-Dy / 2) (Dy / 2), 0 < Real.cos (α * y ^ 2) := fun y hy ↦ by
    have hy_sq : y ^ 2 ≤ (Dy / 2) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg y) (abs_le.mpr ⟨by linarith [hy.1], hy.2⟩) 2
    have harg : |α * y ^ 2| < Real.pi / 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg y)]
      exact (mul_le_mul_of_nonneg_left hy_sq (abs_nonneg α)).trans_lt hα
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp harg).1], (abs_lt.mp harg).2⟩
  exact intervalIntegral.integral_pos (by linarith) (by fun_prop)
    (fun y hy ↦ mul_nonneg (mul_nonneg hc.le (sq_nonneg y)) (hcos_pos y ⟨hy.1.le, hy.2⟩).le)
    ⟨Dy / 4, ⟨by linarith, by linarith⟩, mul_pos (mul_pos hc (sq_pos_of_pos (by positivity)))
      (hcos_pos (Dy / 4) ⟨by linarith, by linarith⟩)⟩

/-- At physical ExLens parameters (`design = .design1`, `lam = 1`, `F = 5`, `Dy = 1`, `d = 5`,
`φ = 0`), the distance derivative vector `arrayResponseFirstDerivVecD` is nonzero. -/
theorem arrayResponseFirstDerivVecD_design1_ne_zero :
    arrayResponseFirstDerivVecD .design1 1 5 1 5 0 ≠ 0 := by
  have hN : discreteN 1 1 = 1 := by rw [discreteN_def, div_self one_ne_zero, Nat.floor_one]
  let k₀ : Fin (discreteNumAntennas 1 1) := ⟨1, by rw [discreteNumAntennas_def, hN]; omega⟩
  have hk₀ : centeredAntennaIndex 1 1 k₀ = 0 := by rw [centeredAntennaIndex_def, hN]; rfl
  have hα_lt : |alphaParamOfSin .design1 1 5 0 5 0| * (1 / 2 : ℝ) ^ 2 < Real.pi / 2 := by
    rw [alphaParamOfSin_def, lensCurvatureParam_design1, Real.cos_zero,
      show Real.pi * 0 ^ 2 / (1 * 5) - Real.pi * 1 ^ 2 / (1 * 5) + Real.pi * 0 / 1 =
        -(Real.pi / 5) by ring,
      abs_neg, abs_of_pos (div_pos Real.pi_pos (by norm_num))]
    linarith [Real.pi_pos]
  have him_pos := arrayResponseFirstDerivEntryD_zero_im_pos .design1 zero_lt_one zero_lt_one
    (by norm_num : (5 : ℝ) ≠ 0) hα_lt
  intro hzero
  have hentry : arrayResponseFirstDerivEntryD .design1 1 5 1 5 0 0 = 0 := by
    simpa [arrayResponseFirstDerivVecD_apply, hk₀] using
      congrArg (fun v : EuclideanSpace ℂ (Fin (discreteNumAntennas 1 1)) ↦ v k₀) hzero
  rw [hentry, Complex.zero_im] at him_pos; exact lt_irrefl 0 him_pos

/-- Concrete physical ExLens counterexample showing that `paperNewtonGradFormula` differs from the
true partial derivative `∂S / ∂d` at `design = .design1`, `lam = 1`, `F = 5`, `Dy = 1`, `d = 5`,
`φ = 0`, `g = 1`. -/
theorem paperNewtonGradFormula_ne_deriv :
    let a := arrayResponseVec .design1 1 5 1 5 0
    let dad := arrayResponseFirstDerivVecD .design1 1 5 1 5 0
    let rr := (1 : ℂ) • a + dad
    paperNewtonGradFormula rr a dad 1 ≠
      deriv (fun d' : ℝ ↦ dompScore rr (arrayResponseVec .design1 1 5 1 d' 0) 1) 5 := by
  intro a dad rr
  have hnorm : 0 < ‖dad‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr
    arrayResponseFirstDerivVecD_design1_ne_zero)
  rw [deriv_dompScore_arrayResponseVec_d .design1 one_ne_zero 5 1 rr (by norm_num) 0 1,
    trueNewtonGradVec_zero, trueNewtonGradFormula_eq_two_mul_paper]
  have hp : paperNewtonGradFormula rr a dad 1 = ‖dad‖ ^ 2 := by
    rw [paperNewtonGradFormula_def, show rr - (1 : ℂ) • a = dad by dsimp only [rr]; abel,
      one_smul, re_inner_self_eq_norm_sq]
  rw [hp]; linarith

/-- Intended-domain existential witness for the factor-of-2 discrepancy in `paperNewtonGradFormula`
with strictly positive physical parameters and `φ ∈ (-π / 2, π / 2)`. -/
theorem exists_exLens_paperNewtonGradFormula_ne_deriv :
    ∃ (design : LensDesign) (lam F Dy d φ : ℝ) (g : ℂ)
      (rr : EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam))),
      0 < lam ∧ 0 < F ∧ 0 < Dy ∧ 0 < d ∧ φ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) ∧ g ≠ 0 ∧
      paperNewtonGradFormula rr (arrayResponseVec design lam F Dy d φ)
        (arrayResponseFirstDerivVecD design lam F Dy d φ) g ≠
        deriv (fun d' : ℝ ↦ dompScore rr (arrayResponseVec design lam F Dy d' φ) g) d :=
  ⟨.design1, 1, 5, 1, 5, 0, 1,
    (1 : ℂ) • arrayResponseVec .design1 1 5 1 5 0 +
      arrayResponseFirstDerivVecD .design1 1 5 1 5 0,
    zero_lt_one, by norm_num, zero_lt_one, by norm_num,
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, one_ne_zero,
    paperNewtonGradFormula_ne_deriv⟩

/-- Concrete physical ExLens counterexample showing that `paperNewtonHessFormula` differs from the
true second partial derivative `∂²S / ∂d²` at `design = .design1`, `lam = 1`, `F = 5`, `Dy = 1`,
`d = 5`, `φ = 0`, `g = 1`. -/
theorem paperNewtonHessFormula_ne_second_deriv :
    let a := arrayResponseVec .design1 1 5 1 5 0
    let dad := arrayResponseFirstDerivVecD .design1 1 5 1 5 0
    let d2ad := arrayResponseSecondDerivVecDD .design1 1 5 1 5 0
    let rr := (1 : ℂ) • a
    paperNewtonHessFormula rr a dad dad d2ad 1 ≠
      deriv (fun d' : ℝ ↦
        deriv (fun u : ℝ ↦ dompScore rr (arrayResponseVec .design1 1 5 1 u 0) 1) d') 5 := by
  intro a dad d2ad rr
  have hnorm : 0 < ‖dad‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr
    arrayResponseFirstDerivVecD_design1_ne_zero)
  rw [(hasDerivAt_deriv_dompScore_arrayResponseVec_dd .design1 one_ne_zero 5 1 rr
      (by norm_num) 0 1).deriv]
  change paperNewtonHessFormula rr a dad dad d2ad 1 ≠
    trueNewtonHessFormula rr a dad dad d2ad 1
  rw [trueNewtonHessFormula_eq_two_mul_paper]
  have hp : paperNewtonHessFormula rr a dad dad d2ad 1 = -‖dad‖ ^ 2 := by
    rw [paperNewtonHessFormula_def, show rr - (1 : ℂ) • a = 0 by dsimp only [rr]; exact sub_self _,
      inner_zero_left, Complex.zero_re, norm_one, one_pow, one_mul, re_inner_self_eq_norm_sq,
      zero_sub]
  rw [hp]; linarith

/-- Intended-domain existential witness for the factor-of-2 discrepancy in `paperNewtonHessFormula`
with strictly positive physical parameters and `φ ∈ (-π / 2, π / 2)`. -/
theorem exists_exLens_paperNewtonHessFormula_ne_second_deriv :
    ∃ (design : LensDesign) (lam F Dy d φ : ℝ) (g : ℂ)
      (rr : EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam))),
      0 < lam ∧ 0 < F ∧ 0 < Dy ∧ 0 < d ∧ φ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) ∧ g ≠ 0 ∧
      paperNewtonHessFormula rr (arrayResponseVec design lam F Dy d φ)
        (arrayResponseFirstDerivVecD design lam F Dy d φ)
        (arrayResponseFirstDerivVecD design lam F Dy d φ)
        (arrayResponseSecondDerivVecDD design lam F Dy d φ) g ≠
        deriv (fun d' : ℝ ↦
          deriv (fun u : ℝ ↦ dompScore rr (arrayResponseVec design lam F Dy u φ) g) d') d :=
  ⟨.design1, 1, 5, 1, 5, 0, 1, (1 : ℂ) • arrayResponseVec .design1 1 5 1 5 0,
    zero_lt_one, by norm_num, zero_lt_one, by norm_num,
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, one_ne_zero,
    paperNewtonHessFormula_ne_second_deriv⟩

/-- Two-dimensional Newton refinement step `[d̂, φ̂]ᵀ - H⁻¹ grad`. -/
def newtonRefineStep (dHat φHat : ℝ) (H : Matrix (Fin 2) (Fin 2) ℝ) (grad : Fin 2 → ℝ) :
    Fin 2 → ℝ := ![dHat, φHat] - H⁻¹.mulVec grad
/-- Defining formula for `newtonRefineStep`. -/
theorem newtonRefineStep_def (dHat φHat : ℝ) (H : Matrix (Fin 2) (Fin 2) ℝ) (grad : Fin 2 → ℝ) :
    newtonRefineStep dHat φHat H grad = ![dHat, φHat] - H⁻¹.mulVec grad := by rfl
@[simp, grind =] theorem newtonRefineStep_zero (dHat φHat : ℝ) (H : Matrix (Fin 2) (Fin 2) ℝ)
    (grad : Fin 2 → ℝ) : newtonRefineStep dHat φHat H grad 0 = dHat - (H⁻¹.mulVec grad) 0 := by rfl
@[simp, grind =] theorem newtonRefineStep_one (dHat φHat : ℝ) (H : Matrix (Fin 2) (Fin 2) ℝ)
    (grad : Fin 2 → ℝ) : newtonRefineStep dHat φHat H grad 1 = φHat - (H⁻¹.mulVec grad) 1 := by rfl

/-- Scale invariance of `newtonRefineStep` under any nonzero real scalar `c ≠ 0` (for both
invertible and singular `H`). -/
theorem newtonRefineStep_smul (dHat φHat : ℝ) {c : ℝ} (hc : c ≠ 0)
    (H : Matrix (Fin 2) (Fin 2) ℝ) (grad : Fin 2 → ℝ) :
    newtonRefineStep dHat φHat (c • H) (c • grad) = newtonRefineStep dHat φHat H grad := by
  rw [newtonRefineStep_def, newtonRefineStep_def]; congr 1
  by_cases hdet : H.det = 0
  · have hcdet : (c • H).det = 0 := by simp [hdet]
    rw [Matrix.inv_def, Matrix.inv_def, hdet, hcdet]; simp
  · have hinv : (c • H)⁻¹ = c⁻¹ • H⁻¹ := Matrix.inv_eq_right_inv (by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
        Matrix.mul_nonsing_inv _ (IsUnit.mk0 H.det hdet)])
    rw [hinv, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- Scaling both `H` and `grad` by `2` leaves `newtonRefineStep` unchanged. -/
@[simp, grind =] theorem newtonRefineStep_two_smul (dHat φHat : ℝ) (H : Matrix (Fin 2) (Fin 2) ℝ)
    (grad : Fin 2 → ℝ) :
    newtonRefineStep dHat φHat ((2 : ℝ) • H) ((2 : ℝ) • grad) =
      newtonRefineStep dHat φHat H grad :=
  newtonRefineStep_smul dHat φHat two_ne_zero H grad

/-- Exact cancellation of the missing factor of `2`: the Newton step from `trueNewtonHessMat` and
`trueNewtonGradVec` equals the Newton step from `paperNewtonHessMat` and `paperNewtonGradVec`. -/
theorem newtonRefineStep_true_eq_paper (design : LensDesign) (lam F Dy : ℝ)
    (rr : EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam))) (dHat φHat : ℝ) (gHat : ℂ) :
    newtonRefineStep dHat φHat (trueNewtonHessMat design lam F Dy rr dHat φHat gHat)
        (trueNewtonGradVec design lam F Dy rr dHat φHat gHat) =
      newtonRefineStep dHat φHat (paperNewtonHessMat design lam F Dy rr dHat φHat gHat)
        (paperNewtonGradVec design lam F Dy rr dHat φHat gHat) := by
  rw [trueNewtonHessMat_eq_two_smul, trueNewtonGradVec_eq_two_smul, newtonRefineStep_two_smul]

/-- Post-Newton complex path gain re-update `ĝ̂ = (a(d̂̂, φ̂̂)ᴴ r_r) / ‖a(d̂̂, φ̂̂)‖²`. -/
def nompOptimalGain (design : LensDesign) (lam F Dy : ℝ)
    (rr : EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam))) (dNew φNew : ℝ) : ℂ :=
  dompOptimalGain rr (arrayResponseVec design lam F Dy dNew φNew)
/-- Defining formula for `nompOptimalGain`. -/
theorem nompOptimalGain_def (design : LensDesign) (lam F Dy : ℝ)
    (rr : EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam))) (dNew φNew : ℝ) :
    nompOptimalGain design lam F Dy rr dNew φNew =
      dompOptimalGain rr (arrayResponseVec design lam F Dy dNew φNew) := by rfl

/-- Gain re-update optimality: `nompOptimalGain` minimizes `‖rr - g • a(dNew, φNew)‖²` over `g`. -/
theorem nompOptimalGain_residual_le (design : LensDesign) (lam F Dy : ℝ)
    (rr : EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam))) (dNew φNew : ℝ) (g : ℂ) :
    ‖rr - nompOptimalGain design lam F Dy rr dNew φNew •
        arrayResponseVec design lam F Dy dNew φNew‖ ^ 2 ≤
      ‖rr - g • arrayResponseVec design lam F Dy dNew φNew‖ ^ 2 :=
  norm_sub_dompOptimalGain_smul_sq_le rr (arrayResponseVec design lam F Dy dNew φNew) g

/-- NOMP refinement acceptance condition requiring strict decrease in residual power. -/
def nompAccept (design : LensDesign) (lam F Dy : ℝ)
    (rr : EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam)))
    (dOld φOld : ℝ) (gOld : ℂ) (dNew φNew : ℝ) : Prop :=
  ‖rr - nompOptimalGain design lam F Dy rr dNew φNew •
      arrayResponseVec design lam F Dy dNew φNew‖ ^ 2 <
    ‖rr - gOld • arrayResponseVec design lam F Dy dOld φOld‖ ^ 2
/-- Defining formula for `nompAccept`. -/
theorem nompAccept_def (design : LensDesign) (lam F Dy : ℝ)
    (rr : EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam)))
    (dOld φOld : ℝ) (gOld : ℂ) (dNew φNew : ℝ) :
    nompAccept design lam F Dy rr dOld φOld gOld dNew φNew ↔
      ‖rr - nompOptimalGain design lam F Dy rr dNew φNew •
          arrayResponseVec design lam F Dy dNew φNew‖ ^ 2 <
        ‖rr - gOld • arrayResponseVec design lam F Dy dOld φOld‖ ^ 2 := Iff.rfl

/-- Score characterization of `nompAccept` via `dompScore` and `dompConcentratedScore`. -/
theorem nompAccept_iff_dompScore_lt (design : LensDesign) (lam F Dy : ℝ)
    (rr : EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam)))
    (dOld φOld : ℝ) (gOld : ℂ) (dNew φNew : ℝ) :
    nompAccept design lam F Dy rr dOld φOld gOld dNew φNew ↔
      dompScore rr (arrayResponseVec design lam F Dy dOld φOld) gOld <
        dompConcentratedScore rr (arrayResponseVec design lam F Dy dNew φNew) := by
  rw [nompAccept_def, nompOptimalGain_def, norm_sub_dompOptimalGain_smul_sq,
    norm_sub_smul_sq_eq_sub_dompScore]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Accepted-or-retained NOMP parameter triple `(d, φ, g)` enforcing strict residual decrease. -/
def nompRefineOrKeep (design : LensDesign) (lam F Dy : ℝ)
    (rr : EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam)))
    (dOld φOld : ℝ) (gOld : ℂ) (dNew φNew : ℝ) : ℝ × ℝ × ℂ :=
  if ‖rr - nompOptimalGain design lam F Dy rr dNew φNew •
      arrayResponseVec design lam F Dy dNew φNew‖ ^ 2 <
    ‖rr - gOld • arrayResponseVec design lam F Dy dOld φOld‖ ^ 2 then
    (dNew, φNew, nompOptimalGain design lam F Dy rr dNew φNew)
  else (dOld, φOld, gOld)
/-- Defining formula for `nompRefineOrKeep`. -/
theorem nompRefineOrKeep_def (design : LensDesign) (lam F Dy : ℝ)
    (rr : EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam)))
    (dOld φOld : ℝ) (gOld : ℂ) (dNew φNew : ℝ) :
    nompRefineOrKeep design lam F Dy rr dOld φOld gOld dNew φNew =
      if ‖rr - nompOptimalGain design lam F Dy rr dNew φNew •
          arrayResponseVec design lam F Dy dNew φNew‖ ^ 2 <
        ‖rr - gOld • arrayResponseVec design lam F Dy dOld φOld‖ ^ 2 then
        (dNew, φNew, nompOptimalGain design lam F Dy rr dNew φNew)
      else (dOld, φOld, gOld) := by rfl

/-- Evaluation of `nompRefineOrKeep` when `nompAccept` holds. -/
theorem nompRefineOrKeep_of_accept {design : LensDesign} {lam F Dy : ℝ}
    {rr : EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam))}
    {dOld φOld : ℝ} {gOld : ℂ} {dNew φNew : ℝ}
    (hacc : nompAccept design lam F Dy rr dOld φOld gOld dNew φNew) :
    nompRefineOrKeep design lam F Dy rr dOld φOld gOld dNew φNew =
      (dNew, φNew, nompOptimalGain design lam F Dy rr dNew φNew) :=
  ite_eq_left_iff.mpr fun hnot ↦ absurd hacc hnot

/-- Evaluation of `nompRefineOrKeep` when `nompAccept` does not hold. -/
theorem nompRefineOrKeep_of_not_accept {design : LensDesign} {lam F Dy : ℝ}
    {rr : EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam))}
    {dOld φOld : ℝ} {gOld : ℂ} {dNew φNew : ℝ}
    (hnot : ¬ nompAccept design lam F Dy rr dOld φOld gOld dNew φNew) :
    nompRefineOrKeep design lam F Dy rr dOld φOld gOld dNew φNew = (dOld, φOld, gOld) :=
  ite_eq_right_iff.mpr fun hacc ↦ absurd hacc hnot

/-- Monotone single-path residual decrease guaranteed by `nompRefineOrKeep`. -/
theorem nompRefineOrKeep_residual_le (design : LensDesign) (lam F Dy : ℝ)
    (rr : EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam)))
    (dOld φOld : ℝ) (gOld : ℂ) (dNew φNew : ℝ) :
    let upd := nompRefineOrKeep design lam F Dy rr dOld φOld gOld dNew φNew
    ‖rr - upd.2.2 • arrayResponseVec design lam F Dy upd.1 upd.2.1‖ ^ 2 ≤
      ‖rr - gOld • arrayResponseVec design lam F Dy dOld φOld‖ ^ 2 := by
  dsimp only; rw [nompRefineOrKeep_def]; split_ifs with h
  · exact h.le
  · exact le_rfl

/-- Strict single-path residual decrease when `nompAccept` holds. -/
theorem nompRefineOrKeep_residual_lt_of_accept {design : LensDesign} {lam F Dy : ℝ}
    {rr : EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam))}
    {dOld φOld : ℝ} {gOld : ℂ} {dNew φNew : ℝ}
    (hacc : nompAccept design lam F Dy rr dOld φOld gOld dNew φNew) :
    let upd := nompRefineOrKeep design lam F Dy rr dOld φOld gOld dNew φNew
    ‖rr - upd.2.2 • arrayResponseVec design lam F Dy upd.1 upd.2.1‖ ^ 2 <
      ‖rr - gOld • arrayResponseVec design lam F Dy dOld φOld‖ ^ 2 := by
  dsimp only; rw [nompRefineOrKeep_of_accept hacc]; exact hacc

/-- Leave-one-out multi-path residual `r - ∑_{l ≠ l₀} ĝ_l a(d̂_l, φ̂_l)` isolating path `l₀`. -/
def nompPathResidual {L : ℕ} (design : LensDesign) (lam F Dy : ℝ)
    (r : EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam)))
    (dHat φHat : Fin L → ℝ) (gHat : Fin L → ℂ) (l₀ : Fin L) :
    EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam)) :=
  r - ∑ l ∈ Finset.univ.erase l₀, gHat l • arrayResponseVec design lam F Dy (dHat l) (φHat l)
/-- Defining formula for `nompPathResidual`. -/
theorem nompPathResidual_def {L : ℕ} (design : LensDesign) (lam F Dy : ℝ)
    (r : EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam)))
    (dHat φHat : Fin L → ℝ) (gHat : Fin L → ℂ) (l₀ : Fin L) :
    nompPathResidual design lam F Dy r dHat φHat gHat l₀ =
      r - ∑ l ∈ Finset.univ.erase l₀,
        gHat l • arrayResponseVec design lam F Dy (dHat l) (φHat l) := by rfl

private lemma mlResidualNormSq_update_eq {L : ℕ} (design : LensDesign) (lam F Dy : ℝ)
    (r : EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam)))
    (dHat φHat : Fin L → ℝ) (gHat : Fin L → ℂ) (l₀ : Fin L) (d' φ' : ℝ) (g' : ℂ) :
    mlResidualNormSq design lam F Dy r
        (Function.update dHat l₀ d') (Function.update φHat l₀ φ') (Function.update gHat l₀ g') =
      ‖nompPathResidual design lam F Dy r dHat φHat gHat l₀ -
          g' • arrayResponseVec design lam F Dy d' φ'‖ ^ 2 := by
  rw [mlResidualNormSq_def, singleUEChannel_def, nompPathResidual_def,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l₀)]
  simp only [Function.update_self]
  have hrest : (∑ l ∈ Finset.univ.erase l₀,
      Function.update gHat l₀ g' l • arrayResponseVec design lam F Dy
        (Function.update dHat l₀ d' l) (Function.update φHat l₀ φ' l)) =
      ∑ l ∈ Finset.univ.erase l₀, gHat l • arrayResponseVec design lam F Dy (dHat l) (φHat l) :=
    Finset.sum_congr rfl fun l hl ↦ by simp [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  rw [hrest, sub_sub, add_comm]

/-- Cyclic NOMP refinement of path `l₀` monotonically decreases `mlResidualNormSq`. -/
theorem mlResidualNormSq_update_nompRefineOrKeep_le {L : ℕ} (design : LensDesign) (lam F Dy : ℝ)
    (r : EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam)))
    (dHat φHat : Fin L → ℝ) (gHat : Fin L → ℂ) (l₀ : Fin L) (dNew φNew : ℝ) :
    let rr := nompPathResidual design lam F Dy r dHat φHat gHat l₀
    let upd := nompRefineOrKeep design lam F Dy rr (dHat l₀) (φHat l₀) (gHat l₀) dNew φNew
    mlResidualNormSq design lam F Dy r
        (Function.update dHat l₀ upd.1) (Function.update φHat l₀ upd.2.1)
        (Function.update gHat l₀ upd.2.2) ≤
      mlResidualNormSq design lam F Dy r dHat φHat gHat := by
  intro rr upd
  have hnew := mlResidualNormSq_update_eq design lam F Dy r dHat φHat gHat l₀ upd.1 upd.2.1 upd.2.2
  have hold := mlResidualNormSq_update_eq design lam F Dy r dHat φHat gHat l₀
    (dHat l₀) (φHat l₀) (gHat l₀)
  simp only [Function.update_eq_self] at hold
  rw [hnew, hold]
  exact nompRefineOrKeep_residual_le design lam F Dy rr (dHat l₀) (φHat l₀) (gHat l₀) dNew φNew

end Papers.arxiv_2012_11161

end
