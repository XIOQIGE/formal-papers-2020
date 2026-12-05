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

public import Papers.arxiv_2012_11161.PositionSensing

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Locally Unbiased Linear Score Estimators and CRLB Equality Witnesses

This module constructs explicit locally unbiased linear score estimators for the real channel
parameters (`exLensScoreParamEst`) and Cartesian source positions (`exLensScorePosEst`), proves
all regularity, local unbiasedness, mean-derivative, and exact Cramér–Rao bound equality theorems,
and provides a concrete 5-antenna non-vacuity and sharpness witness for `arXiv:2012.11161v1`.

## Main declarations

* `exLensScoreParamEst`, `exLensScorePosEst`: locally unbiased linear score estimators in real
  polar/gain coordinates and Cartesian coordinates.
* `measurable_exLensScoreParamEst`, `memLp_exLensScoreParamEst`,
  `continuousAt_integral_sq_exLensScoreParamEst`, `integral_exLensScoreParamEst_eq`,
  `hasFDerivAt_integral_exLensScoreParamEst`, `integral_sq_sub_exLensScoreParamEst_eq`:
  regularity, local unbiasedness, and exact Fisher-inverse variance equality for
  `exLensScoreParamEst`.
* `measurable_exLensScorePosEst`, `memLp_exLensScorePosEst`,
  `continuousAt_integral_sq_exLensScorePosEst`, `integral_exLensScorePosEst_eq`,
  `hasFDerivAt_integral_exLensScorePosEst`, `integral_norm_sq_sub_exLensScorePosEst_eq`:
  regularity, local unbiasedness, and exact Position Error Bound equality for `exLensScorePosEst`.
* `exists_exLens_locallyUnbiased_crlb_witness`: concrete 5-antenna witness satisfying all standing
  model conditions, all regularity/local-unbiasedness hypotheses of the four CRLB theorems, and
  exact equality in all four Cramér–Rao bounds.

## Source correspondence

* `paper.tex` (`arXiv:2012.11161v1`), Section IV-A (`\label{ps}`,
  `\eqref{CRLB}`–`\eqref{peb}`) and Section VI-A (`\label{nr}`, polar CRLBs): constructive
  locally unbiased estimators attaining equality in the CRLBs formalized in
  `Papers.arxiv_2012_11161.PositionSensing`.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped Topology InnerProductSpace Matrix ComplexOrder Interval

namespace Papers.arxiv_2012_11161

/-! ### 1. Locally Unbiased Linear Score Estimator Definitions -/

/-- Locally unbiased linear score estimator `θ₀ + I(θ₀)⁻¹ s(r; θ₀)` for real ExLens channel
parameters `θ : Fin L × Fin 4 → ℝ` around reference point `θ₀`. -/
def exLensScoreParamEst {L : ℕ} (design : LensDesign) (lam F Dy σ : ℝ) (θ₀ : Fin L × Fin 4 → ℝ)
    (r : Fin (discreteNumAntennas Dy lam) → ℂ) (p : Fin L × Fin 4) : ℝ :=
  θ₀ p + ∑ i : Fin L × Fin 4, (exLensFisherMatrix design lam F Dy σ θ₀)⁻¹ p i *
    complexGaussianScoreFun (exLensChannelOfRealParams design lam F Dy) σ
      (exLensChannelFDeriv design lam F Dy θ₀) θ₀ (Pi.single i 1) r
/-- Unapplied defining formula for `exLensScoreParamEst`. -/
theorem exLensScoreParamEst_def {L : ℕ} (design : LensDesign) (lam F Dy σ : ℝ)
    (θ₀ : Fin L × Fin 4 → ℝ) : exLensScoreParamEst design lam F Dy σ θ₀ = fun r p ↦
      θ₀ p + ∑ i : Fin L × Fin 4, (exLensFisherMatrix design lam F Dy σ θ₀)⁻¹ p i *
        complexGaussianScoreFun (exLensChannelOfRealParams design lam F Dy) σ
          (exLensChannelFDeriv design lam F Dy θ₀) θ₀ (Pi.single i 1) r := by rfl
/-- Entrywise evaluation of `exLensScoreParamEst` at observation `r` and parameter index `p`. -/
@[simp, grind =]
theorem exLensScoreParamEst_apply {L : ℕ} (design : LensDesign) (lam F Dy σ : ℝ)
    (θ₀ : Fin L × Fin 4 → ℝ) (r : Fin (discreteNumAntennas Dy lam) → ℂ) (p : Fin L × Fin 4) :
    exLensScoreParamEst design lam F Dy σ θ₀ r p =
      θ₀ p + ∑ i : Fin L × Fin 4, (exLensFisherMatrix design lam F Dy σ θ₀)⁻¹ p i *
        complexGaussianScoreFun (exLensChannelOfRealParams design lam F Dy) σ
          (exLensChannelFDeriv design lam F Dy θ₀) θ₀ (Pi.single i 1) r := by rfl

/-- Locally unbiased linear score estimator for the Cartesian position `u_l` of path `l`
obtained by propagating `exLensScoreParamEst` through `polarToCartJacobian θ₀`. -/
def exLensScorePosEst {L : ℕ} (design : LensDesign) (lam F Dy σ : ℝ) (θ₀ : Fin L × Fin 4 → ℝ)
    (r : Fin (discreteNumAntennas Dy lam) → ℂ) (l : Fin L) : EuclideanSpace ℝ (Fin 2) :=
  !₂[sourcePoint (θ₀ (l, 2)) (θ₀ (l, 3)) 0 + ∑ q : Fin L × Fin 4,
      polarToCartJacobian θ₀ (l, 2) q * (exLensScoreParamEst design lam F Dy σ θ₀ r q - θ₀ q),
    sourcePoint (θ₀ (l, 2)) (θ₀ (l, 3)) 1 + ∑ q : Fin L × Fin 4,
      polarToCartJacobian θ₀ (l, 3) q * (exLensScoreParamEst design lam F Dy σ θ₀ r q - θ₀ q)]
/-- Defining formula for `exLensScorePosEst`. -/
theorem exLensScorePosEst_def {L : ℕ} (design : LensDesign) (lam F Dy σ : ℝ)
    (θ₀ : Fin L × Fin 4 → ℝ) (r : Fin (discreteNumAntennas Dy lam) → ℂ) (l : Fin L) :
    exLensScorePosEst design lam F Dy σ θ₀ r l =
      !₂[sourcePoint (θ₀ (l, 2)) (θ₀ (l, 3)) 0 + ∑ q : Fin L × Fin 4,
          polarToCartJacobian θ₀ (l, 2) q * (exLensScoreParamEst design lam F Dy σ θ₀ r q - θ₀ q),
        sourcePoint (θ₀ (l, 2)) (θ₀ (l, 3)) 1 + ∑ q : Fin L × Fin 4,
          polarToCartJacobian θ₀ (l, 3) q *
            (exLensScoreParamEst design lam F Dy σ θ₀ r q - θ₀ q)] := by rfl
/-- First Cartesian coordinate of `exLensScorePosEst`. -/
@[simp, grind =]
theorem exLensScorePosEst_zero {L : ℕ} (design : LensDesign) (lam F Dy σ : ℝ)
    (θ₀ : Fin L × Fin 4 → ℝ) (r : Fin (discreteNumAntennas Dy lam) → ℂ) (l : Fin L) :
    exLensScorePosEst design lam F Dy σ θ₀ r l 0 =
      sourcePoint (θ₀ (l, 2)) (θ₀ (l, 3)) 0 + ∑ q : Fin L × Fin 4,
        polarToCartJacobian θ₀ (l, 2) q *
          (exLensScoreParamEst design lam F Dy σ θ₀ r q - θ₀ q) := by rfl
/-- Second Cartesian coordinate of `exLensScorePosEst`. -/
@[simp, grind =]
theorem exLensScorePosEst_one {L : ℕ} (design : LensDesign) (lam F Dy σ : ℝ)
    (θ₀ : Fin L × Fin 4 → ℝ) (r : Fin (discreteNumAntennas Dy lam) → ℂ) (l : Fin L) :
    exLensScorePosEst design lam F Dy σ θ₀ r l 1 =
      sourcePoint (θ₀ (l, 2)) (θ₀ (l, 3)) 1 + ∑ q : Fin L × Fin 4,
        polarToCartJacobian θ₀ (l, 3) q *
          (exLensScoreParamEst design lam F Dy σ θ₀ r q - θ₀ q) := by rfl

/-! ### 2. Affine Complex Gaussian Score Helper Lemmas -/

private lemma integral_add_score_sq_of_mean {κ : Type*} [Fintype κ] [DecidableEq κ]
    (c₀ : ℝ) (m m₀ w : κ → ℂ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ r : κ → ℂ, (c₀ + ∑ k : κ, (star (r k - m₀ k) * w k).re) ^ 2
        ∂properComplexGaussianMeasure m ((σ ^ 2 : ℂ) • 1) =
      (c₀ + ∑ k : κ, (star (m k - m₀ k) * w k).re) ^ 2 + (σ ^ 2 / 2) * ∑ k : κ, ‖w k‖ ^ 2 := by
  let h_c : (Fin 1 → ℝ) → (κ → ℂ) := fun _ ↦ m; let e0 : Fin 1 → ℝ := fun _ ↦ 1
  let Dh_w : (Fin 1 → ℝ) →L[ℝ] (κ → ℂ) :=
    (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).smulRight w
  let P := properComplexGaussianLocationModel h_c σ 0
  let S : (κ → ℂ) → ℝ := complexGaussianScoreFun h_c σ Dh_w 0 e0
  let a : ℝ := c₀ + ∑ k : κ, (star (m k - m₀ k) * w k).re; let b : ℝ := σ ^ 2 / 2
  have hS_mem : MemLp S 2 P := memLp_complexGaussianScoreFun h_c σ Dh_w 0 e0
  have hσ0 : σ ≠ 0 := hσ.ne'
  have hpt : ∀ r : κ → ℂ, (c₀ + ∑ k : κ, (star (r k - m₀ k) * w k).re) ^ 2 =
      a ^ 2 + (2 * a * b) * S r + b ^ 2 * S r ^ 2 := fun r ↦ by
    have hS_eq : b * S r = ∑ k : κ, (star (r k - m k) * w k).re := by
      simp only [S, b, complexGaussianScoreFun_apply, Dh_w, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.proj_apply, e0, one_smul, h_c]; field_simp [hσ0]
    have hsplit : ∑ k : κ, (star (r k - m₀ k) * w k).re =
        ∑ k : κ, (star (r k - m k) * w k).re + ∑ k : κ, (star (m k - m₀ k) * w k).re := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [show r k - m₀ k = (r k - m k) + (m k - m₀ k) by ring, star_add, add_mul, Complex.add_re]
    rw [show c₀ + ∑ k : κ, (star (r k - m₀ k) * w k).re = a + b * S r by
      rw [hsplit, hS_eq]; dsimp only [a]; ring]; ring
  rw [← properComplexGaussianLocationModel_apply h_c σ 0, integral_congr_ae (ae_of_all _ hpt),
    integral_add (f := fun r ↦ a ^ 2 + 2 * a * b * S r) (g := fun r ↦ b ^ 2 * S r ^ 2)
      ((integrable_const _).add ((hS_mem.integrable one_le_two).const_mul _))
      (hS_mem.integrable_sq.const_mul _),
    integral_add (f := fun _ ↦ a ^ 2) (g := fun r ↦ 2 * a * b * S r)
      (integrable_const _) ((hS_mem.integrable one_le_two).const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_complexGaussianScoreFun_eq_zero h_c σ Dh_w 0 e0, mul_zero, add_zero,
      integral_const_mul]
  simp_rw [sq]; rw [integral_complexGaussianScoreFun_mul h_c hσ Dh_w 0 e0 e0]
  simp_rw [show ∀ k : κ, (star (Dh_w e0 k) * Dh_w e0 k).re = ‖w k‖ ^ 2 from fun k ↦ by
    simp only [Dh_w, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, e0,
      one_smul, Complex.star_def, Complex.conj_mul']; norm_cast]
  dsimp only [a, b]; field_simp [hσ0]

private lemma sum_mul_complexGaussianScoreFun {ι κ : Type*} [Fintype ι] [Fintype κ]
    (h : (ι → ℝ) → (κ → ℂ)) (σ : ℝ) (Dh : (ι → ℝ) →L[ℝ] (κ → ℂ))
    (θ₀ : ι → ℝ) (a : ι → ℝ) (u : ι → ι → ℝ) (r : κ → ℂ) :
    (∑ i : ι, a i * complexGaussianScoreFun h σ Dh θ₀ (u i) r) =
      complexGaussianScoreFun h σ Dh θ₀ (∑ i : ι, a i • u i) r := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, complexGaussianScoreFun_add,
        complexGaussianScoreFun_smul, ih]

private lemma exLensScoreParamEst_eq_scoreFun {L : ℕ} (design : LensDesign) (lam F Dy σ : ℝ)
    (θ₀ : Fin L × Fin 4 → ℝ) (r : Fin (discreteNumAntennas Dy lam) → ℂ) (p : Fin L × Fin 4) :
    exLensScoreParamEst design lam F Dy σ θ₀ r p = θ₀ p + complexGaussianScoreFun
      (exLensChannelOfRealParams design lam F Dy) σ (exLensChannelFDeriv design lam F Dy θ₀) θ₀
      ((exLensFisherMatrix design lam F Dy σ θ₀)⁻¹ *ᵥ Pi.single p 1) r := by
  have hsym : (exLensFisherMatrix design lam F Dy σ θ₀)⁻¹ᵀ =
      (exLensFisherMatrix design lam F Dy σ θ₀)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, exLensFisherMatrix_def, fisherMatrix_transpose]
  rw [exLensScoreParamEst_apply, sum_mul_complexGaussianScoreFun, show (∑ i : Fin L × Fin 4,
      (exLensFisherMatrix design lam F Dy σ θ₀)⁻¹ p i • Pi.single i (1 : ℝ)) =
      (exLensFisherMatrix design lam F Dy σ θ₀)⁻¹ *ᵥ Pi.single p 1 by
    ext j; have hij := congrFun (congrFun hsym j) p; simp only [Matrix.transpose_apply] at hij
    simp [Finset.sum_apply, Pi.single_apply, Matrix.mulVec, dotProduct, hij] ]

private lemma exLensScorePosEst_eq_scoreFun {L : ℕ} (design : LensDesign) (lam F Dy σ : ℝ)
    (θ₀ : Fin L × Fin 4 → ℝ) (r : Fin (discreteNumAntennas Dy lam) → ℂ) (l : Fin L) (c : Fin 2) :
    exLensScorePosEst design lam F Dy σ θ₀ r l c =
      sourcePoint (θ₀ (l, 2)) (θ₀ (l, 3)) c + complexGaussianScoreFun
        (exLensChannelOfRealParams design lam F Dy) σ (exLensChannelFDeriv design lam F Dy θ₀) θ₀
        ((exLensFisherMatrix design lam F Dy σ θ₀)⁻¹ *ᵥ
          ((polarToCartJacobian θ₀)ᵀ *ᵥ Pi.single (if c = 0 then (l, 2) else (l, 3)) 1)) r := by
  let idx : Fin L × Fin 4 := if c = 0 then (l, 2) else (l, 3)
  rw [show exLensScorePosEst design lam F Dy σ θ₀ r l c =
      sourcePoint (θ₀ (l, 2)) (θ₀ (l, 3)) c + ∑ q : Fin L × Fin 4,
        polarToCartJacobian θ₀ idx q * (exLensScoreParamEst design lam F Dy σ θ₀ r q - θ₀ q) by
    fin_cases c <;> simp [idx] ]
  simp_rw [show ∀ q, exLensScoreParamEst design lam F Dy σ θ₀ r q - θ₀ q =
    complexGaussianScoreFun (exLensChannelOfRealParams design lam F Dy) σ
      (exLensChannelFDeriv design lam F Dy θ₀) θ₀
      ((exLensFisherMatrix design lam F Dy σ θ₀)⁻¹ *ᵥ Pi.single q 1) r from fun q ↦ by
    rw [exLensScoreParamEst_eq_scoreFun]; ring]
  rw [sum_mul_complexGaussianScoreFun, show (∑ q : Fin L × Fin 4, polarToCartJacobian θ₀ idx q •
      ((exLensFisherMatrix design lam F Dy σ θ₀)⁻¹ *ᵥ Pi.single q 1)) =
      (exLensFisherMatrix design lam F Dy σ θ₀)⁻¹ *ᵥ
        ((polarToCartJacobian θ₀)ᵀ *ᵥ Pi.single idx 1) by
    ext i; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    exact Finset.sum_congr rfl fun q _ ↦ mul_comm _ _ ]

private lemma integral_add_exLensScore_of_θ {L : ℕ} (design : LensDesign) (lam F Dy σ : ℝ)
    (θ₀ θ u : Fin L × Fin 4 → ℝ) (c₀ : ℝ) :
    ∫ r, (c₀ + complexGaussianScoreFun (exLensChannelOfRealParams design lam F Dy) σ
        (exLensChannelFDeriv design lam F Dy θ₀) θ₀ u r)
        ∂(properComplexGaussianLocationModel (exLensChannelOfRealParams design lam F Dy) σ θ) =
      c₀ + (2 / σ ^ 2) * ∑ k : Fin (discreteNumAntennas Dy lam),
        (star (exLensChannelOfRealParams design lam F Dy θ k -
            exLensChannelOfRealParams design lam F Dy θ₀ k) *
          exLensChannelFDeriv design lam F Dy θ₀ u k).re := by
  let h := exLensChannelOfRealParams (L := L) design lam F Dy
  let Dh := exLensChannelFDeriv design lam F Dy θ₀
  rw [integral_add (integrable_const c₀) (by rw [properComplexGaussianLocationModel_apply]; exact
      (memLp_complexGaussianScoreFun_of_mean h σ Dh θ₀ u (h θ) _).integrable one_le_two),
    integral_const, probReal_univ, one_smul, properComplexGaussianLocationModel_apply,
    integral_complexGaussianScoreFun_of_mean h σ Dh θ₀ u (h θ) ((σ ^ 2 : ℂ) • 1)]

private lemma continuousAt_integral_sq_add_exLensScore {L : ℕ} (design : LensDesign) {lam : ℝ}
    (hlam : lam ≠ 0) (F Dy : ℝ) {σ : ℝ} (hσ : 0 < σ) {θ₀ : Fin L × Fin 4 → ℝ}
    (hd : ∀ l : Fin L, θ₀ (l, 2) ≠ 0) (u i : Fin L × Fin 4 → ℝ) (c₀ : ℝ) :
    ContinuousAt (fun t : ℝ ↦ ∫ r, (c₀ + complexGaussianScoreFun
        (exLensChannelOfRealParams design lam F Dy) σ (exLensChannelFDeriv design lam F Dy θ₀)
        θ₀ u r) ^ 2
        ∂(properComplexGaussianLocationModel (exLensChannelOfRealParams design lam F Dy) σ
          (θ₀ + t • i))) 0 := by
  let h := exLensChannelOfRealParams (L := L) design lam F Dy
  let Dh := exLensChannelFDeriv design lam F Dy θ₀
  let w : Fin (discreteNumAntennas Dy lam) → ℂ := fun k ↦ ((2 / σ ^ 2 : ℝ) : ℂ) * Dh u k
  have heq : ∀ θ : Fin L × Fin 4 → ℝ, ∫ r, (c₀ + complexGaussianScoreFun h σ Dh θ₀ u r) ^ 2
        ∂(properComplexGaussianLocationModel h σ θ) =
      (c₀ + ∑ k, (star (h θ k - h θ₀ k) * w k).re) ^ 2 + (σ ^ 2 / 2) * ∑ k, ‖w k‖ ^ 2 := fun θ ↦ by
    simp_rw [show ∀ r, c₀ + complexGaussianScoreFun h σ Dh θ₀ u r =
        c₀ + ∑ k, (star (r k - h θ₀ k) * w k).re from fun r ↦ by
      rw [complexGaussianScoreFun_apply, Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl
        fun k _ ↦ by rw [← Complex.re_ofReal_mul (2 / σ ^ 2)]; congr 1; dsimp only [w]; ring]
    rw [properComplexGaussianLocationModel_apply]
    exact integral_add_score_sq_of_mean c₀ (h θ) (h θ₀) w hσ
  change ContinuousAt (fun t : ℝ ↦ ∫ r, (c₀ + complexGaussianScoreFun h σ Dh θ₀ u r) ^ 2
    ∂(properComplexGaussianLocationModel h σ (θ₀ + t • i))) 0
  simp_rw [heq]
  have ht_cont : ContinuousAt (fun t : ℝ ↦ h (θ₀ + t • i)) 0 := by
    refine ContinuousAt.comp ?_
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    simpa only [zero_smul, add_zero] using
      (hasFDerivAt_exLensChannelOfRealParams design hlam F Dy hd).continuousAt
  have hsum_cont : ∀ s : Finset (Fin (discreteNumAntennas Dy lam)),
      ContinuousAt (fun t : ℝ ↦ ∑ k ∈ s, (star (h (θ₀ + t • i) k - h θ₀ k) * w k).re) 0 := by
    intro s; induction s using Finset.induction_on with
    | empty => simpa using continuousAt_const
    | insert k s hk ih =>
        simp_rw [Finset.sum_insert hk]
        exact Filter.Tendsto.add (Complex.continuous_re.continuousAt.comp
          ((continuous_star.continuousAt.comp (((continuous_apply k).continuousAt.comp ht_cont).sub
            continuousAt_const)).mul continuousAt_const)) ih
  exact ((continuousAt_const.add (hsum_cont Finset.univ)).pow 2).add continuousAt_const

private lemma hasFDerivAt_integral_add_exLensScore {L : ℕ} (design : LensDesign) {lam : ℝ}
    (hlam : lam ≠ 0) (F Dy : ℝ) {σ : ℝ} (hσ : 0 < σ) {θ₀ : Fin L × Fin 4 → ℝ}
    (hd : ∀ l : Fin L, θ₀ (l, 2) ≠ 0) (u : Fin L × Fin 4 → ℝ) (c₀ : ℝ)
    (L_u : (Fin L × Fin 4 → ℝ) →L[ℝ] ℝ)
    (hL : ∀ v, L_u v = v ⬝ᵥ (exLensFisherMatrix design lam F Dy σ θ₀ *ᵥ u)) :
    HasFDerivAt (fun θ ↦ ∫ r, (c₀ + complexGaussianScoreFun
        (exLensChannelOfRealParams design lam F Dy) σ (exLensChannelFDeriv design lam F Dy θ₀)
        θ₀ u r)
        ∂(properComplexGaussianLocationModel (exLensChannelOfRealParams design lam F Dy) σ θ))
      L_u θ₀ := by
  let h := exLensChannelOfRealParams (L := L) design lam F Dy
  let Dh := exLensChannelFDeriv design lam F Dy θ₀
  let M : (Fin (discreteNumAntennas Dy lam) → ℂ) →L[ℝ] ℝ := (2 / σ ^ 2 : ℝ) • ∑ k,
    (Complex.reCLM.comp (((ContinuousLinearMap.mul ℝ ℂ).flip (Dh u k)).comp
      Complex.conjCLE.toContinuousLinearMap)).comp (ContinuousLinearMap.proj (R := ℝ) k)
  have hM : ∀ z, M z = (2 / σ ^ 2) * ∑ k, (star (z k) * Dh u k).re := fun z ↦ by
    simp [M, smul_eq_mul, mul_comm (Dh u _)]
  rw [show (fun θ ↦ ∫ r, (c₀ + complexGaussianScoreFun h σ Dh θ₀ u r)
      ∂(properComplexGaussianLocationModel h σ θ)) = fun θ ↦ c₀ + M (h θ - h θ₀) from
    funext fun θ ↦ by rw [integral_add_exLensScore_of_θ, hM]; rfl]
  refine ((M.hasFDerivAt.comp θ₀
    ((hasFDerivAt_exLensChannelOfRealParams design hlam F Dy hd).sub_const (h θ₀))).const_add
      c₀).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  rw [ContinuousLinearMap.comp_apply, hM,
    ← dotProduct_mulVec_fisherMatrix_complexGaussianScoreOp h hσ Dh θ₀ v u,
    ← exLensFisherMatrix_def, hL v]

private lemma integral_exLensScore_sq_eq {L : ℕ} (design : LensDesign) (lam F Dy : ℝ) {σ : ℝ}
    (hσ : 0 < σ) (θ₀ u : Fin L × Fin 4 → ℝ) :
    ∫ r, (complexGaussianScoreFun (exLensChannelOfRealParams design lam F Dy) σ
        (exLensChannelFDeriv design lam F Dy θ₀) θ₀ u r) ^ 2
        ∂(properComplexGaussianLocationModel (exLensChannelOfRealParams design lam F Dy) σ θ₀) =
      u ⬝ᵥ (exLensFisherMatrix design lam F Dy σ θ₀ *ᵥ u) := by
  simp_rw [sq]
  rw [integral_complexGaussianScoreFun_mul _ hσ _ θ₀ u u,
    ← dotProduct_mulVec_fisherMatrix_complexGaussianScoreOp _ hσ _ θ₀ u u, exLensFisherMatrix_def]

private lemma exLensFisherMatrix_mul_inv {L : ℕ} (design : LensDesign) (lam F Dy : ℝ) {σ : ℝ}
    (hσ : 0 < σ) {θ₀ : Fin L × Fin 4 → ℝ}
    (hInj : Function.Injective (exLensChannelFDeriv design lam F Dy θ₀)) :
    exLensFisherMatrix design lam F Dy σ θ₀ *
      (exLensFisherMatrix design lam F Dy σ θ₀)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr
    ((posDef_exLensFisherMatrix_iff design lam F Dy hσ θ₀).mpr hInj).det_pos.ne')

/-! ### 3. General Locally-Unbiased and CRLB-Equality Theorems -/

/-- Measurability of each coordinate of `exLensScoreParamEst`. -/
theorem measurable_exLensScoreParamEst {L : ℕ} (design : LensDesign) (lam F Dy σ : ℝ)
    (θ₀ : Fin L × Fin 4 → ℝ) (p : Fin L × Fin 4) :
    Measurable (fun r ↦ exLensScoreParamEst design lam F Dy σ θ₀ r p) := by
  simp_rw [exLensScoreParamEst_eq_scoreFun]
  exact measurable_const.add (measurable_complexGaussianScoreFun _ _ _ _ _)

/-- Global `L²` integrability of each coordinate of `exLensScoreParamEst` at all `θ`. -/
theorem memLp_exLensScoreParamEst {L : ℕ} (design : LensDesign) (lam F Dy σ : ℝ)
    (θ₀ θ : Fin L × Fin 4 → ℝ) (p : Fin L × Fin 4) :
    MemLp (fun r ↦ exLensScoreParamEst design lam F Dy σ θ₀ r p) 2
      (properComplexGaussianLocationModel (exLensChannelOfRealParams design lam F Dy) σ θ) := by
  simp_rw [exLensScoreParamEst_eq_scoreFun]; rw [properComplexGaussianLocationModel_apply]
  exact (memLp_const _).add (memLp_complexGaussianScoreFun_of_mean _ _ _ _ _ _ _)

/-- Continuity of the second moment of `exLensScoreParamEst` along coordinate perturbations at
`θ₀`. -/
theorem continuousAt_integral_sq_exLensScoreParamEst {L : ℕ} (design : LensDesign) {lam : ℝ}
    (hlam : lam ≠ 0) (F Dy : ℝ) {σ : ℝ} (hσ : 0 < σ) {θ₀ : Fin L × Fin 4 → ℝ}
    (hd : ∀ l : Fin L, θ₀ (l, 2) ≠ 0) (p i : Fin L × Fin 4) :
    ContinuousAt (fun t : ℝ ↦ ∫ r, exLensScoreParamEst design lam F Dy σ θ₀ r p ^ 2
      ∂(properComplexGaussianLocationModel (exLensChannelOfRealParams design lam F Dy) σ
        (θ₀ + t • Pi.single i 1))) 0 := by
  simp_rw [exLensScoreParamEst_eq_scoreFun]
  exact continuousAt_integral_sq_add_exLensScore design hlam F Dy hσ hd _ (Pi.single i 1) (θ₀ p)

/-- Exact unbiasedness of `exLensScoreParamEst` at the reference parameter `θ₀`. -/
theorem integral_exLensScoreParamEst_eq {L : ℕ} (design : LensDesign) (lam F Dy σ : ℝ)
    (θ₀ : Fin L × Fin 4 → ℝ) (p : Fin L × Fin 4) :
    ∫ r, exLensScoreParamEst design lam F Dy σ θ₀ r p
      ∂(properComplexGaussianLocationModel (exLensChannelOfRealParams design lam F Dy) σ θ₀) =
      θ₀ p := by
  simp_rw [exLensScoreParamEst_eq_scoreFun]; rw [integral_add_exLensScore_of_θ]; simp

/-- Exact Fréchet derivative of the expectation of `exLensScoreParamEst` at `θ₀` (local
unbiasedness). -/
theorem hasFDerivAt_integral_exLensScoreParamEst {L : ℕ} (design : LensDesign) {lam : ℝ}
    (hlam : lam ≠ 0) (F Dy : ℝ) {σ : ℝ} (hσ : 0 < σ) {θ₀ : Fin L × Fin 4 → ℝ}
    (hd : ∀ l : Fin L, θ₀ (l, 2) ≠ 0)
    (hInj : Function.Injective (exLensChannelFDeriv design lam F Dy θ₀)) (p : Fin L × Fin 4) :
    HasFDerivAt (fun θ ↦ ∫ r, exLensScoreParamEst design lam F Dy σ θ₀ r p
        ∂(properComplexGaussianLocationModel (exLensChannelOfRealParams design lam F Dy) σ θ))
      (ContinuousLinearMap.proj (R := ℝ) p) θ₀ := by
  let I := exLensFisherMatrix design lam F Dy σ θ₀
  simp_rw [exLensScoreParamEst_eq_scoreFun]
  refine hasFDerivAt_integral_add_exLensScore design hlam F Dy hσ hd
    (I⁻¹ *ᵥ Pi.single p 1) (θ₀ p) (ContinuousLinearMap.proj (R := ℝ) p) fun v ↦ ?_
  rw [Matrix.mulVec_mulVec, exLensFisherMatrix_mul_inv design lam F Dy hσ hInj, Matrix.one_mulVec]
  simp [dotProduct, Pi.single_apply]

/-- Exact Cramér–Rao variance equality for each coordinate family `(l, c)` (`c : Fin 4`) of
`exLensScoreParamEst`. -/
theorem integral_sq_sub_exLensScoreParamEst_eq {L : ℕ} (design : LensDesign) (lam F Dy : ℝ)
    {σ : ℝ} (hσ : 0 < σ) {θ₀ : Fin L × Fin 4 → ℝ}
    (hInj : Function.Injective (exLensChannelFDeriv design lam F Dy θ₀)) (c : Fin 4) :
    ∫ r, (∑ l : Fin L, (exLensScoreParamEst design lam F Dy σ θ₀ r (l, c) - θ₀ (l, c)) ^ 2)
        ∂(properComplexGaussianLocationModel (exLensChannelOfRealParams design lam F Dy) σ θ₀) =
      ∑ l : Fin L, (exLensFisherMatrix design lam F Dy σ θ₀)⁻¹ (l, c) (l, c) := by
  let h := exLensChannelOfRealParams (L := L) design lam F Dy
  let I := exLensFisherMatrix design lam F Dy σ θ₀
  rw [integral_finsetSum Finset.univ
    (f := fun l r ↦ (exLensScoreParamEst design lam F Dy σ θ₀ r (l, c) - θ₀ (l, c)) ^ 2)
    fun l _ ↦ ((memLp_exLensScoreParamEst design lam F Dy σ θ₀ θ₀ (l, c)).sub
      (memLp_const _)).integrable_sq]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp_rw [show ∀ r, (exLensScoreParamEst design lam F Dy σ θ₀ r (l, c) - θ₀ (l, c)) ^ 2 =
      (complexGaussianScoreFun h σ (exLensChannelFDeriv design lam F Dy θ₀) θ₀
        (I⁻¹ *ᵥ Pi.single (l, c) 1) r) ^ 2 from fun r ↦ by
    dsimp only [h, I]; rw [exLensScoreParamEst_eq_scoreFun]; ring]
  rw [integral_exLensScore_sq_eq design lam F Dy hσ θ₀ _, Matrix.mulVec_mulVec,
    exLensFisherMatrix_mul_inv design lam F Dy hσ hInj, Matrix.one_mulVec]
  simp [dotProduct, Matrix.mulVec, Pi.single_apply, I]

/-- Measurability of each Cartesian coordinate of `exLensScorePosEst`. -/
theorem measurable_exLensScorePosEst {L : ℕ} (design : LensDesign) (lam F Dy σ : ℝ)
    (θ₀ : Fin L × Fin 4 → ℝ) (l : Fin L) (c : Fin 2) :
    Measurable (fun r ↦ exLensScorePosEst design lam F Dy σ θ₀ r l c) := by
  simp_rw [exLensScorePosEst_eq_scoreFun]
  exact measurable_const.add (measurable_complexGaussianScoreFun _ _ _ _ _)

/-- Global `L²` integrability of each Cartesian coordinate of `exLensScorePosEst` at all `θ`. -/
theorem memLp_exLensScorePosEst {L : ℕ} (design : LensDesign) (lam F Dy σ : ℝ)
    (θ₀ θ : Fin L × Fin 4 → ℝ) (l : Fin L) (c : Fin 2) :
    MemLp (fun r ↦ exLensScorePosEst design lam F Dy σ θ₀ r l c) 2
      (properComplexGaussianLocationModel (exLensChannelOfRealParams design lam F Dy) σ θ) := by
  simp_rw [exLensScorePosEst_eq_scoreFun]; rw [properComplexGaussianLocationModel_apply]
  exact (memLp_const _).add (memLp_complexGaussianScoreFun_of_mean _ _ _ _ _ _ _)

/-- Continuity of the second moment of `exLensScorePosEst` along coordinate perturbations at `θ₀`.
-/
theorem continuousAt_integral_sq_exLensScorePosEst {L : ℕ} (design : LensDesign) {lam : ℝ}
    (hlam : lam ≠ 0) (F Dy : ℝ) {σ : ℝ} (hσ : 0 < σ) {θ₀ : Fin L × Fin 4 → ℝ}
    (hd : ∀ l : Fin L, θ₀ (l, 2) ≠ 0) (l : Fin L) (c : Fin 2) (i : Fin L × Fin 4) :
    ContinuousAt (fun t : ℝ ↦ ∫ r, exLensScorePosEst design lam F Dy σ θ₀ r l c ^ 2
      ∂(properComplexGaussianLocationModel (exLensChannelOfRealParams design lam F Dy) σ
        (θ₀ + t • Pi.single i 1))) 0 := by
  simp_rw [exLensScorePosEst_eq_scoreFun]
  exact continuousAt_integral_sq_add_exLensScore design hlam F Dy hσ hd _ (Pi.single i 1) _

/-- Exact unbiasedness of `exLensScorePosEst` at the reference parameter `θ₀`. -/
theorem integral_exLensScorePosEst_eq {L : ℕ} (design : LensDesign) (lam F Dy σ : ℝ)
    (θ₀ : Fin L × Fin 4 → ℝ) (l : Fin L) (c : Fin 2) :
    ∫ r, exLensScorePosEst design lam F Dy σ θ₀ r l c
      ∂(properComplexGaussianLocationModel (exLensChannelOfRealParams design lam F Dy) σ θ₀) =
      sourcePoint (θ₀ (l, 2)) (θ₀ (l, 3)) c := by
  simp_rw [exLensScorePosEst_eq_scoreFun]; rw [integral_add_exLensScore_of_θ]; simp

/-- Exact Fréchet derivative of the expectation of `exLensScorePosEst` at `θ₀` (local
unbiasedness with Jacobian `polarToCartJacobian θ₀`). -/
theorem hasFDerivAt_integral_exLensScorePosEst {L : ℕ} (design : LensDesign) {lam : ℝ}
    (hlam : lam ≠ 0) (F Dy : ℝ) {σ : ℝ} (hσ : 0 < σ) {θ₀ : Fin L × Fin 4 → ℝ}
    (hd : ∀ l : Fin L, θ₀ (l, 2) ≠ 0)
    (hInj : Function.Injective (exLensChannelFDeriv design lam F Dy θ₀)) (l : Fin L) (c : Fin 2) :
    HasFDerivAt (fun θ ↦ ∫ r, exLensScorePosEst design lam F Dy σ θ₀ r l c
        ∂(properComplexGaussianLocationModel (exLensChannelOfRealParams design lam F Dy) σ θ))
      ((ContinuousLinearMap.proj (R := ℝ) (if c = 0 then (l, 2) else (l, 3))).comp
        (Matrix.toLin' (polarToCartJacobian θ₀)).toContinuousLinearMap) θ₀ := by
  let I := exLensFisherMatrix design lam F Dy σ θ₀
  let idx : Fin L × Fin 4 := if c = 0 then (l, 2) else (l, 3)
  simp_rw [exLensScorePosEst_eq_scoreFun]
  refine hasFDerivAt_integral_add_exLensScore design hlam F Dy hσ hd
    (I⁻¹ *ᵥ ((polarToCartJacobian θ₀)ᵀ *ᵥ Pi.single idx 1))
    (sourcePoint (θ₀ (l, 2)) (θ₀ (l, 3)) c) _ fun v ↦ ?_
  rw [Matrix.mulVec_mulVec, exLensFisherMatrix_mul_inv design lam F Dy hσ hInj, Matrix.one_mulVec]
  simp [idx, dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.single_apply,
    Matrix.toLin'_apply, mul_comm]

/-- Exact squared Position Error Bound equality for `exLensScorePosEst`. -/
theorem integral_norm_sq_sub_exLensScorePosEst_eq {L : ℕ} (design : LensDesign) (lam F Dy : ℝ)
    {σ : ℝ} (hσ : 0 < σ) {θ₀ : Fin L × Fin 4 → ℝ} (hd : ∀ l : Fin L, θ₀ (l, 2) ≠ 0)
    (hInj : Function.Injective (exLensChannelFDeriv design lam F Dy θ₀)) :
    ∫ r, (∑ l : Fin L,
        ‖exLensScorePosEst design lam F Dy σ θ₀ r l - sourcePoint (θ₀ (l, 2)) (θ₀ (l, 3))‖ ^ 2)
        ∂(properComplexGaussianLocationModel (exLensChannelOfRealParams design lam F Dy) σ θ₀) =
      positionErrorBound design lam F Dy σ θ₀ ^ 2 := by
  let h := exLensChannelOfRealParams (L := L) design lam F Dy
  let I := exLensFisherMatrix design lam F Dy σ θ₀; let J := polarToCartJacobian θ₀
  have hint_c : ∀ (l : Fin L) (c : Fin 2), Integrable (fun r ↦ (exLensScorePosEst design lam F
      Dy σ θ₀ r l c - sourcePoint (θ₀ (l, 2)) (θ₀ (l, 3)) c) ^ 2)
      (properComplexGaussianLocationModel h σ θ₀) := fun l c ↦
    ((memLp_exLensScorePosEst design lam F Dy σ θ₀ θ₀ l c).sub (memLp_const _)).integrable_sq
  have hnorm_pt : ∀ (l : Fin L) r, ‖exLensScorePosEst design lam F Dy σ θ₀ r l -
        sourcePoint (θ₀ (l, 2)) (θ₀ (l, 3))‖ ^ 2 =
      (exLensScorePosEst design lam F Dy σ θ₀ r l 0 - sourcePoint (θ₀ (l, 2)) (θ₀ (l, 3)) 0) ^ 2 +
        (exLensScorePosEst design lam F Dy σ θ₀ r l 1 -
          sourcePoint (θ₀ (l, 2)) (θ₀ (l, 3)) 1) ^ 2 := fun l r ↦ by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [PiLp.sub_apply]
  have hcomp : ∀ (l : Fin L) (c : Fin 2), ∫ r, (exLensScorePosEst design lam F Dy σ θ₀ r l c -
        sourcePoint (θ₀ (l, 2)) (θ₀ (l, 3)) c) ^ 2 ∂(properComplexGaussianLocationModel h σ θ₀) =
      (exLensCartFisherMatrix design lam F Dy σ θ₀)⁻¹
        (if c = 0 then (l, 2) else (l, 3)) (if c = 0 then (l, 2) else (l, 3)) := fun l c ↦ by
    let idx : Fin L × Fin 4 := if c = 0 then (l, 2) else (l, 3)
    let e : Fin L × Fin 4 → ℝ := Pi.single idx 1
    simp_rw [show ∀ r, (exLensScorePosEst design lam F Dy σ θ₀ r l c -
          sourcePoint (θ₀ (l, 2)) (θ₀ (l, 3)) c) ^ 2 =
        (complexGaussianScoreFun h σ (exLensChannelFDeriv design lam F Dy θ₀) θ₀
          (I⁻¹ *ᵥ (Jᵀ *ᵥ e)) r) ^ 2 from fun r ↦ by
      dsimp only [h, I, J, idx, e]; rw [exLensScorePosEst_eq_scoreFun]; ring]
    rw [integral_exLensScore_sq_eq design lam F Dy hσ θ₀ _]
    change (I⁻¹ *ᵥ (Jᵀ *ᵥ e)) ⬝ᵥ (I *ᵥ (I⁻¹ *ᵥ (Jᵀ *ᵥ e))) = _
    rw [Matrix.mulVec_mulVec (Jᵀ *ᵥ e) I I⁻¹, exLensFisherMatrix_mul_inv design lam F Dy hσ hInj,
      Matrix.one_mulVec, exLensCartFisherMatrix_inv design lam F Dy hσ hd hInj,
      show (I⁻¹ *ᵥ (Jᵀ *ᵥ e)) ⬝ᵥ (Jᵀ *ᵥ e) = e ⬝ᵥ ((J * I⁻¹ * Jᵀ) *ᵥ e) by
        rw [dotProduct_comm]; nth_rw 1 [Matrix.mulVec_transpose J e]
        rw [← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] ]
    simp [e, idx, dotProduct, Matrix.mulVec, Pi.single_apply, I, J]
  have hpos := posDef_exLensCartFisherMatrix_inv design lam F Dy hσ hd hInj
  rw [positionErrorBound_def, Real.sq_sqrt (Finset.sum_nonneg fun l _ ↦
      add_nonneg hpos.diag_pos.le hpos.diag_pos.le),
    integral_finsetSum Finset.univ (f := fun l r ↦ ‖exLensScorePosEst design lam F Dy σ θ₀ r l -
        sourcePoint (θ₀ (l, 2)) (θ₀ (l, 3))‖ ^ 2)
      fun l _ ↦ by simp_rw [hnorm_pt l]; exact (hint_c l 0).add (hint_c l 1)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp_rw [hnorm_pt l]; rw [integral_add (hint_c l 0) (hint_c l 1), hcomp l 0, hcomp l 1]; rfl

/-! ### 4. Concrete 5-Antenna Non-Vacuity and CRLB-Equality Witness -/

/-- Concrete intended-domain non-vacuity and sharpness witness: on a physical 5-antenna Design 1
ExLens array, `exLensScorePosEst` and the polar components of `exLensScoreParamEst` satisfy every
standing physical condition, every regularity and local-unbiasedness hypothesis of the four CRLB
theorems, and achieve exact equality in all four bounds. -/
theorem exists_exLens_locallyUnbiased_crlb_witness :
    ∃ (design : LensDesign) (lam F Dy σ : ℝ) (θ₀ : Fin 1 × Fin 4 → ℝ)
      (uHat : (Fin (discreteNumAntennas Dy lam) → ℂ) → (Fin 1 → EuclideanSpace ℝ (Fin 2)))
      (dHat phiHat : (Fin (discreteNumAntennas Dy lam) → ℂ) → (Fin 1 → ℝ)),
      0 < lam ∧ 0 < F ∧ 0 < Dy ∧ 0 < σ ∧ discreteNumAntennas Dy lam = 5 ∧
      Dy < θ₀ (0, 2) ∧ Dy < F ∧ θ₀ (0, 3) ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) ∧
      (∀ l : Fin 1, θ₀ (l, 2) ≠ 0) ∧ Function.Injective (exLensChannelFDeriv design lam F Dy θ₀) ∧
      (exLensFisherMatrix design lam F Dy σ θ₀).PosDef ∧
      (exLensCartFisherMatrix design lam F Dy σ θ₀).PosDef ∧
      0 < positionErrorBound design lam F Dy σ θ₀ ∧
      0 < distanceCRLB design lam F Dy σ θ₀ ∧ 0 < angleCRLB design lam F Dy σ θ₀ ∧
      (∀ (l : Fin 1) (c : Fin 2), Measurable (fun r ↦ uHat r l c)) ∧
      (∀ (l : Fin 1) (c : Fin 2), ∀ᶠ θ in 𝓝 θ₀, MemLp (fun r ↦ uHat r l c) 2
        (properComplexGaussianLocationModel (exLensChannelOfRealParams design lam F Dy) σ θ)) ∧
      (∀ (l : Fin 1) (c : Fin 2) (i : Fin 1 × Fin 4), ContinuousAt (fun t : ℝ ↦
        ∫ r, uHat r l c ^ 2 ∂(properComplexGaussianLocationModel
          (exLensChannelOfRealParams design lam F Dy) σ (θ₀ + t • Pi.single i 1))) 0) ∧
      (∀ (l : Fin 1) (c : Fin 2), ∫ r, uHat r l c
        ∂(properComplexGaussianLocationModel (exLensChannelOfRealParams design lam F Dy) σ θ₀) =
          sourcePoint (θ₀ (l, 2)) (θ₀ (l, 3)) c) ∧
      (∀ (l : Fin 1) (c : Fin 2), HasFDerivAt
        (fun θ ↦ ∫ r, uHat r l c ∂(properComplexGaussianLocationModel
          (exLensChannelOfRealParams design lam F Dy) σ θ))
        ((ContinuousLinearMap.proj (R := ℝ) (if c = 0 then (l, 2) else (l, 3))).comp
          (Matrix.toLin' (polarToCartJacobian θ₀)).toContinuousLinearMap) θ₀) ∧
      (∀ l : Fin 1, Measurable (fun r ↦ dHat r l)) ∧
      (∀ l : Fin 1, ∀ᶠ θ in 𝓝 θ₀, MemLp (fun r ↦ dHat r l) 2
        (properComplexGaussianLocationModel (exLensChannelOfRealParams design lam F Dy) σ θ)) ∧
      (∀ (l : Fin 1) (i : Fin 1 × Fin 4), ContinuousAt (fun t : ℝ ↦
        ∫ r, dHat r l ^ 2 ∂(properComplexGaussianLocationModel
          (exLensChannelOfRealParams design lam F Dy) σ (θ₀ + t • Pi.single i 1))) 0) ∧
      (∀ l : Fin 1, ∫ r, dHat r l ∂(properComplexGaussianLocationModel
        (exLensChannelOfRealParams design lam F Dy) σ θ₀) = θ₀ (l, 2)) ∧
      (∀ l : Fin 1, HasFDerivAt (fun θ ↦ ∫ r, dHat r l ∂(properComplexGaussianLocationModel
        (exLensChannelOfRealParams design lam F Dy) σ θ))
        (ContinuousLinearMap.proj (R := ℝ) (l, 2)) θ₀) ∧
      (∀ l : Fin 1, Measurable (fun r ↦ phiHat r l)) ∧
      (∀ l : Fin 1, ∀ᶠ θ in 𝓝 θ₀, MemLp (fun r ↦ phiHat r l) 2
        (properComplexGaussianLocationModel (exLensChannelOfRealParams design lam F Dy) σ θ)) ∧
      (∀ (l : Fin 1) (i : Fin 1 × Fin 4), ContinuousAt (fun t : ℝ ↦
        ∫ r, phiHat r l ^ 2 ∂(properComplexGaussianLocationModel
          (exLensChannelOfRealParams design lam F Dy) σ (θ₀ + t • Pi.single i 1))) 0) ∧
      (∀ l : Fin 1, ∫ r, phiHat r l ∂(properComplexGaussianLocationModel
        (exLensChannelOfRealParams design lam F Dy) σ θ₀) = θ₀ (l, 3)) ∧
      (∀ l : Fin 1, HasFDerivAt (fun θ ↦ ∫ r, phiHat r l ∂(properComplexGaussianLocationModel
        (exLensChannelOfRealParams design lam F Dy) σ θ))
        (ContinuousLinearMap.proj (R := ℝ) (l, 3)) θ₀) ∧
      positionErrorBound design lam F Dy σ θ₀ ^ 2 =
        ∫ r, (∑ l : Fin 1, ‖uHat r l - sourcePoint (θ₀ (l, 2)) (θ₀ (l, 3))‖ ^ 2)
          ∂(properComplexGaussianLocationModel (exLensChannelOfRealParams design lam F Dy) σ θ₀) ∧
      positionErrorBound design lam F Dy σ θ₀ =
        Real.sqrt (∫ r, (∑ l : Fin 1, ‖uHat r l - sourcePoint (θ₀ (l, 2)) (θ₀ (l, 3))‖ ^ 2)
          ∂(properComplexGaussianLocationModel
            (exLensChannelOfRealParams design lam F Dy) σ θ₀)) ∧
      distanceCRLB design lam F Dy σ θ₀ ^ 2 =
        ∫ r, (∑ l : Fin 1, (dHat r l - θ₀ (l, 2)) ^ 2)
          ∂(properComplexGaussianLocationModel (exLensChannelOfRealParams design lam F Dy) σ θ₀) ∧
      angleCRLB design lam F Dy σ θ₀ ^ 2 =
        ∫ r, (∑ l : Fin 1, (phiHat r l - θ₀ (l, 3)) ^ 2)
          ∂(properComplexGaussianLocationModel
            (exLensChannelOfRealParams design lam F Dy) σ θ₀) := by
  obtain ⟨design, lam, F, Dy, σ, θ₀, hlam, hF, hDy, hσ, hNa, hDy_d, hDy_F, hφ, hInj,
    hF_pos, hC_pos, hpeb⟩ := exists_exLens_fisherMatrix_posDef
  have hd : ∀ l : Fin 1, θ₀ (l, 2) ≠ 0 := fun l ↦ by rw [Fin.eq_zero l]; linarith
  have hF_inv_pos := hF_pos.inv
  have hpeb_eq : positionErrorBound design lam F Dy σ θ₀ ^ 2 =
      ∫ r, (∑ l : Fin 1, ‖exLensScorePosEst design lam F Dy σ θ₀ r l -
        sourcePoint (θ₀ (l, 2)) (θ₀ (l, 3))‖ ^ 2)
        ∂(properComplexGaussianLocationModel (exLensChannelOfRealParams design lam F Dy) σ θ₀) :=
    (integral_norm_sq_sub_exLensScorePosEst_eq design lam F Dy hσ hd hInj).symm
  refine ⟨design, lam, F, Dy, σ, θ₀, exLensScorePosEst design lam F Dy σ θ₀,
    fun r l ↦ exLensScoreParamEst design lam F Dy σ θ₀ r (l, 2),
    fun r l ↦ exLensScoreParamEst design lam F Dy σ θ₀ r (l, 3),
    hlam, hF, hDy, hσ, hNa, hDy_d, hDy_F, hφ, hd, hInj, hF_pos, hC_pos, hpeb,
    ?_, ?_, measurable_exLensScorePosEst design lam F Dy σ θ₀,
    fun l c ↦ Filter.Eventually.of_forall (memLp_exLensScorePosEst design lam F Dy σ θ₀ · l c),
    continuousAt_integral_sq_exLensScorePosEst design hlam.ne' F Dy hσ hd,
    integral_exLensScorePosEst_eq design lam F Dy σ θ₀,
    hasFDerivAt_integral_exLensScorePosEst design hlam.ne' F Dy hσ hd hInj,
    fun l ↦ measurable_exLensScoreParamEst design lam F Dy σ θ₀ (l, 2),
    fun l ↦ Filter.Eventually.of_forall (memLp_exLensScoreParamEst design lam F Dy σ θ₀ · (l, 2)),
    fun l ↦ continuousAt_integral_sq_exLensScoreParamEst design hlam.ne' F Dy hσ hd (l, 2),
    fun l ↦ integral_exLensScoreParamEst_eq design lam F Dy σ θ₀ (l, 2),
    fun l ↦ hasFDerivAt_integral_exLensScoreParamEst design hlam.ne' F Dy hσ hd hInj (l, 2),
    fun l ↦ measurable_exLensScoreParamEst design lam F Dy σ θ₀ (l, 3),
    fun l ↦ Filter.Eventually.of_forall (memLp_exLensScoreParamEst design lam F Dy σ θ₀ · (l, 3)),
    fun l ↦ continuousAt_integral_sq_exLensScoreParamEst design hlam.ne' F Dy hσ hd (l, 3),
    fun l ↦ integral_exLensScoreParamEst_eq design lam F Dy σ θ₀ (l, 3),
    fun l ↦ hasFDerivAt_integral_exLensScoreParamEst design hlam.ne' F Dy hσ hd hInj (l, 3),
    hpeb_eq, by rw [← Real.sqrt_sq hpeb.le, hpeb_eq], ?_, ?_⟩
  · rw [distanceCRLB_def]
    exact Real.sqrt_pos.mpr (Finset.sum_pos (fun _ _ ↦ hF_inv_pos.diag_pos) ⟨0, Finset.mem_univ _⟩)
  · rw [angleCRLB_def]
    exact Real.sqrt_pos.mpr (Finset.sum_pos (fun _ _ ↦ hF_inv_pos.diag_pos) ⟨0, Finset.mem_univ _⟩)
  · rw [distanceCRLB_def, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ hF_inv_pos.diag_pos.le)]
    exact (integral_sq_sub_exLensScoreParamEst_eq design lam F Dy hσ hInj 2).symm
  · rw [angleCRLB_def, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ hF_inv_pos.diag_pos.le)]
    exact (integral_sq_sub_exLensScoreParamEst_eq design lam F Dy hσ hInj 3).symm

end Papers.arxiv_2012_11161

end
