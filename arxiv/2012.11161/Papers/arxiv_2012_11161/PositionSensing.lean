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
public import Papers.arxiv_2012_11161.ResponseDerivatives
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Theoretical Near-Field Localization Analysis: Slepian–Bangs FIM, PEB, and Polar CRLBs

This module formalizes Section IV-A ("Theoretical Localization Analysis") and the localization
metrics and polar Cramér–Rao bounds of Section VI-A of `arXiv:2012.11161v1` under standard Lean
axioms, together with counterexamples documenting Note 3.

## Main declarations

* `receiveSNR`, `exLensChannelOfRealParams`, `singleUEChannel_apply_eq_exLensChannelOfRealParams`,
  `exLensChannelFDeriv`, `hasFDerivAt_exLensChannelOfRealParams`, `exLensChannelFDeriv_reGain`,
  `exLensChannelFDeriv_imGain`, `exLensChannelFDeriv_dist`,
  `exLensChannelFDeriv_dist_of_alpha_ne_zero`, `exLensChannelFDeriv_angle`,
  `exLensChannelFDeriv_angle_of_alpha_ne_zero`, `hasLinearScoreOpAt_exLens`, `exLensFisherMatrix`,
  `exLensFisherMatrix_apply`, `posDef_exLensFisherMatrix_iff`.
* `polarToCartParams`, `polarToCartJacobian`, `polarToCartInvJacobian`,
  `polarToCartJacobian_mul_polarToCartInvJacobian`,
  `polarToCartInvJacobian_mul_polarToCartJacobian`, `hasFDerivAt_polarToCartParams`,
  `exLensCartFisherMatrix`, `posDef_exLensCartFisherMatrix`, `posDef_exLensCartFisherMatrix_inv`,
  `exLensCartFisherMatrix_inv`, `positionErrorBound`, `positionErrorBound_pos`,
  `positionErrorBound_sq_le_integral_sum_sq`, `positionErrorBound_le_sqrt_integral_sum_sq`.
* `distanceCRLB`, `distanceCRLB_sq_le_integral_sum_sq`, `angleCRLB`,
  `angleCRLB_sq_le_integral_sum_sq`, `sampleRMSE`, `channelNMSE`.
* `exists_exLens_fisherMatrix_posDef`, `paperComplexFIM3Col`, `paperComplexFIM3`,
  `complexGainMVUE`, `integral_complexGainMVUE_eq`, `integral_norm_complexGainMVUE_sub_sq`,
  `paperComplexFIM3_gain_inv_lt_mvue_mse`, `paperComplexFIM3_dist_inv_lt_exLensFisherMatrix_inv`.

## Source correspondence

* `paper.tex` (`arXiv:2012.11161v1`):
  - Section IV-A (`\label{ps}`, `\eqref{ha}`–`\eqref{peb}`, lines 587–701): `receiveSNR` through
    `positionErrorBound_le_sqrt_integral_sum_sq` and `exists_exLens_fisherMatrix_posDef`.
  - Section VI-A (`\label{nr}`, lines 1015–1022): `distanceCRLB`, `angleCRLB`, `sampleRMSE`,
    `channelNMSE`, and their Cramér–Rao theorems.

## Formalization Notes

* Note 3 (`paper.tex` `arXiv:2012.11161v1`, Section IV-A
  `\eqref{fim1}`–`\eqref{CRLB}`, lines 627–653, and Section VI-A lines 1015–1016):
  `\eqref{fim1}`–`\eqref{fim2}` defines a `3L × 3L` matrix treating `g_l ∈ ℂ` as one coordinate
  instead of `(Re g_l, Im g_l)`, `\eqref{CRLB}` compares scalar `𝔼{(η̂ - η)ᴴ(η̂ - η)}` with matrix
  `F⁻¹(η)`, and lines 1015–1016 index `CRLB(d)` and `CRLB(φ)` by `(2k - 1, 2k - 1)` and
  `(2k, 2k)`. On a 5-antenna ExLens channel where `paperComplexFIM3` and `exLensFisherMatrix` are
  both `PosDef`, `paperComplexFIM3_gain_inv_lt_mvue_mse` and
  `paperComplexFIM3_dist_inv_lt_exLensFisherMatrix_inv` prove strict CRLB underestimates.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped Topology InnerProductSpace Matrix ComplexOrder Interval

namespace Papers.arxiv_2012_11161

private lemma hasFDerivAt_pi_of_coord {E ι F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → ι → F}
    {L : E →L[ℝ] (ι → F)} {x : E}
    (h : ∀ i : ι, HasFDerivAt (fun y ↦ f y i) ((ContinuousLinearMap.proj i).comp L) x) :
    HasFDerivAt f L x := (hasFDerivAt_pi.mpr h).congr_fderiv (by ext v i; rfl)
private lemma hasFDerivAt_coord {ι : Type*} (i : ι) (x : ι → ℝ) :
    HasFDerivAt (fun y : ι → ℝ ↦ y i) (ContinuousLinearMap.proj (R := ℝ) i) x :=
  hasFDerivAt_apply i x
private lemma ofReal_sq_re_im (x : ℝ) : ((x : ℂ) ^ 2).re = x ^ 2 ∧ ((x : ℂ) ^ 2).im = 0 := by
  rw [← Complex.ofReal_pow]; exact ⟨Complex.ofReal_re _, Complex.ofReal_im _⟩
private lemma single_dot {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (v : ι → ℝ) :
    Pi.single i (1 : ℝ) ⬝ᵥ v = v i := by simp [dotProduct, Pi.single_apply]
private lemma single_dot_mulVec_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (i : ι) :
    Pi.single i (1 : ℝ) ⬝ᵥ (M *ᵥ Pi.single i (1 : ℝ)) = M i i := by
  simp [dotProduct, Matrix.mulVec, Pi.single_apply]

/-! ### 1. Receive SNR, Real-Parameterized Channel, and Slepian–Bangs Fisher Matrix -/

/-- Receive signal-to-noise ratio `10 \log_{10}(\|h\|^2 / (N_a \sigma^2))` in decibels. -/
def receiveSNR {Na : ℕ} (h : EuclideanSpace ℂ (Fin Na)) (σSq : ℝ) : ℝ :=
  10 * Real.logb 10 (‖h‖ ^ 2 / ((Na : ℝ) * σSq))
/-- Defining formula for `receiveSNR`. -/
theorem receiveSNR_def {Na : ℕ} (h : EuclideanSpace ℂ (Fin Na)) (σSq : ℝ) :
    receiveSNR h σSq = 10 * Real.logb 10 (‖h‖ ^ 2 / ((Na : ℝ) * σSq)) := by rfl

/-- Real-parameterized multi-path ExLens channel vector `h(θ)` for `θ : Fin L × Fin 4 → ℝ`, where
`θ (l, 0) = \mathrm{Re}\, g_l`, `θ (l, 1) = \mathrm{Im}\, g_l`, `θ (l, 2) = d_l`, and
`θ (l, 3) = φ_l`. -/
def exLensChannelOfRealParams {L : ℕ} (design : LensDesign) (lam F Dy : ℝ)
    (θ : Fin L × Fin 4 → ℝ) : Fin (discreteNumAntennas Dy lam) → ℂ := fun k ↦ ∑ l : Fin L,
  (⟨θ (l, 0), θ (l, 1)⟩ : ℂ) *
    arrayResponseEntry design lam F Dy (θ (l, 2)) (θ (l, 3)) (centeredAntennaIndex Dy lam k)
/-- Unapplied defining formula for `exLensChannelOfRealParams`. -/
theorem exLensChannelOfRealParams_def {L : ℕ} (design : LensDesign) (lam F Dy : ℝ)
    (θ : Fin L × Fin 4 → ℝ) : exLensChannelOfRealParams design lam F Dy θ = fun k ↦ ∑ l : Fin L,
      (⟨θ (l, 0), θ (l, 1)⟩ : ℂ) * arrayResponseEntry design lam F Dy (θ (l, 2)) (θ (l, 3))
        (centeredAntennaIndex Dy lam k) := by rfl
/-- Entrywise evaluation of `exLensChannelOfRealParams` at antenna index `k`. -/
@[simp, grind =]
theorem exLensChannelOfRealParams_apply {L : ℕ} (design : LensDesign) (lam F Dy : ℝ)
    (θ : Fin L × Fin 4 → ℝ) (k : Fin (discreteNumAntennas Dy lam)) :
    exLensChannelOfRealParams design lam F Dy θ k = ∑ l : Fin L,
      (⟨θ (l, 0), θ (l, 1)⟩ : ℂ) * arrayResponseEntry design lam F Dy (θ (l, 2)) (θ (l, 3))
        (centeredAntennaIndex Dy lam k) := by rfl

/-- Coordinatewise agreement between `singleUEChannel` and `exLensChannelOfRealParams`. -/
theorem singleUEChannel_apply_eq_exLensChannelOfRealParams {L : ℕ} (design : LensDesign)
    (lam F Dy : ℝ) (g : Fin L → ℂ) (d φ : Fin L → ℝ) (k : Fin (discreteNumAntennas Dy lam)) :
    singleUEChannel design lam F Dy g d φ k = exLensChannelOfRealParams design lam F Dy
      (fun p : Fin L × Fin 4 ↦ match p.2 with
        | 0 => (g p.1).re | 1 => (g p.1).im | 2 => d p.1 | 3 => φ p.1) k := by
  rw [singleUEChannel_def, exLensChannelOfRealParams_apply]
  have hsum : (∑ l : Fin L, g l • arrayResponseVec design lam F Dy (d l) (φ l)) k =
      ∑ l : Fin L, (g l • arrayResponseVec design lam F Dy (d l) (φ l)) k := by
    induction (Finset.univ : Finset (Fin L)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp only [Finset.sum_insert ha, PiLp.add_apply, ih]
  rw [hsum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [PiLp.smul_apply, smul_eq_mul, arrayResponseVec_apply]

/-- Canonical continuous linear Fréchet derivative of `exLensChannelOfRealParams` at `θ₀`. -/
def exLensChannelFDeriv {L : ℕ} (design : LensDesign) (lam F Dy : ℝ) (θ₀ : Fin L × Fin 4 → ℝ) :
    (Fin L × Fin 4 → ℝ) →L[ℝ] (Fin (discreteNumAntennas Dy lam) → ℂ) := ∑ l : Fin L,
  ((ContinuousLinearMap.proj (R := ℝ) (l, (0 : Fin 4))).smulRight (fun k ↦
      arrayResponseEntry design lam F Dy (θ₀ (l, 2)) (θ₀ (l, 3)) (centeredAntennaIndex Dy lam k)) +
    (ContinuousLinearMap.proj (R := ℝ) (l, (1 : Fin 4))).smulRight (fun k ↦ Complex.I *
      arrayResponseEntry design lam F Dy (θ₀ (l, 2)) (θ₀ (l, 3)) (centeredAntennaIndex Dy lam k)) +
    (ContinuousLinearMap.proj (R := ℝ) (l, (2 : Fin 4))).smulRight (fun k ↦
      (⟨θ₀ (l, 0), θ₀ (l, 1)⟩ : ℂ) * arrayResponseFirstDerivEntryD design lam F Dy (θ₀ (l, 2))
        (θ₀ (l, 3)) (centeredAntennaIndex Dy lam k)) +
    (ContinuousLinearMap.proj (R := ℝ) (l, (3 : Fin 4))).smulRight (fun k ↦
      (⟨θ₀ (l, 0), θ₀ (l, 1)⟩ : ℂ) * arrayResponseFirstDerivEntryPhi design lam F Dy (θ₀ (l, 2))
        (θ₀ (l, 3)) (centeredAntennaIndex Dy lam k)))
/-- Defining formula for `exLensChannelFDeriv`. -/
theorem exLensChannelFDeriv_def {L : ℕ} (design : LensDesign) (lam F Dy : ℝ)
    (θ₀ : Fin L × Fin 4 → ℝ) : exLensChannelFDeriv design lam F Dy θ₀ = ∑ l : Fin L,
      ((ContinuousLinearMap.proj (R := ℝ) (l, (0 : Fin 4))).smulRight (fun k ↦
          arrayResponseEntry design lam F Dy (θ₀ (l, 2)) (θ₀ (l, 3))
            (centeredAntennaIndex Dy lam k)) +
        (ContinuousLinearMap.proj (R := ℝ) (l, (1 : Fin 4))).smulRight (fun k ↦ Complex.I *
          arrayResponseEntry design lam F Dy (θ₀ (l, 2)) (θ₀ (l, 3))
            (centeredAntennaIndex Dy lam k)) +
        (ContinuousLinearMap.proj (R := ℝ) (l, (2 : Fin 4))).smulRight (fun k ↦
          (⟨θ₀ (l, 0), θ₀ (l, 1)⟩ : ℂ) * arrayResponseFirstDerivEntryD design lam F Dy (θ₀ (l, 2))
            (θ₀ (l, 3)) (centeredAntennaIndex Dy lam k)) +
        (ContinuousLinearMap.proj (R := ℝ) (l, (3 : Fin 4))).smulRight (fun k ↦
          (⟨θ₀ (l, 0), θ₀ (l, 1)⟩ : ℂ) * arrayResponseFirstDerivEntryPhi design lam F Dy (θ₀ (l, 2))
            (θ₀ (l, 3)) (centeredAntennaIndex Dy lam k))) := by rfl
/-- Entrywise evaluation of `exLensChannelFDeriv` along perturbation `v` at antenna index `k`. -/
@[simp, grind =]
theorem exLensChannelFDeriv_apply {L : ℕ} (design : LensDesign) (lam F Dy : ℝ)
    (θ₀ v : Fin L × Fin 4 → ℝ) (k : Fin (discreteNumAntennas Dy lam)) :
    exLensChannelFDeriv design lam F Dy θ₀ v k = ∑ l : Fin L,
      ((v (l, 0) : ℂ) * arrayResponseEntry design lam F Dy (θ₀ (l, 2)) (θ₀ (l, 3))
          (centeredAntennaIndex Dy lam k) +
        (v (l, 1) : ℂ) * (Complex.I * arrayResponseEntry design lam F Dy (θ₀ (l, 2)) (θ₀ (l, 3))
          (centeredAntennaIndex Dy lam k)) +
        (v (l, 2) : ℂ) * ((⟨θ₀ (l, 0), θ₀ (l, 1)⟩ : ℂ) * arrayResponseFirstDerivEntryD design lam F
          Dy (θ₀ (l, 2)) (θ₀ (l, 3)) (centeredAntennaIndex Dy lam k)) +
        (v (l, 3) : ℂ) * ((⟨θ₀ (l, 0), θ₀ (l, 1)⟩ : ℂ) *
          arrayResponseFirstDerivEntryPhi design lam F Dy (θ₀ (l, 2)) (θ₀ (l, 3))
            (centeredAntennaIndex Dy lam k))) := by
  rw [exLensChannelFDeriv_def]; simp [Finset.sum_apply, Complex.real_smul, add_assoc]

/-- Exact Fréchet derivative of `exLensChannelOfRealParams` at any `θ₀` with `lam ≠ 0` and
nonzero path distances `θ₀ (l, 2) ≠ 0`. -/
theorem hasFDerivAt_exLensChannelOfRealParams {L : ℕ} (design : LensDesign) {lam : ℝ}
    (hlam : lam ≠ 0) (F Dy : ℝ) {θ₀ : Fin L × Fin 4 → ℝ} (hd : ∀ l : Fin L, θ₀ (l, 2) ≠ 0) :
    HasFDerivAt (exLensChannelOfRealParams design lam F Dy)
      (exLensChannelFDeriv design lam F Dy θ₀) θ₀ := by
  refine hasFDerivAt_pi_of_coord fun k ↦ ?_
  let n := centeredAntennaIndex Dy lam k
  let hg : Fin L → (Fin L × Fin 4 → ℝ) →L[ℝ] ℂ := fun l ↦
    (ContinuousLinearMap.proj (R := ℝ) (l, (0 : Fin 4))).smulRight (1 : ℂ) +
      (ContinuousLinearMap.proj (R := ℝ) (l, (1 : Fin 4))).smulRight Complex.I
  have hghas : ∀ l : Fin L,
      HasFDerivAt (fun θ : Fin L × Fin 4 → ℝ ↦ (⟨θ (l, 0), θ (l, 1)⟩ : ℂ)) (hg l) θ₀ := fun l ↦
    (hg l).hasFDerivAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun θ ↦ by dsimp only [hg]; apply Complex.ext <;> simp)
  have hsum := HasFDerivAt.sum (u := (Finset.univ : Finset (Fin L))) fun l _ ↦
    (hghas l).mul ((hasFDerivAt_arrayResponseEntry design hlam F Dy (hd l) (θ₀ (l, 3)) n).comp θ₀
      ((hasFDerivAt_coord (l, (2 : Fin 4)) θ₀).prodMk (hasFDerivAt_coord (l, (3 : Fin 4)) θ₀)))
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun θ ↦ by
      simp [Finset.sum_apply, n])).congr_fderiv (ContinuousLinearMap.ext_iff.mpr fun v ↦ ?_)
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, exLensChannelFDeriv_apply, hg, n]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, Function.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    Complex.real_smul, smul_eq_mul]; ring

private lemma exLensChannelFDeriv_single {L : ℕ} (design : LensDesign) (lam F Dy : ℝ)
    (θ₀ : Fin L × Fin 4 → ℝ) (l : Fin L) (c : Fin 4) (k : Fin (discreteNumAntennas Dy lam)) :
    exLensChannelFDeriv design lam F Dy θ₀ (Pi.single (l, c) 1) k =
      let n := centeredAntennaIndex Dy lam k; let g := (⟨θ₀ (l, 0), θ₀ (l, 1)⟩ : ℂ)
      match c with
      | 0 => arrayResponseEntry design lam F Dy (θ₀ (l, 2)) (θ₀ (l, 3)) n
      | 1 => Complex.I * arrayResponseEntry design lam F Dy (θ₀ (l, 2)) (θ₀ (l, 3)) n
      | 2 => g * arrayResponseFirstDerivEntryD design lam F Dy (θ₀ (l, 2)) (θ₀ (l, 3)) n
      | 3 => g * arrayResponseFirstDerivEntryPhi design lam F Dy (θ₀ (l, 2)) (θ₀ (l, 3)) n := by
  rw [exLensChannelFDeriv_apply, Finset.sum_eq_single l]
  · fin_cases c <;> simp
  · intro m _ hm
    have hne : ∀ b : Fin 4, (m, b) ≠ (l, c) := fun _ h ↦ hm (congrArg Prod.fst h)
    simp [Pi.single_eq_of_ne (hne 0), Pi.single_eq_of_ne (hne 1),
      Pi.single_eq_of_ne (hne 2), Pi.single_eq_of_ne (hne 3)]
  · intro hmem; exact absurd (Finset.mem_univ l) hmem

/-- Evaluation of `exLensChannelFDeriv` along the real-gain basis vector `Pi.single (l, 0) 1`. -/
theorem exLensChannelFDeriv_reGain {L : ℕ} (design : LensDesign) (lam F Dy : ℝ)
    (θ₀ : Fin L × Fin 4 → ℝ) (l : Fin L) :
    exLensChannelFDeriv design lam F Dy θ₀ (Pi.single (l, 0) 1) = fun k ↦
      arrayResponseEntry design lam F Dy (θ₀ (l, 2)) (θ₀ (l, 3)) (centeredAntennaIndex Dy lam k) :=
  funext fun k ↦ exLensChannelFDeriv_single design lam F Dy θ₀ l 0 k
/-- Evaluation of `exLensChannelFDeriv` along imaginary-gain basis `Pi.single (l, 1) 1`. -/
theorem exLensChannelFDeriv_imGain {L : ℕ} (design : LensDesign) (lam F Dy : ℝ)
    (θ₀ : Fin L × Fin 4 → ℝ) (l : Fin L) :
    exLensChannelFDeriv design lam F Dy θ₀ (Pi.single (l, 1) 1) = fun k ↦ Complex.I *
      arrayResponseEntry design lam F Dy (θ₀ (l, 2)) (θ₀ (l, 3)) (centeredAntennaIndex Dy lam k) :=
  funext fun k ↦ exLensChannelFDeriv_single design lam F Dy θ₀ l 1 k
/-- Universal evaluation of `exLensChannelFDeriv` along the distance basis `Pi.single (l, 2) 1`. -/
theorem exLensChannelFDeriv_dist {L : ℕ} (design : LensDesign) (lam F Dy : ℝ)
    (θ₀ : Fin L × Fin 4 → ℝ) (l : Fin L) :
    exLensChannelFDeriv design lam F Dy θ₀ (Pi.single (l, 2) 1) = fun k ↦
      (⟨θ₀ (l, 0), θ₀ (l, 1)⟩ : ℂ) * arrayResponseFirstDerivEntryD design lam F Dy (θ₀ (l, 2))
        (θ₀ (l, 3)) (centeredAntennaIndex Dy lam k) :=
  funext fun k ↦ exLensChannelFDeriv_single design lam F Dy θ₀ l 2 k
/-- Closed-form evaluation of `exLensChannelFDeriv` along `Pi.single (l, 2) 1` via
`dArrayResponseEntry_dd_val` when the quadratic phase parameter is nonzero across the array. -/
theorem exLensChannelFDeriv_dist_of_alpha_ne_zero {L : ℕ} (design : LensDesign) {lam : ℝ}
    (hlam : lam ≠ 0) (F Dy : ℝ) {θ₀ : Fin L × Fin 4 → ℝ} {l : Fin L} (hd : θ₀ (l, 2) ≠ 0)
    (hα : ∀ k : Fin (discreteNumAntennas Dy lam),
      alphaParamOfSin design lam F (discreteSinTheta Dy lam (centeredAntennaIndex Dy lam k))
        (θ₀ (l, 2)) (θ₀ (l, 3)) ≠ 0) :
    exLensChannelFDeriv design lam F Dy θ₀ (Pi.single (l, 2) 1) = fun k ↦
      (⟨θ₀ (l, 0), θ₀ (l, 1)⟩ : ℂ) * dArrayResponseEntry_dd_val design lam F Dy (θ₀ (l, 2))
        (θ₀ (l, 3)) (centeredAntennaIndex Dy lam k) := by
  ext k; rw [congrFun (exLensChannelFDeriv_dist design lam F Dy θ₀ l) k,
    arrayResponseFirstDerivEntryD_eq_closed design hlam F Dy hd (θ₀ (l, 3)) _ (hα k)]
/-- Universal evaluation of `exLensChannelFDeriv` along the angle basis `Pi.single (l, 3) 1`. -/
theorem exLensChannelFDeriv_angle {L : ℕ} (design : LensDesign) (lam F Dy : ℝ)
    (θ₀ : Fin L × Fin 4 → ℝ) (l : Fin L) :
    exLensChannelFDeriv design lam F Dy θ₀ (Pi.single (l, 3) 1) = fun k ↦
      (⟨θ₀ (l, 0), θ₀ (l, 1)⟩ : ℂ) * arrayResponseFirstDerivEntryPhi design lam F Dy (θ₀ (l, 2))
        (θ₀ (l, 3)) (centeredAntennaIndex Dy lam k) :=
  funext fun k ↦ exLensChannelFDeriv_single design lam F Dy θ₀ l 3 k
/-- Closed-form evaluation of `exLensChannelFDeriv` along `Pi.single (l, 3) 1` via
`dArrayResponseEntry_dphi_val` when the quadratic phase parameter is nonzero across the array. -/
theorem exLensChannelFDeriv_angle_of_alpha_ne_zero {L : ℕ} (design : LensDesign) {lam : ℝ}
    (hlam : lam ≠ 0) (F Dy : ℝ) {θ₀ : Fin L × Fin 4 → ℝ} {l : Fin L} (hd : θ₀ (l, 2) ≠ 0)
    (hα : ∀ k : Fin (discreteNumAntennas Dy lam),
      alphaParamOfSin design lam F (discreteSinTheta Dy lam (centeredAntennaIndex Dy lam k))
        (θ₀ (l, 2)) (θ₀ (l, 3)) ≠ 0) :
    exLensChannelFDeriv design lam F Dy θ₀ (Pi.single (l, 3) 1) = fun k ↦
      (⟨θ₀ (l, 0), θ₀ (l, 1)⟩ : ℂ) * dArrayResponseEntry_dphi_val design lam F Dy (θ₀ (l, 2))
        (θ₀ (l, 3)) (centeredAntennaIndex Dy lam k) := by
  ext k; rw [congrFun (exLensChannelFDeriv_angle design lam F Dy θ₀ l) k,
    arrayResponseFirstDerivEntryPhi_eq_closed design hlam F Dy hd (θ₀ (l, 3)) _ (hα k)]

/-- Quadratic-mean differentiability of the proper complex Gaussian ExLens location model at `θ₀`
whenever `0 < σ`, `lam ≠ 0`, and `θ₀ (l, 2) ≠ 0` for all `l`. -/
theorem hasLinearScoreOpAt_exLens {L : ℕ} (design : LensDesign) {lam : ℝ} (hlam : lam ≠ 0)
    (F Dy : ℝ) {σ : ℝ} (hσ : 0 < σ) {θ₀ : Fin L × Fin 4 → ℝ} (hd : ∀ l : Fin L, θ₀ (l, 2) ≠ 0) :
    HasLinearScoreOpAt
      (properComplexGaussianLocationModel (exLensChannelOfRealParams design lam F Dy) σ) θ₀
      (complexGaussianScoreOp (exLensChannelOfRealParams design lam F Dy) σ
        (exLensChannelFDeriv design lam F Dy θ₀) θ₀) :=
  hasLinearScoreOpAt_properComplexGaussianLocationModel hσ
    (hasFDerivAt_exLensChannelOfRealParams design hlam F Dy hd)

/-- Real-parameter Slepian–Bangs Fisher information matrix of dimension `4L × 4L` on
`Fin L × Fin 4` (`(\mathrm{Re}\, g_l, \mathrm{Im}\, g_l, d_l, φ_l)`). -/
def exLensFisherMatrix {L : ℕ} (design : LensDesign) (lam F Dy σ : ℝ)
    (θ₀ : Fin L × Fin 4 → ℝ) : Matrix (Fin L × Fin 4) (Fin L × Fin 4) ℝ :=
  fisherMatrix (complexGaussianScoreOp (exLensChannelOfRealParams design lam F Dy) σ
    (exLensChannelFDeriv design lam F Dy θ₀) θ₀)
/-- Defining formula for `exLensFisherMatrix`. -/
theorem exLensFisherMatrix_def {L : ℕ} (design : LensDesign) (lam F Dy σ : ℝ)
    (θ₀ : Fin L × Fin 4 → ℝ) : exLensFisherMatrix design lam F Dy σ θ₀ =
      fisherMatrix (complexGaussianScoreOp (exLensChannelOfRealParams design lam F Dy) σ
        (exLensChannelFDeriv design lam F Dy θ₀) θ₀) := by rfl
/-- Slepian–Bangs entrywise inner-product formula for `exLensFisherMatrix` when `0 < σ`. -/
theorem exLensFisherMatrix_apply {L : ℕ} (design : LensDesign) (lam F Dy : ℝ) {σ : ℝ}
    (hσ : 0 < σ) (θ₀ : Fin L × Fin 4 → ℝ) (i j : Fin L × Fin 4) :
    exLensFisherMatrix design lam F Dy σ θ₀ i j =
      (2 / σ ^ 2) * ∑ k : Fin (discreteNumAntennas Dy lam),
        (star (exLensChannelFDeriv design lam F Dy θ₀ (Pi.single i 1) k) *
          exLensChannelFDeriv design lam F Dy θ₀ (Pi.single j 1) k).re :=
  fisherMatrix_complexGaussianScoreOp _ hσ (exLensChannelFDeriv design lam F Dy θ₀) θ₀ i j
/-- Characterization of strict positive definiteness of `exLensFisherMatrix` for `0 < σ`. -/
theorem posDef_exLensFisherMatrix_iff {L : ℕ} (design : LensDesign) (lam F Dy : ℝ) {σ : ℝ}
    (hσ : 0 < σ) (θ₀ : Fin L × Fin 4 → ℝ) :
    (exLensFisherMatrix design lam F Dy σ θ₀).PosDef ↔
      Function.Injective (exLensChannelFDeriv design lam F Dy θ₀) :=
  posDef_fisherMatrix_complexGaussianScoreOp_iff _ hσ (exLensChannelFDeriv design lam F Dy θ₀) θ₀

/-! ### 2. Polar-to-Cartesian Coordinate Transformation and Position Error Bound -/

/-- Polar-to-Cartesian parameter map sending `(\mathrm{Re}\, g_l, \mathrm{Im}\, g_l, d_l, φ_l)` to
`(\mathrm{Re}\, g_l, \mathrm{Im}\, g_l, -d_l \cos φ_l, d_l \sin φ_l)`. -/
def polarToCartParams {L : ℕ} (θ : Fin L × Fin 4 → ℝ) : Fin L × Fin 4 → ℝ := fun p ↦ match p.2 with
  | 0 => θ (p.1, 0) | 1 => θ (p.1, 1)
  | 2 => -θ (p.1, 2) * Real.cos (θ (p.1, 3)) | 3 => θ (p.1, 2) * Real.sin (θ (p.1, 3))
/-- Defining formula for `polarToCartParams`. -/
theorem polarToCartParams_def {L : ℕ} (θ : Fin L × Fin 4 → ℝ) : polarToCartParams θ = fun p ↦
    match p.2 with
    | 0 => θ (p.1, 0) | 1 => θ (p.1, 1)
    | 2 => -θ (p.1, 2) * Real.cos (θ (p.1, 3)) | 3 => θ (p.1, 2) * Real.sin (θ (p.1, 3)) := by rfl

/-- Block-diagonal Jacobian matrix `J = ∂ũ / ∂θ` of `polarToCartParams` at `θ₀`. -/
def polarToCartJacobian {L : ℕ} (θ₀ : Fin L × Fin 4 → ℝ) :
    Matrix (Fin L × Fin 4) (Fin L × Fin 4) ℝ := Matrix.of fun p q ↦ if p.1 = q.1 then
  let d := θ₀ (p.1, 2); let φ := θ₀ (p.1, 3)
  match p.2, q.2 with
  | 0, 0 => 1 | 1, 1 => 1 | 2, 2 => -Real.cos φ | 2, 3 => d * Real.sin φ
  | 3, 2 => Real.sin φ | 3, 3 => d * Real.cos φ | _, _ => 0 else 0
/-- Defining formula for `polarToCartJacobian`. -/
theorem polarToCartJacobian_def {L : ℕ} (θ₀ : Fin L × Fin 4 → ℝ) : polarToCartJacobian θ₀ =
    Matrix.of fun p q ↦ if p.1 = q.1 then
      let d := θ₀ (p.1, 2); let φ := θ₀ (p.1, 3)
      match p.2, q.2 with
      | 0, 0 => 1 | 1, 1 => 1 | 2, 2 => -Real.cos φ | 2, 3 => d * Real.sin φ
      | 3, 2 => Real.sin φ | 3, 3 => d * Real.cos φ | _, _ => 0 else 0 := by rfl

/-- Block-diagonal inverse Jacobian matrix `T = ∂θ / ∂ũ` at `θ₀`, where `x_l = -d_l \cos φ_l` and
`y_l = d_l \sin φ_l`. -/
def polarToCartInvJacobian {L : ℕ} (θ₀ : Fin L × Fin 4 → ℝ) :
    Matrix (Fin L × Fin 4) (Fin L × Fin 4) ℝ := Matrix.of fun p q ↦ if p.1 = q.1 then
  let d := θ₀ (p.1, 2); let φ := θ₀ (p.1, 3); let x := -d * Real.cos φ; let y := d * Real.sin φ
  match p.2, q.2 with
  | 0, 0 => 1 | 1, 1 => 1 | 2, 2 => x / d | 2, 3 => y / d
  | 3, 2 => y / d ^ 2 | 3, 3 => -x / d ^ 2 | _, _ => 0 else 0
/-- Defining formula for `polarToCartInvJacobian`. -/
theorem polarToCartInvJacobian_def {L : ℕ} (θ₀ : Fin L × Fin 4 → ℝ) : polarToCartInvJacobian θ₀ =
    Matrix.of fun p q ↦ if p.1 = q.1 then
      let d := θ₀ (p.1, 2); let φ := θ₀ (p.1, 3); let x := -d * Real.cos φ; let y := d * Real.sin φ
      match p.2, q.2 with
      | 0, 0 => 1 | 1, 1 => 1 | 2, 2 => x / d | 2, 3 => y / d
      | 3, 2 => y / d ^ 2 | 3, 3 => -x / d ^ 2 | _, _ => 0 else 0 := by rfl

/-- Right-inverse identity `polarToCartJacobian θ₀ * polarToCartInvJacobian θ₀ = 1` when
`θ₀ (l, 2) ≠ 0` for all `l`. -/
theorem polarToCartJacobian_mul_polarToCartInvJacobian {L : ℕ} {θ₀ : Fin L × Fin 4 → ℝ}
    (hd : ∀ l : Fin L, θ₀ (l, 2) ≠ 0) :
    polarToCartJacobian θ₀ * polarToCartInvJacobian θ₀ = 1 := by
  ext ⟨l, a⟩ ⟨l', b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  by_cases hll' : l = l'
  · subst hll'; rw [Finset.sum_eq_single l]
    · have hd_ne := hd l; have htrig := Real.sin_sq_add_cos_sq (θ₀ (l, 3))
      have hd_inv : θ₀ (l, 2) * (θ₀ (l, 2))⁻¹ = 1 := mul_inv_cancel₀ hd_ne
      fin_cases a <;> fin_cases b <;>
        simp only [polarToCartJacobian_def, polarToCartInvJacobian_def, Fin.sum_univ_four,
          Matrix.of_apply, ↓reduceIte, Fin.reduceFinMk, Fin.isValue, Prod.mk.injEq, Fin.reduceEq,
          and_false, mul_zero, zero_mul, mul_one, add_zero, zero_add] <;>
        simp only [div_eq_mul_inv]
      all_goals try (linear_combination (Real.cos (θ₀ (l, 3)) *
        Real.sin (θ₀ (l, 3)) * (θ₀ (l, 2) * (θ₀ (l, 2))⁻¹)) * hd_inv)
      · linear_combination (Real.cos (θ₀ (l, 3)) ^ 2) * hd_inv +
          (Real.sin (θ₀ (l, 3)) ^ 2 * (θ₀ (l, 2) * (θ₀ (l, 2))⁻¹ + 1)) * hd_inv + htrig
      · linear_combination (Real.sin (θ₀ (l, 3)) ^ 2) * hd_inv +
          (Real.cos (θ₀ (l, 3)) ^ 2 * (θ₀ (l, 2) * (θ₀ (l, 2))⁻¹ + 1)) * hd_inv + htrig
    · intro m _ hm; exact Finset.sum_eq_zero fun _ _ ↦ by
        simp [polarToCartJacobian_def, polarToCartInvJacobian_def, Ne.symm hm]
    · intro hmem; exact absurd (Finset.mem_univ l) hmem
  · have hne : (l, a) ≠ (l', b) := fun h ↦ hll' (congrArg Prod.fst h)
    rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
    refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
    by_cases hlm : l = m
    · subst hlm; simp [polarToCartJacobian_def, polarToCartInvJacobian_def, hll']
    · simp [polarToCartJacobian_def, hlm]

/-- Left-inverse identity `polarToCartInvJacobian θ₀ * polarToCartJacobian θ₀ = 1` when
`θ₀ (l, 2) ≠ 0` for all `l`. -/
theorem polarToCartInvJacobian_mul_polarToCartJacobian {L : ℕ} {θ₀ : Fin L × Fin 4 → ℝ}
    (hd : ∀ l : Fin L, θ₀ (l, 2) ≠ 0) :
    polarToCartInvJacobian θ₀ * polarToCartJacobian θ₀ = 1 :=
  mul_eq_one_comm.mp (polarToCartJacobian_mul_polarToCartInvJacobian hd)

/-- Fréchet differentiability of `polarToCartParams` with Jacobian `polarToCartJacobian θ₀`. -/
theorem hasFDerivAt_polarToCartParams {L : ℕ} (θ₀ : Fin L × Fin 4 → ℝ) :
    HasFDerivAt polarToCartParams
      (Matrix.toLin' (polarToCartJacobian θ₀)).toContinuousLinearMap θ₀ := by
  refine hasFDerivAt_pi_of_coord fun ⟨l, a⟩ ↦ ?_
  have hrow : ∀ (b : Fin 4) (v : Fin L × Fin 4 → ℝ),
      ((ContinuousLinearMap.proj (l, b)).comp
        (Matrix.toLin' (polarToCartJacobian θ₀)).toContinuousLinearMap) v =
        ∑ c : Fin 4, polarToCartJacobian θ₀ (l, b) (l, c) * v (l, c) := fun b v ↦ by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single l]
    · intro m _ hm; exact Finset.sum_eq_zero fun _ _ ↦ by
        simp [polarToCartJacobian_def, Ne.symm hm]
    · intro hmem; exact absurd (Finset.mem_univ l) hmem
  fin_cases a
  · exact (hasFDerivAt_coord (l, (0 : Fin 4)) θ₀).congr_fderiv
      (by ext v; rw [hrow]; simp [polarToCartJacobian_def, Fin.sum_univ_four])
  · exact (hasFDerivAt_coord (l, (1 : Fin 4)) θ₀).congr_fderiv
      (by ext v; rw [hrow]; simp [polarToCartJacobian_def, Fin.sum_univ_four])
  · have hcos := (Real.hasDerivAt_cos (θ₀ (l, 3))).comp_hasFDerivAt θ₀
      (hasFDerivAt_coord (l, (3 : Fin 4)) θ₀)
    refine ((hasFDerivAt_coord (l, (2 : Fin 4)) θ₀).neg.mul hcos).congr_fderiv ?_
    ext v; rw [hrow]; simp [polarToCartJacobian_def, Fin.sum_univ_four]; ring
  · have hsin := (Real.hasDerivAt_sin (θ₀ (l, 3))).comp_hasFDerivAt θ₀
      (hasFDerivAt_coord (l, (3 : Fin 4)) θ₀)
    refine ((hasFDerivAt_coord (l, (2 : Fin 4)) θ₀).mul hsin).congr_fderiv ?_
    ext v; rw [hrow]; simp [polarToCartJacobian_def, Fin.sum_univ_four]; ring

/-- Cartesian-coordinate Fisher information matrix `F(ũ) = Tᵀ F(η) T`. -/
def exLensCartFisherMatrix {L : ℕ} (design : LensDesign) (lam F Dy σ : ℝ)
    (θ₀ : Fin L × Fin 4 → ℝ) : Matrix (Fin L × Fin 4) (Fin L × Fin 4) ℝ :=
  (polarToCartInvJacobian θ₀)ᵀ * exLensFisherMatrix design lam F Dy σ θ₀ *
    polarToCartInvJacobian θ₀

/-- Defining formula for `exLensCartFisherMatrix`. -/
theorem exLensCartFisherMatrix_def {L : ℕ} (design : LensDesign) (lam F Dy σ : ℝ)
    (θ₀ : Fin L × Fin 4 → ℝ) : exLensCartFisherMatrix design lam F Dy σ θ₀ =
      (polarToCartInvJacobian θ₀)ᵀ * exLensFisherMatrix design lam F Dy σ θ₀ *
        polarToCartInvJacobian θ₀ := by rfl

private lemma posDef_isUnit_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) : IsUnit M.det := isUnit_iff_ne_zero.mpr hM.det_pos.ne'

/-- Strict positive definiteness of `exLensCartFisherMatrix` when `0 < σ`, `θ₀ (l, 2) ≠ 0` for all
`l`, and `exLensChannelFDeriv` is injective. -/
theorem posDef_exLensCartFisherMatrix {L : ℕ} (design : LensDesign) (lam F Dy : ℝ) {σ : ℝ}
    (hσ : 0 < σ) {θ₀ : Fin L × Fin 4 → ℝ} (hd : ∀ l : Fin L, θ₀ (l, 2) ≠ 0)
    (hInj : Function.Injective (exLensChannelFDeriv design lam F Dy θ₀)) :
    (exLensCartFisherMatrix design lam F Dy σ θ₀).PosDef := by
  have hI := (posDef_exLensFisherMatrix_iff design lam F Dy hσ θ₀).mpr hInj
  have hJT := polarToCartJacobian_mul_polarToCartInvJacobian hd
  have hstar (v : Fin L × Fin 4 → ℝ) : star v = v := rfl
  rw [exLensCartFisherMatrix_def, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · have hsym : (exLensFisherMatrix design lam F Dy σ θ₀)ᵀ =
        exLensFisherMatrix design lam F Dy σ θ₀ := hI.1
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hsym, Matrix.mul_assoc]
  · have hTx : polarToCartInvJacobian θ₀ *ᵥ x ≠ 0 := fun h0 ↦ hx (by
      calc x = (1 : Matrix _ _ ℝ) *ᵥ x := (Matrix.one_mulVec x).symm
        _ = (polarToCartJacobian θ₀ * polarToCartInvJacobian θ₀) *ᵥ x := by rw [hJT]
        _ = polarToCartJacobian θ₀ *ᵥ (polarToCartInvJacobian θ₀ *ᵥ x) :=
          (Matrix.mulVec_mulVec x _ _).symm
        _ = 0 := by rw [h0, Matrix.mulVec_zero])
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hI).2 hTx
    have hquad : star x ⬝ᵥ (((polarToCartInvJacobian θ₀)ᵀ *
          exLensFisherMatrix design lam F Dy σ θ₀ * polarToCartInvJacobian θ₀) *ᵥ x) =
        star (polarToCartInvJacobian θ₀ *ᵥ x) ⬝ᵥ
          (exLensFisherMatrix design lam F Dy σ θ₀ *ᵥ (polarToCartInvJacobian θ₀ *ᵥ x)) := by
      rw [hstar, hstar, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]
    rwa [hquad]

/-- Strict positive definiteness of `(exLensCartFisherMatrix design lam F Dy σ θ₀)⁻¹`. -/
theorem posDef_exLensCartFisherMatrix_inv {L : ℕ} (design : LensDesign) (lam F Dy : ℝ) {σ : ℝ}
    (hσ : 0 < σ) {θ₀ : Fin L × Fin 4 → ℝ} (hd : ∀ l : Fin L, θ₀ (l, 2) ≠ 0)
    (hInj : Function.Injective (exLensChannelFDeriv design lam F Dy θ₀)) :
    (exLensCartFisherMatrix design lam F Dy σ θ₀)⁻¹.PosDef :=
  (posDef_exLensCartFisherMatrix design lam F Dy hσ hd hInj).inv

/-- Exact inverse identity `F(ũ)⁻¹ = J F(η)⁻¹ Jᵀ` when `0 < σ`, `θ₀ (l, 2) ≠ 0`, and
`exLensChannelFDeriv` is injective. -/
theorem exLensCartFisherMatrix_inv {L : ℕ} (design : LensDesign) (lam F Dy : ℝ) {σ : ℝ}
    (hσ : 0 < σ) {θ₀ : Fin L × Fin 4 → ℝ} (hd : ∀ l : Fin L, θ₀ (l, 2) ≠ 0)
    (hInj : Function.Injective (exLensChannelFDeriv design lam F Dy θ₀)) :
    (exLensCartFisherMatrix design lam F Dy σ θ₀)⁻¹ =
      polarToCartJacobian θ₀ * (exLensFisherMatrix design lam F Dy σ θ₀)⁻¹ *
        (polarToCartJacobian θ₀)ᵀ := by
  let I_pol := exLensFisherMatrix design lam F Dy σ θ₀
  let T := polarToCartInvJacobian θ₀; let J := polarToCartJacobian θ₀
  have hI_pos : I_pol.PosDef := (posDef_exLensFisherMatrix_iff design lam F Dy hσ θ₀).mpr hInj
  have hTJ : T * J = 1 := polarToCartInvJacobian_mul_polarToCartJacobian hd
  have hJT_T : Tᵀ * Jᵀ = 1 := by
    rw [← Matrix.transpose_mul, polarToCartJacobian_mul_polarToCartInvJacobian hd,
      Matrix.transpose_one]
  refine Matrix.inv_eq_right_inv ?_
  calc (Tᵀ * I_pol * T) * (J * I_pol⁻¹ * Jᵀ)
      = Tᵀ * I_pol * (T * J) * I_pol⁻¹ * Jᵀ := by simp only [Matrix.mul_assoc]
    _ = Tᵀ * (I_pol * I_pol⁻¹) * Jᵀ := by rw [hTJ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = Tᵀ * Jᵀ := by rw [Matrix.mul_nonsing_inv _ (posDef_isUnit_det hI_pos), Matrix.mul_one]
    _ = 1 := hJT_T

/-- Position error bound `√(∑_{l=1}^L ([F⁻¹(ũ)]_{x_l, x_l} + [F⁻¹(ũ)]_{y_l, y_l}))`. -/
def positionErrorBound {L : ℕ} (design : LensDesign) (lam F Dy σ : ℝ)
    (θ₀ : Fin L × Fin 4 → ℝ) : ℝ :=
  Real.sqrt (∑ l : Fin L, ((exLensCartFisherMatrix design lam F Dy σ θ₀)⁻¹ (l, 2) (l, 2) +
    (exLensCartFisherMatrix design lam F Dy σ θ₀)⁻¹ (l, 3) (l, 3)))

/-- Defining formula for `positionErrorBound`. -/
theorem positionErrorBound_def {L : ℕ} (design : LensDesign) (lam F Dy σ : ℝ)
    (θ₀ : Fin L × Fin 4 → ℝ) : positionErrorBound design lam F Dy σ θ₀ = Real.sqrt (∑ l : Fin L,
      ((exLensCartFisherMatrix design lam F Dy σ θ₀)⁻¹ (l, 2) (l, 2) +
        (exLensCartFisherMatrix design lam F Dy σ θ₀)⁻¹ (l, 3) (l, 3))) := by rfl

/-- Nonnegativity of `positionErrorBound`. -/
theorem positionErrorBound_nonneg {L : ℕ} (design : LensDesign) (lam F Dy σ : ℝ)
    (θ₀ : Fin L × Fin 4 → ℝ) : 0 ≤ positionErrorBound design lam F Dy σ θ₀ := Real.sqrt_nonneg _

/-- Strict positivity of `positionErrorBound` for `0 < L`, `0 < σ`, nonzero path distances, and
injective channel derivative. -/
theorem positionErrorBound_pos {L : ℕ} (hL : 0 < L) (design : LensDesign) (lam F Dy : ℝ) {σ : ℝ}
    (hσ : 0 < σ) {θ₀ : Fin L × Fin 4 → ℝ} (hd : ∀ l : Fin L, θ₀ (l, 2) ≠ 0)
    (hInj : Function.Injective (exLensChannelFDeriv design lam F Dy θ₀)) :
    0 < positionErrorBound design lam F Dy σ θ₀ := by
  have hpos := posDef_exLensCartFisherMatrix_inv design lam F Dy hσ hd hInj
  rw [positionErrorBound_def]
  exact Real.sqrt_pos.mpr (Finset.sum_pos (fun l _ ↦ add_pos
    hpos.diag_pos hpos.diag_pos) ⟨⟨0, hL⟩, Finset.mem_univ _⟩)

/-- Squared Cramér–Rao position error bound: for any locally unbiased Cartesian position estimator
`uHat`, `positionErrorBound ^ 2 ≤ 𝔼_{θ₀}[∑_l ‖uHat_l(r) - u_l‖^2]`. -/
theorem positionErrorBound_sq_le_integral_sum_sq {L : ℕ} (design : LensDesign) {lam : ℝ}
    (hlam : lam ≠ 0) (F Dy : ℝ) {σ : ℝ} (hσ : 0 < σ) {θ₀ : Fin L × Fin 4 → ℝ}
    (hd : ∀ l : Fin L, θ₀ (l, 2) ≠ 0)
    (hInj : Function.Injective (exLensChannelFDeriv design lam F Dy θ₀))
    {uHat : (Fin (discreteNumAntennas Dy lam) → ℂ) → (Fin L → EuclideanSpace ℝ (Fin 2))}
    (hu_meas : ∀ (l : Fin L) (c : Fin 2), Measurable (fun r ↦ uHat r l c))
    (hu_lp : ∀ (l : Fin L) (c : Fin 2), ∀ᶠ θ in 𝓝 θ₀, MemLp (fun r ↦ uHat r l c) 2
      (properComplexGaussianLocationModel (exLensChannelOfRealParams design lam F Dy) σ θ))
    (hu_cont : ∀ (l : Fin L) (c : Fin 2) (i : Fin L × Fin 4), ContinuousAt (fun t : ℝ ↦
      ∫ r, uHat r l c ^ 2 ∂(properComplexGaussianLocationModel
        (exLensChannelOfRealParams design lam F Dy) σ (θ₀ + t • Pi.single i 1))) 0)
    (hu_unb : ∀ (l : Fin L) (c : Fin 2), ∫ r, uHat r l c
      ∂(properComplexGaussianLocationModel (exLensChannelOfRealParams design lam F Dy) σ θ₀) =
        sourcePoint (θ₀ (l, 2)) (θ₀ (l, 3)) c)
    (hu_deriv : ∀ (l : Fin L) (c : Fin 2), HasFDerivAt
      (fun θ ↦ ∫ r, uHat r l c ∂(properComplexGaussianLocationModel
        (exLensChannelOfRealParams design lam F Dy) σ θ))
      ((ContinuousLinearMap.proj (R := ℝ) (if c = 0 then (l, 2) else (l, 3))).comp
        (Matrix.toLin' (polarToCartJacobian θ₀)).toContinuousLinearMap) θ₀) :
    positionErrorBound design lam F Dy σ θ₀ ^ 2 ≤
      ∫ r, (∑ l : Fin L, ‖uHat r l - sourcePoint (θ₀ (l, 2)) (θ₀ (l, 3))‖ ^ 2)
        ∂(properComplexGaussianLocationModel (exLensChannelOfRealParams design lam F Dy) σ θ₀) := by
  let P := properComplexGaussianLocationModel (exLensChannelOfRealParams (L := L) design lam F Dy) σ
  have hDh := hasFDerivAt_exLensChannelOfRealParams design hlam F Dy hd
  let T_est : (Fin (discreteNumAntennas Dy lam) → ℂ) → (Fin L × Fin 2 → ℝ) :=
    fun r p ↦ uHat r p.1 p.2
  let φ_mean : (Fin L × Fin 4 → ℝ) → (Fin L × Fin 2 → ℝ) := fun θ p ↦ ∫ r, T_est r p ∂(P θ)
  have hmean : ∀ᶠ θ in 𝓝 θ₀, ∀ p : Fin L × Fin 2, ∫ r, T_est r p ∂(P θ) = φ_mean θ p :=
    Filter.Eventually.of_forall fun _ _ ↦ rfl
  let Dφ : (Fin L × Fin 4 → ℝ) →L[ℝ] (Fin L × Fin 2 → ℝ) := ContinuousLinearMap.pi fun p ↦
    (ContinuousLinearMap.proj (R := ℝ) (if p.2 = 0 then (p.1, 2) else (p.1, 3))).comp
      (Matrix.toLin' (polarToCartJacobian θ₀)).toContinuousLinearMap
  have hφ : HasFDerivAt φ_mean Dφ θ₀ := hasFDerivAt_pi.mpr fun p ↦ hu_deriv p.1 p.2
  have hcr := fun w : Fin L × Fin 2 → ℝ ↦
    dotProduct_mulVec_complexGaussian_fisherMatrix_inv_le_integral hσ hDh hInj
      (fun p ↦ hu_meas p.1 p.2) (fun p ↦ hu_lp p.1 p.2) (fun p i ↦ hu_cont p.1 p.2 i)
      hφ hmean w
  have hdiag : ∀ (l : Fin L) (c : Fin 2),
      let idx : Fin L × Fin 4 := if c = 0 then (l, 2) else (l, 3)
      (exLensCartFisherMatrix design lam F Dy σ θ₀)⁻¹ idx idx ≤
        ∫ r, (uHat r l c - sourcePoint (θ₀ (l, 2)) (θ₀ (l, 3)) c) ^ 2 ∂(P θ₀) := by
    intro l c idx
    have hw := hcr (Pi.single (l, c) (1 : ℝ)); dsimp only at hw; rw [← exLensFisherMatrix_def] at hw
    have hlhs : Pi.single (l, c) (1 : ℝ) ⬝ᵥ
        ((Matrix.of (fun p q ↦ Dφ (Pi.single q (1 : ℝ)) p) *
          (exLensFisherMatrix design lam F Dy σ θ₀)⁻¹ *
          (Matrix.of (fun p q ↦ Dφ (Pi.single q (1 : ℝ)) p))ᵀ) *ᵥ Pi.single (l, c) (1 : ℝ)) =
        (exLensCartFisherMatrix design lam F Dy σ θ₀)⁻¹ idx idx := by
      rw [single_dot_mulVec_single, exLensCartFisherMatrix_inv design lam F Dy hσ hd hInj]
      simp [Dφ, idx, Matrix.mul_apply, Matrix.transpose_apply, Matrix.toLin'_apply]
    have hrhs : ∀ r, (Pi.single (l, c) (1 : ℝ) ⬝ᵥ (T_est r - φ_mean θ₀)) ^ 2 =
        (uHat r l c - sourcePoint (θ₀ (l, 2)) (θ₀ (l, 3)) c) ^ 2 := fun r ↦ by
      rw [single_dot]; change (uHat r l c - φ_mean θ₀ (l, c)) ^ 2 = _
      dsimp only [φ_mean, T_est]; rw [hu_unb l c]
    rw [hlhs, integral_congr_ae (ae_of_all _ hrhs)] at hw; exact hw
  have hint_comp : ∀ (l : Fin L) (c : Fin 2),
      Integrable (fun r ↦ (uHat r l c - sourcePoint (θ₀ (l, 2)) (θ₀ (l, 3)) c) ^ 2) (P θ₀) :=
    fun l c ↦ ((hu_lp l c).self_of_nhds.sub (memLp_const _)).integrable_sq
  have hnorm_pt : ∀ (l : Fin L) r, ‖uHat r l - sourcePoint (θ₀ (l, 2)) (θ₀ (l, 3))‖ ^ 2 =
      (uHat r l 0 - sourcePoint (θ₀ (l, 2)) (θ₀ (l, 3)) 0) ^ 2 +
        (uHat r l 1 - sourcePoint (θ₀ (l, 2)) (θ₀ (l, 3)) 1) ^ 2 := fun l r ↦ by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [PiLp.sub_apply]
  have hint_norm : ∀ l : Fin L,
      Integrable (fun r ↦ ‖uHat r l - sourcePoint (θ₀ (l, 2)) (θ₀ (l, 3))‖ ^ 2) (P θ₀) :=
    fun l ↦ by simp_rw [hnorm_pt l]; exact (hint_comp l 0).add (hint_comp l 1)
  have hpos := posDef_exLensCartFisherMatrix_inv design lam F Dy hσ hd hInj
  have hnonneg : 0 ≤ ∑ l : Fin L, ((exLensCartFisherMatrix design lam F Dy σ θ₀)⁻¹ (l, 2) (l, 2) +
      (exLensCartFisherMatrix design lam F Dy σ θ₀)⁻¹ (l, 3) (l, 3)) :=
    Finset.sum_nonneg fun l _ ↦ add_nonneg (hpos.diag_pos).le (hpos.diag_pos).le
  rw [positionErrorBound_def, Real.sq_sqrt hnonneg, integral_finsetSum _ fun l _ ↦ hint_norm l]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  simp_rw [hnorm_pt l]; rw [integral_add (hint_comp l 0) (hint_comp l 1)]
  exact add_le_add (hdiag l 0) (hdiag l 1)

/-- Root-mean-square Cramér–Rao position error bound:
`positionErrorBound ≤ √(𝔼_{θ₀}[∑_l ‖uHat_l(r) - u_l‖^2])`. -/
theorem positionErrorBound_le_sqrt_integral_sum_sq {L : ℕ} (design : LensDesign) {lam : ℝ}
    (hlam : lam ≠ 0) (F Dy : ℝ) {σ : ℝ} (hσ : 0 < σ) {θ₀ : Fin L × Fin 4 → ℝ}
    (hd : ∀ l : Fin L, θ₀ (l, 2) ≠ 0)
    (hInj : Function.Injective (exLensChannelFDeriv design lam F Dy θ₀))
    {uHat : (Fin (discreteNumAntennas Dy lam) → ℂ) → (Fin L → EuclideanSpace ℝ (Fin 2))}
    (hu_meas : ∀ (l : Fin L) (c : Fin 2), Measurable (fun r ↦ uHat r l c))
    (hu_lp : ∀ (l : Fin L) (c : Fin 2), ∀ᶠ θ in 𝓝 θ₀, MemLp (fun r ↦ uHat r l c) 2
      (properComplexGaussianLocationModel (exLensChannelOfRealParams design lam F Dy) σ θ))
    (hu_cont : ∀ (l : Fin L) (c : Fin 2) (i : Fin L × Fin 4), ContinuousAt (fun t : ℝ ↦
      ∫ r, uHat r l c ^ 2 ∂(properComplexGaussianLocationModel
        (exLensChannelOfRealParams design lam F Dy) σ (θ₀ + t • Pi.single i 1))) 0)
    (hu_unb : ∀ (l : Fin L) (c : Fin 2), ∫ r, uHat r l c
      ∂(properComplexGaussianLocationModel (exLensChannelOfRealParams design lam F Dy) σ θ₀) =
        sourcePoint (θ₀ (l, 2)) (θ₀ (l, 3)) c)
    (hu_deriv : ∀ (l : Fin L) (c : Fin 2), HasFDerivAt
      (fun θ ↦ ∫ r, uHat r l c ∂(properComplexGaussianLocationModel
        (exLensChannelOfRealParams design lam F Dy) σ θ))
      ((ContinuousLinearMap.proj (R := ℝ) (if c = 0 then (l, 2) else (l, 3))).comp
        (Matrix.toLin' (polarToCartJacobian θ₀)).toContinuousLinearMap) θ₀) :
    positionErrorBound design lam F Dy σ θ₀ ≤
      Real.sqrt (∫ r, (∑ l : Fin L, ‖uHat r l - sourcePoint (θ₀ (l, 2)) (θ₀ (l, 3))‖ ^ 2)
        ∂(properComplexGaussianLocationModel
          (exLensChannelOfRealParams design lam F Dy) σ θ₀)) := by
  rw [← Real.sqrt_sq (positionErrorBound_nonneg design lam F Dy σ θ₀)]
  exact Real.sqrt_le_sqrt (positionErrorBound_sq_le_integral_sum_sq design hlam F Dy hσ hd
    hInj hu_meas hu_lp hu_cont hu_unb hu_deriv)

/-! ### 3. Polar Distance and Angle CRLBs and Monte Carlo Evaluation Metrics -/

private lemma coordCRLB_sq_le_integral_sum_sq {L : ℕ} (c : Fin 4) (design : LensDesign)
    {lam : ℝ} (hlam : lam ≠ 0) (F Dy : ℝ) {σ : ℝ} (hσ : 0 < σ) {θ₀ : Fin L × Fin 4 → ℝ}
    (hd : ∀ l : Fin L, θ₀ (l, 2) ≠ 0)
    (hInj : Function.Injective (exLensChannelFDeriv design lam F Dy θ₀))
    {est : (Fin (discreteNumAntennas Dy lam) → ℂ) → (Fin L → ℝ)}
    (hest_meas : ∀ l : Fin L, Measurable (fun r ↦ est r l))
    (hest_lp : ∀ l : Fin L, ∀ᶠ θ in 𝓝 θ₀, MemLp (fun r ↦ est r l) 2
      (properComplexGaussianLocationModel (exLensChannelOfRealParams design lam F Dy) σ θ))
    (hest_cont : ∀ (l : Fin L) (i : Fin L × Fin 4), ContinuousAt (fun t : ℝ ↦
      ∫ r, est r l ^ 2 ∂(properComplexGaussianLocationModel
        (exLensChannelOfRealParams design lam F Dy) σ (θ₀ + t • Pi.single i 1))) 0)
    (hest_unb : ∀ l : Fin L, ∫ r, est r l ∂(properComplexGaussianLocationModel
      (exLensChannelOfRealParams design lam F Dy) σ θ₀) = θ₀ (l, c))
    (hest_deriv : ∀ l : Fin L, HasFDerivAt
      (fun θ ↦ ∫ r, est r l ∂(properComplexGaussianLocationModel
        (exLensChannelOfRealParams design lam F Dy) σ θ))
      (ContinuousLinearMap.proj (R := ℝ) (l, c)) θ₀) :
    Real.sqrt (∑ l : Fin L, (exLensFisherMatrix design lam F Dy σ θ₀)⁻¹ (l, c) (l, c)) ^ 2 ≤
      ∫ r, (∑ l : Fin L, (est r l - θ₀ (l, c)) ^ 2)
        ∂(properComplexGaussianLocationModel (exLensChannelOfRealParams design lam F Dy) σ θ₀) := by
  let P := properComplexGaussianLocationModel (exLensChannelOfRealParams (L := L) design lam F Dy) σ
  have hDh := hasFDerivAt_exLensChannelOfRealParams design hlam F Dy hd
  let φ_mean : (Fin L × Fin 4 → ℝ) → (Fin L → ℝ) := fun θ l ↦ ∫ r, est r l ∂(P θ)
  have hmean : ∀ᶠ θ in 𝓝 θ₀, ∀ l : Fin L, ∫ r, est r l ∂(P θ) = φ_mean θ l :=
    Filter.Eventually.of_forall fun _ _ ↦ rfl
  let Dφ : (Fin L × Fin 4 → ℝ) →L[ℝ] (Fin L → ℝ) :=
    ContinuousLinearMap.pi fun l ↦ ContinuousLinearMap.proj (R := ℝ) (l, c)
  have hφ : HasFDerivAt φ_mean Dφ θ₀ := hasFDerivAt_pi.mpr hest_deriv
  have hcr := fun w : Fin L → ℝ ↦
    dotProduct_mulVec_complexGaussian_fisherMatrix_inv_le_integral hσ hDh hInj
      hest_meas hest_lp hest_cont hφ hmean w
  have hdiag : ∀ l : Fin L, (exLensFisherMatrix design lam F Dy σ θ₀)⁻¹ (l, c) (l, c) ≤
      ∫ r, (est r l - θ₀ (l, c)) ^ 2 ∂(P θ₀) := fun l ↦ by
    have hw := hcr (Pi.single l (1 : ℝ)); dsimp only at hw; rw [← exLensFisherMatrix_def] at hw
    have hlhs : Pi.single l (1 : ℝ) ⬝ᵥ (((Matrix.of fun a i ↦ Dφ (Pi.single i (1 : ℝ)) a) *
          (exLensFisherMatrix design lam F Dy σ θ₀)⁻¹ *
          (Matrix.of fun a i ↦ Dφ (Pi.single i (1 : ℝ)) a)ᵀ) *ᵥ Pi.single l (1 : ℝ)) =
        (exLensFisherMatrix design lam F Dy σ θ₀)⁻¹ (l, c) (l, c) := by
      rw [single_dot_mulVec_single]
      simp [Dφ, Matrix.mul_apply, Pi.single_apply]
    have hrhs : ∀ r, (Pi.single l (1 : ℝ) ⬝ᵥ (est r - φ_mean θ₀)) ^ 2 =
        (est r l - θ₀ (l, c)) ^ 2 := fun r ↦ by
      rw [single_dot]; change (est r l - φ_mean θ₀ l) ^ 2 = _; dsimp only [φ_mean]; rw [hest_unb l]
    rw [hlhs, integral_congr_ae (ae_of_all _ hrhs)] at hw; exact hw
  have hint : ∀ l : Fin L, Integrable (fun r ↦ (est r l - θ₀ (l, c)) ^ 2) (P θ₀) :=
    fun l ↦ ((hest_lp l).self_of_nhds.sub (memLp_const _)).integrable_sq
  have hpos := ((posDef_exLensFisherMatrix_iff design lam F Dy hσ θ₀).mpr hInj).inv
  have hnonneg : 0 ≤ ∑ l : Fin L, (exLensFisherMatrix design lam F Dy σ θ₀)⁻¹ (l, c) (l, c) :=
    Finset.sum_nonneg fun l _ ↦ (hpos.diag_pos).le
  rw [Real.sq_sqrt hnonneg, integral_finsetSum _ fun l _ ↦ hint l]
  exact Finset.sum_le_sum fun l _ ↦ hdiag l

/-- Polar distance Cramér–Rao lower bound `√(∑_{l=1}^L [I(θ₀)⁻¹]_{(l, 2), (l, 2)})`. -/
def distanceCRLB {L : ℕ} (design : LensDesign) (lam F Dy σ : ℝ) (θ₀ : Fin L × Fin 4 → ℝ) : ℝ :=
  Real.sqrt (∑ l : Fin L, (exLensFisherMatrix design lam F Dy σ θ₀)⁻¹ (l, 2) (l, 2))
/-- Defining formula for `distanceCRLB`. -/
theorem distanceCRLB_def {L : ℕ} (design : LensDesign) (lam F Dy σ : ℝ)
    (θ₀ : Fin L × Fin 4 → ℝ) : distanceCRLB design lam F Dy σ θ₀ =
      Real.sqrt (∑ l : Fin L, (exLensFisherMatrix design lam F Dy σ θ₀)⁻¹ (l, 2) (l, 2)) := by rfl
/-- Nonnegativity of `distanceCRLB`. -/
theorem distanceCRLB_nonneg {L : ℕ} (design : LensDesign) (lam F Dy σ : ℝ)
    (θ₀ : Fin L × Fin 4 → ℝ) : 0 ≤ distanceCRLB design lam F Dy σ θ₀ := Real.sqrt_nonneg _

/-- Squared Cramér–Rao bound for any locally unbiased distance estimator `dHat`. -/
theorem distanceCRLB_sq_le_integral_sum_sq {L : ℕ} (design : LensDesign) {lam : ℝ}
    (hlam : lam ≠ 0) (F Dy : ℝ) {σ : ℝ} (hσ : 0 < σ) {θ₀ : Fin L × Fin 4 → ℝ}
    (hd : ∀ l : Fin L, θ₀ (l, 2) ≠ 0)
    (hInj : Function.Injective (exLensChannelFDeriv design lam F Dy θ₀))
    {dHat : (Fin (discreteNumAntennas Dy lam) → ℂ) → (Fin L → ℝ)}
    (hd_meas : ∀ l : Fin L, Measurable (fun r ↦ dHat r l))
    (hd_lp : ∀ l : Fin L, ∀ᶠ θ in 𝓝 θ₀, MemLp (fun r ↦ dHat r l) 2
      (properComplexGaussianLocationModel (exLensChannelOfRealParams design lam F Dy) σ θ))
    (hd_cont : ∀ (l : Fin L) (i : Fin L × Fin 4), ContinuousAt (fun t : ℝ ↦
      ∫ r, dHat r l ^ 2 ∂(properComplexGaussianLocationModel
        (exLensChannelOfRealParams design lam F Dy) σ (θ₀ + t • Pi.single i 1))) 0)
    (hd_unb : ∀ l : Fin L, ∫ r, dHat r l ∂(properComplexGaussianLocationModel
      (exLensChannelOfRealParams design lam F Dy) σ θ₀) = θ₀ (l, 2))
    (hd_deriv : ∀ l : Fin L, HasFDerivAt
      (fun θ ↦ ∫ r, dHat r l ∂(properComplexGaussianLocationModel
        (exLensChannelOfRealParams design lam F Dy) σ θ))
      (ContinuousLinearMap.proj (R := ℝ) (l, 2)) θ₀) :
    distanceCRLB design lam F Dy σ θ₀ ^ 2 ≤
      ∫ r, (∑ l : Fin L, (dHat r l - θ₀ (l, 2)) ^ 2)
        ∂(properComplexGaussianLocationModel (exLensChannelOfRealParams design lam F Dy) σ θ₀) :=
  coordCRLB_sq_le_integral_sum_sq 2 design hlam F Dy hσ hd hInj hd_meas hd_lp hd_cont hd_unb
    hd_deriv

/-- Polar angle Cramér–Rao lower bound `√(∑_{l=1}^L [I(θ₀)⁻¹]_{(l, 3), (l, 3)})`. -/
def angleCRLB {L : ℕ} (design : LensDesign) (lam F Dy σ : ℝ) (θ₀ : Fin L × Fin 4 → ℝ) : ℝ :=
  Real.sqrt (∑ l : Fin L, (exLensFisherMatrix design lam F Dy σ θ₀)⁻¹ (l, 3) (l, 3))
/-- Defining formula for `angleCRLB`. -/
theorem angleCRLB_def {L : ℕ} (design : LensDesign) (lam F Dy σ : ℝ)
    (θ₀ : Fin L × Fin 4 → ℝ) : angleCRLB design lam F Dy σ θ₀ =
      Real.sqrt (∑ l : Fin L, (exLensFisherMatrix design lam F Dy σ θ₀)⁻¹ (l, 3) (l, 3)) := by rfl
/-- Nonnegativity of `angleCRLB`. -/
theorem angleCRLB_nonneg {L : ℕ} (design : LensDesign) (lam F Dy σ : ℝ)
    (θ₀ : Fin L × Fin 4 → ℝ) : 0 ≤ angleCRLB design lam F Dy σ θ₀ := Real.sqrt_nonneg _

/-- Squared Cramér–Rao bound for any locally unbiased angle estimator `phiHat`. -/
theorem angleCRLB_sq_le_integral_sum_sq {L : ℕ} (design : LensDesign) {lam : ℝ}
    (hlam : lam ≠ 0) (F Dy : ℝ) {σ : ℝ} (hσ : 0 < σ) {θ₀ : Fin L × Fin 4 → ℝ}
    (hd : ∀ l : Fin L, θ₀ (l, 2) ≠ 0)
    (hInj : Function.Injective (exLensChannelFDeriv design lam F Dy θ₀))
    {phiHat : (Fin (discreteNumAntennas Dy lam) → ℂ) → (Fin L → ℝ)}
    (hphi_meas : ∀ l : Fin L, Measurable (fun r ↦ phiHat r l))
    (hphi_lp : ∀ l : Fin L, ∀ᶠ θ in 𝓝 θ₀, MemLp (fun r ↦ phiHat r l) 2
      (properComplexGaussianLocationModel (exLensChannelOfRealParams design lam F Dy) σ θ))
    (hphi_cont : ∀ (l : Fin L) (i : Fin L × Fin 4), ContinuousAt (fun t : ℝ ↦
      ∫ r, phiHat r l ^ 2 ∂(properComplexGaussianLocationModel
        (exLensChannelOfRealParams design lam F Dy) σ (θ₀ + t • Pi.single i 1))) 0)
    (hphi_unb : ∀ l : Fin L, ∫ r, phiHat r l ∂(properComplexGaussianLocationModel
      (exLensChannelOfRealParams design lam F Dy) σ θ₀) = θ₀ (l, 3))
    (hphi_deriv : ∀ l : Fin L, HasFDerivAt
      (fun θ ↦ ∫ r, phiHat r l ∂(properComplexGaussianLocationModel
        (exLensChannelOfRealParams design lam F Dy) σ θ))
      (ContinuousLinearMap.proj (R := ℝ) (l, 3)) θ₀) :
    angleCRLB design lam F Dy σ θ₀ ^ 2 ≤
      ∫ r, (∑ l : Fin L, (phiHat r l - θ₀ (l, 3)) ^ 2)
        ∂(properComplexGaussianLocationModel (exLensChannelOfRealParams design lam F Dy) σ θ₀) :=
  coordCRLB_sq_le_integral_sum_sq 3 design hlam F Dy hσ hd hInj hphi_meas hphi_lp hphi_cont
    hphi_unb hphi_deriv

/-- Sample root-mean-square error `√((∑_{i=1}^T ‖xHat_i - x‖^2) / T)` across `T` trials. -/
def sampleRMSE {E : Type*} [SeminormedAddCommGroup E] {T : ℕ} (x : E) (xHat : Fin T → E) : ℝ :=
  Real.sqrt ((∑ i : Fin T, ‖xHat i - x‖ ^ 2) / (T : ℝ))
/-- Defining formula for `sampleRMSE`. -/
theorem sampleRMSE_def {E : Type*} [SeminormedAddCommGroup E] {T : ℕ} (x : E) (xHat : Fin T → E) :
    sampleRMSE x xHat = Real.sqrt ((∑ i : Fin T, ‖xHat i - x‖ ^ 2) / (T : ℝ)) := by rfl
/-- Nonnegativity of `sampleRMSE`. -/
theorem sampleRMSE_nonneg {E : Type*} [SeminormedAddCommGroup E] {T : ℕ} (x : E)
    (xHat : Fin T → E) : 0 ≤ sampleRMSE x xHat := Real.sqrt_nonneg _
/-- Sample normalized mean-square channel estimation error
`(∑_{i=1}^T ‖h - hHat_i‖^2 / ‖h‖^2) / T`. -/
def channelNMSE {Na T : ℕ} (h : EuclideanSpace ℂ (Fin Na))
    (hHat : Fin T → EuclideanSpace ℂ (Fin Na)) : ℝ :=
  (∑ i : Fin T, ‖h - hHat i‖ ^ 2 / ‖h‖ ^ 2) / (T : ℝ)
/-- Defining formula for `channelNMSE`. -/
theorem channelNMSE_def {Na T : ℕ} (h : EuclideanSpace ℂ (Fin Na))
    (hHat : Fin T → EuclideanSpace ℂ (Fin Na)) :
    channelNMSE h hHat = (∑ i : Fin T, ‖h - hHat i‖ ^ 2 / ‖h‖ ^ 2) / (T : ℝ) := by rfl
/-- Nonnegativity of `channelNMSE`. -/
theorem channelNMSE_nonneg {Na T : ℕ} (h : EuclideanSpace ℂ (Fin Na))
    (hHat : Fin T → EuclideanSpace ℂ (Fin Na)) : 0 ≤ channelNMSE h hHat :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _))
    (Nat.cast_nonneg T)

/-! ### 4. Symmetries at Broadside Incidence and Concrete 5-Antenna Witness -/

private lemma discreteSinTheta_neg (Dy lam : ℝ) (n : ℤ) :
    discreteSinTheta Dy lam (-n) = -discreteSinTheta Dy lam n := by
  rw [discreteSinTheta_def, discreteSinTheta_def]; push_cast; ring
private lemma alphaParamOfSin_neg_phi_zero (design : LensDesign) (lam F v d : ℝ) :
    alphaParamOfSin design lam F (-v) d 0 = alphaParamOfSin design lam F v d 0 := by
  rw [alphaParamOfSin_def, alphaParamOfSin_def]; ring
private lemma betaParamOfSin_neg_phi_zero (lam v : ℝ) :
    betaParamOfSin lam (-v) 0 = -betaParamOfSin lam v 0 := by
  rw [betaParamOfSin_def, betaParamOfSin_def, Real.sin_zero]; ring
private lemma integral_even_symm (a : ℝ) {f g : ℝ → ℂ} (hfg : ∀ y, f y = g (-y)) :
    ∫ y in (-a)..a, f y = ∫ y in (-a)..a, g y := by
  have hcomp := intervalIntegral.integral_comp_neg (a := -a) (b := a) g
  rw [neg_neg] at hcomp; exact (intervalIntegral.integral_congr fun y _ ↦ hfg y).trans hcomp
private lemma arrayResponseEntry_neg_phi_zero (design : LensDesign) (lam F Dy d : ℝ) (n : ℤ) :
    arrayResponseEntry design lam F Dy d 0 (-n) = arrayResponseEntry design lam F Dy d 0 n := by
  rw [arrayResponseEntry_def, arrayResponseEntry_def, arrayResponseClosedOfSin_def,
    arrayResponseClosedOfSin_def, ← jaIntegral_eq_jaClosed_all, ← jaIntegral_eq_jaClosed_all,
    jaIntegral_def, jaIntegral_def, discreteSinTheta_neg, alphaParamOfSin_neg_phi_zero,
    betaParamOfSin_neg_phi_zero, show -Dy / 2 = -(Dy / 2) by ring]
  exact integral_even_symm (Dy / 2) fun y ↦ by congr 2; push_cast; ring
private lemma arrayResponseFirstDerivEntryD_neg_phi_zero (design : LensDesign) (lam F Dy d : ℝ)
    (n : ℤ) : arrayResponseFirstDerivEntryD design lam F Dy d 0 (-n) =
      arrayResponseFirstDerivEntryD design lam F Dy d 0 n := by
  rw [arrayResponseFirstDerivEntryD_def, arrayResponseFirstDerivEntryD_def,
    discreteSinTheta_neg, alphaParamOfSin_neg_phi_zero, betaParamOfSin_neg_phi_zero,
    show -Dy / 2 = -(Dy / 2) by ring]
  exact integral_even_symm (Dy / 2) fun y ↦ by push_cast; ring_nf
private lemma arrayResponseFirstDerivEntryPhi_neg_phi_zero (design : LensDesign) (lam F Dy d : ℝ)
    (n : ℤ) : arrayResponseFirstDerivEntryPhi design lam F Dy d 0 (-n) =
      -arrayResponseFirstDerivEntryPhi design lam F Dy d 0 n := by
  rw [arrayResponseFirstDerivEntryPhi_def, arrayResponseFirstDerivEntryPhi_def,
    discreteSinTheta_neg, alphaParamOfSin_neg_phi_zero, betaParamOfSin_neg_phi_zero,
    ← intervalIntegral.integral_neg, show -Dy / 2 = -(Dy / 2) by ring]
  refine integral_even_symm (Dy / 2) fun y ↦ ?_
  simp only [mul_zero, Real.sin_zero, zero_div, zero_mul, zero_add, Real.cos_zero, mul_one]
  push_cast; ring_nf
private lemma centeredAntennaIndex_rev (Dy lam : ℝ) (k : Fin (discreteNumAntennas Dy lam)) :
    centeredAntennaIndex Dy lam (Fin.rev k) = -centeredAntennaIndex Dy lam k := by
  rw [centeredAntennaIndex_def, centeredAntennaIndex_def, Fin.val_rev]
  have hna := discreteNumAntennas_def Dy lam; have hk := k.2; omega
private lemma inner_even_odd_eq_zero {Dy lam : ℝ}
    {u v : EuclideanSpace ℂ (Fin (discreteNumAntennas Dy lam))}
    (hu : ∀ k, u (Fin.rev k) = u k) (hv : ∀ k, v (Fin.rev k) = -v k) : inner ℂ u v = 0 := by
  have hsum : inner ℂ u v = -inner ℂ u v := by
    rw [PiLp.inner_apply, ← Finset.sum_neg_distrib]
    conv_lhs => rw [← Equiv.sum_comp Fin.revPerm (fun i ↦ inner ℂ (u i) (v i))]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [Fin.revPerm_apply, hu k, hv k]
  linear_combination (1 / 2 : ℂ) * hsum
private lemma inner_arrayResponseVec_firstDerivPhi_phi_zero (design : LensDesign)
    (lam F Dy d : ℝ) : inner ℂ (arrayResponseVec design lam F Dy d 0)
      (arrayResponseFirstDerivVecPhi design lam F Dy d 0) = 0 :=
  inner_even_odd_eq_zero
    (fun k ↦ by simp [centeredAntennaIndex_rev, arrayResponseEntry_neg_phi_zero])
    (fun k ↦ by simp [centeredAntennaIndex_rev, arrayResponseFirstDerivEntryPhi_neg_phi_zero])
private lemma inner_firstDerivD_firstDerivPhi_phi_zero (design : LensDesign) (lam F Dy d : ℝ) :
    inner ℂ (arrayResponseFirstDerivVecD design lam F Dy d 0)
      (arrayResponseFirstDerivVecPhi design lam F Dy d 0) = 0 :=
  inner_even_odd_eq_zero
    (fun k ↦ by simp [centeredAntennaIndex_rev, arrayResponseFirstDerivEntryD_neg_phi_zero])
    (fun k ↦ by simp [centeredAntennaIndex_rev, arrayResponseFirstDerivEntryPhi_neg_phi_zero])
private lemma discreteN_two_one : discreteN 2 1 = 2 := by
  rw [discreteN_def, div_one]; exact_mod_cast Nat.floor_natCast 2
private lemma discreteNumAntennas_two_one : discreteNumAntennas 2 1 = 5 := by
  rw [discreteNumAntennas_def, discreteN_two_one]
private lemma witness_params_one :
    alphaParamOfSin .design1 1 20 (discreteSinTheta 2 1 1) 80 0 = 0 ∧
      betaParamOfSin 1 (discreteSinTheta 2 1 1) 0 = 1 / 2 := by
  have hv : discreteSinTheta 2 1 1 = 1 / 2 := by
    rw [discreteSinTheta_def, discreteN_two_one]; norm_num
  exact ⟨by rw [hv, alphaParamOfSin_def, lensCurvatureParam_design1, Real.cos_zero]; ring,
    by rw [hv, betaParamOfSin_def, Real.sin_zero]; ring⟩
private lemma witness_params_zero :
    alphaParamOfSin .design1 1 20 (discreteSinTheta 2 1 0) 80 0 = -Real.pi / 80 ∧
      betaParamOfSin 1 (discreteSinTheta 2 1 0) 0 = 0 := by
  have hv : discreteSinTheta 2 1 0 = 0 := by simp [discreteSinTheta_def]
  exact ⟨by rw [hv, alphaParamOfSin_def, lensCurvatureParam_design1, Real.cos_zero]; ring,
    by rw [hv, betaParamOfSin_def, Real.sin_zero]; ring⟩
private lemma witness_entry_one : arrayResponseEntry .design1 1 20 2 80 0 1 = 0 := by
  rw [arrayResponseEntry_def, arrayResponseClosedOfSin_def, witness_params_one.1,
    witness_params_one.2, jaClosed_zero, show Real.pi * 2 * (1 / 2) = Real.pi by ring,
    Real.sinc_of_ne_zero Real.pi_ne_zero, Real.sin_pi]; simp
private lemma exp_neg_I_mul_pi : Complex.exp (-Complex.I * (Real.pi : ℂ)) = -1 := by
  rw [show -Complex.I * (Real.pi : ℂ) = -(Real.pi * Complex.I) by ring,
    Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
private lemma exp_I_mul_pi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
  rw [mul_comm, Complex.exp_pi_mul_I]
private lemma hasDerivAt_neg_I_pi_mul (y : ℝ) :
    HasDerivAt (fun u : ℝ ↦ -Complex.I * ((Real.pi * u : ℝ) : ℂ))
      (-Complex.I * (Real.pi : ℂ)) y := by
  have hr : HasDerivAt (fun u : ℝ ↦ Real.pi * u) Real.pi y := by
    simpa using (hasDerivAt_id y).const_mul Real.pi
  exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y hr).const_mul (-Complex.I)

private lemma witness_dphi_entry_one :
    arrayResponseFirstDerivEntryPhi .design1 1 20 2 80 0 1 = 4 := by
  rw [arrayResponseFirstDerivEntryPhi_def, witness_params_one.1, witness_params_one.2]
  let K : ℝ → ℂ := fun y ↦ (2 * Complex.I / (Real.pi : ℂ) - 2 * (y : ℂ)) *
    Complex.exp (-Complex.I * ((Real.pi * y : ℝ) : ℂ))
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hder : ∀ y ∈ Set.uIcc (-2 / 2 : ℝ) (2 / 2 : ℝ), HasDerivAt K
      (Complex.I * ((Real.pi * Real.sin (2 * 0) / (1 * 80) * y ^ 2 +
        2 * Real.pi * Real.cos 0 / 1 * y : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((0 * y ^ 2 - 2 * Real.pi * (1 / 2) * y : ℝ) : ℂ))) y := by
    intro y _
    have h1 : HasDerivAt (fun u : ℝ ↦ 2 * Complex.I / (Real.pi : ℂ) - 2 * (u : ℂ)) (-2 : ℂ) y := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).const_mul (2 : ℂ)).const_sub
        (2 * Complex.I / (Real.pi : ℂ))
    refine (h1.mul (hasDerivAt_neg_I_pi_mul y).cexp).congr_deriv ?_
    simp only [mul_zero, Real.sin_zero, zero_div, zero_mul, zero_add, Real.cos_zero, mul_one,
      div_one]
    have hexp : Complex.exp (-Complex.I * ((Real.pi * y : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((-Real.pi * y : ℝ) : ℂ)) := by congr 1; push_cast; ring
    rw [show (0 - 2 * Real.pi * (1 / 2) * y : ℝ) = -Real.pi * y by ring, hexp]
    push_cast; field_simp [hpi]; ring_nf; simp [Complex.I_sq]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  dsimp only [K]; rw [show (-2 / 2 : ℝ) = -1 by norm_num, show (2 / 2 : ℝ) = 1 by norm_num]
  simp only [mul_one, mul_neg, Complex.ofReal_one, Complex.ofReal_neg, sub_neg_eq_add]
  rw [exp_neg_I_mul_pi, show -(-Complex.I * (Real.pi : ℂ)) = Complex.I * (Real.pi : ℂ) by ring,
    exp_I_mul_pi]; ring

private lemma witness_dd_entry_one :
    arrayResponseFirstDerivEntryD .design1 1 20 2 80 0 1 =
      -Complex.I / (1600 * (Real.pi : ℂ)) := by
  rw [arrayResponseFirstDerivEntryD_def, witness_params_one.1, witness_params_one.2]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  let c : ℂ := Complex.I / (6400 * (Real.pi : ℂ) ^ 2)
  let M : ℝ → ℂ := fun y ↦ c *
    ((Complex.I * (Real.pi : ℂ) ^ 2 * (y : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * (y : ℂ) -
        2 * Complex.I) * Complex.exp (-Complex.I * ((Real.pi * y : ℝ) : ℂ)))
  have hder : ∀ y ∈ Set.uIcc (-2 / 2 : ℝ) (2 / 2 : ℝ), HasDerivAt M
      (Complex.I * ((Real.pi * Real.cos 0 ^ 2 / (1 * 80 ^ 2) * y ^ 2 : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((0 * y ^ 2 - 2 * Real.pi * (1 / 2) * y : ℝ) : ℂ))) y := by
    intro y _
    have hu2 : HasDerivAt (fun u : ℝ ↦ (u : ℂ) ^ 2) (2 * (y : ℂ)) y :=
      ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_pow 2 y)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun u ↦ (Complex.ofReal_pow u 2).symm)).congr_deriv
        (by simp [pow_one])
    have hu1 : HasDerivAt (fun u : ℝ ↦ 2 * (Real.pi : ℂ) * (u : ℂ)) (2 * (Real.pi : ℂ)) y := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul (2 * (Real.pi : ℂ))
    have hpoly := ((hu2.const_mul (Complex.I * (Real.pi : ℂ) ^ 2)).add hu1).sub_const
      (2 * Complex.I)
    refine ((hpoly.mul (hasDerivAt_neg_I_pi_mul y).cexp).const_mul c).congr_deriv ?_
    simp only [Real.cos_zero, one_pow, mul_one, one_mul, zero_mul, zero_sub, Pi.add_apply]
    have hexp : Complex.exp (-Complex.I * ((Real.pi * y : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((-Real.pi * y : ℝ) : ℂ)) := by congr 1; push_cast; ring
    rw [show (-(2 * Real.pi * (1 / 2) * y) : ℝ) = -Real.pi * y by ring, hexp]
    dsimp only [c]; push_cast; field_simp [hpi]; ring_nf; rw [Complex.I_sq]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  dsimp only [M, c]; rw [show (-2 / 2 : ℝ) = -1 by norm_num, show (2 / 2 : ℝ) = 1 by norm_num]
  simp only [mul_one, mul_neg, Complex.ofReal_one, Complex.ofReal_neg]
  rw [exp_neg_I_mul_pi, show -(-Complex.I * (Real.pi : ℂ)) = Complex.I * (Real.pi : ℂ) by ring,
    exp_I_mul_pi]; field_simp [hpi]; ring

private lemma integral_sq_neg_one_one : ∫ y in (-1 : ℝ)..1, y ^ 2 = 2 / 3 := by
  rw [integral_pow]; norm_num
private lemma norm_exp_I_mul_sub_one_le (x : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) - 1‖ ≤ |x| := by
  simpa only [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := x)
private lemma norm_integral_neg_one_one_le {f : ℝ → ℂ} {g : ℝ → ℝ} (hg : Continuous g)
    (h : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ‖f y‖ ≤ g y) :
    ‖∫ y in (-1 : ℝ)..1, f y‖ ≤ ∫ y in (-1 : ℝ)..1, g y :=
  intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
    (ae_of_all _ fun y hy ↦ h y ⟨hy.1.le, hy.2⟩) (hg.intervalIntegrable _ _)
private lemma norm_integral_I_sq_exp_le (φ : ℝ → ℝ) :
    ‖∫ y in (-1 : ℝ)..1, Complex.I * ((y ^ 2 : ℝ) : ℂ) *
      Complex.exp (Complex.I * (φ y : ℂ))‖ ≤ 2 / 3 := by
  calc _ ≤ ∫ y in (-1 : ℝ)..1, y ^ 2 := norm_integral_neg_one_one_le (continuous_pow 2) fun y _ ↦ by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, mul_comm Complex.I,
          Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_sq]
    _ = 2 / 3 := integral_sq_neg_one_one
private lemma witness_entry_zero_sub_two_norm :
    ‖arrayResponseEntry .design1 1 20 2 80 0 0 - 2‖ ≤ Real.pi / 40 := by
  have heq : arrayResponseEntry .design1 1 20 2 80 0 0 - 2 =
      ∫ y in (-1 : ℝ)..1, (Complex.exp (Complex.I * ((-Real.pi / 80 * y ^ 2 : ℝ) : ℂ)) - 1) := by
    rw [arrayResponseEntry_def, arrayResponseClosedOfSin_def, ← jaIntegral_eq_jaClosed_all,
      jaIntegral_def, witness_params_zero.1, witness_params_zero.2,
      show (-2 / 2 : ℝ) = -1 by norm_num, show (2 / 2 : ℝ) = 1 by norm_num,
      show (2 : ℂ) = ∫ _ in (-1 : ℝ)..1, (1 : ℂ) by simp; norm_num,
      ← intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
        intervalIntegrable_const]
    exact intervalIntegral.integral_congr fun y _ ↦ by simp
  rw [heq]
  calc _ ≤ ∫ _ in (-1 : ℝ)..1, (Real.pi / 80) :=
        norm_integral_neg_one_one_le continuous_const fun y hy ↦ by
          have hy2 : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
          have hpi_pos := Real.pi_pos
          have habs : |-Real.pi / 80 * y ^ 2| = Real.pi / 80 * y ^ 2 := by
            rw [show -Real.pi / 80 * y ^ 2 = -(Real.pi / 80 * y ^ 2) by ring, abs_neg,
              abs_of_nonneg (by positivity)]
          have hb := norm_exp_I_mul_sub_one_le (-Real.pi / 80 * y ^ 2); rw [habs] at hb; nlinarith
    _ = Real.pi / 40 := by simp; ring
private lemma witness_entry_zero_ne_zero :
    arrayResponseEntry .design1 1 20 2 80 0 0 ≠ 0 := fun h0 ↦ by
  have hb := witness_entry_zero_sub_two_norm
  rw [h0, zero_sub, norm_neg, Complex.norm_ofNat] at hb; linarith [Real.pi_lt_four]
private lemma injective_exLensChannelFDeriv_witness {g : ℂ} (hg : g ≠ 0) :
    let θ₀ : Fin 1 × Fin 4 → ℝ := fun p ↦
      match p.2 with | 0 => g.re | 1 => g.im | 2 => 80 | 3 => 0
    Function.Injective (exLensChannelFDeriv .design1 1 20 2 θ₀) := by
  intro θ₀; rw [injective_iff_map_eq_zero]; intro v hv
  have hg_eq : (⟨θ₀ (0, 0), θ₀ (0, 1)⟩ : ℂ) = g := Complex.eta g
  let k2 : Fin (discreteNumAntennas 2 1) := ⟨2, by rw [discreteNumAntennas_two_one]; decide⟩
  let k3 : Fin (discreteNumAntennas 2 1) := ⟨3, by rw [discreteNumAntennas_two_one]; decide⟩
  have hn2 : centeredAntennaIndex 2 1 k2 = 0 := by
    rw [centeredAntennaIndex_def, discreteN_two_one]; rfl
  have hn3 : centeredAntennaIndex 2 1 k3 = 1 := by
    rw [centeredAntennaIndex_def, discreteN_two_one]; rfl
  have hv3 := congrFun hv k3
  have hd_eq : θ₀ (0, 2) = 80 := rfl; have hφ_eq : θ₀ (0, 3) = 0 := rfl
  rw [exLensChannelFDeriv_apply, Pi.zero_apply, Fin.sum_univ_one, hn3, hd_eq, hφ_eq, hg_eq,
    witness_entry_one, witness_dd_entry_one, witness_dphi_entry_one] at hv3
  have hlin3 : ((6400 * Real.pi * v (0, 3) : ℝ) : ℂ) + ((-v (0, 2) : ℝ) : ℂ) * Complex.I = 0 := by
    have hmul : g * ((v (0, 2) : ℂ) * (-Complex.I / (1600 * (Real.pi : ℂ))) +
        (v (0, 3) : ℂ) * 4) = 0 := by linear_combination hv3
    have h0 := (mul_eq_zero.mp hmul).resolve_left hg
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hclr : (1600 * (Real.pi : ℂ)) * ((v (0, 2) : ℂ) * (-Complex.I / (1600 * (Real.pi : ℂ))) +
        (v (0, 3) : ℂ) * 4) = 0 := by rw [h0, mul_zero]
    push_cast; field_simp [hpi] at hclr; linear_combination hclr
  have hre3 : 6400 * Real.pi * v (0, 3) = 0 := by simpa using congrArg Complex.re hlin3
  have him3 : -v (0, 2) = 0 := by simpa using congrArg Complex.im hlin3
  have hv03 : v (0, 3) = 0 :=
    (mul_eq_zero.mp hre3).resolve_left (mul_ne_zero (by norm_num) Real.pi_ne_zero)
  have hv02 : v (0, 2) = 0 := by linarith
  have hv2 := congrFun hv k2
  rw [exLensChannelFDeriv_apply, Pi.zero_apply, Fin.sum_univ_one, hn2, hd_eq, hφ_eq, hv02,
    hv03] at hv2
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at hv2
  have hgain0 : (v (0, 0) : ℂ) + (v (0, 1) : ℂ) * Complex.I = 0 := by
    have hmul : ((v (0, 0) : ℂ) + (v (0, 1) : ℂ) * Complex.I) *
        arrayResponseEntry .design1 1 20 2 80 0 0 = 0 := by linear_combination hv2
    exact (mul_eq_zero.mp hmul).resolve_right witness_entry_zero_ne_zero
  have hv00 : v (0, 0) = 0 := by simpa using congrArg Complex.re hgain0
  have hv01 : v (0, 1) = 0 := by simpa using congrArg Complex.im hgain0
  ext ⟨l, a⟩; fin_cases l; fin_cases a <;> assumption

/-- Concrete intended-domain witness: on a physical 5-antenna Design 1 ExLens array (`L = 1`,
`λ = 1`, `F = 20`, `D_y = 2` so `N_a = 5`, `σ = 1`, `g_0 = 1`, `d_0 = 80`, `φ_0 = 0`), the channel
Fréchet derivative `exLensChannelFDeriv` is injective, both `exLensFisherMatrix` and
`exLensCartFisherMatrix` are strictly positive definite, and `0 < positionErrorBound`. -/
theorem exists_exLens_fisherMatrix_posDef :
    ∃ (design : LensDesign) (lam F Dy σ : ℝ) (θ₀ : Fin 1 × Fin 4 → ℝ),
      0 < lam ∧ 0 < F ∧ 0 < Dy ∧ 0 < σ ∧ discreteNumAntennas Dy lam = 5 ∧
      Dy < θ₀ (0, 2) ∧ Dy < F ∧ θ₀ (0, 3) ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) ∧
      Function.Injective (exLensChannelFDeriv design lam F Dy θ₀) ∧
      (exLensFisherMatrix design lam F Dy σ θ₀).PosDef ∧
      (exLensCartFisherMatrix design lam F Dy σ θ₀).PosDef ∧
      0 < positionErrorBound design lam F Dy σ θ₀ := by
  let θ₀ : Fin 1 × Fin 4 → ℝ := fun p ↦
    match p.2 with | 0 => (1 : ℂ).re | 1 => (1 : ℂ).im | 2 => 80 | 3 => 0
  have hinj := injective_exLensChannelFDeriv_witness one_ne_zero
  have hd : ∀ l : Fin 1, θ₀ (l, 2) ≠ 0 := fun l ↦ by fin_cases l; dsimp [θ₀]; norm_num
  exact ⟨.design1, 1, 20, 2, 1, θ₀, zero_lt_one, by norm_num, by norm_num, zero_lt_one,
    discreteNumAntennas_two_one, by dsimp [θ₀]; norm_num, by norm_num,
    ⟨by dsimp [θ₀]; linarith [Real.pi_pos], by dsimp [θ₀]; linarith [Real.pi_pos]⟩, hinj,
    (posDef_exLensFisherMatrix_iff .design1 1 20 2 zero_lt_one θ₀).mpr hinj,
    posDef_exLensCartFisherMatrix .design1 1 20 2 zero_lt_one hd hinj,
    positionErrorBound_pos Nat.zero_lt_one .design1 1 20 2 zero_lt_one hd hinj⟩

/-! ### 5. Single-Path Real-Part Complex FIM and Counterexamples -/

/-- Column vectors `[a, g • da_dd, g • da_dphi]` of the single-path `3 × 3` complex-gain matrix. -/
def paperComplexFIM3Col {Na : ℕ} (g : ℂ)
    (a da_dd da_dphi : EuclideanSpace ℂ (Fin Na)) : Fin 3 → EuclideanSpace ℂ (Fin Na)
  | 0 => a | 1 => g • da_dd | 2 => g • da_dphi
/-- Single-path `3 × 3` real-part Gram matrix `(2 / σ^2) \mathrm{Re} ⟨c_i, c_j⟩` treating complex
path gain `g ∈ ℂ` as a single coordinate alongside `(d, φ)`. -/
def paperComplexFIM3 {Na : ℕ} (σ : ℝ) (g : ℂ)
    (a da_dd da_dphi : EuclideanSpace ℂ (Fin Na)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ (2 / σ ^ 2) *
    (inner ℂ (paperComplexFIM3Col g a da_dd da_dphi i) (paperComplexFIM3Col g a da_dd da_dphi j)).re
/-- Defining formula for `paperComplexFIM3`. -/
theorem paperComplexFIM3_def {Na : ℕ} (σ : ℝ) (g : ℂ)
    (a da_dd da_dphi : EuclideanSpace ℂ (Fin Na)) : paperComplexFIM3 σ g a da_dd da_dphi =
      Matrix.of fun i j ↦ (2 / σ ^ 2) * (inner ℂ (paperComplexFIM3Col g a da_dd da_dphi i)
        (paperComplexFIM3Col g a da_dd da_dphi j)).re := by rfl
/-- Entrywise evaluation of `paperComplexFIM3`. -/
@[simp, grind =]
theorem paperComplexFIM3_apply {Na : ℕ} (σ : ℝ) (g : ℂ)
    (a da_dd da_dphi : EuclideanSpace ℂ (Fin Na)) (i j : Fin 3) :
    paperComplexFIM3 σ g a da_dd da_dphi i j = (2 / σ ^ 2) *
      (inner ℂ (paperComplexFIM3Col g a da_dd da_dphi i)
        (paperComplexFIM3Col g a da_dd da_dphi j)).re := by rfl
/-- Minimum-variance unbiased estimator `(∑_k \overline{a_k} r_k) / ‖a‖^2` for `g ∈ ℂ`. -/
def complexGainMVUE {Na : ℕ} (a : EuclideanSpace ℂ (Fin Na)) (r : Fin Na → ℂ) : ℂ :=
  (∑ k : Fin Na, star (a k) * r k) / (‖a‖ ^ 2 : ℂ)
/-- Defining formula for `complexGainMVUE`. -/
theorem complexGainMVUE_def {Na : ℕ} (a : EuclideanSpace ℂ (Fin Na)) (r : Fin Na → ℂ) :
    complexGainMVUE a r = (∑ k : Fin Na, star (a k) * r k) / (‖a‖ ^ 2 : ℂ) := by rfl

private lemma sum_star_mul_self_eq_norm_sq {Na : ℕ} (a : EuclideanSpace ℂ (Fin Na)) :
    ∑ k : Fin Na, star (a k) * a k = (‖a‖ ^ 2 : ℂ) := by
  have hinner : inner ℂ a a = (‖a‖ ^ 2 : ℂ) := inner_self_eq_norm_sq_to_K a
  rw [← hinner, PiLp.inner_apply]; exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Exact unbiasedness `𝔼[complexGainMVUE a r] = g` for every `g ∈ ℂ` and nonzero `a`. -/
theorem integral_complexGainMVUE_eq {Na : ℕ} {a : EuclideanSpace ℂ (Fin Na)} (ha : a ≠ 0)
    (σ : ℝ) (g : ℂ) : ∫ r : Fin Na → ℂ, complexGainMVUE a r
      ∂properComplexGaussianMeasure (fun k ↦ g * a k) ((σ ^ 2 : ℂ) • 1) = g := by
  let P := properComplexGaussianMeasure (fun k ↦ g * a k) ((σ ^ 2 : ℂ) • 1)
  have hnorm_ne : (‖a‖ ^ 2 : ℂ) ≠ 0 := by
    exact_mod_cast (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr ha)).ne'
  have hz : ∀ k : Fin Na, Integrable (fun r : Fin Na → ℂ ↦ r k) P := fun k ↦
    (memLp_apply_properComplexGaussianMeasure _ _ k 2 (by simp)).integrable one_le_two
  have heval : ∀ k : Fin Na, ∫ r : Fin Na → ℂ, r k ∂P = g * a k := fun k ↦ by
    simpa only [P, ContinuousLinearMap.proj_apply, id_eq, integral_id_properComplexGaussianMeasure]
      using (ContinuousLinearMap.proj (R := ℝ) k : (Fin Na → ℂ) →L[ℝ] ℂ).integral_comp_comm
        (IsGaussian.integrable_id (μ := P))
  simp only [complexGainMVUE_def, div_eq_mul_inv]
  rw [integral_mul_const, integral_finsetSum _ fun k _ ↦ (hz k).const_mul (star (a k))]
  have hsum : (∑ k : Fin Na, ∫ r : Fin Na → ℂ, star (a k) * r k ∂P) = g * (‖a‖ ^ 2 : ℂ) := by
    calc _ = ∑ k : Fin Na, g * (star (a k) * a k) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [integral_const_mul, heval k]; ring
      _ = g * (‖a‖ ^ 2 : ℂ) := by rw [← Finset.mul_sum, sum_star_mul_self_eq_norm_sq]
  rw [hsum, mul_assoc, mul_inv_cancel₀ hnorm_ne, mul_one]

/-- Exact mean-square error `𝔼[‖complexGainMVUE a r - g‖^2] = σ^2 / ‖a‖^2` for `0 < σ` and
`a ≠ 0`. -/
theorem integral_norm_complexGainMVUE_sub_sq {Na : ℕ} {a : EuclideanSpace ℂ (Fin Na)} (ha : a ≠ 0)
    {σ : ℝ} (hσ : 0 < σ) (g : ℂ) : ∫ r : Fin Na → ℂ, ‖complexGainMVUE a r - g‖ ^ 2
      ∂properComplexGaussianMeasure (fun k ↦ g * a k) ((σ ^ 2 : ℂ) • 1) = σ ^ 2 / ‖a‖ ^ 2 := by
  let m : Fin Na → ℂ := fun k ↦ g * a k; let C : Matrix (Fin Na) (Fin Na) ℂ := (σ ^ 2 : ℂ) • 1
  have hC : C.PosSemidef := (posDef_sq_smul_one_complex hσ).posSemidef
  let P := properComplexGaussianMeasure m C
  have hnorm_ne : (‖a‖ ^ 2 : ℂ) ≠ 0 := by
    exact_mod_cast (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr ha)).ne'
  have hdiff : ∀ r : Fin Na → ℂ, complexGainMVUE a r - g =
      (∑ k : Fin Na, star (a k) * (r k - m k)) / (‖a‖ ^ 2 : ℂ) := fun r ↦ by
    rw [complexGainMVUE_def, eq_div_iff hnorm_ne, sub_mul, div_mul_cancel₀ _ hnorm_ne,
      ← sum_star_mul_self_eq_norm_sq, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [m]; ring
  have hpt : ∀ r : Fin Na → ℂ, ((‖complexGainMVUE a r - g‖ ^ 2 : ℝ) : ℂ) =
      ((‖a‖ ^ 4 : ℝ) : ℂ)⁻¹ * ∑ k : Fin Na, ∑ j : Fin Na,
        (star (a k) * a j) * ((r k - m k) * star (r j - m j)) := fun r ↦ by
    have hmul : ((‖complexGainMVUE a r - g‖ ^ 2 : ℝ) : ℂ) =
        (complexGainMVUE a r - g) * star (complexGainMVUE a r - g) := by
      rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
    rw [hmul, hdiff r, star_div₀, show star (‖a‖ ^ 2 : ℂ) = (‖a‖ ^ 2 : ℂ) by simp,
      div_mul_div_comm, ← sq, show ((‖a‖ ^ 2 : ℂ) ^ 2) = ((‖a‖ ^ 4 : ℝ) : ℂ) by push_cast; ring,
      div_eq_inv_mul, star_sum, Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [star_mul, star_star]; ring
  have hint_ij : ∀ k j : Fin Na, Integrable
      (fun r : Fin Na → ℂ ↦ (star (a k) * a j) * ((r k - m k) * star (r j - m j))) P :=
    fun k j ↦ (integrable_mul_conj_sub_properComplexGaussianMeasure m C k j).const_mul _
  have hc_int : ∫ r : Fin Na → ℂ, ((‖complexGainMVUE a r - g‖ ^ 2 : ℝ) : ℂ) ∂P =
      ((σ ^ 2 / ‖a‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [hpt]
    rw [integral_const_mul,
      integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij k j]
    have hsum_val : (∑ k : Fin Na, ∫ r : Fin Na → ℂ,
          ∑ j : Fin Na, (star (a k) * a j) * ((r k - m k) * star (r j - m j)) ∂P) =
        (‖a‖ ^ 2 : ℂ) * (σ ^ 2 : ℂ) := by
      calc _ = ∑ k : Fin Na, ∑ j : Fin Na, (star (a k) * a j) * C k j :=
            Finset.sum_congr rfl fun k _ ↦ by
              rw [integral_finsetSum _ fun j _ ↦ hint_ij k j]
              exact Finset.sum_congr rfl fun j _ ↦ by
                rw [integral_const_mul, integral_mul_conj_sub_properComplexGaussianMeasure m hC k j]
        _ = ∑ k : Fin Na, (star (a k) * a k) * (σ ^ 2 : ℂ) :=
            Finset.sum_congr rfl fun k _ ↦ by
              simp [C, Matrix.smul_apply, Matrix.one_apply]
        _ = (‖a‖ ^ 2 : ℂ) * (σ ^ 2 : ℂ) := by rw [← Finset.sum_mul, sum_star_mul_self_eq_norm_sq]
    rw [hsum_val]; push_cast; field_simp [hnorm_ne]
  rw [integral_complex_ofReal] at hc_int; exact Complex.ofReal_injective hc_int

private lemma witness_dd_entry_factor (n : ℤ) :
    arrayResponseFirstDerivEntryD .design1 1 20 2 80 0 n = ((Real.pi / 6400 : ℝ) : ℂ) *
      ∫ y in (-1 : ℝ)..1, Complex.I * ((y ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I *
        ((alphaParamOfSin .design1 1 20 (discreteSinTheta 2 1 n) 80 0 * y ^ 2 -
          2 * Real.pi * betaParamOfSin 1 (discreteSinTheta 2 1 n) 0 * y : ℝ) : ℂ)) := by
  rw [arrayResponseFirstDerivEntryD_def, show (-2 / 2 : ℝ) = -1 by norm_num,
    show (2 / 2 : ℝ) = 1 by norm_num, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  simp only [Real.cos_zero, one_pow, mul_one, one_mul]; push_cast; ring
private lemma witness_inner_a_dd_ne_zero :
    inner ℂ (arrayResponseVec .design1 1 20 2 80 0)
      (arrayResponseFirstDerivVecD .design1 1 20 2 80 0) ≠ 0 := by
  let a0 := arrayResponseEntry .design1 1 20 2 80 0 0
  let a2 := arrayResponseEntry .design1 1 20 2 80 0 2
  let c : ℝ := Real.pi / 6400
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hpi4 : Real.pi < 4 := Real.pi_lt_four; have hpi_pos := Real.pi_pos
  have ha0_sub : ‖a0 - 2‖ < 1 / 10 := by linarith [witness_entry_zero_sub_two_norm]
  let q0 : ℂ := ∫ y in (-1 : ℝ)..1, Complex.I * ((y ^ 2 : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((-Real.pi / 80 * y ^ 2 - 2 * Real.pi * 0 * y : ℝ) : ℂ))
  have hda0_eq : arrayResponseFirstDerivEntryD .design1 1 20 2 80 0 0 = (c : ℂ) * q0 := by
    simpa only [witness_params_zero.1, witness_params_zero.2] using witness_dd_entry_factor 0
  have hq0_norm : ‖q0‖ ≤ 2 / 3 := norm_integral_I_sq_exp_le _
  have hq0_sub : ‖q0 - (2 / 3 : ℂ) * Complex.I‖ < 1 / 10 := by
    have hint_base : (2 / 3 : ℂ) * Complex.I =
        ∫ y in (-1 : ℝ)..1, Complex.I * ((y ^ 2 : ℝ) : ℂ) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
        integral_sq_neg_one_one]; push_cast; ring
    have hdiff : q0 - (2 / 3 : ℂ) * Complex.I = ∫ y in (-1 : ℝ)..1, Complex.I * ((y ^ 2 : ℝ) : ℂ) *
        (Complex.exp (Complex.I * ((-Real.pi / 80 * y ^ 2 : ℝ) : ℂ)) - 1) := by
      dsimp only [q0]; rw [hint_base, ← intervalIntegral.integral_sub
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _)]
      exact intervalIntegral.integral_congr fun y _ ↦ by simp; ring
    have hb_int : ‖q0 - (2 / 3 : ℂ) * Complex.I‖ ≤ Real.pi / 40 := by
      rw [hdiff]
      calc _ ≤ ∫ _ in (-1 : ℝ)..1, (Real.pi / 80) :=
            norm_integral_neg_one_one_le continuous_const fun y hy ↦ by
              rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
                Real.norm_eq_abs, abs_sq]
              have hy2 : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
              have habs : |-Real.pi / 80 * y ^ 2| = Real.pi / 80 * y ^ 2 := by
                rw [show -Real.pi / 80 * y ^ 2 = -(Real.pi / 80 * y ^ 2) by ring, abs_neg,
                  abs_of_nonneg (by positivity)]
              have hb := norm_exp_I_mul_sub_one_le (-Real.pi / 80 * y ^ 2); rw [habs] at hb
              nlinarith [sq_nonneg y, norm_nonneg
                (Complex.exp (Complex.I * ((-Real.pi / 80 * y ^ 2 : ℝ) : ℂ)) - 1)]
        _ = Real.pi / 40 := by simp; ring
    linarith
  have hv2 : discreteSinTheta 2 1 2 = 1 := by
    rw [discreteSinTheta_def, discreteN_two_one]; norm_num
  have hα2 : alphaParamOfSin .design1 1 20 (discreteSinTheta 2 1 2) 80 0 = 3 * Real.pi / 80 := by
    rw [hv2, alphaParamOfSin_def, lensCurvatureParam_design1, Real.cos_zero]; ring
  have hβ2 : betaParamOfSin 1 (discreteSinTheta 2 1 2) 0 = 1 := by
    rw [hv2, betaParamOfSin_def, Real.sin_zero]; ring
  have ha2_norm : ‖a2‖ < 1 / 10 := by
    have h0_int : jaIntegral 0 1 2 = 0 := by
      rw [jaIntegral_zero_eq, Real.sinc_of_ne_zero (mul_ne_zero (mul_ne_zero Real.pi_ne_zero
          two_ne_zero) one_ne_zero),
        show Real.pi * 2 * 1 = 2 * Real.pi by ring, Real.sin_two_pi]; simp
    have ha2_sub : a2 = ∫ y in (-1 : ℝ)..1,
        (Complex.exp (Complex.I * ((3 * Real.pi / 80 * y ^ 2 : ℝ) : ℂ)) - 1) *
          Complex.exp (-Complex.I * ((2 * Real.pi * y : ℝ) : ℂ)) := by
      dsimp only [a2]
      rw [arrayResponseEntry_def, arrayResponseClosedOfSin_def, ← jaIntegral_eq_jaClosed_all,
        hα2, hβ2, ← sub_zero (jaIntegral _ _ _), ← h0_int, jaIntegral_eq_mul, jaIntegral_eq_mul,
        show (-2 / 2 : ℝ) = -1 by norm_num, show (2 / 2 : ℝ) = 1 by norm_num,
        ← intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _)
          ((by fun_prop : Continuous _).intervalIntegrable _ _)]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      simp only [zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]; ring
    have hb_int : ‖a2‖ ≤ Real.pi / 40 := by
      rw [ha2_sub]
      calc _ ≤ ∫ y in (-1 : ℝ)..1, (3 * Real.pi / 80) * y ^ 2 :=
            norm_integral_neg_one_one_le (continuous_const.mul (continuous_pow 2)) fun y _ ↦ by
              rw [norm_mul, show -Complex.I * ((2 * Real.pi * y : ℝ) : ℂ) =
                  ((-2 * Real.pi * y : ℝ) : ℂ) * Complex.I by push_cast; ring,
                Complex.norm_exp_ofReal_mul_I, mul_one]
              have hb := norm_exp_I_mul_sub_one_le (3 * Real.pi / 80 * y ^ 2)
              rwa [abs_of_nonneg (by positivity)] at hb
        _ = Real.pi / 40 := by
          rw [intervalIntegral.integral_const_mul, integral_sq_neg_one_one]; ring
    linarith
  let q2 : ℂ := ∫ y in (-1 : ℝ)..1, Complex.I * ((y ^ 2 : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((3 * Real.pi / 80 * y ^ 2 - 2 * Real.pi * 1 * y : ℝ) : ℂ))
  have hda2_eq : arrayResponseFirstDerivEntryD .design1 1 20 2 80 0 2 = (c : ℂ) * q2 := by
    simpa only [hα2, hβ2] using witness_dd_entry_factor 2
  have hq2_norm : ‖q2‖ ≤ 2 / 3 := norm_integral_I_sq_exp_le _
  have hsum_eq : inner ℂ (arrayResponseVec .design1 1 20 2 80 0)
      (arrayResponseFirstDerivVecD .design1 1 20 2 80 0) =
      (c : ℂ) * (star a0 * q0 + 2 * (star a2 * q2)) := by
    rw [PiLp.inner_apply, ← Equiv.sum_comp (finCongr discreteNumAntennas_two_one.symm)]
    simp only [Fin.sum_univ_five, finCongr_apply, arrayResponseVec_apply,
      arrayResponseFirstDerivVecD_apply]
    have idx (m : Fin 5) :
        centeredAntennaIndex 2 1 (Fin.cast discreteNumAntennas_two_one.symm m) = (m : ℤ) - 2 := by
      rw [centeredAntennaIndex_def, Fin.val_cast, discreteN_two_one]; push_cast; rfl
    rw [idx 0, idx 1, idx 2, idx 3, idx 4]
    norm_num [show (-2 : ℤ) = -(2 : ℤ) from rfl, show (-1 : ℤ) = -(1 : ℤ) from rfl,
      arrayResponseEntry_neg_phi_zero, arrayResponseFirstDerivEntryD_neg_phi_zero,
      witness_entry_one, hda0_eq, hda2_eq]
    dsimp only [a0, a2]; ring
  intro h0; rw [hsum_eq] at h0
  have hfac := (mul_eq_zero.mp h0).resolve_left (Complex.ofReal_ne_zero.mpr hc_pos.ne')
  have hsplit : (4 / 3 : ℂ) * Complex.I =
      -(star (a0 - 2) * q0 + 2 * (q0 - (2 / 3 : ℂ) * Complex.I) + 2 * (star a2 * q2)) := by
    have hst2 : star (2 : ℂ) = 2 := by simp
    rw [sub_eq_add_neg a0, star_add, star_neg, hst2]; linear_combination hfac
  have hnorm_lhs : ‖(4 / 3 : ℂ) * Complex.I‖ = 4 / 3 := by simp
  have h1 : ‖star (a0 - 2) * q0‖ ≤ (1 / 10) * (2 / 3) := by
    rw [norm_mul, norm_star]; nlinarith [norm_nonneg (a0 - 2), norm_nonneg q0]
  have h2 : ‖2 * (q0 - (2 / 3 : ℂ) * Complex.I)‖ < 2 * (1 / 10) := by
    rw [norm_mul, Complex.norm_ofNat]; linarith
  have h3 : ‖2 * (star a2 * q2)‖ ≤ 2 * ((1 / 10) * (2 / 3)) := by
    rw [norm_mul, Complex.norm_ofNat, norm_mul, norm_star]
    nlinarith [norm_nonneg a2, norm_nonneg q2]
  have heq_norm := congrArg norm hsplit; rw [hnorm_lhs, norm_neg] at heq_norm
  linarith [norm_add_le (star (a0 - 2) * q0 + 2 * (q0 - (2 / 3 : ℂ) * Complex.I))
    (2 * (star a2 * q2)), norm_add_le (star (a0 - 2) * q0) (2 * (q0 - (2 / 3 : ℂ) * Complex.I))]

private lemma inner_re_comm {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u v : E) : (inner ℂ u v).re = (inner ℂ v u).re := by rw [← inner_conj_symm, Complex.conj_re]
private lemma posDef_and_inv_of_diag_fin3 {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hoff : ∀ i j : Fin 3, i ≠ j → M i j = 0) (hdiag : ∀ i : Fin 3, 0 < M i i) :
    M.PosDef ∧ M⁻¹ = Matrix.diagonal (fun i ↦ (M i i)⁻¹) := by
  have hpos : M.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · ext i j; by_cases hij : i = j
      · subst hij; simp
      · simp [Matrix.conjTranspose_apply, hoff i j hij, hoff j i (Ne.symm hij)]
    · obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
      have hval : star x ⬝ᵥ (M *ᵥ x) = ∑ i : Fin 3, M i i * x i ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [hoff i j hji.symm, zero_mul])
          (fun hi ↦ absurd (Finset.mem_univ i) hi)]; ring
      rw [hval]; exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hdiag i).le (sq_nonneg _))
        ⟨k, Finset.mem_univ k, mul_pos (hdiag k) (sq_pos_of_ne_zero hk)⟩
  refine ⟨hpos, Matrix.inv_eq_right_inv ?_⟩
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single j]
  · simp only [Matrix.diagonal_apply_eq]; by_cases hij : i = j
    · subst hij; simp [(hdiag i).ne']
    · simp [hoff i j hij, hij]
  · intro b _ hbj; simp [hbj]
  · intro hj; exact absurd (Finset.mem_univ j) hj
private lemma witness_paperComplexFIM3_diag_and_posDef :
    let a := arrayResponseVec .design1 1 20 2 80 0
    let da_dd := arrayResponseFirstDerivVecD .design1 1 20 2 80 0
    let da_dphi := arrayResponseFirstDerivVecPhi .design1 1 20 2 80 0
    let g : ℂ := Complex.I * star (inner ℂ a da_dd)
    let P := paperComplexFIM3 1 g a da_dd da_dphi
    g ≠ 0 ∧ a ≠ 0 ∧ P.PosDef ∧ P⁻¹ = Matrix.diagonal (fun i ↦ (P i i)⁻¹) ∧
      inner ℂ a (g • da_dd) = Complex.I * ((‖inner ℂ a da_dd‖ : ℂ) ^ 2) := by
  intro a da_dd da_dphi g P
  have hz : inner ℂ a da_dd ≠ 0 := witness_inner_a_dd_ne_zero
  have hg : g ≠ 0 := mul_ne_zero Complex.I_ne_zero (star_ne_zero.mpr hz)
  have ha : a ≠ 0 := fun h0 ↦ by
    let k2 : Fin (discreteNumAntennas 2 1) := ⟨2, by rw [discreteNumAntennas_two_one]; decide⟩
    have hk2 : a k2 = 0 := by rw [h0]; rfl
    have hn2 : centeredAntennaIndex 2 1 k2 = 0 := by
      rw [centeredAntennaIndex_def, discreteN_two_one]; rfl
    rw [arrayResponseVec_apply, hn2] at hk2; exact witness_entry_zero_ne_zero hk2
  have hda_dd : da_dd ≠ 0 := fun h0 ↦ hz (by rw [h0, inner_zero_right])
  have hda_dphi : da_dphi ≠ 0 := fun h0 ↦ by
    let k3 : Fin (discreteNumAntennas 2 1) := ⟨3, by rw [discreteNumAntennas_two_one]; decide⟩
    have hk3 : da_dphi k3 = 0 := by rw [h0]; rfl
    have hn3 : centeredAntennaIndex 2 1 k3 = 1 := by
      rw [centeredAntennaIndex_def, discreteN_two_one]; rfl
    rw [arrayResponseFirstDerivVecPhi_apply, hn3, witness_dphi_entry_one] at hk3; norm_num at hk3
  have hag : inner ℂ a (g • da_dd) = Complex.I * ((‖inner ℂ a da_dd‖ : ℂ) ^ 2) := by
    rw [inner_smul_right]; dsimp only [g]; rw [mul_assoc, Complex.star_def, Complex.conj_mul']
  have ha_phi : inner ℂ a (g • da_dphi) = 0 := by
    rw [inner_smul_right, inner_arrayResponseVec_firstDerivPhi_phi_zero, mul_zero]
  have hdd_phi : inner ℂ (g • da_dd) (g • da_dphi) = 0 := by
    rw [inner_smul_left, inner_smul_right, inner_firstDerivD_firstDerivPhi_phi_zero]; simp
  have hoff : ∀ i j : Fin 3, i ≠ j → P i j = 0 := fun i j hij ↦ by
    have hag_re : (inner ℂ a (g • da_dd)).re = 0 := by
      rw [hag, Complex.mul_re, Complex.I_re, Complex.I_im, (ofReal_sq_re_im _).2]; ring
    have hag_sym : (inner ℂ (g • da_dd) a).re = 0 := by rw [inner_re_comm, hag_re]
    have haphi_sym : (inner ℂ (g • da_dphi) a).re = 0 := by
      rw [inner_re_comm, ha_phi, Complex.zero_re]
    have hddphi_sym : (inner ℂ (g • da_dphi) (g • da_dd)).re = 0 := by
      rw [inner_re_comm, hdd_phi, Complex.zero_re]
    fin_cases i <;> fin_cases j <;> simp_all [P, paperComplexFIM3Col]
  have hdiag : ∀ i : Fin 3, 0 < P i i := fun i ↦ by
    have hcol_ne : paperComplexFIM3Col g a da_dd da_dphi i ≠ 0 := by
      fin_cases i <;> first
        | exact ha | exact smul_ne_zero hg hda_dd | exact smul_ne_zero hg hda_dphi
    dsimp only [P]
    rw [paperComplexFIM3_apply, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      (ofReal_sq_re_im _).1]
    have hsq := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hcol_ne); positivity
  obtain ⟨hP_pos, hP_inv⟩ := posDef_and_inv_of_diag_fin3 hoff hdiag
  exact ⟨hg, ha, hP_pos, hP_inv, hag⟩

/-- Counterexample to the complex-gain Cramér–Rao bound of the `3L × 3L` real-part Fisher matrix:
on a physical 5-antenna Design 1 ExLens channel where `paperComplexFIM3` is strictly positive
definite, its `(0, 0)` inverse entry is strictly smaller (by a factor of `2`) than the exact
mean-square error of the globally unbiased MVUE gain estimator `complexGainMVUE`. -/
theorem paperComplexFIM3_gain_inv_lt_mvue_mse :
    ∃ (design : LensDesign) (lam F Dy σ d φ : ℝ) (g : ℂ),
      0 < lam ∧ 0 < F ∧ 0 < Dy ∧ 0 < σ ∧ 0 < d ∧ Dy < d ∧ Dy < F ∧
      φ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) ∧ g ≠ 0 ∧ discreteNumAntennas Dy lam = 5 ∧
      let a := arrayResponseVec design lam F Dy d φ
      let da_dd := arrayResponseFirstDerivVecD design lam F Dy d φ
      let da_dphi := arrayResponseFirstDerivVecPhi design lam F Dy d φ
      let θ₀ : Fin 1 × Fin 4 → ℝ := fun p ↦
        match p.2 with | 0 => g.re | 1 => g.im | 2 => d | 3 => φ
      a ≠ 0 ∧ (paperComplexFIM3 σ g a da_dd da_dphi).PosDef ∧
      (∀ g' : ℂ, ∫ r, complexGainMVUE a r
        ∂properComplexGaussianMeasure (fun k ↦ g' * a k) ((σ ^ 2 : ℂ) • 1) = g') ∧
      (paperComplexFIM3 σ g a da_dd da_dphi)⁻¹ 0 0 < ∫ r, ‖complexGainMVUE a r - g‖ ^ 2
        ∂(properComplexGaussianLocationModel (exLensChannelOfRealParams design lam F Dy) σ θ₀) := by
  let a := arrayResponseVec .design1 1 20 2 80 0
  let da_dd := arrayResponseFirstDerivVecD .design1 1 20 2 80 0
  let g : ℂ := Complex.I * star (inner ℂ a da_dd)
  obtain ⟨hg, ha, hP_pos, hP_inv, _⟩ := witness_paperComplexFIM3_diag_and_posDef
  let θ₀ : Fin 1 × Fin 4 → ℝ := fun p ↦
    match p.2 with | 0 => g.re | 1 => g.im | 2 => 80 | 3 => 0
  refine ⟨.design1, 1, 20, 2, 1, 80, 0, g, zero_lt_one, by norm_num, by norm_num, zero_lt_one,
    by norm_num, by norm_num, by norm_num,
    ⟨by linarith [Real.pi_pos], half_pos Real.pi_pos⟩,
    hg, discreteNumAntennas_two_one, ha, hP_pos,
    fun g' ↦ integral_complexGainMVUE_eq ha 1 g', ?_⟩
  have hmean_eq : exLensChannelOfRealParams .design1 1 20 2 θ₀ = fun k ↦ g * a k := by
    ext k; rw [exLensChannelOfRealParams_apply, Fin.sum_univ_one]
    have hg_eq : (⟨θ₀ (0, 0), θ₀ (0, 1)⟩ : ℂ) = g := Complex.eta g; simp [hg_eq, θ₀, a]
  rw [properComplexGaussianLocationModel_apply, hmean_eq,
    integral_norm_complexGainMVUE_sub_sq ha zero_lt_one g, hP_inv, Matrix.diagonal_apply_eq,
    paperComplexFIM3_apply]
  dsimp only [paperComplexFIM3Col]
  rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, (ofReal_sq_re_im _).1,
    one_pow, div_one, one_div, show (2 * ‖arrayResponseVec .design1 1 20 2 80 0‖ ^ 2)⁻¹ =
      (1 / 2) * (‖arrayResponseVec .design1 1 20 2 80 0‖ ^ 2)⁻¹ by ring]
  linarith [inv_pos.mpr (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr ha))]

/-- Strict underestimate of the polar distance Cramér–Rao bound by `paperComplexFIM3`: on a
physical 5-antenna Design 1 ExLens channel where both `paperComplexFIM3` and `exLensFisherMatrix`
are strictly positive definite, `(paperComplexFIM3 ...)⁻¹ 1 1` is strictly smaller than the true
`4L × 4L` real-parameter inverse Fisher entry `(exLensFisherMatrix ...)⁻¹ (0, 2) (0, 2)`. -/
theorem paperComplexFIM3_dist_inv_lt_exLensFisherMatrix_inv :
    ∃ (design : LensDesign) (lam F Dy σ d φ : ℝ) (g : ℂ),
      0 < lam ∧ 0 < F ∧ 0 < Dy ∧ 0 < σ ∧ 0 < d ∧ Dy < d ∧ Dy < F ∧
      φ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) ∧ g ≠ 0 ∧ discreteNumAntennas Dy lam = 5 ∧
      let a := arrayResponseVec design lam F Dy d φ
      let da_dd := arrayResponseFirstDerivVecD design lam F Dy d φ
      let da_dphi := arrayResponseFirstDerivVecPhi design lam F Dy d φ
      let θ₀ : Fin 1 × Fin 4 → ℝ := fun p ↦
        match p.2 with | 0 => g.re | 1 => g.im | 2 => d | 3 => φ
      (paperComplexFIM3 σ g a da_dd da_dphi).PosDef ∧
      (exLensFisherMatrix design lam F Dy σ θ₀).PosDef ∧
      (paperComplexFIM3 σ g a da_dd da_dphi)⁻¹ 1 1 <
        (exLensFisherMatrix design lam F Dy σ θ₀)⁻¹ (0, 2) (0, 2) := by
  let a := arrayResponseVec .design1 1 20 2 80 0
  let da_dd := arrayResponseFirstDerivVecD .design1 1 20 2 80 0
  let da_dphi := arrayResponseFirstDerivVecPhi .design1 1 20 2 80 0
  let g : ℂ := Complex.I * star (inner ℂ a da_dd)
  obtain ⟨hg, _, hP_pos, hP_inv, hag⟩ := witness_paperComplexFIM3_diag_and_posDef
  let θ₀ : Fin 1 × Fin 4 → ℝ := fun p ↦
    match p.2 with | 0 => g.re | 1 => g.im | 2 => 80 | 3 => 0
  have hinj := injective_exLensChannelFDeriv_witness hg
  let F := exLensFisherMatrix .design1 1 20 2 1 θ₀
  have hF_pos : F.PosDef := (posDef_exLensFisherMatrix_iff .design1 1 20 2 zero_lt_one θ₀).mpr hinj
  refine ⟨.design1, 1, 20, 2, 1, 80, 0, g, zero_lt_one, by norm_num, by norm_num, zero_lt_one,
    by norm_num, by norm_num, by norm_num,
    ⟨by linarith [Real.pi_pos], half_pos Real.pi_pos⟩,
    hg, discreteNumAntennas_two_one, hP_pos, hF_pos, ?_⟩
  have hg_eq : (⟨θ₀ (0, 0), θ₀ (0, 1)⟩ : ℂ) = g := Complex.eta g
  have hd_eq : θ₀ (0, 2) = 80 := rfl; have hφ_eq : θ₀ (0, 3) = 0 := rfl
  let col : Fin 4 → EuclideanSpace ℂ (Fin (discreteNumAntennas 2 1))
    | 0 => a | 1 => Complex.I • a | 2 => g • da_dd | 3 => g • da_dphi
  have hcol : ∀ c : Fin 4, exLensChannelFDeriv .design1 1 20 2 θ₀ (Pi.single (0, c) 1) =
      fun k ↦ col c k := fun c ↦ by
    ext k; rw [exLensChannelFDeriv_single, hg_eq, hd_eq, hφ_eq]
    fin_cases c <;> simp [col, a, da_dd, da_dphi]
  have hF_ij : ∀ i j : Fin 4, F (0, i) (0, j) = (2 / 1 ^ 2) * (inner ℂ (col i) (col j)).re :=
    fun i j ↦ by
      dsimp only [F]; rw [exLensFisherMatrix_apply _ _ _ _ zero_lt_one, hcol i, hcol j,
        PiLp.inner_apply, Complex.re_sum]
      exact congrArg (2 / 1 ^ 2 * ·) (Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm])
  have hF10 : F (0, 1) (0, 0) = 0 := by
    rw [hF_ij]; dsimp only [col]; rw [inner_smul_left, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal, Complex.conj_I, Complex.mul_re, Complex.neg_re,
      Complex.neg_im, Complex.I_re, Complex.I_im, (ofReal_sq_re_im _).2]; ring
  have hF13 : F (0, 1) (0, 3) = 0 := by rw [hF_ij]; dsimp only [col]; rw [inner_smul_left,
    inner_smul_right, inner_arrayResponseVec_firstDerivPhi_phi_zero]; simp
  have hF20 : F (0, 2) (0, 0) = 0 := by
    rw [hF_ij]; dsimp only [col]
    rw [inner_re_comm, hag, Complex.mul_re, Complex.I_re, Complex.I_im, (ofReal_sq_re_im _).2]; ring
  have hF23 : F (0, 2) (0, 3) = 0 := by rw [hF_ij]; dsimp only [col]; rw [inner_smul_left,
    inner_smul_right, inner_firstDerivD_firstDerivPhi_phi_zero]; simp
  have hF12_pos : 0 < F (0, 1) (0, 2) := by
    rw [hF_ij]; dsimp only [col]
    rw [inner_smul_left, hag, Complex.conj_I, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg,
      one_mul, (ofReal_sq_re_im _).1]
    have hz := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr witness_inner_a_dd_ne_zero); positivity
  have hP11_eq : paperComplexFIM3 1 g a da_dd da_dphi 1 1 = F (0, 2) (0, 2) := by
    rw [hF_ij, paperComplexFIM3_apply]; rfl
  rw [hP_inv, Matrix.diagonal_apply_eq, hP11_eq]
  have hmul : F * F⁻¹ = 1 := Matrix.mul_nonsing_inv F (posDef_isUnit_det hF_pos)
  have hsym : F (0, 2) (0, 1) = F (0, 1) (0, 2) := congrFun (congrFun hF_pos.1 (0, 1)) (0, 2)
  let x1 := F⁻¹ (0, 1) (0, 2); let x2 := F⁻¹ (0, 2) (0, 2)
  have heq1 : F (0, 1) (0, 1) * x1 + F (0, 1) (0, 2) * x2 = 0 := by
    have h := congrFun (congrFun hmul (0, 1)) (0, 2)
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_four,
      hF10, hF13] at h; simpa [x1, x2, Matrix.one_apply] using h
  have heq2 : F (0, 1) (0, 2) * x1 + F (0, 2) (0, 2) * x2 = 1 := by
    have h := congrFun (congrFun hmul (0, 2)) (0, 2)
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_four,
      hF20, hF23, hsym] at h; simpa [x1, x2, Matrix.one_apply] using h
  have hcomb : F (0, 1) (0, 1) * (x2 * F (0, 2) (0, 2) - 1) = F (0, 1) (0, 2) ^ 2 * x2 := by
    linear_combination F (0, 1) (0, 1) * heq2 - F (0, 1) (0, 2) * heq1
  have hprod_gt : 1 < x2 * F (0, 2) (0, 2) := by
    nlinarith [mul_pos (sq_pos_of_ne_zero hF12_pos.ne') (hF_pos.inv.diag_pos : 0 < x2),
      (hF_pos.diag_pos : 0 < F (0, 1) (0, 1))]
  exact (inv_lt_iff_one_lt_mul₀ hF_pos.diag_pos).mpr hprod_gt

end Papers.arxiv_2012_11161

end
