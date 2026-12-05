module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walter D. van Suijlekom, "Gromov-Hausdorff
   convergence of state spaces for spectral truncations", arXiv:2005.08544v1,
   https://arxiv.org/abs/2005.08544v1, DOI: https://doi.org/10.1016/j.geomphys.2020.104075.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2005_08544.FuzzySphereDirac
public import Papers.arxiv_2005_08544.FuzzySphereRep
public import TauCeti.RepresentationTheory.SU2.Weyl.Integration

import PaperLib.RepresentationTheory.SU2.ClebschGordan
import PaperLib.RepresentationTheory.SU2.RotationDescent
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.RepresentationTheory.Compact.Character.Basic
import TauCeti.RepresentationTheory.Compact.Haar
import TauCeti.RepresentationTheory.SU2.Completeness
import TauCeti.RepresentationTheory.SU2.ConjugacyClasses

/-!
# `SU(2)` Harmonic Analysis, Class-Function Kernels, and Even-Character Expansions

This module develops the `SU(2)` harmonic-analysis estimates needed for Lemma 23
(`lma:est-T`, based on Rieffel's theorem on `SU(2)`) in Section 3.3 of Walter D. van Suijlekom,
*Gromov--Hausdorff convergence of state spaces for spectral truncations* (`arXiv:2005.08544v1`):

- Block-matrix commutator bounds `‖[L_{jk}, T]‖ ≤ ‖[D_{d+1}, T]‖` and the conjugation Lipschitz
  bound `‖α_g(T) - T‖ ≤ 2√3 · θ(g) · L_d(T)` in terms of the `SO(3)` rotation half-angle `so3Angle`;
- The smooth `SO(3)`-invariant approximate identity `su2ClassKernel m` proportional to
  `(tr(g)/2)^{2m}`, its normalization, and vanishing first moment `∫ θ(g) K_m(g) dg → 0`;
- Even `SU(2)` characters `evenChar k` and the finite character expansion
  `exists_su2ClassKernel_character_expansion` of `su2ClassKernel m`.

All results are proved under standard Lean axioms.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2005_08544

noncomputable section

/-! ### 1. Block Commutator Bound and Conjugation Lipschitz Estimate -/

section ConjugationLipschitz

private lemma clm_zero_smul {d : ℕ} (T : FuzzyV d →L[ℂ] FuzzyV d) :
    (0 : ℂ) • T = 0 := zero_smul ℂ T

private lemma clm_neg_one_smul {d : ℕ} (T : FuzzyV d →L[ℂ] FuzzyV d) :
    (-1 : ℂ) • T = -T := neg_one_smul ℂ T

private lemma clm_two_smul {d : ℕ} (T : FuzzyV d →L[ℂ] FuzzyV d) :
    (2 : ℂ) • T = T + T := two_smul ℂ T

private lemma clm_neg_smul {d : ℕ} (c : ℂ) (T : FuzzyV d →L[ℂ] FuzzyV d) :
    (-c) • T = -(c • T) := neg_smul c T

private lemma clm_neg_mul {d : ℕ} (A B : FuzzyV d →L[ℂ] FuzzyV d) :
    (-A) * B = -(A * B) := neg_mul A B

private lemma clm_mul_neg {d : ℕ} (A B : FuzzyV d →L[ℂ] FuzzyV d) :
    A * (-B) = -(A * B) := mul_neg A B

private lemma norm_le_norm_fuzzySpinorBlockOp (d : ℕ)
    (F : Fin 2 → Fin 2 → (FuzzyV d →L[ℂ] FuzzyV d)) (i j : Fin 2) :
    ‖F i j‖ ≤ ‖fuzzySpinorBlockOp d F‖ := by
  rw [← norm_fuzzyLeftMul d (F i j)]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun A ↦ ?_
  let ψ : FuzzySpinorH d := WithLp.toLp 2 fun r : Fin 2 ↦ if r = j then A else 0
  have hψ_norm : ‖ψ‖ = ‖A‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [PiLp.norm_sq_eq_of_L2]
    have hsum : (∑ r : Fin 2, ‖ψ r‖ ^ 2) = ‖A‖ ^ 2 := by
      rw [Finset.sum_eq_single j (fun r _ hr ↦ by simp [ψ, hr])
        (fun h ↦ absurd (Finset.mem_univ j) h)]
      simp [ψ]
    exact hsum
  have hblock : fuzzySpinorBlockOp d F ψ i = fuzzyLeftMul d (F i j) A := by
    rw [fuzzySpinorBlockOp_apply, Finset.sum_eq_single j (fun r _ hr ↦ by simp [ψ, hr])
      (fun h ↦ absurd (Finset.mem_univ j) h)]
    simp [ψ]
  calc ‖fuzzyLeftMul d (F i j) A‖
      = ‖fuzzySpinorBlockOp d F ψ i‖ := by rw [hblock]
    _ ≤ ‖fuzzySpinorBlockOp d F ψ‖ := PiLp.norm_apply_le _ i
    _ ≤ ‖fuzzySpinorBlockOp d F‖ * ‖ψ‖ := (fuzzySpinorBlockOp d F).le_opNorm ψ
    _ = ‖fuzzySpinorBlockOp d F‖ * ‖A‖ := by rw [hψ_norm]

/-- Each `su(2)` generator commutator `[L_{jk}, T]` is bounded in operator norm by the fuzzy
Dirac Lipschitz seminorm `‖[D_{d+1}, T]‖`. -/
theorem norm_comm_fuzzyGen_le_lipSeminorm (d : ℕ) (j k : Fin 3)
    (T : FuzzyV d →L[ℂ] FuzzyV d) :
    ‖fuzzyGen d j k * T - T * fuzzyGen d j k‖ ≤
      (fuzzySpectralTriple d).lipSeminorm (fuzzyOpOfCLM d T) := by
  rw [lipSeminorm_fuzzySpectralTriple, commutator_fuzzyDiracCLM_eq_blockOp]
  let F : Fin 2 → Fin 2 → (FuzzyV d →L[ℂ] FuzzyV d) := fun a b ↦
    (TauCeti.pauli (Pi.single 0 1) * TauCeti.pauli (Pi.single 1 1)) a b •
        (fuzzyGen d 0 1 * T - T * fuzzyGen d 0 1) +
      (TauCeti.pauli (Pi.single 0 1) * TauCeti.pauli (Pi.single 2 1)) a b •
        (fuzzyGen d 0 2 * T - T * fuzzyGen d 0 2) +
      (TauCeti.pauli (Pi.single 1 1) * TauCeti.pauli (Pi.single 2 1)) a b •
        (fuzzyGen d 1 2 * T - T * fuzzyGen d 1 2)
  have h01_mat : TauCeti.pauli (Pi.single 0 1) * TauCeti.pauli (Pi.single 1 1) =
      !![Complex.I, 0; 0, -Complex.I] := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [TauCeti.pauli_apply]
  have h02_mat : TauCeti.pauli (Pi.single 0 1) * TauCeti.pauli (Pi.single 2 1) =
      !![0, -1; 1, 0] := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [TauCeti.pauli_apply]
  have h12_mat : TauCeti.pauli (Pi.single 1 1) * TauCeti.pauli (Pi.single 2 1) =
      !![0, Complex.I; Complex.I, 0] := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [TauCeti.pauli_apply]
  have hF00 : F 0 0 = Complex.I • (fuzzyGen d 0 1 * T - T * fuzzyGen d 0 1) := by
    dsimp only [F]; rw [h01_mat, h02_mat, h12_mat]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one]
    rw [clm_zero_smul, add_zero, clm_zero_smul, add_zero]
  have hF01 : F 0 1 = -(fuzzyGen d 0 2 * T - T * fuzzyGen d 0 2) +
      Complex.I • (fuzzyGen d 1 2 * T - T * fuzzyGen d 1 2) := by
    dsimp only [F]; rw [h01_mat, h02_mat, h12_mat]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [clm_zero_smul, zero_add, clm_neg_one_smul]
  have hF10 : F 1 0 = (fuzzyGen d 0 2 * T - T * fuzzyGen d 0 2) +
      Complex.I • (fuzzyGen d 1 2 * T - T * fuzzyGen d 1 2) := by
    dsimp only [F]; rw [h01_mat, h02_mat, h12_mat]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [clm_zero_smul, zero_add, one_smul]
  have hb01 : ‖fuzzyGen d 0 1 * T - T * fuzzyGen d 0 1‖ ≤ ‖fuzzySpinorBlockOp d F‖ := by
    have h := norm_le_norm_fuzzySpinorBlockOp d F 0 0
    rw [hF00, norm_smul, Complex.norm_I, one_mul] at h
    exact h
  have hb02 : ‖fuzzyGen d 0 2 * T - T * fuzzyGen d 0 2‖ ≤ ‖fuzzySpinorBlockOp d F‖ := by
    have heq : fuzzyGen d 0 2 * T - T * fuzzyGen d 0 2 =
        ((2 : ℂ)⁻¹) • (F 1 0 - F 0 1) := by
      rw [hF10, hF01]
      have h2 : (F 1 0 - F 0 1) = (2 : ℂ) • (fuzzyGen d 0 2 * T - T * fuzzyGen d 0 2) := by
        rw [hF10, hF01, clm_two_smul]; abel
      rw [← hF10, ← hF01, h2, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    rw [heq, norm_smul, norm_inv, Complex.norm_ofNat]
    calc (2 : ℝ)⁻¹ * ‖F 1 0 - F 0 1‖
        ≤ (2 : ℝ)⁻¹ * (‖F 1 0‖ + ‖F 0 1‖) := by
          gcongr; exact norm_sub_le _ _
      _ ≤ (2 : ℝ)⁻¹ * (‖fuzzySpinorBlockOp d F‖ + ‖fuzzySpinorBlockOp d F‖) := by
          gcongr
          · exact norm_le_norm_fuzzySpinorBlockOp d F 1 0
          · exact norm_le_norm_fuzzySpinorBlockOp d F 0 1
      _ = ‖fuzzySpinorBlockOp d F‖ := by ring
  have hb12 : ‖fuzzyGen d 1 2 * T - T * fuzzyGen d 1 2‖ ≤ ‖fuzzySpinorBlockOp d F‖ := by
    have heq : Complex.I • (fuzzyGen d 1 2 * T - T * fuzzyGen d 1 2) =
        ((2 : ℂ)⁻¹) • (F 1 0 + F 0 1) := by
      have h2 : F 1 0 + F 0 1 =
          (2 : ℂ) • (Complex.I • (fuzzyGen d 1 2 * T - T * fuzzyGen d 1 2)) := by
        rw [hF10, hF01, clm_two_smul]; abel
      rw [h2, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    have hnorm : ‖fuzzyGen d 1 2 * T - T * fuzzyGen d 1 2‖ =
        ‖((2 : ℂ)⁻¹) • (F 1 0 + F 0 1)‖ := by
      rw [← heq, norm_smul, Complex.norm_I, one_mul]
    rw [hnorm, norm_smul, norm_inv, Complex.norm_ofNat]
    calc (2 : ℝ)⁻¹ * ‖F 1 0 + F 0 1‖
        ≤ (2 : ℝ)⁻¹ * (‖F 1 0‖ + ‖F 0 1‖) := by
          gcongr; exact norm_add_le _ _
      _ ≤ (2 : ℝ)⁻¹ * (‖fuzzySpinorBlockOp d F‖ + ‖fuzzySpinorBlockOp d F‖) := by
          gcongr
          · exact norm_le_norm_fuzzySpinorBlockOp d F 1 0
          · exact norm_le_norm_fuzzySpinorBlockOp d F 0 1
      _ = ‖fuzzySpinorBlockOp d F‖ := by ring
  have hflip : ∀ a b : Fin 3,
      ‖fuzzyGen d b a * T - T * fuzzyGen d b a‖ =
        ‖fuzzyGen d a b * T - T * fuzzyGen d a b‖ := fun a b ↦ by
    rw [fuzzyGen_antisymm d a b, clm_neg_mul, clm_mul_neg]
    have hneg : -(fuzzyGen d a b * T) - -(T * fuzzyGen d a b) =
        -(fuzzyGen d a b * T - T * fuzzyGen d a b) := by abel
    rw [hneg, norm_neg]
  change ‖fuzzyGen d j k * T - T * fuzzyGen d j k‖ ≤ ‖fuzzySpinorBlockOp d F‖
  fin_cases j <;> fin_cases k
  · simp [fuzzyGen_self]
  · exact hb01
  · exact hb02
  · exact (hflip 0 1).trans_le hb01
  · simp [fuzzyGen_self]
  · exact hb12
  · exact (hflip 0 2).trans_le hb02
  · exact (hflip 1 2).trans_le hb12
  · simp [fuzzyGen_self]

/-- The `SO(3)` rotation half-angle `arccos(|Re(tr(g)) / 2|) ∈ [0, π / 2]` for `g ∈ SU(2)`. -/
def so3Angle (g : TauCeti.SU2) : ℝ :=
  Real.arccos |(Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)).re / 2|

theorem so3Angle_def (g : TauCeti.SU2) :
    so3Angle g = Real.arccos |(Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)).re / 2| := by rfl

theorem so3Angle_nonneg (g : TauCeti.SU2) : 0 ≤ so3Angle g :=
  Real.arccos_nonneg _

theorem so3Angle_le_pi_div_two (g : TauCeti.SU2) : so3Angle g ≤ Real.pi / 2 := by
  rw [so3Angle_def]
  have h0 : (0 : ℝ) ≤ |(Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)).re / 2| := abs_nonneg _
  calc Real.arccos |(Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)).re / 2|
      ≤ Real.arccos 0 := Real.arccos_le_arccos h0
    _ = Real.pi / 2 := Real.arccos_zero

private lemma continuous_su2_trace :
    Continuous fun g : TauCeti.SU2 ↦ Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hfun : (fun g : TauCeti.SU2 ↦ Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)) =
      fun g : TauCeti.SU2 ↦
        (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0 + (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 :=
    funext fun g ↦ by simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  rw [hfun]
  have hentry : ∀ i j : Fin 2, Continuous fun g : TauCeti.SU2 ↦
      (g : Matrix (Fin 2) (Fin 2) ℂ) i j := fun i j ↦
    (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  exact (hentry 0 0).add (hentry 1 1)

theorem continuous_so3Angle : Continuous so3Angle :=
  Real.continuous_arccos.comp
    (continuous_abs.comp ((Complex.continuous_re.comp continuous_su2_trace).div_const 2))

theorem so3Angle_conj (u g : TauCeti.SU2) : so3Angle (u * g * u⁻¹) = so3Angle g := by
  have hconj : IsConj (u * g * u⁻¹) g := by
    rw [isConj_iff]
    exact ⟨u⁻¹, by group⟩
  simp only [so3Angle_def, TauCeti.SU2.trace_eq_of_isConj hconj]

theorem so3Angle_torusExp (θ : ℝ) (h0 : 0 ≤ θ) (hπ : θ ≤ Real.pi) :
    so3Angle (TauCeti.SU2.torusExp θ) = min θ (Real.pi - θ) := by
  rw [so3Angle_def, TauCeti.SU2.trace_torusExp]
  have hre : (2 * (Real.cos θ : ℂ)).re / 2 = Real.cos θ := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) from rfl, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  rw [hre]
  by_cases hhalf : θ ≤ Real.pi / 2
  · have hcos : 0 ≤ Real.cos θ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hhalf⟩
    rw [abs_of_nonneg hcos, Real.arccos_cos h0 hπ, min_eq_left (by linarith)]
  · push Not at hhalf
    have hcos : Real.cos θ ≤ 0 := by
      have h1 : 0 ≤ Real.cos (Real.pi - θ) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
      rw [Real.cos_pi_sub] at h1
      linarith
    rw [abs_of_nonpos hcos, ← Real.cos_pi_sub, Real.arccos_cos (by linarith) (by linarith),
      min_eq_right (by linarith)]

private lemma fuzzyRep_spinNegOne (d : ℕ) :
    fuzzyRep d TauCeti.SU2.spinNegOne = (-1 : ℂ) ^ d • (1 : FuzzyV d →L[ℂ] FuzzyV d) := by
  ext x i
  rw [fuzzyRep_apply, TauCeti.SU2.symPowerModel_spinNegOne_apply, map_smul,
    ContinuousLinearEquiv.apply_symm_apply]
  simp

private lemma fuzzyConjugation_spinNegOne (d : ℕ) (S : FuzzyV d →L[ℂ] FuzzyV d) :
    fuzzyConjugation d TauCeti.SU2.spinNegOne S = S := by
  rw [fuzzyConjugation_def, TauCeti.SU2.spinNegOne_inv, fuzzyRep_spinNegOne]
  simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul]
  have hsq : (-1 : ℂ) ^ d * (-1 : ℂ) ^ d = 1 := by
    rw [← mul_pow]; norm_num
  rw [hsq, one_smul]

private lemma torusExp_sub_pi (θ : ℝ) :
    TauCeti.SU2.torusExp (θ - Real.pi) = TauCeti.SU2.spinNegOne * TauCeti.SU2.torusExp θ := by
  have hnegpi : TauCeti.SU2.torusExp (-Real.pi) = TauCeti.SU2.spinNegOne := by
    apply Subtype.ext
    rw [TauCeti.SU2.coe_torusExp, TauCeti.SU2.coe_spinNegOne]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Complex.exp_neg, Complex.exp_pi_mul_I]
  rw [sub_eq_add_neg, add_comm, TauCeti.SU2.torusExp_add, hnegpi]

private lemma hasDerivAt_fuzzyConjugation_at (d : ℕ) (j k : Fin 3)
    (S : FuzzyV d →L[ℂ] FuzzyV d) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ fuzzyConjugation d (su2RotSubgroup j k s) S)
      (fuzzyConjugation d (su2RotSubgroup j k t) (fuzzyGen d j k * S - S * fuzzyGen d j k)) t := by
  let L : (FuzzyV d →L[ℂ] FuzzyV d) →L[ℝ] (FuzzyV d →L[ℂ] FuzzyV d) :=
    (LinearMap.toContinuousLinearMap
      { toFun := fun X ↦ fuzzyConjugation d (su2RotSubgroup j k t) X
        map_add' := fun X Y ↦ fuzzyConjugation_add d _ X Y
        map_smul' := fun c X ↦ fuzzyConjugation_smul d _ c X }).restrictScalars ℝ
  have h0 : HasDerivAt (fun h : ℝ ↦ L (fuzzyConjugation d (su2RotSubgroup j k h) S))
      (L (fuzzyGen d j k * S - S * fuzzyGen d j k)) (t - t) := by
    rw [sub_self]
    exact L.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_fuzzyConjugation d j k S)
  have hshift := HasDerivAt.scomp (h := fun x : ℝ ↦ x - t) t h0 ((hasDerivAt_id' t).sub_const t)
  simp only [one_smul] at hshift
  have hfun : (fun s : ℝ ↦ L (fuzzyConjugation d (su2RotSubgroup j k (s - t)) S)) =
      fun s : ℝ ↦ fuzzyConjugation d (su2RotSubgroup j k s) S := by
    funext s
    change fuzzyConjugation d (su2RotSubgroup j k t)
      (fuzzyConjugation d (su2RotSubgroup j k (s - t)) S) = _
    rw [← fuzzyConjugation_mul, ← su2RotSubgroup_add, add_sub_cancel]
  rw [Function.comp_def, hfun] at hshift
  exact hshift

private def linGen (d : ℕ) (v : Fin 3 → ℝ) : FuzzyV d →L[ℂ] FuzzyV d :=
  (v 0 : ℂ) • fuzzyGen d 1 2 - (v 1 : ℂ) • fuzzyGen d 0 2 + (v 2 : ℂ) • fuzzyGen d 0 1

private lemma fuzzyConjugation_su2RotSubgroup_eq_of_hasDerivAt (d : ℕ) (j k : Fin 3)
    (g : ℝ → (FuzzyV d →L[ℂ] FuzzyV d))
    (hg' : ∀ s : ℝ, HasDerivAt g (fuzzyGen d j k * g s - g s * fuzzyGen d j k) s) (t : ℝ) :
    fuzzyConjugation d (su2RotSubgroup j k t) (g 0) = g t := by
  let H : ℝ → (FuzzyV d →L[ℂ] FuzzyV d) := fun s ↦
    fuzzyConjugation d (su2RotSubgroup j k (-s)) (g s)
  have hH' : ∀ s : ℝ, HasDerivAt H 0 s := fun s ↦ by
    have hUneg : HasDerivAt (fun x : ℝ ↦ fuzzyRep d (su2RotSubgroup j k (-x)))
        (-fuzzyGen d j k * fuzzyRep d (su2RotSubgroup j k (-s))) s := by
      have h0 : HasDerivAt
          (fun y : ℝ ↦ fuzzyRep d (su2RotSubgroup j k y) *
            fuzzyRep d (su2RotSubgroup j k (-s)))
          (fuzzyGen d j k * fuzzyRep d (su2RotSubgroup j k (-s))) (-s + s) := by
        rw [neg_add_cancel]
        exact (hasDerivAt_fuzzyRep_su2RotSubgroup d j k).mul_const
          (fuzzyRep d (su2RotSubgroup j k (-s)))
      have hinner : HasDerivAt (fun x : ℝ ↦ -x + s) (-1) s := (hasDerivAt_id' s).neg.add_const s
      have hcomp := HasDerivAt.scomp (h := fun x : ℝ ↦ -x + s) s h0 hinner
      simp only [neg_smul, one_smul] at hcomp
      have hfun : (fun x : ℝ ↦ fuzzyRep d (su2RotSubgroup j k (-x + s)) *
          fuzzyRep d (su2RotSubgroup j k (-s))) =
          fun x : ℝ ↦ fuzzyRep d (su2RotSubgroup j k (-x)) := by
        funext x; rw [← map_mul, ← su2RotSubgroup_add, add_neg_cancel_right]
      have hval : -(fuzzyGen d j k * fuzzyRep d (su2RotSubgroup j k (-s))) =
          -fuzzyGen d j k * fuzzyRep d (su2RotSubgroup j k (-s)) := by rw [clm_neg_mul]
      rw [Function.comp_def, hfun, hval] at hcomp
      exact hcomp
    have hUpos : HasDerivAt (fun x : ℝ ↦ fuzzyRep d (su2RotSubgroup j k x))
        (fuzzyRep d (su2RotSubgroup j k s) * fuzzyGen d j k) s := by
      have h0 : HasDerivAt
          (fun y : ℝ ↦ fuzzyRep d (su2RotSubgroup j k s) *
            fuzzyRep d (su2RotSubgroup j k y))
          (fuzzyRep d (su2RotSubgroup j k s) * fuzzyGen d j k) (s - s) := by
        rw [sub_self]
        exact (hasDerivAt_fuzzyRep_su2RotSubgroup d j k).const_mul
          (fuzzyRep d (su2RotSubgroup j k s))
      have hcomp := HasDerivAt.scomp (h := fun x : ℝ ↦ x - s) s h0 ((hasDerivAt_id' s).sub_const s)
      simp only [one_smul] at hcomp
      have hfun : (fun x : ℝ ↦ fuzzyRep d (su2RotSubgroup j k s) *
          fuzzyRep d (su2RotSubgroup j k (x - s))) =
          fun x : ℝ ↦ fuzzyRep d (su2RotSubgroup j k x) := by
        funext x; rw [← map_mul, ← su2RotSubgroup_add, add_sub_cancel]
      simpa [Function.comp_def, hfun] using hcomp
    have hHfn : H = fun x : ℝ ↦
        fuzzyRep d (su2RotSubgroup j k (-x)) * g x * fuzzyRep d (su2RotSubgroup j k x) := by
      funext x
      rw [show H x = fuzzyConjugation d (su2RotSubgroup j k (-x)) (g x) from rfl,
        fuzzyConjugation_def, ← su2RotSubgroup_neg, neg_neg]
    rw [hHfn]
    have hprod := (hUneg.mul (hg' s)).mul hUpos
    dsimp only [Pi.mul_apply] at hprod
    have hcommU : fuzzyGen d j k * fuzzyRep d (su2RotSubgroup j k (-s)) =
        fuzzyRep d (su2RotSubgroup j k (-s)) * fuzzyGen d j k := by
      have hd1 : HasDerivAt (fun x : ℝ ↦ fuzzyRep d (su2RotSubgroup j k (x - s)))
          (fuzzyGen d j k * fuzzyRep d (su2RotSubgroup j k (-s))) 0 := by
        have h := (hasDerivAt_fuzzyRep_su2RotSubgroup d j k).mul_const
          (fuzzyRep d (su2RotSubgroup j k (-s)))
        have hfn : (fun x : ℝ ↦ fuzzyRep d (su2RotSubgroup j k x) *
            fuzzyRep d (su2RotSubgroup j k (-s))) =
            fun x : ℝ ↦ fuzzyRep d (su2RotSubgroup j k (x - s)) := by
          funext x; rw [← map_mul, ← su2RotSubgroup_add, sub_eq_add_neg]
        rwa [hfn] at h
      have hd2 : HasDerivAt (fun x : ℝ ↦ fuzzyRep d (su2RotSubgroup j k (x - s)))
          (fuzzyRep d (su2RotSubgroup j k (-s)) * fuzzyGen d j k) 0 := by
        have h := (hasDerivAt_fuzzyRep_su2RotSubgroup d j k).const_mul
          (fuzzyRep d (su2RotSubgroup j k (-s)))
        have hfn : (fun x : ℝ ↦ fuzzyRep d (su2RotSubgroup j k (-s)) *
            fuzzyRep d (su2RotSubgroup j k x)) =
            fun x : ℝ ↦ fuzzyRep d (su2RotSubgroup j k (x - s)) := by
          funext x; rw [← map_mul, ← su2RotSubgroup_add, neg_add_eq_sub]
        rwa [hfn] at h
      exact hd1.unique hd2
    have hzero :
        ((-fuzzyGen d j k * fuzzyRep d (su2RotSubgroup j k (-s)) * g s +
            fuzzyRep d (su2RotSubgroup j k (-s)) * (fuzzyGen d j k * g s - g s * fuzzyGen d j k)) *
          fuzzyRep d (su2RotSubgroup j k s) +
          fuzzyRep d (su2RotSubgroup j k (-s)) * g s *
            (fuzzyRep d (su2RotSubgroup j k s) * fuzzyGen d j k)) = 0 := by
      have hcommU' : fuzzyRep d (su2RotSubgroup j k s) * fuzzyGen d j k =
          fuzzyGen d j k * fuzzyRep d (su2RotSubgroup j k s) := by
        have h := congrArg (fun X ↦ fuzzyRep d (su2RotSubgroup j k s) * X *
          fuzzyRep d (su2RotSubgroup j k s)) hcommU
        have h1 : fuzzyRep d (su2RotSubgroup j k s) * fuzzyRep d (su2RotSubgroup j k (-s)) = 1 := by
          rw [← map_mul, ← su2RotSubgroup_add, add_neg_cancel, su2RotSubgroup_zero, map_one]
        have h2 : fuzzyRep d (su2RotSubgroup j k (-s)) * fuzzyRep d (su2RotSubgroup j k s) = 1 := by
          rw [← map_mul, ← su2RotSubgroup_add, neg_add_cancel, su2RotSubgroup_zero, map_one]
        simp only [mul_assoc, h2, mul_one] at h
        rw [← mul_assoc (fuzzyRep d (su2RotSubgroup j k s)), h1, one_mul] at h
        exact h
      rw [clm_neg_mul, hcommU, hcommU']
      simp only [mul_sub, sub_mul, add_mul, clm_neg_mul, mul_assoc]
      abel
    rwa [hzero] at hprod
  have hconst : H t = H 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hH' s).differentiableAt) (fun s ↦ (hH' s).deriv) t 0
  have hH0 : H 0 = g 0 := by simp [H, su2RotSubgroup_zero]
  rw [hH0] at hconst
  calc fuzzyConjugation d (su2RotSubgroup j k t) (g 0)
      = fuzzyConjugation d (su2RotSubgroup j k t) (H t) := by rw [hconst]
    _ = g t := by
      dsimp only [H]
      rw [← fuzzyConjugation_mul, ← su2RotSubgroup_add, add_neg_cancel, su2RotSubgroup_zero,
        fuzzyConjugation_one]

private lemma fuzzyConjugation_su2RotSubgroup_01_linGen (d : ℕ) (t : ℝ) (v : Fin 3 → ℝ) :
    fuzzyConjugation d (su2RotSubgroup 0 1 t) (linGen d v) =
      linGen d ![Real.cos t * v 0 + Real.sin t * v 1,
        -Real.sin t * v 0 + Real.cos t * v 1, v 2] := by
  let g : ℝ → (FuzzyV d →L[ℂ] FuzzyV d) := fun s ↦
    linGen d ![Real.cos s * v 0 + Real.sin s * v 1,
      -Real.sin s * v 0 + Real.cos s * v 1, v 2]
  have hg' : ∀ s : ℝ, HasDerivAt g (fuzzyGen d 0 1 * g s - g s * fuzzyGen d 0 1) s := fun s ↦ by
    have hc0 : HasDerivAt (fun x : ℝ ↦ ((Real.cos x * v 0 + Real.sin x * v 1 : ℝ) : ℂ))
        (((-Real.sin s * v 0 + Real.cos s * v 1 : ℝ) : ℂ)) s :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s
        (((Real.hasDerivAt_cos s).mul_const (v 0)).add ((Real.hasDerivAt_sin s).mul_const (v 1)))
    have hc1 : HasDerivAt (fun x : ℝ ↦ ((-Real.sin x * v 0 + Real.cos x * v 1 : ℝ) : ℂ))
        (((-(Real.cos s * v 0 + Real.sin s * v 1) : ℝ) : ℂ)) s := by
      have h1 := (((Real.hasDerivAt_sin s).neg.mul_const (v 0)).add
        ((Real.hasDerivAt_cos s).mul_const (v 1)))
      have h2 : -Real.cos s * v 0 + -Real.sin s * v 1 = -(Real.cos s * v 0 + Real.sin s * v 1) := by
        ring
      rw [h2] at h1
      exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s h1
    have hderiv := ((hc0.smul_const (fuzzyGen d 1 2)).sub (hc1.smul_const (fuzzyGen d 0 2))).add
      (hasDerivAt_const s ((v 2 : ℂ) • fuzzyGen d 0 1))
    have hcomm01_12 : fuzzyGen d 0 1 * fuzzyGen d 1 2 - fuzzyGen d 1 2 * fuzzyGen d 0 1 =
        fuzzyGen d 0 2 := by simpa using fuzzyGen_comm d 0 1 1 2
    have hcomm01_02 : fuzzyGen d 0 1 * fuzzyGen d 0 2 - fuzzyGen d 0 2 * fuzzyGen d 0 1 =
        -fuzzyGen d 1 2 := by simpa using fuzzyGen_comm d 0 1 0 2
    have hrhs :
        (((-Real.sin s * v 0 + Real.cos s * v 1 : ℝ) : ℂ) • fuzzyGen d 1 2 -
          ((-(Real.cos s * v 0 + Real.sin s * v 1) : ℝ) : ℂ) • fuzzyGen d 0 2) + 0 =
        fuzzyGen d 0 1 * g s - g s * fuzzyGen d 0 1 := by
      simp only [g, linGen, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, add_zero, mul_add, mul_sub, add_mul, sub_mul,
        mul_smul_comm, smul_mul_assoc]
      have hrearr :
          (((Real.cos s * v 0 + Real.sin s * v 1 : ℝ) : ℂ) • (fuzzyGen d 0 1 * fuzzyGen d 1 2) -
            ((-Real.sin s * v 0 + Real.cos s * v 1 : ℝ) : ℂ) • (fuzzyGen d 0 1 * fuzzyGen d 0 2) +
            (v 2 : ℂ) • (fuzzyGen d 0 1 * fuzzyGen d 0 1)) -
          (((Real.cos s * v 0 + Real.sin s * v 1 : ℝ) : ℂ) • (fuzzyGen d 1 2 * fuzzyGen d 0 1) -
            ((-Real.sin s * v 0 + Real.cos s * v 1 : ℝ) : ℂ) • (fuzzyGen d 0 2 * fuzzyGen d 0 1) +
            (v 2 : ℂ) • (fuzzyGen d 0 1 * fuzzyGen d 0 1)) =
          ((Real.cos s * v 0 + Real.sin s * v 1 : ℝ) : ℂ) •
            (fuzzyGen d 0 1 * fuzzyGen d 1 2 - fuzzyGen d 1 2 * fuzzyGen d 0 1) -
          ((-Real.sin s * v 0 + Real.cos s * v 1 : ℝ) : ℂ) •
            (fuzzyGen d 0 1 * fuzzyGen d 0 2 - fuzzyGen d 0 2 * fuzzyGen d 0 1) := by
        simp only [smul_sub]; abel
      rw [hrearr, hcomm01_12, hcomm01_02, smul_neg, sub_neg_eq_add]
      push_cast
      rw [clm_neg_smul, sub_neg_eq_add]
      abel
    rw [← hrhs]
    exact hderiv
  have hg0 : g 0 = linGen d v := by simp [g, linGen]
  have h := fuzzyConjugation_su2RotSubgroup_eq_of_hasDerivAt d 0 1 g hg' t
  rwa [hg0] at h

private lemma fuzzyConjugation_su2RotSubgroup_02_linGen (d : ℕ) (t : ℝ) (v : Fin 3 → ℝ) :
    fuzzyConjugation d (su2RotSubgroup 0 2 t) (linGen d v) =
      linGen d ![Real.cos t * v 0 + Real.sin t * v 2, v 1,
        -Real.sin t * v 0 + Real.cos t * v 2] := by
  let g : ℝ → (FuzzyV d →L[ℂ] FuzzyV d) := fun s ↦
    linGen d ![Real.cos s * v 0 + Real.sin s * v 2, v 1,
      -Real.sin s * v 0 + Real.cos s * v 2]
  have hg' : ∀ s : ℝ, HasDerivAt g (fuzzyGen d 0 2 * g s - g s * fuzzyGen d 0 2) s := fun s ↦ by
    have hc0 : HasDerivAt (fun x : ℝ ↦ ((Real.cos x * v 0 + Real.sin x * v 2 : ℝ) : ℂ))
        (((-Real.sin s * v 0 + Real.cos s * v 2 : ℝ) : ℂ)) s :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s
        (((Real.hasDerivAt_cos s).mul_const (v 0)).add ((Real.hasDerivAt_sin s).mul_const (v 2)))
    have hc2 : HasDerivAt (fun x : ℝ ↦ ((-Real.sin x * v 0 + Real.cos x * v 2 : ℝ) : ℂ))
        (((-(Real.cos s * v 0 + Real.sin s * v 2) : ℝ) : ℂ)) s := by
      have h1 := (((Real.hasDerivAt_sin s).neg.mul_const (v 0)).add
        ((Real.hasDerivAt_cos s).mul_const (v 2)))
      have h2 : -Real.cos s * v 0 + -Real.sin s * v 2 = -(Real.cos s * v 0 + Real.sin s * v 2) := by
        ring
      rw [h2] at h1
      exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s h1
    have hderiv := ((hc0.smul_const (fuzzyGen d 1 2)).sub
      (hasDerivAt_const s ((v 1 : ℂ) • fuzzyGen d 0 2))).add (hc2.smul_const (fuzzyGen d 0 1))
    have hcomm02_12 : fuzzyGen d 0 2 * fuzzyGen d 1 2 - fuzzyGen d 1 2 * fuzzyGen d 0 2 =
        -fuzzyGen d 0 1 := by simpa using fuzzyGen_comm d 0 2 1 2
    have hcomm02_01 : fuzzyGen d 0 2 * fuzzyGen d 0 1 - fuzzyGen d 0 1 * fuzzyGen d 0 2 =
        fuzzyGen d 1 2 := by
      have h := fuzzyGen_comm d 0 1 0 2
      have h1 : fuzzyGen d 0 1 * fuzzyGen d 0 2 - fuzzyGen d 0 2 * fuzzyGen d 0 1 =
          -fuzzyGen d 1 2 := by simpa using h
      rw [← neg_sub, h1, neg_neg]
    have hrhs :
        (((-Real.sin s * v 0 + Real.cos s * v 2 : ℝ) : ℂ) • fuzzyGen d 1 2 - 0) +
          ((-(Real.cos s * v 0 + Real.sin s * v 2) : ℝ) : ℂ) • fuzzyGen d 0 1 =
        fuzzyGen d 0 2 * g s - g s * fuzzyGen d 0 2 := by
      simp only [g, linGen, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, sub_zero, mul_add, mul_sub, add_mul, sub_mul,
        mul_smul_comm, smul_mul_assoc]
      have hrearr :
          (((Real.cos s * v 0 + Real.sin s * v 2 : ℝ) : ℂ) • (fuzzyGen d 0 2 * fuzzyGen d 1 2) -
            (v 1 : ℂ) • (fuzzyGen d 0 2 * fuzzyGen d 0 2) +
            ((-Real.sin s * v 0 + Real.cos s * v 2 : ℝ) : ℂ) • (fuzzyGen d 0 2 * fuzzyGen d 0 1)) -
          (((Real.cos s * v 0 + Real.sin s * v 2 : ℝ) : ℂ) • (fuzzyGen d 1 2 * fuzzyGen d 0 2) -
            (v 1 : ℂ) • (fuzzyGen d 0 2 * fuzzyGen d 0 2) +
            ((-Real.sin s * v 0 + Real.cos s * v 2 : ℝ) : ℂ) • (fuzzyGen d 0 1 * fuzzyGen d 0 2)) =
          ((Real.cos s * v 0 + Real.sin s * v 2 : ℝ) : ℂ) •
            (fuzzyGen d 0 2 * fuzzyGen d 1 2 - fuzzyGen d 1 2 * fuzzyGen d 0 2) +
          ((-Real.sin s * v 0 + Real.cos s * v 2 : ℝ) : ℂ) •
            (fuzzyGen d 0 2 * fuzzyGen d 0 1 - fuzzyGen d 0 1 * fuzzyGen d 0 2) := by
        simp only [smul_sub]; abel
      rw [hrearr, hcomm02_12, hcomm02_01, smul_neg]
      push_cast
      rw [clm_neg_smul]
      abel
    rw [← hrhs]
    exact hderiv
  have hg0 : g 0 = linGen d v := by simp [g, linGen]
  have h := fuzzyConjugation_su2RotSubgroup_eq_of_hasDerivAt d 0 2 g hg' t
  rwa [hg0] at h

private lemma su2_euler_factorization (u : TauCeti.SU2) :
    ∃ α β γ : ℝ, u = su2RotSubgroup 0 1 α * su2RotSubgroup 0 2 β * su2RotSubgroup 0 1 γ := by
  let a : ℂ := (u : Matrix (Fin 2) (Fin 2) ℂ) 0 0
  let b : ℂ := (u : Matrix (Fin 2) (Fin 2) ℂ) 1 0
  have hunit : (u : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (u : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.specialUnitaryGroup_le_unitaryGroup u.2)
  have hunit' : (u : Matrix (Fin 2) (Fin 2) ℂ) * (u : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (Matrix.specialUnitaryGroup_le_unitaryGroup u.2)
  have hdet : (u : Matrix (Fin 2) (Fin 2) ℂ).det = 1 :=
    (Matrix.mem_specialUnitaryGroup_iff.mp u.2).2
  have hnorm_sq : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 := by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 0).re) hunit
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Matrix.one_apply_eq, Complex.one_re, Complex.add_re] at h00
    have ha : (starRingEnd ℂ a * a).re = ‖a‖ ^ 2 := by
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hb : (starRingEnd ℂ b * b).re = ‖b‖ ^ 2 := by
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    simpa [a, b, ha, hb] using h00
  have hadj : (u : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = Matrix.adjugate (u : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hmul := Matrix.mul_adjugate (u : Matrix (Fin 2) (Fin 2) ℂ)
    rw [hdet, one_smul] at hmul
    calc (u : Matrix (Fin 2) (Fin 2) ℂ)ᴴ
        = (u : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * 1 := (mul_one _).symm
      _ = (u : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * ((u : Matrix (Fin 2) (Fin 2) ℂ) *
          Matrix.adjugate (u : Matrix (Fin 2) (Fin 2) ℂ)) := by rw [hmul]
      _ = ((u : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * (u : Matrix (Fin 2) (Fin 2) ℂ)) *
          Matrix.adjugate (u : Matrix (Fin 2) (Fin 2) ℂ) := (mul_assoc _ _ _).symm
      _ = Matrix.adjugate (u : Matrix (Fin 2) (Fin 2) ℂ) := by rw [hunit, one_mul]
  have h01_eq : (u : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = -starRingEnd ℂ b := by
    have h01' := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ starRingEnd ℂ (M 1 0)) hadj
    simpa [b, Matrix.conjTranspose_apply, Matrix.adjugate_fin_two] using h01'
  have h11_eq : (u : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = starRingEnd ℂ a := by
    have h11' := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 1) hadj
    have h11'' := congrArg (starRingEnd ℂ) h11'
    simpa [a, Matrix.conjTranspose_apply, Matrix.adjugate_fin_two] using h11''
  have ha_le : ‖a‖ ≤ 1 := by
    nlinarith [norm_nonneg a, norm_nonneg b]
  let θ : ℝ := Real.arccos ‖a‖
  have hcosθ : Real.cos θ = ‖a‖ :=
    Real.cos_arccos (by linarith [norm_nonneg a]) ha_le
  have hsinθ : Real.sin θ = ‖b‖ := by
    have h0 : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_mem_Icc ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    have hsq : Real.sin θ ^ 2 = ‖b‖ ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq θ, hcosθ, hnorm_sq]
    exact (sq_eq_sq₀ h0 (norm_nonneg b)).mp hsq
  let φa : ℝ := Complex.arg a
  let φb : ℝ := Complex.arg b
  have ha_polar : (‖a‖ : ℂ) * Complex.exp (φa * Complex.I) = a :=
    Complex.norm_mul_exp_arg_mul_I a
  have hb_polar : (‖b‖ : ℂ) * Complex.exp (φb * Complex.I) = b :=
    Complex.norm_mul_exp_arg_mul_I b
  refine ⟨φa - φb, 2 * θ, φa + φb, ?_⟩
  apply Subtype.ext
  rw [Submonoid.coe_mul, Submonoid.coe_mul, su2RotSubgroup_01, su2RotSubgroup_01,
    TauCeti.SU2.coe_torusExp, TauCeti.SU2.coe_torusExp, coe_su2RotSubgroup]
  have h02ne : (0 : Fin 3) ≠ 2 := by decide
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h02ne), mul_div_cancel_left₀ _ two_ne_zero]
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
  · simp only [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, su2GenMat_02, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul,
      ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, mul_one,
      show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide]
    have hu00 : (u : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
        (‖a‖ : ℂ) * Complex.exp (φa * Complex.I) := ha_polar.symm
    rw [hu00, hcosθ, mul_comm (Complex.exp _) (‖a‖ : ℂ), mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  · simp only [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, su2GenMat_02, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul,
      ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, mul_one,
      show (0 : Fin 2) ≠ 1 by decide]
    have hu01 : (u : Matrix (Fin 2) (Fin 2) ℂ) 0 1 =
        -((‖b‖ : ℂ) * Complex.exp ((φb : ℂ) * -Complex.I)) := by
      have hbc := congrArg (starRingEnd ℂ) hb_polar
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj] at hbc
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I] at hbc
      rw [h01_eq, ← hbc]
    rw [hu01, hsinθ]
    have hcalc : Complex.exp (((φa - φb) / 2 : ℝ) * Complex.I) *
        (2 * (‖b‖ : ℂ) * -(1 / 2 : ℂ)) *
        Complex.exp (-(((φa + φb) / 2 : ℝ) * Complex.I)) =
        -((‖b‖ : ℂ) * Complex.exp ((φb : ℂ) * -Complex.I)) := by
      have hexp : Complex.exp (((φa - φb) / 2 : ℝ) * Complex.I) *
          Complex.exp (-(((φa + φb) / 2 : ℝ) * Complex.I)) =
          Complex.exp ((φb : ℂ) * -Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      linear_combination -(‖b‖ : ℂ) * hexp
    exact hcalc.symm
  · simp only [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, su2GenMat_02, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul,
      ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, mul_one,
      show (1 : Fin 2) ≠ 0 by decide]
    have hu10 : (u : Matrix (Fin 2) (Fin 2) ℂ) 1 0 =
        (‖b‖ : ℂ) * Complex.exp (φb * Complex.I) := hb_polar.symm
    rw [hu10, hsinθ]
    have hcalc : Complex.exp (-(((φa - φb) / 2 : ℝ) * Complex.I)) *
        (2 * (‖b‖ : ℂ) * (1 / 2 : ℂ)) *
        Complex.exp (((φa + φb) / 2 : ℝ) * Complex.I) =
        (‖b‖ : ℂ) * Complex.exp ((φb : ℂ) * Complex.I) := by
      have hexp : Complex.exp (-(((φa - φb) / 2 : ℝ) * Complex.I)) *
          Complex.exp (((φa + φb) / 2 : ℝ) * Complex.I) =
          Complex.exp ((φb : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      linear_combination (‖b‖ : ℂ) * hexp
    exact hcalc.symm
  · simp only [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, su2GenMat_02, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul,
      ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, mul_one,
      show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide]
    have hu11 : (u : Matrix (Fin 2) (Fin 2) ℂ) 1 1 =
        (‖a‖ : ℂ) * Complex.exp ((φa : ℂ) * -Complex.I) := by
      have hac := congrArg (starRingEnd ℂ) ha_polar
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj] at hac
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I] at hac
      rw [h11_eq, ← hac]
    rw [hu11, hcosθ]
    have hcalc : Complex.exp (-(((φa - φb) / 2 : ℝ) * Complex.I)) *
        (‖a‖ : ℂ) * Complex.exp (-(((φa + φb) / 2 : ℝ) * Complex.I)) =
        (‖a‖ : ℂ) * Complex.exp ((φa : ℂ) * -Complex.I) := by
      have hexp : Complex.exp (-(((φa - φb) / 2 : ℝ) * Complex.I)) *
          Complex.exp (-(((φa + φb) / 2 : ℝ) * Complex.I)) =
          Complex.exp ((φa : ℂ) * -Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      linear_combination (‖a‖ : ℂ) * hexp
    exact hcalc.symm

private lemma exists_unit_vec_fuzzyConjugation_fuzzyGen_01 (d : ℕ) (u : TauCeti.SU2) :
    ∃ c : Fin 3 → ℝ, c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 = 1 ∧
      fuzzyConjugation d u (fuzzyGen d 0 1) = linGen d c := by
  have hpres : ∀ (w : TauCeti.SU2) (v : Fin 3 → ℝ),
      (∀ t : ℝ, ∃ v' : Fin 3 → ℝ,
        v' 0 ^ 2 + v' 1 ^ 2 + v' 2 ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 ∧
        fuzzyConjugation d (su2RotSubgroup 0 1 t) (linGen d v) = linGen d v') := fun _ v t ↦ by
    refine ⟨![Real.cos t * v 0 + Real.sin t * v 1,
      -Real.sin t * v 0 + Real.cos t * v 1, v 2], ?_,
      fuzzyConjugation_su2RotSubgroup_01_linGen d t v⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    nlinarith [Real.cos_sq_add_sin_sq t]
  have hpres02 : ∀ (v : Fin 3 → ℝ) (t : ℝ), ∃ v' : Fin 3 → ℝ,
      v' 0 ^ 2 + v' 1 ^ 2 + v' 2 ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 ∧
      fuzzyConjugation d (su2RotSubgroup 0 2 t) (linGen d v) = linGen d v' := fun v t ↦ by
    refine ⟨![Real.cos t * v 0 + Real.sin t * v 2, v 1,
      -Real.sin t * v 0 + Real.cos t * v 2], ?_,
      fuzzyConjugation_su2RotSubgroup_02_linGen d t v⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    nlinarith [Real.cos_sq_add_sin_sq t]
  obtain ⟨α, β, γ, rfl⟩ := su2_euler_factorization u
  have h0 : fuzzyGen d 0 1 = linGen d ![0, 0, 1] := by
    dsimp only [linGen]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Complex.ofReal_zero, Complex.ofReal_one]
    rw [clm_zero_smul, clm_zero_smul, sub_self, zero_add, one_smul]
  obtain ⟨c1, hc1_norm, hc1⟩ := hpres 1 ![0, 0, 1] γ
  obtain ⟨c2, hc2_norm, hc2⟩ := hpres02 c1 β
  obtain ⟨c3, hc3_norm, hc3⟩ := hpres 1 c2 α
  refine ⟨c3, ?_, ?_⟩
  · rw [hc3_norm, hc2_norm, hc1_norm]; norm_num
  · rw [h0, fuzzyConjugation_mul, fuzzyConjugation_mul, hc1, hc2, hc3]

/-- Conjugation Lipschitz bound on `L(V_{d+1})`:
`‖α_g(T) - T‖ ≤ 2√3 · so3Angle(g) · L_d(T)`. -/
theorem norm_fuzzyConjugation_sub_le (d : ℕ) (g : TauCeti.SU2)
    (T : FuzzyV d →L[ℂ] FuzzyV d) :
    ‖fuzzyConjugation d g T - T‖ ≤
      2 * Real.sqrt 3 * so3Angle g *
        (fuzzySpectralTriple d).lipSeminorm (fuzzyOpOfCLM d T) := by
  obtain ⟨θ, ⟨hθ0, hθπ⟩, hconj⟩ := TauCeti.SU2.exists_isConj_torusExp_mem_Icc g
  rw [isConj_iff] at hconj
  obtain ⟨c, hc⟩ := hconj
  let u : TauCeti.SU2 := c⁻¹
  have hg : g = u * TauCeti.SU2.torusExp θ * u⁻¹ := by
    calc g = u * (c * g * c⁻¹) * u⁻¹ := by simp [u, mul_assoc]
      _ = u * TauCeti.SU2.torusExp θ * u⁻¹ := by rw [hc]
  have hang : so3Angle g = min θ (Real.pi - θ) := by
    rw [hg, so3Angle_conj, so3Angle_torusExp θ hθ0 hθπ]
  let s : ℝ := if θ ≤ Real.pi / 2 then θ else θ - Real.pi
  have habs_s : |s| = so3Angle g := by
    rw [hang]
    by_cases h : θ ≤ Real.pi / 2
    · have hle : θ ≤ Real.pi - θ := by linarith
      simp only [s, h, ↓reduceIte, abs_of_nonneg hθ0, min_eq_left hle]
    · push Not at h
      have hle : Real.pi - θ ≤ θ := by linarith
      simp only [s, not_le.mpr h, ↓reduceIte, abs_of_nonpos (by linarith : θ - Real.pi ≤ 0),
        neg_sub, min_eq_right hle]
  let S : FuzzyV d →L[ℂ] FuzzyV d := fuzzyConjugation d u⁻¹ T
  have htorus : fuzzyConjugation d (TauCeti.SU2.torusExp θ) S =
      fuzzyConjugation d (TauCeti.SU2.torusExp s) S := by
    by_cases h : θ ≤ Real.pi / 2
    · simp [s, h]
    · simp only [s, h, ↓reduceIte]
      rw [torusExp_sub_pi, fuzzyConjugation_mul, fuzzyConjugation_spinNegOne]
  have hnorm_eq : ‖fuzzyConjugation d g T - T‖ =
      ‖fuzzyConjugation d (su2RotSubgroup 0 1 (2 * s)) S - S‖ := by
    have h1 : fuzzyConjugation d g T - T =
        fuzzyConjugation d u (fuzzyConjugation d (TauCeti.SU2.torusExp θ) S - S) := by
      have hsub : fuzzyConjugation d u (fuzzyConjugation d (TauCeti.SU2.torusExp θ) S - S) =
          fuzzyConjugation d u (fuzzyConjugation d (TauCeti.SU2.torusExp θ) S) -
            fuzzyConjugation d u S := by
        rw [sub_eq_add_neg, fuzzyConjugation_add, ← clm_neg_one_smul S,
          fuzzyConjugation_smul, clm_neg_one_smul, ← sub_eq_add_neg]
      rw [hsub, hg, fuzzyConjugation_mul, fuzzyConjugation_mul]
      simp only [S, ← fuzzyConjugation_mul, mul_inv_cancel, fuzzyConjugation_one]
    rw [h1, norm_fuzzyConjugation, htorus, su2RotSubgroup_01,
      mul_div_cancel_left₀ s two_ne_zero]
  rw [hnorm_eq]
  have hmvt : ‖fuzzyConjugation d (su2RotSubgroup 0 1 (2 * s)) S -
      fuzzyConjugation d (su2RotSubgroup 0 1 0) S‖ ≤
      ‖fuzzyGen d 0 1 * S - S * fuzzyGen d 0 1‖ * ‖(2 * s : ℝ) - 0‖ := by
    refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t : ℝ ↦ fuzzyConjugation d (su2RotSubgroup 0 1 t) S)
      (f' := fun t : ℝ ↦ fuzzyConjugation d (su2RotSubgroup 0 1 t)
        (fuzzyGen d 0 1 * S - S * fuzzyGen d 0 1))
      (s := Set.univ)
      (fun t _ ↦ (hasDerivAt_fuzzyConjugation_at d 0 1 S t).hasDerivWithinAt)
      (fun t _ ↦ by rw [norm_fuzzyConjugation])
      convex_univ (Set.mem_univ 0) (Set.mem_univ (2 * s))
  rw [su2RotSubgroup_zero, fuzzyConjugation_one, sub_zero, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), habs_s] at hmvt
  have hcomm_eq : ‖fuzzyGen d 0 1 * S - S * fuzzyGen d 0 1‖ =
      ‖fuzzyConjugation d u (fuzzyGen d 0 1) * T - T * fuzzyConjugation d u (fuzzyGen d 0 1)‖ := by
    have hconj_comm :
        fuzzyConjugation d u (fuzzyGen d 0 1 * S - S * fuzzyGen d 0 1) =
          fuzzyConjugation d u (fuzzyGen d 0 1) * T -
            T * fuzzyConjugation d u (fuzzyGen d 0 1) := by
      have hsub : fuzzyConjugation d u (fuzzyGen d 0 1 * S - S * fuzzyGen d 0 1) =
          fuzzyConjugation d u (fuzzyGen d 0 1 * S) -
            fuzzyConjugation d u (S * fuzzyGen d 0 1) := by
        rw [sub_eq_add_neg, fuzzyConjugation_add, ← clm_neg_one_smul (S * fuzzyGen d 0 1),
          fuzzyConjugation_smul, clm_neg_one_smul, ← sub_eq_add_neg]
      rw [hsub, fuzzyConjugation_comp, fuzzyConjugation_comp]
      simp only [S, ← fuzzyConjugation_mul, mul_inv_cancel, fuzzyConjugation_one]
    rw [← norm_fuzzyConjugation d u, hconj_comm]
  obtain ⟨v, hv_norm, hv_eq⟩ := exists_unit_vec_fuzzyConjugation_fuzzyGen_01 d u
  have hcomm_le :
      ‖fuzzyConjugation d u (fuzzyGen d 0 1) * T - T * fuzzyConjugation d u (fuzzyGen d 0 1)‖ ≤
        Real.sqrt 3 * (fuzzySpectralTriple d).lipSeminorm (fuzzyOpOfCLM d T) := by
    rw [hv_eq]
    have hlin : linGen d v * T - T * linGen d v =
        (v 0 : ℂ) • (fuzzyGen d 1 2 * T - T * fuzzyGen d 1 2) -
        (v 1 : ℂ) • (fuzzyGen d 0 2 * T - T * fuzzyGen d 0 2) +
        (v 2 : ℂ) • (fuzzyGen d 0 1 * T - T * fuzzyGen d 0 1) := by
      simp only [linGen, add_mul, sub_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm,
        smul_sub]
      abel
    rw [hlin]
    set L := (fuzzySpectralTriple d).lipSeminorm (fuzzyOpOfCLM d T)
    have hcs : |v 0| + |v 1| + |v 2| ≤ Real.sqrt 3 := by
      have hsq : (|v 0| + |v 1| + |v 2|) ^ 2 ≤ Real.sqrt 3 ^ 2 := by
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
        have h0 : |v 0| ^ 2 = v 0 ^ 2 := sq_abs _
        have h1 : |v 1| ^ 2 = v 1 ^ 2 := sq_abs _
        have h2 : |v 2| ^ 2 = v 2 ^ 2 := sq_abs _
        nlinarith [sq_nonneg (|v 0| - |v 1|), sq_nonneg (|v 1| - |v 2|),
          sq_nonneg (|v 2| - |v 0|), hv_norm]
      exact (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg 3)).mp hsq
    have hL_nonneg : 0 ≤ L := by
      rw [show L = (fuzzySpectralTriple d).lipSeminorm (fuzzyOpOfCLM d T) from rfl,
        lipSeminorm_fuzzySpectralTriple]
      exact norm_nonneg _
    calc ‖(v 0 : ℂ) • (fuzzyGen d 1 2 * T - T * fuzzyGen d 1 2) -
            (v 1 : ℂ) • (fuzzyGen d 0 2 * T - T * fuzzyGen d 0 2) +
            (v 2 : ℂ) • (fuzzyGen d 0 1 * T - T * fuzzyGen d 0 1)‖
        ≤ ‖(v 0 : ℂ) • (fuzzyGen d 1 2 * T - T * fuzzyGen d 1 2) -
            (v 1 : ℂ) • (fuzzyGen d 0 2 * T - T * fuzzyGen d 0 2)‖ +
          ‖(v 2 : ℂ) • (fuzzyGen d 0 1 * T - T * fuzzyGen d 0 1)‖ := norm_add_le _ _
      _ ≤ ‖(v 0 : ℂ) • (fuzzyGen d 1 2 * T - T * fuzzyGen d 1 2)‖ +
          ‖(v 1 : ℂ) • (fuzzyGen d 0 2 * T - T * fuzzyGen d 0 2)‖ +
          ‖(v 2 : ℂ) • (fuzzyGen d 0 1 * T - T * fuzzyGen d 0 1)‖ := by
            gcongr; exact norm_sub_le _ _
      _ = |v 0| * ‖fuzzyGen d 1 2 * T - T * fuzzyGen d 1 2‖ +
          |v 1| * ‖fuzzyGen d 0 2 * T - T * fuzzyGen d 0 2‖ +
          |v 2| * ‖fuzzyGen d 0 1 * T - T * fuzzyGen d 0 1‖ := by
            simp [norm_smul]
      _ ≤ |v 0| * L + |v 1| * L + |v 2| * L := by
            gcongr
            · exact norm_comm_fuzzyGen_le_lipSeminorm d 1 2 T
            · exact norm_comm_fuzzyGen_le_lipSeminorm d 0 2 T
            · exact norm_comm_fuzzyGen_le_lipSeminorm d 0 1 T
      _ = (|v 0| + |v 1| + |v 2|) * L := by ring
      _ ≤ Real.sqrt 3 * L := by gcongr
  calc ‖fuzzyConjugation d (su2RotSubgroup 0 1 (2 * s)) S - S‖
      ≤ ‖fuzzyGen d 0 1 * S - S * fuzzyGen d 0 1‖ * (2 * so3Angle g) := hmvt
    _ = ‖fuzzyConjugation d u (fuzzyGen d 0 1) * T -
          T * fuzzyConjugation d u (fuzzyGen d 0 1)‖ * (2 * so3Angle g) := by rw [hcomm_eq]
    _ ≤ (Real.sqrt 3 * (fuzzySpectralTriple d).lipSeminorm (fuzzyOpOfCLM d T)) *
          (2 * so3Angle g) := by
            gcongr
            exact mul_nonneg (by norm_num) (so3Angle_nonneg g)
    _ = 2 * Real.sqrt 3 * so3Angle g *
          (fuzzySpectralTriple d).lipSeminorm (fuzzyOpOfCLM d T) := by ring

end ConjugationLipschitz

/-! ### 2. Smooth `SO(3)` Class-Function Approximate Identity -/

section ClassKernel

/-- The smooth `SO(3)`-invariant class function `(Re(tr(g)) / 2)^2` on `SU(2)`. -/
def su2CosSq (g : TauCeti.SU2) : ℝ :=
  ((Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)).re / 2) ^ 2

theorem su2CosSq_def (g : TauCeti.SU2) :
    su2CosSq g = ((Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)).re / 2) ^ 2 := by rfl

theorem su2CosSq_nonneg (g : TauCeti.SU2) : 0 ≤ su2CosSq g := sq_nonneg _

theorem su2CosSq_le_one (g : TauCeti.SU2) : su2CosSq g ≤ 1 := by
  rw [su2CosSq_def]
  have htr : |(Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)).re| ≤ 2 :=
    (Complex.abs_re_le_norm _).trans (TauCeti.SU2.norm_trace_le_two g)
  have hhalf : |(Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)).re / 2| ≤ 1 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  nlinarith [sq_abs ((Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)).re / 2), abs_nonneg
    ((Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)).re / 2)]

theorem continuous_su2CosSq : Continuous su2CosSq :=
  ((Complex.continuous_re.comp continuous_su2_trace).div_const 2).pow 2

theorem su2CosSq_conj (u g : TauCeti.SU2) : su2CosSq (u * g * u⁻¹) = su2CosSq g := by
  have hconj : IsConj (u * g * u⁻¹) g := by
    rw [isConj_iff]
    exact ⟨u⁻¹, by group⟩
  simp only [su2CosSq_def, TauCeti.SU2.trace_eq_of_isConj hconj]

theorem su2CosSq_torusExp (θ : ℝ) : su2CosSq (TauCeti.SU2.torusExp θ) = Real.cos θ ^ 2 := by
  rw [su2CosSq_def, TauCeti.SU2.trace_torusExp,
    show (2 : ℂ) = ((2 : ℝ) : ℂ) from rfl, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

private lemma weyl_integration_formula_real {f : TauCeti.SU2 → ℝ} (hf : Continuous f)
    (hconj : ∀ u g : TauCeti.SU2, f (u * g * u⁻¹) = f g) :
    ∫ g, f g ∂TauCeti.haarProb TauCeti.SU2 =
      (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, f (TauCeti.SU2.torusExp θ) * Real.sin θ ^ 2 := by
  have hC := TauCeti.SU2.weyl_integration_formula (f := fun g ↦ (f g : ℂ))
    (Complex.continuous_ofReal.comp hf) (fun u g ↦ by rw [hconj u g])
  have hL : (∫ g, (f g : ℂ) ∂TauCeti.haarProb TauCeti.SU2).re =
      ∫ g, f g ∂TauCeti.haarProb TauCeti.SU2 := by
    rw [integral_complex_ofReal, Complex.ofReal_re]
  have hR_int : (∫ θ in (0 : ℝ)..Real.pi,
      (f (TauCeti.SU2.torusExp θ) : ℂ) * ((4 * Real.sin θ ^ 2 : ℝ) : ℂ)) =
      (((∫ θ in (0 : ℝ)..Real.pi, f (TauCeti.SU2.torusExp θ) * (4 * Real.sin θ ^ 2)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    exact intervalIntegral.integral_congr fun θ _ ↦ by push_cast; ring
  have hre := congrArg Complex.re hC
  rw [hL, hR_int] at hre
  have hpi : ((1 / (2 * Real.pi) : ℂ) *
      (((∫ θ in (0 : ℝ)..Real.pi, f (TauCeti.SU2.torusExp θ) * (4 * Real.sin θ ^ 2)) : ℝ) : ℂ)).re =
      (1 / (2 * Real.pi)) *
        ∫ θ in (0 : ℝ)..Real.pi, f (TauCeti.SU2.torusExp θ) * (4 * Real.sin θ ^ 2) := by
    have h1 : (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by push_cast; rfl
    rw [h1, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hpi] at hre
  have hpull : ∫ θ in (0 : ℝ)..Real.pi, f (TauCeti.SU2.torusExp θ) * (4 * Real.sin θ ^ 2) =
      4 * ∫ θ in (0 : ℝ)..Real.pi, f (TauCeti.SU2.torusExp θ) * Real.sin θ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun θ _ ↦ by ring
  rw [hpull] at hre
  have hconst : (1 / (2 * Real.pi)) * (4 *
      ∫ θ in (0 : ℝ)..Real.pi, f (TauCeti.SU2.torusExp θ) * Real.sin θ ^ 2) =
      (2 / Real.pi) *
        ∫ θ in (0 : ℝ)..Real.pi, f (TauCeti.SU2.torusExp θ) * Real.sin θ ^ 2 := by
    field_simp [Real.pi_ne_zero]
    ring
  rw [hconst] at hre
  exact hre

theorem integral_su2CosSq_pow_pos (m : ℕ) :
    0 < ∫ g, su2CosSq g ^ m ∂TauCeti.haarProb TauCeti.SU2 := by
  rw [weyl_integration_formula_real (f := fun g ↦ su2CosSq g ^ m) (continuous_su2CosSq.pow m)
    (fun u g ↦ by rw [su2CosSq_conj])]
  refine mul_pos (div_pos two_pos Real.pi_pos) ?_
  have hcongr : ∫ θ in (0 : ℝ)..Real.pi,
        su2CosSq (TauCeti.SU2.torusExp θ) ^ m * Real.sin θ ^ 2 =
      ∫ θ in (0 : ℝ)..Real.pi, (Real.cos θ ^ 2) ^ m * Real.sin θ ^ 2 :=
    intervalIntegral.integral_congr fun θ _ ↦ by rw [su2CosSq_torusExp]
  rw [hcongr]
  refine intervalIntegral.integral_pos Real.pi_pos
    (((Real.continuous_cos.pow 2).pow m).mul (Real.continuous_sin.pow 2)).continuousOn
    (fun θ _ ↦ by positivity)
    ⟨Real.pi / 4, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
  have hcos : 0 < Real.cos (Real.pi / 4) := by
    rw [Real.cos_pi_div_four]; positivity
  have hsin : 0 < Real.sin (Real.pi / 4) := by
    rw [Real.sin_pi_div_four]; positivity
  positivity

/-- Normalized smooth `SO(3)`-invariant class-function kernel `K_m(g) ∝ (Re(tr(g))/2)^{2m}`
on `SU(2)`. -/
def su2ClassKernel (m : ℕ) (g : TauCeti.SU2) : ℝ :=
  (∫ h, su2CosSq h ^ m ∂TauCeti.haarProb TauCeti.SU2)⁻¹ * su2CosSq g ^ m

theorem su2ClassKernel_def (m : ℕ) (g : TauCeti.SU2) :
    su2ClassKernel m g =
      (∫ h, su2CosSq h ^ m ∂TauCeti.haarProb TauCeti.SU2)⁻¹ * su2CosSq g ^ m := by rfl

theorem su2ClassKernel_nonneg (m : ℕ) (g : TauCeti.SU2) : 0 ≤ su2ClassKernel m g := by
  rw [su2ClassKernel_def]
  exact mul_nonneg (inv_nonneg.mpr (integral_su2CosSq_pow_pos m).le)
    (pow_nonneg (su2CosSq_nonneg g) m)

theorem continuous_su2ClassKernel (m : ℕ) : Continuous (su2ClassKernel m) :=
  continuous_const.mul (continuous_su2CosSq.pow m)

theorem su2ClassKernel_conj (m : ℕ) (u g : TauCeti.SU2) :
    su2ClassKernel m (u * g * u⁻¹) = su2ClassKernel m g := by
  simp only [su2ClassKernel_def, su2CosSq_conj]

theorem integral_su2ClassKernel (m : ℕ) :
    ∫ g, su2ClassKernel m g ∂TauCeti.haarProb TauCeti.SU2 = 1 := by
  simp only [su2ClassKernel_def, MeasureTheory.integral_const_mul]
  exact inv_mul_cancel₀ (integral_su2CosSq_pow_pos m).ne'

/-- Vanishing first moment of the class-function approximate identity `su2ClassKernel m` against
the `SO(3)` angle `so3Angle`: `∫_{SU(2)} θ(g) K_m(g) dg → 0` as `m → ∞`. -/
theorem tendsto_su2ClassKernel_firstMoment :
    Tendsto (fun m ↦ ∫ g, so3Angle g * su2ClassKernel m g ∂TauCeti.haarProb TauCeti.SU2)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let η : ℝ := min (ε / 2) (Real.pi / 4)
  have hη_pos : 0 < η := lt_min (half_pos hε) (by linarith [Real.pi_pos])
  have hη_le_half : η ≤ ε / 2 := min_le_left _ _
  have hη_le_pi4 : η ≤ Real.pi / 4 := min_le_right _ _
  let δ : ℝ := η / 2
  have hδ_pos : 0 < δ := half_pos hη_pos
  have hδ_lt_η : δ < η := half_lt_self hη_pos
  let r : ℝ := Real.cos η ^ 2
  let q : ℝ := Real.cos δ ^ 2
  have hcosη_pos : 0 < Real.cos η :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcosη_lt_cosδ : Real.cos η < Real.cos δ :=
    Real.strictAntiOn_cos ⟨by linarith, by linarith [Real.pi_pos]⟩
      ⟨by linarith, by linarith [Real.pi_pos]⟩ hδ_lt_η
  have hr_nonneg : 0 ≤ r := sq_nonneg _
  have hr_lt_q : r < q := by
    dsimp only [r, q]; nlinarith
  have hq_pos : 0 < q := lt_of_le_of_lt hr_nonneg hr_lt_q
  have hrq_nonneg : 0 ≤ r / q := div_nonneg hr_nonneg hq_pos.le
  have hrq_lt_one : r / q < 1 := (div_lt_one hq_pos).mpr hr_lt_q
  have hsin_pos : 0 < Real.sin (δ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (half_pos hδ_pos) (by linarith [Real.pi_pos])
  let c0 : ℝ := (δ / 2) * Real.sin (δ / 2) ^ 2
  have hc0_pos : 0 < c0 := by positivity
  let M : ℝ := (Real.pi ^ 2 / 2) / c0
  have hM_pos : 0 < M := div_pos (by positivity) hc0_pos
  have hgeom : Tendsto (fun m : ℕ ↦ M * (r / q) ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hrq_nonneg hrq_lt_one).const_mul M
  rw [Metric.tendsto_atTop] at hgeom
  obtain ⟨N, hN⟩ := hgeom (ε / 2) (half_pos hε)
  refine ⟨N, fun m hm ↦ ?_⟩
  have hI_nonneg : 0 ≤ ∫ g, so3Angle g * su2ClassKernel m g ∂TauCeti.haarProb TauCeti.SU2 :=
    MeasureTheory.integral_nonneg fun g ↦
      mul_nonneg (so3Angle_nonneg g) (su2ClassKernel_nonneg m g)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hI_nonneg]
  let w : ℕ → ℝ → ℝ := fun k θ ↦ (Real.cos θ ^ 2) ^ k * Real.sin θ ^ 2
  have hw_cont : Continuous (w m) :=
    ((Real.continuous_cos.pow 2).pow m).mul (Real.continuous_sin.pow 2)
  have hw_nonneg : ∀ θ : ℝ, 0 ≤ w m θ := fun θ ↦ by dsimp only [w]; positivity
  let Im : ℝ := ∫ θ in (0 : ℝ)..Real.pi, w m θ
  let Jm : ℝ := ∫ θ in (0 : ℝ)..Real.pi, min θ (Real.pi - θ) * w m θ
  have hIm_eq : ∫ g, su2CosSq g ^ m ∂TauCeti.haarProb TauCeti.SU2 = (2 / Real.pi) * Im := by
    rw [weyl_integration_formula_real (f := fun g ↦ su2CosSq g ^ m) (continuous_su2CosSq.pow m)
      (fun u g ↦ by rw [su2CosSq_conj])]
    congr 1
    exact intervalIntegral.integral_congr fun θ _ ↦ by rw [su2CosSq_torusExp]
  have hIm_pos : 0 < Im := by
    have hpos := integral_su2CosSq_pow_pos m
    rw [hIm_eq] at hpos
    exact pos_of_mul_pos_right hpos (div_nonneg (by norm_num) Real.pi_pos.le)
  have hJm_eq : ∫ g, so3Angle g * su2ClassKernel m g ∂TauCeti.haarProb TauCeti.SU2 =
      Jm / Im := by
    have hpull : ∫ g, so3Angle g * su2ClassKernel m g ∂TauCeti.haarProb TauCeti.SU2 =
        (∫ h, su2CosSq h ^ m ∂TauCeti.haarProb TauCeti.SU2)⁻¹ *
          ∫ g, so3Angle g * su2CosSq g ^ m ∂TauCeti.haarProb TauCeti.SU2 := by
      rw [← MeasureTheory.integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
      dsimp only
      rw [su2ClassKernel_def]; ring
    rw [hpull, weyl_integration_formula_real (f := fun g ↦ so3Angle g * su2CosSq g ^ m)
      (continuous_so3Angle.mul (continuous_su2CosSq.pow m))
      (fun u g ↦ by rw [so3Angle_conj, su2CosSq_conj]), hIm_eq]
    have hcongr : ∫ θ in (0 : ℝ)..Real.pi,
          so3Angle (TauCeti.SU2.torusExp θ) *
            su2CosSq (TauCeti.SU2.torusExp θ) ^ m * Real.sin θ ^ 2 = Jm := by
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
      rw [so3Angle_torusExp θ hθ.1 hθ.2, su2CosSq_torusExp, mul_assoc]
    rw [hcongr]
    have h2pi : (2 / Real.pi : ℝ) ≠ 0 := div_ne_zero two_ne_zero Real.pi_ne_zero
    field_simp [h2pi, hIm_pos.ne']
  rw [hJm_eq]
  have hphi_cont : Continuous fun θ : ℝ ↦ min θ (Real.pi - θ) * w m θ :=
    (continuous_id.min (continuous_const.sub continuous_id)).mul hw_cont
  have hsplit : Jm =
      (∫ θ in (0 : ℝ)..η, min θ (Real.pi - θ) * w m θ) +
      (∫ θ in η..(Real.pi - η), min θ (Real.pi - θ) * w m θ) +
      (∫ θ in (Real.pi - η)..Real.pi, min θ (Real.pi - θ) * w m θ) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hphi_cont.intervalIntegrable (μ := volume) 0 η)
      (hphi_cont.intervalIntegrable (μ := volume) η (Real.pi - η))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hphi_cont.intervalIntegrable (μ := volume) 0 (Real.pi - η))
      (hphi_cont.intervalIntegrable (μ := volume) (Real.pi - η) Real.pi)
    rw [← h1] at h2
    exact h2.symm
  have hI_split : Im =
      (∫ θ in (0 : ℝ)..η, w m θ) +
      (∫ θ in η..(Real.pi - η), w m θ) +
      (∫ θ in (Real.pi - η)..Real.pi, w m θ) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hw_cont.intervalIntegrable (μ := volume) 0 η)
      (hw_cont.intervalIntegrable (μ := volume) η (Real.pi - η))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hw_cont.intervalIntegrable (μ := volume) 0 (Real.pi - η))
      (hw_cont.intervalIntegrable (μ := volume) (Real.pi - η) Real.pi)
    rw [← h1] at h2
    exact h2.symm
  have hJ1 : ∫ θ in (0 : ℝ)..η, min θ (Real.pi - θ) * w m θ ≤
      η * ∫ θ in (0 : ℝ)..η, w m θ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hη_pos.le
      (hphi_cont.intervalIntegrable _ _) ((continuous_const.mul hw_cont).intervalIntegrable _ _)
      fun θ hθ ↦ ?_
    exact mul_le_mul_of_nonneg_right ((min_le_left _ _).trans hθ.2) (hw_nonneg θ)
  have hJ3 : ∫ θ in (Real.pi - η)..Real.pi, min θ (Real.pi - θ) * w m θ ≤
      η * ∫ θ in (Real.pi - η)..Real.pi, w m θ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by linarith)
      (hphi_cont.intervalIntegrable _ _) ((continuous_const.mul hw_cont).intervalIntegrable _ _)
      fun θ hθ ↦ ?_
    exact mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (by linarith [hθ.1])) (hw_nonneg θ)
  have hJ2 : ∫ θ in η..(Real.pi - η), min θ (Real.pi - θ) * w m θ ≤
      (Real.pi ^ 2 / 2) * r ^ m := by
    have hle : ∫ θ in η..(Real.pi - η), min θ (Real.pi - θ) * w m θ ≤
        ∫ _ in η..(Real.pi - η), (Real.pi / 2) * r ^ m := by
      refine intervalIntegral.integral_mono_on (by linarith)
        (hphi_cont.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
        fun θ hθ ↦ ?_
      have hmin_le : min θ (Real.pi - θ) ≤ Real.pi / 2 := by
        by_cases hhalf : θ ≤ Real.pi / 2
        · exact (min_le_left _ _).trans hhalf
        · exact (min_le_right _ _).trans (by linarith)
      have hcos_sq : Real.cos θ ^ 2 ≤ r := by
        have h_abs : |Real.cos θ| ≤ Real.cos η := by
          rw [abs_le]
          constructor
          · have h1 := Real.strictAntiOn_cos.antitoneOn (a := θ) (b := Real.pi - η)
              ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
              ⟨by linarith, by linarith⟩ hθ.2
            rw [Real.cos_pi_sub] at h1
            linarith
          · exact Real.strictAntiOn_cos.antitoneOn (a := η) (b := θ)
              ⟨hη_pos.le, by linarith⟩ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ hθ.1
        have hsq := sq_le_sq₀ (abs_nonneg _) hcosη_pos.le |>.mpr h_abs
        rwa [sq_abs] at hsq
      have hw_le : w m θ ≤ r ^ m := by
        dsimp only [w]
        calc (Real.cos θ ^ 2) ^ m * Real.sin θ ^ 2
            ≤ r ^ m * 1 := by
              refine mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) hcos_sq m)
                (Real.sin_sq_le_one θ) (sq_nonneg _) (pow_nonneg hr_nonneg m)
          _ = r ^ m := mul_one _
      exact mul_le_mul hmin_le hw_le (hw_nonneg θ) (by linarith [Real.pi_pos])
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    have hlen : Real.pi - η - η ≤ Real.pi := by linarith
    calc ∫ θ in η..(Real.pi - η), min θ (Real.pi - θ) * w m θ
        ≤ (Real.pi - η - η) * (Real.pi / 2 * r ^ m) := hle
      _ ≤ Real.pi * (Real.pi / 2 * r ^ m) := by gcongr
      _ = (Real.pi ^ 2 / 2) * r ^ m := by ring
  have hIm_low : c0 * q ^ m ≤ Im := by
    have hsub1 := intervalIntegral.integral_add_adjacent_intervals
      (hw_cont.intervalIntegrable (μ := volume) 0 (δ / 2))
      (hw_cont.intervalIntegrable (μ := volume) (δ / 2) δ)
    have hsub2 := intervalIntegral.integral_add_adjacent_intervals
      (hw_cont.intervalIntegrable (μ := volume) 0 δ)
      (hw_cont.intervalIntegrable (μ := volume) δ Real.pi)
    have h0_nn : 0 ≤ ∫ θ in (0 : ℝ)..(δ / 2), w m θ :=
      intervalIntegral.integral_nonneg (half_pos hδ_pos).le fun θ _ ↦ hw_nonneg θ
    have h3_nn : 0 ≤ ∫ θ in δ..Real.pi, w m θ :=
      intervalIntegral.integral_nonneg (by linarith) fun θ _ ↦ hw_nonneg θ
    have hmid : c0 * q ^ m ≤ ∫ θ in (δ / 2)..δ, w m θ := by
      have hconst : ∫ _ in (δ / 2)..δ, q ^ m * Real.sin (δ / 2) ^ 2 = c0 * q ^ m := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        dsimp only [c0]; ring
      rw [← hconst]
      refine intervalIntegral.integral_mono_on (by linarith)
        (continuous_const.intervalIntegrable _ _) (hw_cont.intervalIntegrable _ _)
        fun θ hθ ↦ ?_
      have hcos_ge : q ≤ Real.cos θ ^ 2 := by
        have h1 : Real.cos δ ≤ Real.cos θ :=
          Real.strictAntiOn_cos.antitoneOn ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
            ⟨hδ_pos.le, by linarith⟩ hθ.2
        have hcosδ_nn : 0 ≤ Real.cos δ :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
        exact (sq_le_sq₀ hcosδ_nn (hcosδ_nn.trans h1)).mpr h1
      have hsin_ge : Real.sin (δ / 2) ^ 2 ≤ Real.sin θ ^ 2 := by
        have h1 : Real.sin (δ / 2) ≤ Real.sin θ :=
          Real.strictMonoOn_sin.monotoneOn
            ⟨by linarith [Real.pi_pos], by linarith⟩
            ⟨by linarith [Real.pi_pos, hθ.1], by linarith [hθ.2]⟩ hθ.1
        exact (sq_le_sq₀ hsin_pos.le (hsin_pos.le.trans h1)).mpr h1
      exact mul_le_mul (pow_le_pow_left₀ hq_pos.le hcos_ge m) hsin_ge (sq_nonneg _)
        (pow_nonneg (sq_nonneg _) m)
    linarith
  have hI_mid_nn : 0 ≤ ∫ θ in η..(Real.pi - η), w m θ :=
    intervalIntegral.integral_nonneg (by linarith) fun θ _ ↦ hw_nonneg θ
  have hJm_le : Jm ≤ η * Im + (Real.pi ^ 2 / 2) * r ^ m := by
    have h1 : η * (∫ θ in (0 : ℝ)..η, w m θ) +
        η * (∫ θ in (Real.pi - η)..Real.pi, w m θ) ≤ η * Im := by
      rw [hI_split]; nlinarith
    linarith
  have htail : ((Real.pi ^ 2 / 2) * r ^ m) / Im ≤ M * (r / q) ^ m := by
    calc ((Real.pi ^ 2 / 2) * r ^ m) / Im
        ≤ ((Real.pi ^ 2 / 2) * r ^ m) / (c0 * q ^ m) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hIm_low
      _ = M * (r / q) ^ m := by
          rw [div_pow]; dsimp only [M]; ring
  have hNm := hN m hm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hNm
  calc Jm / Im
      ≤ (η * Im + (Real.pi ^ 2 / 2) * r ^ m) / Im :=
        div_le_div_of_nonneg_right hJm_le hIm_pos.le
    _ = η + ((Real.pi ^ 2 / 2) * r ^ m) / Im := by
        rw [add_div, mul_div_cancel_right₀ _ hIm_pos.ne']
    _ ≤ ε / 2 + M * (r / q) ^ m := by linarith
    _ < ε := by linarith

end ClassKernel

/-! ### 3. Even Characters and Finite Character Expansion of the Class Kernel -/

section EvenCharacters

/-- Character of the `(2k + 1)`-dimensional irreducible representation `fuzzyRep (2 * k)` of
`SU(2)` (which descends to `SO(3)`). -/
def evenChar (k : ℕ) (g : TauCeti.SU2) : ℂ :=
  LinearMap.trace ℂ (FuzzyV (2 * k)) (fuzzyRep (2 * k) g).toLinearMap

theorem evenChar_def (k : ℕ) (g : TauCeti.SU2) :
    evenChar k g = LinearMap.trace ℂ (FuzzyV (2 * k)) (fuzzyRep (2 * k) g).toLinearMap := by rfl

/-- The trace of `fuzzyRep d g` coincides with the character of the irreducible spin-`d/2`
representation `TauCeti.SU2.symPower d`. -/
theorem trace_fuzzyRep_eq_character_symPower (d : ℕ) (g : TauCeti.SU2) :
    LinearMap.trace ℂ (FuzzyV d) (fuzzyRep d g).toLinearMap =
      (TauCeti.SU2.symPower d).character g := by
  have hconj : (fuzzyRep d g).toLinearMap =
      (fuzzyWeightScale d).toLinearEquiv.conj (TauCeti.SU2.symPowerModel d g).toLinearMap :=
    LinearMap.ext fun x ↦ fuzzyRep_apply d g x
  rw [hconj, LinearMap.trace_conj']
  have hch := congrArg (fun f : C(TauCeti.SU2, ℂ) ↦ f g) (TauCeti.SU2.character_symPowerModel d)
  rw [ContRepresentation.character_apply, TauCeti.SU2.symPowerCharacter_apply] at hch
  exact hch

theorem evenChar_eq_character_symPower (k : ℕ) (g : TauCeti.SU2) :
    evenChar k g = (TauCeti.SU2.symPower (2 * k)).character g :=
  trace_fuzzyRep_eq_character_symPower (2 * k) g

theorem evenChar_conj (k : ℕ) (u g : TauCeti.SU2) :
    evenChar k (u * g * u⁻¹) = evenChar k g := by
  rw [evenChar_eq_character_symPower, evenChar_eq_character_symPower]
  exact (TauCeti.SU2.symPower (2 * k)).char_conj g u

theorem continuous_evenChar (k : ℕ) : Continuous (evenChar k) := by
  have hfun : evenChar k = fun g ↦ (TauCeti.SU2.symPower (2 * k)).character g :=
    funext (evenChar_eq_character_symPower k)
  rw [hfun]
  exact TauCeti.SU2.continuous_character_symPower (2 * k)

theorem evenChar_zero (g : TauCeti.SU2) : evenChar 0 g = 1 := by
  rw [evenChar_eq_character_symPower, mul_zero, TauCeti.SU2.character_symPower_zero]

theorem evenChar_torusExp (k : ℕ) (θ : ℝ) :
    evenChar k (TauCeti.SU2.torusExp θ) =
      ∑ j : Fin (2 * k + 1), Complex.exp ((2 * (j : ℂ) - (2 * k : ℕ)) * (θ * Complex.I)) := by
  rw [evenChar_eq_character_symPower, ← TauCeti.SU2.character_so3SymPowerModel_toSO3,
    TauCeti.SU2.character_so3SymPowerModel_toSO3_torusExp, ← Fin.sum_univ_eq_sum_range]

theorem integral_evenChar_mul (k l : ℕ) :
    ∫ g, evenChar k g * evenChar l g ∂TauCeti.haarProb TauCeti.SU2 =
      if k = l then 1 else 0 := by
  simp_rw [evenChar_eq_character_symPower]
  rw [TauCeti.SU2.integral_character_symPower_mul]
  by_cases h : k = l
  · subst h; simp
  · have h2 : 2 * k ≠ 2 * l := by omega
    simp [h, h2]

private lemma ofReal_su2CosSq (g : TauCeti.SU2) :
    (su2CosSq g : ℂ) = (Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ) / 2) ^ 2 := by
  have hre : ((Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)).re : ℂ) =
      Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ) :=
    Complex.conj_eq_iff_re.mp (TauCeti.SU2.isSelfAdjoint_trace g)
  rw [su2CosSq_def]
  push_cast
  rw [hre]

private lemma ofReal_su2CosSq_mul_evenChar_zero (g : TauCeti.SU2) :
    (su2CosSq g : ℂ) * evenChar 0 g =
      (1 / 4 : ℂ) * evenChar 1 g + (1 / 4 : ℂ) * evenChar 0 g := by
  rw [ofReal_su2CosSq, evenChar_eq_character_symPower, evenChar_eq_character_symPower,
    mul_zero, mul_one, TauCeti.SU2.character_symPower_zero]
  have h := TauCeti.SU2.trace_mul_character_symPower 0 g
  rw [TauCeti.SU2.character_symPower_one_eq_trace, TauCeti.SU2.character_symPower_zero] at h
  linear_combination (1 / 4 : ℂ) * h

private lemma ofReal_su2CosSq_mul_evenChar_succ (k : ℕ) (g : TauCeti.SU2) :
    (su2CosSq g : ℂ) * evenChar (k + 1) g =
      (1 / 4 : ℂ) * evenChar (k + 2) g + (1 / 2 : ℂ) * evenChar (k + 1) g +
        (1 / 4 : ℂ) * evenChar k g := by
  rw [ofReal_su2CosSq, evenChar_eq_character_symPower, evenChar_eq_character_symPower,
    evenChar_eq_character_symPower]
  have h1 := TauCeti.SU2.trace_mul_character_symPower (2 * k + 1) g
  have h2 := TauCeti.SU2.trace_mul_character_symPower (2 * k + 2) g
  have h3 := TauCeti.SU2.trace_mul_character_symPower (2 * k) g
  have hn1 : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
  have hn2 : 2 * k + 1 + 2 = 2 * k + 3 := by omega
  have hn3 : 2 * k + 2 + 1 = 2 * k + 3 := by omega
  have hn4 : 2 * k + 2 + 2 = 2 * (k + 2) := by omega
  have hn5 : 2 * k + 2 = 2 * (k + 1) := by omega
  rw [hn1, hn2] at h1
  rw [hn3, hn4, hn5] at h2
  rw [hn5] at h3
  set t := Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℂ)
  linear_combination (1 / 4 : ℂ) * (t * h1 + h2 + h3)

private lemma exists_su2CosSq_pow_character_expansion (m : ℕ) :
    ∃ c : Fin (m + 1) → ℝ, ∀ g : TauCeti.SU2,
      (su2CosSq g ^ m : ℂ) = ∑ k : Fin (m + 1), (c k : ℂ) * evenChar k.1 g := by
  induction m with
  | zero =>
    refine ⟨fun _ ↦ 1, fun g ↦ ?_⟩
    simp [evenChar_zero]
  | succ m ih =>
    obtain ⟨c, hc⟩ := ih
    let term : Fin (m + 1) → Fin (m + 2) → ℝ := fun k j ↦
      if k.1 = 0 then
        (if j.1 = 0 then (1 / 4 : ℝ) * c k else 0) +
        (if j.1 = 1 then (1 / 4 : ℝ) * c k else 0)
      else
        (if j.1 = k.1 + 1 then (1 / 4 : ℝ) * c k else 0) +
        (if j.1 = k.1 then (1 / 2 : ℝ) * c k else 0) +
        (if j.1 = k.1 - 1 then (1 / 4 : ℝ) * c k else 0)
    refine ⟨fun j ↦ ∑ k : Fin (m + 1), term k j, fun g ↦ ?_⟩
    have hpow : (su2CosSq g ^ (m + 1) : ℂ) = (su2CosSq g : ℂ) * (su2CosSq g ^ m : ℂ) := by
      rw [pow_succ']
    rw [hpow, hc g, Finset.mul_sum]
    have hstep : ∀ k : Fin (m + 1),
        (su2CosSq g : ℂ) * ((c k : ℂ) * evenChar k.1 g) =
          ∑ j : Fin (m + 2), (term k j : ℂ) * evenChar j.1 g := fun k ↦ by
      rw [mul_left_comm]
      by_cases hk : k.1 = 0
      · rw [hk, ofReal_su2CosSq_mul_evenChar_zero]
        have hsum : (∑ j : Fin (m + 2), (term k j : ℂ) * evenChar j.1 g) =
            ((1 / 4 : ℂ) * (c k : ℂ)) * evenChar 0 g +
            ((1 / 4 : ℂ) * (c k : ℂ)) * evenChar 1 g := by
          simp only [term, hk, ↓reduceIte, Complex.ofReal_add, add_mul, Finset.sum_add_distrib]
          have hs0 : (∑ j : Fin (m + 2),
              ((if j.1 = 0 then (1 / 4 : ℝ) * c k else 0 : ℝ) : ℂ) * evenChar j.1 g) =
              ((1 / 4 : ℂ) * (c k : ℂ)) * evenChar 0 g := by
            rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (m + 2))
              (fun j _ hj ↦ by
                have hj0 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
                simp [hj0])
              (fun h ↦ absurd (Finset.mem_univ _) h)]
            simp
          have hs1 : (∑ j : Fin (m + 2),
              ((if j.1 = 1 then (1 / 4 : ℝ) * c k else 0 : ℝ) : ℂ) * evenChar j.1 g) =
              ((1 / 4 : ℂ) * (c k : ℂ)) * evenChar 1 g := by
            rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin (m + 2))
              (fun j _ hj ↦ by
                have hj1 : j.1 ≠ 1 := fun h ↦ hj (Fin.ext h)
                simp [hj1])
              (fun h ↦ absurd (Finset.mem_univ _) h)]
            simp
          rw [hs0, hs1]
        rw [hsum]; ring
      · obtain ⟨p, hp⟩ := Nat.exists_eq_succ_of_ne_zero hk
        have hpk : k.1 = p + 1 := hp
        have hpm : p + 1 < m + 1 := hpk ▸ k.isLt
        have hp0 : p + 1 ≠ 0 := Nat.succ_ne_zero p
        rw [hpk, ofReal_su2CosSq_mul_evenChar_succ]
        have hsum : (∑ j : Fin (m + 2), (term k j : ℂ) * evenChar j.1 g) =
            ((1 / 4 : ℂ) * (c k : ℂ)) * evenChar (p + 2) g +
            ((1 / 2 : ℂ) * (c k : ℂ)) * evenChar (p + 1) g +
            ((1 / 4 : ℂ) * (c k : ℂ)) * evenChar p g := by
          simp only [term, hpk, hp0, ↓reduceIte, Nat.add_sub_cancel, Complex.ofReal_add, add_mul,
            Finset.sum_add_distrib]
          have hs_p2 : (∑ j : Fin (m + 2),
              ((if j.1 = p + 1 + 1 then (1 / 4 : ℝ) * c k else 0 : ℝ) : ℂ) * evenChar j.1 g) =
              ((1 / 4 : ℂ) * (c k : ℂ)) * evenChar (p + 2) g := by
            rw [Finset.sum_eq_single (⟨p + 2, by omega⟩ : Fin (m + 2))
              (fun j _ hj ↦ by
                have hne : j.1 ≠ p + 1 + 1 := fun h ↦ hj (Fin.ext (by omega))
                simp [hne])
              (fun h ↦ absurd (Finset.mem_univ _) h)]
            simp
          have hs_p1 : (∑ j : Fin (m + 2),
              ((if j.1 = p + 1 then (1 / 2 : ℝ) * c k else 0 : ℝ) : ℂ) * evenChar j.1 g) =
              ((1 / 2 : ℂ) * (c k : ℂ)) * evenChar (p + 1) g := by
            rw [Finset.sum_eq_single (⟨p + 1, by omega⟩ : Fin (m + 2))
              (fun j _ hj ↦ by
                have hne : j.1 ≠ p + 1 := fun h ↦ hj (Fin.ext h)
                simp [hne])
              (fun h ↦ absurd (Finset.mem_univ _) h)]
            simp
          have hs_p0 : (∑ j : Fin (m + 2),
              ((if j.1 = p then (1 / 4 : ℝ) * c k else 0 : ℝ) : ℂ) * evenChar j.1 g) =
              ((1 / 4 : ℂ) * (c k : ℂ)) * evenChar p g := by
            rw [Finset.sum_eq_single (⟨p, by omega⟩ : Fin (m + 2))
              (fun j _ hj ↦ by
                have hne : j.1 ≠ p := fun h ↦ hj (Fin.ext h)
                simp [hne])
              (fun h ↦ absurd (Finset.mem_univ _) h)]
            simp
          rw [hs_p2, hs_p1, hs_p0]
        rw [hsum]; ring
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Complex.ofReal_sum, Finset.sum_mul]

/-- Every class-function kernel `su2ClassKernel m` is a real linear combination of the even
`SU(2)` characters `evenChar 0, …, evenChar m`. -/
theorem exists_su2ClassKernel_character_expansion (m : ℕ) :
    ∃ b : Fin (m + 1) → ℝ, ∀ g : TauCeti.SU2,
      (su2ClassKernel m g : ℂ) = ∑ k : Fin (m + 1), (b k : ℂ) * evenChar k.1 g := by
  obtain ⟨c, hc⟩ := exists_su2CosSq_pow_character_expansion m
  let α : ℝ := (∫ h, su2CosSq h ^ m ∂TauCeti.haarProb TauCeti.SU2)⁻¹
  refine ⟨fun k ↦ α * c k, fun g ↦ ?_⟩
  rw [su2ClassKernel_def]
  push_cast
  rw [hc g, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [α]
  push_cast; ring

end EvenCharacters

end

end Papers.arxiv_2005_08544
