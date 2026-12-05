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

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2010_09656.EnergyNorm
public import Papers.arxiv_2010_09656.ShiftedBasepoint.Basic
public import Papers.arxiv_2010_09656.ShiftedBasepoint.Steag
public import Papers.arxiv_2010_09656.TruncatedEnergyNorm.SoftHard

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Shifted Base-Point Estimation, Accelerated Shifting, and Algorithm 11.1 (`arXiv:2010.09656v5`)

Unified entry point for Sections 10–11 and Appendix A of Philip A. Etter and
Lexing Ying, *Operator Shifting for Noisy Elliptic Systems* (`arXiv:2010.09656v5`), re-exporting
`ShiftedBasepoint.Basic` and `ShiftedBasepoint.Steag` and establishing:

1. **Repaired acceleration bound (`repairedAlpha`)**:
   `repairedAlpha A Ahat = max 1 ‖A⁻¹/² Ahat A⁻¹/²‖`, `repairedAlpha_ge_one`,
   `precondSample_le_repairedAlpha_smul_one`, and `repairedAlpha_fin_one_example`.
2. **Power-method quadratic-form identity and convergence (Section 11, lines 1289–1302)**:
   `precondSample_pow_eq`, `norm_precondSample_pow_mulVec_sq`,
   `norm_precondSample_pow_invSqrt_mulVec_sq`, `powerMethod_tendsto_opNorm`,
   `powerMethod_energy_tendsto_opNorm`, and `ae_powerMethod_tendsto_of_absolutelyContinuous`.
3. **Repaired `ES-TRA` pointwise and integral convergence (Section 11, lines 1280–1325)**:
   `accelTermNum`, `accelTermDenom`, `accelTermDenom_mono_tendsto`, `accelTermNum_tendsto`,
   `accelTruncFac_tendsto`, and `accelTruncFac_tendsto_energy`.
4. **Unified Theorem 10.2 (`thm:steag`, lines 1250–1272)**:
   `steag_theorem_general` and `steag_theorem`, connecting `shiftedTruncFac` directly to the
   repaired probe-vector formula, `energyOptRatio`, `optAugFacBayes`, and the monotone
   energy-norm `bayesError` reduction chain.
5. **Algorithm 11.1 (`alg:truncatedEnergyAug`, `ES-TRA`, lines 1328–1359)** and counterexample:
   `astEagMonteCarloNum`, `astEagMonteCarloDenom`, `astEagMonteCarloAugFac`,
   `astEagMonteCarloAugFacClamped`, unbiasedness theorems `astEagMonteCarloNum_expectation` /
   `astEagMonteCarloDenom_expectation`, and `literalL1196_counterexample`.

## Formalization notes

- Literal L1133/L1253 omit the minus sign in `(-(Ahat - α A) A⁻¹)^k`
  (`literalL1100_counterexample`), and L1124/L1129/L1253 retain a duplicate `α⁻ᵏ` factor in the
  `X_α^k` series (`literalThm10_2_dupAlpha_counterexample`).
- Literal L1285 sets `α(Ahat) = ‖A⁻¹/² Ahat A⁻¹/²‖`, which can be `< 1`
  (`literalAlpha_lt_one_counterexample`), repaired to
  `repairedAlpha A Ahat = max 1 ‖A⁻¹/² Ahat A⁻¹/²‖`.
- Literal L1308 (`Z_{b,α} = Ahat - α Ahat_b`) and Algorithm 11.1 L1342
  (`I - α Ahat_b Ahat⁻¹` with `α^{-k-2}`) place `α` on `Ahat_b` instead of `Ahat`, which can
  diverge and yield negative denominators (`literalL1196_counterexample`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix Polynomial
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator MatrixOrder Topology

namespace Papers.arxiv_2010_09656

section AcceleratedShifted

private lemma sqrt_inv_mul_sqrt_inv' {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) : (CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹ = A⁻¹ := by
  let _ : Invertible (CFC.sqrt A) := (hA.isStrictlyPositive.isUnit_cfcSqrt A).invertible
  let _ : Invertible A := hA.isUnit.invertible
  have hsq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  symm; apply Matrix.inv_eq_right_inv
  calc A * ((CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹)
      = (CFC.sqrt A * CFC.sqrt A) * ((CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹) := by
        conv_lhs => enter [1]; rw [← hsq]
    _ = CFC.sqrt A * (CFC.sqrt A * (CFC.sqrt A)⁻¹) * (CFC.sqrt A)⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.mul_inv_of_invertible, Matrix.mul_one, Matrix.mul_inv_of_invertible]

private lemma inv_sqrt_mul_sqrt' {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) : (CFC.sqrt A)⁻¹ * CFC.sqrt A = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
    (hA.isStrictlyPositive.isUnit_cfcSqrt A))

private lemma sqrt_mul_inv_sqrt' {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) : CFC.sqrt A * (CFC.sqrt A)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
    (hA.isStrictlyPositive.isUnit_cfcSqrt A))

/-- Repaired acceleration factor `repairedAlpha A Ahat = max 1 ‖A⁻¹/² Ahat A⁻¹/²‖`. -/
def repairedAlpha {ι : Type*} [Fintype ι] [DecidableEq ι] (A Ahat : Matrix ι ι ℝ) : ℝ :=
  max 1 ‖precondSample A Ahat‖

lemma repairedAlpha_def {ι : Type*} [Fintype ι] [DecidableEq ι] (A Ahat : Matrix ι ι ℝ) :
    repairedAlpha A Ahat = max 1 ‖precondSample A Ahat‖ := rfl

lemma repairedAlpha_ge_one {ι : Type*} [Fintype ι] [DecidableEq ι] (A Ahat : Matrix ι ι ℝ) :
    1 ≤ repairedAlpha A Ahat := le_max_left _ _

lemma norm_precondSample_le_repairedAlpha {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A Ahat : Matrix ι ι ℝ) : ‖precondSample A Ahat‖ ≤ repairedAlpha A Ahat := le_max_right _ _

lemma precondSample_le_repairedAlpha_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A Ahat : Matrix ι ι ℝ} (hA : A.PosDef) (hAhat : Ahat.PosDef) :
    precondSample A Ahat ≤ repairedAlpha A Ahat • (1 : Matrix ι ι ℝ) := by
  have hB := precondSample_posDef hA hAhat
  rw [Matrix.le_iff]
  by_cases hn : Nonempty ι
  · have hnorm : ‖precondSample A Ahat‖ = hB.isHermitian.maxEigenvalue :=
      hB.posSemidef.l2_opNorm_eq_maxEigenvalue
    have hdiag : (diagonal fun i ↦
        repairedAlpha A Ahat - hB.isHermitian.eigenvalues i).PosSemidef := by
      rw [posSemidef_diagonal_iff]; intro i
      linarith [hB.isHermitian.eigenvalues_le_maxEigenvalue i,
        norm_precondSample_le_repairedAlpha A Ahat]
    have hdiff : repairedAlpha A Ahat • (1 : Matrix ι ι ℝ) - precondSample A Ahat =
        Polynomial.aeval (precondSample A Ahat) (Polynomial.C (repairedAlpha A Ahat) -
          Polynomial.X) := by
      simp [Algebra.algebraMap_eq_smul_one]
    rw [hdiff, aeval_eq_spectral_diagonal hB.1 _]
    simpa only [eval_sub, eval_C, eval_X, Matrix.star_eq_conjTranspose] using
      hdiag.mul_mul_conjTranspose_same (hB.1.eigenvectorUnitary : Matrix ι ι ℝ)
  · have : IsEmpty ι := not_nonempty_iff.mp hn
    have h0 : repairedAlpha A Ahat • (1 : Matrix ι ι ℝ) - precondSample A Ahat = 0 := by
      ext i; exact isEmptyElim i
    rw [h0]; exact PosSemidef.zero

lemma precondSample_pow_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.PosDef) (Ahat : Matrix ι ι ℝ) (k : ℕ) :
    precondSample A Ahat ^ k = (CFC.sqrt A)⁻¹ * (Ahat * A⁻¹) ^ k * CFC.sqrt A := by
  induction k with
  | zero => simp [inv_sqrt_mul_sqrt' hA]
  | succ k ih =>
    rw [pow_succ, ih, precondSample_def, pow_succ]
    calc (CFC.sqrt A)⁻¹ * (Ahat * A⁻¹) ^ k * CFC.sqrt A *
          ((CFC.sqrt A)⁻¹ * Ahat * (CFC.sqrt A)⁻¹)
        = (CFC.sqrt A)⁻¹ * (Ahat * A⁻¹) ^ k * (CFC.sqrt A * (CFC.sqrt A)⁻¹) *
            Ahat * (CFC.sqrt A)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (CFC.sqrt A)⁻¹ * ((Ahat * A⁻¹) ^ k * (Ahat * A⁻¹)) * CFC.sqrt A := by
          rw [sqrt_mul_inv_sqrt' hA, Matrix.mul_one, ← sqrt_inv_mul_sqrt_inv' hA]
          simp only [Matrix.mul_assoc, inv_sqrt_mul_sqrt' hA, Matrix.mul_one]

/-- Power-method quadratic-form identity (L1140):
`‖B^k v‖₂² = (A^(1/2) v)ᵀ (A⁻¹ Ahat)^k A⁻¹ (Ahat A⁻¹)^k (A^(1/2) v)`. -/
theorem norm_precondSample_pow_mulVec_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A Ahat : Matrix ι ι ℝ} (hA : A.PosDef) (hAhat : Ahat.IsHermitian) (v : ι → ℝ) (k : ℕ) :
    ‖WithLp.toLp 2 (precondSample A Ahat ^ k *ᵥ v)‖ ^ 2 =
      (CFC.sqrt A *ᵥ v) ⬝ᵥ
        (((A⁻¹ * Ahat) ^ k * A⁻¹ * (Ahat * A⁻¹) ^ k) *ᵥ (CFC.sqrt A *ᵥ v)) := by
  have htr : ((Ahat * A⁻¹) ^ k)ᵀ = (A⁻¹ * Ahat) ^ k := by
    rw [transpose_pow, transpose_mul]
    have hAhatT : Ahatᵀ = Ahat := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hAhat.eq]
    have hAinvT : (A⁻¹)ᵀ = A⁻¹ := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hA.inv.isHermitian.eq]
    rw [hAhatT, hAinvT]
  rw [EuclideanSpace.norm_sq_eq]
  have hdot : ∑ i, ‖(WithLp.toLp 2 (precondSample A Ahat ^ k *ᵥ v)) i‖ ^ 2 =
      (precondSample A Ahat ^ k *ᵥ v) ⬝ᵥ (precondSample A Ahat ^ k *ᵥ v) := by
    simp only [Real.norm_eq_abs, dotProduct, pow_two]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change |((precondSample A Ahat ^ k *ᵥ v) i)| * |((precondSample A Ahat ^ k *ᵥ v) i)| = _
    rw [← sq, sq_abs, sq]
  have hsqrt_h : (CFC.sqrt A).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg A)).1
  have hsqrtT : ((CFC.sqrt A)⁻¹)ᵀ = (CFC.sqrt A)⁻¹ := hsqrt_h.inv.eq
  have hAtr : (A⁻¹)ᵀ = A⁻¹ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hA.inv.isHermitian.eq]
  rw [hdot, precondSample_pow_eq hA Ahat k]
  let y : ι → ℝ := (Ahat * A⁻¹) ^ k *ᵥ (CFC.sqrt A *ᵥ v)
  calc (((CFC.sqrt A)⁻¹ * (Ahat * A⁻¹) ^ k * CFC.sqrt A) *ᵥ v) ⬝ᵥ
        (((CFC.sqrt A)⁻¹ * (Ahat * A⁻¹) ^ k * CFC.sqrt A) *ᵥ v)
      = ((CFC.sqrt A)⁻¹ *ᵥ y) ⬝ᵥ ((CFC.sqrt A)⁻¹ *ᵥ y) := by
          simp only [y, ← mulVec_mulVec, Matrix.mul_assoc]
    _ = ((y ᵥ* ((CFC.sqrt A)⁻¹)ᵀ) ⬝ᵥ ((CFC.sqrt A)⁻¹ *ᵥ y)) := by
          rw [← vecMul_transpose]
    _ = y ⬝ᵥ (((CFC.sqrt A)⁻¹)ᵀ *ᵥ ((CFC.sqrt A)⁻¹ *ᵥ y)) := by
          rw [← dotProduct_mulVec]
    _ = y ⬝ᵥ (((CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹) *ᵥ y) := by
          rw [hsqrtT, mulVec_mulVec]
    _ = (((Ahat * A⁻¹) ^ k) *ᵥ (CFC.sqrt A *ᵥ v)) ⬝ᵥ (A⁻¹ *ᵥ y) := by
          rw [sqrt_inv_mul_sqrt_inv' hA]
    _ = ((CFC.sqrt A *ᵥ v) ᵥ* ((Ahat * A⁻¹) ^ k)ᵀ) ⬝ᵥ (A⁻¹ *ᵥ y) := by
          rw [← vecMul_transpose]
    _ = (CFC.sqrt A *ᵥ v) ⬝ᵥ
        (((A⁻¹ * Ahat) ^ k * A⁻¹ * (Ahat * A⁻¹) ^ k) *ᵥ (CFC.sqrt A *ᵥ v)) := by
          rw [← dotProduct_mulVec, htr, mulVec_mulVec, mulVec_mulVec]

/-- Power-method `A⁻¹`-norm equivalence (L1146):
`‖B^k (A⁻¹/² q)‖₂² = ((Ahat A⁻¹)^k q)ᵀ A⁻¹ ((Ahat A⁻¹)^k q)`. -/
theorem norm_precondSample_pow_invSqrt_mulVec_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A Ahat : Matrix ι ι ℝ} (hA : A.PosDef) (hAhat : Ahat.IsHermitian) (q : ι → ℝ) (k : ℕ) :
    ‖WithLp.toLp 2 (precondSample A Ahat ^ k *ᵥ ((CFC.sqrt A)⁻¹ *ᵥ q))‖ ^ 2 =
      ((Ahat * A⁻¹) ^ k *ᵥ q) ⬝ᵥ (A⁻¹ *ᵥ ((Ahat * A⁻¹) ^ k *ᵥ q)) := by
  rw [norm_precondSample_pow_mulVec_sq hA hAhat _ k, mulVec_mulVec, sqrt_mul_inv_sqrt' hA,
    one_mulVec]
  have htr : ((Ahat * A⁻¹) ^ k)ᵀ = (A⁻¹ * Ahat) ^ k := by
    rw [transpose_pow, transpose_mul]
    have hAhatT : Ahatᵀ = Ahat := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hAhat.eq]
    have hAinvT : (A⁻¹)ᵀ = A⁻¹ := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hA.inv.isHermitian.eq]
    rw [hAhatT, hAinvT]
  rw [← htr, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

private lemma exists_max_eigencoord_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.PosDef) {w : EuclideanSpace ℝ ι}
    (hw : (Module.End.eigenspace B.toEuclideanLin ‖B‖).starProjection w ≠ 0) :
    ∃ i : ι, hB.1.eigenvalues i = ‖B‖ ∧ ⟪hB.1.eigenvectorBasis i, w⟫_ℝ ≠ 0 := by
  by_contra! hall
  let E := Module.End.eigenspace B.toEuclideanLin ‖B‖
  let u := E.starProjection w
  let b := hB.1.eigenvectorBasis
  have hu_mem : u ∈ E := Submodule.starProjection_apply_mem E w
  have hu_eig : B.toEuclideanLin u = ‖B‖ • u :=
    Module.End.mem_eigenspace_iff.mp hu_mem
  have hcoord : ∀ i, ⟪b i, u⟫_ℝ = 0 := by
    intro i
    by_cases heig : hB.1.eigenvalues i = ‖B‖
    · have hbi : b i ∈ E := Module.End.mem_eigenspace_iff.mpr (by
        rw [hB.1.toEuclideanLin_eigenvectorBasis, RCLike.ofReal_real_eq_id, id_eq, heig])
      have hsub := Submodule.starProjection_inner_eq_zero (K := E) w (b i) hbi
      rw [real_inner_comm] at hsub
      have hlin : ⟪b i, w - u⟫_ℝ = ⟪b i, w⟫_ℝ - ⟪b i, u⟫_ℝ := inner_sub_right (b i) w u
      have heq : ⟪b i, u⟫_ℝ = ⟪b i, w⟫_ℝ := by linarith
      rw [heq]; exact hall i heig
    · have hsym := isSymmetric_toEuclideanLin_iff.mpr hB.1 (b i) u
      rw [hB.1.toEuclideanLin_eigenvectorBasis, RCLike.ofReal_real_eq_id, id_eq, hu_eig,
        inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial] at hsym
      have hmul : (hB.1.eigenvalues i - ‖B‖) * ⟪b i, u⟫_ℝ = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr heig)
  have hu0 : u = 0 := by rw [← b.sum_repr' u]; simp [hcoord]
  exact hw hu0

/-- **Power-method convergence to `‖B‖`** for positive-definite `B` and any `w` not orthogonal
to the top eigenspace. -/
theorem powerMethod_tendsto_opNorm {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {B : Matrix ι ι ℝ} (hB : B.PosDef) {w : EuclideanSpace ℝ ι}
    (hw : (Module.End.eigenspace B.toEuclideanLin ‖B‖).starProjection w ≠ 0) :
    Tendsto (fun k ↦ ‖(B ^ k).toEuclideanLin w‖ / ‖(B ^ (k - 1)).toEuclideanLin w‖)
      atTop (𝓝 ‖B‖) := by
  obtain ⟨i₀, hi₀_eig, hi₀_ne⟩ := exists_max_eigencoord_ne_zero hB hw
  let b := hB.1.eigenvectorBasis
  let c : ι → ℝ := fun i ↦ ⟪b i, w⟫_ℝ
  have hnorm_sq : ∀ k : ℕ, ‖(B ^ k).toEuclideanLin w‖ ^ 2 =
      ∑ i : ι, (hB.1.eigenvalues i) ^ (2 * k) * c i ^ 2 := by
    intro k
    have hpow_lin : (B ^ k).toEuclideanLin w =
        ∑ i : ι, (hB.1.eigenvalues i ^ k * c i) • b i := by
      induction k with
      | zero => simpa only [pow_zero, one_mul, toEuclideanLin, toLpLin_one, LinearMap.id_apply,
          one_mul] using (b.sum_repr' w).symm
      | succ m ih =>
        have hstep : (B ^ (m + 1)).toEuclideanLin w =
            B.toEuclideanLin ((B ^ m).toEuclideanLin w) := by
          rw [pow_succ', toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
        rw [hstep, ih, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, hB.1.toEuclideanLin_eigenvectorBasis, RCLike.ofReal_real_eq_id, id_eq,
          smul_smul, pow_succ']
        congr 1; ring
    rw [hpow_lin, ← real_inner_self_eq_norm_sq, b.orthonormal.inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [starRingEnd_apply, star_trivial, two_mul, pow_add]; ring
  have hlam_pos : 0 < ‖B‖ := hi₀_eig ▸ hB.eigenvalues_pos i₀
  let S_top := Finset.univ.filter (fun i : ι ↦ hB.1.eigenvalues i = ‖B‖)
  let S_rest := Finset.univ.filter (fun i : ι ↦ hB.1.eigenvalues i ≠ ‖B‖)
  let C_top : ℝ := ∑ i ∈ S_top, c i ^ 2
  have hC_pos : 0 < C_top := Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
    ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀_eig⟩, sq_pos_of_ne_zero hi₀_ne⟩
  have hscaled : Tendsto (fun k ↦ ‖(B ^ k).toEuclideanLin w‖ ^ 2 / ‖B‖ ^ (2 * k))
      atTop (𝓝 C_top) := by
    have hsplit : ∀ k : ℕ, ‖(B ^ k).toEuclideanLin w‖ ^ 2 / ‖B‖ ^ (2 * k) =
        C_top + ∑ i ∈ S_rest, (hB.1.eigenvalues i / ‖B‖) ^ (2 * k) * c i ^ 2 := by
      intro k; rw [hnorm_sq, Finset.sum_div]
      have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i : ι ↦ hB.1.eigenvalues i = ‖B‖)
        (fun i ↦ hB.1.eigenvalues i ^ (2 * k) * c i ^ 2 / ‖B‖ ^ (2 * k))).symm
      rw [hpart]; congr 1
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_filter] at hi; rw [hi.2, mul_div_cancel_left₀ _ (pow_ne_zero _ hlam_pos.ne')]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [div_pow]; ring
    simp_rw [hsplit]
    have hrest : Tendsto (fun k ↦ ∑ i ∈ S_rest, (hB.1.eigenvalues i / ‖B‖) ^ (2 * k) * c i ^ 2)
        atTop (𝓝 0) := by
      have hsum : Tendsto (fun k ↦ ∑ i ∈ S_rest, (hB.1.eigenvalues i / ‖B‖) ^ (2 * k) * c i ^ 2)
          atTop (𝓝 (∑ _i ∈ S_rest, (0 : ℝ))) := by
        refine tendsto_finsetSum _ fun i hi ↦ ?_
        rw [Finset.mem_filter] at hi
        have hle : hB.1.eigenvalues i ≤ ‖B‖ := by
          have heq := hB.posSemidef.l2_opNorm_eq_maxEigenvalue
          rw [heq]; exact hB.isHermitian.eigenvalues_le_maxEigenvalue i
        have hlt : hB.1.eigenvalues i / ‖B‖ < 1 :=
          (div_lt_one hlam_pos).mpr (lt_of_le_of_ne hle hi.2)
        have hnn : 0 ≤ hB.1.eigenvalues i / ‖B‖ := div_nonneg (hB.eigenvalues_pos i).le hlam_pos.le
        have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one hnn hlt).comp
          (tendsto_atTop_mono (fun n : ℕ ↦ by omega : ∀ n, n ≤ 2 * n) tendsto_id)
        simpa only [Function.comp_def, zero_mul] using h0.mul_const (c i ^ 2)
      simpa only [Finset.sum_const_zero] using hsum
    simpa only [add_zero] using tendsto_const_nhds.add hrest
  have hscaled_prev := hscaled.comp (tendsto_sub_atTop_nat 1)
  have hratio_sq : Tendsto (fun k ↦
      (‖(B ^ k).toEuclideanLin w‖ / ‖(B ^ (k - 1)).toEuclideanLin w‖) ^ 2)
      atTop (𝓝 (‖B‖ ^ 2)) := by
    have hev : ∀ᶠ k in atTop,
        (‖(B ^ k).toEuclideanLin w‖ / ‖(B ^ (k - 1)).toEuclideanLin w‖) ^ 2 =
        ‖B‖ ^ 2 * ((‖(B ^ k).toEuclideanLin w‖ ^ 2 / ‖B‖ ^ (2 * k)) /
          (‖(B ^ (k - 1)).toEuclideanLin w‖ ^ 2 / ‖B‖ ^ (2 * (k - 1)))) := by
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hk_exp : 2 * k = 2 + 2 * (k - 1) := by omega
      rw [div_pow, hk_exp, pow_add]
      field_simp [hlam_pos.ne']
    refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
    have hdiv := hscaled.div hscaled_prev hC_pos.ne'
    have hmul := hdiv.const_mul (‖B‖ ^ 2)
    rw [div_self hC_pos.ne', mul_one] at hmul
    simpa only [Function.comp_def, Pi.div_apply] using hmul
  have hsqrt := hratio_sq.sqrt
  rw [Real.sqrt_sq (norm_nonneg _)] at hsqrt
  exact hsqrt.congr fun k ↦ Real.sqrt_sq (div_nonneg (norm_nonneg _) (norm_nonneg _))

/-- **Energy-norm (`A⁻¹`) power-method convergence** (L1146). -/
theorem powerMethod_energy_tendsto_opNorm {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A Ahat : Matrix ι ι ℝ} (hA : A.PosDef) (hAhat : Ahat.PosDef) (q : EuclideanSpace ℝ ι)
    (hq : (Module.End.eigenspace (precondSample A Ahat).toEuclideanLin
      ‖precondSample A Ahat‖).starProjection ((CFC.sqrt A)⁻¹.toEuclideanLin q) ≠ 0) :
    Tendsto (fun k ↦ Real.sqrt ((((Ahat * A⁻¹) ^ k *ᵥ q.ofLp) ⬝ᵥ
        (A⁻¹ *ᵥ ((Ahat * A⁻¹) ^ k *ᵥ q.ofLp))) /
      (((Ahat * A⁻¹) ^ (k - 1) *ᵥ q.ofLp) ⬝ᵥ
        (A⁻¹ *ᵥ ((Ahat * A⁻¹) ^ (k - 1) *ᵥ q.ofLp)))))
      atTop (𝓝 ‖precondSample A Ahat‖) := by
  have hpow := powerMethod_tendsto_opNorm (precondSample_posDef hA hAhat) hq
  refine hpow.congr fun k ↦ ?_
  have hnorm_eq : ∀ m : ℕ, ‖(precondSample A Ahat ^ m).toEuclideanLin
      ((CFC.sqrt A)⁻¹.toEuclideanLin q)‖ ^ 2 =
      ((Ahat * A⁻¹) ^ m *ᵥ q.ofLp) ⬝ᵥ (A⁻¹ *ᵥ ((Ahat * A⁻¹) ^ m *ᵥ q.ofLp)) := fun m ↦ by
    have h1 := norm_precondSample_pow_invSqrt_mulVec_sq hA hAhat.1 q.ofLp m
    have hvec : (precondSample A Ahat ^ m).toEuclideanLin ((CFC.sqrt A)⁻¹.toEuclideanLin q) =
        WithLp.toLp 2 (precondSample A Ahat ^ m *ᵥ ((CFC.sqrt A)⁻¹ *ᵥ q.ofLp)) := rfl
    rw [hvec, h1]
  rw [← hnorm_eq k, ← hnorm_eq (k - 1), ← div_pow,
    Real.sqrt_sq (div_nonneg (norm_nonneg _) (norm_nonneg _))]

/-- **Almost-sure power-method convergence** under any vector law `ν ≪ volume` (L1136–1148). -/
theorem ae_powerMethod_tendsto_of_absolutelyContinuous {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A Ahat : Matrix ι ι ℝ} (hA : A.PosDef) (hAhat : Ahat.PosDef)
    {ν : Measure (EuclideanSpace ℝ ι)} (hν : ν ≪ volume) :
    ∀ᵐ q ∂ν, Tendsto (fun k ↦ Real.sqrt ((((Ahat * A⁻¹) ^ k *ᵥ q.ofLp) ⬝ᵥ
        (A⁻¹ *ᵥ ((Ahat * A⁻¹) ^ k *ᵥ q.ofLp))) /
      (((Ahat * A⁻¹) ^ (k - 1) *ᵥ q.ofLp) ⬝ᵥ
        (A⁻¹ *ᵥ ((Ahat * A⁻¹) ^ (k - 1) *ᵥ q.ofLp)))))
      atTop (𝓝 ‖precondSample A Ahat‖) := by
  have hB := precondSample_posDef hA hAhat
  obtain ⟨i₀, hi₀⟩ := hB.1.isGreatest_range_eigenvalues_maxEigenvalue.1
  rw [← hB.posSemidef.l2_opNorm_eq_maxEigenvalue] at hi₀
  let u₀ := hB.1.eigenvectorBasis i₀
  let E := Module.End.eigenspace (precondSample A Ahat).toEuclideanLin ‖precondSample A Ahat‖
  have hu₀_mem : u₀ ∈ E := Module.End.mem_eigenspace_iff.mpr (by
    rw [hB.1.toEuclideanLin_eigenvectorBasis, RCLike.ofReal_real_eq_id, id_eq, hi₀])
  let ℓ : EuclideanSpace ℝ ι →ₗ[ℝ] ℝ :=
    (innerSL ℝ u₀).toLinearMap.comp (CFC.sqrt A)⁻¹.toEuclideanLin
  have hker : LinearMap.ker ℓ ≠ ⊤ := by
    intro htop
    have hmem : (CFC.sqrt A).toEuclideanLin u₀ ∈ LinearMap.ker ℓ := htop ▸ Submodule.mem_top
    rw [LinearMap.mem_ker] at hmem
    have hid : ((CFC.sqrt A)⁻¹.toEuclideanLin ((CFC.sqrt A).toEuclideanLin u₀)) = u₀ := by
      apply WithLp.ofLp_injective 2
      change (CFC.sqrt A)⁻¹ *ᵥ (CFC.sqrt A *ᵥ u₀.ofLp) = u₀.ofLp
      rw [mulVec_mulVec, inv_sqrt_mul_sqrt' hA, one_mulVec]
    have h1 : ℓ ((CFC.sqrt A).toEuclideanLin u₀) = 1 := by
      simp only [ℓ, LinearMap.comp_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply, hid]
      exact hB.1.eigenvectorBasis.inner_eq_one i₀
    linarith
  have hvol : (volume : Measure (EuclideanSpace ℝ ι)) (LinearMap.ker ℓ : Set _) = 0 :=
    Measure.addHaar_submodule volume (LinearMap.ker ℓ) hker
  have hae : ∀ᵐ q ∂ν, q ∉ (LinearMap.ker ℓ : Set (EuclideanSpace ℝ ι)) :=
    ae_iff.mpr (by simp only [SetLike.mem_coe, not_not]; exact hν hvol)
  filter_upwards [hae] with q hq
  refine powerMethod_energy_tendsto_opNorm hA hAhat q fun h0 ↦ hq ?_
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  have h1 : ℓ q = ⟪u₀, (CFC.sqrt A)⁻¹.toEuclideanLin q⟫_ℝ := rfl
  have hsub := Submodule.starProjection_inner_eq_zero (K := E)
    ((CFC.sqrt A)⁻¹.toEuclideanLin q) u₀ hu₀_mem
  rw [h0, sub_zero, real_inner_comm] at hsub
  rw [h1, hsub]

/-- Pointwise accelerated numerator quadratic form (L1128 / L1175). -/
def accelTermNum {ι : Type*} [Fintype ι] [DecidableEq ι] (A Ahat : Matrix ι ι ℝ) (q : ι → ℝ)
    (α : ℝ) (N : ℕ) : ℝ :=
  α⁻¹ ^ 2 * ∑ k ∈ Finset.range (N + 1),
    shiftedWindowNum α N k * α⁻¹ ^ k * (q ⬝ᵥ ((A⁻¹ * (-(Ahat - α • A) * A⁻¹) ^ k) *ᵥ q))

lemma accelTermNum_def {ι : Type*} [Fintype ι] [DecidableEq ι] (A Ahat : Matrix ι ι ℝ)
    (q : ι → ℝ) (α : ℝ) (N : ℕ) :
    accelTermNum A Ahat q α N = α⁻¹ ^ 2 * ∑ k ∈ Finset.range (N + 1),
      shiftedWindowNum α N k * α⁻¹ ^ k *
        (q ⬝ᵥ ((A⁻¹ * (-(Ahat - α • A) * A⁻¹) ^ k) *ᵥ q)) := rfl

/-- Pointwise accelerated denominator quadratic form (L1128 / L1177). -/
def accelTermDenom {ι : Type*} [Fintype ι] [DecidableEq ι] (A Ahat : Matrix ι ι ℝ) (q : ι → ℝ)
    (α : ℝ) (N : ℕ) : ℝ :=
  α⁻¹ ^ 2 * ∑ k ∈ Finset.range (N + 1),
    shiftedWindowDenom N k * α⁻¹ ^ k * (q ⬝ᵥ ((A⁻¹ * (-(Ahat - α • A) * A⁻¹) ^ k) *ᵥ q))

lemma accelTermDenom_def {ι : Type*} [Fintype ι] [DecidableEq ι] (A Ahat : Matrix ι ι ℝ)
    (q : ι → ℝ) (α : ℝ) (N : ℕ) :
    accelTermDenom A Ahat q α N = α⁻¹ ^ 2 * ∑ k ∈ Finset.range (N + 1),
      shiftedWindowDenom N k * α⁻¹ ^ k *
        (q ⬝ᵥ ((A⁻¹ * (-(Ahat - α • A) * A⁻¹) ^ k) *ᵥ q)) := rfl

private lemma dotProduct_mulVec_eq_col_trace {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (v : ι → ℝ) :
    v ⬝ᵥ (M *ᵥ v) =
      ((Matrix.of fun i (_ : Unit) ↦ v i)ᵀ * M * (Matrix.of fun i (_ : Unit) ↦ v i)).trace := by
  classical
  simp only [trace, diag_apply, Fintype.sum_unique, Matrix.mul_apply, transpose_apply, of_apply,
    dotProduct, mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma inv_sqrt_conj_col_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (M : Matrix ι ι ℝ) (q : ι → ℝ) :
    let S : Matrix ι Unit ℝ := Matrix.of fun i _ ↦ ((CFC.sqrt A)⁻¹ *ᵥ q) i
    (Sᵀ * M * S).trace = q ⬝ᵥ (((CFC.sqrt A)⁻¹ * M * (CFC.sqrt A)⁻¹) *ᵥ q) := by
  intro S
  have hsqrt_h : (CFC.sqrt A).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg A)).1
  have hsqrtT : ((CFC.sqrt A)⁻¹)ᵀ = (CFC.sqrt A)⁻¹ := hsqrt_h.inv.eq
  rw [← dotProduct_mulVec_eq_col_trace]
  calc ((CFC.sqrt A)⁻¹ *ᵥ q) ⬝ᵥ (M *ᵥ ((CFC.sqrt A)⁻¹ *ᵥ q))
      = (((CFC.sqrt A)⁻¹ *ᵥ q) ᵥ* M) ⬝ᵥ ((CFC.sqrt A)⁻¹ *ᵥ q) := by rw [dotProduct_mulVec]
    _ = ((q ᵥ* ((CFC.sqrt A)⁻¹)ᵀ) ᵥ* M) ⬝ᵥ ((CFC.sqrt A)⁻¹ *ᵥ q) := by rw [vecMul_transpose]
    _ = (q ᵥ* ((CFC.sqrt A)⁻¹ * M)) ⬝ᵥ ((CFC.sqrt A)⁻¹ *ᵥ q) := by rw [hsqrtT, vecMul_vecMul]
    _ = q ⬝ᵥ (((CFC.sqrt A)⁻¹ * M * (CFC.sqrt A)⁻¹) *ᵥ q) := by
        rw [← dotProduct_mulVec, mulVec_mulVec]

private lemma accelTermDenom_eq_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (Ahat : Matrix ι ι ℝ) (q : ι → ℝ) {α : ℝ} (hα : α ≠ 0)
    (N : ℕ) :
    let S : Matrix ι Unit ℝ := Matrix.of fun i _ ↦ ((CFC.sqrt A)⁻¹ *ᵥ q) i
    accelTermDenom A Ahat q α N = α⁻¹ ^ 2 *
      (Sᵀ * Polynomial.aeval (shiftedXMat A α Ahat) (shiftedGenPolyDenom N) * S).trace := by
  intro S
  rw [accelTermDenom_def, shiftedGenPolyDenom_eq_sum_window, map_sum, Matrix.mul_sum,
    Matrix.sum_mul, trace_sum]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, aeval_C, aeval_X_pow, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul, mul_assoc,
    ← dotProduct_mulVec_eq_col_trace, shifted_trace_probe_eq hA α hα Ahat q k]

private lemma accelTermNum_eq_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (Ahat : Matrix ι ι ℝ) (q : ι → ℝ) {α : ℝ} (hα : α ≠ 0)
    (N : ℕ) :
    let S : Matrix ι Unit ℝ := Matrix.of fun i _ ↦ ((CFC.sqrt A)⁻¹ *ᵥ q) i
    accelTermNum A Ahat q α N = α⁻¹ ^ 2 *
      (Sᵀ * Polynomial.aeval (shiftedXMat A α Ahat) (shiftedGenPolyNum α N) * S).trace := by
  intro S
  rw [accelTermNum_def, shiftedGenPolyNum_eq_sum_window, map_sum, Matrix.mul_sum,
    Matrix.sum_mul, trace_sum]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, aeval_C, aeval_X_pow, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul, mul_assoc,
    ← dotProduct_mulVec_eq_col_trace, shifted_trace_probe_eq hA α hα Ahat q k]

/-- **Pointwise monotone convergence of repaired `ES-TRA` denominator** (Section 11, line 1281). -/
theorem accelTermDenom_mono_tendsto {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A Ahat : Matrix ι ι ℝ} (hA : A.PosDef) (hAhat : Ahat.PosDef) (q : ι → ℝ) :
    let α := repairedAlpha A Ahat
    Monotone (accelTermDenom A Ahat q α) ∧
      Tendsto (accelTermDenom A Ahat q α) atTop (𝓝 (q ⬝ᵥ ((Ahat⁻¹ * A * Ahat⁻¹) *ᵥ q))) := by
  intro α
  have hα : 1 ≤ α := repairedAlpha_ge_one A Ahat
  have hα0 : 0 < α := lt_of_lt_of_le zero_lt_one hα
  have hle := precondSample_le_repairedAlpha_smul_one hA hAhat
  let S : Matrix ι Unit ℝ := Matrix.of fun i _ ↦ ((CFC.sqrt A)⁻¹ *ᵥ q) i
  have hs := shiftedXMat_trace_sandwiches hA hAhat hα hle S 0
  have heq : accelTermDenom A Ahat q α =
      fun N ↦ α⁻¹ ^ 2 * (Sᵀ * Polynomial.aeval (shiftedXMat A α Ahat)
        (shiftedGenPolyDenom N) * S).trace :=
    funext fun N ↦ accelTermDenom_eq_trace hA Ahat q hα0.ne' N
  have hlim : (Sᵀ * (precondSample A Ahat)⁻¹ ^ 2 * S).trace =
      q ⬝ᵥ ((Ahat⁻¹ * A * Ahat⁻¹) *ᵥ q) := by
    rw [inv_sqrt_conj_col_trace, (inv_sqrt_mul_precondSample_inv hA hAhat).2]
  rw [heq, ← hlim]; exact ⟨hs.2.2.2.2.2.2.1, hs.2.2.2.2.1⟩

/-- **Pointwise convergence of repaired `ES-TRA` numerator** (Section 11, line 1281). -/
theorem accelTermNum_tendsto {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A Ahat : Matrix ι ι ℝ} (hA : A.PosDef) (hAhat : Ahat.PosDef) (q : ι → ℝ) :
    let α := repairedAlpha A Ahat
    Tendsto (accelTermNum A Ahat q α) atTop
      (𝓝 (q ⬝ᵥ ((Ahat⁻¹ * A * Ahat⁻¹ - Ahat⁻¹) *ᵥ q))) := by
  intro α
  have hα : 1 ≤ α := repairedAlpha_ge_one A Ahat
  have hα0 : 0 < α := lt_of_lt_of_le zero_lt_one hα
  have hle := precondSample_le_repairedAlpha_smul_one hA hAhat
  let S : Matrix ι Unit ℝ := Matrix.of fun i _ ↦ ((CFC.sqrt A)⁻¹ *ᵥ q) i
  have hs := shiftedXMat_trace_sandwiches hA hAhat hα hle S 0
  have heq : accelTermNum A Ahat q α = fun N ↦
      α⁻¹ ^ 2 * (Sᵀ * Polynomial.aeval (shiftedXMat A α Ahat) (shiftedGenPolyDenom N) * S).trace -
      α⁻¹ ^ 2 * (Sᵀ * Polynomial.aeval (shiftedXMat A α Ahat) (shiftedSubPoly α N) * S).trace := by
    ext N; rw [accelTermNum_eq_trace hA Ahat q hα0.ne' N, shiftedGenPolyNum_eq_denom_sub,
      map_sub, Matrix.mul_sub, Matrix.sub_mul, trace_sub, mul_sub]
  have hlim1 : (Sᵀ * (precondSample A Ahat)⁻¹ ^ 2 * S).trace =
      q ⬝ᵥ ((Ahat⁻¹ * A * Ahat⁻¹) *ᵥ q) := by
    rw [inv_sqrt_conj_col_trace, (inv_sqrt_mul_precondSample_inv hA hAhat).2]
  have hlim2 : (Sᵀ * (precondSample A Ahat)⁻¹ * S).trace = q ⬝ᵥ (Ahat⁻¹ *ᵥ q) := by
    rw [inv_sqrt_conj_col_trace, (inv_sqrt_mul_precondSample_inv hA hAhat).1]
  have hlim : q ⬝ᵥ ((Ahat⁻¹ * A * Ahat⁻¹) *ᵥ q) - q ⬝ᵥ (Ahat⁻¹ *ᵥ q) =
      q ⬝ᵥ ((Ahat⁻¹ * A * Ahat⁻¹ - Ahat⁻¹) *ᵥ q) := by
    simp [sub_mulVec, dotProduct_sub]
  rw [heq, ← hlim, ← hlim1, ← hlim2]
  exact hs.2.2.2.2.1.sub hs.2.2.2.2.2.1

/-- **Convergence of repaired `ES-TRA` estimator** (`sec:accel`). -/
theorem accelTruncFac_tendsto {Ω ι κ : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {Ahat : Ω → Matrix ι ι ℝ}
    (hAhat_pd : ∀ᵐ ω ∂μ, (Ahat ω).PosDef) {S : Matrix ι κ ℝ} (hS : S ≠ 0)
    (h_meas : ∀ N, AEStronglyMeasurable (fun ω ↦ (repairedAlpha A (Ahat ω))⁻¹ ^ 2 * (Sᵀ *
        Polynomial.aeval (shiftedXMat A (repairedAlpha A (Ahat ω)) (Ahat ω))
          (shiftedGenPolyDenom N) * S).trace) μ ∧
      AEStronglyMeasurable (fun ω ↦ (repairedAlpha A (Ahat ω))⁻¹ ^ 2 * (Sᵀ *
        Polynomial.aeval (shiftedXMat A (repairedAlpha A (Ahat ω)) (Ahat ω))
          (shiftedSubPoly (repairedAlpha A (Ahat ω)) N) * S).trace) μ)
    (hB1_int : Integrable (fun ω ↦ (Sᵀ * (precondSample A (Ahat ω))⁻¹ * S).trace) μ)
    (hB2_int : Integrable (fun ω ↦ (Sᵀ * (precondSample A (Ahat ω))⁻¹ ^ 2 * S).trace) μ) :
    Tendsto (accelTruncFac μ A Ahat S (fun ω ↦ repairedAlpha A (Ahat ω))) atTop
      (𝓝 ((∫ ω, (Sᵀ * ((precondSample A (Ahat ω))⁻¹ ^ 2 -
          (precondSample A (Ahat ω))⁻¹) * S).trace ∂μ) /
        (∫ ω, (Sᵀ * (precondSample A (Ahat ω))⁻¹ ^ 2 * S).trace ∂μ))) :=
  accelTruncFac_tendsto_of_alpha μ hA hAhat_pd
    (ae_of_all μ fun ω ↦ repairedAlpha_ge_one A (Ahat ω))
    (by filter_upwards [hAhat_pd] with ω hω
        exact precondSample_le_repairedAlpha_smul_one hA hω)
    hS h_meas hB1_int hB2_int

/-- **`1 × 1` verification of the `repairedAlpha` fix**: at `A = 1, Ahat = 1/3`,
`repairedAlpha A Ahat = 1` gives `N = 1` ratio `2 / 7 ∈ [0, 2 / 3]`. -/
theorem repairedAlpha_fin_one_example :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Ahat : Matrix (Fin 1) (Fin 1) ℝ := (1 / 3 : ℝ) • 1
    let α : ℝ := repairedAlpha A Ahat
    let q : Fin 1 → ℝ := fun _ ↦ 1
    α = 1 ∧ accelTermNum A Ahat q α 1 / accelTermDenom A Ahat q α 1 = 2 / 7 := by
  intro A Ahat α q
  have hnorm : ‖precondSample A Ahat‖ = 1 / 3 := by
    simp only [precondSample_def, A, Ahat, CFC.sqrt_one, inv_one, Matrix.one_mul,
      Matrix.mul_one, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
    rw [Matrix.PosDef.one.posSemidef.l2_opNorm_eq_maxEigenvalue, IsHermitian.maxEigenvalue_one,
      mul_one]
  have hα : α = 1 := by simp [α, repairedAlpha_def, hnorm]; norm_num
  refine ⟨hα, ?_⟩
  dsimp only [A, Ahat]; rw [hα]
  simp [accelTermNum_def, accelTermDenom_def, Finset.sum_range_succ, Finset.sum_Icc_succ_top,
    shiftedWindowNum_def, shiftedWindowDenom_def, shiftedEta_def, q, dotProduct, mulVec]
  norm_num

end AcceleratedShifted

/-! ### Unified Theorem 10.2 (`thm:steag`) and Energy-Norm `ES-TRA` Convergence -/

section SteagFull

private lemma aestronglyMeasurable_matrix_of_entries {Ω ι : Type*} [Finite ι]
    [MeasurableSpace Ω] {D : Measure Ω} {M : Ω → Matrix ι ι ℝ}
    (hM : ∀ i j, AEStronglyMeasurable (fun ω ↦ M ω i j) D) :
    AEStronglyMeasurable M D := by
  classical
  let _ := Fintype.ofFinite ι
  have hpt : M = fun ω ↦ ∑ i : ι, ∑ j : ι, M ω i j • Matrix.single i j (1 : ℝ) := by
    funext ω; ext r s
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single, Matrix.of_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single s]
      · simp
      · intro c _ hc; simp [hc]
      · intro h; exact absurd (Finset.mem_univ s) h
    · intro x _ hx; exact Finset.sum_eq_zero fun c _ ↦ by simp [hx]
    · intro h; exact absurd (Finset.mem_univ r) h
  rw [hpt]
  exact Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
    Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
      (hM i j).smul_const (Matrix.single i j (1 : ℝ))

private lemma continuous_finset_sum' {α β γ : Type*} [TopologicalSpace α] [AddCommMonoid γ]
    [TopologicalSpace γ] [ContinuousAdd γ] (s : Finset β) {f : β → α → γ}
    (hf : ∀ b ∈ s, Continuous (f b)) : Continuous (fun a ↦ ∑ b ∈ s, f b a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert b s hb ih =>
    simp_rw [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b s)).add
      (ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc))

variable {Ω ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]

private lemma invSqrt_mul_sqrt_ne_zero {A L : Matrix ι ι ℝ} (hA : A.PosDef) (hL : L.PosSemidef)
    (hL_ne : L ≠ 0) : (CFC.sqrt A)⁻¹ * CFC.sqrt L ≠ 0 := by
  intro h0
  have h1 : CFC.sqrt L = 0 := by
    calc CFC.sqrt L = (CFC.sqrt A * (CFC.sqrt A)⁻¹) * CFC.sqrt L := by
            rw [sqrt_mul_inv_sqrt' hA, Matrix.one_mul]
      _ = CFC.sqrt A * ((CFC.sqrt A)⁻¹ * CFC.sqrt L) := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h0, Matrix.mul_zero]
  have hL0 : L = 0 := by rw [← CFC.sqrt_mul_sqrt_self L hL.nonneg, h1, Matrix.zero_mul]
  exact hL_ne hL0

private lemma inv_sqrt_mul_self_mul_inv_sqrt' {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    (CFC.sqrt A)⁻¹ * A * (CFC.sqrt A)⁻¹ = (1 : Matrix ι ι ℝ) := by
  calc (CFC.sqrt A)⁻¹ * A * (CFC.sqrt A)⁻¹
      = (CFC.sqrt A)⁻¹ * (CFC.sqrt A * CFC.sqrt A) * (CFC.sqrt A)⁻¹ := by
          rw [CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
    _ = ((CFC.sqrt A)⁻¹ * CFC.sqrt A) * (CFC.sqrt A * (CFC.sqrt A)⁻¹) := by
          simp only [Matrix.mul_assoc]
    _ = 1 := by rw [inv_sqrt_mul_sqrt' hA, sqrt_mul_inv_sqrt' hA, Matrix.one_mul]

private lemma precondSample_le_of_posDef_sub {A Ahat : Matrix ι ι ℝ} (hA : A.PosDef) {α : ℝ}
    (hα : 1 ≤ α) (hsub : (α • A - Ahat).PosDef) :
    (shiftedXMat A α Ahat).PosDef ∧ precondSample A Ahat ≤ α • (1 : Matrix ι ι ℝ) := by
  have hα0 : 0 < α := lt_of_lt_of_le zero_lt_one hα
  have hunit : IsUnit (CFC.sqrt A)⁻¹ :=
    (Matrix.isUnit_nonsing_inv_iff (A := CFC.sqrt A)).2 (hA.isStrictlyPositive.isUnit_cfcSqrt A)
  have hsqrt_h : (CFC.sqrt A).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg A)).1
  have hstar : star (CFC.sqrt A)⁻¹ = (CFC.sqrt A)⁻¹ := by
    rw [Matrix.star_eq_conjTranspose, hsqrt_h.inv.eq]
  have hconj : (α • (1 : Matrix ι ι ℝ) - precondSample A Ahat).PosDef := by
    have heq : α • (1 : Matrix ι ι ℝ) - precondSample A Ahat =
        star (CFC.sqrt A)⁻¹ * (α • A - Ahat) * (CFC.sqrt A)⁻¹ := by
      rw [hstar, precondSample_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
        Matrix.smul_mul, inv_sqrt_mul_self_mul_inv_sqrt' hA]
    rw [heq]
    exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hunit).mpr hsub
  have hX_pd : (shiftedXMat A α Ahat).PosDef := by
    have heq : shiftedXMat A α Ahat = α⁻¹ • (α • (1 : Matrix ι ι ℝ) - precondSample A Ahat) := by
      rw [shiftedXMat_def, smul_sub, smul_smul, inv_mul_cancel₀ hα0.ne', one_smul]
    rw [heq]
    exact hconj.smul (inv_pos.mpr hα0)
  exact ⟨hX_pd, Matrix.le_iff.mpr hconj.posSemidef⟩

private lemma integrable_shiftedXMat_pow {D : Measure Ω} [IsProbabilityMeasure D]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {Ahat : Ω → Matrix ι ι ℝ}
    (hAhat_ae : ∀ᵐ ω ∂D, (Ahat ω).PosDef) {α : ℝ} (hα : 1 ≤ α)
    (hAhat_lt : ∀ᵐ ω ∂D, (α • A - Ahat ω).PosDef)
    (hAhat_meas : AEStronglyMeasurable Ahat D) (e : ℕ) :
    Integrable (fun ω ↦ shiftedXMat A α (Ahat ω) ^ e) D := by
  have hcont : Continuous (fun M : Matrix ι ι ℝ ↦ shiftedXMat A α M ^ e) := by
    have hX : Continuous (fun M : Matrix ι ι ℝ ↦ shiftedXMat A α M) := by
      simp_rw [shiftedXMat_def, precondSample_def]
      exact continuous_const.sub (((continuous_id.const_mul _).mul_const _).const_smul α⁻¹)
    exact hX.pow e
  refine Integrable.of_bound (hcont.comp_aestronglyMeasurable hAhat_meas) 1 ?_
  filter_upwards [hAhat_ae, hAhat_lt] with ω hω hlt
  have ⟨hX_pd, hle⟩ := precondSample_le_of_posDef_sub hA hα hlt
  have hX_norm : ‖shiftedXMat A α (Ahat ω)‖ ≤ 1 := by
    by_cases hn : Nonempty ι
    · rw [hX_pd.posSemidef.l2_opNorm_eq_maxEigenvalue]
      obtain ⟨i₀, hi₀⟩ := hX_pd.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue.1
      rw [← hi₀]
      exact (shiftedXMat_eigenvalues_mem_Ico hA hω hα hle hX_pd.isHermitian i₀).2.le
    · have : IsEmpty ι := not_nonempty_iff.mp hn
      have h0 : shiftedXMat A α (Ahat ω) = 0 := by ext i; exact isEmptyElim i
      rw [h0, norm_zero]; exact zero_le_one
  rcases e with _ | m
  · rw [pow_zero]
    by_cases hn : Nonempty ι
    · rw [Matrix.PosDef.one.posSemidef.l2_opNorm_eq_maxEigenvalue, IsHermitian.maxEigenvalue_one]
    · have : IsEmpty ι := not_nonempty_iff.mp hn
      have h0 : (1 : Matrix ι ι ℝ) = 0 := by ext i; exact isEmptyElim i
      rw [h0, norm_zero]; exact zero_le_one
  · calc ‖shiftedXMat A α (Ahat ω) ^ (m + 1)‖
        ≤ ‖shiftedXMat A α (Ahat ω)‖ ^ (m + 1) := norm_pow_le' _ (Nat.succ_pos m)
      _ ≤ 1 ^ (m + 1) := pow_le_pow_left₀ (norm_nonneg _) hX_norm _
      _ = 1 := one_pow _

private lemma integrable_precondSample_traces {D : Measure Ω} [IsFiniteMeasure D]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {Ahat : Ω → Matrix ι ι ℝ}
    (hAhat_ae : ∀ᵐ ω ∂D, (Ahat ω).PosDef)
    (hAhat_inv_memLp : ∀ i j, MemLp (fun ω ↦ (Ahat ω)⁻¹ i j) 2 D) (L : Matrix ι ι ℝ) :
    let S := (CFC.sqrt A)⁻¹ * CFC.sqrt L
    Integrable (fun ω ↦ (Sᵀ * (precondSample A (Ahat ω))⁻¹ * S).trace) D ∧
      Integrable (fun ω ↦ (Sᵀ * (precondSample A (Ahat ω))⁻¹ ^ 2 * S).trace) D := by
  intro S
  have hL1 : ∀ i j, MemLp (fun ω ↦ (CFC.sqrt L * (Ahat ω)⁻¹) i j) 2 D := fun i j ↦ by
    simp only [Matrix.mul_apply]
    exact memLp_finsetSum _ fun l _ ↦ (hAhat_inv_memLp l j).const_mul _
  have hL2 : ∀ i j, MemLp (fun ω ↦ (CFC.sqrt L * (Ahat ω)⁻¹ * A) i j) 2 D := fun i j ↦ by
    simp only [Matrix.mul_apply]
    exact memLp_finsetSum _ fun l _ ↦ (hL1 i l).mul_const _
  have hR : ∀ i j, MemLp (fun ω ↦ ((Ahat ω)⁻¹ * CFC.sqrt L) i j) 2 D := fun i j ↦ by
    simp only [Matrix.mul_apply]
    exact memLp_finsetSum _ fun l _ ↦ (hAhat_inv_memLp i l).mul_const _
  have h1_int : Integrable (fun ω ↦ (CFC.sqrt L * (Ahat ω)⁻¹ * CFC.sqrt L).trace) D := by
    have hM : ∀ i j, MemLp (fun ω ↦ (CFC.sqrt L * (Ahat ω)⁻¹ * CFC.sqrt L) i j) 2 D :=
      fun i j ↦ by
        simp only [Matrix.mul_apply]
        exact memLp_finsetSum _ fun l _ ↦ (hL1 i l).mul_const _
    simp only [Matrix.trace, Matrix.diag_apply]
    exact integrable_finsetSum _ fun i _ ↦ (hM i i).integrable one_le_two
  have h2_int : Integrable (fun ω ↦
      (CFC.sqrt L * (Ahat ω)⁻¹ * A * (Ahat ω)⁻¹ * CFC.sqrt L).trace) D := by
    have hpt : (fun ω ↦ (CFC.sqrt L * (Ahat ω)⁻¹ * A * (Ahat ω)⁻¹ * CFC.sqrt L).trace) =
        fun ω ↦ ∑ i, ∑ k, (CFC.sqrt L * (Ahat ω)⁻¹ * A) i k *
          ((Ahat ω)⁻¹ * CFC.sqrt L) k i := funext fun ω ↦ by
      rw [show CFC.sqrt L * (Ahat ω)⁻¹ * A * (Ahat ω)⁻¹ * CFC.sqrt L =
        (CFC.sqrt L * (Ahat ω)⁻¹ * A) * ((Ahat ω)⁻¹ * CFC.sqrt L) by simp only [Matrix.mul_assoc]]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [hpt]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun k _ ↦
      (hL2 i k).integrable_mul (hR k i)
  refine ⟨h1_int.congr (hAhat_ae.mono fun ω hω ↦ (energy_trace_eq_precond (L := L) hA hω).1),
    h2_int.congr (hAhat_ae.mono fun ω hω ↦ (energy_trace_eq_precond (L := L) hA hω).2)⟩

private lemma precond_ratio_eq_energyOptRatio {D : Measure Ω} [IsFiniteMeasure D]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {Ahat : Ω → Matrix ι ι ℝ}
    (hAhat_ae : ∀ᵐ ω ∂D, (Ahat ω).PosDef)
    (hAhat_inv_memLp : ∀ i j, MemLp (fun ω ↦ (Ahat ω)⁻¹ i j) 2 D) (L : Matrix ι ι ℝ) :
    let S := (CFC.sqrt A)⁻¹ * CFC.sqrt L
    (∫ ω, (Sᵀ * ((precondSample A (Ahat ω))⁻¹ ^ 2 -
        (precondSample A (Ahat ω))⁻¹) * S).trace ∂D) /
      (∫ ω, (Sᵀ * (precondSample A (Ahat ω))⁻¹ ^ 2 * S).trace ∂D) =
      energyOptRatio D A Ahat L := by
  intro S
  have ⟨hB1_int, hB2_int⟩ := integrable_precondSample_traces hA hAhat_ae hAhat_inv_memLp L
  rw [energyOptRatio_eq_sub hA hAhat_inv_memLp L]
  have h1 : ∫ ω, (Sᵀ * (precondSample A (Ahat ω))⁻¹ * S).trace ∂D =
      ∫ ω, (CFC.sqrt L * (Ahat ω)⁻¹ * CFC.sqrt L).trace ∂D :=
    integral_congr_ae (hAhat_ae.mono fun ω hω ↦ (energy_trace_eq_precond (L := L) hA hω).1.symm)
  have h2 : ∫ ω, (Sᵀ * (precondSample A (Ahat ω))⁻¹ ^ 2 * S).trace ∂D =
      ∫ ω, (CFC.sqrt L * (Ahat ω)⁻¹ * A * (Ahat ω)⁻¹ * CFC.sqrt L).trace ∂D :=
    integral_congr_ae (hAhat_ae.mono fun ω hω ↦ (energy_trace_eq_precond (L := L) hA hω).2.symm)
  have hnum : ∫ ω, (Sᵀ * ((precondSample A (Ahat ω))⁻¹ ^ 2 -
        (precondSample A (Ahat ω))⁻¹) * S).trace ∂D =
      (∫ ω, (Sᵀ * (precondSample A (Ahat ω))⁻¹ ^ 2 * S).trace ∂D) -
        ∫ ω, (Sᵀ * (precondSample A (Ahat ω))⁻¹ * S).trace ∂D := by
    rw [← integral_sub hB2_int hB1_int]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only [S]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]
  rw [hnum, h1, h2]

private lemma integral_shifted_probe_eq_trace {A L : Matrix ι ι ℝ} (hA : A.PosDef)
    (hL : L.PosSemidef) {Q : Measure (EuclideanSpace ℝ ι)} (hQ_mem : MemLp id 2 Q)
    (hQ : autoCorMatrix Q = L) (α : ℝ) (hα : α ≠ 0) (Ahat : Matrix ι ι ℝ) (N : ℕ)
    (w : ℕ → ℝ) :
    let S := (CFC.sqrt A)⁻¹ * CFC.sqrt L
    ∫ q : EuclideanSpace ℝ ι,
        ∑ k ∈ Finset.range (N + 1),
          w k * α⁻¹ ^ k * (q.ofLp ⬝ᵥ ((A⁻¹ * (-(Ahat - α • A) * A⁻¹) ^ k) *ᵥ q.ofLp)) ∂Q =
      (Sᵀ * Polynomial.aeval (shiftedXMat A α Ahat)
        (∑ k ∈ Finset.range (N + 1), Polynomial.C (w k) * Polynomial.X ^ k) * S).trace := by
  intro S
  have hM : ∀ k, (CFC.sqrt A)⁻¹ * shiftedXMat A α Ahat ^ k * (CFC.sqrt A)⁻¹ =
      α⁻¹ ^ k • (A⁻¹ * (-(Ahat - α • A) * A⁻¹) ^ k) := by
    intro k
    have h1 : shiftedXMat A α Ahat = α⁻¹ • ((CFC.sqrt A)⁻¹ * (-(Ahat - α • A)) *
        (CFC.sqrt A)⁻¹) := by
      rw [shiftedXMat_def, precondSample_def]
      calc 1 - α⁻¹ • ((CFC.sqrt A)⁻¹ * Ahat * (CFC.sqrt A)⁻¹)
          = α⁻¹ • (α • ((CFC.sqrt A)⁻¹ * A * (CFC.sqrt A)⁻¹)) -
              α⁻¹ • ((CFC.sqrt A)⁻¹ * Ahat * (CFC.sqrt A)⁻¹) := by
                rw [inv_sqrt_mul_self_mul_inv_sqrt' hA, smul_smul, inv_mul_cancel₀ hα, one_smul]
        _ = α⁻¹ • ((CFC.sqrt A)⁻¹ * (-(Ahat - α • A)) * (CFC.sqrt A)⁻¹) := by
              rw [← smul_sub]; congr 1
              rw [neg_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    have hpow : ∀ m : ℕ, ((CFC.sqrt A)⁻¹ * (-(Ahat - α • A)) * (CFC.sqrt A)⁻¹) ^ m *
        (CFC.sqrt A)⁻¹ = (CFC.sqrt A)⁻¹ * (-(Ahat - α • A) * A⁻¹) ^ m := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', pow_succ', Matrix.mul_assoc, ih]
        calc (CFC.sqrt A)⁻¹ * (-(Ahat - α • A)) * (CFC.sqrt A)⁻¹ *
              ((CFC.sqrt A)⁻¹ * (-(Ahat - α • A) * A⁻¹) ^ m)
            = (CFC.sqrt A)⁻¹ * (-(Ahat - α • A)) * ((CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹) *
                (-(Ahat - α • A) * A⁻¹) ^ m := by simp only [Matrix.mul_assoc]
          _ = (CFC.sqrt A)⁻¹ * (-(Ahat - α • A) * A⁻¹ * (-(Ahat - α • A) * A⁻¹) ^ m) := by
                rw [sqrt_inv_mul_sqrt_inv' hA]; simp only [Matrix.mul_assoc]
    rw [h1, smul_pow, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, hpow k,
      ← Matrix.mul_assoc, sqrt_inv_mul_sqrt_inv' hA]
  set M : Matrix ι ι ℝ := ∑ k ∈ Finset.range (N + 1),
    (w k * α⁻¹ ^ k) • (A⁻¹ * (-(Ahat - α • A) * A⁻¹) ^ k)
  have hpt : (fun q : EuclideanSpace ℝ ι ↦ ∑ k ∈ Finset.range (N + 1),
      w k * α⁻¹ ^ k * (q.ofLp ⬝ᵥ ((A⁻¹ * (-(Ahat - α • A) * A⁻¹) ^ k) *ᵥ q.ofLp))) =
      fun q ↦ quadForm M q.ofLp := funext fun q ↦ by
    simp only [M, quadForm_def, Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum,
      dotProduct_smul, smul_eq_mul]
  rw [hpt, integral_quadForm_eq_trace_mul_autoCorMatrix hQ_mem M, hQ]
  have hM_eq : M = (CFC.sqrt A)⁻¹ * Polynomial.aeval (shiftedXMat A α Ahat)
      (∑ k ∈ Finset.range (N + 1), Polynomial.C (w k) * Polynomial.X ^ k) * (CFC.sqrt A)⁻¹ := by
    simp only [M, map_sum, map_mul, aeval_C, aeval_X_pow, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hM k, smul_smul]
  have hSA_t : ((CFC.sqrt A)⁻¹)ᵀ = (CFC.sqrt A)⁻¹ :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg A)).isHermitian.inv.isSymm
  have hSL_t : (CFC.sqrt L)ᵀ = CFC.sqrt L :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg L)).isHermitian.isSymm
  rw [hM_eq, ← hL.trace_sqrt_mul_mul_sqrt]
  simp only [S, Matrix.transpose_mul, hSA_t, hSL_t, Matrix.mul_assoc]

/-- Probe-vector ratio for shifted base-point truncated augmentation (`\label{eq:shifted}`,
repaired L1100 with `(-(Ahat - α • A) * A⁻¹)^k`). -/
def shiftedTruncFacProbe (D : Measure Ω) (Q : Measure (EuclideanSpace ℝ ι)) (A : Matrix ι ι ℝ)
    (Ahat : Ω → Matrix ι ι ℝ) (α : ℝ) (N : ℕ) : ℝ :=
  (∫ ω, ∫ q : EuclideanSpace ℝ ι,
      ∑ k ∈ Finset.range (N + 1),
        shiftedWindowNum α N k * α⁻¹ ^ k *
          (q.ofLp ⬝ᵥ ((A⁻¹ * (-(Ahat ω - α • A) * A⁻¹) ^ k) *ᵥ q.ofLp)) ∂Q ∂D) /
  (∫ ω, ∫ q : EuclideanSpace ℝ ι,
      ∑ k ∈ Finset.range (N + 1),
        shiftedWindowDenom N k * α⁻¹ ^ k *
          (q.ofLp ⬝ᵥ ((A⁻¹ * (-(Ahat ω - α • A) * A⁻¹) ^ k) *ᵥ q.ofLp)) ∂Q ∂D)

lemma shiftedTruncFacProbe_def (D : Measure Ω) (Q : Measure (EuclideanSpace ℝ ι))
    (A : Matrix ι ι ℝ) (Ahat : Ω → Matrix ι ι ℝ) (α : ℝ) (N : ℕ) :
    shiftedTruncFacProbe D Q A Ahat α N =
      (∫ ω, ∫ q : EuclideanSpace ℝ ι,
          ∑ k ∈ Finset.range (N + 1),
            shiftedWindowNum α N k * α⁻¹ ^ k *
              (q.ofLp ⬝ᵥ ((A⁻¹ * (-(Ahat ω - α • A) * A⁻¹) ^ k) *ᵥ q.ofLp)) ∂Q ∂D) /
      (∫ ω, ∫ q : EuclideanSpace ℝ ι,
          ∑ k ∈ Finset.range (N + 1),
            shiftedWindowDenom N k * α⁻¹ ^ k *
              (q.ofLp ⬝ᵥ ((A⁻¹ * (-(Ahat ω - α • A) * A⁻¹) ^ k) *ᵥ q.ofLp)) ∂Q ∂D) := rfl

/-- Probe-vector representation of `shiftedTruncFac` (`\label{eq:shifted}`, repaired L1100). -/
theorem shiftedTruncFac_eq_probe {D : Measure Ω} {A L : Matrix ι ι ℝ} (hA : A.PosDef)
    (hL : L.PosSemidef) {α : ℝ} (hα : α ≠ 0) {Ahat : Ω → Matrix ι ι ℝ}
    {Q : Measure (EuclideanSpace ℝ ι)} (hQ_mem : MemLp id 2 Q) (hQ : autoCorMatrix Q = L)
    (N : ℕ) :
    let S := (CFC.sqrt A)⁻¹ * CFC.sqrt L
    shiftedTruncFac D (fun ω ↦ shiftedXMat A α (Ahat ω)) S α N =
      shiftedTruncFacProbe D Q A Ahat α N := by
  intro S
  rw [shiftedTruncFac_def, shiftedTruncNum_def, shiftedTruncDenom_def, shiftedTruncFacProbe_def,
    shiftedGenPolyNum_eq_sum_window, shiftedGenPolyDenom_eq_sum_window]
  congr 1
  · refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    exact (integral_shifted_probe_eq_trace hA hL hQ_mem hQ α hα (Ahat ω) N
      (shiftedWindowNum α N)).symm
  · refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    exact (integral_shifted_probe_eq_trace hA hL hQ_mem hQ α hα (Ahat ω) N
      (shiftedWindowDenom N)).symm

/-- General-`L` version of Theorem `\label{thm:steag}` (lines 1093–1119): for any nonzero PSD `L`,
`1 ≤ α`, `0 ≺ Ahat ≺ α • A` a.s., `E[Ahat] ≤ A`, and `Ahat⁻¹ ∈ L²`, the shifted-basepoint
truncated factors `shiftedTruncFac` satisfy the repaired probe-vector formula, converge to
`energyOptRatio`, and increase monotonically in `[0, energyOptRatio] ⊆ [0, 1]`. -/
theorem steag_theorem_general {D : Measure Ω} [IsProbabilityMeasure D]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {Ahat : Ω → Matrix ι ι ℝ}
    (hAhat_ae : ∀ᵐ ω ∂D, (Ahat ω).PosDef)
    {α : ℝ} (hα : 1 ≤ α) (hAhat_lt : ∀ᵐ ω ∂D, (α • A - Ahat ω).PosDef)
    (hAhat_inv_memLp : ∀ i j, MemLp (fun ω ↦ (Ahat ω)⁻¹ i j) 2 D)
    (hE_le : expectedMatrix D Ahat ≤ A)
    {L : Matrix ι ι ℝ} (hL : L.PosSemidef) (hL_ne : L ≠ 0)
    {Q : Measure (EuclideanSpace ℝ ι)} (hQ_mem : MemLp id 2 Q) (hQ : autoCorMatrix Q = L) :
    let S := (CFC.sqrt A)⁻¹ * CFC.sqrt L
    let β := shiftedTruncFac D (fun ω ↦ shiftedXMat A α (Ahat ω)) S α
    (∀ N, β N = shiftedTruncFacProbe D Q A Ahat α N) ∧
    Tendsto β atTop (𝓝 (energyOptRatio D A Ahat L)) ∧
    Monotone β ∧
    (∀ N, 0 ≤ β N ∧ β N ≤ energyOptRatio D A Ahat L) ∧
    energyOptRatio D A Ahat L ≤ 1 := by
  intro S β
  have hα0 : 0 < α := lt_of_lt_of_le zero_lt_one hα
  have hAhat_meas : AEStronglyMeasurable Ahat D :=
    aestronglyMeasurable_matrix_of_entries (aestronglyMeasurable_of_inv_memLp hAhat_ae
      hAhat_inv_memLp)
  have hX_pd : ∀ᵐ ω ∂D, (shiftedXMat A α (Ahat ω)).PosDef :=
    hAhat_lt.mono fun ω hlt ↦ (precondSample_le_of_posDef_sub hA hα hlt).1
  have hle : ∀ᵐ ω ∂D, precondSample A (Ahat ω) ≤ α • (1 : Matrix ι ι ℝ) :=
    hAhat_lt.mono fun ω hlt ↦ (precondSample_le_of_posDef_sub hA hα hlt).2
  have hS_ne : S ≠ 0 := invSqrt_mul_sqrt_ne_zero hA hL hL_ne
  have hX_int : ∀ e : ℕ, Integrable (fun ω ↦ shiftedXMat A α (Ahat ω) ^ e) D :=
    integrable_shiftedXMat_pow hA hAhat_ae hα hAhat_lt hAhat_meas
  have hmean : shiftedEta α • (1 : Matrix ι ι ℝ) ≤ ∫ ω, shiftedXMat A α (Ahat ω) ∂D := by
    have hAhat_int : Integrable Ahat D := by
      have hX1 := hX_int 1
      simp only [pow_one] at hX1
      have hpt : Ahat = fun ω ↦ CFC.sqrt A * (α • (1 - shiftedXMat A α (Ahat ω))) *
          CFC.sqrt A := funext fun ω ↦ by
        rw [shiftedXMat_def, sub_sub_cancel, smul_smul, mul_inv_cancel₀ hα0.ne', one_smul,
          precondSample_def]
        calc Ahat ω = (CFC.sqrt A * (CFC.sqrt A)⁻¹) * Ahat ω * ((CFC.sqrt A)⁻¹ * CFC.sqrt A) := by
              rw [sqrt_mul_inv_sqrt' hA, inv_sqrt_mul_sqrt' hA, Matrix.one_mul, Matrix.mul_one]
          _ = _ := by simp only [Matrix.mul_assoc]
      rw [hpt]
      have h1m : Integrable (fun ω ↦ α • (1 - shiftedXMat A α (Ahat ω))) D :=
        ((integrable_const (1 : Matrix ι ι ℝ)).sub hX1).smul α
      let L_lin : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ := LinearMap.toContinuousLinearMap
        { toFun := fun M ↦ CFC.sqrt A * M * CFC.sqrt A
          map_add' := fun M N ↦ by simp [Matrix.mul_add, Matrix.add_mul]
          map_smul' := fun c M ↦ by simp }
      exact L_lin.integrable_comp h1m
    have hE_eq : ∫ ω, Ahat ω ∂D = expectedMatrix D Ahat := by
      ext i j
      let proj : Matrix ι ι ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
        { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      have h := proj.integral_comp_comm hAhat_int
      exact h.symm
    have hX_eq : ∫ ω, shiftedXMat A α (Ahat ω) ∂D =
        1 - α⁻¹ • ((CFC.sqrt A)⁻¹ * expectedMatrix D Ahat * (CFC.sqrt A)⁻¹) := by
      let T : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ := LinearMap.toContinuousLinearMap
        { toFun := fun M ↦ α⁻¹ • ((CFC.sqrt A)⁻¹ * M * (CFC.sqrt A)⁻¹)
          map_add' := fun M N ↦ by simp [Matrix.mul_add, Matrix.add_mul, smul_add]
          map_smul' := fun c M ↦ by
            simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, smul_comm c α⁻¹] }
      have hpt : (fun ω ↦ shiftedXMat A α (Ahat ω)) = fun ω ↦ 1 - T (Ahat ω) := funext fun ω ↦ rfl
      rw [hpt, integral_sub (integrable_const _) (T.integrable_comp hAhat_int), integral_const,
        probReal_univ, one_smul, T.integral_comp_comm hAhat_int, hE_eq]
      rfl
    rw [hX_eq, shiftedEta_def, sub_smul, one_smul, Matrix.le_iff]
    have hdiff : 1 - α⁻¹ • ((CFC.sqrt A)⁻¹ * expectedMatrix D Ahat * (CFC.sqrt A)⁻¹) -
        (1 - α⁻¹ • (1 : Matrix ι ι ℝ)) =
        α⁻¹ • ((CFC.sqrt A)⁻¹ * (A - expectedMatrix D Ahat) * (CFC.sqrt A)⁻¹) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, inv_sqrt_mul_self_mul_inv_sqrt' hA, smul_sub]; abel
    rw [hdiff]
    have hSA_t : ((CFC.sqrt A)⁻¹)ᴴ = (CFC.sqrt A)⁻¹ :=
      (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg A)).isHermitian.inv.eq
    have hpsd : ((CFC.sqrt A)⁻¹ * (A - expectedMatrix D Ahat) * (CFC.sqrt A)⁻¹).PosSemidef := by
      simpa only [hSA_t] using
        (Matrix.le_iff.mp hE_le).conjTranspose_mul_mul_same (CFC.sqrt A)⁻¹
    exact hpsd.smul (inv_nonneg.mpr hα0.le)
  have hmono : Monotone β := shiftedTruncFac_monotone D hX_pd hS_ne hα hmean hX_int
  have hIcc : ∀ N, 0 ≤ β N ∧ β N ≤ 1 := shiftedTruncFac_mem_Icc D hX_pd hS_ne hα hmean hX_int
  have h_meas : ∀ N, AEStronglyMeasurable (fun ω ↦
        (Sᵀ * Polynomial.aeval (shiftedXMat A α (Ahat ω)) (shiftedGenPolyDenom N) * S).trace) D ∧
      AEStronglyMeasurable (fun ω ↦
        (Sᵀ * Polynomial.aeval (shiftedXMat A α (Ahat ω)) (shiftedSubPoly α N) * S).trace) D := by
    intro N
    let trS : Matrix ι ι ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ (Sᵀ * M * S).trace
        map_add' := fun M₁ M₂ ↦ by simp [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c M ↦ by simp }
    have hX_cont : Continuous (fun M : Matrix ι ι ℝ ↦ shiftedXMat A α M) := by
      simp_rw [shiftedXMat_def, precondSample_def]
      exact continuous_const.sub (((continuous_id.const_mul _).mul_const _).const_smul α⁻¹)
    have hpoly_cont : ∀ p : Polynomial ℝ, Continuous
        (fun M : Matrix ι ι ℝ ↦ (Sᵀ * Polynomial.aeval (shiftedXMat A α M) p * S).trace) :=
      fun p ↦ by
        have hp : Continuous (fun M : Matrix ι ι ℝ ↦ Polynomial.aeval (shiftedXMat A α M) p) := by
          have hpt : (fun M : Matrix ι ι ℝ ↦ Polynomial.aeval (shiftedXMat A α M) p) =
              fun M ↦ ∑ k ∈ Finset.range (p.natDegree + 1),
                p.coeff k • shiftedXMat A α M ^ k := funext fun M ↦ by
            rw [Polynomial.aeval_eq_sum_range]
          rw [hpt]
          exact continuous_finset_sum' _ fun k _ ↦
            Continuous.const_smul (g := fun M ↦ shiftedXMat A α M ^ k) (hX_cont.pow k) (p.coeff k)
        exact trS.continuous.comp hp
    exact ⟨(hpoly_cont _).comp_aestronglyMeasurable hAhat_meas,
      (hpoly_cont _).comp_aestronglyMeasurable hAhat_meas⟩
  have ⟨hB1_int, hB2_int⟩ := integrable_precondSample_traces hA hAhat_ae hAhat_inv_memLp L
  have htend : Tendsto β atTop (𝓝 (energyOptRatio D A Ahat L)) := by
    rw [← precond_ratio_eq_energyOptRatio hA hAhat_ae hAhat_inv_memLp L]
    exact shiftedTruncFac_tendsto D hA hAhat_ae hα hle hS_ne h_meas hB1_int hB2_int
  have hle_lim : ∀ N, β N ≤ energyOptRatio D A Ahat L := fun N ↦
    ge_of_tendsto htend (by filter_upwards [eventually_ge_atTop N] with M hM; exact hmono hM)
  have hlim_le_one : energyOptRatio D A Ahat L ≤ 1 :=
    le_of_tendsto htend (.of_forall fun N ↦ (hIcc N).2)
  exact ⟨fun N ↦ shiftedTruncFac_eq_probe hA hL hα0.ne' hQ_mem hQ N, htend, hmono,
    fun N ↦ ⟨(hIcc N).1, hle_lim N⟩, hlim_le_one⟩

/-- **Theorem `\label{thm:steag}`** (lines 1093–1119): under `A ≻ 0`, `1 ≤ α`,
`0 ≺ Ahat ≺ α • A` a.s., `E[Ahat] ≤ A`, `Ahat⁻¹ ∈ L²`, prior `P` with `MemLp id 2 P`, PSD
idempotent `C` (`C * C = C`, e.g. `C = 1`) commuting with `R = autoCorMatrix P` with
`L := C * R ≠ 0`, and probe distribution `Q` with `autoCorMatrix Q = L`, the shifted-basepoint
truncated factors `β_N = shiftedTruncFac` satisfy:
1. Repaired probe-vector formula (`\label{eq:shifted}`, L1100) for all `N`;
2. Convergence `β_N → β* = energyOptRatio D A Ahat L = optAugFacBayes`;
3. Monotone chain `0 ≤ β_0 ≤ β_1 ≤ ... ≤ β_N ≤ ... ≤ β* ≤ 1`;
4. Monotone energy-norm `bayesError` reduction chain
   `bayesError ... β* ≤ bayesError ... β_{N+1} ≤ bayesError ... β_N ≤ bayesError ... 0`. -/
theorem steag_theorem {P : Measure (EuclideanSpace ℝ ι)} (hP : MemLp id 2 P)
    {D : Measure Ω} [IsProbabilityMeasure D]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {Ahat : Ω → Matrix ι ι ℝ}
    (hAhat_ae : ∀ᵐ ω ∂D, (Ahat ω).PosDef)
    {α : ℝ} (hα : 1 ≤ α) (hAhat_lt : ∀ᵐ ω ∂D, (α • A - Ahat ω).PosDef)
    (hAhat_inv_memLp : ∀ i j, MemLp (fun ω ↦ (Ahat ω)⁻¹ i j) 2 D)
    (hE_le : expectedMatrix D Ahat ≤ A)
    {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (hC_idem : C * C = C)
    (hcomm : C * autoCorMatrix P = autoCorMatrix P * C)
    (hL_ne : C * autoCorMatrix P ≠ 0)
    {Q : Measure (EuclideanSpace ℝ ι)} (hQ_mem : MemLp id 2 Q)
    (hQ : autoCorMatrix Q = C * autoCorMatrix P) :
    let L := C * autoCorMatrix P
    let S := (CFC.sqrt A)⁻¹ * CFC.sqrt L
    let Khat : Ω → Matrix ι ι ℝ := fun ω ↦ (Ahat ω)⁻¹ * C
    let β := shiftedTruncFac D (fun ω ↦ shiftedXMat A α (Ahat ω)) S α
    let β_opt := energyOptRatio D A Ahat L
    (∀ N, β N = shiftedTruncFacProbe D Q A Ahat α N) ∧
    β_opt = optAugFacBayes P D Ahat Khat A A ∧
    Tendsto β atTop (𝓝 β_opt) ∧
    Monotone β ∧
    (∀ N, 0 ≤ β N ∧ β N ≤ β_opt) ∧
    β_opt ≤ 1 ∧
    (∀ N, bayesError P D Ahat Khat A A β_opt ≤ bayesError P D Ahat Khat A A (β (N + 1)) ∧
      bayesError P D Ahat Khat A A (β (N + 1)) ≤ bayesError P D Ahat Khat A A (β N) ∧
      bayesError P D Ahat Khat A A (β N) ≤ bayesError P D Ahat Khat A A 0) := by
  intro L S Khat β β_opt
  have hR := posSemidef_autoCorMatrix hP
  have hL := posSemidef_mul_of_commute hC hR hcomm
  have hgen := steag_theorem_general hA hAhat_ae hα hAhat_lt hAhat_inv_memLp hE_le hL hL_ne
    hQ_mem hQ
  have hopt_eq : β_opt = optAugFacBayes P D Ahat Khat A A :=
    (optAugFacBayes_energy_eq_energyOptRatio hP hAhat_ae hC hC_idem hcomm).symm
  have hant := bayesError_energy_antitoneOn_Iic hP hA hAhat_ae hAhat_inv_memLp hC hC_idem hcomm
    hL_ne
  refine ⟨hgen.1, hopt_eq, hgen.2.1, hgen.2.2.1, hgen.2.2.2.1, hgen.2.2.2.2, fun N ↦ ?_⟩
  have h0_mem : (0 : ℝ) ∈ Set.Iic β_opt := (hgen.2.2.2.1 N).1.trans (hgen.2.2.2.1 N).2
  have hN_mem : β N ∈ Set.Iic β_opt := (hgen.2.2.2.1 N).2
  have hN1_mem : β (N + 1) ∈ Set.Iic β_opt := (hgen.2.2.2.1 (N + 1)).2
  exact ⟨hant hN1_mem le_rfl hN1_mem, hant hN_mem hN1_mem (hgen.2.2.1 (Nat.le_succ N)),
    hant h0_mem hN_mem (hgen.2.2.2.1 N).1⟩

/-- **Energy-norm convergence of repaired `ES-TRA`** (`sec:accel`, lines 1280–1325):
requiring only `A ≻ 0`, `Ahat ≻ 0` a.s., `Ahat⁻¹ ∈ L²`, and nonzero PSD `L` (no auxiliary
measurability or trace-integrability hypotheses), `accelTruncFac` with `repairedAlpha` converges
to `energyOptRatio D A Ahat L`. -/
theorem accelTruncFac_tendsto_energy {D : Measure Ω} [IsProbabilityMeasure D]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {Ahat : Ω → Matrix ι ι ℝ}
    (hAhat_ae : ∀ᵐ ω ∂D, (Ahat ω).PosDef)
    (hAhat_inv_memLp : ∀ i j, MemLp (fun ω ↦ (Ahat ω)⁻¹ i j) 2 D)
    {L : Matrix ι ι ℝ} (hL : L.PosSemidef) (hL_ne : L ≠ 0) :
    let S := (CFC.sqrt A)⁻¹ * CFC.sqrt L
    Tendsto (accelTruncFac D A Ahat S (fun ω ↦ repairedAlpha A (Ahat ω))) atTop
      (𝓝 (energyOptRatio D A Ahat L)) := by
  intro S
  have hAhat_meas : AEStronglyMeasurable Ahat D :=
    aestronglyMeasurable_matrix_of_entries (aestronglyMeasurable_of_inv_memLp hAhat_ae
      hAhat_inv_memLp)
  have hS_ne : S ≠ 0 := invSqrt_mul_sqrt_ne_zero hA hL hL_ne
  have ⟨hB1_int, hB2_int⟩ := integrable_precondSample_traces hA hAhat_ae hAhat_inv_memLp L
  have h_alpha_cont : Continuous (fun M : Matrix ι ι ℝ ↦ repairedAlpha A M) := by
    simp_rw [repairedAlpha_def, precondSample_def]
    exact continuous_const.max (((continuous_id.const_mul _).mul_const _).norm)
  have h_inv_alpha_cont : Continuous (fun M : Matrix ι ι ℝ ↦ (repairedAlpha A M)⁻¹) :=
    h_alpha_cont.inv₀ fun M ↦ (lt_of_lt_of_le zero_lt_one (repairedAlpha_ge_one A M)).ne'
  have h_X_cont : Continuous (fun M : Matrix ι ι ℝ ↦ shiftedXMat A (repairedAlpha A M) M) := by
    simp_rw [shiftedXMat_def, precondSample_def]
    exact continuous_const.sub (h_inv_alpha_cont.smul ((continuous_id.const_mul _).mul_const _))
  let trS : Matrix ι ι ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ (Sᵀ * M * S).trace
      map_add' := fun M₁ M₂ ↦ by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c M ↦ by simp }
  have h_meas : ∀ N, AEStronglyMeasurable (fun ω ↦ (repairedAlpha A (Ahat ω))⁻¹ ^ 2 * (Sᵀ *
        Polynomial.aeval (shiftedXMat A (repairedAlpha A (Ahat ω)) (Ahat ω))
          (shiftedGenPolyDenom N) * S).trace) D ∧
      AEStronglyMeasurable (fun ω ↦ (repairedAlpha A (Ahat ω))⁻¹ ^ 2 * (Sᵀ *
        Polynomial.aeval (shiftedXMat A (repairedAlpha A (Ahat ω)) (Ahat ω))
          (shiftedSubPoly (repairedAlpha A (Ahat ω)) N) * S).trace) D := by
    intro N
    have hden_cont : Continuous (fun M : Matrix ι ι ℝ ↦
        (repairedAlpha A M)⁻¹ ^ 2 * (Sᵀ * Polynomial.aeval (shiftedXMat A (repairedAlpha A M) M)
          (shiftedGenPolyDenom N) * S).trace) := by
      have hp : Continuous (fun M : Matrix ι ι ℝ ↦
          Polynomial.aeval (shiftedXMat A (repairedAlpha A M) M) (shiftedGenPolyDenom N)) := by
        have hpt : (fun M : Matrix ι ι ℝ ↦
            Polynomial.aeval (shiftedXMat A (repairedAlpha A M) M) (shiftedGenPolyDenom N)) =
            fun M ↦ ∑ k ∈ Finset.range (N + 1),
              shiftedWindowDenom N k • shiftedXMat A (repairedAlpha A M) M ^ k := funext fun M ↦ by
          rw [shiftedGenPolyDenom_eq_sum_window, map_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [map_mul, aeval_C, aeval_X_pow, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
            one_mul]
        rw [hpt]
        exact continuous_finset_sum' _ fun k _ ↦
          Continuous.const_smul (g := fun M ↦ shiftedXMat A (repairedAlpha A M) M ^ k)
            (h_X_cont.pow k) (shiftedWindowDenom N k)
      exact (h_inv_alpha_cont.pow 2).mul (trS.continuous.comp hp)
    have hsub_cont : Continuous (fun M : Matrix ι ι ℝ ↦
        (repairedAlpha A M)⁻¹ ^ 2 * (Sᵀ * Polynomial.aeval (shiftedXMat A (repairedAlpha A M) M)
          (shiftedSubPoly (repairedAlpha A M) N) * S).trace) := by
      have heta_cont : Continuous (fun M : Matrix ι ι ℝ ↦ shiftedEta (repairedAlpha A M)) :=
        continuous_const.sub h_inv_alpha_cont
      have hp : Continuous (fun M : Matrix ι ι ℝ ↦
          Polynomial.aeval (shiftedXMat A (repairedAlpha A M) M)
            (shiftedSubPoly (repairedAlpha A M) N)) := by
        have hpt : (fun M : Matrix ι ι ℝ ↦
            Polynomial.aeval (shiftedXMat A (repairedAlpha A M) M)
              (shiftedSubPoly (repairedAlpha A M) N)) =
            fun M ↦ ∑ k ∈ Finset.range (N + 1),
              (∑ j ∈ Finset.Icc k N, shiftedEta (repairedAlpha A M) ^ (j - k)) •
                shiftedXMat A (repairedAlpha A M) M ^ k := funext fun M ↦ by
          rw [shiftedSubPoly_def, map_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [map_mul, aeval_C, aeval_X_pow, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
            one_mul]
        rw [hpt]
        exact continuous_finset_sum' _ fun k _ ↦
          (continuous_finset_sum' _ fun j _ ↦ heta_cont.pow (j - k)).smul (h_X_cont.pow k)
      exact (h_inv_alpha_cont.pow 2).mul (trS.continuous.comp hp)
    exact ⟨hden_cont.comp_aestronglyMeasurable hAhat_meas,
      hsub_cont.comp_aestronglyMeasurable hAhat_meas⟩
  rw [← precond_ratio_eq_energyOptRatio hA hAhat_ae hAhat_inv_memLp L]
  exact accelTruncFac_tendsto D hA hAhat_ae hS_ne h_meas hB1_int hB2_int

end SteagFull

/-! ### Algorithm 3 (`\label{alg:truncatedEnergyAug}`) and L1155/L1196 Counterexample -/

section Algorithm3

variable {Ω Ω' ι : Type*} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace Ω']

private lemma integral_indep_quadForm_ast {ν : Measure Ω'} {D : Measure Ω}
    {Q : Measure (EuclideanSpace ℝ ι)} {X : Ω' → Ω} {q : Ω' → EuclideanSpace ℝ ι}
    {F : Ω → Matrix ι ι ℝ} (hF_int : ∀ r s, Integrable (fun ω ↦ F ω r s) D)
    (hQ_mem : MemLp id 2 Q) (hX_meas : AEMeasurable X ν) (hq_meas : AEMeasurable q ν)
    (hX_law : ν.map X = D) (hq_law : ν.map q = Q) (hIndep : X ⟂ᵢ[ν] q) :
    Integrable (fun ω' ↦ (q ω').ofLp ⬝ᵥ (F (X ω') *ᵥ (q ω').ofLp)) ν ∧
      ∫ ω', (q ω').ofLp ⬝ᵥ (F (X ω') *ᵥ (q ω').ofLp) ∂ν =
        ∫ ω, ∫ v : EuclideanSpace ℝ ι, v.ofLp ⬝ᵥ (F ω *ᵥ v.ofLp) ∂Q ∂D := by
  have hquad : ∀ (M : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι),
      v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) = ∑ r : ι, ∑ s : ι, M r s * (v r * v s) := fun M v ↦ by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
  have hg_int : ∀ r s, Integrable (fun v : EuclideanSpace ℝ ι ↦ v r * v s) Q := fun r s ↦
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι ↦ ℝ) r).comp_memLp' hQ_mem).integrable_mul
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι ↦ ℝ) s).comp_memLp' hQ_mem)
  have hterm : ∀ r s, Integrable (fun ω' ↦ F (X ω') r s * (q ω' r * q ω' s)) ν ∧
      ∫ ω', F (X ω') r s * (q ω' r * q ω' s) ∂ν =
        (∫ ω, F ω r s ∂D) * ∫ v : EuclideanSpace ℝ ι, v r * v s ∂Q := by
    intro r s
    let f : Ω → ℝ := fun ω ↦ F ω r s
    let g : EuclideanSpace ℝ ι → ℝ := fun v ↦ v r * v s
    have hF_map : Integrable f (ν.map X) := hX_law.symm ▸ hF_int r s
    have hg_map : Integrable g (ν.map q) := hq_law.symm ▸ hg_int r s
    have hfX : Integrable (f ∘ X) ν :=
      (integrable_map_measure hF_map.aestronglyMeasurable hX_meas).mp hF_map
    have hgq : Integrable (g ∘ q) ν :=
      (integrable_map_measure hg_map.aestronglyMeasurable hq_meas).mp hg_map
    have hind : (f ∘ X) ⟂ᵢ[ν] (g ∘ q) :=
      hIndep.comp₀ hX_meas hq_meas hF_map.aestronglyMeasurable.aemeasurable
        hg_map.aestronglyMeasurable.aemeasurable
    refine ⟨hind.integrable_mul hfX hgq, ?_⟩
    have hmul := hIndep.integral_fun_comp_mul_comp hX_meas hq_meas
      hF_map.aestronglyMeasurable hg_map.aestronglyMeasurable
    have h1 : ∫ ω', f (X ω') ∂ν = ∫ ω, f ω ∂D := by
      rw [← hX_law, integral_map hX_meas hF_map.aestronglyMeasurable]
    have h2 : ∫ ω', g (q ω') ∂ν = ∫ v, g v ∂Q := by
      rw [← hq_law, integral_map hq_meas hg_map.aestronglyMeasurable]
    exact hmul.trans (congrArg₂ (· * ·) h1 h2)
  have hint : Integrable (fun ω' ↦ (q ω').ofLp ⬝ᵥ (F (X ω') *ᵥ (q ω').ofLp)) ν := by
    simp_rw [hquad]
    exact integrable_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun s _ ↦ (hterm r s).1
  refine ⟨hint, ?_⟩
  simp_rw [hquad]
  rw [integral_finsetSum _ fun r _ ↦ integrable_finsetSum _ fun s _ ↦ (hterm r s).1]
  have hrhs_in : ∀ ω, ∫ v : EuclideanSpace ℝ ι,
      ∑ r : ι, ∑ s : ι, F ω r s * (v r * v s) ∂Q =
      ∑ r : ι, ∑ s : ι, F ω r s * ∫ v : EuclideanSpace ℝ ι, v r * v s ∂Q := fun ω ↦ by
    have h1 := integral_finsetSum (μ := Q) (s := Finset.univ)
      (f := fun r (v : EuclideanSpace ℝ ι) ↦ ∑ s : ι, F ω r s * (v r * v s))
      fun r _ ↦ integrable_finsetSum _ fun s _ ↦ (hg_int r s).const_mul (F ω r s)
    rw [h1]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have h2 := integral_finsetSum (μ := Q) (s := Finset.univ)
      (f := fun s (v : EuclideanSpace ℝ ι) ↦ F ω r s * (v r * v s))
      fun s _ ↦ (hg_int r s).const_mul (F ω r s)
    rw [h2]
    exact Finset.sum_congr rfl fun s _ ↦ integral_const_mul _ _
  simp_rw [hrhs_in]
  rw [integral_finsetSum _ fun r _ ↦
    integrable_finsetSum _ fun s _ ↦ (hF_int r s).mul_const _]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [integral_finsetSum _ fun s _ ↦ (hterm r s).1,
    integral_finsetSum _ fun s _ ↦ (hF_int r s).mul_const _]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [(hterm r s).2, integral_mul_const]

variable [DecidableEq ι]

/-- Repaired Algorithm 11.1 (`ES-TRA`) Monte Carlo numerator (repaired line 1342). -/
def astEagMonteCarloNum (N : ℕ) {M : ℕ} (Ahat_samples : Fin M → Matrix ι ι ℝ)
    (q_samples : Fin M → EuclideanSpace ℝ ι) (A₀ : Matrix ι ι ℝ) : ℝ :=
  ∑ i : Fin M, accelTermNum A₀ (Ahat_samples i) (q_samples i).ofLp
    (repairedAlpha A₀ (Ahat_samples i)) N

/-- Repaired Algorithm 11.1 (`ES-TRA`) Monte Carlo denominator (repaired line 1342). -/
def astEagMonteCarloDenom (N : ℕ) {M : ℕ} (Ahat_samples : Fin M → Matrix ι ι ℝ)
    (q_samples : Fin M → EuclideanSpace ℝ ι) (A₀ : Matrix ι ι ℝ) : ℝ :=
  ∑ i : Fin M, accelTermDenom A₀ (Ahat_samples i) (q_samples i).ofLp
    (repairedAlpha A₀ (Ahat_samples i)) N

/-- Unclamped Algorithm 11.1 (`ES-TRA`) Monte Carlo shift factor (repaired line 1342). -/
def astEagMonteCarloAugFac (N : ℕ) {M : ℕ} (Ahat_samples : Fin M → Matrix ι ι ℝ)
    (q_samples : Fin M → EuclideanSpace ℝ ι) (A₀ : Matrix ι ι ℝ) : ℝ :=
  astEagMonteCarloNum N Ahat_samples q_samples A₀ /
    astEagMonteCarloDenom N Ahat_samples q_samples A₀

/-- Clamped Algorithm 11.1 (`ES-TRA`) Monte Carlo shift factor `max 0 ·` (line 1355). -/
def astEagMonteCarloAugFacClamped (N : ℕ) {M : ℕ} (Ahat_samples : Fin M → Matrix ι ι ℝ)
    (q_samples : Fin M → EuclideanSpace ℝ ι) (A₀ : Matrix ι ι ℝ) : ℝ :=
  max 0 (astEagMonteCarloAugFac N Ahat_samples q_samples A₀)

/-- **Unbiasedness of `astEagMonteCarloNum`** (Algorithm 3, lines 1188–1197). -/
theorem astEagMonteCarloNum_expectation {ν : Measure Ω'} {D_boot : Measure Ω}
    {Ahat_boot : Ω → Matrix ι ι ℝ} (A₀ : Matrix ι ι ℝ) (N : ℕ)
    (hF_int : ∀ r s, Integrable (fun ω ↦
      let α := repairedAlpha A₀ (Ahat_boot ω)
      (α⁻¹ ^ 2 • ∑ k ∈ Finset.range (N + 1),
        (shiftedWindowNum α N k * α⁻¹ ^ k) •
          (A₀⁻¹ * (-(Ahat_boot ω - α • A₀) * A₀⁻¹) ^ k)) r s) D_boot)
    {Q : Measure (EuclideanSpace ℝ ι)} (hQ_mem : MemLp id 2 Q)
    {M : ℕ} (hM : 0 < M)
    {X : Fin M → Ω' → Ω} {q : Fin M → Ω' → EuclideanSpace ℝ ι}
    (hX_meas : ∀ i, AEMeasurable (X i) ν) (hq_meas : ∀ i, AEMeasurable (q i) ν)
    (hX_law : ∀ i, ν.map (X i) = D_boot) (hq_law : ∀ i, ν.map (q i) = Q)
    (hIndep : ∀ i, X i ⟂ᵢ[ν] q i) :
    (M : ℝ)⁻¹ * ∫ ω',
        astEagMonteCarloNum N (fun i ↦ Ahat_boot (X i ω')) (fun i ↦ q i ω') A₀ ∂ν =
      ∫ ω, ∫ v : EuclideanSpace ℝ ι,
        accelTermNum A₀ (Ahat_boot ω) v.ofLp (repairedAlpha A₀ (Ahat_boot ω)) N ∂Q ∂D_boot := by
  let F : Ω → Matrix ι ι ℝ := fun ω ↦
    let α := repairedAlpha A₀ (Ahat_boot ω)
    α⁻¹ ^ 2 • ∑ k ∈ Finset.range (N + 1),
      (shiftedWindowNum α N k * α⁻¹ ^ k) • (A₀⁻¹ * (-(Ahat_boot ω - α • A₀) * A₀⁻¹) ^ k)
  have hsum_eq : ∀ (ω : Ω) (v : EuclideanSpace ℝ ι),
      accelTermNum A₀ (Ahat_boot ω) v.ofLp (repairedAlpha A₀ (Ahat_boot ω)) N =
      v.ofLp ⬝ᵥ (F ω *ᵥ v.ofLp) := fun ω v ↦ by
    simp only [accelTermNum_def, F, Matrix.smul_mulVec, Matrix.sum_mulVec, dotProduct_smul,
      dotProduct_sum, smul_eq_mul]
  have h1 := fun i : Fin M ↦
    integral_indep_quadForm_ast hF_int hQ_mem (hX_meas i) (hq_meas i) (hX_law i) (hq_law i)
      (hIndep i)
  simp_rw [astEagMonteCarloNum, hsum_eq]
  rw [integral_finsetSum _ fun i _ ↦ (h1 i).1]
  simp_rw [(h1 _).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [← mul_assoc, inv_mul_cancel₀ hM0, one_mul]

/-- **Unbiasedness of `astEagMonteCarloDenom`** (Algorithm 3, lines 1188–1197). -/
theorem astEagMonteCarloDenom_expectation {ν : Measure Ω'} {D_boot : Measure Ω}
    {Ahat_boot : Ω → Matrix ι ι ℝ} (A₀ : Matrix ι ι ℝ) (N : ℕ)
    (hF_int : ∀ r s, Integrable (fun ω ↦
      let α := repairedAlpha A₀ (Ahat_boot ω)
      (α⁻¹ ^ 2 • ∑ k ∈ Finset.range (N + 1),
        (shiftedWindowDenom N k * α⁻¹ ^ k) •
          (A₀⁻¹ * (-(Ahat_boot ω - α • A₀) * A₀⁻¹) ^ k)) r s) D_boot)
    {Q : Measure (EuclideanSpace ℝ ι)} (hQ_mem : MemLp id 2 Q)
    {M : ℕ} (hM : 0 < M)
    {X : Fin M → Ω' → Ω} {q : Fin M → Ω' → EuclideanSpace ℝ ι}
    (hX_meas : ∀ i, AEMeasurable (X i) ν) (hq_meas : ∀ i, AEMeasurable (q i) ν)
    (hX_law : ∀ i, ν.map (X i) = D_boot) (hq_law : ∀ i, ν.map (q i) = Q)
    (hIndep : ∀ i, X i ⟂ᵢ[ν] q i) :
    (M : ℝ)⁻¹ * ∫ ω',
        astEagMonteCarloDenom N (fun i ↦ Ahat_boot (X i ω')) (fun i ↦ q i ω') A₀ ∂ν =
      ∫ ω, ∫ v : EuclideanSpace ℝ ι,
        accelTermDenom A₀ (Ahat_boot ω) v.ofLp (repairedAlpha A₀ (Ahat_boot ω)) N ∂Q ∂D_boot := by
  let F : Ω → Matrix ι ι ℝ := fun ω ↦
    let α := repairedAlpha A₀ (Ahat_boot ω)
    α⁻¹ ^ 2 • ∑ k ∈ Finset.range (N + 1),
      (shiftedWindowDenom N k * α⁻¹ ^ k) • (A₀⁻¹ * (-(Ahat_boot ω - α • A₀) * A₀⁻¹) ^ k)
  have hsum_eq : ∀ (ω : Ω) (v : EuclideanSpace ℝ ι),
      accelTermDenom A₀ (Ahat_boot ω) v.ofLp (repairedAlpha A₀ (Ahat_boot ω)) N =
      v.ofLp ⬝ᵥ (F ω *ᵥ v.ofLp) := fun ω v ↦ by
    simp only [accelTermDenom_def, F, Matrix.smul_mulVec, Matrix.sum_mulVec, dotProduct_smul,
      dotProduct_sum, smul_eq_mul]
  have h1 := fun i : Fin M ↦
    integral_indep_quadForm_ast hF_int hQ_mem (hX_meas i) (hq_meas i) (hX_law i) (hq_law i)
      (hIndep i)
  simp_rw [astEagMonteCarloDenom, hsum_eq]
  rw [integral_finsetSum _ fun i _ ↦ (h1 i).1]
  simp_rw [(h1 _).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [← mul_assoc, inv_mul_cancel₀ hM0, one_mul]

/-- Literal Algorithm 3 (L1196) / L1153–1155 bootstrapped denominator term with
`I - α Ahat_b A₀⁻¹ = (A₀ - α Ahat_b) A₀⁻¹` and factor `α^(-k-2)`. -/
def literalL1196DenomTerm (A₀ Ahat_b : Matrix ι ι ℝ) (q : ι → ℝ) (α : ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ) + 1) * α⁻¹ ^ (k + 2) * (q ⬝ᵥ ((A₀⁻¹ * (1 - α • (Ahat_b * A₀⁻¹)) ^ k) *ᵥ q))

/-- Literal Algorithm 3 (L1196) finite-order denominator sum. -/
def literalL1196Denom (A₀ Ahat_b : Matrix ι ι ℝ) (q : ι → ℝ) (α : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), literalL1196DenomTerm A₀ Ahat_b q α k

/-- **`1 × 1` counterexample to literal L1153/L1155 and Algorithm 3 L1196**:
for `A₀ = 1`, `Ahat_b = 2 • 1`, `q = 1`, and `α = repairedAlpha A₀ Ahat_b = 2`, both literal
L1155 (`(A₀ - α Ahat_b) A₀⁻¹`) and L1196 (`I - α Ahat_b A₀⁻¹`) coincide and yield `k`-th
denominator term `((k + 1) / 4) * (-3 / 2)^k`, which is not summable and produces a negative
`N = 1` denominator `-1 / 2 < 0`, whereas repaired `accelTermDenom` equals exact
`qᵀ Ahat_b⁻¹ A₀ Ahat_b⁻¹ q = 1 / 4` for every `N`. -/
theorem literalL1196_counterexample :
    let A₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Ahat_b : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
    let q : Fin 1 → ℝ := fun _ ↦ 1
    let α : ℝ := repairedAlpha A₀ Ahat_b
    A₀.PosDef ∧ Ahat_b.PosDef ∧ α = 2 ∧
      (A₀ - α • Ahat_b) * A₀⁻¹ = 1 - α • (Ahat_b * A₀⁻¹) ∧
      (∀ k, literalL1196DenomTerm A₀ Ahat_b q α k =
        ((k : ℝ) + 1) * (1 / 4 : ℝ) * (-3 / 2 : ℝ) ^ k) ∧
      ¬ Summable (fun k ↦ literalL1196DenomTerm A₀ Ahat_b q α k) ∧
      literalL1196Denom A₀ Ahat_b q α 1 = -1 / 2 ∧
      (∀ N, accelTermDenom A₀ Ahat_b q α N = 1 / 4) ∧
      q ⬝ᵥ ((Ahat_b⁻¹ * A₀ * Ahat_b⁻¹) *ᵥ q) = 1 / 4 := by
  intro A₀ Ahat_b q α
  have hnorm : ‖precondSample A₀ Ahat_b‖ = 2 := by
    simp only [precondSample_def, A₀, Ahat_b, CFC.sqrt_one, inv_one, Matrix.one_mul,
      Matrix.mul_one, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [Matrix.PosDef.one.posSemidef.l2_opNorm_eq_maxEigenvalue, IsHermitian.maxEigenvalue_one,
      mul_one]
  have hα : α = 2 := by simp [α, repairedAlpha_def, hnorm]
  have hterm : ∀ k, literalL1196DenomTerm A₀ Ahat_b q α k =
      ((k : ℝ) + 1) * (1 / 4 : ℝ) * (-3 / 2 : ℝ) ^ k := by
    intro k
    have hmat : (1 : Matrix (Fin 1) (Fin 1) ℝ) - (2 : ℝ) • ((2 : ℝ) • 1) = (-3 : ℝ) • 1 := by
      ext i j; fin_cases i; fin_cases j; simp; norm_num
    rw [literalL1196DenomTerm, hα]
    dsimp only [A₀, Ahat_b]
    rw [inv_one, Matrix.mul_one, Matrix.one_mul, hmat, smul_pow, one_pow, Matrix.smul_mulVec,
      one_mulVec, dotProduct_smul, smul_eq_mul]
    have hqq : q ⬝ᵥ q = 1 := by simp [q, dotProduct]
    rw [hqq, mul_one, pow_add]
    have hpow : (2⁻¹ : ℝ) ^ k * (-3 : ℝ) ^ k = (-3 / 2 : ℝ) ^ k := by
      rw [← mul_pow]; congr 1; ring
    calc ((k : ℝ) + 1) * (2⁻¹ ^ k * 2⁻¹ ^ 2) * (-3) ^ k
        = ((k : ℝ) + 1) * (2⁻¹ ^ 2) * (2⁻¹ ^ k * (-3) ^ k) := by ring
      _ = ((k : ℝ) + 1) * (1 / 4 : ℝ) * (-3 / 2 : ℝ) ^ k := by rw [hpow]; norm_num
  have hnot_sum : ¬ Summable (fun k ↦ literalL1196DenomTerm A₀ Ahat_b q α k) := by
    simp_rw [hterm]
    intro hsum
    have ht := hsum.tendsto_cofinite_zero
    rw [Nat.cofinite_eq_atTop, Metric.tendsto_atTop] at ht
    obtain ⟨N, hN⟩ := ht (1 / 4) (by norm_num)
    have hlt := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_mul, abs_mul, abs_pow,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1),
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
      abs_of_neg (by norm_num : (-3 / 2 : ℝ) < 0)] at hlt
    have h1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) N]
    have h2 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
    have hprod : (1 / 4 : ℝ) ≤ ((N : ℝ) + 1) * (1 / 4) * (3 / 2 : ℝ) ^ N := by nlinarith
    linarith
  have hInv : Ahat_b⁻¹ = (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    apply Matrix.inv_eq_right_inv
    simp only [Ahat_b, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; norm_num
  refine ⟨Matrix.PosDef.one, Matrix.PosDef.one.smul (by norm_num), hα, ?_, hterm, hnot_sum,
    ?_, ?_, ?_⟩
  · simp [A₀]
  · rw [literalL1196Denom, Finset.sum_range_succ, Finset.sum_range_one, hterm 0, hterm 1]
    norm_num
  · intro N
    rw [accelTermDenom_def, hα]
    have hzero : -(Ahat_b - (2 : ℝ) • A₀) * A₀⁻¹ = 0 := by simp [A₀, Ahat_b]
    rw [hzero, Finset.sum_range_succ']
    have htail : ∑ k ∈ Finset.range N, shiftedWindowDenom N (k + 1) * (2 : ℝ)⁻¹ ^ (k + 1) *
        (q ⬝ᵥ ((A₀⁻¹ * (0 : Matrix (Fin 1) (Fin 1) ℝ) ^ (k + 1)) *ᵥ q)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        rw [zero_pow (Nat.succ_ne_zero k), Matrix.mul_zero, Matrix.zero_mulVec, dotProduct_zero,
          mul_zero]
    rw [htail, zero_add]
    simp [shiftedWindowDenom_def, A₀, q, dotProduct]; norm_num
  · rw [hInv]
    simp [A₀, q, dotProduct, mulVec]; norm_num

end Algorithm3

end Papers.arxiv_2010_09656
