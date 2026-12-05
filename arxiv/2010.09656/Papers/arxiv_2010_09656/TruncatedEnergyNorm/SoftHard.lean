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

public import Papers.arxiv_2010_09656.EnergyNorm
public import Papers.arxiv_2010_09656.TruncatedEnergyNorm.Windows

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Truncated Energy-Norm Shifting: Soft and Hard Windowing (`arXiv:2010.09656v5`, Section 9)

Formalization of Theorem 9.3 (`thm:eag`, Section 9, lines 862–972) and Subsection 9.2
(`sec:hardwindow`, lines 974–990) of Philip A. Etter and Lexing Ying, *Operator Shifting
for Noisy Elliptic Systems* (`arXiv:2010.09656v5`):

1. **Probe-vector trace identity (`energy_trace_probe_eq`)**:
   $\hat{\mathbf{q}}^T \mathbf{A}^{-1} (-(\hat{\mathbf{A}} - \mathbf{A})\mathbf{A}^{-1})^k
   \hat{\mathbf{q}} = (\mathbf{A}^{-1/2}\hat{\mathbf{q}})^T \hat{\mathbf{X}}^k
   (\mathbf{A}^{-1/2}\hat{\mathbf{q}})$, repairing the sign omission in line 951, and
   its expectation identity over $\hat{\mathbf{q}} \sim Q$ with autocorrelation $\mathbf{L}$.
2. **Soft-windowed truncated shift factors (`softTruncFac`, `ES-T-S`)**:
   Exact primitive-polynomial ratio expansion, positivity of primitive traces under
   $\mathbb{E}[\hat{\mathbf{A}}] \preceq \mathbf{A}$, monotonicity
   $0 \le \beta_1 \le \beta_2 \le \dots \le \beta^* \le 1$ via `monotone_partial_sum_ratio`,
   and dominated convergence $\beta_N \to \beta^*$ (`softTruncFac_tendsto`) without requiring
   compactness away from $0$ or $2\mathbf{A}$ beyond finite naive energy error.
3. **Theorem 9.3 (`eag_theorem_general` and `eag_theorem`)**:
   Full monotone convergence and energy-norm `bayesError` reduction chain for
   $\hat{\mathbf{K}} = \hat{\mathbf{A}}^{-1}$ (and more generally idempotent $\mathbf{C}^2 =
   \mathbf{C}$ commuting with $\mathbf{R}$).
4. **Hard-windowed truncated shift factors (`hardTruncFac`, `ES-T-H`, `sec:hardwindow`)**:
   Probe-vector identity (`hardTruncFac_eq_probe`) and dominated convergence
   $\beta_N^{\mathrm{ES\text{-}T\text{-}H}} \to \beta^*$ (`hardTruncFac_tendsto`) under a
   one-sided upper bound $\hat{\mathbf{A}} \preceq c \mathbf{A}$ a.s. with $c < 2$.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix Polynomial
open scoped BigOperators MatrixOrder Topology

namespace Papers.arxiv_2010_09656

section Helpers

open scoped Matrix.Norms.L2Operator

variable {Ω ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]

private lemma inv_sqrt_mul_sqrt_sh {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    (CFC.sqrt A)⁻¹ * CFC.sqrt A = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
    (hA.isStrictlyPositive.isUnit_cfcSqrt A))

private lemma sqrt_mul_inv_sqrt_sh {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    CFC.sqrt A * (CFC.sqrt A)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
    (hA.isStrictlyPositive.isUnit_cfcSqrt A))

private lemma inv_sqrt_mul_inv_sqrt_sh {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    (CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹ = A⁻¹ := by
  let _ : Invertible (CFC.sqrt A) := (hA.isStrictlyPositive.isUnit_cfcSqrt A).invertible
  let _ : Invertible A := hA.isUnit.invertible
  symm
  apply Matrix.inv_eq_right_inv
  calc A * ((CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹)
      = (CFC.sqrt A * CFC.sqrt A) * ((CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹) := by
          rw [CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
    _ = CFC.sqrt A * (CFC.sqrt A * (CFC.sqrt A)⁻¹) * (CFC.sqrt A)⁻¹ := by
          simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.mul_inv_of_invertible, Matrix.mul_one, Matrix.mul_inv_of_invertible]

private lemma aestronglyMeasurable_matrix_det {D : Measure Ω} {M : Ω → Matrix ι ι ℝ}
    (hM : ∀ i j, AEStronglyMeasurable (fun ω ↦ M ω i j) D) :
    AEStronglyMeasurable (fun ω ↦ (M ω).det) D := by
  have hpt : (fun ω ↦ (M ω).det) = fun ω ↦ ∑ σ : Equiv.Perm ι,
      (Equiv.Perm.sign σ : ℝ) * ∏ i : ι, M ω (σ i) i := funext fun ω ↦ by
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
  rw [hpt]
  refine Finset.aestronglyMeasurable_fun_sum _ fun σ _ ↦
    (Finset.aestronglyMeasurable_fun_prod _ fun i _ ↦ hM (σ i) i).const_mul _

/-- Entrywise `AEStronglyMeasurable` of `Ahat` follows from `Ahat⁻¹ ∈ L²` and a.s. positive
definiteness (`Ahat = (Ahat⁻¹)⁻¹` a.e.). -/
lemma aestronglyMeasurable_of_inv_memLp {D : Measure Ω} {Ahat : Ω → Matrix ι ι ℝ}
    (hAhat_ae : ∀ᵐ ω ∂D, (Ahat ω).PosDef)
    (hAhat_inv_memLp : ∀ i j, MemLp (fun ω ↦ (Ahat ω)⁻¹ i j) 2 D) :
    ∀ i j, AEStronglyMeasurable (fun ω ↦ Ahat ω i j) D := by
  have hInv_meas : ∀ i j, AEStronglyMeasurable (fun ω ↦ (Ahat ω)⁻¹ i j) D := fun i j ↦
    (hAhat_inv_memLp i j).aestronglyMeasurable
  have hdet_meas : AEStronglyMeasurable (fun ω ↦ (Ahat ω)⁻¹.det) D :=
    aestronglyMeasurable_matrix_det hInv_meas
  have hinv_det_meas : AEStronglyMeasurable (fun ω ↦ ((Ahat ω)⁻¹.det)⁻¹) D :=
    hdet_meas.aemeasurable.inv.aestronglyMeasurable
  have hadj_meas : ∀ i j, AEStronglyMeasurable (fun ω ↦ (Ahat ω)⁻¹.adjugate i j) D := by
    intro i j
    have hpt : (fun ω ↦ (Ahat ω)⁻¹.adjugate i j) =
        fun ω ↦ ((Ahat ω)⁻¹.updateRow j (Pi.single i (1 : ℝ))).det := funext fun ω ↦ by
      rw [Matrix.adjugate_apply]
    rw [hpt]
    refine aestronglyMeasurable_matrix_det fun r s ↦ ?_
    by_cases hr : r = j
    · subst hr
      have : (fun ω ↦ ((Ahat ω)⁻¹.updateRow r (Pi.single i (1 : ℝ))) r s) =
          fun _ ↦ (Pi.single i (1 : ℝ) : ι → ℝ) s := funext fun ω ↦ by
        simp [Matrix.updateRow_self]
      rw [this]; exact aestronglyMeasurable_const
    · have : (fun ω ↦ ((Ahat ω)⁻¹.updateRow j (Pi.single i (1 : ℝ))) r s) =
          fun ω ↦ (Ahat ω)⁻¹ r s := funext fun ω ↦ by simp [Matrix.updateRow_ne hr]
      rw [this]; exact hInv_meas r s
  intro i j
  have hinv_inv_meas : AEStronglyMeasurable (fun ω ↦ ((Ahat ω)⁻¹)⁻¹ i j) D := by
    have hpt : (fun ω ↦ ((Ahat ω)⁻¹)⁻¹ i j) =
        fun ω ↦ ((Ahat ω)⁻¹.det)⁻¹ * (Ahat ω)⁻¹.adjugate i j := by
      funext ω
      rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    rw [hpt]
    exact hinv_det_meas.mul (hadj_meas i j)
  refine hinv_inv_meas.congr ?_
  filter_upwards [hAhat_ae] with ω hω
  rw [Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hω.isUnit)]

private lemma aestronglyMeasurable_energyXMat_pow {D : Measure Ω} {A : Matrix ι ι ℝ}
    {Ahat : Ω → Matrix ι ι ℝ} (hAhat_meas : ∀ i j, AEStronglyMeasurable (fun ω ↦ Ahat ω i j) D)
    (k : ℕ) : ∀ i j, AEStronglyMeasurable (fun ω ↦ (energyXMat A (Ahat ω) ^ k) i j) D := by
  have hX_meas : ∀ i j, AEStronglyMeasurable (fun ω ↦ energyXMat A (Ahat ω) i j) D := by
    intro i j
    have hpt : (fun ω ↦ energyXMat A (Ahat ω) i j) =
        fun ω ↦ (1 : Matrix ι ι ℝ) i j -
          ∑ m : ι, ∑ l : ι, (CFC.sqrt A)⁻¹ i l * Ahat ω l m * (CFC.sqrt A)⁻¹ m j := by
      funext ω
      simp only [energyXMat_def, Matrix.sub_apply, Matrix.mul_apply, Finset.sum_mul]
    rw [hpt]
    refine aestronglyMeasurable_const.sub (Finset.aestronglyMeasurable_fun_sum _ fun m _ ↦
      Finset.aestronglyMeasurable_fun_sum _ fun l _ ↦ ?_)
    exact ((hAhat_meas l m).const_mul _).mul_const _
  induction k with
  | zero =>
    intro i j; simp only [pow_zero]; exact aestronglyMeasurable_const
  | succ k ih =>
    intro i j
    simp only [pow_succ, Matrix.mul_apply]
    exact Finset.aestronglyMeasurable_fun_sum _ fun l _ ↦ (ih i l).mul (hX_meas l j)

private lemma integrable_energyXMat_pow {D : Measure Ω} [IsFiniteMeasure D]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {Ahat : Ω → Matrix ι ι ℝ}
    (hAhat_ae : ∀ᵐ ω ∂D, (Ahat ω).PosDef)
    (hAhat_lt : ∀ᵐ ω ∂D, (2 • A - Ahat ω).PosDef)
    (hAhat_meas : ∀ i j, AEStronglyMeasurable (fun ω ↦ Ahat ω i j) D) (k : ℕ) :
    ∀ i j, Integrable (fun ω ↦ (energyXMat A (Ahat ω) ^ k) i j) D := by
  intro i j
  refine Integrable.of_bound (aestronglyMeasurable_energyXMat_pow hAhat_meas k i j) 1 ?_
  filter_upwards [hAhat_ae, hAhat_lt] with ω hω hlt
  have hlt1 : ‖energyXMat A (Ahat ω)‖ < 1 := l2_opNorm_energyXMat_lt_one hω hA hlt
  have hpow : ‖energyXMat A (Ahat ω) ^ k‖ ≤ 1 := by
    rcases k with _ | m
    · rw [pow_zero]; exact Matrix.l2_opNorm_one_le
    · calc ‖energyXMat A (Ahat ω) ^ (m + 1)‖
          ≤ ‖energyXMat A (Ahat ω)‖ ^ (m + 1) := norm_pow_le' _ (Nat.succ_pos m)
        _ ≤ 1 ^ (m + 1) := pow_le_pow_left₀ (norm_nonneg _) hlt1.le _
        _ = 1 := one_pow _
  have hentry : ‖(energyXMat A (Ahat ω) ^ k) i j‖ ≤ ‖energyXMat A (Ahat ω) ^ k‖ := by
    let e : EuclideanSpace ℝ ι := WithLp.toLp 2 (Pi.single j (1 : ℝ))
    have hnorm := Matrix.l2_opNorm_mulVec (energyXMat A (Ahat ω) ^ k) e
    have hsingle : ‖e‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp only [e, Pi.single_apply, Real.norm_eq_abs]
      have hsum : ∑ l : ι, |if l = j then (1 : ℝ) else 0| ^ 2 = 1 := by
        rw [Finset.sum_eq_single j]
        · norm_num
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [hsum, Real.sqrt_one]
    have hcoord : ‖(energyXMat A (Ahat ω) ^ k) i j‖ ≤
        ‖(EuclideanSpace.equiv ι ℝ).symm ((energyXMat A (Ahat ω) ^ k) *ᵥ e.ofLp)‖ := by
      have hmul : ((energyXMat A (Ahat ω) ^ k) *ᵥ e.ofLp) i =
          (energyXMat A (Ahat ω) ^ k) i j := by
        simp [e, Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [← hmul]
      exact PiLp.norm_apply_le
        ((EuclideanSpace.equiv ι ℝ).symm ((energyXMat A (Ahat ω) ^ k) *ᵥ e.ofLp)) i
    calc ‖(energyXMat A (Ahat ω) ^ k) i j‖
        ≤ ‖(EuclideanSpace.equiv ι ℝ).symm ((energyXMat A (Ahat ω) ^ k) *ᵥ e.ofLp)‖ := hcoord
      _ ≤ ‖energyXMat A (Ahat ω) ^ k‖ * ‖e‖ := hnorm
      _ = ‖energyXMat A (Ahat ω) ^ k‖ := by rw [hsingle, mul_one]
  exact hentry.trans hpow

private lemma integrable_trace_aeval_poly {D : Measure Ω} [IsFiniteMeasure D]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {Ahat : Ω → Matrix ι ι ℝ}
    (hAhat_ae : ∀ᵐ ω ∂D, (Ahat ω).PosDef)
    (hAhat_lt : ∀ᵐ ω ∂D, (2 • A - Ahat ω).PosDef)
    (hAhat_meas : ∀ i j, AEStronglyMeasurable (fun ω ↦ Ahat ω i j) D)
    (S : Matrix ι ι ℝ) (p : Polynomial ℝ) :
    Integrable (fun ω ↦ (Sᵀ * Polynomial.aeval (energyXMat A (Ahat ω)) p * S).trace) D := by
  have hint_pow : ∀ k : ℕ, Integrable (fun ω ↦ (Sᵀ * energyXMat A (Ahat ω) ^ k * S).trace) D := by
    intro k
    have hpt : (fun ω ↦ (Sᵀ * energyXMat A (Ahat ω) ^ k * S).trace) =
        fun ω ↦ ∑ i : ι, ∑ l : ι, ∑ m : ι,
          Sᵀ i m * (energyXMat A (Ahat ω) ^ k) m l * S l i := by
      funext ω
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
    rw [hpt]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun l _ ↦
      integrable_finsetSum _ fun m _ ↦
        ((integrable_energyXMat_pow hA hAhat_ae hAhat_lt hAhat_meas k m l).const_mul _).mul_const _
  have hpoly : (fun ω ↦ (Sᵀ * Polynomial.aeval (energyXMat A (Ahat ω)) p * S).trace) =
      fun ω ↦ ∑ k ∈ Finset.range (p.natDegree + 1),
        p.coeff k * (Sᵀ * energyXMat A (Ahat ω) ^ k * S).trace := by
    funext ω
    rw [Polynomial.aeval_eq_sum_range]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rw [hpoly]
  exact integrable_finsetSum _ fun k _ ↦ (hint_pow k).const_mul _

private lemma aeval_eq_spectral_diagonal_sh {X : Matrix ι ι ℝ} (hX : X.IsHermitian)
    (p : Polynomial ℝ) :
    Polynomial.aeval X p =
      (hX.eigenvectorUnitary : Matrix ι ι ℝ) * diagonal (fun i ↦ p.eval (hX.eigenvalues i)) *
        star (hX.eigenvectorUnitary : Matrix ι ι ℝ) := by
  let U : Matrix ι ι ℝ := hX.eigenvectorUnitary
  have hU_mul : star U * U = 1 := Unitary.coe_star_mul_self hX.eigenvectorUnitary
  have hU_mul2 : U * star U = 1 := Unitary.coe_mul_star_self hX.eigenvectorUnitary
  have hspec : X = U * diagonal (hX.eigenvalues) * star U := by
    have h := hX.spectral_theorem
    simpa only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp] using h
  have hpow : ∀ k : ℕ, X ^ k = U * diagonal (fun i ↦ hX.eigenvalues i ^ k) * star U := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero]
      have hd : diagonal (fun _ : ι ↦ (1 : ℝ)) = 1 := diagonal_one
      rw [hd, Matrix.mul_one, hU_mul2]
    | succ k ih =>
      rw [pow_succ, ih]
      conv_lhs => enter [2]; rw [hspec]
      calc (U * diagonal (fun i ↦ hX.eigenvalues i ^ k) * star U) *
            (U * diagonal hX.eigenvalues * star U)
          = U * (diagonal (fun i ↦ hX.eigenvalues i ^ k) *
              ((star U * U) * diagonal hX.eigenvalues)) * star U := by simp only [Matrix.mul_assoc]
        _ = U * (diagonal (fun i ↦ hX.eigenvalues i ^ k) * diagonal hX.eigenvalues) * star U := by
              rw [hU_mul, Matrix.one_mul]
        _ = U * diagonal (fun i ↦ hX.eigenvalues i ^ (k + 1)) * star U := by
              rw [diagonal_mul_diagonal]
              rfl
  refine Polynomial.induction_on' p (fun p q hp hq ↦ ?_) (fun n a ↦ ?_)
  · simp only [map_add, hp, hq, eval_add]
    rw [← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]
  · simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, hpow,
      eval_monomial]
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
    rfl

private lemma trace_aeval_spectral_weights {A Ahat : Matrix ι ι ℝ} (hA : A.PosDef)
    (hAhat : Ahat.PosDef) (h2A : (2 • A - Ahat).PosDef) (S : Matrix ι ι ℝ) :
    let X := energyXMat A Ahat
    let B := (CFC.sqrt A)⁻¹ * Ahat * (CFC.sqrt A)⁻¹
    let hX := energyXMat_isHermitian (Y := A) hAhat.isHermitian
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∀ i, |hX.eigenvalues i| < 1) ∧
      (∑ i, w i = (Sᵀ * S).trace) ∧
      (∀ p : Polynomial ℝ, (Sᵀ * Polynomial.aeval X p * S).trace =
        ∑ i, w i * p.eval (hX.eigenvalues i)) ∧
      ((Sᵀ * B⁻¹ * S).trace = ∑ i, w i * (1 - hX.eigenvalues i)⁻¹) ∧
      ((Sᵀ * B⁻¹ ^ 2 * S).trace = ∑ i, w i * (1 - hX.eigenvalues i)⁻¹ ^ 2) := by
  intro X B hX
  let U : Matrix ι ι ℝ := hX.eigenvectorUnitary
  let M_mat : Matrix ι ι ℝ := (star U) * S
  let w : ι → ℝ := fun i ↦ ∑ l : ι, M_mat i l ^ 2
  have hw_nn : ∀ i, 0 ≤ w i := fun i ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hU_star : star U = Uᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hconj_tr : ∀ d : ι → ℝ,
      (Sᵀ * (U * diagonal d * star U) * S).trace = ∑ i, w i * d i := fun d ↦ by
    have hM_tr : M_matᵀ = Sᵀ * U := by
      simp only [M_mat, transpose_mul, hU_star, transpose_transpose]
    have hconj : Sᵀ * (U * diagonal d * star U) * S = M_matᵀ * diagonal d * M_mat := by
      calc _ = (Sᵀ * U) * diagonal d * ((star U) * S) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hM_tr]
    rw [hconj, trace]
    simp only [diag_apply, Matrix.mul_apply, diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, transpose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have htr_poly : ∀ p : Polynomial ℝ,
      (Sᵀ * Polynomial.aeval X p * S).trace = ∑ i, w i * p.eval (hX.eigenvalues i) :=
    fun p ↦ by rw [aeval_eq_spectral_diagonal_sh hX p]; exact hconj_tr _
  have hsum_w : ∑ i, w i = (Sᵀ * S).trace := by
    have h1 := htr_poly 1
    simpa only [map_one, Matrix.mul_one, eval_one, mul_one] using h1.symm
  have heig_lt : ∀ i, |hX.eigenvalues i| < 1 := by
    intro i
    have hlt := l2_opNorm_energyXMat_lt_one hAhat hA h2A
    have hle : |hX.eigenvalues i| ≤ ‖X‖ := by
      rw [hX.l2_opNorm_eq_norm_eigenvalues, ← Real.norm_eq_abs]
      exact norm_le_pi_norm hX.eigenvalues i
    exact lt_of_le_of_lt hle hlt
  have hU_mul : star U * U = 1 := Unitary.coe_star_mul_self hX.eigenvectorUnitary
  have hU_mul2 : U * star U = 1 := Unitary.coe_mul_star_self hX.eigenvectorUnitary
  have hB_eq : B = 1 - X := by simp only [X, B, energyXMat_def, sub_sub_cancel]
  have hB_inv : B⁻¹ = U * diagonal (fun i ↦ (1 - hX.eigenvalues i)⁻¹) * star U := by
    have hB_diag : B = U * diagonal (fun i ↦ 1 - hX.eigenvalues i) * star U := by
      have h := aeval_eq_spectral_diagonal_sh hX (1 - Polynomial.X)
      simp only [map_sub, map_one, aeval_X, eval_sub, eval_one, eval_X] at h
      rw [hB_eq]; exact h
    apply Matrix.inv_eq_right_inv
    rw [hB_diag]
    calc (U * diagonal (fun i ↦ 1 - hX.eigenvalues i) * star U) *
          (U * diagonal (fun i ↦ (1 - hX.eigenvalues i)⁻¹) * star U)
        = U * (diagonal (fun i ↦ 1 - hX.eigenvalues i) *
            ((star U * U) * diagonal (fun i ↦ (1 - hX.eigenvalues i)⁻¹))) * star U := by
          simp only [Matrix.mul_assoc]
      _ = U * (diagonal (fun i ↦ 1 - hX.eigenvalues i) *
            diagonal (fun i ↦ (1 - hX.eigenvalues i)⁻¹)) * star U := by
          rw [hU_mul, Matrix.one_mul]
      _ = U * 1 * star U := by
          rw [diagonal_mul_diagonal]
          have h1 : diagonal (fun i ↦ (1 - hX.eigenvalues i) *
              (1 - hX.eigenvalues i)⁻¹) = 1 := by
            rw [← diagonal_one]; congr 1; ext i
            have hlt1 : hX.eigenvalues i < 1 := (abs_lt.mp (heig_lt i)).2
            exact mul_inv_cancel₀ (sub_ne_zero.mpr hlt1.ne')
          rw [h1]
      _ = 1 := by rw [Matrix.mul_one, hU_mul2]
  have htr_Binv : (Sᵀ * B⁻¹ * S).trace = ∑ i, w i * (1 - hX.eigenvalues i)⁻¹ := by
    rw [hB_inv, hconj_tr]
  have htr_Binv2 : (Sᵀ * B⁻¹ ^ 2 * S).trace = ∑ i, w i * (1 - hX.eigenvalues i)⁻¹ ^ 2 := by
    have hB2 : B⁻¹ ^ 2 = U * diagonal (fun i ↦ (1 - hX.eigenvalues i)⁻¹ ^ 2) * star U := by
      rw [sq, hB_inv]
      calc (U * diagonal (fun i ↦ (1 - hX.eigenvalues i)⁻¹) * star U) *
            (U * diagonal (fun i ↦ (1 - hX.eigenvalues i)⁻¹) * star U)
          = U * (diagonal (fun i ↦ (1 - hX.eigenvalues i)⁻¹) *
              ((star U * U) * diagonal (fun i ↦ (1 - hX.eigenvalues i)⁻¹))) * star U := by
            simp only [Matrix.mul_assoc]
        _ = U * (diagonal (fun i ↦ (1 - hX.eigenvalues i)⁻¹) *
              diagonal (fun i ↦ (1 - hX.eigenvalues i)⁻¹)) * star U := by
            rw [hU_mul, Matrix.one_mul]
        _ = U * diagonal (fun i ↦ (1 - hX.eigenvalues i)⁻¹ ^ 2) * star U := by
            rw [diagonal_mul_diagonal]
            have hd : diagonal (fun i ↦ (1 - hX.eigenvalues i)⁻¹ *
                (1 - hX.eigenvalues i)⁻¹) =
                diagonal (fun i ↦ (1 - hX.eigenvalues i)⁻¹ ^ 2) := by
              congr 1; ext i; rw [sq]
            rw [hd]
    rw [hB2, hconj_tr]
  exact ⟨w, hw_nn, heig_lt, hsum_w, htr_poly, htr_Binv, htr_Binv2⟩

omit [DecidableEq ι] in
private lemma trace_sandwich_nonneg_sh {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (S : Matrix ι ι ℝ) :
    0 ≤ (Sᵀ * M * S).trace := by
  have hconj : (Sᵀ * M * S).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hM.conjTranspose_mul_mul_same S
  exact hconj.trace_nonneg

private lemma trace_S_sq_pos {A L : Matrix ι ι ℝ} (hA : A.PosDef) (hL : L.PosSemidef)
    (hL_ne : L ≠ 0) :
    let S := (CFC.sqrt A)⁻¹ * CFC.sqrt L
    0 < (Sᵀ * S).trace := by
  intro S
  have hS_ne : S ≠ 0 := fun h0 ↦ hL_ne <| by
    have h1 : CFC.sqrt A * S = 0 := by rw [h0, Matrix.mul_zero]
    have h2 : CFC.sqrt L = 0 := by
      simpa only [S, ← Matrix.mul_assoc, sqrt_mul_inv_sqrt_sh hA, Matrix.one_mul] using h1
    have hsq := CFC.sqrt_mul_sqrt_self L hL.nonneg
    rw [h2, Matrix.zero_mul] at hsq
    exact hsq.symm
  have hne_entry : ∃ i j, S i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hS_ne (Matrix.ext h)
  obtain ⟨k₀, i₀, hki⟩ := hne_entry
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun k _ ↦ mul_self_nonneg _)
    ⟨i₀, Finset.mem_univ _, Finset.sum_pos' (fun k _ ↦ mul_self_nonneg _)
      ⟨k₀, Finset.mem_univ _, mul_self_pos.mpr hki⟩⟩

private lemma integrable_energy_denom_trace {D : Measure Ω}
    {A : Matrix ι ι ℝ} {Ahat : Ω → Matrix ι ι ℝ}
    (hAhat_inv_memLp : ∀ i j, MemLp (fun ω ↦ (Ahat ω)⁻¹ i j) 2 D) (L : Matrix ι ι ℝ) :
    Integrable (fun ω ↦
      (CFC.sqrt L * (Ahat ω)⁻¹ * A * (Ahat ω)⁻¹ * CFC.sqrt L).trace) D := by
  have hL1 : ∀ i j, MemLp (fun ω ↦ (CFC.sqrt L * (Ahat ω)⁻¹) i j) 2 D := fun i j ↦ by
    simp only [Matrix.mul_apply]
    exact memLp_finsetSum _ fun l _ ↦ (hAhat_inv_memLp l j).const_mul _
  have hL2 : ∀ i j, MemLp (fun ω ↦ (CFC.sqrt L * (Ahat ω)⁻¹ * A) i j) 2 D := fun i j ↦ by
    simp only [Matrix.mul_apply]
    exact memLp_finsetSum _ fun l _ ↦ (hL1 i l).mul_const _
  have hR : ∀ i j, MemLp (fun ω ↦ ((Ahat ω)⁻¹ * CFC.sqrt L) i j) 2 D := fun i j ↦ by
    simp only [Matrix.mul_apply]
    exact memLp_finsetSum _ fun l _ ↦ (hAhat_inv_memLp i l).mul_const _
  have hpt : (fun ω ↦ (CFC.sqrt L * (Ahat ω)⁻¹ * A * (Ahat ω)⁻¹ * CFC.sqrt L).trace) =
      fun ω ↦ ∑ i : ι, ∑ k : ι,
        (CFC.sqrt L * (Ahat ω)⁻¹ * A) i k * ((Ahat ω)⁻¹ * CFC.sqrt L) k i := by
    funext ω
    rw [show CFC.sqrt L * (Ahat ω)⁻¹ * A * (Ahat ω)⁻¹ * CFC.sqrt L =
      (CFC.sqrt L * (Ahat ω)⁻¹ * A) * ((Ahat ω)⁻¹ * CFC.sqrt L) by simp only [Matrix.mul_assoc]]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [hpt]
  exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun k _ ↦
    (hL2 i k).integrable_mul (hR k i)

end Helpers

/-! ### 1. Probe-Vector Trace Identity (Repaired L681 / L792) -/

section ProbeVectorIdentity

variable {Ω ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]

/-- Matrix power conjugation identity:
$\mathbf{A}^{-1/2} \hat{\mathbf{X}}^k \mathbf{A}^{-1/2} =
\mathbf{A}^{-1} (-(\hat{\mathbf{A}} - \mathbf{A}) \mathbf{A}^{-1})^k$. -/
theorem invSqrt_mul_energyXMat_pow_mul_invSqrt {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (Ahat : Matrix ι ι ℝ) (k : ℕ) :
    (CFC.sqrt A)⁻¹ * energyXMat A Ahat ^ k * (CFC.sqrt A)⁻¹ =
      A⁻¹ * (-(Ahat - A) * A⁻¹) ^ k := by
  have hpow : ∀ m : ℕ, energyXMat A Ahat ^ m * (CFC.sqrt A)⁻¹ =
      (CFC.sqrt A)⁻¹ * (-(Ahat - A) * A⁻¹) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', pow_succ', Matrix.mul_assoc, ih, energyXMat_eq_neg_conj_sub hA Ahat]
      calc -((CFC.sqrt A)⁻¹ * (Ahat - A) * (CFC.sqrt A)⁻¹) *
            ((CFC.sqrt A)⁻¹ * (-(Ahat - A) * A⁻¹) ^ m)
          = (CFC.sqrt A)⁻¹ * (-(Ahat - A)) * ((CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹) *
              (-(Ahat - A) * A⁻¹) ^ m := by
              simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
        _ = (CFC.sqrt A)⁻¹ * (-(Ahat - A) * A⁻¹ * (-(Ahat - A) * A⁻¹) ^ m) := by
              rw [inv_sqrt_mul_inv_sqrt_sh hA]; simp only [Matrix.mul_assoc]
  rw [Matrix.mul_assoc, hpow k, ← Matrix.mul_assoc, inv_sqrt_mul_inv_sqrt_sh hA]

/-- Pointwise probe-vector trace identity (repaired lines 681 and 792):
$\hat{\mathbf{q}}^T \mathbf{A}^{-1} (-(\hat{\mathbf{A}} - \mathbf{A}) \mathbf{A}^{-1})^k
\hat{\mathbf{q}} = (\mathbf{A}^{-1/2}\hat{\mathbf{q}})^T \hat{\mathbf{X}}^k
(\mathbf{A}^{-1/2}\hat{\mathbf{q}})$. -/
theorem energy_trace_probe_eq {A : Matrix ι ι ℝ} (hA : A.PosDef) (Ahat : Matrix ι ι ℝ)
    (q : ι → ℝ) (k : ℕ) :
    q ⬝ᵥ ((A⁻¹ * (-(Ahat - A) * A⁻¹) ^ k) *ᵥ q) =
      ((CFC.sqrt A)⁻¹ *ᵥ q) ⬝ᵥ (energyXMat A Ahat ^ k *ᵥ ((CFC.sqrt A)⁻¹ *ᵥ q)) := by
  have hSAinv : ((CFC.sqrt A)⁻¹)ᵀ = (CFC.sqrt A)⁻¹ :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.inv.isSymm
  rw [← invSqrt_mul_energyXMat_pow_mul_invSqrt hA Ahat k, Matrix.mul_assoc, ← mulVec_mulVec,
    ← mulVec_mulVec, dotProduct_mulVec]
  conv_lhs => enter [1, 2]; rw [← hSAinv]
  rw [vecMul_transpose]

/-- Expectation of the probe-vector polynomial trace over `q ~ Q` with `autoCorMatrix Q = L`:
for any window `w : ℕ → ℝ` supported on `k < M` and `S = A⁻¹/² L¹/²`,
$\mathbb{E}_Q\bigl[\sum_{k < M} w(k)\, \hat{\mathbf{q}}^T \mathbf{A}^{-1}
(-(\hat{\mathbf{A}} - \mathbf{A})\mathbf{A}^{-1})^k \hat{\mathbf{q}}\bigr] =
\mathrm{tr}\bigl(\mathbf{S}^T \bigl(\sum_{k < M} w(k)\, \hat{\mathbf{X}}^k\bigr) \mathbf{S}\bigr)$.
-/
theorem integral_probe_window_eq_trace {A L : Matrix ι ι ℝ} (hA : A.PosDef) (hL : L.PosSemidef)
    {Q : Measure (EuclideanSpace ℝ ι)} (hQ_mem : MemLp id 2 Q) (hQ : autoCorMatrix Q = L)
    (Ahat : Matrix ι ι ℝ) (M : ℕ) (w : ℕ → ℝ) :
    let S := (CFC.sqrt A)⁻¹ * CFC.sqrt L
    ∫ q : EuclideanSpace ℝ ι,
        ∑ k ∈ Finset.range M,
          w k * (q.ofLp ⬝ᵥ ((A⁻¹ * (-(Ahat - A) * A⁻¹) ^ k) *ᵥ q.ofLp)) ∂Q =
      (Sᵀ * Polynomial.aeval (energyXMat A Ahat)
        (∑ k ∈ Finset.range M, C (w k) * X ^ k) * S).trace := by
  intro S
  have hSL : (CFC.sqrt L)ᵀ = CFC.sqrt L :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg L)).isHermitian.isSymm
  have hSAinv : ((CFC.sqrt A)⁻¹)ᵀ = (CFC.sqrt A)⁻¹ :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.inv.isSymm
  have hS_t : Sᵀ = CFC.sqrt L * (CFC.sqrt A)⁻¹ := by
    simp only [S, Matrix.transpose_mul, hSL, hSAinv]
  have hmat : Sᵀ * Polynomial.aeval (energyXMat A Ahat) (∑ k ∈ Finset.range M, C (w k) * X ^ k) *
      S = CFC.sqrt L *
        (∑ k ∈ Finset.range M, w k • (A⁻¹ * (-(Ahat - A) * A⁻¹) ^ k)) * CFC.sqrt L := by
    rw [hS_t, map_sum, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [map_mul, aeval_C, aeval_X_pow, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, Matrix.mul_smul]
    congr 1
    calc CFC.sqrt L * (CFC.sqrt A)⁻¹ * energyXMat A Ahat ^ k * ((CFC.sqrt A)⁻¹ * CFC.sqrt L)
        = CFC.sqrt L * ((CFC.sqrt A)⁻¹ * energyXMat A Ahat ^ k * (CFC.sqrt A)⁻¹) * CFC.sqrt L := by
            simp only [Matrix.mul_assoc]
      _ = CFC.sqrt L * (A⁻¹ * (-(Ahat - A) * A⁻¹) ^ k) * CFC.sqrt L := by
            rw [invSqrt_mul_energyXMat_pow_mul_invSqrt hA Ahat k]
  rw [hmat, trace_conjSqrt_mul_eq_integral_quadForm hL hQ_mem hQ]
  refine integral_congr_ae (.of_forall fun q ↦ ?_)
  simp only [quadForm_def, Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum,
    dotProduct_smul, smul_eq_mul]

end ProbeVectorIdentity

/-! ### 2. Soft-Windowed Truncated Energy-Norm Augmentation (`\label{thm:eag}`) -/

section SoftTruncated

variable {Ω ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]

/-- Soft-windowed numerator expectation $\mathbb{E}[\mathrm{tr}(\mathbf{S}^T
\Omega^N(\hat{\mathbf{X}}) \mathbf{S})]$ (`\label{eq:truncFacSimple}`, line 719). -/
@[expose] def softTruncNum (D : Measure Ω) (A : Matrix ι ι ℝ) (Ahat : Ω → Matrix ι ι ℝ)
    (L : Matrix ι ι ℝ) (N : ℕ) : ℝ :=
  let S := (CFC.sqrt A)⁻¹ * CFC.sqrt L
  ∫ ω, (Sᵀ * Polynomial.aeval (energyXMat A (Ahat ω)) (softGenPolyNum N) * S).trace ∂D

lemma softTruncNum_def (D : Measure Ω) (A : Matrix ι ι ℝ) (Ahat : Ω → Matrix ι ι ℝ)
    (L : Matrix ι ι ℝ) (N : ℕ) :
    softTruncNum D A Ahat L N =
      ∫ ω, (((CFC.sqrt A)⁻¹ * CFC.sqrt L)ᵀ *
        Polynomial.aeval (energyXMat A (Ahat ω)) (softGenPolyNum N) *
        ((CFC.sqrt A)⁻¹ * CFC.sqrt L)).trace ∂D := rfl

/-- Soft-windowed denominator expectation $\mathbb{E}[\mathrm{tr}(\mathbf{S}^T
\Omega_*^N(\hat{\mathbf{X}}) \mathbf{S})]$ (`\label{eq:truncFacSimple}`, line 719). -/
@[expose] def softTruncDenom (D : Measure Ω) (A : Matrix ι ι ℝ) (Ahat : Ω → Matrix ι ι ℝ)
    (L : Matrix ι ι ℝ) (N : ℕ) : ℝ :=
  let S := (CFC.sqrt A)⁻¹ * CFC.sqrt L
  ∫ ω, (Sᵀ * Polynomial.aeval (energyXMat A (Ahat ω)) (softGenPolyDenom N) * S).trace ∂D

lemma softTruncDenom_def (D : Measure Ω) (A : Matrix ι ι ℝ) (Ahat : Ω → Matrix ι ι ℝ)
    (L : Matrix ι ι ℝ) (N : ℕ) :
    softTruncDenom D A Ahat L N =
      ∫ ω, (((CFC.sqrt A)⁻¹ * CFC.sqrt L)ᵀ *
        Polynomial.aeval (energyXMat A (Ahat ω)) (softGenPolyDenom N) *
        ((CFC.sqrt A)⁻¹ * CFC.sqrt L)).trace ∂D := rfl

/-- Soft-windowed truncated augmentation factor $\beta_N$ (`\label{thm:eag}`, line 719). -/
@[expose] def softTruncFac (D : Measure Ω) (A : Matrix ι ι ℝ) (Ahat : Ω → Matrix ι ι ℝ)
    (L : Matrix ι ι ℝ) (N : ℕ) : ℝ :=
  softTruncNum D A Ahat L N / softTruncDenom D A Ahat L N

lemma softTruncFac_def (D : Measure Ω) (A : Matrix ι ι ℝ) (Ahat : Ω → Matrix ι ι ℝ)
    (L : Matrix ι ι ℝ) (N : ℕ) :
    softTruncFac D A Ahat L N =
      softTruncNum D A Ahat L N / softTruncDenom D A Ahat L N := rfl

/-- Probe-vector representation of `softTruncFac` for all `N ≥ 1` (repaired line 792). -/
theorem softTruncFac_eq_probe {D : Measure Ω} {A L : Matrix ι ι ℝ} (hA : A.PosDef)
    (hL : L.PosSemidef) {Ahat : Ω → Matrix ι ι ℝ} {Q : Measure (EuclideanSpace ℝ ι)}
    (hQ_mem : MemLp id 2 Q) (hQ : autoCorMatrix Q = L) {N : ℕ} (hN : 1 ≤ N) :
    softTruncFac D A Ahat L N =
      (∫ ω, ∫ q : EuclideanSpace ℝ ι,
          ∑ k ∈ Finset.range (2 * N + 1),
            softWindowNum N k *
              (q.ofLp ⬝ᵥ ((A⁻¹ * (-(Ahat ω - A) * A⁻¹) ^ k) *ᵥ q.ofLp)) ∂Q ∂D) /
      (∫ ω, ∫ q : EuclideanSpace ℝ ι,
          ∑ k ∈ Finset.range (2 * N + 1),
            softWindowDenom N k *
              (q.ofLp ⬝ᵥ ((A⁻¹ * (-(Ahat ω - A) * A⁻¹) ^ k) *ᵥ q.ofLp)) ∂Q ∂D) := by
  rw [softTruncFac_def, softTruncNum_def, softTruncDenom_def,
    softGenPolyNum_eq_sum_window hN, softGenPolyDenom_eq_sum_window hN]
  congr 1
  · refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    exact (integral_probe_window_eq_trace hA hL hQ_mem hQ (Ahat ω) (2 * N + 1)
      (softWindowNum N)).symm
  · refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    exact (integral_probe_window_eq_trace hA hL hQ_mem hQ (Ahat ω) (2 * N + 1)
      (softWindowDenom N)).symm

/-- Monotonicity and `[0, 1]` bounds for `softTruncFac` (`\label{thm:eag}`, lines 735–769). -/
theorem softTruncFac_monotone_and_mem_Icc {D : Measure Ω} [IsProbabilityMeasure D]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {Ahat : Ω → Matrix ι ι ℝ}
    (hAhat_ae : ∀ᵐ ω ∂D, (Ahat ω).PosDef)
    (hAhat_lt : ∀ᵐ ω ∂D, (2 • A - Ahat ω).PosDef)
    (hAhat_meas : ∀ i j, AEStronglyMeasurable (fun ω ↦ Ahat ω i j) D)
    (hE_le : expectedMatrix D Ahat ≤ A)
    {L : Matrix ι ι ℝ} (hL : L.PosSemidef) (hL_ne : L ≠ 0) :
    Monotone (softTruncFac D A Ahat L) ∧
      ∀ N, 0 ≤ softTruncFac D A Ahat L N ∧ softTruncFac D A Ahat L N ≤ 1 := by
  set S : Matrix ι ι ℝ := (CFC.sqrt A)⁻¹ * CFC.sqrt L
  let a : ℕ → ℝ := fun j ↦
    ∫ ω, (Sᵀ * Polynomial.aeval (energyXMat A (Ahat ω)) (softPrimmNum j) * S).trace ∂D
  let b : ℕ → ℝ := fun j ↦
    ∫ ω, (Sᵀ * Polynomial.aeval (energyXMat A (Ahat ω)) (softPrimmDenom j) * S).trace ∂D
  have hNum_sum : ∀ N, softTruncNum D A Ahat L N = ∑ j ∈ Finset.range (N + 1), a j := by
    intro N
    rw [softTruncNum_def]
    have hpt : (fun ω ↦ (Sᵀ * Polynomial.aeval (energyXMat A (Ahat ω)) (softGenPolyNum N) *
        S).trace) = fun ω ↦ ∑ j ∈ Finset.range (N + 1),
          (Sᵀ * Polynomial.aeval (energyXMat A (Ahat ω)) (softPrimmNum j) * S).trace := by
      funext ω
      simp only [softGenPolyNum_def, map_sum, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
    rw [hpt, integral_finsetSum _ fun j _ ↦
      integrable_trace_aeval_poly hA hAhat_ae hAhat_lt hAhat_meas S (softPrimmNum j)]
  have hDen_sum : ∀ N, softTruncDenom D A Ahat L N = ∑ j ∈ Finset.range (N + 1), b j := by
    intro N
    rw [softTruncDenom_def]
    have hpt : (fun ω ↦ (Sᵀ * Polynomial.aeval (energyXMat A (Ahat ω)) (softGenPolyDenom N) *
        S).trace) = fun ω ↦ ∑ j ∈ Finset.range (N + 1),
          (Sᵀ * Polynomial.aeval (energyXMat A (Ahat ω)) (softPrimmDenom j) * S).trace := by
      funext ω
      simp only [softGenPolyDenom_def, map_sum, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
    rw [hpt, integral_finsetSum _ fun j _ ↦
      integrable_trace_aeval_poly hA hAhat_ae hAhat_lt hAhat_meas S (softPrimmDenom j)]
  have ha0 : a 0 = 0 := by
    simp only [a, softPrimmNum_zero, map_zero, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.trace_zero, integral_zero]
  have hb0_pos : 0 < b 0 := by
    simp only [b, softPrimmDenom_zero, map_one, Matrix.mul_one, integral_const,
      probReal_univ, one_smul]
    exact trace_S_sq_pos hA hL hL_ne
  have ha_ratio : ∀ j, 1 ≤ j → a j = ((2 * (j : ℝ) - 1) / (2 * (j : ℝ))) * b j := by
    intro j hj
    simp only [a, b, softPrimmNum_eq_ratio_mul_denom hj, map_mul, aeval_C,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul, integral_const_mul]
  have hb_nn : ∀ j, 0 ≤ b j := by
    intro j
    rcases j with _ | j
    · exact hb0_pos.le
    · rcases j with _ | m
      · -- j = 1: b 1 = 2 * E[tr(Sᵀ X S)] + E[tr(Sᵀ X² S)] ≥ 0
        have hX1_int := integrable_energyXMat_pow hA hAhat_ae hAhat_lt hAhat_meas 1
        have hpt : (fun ω ↦ (Sᵀ * Polynomial.aeval (energyXMat A (Ahat ω)) (softPrimmDenom 1) *
            S).trace) = fun ω ↦ 2 * (Sᵀ * energyXMat A (Ahat ω) * S).trace +
              (Sᵀ * energyXMat A (Ahat ω) ^ 2 * S).trace := by
          funext ω
          simp only [softPrimmDenom_one, map_add, map_mul, aeval_C, aeval_X, map_pow,
            Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.mul_add,
            Matrix.add_mul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
        have htr1_int : Integrable (fun ω ↦ (Sᵀ * energyXMat A (Ahat ω) * S).trace) D := by
          have h := integrable_trace_aeval_poly hA hAhat_ae hAhat_lt hAhat_meas S Polynomial.X
          simpa only [aeval_X] using h
        have htr2_int : Integrable (fun ω ↦ (Sᵀ * energyXMat A (Ahat ω) ^ 2 * S).trace) D := by
          have h := integrable_trace_aeval_poly hA hAhat_ae hAhat_lt hAhat_meas S
            (Polynomial.X ^ 2)
          simpa only [map_pow, aeval_X] using h
        have hterm2_nn : 0 ≤ ∫ ω, (Sᵀ * energyXMat A (Ahat ω) ^ 2 * S).trace ∂D := by
          refine integral_nonneg_of_ae (hAhat_ae.mono fun ω hω ↦ ?_)
          have hXh : (energyXMat A (Ahat ω)).IsHermitian :=
            energyXMat_isHermitian hω.isHermitian
          have hsq_psd : (energyXMat A (Ahat ω) ^ 2).PosSemidef := by
            rw [sq]
            simpa only [hXh.eq] using
              Matrix.posSemidef_conjTranspose_mul_self (energyXMat A (Ahat ω))
          exact trace_sandwich_nonneg_sh hsq_psd S
        have hAhat_int : ∀ i j, Integrable (fun ω ↦ Ahat ω i j) D := by
          intro i j
          have hmat : ∀ ω, Ahat ω = CFC.sqrt A * (1 - energyXMat A (Ahat ω)) * CFC.sqrt A :=
            fun ω ↦ by
              rw [energyXMat_def, sub_sub_cancel]
              calc Ahat ω
                  = (CFC.sqrt A * (CFC.sqrt A)⁻¹) * Ahat ω * ((CFC.sqrt A)⁻¹ * CFC.sqrt A) := by
                      rw [sqrt_mul_inv_sqrt_sh hA, inv_sqrt_mul_sqrt_sh hA, Matrix.one_mul,
                        Matrix.mul_one]
                _ = CFC.sqrt A * ((CFC.sqrt A)⁻¹ * Ahat ω * (CFC.sqrt A)⁻¹) * CFC.sqrt A := by
                      simp only [Matrix.mul_assoc]
          have hptA : (fun ω ↦ Ahat ω i j) =
              fun ω ↦ (CFC.sqrt A * (1 - energyXMat A (Ahat ω)) * CFC.sqrt A) i j :=
            funext fun ω ↦ congrFun (congrFun (hmat ω) i) j
          rw [hptA]
          simp only [Matrix.mul_apply, Matrix.sub_apply, Finset.sum_mul]
          refine integrable_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun m _ ↦ ?_
          have h1m : Integrable (fun ω ↦ (1 : Matrix ι ι ℝ) m l - energyXMat A (Ahat ω) m l) D :=
            (integrable_const _).sub (by simpa only [pow_one] using hX1_int m l)
          exact (h1m.const_mul _).mul_const _
        have hEX_eq : expectedMatrix D (fun ω ↦ energyXMat A (Ahat ω)) =
            (CFC.sqrt A)⁻¹ * (A - expectedMatrix D Ahat) * (CFC.sqrt A)⁻¹ := by
          have hA_conj : (CFC.sqrt A)⁻¹ * A * (CFC.sqrt A)⁻¹ = 1 := by
            calc (CFC.sqrt A)⁻¹ * A * (CFC.sqrt A)⁻¹
                = (CFC.sqrt A)⁻¹ * (CFC.sqrt A * CFC.sqrt A) * (CFC.sqrt A)⁻¹ := by
                    rw [CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
              _ = ((CFC.sqrt A)⁻¹ * CFC.sqrt A) * (CFC.sqrt A * (CFC.sqrt A)⁻¹) := by
                    simp only [Matrix.mul_assoc]
              _ = 1 := by rw [inv_sqrt_mul_sqrt_sh hA, sqrt_mul_inv_sqrt_sh hA, Matrix.mul_one]
          rw [Matrix.mul_sub, Matrix.sub_mul, hA_conj]
          ext i j
          rw [expectedMatrix_apply, Matrix.sub_apply]
          have hpt_ij : (fun ω ↦ energyXMat A (Ahat ω) i j) =
              fun ω ↦ (1 : Matrix ι ι ℝ) i j -
                ((CFC.sqrt A)⁻¹ * Ahat ω * (CFC.sqrt A)⁻¹) i j := funext fun ω ↦ rfl
          have hconj_int : ∀ r s, Integrable (fun ω ↦
              ((CFC.sqrt A)⁻¹ * Ahat ω * (CFC.sqrt A)⁻¹) r s) D := fun r s ↦ by
            simp only [Matrix.mul_apply, Finset.sum_mul]
            exact integrable_finsetSum _ fun l _ ↦ integrable_finsetSum _ fun m _ ↦
              ((hAhat_int m l).const_mul _).mul_const _
          rw [hpt_ij, integral_sub (integrable_const _) (hconj_int i j), integral_const,
            probReal_univ, one_smul]
          congr 1
          have hL_int : ∀ r s, Integrable (fun ω ↦ ((CFC.sqrt A)⁻¹ * Ahat ω) r s) D := fun r s ↦ by
            simp only [Matrix.mul_apply]
            exact integrable_finsetSum _ fun l _ ↦ (hAhat_int l s).const_mul _
          rw [← expectedMatrix_apply, expectedMatrix_mul_right _ _ hL_int,
            expectedMatrix_mul_left _ _ hAhat_int]
        have hEX_psd : (expectedMatrix D (fun ω ↦ energyXMat A (Ahat ω))).PosSemidef := by
          rw [hEX_eq]
          have hdiff_psd : (A - expectedMatrix D Ahat).PosSemidef := Matrix.le_iff.mp hE_le
          have hSAinv : ((CFC.sqrt A)⁻¹)ᵀ = (CFC.sqrt A)⁻¹ :=
            (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.inv.isSymm
          simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hSAinv] using
            hdiff_psd.conjTranspose_mul_mul_same (CFC.sqrt A)⁻¹
        have hterm1_nn : 0 ≤ ∫ ω, (Sᵀ * energyXMat A (Ahat ω) * S).trace ∂D := by
          have hX_int : ∀ r s, Integrable (fun ω ↦ energyXMat A (Ahat ω) r s) D := fun r s ↦ by
            simpa only [pow_one] using hX1_int r s
          have hSX_int : ∀ r s, Integrable (fun ω ↦ (Sᵀ * energyXMat A (Ahat ω)) r s) D :=
            fun r s ↦ by
              simp only [Matrix.mul_apply]
              exact integrable_finsetSum _ fun l _ ↦ (hX_int l s).const_mul _
          have hSXS_int : ∀ r s, Integrable (fun ω ↦ (Sᵀ * energyXMat A (Ahat ω) * S) r s) D :=
            fun r s ↦ by
              simp only [Matrix.mul_apply]
              exact integrable_finsetSum _ fun l _ ↦ (hSX_int r l).mul_const _
          rw [← expectedMatrix_trace hSXS_int, expectedMatrix_mul_right _ _ hSX_int,
            expectedMatrix_mul_left _ _ hX_int]
          exact trace_sandwich_nonneg_sh hEX_psd S
        change 0 ≤ ∫ ω, (Sᵀ * Polynomial.aeval (energyXMat A (Ahat ω)) (softPrimmDenom 1) *
          S).trace ∂D
        rw [hpt, integral_add (htr1_int.const_mul 2) htr2_int, integral_const_mul]
        linarith
      · -- j = m + 2 ≥ 2: pointwise nonnegative by spectral decomposition
        refine integral_nonneg_of_ae ?_
        filter_upwards [hAhat_ae, hAhat_lt] with ω hω hlt
        obtain ⟨w, hw_nn, _, _, htr_poly, _, _⟩ := trace_aeval_spectral_weights hA hω hlt S
        rw [htr_poly]
        exact Finset.sum_nonneg fun i _ ↦
          mul_nonneg (hw_nn i) (softPrimmDenom_eval_nonneg (by omega) _)
  have hcross : ∀ k N, k < N → b N * a k ≤ a N * b k := by
    intro k N hkN
    have hN1 : 1 ≤ N := by omega
    rw [ha_ratio N hN1]
    rcases k with _ | k
    · rw [ha0, mul_zero]
      have hrat_nn : 0 ≤ (2 * (N : ℝ) - 1) / (2 * (N : ℝ)) := by
        have hN_ge : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
        exact div_nonneg (by linarith) (by positivity)
      exact mul_nonneg (mul_nonneg hrat_nn (hb_nn N)) hb0_pos.le
    · rw [ha_ratio (k + 1) (Nat.succ_pos k)]
      have hrat_le : (2 * ((k + 1 : ℕ) : ℝ) - 1) / (2 * ((k + 1 : ℕ) : ℝ)) ≤
          (2 * (N : ℝ) - 1) / (2 * (N : ℝ)) := by
        have hk_pos : (0 : ℝ) < 2 * ((k + 1 : ℕ) : ℝ) := by positivity
        have hN_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
        rw [div_le_div_iff₀ hk_pos hN_pos]
        have hkN_r : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkN.le
        nlinarith
      have hprod_nn : 0 ≤ b N * b (k + 1) := mul_nonneg (hb_nn N) (hb_nn (k + 1))
      calc b N * ((2 * ((k + 1 : ℕ) : ℝ) - 1) / (2 * ((k + 1 : ℕ) : ℝ)) * b (k + 1))
          = ((2 * ((k + 1 : ℕ) : ℝ) - 1) / (2 * ((k + 1 : ℕ) : ℝ))) * (b N * b (k + 1)) := by ring
        _ ≤ ((2 * (N : ℝ) - 1) / (2 * (N : ℝ))) * (b N * b (k + 1)) :=
              mul_le_mul_of_nonneg_right hrat_le hprod_nn
        _ = (2 * (N : ℝ) - 1) / (2 * (N : ℝ)) * b N * b (k + 1) := by ring
  have hmono_fn := monotone_partial_sum_ratio hb_nn hb0_pos hcross
  have hfac_eq : softTruncFac D A Ahat L =
      fun N ↦ (∑ j ∈ Finset.range (N + 1), a j) / (∑ j ∈ Finset.range (N + 1), b j) := by
    funext N; rw [softTruncFac_def, hNum_sum N, hDen_sum N]
  rw [hfac_eq]
  refine ⟨hmono_fn, fun N ↦ ?_⟩
  have hden_pos : 0 < ∑ j ∈ Finset.range (N + 1), b j :=
    lt_of_lt_of_le hb0_pos
      (Finset.single_le_sum (fun j _ ↦ hb_nn j) (Finset.mem_range.mpr (Nat.succ_pos N)))
  have ha_nn : ∀ j, 0 ≤ a j := by
    intro j
    rcases j with _ | j
    · rw [ha0]
    · rw [ha_ratio (j + 1) (Nat.succ_pos j)]
      have hrat_nn : 0 ≤ (2 * ((j + 1 : ℕ) : ℝ) - 1) / (2 * ((j + 1 : ℕ) : ℝ)) := by
        have h1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
        exact div_nonneg (by linarith) (by positivity)
      exact mul_nonneg hrat_nn (hb_nn (j + 1))
  have ha_le_b : ∀ j, a j ≤ b j := by
    intro j
    rcases j with _ | j
    · rw [ha0]; exact hb0_pos.le
    · rw [ha_ratio (j + 1) (Nat.succ_pos j)]
      have hrat_le : (2 * ((j + 1 : ℕ) : ℝ) - 1) / (2 * ((j + 1 : ℕ) : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hrat_le (hb_nn (j + 1))
  exact ⟨div_nonneg (Finset.sum_nonneg fun j _ ↦ ha_nn j) hden_pos.le,
    (div_le_one hden_pos).mpr (Finset.sum_le_sum fun j _ ↦ ha_le_b j)⟩

/-- Dominated convergence of `softTruncFac` to `energyOptRatio` (`\label{thm:eag}`, line 809). -/
theorem softTruncFac_tendsto {D : Measure Ω} [IsProbabilityMeasure D]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {Ahat : Ω → Matrix ι ι ℝ}
    (hAhat_ae : ∀ᵐ ω ∂D, (Ahat ω).PosDef)
    (hAhat_lt : ∀ᵐ ω ∂D, (2 • A - Ahat ω).PosDef)
    (hAhat_inv_memLp : ∀ i j, MemLp (fun ω ↦ (Ahat ω)⁻¹ i j) 2 D)
    {L : Matrix ι ι ℝ} (hL : L.PosSemidef) (hL_ne : L ≠ 0) :
    Tendsto (softTruncFac D A Ahat L) atTop (𝓝 (energyOptRatio D A Ahat L)) := by
  set S : Matrix ι ι ℝ := (CFC.sqrt A)⁻¹ * CFC.sqrt L
  have hAhat_meas := aestronglyMeasurable_of_inv_memLp hAhat_ae hAhat_inv_memLp
  have hden_int := integrable_energy_denom_trace hAhat_inv_memLp (A := A) L
  have hden_pos := integral_energy_denom_pos hA hAhat_ae hAhat_inv_memLp hL hL_ne
  let F : ℕ → Ω → ℝ := fun N ω ↦
    (Sᵀ * Polynomial.aeval (energyXMat A (Ahat ω)) (softGenPolyNum (N + 1)) * S).trace
  let G : ℕ → Ω → ℝ := fun N ω ↦
    (Sᵀ * Polynomial.aeval (energyXMat A (Ahat ω)) (softGenPolyDenom (N + 1)) * S).trace
  have hG_lim : Tendsto (fun N ↦ ∫ ω, G N ω ∂D) atTop
      (𝓝 (∫ ω, (CFC.sqrt L * (Ahat ω)⁻¹ * A * (Ahat ω)⁻¹ * CFC.sqrt L).trace ∂D)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun ω ↦ (CFC.sqrt L * (Ahat ω)⁻¹ * A * (Ahat ω)⁻¹ * CFC.sqrt L).trace)
      (fun N ↦ (integrable_trace_aeval_poly hA hAhat_ae hAhat_lt hAhat_meas S
        (softGenPolyDenom (N + 1))).aestronglyMeasurable)
      hden_int ?_ ?_
    · intro N
      filter_upwards [hAhat_ae, hAhat_lt] with ω hω hlt
      obtain ⟨w, hw_nn, heig, _, htr_poly, _, htr_Binv2⟩ :=
        trace_aeval_spectral_weights hA hω hlt S
      have hbridge := (energy_trace_eq_precond (L := L) hA hω).2
      rw [hbridge, htr_Binv2]
      change |((Sᵀ * Polynomial.aeval (energyXMat A (Ahat ω)) (softGenPolyDenom (N + 1)) *
        S).trace)| ≤ _
      rw [htr_poly, abs_of_nonneg (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (hw_nn i) (softGenPolyDenom_eval_nonneg (Nat.succ_pos N) _))]
      exact Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (softGenPolyDenom_eval_le (heig i) (Nat.succ_pos N)) (hw_nn i)
    · filter_upwards [hAhat_ae, hAhat_lt] with ω hω hlt
      obtain ⟨w, _, heig, _, htr_poly, _, htr_Binv2⟩ :=
        trace_aeval_spectral_weights hA hω hlt S
      have hbridge := (energy_trace_eq_precond (L := L) hA hω).2
      rw [hbridge, htr_Binv2]
      simp_rw [G, htr_poly]
      refine tendsto_finsetSum _ fun i _ ↦ ?_
      exact ((tendsto_softGenPolyDenom_eval (heig i)).comp (tendsto_add_atTop_nat 1)).const_mul _
  have hF_lim : Tendsto (fun N ↦ ∫ ω, F N ω ∂D) atTop
      (𝓝 (∫ ω, (CFC.sqrt L * (Ahat ω)⁻¹ * A * ((Ahat ω)⁻¹ - A⁻¹) * CFC.sqrt L).trace ∂D)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun ω ↦ (1 / 2 : ℝ) * (Sᵀ * S).trace +
        (CFC.sqrt L * (Ahat ω)⁻¹ * A * (Ahat ω)⁻¹ * CFC.sqrt L).trace)
      (fun N ↦ (integrable_trace_aeval_poly hA hAhat_ae hAhat_lt hAhat_meas S
        (softGenPolyNum (N + 1))).aestronglyMeasurable)
      ((integrable_const _).add hden_int) ?_ ?_
    · intro N
      filter_upwards [hAhat_ae, hAhat_lt] with ω hω hlt
      obtain ⟨w, hw_nn, heig, hsum_w, htr_poly, _, htr_Binv2⟩ :=
        trace_aeval_spectral_weights hA hω hlt S
      have hbridge := (energy_trace_eq_precond (L := L) hA hω).2
      rw [hbridge, htr_Binv2, ← hsum_w]
      change |((Sᵀ * Polynomial.aeval (energyXMat A (Ahat ω)) (softGenPolyNum (N + 1)) *
        S).trace)| ≤ _
      rw [htr_poly]
      calc |∑ i : ι, w i * (softGenPolyNum (N + 1)).eval _|
          ≤ ∑ i : ι, |w i * (softGenPolyNum (N + 1)).eval _| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : ι, w i * (1 / 2 + (1 - _)⁻¹ ^ 2) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [abs_mul, abs_of_nonneg (hw_nn i)]
              exact mul_le_mul_of_nonneg_left
                (abs_softGenPolyNum_eval_le (heig i) (Nat.succ_pos N)) (hw_nn i)
        _ = (1 / 2 : ℝ) * ∑ i : ι, w i + ∑ i : ι, w i * (1 - _)⁻¹ ^ 2 := by
              simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
              congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
    · filter_upwards [hAhat_ae, hAhat_lt] with ω hω hlt
      obtain ⟨w, _, heig, _, htr_poly, htr_Binv, htr_Binv2⟩ :=
        trace_aeval_spectral_weights hA hω hlt S
      have hbridge := energy_trace_eq_precond (L := L) hA hω
      let _ : Invertible A := hA.isUnit.invertible
      let lam : ι → ℝ := (energyXMat_isHermitian (Y := A) hω.isHermitian).eigenvalues
      have hdiff_eq : (CFC.sqrt L * (Ahat ω)⁻¹ * A * ((Ahat ω)⁻¹ - A⁻¹) * CFC.sqrt L).trace =
          ∑ i : ι, w i * ((1 - lam i)⁻¹ ^ 2 - (1 - lam i)⁻¹) := by
        have hsplit : CFC.sqrt L * (Ahat ω)⁻¹ * A * ((Ahat ω)⁻¹ - A⁻¹) * CFC.sqrt L =
            CFC.sqrt L * (Ahat ω)⁻¹ * A * (Ahat ω)⁻¹ * CFC.sqrt L -
              CFC.sqrt L * (Ahat ω)⁻¹ * CFC.sqrt L := by
          calc CFC.sqrt L * (Ahat ω)⁻¹ * A * ((Ahat ω)⁻¹ - A⁻¹) * CFC.sqrt L
              = CFC.sqrt L * (Ahat ω)⁻¹ * (A * (Ahat ω)⁻¹ - A * A⁻¹) * CFC.sqrt L := by
                  simp only [Matrix.mul_sub, Matrix.mul_assoc]
            _ = CFC.sqrt L * (Ahat ω)⁻¹ * (A * (Ahat ω)⁻¹ - 1) * CFC.sqrt L := by
                  rw [Matrix.mul_inv_of_invertible]
            _ = _ := by simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
        rw [hsplit, Matrix.trace_sub, hbridge.2, hbridge.1, htr_Binv2, htr_Binv,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hdiff_eq]
      simp_rw [F, htr_poly]
      refine tendsto_finsetSum _ fun i _ ↦ ?_
      exact ((tendsto_softGenPolyNum_eval (heig i)).comp (tendsto_add_atTop_nat 1)).const_mul _
  have hshift : Tendsto (fun N ↦ softTruncFac D A Ahat L (N + 1)) atTop
      (𝓝 (energyOptRatio D A Ahat L)) := by
    rw [energyOptRatio_def]
    exact hF_lim.div hG_lim hden_pos.ne'
  exact (tendsto_add_atTop_iff_nat 1).mp hshift

/-- General-`L` version of Theorem `\label{thm:eag}` (lines 785–810): for any nonzero PSD `L`,
the soft-windowed truncated factors `softTruncFac` satisfy the repaired probe-vector formula,
converge to `energyOptRatio`, and increase monotonically in `[0, energyOptRatio] ⊆ [0, 1]`. -/
theorem eag_theorem_general {D : Measure Ω} [IsProbabilityMeasure D]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {Ahat : Ω → Matrix ι ι ℝ}
    (hAhat_ae : ∀ᵐ ω ∂D, (Ahat ω).PosDef)
    (hAhat_lt : ∀ᵐ ω ∂D, (2 • A - Ahat ω).PosDef)
    (hAhat_inv_memLp : ∀ i j, MemLp (fun ω ↦ (Ahat ω)⁻¹ i j) 2 D)
    (hE_le : expectedMatrix D Ahat ≤ A)
    {L : Matrix ι ι ℝ} (hL : L.PosSemidef) (hL_ne : L ≠ 0)
    {Q : Measure (EuclideanSpace ℝ ι)} (hQ_mem : MemLp id 2 Q) (hQ : autoCorMatrix Q = L) :
    (∀ N, 1 ≤ N → softTruncFac D A Ahat L N =
      (∫ ω, ∫ q : EuclideanSpace ℝ ι,
          ∑ k ∈ Finset.range (2 * N + 1),
            softWindowNum N k *
              (q.ofLp ⬝ᵥ ((A⁻¹ * (-(Ahat ω - A) * A⁻¹) ^ k) *ᵥ q.ofLp)) ∂Q ∂D) /
      (∫ ω, ∫ q : EuclideanSpace ℝ ι,
          ∑ k ∈ Finset.range (2 * N + 1),
            softWindowDenom N k *
              (q.ofLp ⬝ᵥ ((A⁻¹ * (-(Ahat ω - A) * A⁻¹) ^ k) *ᵥ q.ofLp)) ∂Q ∂D)) ∧
    Tendsto (softTruncFac D A Ahat L) atTop (𝓝 (energyOptRatio D A Ahat L)) ∧
    Monotone (softTruncFac D A Ahat L) ∧
    (∀ N, 0 ≤ softTruncFac D A Ahat L N ∧
      softTruncFac D A Ahat L N ≤ energyOptRatio D A Ahat L) ∧
    energyOptRatio D A Ahat L ≤ 1 := by
  have hAhat_meas := aestronglyMeasurable_of_inv_memLp hAhat_ae hAhat_inv_memLp
  have ⟨hmono, hIcc⟩ := softTruncFac_monotone_and_mem_Icc hA hAhat_ae hAhat_lt hAhat_meas
    hE_le hL hL_ne
  have htend := softTruncFac_tendsto hA hAhat_ae hAhat_lt hAhat_inv_memLp hL hL_ne
  have hle_lim : ∀ N, softTruncFac D A Ahat L N ≤ energyOptRatio D A Ahat L := fun N ↦
    ge_of_tendsto htend (by filter_upwards [eventually_ge_atTop N] with M hM; exact hmono hM)
  have hlim_le_one : energyOptRatio D A Ahat L ≤ 1 :=
    le_of_tendsto htend (.of_forall fun N ↦ (hIcc N).2)
  exact ⟨fun N hN ↦ softTruncFac_eq_probe hA hL hQ_mem hQ hN, htend, hmono,
    fun N ↦ ⟨(hIcc N).1, hle_lim N⟩, hlim_le_one⟩

/-- **Theorem `\label{thm:eag}`** (lines 785–813): under `A ≻ 0`, `0 ≺ Ahat ≺ 2 A` a.s.,
`E[Ahat] ≤ A`, `Ahat⁻¹ ∈ L²`, prior `P` with `MemLp id 2 P`, PSD idempotent `C` (`C * C = C`,
e.g. `C = 1`) commuting with `R = autoCorMatrix P` with `L := C * R ≠ 0`, and probe distribution
`Q` with `autoCorMatrix Q = L`, the soft-windowed truncated factors `β_N = softTruncFac` satisfy:
1. Repaired probe-vector formula (line 792) for all `N ≥ 1`;
2. Convergence `β_N → β* = energyOptRatio D A Ahat L = optAugFacBayes`;
3. Monotone chain `0 ≤ β_1 ≤ β_2 ≤ ... ≤ β_N ≤ ... ≤ β* ≤ 1`;
4. Monotone energy-norm `bayesError` reduction chain
   `bayesError ... β* ≤ bayesError ... β_{N+1} ≤ bayesError ... β_N ≤ bayesError ... 0`. -/
theorem eag_theorem {P : Measure (EuclideanSpace ℝ ι)} (hP : MemLp id 2 P)
    {D : Measure Ω} [IsProbabilityMeasure D]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {Ahat : Ω → Matrix ι ι ℝ}
    (hAhat_ae : ∀ᵐ ω ∂D, (Ahat ω).PosDef)
    (hAhat_lt : ∀ᵐ ω ∂D, (2 • A - Ahat ω).PosDef)
    (hAhat_inv_memLp : ∀ i j, MemLp (fun ω ↦ (Ahat ω)⁻¹ i j) 2 D)
    (hE_le : expectedMatrix D Ahat ≤ A)
    {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (hC_idem : C * C = C)
    (hcomm : C * autoCorMatrix P = autoCorMatrix P * C)
    (hL_ne : C * autoCorMatrix P ≠ 0)
    {Q : Measure (EuclideanSpace ℝ ι)} (hQ_mem : MemLp id 2 Q)
    (hQ : autoCorMatrix Q = C * autoCorMatrix P) :
    let L := C * autoCorMatrix P
    let Khat : Ω → Matrix ι ι ℝ := fun ω ↦ (Ahat ω)⁻¹ * C
    let β := softTruncFac D A Ahat L
    let β_opt := energyOptRatio D A Ahat L
    (∀ N, 1 ≤ N → β N =
      (∫ ω, ∫ q : EuclideanSpace ℝ ι,
          ∑ k ∈ Finset.range (2 * N + 1),
            softWindowNum N k *
              (q.ofLp ⬝ᵥ ((A⁻¹ * (-(Ahat ω - A) * A⁻¹) ^ k) *ᵥ q.ofLp)) ∂Q ∂D) /
      (∫ ω, ∫ q : EuclideanSpace ℝ ι,
          ∑ k ∈ Finset.range (2 * N + 1),
            softWindowDenom N k *
              (q.ofLp ⬝ᵥ ((A⁻¹ * (-(Ahat ω - A) * A⁻¹) ^ k) *ᵥ q.ofLp)) ∂Q ∂D)) ∧
    β_opt = optAugFacBayes P D Ahat Khat A A ∧
    Tendsto β atTop (𝓝 β_opt) ∧
    Monotone β ∧
    (∀ N, 0 ≤ β N ∧ β N ≤ β_opt) ∧
    β_opt ≤ 1 ∧
    (∀ N, bayesError P D Ahat Khat A A β_opt ≤ bayesError P D Ahat Khat A A (β (N + 1)) ∧
      bayesError P D Ahat Khat A A (β (N + 1)) ≤ bayesError P D Ahat Khat A A (β N) ∧
      bayesError P D Ahat Khat A A (β N) ≤ bayesError P D Ahat Khat A A 0) := by
  intro L Khat β β_opt
  have hR := posSemidef_autoCorMatrix hP
  have hL := posSemidef_mul_of_commute hC hR hcomm
  have hgen := eag_theorem_general hA hAhat_ae hAhat_lt hAhat_inv_memLp hE_le hL hL_ne hQ_mem hQ
  have hopt_eq : β_opt = optAugFacBayes P D Ahat Khat A A :=
    (optAugFacBayes_energy_eq_energyOptRatio hP hAhat_ae hC hC_idem hcomm).symm
  have hant := bayesError_energy_antitoneOn_Iic hP hA hAhat_ae hAhat_inv_memLp hC hC_idem hcomm
    hL_ne
  refine ⟨hgen.1, hopt_eq, hgen.2.1, hgen.2.2.1, hgen.2.2.2.1, hgen.2.2.2.2, fun N ↦ ?_⟩
  have h0_mem : (0 : ℝ) ∈ Set.Iic β_opt :=
    (hgen.2.2.2.1 N).1.trans (hgen.2.2.2.1 N).2
  have hN_mem : β N ∈ Set.Iic β_opt := (hgen.2.2.2.1 N).2
  have hN1_mem : β (N + 1) ∈ Set.Iic β_opt := (hgen.2.2.2.1 (N + 1)).2
  exact ⟨hant hN1_mem le_rfl hN1_mem, hant hN_mem hN1_mem (hgen.2.2.1 (Nat.le_succ N)),
    hant h0_mem hN_mem (hgen.2.2.2.1 N).1⟩

end SoftTruncated

/-! ### 3. Hard-Windowed Truncated Energy-Norm Augmentation (`\label{sec:hardwindow}`) -/

section HardTruncated

variable {Ω ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]

/-- Hard-windowed numerator expectation (`\label{sec:hardwindow}`, lines 819–830). -/
@[expose] def hardTruncNum (D : Measure Ω) (A : Matrix ι ι ℝ) (Ahat : Ω → Matrix ι ι ℝ)
    (L : Matrix ι ι ℝ) (N : ℕ) : ℝ :=
  let S := (CFC.sqrt A)⁻¹ * CFC.sqrt L
  ∫ ω, (Sᵀ * Polynomial.aeval (energyXMat A (Ahat ω)) (hardGenPolyNum N) * S).trace ∂D

lemma hardTruncNum_def (D : Measure Ω) (A : Matrix ι ι ℝ) (Ahat : Ω → Matrix ι ι ℝ)
    (L : Matrix ι ι ℝ) (N : ℕ) :
    hardTruncNum D A Ahat L N =
      ∫ ω, (((CFC.sqrt A)⁻¹ * CFC.sqrt L)ᵀ *
        Polynomial.aeval (energyXMat A (Ahat ω)) (hardGenPolyNum N) *
        ((CFC.sqrt A)⁻¹ * CFC.sqrt L)).trace ∂D := rfl

/-- Hard-windowed denominator expectation (`\label{sec:hardwindow}`, lines 819–830). -/
@[expose] def hardTruncDenom (D : Measure Ω) (A : Matrix ι ι ℝ) (Ahat : Ω → Matrix ι ι ℝ)
    (L : Matrix ι ι ℝ) (N : ℕ) : ℝ :=
  let S := (CFC.sqrt A)⁻¹ * CFC.sqrt L
  ∫ ω, (Sᵀ * Polynomial.aeval (energyXMat A (Ahat ω)) (hardGenPolyDenom N) * S).trace ∂D

lemma hardTruncDenom_def (D : Measure Ω) (A : Matrix ι ι ℝ) (Ahat : Ω → Matrix ι ι ℝ)
    (L : Matrix ι ι ℝ) (N : ℕ) :
    hardTruncDenom D A Ahat L N =
      ∫ ω, (((CFC.sqrt A)⁻¹ * CFC.sqrt L)ᵀ *
        Polynomial.aeval (energyXMat A (Ahat ω)) (hardGenPolyDenom N) *
        ((CFC.sqrt A)⁻¹ * CFC.sqrt L)).trace ∂D := rfl

/-- Hard-windowed truncated augmentation factor $\beta_N^{\mathrm{T\text{-}EAG\text{-}H}}$
(`\label{sec:hardwindow}`, lines 819–830). -/
@[expose] def hardTruncFac (D : Measure Ω) (A : Matrix ι ι ℝ) (Ahat : Ω → Matrix ι ι ℝ)
    (L : Matrix ι ι ℝ) (N : ℕ) : ℝ :=
  hardTruncNum D A Ahat L N / hardTruncDenom D A Ahat L N

lemma hardTruncFac_def (D : Measure Ω) (A : Matrix ι ι ℝ) (Ahat : Ω → Matrix ι ι ℝ)
    (L : Matrix ι ι ℝ) (N : ℕ) :
    hardTruncFac D A Ahat L N =
      hardTruncNum D A Ahat L N / hardTruncDenom D A Ahat L N := rfl

/-- Probe-vector representation of `hardTruncFac` for all `N` (`\label{sec:hardwindow}`). -/
theorem hardTruncFac_eq_probe {D : Measure Ω} {A L : Matrix ι ι ℝ} (hA : A.PosDef)
    (hL : L.PosSemidef) {Ahat : Ω → Matrix ι ι ℝ} {Q : Measure (EuclideanSpace ℝ ι)}
    (hQ_mem : MemLp id 2 Q) (hQ : autoCorMatrix Q = L) (N : ℕ) :
    hardTruncFac D A Ahat L N =
      (∫ ω, ∫ q : EuclideanSpace ℝ ι,
          ∑ k ∈ Finset.range (2 * N + 1),
            hardWindowNum N k *
              (q.ofLp ⬝ᵥ ((A⁻¹ * (-(Ahat ω - A) * A⁻¹) ^ k) *ᵥ q.ofLp)) ∂Q ∂D) /
      (∫ ω, ∫ q : EuclideanSpace ℝ ι,
          ∑ k ∈ Finset.range (2 * N + 1),
            hardWindowDenom N k *
              (q.ofLp ⬝ᵥ ((A⁻¹ * (-(Ahat ω - A) * A⁻¹) ^ k) *ᵥ q.ofLp)) ∂Q ∂D) := by
  rw [hardTruncFac_def, hardTruncNum_def, hardTruncDenom_def,
    hardGenPolyNum_def, hardGenPolyDenom_def]
  congr 1
  · refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    exact (integral_probe_window_eq_trace hA hL hQ_mem hQ (Ahat ω) (2 * N + 1)
      (hardWindowNum N)).symm
  · refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    exact (integral_probe_window_eq_trace hA hL hQ_mem hQ (Ahat ω) (2 * N + 1)
      (hardWindowDenom N)).symm

/-- **Convergence of hard-windowed `ES-T-H`** (`sec:hardwindow`, line 989):
whenever `0 ≺ Ahat ω ≤ c • A` a.s. for some `c < 2` (matching compact support inside
`{Ahat ≺ 2 A}`), `Ahat⁻¹ ∈ L²`, and `L ≠ 0` is PSD, `hardTruncFac D A Ahat L N → energyOptRatio`. -/
theorem hardTruncFac_tendsto {D : Measure Ω} [IsProbabilityMeasure D]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {Ahat : Ω → Matrix ι ι ℝ}
    (hAhat_ae : ∀ᵐ ω ∂D, (Ahat ω).PosDef)
    {c : ℝ} (hc : c < 2) (hAhat_le : ∀ᵐ ω ∂D, Ahat ω ≤ c • A)
    (hAhat_inv_memLp : ∀ i j, MemLp (fun ω ↦ (Ahat ω)⁻¹ i j) 2 D)
    {L : Matrix ι ι ℝ} (hL : L.PosSemidef) (hL_ne : L ≠ 0) :
    Tendsto (hardTruncFac D A Ahat L) atTop (𝓝 (energyOptRatio D A Ahat L)) := by
  set S : Matrix ι ι ℝ := (CFC.sqrt A)⁻¹ * CFC.sqrt L
  set r : ℝ := c - 1
  have hr1 : r < 1 := by simp only [r]; linarith
  have hAhat_lt : ∀ᵐ ω ∂D, (2 • A - Ahat ω).PosDef := by
    filter_upwards [hAhat_le] with ω hle
    have hdiff : (2 : ℝ) • A - Ahat ω = (2 - c) • A + (c • A - Ahat ω) := by
      rw [sub_smul]; abel
    rw [show (2 : ℕ) • A = (2 : ℝ) • A by rw [two_smul, two_smul], hdiff]
    exact (hA.smul (by linarith)).add_posSemidef (Matrix.le_iff.mp hle)
  have hAhat_meas := aestronglyMeasurable_of_inv_memLp hAhat_ae hAhat_inv_memLp
  have hden_int := integrable_energy_denom_trace hAhat_inv_memLp (A := A) L
  have hden_pos := integral_energy_denom_pos hA hAhat_ae hAhat_inv_memLp hL hL_ne
  have heig_lo : ∀ᵐ ω ∂D,
      ∀ (hX : (energyXMat A (Ahat ω)).IsHermitian) (i : ι), -r ≤ hX.eigenvalues i := by
    filter_upwards [hAhat_le] with ω hle hX i
    have hA_conj : (CFC.sqrt A)⁻¹ * A * (CFC.sqrt A)⁻¹ = 1 := by
      calc (CFC.sqrt A)⁻¹ * A * (CFC.sqrt A)⁻¹
          = (CFC.sqrt A)⁻¹ * (CFC.sqrt A * CFC.sqrt A) * (CFC.sqrt A)⁻¹ := by
              rw [CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
        _ = ((CFC.sqrt A)⁻¹ * CFC.sqrt A) * (CFC.sqrt A * (CFC.sqrt A)⁻¹) := by
              simp only [Matrix.mul_assoc]
        _ = 1 := by rw [inv_sqrt_mul_sqrt_sh hA, sqrt_mul_inv_sqrt_sh hA, Matrix.mul_one]
    have hpsd : (energyXMat A (Ahat ω) + r • (1 : Matrix ι ι ℝ)).PosSemidef := by
      have h1 : energyXMat A (Ahat ω) + r • (1 : Matrix ι ι ℝ) =
          (CFC.sqrt A)⁻¹ * (c • A - Ahat ω) * (CFC.sqrt A)⁻¹ := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hA_conj,
          energyXMat_def]
        have hc_eq : c • (1 : Matrix ι ι ℝ) = 1 + r • (1 : Matrix ι ι ℝ) := by
          simp only [r, sub_smul, one_smul]; abel
        rw [hc_eq]; abel
      rw [h1]
      have hSAinv : ((CFC.sqrt A)⁻¹)ᵀ = (CFC.sqrt A)⁻¹ :=
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.inv.isSymm
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hSAinv] using
        (Matrix.le_iff.mp hle).conjTranspose_mul_mul_same (CFC.sqrt A)⁻¹
    have hdiag : ((hX.eigenvectorUnitary : Matrix ι ι ℝ) *
        diagonal (fun j ↦ hX.eigenvalues j + r) *
        star (hX.eigenvectorUnitary : Matrix ι ι ℝ)).PosSemidef := by
      have h := aeval_eq_spectral_diagonal_sh hX (Polynomial.X + Polynomial.C r)
      simp only [map_add, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
        eval_add, eval_X, eval_C] at h
      rwa [h] at hpsd
    have hdiag' := (Matrix.IsUnit.posSemidef_star_right_conjugate_iff
      (Unitary.isUnit_coe (U := hX.eigenvectorUnitary))).mp
      (by simpa only [Matrix.star_eq_conjTranspose] using hdiag)
    rw [posSemidef_diagonal_iff] at hdiag'
    linarith [hdiag' i]
  have hG_lim : Tendsto (hardTruncDenom D A Ahat L) atTop
      (𝓝 (∫ ω, (CFC.sqrt L * (Ahat ω)⁻¹ * A * (Ahat ω)⁻¹ * CFC.sqrt L).trace ∂D)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun ω ↦ (1 - r)⁻¹ ^ 2 * (Sᵀ * S).trace +
        (CFC.sqrt L * (Ahat ω)⁻¹ * A * (Ahat ω)⁻¹ * CFC.sqrt L).trace)
      (fun N ↦ (integrable_trace_aeval_poly hA hAhat_ae hAhat_lt hAhat_meas S
        (hardGenPolyDenom N)).aestronglyMeasurable)
      ((integrable_const _).add hden_int) ?_ ?_
    · intro N
      filter_upwards [hAhat_ae, hAhat_lt, heig_lo] with ω hω hlt hlo
      obtain ⟨w, hw_nn, heig, hsum_w, htr_poly, _, htr_Binv2⟩ :=
        trace_aeval_spectral_weights hA hω hlt S
      have hbridge := (energy_trace_eq_precond (L := L) hA hω).2
      rw [hbridge, htr_Binv2, ← hsum_w]
      change |((Sᵀ * Polynomial.aeval (energyXMat A (Ahat ω)) (hardGenPolyDenom N) *
        S).trace)| ≤ _
      rw [htr_poly]
      calc |∑ i : ι, w i * (hardGenPolyDenom N).eval _|
          ≤ ∑ i : ι, |w i * (hardGenPolyDenom N).eval _| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : ι, w i * ((1 - r)⁻¹ ^ 2 + (1 - _)⁻¹ ^ 2) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [abs_mul, abs_of_nonneg (hw_nn i)]
              exact mul_le_mul_of_nonneg_left
                (abs_hardGenPolyDenom_eval_le hr1 (hlo _ i) (abs_lt.mp (heig i)).2 N) (hw_nn i)
        _ = (1 - r)⁻¹ ^ 2 * ∑ i : ι, w i + ∑ i : ι, w i * (1 - _)⁻¹ ^ 2 := by
              simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
              congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
    · filter_upwards [hAhat_ae, hAhat_lt] with ω hω hlt
      obtain ⟨w, _, heig, _, htr_poly, _, htr_Binv2⟩ :=
        trace_aeval_spectral_weights hA hω hlt S
      have hbridge := (energy_trace_eq_precond (L := L) hA hω).2
      rw [hbridge, htr_Binv2]
      change Tendsto (fun N ↦ (Sᵀ * Polynomial.aeval (energyXMat A (Ahat ω))
        (hardGenPolyDenom N) * S).trace) atTop _
      simp_rw [htr_poly]
      exact tendsto_finsetSum _ fun i _ ↦ (tendsto_hardGenPolyDenom_eval (heig i)).const_mul _
  have hF_lim : Tendsto (hardTruncNum D A Ahat L) atTop
      (𝓝 (∫ ω, (CFC.sqrt L * (Ahat ω)⁻¹ * A * ((Ahat ω)⁻¹ - A⁻¹) * CFC.sqrt L).trace ∂D)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun ω ↦ (1 - r)⁻¹ ^ 2 * (Sᵀ * S).trace +
        (CFC.sqrt L * (Ahat ω)⁻¹ * A * (Ahat ω)⁻¹ * CFC.sqrt L).trace)
      (fun N ↦ (integrable_trace_aeval_poly hA hAhat_ae hAhat_lt hAhat_meas S
        (hardGenPolyNum N)).aestronglyMeasurable)
      ((integrable_const _).add hden_int) ?_ ?_
    · intro N
      filter_upwards [hAhat_ae, hAhat_lt, heig_lo] with ω hω hlt hlo
      obtain ⟨w, hw_nn, heig, hsum_w, htr_poly, _, htr_Binv2⟩ :=
        trace_aeval_spectral_weights hA hω hlt S
      have hbridge := (energy_trace_eq_precond (L := L) hA hω).2
      rw [hbridge, htr_Binv2, ← hsum_w]
      change |((Sᵀ * Polynomial.aeval (energyXMat A (Ahat ω)) (hardGenPolyNum N) * S).trace)| ≤ _
      rw [htr_poly]
      calc |∑ i : ι, w i * (hardGenPolyNum N).eval _|
          ≤ ∑ i : ι, |w i * (hardGenPolyNum N).eval _| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : ι, w i * ((1 - r)⁻¹ ^ 2 + (1 - _)⁻¹ ^ 2) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [abs_mul, abs_of_nonneg (hw_nn i)]
              exact mul_le_mul_of_nonneg_left
                (abs_hardGenPolyNum_eval_le hr1 (hlo _ i) (abs_lt.mp (heig i)).2 N) (hw_nn i)
        _ = (1 - r)⁻¹ ^ 2 * ∑ i : ι, w i + ∑ i : ι, w i * (1 - _)⁻¹ ^ 2 := by
              simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
              congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
    · filter_upwards [hAhat_ae, hAhat_lt] with ω hω hlt
      obtain ⟨w, _, heig, _, htr_poly, htr_Binv, htr_Binv2⟩ :=
        trace_aeval_spectral_weights hA hω hlt S
      have hbridge := energy_trace_eq_precond (L := L) hA hω
      let _ : Invertible A := hA.isUnit.invertible
      let lam : ι → ℝ := (energyXMat_isHermitian (Y := A) hω.isHermitian).eigenvalues
      have hdiff_eq : (CFC.sqrt L * (Ahat ω)⁻¹ * A * ((Ahat ω)⁻¹ - A⁻¹) * CFC.sqrt L).trace =
          ∑ i : ι, w i * ((1 - lam i)⁻¹ ^ 2 - (1 - lam i)⁻¹) := by
        have hsplit : CFC.sqrt L * (Ahat ω)⁻¹ * A * ((Ahat ω)⁻¹ - A⁻¹) * CFC.sqrt L =
            CFC.sqrt L * (Ahat ω)⁻¹ * A * (Ahat ω)⁻¹ * CFC.sqrt L -
              CFC.sqrt L * (Ahat ω)⁻¹ * CFC.sqrt L := by
          calc CFC.sqrt L * (Ahat ω)⁻¹ * A * ((Ahat ω)⁻¹ - A⁻¹) * CFC.sqrt L
              = CFC.sqrt L * (Ahat ω)⁻¹ * (A * (Ahat ω)⁻¹ - A * A⁻¹) * CFC.sqrt L := by
                  simp only [Matrix.mul_sub, Matrix.mul_assoc]
            _ = CFC.sqrt L * (Ahat ω)⁻¹ * (A * (Ahat ω)⁻¹ - 1) * CFC.sqrt L := by
                  rw [Matrix.mul_inv_of_invertible]
            _ = _ := by simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
        rw [hsplit, Matrix.trace_sub, hbridge.2, hbridge.1, htr_Binv2, htr_Binv,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hdiff_eq]
      change Tendsto (fun N ↦ (Sᵀ * Polynomial.aeval (energyXMat A (Ahat ω))
        (hardGenPolyNum N) * S).trace) atTop _
      simp_rw [htr_poly]
      exact tendsto_finsetSum _ fun i _ ↦ (tendsto_hardGenPolyNum_eval (heig i)).const_mul _
  rw [energyOptRatio_def]
  exact hF_lim.div hG_lim hden_pos.ne'

end HardTruncated

end Papers.arxiv_2010_09656
