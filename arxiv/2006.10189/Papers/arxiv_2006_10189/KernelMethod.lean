module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raaz Dwivedi, Chandan Singh, Bin Yu, Martin
   J. Wainwright, "Revisiting minimum description length complexity in overparameterized
   models", arXiv:2006.10189 (v4), https://arxiv.org/abs/2006.10189. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.SpikedSampleCovariance.EnsembleFoundations
public import Papers.arxiv_2006_10189.Defs
import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Kernel Ridge Regression, LNML Codes, and MDL Complexity Bounds

This module formalizes the kernel-method results of Raaz Dwivedi, Chandan Singh, Bin Yu, and
Martin J. Wainwright, *Revisiting minimum description length complexity in overparameterized
models* (`arXiv:2006.10189v4`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2006_10189.kernelSampleEval_kernelLinComb`,
  `Papers.arxiv_2006_10189.norm_sq_kernelLinComb_eq_inner`,
  `Papers.arxiv_2006_10189.kernelRidgeRKHSObjective_kernelLinComb`,
  `Papers.arxiv_2006_10189.kernelRidgeGramObjective_sub_coeff`,
  `Papers.arxiv_2006_10189.isMinOn_kernelRidgeGramObjective`,
  `Papers.arxiv_2006_10189.isMinOn_kernelRidgeRKHSObjective`,
  `Papers.arxiv_2006_10189.kernelRidgeEstimator_unique_min`,
  `Papers.arxiv_2006_10189.isMaxOn_kernelLNMLWeight`,
  `Papers.arxiv_2006_10189.kernelLNMLDensity_eq_lnmlDensity`: representer theorem reduction,
  unique global optimality of the closed-form RKHS kernel ridge estimator, and induced LNML code
  equivalence.
- `Papers.arxiv_2006_10189.kernelRidge_residual_add_penalty`,
  `Papers.arxiv_2006_10189.kernelNormConst_eq_sqrt_det`,
  `Papers.arxiv_2006_10189.log_kernelNormConst_eq_sum`,
  `Papers.arxiv_2006_10189.kernelLNMLMeasure_eq_multivariateGaussian`,
  `Papers.arxiv_2006_10189.toReal_klDiv_kernelLNMLMeasure`,
  `Papers.arxiv_2006_10189.perSample_klDiv_kernelTrueMeasure_eigenbasis`: Gaussian law of the
  kernel LNML measure, closed-form normalizing constant, and exact Kullback–Leibler divergence
  decomposition.
- `Papers.arxiv_2006_10189.exists_sampleEigenCoord_le_norm_sq`,
  `Papers.arxiv_2006_10189.kernelSampleEval_quadForm_inv_le_norm_sq`,
  `Papers.arxiv_2006_10189.sampleGramMatrix_hasSum_of_mercer`,
  `Papers.arxiv_2006_10189.exists_sampleEval_hasSum_of_mercer`,
  `Papers.arxiv_2006_10189.perSample_klDiv_kernelTrueMeasure_le`,
  `Papers.arxiv_2006_10189.kernelMDLUpperObj`,
  `Papers.arxiv_2006_10189.kernelMDLComp_le_iInf`,
  `Papers.arxiv_2006_10189.kernelMDLComp_le_sInf_nthEigenvalue`,
  `Papers.arxiv_2006_10189.sampleGramMatrix_trace_of_unit_diag`,
  `Papers.arxiv_2006_10189.one_le_sampleGramMatrix_nthEigenvalue_zero`:
  Raskutti–Wainwright–Yu eigenbasis norm bound on arbitrary reproducing kernel Hilbert spaces,
  Mercer operator representation, upper bound on kernel `MDL-COMP`, and unit-diagonal trace
  properties.

## Source correspondence

- `main.tex` (`arXiv:2006.10189v4`):
  - Section 3.1.1 & 3.1.2: Eqs. `(10)`–`(11)`, `(18)`–`(20)`.
  - Section 3.2 & 5.1: Eqs. `(23)`–`(25)`, `(38)`.
  - Section 4.2: Theorem 3, Eq. `(31)`.
  - Appendix C.3: Eqs. `(66)`–`(68)`.

## Formalization notes

See `Papers/arxiv_2006_10189/README.md` (`## Formalization Notes`) for notes on the typographical
LHS `\Vert \widehat{\theta} \Vert^2` in place of `\widehat{\theta}^\top K \widehat{\theta}` on
`main.tex:2462,2468` of Appendix C.3 (`kernelRidge_residual_add_penalty` proves the quadratic-form
identity used on the right-hand side of line 2462).
-/

public section

namespace Papers.arxiv_2006_10189

open InformationTheory MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace

/-! ### 1. Representer Theorem, Closed-Form Kernel Ridge Estimator, and LNML Optimality -/

section RepresenterAndLNML

private lemma toEuclideanLin_ofLp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    (A.toEuclideanLin v).ofLp = A *ᵥ v.ofLp :=
  rfl

private lemma toEuclideanLin_one_apply {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin v = v := by
  ext i
  simp

private lemma dotProduct_mulVec_transpose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (x y : Fin n → ℝ) :
    x ⬝ᵥ (M *ᵥ y) = (Mᵀ *ᵥ x) ⬝ᵥ y := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma inner_toEuclideanLin_eq_dotProduct {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, A.toEuclideanLin v⟫ = u.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
  rw [PiLp.inner_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [toEuclideanLin_ofLp, RCLike.inner_apply, conj_trivial, mul_comm]

private lemma inner_toEuclideanLin_symm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, A.toEuclideanLin v⟫ = ⟪A.toEuclideanLin u, v⟫ := by
  rw [inner_toEuclideanLin_eq_dotProduct, real_inner_comm, inner_toEuclideanLin_eq_dotProduct,
    dotProduct_mulVec_transpose]
  have htr : Aᵀ = A := hA
  rw [htr, dotProduct_comm]

private lemma posDef_add_smul_one {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef)
    {lam : ℝ} (hlam : 0 < lam) :
    (K + lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
  ((Matrix.PosDef.one (n := Fin n) (R := ℝ)).smul hlam).posSemidef_add hK

private lemma mul_inv_add_smul_one {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef)
    {lam : ℝ} (hlam : 0 < lam) :
    (K + lam • (1 : Matrix (Fin n) (Fin n) ℝ)) *
      (K + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (posDef_add_smul_one hK hlam).det_pos.ne')

private lemma inv_mul_add_smul_one {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef)
    {lam : ℝ} (hlam : 0 < lam) :
    (K + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *
      (K + lam • (1 : Matrix (Fin n) (Fin n) ℝ)) = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (posDef_add_smul_one hK hlam).det_pos.ne')

private lemma add_smul_one_apply_kernelRidgeCoeff {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosSemidef) {lam : ℝ} (hlam : 0 < lam) (y : EuclideanSpace ℝ (Fin n)) :
    (K + lam • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin (kernelRidgeCoeff K lam y) = y := by
  rw [kernelRidgeCoeff_apply]
  ext i
  simp only [toEuclideanLin_ofLp, Matrix.mulVec_mulVec, mul_inv_add_smul_one hK hlam,
    Matrix.one_mulVec]

private lemma sub_mul_kernelRidgeCoeff {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef)
    {lam : ℝ} (hlam : 0 < lam) (y : EuclideanSpace ℝ (Fin n)) :
    y - K.toEuclideanLin (kernelRidgeCoeff K lam y) = lam • kernelRidgeCoeff K lam y := by
  have h := add_smul_one_apply_kernelRidgeCoeff hK hlam y
  rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, toEuclideanLin_one_apply] at h
  exact sub_eq_of_eq_add' h.symm

/-- Sample evaluation of a finite kernel linear combination equals Gram matrix multiplication on
`EuclideanSpace ℝ (Fin n)`. -/
theorem kernelSampleEval_kernelLinComb {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {n : ℕ}
    (pts : Fin n → X) (β : EuclideanSpace ℝ (Fin n)) :
    kernelSampleEval pts (RKHS.kernelLinComb H pts β.ofLp) =
      (RKHS.sampleGramMatrix H pts).toEuclideanLin β := by
  ext i
  rw [kernelSampleEval_apply, RKHS.kernelLinComb_apply_sample, toEuclideanLin_ofLp]

/-- Squared RKHS norm of a finite kernel linear combination equals the finite-sample Gram
quadratic form on `EuclideanSpace ℝ (Fin n)`. -/
theorem norm_sq_kernelLinComb_eq_inner {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {n : ℕ}
    (pts : Fin n → X) (β : EuclideanSpace ℝ (Fin n)) :
    ‖RKHS.kernelLinComb H pts β.ofLp‖ ^ 2 =
      ⟪β, (RKHS.sampleGramMatrix H pts).toEuclideanLin β⟫ := by
  rw [RKHS.norm_sq_kernelLinComb, inner_toEuclideanLin_eq_dotProduct]

/-- Evaluating the RKHS kernel ridge objective on a finite kernel linear combination yields the
finite-dimensional Gram-matrix ridge objective. -/
theorem kernelRidgeRKHSObjective_kernelLinComb {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {n : ℕ}
    (pts : Fin n → X) (y : EuclideanSpace ℝ (Fin n)) (lam : ℝ) (β : EuclideanSpace ℝ (Fin n)) :
    kernelRidgeRKHSObjective pts y lam (RKHS.kernelLinComb H pts β.ofLp) =
      kernelRidgeGramObjective (RKHS.sampleGramMatrix H pts) y lam β := by
  rw [kernelRidgeRKHSObjective_apply, kernelRidgeGramObjective_apply,
    kernelSampleEval_kernelLinComb, norm_sq_kernelLinComb_eq_inner]

/-- Exact quadratic excess of the Gram-matrix ridge objective around the closed-form coefficient
vector `\widehat{\beta}_\lambda(y) = (K + \lambda I_n)^{-1} y`. -/
theorem kernelRidgeGramObjective_sub_coeff {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosSemidef) (y : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 < lam)
    (β : EuclideanSpace ℝ (Fin n)) :
    kernelRidgeGramObjective K y lam β -
        kernelRidgeGramObjective K y lam (kernelRidgeCoeff K lam y) =
      2⁻¹ * ‖K.toEuclideanLin (β - kernelRidgeCoeff K lam y)‖ ^ 2 +
        (lam / 2) *
          ⟪β - kernelRidgeCoeff K lam y, K.toEuclideanLin (β - kernelRidgeCoeff K lam y)⟫ := by
  set βhat := kernelRidgeCoeff K lam y
  set δ := β - βhat
  have hβ : β = βhat + δ := (add_sub_cancel βhat β).symm
  have hres : y - K.toEuclideanLin β = lam • βhat - K.toEuclideanLin δ := by
    rw [hβ, map_add, sub_add_eq_sub_sub, sub_mul_kernelRidgeCoeff hK hlam y]
  have hres0 : y - K.toEuclideanLin βhat = lam • βhat := sub_mul_kernelRidgeCoeff hK hlam y
  have hsymm : ⟪δ, K.toEuclideanLin βhat⟫ = ⟪βhat, K.toEuclideanLin δ⟫ := by
    rw [inner_toEuclideanLin_symm hK.isHermitian, real_inner_comm]
  have hnorm_sub :
      ‖lam • βhat - K.toEuclideanLin δ‖ ^ 2 =
        ‖lam • βhat‖ ^ 2 - 2 * (lam * ⟪βhat, K.toEuclideanLin δ⟫) +
          ‖K.toEuclideanLin δ‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_left, RCLike.conj_to_real]
  have hquad_add :
      ⟪βhat + δ, K.toEuclideanLin (βhat + δ)⟫ =
        ⟪βhat, K.toEuclideanLin βhat⟫ + 2 * ⟪βhat, K.toEuclideanLin δ⟫ +
          ⟪δ, K.toEuclideanLin δ⟫ := by
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, hsymm]
    ring
  rw [kernelRidgeGramObjective_apply, kernelRidgeGramObjective_apply, hres, hres0, hnorm_sub,
    hβ, hquad_add]
  ring

/-- For any positive-semidefinite Gram matrix `K` and `0 < lam`, `kernelRidgeCoeff K lam y` is a
global minimizer of `kernelRidgeGramObjective K y lam` on `EuclideanSpace ℝ (Fin n)`. -/
theorem isMinOn_kernelRidgeGramObjective {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosSemidef) (y : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 < lam) :
    IsMinOn (kernelRidgeGramObjective K y lam) Set.univ (kernelRidgeCoeff K lam y) := by
  intro β _
  change kernelRidgeGramObjective K y lam (kernelRidgeCoeff K lam y) ≤
    kernelRidgeGramObjective K y lam β
  have hquad_nonneg :
      0 ≤ ⟪β - kernelRidgeCoeff K lam y, K.toEuclideanLin (β - kernelRidgeCoeff K lam y)⟫ := by
    rw [inner_toEuclideanLin_eq_dotProduct]
    simpa using hK.dotProduct_mulVec_nonneg (β - kernelRidgeCoeff K lam y).ofLp
  have hexcess := kernelRidgeGramObjective_sub_coeff hK y hlam β
  have hnonneg :
      0 ≤ 2⁻¹ * ‖K.toEuclideanLin (β - kernelRidgeCoeff K lam y)‖ ^ 2 +
        (lam / 2) *
          ⟪β - kernelRidgeCoeff K lam y, K.toEuclideanLin (β - kernelRidgeCoeff K lam y)⟫ :=
    add_nonneg (by positivity) (mul_nonneg (by positivity) hquad_nonneg)
  linarith

/-- For `0 < lam`, the closed-form estimator `kernelRidgeEstimator H pts lam y` globally minimizes
`kernelRidgeRKHSObjective pts y lam` over the reproducing kernel Hilbert space `H`. -/
theorem isMinOn_kernelRidgeRKHSObjective {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {n : ℕ}
    (pts : Fin n → X) (y : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 < lam) :
    IsMinOn (kernelRidgeRKHSObjective pts y lam) Set.univ (kernelRidgeEstimator H pts lam y) := by
  intro f _
  change kernelRidgeRKHSObjective pts y lam (kernelRidgeEstimator H pts lam y) ≤
    kernelRidgeRKHSObjective pts y lam f
  set f₀ := RKHS.sampleProj H pts f
  have heval : kernelSampleEval pts f₀ = kernelSampleEval pts f := by
    ext i; simp [f₀, RKHS.sampleProj_apply_sample]
  have hnorm : ‖f₀‖ ^ 2 ≤ ‖f‖ ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg f₀, norm_nonneg f]) (RKHS.norm_sampleProj_le pts f)
  have hproj_le : kernelRidgeRKHSObjective pts y lam f₀ ≤ kernelRidgeRKHSObjective pts y lam f := by
    rw [kernelRidgeRKHSObjective_apply, kernelRidgeRKHSObjective_apply, heval]
    nlinarith
  obtain ⟨α, hα⟩ :=
    (RKHS.mem_sampleSubspace_iff_exists_kernelLinComb (pts := pts) (f := f₀)).mp
      (RKHS.sampleProj_mem pts f)
  let β : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 α
  have hf₀_eq : f₀ = RKHS.kernelLinComb H pts β.ofLp := hα.symm
  rw [kernelRidgeEstimator_def, kernelRidgeRKHSObjective_kernelLinComb]
  rw [hf₀_eq, kernelRidgeRKHSObjective_kernelLinComb] at hproj_le
  exact le_trans
    (isMinOn_kernelRidgeGramObjective (RKHS.sampleGramMatrix_posSemidef H pts) y hlam
      (Set.mem_univ β))
    hproj_le

/-- For `0 < lam`, `kernelRidgeEstimator H pts lam y` is the unique global minimizer of
`kernelRidgeRKHSObjective pts y lam` in `H`. -/
theorem kernelRidgeEstimator_unique_min {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {n : ℕ}
    (pts : Fin n → X) (y : EuclideanSpace ℝ (Fin n)) {lam : ℝ} (hlam : 0 < lam) (f : H) :
    (∀ g : H, kernelRidgeRKHSObjective pts y lam f ≤ kernelRidgeRKHSObjective pts y lam g) ↔
      f = kernelRidgeEstimator H pts lam y := by
  constructor
  · intro hf
    set fhat := kernelRidgeEstimator H pts lam y
    have hle : kernelRidgeRKHSObjective pts y lam f ≤ kernelRidgeRKHSObjective pts y lam fhat :=
      hf fhat
    have hge : kernelRidgeRKHSObjective pts y lam fhat ≤ kernelRidgeRKHSObjective pts y lam f :=
      isMinOn_kernelRidgeRKHSObjective pts y hlam (Set.mem_univ f)
    have hmem : f ∈ RKHS.sampleSubspace H pts := by
      by_contra hnot
      set f₀ := RKHS.sampleProj H pts f
      have heval : kernelSampleEval pts f₀ = kernelSampleEval pts f := by
        ext i; simp [f₀, RKHS.sampleProj_apply_sample]
      have hlt_norm : ‖f₀‖ < ‖f‖ := RKHS.norm_sampleProj_lt_of_notMem hnot
      have hlt_sq : ‖f₀‖ ^ 2 < ‖f‖ ^ 2 :=
        sq_lt_sq' (by linarith [norm_nonneg f₀, norm_nonneg f]) hlt_norm
      have hlt_obj :
          kernelRidgeRKHSObjective pts y lam f₀ < kernelRidgeRKHSObjective pts y lam f := by
        rw [kernelRidgeRKHSObjective_apply, kernelRidgeRKHSObjective_apply, heval]
        nlinarith
      exact (hf f₀).not_gt hlt_obj
    obtain ⟨α, hα⟩ := (RKHS.mem_sampleSubspace_iff_exists_kernelLinComb (pts := pts)).mp hmem
    let β : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 α
    set K := RKHS.sampleGramMatrix H pts
    have hK : K.PosSemidef := RKHS.sampleGramMatrix_posSemidef H pts
    set βhat := kernelRidgeCoeff K lam y
    have hf_eq : f = RKHS.kernelLinComb H pts β.ofLp := hα.symm
    have hhat_eq : fhat = RKHS.kernelLinComb H pts βhat.ofLp :=
      kernelRidgeEstimator_def H pts lam y
    have hgram_eq : kernelRidgeGramObjective K y lam β = kernelRidgeGramObjective K y lam βhat := by
      have h1 : kernelRidgeRKHSObjective pts y lam f = kernelRidgeGramObjective K y lam β := by
        rw [hf_eq, kernelRidgeRKHSObjective_kernelLinComb]
      have h2 : kernelRidgeRKHSObjective pts y lam fhat =
          kernelRidgeGramObjective K y lam βhat := by
        rw [hhat_eq, kernelRidgeRKHSObjective_kernelLinComb]
      linarith
    have hexcess := kernelRidgeGramObjective_sub_coeff hK y hlam β
    rw [hgram_eq, sub_self] at hexcess
    have hquad_nonneg : 0 ≤ ⟪β - βhat, K.toEuclideanLin (β - βhat)⟫ := by
      rw [inner_toEuclideanLin_eq_dotProduct]
      simpa using hK.dotProduct_mulVec_nonneg (β - βhat).ofLp
    have hnorm_nonneg : 0 ≤ 2⁻¹ * ‖K.toEuclideanLin (β - βhat)‖ ^ 2 := by positivity
    have hquad_zero : ⟪β - βhat, K.toEuclideanLin (β - βhat)⟫ = 0 := by
      by_contra hne
      have hpos : 0 < ⟪β - βhat, K.toEuclideanLin (β - βhat)⟫ :=
        lt_of_le_of_ne hquad_nonneg (Ne.symm hne)
      have : 0 < (lam / 2) * ⟪β - βhat, K.toEuclideanLin (β - βhat)⟫ := mul_pos (by positivity) hpos
      linarith
    have hdiff_norm_sq : ‖RKHS.kernelLinComb H pts (β - βhat).ofLp‖ ^ 2 = 0 := by
      rw [norm_sq_kernelLinComb_eq_inner, hquad_zero]
    have hdiff_zero : RKHS.kernelLinComb H pts (β - βhat).ofLp = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_norm_sq)
    have hlin :
        RKHS.kernelLinComb H pts β.ofLp - RKHS.kernelLinComb H pts βhat.ofLp = 0 := by
      have hsub : (β - βhat).ofLp = β.ofLp + (-1 : ℝ) • βhat.ofLp := by
        ext i; simp [sub_eq_add_neg]
      rw [hsub, RKHS.kernelLinComb_add, RKHS.kernelLinComb_smul, neg_one_smul,
        ← sub_eq_add_neg] at hdiff_zero
      exact hdiff_zero
    rw [hf_eq, hhat_eq]
    exact sub_eq_zero.mp hlin
  · rintro rfl g
    exact isMinOn_kernelRidgeRKHSObjective pts y hlam (Set.mem_univ g)

/-- In-sample predictions of `kernelRidgeEstimator` equal `K \widehat{\beta}_\lambda(y)`. -/
theorem kernelSampleEval_kernelRidgeEstimator {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {n : ℕ}
    (pts : Fin n → X) (lam : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    kernelSampleEval pts (kernelRidgeEstimator H pts lam y) =
      (RKHS.sampleGramMatrix H pts).toEuclideanLin
        (kernelRidgeCoeff (RKHS.sampleGramMatrix H pts) lam y) := by
  rw [kernelRidgeEstimator_def, kernelSampleEval_kernelLinComb]

/-- Out-of-sample evaluation formula `\widehat{f}_\lambda(x) = \sum_{i=1}^n [\widehat{\beta}]_i
\mathcal{K}(x_i, x)` for the RKHS kernel ridge estimator. -/
theorem kernelRidgeEstimator_apply {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {n : ℕ}
    (pts : Fin n → X) (lam : ℝ) (y : EuclideanSpace ℝ (Fin n)) (x : X) :
    kernelRidgeEstimator H pts lam y x =
      ∑ i : Fin n,
        (kernelRidgeCoeff (RKHS.sampleGramMatrix H pts) lam y).ofLp i *
          RKHS.kernel H (pts i) x 1 := by
  rw [kernelRidgeEstimator_def, RKHS.kernelLinComb_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsymm : RKHS.kernel H x (pts i) 1 = RKHS.kernel H (pts i) x 1 := by
    let twoPts : Bool → X := fun b ↦ if b then x else pts i
    have hs := RKHS.sampleGramMatrix_isSymm H twoPts
    have hentry := congr_fun (congr_fun hs false) true
    simpa [Matrix.transpose_apply, RKHS.sampleGramMatrix_apply, twoPts] using hentry
  rw [hsymm]

private lemma kernelLNMLWeight_eq_exp_gramObjective {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    {σSq : ℝ} (hσ : 0 < σSq) (lam : ℝ) (y β : EuclideanSpace ℝ (Fin n)) :
    kernelLNMLWeight K σSq lam y β =
      (2 * π * σSq) ^ (-(n : ℝ) / 2) * Real.exp (-kernelRidgeGramObjective K y lam β / σSq) := by
  rw [kernelLNMLWeight_apply, kernelRidgeGramObjective_apply, mul_assoc, ← Real.exp_add]
  congr 2
  have : σSq ≠ 0 := hσ.ne'
  field_simp
  ring

/-- For `K` positive semidefinite, `0 < σSq`, and `0 < lam`, `kernelRidgeCoeff K lam y` globally
maximizes the penalized Gaussian likelihood weight `kernelLNMLWeight K σSq lam y`. -/
theorem isMaxOn_kernelLNMLWeight {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef)
    {σSq lam : ℝ} (hσ : 0 < σSq) (hlam : 0 < lam) (y : EuclideanSpace ℝ (Fin n)) :
    IsMaxOn (kernelLNMLWeight K σSq lam y) Set.univ (kernelRidgeCoeff K lam y) := by
  intro β _
  change kernelLNMLWeight K σSq lam y β ≤
    kernelLNMLWeight K σSq lam y (kernelRidgeCoeff K lam y)
  rw [kernelLNMLWeight_eq_exp_gramObjective K hσ, kernelLNMLWeight_eq_exp_gramObjective K hσ]
  have hmin := isMinOn_kernelRidgeGramObjective hK y hlam (Set.mem_univ β)
  have hexp :
      Real.exp (-kernelRidgeGramObjective K y lam β / σSq) ≤
        Real.exp (-kernelRidgeGramObjective K y lam (kernelRidgeCoeff K lam y) / σSq) := by
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right (neg_le_neg hmin) hσ.le
  have hpref : 0 ≤ (2 * π * σSq) ^ (-(n : ℝ) / 2) :=
    Real.rpow_nonneg (by positivity) _
  exact mul_le_mul_of_nonneg_left hexp hpref

/-- Supremum of `kernelLNMLWeight K σSq lam y` over `EuclideanSpace ℝ (Fin n)` is attained at
`kernelRidgeCoeff K lam y`. -/
theorem sSup_range_kernelLNMLWeight {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef)
    {σSq lam : ℝ} (hσ : 0 < σSq) (hlam : 0 < lam) (y : EuclideanSpace ℝ (Fin n)) :
    sSup (Set.range (kernelLNMLWeight K σSq lam y)) =
      kernelLNMLWeight K σSq lam y (kernelRidgeCoeff K lam y) := by
  apply csSup_eq_of_forall_le_of_forall_lt_exists_gt (Set.range_nonempty _)
  · rintro _ ⟨β, rfl⟩
    exact isMaxOn_kernelLNMLWeight hK hσ hlam y (Set.mem_univ β)
  · intro w hw
    exact ⟨_, ⟨kernelRidgeCoeff K lam y, rfl⟩, hw⟩

/-- The kernel LNML density `kernelLNMLDensity K σSq lam` coincides with the general `lnmlDensity`
induced by the Gaussian data-fit likelihood and Gram luckiness factor. -/
theorem kernelLNMLDensity_eq_lnmlDensity {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosSemidef) {σSq lam : ℝ} (hσ : 0 < σSq) (hlam : 0 < lam) :
    kernelLNMLDensity K σSq lam =
      lnmlDensity volume
        (fun y β ↦
          (2 * π * σSq) ^ (-(n : ℝ) / 2) * Real.exp (-‖y - K.toEuclideanLin β‖ ^ 2 / (2 * σSq)))
        (fun β ↦ Real.exp (-lam * ⟪β, K.toEuclideanLin β⟫ / (2 * σSq))) := by
  ext y
  rw [kernelLNMLDensity_apply, lnmlDensity_apply, kernelNormConst_def, lnmlIntegral_def]
  have hfun :
      (fun z ↦
          sSup (Set.range fun β ↦
            (2 * π * σSq) ^ (-(n : ℝ) / 2) *
              Real.exp (-‖z - K.toEuclideanLin β‖ ^ 2 / (2 * σSq)) *
              Real.exp (-lam * ⟪β, K.toEuclideanLin β⟫ / (2 * σSq)))) =
        fun z ↦ kernelLNMLWeight K σSq lam z (kernelRidgeCoeff K lam z) := by
    ext z
    simpa only [← kernelLNMLWeight_apply] using sSup_range_kernelLNMLWeight hK hσ hlam z
  rw [congr_fun hfun y, hfun]

end RepresenterAndLNML

/-! ### 2. Kernel LNML Gaussian Law, Normalizing Constant, and Exact KL Formula -/

section KernelLNMLGaussianAndKL

/-- Algebraic identity for the regularized residual plus RKHS penalty at `\widehat{\beta}_\lambda`:
`\Vert y - K \widehat{\beta}_\lambda(y)\Vert_2^2 + \lambda \widehat{\beta}_\lambda(y)^\top K
\widehat{\beta}_\lambda(y) = \lambda y^\top (K + \lambda I_n)^{-1} y`. -/
theorem kernelRidge_residual_add_penalty {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosSemidef) {lam : ℝ} (hlam : 0 < lam) (y : EuclideanSpace ℝ (Fin n)) :
    ‖y - K.toEuclideanLin (kernelRidgeCoeff K lam y)‖ ^ 2 +
        lam * ⟪kernelRidgeCoeff K lam y, K.toEuclideanLin (kernelRidgeCoeff K lam y)⟫ =
      lam * ⟪y, (K + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹.toEuclideanLin y⟫ := by
  set βhat := kernelRidgeCoeff K lam y
  have hres : y - K.toEuclideanLin βhat = lam • βhat := sub_mul_kernelRidgeCoeff hK hlam y
  have hy : (K + lam • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin βhat = y :=
    add_smul_one_apply_kernelRidgeCoeff hK hlam y
  have hnorm : ‖lam • βhat‖ ^ 2 = lam ^ 2 * ⟪βhat, βhat⟫ := by
    rw [← real_inner_self_eq_norm_sq, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    ring
  calc
    ‖y - K.toEuclideanLin βhat‖ ^ 2 + lam * ⟪βhat, K.toEuclideanLin βhat⟫
      = lam ^ 2 * ⟪βhat, βhat⟫ + lam * ⟪βhat, K.toEuclideanLin βhat⟫ := by rw [hres, hnorm]
    _ = lam * ⟪βhat, (K + lam • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin βhat⟫ := by
        rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, toEuclideanLin_one_apply,
          inner_add_right, inner_smul_right]
        ring
    _ = lam * ⟪y, (K + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹.toEuclideanLin y⟫ := by
        rw [hy, real_inner_comm]
        simp [βhat, kernelRidgeCoeff_apply]

/-- Minimum value of `kernelRidgeGramObjective K y lam` equals
`(\lambda / 2) y^\top (K + \lambda I_n)^{-1} y`. -/
theorem kernelRidgeGramObjective_coeff {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosSemidef) {lam : ℝ} (hlam : 0 < lam) (y : EuclideanSpace ℝ (Fin n)) :
    kernelRidgeGramObjective K y lam (kernelRidgeCoeff K lam y) =
      (lam / 2) * ⟪y, (K + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹.toEuclideanLin y⟫ := by
  have h := kernelRidge_residual_add_penalty hK hlam y
  rw [kernelRidgeGramObjective_apply]
  linarith

/-- Simplified quadratic-form expression for the data-driven objective `pracKernelMDLObj`. -/
theorem pracKernelMDLObj_eq_quadForm {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef)
    (y : EuclideanSpace ℝ (Fin n)) {σSq lam : ℝ} (hσ : 0 < σSq) (hlam : 0 < lam) :
    pracKernelMDLObj K hK.isHermitian y σSq lam =
      (2 * (n : ℝ))⁻¹ *
        (lam / σSq * ⟪y, (K + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹.toEuclideanLin y⟫ +
          ∑ i : Fin n, Real.log (1 + hK.isHermitian.eigenvalues i / lam)) := by
  rw [pracKernelMDLObj_def]
  dsimp only
  have hswap :
      ‖K.toEuclideanLin (kernelRidgeCoeff K lam y) - y‖ ^ 2 =
        ‖y - K.toEuclideanLin (kernelRidgeCoeff K lam y)‖ ^ 2 := by
    rw [norm_sub_rev]
  have h := kernelRidge_residual_add_penalty hK hlam y
  have hσ_ne : σSq ≠ 0 := hσ.ne'
  rw [hswap]
  calc
    (n : ℝ)⁻¹ * (‖y - K.toEuclideanLin (kernelRidgeCoeff K lam y)‖ ^ 2 / (2 * σSq) +
        lam * ⟪kernelRidgeCoeff K lam y, K.toEuclideanLin (kernelRidgeCoeff K lam y)⟫ / (2 * σSq) +
        2⁻¹ * ∑ i : Fin n, Real.log (1 + hK.isHermitian.eigenvalues i / lam))
      = (n : ℝ)⁻¹ *
          ((‖y - K.toEuclideanLin (kernelRidgeCoeff K lam y)‖ ^ 2 +
              lam * ⟪kernelRidgeCoeff K lam y, K.toEuclideanLin (kernelRidgeCoeff K lam y)⟫) /
            (2 * σSq) +
            2⁻¹ * ∑ i : Fin n, Real.log (1 + hK.isHermitian.eigenvalues i / lam)) := by
        ring
    _ = (2 * (n : ℝ))⁻¹ *
          (lam / σSq * ⟪y, (K + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹.toEuclideanLin y⟫ +
            ∑ i : Fin n, Real.log (1 + hK.isHermitian.eigenvalues i / lam)) := by
        rw [h]
        field_simp

private lemma posDef_kernelLNMLCov {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef)
    {σSq lam : ℝ} (hσ : 0 < σSq) (hlam : 0 < lam) :
    ((σSq / lam) • (K + lam • (1 : Matrix (Fin n) (Fin n) ℝ))).PosDef :=
  (posDef_add_smul_one hK hlam).smul (div_pos hσ hlam)

private lemma inv_smul_posDef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {c : ℝ} (hc : c ≠ 0) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  have huA_det : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have hucA_det : IsUnit (c • A).det := by
    rw [Matrix.det_smul, Fintype.card_fin, isUnit_iff_ne_zero]
    exact mul_ne_zero (pow_ne_zero n hc) hA.det_pos.ne'
  have hleft : (c • A)⁻¹ * (c • A) = 1 := Matrix.nonsing_inv_mul (c • A) hucA_det
  have hright : (c • A) * (c⁻¹ • A⁻¹) = 1 := by
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hc, one_smul,
      Matrix.mul_nonsing_inv A huA_det]
  exact left_inv_eq_right_inv hleft hright

private lemma kernelLNMLWeight_coeff_eq_sqrt_det_mul_pdf {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosSemidef) {σSq lam : ℝ} (hσ : 0 < σSq) (hlam : 0 < lam)
    (y : EuclideanSpace ℝ (Fin n)) :
    kernelLNMLWeight K σSq lam y (kernelRidgeCoeff K lam y) =
      Real.sqrt ((lam⁻¹ • (K + lam • (1 : Matrix (Fin n) (Fin n) ℝ))).det) *
        multivariateGaussianPDFReal 0
          ((σSq / lam) • (K + lam • (1 : Matrix (Fin n) (Fin n) ℝ))) y := by
  set B := lam⁻¹ • (K + lam • (1 : Matrix (Fin n) (Fin n) ℝ))
  set S := (σSq / lam) • (K + lam • (1 : Matrix (Fin n) (Fin n) ℝ))
  have hB : B.PosDef := (posDef_add_smul_one hK hlam).smul (inv_pos.mpr hlam)
  have hSB : S = σSq • B := by
    ext i j
    simp only [S, B, Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv]
    ring
  have hS_inv : S⁻¹ = (lam / σSq) • (K + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ := by
    rw [inv_smul_posDef (posDef_add_smul_one hK hlam) (div_pos hσ hlam).ne', inv_div]
  have hdetS : S.det = σSq ^ n * B.det := by rw [hSB, Matrix.det_smul, Fintype.card_fin]
  have hpref :
      Real.sqrt B.det * ((2 * π) ^ (-(n : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)) =
        (2 * π * σSq) ^ (-(n : ℝ) / 2) := by
    rw [hdetS, Real.mul_rpow (by positivity) hB.det_pos.le,
      ← Real.rpow_natCast σSq n, ← Real.rpow_mul hσ.le,
      show (n : ℝ) * (-(1 : ℝ) / 2) = -(n : ℝ) / 2 by ring,
      Real.sqrt_eq_rpow]
    have hcancel : B.det ^ ((1 : ℝ) / 2) * B.det ^ (-(1 : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hB.det_pos]
      norm_num
    calc
      B.det ^ ((1 : ℝ) / 2) *
          ((2 * π) ^ (-(n : ℝ) / 2) * (σSq ^ (-(n : ℝ) / 2) * B.det ^ (-(1 : ℝ) / 2)))
        = ((2 * π) ^ (-(n : ℝ) / 2) * σSq ^ (-(n : ℝ) / 2)) *
            (B.det ^ ((1 : ℝ) / 2) * B.det ^ (-(1 : ℝ) / 2)) := by ring
      _ = (2 * π * σSq) ^ (-(n : ℝ) / 2) := by
          rw [hcancel, mul_one, ← Real.mul_rpow (by positivity) hσ.le]
  rw [kernelLNMLWeight_eq_exp_gramObjective K hσ, kernelRidgeGramObjective_coeff hK hlam,
    multivariateGaussianPDFReal_def]
  simp only [Fintype.card_fin, sub_zero, hS_inv, map_smul, LinearMap.smul_apply, inner_smul_right]
  calc
    (2 * π * σSq) ^ (-(n : ℝ) / 2) *
        Real.exp
          (-(lam / 2 * ⟪y, (K + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹.toEuclideanLin y⟫) /
            σSq)
      = (Real.sqrt B.det * ((2 * π) ^ (-(n : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2))) *
          Real.exp
            (-(lam / σSq *
                ⟪y, (K + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹.toEuclideanLin y⟫) / 2) := by
        rw [hpref]
        congr 2
        ring
    _ = Real.sqrt B.det *
          ((2 * π) ^ (-(n : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
            Real.exp
              (-(lam / σSq *
                  ⟪y, (K + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹.toEuclideanLin y⟫) /
                2)) := by ring

private lemma integral_multivariateGaussianPDFReal_eq_one {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) (m : EuclideanSpace ℝ (Fin n)) :
    ∫ y : EuclideanSpace ℝ (Fin n), multivariateGaussianPDFReal m S y = 1 := by
  have hmeas_eq := multivariateGaussian_eq_withDensity hS m
  have hprob : (multivariateGaussian m S) Set.univ = 1 := measure_univ
  rw [hmeas_eq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hprob
  have hfn_eq :
      multivariateGaussianPDFReal m S = fun y ↦ (multivariateGaussianPDF m S y).toReal := by
    ext y
    exact (toReal_multivariateGaussianPDF m S y).symm
  have hInt : Integrable (multivariateGaussianPDFReal m S) volume := by
    rw [hfn_eq]
    exact integrable_toReal_of_lintegral_ne_top
      (measurable_multivariateGaussianPDF m S).aemeasurable
      (by rw [hprob]; exact ENNReal.one_ne_top)
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall (multivariateGaussianPDFReal_nonneg m S))
    hInt.aestronglyMeasurable,
    ← show multivariateGaussianPDF m S =
        fun y ↦ ENNReal.ofReal (multivariateGaussianPDFReal m S y) from
        multivariateGaussianPDF_def m S,
    hprob, ENNReal.toReal_one]

/-- Closed-form normalizing constant of the kernel LNML code:
`C_{\lambda, \mathcal{K}} = \sqrt{\det(\lambda^{-1} (K + \lambda I_n))}`. -/
theorem kernelNormConst_eq_sqrt_det {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef)
    {σSq lam : ℝ} (hσ : 0 < σSq) (hlam : 0 < lam) :
    kernelNormConst K σSq lam =
      Real.sqrt ((lam⁻¹ • (K + lam • (1 : Matrix (Fin n) (Fin n) ℝ))).det) := by
  rw [kernelNormConst_def]
  simp_rw [kernelLNMLWeight_coeff_eq_sqrt_det_mul_pdf hK hσ hlam]
  rw [integral_const_mul,
    integral_multivariateGaussianPDFReal_eq_one (posDef_kernelLNMLCov hK hσ hlam) 0, mul_one]

/-- The kernel LNML probability measure `\widetilde{\mathbb{Q}}_\lambda` is the centered
multivariate Gaussian `\mathcal{N}(0, (\sigma^2 / \lambda) (K + \lambda I_n))`. -/
theorem kernelLNMLMeasure_eq_multivariateGaussian {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosSemidef) {σSq lam : ℝ} (hσ : 0 < σSq) (hlam : 0 < lam) :
    kernelLNMLMeasure K σSq lam =
      multivariateGaussian 0 ((σSq / lam) • (K + lam • (1 : Matrix (Fin n) (Fin n) ℝ))) := by
  set B := lam⁻¹ • (K + lam • (1 : Matrix (Fin n) (Fin n) ℝ))
  set S := (σSq / lam) • (K + lam • (1 : Matrix (Fin n) (Fin n) ℝ))
  have hB : B.PosDef := (posDef_add_smul_one hK hlam).smul (inv_pos.mpr hlam)
  have hS : S.PosDef := posDef_kernelLNMLCov hK hσ hlam
  have hsqrt_ne : Real.sqrt B.det ≠ 0 := (Real.sqrt_pos.mpr hB.det_pos).ne'
  rw [kernelLNMLMeasure_def, multivariateGaussian_eq_withDensity hS 0, multivariateGaussianPDF_def]
  congr 1
  ext y
  rw [kernelLNMLDensity_apply, kernelLNMLWeight_coeff_eq_sqrt_det_mul_pdf hK hσ hlam y,
    kernelNormConst_eq_sqrt_det hK hσ hlam, mul_div_cancel_left₀ _ hsqrt_ne]

private lemma real_spectral_decomp {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.IsHermitian) :
    K = (hK.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      Matrix.diagonal hK.eigenvalues *
      (hK.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
  have h := hK.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

private lemma unitary_mul_transpose {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.IsHermitian) :
    (hK.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      (hK.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 := by
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Unitary.coe_mul_star_self hK.eigenvectorUnitary

private lemma transpose_mul_unitary {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.IsHermitian) :
    (hK.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ *
      (hK.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Unitary.coe_star_mul_self hK.eigenvectorUnitary

private lemma add_smul_one_spectral {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.IsHermitian)
    (lam : ℝ) :
    K + lam • (1 : Matrix (Fin n) (Fin n) ℝ) =
      (hK.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        Matrix.diagonal (fun i ↦ hK.eigenvalues i + lam) *
        (hK.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
  set U := (hK.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hU : U * Uᵀ = 1 := unitary_mul_transpose hK
  have hdiag :
      Matrix.diagonal (fun i ↦ hK.eigenvalues i + lam) =
        Matrix.diagonal hK.eigenvalues + lam • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hdiag, Matrix.mul_add, Matrix.add_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU]
  rw [← real_spectral_decomp hK]

private lemma inv_add_smul_one_spectral {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef)
    {lam : ℝ} (hlam : 0 < lam) :
    (K + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ =
      (hK.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        Matrix.diagonal (fun i ↦ (hK.isHermitian.eigenvalues i + lam)⁻¹) *
        (hK.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
  set U := (hK.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hU₁ : U * Uᵀ = 1 := unitary_mul_transpose hK.isHermitian
  have hU₂ : Uᵀ * U = 1 := transpose_mul_unitary hK.isHermitian
  have hleft :
      (K + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *
        (K + lam • (1 : Matrix (Fin n) (Fin n) ℝ)) = 1 :=
    inv_mul_add_smul_one hK hlam
  have hdiag_mul :
      Matrix.diagonal (fun i ↦ hK.isHermitian.eigenvalues i + lam) *
          Matrix.diagonal (fun i ↦ (hK.isHermitian.eigenvalues i + lam)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have hfn :
        (fun i ↦ (hK.isHermitian.eigenvalues i + lam) *
            (hK.isHermitian.eigenvalues i + lam)⁻¹) = fun _ ↦ (1 : ℝ) := by
      ext i
      have hpos : 0 < hK.isHermitian.eigenvalues i + lam :=
        add_pos_of_nonneg_of_pos (hK.eigenvalues_nonneg i) hlam
      exact mul_inv_cancel₀ hpos.ne'
    rw [hfn, Matrix.diagonal_one]
  have hright :
      (K + lam • (1 : Matrix (Fin n) (Fin n) ℝ)) *
        (U * Matrix.diagonal (fun i ↦ (hK.isHermitian.eigenvalues i + lam)⁻¹) * Uᵀ) = 1 := by
    conv_lhs => rw [add_smul_one_spectral hK.isHermitian lam]
    have hassoc₁ :
        U * Matrix.diagonal (fun i ↦ hK.isHermitian.eigenvalues i + lam) * Uᵀ *
            (U * Matrix.diagonal (fun i ↦ (hK.isHermitian.eigenvalues i + lam)⁻¹) * Uᵀ) =
          U * (Matrix.diagonal (fun i ↦ hK.isHermitian.eigenvalues i + lam) *
            ((Uᵀ * U) *
              Matrix.diagonal (fun i ↦ (hK.isHermitian.eigenvalues i + lam)⁻¹))) * Uᵀ := by
      simp only [Matrix.mul_assoc]
    rw [hassoc₁, hU₂, Matrix.one_mul, hdiag_mul, Matrix.mul_one, hU₁]
  exact left_inv_eq_right_inv hleft hright

private lemma det_inv_smul_add_smul_one {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.IsHermitian) {lam : ℝ} (hlam : lam ≠ 0) :
    (lam⁻¹ • (K + lam • (1 : Matrix (Fin n) (Fin n) ℝ))).det =
      ∏ i : Fin n, (hK.eigenvalues i / lam + 1) := by
  set U := (hK.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hdetU : U.det * Uᵀ.det = 1 := by
    rw [← Matrix.det_mul, unitary_mul_transpose hK, Matrix.det_one]
  have hmat :
      lam⁻¹ • (K + lam • (1 : Matrix (Fin n) (Fin n) ℝ)) =
        U * Matrix.diagonal (fun i ↦ hK.eigenvalues i / lam + 1) * Uᵀ := by
    rw [add_smul_one_spectral hK lam, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
      field_simp
    · simp [hij]
  rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  calc
    U.det * (∏ i : Fin n, (hK.eigenvalues i / lam + 1)) * Uᵀ.det
      = (U.det * Uᵀ.det) * ∏ i : Fin n, (hK.eigenvalues i / lam + 1) := by ring
    _ = ∏ i : Fin n, (hK.eigenvalues i / lam + 1) := by rw [hdetU, one_mul]

/-- Spectral sum formula for `\log C_{\lambda, \mathcal{K}}`:
`\log C_{\lambda, \mathcal{K}} = \frac{1}{2} \sum_{i=1}^n \log(\rho_i / \lambda + 1)`. -/
theorem log_kernelNormConst_eq_sum {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef)
    {σSq lam : ℝ} (hσ : 0 < σSq) (hlam : 0 < lam) :
    Real.log (kernelNormConst K σSq lam) =
      2⁻¹ * ∑ i : Fin n, Real.log (hK.isHermitian.eigenvalues i / lam + 1) := by
  have hpos : ∀ i : Fin n, 0 < hK.isHermitian.eigenvalues i / lam + 1 := fun i ↦
    add_pos_of_nonneg_of_pos (div_nonneg (hK.eigenvalues_nonneg i) hlam.le) zero_lt_one
  have hprod_pos : 0 < ∏ i : Fin n, (hK.isHermitian.eigenvalues i / lam + 1) :=
    Finset.prod_pos fun i _ ↦ hpos i
  rw [kernelNormConst_eq_sqrt_det hK hσ hlam, det_inv_smul_add_smul_one hK.isHermitian hlam.ne',
    Real.log_sqrt hprod_pos.le, Real.log_prod fun i _ ↦ (hpos i).ne']
  ring

/-- Closed-form Kullback–Leibler divergence between `\mathcal{N}(y^\star, \sigma^2 I_n)` and the
kernel LNML measure `\widetilde{\mathbb{Q}}_\lambda`. -/
theorem toReal_klDiv_kernelLNMLMeasure {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef)
    {σSq lam : ℝ} (hσ : 0 < σSq) (hlam : 0 < lam) (ystar : EuclideanSpace ℝ (Fin n)) :
    (klDiv (multivariateGaussian ystar (σSq • (1 : Matrix (Fin n) (Fin n) ℝ)))
        (kernelLNMLMeasure K σSq lam)).toReal =
      2⁻¹ *
        (lam / σSq * ⟪ystar, (K + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹.toEuclideanLin ystar⟫ +
          ∑ i : Fin n, lam / (lam + hK.isHermitian.eigenvalues i) +
          ∑ i : Fin n, Real.log (hK.isHermitian.eigenvalues i / lam + 1) - (n : ℝ)) := by
  set S₁ := σSq • (1 : Matrix (Fin n) (Fin n) ℝ)
  set S₂ := (σSq / lam) • (K + lam • (1 : Matrix (Fin n) (Fin n) ℝ))
  have hS₁ : S₁.PosDef := (Matrix.PosDef.one (n := Fin n) (R := ℝ)).smul hσ
  have hS₂ : S₂.PosDef := posDef_kernelLNMLCov hK hσ hlam
  rw [kernelLNMLMeasure_eq_multivariateGaussian hK hσ hlam,
    toReal_klDiv_multivariateGaussian ystar 0 hS₁ hS₂]
  have hdet_ratio :
      S₂.det / S₁.det = ∏ i : Fin n, (hK.isHermitian.eigenvalues i / lam + 1) := by
    have hS₂_eq : S₂ = σSq • (lam⁻¹ • (K + lam • (1 : Matrix (Fin n) (Fin n) ℝ))) := by
      ext i j
      simp only [S₂, Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv]
      ring
    have hdet₁ : S₁.det = σSq ^ n := by simp [S₁, Fintype.card_fin]
    have hpow_ne : σSq ^ n ≠ 0 := pow_ne_zero n hσ.ne'
    rw [hS₂_eq, Matrix.det_smul, Fintype.card_fin, hdet₁, mul_div_cancel_left₀ _ hpow_ne,
      det_inv_smul_add_smul_one hK.isHermitian hlam.ne']
  have hpos : ∀ i : Fin n, 0 < hK.isHermitian.eigenvalues i / lam + 1 := fun i ↦
    add_pos_of_nonneg_of_pos (div_nonneg (hK.eigenvalues_nonneg i) hlam.le) zero_lt_one
  have hlog :
      Real.log (S₂.det / S₁.det) =
        ∑ i : Fin n, Real.log (hK.isHermitian.eigenvalues i / lam + 1) := by
    rw [hdet_ratio, Real.log_prod fun i _ ↦ (hpos i).ne']
  have hS₂_inv : S₂⁻¹ = (lam / σSq) • (K + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ := by
    rw [inv_smul_posDef (posDef_add_smul_one hK hlam) (div_pos hσ hlam).ne', inv_div]
  have htrace :
      (S₂⁻¹ * S₁).trace = ∑ i : Fin n, lam / (lam + hK.isHermitian.eigenvalues i) := by
    set U := (hK.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    have hprod : S₂⁻¹ * S₁ = lam • (K + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ := by
      rw [hS₂_inv]
      ext i j
      simp only [S₁, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul]
      have : σSq ≠ 0 := hσ.ne'
      field_simp
    rw [hprod, inv_add_smul_one_spectral hK hlam, Matrix.trace_smul,
      Matrix.trace_mul_cycle U
        (Matrix.diagonal fun i ↦ (hK.isHermitian.eigenvalues i + lam)⁻¹) Uᵀ,
      transpose_mul_unitary hK.isHermitian, Matrix.one_mul, Matrix.trace_diagonal, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [add_comm, div_eq_mul_inv]
  have hquad :
      ⟪(0 : EuclideanSpace ℝ (Fin n)) - ystar,
          S₂⁻¹.toEuclideanLin ((0 : EuclideanSpace ℝ (Fin n)) - ystar)⟫ =
        lam / σSq *
          ⟪ystar, (K + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹.toEuclideanLin ystar⟫ := by
    rw [zero_sub, map_neg, inner_neg_left, inner_neg_right, neg_neg, hS₂_inv, map_smul,
      LinearMap.smul_apply, inner_smul_right]
  rw [hlog, htrace, hquad, Fintype.card_fin]
  ring

private lemma quadForm_inv_add_smul_one_eigenbasis {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.PosSemidef) {lam : ℝ} (hlam : 0 < lam) (ystar : EuclideanSpace ℝ (Fin n)) :
    ⟪ystar, (K + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹.toEuclideanLin ystar⟫ =
      ∑ i : Fin n,
        (((hK.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ.toEuclideanLin
            ystar).ofLp i) ^ 2 /
          (lam + hK.isHermitian.eigenvalues i) := by
  set U := (hK.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  set α := Uᵀ.toEuclideanLin ystar
  rw [inv_add_smul_one_spectral hK hlam, inner_toEuclideanLin_eq_dotProduct]
  have hmul :
      ystar.ofLp ⬝ᵥ
          ((U * Matrix.diagonal (fun i ↦ (hK.isHermitian.eigenvalues i + lam)⁻¹) * Uᵀ) *ᵥ
            ystar.ofLp) =
        α.ofLp ⬝ᵥ
          (Matrix.diagonal (fun i ↦ (hK.isHermitian.eigenvalues i + lam)⁻¹) *ᵥ α.ofLp) := by
    have hα : α.ofLp = Uᵀ *ᵥ ystar.ofLp := rfl
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hα,
      dotProduct_mulVec_transpose, ← hα]
  rw [hmul, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec_diagonal]
  ring

/-- Eigenbasis per-sample Kullback–Leibler divergence formula for the kernel LNML code when
`0 < n`. -/
theorem perSample_klDiv_kernelTrueMeasure_eigenbasis {X : Type*} {n : ℕ} (hn : 0 < n)
    (pts : Fin n → X) (fstar : X → ℝ) {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef)
    {σSq lam : ℝ} (hσ : 0 < σSq) (hlam : 0 < lam) :
    let α :=
      (hK.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ.toEuclideanLin
        (kernelSampleEval pts fstar)
    (n : ℝ)⁻¹ * (klDiv (kernelTrueMeasure pts fstar σSq) (kernelLNMLMeasure K σSq lam)).toReal =
      (2 * (n : ℝ))⁻¹ *
          ∑ i : Fin n,
            (lam / (lam + hK.isHermitian.eigenvalues i)) * ((α.ofLp i) ^ 2 / σSq + 1) +
        (2 * (n : ℝ))⁻¹ * ∑ i : Fin n, Real.log (hK.isHermitian.eigenvalues i / lam + 1) -
        2⁻¹ := by
  intro α
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [kernelTrueMeasure_def, toReal_klDiv_kernelLNMLMeasure hK hσ hlam,
    quadForm_inv_add_smul_one_eigenbasis hK hlam]
  have hsum_combine :
      lam / σSq *
          (∑ i : Fin n, (α.ofLp i) ^ 2 / (lam + hK.isHermitian.eigenvalues i)) +
          ∑ i : Fin n, lam / (lam + hK.isHermitian.eigenvalues i) =
        ∑ i : Fin n,
          (lam / (lam + hK.isHermitian.eigenvalues i)) * ((α.ofLp i) ^ 2 / σSq + 1) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum_combine]
  have hscale : ∀ A B : ℝ,
      (n : ℝ)⁻¹ * (2⁻¹ * (A + B - (n : ℝ))) = (2 * (n : ℝ))⁻¹ * A + (2 * (n : ℝ))⁻¹ * B - 2⁻¹ := by
    intro A B
    field_simp
  exact hscale _ _

end KernelLNMLGaussianAndKL

/-! ### 3. RKHS Sample Norm Inequality, Mercer Expansion, and Kernel MDL-COMP Bound -/

section KernelMDLUpperBound

private lemma sum_eigenvalues_eq_sum_nthEigenvalue {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.IsHermitian) (g : ℝ → ℝ) :
    ∑ i : Fin n, g (hK.eigenvalues i) = ∑ i : Fin n, g (hK.nthEigenvalue i.val) := by
  have hroots₁ := hK.roots_charpoly_eq_eigenvalues
  have hroots₂ := hK.roots_charpoly_eq_eigenvalues₀
  simp only [RCLike.ofReal_real_eq_id, Function.id_comp] at hroots₁ hroots₂
  have hms :
      Multiset.map hK.eigenvalues Finset.univ.val =
        Multiset.map hK.eigenvalues₀ Finset.univ.val :=
    hroots₁.symm.trans hroots₂
  have hsum₀ :
      ∑ i : Fin n, g (hK.eigenvalues i) =
        ∑ j : Fin (Fintype.card (Fin n)), g (hK.eigenvalues₀ j) := by
    calc
      ∑ i : Fin n, g (hK.eigenvalues i)
        = (Multiset.map g (Multiset.map hK.eigenvalues Finset.univ.val)).sum := by
            rw [Multiset.map_map]; rfl
      _ = (Multiset.map g (Multiset.map hK.eigenvalues₀ Finset.univ.val)).sum := by rw [hms]
      _ = ∑ j : Fin (Fintype.card (Fin n)), g (hK.eigenvalues₀ j) := by
            rw [Multiset.map_map]; rfl
  rw [hsum₀]
  refine Fintype.sum_equiv (Fin.castOrderIso (Fintype.card_fin n)).toEquiv _ _ fun j ↦ ?_
  have hj : j.val < Fintype.card (Fin n) := j.isLt
  simp [hK.nthEigenvalue_of_lt hj]

/-- Raskutti–Wainwright–Yu eigenbasis decomposition on any reproducing kernel Hilbert space `H`:
for `K = RKHS.sampleGramMatrix H pts` and `\alpha = U^\top (f^\star)_1^n`, there exists
`\beta \in \mathbb{R}^n` satisfying `\Vert \beta \Vert_2^2 \le \Vert f^\star \Vert_{\mathbb{H}}^2`
and `\alpha_i^2 = \rho_i \beta_i^2` for every `i`. -/
theorem exists_sampleEigenCoord_le_norm_sq {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {n : ℕ}
    (pts : Fin n → X) (fstar : H) :
    let hK := RKHS.sampleGramMatrix_posSemidef H pts
    ∃ β : EuclideanSpace ℝ (Fin n),
      ‖β‖ ^ 2 ≤ ‖fstar‖ ^ 2 ∧
        ∀ i : Fin n,
          (((hK.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ.toEuclideanLin
              (kernelSampleEval pts fstar)).ofLp i) ^ 2 =
            hK.isHermitian.eigenvalues i * (β.ofLp i) ^ 2 := by
  intro hK
  set K := RKHS.sampleGramMatrix H pts
  set U := (hK.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  set ρ := hK.isHermitian.eigenvalues
  set f₀ := RKHS.sampleProj H pts fstar
  obtain ⟨γ, hγ⟩ :=
    (RKHS.mem_sampleSubspace_iff_exists_kernelLinComb (pts := pts) (f := f₀)).mp
      (RKHS.sampleProj_mem pts fstar)
  let g : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 γ
  let v : EuclideanSpace ℝ (Fin n) := Uᵀ.toEuclideanLin g
  let β : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ Real.sqrt (ρ i) * v.ofLp i)
  refine ⟨β, ?_, ?_⟩
  · have hβ_sq : ‖β‖ ^ 2 = ∑ i : Fin n, ρ i * (v.ofLp i) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [RCLike.inner_apply, conj_trivial]
      have hsq : Real.sqrt (ρ i) * Real.sqrt (ρ i) = ρ i :=
        Real.mul_self_sqrt (hK.eigenvalues_nonneg i)
      calc
        (Real.sqrt (ρ i) * v.ofLp i) * (Real.sqrt (ρ i) * v.ofLp i)
          = (Real.sqrt (ρ i) * Real.sqrt (ρ i)) * (v.ofLp i) ^ 2 := by ring
        _ = ρ i * (v.ofLp i) ^ 2 := by rw [hsq]
    have hf₀_sq : ‖f₀‖ ^ 2 = ∑ i : Fin n, ρ i * (v.ofLp i) ^ 2 := by
      rw [← hγ, RKHS.norm_sq_kernelLinComb]
      have hv : v.ofLp = Uᵀ *ᵥ γ := rfl
      change γ ⬝ᵥ (K *ᵥ γ) = ∑ i, ρ i * (v.ofLp i) ^ 2
      rw [real_spectral_decomp hK.isHermitian, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, ← hv, dotProduct_mulVec_transpose, ← hv, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mulVec_diagonal]
      ring
    have hle : ‖f₀‖ ^ 2 ≤ ‖fstar‖ ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg f₀, norm_nonneg fstar])
        (RKHS.norm_sampleProj_le pts fstar)
    linarith
  · intro i
    have hy : kernelSampleEval pts fstar = K.toEuclideanLin g := by
      calc
        kernelSampleEval pts fstar = kernelSampleEval pts f₀ := by
          ext j; simp [f₀, RKHS.sampleProj_apply_sample]
        _ = K.toEuclideanLin g := by
          rw [← hγ]; exact kernelSampleEval_kernelLinComb pts g
    have hα_vec :
        (Uᵀ.toEuclideanLin (kernelSampleEval pts fstar)).ofLp = Matrix.diagonal ρ *ᵥ v.ofLp := by
      rw [hy]
      change Uᵀ *ᵥ (K *ᵥ γ) = Matrix.diagonal ρ *ᵥ (Uᵀ *ᵥ γ)
      rw [real_spectral_decomp hK.isHermitian, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, transpose_mul_unitary hK.isHermitian,
        Matrix.one_mulVec]
    have hα_i : (Uᵀ.toEuclideanLin (kernelSampleEval pts fstar)).ofLp i = ρ i * v.ofLp i := by
      rw [hα_vec, Matrix.mulVec_diagonal]
    have hsq : Real.sqrt (ρ i) ^ 2 = ρ i := Real.sq_sqrt (hK.eigenvalues_nonneg i)
    rw [hα_i]
    change (ρ i * v.ofLp i) ^ 2 = ρ i * (Real.sqrt (ρ i) * v.ofLp i) ^ 2
    rw [mul_pow, mul_pow, hsq]
    ring

/-- Sample evaluation quadratic form bound `(f^\star_1^n)^\top (K + \lambda I_n)^{-1} f^\star_1^n
\le \Vert f^\star \Vert_{\mathbb{H}}^2` for every `0 < lam`. -/
theorem kernelSampleEval_quadForm_inv_le_norm_sq {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {n : ℕ}
    (pts : Fin n → X) (fstar : H) {lam : ℝ} (hlam : 0 < lam) :
    ⟪kernelSampleEval pts fstar,
        (RKHS.sampleGramMatrix H pts + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹.toEuclideanLin
          (kernelSampleEval pts fstar)⟫ ≤
      ‖fstar‖ ^ 2 := by
  set hK := RKHS.sampleGramMatrix_posSemidef H pts
  obtain ⟨β, hβ_norm, hβ_coord⟩ := exists_sampleEigenCoord_le_norm_sq pts fstar
  rw [quadForm_inv_add_smul_one_eigenbasis hK hlam]
  have hsum_le :
      ∑ i : Fin n,
          (((hK.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ.toEuclideanLin
              (kernelSampleEval pts fstar)).ofLp i) ^ 2 /
            (lam + hK.isHermitian.eigenvalues i) ≤
        ∑ i : Fin n, (β.ofLp i) ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [hβ_coord i]
    have hρ : 0 ≤ hK.isHermitian.eigenvalues i := hK.eigenvalues_nonneg i
    have hden : 0 < lam + hK.isHermitian.eigenvalues i := by positivity
    rw [mul_div_right_comm]
    have hfrac : hK.isHermitian.eigenvalues i / (lam + hK.isHermitian.eigenvalues i) ≤ 1 :=
      div_le_one_of_le₀ (by linarith) hden.le
    nlinarith [sq_nonneg (β.ofLp i)]
  have hβ_sum : ∑ i : Fin n, (β.ofLp i) ^ 2 = ‖β‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, sq]
  linarith

/-- Under a Mercer eigen-expansion `IsMercerEigenExpansion H ν μ φ`, every entry of the sample Gram
matrix `K_{ij}` admits the series representation `\sum_{k=0}^\infty \mu_k \phi_k(x_i) \phi_k(x_j)`,
formalizing `K = \Psi_X \mathfrak{D} \Psi_X^\top`. -/
theorem sampleGramMatrix_hasSum_of_mercer {X : Type*} [MeasurableSpace X] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    {ν : Measure X} {μ : ℕ → ℝ} {φ : ℕ → X → ℝ}
    (hM : IsMercerEigenExpansion H ν μ φ) {n : ℕ} (pts : Fin n → X) (i j : Fin n) :
    HasSum (fun k ↦ μ k * φ k (pts i) * φ k (pts j)) (RKHS.sampleGramMatrix H pts i j) := by
  obtain ⟨_, _, _, _, hker, _⟩ := (isMercerEigenExpansion_iff H ν μ φ).mp hM
  rw [RKHS.sampleGramMatrix_apply]
  exact hker (pts i) (pts j)

/-- Under a Mercer eigen-expansion `IsMercerEigenExpansion H ν μ φ`, every `fstar : H` admits an
`\ell^2(\mathbb{N})` coefficient sequence `a` with `\sum_k a_k^2 = \Vert f^\star \Vert_H^2` and
`y^\star = \Psi_X \mathfrak{D}^{1/2} a` at the observed covariates `pts`. -/
theorem exists_sampleEval_hasSum_of_mercer {X : Type*} [MeasurableSpace X] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    {ν : Measure X} {μ : ℕ → ℝ} {φ : ℕ → X → ℝ}
    (hM : IsMercerEigenExpansion H ν μ φ) {n : ℕ} (pts : Fin n → X) (fstar : H) :
    ∃ a : ℕ → ℝ,
      Summable (fun k ↦ (a k) ^ 2) ∧
        (∑' k, (a k) ^ 2) = ‖fstar‖ ^ 2 ∧
        ∀ i : Fin n,
          HasSum (fun k ↦ Real.sqrt (μ k) * a k * φ k (pts i))
            ((kernelSampleEval pts fstar).ofLp i) := by
  obtain ⟨_, _, _, _, _, hexp⟩ := (isMercerEigenExpansion_iff H ν μ φ).mp hM
  obtain ⟨a, hsum, hnorm, heval⟩ := hexp fstar
  exact ⟨a, hsum, hnorm, fun i ↦ by rw [kernelSampleEval_apply]; exact heval (pts i)⟩

/-- Upper-bound objective
`\frac{\lambda}{2 n} \frac{\Vert f^\star \Vert_{\mathbb{H}}^2}{\sigma^2} +
\frac{1}{2 n} \sum_{i=1}^n \log(\rho_i / \lambda + 1)`
for kernel `MDL-COMP` at regularization parameter `lam`. -/
noncomputable def kernelMDLUpperObj {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.IsHermitian)
    (normSq σSq lam : ℝ) : ℝ :=
  (lam / (2 * (n : ℝ))) * (normSq / σSq) +
    (2 * (n : ℝ))⁻¹ * ∑ i : Fin n, Real.log (hK.eigenvalues i / lam + 1)

theorem kernelMDLUpperObj_def {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.IsHermitian)
    (normSq σSq : ℝ) :
    kernelMDLUpperObj hK normSq σSq = fun lam ↦
      (lam / (2 * (n : ℝ))) * (normSq / σSq) +
        (2 * (n : ℝ))⁻¹ * ∑ i : Fin n, Real.log (hK.eigenvalues i / lam + 1) := by rfl

@[simp, grind =]
theorem kernelMDLUpperObj_apply {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.IsHermitian)
    (normSq σSq lam : ℝ) :
    kernelMDLUpperObj hK normSq σSq lam =
      (lam / (2 * (n : ℝ))) * (normSq / σSq) +
        (2 * (n : ℝ))⁻¹ * ∑ i : Fin n, Real.log (hK.eigenvalues i / lam + 1) := by rfl

/-- Rewriting `kernelMDLUpperObj` in terms of decreasingly sorted eigenvalues `nthEigenvalue`. -/
theorem kernelMDLUpperObj_eq_nthEigenvalue {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.IsHermitian) (normSq σSq lam : ℝ) :
    kernelMDLUpperObj hK normSq σSq lam =
      (lam / (2 * (n : ℝ))) * (normSq / σSq) +
        (2 * (n : ℝ))⁻¹ * ∑ i : Fin n, Real.log (hK.nthEigenvalue i.val / lam + 1) := by
  rw [kernelMDLUpperObj_apply,
    sum_eigenvalues_eq_sum_nthEigenvalue hK (fun r ↦ Real.log (r / lam + 1))]

private lemma toReal_klDiv_kernelTrueMeasure_le_unnormalized {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {n : ℕ}
    (pts : Fin n → X) (fstar : H) {σSq lam : ℝ} (hσ : 0 < σSq) (hlam : 0 < lam) :
    let hK := RKHS.sampleGramMatrix_posSemidef H pts
    (klDiv (kernelTrueMeasure pts fstar σSq)
        (kernelLNMLMeasure (RKHS.sampleGramMatrix H pts) σSq lam)).toReal ≤
      (lam / (2 * σSq)) * ‖fstar‖ ^ 2 +
        2⁻¹ * ∑ i : Fin n, Real.log (hK.isHermitian.eigenvalues i / lam + 1) := by
  intro hK
  rw [kernelTrueMeasure_def, toReal_klDiv_kernelLNMLMeasure hK hσ hlam]
  have hquad := kernelSampleEval_quadForm_inv_le_norm_sq pts fstar hlam
  have hquad_scaled :
      lam / σSq *
          ⟪kernelSampleEval pts fstar,
            (RKHS.sampleGramMatrix H pts + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹.toEuclideanLin
              (kernelSampleEval pts fstar)⟫ ≤
        lam / σSq * ‖fstar‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hquad (div_nonneg hlam.le hσ.le)
  have htrace_le : ∑ i : Fin n, lam / (lam + hK.isHermitian.eigenvalues i) ≤ (n : ℝ) := by
    calc
      ∑ i : Fin n, lam / (lam + hK.isHermitian.eigenvalues i)
        ≤ ∑ _i : Fin n, (1 : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hρ : 0 ≤ hK.isHermitian.eigenvalues i := hK.eigenvalues_nonneg i
            exact div_le_one_of_le₀ (by linarith) (by positivity)
      _ = (n : ℝ) := by simp
  have hscale : 2⁻¹ * (lam / σSq * ‖fstar‖ ^ 2) = (lam / (2 * σSq)) * ‖fstar‖ ^ 2 := by ring
  linarith

/-- Pointwise per-sample KL upper bound for a fixed regularization parameter `0 < lam`. -/
theorem perSample_klDiv_kernelTrueMeasure_le {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {n : ℕ}
    (pts : Fin n → X) (fstar : H) {σSq lam : ℝ} (hσ : 0 < σSq) (hlam : 0 < lam) :
    (n : ℝ)⁻¹ *
        (klDiv (kernelTrueMeasure pts fstar σSq)
            (kernelLNMLMeasure (RKHS.sampleGramMatrix H pts) σSq lam)).toReal ≤
      kernelMDLUpperObj (RKHS.sampleGramMatrix_posSemidef H pts).isHermitian (‖fstar‖ ^ 2)
        σSq lam := by
  have hunnorm := toReal_klDiv_kernelTrueMeasure_le_unnormalized pts fstar hσ hlam
  have hmul := mul_le_mul_of_nonneg_left hunnorm (inv_nonneg.mpr (Nat.cast_nonneg n))
  rw [kernelMDLUpperObj_apply]
  have hrhs :
      (n : ℝ)⁻¹ *
          ((lam / (2 * σSq)) * ‖fstar‖ ^ 2 +
            2⁻¹ * ∑ i : Fin n,
              Real.log ((RKHS.sampleGramMatrix_posSemidef H pts).isHermitian.eigenvalues i /
                lam + 1)) =
        (lam / (2 * (n : ℝ))) * (‖fstar‖ ^ 2 / σSq) +
          (2 * (n : ℝ))⁻¹ * ∑ i : Fin n,
            Real.log ((RKHS.sampleGramMatrix_posSemidef H pts).isHermitian.eigenvalues i /
              lam + 1) := by
    ring
  linarith

/-- Nonnegativity of `kernelMDLUpperObj` for positive-semidefinite `K`, `0 ≤ normSq`, `0 < σSq`,
and `0 < lam`. -/
theorem kernelMDLUpperObj_nonneg {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.PosSemidef)
    {normSq σSq lam : ℝ} (hnorm : 0 ≤ normSq) (hσ : 0 < σSq) (hlam : 0 < lam) :
    0 ≤ kernelMDLUpperObj hK.isHermitian normSq σSq lam := by
  rw [kernelMDLUpperObj_apply]
  refine add_nonneg (by positivity) (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_))
  apply Real.log_nonneg
  have hρ : 0 ≤ hK.isHermitian.eigenvalues i := hK.eigenvalues_nonneg i
  have : 0 ≤ hK.isHermitian.eigenvalues i / lam := div_nonneg hρ hlam.le
  linarith

private lemma kernelMDLComp_le_upperObj_of_pos {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {n : ℕ}
    (pts : Fin n → X) (fstar : H) {σSq lam : ℝ} (hσ : 0 < σSq) (hlam : 0 < lam) :
    kernelMDLComp pts fstar (RKHS.sampleGramMatrix H pts) σSq ≤
      kernelMDLUpperObj (RKHS.sampleGramMatrix_posSemidef H pts).isHermitian (‖fstar‖ ^ 2)
        σSq lam := by
  set K := RKHS.sampleGramMatrix H pts
  have hK : K.PosSemidef := RKHS.sampleGramMatrix_posSemidef H pts
  set Pstar := kernelTrueMeasure pts fstar σSq
  set Q := kernelLNMLMeasure K σSq lam
  have hQ_mem : Q ∈ kernelLNMLFamily K σSq :=
    (mem_kernelLNMLFamily_iff K σSq Q).mpr ⟨lam, hlam, rfl⟩
  have hfin : klDiv Pstar Q ≠ ⊤ := by
    rw [show Pstar = multivariateGaussian (kernelSampleEval pts fstar)
        (σSq • (1 : Matrix (Fin n) (Fin n) ℝ)) from kernelTrueMeasure_def pts fstar σSq,
      show Q = multivariateGaussian 0 ((σSq / lam) • (K + lam • (1 : Matrix (Fin n) (Fin n) ℝ)))
        from kernelLNMLMeasure_eq_multivariateGaussian hK hσ hlam]
    exact klDiv_multivariateGaussian_ne_top
      ((Matrix.PosDef.one (n := Fin n) (R := ℝ)).smul hσ)
      (posDef_kernelLNMLCov hK hσ hlam)
  have hropt : optimalRedundancy Pstar (kernelLNMLFamily K σSq) ≤ (klDiv Pstar Q).toReal := by
    rw [optimalRedundancy_def]
    exact ENNReal.toReal_mono hfin (iInf₂_le Q hQ_mem)
  have hcomp : kernelMDLComp pts fstar K σSq ≤ (n : ℝ)⁻¹ * (klDiv Pstar Q).toReal := by
    rw [kernelMDLComp_def]
    exact mul_le_mul_of_nonneg_left hropt (inv_nonneg.mpr (Nat.cast_nonneg n))
  exact le_trans hcomp (perSample_klDiv_kernelTrueMeasure_le pts fstar hσ hlam)

/-- Infimum bound on kernel `MDL-COMP` over positive regularization parameters `lam > 0`. -/
theorem kernelMDLComp_le_iInf {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {n : ℕ}
    (pts : Fin n → X) (fstar : H) {σSq : ℝ} (hσ : 0 < σSq) :
    let hK := RKHS.sampleGramMatrix_posSemidef H pts
    kernelMDLComp pts fstar (RKHS.sampleGramMatrix H pts) σSq ≤
      ⨅ lam : Set.Ioi (0 : ℝ),
        ((lam : ℝ) / (2 * (n : ℝ)) * (‖fstar‖ ^ 2 / σSq) +
          (2 * (n : ℝ))⁻¹ * ∑ i : Fin n,
            Real.log (hK.isHermitian.eigenvalues i / (lam : ℝ) + 1)) := by
  intro hK
  have : Nonempty (Set.Ioi (0 : ℝ)) := ⟨⟨1, zero_lt_one⟩⟩
  refine le_ciInf fun lam ↦ ?_
  simpa only [kernelMDLUpperObj_apply] using
    kernelMDLComp_le_upperObj_of_pos pts fstar hσ lam.2

/-- Sorted-eigenvalue `sInf` formulation of the upper bound on kernel `MDL-COMP`. -/
theorem kernelMDLComp_le_sInf_nthEigenvalue {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {n : ℕ}
    (pts : Fin n → X) (fstar : H) {σSq : ℝ} (hσ : 0 < σSq) :
    let hK := RKHS.sampleGramMatrix_posSemidef H pts
    kernelMDLComp pts fstar (RKHS.sampleGramMatrix H pts) σSq ≤
      sInf
        ((fun lam ↦
            (lam / (2 * (n : ℝ))) * (‖fstar‖ ^ 2 / σSq) +
              (2 * (n : ℝ))⁻¹ * ∑ i : Fin n,
                Real.log (hK.isHermitian.nthEigenvalue i.val / lam + 1)) ''
          Set.Ioi 0) := by
  intro hK
  refine le_csInf ⟨_, ⟨1, zero_lt_one, rfl⟩⟩ ?_
  rintro _ ⟨lam, hlam, rfl⟩
  dsimp only
  rw [← kernelMDLUpperObj_eq_nthEigenvalue]
  exact kernelMDLComp_le_upperObj_of_pos pts fstar hσ hlam

/-- If `\mathcal{K}(x, x) = 1` for all `x`, the sample Gram matrix has trace equal to `n`. -/
theorem sampleGramMatrix_trace_of_unit_diag {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {n : ℕ}
    (pts : Fin n → X) (hdiag : ∀ x : X, RKHS.kernel H x x 1 = 1) :
    (RKHS.sampleGramMatrix H pts).trace = (n : ℝ) := by
  rw [Matrix.trace]
  simp [RKHS.sampleGramMatrix_apply, hdiag]

private lemma sum_nthEigenvalue_eq_trace {n : ℕ} {K : Matrix (Fin n) (Fin n) ℝ}
    (hK : K.IsHermitian) :
    ∑ i : Fin n, hK.nthEigenvalue i.val = K.trace := by
  rw [← sum_eigenvalues_eq_sum_nthEigenvalue hK (fun x ↦ x)]
  set U := (hK.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  conv_rhs => rw [real_spectral_decomp hK]
  rw [Matrix.trace_mul_cycle U (Matrix.diagonal hK.eigenvalues) Uᵀ, transpose_mul_unitary hK,
    Matrix.one_mul, Matrix.trace_diagonal]

/-- For `0 < n` and a unit-diagonal kernel `\mathcal{K}(x, x) = 1`, the largest eigenvalue of the
`n \times n` sample Gram matrix is at least `1`. -/
theorem one_le_sampleGramMatrix_nthEigenvalue_zero {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {n : ℕ} (hn : 0 < n)
    (pts : Fin n → X) (hdiag : ∀ x : X, RKHS.kernel H x x 1 = 1) :
    1 ≤ (RKHS.sampleGramMatrix_posSemidef H pts).isHermitian.nthEigenvalue 0 := by
  set hK := RKHS.sampleGramMatrix_posSemidef H pts
  have hsum : ∑ i : Fin n, hK.isHermitian.nthEigenvalue i.val = (n : ℝ) := by
    rw [sum_nthEigenvalue_eq_trace, sampleGramMatrix_trace_of_unit_diag pts hdiag]
  have hle :
      ∑ i : Fin n, hK.isHermitian.nthEigenvalue i.val ≤
        (n : ℝ) * hK.isHermitian.nthEigenvalue 0 := by
    calc
      ∑ i : Fin n, hK.isHermitian.nthEigenvalue i.val
        ≤ ∑ _i : Fin n, hK.isHermitian.nthEigenvalue 0 :=
            Finset.sum_le_sum fun i _ ↦ hK.nthEigenvalue_antitone (Nat.zero_le i.val)
      _ = (n : ℝ) * hK.isHermitian.nthEigenvalue 0 := by simp
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  nlinarith

end KernelMDLUpperBound

end Papers.arxiv_2006_10189
