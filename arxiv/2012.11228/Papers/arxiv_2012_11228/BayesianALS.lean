module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clara Menzen, Manon Kok, Kim Batselier,
   "Alternating Linear Scheme in a Bayesian Framework for Low-Rank Tensor Approximation",
   arXiv:2012.11228, https://arxiv.org/abs/2012.11228, DOI: https://doi.org/10.1137/20m1386414.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2012_11228.Defs
public import Papers.arxiv_2012_11228.TensorPreliminaries
public import Papers.arxiv_2012_11228.Orthogonalization
public import PaperLib.Probability.Filtering.KalmanRecursion
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import TauCeti.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import TauCeti.LinearAlgebra.Matrix.Block

/-!
# Bayesian Alternating Linear Scheme for Low-Rank Tensor Approximation

Formalization of the noisy observation model (`eq:lrnoisy`), independent component Gaussian priors
(`eq:allpriorsind`, `eq:onepriorind`), single-component posterior update (`lem:post`), normal
equation and high-SNR limits (`cor:normaleq`, `eq:covvar`), joint posterior conditional slices and
block-coordinate MAP ascent across CP, Tucker, and Tensor-Train formats (`thm:jointpost`),
Algorithm 3.1 (`alg:noqr`), Example 3.4 (`fig:ex1`), and recursive multi-sample covariance updates
(`6_NumExp.tex`) of Clara Menzen, Manon Kok, and Kim Batselier (`arXiv:2012.11228`), proved under
standard Lean axioms.

## Source correspondence
* `1_Introduction.tex`: .
* `3_BayesianALS.tex`: ,
  , , , ,
  , .
* `6_NumExp.tex`: , ,
  , , and Section 6.3.

## Formalization Notes
None.
-/

public section
open Filter Matrix MeasureTheory ProbabilityTheory TauCeti.Probability TensorTrain
open scoped Kronecker Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2012_11228

local notation "mGauss" => multivariateGaussian
local notation "gaussPDF" => multivariateGaussianPDFReal
local notation "Euc" => EuclideanSpace ℝ
local notation "toE2" => WithLp.toLp 2
local notation "sumSplit" => EuclideanSpace.sumEquivProd
/-! ### 1. Noisy measurement model, SNR, and relative error metrics -/
section NoisyModelAndMetrics
variable {ι : Type*} [Fintype ι]
/-- Gaussian observation law `𝒩(y_lr, σ² I)` for additive isotropic Gaussian noise. -/
noncomputable def noisyObservationLaw [DecidableEq ι] (y_lr : ι → ℝ) (σ : ℝ) : Measure (Euc ι) :=
  mGauss (toE2 y_lr) ((σ ^ 2) • (1 : Matrix ι ι ℝ))
theorem noisyObservationLaw_def [DecidableEq ι] (y_lr : ι → ℝ) (σ : ℝ) :
    noisyObservationLaw y_lr σ = mGauss (toE2 y_lr) ((σ ^ 2) • 1) := by rfl
theorem noisyObservationLaw_eq_map [DecidableEq ι] (y_lr : ι → ℝ) (σ : ℝ) :
    (mGauss (0 : Euc ι) 1).map (fun z ↦ toE2 y_lr + σ • z) = noisyObservationLaw y_lr σ := by
  rw [map_add_smul_multivariateGaussian 0 PosSemidef.one _ σ, smul_zero, add_zero]; rfl
/-- Signal-to-noise ratio in decibels `10 log₁₀(‖y‖₂² / ‖ε‖₂²)`. -/
noncomputable def snrDB (y eps : ι → ℝ) : ℝ :=
  10 * Real.logb 10 ((∑ i : ι, (y i) ^ 2) / (∑ i : ι, (eps i) ^ 2))
theorem snrDB_def (y eps : ι → ℝ) : snrDB y eps =
    10 * Real.logb 10 ((∑ i : ι, (y i) ^ 2) / (∑ i : ι, (eps i) ^ 2)) := by rfl
theorem snrDB_eq_zero_iff {y eps : ι → ℝ} (hy : 0 < ∑ i : ι, (y i) ^ 2) (heps : 0 < ∑ i : ι,
    (eps i) ^ 2) : snrDB y eps = 0 ↔ ∑ i : ι, (y i) ^ 2 = ∑ i : ι, (eps i) ^ 2 := by
  have hd := div_pos hy heps; rw [snrDB_def, mul_eq_zero, or_iff_right (by norm_num), Real.logb,
    div_eq_zero_iff, or_iff_left (Real.log_pos (by norm_num : (1 : ℝ) < 10)).ne',
    Real.log_eq_zero]
  exact ⟨fun h ↦ (div_eq_one_iff_eq heps.ne').mp ((h.resolve_left hd.ne').resolve_right
    (by linarith)), fun h ↦ Or.inr (Or.inl ((div_eq_one_iff_eq heps.ne').mpr h))⟩
theorem snrDB_pos_of_sq_sum_gt {y eps : ι → ℝ} (hpos : 0 < ∑ i : ι, (eps i) ^ 2)
    (hgt : ∑ i : ι, (eps i) ^ 2 < ∑ i : ι, (y i) ^ 2) : 0 < snrDB y eps := by
  rw [snrDB_def]; exact mul_pos (by norm_num) (Real.logb_pos (by norm_num)
    ((one_lt_div hpos).mpr hgt))
/-- Relative `ℓ₂` approximation error `‖y_truth - g‖₂ / ‖y_truth‖₂` against ground truth. -/
noncomputable def relErrorTruth (y_truth g : ι → ℝ) : ℝ :=
  ‖(EuclideanSpace.equiv ι ℝ).symm (y_truth - g)‖ / ‖(EuclideanSpace.equiv ι ℝ).symm y_truth‖
theorem relErrorTruth_def (y_truth g : ι → ℝ) : relErrorTruth y_truth g = ‖(EuclideanSpace.equiv ι
    ℝ).symm (y_truth - g)‖ / ‖(EuclideanSpace.equiv ι ℝ).symm y_truth‖ := by rfl
theorem relErrorTruth_nonneg (y_truth g : ι → ℝ) : 0 ≤ relErrorTruth y_truth g :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)
@[simp] theorem relErrorTruth_self (y_truth : ι → ℝ) : relErrorTruth y_truth y_truth = 0 := by
  rw [relErrorTruth_def, sub_self, map_zero, norm_zero, zero_div]
/-- Relative `ℓ₂` residual error `‖y - g‖₂ / ‖y‖₂` against noisy measurements. -/
noncomputable def relErrorMeas (y g : ι → ℝ) : ℝ :=
  ‖(EuclideanSpace.equiv ι ℝ).symm (y - g)‖ / ‖(EuclideanSpace.equiv ι ℝ).symm y‖
theorem relErrorMeas_def (y g : ι → ℝ) : relErrorMeas y g = ‖(EuclideanSpace.equiv ι ℝ).symm
    (y - g)‖ / ‖(EuclideanSpace.equiv ι ℝ).symm y‖ := by rfl
theorem relErrorMeas_nonneg (y g : ι → ℝ) : 0 ≤ relErrorMeas y g :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)
end NoisyModelAndMetrics
/-! ### 2. Independent component Gaussian priors (`(3.1)` and `(3.2)`) -/
section IndependentPriors
variable {N : ℕ} {κ : Fin N → Type*}
/-- Projection extracting component `i` from a stacked vector on `(j : Fin N) × κ j`. -/
def blockProj (i : Fin N) (g : Euc ((j : Fin N) × κ j)) : Euc (κ i) := toE2 fun k ↦ g ⟨i, k⟩
@[simp, grind =] theorem blockProj_apply (i : Fin N) (g : Euc ((j : Fin N) × κ j)) (k : κ i) :
    blockProj i g k = g ⟨i, k⟩ := by rfl
/-- Stacking map packing `N` component vectors into `(i : Fin N) × κ i`. -/
def blockPack (m : (i : Fin N) → Euc (κ i)) : Euc ((i : Fin N) × κ i) := toE2 fun p ↦ m p.1 p.2
@[simp, grind =] theorem blockPack_apply (m : (i : Fin N) → Euc (κ i)) (p : (i : Fin N) × κ i) :
    blockPack m p = m p.1 p.2 := by rfl
private lemma inner_toEuclideanLin_eq_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (x : Euc ι) : inner ℝ x (A.toEuclideanLin x) = dotProduct x.ofLp (A *ᵥ
      x.ofLp) := by simp only [PiLp.inner_apply, dotProduct, Matrix.toLpLin_apply,
    RCLike.inner_apply, conj_trivial, mul_comm]
private lemma blockDiagonal'_quadForm [∀ i, Fintype (κ i)]
    (A : (i : Fin N) → Matrix (κ i) (κ i) ℝ) (x : ((i : Fin N) × κ i) → ℝ) : dotProduct x
      (Matrix.blockDiagonal' A *ᵥ x) = ∑ i : Fin N, dotProduct (fun k ↦ x ⟨i, k⟩) (A i *ᵥ fun l ↦
      x ⟨i, l⟩) := by
  let _ := fun i ↦ Classical.decEq (κ i)
  simp only [dotProduct, Fintype.sum_sigma, Matrix.mulVec, Matrix.blockDiagonal'_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_; congr 1
  rw [Finset.sum_eq_single i (fun _ _ hj ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hj])
    (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
private lemma posDef_blockDiagonal' [∀ i, Finite (κ i)] {P₀ : (i : Fin N) → Matrix (κ i) (κ i) ℝ}
    (hP₀ : ∀ i, (P₀ i).PosDef) : (Matrix.blockDiagonal' P₀).PosDef := by
  let _ : ∀ i, Fintype (κ i) := fun i ↦ Fintype.ofFinite (κ i)
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx ↦ ?_⟩
  · ext ⟨i, k⟩ ⟨j, l⟩; simp only [Matrix.conjTranspose_apply, Matrix.blockDiagonal'_apply]
    by_cases hij : i = j; · subst hij; simpa using (hP₀ i).isHermitian.apply k l
    · simp [hij, Ne.symm hij]
  · simp only [star_trivial, blockDiagonal'_quadForm]
    obtain ⟨i₀, hi₀⟩ : ∃ i, (fun k : κ i ↦ x ⟨i, k⟩) ≠ 0 := by
      by_contra! hall; exact hx (funext fun ⟨i, k⟩ ↦ congr_fun (hall i) k)
    exact Finset.sum_pos' (fun i _ ↦ by simpa [star_trivial] using
      (hP₀ i).posSemidef.dotProduct_mulVec_nonneg _) ⟨i₀, Finset.mem_univ i₀, by
      simpa [star_trivial] using (hP₀ i₀).dotProduct_mulVec_pos hi₀⟩
private lemma inv_blockDiagonal' [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    {P₀ : (i : Fin N) → Matrix (κ i) (κ i) ℝ} (hP₀ : ∀ i, (P₀ i).PosDef) :
    (Matrix.blockDiagonal' P₀)⁻¹ = Matrix.blockDiagonal' (fun i ↦ (P₀ i)⁻¹) :=
  Matrix.inv_eq_right_inv <| by rw [← Matrix.blockDiagonal'_mul, show (fun k ↦ P₀ k * (P₀ k)⁻¹) =
    1 from funext fun i ↦ Matrix.mul_nonsing_inv _ ((P₀ i).isUnit_iff_isUnit_det.mp
      (hP₀ i).isUnit), Matrix.blockDiagonal'_one]
private lemma prod_rpow_of_pos {M : ℕ} (f : Fin M → ℝ) (hf : ∀ i, 0 < f i) (r : ℝ) :
    (∏ i : Fin M, f i) ^ r = ∏ i : Fin M, (f i) ^ r := by
  induction M with | zero => simp | succ M ih => rw [Fin.prod_univ_succ, Fin.prod_univ_succ,
    Real.mul_rpow (hf 0).le (Finset.prod_nonneg fun i _ ↦ (hf i.succ).le), ih _ (fun _ ↦ hf _)]
section IndexedPriors
variable [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
theorem jointPriorPDF_eq_prod (m₀ : (i : Fin N) → Euc (κ i)) {P₀ : (i : Fin N) → Matrix (κ i)
    (κ i) ℝ} (hP₀ : ∀ i, (P₀ i).PosDef) (g : Euc ((i : Fin N) × κ i)) :
    gaussPDF (blockPack m₀) (Matrix.blockDiagonal' P₀) g =
      ∏ i : Fin N, gaussPDF (m₀ i) (P₀ i) (blockProj i g) := by
  simp only [multivariateGaussianPDFReal_def, Finset.prod_mul_distrib]
  rw [show (2 * Real.pi) ^ (-(Fintype.card ((i : Fin N) × κ i) : ℝ) / 2) = ∏ i : Fin N,
      (2 * Real.pi) ^ (-(Fintype.card (κ i) : ℝ) / 2) by rw [Fintype.card_sigma, Nat.cast_sum,
    neg_div, Finset.sum_div, ← Real.rpow_sum_of_pos (by positivity)]; congr 1; simp [neg_div],
    show (Matrix.blockDiagonal' P₀).det ^ (-(1 : ℝ) / 2) = ∏ i : Fin N, (P₀ i).det ^
      (-(1 : ℝ) / 2) from Matrix.det_blockDiagonal' P₀ ▸ prod_rpow_of_pos _ (fun i ↦
        (hP₀ i).det_pos) _,
    show Real.exp (-inner ℝ (g - blockPack m₀) ((Matrix.blockDiagonal' P₀)⁻¹.toEuclideanLin
        (g - blockPack m₀)) / 2) = ∏ i : Fin N, Real.exp (-inner ℝ (blockProj i g - m₀ i)
        ((P₀ i)⁻¹.toEuclideanLin (blockProj i g - m₀ i)) / 2) by
    rw [inv_blockDiagonal' hP₀, inner_toEuclideanLin_eq_dotProduct, blockDiagonal'_quadForm,
      neg_div, Finset.sum_div, ← Finset.sum_neg_distrib, ← Real.exp_sum]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_toEuclideanLin_eq_dotProduct, neg_div]; rfl]
/-- Index equivalence isolating component `n` as `Sum.inl` and `{i // i ≠ n}` as `Sum.inr`. -/
def jointSiteSplitEquiv (κ : Fin N → Type*) (n : Fin N) :
    (κ n ⊕ ((i : {i : Fin N // i ≠ n}) × κ i.1)) ≃ ((i : Fin N) × κ i) where
  toFun | Sum.inl k => ⟨n, k⟩ | Sum.inr ⟨⟨i, _⟩, k⟩ => ⟨i, k⟩
  invFun p := if h : p.1 = n then Sum.inl (h ▸ p.2) else Sum.inr ⟨⟨p.1, h⟩, p.2⟩
  left_inv | Sum.inl _ => by simp | Sum.inr ⟨⟨_, hi⟩, _⟩ => by simp [hi]
  right_inv | ⟨i, _⟩ => by by_cases h : i = n; (· subst h; simp); (· simp [h])
/-- Joint Gaussian prior mean reindexed with component `n` in `Sum.inl`. -/
def jointSplitMean (m₀ : (i : Fin N) → Euc (κ i)) (n : Fin N) : Euc (κ n ⊕ ((i : {i : Fin N //
    i ≠ n}) × κ i.1)) := toE2 fun x ↦ blockPack m₀ (jointSiteSplitEquiv κ n x)
/-- Joint block-diagonal Gaussian prior covariance reindexed with component `n` in `Sum.inl`. -/
def jointSplitCov (P₀ : (i : Fin N) → Matrix (κ i) (κ i) ℝ) (n : Fin N) : Matrix (κ n ⊕
    ((i : {i : Fin N // i ≠ n}) × κ i.1)) (κ n ⊕ ((i : {i : Fin N // i ≠ n}) × κ i.1)) ℝ :=
  (Matrix.blockDiagonal' P₀).submatrix (jointSiteSplitEquiv κ n) (jointSiteSplitEquiv κ n)
theorem gaussianCondKernel_jointSplitCov (m₀ : (i : Fin N) → Euc (κ i)) (P₀ : (i : Fin N) →
    Matrix (κ i) (κ i) ℝ) (n : Fin N) (g_rest : Euc ((i : {i : Fin N // i ≠ n}) × κ i.1)) :
    (jointSplitMean m₀ n).gaussianCondKernel (jointSplitCov P₀ n) g_rest =
      mGauss (m₀ n) (P₀ n) := by
  have h12 : (jointSplitCov P₀ n).submatrix Sum.inl Sum.inr = 0 := by ext k ⟨⟨_, hi⟩, l⟩; simp [
    jointSplitCov, jointSiteSplitEquiv, Matrix.blockDiagonal'_apply, hi.symm]
  have h11 : (jointSplitCov P₀ n).submatrix Sum.inl Sum.inl = P₀ n := by
    ext k l; simp [jointSplitCov, jointSiteSplitEquiv, Matrix.blockDiagonal'_apply]
  have hm1 : (sumSplit (jointSplitMean m₀ n)).1 = m₀ n := by ext k; rfl
  rw [EuclideanSpace.gaussianCondKernel_apply, EuclideanSpace.gaussianCondMean_def,
    Matrix.gaussianCondCov_def, h12, h11, hm1]; simp
theorem condDistrib_jointSplit_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (n : Fin N) (G : Ω → Euc (κ n ⊕ ((i : {i : Fin N // i ≠ n}) × κ i.1)))
    (m₀ : (i : Fin N) → Euc (κ i)) {P₀ : (i : Fin N) → Matrix (κ i) (κ i) ℝ}
    (hP₀ : ∀ i, (P₀ i).PosDef) (hG : HasLaw G (mGauss (jointSplitMean m₀ n) (jointSplitCov P₀ n))
      P) : condDistrib (fun ω ↦ (sumSplit (G ω)).1) (fun ω ↦ (sumSplit (G ω)).2) P =ᵐ[
      P.map (fun ω ↦ (sumSplit (G ω)).2)] fun _ ↦ mGauss (m₀ n) (P₀ n) :=
  (TauCeti.Probability.condDistrib_multivariateGaussian G (jointSplitMean m₀ n) hG
    ((posDef_blockDiagonal' hP₀).submatrix (jointSiteSplitEquiv κ n).injective).posSemidef).trans
    (.of_forall (gaussianCondKernel_jointSplitCov m₀ P₀ n))
theorem jointPriorPDF_div_marginal_eq (m₀ : (i : Fin N) → Euc (κ i)) {P₀ : (i : Fin N) →
    Matrix (κ i) (κ i) ℝ} (hP₀ : ∀ i, (P₀ i).PosDef) (n : Fin N) (g : Euc ((i : Fin N) × κ i)) :
    gaussPDF (blockPack m₀) (Matrix.blockDiagonal' P₀) g / (∏ i ∈ Finset.univ.erase n,
      gaussPDF (m₀ i) (P₀ i) (blockProj i g)) = gaussPDF (m₀ n) (P₀ n) (blockProj n g) := by
  rw [jointPriorPDF_eq_prod m₀ hP₀ g, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ n)]
  exact mul_div_cancel_right₀ _ (Finset.prod_pos fun i _ ↦ multivariateGaussianPDFReal_pos
    (hP₀ i).det_pos _ _).ne'
end IndexedPriors
end IndependentPriors

/-! ### 3. Single-component Bayesian ALS update (`Lemma 3.1`) -/
private lemma posDef_noiseCov {ι : Type*} [DecidableEq ι] {σ : ℝ} (hσ : σ ≠ 0) :
    ((σ ^ 2) • (1 : Matrix ι ι ℝ)).PosDef := Matrix.PosDef.one.smul (sq_pos_of_ne_zero hσ)
private lemma inv_noiseCov {ι : Type*} [Fintype ι] [DecidableEq ι] {σ : ℝ} (hσ : σ ≠ 0) :
    ((σ ^ 2) • (1 : Matrix ι ι ℝ))⁻¹ = (1 / σ ^ 2) • (1 : Matrix ι ι ℝ) := Matrix.inv_eq_right_inv
  (by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_one_div_cancel (pow_ne_zero 2 hσ),
    one_smul, Matrix.one_mul])
/-- Joint Gaussian covariance of `(g_n, y)` for prior `𝒩(m₀, P₀)` and `y = U g_n + ε`. -/
def singleStepJointCov {K J : Type*} [Fintype K] [DecidableEq J]
    (P₀ : Matrix K K ℝ) (U : Matrix J K ℝ) (σ : ℝ) : Matrix (K ⊕ J) (K ⊕ J) ℝ :=
  Matrix.fromBlocks P₀ (P₀ * Uᵀ) (U * P₀) (U * P₀ * Uᵀ + (σ ^ 2) • 1)
private lemma singleStepJointCov_factor {K J : Type*} [Fintype K] [DecidableEq K] [Fintype J]
    [DecidableEq J] (P₀ : Matrix K K ℝ) (U : Matrix J K ℝ) (σ : ℝ) :
    singleStepJointCov P₀ U σ = Matrix.fromBlocks 1 0 U 1 * Matrix.fromBlocks P₀ 0 0
      ((σ ^ 2) • (1 : Matrix J J ℝ)) * Matrix.fromBlocks 1 Uᵀ 0 1 := by
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]; simp [singleStepJointCov,
    Matrix.mul_assoc]
private lemma posSemidef_singleStepJointCov {K J : Type*} [Fintype K] [Finite J] [DecidableEq J]
    {P₀ : Matrix K K ℝ} (hP₀ : P₀.PosDef) (U : Matrix J K ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    (singleStepJointCov P₀ U σ).PosSemidef := by
  let _ := Classical.decEq K; let _ := Fintype.ofFinite J; rw [singleStepJointCov_factor]
  let L : Matrix (K ⊕ J) (K ⊕ J) ℝ := Matrix.fromBlocks 1 0 U 1
  have hB : (Matrix.fromBlocks P₀ 0 0 ((σ ^ 2) • (1 : Matrix J J ℝ))).PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩
    · rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, hP₀.isHermitian.eq,
        (posDef_noiseCov hσ).isHermitian.eq]; simp
    · have h1 : 0 ≤ (x ∘ Sum.inl) ⬝ᵥ P₀ *ᵥ (x ∘ Sum.inl) := by
        simpa [star_trivial] using hP₀.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inl)
      have h2 : 0 ≤ (x ∘ Sum.inr) ⬝ᵥ ((σ ^ 2) • 1) *ᵥ (x ∘ Sum.inr) := by
        simpa [star_trivial] using (posDef_noiseCov hσ).posSemidef.dotProduct_mulVec_nonneg _
      simpa [star_trivial, dotProduct, Fintype.sum_sum_type, Matrix.mulVec] using add_nonneg h1 h2
  rw [← show Lᴴ = Matrix.fromBlocks 1 Uᵀ 0 1 by ext (i | i) (j | j) <;> simp [L,
    Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]]; exact hB.mul_mul_conjTranspose_same L

section LemmaPost
variable {K J : Type*} [Fintype K] [DecidableEq K] [Fintype J]
theorem bayesianALSPostCov_eq_kalmanMeasUpdateCov [DecidableEq J] {P₀ : Matrix K K ℝ}
    (hP₀ : P₀.PosDef) (U : Matrix J K ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    bayesianALSPostCov P₀ U σ = kalmanMeasUpdateCov U ((σ ^ 2) • (1 : Matrix J J ℝ)) P₀ := by
  rw [kalmanMeasUpdateCov_eq_inv_precision U hP₀ (posDef_noiseCov hσ), inv_noiseCov hσ,
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, bayesianALSPostCov_def]
theorem posDef_bayesianALSPostCov {P₀ : Matrix K K ℝ} (hP₀ : P₀.PosDef) (U : Matrix J K ℝ)
    {σ : ℝ} (hσ : σ ≠ 0) : (bayesianALSPostCov P₀ U σ).PosDef := by
  let _ := Classical.decEq J; rw [bayesianALSPostCov_eq_kalmanMeasUpdateCov hP₀ U hσ]
  exact posDef_kalmanMeasUpdateCov_of_posDef U hP₀ (posDef_noiseCov hσ)
theorem inv_bayesianALSPostCov {P₀ : Matrix K K ℝ} (hP₀ : P₀.PosDef) (U : Matrix J K ℝ)
    {σ : ℝ} (hσ : σ ≠ 0) : (bayesianALSPostCov P₀ U σ)⁻¹ = P₀⁻¹ + (1 / σ ^ 2) • (Uᵀ * U) := by
  let _ := Classical.decEq J; rw [bayesianALSPostCov_eq_kalmanMeasUpdateCov hP₀ U hσ,
    inv_kalmanMeasUpdateCov_eq_precision U hP₀ (posDef_noiseCov hσ), inv_noiseCov hσ,
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
theorem bayesianALSPostMean_eq_kalman [DecidableEq J] (m₀ : K → ℝ) {P₀ : Matrix K K ℝ}
    (hP₀ : P₀.PosDef) (U : Matrix J K ℝ) {σ : ℝ} (hσ : σ ≠ 0) (y : J → ℝ) :
    bayesianALSPostMean m₀ P₀ U σ y = m₀ + kalmanFilterGain U ((σ ^ 2) • 1) P₀ *ᵥ
      (y - U *ᵥ m₀) := by
  let K_gain := kalmanFilterGain U ((σ ^ 2) • 1) P₀
  have hK : K_gain = (1 / σ ^ 2) • (bayesianALSPostCov P₀ U σ * Uᵀ) := by
    dsimp only [K_gain]; rw [kalmanFilterGain_eq_mul_inv U hP₀.posSemidef (posDef_noiseCov hσ),
      inv_noiseCov hσ, Matrix.mul_smul, Matrix.mul_one,
      bayesianALSPostCov_eq_kalmanMeasUpdateCov hP₀ U hσ]
  have hP0_inv := Matrix.mul_nonsing_inv P₀ (P₀.isUnit_iff_isUnit_det.mp hP₀.isUnit)
  have hP_id : bayesianALSPostCov P₀ U σ * P₀⁻¹ = 1 - K_gain * U := by
    dsimp only [K_gain]; rw [bayesianALSPostCov_eq_kalmanMeasUpdateCov hP₀ U hσ,
      kalmanMeasUpdateCov_eq_sub, Matrix.sub_mul, hP0_inv, Matrix.mul_assoc _ P₀ P₀⁻¹, hP0_inv,
      Matrix.mul_one]
  rw [bayesianALSPostMean_def, mulVec_add, mulVec_smul, mulVec_mulVec, ← Matrix.smul_mulVec, ← hK,
    mulVec_mulVec, hP_id, sub_mulVec, one_mulVec, mulVec_sub, mulVec_mulVec]; ext i; simp; ring
theorem posSemidef_prior_sub_bayesianALSPostCov {P₀ : Matrix K K ℝ} (hP₀ : P₀.PosDef)
    (U : Matrix J K ℝ) {σ : ℝ} (hσ : σ ≠ 0) : (P₀ - bayesianALSPostCov P₀ U σ).PosSemidef := by
  let _ := Classical.decEq J
  rw [show P₀ - bayesianALSPostCov P₀ U σ = kalmanFilterGain U ((σ ^ 2) • 1) P₀ *
      kalmanInnovCov U ((σ ^ 2) • 1) P₀ * (kalmanFilterGain U ((σ ^ 2) • 1) P₀)ᵀ by
    rw [bayesianALSPostCov_eq_kalmanMeasUpdateCov hP₀ U hσ,
      kalmanMeasUpdateCov_eq_sub_quad U hP₀.posSemidef (posDef_noiseCov hσ)]; abel]
  exact (posDef_kalmanInnovCov U hP₀.posSemidef
    (posDef_noiseCov hσ)).posSemidef.mul_mul_conjTranspose_same _
theorem trace_bayesianALSPostCov_le {P₀ : Matrix K K ℝ} (hP₀ : P₀.PosDef) (U : Matrix J K ℝ)
    {σ : ℝ} (hσ : σ ≠ 0) : Matrix.trace (bayesianALSPostCov P₀ U σ) ≤ Matrix.trace P₀ := by
  have htr := (posSemidef_prior_sub_bayesianALSPostCov hP₀ U hσ).trace_nonneg
  rwa [Matrix.trace_sub, sub_nonneg] at htr
/-- Joint Gaussian mean of `(g_n, y)` for prior mean `m₀` and linear observation map `U`. -/
def singleStepJointMean (m₀ : K → ℝ) (U : Matrix J K ℝ) : Euc (K ⊕ J) :=
  toE2 (Sum.elim m₀ (U *ᵥ m₀))
theorem gaussianCondCov_singleStepJointCov [DecidableEq J] {P₀ : Matrix K K ℝ} (hP₀ : P₀.PosDef)
    (U : Matrix J K ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    (singleStepJointCov P₀ U σ).gaussianCondCov = bayesianALSPostCov P₀ U σ := by
  have hS₂₂ : ((singleStepJointCov P₀ U σ).submatrix Sum.inr Sum.inr).PosDef :=
    posDef_kalmanInnovCov U hP₀.posSemidef (posDef_noiseCov hσ)
  rw [Matrix.gaussianCondCov_of_posDef hS₂₂, bayesianALSPostCov_eq_kalmanMeasUpdateCov hP₀ U hσ,
    kalmanMeasUpdateCov_eq_sub, kalmanFilterGain_def]
  change P₀ - P₀ * Uᵀ * (U * P₀ * Uᵀ + (σ ^ 2) • 1)⁻¹ * (U * P₀) = _; simp only [Matrix.mul_assoc]
theorem gaussianCondMean_singleStepJointMean [DecidableEq J] (m₀ : K → ℝ) {P₀ : Matrix K K ℝ}
    (hP₀ : P₀.PosDef) (U : Matrix J K ℝ) {σ : ℝ} (hσ : σ ≠ 0) (y : J → ℝ) :
    (singleStepJointMean m₀ U).gaussianCondMean (singleStepJointCov P₀ U σ) (toE2 y) =
      toE2 (bayesianALSPostMean m₀ P₀ U σ y) := by
  have hS₂₂ : ((singleStepJointCov P₀ U σ).submatrix Sum.inr Sum.inr).PosDef :=
    posDef_kalmanInnovCov U hP₀.posSemidef (posDef_noiseCov hσ)
  rw [EuclideanSpace.gaussianCondMean_of_posDef _ hS₂₂,
    bayesianALSPostMean_eq_kalman m₀ hP₀ U hσ y]; ext i; rfl
theorem condDistrib_bayesianALSSingleComponent [DecidableEq J] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (Z : Ω → Euc (K ⊕ J)) (m₀ : K → ℝ) {P₀ : Matrix K K ℝ}
    (hP₀ : P₀.PosDef) (U : Matrix J K ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (hZ : HasLaw Z (mGauss (singleStepJointMean m₀ U) (singleStepJointCov P₀ U σ)) P) :
    condDistrib (fun ω ↦ (sumSplit (Z ω)).1) (fun ω ↦ (sumSplit (Z ω)).2) P =ᵐ[
      P.map (fun ω ↦ (sumSplit (Z ω)).2)] fun y_obs ↦
      mGauss (toE2 (bayesianALSPostMean m₀ P₀ U σ y_obs.ofLp)) (bayesianALSPostCov P₀ U σ) := by
  refine (TauCeti.Probability.condDistrib_multivariateGaussian Z (singleStepJointMean m₀ U) hZ
    (posSemidef_singleStepJointCov hP₀ U hσ)).trans (.of_forall fun y_obs ↦ ?_)
  rw [EuclideanSpace.gaussianCondKernel_apply, gaussianCondCov_singleStepJointCov hP₀ U hσ,
    gaussianCondMean_singleStepJointMean m₀ hP₀ U hσ y_obs.ofLp]
private lemma dotProduct_mulVec_eq_transpose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (u : n → ℝ) (v : m → ℝ) : dotProduct (A *ᵥ u) v = dotProduct u (Aᵀ *ᵥ v) :=
  by rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose,
    Matrix.transpose_transpose, dotProduct_comm]
private lemma dotProduct_posDef_inv_mulVec {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : A.PosDef) (v u : m → ℝ) :
    dotProduct (A *ᵥ v) (A⁻¹ *ᵥ u) = dotProduct u v := by
  rw [dotProduct_mulVec_eq_transpose, hA.isHermitian.isSymm.eq, mulVec_mulVec,
    Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA.isUnit), one_mulVec, dotProduct_comm]
/-- Pointwise Gaussian Bayes identity `p(y | g) p(g) / p(y) = 𝒩(g; m_n^+, P_n^+)`. -/
theorem bayesianALS_pdf_bayes_rule [DecidableEq J] (m₀ : K → ℝ) {P₀ : Matrix K K ℝ}
    (hP₀ : P₀.PosDef) (U : Matrix J K ℝ) {σ : ℝ} (hσ : σ ≠ 0) (g : K → ℝ) (y : J → ℝ) :
    gaussPDF (toE2 (U *ᵥ g)) ((σ ^ 2) • 1) (toE2 y) * gaussPDF (toE2 m₀) P₀ (toE2 g) /
      gaussPDF (toE2 (U *ᵥ m₀)) (U * P₀ * Uᵀ + (σ ^ 2) • 1) (toE2 y) =
      gaussPDF (toE2 (bayesianALSPostMean m₀ P₀ U σ y)) (bayesianALSPostCov P₀ U σ) (toE2 g) := by
  set R : Matrix J J ℝ := (σ ^ 2) • 1; set S_inn : Matrix J J ℝ := U * P₀ * Uᵀ + R
  set P_post := bayesianALSPostCov P₀ U σ; set m_post := bayesianALSPostMean m₀ P₀ U σ y
  have hR : R.PosDef := posDef_noiseCov hσ
  have hS_inn : S_inn.PosDef := posDef_kalmanInnovCov U hP₀.posSemidef hR
  have hdet_rpow : R.det ^ (-(1 : ℝ) / 2) * P₀.det ^ (-(1 : ℝ) / 2) /
      S_inn.det ^ (-(1 : ℝ) / 2) = P_post.det ^ (-(1 : ℝ) / 2) := by
    let _ := Matrix.invertibleOfIsUnitDet S_inn (S_inn.isUnit_iff_isUnit_det.mp hS_inn.isUnit)
    have h1 : (singleStepJointCov P₀ U σ).det = P₀.det * R.det := by
      rw [singleStepJointCov_factor, Matrix.det_mul, Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂,
        Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one,
        Matrix.det_one]; ring
    have h2 : (singleStepJointCov P₀ U σ).det = S_inn.det * P_post.det := by
      rw [singleStepJointCov, Matrix.det_fromBlocks₂₂, Matrix.invOf_eq_nonsing_inv,
        show P_post = bayesianALSPostCov P₀ U σ from rfl,
        bayesianALSPostCov_eq_kalmanMeasUpdateCov hP₀ U hσ, kalmanMeasUpdateCov_eq_sub,
        kalmanFilterGain_def]; simp [S_inn, R, Matrix.mul_assoc]
    rw [← Real.mul_rpow hR.det_pos.le hP₀.det_pos.le, ← Real.div_rpow
      (mul_nonneg hR.det_pos.le hP₀.det_pos.le) hS_inn.det_pos.le,
      (div_eq_iff hS_inn.det_pos.ne').mpr (by linarith)]
  have hquad_rel : dotProduct (y - U *ᵥ g) (R⁻¹ *ᵥ (y - U *ᵥ g)) +
      dotProduct (g - m₀) (P₀⁻¹ *ᵥ (g - m₀)) - dotProduct (y - U *ᵥ m₀)
      (S_inn⁻¹ *ᵥ (y - U *ᵥ m₀)) = dotProduct (g - m_post) (P_post⁻¹ *ᵥ (g - m_post)) := by
    set r₀ := y - U *ᵥ m₀; set v := S_inn⁻¹ *ᵥ r₀; set d := g - m_post
    have hSv : S_inn *ᵥ v = r₀ := by rw [mulVec_mulVec,
      Matrix.mul_nonsing_inv S_inn (S_inn.isUnit_iff_isUnit_det.mp hS_inn.isUnit), one_mulVec]
    have hm_step : m_post - m₀ = P₀ *ᵥ (Uᵀ *ᵥ v) := by rw [show m_post = bayesianALSPostMean m₀
      P₀ U σ y from rfl, bayesianALSPostMean_eq_kalman m₀ hP₀ U hσ y, add_sub_cancel_left,
      kalmanFilterGain_def, ← mulVec_mulVec, ← mulVec_mulVec]
    have hy_g : y - U *ᵥ g = R *ᵥ v - U *ᵥ d := by
      have hr : y - U *ᵥ m_post = R *ᵥ v := calc y - U *ᵥ m_post
        _ = r₀ - U *ᵥ (m_post - m₀) := by rw [mulVec_sub]; ext i; simp [r₀]
        _ = S_inn *ᵥ v - (U * P₀ * Uᵀ) *ᵥ v := by rw [hSv, hm_step, mulVec_mulVec, mulVec_mulVec]
        _ = R *ᵥ v := by rw [← sub_mulVec]; simp [S_inn]
      calc y - U *ᵥ g = (y - U *ᵥ m_post) - U *ᵥ d := by dsimp [d]; rw [mulVec_sub]; abel
        _ = R *ᵥ v - U *ᵥ d := by rw [hr]
    have hg_m0 : g - m₀ = P₀ *ᵥ (Uᵀ *ᵥ v) + d := by dsimp [d]; rw [← hm_step]; abel
    have hRy_g : R⁻¹ *ᵥ (y - U *ᵥ g) = v - R⁻¹ *ᵥ (U *ᵥ d) := by rw [hy_g, mulVec_sub,
      mulVec_mulVec, Matrix.nonsing_inv_mul R (R.isUnit_iff_isUnit_det.mp hR.isUnit), one_mulVec]
    have hPg_m0 : P₀⁻¹ *ᵥ (g - m₀) = Uᵀ *ᵥ v + P₀⁻¹ *ᵥ d := by rw [hg_m0, mulVec_add,
      mulVec_mulVec, Matrix.nonsing_inv_mul P₀ (P₀.isUnit_iff_isUnit_det.mp hP₀.isUnit),
      one_mulVec]
    have hc0 : dotProduct (R *ᵥ v) v + dotProduct (P₀ *ᵥ (Uᵀ *ᵥ v)) (Uᵀ *ᵥ v) =
        dotProduct r₀ v := by rw [← dotProduct_mulVec_eq_transpose U _ v,
      mulVec_mulVec (Uᵀ *ᵥ v) U P₀, mulVec_mulVec v (U * P₀) Uᵀ, ← add_dotProduct, ← add_mulVec,
      add_comm R, hSv]
    have hcd : dotProduct (U *ᵥ d) (R⁻¹ *ᵥ (U *ᵥ d)) + dotProduct d (P₀⁻¹ *ᵥ d) =
        dotProduct d (P_post⁻¹ *ᵥ d) := by rw [inv_noiseCov hσ, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, inv_bayesianALSPostCov hP₀ U hσ,
      add_mulVec, Matrix.smul_mulVec, ← mulVec_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul, ← dotProduct_mulVec_eq_transpose U d (U *ᵥ d), add_comm]
    rw [hRy_g, hy_g, hPg_m0, hg_m0]; simp only [sub_dotProduct, dotProduct_sub, add_dotProduct,
      dotProduct_add, dotProduct_posDef_inv_mulVec hR v (U *ᵥ d),
      dotProduct_posDef_inv_mulVec hP₀ (Uᵀ *ᵥ v) d, dotProduct_mulVec_eq_transpose U d v]
    linarith [hc0, hcd]
  simp only [multivariateGaussianPDFReal_def]
  rw [show toE2 y - toE2 (U *ᵥ g) = toE2 (y - U *ᵥ g) from rfl, show toE2 g - toE2 m₀ =
    toE2 (g - m₀) from rfl, show toE2 y - toE2 (U *ᵥ m₀) = toE2 (y - U *ᵥ m₀) from rfl,
    show toE2 g - toE2 m_post = toE2 (g - m_post) from rfl]
  simp_rw [inner_toEuclideanLin_eq_dotProduct]
  have hpi := mul_div_cancel_left₀ ((2 * Real.pi) ^ (-(Fintype.card K : ℝ) / 2))
    (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi) (-(Fintype.card J : ℝ) / 2)).ne'
  rw [show ∀ a₁ b₁ c₁ a₂ b₂ c₂ d e : ℝ, (a₁ * b₁ * c₁) * (a₂ * b₂ * c₂) / (a₁ * d * e) =
      (a₁ * a₂ / a₁) * (b₁ * b₂ / d) * (c₁ * c₂ / e) by
    intro _ _ _ _ _ _ _ _; simp only [div_eq_mul_inv, _root_.mul_inv_rev]; ring,
    hpi, hdet_rpow, ← Real.exp_add, ← Real.exp_sub]; congr 4; linarith
end LemmaPost

/-! ### 4. Vanishing prior-precision and high-SNR limits (`Corollary 3.2`) -/
section CorollaryLimits
variable {K J : Type*} [Fintype K] [DecidableEq K] [Fintype J]
private lemma continuousAt_matrix_inv_of_isUnit {M : Matrix K K ℝ} (hM : IsUnit M) :
    ContinuousAt Inv.inv M := by
  rw [show (Inv.inv : Matrix K K ℝ → Matrix K K ℝ) = fun A ↦ A.det⁻¹ • A.adjugate from
    funext fun A ↦ by ext i j; rw [Matrix.inv_def]; simp]
  exact ((Continuous.matrix_det continuous_id).continuousAt.inv₀ (M.isUnit_iff_isUnit_det.mp
    hM).ne_zero).smul (Continuous.matrix_adjugate continuous_id).continuousAt
private lemma inv_smul_eq_inv_smul_inv {A : Matrix K K ℝ} (hA : IsUnit A) {c : ℝ} (hc : c ≠ 0) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := Matrix.inv_eq_right_inv (by rw [Matrix.smul_mul, Matrix.mul_smul,
  smul_smul, mul_inv_cancel₀ hc, one_smul,
  Matrix.mul_nonsing_inv _ (A.isUnit_iff_isUnit_det.mp hA)])
private lemma inv_add_smul_gram_eq {P₀ : Matrix K K ℝ} (hP₀ : P₀.PosDef) (U : Matrix J K ℝ)
    {c : ℝ} (hc : 0 < c) : (P₀⁻¹ + c • (Uᵀ * U))⁻¹ = c⁻¹ • (c⁻¹ • P₀⁻¹ + Uᵀ * U)⁻¹ := by
  have hpos := (hP₀.inv.smul (inv_pos.mpr hc)).add_posSemidef (by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self U)
  rw [show P₀⁻¹ + c • (Uᵀ * U) = c • (c⁻¹ • P₀⁻¹ + Uᵀ * U) by rw [smul_add, smul_smul,
    mul_inv_cancel₀ hc.ne', one_smul], inv_smul_eq_inv_smul_inv hpos.isUnit hc.ne']
theorem tendsto_bayesianALSPostCov_of_tendsto_inv {α : Type*} {l : Filter α}
    (P₀ : α → Matrix K K ℝ) (hP₀ : Tendsto (fun t ↦ (P₀ t)⁻¹) l (𝓝 0)) (U : Matrix J K ℝ)
    {σ : ℝ} (hσ : σ ≠ 0) (hU : IsUnit (Uᵀ * U)) :
    Tendsto (fun t ↦ bayesianALSPostCov (P₀ t) U σ) l (𝓝 ((σ ^ 2) • (Uᵀ * U)⁻¹)) := by
  have hu := IsUnit.smul (Units.mk0 (1 / σ ^ 2) (one_div_ne_zero (pow_ne_zero 2 hσ))) hU
  rw [← show ((1 / σ ^ 2) • (Uᵀ * U))⁻¹ = (σ ^ 2) • (Uᵀ * U)⁻¹ by
    rw [inv_smul_eq_inv_smul_inv hU (one_div_ne_zero (pow_ne_zero 2 hσ)), one_div, inv_inv]]
  simp_rw [bayesianALSPostCov_def]
  exact (continuousAt_matrix_inv_of_isUnit hu).tendsto.comp
    (by simpa using hP₀.add tendsto_const_nhds)
/-- Vanishing prior-precision limit of the posterior mean: `m_n^+ → (Uᵀ U)⁻¹ Uᵀ y`. -/
theorem tendsto_bayesianALSPostMean_of_tendsto_inv {α : Type*} {l : Filter α} (m₀ : K → ℝ)
    (P₀ : α → Matrix K K ℝ) (hP₀ : Tendsto (fun t ↦ (P₀ t)⁻¹) l (𝓝 0)) (U : Matrix J K ℝ)
    {σ : ℝ} (hσ : σ ≠ 0) (hU : IsUnit (Uᵀ * U)) (y : J → ℝ) :
    Tendsto (fun t ↦ bayesianALSPostMean m₀ (P₀ t) U σ y) l (𝓝 ((Uᵀ * U)⁻¹ *ᵥ (Uᵀ *ᵥ y))) := by
  have hm : Tendsto (fun t ↦ (P₀ t)⁻¹ *ᵥ m₀) l (𝓝 0) := by
    have hc : Continuous (fun A : Matrix K K ℝ ↦ A *ᵥ m₀) :=
      continuous_id.matrix_mulVec continuous_const
    simpa [Function.comp_def] using (hc.tendsto 0).comp hP₀
  have hprod : Tendsto (fun t ↦ bayesianALSPostMean m₀ (P₀ t) U σ y) l (𝓝 (((σ ^ 2) • (Uᵀ *
      U)⁻¹) *ᵥ ((1 / σ ^ 2) • (Uᵀ *ᵥ y)))) := by
    simp_rw [bayesianALSPostMean_def]
    exact ((continuous_fst.matrix_mulVec continuous_snd : Continuous fun p : Matrix K K ℝ ×
      (K → ℝ) ↦ p.1 *ᵥ p.2).tendsto _).comp ((tendsto_bayesianALSPostCov_of_tendsto_inv P₀ hP₀ U
      hσ hU).prodMk_nhds (by simpa using tendsto_const_nhds.add hm))
  rwa [Matrix.smul_mulVec, mulVec_smul, smul_smul, mul_one_div_cancel (pow_ne_zero 2 hσ),
    one_smul] at hprod
theorem isLeastSquaresSol_normalEq_limit (U : Matrix J K ℝ) (hU : IsUnit (Uᵀ * U)) (y : J → ℝ) :
    U.IsLeastSquaresSol (toE2 y) (toE2 ((Uᵀ * U)⁻¹ *ᵥ (Uᵀ *ᵥ y))) := by
  rw [Matrix.isLeastSquaresSol_iff_normal_mulVec, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (mulVec_mulVec _ _ _).trans (by rw [Matrix.mul_nonsing_inv _ ((Uᵀ *
    U).isUnit_iff_isUnit_det.mp hU), one_mulVec])
theorem tendsto_bayesianALSPostMean_isotropic_atTop (m₀ : K → ℝ) (U : Matrix J K ℝ)
    {σ : ℝ} (hσ : σ ≠ 0) (hU : IsUnit (Uᵀ * U)) (y : J → ℝ) :
    Tendsto (fun b : ℝ ↦ bayesianALSPostMean m₀ ((b ^ 2) • 1) U σ y) Filter.atTop
      (𝓝 ((Uᵀ * U)⁻¹ *ᵥ (Uᵀ *ᵥ y))) := by
  refine tendsto_bayesianALSPostMean_of_tendsto_inv m₀ _ ?_ U hσ hU y
  refine (by simpa using (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num)) :
    Tendsto (fun b : ℝ ↦ 1 / b ^ 2) Filter.atTop (𝓝 0)).smul_const (1 : Matrix K K ℝ) :
    Tendsto (fun b : ℝ ↦ (1 / b ^ 2) • (1 : Matrix K K ℝ)) Filter.atTop (𝓝 0)).congr' ?_
  filter_upwards [Filter.eventually_ne_atTop (0 : ℝ)] with b hb; exact (inv_noiseCov hb).symm
theorem tendsto_bayesianALSPostMean_isotropic_pinv_atTop (U : Matrix J K ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (y : J → ℝ) : Tendsto (fun b : ℝ ↦ bayesianALSPostMean 0 ((b ^ 2) • 1) U σ y) Filter.atTop
      (𝓝 (U.pinv *ᵥ y)) := by
  have hlam : Tendsto (fun b : ℝ ↦ σ ^ 2 / b ^ 2) Filter.atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num)), by
      filter_upwards [Filter.eventually_ne_atTop (0 : ℝ)] with b hb
      exact div_pos (sq_pos_of_ne_zero hσ) (sq_pos_of_ne_zero hb)⟩
  refine (((continuous_id.matrix_mulVec continuous_const).tendsto _).comp
    ((Matrix.tendsto_tikhonovMatrix_nhdsWithin_zero U).comp hlam)).congr' ?_
  filter_upwards [Filter.eventually_ne_atTop (0 : ℝ)] with b hb
  have hcov : bayesianALSPostCov ((b ^ 2) • (1 : Matrix K K ℝ)) U σ =
      (σ ^ 2) • (Uᵀ * U + (σ ^ 2 / b ^ 2) • 1)⁻¹ := by rw [bayesianALSPostCov_def,
    inv_add_smul_gram_eq (posDef_noiseCov hb) U (one_div_pos.mpr (sq_pos_of_ne_zero hσ)),
    inv_noiseCov hb, one_div, inv_inv, smul_smul, add_comm]; congr 4; ring
  dsimp only [Function.comp_def, id_eq]; rw [Matrix.tikhonovMatrix_def,
    Matrix.conjTranspose_eq_transpose_of_trivial, bayesianALSPostMean_def, hcov, mulVec_zero,
    add_zero, Matrix.smul_mulVec, mulVec_smul, smul_smul, mul_one_div_cancel (pow_ne_zero 2 hσ),
    one_smul, mulVec_mulVec]; simp
theorem tendsto_bayesianALSPostMean_highSNR (m₀ : K → ℝ) {P₀ : Matrix K K ℝ} (hP₀ : P₀.PosDef)
    (U : Matrix J K ℝ) (hU : IsUnit (Uᵀ * U)) (y : J → ℝ) :
    Tendsto (fun σ : ℝ ↦ bayesianALSPostMean m₀ P₀ U σ y) (𝓝[≠] 0)
      (𝓝 ((Uᵀ * U)⁻¹ *ᵥ (Uᵀ *ᵥ y))) := by
  have hsq : Tendsto (fun σ : ℝ ↦ σ ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((continuous_pow 2 : Continuous fun σ : ℝ ↦ σ ^ 2).tendsto 0).mono_left
      nhdsWithin_le_nhds
  refine (((continuous_fst.matrix_mulVec continuous_snd : Continuous fun p : Matrix K K ℝ ×
    (K → ℝ) ↦ p.1 *ᵥ p.2).tendsto _).comp (((continuousAt_matrix_inv_of_isUnit hU).tendsto.comp
      (by simpa using (hsq.smul_const P₀⁻¹).add tendsto_const_nhds)).prodMk_nhds
      (by simpa using tendsto_const_nhds.add (hsq.smul_const (P₀⁻¹ *ᵥ m₀))))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ (hσ : σ ≠ 0); dsimp only [Function.comp_def]
  rw [bayesianALSPostMean_def, bayesianALSPostCov_def, inv_add_smul_gram_eq hP₀ U
    (one_div_pos.mpr (sq_pos_of_ne_zero hσ)), one_div, inv_inv, Matrix.smul_mulVec, ← mulVec_smul
    ((σ ^ 2 • P₀⁻¹ + Uᵀ * U)⁻¹) (σ ^ 2), smul_add, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hσ),
    one_smul]; rfl
end CorollaryLimits

/-! ### 5. Joint posterior and block-coordinate MAP ascent (`Theorem 3.3`) -/
section TheoremJointPost
private lemma multivariateGaussianPDFReal_peak_and_le {K : Type*} [Fintype K] [DecidableEq K]
    (m : Euc K) {S : Matrix K K ℝ} (hS : S.PosDef) (x : Euc K) :
    gaussPDF m S m = (2 * Real.pi) ^ (-(Fintype.card K : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) ∧
    gaussPDF m S x ≤ gaussPDF m S m ∧ (x ≠ m → gaussPDF m S x < gaussPDF m S m) := by
  have hpeak : gaussPDF m S m = (2 * Real.pi) ^ (-(Fintype.card K : ℝ) / 2) * S.det ^
      (-(1 : ℝ) / 2) := by rw [multivariateGaussianPDFReal_def]; dsimp only; rw [sub_self,
    map_zero, inner_zero_left, neg_zero, zero_div, Real.exp_zero, mul_one]
  have hnorm : 0 < (2 * Real.pi) ^ (-(Fintype.card K : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hS.det_pos _)
  have hnn : 0 ≤ inner ℝ (x - m) (S⁻¹.toEuclideanLin (x - m)) := by
    rw [inner_toEuclideanLin_eq_dotProduct]
    simpa [star_trivial] using hS.inv.posSemidef.dotProduct_mulVec_nonneg (x - m).ofLp
  refine ⟨hpeak, by rw [hpeak, multivariateGaussianPDFReal_def]; dsimp only; exact
    mul_le_of_le_one_right hnorm.le (Real.exp_le_one_iff.mpr (by linarith)), fun hne ↦ ?_⟩
  rw [hpeak, multivariateGaussianPDFReal_def]; dsimp only
  have hp : 0 < inner ℝ (x - m) (S⁻¹.toEuclideanLin (x - m)) := by
    rw [inner_toEuclideanLin_eq_dotProduct]; have h := hS.inv.dotProduct_mulVec_pos
      (fun h0 ↦ hne (sub_eq_zero.mp (by ext k; exact congr_fun h0 k))); rwa [star_trivial] at h
  exact mul_lt_of_lt_one_right hnorm (Real.exp_lt_one_iff.mpr (by linarith))
private lemma integral_multivariateGaussianPDFReal_eq_one {K : Type*} [Fintype K] [DecidableEq K]
    (m : Euc K) {S : Matrix K K ℝ} (hS : S.PosDef) : ∫ x : Euc K, gaussPDF m S x = 1 := by
  have h1 := measure_univ (μ := mGauss m S); rw [multivariateGaussian_eq_withDensity hS,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall (multivariateGaussianPDFReal_nonneg m S))
    (measurable_multivariateGaussianPDFReal m S).aestronglyMeasurable, show (∫⁻ x, ENNReal.ofReal
      (gaussPDF m S x)) = 1 by simpa [multivariateGaussianPDF_def] using h1, ENNReal.toReal_one]

section GeneralJointPost
variable {N : ℕ} {κ : Fin N → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
  {J : Type*} [Fintype J] [DecidableEq J]
section ExplicitEvalMap
variable (evalMap : ((i : Fin N) → Euc (κ i)) → J → ℝ) (m₀ : (i : Fin N) → Euc (κ i))
/-- Unnormalized joint posterior density `p(y | {g_i}) ∏_i p(g_i)` for multilinear models. -/
noncomputable def bayesianALSJointNum (P₀ : (i : Fin N) → Matrix (κ i) (κ i) ℝ) (σ : ℝ)
    (y : J → ℝ) (g : (i : Fin N) → Euc (κ i)) : ℝ :=
  gaussPDF (toE2 (evalMap g)) ((σ ^ 2) • 1) (toE2 y) * ∏ i : Fin N, gaussPDF (m₀ i) (P₀ i) (g i)
theorem bayesianALSJointNum_def (P₀ : (i : Fin N) → Matrix (κ i) (κ i) ℝ) (σ : ℝ) (y : J → ℝ)
    (g : (i : Fin N) → Euc (κ i)) : bayesianALSJointNum evalMap m₀ P₀ σ y g = gaussPDF
      (toE2 (evalMap g)) ((σ ^ 2) • 1) (toE2 y) * ∏ i : Fin N, gaussPDF (m₀ i) (P₀ i) (g i) := by
  rfl
theorem bayesianALSJointNum_pos {P₀ : (i : Fin N) → Matrix (κ i) (κ i) ℝ}
    (hP₀ : ∀ i, (P₀ i).PosDef) {σ : ℝ} (hσ : σ ≠ 0) (y : J → ℝ) (g : (i : Fin N) → Euc (κ i)) :
    0 < bayesianALSJointNum evalMap m₀ P₀ σ y g :=
  mul_pos (multivariateGaussianPDFReal_pos (posDef_noiseCov hσ).det_pos _ _)
    (Finset.prod_pos fun i _ ↦ multivariateGaussianPDFReal_pos (hP₀ i).det_pos _ _)
/-- Marginal observation evidence `p(y) = ∫ p(y | {g_i}) ∏_i p(g_i) d{g_i}`. -/
noncomputable def bayesianALSEvidence (P₀ : (i : Fin N) → Matrix (κ i) (κ i) ℝ) (σ : ℝ)
    (y : J → ℝ) : ℝ := ∫ g : Euc ((i : Fin N) × κ i), bayesianALSJointNum evalMap m₀ P₀ σ y
      fun i ↦ blockProj i g
/-- Normalized joint posterior density `p({g_i} | y) = p(y | {g_i}) ∏_i p(g_i) / p(y)`. -/
noncomputable def bayesianALSJointPosterior (P₀ : (i : Fin N) → Matrix (κ i) (κ i) ℝ) (σ : ℝ)
    (y : J → ℝ) (g : (i : Fin N) → Euc (κ i)) : ℝ :=
  bayesianALSJointNum evalMap m₀ P₀ σ y g / bayesianALSEvidence evalMap m₀ P₀ σ y
theorem bayesianALS_jointPosterior_eq (P₀ : (i : Fin N) → Matrix (κ i) (κ i) ℝ) (σ : ℝ)
    (y : J → ℝ) (g : (i : Fin N) → Euc (κ i)) : bayesianALSJointPosterior evalMap m₀ P₀ σ y g =
      (gaussPDF (toE2 (evalMap g)) ((σ ^ 2) • 1) (toE2 y) * ∏ i : Fin N, gaussPDF (m₀ i) (P₀ i)
        (g i)) / bayesianALSEvidence evalMap m₀ P₀ σ y := by rfl
end ExplicitEvalMap

theorem bayesianALSEvidence_pos {evalMap : ((i : Fin N) → Euc (κ i)) → J → ℝ}
    (heval : Continuous evalMap) (m₀ : (i : Fin N) → Euc (κ i)) {P₀ : (i : Fin N) → Matrix (κ i)
      (κ i) ℝ} (hP₀ : ∀ i, (P₀ i).PosDef) {σ : ℝ} (hσ : σ ≠ 0) (y : J → ℝ) :
    0 < bayesianALSEvidence evalMap m₀ P₀ σ y := by
  let f := fun g : Euc ((i : Fin N) × κ i) ↦ bayesianALSJointNum evalMap m₀ P₀ σ y
    fun i ↦ blockProj i g
  let priorPDF := gaussPDF (blockPack m₀) (Matrix.blockDiagonal' P₀)
  let C := gaussPDF (0 : Euc J) ((σ ^ 2) • 1) 0
  have hprior_int : Integrable priorPDF volume := by
    by_contra h; have h1 := integral_multivariateGaussianPDFReal_eq_one (blockPack m₀)
      (posDef_blockDiagonal' hP₀); rw [integral_undef h] at h1; norm_num at h1
  have hf_le : ∀ g, ‖f g‖ ≤ C * priorPDF g := fun g ↦ by
    rw [Real.norm_of_nonneg (bayesianALSJointNum_pos evalMap m₀ hP₀ hσ y _).le]
    dsimp only [f, C, bayesianALSJointNum]; rw [← jointPriorPDF_eq_prod m₀ hP₀ g]
    have hp1 := multivariateGaussianPDFReal_peak_and_le (toE2 (evalMap fun i ↦ blockProj i g))
      (posDef_noiseCov hσ) (toE2 y)
    exact mul_le_mul_of_nonneg_right (hp1.2.1.trans_eq (hp1.1.trans
      (multivariateGaussianPDFReal_peak_and_le 0 (posDef_noiseCov hσ) 0).1.symm))
      (multivariateGaussianPDFReal_nonneg _ _ g)
  have hf_meas : AEStronglyMeasurable f volume := by
    have hfeq : f = fun g ↦ gaussPDF (toE2 y) ((σ ^ 2) • 1)
        (toE2 (evalMap fun i ↦ blockProj i g)) * priorPDF g := by
      ext g; dsimp only [f, bayesianALSJointNum]; rw [← jointPriorPDF_eq_prod m₀ hP₀ g]; congr 1
      simp only [multivariateGaussianPDFReal_def]; congr 2
      rw [← neg_sub (toE2 y), map_neg, inner_neg_left, inner_neg_right, neg_neg]
    have hproj : Continuous fun g : Euc ((i : Fin N) × κ i) ↦ fun i ↦ blockProj i g :=
      continuous_pi fun i ↦ (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦
        PiLp.continuous_apply 2 (fun _ : (i : Fin N) × κ i ↦ ℝ) ⟨i, k⟩)
    rw [hfeq]; exact (((measurable_multivariateGaussianPDFReal _ _).comp ((PiLp.continuous_toLp 2
      _).measurable.comp (heval.comp hproj).measurable)).mul
      (measurable_multivariateGaussianPDFReal _ _)).aestronglyMeasurable
  refine (MeasureTheory.integral_pos_iff_support_of_nonneg_ae (.of_forall fun g ↦
    (bayesianALSJointNum_pos evalMap m₀ hP₀ hσ y _).le) ((hprior_int.const_mul C).mono' hf_meas
      (.of_forall hf_le))).mpr ?_
  rw [show Function.support f = Set.univ from Set.eq_univ_of_forall fun g ↦
    (bayesianALSJointNum_pos evalMap m₀ hP₀ hσ y _).ne']
  exact pos_iff_ne_zero.mpr (Measure.IsOpenPosMeasure.open_pos Set.univ isOpen_univ
    Set.univ_nonempty)

section SliceUpdate
variable {evalMap : ((i : Fin N) → Euc (κ i)) → J → ℝ} (m₀ : (i : Fin N) → Euc (κ i))
  {P₀ : (i : Fin N) → Matrix (κ i) (κ i) ℝ} (hP₀ : ∀ i, (P₀ i).PosDef)
  {σ : ℝ} (hσ : σ ≠ 0) (y : J → ℝ) (g : (i : Fin N) → Euc (κ i)) (n : Fin N)
  (U : Matrix J (κ n) ℝ) (hlin : ∀ z : Euc (κ n), evalMap (Function.update g n z) = U *ᵥ z.ofLp)
include hP₀ hσ hlin in
private lemma bayesianALSJointNum_factor_slice (z : Euc (κ n)) :
    bayesianALSJointNum evalMap m₀ P₀ σ y (Function.update g n z) = ((∏ i ∈ Finset.univ.erase n,
      gaussPDF (m₀ i) (P₀ i) (g i)) * gaussPDF (toE2 (U *ᵥ (m₀ n).ofLp))
      (U * P₀ n * Uᵀ + (σ ^ 2) • 1) (toE2 y)) * gaussPDF (toE2 (bayesianALSPostMean (m₀ n).ofLp
      (P₀ n) U σ y)) (bayesianALSPostCov (P₀ n) U σ) z := by
  have hmarg := multivariateGaussianPDFReal_pos (posDef_kalmanInnovCov U (hP₀ n).posSemidef
    (posDef_noiseCov hσ)).det_pos (toE2 (U *ᵥ (m₀ n).ofLp)) (toE2 y)
  have hprod : (∏ i ∈ Finset.univ.erase n, gaussPDF (m₀ i) (P₀ i) (Function.update g n z i)) =
      ∏ i ∈ Finset.univ.erase n, gaussPDF (m₀ i) (P₀ i) (g i) :=
    Finset.prod_congr rfl fun i hi ↦ by simp [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [bayesianALSJointNum_def, kalmanInnovCov_def] at *; rw [hlin z,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ n), Function.update_self, hprod,
    ← mul_assoc, (div_eq_iff hmarg.ne').mp (bayesianALS_pdf_bayes_rule (m₀ n).ofLp (hP₀ n) U hσ
      z.ofLp y)]; change gaussPDF _ _ z * _ * _ = _; ring
include hP₀ hσ hlin in
theorem bayesianALSJointNum_update_le (g_n : Euc (κ n)) :
    bayesianALSJointNum evalMap m₀ P₀ σ y (Function.update g n g_n) ≤ bayesianALSJointNum evalMap
      m₀ P₀ σ y (Function.update g n (toE2 (bayesianALSPostMean (m₀ n).ofLp (P₀ n) U σ y))) ∧
      (g_n ≠ toE2 (bayesianALSPostMean (m₀ n).ofLp (P₀ n) U σ y) →
        bayesianALSJointNum evalMap m₀ P₀ σ y (Function.update g n g_n) < bayesianALSJointNum
          evalMap m₀ P₀ σ y (Function.update g n (toE2 (bayesianALSPostMean (m₀ n).ofLp (P₀ n)
          U σ y)))) := by
  have hc := mul_pos (Finset.prod_pos fun i (_ : i ∈ Finset.univ.erase n) ↦
    multivariateGaussianPDFReal_pos (hP₀ i).det_pos (m₀ i) (g i)) (multivariateGaussianPDFReal_pos
      (posDef_kalmanInnovCov U (hP₀ n).posSemidef (posDef_noiseCov hσ)).det_pos
      (toE2 (U *ᵥ (m₀ n).ofLp)) (toE2 y))
  have hp := multivariateGaussianPDFReal_peak_and_le (toE2 (bayesianALSPostMean (m₀ n).ofLp (P₀ n)
    U σ y)) (posDef_bayesianALSPostCov (hP₀ n) U hσ) g_n
  rw [bayesianALSJointNum_factor_slice m₀ hP₀ hσ y g n U hlin g_n,
    bayesianALSJointNum_factor_slice m₀ hP₀ hσ y g n U hlin _]
  exact ⟨mul_le_mul_of_nonneg_left hp.2.1 hc.le, fun hne ↦ mul_lt_mul_of_pos_left (hp.2.2 hne) hc⟩
include hP₀ hσ hlin in
theorem log_bayesianALSJointNum_update_le (g_n : Euc (κ n)) :
    Real.log (bayesianALSJointNum evalMap m₀ P₀ σ y (Function.update g n g_n)) ≤ Real.log
      (bayesianALSJointNum evalMap m₀ P₀ σ y (Function.update g n (toE2 (bayesianALSPostMean
      (m₀ n).ofLp (P₀ n) U σ y)))) := Real.log_le_log (bayesianALSJointNum_pos evalMap m₀ hP₀ hσ y
  _) (bayesianALSJointNum_update_le m₀ hP₀ hσ y g n U hlin g_n).1
include hP₀ hσ hlin in
/-- Full-conditional block-coordinate slice of the joint posterior is `𝒩(m_n^+, P_n^+)`. -/
theorem bayesianALS_jointPosterior_slice_eq (heval : Continuous evalMap) (g_n : Euc (κ n)) :
    bayesianALSJointPosterior evalMap m₀ P₀ σ y (Function.update g n g_n) / (∫ z : Euc (κ n),
      bayesianALSJointPosterior evalMap m₀ P₀ σ y (Function.update g n z)) = gaussPDF (toE2
      (bayesianALSPostMean (m₀ n).ofLp (P₀ n) U σ y)) (bayesianALSPostCov (P₀ n) U σ) g_n := by
  let c : ℝ := ((∏ i ∈ Finset.univ.erase n, gaussPDF (m₀ i) (P₀ i) (g i)) * gaussPDF (toE2
    (U *ᵥ (m₀ n).ofLp)) (U * P₀ n * Uᵀ + (σ ^ 2) • 1) (toE2 y)) /
    bayesianALSEvidence evalMap m₀ P₀ σ y
  have hc : 0 < c := div_pos (mul_pos (Finset.prod_pos fun i _ ↦ multivariateGaussianPDFReal_pos
    (hP₀ i).det_pos _ _) (multivariateGaussianPDFReal_pos (posDef_kalmanInnovCov U
      (hP₀ n).posSemidef (posDef_noiseCov hσ)).det_pos _ _))
    (bayesianALSEvidence_pos heval m₀ hP₀ hσ y)
  simp_rw [show ∀ z : Euc (κ n), bayesianALSJointPosterior evalMap m₀ P₀ σ y
      (Function.update g n z) = c * gaussPDF (toE2 (bayesianALSPostMean (m₀ n).ofLp (P₀ n) U σ y))
      (bayesianALSPostCov (P₀ n) U σ) z from fun z ↦ by rw [bayesianALSJointPosterior,
    bayesianALSJointNum_factor_slice m₀ hP₀ hσ y g n U hlin z]; dsimp only [c]; ring]
  rw [MeasureTheory.integral_const_mul, integral_multivariateGaussianPDFReal_eq_one _
    (posDef_bayesianALSPostCov (hP₀ n) U hσ), mul_one, mul_div_cancel_left₀ _ hc.ne']
end SliceUpdate
end GeneralJointPost
theorem bayesianALS_cp_slice_eq {d R : ℕ} {I : Fin d → ℕ} (C : CPDecomposition d I R ℝ)
    (hw : C.weights = 1) (n : Fin d) : C.eval = (modeUnfoldPermMatrix I n ℝ * C.envMatrix n) *ᵥ
      (C.factors n).vec := by rw [C.eval_eq_perm_envMatrix_mulVec n, hw]; simp [Matrix.mul_one]
theorem bayesianALS_tucker_slice_eq {d : ℕ} {I R : Fin d → ℕ} (T : TuckerDecomp d I R ℝ)
    (n : Fin d) : T.eval = (modeUnfoldPermMatrix I n ℝ * tuckerEnvMatrix T n) *ᵥ
      (T.factors n).vec := tuckerEval_eq_perm_tuckerEnvMatrix_mulVec T n
theorem bayesianALS_tt_slice_eq {d : ℕ} {I : Fin d → ℕ} {r : Fin (d + 1) → ℕ} [NeZero (r 0)]
    [NeZero (r (Fin.last d))] (T : TTDecomposition d I r ℝ) (n : Fin d) :
    T.eval = ttEnvMatrixFull T n *ᵥ coreVec (T.cores n) := eval_eq_ttEnvMatrixFull_mulVec T n
end TheoremJointPost

/-! ### 6. Algorithm 3.1 (`alg:noqr`), Example 3.4, recursive `T`-sample updates, and witness -/
section AlgorithmAndExamples
/-- Index type `Fin (r n.succ) × Fin (I n) × Fin (r n.castSucc)` of vectorized TT core `n`. -/
abbrev TTModeIdx {d : ℕ} (I : Fin d → ℕ) (r : Fin (d + 1) → ℕ) (n : Fin d) : Type :=
  Fin (r n.succ) × Fin (I n) × Fin (r n.castSucc)
section TTSweeps
variable {d : ℕ} {I : Fin d → ℕ} {r : Fin (d + 1) → ℕ} [NeZero (r 0)] [NeZero (r (Fin.last d))]
/-- Single-site posterior covariance update for Tensor-Train Bayesian ALS at core `n`. -/
noncomputable def bayesianALSTTStepCov (P₀ : (n : Fin d) → Matrix (TTModeIdx I r n)
    (TTModeIdx I r n) ℝ) (T : TTDecomposition d I r ℝ) (σ : ℝ) (n : Fin d) : Matrix
    (TTModeIdx I r n) (TTModeIdx I r n) ℝ := bayesianALSPostCov (P₀ n) (ttEnvMatrixFull T n) σ
/-- Definitional unfolding of `bayesianALSTTStepCov`. -/
theorem bayesianALSTTStepCov_def (P₀ : (n : Fin d) → Matrix (TTModeIdx I r n)
    (TTModeIdx I r n) ℝ) (T : TTDecomposition d I r ℝ) (σ : ℝ) (n : Fin d) :
    bayesianALSTTStepCov P₀ T σ n = bayesianALSPostCov (P₀ n) (ttEnvMatrixFull T n) σ := by rfl
/-- Single-site Tensor-Train update replacing core `n` by its Bayesian ALS posterior mean. -/
noncomputable def bayesianALSTTStepMean (m₀ : (n : Fin d) → Fin (r n.castSucc) → Fin (I n) →
    Fin (r n.succ) → ℝ) (P₀ : (n : Fin d) → Matrix (TTModeIdx I r n) (TTModeIdx I r n) ℝ)
    (σ : ℝ) (y : ((q : Fin d) → Fin (I q)) → ℝ) (T : TTDecomposition d I r ℝ) (n : Fin d) :
    TTDecomposition d I r ℝ where
  cores k := if h : k = n then h ▸ (coreVecEquiv (r n.castSucc) (I n) (r n.succ) ℝ).symm
    (bayesianALSPostMean (coreVec (m₀ n)) (P₀ n) (ttEnvMatrixFull T n) σ y) else T.cores k
/-- One full forward Tensor-Train Bayesian ALS sweep across cores `0, …, d - 1`. -/
noncomputable def bayesianALSTTSweep (m₀ : (n : Fin d) → Fin (r n.castSucc) → Fin (I n) →
    Fin (r n.succ) → ℝ) (P₀ : (n : Fin d) → Matrix (TTModeIdx I r n) (TTModeIdx I r n) ℝ)
    (σ : ℝ) (y : ((q : Fin d) → Fin (I q)) → ℝ) (T : TTDecomposition d I r ℝ) :
    TTDecomposition d I r ℝ := Fin.foldl d (fun acc n ↦ bayesianALSTTStepMean m₀ P₀ σ y acc n) T
theorem posDef_bayesianALSTTStepCov {P₀ : (n : Fin d) → Matrix (TTModeIdx I r n)
    (TTModeIdx I r n) ℝ} (hP₀ : ∀ n, (P₀ n).PosDef) (T : TTDecomposition d I r ℝ) {σ : ℝ}
    (hσ : σ ≠ 0) (n : Fin d) : (bayesianALSTTStepCov P₀ T σ n).PosDef :=
  posDef_bayesianALSPostCov (hP₀ n) (ttEnvMatrixFull T n) hσ
end TTSweeps
theorem bayesianALSTTSweep_fin_three_eq {I : Fin 3 → ℕ} {r : Fin 4 → ℕ} [NeZero (r 0)]
    [NeZero (r (Fin.last 3))] (m₀ : (n : Fin 3) → Fin (r n.castSucc) → Fin (I n) →
    Fin (r n.succ) → ℝ) (P₀ : (n : Fin 3) → Matrix (TTModeIdx I r n) (TTModeIdx I r n) ℝ)
    (σ : ℝ) (y : ((q : Fin 3) → Fin (I q)) → ℝ) (T : TTDecomposition 3 I r ℝ) :
    bayesianALSTTSweep m₀ P₀ σ y T = bayesianALSTTStepMean m₀ P₀ σ y
      (bayesianALSTTStepMean m₀ P₀ σ y (bayesianALSTTStepMean m₀ P₀ σ y T 0) 1) 2 := by
  simp [bayesianALSTTSweep, Fin.foldl_succ_last, Fin.foldl_zero]
section RecursiveSamples
variable {K J : Type*} [Fintype K] [DecidableEq K] [Fintype J]
/-- Recursive `t`-sample Bayesian posterior covariance under repeated independent measurements. -/
noncomputable def recursiveBayesianCov (P₀ : Matrix K K ℝ) (U : Matrix J K ℝ) (σ : ℝ) : ℕ →
    Matrix K K ℝ | 0 => P₀ | t + 1 => bayesianALSPostCov (recursiveBayesianCov P₀ U σ t) U σ
@[simp] theorem recursiveBayesianCov_zero (P₀ : Matrix K K ℝ) (U : Matrix J K ℝ) (σ : ℝ) :
    recursiveBayesianCov P₀ U σ 0 = P₀ := by rfl
@[simp] theorem recursiveBayesianCov_succ (P₀ : Matrix K K ℝ) (U : Matrix J K ℝ) (σ : ℝ) (t : ℕ) :
    recursiveBayesianCov P₀ U σ (t + 1) =
      bayesianALSPostCov (recursiveBayesianCov P₀ U σ t) U σ := by rfl
theorem posDef_recursiveBayesianCov {P₀ : Matrix K K ℝ} (hP₀ : P₀.PosDef) (U : Matrix J K ℝ)
    {σ : ℝ} (hσ : σ ≠ 0) (t : ℕ) : (recursiveBayesianCov P₀ U σ t).PosDef := by
  induction t with | zero => exact hP₀ | succ _ ih => exact posDef_bayesianALSPostCov ih U hσ
theorem inv_recursiveBayesianCov {P₀ : Matrix K K ℝ} (hP₀ : P₀.PosDef) (U : Matrix J K ℝ)
    {σ : ℝ} (hσ : σ ≠ 0) (t : ℕ) : (recursiveBayesianCov P₀ U σ t)⁻¹ = P₀⁻¹ + ((t : ℝ) / σ ^ 2) •
      (Uᵀ * U) := by induction t with | zero => simp | succ t ih => rw [recursiveBayesianCov_succ,
  inv_bayesianALSPostCov (posDef_recursiveBayesianCov hP₀ U hσ t) U hσ, ih, Nat.cast_add,
  Nat.cast_one, add_div, add_smul, add_assoc]
theorem trace_recursiveBayesianCov_antitone {P₀ : Matrix K K ℝ} (hP₀ : P₀.PosDef)
    (U : Matrix J K ℝ) {σ : ℝ} (hσ : σ ≠ 0) (t : ℕ) : Matrix.trace
      (recursiveBayesianCov P₀ U σ (t + 1)) ≤ Matrix.trace (recursiveBayesianCov P₀ U σ t) :=
  trace_bayesianALSPostCov_le (posDef_recursiveBayesianCov hP₀ U hσ t) U hσ
theorem tendsto_recursiveBayesianCov_atTop {P₀ : Matrix K K ℝ} (hP₀ : P₀.PosDef)
    (U : Matrix J K ℝ) {σ : ℝ} (hσ : σ ≠ 0) (hU : IsUnit (Uᵀ * U)) :
    Tendsto (fun t : ℕ ↦ recursiveBayesianCov P₀ U σ t) Filter.atTop (𝓝 0) := by
  have ht0 : Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ * σ ^ 2) Filter.atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (σ ^ 2)
  refine (by simpa using ht0.smul ((continuousAt_matrix_inv_of_isUnit hU).tendsto.comp (by
    simpa using (ht0.smul_const P₀⁻¹).add tendsto_const_nhds : Tendsto (fun t : ℕ ↦ ((t : ℝ)⁻¹ *
      σ ^ 2) • P₀⁻¹ + Uᵀ * U) Filter.atTop (𝓝 (Uᵀ * U)))) : Tendsto (fun t : ℕ ↦ ((t : ℝ)⁻¹ *
    σ ^ 2) • (((t : ℝ)⁻¹ * σ ^ 2) • P₀⁻¹ + Uᵀ * U)⁻¹) Filter.atTop (𝓝 0)).congr' ?_
  filter_upwards [Filter.eventually_ne_atTop 0] with t ht
  have hinv := congr_arg Inv.inv (inv_recursiveBayesianCov hP₀ U hσ t)
  rw [Matrix.nonsing_inv_nonsing_inv _ ((recursiveBayesianCov P₀ U σ t).isUnit_iff_isUnit_det.mp
      (posDef_recursiveBayesianCov hP₀ U hσ t).isUnit), inv_add_smul_gram_eq hP₀ U
      (div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht)) (sq_pos_of_ne_zero hσ)), inv_div,
    div_eq_inv_mul] at hinv; exact hinv.symm
end RecursiveSamples
theorem exists_bayesianALS_tt_fin_three_witness : let r : Fin 4 → ℕ := ![1, 2, 2, 1]
    ∃ (_ : NeZero (r 0)) (_ : NeZero (r (Fin.last 3))) (T : TTDecomposition 3 (fun _ ↦ 2) r ℝ)
      (y eps : ((q : Fin 3) → Fin 2) → ℝ), IsSiteMixedCanonical T 1 ∧
      IsUnit ((ttEnvMatrixFull T 1)ᵀ * ttEnvMatrixFull T 1) ∧ (∀ n : Fin 3,
        (1 : Matrix (TTModeIdx (fun _ ↦ 2) r n) (TTModeIdx (fun _ ↦ 2) r n) ℝ).PosDef) ∧
      (0 < bayesianALSEvidence (fun c : (n : Fin 3) → Euc (TTModeIdx (fun _ ↦ 2) r n) ↦
        (TTDecomposition.mk fun n ↦ (coreVecEquiv _ _ _ ℝ).symm (c n).ofLp :
          TTDecomposition 3 (fun _ ↦ 2) r ℝ).eval) (fun _ ↦ 0) (fun _ ↦ 1) 1 y) ∧
      (bayesianALSPostCov (1 : Matrix (TTModeIdx (fun _ ↦ 2) r 1) (TTModeIdx (fun _ ↦ 2) r 1) ℝ)
        (ttEnvMatrixFull T 1) 1).PosDef ∧ 0 < snrDB y eps := by
  intro r
  have hr0 : NeZero (r 0) := ⟨by decide⟩; have hr3 : NeZero (r (Fin.last 3)) := ⟨by decide⟩
  let T : TTDecomposition 3 (fun _ ↦ 2) r ℝ := { cores := fun p ↦ match p with
    | ⟨0, _⟩ => fun _ s β ↦ Matrix.givensFinTwo s β | ⟨1, _⟩ => fun _ _ _ ↦ 1
    | ⟨2, _⟩ => fun α s _ ↦ Matrix.givensFinTwo s α }
  have hcan : IsSiteMixedCanonical T 1 := by
    rw [isSiteMixedCanonical_iff]; refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩ <;> fin_cases i <;> try
      exact absurd hi (by decide)
    · exact isCoreLeftOrthogonal_iff.mpr ((show (coreLeftMat (fun (_ : Fin 1) s β ↦
        Matrix.givensFinTwo s β))ᵀ * coreLeftMat (fun (_ : Fin 1) s β ↦ Matrix.givensFinTwo s β) =
        Matrix.givensFinTwoᵀ * Matrix.givensFinTwo by ext; simp [Matrix.mul_apply,
        Fintype.sum_prod_type]).trans (Matrix.isOrthonormalCols_iff.mp
          Matrix.isOrthonormalCols_givensFinTwo))
    · exact isCoreRightOrthogonal_iff.mpr ((show coreRightMat (fun α s (_ : Fin 1) ↦
        Matrix.givensFinTwo s α) * (coreRightMat (fun α s (_ : Fin 1) ↦
        Matrix.givensFinTwo s α))ᵀ = Matrix.givensFinTwoᵀ * Matrix.givensFinTwo by ext; simp [
        Matrix.mul_apply, Fintype.sum_prod_type]).trans (Matrix.isOrthonormalCols_iff.mp
          Matrix.isOrthonormalCols_givensFinTwo))
  refine ⟨hr0, hr3, T, fun _ ↦ 2, fun _ ↦ 1, hcan, by
    rw [Matrix.isOrthonormalCols_iff.mp (isOrthonormalCols_ttEnvMatrixFull hcan rfl rfl)]
    exact isUnit_one, fun _ ↦ Matrix.PosDef.one, ?_,
    posDef_bayesianALSPostCov Matrix.PosDef.one (ttEnvMatrixFull T 1) one_ne_zero,
    snrDB_pos_of_sq_sum_gt ((Finset.sum_pos_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mpr ⟨fun _ ↦ 0,
      Finset.mem_univ _, by norm_num⟩) (Finset.sum_lt_sum (fun _ _ ↦ by norm_num) ⟨fun _ ↦ 0,
      Finset.mem_univ _, by norm_num⟩)⟩
  refine bayesianALSEvidence_pos (continuous_pi fun idx ↦ ?_) (fun _ ↦ 0)
    (fun _ ↦ Matrix.PosDef.one) one_ne_zero _
  have hcont : Continuous fun c : (n : Fin 3) → Euc (TTModeIdx (fun _ ↦ 2) r n) ↦ ∑ b : Fin 2,
      (∑ a : Fin 2, (c 0) (a, idx 0, ⟨0, hr0.pos⟩) * (c 1) (b, idx 1, a)) *
        (c 2) (⟨0, hr3.pos⟩, idx 2, b) := by fun_prop
  convert hcont using 1; ext c; rw [TTDecomposition.eval_def, TTDecomposition.prefixMat_succ,
    TTDecomposition.prefixMat_succ, TTDecomposition.prefixMat_succ,
    TTDecomposition.prefixMat_zero, Matrix.one_mul, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun b _ ↦ by
    simp only [Matrix.mul_apply, TTDecomposition.slice_apply, coreVecEquiv_symm_apply]; rfl
end AlgorithmAndExamples
end Papers.arxiv_2012_11228
