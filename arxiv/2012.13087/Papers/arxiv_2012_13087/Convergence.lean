module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md Sarowar Morshed, Sabbir Ahmad, Md
   Noor-E-Alam, "Stochastic Steepest Descent Methods for Linear Systems: Greedy Sampling &
   Momentum", arXiv:2012.13087 (v1), https://arxiv.org/abs/2012.13087. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_13087.Defs
public import Papers.arxiv_2012_13087.SpectralBounds
public import Papers.arxiv_2012_13087.Trajectory

import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Cesàro Averages, Mean-Error Contraction, and Bias–Variance for SSD

Formalizes Cesàro iterate averages, mean-error contraction (`th:ssd1`), and the $G$-norm
bias–variance decomposition (Remark 10) for Stochastic Steepest Descent (`SSD`) on measurable
Markov sketching rules `rule : (Fin n → ℝ) → PMF (Fin q)` (`arXiv:2012.13087v1`):

1. **Cesàro iterate averages**: `cesaroAvg0` ($\frac{1}{k}\sum_{l=0}^{k-1} x_l$),
   `cesaroAvg1` ($\frac{1}{k}\sum_{l=0}^{k-1} x_{l+1}$), quadratic convexity bounds, and
   trajectory integrability.
2. **Mean-error contraction (`th:ssd1`)**: Squared spectral-radius bound for state-independent
   rules with $G = B$, reduction to $\lambda_{\max}^2$ under PSD $I - \omega \mathbb{E}[T]$
   (in particular $0 \le \omega \le 1$), $k$-step geometric bounds, and $2 \times 2$
   counterexamples.
3. **Bias–variance decomposition (Remark 10)**: Exact $G$-norm bias–variance identity
   $\|\mathbb{E}[X] - x^*\|_G^2 =
     \mathbb{E}[\|X - x^*\|_G^2] - \mathbb{E}[\|X - \mathbb{E}[X]\|_G^2]$.

## Main declarations

- `Papers.«arxiv-2012.13087».cesaroAvg0`, `Papers.«arxiv-2012.13087».cesaroAvg1`,
  `Papers.«arxiv-2012.13087».matNormSq_cesaroAvg0_sub_le`,
  `Papers.«arxiv-2012.13087».matNormSq_cesaroAvg1_sub_le`
- `Papers.«arxiv-2012.13087».SketchProblem.integrable_cesaroAvg0_ssdTrajLaw`,
  `Papers.«arxiv-2012.13087».SketchProblem.integrable_cesaroAvg1_ssdTrajLaw`
- `Papers.«arxiv-2012.13087».SketchProblem.ssd_mean_error_contraction_spectralRadius`,
  `Papers.«arxiv-2012.13087».SketchProblem.ssd_mean_error_contraction_psd`,
  `Papers.«arxiv-2012.13087».SketchProblem.ssd_mean_error_contraction_unit`,
  `Papers.«arxiv-2012.13087».SketchProblem.ssd_mean_error_contraction_spectralRadius_k`,
  `Papers.«arxiv-2012.13087».SketchProblem.ssd_mean_error_contraction_k`,
  `Papers.«arxiv-2012.13087».th_ssd1_spectral_radius_counterexample`,
  `Papers.«arxiv-2012.13087».th_ssd1_state_dependent_counterexample`
- `Papers.«arxiv-2012.13087».matNormSq_integral_sub_eq`,
  `Papers.«arxiv-2012.13087».SketchProblem.ssd_bias_variance`

## Source correspondence

- `sample.tex`:
  - Section 5, Theorem 9 (`th:ssd1`) & proof lines 1113–1139:
    `ssd_mean_error_contraction_spectralRadius`, `ssd_mean_error_contraction_psd`,
    `ssd_mean_error_contraction_unit`, `ssd_mean_error_contraction_spectralRadius_k`,
    `ssd_mean_error_contraction_k`, `th_ssd1_spectral_radius_counterexample`,
    `th_ssd1_state_dependent_counterexample`
  - Section 5, Remark 10 (eq. `(26)`): `matNormSq_integral_sub_eq`, `ssd_bias_variance`

## Formalization Notes

- Theorem 9 (`th:ssd1`) pulls $I - \omega G^{-1}\mathbb{E}_{i_k}[\alpha_{i_k} Z_{i_k}]$ outside
  the outer expectation (requiring state-independence and $G = B$ or constant stepsize) and bounds
  the squared operator norm by $\lambda_{\max}^2$ rather than the squared spectral radius
  $\max(\lambda_{\max}^2, \lambda_{\min}^2)$; counterexamples are given in
  `th_ssd1_spectral_radius_counterexample` and `th_ssd1_state_dependent_counterexample`.
-/

public section

namespace Papers.arxiv_2012_13087

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal

section CesaroAndHelpers

/-- Zero-indexed Cesàro average `(1 / k) ∑_{l = 0}^{k - 1} x l` of a vector sequence. -/
noncomputable def cesaroAvg0 {n : ℕ} (x : ℕ → Fin n → ℝ) (k : ℕ) : Fin n → ℝ :=
  (k : ℝ)⁻¹ • ∑ l ∈ Finset.range k, x l

/-- Definitional unfolding of `cesaroAvg0`. -/
theorem cesaroAvg0_def {n : ℕ} (x : ℕ → Fin n → ℝ) (k : ℕ) :
    cesaroAvg0 x k = (k : ℝ)⁻¹ • ∑ l ∈ Finset.range k, x l := by rfl

/-- At `k = 1`, `cesaroAvg0 x 1` equals `x 0`. -/
@[simp]
theorem cesaroAvg0_one {n : ℕ} (x : ℕ → Fin n → ℝ) : cesaroAvg0 x 1 = x 0 := by
  simp [cesaroAvg0_def]

/-- One-indexed Cesàro average `(1 / k) ∑_{l = 0}^{k - 1} x (l + 1)` of a vector sequence. -/
noncomputable def cesaroAvg1 {n : ℕ} (x : ℕ → Fin n → ℝ) (k : ℕ) : Fin n → ℝ :=
  (k : ℝ)⁻¹ • ∑ l ∈ Finset.range k, x (l + 1)

/-- Definitional unfolding of `cesaroAvg1`. -/
theorem cesaroAvg1_def {n : ℕ} (x : ℕ → Fin n → ℝ) (k : ℕ) :
    cesaroAvg1 x k = (k : ℝ)⁻¹ • ∑ l ∈ Finset.range k, x (l + 1) := by rfl

/-- At `k = 1`, `cesaroAvg1 x 1` equals `x 1`. -/
@[simp]
theorem cesaroAvg1_one {n : ℕ} (x : ℕ → Fin n → ℝ) : cesaroAvg1 x 1 = x 1 := by
  simp [cesaroAvg1_def]

private theorem matNormSq_avg_sub_le {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosSemidef)
    (x : ℕ → Fin n → ℝ) (xStar : Fin n → ℝ) {k : ℕ} (hk : 1 ≤ k) (shift : ℕ) :
    matNormSq G (((k : ℝ)⁻¹ • ∑ l ∈ Finset.range k, x (l + shift)) - xStar) ≤
      (k : ℝ)⁻¹ * ∑ l ∈ Finset.range k, matNormSq G (x (l + shift) - xStar) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hdiff : ((k : ℝ)⁻¹ • ∑ l ∈ Finset.range k, x (l + shift)) - xStar =
      (k : ℝ)⁻¹ • ∑ l ∈ Finset.range k, (x (l + shift) - xStar) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, inv_mul_cancel₀ hk_pos.ne', one_smul]
  rw [hdiff, matNormSq_smul]
  let H := matrixHalf G
  have hH_norm : ∀ v : Fin n → ℝ, matNormSq G v = (H *ᵥ v) ⬝ᵥ (H *ᵥ v) := fun v ↦
    (matNormSq_matrixHalf_eq hG v).symm
  have hmul_sum : H *ᵥ (∑ l ∈ Finset.range k, (x (l + shift) - xStar)) =
      ∑ l ∈ Finset.range k, H *ᵥ (x (l + shift) - xStar) := by
    change H.mulVecLin (∑ l ∈ Finset.range k, (x (l + shift) - xStar)) = _; rw [map_sum]; rfl
  rw [hH_norm, hmul_sum]
  have hdot : (∑ l ∈ Finset.range k, H *ᵥ (x (l + shift) - xStar)) ⬝ᵥ
        (∑ l ∈ Finset.range k, H *ᵥ (x (l + shift) - xStar)) ≤
      (k : ℝ) * ∑ l ∈ Finset.range k,
        (H *ᵥ (x (l + shift) - xStar)) ⬝ᵥ (H *ᵥ (x (l + shift) - xStar)) := by
    simp only [dotProduct, Finset.sum_apply]
    conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
    simp_rw [← sq]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range k) (fun _ ↦ (1 : ℝ))
      (fun l ↦ (H *ᵥ (x (l + shift) - xStar)) j)
    simpa [Finset.card_range] using hcs
  simp_rw [hH_norm]
  calc ((k : ℝ)⁻¹) ^ 2 * ((∑ l ∈ Finset.range k, H *ᵥ (x (l + shift) - xStar)) ⬝ᵥ
          (∑ l ∈ Finset.range k, H *ᵥ (x (l + shift) - xStar)))
      ≤ ((k : ℝ)⁻¹) ^ 2 * ((k : ℝ) * ∑ l ∈ Finset.range k,
          (H *ᵥ (x (l + shift) - xStar)) ⬝ᵥ (H *ᵥ (x (l + shift) - xStar))) :=
        mul_le_mul_of_nonneg_left hdot (sq_nonneg _)
    _ = (k : ℝ)⁻¹ * ∑ l ∈ Finset.range k,
          (H *ᵥ (x (l + shift) - xStar)) ⬝ᵥ (H *ᵥ (x (l + shift) - xStar)) := by
        field_simp [hk_pos.ne']

/-- Quadratic convexity bound for `cesaroAvg0`. -/
theorem matNormSq_cesaroAvg0_sub_le {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosSemidef)
    (x : ℕ → Fin n → ℝ) (xStar : Fin n → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    matNormSq G (cesaroAvg0 x k - xStar) ≤
      (k : ℝ)⁻¹ * ∑ l ∈ Finset.range k, matNormSq G (x l - xStar) := by
  simpa [cesaroAvg0_def] using matNormSq_avg_sub_le hG x xStar hk 0

/-- Quadratic convexity bound for `cesaroAvg1`. -/
theorem matNormSq_cesaroAvg1_sub_le {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosSemidef)
    (x : ℕ → Fin n → ℝ) (xStar : Fin n → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    matNormSq G (cesaroAvg1 x k - xStar) ≤
      (k : ℝ)⁻¹ * ∑ l ∈ Finset.range k, matNormSq G (x (l + 1) - xStar) := by
  simpa [cesaroAvg1_def] using matNormSq_avg_sub_le hG x xStar hk 1

private theorem dotProduct_mulVec_sq_le_spectralRadius_sq {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) (v : Fin n → ℝ) :
    (M *ᵥ v) ⬝ᵥ (M *ᵥ v) ≤
      max (maxEigenvalueReal M ^ 2) (minEigenvalueReal M ^ 2) * (v ⬝ᵥ v) := by
  classical
  by_cases hn : Nonempty (Fin n)
  · let _ := hn
    let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
    have hv_norm : v ⬝ᵥ v = ∑ k : Fin n, (hM.eigenvectorBasis.repr x k) ^ 2 := by
      rw [← EuclideanSpace.real_norm_sq_eq (hM.eigenvectorBasis.repr x),
        LinearIsometryEquiv.norm_map, EuclideanSpace.real_norm_sq_eq]
      simp [dotProduct, sq, x]
    have hrepr : ∀ k, hM.eigenvectorBasis.repr (WithLp.toLp 2 (M *ᵥ v)) k =
        hM.eigenvalues k * hM.eigenvectorBasis.repr x k := fun k ↦ by
      rw [hM.eigenvectorBasis.repr_apply_apply, hM.eigenvectorBasis.repr_apply_apply]
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, x]
      rw [dotProduct_comm (M *ᵥ v) _,
        ← symm_dotProduct_mulVec_comm hM.isSymm v (hM.eigenvectorBasis k).ofLp,
        hM.mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul, dotProduct_comm]
    have hMv_norm : (M *ᵥ v) ⬝ᵥ (M *ᵥ v) =
        ∑ k : Fin n, hM.eigenvalues k ^ 2 * (hM.eigenvectorBasis.repr x k) ^ 2 := by
      rw [show (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = ‖WithLp.toLp 2 (M *ᵥ v)‖ ^ 2 by
          rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq],
        ← LinearIsometryEquiv.norm_map hM.eigenvectorBasis.repr, EuclideanSpace.real_norm_sq_eq]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hrepr]; ring
    rw [hv_norm, hMv_norm, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hmin_le : minEigenvalueReal M ≤ hM.eigenvalues k := by
      rw [minEigenvalueReal_def, dite_eq_left hM, dite_eq_left hn]
      convert hM.minEigenvalue_le_eigenvalues k
    have hle_max : hM.eigenvalues k ≤ maxEigenvalueReal M := by
      rw [maxEigenvalueReal_def, dite_eq_left hM, dite_eq_left hn]
      convert hM.eigenvalues_le_maxEigenvalue k
    rcases le_or_gt 0 (hM.eigenvalues k) with hnn | hneg
    · exact (pow_le_pow_left₀ hnn hle_max 2).trans (le_max_left _ _)
    · have hle : (-hM.eigenvalues k) ^ 2 ≤ (-minEigenvalueReal M) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      rw [neg_sq, neg_sq] at hle; exact hle.trans (le_max_right _ _)
  · rw [not_nonempty_iff] at hn
    have hv0 : v = 0 := funext fun i ↦ (hn.false i).elim
    simp [hv0]

private theorem max_eig_sq_eq_of_posSemidef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) :
    max (maxEigenvalueReal M ^ 2) (minEigenvalueReal M ^ 2) = maxEigenvalueReal M ^ 2 :=
  max_eq_left (pow_le_pow_left₀ (minEigenvalueReal_nonneg_of_posSemidef hM)
    (minEigenvalueReal_le_maxEigenvalueReal hM.isHermitian) 2)

private theorem isHermitian_one_sub_smul_expectedT {m n p q : ℕ} (P : SketchProblem m n p q)
    (ω : ℝ) (w : Fin q → ℝ) : (1 - ω • P.expectedT w).IsHermitian := by
  have hT : (P.expectedT w).IsHermitian := by
    rw [SketchProblem.expectedT_def, IsHermitian, conjTranspose_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [conjTranspose_smul, star_trivial, (P.posSemidef_sketchT i).isHermitian.eq]
  rw [IsHermitian, conjTranspose_sub, conjTranspose_one, conjTranspose_smul, star_trivial, hT.eq]

private theorem posSemidef_one_sub_smul_expectedT_of_G_eq_B {m n p q : ℕ}
    (P : SketchProblem m n p q) (hGB : P.G = P.B) {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1)
    (pDist : PMF (Fin q)) :
    (1 - ω • P.expectedT (fun i ↦ (pDist i).toReal)).PosSemidef := by
  have hH := isHermitian_one_sub_smul_expectedT P ω (fun i ↦ (pDist i).toReal)
  refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun v ↦ ?_
  have hproj_le : ∀ i : Fin q, v ⬝ᵥ (P.sketchT i *ᵥ v) ≤ v ⬝ᵥ v := fun i ↦ by
    have hTT : (P.sketchT i *ᵥ v) ⬝ᵥ (P.sketchT i *ᵥ v) = v ⬝ᵥ (P.sketchT i *ᵥ v) := by
      have hc := matInner_congr_mul (M := (1 : Matrix (Fin n) (Fin n) ℝ)) (P.isSymm_sketchT i) v v
      simpa only [Matrix.mul_one, one_mulVec, P.sketchT_sq_of_G_eq_B hGB i] using hc
    have hnn : 0 ≤ (v - P.sketchT i *ᵥ v) ⬝ᵥ (v - P.sketchT i *ᵥ v) := by
      simpa only [star_trivial] using dotProduct_self_star_nonneg (v - P.sketchT i *ᵥ v)
    simp only [dotProduct_sub, sub_dotProduct, dotProduct_comm (P.sketchT i *ᵥ v) v, hTT] at hnn
    linarith
  have hEv : v ⬝ᵥ (P.expectedT (fun i ↦ (pDist i).toReal) *ᵥ v) ≤ v ⬝ᵥ v := by
    rw [SketchProblem.expectedT_def, Matrix.sum_mulVec, dotProduct_sum]
    calc ∑ i : Fin q, v ⬝ᵥ (((pDist i).toReal • P.sketchT i) *ᵥ v)
        = ∑ i : Fin q, (pDist i).toReal * (v ⬝ᵥ (P.sketchT i *ᵥ v)) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      _ ≤ ∑ i : Fin q, (pDist i).toReal * (v ⬝ᵥ v) := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (hproj_le i) ENNReal.toReal_nonneg
      _ = v ⬝ᵥ v := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one pDist, one_mul]
  have hvv_nn : 0 ≤ v ⬝ᵥ v := by simpa only [star_trivial] using dotProduct_self_star_nonneg v
  simp only [Matrix.sub_mulVec, one_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, star_trivial, sub_nonneg]
  exact (mul_le_mul_of_nonneg_left hEv hω0).trans
    ((mul_le_mul_of_nonneg_right hω1 hvv_nn).trans_eq (one_mul _))

end CesaroAndHelpers

section MeanErrorAndBiasVariance

namespace SketchProblem

variable {m n p q : ℕ} (P : SketchProblem m n p q)

private theorem integrable_avg_ssdTrajLaw {E : Type*} [NormedAddCommGroup E] (ω : ℝ)
    (x₀ : Fin n → ℝ) (rule : (Fin n → ℝ) → PMF (Fin q))
    (hrule : Measurable (fun x ↦ (rule x).toMeasure)) (k shift : ℕ) (ψ : (Fin n → ℝ) → E) :
    Integrable (fun x ↦ ψ ((k : ℝ)⁻¹ • ∑ l ∈ Finset.range k, x (l + shift)))
      (P.ssdTrajLaw ω x₀ rule hrule) := by
  rw [ssdTrajLaw_def, ssdTrajLawOfMeasure_def]
  let F : (Π _ : Finset.Iic (k + shift), Fin n → ℝ) → E := fun pref ↦
    ψ ((k : ℝ)⁻¹ • ∑ l : Fin k, pref ⟨l.1 + shift, Finset.mem_Iic.mpr (by omega)⟩)
  have heq : (fun x : ℕ → Fin n → ℝ ↦ ψ ((k : ℝ)⁻¹ • ∑ l ∈ Finset.range k, x (l + shift))) =
      fun x ↦ F (Preorder.frestrictLe (k + shift) x) := by
    ext x; dsimp only [F]; congr 1
    rw [← Fin.sum_univ_eq_sum_range (fun l ↦ x (l + shift)) k]; rfl
  rw [heq]; exact integrable_frestrictLe_trajLaw_dirac x₀ _ _ _ _ (k + shift) F

/-- Automatic integrability of `ψ (cesaroAvg0 x k)` under `ssdTrajLaw`. -/
theorem integrable_cesaroAvg0_ssdTrajLaw {E : Type*} [NormedAddCommGroup E]
    (ω : ℝ) (x₀ : Fin n → ℝ) (rule : (Fin n → ℝ) → PMF (Fin q))
    (hrule : Measurable (fun x ↦ (rule x).toMeasure)) (k : ℕ) (ψ : (Fin n → ℝ) → E) :
    Integrable (fun x ↦ ψ (cesaroAvg0 x k)) (P.ssdTrajLaw ω x₀ rule hrule) := by
  simpa [cesaroAvg0_def] using P.integrable_avg_ssdTrajLaw ω x₀ rule hrule k 0 ψ

/-- Automatic integrability of `ψ (cesaroAvg1 x k)` under `ssdTrajLaw`. -/
theorem integrable_cesaroAvg1_ssdTrajLaw {E : Type*} [NormedAddCommGroup E]
    (ω : ℝ) (x₀ : Fin n → ℝ) (rule : (Fin n → ℝ) → PMF (Fin q))
    (hrule : Measurable (fun x ↦ (rule x).toMeasure)) (k : ℕ) (ψ : (Fin n → ℝ) → E) :
    Integrable (fun x ↦ ψ (cesaroAvg1 x k)) (P.ssdTrajLaw ω x₀ rule hrule) := by
  simpa [cesaroAvg1_def] using P.integrable_avg_ssdTrajLaw ω x₀ rule hrule k 1 ψ

private theorem ssdStep_sub_eq_of_G_eq_B (hGB : P.G = P.B) (ω : ℝ) (i : Fin q)
    {xStar : Fin n → ℝ} (hxStar : P.A *ᵥ xStar = P.b) (x : Fin n → ℝ) :
    P.ssdStep ω i x - xStar = (1 - ω • (P.G⁻¹ * P.sketchZ i)) *ᵥ (x - xStar) := by
  rw [ssdStep_def, ssdStepsize_eq_one_of_G_eq_B P hGB i x, mul_one,
    P.sketchGradG_eq_Ginv_Z_mulVec i hxStar x, Matrix.sub_mulVec, one_mulVec, Matrix.smul_mulVec,
    mulVec_mulVec]; abel

/-- **Mean-error contraction (spectral-radius form, `G = B`, state-independent rule)**:
When `G = B` and sketches are sampled independently from a fixed distribution `pDist : PMF (Fin q)`,
the `G`-norm squared of the mean error `E[x_{k+1} - x*]` contracts by the squared spectral radius
`max (λ_max(I - ω E[T])^2) (λ_min(I - ω E[T])^2)`. -/
theorem ssd_mean_error_contraction_spectralRadius (hGB : P.G = P.B) (ω : ℝ)
    (μ₀ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ₀] (pDist : PMF (Fin q))
    {xStar : Fin n → ℝ} (hxStar : P.A *ᵥ xStar = P.b) (k : ℕ)
    (hint_k : Integrable (fun x : ℕ → Fin n → ℝ ↦ x k)
      (P.ssdTrajLawOfMeasure ω μ₀ (fun _ ↦ pDist) measurable_const))
    (hint_succ : Integrable (fun x : ℕ → Fin n → ℝ ↦ x (k + 1))
      (P.ssdTrajLawOfMeasure ω μ₀ (fun _ ↦ pDist) measurable_const)) :
    let μ := P.ssdTrajLawOfMeasure ω μ₀ (fun _ ↦ pDist) measurable_const
    let M := 1 - ω • P.expectedT (fun i ↦ (pDist i).toReal)
    matNormSq P.G ((∫ x, x (k + 1) ∂μ) - xStar) ≤
      max (maxEigenvalueReal M ^ 2) (minEigenvalueReal M ^ 2) *
        matNormSq P.G ((∫ x, x k ∂μ) - xStar) := by
  dsimp only
  set μ := P.ssdTrajLawOfMeasure ω μ₀ (fun _ ↦ pDist) measurable_const
  set w : Fin q → ℝ := fun i ↦ (pDist i).toReal
  set M : Matrix (Fin n) (Fin n) ℝ := 1 - ω • P.expectedT w
  set L : Matrix (Fin n) (Fin n) ℝ := 1 - ω • (P.G⁻¹ * P.expectedZ w)
  have hsum_w : ∑ i : Fin q, w i = 1 := PMF.sum_toReal_eq_one pDist
  have hstep_sum : ∀ y : Fin n → ℝ,
      (∑ i : Fin q, w i • P.ssdStep ω i y) - xStar = L *ᵥ (y - xStar) := fun y ↦ by
    calc (∑ i : Fin q, w i • P.ssdStep ω i y) - xStar
        = ∑ i : Fin q, w i • (P.ssdStep ω i y - xStar) := by
          conv_lhs => arg 2; rw [← one_smul ℝ xStar, ← hsum_w, Finset.sum_smul]
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ (smul_sub (w i) (P.ssdStep ω i y) xStar).symm
      _ = ∑ i : Fin q, w i • ((1 - ω • (P.G⁻¹ * P.sketchZ i)) *ᵥ (y - xStar)) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [P.ssdStep_sub_eq_of_G_eq_B hGB ω i hxStar y]
      _ = (∑ i : Fin q, w i • (1 - ω • (P.G⁻¹ * P.sketchZ i))) *ᵥ (y - xStar) := by
          rw [Matrix.sum_mulVec]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.smul_mulVec]
      _ = L *ᵥ (y - xStar) := by
          congr 1; simp only [L, expectedZ_def, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
            hsum_w, one_smul, Matrix.mul_sum, Matrix.mul_smul, smul_smul, Finset.smul_sum]
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm]
  have hint_s : Integrable (fun x : ℕ → Fin n → ℝ ↦
      ∑ i : Fin q, w i • P.ssdStep ω i (x k)) μ := by
    rw [show (fun x : ℕ → Fin n → ℝ ↦ ∑ i : Fin q, w i • P.ssdStep ω i (x k)) =
        fun x ↦ L *ᵥ (x k - xStar) + xStar by
      ext x j; have := congrFun (hstep_sum (x k)) j
      simp only [Pi.sub_apply] at this; simp only [Pi.add_apply]; linarith]
    exact (L.toLin'.toContinuousLinearMap.integrable_comp (hint_k.sub (integrable_const xStar)))
      |>.add (integrable_const xStar)
  have hmean_eq : (∫ x, x (k + 1) ∂μ) - xStar = L *ᵥ ((∫ x, x k ∂μ) - xStar) := by
    have hsucc_eq : ∫ x, x (k + 1) ∂μ = ∫ x, ∑ i : Fin q, w i • P.ssdStep ω i (x k) ∂μ := by
      ext j
      rw [eval_integral (integrable_pi_iff.mp hint_succ) j,
        eval_integral (integrable_pi_iff.mp hint_s) j]
      simpa [Finset.sum_apply, smul_eq_mul] using
        P.integral_eval_succ_ssdTrajLawOfMeasure ω μ₀ (fun _ ↦ pDist) measurable_const k
          (measurable_pi_apply j) ((integrable_pi_iff.mp hint_succ) j)
    rw [hsucc_eq]
    have hsub_int : ∫ x, ((∑ i : Fin q, w i • P.ssdStep ω i (x k)) - xStar) ∂μ =
        (∫ x, ∑ i : Fin q, w i • P.ssdStep ω i (x k) ∂μ) - xStar := by
      rw [integral_sub hint_s (integrable_const xStar), integral_const]; simp
    have hsub_k : Integrable (fun x : ℕ → Fin n → ℝ ↦ x k - xStar) μ :=
      hint_k.sub (integrable_const xStar)
    rw [← hsub_int,
      show (fun x : ℕ → Fin n → ℝ ↦ (∑ i : Fin q, w i • P.ssdStep ω i (x k)) - xStar) =
        fun x ↦ L.toLin'.toContinuousLinearMap (x k - xStar) from
          funext fun x ↦ hstep_sum (x k),
      ContinuousLinearMap.integral_comp_comm _ hsub_k,
      integral_sub hint_k (integrable_const xStar), integral_const]; simp
  rw [hmean_eq]
  set e := (∫ x, x k ∂μ) - xStar
  set v := matrixHalf P.G *ᵥ e
  have hsim : matrixHalf P.G * L = M * matrixHalf P.G := by
    have hGinv : matrixHalf P.G * P.G⁻¹ = matrixInvHalf P.G := by
      rw [← matrixInvHalf_mul_self P.G_posDef, ← Matrix.mul_assoc,
        matrixHalf_mul_matrixInvHalf P.G_posDef, Matrix.one_mul]
    have hZ_eq : P.expectedZ w = matrixHalf P.G * P.expectedT w * matrixHalf P.G := by
      simp only [expectedZ_def, expectedT_def, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
        Matrix.smul_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by
        congr 1; exact (P.matrixHalf_mul_sketchT_mul_matrixHalf i).symm
    have hTZ : matrixHalf P.G * (P.G⁻¹ * P.expectedZ w) = P.expectedT w * matrixHalf P.G := by
      rw [← Matrix.mul_assoc, hGinv, hZ_eq]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (matrixInvHalf P.G) (matrixHalf P.G),
        matrixInvHalf_mul_matrixHalf P.G_posDef, Matrix.one_mul]
    simp only [L, M, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_smul, Matrix.smul_mul, hTZ]
  have hnorm_lhs : matNormSq P.G (L *ᵥ e) = (M *ᵥ v) ⬝ᵥ (M *ᵥ v) := by
    rw [← matNormSq_matrixHalf_eq P.G_posDef.posSemidef (L *ᵥ e), mulVec_mulVec, hsim,
      ← mulVec_mulVec]
  rw [hnorm_lhs, (matNormSq_matrixHalf_eq P.G_posDef.posSemidef e).symm]
  exact dotProduct_mulVec_sq_le_spectralRadius_sq (isHermitian_one_sub_smul_expectedT P ω w) v

/-- **Mean-error contraction (`λ_max^2` form under PSD `I - ω E[T]`)**:
When `G = B`, sketches are sampled from a state-independent `pDist : PMF (Fin q)`, and
`1 - ω • P.expectedT (fun i ↦ (pDist i).toReal)` is positive semidefinite (in particular whenever
`0 ≤ ω ≤ 1`), the mean-error contraction factor is literally
`maxEigenvalueReal (1 - ω • P.expectedT (fun i ↦ (pDist i).toReal)) ^ 2`. -/
theorem ssd_mean_error_contraction_psd (hGB : P.G = P.B) (ω : ℝ)
    (μ₀ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ₀] (pDist : PMF (Fin q))
    (hM_psd : (1 - ω • P.expectedT (fun i ↦ (pDist i).toReal)).PosSemidef)
    {xStar : Fin n → ℝ} (hxStar : P.A *ᵥ xStar = P.b) (k : ℕ)
    (hint_k : Integrable (fun x : ℕ → Fin n → ℝ ↦ x k)
      (P.ssdTrajLawOfMeasure ω μ₀ (fun _ ↦ pDist) measurable_const))
    (hint_succ : Integrable (fun x : ℕ → Fin n → ℝ ↦ x (k + 1))
      (P.ssdTrajLawOfMeasure ω μ₀ (fun _ ↦ pDist) measurable_const)) :
    let μ := P.ssdTrajLawOfMeasure ω μ₀ (fun _ ↦ pDist) measurable_const
    let M := 1 - ω • P.expectedT (fun i ↦ (pDist i).toReal)
    matNormSq P.G ((∫ x, x (k + 1) ∂μ) - xStar) ≤
      maxEigenvalueReal M ^ 2 * matNormSq P.G ((∫ x, x k ∂μ) - xStar) := by
  have h := P.ssd_mean_error_contraction_spectralRadius hGB ω μ₀ pDist hxStar k hint_k hint_succ
  dsimp only at h ⊢; rwa [max_eig_sq_eq_of_posSemidef hM_psd] at h

/-- **Mean-error contraction (`λ_max^2` form for `0 ≤ ω ≤ 1` from deterministic `x₀`)**:
When `G = B`, `0 ≤ ω ≤ 1`, and sketches follow a state-independent distribution `pDist`,
the mean error under `ssdTrajLaw` contracts with factor `λ_max(I - ω E[T])^2`. -/
theorem ssd_mean_error_contraction_unit (hGB : P.G = P.B) {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1)
    (x₀ : Fin n → ℝ) (pDist : PMF (Fin q))
    {xStar : Fin n → ℝ} (hxStar : P.A *ᵥ xStar = P.b) (k : ℕ) :
    let μ := P.ssdTrajLaw ω x₀ (fun _ ↦ pDist) measurable_const
    let M := 1 - ω • P.expectedT (fun i ↦ (pDist i).toReal)
    matNormSq P.G ((∫ x, x (k + 1) ∂μ) - xStar) ≤
      maxEigenvalueReal M ^ 2 * matNormSq P.G ((∫ x, x k ∂μ) - xStar) := by
  dsimp only; simp only [ssdTrajLaw_def]
  exact P.ssd_mean_error_contraction_psd hGB ω (Measure.dirac x₀) pDist
    (posSemidef_one_sub_smul_expectedT_of_G_eq_B P hGB hω0 hω1 pDist) hxStar k
    (by simpa only [ssdTrajLaw_def, id] using
      P.integrable_eval_ssdTrajLaw ω x₀ (fun _ ↦ pDist) measurable_const k id)
    (by simpa only [ssdTrajLaw_def, id] using
      P.integrable_eval_ssdTrajLaw ω x₀ (fun _ ↦ pDist) measurable_const (k + 1) id)

/-- **k-step mean-error contraction (spectral-radius form, `G = B`, state-independent rule)**:
For any `ω : ℝ` and deterministic initial iterate `x₀`, the `k`-step mean error contracts by
`(max (λ_max(I - ω E[T])^2) (λ_min(I - ω E[T])^2)) ^ k`. -/
theorem ssd_mean_error_contraction_spectralRadius_k (hGB : P.G = P.B) (ω : ℝ) (x₀ : Fin n → ℝ)
    (pDist : PMF (Fin q)) {xStar : Fin n → ℝ} (hxStar : P.A *ᵥ xStar = P.b) (k : ℕ) :
    let μ := P.ssdTrajLaw ω x₀ (fun _ ↦ pDist) measurable_const
    let M := 1 - ω • P.expectedT (fun i ↦ (pDist i).toReal)
    matNormSq P.G ((∫ x, x k ∂μ) - xStar) ≤
      max (maxEigenvalueReal M ^ 2) (minEigenvalueReal M ^ 2) ^ k * matNormSq P.G (x₀ - xStar) := by
  dsimp only
  set μ := P.ssdTrajLaw ω x₀ (fun _ ↦ pDist) measurable_const
  set M := 1 - ω • P.expectedT (fun i ↦ (pDist i).toReal)
  set ρ := max (maxEigenvalueReal M ^ 2) (minEigenvalueReal M ^ 2)
  have hρ : 0 ≤ ρ := le_max_of_le_left (sq_nonneg _)
  induction k with
  | zero =>
    rw [show ∫ x, x 0 ∂μ = x₀ from P.integral_zero_ssdTrajLaw ω x₀ (fun _ ↦ pDist)
      measurable_const id, pow_zero, one_mul]
  | succ k ih =>
    have hstep := P.ssd_mean_error_contraction_spectralRadius hGB ω (Measure.dirac x₀) pDist
      hxStar k (by simpa only [ssdTrajLaw_def, id] using
        P.integrable_eval_ssdTrajLaw ω x₀ (fun _ ↦ pDist) measurable_const k id)
      (by simpa only [ssdTrajLaw_def, id] using
        P.integrable_eval_ssdTrajLaw ω x₀ (fun _ ↦ pDist) measurable_const (k + 1) id)
    dsimp only at hstep; rw [← ssdTrajLaw_def] at hstep
    exact hstep.trans ((mul_le_mul_of_nonneg_left ih hρ).trans_eq (by rw [pow_succ', mul_assoc]))

/-- **k-step mean-error contraction (`λ_max^2` form for `0 ≤ ω ≤ 1` from deterministic `x₀`)**:
When `G = B`, `0 ≤ ω ≤ 1`, and sketches follow a state-independent distribution `pDist`,
`‖E[x_k - x*]‖_G^2 ≤ λ_max(I - ω E[T]) ^ (2k) * ‖x₀ - x*‖_G^2`. -/
theorem ssd_mean_error_contraction_k (hGB : P.G = P.B) {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1)
    (x₀ : Fin n → ℝ) (pDist : PMF (Fin q)) {xStar : Fin n → ℝ} (hxStar : P.A *ᵥ xStar = P.b)
    (k : ℕ) :
    let μ := P.ssdTrajLaw ω x₀ (fun _ ↦ pDist) measurable_const
    let M := 1 - ω • P.expectedT (fun i ↦ (pDist i).toReal)
    matNormSq P.G ((∫ x, x k ∂μ) - xStar) ≤
      (maxEigenvalueReal M ^ 2) ^ k * matNormSq P.G (x₀ - xStar) := by
  have h := P.ssd_mean_error_contraction_spectralRadius_k hGB ω x₀ pDist hxStar k
  dsimp only at h ⊢
  rwa [max_eig_sq_eq_of_posSemidef
    (posSemidef_one_sub_smul_expectedT_of_G_eq_B P hGB hω0 hω1 pDist)] at h

end SketchProblem

/-- **Bias–variance decomposition in `G`-norm**:
For any probability measure `μ`, symmetric `G`, target `xStar`, and integrable `X : Ω → Fin n → ℝ`
whose squared `G`-norm is integrable,
`‖E[X] - xStar‖_G^2 = E[‖X - xStar‖_G^2] - E[‖X - E[X]‖_G^2]`. -/
theorem matNormSq_integral_sub_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.IsSymm)
    {X : Ω → Fin n → ℝ} (hX : Integrable X μ) (xStar : Fin n → ℝ)
    (hX_sq : Integrable (fun ω ↦ matNormSq G (X ω - xStar)) μ) :
    matNormSq G ((∫ ω, X ω ∂μ) - xStar) =
      (∫ ω, matNormSq G (X ω - xStar) ∂μ) -
        (∫ ω, matNormSq G (X ω - ∫ ω', X ω' ∂μ) ∂μ) := by
  set m := ∫ ω, X ω ∂μ
  let φ : (Fin n → ℝ) →L[ℝ] ℝ :=
    { toFun := fun v ↦ v ⬝ᵥ (G *ᵥ (m - xStar))
      map_add' := fun u v ↦ add_dotProduct u v _
      map_smul' := fun c u ↦ by simp [smul_dotProduct]
      cont := by
        change Continuous fun v : Fin n → ℝ ↦ ∑ i : Fin n, v i * (G *ᵥ (m - xStar)) i; fun_prop }
  have hlin_int : Integrable (fun ω ↦ matInner G (X ω - m) (m - xStar)) μ :=
    φ.integrable_comp (hX.sub (integrable_const m))
  have hcross_zero : ∫ ω, matInner G (X ω - m) (m - xStar) ∂μ = 0 := by
    have hcomp : ∫ ω, φ (X ω - m) ∂μ = φ (∫ ω, (X ω - m) ∂μ) :=
      φ.integral_comp_comm (hX.sub (integrable_const m))
    have hzero : ∫ ω, (X ω - m) ∂μ = 0 := by
      rw [integral_sub hX (integrable_const m), integral_const]; simp [m]
    change ∫ ω, φ (X ω - m) ∂μ = 0; rw [hcomp, hzero, map_zero]
  have hexpand : ∀ ω, matNormSq G (X ω - xStar) =
      matNormSq G (X ω - m) + 2 * matInner G (X ω - m) (m - xStar) + matNormSq G (m - xStar) :=
    fun ω ↦ by rw [show X ω - xStar = (X ω - m) + (m - xStar) by abel, matNormSq_add hG]
  have hvar_int : Integrable (fun ω ↦ matNormSq G (X ω - m)) μ := by
    rw [show (fun ω ↦ matNormSq G (X ω - m)) = fun ω ↦
        matNormSq G (X ω - xStar) - 2 * matInner G (X ω - m) (m - xStar) -
          matNormSq G (m - xStar) from funext fun ω ↦ by linarith [hexpand ω]]
    exact (hX_sq.sub (hlin_int.const_mul 2)).sub (integrable_const _)
  have h1 : ∫ ω, matNormSq G (X ω - xStar) ∂μ =
      ∫ ω, (matNormSq G (X ω - m) + 2 * matInner G (X ω - m) (m - xStar) +
        matNormSq G (m - xStar)) ∂μ := integral_congr_ae (Filter.Eventually.of_forall hexpand)
  have hadd1 := integral_add hvar_int (hlin_int.const_mul 2)
  have hadd2 := integral_add (hvar_int.add (hlin_int.const_mul 2))
    (integrable_const (matNormSq G (m - xStar)))
  simp only [Pi.add_apply, integral_const_mul, integral_const, smul_eq_mul, Measure.real,
    measure_univ, ENNReal.toReal_one, one_mul] at hadd1 hadd2
  linarith

namespace SketchProblem

/-- Specialization of the `G`-norm bias–variance decomposition to `ssdTrajLaw`. -/
theorem ssd_bias_variance {m n p q : ℕ} (P : SketchProblem m n p q) (ω : ℝ) (x₀ xStar : Fin n → ℝ)
    (rule : (Fin n → ℝ) → PMF (Fin q)) (hrule : Measurable (fun x ↦ (rule x).toMeasure)) (k : ℕ) :
    let μ := P.ssdTrajLaw ω x₀ rule hrule
    matNormSq P.G ((∫ x, x k ∂μ) - xStar) =
      (∫ x, matNormSq P.G (x k - xStar) ∂μ) -
        (∫ x, matNormSq P.G (x k - ∫ y, y k ∂μ) ∂μ) :=
  matNormSq_integral_sub_eq P.G_posDef.isHermitian.isSymm
    (P.integrable_eval_ssdTrajLaw ω x₀ rule hrule k id) xStar
    (P.integrable_eval_ssdTrajLaw ω x₀ rule hrule k fun y ↦ matNormSq P.G (y - xStar))

end SketchProblem

end MeanErrorAndBiasVariance

section Theorem9Counterexamples

private lemma maxEigenvalueReal_le_of_dot_le {n : Type*} [Fintype n] [Nonempty n]
    {M : Matrix n n ℝ} (hM : M.IsHermitian) {c : ℝ}
    (hquad : ∀ v : n → ℝ, v ⬝ᵥ (M *ᵥ v) ≤ c * (v ⬝ᵥ v)) :
    maxEigenvalueReal M ≤ c := by
  classical
  rw [maxEigenvalueReal_def, dite_eq_left hM, dite_eq_left ‹Nonempty n›]
  dsimp only
  rcases hM.isGreatest_range_eigenvalues_maxEigenvalue.1 with ⟨k, hk⟩
  rw [← hk]
  let v := (hM.eigenvectorBasis k).ofLp
  have hvv : v ⬝ᵥ v = 1 := by
    have hsq1 : ‖hM.eigenvectorBasis k‖ ^ 2 = 1 := by
      rw [hM.eigenvectorBasis.orthonormal.norm_eq_one k, one_pow]
    rw [EuclideanSpace.real_norm_sq_eq] at hsq1; simpa [dotProduct, sq, v] using hsq1
  have hvq : v ⬝ᵥ (M *ᵥ v) = hM.eigenvalues k := by
    rw [hM.mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul, hvv, mul_one]
  simpa [hvq, hvv] using hquad v

private lemma one_row_ne_zero {n : ℕ} (r : Fin n) :
    (1 : Matrix (Fin n) (Fin n) ℝ).row r ≠ 0 := fun h ↦ by
  have := congrFun h r; simp [Matrix.row_apply] at this

/-- **Counterexample to the literal `λ_max^2` form of Theorem 9 (`th:ssd1`)**:
On an exact `2 × 2` system (`A = G = B = 1`, `S_0 = 1`, `S_1 = diag(1, 0)`) with uniform
state-independent sampling `pDist`, `ω = 3 / 2 ∈ (0, 2)`, and `x₀ = ![1, 0]`, the matrix
`M = I - ω E[T] = diag(-1/2, 1/4)` has `maxEigenvalueReal M = 1/4`, yet at `k = 0 → 1`,
`‖E[x₁ - x*]‖_G^2 = 1/4 > 1/16 = maxEigenvalueReal M ^ 2 * ‖E[x₀ - x*]‖_G^2`. -/
theorem th_ssd1_spectral_radius_counterexample :
    ∃ (P : SketchProblem 2 2 2 2) (pDist : PMF (Fin 2)) (ω : ℝ) (x₀ xStar : Fin 2 → ℝ),
      P.Exactness ∧ P.G = P.B ∧ 0 < ω ∧ ω < 2 ∧ P.A *ᵥ xStar = P.b ∧
      let μ := P.ssdTrajLaw ω x₀ (fun _ ↦ pDist) measurable_const
      let M := 1 - ω • P.expectedT (fun i ↦ (pDist i).toReal)
      maxEigenvalueReal M ^ 2 * matNormSq P.G ((∫ x, x 0 ∂μ) - xStar) <
        matNormSq P.G ((∫ x, x 1 ∂μ) - xStar) := by
  classical
  let D : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
  let P : SketchProblem 2 2 2 2 :=
    { A := 1, b := 0, t := 0, G := 1, B := 1, S := fun i ↦ if i = 0 then 1 else D,
      G_posDef := Matrix.PosDef.one, B_posDef := Matrix.PosDef.one,
      consistent := ⟨0, by simp⟩, no_zero_rows := one_row_ne_zero }
  have hD_psd : D.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hD_mul : D * D = D := by
    rw [show D = diagonal ![1, 0] from rfl, diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hpinvD : symmPinv D = D := by
    rw [symmPinv_def]; symm; exact eq_covariancePseudoInverse_of_penrose hD_psd
      (by rw [hD_mul, hD_mul]) (by rw [hD_mul, hD_mul])
      (by rw [hD_mul]; exact hD_psd.isHermitian) (by rw [hD_mul]; exact hD_psd.isHermitian)
  have hH0 : P.sketchProjH 0 = 1 := by
    rw [SketchProblem.sketchProjH_def]
    simp [P, symmPinv_def, covariancePseudoInverse_of_posDef Matrix.PosDef.one]
  have hH1 : P.sketchProjH 1 = D := by
    rw [SketchProblem.sketchProjH_def, show P.S 1 = D from rfl, hD_psd.isHermitian.isSymm.eq]
    simp only [P, Matrix.transpose_one, Matrix.mul_one, inv_one, hD_mul, hpinvD]
  have hT_eq : ∀ i : Fin 2, P.sketchT i = P.sketchProjH i := fun i ↦ by
    rw [SketchProblem.sketchT_def, SketchProblem.sketchZ_def]
    simp [P, matrixInvHalf_def, CFC.sqrt_one]
  have hEx : P.Exactness := Or.inl (by
    rw [SketchProblem.sumH_def, Fin.sum_univ_two, hH0, hH1]
    exact Matrix.PosDef.one.add_posSemidef hD_psd)
  have hhalf : (2⁻¹ : ℝ≥0∞) + 2⁻¹ = 1 := by
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  let pDist : PMF (Fin 2) := PMF.ofFintype (fun _ : Fin 2 ↦ (1 / 2 : ℝ≥0∞))
    (by rw [Fin.sum_univ_two]; simpa using hhalf)
  have hp : ∀ i : Fin 2, (pDist i).toReal = 1 / 2 := fun i ↦ by simp [pDist]
  refine ⟨P, pDist, 3 / 2, ![1, 0], 0, hEx, rfl, by norm_num, by norm_num, by simp [P], ?_⟩
  dsimp only
  set μ := P.ssdTrajLaw (3 / 2) ![1, 0] (fun _ ↦ pDist) measurable_const
  set M := 1 - (3 / 2 : ℝ) • P.expectedT (fun i ↦ (pDist i).toReal)
  have hM_eq : M = diagonal ![-1 / 2, 1 / 4] := by
    have hM' : M = 1 - (3 / 2 : ℝ) • ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (1 / 2 : ℝ) • D) := by
      simp only [M, SketchProblem.expectedT_def, Fin.sum_univ_two, hp, hT_eq, hH0, hH1]
    rw [hM']; ext i j; fin_cases i <;> fin_cases j <;> norm_num [D]
  have hM_herm : M.IsHermitian := by rw [hM_eq]; exact isHermitian_diagonal _
  have hM_max_lo : 0 ≤ maxEigenvalueReal M := by
    have h1 := dotProduct_le_maxEigenvalueReal_mul hM_herm ![0, 1]
    have hq : (![0, 1] : Fin 2 → ℝ) ⬝ᵥ (M *ᵥ ![0, 1]) = 1 / 4 := by
      rw [hM_eq]; simp [dotProduct, mulVec]
    have hn : (![0, 1] : Fin 2 → ℝ) ⬝ᵥ ![0, 1] = 1 := by simp [dotProduct]
    rw [hq, hn, mul_one] at h1; linarith
  have hM_max_hi : maxEigenvalueReal M ≤ 1 / 4 := maxEigenvalueReal_le_of_dot_le hM_herm fun v ↦ by
    rw [hM_eq]; simp [dotProduct, mulVec]; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have hM_sq : maxEigenvalueReal M ^ 2 ≤ 1 / 16 :=
    (pow_le_pow_left₀ hM_max_lo hM_max_hi 2).trans_eq (by norm_num)
  have h0 : ∫ x, x 0 ∂μ = ![1, 0] :=
    P.integral_zero_ssdTrajLaw (3 / 2) ![1, 0] (fun _ ↦ pDist) measurable_const id
  have hstep : ∀ i : Fin 2, P.ssdStep (3 / 2) i ![1, 0] = ![-1 / 2, 0] := fun i ↦ by
    rw [SketchProblem.ssdStep_def, ssdStepsize_eq_one_of_G_eq_B P rfl i ![1, 0], mul_one,
      P.sketchGradG_eq_Ginv_Z_mulVec i (by simp [P] : P.A *ᵥ (0 : Fin 2 → ℝ) = P.b) ![1, 0],
      show P.sketchZ i = if i = 0 then 1 else D by
        rw [SketchProblem.sketchZ_def]; fin_cases i <;> simp [P, hH0, hH1]]
    fin_cases i <;> ext j <;> fin_cases j <;> simp [P, D, mulVec] <;> norm_num
  have h1 : ∫ x, x 1 ∂μ = ![-1 / 2, 0] := by
    have hint1 : Integrable (fun x : ℕ → Fin 2 → ℝ ↦ x 1) μ :=
      P.integrable_eval_ssdTrajLaw (3 / 2) ![1, 0] (fun _ ↦ pDist) measurable_const 1 id
    ext j
    rw [eval_integral (integrable_pi_iff.mp hint1) j,
      P.integral_eval_succ_ssdTrajLaw (3 / 2) ![1, 0] (fun _ ↦ pDist)
        measurable_const 0 (measurable_pi_apply j),
      P.integral_zero_ssdTrajLaw (3 / 2) ![1, 0] (fun _ ↦ pDist) measurable_const
        (fun y ↦ ∑ i : Fin 2, (pDist i).toReal * P.ssdStep (3 / 2) i y j),
      Fin.sum_univ_two, hp 0, hp 1, hstep 0, hstep 1]
    fin_cases j; · simp; norm_num
    · simp
  rw [h0, h1, sub_zero, sub_zero,
    show matNormSq P.G ![1, 0] = 1 by simp [P, dotProduct, Fin.sum_univ_two],
    show matNormSq P.G ![-1 / 2, 0] = 1 / 4 by simp [P, dotProduct, Fin.sum_univ_two]; norm_num,
    mul_one]
  linarith

/-- **Counterexample to pulling `I - ω E[α T]` out of the outer expectation in Theorem 9
(`th:ssd1`) for state-dependent rules**:
On an exact `2 × 2` system (`A = G = B = 1`, `q = 4` rank-1 sketches `(4, -3)ᵀ`, `(4, 3)ᵀ`,
`e₀`, `e₁`) with `ω = 1` and `x₀ = ![0, 5]`, there exists a Borel-measurable state-dependent
sketching rule `rule` such that at `k = 1 → 2`, the averaged matrix
`M = I - ω ∫ x, E[T_{rule (x 1)}] ∂μ = (1/2) I₂` satisfies
`max (λ_max(M)^2) (λ_min(M)^2) * ‖E[x₁ - x*]‖_G^2 = 64/25 < 4 = ‖E[x₂ - x*]‖_G^2`. -/
theorem th_ssd1_state_dependent_counterexample :
    ∃ (P : SketchProblem 2 2 1 4) (rule : (Fin 2 → ℝ) → PMF (Fin 4))
      (hrule : Measurable fun x ↦ (rule x).toMeasure) (ω : ℝ) (x₀ xStar : Fin 2 → ℝ),
      P.Exactness ∧ P.G = P.B ∧ 0 < ω ∧ ω < 2 ∧ P.A *ᵥ xStar = P.b ∧
      let μ := P.ssdTrajLaw ω x₀ rule hrule
      let Tavg : Matrix (Fin 2) (Fin 2) ℝ :=
        Matrix.of fun r c ↦ ∫ x, P.expectedT (fun i ↦ (rule (x 1) i).toReal) r c ∂μ
      let M := 1 - ω • Tavg
      max (maxEigenvalueReal M ^ 2) (minEigenvalueReal M ^ 2) *
          matNormSq P.G ((∫ x, x 1 ∂μ) - xStar) <
        matNormSq P.G ((∫ x, x 2 ∂μ) - xStar) := by
  classical
  let mkCol : ℝ → ℝ → Matrix (Fin 2) (Fin 1) ℝ := fun a b ↦ Matrix.of ![![a], ![b]]
  let P : SketchProblem 2 2 1 4 :=
    { A := 1, b := 0, t := 0, G := 1, B := 1,
      S := ![mkCol 4 (-3), mkCol 4 3, mkCol 1 0, mkCol 0 1],
      G_posDef := Matrix.PosDef.one, B_posDef := Matrix.PosDef.one,
      consistent := ⟨0, by simp⟩, no_zero_rows := one_row_ne_zero }
  have hH_col : ∀ (i : Fin 4) (a b : ℝ), P.S i = mkCol a b → 0 < a ^ 2 + b ^ 2 →
      P.sketchProjH i = (a ^ 2 + b ^ 2)⁻¹ • Matrix.of ![![a * a, a * b], ![a * b, b * b]] := by
    intro i a b hSi hpos
    have hG : (P.S i)ᵀ * P.A * P.B⁻¹ * P.Aᵀ * P.S i =
        Matrix.of (fun _ _ : Fin 1 ↦ a ^ 2 + b ^ 2) := by
      rw [hSi]; ext j k; fin_cases j; fin_cases k
      simp [P, mkCol, Matrix.mul_apply, Fin.sum_univ_two]; ring
    have hpd : (Matrix.of (fun _ _ : Fin 1 ↦ a ^ 2 + b ^ 2)).PosDef :=
      Matrix.PosDef.of_dotProduct_mulVec_pos
        (by rw [IsHermitian]; ext j k; fin_cases j; fin_cases k; simp) fun v hv ↦ by
          have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun j ↦ by fin_cases j; exact h0)
          simp only [dotProduct, mulVec, Fin.sum_univ_one, Matrix.of_apply, star_trivial]
          nlinarith [mul_self_pos.mpr hv0]
    have hinv : symmPinv (Matrix.of (fun _ _ : Fin 1 ↦ a ^ 2 + b ^ 2)) =
        Matrix.of (fun _ _ : Fin 1 ↦ (a ^ 2 + b ^ 2)⁻¹) := by
      rw [symmPinv_def, covariancePseudoInverse_of_posDef hpd]
      apply Matrix.inv_eq_right_inv; ext j k; fin_cases j; fin_cases k
      simp [Matrix.mul_apply, hpos.ne']
    rw [SketchProblem.sketchProjH_def, hG, hinv, hSi]
    ext r c; fin_cases r <;> fin_cases c <;> simp [mkCol, Matrix.mul_apply] <;> ring
  have hH0 : P.sketchProjH 0 = (1 / 25 : ℝ) • Matrix.of ![![16, -12], ![-12, 9]] := by
    rw [hH_col 0 4 (-3) rfl (by norm_num)]; ext r c; fin_cases r <;> fin_cases c <;> norm_num
  have hH1 : P.sketchProjH 1 = (1 / 25 : ℝ) • Matrix.of ![![16, 12], ![12, 9]] := by
    rw [hH_col 1 4 3 rfl (by norm_num)]; ext r c; fin_cases r <;> fin_cases c <;> norm_num
  have hH2 : P.sketchProjH 2 = Matrix.of ![![1, 0], ![0, 0]] := by
    rw [hH_col 2 1 0 rfl (by norm_num)]; ext r c; fin_cases r <;> fin_cases c <;> norm_num
  have hH3 : P.sketchProjH 3 = Matrix.of ![![0, 0], ![0, 1]] := by
    rw [hH_col 3 0 1 rfl (by norm_num)]; ext r c; fin_cases r <;> fin_cases c <;> norm_num
  have hT_eq_H : ∀ i : Fin 4, P.sketchT i = P.sketchProjH i := fun i ↦ by
    rw [SketchProblem.sketchT_def, SketchProblem.sketchZ_def]; simp [P, matrixInvHalf_def]
  have hEx : P.Exactness := Or.inl (by
    have h23 : P.sketchProjH 2 + P.sketchProjH 3 = 1 := by
      rw [hH2, hH3]; ext r c; fin_cases r <;> fin_cases c <;> simp
    rw [SketchProblem.sumH_def, Fin.sum_univ_four, add_assoc, add_assoc, h23, ← add_assoc,
      add_comm (P.sketchProjH 0 + P.sketchProjH 1) 1]
    exact Matrix.PosDef.one.add_posSemidef ((P.posSemidef_sketchProjH 0).add
      (P.posSemidef_sketchProjH 1)))
  have hhalf : (2⁻¹ : ℝ≥0∞) + 2⁻¹ = 1 := by
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  let p01 : PMF (Fin 4) := PMF.ofFintype ![1 / 2, 1 / 2, 0, 0]
    (by rw [Fin.sum_univ_four]; simpa using hhalf)
  let rule : (Fin 2 → ℝ) → PMF (Fin 4) :=
    fun x ↦ if x = ![0, 5] then p01 else if 0 < x 0 then PMF.pure 2 else PMF.pure 3
  have hmeas : Measurable (fun x : Fin 2 → ℝ ↦ (rule x).toMeasure) := by
    rw [show (fun x : Fin 2 → ℝ ↦ (rule x).toMeasure) = fun x ↦
        if x = ![0, 5] then p01.toMeasure else if 0 < x 0 then (PMF.pure (2 : Fin 4)).toMeasure
        else (PMF.pure (3 : Fin 4)).toMeasure by ext x s; dsimp [rule]; split_ifs <;> rfl]
    exact Measurable.ite (measurableSet_singleton _) measurable_const
      (Measurable.ite (isOpen_lt continuous_const (continuous_apply 0)).measurableSet
        measurable_const measurable_const)
  refine ⟨P, rule, hmeas, 1, ![0, 5], 0, hEx, rfl, by norm_num, by norm_num, by simp [P], ?_⟩
  dsimp only; set μ := P.ssdTrajLaw 1 ![0, 5] rule hmeas
  have hstep_eq : ∀ i x, P.ssdStep 1 i x = x - P.sketchProjH i *ᵥ x := fun i x ↦ by
    rw [SketchProblem.ssdStep_def, ssdStepsize_eq_one_of_G_eq_B P rfl i x, mul_one, one_smul,
      P.sketchGradG_eq_Ginv_Z_mulVec i (by simp [P] : P.A *ᵥ (0 : Fin 2 → ℝ) = P.b) x,
      show P.sketchZ i = P.sketchProjH i by rw [SketchProblem.sketchZ_def]; simp [P]]
    simp only [P, inv_one, one_mulVec, sub_zero]
  have hs0 : P.ssdStep 1 0 ![0, 5] = ![12 / 5, 16 / 5] := by
    rw [hstep_eq, hH0]; ext j; fin_cases j <;> simp <;> norm_num
  have hs1 : P.ssdStep 1 1 ![0, 5] = ![-12 / 5, 16 / 5] := by
    rw [hstep_eq, hH1]; ext j; fin_cases j <;> simp <;> norm_num
  have hs2 : P.ssdStep 1 2 ![12 / 5, 16 / 5] = ![0, 16 / 5] := by
    rw [hstep_eq, hH2]; ext j; fin_cases j <;> simp
  have hs3 : P.ssdStep 1 3 ![-12 / 5, 16 / 5] = ![-12 / 5, 0] := by
    rw [hstep_eq, hH3]; ext j; fin_cases j <;> simp
  have hr_y0 : rule ![12 / 5, 16 / 5] = PMF.pure 2 := by
    dsimp only [rule]; rw [ite_eq_right (fun h ↦ absurd (congrFun h 0) (by norm_num)),
      ite_eq_left (by norm_num : (0 : ℝ) < ![12 / 5, 16 / 5] 0)]
  have hr_y1 : rule ![-12 / 5, 16 / 5] = PMF.pure 3 := by
    dsimp only [rule]; rw [ite_eq_right (fun h ↦ absurd (congrFun h 0) (by norm_num)),
      ite_eq_right (by norm_num : ¬((0 : ℝ) < ![-12 / 5, 16 / 5] 0))]
  have hint_1 : ∀ {ψ : (Fin 2 → ℝ) → ℝ}, Measurable ψ →
      ∫ x, ψ (x 1) ∂μ = (1 / 2 : ℝ) * ψ ![12 / 5, 16 / 5] + (1 / 2 : ℝ) * ψ ![-12 / 5, 16 / 5] := by
    intro ψ hψ
    rw [P.integral_eval_succ_ssdTrajLaw 1 ![0, 5] rule hmeas 0 hψ,
      P.integral_zero_ssdTrajLaw 1 ![0, 5] rule hmeas
        (fun y ↦ ∑ i : Fin 4, (rule y i).toReal * ψ (P.ssdStep 1 i y)),
      show rule ![0, 5] = p01 by simp [rule], Fin.sum_univ_four,
      show (p01 0).toReal = 1 / 2 by simp [p01], show (p01 1).toReal = 1 / 2 by simp [p01],
      show (p01 2).toReal = 0 by simp [p01], show (p01 3).toReal = 0 by simp [p01], hs0, hs1]; ring
  have hr_meas : ∀ i : Fin 4, Measurable fun y : Fin 2 → ℝ ↦ (rule y i).toReal := fun i ↦ by
    have heq : (fun y ↦ rule y i) = fun y ↦ (rule y).toMeasure {i} := by
      ext y; rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i)]
    exact ENNReal.measurable_toReal.comp
      (heq ▸ (Measure.measurable_coe (measurableSet_singleton i)).comp hmeas)
  have hint_2 : ∀ {ψ : (Fin 2 → ℝ) → ℝ}, Measurable ψ →
      ∫ x, ψ (x 2) ∂μ = (1 / 2 : ℝ) * ψ ![0, 16 / 5] + (1 / 2 : ℝ) * ψ ![-12 / 5, 0] := by
    intro ψ hψ
    have hφ : Measurable fun y : Fin 2 → ℝ ↦
        ∑ i : Fin 4, (rule y i).toReal * ψ (P.ssdStep 1 i y) :=
      Finset.measurable_sum Finset.univ fun i _ ↦ (hr_meas i).mul
        (hψ.comp ((P.measurable_ssdStep_uncurry 1).comp (measurable_id.prodMk measurable_const)))
    rw [P.integral_eval_succ_ssdTrajLaw 1 ![0, 5] rule hmeas 1 hψ, hint_1 hφ, hr_y0, hr_y1]
    simp only [Fin.sum_univ_four, PMF.pure_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      ENNReal.toReal_zero, zero_mul, ENNReal.toReal_one, one_mul, zero_add, add_zero, hs2, hs3]
  have hx1 : ∫ x, x 1 ∂μ = ![0, 16 / 5] := by
    ext j; rw [eval_integral (integrable_pi_iff.mp (show Integrable (fun x : ℕ → Fin 2 → ℝ ↦ x 1)
      μ from P.integrable_eval_ssdTrajLaw 1 ![0, 5] rule hmeas 1 id)) j,
      hint_1 (measurable_pi_apply j)]; fin_cases j <;> norm_num
  have hx2 : ∫ x, x 2 ∂μ = ![-6 / 5, 8 / 5] := by
    ext j; rw [eval_integral (integrable_pi_iff.mp (show Integrable (fun x : ℕ → Fin 2 → ℝ ↦ x 2)
      μ from P.integrable_eval_ssdTrajLaw 1 ![0, 5] rule hmeas 2 id)) j,
      hint_2 (measurable_pi_apply j)]; fin_cases j <;> norm_num
  have hM_eq : 1 - (1 : ℝ) • Matrix.of (fun r c ↦
      ∫ x, P.expectedT (fun i ↦ (rule (x 1) i).toReal) r c ∂μ) =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have hTavg : Matrix.of (fun r c ↦ ∫ x, P.expectedT (fun i ↦ (rule (x 1) i).toReal) r c ∂μ) =
        (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext r c
      have hm_rc : Measurable fun y : Fin 2 → ℝ ↦
          P.expectedT (fun i ↦ (rule y i).toReal) r c := by
        simp only [SketchProblem.expectedT_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        exact Finset.measurable_sum Finset.univ fun i _ ↦ (hr_meas i).mul measurable_const
      rw [Matrix.of_apply, hint_1 hm_rc, hr_y0, hr_y1]
      simp only [SketchProblem.expectedT_def, Fin.sum_univ_four, PMF.pure_apply, Fin.isValue,
        Fin.reduceEq, ↓reduceIte, ENNReal.toReal_zero, zero_smul, ENNReal.toReal_one, one_smul,
        zero_add, add_zero, hT_eq_H, hH2, hH3]
      fin_cases r <;> fin_cases c <;> norm_num
    rw [hTavg, one_smul]; ext r c; fin_cases r <;> fin_cases c <;> norm_num
  have hM_psd : ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef :=
    (Matrix.PosDef.one.smul (by norm_num)).posSemidef
  have hsq : maxEigenvalueReal ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2 ≤ 1 / 4 := by
    have hM_max : maxEigenvalueReal ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ≤ 1 / 2 :=
      maxEigenvalueReal_le_of_dot_le hM_psd.isHermitian fun v ↦ by
        simp [dotProduct, mulVec]; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    exact (pow_le_pow_left₀ (maxEigenvalueReal_nonneg_of_posSemidef hM_psd) hM_max 2).trans_eq
      (by norm_num)
  rw [hM_eq, max_eig_sq_eq_of_posSemidef hM_psd, hx1, hx2, sub_zero, sub_zero,
    show matNormSq P.G ![0, 16 / 5] = 256 / 25 by
      simp [P, dotProduct, Fin.sum_univ_two]; norm_num,
    show matNormSq P.G ![-6 / 5, 8 / 5] = 4 by
      simp [P, dotProduct, Fin.sum_univ_two]; norm_num]
  nlinarith

end Theorem9Counterexamples

end Papers.arxiv_2012_13087
