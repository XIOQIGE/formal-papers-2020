module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bryan Liu, Shuangyang Li, Yixuan Xie,
   Jinhong Yuan, "A Novel Sum-Product Detection Algorithm for Faster-than-Nyquist Signaling: A
   Deep Learning Approach", arXiv:2012.08084 (v1), https://arxiv.org/abs/2012.08084. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2012_08084.Defs
public import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Deep-Learning-Assisted Sum-Product Detection, EXIT Training, and Complexity

This module formalizes the Ungerboeck and message-passing identities of the sum-product
detection algorithm (SPDA) and deep-learning-assisted sum-product detection algorithm (DL-SPDA),
the simplified 2-conv + 1-dense CNN architecture and discounted cross-entropy multi-loss,
compatible extrinsic-information preprocessing via ten Brink's EXIT `J`-function, training
stability, and per-iteration computational complexity under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2012_08084.ungerboeck_app_factorization`,
  `Papers.arxiv_2012_08084.multivariateGaussianPDFReal_eq_mul_exp_ungerboeckMetric`,
  `Papers.arxiv_2012_08084.prior_mul_multivariateGaussianPDFReal_eq`,
  `Papers.arxiv_2012_08084.spdaExtrinsic_spdaQ`,
  `Papers.arxiv_2012_08084.spdaVarToFactor_spdaQ`: Ungerboeck APP factorization,
  multivariate Gaussian channel likelihood derivation, and SPDA extrinsic/cavity identities.
* `Papers.arxiv_2012_08084.dlspdaWeightedFactorToVar_eq_spdaFactorToVar`,
  `Papers.arxiv_2012_08084.dlspdaQ_eq_spdaQ_mul`, `Papers.arxiv_2012_08084.dlspdaRun`:
  DL-SPDA multiplicative weight absorption, modified APP factorization, and multi-step execution.
* `Papers.arxiv_2012_08084.convOutDim`, `Papers.arxiv_2012_08084.conv1dLayer`,
  `Papers.arxiv_2012_08084.dlspdaCNN`, `Papers.arxiv_2012_08084.binaryCrossEntropy`,
  `Papers.arxiv_2012_08084.dlspdaMultiLoss`: strided 1D CNN with `-NeuralNetwork.relu` dense
  activation, binary cross-entropy softplus identity, and discounted multi-iteration loss.
* `Papers.arxiv_2012_08084.consistentGaussianLLR`,
  `Papers.arxiv_2012_08084.consistentGaussianLLR_log_pdf_ratio`,
  `Papers.arxiv_2012_08084.exitJFunction`, `Papers.arxiv_2012_08084.exitJFunction_continuous`,
  `Papers.arxiv_2012_08084.tendsto_exitJFunction_atTop`,
  `Papers.arxiv_2012_08084.exitJFunction_strictMono`, `Papers.arxiv_2012_08084.exitJInv`,
  `Papers.arxiv_2012_08084.exitJInv_strictMonoOn`, `Papers.arxiv_2012_08084.miGrid`,
  `Papers.arxiv_2012_08084.bundleCompatibleLLR`: consistent Gaussian LLR law, log-PDF ratio, ten
  Brink's EXIT `J`-function (continuity, asymptotic limit, strict monotonicity, and inverse `J⁻¹`),
  discrete MI grid, and bundled LLR preprocessing.
* `Papers.arxiv_2012_08084.avgLossRelChange`, `Papers.arxiv_2012_08084.IsStableTraining`,
  `Papers.arxiv_2012_08084.logMapAdditions`, `Papers.arxiv_2012_08084.logMapLUT`,
  `Papers.arxiv_2012_08084.spdaAdditions`, `Papers.arxiv_2012_08084.spdaLUT`,
  `Papers.arxiv_2012_08084.dlspdaExtraAdditions`, `Papers.arxiv_2012_08084.dlspdaExtraLUT`:
  training convergence criterion and exact Log-MAP, SPDA, and DL-SPDA operation counts.

## Source correspondence

* `arXiv:2012.08084v1`, Section II-B (`DLSPA_SingleColumn.tex:287-348`, Fig. 2): Ungerboeck APP
  factorization and SPDA updates.
* `arXiv:2012.08084v1`, Section III-A (`DLSPA_SingleColumn.tex:399-502`, Fig. 3): DL-SPDA
  updates and Steps 1–6.
* `arXiv:2012.08084v1`, Section III-B (`DLSPA_SingleColumn.tex:504-570`, Fig. 4): 2-conv +
  1-dense CNN with `-ReLU` dense layer and multi-loss.
* `arXiv:2012.08084v1`, Section III-C (`DLSPA_SingleColumn.tex:571-703`, Fig. 5): compatible
  training with consistent Gaussian extrinsic LLRs and EXIT `J`-function.
* `arXiv:2012.08084v1`, Section V-A–B (`DLSPA_SingleColumn.tex:1263-1298, 1394-1444`, Tables I
  and II): training stability and complexity.

## Formalization Notes

None.
-/

public section

namespace NeuralNetwork

/-- A 1D convolutional layer with `fn_in` input channels, `fn_out` output channels, and
filter length `fl`. -/
structure Conv1DLayer (fn_in fn_out fl : ℕ) where
  kernel : Fin fn_out → Fin fl → Fin fn_in → ℝ
  bias : Fin fn_out → ℝ

end NeuralNetwork

namespace Papers.arxiv_2012_08084

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

/-! ### Ungerboeck APP Factorization and SPDA Factor-Graph Identities -/

private lemma sum_quad_eq_diag_add_two_sum_lt {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.IsSymm) (x : Fin N → ℝ) :
    (∑ i : Fin N, ∑ j : Fin N, G i j * x i * x j) =
      (∑ i : Fin N, G i i * x i ^ 2) +
        2 * ∑ i : Fin N, ∑ j ∈ Finset.Iio i, G i j * x i * x j := by
  have hsplit : ∀ i j : Fin N, G i j * x i * x j =
      (if j < i then G i j * x i * x j else 0) +
        (if j = i then G i j * x i * x j else 0) +
        (if i < j then G i j * x i * x j else 0) := by
    intro i j
    rcases lt_trichotomy j i with hlt | rfl | hgt
    · simp [hlt, ne_of_lt hlt, not_lt.mpr (le_of_lt hlt)]
    · simp
    · simp [hgt, not_lt.mpr (le_of_lt hgt), ne_of_gt hgt]
  have hlt_eq : ∀ i : Fin N,
      (∑ j : Fin N, if j < i then G i j * x i * x j else 0) =
        ∑ j ∈ Finset.Iio i, G i j * x i * x j := by
    intro i; rw [← Finset.sum_filter]; congr 1; ext j; simp
  have hdiag_eq : ∀ i : Fin N,
      (∑ j : Fin N, if j = i then G i j * x i * x j else 0) = G i i * x i ^ 2 := by
    intro i; rw [Finset.sum_ite_eq']; simp [sq, mul_assoc]
  have hgt_eq :
      (∑ i : Fin N, ∑ j : Fin N, if i < j then G i j * x i * x j else 0) =
        ∑ i : Fin N, ∑ j ∈ Finset.Iio i, G i j * x i * x j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hlt_eq j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsym : G i j = G j i := by
      have ht := congr_fun (congr_fun hG j) i
      simpa [Matrix.transpose_apply] using ht
    split_ifs with h
    · rw [hsym]; ring
    · rfl
  have hrew : (∑ i : Fin N, ∑ j : Fin N, G i j * x i * x j) =
      ∑ i : Fin N, ∑ j : Fin N,
        ((if j < i then G i j * x i * x j else 0) +
          (if j = i then G i j * x i * x j else 0) +
          (if i < j then G i j * x i * x j else 0)) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hsplit i j
  rw [hrew]
  simp only [Finset.sum_add_distrib, hgt_eq, hlt_eq, hdiag_eq]
  ring

/-- For any symmetric matrix `G`, the Ungerboeck metric decomposes into diagonal node terms minus
strictly lower-triangular pairwise interference terms. -/
theorem ungerboeckMetric_eq_sum_lt {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm)
    (y x : Fin N → ℝ) :
    ungerboeckMetric G y x =
      (∑ i : Fin N, (y i * x i - G i i / 2 * x i ^ 2)) -
        ∑ i : Fin N, ∑ j ∈ Finset.Iio i, G i j * x i * x j := by
  rw [ungerboeckMetric_apply]
  have hxy : x ⬝ᵥ y = ∑ i : Fin N, y i * x i := by simp [dotProduct, mul_comm]
  have hxGx : x ⬝ᵥ G.mulVec x = ∑ i : Fin N, ∑ j : Fin N, G i j * x i * x j := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hhalf : (∑ i : Fin N, G i i / 2 * x i ^ 2) = (∑ i : Fin N, G i i * x i ^ 2) / 2 := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hxy, hxGx, sum_quad_eq_diag_add_two_sum_lt hG x, Finset.sum_sub_distrib]
  linarith

/-- Exact Ungerboeck factorization: for a symmetric channel matrix `G` and nonzero noise variance
parameter `σSq`, the product of prior factors `O_i(x_i)`, symbol likelihood factors `T_i(x_i)`,
and strictly lower-triangular interference factors `I_{i,j}(x_i, x_j)` (`j < i`) equals the prior
product times `exp(B_G(x) / σSq)`. -/
theorem ungerboeck_app_factorization {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.IsSymm)
    {σSq : ℝ} (hσ : σSq ≠ 0) (y : Fin N → ℝ) (O : Fin N → ℝ → ℝ) (x : Fin N → ℝ) :
    (∏ i : Fin N, (O i (x i) * spdaNodeLikelihood G σSq y i (x i) *
        ∏ j ∈ Finset.Iio i, spdaInterferenceFactor G σSq i j (x i) (x j))) =
      (∏ i : Fin N, O i (x i)) * Real.exp (ungerboeckMetric G y x / σSq) := by
  simp_rw [Finset.prod_mul_distrib, spdaNodeLikelihood_apply, spdaInterferenceFactor_apply,
    ← Real.exp_sum]
  rw [mul_assoc, ← Real.exp_add]
  congr 1; congr 1
  rw [eq_div_iff hσ, add_mul, Finset.sum_mul, Finset.sum_mul]
  have h1 : (∑ i : Fin N, (y i * x i - G i i / 2 * x i ^ 2) / σSq * σSq) =
      ∑ i : Fin N, (y i * x i - G i i / 2 * x i ^ 2) :=
    Finset.sum_congr rfl fun i _ ↦ div_mul_cancel₀ _ hσ
  have h2 : (∑ i : Fin N, (∑ j ∈ Finset.Iio i, -(G i j * x i * x j) / σSq) * σSq) =
      -(∑ i : Fin N, ∑ j ∈ Finset.Iio i, G i j * x i * x j) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ div_mul_cancel₀ _ hσ
  rw [h1, h2, ungerboeckMetric_eq_sum_lt hG y x]
  ring

/-- Under a positive-definite channel matrix `G` and noise variance `σSq > 0`, the Gaussian
channel likelihood `p(y | x)` for `y ~ N(G x, σSq G)` factors as the zero-mean reference
density `p(y | 0)` times `exp(B_G(x) / σSq)`, where `B_G(x)` is the Ungerboeck metric. -/
theorem multivariateGaussianPDFReal_eq_mul_exp_ungerboeckMetric {N : ℕ}
    {G : Matrix (Fin N) (Fin N) ℝ} (hG : G.PosDef) {σSq : ℝ} (hσ : 0 < σSq) (y x : Fin N → ℝ) :
    TauCeti.Probability.multivariateGaussianPDFReal (WithLp.toLp 2 (G.mulVec x)) (σSq • G)
        (WithLp.toLp 2 y) =
      TauCeti.Probability.multivariateGaussianPDFReal 0 (σSq • G) (WithLp.toLp 2 y) *
        Real.exp (ungerboeckMetric G y x / σSq) := by
  have hGsym : G.IsSymm := hG.isHermitian.isSymm
  have hGunit : IsUnit G.det := hG.det_pos.ne'.isUnit
  have : Invertible σSq := invertibleOfNonzero hσ.ne'
  have hinv : (σSq • G)⁻¹ = σSq⁻¹ • G⁻¹ := by
    rw [Matrix.inv_smul G σSq hGunit, invOf_eq_inv]
  have hGinv_mul : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G hGunit
  have hmul_Ginv : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G hGunit
  let z : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 y
  let m : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (G.mulVec x)
  have hm_lin : (σSq • G)⁻¹.toEuclideanLin m = WithLp.toLp 2 (σSq⁻¹ • x) := by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, hinv, m]
    rw [Matrix.smul_mulVec, Matrix.mulVec_mulVec, hGinv_mul, Matrix.one_mulVec]
  have hzm : inner ℝ z ((σSq • G)⁻¹.toEuclideanLin m) = σSq⁻¹ * (x ⬝ᵥ y) := by
    rw [hm_lin, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simp [z, dotProduct_comm]
  have hmm : inner ℝ m ((σSq • G)⁻¹.toEuclideanLin m) = σSq⁻¹ * (x ⬝ᵥ G.mulVec x) := by
    rw [hm_lin, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simp [m]
  have hmz : inner ℝ m ((σSq • G)⁻¹.toEuclideanLin z) = σSq⁻¹ * (x ⬝ᵥ y) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, hinv, Matrix.smul_mulVec,
      WithLp.ofLp_toLp, m, z, smul_dotProduct, smul_eq_mul]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hGsym.eq, Matrix.mulVec_mulVec,
      hmul_Ginv, Matrix.one_mulVec, dotProduct_comm]
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  rw [sub_zero]
  conv_rhs => rw [mul_assoc, ← Real.exp_add]
  congr 1; congr 1
  change -inner ℝ (z - m) ((σSq • G)⁻¹.toEuclideanLin (z - m)) / 2 =
    -inner ℝ z ((σSq • G)⁻¹.toEuclideanLin z) / 2 + ungerboeckMetric G y x / σSq
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hzm, hmz, hmm,
    ungerboeckMetric_apply]
  ring

/-- Exact Bayesian APP factorization: for a positive-definite channel matrix `G` and noise
variance `σSq > 0`, the joint prior-likelihood product `p(x) * p(y | x)` factors into the
`x`-independent positive reference density `p(y | 0)` times the Ungerboeck SPDA factor-graph
product `∏ i, O_i(x_i) * T_i(x_i) * ∏_{j < i} I_{i,j}(x_i, x_j)`. -/
theorem prior_mul_multivariateGaussianPDFReal_eq {N : ℕ} {G : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.PosDef) {σSq : ℝ} (hσ : 0 < σSq) (y : Fin N → ℝ) (O : Fin N → ℝ → ℝ)
    (x : Fin N → ℝ) :
    (∏ i : Fin N, O i (x i)) *
        TauCeti.Probability.multivariateGaussianPDFReal (WithLp.toLp 2 (G.mulVec x))
          (σSq • G) (WithLp.toLp 2 y) =
      TauCeti.Probability.multivariateGaussianPDFReal 0 (σSq • G) (WithLp.toLp 2 y) *
        ∏ i : Fin N, (O i (x i) * spdaNodeLikelihood G σSq y i (x i) *
          ∏ j ∈ Finset.Iio i, spdaInterferenceFactor G σSq i j (x i) (x j)) := by
  rw [multivariateGaussianPDFReal_eq_mul_exp_ungerboeckMetric hG hσ y x,
    ungerboeck_app_factorization hG.isHermitian.isSymm hσ.ne' y O x]
  ring

/-- Every variable node in the `L_E`-tap truncated SPDA factor graph has degree at most
`2 * L_E`. -/
theorem card_spdaNeighbors_le (N L_E : ℕ) (i : Fin N) :
    (spdaNeighbors N L_E i).card ≤ 2 * L_E := by
  let f : Fin N → ℤ := fun j ↦ (i : ℤ) - (j : ℤ)
  let s : Finset ℤ := (Finset.Icc (-(L_E : ℤ)) (L_E : ℤ)).erase 0
  have hmaps : Set.MapsTo f (spdaNeighbors N L_E i) s := by
    intro j hj
    simp only [Finset.mem_coe, mem_spdaNeighbors_iff] at hj
    simp only [s, f, Finset.mem_coe, Finset.mem_erase, Finset.mem_Icc]
    exact ⟨fun h0 ↦ hj.1 (Fin.ext (by omega)), by omega, by omega⟩
  have hinj : Set.InjOn f (spdaNeighbors N L_E i) := fun j₁ _ j₂ _ heq ↦
    Fin.ext (by dsimp [f] at heq; omega)
  have hcard_le := Finset.card_le_card_of_injOn f hmaps hinj
  have h0mem : (0 : ℤ) ∈ Finset.Icc (-(L_E : ℤ)) (L_E : ℤ) := by simp
  have hs : s.card = 2 * L_E := by
    simp only [s, Finset.card_erase_of_mem h0mem, Int.card_Icc]; omega
  omega

/-- When `O_i(x_i) ≠ 0`, the SPDA extrinsic output cancels `O_i(x_i)` and equals
`T_i(x_i) * ∏_{j ∈ nbrs(i)} q_{i,j}(x_i)`. -/
theorem spdaExtrinsic_spdaQ {N α : Type*} (nbrs : N → Finset N)
    (O T : N → α → ℝ) (q : N → N → α → ℝ) {i : N} {xi : α} (hO : O i xi ≠ 0) :
    spdaExtrinsic (spdaQ nbrs O T q) O i xi = T i xi * ∏ j ∈ nbrs i, q i j xi := by
  rw [spdaExtrinsic_apply, spdaQ_apply]; field_simp

/-- When `j ∈ nbrs i` and `q_{i,j}(x_i) ≠ 0`, the SPDA variable-to-factor message `p_{i,j}(x_i)`
equals the cavity product excluding `q_{i,j}(x_i)`. -/
theorem spdaVarToFactor_spdaQ {N α : Type*} [DecidableEq N] (nbrs : N → Finset N)
    (O T : N → α → ℝ) (q : N → N → α → ℝ) {i j : N} {xi : α}
    (hj : j ∈ nbrs i) (hq : q i j xi ≠ 0) :
    spdaVarToFactor (spdaQ nbrs O T q) q i j xi =
      O i xi * T i xi * ∏ k ∈ (nbrs i).erase j, q i k xi := by
  rw [spdaVarToFactor_apply, spdaQ_apply, ← Finset.mul_prod_erase (nbrs i) (fun k ↦ q i k xi) hj]
  field_simp

/-- Symbol likelihood factors `T_i(x_i)` are strictly positive everywhere. -/
theorem spdaNodeLikelihood_pos {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) (σSq : ℝ)
    (y : Fin N → ℝ) (i : Fin N) (xi : ℝ) :
    0 < spdaNodeLikelihood G σSq y i xi := by
  rw [spdaNodeLikelihood_apply]; exact Real.exp_pos _

/-- Pairwise interference factors `I_{i,j}(x_i, x_j)` are strictly positive everywhere. -/
theorem spdaInterferenceFactor_pos {N : ℕ} (G : Matrix (Fin N) (Fin N) ℝ) (σSq : ℝ)
    (i j : Fin N) (xi xj : ℝ) :
    0 < spdaInterferenceFactor G σSq i j xi xj := by
  rw [spdaInterferenceFactor_apply]; exact Real.exp_pos _

/-- Strict positivity of SPDA accumulated APP messages `Q_i(x_i)` from positive incoming factors. -/
theorem spdaQ_pos {N α : Type*} (nbrs : N → Finset N)
    {O T : N → α → ℝ} {q : N → N → α → ℝ} {i : N} {xi : α}
    (hO : 0 < O i xi) (hT : 0 < T i xi) (hq : ∀ j ∈ nbrs i, 0 < q i j xi) :
    0 < spdaQ nbrs O T q i xi := by
  rw [spdaQ_apply]; exact mul_pos (mul_pos hO hT) (Finset.prod_pos hq)

/-- Strict positivity of SPDA extrinsic messages `o_i(x_i)`. -/
theorem spdaExtrinsic_pos {N α : Type*} {Q O : N → α → ℝ} {i : N} {xi : α}
    (hQ : 0 < Q i xi) (hO : 0 < O i xi) :
    0 < spdaExtrinsic Q O i xi := by
  rw [spdaExtrinsic_apply]; exact div_pos hQ hO

/-- Strict positivity of SPDA variable-to-factor messages `p_{i,j}(x_i)`. -/
theorem spdaVarToFactor_pos {N α : Type*} {Q : N → α → ℝ} {q : N → N → α → ℝ}
    {i j : N} {xi : α} (hQ : 0 < Q i xi) (hq : 0 < q i j xi) :
    0 < spdaVarToFactor Q q i j xi := by
  rw [spdaVarToFactor_apply]; exact div_pos hQ hq

/-- Strict positivity of SPDA factor-to-variable messages `q_{i,j}(x_i)` on a nonempty alphabet. -/
theorem spdaFactorToVar_pos {N α : Type*} [Fintype α] [Nonempty α]
    {I : N → N → α → α → ℝ} {p : N → N → α → ℝ} {i j : N} {xi : α}
    (hI : ∀ xj : α, 0 < I i j xi xj) (hp : ∀ xj : α, 0 < p j i xj) :
    0 < spdaFactorToVar I p i j xi := by
  rw [spdaFactorToVar_apply]
  exact Finset.sum_pos (fun xj _ ↦ mul_pos (hI xj) (hp xj)) Finset.univ_nonempty

/-! ### DL-SPDA Modified Factor Graph and Message-Updating Identities -/

/-- With unit edge weights `ς = 1`, the DL-SPDA weighted factor-to-variable update reduces to the
standard SPDA factor-to-variable update. -/
@[simp]
theorem dlspdaWeightedFactorToVar_ones {N α : Type*} [Fintype α]
    (I : N → N → α → α → ℝ) (p : N → N → α → ℝ) :
    dlspdaWeightedFactorToVar I (fun _ _ ↦ 1) p = spdaFactorToVar I p := by
  ext i j xi; simp [dlspdaWeightedFactorToVar_apply, spdaFactorToVar_apply]

/-- Parameter absorption: multiplicative edge weights `ς_{j,i}` merge into the interference factor
`I_{i,j}(x_i, x_j) * ς_{j,i}` without extra online factor evaluations. -/
theorem dlspdaWeightedFactorToVar_eq_spdaFactorToVar {N α : Type*} [Fintype α]
    (I : N → N → α → α → ℝ) (ς : N → N → ℝ) (p : N → N → α → ℝ) :
    dlspdaWeightedFactorToVar I ς p =
      spdaFactorToVar (fun i j xi xj ↦ I i j xi xj * ς j i) p := by
  ext i j xi; simp [dlspdaWeightedFactorToVar_apply, spdaFactorToVar_apply]

/-- DL-SPDA APP factorization in terms of `O_i`, `T_i`, the neural message `v_i`, and the
prior-free variable-to-NN message `u_i = dlspdaVarToNN nbrs q i`. -/
theorem dlspdaQ_eq_mul_dlspdaVarToNN {N α : Type*} (nbrs : N → Finset N)
    (O T v : N → α → ℝ) (q : N → N → α → ℝ) (i : N) (xi : α) :
    dlspdaQ nbrs O T v q i xi = O i xi * T i xi * v i xi * dlspdaVarToNN nbrs q i xi := by
  rw [dlspdaQ_apply, dlspdaVarToNN_apply]

/-- Comparison between DL-SPDA and SPDA APP messages: `dlspdaQ` scales `spdaQ` by `v_i(x_i)`. -/
theorem dlspdaQ_eq_spdaQ_mul {N α : Type*} (nbrs : N → Finset N)
    (O T v : N → α → ℝ) (q : N → N → α → ℝ) (i : N) (xi : α) :
    dlspdaQ nbrs O T v q i xi = spdaQ nbrs O T q i xi * v i xi := by
  rw [dlspdaQ_apply, spdaQ_apply]; ring

/-- Dividing out nonzero decoder prior `O_i(x_i)` and channel likelihood `T_i(x_i)` from `spdaQ`
yields the prior-free DL-SPDA VN-to-NN message `dlspdaVarToNN`. -/
theorem dlspdaVarToNN_eq_spdaQ_div {N α : Type*} (nbrs : N → Finset N)
    (O T : N → α → ℝ) (q : N → N → α → ℝ) {i : N} {xi : α}
    (hO : O i xi ≠ 0) (hT : T i xi ≠ 0) :
    dlspdaVarToNN nbrs q i xi = spdaQ nbrs O T q i xi / (O i xi * T i xi) := by
  rw [dlspdaVarToNN_apply, spdaQ_apply]; field_simp

/-- When `O_i(x_i) ≠ 0`, the extrinsic output of DL-SPDA is `T_i(x_i) * v_i(x_i) * u_i(x_i)`,
independent of the decoder prior `O_i(x_i)`. -/
theorem spdaExtrinsic_dlspdaQ {N α : Type*} (nbrs : N → Finset N)
    (O T v : N → α → ℝ) (q : N → N → α → ℝ) {i : N} {xi : α} (hO : O i xi ≠ 0) :
    spdaExtrinsic (dlspdaQ nbrs O T v q) O i xi =
      T i xi * v i xi * dlspdaVarToNN nbrs q i xi := by
  rw [spdaExtrinsic_apply, dlspdaQ_eq_mul_dlspdaVarToNN]; field_simp

/-- Cavity identity for the variable-to-factor message `p_{i,j}(x_i)` inside `dlspdaIterStep`. -/
theorem spdaVarToFactor_dlspdaQ {N α : Type*} [DecidableEq N] (nbrs : N → Finset N)
    (O T : N → α → ℝ) (st : DLSPDAState N α) {i j : N} {xi : α}
    (hj : j ∈ nbrs i) (hq : st.q i j xi ≠ 0) :
    spdaVarToFactor (dlspdaQ nbrs O T st.v st.q) st.q i j xi =
      O i xi * T i xi * st.v i xi * ∏ k ∈ (nbrs i).erase j, st.q i k xi := by
  rw [spdaVarToFactor_apply, dlspdaQ_apply,
    ← Finset.mul_prod_erase (nbrs i) (fun k ↦ st.q i k xi) hj]
  field_simp

/-- Multi-iteration execution of DL-SPDA running `m` rounds of `dlspdaIterStep` from `st₀`. -/
noncomputable def dlspdaRun {N α : Type*} [Fintype α]
    (nbrs : N → Finset N) (O T : N → α → ℝ) (I : N → N → α → α → ℝ) (ς : N → N → ℝ)
    (Φ : (N → α → ℝ) → (N → α → ℝ)) (m : ℕ) (st₀ : DLSPDAState N α) : DLSPDAState N α :=
  (dlspdaIterStep nbrs O T I ς Φ)^[m] st₀

theorem dlspdaRun_def {N α : Type*} [Fintype α]
    (nbrs : N → Finset N) (O T : N → α → ℝ) (I : N → N → α → α → ℝ) (ς : N → N → ℝ)
    (Φ : (N → α → ℝ) → (N → α → ℝ)) (m : ℕ) (st₀ : DLSPDAState N α) :
    dlspdaRun nbrs O T I ς Φ m st₀ = (dlspdaIterStep nbrs O T I ς Φ)^[m] st₀ := by
  rfl

@[simp]
theorem dlspdaRun_zero {N α : Type*} [Fintype α]
    (nbrs : N → Finset N) (O T : N → α → ℝ) (I : N → N → α → α → ℝ) (ς : N → N → ℝ)
    (Φ : (N → α → ℝ) → (N → α → ℝ)) (st₀ : DLSPDAState N α) :
    dlspdaRun nbrs O T I ς Φ 0 st₀ = st₀ := by
  rfl

@[simp]
theorem dlspdaRun_succ {N α : Type*} [Fintype α]
    (nbrs : N → Finset N) (O T : N → α → ℝ) (I : N → N → α → α → ℝ) (ς : N → N → ℝ)
    (Φ : (N → α → ℝ) → (N → α → ℝ)) (m : ℕ) (st₀ : DLSPDAState N α) :
    dlspdaRun nbrs O T I ς Φ (m + 1) st₀ =
      dlspdaIterStep nbrs O T I ς Φ (dlspdaRun nbrs O T I ς Φ m st₀) := by
  exact Function.iterate_succ_apply' (dlspdaIterStep nbrs O T I ς Φ) m st₀

/-! ### Simplified 2-Conv + 1-Dense CNN and Discounted Cross-Entropy Multi-Loss -/

/-- Output length `⌈N / stride⌉ = (N + stride - 1) / stride` of a strided zero-padded 1D
convolutional layer. -/
def convOutDim (N stride : ℕ) : ℕ :=
  (N + stride - 1) / stride

theorem convOutDim_def (N stride : ℕ) :
    convOutDim N stride = (N + stride - 1) / stride := by
  rfl

/-- For positive `stride`, `N ≤ convOutDim N stride * stride`. -/
theorem le_convOutDim_mul {N stride : ℕ} (hs : 0 < stride) :
    N ≤ convOutDim N stride * stride := by
  rw [convOutDim_def, Nat.mul_comm]
  have hdiv := Nat.div_add_mod (N + stride - 1) stride
  have hmod := Nat.mod_lt (N + stride - 1) hs
  omega

/-- Ceiling lower bound `(N : ℝ) / stride ≤ convOutDim N stride` for positive `stride`. -/
theorem div_le_convOutDim {N stride : ℕ} (hs : 0 < stride) :
    (N : ℝ) / (stride : ℝ) ≤ (convOutDim N stride : ℝ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hs)]
  exact_mod_cast le_convOutDim_mul hs

@[simp]
theorem convOutDim_250_5 : convOutDim 250 5 = 50 := by norm_num [convOutDim_def]

@[simp]
theorem convOutDim_50_1 : convOutDim 50 1 = 50 := by norm_num [convOutDim_def]

/-- Multi-channel strided right-zero-padded 1D convolutional layer mapping an input feature map
`x : Fin fn_in → Fin N → ℝ` to `Fin fn_out → Fin (convOutDim N stride) → ℝ` via
`NeuralNetwork.Conv1DLayer`. -/
def conv1dLayer {fn_in fn_out fl N : ℕ}
    (L : NeuralNetwork.Conv1DLayer fn_in fn_out fl) (stride : ℕ)
    (x : Fin fn_in → Fin N → ℝ) :
    Fin fn_out → Fin (convOutDim N stride) → ℝ :=
  fun c t ↦ L.bias c + ∑ k : Fin fl, ∑ ch : Fin fn_in,
    L.kernel c k ch *
      if h : t.1 * stride + k.1 < N then x ch ⟨t.1 * stride + k.1, h⟩ else 0

theorem conv1dLayer_def {fn_in fn_out fl N : ℕ}
    (L : NeuralNetwork.Conv1DLayer fn_in fn_out fl) (stride : ℕ)
    (x : Fin fn_in → Fin N → ℝ) :
    conv1dLayer L stride x =
      fun c t ↦ L.bias c + ∑ k : Fin fl, ∑ ch : Fin fn_in,
        L.kernel c k ch *
          if h : t.1 * stride + k.1 < N then x ch ⟨t.1 * stride + k.1, h⟩ else 0 := by
  rfl

@[simp]
theorem conv1dLayer_apply {fn_in fn_out fl N : ℕ}
    (L : NeuralNetwork.Conv1DLayer fn_in fn_out fl) (stride : ℕ)
    (x : Fin fn_in → Fin N → ℝ) (c : Fin fn_out) (t : Fin (convOutDim N stride)) :
    conv1dLayer L stride x c t =
      L.bias c + ∑ k : Fin fl, ∑ ch : Fin fn_in,
        L.kernel c k ch *
          if h : t.1 * stride + k.1 < N then x ch ⟨t.1 * stride + k.1, h⟩ else 0 := by
  rfl

/-- Simplified 2-convolutional + 1-dense CNN function node `Φ` without max-pooling, applying two
strided zero-padded 1D convolutional layers followed by a dense `NeuralNetwork.AffineLayer` with
negative ReLU activation `-NeuralNetwork.relu`. -/
def dlspdaCNN {N fn₁ fl₁ fn₂ fl₂ : ℕ}
    (L₁ : NeuralNetwork.Conv1DLayer 1 fn₁ fl₁) (fs₁ : ℕ)
    (L₂ : NeuralNetwork.Conv1DLayer fn₁ fn₂ fl₂) (fs₂ : ℕ)
    (D : NeuralNetwork.AffineLayer (fn₂ * convOutDim (convOutDim N fs₁) fs₂) N)
    (u : Fin N → ℝ) : Fin N → ℝ :=
  let h₁ := conv1dLayer L₁ fs₁ (fun _ i ↦ u i)
  let h₂ := conv1dLayer L₂ fs₂ h₁
  let flat : Fin (fn₂ * convOutDim (convOutDim N fs₁) fs₂) → ℝ :=
    fun idx ↦ h₂ (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
  fun i ↦ -NeuralNetwork.relu (D.eval flat i)

theorem dlspdaCNN_def {N fn₁ fl₁ fn₂ fl₂ : ℕ}
    (L₁ : NeuralNetwork.Conv1DLayer 1 fn₁ fl₁) (fs₁ : ℕ)
    (L₂ : NeuralNetwork.Conv1DLayer fn₁ fn₂ fl₂) (fs₂ : ℕ)
    (D : NeuralNetwork.AffineLayer (fn₂ * convOutDim (convOutDim N fs₁) fs₂) N)
    (u : Fin N → ℝ) :
    dlspdaCNN L₁ fs₁ L₂ fs₂ D u =
      let h₁ := conv1dLayer L₁ fs₁ (fun _ i ↦ u i)
      let h₂ := conv1dLayer L₂ fs₂ h₁
      let flat : Fin (fn₂ * convOutDim (convOutDim N fs₁) fs₂) → ℝ :=
        fun idx ↦ h₂ (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
      fun i ↦ -NeuralNetwork.relu (D.eval flat i) := by
  rfl

@[simp]
theorem dlspdaCNN_apply {N fn₁ fl₁ fn₂ fl₂ : ℕ}
    (L₁ : NeuralNetwork.Conv1DLayer 1 fn₁ fl₁) (fs₁ : ℕ)
    (L₂ : NeuralNetwork.Conv1DLayer fn₁ fn₂ fl₂) (fs₂ : ℕ)
    (D : NeuralNetwork.AffineLayer (fn₂ * convOutDim (convOutDim N fs₁) fs₂) N)
    (u : Fin N → ℝ) (i : Fin N) :
    dlspdaCNN L₁ fs₁ L₂ fs₂ D u i =
      -NeuralNetwork.relu (D.eval
        (fun idx ↦ conv1dLayer L₂ fs₂ (conv1dLayer L₁ fs₁ (fun _ j ↦ u j))
          (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2) i) := by
  rfl

/-- Every output entry of `dlspdaCNN` is nonpositive due to `-NeuralNetwork.relu`. -/
theorem dlspdaCNN_nonpos {N fn₁ fl₁ fn₂ fl₂ : ℕ}
    (L₁ : NeuralNetwork.Conv1DLayer 1 fn₁ fl₁) (fs₁ : ℕ)
    (L₂ : NeuralNetwork.Conv1DLayer fn₁ fn₂ fl₂) (fs₂ : ℕ)
    (D : NeuralNetwork.AffineLayer (fn₂ * convOutDim (convOutDim N fs₁) fs₂) N)
    (u : Fin N → ℝ) (i : Fin N) :
    dlspdaCNN L₁ fs₁ L₂ fs₂ D u i ≤ 0 := by
  rw [dlspdaCNN_apply]; exact neg_nonpos.mpr (NeuralNetwork.relu_nonneg _)

/-- Exact output range of `dlspdaCNN`: `w : Fin N → ℝ` is realized at `u` iff `∀ i, w i ≤ 0`. -/
theorem dlspdaCNN_range_iff {N fn₁ fl₁ fn₂ fl₂ : ℕ} (fs₁ fs₂ : ℕ) (u w : Fin N → ℝ) :
    (∃ (L₁ : NeuralNetwork.Conv1DLayer 1 fn₁ fl₁)
        (L₂ : NeuralNetwork.Conv1DLayer fn₁ fn₂ fl₂)
        (D : NeuralNetwork.AffineLayer (fn₂ * convOutDim (convOutDim N fs₁) fs₂) N),
      dlspdaCNN L₁ fs₁ L₂ fs₂ D u = w) ↔ ∀ i : Fin N, w i ≤ 0 := by
  refine ⟨fun ⟨L₁, L₂, D, h⟩ i ↦ h ▸ dlspdaCNN_nonpos L₁ fs₁ L₂ fs₂ D u i, fun hw ↦ ?_⟩
  refine ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, fun i ↦ -w i⟩, ?_⟩
  ext i
  simp only [dlspdaCNN_apply, NeuralNetwork.AffineLayer.eval_apply, zero_mulVec, Pi.zero_apply,
    zero_add]
  rw [NeuralNetwork.relu_eq_self_of_nonneg (neg_nonneg.mpr (hw i)), neg_neg]

/-- Binary cross-entropy loss between ground-truth labels `D` and estimated log-likelihood ratios
`Dhat` on a block of length `N`. -/
noncomputable def binaryCrossEntropy {N : ℕ} (D Dhat : Fin N → ℝ) : ℝ :=
  -(1 / (N : ℝ)) * ∑ i : Fin N,
    (D i * Real.log (1 / (1 + Real.exp (-Dhat i))) +
      (1 - D i) * Real.log (1 - 1 / (1 + Real.exp (-Dhat i))))

theorem binaryCrossEntropy_def {N : ℕ} (D Dhat : Fin N → ℝ) :
    binaryCrossEntropy D Dhat =
      -(1 / (N : ℝ)) * ∑ i : Fin N,
        (D i * Real.log (1 / (1 + Real.exp (-Dhat i))) +
          (1 - D i) * Real.log (1 - 1 / (1 + Real.exp (-Dhat i)))) := by
  rfl

/-- Numerically stable softplus reformulation of `binaryCrossEntropy`. -/
theorem binaryCrossEntropy_eq_softplus {N : ℕ} (D Dhat : Fin N → ℝ) :
    binaryCrossEntropy D Dhat =
      (1 / (N : ℝ)) * ∑ i : Fin N, (Real.log (1 + Real.exp (-Dhat i)) + (1 - D i) * Dhat i) := by
  rw [binaryCrossEntropy_def]
  have hterm : ∀ i : Fin N,
      D i * Real.log (1 / (1 + Real.exp (-Dhat i))) +
          (1 - D i) * Real.log (1 - 1 / (1 + Real.exp (-Dhat i))) =
        -(Real.log (1 + Real.exp (-Dhat i)) + (1 - D i) * Dhat i) := by
    intro i
    have hden_ne : 1 + Real.exp (-Dhat i) ≠ 0 := by positivity
    have hexp_ne : Real.exp (-Dhat i) ≠ 0 := (Real.exp_pos _).ne'
    have h1 : Real.log (1 / (1 + Real.exp (-Dhat i))) = -Real.log (1 + Real.exp (-Dhat i)) := by
      rw [one_div, Real.log_inv]
    have hsub : 1 - 1 / (1 + Real.exp (-Dhat i)) =
        Real.exp (-Dhat i) / (1 + Real.exp (-Dhat i)) := by field_simp; ring
    rw [h1, hsub, Real.log_div hexp_ne hden_ne, Real.log_exp]
    ring
  simp_rw [hterm, Finset.sum_neg_distrib]
  ring

/-- Strict positivity of `binaryCrossEntropy` for `0 < N` and binary labels `D i ∈ {0, 1}`. -/
theorem binaryCrossEntropy_pos {N : ℕ} (hN : 0 < N) {D : Fin N → ℝ}
    (hD : ∀ i : Fin N, D i = 0 ∨ D i = 1) (Dhat : Fin N → ℝ) :
    0 < binaryCrossEntropy D Dhat := by
  rw [binaryCrossEntropy_eq_softplus]
  refine mul_pos (by positivity)
    (Finset.sum_pos (fun i _ ↦ ?_) ⟨⟨0, hN⟩, Finset.mem_univ _⟩)
  rcases hD i with h0 | h1
  · rw [h0]
    have hmul : (1 + Real.exp (-Dhat i)) * Real.exp (Dhat i) = 1 + Real.exp (Dhat i) := by
      rw [add_mul, one_mul, ← Real.exp_add]; simp [add_comm]
    have hlog : Real.log (1 + Real.exp (-Dhat i)) + (1 - 0) * Dhat i =
        Real.log (1 + Real.exp (Dhat i)) := by
      calc Real.log (1 + Real.exp (-Dhat i)) + (1 - 0) * Dhat i
          = Real.log (1 + Real.exp (-Dhat i)) + Real.log (Real.exp (Dhat i)) := by
            rw [sub_zero, one_mul, Real.log_exp]
        _ = Real.log ((1 + Real.exp (-Dhat i)) * Real.exp (Dhat i)) :=
            (Real.log_mul (by positivity) (by positivity)).symm
        _ = Real.log (1 + Real.exp (Dhat i)) := by rw [hmul]
    rw [hlog]
    exact Real.log_pos (by linarith [Real.exp_pos (Dhat i)])
  · rw [h1, sub_self, zero_mul, add_zero]
    exact Real.log_pos (by linarith [Real.exp_pos (-Dhat i)])

/-- Discounted multi-iteration cross-entropy training loss
`∑_{m = 0}^{mmax - 1} γ^{mmax - 1 - m} F_ce(D, Dhat_m)`. -/
noncomputable def dlspdaMultiLoss {mmax N : ℕ} (γ : ℝ) (D : Fin N → ℝ)
    (Dhat : Fin mmax → Fin N → ℝ) : ℝ :=
  ∑ m : Fin mmax, γ ^ (mmax - 1 - m.1) * binaryCrossEntropy D (Dhat m)

theorem dlspdaMultiLoss_def {mmax N : ℕ} (γ : ℝ) (D : Fin N → ℝ)
    (Dhat : Fin mmax → Fin N → ℝ) :
    dlspdaMultiLoss γ D Dhat =
      ∑ m : Fin mmax, γ ^ (mmax - 1 - m.1) * binaryCrossEntropy D (Dhat m) := by
  rfl

/-- Strict positivity of `dlspdaMultiLoss` for `0 < N`, `0 < mmax`, `0 < γ`, and binary labels. -/
theorem dlspdaMultiLoss_pos {mmax N : ℕ} (hN : 0 < N) (hm : 0 < mmax)
    {γ : ℝ} (hγ : 0 < γ) {D : Fin N → ℝ} (hD : ∀ i : Fin N, D i = 0 ∨ D i = 1)
    (Dhat : Fin mmax → Fin N → ℝ) :
    0 < dlspdaMultiLoss γ D Dhat := by
  rw [dlspdaMultiLoss_def]
  refine Finset.sum_pos (fun m _ ↦ ?_) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  exact mul_pos (pow_pos hγ _) (binaryCrossEntropy_pos hN hD (Dhat m))

/-! ### Compatible Training, Consistent Gaussian LLRs, and ten Brink's EXIT `J`-Function -/

/-- Consistent Gaussian extrinsic LLR distribution `N(xi * σE² / 2, σE²)` conditioned on
transmitted symbol `xi`. -/
noncomputable def consistentGaussianLLR (xi : ℝ) (σE : ℝ≥0) : Measure ℝ :=
  gaussianReal (xi * (σE : ℝ) ^ 2 / 2) (σE ^ 2)

theorem consistentGaussianLLR_def (xi : ℝ) (σE : ℝ≥0) :
    consistentGaussianLLR xi σE = gaussianReal (xi * (σE : ℝ) ^ 2 / 2) (σE ^ 2) := by
  rfl

/-- Mean `xi * σE² / 2` and variance `σE²` of `consistentGaussianLLR xi σE`. -/
theorem mean_and_variance_consistentGaussianLLR (xi : ℝ) (σE : ℝ≥0) :
    (∫ z, z ∂consistentGaussianLLR xi σE) = xi * (σE : ℝ) ^ 2 / 2 ∧
      Var[fun z ↦ z; consistentGaussianLLR xi σE] = (σE : ℝ) ^ 2 := by
  rw [consistentGaussianLLR_def]
  exact ⟨integral_id_gaussianReal, by simp⟩

/-- Fundamental consistency identity of ten Brink's Gaussian LLR model: for `0 < σE`, the
log-density ratio `log(p(z | +1) / p(z | -1))` between `N(+σE² / 2, σE²)` and `N(-σE² / 2, σE²)`
equals `z` identically at every `z : ℝ`. -/
theorem consistentGaussianLLR_log_pdf_ratio {σE : ℝ≥0} (hσ : 0 < σE) (z : ℝ) :
    Real.log (gaussianPDFReal ((σE : ℝ) ^ 2 / 2) (σE ^ 2) z /
        gaussianPDFReal (-((σE : ℝ) ^ 2 / 2)) (σE ^ 2) z) = z := by
  have hs_pos : (0 : ℝ) < (σE : ℝ) ^ 2 := by
    have hpos : (0 : ℝ) < (σE : ℝ) := hσ
    positivity
  have hv_coe : ((σE ^ 2 : ℝ≥0) : ℝ) = (σE : ℝ) ^ 2 := NNReal.coe_pow σE 2
  have hc_ne : (√(2 * Real.pi * ↑(σE ^ 2)))⁻¹ ≠ 0 := by rw [hv_coe]; positivity
  rw [gaussianPDFReal_def, gaussianPDFReal_def]
  dsimp only
  rw [mul_div_mul_left _ _ hc_ne, ← Real.exp_sub, Real.log_exp, hv_coe]
  have hs_ne : (σE : ℝ) ^ 2 ≠ 0 := hs_pos.ne'
  field_simp; ring

/-- ten Brink's EXIT `J`-function mapping standard deviation `σE` of a consistent Gaussian LLR
channel `N(± σE² / 2, σE²)` to `1 - E_{Z ~ N(σE² / 2, σE²)}[log_2(1 + exp(-Z))]`. -/
noncomputable def exitJFunction (σE : ℝ≥0) : ℝ :=
  1 - ∫ z, Real.logb 2 (1 + Real.exp (-z)) ∂gaussianReal ((σE : ℝ) ^ 2 / 2) (σE ^ 2)

theorem exitJFunction_def (σE : ℝ≥0) :
    exitJFunction σE =
      1 - ∫ z, Real.logb 2 (1 + Real.exp (-z)) ∂gaussianReal ((σE : ℝ) ^ 2 / 2) (σE ^ 2) := by
  rfl

private lemma integrable_log_one_add_exp_neg_gaussianReal (μ : ℝ) (v : ℝ≥0) :
    Integrable (fun z : ℝ ↦ Real.log (1 + Real.exp (-z))) (gaussianReal μ v) := by
  have hexp : Integrable (fun z : ℝ ↦ Real.exp ((-1 : ℝ) * z)) (gaussianReal μ v) :=
    integrable_exp_mul_gaussianReal (-1)
  have hmeas : Continuous (fun z : ℝ ↦ Real.log (1 + Real.exp (-z))) :=
    Continuous.log (by fun_prop) (fun _ ↦ by positivity)
  refine hexp.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith [Real.exp_pos (-z)]))]
  calc
    Real.log (1 + Real.exp (-z)) ≤ Real.log (Real.exp (Real.exp (-z))) :=
      Real.log_le_log (by positivity) (by linarith [Real.add_one_le_exp (Real.exp (-z))])
    _ = Real.exp ((-1 : ℝ) * z) := by rw [Real.log_exp]; ring_nf

/-- Integrability of `z ↦ log_2(1 + exp(-z))` with respect to any Gaussian measure on `ℝ`. -/
theorem integrable_logb_one_add_exp_neg_gaussianReal (μ : ℝ) (v : ℝ≥0) :
    Integrable (fun z : ℝ ↦ Real.logb 2 (1 + Real.exp (-z))) (gaussianReal μ v) := by
  have h := (integrable_log_one_add_exp_neg_gaussianReal μ v).div_const (Real.log 2)
  simpa [Real.logb] using h

/-- At zero variance (`σE = 0`), the EXIT `J`-function vanishes (`J(0) = 0`). -/
@[simp]
theorem exitJFunction_zero : exitJFunction 0 = 0 := by
  rw [exitJFunction_def]
  have h0 : ((0 : ℝ≥0) : ℝ) ^ 2 / 2 = 0 := by norm_num
  have hv0 : (0 : ℝ≥0) ^ 2 = 0 := by norm_num
  rw [h0, hv0, gaussianReal_zero_var, integral_dirac]
  norm_num [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]

/-- Strict upper bound `exitJFunction σE < 1` for every `σE : ℝ≥0`. -/
theorem exitJFunction_lt_one (σE : ℝ≥0) : exitJFunction σE < 1 := by
  rw [exitJFunction_def, sub_lt_self_iff]
  let f : ℝ → ℝ := fun z ↦ Real.logb 2 (1 + Real.exp (-z))
  have hf_pos : ∀ z : ℝ, 0 < f z := fun z ↦
    div_pos (Real.log_pos (by linarith [Real.exp_pos (-z)])) (Real.log_pos (by norm_num))
  have hsupp : Function.support f = Set.univ := Set.eq_univ_of_forall fun z ↦ (hf_pos z).ne'
  change 0 < ∫ z, f z ∂gaussianReal ((σE : ℝ) ^ 2 / 2) (σE ^ 2)
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg (fun z ↦ (hf_pos z).le)
    (integrable_logb_one_add_exp_neg_gaussianReal _ _), hsupp, measure_univ]
  exact zero_lt_one

private lemma log_one_add_exp_neg_le_upper (z : ℝ) :
    Real.log (1 + Real.exp (-z)) ≤
      Real.log 2 + (Real.exp ((-1 : ℝ) * z) - 1) / 2 := by
  have hu_pos : 0 < (1 + Real.exp (-z)) / 2 := by positivity
  have hsplit : 1 + Real.exp (-z) = 2 * ((1 + Real.exp (-z)) / 2) := by ring
  have hlog : Real.log (1 + Real.exp (-z)) =
      Real.log 2 + Real.log ((1 + Real.exp (-z)) / 2) := by
    conv_lhs => rw [hsplit]
    exact Real.log_mul (by norm_num) hu_pos.ne'
  have hgibbs := Real.log_le_sub_one_of_pos hu_pos
  have hexp : Real.exp (-z) = Real.exp ((-1 : ℝ) * z) := by ring_nf
  linarith

private lemma integral_upper_eq_log_two (σE : ℝ≥0) :
    Integrable (fun z : ℝ ↦ Real.log 2 + (Real.exp ((-1 : ℝ) * z) - 1) / 2)
        (gaussianReal ((σE : ℝ) ^ 2 / 2) (σE ^ 2)) ∧
      (∫ z : ℝ, (Real.log 2 + (Real.exp ((-1 : ℝ) * z) - 1) / 2)
        ∂gaussianReal ((σE : ℝ) ^ 2 / 2) (σE ^ 2)) = Real.log 2 := by
  let μ := gaussianReal ((σE : ℝ) ^ 2 / 2) (σE ^ 2)
  have hexp : Integrable (fun z : ℝ ↦ Real.exp ((-1 : ℝ) * z)) μ :=
    integrable_exp_mul_gaussianReal (-1)
  have hsub : Integrable (fun z : ℝ ↦ Real.exp ((-1 : ℝ) * z) - 1) μ :=
    hexp.sub (integrable_const 1)
  have hdiv : Integrable (fun z : ℝ ↦ (Real.exp ((-1 : ℝ) * z) - 1) / 2) μ := hsub.div_const 2
  refine ⟨(integrable_const (Real.log 2)).add hdiv, ?_⟩
  have hmgf := congr_fun
    (mgf_fun_id_gaussianReal (μ := (σE : ℝ) ^ 2 / 2) (v := σE ^ 2)) (-1)
  simp only [mgf] at hmgf
  have hexp_int : (∫ z : ℝ, Real.exp ((-1 : ℝ) * z) ∂μ) = 1 := by
    rw [hmgf, NNReal.coe_pow]
    have hexp0 : (σE : ℝ) ^ 2 / 2 * (-1) + (σE : ℝ) ^ 2 * (-1) ^ 2 / 2 = 0 := by ring
    rw [hexp0, Real.exp_zero]
  rw [integral_add (integrable_const _) hdiv, integral_div,
    integral_sub hexp (integrable_const 1), integral_const, integral_const, probReal_univ,
    hexp_int]
  simp only [smul_eq_mul, one_mul, mul_one]
  ring

/-- Nonnegativity `0 ≤ exitJFunction σE` for every `σE : ℝ≥0`. -/
theorem exitJFunction_nonneg (σE : ℝ≥0) : 0 ≤ exitJFunction σE := by
  rw [exitJFunction_def, sub_nonneg]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases integral_upper_eq_log_two σE with ⟨hint_rhs, hrhs_eq⟩
  have hle := integral_mono (integrable_log_one_add_exp_neg_gaussianReal _ _)
    hint_rhs log_one_add_exp_neg_le_upper
  simp only [Real.logb, integral_div]
  rw [div_le_one hlog2_pos]
  linarith

/-- Strict positivity `0 < exitJFunction σE` for every `0 < σE`. -/
theorem exitJFunction_pos {σE : ℝ≥0} (hσ : 0 < σE) : 0 < exitJFunction σE := by
  rw [exitJFunction_def, sub_pos]
  let μ := gaussianReal ((σE : ℝ) ^ 2 / 2) (σE ^ 2)
  have hnull : NullSingletonClass μ := nullSingletonClass_gaussianReal (pow_ne_zero 2 hσ.ne')
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases integral_upper_eq_log_two σE with ⟨hint_rhs, hrhs_eq⟩
  have hint_lhs := integrable_log_one_add_exp_neg_gaussianReal ((σE : ℝ) ^ 2 / 2) (σE ^ 2)
  let g : ℝ → ℝ := fun z ↦
    (Real.log 2 + (Real.exp ((-1 : ℝ) * z) - 1) / 2) - Real.log (1 + Real.exp (-z))
  have hg_pos : ∀ z : ℝ, z ≠ 0 → 0 < g z := by
    intro z hz; dsimp [g]; rw [sub_pos]
    have hu_pos : 0 < (1 + Real.exp (-z)) / 2 := by positivity
    have hu_ne : (1 + Real.exp (-z)) / 2 ≠ 1 := fun heq ↦ hz <| by
      have h1 : Real.exp (-z) = 1 := by linarith
      have h2 := congrArg Real.log h1
      simp only [Real.log_exp, Real.log_one, neg_eq_zero] at h2
      exact h2
    have hsplit : 1 + Real.exp (-z) = 2 * ((1 + Real.exp (-z)) / 2) := by ring
    have hlog : Real.log (1 + Real.exp (-z)) =
        Real.log 2 + Real.log ((1 + Real.exp (-z)) / 2) := by
      conv_lhs => rw [hsplit]
      exact Real.log_mul (by norm_num) hu_pos.ne'
    have hstrict := Real.log_lt_sub_one_of_pos hu_pos hu_ne
    have hexp : Real.exp (-z) = Real.exp ((-1 : ℝ) * z) := by ring_nf
    linarith
  have hg_int_pos : 0 < ∫ z : ℝ, g z ∂μ := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg
      (fun z ↦ sub_nonneg.mpr (log_one_add_exp_neg_le_upper z)) (hint_rhs.sub hint_lhs)]
    have hsub_supp : ({0} : Set ℝ)ᶜ ⊆ Function.support g := fun z hz ↦ (hg_pos z hz).ne'
    have hmeas_compl : μ ({0} : Set ℝ)ᶜ = 1 := by
      rw [measure_compl (measurableSet_singleton 0) (measure_ne_top μ {0}),
        measure_singleton, measure_univ, tsub_zero]
    exact lt_of_lt_of_le zero_lt_one (hmeas_compl ▸ measure_mono hsub_supp)
  have hsub_eq := integral_sub hint_rhs hint_lhs
  change (∫ z : ℝ, g z ∂μ) = _ at hsub_eq
  simp only [Real.logb, integral_div]
  rw [div_lt_one hlog2_pos]
  linarith

private lemma gaussianReal_consistent_eq_map (σE : ℝ≥0) :
    gaussianReal ((σE : ℝ) ^ 2 / 2) (σE ^ 2) =
      (gaussianReal 0 1).map (fun w : ℝ ↦ (σE : ℝ) * w + (σE : ℝ) ^ 2 / 2) := by
  have hmap : (fun w : ℝ ↦ (σE : ℝ) * w + (σE : ℝ) ^ 2 / 2) =
      (fun x : ℝ ↦ x + (σE : ℝ) ^ 2 / 2) ∘ (fun w : ℝ ↦ (σE : ℝ) * w) := rfl
  rw [hmap, ← Measure.map_map (by fun_prop) (by fun_prop),
    gaussianReal_map_const_mul, gaussianReal_map_add_const, mul_zero, zero_add]
  congr 1; ext; simp

private lemma exitJFunction_eq_integral_std (σE : ℝ≥0) :
    exitJFunction σE = 1 - ∫ w : ℝ,
      Real.logb 2 (1 + Real.exp (-((σE : ℝ) ^ 2 / 2 + (σE : ℝ) * w))) ∂gaussianReal 0 1 := by
  have hc : Continuous fun z : ℝ ↦ Real.logb 2 (1 + Real.exp (-z)) :=
    (Continuous.log (by fun_prop) fun _ ↦ by positivity).div_const _
  rw [exitJFunction_def, gaussianReal_consistent_eq_map σE,
    integral_map (by fun_prop) hc.aestronglyMeasurable]
  congr 2; ext w; rw [add_comm ((σE : ℝ) * w)]

private lemma log_one_add_exp_neg_quad_le (σ w : ℝ) :
    0 ≤ Real.log (1 + Real.exp (-(σ ^ 2 / 2 + σ * w))) ∧
      Real.log (1 + Real.exp (-(σ ^ 2 / 2 + σ * w))) ≤ Real.log 2 + w ^ 2 / 2 := by
  refine ⟨Real.log_nonneg (by linarith [Real.exp_pos (-(σ ^ 2 / 2 + σ * w))]), ?_⟩
  have h1 : 1 ≤ Real.exp (w ^ 2 / 2) := Real.one_le_exp (by positivity)
  have h2 : Real.exp (-(σ ^ 2 / 2 + σ * w)) ≤ Real.exp (w ^ 2 / 2) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (σ + w)])
  calc Real.log (1 + Real.exp (-(σ ^ 2 / 2 + σ * w)))
      ≤ Real.log (2 * Real.exp (w ^ 2 / 2)) := Real.log_le_log (by positivity) (by linarith)
    _ = Real.log 2 + w ^ 2 / 2 := by
        rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]

private lemma norm_logb_one_add_exp_neg_quad_le (σ w : ℝ) :
    ‖Real.logb 2 (1 + Real.exp (-(σ ^ 2 / 2 + σ * w)))‖ ≤
      (Real.log 2 + w ^ 2 / 2) / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases log_one_add_exp_neg_quad_le σ w with ⟨h0, hle⟩
  simp only [Real.logb]
  rw [Real.norm_of_nonneg (div_nonneg h0 hlog2.le)]
  exact div_le_div_of_nonneg_right hle hlog2.le

private lemma integrable_log_two_add_sq_half :
    Integrable (fun w : ℝ ↦ Real.log 2 + w ^ 2 / 2) (gaussianReal 0 1) :=
  (integrable_const (Real.log 2)).add (((memLp_id_gaussianReal 2).integrable_sq).div_const 2)

/-- Continuity of ten Brink's EXIT `J`-function `exitJFunction : ℝ≥0 → ℝ`. -/
theorem exitJFunction_continuous : Continuous exitJFunction := by
  rw [show exitJFunction = fun σE : ℝ≥0 ↦ 1 - ∫ w : ℝ,
      Real.logb 2 (1 + Real.exp (-((σE : ℝ) ^ 2 / 2 + (σE : ℝ) * w)))
        ∂gaussianReal 0 1 from funext exitJFunction_eq_integral_std]
  refine continuous_const.sub (MeasureTheory.continuous_of_dominated
    (fun _ ↦ (Continuous.div_const
      (Continuous.log (by fun_prop) fun _ ↦ by positivity) _).aestronglyMeasurable)
    (fun σE ↦ Filter.Eventually.of_forall fun w ↦ norm_logb_one_add_exp_neg_quad_le (σE : ℝ) w)
    (integrable_log_two_add_sq_half.div_const _) (Filter.Eventually.of_forall fun _ ↦
      Continuous.div_const (Continuous.log (by fun_prop) fun _ ↦ by positivity) _))

/-- Asymptotic saturation `J(σE) → 1` as `σE → ∞`. -/
theorem tendsto_exitJFunction_atTop :
    Filter.Tendsto exitJFunction Filter.atTop (nhds 1) := by
  rw [show exitJFunction = fun σE : ℝ≥0 ↦ 1 - ∫ w : ℝ,
      Real.logb 2 (1 + Real.exp (-((σE : ℝ) ^ 2 / 2 + (σE : ℝ) * w)))
        ∂gaussianReal 0 1 from funext exitJFunction_eq_integral_std]
  have hInt : Filter.Tendsto (fun σE : ℝ≥0 ↦
      ∫ w : ℝ, Real.logb 2 (1 + Real.exp (-((σE : ℝ) ^ 2 / 2 + (σE : ℝ) * w)))
        ∂gaussianReal 0 1) Filter.atTop (nhds 0) := by
    rw [show nhds (0 : ℝ) = nhds (∫ _ : ℝ, (0 : ℝ) ∂gaussianReal 0 1) by simp]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (ι := ℝ≥0)
      (l := Filter.atTop) (fun w : ℝ ↦ (Real.log 2 + w ^ 2 / 2) / Real.log 2)
      (Filter.Eventually.of_forall fun _ ↦ (Continuous.div_const
        (Continuous.log (by fun_prop) fun _ ↦ by positivity) _).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun σE ↦ Filter.Eventually.of_forall fun w ↦
        norm_logb_one_add_exp_neg_quad_le (σE : ℝ) w)
      (integrable_log_two_add_sq_half.div_const _) (Filter.Eventually.of_forall fun w ↦ ?_)
    have hcoe : Filter.Tendsto (fun σE : ℝ≥0 ↦ (σE : ℝ)) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨⟨max b 0, le_max_right _ _⟩, fun _ hx ↦
        (le_max_left b 0).trans hx⟩
    have hquad : Filter.Tendsto (fun σE : ℝ≥0 ↦ (σE : ℝ) ^ 2 / 2 + (σE : ℝ) * w)
        Filter.atTop Filter.atTop := by
      rw [show (fun σE : ℝ≥0 ↦ (σE : ℝ) ^ 2 / 2 + (σE : ℝ) * w) =
          fun σE : ℝ≥0 ↦ (σE : ℝ) * ((σE : ℝ) / 2 + w) by ext σE; ring]
      exact hcoe.atTop_mul_atTop₀
        ((Filter.Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2) hcoe).atTop_add
          tendsto_const_nhds)
    have hlog : Filter.Tendsto
        (fun σE : ℝ≥0 ↦ Real.logb 2 (1 + Real.exp (-((σE : ℝ) ^ 2 / 2 + (σE : ℝ) * w))))
        Filter.atTop (nhds (Real.logb 2 1)) := by
      simp only [Real.logb]
      refine ((Real.continuousAt_log one_ne_zero).tendsto.comp ?_).div_const _
      simpa using tendsto_const_nhds.add
        (Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp hquad))
    rwa [Real.logb_one] at hlog
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hInt

private noncomputable def exitKernel (t w : ℝ) : ℝ := (1 + Real.exp (t ^ 2 / 2 + t * w))⁻¹

private noncomputable def exitKernelDeriv (t w : ℝ) : ℝ :=
  -t * Real.exp (t ^ 2 / 2 + t * w) * (exitKernel t w) ^ 2

private lemma exitKernel_pos (t w : ℝ) : 0 < exitKernel t w := by rw [exitKernel]; positivity

private lemma exitKernel_le_one (t w : ℝ) : exitKernel t w ≤ 1 := by
  rw [exitKernel]; exact inv_le_one_of_one_le₀ (by linarith [Real.exp_pos (t ^ 2 / 2 + t * w)])

private lemma continuous_exitKernel (t : ℝ) : Continuous (exitKernel t) :=
  Continuous.inv₀ (by fun_prop) fun _ ↦ by positivity

private lemma continuous_exitKernelDeriv (t : ℝ) : Continuous (exitKernelDeriv t) :=
  (continuous_const.mul (by fun_prop)).mul ((continuous_exitKernel t).pow 2)

private lemma hasDerivAt_log_one_add_exp_neg_quad (t w : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.log (1 + Real.exp (-(s ^ 2 / 2 + s * w))))
      (-(t + w) * exitKernel t w) t := by
  have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
    simpa using (hasDerivAt_pow 2 t).div_const 2
  have hmul : HasDerivAt (fun s : ℝ ↦ s * w) w t := by simpa using (hasDerivAt_id t).mul_const w
  convert ((hsq.fun_add hmul).fun_neg.exp.const_add (1 : ℝ)).log (by positivity) using 1
  rw [exitKernel, Real.exp_neg]
  have hpos : (0 : ℝ) < Real.exp (t ^ 2 / 2 + t * w) := Real.exp_pos _
  field_simp; ring

private lemma hasDerivAt_exitKernel (t w : ℝ) :
    HasDerivAt (exitKernel t) (exitKernelDeriv t w) w := by
  have hmul : HasDerivAt (fun x : ℝ ↦ t * x) t w := by simpa using (hasDerivAt_id w).const_mul t
  have hlin : HasDerivAt (fun x : ℝ ↦ t ^ 2 / 2 + t * x) t w := hmul.const_add (t ^ 2 / 2)
  rw [show exitKernel t = fun x ↦ (1 + Real.exp (t ^ 2 / 2 + t * x))⁻¹ from rfl]
  convert (hlin.exp.const_add (1 : ℝ)).fun_inv (by positivity) using 1
  rw [exitKernelDeriv, exitKernel]; field_simp

private lemma t_mul_exitKernel_add_deriv (t w : ℝ) :
    t * exitKernel t w + exitKernelDeriv t w = t * (exitKernel t w) ^ 2 := by
  rw [exitKernelDeriv, exitKernel]
  have hpos : 1 + Real.exp (t ^ 2 / 2 + t * w) ≠ 0 := by positivity
  field_simp; ring

private lemma abs_exitKernelDeriv_le (t w : ℝ) : |exitKernelDeriv t w| ≤ |t| := by
  rw [exitKernelDeriv, exitKernel]
  have he : 0 < Real.exp (t ^ 2 / 2 + t * w) := Real.exp_pos _
  have h1 : Real.exp (t ^ 2 / 2 + t * w) / (1 + Real.exp (t ^ 2 / 2 + t * w)) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith)
  have h2 : (1 + Real.exp (t ^ 2 / 2 + t * w))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hnn : 0 ≤ (Real.exp (t ^ 2 / 2 + t * w) / (1 + Real.exp (t ^ 2 / 2 + t * w))) *
      (1 + Real.exp (t ^ 2 / 2 + t * w))⁻¹ := by positivity
  rw [show -t * Real.exp (t ^ 2 / 2 + t * w) * ((1 + Real.exp (t ^ 2 / 2 + t * w))⁻¹) ^ 2 =
      (-t) * ((Real.exp (t ^ 2 / 2 + t * w) / (1 + Real.exp (t ^ 2 / 2 + t * w))) *
        (1 + Real.exp (t ^ 2 / 2 + t * w))⁻¹) by ring,
    abs_mul, abs_neg, abs_of_nonneg hnn]
  exact mul_le_of_le_one_right (abs_nonneg t) ((mul_le_of_le_one_left (by positivity) h1).trans h2)

private lemma integrable_gaussianPDFReal_mul_of_integrable {f : ℝ → ℝ}
    (hf : Integrable f (gaussianReal 0 1)) :
    Integrable (fun w : ℝ ↦ gaussianPDFReal 0 1 w * f w) volume := by
  let pNN : ℝ → ℝ≥0 := fun w ↦ (gaussianPDFReal 0 1 w).toNNReal
  have hp_meas : Measurable pNN := (measurable_gaussianPDFReal 0 1).real_toNNReal
  have hmeas_eq : gaussianReal 0 1 = volume.withDensity (fun w ↦ (pNN w : ENNReal)) := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
    exact congrArg volume.withDensity (funext fun w ↦ by
      rw [gaussianPDF_def]; dsimp only
      rw [← Real.coe_toNNReal _ (gaussianPDFReal_nonneg 0 1 w), ENNReal.ofReal_coe_nnreal])
  rw [hmeas_eq, integrable_withDensity_iff_integrable_smul hp_meas] at hf
  refine hf.congr (Filter.Eventually.of_forall fun w ↦ ?_)
  simp [pNN, NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (gaussianPDFReal_nonneg 0 1 w)]

private lemma gaussianPDFReal_zero_one_eq :
    gaussianPDFReal 0 1 = fun x : ℝ ↦ (√(2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) := by
  ext x; rw [gaussianPDFReal_def]; simp [neg_div]

private lemma tendsto_gaussianPDFReal_zero_one_atTop :
    Filter.Tendsto (gaussianPDFReal 0 1) Filter.atTop (nhds 0) := by
  rw [gaussianPDFReal_zero_one_eq]
  have hsq : Filter.Tendsto (fun x : ℝ ↦ x ^ 2 / 2) Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2)
      (by simpa [sq] using (Filter.tendsto_id (α := ℝ)).atTop_mul_atTop₀ Filter.tendsto_id)
  simpa using tendsto_const_nhds.mul (Real.tendsto_exp_neg_atTop_nhds_zero.comp hsq)

private lemma hasDerivAt_gaussianPDFReal_zero_one (w : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-w * gaussianPDFReal 0 1 w) w := by
  rw [gaussianPDFReal_zero_one_eq]
  have hsq : HasDerivAt (fun x : ℝ ↦ -(x ^ 2 / 2)) (-w) w := by
    convert ((hasDerivAt_pow 2 w).div_const 2).neg using 1; ring
  convert (hsq.exp).const_mul (√(2 * Real.pi))⁻¹ using 1; ring

private lemma integrable_id_mul_exitKernel (t : ℝ) :
    Integrable (fun w : ℝ ↦ w * exitKernel t w) (gaussianReal 0 1) := by
  refine ((memLp_id_gaussianReal 1).integrable le_rfl).abs.mono'
    (continuous_id.mul (continuous_exitKernel t)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun w ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exitKernel_pos t w)]
  exact mul_le_of_le_one_right (abs_nonneg w) (exitKernel_le_one t w)

private lemma integrable_exitKernelDeriv (t : ℝ) :
    Integrable (exitKernelDeriv t) (gaussianReal 0 1) :=
  (integrable_const |t|).mono' (continuous_exitKernelDeriv t).aestronglyMeasurable
    (Filter.Eventually.of_forall fun w ↦ by
      simpa [Real.norm_eq_abs] using abs_exitKernelDeriv_le t w)

private lemma gaussian_ibp_exitKernel (t : ℝ) :
    (∫ w : ℝ, w * exitKernel t w ∂gaussianReal 0 1) =
      ∫ w : ℝ, exitKernelDeriv t w ∂gaussianReal 0 1 := by
  have hibp : ∀ R : ℝ, (∫ w in (-R)..R, gaussianPDFReal 0 1 w * exitKernelDeriv t w) =
      gaussianPDFReal 0 1 R * exitKernel t R - gaussianPDFReal 0 1 (-R) * exitKernel t (-R) +
        ∫ w in (-R)..R, gaussianPDFReal 0 1 w * (w * exitKernel t w) := fun R ↦ by
    have hu' : IntervalIntegrable (fun w : ℝ ↦ -w * gaussianPDFReal 0 1 w) volume (-R) R :=
      (continuous_neg.mul (by fun_prop : Continuous (gaussianPDFReal 0 1))).intervalIntegrable _ _
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun w _ ↦ hasDerivAt_gaussianPDFReal_zero_one w) (fun w _ ↦ hasDerivAt_exitKernel t w)
      hu' ((continuous_exitKernelDeriv t).intervalIntegrable (-R) R)
    have hneg : -(∫ x in (-R)..R, -x * gaussianPDFReal 0 1 x * exitKernel t x) =
        ∫ w in (-R)..R, gaussianPDFReal 0 1 w * (w * exitKernel t w) := by
      rw [← intervalIntegral.integral_neg]; congr 1; ext w; ring
    rw [h, sub_eq_add_neg, hneg]
  have hlim_bd : ∀ sgn : ℝ → ℝ, (∀ R, sgn R = R ∨ sgn R = -R) → Filter.Tendsto
      (fun R : ℝ ↦ gaussianPDFReal 0 1 (sgn R) * exitKernel t (sgn R)) Filter.atTop (nhds 0) := by
    intro sgn hsgn
    refine squeeze_zero_norm (fun R ↦ ?_) tendsto_gaussianPDFReal_zero_one_atTop
    have hpdf : gaussianPDFReal 0 1 (sgn R) = gaussianPDFReal 0 1 R := by
      rcases hsgn R with h | h <;> rw [h]; simp [gaussianPDFReal_def]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _),
      abs_of_pos (exitKernel_pos t _), hpdf]
    exact mul_le_of_le_one_right (gaussianPDFReal_nonneg 0 1 R) (exitKernel_le_one t _)
  have heq_vol := tendsto_nhds_unique
    ((MeasureTheory.intervalIntegral_tendsto_integral
      (integrable_gaussianPDFReal_mul_of_integrable (integrable_exitKernelDeriv t))
      Filter.tendsto_neg_atTop_atBot Filter.tendsto_id).congr fun R ↦ hibp R)
    (by
      simpa using ((hlim_bd id fun _ ↦ Or.inl rfl).sub (hlim_bd Neg.neg fun _ ↦ Or.inr rfl)).add
        (MeasureTheory.intervalIntegral_tendsto_integral
          (integrable_gaussianPDFReal_mul_of_integrable (integrable_id_mul_exitKernel t))
          Filter.tendsto_neg_atTop_atBot Filter.tendsto_id))
  rw [integral_gaussianReal_eq_integral_smul (μ := 0) (v := 1) one_ne_zero,
    integral_gaussianReal_eq_integral_smul (μ := 0) (v := 1) one_ne_zero]
  simpa [smul_eq_mul] using heq_vol.symm

private lemma integral_exitKernel_neg_deriv_lt_zero {t : ℝ} (ht : 0 < t) :
    (∫ w : ℝ, -(t + w) * exitKernel t w ∂gaussianReal 0 1) < 0 := by
  have hint_t : Integrable (fun w : ℝ ↦ t * exitKernel t w) (gaussianReal 0 1) :=
    (integrable_const |t|).mono'
      (continuous_const.mul (continuous_exitKernel t)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exitKernel_pos t w)]
        exact mul_le_of_le_one_right (abs_nonneg t) (exitKernel_le_one t w))
  have hsum : (∫ w : ℝ, -(t + w) * exitKernel t w ∂gaussianReal 0 1) =
      - ∫ w : ℝ, t * (exitKernel t w) ^ 2 ∂gaussianReal 0 1 := by
    rw [show (fun w : ℝ ↦ -(t + w) * exitKernel t w) =
          fun w : ℝ ↦ -(t * exitKernel t w + w * exitKernel t w) by ext w; ring,
      integral_neg, integral_add hint_t (integrable_id_mul_exitKernel t),
      gaussian_ibp_exitKernel t, ← integral_add hint_t (integrable_exitKernelDeriv t)]
    exact congrArg Neg.neg (MeasureTheory.integral_congr_ae
      (Filter.Eventually.of_forall fun w ↦ t_mul_exitKernel_add_deriv t w))
  rw [hsum, neg_lt_zero]
  have hint_sq : Integrable (fun w : ℝ ↦ t * (exitKernel t w) ^ 2) (gaussianReal 0 1) :=
    (integrable_const t).mono'
      (continuous_const.mul ((continuous_exitKernel t).pow 2)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos ht, abs_of_pos (pow_pos (exitKernel_pos t w) 2)]
        exact mul_le_of_le_one_right ht.le
          (pow_le_one₀ (exitKernel_pos t w).le (exitKernel_le_one t w)))
  have hsupp : Function.support (fun w : ℝ ↦ t * (exitKernel t w) ^ 2) = Set.univ :=
    Set.eq_univ_of_forall fun w ↦ (mul_pos ht (pow_pos (exitKernel_pos t w) 2)).ne'
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg
      (fun w ↦ (mul_pos ht (pow_pos (exitKernel_pos t w) 2)).le) hint_sq, hsupp, measure_univ]
  exact zero_lt_one

/-- Strict monotonicity of ten Brink's EXIT `J`-function on `ℝ≥0`. -/
theorem exitJFunction_strictMono : StrictMono exitJFunction := by
  intro σ₁ σ₂ hσ
  set a : ℝ := (σ₁ : ℝ); set b : ℝ := (σ₂ : ℝ)
  have ha0 : 0 ≤ a := σ₁.coe_nonneg
  have hab : a < b := hσ
  rw [exitJFunction_eq_integral_std σ₁, exitJFunction_eq_integral_std σ₂, sub_lt_sub_iff_left]
  simp only [Real.logb, integral_div]
  rw [div_lt_div_iff_of_pos_right (Real.log_pos (by norm_num))]
  let g : ℝ → ℝ → ℝ := fun s w ↦ Real.log (1 + Real.exp (-(s ^ 2 / 2 + s * w)))
  have hg_int : ∀ s : ℝ, Integrable (g s) (gaussianReal 0 1) := fun s ↦
    integrable_log_two_add_sq_half.mono'
      (Continuous.log (by fun_prop) fun _ ↦ by positivity).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w ↦ by
        rw [Real.norm_of_nonneg (log_one_add_exp_neg_quad_le s w).1]
        exact (log_one_add_exp_neg_quad_le s w).2)
  rw [← sub_lt_zero, ← integral_sub (hg_int b) (hg_int a)]
  have hftc : ∀ w : ℝ, g b w - g a w = ∫ t in Set.Ioc a b, -(t + w) * exitKernel t w := fun w ↦ by
    have hcont : Continuous (fun t : ℝ ↦ -(t + w) * exitKernel t w) :=
      (by fun_prop : Continuous fun t : ℝ ↦ -(t + w)).mul
        (Continuous.inv₀ (by fun_prop) fun _ ↦ by positivity)
    rw [← intervalIntegral.integral_of_le hab.le]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasDerivAt_log_one_add_exp_neg_quad t w) (hcont.intervalIntegrable a b)).symm
  simp_rw [hftc]
  let F : ℝ → ℝ → ℝ := fun t w ↦ -(t + w) * exitKernel t w
  let γ : Measure ℝ := gaussianReal 0 1
  have hF_bound : ∀ t w : ℝ, t ∈ Set.Icc a b → ‖F t w‖ ≤ b + |w| := fun t w ht ↦ by
    dsimp [F]; rw [abs_mul, abs_of_pos (exitKernel_pos t w)]
    have habs_t : |t| ≤ b := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
    refine (mul_le_of_le_one_right (abs_nonneg _) (exitKernel_le_one t w)).trans ?_
    rw [abs_neg]; linarith [habs_t, abs_add_le t w]
  have hF_int_w : ∀ t : ℝ, Integrable (F t) γ := fun t ↦
    ((integrable_const |t|).add ((memLp_id_gaussianReal 1).integrable le_rfl).abs).mono'
      ((by fun_prop : Continuous fun w : ℝ ↦ -(t + w)).mul
        (continuous_exitKernel t)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w ↦ by
        dsimp [F]; rw [abs_mul, abs_of_pos (exitKernel_pos t w)]
        refine (mul_le_of_le_one_right (abs_nonneg _) (exitKernel_le_one t w)).trans ?_
        rw [abs_neg]; exact abs_add_le t w)
  have hF_cont_norm : Continuous (fun t : ℝ ↦ ∫ w : ℝ, ‖F (max a (min b t)) w‖ ∂γ) :=
    MeasureTheory.continuous_of_dominated
      (fun t ↦ (hF_int_w (max a (min b t))).norm.aestronglyMeasurable)
      (fun t ↦ Filter.Eventually.of_forall fun w ↦ by
        rw [Real.norm_eq_abs, abs_norm]
        exact hF_bound (max a (min b t)) w ⟨le_max_left a _, max_le hab.le (min_le_left b t)⟩)
      ((integrable_const b).add ((memLp_id_gaussianReal 1).integrable le_rfl).abs)
      (Filter.Eventually.of_forall fun w ↦ by
        have hFcont : Continuous fun s : ℝ ↦ F s w :=
          (by fun_prop : Continuous fun s : ℝ ↦ -(s + w)).mul
            (Continuous.inv₀ (by fun_prop) fun _ ↦ by positivity)
        exact (hFcont.comp (continuous_const.max (continuous_const.min continuous_id))).norm)
  have hF_prod : Integrable (Function.uncurry F) ((volume.restrict (Set.Ioc a b)).prod γ) := by
    have hcont : Continuous (fun p : ℝ × ℝ ↦ F p.1 p.2) :=
      (by fun_prop : Continuous fun p : ℝ × ℝ ↦ -(p.1 + p.2)).mul
        (Continuous.inv₀ (by fun_prop) fun _ ↦ by positivity)
    change Integrable (fun p : ℝ × ℝ ↦ F p.1 p.2) _
    rw [MeasureTheory.integrable_prod_iff hcont.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall hF_int_w,
      (hF_cont_norm.integrableOn_Ioc (a := a) (b := b)).congr_fun (fun t ht ↦ ?_)
        measurableSet_Ioc⟩
    simp [min_eq_right ht.2, max_eq_right ht.1.le]
  rw [← MeasureTheory.integral_integral_swap hF_prod]
  have hneg_pos : 0 < ∫ t in Set.Ioc a b, -(∫ w : ℝ, F t w ∂γ) := by
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae]
    · have hsupp : Function.support (fun t : ℝ ↦ -(∫ w : ℝ, F t w ∂γ)) ∩ Set.Ioc a b =
          Set.Ioc a b := Set.inter_eq_right.mpr fun t ht ↦ (neg_pos.mpr
        (integral_exitKernel_neg_deriv_lt_zero (lt_of_le_of_lt ha0 ht.1))).ne'
      rw [hsupp, Real.volume_Ioc, ENNReal.ofReal_pos]; exact sub_pos.mpr hab
    · exact ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ neg_nonneg.mpr
        (integral_exitKernel_neg_deriv_lt_zero (lt_of_le_of_lt ha0 ht.1)).le
    · exact hF_prod.integral_prod_left.neg
  simpa [integral_neg] using hneg_pos

private lemma exitJFunction_mem_range_of_mem_Ico {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) :
    ∃ σE : ℝ≥0, exitJFunction σE = m := by
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp
    (tendsto_exitJFunction_atTop.eventually (isOpen_Ioi.mem_nhds hm1))
  have hivt := intermediate_value_Icc (show (0 : ℝ) ≤ (R : ℝ) from R.coe_nonneg)
    (exitJFunction_continuous.comp continuous_real_toNNReal).continuousOn
  have hm_mem : m ∈ Set.Icc (exitJFunction (0 : ℝ).toNNReal) (exitJFunction (R : ℝ).toNNReal) := by
    simp only [Real.toNNReal_zero, exitJFunction_zero, Real.toNNReal_coe]
    exact ⟨hm0, (hR R le_rfl).le⟩
  rcases hivt hm_mem with ⟨σ, -, hσ⟩
  exact ⟨σ.toNNReal, hσ⟩

/-- Inverse ten Brink EXIT `J`-function `J⁻¹ : ℝ → ℝ≥0` mapping mutual information `m ∈ [0, 1)`
to the unique Gaussian LLR standard deviation `σE` satisfying `exitJFunction σE = m` (and `0`
outside `[0, 1)`). -/
noncomputable def exitJInv (m : ℝ) : ℝ≥0 :=
  @dite ℝ≥0 (∃ σE : ℝ≥0, exitJFunction σE = m) (Classical.propDecidable _)
    Classical.choose fun _ ↦ 0

theorem exitJInv_def (m : ℝ) :
    exitJInv m = @dite ℝ≥0 (∃ σE : ℝ≥0, exitJFunction σE = m) (Classical.propDecidable _)
      Classical.choose fun _ ↦ 0 := by rfl

/-- Right-inverse identity `J(J⁻¹(m)) = m` for every mutual information `m ∈ [0, 1)`. -/
theorem exitJFunction_exitJInv {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) :
    exitJFunction (exitJInv m) = m := by
  have hex : ∃ σE : ℝ≥0, exitJFunction σE = m := exitJFunction_mem_range_of_mem_Ico hm0 hm1
  rw [exitJInv_def, dite_eq_left hex]
  exact Classical.choose_spec hex

/-- Left-inverse identity `J⁻¹(J(σE)) = σE` for every `σE : ℝ≥0`. -/
@[simp]
theorem exitJInv_exitJFunction (σE : ℝ≥0) : exitJInv (exitJFunction σE) = σE :=
  exitJFunction_strictMono.injective
    (exitJFunction_exitJInv (exitJFunction_nonneg σE) (exitJFunction_lt_one σE))

/-- At zero mutual information, `J⁻¹(0) = 0`. -/
@[simp]
theorem exitJInv_zero : exitJInv 0 = 0 := by rw [← exitJFunction_zero, exitJInv_exitJFunction]

/-- Strict monotonicity of `exitJInv` on `[0, 1)`. -/
theorem exitJInv_strictMonoOn : StrictMonoOn exitJInv (Set.Ico 0 1) := by
  intro m₁ hm₁ m₂ hm₂ hlt
  by_contra! hle
  have hmono := exitJFunction_strictMono.monotone hle
  rw [exitJFunction_exitJInv hm₁.1 hm₁.2, exitJFunction_exitJInv hm₂.1 hm₂.2] at hmono
  linarith

/-- Uniform discrete mutual-information grid `Ω = {0, 1 / (M - 1), ..., 1}` of size `M`. -/
noncomputable def miGrid (M : ℕ) : Finset ℝ :=
  (Finset.range M).image fun k : ℕ ↦ (k : ℝ) / ((M - 1 : ℕ) : ℝ)

theorem miGrid_def (M : ℕ) :
    miGrid M = (Finset.range M).image fun k : ℕ ↦ (k : ℝ) / ((M - 1 : ℕ) : ℝ) := by
  rfl

/-- For `2 ≤ M`, `miGrid M` contains `0` and `1`, lies in `[0, 1]`, and has cardinality `M`. -/
theorem miGrid_properties {M : ℕ} (hM : 2 ≤ M) :
    (0 : ℝ) ∈ miGrid M ∧ (1 : ℝ) ∈ miGrid M ∧
      (∀ ω ∈ miGrid M, 0 ≤ ω ∧ ω ≤ 1) ∧ (miGrid M).card = M := by
  have hM1_pos : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩
  · exact Finset.mem_image.mpr ⟨M - 1, Finset.mem_range.mpr (by omega), div_self hM1_pos.ne'⟩
  · rintro ω hω
    rcases Finset.mem_image.mp hω with ⟨k, hk, rfl⟩
    have hk_le : (k : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by have := Finset.mem_range.mp hk; omega : k ≤ M - 1)
    exact ⟨div_nonneg (Nat.cast_nonneg k) hM1_pos.le, (div_le_one hM1_pos).mpr hk_le⟩
  · rw [miGrid_def, Finset.card_image_of_injOn, Finset.card_range]
    intro k₁ _ k₂ _ heq
    have hmul := (div_eq_div_iff hM1_pos.ne' hM1_pos.ne').mp heq
    exact Nat.cast_injective (mul_right_cancel₀ hM1_pos.ne' hmul)

/-- Bundled LLR preprocessing combining channel LLR realization `Ψ i` and sampled decoder
extrinsic LLR realization `Υ i j` by coordinatewise addition without extra input neurons. -/
def bundleCompatibleLLR {B V N : ℕ} (Ψ : Fin B → Fin N → ℝ)
    (Υ : Fin B → Fin V → Fin N → ℝ) (i : Fin B) (j : Fin V) : Fin N → ℝ :=
  Ψ i + Υ i j

theorem bundleCompatibleLLR_def {B V N : ℕ} (Ψ : Fin B → Fin N → ℝ)
    (Υ : Fin B → Fin V → Fin N → ℝ) (i : Fin B) (j : Fin V) :
    bundleCompatibleLLR Ψ Υ i j = Ψ i + Υ i j := by
  rfl

@[simp]
theorem bundleCompatibleLLR_apply {B V N : ℕ} (Ψ : Fin B → Fin N → ℝ)
    (Υ : Fin B → Fin V → Fin N → ℝ) (i : Fin B) (j : Fin V) (n : Fin N) :
    bundleCompatibleLLR Ψ Υ i j n = Ψ i n + Υ i j n := by
  rfl

/-- With zero extrinsic LLRs (`Υ = 0`), bundled compatible training reduces to ML-only training. -/
@[simp]
theorem bundleCompatibleLLR_zero {B V N : ℕ} (Ψ : Fin B → Fin N → ℝ) (i : Fin B) (j : Fin V) :
    bundleCompatibleLLR Ψ 0 i j = Ψ i := by
  simp [bundleCompatibleLLR_def]

/-! ### Training Stability Criterion and Per-Iteration Computational Complexity -/

/-- Relative absolute change `ξ^a_cg = |(ξ^a_avg - ξ^{a-1}_avg) / ξ^{a-1}_avg|` of window-averaged
training loss across `5 × 10^3`-batch windows, with `ξ^0_cg = 0`. -/
noncomputable def avgLossRelChange (ξavg : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | a + 1 => |(ξavg (a + 1) - ξavg a) / ξavg a|

@[simp]
theorem avgLossRelChange_zero (ξavg : ℕ → ℝ) : avgLossRelChange ξavg 0 = 0 := by rfl

@[simp]
theorem avgLossRelChange_succ (ξavg : ℕ → ℝ) (a : ℕ) :
    avgLossRelChange ξavg (a + 1) = |(ξavg (a + 1) - ξavg a) / ξavg a| := by
  rfl

/-- Training stability criterion: `avgLossRelChange ξavg a' < 1 / 10` for all `a' > a`. -/
def IsStableTraining (ξavg : ℕ → ℝ) (a : ℕ) : Prop :=
  ∀ a' : ℕ, a < a' → avgLossRelChange ξavg a' < (1 / 10 : ℝ)

theorem isStableTraining_def (ξavg : ℕ → ℝ) (a : ℕ) :
    IsStableTraining ξavg a = ∀ a' : ℕ, a < a' → avgLossRelChange ξavg a' < (1 / 10 : ℝ) := by
  rfl

@[simp]
theorem isStableTraining_iff {ξavg : ℕ → ℝ} {a : ℕ} :
    IsStableTraining ξavg a ↔ ∀ a' : ℕ, a < a' → avgLossRelChange ξavg a' < (1 / 10 : ℝ) := by
  rfl

/-- Stability at window `a` persists to every `b ≥ a` and bounds positive window-loss steps within
`10%`. -/
theorem IsStableTraining.step_bounds {ξavg : ℕ → ℝ} {a b : ℕ}
    (hstab : IsStableTraining ξavg a) (hab : a ≤ b) (hpos : 0 < ξavg b) :
    IsStableTraining ξavg b ∧ |ξavg (b + 1) - ξavg b| < (1 / 10 : ℝ) * ξavg b := by
  refine ⟨fun a' hb' ↦ hstab a' (lt_of_le_of_lt hab hb'), ?_⟩
  have hstep := hstab (b + 1) (by omega)
  rwa [avgLossRelChange_succ, abs_div, abs_of_pos hpos, div_lt_iff₀ hpos] at hstep

/-- Per-pass real addition count `N * (15 * 2^{L_E} + 9)` of `L_E`-tap Log-MAP detection. -/
def logMapAdditions (N L_E : ℕ) : ℕ := N * (15 * 2 ^ L_E + 9)

theorem logMapAdditions_def (N L_E : ℕ) : logMapAdditions N L_E = N * (15 * 2 ^ L_E + 9) := by rfl

/-- Per-pass look-up table access count `N * (10 * 2^{L_E} - 4)` of `L_E`-tap Log-MAP detection. -/
def logMapLUT (N L_E : ℕ) : ℕ := N * (10 * 2 ^ L_E - 4)

theorem logMapLUT_def (N L_E : ℕ) : logMapLUT N L_E = N * (10 * 2 ^ L_E - 4) := by rfl

/-- Per-iteration addition count `N * (32 * L_E + 6)` of `L_E`-tap SPDA detection. -/
def spdaAdditions (N L_E : ℕ) : ℕ := N * (32 * L_E + 6)

theorem spdaAdditions_def (N L_E : ℕ) : spdaAdditions N L_E = N * (32 * L_E + 6) := by rfl

/-- Per-iteration look-up table access count `4 * N * L_E` of `L_E`-tap SPDA detection. -/
def spdaLUT (N L_E : ℕ) : ℕ := 4 * N * L_E

theorem spdaLUT_def (N L_E : ℕ) : spdaLUT N L_E = 4 * N * L_E := by rfl

/-- Extra per-iteration addition count of the DL-SPDA CNN function node and VN accumulation. -/
def dlspdaExtraAdditions (N fn₁ fl₁ fs₁ fn₂ fl₂ fs₂ : ℕ) : ℕ :=
  let d₁ := convOutDim N fs₁
  let d₂ := convOutDim d₁ fs₂
  2 * N + d₁ * (fl₁ * fn₁ + 1) + d₂ * (fl₂ * fn₁ * fn₂ + 1) + d₂ * fn₂ * N

theorem dlspdaExtraAdditions_def (N fn₁ fl₁ fs₁ fn₂ fl₂ fs₂ : ℕ) :
    dlspdaExtraAdditions N fn₁ fl₁ fs₁ fn₂ fl₂ fs₂ =
      let d₁ := convOutDim N fs₁
      let d₂ := convOutDim d₁ fs₂
      2 * N + d₁ * (fl₁ * fn₁ + 1) + d₂ * (fl₂ * fn₁ * fn₂ + 1) + d₂ * fn₂ * N := by
  rfl

/-- Extra per-iteration look-up table access count of the DL-SPDA CNN function node. -/
def dlspdaExtraLUT (N fn₁ fl₁ fs₁ fn₂ fl₂ fs₂ : ℕ) : ℕ :=
  let d₁ := convOutDim N fs₁
  let d₂ := convOutDim d₁ fs₂
  d₁ * fl₁ * fn₁ + d₂ * (fl₂ * fn₁ * fn₂ + 1) + d₂ * fn₂ * N

theorem dlspdaExtraLUT_def (N fn₁ fl₁ fs₁ fn₂ fl₂ fs₂ : ℕ) :
    dlspdaExtraLUT N fn₁ fl₁ fs₁ fn₂ fl₂ fs₂ =
      let d₁ := convOutDim N fs₁
      let d₂ := convOutDim d₁ fs₂
      d₁ * fl₁ * fn₁ + d₂ * (fl₂ * fn₁ * fn₂ + 1) + d₂ * fn₂ * N := by
  rfl

/-- Linear tap-scaling vs exponential tap-scaling: incrementing `L_E` adds `32 * N` and `4 * N`
to SPDA, versus `15 * N * 2^{L_E}` and `10 * N * 2^{L_E}` to Log-MAP. -/
theorem spda_linear_vs_logMap_exponential_step (N L_E : ℕ) :
    spdaAdditions N (L_E + 1) = spdaAdditions N L_E + 32 * N ∧
      spdaLUT N (L_E + 1) = spdaLUT N L_E + 4 * N ∧
      logMapAdditions N (L_E + 1) = logMapAdditions N L_E + 15 * N * 2 ^ L_E ∧
      logMapLUT N (L_E + 1) = logMapLUT N L_E + 10 * N * 2 ^ L_E := by
  refine ⟨by simp [spdaAdditions_def]; ring, by simp [spdaLUT_def]; ring,
    by simp [logMapAdditions_def, pow_succ]; ring, ?_⟩
  rw [logMapLUT_def, logMapLUT_def, pow_succ]
  have hpow : 1 ≤ 2 ^ L_E := Nat.one_le_pow L_E 2 (by norm_num)
  have h1 : 4 ≤ 10 * 2 ^ L_E := by omega
  have h2 : 4 ≤ 10 * (2 ^ L_E * 2) := by omega
  zify [h1, h2]
  ring

/-- For `N > 0` and `L_E ≥ 3`, single-iteration SPDA additions and LUT accesses are strictly
smaller than single-pass Log-MAP additions and LUT accesses. -/
theorem spda_lt_logMap_of_three_le {N L_E : ℕ} (hN : 0 < N) (hL : 3 ≤ L_E) :
    spdaAdditions N L_E < logMapAdditions N L_E ∧ spdaLUT N L_E < logMapLUT N L_E := by
  obtain ⟨k, rfl⟩ : ∃ k, L_E = k + 3 := ⟨L_E - 3, by omega⟩
  have hpow_ge : ∀ m : ℕ, 8 ≤ 2 ^ (m + 3) := fun m ↦
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (m + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hadd : 32 * (k + 3) + 6 < 15 * 2 ^ (k + 3) + 9 := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      have hk : k + 1 + 3 = (k + 3) + 1 := by omega
      have hp := hpow_ge k
      rw [hk, pow_succ]; omega
  have hlut : 4 * (k + 3) < 10 * 2 ^ (k + 3) - 4 := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      have hpow1 : 2 ^ (k + 1 + 3) = 2 * 2 ^ (k + 3) := by
        rw [show k + 1 + 3 = (k + 3) + 1 by omega, pow_succ]; ring
      have hp := hpow_ge k
      rw [hpow1]; omega
  refine ⟨?_, ?_⟩
  · rw [spdaAdditions_def, logMapAdditions_def]; exact Nat.mul_lt_mul_of_pos_left hadd hN
  · rw [spdaLUT_def, logMapLUT_def, show 4 * N * (k + 3) = N * (4 * (k + 3)) by ring]
    exact Nat.mul_lt_mul_of_pos_left hlut hN

/-- Exact operation-count comparison for 6-iteration `DL-SPDA(15, 3)` (`N = 250`, `L_E = 3`,
`mmax = 6`, `(fn₁, fl₁, fs₁) = (3, 8, 5)`, `(fn₂, fl₂, fs₂) = (1, 3, 1)`) against 6-tap Log-MAP
(`241,500 < 242,250` additions and `103,200 < 159,000` LUT accesses). -/
theorem dlspda_benchmark_complexity_comparison :
    6 * (spdaAdditions 250 3 + dlspdaExtraAdditions 250 3 8 5 1 3 1) = 241500 ∧
      6 * (spdaLUT 250 3 + dlspdaExtraLUT 250 3 8 5 1 3 1) = 103200 ∧
      logMapAdditions 250 6 = 242250 ∧
      logMapLUT 250 6 = 159000 ∧
      6 * (spdaAdditions 250 3 + dlspdaExtraAdditions 250 3 8 5 1 3 1) <
        logMapAdditions 250 6 ∧
      6 * (spdaLUT 250 3 + dlspdaExtraLUT 250 3 8 5 1 3 1) < logMapLUT 250 6 := by
  norm_num [spdaAdditions_def, spdaLUT_def, dlspdaExtraAdditions_def, dlspdaExtraLUT_def,
    logMapAdditions_def, logMapLUT_def, convOutDim_def]

end Papers.arxiv_2012_08084
