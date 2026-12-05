module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey Chinot, Matthias Löffler, Sara van
   de Geer, "On the robustness of minimum norm interpolators and regularized empirical risk
   minimizers", arXiv:2012.00807, https://arxiv.org/abs/2012.00807, DOI:
   https://doi.org/10.1214/22-aos2190. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.ENat.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2012_00807.Defs
public import Papers.arxiv_2012_00807.EuclideanRegressionDefs

import PaperLib.Probability.Concentration.GaussianQuadraticForm
import PaperLib.Probability.RandomMatrix.GaussianComparison
import PaperLib.Probability.RandomMatrix.GaussianSketchBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Papers.arxiv_2012_00807.DualityAndLowerBound
import Papers.arxiv_2012_00807.GaussianConcentration
import Papers.arxiv_2012_00807.GaussianMoments
import Papers.arxiv_2012_00807.GeneralTheory
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.L2

/-!
# Linear Model with Minimum Euclidean Norm Interpolation

Formalizes Section 3.4 (Theorem 3.7, , recovering Corollary 1 of
Chinot and Lerasle 2020) of Chinot, Löffler, and van de Geer (`arXiv:2012.00807`), proved directly
under standard Lean axioms via the general framework of Theorem 2.1 (`GeneralTheory.lean`) and
strong duality (`DualityAndLowerBound.lean`):

- Uniform dual-norm lower bound on the unit sphere `euclidean_dual_inf_lower_bound` using
  Gaussian quadratic-form lower tails (`GaussianQuadraticForm`), Chevet/Gordon operator-norm
  concentration (`GaussianSketchBounds`), and an `ε`-net on `S^{n-1}`.
- Theorem 3.7 (`euclideanRegression_interpolator_error_bound`): non-asymptotic prediction-error
  bound for minimum Euclidean norm interpolation under centered Gaussian design `N(0, S)`.

## Main declarations

- `Papers.arxiv_2012_00807.euclidean_dual_inf_lower_bound`.
- `Papers.arxiv_2012_00807.euclideanRegression_interpolator_error_bound`.

## Source correspondence

Corresponds to `L1Interpolation.tex` (`arXiv:2012.00807`),
Section 3.4 (`lines 595–619`): Theorem 3.7.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder NNReal Pointwise
open scoped RealInnerProductSpace

namespace Papers.arxiv_2012_00807

/-! ### 1. Step 4: Uniform Lower Bound on the Sphere for Weighted Gaussian Design -/

section DualInfEuclidean

private lemma predNorm_multivariateGaussian_zero_aux {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ)
    (h : EuclideanSpace ℝ (Fin p)) :
    predNorm (multivariateGaussian 0 S) h = ‖(CFC.sqrt S).toEuclideanLin h‖ := by
  rw [predNorm_def, predNormSq_def, integral_inner_sq_multivariateGaussian_zero S h,
    Real.sqrt_sq (norm_nonneg _)]

private lemma measurePreserving_cols_stdGaussianMatrix (p n : ℕ) :
    MeasurePreserving
      (fun Z : Matrix (Fin p) (Fin n) ℝ ↦ fun k : Fin n ↦ WithLp.toLp 2 fun j : Fin p ↦ Z j k)
      (TauCeti.Probability.stdGaussianMatrix p n)
      (Measure.pi fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin p))) := by
  have h1 := TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix p n
  let eProdSigma : Fin p × Fin n ≃ Σ _ : Fin n, Fin p :=
    (Equiv.prodComm (Fin p) (Fin n)).trans (Equiv.sigmaEquivProd (Fin n) (Fin p)).symm
  let eSwap : (Fin p × Fin n → ℝ) ≃ᵐ ((Σ _ : Fin n, Fin p) → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) eProdSigma
  have h2 : MeasurePreserving eSwap
      (Measure.pi fun _ : Fin p × Fin n ↦ gaussianReal 0 1)
      (Measure.pi fun _ : (Σ _ : Fin n, Fin p) ↦ gaussianReal 0 1) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ : (Σ _ : Fin n, Fin p) ↦ gaussianReal 0 1)
      eProdSigma
  have h3 := TauCeti.measurePreserving_piCurry
    (fun (_ : Fin n) (_ : Fin p) ↦ gaussianReal 0 1)
  have h4 : MeasurePreserving
      (fun y : Fin n → Fin p → ℝ ↦ fun k : Fin n ↦ WithLp.toLp 2 (y k))
      (Measure.pi fun _ : Fin n ↦ Measure.pi fun _ : Fin p ↦ gaussianReal 0 1)
      (Measure.pi fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin p))) := by
    refine ⟨measurable_pi_iff.mpr fun k ↦
        (WithLp.measurable_toLp 2 (Fin p → ℝ)).comp (measurable_pi_apply k), ?_⟩
    rw [Measure.pi_map_pi (fun _ ↦ (WithLp.measurable_toLp 2 (Fin p → ℝ)).aemeasurable)]
    simp_rw [ProbabilityTheory.map_pi_eq_stdGaussian]
  have hcomp := ((h4.comp h3).comp h2).comp h1
  convert hcomp using 1
  funext Z k
  ext j
  simp [eSwap, eProdSigma, Sigma.curry, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]

private lemma measurePreserving_design_of_spectral {p n : ℕ} {S Q : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) (hQtQ : Qᵀ * Q = 1)
    (hsqrt : CFC.sqrt S = Q * Matrix.diagonal (fun i ↦ Real.sqrt (sortedEigenvalue hS i)) * Qᵀ) :
    MeasurePreserving
      (fun G : Matrix (Fin p) (Fin n) ℝ ↦ fun k : Fin n ↦
        (Q * Matrix.diagonal (fun i ↦ Real.sqrt (sortedEigenvalue hS i))).toEuclideanLin
          (WithLp.toLp 2 fun j : Fin p ↦ G j k))
      (TauCeti.Probability.stdGaussianMatrix p n)
      (Measure.pi fun _ : Fin n ↦ multivariateGaussian 0 S) := by
  have hrot : MeasurePreserving (fun Z : Matrix (Fin p) (Fin n) ℝ ↦ Q * Z)
      (TauCeti.Probability.stdGaussianMatrix p n)
      (TauCeti.Probability.stdGaussianMatrix p n) :=
    TauCeti.Probability.measurePreserving_mul_left_stdGaussianMatrix hQtQ
  have hcols := measurePreserving_cols_stdGaussianMatrix p n
  have hmapS : MeasurePreserving
      (fun X : Fin n → EuclideanSpace ℝ (Fin p) ↦
        fun k : Fin n ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) (X k))
      (Measure.pi fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin p)))
      (Measure.pi fun _ : Fin n ↦ multivariateGaussian 0 S) := by
    refine ⟨measurable_pi_iff.mpr fun k ↦
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)).continuous.measurable.comp
          (measurable_pi_apply k), ?_⟩
    rw [Measure.pi_map_pi fun _ ↦
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)).continuous.measurable.aemeasurable]
    simp_rw [← TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt S]
  have hcomp := (hmapS.comp hcols).comp hrot
  convert hcomp using 1
  funext G k
  ext r
  simp only [Function.comp_apply, Matrix.toEuclideanCLM_apply, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, WithLp.ofLp_toLp, hsqrt]
  have hvec : (Q * G).col k = Q *ᵥ (G.col k) := by
    ext j; simp [Matrix.col_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  change ((Q * Matrix.diagonal (fun i ↦ Real.sqrt (sortedEigenvalue hS i))) *ᵥ (G.col k)) r =
    ((Q * Matrix.diagonal (fun i ↦ Real.sqrt (sortedEigenvalue hS i)) * Qᵀ) *ᵥ ((Q * G).col k)) r
  rw [hvec, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hQtQ, Matrix.mul_one]

private lemma continuous_toEuclideanLin_apply {p n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun G : Matrix (Fin p) (Fin n) ℝ ↦ G.toEuclideanLin v) := by
  let L : Matrix (Fin p) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin p) :=
    { toFun := fun G ↦ G.toEuclideanLin v
      map_add' := fun G₁ G₂ ↦ by
        ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      map_smul' := fun c G ↦ by
        ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply] }
  exact LinearMap.continuous_of_finiteDimensional L

private lemma map_toEuclideanLin_stdGaussianMatrix {p n : ℕ} {v : EuclideanSpace ℝ (Fin n)}
    (hv : ‖v‖ = 1) :
    (TauCeti.Probability.stdGaussianMatrix p n).map
        (fun G : Matrix (Fin p) (Fin n) ℝ ↦ G.toEuclideanLin v) =
      stdGaussian (EuclideanSpace ℝ (Fin p)) := by
  have hmeas : Measurable (fun G : Matrix (Fin p) (Fin n) ℝ ↦ G.toEuclideanLin v) :=
    (continuous_toEuclideanLin_apply v).measurable
  have : IsProbabilityMeasure
      ((TauCeti.Probability.stdGaussianMatrix p n).map
        (fun G : Matrix (Fin p) (Fin n) ℝ ↦ G.toEuclideanLin v)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_apply, integral_map hmeas.aemeasurable (by fun_prop)]
  have hcols := measurePreserving_cols_stdGaussianMatrix p n
  have hfactor : ∀ G : Matrix (Fin p) (Fin n) ℝ,
      ⟪G.toEuclideanLin v, t⟫_ℝ =
        ∑ k : Fin n, ⟪WithLp.toLp 2 fun j : Fin p ↦ G j k, v k • t⟫_ℝ := by
    intro G
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hfactor]
  have hcont_exp : Continuous (fun X : Fin n → EuclideanSpace ℝ (Fin p) ↦
      Complex.exp ((∑ k : Fin n, ⟪X k, v k • t⟫_ℝ : ℝ) * Complex.I)) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp
        (continuous_finsetSum _ fun k _ ↦ (continuous_apply k).inner continuous_const)).mul
        continuous_const)
  have hmap_int : ∫ G : Matrix (Fin p) (Fin n) ℝ,
        Complex.exp ((∑ k : Fin n, ⟪WithLp.toLp 2 fun j : Fin p ↦ G j k, v k • t⟫_ℝ : ℝ) *
          Complex.I) ∂(TauCeti.Probability.stdGaussianMatrix p n) =
      ∫ X : Fin n → EuclideanSpace ℝ (Fin p),
        Complex.exp ((∑ k : Fin n, ⟪X k, v k • t⟫_ℝ : ℝ) * Complex.I)
        ∂(Measure.pi fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin p))) := by
    rw [← hcols.map_eq, integral_map hcols.measurable.aemeasurable hcont_exp.aestronglyMeasurable]
  rw [hmap_int]
  have hprod_fn : (fun X : Fin n → EuclideanSpace ℝ (Fin p) ↦
        Complex.exp ((∑ k : Fin n, ⟪X k, v k • t⟫_ℝ : ℝ) * Complex.I)) =
      fun X ↦ ∏ k : Fin n, Complex.exp ((⟪X k, v k • t⟫_ℝ : ℝ) * Complex.I) := by
    funext X
    rw [← Complex.exp_sum, Complex.ofReal_sum, Finset.sum_mul]
  rw [hprod_fn, integral_fintype_prod_eq_prod
    (f := fun k (x : EuclideanSpace ℝ (Fin p)) ↦ Complex.exp ((⟪x, v k • t⟫_ℝ : ℝ) * Complex.I))]
  have hfac : ∀ k : Fin n,
      ∫ x : EuclideanSpace ℝ (Fin p), Complex.exp ((⟪x, v k • t⟫_ℝ : ℝ) * Complex.I)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin p))) =
      Complex.exp (-((v k) ^ 2 * ‖t‖ ^ 2 : ℝ) / 2) := by
    intro k
    rw [← charFun_apply, ProbabilityTheory.charFun_stdGaussian, norm_smul, Real.norm_eq_abs]
    congr 1; norm_cast; rw [mul_pow, sq_abs]
  simp_rw [hfac, ← Complex.exp_sum, ProbabilityTheory.charFun_stdGaussian]
  congr 1
  have hv_sq : ∑ k : Fin n, (v k) ^ 2 = 1 := by
    have h1 : ‖v‖ ^ 2 = 1 := by rw [hv, one_pow]
    rw [PiLp.norm_sq_eq_of_L2] at h1
    simpa [Real.norm_eq_abs, sq_abs] using h1
  have hsum_r : ∑ k : Fin n, -((v k) ^ 2 * ‖t‖ ^ 2) / 2 = -(‖t‖ ^ 2) / 2 := by
    rw [← Finset.sum_div, Finset.sum_neg_distrib, ← Finset.sum_mul, hv_sq, one_mul]
  have hcast : ∑ k : Fin n, (-(((v k) ^ 2 * ‖t‖ ^ 2 : ℝ) : ℂ) / 2) =
      ((∑ k : Fin n, -((v k) ^ 2 * ‖t‖ ^ 2) / 2 : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, hsum_r]; push_cast; ring

private lemma opNorm_diagonal_le {p : ℕ} (d : Fin p → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hd : ∀ i : Fin p, |d i| ≤ M) :
    ‖(Matrix.diagonal d).toEuclideanLin.toContinuousLinearMap‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun x ↦ ?_
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))).mp
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    WithLp.ofLp_toLp, Matrix.mulVec_diagonal, Real.norm_eq_abs, mul_pow, sq_abs]
  have hsq : d i ^ 2 ≤ M ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg (d i)) (hd i) 2
    rwa [sq_abs] at this
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-- **Step 4**: uniform Euclidean lower bound on `inf_{v ∈ S^{n-1}} ‖∑_i v_i X_i‖` when
`r_k(S) / λ_k(S) > 128 n`. -/
theorem euclidean_dual_inf_lower_bound {n p k : ℕ} (hn : 0 < n)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    (hk : 1 ≤ k ∧ k ≤ p)
    (hEff : 128 * (n : ℝ) < tailEigenSum hS k / sortedEigenvalue hS ⟨k - 1, by omega⟩) :
    1 - Real.exp (-4 * (n : ℝ)) - Real.exp (-(n : ℝ) / 2) ≤
      (Measure.pi fun _ : Fin n ↦ multivariateGaussian 0 S).real
        {X : Fin n → EuclideanSpace ℝ (Fin p) |
          ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 →
            Real.sqrt (tailEigenSum hS k) / 2 ≤ ‖∑ i : Fin n, v i • X i‖} := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let kIdx : Fin p := ⟨k - 1, by omega⟩
  let lamK : ℝ := sortedEigenvalue hS kIdx
  let rK : ℝ := tailEigenSum hS k
  have hlamK_pos : 0 < lamK := by
    by_contra hle; push Not at hle
    have h0 : lamK = 0 := le_antisymm hle (sortedEigenvalue_nonneg hS kIdx)
    rw [show sortedEigenvalue hS ⟨k - 1, by omega⟩ = lamK from rfl, h0, div_zero] at hEff
    linarith
  have hrK_gt : 128 * (n : ℝ) * lamK < rK := by
    have := (lt_div_iff₀ hlamK_pos).mp hEff
    linarith
  have hrK_pos : 0 < rK := by nlinarith
  obtain ⟨Q, hQtQ, _, _, hsqrt⟩ := exists_orthogonal_spectral_sqrt hS
  let Dfull : Matrix (Fin p) (Fin p) ℝ :=
    Matrix.diagonal fun i ↦ Real.sqrt (sortedEigenvalue hS i)
  let A : Matrix (Fin p) (Fin p) ℝ :=
    Matrix.diagonal fun i ↦ if k ≤ (i : ℕ) + 1 then Real.sqrt (sortedEigenvalue hS i) else 0
  let Bmat : Matrix (Fin p) (Fin p) ℝ := A * A
  have hBmat_eq : Bmat =
      Matrix.diagonal fun i : Fin p ↦ if k ≤ (i : ℕ) + 1 then sortedEigenvalue hS i else 0 := by
    ext i j
    simp only [Bmat, A, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    split_ifs <;> simp [Real.mul_self_sqrt (sortedEigenvalue_nonneg hS _)]
  have hBmat_psd : Bmat.PosSemidef := by
    rw [hBmat_eq]
    exact Matrix.PosSemidef.diagonal fun i ↦ by
      split_ifs
      · exact sortedEigenvalue_nonneg hS i
      · exact le_rfl
  have hBmat_trace : Bmat.trace = rK := by
    rw [hBmat_eq, Matrix.trace_diagonal, show rK = tailEigenSum hS k from rfl, tailEigenSum_def]
  have hBmat_ne : Bmat ≠ 0 := by
    intro h0; rw [h0, Matrix.trace_zero] at hBmat_trace; linarith
  have hBmat_sq_trace : (Bmat * Bmat).trace ≤ lamK * rK := by
    rw [hBmat_eq, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    have hrK_def : rK = ∑ i : Fin p, if k ≤ (i : ℕ) + 1 then sortedEigenvalue hS i else 0 :=
      tailEigenSum_def hS k
    rw [hrK_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    split_ifs with hi
    · have hle_lam : sortedEigenvalue hS i ≤ lamK :=
        sortedEigenvalue_antitone hS (Fin.mk_le_mk.mpr (by omega))
      nlinarith [sortedEigenvalue_nonneg hS i]
    · simp
  have hA_op : ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ Real.sqrt lamK := by
    refine opNorm_diagonal_le _ (Real.sqrt_nonneg lamK) fun i ↦ ?_
    split_ifs with hi
    · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt
        (sortedEigenvalue_antitone hS (Fin.mk_le_mk.mpr (by omega)))
    · simp [Real.sqrt_nonneg]
  have hAtA_trace : (Aᵀ * A).trace = rK := by
    have hAt : Aᵀ = A := Matrix.diagonal_transpose _
    rw [hAt]; exact hBmat_trace
  -- ε-net on S^{n-1} with ε = 1 / 12
  obtain ⟨Nnet, hN_sub, hN_cov, hN_card⟩ :=
    exists_sphere_eps_net_three_div n (ε := 1 / 12) (by norm_num) (by norm_num)
  let μG := TauCeti.Probability.stdGaussianMatrix p n
  -- Pointwise lower tail for each w ∈ Nnet
  have hpt_tail : ∀ w ∈ Nnet,
      μG.real {G : Matrix (Fin p) (Fin n) ℝ |
        ‖(A * G).toEuclideanLin w‖ ≤ Real.sqrt (rK / 2)} ≤ Real.exp (-8 * (n : ℝ)) := by
    intro w hw
    have hw_norm : ‖w‖ = 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using hN_sub hw
    have hlaw : HasLaw (fun G : Matrix (Fin p) (Fin n) ℝ ↦ G.toEuclideanLin w)
        (stdGaussian (EuclideanSpace ℝ (Fin p))) μG :=
      ⟨(continuous_toEuclideanLin_apply w).measurable.aemeasurable,
        map_toEuclideanLin_stdGaussianMatrix hw_norm⟩
    have hquad := hlaw.measureReal_inner_toEuclideanLin_le_sub_stdGaussian_le
      hBmat_psd hBmat_ne (t := 8 * (n : ℝ)) (by positivity)
    have hsub : {G : Matrix (Fin p) (Fin n) ℝ |
          ‖(A * G).toEuclideanLin w‖ ≤ Real.sqrt (rK / 2)} ⊆
        {G : Matrix (Fin p) (Fin n) ℝ |
          ⟪G.toEuclideanLin w, Bmat.toEuclideanLin (G.toEuclideanLin w)⟫_ℝ ≤
            Bmat.trace - 2 * Real.sqrt ((Bmat * Bmat).trace * (8 * (n : ℝ)))} := by
      intro G hG
      simp only [Set.mem_ofPred_eq] at hG ⊢
      have hquad_eq : ⟪G.toEuclideanLin w, Bmat.toEuclideanLin (G.toEuclideanLin w)⟫_ℝ =
          ‖(A * G).toEuclideanLin w‖ ^ 2 := by
        have hAt : Aᵀ = A := Matrix.diagonal_transpose _
        have h1 : Bmat.toEuclideanLin (G.toEuclideanLin w) =
            Aᵀ.toEuclideanLin ((A * G).toEuclideanLin w) := by
          ext j
          simp only [Bmat, hAt, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
            Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rw [h1, ← Matrix.conjTranspose_eq_transpose_of_trivial,
          Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
        have h2 : A.toEuclideanLin (G.toEuclideanLin w) = (A * G).toEuclideanLin w := by
          ext j
          simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
            Matrix.mulVec_mulVec]
        rw [h2, real_inner_self_eq_norm_sq]
      rw [hquad_eq, hBmat_trace]
      have hsq : ‖(A * G).toEuclideanLin w‖ ^ 2 ≤ rK / 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) hG 2
        rwa [Real.sq_sqrt (by positivity)] at h1
      have hsqrt_le : 2 * Real.sqrt ((Bmat * Bmat).trace * (8 * (n : ℝ))) ≤ rK / 2 := by
        have hrad : (Bmat * Bmat).trace * (8 * (n : ℝ)) ≤ (rK / 4) ^ 2 := by
          calc (Bmat * Bmat).trace * (8 * (n : ℝ))
              ≤ (lamK * rK) * (8 * (n : ℝ)) :=
                mul_le_mul_of_nonneg_right hBmat_sq_trace (by positivity)
            _ = (128 * (n : ℝ) * lamK) * (rK / 16) := by ring
            _ ≤ rK * (rK / 16) := mul_le_mul_of_nonneg_right hrK_gt.le (by positivity)
            _ = (rK / 4) ^ 2 := by ring
        have h1 := Real.sqrt_le_sqrt hrad
        rw [Real.sqrt_sq (by positivity)] at h1
        linarith
      linarith
    exact (measureReal_mono hsub).trans (by simpa [neg_mul] using hquad)
  -- Operator norm upper tail for A * G
  have hop_tail : μG.real {G : Matrix (Fin p) (Fin n) ℝ |
        2 * Real.sqrt rK < ‖(A * G).toEuclideanLin.toContinuousLinearMap‖} ≤
      Real.exp (-(n : ℝ) / 2) := by
    have hchevet := TauCeti.Probability.measureReal_opNorm_mul_mul_stdGaussianMatrix_gt_le
      A (1 : Matrix (Fin n) (Fin n) ℝ) (u := Real.sqrt n) (Real.sqrt_nonneg n)
    have h1_op : ‖(1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
    have h1_tr : ((1 : Matrix (Fin n) (Fin n) ℝ)ᵀ * 1).trace = (n : ℝ) := by simp
    have hthresh : ‖A.toEuclideanLin.toContinuousLinearMap‖ *
          Real.sqrt ((1 : Matrix (Fin n) (Fin n) ℝ)ᵀ * 1).trace +
        Real.sqrt (Aᵀ * A).trace *
          ‖(1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin.toContinuousLinearMap‖ +
        Real.sqrt n * ‖A.toEuclideanLin.toContinuousLinearMap‖ *
          ‖(1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin.toContinuousLinearMap‖ ≤
        2 * Real.sqrt rK := by
      rw [h1_tr, hAtA_trace]
      have hprod : Real.sqrt lamK * Real.sqrt n ≤ Real.sqrt rK / 2 := by
        rw [← Real.sqrt_mul hlamK_pos.le]
        have hsq : lamK * (n : ℝ) ≤ (Real.sqrt rK / 2) ^ 2 := by
          rw [div_pow, Real.sq_sqrt hrK_pos.le]; linarith
        exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
      have hterm1 : ‖A.toEuclideanLin.toContinuousLinearMap‖ * Real.sqrt n ≤
          Real.sqrt lamK * Real.sqrt n :=
        mul_le_mul_of_nonneg_right hA_op (Real.sqrt_nonneg n)
      have hterm2 : Real.sqrt rK *
            ‖(1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin.toContinuousLinearMap‖ ≤
          Real.sqrt rK := by
        simpa using mul_le_mul_of_nonneg_left h1_op (Real.sqrt_nonneg rK)
      have hterm3 : Real.sqrt n * ‖A.toEuclideanLin.toContinuousLinearMap‖ *
            ‖(1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin.toContinuousLinearMap‖ ≤
          Real.sqrt lamK * Real.sqrt n := by
        calc Real.sqrt n * ‖A.toEuclideanLin.toContinuousLinearMap‖ *
              ‖(1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin.toContinuousLinearMap‖
            ≤ Real.sqrt n * Real.sqrt lamK * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hA_op (Real.sqrt_nonneg n)) h1_op
                (norm_nonneg _) (by positivity)
          _ = Real.sqrt lamK * Real.sqrt n := by ring
      linarith
    have hsub : {G : Matrix (Fin p) (Fin n) ℝ |
          2 * Real.sqrt rK < ‖(A * G).toEuclideanLin.toContinuousLinearMap‖} ⊆
        {G : Matrix (Fin p) (Fin n) ℝ |
          ‖A.toEuclideanLin.toContinuousLinearMap‖ *
              Real.sqrt ((1 : Matrix (Fin n) (Fin n) ℝ)ᵀ * 1).trace +
            Real.sqrt (Aᵀ * A).trace *
              ‖(1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin.toContinuousLinearMap‖ +
            Real.sqrt n * ‖A.toEuclideanLin.toContinuousLinearMap‖ *
              ‖(1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin.toContinuousLinearMap‖ <
            ‖(A * G * (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin.toContinuousLinearMap‖} := by
      intro G hG
      change 2 * Real.sqrt rK < ‖(A * G).toEuclideanLin.toContinuousLinearMap‖ at hG
      change _ < ‖(A * G * (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin.toContinuousLinearMap‖
      have hAG : A * G * (1 : Matrix (Fin n) (Fin n) ℝ) = A * G := Matrix.mul_one _
      rw [hAG]
      exact hthresh.trans_lt hG
    refine (measureReal_mono hsub).trans (hchevet.trans_eq ?_)
    rw [Real.sq_sqrt hn_pos.le]
  -- Bad event union bound in G-space
  let Bad : Set (Matrix (Fin p) (Fin n) ℝ) :=
    (⋃ w ∈ Nnet, {G | ‖(A * G).toEuclideanLin w‖ ≤ Real.sqrt (rK / 2)}) ∪
    {G | 2 * Real.sqrt rK < ‖(A * G).toEuclideanLin.toContinuousLinearMap‖}
  have hBad_le : μG.real Bad ≤ Real.exp (-4 * (n : ℝ)) + Real.exp (-(n : ℝ) / 2) := by
    have h1 := measureReal_union_le (μ := μG)
      (⋃ w ∈ Nnet, {G : Matrix (Fin p) (Fin n) ℝ |
        ‖(A * G).toEuclideanLin w‖ ≤ Real.sqrt (rK / 2)})
      {G : Matrix (Fin p) (Fin n) ℝ |
        2 * Real.sqrt rK < ‖(A * G).toEuclideanLin.toContinuousLinearMap‖}
    have h2 : μG.real (⋃ w ∈ Nnet, {G : Matrix (Fin p) (Fin n) ℝ |
          ‖(A * G).toEuclideanLin w‖ ≤ Real.sqrt (rK / 2)}) ≤
        (Nnet.card : ℝ) * Real.exp (-8 * (n : ℝ)) := by
      calc μG.real (⋃ w ∈ Nnet, {G : Matrix (Fin p) (Fin n) ℝ |
            ‖(A * G).toEuclideanLin w‖ ≤ Real.sqrt (rK / 2)})
          ≤ ∑ w ∈ Nnet, μG.real {G : Matrix (Fin p) (Fin n) ℝ |
              ‖(A * G).toEuclideanLin w‖ ≤ Real.sqrt (rK / 2)} :=
            measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _w ∈ Nnet, Real.exp (-8 * (n : ℝ)) := Finset.sum_le_sum fun w hw ↦ hpt_tail w hw
        _ = (Nnet.card : ℝ) * Real.exp (-8 * (n : ℝ)) := by simp
    have h36 : (36 : ℝ) ≤ Real.exp 4 := by
      have he : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hpow : (2.7 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) he 4
      rw [← Real.exp_nat_mul] at hpow
      norm_num at hpow ⊢
      linarith
    have hnet_exp : (Nnet.card : ℝ) * Real.exp (-8 * (n : ℝ)) ≤ Real.exp (-4 * (n : ℝ)) := by
      have hcard36 : (Nnet.card : ℝ) ≤ (36 : ℝ) ^ n := by
        have h3eq : (3 : ℝ) / (1 / 12 : ℝ) = 36 := by norm_num
        rw [h3eq] at hN_card
        exact hN_card
      have hpow36 : (36 : ℝ) ^ n ≤ Real.exp (4 * (n : ℝ)) := by
        calc (36 : ℝ) ^ n ≤ (Real.exp 4) ^ n := pow_le_pow_left₀ (by norm_num) h36 n
          _ = Real.exp (4 * (n : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
      calc (Nnet.card : ℝ) * Real.exp (-8 * (n : ℝ))
          ≤ Real.exp (4 * (n : ℝ)) * Real.exp (-8 * (n : ℝ)) :=
            mul_le_mul_of_nonneg_right (hcard36.trans hpow36) (Real.exp_nonneg _)
        _ = Real.exp (-4 * (n : ℝ)) := by rw [← Real.exp_add]; ring_nf
    linarith
  -- Transfer via design pushforward
  let φ : Matrix (Fin p) (Fin n) ℝ → Fin n → EuclideanSpace ℝ (Fin p) :=
    fun G m ↦ (Q * Dfull).toEuclideanLin (WithLp.toLp 2 fun j : Fin p ↦ G j m)
  have hmp : MeasurePreserving φ μG (Measure.pi fun _ : Fin n ↦ multivariateGaussian 0 S) :=
    measurePreserving_design_of_spectral hS hQtQ hsqrt
  let E_target : Set (Fin n → EuclideanSpace ℝ (Fin p)) :=
    {X | ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 →
      Real.sqrt rK / 2 ≤ ‖∑ i : Fin n, v i • X i‖}
  have hE_closed : IsClosed E_target := by
    have heq : E_target = ⋂ (v : {v : EuclideanSpace ℝ (Fin n) // ‖v‖ = 1}),
        {X : Fin n → EuclideanSpace ℝ (Fin p) |
          Real.sqrt rK / 2 ≤ ‖∑ i : Fin n, v.1 i • X i‖} := by
      ext X; simp [E_target]
    rw [heq]
    refine isClosed_iInter fun v ↦ isClosed_le continuous_const ?_
    let Lv : (Fin n → EuclideanSpace ℝ (Fin p)) →ₗ[ℝ] EuclideanSpace ℝ (Fin p) :=
      { toFun := fun X ↦ ∑ i : Fin n, v.1 i • X i
        map_add' := fun X Y ↦ by simp [Finset.sum_add_distrib, smul_add]
        map_smul' := fun c X ↦ by
          simp only [RingHom.id_apply, Pi.smul_apply, Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _ }
    exact (LinearMap.continuous_of_finiteDimensional Lv).norm
  have hgood_sub : Badᶜ ⊆ φ ⁻¹' E_target := by
    intro G hG
    simp only [Bad, Set.mem_compl_iff, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or,
      not_exists, not_le, not_lt] at hG
    obtain ⟨hnet_gt, hop_le⟩ := hG
    intro v hv_norm
    have hv_mem : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using hv_norm
    obtain ⟨w, hw_mem, hvw⟩ := hN_cov v hv_mem
    have hw_gt : Real.sqrt (rK / 2) < ‖(A * G).toEuclideanLin w‖ := hnet_gt w hw_mem
    have hlin_sum : ∑ i : Fin n, v i • φ G i = Q.toEuclideanLin ((Dfull * G).toEuclideanLin v) := by
      have hφ : ∀ i : Fin n, φ G i =
          (Q * Dfull).toEuclideanLin (WithLp.toLp 2 fun j : Fin p ↦ G j i) := fun _ ↦ rfl
      simp_rw [hφ, ← map_smul, ← map_sum]
      have hvec : (∑ i : Fin n, v i • WithLp.toLp 2 fun j : Fin p ↦ G j i) =
          G.toEuclideanLin v := by
        ext j
        simp [WithLp.ofLp_sum, Finset.sum_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          Matrix.mulVec, dotProduct, mul_comm]
      rw [hvec]
      ext j
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    have hnorm_ge_A : ‖(A * G).toEuclideanLin v‖ ≤ ‖∑ i : Fin n, v i • φ G i‖ := by
      rw [hlin_sum, norm_toEuclideanLin_orthogonal hQtQ]
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [A, Dfull, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
        Matrix.diagonal_mul, Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs]
      split_ifs
      · exact le_rfl
      · simp [sq_nonneg]
    have htri : ‖(A * G).toEuclideanLin w‖ ≤
        ‖(A * G).toEuclideanLin v‖ + ‖(A * G).toEuclideanLin (w - v)‖ := by
      have h1 : (A * G).toEuclideanLin w =
          (A * G).toEuclideanLin v + (A * G).toEuclideanLin (w - v) := by
        rw [map_sub]; abel
      rw [h1]; exact norm_add_le _ _
    have hdiff_le : ‖(A * G).toEuclideanLin (w - v)‖ ≤ (1 / 6 : ℝ) * Real.sqrt rK := by
      have h1 := (A * G).toEuclideanLin.toContinuousLinearMap.le_opNorm (w - v)
      have h2 : ‖w - v‖ ≤ 1 / 12 := by rw [norm_sub_rev]; exact hvw
      have h3 : ‖(A * G).toEuclideanLin.toContinuousLinearMap‖ * ‖w - v‖ ≤
          (2 * Real.sqrt rK) * (1 / 12) :=
        mul_le_mul hop_le h2 (norm_nonneg _) (by positivity)
      exact h1.trans (by linarith)
    have hsqrt2 : (2 / 3 : ℝ) * Real.sqrt rK ≤ Real.sqrt (rK / 2) := by
      rw [Real.sqrt_div hrK_pos.le]
      have hsq : (2 / 3 : ℝ) ^ 2 ≤ (1 / Real.sqrt 2) ^ 2 := by
        rw [div_pow, div_pow, one_pow, Real.sq_sqrt zero_le_two]; norm_num
      have hle : (2 / 3 : ℝ) ≤ 1 / Real.sqrt 2 :=
        (sq_le_sq₀ (by norm_num) (by positivity)).mp hsq
      calc (2 / 3 : ℝ) * Real.sqrt rK ≤ (1 / Real.sqrt 2) * Real.sqrt rK :=
            mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg rK)
        _ = Real.sqrt rK / Real.sqrt 2 := by ring
    linarith
  have hBad_meas : MeasurableSet Bad := by
    refine MeasurableSet.union ?_ ?_
    · refine Finset.measurableSet_biUnion _ fun w _ ↦ ?_
      have hcont : Continuous (fun G : Matrix (Fin p) (Fin n) ℝ ↦ ‖(A * G).toEuclideanLin w‖) := by
        let Lw : Matrix (Fin p) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin p) :=
          { toFun := fun G ↦ (A * G).toEuclideanLin w
            map_add' := fun G₁ G₂ ↦ by
              ext i; simp [Matrix.mul_add, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
            map_smul' := fun c G ↦ by
              ext i; simp [Matrix.mul_smul, Matrix.toEuclideanLin, Matrix.toLpLin_apply] }
        exact (LinearMap.continuous_of_finiteDimensional Lw).norm
      exact (isClosed_le hcont continuous_const).measurableSet
    · have hcont : Continuous (fun G : Matrix (Fin p) (Fin n) ℝ ↦
          ‖(A * G).toEuclideanLin.toContinuousLinearMap‖) := by
        let L : Matrix (Fin p) (Fin n) ℝ →ₗ[ℝ]
            (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin p)) :=
          { toFun := fun G ↦ (A * G).toEuclideanLin.toContinuousLinearMap
            map_add' := fun G₁ G₂ ↦ by
              ext v i; simp [Matrix.mul_add, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
            map_smul' := fun c G ↦ by
              ext v i; simp [Matrix.mul_smul, Matrix.toEuclideanLin, Matrix.toLpLin_apply] }
        exact (LinearMap.continuous_of_finiteDimensional L).norm
      exact (isOpen_lt continuous_const hcont).measurableSet
  rw [← hmp.measureReal_preimage hE_closed.measurableSet.nullMeasurableSet]
  have hcompl : 1 - μG.real Bad = μG.real Badᶜ := by
    rw [probReal_compl_eq_one_sub hBad_meas]
  have hmono : μG.real Badᶜ ≤ μG.real (φ ⁻¹' E_target) := measureReal_mono hgood_sub
  linarith

end DualInfEuclidean

/-! ### 2. Theorem 3.7 — Minimum Euclidean Norm Interpolator Error Bound -/

section EuclideanMainTheorem

private lemma linearIndependent_of_norm_inf_pos {n p : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin p)} {m : ℝ} (hm : 0 < m)
    (hX : ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 → m ≤ ‖∑ i : Fin n, v i • X i‖) :
    LinearIndependent ℝ X := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hne
  push Not at hne
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 g
  have hv_ne : v ≠ 0 := by
    intro hv0
    obtain ⟨i, hi⟩ := hne
    exact hi (by simpa [v] using congr_arg (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) hv0)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let u : EuclideanSpace ℝ (Fin n) := ‖v‖⁻¹ • v
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv_pos.ne']
  have hsum0 : ∑ i : Fin n, u i • X i = 0 := by
    have heq : ∑ i : Fin n, u i • X i = ‖v‖⁻¹ • ∑ i : Fin n, g i • X i := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [u, v, mul_smul]
    rw [heq, hg, smul_zero]
  have hge := hX u hu_norm
  rw [hsum0, norm_zero] at hge
  linarith

private lemma exists_noiseInterpolator_euclidean_of_linearIndependent {n p : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin p)} (hlin : LinearIndependent ℝ X) (ξ : Fin n → ℝ) :
    ∃ νHat : EuclideanSpace ℝ (Fin p), IsNoiseInterpolator (euclideanSeminorm p) X ξ νHat := by
  let L : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun h i ↦ ⟪X i, h⟫_ℝ
      map_add' := fun h₁ h₂ ↦ by ext i; simp [inner_add_right]
      map_smul' := fun c h ↦ by ext i; simp [real_inner_smul_right] }
  have hsurj : Function.Surjective L := by
    rw [← LinearMap.range_eq_top]
    by_contra hne
    obtain ⟨f, hf_ne, hf_ker⟩ :=
      Submodule.exists_le_ker_of_lt_top (LinearMap.range L) (lt_top_iff_ne_top.mpr hne)
    let c : Fin n → ℝ := fun i ↦ f (Pi.single i 1)
    have hc_ne : ∃ i : Fin n, c i ≠ 0 := by
      by_contra hall; push Not at hall
      apply hf_ne
      refine LinearMap.ext fun y ↦ ?_
      have hy : y = ∑ i : Fin n, y i • Pi.single i (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [hy, map_sum]
      simp [c, hall]
    have hsum_zero : ∑ i : Fin n, c i • X i = 0 := by
      refine ext_inner_right ℝ fun h ↦ ?_
      rw [inner_zero_left, sum_inner]
      have hLh : f (L h) = 0 := hf_ker ⟨h, rfl⟩
      have hdecomp : L h = ∑ i : Fin n, (L h i) • Pi.single i (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [hdecomp, map_sum] at hLh
      simp only [map_smul, smul_eq_mul] at hLh
      simpa [L, c, real_inner_smul_left, mul_comm] using hLh
    have hc0 := Fintype.linearIndependent_iff.mp hlin c hsum_zero
    obtain ⟨i, hi⟩ := hc_ne
    exact hi (hc0 i)
  obtain ⟨h₀, hh₀⟩ := hsurj ξ
  let K : Set (EuclideanSpace ℝ (Fin p)) := {h | (∀ i, ⟪X i, h⟫_ℝ = ξ i) ∧ ‖h‖ ≤ ‖h₀‖}
  have hK_ne : K.Nonempty := ⟨h₀, fun i ↦ congr_fun hh₀ i, le_rfl⟩
  have hK_closed : IsClosed K := by
    have h1 : IsClosed {h : EuclideanSpace ℝ (Fin p) | ∀ i : Fin n, ⟪X i, h⟫_ℝ = ξ i} := by
      have : {h : EuclideanSpace ℝ (Fin p) | ∀ i : Fin n, ⟪X i, h⟫_ℝ = ξ i} =
          ⋂ i : Fin n, {h | ⟪X i, h⟫_ℝ = ξ i} := by ext h; simp
      rw [this]
      exact isClosed_iInter fun i ↦
        isClosed_eq (continuous_const.inner continuous_id) continuous_const
    exact h1.inter (isClosed_le continuous_norm continuous_const)
  have hK_bdd : Bornology.IsBounded K :=
    (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin p))) (r := ‖h₀‖)).subset
      fun h hh ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hh.2
  have hK_comp : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  obtain ⟨νHat, hν_mem, hν_min⟩ :=
    hK_comp.exists_isMinOn hK_ne continuous_norm.continuousOn
  refine ⟨νHat, ?_⟩
  rw [isNoiseInterpolator_iff, isMinNormInterpolator_iff]
  refine ⟨hν_mem.1, fun h hh ↦ ?_⟩
  simp only [euclideanSeminorm_apply]
  by_cases hle : ‖h‖ ≤ ‖h₀‖
  · exact hν_min ⟨hh, hle⟩
  · push Not at hle
    exact hν_mem.2.trans hle.le

private lemma integrable_rademacher_euclidean {n p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ)
    {s : ℝ} (hs : 0 < s) :
    Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin p) ↦
      𝔼 ε : Fin n → ℤˣ,
        sSup ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ) ''
          localRadSet (euclideanSeminorm p) (multivariateGaussian 0 S) s))
      (Measure.pi fun _ : Fin n ↦ multivariateGaussian 0 S) := by
  let μ := multivariateGaussian 0 S
  let P := Measure.pi fun _ : Fin n ↦ μ
  let N := euclideanSeminorm p
  have hS_ne : (localRadSet N μ s).Nonempty := ⟨0, zero_mem_localRadSet hs.le⟩
  have hS_bdd : Bornology.IsBounded (localRadSet N μ s) :=
    (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin p))) (r := 1)).subset
      fun h hh ↦ by
        rw [mem_localRadSet_iff] at hh
        simpa [Metric.mem_closedBall, dist_zero_right, N, euclideanSeminorm_apply] using hh.1
  have hcont_eps : ∀ ε : Fin n → ℤˣ,
      Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin p) ↦
        sSup ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ) '' localRadSet N μ s)) P := by
    intro ε
    have hmeas_fn : Continuous (fun x : Fin n → EuclideanSpace ℝ (Fin p) ↦
        sSup ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ) '' localRadSet N μ s)) := by
      let Lε : (Fin n → EuclideanSpace ℝ (Fin p)) →ₗ[ℝ] EuclideanSpace ℝ (Fin p) :=
        { toFun := fun x ↦ ∑ i : Fin n, ((ε i : ℤ) : ℝ) • x i
          map_add' := fun x y ↦ by simp [Finset.sum_add_distrib, smul_add]
          map_smul' := fun c x ↦ by
            simp only [RingHom.id_apply, Pi.smul_apply, Finset.smul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _ }
      have hcomp : (fun x : Fin n → EuclideanSpace ℝ (Fin p) ↦
            sSup ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ) '' localRadSet N μ s)) =
          (fun y : EuclideanSpace ℝ (Fin p) ↦
            sSup ((fun h ↦ ⟪y, h⟫_ℝ) '' localRadSet N μ s)) ∘ Lε := by
        funext x; simp only [Function.comp_apply, Lε, LinearMap.coe_mk, AddHom.coe_mk,
          sum_inner, real_inner_smul_left]
      rw [hcomp]
      exact (continuous_sSup_inner hS_ne hS_bdd).comp
        (LinearMap.continuous_of_finiteDimensional Lε)
    have hdom : ∀ x : Fin n → EuclideanSpace ℝ (Fin p),
        ‖sSup ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ) '' localRadSet N μ s)‖ ≤
          ∑ i : Fin n, ‖x i‖ := by
      intro x
      have hpt_le : ∀ h ∈ localRadSet N μ s,
          ∑ i : Fin n, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ ≤ ∑ i : Fin n, ‖x i‖ := by
        intro h hh
        rw [mem_localRadSet_iff] at hh
        calc ∑ i : Fin n, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ
            ≤ ∑ i : Fin n, |((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ| :=
              Finset.sum_le_sum fun _ _ ↦ le_abs_self _
          _ ≤ ∑ i : Fin n, ‖x i‖ := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [abs_mul]
              have hε1 : |((ε i : ℤ) : ℝ)| = 1 :=
                (Int.units_eq_one_or (ε i)).elim (fun h1 ↦ by simp [h1])
                  (fun h1 ↦ by simp [h1])
              rw [hε1, one_mul]
              exact (abs_real_inner_le_norm (x i) h).trans
                (by simpa [N, euclideanSeminorm_apply] using
                  mul_le_mul_of_nonneg_left hh.1 (norm_nonneg (x i)))
      have hnonneg : 0 ≤ sSup ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ) ''
          localRadSet N μ s) := by
        refine le_csSup ?_ ⟨0, zero_mem_localRadSet hs.le, by simp⟩
        exact ⟨∑ i : Fin n, ‖x i‖, by rintro _ ⟨h, hh, rfl⟩; exact hpt_le h hh⟩
      rw [Real.norm_of_nonneg hnonneg]
      refine csSup_le (hS_ne.image _) ?_
      rintro _ ⟨h, hh, rfl⟩
      exact hpt_le h hh
    have hint_dom :
        Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin p) ↦ ∑ i : Fin n, ‖x i‖) P := by
      refine integrable_finsetSum _ fun i _ ↦ ?_
      have hproj : MeasurePreserving (fun x : Fin n → EuclideanSpace ℝ (Fin p) ↦ x i) P μ :=
        measurePreserving_eval (fun _ : Fin n ↦ μ) i
      have hnorm_int : Integrable (norm : EuclideanSpace ℝ (Fin p) → ℝ) μ := by
        have hmap := TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt S
        rw [show μ = multivariateGaussian 0 S from rfl, hmap]
        refine (integrable_map_measure continuous_norm.aestronglyMeasurable
          (by fun_prop)).mpr ?_
        have hnorm_std : Integrable (norm : EuclideanSpace ℝ (Fin p) → ℝ)
            (stdGaussian (EuclideanSpace ℝ (Fin p))) :=
          ((IsGaussian.memLp_id (stdGaussian (EuclideanSpace ℝ (Fin p))) 1 (by simp)).integrable
            le_rfl).norm
        refine Integrable.mono'
          (hnorm_std.const_mul ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)‖)
          (by fun_prop) (.of_forall fun g ↦ ?_)
        simp only [Function.comp_apply, norm_norm]
        exact (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)).le_opNorm g
      exact (hproj.integrable_comp continuous_norm.aestronglyMeasurable).mpr hnorm_int
    exact Integrable.mono' hint_dom hmeas_fn.aestronglyMeasurable (.of_forall hdom)
  simp_rw [Fintype.expect_eq_sum_div_card]
  exact (integrable_finsetSum _ fun ε _ ↦ hcont_eps ε).div_const _

private lemma exp_tail_euclidean_le {n : ℕ} (hn_large : (559872 : ℝ) ≤ (n : ℝ)) :
    Real.exp (-(4 / 27 : ℝ) ^ 2 * (n : ℝ) / 8) +
      (Real.exp (-4 * (n : ℝ)) + Real.exp (-(n : ℝ) / 2)) ≤
      Real.exp (-(1 / 1458 : ℝ) * (n : ℝ)) := by
  have hδ_val : -(4 / 27 : ℝ) ^ 2 * (n : ℝ) / 8 = -(2 / 729 : ℝ) * (n : ℝ) := by ring
  rw [hδ_val]
  have he1 : Real.exp (-4 * (n : ℝ)) ≤ Real.exp (-(2 / 729 : ℝ) * (n : ℝ)) :=
    Real.exp_le_exp.mpr (by linarith)
  have he2 : Real.exp (-(n : ℝ) / 2) ≤ Real.exp (-(2 / 729 : ℝ) * (n : ℝ)) :=
    Real.exp_le_exp.mpr (by linarith)
  have h3 : (3 : ℝ) * Real.exp (-(3 / 1458 : ℝ) * (n : ℝ)) ≤ 1 := by
    have harg : (2 : ℝ) ≤ (3 / 1458 : ℝ) * (n : ℝ) := by linarith
    have hexp2 : (3 : ℝ) ≤ Real.exp 2 := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h2 : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
      rw [← Real.exp_nat_mul] at h2
      norm_num at h2
      linarith
    have hexp_le : (3 : ℝ) ≤ Real.exp ((3 / 1458 : ℝ) * (n : ℝ)) :=
      hexp2.trans (Real.exp_le_exp.mpr harg)
    have hinv := mul_le_mul_of_nonneg_right hexp_le
      (Real.exp_nonneg (-(3 / 1458 : ℝ) * (n : ℝ)))
    rw [← Real.exp_add] at hinv
    have hzero : (3 / 1458 : ℝ) * (n : ℝ) + -(3 / 1458 : ℝ) * (n : ℝ) = 0 := by ring
    rw [hzero, Real.exp_zero] at hinv
    linarith
  have hmul : 3 * Real.exp (-(2 / 729 : ℝ) * (n : ℝ)) ≤
      Real.exp (-(1 / 1458 : ℝ) * (n : ℝ)) := by
    have hsplit : Real.exp (-(2 / 729 : ℝ) * (n : ℝ)) =
        Real.exp (-(3 / 1458 : ℝ) * (n : ℝ)) * Real.exp (-(1 / 1458 : ℝ) * (n : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit, ← mul_assoc]
    calc (3 * Real.exp (-(3 / 1458 : ℝ) * (n : ℝ))) * Real.exp (-(1 / 1458 : ℝ) * (n : ℝ))
        ≤ 1 * Real.exp (-(1 / 1458 : ℝ) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right h3 (Real.exp_nonneg _)
      _ = Real.exp (-(1 / 1458 : ℝ) * (n : ℝ)) := one_mul _
  linarith

/-- **Theorem 3.7** (`L1Interpolation.tex`, `Theorem \ref{corollary euclidean}`, recovering
Corollary 1 of Chinot and Lerasle 2020): non-asymptotic prediction-error bound for the minimum
Euclidean norm interpolator under centered Gaussian design `N(0, S)` when the effective-rank
threshold `k^*` satisfies `k^* ≤ c₂ n`. -/
theorem euclideanRegression_interpolator_error_bound :
    ∃ C > (0 : ℝ), ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∃ c₃ > (0 : ℝ), ∃ c₄ > (0 : ℝ),
      ∀ {n p : ℕ}, 0 < n → ∀ {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef),
        effectiveRankIndex hS c₁ n ≤ (⌊c₂ * (n : ℝ)⌋₊ : ℕ∞) →
        1 - Real.exp (-c₃ * (n : ℝ)) ≤
          (Measure.pi fun _ : Fin n ↦ multivariateGaussian 0 S).real
            {X : Fin n → EuclideanSpace ℝ (Fin p) |
              ∀ (hStar : EuclideanSpace ℝ (Fin p)) (ξ : Fin n → ℝ)
                (hHat : EuclideanSpace ℝ (Fin p)),
                IsMinNormInterpolator (euclideanSeminorm p) X
                  (fun i ↦ ⟪X i, hStar⟫_ℝ + ξ i) hHat →
                ‖(CFC.sqrt S).toEuclideanLin (hHat - hStar)‖ ^ 2 ≤
                  C * (‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ) +
                    ‖hStar‖ ^ 2 * (tailEigenSum hS ⌊c₄ * (n : ℝ)⌋₊ / (n : ℝ)))} := by
  refine ⟨4478976, by norm_num, 128, by norm_num, 1 / 559872, by norm_num,
    1 / 1458, by norm_num, 1 / 559872, by norm_num, ?_⟩
  intro n p hn S hS heff
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨kStar, hkStar, hkStar_le, hEff_gt⟩ := exists_effectiveRank_le hS heff
  have hn_large : (559872 : ℝ) ≤ (n : ℝ) := by
    have h1 : (1 : ℕ) ≤ ⌊(1 / 559872 : ℝ) * (n : ℝ)⌋₊ := hkStar.1.trans hkStar_le
    have h2 : (1 : ℝ) ≤ (1 / 559872 : ℝ) * (n : ℝ) := (Nat.one_le_floor_iff _).mp h1
    linarith
  let κ : ℝ := 1 / Real.sqrt 3
  let δ : ℝ := (1 - κ ^ 2) ^ 2 / 3
  let γ : ℝ := κ * δ / 32
  have hκ_pos : 0 < κ := by positivity
  have hκ_mem : κ ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨hκ_pos.le, ?_⟩
    rw [show κ = 1 / Real.sqrt 3 from rfl, div_le_one (Real.sqrt_pos.mpr (by norm_num))]
    exact Real.one_le_sqrt.mpr (by norm_num)
  have hδ_eq : δ = 4 / 27 := by
    dsimp [δ, κ]
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hδ_pos : 0 < δ := by rw [hδ_eq]; norm_num
  have hγ_pos : 0 < γ := by positivity
  have hγ_sq : γ ^ 2 = 1 / 139968 := by
    dsimp [γ]
    rw [div_pow, mul_pow, hδ_eq, show κ = 1 / Real.sqrt 3 from rfl, div_pow, one_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have hγ_sq_div4 : γ ^ 2 / 4 = 1 / 559872 := by rw [hγ_sq]; norm_num
  have hkStar_cond : ((kStar - 1 : ℕ) : ℝ) ≤ (γ ^ 2 / 4) * (n : ℝ) := by
    rw [hγ_sq_div4]
    have h1 : (kStar : ℝ) ≤ (⌊(1 / 559872 : ℝ) * (n : ℝ)⌋₊ : ℝ) := Nat.cast_le.mpr hkStar_le
    have h2 : (⌊(1 / 559872 : ℝ) * (n : ℝ)⌋₊ : ℝ) ≤ (1 / 559872 : ℝ) * (n : ℝ) :=
      Nat.floor_le (by positivity)
    have h3 : ((kStar - 1 : ℕ) : ℝ) ≤ (kStar : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
    linarith
  let k4 : ℕ := ⌊(1 / 559872 : ℝ) * (n : ℝ)⌋₊
  have hk4_cond : ((k4 - 1 : ℕ) : ℝ) ≤ (γ ^ 2 / 4) * (n : ℝ) := by
    rw [hγ_sq_div4]
    have h2 : (k4 : ℝ) ≤ (1 / 559872 : ℝ) * (n : ℝ) := Nat.floor_le (by positivity)
    have h3 : ((k4 - 1 : ℕ) : ℝ) ≤ (k4 : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
    linarith
  let μ := multivariateGaussian 0 S
  let P := Measure.pi fun _ : Fin n ↦ μ
  let N := euclideanSeminorm p
  have hcoerc : ∃ c : ℝ, 0 < c ∧ ∀ x : EuclideanSpace ℝ (Fin p), c * ‖x‖ ≤ N x :=
    euclideanSeminorm_coercive p
  have hN_cont : Continuous N := continuous_euclideanSeminorm p
  have hsb : HasSmallBall μ κ δ := hasSmallBall_multivariateGaussian_zero S hκ_mem
  obtain ⟨hne_rad, hr_kStar⟩ := localRadFixedPoint_euclidean_le hn hS hγ_pos hkStar_cond
  obtain ⟨_, hr_k4⟩ := localRadFixedPoint_euclidean_le hn hS hγ_pos hk4_cond
  have hint_rad : ∀ s > 0, Integrable (fun x : Fin n → EuclideanSpace ℝ (Fin p) ↦
      𝔼 ε : Fin n → ℤˣ,
        sSup ((fun h ↦ ∑ i, ((ε i : ℤ) : ℝ) * ⟪x i, h⟫_ℝ) '' localRadSet N μ s)) P :=
    fun _ hs ↦ integrable_rademacher_euclidean S hs
  -- Event 1: small-ball empirical quadratic lower bound (closed -> measurable)
  let rStar := localRadFixedPoint N μ n γ
  let E1 : Set (Fin n → EuclideanSpace ℝ (Fin p)) :=
    {X | ∀ h ∈ smallBallCone N μ rStar,
      predNormSq μ h ≤ (8 / (δ * κ ^ 2)) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ⟪X i, h⟫_ℝ ^ 2)}
  have hE1_prob : 1 - Real.exp (-δ ^ 2 * (n : ℝ) / 8) ≤ P.real E1 :=
    smallBall_quadratic_process_lower_bound_sharp hcoerc hn hκ_pos hδ_pos hsb hne_rad hint_rad
  have hE1_meas : MeasurableSet E1 := by
    have heq : E1 = ⋂ h : {h : EuclideanSpace ℝ (Fin p) // h ∈ smallBallCone N μ rStar},
        {X : Fin n → EuclideanSpace ℝ (Fin p) |
          predNormSq μ h.1 ≤ (8 / (δ * κ ^ 2)) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ⟪X i, h.1⟫_ℝ ^ 2)} := by
      ext X; simp [E1]
    rw [heq]
    refine (isClosed_iInter fun h ↦ isClosed_le continuous_const ?_).measurableSet
    exact continuous_const.mul (continuous_const.mul
      (continuous_finsetSum _ fun i _ ↦ ((continuous_apply i).inner continuous_const).pow 2))
  -- Event 2: uniform dual-norm lower bound (closed -> measurable)
  let rK : ℝ := tailEigenSum hS kStar
  have hlamK_pos : 0 < sortedEigenvalue hS ⟨kStar - 1, by omega⟩ := by
    by_contra hle; push Not at hle
    have h0 : sortedEigenvalue hS ⟨kStar - 1, by omega⟩ = 0 :=
      le_antisymm hle (sortedEigenvalue_nonneg hS ⟨kStar - 1, by omega⟩)
    rw [h0, div_zero] at hEff_gt
    linarith
  have hrK_pos : 0 < rK := by
    have := (lt_div_iff₀ hlamK_pos).mp hEff_gt
    nlinarith
  let E2 : Set (Fin n → EuclideanSpace ℝ (Fin p)) :=
    {X | ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 →
      Real.sqrt rK / 2 ≤ ‖∑ i : Fin n, v i • X i‖}
  have hE2_prob : 1 - Real.exp (-4 * (n : ℝ)) - Real.exp (-(n : ℝ) / 2) ≤ P.real E2 :=
    euclidean_dual_inf_lower_bound hn hS hkStar hEff_gt
  have hE2_meas : MeasurableSet E2 := by
    have heq : E2 = ⋂ v : {v : EuclideanSpace ℝ (Fin n) // ‖v‖ = 1},
        {X : Fin n → EuclideanSpace ℝ (Fin p) |
          Real.sqrt rK / 2 ≤ ‖∑ i : Fin n, v.1 i • X i‖} := by
      ext X; simp [E2]
    rw [heq]
    refine (isClosed_iInter fun v ↦ isClosed_le continuous_const ?_).measurableSet
    let Lv : (Fin n → EuclideanSpace ℝ (Fin p)) →ₗ[ℝ] EuclideanSpace ℝ (Fin p) :=
      { toFun := fun X ↦ ∑ i : Fin n, v.1 i • X i
        map_add' := fun X Y ↦ by simp [Finset.sum_add_distrib, smul_add]
        map_smul' := fun c X ↦ by
          simp only [RingHom.id_apply, Pi.smul_apply, Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _ }
    exact (LinearMap.continuous_of_finiteDimensional Lv).norm
  -- Inclusion E1 ∩ E2 ⊆ E_target
  let E_target : Set (Fin n → EuclideanSpace ℝ (Fin p)) :=
    {X | ∀ (hStar : EuclideanSpace ℝ (Fin p)) (ξ : Fin n → ℝ)
        (hHat : EuclideanSpace ℝ (Fin p)),
        IsMinNormInterpolator N X (fun i ↦ ⟪X i, hStar⟫_ℝ + ξ i) hHat →
        ‖(CFC.sqrt S).toEuclideanLin (hHat - hStar)‖ ^ 2 ≤
          4478976 * (‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ) +
            ‖hStar‖ ^ 2 * (tailEigenSum hS k4 / (n : ℝ)))}
  have hsub : E1 ∩ E2 ⊆ E_target := by
    intro X ⟨hX1, hX2⟩ hStar ξ hHat hhHat
    have hm_pos : 0 < Real.sqrt rK / 2 := by positivity
    have hlin : LinearIndependent ℝ X := linearIndependent_of_norm_inf_pos hm_pos hX2
    obtain ⟨νHat, hνHat⟩ := exists_noiseInterpolator_euclidean_of_linearIndependent hlin ξ
    have hν_bdd := (noiseInterpolator_norm_bounds hN_cont hcoerc hlin hνHat).2
    have hinf_ge : Real.sqrt rK / 2 ≤
        sInf {t : ℝ | ∃ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 ∧
          t = dualNorm N (∑ i, v i • X i)} := by
      refine le_csInf ⟨_, ⟨EuclideanSpace.single ⟨0, hn⟩ 1, by simp, rfl⟩⟩ ?_
      rintro _ ⟨v, hv, rfl⟩
      rw [dualNorm_euclideanSeminorm]
      exact hX2 v hv
    have hν_le : N νHat ≤ 2 * ‖WithLp.toLp 2 ξ‖ / Real.sqrt rK := by
      have h1 := hν_bdd (lt_of_lt_of_le hm_pos hinf_ge)
      have h2 : ‖WithLp.toLp 2 ξ‖ / sInf {t : ℝ | ∃ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 ∧
          t = dualNorm N (∑ i, v i • X i)} ≤ ‖WithLp.toLp 2 ξ‖ / (Real.sqrt rK / 2) :=
        div_le_div_of_nonneg_left (norm_nonneg _) hm_pos hinf_ge
      have h3 : ‖WithLp.toLp 2 ξ‖ / (Real.sqrt rK / 2) = 2 * ‖WithLp.toLp 2 ξ‖ / Real.sqrt rK := by
        field_simp [(Real.sqrt_pos.mpr hrK_pos).ne']
      exact h1.trans (h2.trans_eq h3)
    have hrν_le : rStar * N νHat ≤ (4 / γ) * (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ)) := by
      calc rStar * N νHat
          ≤ ((2 / γ) * Real.sqrt (rK / (n : ℝ))) * (2 * ‖WithLp.toLp 2 ξ‖ / Real.sqrt rK) :=
            mul_le_mul hr_kStar hν_le (apply_nonneg N νHat) (by positivity)
        _ = (4 / γ) * (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ)) := by
            rw [Real.sqrt_div hrK_pos.le]
            field_simp [(Real.sqrt_pos.mpr hrK_pos).ne', (Real.sqrt_pos.mpr hn_pos).ne', hγ_pos.ne']
            ring
    have hrh_le : 2 * (rStar * N hStar) ≤
        (4 / γ) * ‖hStar‖ * Real.sqrt (tailEigenSum hS k4 / (n : ℝ)) := by
      have h1 : rStar * N hStar ≤ (2 / γ) * Real.sqrt (tailEigenSum hS k4 / (n : ℝ)) * ‖hStar‖ := by
        simpa [N, euclideanSeminorm_apply] using
          mul_le_mul_of_nonneg_right hr_k4 (apply_nonneg N hStar)
      calc 2 * (rStar * N hStar)
          ≤ 2 * ((2 / γ) * Real.sqrt (tailEigenSum hS k4 / (n : ℝ)) * ‖hStar‖) := by linarith
        _ = (4 / γ) * ‖hStar‖ * Real.sqrt (tailEigenSum hS k4 / (n : ℝ)) := by ring
    have hmain := (minNormInterpolator_error_bound_of_smallBall_event hn hκ_pos hδ_pos hcoerc
      hX1 hStar ξ hHat νHat hhHat hνHat).1
    rw [predNorm_multivariateGaussian_zero_aux] at hmain
    have hpow := pow_le_pow_left₀ (norm_nonneg _) hmain 2
    have hsb_const_sq : (Real.sqrt 8 / (κ * Real.sqrt δ)) ^ 2 = 162 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8),
        Real.sq_sqrt hδ_pos.le, hδ_eq]
      dsimp [κ]; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    have hsb_sq : (Real.sqrt 8 / (κ * Real.sqrt δ) *
        (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ))) ^ 2 =
        162 * (‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ)) := by
      rw [mul_pow, hsb_const_sq, div_pow, Real.sq_sqrt hn_pos.le]
    have h4γ_sq : (4 / γ) ^ 2 = 2239488 := by
      rw [div_pow, hγ_sq]; norm_num
    have hbranch2_sq : (rStar * (2 * N hStar + N νHat)) ^ 2 ≤
        4478976 * (‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ) +
          ‖hStar‖ ^ 2 * (tailEigenSum hS k4 / (n : ℝ))) := by
      have hsplit : (rStar * (2 * N hStar + N νHat)) ^ 2 ≤
          2 * (2 * (rStar * N hStar)) ^ 2 + 2 * (rStar * N νHat) ^ 2 := by
        have heq : rStar * (2 * N hStar + N νHat) = 2 * (rStar * N hStar) + rStar * N νHat := by
          ring
        rw [heq]; nlinarith [sq_nonneg (2 * (rStar * N hStar) - rStar * N νHat)]
      have hsq1 : (2 * (rStar * N hStar)) ^ 2 ≤
          2239488 * (‖hStar‖ ^ 2 * (tailEigenSum hS k4 / (n : ℝ))) := by
        calc (2 * (rStar * N hStar)) ^ 2
            ≤ ((4 / γ) * ‖hStar‖ * Real.sqrt (tailEigenSum hS k4 / (n : ℝ))) ^ 2 :=
              pow_le_pow_left₀
                (mul_nonneg zero_le_two (mul_nonneg (localRadFixedPoint_nonneg _ _ _ _)
                  (apply_nonneg _ _))) hrh_le 2
          _ = (4 / γ) ^ 2 * ‖hStar‖ ^ 2 * Real.sqrt (tailEigenSum hS k4 / (n : ℝ)) ^ 2 := by ring
          _ = 2239488 * (‖hStar‖ ^ 2 * (tailEigenSum hS k4 / (n : ℝ))) := by
              rw [h4γ_sq, Real.sq_sqrt (div_nonneg (tailEigenSum_nonneg hS k4) hn_pos.le)]; ring
      have hsq2 : (rStar * N νHat) ^ 2 ≤ 2239488 * (‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ)) := by
        calc (rStar * N νHat) ^ 2
            ≤ ((4 / γ) * (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ))) ^ 2 :=
              pow_le_pow_left₀
                (mul_nonneg (localRadFixedPoint_nonneg _ _ _ _) (apply_nonneg _ _)) hrν_le 2
          _ = (4 / γ) ^ 2 * (‖WithLp.toLp 2 ξ‖ ^ 2 / Real.sqrt (n : ℝ) ^ 2) := by ring
          _ = 2239488 * (‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ)) := by
              rw [h4γ_sq, Real.sq_sqrt hn_pos.le]
      linarith
    have hmax_sq : max (Real.sqrt 8 / (κ * Real.sqrt δ) * (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ)))
          (rStar * (2 * N hStar + N νHat)) ^ 2 ≤
        4478976 * (‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ) +
          ‖hStar‖ ^ 2 * (tailEigenSum hS k4 / (n : ℝ))) := by
      have hrhs_nn : 0 ≤ ‖hStar‖ ^ 2 * (tailEigenSum hS k4 / (n : ℝ)) :=
        mul_nonneg (sq_nonneg _) (div_nonneg (tailEigenSum_nonneg hS k4) hn_pos.le)
      rcases le_total
        (Real.sqrt 8 / (κ * Real.sqrt δ) * (‖WithLp.toLp 2 ξ‖ / Real.sqrt (n : ℝ)))
        (rStar * (2 * N hStar + N νHat)) with h | h
      · rw [max_eq_right h]; exact hbranch2_sq
      · rw [max_eq_left h, hsb_sq]
        have : 0 ≤ ‖WithLp.toLp 2 ξ‖ ^ 2 / (n : ℝ) := by positivity
        linarith
    exact hpow.trans hmax_sq
  -- Union bound for failure probabilities
  have hfail1 : P.real E1ᶜ ≤ Real.exp (-δ ^ 2 * (n : ℝ) / 8) := by
    rw [probReal_compl_eq_one_sub hE1_meas]; linarith
  have hfail2 : P.real E2ᶜ ≤ Real.exp (-4 * (n : ℝ)) + Real.exp (-(n : ℝ) / 2) := by
    rw [probReal_compl_eq_one_sub hE2_meas]; linarith
  have hinter : 1 - (P.real E1ᶜ + P.real E2ᶜ) ≤ P.real (E1 ∩ E2) := by
    have hmeas_inter : MeasurableSet (E1 ∩ E2) := hE1_meas.inter hE2_meas
    have hcompl_eq : (E1 ∩ E2)ᶜ = E1ᶜ ∪ E2ᶜ := Set.compl_inter E1 E2
    have h1 := probReal_compl_eq_one_sub (μ := P) hmeas_inter
    rw [hcompl_eq] at h1
    have h2 := measureReal_union_le (μ := P) E1ᶜ E2ᶜ
    linarith
  have hexp_sum : Real.exp (-δ ^ 2 * (n : ℝ) / 8) +
      (Real.exp (-4 * (n : ℝ)) + Real.exp (-(n : ℝ) / 2)) ≤
      Real.exp (-(1 / 1458 : ℝ) * (n : ℝ)) := by
    rw [hδ_eq]
    exact exp_tail_euclidean_le hn_large
  have hmono : P.real (E1 ∩ E2) ≤ P.real E_target := measureReal_mono hsub
  linarith

end EuclideanMainTheorem

end Papers.arxiv_2012_00807
