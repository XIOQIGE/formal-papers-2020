module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James T. Wilson, Viacheslav Borovitskiy,
   Alexander Terenin, Peter Mostowsky, Marc Peter Deisenroth, "Pathwise Conditioning of Gaussian
   Processes", Journal of Machine Learning Research 22(105):1-47 (2021), arXiv:2011.04026v1,
   https://arxiv.org/abs/2011.04026. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Topology.Algebra.Monoid
public import Papers.arxiv_2011_04026.ErrorAnalysis
public import Papers.arxiv_2011_04026.PriorsAndUpdates

import PaperLib.Analysis.PositiveDefinite.Aronszajn
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Topology.CompactOpen
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# RKHS Posterior Contraction Bounds

This module formalizes Section 6.2 ("Contraction of approximate posteriors with noise-free
observations") of James T. Wilson, Viacheslav Borovitskiy, Alexander Terenin, Peter Mostowsky, and
Marc Peter Deisenroth, *Pathwise Conditioning of Gaussian Processes* (JMLR 22(105):1–47, 2021;
`arXiv:2011.04026v1`).

## Main definitions

* `Papers.arxiv_2011_04026.rkhsLocalSqNormInf`: infimum of squared RKHS norms over functions
  agreeing with a given feature on `s`.
* `Papers.arxiv_2011_04026.approxPosteriorKernel`: posterior covariance kernel of a standard
  normal Bayesian linear model updated via `weightFun`.
* `Papers.arxiv_2011_04026.bayesianLinearContinuousMap`: continuous sample-path realization of a
  Bayesian linear model on `C(s, ℝ)`.

## Main results

* `Papers.arxiv_2011_04026.cov_decoupledUpdate_bayesianLinearModel_eq_approxPosteriorKernel` and
  `Papers.arxiv_2011_04026.mean_decoupledUpdate_bayesianLinearModel_eq_gpCondMean`: exact match
  between the decoupled Bayesian linear posterior covariance/mean and `approxPosteriorKernel` /
  `gpCondMean`.
* `Papers.arxiv_2011_04026.posterior_var_contraction_le`: approximate posterior variance
  contraction when all features lie locally in the RKHS (Proposition 7).
* `Papers.arxiv_2011_04026.tendsto_posterior_cov_uniform`: uniform convergence of the approximate
  posterior covariance kernel to the exact posterior covariance kernel on `s × s` (Corollary 8).
* `Papers.arxiv_2011_04026.wassersteinEDist_continuousToLp_dirac_zero_eq` and
  `Papers.arxiv_2011_04026.tendsto_wasserstein_L2_posterior`: Tonelli `L^2` second-moment identity
  and `L^2` `2`-Wasserstein contraction of decoupled Bayesian linear posteriors to exact Gaussian
  process posteriors as `⨆ x : s, gpCondKernel k (xn m) x.1 x.1 → 0` (Corollary 9).

## Source correspondence

* RKHS local norm, posterior variance contraction, uniform covariance contraction, and `L^2`
  `2`-Wasserstein contraction (Section 6.2, Proposition 7, Corollary 8, Corollary 9):
  `rkhsLocalSqNormInf`, `approxPosteriorKernel`,
  `cov_decoupledUpdate_bayesianLinearModel_eq_approxPosteriorKernel`,
  `mean_decoupledUpdate_bayesianLinearModel_eq_gpCondMean`, `norm_kerFun_sub_weightFun_sq`,
  `posterior_var_contraction_le`, `tendsto_posterior_cov_uniform`,
  `wassersteinEDist_continuousToLp_dirac_zero_eq`, `tendsto_wasserstein_L2_posterior`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace Matrix

namespace Papers.arxiv_2011_04026

section PosteriorContraction

/-- Infimum of squared RKHS norms `‖ψ‖^2` over functions `ψ : H` agreeing with `f` on `s`. -/
noncomputable def rkhsLocalSqNormInf (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {X : Type*} [RKHS ℝ H X ℝ] (s : Set X) (f : X → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ ψ : H, (∀ x ∈ s, ψ x = f x) ∧ r = ‖ψ‖ ^ 2}

/-- Defining formula for `rkhsLocalSqNormInf`. -/
theorem rkhsLocalSqNormInf_def (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {X : Type*} [RKHS ℝ H X ℝ] (s : Set X) (f : X → ℝ) :
    rkhsLocalSqNormInf H s f =
      sInf {r : ℝ | ∃ ψ : H, (∀ x ∈ s, ψ x = f x) ∧ r = ‖ψ‖ ^ 2} := rfl

/-- `rkhsLocalSqNormInf` is nonnegative whenever `f` agrees on `s` with at least one element of
`H`. -/
theorem rkhsLocalSqNormInf_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {X : Type*} [RKHS ℝ H X ℝ] {s : Set X} {f : X → ℝ}
    (hf : ∃ ψ : H, ∀ x ∈ s, ψ x = f x) :
    0 ≤ rkhsLocalSqNormInf H s f := by
  obtain ⟨ψ, hψ⟩ := hf
  exact le_csInf ⟨‖ψ‖ ^ 2, ψ, hψ, rfl⟩ fun _ ⟨ψ', _, hq⟩ ↦ hq ▸ sq_nonneg ‖ψ'‖

/-- Posterior covariance kernel of a standard normal Bayesian linear model with feature map `φ`
updated via the canonical weights `weightFun k xn`. -/
noncomputable def approxPosteriorKernel {X : Type*} {n ℓ : ℕ} (k : X → X → ℝ)
    (φ : Fin ℓ → X → ℝ) (xn : Fin n → X) (x x' : X) : ℝ :=
  ∑ i : Fin ℓ,
    (φ i x - ∑ j : Fin n, weightFun k xn x j * φ i (xn j)) *
      (φ i x' - ∑ j : Fin n, weightFun k xn x' j * φ i (xn j))

/-- Defining formula for `approxPosteriorKernel`. -/
theorem approxPosteriorKernel_def {X : Type*} {n ℓ : ℕ} (k : X → X → ℝ)
    (φ : Fin ℓ → X → ℝ) (xn : Fin n → X) (x x' : X) :
    approxPosteriorKernel k φ xn x x' =
      ∑ i : Fin ℓ,
        (φ i x - ∑ j : Fin n, weightFun k xn x j * φ i (xn j)) *
          (φ i x' - ∑ j : Fin n, weightFun k xn x' j * φ i (xn j)) :=
  rfl

/-- Diagonal entries of `approxPosteriorKernel` are nonnegative. -/
theorem approxPosteriorKernel_diag_nonneg {X : Type*} {n ℓ : ℕ} (k : X → X → ℝ)
    (φ : Fin ℓ → X → ℝ) (xn : Fin n → X) (x : X) :
    0 ≤ approxPosteriorKernel k φ xn x x :=
  Finset.sum_nonneg fun i _ ↦ by
    simpa only [sq] using sq_nonneg (φ i x - ∑ j : Fin n, weightFun k xn x j * φ i (xn j))

private lemma memLp_eval_of_hasLaw_multivariateGaussian {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {P : Measure Ω} {Z : Ω → EuclideanSpace ℝ ι}
    {m : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hZ : HasLaw Z (multivariateGaussian m S) P) (i : ι) :
    MemLp (fun ω ↦ Z ω i) 2 P :=
  hZ.memLp_fun_comp
    ((IsGaussian.memLp_two_id (μ := multivariateGaussian m S)).continuousLinearMap_comp
      (EuclideanSpace.proj (𝕜 := ℝ) i))

private lemma integral_eval_of_hasLaw_multivariateGaussian {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {P : Measure Ω} {Z : Ω → EuclideanSpace ℝ ι}
    {m : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hZ : HasLaw Z (multivariateGaussian m S) P) (i : ι) :
    ∫ ω, Z ω i ∂P = m i := by
  have hf : AEStronglyMeasurable (fun x : EuclideanSpace ℝ ι ↦ x i)
      (multivariateGaussian m S) := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aestronglyMeasurable
  exact (hZ.integral_comp hf).trans (TauCeti.Probability.integral_eval_multivariateGaussian m S i)

private lemma cov_eval_of_hasLaw_multivariateGaussian {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {P : Measure Ω} {Z : Ω → EuclideanSpace ℝ ι}
    {m : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (hZ : HasLaw Z (multivariateGaussian m S) P) (i j : ι) :
    cov[fun ω ↦ Z ω i, fun ω ↦ Z ω j; P] = S i j := by
  have hi : AEMeasurable (fun x : EuclideanSpace ℝ ι ↦ x i) (multivariateGaussian m S) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aemeasurable
  have hj : AEMeasurable (fun x : EuclideanSpace ℝ ι ↦ x j) (multivariateGaussian m S) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.aemeasurable
  exact (hZ.covariance_fun_comp hi hj).trans (covariance_eval_multivariateGaussian hS i j)

private lemma memLp_bayesianLinearModel_std {X Ω : Type*} [MeasurableSpace Ω] {ℓ : ℕ}
    {P : Measure Ω} (φ : Fin ℓ → X → ℝ) {w : Ω → EuclideanSpace ℝ (Fin ℓ)}
    (hw : HasLaw w (multivariateGaussian 0 (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ)) P) (x : X) :
    MemLp (bayesianLinearModel φ w x) 2 P := by
  have h1 := bayesianLinearModel_std_hasLaw_eval φ hw (fun _ : Fin 1 ↦ x)
  exact memLp_eval_of_hasLaw_multivariateGaussian h1 0

private lemma integral_bayesianLinearModel_std {X Ω : Type*} [MeasurableSpace Ω] {ℓ : ℕ}
    {P : Measure Ω} (φ : Fin ℓ → X → ℝ) {w : Ω → EuclideanSpace ℝ (Fin ℓ)}
    (hw : HasLaw w (multivariateGaussian 0 (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ)) P) (x : X) :
    ∫ ω, bayesianLinearModel φ w x ω ∂P = 0 := by
  have h1 := bayesianLinearModel_std_hasLaw_eval φ hw (fun _ : Fin 1 ↦ x)
  simpa using integral_eval_of_hasLaw_multivariateGaussian h1 0

private lemma cov_bayesianLinearModel_std {X Ω : Type*} [MeasurableSpace Ω] {ℓ : ℕ}
    {P : Measure Ω} (φ : Fin ℓ → X → ℝ) {w : Ω → EuclideanSpace ℝ (Fin ℓ)}
    (hw : HasLaw w (multivariateGaussian 0 (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ)) P) (x x' : X) :
    cov[bayesianLinearModel φ w x, bayesianLinearModel φ w x'; P] =
      stdBayesianLinearKernel φ x x' := by
  let xs : Fin 2 → X := ![x, x']
  let Φ : Matrix (Fin 2) (Fin ℓ) ℝ := Matrix.of fun r i ↦ φ i (xs r)
  have hpsd : (Matrix.of fun r s : Fin 2 ↦ stdBayesianLinearKernel φ (xs r) (xs s)).PosSemidef := by
    have heq : (Matrix.of fun r s : Fin 2 ↦ stdBayesianLinearKernel φ (xs r) (xs s)) =
        Φ * (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) * Φᵀ := by
      ext r s
      simp [Φ, stdBayesianLinearKernel_def, Matrix.mul_apply]
    rw [heq]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.PosSemidef.one (n := Fin ℓ) (R := ℝ)).mul_mul_conjTranspose_same Φ
  have hlaw := bayesianLinearModel_std_hasLaw_eval φ hw xs
  simpa [xs] using cov_eval_of_hasLaw_multivariateGaussian hpsd hlaw 0 1

/-- For a standard-normal Bayesian linear model `\tilde{f}(x) = \sum_{i=1}^\ell w_i \phi_i(x)`
with `w \sim \mathcal{N}(0, I)`, the decoupled pathwise update with canonical weights
`weightFun k xn` has posterior covariance kernel `approxPosteriorKernel k φ xn`. -/
theorem cov_decoupledUpdate_bayesianLinearModel_eq_approxPosteriorKernel
    {X Ω : Type*} [MeasurableSpace Ω] {n ℓ : ℕ} {P : Measure Ω}
    (k : X → X → ℝ) (φ : Fin ℓ → X → ℝ) (xn : Fin n → X) (y : EuclideanSpace ℝ (Fin n))
    {w : Ω → EuclideanSpace ℝ (Fin ℓ)}
    (hw : HasLaw w (multivariateGaussian 0 (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ)) P)
    (x x' : X) :
    cov[fun ω ↦ bayesianLinearModel φ w x ω +
          ∑ j : Fin n, weightFun k xn x j * (y.ofLp j - bayesianLinearModel φ w (xn j) ω),
        fun ω ↦ bayesianLinearModel φ w x' ω +
          ∑ j : Fin n, weightFun k xn x' j * (y.ofLp j - bayesianLinearModel φ w (xn j) ω); P] =
      approxPosteriorKernel k φ xn x x' := by
  have : IsProbabilityMeasure P := hw.isProbabilityMeasure
  rw [cov_decoupledUpdate_eq (memLp_bayesianLinearModel_std φ hw)
    (cov_bayesianLinearModel_std φ hw) (weightFun k xn) xn y x x']
  simp only [approxPosteriorKernel_def, stdBayesianLinearKernel_def]
  have h1 : ∑ j : Fin n, (∑ i : Fin ℓ, φ i x * φ i (xn j)) * weightFun k xn x' j =
      ∑ i : Fin ℓ, φ i x * (∑ j : Fin n, weightFun k xn x' j * φ i (xn j)) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : ∑ j : Fin n, weightFun k xn x j * (∑ i : Fin ℓ, φ i (xn j) * φ i x') =
      ∑ i : Fin ℓ, (∑ j : Fin n, weightFun k xn x j * φ i (xn j)) * φ i x' := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have h3 : ∑ j : Fin n, ∑ r : Fin n,
      weightFun k xn x j * (∑ i : Fin ℓ, φ i (xn j) * φ i (xn r)) * weightFun k xn x' r =
      ∑ i : Fin ℓ, (∑ j : Fin n, weightFun k xn x j * φ i (xn j)) *
        (∑ r : Fin n, weightFun k xn x' r * φ i (xn r)) := by
    calc
      ∑ j : Fin n, ∑ r : Fin n,
          weightFun k xn x j * (∑ i : Fin ℓ, φ i (xn j) * φ i (xn r)) * weightFun k xn x' r
        = ∑ j : Fin n, ∑ r : Fin n, ∑ i : Fin ℓ,
            (weightFun k xn x j * φ i (xn j)) * (weightFun k xn x' r * φ i (xn r)) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ j : Fin n, ∑ i : Fin ℓ, ∑ r : Fin n,
            (weightFun k xn x j * φ i (xn j)) * (weightFun k xn x' r * φ i (xn r)) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i : Fin ℓ, ∑ j : Fin n, ∑ r : Fin n,
            (weightFun k xn x j * φ i (xn j)) * (weightFun k xn x' r * φ i (xn r)) :=
          Finset.sum_comm
      _ = ∑ i : Fin ℓ, (∑ j : Fin n, weightFun k xn x j * φ i (xn j)) *
            (∑ r : Fin n, weightFun k xn x' r * φ i (xn r)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
  rw [h1, h2, h3]
  simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib]
  ring

/-- For a symmetric kernel `k` and standard-normal Bayesian linear model, the decoupled pathwise
update has posterior mean `gpCondMean 0 k xn y x`, matching the exact posterior mean of a centered
Gaussian process `f \sim \mathcal{GP}(0, k)`. -/
theorem mean_decoupledUpdate_bayesianLinearModel_eq_gpCondMean
    {X Ω : Type*} [MeasurableSpace Ω] {n ℓ : ℕ} {P : Measure Ω}
    {k : X → X → ℝ} (hk_symm : ∀ x x', k x x' = k x' x)
    (φ : Fin ℓ → X → ℝ) (xn : Fin n → X) (y : EuclideanSpace ℝ (Fin n))
    {w : Ω → EuclideanSpace ℝ (Fin ℓ)}
    (hw : HasLaw w (multivariateGaussian 0 (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ)) P) (x : X) :
    (∫ ω, (bayesianLinearModel φ w x ω +
        ∑ j : Fin n, weightFun k xn x j * (y.ofLp j - bayesianLinearModel φ w (xn j) ω)) ∂P) =
      gpCondMean 0 k xn y x := by
  have : IsProbabilityMeasure P := hw.isProbabilityMeasure
  have hint_x : Integrable (bayesianLinearModel φ w x) P :=
    (memLp_bayesianLinearModel_std φ hw x).integrable (by simp)
  have hint_j (j : Fin n) :
      Integrable (fun ω ↦ weightFun k xn x j * (y.ofLp j - bayesianLinearModel φ w (xn j) ω)) P :=
    ((integrable_const (y.ofLp j)).sub
      ((memLp_bayesianLinearModel_std φ hw (xn j)).integrable (by simp))).const_mul _
  have hint_sum :
      Integrable (fun ω ↦ ∑ j : Fin n,
        weightFun k xn x j * (y.ofLp j - bayesianLinearModel φ w (xn j) ω)) P := by
    have hsum_eq :
        (fun ω ↦ ∑ j : Fin n, weightFun k xn x j * (y.ofLp j - bayesianLinearModel φ w (xn j) ω)) =
        ∑ j : Fin n, fun ω ↦
          weightFun k xn x j * (y.ofLp j - bayesianLinearModel φ w (xn j) ω) := by
      ext ω; simp
    rw [hsum_eq]
    exact (memLp_finsetSum' Finset.univ fun j _ ↦
      ((memLp_const (y.ofLp j)).sub
        (memLp_bayesianLinearModel_std φ hw (xn j))).const_mul _).integrable (by simp)
  have hint_eq :
      (∫ ω, (∑ j : Fin n,
          weightFun k xn x j * (y.ofLp j - bayesianLinearModel φ w (xn j) ω)) ∂P) =
        ∑ j : Fin n, ∫ ω,
          weightFun k xn x j * (y.ofLp j - bayesianLinearModel φ w (xn j) ω) ∂P := by
    have hgen (s : Finset (Fin n)) :
        (∫ ω, (∑ j ∈ s,
            weightFun k xn x j * (y.ofLp j - bayesianLinearModel φ w (xn j) ω)) ∂P) =
          ∑ j ∈ s, ∫ ω,
            weightFun k xn x j * (y.ofLp j - bayesianLinearModel φ w (xn j) ω) ∂P := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have hs_int :
            Integrable (fun ω ↦ ∑ j ∈ s,
              weightFun k xn x j * (y.ofLp j - bayesianLinearModel φ w (xn j) ω)) P := by
          have heq :
              (fun ω ↦ ∑ j ∈ s,
                weightFun k xn x j * (y.ofLp j - bayesianLinearModel φ w (xn j) ω)) =
              ∑ j ∈ s, fun ω ↦
                weightFun k xn x j * (y.ofLp j - bayesianLinearModel φ w (xn j) ω) := by
            ext ω; simp
          rw [heq]
          exact (memLp_finsetSum' s fun j _ ↦
            ((memLp_const (y.ofLp j)).sub
              (memLp_bayesianLinearModel_std φ hw (xn j))).const_mul _).integrable (by simp)
        simp_rw [Finset.sum_insert ha]
        rw [integral_add (hint_j a) hs_int, ih]
    exact hgen Finset.univ
  rw [integral_add hint_x hint_sum, integral_bayesianLinearModel_std φ hw x, zero_add, hint_eq]
  have hterm (j : Fin n) :
      (∫ ω, weightFun k xn x j * (y.ofLp j - bayesianLinearModel φ w (xn j) ω) ∂P) =
        weightFun k xn x j * y.ofLp j := by
    rw [integral_const_mul, integral_sub (integrable_const _)
      ((memLp_bayesianLinearModel_std φ hw (xn j)).integrable (by simp)),
      integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul,
      integral_bayesianLinearModel_std φ hw (xn j), sub_zero]
  simp_rw [hterm]
  have hK_tr : (gramMatrix k xn)ᵀ = gramMatrix k xn := by ext i j; exact hk_symm (xn j) (xn i)
  have hKinv_symm : ∀ i j : Fin n, (gramMatrix k xn)⁻¹ i j = (gramMatrix k xn)⁻¹ j i := fun i j ↦
    congrFun (congrFun (by rw [Matrix.transpose_nonsing_inv, hK_tr] :
      (gramMatrix k xn)⁻¹ᵀ = (gramMatrix k xn)⁻¹) j) i
  simp only [gpCondMean_def, Pi.zero_apply, zero_add, sub_zero, weightFun_def, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hk_symm x (xn i), hKinv_symm j i]; ring

private lemma inner_kerFun_one_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {X : Type*} [RKHS ℝ H X ℝ] {k : X → X → ℝ}
    (hk_rkhs : ∀ x y, RKHS.kernel H x y 1 = k x y) (x y : X) :
    inner ℝ (RKHS.kerFun H x 1) (RKHS.kerFun H y 1) = k x y := by
  rw [real_inner_comm, ← RKHS.kernel_inner, hk_rkhs, real_inner_comm, RCLike.inner_apply,
    conj_trivial, mul_one]

private lemma inner_kerFun_sub_weightFun_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Type*} [RKHS ℝ H X ℝ] {n : ℕ}
    {k : X → X → ℝ} (hk_rkhs : ∀ x y, RKHS.kernel H x y 1 = k x y)
    {xn : Fin n → X} (hK : (gramMatrix k xn).PosDef) (x x' : X) :
    inner ℝ (RKHS.kerFun H x 1 - ∑ j : Fin n, weightFun k xn x j • RKHS.kerFun H (xn j) 1)
      (RKHS.kerFun H x' 1 - ∑ j : Fin n, weightFun k xn x' j • RKHS.kerFun H (xn j) 1) =
    gpCondKernel k xn x x' := by
  have hsymm : ∀ a b : X, k a b = k b a := fun a b ↦ by
    rw [← inner_kerFun_one_eq hk_rkhs a b, ← inner_kerFun_one_eq hk_rkhs b a, real_inner_comm]
  simp only [inner_sub_left, inner_sub_right, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real, inner_kerFun_one_eq hk_rkhs, mul_sub,
    Finset.sum_sub_distrib, Finset.mul_sum]
  have hlin :
      k x x' - ∑ i : Fin n, weightFun k xn x i * k (xn i) x' -
        (∑ j : Fin n, weightFun k xn x' j * k x (xn j) -
          ∑ j : Fin n, ∑ i : Fin n,
            weightFun k xn x' j * (weightFun k xn x i * k (xn i) (xn j))) =
      k x x' - ∑ j : Fin n, k x (xn j) * weightFun k xn x' j -
        ∑ i : Fin n, weightFun k xn x i * k (xn i) x' +
        ∑ i : Fin n, ∑ j : Fin n,
          weightFun k xn x i * weightFun k xn x' j * k (xn i) (xn j) := by
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun j i ↦ weightFun k xn x' j * (weightFun k xn x i * k (xn i) (xn j)))]
    simp_rw [show ∀ j : Fin n, weightFun k xn x' j * k x (xn j) =
      k x (xn j) * weightFun k xn x' j from fun _ ↦ by ring,
      show ∀ i j : Fin n,
        weightFun k xn x' j * (weightFun k xn x i * k (xn i) (xn j)) =
        weightFun k xn x i * weightFun k xn x' j * k (xn i) (xn j) from fun _ _ ↦ by ring]
    ring
  rw [hlin]
  exact sum_weightFun_quad_eq hsymm hK x x'

/-- Exact RKHS norm identity for the canonical kernel interpolation residual:
`‖k(·, x) - \sum_j \xi_j(x) k(·, x_j)‖_{H_k}^2 = k^{(f \mid \mathbf{y})}(x, x)`. -/
theorem norm_kerFun_sub_weightFun_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {X : Type*} [RKHS ℝ H X ℝ] {n : ℕ} {k : X → X → ℝ}
    (hk_rkhs : ∀ x y, RKHS.kernel H x y 1 = k x y)
    {xn : Fin n → X} (hK : (gramMatrix k xn).PosDef) (x : X) :
    ‖RKHS.kerFun H x 1 - ∑ j : Fin n, weightFun k xn x j • RKHS.kerFun H (xn j) 1‖ ^ 2 =
      gpCondKernel k xn x x := by
  rw [← real_inner_self_eq_norm_sq]; exact inner_kerFun_sub_weightFun_eq hk_rkhs hK x x

/-- **Posterior variance contraction**: if each feature `φ i` agrees on `s` with an
element of the RKHS `H`, the training points lie in `s`, and the exact posterior variance satisfies
`gpCondKernel k xn x x ≤ ε` on `s`, then the approximate posterior variance satisfies
`|approxPosteriorKernel k φ xn x x| ≤ C₄ ε` on `s`, where
`C₄ = \ell \sup_i \inf \{‖ψ‖_H^2 : ψ|_s = φ_i|_s\}`. -/
theorem posterior_var_contraction_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {X : Type*} [RKHS ℝ H X ℝ] {n ℓ : ℕ} {k : X → X → ℝ}
    (hk_rkhs : ∀ x y, RKHS.kernel H x y 1 = k x y)
    {s : Set X} {φ : Fin ℓ → X → ℝ} (hφ_loc : ∀ i : Fin ℓ, ∃ ψ : H, ∀ x ∈ s, ψ x = φ i x)
    {xn : Fin n → X} (hxn : ∀ j : Fin n, xn j ∈ s) (hK : (gramMatrix k xn).PosDef)
    {ε : ℝ} (hε_nonneg : 0 ≤ ε) (hε : ∀ x ∈ s, gpCondKernel k xn x x ≤ ε)
    {x : X} (hx : x ∈ s) :
    |approxPosteriorKernel k φ xn x x| ≤
      ((ℓ : ℝ) * (⨆ i : Fin ℓ, rkhsLocalSqNormInf H s (φ i))) * ε := by
  rw [abs_of_nonneg (approxPosteriorKernel_diag_nonneg k φ xn x)]
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · simp [approxPosteriorKernel]
  · have : Nonempty (Fin ℓ) := ⟨⟨0, hℓ⟩⟩
    let u : H := RKHS.kerFun H x 1 - ∑ j : Fin n, weightFun k xn x j • RKHS.kerFun H (xn j) 1
    have hu_sq : ‖u‖ ^ 2 = gpCondKernel k xn x x := norm_kerFun_sub_weightFun_sq hk_rkhs hK x
    have hcomp_bound (i : Fin ℓ) :
        (φ i x - ∑ j : Fin n, weightFun k xn x j * φ i (xn j)) ^ 2 ≤
          rkhsLocalSqNormInf H s (φ i) * ε := by
      have h_all_ψ : ∀ ψ : H, (∀ z ∈ s, ψ z = φ i z) →
          (φ i x - ∑ j : Fin n, weightFun k xn x j * φ i (xn j)) ^ 2 ≤ ε * ‖ψ‖ ^ 2 := by
        intro ψ hψ
        have hrepr : φ i x - ∑ j : Fin n, weightFun k xn x j * φ i (xn j) = inner ℝ u ψ := by
          conv_lhs => arg 1; rw [← hψ x hx]
          simp_rw [show ∀ j : Fin n, weightFun k xn x j * φ i (xn j) =
            weightFun k xn x j * ψ (xn j) from fun j ↦ by rw [hψ (xn j) (hxn j)]]
          simp only [u, inner_sub_left, sum_inner, inner_smul_left,
            RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one]
        have hsq1 : (φ i x - ∑ j : Fin n, weightFun k xn x j * φ i (xn j)) ^ 2 ≤
            (‖u‖ * ‖ψ‖) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (hrepr ▸ abs_real_inner_le_norm u ψ) 2
        calc
          (φ i x - ∑ j : Fin n, weightFun k xn x j * φ i (xn j)) ^ 2
            ≤ ‖u‖ ^ 2 * ‖ψ‖ ^ 2 := by
                linarith [show (‖u‖ * ‖ψ‖) ^ 2 = ‖u‖ ^ 2 * ‖ψ‖ ^ 2 by ring]
          _ = gpCondKernel k xn x x * ‖ψ‖ ^ 2 := by rw [hu_sq]
          _ ≤ ε * ‖ψ‖ ^ 2 := mul_le_mul_of_nonneg_right (hε x hx) (sq_nonneg _)
      rcases hε_nonneg.eq_or_lt with rfl | hε_pos
      · obtain ⟨ψ₀, hψ₀⟩ := hφ_loc i
        have h0 := h_all_ψ ψ₀ hψ₀
        rw [zero_mul] at h0
        simp [le_antisymm h0 (sq_nonneg _)]
      · refine (div_le_iff₀ hε_pos).mp ?_
        obtain ⟨ψ₀, hψ₀⟩ := hφ_loc i
        have hmem₀ : ‖ψ₀‖ ^ 2 ∈ {r : ℝ | ∃ ψ : H, (∀ z ∈ s, ψ z = φ i z) ∧ r = ‖ψ‖ ^ 2} :=
          ⟨ψ₀, hψ₀, rfl⟩
        refine le_csInf ⟨‖ψ₀‖ ^ 2, hmem₀⟩ ?_
        rintro r ⟨ψ, hψ, rfl⟩
        exact (div_le_iff₀ hε_pos).mpr ((h_all_ψ ψ hψ).trans_eq (mul_comm _ _))
    let M_rkhs : ℝ := ⨆ i : Fin ℓ, rkhsLocalSqNormInf H s (φ i)
    simp only [approxPosteriorKernel_def, ← sq]
    calc
      ∑ i : Fin ℓ, (φ i x - ∑ j : Fin n, weightFun k xn x j * φ i (xn j)) ^ 2
        ≤ ∑ i : Fin ℓ, rkhsLocalSqNormInf H s (φ i) * ε :=
          Finset.sum_le_sum fun i _ ↦ hcomp_bound i
      _ ≤ ∑ _ : Fin ℓ, M_rkhs * ε := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ hε_nonneg
          exact le_ciSup (Finite.bddAbove_range fun i : Fin ℓ ↦ rkhsLocalSqNormInf H s (φ i)) i
      _ = ((ℓ : ℝ) * M_rkhs) * ε := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring

/-- Every function `φ` agreeing on `s` with an element of an RKHS `H` whose kernel is continuous on
`s × s` is itself continuous on `s`. -/
theorem continuous_on_subtype_of_rkhs_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {X : Type*} [TopologicalSpace X] [RKHS ℝ H X ℝ]
    {k : X → X → ℝ} (hk_rkhs : ∀ x y, RKHS.kernel H x y 1 = k x y)
    {s : Set X} (hk_cont : Continuous (fun p : s × s ↦ k p.1.1 p.2.1))
    {f : X → ℝ} (hf_loc : ∃ ψ : H, ∀ x ∈ s, ψ x = f x) :
    Continuous (fun x : s ↦ f x.1) := by
  obtain ⟨ψ, hψ⟩ := hf_loc
  have hker_diff (x y : X) :
      ‖RKHS.kerFun H x 1 - RKHS.kerFun H y 1‖ ^ 2 = k x x - k y x - k x y + k y y := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, inner_kerFun_one_eq hk_rkhs]
    ring
  have hker_cont : Continuous (fun x : s ↦ RKHS.kerFun H x.1 1) := by
    refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have hsq_tendsto :
        Tendsto (fun x : s ↦ k x.1 x.1 - k x₀.1 x.1 - k x.1 x₀.1 + k x₀.1 x₀.1) (𝓝 x₀) (𝓝 0) := by
      have hc : Continuous (fun x : s ↦ k x.1 x.1 - k x₀.1 x.1 - k x.1 x₀.1 + k x₀.1 x₀.1) :=
        (((hk_cont.comp (continuous_id.prodMk continuous_id)).sub
            (hk_cont.comp ((continuous_const (y := x₀)).prodMk continuous_id))).sub
          (hk_cont.comp (continuous_id.prodMk (continuous_const (y := x₀))))).add continuous_const
      simpa [sub_self, zero_add] using hc.tendsto x₀
    have hsqrt := hsq_tendsto.sqrt
    rw [Real.sqrt_zero] at hsqrt
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun x ↦ ?_) hsqrt
    rw [← hker_diff x.1 x₀.1, Real.sqrt_sq (norm_nonneg _)]
  have heq : (fun x : s ↦ f x.1) = fun x : s ↦ inner ℝ (RKHS.kerFun H x.1 1) ψ := by
    funext x
    rw [← hψ x.1 x.2, RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one]
  rw [heq]
  exact hker_cont.inner continuous_const

private lemma continuous_gpCondKernel_diag {X : Type*} [TopologicalSpace X] {n : ℕ}
    {k : X → X → ℝ} {s : Set X} (hk_cont : Continuous (fun p : s × s ↦ k p.1.1 p.2.1))
    {xn : Fin n → X} (hxn : ∀ j : Fin n, xn j ∈ s) :
    Continuous (fun x : s ↦ gpCondKernel k xn x.1 x.1) := by
  let xn_s : Fin n → s := fun j ↦ ⟨xn j, hxn j⟩
  simp only [gpCondKernel_def]
  have hsum : Continuous (fun x : s ↦
      ∑ i : Fin n, ∑ j : Fin n, k x.1 (xn i) * (gramMatrix k xn)⁻¹ i j * k (xn j) x.1) := by
    refine continuous_finsetSum Finset.univ fun i _ ↦
      continuous_finsetSum Finset.univ fun j _ ↦ ?_
    have h1 : Continuous (fun x : s ↦ k x.1 (xn i)) :=
      hk_cont.comp (continuous_id.prodMk (continuous_const (y := xn_s i)))
    have h2 : Continuous (fun x : s ↦ k (xn j) x.1) :=
      hk_cont.comp ((continuous_const (y := xn_s j)).prodMk continuous_id)
    exact (h1.mul continuous_const).mul h2
  exact (hk_cont.comp (continuous_id.prodMk continuous_id)).sub hsum

private lemma rkhsLocalSup_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {X : Type*} [RKHS ℝ H X ℝ] {ℓ : ℕ} {s : Set X} {φ : Fin ℓ → X → ℝ}
    (hφ_loc : ∀ i : Fin ℓ, ∃ ψ : H, ∀ x ∈ s, ψ x = φ i x) :
    0 ≤ (ℓ : ℝ) * (⨆ i : Fin ℓ, rkhsLocalSqNormInf H s (φ i)) := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · simp
  · have : Nonempty (Fin ℓ) := ⟨⟨0, hℓ⟩⟩
    have hb : BddAbove (Set.range fun i : Fin ℓ ↦ rkhsLocalSqNormInf H s (φ i)) :=
      Finite.bddAbove_range _
    exact mul_nonneg (Nat.cast_nonneg ℓ)
      ((rkhsLocalSqNormInf_nonneg (hφ_loc ⟨0, hℓ⟩)).trans (le_ciSup hb ⟨0, hℓ⟩))

private lemma continuous_posterior_cov_err {X : Type*} [TopologicalSpace X] {n ℓ : ℕ}
    {k : X → X → ℝ} {s : Set X} (hk_cont : Continuous (fun p : s × s ↦ k p.1.1 p.2.1))
    {φ : Fin ℓ → X → ℝ} (hφ_cont : ∀ i : Fin ℓ, Continuous (fun x : s ↦ φ i x.1))
    {xn : Fin n → X} (hxn : ∀ j : Fin n, xn j ∈ s) :
    Continuous (fun p : s × s ↦
      |approxPosteriorKernel k φ xn p.1.1 p.2.1 - gpCondKernel k xn p.1.1 p.2.1|) := by
  let xn_s : Fin n → s := fun j ↦ ⟨xn j, hxn j⟩
  simp only [approxPosteriorKernel_def, gpCondKernel_def, weightFun_def]
  have h1_sum : Continuous (fun p : s × s ↦
      ∑ i : Fin ℓ,
        (φ i p.1.1 - ∑ j : Fin n,
            (∑ r : Fin n, (gramMatrix k xn)⁻¹ j r * k (xn r) p.1.1) * φ i (xn j)) *
        (φ i p.2.1 - ∑ j : Fin n,
            (∑ r : Fin n, (gramMatrix k xn)⁻¹ j r * k (xn r) p.2.1) * φ i (xn j))) := by
    refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
    have hw (z : s × s → s) (hz : Continuous z) :
        Continuous (fun p : s × s ↦ ∑ j : Fin n,
          (∑ r : Fin n, (gramMatrix k xn)⁻¹ j r * k (xn r) (z p).1) * φ i (xn j)) := by
      refine continuous_finsetSum Finset.univ fun j _ ↦ ?_
      have hr : Continuous (fun p : s × s ↦
          ∑ r : Fin n, (gramMatrix k xn)⁻¹ j r * k (xn r) (z p).1) := by
        refine continuous_finsetSum Finset.univ fun r _ ↦
          continuous_const.mul (hk_cont.comp ((continuous_const (y := xn_s r)).prodMk hz))
      exact hr.mul continuous_const
    exact (((hφ_cont i).comp continuous_fst).sub (hw Prod.fst continuous_fst)).mul
      (((hφ_cont i).comp continuous_snd).sub (hw Prod.snd continuous_snd))
  have h2_sum : Continuous (fun p : s × s ↦
      ∑ i : Fin n, ∑ j : Fin n,
        k p.1.1 (xn i) * (gramMatrix k xn)⁻¹ i j * k (xn j) p.2.1) := by
    refine continuous_finsetSum Finset.univ fun i _ ↦
      continuous_finsetSum Finset.univ fun j _ ↦ ?_
    exact ((hk_cont.comp (continuous_fst.prodMk (continuous_const (y := xn_s i)))).mul
      continuous_const).mul
      (hk_cont.comp ((continuous_const (y := xn_s j)).prodMk continuous_snd))
  exact (h1_sum.sub (hk_cont.sub h2_sum)).abs

/-- **Uniform posterior covariance convergence**: when each basis function `φ i` lies
locally in the RKHS `H`, if the supremum of the exact posterior variance on `s` converges to `0`,
then the supremum error between the approximate and exact posterior covariance kernels on `s × s`
converges to `0`. -/
theorem tendsto_posterior_cov_uniform {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {X : Type*} [TopologicalSpace X] [RKHS ℝ H X ℝ] {ℓ : ℕ}
    {k : X → X → ℝ} (hk_rkhs : ∀ x y, RKHS.kernel H x y 1 = k x y)
    {s : Set X} [CompactSpace s]
    (hk_cont : Continuous (fun p : s × s ↦ k p.1.1 p.2.1))
    {φ : Fin ℓ → X → ℝ} (hφ_loc : ∀ i : Fin ℓ, ∃ ψ : H, ∀ x ∈ s, ψ x = φ i x)
    {ι : Type*} {l : Filter ι} {n : ι → ℕ} {xn : (m : ι) → Fin (n m) → X}
    (hxn : ∀ m (j : Fin (n m)), xn m j ∈ s)
    (hK : ∀ m, (gramMatrix k (xn m)).PosDef)
    (h_var : Tendsto (fun m ↦ ⨆ x : s, gpCondKernel k (xn m) x.1 x.1) l (𝓝 0)) :
    Tendsto
      (fun m ↦ ⨆ p : s × s,
        |approxPosteriorKernel k φ (xn m) p.1.1 p.2.1 - gpCondKernel k (xn m) p.1.1 p.2.1|)
      l (𝓝 0) := by
  have hφ_cont : ∀ i : Fin ℓ, Continuous (fun x : s ↦ φ i x.1) := fun i ↦
    continuous_on_subtype_of_rkhs_local hk_rkhs hk_cont (hφ_loc i)
  let C₄ : ℝ := (ℓ : ℝ) * (⨆ i : Fin ℓ, rkhsLocalSqNormInf H s (φ i))
  have hC₄_nonneg : 0 ≤ C₄ := rkhsLocalSup_nonneg hφ_loc
  let ε : ι → ℝ := fun m ↦ ⨆ x : s, gpCondKernel k (xn m) x.1 x.1
  have hbound : ∀ m,
      0 ≤ (⨆ p : s × s,
        |approxPosteriorKernel k φ (xn m) p.1.1 p.2.1 - gpCondKernel k (xn m) p.1.1 p.2.1|) ∧
      (⨆ p : s × s,
        |approxPosteriorKernel k φ (xn m) p.1.1 p.2.1 - gpCondKernel k (xn m) p.1.1 p.2.1|) ≤
        (C₄ + 1) * ε m := by
    intro m
    rcases isEmpty_or_nonempty s with hemp | hne
    · have hemp_prod : IsEmpty (s × s) := ⟨fun p ↦ hemp.false p.1⟩
      simp [ε]
    · have : Nonempty s := hne
      have : Nonempty (s × s) := ⟨(hne.some, hne.some)⟩
      have hdiag_cont := continuous_gpCondKernel_diag hk_cont (hxn m)
      have hdiag_bdd : BddAbove (Set.range fun x : s ↦ gpCondKernel k (xn m) x.1 x.1) := by
        simpa only [Set.image_univ] using (isCompact_univ.image hdiag_cont).bddAbove
      have hdiag_le_ε (x : s) : gpCondKernel k (xn m) x.1 x.1 ≤ ε m := le_ciSup hdiag_bdd x
      have hε_nonneg : 0 ≤ ε m :=
        (by rw [← norm_kerFun_sub_weightFun_sq hk_rkhs (hK m) hne.some.1]; exact sq_nonneg _ :
          0 ≤ gpCondKernel k (xn m) hne.some.1 hne.some.1).trans (hdiag_le_ε hne.some)
      have hpt_err (p : s × s) :
          |approxPosteriorKernel k φ (xn m) p.1.1 p.2.1 - gpCondKernel k (xn m) p.1.1 p.2.1| ≤
            (C₄ + 1) * ε m := by
        have happrox_le : |approxPosteriorKernel k φ (xn m) p.1.1 p.2.1| ≤ C₄ * ε m := by
          have ha1 := posterior_var_contraction_le hk_rkhs hφ_loc (hxn m) (hK m)
            hε_nonneg (fun z hz ↦ hdiag_le_ε ⟨z, hz⟩) p.1.2
          have ha2 := posterior_var_contraction_le hk_rkhs hφ_loc (hxn m) (hK m)
            hε_nonneg (fun z hz ↦ hdiag_le_ε ⟨z, hz⟩) p.2.2
          rw [abs_of_nonneg (approxPosteriorKernel_diag_nonneg k φ (xn m) p.1.1)] at ha1
          rw [abs_of_nonneg (approxPosteriorKernel_diag_nonneg k φ (xn m) p.2.1)] at ha2
          calc
            |approxPosteriorKernel k φ (xn m) p.1.1 p.2.1|
              ≤ ∑ i : Fin ℓ,
                  |(φ i p.1.1 - ∑ j : Fin (n m), weightFun k (xn m) p.1.1 j * φ i (xn m j)) *
                    (φ i p.2.1 - ∑ j : Fin (n m), weightFun k (xn m) p.2.1 j * φ i (xn m j))| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ i : Fin ℓ,
                  ((φ i p.1.1 - ∑ j : Fin (n m), weightFun k (xn m) p.1.1 j * φ i (xn m j)) ^ 2 +
                    (φ i p.2.1 - ∑ j : Fin (n m), weightFun k (xn m) p.2.1 j * φ i (xn m j)) ^ 2) /
                    2 := Finset.sum_le_sum fun i _ ↦ by
                rw [abs_mul]; nlinarith [sq_nonneg
                  (|φ i p.1.1 - ∑ j : Fin (n m), weightFun k (xn m) p.1.1 j * φ i (xn m j)| -
                    |φ i p.2.1 - ∑ j : Fin (n m), weightFun k (xn m) p.2.1 j * φ i (xn m j)|),
                  sq_abs (φ i p.1.1 - ∑ j : Fin (n m), weightFun k (xn m) p.1.1 j * φ i (xn m j)),
                  sq_abs (φ i p.2.1 - ∑ j : Fin (n m), weightFun k (xn m) p.2.1 j * φ i (xn m j))]
            _ = (approxPosteriorKernel k φ (xn m) p.1.1 p.1.1 +
                  approxPosteriorKernel k φ (xn m) p.2.1 p.2.1) / 2 := by
                simp only [approxPosteriorKernel_def, ← sq, ← Finset.sum_div,
                  ← Finset.sum_add_distrib]
            _ ≤ (C₄ * ε m + C₄ * ε m) / 2 := by gcongr
            _ = C₄ * ε m := by ring
        have hexact_le : |gpCondKernel k (xn m) p.1.1 p.2.1| ≤ ε m := by
          let u₁ : H := RKHS.kerFun H p.1.1 1 -
            ∑ j : Fin (n m), weightFun k (xn m) p.1.1 j • RKHS.kerFun H (xn m j) 1
          let u₂ : H := RKHS.kerFun H p.2.1 1 -
            ∑ j : Fin (n m), weightFun k (xn m) p.2.1 j • RKHS.kerFun H (xn m j) 1
          have hcs := abs_real_inner_le_norm u₁ u₂
          rw [inner_kerFun_sub_weightFun_eq hk_rkhs (hK m) p.1.1 p.2.1] at hcs
          calc
            |gpCondKernel k (xn m) p.1.1 p.2.1| ≤ ‖u₁‖ * ‖u₂‖ := hcs
            _ ≤ (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2) / 2 := by nlinarith [sq_nonneg (‖u₁‖ - ‖u₂‖)]
            _ = (gpCondKernel k (xn m) p.1.1 p.1.1 + gpCondKernel k (xn m) p.2.1 p.2.1) / 2 := by
                rw [norm_kerFun_sub_weightFun_sq hk_rkhs (hK m) p.1.1,
                  norm_kerFun_sub_weightFun_sq hk_rkhs (hK m) p.2.1]
            _ ≤ (ε m + ε m) / 2 := by linarith [hdiag_le_ε p.1, hdiag_le_ε p.2]
            _ = ε m := by ring
        exact (abs_sub _ _).trans ((add_le_add happrox_le hexact_le).trans_eq (by ring))
      have herr_bdd : BddAbove (Set.range fun p : s × s ↦
          |approxPosteriorKernel k φ (xn m) p.1.1 p.2.1 - gpCondKernel k (xn m) p.1.1 p.2.1|) := by
        simpa only [Set.image_univ] using
          (isCompact_univ.image (continuous_posterior_cov_err hk_cont hφ_cont (hxn m))).bddAbove
      exact ⟨(abs_nonneg _).trans (le_ciSup herr_bdd (hne.some, hne.some)), ciSup_le hpt_err⟩
  exact squeeze_zero (fun m ↦ (hbound m).1) (fun m ↦ (hbound m).2)
    (by simpa only [mul_zero] using h_var.const_mul (C₄ + 1))

private lemma comap_subtype_volume_univ_post {d : ℕ} {s : Set (EuclideanSpace ℝ (Fin d))}
    (hs : IsCompact s) :
    (MeasureTheory.volume.comap (Subtype.val : s → EuclideanSpace ℝ (Fin d))) Set.univ =
      MeasureTheory.volume s :=
  ((MeasurableEmbedding.subtype_coe hs.measurableSet).comap_apply
    MeasureTheory.volume Set.univ).trans (by simp)

/-- **Tonelli `L^2` second-moment identity**: for a sample-continuous centered random field
`Z : Ω → C(s, ℝ)` on a compact domain `s ⊆ ℝ^d` whose point evaluations are square-integrable
with variance `v x`, the `2`-Wasserstein distance in `L^2(s)` from the pushforward law of `Z` to
`Measure.dirac 0` equals `(∫⁻ x : s, ENNReal.ofReal (v x) ∂ν)^{1/2}`. -/
theorem wassersteinEDist_continuousToLp_dirac_zero_eq {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {s : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace s]
    (Z : Ω → C(s, ℝ))
    [MeasurableSpace (MeasureTheory.Lp ℝ 2
      (MeasureTheory.volume.comap (Subtype.val : s → EuclideanSpace ℝ (Fin d))))]
    [BorelSpace (MeasureTheory.Lp ℝ 2
      (MeasureTheory.volume.comap (Subtype.val : s → EuclideanSpace ℝ (Fin d))))]
    (hZ_meas : Measurable (fun q : Ω × s ↦ Z q.1 q.2))
    (hZ_lp_meas : Measurable (fun ω ↦ continuousToLp (Z ω)))
    (hZ_mem : ∀ x : s, MemLp (fun ω ↦ Z ω x) 2 P)
    (hZ_mean : ∀ x : s, ∫ ω, Z ω x ∂P = 0)
    {v : s → ℝ} (hZ_var : ∀ x : s, Var[fun ω ↦ Z ω x; P] = v x) :
    TauCeti.wassersteinEDist 2 (P.map (fun ω ↦ continuousToLp (Z ω))) (Measure.dirac 0) =
      (∫⁻ x : s, ENNReal.ofReal (v x)
        ∂(MeasureTheory.volume.comap (Subtype.val : s → EuclideanSpace ℝ (Fin d)))) ^
          (1 / (2 : ℝ)) := by
  have hs : IsCompact s := isCompact_iff_compactSpace.mpr ‹CompactSpace s›
  let ν : Measure s := MeasureTheory.volume.comap (Subtype.val : s → EuclideanSpace ℝ (Fin d))
  have : IsFiniteMeasure ν :=
    ⟨by rw [comap_subtype_volume_univ_post hs]; exact hs.measure_lt_top⟩
  have : SecondCountableTopology (EuclideanSpace ℝ (Fin d)) :=
    (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.secondCountableTopology
  have : SecondCountableTopology s := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have : SecondCountableTopology (MeasureTheory.Lp ℝ 2 ν) := inferInstance
  let T : Ω → MeasureTheory.Lp ℝ 2 ν := fun ω ↦ continuousToLp (Z ω)
  have : IsProbabilityMeasure (P.map T) :=
    (Measure.isProbabilityMeasure_map_iff hZ_lp_meas.aemeasurable).mpr inferInstance
  rw [TauCeti.wassersteinEDist_dirac_right measurable_edist]
  have hd0 : Measurable (fun z : MeasureTheory.Lp ℝ 2 ν ↦ edist z 0) :=
    measurable_edist.comp (measurable_id.prodMk measurable_const)
  rw [TauCeti.eLpNorm_eq_lintegral_rpow (by norm_num) (by norm_num) hd0.aemeasurable]
  have h2_toReal : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  rw [h2_toReal, lintegral_map (hd0.pow_const (2 : ℝ)) hZ_lp_meas]
  have hpt_edist (ω : Ω) :
      edist (T ω) 0 ^ (2 : ℝ) = ∫⁻ x : s, ENNReal.ofReal ((Z ω x) ^ 2) ∂ν := by
    have hed : edist (T ω) 0 = eLpNorm (fun x : s ↦ Z ω x) 2 ν := by
      rw [Lp.edist_def]
      exact eLpNorm_congr_ae ((Filter.EventuallyEq.sub (continuousToLp_coeFn (Z ω))
        (Lp.coeFn_zero ℝ 2 ν)).trans (ae_of_all _ fun x ↦ sub_zero (Z ω x)))
    rw [hed, ← h2_toReal,
      eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) (Z ω).continuous.aestronglyMeasurable,
      ← lintegral_rpow_eNorm_eq_rpow_eLpNorm' (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal),
      h2_toReal]
    refine lintegral_congr fun x ↦ ?_
    rw [ENNReal.rpow_two, ← eNorm_pow, Real.eNorm_eq_ofReal (sq_nonneg _)]
  rw [lintegral_congr fun ω ↦ hpt_edist ω]
  have hprod_meas : Measurable (fun q : Ω × s ↦ ENNReal.ofReal ((Z q.1 q.2) ^ 2)) :=
    ENNReal.measurable_ofReal.comp ((continuous_pow 2).measurable.comp hZ_meas)
  rw [lintegral_lintegral_swap hprod_meas.aemeasurable]
  congr 1
  refine lintegral_congr fun x ↦ ?_
  have hevar : evariance (fun ω ↦ Z ω x) P = ∫⁻ ω, ENNReal.ofReal ((Z ω x) ^ 2) ∂P := by
    rw [evariance_eq_lintegral_ofReal, hZ_mean x]
    exact lintegral_congr fun ω ↦ by rw [sub_zero]
  rw [← hevar, ← MemLp.ofReal_variance_eq (hZ_mem x), hZ_var x]

/-- Continuous sample-path realization of a Bayesian linear model `\sum_{i=1}^\ell w_i \phi_i(x)`
on `s`. -/
noncomputable def bayesianLinearContinuousMap {X : Type*} [TopologicalSpace X] {ℓ : ℕ}
    {s : Set X} (φ : Fin ℓ → X → ℝ) (hφ_cont : ∀ i : Fin ℓ, Continuous (fun x : s ↦ φ i x.1))
    (w : EuclideanSpace ℝ (Fin ℓ)) : C(s, ℝ) where
  toFun x := ∑ i : Fin ℓ, w i * φ i x.1
  continuous_toFun := continuous_finsetSum Finset.univ fun i _ ↦
    continuous_const.mul (hφ_cont i)

/-- Pointwise evaluation of `bayesianLinearContinuousMap`. -/
@[simp]
theorem bayesianLinearContinuousMap_apply {X : Type*} [TopologicalSpace X] {ℓ : ℕ}
    {s : Set X} (φ : Fin ℓ → X → ℝ) (hφ_cont : ∀ i : Fin ℓ, Continuous (fun x : s ↦ φ i x.1))
    (w : EuclideanSpace ℝ (Fin ℓ)) (x : s) :
    bayesianLinearContinuousMap φ hφ_cont w x = ∑ i : Fin ℓ, w i * φ i x.1 :=
  rfl

private lemma continuous_bayesianLinearContinuousMap {X : Type*} [TopologicalSpace X] {ℓ : ℕ}
    {s : Set X} (φ : Fin ℓ → X → ℝ) (hφ_cont : ∀ i : Fin ℓ, Continuous (fun x : s ↦ φ i x.1)) :
    Continuous (bayesianLinearContinuousMap φ hφ_cont) :=
  ContinuousMap.continuous_of_continuous_uncurry (bayesianLinearContinuousMap φ hφ_cont) (by
    simp only [Function.uncurry_def, bayesianLinearContinuousMap_apply]
    refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_fst).mul
      ((hφ_cont i).comp continuous_snd))

/-- **`L^2` `2`-Wasserstein posterior contraction**: let `s ⊆ ℝ^d` be compact, `H`
be the RKHS of a kernel `k` with continuous restriction `k_cont : C(s × s, ℝ)`,
`f \sim \mathcal{GP}(0, k)` have measurable `C(s, ℝ)` sample paths `f_path`, and `\tilde{f}` be a
standard-normal Bayesian linear model with features `φ` lying locally in `H` on `s`. For any filter
of training designs `xn m : Fin (n m) → s` and observations `y m` along which
`⨆ x : s, gpCondKernel k (xn m) x.1 x.1 → 0`, the `2`-Wasserstein distance in `L^2(s)` between the
exact Matheron posterior law and the decoupled Bayesian linear posterior law converges to `0`. -/
theorem tendsto_wasserstein_L2_posterior {d ℓ : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H (EuclideanSpace ℝ (Fin d)) ℝ]
    {k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hk_rkhs : ∀ x y, RKHS.kernel H x y 1 = k x y)
    {s : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace s]
    (k_cont : C(s × s, ℝ)) (hk_cont : ∀ p : s × s, k_cont p = k p.1.1 p.2.1)
    {φ : Fin ℓ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_loc : ∀ i : Fin ℓ, ∃ ψ : H, ∀ x ∈ s, ψ x = φ i x)
    [MeasurableSpace C(s, ℝ)] [BorelSpace C(s, ℝ)]
    [MeasurableSpace (MeasureTheory.Lp ℝ 2
      (MeasureTheory.volume.comap (Subtype.val : s → EuclideanSpace ℝ (Fin d))))]
    [BorelSpace (MeasureTheory.Lp ℝ 2
      (MeasureTheory.volume.comap (Subtype.val : s → EuclideanSpace ℝ (Fin d))))]
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'}
    {f : EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    (hf_gp : IsGPWithMeanCov f P 0 k)
    {f_path : Ω → C(s, ℝ)} (hf_path_meas : Measurable f_path)
    (hf_path : ∀ (x : s) (ω : Ω), f_path ω x = f x.1 ω)
    {w : Ω' → EuclideanSpace ℝ (Fin ℓ)} (hw_meas : Measurable w)
    (hw : HasLaw w (multivariateGaussian 0 (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ)) P')
    {ι : Type*} {l : Filter ι} {n : ι → ℕ}
    (xn : (m : ι) → Fin (n m) → s) (y : (m : ι) → EuclideanSpace ℝ (Fin (n m)))
    (hK : ∀ m, (gramMatrix k (fun j ↦ (xn m j).1)).PosDef)
    (h_var : Tendsto (fun m ↦ ⨆ x : s, gpCondKernel k (fun j ↦ (xn m j).1) x.1 x.1) l (𝓝 0)) :
    Tendsto
      (fun m ↦ TauCeti.wassersteinEDist 2
        (P.map (continuousToLp ∘ pathwiseCondContinuousMap k k_cont hk_cont (xn m) (y m) ∘ f_path))
        (P'.map (continuousToLp ∘ pathwiseCondContinuousMap k k_cont hk_cont (xn m) (y m) ∘
          bayesianLinearContinuousMap φ
            (fun i ↦ continuous_on_subtype_of_rkhs_local hk_rkhs
              (by simpa only [funext hk_cont] using k_cont.continuous) (hφ_loc i)) ∘ w)))
      l (𝓝 0) := by
  have hs : IsCompact s := isCompact_iff_compactSpace.mpr ‹CompactSpace s›
  let ν : Measure s := MeasureTheory.volume.comap (Subtype.val : s → EuclideanSpace ℝ (Fin d))
  have : IsFiniteMeasure ν :=
    ⟨by rw [comap_subtype_volume_univ_post hs]; exact hs.measure_lt_top⟩
  have : SecondCountableTopology (EuclideanSpace ℝ (Fin d)) :=
    (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.secondCountableTopology
  have : SecondCountableTopology s := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have : SecondCountableTopology (MeasureTheory.Lp ℝ 2 ν) := inferInstance
  have : StandardBorelSpace (MeasureTheory.Lp ℝ 2 ν) := inferInstance
  have : IsProbabilityMeasure P := (hf_gp 0 Fin.elim0).isProbabilityMeasure
  have : IsProbabilityMeasure P' := hw.isProbabilityMeasure
  have hk_symm : ∀ a b, k a b = k b a := fun a b ↦ by
    rw [← inner_kerFun_one_eq hk_rkhs a b, ← inner_kerFun_one_eq hk_rkhs b a, real_inner_comm]
  have hk_psd : Matrix.PosSemidef k :=
    TauCeti.posSemidef_of_inner_eq (Φ₀ := fun x ↦ RKHS.kerFun H x 1)
      (fun a b ↦ inner_kerFun_one_eq hk_rkhs a b)
  have hk_sub_cont : Continuous (fun p : s × s ↦ k p.1.1 p.2.1) := by
    simpa only [funext hk_cont] using k_cont.continuous
  let hφ_cont : ∀ i : Fin ℓ, Continuous (fun x : s ↦ φ i x.1) :=
    fun i ↦ continuous_on_subtype_of_rkhs_local hk_rkhs hk_sub_cont (hφ_loc i)
  let C₄ : ℝ := (ℓ : ℝ) * (⨆ i : Fin ℓ, rkhsLocalSqNormInf H s (φ i))
  have hC₄_nonneg : 0 ≤ C₄ := rkhsLocalSup_nonneg hφ_loc
  let ε : ι → ℝ := fun m ↦ ⨆ x : s, gpCondKernel k (fun j ↦ (xn m j).1) x.1 x.1
  let V : ℝ := (ν Set.univ).toReal
  have hV_nonneg : 0 ≤ V := ENNReal.toReal_nonneg
  have hToLp_cont : Continuous (continuousToLp (s := s)) := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨Real.sqrt (MeasureTheory.volume s).toReal,
        Real.sqrt_nonneg _⟩) fun g₁ g₂ ↦ ?_).continuous
    rw [dist_eq_norm, dist_eq_norm g₁ g₂]
    have hsub : continuousToLp g₁ - continuousToLp g₂ = continuousToLp (g₁ - g₂) := by
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_sub (continuousToLp g₁) (continuousToLp g₂),
        continuousToLp_coeFn g₁, continuousToLp_coeFn g₂, continuousToLp_coeFn (g₁ - g₂)] with
        x hx h1 h2 h12
      rw [hx, Pi.sub_apply, h1, h2, h12]; rfl
    rw [hsub]
    exact norm_continuousToLp_le_sqrt_volume (g₁ - g₂)
  have hCond_cont (m : ι) (ym : EuclideanSpace ℝ (Fin (n m))) :
      Continuous (pathwiseCondContinuousMap k k_cont hk_cont (xn m) ym) := by
    let A : ℝ := linfToL1OpNorm (gramMatrix k (fun j ↦ (xn m j).1))⁻¹
    let B : ℝ := Real.sqrt 2 * Real.sqrt (1 + ‖k_cont‖ ^ 2 * A ^ 2)
    have hB_nonneg : 0 ≤ B := by positivity
    refine (LipschitzWith.of_dist_le_mul (K := ⟨B, hB_nonneg⟩) fun g₁ g₂ ↦ ?_).continuous
    rw [dist_eq_norm, dist_eq_norm g₁ g₂]
    refine (ContinuousMap.norm_le _ (mul_nonneg hB_nonneg (norm_nonneg _))).mpr fun x ↦ ?_
    simp only [ContinuousMap.sub_apply, pathwiseCondContinuousMap_apply, Real.norm_eq_abs]
    have hdiff : (g₁ x + ∑ i : Fin (n m),
        weightFun k (fun j ↦ (xn m j).1) x.1 i * ((ym).ofLp i - g₁ (xn m i))) -
        (g₂ x + ∑ i : Fin (n m),
          weightFun k (fun j ↦ (xn m j).1) x.1 i * ((ym).ofLp i - g₂ (xn m i))) =
        (g₁ - g₂) x - ∑ i : Fin (n m),
          weightFun k (fun j ↦ (xn m j).1) x.1 i * (g₁ - g₂) (xn m i) := by
      simp only [ContinuousMap.sub_apply]
      have hs1 : (∑ i : Fin (n m),
          weightFun k (fun j ↦ (xn m j).1) x.1 i * ((ym).ofLp i - g₁ (xn m i))) -
          (∑ i : Fin (n m),
            weightFun k (fun j ↦ (xn m j).1) x.1 i * ((ym).ofLp i - g₂ (xn m i))) =
          -(∑ i : Fin (n m),
            weightFun k (fun j ↦ (xn m j).1) x.1 i * (g₁ (xn m i) - g₂ (xn m i))) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      linarith [hs1]
    rw [hdiff]
    have hw_sum : ∑ i : Fin (n m), |weightFun k (fun j ↦ (xn m j).1) x.1 i| ≤ A * ‖k_cont‖ := by
      refine sum_abs_weightFun_le k (fun j ↦ (xn m j).1) x.1 (norm_nonneg k_cont) fun j ↦ ?_
      rw [← hk_cont (xn m j, x)]; exact ContinuousMap.norm_coe_le_norm k_cont (xn m j, x)
    have hsum_le : |∑ i : Fin (n m),
        weightFun k (fun j ↦ (xn m j).1) x.1 i * (g₁ - g₂) (xn m i)| ≤
        A * ‖k_cont‖ * ‖g₁ - g₂‖ := by
      calc
        |∑ i : Fin (n m), weightFun k (fun j ↦ (xn m j).1) x.1 i * (g₁ - g₂) (xn m i)|
          ≤ ∑ i : Fin (n m), |weightFun k (fun j ↦ (xn m j).1) x.1 i * (g₁ - g₂) (xn m i)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin (n m), |weightFun k (fun j ↦ (xn m j).1) x.1 i| * ‖g₁ - g₂‖ :=
            Finset.sum_le_sum fun i _ ↦ by
              rw [abs_mul]; gcongr; exact ContinuousMap.norm_coe_le_norm (g₁ - g₂) (xn m i)
        _ = (∑ i : Fin (n m), |weightFun k (fun j ↦ (xn m j).1) x.1 i|) * ‖g₁ - g₂‖ :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ (A * ‖k_cont‖) * ‖g₁ - g₂‖ := mul_le_mul_of_nonneg_right hw_sum (norm_nonneg _)
    have habs : |(g₁ - g₂) x - ∑ i : Fin (n m),
        weightFun k (fun j ↦ (xn m j).1) x.1 i * (g₁ - g₂) (xn m i)| ≤
        ‖g₁ - g₂‖ + A * ‖k_cont‖ * ‖g₁ - g₂‖ :=
      (abs_sub _ _).trans (add_le_add (ContinuousMap.norm_coe_le_norm (g₁ - g₂) x) hsum_le)
    have hB_sq : B ^ 2 = 2 * (1 + ‖k_cont‖ ^ 2 * A ^ 2) := by
      simp only [B, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        Real.sq_sqrt (by positivity : 0 ≤ 1 + ‖k_cont‖ ^ 2 * A ^ 2)]
    have hsq : |(g₁ - g₂) x - ∑ i : Fin (n m),
        weightFun k (fun j ↦ (xn m j).1) x.1 i * (g₁ - g₂) (xn m i)| ^ 2 ≤
        (B * ‖g₁ - g₂‖) ^ 2 := by
      calc
        _ ≤ (‖g₁ - g₂‖ + A * ‖k_cont‖ * ‖g₁ - g₂‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ ≤ 2 * ‖g₁ - g₂‖ ^ 2 + 2 * (A * ‖k_cont‖ * ‖g₁ - g₂‖) ^ 2 := by
            nlinarith [sq_nonneg (‖g₁ - g₂‖ - A * ‖k_cont‖ * ‖g₁ - g₂‖)]
        _ = 2 * (1 + ‖k_cont‖ ^ 2 * A ^ 2) * ‖g₁ - g₂‖ ^ 2 := by ring
        _ = B ^ 2 * ‖g₁ - g₂‖ ^ 2 := by rw [hB_sq]
        _ = (B * ‖g₁ - g₂‖) ^ 2 := by ring
    nlinarith [abs_nonneg ((g₁ - g₂) x - ∑ i : Fin (n m),
      weightFun k (fun j ↦ (xn m j).1) x.1 i * (g₁ - g₂) (xn m i)),
      mul_nonneg hB_nonneg (norm_nonneg (g₁ - g₂))]
  have hle_sum (m : ι) :
      TauCeti.wassersteinEDist 2
        (P.map (continuousToLp ∘ pathwiseCondContinuousMap k k_cont hk_cont (xn m) (y m) ∘ f_path))
        (P'.map (continuousToLp ∘ pathwiseCondContinuousMap k k_cont hk_cont (xn m) (y m) ∘
          bayesianLinearContinuousMap φ hφ_cont ∘ w)) ≤
      ENNReal.ofReal (Real.sqrt (V * ε m)) + ENNReal.ofReal (Real.sqrt (V * (C₄ * ε m))) := by
    let μ_cm : C(s, ℝ) :=
      { toFun := fun x ↦ gpCondMean 0 k (fun j ↦ (xn m j).1) (y m) x.1
        continuous_toFun := by
          simp only [gpCondMean_def, Pi.zero_apply, zero_add, sub_zero]
          refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
          refine continuous_finsetSum Finset.univ fun j _ ↦ ?_
          exact ((hk_sub_cont.comp (continuous_id.prodMk (continuous_const (y := xn m i)))).mul
            continuous_const).mul continuous_const }
    let μ_lp : MeasureTheory.Lp ℝ 2 ν := continuousToLp μ_cm
    let Z_true : Ω → C(s, ℝ) :=
      pathwiseCondContinuousMap k k_cont hk_cont (xn m) 0 ∘ f_path
    let Z_approx : Ω' → C(s, ℝ) :=
      pathwiseCondContinuousMap k k_cont hk_cont (xn m) 0 ∘
        bayesianLinearContinuousMap φ hφ_cont ∘ w
    have hshift_cm (g : C(s, ℝ)) :
        pathwiseCondContinuousMap k k_cont hk_cont (xn m) (y m) g =
          pathwiseCondContinuousMap k k_cont hk_cont (xn m) 0 g + μ_cm := by
      ext x
      simp only [ContinuousMap.add_apply, pathwiseCondContinuousMap_apply, WithLp.ofLp_zero,
        Pi.zero_apply, zero_sub, mul_neg, Finset.sum_neg_distrib, μ_cm, ContinuousMap.coe_mk]
      have hmean_eq :
          ∑ i : Fin (n m), weightFun k (fun j ↦ (xn m j).1) x.1 i * (y m).ofLp i =
            gpCondMean 0 k (fun j ↦ (xn m j).1) (y m) x.1 := by
        have hK_tr : (gramMatrix k (fun j ↦ (xn m j).1))ᵀ =
            gramMatrix k (fun j ↦ (xn m j).1) := by ext i j; exact hk_symm _ _
        have hKinv_symm : ∀ i j : Fin (n m),
            (gramMatrix k (fun r ↦ (xn m r).1))⁻¹ i j =
              (gramMatrix k (fun r ↦ (xn m r).1))⁻¹ j i := fun i j ↦
          congrFun (congrFun (by rw [Matrix.transpose_nonsing_inv, hK_tr] :
            (gramMatrix k (fun r ↦ (xn m r).1))⁻¹ᵀ =
              (gramMatrix k (fun r ↦ (xn m r).1))⁻¹) j) i
        simp only [gpCondMean_def, Pi.zero_apply, zero_add, sub_zero, weightFun_def, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hk_symm x.1 (xn m i).1, hKinv_symm j i]; ring
      rw [← hmean_eq]
      simp only [sub_eq_add_neg, mul_add, Finset.sum_add_distrib, mul_neg, Finset.sum_neg_distrib]
      ring
    have hadd_lp (g : C(s, ℝ)) : continuousToLp (g + μ_cm) = continuousToLp g + μ_lp := by
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_add (continuousToLp g) μ_lp,
        continuousToLp_coeFn g, continuousToLp_coeFn μ_cm, continuousToLp_coeFn (g + μ_cm)] with
        x hx h1 h2 h12
      rw [hx, Pi.add_apply, h1, h2, h12]; rfl
    have hZ_true_cm_meas : Measurable Z_true :=
      (hCond_cont m 0).measurable.comp hf_path_meas
    have hZ_approx_cm_meas : Measurable Z_approx :=
      (hCond_cont m 0).measurable.comp
        ((continuous_bayesianLinearContinuousMap φ hφ_cont).measurable.comp hw_meas)
    have hZ_true_lp_meas : Measurable (fun ω ↦ continuousToLp (Z_true ω)) :=
      hToLp_cont.measurable.comp hZ_true_cm_meas
    have hZ_approx_lp_meas : Measurable (fun ω ↦ continuousToLp (Z_approx ω)) :=
      hToLp_cont.measurable.comp hZ_approx_cm_meas
    have hmap_true :
        P.map (continuousToLp ∘ pathwiseCondContinuousMap k k_cont hk_cont (xn m) (y m) ∘ f_path) =
          (P.map (fun ω ↦ continuousToLp (Z_true ω))).map (Homeomorph.addRight μ_lp) := by
      have hfn :
          (continuousToLp ∘ pathwiseCondContinuousMap k k_cont hk_cont (xn m) (y m) ∘ f_path) =
          ⇑(Homeomorph.addRight μ_lp) ∘ (fun ω ↦ continuousToLp (Z_true ω)) := by
        funext ω; simp only [Function.comp_apply, Z_true, hshift_cm, hadd_lp,
          Homeomorph.coe_addRight]
      rw [hfn, ← Measure.map_map (Homeomorph.addRight μ_lp).measurable hZ_true_lp_meas]
    have hmap_approx :
        P'.map (continuousToLp ∘ pathwiseCondContinuousMap k k_cont hk_cont (xn m) (y m) ∘
          bayesianLinearContinuousMap φ hφ_cont ∘ w) =
          (P'.map (fun ω ↦ continuousToLp (Z_approx ω))).map (Homeomorph.addRight μ_lp) := by
      have hfn :
          (continuousToLp ∘ pathwiseCondContinuousMap k k_cont hk_cont (xn m) (y m) ∘
            bayesianLinearContinuousMap φ hφ_cont ∘ w) =
          ⇑(Homeomorph.addRight μ_lp) ∘ (fun ω ↦ continuousToLp (Z_approx ω)) := by
        funext ω; simp only [Function.comp_apply, Z_approx, hshift_cm, hadd_lp,
          Homeomorph.coe_addRight]
      rw [hfn, ← Measure.map_map (Homeomorph.addRight μ_lp).measurable hZ_approx_lp_meas]
    rw [hmap_true, hmap_approx,
      TauCeti.wassersteinEDist_map_eq (p := 2)
        (Homeomorph.addRight μ_lp).measurableEmbedding (isometry_add_right μ_lp)]
    have : IsProbabilityMeasure (P.map (fun ω ↦ continuousToLp (Z_true ω))) :=
      (Measure.isProbabilityMeasure_map_iff hZ_true_lp_meas.aemeasurable).mpr inferInstance
    have : IsProbabilityMeasure (P'.map (fun ω ↦ continuousToLp (Z_approx ω))) :=
      (Measure.isProbabilityMeasure_map_iff hZ_approx_lp_meas.aemeasurable).mpr inferInstance
    have htri :
        TauCeti.wassersteinEDist 2
          (P.map (fun ω ↦ continuousToLp (Z_true ω)))
          (P'.map (fun ω ↦ continuousToLp (Z_approx ω))) ≤
        TauCeti.wassersteinEDist 2 (P.map (fun ω ↦ continuousToLp (Z_true ω))) (Measure.dirac 0) +
          TauCeti.wassersteinEDist 2 (P'.map (fun ω ↦ continuousToLp (Z_approx ω)))
            (Measure.dirac 0) := by
      have ht := TauCeti.wassersteinEDist_triangle measurable_edist (by norm_num : (1 : ℝ≥0∞) ≤ 2)
        (P.map (fun ω ↦ continuousToLp (Z_true ω))) (Measure.dirac 0)
        (P'.map (fun ω ↦ continuousToLp (Z_approx ω)))
      rwa [TauCeti.wassersteinEDist_comm measurable_edist 2 (Measure.dirac 0) _] at ht
    have hZ_true_pt (x : s) (ω : Ω) :
        Z_true ω x = matheronGPUpdate k (fun j ↦ (xn m j).1) 0 f x.1 ω := by
      simp only [Z_true, Function.comp_apply, pathwiseCondContinuousMap_apply, hf_path,
        matheronGPUpdate_eq_sum_weightFun hk_symm]
    have hgp_post : IsGPWithMeanCov (matheronGPUpdate k (fun j ↦ (xn m j).1) 0 f) P
        (gpCondMean 0 k (fun j ↦ (xn m j).1) 0)
        (gpCondKernel k (fun j ↦ (xn m j).1)) :=
      matheron_gp_update_isGP hf_gp hk_psd (hK m) 0
    have hZ_true_law (x : s) :
        HasLaw (fun ω ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ Z_true ω x)
          (multivariateGaussian 0
            (gramMatrix (gpCondKernel k (fun j ↦ (xn m j).1)) (fun _ : Fin 1 ↦ x.1))) P := by
      have hl := hgp_post 1 (fun _ ↦ x.1)
      have hmean0 : meanVec (gpCondMean 0 k (fun j ↦ (xn m j).1) 0) (fun _ : Fin 1 ↦ x.1) = 0 := by
        ext r; simp [gpCondMean_def]
      rw [hmean0] at hl
      simpa only [hZ_true_pt x] using hl
    have hZ_true_mem (x : s) : MemLp (fun ω ↦ Z_true ω x) 2 P :=
      memLp_eval_of_hasLaw_multivariateGaussian (hZ_true_law x) 0
    have hZ_true_mean (x : s) : ∫ ω, Z_true ω x ∂P = 0 := by
      simpa using integral_eval_of_hasLaw_multivariateGaussian (hZ_true_law x) 0
    have hZ_true_var (x : s) :
        Var[fun ω ↦ Z_true ω x; P] = gpCondKernel k (fun j ↦ (xn m j).1) x.1 x.1 := by
      have hpsd : (gramMatrix (gpCondKernel k (fun j ↦ (xn m j).1))
          (fun _ : Fin 1 ↦ x.1)).PosSemidef := by
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨by ext i j; rfl, fun v ↦ ?_⟩
        have hdiag_nn : 0 ≤ gpCondKernel k (fun j ↦ (xn m j).1) x.1 x.1 := by
          rw [← norm_kerFun_sub_weightFun_sq hk_rkhs (hK m) x.1]; exact sq_nonneg _
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, gramMatrix_apply, star_trivial]
        nlinarith [sq_nonneg (v 0)]
      have hcov := cov_eval_of_hasLaw_multivariateGaussian hpsd (hZ_true_law x) 0 0
      rwa [covariance_self (hZ_true_mem x).aemeasurable, gramMatrix_apply] at hcov
    have hZ_true_joint_meas : Measurable (fun q : Ω × s ↦ Z_true q.1 q.2) :=
      continuous_eval.measurable.comp (hZ_true_cm_meas.prodMap measurable_id)
    have hW_true := wassersteinEDist_continuousToLp_dirac_zero_eq Z_true hZ_true_joint_meas
      hZ_true_lp_meas hZ_true_mem hZ_true_mean hZ_true_var
    have hZ_approx_pt (x : s) (ω : Ω') :
        Z_approx ω x = bayesianLinearModel φ w x.1 ω +
          ∑ j : Fin (n m), weightFun k (fun r ↦ (xn m r).1) x.1 j *
            ((0 : EuclideanSpace ℝ (Fin (n m))).ofLp j -
              bayesianLinearModel φ w (xn m j).1 ω) := by
      simp only [Z_approx, Function.comp_apply, pathwiseCondContinuousMap_apply,
        bayesianLinearContinuousMap_apply, bayesianLinearModel_def]
    have hZ_approx_mem (x : s) : MemLp (fun ω ↦ Z_approx ω x) 2 P' := by
      simp_rw [hZ_approx_pt x]
      refine (memLp_bayesianLinearModel_std φ hw x.1).add ?_
      have hsum_eq :
          (fun ω ↦ ∑ j : Fin (n m), weightFun k (fun r ↦ (xn m r).1) x.1 j *
            ((0 : EuclideanSpace ℝ (Fin (n m))).ofLp j - bayesianLinearModel φ w (xn m j).1 ω)) =
          ∑ j : Fin (n m), fun ω ↦ weightFun k (fun r ↦ (xn m r).1) x.1 j *
            (0 - bayesianLinearModel φ w (xn m j).1 ω) := by ext ω; simp
      rw [hsum_eq]
      exact memLp_finsetSum' Finset.univ fun j _ ↦
        ((memLp_const 0).sub (memLp_bayesianLinearModel_std φ hw (xn m j).1)).const_mul _
    have hZ_approx_mean (x : s) : ∫ ω, Z_approx ω x ∂P' = 0 := by
      simp_rw [hZ_approx_pt x]
      rw [mean_decoupledUpdate_bayesianLinearModel_eq_gpCondMean hk_symm φ
        (fun r ↦ (xn m r).1) 0 hw x.1]
      simp [gpCondMean_def]
    have hZ_approx_var (x : s) :
        Var[fun ω ↦ Z_approx ω x; P'] =
          approxPosteriorKernel k φ (fun r ↦ (xn m r).1) x.1 x.1 := by
      rw [← covariance_self (hZ_approx_mem x).aemeasurable]
      simp_rw [hZ_approx_pt x]
      exact cov_decoupledUpdate_bayesianLinearModel_eq_approxPosteriorKernel k φ
        (fun r ↦ (xn m r).1) 0 hw x.1 x.1
    have hZ_approx_joint_meas : Measurable (fun q : Ω' × s ↦ Z_approx q.1 q.2) :=
      continuous_eval.measurable.comp (hZ_approx_cm_meas.prodMap measurable_id)
    have hW_approx := wassersteinEDist_continuousToLp_dirac_zero_eq Z_approx hZ_approx_joint_meas
      hZ_approx_lp_meas hZ_approx_mem hZ_approx_mean hZ_approx_var
    rw [hW_true, hW_approx] at htri
    rcases isEmpty_or_nonempty s with hemp | hne
    · have : IsEmpty s := hemp
      simp only [lintegral_of_isEmpty, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        add_zero] at htri
      exact htri.trans zero_le
    · have : Nonempty s := hne
      have hdiag_cont := continuous_gpCondKernel_diag hk_sub_cont (fun j ↦ (xn m j).2)
      have hdiag_bdd :
          BddAbove (Set.range fun x : s ↦ gpCondKernel k (fun j ↦ (xn m j).1) x.1 x.1) := by
        simpa only [Set.image_univ] using (isCompact_univ.image hdiag_cont).bddAbove
      have hdiag_le_ε (x : s) : gpCondKernel k (fun j ↦ (xn m j).1) x.1 x.1 ≤ ε m :=
        le_ciSup hdiag_bdd x
      have hε_nonneg : 0 ≤ ε m :=
        ((norm_kerFun_sub_weightFun_sq hk_rkhs (hK m) hne.some.1) ▸ sq_nonneg _).trans
          (hdiag_le_ε hne.some)
      have hV_eq : ν Set.univ = ENNReal.ofReal V :=
        (ENNReal.ofReal_toReal (measure_ne_top ν Set.univ)).symm
      have hB1 :
          (∫⁻ x : s, ENNReal.ofReal (gpCondKernel k (fun j ↦ (xn m j).1) x.1 x.1) ∂ν) ^
            (1 / (2 : ℝ)) ≤ ENNReal.ofReal (Real.sqrt (V * ε m)) := by
        have hl :
            (∫⁻ x : s, ENNReal.ofReal (gpCondKernel k (fun j ↦ (xn m j).1) x.1 x.1) ∂ν) ≤
              ENNReal.ofReal (V * ε m) := by
          calc
            _ ≤ ∫⁻ _ : s, ENNReal.ofReal (ε m) ∂ν :=
                lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hdiag_le_ε x)
            _ = ENNReal.ofReal (ε m) * ν Set.univ := by simp
            _ = ENNReal.ofReal (V * ε m) := by
                rw [hV_eq, ← ENNReal.ofReal_mul hε_nonneg, mul_comm]
        exact (ENNReal.rpow_le_rpow hl (by norm_num)).trans_eq
          (by rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hV_nonneg hε_nonneg) (by norm_num),
                Real.sqrt_eq_rpow])
      have happrox_le (x : s) :
          approxPosteriorKernel k φ (fun j ↦ (xn m j).1) x.1 x.1 ≤ C₄ * ε m := by
        have ha := posterior_var_contraction_le hk_rkhs hφ_loc (fun j ↦ (xn m j).2) (hK m)
          hε_nonneg (fun z hz ↦ hdiag_le_ε ⟨z, hz⟩) x.2
        rwa [abs_of_nonneg
          (approxPosteriorKernel_diag_nonneg k φ (fun j ↦ (xn m j).1) x.1)] at ha
      have hB2 :
          (∫⁻ x : s, ENNReal.ofReal (approxPosteriorKernel k φ (fun j ↦ (xn m j).1) x.1 x.1) ∂ν) ^
            (1 / (2 : ℝ)) ≤ ENNReal.ofReal (Real.sqrt (V * (C₄ * ε m))) := by
        have hl :
            (∫⁻ x : s, ENNReal.ofReal (approxPosteriorKernel k φ (fun j ↦ (xn m j).1) x.1 x.1)
              ∂ν) ≤ ENNReal.ofReal (V * (C₄ * ε m)) := by
          calc
            _ ≤ ∫⁻ _ : s, ENNReal.ofReal (C₄ * ε m) ∂ν :=
                lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (happrox_le x)
            _ = ENNReal.ofReal (C₄ * ε m) * ν Set.univ := by simp
            _ = ENNReal.ofReal (V * (C₄ * ε m)) := by
                rw [hV_eq, ← ENNReal.ofReal_mul (mul_nonneg hC₄_nonneg hε_nonneg), mul_comm]
        exact (ENNReal.rpow_le_rpow hl (by norm_num)).trans_eq
          (by rw [ENNReal.ofReal_rpow_of_nonneg
                (mul_nonneg hV_nonneg (mul_nonneg hC₄_nonneg hε_nonneg)) (by norm_num),
                Real.sqrt_eq_rpow])
      exact htri.trans (add_le_add hB1 hB2)
  have ht (c : ℝ) : Tendsto (fun m ↦ ENNReal.ofReal (Real.sqrt (V * (c * ε m)))) l (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp
      (by simpa only [mul_zero, Real.sqrt_zero] using ((h_var.const_mul c).const_mul V).sqrt)
  have ht1 : Tendsto (fun m ↦ ENNReal.ofReal (Real.sqrt (V * ε m))) l (𝓝 0) := by
    simpa only [one_mul] using ht 1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using ht1.add (ht C₄)) (fun _ ↦ zero_le (a := _)) hle_sum

end PosteriorContraction

end Papers.arxiv_2011_04026
