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

public import Mathlib.Probability.Moments.Variance
public import Mathlib.Topology.Algebra.Monoid
public import Papers.arxiv_2011_04026.ErrorAnalysis
public import Papers.arxiv_2011_04026.PriorsAndUpdates

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Sparse Pathwise Approximation Error Bounds

This module formalizes Section 6.3 ("Sparse approximation errors") of James T. Wilson, Viacheslav
Borovitskiy, Alexander Terenin, Peter Mostowsky, and Marc Peter Deisenroth, *Pathwise Conditioning
of Gaussian Processes* (JMLR 22(105):1–47, 2021; `arXiv:2011.04026v1`), together with the
misspecified Kronecker-delta prior counterexample at the end of Section 6.2.

## Main definitions

* `Papers.arxiv_2011_04026.kroneckerDelta`: white-noise Kronecker delta covariance kernel for the
  misspecified-prior counterexample.
* `Papers.arxiv_2011_04026.sparsePosteriorLpLaw`: `L^2(s)` path law of a sparse pathwise posterior
  `(g \mid u)` formed from a prior law on `C(s, ℝ)` and an independent inducing law `q_u`.
* `Papers.arxiv_2011_04026.sparsePosteriorCovKernel`: continuous posterior covariance kernel on
  `C(s × s, ℝ)` of a sparse pathwise update with inducing covariance `Sigma_u`.

## Main results

* `Papers.arxiv_2011_04026.kronecker_delta_posterior_cov_eq` and
  `Papers.arxiv_2011_04026.kronecker_delta_posterior_var_ge_one`: misspecified Kronecker delta
  prior counterexample where posterior variance remains at least `1`.
* `Papers.arxiv_2011_04026.sparse_wasserstein_L2_prior_le` and
  `Papers.arxiv_2011_04026.sparse_wasserstein_L2_error_le`: `L^2(s)` `2`-Wasserstein
  prior-approximation bound `C₁(zn) * W_2(\tilde{\mu}, \mu)` and total sparse posterior error
  decomposition.
* `Papers.arxiv_2011_04026.cov_sparseUpdate_eq_sparsePosteriorCovKernel`,
  `Papers.arxiv_2011_04026.sparsePosteriorCovKernel_sub_eq_covUpdateOp`,
  `Papers.arxiv_2011_04026.sparse_posterior_cov_error_le`, and
  `Papers.arxiv_2011_04026.exists_rff_sparse_posterior_cov_error_bound`: sparse posterior
  covariance kernel identity, cancellation of the shared inducing covariance `Sigma_u`, inducing
  operator-norm bound `C₂(zn)`, and `O(\ell^{-1/2})` Random Fourier Feature specialization.

## Source correspondence

* Misspecified Kronecker delta prior counterexample (Section 6.2, Eq. (64)): `kroneckerDelta`,
  `kronecker_delta_posterior_cov_eq`, `kronecker_delta_posterior_var_ge_one`.
* Sparse approximation error decompositions and inducing-point bounds (Section 6.3, Eq. (65)):
  `sparsePosteriorLpLaw`, `sparse_wasserstein_L2_prior_le`, `sparse_wasserstein_L2_error_le`,
  `sparsePosteriorCovKernel`, `cov_sparseUpdate_eq_sparsePosteriorCovKernel`,
  `sparsePosteriorCovKernel_sub_eq_covUpdateOp`, `sparse_posterior_cov_error_le`,
  `exists_rff_sparse_posterior_cov_error_bound`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace Matrix

namespace Papers.arxiv_2011_04026

section MisspecifiedPriorCounterexample

/-- Kronecker delta white-noise covariance kernel `\delta(x, x') = 1` if `x = x'` and `0`
otherwise. -/
def kroneckerDelta {X : Type*} [DecidableEq X] (x x' : X) : ℝ := if x = x' then 1 else 0

/-- Defining formula for `kroneckerDelta`. -/
theorem kroneckerDelta_def {X : Type*} [DecidableEq X] (x x' : X) :
    kroneckerDelta x x' = if x = x' then 1 else 0 := rfl

/-- On any injective family of locations `xn`, the Gram matrix of `kroneckerDelta` is the
identity matrix `1`. -/
theorem gramMatrix_kroneckerDelta_eq_one {X : Type*} [DecidableEq X] {n : ℕ}
    {xn : Fin n → X} (hxn : Function.Injective xn) :
    gramMatrix kroneckerDelta xn = 1 := by
  ext i j; simp [gramMatrix_apply, kroneckerDelta_def, Matrix.one_apply, hxn.eq_iff]

/-- On any injective family of locations `xn`, the Gram matrix of `kroneckerDelta` is positive
definite. -/
theorem posDef_gramMatrix_kroneckerDelta {X : Type*} [DecidableEq X] {n : ℕ}
    {xn : Fin n → X} (hxn : Function.Injective xn) :
    (gramMatrix kroneckerDelta xn).PosDef := by
  rw [gramMatrix_kroneckerDelta_eq_one hxn]; exact Matrix.PosDef.one

private lemma quad_weightFun_eq_gram_inv_sq {X : Type*} {n m : ℕ}
    {k : X → X → ℝ} (hk_symm : ∀ x x', k x x' = k x' x)
    (xn : Fin n → X) (xstar : Fin m → X) (a b : Fin m) :
    ∑ s : Fin n, weightFun k xn (xstar a) s * weightFun k xn (xstar b) s =
      ((Matrix.of fun r (j : Fin n) ↦ k (xstar r) (xn j)) *
        ((gramMatrix k xn)⁻¹ * (gramMatrix k xn)⁻¹) *
        (Matrix.of fun (j : Fin n) c ↦ k (xn j) (xstar c))) a b := by
  have hK_tr : (gramMatrix k xn)ᵀ = gramMatrix k xn := by ext i j; exact hk_symm (xn j) (xn i)
  have hKinv_symm : ∀ i j : Fin n, (gramMatrix k xn)⁻¹ i j = (gramMatrix k xn)⁻¹ j i := fun i j ↦
    congrFun (congrFun (by rw [Matrix.transpose_nonsing_inv, hK_tr] :
      (gramMatrix k xn)⁻¹ᵀ = (gramMatrix k xn)⁻¹) j) i
  simp only [weightFun_def, Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; conv_lhs => arg 2; ext t; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  exact Finset.sum_congr rfl fun s _ ↦ by rw [hk_symm (xn r) (xstar a), hKinv_symm r s]; ring

/-- **Misspecified prior counterexample (posterior covariance formula)**: when an approximate
prior `\tilde{f}` has Kronecker delta covariance, the training points `xn` are distinct, and
the test points `xstar` are distinct and disjoint from `xn`, updating `\tilde{f}` with the
canonical kernel weights of a symmetric kernel `k` yields posterior covariance
`\mathbf{I} + \mathbf{K}_{*,n} \mathbf{K}_{n,n}^{-2} \mathbf{K}_{n,*}`. -/
theorem kronecker_delta_posterior_cov_eq {X Ω : Type*} [DecidableEq X] [MeasurableSpace Ω]
    {m n : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {k : X → X → ℝ} (hk_symm : ∀ x x', k x x' = k x' x)
    {xn : Fin n → X} (hxn : Function.Injective xn)
    {xstar : Fin m → X} (hxstar : Function.Injective xstar)
    (hdisj : ∀ (a : Fin m) (j : Fin n), xstar a ≠ xn j)
    (y : EuclideanSpace ℝ (Fin n))
    {f_tilde : X → Ω → ℝ}
    (hf_mem : ∀ x : X, MemLp (f_tilde x) 2 P)
    (hf_cov : ∀ x x' : X, cov[f_tilde x, f_tilde x'; P] = kroneckerDelta x x')
    (a b : Fin m) :
    cov[fun ω ↦ f_tilde (xstar a) ω +
          ∑ j : Fin n, weightFun k xn (xstar a) j * (y.ofLp j - f_tilde (xn j) ω),
        fun ω ↦ f_tilde (xstar b) ω +
          ∑ j : Fin n, weightFun k xn (xstar b) j * (y.ofLp j - f_tilde (xn j) ω); P] =
      ((1 : Matrix (Fin m) (Fin m) ℝ) +
        (Matrix.of fun r (j : Fin n) ↦ k (xstar r) (xn j)) *
          ((gramMatrix k xn)⁻¹ * (gramMatrix k xn)⁻¹) *
          (Matrix.of fun (j : Fin n) c ↦ k (xn j) (xstar c))) a b := by
  rw [cov_decoupledUpdate_eq hf_mem hf_cov (weightFun k xn) xn y (xstar a) (xstar b),
    show kroneckerDelta (xstar a) (xstar b) = (1 : Matrix (Fin m) (Fin m) ℝ) a b by
      simp [kroneckerDelta_def, Matrix.one_apply, hxstar.eq_iff],
    Finset.sum_eq_zero fun j _ ↦ by simp [kroneckerDelta_def, hdisj a j],
    Finset.sum_eq_zero fun i _ ↦ by simp [kroneckerDelta_def, (hdisj b i).symm],
    show ∑ i : Fin n, ∑ j : Fin n,
        weightFun k xn (xstar a) i * kroneckerDelta (xn i) (xn j) * weightFun k xn (xstar b) j =
      ((Matrix.of fun r (j : Fin n) ↦ k (xstar r) (xn j)) *
        ((gramMatrix k xn)⁻¹ * (gramMatrix k xn)⁻¹) *
        (Matrix.of fun (j : Fin n) c ↦ k (xn j) (xstar c))) a b by
      rw [show ∑ i : Fin n, ∑ j : Fin n,
            weightFun k xn (xstar a) i * kroneckerDelta (xn i) (xn j) * weightFun k xn (xstar b) j =
          ∑ s : Fin n, weightFun k xn (xstar a) s * weightFun k xn (xstar b) s from
        Finset.sum_congr rfl fun s _ ↦ by simp [kroneckerDelta_def, hxn.eq_iff]]
      exact quad_weightFun_eq_gram_inv_sq hk_symm xn xstar a b]
  simp

/-- **Misspecified prior counterexample (variance lower bound)**: under a Kronecker delta prior,
the posterior variance at every test point disjoint from the training locations is at least `1`
regardless of the number of training points `n`. -/
theorem kronecker_delta_posterior_var_ge_one {X Ω : Type*} [DecidableEq X] [MeasurableSpace Ω]
    {m n : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {k : X → X → ℝ} (hk_symm : ∀ x x', k x x' = k x' x)
    {xn : Fin n → X} (hxn : Function.Injective xn)
    {xstar : Fin m → X} (hxstar : Function.Injective xstar)
    (hdisj : ∀ (a : Fin m) (j : Fin n), xstar a ≠ xn j)
    (y : EuclideanSpace ℝ (Fin n))
    {f_tilde : X → Ω → ℝ} (hf_mem : ∀ x : X, MemLp (f_tilde x) 2 P)
    (hf_cov : ∀ x x' : X, cov[f_tilde x, f_tilde x'; P] = kroneckerDelta x x') (a : Fin m) :
    1 ≤ cov[fun ω ↦ f_tilde (xstar a) ω +
          ∑ j : Fin n, weightFun k xn (xstar a) j * (y.ofLp j - f_tilde (xn j) ω),
        fun ω ↦ f_tilde (xstar a) ω +
          ∑ j : Fin n, weightFun k xn (xstar a) j * (y.ofLp j - f_tilde (xn j) ω); P] := by
  rw [kronecker_delta_posterior_cov_eq hk_symm hxn hxstar hdisj y hf_mem hf_cov a a]
  simp only [Matrix.add_apply, Matrix.one_apply, ↓reduceIte, le_add_iff_nonneg_right]
  rw [← quad_weightFun_eq_gram_inv_sq hk_symm xn xstar a a]
  exact Finset.sum_nonneg fun s _ ↦ by simpa only [sq] using sq_nonneg (weightFun k xn (xstar a) s)

end MisspecifiedPriorCounterexample

section SparseApproximationError

private lemma comap_subtype_volume_univ_sparse {d : ℕ} {s : Set (EuclideanSpace ℝ (Fin d))}
    (hs : IsCompact s) :
    (MeasureTheory.volume.comap (Subtype.val : s → EuclideanSpace ℝ (Fin d))) Set.univ =
      MeasureTheory.volume s :=
  ((MeasurableEmbedding.subtype_coe hs.measurableSet).comap_apply
    MeasureTheory.volume Set.univ).trans (by simp)

/-- `L^2(s)` path law of a sparse pathwise posterior `(g \mid u)` formed from a prior sample-path
law `μ_prior : Measure C(s, ℝ)` and an independent inducing law
`q_u : Measure (EuclideanSpace ℝ (Fin m))` at inducing locations `zn : Fin m → s`. -/
noncomputable def sparsePosteriorLpLaw {d m : ℕ} {s : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace s] [MeasurableSpace C(s, ℝ)]
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (k_cont : C(s × s, ℝ)) (hk_cont : ∀ p : s × s, k_cont p = k p.1.1 p.2.1)
    (zn : Fin m → s)
    [MeasurableSpace (MeasureTheory.Lp ℝ 2
      (MeasureTheory.volume.comap (Subtype.val : s → EuclideanSpace ℝ (Fin d))))]
    (μ_prior : Measure C(s, ℝ)) (q_u : Measure (EuclideanSpace ℝ (Fin m))) :
    Measure (MeasureTheory.Lp ℝ 2
      (MeasureTheory.volume.comap (Subtype.val : s → EuclideanSpace ℝ (Fin d)))) :=
  (μ_prior.prod q_u).map
    (fun gu ↦ continuousToLp (pathwiseCondContinuousMap k k_cont hk_cont zn gu.2 gu.1))

/-- Defining formula for `sparsePosteriorLpLaw`. -/
theorem sparsePosteriorLpLaw_def {d m : ℕ} {s : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace s] [MeasurableSpace C(s, ℝ)]
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (k_cont : C(s × s, ℝ)) (hk_cont : ∀ p : s × s, k_cont p = k p.1.1 p.2.1)
    (zn : Fin m → s)
    [MeasurableSpace (MeasureTheory.Lp ℝ 2
      (MeasureTheory.volume.comap (Subtype.val : s → EuclideanSpace ℝ (Fin d))))]
    (μ_prior : Measure C(s, ℝ)) (q_u : Measure (EuclideanSpace ℝ (Fin m))) :
    sparsePosteriorLpLaw k k_cont hk_cont zn μ_prior q_u =
      (μ_prior.prod q_u).map
        (fun gu ↦ continuousToLp (pathwiseCondContinuousMap k k_cont hk_cont zn gu.2 gu.1)) :=
  rfl

private lemma continuous_sparseMeanContinuousMap {d m : ℕ} {s : Set (EuclideanSpace ℝ (Fin d))}
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (k_cont : C(s × s, ℝ)) (hk_cont : ∀ p : s × s, k_cont p = k p.1.1 p.2.1)
    (zn : Fin m → s) :
    Continuous (fun u : EuclideanSpace ℝ (Fin m) ↦
      ({ toFun := fun x : s ↦ ∑ i : Fin m, weightFun k (fun j ↦ (zn j).1) x.1 i * u.ofLp i
         continuous_toFun := by
           refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
           simp only [weightFun_def]
           refine (continuous_finsetSum Finset.univ fun r _ ↦ continuous_const.mul ?_).mul
             continuous_const
           have heq : (fun x : s ↦ k (zn r).1 x.1) = fun x : s ↦ k_cont (zn r, x) :=
             funext fun x ↦ (hk_cont (zn r, x)).symm
           rw [heq]
           exact k_cont.continuous.comp
             ((continuous_const (y := zn r)).prodMk continuous_id) } : C(s, ℝ))) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  simp only [Function.uncurry_def, ContinuousMap.coe_mk]
  refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
  have hξ_cont : Continuous (fun x : s ↦ weightFun k (fun j ↦ (zn j).1) x.1 i) := by
    simp only [weightFun_def]
    refine continuous_finsetSum Finset.univ fun r _ ↦ continuous_const.mul ?_
    have heq : (fun x : s ↦ k (zn r).1 x.1) = fun x : s ↦ k_cont (zn r, x) :=
      funext fun x ↦ (hk_cont (zn r, x)).symm
    rw [heq]
    exact k_cont.continuous.comp ((continuous_const (y := zn r)).prodMk continuous_id)
  exact (hξ_cont.comp continuous_snd).mul
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_fst)

private lemma continuous_continuousToLp_sparse {d : ℕ} {s : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace s] :
    Continuous (continuousToLp (s := s)) := by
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

/-- **Sparse prior-approximation `2`-Wasserstein bound**: for inducing locations `zn : Fin m → s`
and any shared inducing probability law `q_u`, the `2`-Wasserstein distance in `L^2(s)` between the
sparse approximate posterior `(\tilde{f} \mid u)` and the sparse prior-updated process `(f \mid u)`
is bounded by `C₁(zn) * W_{2, C(s)}(\tilde{\mu}, \mu)`, where `C₁(zn)` is
`wassersteinLipschitzConst k k_cont zn`. -/
theorem sparse_wasserstein_L2_prior_le {d m : ℕ} {s : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace s]
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (k_cont : C(s × s, ℝ)) (hk_cont : ∀ p : s × s, k_cont p = k p.1.1 p.2.1)
    (zn : Fin m → s)
    [MeasurableSpace C(s, ℝ)] [OpensMeasurableSpace C(s, ℝ)]
    [MeasurableSpace (MeasureTheory.Lp ℝ 2
      (MeasureTheory.volume.comap (Subtype.val : s → EuclideanSpace ℝ (Fin d))))]
    [BorelSpace (MeasureTheory.Lp ℝ 2
      (MeasureTheory.volume.comap (Subtype.val : s → EuclideanSpace ℝ (Fin d))))]
    (μtilde μ : Measure C(s, ℝ))
    [IsProbabilityMeasure μtilde] [IsProbabilityMeasure μ]
    (q_u : Measure (EuclideanSpace ℝ (Fin m))) [IsProbabilityMeasure q_u] :
    TauCeti.wassersteinEDist 2
        (sparsePosteriorLpLaw k k_cont hk_cont zn μtilde q_u)
        (sparsePosteriorLpLaw k k_cont hk_cont zn μ q_u) ≤
      ENNReal.ofReal (wassersteinLipschitzConst k k_cont zn) *
        TauCeti.wassersteinEDist 2 μtilde μ := by
  have hs : IsCompact s := isCompact_iff_compactSpace.mpr ‹CompactSpace s›
  let ν : Measure s := MeasureTheory.volume.comap (Subtype.val : s → EuclideanSpace ℝ (Fin d))
  have : IsFiniteMeasure ν := ⟨by rw [comap_subtype_volume_univ_sparse hs]; exact hs.measure_lt_top⟩
  have : SecondCountableTopology (EuclideanSpace ℝ (Fin d)) :=
    (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.secondCountableTopology
  have : SecondCountableTopology s := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : SecondCountableTopology C(s, ℝ) := inferInstance
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have : SecondCountableTopology (MeasureTheory.Lp ℝ 2 ν) := inferInstance
  let T₀ : C(s, ℝ) → MeasureTheory.Lp ℝ 2 ν :=
    continuousToLp ∘ pathwiseCondContinuousMap k k_cont hk_cont zn 0
  have hT₀_lip : LipschitzWith
      ⟨wassersteinLipschitzConst k k_cont zn, wassersteinLipschitzConst_nonneg k k_cont zn⟩ T₀ :=
    LipschitzWith.of_dist_le_mul fun g₁ g₂ ↦ by
      dsimp only [T₀, Function.comp_apply]
      rw [dist_eq_norm, dist_eq_norm g₁ g₂]
      exact norm_continuousToLp_pathwiseCond_sub_le k k_cont hk_cont zn 0 g₁ g₂
  have hT₀_meas : Measurable T₀ := hT₀_lip.continuous.measurable
  let M_cm : EuclideanSpace ℝ (Fin m) → C(s, ℝ) := fun u ↦
    { toFun := fun x : s ↦ ∑ i : Fin m, weightFun k (fun j ↦ (zn j).1) x.1 i * u.ofLp i
      continuous_toFun := by
        refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
        simp only [weightFun_def]
        refine (continuous_finsetSum Finset.univ fun r _ ↦ continuous_const.mul ?_).mul
          continuous_const
        have heq : (fun x : s ↦ k (zn r).1 x.1) = fun x : s ↦ k_cont (zn r, x) :=
          funext fun x ↦ (hk_cont (zn r, x)).symm
        rw [heq]
        exact k_cont.continuous.comp ((continuous_const (y := zn r)).prodMk continuous_id) }
  let M_lp : EuclideanSpace ℝ (Fin m) → MeasureTheory.Lp ℝ 2 ν := continuousToLp ∘ M_cm
  have hM_cont : Continuous M_lp :=
    continuous_continuousToLp_sparse.comp (continuous_sparseMeanContinuousMap k k_cont hk_cont zn)
  let Φ : MeasureTheory.Lp ℝ 2 ν × EuclideanSpace ℝ (Fin m) → MeasureTheory.Lp ℝ 2 ν :=
    fun p ↦ p.1 + M_lp p.2
  have hΦ_meas : Measurable Φ :=
    (continuous_fst.add (hM_cont.comp continuous_snd)).measurable
  have hΦ_lip : ∀ u : EuclideanSpace ℝ (Fin m), LipschitzWith 1 (fun z ↦ Φ (z, u)) :=
    fun u ↦ (isometry_add_right (M_lp u)).lipschitzWith
  have hrew (η : Measure C(s, ℝ)) [IsProbabilityMeasure η] :
      sparsePosteriorLpLaw k k_cont hk_cont zn η q_u = ((η.map T₀).prod q_u).map Φ := by
    have hprod : (η.map T₀).prod q_u = (η.prod q_u).map (Prod.map T₀ id) := by
      simpa only [Measure.map_id] using Measure.map_prod_map η q_u hT₀_meas measurable_id
    rw [hprod, Measure.map_map hΦ_meas (hT₀_meas.prodMap measurable_id), sparsePosteriorLpLaw_def]
    refine congrArg (Measure.map · (η.prod q_u)) (funext fun gu ↦ ?_)
    change continuousToLp (pathwiseCondContinuousMap k k_cont hk_cont zn gu.2 gu.1) =
      continuousToLp (pathwiseCondContinuousMap k k_cont hk_cont zn 0 gu.1) +
        continuousToLp (M_cm gu.2)
    have hcm_eq : pathwiseCondContinuousMap k k_cont hk_cont zn gu.2 gu.1 =
        pathwiseCondContinuousMap k k_cont hk_cont zn 0 gu.1 + M_cm gu.2 := by
      ext x
      simp only [ContinuousMap.add_apply, pathwiseCondContinuousMap_apply, M_cm,
        ContinuousMap.coe_mk, WithLp.ofLp_zero, Pi.zero_apply, sub_eq_add_neg, mul_add,
        zero_add, Finset.sum_add_distrib]
      ring
    rw [hcm_eq]
    refine Lp.ext ?_
    filter_upwards [continuousToLp_coeFn
        (pathwiseCondContinuousMap k k_cont hk_cont zn 0 gu.1 + M_cm gu.2),
      Lp.coeFn_add
        (continuousToLp (pathwiseCondContinuousMap k k_cont hk_cont zn 0 gu.1))
        (continuousToLp (M_cm gu.2)),
      continuousToLp_coeFn (pathwiseCondContinuousMap k k_cont hk_cont zn 0 gu.1),
      continuousToLp_coeFn (M_cm gu.2)] with x h12 hadd h1 h2
    rw [h12, hadd, Pi.add_apply, h1, h2]; rfl
  rw [hrew μtilde, hrew μ]
  exact (TauCeti.wassersteinEDist_map_prod_le measurable_edist measurable_edist hΦ_meas hΦ_lip
    (μtilde.map T₀) (μ.map T₀) q_u).trans
    (wasserstein_L2_posterior_le k k_cont hk_cont zn 0 μtilde μ)

/-- **Sparse posterior `2`-Wasserstein decomposition and error bound**: for inducing locations
`zn : Fin m → s`, training locations `xn : Fin n → s`, observation `y`, and independent inducing
law `q_u`, the `2`-Wasserstein distance in `L^2(s)` between the sparse approximate posterior
`(\tilde{f} \mid u)` and the exact posterior `(f \mid y)` decomposes into the prior-approximation
term plus the sparse-update term, and is bounded above by
`C₁(zn) * W_{2, C(s)}(\tilde{\mu}, \mu) + W_{2, L^2(s)}(f \mid u, f \mid y)`. -/
theorem sparse_wasserstein_L2_error_le {d m n : ℕ} {s : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace s]
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (k_cont : C(s × s, ℝ)) (hk_cont : ∀ p : s × s, k_cont p = k p.1.1 p.2.1)
    (zn : Fin m → s) (xn : Fin n → s) (y : EuclideanSpace ℝ (Fin n))
    [MeasurableSpace C(s, ℝ)] [OpensMeasurableSpace C(s, ℝ)]
    [MeasurableSpace (MeasureTheory.Lp ℝ 2
      (MeasureTheory.volume.comap (Subtype.val : s → EuclideanSpace ℝ (Fin d))))]
    [BorelSpace (MeasureTheory.Lp ℝ 2
      (MeasureTheory.volume.comap (Subtype.val : s → EuclideanSpace ℝ (Fin d))))]
    (μtilde μ : Measure C(s, ℝ))
    [IsProbabilityMeasure μtilde] [IsProbabilityMeasure μ]
    (q_u : Measure (EuclideanSpace ℝ (Fin m))) [IsProbabilityMeasure q_u] :
    TauCeti.wassersteinEDist 2
        (sparsePosteriorLpLaw k k_cont hk_cont zn μtilde q_u)
        (μ.map (continuousToLp ∘ pathwiseCondContinuousMap k k_cont hk_cont xn y)) ≤
      TauCeti.wassersteinEDist 2
        (sparsePosteriorLpLaw k k_cont hk_cont zn μtilde q_u)
        (sparsePosteriorLpLaw k k_cont hk_cont zn μ q_u) +
        TauCeti.wassersteinEDist 2
          (sparsePosteriorLpLaw k k_cont hk_cont zn μ q_u)
          (μ.map (continuousToLp ∘ pathwiseCondContinuousMap k k_cont hk_cont xn y)) ∧
    TauCeti.wassersteinEDist 2
        (sparsePosteriorLpLaw k k_cont hk_cont zn μtilde q_u)
        (μ.map (continuousToLp ∘ pathwiseCondContinuousMap k k_cont hk_cont xn y)) ≤
      ENNReal.ofReal (wassersteinLipschitzConst k k_cont zn) *
        TauCeti.wassersteinEDist 2 μtilde μ +
        TauCeti.wassersteinEDist 2
          (sparsePosteriorLpLaw k k_cont hk_cont zn μ q_u)
          (μ.map (continuousToLp ∘ pathwiseCondContinuousMap k k_cont hk_cont xn y)) := by
  have hs : IsCompact s := isCompact_iff_compactSpace.mpr ‹CompactSpace s›
  let ν : Measure s := MeasureTheory.volume.comap (Subtype.val : s → EuclideanSpace ℝ (Fin d))
  have : IsFiniteMeasure ν := ⟨by rw [comap_subtype_volume_univ_sparse hs]; exact hs.measure_lt_top⟩
  have : SecondCountableTopology (EuclideanSpace ℝ (Fin d)) :=
    (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.secondCountableTopology
  have : SecondCountableTopology s := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : SecondCountableTopology C(s, ℝ) := inferInstance
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have : SecondCountableTopology (MeasureTheory.Lp ℝ 2 ν) := inferInstance
  have : StandardBorelSpace (MeasureTheory.Lp ℝ 2 ν) := inferInstance
  have hT₀_lip : LipschitzWith
      ⟨wassersteinLipschitzConst k k_cont zn, wassersteinLipschitzConst_nonneg k k_cont zn⟩
      (continuousToLp ∘ pathwiseCondContinuousMap k k_cont hk_cont zn 0) :=
    LipschitzWith.of_dist_le_mul fun g₁ g₂ ↦ by
      dsimp only [Function.comp_apply]
      rw [dist_eq_norm, dist_eq_norm g₁ g₂]
      exact norm_continuousToLp_pathwiseCond_sub_le k k_cont hk_cont zn 0 g₁ g₂
  let M_cm : EuclideanSpace ℝ (Fin m) → C(s, ℝ) := fun u ↦
    { toFun := fun x : s ↦ ∑ i : Fin m, weightFun k (fun j ↦ (zn j).1) x.1 i * u.ofLp i
      continuous_toFun := by
        refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
        simp only [weightFun_def]
        refine (continuous_finsetSum Finset.univ fun r _ ↦ continuous_const.mul ?_).mul
          continuous_const
        have heq : (fun x : s ↦ k (zn r).1 x.1) = fun x : s ↦ k_cont (zn r, x) :=
          funext fun x ↦ (hk_cont (zn r, x)).symm
        rw [heq]
        exact k_cont.continuous.comp ((continuous_const (y := zn r)).prodMk continuous_id) }
  have hjoint_meas :
      Measurable (fun gu : C(s, ℝ) × EuclideanSpace ℝ (Fin m) ↦
        continuousToLp (pathwiseCondContinuousMap k k_cont hk_cont zn gu.2 gu.1)) := by
    have heq : (fun gu : C(s, ℝ) × EuclideanSpace ℝ (Fin m) ↦
        continuousToLp (pathwiseCondContinuousMap k k_cont hk_cont zn gu.2 gu.1)) =
      fun gu ↦ continuousToLp (pathwiseCondContinuousMap k k_cont hk_cont zn 0 gu.1) +
        continuousToLp (M_cm gu.2) := by
      funext gu
      have hcm_eq : pathwiseCondContinuousMap k k_cont hk_cont zn gu.2 gu.1 =
          pathwiseCondContinuousMap k k_cont hk_cont zn 0 gu.1 + M_cm gu.2 := by
        ext x
        simp only [ContinuousMap.add_apply, pathwiseCondContinuousMap_apply, M_cm,
          ContinuousMap.coe_mk, WithLp.ofLp_zero, Pi.zero_apply, sub_eq_add_neg, mul_add,
          zero_add, Finset.sum_add_distrib]
        ring
      rw [hcm_eq]
      refine Lp.ext ?_
      filter_upwards [continuousToLp_coeFn
          (pathwiseCondContinuousMap k k_cont hk_cont zn 0 gu.1 + M_cm gu.2),
        Lp.coeFn_add
          (continuousToLp (pathwiseCondContinuousMap k k_cont hk_cont zn 0 gu.1))
          (continuousToLp (M_cm gu.2)),
        continuousToLp_coeFn (pathwiseCondContinuousMap k k_cont hk_cont zn 0 gu.1),
        continuousToLp_coeFn (M_cm gu.2)] with x h12 hadd h1 h2
      rw [h12, hadd, Pi.add_apply, h1, h2]; rfl
    rw [heq]
    exact (hT₀_lip.continuous.comp continuous_fst |>.add
      ((continuous_continuousToLp_sparse.comp
        (continuous_sparseMeanContinuousMap k k_cont hk_cont zn)).comp continuous_snd)).measurable
  have : IsProbabilityMeasure (sparsePosteriorLpLaw k k_cont hk_cont zn μ q_u) := by
    rw [sparsePosteriorLpLaw_def]
    exact (Measure.isProbabilityMeasure_map_iff hjoint_meas.aemeasurable).mpr inferInstance
  have htri :
      TauCeti.wassersteinEDist 2
          (sparsePosteriorLpLaw k k_cont hk_cont zn μtilde q_u)
          (μ.map (continuousToLp ∘ pathwiseCondContinuousMap k k_cont hk_cont xn y)) ≤
        TauCeti.wassersteinEDist 2
          (sparsePosteriorLpLaw k k_cont hk_cont zn μtilde q_u)
          (sparsePosteriorLpLaw k k_cont hk_cont zn μ q_u) +
          TauCeti.wassersteinEDist 2
            (sparsePosteriorLpLaw k k_cont hk_cont zn μ q_u)
            (μ.map (continuousToLp ∘ pathwiseCondContinuousMap k k_cont hk_cont xn y)) :=
    TauCeti.wassersteinEDist_triangle measurable_edist (by norm_num : (1 : ℝ≥0∞) ≤ 2) _ _ _
  refine ⟨htri, htri.trans ?_⟩
  gcongr
  exact sparse_wasserstein_L2_prior_le k k_cont hk_cont zn μtilde μ q_u

/-- Continuous posterior covariance kernel on `C(s × s, ℝ)` of a sparse pathwise update
`g(x) + \sum_{i=1}^m \xi_i(x) (u_i - g(z_i))` at inducing locations `zn : Fin m → s` with
independent inducing covariance `Sigma_u` and prior covariance kernel `c : C(s × s, ℝ)`. -/
noncomputable def sparsePosteriorCovKernel {X : Type*} [TopologicalSpace X] {m : ℕ}
    {s : Set X} [CompactSpace s]
    (k : X → X → ℝ) (k_cont : C(s × s, ℝ)) (hk_cont : ∀ p : s × s, k_cont p = k p.1.1 p.2.1)
    (zn : Fin m → s) (Sigma_u : Matrix (Fin m) (Fin m) ℝ) (c : C(s × s, ℝ)) :
    C(s × s, ℝ) :=
  covUpdateOp k k_cont hk_cont zn c +
    { toFun := fun p : s × s ↦
        ∑ i : Fin m, ∑ j : Fin m,
          weightFun k (fun r ↦ (zn r).1) p.1.1 i * Sigma_u i j *
            weightFun k (fun r ↦ (zn r).1) p.2.1 j
      continuous_toFun := by
        have hξ_cont (i : Fin m) :
            Continuous (fun x : s ↦ weightFun k (fun r ↦ (zn r).1) x.1 i) := by
          simp only [weightFun_def]
          refine continuous_finsetSum Finset.univ fun r _ ↦ continuous_const.mul ?_
          have heq : (fun x : s ↦ k (zn r).1 x.1) = fun x : s ↦ k_cont (zn r, x) :=
            funext fun x ↦ (hk_cont (zn r, x)).symm
          rw [heq]
          exact k_cont.continuous.comp ((continuous_const (y := zn r)).prodMk continuous_id)
        refine continuous_finsetSum Finset.univ fun i _ ↦
          continuous_finsetSum Finset.univ fun j _ ↦ ?_
        exact (((hξ_cont i).comp continuous_fst).mul continuous_const).mul
          ((hξ_cont j).comp continuous_snd) }

/-- Pointwise evaluation of `sparsePosteriorCovKernel`. -/
@[simp]
theorem sparsePosteriorCovKernel_apply {X : Type*} [TopologicalSpace X] {m : ℕ}
    {s : Set X} [CompactSpace s]
    (k : X → X → ℝ) (k_cont : C(s × s, ℝ)) (hk_cont : ∀ p : s × s, k_cont p = k p.1.1 p.2.1)
    (zn : Fin m → s) (Sigma_u : Matrix (Fin m) (Fin m) ℝ) (c : C(s × s, ℝ)) (p : s × s) :
    sparsePosteriorCovKernel k k_cont hk_cont zn Sigma_u c p =
      covUpdateOp k k_cont hk_cont zn c p +
        ∑ i : Fin m, ∑ j : Fin m,
          weightFun k (fun r ↦ (zn r).1) p.1.1 i * Sigma_u i j *
            weightFun k (fun r ↦ (zn r).1) p.2.1 j :=
  rfl

/-- For any `L^2` process `g` on `s` with covariance kernel `c : C(s × s, ℝ)` and any independent
inducing vector `u` with covariance matrix `Sigma_u`, the sparse pathwise update
`g(x) + \sum_{i=1}^m \xi_i(x) (u_i - g(z_i))` has posterior covariance kernel
`sparsePosteriorCovKernel k k_cont hk_cont zn Sigma_u c`. -/
theorem cov_sparseUpdate_eq_sparsePosteriorCovKernel {X Ω : Type*} [TopologicalSpace X]
    [MeasurableSpace Ω] {m : ℕ} {s : Set X} [CompactSpace s]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (k : X → X → ℝ) (k_cont : C(s × s, ℝ)) (hk_cont : ∀ p : s × s, k_cont p = k p.1.1 p.2.1)
    (zn : Fin m → s) {Sigma_u : Matrix (Fin m) (Fin m) ℝ}
    {g : X → Ω → ℝ} {c : C(s × s, ℝ)}
    (hg_mem : ∀ a : s, MemLp (g a.1) 2 P)
    (hg_cov : ∀ a b : s, cov[g a.1, g b.1; P] = c (a, b))
    {u : Ω → EuclideanSpace ℝ (Fin m)}
    (hu_mem : ∀ i : Fin m, MemLp (fun ω ↦ (u ω).ofLp i) 2 P)
    (hu_cov : ∀ i j : Fin m, cov[fun ω ↦ (u ω).ofLp i, fun ω ↦ (u ω).ofLp j; P] = Sigma_u i j)
    (hind : IndepFun u (fun ω (a : s) ↦ g a.1 ω) P) (p : s × s) :
    cov[fun ω ↦ g p.1.1 ω +
          ∑ i : Fin m, weightFun k (fun r ↦ (zn r).1) p.1.1 i * ((u ω).ofLp i - g (zn i).1 ω),
        fun ω ↦ g p.2.1 ω +
          ∑ j : Fin m, weightFun k (fun r ↦ (zn r).1) p.2.1 j * ((u ω).ofLp j - g (zn j).1 ω); P] =
      sparsePosteriorCovKernel k k_cont hk_cont zn Sigma_u c p := by
  let ξ (a : s) (i : Fin m) : ℝ := weightFun k (fun r ↦ (zn r).1) a.1 i
  let A (a : s) (ω : Ω) : ℝ :=
    g a.1 ω + ∑ i : Fin m, ξ a i * ((0 : EuclideanSpace ℝ (Fin m)).ofLp i - g (zn i).1 ω)
  let B (a : s) (ω : Ω) : ℝ := ∑ i : Fin m, ξ a i * (u ω).ofLp i
  have hrew (a : s) :
      (fun ω ↦ g a.1 ω + ∑ i : Fin m, ξ a i * ((u ω).ofLp i - g (zn i).1 ω)) = A a + B a := by
    ext ω
    simp only [A, B, Pi.add_apply, WithLp.ofLp_zero, Pi.zero_apply, zero_sub, mul_neg,
      Finset.sum_neg_distrib, mul_sub, Finset.sum_sub_distrib]
    ring
  have hA_mem (a : s) : MemLp (A a) 2 P := by
    refine (hg_mem a).add ?_
    have heq :
        (fun ω ↦ ∑ i : Fin m, ξ a i * ((0 : EuclideanSpace ℝ (Fin m)).ofLp i - g (zn i).1 ω)) =
        ∑ i : Fin m, fun ω ↦ ξ a i * (0 - g (zn i).1 ω) := by ext ω; simp
    rw [heq]
    exact memLp_finsetSum' Finset.univ fun i _ ↦
      ((memLp_const 0).sub (hg_mem (zn i))).const_mul (ξ a i)
  have hB_mem (a : s) : MemLp (B a) 2 P := by
    have heq : B a = ∑ i : Fin m, fun ω ↦ ξ a i * (u ω).ofLp i := by ext ω; simp [B]
    rw [heq]
    exact memLp_finsetSum' Finset.univ fun i _ ↦ (hu_mem i).const_mul (ξ a i)
  have hind_AB (a b : s) : IndepFun (B a) (A b) P := by
    have hB_fn : B a = (fun v : EuclideanSpace ℝ (Fin m) ↦ ∑ i : Fin m, ξ a i * v.ofLp i) ∘ u :=
      rfl
    have hA_fn : A b = (fun h : s → ℝ ↦
        h b + ∑ i : Fin m, ξ b i * ((0 : EuclideanSpace ℝ (Fin m)).ofLp i - h (zn i))) ∘
        (fun ω (z : s) ↦ g z.1 ω) := rfl
    have hm1 : Measurable (fun v : EuclideanSpace ℝ (Fin m) ↦ ∑ i : Fin m, ξ a i * v.ofLp i) :=
      (continuous_finsetSum Finset.univ fun i _ ↦
        continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i).continuous).measurable
    have hm2 : Measurable (fun h : s → ℝ ↦
        h b + ∑ i : Fin m, ξ b i * ((0 : EuclideanSpace ℝ (Fin m)).ofLp i - h (zn i))) := by
      refine (measurable_pi_apply b).add ?_
      exact Finset.measurable_sum Finset.univ fun i _ ↦
        measurable_const.mul (measurable_const.sub (measurable_pi_apply (zn i)))
    rw [hB_fn, hA_fn]
    exact hind.comp hm1 hm2
  have hcov_AB (a b : s) : cov[A b, B a; P] = 0 :=
    (hind_AB a b).symm.covariance_eq_zero (hA_mem b) (hB_mem a)
  have hcov_BA (a b : s) : cov[B a, A b; P] = 0 :=
    (hind_AB a b).covariance_eq_zero (hB_mem a) (hA_mem b)
  have hcov_BB : cov[B p.1, B p.2; P] =
      ∑ i : Fin m, ∑ j : Fin m, ξ p.1 i * Sigma_u i j * ξ p.2 j := by
    dsimp only [B]
    rw [covariance_fun_sum_left (fun i ↦ (hu_mem i).const_mul (ξ p.1 i)) (hB_mem p.2)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [covariance_fun_sum_right (fun j ↦ (hu_mem j).const_mul (ξ p.2 j))
      ((hu_mem i).const_mul (ξ p.1 i))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [covariance_const_mul_left, covariance_const_mul_right, hu_cov i j]
    ring
  change cov[fun ω ↦ g p.1.1 ω + ∑ i : Fin m, ξ p.1 i * ((u ω).ofLp i - g (zn i).1 ω),
      fun ω ↦ g p.2.1 ω + ∑ j : Fin m, ξ p.2 j * ((u ω).ofLp j - g (zn j).1 ω); P] = _
  rw [hrew p.1, hrew p.2,
    covariance_add_left (hA_mem p.1) (hB_mem p.1) ((hA_mem p.2).add (hB_mem p.2)),
    covariance_add_right (hA_mem p.1) (hA_mem p.2) (hB_mem p.2),
    covariance_add_right (hB_mem p.1) (hA_mem p.2) (hB_mem p.2),
    hcov_AB p.2 p.1, hcov_BA p.1 p.2, add_zero, zero_add, hcov_BB,
    sparsePosteriorCovKernel_apply]
  congr 1
  exact cov_decoupledUpdate_eq_covUpdateOp k k_cont hk_cont zn 0 hg_mem hg_cov p

/-- Because the shared inducing covariance term cancels identically, the difference between two
sparse posterior covariance kernels with the same inducing distribution `(zn, Sigma_u)` equals
`covUpdateOp` applied to the prior kernel difference. -/
theorem sparsePosteriorCovKernel_sub_eq_covUpdateOp {X : Type*} [TopologicalSpace X] {m : ℕ}
    {s : Set X} [CompactSpace s]
    (k : X → X → ℝ) (k_cont : C(s × s, ℝ)) (hk_cont : ∀ p : s × s, k_cont p = k p.1.1 p.2.1)
    (zn : Fin m → s) (Sigma_u : Matrix (Fin m) (Fin m) ℝ) (c₁ c₂ : C(s × s, ℝ)) :
    sparsePosteriorCovKernel k k_cont hk_cont zn Sigma_u c₁ -
        sparsePosteriorCovKernel k k_cont hk_cont zn Sigma_u c₂ =
      covUpdateOp k k_cont hk_cont zn (c₁ - c₂) := by
  ext p
  simp only [ContinuousMap.sub_apply, sparsePosteriorCovKernel_apply, map_sub]
  ring

/-- **Sparse posterior covariance decomposition and error bound**: for `m ≥ 1` inducing locations
`zn : Fin m → s`, inducing covariance `Sigma_u`, random prior covariance kernel `k_tilde`, and
target posterior covariance kernel `k_exact_post : C(s × s, ℝ)` (for example
`covUpdateOp k k_cont hk_cont xn k_cont`), the expected supremum error of the sparse approximate
posterior covariance decomposes into the prior-approximation term plus the sparse-update term, and
is bounded by `C₂(zn) * E[‖k_tilde φ - k_cont‖] + ‖k^{(f \mid u)} - k^{(f \mid y)}‖`. -/
theorem sparse_posterior_cov_error_le {X Φ : Type*} [TopologicalSpace X] [MeasurableSpace Φ]
    {P : Measure Φ} [IsProbabilityMeasure P] {m : ℕ} (hm : 1 ≤ m) {s : Set X} [CompactSpace s]
    (k : X → X → ℝ) (k_cont : C(s × s, ℝ)) (hk_cont : ∀ p : s × s, k_cont p = k p.1.1 p.2.1)
    (zn : Fin m → s) (Sigma_u : Matrix (Fin m) (Fin m) ℝ)
    (k_exact_post : C(s × s, ℝ)) {k_tilde : Φ → C(s × s, ℝ)}
    (hk_meas :
      AEStronglyMeasurable (fun φ ↦ covUpdateOp k k_cont hk_cont zn (k_tilde φ - k_cont)) P)
    (hint_lhs : Integrable (fun φ ↦
      ‖sparsePosteriorCovKernel k k_cont hk_cont zn Sigma_u (k_tilde φ) - k_exact_post‖) P)
    (hint_prior : Integrable (fun φ ↦ ‖k_tilde φ - k_cont‖) P) :
    ∫ φ, ‖sparsePosteriorCovKernel k k_cont hk_cont zn Sigma_u (k_tilde φ) - k_exact_post‖ ∂P ≤
        (∫ φ, ‖sparsePosteriorCovKernel k k_cont hk_cont zn Sigma_u (k_tilde φ) -
            sparsePosteriorCovKernel k k_cont hk_cont zn Sigma_u k_cont‖ ∂P) +
          ‖sparsePosteriorCovKernel k k_cont hk_cont zn Sigma_u k_cont - k_exact_post‖ ∧
      ∫ φ, ‖sparsePosteriorCovKernel k k_cont hk_cont zn Sigma_u (k_tilde φ) - k_exact_post‖ ∂P ≤
        covUpdateConst k k_cont zn * (∫ φ, ‖k_tilde φ - k_cont‖ ∂P) +
          ‖sparsePosteriorCovKernel k k_cont hk_cont zn Sigma_u k_cont - k_exact_post‖ := by
  have hsub (φ : Φ) :
      sparsePosteriorCovKernel k k_cont hk_cont zn Sigma_u (k_tilde φ) -
        sparsePosteriorCovKernel k k_cont hk_cont zn Sigma_u k_cont =
      covUpdateOp k k_cont hk_cont zn (k_tilde φ) - covUpdateOp k k_cont hk_cont zn k_cont := by
    rw [sparsePosteriorCovKernel_sub_eq_covUpdateOp, map_sub]
  have hint_mid : Integrable (fun φ ↦
      ‖sparsePosteriorCovKernel k k_cont hk_cont zn Sigma_u (k_tilde φ) -
        sparsePosteriorCovKernel k k_cont hk_cont zn Sigma_u k_cont‖) P := by
    simp_rw [sparsePosteriorCovKernel_sub_eq_covUpdateOp]
    refine (hint_prior.const_mul (covUpdateConst k k_cont zn)).mono' hk_meas.norm
      (ae_of_all _ fun φ ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact norm_covUpdateOp_apply_le hm k k_cont hk_cont zn (k_tilde φ - k_cont)
  have htri :
      ∫ φ, ‖sparsePosteriorCovKernel k k_cont hk_cont zn Sigma_u (k_tilde φ) - k_exact_post‖ ∂P ≤
        (∫ φ, ‖sparsePosteriorCovKernel k k_cont hk_cont zn Sigma_u (k_tilde φ) -
            sparsePosteriorCovKernel k k_cont hk_cont zn Sigma_u k_cont‖ ∂P) +
          ‖sparsePosteriorCovKernel k k_cont hk_cont zn Sigma_u k_cont - k_exact_post‖ :=
    (integral_mono hint_lhs (hint_mid.add (integrable_const _))
        fun φ ↦ norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_eq
      (by simp only [Pi.add_apply]; rw [integral_add hint_mid (integrable_const _), integral_const,
        Measure.real, measure_univ, ENNReal.toReal_one, one_smul])
  refine ⟨htri, htri.trans ?_⟩
  gcongr
  simp_rw [hsub]
  exact integral_norm_covUpdateOp_sub_le hm k k_cont hk_cont zn hk_meas hint_prior

/-- **Sparse RFF posterior covariance error bound**: for a stationary kernel with spectral
probability measure `ρ` of finite second moment on compact `s ⊆ ℝ^d`, there exists `C₃ ≥ 0` such
that for any `m ≥ 1` inducing locations `zn : Fin m → s`, inducing covariance `Sigma_u`, training
locations `xn : Fin n → s`, and `ℓ ≥ 1` Random Fourier Features, the expected supremum error
between the sparse RFF posterior covariance kernel and the exact training posterior covariance
kernel is bounded by `ℓ^{-1/2} * C₂(zn) * C₃ + ‖k^{(f \mid u)} - k^{(f \mid y)}‖`. -/
theorem exists_rff_sparse_posterior_cov_error_bound {d : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ]
    (hρ_moment : Integrable (fun w ↦ ‖w‖ ^ 2) ρ)
    {s : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace s] :
    ∃ C₃ : ℝ, 0 ≤ C₃ ∧
      ∀ {m n : ℕ} (_ : 1 ≤ m) (zn : Fin m → s) (Sigma_u : Matrix (Fin m) (Fin m) ℝ)
        (xn : Fin n → s) (ℓ : ℕ), 1 ≤ ℓ →
      ∫ param,
          ‖sparsePosteriorCovKernel (fun x x' ↦ spectralKernel ρ (x - x')) (spectralContKernel s ρ)
              (fun _ ↦ rfl) zn Sigma_u (rffContKernel s param) -
            covUpdateOp (fun x x' ↦ spectralKernel ρ (x - x')) (spectralContKernel s ρ)
              (fun _ ↦ rfl) xn (spectralContKernel s ρ)‖
        ∂(rffLaw ℓ ρ) ≤
        (ℓ : ℝ) ^ (-(1 : ℝ) / 2) *
          covUpdateConst (fun x x' ↦ spectralKernel ρ (x - x')) (spectralContKernel s ρ) zn * C₃ +
          ‖sparsePosteriorCovKernel (fun x x' ↦ spectralKernel ρ (x - x')) (spectralContKernel s ρ)
              (fun _ ↦ rfl) zn Sigma_u (spectralContKernel s ρ) -
            covUpdateOp (fun x x' ↦ spectralKernel ρ (x - x')) (spectralContKernel s ρ)
              (fun _ ↦ rfl) xn (spectralContKernel s ρ)‖ := by
  obtain ⟨C₃, hC₃_nonneg, hC₃⟩ := exists_rff_posterior_cov_error_bound ρ hρ_moment (s := s)
  refine ⟨C₃, hC₃_nonneg, fun {m n} hm zn Sigma_u xn ℓ hℓ ↦ ?_⟩
  let Param := (Fin ℓ → EuclideanSpace ℝ (Fin d)) × (Fin ℓ → ℝ)
  let k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x x' ↦ spectralKernel ρ (x - x')
  let k_cont : C(s × s, ℝ) := spectralContKernel s ρ
  let hk_cont : ∀ p : s × s, k_cont p = k p.1.1 p.2.1 := fun _ ↦ rfl
  let k_exact_post : C(s × s, ℝ) := covUpdateOp k k_cont hk_cont xn k_cont
  let k_true_u : C(s × s, ℝ) := sparsePosteriorCovKernel k k_cont hk_cont zn Sigma_u k_cont
  have hrff_cont : Continuous (rffContKernel s : Param → C(s × s, ℝ)) :=
    ContinuousMap.continuous_of_continuous_uncurry (rffContKernel s) (by
      simp only [Function.uncurry_def, rffContKernel_apply, rffKernel_def, rffFeature_def]
      fun_prop)
  have hcont_sub : Continuous (fun param : Param ↦
      covUpdateOp k k_cont hk_cont zn (rffContKernel s param - k_cont)) :=
    (covUpdateOp k k_cont hk_cont zn).continuous.comp (hrff_cont.sub continuous_const)
  have hcont_lhs : Continuous (fun param : Param ↦
      sparsePosteriorCovKernel k k_cont hk_cont zn Sigma_u (rffContKernel s param) -
        k_exact_post) := by
    have heq : (fun param : Param ↦
        sparsePosteriorCovKernel k k_cont hk_cont zn Sigma_u (rffContKernel s param) -
          k_exact_post) =
      fun param : Param ↦ covUpdateOp k k_cont hk_cont zn (rffContKernel s param - k_cont) +
        (k_true_u - k_exact_post) := by
      funext param
      rw [← sparsePosteriorCovKernel_sub_eq_covUpdateOp k k_cont hk_cont zn Sigma_u]
      dsimp only [k_true_u]
      abel
    rw [heq]
    exact hcont_sub.add continuous_const
  have hint_prior :
      Integrable (fun param : Param ↦ ‖rffContKernel s param - k_cont‖) (rffLaw ℓ ρ) := by
    refine Integrable.of_bound (hrff_cont.sub continuous_const).norm.aestronglyMeasurable 3
      (ae_of_all _ fun param ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    refine (ContinuousMap.norm_le _ (by norm_num)).mpr fun p ↦ ?_
    simp only [ContinuousMap.sub_apply, rffContKernel_apply, k_cont, spectralContKernel_apply,
      Real.norm_eq_abs]
    linarith [rffKernel_abs_le_two param.1 param.2 p.1.1 p.2.1,
      spectralKernel_abs_le_one ρ (p.1.1 - p.2.1),
      abs_sub (rffKernel ℓ param.1 param.2 p.1.1 p.2.1) (spectralKernel ρ (p.1.1 - p.2.1))]
  have hint_mid :
      Integrable (fun param : Param ↦
        ‖covUpdateOp k k_cont hk_cont zn (rffContKernel s param - k_cont)‖) (rffLaw ℓ ρ) :=
    (hint_prior.const_mul (covUpdateConst k k_cont zn)).mono' hcont_sub.norm.aestronglyMeasurable
      (ae_of_all _ fun param ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact norm_covUpdateOp_apply_le hm k k_cont hk_cont zn (rffContKernel s param - k_cont))
  have hint_lhs :
      Integrable (fun param : Param ↦
        ‖sparsePosteriorCovKernel k k_cont hk_cont zn Sigma_u (rffContKernel s param) -
          k_exact_post‖) (rffLaw ℓ ρ) := by
    refine (hint_mid.add (integrable_const ‖k_true_u - k_exact_post‖)).mono'
      hcont_lhs.norm.aestronglyMeasurable (ae_of_all _ fun param ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (sparsePosteriorCovKernel k k_cont hk_cont zn Sigma_u (rffContKernel s param))
      k_true_u k_exact_post
    rwa [sparsePosteriorCovKernel_sub_eq_covUpdateOp] at htri
  have htri_int := (sparse_posterior_cov_error_le hm k k_cont hk_cont zn Sigma_u k_exact_post
    hcont_sub.aestronglyMeasurable hint_lhs hint_prior).1
  have hint_eq :
      (∫ param : Param,
        ‖sparsePosteriorCovKernel k k_cont hk_cont zn Sigma_u (rffContKernel s param) - k_true_u‖
          ∂(rffLaw ℓ ρ)) =
      ∫ param : Param,
        ‖covUpdateOp k k_cont hk_cont zn (rffContKernel s param) -
          covUpdateOp k k_cont hk_cont zn k_cont‖ ∂(rffLaw ℓ ρ) := by
    refine integral_congr_ae (ae_of_all _ fun param ↦ congrArg norm ?_)
    dsimp only [k_true_u]
    rw [sparsePosteriorCovKernel_sub_eq_covUpdateOp, map_sub]
  rw [hint_eq] at htri_int
  refine htri_int.trans ?_
  gcongr
  exact hC₃ hm zn ℓ hℓ

end SparseApproximationError

end Papers.arxiv_2011_04026
