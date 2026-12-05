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

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Papers.arxiv_2011_04026.FiniteConditioning

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Pathwise Conditioning of Gaussian Processes and Random Functions

This module formalizes Section 3 ("Conditioning Gaussian processes and random functions") of
James T. Wilson, Viacheslav Borovitskiy, Alexander Terenin, Peter Mostowsky, and Marc Peter
Deisenroth, *Pathwise Conditioning of Gaussian Processes* (JMLR 22(105):1–47, 2021;
`arXiv:2011.04026v1`).

## Main definitions

* `Papers.arxiv_2011_04026.gramMatrix`: the kernel Gram matrix `K_{i,j} = k(x_i, x_j)` evaluated
  on a finite family of locations.
* `Papers.arxiv_2011_04026.meanVec`: the mean vector `\mu_i = \mu(x_i)` in `EuclideanSpace ℝ ι`.
* `Papers.arxiv_2011_04026.IsGPWithMeanCov`: finite-dimensional characterization of a Gaussian
  process `f \sim \mathcal{GP}(\mu, k)` with mean function `\mu` and covariance kernel `k`.
* `Papers.arxiv_2011_04026.gpCondMean` and `Papers.arxiv_2011_04026.gpCondKernel`: the
  distributional posterior mean function and posterior covariance kernel given noiseless
  observations `f(\mathbf{X}_n) = \mathbf{y}`.
* `Papers.arxiv_2011_04026.matheronGPUpdate` and
  `Papers.arxiv_2011_04026.canonicalBasisWeights`: Matheron's pathwise conditioning map on
  sample paths and its canonical kernel-basis weight vector.

## Main results

* `Papers.arxiv_2011_04026.IsGPWithMeanCov.hasLaw_fintype` and
  `Papers.arxiv_2011_04026.IsGPWithMeanCov.toIsGaussianProcess`: extension of
  finite-dimensional Gaussian laws from `Fin N` to arbitrary finite index types and Mathlib's
  `IsGaussianProcess`.
* `Papers.arxiv_2011_04026.gpCondKernel_symm`,
  `Papers.arxiv_2011_04026.posSemidef_gpCondKernel`,
  `Papers.arxiv_2011_04026.meanVec_gpCondMean_eq`, and
  `Papers.arxiv_2011_04026.gramMatrix_gpCondKernel_eq`: symmetry, positive semidefiniteness, and
  block-matrix agreement of the conditional Gaussian process moments.
* `Papers.arxiv_2011_04026.matheronGPUpdate_eq_sum_canonicalBasis` and
  `Papers.arxiv_2011_04026.gramMatrix_mulVec_canonicalBasisWeights`: canonical kernel-basis
  representation and linear-system characterization of the pathwise update.
* `Papers.arxiv_2011_04026.matheron_gp_update_isGP`,
  `Papers.arxiv_2011_04026.matheron_gp_update_hasLaw_condKernel`, and
  `Papers.arxiv_2011_04026.matheron_gp_update_condDistrib`: the infinite-dimensional Matheron
  update rule (Corollary 4 of the source paper), proved under standard Lean axioms.

## Source correspondence

* Gaussian process definition via finite-dimensional marginals: `gramMatrix`, `meanVec`,
  `IsGPWithMeanCov`, `IsGPWithMeanCov.hasLaw_fintype`, `IsGPWithMeanCov.toIsGaussianProcess`.
* Distributional conditioning moments (Section 3.1): `gpCondMean`,
  `gpCondKernel`, `gpCondKernel_symm`, `posSemidef_gpCondKernel`, `meanVec_gpCondMean_eq`,
  `gramMatrix_gpCondKernel_eq`.
* Infinite-dimensional Matheron update rule (Section 3.2, Corollary 4):
  `matheronGPUpdate`, `matheron_gp_update_isGP`, `matheron_gp_update_hasLaw_condKernel`,
  `matheron_gp_update_condDistrib`.
* Canonical basis expansion (Section 3.2, Eq. (14)): `canonicalBasisWeights`,
  `matheronGPUpdate_eq_sum_canonicalBasis`, `gramMatrix_mulVec_canonicalBasisWeights`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped MatrixOrder RealInnerProductSpace Matrix

namespace Papers.arxiv_2011_04026

section GaussianProcessMarginals

/-- The kernel Gram matrix `(k(x_i, x_j))_{i, j}` evaluated on a family of locations `xs`. -/
def gramMatrix {X ι : Type*} (k : X → X → ℝ) (xs : ι → X) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ k (xs i) (xs j)

/-- Defining formula for `gramMatrix`. -/
theorem gramMatrix_def {X ι : Type*} (k : X → X → ℝ) (xs : ι → X) :
    gramMatrix k xs = Matrix.of fun i j ↦ k (xs i) (xs j) :=
  rfl

/-- Entrywise evaluation of `gramMatrix`. -/
@[simp]
theorem gramMatrix_apply {X ι : Type*} (k : X → X → ℝ) (xs : ι → X) (i j : ι) :
    gramMatrix k xs i j = k (xs i) (xs j) :=
  rfl

/-- The mean vector `(\mu(x_i))_i` in `EuclideanSpace ℝ ι` evaluated on a family of locations
`xs`. -/
noncomputable def meanVec {X ι : Type*} (μ : X → ℝ) (xs : ι → X) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ μ (xs i)

/-- Defining formula for `meanVec`. -/
theorem meanVec_def {X ι : Type*} (μ : X → ℝ) (xs : ι → X) :
    meanVec μ xs = WithLp.toLp 2 fun i ↦ μ (xs i) :=
  rfl

/-- Entrywise evaluation of `meanVec`. -/
@[simp]
theorem meanVec_apply {X ι : Type*} (μ : X → ℝ) (xs : ι → X) (i : ι) :
    meanVec μ xs i = μ (xs i) :=
  rfl

/-- A real-valued stochastic process `f : X → Ω → ℝ` is a Gaussian process with mean function `μ`
and covariance kernel `k` when every finite tuple `(f(x_1), ..., f(x_N))` follows the multivariate
Gaussian law `multivariateGaussian (meanVec μ xs) (gramMatrix k xs)`. -/
def IsGPWithMeanCov {X Ω : Type*} [MeasurableSpace Ω]
    (f : X → Ω → ℝ) (P : Measure Ω) (μ : X → ℝ) (k : X → X → ℝ) : Prop :=
  ∀ (N : ℕ) (xs : Fin N → X),
    HasLaw (fun ω ↦ WithLp.toLp 2 fun i ↦ f (xs i) ω)
      (multivariateGaussian (meanVec μ xs) (gramMatrix k xs)) P

/-- Defining characterization of `IsGPWithMeanCov`. -/
theorem isGPWithMeanCov_def {X Ω : Type*} [MeasurableSpace Ω]
    (f : X → Ω → ℝ) (P : Measure Ω) (μ : X → ℝ) (k : X → X → ℝ) :
    IsGPWithMeanCov f P μ k ↔
      ∀ (N : ℕ) (xs : Fin N → X),
        HasLaw (fun ω ↦ WithLp.toLp 2 fun i ↦ f (xs i) ω)
          (multivariateGaussian (meanVec μ xs) (gramMatrix k xs)) P :=
  Iff.rfl

/-- Finite-dimensional marginals of `IsGPWithMeanCov` indexed by any finite type `ι` follow the
corresponding multivariate Gaussian distribution. -/
theorem IsGPWithMeanCov.hasLaw_fintype {X Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι]
    {f : X → Ω → ℝ} {P : Measure Ω} {μ : X → ℝ} {k : X → X → ℝ}
    (hf : IsGPWithMeanCov f P μ k) (xs : ι → X) :
    HasLaw (fun ω ↦ WithLp.toLp 2 fun i ↦ f (xs i) ω)
      (multivariateGaussian (meanVec μ xs) (gramMatrix k xs)) P := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let xs' : Fin (Fintype.card ι) → X := xs ∘ e.symm
  have hfin := hf (Fintype.card ι) xs'
  let φ : EuclideanSpace ℝ (Fin (Fintype.card ι)) → EuclideanSpace ℝ ι :=
    fun x ↦ WithLp.toLp 2 fun i ↦ x.ofLp (e i)
  have hφ_meas : Measurable φ := by
    change Measurable fun x : EuclideanSpace ℝ (Fin (Fintype.card ι)) ↦
      WithLp.toLp 2 fun i ↦ x.ofLp (e i)
    fun_prop
  have hcomp : φ ∘ (fun ω ↦ WithLp.toLp 2 fun j ↦ f (xs' j) ω) =
      fun ω ↦ WithLp.toLp 2 fun i ↦ f (xs i) ω := by
    funext ω
    ext i
    simp [φ, xs']
  have hmean : φ (meanVec μ xs') = meanVec μ xs := by
    ext i
    simp [φ, xs']
  have hcov : (gramMatrix k xs').submatrix e e = gramMatrix k xs := by
    ext i j
    simp [xs']
  have hmap : (multivariateGaussian (meanVec μ xs') (gramMatrix k xs')).map φ =
      multivariateGaussian (meanVec μ xs) (gramMatrix k xs) := by
    by_cases hS : (gramMatrix k xs').PosSemidef
    · have hcomp_mean : (WithLp.toLp 2 fun i ↦ (meanVec μ xs').ofLp (e i)) = meanVec μ xs :=
        hmean
      rw [TauCeti.Probability.map_comp_multivariateGaussian (meanVec μ xs') hS e,
        hcomp_mean, hcov]
    · have hS' : ¬ (gramMatrix k xs).PosSemidef := by
        rw [← hcov, Matrix.posSemidef_submatrix_equiv e]
        exact hS
      rw [multivariateGaussian_of_not_posSemidef _ hS,
        multivariateGaussian_of_not_posSemidef _ hS',
        Measure.map_dirac, hmean]
  refine ⟨?_, ?_⟩
  · rw [← hcomp]
    exact hφ_meas.comp_aemeasurable hfin.aemeasurable
  · rw [← hcomp, ← AEMeasurable.map_map_of_aemeasurable hφ_meas.aemeasurable hfin.aemeasurable,
      hfin.map_eq, hmap]

/-- Any process satisfying `IsGPWithMeanCov` is a Gaussian process in the sense of Mathlib's
`ProbabilityTheory.IsGaussianProcess`. -/
theorem IsGPWithMeanCov.toIsGaussianProcess {X Ω : Type*} [MeasurableSpace Ω]
    {f : X → Ω → ℝ} {P : Measure Ω} {μ : X → ℝ} {k : X → X → ℝ}
    (hf : IsGPWithMeanCov f P μ k) :
    ProbabilityTheory.IsGaussianProcess f P where
  hasGaussianLaw I := by
    classical
    have hlaw := hf.hasLaw_fintype (xs := (Subtype.val : I → X))
    exact hlaw.hasGaussianLaw.map_equiv_fun (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I ↦ ℝ))

end GaussianProcessMarginals

section DistributionalGPConditioning

/-- Posterior mean function `\mu_{* \mid \mathbf{y}}(x)` of a Gaussian process with prior mean
`\mu` and covariance kernel `k`, conditioned on noiseless observations
`f(\mathbf{X}_n) = \mathbf{y}` at training locations `xn`. -/
noncomputable def gpCondMean {X : Type*} {n : ℕ} (μ : X → ℝ) (k : X → X → ℝ)
    (xn : Fin n → X) (y : EuclideanSpace ℝ (Fin n)) (x : X) : ℝ :=
  μ x + ∑ i : Fin n, ∑ j : Fin n,
    k x (xn i) * (gramMatrix k xn)⁻¹ i j * (y.ofLp j - μ (xn j))

/-- Defining formula for `gpCondMean`. -/
theorem gpCondMean_def {X : Type*} {n : ℕ} (μ : X → ℝ) (k : X → X → ℝ)
    (xn : Fin n → X) (y : EuclideanSpace ℝ (Fin n)) (x : X) :
    gpCondMean μ k xn y x =
      μ x + ∑ i : Fin n, ∑ j : Fin n,
        k x (xn i) * (gramMatrix k xn)⁻¹ i j * (y.ofLp j - μ (xn j)) :=
  rfl

/-- Posterior covariance kernel `k_{* \mid \mathbf{y}}(x, x')` of a Gaussian process with prior
covariance kernel `k`, conditioned on noiseless observations at training locations `xn`. -/
noncomputable def gpCondKernel {X : Type*} {n : ℕ} (k : X → X → ℝ)
    (xn : Fin n → X) (x x' : X) : ℝ :=
  k x x' - ∑ i : Fin n, ∑ j : Fin n,
    k x (xn i) * (gramMatrix k xn)⁻¹ i j * k (xn j) x'

/-- Defining formula for `gpCondKernel`. -/
theorem gpCondKernel_def {X : Type*} {n : ℕ} (k : X → X → ℝ)
    (xn : Fin n → X) (x x' : X) :
    gpCondKernel k xn x x' =
      k x x' - ∑ i : Fin n, ∑ j : Fin n,
        k x (xn i) * (gramMatrix k xn)⁻¹ i j * k (xn j) x' :=
  rfl

private theorem submatrix_inr_gramMatrix_elim {X : Type*} {m n : ℕ} (k : X → X → ℝ)
    (xstar : Fin m → X) (xn : Fin n → X) :
    (gramMatrix k (Sum.elim xstar xn)).submatrix Sum.inr Sum.inr = gramMatrix k xn := by
  ext i j
  rfl

/-- If the prior covariance kernel `k` is symmetric, then the conditional covariance kernel
`gpCondKernel k xn` is symmetric. -/
theorem gpCondKernel_symm {X : Type*} {n : ℕ} {k : X → X → ℝ}
    (hk_symm : ∀ x x', k x x' = k x' x) (xn : Fin n → X) (x x' : X) :
    gpCondKernel k xn x x' = gpCondKernel k xn x' x := by
  have hK_tr : (gramMatrix k xn)ᵀ = gramMatrix k xn := by
    ext i j
    exact hk_symm (xn j) (xn i)
  have hKinv_symm : ∀ i j : Fin n, (gramMatrix k xn)⁻¹ i j = (gramMatrix k xn)⁻¹ j i := by
    intro i j
    have htr : (gramMatrix k xn)⁻¹ᵀ = (gramMatrix k xn)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, hK_tr]
    exact congrFun (congrFun htr j) i
  simp only [gpCondKernel_def, hk_symm x x']
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hk_symm x (xn i), hk_symm (xn j) x', hKinv_symm i j]
  ring

/-- On any finite tuple of test locations `xstar : Fin m → X`, the mean vector of `gpCondMean`
agrees with `condGaussianMeanInv` applied to the joint block vector `(xstar, xn)`. -/
theorem meanVec_gpCondMean_eq {X : Type*} {m n : ℕ} (μ : X → ℝ) (k : X → X → ℝ)
    (xn : Fin n → X) (y : EuclideanSpace ℝ (Fin n)) (xstar : Fin m → X) :
    meanVec (gpCondMean μ k xn y) xstar =
      condGaussianMeanInv (meanVec μ (Sum.elim xstar xn))
        (gramMatrix k (Sum.elim xstar xn)) y := by
  ext a
  simp only [meanVec_apply, gpCondMean_def, condGaussianMeanInv_def,
    submatrix_inr_gramMatrix_elim, PiLp.add_apply]
  let A : Matrix (Fin m) (Fin n) ℝ :=
    (gramMatrix k (Sum.elim xstar xn)).submatrix Sum.inl Sum.inr * (gramMatrix k xn)⁻¹
  let d : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j : Fin n ↦ y.ofLp j - μ (xn j)
  have hlin : (A.toEuclideanLin d).ofLp a =
      ∑ i : Fin n, ∑ j : Fin n,
        k (xstar a) (xn i) * (gramMatrix k xn)⁻¹ i j * (y.ofLp j - μ (xn j)) := by
    have hofLp : (A.toEuclideanLin d).ofLp = Matrix.mulVec A d.ofLp := by
      simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) A d
    rw [hofLp]
    simp only [A, d, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.submatrix_apply,
      Sum.elim_inl, Sum.elim_inr, gramMatrix_apply, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  change μ (xstar a) +
      ∑ i : Fin n, ∑ j : Fin n,
        k (xstar a) (xn i) * (gramMatrix k xn)⁻¹ i j * (y.ofLp j - μ (xn j)) =
    μ (xstar a) + (A.toEuclideanLin d).ofLp a
  rw [hlin]

/-- On any finite tuple of test locations `xstar : Fin m → X`, the Gram matrix of `gpCondKernel`
agrees with `condGaussianCovInv` applied to the joint block matrix on `(xstar, xn)`. -/
theorem gramMatrix_gpCondKernel_eq {X : Type*} {m n : ℕ} (k : X → X → ℝ)
    (xn : Fin n → X) (xstar : Fin m → X) :
    gramMatrix (gpCondKernel k xn) xstar =
      condGaussianCovInv (gramMatrix k (Sum.elim xstar xn)) := by
  ext a b
  simp only [gramMatrix_apply, gpCondKernel_def, condGaussianCovInv_def, Matrix.sub_apply,
    Matrix.mul_apply, Matrix.submatrix_apply, Sum.elim_inl, Sum.elim_inr, Finset.sum_mul,
    mul_assoc]
  congr 1
  rw [Finset.sum_comm]
  rfl

/-- If `k` is a positive-semidefinite kernel and the training Gram matrix `gramMatrix k xn` is
positive definite, then the posterior kernel `gpCondKernel k xn` is positive semidefinite. -/
theorem posSemidef_gpCondKernel {X : Type*} {n : ℕ} {k : X → X → ℝ}
    (hk : Matrix.PosSemidef k) {xn : Fin n → X} (hK : (gramMatrix k xn).PosDef) :
    Matrix.PosSemidef (gpCondKernel k xn) := by
  have hfin (m : ℕ) (xstar : Fin m → X) :
      (gramMatrix (gpCondKernel k xn) xstar).PosSemidef := by
    have hK_sub : ((gramMatrix k (Sum.elim xstar xn)).submatrix Sum.inr Sum.inr).PosDef := by
      rwa [submatrix_inr_gramMatrix_elim]
    rw [gramMatrix_gpCondKernel_eq, condGaussianCovInv_eq_gaussianCondCov hK_sub]
    exact Matrix.PosSemidef.gaussianCondCov (hk.submatrix (Sum.elim xstar xn))
  refine ⟨?_, ?_⟩
  · ext x' x
    change gpCondKernel k xn x x' = gpCondKernel k xn x' x
    exact gpCondKernel_symm (fun a b ↦ by simpa using hk.isHermitian.apply b a) xn x x'
  · intro v
    classical
    let s : Finset X := v.support
    let N : ℕ := Fintype.card s
    let e : s ≃ Fin N := Fintype.equivFin s
    let xstar : Fin N → X := fun i ↦ (e.symm i).1
    let w : Fin N →₀ ℝ := Finsupp.equivFunOnFinite.symm (fun i ↦ v (xstar i))
    have hw_apply (i : Fin N) : w i = v (xstar i) := rfl
    have hpos := (hfin N xstar).2 w
    have hsum_eq :
        (w.sum fun i wi ↦ w.sum fun j wj ↦
          star wi * gramMatrix (gpCondKernel k xn) xstar i j * wj) =
        v.sum fun x vx ↦ v.sum fun x' vx' ↦ star vx * gpCondKernel k xn x x' * vx' := by
      change (∑ i ∈ w.support, ∑ j ∈ w.support,
          star (w i) * gramMatrix (gpCondKernel k xn) xstar i j * w j) =
        ∑ x ∈ s, ∑ x' ∈ s, star (v x) * gpCondKernel k xn x x' * v x'
      simp only [hw_apply, gramMatrix_apply]
      have hw_outer :
          ∑ i ∈ w.support, ∑ j ∈ w.support,
            star (v (xstar i)) * gpCondKernel k xn (xstar i) (xstar j) * v (xstar j) =
          ∑ i : Fin N, ∑ j : Fin N,
            star (v (xstar i)) * gpCondKernel k xn (xstar i) (xstar j) * v (xstar j) := by
        rw [Finset.sum_subset (Finset.subset_univ w.support) (fun i _ hi ↦ by
          have hvi : v (xstar i) = 0 := by simpa [hw_apply] using Finsupp.notMem_support_iff.mp hi
          simp [hvi])]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact Finset.sum_subset (Finset.subset_univ w.support) (fun j _ hj ↦ by
          have hvj : v (xstar j) = 0 := by simpa [hw_apply] using Finsupp.notMem_support_iff.mp hj
          simp [hvj])
      rw [hw_outer, ← Finset.sum_attach s]
      refine (Equiv.sum_comp e.symm (fun y : s ↦
        ∑ j : Fin N, star (v y.1) * gpCondKernel k xn y.1 (xstar j) * v (xstar j))).trans ?_
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← Finset.sum_attach s]
      exact Equiv.sum_comp e.symm (fun z : s ↦
        star (v y.1) * gpCondKernel k xn y.1 z.1 * v z.1)
    rw [← hsum_eq]
    exact hpos

end DistributionalGPConditioning

section MatheronGPUpdate

/-- Matheron's pathwise conditioning update for a Gaussian process `f` given observations `y` at
training locations `xn`:
`(f \mid \mathbf{y})(x) = f(x) + k(x, \mathbf{X}_n) \mathbf{K}_{n,n}^{-1}
(\mathbf{y} - f(\mathbf{X}_n))`. -/
noncomputable def matheronGPUpdate {X Ω : Type*} {n : ℕ}
    (k : X → X → ℝ) (xn : Fin n → X) (y : EuclideanSpace ℝ (Fin n))
    (f : X → Ω → ℝ) (x : X) (ω : Ω) : ℝ :=
  f x ω + ∑ i : Fin n, ∑ j : Fin n,
    k x (xn i) * (gramMatrix k xn)⁻¹ i j * (y.ofLp j - f (xn j) ω)

/-- Defining formula for `matheronGPUpdate`. -/
theorem matheronGPUpdate_def {X Ω : Type*} {n : ℕ}
    (k : X → X → ℝ) (xn : Fin n → X) (y : EuclideanSpace ℝ (Fin n))
    (f : X → Ω → ℝ) (x : X) (ω : Ω) :
    matheronGPUpdate k xn y f x ω =
      f x ω + ∑ i : Fin n, ∑ j : Fin n,
        k x (xn i) * (gramMatrix k xn)⁻¹ i j * (y.ofLp j - f (xn j) ω) :=
  rfl

/-- Canonical kernel-basis weight vector
`\mathbf{v}(\omega) = \mathbf{K}_{n,n}^{-1} (\mathbf{y} - f(\mathbf{X}_n)(\omega))`
for the pathwise Gaussian process update. -/
noncomputable def canonicalBasisWeights {X Ω : Type*} {n : ℕ}
    (k : X → X → ℝ) (xn : Fin n → X) (y : EuclideanSpace ℝ (Fin n))
    (f : X → Ω → ℝ) (ω : Ω) : Fin n → ℝ :=
  fun i ↦ ∑ j : Fin n, (gramMatrix k xn)⁻¹ i j * (y.ofLp j - f (xn j) ω)

/-- Defining formula for `canonicalBasisWeights`. -/
theorem canonicalBasisWeights_def {X Ω : Type*} {n : ℕ}
    (k : X → X → ℝ) (xn : Fin n → X) (y : EuclideanSpace ℝ (Fin n))
    (f : X → Ω → ℝ) (ω : Ω) :
    canonicalBasisWeights k xn y f ω =
      fun i ↦ ∑ j : Fin n, (gramMatrix k xn)⁻¹ i j * (y.ofLp j - f (xn j) ω) :=
  rfl

/-- Canonical basis expansion of Matheron's pathwise Gaussian process update:
`(f \mid \mathbf{y})(x) = f(x) + \sum_{i=1}^n v_i k(x, x_i)`. -/
theorem matheronGPUpdate_eq_sum_canonicalBasis {X Ω : Type*} {n : ℕ}
    (k : X → X → ℝ) (xn : Fin n → X) (y : EuclideanSpace ℝ (Fin n))
    (f : X → Ω → ℝ) (x : X) (ω : Ω) :
    matheronGPUpdate k xn y f x ω =
      f x ω + ∑ i : Fin n, canonicalBasisWeights k xn y f ω i * k x (xn i) := by
  simp only [matheronGPUpdate_def, canonicalBasisWeights_def, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- When the training Gram matrix `\mathbf{K}_{n,n}` is positive definite, the canonical basis
weights satisfy `\mathbf{K}_{n,n} \mathbf{v}(\omega) = \mathbf{y} - f(\mathbf{X}_n)(\omega)`. -/
theorem gramMatrix_mulVec_canonicalBasisWeights {X Ω : Type*} {n : ℕ}
    {k : X → X → ℝ} {xn : Fin n → X} (hK : (gramMatrix k xn).PosDef)
    (y : EuclideanSpace ℝ (Fin n)) (f : X → Ω → ℝ) (ω : Ω) :
    (gramMatrix k xn).mulVec (canonicalBasisWeights k xn y f ω) =
      fun i ↦ y.ofLp i - f (xn i) ω := by
  have hv : canonicalBasisWeights k xn y f ω =
      (gramMatrix k xn)⁻¹.mulVec (fun j ↦ y.ofLp j - f (xn j) ω) := rfl
  rw [hv, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hK.isUnit),
    Matrix.one_mulVec]

/-- Interpolation property: when `\mathbf{K}_{n,n}` is positive definite, every pathwise-updated
realization passes exactly through the observations `(x_i, y_i)`. -/
theorem matheronGPUpdate_apply_train {X Ω : Type*} {n : ℕ}
    {k : X → X → ℝ} {xn : Fin n → X} (hK : (gramMatrix k xn).PosDef)
    (y : EuclideanSpace ℝ (Fin n)) (f : X → Ω → ℝ) (i : Fin n) (ω : Ω) :
    matheronGPUpdate k xn y f (xn i) ω = y.ofLp i := by
  rw [matheronGPUpdate_eq_sum_canonicalBasis]
  have hrow : ∑ j : Fin n, canonicalBasisWeights k xn y f ω j * k (xn i) (xn j) =
      (gramMatrix k xn).mulVec (canonicalBasisWeights k xn y f ω) i := by
    simp only [Matrix.mulVec, dotProduct, gramMatrix_apply, mul_comm]
  rw [hrow, gramMatrix_mulVec_canonicalBasisWeights hK]
  ring

private theorem matheronGPUpdate_tuple_eq_matheronUpdateFinite {X Ω : Type*} {m n : ℕ}
    (k : X → X → ℝ) (xn : Fin n → X) (y : EuclideanSpace ℝ (Fin n))
    (f : X → Ω → ℝ) (xstar : Fin m → X) (ω : Ω) :
    (WithLp.toLp 2 fun i : Fin m ↦ matheronGPUpdate k xn y f (xstar i) ω) =
      matheronUpdateFinite (gramMatrix k (Sum.elim xstar xn)) y
        (EuclideanSpace.sumEquivProd
          (WithLp.toLp 2 fun s : Fin m ⊕ Fin n ↦ f (Sum.elim xstar xn s) ω)).1
        (EuclideanSpace.sumEquivProd
          (WithLp.toLp 2 fun s : Fin m ⊕ Fin n ↦ f (Sum.elim xstar xn s) ω)).2 := by
  ext a
  simp only [matheronGPUpdate_def, matheronUpdateFinite_def,
    submatrix_inr_gramMatrix_elim, PiLp.add_apply]
  let A : Matrix (Fin m) (Fin n) ℝ :=
    (gramMatrix k (Sum.elim xstar xn)).submatrix Sum.inl Sum.inr * (gramMatrix k xn)⁻¹
  let r : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j : Fin n ↦ y.ofLp j - f (xn j) ω
  have hlin : (A.toEuclideanLin r).ofLp a =
      ∑ i : Fin n, ∑ j : Fin n,
        k (xstar a) (xn i) * (gramMatrix k xn)⁻¹ i j * (y.ofLp j - f (xn j) ω) := by
    have hofLp : (A.toEuclideanLin r).ofLp = Matrix.mulVec A r.ofLp := by
      simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) A r
    rw [hofLp]
    simp only [A, r, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.submatrix_apply,
      Sum.elim_inl, Sum.elim_inr, gramMatrix_apply, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  change f (xstar a) ω +
      ∑ i : Fin n, ∑ j : Fin n,
        k (xstar a) (xn i) * (gramMatrix k xn)⁻¹ i j * (y.ofLp j - f (xn j) ω) =
    f (xstar a) ω + (A.toEuclideanLin r).ofLp a
  rw [hlin]

/-- **Infinite-Dimensional Matheron Update Rule (conditional kernel law)**:
for a Gaussian process `f \sim \mathcal{GP}(\mu, k)` with positive-semidefinite kernel `k` and
positive-definite training Gram matrix `gramMatrix k xn`, the updated values at any finite tuple
of test locations `xstar : Fin m → X` follow the conditional Gaussian Markov kernel
`m_joint.gaussianCondKernel S_joint y`. -/
theorem matheron_gp_update_hasLaw_condKernel {X Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {f : X → Ω → ℝ} {P : Measure Ω} {μ : X → ℝ} {k : X → X → ℝ}
    (hf : IsGPWithMeanCov f P μ k) (hk : Matrix.PosSemidef k)
    {xn : Fin n → X} (hK : (gramMatrix k xn).PosDef)
    (y : EuclideanSpace ℝ (Fin n)) (xstar : Fin m → X) :
    HasLaw (fun ω ↦ WithLp.toLp 2 fun i ↦ matheronGPUpdate k xn y f (xstar i) ω)
      ((meanVec μ (Sum.elim xstar xn)).gaussianCondKernel (gramMatrix k (Sum.elim xstar xn)) y)
      P := by
  let x_joint : Fin m ⊕ Fin n → X := Sum.elim xstar xn
  let X_joint : Ω → EuclideanSpace ℝ (Fin m ⊕ Fin n) :=
    fun ω ↦ WithLp.toLp 2 fun s ↦ f (x_joint s) ω
  let S_joint : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ := gramMatrix k x_joint
  have hX_joint : HasLaw X_joint (multivariateGaussian (meanVec μ x_joint) S_joint) P :=
    hf.hasLaw_fintype x_joint
  have hS_psd : S_joint.PosSemidef := hk.submatrix x_joint
  have hS₂₂ : (S_joint.submatrix Sum.inr Sum.inr).PosDef := by
    rwa [submatrix_inr_gramMatrix_elim]
  let ψ : EuclideanSpace ℝ (Fin m ⊕ Fin n) → EuclideanSpace ℝ (Fin m) :=
    fun z ↦ matheronUpdateFinite S_joint y
      (EuclideanSpace.sumEquivProd z).1 (EuclideanSpace.sumEquivProd z).2
  have hψ_meas : Measurable ψ := by
    change Measurable fun z : EuclideanSpace ℝ (Fin m ⊕ Fin n) ↦
      (EuclideanSpace.sumEquivProd z).1 +
        ((S_joint.submatrix Sum.inl Sum.inr *
          (S_joint.submatrix Sum.inr Sum.inr)⁻¹).toEuclideanLin).toContinuousLinearMap
          (y - (EuclideanSpace.sumEquivProd z).2)
    fun_prop
  have hfun : (fun ω ↦ WithLp.toLp 2 fun i ↦ matheronGPUpdate k xn y f (xstar i) ω) =
      ψ ∘ X_joint := by
    funext ω
    exact matheronGPUpdate_tuple_eq_matheronUpdateFinite k xn y f xstar ω
  refine ⟨?_, ?_⟩
  · rw [hfun]
    exact hψ_meas.comp_aemeasurable hX_joint.aemeasurable
  · rw [hfun]
    exact matheron_update_law hX_joint hS_psd hS₂₂ y

/-- **Infinite-Dimensional Matheron Update Rule**:
for a Gaussian process `f \sim \mathcal{GP}(\mu, k)` with positive-semidefinite kernel `k` and
positive-definite training Gram matrix `gramMatrix k xn`, the pathwise-updated process
`matheronGPUpdate k xn y f` is a Gaussian process with posterior mean function `gpCondMean μ k xn y`
and posterior covariance kernel `gpCondKernel k xn`. -/
theorem matheron_gp_update_isGP {X Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {f : X → Ω → ℝ} {P : Measure Ω} {μ : X → ℝ} {k : X → X → ℝ}
    (hf : IsGPWithMeanCov f P μ k) (hk : Matrix.PosSemidef k)
    {xn : Fin n → X} (hK : (gramMatrix k xn).PosDef)
    (y : EuclideanSpace ℝ (Fin n)) :
    IsGPWithMeanCov (matheronGPUpdate k xn y f) P
      (gpCondMean μ k xn y) (gpCondKernel k xn) := by
  intro m xstar
  have hlaw := matheron_gp_update_hasLaw_condKernel hf hk hK y xstar
  have hS₂₂ : ((gramMatrix k (Sum.elim xstar xn)).submatrix Sum.inr Sum.inr).PosDef := by
    rwa [submatrix_inr_gramMatrix_elim]
  have hdist :
      ((meanVec μ (Sum.elim xstar xn)).gaussianCondKernel (gramMatrix k (Sum.elim xstar xn)) y) =
      multivariateGaussian (meanVec (gpCondMean μ k xn y) xstar)
        (gramMatrix (gpCondKernel k xn) xstar) := by
    rw [EuclideanSpace.gaussianCondKernel_apply,
      ← condGaussianMeanInv_eq_gaussianCondMean _ hS₂₂,
      ← condGaussianCovInv_eq_gaussianCondCov hS₂₂,
      meanVec_gpCondMean_eq, gramMatrix_gpCondKernel_eq]
  rwa [hdist] at hlaw

/-- Regular conditional distribution form of the infinite-dimensional Matheron update rule:
for any finite tuple of test locations `xstar : Fin m → X`, `condDistrib` of `f(\mathbf{X}_*)`
given `f(\mathbf{X}_n)` agrees `P.map (fun ω ↦ WithLp.toLp 2 fun j ↦ f (xn j) ω)`-almost
everywhere with the law of `matheronGPUpdate k xn y f` evaluated at `xstar`. -/
theorem matheron_gp_update_condDistrib {X Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    {f : X → Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P] {μ : X → ℝ} {k : X → X → ℝ}
    (hf : IsGPWithMeanCov f P μ k)
    {xn : Fin n → X} (hK : (gramMatrix k xn).PosDef) (xstar : Fin m → X) :
    condDistrib (fun ω ↦ WithLp.toLp 2 fun i ↦ f (xstar i) ω)
      (fun ω ↦ WithLp.toLp 2 fun j ↦ f (xn j) ω) P =ᵐ[
      P.map (fun ω ↦ WithLp.toLp 2 fun j ↦ f (xn j) ω)]
      fun y ↦ P.map (fun ω ↦ WithLp.toLp 2 fun i ↦ matheronGPUpdate k xn y f (xstar i) ω) := by
  let x_joint : Fin m ⊕ Fin n → X := Sum.elim xstar xn
  let X_joint : Ω → EuclideanSpace ℝ (Fin m ⊕ Fin n) :=
    fun ω ↦ WithLp.toLp 2 fun s ↦ f (x_joint s) ω
  let S_joint : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ := gramMatrix k x_joint
  have hX_joint : HasLaw X_joint (multivariateGaussian (meanVec μ x_joint) S_joint) P :=
    hf.hasLaw_fintype x_joint
  have hS₂₂ : (S_joint.submatrix Sum.inr Sum.inr).PosDef := by
    rwa [submatrix_inr_gramMatrix_elim]
  have hfst : (fun ω ↦ (EuclideanSpace.sumEquivProd (X_joint ω)).1) =
      fun ω ↦ WithLp.toLp 2 fun i ↦ f (xstar i) ω := by
    funext ω
    ext i
    rfl
  have hsnd : (fun ω ↦ (EuclideanSpace.sumEquivProd (X_joint ω)).2) =
      fun ω ↦ WithLp.toLp 2 fun j ↦ f (xn j) ω := by
    funext ω
    ext j
    rfl
  have hcd := matheron_update_condDistrib hX_joint hS₂₂
  rw [hfst, hsnd] at hcd
  filter_upwards [hcd] with y hy
  rw [hy]
  congr 1
  funext ω
  exact (matheronGPUpdate_tuple_eq_matheronUpdateFinite k xn y f xstar ω).symm

end MatheronGPUpdate

end Papers.arxiv_2011_04026
