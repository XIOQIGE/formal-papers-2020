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

public import Papers.arxiv_2011_04026.FiniteConditioning
public import TauCeti.Probability.Distributions.Gaussian.Independence
public import TauCeti.Probability.Distributions.Gaussian.Sum
public import TauCeti.Probability.HasLaw

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Sampling Gaussian Process Priors and Conditioning via Pathwise Updates

This module formalizes Section 4 ("Sampling functions from Gaussian process priors") and
Section 5 ("Conditioning via pathwise updates") of James T. Wilson, Viacheslav Borovitskiy,
Alexander Terenin, Peter Mostowsky, and Marc Peter Deisenroth, *Pathwise Conditioning of Gaussian
Processes* (JMLR 22(105):1–47, 2021; `arXiv:2011.04026v1`).

## Main definitions

* `Papers.arxiv_2011_04026.bayesianLinearModel`: the finite-dimensional Bayesian linear model
  `\tilde{f}(x) = \sum_{i=1}^{\ell} w_i \phi_i(x)`.
* `Papers.arxiv_2011_04026.bayesianLinearKernel` and
  `Papers.arxiv_2011_04026.stdBayesianLinearKernel`: the induced weight-space covariance
  kernel `\phi(x)^\top \Sigma_w \phi(x')` and its standard-normal specialization
  `\phi(x)^\top \phi(x')`.
* `Papers.arxiv_2011_04026.weightSpaceUpdate`: the weight-space pathwise conditioning map
  `w \mapsto w + \Phi_n^\top (\Phi_n \Phi_n^\top)^{-1} (y - \Phi_n w)`.
* `Papers.arxiv_2011_04026.gaussianObsPathwiseUpdate`: the Gaussian observation pathwise
  update
  `(f_*, f_n, \varepsilon) \mapsto`
  `f_* + K_{*,n} (K_{n,n} + \sigma^2 I)^{-1} (y - f_n - \varepsilon)`.
* `Papers.arxiv_2011_04026.sparsePathwiseUpdate`: the inducing-variable sparse pathwise update
  `(u, f_*, f_m) \mapsto f_* + K_{*,m} K_{m,m}^{-1} (u - f_m)`.
* `Papers.arxiv_2011_04026.pseudoDataInducing`: the Gaussian pseudo-data inducing variable
  `(f_m, \tilde{\varepsilon}) \mapsto`
  `f_m + K_{m,m} (K_{m,m} + \Lambda)^{-1} (\tilde{y} - f_m - \tilde{\varepsilon})`.

## Main results

* `Papers.arxiv_2011_04026.bayesianLinearModel_hasLaw_eval`: finite-dimensional marginal
  distributions of a Gaussian Bayesian linear model are multivariate Gaussian with covariance
  given by `bayesianLinearKernel`.
* `Papers.arxiv_2011_04026.galerkin_fem_weights_hasLaw`: solving `A w = b` for a centered
  Gaussian load vector `b \sim \mathcal{N}(0, M)` yields
  `w \sim \mathcal{N}(0, A^{-1} M A^{-\top})`.
* `Papers.arxiv_2011_04026.weightSpaceUpdate_hasLaw_condKernel` and
  `Papers.arxiv_2011_04026.weightSpaceUpdate_hasLaw`: pushing forward `\mathcal{N}(0, I)` under
  `weightSpaceUpdate` yields the exact conditional weight distribution given `\Phi_n w = y`.
* `Papers.arxiv_2011_04026.gaussianObsPathwiseUpdate_hasLaw_condKernel` and
  `Papers.arxiv_2011_04026.gaussianObsPathwiseUpdate_hasLaw`: pushing forward `(f_*, f_n)` and
  independent Gaussian observation noise `\varepsilon \sim \mathcal{N}(0, \sigma^2 I)` under
  `gaussianObsPathwiseUpdate` produces the exact Gaussian posterior law given
  `f_n + \varepsilon = y`.
* `Papers.arxiv_2011_04026.sparsePathwiseUpdate_hasLaw`: distributional law of the sparse
  pathwise update under independent Gaussian inducing variables
  `u \sim \mathcal{N}(\mu_u, \Sigma_u)`.
* `Papers.arxiv_2011_04026.pseudoDataInducing_uncorrelated_sum`,
  `Papers.arxiv_2011_04026.pseudoDataInducing_hasLaw`, and
  `Papers.arxiv_2011_04026.sparsePathwiseUpdate_pseudoDataInducing_eq`: uncorrelatedness of the
  Gaussian pseudo-data inducing variable `u` with `f_m + \tilde{\varepsilon}`, its true Gaussian
  law with covariance
  `(K_{m,m}^{-1} + \Lambda^{-1})^{-1} = K_{m,m} (K_{m,m} + \Lambda)^{-1} \Lambda`,
  and algebraic simplification of the sparse pathwise update.
* `Papers.arxiv_2011_04026.erratum_eq31_pseudodata_cov_counterexample`: concrete `1 \times 1`
  counterexample showing that the source formula `(K_{m,m}^{-1} + \Lambda)^{-1}` differs from the
  true inducing covariance `(K_{m,m}^{-1} + \Lambda^{-1})^{-1}`.

## Source correspondence

* Bayesian linear model (Section 4 & Section 4.2): `bayesianLinearModel`, `bayesianLinearKernel`,
  `stdBayesianLinearKernel`, `bayesianLinearModel_hasLaw_eval`.
* Galerkin FEM SPDE discretization (Section 4.4): `galerkin_fem_weights_hasLaw`.
* Weight-space pathwise update (Section 4.5): `weightSpaceUpdate`,
  `weightSpaceUpdate_hasLaw_condKernel`, `weightSpaceUpdate_hasLaw`.
* Gaussian observation pathwise update (Section 5.1):
  `gaussianObsPathwiseUpdate`, `gaussianObsPathwiseUpdate_hasLaw_condKernel`,
  `gaussianObsPathwiseUpdate_hasLaw`.
* Sparse pathwise update (Section 5.3): `sparsePathwiseUpdate`,
  `sparsePathwiseUpdate_hasLaw`.
* Gaussian pseudo-data variational family (Section 5.3, Eqs. (31) and (33)): `pseudoDataInducing`,
  `pseudoDataInducing_uncorrelated_sum`, `pseudoDataInducing_hasLaw`,
  `sparsePathwiseUpdate_pseudoDataInducing_eq`, `erratum_eq31_pseudodata_cov_counterexample`.

## Formalization notes

* In Section 5.3, Eq. (31) states the Gaussian pseudo-data inducing covariance as
  `\Sigma_u = (K_{m,m}^{-1} + \Lambda)^{-1}` rather than
  `(K_{m,m}^{-1} + \Lambda^{-1})^{-1} = K_{m,m} (K_{m,m} + \Lambda)^{-1} \Lambda`.
  See `pseudoDataInducing_hasLaw` and `erratum_eq31_pseudodata_cov_counterexample` (and
  `README.md`, `## Formalization Notes`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal MatrixOrder RealInnerProductSpace Matrix

namespace Papers.arxiv_2011_04026

section MatrixAndGaussianHelpers

private theorem posSemidef_fromBlocks_zero {α β : Type*} [Finite α] [Finite β]
    {S₁ : Matrix α α ℝ} {S₂ : Matrix β β ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) :
    (Matrix.fromBlocks S₁ 0 0 S₂).PosSemidef := by
  classical
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite β
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext (i | i) (j | j) <;> simp
    · simpa using (hS₁.isHermitian.apply j i).symm
    · simpa using (hS₂.isHermitian.apply j i).symm
  · have hquad : star x ⬝ᵥ (Matrix.fromBlocks S₁ 0 0 S₂).mulVec x =
        star (x ∘ Sum.inl) ⬝ᵥ S₁.mulVec (x ∘ Sum.inl) +
          star (x ∘ Sum.inr) ⬝ᵥ S₂.mulVec (x ∘ Sum.inr) := by
      simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type]
    rw [hquad]
    exact add_nonneg (hS₁.dotProduct_mulVec_nonneg _) (hS₂.dotProduct_mulVec_nonneg _)

private theorem posDef_add_of_posSemidef_posDef {κ : Type*} [Finite κ]
    {A B : Matrix κ κ ℝ} (hA : A.PosSemidef) (hB : B.PosDef) : (A + B).PosDef := by
  classical
  let _ := Fintype.ofFinite κ
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hA.isHermitian.add hB.isHermitian, fun x hx ↦ ?_⟩
  have hquad : star x ⬝ᵥ (A + B).mulVec x =
      star x ⬝ᵥ A.mulVec x + star x ⬝ᵥ B.mulVec x := by
    simp [Matrix.add_mulVec, dotProduct_add]
  rw [hquad]
  exact add_pos_of_nonneg_of_pos (hA.dotProduct_mulVec_nonneg x) (hB.dotProduct_mulVec_pos hx)

private theorem posDef_diagonal_of_pos {κ : Type*} [Finite κ] [DecidableEq κ]
    {d : κ → ℝ} (hd : ∀ i, 0 < d i) : (Matrix.diagonal d).PosDef := by
  classical
  let _ := Fintype.ofFinite κ
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply, star_trivial]
    split_ifs with h1 h2 h2
    · subst h1; rfl
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rfl
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
    have hquad : star x ⬝ᵥ (Matrix.diagonal d).mulVec x = ∑ i : κ, d i * (x i) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec_diagonal, star_trivial]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hquad]
    refine Finset.sum_pos' (fun i _ ↦ mul_nonneg (hd i).le (sq_nonneg _))
      ⟨i₀, Finset.mem_univ i₀, mul_pos (hd i₀) (sq_pos_of_ne_zero hi₀)⟩

private theorem toEuclideanLin_mul {α β γ : Type*} [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ]
    (A : Matrix α β ℝ) (B : Matrix β γ ℝ) (x : EuclideanSpace ℝ γ) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  classical
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private theorem toEuclideanLin_add {α β : Type*} [Fintype β] [DecidableEq β]
    (A B : Matrix α β ℝ) (x : EuclideanSpace ℝ β) :
    (A + B).toEuclideanLin x = A.toEuclideanLin x + B.toEuclideanLin x := by
  classical
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

private theorem toEuclideanLin_sub {α β : Type*} [Fintype β] [DecidableEq β]
    (A B : Matrix α β ℝ) (x : EuclideanSpace ℝ β) :
    (A - B).toEuclideanLin x = A.toEuclideanLin x - B.toEuclideanLin x := by
  classical
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

private theorem toEuclideanLin_neg {α β : Type*} [Fintype β] [DecidableEq β]
    (A : Matrix α β ℝ) (x : EuclideanSpace ℝ β) :
    (-A).toEuclideanLin x = -A.toEuclideanLin x := by
  classical
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

private theorem map_sumEquivProd_symm_multivariateGaussian {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (m₁ : EuclideanSpace ℝ α) {S₁ : Matrix α α ℝ} (hS₁ : S₁.PosSemidef)
    (m₂ : EuclideanSpace ℝ β) {S₂ : Matrix β β ℝ} (hS₂ : S₂.PosSemidef) :
    ((multivariateGaussian m₁ S₁).prod (multivariateGaussian m₂ S₂)).map
      (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := α) (κ := β)).symm =
      multivariateGaussian ((EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := α) (κ := β)).symm (m₁, m₂))
        (Matrix.fromBlocks S₁ 0 0 S₂) := by
  apply Measure.ext_of_charFun
  funext t
  let t₁ := (EuclideanSpace.sumEquivProd t).1
  let t₂ := (EuclideanSpace.sumEquivProd t).2
  have hS : (Matrix.fromBlocks S₁ 0 0 S₂).PosSemidef := posSemidef_fromBlocks_zero hS₁ hS₂
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  have hprod_int :
      (∫ p : EuclideanSpace ℝ α × EuclideanSpace ℝ β,
        Complex.exp
          (⟪(EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := α) (κ := β)).symm p, t⟫ * Complex.I)
        ∂((multivariateGaussian m₁ S₁).prod (multivariateGaussian m₂ S₂))) =
      (∫ x : EuclideanSpace ℝ α, Complex.exp (⟪x, t₁⟫ * Complex.I) ∂multivariateGaussian m₁ S₁) *
        (∫ y : EuclideanSpace ℝ β, Complex.exp (⟪y, t₂⟫ * Complex.I)
          ∂multivariateGaussian m₂ S₂) := by
    have hsplit :
        (fun p : EuclideanSpace ℝ α × EuclideanSpace ℝ β ↦
          Complex.exp
            (⟪(EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := α) (κ := β)).symm p, t⟫ * Complex.I)) =
        fun p ↦ Complex.exp (⟪p.1, t₁⟫ * Complex.I) * Complex.exp (⟪p.2, t₂⟫ * Complex.I) := by
      funext p
      have hinner :
          ⟪(EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := α) (κ := β)).symm p, t⟫ =
            ⟪p.1, t₁⟫ + ⟪p.2, t₂⟫ := by
        simp [t₁, t₂, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_sum_type]
      rw [hinner, Complex.ofReal_add, add_mul, Complex.exp_add]
    rw [hsplit]
    exact integral_prod_mul
      (fun x : EuclideanSpace ℝ α ↦ Complex.exp (⟪x, t₁⟫ * Complex.I))
      (fun y : EuclideanSpace ℝ β ↦ Complex.exp (⟪y, t₂⟫ * Complex.I))
  rw [hprod_int, ← charFun_apply, ← charFun_apply,
    charFun_multivariateGaussian hS₁ t₁, charFun_multivariateGaussian hS₂ t₂,
    charFun_multivariateGaussian hS t, ← Complex.exp_add]
  congr 1
  have hmean :
      ⟪t, (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := α) (κ := β)).symm (m₁, m₂)⟫ =
        ⟪t₁, m₁⟫ + ⟪t₂, m₂⟫ := by
    simp [t₁, t₂, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_sum_type]
  have hcov :
      t ⬝ᵥ (Matrix.fromBlocks S₁ 0 0 S₂) *ᵥ t = t₁ ⬝ᵥ S₁ *ᵥ t₁ + t₂ ⬝ᵥ S₂ *ᵥ t₂ := by
    simp [t₁, t₂, dotProduct, Matrix.mulVec, Fintype.sum_sum_type]
  rw [hmean, hcov, Complex.ofReal_add, Complex.ofReal_add]
  ring

private theorem hasLaw_sumEquivProd_symm_of_indepFun {Ω α β : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ α} {Y : Ω → EuclideanSpace ℝ β}
    {m₁ : EuclideanSpace ℝ α} {S₁ : Matrix α α ℝ} (hS₁ : S₁.PosSemidef)
    {m₂ : EuclideanSpace ℝ β} {S₂ : Matrix β β ℝ} (hS₂ : S₂.PosSemidef)
    (hX : HasLaw X (multivariateGaussian m₁ S₁) P)
    (hY : HasLaw Y (multivariateGaussian m₂ S₂) P)
    (hXY : IndepFun X Y P) :
    HasLaw (fun ω ↦ (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := α) (κ := β)).symm (X ω, Y ω))
      (multivariateGaussian
        ((EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := α) (κ := β)).symm (m₁, m₂))
        (Matrix.fromBlocks S₁ 0 0 S₂)) P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hprod : HasLaw (fun ω ↦ (X ω, Y ω))
      ((multivariateGaussian m₁ S₁).prod (multivariateGaussian m₂ S₂)) P :=
    hXY.hasLaw_prod hX hY
  have hsymm :
      HasLaw (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := α) (κ := β)).symm
        (multivariateGaussian
          ((EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := α) (κ := β)).symm (m₁, m₂))
          (Matrix.fromBlocks S₁ 0 0 S₂))
        ((multivariateGaussian m₁ S₁).prod (multivariateGaussian m₂ S₂)) :=
    ⟨by fun_prop, map_sumEquivProd_symm_multivariateGaussian m₁ hS₁ m₂ hS₂⟩
  exact hsymm.comp hprod

end MatrixAndGaussianHelpers

section BayesianLinearModels

/-- Finite-dimensional Bayesian linear model `\tilde{f}(x) = \sum_{i=1}^{\ell} w_i \phi_i(x)`
formed from basis functions `\phi_1, \ldots, \phi_\ell` and random weight vector `w`. -/
def bayesianLinearModel {X Ω : Type*} {ℓ : ℕ} (φ : Fin ℓ → X → ℝ)
    (w : Ω → EuclideanSpace ℝ (Fin ℓ)) (x : X) (ω : Ω) : ℝ :=
  ∑ i : Fin ℓ, w ω i * φ i x

/-- Defining formula for `bayesianLinearModel`. -/
theorem bayesianLinearModel_def {X Ω : Type*} {ℓ : ℕ} (φ : Fin ℓ → X → ℝ)
    (w : Ω → EuclideanSpace ℝ (Fin ℓ)) (x : X) (ω : Ω) :
    bayesianLinearModel φ w x ω = ∑ i : Fin ℓ, w ω i * φ i x :=
  rfl

/-- Covariance kernel `\tilde{k}(x, x') = \sum_{i,j} \phi_i(x) \Sigma_{w,ij} \phi_j(x')` of a
Bayesian linear model with weight covariance matrix `\Sigma_w`. -/
def bayesianLinearKernel {X : Type*} {ℓ : ℕ} (φ : Fin ℓ → X → ℝ)
    (Sigma_w : Matrix (Fin ℓ) (Fin ℓ) ℝ) (x x' : X) : ℝ :=
  ∑ i : Fin ℓ, ∑ j : Fin ℓ, φ i x * Sigma_w i j * φ j x'

/-- Defining formula for `bayesianLinearKernel`. -/
theorem bayesianLinearKernel_def {X : Type*} {ℓ : ℕ} (φ : Fin ℓ → X → ℝ)
    (Sigma_w : Matrix (Fin ℓ) (Fin ℓ) ℝ) (x x' : X) :
    bayesianLinearKernel φ Sigma_w x x' = ∑ i : Fin ℓ, ∑ j : Fin ℓ, φ i x * Sigma_w i j * φ j x' :=
  rfl

/-- Standard-normal Bayesian linear model kernel
`\tilde{k}(x, x') = \sum_{i=1}^\ell \phi_i(x) \phi_i(x')` corresponding to independent standard
Gaussian weights `w \sim \mathcal{N}(0, I)`. -/
def stdBayesianLinearKernel {X : Type*} {ℓ : ℕ} (φ : Fin ℓ → X → ℝ) (x x' : X) : ℝ :=
  ∑ i : Fin ℓ, φ i x * φ i x'

/-- Defining formula for `stdBayesianLinearKernel`. -/
theorem stdBayesianLinearKernel_def {X : Type*} {ℓ : ℕ} (φ : Fin ℓ → X → ℝ) (x x' : X) :
    stdBayesianLinearKernel φ x x' = ∑ i : Fin ℓ, φ i x * φ i x' :=
  rfl

/-- `stdBayesianLinearKernel` equals `bayesianLinearKernel` with identity weight covariance. -/
theorem stdBayesianLinearKernel_eq_bayesianLinearKernel_one {X : Type*} {ℓ : ℕ}
    (φ : Fin ℓ → X → ℝ) (x x' : X) :
    stdBayesianLinearKernel φ x x' = bayesianLinearKernel φ 1 x x' := by
  unfold stdBayesianLinearKernel bayesianLinearKernel
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Ne.symm hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- For centered Gaussian weights `w \sim \mathcal{N}(0, \Sigma_w)`, evaluating a Bayesian linear
model at any finite tuple of points `xs : Fin N → X` yields a centered multivariate Gaussian
random vector with covariance matrix `(bayesianLinearKernel φ Sigma_w (xs r) (xs s))_{r,s}`. -/
theorem bayesianLinearModel_hasLaw_eval {X Ω : Type*} [MeasurableSpace Ω] {ℓ N : ℕ}
    {P : Measure Ω} (φ : Fin ℓ → X → ℝ) {w : Ω → EuclideanSpace ℝ (Fin ℓ)}
    {Sigma_w : Matrix (Fin ℓ) (Fin ℓ) ℝ} (hSigma_w : Sigma_w.PosSemidef)
    (hw : HasLaw w (multivariateGaussian 0 Sigma_w) P) (xs : Fin N → X) :
    HasLaw (fun ω ↦ WithLp.toLp 2 fun r ↦ bayesianLinearModel φ w (xs r) ω)
      (multivariateGaussian 0
        (Matrix.of fun r s ↦ bayesianLinearKernel φ Sigma_w (xs r) (xs s))) P := by
  let Φ : Matrix (Fin N) (Fin ℓ) ℝ := Matrix.of fun r i ↦ φ i (xs r)
  have heval :
      (fun ω ↦ WithLp.toLp 2 fun r ↦ bayesianLinearModel φ w (xs r) ω) =
        (fun v : EuclideanSpace ℝ (Fin ℓ) ↦ Φ.toEuclideanLin v + 0) ∘ w := by
    funext ω
    ext r
    simp only [Function.comp_apply, add_zero, WithLp.ofLp_toLp, bayesianLinearModel_def,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Φ, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hcov : Φ * Sigma_w * Φᵀ =
      Matrix.of fun r s ↦ bayesianLinearKernel φ Sigma_w (xs r) (xs s) := by
    ext r s
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Φ, Matrix.of_apply,
      bayesianLinearKernel_def, Finset.sum_mul]
    rw [Finset.sum_comm]
  have haff :
      HasLaw (fun v : EuclideanSpace ℝ (Fin ℓ) ↦ Φ.toEuclideanLin v + 0)
        (multivariateGaussian 0
          (Matrix.of fun r s ↦ bayesianLinearKernel φ Sigma_w (xs r) (xs s)))
        (multivariateGaussian 0 Sigma_w) := by
    refine ⟨by fun_prop, ?_⟩
    rw [TauCeti.Probability.map_affine_multivariateGaussian 0 hSigma_w Φ 0, hcov]
    simp
  rw [heval]
  exact haff.comp hw

/-- Specialization of `bayesianLinearModel_hasLaw_eval` to independent standard Gaussian weights
`w \sim \mathcal{N}(0, I)` (as in random Fourier feature priors). -/
theorem bayesianLinearModel_std_hasLaw_eval {X Ω : Type*} [MeasurableSpace Ω] {ℓ N : ℕ}
    {P : Measure Ω} (φ : Fin ℓ → X → ℝ) {w : Ω → EuclideanSpace ℝ (Fin ℓ)}
    (hw : HasLaw w (multivariateGaussian 0 1) P) (xs : Fin N → X) :
    HasLaw (fun ω ↦ WithLp.toLp 2 fun r ↦ bayesianLinearModel φ w (xs r) ω)
      (multivariateGaussian 0 (Matrix.of fun r s ↦ stdBayesianLinearKernel φ (xs r) (xs s))) P := by
  simpa only [stdBayesianLinearKernel_eq_bayesianLinearKernel_one] using
    bayesianLinearModel_hasLaw_eval φ Matrix.PosSemidef.one hw xs

end BayesianLinearModels

section GalerkinSPDE

/-- Galerkin finite-element SPDE weight distribution: if `b \sim \mathcal{N}(0, M)` with `M`
positive semidefinite and `A` is invertible, then `w = A^{-1} b` solves `A w = b` and has
centered Gaussian law `\mathcal{N}(0, A^{-1} M A^{-\top})`. -/
theorem galerkin_fem_weights_hasLaw {Ω : Type*} [MeasurableSpace Ω] {ℓ : ℕ}
    {P : Measure Ω} {b : Ω → EuclideanSpace ℝ (Fin ℓ)}
    {M : Matrix (Fin ℓ) (Fin ℓ) ℝ} (hM : M.PosSemidef)
    (hb : HasLaw b (multivariateGaussian 0 M) P)
    {A : Matrix (Fin ℓ) (Fin ℓ) ℝ} (hA : IsUnit A.det) :
    let w := fun ω ↦ A⁻¹.toEuclideanLin (b ω)
    (∀ ω, A.toEuclideanLin (w ω) = b ω) ∧
      HasLaw w (multivariateGaussian 0 (A⁻¹ * M * A⁻¹ᵀ)) P := by
  dsimp only
  refine ⟨fun ω ↦ ?_, ?_⟩
  · rw [← toEuclideanLin_mul, Matrix.mul_nonsing_inv A hA]
    simp [Matrix.toLpLin_one]
  · have hw : (fun ω ↦ A⁻¹.toEuclideanLin (b ω)) =
        (fun v : EuclideanSpace ℝ (Fin ℓ) ↦ A⁻¹.toEuclideanLin v + 0) ∘ b := by
      funext ω
      simp
    have haff :
        HasLaw (fun v : EuclideanSpace ℝ (Fin ℓ) ↦ A⁻¹.toEuclideanLin v + 0)
          (multivariateGaussian 0 (A⁻¹ * M * A⁻¹ᵀ)) (multivariateGaussian 0 M) := by
      refine ⟨by fun_prop, ?_⟩
      rw [TauCeti.Probability.map_affine_multivariateGaussian 0 hM A⁻¹ 0]
      simp
    rw [hw]
    exact haff.comp hb

end GalerkinSPDE

section WeightSpaceUpdate

/-- Weight-space pathwise conditioning update
`w \mapsto w + \Phi_n^\top (\Phi_n \Phi_n^\top)^{-1} (y - \Phi_n w)` for a Bayesian linear model
with feature matrix `\Phi_n` and target observations `y`. -/
def weightSpaceUpdate {ℓ n : ℕ} (Φn : Matrix (Fin n) (Fin ℓ) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin ℓ)) :
    EuclideanSpace ℝ (Fin ℓ) :=
  w + (Φnᵀ * (Φn * Φnᵀ)⁻¹).toEuclideanLin (y - Φn.toEuclideanLin w)

/-- Defining formula for `weightSpaceUpdate`. -/
theorem weightSpaceUpdate_def {ℓ n : ℕ} (Φn : Matrix (Fin n) (Fin ℓ) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin ℓ)) :
    weightSpaceUpdate Φn y w =
      w + (Φnᵀ * (Φn * Φnᵀ)⁻¹).toEuclideanLin (y - Φn.toEuclideanLin w) :=
  rfl

/-- Pushing forward the standard Gaussian weight prior `\mathcal{N}(0, I)` under
`weightSpaceUpdate Φn y` yields the conditional Gaussian kernel of `(w, \Phi_n w)` given
`\Phi_n w = y`. -/
theorem weightSpaceUpdate_hasLaw_condKernel {ℓ n : ℕ} (Φn : Matrix (Fin n) (Fin ℓ) ℝ)
    (hΦ : (Φn * Φnᵀ).PosDef) (y : EuclideanSpace ℝ (Fin n)) :
    (multivariateGaussian 0 (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ)).map (weightSpaceUpdate Φn y) =
      (0 : EuclideanSpace ℝ (Fin ℓ ⊕ Fin n)).gaussianCondKernel
        (Matrix.fromBlocks 1 Φnᵀ Φn (Φn * Φnᵀ)) y := by
  let J : Matrix (Fin ℓ ⊕ Fin n) (Fin ℓ) ℝ := Matrix.fromRows 1 Φn
  let S_joint : Matrix (Fin ℓ ⊕ Fin n) (Fin ℓ ⊕ Fin n) ℝ := Matrix.fromBlocks 1 Φnᵀ Φn (Φn * Φnᵀ)
  have hJSJ : J * (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) * Jᵀ = S_joint := by
    ext (i | i) (j | j)
    · simp [J, S_joint, Matrix.mul_apply, Matrix.one_apply]
    · simp [J, S_joint, Matrix.mul_apply, Matrix.one_apply]
    · simp [J, S_joint, Matrix.mul_apply, Matrix.one_apply]
    · simp [J, S_joint, Matrix.mul_apply]
  have hS_psd : S_joint.PosSemidef := by
    rw [← hJSJ]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosSemidef.one.mul_mul_conjTranspose_same J
  have hS₂₂ : (S_joint.submatrix Sum.inr Sum.inr).PosDef := hΦ
  have hJ_vec (w : EuclideanSpace ℝ (Fin ℓ)) :
      EuclideanSpace.sumEquivProd (J.toEuclideanLin w) = (w, Φn.toEuclideanLin w) := by
    ext i
    · have hl : (J.toEuclideanLin w).ofLp = Matrix.mulVec J w.ofLp := by
        simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) J w
      change (J.toEuclideanLin w).ofLp (Sum.inl i) = w.ofLp i
      rw [hl]
      simp [J, Matrix.fromRows_mulVec]
    · have hl : (J.toEuclideanLin w).ofLp = Matrix.mulVec J w.ofLp := by
        simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) J w
      have hr : (Φn.toEuclideanLin w).ofLp = Matrix.mulVec Φn w.ofLp := by
        simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) Φn w
      change (J.toEuclideanLin w).ofLp (Sum.inr i) = (Φn.toEuclideanLin w).ofLp i
      rw [hl, hr]
      simp [J, Matrix.fromRows_mulVec]
  have hJ_law : HasLaw (fun w : EuclideanSpace ℝ (Fin ℓ) ↦ J.toEuclideanLin w)
      (multivariateGaussian 0 S_joint)
      (multivariateGaussian 0 (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ)) := by
    refine ⟨by fun_prop, ?_⟩
    have h := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin ℓ)) Matrix.PosSemidef.one J 0
    rw [hJSJ] at h
    simpa using h
  have hmath := matheron_update_law hJ_law hS_psd hS₂₂ y
  have hcomp :
      (fun w : EuclideanSpace ℝ (Fin ℓ) ↦
        matheronUpdateFinite S_joint y
          (EuclideanSpace.sumEquivProd (J.toEuclideanLin w)).1
          (EuclideanSpace.sumEquivProd (J.toEuclideanLin w)).2) =
        weightSpaceUpdate Φn y := by
    funext w
    rw [hJ_vec w]
    rfl
  rw [hcomp] at hmath
  exact hmath

/-- Explicit conditional Gaussian law of `weightSpaceUpdate Φn y` under `w \sim \mathcal{N}(0, I)`:
mean `\Phi_n^\top (\Phi_n \Phi_n^\top)^{-1} y` and covariance
`I - \Phi_n^\top (\Phi_n \Phi_n^\top)^{-1} \Phi_n`. -/
theorem weightSpaceUpdate_hasLaw {ℓ n : ℕ} (Φn : Matrix (Fin n) (Fin ℓ) ℝ)
    (hΦ : (Φn * Φnᵀ).PosDef) (y : EuclideanSpace ℝ (Fin n)) :
    (multivariateGaussian 0 (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ)).map (weightSpaceUpdate Φn y) =
      multivariateGaussian ((Φnᵀ * (Φn * Φnᵀ)⁻¹).toEuclideanLin y)
        (1 - Φnᵀ * (Φn * Φnᵀ)⁻¹ * Φn) := by
  rw [weightSpaceUpdate_hasLaw_condKernel Φn hΦ y, EuclideanSpace.gaussianCondKernel_apply]
  have hS₂₂ : ((Matrix.fromBlocks (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) Φnᵀ Φn (Φn * Φnᵀ)).submatrix
      Sum.inr Sum.inr).PosDef := hΦ
  rw [EuclideanSpace.gaussianCondMean_of_posDef _ hS₂₂, Matrix.gaussianCondCov_of_posDef hS₂₂]
  change multivariateGaussian
      (0 + ((Matrix.fromBlocks (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) Φnᵀ Φn (Φn * Φnᵀ)).submatrix
        Sum.inl Sum.inr *
        ((Matrix.fromBlocks (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) Φnᵀ Φn (Φn * Φnᵀ)).submatrix
          Sum.inr Sum.inr)⁻¹).toEuclideanLin (y - 0))
      ((Matrix.fromBlocks (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) Φnᵀ Φn (Φn * Φnᵀ)).submatrix
        Sum.inl Sum.inl -
        (Matrix.fromBlocks (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) Φnᵀ Φn (Φn * Φnᵀ)).submatrix
          Sum.inl Sum.inr *
        ((Matrix.fromBlocks (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) Φnᵀ Φn (Φn * Φnᵀ)).submatrix
          Sum.inr Sum.inr)⁻¹ *
        (Matrix.fromBlocks (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) Φnᵀ Φn (Φn * Φnᵀ)).submatrix
          Sum.inr Sum.inl) =
    multivariateGaussian ((Φnᵀ * (Φn * Φnᵀ)⁻¹).toEuclideanLin y)
      (1 - Φnᵀ * (Φn * Φnᵀ)⁻¹ * Φn)
  simp only [sub_zero, zero_add]
  rfl

/-- Random-variable form of weight-space pathwise conditioning for
`HasLaw w (multivariateGaussian 0 1) P`. -/
theorem weightSpaceUpdate_hasLaw_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {ℓ n : ℕ}
    {P : Measure Ω} {w : Ω → EuclideanSpace ℝ (Fin ℓ)}
    (hw : HasLaw w (multivariateGaussian 0 (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ)) P)
    (Φn : Matrix (Fin n) (Fin ℓ) ℝ) (hΦ : (Φn * Φnᵀ).PosDef)
    (y : EuclideanSpace ℝ (Fin n)) :
    HasLaw (fun ω ↦ weightSpaceUpdate Φn y (w ω))
      (multivariateGaussian ((Φnᵀ * (Φn * Φnᵀ)⁻¹).toEuclideanLin y)
        (1 - Φnᵀ * (Φn * Φnᵀ)⁻¹ * Φn)) P := by
  have hmap : HasLaw (weightSpaceUpdate Φn y)
      (multivariateGaussian ((Φnᵀ * (Φn * Φnᵀ)⁻¹).toEuclideanLin y)
        (1 - Φnᵀ * (Φn * Φnᵀ)⁻¹ * Φn))
      (multivariateGaussian 0 (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ)) := by
    refine ⟨?_, weightSpaceUpdate_hasLaw Φn hΦ y⟩
    unfold weightSpaceUpdate
    fun_prop
  exact hmap.comp hw

end WeightSpaceUpdate

section GaussianObservationUpdate

variable {ι κ : Type*}

/-- Pathwise conditioning update for Gaussian observations `\gamma = f_n + \varepsilon` with
noise variance `\sigma^2`:
`(f_*, f_n, \varepsilon) \mapsto f_* + K_{*,n} (K_{n,n} + \sigma^2 I)^{-1} (y - f_n - \varepsilon)`.
-/
def gaussianObsPathwiseUpdate [Fintype κ] [DecidableEq κ]
    (K_sn : Matrix ι κ ℝ) (K_nn : Matrix κ κ ℝ) (σ : ℝ)
    (y : EuclideanSpace ℝ κ) (f_star : EuclideanSpace ℝ ι)
    (f_n eps : EuclideanSpace ℝ κ) : EuclideanSpace ℝ ι :=
  f_star + (K_sn * (K_nn + σ ^ 2 • 1)⁻¹).toEuclideanLin (y - f_n - eps)

/-- Defining formula for `gaussianObsPathwiseUpdate`. -/
theorem gaussianObsPathwiseUpdate_def [Fintype κ] [DecidableEq κ]
    (K_sn : Matrix ι κ ℝ) (K_nn : Matrix κ κ ℝ) (σ : ℝ)
    (y : EuclideanSpace ℝ κ) (f_star : EuclideanSpace ℝ ι)
    (f_n eps : EuclideanSpace ℝ κ) :
    gaussianObsPathwiseUpdate K_sn K_nn σ y f_star f_n eps =
      f_star + (K_sn * (K_nn + σ ^ 2 • 1)⁻¹).toEuclideanLin (y - f_n - eps) :=
  rfl

/-- Pushing forward a jointly Gaussian prior evaluation `f_all = (f_*, f_n)` and independent
observation noise `\varepsilon \sim \mathcal{N}(0, \sigma^2 I)` (`0 < \sigma`) under
`gaussianObsPathwiseUpdate` produces the conditional Gaussian kernel of `(f_*, f_n + \varepsilon)`
given `f_n + \varepsilon = y`. -/
theorem gaussianObsPathwiseUpdate_hasLaw_condKernel {Ω : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {P : Measure Ω} {f_all : Ω → EuclideanSpace ℝ (ι ⊕ κ)}
    {ε : Ω → EuclideanSpace ℝ κ}
    {m_all : EuclideanSpace ℝ (ι ⊕ κ)} {K_joint : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ}
    (hK : K_joint.PosSemidef)
    (hf : HasLaw f_all (multivariateGaussian m_all K_joint) P)
    {σ : ℝ} (hσ : 0 < σ)
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix κ κ ℝ))) P)
    (hind : IndepFun f_all ε P) (y : EuclideanSpace ℝ κ) :
    HasLaw (fun ω ↦ gaussianObsPathwiseUpdate
        (K_joint.submatrix Sum.inl Sum.inr) (K_joint.submatrix Sum.inr Sum.inr) σ y
        (EuclideanSpace.sumEquivProd (f_all ω)).1
        (EuclideanSpace.sumEquivProd (f_all ω)).2 (ε ω))
      (m_all.gaussianCondKernel (K_joint + Matrix.fromBlocks 0 0 0 (σ ^ 2 • 1)) y) P := by
  have : IsProbabilityMeasure P := hf.isProbabilityMeasure
  have hσ_psd : (σ ^ 2 • (1 : Matrix κ κ ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ)
  have hσ_pd : (σ ^ 2 • (1 : Matrix κ κ ℝ)).PosDef :=
    Matrix.PosDef.one.smul (sq_pos_of_pos hσ)
  let Z : Ω → EuclideanSpace ℝ ((ι ⊕ κ) ⊕ κ) := fun ω ↦
    (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι ⊕ κ) (κ := κ)).symm (f_all ω, ε ω)
  let m_Z : EuclideanSpace ℝ ((ι ⊕ κ) ⊕ κ) :=
    (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι ⊕ κ) (κ := κ)).symm (m_all, 0)
  let S_Z : Matrix ((ι ⊕ κ) ⊕ κ) ((ι ⊕ κ) ⊕ κ) ℝ :=
    Matrix.fromBlocks K_joint 0 0 (σ ^ 2 • 1)
  have hS_Z : S_Z.PosSemidef := posSemidef_fromBlocks_zero hK hσ_psd
  have hZ : HasLaw Z (multivariateGaussian m_Z S_Z) P :=
    hasLaw_sumEquivProd_symm_of_indepFun hK hσ_psd hf hε hind
  let B : Matrix (ι ⊕ κ) κ ℝ := Matrix.fromRows 0 1
  let L : Matrix (ι ⊕ κ) ((ι ⊕ κ) ⊕ κ) ℝ := Matrix.fromCols 1 B
  let K_noisy : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := K_joint + Matrix.fromBlocks 0 0 0 (σ ^ 2 • 1)
  have hL_vec (z : EuclideanSpace ℝ ((ι ⊕ κ) ⊕ κ)) :
      EuclideanSpace.sumEquivProd (L.toEuclideanLin z) =
        ((EuclideanSpace.sumEquivProd (EuclideanSpace.sumEquivProd z).1).1,
          (EuclideanSpace.sumEquivProd (EuclideanSpace.sumEquivProd z).1).2 +
            (EuclideanSpace.sumEquivProd z).2) := by
    have hl : (L.toEuclideanLin z).ofLp = Matrix.mulVec L z.ofLp := by
      simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) L z
    ext i
    · change (L.toEuclideanLin z).ofLp (Sum.inl i) = _
      rw [hl]
      simp [L, B, Matrix.fromCols_mulVec, Matrix.fromRows_mulVec]
    · change (L.toEuclideanLin z).ofLp (Sum.inr i) = _
      rw [hl]
      simp [L, B, Matrix.fromCols_mulVec, Matrix.fromRows_mulVec]
  have hLm : L.toEuclideanLin m_Z = m_all := by
    apply (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι) (κ := κ)).injective
    rw [hL_vec m_Z]
    ext i <;> simp [m_Z]
  have hLSL : L * S_Z * Lᵀ = K_noisy := by
    have hB_cov : B * (σ ^ 2 • (1 : Matrix κ κ ℝ)) * Bᵀ =
        Matrix.fromBlocks 0 0 0 (σ ^ 2 • 1) := by
      ext (i | i) (j | j) <;> simp [B, Matrix.mul_apply, Matrix.one_apply]
    calc
      L * S_Z * Lᵀ =
          Matrix.fromCols (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) B *
            Matrix.fromBlocks K_joint 0 0 (σ ^ 2 • 1) *
            (Matrix.fromCols (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) B)ᵀ := rfl
      _ = K_joint + B * (σ ^ 2 • (1 : Matrix κ κ ℝ)) * Bᵀ := by
        simp [Matrix.fromCols_mul_fromBlocks, Matrix.transpose_fromCols,
          Matrix.fromCols_mul_fromRows]
      _ = K_noisy := by rw [hB_cov]
  let Y_noisy : Ω → EuclideanSpace ℝ (ι ⊕ κ) := fun ω ↦ L.toEuclideanLin (Z ω)
  have hY : HasLaw Y_noisy (multivariateGaussian m_all K_noisy) P := by
    have haff : HasLaw (fun z ↦ L.toEuclideanLin z + 0)
        (multivariateGaussian m_all K_noisy) (multivariateGaussian m_Z S_Z) := by
      refine ⟨by fun_prop, ?_⟩
      rw [TauCeti.Probability.map_affine_multivariateGaussian m_Z hS_Z L 0, hLm, hLSL, add_zero]
    have hcomp : Y_noisy = (fun z ↦ L.toEuclideanLin z + 0) ∘ Z := by
      funext ω
      simp [Y_noisy]
    rw [hcomp]
    exact haff.comp hZ
  have hK_noisy_psd : K_noisy.PosSemidef := by
    rw [← hLSL]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS_Z.mul_mul_conjTranspose_same L
  have hK_noisy_22 : (K_noisy.submatrix Sum.inr Sum.inr).PosDef := by
    have hsub : K_noisy.submatrix Sum.inr Sum.inr =
        K_joint.submatrix Sum.inr Sum.inr + σ ^ 2 • 1 := by
      ext i j
      simp [K_noisy]
    rw [hsub]
    exact posDef_add_of_posSemidef_posDef (hK.submatrix Sum.inr) hσ_pd
  have hmath := matheron_update_law hY hK_noisy_psd hK_noisy_22 y
  have heq_fun :
      (fun ω ↦ gaussianObsPathwiseUpdate
        (K_joint.submatrix Sum.inl Sum.inr) (K_joint.submatrix Sum.inr Sum.inr) σ y
        (EuclideanSpace.sumEquivProd (f_all ω)).1
        (EuclideanSpace.sumEquivProd (f_all ω)).2 (ε ω)) =
      (fun ω ↦ matheronUpdateFinite K_noisy y
        (EuclideanSpace.sumEquivProd (Y_noisy ω)).1
        (EuclideanSpace.sumEquivProd (Y_noisy ω)).2) := by
    funext ω
    have hY_ω : EuclideanSpace.sumEquivProd (Y_noisy ω) =
        ((EuclideanSpace.sumEquivProd (f_all ω)).1,
          (EuclideanSpace.sumEquivProd (f_all ω)).2 + ε ω) := by
      dsimp only [Y_noisy]
      rw [hL_vec (Z ω)]
      simp [Z]
    rw [hY_ω]
    have h12 : K_noisy.submatrix Sum.inl Sum.inr = K_joint.submatrix Sum.inl Sum.inr := by
      ext i j
      simp [K_noisy]
    have h22 : K_noisy.submatrix Sum.inr Sum.inr =
        K_joint.submatrix Sum.inr Sum.inr + σ ^ 2 • 1 := by
      ext i j
      simp [K_noisy]
    simp only [gaussianObsPathwiseUpdate_def, matheronUpdateFinite_def, h12, h22]
    congr 2
    abel
  refine ⟨?_, ?_⟩
  · rw [heq_fun]
    simp only [matheronUpdateFinite_def]
    unfold Y_noisy Z
    fun_prop
  · rw [heq_fun, hmath]

/-- Explicit Gaussian posterior law produced by `gaussianObsPathwiseUpdate`:
mean `m_* + K_{*,n} (K_{n,n} + \sigma^2 I)^{-1} (y - m_n)` and covariance
`K_{*,*} - K_{*,n} (K_{n,n} + \sigma^2 I)^{-1} K_{n,*}`. -/
theorem gaussianObsPathwiseUpdate_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {P : Measure Ω} {f_all : Ω → EuclideanSpace ℝ (ι ⊕ κ)}
    {ε : Ω → EuclideanSpace ℝ κ}
    {m_all : EuclideanSpace ℝ (ι ⊕ κ)} {K_joint : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ}
    (hK : K_joint.PosSemidef)
    (hf : HasLaw f_all (multivariateGaussian m_all K_joint) P)
    {σ : ℝ} (hσ : 0 < σ)
    (hε : HasLaw ε (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix κ κ ℝ))) P)
    (hind : IndepFun f_all ε P) (y : EuclideanSpace ℝ κ) :
    HasLaw (fun ω ↦ gaussianObsPathwiseUpdate
        (K_joint.submatrix Sum.inl Sum.inr) (K_joint.submatrix Sum.inr Sum.inr) σ y
        (EuclideanSpace.sumEquivProd (f_all ω)).1
        (EuclideanSpace.sumEquivProd (f_all ω)).2 (ε ω))
      (multivariateGaussian
        ((EuclideanSpace.sumEquivProd m_all).1 +
          (K_joint.submatrix Sum.inl Sum.inr *
            (K_joint.submatrix Sum.inr Sum.inr + σ ^ 2 • 1)⁻¹).toEuclideanLin
            (y - (EuclideanSpace.sumEquivProd m_all).2))
        (K_joint.submatrix Sum.inl Sum.inl -
          K_joint.submatrix Sum.inl Sum.inr *
            (K_joint.submatrix Sum.inr Sum.inr + σ ^ 2 • 1)⁻¹ *
            K_joint.submatrix Sum.inr Sum.inl)) P := by
  have h := gaussianObsPathwiseUpdate_hasLaw_condKernel hK hf hσ hε hind y
  let K_noisy : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ := K_joint + Matrix.fromBlocks 0 0 0 (σ ^ 2 • 1)
  have hK_noisy_22 : (K_noisy.submatrix Sum.inr Sum.inr).PosDef := by
    have hsub : K_noisy.submatrix Sum.inr Sum.inr =
        K_joint.submatrix Sum.inr Sum.inr + σ ^ 2 • 1 := by
      ext i j
      simp [K_noisy]
    rw [hsub]
    exact posDef_add_of_posSemidef_posDef (hK.submatrix Sum.inr)
      (Matrix.PosDef.one.smul (sq_pos_of_pos hσ))
  have h11 : K_noisy.submatrix Sum.inl Sum.inl = K_joint.submatrix Sum.inl Sum.inl := by
    ext i j; simp [K_noisy]
  have h12 : K_noisy.submatrix Sum.inl Sum.inr = K_joint.submatrix Sum.inl Sum.inr := by
    ext i j; simp [K_noisy]
  have h21 : K_noisy.submatrix Sum.inr Sum.inl = K_joint.submatrix Sum.inr Sum.inl := by
    ext i j; simp [K_noisy]
  have h22 : K_noisy.submatrix Sum.inr Sum.inr =
      K_joint.submatrix Sum.inr Sum.inr + σ ^ 2 • 1 := by
    ext i j; simp [K_noisy]
  convert h using 2
  rw [EuclideanSpace.gaussianCondKernel_apply,
    EuclideanSpace.gaussianCondMean_of_posDef _ hK_noisy_22,
    Matrix.gaussianCondCov_of_posDef hK_noisy_22, h11, h12, h21, h22]

end GaussianObservationUpdate

section SparseAndPseudoDataUpdates

variable {ι κ : Type*}

/-- Sparse pathwise conditioning update given inducing values `u`:
`(u, f_*, f_m) \mapsto f_* + K_{*,m} K_{m,m}^{-1} (u - f_m)`. -/
def sparsePathwiseUpdate [Fintype κ] [DecidableEq κ]
    (K_sm : Matrix ι κ ℝ) (K_mm : Matrix κ κ ℝ)
    (u : EuclideanSpace ℝ κ) (f_star : EuclideanSpace ℝ ι)
    (f_m : EuclideanSpace ℝ κ) : EuclideanSpace ℝ ι :=
  f_star + (K_sm * K_mm⁻¹).toEuclideanLin (u - f_m)

/-- Defining formula for `sparsePathwiseUpdate`. -/
theorem sparsePathwiseUpdate_def [Fintype κ] [DecidableEq κ]
    (K_sm : Matrix ι κ ℝ) (K_mm : Matrix κ κ ℝ)
    (u : EuclideanSpace ℝ κ) (f_star : EuclideanSpace ℝ ι)
    (f_m : EuclideanSpace ℝ κ) :
    sparsePathwiseUpdate K_sm K_mm u f_star f_m =
      f_star + (K_sm * K_mm⁻¹).toEuclideanLin (u - f_m) :=
  rfl

/-- Distributional law of the sparse pathwise update when `u \sim \mathcal{N}(\mu_u, \Sigma_u)` is
independent of `(f_*, f_m) \sim \mathcal{N}(m, K)` with `K_{m,m}` positive definite:
mean `m_* + K_{*,m} K_{m,m}^{-1} (\mu_u - m_m)` and covariance
`K_{*,*} - K_{*,m} K_{m,m}^{-1} K_{m,*} + K_{*,m} K_{m,m}^{-1} \Sigma_u K_{m,m}^{-1} K_{*,m}^\top`.
-/
theorem sparsePathwiseUpdate_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {P : Measure Ω} {u : Ω → EuclideanSpace ℝ κ}
    {f_all : Ω → EuclideanSpace ℝ (ι ⊕ κ)}
    {μu : EuclideanSpace ℝ κ} {Sigma_u : Matrix κ κ ℝ} (hSigma_u : Sigma_u.PosSemidef)
    (hu : HasLaw u (multivariateGaussian μu Sigma_u) P)
    {m_all : EuclideanSpace ℝ (ι ⊕ κ)} {K_joint : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ}
    (hK : K_joint.PosSemidef)
    (hKmm : (K_joint.submatrix Sum.inr Sum.inr).PosDef)
    (hf : HasLaw f_all (multivariateGaussian m_all K_joint) P)
    (hind : IndepFun u f_all P) :
    let K_ss := K_joint.submatrix Sum.inl Sum.inl
    let K_sm := K_joint.submatrix Sum.inl Sum.inr
    let K_ms := K_joint.submatrix Sum.inr Sum.inl
    let K_mm := K_joint.submatrix Sum.inr Sum.inr
    HasLaw (fun ω ↦ sparsePathwiseUpdate K_sm K_mm (u ω)
        (EuclideanSpace.sumEquivProd (f_all ω)).1
        (EuclideanSpace.sumEquivProd (f_all ω)).2)
      (multivariateGaussian
        ((EuclideanSpace.sumEquivProd m_all).1 +
          (K_sm * K_mm⁻¹).toEuclideanLin (μu - (EuclideanSpace.sumEquivProd m_all).2))
        (K_ss - K_sm * K_mm⁻¹ * K_ms + K_sm * K_mm⁻¹ * Sigma_u * K_mm⁻¹ * K_smᵀ)) P := by
  dsimp only
  let K_ss := K_joint.submatrix Sum.inl Sum.inl
  let K_sm := K_joint.submatrix Sum.inl Sum.inr
  let K_ms := K_joint.submatrix Sum.inr Sum.inl
  let K_mm := K_joint.submatrix Sum.inr Sum.inr
  let A : Matrix ι κ ℝ := K_sm * K_mm⁻¹
  let Z : Ω → EuclideanSpace ℝ (κ ⊕ (ι ⊕ κ)) := fun ω ↦
    (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := κ) (κ := ι ⊕ κ)).symm (u ω, f_all ω)
  let m_Z : EuclideanSpace ℝ (κ ⊕ (ι ⊕ κ)) :=
    (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := κ) (κ := ι ⊕ κ)).symm (μu, m_all)
  let S_Z : Matrix (κ ⊕ (ι ⊕ κ)) (κ ⊕ (ι ⊕ κ)) ℝ := Matrix.fromBlocks Sigma_u 0 0 K_joint
  have hS_Z : S_Z.PosSemidef := posSemidef_fromBlocks_zero hSigma_u hK
  have hZ : HasLaw Z (multivariateGaussian m_Z S_Z) P :=
    hasLaw_sumEquivProd_symm_of_indepFun hSigma_u hK hu hf hind
  let R₂ : Matrix ι (ι ⊕ κ) ℝ := Matrix.fromCols 1 (-A)
  let R : Matrix ι (κ ⊕ (ι ⊕ κ)) ℝ := Matrix.fromCols A R₂
  have hR_vec (z : EuclideanSpace ℝ (κ ⊕ (ι ⊕ κ))) :
      R.toEuclideanLin z =
        (EuclideanSpace.sumEquivProd (EuclideanSpace.sumEquivProd z).2).1 +
          A.toEuclideanLin ((EuclideanSpace.sumEquivProd z).1 -
            (EuclideanSpace.sumEquivProd (EuclideanSpace.sumEquivProd z).2).2) := by
    have hl : (R.toEuclideanLin z).ofLp = Matrix.mulVec R z.ofLp := by
      simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) R z
    have hA : (A.toEuclideanLin ((EuclideanSpace.sumEquivProd z).1 -
        (EuclideanSpace.sumEquivProd (EuclideanSpace.sumEquivProd z).2).2)).ofLp =
        Matrix.mulVec A ((EuclideanSpace.sumEquivProd z).1 -
          (EuclideanSpace.sumEquivProd (EuclideanSpace.sumEquivProd z).2).2).ofLp := by
      simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) A _
    ext i
    change (R.toEuclideanLin z).ofLp i = _
    rw [hl, WithLp.ofLp_add, hA]
    simp only [R, R₂, Matrix.fromCols_mulVec, Matrix.one_mulVec, Matrix.neg_mulVec,
      WithLp.ofLp_sub, Pi.add_apply, Pi.neg_apply]
    rw [Matrix.mulVec_sub, Pi.sub_apply]
    change (A *ᵥ z.ofLp ∘ Sum.inl) i + (((z.ofLp ∘ Sum.inr) ∘ Sum.inl) i +
        -(A *ᵥ (z.ofLp ∘ Sum.inr) ∘ Sum.inr) i) =
      ((z.ofLp ∘ Sum.inr) ∘ Sum.inl) i +
        ((A *ᵥ z.ofLp ∘ Sum.inl) i - (A *ᵥ (z.ofLp ∘ Sum.inr) ∘ Sum.inr) i)
    ring
  have hKmm_unit : IsUnit K_mm.det := (Matrix.isUnit_iff_isUnit_det K_mm).mp hKmm.isUnit
  have hKmm_symm : K_mmᵀ = K_mm := by
    ext i j
    have h := (hK.isHermitian.apply (Sum.inr j) (Sum.inr i)).symm
    simpa [K_mm] using h
  have hKsm_tr : K_smᵀ = K_ms := by
    ext i j
    have h := (hK.isHermitian.apply (Sum.inl j) (Sum.inr i)).symm
    simpa [K_sm, K_ms] using h
  have hAKmm : A * K_mm = K_sm := by
    dsimp only [A]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul K_mm hKmm_unit, Matrix.mul_one]
  have hAtr : Aᵀ = K_mm⁻¹ * K_ms := by
    dsimp only [A]
    rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hKmm_symm, hKsm_tr]
  have hRSR : R * S_Z * Rᵀ =
      K_ss - K_sm * K_mm⁻¹ * K_ms + K_sm * K_mm⁻¹ * Sigma_u * K_mm⁻¹ * K_smᵀ := by
    have hblocks : Matrix.fromBlocks K_ss K_sm K_ms K_mm = K_joint := by
      ext (i | i) (j | j) <;> rfl
    have hR₂K : R₂ * K_joint * R₂ᵀ = K_ss - K_sm * K_mm⁻¹ * K_ms := by
      calc
        R₂ * K_joint * R₂ᵀ =
            Matrix.fromCols 1 (-A) * Matrix.fromBlocks K_ss K_sm K_ms K_mm *
              (Matrix.fromCols 1 (-A))ᵀ := by rw [← hblocks]
        _ = (K_ss - A * K_ms) * 1 + (K_sm - A * K_mm) * (-A)ᵀ := by
          simp [Matrix.fromCols_mul_fromBlocks, Matrix.transpose_fromCols,
            Matrix.fromCols_mul_fromRows, sub_eq_add_neg]
        _ = K_ss - K_sm * K_mm⁻¹ * K_ms := by
          rw [hAKmm, sub_self]
          simp [A, Matrix.mul_assoc]
    have hASigmaA : A * Sigma_u * Aᵀ = K_sm * K_mm⁻¹ * Sigma_u * K_mm⁻¹ * K_smᵀ := by
      calc
        A * Sigma_u * Aᵀ = K_sm * K_mm⁻¹ * Sigma_u * (K_mm⁻¹ * K_ms) := by rw [hAtr]
        _ = K_sm * K_mm⁻¹ * Sigma_u * K_mm⁻¹ * K_smᵀ := by
          rw [← hKsm_tr]
          simp only [Matrix.mul_assoc]
    calc
      R * S_Z * Rᵀ =
          Matrix.fromCols A R₂ * Matrix.fromBlocks Sigma_u 0 0 K_joint *
            (Matrix.fromCols A R₂)ᵀ := rfl
      _ = A * Sigma_u * Aᵀ + R₂ * K_joint * R₂ᵀ := by
        simp [Matrix.fromCols_mul_fromBlocks, Matrix.transpose_fromCols,
          Matrix.fromCols_mul_fromRows]
      _ = K_ss - K_sm * K_mm⁻¹ * K_ms + K_sm * K_mm⁻¹ * Sigma_u * K_mm⁻¹ * K_smᵀ := by
        rw [hR₂K, hASigmaA, add_comm]
  have haff : HasLaw (fun z ↦ R.toEuclideanLin z + 0)
      (multivariateGaussian
        ((EuclideanSpace.sumEquivProd m_all).1 +
          (K_sm * K_mm⁻¹).toEuclideanLin (μu - (EuclideanSpace.sumEquivProd m_all).2))
        (K_ss - K_sm * K_mm⁻¹ * K_ms + K_sm * K_mm⁻¹ * Sigma_u * K_mm⁻¹ * K_smᵀ))
      (multivariateGaussian m_Z S_Z) := by
    refine ⟨by fun_prop, ?_⟩
    rw [TauCeti.Probability.map_affine_multivariateGaussian m_Z hS_Z R 0, hR_vec m_Z, hRSR]
    simp [m_Z, A]
  have hcomp :
      (fun ω ↦ sparsePathwiseUpdate K_sm K_mm (u ω)
        (EuclideanSpace.sumEquivProd (f_all ω)).1
        (EuclideanSpace.sumEquivProd (f_all ω)).2) =
      (fun z ↦ R.toEuclideanLin z + 0) ∘ Z := by
    funext ω
    simp only [Function.comp_apply, add_zero]
    rw [hR_vec (Z ω)]
    simp [Z, sparsePathwiseUpdate_def, A]
  rw [hcomp]
  exact haff.comp hZ

/-- Gaussian pseudo-data inducing variable
`u = f_m + K_{m,m} (K_{m,m} + \Lambda)^{-1} (\tilde{y} - f_m - \tilde{\varepsilon})`
parameterized by pseudo-observations `\tilde{y}` and diagonal pseudo-noise covariance `\Lambda`. -/
def pseudoDataInducing [Fintype κ] [DecidableEq κ]
    (K_mm Λ : Matrix κ κ ℝ) (ytilde f_m epstilde : EuclideanSpace ℝ κ) :
    EuclideanSpace ℝ κ :=
  f_m + (K_mm * (K_mm + Λ)⁻¹).toEuclideanLin (ytilde - f_m - epstilde)

/-- Defining formula for `pseudoDataInducing`. -/
theorem pseudoDataInducing_def [Fintype κ] [DecidableEq κ]
    (K_mm Λ : Matrix κ κ ℝ) (ytilde f_m epstilde : EuclideanSpace ℝ κ) :
    pseudoDataInducing K_mm Λ ytilde f_m epstilde =
      f_m + (K_mm * (K_mm + Λ)⁻¹).toEuclideanLin (ytilde - f_m - epstilde) :=
  rfl

private theorem pseudoDataInducing_eq_affine [Fintype κ] [DecidableEq κ]
    (K_mm Λ : Matrix κ κ ℝ) (ytilde f_m epstilde : EuclideanSpace ℝ κ) :
    pseudoDataInducing K_mm Λ ytilde f_m epstilde =
      (Matrix.fromCols (1 - K_mm * (K_mm + Λ)⁻¹) (-(K_mm * (K_mm + Λ)⁻¹))).toEuclideanLin
        ((EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := κ) (κ := κ)).symm (f_m, epstilde)) +
        (K_mm * (K_mm + Λ)⁻¹).toEuclideanLin ytilde := by
  let B : Matrix κ κ ℝ := K_mm * (K_mm + Λ)⁻¹
  let L₂ : Matrix κ (κ ⊕ κ) ℝ := Matrix.fromCols (1 - B) (-B)
  let z : EuclideanSpace ℝ (κ ⊕ κ) :=
    (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := κ) (κ := κ)).symm (f_m, epstilde)
  have hL₂z : L₂.toEuclideanLin z =
      (1 - B).toEuclideanLin f_m + (-B).toEuclideanLin epstilde := by
    have hl : (L₂.toEuclideanLin z).ofLp = Matrix.mulVec L₂ z.ofLp := by
      simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) L₂ z
    have h1 : ((1 - B).toEuclideanLin f_m).ofLp = Matrix.mulVec (1 - B) f_m.ofLp := by
      simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) (1 - B) f_m
    have h2 : ((-B).toEuclideanLin epstilde).ofLp = Matrix.mulVec (-B) epstilde.ofLp := by
      simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) (-B) epstilde
    ext i
    change (L₂.toEuclideanLin z).ofLp i = _
    rw [hl, WithLp.ofLp_add, h1, h2]
    simp only [L₂, z, Matrix.fromCols_mulVec, Pi.add_apply]
    rfl
  change f_m + B.toEuclideanLin (ytilde - f_m - epstilde) =
    L₂.toEuclideanLin z + B.toEuclideanLin ytilde
  rw [hL₂z, toEuclideanLin_sub, toEuclideanLin_neg]
  simp only [Matrix.toLpLin_one, LinearMap.id_coe, id_eq, map_sub]
  abel

private theorem pseudoDataCov_identity {κ : Type*} [Fintype κ] [DecidableEq κ]
    {K_mm Λ : Matrix κ κ ℝ} (hKmm : K_mm.PosDef) (hΛ : Λ.PosDef) :
    K_mm * (K_mm + Λ)⁻¹ * Λ = (K_mm⁻¹ + Λ⁻¹)⁻¹ := by
  have hK_unit : IsUnit K_mm.det := (Matrix.isUnit_iff_isUnit_det K_mm).mp hKmm.isUnit
  have hΛ_unit : IsUnit Λ.det := (Matrix.isUnit_iff_isUnit_det Λ).mp hΛ.isUnit
  have hKΛ_unit : IsUnit (K_mm + Λ).det :=
    (Matrix.isUnit_iff_isUnit_det (K_mm + Λ)).mp
      (posDef_add_of_posSemidef_posDef hKmm.posSemidef hΛ).isUnit
  have hmul : (K_mm⁻¹ + Λ⁻¹) * (K_mm * (K_mm + Λ)⁻¹ * Λ) = 1 := by
    calc
      (K_mm⁻¹ + Λ⁻¹) * (K_mm * (K_mm + Λ)⁻¹ * Λ) =
          (K_mm⁻¹ * K_mm) * (K_mm + Λ)⁻¹ * Λ + (Λ⁻¹ * K_mm) * (K_mm + Λ)⁻¹ * Λ := by
        rw [Matrix.add_mul]
        simp only [Matrix.mul_assoc]
      _ = Λ⁻¹ * (Λ + K_mm) * (K_mm + Λ)⁻¹ * Λ := by
        rw [Matrix.nonsing_inv_mul K_mm hK_unit, Matrix.one_mul,
          Matrix.mul_add Λ⁻¹ Λ K_mm, Matrix.nonsing_inv_mul Λ hΛ_unit, Matrix.add_mul,
          Matrix.add_mul, Matrix.one_mul]
      _ = 1 := by
        rw [add_comm Λ K_mm, Matrix.mul_assoc Λ⁻¹ (K_mm + Λ) (K_mm + Λ)⁻¹,
          Matrix.mul_nonsing_inv (K_mm + Λ) hKΛ_unit, Matrix.mul_one,
          Matrix.nonsing_inv_mul Λ hΛ_unit]
  exact (Matrix.inv_eq_right_inv hmul).symm

private theorem hasLaw_pseudoDataPair {Ω κ : Type*} [MeasurableSpace Ω]
    [Fintype κ] [DecidableEq κ] {P : Measure Ω}
    {f_m epstilde : Ω → EuclideanSpace ℝ κ}
    {K_mm : Matrix κ κ ℝ} (hKmm : K_mm.PosDef)
    (hf : HasLaw f_m (multivariateGaussian 0 K_mm) P)
    {σtilde : κ → ℝ} (hσ : ∀ i, 0 < σtilde i)
    (heps : HasLaw epstilde (multivariateGaussian 0 (Matrix.diagonal (fun i ↦ σtilde i ^ 2))) P)
    (hind : IndepFun f_m epstilde P) :
    HasLaw (fun ω ↦
        (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := κ) (κ := κ)).symm (f_m ω, epstilde ω))
      (multivariateGaussian 0
        (Matrix.fromBlocks K_mm 0 0 (Matrix.diagonal (fun i ↦ σtilde i ^ 2)))) P := by
  have hΛ : (Matrix.diagonal (fun i ↦ σtilde i ^ 2)).PosDef :=
    posDef_diagonal_of_pos fun i ↦ sq_pos_of_pos (hσ i)
  convert hasLaw_sumEquivProd_symm_of_indepFun hKmm.posSemidef hΛ.posSemidef hf heps hind using 2
  ext (k | k) <;> rfl

private theorem pseudoDataGain_transpose {κ : Type*} [Fintype κ] [DecidableEq κ]
    {K_mm Λ : Matrix κ κ ℝ} (hKmm : K_mm.PosDef) (hΛ : Λ.PosDef) :
    (K_mm * (K_mm + Λ)⁻¹)ᵀ = (K_mm + Λ)⁻¹ * K_mm := by
  have hK_symm : K_mmᵀ = K_mm := hKmm.isHermitian
  have hΛ_symm : Λᵀ = Λ := hΛ.isHermitian
  rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, Matrix.transpose_add, hK_symm, hΛ_symm]

/-- Although `f_m` and `\tilde{\varepsilon}` generate the pseudo-data inducing variable
`u = pseudoDataInducing K_mm Λ ytilde f_m epstilde`, `u` is uncorrelated with (and hence
independent of) the noisy pseudo-observation `f_m + \tilde{\varepsilon}`. -/
theorem pseudoDataInducing_uncorrelated_sum {Ω : Type*} [MeasurableSpace Ω]
    [Fintype κ] [DecidableEq κ] {P : Measure Ω}
    {f_m epstilde : Ω → EuclideanSpace ℝ κ}
    {K_mm : Matrix κ κ ℝ} (hKmm : K_mm.PosDef)
    (hf : HasLaw f_m (multivariateGaussian 0 K_mm) P)
    {σtilde : κ → ℝ} (hσ : ∀ i, 0 < σtilde i)
    (heps : HasLaw epstilde (multivariateGaussian 0 (Matrix.diagonal (fun i ↦ σtilde i ^ 2))) P)
    (hind : IndepFun f_m epstilde P)
    (ytilde : EuclideanSpace ℝ κ) (i j : κ) :
    cov[fun ω ↦ (f_m ω + epstilde ω) i,
      fun ω ↦ pseudoDataInducing K_mm (Matrix.diagonal (fun k ↦ σtilde k ^ 2))
        ytilde (f_m ω) (epstilde ω) j; P] = 0 := by
  have : IsProbabilityMeasure P := hf.isProbabilityMeasure
  let Λ : Matrix κ κ ℝ := Matrix.diagonal (fun k ↦ σtilde k ^ 2)
  have hΛ : Λ.PosDef := posDef_diagonal_of_pos fun k ↦ sq_pos_of_pos (hσ k)
  have hKΛ_unit : IsUnit (K_mm + Λ).det :=
    (Matrix.isUnit_iff_isUnit_det (K_mm + Λ)).mp
      (posDef_add_of_posSemidef_posDef hKmm.posSemidef hΛ).isUnit
  let Z : Ω → EuclideanSpace ℝ (κ ⊕ κ) := fun ω ↦
    (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := κ) (κ := κ)).symm (f_m ω, epstilde ω)
  let S_Z : Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ := Matrix.fromBlocks K_mm 0 0 Λ
  have hS_Z : S_Z.PosSemidef := posSemidef_fromBlocks_zero hKmm.posSemidef hΛ.posSemidef
  have hZ : HasLaw Z (multivariateGaussian 0 S_Z) P :=
    hasLaw_pseudoDataPair hKmm hf hσ heps hind
  let B : Matrix κ κ ℝ := K_mm * (K_mm + Λ)⁻¹
  let L₁ : Matrix κ (κ ⊕ κ) ℝ := Matrix.fromCols 1 1
  let L₂ : Matrix κ (κ ⊕ κ) ℝ := Matrix.fromCols (1 - B) (-B)
  have hcross : L₁ * S_Z * L₂ᵀ = 0 := by
    calc
      L₁ * S_Z * L₂ᵀ =
          Matrix.fromCols (1 : Matrix κ κ ℝ) 1 * Matrix.fromBlocks K_mm 0 0 Λ *
            (Matrix.fromCols (1 - B) (-B))ᵀ := rfl
      _ = K_mm * (1 - B)ᵀ + Λ * (-B)ᵀ := by
        simp [Matrix.fromCols_mul_fromBlocks, Matrix.transpose_fromCols,
          Matrix.fromCols_mul_fromRows]
      _ = K_mm - (K_mm + Λ) * Bᵀ := by
        rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.mul_sub, Matrix.mul_one,
          Matrix.transpose_neg, Matrix.mul_neg, Matrix.add_mul]
        abel
      _ = 0 := by
        rw [pseudoDataGain_transpose hKmm hΛ, ← Matrix.mul_assoc,
          Matrix.mul_nonsing_inv (K_mm + Λ) hKΛ_unit, Matrix.one_mul, sub_self]
  have hind_lin :
      IndepFun (fun ω ↦ L₁.toEuclideanLin (Z ω)) (fun ω ↦ L₂.toEuclideanLin (Z ω)) P :=
    (TauCeti.Probability.indepFun_matrix_of_hasLaw_multivariateGaussian_iff hS_Z hZ L₁ L₂).mpr
      hcross
  have hL₁_eq : ∀ ω, f_m ω + epstilde ω = L₁.toEuclideanLin (Z ω) := by
    intro ω
    have hl : (L₁.toEuclideanLin (Z ω)).ofLp = Matrix.mulVec L₁ (Z ω).ofLp := by
      simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) L₁ (Z ω)
    ext k
    change (f_m ω + epstilde ω).ofLp k = (L₁.toEuclideanLin (Z ω)).ofLp k
    rw [hl]
    simp [L₁, Z, Matrix.fromCols_mulVec]
  have hL₂_eq :
      ∀ ω, pseudoDataInducing K_mm Λ ytilde (f_m ω) (epstilde ω) =
        L₂.toEuclideanLin (Z ω) + B.toEuclideanLin ytilde :=
    fun ω ↦ pseudoDataInducing_eq_affine K_mm Λ ytilde (f_m ω) (epstilde ω)
  have hind_coord :
      IndepFun (fun ω ↦ (f_m ω + epstilde ω) i)
        (fun ω ↦ pseudoDataInducing K_mm Λ ytilde (f_m ω) (epstilde ω) j) P := by
    simp_rw [hL₁_eq, hL₂_eq]
    exact hind_lin.comp (φ := fun v : EuclideanSpace ℝ κ ↦ v i)
      (ψ := fun v : EuclideanSpace ℝ κ ↦ (v + B.toEuclideanLin ytilde) j)
      (by fun_prop) (by fun_prop)
  have hZ_gauss : HasGaussianLaw Z P := ⟨hZ.aemeasurable, by rw [hZ.map_eq]; infer_instance⟩
  have hmem₁ : MemLp (fun ω ↦ (f_m ω + epstilde ω) i) 2 P := by
    simp_rw [hL₁_eq]
    exact ((hZ_gauss.map_fun L₁.toEuclideanLin.toContinuousLinearMap).map_fun
      (EuclideanSpace.proj i)).memLp_two
  have hmem₂ : MemLp (fun ω ↦ pseudoDataInducing K_mm Λ ytilde (f_m ω) (epstilde ω) j) 2 P := by
    simp_rw [hL₂_eq]
    exact (((hZ_gauss.map_fun L₂.toEuclideanLin.toContinuousLinearMap).map_fun
      (EuclideanSpace.proj j)).memLp_two.add (memLp_const ((B.toEuclideanLin ytilde) j)))
  exact hind_coord.covariance_eq_zero hmem₁ hmem₂

/-- Distributional law of the Gaussian pseudo-data inducing variable
`u = pseudoDataInducing K_mm Λ ytilde f_m epstilde`:
it is multivariate Gaussian with mean `K_{m,m} (K_{m,m} + \Lambda)^{-1} \tilde{y}` and
covariance `K_{m,m} (K_{m,m} + \Lambda)^{-1} \Lambda = (K_{m,m}^{-1} + \Lambda^{-1})^{-1}`. -/
theorem pseudoDataInducing_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    [Fintype κ] [DecidableEq κ] {P : Measure Ω}
    {f_m epstilde : Ω → EuclideanSpace ℝ κ}
    {K_mm : Matrix κ κ ℝ} (hKmm : K_mm.PosDef)
    (hf : HasLaw f_m (multivariateGaussian 0 K_mm) P)
    {σtilde : κ → ℝ} (hσ : ∀ i, 0 < σtilde i)
    (heps : HasLaw epstilde (multivariateGaussian 0 (Matrix.diagonal (fun i ↦ σtilde i ^ 2))) P)
    (hind : IndepFun f_m epstilde P)
    (ytilde : EuclideanSpace ℝ κ) :
    let Λ := Matrix.diagonal (fun i ↦ σtilde i ^ 2)
    HasLaw (fun ω ↦ pseudoDataInducing K_mm Λ ytilde (f_m ω) (epstilde ω))
      (multivariateGaussian ((K_mm * (K_mm + Λ)⁻¹).toEuclideanLin ytilde)
        ((K_mm⁻¹ + Λ⁻¹)⁻¹)) P := by
  dsimp only
  let Λ : Matrix κ κ ℝ := Matrix.diagonal (fun i ↦ σtilde i ^ 2)
  have hΛ : Λ.PosDef := posDef_diagonal_of_pos fun i ↦ sq_pos_of_pos (hσ i)
  have hKΛ_unit : IsUnit (K_mm + Λ).det :=
    (Matrix.isUnit_iff_isUnit_det (K_mm + Λ)).mp
      (posDef_add_of_posSemidef_posDef hKmm.posSemidef hΛ).isUnit
  let Z : Ω → EuclideanSpace ℝ (κ ⊕ κ) := fun ω ↦
    (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := κ) (κ := κ)).symm (f_m ω, epstilde ω)
  let S_Z : Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ := Matrix.fromBlocks K_mm 0 0 Λ
  have hS_Z : S_Z.PosSemidef := posSemidef_fromBlocks_zero hKmm.posSemidef hΛ.posSemidef
  have hZ : HasLaw Z (multivariateGaussian 0 S_Z) P :=
    hasLaw_pseudoDataPair hKmm hf hσ heps hind
  let B : Matrix κ κ ℝ := K_mm * (K_mm + Λ)⁻¹
  let L₂ : Matrix κ (κ ⊕ κ) ℝ := Matrix.fromCols (1 - B) (-B)
  have hBKΛ : B * (K_mm + Λ) = K_mm := by
    dsimp only [B]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul (K_mm + Λ) hKΛ_unit, Matrix.mul_one]
  have hcov : L₂ * S_Z * L₂ᵀ = (K_mm⁻¹ + Λ⁻¹)⁻¹ := by
    calc
      L₂ * S_Z * L₂ᵀ =
          Matrix.fromCols (1 - B) (-B) * Matrix.fromBlocks K_mm 0 0 Λ *
            (Matrix.fromCols (1 - B) (-B))ᵀ := rfl
      _ = (1 - B) * K_mm * (1 - B)ᵀ + (-B) * Λ * (-B)ᵀ := by
        simp [Matrix.fromCols_mul_fromBlocks, Matrix.transpose_fromCols,
          Matrix.fromCols_mul_fromRows]
      _ = K_mm - B * K_mm - K_mm * Bᵀ + B * (K_mm + Λ) * Bᵀ := by
        simp only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mul, Matrix.one_mul,
          Matrix.mul_sub, Matrix.mul_one, Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg,
          neg_neg, Matrix.mul_add, Matrix.add_mul]
        abel
      _ = K_mm - B * K_mm := by rw [hBKΛ, sub_add_cancel]
      _ = K_mm * (K_mm + Λ)⁻¹ * Λ := by
        calc
          K_mm - B * K_mm = K_mm * (1 - (K_mm + Λ)⁻¹ * K_mm) := by
            rw [Matrix.mul_sub, Matrix.mul_one]
            simp [B, Matrix.mul_assoc]
          _ = K_mm * ((K_mm + Λ)⁻¹ * (K_mm + Λ) - (K_mm + Λ)⁻¹ * K_mm) := by
            rw [Matrix.nonsing_inv_mul (K_mm + Λ) hKΛ_unit]
          _ = K_mm * (K_mm + Λ)⁻¹ * Λ := by
            rw [← Matrix.mul_sub, add_sub_cancel_left, Matrix.mul_assoc]
      _ = (K_mm⁻¹ + Λ⁻¹)⁻¹ := pseudoDataCov_identity hKmm hΛ
  have haff : HasLaw (fun z ↦ L₂.toEuclideanLin z + B.toEuclideanLin ytilde)
      (multivariateGaussian (B.toEuclideanLin ytilde) ((K_mm⁻¹ + Λ⁻¹)⁻¹))
      (multivariateGaussian 0 S_Z) := by
    refine ⟨by fun_prop, ?_⟩
    rw [TauCeti.Probability.map_affine_multivariateGaussian 0 hS_Z L₂ (B.toEuclideanLin ytilde),
      hcov]
    simp
  have hcomp :
      (fun ω ↦ pseudoDataInducing K_mm Λ ytilde (f_m ω) (epstilde ω)) =
        (fun z ↦ L₂.toEuclideanLin z + B.toEuclideanLin ytilde) ∘ Z :=
    funext fun ω ↦ pseudoDataInducing_eq_affine K_mm Λ ytilde (f_m ω) (epstilde ω)
  rw [hcomp]
  exact haff.comp hZ

/-- Substituting the Gaussian pseudo-data inducing variable
`u = pseudoDataInducing K_mm Λ ytilde f_m epstilde` into `sparsePathwiseUpdate` simplifies
algebraically to
`f_* + K_{*,m} (K_{m,m} + \Lambda)^{-1} (\tilde{y} - f_m - \tilde{\varepsilon})`. -/
theorem sparsePathwiseUpdate_pseudoDataInducing_eq [Fintype κ] [DecidableEq κ]
    (K_sm : Matrix ι κ ℝ) {K_mm : Matrix κ κ ℝ} (hKmm : K_mm.PosDef)
    (Λ : Matrix κ κ ℝ) (ytilde : EuclideanSpace ℝ κ)
    (f_star : EuclideanSpace ℝ ι) (f_m epstilde : EuclideanSpace ℝ κ) :
    sparsePathwiseUpdate K_sm K_mm
        (pseudoDataInducing K_mm Λ ytilde f_m epstilde) f_star f_m =
      f_star + (K_sm * (K_mm + Λ)⁻¹).toEuclideanLin (ytilde - f_m - epstilde) := by
  classical
  have hKmm_unit : IsUnit K_mm.det := (Matrix.isUnit_iff_isUnit_det K_mm).mp hKmm.isUnit
  simp only [sparsePathwiseUpdate_def, pseudoDataInducing_def, add_sub_cancel_left]
  rw [← toEuclideanLin_mul]
  congr 3
  calc
    K_sm * K_mm⁻¹ * (K_mm * (K_mm + Λ)⁻¹) =
        K_sm * (K_mm⁻¹ * K_mm) * (K_mm + Λ)⁻¹ := by
      simp only [Matrix.mul_assoc]
    _ = K_sm * (K_mm + Λ)⁻¹ := by
      rw [Matrix.nonsing_inv_mul K_mm hKmm_unit, Matrix.mul_one]

private theorem fin1_inv_eq {A B : Matrix (Fin 1) (Fin 1) ℝ} (h : A 0 0 * B 0 0 = 1) :
    A⁻¹ = B := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i
  fin_cases j
  simpa [Matrix.mul_apply] using h

/-- Concrete `1 \times 1` counterexample to the uninverted `\Lambda` covariance formula in the
Gaussian pseudo-data family: for `K_{m,m} = [1]` (positive definite) and
`\tilde{\sigma} = ![2]` (`\Lambda = [4]`), `(K_{m,m}^{-1} + \Lambda)^{-1} = [1 / 5]` whereas
the true Gaussian pseudo-data inducing covariance is
`(K_{m,m}^{-1} + \Lambda^{-1})^{-1} = [4 / 5]`. -/
theorem erratum_eq31_pseudodata_cov_counterexample :
    let K_mm : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
    let σtilde : Fin 1 → ℝ := ![(2 : ℝ)]
    let Λ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal (fun i ↦ σtilde i ^ 2)
    K_mm.PosDef ∧ (∀ i, 0 < σtilde i) ∧
      (K_mm⁻¹ + Λ)⁻¹ = (Matrix.of fun _ _ ↦ (1 / 5 : ℝ)) ∧
      (K_mm⁻¹ + Λ⁻¹)⁻¹ = (Matrix.of fun _ _ ↦ (4 / 5 : ℝ)) ∧
      (K_mm⁻¹ + Λ)⁻¹ ≠ (K_mm⁻¹ + Λ⁻¹)⁻¹ := by
  dsimp only
  let K_mm : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  let σtilde : Fin 1 → ℝ := ![(2 : ℝ)]
  let Λ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal (fun i ↦ σtilde i ^ 2)
  have hK1 : K_mm = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [K_mm]
  have hΛ4 : Λ = Matrix.of fun _ _ ↦ (4 : ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [Λ, σtilde]; norm_num
  have hKinv : K_mm⁻¹ = Matrix.of fun _ _ ↦ (1 : ℝ) := fin1_inv_eq (by simp [K_mm])
  have hΛinv : Λ⁻¹ = Matrix.of fun _ _ ↦ (1 / 4 : ℝ) :=
    fin1_inv_eq (by rw [hΛ4]; simp)
  have hleft : (K_mm⁻¹ + Λ)⁻¹ = Matrix.of fun _ _ ↦ (1 / 5 : ℝ) :=
    fin1_inv_eq (by rw [hKinv, hΛ4]; simp; norm_num)
  have hright : (K_mm⁻¹ + Λ⁻¹)⁻¹ = Matrix.of fun _ _ ↦ (4 / 5 : ℝ) :=
    fin1_inv_eq (by rw [hKinv, hΛinv]; simp; norm_num)
  refine ⟨?_, ?_, hleft, hright, ?_⟩
  · change K_mm.PosDef
    rw [hK1]
    exact Matrix.PosDef.one
  · intro i
    fin_cases i
    simp
  · rw [hleft, hright]
    intro heq
    have h00 := congrFun (congrFun heq 0) 0
    simp at h00
    norm_num at h00

end SparseAndPseudoDataUpdates

end Papers.arxiv_2011_04026
