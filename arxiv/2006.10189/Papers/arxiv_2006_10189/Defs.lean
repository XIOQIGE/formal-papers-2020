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

public import PaperLib.Analysis.PositiveDefinite.MercerSequence
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Moments.Covariance

/-!
# Definitions for Ridge-Based Minimum Description Length Complexity

This module formalizes the core mathematical definitions of Raaz Dwivedi, Chandan Singh, Bin Yu,
and Martin J. Wainwright, *Revisiting minimum description length complexity in overparameterized
models* (`arXiv:2006.10189v4`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2006_10189.shtarkovIntegral`, `Papers.arxiv_2006_10189.nmlDensity`,
  `Papers.arxiv_2006_10189.shtarkovComplexity`, `Papers.arxiv_2006_10189.lnmlIntegral`,
  `Papers.arxiv_2006_10189.lnmlDensity`: general normalized maximum likelihood (NML), Shtarkov
  complexity, and luckiness normalized maximum likelihood (LNML) densities.
- `Papers.arxiv_2006_10189.optimalRedundancy`: optimal Kullback–Leibler redundancy
  `\mathcal{R}_{\mathrm{opt}}(P_\star, \mathcal{Q})` over a family of encoding measures.
- `Papers.arxiv_2006_10189.ridgeObjective`, `Papers.arxiv_2006_10189.ridgeEstimator`:
  generalized `\ell_2`-regularized least-squares objective and closed-form ridge estimator
  `\widehat{\theta}_{\Lambda}(y) = (X^\top X + \Lambda)^{-1} X^\top y`.
- `Papers.arxiv_2006_10189.linearLNMLWeight`, `Papers.arxiv_2006_10189.linearNormConst`,
  `Papers.arxiv_2006_10189.linearLNMLDensity`, `Papers.arxiv_2006_10189.linearLNMLMeasure`,
  `Papers.arxiv_2006_10189.simDiagPosDefSet`, `Papers.arxiv_2006_10189.linearLNMLFamily`,
  `Papers.arxiv_2006_10189.hyperparamCodeLength`, `Papers.arxiv_2006_10189.linearTrueMeasure`,
  `Papers.arxiv_2006_10189.linearOptLambdaVec`, `Papers.arxiv_2006_10189.linearOptLambdaMat`,
  `Papers.arxiv_2006_10189.linearMDLComp`, `Papers.arxiv_2006_10189.fixedDesignMSE`,
  `Papers.arxiv_2006_10189.boundedVarNoiseClass`, `Papers.arxiv_2006_10189.pracLinearMDLObj`,
  `Papers.arxiv_2006_10189.pracLinearMDLComp`,
  `Papers.arxiv_2006_10189.approxOptimalRedundancy`,
  `Papers.arxiv_2006_10189.testMSE`: linear-model LNML codes, `MDL-COMP`, fixed-design in-sample
  MSE, bounded-variance noise distributions, and data-driven `Prac-MDL-COMP`.
- `Papers.arxiv_2006_10189.kernelRidgeRKHSObjective`,
  `Papers.arxiv_2006_10189.kernelRidgeGramObjective`,
  `Papers.arxiv_2006_10189.kernelRidgeCoeff`, `Papers.arxiv_2006_10189.kernelRidgeEstimator`,
  `Papers.arxiv_2006_10189.kernelLNMLWeight`, `Papers.arxiv_2006_10189.kernelNormConst`,
  `Papers.arxiv_2006_10189.kernelLNMLDensity`, `Papers.arxiv_2006_10189.kernelLNMLMeasure`,
  `Papers.arxiv_2006_10189.kernelLNMLFamily`, `Papers.arxiv_2006_10189.kernelSampleEval`,
  `Papers.arxiv_2006_10189.kernelTrueMeasure`, `Papers.arxiv_2006_10189.kernelMDLComp`,
  `Papers.arxiv_2006_10189.pracKernelMDLObj`, `Papers.arxiv_2006_10189.pracKernelMDLComp`,
  `Papers.arxiv_2006_10189.IsMercerEigenExpansion`: kernel ridge regression, kernel LNML codes,
  kernel `MDL-COMP`, Mercer eigenfunction expansion, and kernel `Prac-MDL-COMP`.

## Source correspondence

- `main.tex` (`arXiv:2006.10189v4`):
  - Section 2.3–2.5: Eqs. `(1)`–`(2)`, `(4)`, `(7)` (NML, Shtarkov complexity, LNML, optimal
    redundancy).
  - Section 3.1: Eqs. `(8)`–`(20)` (linear and kernel ridge estimators, LNML densities and
    families, hyperparameter codelength).
  - Section 3.2: Eqs. `(21)`–`(25)` (linear and kernel generative models, Mercer expansion,
    linear and kernel `MDL-COMP`).
  - Section 4.1 & 5.1: Eqs. `(29)`, `(33)`–`(34)`, `(37)`–`(38)` (in-sample MSE, test MSE,
    practical `Prac-MDL-COMP`, plug-in redundancy).
  - Appendix A.4: Eq. `(44)` (bounded-variance noise family).

## Formalization notes

See `Papers/arxiv_2006_10189/README.md` (`## Formalization Notes`) for notes on normalization
factors between Eq. `(22b)` and Theorem 1 Eq. `(28b)`. Here `optimalRedundancy` formalizes the
unnormalized minimum KL divergence `(7)` / `(22b)`, while `linearRedundancyPerSample` records
the `1 / n`-normalized per-sample redundancy matching `(28b)`.
-/

public section

namespace Papers.arxiv_2006_10189

open InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace

/-! ### 1. General NML, LNML, and Optimal Redundancy -/

section GeneralMDL

variable {𝒴 Θ : Type*} [MeasurableSpace 𝒴]

/-- Shtarkov normalizing integral
`\int_{\mathcal{Y}} \sup_{\theta \in \Theta} p(y; \theta)\, d\mu(y)`
for a parametric density family `p` with respect to a base measure `\mu`. -/
noncomputable def shtarkovIntegral (μ : Measure 𝒴) (p : 𝒴 → Θ → ℝ) : ℝ :=
  ∫ z, sSup (Set.range (p z)) ∂μ

theorem shtarkovIntegral_def (μ : Measure 𝒴) (p : 𝒴 → Θ → ℝ) :
    shtarkovIntegral μ p = ∫ z, sSup (Set.range (p z)) ∂μ := by rfl

/-- Normalized maximum likelihood (NML) density
`q_{\mathrm{NML}}(y) = (\sup_\theta p(y; \theta)) / \int \sup_{\theta'} p(z; \theta')\, d\mu(z)`. -/
noncomputable def nmlDensity (μ : Measure 𝒴) (p : 𝒴 → Θ → ℝ) (y : 𝒴) : ℝ :=
  sSup (Set.range (p y)) / shtarkovIntegral μ p

theorem nmlDensity_def (μ : Measure 𝒴) (p : 𝒴 → Θ → ℝ) :
    nmlDensity μ p = fun y ↦ sSup (Set.range (p y)) / shtarkovIntegral μ p := by rfl

@[simp, grind =]
theorem nmlDensity_apply (μ : Measure 𝒴) (p : 𝒴 → Θ → ℝ) (y : 𝒴) :
    nmlDensity μ p y = sSup (Set.range (p y)) / shtarkovIntegral μ p := by rfl

/-- Shtarkov (NML) complexity `\log \int_{\mathcal{Y}} \sup_{\theta'} p(z; \theta')\, d\mu(z)`. -/
noncomputable def shtarkovComplexity (μ : Measure 𝒴) (p : 𝒴 → Θ → ℝ) : ℝ :=
  Real.log (shtarkovIntegral μ p)

theorem shtarkovComplexity_def (μ : Measure 𝒴) (p : 𝒴 → Θ → ℝ) :
    shtarkovComplexity μ p = Real.log (shtarkovIntegral μ p) := by rfl

/-- Luckiness normalizing integral
`\int_{\mathcal{Y}} \sup_{\theta \in \Theta} (p(z; \theta) p_{\mathrm{luck}}(\theta))\, d\mu(z)`. -/
noncomputable def lnmlIntegral (μ : Measure 𝒴) (p : 𝒴 → Θ → ℝ) (pLuck : Θ → ℝ) : ℝ :=
  ∫ z, sSup (Set.range (fun θ ↦ p z θ * pLuck θ)) ∂μ

theorem lnmlIntegral_def (μ : Measure 𝒴) (p : 𝒴 → Θ → ℝ) (pLuck : Θ → ℝ) :
    lnmlIntegral μ p pLuck = ∫ z, sSup (Set.range (fun θ ↦ p z θ * pLuck θ)) ∂μ := by rfl

/-- Luckiness normalized maximum likelihood (LNML) density
`q_{\mathrm{LNML}}(y) = \sup_\theta (p(y; \theta) p_{\mathrm{luck}}(\theta)) / Z`. -/
noncomputable def lnmlDensity (μ : Measure 𝒴) (p : 𝒴 → Θ → ℝ) (pLuck : Θ → ℝ) (y : 𝒴) : ℝ :=
  sSup (Set.range (fun θ ↦ p y θ * pLuck θ)) / lnmlIntegral μ p pLuck

theorem lnmlDensity_def (μ : Measure 𝒴) (p : 𝒴 → Θ → ℝ) (pLuck : Θ → ℝ) :
    lnmlDensity μ p pLuck =
      fun y ↦ sSup (Set.range (fun θ ↦ p y θ * pLuck θ)) / lnmlIntegral μ p pLuck := by rfl

@[simp, grind =]
theorem lnmlDensity_apply (μ : Measure 𝒴) (p : 𝒴 → Θ → ℝ) (pLuck : Θ → ℝ) (y : 𝒴) :
    lnmlDensity μ p pLuck y =
      sSup (Set.range (fun θ ↦ p y θ * pLuck θ)) / lnmlIntegral μ p pLuck := by rfl

/-- Optimal redundancy `\mathcal{R}_{\mathrm{opt}}(P_\star, \mathcal{Q}) =
\inf_{Q \in \mathcal{Q}} D_{\mathrm{KL}}(P_\star \Vert Q)` valued in `\mathbb{R}_{\ge 0 \infty}`,
avoiding totalized truncation when KL divergences may be infinite. -/
noncomputable def optimalRedundancyENNReal (Pstar : Measure 𝒴) (𝒬 : Set (Measure 𝒴)) : ℝ≥0∞ :=
  ⨅ Q ∈ 𝒬, klDiv Pstar Q

theorem optimalRedundancyENNReal_def (Pstar : Measure 𝒴) (𝒬 : Set (Measure 𝒴)) :
    optimalRedundancyENNReal Pstar 𝒬 = ⨅ Q ∈ 𝒬, klDiv Pstar Q := by rfl

/-- Real-valued optimal redundancy
`(\inf_{Q \in \mathcal{Q}} D_{\mathrm{KL}}(P_\star \Vert Q)).toReal`. -/
noncomputable def optimalRedundancy (Pstar : Measure 𝒴) (𝒬 : Set (Measure 𝒴)) : ℝ :=
  (optimalRedundancyENNReal Pstar 𝒬).toReal

theorem optimalRedundancy_def (Pstar : Measure 𝒴) (𝒬 : Set (Measure 𝒴)) :
    optimalRedundancy Pstar 𝒬 = (⨅ Q ∈ 𝒬, klDiv Pstar Q).toReal := by rfl

end GeneralMDL

/-! ### 2. Generalized Linear Ridge Regression & Ridge-LNML Codes -/

section LinearRidgeMDL

variable {n d : ℕ}

/-- Generalized `\ell_2`-regularized least-squares objective
`\frac{1}{2} \Vert y - X \theta \Vert_2^2 + \frac{1}{2} \theta^\top \Lambda \theta` on
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def ridgeObjective (X : Matrix (Fin n) (Fin d) ℝ) (Λ : Matrix (Fin d) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  2⁻¹ * ‖y - X.toEuclideanLin θ‖ ^ 2 + 2⁻¹ * ⟪θ, Λ.toEuclideanLin θ⟫

theorem ridgeObjective_def (X : Matrix (Fin n) (Fin d) ℝ) (Λ : Matrix (Fin d) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    ridgeObjective X Λ y =
      fun θ ↦ 2⁻¹ * ‖y - X.toEuclideanLin θ‖ ^ 2 + 2⁻¹ * ⟪θ, Λ.toEuclideanLin θ⟫ := by rfl

@[simp, grind =]
theorem ridgeObjective_apply (X : Matrix (Fin n) (Fin d) ℝ) (Λ : Matrix (Fin d) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin d)) :
    ridgeObjective X Λ y θ =
      2⁻¹ * ‖y - X.toEuclideanLin θ‖ ^ 2 + 2⁻¹ * ⟪θ, Λ.toEuclideanLin θ⟫ := by rfl

/-- Closed-form generalized ridge estimator
`\widehat{\theta}_{\Lambda}(y) = (X^\top X + \Lambda)^{-1} X^\top y`. -/
noncomputable def ridgeEstimator (X : Matrix (Fin n) (Fin d) ℝ) (Λ : Matrix (Fin d) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin d) :=
  ((Xᵀ * X + Λ)⁻¹ * Xᵀ).toEuclideanLin y

theorem ridgeEstimator_def (X : Matrix (Fin n) (Fin d) ℝ) (Λ : Matrix (Fin d) (Fin d) ℝ) :
    ridgeEstimator X Λ = fun y ↦ ((Xᵀ * X + Λ)⁻¹ * Xᵀ).toEuclideanLin y := by rfl

@[simp, grind =]
theorem ridgeEstimator_apply (X : Matrix (Fin n) (Fin d) ℝ) (Λ : Matrix (Fin d) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    ridgeEstimator X Λ y = ((Xᵀ * X + Λ)⁻¹ * Xᵀ).toEuclideanLin y := by rfl

/-- Gaussian linear data-fit density
`(2 \pi \sigma^2)^{-n/2} \exp(-\Vert y - X \theta\Vert_2^2 / (2 \sigma^2))`. -/
noncomputable def linearDataFitDensity (X : Matrix (Fin n) (Fin d) ℝ) (σSq : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (2 * π * σSq) ^ (-(n : ℝ) / 2) * Real.exp (-‖y - X.toEuclideanLin θ‖ ^ 2 / (2 * σSq))

theorem linearDataFitDensity_def (X : Matrix (Fin n) (Fin d) ℝ) (σSq : ℝ) :
    linearDataFitDensity X σSq = fun y θ ↦
      (2 * π * σSq) ^ (-(n : ℝ) / 2) * Real.exp (-‖y - X.toEuclideanLin θ‖ ^ 2 / (2 * σSq)) := by
  rfl

@[simp, grind =]
theorem linearDataFitDensity_apply (X : Matrix (Fin n) (Fin d) ℝ) (σSq : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin d)) :
    linearDataFitDensity X σSq y θ =
      (2 * π * σSq) ^ (-(n : ℝ) / 2) * Real.exp (-‖y - X.toEuclideanLin θ‖ ^ 2 / (2 * σSq)) := by
  rfl

/-- Ridge luckiness factor
`p_{\mathrm{luck}}(\theta) = \exp(-\theta^\top \Lambda \theta / (2 \sigma^2))`. -/
noncomputable def linearLuckiness (Λ : Matrix (Fin d) (Fin d) ℝ) (σSq : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-⟪θ, Λ.toEuclideanLin θ⟫ / (2 * σSq))

theorem linearLuckiness_def (Λ : Matrix (Fin d) (Fin d) ℝ) (σSq : ℝ) :
    linearLuckiness Λ σSq = fun θ ↦ Real.exp (-⟪θ, Λ.toEuclideanLin θ⟫ / (2 * σSq)) := by rfl

@[simp, grind =]
theorem linearLuckiness_apply (Λ : Matrix (Fin d) (Fin d) ℝ) (σSq : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    linearLuckiness Λ σSq θ = Real.exp (-⟪θ, Λ.toEuclideanLin θ⟫ / (2 * σSq)) := by rfl

/-- Penalized Gaussian likelihood weight `g(y; X, \Lambda, \theta)` combining the Gaussian linear
data-fit density and ridge luckiness factor. -/
noncomputable def linearLNMLWeight (X : Matrix (Fin n) (Fin d) ℝ) (Λ : Matrix (Fin d) (Fin d) ℝ)
    (σSq : ℝ) (y : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  linearDataFitDensity X σSq y θ * linearLuckiness Λ σSq θ

theorem linearLNMLWeight_def (X : Matrix (Fin n) (Fin d) ℝ) (Λ : Matrix (Fin d) (Fin d) ℝ)
    (σSq : ℝ) :
    linearLNMLWeight X Λ σSq =
      fun y θ ↦ linearDataFitDensity X σSq y θ * linearLuckiness Λ σSq θ := by rfl

@[simp, grind =]
theorem linearLNMLWeight_apply (X : Matrix (Fin n) (Fin d) ℝ) (Λ : Matrix (Fin d) (Fin d) ℝ)
    (σSq : ℝ) (y : EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin d)) :
    linearLNMLWeight X Λ σSq y θ =
      linearDataFitDensity X σSq y θ * linearLuckiness Λ σSq θ := by rfl

/-- Normalizing constant
`C_{\Lambda} = \int_{\mathbb{R}^n} g(z; X, \Lambda, \widehat{\theta}_\Lambda(z))\, dz`. -/
noncomputable def linearNormConst (X : Matrix (Fin n) (Fin d) ℝ) (Λ : Matrix (Fin d) (Fin d) ℝ)
    (σSq : ℝ) : ℝ :=
  ∫ z : EuclideanSpace ℝ (Fin n), linearLNMLWeight X Λ σSq z (ridgeEstimator X Λ z)

theorem linearNormConst_def (X : Matrix (Fin n) (Fin d) ℝ) (Λ : Matrix (Fin d) (Fin d) ℝ)
    (σSq : ℝ) :
    linearNormConst X Λ σSq =
      ∫ z : EuclideanSpace ℝ (Fin n), linearLNMLWeight X Λ σSq z (ridgeEstimator X Λ z) := by rfl

/-- Ridge-induced LNML density
`q_{\Lambda}(y) = g(y; X, \Lambda, \widehat{\theta}_\Lambda(y)) / C_{\Lambda}`. -/
noncomputable def linearLNMLDensity (X : Matrix (Fin n) (Fin d) ℝ) (Λ : Matrix (Fin d) (Fin d) ℝ)
    (σSq : ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  linearLNMLWeight X Λ σSq y (ridgeEstimator X Λ y) / linearNormConst X Λ σSq

theorem linearLNMLDensity_def (X : Matrix (Fin n) (Fin d) ℝ) (Λ : Matrix (Fin d) (Fin d) ℝ)
    (σSq : ℝ) :
    linearLNMLDensity X Λ σSq =
      fun y ↦ linearLNMLWeight X Λ σSq y (ridgeEstimator X Λ y) / linearNormConst X Λ σSq := by rfl

@[simp, grind =]
theorem linearLNMLDensity_apply (X : Matrix (Fin n) (Fin d) ℝ) (Λ : Matrix (Fin d) (Fin d) ℝ)
    (σSq : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    linearLNMLDensity X Λ σSq y =
      linearLNMLWeight X Λ σSq y (ridgeEstimator X Λ y) / linearNormConst X Λ σSq := by rfl

/-- Ridge-induced LNML Borel measure `\mathbb{Q}_{\Lambda}` on `EuclideanSpace ℝ (Fin n)` with
Lebesgue density `q_{\Lambda}`. -/
noncomputable def linearLNMLMeasure (X : Matrix (Fin n) (Fin d) ℝ) (Λ : Matrix (Fin d) (Fin d) ℝ)
    (σSq : ℝ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  volume.withDensity (fun y ↦ ENNReal.ofReal (linearLNMLDensity X Λ σSq y))

theorem linearLNMLMeasure_def (X : Matrix (Fin n) (Fin d) ℝ) (Λ : Matrix (Fin d) (Fin d) ℝ)
    (σSq : ℝ) :
    linearLNMLMeasure X Λ σSq =
      volume.withDensity (fun y ↦ ENNReal.ofReal (linearLNMLDensity X Λ σSq y)) := by rfl

/-- Regularization matrix `U \mathrm{diag}(\lambda) U^\top` in a given `d \times d` eigenbasis
`U`. -/
noncomputable def diagConjMatrix (U : Matrix (Fin d) (Fin d) ℝ) (lam : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  U * Matrix.diagonal lam * Uᵀ

theorem diagConjMatrix_def (U : Matrix (Fin d) (Fin d) ℝ) (lam : Fin d → ℝ) :
    diagConjMatrix U lam = U * Matrix.diagonal lam * Uᵀ := by rfl

/-- Positive-definite regularization class
`\mathcal{M}_+(U) = \{U \mathrm{diag}(\lambda_1, \dots, \lambda_d) U^\top \mid \lambda_j > 0\}`
guaranteeing invertibility of `\Lambda` and finiteness of `C_\Lambda`. -/
def simDiagPosDefSet (U : Matrix (Fin d) (Fin d) ℝ) : Set (Matrix (Fin d) (Fin d) ℝ) :=
  {Λ | ∃ lam : Fin d → ℝ, (∀ j, 0 < lam j) ∧ Λ = diagConjMatrix U lam}

@[simp, grind =]
theorem mem_simDiagPosDefSet_iff (U : Matrix (Fin d) (Fin d) ℝ) (Λ : Matrix (Fin d) (Fin d) ℝ) :
    Λ ∈ simDiagPosDefSet U ↔ ∃ lam : Fin d → ℝ, (∀ j, 0 < lam j) ∧ Λ = diagConjMatrix U lam := by
  rfl

/-- Nonnegative closure regularization class
`\mathcal{M}(U) = \{U \mathrm{diag}(\lambda_1, \dots, \lambda_d) U^\top \mid \lambda_j \ge 0\}`. -/
def simDiagNonnegSet (U : Matrix (Fin d) (Fin d) ℝ) : Set (Matrix (Fin d) (Fin d) ℝ) :=
  {Λ | ∃ lam : Fin d → ℝ, (∀ j, 0 ≤ lam j) ∧ Λ = diagConjMatrix U lam}

@[simp, grind =]
theorem mem_simDiagNonnegSet_iff (U : Matrix (Fin d) (Fin d) ℝ) (Λ : Matrix (Fin d) (Fin d) ℝ) :
    Λ ∈ simDiagNonnegSet U ↔ ∃ lam : Fin d → ℝ, (∀ j, 0 ≤ lam j) ∧ Λ = diagConjMatrix U lam := by
  rfl

/-- Family of ridge-based LNML distributions
`\mathcal{Q}_{\mathrm{Ridge}}^X(U) = \{\mathbb{Q}_\Lambda \mid \Lambda \in \mathcal{M}_+(U)\}`. -/
noncomputable def linearLNMLFamily (X : Matrix (Fin n) (Fin d) ℝ) (U : Matrix (Fin d) (Fin d) ℝ)
    (σSq : ℝ) : Set (Measure (EuclideanSpace ℝ (Fin n))) :=
  (fun Λ ↦ linearLNMLMeasure X Λ σSq) '' simDiagPosDefSet U

theorem linearLNMLFamily_def (X : Matrix (Fin n) (Fin d) ℝ) (U : Matrix (Fin d) (Fin d) ℝ)
    (σSq : ℝ) :
    linearLNMLFamily X U σSq = (fun Λ ↦ linearLNMLMeasure X Λ σSq) '' simDiagPosDefSet U := by
  rfl

@[simp, grind =]
theorem mem_linearLNMLFamily_iff (X : Matrix (Fin n) (Fin d) ℝ) (U : Matrix (Fin d) (Fin d) ℝ)
    (σSq : ℝ) (Q : Measure (EuclideanSpace ℝ (Fin n))) :
    Q ∈ linearLNMLFamily X U σSq ↔
      ∃ Λ ∈ simDiagPosDefSet U, linearLNMLMeasure X Λ σSq = Q := by rfl

/-- Two-stage quantization hyperparameter codelength
`\mathcal{L}(\lambda) = \frac{1}{2} \sum_{i \in S : \lambda_i > 0} \log \lambda_i` over active
coordinates `S \subseteq \mathrm{Fin}\, d`. -/
noncomputable def hyperparamCodeLengthOn (S : Finset (Fin d)) (lam : Fin d → ℝ) : ℝ :=
  2⁻¹ * ∑ i ∈ S, if 0 < lam i then Real.log (lam i) else 0

theorem hyperparamCodeLengthOn_def (S : Finset (Fin d)) (lam : Fin d → ℝ) :
    hyperparamCodeLengthOn S lam =
      2⁻¹ * ∑ i ∈ S, if 0 < lam i then Real.log (lam i) else 0 := by rfl

/-- Unrestricted hyperparameter codelength
`\mathcal{L}(\lambda) = \frac{1}{2} \sum_{\lambda_i > 0} \log \lambda_i` over `Fin d`. -/
noncomputable def hyperparamCodeLength (lam : Fin d → ℝ) : ℝ :=
  hyperparamCodeLengthOn Finset.univ lam

theorem hyperparamCodeLength_def (lam : Fin d → ℝ) :
    hyperparamCodeLength lam =
      2⁻¹ * ∑ i : Fin d, if 0 < lam i then Real.log (lam i) else 0 := by rfl

/-- True Gaussian linear generative model
`\mathbb{P}_{\theta_\star} = \mathcal{N}(X \theta_\star, \sigma^2 I_n)`. -/
noncomputable def linearTrueMeasure (X : Matrix (Fin n) (Fin d) ℝ)
    (θstar : EuclideanSpace ℝ (Fin d)) (σSq : ℝ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  multivariateGaussian (X.toEuclideanLin θstar) (σSq • (1 : Matrix (Fin n) (Fin n) ℝ))

theorem linearTrueMeasure_def (X : Matrix (Fin n) (Fin d) ℝ)
    (θstar : EuclideanSpace ℝ (Fin d)) (σSq : ℝ) :
    linearTrueMeasure X θstar σSq =
      multivariateGaussian (X.toEuclideanLin θstar)
        (σSq • (1 : Matrix (Fin n) (Fin n) ℝ)) := by rfl

/-- Per-sample optimal redundancy
`(1 / n) \inf_{\Lambda \in \mathcal{M}_+(U)} D_{\mathrm{KL}}(\mathbb{P}_{\theta_\star} \Vert
\mathbb{Q}_\Lambda)`. -/
noncomputable def linearRedundancyPerSample (X : Matrix (Fin n) (Fin d) ℝ)
    (U : Matrix (Fin d) (Fin d) ℝ) (θstar : EuclideanSpace ℝ (Fin d)) (σSq : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * optimalRedundancy (linearTrueMeasure X θstar σSq) (linearLNMLFamily X U σSq)

theorem linearRedundancyPerSample_def (X : Matrix (Fin n) (Fin d) ℝ)
    (U : Matrix (Fin d) (Fin d) ℝ) (θstar : EuclideanSpace ℝ (Fin d)) (σSq : ℝ) :
    linearRedundancyPerSample X U θstar σSq =
      (n : ℝ)⁻¹ * optimalRedundancy (linearTrueMeasure X θstar σSq) (linearLNMLFamily X U σSq) := by
  rfl

/-- Rotated parameter vector `w = U^\top \theta_\star` in the eigenbasis `U` of `X^\top X`. -/
noncomputable def rotatedParam (U : Matrix (Fin d) (Fin d) ℝ)
    (θstar : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  Uᵀ.toEuclideanLin θstar

theorem rotatedParam_def (U : Matrix (Fin d) (Fin d) ℝ) :
    rotatedParam U = fun θstar ↦ Uᵀ.toEuclideanLin θstar := by rfl

@[simp, grind =]
theorem rotatedParam_apply (U : Matrix (Fin d) (Fin d) ℝ)
    (θstar : EuclideanSpace ℝ (Fin d)) :
    rotatedParam U θstar = Uᵀ.toEuclideanLin θstar := by rfl

/-- Oracle optimal hyperparameter vector `\lambda_i^{\mathrm{opt}} = \sigma^2 / w_i^2` on active
directions `S`. -/
noncomputable def linearOptLambdaVecOn (S : Finset (Fin d)) (U : Matrix (Fin d) (Fin d) ℝ)
    (θstar : EuclideanSpace ℝ (Fin d)) (σSq : ℝ) (i : Fin d) : ℝ :=
  if i ∈ S then σSq / (rotatedParam U θstar i) ^ 2 else 0

theorem linearOptLambdaVecOn_def (S : Finset (Fin d)) (U : Matrix (Fin d) (Fin d) ℝ)
    (θstar : EuclideanSpace ℝ (Fin d)) (σSq : ℝ) :
    linearOptLambdaVecOn S U θstar σSq =
      fun i ↦ if i ∈ S then σSq / (rotatedParam U θstar i) ^ 2 else 0 := by rfl

@[simp, grind =]
theorem linearOptLambdaVecOn_apply (S : Finset (Fin d)) (U : Matrix (Fin d) (Fin d) ℝ)
    (θstar : EuclideanSpace ℝ (Fin d)) (σSq : ℝ) (i : Fin d) :
    linearOptLambdaVecOn S U θstar σSq i =
      if i ∈ S then σSq / (rotatedParam U θstar i) ^ 2 else 0 := by rfl

/-- Unrestricted oracle optimal hyperparameter vector
`\lambda_i^{\mathrm{opt}} = \sigma^2 / w_i^2`. -/
noncomputable def linearOptLambdaVec (U : Matrix (Fin d) (Fin d) ℝ)
    (θstar : EuclideanSpace ℝ (Fin d)) (σSq : ℝ) (i : Fin d) : ℝ :=
  σSq / (rotatedParam U θstar i) ^ 2

theorem linearOptLambdaVec_def (U : Matrix (Fin d) (Fin d) ℝ)
    (θstar : EuclideanSpace ℝ (Fin d)) (σSq : ℝ) :
    linearOptLambdaVec U θstar σSq = fun i ↦ σSq / (rotatedParam U θstar i) ^ 2 := by rfl

@[simp, grind =]
theorem linearOptLambdaVec_apply (U : Matrix (Fin d) (Fin d) ℝ)
    (θstar : EuclideanSpace ℝ (Fin d)) (σSq : ℝ) (i : Fin d) :
    linearOptLambdaVec U θstar σSq i = σSq / (rotatedParam U θstar i) ^ 2 := by rfl

/-- Oracle optimal regularization matrix
`\Lambda_{\mathrm{opt}} = U \mathrm{diag}(\lambda^{\mathrm{opt}}) U^\top`. -/
noncomputable def linearOptLambdaMat (U : Matrix (Fin d) (Fin d) ℝ)
    (θstar : EuclideanSpace ℝ (Fin d)) (σSq : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  diagConjMatrix U (linearOptLambdaVec U θstar σSq)

theorem linearOptLambdaMat_def (U : Matrix (Fin d) (Fin d) ℝ)
    (θstar : EuclideanSpace ℝ (Fin d)) (σSq : ℝ) :
    linearOptLambdaMat U θstar σSq = diagConjMatrix U (linearOptLambdaVec U θstar σSq) := by rfl

/-- Linear-model MDL complexity
`\frac{1}{n}(\mathcal{R}_{\mathrm{opt}}(\mathbb{P}_{\theta_\star}, \mathcal{Q}_{\mathrm{Ridge}}^X) +
\mathcal{L}(\Lambda_{\mathrm{opt}}))` defined over active singular-value coordinates `S`. -/
noncomputable def linearMDLComp (S : Finset (Fin d)) (X : Matrix (Fin n) (Fin d) ℝ)
    (U : Matrix (Fin d) (Fin d) ℝ) (θstar : EuclideanSpace ℝ (Fin d)) (σSq : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * (optimalRedundancy (linearTrueMeasure X θstar σSq) (linearLNMLFamily X U σSq) +
    hyperparamCodeLengthOn S (linearOptLambdaVec U θstar σSq))

theorem linearMDLComp_def (S : Finset (Fin d)) (X : Matrix (Fin n) (Fin d) ℝ)
    (U : Matrix (Fin d) (Fin d) ℝ) (θstar : EuclideanSpace ℝ (Fin d)) (σSq : ℝ) :
    linearMDLComp S X U θstar σSq =
      (n : ℝ)⁻¹ * (optimalRedundancy (linearTrueMeasure X θstar σSq) (linearLNMLFamily X U σSq) +
        hyperparamCodeLengthOn S (linearOptLambdaVec U θstar σSq)) := by rfl

/-- Fixed-design prediction mean-squared error
`\frac{1}{n} \Vert X \widehat{\theta} - X \theta_\star \Vert_2^2`. -/
noncomputable def fixedDesignMSE (X : Matrix (Fin n) (Fin d) ℝ)
    (θhat θstar : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (n : ℝ)⁻¹ * ‖X.toEuclideanLin θhat - X.toEuclideanLin θstar‖ ^ 2

theorem fixedDesignMSE_def (X : Matrix (Fin n) (Fin d) ℝ) :
    fixedDesignMSE X =
      fun θhat θstar ↦ (n : ℝ)⁻¹ * ‖X.toEuclideanLin θhat - X.toEuclideanLin θstar‖ ^ 2 := by rfl

@[simp, grind =]
theorem fixedDesignMSE_apply (X : Matrix (Fin n) (Fin d) ℝ)
    (θhat θstar : EuclideanSpace ℝ (Fin d)) :
    fixedDesignMSE X θhat θstar =
      (n : ℝ)⁻¹ * ‖X.toEuclideanLin θhat - X.toEuclideanLin θstar‖ ^ 2 := by rfl

/-- Expected fixed-design in-sample MSE of `\widehat{\theta}_\Lambda` under
`y \sim \mathcal{N}(X \theta_\star, \sigma^2 I_n)`. -/
noncomputable def expectedRidgeFixedDesignMSE (X : Matrix (Fin n) (Fin d) ℝ)
    (Λ : Matrix (Fin d) (Fin d) ℝ) (θstar : EuclideanSpace ℝ (Fin d)) (σSq : ℝ) : ℝ :=
  ∫ y, fixedDesignMSE X (ridgeEstimator X Λ y) θstar ∂(linearTrueMeasure X θstar σSq)

theorem expectedRidgeFixedDesignMSE_def (X : Matrix (Fin n) (Fin d) ℝ)
    (Λ : Matrix (Fin d) (Fin d) ℝ) (θstar : EuclideanSpace ℝ (Fin d)) (σSq : ℝ) :
    expectedRidgeFixedDesignMSE X Λ θstar σSq =
      ∫ y, fixedDesignMSE X (ridgeEstimator X Λ y) θstar ∂(linearTrueMeasure X θstar σSq) := by
  rfl

/-- Class `\mathcal{P}_{\mathrm{bndvar}}(\sigma^2)` of probability distributions `P` on
`EuclideanSpace ℝ (Fin n)` with finite second moment, zero mean, and covariance matrix
`\mathrm{Cov}(P) \preceq \sigma^2 I_n` in Loewner order. -/
def boundedVarNoiseClass (n : ℕ) (σSq : ℝ) : Set (Measure (EuclideanSpace ℝ (Fin n))) :=
  {P | IsProbabilityMeasure P ∧ MemLp id 2 P ∧ (∫ ξ, ξ ∂P = 0) ∧
    TauCeti.covMatrix P ≤ σSq • (1 : Matrix (Fin n) (Fin n) ℝ)}

@[simp, grind =]
theorem mem_boundedVarNoiseClass_iff {n : ℕ} {σSq : ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin n))} :
    P ∈ boundedVarNoiseClass n σSq ↔
      IsProbabilityMeasure P ∧ MemLp id 2 P ∧ (∫ ξ, ξ ∂P = 0) ∧
        TauCeti.covMatrix P ≤ σSq • (1 : Matrix (Fin n) (Fin n) ℝ) := by rfl

/-- Expected ridge-LNML codelength
`\mathbb{E}_{\xi \sim P}[\log(1 / q_\Lambda(X \theta_\star + \xi))]` under an arbitrary noise
distribution `P`. -/
noncomputable def expectedLinearCodeLength (X : Matrix (Fin n) (Fin d) ℝ)
    (Λ : Matrix (Fin d) (Fin d) ℝ) (θstar : EuclideanSpace ℝ (Fin d)) (σSq : ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin n))) : ℝ :=
  ∫ ξ, Real.log (1 / linearLNMLDensity X Λ σSq (X.toEuclideanLin θstar + ξ)) ∂P

theorem expectedLinearCodeLength_def (X : Matrix (Fin n) (Fin d) ℝ)
    (Λ : Matrix (Fin d) (Fin d) ℝ) (θstar : EuclideanSpace ℝ (Fin d)) (σSq : ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin n))) :
    expectedLinearCodeLength X Λ θstar σSq P =
      ∫ ξ, Real.log (1 / linearLNMLDensity X Λ σSq (X.toEuclideanLin θstar + ξ)) ∂P := by rfl

/-- Data-driven `Prac-MDL-COMP` objective for scalar regularization `\lambda > 0`. -/
noncomputable def pracLinearMDLObj (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (σSq lam : ℝ) : ℝ :=
  let θhat := ridgeEstimator X (lam • (1 : Matrix (Fin d) (Fin d) ℝ)) y
  let hXX : (Xᵀ * X).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self X
  (n : ℝ)⁻¹ * (‖X.toEuclideanLin θhat - y‖ ^ 2 / (2 * σSq) + lam * ‖θhat‖ ^ 2 / (2 * σSq) +
    2⁻¹ * ∑ i : Fin d,
      if 0 < hXX.eigenvalues i then Real.log (1 + hXX.eigenvalues i / lam) else 0)

theorem pracLinearMDLObj_def (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (σSq lam : ℝ) :
    pracLinearMDLObj X y σSq lam =
      let θhat := ridgeEstimator X (lam • (1 : Matrix (Fin d) (Fin d) ℝ)) y
      let hXX : (Xᵀ * X).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self X
      (n : ℝ)⁻¹ * (‖X.toEuclideanLin θhat - y‖ ^ 2 / (2 * σSq) + lam * ‖θhat‖ ^ 2 / (2 * σSq) +
        2⁻¹ * ∑ i : Fin d,
          if 0 < hXX.eigenvalues i then Real.log (1 + hXX.eigenvalues i / lam) else 0) := by rfl

/-- Data-driven practical MDL complexity `\mathrm{Prac\text{-}MDL\text{-}COMP}` over
`\lambda > 0`. -/
noncomputable def pracLinearMDLComp (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (σSq : ℝ) : ℝ :=
  sInf (pracLinearMDLObj X y σSq '' Set.Ioi 0)

theorem pracLinearMDLComp_def (X : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (σSq : ℝ) :
    pracLinearMDLComp X y σSq = sInf (pracLinearMDLObj X y σSq '' Set.Ioi 0) := by rfl

/-- Data-driven approximate optimal redundancy `\widehat{\mathcal{R}}_{\mathrm{opt}}(\lambda)`. -/
noncomputable def approxOptimalRedundancy (X : Matrix (Fin n) (Fin d) ℝ) (lamOpt : ℝ) : ℝ :=
  let hXX : (Xᵀ * X).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self X
  (2 * (n : ℝ))⁻¹ * ∑ i : Fin d,
    if 0 < hXX.eigenvalues i then Real.log (1 + hXX.eigenvalues i / lamOpt) else 0

theorem approxOptimalRedundancy_def (X : Matrix (Fin n) (Fin d) ℝ) (lamOpt : ℝ) :
    approxOptimalRedundancy X lamOpt =
      let hXX : (Xᵀ * X).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self X
      (2 * (n : ℝ))⁻¹ * ∑ i : Fin d,
        if 0 < hXX.eigenvalues i then Real.log (1 + hXX.eigenvalues i / lamOpt) else 0 := by rfl

/-- Out-of-sample test MSE
`\frac{1}{n_{\mathrm{test}}} \sum_{i=1}^{n_{\mathrm{test}}} (y'_i - \widehat{\theta}^\top x'_i)^2`
on a test sample of size `nTest`. -/
noncomputable def testMSE {nTest d : ℕ} (Xtest : Matrix (Fin nTest) (Fin d) ℝ)
    (ytest : EuclideanSpace ℝ (Fin nTest)) (θhat : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (nTest : ℝ)⁻¹ * ‖ytest - Xtest.toEuclideanLin θhat‖ ^ 2

theorem testMSE_def {nTest d : ℕ} (Xtest : Matrix (Fin nTest) (Fin d) ℝ)
    (ytest : EuclideanSpace ℝ (Fin nTest)) (θhat : EuclideanSpace ℝ (Fin d)) :
    testMSE Xtest ytest θhat = (nTest : ℝ)⁻¹ * ‖ytest - Xtest.toEuclideanLin θhat‖ ^ 2 := by rfl

end LinearRidgeMDL

/-! ### 3. Kernel Ridge Regression, Mercer Kernels, and Kernel LNML Codes -/

section KernelRidgeMDL

/-- Sample evaluation vector `f_1^n = (f(x_1), \dots, f(x_n))^\top` in
`EuclideanSpace ℝ (Fin n)` for `f : X → ℝ` at covariates `pts : Fin n → X`. -/
noncomputable def kernelSampleEval {X : Type*} {n : ℕ} (pts : Fin n → X) (f : X → ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ f (pts i))

theorem kernelSampleEval_def {X : Type*} {n : ℕ} (pts : Fin n → X) (f : X → ℝ) :
    kernelSampleEval pts f = WithLp.toLp 2 (fun i ↦ f (pts i)) := by rfl

@[simp, grind =]
theorem kernelSampleEval_apply {X : Type*} {n : ℕ} (pts : Fin n → X) (f : X → ℝ) (i : Fin n) :
    (kernelSampleEval pts f).ofLp i = f (pts i) := by rfl

/-- Infinite-dimensional RKHS kernel ridge regression objective
`\frac{1}{2} \Vert y - f_1^n \Vert_2^2 + \frac{\lambda}{2} \Vert f \Vert_{\mathbb{H}}^2`
on a canonical `RKHS ℝ H X ℝ` space. -/
noncomputable def kernelRidgeRKHSObjective {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H X ℝ] {n : ℕ}
    (pts : Fin n → X) (y : EuclideanSpace ℝ (Fin n)) (lam : ℝ) (f : H) : ℝ :=
  2⁻¹ * ‖y - kernelSampleEval pts f‖ ^ 2 + (lam / 2) * ‖f‖ ^ 2

theorem kernelRidgeRKHSObjective_def {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H X ℝ] {n : ℕ}
    (pts : Fin n → X) (y : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    kernelRidgeRKHSObjective (H := H) pts y lam =
      fun f : H ↦ 2⁻¹ * ‖y - kernelSampleEval pts f‖ ^ 2 + (lam / 2) * ‖f‖ ^ 2 := by rfl

@[simp, grind =]
theorem kernelRidgeRKHSObjective_apply {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [RKHS ℝ H X ℝ] {n : ℕ}
    (pts : Fin n → X) (y : EuclideanSpace ℝ (Fin n)) (lam : ℝ) (f : H) :
    kernelRidgeRKHSObjective pts y lam f =
      2⁻¹ * ‖y - kernelSampleEval pts f‖ ^ 2 + (lam / 2) * ‖f‖ ^ 2 := by rfl

/-- Finite-dimensional Gram-matrix kernel ridge objective
`\frac{1}{2} \Vert y - K \beta \Vert_2^2 + \frac{\lambda}{2} \beta^\top K \beta`. -/
noncomputable def kernelRidgeGramObjective {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (lam : ℝ) (β : EuclideanSpace ℝ (Fin n)) : ℝ :=
  2⁻¹ * ‖y - K.toEuclideanLin β‖ ^ 2 + (lam / 2) * ⟪β, K.toEuclideanLin β⟫

theorem kernelRidgeGramObjective_def {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    kernelRidgeGramObjective K y lam =
      fun β ↦ 2⁻¹ * ‖y - K.toEuclideanLin β‖ ^ 2 + (lam / 2) * ⟪β, K.toEuclideanLin β⟫ := by rfl

@[simp, grind =]
theorem kernelRidgeGramObjective_apply {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (lam : ℝ) (β : EuclideanSpace ℝ (Fin n)) :
    kernelRidgeGramObjective K y lam β =
      2⁻¹ * ‖y - K.toEuclideanLin β‖ ^ 2 + (lam / 2) * ⟪β, K.toEuclideanLin β⟫ := by rfl

/-- Closed-form kernel ridge coefficient vector
`\widehat{\beta}_\lambda(y) = (K + \lambda I_n)^{-1} y`. -/
noncomputable def kernelRidgeCoeff {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (K + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹.toEuclideanLin y

theorem kernelRidgeCoeff_def {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) :
    kernelRidgeCoeff K lam =
      fun y ↦ (K + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹.toEuclideanLin y := by rfl

@[simp, grind =]
theorem kernelRidgeCoeff_apply {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    kernelRidgeCoeff K lam y =
      (K + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹.toEuclideanLin y := by rfl

/-- Closed-form RKHS kernel ridge estimator
`\widehat{f}_\lambda(x) = \sum_{i=1}^n [\widehat{\beta}_\lambda(y)]_i \mathcal{K}(x_i, x)` in `H`
via `RKHS.kernelLinComb`. -/
noncomputable def kernelRidgeEstimator {X : Type*} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {n : ℕ}
    (pts : Fin n → X) (lam : ℝ) (y : EuclideanSpace ℝ (Fin n)) : H :=
  RKHS.kernelLinComb H pts (kernelRidgeCoeff (RKHS.sampleGramMatrix H pts) lam y).ofLp

theorem kernelRidgeEstimator_def {X : Type*} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {n : ℕ}
    (pts : Fin n → X) (lam : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    kernelRidgeEstimator H pts lam y =
      RKHS.kernelLinComb H pts (kernelRidgeCoeff (RKHS.sampleGramMatrix H pts) lam y).ofLp := by
  rfl

/-- Penalized Gaussian likelihood weight `h(y; \beta, K)` for kernel methods. -/
noncomputable def kernelLNMLWeight {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (σSq lam : ℝ)
    (y β : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (2 * π * σSq) ^ (-(n : ℝ) / 2) * Real.exp (-‖y - K.toEuclideanLin β‖ ^ 2 / (2 * σSq)) *
    Real.exp (-lam * ⟪β, K.toEuclideanLin β⟫ / (2 * σSq))

theorem kernelLNMLWeight_def {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (σSq lam : ℝ) :
    kernelLNMLWeight K σSq lam = fun y β ↦
      (2 * π * σSq) ^ (-(n : ℝ) / 2) * Real.exp (-‖y - K.toEuclideanLin β‖ ^ 2 / (2 * σSq)) *
        Real.exp (-lam * ⟪β, K.toEuclideanLin β⟫ / (2 * σSq)) := by rfl

@[simp, grind =]
theorem kernelLNMLWeight_apply {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (σSq lam : ℝ)
    (y β : EuclideanSpace ℝ (Fin n)) :
    kernelLNMLWeight K σSq lam y β =
      (2 * π * σSq) ^ (-(n : ℝ) / 2) * Real.exp (-‖y - K.toEuclideanLin β‖ ^ 2 / (2 * σSq)) *
        Real.exp (-lam * ⟪β, K.toEuclideanLin β⟫ / (2 * σSq)) := by rfl

/-- Kernel LNML normalizing constant
`C_{\lambda, \mathcal{K}} = \int_{\mathbb{R}^n} h(z; \widehat{\beta}_\lambda(z), K)\, dz`. -/
noncomputable def kernelNormConst {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (σSq lam : ℝ) : ℝ :=
  ∫ z : EuclideanSpace ℝ (Fin n), kernelLNMLWeight K σSq lam z (kernelRidgeCoeff K lam z)

theorem kernelNormConst_def {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (σSq lam : ℝ) :
    kernelNormConst K σSq lam =
      ∫ z : EuclideanSpace ℝ (Fin n),
        kernelLNMLWeight K σSq lam z (kernelRidgeCoeff K lam z) := by rfl

/-- Kernel LNML density
`\widetilde{q}_\lambda(y) = h(y; \widehat{\beta}_\lambda(y), K) / C_{\lambda, \mathcal{K}}`. -/
noncomputable def kernelLNMLDensity {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (σSq lam : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  kernelLNMLWeight K σSq lam y (kernelRidgeCoeff K lam y) / kernelNormConst K σSq lam

theorem kernelLNMLDensity_def {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (σSq lam : ℝ) :
    kernelLNMLDensity K σSq lam = fun y ↦
      kernelLNMLWeight K σSq lam y (kernelRidgeCoeff K lam y) / kernelNormConst K σSq lam := by
  rfl

@[simp, grind =]
theorem kernelLNMLDensity_apply {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (σSq lam : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    kernelLNMLDensity K σSq lam y =
      kernelLNMLWeight K σSq lam y (kernelRidgeCoeff K lam y) / kernelNormConst K σSq lam := by
  rfl

/-- Kernel LNML Borel measure `\widetilde{\mathbb{Q}}_\lambda` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def kernelLNMLMeasure {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (σSq lam : ℝ) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  volume.withDensity (fun y ↦ ENNReal.ofReal (kernelLNMLDensity K σSq lam y))

theorem kernelLNMLMeasure_def {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (σSq lam : ℝ) :
    kernelLNMLMeasure K σSq lam =
      volume.withDensity (fun y ↦ ENNReal.ofReal (kernelLNMLDensity K σSq lam y)) := by rfl

/-- Family of kernel LNML codes
`\mathcal{Q}_{\mathrm{Ridge}}^K = \{\widetilde{\mathbb{Q}}_\lambda \mid \lambda > 0\}`
with positive regularization parameter `\lambda > 0`. -/
noncomputable def kernelLNMLFamily {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (σSq : ℝ) :
    Set (Measure (EuclideanSpace ℝ (Fin n))) :=
  kernelLNMLMeasure K σSq '' Set.Ioi 0

theorem kernelLNMLFamily_def {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (σSq : ℝ) :
    kernelLNMLFamily K σSq = kernelLNMLMeasure K σSq '' Set.Ioi 0 := by rfl

@[simp, grind =]
theorem mem_kernelLNMLFamily_iff {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (σSq : ℝ)
    (Q : Measure (EuclideanSpace ℝ (Fin n))) :
    Q ∈ kernelLNMLFamily K σSq ↔ ∃ lam > 0, kernelLNMLMeasure K σSq lam = Q := by rfl

/-- True Gaussian generative model
`\mathbb{P}_{f^\star} = \mathcal{N}((f^\star)_1^n, \sigma^2 I_n)` for kernel regression. -/
noncomputable def kernelTrueMeasure {X : Type*} {n : ℕ} (pts : Fin n → X) (fstar : X → ℝ)
    (σSq : ℝ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  multivariateGaussian (kernelSampleEval pts fstar) (σSq • (1 : Matrix (Fin n) (Fin n) ℝ))

theorem kernelTrueMeasure_def {X : Type*} {n : ℕ} (pts : Fin n → X) (fstar : X → ℝ) (σSq : ℝ) :
    kernelTrueMeasure pts fstar σSq =
      multivariateGaussian (kernelSampleEval pts fstar)
        (σSq • (1 : Matrix (Fin n) (Fin n) ℝ)) := by rfl

/-- Kernel MDL complexity
`\frac{1}{n} \inf_{\lambda > 0} D_{\mathrm{KL}}(\mathbb{P}_{f^\star} \Vert
\widetilde{\mathbb{Q}}_\lambda)`. -/
noncomputable def kernelMDLComp {X : Type*} {n : ℕ} (pts : Fin n → X) (fstar : X → ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) (σSq : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * optimalRedundancy (kernelTrueMeasure pts fstar σSq) (kernelLNMLFamily K σSq)

theorem kernelMDLComp_def {X : Type*} {n : ℕ} (pts : Fin n → X) (fstar : X → ℝ)
    (K : Matrix (Fin n) (Fin n) ℝ) (σSq : ℝ) :
    kernelMDLComp pts fstar K σSq =
      (n : ℝ)⁻¹ * optimalRedundancy (kernelTrueMeasure pts fstar σSq) (kernelLNMLFamily K σSq) := by
  rfl

/-- Data-driven kernel `Prac-MDL-COMP_K` objective for `\lambda > 0`. -/
noncomputable def pracKernelMDLObj {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (hK : K.IsHermitian)
    (y : EuclideanSpace ℝ (Fin n)) (σSq lam : ℝ) : ℝ :=
  let βhat := kernelRidgeCoeff K lam y
  (n : ℝ)⁻¹ * (‖K.toEuclideanLin βhat - y‖ ^ 2 / (2 * σSq) +
    lam * ⟪βhat, K.toEuclideanLin βhat⟫ / (2 * σSq) +
    2⁻¹ * ∑ i : Fin n, Real.log (1 + hK.eigenvalues i / lam))

theorem pracKernelMDLObj_def {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (hK : K.IsHermitian)
    (y : EuclideanSpace ℝ (Fin n)) (σSq lam : ℝ) :
    pracKernelMDLObj K hK y σSq lam =
      let βhat := kernelRidgeCoeff K lam y
      (n : ℝ)⁻¹ * (‖K.toEuclideanLin βhat - y‖ ^ 2 / (2 * σSq) +
        lam * ⟪βhat, K.toEuclideanLin βhat⟫ / (2 * σSq) +
        2⁻¹ * ∑ i : Fin n, Real.log (1 + hK.eigenvalues i / lam)) := by rfl

/-- Data-driven practical kernel MDL complexity `\mathrm{Prac\text{-}MDL\text{-}COMP}_K`. -/
noncomputable def pracKernelMDLComp {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (hK : K.IsHermitian)
    (y : EuclideanSpace ℝ (Fin n)) (σSq : ℝ) : ℝ :=
  sInf (pracKernelMDLObj K hK y σSq '' Set.Ioi 0)

theorem pracKernelMDLComp_def {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (hK : K.IsHermitian)
    (y : EuclideanSpace ℝ (Fin n)) (σSq : ℝ) :
    pracKernelMDLComp K hK y σSq = sInf (pracKernelMDLObj K hK y σSq '' Set.Ioi 0) := by rfl

/-- Mercer eigen-expansion predicate for a reproducing kernel space `H` on `X` with respect to a
marginal measure `\nu`: `\mu_0 \ge \mu_1 \ge \dots \ge 0`, `(\phi_k)` are orthonormal in
`L^2(\nu)`, `\mathcal{K}(x, x') = \sum_{k=0}^\infty \mu_k \phi_k(x) \phi_k(x')`, and every
`f \in H` admits an `\ell^2(\mathbb{N})` sequence `a` with `\sum_k a_k^2 = \Vert f \Vert_H^2` and
`f(x) = \sum_{k=0}^\infty \sqrt{\mu_k} a_k \phi_k(x)`. -/
def IsMercerEigenExpansion {X : Type*} [MeasurableSpace X] (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (ν : Measure X) (μ : ℕ → ℝ) (φ : ℕ → X → ℝ) : Prop :=
  Antitone μ ∧ (∀ k, 0 ≤ μ k) ∧
    (∀ k, MemLp (φ k) 2 ν) ∧
    (∀ j k, ∫ x, φ j x * φ k x ∂ν = if j = k then 1 else 0) ∧
    (∀ x x' : X, HasSum (fun k ↦ μ k * φ k x * φ k x') (RKHS.kernel H x x' 1)) ∧
    (∀ f : H, ∃ a : ℕ → ℝ, Summable (fun k ↦ (a k) ^ 2) ∧
      (∑' k, (a k) ^ 2) = ‖f‖ ^ 2 ∧
      ∀ x : X, HasSum (fun k ↦ Real.sqrt (μ k) * a k * φ k x) (f x))

@[simp, grind =]
theorem isMercerEigenExpansion_iff {X : Type*} [MeasurableSpace X] (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    (ν : Measure X) (μ : ℕ → ℝ) (φ : ℕ → X → ℝ) :
    IsMercerEigenExpansion H ν μ φ ↔
      Antitone μ ∧ (∀ k, 0 ≤ μ k) ∧
        (∀ k, MemLp (φ k) 2 ν) ∧
        (∀ j k, ∫ x, φ j x * φ k x ∂ν = if j = k then 1 else 0) ∧
        (∀ x x' : X, HasSum (fun k ↦ μ k * φ k x * φ k x') (RKHS.kernel H x x' 1)) ∧
        (∀ f : H, ∃ a : ℕ → ℝ, Summable (fun k ↦ (a k) ^ 2) ∧
          (∑' k, (a k) ^ 2) = ‖f‖ ^ 2 ∧
          ∀ x : X, HasSum (fun k ↦ Real.sqrt (μ k) * a k * φ k x) (f x)) := by rfl

end KernelRidgeMDL

end Papers.arxiv_2006_10189
