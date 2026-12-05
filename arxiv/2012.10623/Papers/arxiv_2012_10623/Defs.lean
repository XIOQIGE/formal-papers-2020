module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qijun Tong, Kei Kobayashi,
   "Entropy-regularized optimal transport on multivariate normal and q-normal distributions",
   arXiv:2012.10623 (submitted 2020-12-19, updated 2021-03-09), https://arxiv.org/abs/2012.10623.
   Original paper copyright (c) 2020-2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.QDeformed
public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import PaperLib.InformationTheory.Renyi.Differential
public import PaperLib.MeasureTheory.OptimalTransport.GaussianBures
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Data.Matrix.Basis
public import Mathlib.MeasureTheory.Group.Convolution
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.MeasureTheory.OptimalTransport.Entropic.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Monge
public import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Definitions and Basic API for Entropic Optimal Transport on Normal and $q$-Normal Laws

This module defines the functionals, parametric distributions, matrix operators, and numerical
schemes studied in Qijun Tong and Kei Kobayashi, *Entropy-regularized optimal transport on
multivariate normal and $q$-normal distributions* (`arXiv:2012.10623`), stated on canonical
`Mathlib`, `TauCeti`, and `PaperLib` carriers under standard Lean axioms.

## Main declarations

- `mongeCost_eq_iInf_measurable`, `sqDistCost`, `entropicOTPlanObj`, `entropicOTCost`:
  measurable-map bridge for canonical `TauCeti.mongeCost` and Shannon-entropy-regularized optimal
  transport.
- `buresInnerMatrix`, `symCrossCovOpt`, `crossCovOpt`, `jointCovOpt`, `jointGaussianCoupling`,
  `gaussianEntropicClosedForm`, `paperGaussianEntropicClosedForm`, `cor1ConcaveProfile`,
  `paperCor1ConcaveProfile`: matrix operators, optimal Gaussian coupling, closed-form costs, and
  eigenvalue log-majorization profile.
- `qLogReal`, `qExpReal`, `qNormalUnnormPDF`, `qNormalNormConst`, `qNormalPDFReal`,
  `qNormalMeasure`, `qNormalCovDenom`, `studentTPDFReal`, `studentTMeasure`,
  `qNormalMarginalParam`, `qNormalMarginalScaleFactor`, `correctedTildeQ`, `paperTildeQ`,
  `qNormalJointScaleFactor`, `tsallisDiffEntropy`, `tsallisOTDensityObj`, `tsallisOTPlanObj`,
  `tsallisOTCost`: $q$-calculus, multivariate $q$-normal and Student-$t$ distributions, and
  Tsallis-regularized optimal transport.
- `kantorovichEstimator`, `paperEntropicDualObj`, `correctedEntropicDualObj`,
  `shannonBarycenterCost`, `spdInnerProduct`, `matrixSymGrad`, `spdGrad`, `spdRetraction`,
  `spdGradUpdate`, `newtonSchulzStep`, `newtonSchulzIter`, `newtonSchulzApprox`:
  Kantorovich estimator, entropic duality, barycenter objective, and manifold and Newton--Schulz
  iterations.

## Source correspondence

- `paper_eng.tex`, Section 2 (Definitions 2.1--2.6, L165--228): `TauCeti.mongeCost`,
  `TauCeti.IsMongeMinimizer`, `TauCeti.transportCost_le_mongeCost`, `mongeCost_eq_iInf_measurable`,
  `sqDistCost`, `entropicOTPlanObj`, `entropicOTCost`.
- `paper_eng.tex`, Section 3 (Theorem 3.3, Corollary 3.3.2, L229--588):
  `buresInnerMatrix`, `symCrossCovOpt`, `crossCovOpt`, `jointCovOpt`, `jointGaussianCoupling`,
  `gaussianEntropicClosedForm`, `paperGaussianEntropicClosedForm`, `cor1ConcaveProfile`.
- `paper_eng.tex`, Section 4 (Definitions 4.1--4.3, Corollary 4.5.1, Theorem 4.6, L590--747):
  `qLogReal`, `qExpReal`, `qNormalPDFReal`, `qNormalMeasure`, `studentTPDFReal`, `studentTMeasure`,
  `tsallisDiffEntropy`, `tsallisOTPlanObj`, `tsallisOTCost`.
- `paper_eng.tex`, Sections 5--6 (Theorem 5.1, Lemma 5.2, Definition 6.1, Algorithms 1--2,
  L749--1003): `kantorovichEstimator`, `paperEntropicDualObj`, `correctedEntropicDualObj`,
  `shannonBarycenterCost`, `spdInnerProduct`, `spdGrad`, `spdRetraction`, `spdGradUpdate`,
  `newtonSchulzStep`, `newtonSchulzIter`, `newtonSchulzApprox`.

## Formalization notes

See `README.md#formalization-notes` for statement discrepancies in `arXiv:2012.10623`
concerning Theorem 3.3, Corollary 3.3.2, Corollary 4.5.1, Theorem 4.6, and Lemma 5.2.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix.Norms.L2Operator MatrixOrder NNReal
  RealInnerProductSpace Topology

namespace Papers.arxiv_2012_10623

/-! ### 1. Monge Maps, Quadratic Cost, and Entropic Optimal Transport Objectives -/

section EntropicOT

/-- Canonical `TauCeti.mongeCost` agrees with the Monge infimum over strictly measurable
pushforward maps `φ` satisfying `μ.map φ = ν` (Section 2, Definition 2.2). -/
theorem mongeCost_eq_iInf_measurable {M N : Type*} [MeasurableSpace M] [MeasurableSpace N]
    (c : M × N → ℝ≥0∞) (μ : Measure M) (ν : Measure N) :
    TauCeti.mongeCost c μ ν =
      ⨅ (φ : M → N) (_ : Measurable φ) (_ : μ.map φ = ν), ∫⁻ x, c (x, φ x) ∂μ := by
  refine le_antisymm ?_ (TauCeti.le_mongeCost fun T hT ↦ ?_)
  · refine le_iInf fun φ ↦ le_iInf fun hφ ↦ le_iInf fun hmap ↦ ?_
    exact (TauCeti.mongeCost_le_transportMapCost ⟨hφ.aemeasurable, hmap⟩ c).trans_eq
      TauCeti.transportMapCost_def
  · let g : M → N := hT.aemeasurable.mk T
    have hg : Measurable g := hT.aemeasurable.measurable_mk
    have hae : T =ᵐ[μ] g := hT.aemeasurable.ae_eq_mk
    have hmap : μ.map g = ν := (Measure.map_congr hae.symm).trans hT.map_eq
    have hcost : ∫⁻ x, c (x, g x) ∂μ = TauCeti.transportMapCost c μ T := by
      rw [TauCeti.transportMapCost_def]
      exact lintegral_congr_ae (hae.symm.mono fun x hx ↦ by dsimp only; rw [hx])
    exact hcost ▸ iInf_le_of_le g (iInf_le_of_le hg (iInf_le _ hmap))

/-- Squared Euclidean distance cost `‖x - y‖²` lifted to `ℝ≥0∞`. -/
def sqDistCost {ι : Type*} [Fintype ι] :
    EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ≥0∞ :=
  fun z ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2)

/-- Definitional unfolding of `sqDistCost`. -/
theorem sqDistCost_def {ι : Type*} [Fintype ι] :
    (sqDistCost : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ≥0∞) =
      fun z ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2) := by
  rfl

@[simp, grind =]
theorem sqDistCost_apply {ι : Type*} [Fintype ι] (x y : EuclideanSpace ℝ ι) :
    sqDistCost (x, y) = ENNReal.ofReal (‖x - y‖ ^ 2) := by
  rfl

@[simp]
theorem sqDistCost_ne_top {ι : Type*} [Fintype ι]
    (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    sqDistCost z ≠ ⊤ := by
  rw [sqDistCost_def]
  exact ENNReal.ofReal_ne_top

@[simp]
theorem toReal_sqDistCost {ι : Type*} [Fintype ι]
    (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    (sqDistCost z).toReal = ‖z.1 - z.2‖ ^ 2 := by
  rw [sqDistCost_def]
  exact ENNReal.toReal_ofReal (sq_nonneg _)

@[simp]
theorem sqDistCost_swap {ι : Type*} [Fintype ι]
    (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    sqDistCost z.swap = sqDistCost z := by
  simp [sqDistCost_def, norm_sub_rev]

/-- Equivalence between `sqDistCost` and the canonical metric cost `edist z.1 z.2 ^ (2 : ℝ)`. -/
theorem sqDistCost_eq_edist_rpow_two {ι : Type*} [Fintype ι]
    (z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :
    sqDistCost z = edist z.1 z.2 ^ (2 : ℝ) := by
  rcases z with ⟨x, y⟩
  rw [sqDistCost_apply, edist_dist, dist_eq_norm, ENNReal.ofReal_pow (norm_nonneg _),
    ENNReal.rpow_two]

@[fun_prop]
theorem measurable_sqDistCost {ι : Type*} [Fintype ι] :
    Measurable (sqDistCost : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ≥0∞) := by
  rw [sqDistCost_def]
  fun_prop

/-- Entropic optimal transport objective of a coupling `γ` relative to reference measure `m`,
`∫ c dγ - ε * Ent_m(γ)`, guarded against `∞ - ∞` when the transport integral is infinite. -/
def entropicOTPlanObj {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (m : Measure (X × Y)) (c : X × Y → ℝ≥0∞) (ε : ℝ) (γ : Measure (X × Y)) : EReal :=
  if ∫⁻ z, c z ∂γ = ⊤ then ⊤
  else ((∫⁻ z, c z ∂γ : ℝ≥0∞) : EReal) - (ε : EReal) * InformationTheory.relDiffEntropy m γ

/-- Definitional unfolding of `entropicOTPlanObj`. -/
theorem entropicOTPlanObj_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (m : Measure (X × Y)) (c : X × Y → ℝ≥0∞) (ε : ℝ) (γ : Measure (X × Y)) :
    entropicOTPlanObj m c ε γ =
      if ∫⁻ z, c z ∂γ = ⊤ then ⊤
      else ((∫⁻ z, c z ∂γ : ℝ≥0∞) : EReal) -
        (ε : EReal) * InformationTheory.relDiffEntropy m γ := by
  rfl

/-- On finite-cost plans, `entropicOTPlanObj` equals `∫ c dγ - ε * relDiffEntropy m γ`. -/
theorem entropicOTPlanObj_of_ne_top {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (m : Measure (X × Y)) (c : X × Y → ℝ≥0∞) (ε : ℝ) {γ : Measure (X × Y)}
    (hcost : ∫⁻ z, c z ∂γ ≠ ⊤) :
    entropicOTPlanObj m c ε γ =
      ((∫⁻ z, c z ∂γ : ℝ≥0∞) : EReal) -
        (ε : EReal) * InformationTheory.relDiffEntropy m γ := by
  rw [entropicOTPlanObj_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hcost

private lemma ereal_coe_mul_neg (ε : ℝ) (b : EReal) :
    (ε : EReal) * (-b) = -((ε : EReal) * b) := by
  induction b using EReal.rec with
  | bot =>
    rcases lt_trichotomy ε 0 with hε | rfl | hε
    · simp [EReal.coe_mul_top_of_neg hε, EReal.coe_mul_bot_of_neg hε]
    · simp
    · simp [EReal.coe_mul_top_of_pos hε, EReal.coe_mul_bot_of_pos hε]
  | coe x =>
    norm_cast
    ring
  | top =>
    rcases lt_trichotomy ε 0 with hε | rfl | hε
    · simp [EReal.coe_mul_top_of_neg hε, EReal.coe_mul_bot_of_neg hε]
    · simp
    · simp [EReal.coe_mul_top_of_pos hε, EReal.coe_mul_bot_of_pos hε]

private lemma ereal_sub_neg (a b : EReal) : a - (-b) = a + b := by
  induction a using EReal.rec <;> induction b using EReal.rec <;> simp [sub_eq_add_neg]

/-- On finite-cost plans, `entropicOTPlanObj` expressed via `TauCeti.boltzmannEntropy`. -/
theorem entropicOTPlanObj_eq_add_boltzmannEntropy {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (m : Measure (X × Y)) (c : X × Y → ℝ≥0∞) (ε : ℝ)
    {γ : Measure (X × Y)} (hcost : ∫⁻ z, c z ∂γ ≠ ⊤) :
    entropicOTPlanObj m c ε γ =
      ((∫⁻ z, c z ∂γ : ℝ≥0∞) : EReal) + (ε : EReal) * TauCeti.boltzmannEntropy m γ := by
  rw [entropicOTPlanObj_of_ne_top m c ε hcost, InformationTheory.relDiffEntropy_def,
    ereal_coe_mul_neg, ereal_sub_neg]

/-- Shannon-entropy-regularized optimal transport infimum `C_ε(μ, ν)` relative to `m`. -/
def entropicOTCost {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (m : Measure (X × Y)) (c : X × Y → ℝ≥0∞) (ε : ℝ)
    (μ : Measure X) (ν : Measure Y) : EReal :=
  ⨅ (γ : Measure (X × Y)) (_ : TauCeti.IsCoupling γ μ ν), entropicOTPlanObj m c ε γ

/-- Definitional unfolding of `entropicOTCost`. -/
theorem entropicOTCost_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (m : Measure (X × Y)) (c : X × Y → ℝ≥0∞) (ε : ℝ) (μ : Measure X) (ν : Measure Y) :
    entropicOTCost m c ε μ ν =
      ⨅ (γ : Measure (X × Y)) (_ : TauCeti.IsCoupling γ μ ν), entropicOTPlanObj m c ε γ := by
  rfl

/-- Any valid coupling upper-bounds `entropicOTCost`. -/
theorem entropicOTCost_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (m : Measure (X × Y)) (c : X × Y → ℝ≥0∞) (ε : ℝ) {μ : Measure X} {ν : Measure Y}
    {γ : Measure (X × Y)} (hγ : TauCeti.IsCoupling γ μ ν) :
    entropicOTCost m c ε μ ν ≤ entropicOTPlanObj m c ε γ := by
  rw [entropicOTCost_def]
  exact iInf₂_le γ hγ

/-- Greatest-lower-bound universal property of `entropicOTCost`. -/
theorem le_entropicOTCost {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (m : Measure (X × Y)) (c : X × Y → ℝ≥0∞) (ε : ℝ) {μ : Measure X} {ν : Measure Y}
    {a : EReal} (h : ∀ γ, TauCeti.IsCoupling γ μ ν → a ≤ entropicOTPlanObj m c ε γ) :
    a ≤ entropicOTCost m c ε μ ν := by
  rw [entropicOTCost_def]
  exact le_iInf₂ h

end EntropicOT

/-! ### 2. Gaussian Optimal Cross-Covariance, Joint Couplings, and Majorization Profile -/

section GaussianMatrixDefs

/-- Regularized Bures square-root matrix `(S₁^{1/2} S₂ S₁^{1/2} + λ² I)^{1/2}`. -/
def buresInnerMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ℝ) (S₁ S₂ : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  CFC.sqrt (CFC.sqrt S₁ * S₂ * CFC.sqrt S₁ + (lam ^ 2) • (1 : Matrix ι ι ℝ))

/-- Definitional unfolding of `buresInnerMatrix`. -/
theorem buresInnerMatrix_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ℝ) (S₁ S₂ : Matrix ι ι ℝ) :
    buresInnerMatrix lam S₁ S₂ =
      CFC.sqrt (CFC.sqrt S₁ * S₂ * CFC.sqrt S₁ + (lam ^ 2) • (1 : Matrix ι ι ℝ)) := by
  rfl

/-- Symmetrized cross-covariance `(S₁^{1/2} S₂ S₁^{1/2} + λ² I)^{1/2} - λ I`, equal to
`S₁^{-1/2} Σ_λ S₁^{1/2}` and sharing the characteristic polynomial of `crossCovOpt lam S₁ S₂`. -/
def symCrossCovOpt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ℝ) (S₁ S₂ : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  buresInnerMatrix lam S₁ S₂ - lam • (1 : Matrix ι ι ℝ)

/-- Definitional unfolding of `symCrossCovOpt`. -/
theorem symCrossCovOpt_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ℝ) (S₁ S₂ : Matrix ι ι ℝ) :
    symCrossCovOpt lam S₁ S₂ = buresInnerMatrix lam S₁ S₂ - lam • (1 : Matrix ι ι ℝ) := by
  rfl

/-- Optimal entropic cross-covariance matrix
`Σ_λ = S₁^{1/2} (S₁^{1/2} S₂ S₁^{1/2} + λ² I)^{1/2} S₁^{-1/2} - λ I`. -/
def crossCovOpt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ℝ) (S₁ S₂ : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  CFC.sqrt S₁ * buresInnerMatrix lam S₁ S₂ * (CFC.sqrt S₁)⁻¹ - lam • (1 : Matrix ι ι ℝ)

/-- Definitional unfolding of `crossCovOpt`. -/
theorem crossCovOpt_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ℝ) (S₁ S₂ : Matrix ι ι ℝ) :
    crossCovOpt lam S₁ S₂ =
      CFC.sqrt S₁ * buresInnerMatrix lam S₁ S₂ * (CFC.sqrt S₁)⁻¹ -
        lam • (1 : Matrix ι ι ℝ) := by
  rfl

/-- Joint `2n × 2n` block covariance matrix `[[S₁, Σ_λ], [Σ_λᵀ, S₂]]` of the optimal Gaussian
coupling. -/
def jointCovOpt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ℝ) (S₁ S₂ : Matrix ι ι ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks S₁ (crossCovOpt lam S₁ S₂) (crossCovOpt lam S₁ S₂)ᵀ S₂

/-- Definitional unfolding of `jointCovOpt`. -/
theorem jointCovOpt_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ℝ) (S₁ S₂ : Matrix ι ι ℝ) :
    jointCovOpt lam S₁ S₂ =
      Matrix.fromBlocks S₁ (crossCovOpt lam S₁ S₂) (crossCovOpt lam S₁ S₂)ᵀ S₂ := by
  rfl

/-- Joint Gaussian coupling measure `N((μ₁, μ₂), [[S₁, Σ_λ], [Σ_λᵀ, S₂]])` transported to
`EuclideanSpace ℝ ι × EuclideanSpace ℝ ι`. -/
def jointGaussianCoupling {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ℝ) (μ₁ μ₂ : EuclideanSpace ℝ ι) (S₁ S₂ : Matrix ι ι ℝ) :
    Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
  (multivariateGaussian (EuclideanSpace.sumEquivProd.symm (μ₁, μ₂))
    (jointCovOpt lam S₁ S₂)).map EuclideanSpace.sumEquivProd

/-- Definitional unfolding of `jointGaussianCoupling`. -/
theorem jointGaussianCoupling_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ℝ) (μ₁ μ₂ : EuclideanSpace ℝ ι) (S₁ S₂ : Matrix ι ι ℝ) :
    jointGaussianCoupling lam μ₁ μ₂ S₁ S₂ =
      (multivariateGaussian (EuclideanSpace.sumEquivProd.symm (μ₁, μ₂))
        (jointCovOpt lam S₁ S₂)).map EuclideanSpace.sumEquivProd := by
  rfl

/-- Exact closed-form value of `C_λ(N(μ₁, S₁), N(μ₂, S₂))` under regularizer `4 λ`,
carrying `-2 λ n log(2 λ) - 4 λ n log(2 π) - 2 λ n`. -/
def gaussianEntropicClosedForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ℝ) (μ₁ μ₂ : EuclideanSpace ℝ ι) (S₁ S₂ : Matrix ι ι ℝ) : ℝ :=
  let n : ℝ := Fintype.card ι
  ‖μ₁ - μ₂‖ ^ 2 + (S₁ + S₂ - (2 : ℝ) • buresInnerMatrix lam S₁ S₂).trace -
    2 * lam * Real.log (symCrossCovOpt lam S₁ S₂).det -
    2 * lam * n * Real.log (2 * lam) -
    4 * lam * n * Real.log (2 * π) - 2 * lam * n

/-- Definitional unfolding of `gaussianEntropicClosedForm`. -/
theorem gaussianEntropicClosedForm_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ℝ) (μ₁ μ₂ : EuclideanSpace ℝ ι) (S₁ S₂ : Matrix ι ι ℝ) :
    gaussianEntropicClosedForm lam μ₁ μ₂ S₁ S₂ =
      let n : ℝ := Fintype.card ι
      ‖μ₁ - μ₂‖ ^ 2 + (S₁ + S₂ - (2 : ℝ) • buresInnerMatrix lam S₁ S₂).trace -
        2 * lam * Real.log (symCrossCovOpt lam S₁ S₂).det -
        2 * lam * n * Real.log (2 * lam) -
        4 * lam * n * Real.log (2 * π) - 2 * lam * n := by
  rfl

/-- Unrepaired closed-form expression carrying `-2 λ n log(2 π λ)` in place of `-2 λ n log(2 λ)`,
which differs from the true optimal value by `-2 λ n log π`. -/
def paperGaussianEntropicClosedForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ℝ) (μ₁ μ₂ : EuclideanSpace ℝ ι) (S₁ S₂ : Matrix ι ι ℝ) : ℝ :=
  let n : ℝ := Fintype.card ι
  ‖μ₁ - μ₂‖ ^ 2 + (S₁ + S₂ - (2 : ℝ) • buresInnerMatrix lam S₁ S₂).trace -
    2 * lam * Real.log (symCrossCovOpt lam S₁ S₂).det -
    2 * lam * n * Real.log (2 * π * lam) -
    4 * lam * n * Real.log (2 * π) - 2 * lam * n

/-- Definitional unfolding of `paperGaussianEntropicClosedForm`. -/
theorem paperGaussianEntropicClosedForm_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ℝ) (μ₁ μ₂ : EuclideanSpace ℝ ι) (S₁ S₂ : Matrix ι ι ℝ) :
    paperGaussianEntropicClosedForm lam μ₁ μ₂ S₁ S₂ =
      let n : ℝ := Fintype.card ι
      ‖μ₁ - μ₂‖ ^ 2 + (S₁ + S₂ - (2 : ℝ) • buresInnerMatrix lam S₁ S₂).trace -
        2 * lam * Real.log (symCrossCovOpt lam S₁ S₂).det -
        2 * lam * n * Real.log (2 * π * lam) -
        4 * lam * n * Real.log (2 * π) - 2 * lam * n := by
  rfl

/-- Concave spectral profile `g_λ(x) = -2 √(e^x + λ²) - 2 λ log(√(e^x + λ²) - λ)` governing the
eigenvalue dependence of `gaussianEntropicClosedForm`. -/
def cor1ConcaveProfile (lam x : ℝ) : ℝ :=
  -2 * Real.sqrt (Real.exp x + lam ^ 2) -
    2 * lam * Real.log (Real.sqrt (Real.exp x + lam ^ 2) - lam)

/-- Definitional unfolding of `cor1ConcaveProfile`. -/
theorem cor1ConcaveProfile_def (lam x : ℝ) :
    cor1ConcaveProfile lam x =
      -2 * Real.sqrt (Real.exp x + lam ^ 2) -
        2 * lam * Real.log (Real.sqrt (Real.exp x + lam ^ 2) - lam) := by
  rfl

/-- Alternative spectral profile `g_λ(x) = -2 √(e^x + λ²) - (λ / 2) log(√(e^x + λ²) - λ)` with
coefficient `λ / 2` on the logarithmic term. -/
def paperCor1ConcaveProfile (lam x : ℝ) : ℝ :=
  -2 * Real.sqrt (Real.exp x + lam ^ 2) -
    (lam / 2) * Real.log (Real.sqrt (Real.exp x + lam ^ 2) - lam)

/-- Definitional unfolding of `paperCor1ConcaveProfile`. -/
theorem paperCor1ConcaveProfile_def (lam x : ℝ) :
    paperCor1ConcaveProfile lam x =
      -2 * Real.sqrt (Real.exp x + lam ^ 2) -
        (lam / 2) * Real.log (Real.sqrt (Real.exp x + lam ^ 2) - lam) := by
  rfl

end GaussianMatrixDefs

/-! ### 3. Real $q$-Calculus and Bridge to `InformationTheory.qLog` / `qExp` -/

section QCalculus

/-- Real-valued Tsallis $q$-logarithm `log_q(u) = (u^(1 - q) - 1) / (1 - q)` for `q ≠ 1` and
`log u` for `q = 1`. -/
def qLogReal (q u : ℝ) : ℝ :=
  if q = 1 then Real.log u else (u ^ (1 - q) - 1) / (1 - q)

/-- Definitional unfolding of `qLogReal`. -/
theorem qLogReal_def (q u : ℝ) :
    qLogReal q u = if q = 1 then Real.log u else (u ^ (1 - q) - 1) / (1 - q) := by
  rfl

@[simp, grind =]
theorem qLogReal_one (u : ℝ) : qLogReal 1 u = Real.log u := by
  simp [qLogReal_def]

theorem qLogReal_of_ne_one {q : ℝ} (hq : q ≠ 1) (u : ℝ) :
    qLogReal q u = (u ^ (1 - q) - 1) / (1 - q) := by
  simp [qLogReal_def, hq]

@[simp, grind =]
theorem qLogReal_one_right (q : ℝ) : qLogReal q 1 = 0 := by
  by_cases hq : q = 1 <;> simp [qLogReal_def, hq]

/-- Bridge between real `qLogReal` and `InformationTheory.qLog` on positive reals. -/
theorem qLogReal_eq_toReal_qLog {q u : ℝ} (hu : 0 < u) :
    qLogReal q u = (InformationTheory.qLog q (ENNReal.ofReal u)).toReal := by
  by_cases hq : q = 1
  · subst hq
    rw [qLogReal_one, InformationTheory.qLog_one, ENNReal.log_ofReal_of_pos hu, EReal.toReal_coe]
  · rw [qLogReal_of_ne_one hq, InformationTheory.qLog_ofReal_of_pos hq hu, EReal.toReal_coe]

/-- Real-valued Tsallis $q$-exponential `exp_q(u) = max (1 + (1 - q) u) 0 ^ (1 / (1 - q))`
for `q ≠ 1` and `exp u` for `q = 1`. -/
def qExpReal (q u : ℝ) : ℝ :=
  if q = 1 then Real.exp u else (max (1 + (1 - q) * u) 0) ^ (1 - q)⁻¹

/-- Definitional unfolding of `qExpReal`. -/
theorem qExpReal_def (q u : ℝ) :
    qExpReal q u = if q = 1 then Real.exp u else (max (1 + (1 - q) * u) 0) ^ (1 - q)⁻¹ := by
  rfl

@[simp, grind =]
theorem qExpReal_one (u : ℝ) : qExpReal 1 u = Real.exp u := by
  simp [qExpReal_def]

theorem qExpReal_of_ne_one {q : ℝ} (hq : q ≠ 1) (u : ℝ) :
    qExpReal q u = (max (1 + (1 - q) * u) 0) ^ (1 - q)⁻¹ := by
  simp [qExpReal_def, hq]

@[simp, grind =]
theorem qExpReal_zero (q : ℝ) : qExpReal q 0 = 1 := by
  by_cases hq : q = 1 <;> simp [qExpReal_def, hq]

theorem qExpReal_nonneg (q u : ℝ) : 0 ≤ qExpReal q u := by
  rw [qExpReal_def]
  split_ifs
  · exact (Real.exp_pos u).le
  · exact Real.rpow_nonneg (le_max_right _ _) _

theorem qExpReal_pos_of_pos {q u : ℝ} (hu : 0 < 1 + (1 - q) * u) : 0 < qExpReal q u := by
  rw [qExpReal_def]
  split_ifs
  · exact Real.exp_pos u
  · rw [max_eq_left hu.le]
    exact Real.rpow_pos_of_pos hu _

@[fun_prop]
theorem measurable_qExpReal (q : ℝ) : Measurable (qExpReal q) := by
  rw [show qExpReal q = fun u ↦ if q = 1 then Real.exp u
    else (max (1 + (1 - q) * u) 0) ^ (1 - q)⁻¹ from funext (qExpReal_def q)]
  by_cases hq : q = 1 <;> simp only [hq, ↓reduceIte] <;> fun_prop

theorem qExpReal_qLogReal {q u : ℝ} (hu : 0 < u) : qExpReal q (qLogReal q u) = u := by
  by_cases hq : q = 1
  · subst hq
    simp [Real.exp_log hu]
  · have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
    rw [qLogReal_of_ne_one hq, qExpReal_of_ne_one hq, mul_div_cancel₀ _ h1q, add_sub_cancel,
      max_eq_left (Real.rpow_pos_of_pos hu _).le, ← Real.rpow_mul hu.le, mul_inv_cancel₀ h1q,
      Real.rpow_one]

theorem qLogReal_qExpReal {q u : ℝ} (hu : 0 < 1 + (1 - q) * u) :
    qLogReal q (qExpReal q u) = u := by
  by_cases hq : q = 1
  · subst hq
    simp
  · have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
    rw [qExpReal_of_ne_one hq, qLogReal_of_ne_one hq, max_eq_left hu.le,
      ← Real.rpow_mul hu.le, inv_mul_cancel₀ h1q, Real.rpow_one, add_sub_cancel_left,
      mul_div_cancel_left₀ _ h1q]

/-- Bridge between real `qExpReal` and `InformationTheory.qExp` on `0 < 1 + (1 - q) * u`. -/
theorem qExpReal_eq_toReal_qExp {q u : ℝ} (hu : 0 < 1 + (1 - q) * u) :
    qExpReal q u = (InformationTheory.qExp q (u : EReal)).toReal := by
  by_cases hq : q = 1
  · subst hq
    rw [qExpReal_one, InformationTheory.qExp_one, EReal.exp_coe,
      ENNReal.toReal_ofReal (Real.exp_nonneg u)]
  · rw [qExpReal_of_ne_one hq, InformationTheory.qExp_coe_of_pos hq hu, max_eq_left hu.le,
      ENNReal.toReal_ofReal (Real.rpow_nonneg hu.le _)]

end QCalculus

/-! ### 4. Multivariate $q$-Normal and Student-$t$ Distributions -/

section QNormalAndStudentT

/-- Unnormalized density `exp_q(-(x - μ)ᵀ S⁻¹ (x - μ))` of a multivariate $q$-normal law. -/
def qNormalUnnormPDF {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℝ)
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  qExpReal q (-⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫)

/-- Definitional unfolding of `qNormalUnnormPDF`. -/
theorem qNormalUnnormPDF_def {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℝ)
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    qNormalUnnormPDF q μ S x = qExpReal q (-⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫) := by
  rfl

theorem qNormalUnnormPDF_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℝ)
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    0 ≤ qNormalUnnormPDF q μ S x := by
  rw [qNormalUnnormPDF_def]
  exact qExpReal_nonneg _ _

@[fun_prop]
theorem measurable_qNormalUnnormPDF {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℝ)
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    Measurable (qNormalUnnormPDF q μ S) := by
  rw [show qNormalUnnormPDF q μ S = fun x ↦ qExpReal q (-⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫)
    from funext (qNormalUnnormPDF_def q μ S)]
  refine (measurable_qExpReal q).comp ?_
  fun_prop

/-- Normalizing constant `C_q(S) = ∫ x, exp_q(-xᵀ S⁻¹ x) dx` of the $n$-variate $q$-normal
distribution. -/
def qNormalNormConst {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℝ)
    (S : Matrix ι ι ℝ) : ℝ :=
  ∫ x : EuclideanSpace ℝ ι, qNormalUnnormPDF q 0 S x

/-- Definitional unfolding of `qNormalNormConst`. -/
theorem qNormalNormConst_def {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℝ)
    (S : Matrix ι ι ℝ) :
    qNormalNormConst q S = ∫ x : EuclideanSpace ℝ ι, qNormalUnnormPDF q 0 S x := by
  rfl

theorem qNormalNormConst_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℝ)
    (S : Matrix ι ι ℝ) : 0 ≤ qNormalNormConst q S := by
  rw [qNormalNormConst_def]
  exact integral_nonneg (qNormalUnnormPDF_nonneg q 0 S)

/-- Multivariate $q$-normal probability density `(C_q(S))⁻¹ * exp_q(-(x - μ)ᵀ S⁻¹ (x - μ))`. -/
def qNormalPDFReal {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℝ)
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  (qNormalNormConst q S)⁻¹ * qNormalUnnormPDF q μ S x

/-- Definitional unfolding of `qNormalPDFReal`. -/
theorem qNormalPDFReal_def {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℝ)
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    qNormalPDFReal q μ S x = (qNormalNormConst q S)⁻¹ * qNormalUnnormPDF q μ S x := by
  rfl

theorem qNormalPDFReal_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℝ)
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    0 ≤ qNormalPDFReal q μ S x := by
  rw [qNormalPDFReal_def]
  exact mul_nonneg (inv_nonneg.mpr (qNormalNormConst_nonneg q S)) (qNormalUnnormPDF_nonneg q μ S x)

@[fun_prop]
theorem measurable_qNormalPDFReal {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℝ)
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    Measurable (qNormalPDFReal q μ S) := by
  rw [show qNormalPDFReal q μ S = fun x ↦ (qNormalNormConst q S)⁻¹ * qNormalUnnormPDF q μ S x
    from funext (qNormalPDFReal_def q μ S)]
  fun_prop

/-- Multivariate $q$-normal Borel measure `N_q(μ, S)` on `EuclideanSpace ℝ ι`. -/
def qNormalMeasure {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℝ)
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) : Measure (EuclideanSpace ℝ ι) :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (qNormalPDFReal q μ S x))

/-- Definitional unfolding of `qNormalMeasure`. -/
theorem qNormalMeasure_def {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℝ)
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    qNormalMeasure q μ S =
      volume.withDensity (fun x ↦ ENNReal.ofReal (qNormalPDFReal q μ S x)) := by
  rfl

/-- Scale-to-covariance denominator `2 + (n + 2)(1 - q)` appearing in `Cov(N_q(μ, S))`. -/
def qNormalCovDenom (n : ℕ) (q : ℝ) : ℝ :=
  2 + ((n : ℝ) + 2) * (1 - q)

/-- Definitional unfolding of `qNormalCovDenom`. -/
theorem qNormalCovDenom_def (n : ℕ) (q : ℝ) :
    qNormalCovDenom n q = 2 + ((n : ℝ) + 2) * (1 - q) := by
  rfl

theorem qNormalCovDenom_pos {n : ℕ} {q : ℝ} (hq : q < 1 + 2 / ((n : ℝ) + 2)) :
    0 < qNormalCovDenom n q := by
  rw [qNormalCovDenom_def]
  have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hmul : ((n : ℝ) + 2) * (q - 1) < 2 := by
    rw [← lt_div_iff₀' hden]
    linarith
  linarith

/-- Marginal shape index `1 + 2(q - 1) / (2 - (n - p)(q - 1))` of a $p$-dimensional block of an
$n$-variate $q$-normal vector. -/
def qNormalMarginalParam (n p : ℕ) (q : ℝ) : ℝ :=
  1 + 2 * (q - 1) / (2 - ((n : ℝ) - (p : ℝ)) * (q - 1))

/-- Definitional unfolding of `qNormalMarginalParam`. -/
theorem qNormalMarginalParam_def (n p : ℕ) (q : ℝ) :
    qNormalMarginalParam n p q = 1 + 2 * (q - 1) / (2 - ((n : ℝ) - (p : ℝ)) * (q - 1)) := by
  rfl

/-- Marginal scale factor `2 / (2 - (n - p)(q - 1))` multiplying `S₁₁` in the marginal law of an
$n$-variate $q$-normal distribution. -/
def qNormalMarginalScaleFactor (n p : ℕ) (q : ℝ) : ℝ :=
  2 / (2 - ((n : ℝ) - (p : ℝ)) * (q - 1))

/-- Definitional unfolding of `qNormalMarginalScaleFactor`. -/
theorem qNormalMarginalScaleFactor_def (n p : ℕ) (q : ℝ) :
    qNormalMarginalScaleFactor n p q = 2 / (2 - ((n : ℝ) - (p : ℝ)) * (q - 1)) := by
  rfl

/-- Exact Tsallis coupling parameter `\tilde{q} = -2(q - 1) / (2 + n(q - 1))` ensuring that a
$2n$-variate `(1 - \tilde{q})`-normal law has $n$-variate $q$-normal marginals and finite
`S_{1 + \tilde{q}}` entropy. -/
def correctedTildeQ (n : ℕ) (q : ℝ) : ℝ :=
  -2 * (q - 1) / (2 + (n : ℝ) * (q - 1))

/-- Definitional unfolding of `correctedTildeQ`. -/
theorem correctedTildeQ_def (n : ℕ) (q : ℝ) :
    correctedTildeQ n q = -2 * (q - 1) / (2 + (n : ℝ) * (q - 1)) := by
  rfl

/-- Unrepaired parameter `-2(q - 1) / (2 - n(q - 1))` with minus sign in the denominator. -/
def paperTildeQ (n : ℕ) (q : ℝ) : ℝ :=
  -2 * (q - 1) / (2 - (n : ℝ) * (q - 1))

/-- Definitional unfolding of `paperTildeQ`. -/
theorem paperTildeQ_def (n : ℕ) (q : ℝ) :
    paperTildeQ n q = -2 * (q - 1) / (2 - (n : ℝ) * (q - 1)) := by
  rfl

/-- Joint scale factor `γ = 2 / (2 + n(q - 1))` rescaling the joint `(1 - \tilde{q})`-normal block
matrix so its $n$-dimensional marginals match `N_q(μ₁, S₁)` and `N_q(μ₂, S₂)`. -/
def qNormalJointScaleFactor (n : ℕ) (q : ℝ) : ℝ :=
  2 / (2 + (n : ℝ) * (q - 1))

/-- Definitional unfolding of `qNormalJointScaleFactor`. -/
theorem qNormalJointScaleFactor_def (n : ℕ) (q : ℝ) :
    qNormalJointScaleFactor n q = 2 / (2 + (n : ℝ) * (q - 1)) := by
  rfl

/-- Multivariate Student-$t$ density with `ν` degrees of freedom, location `μ`, and scale matrix
`S`. -/
def studentTPDFReal {ι : Type*} [Fintype ι] [DecidableEq ι] (ν : ℝ)
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  let n : ℝ := Fintype.card ι
  Real.Gamma ((ν + n) / 2) / (Real.Gamma (ν / 2) * (ν * π) ^ (n / 2) * Real.sqrt S.det) *
    (1 + ν⁻¹ * ⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫) ^ (-(ν + n) / 2)

/-- Definitional unfolding of `studentTPDFReal`. -/
theorem studentTPDFReal_def {ι : Type*} [Fintype ι] [DecidableEq ι] (ν : ℝ)
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    studentTPDFReal ν μ S x =
      let n : ℝ := Fintype.card ι
      Real.Gamma ((ν + n) / 2) / (Real.Gamma (ν / 2) * (ν * π) ^ (n / 2) * Real.sqrt S.det) *
        (1 + ν⁻¹ * ⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫) ^ (-(ν + n) / 2) := by
  rfl

theorem studentTPDFReal_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {ν : ℝ} (hν : 0 < ν)
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) (x : EuclideanSpace ℝ ι) :
    0 ≤ studentTPDFReal ν μ S x := by
  rw [studentTPDFReal_def]
  have hn : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hg1 : 0 < Real.Gamma ((ν + Fintype.card ι) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hg2 : 0 < Real.Gamma (ν / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hquad : 0 ≤ ⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    change 0 ≤ (S⁻¹ *ᵥ (x - μ).ofLp) ⬝ᵥ (x - μ).ofLp
    rw [dotProduct_comm]
    simpa using hS.inv.posSemidef.dotProduct_mulVec_nonneg (x - μ).ofLp
  exact mul_nonneg (div_nonneg hg1.le (by positivity)) (Real.rpow_nonneg (by positivity) _)

@[fun_prop]
theorem measurable_studentTPDFReal {ι : Type*} [Fintype ι] [DecidableEq ι] (ν : ℝ)
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    Measurable (studentTPDFReal ν μ S) := by
  rw [show studentTPDFReal ν μ S = fun x ↦
    Real.Gamma ((ν + Fintype.card ι) / 2) /
      (Real.Gamma (ν / 2) * (ν * π) ^ ((Fintype.card ι : ℝ) / 2) * Real.sqrt S.det) *
      (1 + ν⁻¹ * ⟪x - μ, S⁻¹.toEuclideanLin (x - μ)⟫) ^ (-(ν + Fintype.card ι) / 2)
    from funext (studentTPDFReal_def ν μ S)]
  fun_prop

/-- Multivariate Student-$t$ Borel measure on `EuclideanSpace ℝ ι`. -/
def studentTMeasure {ι : Type*} [Fintype ι] [DecidableEq ι] (ν : ℝ)
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) : Measure (EuclideanSpace ℝ ι) :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (studentTPDFReal ν μ S x))

/-- Definitional unfolding of `studentTMeasure`. -/
theorem studentTMeasure_def {ι : Type*} [Fintype ι] [DecidableEq ι] (ν : ℝ)
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    studentTMeasure ν μ S =
      volume.withDensity (fun x ↦ ENNReal.ofReal (studentTPDFReal ν μ S x)) := by
  rfl

end QNormalAndStudentT

/-! ### 5. Tsallis Differential Entropy and Tsallis-Regularized Optimal Transport -/

section TsallisEntropy

/-- Continuous Tsallis differential entropy `S_q(p) = (q - 1)⁻¹ * (1 - ∫ p(x)^q dx)` for
`q ≠ 1`, agreeing with `-∫ p(x) log p(x) dx` at `q = 1`. -/
def tsallisDiffEntropy {X : Type*} [MeasureSpace X]
    (q : ℝ) (p : X → ℝ) : ℝ :=
  if q = 1 then -∫ x : X, p x * Real.log (p x)
  else (q - 1)⁻¹ * (1 - ∫ x : X, (p x) ^ q)

/-- Definitional unfolding of `tsallisDiffEntropy`. -/
theorem tsallisDiffEntropy_def {X : Type*} [MeasureSpace X]
    (q : ℝ) (p : X → ℝ) :
    tsallisDiffEntropy q p =
      if q = 1 then -∫ x : X, p x * Real.log (p x)
      else (q - 1)⁻¹ * (1 - ∫ x : X, (p x) ^ q) := by
  rfl

@[simp, grind =]
theorem tsallisDiffEntropy_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (p : E → ℝ) :
    tsallisDiffEntropy 1 p = InformationTheory.shannonDiffEntropy p := by
  simp [tsallisDiffEntropy_def]

theorem tsallisDiffEntropy_of_ne_one {X : Type*} [MeasureSpace X]
    {q : ℝ} (hq : q ≠ 1) (p : X → ℝ) :
    tsallisDiffEntropy q p = (q - 1)⁻¹ * (1 - ∫ x : X, (p x) ^ q) := by
  simp [tsallisDiffEntropy_def, hq]

/-- Order equivalence between `tsallisDiffEntropy` and `InformationTheory.renyiDiffEntropy`
for `α < 1` when `∫ f^α > 0` and `∫ g^α > 0`. -/
theorem tsallisDiffEntropy_le_iff_renyiDiffEntropy_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {α : ℝ} (hα1 : α < 1) {f g : E → ℝ}
    (hf : 0 < ∫ x : E, (f x) ^ α) (hg : 0 < ∫ x : E, (g x) ^ α) :
    tsallisDiffEntropy α f ≤ tsallisDiffEntropy α g ↔
      InformationTheory.renyiDiffEntropy α f ≤ InformationTheory.renyiDiffEntropy α g := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hα1' : α - 1 < 0 := sub_neg.mpr hα1
  rw [tsallisDiffEntropy_of_ne_one hα1.ne, tsallisDiffEntropy_of_ne_one hα1.ne,
    InformationTheory.renyiDiffEntropy_of_ne_one hα1.ne,
    InformationTheory.renyiDiffEntropy_of_ne_one hα1.ne]
  have hts : (α - 1)⁻¹ * (1 - ∫ x, (f x) ^ α) ≤ (α - 1)⁻¹ * (1 - ∫ x, (g x) ^ α) ↔
      ∫ x, (f x) ^ α ≤ ∫ x, (g x) ^ α := by
    rw [mul_le_mul_left_of_neg (inv_lt_zero.mpr hα1')]
    exact sub_le_sub_iff_left 1
  have hre : (1 - α)⁻¹ * Real.log (∫ x, (f x) ^ α) ≤ (1 - α)⁻¹ * Real.log (∫ x, (g x) ^ α) ↔
      ∫ x, (f x) ^ α ≤ ∫ x, (g x) ^ α := by
    rw [mul_le_mul_iff_of_pos_left (inv_pos.mpr h1α)]
    exact Real.log_le_log_iff hf hg
  exact hts.trans hre.symm

/-- Tsallis-regularized optimal transport objective for a coupling density `ρ`:
`∫ ‖x - y‖² ρ(x, y) dx dy - 2 λ S_{1 + qtilde}(ρ)`. -/
def tsallisOTDensityObj {ι : Type*} [Fintype ι] (qtilde lam : ℝ)
    (ρ : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ) : ℝ :=
  (∫ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι, ‖z.1 - z.2‖ ^ 2 * ρ z) -
    2 * lam * tsallisDiffEntropy (1 + qtilde) ρ

/-- Definitional unfolding of `tsallisOTDensityObj`. -/
theorem tsallisOTDensityObj_def {ι : Type*} [Fintype ι] (qtilde lam : ℝ)
    (ρ : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ) :
    tsallisOTDensityObj qtilde lam ρ =
      (∫ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι, ‖z.1 - z.2‖ ^ 2 * ρ z) -
        2 * lam * tsallisDiffEntropy (1 + qtilde) ρ := by
  rfl

/-- Measure-level Tsallis-regularized optimal transport objective on couplings `γ`, evaluating
`tsallisOTDensityObj` on the Lebesgue Radon--Nikodym density when `γ ≪ volume`, finite
second-moment cost holds, and `(rnDeriv)^(1 + qtilde)` is integrable, and `⊤` otherwise. -/
def tsallisOTPlanObj {ι : Type*} [Fintype ι] (qtilde lam : ℝ)
    (γ : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) : EReal :=
  let m : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) := volume
  let ρ : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ := fun z ↦ (γ.rnDeriv m z).toReal
  @ite EReal
    (γ ≪ m ∧ Integrable (fun z ↦ ‖z.1 - z.2‖ ^ 2 * ρ z) m ∧
      Integrable (fun z ↦ (ρ z) ^ (1 + qtilde)) m)
    (Classical.propDecidable _)
    (tsallisOTDensityObj qtilde lam ρ : EReal)
    ⊤

/-- Evaluation of `tsallisOTPlanObj` on a regular coupling with integrable cost and Tsallis
power. -/
theorem tsallisOTPlanObj_of_integrable {ι : Type*} [Fintype ι] (qtilde lam : ℝ)
    {γ : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)}
    (hac : γ ≪ (volume : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)))
    (hcost : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      ‖z.1 - z.2‖ ^ 2 * (γ.rnDeriv volume z).toReal) volume)
    (hrpow : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      ((γ.rnDeriv volume z).toReal) ^ (1 + qtilde)) volume) :
    tsallisOTPlanObj qtilde lam γ =
      (tsallisOTDensityObj qtilde lam (fun z ↦ (γ.rnDeriv volume z).toReal) : EReal) := by
  unfold tsallisOTPlanObj
  dsimp only
  split_ifs with h
  · rfl
  · exact absurd ⟨hac, hcost, hrpow⟩ h

/-- Evaluation of `tsallisOTPlanObj` to `⊤` when regularity or integrability fails. -/
theorem tsallisOTPlanObj_of_not_integrable {ι : Type*} [Fintype ι] (qtilde lam : ℝ)
    {γ : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)}
    (hnot : ¬ (γ ≪ (volume : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) ∧
      Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        ‖z.1 - z.2‖ ^ 2 * (γ.rnDeriv volume z).toReal) volume ∧
      Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        ((γ.rnDeriv volume z).toReal) ^ (1 + qtilde)) volume)) :
    tsallisOTPlanObj qtilde lam γ = ⊤ := by
  unfold tsallisOTPlanObj
  dsimp only
  split_ifs with h
  · exact absurd h hnot
  · rfl

/-- Tsallis-entropy-regularized optimal transport infimum `C_λ(P, Q)` over all couplings
`γ ∈ Π(P, Q)`. -/
def tsallisOTCost {ι : Type*} [Fintype ι] (qtilde lam : ℝ)
    (P Q : Measure (EuclideanSpace ℝ ι)) : EReal :=
  ⨅ (γ : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) (_ : TauCeti.IsCoupling γ P Q),
    tsallisOTPlanObj qtilde lam γ

/-- Definitional unfolding of `tsallisOTCost`. -/
theorem tsallisOTCost_def {ι : Type*} [Fintype ι] (qtilde lam : ℝ)
    (P Q : Measure (EuclideanSpace ℝ ι)) :
    tsallisOTCost qtilde lam P Q =
      ⨅ (γ : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) (_ : TauCeti.IsCoupling γ P Q),
        tsallisOTPlanObj qtilde lam γ := by
  rfl

end TsallisEntropy

/-! ### 6. Kantorovich Estimator, Dual Problem, Barycenters, and SPD Algorithms -/

section EstimatorDualAndSPD

/-- Entropy-regularized Kantorovich estimator `Q* = P ∗ N(0, (λ / 2) I)` given by convolving `P`
with an isotropic Gaussian measure of covariance `(λ / 2) I`. -/
def kantorovichEstimator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Measure (EuclideanSpace ℝ ι)) (lam : ℝ) : Measure (EuclideanSpace ℝ ι) :=
  Measure.conv P (multivariateGaussian 0 ((lam / 2) • (1 : Matrix ι ι ℝ)))

/-- Definitional unfolding of `kantorovichEstimator`. -/
theorem kantorovichEstimator_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Measure (EuclideanSpace ℝ ι)) (lam : ℝ) :
    kantorovichEstimator P lam =
      Measure.conv P (multivariateGaussian 0 ((lam / 2) • (1 : Matrix ι ι ℝ))) := by
  rfl

/-- Unshifted entropic dual functional
`∫ α dP + ∫ β dQ - λ ∫ exp((α(x) + β(y) - ‖x - y‖²) / λ) dx dy`, which omits `-1` inside the
exponential and equals `C_λ(P, Q) - λ`. -/
def paperEntropicDualObj {ι : Type*} [Fintype ι] (lam : ℝ)
    (P Q : Measure (EuclideanSpace ℝ ι))
    (α β : EuclideanSpace ℝ ι → ℝ) : ℝ :=
  (∫ x, α x ∂P) + (∫ y, β y ∂Q) -
    lam * ∫ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      Real.exp ((α z.1 + β z.2 - ‖z.1 - z.2‖ ^ 2) / lam)

/-- Definitional unfolding of `paperEntropicDualObj`. -/
theorem paperEntropicDualObj_def {ι : Type*} [Fintype ι] (lam : ℝ)
    (P Q : Measure (EuclideanSpace ℝ ι))
    (α β : EuclideanSpace ℝ ι → ℝ) :
    paperEntropicDualObj lam P Q α β =
      (∫ x, α x ∂P) + (∫ y, β y ∂Q) -
        lam * ∫ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
          Real.exp ((α z.1 + β z.2 - ‖z.1 - z.2‖ ^ 2) / lam) := by
  rfl

/-- Legendre--Fenchel entropic dual functional relative to Lebesgue measure:
`∫ α dP + ∫ β dQ - λ ∫ exp((α(x) + β(y) - ‖x - y‖²) / λ - 1) dx dy`. -/
def correctedEntropicDualObj {ι : Type*} [Fintype ι] (lam : ℝ)
    (P Q : Measure (EuclideanSpace ℝ ι))
    (α β : EuclideanSpace ℝ ι → ℝ) : ℝ :=
  (∫ x, α x ∂P) + (∫ y, β y ∂Q) -
    lam * ∫ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      Real.exp ((α z.1 + β z.2 - ‖z.1 - z.2‖ ^ 2) / lam - 1)

/-- Definitional unfolding of `correctedEntropicDualObj`. -/
theorem correctedEntropicDualObj_def {ι : Type*} [Fintype ι] (lam : ℝ)
    (P Q : Measure (EuclideanSpace ℝ ι))
    (α β : EuclideanSpace ℝ ι → ℝ) :
    correctedEntropicDualObj lam P Q α β =
      (∫ x, α x ∂P) + (∫ y, β y ∂Q) -
        lam * ∫ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
          Real.exp ((α z.1 + β z.2 - ‖z.1 - z.2‖ ^ 2) / lam - 1) := by
  rfl

/-- Exact offset relation between `paperEntropicDualObj` and `correctedEntropicDualObj`:
shifting `α` by `+ lam` adds `lam`. -/
theorem paperEntropicDualObj_eq_correctedEntropicDualObj_sub {ι : Type*} [Fintype ι]
    {lam : ℝ} (hlam : lam ≠ 0) {P Q : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure P] {α β : EuclideanSpace ℝ ι → ℝ} (hα : Integrable α P) :
    paperEntropicDualObj lam P Q α β =
      correctedEntropicDualObj lam P Q (fun x ↦ α x + lam) β - lam := by
  have hshift : ∀ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      (α z.1 + lam + β z.2 - ‖z.1 - z.2‖ ^ 2) / lam - 1 =
        (α z.1 + β z.2 - ‖z.1 - z.2‖ ^ 2) / lam := fun z ↦ by
    field_simp [hlam]
    ring
  rw [paperEntropicDualObj_def, correctedEntropicDualObj_def,
    integral_add hα (integrable_const lam), integral_const, probReal_univ, smul_eq_mul, one_mul]
  simp_rw [hshift]
  ring

/-- Shannon-entropic barycenter objective `∑ i, C_λ(P, Q_i)` over probability measures. -/
def shannonBarycenterCost {ι : Type*} [Fintype ι] {J : Type*} [Fintype J]
    (lam : ℝ) (Q : J → Measure (EuclideanSpace ℝ ι))
    (P : Measure (EuclideanSpace ℝ ι)) : EReal :=
  ∑ i : J, entropicOTCost (volume.prod volume) sqDistCost lam P (Q i)

/-- Definitional unfolding of `shannonBarycenterCost`. -/
theorem shannonBarycenterCost_def {ι : Type*} [Fintype ι] {J : Type*} [Fintype J]
    (lam : ℝ) (Q : J → Measure (EuclideanSpace ℝ ι))
    (P : Measure (EuclideanSpace ℝ ι)) :
    shannonBarycenterCost lam Q P =
      ∑ i : J, entropicOTCost (volume.prod volume) sqDistCost lam P (Q i) := by
  rfl

/-- Affine-invariant Riemannian inner product `g_X(Y, Z) = tr(Y X⁻¹ Z X⁻¹)` on `Sym_+(n)`. -/
def spdInnerProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X Y Z : Matrix ι ι ℝ) : ℝ :=
  (Y * X⁻¹ * Z * X⁻¹).trace

/-- Definitional unfolding of `spdInnerProduct`. -/
theorem spdInnerProduct_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X Y Z : Matrix ι ι ℝ) :
    spdInnerProduct X Y Z = (Y * X⁻¹ * Z * X⁻¹).trace := by
  rfl

/-- Symmetrized Euclidean matrix gradient `(1/2)(G + Gᵀ)` of `f : Matrix ι ι ℝ → ℝ` at `X`. -/
def matrixSymGrad {ι : Type*} [DecidableEq ι]
    (f : Matrix ι ι ℝ → ℝ) (X : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  let G : Matrix ι ι ℝ := Matrix.of fun i j ↦ fderiv ℝ f X (Matrix.single i j 1)
  (2⁻¹ : ℝ) • (G + Gᵀ)

/-- Definitional unfolding of `matrixSymGrad`. -/
theorem matrixSymGrad_def {ι : Type*} [DecidableEq ι]
    (f : Matrix ι ι ℝ → ℝ) (X : Matrix ι ι ℝ) :
    matrixSymGrad f X =
      let G : Matrix ι ι ℝ := Matrix.of fun i j ↦ fderiv ℝ f X (Matrix.single i j 1)
      (2⁻¹ : ℝ) • (G + Gᵀ) := by
  rfl

/-- Induced Riemannian gradient `grad f(X) = X (∂f/∂X) X` under `g_X`. -/
def spdGrad {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Matrix ι ι ℝ → ℝ) (X : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  X * matrixSymGrad f X * X

/-- Definitional unfolding of `spdGrad`. -/
theorem spdGrad_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Matrix ι ι ℝ → ℝ) (X : Matrix ι ι ℝ) :
    spdGrad f X = X * matrixSymGrad f X * X := by
  rfl

/-- Exponential retraction `exp_X(V) = X Exp(X⁻¹ V)` on `Sym_+(n)`. -/
def spdRetraction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X V : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  X * NormedSpace.exp (X⁻¹ * V)

/-- Definitional unfolding of `spdRetraction`. -/
theorem spdRetraction_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X V : Matrix ι ι ℝ) :
    spdRetraction X V = X * NormedSpace.exp (X⁻¹ * V) := by
  rfl

/-- Single Riemannian gradient update `X ↦ exp_X(η • grad f(X))` on positive definite matrices. -/
def spdGradUpdate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Matrix ι ι ℝ → ℝ) (η : ℝ) (X : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  spdRetraction X (η • spdGrad f X)

/-- Definitional unfolding of `spdGradUpdate`. -/
theorem spdGradUpdate_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Matrix ι ι ℝ → ℝ) (η : ℝ) (X : Matrix ι ι ℝ) :
    spdGradUpdate f η X = spdRetraction X (η • spdGrad f X) := by
  rfl

/-- Single Newton--Schulz matrix square-root update step. -/
def newtonSchulzStep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (YZ : Matrix ι ι ℝ × Matrix ι ι ℝ) : Matrix ι ι ℝ × Matrix ι ι ℝ :=
  let T : Matrix ι ι ℝ := (2⁻¹ : ℝ) • ((3 : ℝ) • (1 : Matrix ι ι ℝ) - YZ.2 * YZ.1)
  (YZ.1 * T, T * YZ.2)

/-- Definitional unfolding of `newtonSchulzStep`. -/
theorem newtonSchulzStep_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (YZ : Matrix ι ι ℝ × Matrix ι ι ℝ) :
    newtonSchulzStep YZ =
      let T : Matrix ι ι ℝ := (2⁻¹ : ℝ) • ((3 : ℝ) • (1 : Matrix ι ι ℝ) - YZ.2 * YZ.1)
      (YZ.1 * T, T * YZ.2) := by
  rfl

/-- Scaled Newton--Schulz iteration `(Y_k, Z_k)` starting from `Y_0 = ((1 + eps) ‖A‖)⁻¹ • A`
and `Z_0 = 1`. -/
def newtonSchulzIter {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (eps : ℝ) : ℕ → Matrix ι ι ℝ × Matrix ι ι ℝ
  | 0 => (((1 + eps) * ‖A‖)⁻¹ • A, 1)
  | k + 1 => newtonSchulzStep (newtonSchulzIter A eps k)

@[simp]
theorem newtonSchulzIter_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (eps : ℝ) :
    newtonSchulzIter A eps 0 = (((1 + eps) * ‖A‖)⁻¹ • A, 1) := by
  rfl

@[simp]
theorem newtonSchulzIter_succ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (eps : ℝ) (k : ℕ) :
    newtonSchulzIter A eps (k + 1) = newtonSchulzStep (newtonSchulzIter A eps k) := by
  rfl

/-- Rescaled Newton--Schulz square-root approximant `√((1 + eps) ‖A‖) • Y_k`. -/
def newtonSchulzApprox {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (eps : ℝ) (k : ℕ) : Matrix ι ι ℝ :=
  Real.sqrt ((1 + eps) * ‖A‖) • (newtonSchulzIter A eps k).1

/-- Definitional unfolding of `newtonSchulzApprox`. -/
theorem newtonSchulzApprox_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (eps : ℝ) (k : ℕ) :
    newtonSchulzApprox A eps k = Real.sqrt ((1 + eps) * ‖A‖) • (newtonSchulzIter A eps k).1 := by
  rfl

end EstimatorDualAndSPD

end Papers.arxiv_2012_10623
