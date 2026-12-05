/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swapnil Yadav, Kazi Alam, K. A. Muttalib,
   Dong Wang, "Nonmonotonic confining potential and eigenvalue density transition for
   generalized random matrix model", arXiv:2010.08856 (v1), https://arxiv.org/abs/2010.08856v1,
   DOI: https://doi.org/10.1103/PhysRevE.103.042137. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.LogarithmicPotential.Energy
public import PaperLib.Probability.FreeProbability.BooleanConvolution.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Support

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Core Definitions for the $\gamma$-Ensemble and Riemann--Hilbert Formalism

Core definitions, canonical measure-theoretic setups, and basic identities for the
$\gamma$-ensembles of Yadav--Alam--Muttalib--Wang (`arXiv:2010.08856v1`).

## Main declarations

* `gammaEnsembleWeight`, `gammaEnsembleJPD`, `laguerreBetaJPD`: unnormalized joint
  probability densities of the $\gamma$-ensemble (Eq. (1.1)) and Laguerre $\beta$-ensemble
  (Eq. (A1)).
* `channelConductance`, `channelConductanceDensity`, `totalConductance`,
  `conductanceDistribution`: dimensionless channel conductance (Eq. (1.2)) and conductance
  distribution (Eq. (6.1)).
* `gammaLogEnergy`, `gammaELPotential`, `SatisfiesGammaEL`: logarithmic energy functional and
  Euler--Lagrange variational conditions (Eqs. (2.1)--(2.2)).
* `hardEdgeJoukowsky`, `hardEdgeEndpoint`, `hardEdgeContourRadius`, `hardEdgeContourUpperPoint`,
  `hardEdgeContourPoint`: hard-edge Joukowsky transformation and contour parametrization
  (Eqs. (2.3)--(2.4)).
* `softEdgeJoukowsky`, `softEdgeContourX`, `softEdgeContourY`, `softEdgeContourYPrinted`,
  `softEdgeContourQuadratic`, `softEdgeContourQuadraticPrinted`: soft-edge Joukowsky map and
  contour equations (Eqs. (B1)--(B3)).
* `stieltjesTransform`, `thetaStieltjesTransform`, `contourCauchyIntegral`, `hardEdgeKernelPhi`,
  `hardEdgeKernelChi`, `integralEqRHSOp`, `hardEdgeIntegralRHSOp`, `integralEqRHSPrinted`,
  `hardEdgeIntegralRHSPrinted`, `densityInversionOp`, `hardEdgeDensityOp`,
  `densityInversionPrinted`, `hardEdgeDensityPrinted`, `cauchyPVIntegral`,
  `densityInversionPVOp`, `hardEdgeDensityPVOp`, `densityInversionPrintedPV`,
  `hardEdgeDensityPrintedPV`: complex transforms (Eq. (2.5)), Cauchy contour and symmetric
  principal-value operators, and both repaired and literal printed forms of the integral and
  density equations (Eqs. (2.14)--(2.17), (B13)--(B16)).

## Source correspondence (`betaensembles_version3.tex`, `arXiv:2010.08856v1`)

* : `gammaEnsembleWeight`, `gammaEnsembleJPD`.
* : `channelConductance`, `channelConductanceDensity`.
* Section 2, Eq. (2.1) and  (Eq. (2.2)): `gammaLogEnergy`,
  `gammaELPotential`, `SatisfiesGammaEL`.
* , : `hardEdgeJoukowsky`,
  `hardEdgeEndpoint`, `hardEdgeContourRadius`, `hardEdgeContourPoint`.
* , , ,
  : `hardEdgeKernelPhi`, `hardEdgeKernelChi`, `integralEqRHSOp`,
  `hardEdgeIntegralRHSOp`, `integralEqRHSPrinted`, `hardEdgeIntegralRHSPrinted`,
  `densityInversionOp`, `hardEdgeDensityOp`, `densityInversionPrinted`, `hardEdgeDensityPrinted`,
  `cauchyPVIntegral`, `densityInversionPVOp`, `hardEdgeDensityPVOp`, `densityInversionPrintedPV`,
  `hardEdgeDensityPrintedPV`.
* : `laguerreBetaJPD`, `gammaEnsembleJPD_theta_one`.
* , : `softEdgeJoukowsky`,
  `softEdgeContourX`, `softEdgeContourY`, `softEdgeContourYPrinted`,
  `softEdgeContourQuadratic`, `softEdgeContourQuadraticPrinted`.
-/

public section

noncomputable section

open Complex MeasureTheory PaperLib Real Set
open scoped ComplexConjugate

namespace Papers.arxiv_2010_08856

/-! ### 1. Ensemble Joint Probability Densities and Channel Conductance -/

/-- Boltzmann single-particle weight `w(x) = exp(-N * V x)`. -/
def gammaEnsembleWeight (N : ℕ) (V : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (-(N : ℝ) * V x)

/-- Definitional expansion of `gammaEnsembleWeight`. -/
theorem gammaEnsembleWeight_def (N : ℕ) (V : ℝ → ℝ) (x : ℝ) :
    gammaEnsembleWeight N V x = Real.exp (-(N : ℝ) * V x) := by
  rfl

/-- Unnormalized joint probability density of the $N$-particle $\gamma$-ensemble with interaction
exponent $\theta$ and coupling $\gamma$ on configurations `x : Fin N → ℝ`. -/
def gammaEnsembleJPD (N : ℕ) (V : ℝ → ℝ) (θ γ : ℝ) (x : Fin N → ℝ) : ℝ :=
  (∏ i : Fin N, gammaEnsembleWeight N V (x i)) *
    ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |x i - x j| * |x i ^ θ - x j ^ θ| ^ γ

/-- Definitional expansion of `gammaEnsembleJPD`. -/
theorem gammaEnsembleJPD_def (N : ℕ) (V : ℝ → ℝ) (θ γ : ℝ) (x : Fin N → ℝ) :
    gammaEnsembleJPD N V θ γ x =
      (∏ i : Fin N, gammaEnsembleWeight N V (x i)) *
        ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |x i - x j| * |x i ^ θ - x j ^ θ| ^ γ := by
  rfl

/-- Unnormalized joint probability density of the Laguerre $\beta$-ensemble with linear potential
`V(x) = (β / 2) * x`. -/
def laguerreBetaJPD (N : ℕ) (β : ℝ) (x : Fin N → ℝ) : ℝ :=
  (∏ i : Fin N, Real.exp (-(N : ℝ) * (β / 2) * x i)) *
    ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ β

/-- Definitional expansion of `laguerreBetaJPD`. -/
theorem laguerreBetaJPD_def (N : ℕ) (β : ℝ) (x : Fin N → ℝ) :
    laguerreBetaJPD N β x =
      (∏ i : Fin N, Real.exp (-(N : ℝ) * (β / 2) * x i)) *
        ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ β := by
  rfl

/-- Specialization of `gammaEnsembleJPD` at $\theta = 1$, $V(x) = \frac{1 + \gamma}{2} x$, and
$\beta = 1 + \gamma$ coincides identically with `laguerreBetaJPD N (1 + γ)`. -/
theorem gammaEnsembleJPD_theta_one (N : ℕ) {γ : ℝ} (hγ : 0 < γ) (x : Fin N → ℝ) :
    gammaEnsembleJPD N (fun t ↦ (1 + γ) / 2 * t) 1 γ x = laguerreBetaJPD N (1 + γ) x := by
  simp only [gammaEnsembleJPD_def, laguerreBetaJPD_def, gammaEnsembleWeight_def, rpow_one]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    ring_nf
  · refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    have hnonneg : 0 ≤ |x i - x j| := abs_nonneg _
    rw [← Real.rpow_one_add' hnonneg (by linarith)]

/-- Unnormalized $\gamma$-ensemble JPD is nonnegative on all configurations. -/
theorem gammaEnsembleJPD_nonneg (N : ℕ) (V : ℝ → ℝ) (θ γ : ℝ) (x : Fin N → ℝ) :
    0 ≤ gammaEnsembleJPD N V θ γ x := by
  rw [gammaEnsembleJPD_def]
  refine mul_nonneg (Finset.prod_nonneg fun i _ ↦ (Real.exp_pos _).le) ?_
  refine Finset.prod_nonneg fun i _ ↦ Finset.prod_nonneg fun j _ ↦ ?_
  exact mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (abs_nonneg _) γ)

/-- Unnormalized Laguerre $\beta$-ensemble JPD is nonnegative on all configurations. -/
theorem laguerreBetaJPD_nonneg (N : ℕ) (β : ℝ) (x : Fin N → ℝ) :
    0 ≤ laguerreBetaJPD N β x := by
  rw [laguerreBetaJPD_def]
  refine mul_nonneg (Finset.prod_nonneg fun i _ ↦ (Real.exp_pos _).le) ?_
  exact Finset.prod_nonneg fun i _ ↦ Finset.prod_nonneg fun j _ ↦
    Real.rpow_nonneg (abs_nonneg _) β

/-- Conductance kernel `(cosh (√x))⁻²` appearing in the Landauer channel conductance formula. -/
def conductanceKernel (x : ℝ) : ℝ :=
  (Real.cosh (Real.sqrt x))⁻¹ ^ 2

/-- Definitional expansion of `conductanceKernel`. -/
theorem conductanceKernel_def (x : ℝ) :
    conductanceKernel x = (Real.cosh (Real.sqrt x))⁻¹ ^ 2 := by
  rfl

@[simp]
theorem conductanceKernel_nonneg (x : ℝ) : 0 ≤ conductanceKernel x := by
  rw [conductanceKernel_def]
  positivity

theorem conductanceKernel_le_one (x : ℝ) : conductanceKernel x ≤ 1 := by
  rw [conductanceKernel_def]
  have h1 : 1 ≤ Real.cosh (Real.sqrt x) := Real.one_le_cosh _
  have hinv : (Real.cosh (Real.sqrt x))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  nlinarith [inv_nonneg.mpr (zero_le_one.trans h1)]

theorem conductanceKernel_antitoneOn : AntitoneOn conductanceKernel (Set.Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  simp only [conductanceKernel_def]
  have hsq : Real.sqrt x ≤ Real.sqrt y := Real.sqrt_le_sqrt hxy
  have hcosh : Real.cosh (Real.sqrt x) ≤ Real.cosh (Real.sqrt y) :=
    Real.cosh_le_cosh.mpr (by simpa [abs_of_nonneg (Real.sqrt_nonneg _)] using hsq)
  have hpos : 0 < Real.cosh (Real.sqrt x) := Real.cosh_pos _
  have hinv : (Real.cosh (Real.sqrt y))⁻¹ ≤ (Real.cosh (Real.sqrt x))⁻¹ :=
    (inv_le_inv₀ (Real.cosh_pos _) hpos).mpr hcosh
  have hnonneg : 0 ≤ (Real.cosh (Real.sqrt y))⁻¹ := inv_nonneg.mpr (Real.cosh_pos _).le
  exact pow_le_pow_left₀ hnonneg hinv 2

/-- Dimensionless average conductance per channel `g_channel` for a measure `μ` on `[0, ∞)`. -/
def channelConductance (μ : Measure ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), conductanceKernel x ∂μ

/-- Definitional expansion of `channelConductance`. -/
theorem channelConductance_def (μ : Measure ℝ) :
    channelConductance μ = ∫ x in Set.Ioi (0 : ℝ), conductanceKernel x ∂μ := by
  rfl

/-- Dimensionless average conductance per channel for a density `σ : ℝ → ℝ` on `(0, ∞)`. -/
def channelConductanceDensity (σ : ℝ → ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), σ x * conductanceKernel x

/-- Definitional expansion of `channelConductanceDensity`. -/
theorem channelConductanceDensity_def (σ : ℝ → ℝ) :
    channelConductanceDensity σ = ∫ x in Set.Ioi (0 : ℝ), σ x * conductanceKernel x := by
  rfl

/-- Total conductance `∑ a, (cosh √(x a))⁻²` of an $N$-channel eigenvalue configuration. -/
def totalConductance {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  ∑ a : Fin N, conductanceKernel (x a)

/-- Definitional expansion of `totalConductance`. -/
theorem totalConductance_def {N : ℕ} (x : Fin N → ℝ) :
    totalConductance x = ∑ a : Fin N, conductanceKernel (x a) := by
  rfl

/-- Pushforward distribution of total conductance under an $N$-particle ensemble law `μN`. -/
def conductanceDistribution {N : ℕ} (μN : Measure (Fin N → ℝ)) : Measure ℝ :=
  μN.map totalConductance

/-- Definitional expansion of `conductanceDistribution`. -/
theorem conductanceDistribution_def {N : ℕ} (μN : Measure (Fin N → ℝ)) :
    conductanceDistribution μN = μN.map totalConductance := by
  rfl

theorem channelConductance_nonneg (μ : Measure ℝ) : 0 ≤ channelConductance μ := by
  rw [channelConductance_def]
  exact integral_nonneg fun x ↦ conductanceKernel_nonneg x

theorem channelConductance_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    channelConductance μ ≤ 1 := by
  rw [channelConductance_def]
  have hint : Integrable conductanceKernel (μ.restrict (Set.Ioi 0)) := by
    refine Integrable.of_bound ?_ 1 ?_
    · refine Continuous.aestronglyMeasurable ?_
      change Continuous fun x : ℝ ↦ (Real.cosh (Real.sqrt x))⁻¹ ^ 2
      exact ((Real.continuous_cosh.comp Real.continuous_sqrt).inv₀
        fun x ↦ (Real.cosh_pos _).ne').pow 2
    · filter_upwards with x
      rw [Real.norm_of_nonneg (conductanceKernel_nonneg x)]
      exact conductanceKernel_le_one x
  calc
    ∫ x in Set.Ioi (0 : ℝ), conductanceKernel x ∂μ
        ≤ ∫ _ in Set.Ioi (0 : ℝ), (1 : ℝ) ∂μ :=
          integral_mono hint (integrable_const 1) fun x ↦ conductanceKernel_le_one x
    _ = (μ.restrict (Set.Ioi 0)).real Set.univ := by simp
    _ ≤ μ.real Set.univ := by
          simp only [measureReal_def]
          exact ENNReal.toReal_mono (measure_ne_top μ _) (Measure.restrict_le_self _)
    _ = 1 := by simp

/-! ### 2. Logarithmic Energy Functional and Euler--Lagrange Conditions -/

/-- Logarithmic energy functional of the $\gamma$-ensemble (Section 2, Eq. (2.1)). -/
def gammaLogEnergy (V : ℝ → ℝ) (θ γ : ℝ) (μ : Measure ℝ) : ℝ :=
  (1 / 2 : ℝ) * MeasureTheory.logEnergy μ +
    (γ / 2) * (∫ x, ∫ y, (-Real.log |x ^ θ - y ^ θ|) ∂μ ∂μ) +
    ∫ x, V x ∂μ

/-- Definitional expansion of `gammaLogEnergy`. -/
theorem gammaLogEnergy_def (V : ℝ → ℝ) (θ γ : ℝ) (μ : Measure ℝ) :
    gammaLogEnergy V θ γ μ =
      (1 / 2 : ℝ) * (∫ x, ∫ y, (-Real.log |x - y|) ∂μ ∂μ) +
        (γ / 2) * (∫ x, ∫ y, (-Real.log |x ^ θ - y ^ θ|) ∂μ ∂μ) +
        ∫ x, V x ∂μ := by
  simp only [gammaLogEnergy, MeasureTheory.logEnergy_def, MeasureTheory.logMutualEnergy_def,
    MeasureTheory.logPotential_def, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

/-- Effective logarithmic interaction potential `∫ ln|x - y| dμ(y) + γ ∫ ln|x^θ - y^θ| dμ(y)`
entering the Euler--Lagrange equation (Eq. (2.2)). -/
def gammaELPotential (θ γ : ℝ) (μ : Measure ℝ) (x : ℝ) : ℝ :=
  -MeasureTheory.logPotential μ (x : ℂ) + γ * ∫ y, Real.log |x ^ θ - y ^ θ| ∂μ

/-- Definitional expansion of `gammaELPotential`. -/
theorem gammaELPotential_def (θ γ : ℝ) (μ : Measure ℝ) (x : ℝ) :
    gammaELPotential θ γ μ x =
      (∫ y, Real.log |x - y| ∂μ) + γ * ∫ y, Real.log |x ^ θ - y ^ θ| ∂μ := by
  simp only [gammaELPotential, MeasureTheory.logPotential_def, ← integral_neg, neg_neg,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

/-- Euler--Lagrange variational condition on a domain `S ⊆ [0, ∞)` (Eq. (2.2)): equality `= ℓ` on
the support of `μ` and inequality `≤ ℓ` outside the support within `S`. -/
def SatisfiesGammaEL (V : ℝ → ℝ) (θ γ ℓ : ℝ) (μ : Measure ℝ) (S : Set ℝ) : Prop :=
  (∀ x ∈ μ.support, gammaELPotential θ γ μ x - V x = ℓ) ∧
    (∀ x ∈ S \ μ.support, gammaELPotential θ γ μ x - V x ≤ ℓ)

/-- Strict-outside variant of the Euler--Lagrange variational condition (Eq. (2.2)). -/
def SatisfiesGammaELStrict (V : ℝ → ℝ) (θ γ ℓ : ℝ) (μ : Measure ℝ) (S : Set ℝ) : Prop :=
  (∀ x ∈ μ.support, gammaELPotential θ γ μ x - V x = ℓ) ∧
    (∀ x ∈ S \ μ.support, gammaELPotential θ γ μ x - V x < ℓ)

theorem SatisfiesGammaELStrict.to_nonStrict {V : ℝ → ℝ} {θ γ ℓ : ℝ} {μ : Measure ℝ}
    {S : Set ℝ} (h : SatisfiesGammaELStrict V θ γ ℓ μ S) :
    SatisfiesGammaEL V θ γ ℓ μ S :=
  ⟨h.1, fun x hx ↦ (h.2 x hx).le⟩

/-- Characterization of `SatisfiesGammaEL`. -/
@[simp]
theorem satisfiesGammaEL_iff {V : ℝ → ℝ} {θ γ ℓ : ℝ} {μ : Measure ℝ} {S : Set ℝ} :
    SatisfiesGammaEL V θ γ ℓ μ S ↔
      (∀ x ∈ μ.support, gammaELPotential θ γ μ x - V x = ℓ) ∧
        (∀ x ∈ S \ μ.support, gammaELPotential θ γ μ x - V x ≤ ℓ) :=
  Iff.rfl

/-- Characterization of `SatisfiesGammaELStrict`. -/
@[simp]
theorem satisfiesGammaELStrict_iff {V : ℝ → ℝ} {θ γ ℓ : ℝ} {μ : Measure ℝ} {S : Set ℝ} :
    SatisfiesGammaELStrict V θ γ ℓ μ S ↔
      (∀ x ∈ μ.support, gammaELPotential θ γ μ x - V x = ℓ) ∧
        (∀ x ∈ S \ μ.support, gammaELPotential θ γ μ x - V x < ℓ) :=
  Iff.rfl

/-! ### 3. Hard-Edge and Soft-Edge Joukowsky Maps and Contours -/

/-- Hard-edge Joukowsky transformation `J_c(s) = c (s + 1) ((s + 1) / s)^(1/θ)` (Eq. (2.3)). -/
def hardEdgeJoukowsky (c θ : ℝ) (s : ℂ) : ℂ :=
  (c : ℂ) * (s + 1) * ((s + 1) / s) ^ ((1 : ℂ) / (θ : ℂ))

/-- Definitional expansion of `hardEdgeJoukowsky`. -/
theorem hardEdgeJoukowsky_def (c θ : ℝ) (s : ℂ) :
    hardEdgeJoukowsky c θ s =
      (c : ℂ) * (s + 1) * ((s + 1) / s) ^ ((1 : ℂ) / (θ : ℂ)) := by
  rfl

/-- Right hard-edge endpoint `b(c, θ) = c ((θ + 1) / θ) (θ + 1)^(1/θ) = J_c(1/θ)`. -/
def hardEdgeEndpoint (c θ : ℝ) : ℝ :=
  c * ((θ + 1) / θ) * (θ + 1) ^ (1 / θ)

/-- Definitional expansion of `hardEdgeEndpoint`. -/
theorem hardEdgeEndpoint_def (c θ : ℝ) :
    hardEdgeEndpoint c θ = c * ((θ + 1) / θ) * (θ + 1) ^ (1 / θ) := by
  rfl

/-- Polar radius `r(φ)` of the hard-edge Joukowsky contour `ν` (Eq. (2.4)). -/
def hardEdgeContourRadius (θ φ : ℝ) : ℝ :=
  Real.tan (φ / (1 + θ)) / (Real.sin φ - Real.cos φ * Real.tan (φ / (1 + θ)))

/-- Definitional expansion of `hardEdgeContourRadius`. -/
theorem hardEdgeContourRadius_def (θ φ : ℝ) :
    hardEdgeContourRadius θ φ =
      Real.tan (φ / (1 + θ)) / (Real.sin φ - Real.cos φ * Real.tan (φ / (1 + θ))) := by
  rfl

/-- Literal polar point `r(φ) exp(i φ)` using Eq. (2.4) directly for any angle `φ`. -/
def hardEdgeContourUpperPoint (θ φ : ℝ) : ℂ :=
  (hardEdgeContourRadius θ φ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))

/-- Definitional expansion of `hardEdgeContourUpperPoint`. -/
theorem hardEdgeContourUpperPoint_def (θ φ : ℝ) :
    hardEdgeContourUpperPoint θ φ =
      (hardEdgeContourRadius θ φ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) := by
  rfl

/-- Conjugate-symmetric hard-edge contour parameterization `r(|φ|) exp(i φ)` for
`φ ∈ (-π, π) \ {0}`, tracing `ν₁` for `φ ∈ (0, π)` and `ν₂ = conj(ν₁)` for `φ ∈ (-π, 0)`. -/
def hardEdgeContourPoint (θ φ : ℝ) : ℂ :=
  (hardEdgeContourRadius θ |φ| : ℂ) * Complex.exp (Complex.I * (φ : ℂ))

/-- Definitional expansion of `hardEdgeContourPoint`. -/
theorem hardEdgeContourPoint_def (θ φ : ℝ) :
    hardEdgeContourPoint θ φ =
      (hardEdgeContourRadius θ |φ| : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) := by
  rfl

/-- Soft-edge Joukowsky transformation `J_{c₁,c₀}(s) = (c₁ s + c₀) ((s + 1) / s)^(1/θ)`
(Eq. (B1)). -/
def softEdgeJoukowsky (c₁ c₀ θ : ℝ) (s : ℂ) : ℂ :=
  ((c₁ : ℂ) * s + (c₀ : ℂ)) * ((s + 1) / s) ^ ((1 : ℂ) / (θ : ℂ))

/-- Definitional expansion of `softEdgeJoukowsky`. -/
theorem softEdgeJoukowsky_def (c₁ c₀ θ : ℝ) (s : ℂ) :
    softEdgeJoukowsky c₁ c₀ θ s =
      ((c₁ : ℂ) * s + (c₀ : ℂ)) * ((s + 1) / s) ^ ((1 : ℂ) / (θ : ℂ)) := by
  rfl

/-- Real part `x(φ)` of `(r exp(i φ) - 1)⁻¹` for the soft-edge contour (Eq. (B2)). -/
def softEdgeContourX (r φ : ℝ) : ℝ :=
  (r * Real.cos φ - 1) / (r ^ 2 - 2 * r * Real.cos φ + 1)

/-- Definitional expansion of `softEdgeContourX`. -/
theorem softEdgeContourX_def (r φ : ℝ) :
    softEdgeContourX r φ = (r * Real.cos φ - 1) / (r ^ 2 - 2 * r * Real.cos φ + 1) := by
  rfl

/-- Repaired imaginary part `y(φ) = -r sin(φ) / (r² - 2 r cos(φ) + 1)` of `(r exp(i φ) - 1)⁻¹`
(repairing the extra `-1` in Eq. (B2)). -/
def softEdgeContourY (r φ : ℝ) : ℝ :=
  (-r * Real.sin φ) / (r ^ 2 - 2 * r * Real.cos φ + 1)

/-- Definitional expansion of `softEdgeContourY`. -/
theorem softEdgeContourY_def (r φ : ℝ) :
    softEdgeContourY r φ = (-r * Real.sin φ) / (r ^ 2 - 2 * r * Real.cos φ + 1) := by
  rfl

/-- Literal printed expression `y(φ) = (-r sin(φ) - 1) / (r² - 2 r cos(φ) + 1)` from
Eq. (B2), recorded for counterexample verification. -/
def softEdgeContourYPrinted (r φ : ℝ) : ℝ :=
  (-r * Real.sin φ - 1) / (r ^ 2 - 2 * r * Real.cos φ + 1)

/-- Definitional expansion of `softEdgeContourYPrinted`. -/
theorem softEdgeContourYPrinted_def (r φ : ℝ) :
    softEdgeContourYPrinted r φ = (-r * Real.sin φ - 1) / (r ^ 2 - 2 * r * Real.cos φ + 1) := by
  rfl

/-- Repaired quadratic equation satisfied by `r(φ) = |(s + 1) / s|` on the soft-edge contour
(repairing the missing `c₁ / c₀` factor in Eq. (B3)). -/
def softEdgeContourQuadratic (c₁ c₀ θ φ r : ℝ) : ℝ :=
  r ^ 2 +
    ((c₁ / c₀) * Real.cos φ - (c₁ / c₀) * (Real.sin φ / Real.tan (φ / θ)) - 2 * Real.cos φ) * r +
    (1 - c₁ / c₀)

/-- Definitional expansion of `softEdgeContourQuadratic`. -/
theorem softEdgeContourQuadratic_def (c₁ c₀ θ φ r : ℝ) :
    softEdgeContourQuadratic c₁ c₀ θ φ r =
      r ^ 2 +
        ((c₁ / c₀) * Real.cos φ - (c₁ / c₀) * (Real.sin φ / Real.tan (φ / θ)) -
          2 * Real.cos φ) * r +
        (1 - c₁ / c₀) := by
  rfl

/-- Literal printed quadratic polynomial from Eq. (B3), recorded for counterexample verification. -/
def softEdgeContourQuadraticPrinted (c₁ c₀ θ φ r : ℝ) : ℝ :=
  r ^ 2 +
    ((c₁ / c₀) * Real.cos φ - Real.sin φ / Real.tan (φ / θ) - 2 * Real.cos φ) * r +
    (1 - c₁ / c₀)

/-- Definitional expansion of `softEdgeContourQuadraticPrinted`. -/
theorem softEdgeContourQuadraticPrinted_def (c₁ c₀ θ φ r : ℝ) :
    softEdgeContourQuadraticPrinted c₁ c₀ θ φ r =
      r ^ 2 +
        ((c₁ / c₀) * Real.cos φ - Real.sin φ / Real.tan (φ / θ) - 2 * Real.cos φ) * r +
        (1 - c₁ / c₀) := by
  rfl

/-! ### 4. Complex Transforms, Cauchy Contours, and Integral/Density Operators -/

/-- Stieltjes-type complex transform `G(z) = ∫ (z - x)⁻¹ dμ(x)` (derivative of `g(z)` in
Eq. (2.5)), defined via `ProbabilityTheory.cauchyTransform`
(`-MeasureTheory.resolventTransform`). -/
def stieltjesTransform (μ : Measure ℝ) (z : ℂ) : ℂ :=
  ProbabilityTheory.cauchyTransform μ z

/-- Canonical equality between `stieltjesTransform` and `ProbabilityTheory.cauchyTransform`. -/
theorem stieltjesTransform_eq_cauchyTransform (μ : Measure ℝ) (z : ℂ) :
    stieltjesTransform μ z = ProbabilityTheory.cauchyTransform μ z := by
  rfl

/-- Canonical equality between `stieltjesTransform` and `-MeasureTheory.resolventTransform`. -/
theorem stieltjesTransform_eq_neg_resolventTransform (μ : Measure ℝ) (z : ℂ) :
    stieltjesTransform μ z = -MeasureTheory.resolventTransform μ z :=
  ProbabilityTheory.cauchyTransform_def μ z

/-- Definitional expansion of `stieltjesTransform` as an integral. -/
theorem stieltjesTransform_def (μ : Measure ℝ) (z : ℂ) :
    stieltjesTransform μ z = ∫ x, (z - (x : ℂ))⁻¹ ∂μ :=
  ProbabilityTheory.cauchyTransform_eq_integral μ z

/-- Deformed Stieltjes transform `G̃(z) = ∫ θ z^(θ - 1) / (z^θ - x^θ) dμ(x)` (derivative of `g̃(z)`
in Eq. (2.5)). -/
def thetaStieltjesTransform (θ : ℝ) (μ : Measure ℝ) (z : ℂ) : ℂ :=
  ∫ x, ((θ : ℂ) * z ^ ((θ : ℂ) - 1)) / (z ^ (θ : ℂ) - (x : ℂ) ^ (θ : ℂ)) ∂μ

/-- Definitional expansion of `thetaStieltjesTransform`. -/
theorem thetaStieltjesTransform_def (θ : ℝ) (μ : Measure ℝ) (z : ℂ) :
    thetaStieltjesTransform θ μ z =
      ∫ x, ((θ : ℂ) * z ^ ((θ : ℂ) - 1)) / (z ^ (θ : ℂ) - (x : ℂ) ^ (θ : ℂ)) ∂μ := by
  rfl

/-- Parameterized Cauchy integral `(2 π i)⁻¹ ∫_a^b φ(γ(t)) γ'(t) / (γ(t) - s) dt`. -/
def contourCauchyIntegral (γ : ℝ → ℂ) (a b : ℝ) (φ : ℂ → ℂ) (s : ℂ) : ℂ :=
  (2 * Real.pi * Complex.I)⁻¹ * ∫ t in a..b, φ (γ t) * deriv γ t / (γ t - s)

/-- Definitional expansion of `contourCauchyIntegral`. -/
theorem contourCauchyIntegral_def (γ : ℝ → ℂ) (a b : ℝ) (φ : ℂ → ℂ) (s : ℂ) :
    contourCauchyIntegral γ a b φ s =
      (2 * Real.pi * Complex.I)⁻¹ * ∫ t in a..b, φ (γ t) * deriv γ t / (γ t - s) := by
  rfl

/-- Integral-equation kernel `φ(x, y)` built from the upper inverse Joukowsky branch `h`
(Eq. (2.15) and Eq. (B14)). -/
def hardEdgeKernelPhi (h : ℝ → ℂ) (x y : ℝ) : ℝ :=
  (((h y - starRingEnd ℂ (h x))⁻¹ + (starRingEnd ℂ (h y) - starRingEnd ℂ (h x))⁻¹) *
    deriv (fun u ↦ starRingEnd ℂ (h u)) x).im

/-- Definitional expansion of `hardEdgeKernelPhi`. -/
theorem hardEdgeKernelPhi_def (h : ℝ → ℂ) (x y : ℝ) :
    hardEdgeKernelPhi h x y =
      (((h y - starRingEnd ℂ (h x))⁻¹ + (starRingEnd ℂ (h y) - starRingEnd ℂ (h x))⁻¹) *
        deriv (fun u ↦ starRingEnd ℂ (h u)) x).im := by
  rfl

/-- Density-inversion kernel `χ(x, y)` built from the upper inverse Joukowsky branch `h`
(Eq. (2.17) and Eq. (B16)). -/
def hardEdgeKernelChi (h : ℝ → ℂ) (x y : ℝ) : ℝ :=
  (((starRingEnd ℂ (h y) - h x)⁻¹ - (h y - h x)⁻¹) * deriv h x).re

/-- Definitional expansion of `hardEdgeKernelChi`. -/
theorem hardEdgeKernelChi_def (h : ℝ → ℂ) (x y : ℝ) :
    hardEdgeKernelChi h x y =
      (((starRingEnd ℂ (h y) - h x)⁻¹ - (h y - h x)⁻¹) * deriv h x).re := by
  rfl

/-- Repaired right-hand side of the integral equation for `f` on `[a, b]` (repairing the
`1 / γ` and `(1 - γ) / γ` prefactors in Eqs. (2.14) and (B13) to `2 / (1 + γ)` and
`2 (1 - γ) / (1 + γ)`). -/
def integralEqRHSOp (V' : ℝ → ℝ) (h : ℝ → ℂ) (a b γ : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  (2 * V' y * y) / (1 + γ) -
    (2 * (1 - γ)) / (1 + γ) * (1 + (2 * Real.pi)⁻¹ * ∫ x in a..b, f x * hardEdgeKernelPhi h x y)

/-- Definitional expansion of `integralEqRHSOp`. -/
theorem integralEqRHSOp_def (V' : ℝ → ℝ) (h : ℝ → ℂ) (a b γ : ℝ) (f : ℝ → ℝ) (y : ℝ) :
    integralEqRHSOp V' h a b γ f y =
      (2 * V' y * y) / (1 + γ) -
        (2 * (1 - γ)) / (1 + γ) *
          (1 + (2 * Real.pi)⁻¹ * ∫ x in a..b, f x * hardEdgeKernelPhi h x y) := by
  rfl

/-- Hard-edge repaired integral equation right-hand side (`a = 0`). -/
def hardEdgeIntegralRHSOp (V' : ℝ → ℝ) (h : ℝ → ℂ) (b γ : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  integralEqRHSOp V' h 0 b γ f y

/-- Definitional expansion of `hardEdgeIntegralRHSOp`. -/
theorem hardEdgeIntegralRHSOp_def (V' : ℝ → ℝ) (h : ℝ → ℂ) (b γ : ℝ) (f : ℝ → ℝ) (y : ℝ) :
    hardEdgeIntegralRHSOp V' h b γ f y = integralEqRHSOp V' h 0 b γ f y := by
  rfl

/-- Literal printed right-hand side of Eq. (2.14) (and Eq. (B13) with general lower endpoint),
recorded for counterexample verification. -/
def integralEqRHSPrinted (V' : ℝ → ℝ) (h : ℝ → ℂ) (a b γ : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  (V' y * y) / γ -
    (1 - γ) / γ * (1 + (2 * Real.pi)⁻¹ * ∫ x in a..b, f x * hardEdgeKernelPhi h x y)

/-- Definitional expansion of `integralEqRHSPrinted`. -/
theorem integralEqRHSPrinted_def (V' : ℝ → ℝ) (h : ℝ → ℂ) (a b γ : ℝ) (f : ℝ → ℝ) (y : ℝ) :
    integralEqRHSPrinted V' h a b γ f y =
      (V' y * y) / γ -
        (1 - γ) / γ * (1 + (2 * Real.pi)⁻¹ * ∫ x in a..b, f x * hardEdgeKernelPhi h x y) := by
  rfl

/-- Literal printed right-hand side of Eq. (2.14) (`a = 0`). -/
def hardEdgeIntegralRHSPrinted (V' : ℝ → ℝ) (h : ℝ → ℂ) (b γ : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  integralEqRHSPrinted V' h 0 b γ f y

/-- Definitional expansion of `hardEdgeIntegralRHSPrinted`. -/
theorem hardEdgeIntegralRHSPrinted_def (V' : ℝ → ℝ) (h : ℝ → ℂ) (b γ : ℝ) (f : ℝ → ℝ) (y : ℝ) :
    hardEdgeIntegralRHSPrinted V' h b γ f y = integralEqRHSPrinted V' h 0 b γ f y := by
  rfl

/-- Repaired eigenvalue density operator `(2 π² y)⁻¹ ∫_a^b f(x) χ(x, y) dx` on `[a, b]`
(repairing the spurious `1 / γ` factor in Eqs. (2.17) and (B16)). -/
def densityInversionOp (h : ℝ → ℂ) (a b : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  (2 * Real.pi ^ 2 * y)⁻¹ * ∫ x in a..b, f x * hardEdgeKernelChi h x y

/-- Definitional expansion of `densityInversionOp`. -/
theorem densityInversionOp_def (h : ℝ → ℂ) (a b : ℝ) (f : ℝ → ℝ) (y : ℝ) :
    densityInversionOp h a b f y =
      (2 * Real.pi ^ 2 * y)⁻¹ * ∫ x in a..b, f x * hardEdgeKernelChi h x y := by
  rfl

/-- Hard-edge repaired eigenvalue density operator (`a = 0`). -/
def hardEdgeDensityOp (h : ℝ → ℂ) (b : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  densityInversionOp h 0 b f y

/-- Definitional expansion of `hardEdgeDensityOp`. -/
theorem hardEdgeDensityOp_def (h : ℝ → ℂ) (b : ℝ) (f : ℝ → ℝ) (y : ℝ) :
    hardEdgeDensityOp h b f y = densityInversionOp h 0 b f y := by
  rfl

/-- Literal printed density operator from Eqs. (2.17) and (B16), containing the spurious
`1 / γ` denominator factor, recorded for counterexample verification. -/
def densityInversionPrinted (h : ℝ → ℂ) (a b γ : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  (2 * Real.pi ^ 2 * γ * y)⁻¹ * ∫ x in a..b, f x * hardEdgeKernelChi h x y

/-- Definitional expansion of `densityInversionPrinted`. -/
theorem densityInversionPrinted_def (h : ℝ → ℂ) (a b γ : ℝ) (f : ℝ → ℝ) (y : ℝ) :
    densityInversionPrinted h a b γ f y =
      (2 * Real.pi ^ 2 * γ * y)⁻¹ * ∫ x in a..b, f x * hardEdgeKernelChi h x y := by
  rfl

/-- Literal printed hard-edge density operator (`a = 0`) from Eq. (2.17). -/
def hardEdgeDensityPrinted (h : ℝ → ℂ) (b γ : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  densityInversionPrinted h 0 b γ f y

/-- Definitional expansion of `hardEdgeDensityPrinted`. -/
theorem hardEdgeDensityPrinted_def (h : ℝ → ℂ) (b γ : ℝ) (f : ℝ → ℝ) (y : ℝ) :
    hardEdgeDensityPrinted h b γ f y = densityInversionPrinted h 0 b γ f y := by
  rfl

/-- Symmetric Cauchy principal value of `g` on `[a, b]` around `y ∈ (a, b)`. -/
def cauchyPVIntegral (g : ℝ → ℝ) (a b y : ℝ) : ℝ :=
  Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0)) fun ε ↦
    (∫ x in a..(y - ε), g x) + ∫ x in (y + ε)..b, g x

/-- Definitional expansion of `cauchyPVIntegral`. -/
theorem cauchyPVIntegral_def (g : ℝ → ℝ) (a b y : ℝ) : cauchyPVIntegral g a b y =
    Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0)) fun ε ↦
      (∫ x in a..(y - ε), g x) + ∫ x in (y + ε)..b, g x := by rfl

/-- Repaired density inversion operator using symmetric Cauchy PV on `[a, b]`. -/
def densityInversionPVOp (h : ℝ → ℂ) (a b : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  (2 * Real.pi ^ 2 * y)⁻¹ * cauchyPVIntegral (fun x ↦ f x * hardEdgeKernelChi h x y) a b y

/-- Definitional expansion of `densityInversionPVOp`. -/
theorem densityInversionPVOp_def (h : ℝ → ℂ) (a b : ℝ) (f : ℝ → ℝ) (y : ℝ) :
    densityInversionPVOp h a b f y = (2 * Real.pi ^ 2 * y)⁻¹ *
      cauchyPVIntegral (fun x ↦ f x * hardEdgeKernelChi h x y) a b y := by rfl

/-- Repaired hard-edge density operator using symmetric Cauchy PV (`a = 0`). -/
def hardEdgeDensityPVOp (h : ℝ → ℂ) (b : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  densityInversionPVOp h 0 b f y

/-- Definitional expansion of `hardEdgeDensityPVOp`. -/
theorem hardEdgeDensityPVOp_def (h : ℝ → ℂ) (b : ℝ) (f : ℝ → ℝ) (y : ℝ) :
    hardEdgeDensityPVOp h b f y = densityInversionPVOp h 0 b f y := by rfl

/-- Printed density operator from Eqs. (2.17) and (B16) evaluated via symmetric Cauchy PV. -/
def densityInversionPrintedPV (h : ℝ → ℂ) (a b γ : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  (2 * Real.pi ^ 2 * γ * y)⁻¹ * cauchyPVIntegral (fun x ↦ f x * hardEdgeKernelChi h x y) a b y

/-- Definitional expansion of `densityInversionPrintedPV`. -/
theorem densityInversionPrintedPV_def (h : ℝ → ℂ) (a b γ : ℝ) (f : ℝ → ℝ) (y : ℝ) :
    densityInversionPrintedPV h a b γ f y = (2 * Real.pi ^ 2 * γ * y)⁻¹ *
      cauchyPVIntegral (fun x ↦ f x * hardEdgeKernelChi h x y) a b y := by rfl

/-- Printed hard-edge density operator (`a = 0`) evaluated via symmetric Cauchy PV. -/
def hardEdgeDensityPrintedPV (h : ℝ → ℂ) (b γ : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  densityInversionPrintedPV h 0 b γ f y

/-- Definitional expansion of `hardEdgeDensityPrintedPV`. -/
theorem hardEdgeDensityPrintedPV_def (h : ℝ → ℂ) (b γ : ℝ) (f : ℝ → ℝ) (y : ℝ) :
    hardEdgeDensityPrintedPV h b γ f y = densityInversionPrintedPV h 0 b γ f y := by rfl

end Papers.arxiv_2010_08856
