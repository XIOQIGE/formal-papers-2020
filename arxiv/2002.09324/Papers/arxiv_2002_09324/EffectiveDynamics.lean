module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannes Vandecasteele, Giovanni Samaey,
   "A micro-macro Markov chain Monte Carlo method for molecular dynamics using reaction coordinate
   proposals I: direct reconstruction", arXiv:2002.09324 (v1), https://arxiv.org/abs/2002.09324.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2002_09324.ReactionCoordinates

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Calculus.Gradient

/-!
# Marginal Invariant Distribution, Free Energy, Reconstruction, and Effective Dynamics

This module extends `Papers.«arxiv-2002.09324».ReactionCoordinates` with:

1. **Marginal distribution, free energy, and exact reconstruction**: marginal densities
   `rcMarginalUnnormDensity` and `rcMarginalDensity`, pushforward measure `rcMarginalMeasure`,
   free energy `freeEnergy` (with additive-constant normalization), conditional co-area measure
   `condCoareaMeasure`, and exact reconstruction `exactReconstructionMeasure` and
   `exactReconstructionDensity` with disintegration of `gibbsMeasure`.
2. **Effective dynamics and Fokker–Planck stationarity**: Euclidean Laplacian `euclideanLaplacian`,
   overdamped Langevin generator `langevinGenerator`, Legoll–Lelièvre Itô conditional drift
   `effectiveDriftIto`, literal drift `effectiveDriftLiteral`, conditional diffusion
   `effectiveDiffusionSq`, 1D stationary Fokker–Planck residual `fokkerPlanckResidual1D`, and an
   exact $d$-dimensional quadratic potential witness separating the repaired Itô drift from the
   literal $\Delta V$ expression.

## Main declarations

* `Papers.«arxiv-2002.09324».rcMarginalUnnormDensity`,
  `Papers.«arxiv-2002.09324».rcMarginalDensity`, `Papers.«arxiv-2002.09324».freeEnergy`,
  `Papers.«arxiv-2002.09324».rcMarginalMeasure`, `Papers.«arxiv-2002.09324».condCoareaMeasure`,
  `Papers.«arxiv-2002.09324».exactReconstructionMeasure`,
  `Papers.«arxiv-2002.09324».exactReconstructionDensity`,
  `Papers.«arxiv-2002.09324».rcMarginalMeasure_eq_withDensity`,
  `Papers.«arxiv-2002.09324».exactReconstructionMeasure_disintegrate_rcMarginalMeasure`.
* `Papers.«arxiv-2002.09324».euclideanLaplacian`,
  `Papers.«arxiv-2002.09324».langevinGenerator`,
  `Papers.«arxiv-2002.09324».effectiveDriftIto`,
  `Papers.«arxiv-2002.09324».effectiveDriftLiteral`,
  `Papers.«arxiv-2002.09324».effectiveDiffusionSq`,
  `Papers.«arxiv-2002.09324».fokkerPlanckResidual1D`,
  `Papers.«arxiv-2002.09324».fokkerPlanckResidual1D_quadratic_ito_eq_zero`,
  `Papers.«arxiv-2002.09324».fokkerPlanckResidual1D_quadratic_literal_ne_zero`.

## Source correspondence

* `main.tex`:
  * `\label{eq:invcoarse}`, `\label{eq:freeenergy}`, `\label{eq:invariantrc}`:
    `rcMarginalUnnormDensity`, `rcMarginalDensity`, `freeEnergy`, `rcMarginalMeasure`,
    `rcMarginalMeasure_eq_withDensity`, `exp_neg_freeEnergy_eq_rcMarginalDensity`.
  * `\label{eq:exactrcdynamics}`, `\label{eq:effdyn}`, `\label{eq:effdyncoef}`:
    `euclideanLaplacian`, `langevinGenerator`, `effectiveDriftIto`, `effectiveDriftLiteral`,
    `effectiveDiffusionSq`, `fokkerPlanckResidual1D`.
  * `\label{eq:conditionalxgivenz}`, `\label{eq:exactreconstruction2}`: `condCoareaMeasure`,
    `exactReconstructionMeasure`, `exactReconstructionDensity`,
    `exactReconstructionMeasure_eq_withDensity`,
    `exactReconstructionMeasure_disintegrate_rcMarginalMeasure`.

## Formalization notes

* In `\label{eq:exactrcdynamics}` and `\label{eq:effdyncoef}` of `arXiv:2002.09324v1`, the
  second-order Itô correction in the conditional drift is printed as $\beta^{-1}\Delta V$ rather
  than $\beta^{-1}\Delta \xi$. On the $d$-dimensional quadratic potential
  $V(x) = \frac{1}{2}\|x\|^2$ ($d \ge 1$, $\beta > 0$) with $\xi_0(x) = x_0$, `effectiveDriftIto`
  gives $b_{\mathrm{Ito}}(z) = -z$ with vanishing stationary Fokker–Planck residual, whereas
  `effectiveDriftLiteral` gives $b_{\mathrm{literal}}(z) = -z + \beta^{-1} d$ with nonzero
  residual $d z \rho(z)$ for all $z \neq 0$.
-/

@[expose] public section

namespace Papers.arxiv_2002_09324

open MeasureTheory Measure Set Filter Module ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Gradient

section MarginalAndReconstruction

variable {d n : ℕ}

/-- Marginal Lebesgue density (as `ℝ≥0∞`) of `gibbsMeasure β V` along reaction coordinate `ξ`,
obtained by integrating `Z_V⁻¹ exp(-β V)` with respect to `rcCoareaMeasure ξ z`. -/
noncomputable def rcMarginalUnnormDensity (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin n)) :
    ℝ≥0∞ :=
  (gibbsPartitionFun β V)⁻¹ * ∫⁻ x, gibbsUnnormDensity β V x ∂(rcCoareaMeasure ξ z)

theorem rcMarginalUnnormDensity_def (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) :
    rcMarginalUnnormDensity β V ξ = fun z ↦
      (gibbsPartitionFun β V)⁻¹ * ∫⁻ x, gibbsUnnormDensity β V x ∂(rcCoareaMeasure ξ z) := rfl

@[simp, grind =]
theorem rcMarginalUnnormDensity_apply (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin n)) :
    rcMarginalUnnormDensity β V ξ z =
      (gibbsPartitionFun β V)⁻¹ * ∫⁻ x, gibbsUnnormDensity β V x ∂(rcCoareaMeasure ξ z) := rfl

/-- Real-valued marginal invariant density `μ_0(z)` of the reaction coordinate `ξ`. -/
noncomputable def rcMarginalDensity (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (rcMarginalUnnormDensity β V ξ z).toReal

theorem rcMarginalDensity_def (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) :
    rcMarginalDensity β V ξ = fun z ↦ (rcMarginalUnnormDensity β V ξ z).toReal := rfl

@[simp, grind =]
theorem rcMarginalDensity_apply (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin n)) :
    rcMarginalDensity β V ξ z = (rcMarginalUnnormDensity β V ξ z).toReal := rfl

/-- Reaction-coordinate free energy `A(z) = -(1 / β) * log(μ_0(z))`. -/
noncomputable def freeEnergy (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -(1 / β) * Real.log (rcMarginalDensity β V ξ z)

theorem freeEnergy_def (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) :
    freeEnergy β V ξ = fun z ↦ -(1 / β) * Real.log (rcMarginalDensity β V ξ z) := rfl

@[simp, grind =]
theorem freeEnergy_apply (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin n)) :
    freeEnergy β V ξ z = -(1 / β) * Real.log (rcMarginalDensity β V ξ z) := rfl

/-- Pushforward marginal distribution `(gibbsMeasure β V).map ξ` of the reaction coordinate `ξ`. -/
noncomputable def rcMarginalMeasure (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  Measure.map ξ (gibbsMeasure β V)

theorem rcMarginalMeasure_def (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) :
    rcMarginalMeasure β V ξ = Measure.map ξ (gibbsMeasure β V) := rfl

@[simp, grind =]
theorem rcMarginalMeasure_apply (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hξ : Measurable ξ)
    {B : Set (EuclideanSpace ℝ (Fin n))} (hB : MeasurableSet B) :
    rcMarginalMeasure β V ξ B = gibbsMeasure β V (ξ ⁻¹' B) := by
  rw [rcMarginalMeasure_def, Measure.map_apply hξ hB]

/-- Conditional probability measure `dν_ψ(x | z)` on the level set `Σ(z)` induced by a microscopic
density `ψ` with respect to `rcCoareaMeasure ξ z`. -/
noncomputable def condCoareaMeasure (ψ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin n)) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  ProbabilityTheory.normalizedDensityMeasure (rcCoareaMeasure ξ z) ψ

theorem condCoareaMeasure_def (ψ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin n)) :
    condCoareaMeasure ψ ξ z =
      ProbabilityTheory.normalizedDensityMeasure (rcCoareaMeasure ξ z) ψ := rfl

@[simp, grind =]
theorem condCoareaMeasure_apply (ψ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin n))
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) :
    condCoareaMeasure ψ ξ z B =
      (∫⁻ x, ψ x ∂(rcCoareaMeasure ξ z))⁻¹ * ∫⁻ x in B, ψ x ∂(rcCoareaMeasure ξ z) := by
  rw [condCoareaMeasure_def, ProbabilityTheory.normalizedDensityMeasure_apply _ _ hB]

/-- Exact time-invariant fiber reconstruction probability measure `dν(x | z)` on `Σ(z)` for the
Gibbs distribution `gibbsMeasure β V`. -/
noncomputable def exactReconstructionMeasure (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin n)) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  condCoareaMeasure (gibbsUnnormDensity β V) ξ z

theorem exactReconstructionMeasure_def (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin n)) :
    exactReconstructionMeasure β V ξ z =
      condCoareaMeasure (gibbsUnnormDensity β V) ξ z := rfl

@[simp, grind =]
theorem exactReconstructionMeasure_apply (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin n))
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) :
    exactReconstructionMeasure β V ξ z B =
      (∫⁻ x, gibbsUnnormDensity β V x ∂(rcCoareaMeasure ξ z))⁻¹ *
        ∫⁻ x in B, gibbsUnnormDensity β V x ∂(rcCoareaMeasure ξ z) := by
  rw [exactReconstructionMeasure_def, condCoareaMeasure_apply _ _ _ hB]

/-- Exact conditional reconstruction density `ν(x | z) = μ(x) / μ_0(z)` with respect to
`rcCoareaMeasure ξ z`. -/
noncomputable def exactReconstructionDensity (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  gibbsDensity β V x / rcMarginalDensity β V ξ z

theorem exactReconstructionDensity_def (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) :
    exactReconstructionDensity β V ξ =
      fun x z ↦ gibbsDensity β V x / rcMarginalDensity β V ξ z := rfl

@[simp, grind =]
theorem exactReconstructionDensity_apply (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin n)) :
    exactReconstructionDensity β V ξ x z = gibbsDensity β V x / rcMarginalDensity β V ξ z := rfl

theorem rcMarginalUnnormDensity_eq_zero_of_notMem_rcImage (β : ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ) {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∉ rcImage ξ) :
    rcMarginalUnnormDensity β V ξ z = 0 := by
  rw [rcMarginalUnnormDensity_apply, rcCoareaMeasure_eq_zero_of_notMem_rcImage hz,
    lintegral_zero_measure, mul_zero]

theorem aemeasurable_rcMarginalUnnormDensity (β : ℝ) {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : Measurable V) {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hξ : IsRegularReactionCoord ξ) :
    AEMeasurable (rcMarginalUnnormDensity β V ξ) volume := by
  rw [rcMarginalUnnormDensity_def]
  exact (aemeasurable_lintegral_rcCoareaMeasure hξ
    (measurable_gibbsUnnormDensity β hV)).const_mul _

theorem rcMarginalMeasure_eq_withDensity (β : ℝ) {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : Measurable V) {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hξ : IsRegularReactionCoord ξ) :
    rcMarginalMeasure β V ξ = volume.withDensity (rcMarginalUnnormDensity β V ξ) := by
  ext B hB
  have hae := aemeasurable_lintegral_rcCoareaMeasure hξ (measurable_gibbsUnnormDensity β hV)
  rw [rcMarginalMeasure_apply β V hξ.1 hB, gibbsMeasure_apply β V (hξ.1 hB),
    withDensity_apply _ hB,
    setLIntegral_preimage_eq_setLIntegral_rcCoareaMeasure hξ hB
      (measurable_gibbsUnnormDensity β hV),
    ← lintegral_const_mul'' _ hae.restrict]
  rfl

theorem setLIntegral_rcImage_rcMarginalUnnormDensity {β : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : Measurable V) {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hξ : IsRegularReactionCoord ξ) (hZtop : gibbsPartitionFun β V ≠ ⊤) :
    ∫⁻ z in rcImage ξ, rcMarginalUnnormDensity β V ξ z = 1 := by
  have hZpos : 0 < gibbsPartitionFun β V := gibbsPartitionFun_pos β hV
  have hae := aemeasurable_lintegral_rcCoareaMeasure hξ (measurable_gibbsUnnormDensity β hV)
  rw [setLIntegral_eq_lintegral_of_eq_zero_notMem
      (fun z hz ↦ rcMarginalUnnormDensity_eq_zero_of_notMem_rcImage β V hz)]
  simp_rw [rcMarginalUnnormDensity_apply]
  rw [lintegral_const_mul'' _ hae,
    ← lintegral_eq_lintegral_rcCoareaMeasure hξ (measurable_gibbsUnnormDensity β hV),
    ← gibbsPartitionFun_def, ENNReal.inv_mul_cancel hZpos.ne' hZtop]

theorem isProbabilityMeasure_rcMarginalMeasure {β : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : Measurable V) {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hξ : IsRegularReactionCoord ξ) (hZtop : gibbsPartitionFun β V ≠ ⊤) :
    IsProbabilityMeasure (rcMarginalMeasure β V ξ) := by
  have hprob : IsProbabilityMeasure (gibbsMeasure β V) :=
    isProbabilityMeasure_gibbsMeasure (gibbsPartitionFun_pos β hV) hZtop
  exact (Measure.isProbabilityMeasure_map_iff hξ.1.aemeasurable).mpr hprob

private theorem lintegral_rcMarginalUnnormDensity_eq_one {β : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : Measurable V) {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hξ : IsRegularReactionCoord ξ) (hZtop : gibbsPartitionFun β V ≠ ⊤) :
    ∫⁻ z, rcMarginalUnnormDensity β V ξ z = 1 := by
  have hprob := isProbabilityMeasure_rcMarginalMeasure hV hξ hZtop
  have h1 := hprob.measure_univ
  rwa [rcMarginalMeasure_eq_withDensity β hV hξ, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ] at h1

theorem integral_rcMarginalDensity_eq_one {β : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : Measurable V) {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hξ : IsRegularReactionCoord ξ) (hZtop : gibbsPartitionFun β V ≠ ⊤) :
    ∫ z, rcMarginalDensity β V ξ z = 1 := by
  have hm_int := lintegral_rcMarginalUnnormDensity_eq_one hV hξ hZtop
  have hae := aemeasurable_rcMarginalUnnormDensity β hV hξ
  have hfin : ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      rcMarginalUnnormDensity β V ξ z < ⊤ :=
    ae_lt_top' hae (by rw [hm_int]; exact ENNReal.one_ne_top)
  change ∫ z, (rcMarginalUnnormDensity β V ξ z).toReal = 1
  rw [integral_toReal hae hfin, hm_int, ENNReal.toReal_one]

theorem exp_neg_freeEnergy_eq_rcMarginalDensity {β : ℝ} (hβ : β ≠ 0)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin n)} (hpos : 0 < rcMarginalUnnormDensity β V ξ z)
    (htop : rcMarginalUnnormDensity β V ξ z ≠ ⊤) :
    Real.exp (-β * freeEnergy β V ξ z) = rcMarginalDensity β V ξ z := by
  have hreal_pos : 0 < rcMarginalDensity β V ξ z := ENNReal.toReal_pos hpos.ne' htop
  rw [freeEnergy_apply]
  have hsimp : -β * (-(1 / β) * Real.log (rcMarginalDensity β V ξ z)) =
      Real.log (rcMarginalDensity β V ξ z) := by
    field_simp
  rw [hsimp, Real.exp_log hreal_pos]

theorem exp_neg_freeEnergy_add_const_normalized {β : ℝ} (hβ : β ≠ 0)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : Measurable V)
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hξ : IsRegularReactionCoord ξ)
    (hZtop : gibbsPartitionFun β V ≠ ⊤) (C : ℝ) :
    ∫ z in {z | 0 < rcMarginalDensity β V ξ z},
      Real.exp (-β * (freeEnergy β V ξ z + C)) = Real.exp (-β * C) := by
  have hm_int := lintegral_rcMarginalUnnormDensity_eq_one hV hξ hZtop
  have hae := aemeasurable_rcMarginalUnnormDensity β hV hξ
  have hae_real : AEMeasurable (rcMarginalDensity β V ξ) volume := hae.ennreal_toReal
  have hfin : ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      rcMarginalUnnormDensity β V ξ z < ⊤ :=
    ae_lt_top' hae (by rw [hm_int]; exact ENNReal.one_ne_top)
  let S : Set (EuclideanSpace ℝ (Fin n)) := {z | 0 < rcMarginalDensity β V ξ z}
  have hS_null : NullMeasurableSet S volume := hae_real.nullMeasurable measurableSet_Ioi
  have hcongr : (fun z ↦ Real.exp (-β * (freeEnergy β V ξ z + C))) =ᵐ[volume.restrict S]
      fun z ↦ Real.exp (-β * C) * rcMarginalDensity β V ξ z := by
    filter_upwards [ae_restrict_mem₀ hS_null, ae_restrict_of_ae hfin] with z hz hz_fin
    have hmpos : 0 < rcMarginalUnnormDensity β V ξ z := by
      by_contra hle
      have hm0 : rcMarginalUnnormDensity β V ξ z = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hle)
      have hreal0 : rcMarginalDensity β V ξ z = 0 := by
        rw [rcMarginalDensity_apply, hm0, ENNReal.toReal_zero]
      exact (not_lt.mpr hreal0.le) hz
    rw [mul_add, Real.exp_add, exp_neg_freeEnergy_eq_rcMarginalDensity hβ hmpos hz_fin.ne,
      mul_comm]
  have hint_full : Integrable (fun z ↦ Real.exp (-β * C) * rcMarginalDensity β V ξ z) volume :=
    (integrable_toReal_of_lintegral_ne_top hae
      (by rw [hm_int]; exact ENNReal.one_ne_top)).const_mul _
  have hzero_out : ∀ z ∉ S, Real.exp (-β * C) * rcMarginalDensity β V ξ z = 0 := by
    intro z hz
    have hm0 : rcMarginalDensity β V ξ z = 0 :=
      le_antisymm (not_lt.mp (by simpa [S] using hz)) ENNReal.toReal_nonneg
    rw [hm0, mul_zero]
  rw [integral_congr_ae hcongr,
    setIntegral_eq_integral_of_eq_zero_notMem hint_full hzero_out,
    integral_const_mul, integral_rcMarginalDensity_eq_one hV hξ hZtop, mul_one]

theorem rcMarginalDensity_eq_inv_mul_exp_neg_freeEnergy_add_const {β : ℝ} (hβ : β ≠ 0)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : Measurable V)
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hξ : IsRegularReactionCoord ξ)
    (hZtop : gibbsPartitionFun β V ≠ ⊤) (C : ℝ) {z : EuclideanSpace ℝ (Fin n)}
    (hmpos : 0 < rcMarginalUnnormDensity β V ξ z)
    (hmtop : rcMarginalUnnormDensity β V ξ z ≠ ⊤) :
    (∫ u in {u | 0 < rcMarginalDensity β V ξ u},
      Real.exp (-β * (freeEnergy β V ξ u + C)))⁻¹ * Real.exp (-β * (freeEnergy β V ξ z + C)) =
      rcMarginalDensity β V ξ z := by
  rw [exp_neg_freeEnergy_add_const_normalized hβ hV hξ hZtop C, mul_add, Real.exp_add,
    exp_neg_freeEnergy_eq_rcMarginalDensity hβ hmpos hmtop]
  field_simp [(Real.exp_pos _).ne']

theorem exp_neg_freeEnergy_add_const_normalized_univ {β : ℝ} (hβ : β ≠ 0)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : Measurable V)
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hξ : IsRegularReactionCoord ξ)
    (hZtop : gibbsPartitionFun β V ≠ ⊤)
    (hpos_ae : ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      0 < rcMarginalDensity β V ξ z) (C : ℝ) :
    ∫ z, Real.exp (-β * (freeEnergy β V ξ z + C)) = Real.exp (-β * C) := by
  have hae_set : ({z | 0 < rcMarginalDensity β V ξ z} : Set (EuclideanSpace ℝ (Fin n))) =ᵐ[volume]
      Set.univ := by
    filter_upwards [hpos_ae] with z hz
    exact iff_of_true hz trivial
  rw [← exp_neg_freeEnergy_add_const_normalized hβ hV hξ hZtop C, ← setIntegral_univ]
  exact setIntegral_congr_set hae_set.symm

private theorem fiber_pos_lt_top_of_rcMarginalUnnormDensity {β : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} {z : EuclideanSpace ℝ (Fin n)}
    (hZtop : gibbsPartitionFun β V ≠ ⊤)
    (hmpos : 0 < rcMarginalUnnormDensity β V ξ z)
    (hmtop : rcMarginalUnnormDensity β V ξ z ≠ ⊤) :
    0 < ∫⁻ x, gibbsUnnormDensity β V x ∂(rcCoareaMeasure ξ z) ∧
      ∫⁻ x, gibbsUnnormDensity β V x ∂(rcCoareaMeasure ξ z) ≠ ⊤ := by
  refine ⟨?_, ?_⟩
  · rw [rcMarginalUnnormDensity_apply] at hmpos
    exact pos_iff_ne_zero.mpr fun h0 ↦ by
      rw [h0, mul_zero] at hmpos
      exact lt_irrefl _ hmpos
  · intro h
    apply hmtop
    rw [rcMarginalUnnormDensity_apply, h, ENNReal.mul_top (ENNReal.inv_ne_zero.mpr hZtop)]

theorem isProbabilityMeasure_exactReconstructionMeasure' {β : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} {z : EuclideanSpace ℝ (Fin n)}
    (hpos : 0 < ∫⁻ x, gibbsUnnormDensity β V x ∂(rcCoareaMeasure ξ z))
    (htop : ∫⁻ x, gibbsUnnormDensity β V x ∂(rcCoareaMeasure ξ z) ≠ ⊤) :
    IsProbabilityMeasure (exactReconstructionMeasure β V ξ z) :=
  ProbabilityTheory.isProbabilityMeasure_normalizedDensityMeasure hpos htop

theorem isProbabilityMeasure_exactReconstructionMeasure {β : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} {z : EuclideanSpace ℝ (Fin n)}
    (_hZpos : 0 < gibbsPartitionFun β V) (hZtop : gibbsPartitionFun β V ≠ ⊤)
    (hmpos : 0 < rcMarginalUnnormDensity β V ξ z)
    (hmtop : rcMarginalUnnormDensity β V ξ z ≠ ⊤) :
    IsProbabilityMeasure (exactReconstructionMeasure β V ξ z) := by
  obtain ⟨hpos, htop⟩ := fiber_pos_lt_top_of_rcMarginalUnnormDensity hZtop hmpos hmtop
  exact isProbabilityMeasure_exactReconstructionMeasure' hpos htop

theorem exactReconstructionMeasure_compl_rcLevelSet {β : ℝ} (V : EuclideanSpace ℝ (Fin d) → ℝ)
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hξ : Measurable ξ)
    (z : EuclideanSpace ℝ (Fin n)) :
    exactReconstructionMeasure β V ξ z (rcLevelSet ξ z)ᶜ = 0 := by
  rw [exactReconstructionMeasure_def, condCoareaMeasure_def,
    ProbabilityTheory.normalizedDensityMeasure_def]
  exact ((withDensity_absolutelyContinuous _ _).trans Measure.AbsolutelyContinuous.rfl).smul_left _
    (rcCoareaMeasure_compl_rcLevelSet hξ z)

theorem ae_exactReconstructionMeasure_eq {β : ℝ} (V : EuclideanSpace ℝ (Fin d) → ℝ)
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hξ : Measurable ξ)
    (z : EuclideanSpace ℝ (Fin n)) :
    ∀ᵐ x ∂(exactReconstructionMeasure β V ξ z), ξ x = z := by
  rw [ae_iff]
  exact exactReconstructionMeasure_compl_rcLevelSet V hξ z

theorem exactReconstructionMeasure_eq_withDensity {β : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} {z : EuclideanSpace ℝ (Fin n)}
    (hZpos : 0 < gibbsPartitionFun β V) (hZtop : gibbsPartitionFun β V ≠ ⊤)
    (hmpos : 0 < rcMarginalUnnormDensity β V ξ z)
    (hmtop : rcMarginalUnnormDensity β V ξ z ≠ ⊤) :
    exactReconstructionMeasure β V ξ z =
      (rcCoareaMeasure ξ z).withDensity
        (fun x ↦ ENNReal.ofReal (exactReconstructionDensity β V ξ x z)) := by
  let I : ℝ≥0∞ := ∫⁻ x, gibbsUnnormDensity β V x ∂(rcCoareaMeasure ξ z)
  obtain ⟨hIpos, hItop⟩ := fiber_pos_lt_top_of_rcMarginalUnnormDensity hZtop hmpos hmtop
  change _ = (rcCoareaMeasure ξ z).withDensity _
  rw [exactReconstructionMeasure_def, condCoareaMeasure_def,
    ProbabilityTheory.normalizedDensityMeasure_def,
    ← withDensity_smul' _ _ (ENNReal.inv_ne_top.mpr hIpos.ne')]
  congr 1
  funext x
  have hm_real : rcMarginalDensity β V ξ z = (gibbsPartitionFun β V).toReal⁻¹ * I.toReal := by
    rw [rcMarginalDensity_apply, rcMarginalUnnormDensity_apply, ENNReal.toReal_mul,
      ENNReal.toReal_inv]
  have hZreal_ne : (gibbsPartitionFun β V).toReal ≠ 0 :=
    (ENNReal.toReal_pos hZpos.ne' hZtop).ne'
  have hIreal_pos : 0 < I.toReal := ENNReal.toReal_pos hIpos.ne' hItop
  simp only [Pi.smul_apply, smul_eq_mul, exactReconstructionDensity_apply, gibbsDensity_apply]
  have hfactor : (gibbsPartitionFun β V).toReal⁻¹ * Real.exp (-β * V x) /
      ((gibbsPartitionFun β V).toReal⁻¹ * I.toReal) = I.toReal⁻¹ * Real.exp (-β * V x) := by
    field_simp [hZreal_ne]
  rw [hm_real, hfactor, ENNReal.ofReal_mul (inv_nonneg.mpr hIreal_pos.le),
    ENNReal.ofReal_inv_of_pos hIreal_pos, ENNReal.ofReal_toReal hItop, gibbsUnnormDensity_apply]

theorem gibbsDensity_eq_exactReconstructionDensity_mul {β : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin d)} (hpos : 0 < rcMarginalDensity β V ξ (ξ x)) :
    gibbsDensity β V x =
      exactReconstructionDensity β V ξ x (ξ x) * rcMarginalDensity β V ξ (ξ x) := by
  rw [exactReconstructionDensity_apply, div_mul_cancel₀ _ hpos.ne']

theorem ae_pos_lt_top_rcMarginalUnnormDensity {β : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : Measurable V) {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hξ : IsRegularReactionCoord ξ) (hZtop : gibbsPartitionFun β V ≠ ⊤) :
    ∀ᵐ z ∂(rcMarginalMeasure β V ξ),
      0 < rcMarginalUnnormDensity β V ξ z ∧ rcMarginalUnnormDensity β V ξ z ≠ ⊤ := by
  have hm_int := lintegral_rcMarginalUnnormDensity_eq_one hV hξ hZtop
  have hae := aemeasurable_rcMarginalUnnormDensity β hV hξ
  have hfin_vol : ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      rcMarginalUnnormDensity β V ξ z < ⊤ :=
    ae_lt_top' hae (by rw [hm_int]; exact ENNReal.one_ne_top)
  rw [rcMarginalMeasure_eq_withDensity β hV hξ]
  have hfin_m : ∀ᵐ z ∂(volume.withDensity (rcMarginalUnnormDensity β V ξ)),
      rcMarginalUnnormDensity β V ξ z ≠ ⊤ := by
    filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le hfin_vol] with _ hz
    exact hz.ne
  have hpos_m : ∀ᵐ z ∂(volume.withDensity (rcMarginalUnnormDensity β V ξ)),
      0 < rcMarginalUnnormDensity β V ξ z := by
    rw [ae_withDensity_iff' hae]
    exact Eventually.of_forall fun _ hz ↦ pos_iff_ne_zero.mpr hz
  exact hpos_m.and hfin_m

theorem lintegral_exactReconstructionMeasure_disintegrate {β : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : Measurable V)
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hξ : IsRegularReactionCoord ξ)
    (hZtop : gibbsPartitionFun β V ≠ ⊤)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, ∫⁻ x, f x ∂(exactReconstructionMeasure β V ξ z) ∂(rcMarginalMeasure β V ξ) =
      ∫⁻ x, f x ∂(gibbsMeasure β V) := by
  let p := gibbsUnnormDensity β V
  have hp : Measurable p := measurable_gibbsUnnormDensity β hV
  let I : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun z ↦ ∫⁻ x, p x ∂(rcCoareaMeasure ξ z)
  let G : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun z ↦ ∫⁻ x, p x * f x ∂(rcCoareaMeasure ξ z)
  have hI_ae : AEMeasurable I volume := aemeasurable_lintegral_rcCoareaMeasure hξ hp
  have hG_ae : AEMeasurable G volume := aemeasurable_lintegral_rcCoareaMeasure hξ (hp.mul hf)
  have hrec_eq (z : EuclideanSpace ℝ (Fin n)) :
      ∫⁻ x, f x ∂(exactReconstructionMeasure β V ξ z) = (I z)⁻¹ * G z := by
    rw [exactReconstructionMeasure_def, condCoareaMeasure_def,
      ProbabilityTheory.lintegral_normalizedDensityMeasure _ hp hf]
  have hrec_ae : AEMeasurable (fun z ↦ ∫⁻ x, f x ∂(exactReconstructionMeasure β V ξ z)) volume := by
    simp_rw [hrec_eq]
    exact hI_ae.inv.mul hG_ae
  have hm_ae := aemeasurable_rcMarginalUnnormDensity β hV hξ
  rw [rcMarginalMeasure_eq_withDensity β hV hξ,
    lintegral_withDensity_eq_lintegral_mul₀ hm_ae hrec_ae]
  simp only [Pi.mul_apply]
  have hm_int := lintegral_rcMarginalUnnormDensity_eq_one hV hξ hZtop
  have hm_fin : ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      rcMarginalUnnormDensity β V ξ z < ⊤ :=
    ae_lt_top' hm_ae (by rw [hm_int]; exact ENNReal.one_ne_top)
  have hcancel : (fun z ↦ rcMarginalUnnormDensity β V ξ z *
      ∫⁻ x, f x ∂(exactReconstructionMeasure β V ξ z)) =ᵐ[volume]
      fun z ↦ (gibbsPartitionFun β V)⁻¹ * G z := by
    filter_upwards [hm_fin] with z hz_fin
    rw [hrec_eq z, rcMarginalUnnormDensity_apply]
    change ((gibbsPartitionFun β V)⁻¹ * I z) * ((I z)⁻¹ * G z) = (gibbsPartitionFun β V)⁻¹ * G z
    rcases eq_or_ne (I z) 0 with hI0 | hIpos
    · have hp_ae : p =ᵐ[rcCoareaMeasure ξ z] 0 := (lintegral_eq_zero_iff hp).mp hI0
      have hG0 : G z = 0 := by
        have hpf : (fun x ↦ p x * f x) =ᵐ[rcCoareaMeasure ξ z] fun _ ↦ 0 :=
          hp_ae.mono fun x hx ↦ by simp only [Pi.zero_apply] at hx ⊢; rw [hx, zero_mul]
        exact (lintegral_congr_ae hpf).trans lintegral_zero
      simp [hI0, hG0]
    · have hItop : I z ≠ ⊤ := by
        intro htop
        apply hz_fin.ne
        rw [rcMarginalUnnormDensity_apply]
        change (gibbsPartitionFun β V)⁻¹ * I z = ⊤
        rw [htop, ENNReal.mul_top (ENNReal.inv_ne_zero.mpr hZtop)]
      rw [mul_assoc, ← mul_assoc (I z), ENNReal.mul_inv_cancel hIpos hItop, one_mul]
  rw [lintegral_congr_ae hcancel, lintegral_const_mul'' _ hG_ae,
    show (∫⁻ z, G z) = ∫⁻ x, p x * f x from
      (lintegral_eq_lintegral_rcCoareaMeasure hξ (hp.mul hf)).symm,
    gibbsMeasure_def, ProbabilityTheory.lintegral_normalizedDensityMeasure _ hp hf,
    gibbsPartitionFun_def]

theorem exactReconstructionMeasure_disintegrate_rcMarginalMeasure {β : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : Measurable V)
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hξ : IsRegularReactionCoord ξ)
    (hZtop : gibbsPartitionFun β V ≠ ⊤)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) :
    ∫⁻ z, exactReconstructionMeasure β V ξ z B ∂(rcMarginalMeasure β V ξ) = gibbsMeasure β V B := by
  have h := lintegral_exactReconstructionMeasure_disintegrate hV hξ hZtop
    (f := B.indicator 1) (measurable_const.indicator hB)
  simpa [lintegral_indicator hB] using h

theorem exactReconstructionMeasure_disintegrate_unnormDensity {β : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : Measurable V)
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hξ : IsRegularReactionCoord ξ)
    (hZtop : gibbsPartitionFun β V ≠ ⊤)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) :
    ∫⁻ z, exactReconstructionMeasure β V ξ z B * rcMarginalUnnormDensity β V ξ z =
      gibbsMeasure β V B := by
  let p := gibbsUnnormDensity β V
  have hp : Measurable p := measurable_gibbsUnnormDensity β hV
  have hrec_ae : AEMeasurable (fun z ↦ exactReconstructionMeasure β V ξ z B) volume := by
    have heq : (fun z ↦ exactReconstructionMeasure β V ξ z B) =
        fun z ↦ ∫⁻ x, B.indicator 1 x ∂(exactReconstructionMeasure β V ξ z) := funext fun z ↦ by
      rw [lintegral_indicator hB]
      exact (setLIntegral_one (μ := exactReconstructionMeasure β V ξ z) B).symm
    rw [heq]
    have hrewrite : (fun z ↦ ∫⁻ x, B.indicator 1 x ∂(exactReconstructionMeasure β V ξ z)) =
        fun z ↦ (∫⁻ x, p x ∂(rcCoareaMeasure ξ z))⁻¹ *
          ∫⁻ x, p x * B.indicator 1 x ∂(rcCoareaMeasure ξ z) := funext fun z ↦ by
      rw [exactReconstructionMeasure_def, condCoareaMeasure_def]
      exact ProbabilityTheory.lintegral_normalizedDensityMeasure (rcCoareaMeasure ξ z) hp
        (measurable_const.indicator hB)
    rw [hrewrite]
    exact (aemeasurable_lintegral_rcCoareaMeasure hξ hp).inv.mul
      (aemeasurable_lintegral_rcCoareaMeasure hξ (hp.mul (measurable_const.indicator hB)))
  have hm_ae := aemeasurable_rcMarginalUnnormDensity β hV hξ
  simp_rw [mul_comm (exactReconstructionMeasure β V ξ _ B) _]
  have hmul : ∫⁻ z, rcMarginalUnnormDensity β V ξ z * exactReconstructionMeasure β V ξ z B =
      ∫⁻ z, exactReconstructionMeasure β V ξ z B ∂(rcMarginalMeasure β V ξ) := by
    rw [rcMarginalMeasure_eq_withDensity β hV hξ,
      lintegral_withDensity_eq_lintegral_mul₀ hm_ae hrec_ae]
    simp only [Pi.mul_apply]
  rw [hmul]
  exact exactReconstructionMeasure_disintegrate_rcMarginalMeasure hV hξ hZtop hB

end MarginalAndReconstruction

section EffectiveDynamics

variable {d n : ℕ}

/-- Euclidean Laplacian `Δf(x) = ∑ i, D(∂_i f)(x)(e_i)` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def euclideanLaplacian (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, fderiv ℝ (fun y ↦ gradient f y i) x (EuclideanSpace.single i 1)

theorem euclideanLaplacian_def (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    euclideanLaplacian f = fun x ↦
      ∑ i : Fin d, fderiv ℝ (fun y ↦ gradient f y i) x (EuclideanSpace.single i 1) := rfl

@[simp, grind =]
theorem euclideanLaplacian_apply (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclideanLaplacian f x =
      ∑ i : Fin d, fderiv ℝ (fun y ↦ gradient f y i) x (EuclideanSpace.single i 1) := rfl

/-- Infinitesimal generator `Lf = -⟨∇V, ∇f⟩ + β⁻¹ Δf` of overdamped Langevin dynamics. -/
noncomputable def langevinGenerator (β : ℝ) (V f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -inner ℝ (gradient V x) (gradient f x) + β⁻¹ * euclideanLaplacian f x

theorem langevinGenerator_def (β : ℝ) (V f : EuclideanSpace ℝ (Fin d) → ℝ) :
    langevinGenerator β V f = fun x ↦
      -inner ℝ (gradient V x) (gradient f x) + β⁻¹ * euclideanLaplacian f x := rfl

@[simp, grind =]
theorem langevinGenerator_apply (β : ℝ) (V f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    langevinGenerator β V f x =
      -inner ℝ (gradient V x) (gradient f x) + β⁻¹ * euclideanLaplacian f x := rfl

/-- Time-dependent conditional Itô drift `b̃(z, t) = E_{ψ(t)}[-∇V · ∇ξ + β⁻¹ Δξ | ξ = z]`
associated with an instantaneous microscopic density `ψ_t` (`\label{eq:exactrcdynamics}`). -/
noncomputable def timeDependentDriftIto (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦
    ∫ x, langevinGenerator β V (fun y ↦ ξ y i) x ∂(condCoareaMeasure (ψ t) ξ z)

theorem timeDependentDriftIto_def (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    timeDependentDriftIto β V ψ ξ z t = WithLp.toLp 2 fun i ↦
      ∫ x, langevinGenerator β V (fun y ↦ ξ y i) x ∂(condCoareaMeasure (ψ t) ξ z) := rfl

@[simp, grind =]
theorem timeDependentDriftIto_apply (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) (t : ℝ) (i : Fin n) :
    timeDependentDriftIto β V ψ ξ z t i =
      ∫ x, langevinGenerator β V (fun y ↦ ξ y i) x ∂(condCoareaMeasure (ψ t) ξ z) := rfl

/-- Time-dependent conditional diffusion `σ̃²(z, t) = E_{ψ(t)}[‖∇ξ‖² | ξ = z]` associated with an
instantaneous microscopic density `ψ_t` (`\label{eq:exactrcdynamics}`). -/
noncomputable def timeDependentDiffusionSq (ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 1))
    (z : EuclideanSpace ℝ (Fin 1)) (t : ℝ) : ℝ :=
  ∫ x, ‖gradient (fun y ↦ ξ y 0) x‖ ^ 2 ∂(condCoareaMeasure (ψ t) ξ z)

theorem timeDependentDiffusionSq_def (ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 1))
    (z : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    timeDependentDiffusionSq ψ ξ z t =
      ∫ x, ‖gradient (fun y ↦ ξ y 0) x‖ ^ 2 ∂(condCoareaMeasure (ψ t) ξ z) := rfl

@[simp, grind =]
theorem timeDependentDiffusionSq_apply (ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 1))
    (z : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    timeDependentDiffusionSq ψ ξ z t =
      ∫ x, ‖gradient (fun y ↦ ξ y 0) x‖ ^ 2 ∂(condCoareaMeasure (ψ t) ξ z) := rfl

/-- Stationary Legoll–Lelièvre effective Itô drift `b(z) = E_μ[-∇V · ∇ξ + β⁻¹ Δξ | ξ = z]`
under the Gibbs measure (`\label{eq:effdyncoef}`). -/
noncomputable def effectiveDriftIto (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦
    ∫ x, langevinGenerator β V (fun y ↦ ξ y i) x ∂(exactReconstructionMeasure β V ξ z)

theorem effectiveDriftIto_def (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin n)) :
    effectiveDriftIto β V ξ z = WithLp.toLp 2 fun i ↦
      ∫ x, langevinGenerator β V (fun y ↦ ξ y i) x ∂(exactReconstructionMeasure β V ξ z) := rfl

@[simp, grind =]
theorem effectiveDriftIto_apply (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin n))
    (i : Fin n) :
    effectiveDriftIto β V ξ z i =
      ∫ x, langevinGenerator β V (fun y ↦ ξ y i) x ∂(exactReconstructionMeasure β V ξ z) := rfl

/-- Literal drift `E_μ[-∇V · ∇ξ + β⁻¹ ΔV | ξ = z]` as printed in `\label{eq:effdyncoef}`. -/
noncomputable def effectiveDriftLiteral (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦
    ∫ x, (-inner ℝ (gradient V x) (gradient (fun y ↦ ξ y i) x) + β⁻¹ * euclideanLaplacian V x)
      ∂(exactReconstructionMeasure β V ξ z)

theorem effectiveDriftLiteral_def (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin n)) :
    effectiveDriftLiteral β V ξ z = WithLp.toLp 2 fun i ↦
      ∫ x, (-inner ℝ (gradient V x) (gradient (fun y ↦ ξ y i) x) + β⁻¹ * euclideanLaplacian V x)
        ∂(exactReconstructionMeasure β V ξ z) := rfl

@[simp, grind =]
theorem effectiveDriftLiteral_apply (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin n))
    (i : Fin n) :
    effectiveDriftLiteral β V ξ z i =
      ∫ x, (-inner ℝ (gradient V x) (gradient (fun y ↦ ξ y i) x) + β⁻¹ * euclideanLaplacian V x)
        ∂(exactReconstructionMeasure β V ξ z) := rfl

/-- Stationary effective diffusion coefficient `σ²(z) = E_μ[‖∇ξ‖² | ξ = z]`
(`\label{eq:effdyncoef}`). -/
noncomputable def effectiveDiffusionSq (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 1)) (z : EuclideanSpace ℝ (Fin 1)) :
    ℝ :=
  ∫ x, ‖gradient (fun y ↦ ξ y 0) x‖ ^ 2 ∂(exactReconstructionMeasure β V ξ z)

theorem effectiveDiffusionSq_def (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 1)) (z : EuclideanSpace ℝ (Fin 1)) :
    effectiveDiffusionSq β V ξ z =
      ∫ x, ‖gradient (fun y ↦ ξ y 0) x‖ ^ 2 ∂(exactReconstructionMeasure β V ξ z) := rfl

@[simp, grind =]
theorem effectiveDiffusionSq_apply (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 1)) (z : EuclideanSpace ℝ (Fin 1)) :
    effectiveDiffusionSq β V ξ z =
      ∫ x, ‖gradient (fun y ↦ ξ y 0) x‖ ^ 2 ∂(exactReconstructionMeasure β V ξ z) := rfl

/-- When the instantaneous law is the stationary Gibbs weight `gibbsUnnormDensity β V`,
`timeDependentDriftIto` reduces identically to `effectiveDriftIto`. -/
theorem timeDependentDriftIto_const_gibbs (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    timeDependentDriftIto β V (fun _ ↦ gibbsUnnormDensity β V) ξ z t =
      effectiveDriftIto β V ξ z := rfl

/-- When the instantaneous law is the stationary Gibbs weight `gibbsUnnormDensity β V`,
`timeDependentDiffusionSq` reduces identically to `effectiveDiffusionSq`. -/
theorem timeDependentDiffusionSq_const_gibbs (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 1))
    (z : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    timeDependentDiffusionSq (fun _ ↦ gibbsUnnormDensity β V) ξ z t =
      effectiveDiffusionSq β V ξ z := rfl

/-- One-dimensional stationary Fokker–Planck residual `-∂_z(b ρ) + β⁻¹ ∂_z²(σ² ρ)`. -/
noncomputable def fokkerPlanckResidual1D (β : ℝ) (b σSq ρ : ℝ → ℝ) (z : ℝ) : ℝ :=
  -deriv (fun u ↦ b u * ρ u) z + β⁻¹ * deriv (deriv (fun u ↦ σSq u * ρ u)) z

theorem fokkerPlanckResidual1D_def (β : ℝ) (b σSq ρ : ℝ → ℝ) :
    fokkerPlanckResidual1D β b σSq ρ = fun z ↦
      -deriv (fun u ↦ b u * ρ u) z + β⁻¹ * deriv (deriv (fun u ↦ σSq u * ρ u)) z := rfl

@[simp, grind =]
theorem fokkerPlanckResidual1D_apply (β : ℝ) (b σSq ρ : ℝ → ℝ) (z : ℝ) :
    fokkerPlanckResidual1D β b σSq ρ z =
      -deriv (fun u ↦ b u * ρ u) z + β⁻¹ * deriv (deriv (fun u ↦ σSq u * ρ u)) z := rfl

section QuadraticWitness

/-- Isotropic quadratic potential `V(x) = (1 / 2) ‖x‖²` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def quadPotential (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ‖x‖ ^ 2

theorem quadPotential_def :
    (quadPotential : EuclideanSpace ℝ (Fin d) → ℝ) = fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 := rfl

@[simp, grind =]
theorem quadPotential_apply (x : EuclideanSpace ℝ (Fin d)) :
    quadPotential x = (1 / 2 : ℝ) * ‖x‖ ^ 2 := rfl

private theorem measurable_quadPotential :
    Measurable (quadPotential : EuclideanSpace ℝ (Fin d) → ℝ) := by
  rw [quadPotential_def]
  fun_prop

/-- Scalar reaction coordinate `ξ(x) = x_0` projecting onto the first coordinate of `ℝ^d`. -/
def firstCoordRC (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ : Fin 1 ↦ x ⟨0, hd⟩

theorem firstCoordRC_def (hd : 0 < d) :
    firstCoordRC hd = fun x : EuclideanSpace ℝ (Fin d) ↦
      WithLp.toLp 2 fun _ : Fin 1 ↦ x ⟨0, hd⟩ := rfl

@[simp, grind =]
theorem firstCoordRC_apply (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d)) (i : Fin 1) :
    firstCoordRC hd x i = x ⟨0, hd⟩ := rfl

theorem gibbsPartitionFun_quadPotential {β : ℝ} (hβ : 0 < β) (d : ℕ) :
    gibbsPartitionFun β (quadPotential : EuclideanSpace ℝ (Fin d) → ℝ) =
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi / β)) ^ d) := by
  have hβ2 : 0 < β / 2 := half_pos hβ
  let g : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ Real.exp (-β * ((1 / 2 : ℝ) * ‖x‖ ^ 2))
  have hg_prod : ∀ x : Fin d → ℝ,
      g (WithLp.toLp 2 x) = ∏ i : Fin d, Real.exp (-(β / 2) * (x i) ^ 2) := by
    intro x
    simp only [g, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, ← Real.exp_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hprod_int : Integrable (fun x : Fin d → ℝ ↦ ∏ i : Fin d, Real.exp (-(β / 2) * (x i) ^ 2))
      (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) :=
    Integrable.fintype_prod fun _ ↦ integrable_exp_neg_mul_sq hβ2
  have hpi_vol : (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) =
      (volume : Measure (Fin d → ℝ)) := rfl
  have hmap : ∫⁻ x : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (g x) =
      ∫⁻ x : Fin d → ℝ, ENNReal.ofReal (g (WithLp.toLp 2 x)) := by
    have hmp := PiLp.volume_preserving_toLp (Fin d)
    rw [← hmp.map_eq, lintegral_map (by fun_prop) (WithLp.measurable_toLp 2 _)]
  rw [gibbsPartitionFun_def]
  simp_rw [gibbsUnnormDensity_apply, quadPotential_apply]
  change ∫⁻ x : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (g x) = _
  rw [hmap]
  simp_rw [hg_prod]
  have hint_eq : ∫ x : Fin d → ℝ, ∏ i : Fin d, Real.exp (-(β / 2) * (x i) ^ 2) =
      (Real.sqrt (2 * Real.pi / β)) ^ d := by
    rw [integral_fintype_prod_volume_eq_pow (f := fun t : ℝ ↦ Real.exp (-(β / 2) * t ^ 2)),
      integral_gaussian (β / 2), Fintype.card_fin]
    congr 2
    field_simp
  have hnn : 0 ≤ᵐ[volume] fun x : Fin d → ℝ ↦ ∏ i : Fin d, Real.exp (-(β / 2) * (x i) ^ 2) :=
    Eventually.of_forall fun x ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le
  rw [← ofReal_integral_eq_lintegral_ofReal (hpi_vol ▸ hprod_int) hnn, hint_eq]

private noncomputable def sliceEmbed {d : ℕ} (hd : 0 < d) (z : ℝ)
    (y : EuclideanSpace ℝ (Fin (d - 1))) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦
    Fin.cons (α := fun _ ↦ ℝ) z (fun j : Fin (d - 1) ↦ y j)
      ((finCongr (Nat.sub_add_cancel hd)).symm i)

private theorem sliceEmbed_first {d : ℕ} (hd : 0 < d) (z : ℝ)
    (y : EuclideanSpace ℝ (Fin (d - 1))) : sliceEmbed hd z y ⟨0, hd⟩ = z := by
  have h0 : (finCongr (Nat.sub_add_cancel hd)).symm ⟨0, hd⟩ = 0 := by ext; simp
  change Fin.cons (α := fun _ ↦ ℝ) z (fun j : Fin (d - 1) ↦ y j)
    ((finCongr (Nat.sub_add_cancel hd)).symm ⟨0, hd⟩) = z
  rw [h0, Fin.cons_zero]

private theorem sliceEmbed_isometry {d : ℕ} (hd : 0 < d) (z : ℝ) : Isometry (sliceEmbed hd z) := by
  refine Isometry.of_dist_eq fun y₁ y₂ ↦ ?_
  simp only [EuclideanSpace.dist_eq, sliceEmbed]
  congr 1
  let e : Fin (d - 1 + 1) ≃ Fin d := finCongr (Nat.sub_add_cancel hd)
  let f : Fin (d - 1 + 1) → ℝ := fun k ↦
    dist (Fin.cons (α := fun _ ↦ ℝ) z (fun j ↦ y₁ j) k)
      (Fin.cons (α := fun _ ↦ ℝ) z (fun j ↦ y₂ j) k) ^ 2
  have hsum : ∑ i : Fin d, f (e.symm i) = ∑ k : Fin (d - 1 + 1), f k :=
    Equiv.sum_comp e.symm f
  have h1 : ∑ i : Fin d, dist ((WithLp.toLp 2 fun m ↦
        Fin.cons (α := fun _ ↦ ℝ) z (fun j ↦ y₁ j) (e.symm m)) i)
      ((WithLp.toLp 2 fun m ↦
        Fin.cons (α := fun _ ↦ ℝ) z (fun j ↦ y₂ j) (e.symm m)) i) ^ 2 =
      ∑ i : Fin d, f (e.symm i) := rfl
  rw [h1, hsum]
  simp [f, Fin.sum_univ_succ]

private theorem sliceEmbed_norm_sq {d : ℕ} (hd : 0 < d) (z : ℝ)
    (y : EuclideanSpace ℝ (Fin (d - 1))) :
    ‖sliceEmbed hd z y‖ ^ 2 = z ^ 2 + ‖y‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, sliceEmbed]
  let e : Fin (d - 1 + 1) ≃ Fin d := finCongr (Nat.sub_add_cancel hd)
  let f : Fin (d - 1 + 1) → ℝ := fun k ↦ (Fin.cons (α := fun _ ↦ ℝ) z (fun j ↦ y j) k) ^ 2
  have hsum : ∑ i : Fin d, f (e.symm i) = ∑ k : Fin (d - 1 + 1), f k :=
    Equiv.sum_comp e.symm f
  calc ∑ i : Fin d, (Fin.cons (α := fun _ ↦ ℝ) z (fun j ↦ y j) (e.symm i)) ^ 2
      = ∑ i : Fin d, f (e.symm i) := rfl
    _ = ∑ k : Fin (d - 1 + 1), f k := hsum
    _ = z ^ 2 + ∑ j : Fin (d - 1), y j ^ 2 := by simp [f, Fin.sum_univ_succ]

private theorem range_sliceEmbed {d : ℕ} (hd : 0 < d) (z : ℝ) :
    Set.range (sliceEmbed hd z) =
      rcLevelSet (firstCoordRC hd) (WithLp.toLp 2 fun _ : Fin 1 ↦ z) := by
  ext x
  simp only [mem_range, mem_rcLevelSet_iff]
  constructor
  · rintro ⟨y, rfl⟩
    ext i
    fin_cases i
    exact sliceEmbed_first hd z y
  · intro hx
    let e := finCongr (Nat.sub_add_cancel hd)
    refine ⟨WithLp.toLp 2 fun j : Fin (d - 1) ↦ x (e j.succ), ?_⟩
    ext i
    change Fin.cons (α := fun _ ↦ ℝ) z (fun j : Fin (d - 1) ↦ x (e j.succ)) (e.symm i) = x i
    obtain ⟨k, hk⟩ : ∃ k : Fin (d - 1 + 1), e k = i := ⟨e.symm i, by simp⟩
    rw [← hk, Equiv.symm_apply_apply]
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · have h0 : e 0 = ⟨0, hd⟩ := by ext; simp [e]
      have hx0 : x ⟨0, hd⟩ = z := by
        simpa [firstCoordRC_apply] using congr_fun (congr_arg WithLp.ofLp hx) 0
      rw [h0, hx0, Fin.cons_zero]
    · simp

theorem isRegularReactionCoord_firstCoordRC (hd : 0 < d) :
    IsRegularReactionCoord (firstCoordRC hd) := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    { toFun := firstCoordRC hd
      map_add' := fun x y ↦ by ext i; simp
      map_smul' := fun c x ↦ by ext i; simp
      cont := by
        rw [firstCoordRC_def]
        fun_prop }
  refine IsRegularReactionCoord.of_differentiable_surjective
    (fun _ ↦ L.differentiableAt) fun _ z ↦ ?_
  change ∃ a, (fderiv ℝ L _) a = z
  rw [L.hasFDerivAt.fderiv]
  refine ⟨EuclideanSpace.single ⟨0, hd⟩ (z 0), ?_⟩
  ext i
  fin_cases i
  simp [L]

@[simp, grind =]
theorem gradient_quadPotential (x : EuclideanSpace ℝ (Fin d)) :
    gradient (quadPotential : EuclideanSpace ℝ (Fin d) → ℝ) x = x := by
  have h := TauCeti.gradient_mul_norm_sq_add (1 : ℝ) (0 : ℝ) x
  simpa [quadPotential_def, add_zero] using h

@[grind =]
theorem euclideanLaplacian_quadPotential (x : EuclideanSpace ℝ (Fin d)) :
    euclideanLaplacian (quadPotential : EuclideanSpace ℝ (Fin d) → ℝ) x = d := by
  rw [euclideanLaplacian_apply]
  have hcomp (i : Fin d) :
      (fun y : EuclideanSpace ℝ (Fin d) ↦ gradient quadPotential y i) =
        EuclideanSpace.proj i := by
    funext y
    rw [gradient_quadPotential]
    rfl
  have hterm (i : Fin d) :
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ gradient quadPotential y i) x
          (EuclideanSpace.single i 1) = 1 := by
    rw [hcomp i, ContinuousLinearMap.fderiv]
    simp
  simp_rw [hterm]
  simp

@[grind =]
theorem gradient_firstCoordRC (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (fun y ↦ firstCoordRC hd y 0) x = EuclideanSpace.single ⟨0, hd⟩ 1 := by
  have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦ firstCoordRC hd y 0) =
      (EuclideanSpace.proj ⟨0, hd⟩ : StrongDual ℝ (EuclideanSpace ℝ (Fin d))) := rfl
  have hdual : (EuclideanSpace.proj ⟨0, hd⟩ : StrongDual ℝ (EuclideanSpace ℝ (Fin d))) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace.single ⟨0, hd⟩ 1) := by
    ext v
    simp [EuclideanSpace.inner_single_left]
  have hgrad : HasGradientAt (fun y : EuclideanSpace ℝ (Fin d) ↦ firstCoordRC hd y 0)
      (EuclideanSpace.single ⟨0, hd⟩ 1) x := by
    rw [hfun, hasGradientAt_iff_hasFDerivAt, ← hdual]
    exact (EuclideanSpace.proj ⟨0, hd⟩ : StrongDual ℝ (EuclideanSpace ℝ (Fin d))).hasFDerivAt
  exact hgrad.gradient

@[grind =]
theorem euclideanLaplacian_firstCoordRC (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d)) :
    euclideanLaplacian (fun y ↦ firstCoordRC hd y 0) x = 0 := by
  rw [euclideanLaplacian_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hconst : (fun y : EuclideanSpace ℝ (Fin d) ↦ gradient (fun u ↦ firstCoordRC hd u 0) y i) =
      fun _ ↦ (EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)) i := by
    funext y
    rw [gradient_firstCoordRC]
  rw [hconst]
  simp

private theorem rcCoareaMeasure_firstCoordRC_eq_map (hd : 0 < d) (z : ℝ) :
    rcCoareaMeasure (firstCoordRC hd) (WithLp.toLp 2 fun _ : Fin 1 ↦ z) =
      Measure.map (sliceEmbed hd z) (volume : Measure (EuclideanSpace ℝ (Fin (d - 1)))) := by
  have hdet (x : EuclideanSpace ℝ (Fin d)) :
      Real.sqrt (rcGramMatrix (firstCoordRC hd) x).det = 1 := by
    rw [rcGramMatrix_det_eq_norm_gradient_sq, gradient_firstCoordRC hd x]
    have hnorm : ‖EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)‖ = 1 :=
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 ⟨0, hd⟩
    simp [hnorm]
  rw [rcCoareaMeasure_def, rcSurfaceMeasure_def]
  have hwd : (fun x : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal ((Real.sqrt (rcGramMatrix (firstCoordRC hd) x).det)⁻¹)) = 1 := by
    funext x
    rw [hdet x]
    simp
  rw [hwd, withDensity_one, ← range_sliceEmbed hd z]
  have hvol_he : (volume : Measure (EuclideanSpace ℝ (Fin (d - 1)))) = μHE[d - 1] := by
    have h := InnerProductSpace.euclideanHausdorffMeasure_eq_volume
      (V := EuclideanSpace ℝ (Fin (d - 1)))
    rw [finrank_euclideanSpace_fin] at h
    exact h.symm
  rw [hvol_he, (sliceEmbed_isometry hd z).map_euclideanHausdorffMeasure]

private theorem quadPotential_fiber_lintegral (hd : 0 < d) {β : ℝ} (hβ : 0 < β) (z : ℝ) :
    ∫⁻ x, gibbsUnnormDensity β quadPotential x
        ∂(rcCoareaMeasure (firstCoordRC hd) (WithLp.toLp 2 fun _ : Fin 1 ↦ z)) =
      ENNReal.ofReal (Real.exp (-(β / 2) * z ^ 2) * (Real.sqrt (2 * Real.pi / β)) ^ (d - 1)) := by
  rw [rcCoareaMeasure_firstCoordRC_eq_map hd z,
    lintegral_map (measurable_gibbsUnnormDensity β measurable_quadPotential)
      (sliceEmbed_isometry hd z).continuous.measurable]
  have hsplit (y : EuclideanSpace ℝ (Fin (d - 1))) :
      gibbsUnnormDensity β quadPotential (sliceEmbed hd z y) =
        ENNReal.ofReal (Real.exp (-(β / 2) * z ^ 2)) *
          gibbsUnnormDensity β quadPotential y := by
    simp only [gibbsUnnormDensity_apply, quadPotential_apply, sliceEmbed_norm_sq hd z y]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  simp_rw [hsplit]
  rw [lintegral_const_mul _ (measurable_gibbsUnnormDensity β measurable_quadPotential),
    ← gibbsPartitionFun_def, gibbsPartitionFun_quadPotential hβ (d - 1),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]

private theorem quadPotential_gibbs_bounds (hd : 0 < d) {β : ℝ} (hβ : 0 < β) (z : ℝ) :
    0 < gibbsPartitionFun β (quadPotential : EuclideanSpace ℝ (Fin d) → ℝ) ∧
    gibbsPartitionFun β (quadPotential : EuclideanSpace ℝ (Fin d) → ℝ) ≠ ⊤ ∧
    0 < rcMarginalUnnormDensity β quadPotential (firstCoordRC hd)
      (WithLp.toLp 2 fun _ : Fin 1 ↦ z) ∧
    rcMarginalUnnormDensity β quadPotential (firstCoordRC hd)
      (WithLp.toLp 2 fun _ : Fin 1 ↦ z) ≠ ⊤ := by
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi / β) := Real.sqrt_pos.mpr (by positivity)
  have hZeq := gibbsPartitionFun_quadPotential hβ d
  have hZpos : 0 < gibbsPartitionFun β (quadPotential : EuclideanSpace ℝ (Fin d) → ℝ) := by
    rw [hZeq]; exact ENNReal.ofReal_pos.mpr (pow_pos hsqrt_pos d)
  have hZtop : gibbsPartitionFun β (quadPotential : EuclideanSpace ℝ (Fin d) → ℝ) ≠ ⊤ := by
    rw [hZeq]; exact ENNReal.ofReal_ne_top
  have hZval_pos : 0 < (Real.sqrt (2 * Real.pi / β)) ^ d := pow_pos hsqrt_pos d
  have hFpos : 0 < ENNReal.ofReal (Real.exp (-(β / 2) * z ^ 2) *
      (Real.sqrt (2 * Real.pi / β)) ^ (d - 1)) :=
    ENNReal.ofReal_pos.mpr (mul_pos (Real.exp_pos _) (pow_pos hsqrt_pos _))
  refine ⟨hZpos, hZtop, ?_, ?_⟩
  · rw [rcMarginalUnnormDensity_apply, hZeq, quadPotential_fiber_lintegral hd hβ z]
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top) hFpos.ne'
  · rw [rcMarginalUnnormDensity_apply, hZeq, quadPotential_fiber_lintegral hd hβ z]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hZval_pos).ne')
      ENNReal.ofReal_ne_top

theorem rcMarginalDensity_quadPotential (hd : 0 < d) {β : ℝ} (hβ : 0 < β) (z : ℝ) :
    rcMarginalDensity β quadPotential (firstCoordRC hd) (WithLp.toLp 2 fun _ : Fin 1 ↦ z) =
      Real.sqrt (β / (2 * Real.pi)) * Real.exp (-(β / 2) * z ^ 2) := by
  have hZ := gibbsPartitionFun_quadPotential hβ d
  have hfiber := quadPotential_fiber_lintegral hd hβ z
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi / β) := Real.sqrt_pos.mpr (by positivity)
  have hpow_pos : 0 < (Real.sqrt (2 * Real.pi / β)) ^ d := pow_pos hsqrt_pos d
  rw [rcMarginalDensity_apply, rcMarginalUnnormDensity_apply, hZ, hfiber,
    ← ENNReal.ofReal_inv_of_pos hpow_pos, ← ENNReal.ofReal_mul (inv_nonneg.mpr hpow_pos.le),
    ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hpow_pos.le)
      (mul_nonneg (Real.exp_pos _).le (pow_nonneg hsqrt_pos.le _)))]
  have hpow_split : (Real.sqrt (2 * Real.pi / β)) ^ d =
      Real.sqrt (2 * Real.pi / β) * (Real.sqrt (2 * Real.pi / β)) ^ (d - 1) := by
    have hd1 : d = (d - 1) + 1 := (Nat.sub_add_cancel hd).symm
    conv_lhs => rw [hd1, pow_succ, mul_comm]
  have hinv_sqrt : (Real.sqrt (2 * Real.pi / β))⁻¹ = Real.sqrt (β / (2 * Real.pi)) := by
    rw [← Real.sqrt_inv, inv_div]
  rw [hpow_split, mul_inv, mul_assoc, ← mul_assoc _ (Real.exp _),
    mul_comm ((Real.sqrt (2 * Real.pi / β)) ^ (d - 1))⁻¹ _, mul_assoc (Real.exp _),
    inv_mul_cancel₀ (pow_pos hsqrt_pos _).ne', mul_one, mul_comm, hinv_sqrt, mul_comm]

private theorem quadPotential_effective_expectation_const (hd : 0 < d) {β : ℝ} (hβ : 0 < β)
    (z : ℝ) {f : EuclideanSpace ℝ (Fin d) → ℝ} {c : ℝ}
    (hcongr : f =ᵐ[exactReconstructionMeasure β quadPotential (firstCoordRC hd)
      (WithLp.toLp 2 fun _ : Fin 1 ↦ z)] fun _ ↦ c) :
    ∫ x, f x ∂(exactReconstructionMeasure β quadPotential (firstCoordRC hd)
      (WithLp.toLp 2 fun _ : Fin 1 ↦ z)) = c := by
  let z₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ z
  obtain ⟨hZpos, hZtop, hmpos, hmtop⟩ := quadPotential_gibbs_bounds hd hβ z
  have hprob :
      IsProbabilityMeasure (exactReconstructionMeasure β quadPotential (firstCoordRC hd) z₀) :=
    isProbabilityMeasure_exactReconstructionMeasure hZpos hZtop hmpos hmtop
  rw [integral_congr_ae hcongr, integral_const, Measure.real_def, hprob.measure_univ,
    ENNReal.toReal_one, one_smul]

theorem effectiveDriftIto_quadPotential (hd : 0 < d) {β : ℝ} (hβ : 0 < β) (z : ℝ) :
    effectiveDriftIto β quadPotential (firstCoordRC hd) (WithLp.toLp 2 fun _ : Fin 1 ↦ z) 0 =
      -z := by
  let z₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ z
  have hmeas_rc : Measurable (firstCoordRC hd) := (isRegularReactionCoord_firstCoordRC hd).1
  have hcongr : (fun x ↦ langevinGenerator β quadPotential (fun y ↦ firstCoordRC hd y 0) x)
      =ᵐ[exactReconstructionMeasure β quadPotential (firstCoordRC hd) z₀] fun _ ↦ -z := by
    filter_upwards [ae_exactReconstructionMeasure_eq quadPotential hmeas_rc z₀] with x hx
    have hx0 : x ⟨0, hd⟩ = z := by simpa [z₀] using congr_fun (congr_arg WithLp.ofLp hx) 0
    rw [langevinGenerator_apply, gradient_quadPotential, gradient_firstCoordRC hd x,
      euclideanLaplacian_firstCoordRC hd x, mul_zero, add_zero,
      EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real, hx0]
  exact quadPotential_effective_expectation_const hd hβ z hcongr

theorem effectiveDriftLiteral_quadPotential (hd : 0 < d) {β : ℝ} (hβ : 0 < β) (z : ℝ) :
    effectiveDriftLiteral β quadPotential (firstCoordRC hd)
      (WithLp.toLp 2 fun _ : Fin 1 ↦ z) 0 = -z + β⁻¹ * d := by
  let z₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ z
  have hmeas_rc : Measurable (firstCoordRC hd) := (isRegularReactionCoord_firstCoordRC hd).1
  have hcongr : (fun x ↦ -inner ℝ (gradient quadPotential x)
      (gradient (fun y ↦ firstCoordRC hd y 0) x) + β⁻¹ * euclideanLaplacian quadPotential x)
      =ᵐ[exactReconstructionMeasure β quadPotential (firstCoordRC hd) z₀]
      fun _ ↦ -z + β⁻¹ * d := by
    filter_upwards [ae_exactReconstructionMeasure_eq quadPotential hmeas_rc z₀] with x hx
    have hx0 : x ⟨0, hd⟩ = z := by simpa [z₀] using congr_fun (congr_arg WithLp.ofLp hx) 0
    rw [gradient_quadPotential, gradient_firstCoordRC hd x, euclideanLaplacian_quadPotential,
      EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real, hx0]
  exact quadPotential_effective_expectation_const hd hβ z hcongr

theorem effectiveDiffusionSq_quadPotential (hd : 0 < d) {β : ℝ} (hβ : 0 < β) (z : ℝ) :
    effectiveDiffusionSq β quadPotential (firstCoordRC hd) (WithLp.toLp 2 fun _ : Fin 1 ↦ z) =
      1 := by
  have hcongr : (fun x ↦ ‖gradient (fun y ↦ firstCoordRC hd y 0) x‖ ^ 2) = fun _ ↦ (1 : ℝ) := by
    funext x
    rw [gradient_firstCoordRC hd x]
    have hnorm : ‖EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)‖ = 1 :=
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 ⟨0, hd⟩
    simp [hnorm]
  exact quadPotential_effective_expectation_const hd hβ z (Eventually.of_forall (congrFun hcongr))

private theorem gaussian_density_hasDerivAt {β : ℝ} (u : ℝ) :
    let ρ : ℝ → ℝ := fun t ↦ Real.sqrt (β / (2 * Real.pi)) * Real.exp (-(β / 2) * t ^ 2)
    HasDerivAt ρ (-β * u * ρ u) u := by
  intro ρ
  have h1 : HasDerivAt (fun t ↦ -(β / 2) * t ^ 2) (-β * u) u := by
    convert ((hasDerivAt_pow 2 u).const_mul (-(β / 2))) using 1
    ring
  convert (h1.exp).const_mul (Real.sqrt (β / (2 * Real.pi))) using 1
  dsimp [ρ]
  ring

theorem fokkerPlanckResidual1D_gaussian_ito_eq_zero {β : ℝ} (hβ : 0 < β) (z : ℝ) :
    let ρ : ℝ → ℝ := fun u ↦ Real.sqrt (β / (2 * Real.pi)) * Real.exp (-(β / 2) * u ^ 2)
    fokkerPlanckResidual1D β (fun u ↦ -u) (fun _ ↦ 1) ρ z = 0 := by
  intro ρ
  have hρ_deriv : ∀ u : ℝ, HasDerivAt ρ (-β * u * ρ u) u := gaussian_density_hasDerivAt
  have hdrift : HasDerivAt (fun u ↦ (-u) * ρ u) ((-1 + β * z ^ 2) * ρ z) z := by
    have h : HasDerivAt (fun u ↦ (-u) * ρ u) (-1 * ρ z + (-z) * (-β * z * ρ z)) z :=
      (hasDerivAt_id z).neg.mul (hρ_deriv z)
    convert h using 1
    ring
  have hdiff1 : (fun u ↦ (1 : ℝ) * ρ u) = ρ := funext fun _ ↦ one_mul _
  have hderiv1 : deriv (fun u ↦ (1 : ℝ) * ρ u) = fun u ↦ -β * u * ρ u := by
    rw [hdiff1]
    exact funext fun u ↦ (hρ_deriv u).deriv
  have hdiff2 : HasDerivAt (fun u ↦ -β * u * ρ u) ((-β + β ^ 2 * z ^ 2) * ρ z) z := by
    have h : HasDerivAt (fun u ↦ (-β * u) * ρ u)
        (-β * 1 * ρ z + (-β * z) * (-β * z * ρ z)) z :=
      ((hasDerivAt_id z).const_mul (-β)).mul (hρ_deriv z)
    convert h using 1
    ring
  rw [fokkerPlanckResidual1D_apply, hdrift.deriv, hderiv1, hdiff2.deriv]
  field_simp [hβ.ne']
  ring

theorem fokkerPlanckResidual1D_gaussian_literal_eq {β : ℝ} (hβ : 0 < β) (d : ℕ) (z : ℝ) :
    let ρ : ℝ → ℝ := fun u ↦ Real.sqrt (β / (2 * Real.pi)) * Real.exp (-(β / 2) * u ^ 2)
    fokkerPlanckResidual1D β (fun u ↦ -u + β⁻¹ * d) (fun _ ↦ 1) ρ z = (d : ℝ) * z * ρ z := by
  intro ρ
  have hρ_deriv : ∀ u : ℝ, HasDerivAt ρ (-β * u * ρ u) u := gaussian_density_hasDerivAt
  have hdrift : HasDerivAt (fun u ↦ (-u + β⁻¹ * d) * ρ u)
      ((-1 + β * z ^ 2 - (d : ℝ) * z) * ρ z) z := by
    have h : HasDerivAt (fun u ↦ (-u + β⁻¹ * (d : ℝ)) * ρ u)
        (-1 * ρ z + (-z + β⁻¹ * (d : ℝ)) * (-β * z * ρ z)) z :=
      ((hasDerivAt_id z).neg.add_const (β⁻¹ * (d : ℝ))).mul (hρ_deriv z)
    convert h using 1
    field_simp [hβ.ne']; ring
  have hdiff1 : (fun u ↦ (1 : ℝ) * ρ u) = ρ := funext fun _ ↦ one_mul _
  have hderiv1 : deriv (fun u ↦ (1 : ℝ) * ρ u) = fun u ↦ -β * u * ρ u := by
    rw [hdiff1]
    exact funext fun u ↦ (hρ_deriv u).deriv
  have hdiff2 : HasDerivAt (fun u ↦ -β * u * ρ u) ((-β + β ^ 2 * z ^ 2) * ρ z) z := by
    have h : HasDerivAt (fun u ↦ (-β * u) * ρ u)
        (-β * 1 * ρ z + (-β * z) * (-β * z * ρ z)) z :=
      ((hasDerivAt_id z).const_mul (-β)).mul (hρ_deriv z)
    convert h using 1
    ring
  rw [fokkerPlanckResidual1D_apply, hdrift.deriv, hderiv1, hdiff2.deriv]
  field_simp [hβ.ne']
  ring

theorem fokkerPlanckResidual1D_quadratic_ito_eq_zero (hd : 0 < d) {β : ℝ} (hβ : 0 < β)
    (z : ℝ) :
    fokkerPlanckResidual1D β
      (fun u ↦ effectiveDriftIto β quadPotential (firstCoordRC hd)
        (WithLp.toLp 2 fun _ : Fin 1 ↦ u) 0)
      (fun u ↦ effectiveDiffusionSq β quadPotential (firstCoordRC hd)
        (WithLp.toLp 2 fun _ : Fin 1 ↦ u))
      (fun u ↦ rcMarginalDensity β quadPotential (firstCoordRC hd)
        (WithLp.toLp 2 fun _ : Fin 1 ↦ u)) z = 0 := by
  have hb : (fun u ↦ effectiveDriftIto β quadPotential (firstCoordRC hd)
      (WithLp.toLp 2 fun _ : Fin 1 ↦ u) 0) = fun u ↦ -u :=
    funext fun u ↦ effectiveDriftIto_quadPotential hd hβ u
  have hσ : (fun u ↦ effectiveDiffusionSq β quadPotential (firstCoordRC hd)
      (WithLp.toLp 2 fun _ : Fin 1 ↦ u)) = fun _ ↦ 1 :=
    funext fun u ↦ effectiveDiffusionSq_quadPotential hd hβ u
  have hρ : (fun u ↦ rcMarginalDensity β quadPotential (firstCoordRC hd)
      (WithLp.toLp 2 fun _ : Fin 1 ↦ u)) =
      fun u ↦ Real.sqrt (β / (2 * Real.pi)) * Real.exp (-(β / 2) * u ^ 2) :=
    funext fun u ↦ rcMarginalDensity_quadPotential hd hβ u
  rw [hb, hσ, hρ]
  exact fokkerPlanckResidual1D_gaussian_ito_eq_zero hβ z

theorem fokkerPlanckResidual1D_quadratic_literal_ne_zero (hd : 0 < d) {β : ℝ} (hβ : 0 < β)
    {z : ℝ} (hz : z ≠ 0) :
    fokkerPlanckResidual1D β
      (fun u ↦ effectiveDriftLiteral β quadPotential (firstCoordRC hd)
        (WithLp.toLp 2 fun _ : Fin 1 ↦ u) 0)
      (fun u ↦ effectiveDiffusionSq β quadPotential (firstCoordRC hd)
        (WithLp.toLp 2 fun _ : Fin 1 ↦ u))
      (fun u ↦ rcMarginalDensity β quadPotential (firstCoordRC hd)
        (WithLp.toLp 2 fun _ : Fin 1 ↦ u)) z ≠ 0 := by
  have hb : (fun u ↦ effectiveDriftLiteral β quadPotential (firstCoordRC hd)
      (WithLp.toLp 2 fun _ : Fin 1 ↦ u) 0) = fun u ↦ -u + β⁻¹ * d :=
    funext fun u ↦ effectiveDriftLiteral_quadPotential hd hβ u
  have hσ : (fun u ↦ effectiveDiffusionSq β quadPotential (firstCoordRC hd)
      (WithLp.toLp 2 fun _ : Fin 1 ↦ u)) = fun _ ↦ 1 :=
    funext fun u ↦ effectiveDiffusionSq_quadPotential hd hβ u
  have hρ : (fun u ↦ rcMarginalDensity β quadPotential (firstCoordRC hd)
      (WithLp.toLp 2 fun _ : Fin 1 ↦ u)) =
      fun u ↦ Real.sqrt (β / (2 * Real.pi)) * Real.exp (-(β / 2) * u ^ 2) :=
    funext fun u ↦ rcMarginalDensity_quadPotential hd hβ u
  rw [hb, hσ, hρ, fokkerPlanckResidual1D_gaussian_literal_eq hβ d z]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hρ_pos : 0 < Real.sqrt (β / (2 * Real.pi)) * Real.exp (-(β / 2) * z ^ 2) :=
    mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.exp_pos _)
  exact mul_ne_zero (mul_ne_zero hd_pos.ne' hz) hρ_pos.ne'

end QuadraticWitness

end EffectiveDynamics

end Papers.arxiv_2002_09324
