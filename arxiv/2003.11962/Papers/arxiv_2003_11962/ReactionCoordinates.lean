module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannes Vandecasteele, Giovannni Samaey, 'A
   micro-macro Markov chain Monte Carlo method for molecular dynamics using reaction coordinate
   proposals II: indirect reconstruction', arXiv:2003.11962 (v1),
   https://arxiv.org/abs/2003.11962v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.MeasureTheory.RectifiableSlicing
public import PaperLib.Probability.MonteCarlo.DelayedAcceptance
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian

import TauCeti.Analysis.InnerProductSpace.NormDet
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Reaction Coordinates, Co-Area Free Energy, and Direct-Reconstruction Micro-Macro MCMC

This module formalizes the introductory Gibbs-sampling setup, reaction-coordinate co-area calculus,
Helmholtz free energy, conditional direct-reconstruction measures, effective Langevin coefficients,
and the two-stage direct-reconstruction micro-macro Markov chain Monte Carlo (mM-MCMC) transition
kernel from `arXiv:2003.11962v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2003_11962.boltzmannWeight`, `Papers.arxiv_2003_11962.partitionFunction`,
  `Papers.arxiv_2003_11962.gibbsPDF`, `Papers.arxiv_2003_11962.gibbsMeasure`.
* `Papers.arxiv_2003_11962.reactionLevelSet`, `Papers.arxiv_2003_11962.scalarReactionCoord`,
  `Papers.arxiv_2003_11962.coareaJacobian`,
  `Papers.arxiv_2003_11962.integral_eq_integral_reactionLevelSet`,
  `Papers.arxiv_2003_11962.fiberBoltzmannIntegral`,
  `Papers.arxiv_2003_11962.marginalReactionPDF`, `Papers.arxiv_2003_11962.freeEnergy`,
  `Papers.arxiv_2003_11962.map_gibbsMeasure_eq_withDensity_marginalReactionPDF`,
  `Papers.arxiv_2003_11962.directReconstructMeasure`,
  `Papers.arxiv_2003_11962.integral_gibbsMeasure_eq_integral_directReconstructMeasure`.
* `Papers.arxiv_2003_11962.laplacian_eq_sum_deriv_single`,
  `Papers.arxiv_2003_11962.effectiveDriftIntegrand`,
  `Papers.arxiv_2003_11962.effectiveDiffusionIntegrand`,
  `Papers.arxiv_2003_11962.effectiveDrift`, `Papers.arxiv_2003_11962.effectiveDiffusionSq`.
* `Papers.arxiv_2003_11962.coarseAcceptProb`, `Papers.arxiv_2003_11962.coarseMHKernel`,
  `Papers.arxiv_2003_11962.directMicroAcceptProb`,
  `Papers.arxiv_2003_11962.directProposalPDF`,
  `Papers.arxiv_2003_11962.mhAcceptProb_directProposalPDF_eq_directMicroAcceptProb`,
  `Papers.arxiv_2003_11962.directMMKernel`,
  `Papers.arxiv_2003_11962.isMarkovKernel_directMMKernel`,
  `Papers.arxiv_2003_11962.isReversible_directMMKernel`,
  `Papers.arxiv_2003_11962.invariant_directMMKernel`.

## Source correspondence

* `main2.tex`:
  * , `\eqref{eq:mu}`: `boltzmannWeight`, `partitionFunction`,
    `gibbsPDF`, `gibbsMeasure`, `isProbabilityMeasure_gibbsMeasure`,
    `gibbsMeasure_eq_withDensity_gibbsPDF`, `integral_gibbsMeasure`.
  * , `\eqref{eq:freeenergy}`, `\eqref{eq:coarea}`, `\eqref{eq:nu}`,
    `\eqref{eq:effdyncoef}`: `reactionLevelSet`, `scalarReactionCoord`, `coareaJacobian`,
    `coareaJacobian_scalarReactionCoord`, `coareaJacobian_scalarReactionCoord_eq_norm_gradient`,
    `integral_eq_integral_reactionLevelSet`, `fiberBoltzmannIntegral`, `marginalReactionPDF`,
    `freeEnergy`, `integral_fiberBoltzmannIntegral_eq_partitionFunction`,
    `integral_marginalReactionPDF_eq_one`, `map_gibbsMeasure_eq_withDensity_marginalReactionPDF`,
    `exp_neg_mul_freeEnergy`, `directReconstructMeasure`, `effectiveDrift`, `effectiveDiffusionSq`.
  * , `\eqref{eq:coarseacceptancerate}`, `\eqref{eq:microalpha}`,
    `\eqref{eq:q}`, `\eqref{eq:mMtransitionkernel}`: `coarseAcceptProb`, `coarseMHKernel`,
    `directMicroAcceptProb`, `directProposalPDF`,
    `mhAcceptProb_directProposalPDF_eq_directMicroAcceptProb`, `directMMKernel`,
    `isMarkovKernel_directMMKernel`, `isReversible_directMMKernel`, `invariant_directMMKernel`.

## Formalization Notes

* In `\eqref{eq:mMtransitionkernel}` (`main2.tex`, lines 186–190),
  the diagonal `x' = x` entry is printed as
  `∫_{ℝ^d} α_F(y | x) \bar{ν}(y | ξ(y)) α_{CG}(ξ(y) | ξ(x)) q_0(ξ(y) | ξ(x)) dy`, omitting
  `1 - ·` for the combined macroscopic and microscopic rejection probability described in the
  surrounding algorithm text (lines 167 and 181). Without `1 - ·`, the literal expression
  `paperUncomplementedDirectMMMeasure` assigns total mass `2 ≠ 1` on the 2D harmonic-Gaussian
  model (`paperUncomplementedDirectMMMeasure_univ_ne_one_harmonic` in `DirectBenchmarks`), whereas
  `directMMKernel` uses the exact complement `1 - ∫⁻ y, directAcceptedDensity ... x y` and is a
  reversible Markov kernel (`isMarkovKernel_directMMKernel`, `isReversible_directMMKernel`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Laplacian Topology

namespace Papers.arxiv_2003_11962

/-! ### Part 1: Microscopic Boltzmann Weights and Gibbs Measures -/

/-- Unnormalized microscopic Boltzmann weight $\exp(-\beta V(x))$ on $\mathbb{R}^d$. -/
noncomputable def boltzmannWeight {d : ℕ} (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := Real.exp (-β * V x)

/-- Definitional unfolding of `boltzmannWeight`. -/
theorem boltzmannWeight_def {d : ℕ} (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    boltzmannWeight β V = fun x ↦ Real.exp (-β * V x) := rfl

/-- Pointwise evaluation of `boltzmannWeight`. -/
@[simp, grind =] theorem boltzmannWeight_apply {d : ℕ} (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : boltzmannWeight β V x = Real.exp (-β * V x) := rfl

/-- Strict positivity of `boltzmannWeight` at every state $x \in \mathbb{R}^d$. -/
theorem boltzmannWeight_pos {d : ℕ} (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : 0 < boltzmannWeight β V x := Real.exp_pos _

/-- Nonnegativity of `boltzmannWeight` at every state $x \in \mathbb{R}^d$. -/
theorem boltzmannWeight_nonneg {d : ℕ} (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ boltzmannWeight β V x := (boltzmannWeight_pos β V x).le

/-- Borel measurability of `boltzmannWeight` whenever $V$ is measurable. -/
theorem measurable_boltzmannWeight {d : ℕ} (β : ℝ) {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : Measurable V) : Measurable (boltzmannWeight β V) :=
  Real.continuous_exp.measurable.comp (measurable_const.mul hV)

/-- Microscopic partition function $Z_V = \int_{\mathbb{R}^d} \exp(-\beta V(x))\,\mathrm{d}x$. -/
noncomputable def partitionFunction {d : ℕ} (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x, boltzmannWeight β V x

/-- Definitional unfolding of `partitionFunction`. -/
theorem partitionFunction_def {d : ℕ} (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    partitionFunction β V = ∫ x, boltzmannWeight β V x := rfl

/-- Nonnegativity of `partitionFunction`. -/
theorem partitionFunction_nonneg {d : ℕ} (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ partitionFunction β V := integral_nonneg (boltzmannWeight_nonneg β V)

/-- Strict positivity of `partitionFunction` when `boltzmannWeight β V` is Lebesgue integrable. -/
theorem partitionFunction_pos {d : ℕ} {β : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hInt : Integrable (boltzmannWeight β V) volume) :
    0 < partitionFunction β V := by
  have hsupp : Function.support (boltzmannWeight β V) = univ :=
    eq_univ_of_forall fun x ↦ (boltzmannWeight_pos β V x).ne'
  rw [partitionFunction_def,
    integral_pos_iff_support_of_nonneg_ae (ae_of_all _ (boltzmannWeight_nonneg β V)) hInt, hsupp]
  exact Measure.measure_univ_pos.mpr (NeZero.ne volume)

/-- Lower Lebesgue integral of `ENNReal.ofReal ∘ boltzmannWeight` equals
`ENNReal.ofReal (partitionFunction β V)` when `boltzmannWeight β V` is integrable. -/
theorem lintegral_ofReal_boltzmannWeight_eq {d : ℕ} {β : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hInt : Integrable (boltzmannWeight β V) volume) :
    ∫⁻ x, ENNReal.ofReal (boltzmannWeight β V x) = ENNReal.ofReal (partitionFunction β V) :=
  (ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ (boltzmannWeight_nonneg β V))).symm

/-- Normalized Lebesgue probability density $Z_V^{-1} \exp(-\beta V(x))$ of the Gibbs measure. -/
noncomputable def gibbsPDF {d : ℕ} (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := (partitionFunction β V)⁻¹ * boltzmannWeight β V x

/-- Definitional unfolding of `gibbsPDF`. -/
theorem gibbsPDF_def {d : ℕ} (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    gibbsPDF β V = fun x ↦ (partitionFunction β V)⁻¹ * boltzmannWeight β V x := rfl

/-- Pointwise evaluation of `gibbsPDF`. -/
@[simp, grind =] theorem gibbsPDF_apply {d : ℕ} (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gibbsPDF β V x = (partitionFunction β V)⁻¹ * boltzmannWeight β V x := rfl

/-- Nonnegativity of `gibbsPDF` at every state $x \in \mathbb{R}^d$. -/
theorem gibbsPDF_nonneg {d : ℕ} (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ gibbsPDF β V x :=
  mul_nonneg (inv_nonneg.mpr (partitionFunction_nonneg β V)) (boltzmannWeight_nonneg β V x)

/-- Strict positivity of `gibbsPDF` when `boltzmannWeight β V` is integrable. -/
theorem gibbsPDF_pos {d : ℕ} {β : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hInt : Integrable (boltzmannWeight β V) volume)
    (x : EuclideanSpace ℝ (Fin d)) : 0 < gibbsPDF β V x :=
  mul_pos (inv_pos.mpr (partitionFunction_pos hInt)) (boltzmannWeight_pos β V x)

/-- Borel measurability of `gibbsPDF` when $V$ is measurable. -/
theorem measurable_gibbsPDF {d : ℕ} (β : ℝ) {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : Measurable V) : Measurable (gibbsPDF β V) :=
  measurable_const.mul (measurable_boltzmannWeight β hV)

/-- Lebesgue integrability of `gibbsPDF` when `boltzmannWeight β V` is integrable. -/
theorem integrable_gibbsPDF {d : ℕ} {β : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hInt : Integrable (boltzmannWeight β V) volume) : Integrable (gibbsPDF β V) volume :=
  hInt.const_mul (partitionFunction β V)⁻¹

/-- Unit normalization $\int_{\mathbb{R}^d} \mu(x)\,\mathrm{d}x = 1$ of `gibbsPDF`. -/
theorem integral_gibbsPDF_eq_one {d : ℕ} {β : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hInt : Integrable (boltzmannWeight β V) volume) :
    ∫ x, gibbsPDF β V x = 1 := by
  rw [gibbsPDF_def, integral_const_mul, ← partitionFunction_def,
    inv_mul_cancel₀ (partitionFunction_pos hInt).ne']

/-- Microscopic Gibbs measure $\mathrm{d}\mu(x) = Z_V^{-1} \exp(-\beta V(x))\,\mathrm{d}x$ on
$\mathbb{R}^d$. -/
noncomputable def gibbsMeasure {d : ℕ} (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  ProbabilityTheory.normalizedDensityMeasure volume
    (fun x ↦ ENNReal.ofReal (boltzmannWeight β V x))

/-- Definitional unfolding of `gibbsMeasure`. -/
theorem gibbsMeasure_def {d : ℕ} (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ) :
    gibbsMeasure β V = ProbabilityTheory.normalizedDensityMeasure volume
      (fun x ↦ ENNReal.ofReal (boltzmannWeight β V x)) := rfl

/-- Under Lebesgue integrability of `boltzmannWeight β V`, `gibbsMeasure β V` is a probability
measure. -/
theorem isProbabilityMeasure_gibbsMeasure {d : ℕ} {β : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hInt : Integrable (boltzmannWeight β V) volume) :
    IsProbabilityMeasure (gibbsMeasure β V) := by
  have hl := lintegral_ofReal_boltzmannWeight_eq hInt
  exact ProbabilityTheory.isProbabilityMeasure_normalizedDensityMeasure
    (hl ▸ ENNReal.ofReal_pos.mpr (partitionFunction_pos hInt)) (hl ▸ ENNReal.ofReal_ne_top)

/-- Identification of `gibbsMeasure` with `volume.withDensity` weighted by `gibbsPDF`. -/
theorem gibbsMeasure_eq_withDensity_gibbsPDF {d : ℕ} {β : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : Measurable V) (hInt : Integrable (boltzmannWeight β V) volume) :
    gibbsMeasure β V = volume.withDensity (fun x ↦ ENNReal.ofReal (gibbsPDF β V x)) := by
  have hZ : 0 < partitionFunction β V := partitionFunction_pos hInt
  have hp : Measurable (fun x ↦ ENNReal.ofReal (boltzmannWeight β V x)) :=
    (measurable_boltzmannWeight β hV).ennreal_ofReal
  rw [gibbsMeasure_def, ProbabilityTheory.normalizedDensityMeasure_def,
    lintegral_ofReal_boltzmannWeight_eq hInt, ← ENNReal.ofReal_inv_of_pos hZ,
    ← withDensity_smul _ hp]
  refine withDensity_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [Pi.smul_apply, smul_eq_mul, gibbsPDF_apply, ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le)]

/-- Bochner expectation of $f : \mathbb{R}^d \to \mathbb{R}$ against `gibbsMeasure` equals
$\int_{\mathbb{R}^d} f(x)\,\mu(x)\,\mathrm{d}x$. -/
theorem integral_gibbsMeasure {d : ℕ} {β : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : Measurable V) (hInt : Integrable (boltzmannWeight β V) volume)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ x, f x ∂(gibbsMeasure β V) = ∫ x, f x * gibbsPDF β V x := by
  have hg : Measurable (fun x ↦ ENNReal.ofReal (gibbsPDF β V x)) :=
    (measurable_gibbsPDF β hV).ennreal_ofReal
  rw [gibbsMeasure_eq_withDensity_gibbsPDF hV hInt,
    integral_withDensity_eq_integral_toReal_smul hg (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (gibbsPDF_nonneg β V x), smul_eq_mul, mul_comm]

/-! ### Part 2: Reaction Coordinates, Co-Area Formula, Free Energy, and Direct Reconstruction -/

section ReactionCoordinatesAndCoarea

variable {d n : ℕ}

/-- Constant-reaction-coordinate level set $\Sigma(z) = \{x \in \mathbb{R}^d \mid \xi(x) = z\}$. -/
def reactionLevelSet (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin d)) := ξ ⁻¹' {z}

/-- Definitional unfolding of `reactionLevelSet`. -/
theorem reactionLevelSet_def (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) : reactionLevelSet ξ z = ξ ⁻¹' {z} := rfl

/-- Membership in `reactionLevelSet ξ z` holds if and only if $\xi(x) = z$. -/
@[simp, grind =] theorem mem_reactionLevelSet
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ reactionLevelSet ξ z ↔ ξ x = z := Iff.rfl

/-- Embedding of a scalar reaction coordinate $\xi_0 : \mathbb{R}^d \to \mathbb{R}$ into
$\mathbb{R}^1$. -/
noncomputable def scalarReactionCoord (ξ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (ξ₀ x)

/-- Definitional unfolding of `scalarReactionCoord`. -/
theorem scalarReactionCoord_def (ξ₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    scalarReactionCoord ξ₀ = fun x ↦ EuclideanSpace.single 0 (ξ₀ x) := rfl

/-- Pointwise evaluation of `scalarReactionCoord`. -/
@[simp, grind =] theorem scalarReactionCoord_apply (ξ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    scalarReactionCoord ξ₀ x = EuclideanSpace.single 0 (ξ₀ x) := rfl

/-- Co-area Jacobian $J_\xi(x) = \mathrm{normDet}((D\xi(x))^*)$ of $\xi : \mathbb{R}^d \to
\mathbb{R}^n$. -/
noncomputable def coareaJacobian
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (fderiv ℝ ξ x).adjoint.normDet

/-- Definitional unfolding of `coareaJacobian`. -/
theorem coareaJacobian_def (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) :
    coareaJacobian ξ = fun x ↦ (fderiv ℝ ξ x).adjoint.normDet := rfl

/-- Pointwise evaluation of `coareaJacobian`. -/
@[simp, grind =] theorem coareaJacobian_apply
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin d)) :
    coareaJacobian ξ x = (fderiv ℝ ξ x).adjoint.normDet := rfl

/-- Nonnegativity of `coareaJacobian`. -/
theorem coareaJacobian_nonneg (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ coareaJacobian ξ x := LinearMap.normDet_nonneg _

/-- Borel measurability of `coareaJacobian`. -/
theorem measurable_coareaJacobian (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) :
    Measurable (coareaJacobian ξ) :=
  (_root_.ContinuousLinearMap.continuous_normDet.comp
    ContinuousLinearMap.adjoint.continuous).measurable.comp (measurable_fderiv ℝ ξ)

private noncomputable def realToEuclideanFinOneLIE : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun r := EuclideanSpace.single 0 r
  map_add' a b := by ext i; fin_cases i; simp
  map_smul' c a := by ext i; fin_cases i; simp
  invFun v := v 0
  left_inv r := by simp
  right_inv v := by ext i; fin_cases i; simp
  norm_map' r := by simp [PiLp.norm_single]

/-- For a scalar reaction coordinate $\xi_0 : \mathbb{R}^d \to \mathbb{R}$, the co-area Jacobian of
`scalarReactionCoord ξ₀` equals $\lVert D\xi_0(x) \rVert$. -/
theorem coareaJacobian_scalarReactionCoord (ξ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    coareaJacobian (scalarReactionCoord ξ₀) x = ‖fderiv ℝ ξ₀ x‖ := by
  have hcomp : scalarReactionCoord ξ₀ =
      realToEuclideanFinOneLIE.toContinuousLinearEquiv ∘ ξ₀ := rfl
  rw [coareaJacobian_apply, hcomp, realToEuclideanFinOneLIE.toContinuousLinearEquiv.comp_fderiv]
  set A : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := fderiv ℝ ξ₀ x
  set e := realToEuclideanFinOneLIE
  let hb : OrthonormalBasis (Fin 1) ℝ (EuclideanSpace ℝ (Fin 1)) :=
    EuclideanSpace.basisFun (Fin 1) ℝ
  have hsq := ((e.toContinuousLinearEquiv : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)).comp A).adjoint
    |>.toLinearMap.normDet_sq_eq_det_gram hb
  rw [Matrix.det_unique] at hsq
  simp only [Matrix.gram_apply, real_inner_self_eq_norm_sq, RCLike.ofReal_real_eq_id, id_eq] at hsq
  have he1 : hb default = e 1 := by
    ext i; fin_cases i
    change (EuclideanSpace.basisFun (Fin 1) ℝ 0) 0 = (e 1) 0
    simp [EuclideanSpace.basisFun_apply, e, realToEuclideanFinOneLIE]
  have hadj : (((e.toContinuousLinearEquiv : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)).comp A).adjoint)
      (hb default) = A.adjoint 1 := by
    apply ext_inner_right ℝ; intro v
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.comp_apply, he1]
    exact e.inner_map_map 1 (A v)
  have hnormA : ‖A.adjoint 1‖ = ‖A‖ := by
    rw [← ContinuousLinearMap.coe_coe, ← LinearMap.normDet_eq_norm_apply_one A.adjoint.toLinearMap,
      ContinuousLinearMap.normDet_adjoint_eq_norm]
  rw [ContinuousLinearMap.coe_coe, hadj, hnormA] at hsq
  exact (sq_eq_sq₀ (LinearMap.normDet_nonneg _) (norm_nonneg A)).mp hsq

/-- For a scalar reaction coordinate $\xi_0 : \mathbb{R}^d \to \mathbb{R}$, the co-area Jacobian of
`scalarReactionCoord ξ₀` equals $\lVert \nabla \xi_0(x) \rVert$. -/
theorem coareaJacobian_scalarReactionCoord_eq_norm_gradient
    (ξ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    coareaJacobian (scalarReactionCoord ξ₀) x = ‖gradient ξ₀ x‖ := by
  rw [coareaJacobian_scalarReactionCoord, gradient, LinearIsometryEquiv.norm_map]

private lemma setLIntegral_preimage_eq_setLIntegral_reactionLevelSet {K : ℝ≥0}
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hnd : n ≤ d) (hξ : LipschitzWith K ξ) (hJ : ∀ᵐ x ∂volume, 0 < coareaJacobian ξ x)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S)
    {g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x in ξ ⁻¹' S, g x = ∫⁻ z in S, ∫⁻ x in reactionLevelSet ξ z,
      ENNReal.ofReal (coareaJacobian ξ x)⁻¹ * g x ∂μHE[d - n] := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) ≤
      Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by simpa [finrank_euclideanSpace_fin] using hnd
  have hpre : NullMeasurableSet (ξ ⁻¹' S) volume :=
    (hS.preimage hξ.continuous.measurable).nullMeasurableSet
  have hg' : Measurable (fun x ↦ ENNReal.ofReal (coareaJacobian ξ x)⁻¹ * g x) :=
    (measurable_coareaJacobian ξ).inv.ennreal_ofReal.mul hg
  have hco := hξ.lintegral_normDet_adjoint_fderiv_mul_eq_lintegral_setLIntegral_fiber hdim hpre hg'
  simp only [finrank_euclideanSpace_fin] at hco
  have hlhs : ∫⁻ x in ξ ⁻¹' S, g x = ∫⁻ x in ξ ⁻¹' S,
      ENNReal.ofReal (fderiv ℝ ξ x).adjoint.normDet *
        (ENNReal.ofReal (coareaJacobian ξ x)⁻¹ * g x) := by
    refine setLIntegral_congr_fun_ae (hS.preimage hξ.continuous.measurable) ?_
    filter_upwards [hJ] with x hx _
    rw [← coareaJacobian_apply, ← mul_assoc, ← ENNReal.ofReal_mul (coareaJacobian_nonneg ξ x),
      mul_inv_cancel₀ hx.ne', ENNReal.ofReal_one, one_mul]
  rw [hlhs, hco, ← lintegral_indicator hS]
  refine lintegral_congr fun z ↦ ?_
  by_cases hz : z ∈ S
  · have hinter : ξ ⁻¹' S ∩ ξ ⁻¹' {z} = reactionLevelSet ξ z := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_reactionLevelSet]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rwa [h], h⟩⟩
    rw [indicator_of_mem hz, hinter]
  · have hinter : ξ ⁻¹' S ∩ ξ ⁻¹' {z} = ∅ :=
      eq_empty_of_forall_notMem fun _ ⟨hxS, hxz⟩ ↦ hz (hxz ▸ hxS)
    rw [indicator_of_notMem hz, hinter, setLIntegral_empty]

private lemma coarea_bochner_bundle {K : ℝ≥0}
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hnd : n ≤ d) (hξ : LipschitzWith K ξ) (hJ : ∀ᵐ x ∂volume, 0 < coareaJacobian ξ x)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Integrable f volume) :
    (∀ᵐ z ∂volume, IntegrableOn (fun x ↦ (coareaJacobian ξ x)⁻¹ * f x)
        (reactionLevelSet ξ z) μHE[d - n]) ∧
      Integrable (fun z ↦ ∫ x in reactionLevelSet ξ z,
        (coareaJacobian ξ x)⁻¹ * f x ∂μHE[d - n]) volume ∧
      ∫ x, f x = ∫ z, ∫ x in reactionLevelSet ξ z,
        (coareaJacobian ξ x)⁻¹ * f x ∂μHE[d - n] := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) ≤
      Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by simpa [finrank_euclideanSpace_fin] using hnd
  let h : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (coareaJacobian ξ x)⁻¹ * f x
  have hh : AEStronglyMeasurable h (volume.restrict univ) := by
    rw [Measure.restrict_univ]
    exact (measurable_coareaJacobian ξ).inv.aestronglyMeasurable.mul hf.aestronglyMeasurable
  have hae : (fun x ↦ (fderiv ℝ ξ x).adjoint.normDet • h x) =ᵐ[volume] f := by
    filter_upwards [hJ] with x hx
    simp only [h, smul_eq_mul, ← coareaJacobian_apply, ← mul_assoc, mul_inv_cancel₀ hx.ne', one_mul]
  have hint := integrableOn_univ.mpr (hf.congr hae.symm)
  have hfib := hξ.ae_integrableOn_fiber_of_integrableOn_normDet_adjoint_fderiv_smul
    hdim MeasurableSet.univ.nullMeasurableSet hh hint
  have hout := hξ.integrable_setIntegral_fiber_of_integrableOn_normDet_adjoint_fderiv_smul
    hdim MeasurableSet.univ.nullMeasurableSet hh hint
  have hco := hξ.integral_normDet_adjoint_fderiv_smul_eq_integral_setIntegral_fiber
    hdim MeasurableSet.univ.nullMeasurableSet hh hint
  simp only [finrank_euclideanSpace_fin, univ_inter] at hfib hout
  simp only [finrank_euclideanSpace_fin, univ_inter, setIntegral_univ] at hco
  exact ⟨hfib, hout, (integral_congr_ae hae.symm).trans hco⟩

/-- Almost-everywhere fiberwise Bochner integrability of $(J_\xi(x))^{-1} f(x)$ on
`reactionLevelSet ξ z` when $f \in L^1(\mathbb{R}^d)$ and $J_\xi > 0$ almost everywhere. -/
theorem ae_integrableOn_reactionLevelSet {K : ℝ≥0}
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hnd : n ≤ d) (hξ : LipschitzWith K ξ) (hJ : ∀ᵐ x ∂volume, 0 < coareaJacobian ξ x)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Integrable f volume) :
    ∀ᵐ z ∂volume, IntegrableOn (fun x ↦ (coareaJacobian ξ x)⁻¹ * f x)
      (reactionLevelSet ξ z) μHE[d - n] :=
  (coarea_bochner_bundle hnd hξ hJ hf).1

/-- Outer Lebesgue integrability on $\mathbb{R}^n$ of the level-set fiber integrals. -/
theorem integrable_setIntegral_reactionLevelSet {K : ℝ≥0}
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hnd : n ≤ d) (hξ : LipschitzWith K ξ) (hJ : ∀ᵐ x ∂volume, 0 < coareaJacobian ξ x)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Integrable f volume) :
    Integrable (fun z ↦ ∫ x in reactionLevelSet ξ z,
      (coareaJacobian ξ x)⁻¹ * f x ∂μHE[d - n]) volume :=
  (coarea_bochner_bundle hnd hξ hJ hf).2.1

/-- Reaction-coordinate Bochner co-area formula: for $n \le d$, Lipschitz $\xi : \mathbb{R}^d \to
\mathbb{R}^n$ with $J_\xi(x) > 0$ almost everywhere, and $f \in L^1(\mathbb{R}^d)$,
$\int_{\mathbb{R}^d} f(x)\,\mathrm{d}x = \int_{\mathbb{R}^n} \int_{\Sigma(z)}
(J_\xi(x))^{-1} f(x)\,\mathrm{d}\mu_{\mathrm{HE}}^{d-n}(x)\,\mathrm{d}z$. -/
theorem integral_eq_integral_reactionLevelSet {K : ℝ≥0}
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hnd : n ≤ d) (hξ : LipschitzWith K ξ) (hJ : ∀ᵐ x ∂volume, 0 < coareaJacobian ξ x)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Integrable f volume) :
    ∫ x, f x = ∫ z, ∫ x in reactionLevelSet ξ z, (coareaJacobian ξ x)⁻¹ * f x ∂μHE[d - n] :=
  (coarea_bochner_bundle hnd hξ hJ hf).2.2

/-- Unnormalized fiber Boltzmann integral
$\int_{\Sigma(z)} (J_\xi(x))^{-1} \exp(-\beta V(x))\,\mathrm{d}\mu_{\mathrm{HE}}^{d-n}(x)$. -/
noncomputable def fiberBoltzmannIntegral (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ x in reactionLevelSet ξ z, (coareaJacobian ξ x)⁻¹ * boltzmannWeight β V x ∂μHE[d - n]

/-- Definitional unfolding of `fiberBoltzmannIntegral`. -/
theorem fiberBoltzmannIntegral_def (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) :
    fiberBoltzmannIntegral β V ξ = fun z ↦
      ∫ x in reactionLevelSet ξ z, (coareaJacobian ξ x)⁻¹ * boltzmannWeight β V x ∂μHE[d - n] := rfl

/-- Pointwise evaluation of `fiberBoltzmannIntegral`. -/
@[simp, grind =] theorem fiberBoltzmannIntegral_apply (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin n)) :
    fiberBoltzmannIntegral β V ξ z =
      ∫ x in reactionLevelSet ξ z, (coareaJacobian ξ x)⁻¹ * boltzmannWeight β V x ∂μHE[d - n] := rfl

/-- Marginal probability density $\mu_0(z) = Z_V^{-1}\,\text{fiberBoltzmannIntegral}(z)$ of the
reaction coordinate on $\mathbb{R}^n$. -/
noncomputable def marginalReactionPDF (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (partitionFunction β V)⁻¹ * fiberBoltzmannIntegral β V ξ z

/-- Definitional unfolding of `marginalReactionPDF`. -/
theorem marginalReactionPDF_def (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) :
    marginalReactionPDF β V ξ =
      fun z ↦ (partitionFunction β V)⁻¹ * fiberBoltzmannIntegral β V ξ z := rfl

/-- Pointwise evaluation of `marginalReactionPDF`. -/
@[simp, grind =] theorem marginalReactionPDF_apply (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin n)) :
    marginalReactionPDF β V ξ z =
      (partitionFunction β V)⁻¹ * fiberBoltzmannIntegral β V ξ z := rfl

/-- Helmholtz free energy $A(z) = -\beta^{-1} \ln \mu_0(z)$ of the reaction coordinate. -/
noncomputable def freeEnergy (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -β⁻¹ * Real.log (marginalReactionPDF β V ξ z)

/-- Definitional unfolding of `freeEnergy`. -/
theorem freeEnergy_def (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) :
    freeEnergy β V ξ = fun z ↦ -β⁻¹ * Real.log (marginalReactionPDF β V ξ z) := rfl

/-- Pointwise evaluation of `freeEnergy`. -/
@[simp, grind =] theorem freeEnergy_apply (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin n)) :
    freeEnergy β V ξ z = -β⁻¹ * Real.log (marginalReactionPDF β V ξ z) := rfl

/-- Integrating `fiberBoltzmannIntegral` over $\mathbb{R}^n$ recovers `partitionFunction β V`. -/
theorem integral_fiberBoltzmannIntegral_eq_partitionFunction {K : ℝ≥0} {β : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hnd : n ≤ d) (hξ : LipschitzWith K ξ) (hJ : ∀ᵐ x ∂volume, 0 < coareaJacobian ξ x)
    (hInt : Integrable (boltzmannWeight β V) volume) :
    ∫ z, fiberBoltzmannIntegral β V ξ z = partitionFunction β V :=
  (integral_eq_integral_reactionLevelSet hnd hξ hJ hInt).symm

/-- Unit normalization $\int_{\mathbb{R}^n} \mu_0(z)\,\mathrm{d}z = 1$ of `marginalReactionPDF`. -/
theorem integral_marginalReactionPDF_eq_one {K : ℝ≥0} {β : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hnd : n ≤ d) (hξ : LipschitzWith K ξ) (hJ : ∀ᵐ x ∂volume, 0 < coareaJacobian ξ x)
    (hInt : Integrable (boltzmannWeight β V) volume) :
    ∫ z, marginalReactionPDF β V ξ z = 1 := by
  rw [marginalReactionPDF_def, integral_const_mul,
    integral_fiberBoltzmannIntegral_eq_partitionFunction hnd hξ hJ hInt,
    inv_mul_cancel₀ (partitionFunction_pos hInt).ne']

/-- Pushforward of `gibbsMeasure β V` along $\xi$ has Lebesgue density `marginalReactionPDF β V ξ`
on $\mathbb{R}^n$. -/
theorem map_gibbsMeasure_eq_withDensity_marginalReactionPDF {K : ℝ≥0} {β : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hnd : n ≤ d) (hξ : LipschitzWith K ξ) (hJ : ∀ᵐ x ∂volume, 0 < coareaJacobian ξ x)
    (hV : Measurable V) (hInt : Integrable (boltzmannWeight β V) volume) :
    (gibbsMeasure β V).map ξ =
      volume.withDensity (fun z ↦ ENNReal.ofReal (marginalReactionPDF β V ξ z)) := by
  have hZ : 0 < partitionFunction β V := partitionFunction_pos hInt
  have hg : Measurable (fun x ↦ ENNReal.ofReal (gibbsPDF β V x)) :=
    (measurable_gibbsPDF β hV).ennreal_ofReal
  ext S hS
  rw [Measure.map_apply hξ.continuous.measurable hS, gibbsMeasure_eq_withDensity_gibbsPDF hV hInt,
    withDensity_apply _ (hS.preimage hξ.continuous.measurable), withDensity_apply _ hS,
    setLIntegral_preimage_eq_setLIntegral_reactionLevelSet hnd hξ hJ hS hg]
  refine setLIntegral_congr_fun_ae hS ?_
  filter_upwards [ae_integrableOn_reactionLevelSet hnd hξ hJ hInt] with z hz _
  have hcongr : ∀ x, ENNReal.ofReal (coareaJacobian ξ x)⁻¹ * ENNReal.ofReal (gibbsPDF β V x) =
      ENNReal.ofReal (partitionFunction β V)⁻¹ *
        ENNReal.ofReal ((coareaJacobian ξ x)⁻¹ * boltzmannWeight β V x) := fun x ↦ by
    rw [gibbsPDF_apply, ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le),
      ENNReal.ofReal_mul (inv_nonneg.mpr (coareaJacobian_nonneg ξ x))]; ring
  simp_rw [hcongr]
  have hm_w : Measurable (fun x ↦
      ENNReal.ofReal ((coareaJacobian ξ x)⁻¹ * boltzmannWeight β V x)) :=
    ((measurable_coareaJacobian ξ).inv.mul (measurable_boltzmannWeight β hV)).ennreal_ofReal
  rw [lintegral_const_mul _ hm_w,
    ← ofReal_integral_eq_lintegral_ofReal hz (ae_of_all _ fun x ↦
      mul_nonneg (inv_nonneg.mpr (coareaJacobian_nonneg ξ x)) (boltzmannWeight_nonneg β V x)),
    ← fiberBoltzmannIntegral_apply, ← ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le),
    ← marginalReactionPDF_apply]

/-- Boltzmann inversion of the Helmholtz free energy: when $\beta > 0$ and $\mu_0(z) > 0$, one has
$\exp(-\beta A(z)) = \mu_0(z)$. -/
theorem exp_neg_mul_freeEnergy {β : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} {z : EuclideanSpace ℝ (Fin n)}
    (hβ : 0 < β) (hμ₀ : 0 < marginalReactionPDF β V ξ z) :
    Real.exp (-β * freeEnergy β V ξ z) = marginalReactionPDF β V ξ z := by
  have hprod : -β * freeEnergy β V ξ z = Real.log (marginalReactionPDF β V ξ z) := by
    rw [freeEnergy_apply]
    calc -β * (-β⁻¹ * Real.log (marginalReactionPDF β V ξ z))
        = (β * β⁻¹) * Real.log (marginalReactionPDF β V ξ z) := by ring
      _ = Real.log (marginalReactionPDF β V ξ z) := by rw [mul_inv_cancel₀ hβ.ne', one_mul]
  rw [hprod, Real.exp_log hμ₀]

/-- Time-invariant direct reconstruction probability measure $\nu(\cdot \mid z)$ on $\Sigma(z)$. -/
noncomputable def directReconstructMeasure (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (z : EuclideanSpace ℝ (Fin n)) : Measure (EuclideanSpace ℝ (Fin d)) :=
  ProbabilityTheory.normalizedDensityMeasure (μHE[d - n].restrict (reactionLevelSet ξ z))
    (fun x ↦ ENNReal.ofReal ((coareaJacobian ξ x)⁻¹ * boltzmannWeight β V x))

/-- Definitional unfolding of `directReconstructMeasure`. -/
theorem directReconstructMeasure_def (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) (z : EuclideanSpace ℝ (Fin n)) :
    directReconstructMeasure β V ξ z =
      ProbabilityTheory.normalizedDensityMeasure (μHE[d - n].restrict (reactionLevelSet ξ z))
        (fun x ↦ ENNReal.ofReal ((coareaJacobian ξ x)⁻¹ * boltzmannWeight β V x)) := rfl

/-- Exact concentration of `directReconstructMeasure β V ξ z` on `reactionLevelSet ξ z`. -/
theorem directReconstructMeasure_compl_reactionLevelSet (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hξ : Measurable ξ)
    (z : EuclideanSpace ℝ (Fin n)) :
    directReconstructMeasure β V ξ z (reactionLevelSet ξ z)ᶜ = 0 := by
  have hs : MeasurableSet (reactionLevelSet ξ z) := (measurableSet_singleton z).preimage hξ
  rw [directReconstructMeasure_def, ProbabilityTheory.normalizedDensityMeasure_apply _ _ hs.compl,
    Measure.restrict_restrict hs.compl, compl_inter_self, Measure.restrict_empty,
    lintegral_zero_measure, mul_zero]

/-- Whenever $(J_\xi)^{-1} \exp(-\beta V)$ is integrable on `reactionLevelSet ξ z` against
`μHE[d - n]` and `fiberBoltzmannIntegral β V ξ z > 0`, `directReconstructMeasure β V ξ z` is a
probability measure. -/
theorem isProbabilityMeasure_directReconstructMeasure {β : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin n)}
    (hInt : IntegrableOn (fun x ↦ (coareaJacobian ξ x)⁻¹ * boltzmannWeight β V x)
      (reactionLevelSet ξ z) μHE[d - n])
    (hpos : 0 < fiberBoltzmannIntegral β V ξ z) :
    IsProbabilityMeasure (directReconstructMeasure β V ξ z) := by
  have hl : ∫⁻ x, ENNReal.ofReal ((coareaJacobian ξ x)⁻¹ * boltzmannWeight β V x)
      ∂(μHE[d - n].restrict (reactionLevelSet ξ z)) =
      ENNReal.ofReal (fiberBoltzmannIntegral β V ξ z) :=
    (ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun x ↦
      mul_nonneg (inv_nonneg.mpr (coareaJacobian_nonneg ξ x)) (boltzmannWeight_nonneg β V x))).symm
  exact ProbabilityTheory.isProbabilityMeasure_normalizedDensityMeasure
    (hl ▸ ENNReal.ofReal_pos.mpr hpos) (hl ▸ ENNReal.ofReal_ne_top)

/-- Explicit fiber Bochner integral formula for `directReconstructMeasure β V ξ z`. -/
theorem integral_directReconstructMeasure {β : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin n)} (hV : Measurable V)
    (hInt : IntegrableOn (fun x ↦ (coareaJacobian ξ x)⁻¹ * boltzmannWeight β V x)
      (reactionLevelSet ξ z) μHE[d - n])
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ x, g x ∂(directReconstructMeasure β V ξ z) = (fiberBoltzmannIntegral β V ξ z)⁻¹ *
      ∫ x in reactionLevelSet ξ z,
        g x * ((coareaJacobian ξ x)⁻¹ * boltzmannWeight β V x) ∂μHE[d - n] := by
  have hp : Measurable (fun x ↦
      ENNReal.ofReal ((coareaJacobian ξ x)⁻¹ * boltzmannWeight β V x)) :=
    ((measurable_coareaJacobian ξ).inv.mul (measurable_boltzmannWeight β hV)).ennreal_ofReal
  have hfib_nn : 0 ≤ fiberBoltzmannIntegral β V ξ z := integral_nonneg fun x ↦
    mul_nonneg (inv_nonneg.mpr (coareaJacobian_nonneg ξ x)) (boltzmannWeight_nonneg β V x)
  have hl : ∫⁻ x, ENNReal.ofReal ((coareaJacobian ξ x)⁻¹ * boltzmannWeight β V x)
      ∂(μHE[d - n].restrict (reactionLevelSet ξ z)) =
      ENNReal.ofReal (fiberBoltzmannIntegral β V ξ z) :=
    (ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun x ↦
      mul_nonneg (inv_nonneg.mpr (coareaJacobian_nonneg ξ x)) (boltzmannWeight_nonneg β V x))).symm
  rw [directReconstructMeasure_def,
    ProbabilityTheory.integral_normalizedDensityMeasure _ hp (hl ▸ ENNReal.ofReal_ne_top) g,
    hl, ENNReal.toReal_ofReal hfib_nn, div_eq_inv_mul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal
    (mul_nonneg (inv_nonneg.mpr (coareaJacobian_nonneg ξ x)) (boltzmannWeight_nonneg β V x)),
    mul_comm]

/-- Full Gibbs disintegration identity into conditional expectations under
`directReconstructMeasure β V ξ z` integrated against `marginalReactionPDF β V ξ z`. -/
theorem integral_gibbsMeasure_eq_integral_directReconstructMeasure {K : ℝ≥0} {β : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hnd : n ≤ d) (hξ : LipschitzWith K ξ) (hJ : ∀ᵐ x ∂volume, 0 < coareaJacobian ξ x)
    (hV : Measurable V) (hInt : Integrable (boltzmannWeight β V) volume)
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : Integrable (fun x ↦ g x * boltzmannWeight β V x) volume) :
    ∫ x, g x ∂(gibbsMeasure β V) =
      ∫ z, (∫ x, g x ∂(directReconstructMeasure β V ξ z)) * marginalReactionPDF β V ξ z := by
  rw [integral_gibbsMeasure hV hInt g]
  have hrew : (fun x ↦ g x * gibbsPDF β V x) =
      fun x ↦ (partitionFunction β V)⁻¹ * (g x * boltzmannWeight β V x) := by
    ext x; rw [gibbsPDF_apply]; ring
  rw [hrew, integral_const_mul, integral_eq_integral_reactionLevelSet hnd hξ hJ hg,
    ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_integrableOn_reactionLevelSet hnd hξ hJ hInt] with z hz_w
  rw [integral_directReconstructMeasure hV hz_w g, marginalReactionPDF_apply]
  have hcomm : ∀ x, (coareaJacobian ξ x)⁻¹ * (g x * boltzmannWeight β V x) =
      g x * ((coareaJacobian ξ x)⁻¹ * boltzmannWeight β V x) := fun _ ↦ by ring
  simp_rw [hcomm]
  have hfib_nn : 0 ≤ fiberBoltzmannIntegral β V ξ z := integral_nonneg fun x ↦
    mul_nonneg (inv_nonneg.mpr (coareaJacobian_nonneg ξ x)) (boltzmannWeight_nonneg β V x)
  rcases eq_or_lt_of_le hfib_nn with hz0 | hz_pos
  · have hw_ae0 : (fun x ↦ (coareaJacobian ξ x)⁻¹ * boltzmannWeight β V x) =ᵐ[
        μHE[d - n].restrict (reactionLevelSet ξ z)] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun x ↦
        mul_nonneg (inv_nonneg.mpr (coareaJacobian_nonneg ξ x))
          (boltzmannWeight_nonneg β V x)) hz_w).mp hz0.symm
    have hgw_zero : ∫ x in reactionLevelSet ξ z,
        g x * ((coareaJacobian ξ x)⁻¹ * boltzmannWeight β V x) ∂μHE[d - n] = 0 := by
      rw [← integral_zero (EuclideanSpace ℝ (Fin d)) ℝ]
      refine integral_congr_ae (hw_ae0.mono fun x hx ↦ ?_)
      change g x * ((coareaJacobian ξ x)⁻¹ * boltzmannWeight β V x) = 0
      have hx' : (coareaJacobian ξ x)⁻¹ * boltzmannWeight β V x = 0 := hx
      rw [hx', mul_zero]
    rw [← hz0, hgw_zero, mul_zero, mul_zero]
  · field_simp [hz_pos.ne']

end ReactionCoordinatesAndCoarea

/-! ### Part 2b: Effective Dynamics Drift and Diffusion Coefficients -/

section EffectiveDynamicsCoefficients

/-- For a $C^2$ function $\varphi : \mathbb{R}^d \to \mathbb{R}$ at $x$, Mathlib's canonical
Laplacian `(Δ φ) x` (`Laplacian.laplacian`) equals the coordinate-wise sum of second directional
derivatives along `EuclideanSpace.single i 1`. -/
theorem laplacian_eq_sum_deriv_single {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hφ : ContDiffAt ℝ 2 φ x) :
    (Δ φ) x = ∑ i : Fin d,
      deriv (fun t : ℝ ↦ deriv (fun s : ℝ ↦ φ (x + s • EuclideanSpace.single i 1)) t) 0 := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis φ
    (EuclideanSpace.basisFun (Fin d) ℝ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hv : (EuclideanSpace.basisFun (Fin d) ℝ) i = EuclideanSpace.single i (1 : ℝ) := by
    simp [EuclideanSpace.basisFun_apply]
  rw [hv, iteratedFDeriv_two_apply]
  set v : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  have hx0 : x + (0 : ℝ) • v = x := by simp
  have hline : ContDiff ℝ 2 (fun s : ℝ ↦ x + s • v) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hφ_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ φ y :=
    (hφ.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have hcont_line : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝 0) (𝓝 x) := by
    have h0 := (hline.continuous.continuousAt (x := (0 : ℝ))).tendsto
    rwa [hx0] at h0
  have hderiv_ev : (fun t : ℝ ↦ deriv (fun s : ℝ ↦ φ (x + s • v)) t) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ fderiv ℝ φ (x + t • v) v := by
    filter_upwards [hcont_line.eventually hφ_ev] with t ht
    have h1 : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    exact (ht.hasFDerivAt.comp_hasDerivAt t h1).deriv
  rw [Filter.EventuallyEq.deriv_eq hderiv_ev]
  have hdf : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hdf0 : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) x) (x + (0 : ℝ) • v) := by
    rw [hx0]; exact hdf.hasFDerivAt
  have hline0 : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hcomp : HasDerivAt (fun t : ℝ ↦ fderiv ℝ φ (x + t • v) v)
      (fderiv ℝ (fderiv ℝ φ) x v v) 0 := by
    have h1 := hdf0.comp_hasDerivAt 0 hline0
    exact (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt 0 h1
  exact hcomp.deriv.symm

/-- Microscopic integrand $-\langle \nabla V(x), \nabla \xi_0(x)\rangle + \beta^{-1} \Delta
\xi_0(x)$ for the effective Langevin drift of a scalar reaction coordinate $\xi_0$. -/
noncomputable def effectiveDriftIntegrand {d : ℕ} (β : ℝ) (V ξ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -inner ℝ (gradient V x) (gradient ξ₀ x) + β⁻¹ * (Δ ξ₀) x

/-- Pointwise evaluation of `effectiveDriftIntegrand`. -/
@[simp, grind =] theorem effectiveDriftIntegrand_apply {d : ℕ} (β : ℝ)
    (V ξ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    effectiveDriftIntegrand β V ξ₀ x =
      -inner ℝ (gradient V x) (gradient ξ₀ x) + β⁻¹ * (Δ ξ₀) x := rfl

/-- Microscopic integrand $\lVert \nabla \xi_0(x) \rVert^2$ for the squared effective diffusion
coefficient of $\xi_0$. -/
noncomputable def effectiveDiffusionIntegrand {d : ℕ} (ξ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := ‖gradient ξ₀ x‖ ^ 2

/-- Pointwise evaluation of `effectiveDiffusionIntegrand`. -/
@[simp, grind =] theorem effectiveDiffusionIntegrand_apply {d : ℕ}
    (ξ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    effectiveDiffusionIntegrand ξ₀ x = ‖gradient ξ₀ x‖ ^ 2 := rfl

/-- Effective macroscopic drift coefficient $b(z)$ evaluated against `directReconstructMeasure`. -/
noncomputable def effectiveDrift {d : ℕ} (β : ℝ) (V ξ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (z : ℝ) :
    ℝ :=
  ∫ x, effectiveDriftIntegrand β V ξ₀ x
    ∂(directReconstructMeasure β V (scalarReactionCoord ξ₀) (EuclideanSpace.single 0 z))

/-- Pointwise evaluation of `effectiveDrift`. -/
@[simp, grind =] theorem effectiveDrift_apply {d : ℕ} (β : ℝ) (V ξ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : ℝ) : effectiveDrift β V ξ₀ z = ∫ x, effectiveDriftIntegrand β V ξ₀ x
      ∂(directReconstructMeasure β V (scalarReactionCoord ξ₀) (EuclideanSpace.single 0 z)) := rfl

/-- Squared effective macroscopic diffusion coefficient $\sigma(z)^2$ evaluated against
`directReconstructMeasure`. -/
noncomputable def effectiveDiffusionSq {d : ℕ} (β : ℝ) (V ξ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : ℝ) : ℝ :=
  ∫ x, effectiveDiffusionIntegrand ξ₀ x
    ∂(directReconstructMeasure β V (scalarReactionCoord ξ₀) (EuclideanSpace.single 0 z))

/-- Pointwise evaluation of `effectiveDiffusionSq`. -/
@[simp, grind =] theorem effectiveDiffusionSq_apply {d : ℕ} (β : ℝ)
    (V ξ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (z : ℝ) :
    effectiveDiffusionSq β V ξ₀ z = ∫ x, effectiveDiffusionIntegrand ξ₀ x
      ∂(directReconstructMeasure β V (scalarReactionCoord ξ₀) (EuclideanSpace.single 0 z)) := rfl

end EffectiveDynamicsCoefficients

/-! ### Part 3: Direct-Reconstruction Micro-Macro Markov Chain Monte Carlo -/

section DirectMMMCMC

/-- Macroscopic Metropolis–Hastings acceptance probability $\alpha_{\mathrm{CG}}(z' \mid z)$, where
`q₀ z z'` denotes the macroscopic proposal density $q_0(z' \mid z)$ from $z$ to $z'$. -/
noncomputable def coarseAcceptProb {n : ℕ} (μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ)
    (q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (z z' : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  ProbabilityTheory.mhAcceptProb (fun u ↦ ENNReal.ofReal (μ₀Bar u))
    (fun u v ↦ ENNReal.ofReal (q₀ u v)) z z'

/-- Definitional unfolding of `coarseAcceptProb`. -/
theorem coarseAcceptProb_def {n : ℕ} (μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ)
    (q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (z z' : EuclideanSpace ℝ (Fin n)) :
    coarseAcceptProb μ₀Bar q₀ z z' = ProbabilityTheory.mhAcceptProb
      (fun u ↦ ENNReal.ofReal (μ₀Bar u)) (fun u v ↦ ENNReal.ofReal (q₀ u v)) z z' := rfl

/-- Macroscopic Metropolis–Hastings transition kernel on $\mathbb{R}^n$ targeting $\bar{\mu}_0$
with proposal density $q_0$. -/
noncomputable def coarseMHKernel {n : ℕ} (μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ)
    (q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) :
    Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
  ProbabilityTheory.mhKernel volume (fun u ↦ ENNReal.ofReal (μ₀Bar u))
    (fun u v ↦ ENNReal.ofReal (q₀ u v))

/-- Definitional unfolding of `coarseMHKernel`. -/
theorem coarseMHKernel_def {n : ℕ} (μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ)
    (q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) :
    coarseMHKernel μ₀Bar q₀ = ProbabilityTheory.mhKernel volume (fun u ↦ ENNReal.ofReal (μ₀Bar u))
      (fun u v ↦ ENNReal.ofReal (q₀ u v)) := rfl

/-- `coarseMHKernel` is a Markov kernel whenever $\bar{\mu}_0$ is measurable and $q_0(z, \cdot)$
integrates to $1$ on $\mathbb{R}^n$ for every $z$. -/
theorem isMarkovKernel_coarseMHKernel {n : ℕ} {μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ}
    {q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hμ : Measurable μ₀Bar) (hq : Measurable (Function.uncurry q₀))
    (hprob : ∀ z, ∫⁻ z', ENNReal.ofReal (q₀ z z') = 1) :
    IsMarkovKernel (coarseMHKernel μ₀Bar q₀) :=
  ProbabilityTheory.isMarkovKernel_mhKernel volume hμ.ennreal_ofReal hq.ennreal_ofReal hprob

/-- Detailed balance of `coarseMHKernel` with respect to the normalized macroscopic surrogate
distribution `normalizedDensityMeasure volume (ENNReal.ofReal ∘ μ₀Bar)`. -/
theorem isReversible_coarseMHKernel {n : ℕ} {μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ}
    {q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hμ : Measurable μ₀Bar) (hq : Measurable (Function.uncurry q₀)) :
    (coarseMHKernel μ₀Bar q₀).IsReversible
      (ProbabilityTheory.normalizedDensityMeasure volume (fun u ↦ ENNReal.ofReal (μ₀Bar u))) :=
  ProbabilityTheory.isReversible_mhKernel_normalizedDensityMeasure volume
    hμ.ennreal_ofReal hq.ennreal_ofReal (fun _ ↦ ENNReal.ofReal_ne_top)
    (fun _ _ ↦ ENNReal.ofReal_ne_top)

/-- Invariance of `normalizedDensityMeasure volume (ENNReal.ofReal ∘ μ₀Bar)` under
`coarseMHKernel`. -/
theorem invariant_coarseMHKernel {n : ℕ} {μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ}
    {q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hμ : Measurable μ₀Bar) (hq : Measurable (Function.uncurry q₀))
    (hprob : ∀ z, ∫⁻ z', ENNReal.ofReal (q₀ z z') = 1) :
    (coarseMHKernel μ₀Bar q₀).Invariant
      (ProbabilityTheory.normalizedDensityMeasure volume (fun u ↦ ENNReal.ofReal (μ₀Bar u))) :=
  ProbabilityTheory.invariant_mhKernel_normalizedDensityMeasure volume
    hμ.ennreal_ofReal hq.ennreal_ofReal (fun _ ↦ ENNReal.ofReal_ne_top)
    (fun _ _ ↦ ENNReal.ofReal_ne_top) hprob

variable {d n : ℕ}

/-- Microscopic Stage-2 acceptance probability $\alpha_{\mathrm{F}}(x' \mid x)$ in
direct-reconstruction mM-MCMC. -/
noncomputable def directMicroAcceptProb (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ)
    (νBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x x' : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ProbabilityTheory.delayedAcceptanceProb
    (fun y ↦ ENNReal.ofReal (μ₀Bar (ξ y) * νBar (ξ y) y))
    (fun y ↦ ENNReal.ofReal (gibbsPDF β V y)) x x'

/-- Definitional unfolding of `directMicroAcceptProb`. -/
theorem directMicroAcceptProb_def (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ)
    (νBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x x' : EuclideanSpace ℝ (Fin d)) :
    directMicroAcceptProb β V ξ μ₀Bar νBar x x' = ProbabilityTheory.delayedAcceptanceProb
      (fun y ↦ ENNReal.ofReal (μ₀Bar (ξ y) * νBar (ξ y) y))
      (fun y ↦ ENNReal.ofReal (gibbsPDF β V y)) x x' := rfl

/-- Cancellation of `partitionFunction β V` inside `directMicroAcceptProb` whenever
`0 < partitionFunction β V`. -/
theorem directMicroAcceptProb_eq_boltzmannWeight {β : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ}
    {νBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hZ : 0 < partitionFunction β V) (x x' : EuclideanSpace ℝ (Fin d)) :
    directMicroAcceptProb β V ξ μ₀Bar νBar x x' = ProbabilityTheory.delayedAcceptanceProb
      (fun y ↦ ENNReal.ofReal (μ₀Bar (ξ y) * νBar (ξ y) y))
      (fun y ↦ ENNReal.ofReal (boltzmannWeight β V y)) x x' := by
  let πHat (y : EuclideanSpace ℝ (Fin d)) := ENNReal.ofReal (μ₀Bar (ξ y) * νBar (ξ y) y)
  let c : ℝ≥0∞ := ENNReal.ofReal (partitionFunction β V)⁻¹
  have hc0 : c ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr hZ)
  have hpdf (y : EuclideanSpace ℝ (Fin d)) : ENNReal.ofReal (gibbsPDF β V y) =
      c * ENNReal.ofReal (boltzmannWeight β V y) := by
    rw [gibbsPDF_apply, ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le)]
  by_cases h0 : ENNReal.ofReal (boltzmannWeight β V x) * πHat x' = 0
  · have hc_zero : ENNReal.ofReal (gibbsPDF β V x) * πHat x' = 0 := by
      rw [hpdf x, mul_assoc, h0, mul_zero]
    rw [directMicroAcceptProb_def,
      ProbabilityTheory.delayedAcceptanceProb_of_mul_eq_zero hc_zero,
      ProbabilityTheory.delayedAcceptanceProb_of_mul_eq_zero h0]
  · have hc_ne : ENNReal.ofReal (gibbsPDF β V x) * πHat x' ≠ 0 := by
      rw [hpdf x, mul_assoc]; exact mul_ne_zero hc0 h0
    rw [directMicroAcceptProb_def,
      ProbabilityTheory.delayedAcceptanceProb_of_mul_ne_zero hc_ne,
      ProbabilityTheory.delayedAcceptanceProb_of_mul_ne_zero h0,
      hpdf x, hpdf x', mul_assoc c, mul_assoc c,
      ENNReal.mul_div_mul_left _ _ hc0 ENNReal.ofReal_ne_top]

/-- Real-valued ratio formula for `directMicroAcceptProb` when `0 < partitionFunction β V` and the
surrogate product weights are nonnegative with positive forward denominator. -/
theorem directMicroAcceptProb_toReal {β : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ}
    {νBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    {x x' : EuclideanSpace ℝ (Fin d)} (hZ : 0 < partitionFunction β V)
    (hHat_x : 0 ≤ μ₀Bar (ξ x) * νBar (ξ x) x) (hHat_x' : 0 < μ₀Bar (ξ x') * νBar (ξ x') x') :
    (directMicroAcceptProb β V ξ μ₀Bar νBar x x').toReal =
      min 1 ((gibbsPDF β V x' * (μ₀Bar (ξ x) * νBar (ξ x) x)) /
        (gibbsPDF β V x * (μ₀Bar (ξ x') * νBar (ξ x') x'))) := by
  let πHat (y : EuclideanSpace ℝ (Fin d)) := ENNReal.ofReal (μ₀Bar (ξ y) * νBar (ξ y) y)
  let πTilde (y : EuclideanSpace ℝ (Fin d)) := ENNReal.ofReal (gibbsPDF β V y)
  have hg_x : 0 < gibbsPDF β V x := mul_pos (inv_pos.mpr hZ) (boltzmannWeight_pos β V x)
  have hg_x' : 0 ≤ gibbsPDF β V x' := gibbsPDF_nonneg β V x'
  have hden : 0 < gibbsPDF β V x * (μ₀Bar (ξ x') * νBar (ξ x') x') := mul_pos hg_x hHat_x'
  have hne : πTilde x * πHat x' ≠ 0 := by
    simp only [πTilde, πHat, ← ENNReal.ofReal_mul hg_x.le]
    exact ENNReal.ofReal_ne_zero_iff.mpr hden
  change (ProbabilityTheory.delayedAcceptanceProb πHat πTilde x x').toReal = _
  rw [ProbabilityTheory.delayedAcceptanceProb_of_mul_ne_zero hne]
  simp only [πTilde, πHat, ← ENNReal.ofReal_mul hg_x', ← ENNReal.ofReal_mul hg_x.le,
    ← ENNReal.ofReal_div_of_pos hden, ← ENNReal.ofReal_one, ← ENNReal.ofReal_min]
  exact ENNReal.toReal_ofReal (le_min zero_le_one (div_nonneg (mul_nonneg hg_x' hHat_x) hden.le))

/-- Effective two-stage direct-reconstruction proposal density
$q(x' \mid x) = \bar{\nu}(x' \mid \xi(x'))\,\alpha_{\mathrm{CG}}(\xi(x') \mid \xi(x))\,
q_0(\xi(x') \mid \xi(x))$ on $\mathbb{R}^d$. -/
noncomputable def directProposalPDF (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ)
    (q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (νBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x x' : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ENNReal.ofReal (νBar (ξ x') x') * coarseAcceptProb μ₀Bar q₀ (ξ x) (ξ x') *
    ENNReal.ofReal (q₀ (ξ x) (ξ x'))

/-- Definitional unfolding of `directProposalPDF`. -/
theorem directProposalPDF_def (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ)
    (q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (νBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x x' : EuclideanSpace ℝ (Fin d)) :
    directProposalPDF ξ μ₀Bar q₀ νBar x x' =
      ENNReal.ofReal (νBar (ξ x') x') * coarseAcceptProb μ₀Bar q₀ (ξ x) (ξ x') *
        ENNReal.ofReal (q₀ (ξ x) (ξ x')) := rfl

/-- Pointwise evaluation of `directProposalPDF`. -/
@[simp, grind =] theorem directProposalPDF_apply
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ)
    (q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (νBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x x' : EuclideanSpace ℝ (Fin d)) :
    directProposalPDF ξ μ₀Bar q₀ νBar x x' =
      ENNReal.ofReal (νBar (ξ x') x') * coarseAcceptProb μ₀Bar q₀ (ξ x) (ξ x') *
        ENNReal.ofReal (q₀ (ξ x) (ξ x')) := rfl

private lemma directProposalPDF_le_mul (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ)
    (q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (νBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x x' : EuclideanSpace ℝ (Fin d)) :
    directProposalPDF ξ μ₀Bar q₀ νBar x x' ≤
      ENNReal.ofReal (νBar (ξ x') x') * ENNReal.ofReal (q₀ (ξ x) (ξ x')) := by
  rw [directProposalPDF_apply]
  have h1 : ENNReal.ofReal (νBar (ξ x') x') * coarseAcceptProb μ₀Bar q₀ (ξ x) (ξ x') ≤
      ENNReal.ofReal (νBar (ξ x') x') * 1 :=
    mul_le_mul_right (ProbabilityTheory.mhAcceptProb_le_one _ _ _ _) _
  rw [mul_one] at h1
  exact mul_le_mul_left h1 (ENNReal.ofReal (q₀ (ξ x) (ξ x')))

/-- Christen–Fox two-stage proposal cancellation for direct-reconstruction mM-MCMC: when
$\bar{\mu}_0$, $q_0$, and $\bar{\nu}$ are strictly positive at $(x, x')$, the standard
Metropolis–Hastings acceptance probability for target `gibbsPDF β V` and proposal
`directProposalPDF ξ μ₀Bar q₀ νBar` equals `directMicroAcceptProb β V ξ μ₀Bar νBar x x'`. -/
theorem mhAcceptProb_directProposalPDF_eq_directMicroAcceptProb {β : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ}
    {q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {νBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    {x x' : EuclideanSpace ℝ (Fin d)}
    (hμ_x : 0 < μ₀Bar (ξ x)) (hμ_x' : 0 < μ₀Bar (ξ x'))
    (hq_fwd : 0 < q₀ (ξ x) (ξ x')) (hq_rev : 0 < q₀ (ξ x') (ξ x))
    (hν_x : 0 < νBar (ξ x) x) (hν_x' : 0 < νBar (ξ x') x') :
    ProbabilityTheory.mhAcceptProb (fun y ↦ ENNReal.ofReal (gibbsPDF β V y))
        (directProposalPDF ξ μ₀Bar q₀ νBar) x x' =
      directMicroAcceptProb β V ξ μ₀Bar νBar x x' := by
  let πHat (y : EuclideanSpace ℝ (Fin d)) := ENNReal.ofReal (μ₀Bar (ξ y) * νBar (ξ y) y)
  let qRaw (u v : EuclideanSpace ℝ (Fin d)) :=
    ENNReal.ofReal (νBar (ξ v) v) * ENNReal.ofReal (q₀ (ξ u) (ξ v))
  have hmh_cancel (u v : EuclideanSpace ℝ (Fin d)) (hνu : 0 < νBar (ξ u) u)
      (hνv : 0 < νBar (ξ v) v) :
      ProbabilityTheory.mhAcceptProb πHat qRaw u v = coarseAcceptProb μ₀Bar q₀ (ξ u) (ξ v) := by
    let C : ℝ≥0∞ := ENNReal.ofReal (νBar (ξ u) u) * ENNReal.ofReal (νBar (ξ v) v)
    have hC0 : C ≠ 0 := mul_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr hνu)
      (ENNReal.ofReal_ne_zero_iff.mpr hνv)
    have hCtop : C ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have h1 : πHat u * qRaw u v =
        (ENNReal.ofReal (μ₀Bar (ξ u)) * ENNReal.ofReal (q₀ (ξ u) (ξ v))) * C := by
      simp only [πHat, qRaw, C, ENNReal.ofReal_mul' hνu.le]; ring
    have h2 : πHat v * qRaw v u =
        (ENNReal.ofReal (μ₀Bar (ξ v)) * ENNReal.ofReal (q₀ (ξ v) (ξ u))) * C := by
      simp only [πHat, qRaw, C, ENNReal.ofReal_mul' hνv.le]; ring
    by_cases hA : ENNReal.ofReal (μ₀Bar (ξ u)) * ENNReal.ofReal (q₀ (ξ u) (ξ v)) = 0
    · have hAC0 : πHat u * qRaw u v = 0 := by rw [h1, hA, zero_mul]
      rw [ProbabilityTheory.mhAcceptProb_of_mul_eq_zero hAC0, coarseAcceptProb_def,
        ProbabilityTheory.mhAcceptProb_of_mul_eq_zero hA]
    · have hAC : πHat u * qRaw u v ≠ 0 := by rw [h1]; exact mul_ne_zero hA hC0
      rw [ProbabilityTheory.mhAcceptProb_of_mul_ne_zero hAC, coarseAcceptProb_def,
        ProbabilityTheory.mhAcceptProb_of_mul_ne_zero hA, h1, h2,
        ENNReal.mul_div_mul_right _ _ hC0 hCtop]
  have heff_fwd : directProposalPDF ξ μ₀Bar q₀ νBar x x' =
      ProbabilityTheory.effectiveStageOneDensity πHat qRaw x x' := by
    rw [ProbabilityTheory.effectiveStageOneDensity_apply, directProposalPDF_apply,
      hmh_cancel x x' hν_x hν_x']; simp only [qRaw]; ring
  have heff_rev : directProposalPDF ξ μ₀Bar q₀ νBar x' x =
      ProbabilityTheory.effectiveStageOneDensity πHat qRaw x' x := by
    rw [ProbabilityTheory.effectiveStageOneDensity_apply, directProposalPDF_apply,
      hmh_cancel x' x hν_x' hν_x]; simp only [qRaw]; ring
  have hmh_congr : ProbabilityTheory.mhAcceptProb (fun y ↦ ENNReal.ofReal (gibbsPDF β V y))
        (directProposalPDF ξ μ₀Bar q₀ νBar) x x' =
      ProbabilityTheory.mhAcceptProb (fun y ↦ ENNReal.ofReal (gibbsPDF β V y))
        (ProbabilityTheory.effectiveStageOneDensity πHat qRaw) x x' := by
    simp only [ProbabilityTheory.mhAcceptProb_def, heff_fwd, heff_rev]
  rw [hmh_congr, directMicroAcceptProb_def]
  refine ProbabilityTheory.mhAcceptProb_effectiveStageOneDensity_eq_delayedAcceptanceProb
    ?_ ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  rw [← heff_fwd, directProposalPDF_apply]
  have hHat_pos : 0 < πHat x := ENNReal.ofReal_pos.mpr (mul_pos hμ_x hν_x)
  have hcg_pos : 0 < coarseAcceptProb μ₀Bar q₀ (ξ x) (ξ x') := by
    have hfwd0 : ENNReal.ofReal (μ₀Bar (ξ x)) * ENNReal.ofReal (q₀ (ξ x) (ξ x')) ≠ 0 :=
      mul_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr hμ_x) (ENNReal.ofReal_ne_zero_iff.mpr hq_fwd)
    have hfwd_top := ENNReal.mul_ne_top (a := ENNReal.ofReal (μ₀Bar (ξ x)))
      (b := ENNReal.ofReal (q₀ (ξ x) (ξ x'))) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have hrev_pos : 0 < ENNReal.ofReal (μ₀Bar (ξ x')) * ENNReal.ofReal (q₀ (ξ x') (ξ x)) :=
      ENNReal.mul_pos (ENNReal.ofReal_ne_zero_iff.mpr hμ_x') (ENNReal.ofReal_ne_zero_iff.mpr hq_rev)
    rw [coarseAcceptProb_def, ProbabilityTheory.mhAcceptProb_of_mul_ne_zero hfwd0]
    exact lt_min zero_lt_one (ENNReal.div_pos hrev_pos.ne' hfwd_top)
  exact ENNReal.mul_pos hHat_pos.ne'
    (mul_ne_zero (mul_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr hν_x') hcg_pos.ne')
      (ENNReal.ofReal_ne_zero_iff.mpr hq_fwd))

/-- Sub-probability bound $\int_{\mathbb{R}^d} q(x' \mid x)\,\mathrm{d}x' \le 1$ on
`directProposalPDF` via the co-area formula. -/
theorem lintegral_directProposalPDF_le_one {K : ℝ≥0}
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ}
    {q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {νBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hnd : n ≤ d) (hξ : LipschitzWith K ξ) (hJ : ∀ᵐ x ∂volume, 0 < coareaJacobian ξ x)
    (hq : Measurable (Function.uncurry q₀)) (hν : Measurable (Function.uncurry νBar))
    (hq_le : ∀ z, ∫⁻ z', ENNReal.ofReal (q₀ z z') ≤ 1)
    (hν_le : ∀ᵐ z' ∂volume, ∫⁻ x' in reactionLevelSet ξ z',
      ENNReal.ofReal (coareaJacobian ξ x')⁻¹ * ENNReal.ofReal (νBar z' x') ∂μHE[d - n] ≤ 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ x', directProposalPDF ξ μ₀Bar q₀ νBar x x' ≤ 1 := by
  have hm_prod : Measurable (fun x' ↦
      ENNReal.ofReal (νBar (ξ x') x') * ENNReal.ofReal (q₀ (ξ x) (ξ x'))) :=
    ((hν.comp (hξ.continuous.measurable.prodMk measurable_id)).ennreal_ofReal).mul
      ((hq.of_uncurry_left.comp hξ.continuous.measurable).ennreal_ofReal)
  have hco := setLIntegral_preimage_eq_setLIntegral_reactionLevelSet hnd hξ hJ
    MeasurableSet.univ hm_prod
  simp only [preimage_univ, Measure.restrict_univ] at hco
  calc ∫⁻ x', directProposalPDF ξ μ₀Bar q₀ νBar x x'
      ≤ ∫⁻ x', ENNReal.ofReal (νBar (ξ x') x') * ENNReal.ofReal (q₀ (ξ x) (ξ x')) :=
        lintegral_mono (directProposalPDF_le_mul ξ μ₀Bar q₀ νBar x)
    _ = ∫⁻ z', ∫⁻ x' in reactionLevelSet ξ z',
          ENNReal.ofReal (coareaJacobian ξ x')⁻¹ *
            (ENNReal.ofReal (νBar (ξ x') x') * ENNReal.ofReal (q₀ (ξ x) (ξ x'))) ∂μHE[d - n] := hco
    _ ≤ ∫⁻ z', ENNReal.ofReal (q₀ (ξ x) z') := by
        refine lintegral_mono_ae (hν_le.mono fun z' hz' ↦ ?_)
        have hm_z' : Measurable (fun x' ↦
            ENNReal.ofReal (coareaJacobian ξ x')⁻¹ * ENNReal.ofReal (νBar z' x')) :=
          (measurable_coareaJacobian ξ).inv.ennreal_ofReal.mul hν.of_uncurry_left.ennreal_ofReal
        have hfib_eq : ∫⁻ x' in reactionLevelSet ξ z',
            ENNReal.ofReal (coareaJacobian ξ x')⁻¹ *
              (ENNReal.ofReal (νBar (ξ x') x') * ENNReal.ofReal (q₀ (ξ x) (ξ x'))) ∂μHE[d - n] =
            ENNReal.ofReal (q₀ (ξ x) z') * ∫⁻ x' in reactionLevelSet ξ z',
              ENNReal.ofReal (coareaJacobian ξ x')⁻¹ * ENNReal.ofReal (νBar z' x') ∂μHE[d - n] := by
          rw [← lintegral_const_mul _ hm_z']
          refine setLIntegral_congr_fun
            ((measurableSet_singleton z').preimage hξ.continuous.measurable) fun x' hx' ↦ ?_
          rw [mem_reactionLevelSet.mp hx']; ring
        rw [hfib_eq]
        simpa only [mul_one] using mul_le_mul_right hz' (ENNReal.ofReal (q₀ (ξ x) z'))
    _ ≤ 1 := hq_le (ξ x)

/-- Off-diagonal accepted transition density $q(x' \mid x)\,\alpha_{\mathrm{F}}(x' \mid x)$. -/
noncomputable def directAcceptedDensity (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ)
    (q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (νBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x x' : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  directProposalPDF ξ μ₀Bar q₀ νBar x x' * directMicroAcceptProb β V ξ μ₀Bar νBar x x'

/-- Pointwise evaluation of `directAcceptedDensity`. -/
@[simp, grind =] theorem directAcceptedDensity_apply (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ)
    (q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (νBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x x' : EuclideanSpace ℝ (Fin d)) :
    directAcceptedDensity β V ξ μ₀Bar q₀ νBar x x' =
      directProposalPDF ξ μ₀Bar q₀ νBar x x' * directMicroAcceptProb β V ξ μ₀Bar νBar x x' := rfl

private lemma measurable_uncurry_directAcceptedDensity (β : ℝ)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ}
    {q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {νBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : Measurable V) (hξ : Measurable ξ) (hμ : Measurable μ₀Bar)
    (hq : Measurable (Function.uncurry q₀)) (hν : Measurable (Function.uncurry νBar)) :
    Measurable (Function.uncurry (directAcceptedDensity β V ξ μ₀Bar q₀ νBar)) := by
  have hm_pair : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (ξ p.1, ξ p.2)) := (hξ.comp measurable_fst).prodMk (hξ.comp measurable_snd)
  have hm_ν : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (νBar (ξ p.2) p.2)) :=
    (hν.comp ((hξ.comp measurable_snd).prodMk measurable_snd)).ennreal_ofReal
  have hm_q : Measurable (Function.uncurry
      (fun u v : EuclideanSpace ℝ (Fin n) ↦ ENNReal.ofReal (q₀ u v))) := hq.ennreal_ofReal
  exact ((hm_ν.mul ((ProbabilityTheory.measurable_uncurry_mhAcceptProb
      hμ.ennreal_ofReal hm_q).comp hm_pair)).mul (hm_q.comp hm_pair)).mul
    (ProbabilityTheory.measurable_uncurry_delayedAcceptanceProb
      (((hμ.comp hξ).mul (hν.comp (hξ.prodMk measurable_id))).ennreal_ofReal)
      (measurable_gibbsPDF β hV).ennreal_ofReal)

private lemma flux_balance_directAcceptedDensity {β : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ}
    {q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {νBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    {x x' : EuclideanSpace ℝ (Fin d)} (hμ_x : 0 < μ₀Bar (ξ x)) (hμ_x' : 0 < μ₀Bar (ξ x')) :
    ENNReal.ofReal (gibbsPDF β V x) * directAcceptedDensity β V ξ μ₀Bar q₀ νBar x x' =
      ENNReal.ofReal (gibbsPDF β V x') * directAcceptedDensity β V ξ μ₀Bar q₀ νBar x' x := by
  let mx : ℝ≥0∞ := ENNReal.ofReal (μ₀Bar (ξ x))
  let mx' : ℝ≥0∞ := ENNReal.ofReal (μ₀Bar (ξ x'))
  have hm_ne_zero : mx * mx' ≠ 0 :=
    mul_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr hμ_x) (ENNReal.ofReal_ne_zero_iff.mpr hμ_x')
  have hm_ne_top : mx * mx' ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  refine (ENNReal.mul_right_inj hm_ne_zero hm_ne_top).mp ?_
  have hcg := ProbabilityTheory.flux_balance_mhAcceptProb
    (π := fun u ↦ ENNReal.ofReal (μ₀Bar u)) (q := fun u v ↦ ENNReal.ofReal (q₀ u v))
    (θ := ξ x) (θ' := ξ x')
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  have hda := ProbabilityTheory.cross_balance_delayedAcceptanceProb
    (πHat := fun y ↦ ENNReal.ofReal (μ₀Bar (ξ y) * νBar (ξ y) y))
    (πTilde := fun y ↦ ENNReal.ofReal (gibbsPDF β V y)) (θ := x) (θ' := x')
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  rw [ENNReal.ofReal_mul hμ_x'.le, ENNReal.ofReal_mul hμ_x.le] at hda
  simp only [directAcceptedDensity_apply, directProposalPDF_apply, coarseAcceptProb_def,
    directMicroAcceptProb_def, mx, mx']
  calc ENNReal.ofReal (μ₀Bar (ξ x)) * ENNReal.ofReal (μ₀Bar (ξ x')) *
          (ENNReal.ofReal (gibbsPDF β V x) *
            (ENNReal.ofReal (νBar (ξ x') x') *
              ProbabilityTheory.mhAcceptProb (fun u ↦ ENNReal.ofReal (μ₀Bar u))
                (fun u v ↦ ENNReal.ofReal (q₀ u v)) (ξ x) (ξ x') *
              ENNReal.ofReal (q₀ (ξ x) (ξ x')) *
              ProbabilityTheory.delayedAcceptanceProb
                (fun y ↦ ENNReal.ofReal (μ₀Bar (ξ y) * νBar (ξ y) y))
                (fun y ↦ ENNReal.ofReal (gibbsPDF β V y)) x x'))
      = (ENNReal.ofReal (μ₀Bar (ξ x)) * ENNReal.ofReal (q₀ (ξ x) (ξ x')) *
          ProbabilityTheory.mhAcceptProb (fun u ↦ ENNReal.ofReal (μ₀Bar u))
            (fun u v ↦ ENNReal.ofReal (q₀ u v)) (ξ x) (ξ x')) *
        (ENNReal.ofReal (gibbsPDF β V x) *
          (ENNReal.ofReal (μ₀Bar (ξ x')) * ENNReal.ofReal (νBar (ξ x') x')) *
          ProbabilityTheory.delayedAcceptanceProb
            (fun y ↦ ENNReal.ofReal (μ₀Bar (ξ y) * νBar (ξ y) y))
            (fun y ↦ ENNReal.ofReal (gibbsPDF β V y)) x x') := by ring
    _ = (ENNReal.ofReal (μ₀Bar (ξ x')) * ENNReal.ofReal (q₀ (ξ x') (ξ x)) *
          ProbabilityTheory.mhAcceptProb (fun u ↦ ENNReal.ofReal (μ₀Bar u))
            (fun u v ↦ ENNReal.ofReal (q₀ u v)) (ξ x') (ξ x)) *
        (ENNReal.ofReal (gibbsPDF β V x') *
          (ENNReal.ofReal (μ₀Bar (ξ x)) * ENNReal.ofReal (νBar (ξ x) x)) *
          ProbabilityTheory.delayedAcceptanceProb
            (fun y ↦ ENNReal.ofReal (μ₀Bar (ξ y) * νBar (ξ y) y))
            (fun y ↦ ENNReal.ofReal (gibbsPDF β V y)) x' x) := by rw [hcg, hda]
    _ = _ := by ring

/-- Combined two-stage rejection probability
$1 - \int_{\mathbb{R}^d} q(y \mid x)\,\alpha_{\mathrm{F}}(y \mid x)\,\mathrm{d}y$ at state $x$. -/
noncomputable def directRejectionProb (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ)
    (q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (νBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  1 - ∫⁻ y, directAcceptedDensity β V ξ μ₀Bar q₀ νBar x y

/-- Pointwise evaluation of `directRejectionProb`. -/
@[simp, grind =] theorem directRejectionProb_apply (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ)
    (q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (νBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    directRejectionProb β V ξ μ₀Bar q₀ νBar x =
      1 - ∫⁻ y, directAcceptedDensity β V ξ μ₀Bar q₀ νBar x y := rfl

/-- Total transition kernel $\mathcal{K}_{\mathrm{mM}}$ of two-stage mM-MCMC with direct
reconstruction on $\mathbb{R}^d$: off-diagonal accepted transitions are governed by Lebesgue
density `directAcceptedDensity`, while rejected macroscopic or microscopic proposals remain at $x$
with probability `directRejectionProb`. -/
noncomputable def directMMKernel (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ)
    (q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (νBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ) :
    Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
  ProbabilityTheory.proposalDensityKernel volume
      (directAcceptedDensity β V ξ μ₀Bar q₀ νBar) +
    Kernel.withDensity Kernel.id (fun x _ ↦ directRejectionProb β V ξ μ₀Bar q₀ νBar x)

/-- Definitional unfolding of `directMMKernel`. -/
theorem directMMKernel_def (β : ℝ) (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ)
    (q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (νBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ) :
    directMMKernel β V ξ μ₀Bar q₀ νBar =
      ProbabilityTheory.proposalDensityKernel volume
          (directAcceptedDensity β V ξ μ₀Bar q₀ νBar) +
        Kernel.withDensity Kernel.id (fun x _ ↦ directRejectionProb β V ξ μ₀Bar q₀ νBar x) := rfl

/-- Measure decomposition of `directMMKernel` at state $x \in \mathbb{R}^d$. -/
@[simp, grind =] theorem directMMKernel_apply {β : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ}
    {q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {νBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : Measurable V) (hξ : Measurable ξ) (hμ : Measurable μ₀Bar)
    (hq : Measurable (Function.uncurry q₀)) (hν : Measurable (Function.uncurry νBar))
    (x : EuclideanSpace ℝ (Fin d)) :
    directMMKernel β V ξ μ₀Bar q₀ νBar x =
      volume.withDensity (directAcceptedDensity β V ξ μ₀Bar q₀ νBar x) +
        directRejectionProb β V ξ μ₀Bar q₀ νBar x • Measure.dirac x := by
  have hacc := measurable_uncurry_directAcceptedDensity β hV hξ hμ hq hν
  have hrej : Measurable (Function.uncurry
      fun u (_ : EuclideanSpace ℝ (Fin d)) ↦ directRejectionProb β V ξ μ₀Bar q₀ νBar u) :=
    (measurable_const.sub (hacc.lintegral_prod_right' (ν := volume))).comp measurable_fst
  rw [directMMKernel_def, add_apply,
    ProbabilityTheory.proposalDensityKernel_apply volume hacc x,
    Kernel.withDensity_apply Kernel.id hrej x, Kernel.id_apply]
  congr 1; ext s hs
  rw [withDensity_apply _ hs, smul_apply, smul_eq_mul, lintegral_const,
    Measure.restrict_apply MeasurableSet.univ, univ_inter]

/-- Evaluation of `directMMKernel` on any measurable set $S \subseteq \mathbb{R}^d$. -/
theorem directMMKernel_apply' {β : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ}
    {q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {νBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : Measurable V) (hξ : Measurable ξ) (hμ : Measurable μ₀Bar)
    (hq : Measurable (Function.uncurry q₀)) (hν : Measurable (Function.uncurry νBar))
    (x : EuclideanSpace ℝ (Fin d)) {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) :
    directMMKernel β V ξ μ₀Bar q₀ νBar x S =
      (∫⁻ y in S, directAcceptedDensity β V ξ μ₀Bar q₀ νBar x y) +
        S.indicator 1 x * directRejectionProb β V ξ μ₀Bar q₀ νBar x := by
  rw [directMMKernel_apply hV hξ hμ hq hν x, add_apply, withDensity_apply _ hS,
    smul_apply, Measure.dirac_apply' x hS, smul_eq_mul, mul_comm]

/-- `directMMKernel` is a Markov kernel whenever `directProposalPDF` integrates to at most $1$ on
$\mathbb{R}^d$ from every starting state $x$. -/
theorem isMarkovKernel_directMMKernel {β : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ}
    {q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {νBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : Measurable V) (hξ : Measurable ξ) (hμ : Measurable μ₀Bar)
    (hq : Measurable (Function.uncurry q₀)) (hν : Measurable (Function.uncurry νBar))
    (hle : ∀ x, ∫⁻ x', directProposalPDF ξ μ₀Bar q₀ νBar x x' ≤ 1) :
    IsMarkovKernel (directMMKernel β V ξ μ₀Bar q₀ νBar) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  rw [directMMKernel_apply' hV hξ hμ hq hν x MeasurableSet.univ, Measure.restrict_univ,
    indicator_univ, Pi.one_apply, one_mul, directRejectionProb_apply]
  have hacc_le : ∫⁻ y, directAcceptedDensity β V ξ μ₀Bar q₀ νBar x y ≤ 1 := by
    refine (lintegral_mono fun y ↦ ?_).trans (hle x)
    dsimp only
    rw [directAcceptedDensity_apply, directMicroAcceptProb_def]
    simpa only [mul_one] using mul_le_mul_right
      (ProbabilityTheory.delayedAcceptanceProb_le_one _ _ x y)
      (directProposalPDF ξ μ₀Bar q₀ νBar x y)
  exact add_tsub_cancel_of_le hacc_le

/-- Co-area specialization of `isMarkovKernel_directMMKernel` under macroscopic proposal
normalization and fiber reconstruction normalization. -/
theorem isMarkovKernel_directMMKernel_of_fiber_normalized {K : ℝ≥0} {β : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ}
    {q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {νBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hnd : n ≤ d) (hξ : LipschitzWith K ξ) (hJ : ∀ᵐ x ∂volume, 0 < coareaJacobian ξ x)
    (hV : Measurable V) (hμ : Measurable μ₀Bar)
    (hq : Measurable (Function.uncurry q₀)) (hν : Measurable (Function.uncurry νBar))
    (hq_le : ∀ z, ∫⁻ z', ENNReal.ofReal (q₀ z z') ≤ 1)
    (hν_le : ∀ᵐ z' ∂volume, ∫⁻ x' in reactionLevelSet ξ z',
      ENNReal.ofReal (coareaJacobian ξ x')⁻¹ * ENNReal.ofReal (νBar z' x') ∂μHE[d - n] ≤ 1) :
    IsMarkovKernel (directMMKernel β V ξ μ₀Bar q₀ νBar) :=
  isMarkovKernel_directMMKernel hV hξ.continuous.measurable hμ hq hν
    (lintegral_directProposalPDF_le_one hnd hξ hJ hq hν hq_le hν_le)

/-- Detailed balance (`IsReversible`) of `directMMKernel` with respect to `gibbsMeasure β V`
whenever `boltzmannWeight β V` is integrable and $\bar{\mu}_0$ is positive along $\xi$. -/
theorem isReversible_directMMKernel {β : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ}
    {q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {νBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : Measurable V) (hξ : Measurable ξ) (hμ : Measurable μ₀Bar)
    (hq : Measurable (Function.uncurry q₀)) (hν : Measurable (Function.uncurry νBar))
    (hInt : Integrable (boltzmannWeight β V) volume) (hμ_pos : ∀ x, 0 < μ₀Bar (ξ x)) :
    (directMMKernel β V ξ μ₀Bar q₀ νBar).IsReversible (gibbsMeasure β V) := by
  let acc := directAcceptedDensity β V ξ μ₀Bar q₀ νBar
  let rej := directRejectionProb β V ξ μ₀Bar q₀ νBar
  let πG (x : EuclideanSpace ℝ (Fin d)) := ENNReal.ofReal (gibbsPDF β V x)
  have hacc := measurable_uncurry_directAcceptedDensity β hV hξ hμ hq hν
  have hπG : Measurable πG := (measurable_gibbsPDF β hV).ennreal_ofReal
  intro A B hA hB
  simp_rw [directMMKernel_apply' hV hξ hμ hq hν _ hB, directMMKernel_apply' hV hξ hμ hq hν _ hA]
  have hm_int (S : Set (EuclideanSpace ℝ (Fin d))) : Measurable (fun x ↦ ∫⁻ y in S, acc x y) :=
    hacc.lintegral_prod_right' (ν := volume.restrict S)
  rw [lintegral_add_left (hm_int B), lintegral_add_left (hm_int A)]
  congr 1
  · rw [gibbsMeasure_eq_withDensity_gibbsPDF hV hInt,
      setLIntegral_withDensity_eq_setLIntegral_mul volume hπG (hm_int B) hA,
      setLIntegral_withDensity_eq_setLIntegral_mul volume hπG (hm_int A) hB]
    simp only [Pi.mul_apply]
    have hpull (S T : Set (EuclideanSpace ℝ (Fin d))) :
        (∫⁻ x in S, πG x * ∫⁻ y in T, acc x y) = ∫⁻ x in S, ∫⁻ y in T, πG x * acc x y :=
      lintegral_congr fun x ↦ (lintegral_const_mul (πG x) hacc.of_uncurry_left).symm
    rw [hpull A B, hpull B A]
    have hbal : (∫⁻ x in A, ∫⁻ y in B, πG x * acc x y) =
        ∫⁻ x in A, ∫⁻ y in B, πG y * acc y x :=
      lintegral_congr fun x ↦ lintegral_congr fun y ↦
        flux_balance_directAcceptedDensity (hμ_pos x) (hμ_pos y)
    rw [hbal]
    exact lintegral_lintegral_swap
      (((hπG.comp measurable_snd).mul (hacc.comp measurable_swap)).aemeasurable)
  · have hind (S : Set (EuclideanSpace ℝ (Fin d))) :
        (fun x ↦ S.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) x * rej x) =
          S.indicator rej := by ext x; by_cases hx : x ∈ S <;> simp [hx]
    rw [hind B, hind A, lintegral_indicator hB, lintegral_indicator hA,
      Measure.restrict_restrict hB, Measure.restrict_restrict hA, inter_comm]

/-- Stationarity (`Invariant`) of `gibbsMeasure β V` under `directMMKernel`. -/
theorem invariant_directMMKernel {β : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {μ₀Bar : EuclideanSpace ℝ (Fin n) → ℝ}
    {q₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {νBar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : Measurable V) (hξ : Measurable ξ) (hμ : Measurable μ₀Bar)
    (hq : Measurable (Function.uncurry q₀)) (hν : Measurable (Function.uncurry νBar))
    (hInt : Integrable (boltzmannWeight β V) volume) (hμ_pos : ∀ x, 0 < μ₀Bar (ξ x))
    (hle : ∀ x, ∫⁻ x', directProposalPDF ξ μ₀Bar q₀ νBar x x' ≤ 1) :
    (directMMKernel β V ξ μ₀Bar q₀ νBar).Invariant (gibbsMeasure β V) := by
  have : IsMarkovKernel (directMMKernel β V ξ μ₀Bar q₀ νBar) :=
    isMarkovKernel_directMMKernel hV hξ hμ hq hν hle
  exact (isReversible_directMMKernel hV hξ hμ hq hν hInt hμ_pos).invariant

end DirectMMMCMC

end Papers.arxiv_2003_11962
