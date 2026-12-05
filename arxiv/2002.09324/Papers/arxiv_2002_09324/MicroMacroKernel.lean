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

public import PaperLib.Probability.MarkovChain.HarrisMixing
public import PaperLib.Probability.MonteCarlo.MetropolisHastings
public import Papers.arxiv_2002_09324.EffectiveDynamics

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The Micro-Macro Markov Chain Monte Carlo Kernel and Convergence

This module formalizes Section 3 and Section 4.1 of `arXiv:2002.09324v1`:

1. **Macroscopic and microscopic Metropolis–Hastings kernels**: macroscopic acceptance rate
   `coarseAcceptProb`, macroscopic MH kernel `coarseMHKernel`, lifted proposal density
   `microMacroProposalDensity` ($q(x' \mid x)$), microscopic acceptance rate `microAcceptProb`
   (both in terms of $\mu, \bar{\mu}_0, \bar{\nu}$ and via the `coarseMHKernel` ratio
   factorization `microAcceptProb_eq_mhAcceptProb`), and the full micro-macro MCMC kernel
   `microMacroKernel` ($\mathcal{K}_{mM}$).
2. **Exact reconstruction identity**: characterization of exact reconstruction
   $\mu(x) = \bar{\nu}(x \mid \xi(x)) \bar{\mu}_0(\xi(x))$ (`microAcceptProb_eq_one_of_exact`,
   `microMacroKernel_apply_of_exact`, and the Gibbs fiber instantiation
   `gibbsDensity_eq_marginal_mul_exactReconstruction_ennreal`).
3. **Convergence and ergodicity**:
   * Detailed balance and stationarity of `coarseMHKernel` wrt $\bar{\mu}_0$
     (`isReversible_coarseMHKernel`, `invariant_coarseMHKernel`).
   * Markov conservation (`isMarkovKernel_microMacroKernel`), detailed balance
     (`isReversible_microMacroKernel`, `isReversible_microMacroKernel_normalizedDensityMeasure`),
     and stationarity (`invariant_microMacroKernel`) of `microMacroKernel` wrt $\mu$, proven
     on $\mathbb{R}^d$ for arbitrary target densities $\mu$, approximate coarse densities
     $\bar{\mu}_0$, and reconstruction densities $\bar{\nu}$.
   * $\mu$-irreducibility (`isIrreducible_microMacroKernel`), general-state-space aperiodicity
     (`isAperiodicGeneral_microMacroKernel`), holding-atom characterization
     (`microMacroKernel_singleton_pos_iff`), small-ball Doeblin minorization
     (`exists_smallBall_doeblinMinorized_microMacroKernel`), Harris recurrence
     (`isHarrisRecurrent_microMacroKernel`), pointwise total-variation convergence
     (`tendsto_tvDist_pow_microMacroKernel`), and Birkhoff $L^1$ Cesàro ergodicity
     (`ae_tendsto_cesaro_microMacroKernel`).

## Main declarations

* `Papers.«arxiv-2002.09324».coarseAcceptProb`,
  `Papers.«arxiv-2002.09324».coarseMHKernel`,
  `Papers.«arxiv-2002.09324».microMacroProposalDensity`,
  `Papers.«arxiv-2002.09324».microAcceptProb`,
  `Papers.«arxiv-2002.09324».microMacroKernel`.
* `Papers.«arxiv-2002.09324».microAcceptProb_eq_one_of_exact`,
  `Papers.«arxiv-2002.09324».microMacroKernel_apply_of_exact`.
* `Papers.«arxiv-2002.09324».isMarkovKernel_microMacroKernel`,
  `Papers.«arxiv-2002.09324».isReversible_microMacroKernel`,
  `Papers.«arxiv-2002.09324».invariant_microMacroKernel`,
  `Papers.«arxiv-2002.09324».isIrreducible_microMacroKernel`,
  `Papers.«arxiv-2002.09324».isAperiodicGeneral_microMacroKernel`,
  `Papers.«arxiv-2002.09324».isHarrisRecurrent_microMacroKernel`,
  `Papers.«arxiv-2002.09324».tendsto_tvDist_pow_microMacroKernel`,
  `Papers.«arxiv-2002.09324».ae_tendsto_cesaro_microMacroKernel`.

## Source correspondence

* `main.tex`:
  * `\label{eq:coarseaccept}`: `coarseAcceptProb`.
  * `\label{eq:coarsetransitionkernel}`: `coarseMHKernel`.
  * `\label{eq:coarsetransitionprobability}`, `\label{eq:q}`: `microMacroProposalDensity`.
  * `\label{eq:fineacceptreject}`: `microAcceptProb`, `microAcceptProb_eq_mhAcceptProb`.
  * `\label{rem:exactreconstruction}`, `\label{eq:exactreconstruction5}`:
    `microAcceptProb_eq_one_of_exact`, `microMacroKernel_apply_of_exact`,
    `gibbsDensity_eq_marginal_mul_exactReconstruction_ennreal`.
  * `\label{eq:mMtransition kernel}`: `microMacroKernel`, `microMacroKernel_apply`,
    `microMacroKernel_apply'`.
  * `\label{thm:convergence_mM-MCMC}`: `isReversible_microMacroKernel`,
    `invariant_microMacroKernel`, `isIrreducible_microMacroKernel`,
    `isAperiodicGeneral_microMacroKernel`, `microMacroKernel_singleton_pos_iff`,
    `isHarrisRecurrent_microMacroKernel`, `tendsto_tvDist_pow_microMacroKernel`,
    `ae_tendsto_cesaro_microMacroKernel`.

## Formalization notes

* In `\label{thm:convergence_mM-MCMC}` (iv) of `arXiv:2002.09324v1`, the proof argues by
  contradiction that $\mathcal{K}(\{x\} \mid x) = 0$ for all $x \in \mathbb{R}^d$ would imply
  $\alpha_{CG} = \alpha_F = 1$ a.e. and hence that $q_0$ equals the exact time-discrete effective
  dynamics. That deduction fails when $q_0(z' \mid z) = \mu_0(z')$ (an independent draw from
  the invariant distribution, distinct from the effective Langevin dynamics) together with exact
  $\bar{\mu}_0 = \mu_0$ and $\bar{\nu} = \nu$: we have $\alpha_{CG} = \alpha_F = 1$ everywhere
  and $\mathcal{K}_{mM}(x, \{x\}) = 0$ for every $x \in \mathbb{R}^d$, yet the chain is still
  aperiodic (`IsAperiodicGeneral`). This witness is formalized in `MicroMacroWitness.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2002_09324

open MeasureTheory Measure Set Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

section MacroAndMicroDefinitions

variable {d n : ℕ}

/-- Macroscopic Metropolis–Hastings acceptance probability
$\alpha_{CG}(z' \mid z) = \min\{1, (\bar{\mu}_0(z') q_0(z \mid z')) /
(\bar{\mu}_0(z) q_0(z' \mid z))\}$.
Argument order `(z, z')` denotes a proposal from `z` to `z'`. -/
noncomputable def coarseAcceptProb (μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (q0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (z z' : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  mhAcceptProb μBar0 q0 z z'

theorem coarseAcceptProb_def (μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (q0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    coarseAcceptProb μBar0 q0 = mhAcceptProb μBar0 q0 := rfl

@[simp, grind =]
theorem coarseAcceptProb_apply (μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (q0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (z z' : EuclideanSpace ℝ (Fin n)) :
    coarseAcceptProb μBar0 q0 z z' = mhAcceptProb μBar0 q0 z z' := rfl

/-- Macroscopic Metropolis–Hastings transition kernel $\mathcal{D}$ on $\mathbb{R}^n$ with
reference Lebesgue measure `volume`, approximate coarse target `μBar0`, and proposal `q0`. -/
noncomputable def coarseMHKernel (μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (q0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
  mhKernel volume μBar0 q0

theorem coarseMHKernel_def (μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (q0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    coarseMHKernel μBar0 q0 = mhKernel volume μBar0 q0 := rfl

@[simp, grind =]
theorem coarseMHKernel_apply (μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (q0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (hμ : Measurable μBar0) (hq : Measurable (Function.uncurry q0))
    (hq_top : ∀ z z', q0 z z' ≠ ⊤) (z : EuclideanSpace ℝ (Fin n)) :
    coarseMHKernel μBar0 q0 z =
      (volume.withDensity (q0 z)).withDensity (coarseAcceptProb μBar0 q0 z) +
        acceptRejectRejectionProb (proposalDensityKernel volume q0)
          (coarseAcceptProb μBar0 q0) z • Measure.dirac z :=
  mhKernel_apply volume hμ hq hq_top z

/-- Continuous part of the lifted microscopic proposal density
$q(x' \mid x) = \bar{\nu}(x' \mid \xi(x'))\,\alpha_{CG}(\xi(x') \mid \xi(x))\,
q_0(\xi(x') \mid \xi(x))$.
Argument order `(x, x')` denotes a transition from `x` to `x'`. -/
noncomputable def microMacroProposalDensity
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (q0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (νBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (x x' : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  νBar x' (ξ x') * (coarseAcceptProb μBar0 q0 (ξ x) (ξ x') * q0 (ξ x) (ξ x'))

theorem microMacroProposalDensity_def
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (q0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (νBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    microMacroProposalDensity ξ μBar0 q0 νBar =
      fun x x' ↦ νBar x' (ξ x') * (coarseAcceptProb μBar0 q0 (ξ x) (ξ x') * q0 (ξ x) (ξ x')) :=
  rfl

@[simp, grind =]
theorem microMacroProposalDensity_apply
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (q0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (νBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (x x' : EuclideanSpace ℝ (Fin d)) :
    microMacroProposalDensity ξ μBar0 q0 νBar x x' =
      νBar x' (ξ x') * (coarseAcceptProb μBar0 q0 (ξ x) (ξ x') * q0 (ξ x) (ξ x')) :=
  rfl

/-- Microscopic acceptance probability $\alpha_F(x' \mid x)$ in the mM-MCMC scheme:
$\min\{1, (\mu(x')\,\bar{\mu}_0(\xi(x))\,\bar{\nu}(x \mid \xi(x))) /
(\mu(x)\,\bar{\mu}_0(\xi(x'))\,\bar{\nu}(x' \mid \xi(x')))\}$
(taking $1$ when the denominator vanishes). -/
noncomputable def microAcceptProb
    (μ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (νBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (x x' : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  targetRatioAcceptProb (fun y ↦ μ y / (μBar0 (ξ y) * νBar y (ξ y))) x x'

theorem microAcceptProb_def
    (μ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (νBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    microAcceptProb μ ξ μBar0 νBar =
      targetRatioAcceptProb (fun y ↦ μ y / (μBar0 (ξ y) * νBar y (ξ y))) := rfl

@[simp, grind =]
theorem microAcceptProb_apply
    (μ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (νBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (x x' : EuclideanSpace ℝ (Fin d)) :
    microAcceptProb μ ξ μBar0 νBar x x' =
      targetRatioAcceptProb (fun y ↦ μ y / (μBar0 (ξ y) * νBar y (ξ y))) x x' := rfl

/-- The full micro-macro MCMC transition kernel $\mathcal{K}_{mM}$ with direct reconstruction
on $\mathbb{R}^d$, formed by applying the microscopic acceptance probability `microAcceptProb` to
the lifted sub-probability proposal density `microMacroProposalDensity`, and keeping all
rejected mass (both macroscopic rejection `1 - ∫ α_CG q_0` and microscopic rejection
`∫ (1 - α_F) q`) at `Measure.dirac x` so that `microMacroKernel` is a genuine Markov kernel
(`\label{eq:mMtransition kernel}`). Specifically, whenever `P` is a sub-probability kernel
(`∀ x, P x univ ≤ 1`) and `α ≤ 1`, `acceptRejectKernel` has `r(P, α)(x) = ∫ (1 - α) dP`, and
adding `(1 - P x univ) • δ_x` gives total mass `∫ α dP + (∫ (1 - α) dP + 1 - P x univ) = 1`,
matching $\alpha_F(x'|x) q(x'|x) + (1 - \int \alpha_F(y|x) q(y|x)\,dy) \delta_x$. -/
noncomputable def microMacroKernel
    (μ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (q0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (νBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
  @dite _ (Measurable (Function.uncurry (microMacroProposalDensity ξ μBar0 q0 νBar)) ∧
      Measurable (Function.uncurry (microAcceptProb μ ξ μBar0 νBar)) ∧
      (∀ x x', microMacroProposalDensity ξ μBar0 q0 νBar x x' ≠ ⊤))
    (Classical.propDecidable _)
    (fun h ↦
      have : IsSFiniteKernel
          (proposalDensityKernel volume (microMacroProposalDensity ξ μBar0 q0 νBar)) :=
        isSFiniteKernel_proposalDensityKernel volume h.2.2
      Kernel.withDensity
          (proposalDensityKernel volume (microMacroProposalDensity ξ μBar0 q0 νBar))
          (microAcceptProb μ ξ μBar0 νBar) +
        Kernel.withDensity Kernel.id (fun x _ ↦
          1 - ∫⁻ x', microAcceptProb μ ξ μBar0 νBar x x' *
            microMacroProposalDensity ξ μBar0 q0 νBar x x'))
    (fun _ ↦ 0)

theorem microMacroKernel_def
    (μ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (q0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (νBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    microMacroKernel μ ξ μBar0 q0 νBar =
      @dite _ (Measurable (Function.uncurry (microMacroProposalDensity ξ μBar0 q0 νBar)) ∧
          Measurable (Function.uncurry (microAcceptProb μ ξ μBar0 νBar)) ∧
          (∀ x x', microMacroProposalDensity ξ μBar0 q0 νBar x x' ≠ ⊤))
        (Classical.propDecidable _)
        (fun h ↦
          have : IsSFiniteKernel
              (proposalDensityKernel volume (microMacroProposalDensity ξ μBar0 q0 νBar)) :=
            isSFiniteKernel_proposalDensityKernel volume h.2.2
          Kernel.withDensity
              (proposalDensityKernel volume (microMacroProposalDensity ξ μBar0 q0 νBar))
              (microAcceptProb μ ξ μBar0 νBar) +
            Kernel.withDensity Kernel.id (fun x _ ↦
              1 - ∫⁻ x', microAcceptProb μ ξ μBar0 νBar x x' *
                microMacroProposalDensity ξ μBar0 q0 νBar x x'))
        (fun _ ↦ 0) := rfl

lemma measurable_uncurry_microMacroProposalDensity
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hξ : Measurable ξ)
    {μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hμ0 : Measurable μBar0)
    {q0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hq0 : Measurable (Function.uncurry q0))
    {νBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hν : Measurable (Function.uncurry νBar)) :
    Measurable (Function.uncurry (microMacroProposalDensity ξ μBar0 q0 νBar)) := by
  have h1 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      νBar p.2 (ξ p.2)) :=
    hν.comp (measurable_snd.prodMk (hξ.comp measurable_snd))
  have hξpair : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (ξ p.1, ξ p.2)) :=
    (hξ.comp measurable_fst).prodMk (hξ.comp measurable_snd)
  have h2 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      coarseAcceptProb μBar0 q0 (ξ p.1) (ξ p.2)) :=
    (measurable_uncurry_mhAcceptProb hμ0 hq0).comp hξpair
  have h3 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      q0 (ξ p.1) (ξ p.2)) :=
    hq0.comp hξpair
  exact h1.mul (h2.mul h3)

lemma measurable_uncurry_microAcceptProb
    {μ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hμ : Measurable μ)
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hξ : Measurable ξ)
    {μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hμ0 : Measurable μBar0)
    {νBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hν : Measurable (Function.uncurry νBar)) :
    Measurable (Function.uncurry (microAcceptProb μ ξ μBar0 νBar)) := by
  have hm : Measurable (fun y ↦ μ y / (μBar0 (ξ y) * νBar y (ξ y))) :=
    hμ.div ((hμ0.comp hξ).mul (hν.comp (measurable_id.prodMk hξ)))
  exact measurable_uncurry_targetRatioAcceptProb hm

lemma microMacroProposalDensity_ne_top
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {q0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {νBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hq0_top : ∀ z z', q0 z z' ≠ ⊤) (hν_top : ∀ y, νBar y (ξ y) ≠ ⊤)
    (x x' : EuclideanSpace ℝ (Fin d)) :
    microMacroProposalDensity ξ μBar0 q0 νBar x x' ≠ ⊤ :=
  ENNReal.mul_ne_top (hν_top x')
    (ENNReal.mul_ne_top (mhAcceptProb_ne_top _ _ _ _) (hq0_top (ξ x) (ξ x')))

theorem microAcceptProb_le_one
    (μ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
    (ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (νBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (x x' : EuclideanSpace ℝ (Fin d)) :
    microAcceptProb μ ξ μBar0 νBar x x' ≤ 1 :=
  targetRatioAcceptProb_le_one _ _ _

lemma microMacroKernel_eq
    {μ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hμ : Measurable μ)
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hξ : Measurable ξ)
    {μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hμ0 : Measurable μBar0)
    {q0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hq0 : Measurable (Function.uncurry q0)) (hq0_top : ∀ z z', q0 z z' ≠ ⊤)
    {νBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hν : Measurable (Function.uncurry νBar)) (hν_top : ∀ y, νBar y (ξ y) ≠ ⊤) :
    let q := microMacroProposalDensity ξ μBar0 q0 νBar
    let α := microAcceptProb μ ξ μBar0 νBar
    have : IsSFiniteKernel (proposalDensityKernel volume q) :=
      isSFiniteKernel_proposalDensityKernel volume (microMacroProposalDensity_ne_top hq0_top hν_top)
    microMacroKernel μ ξ μBar0 q0 νBar =
      Kernel.withDensity (proposalDensityKernel volume q) α +
        Kernel.withDensity Kernel.id (fun x _ ↦ 1 - ∫⁻ x', α x x' * q x x') := by
  have hq_m := measurable_uncurry_microMacroProposalDensity hξ hμ0 hq0 hν
  have hα_m := measurable_uncurry_microAcceptProb hμ hξ hμ0 hν
  have htop := microMacroProposalDensity_ne_top (ξ := ξ) (μBar0 := μBar0) hq0_top hν_top
  rw [microMacroKernel_def]
  exact dite_eq_left ⟨hq_m, hα_m, htop⟩

@[simp, grind =]
theorem microMacroKernel_apply
    {μ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hμ : Measurable μ)
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hξ : Measurable ξ)
    {μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hμ0 : Measurable μBar0)
    {q0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hq0 : Measurable (Function.uncurry q0)) (hq0_top : ∀ z z', q0 z z' ≠ ⊤)
    {νBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hν : Measurable (Function.uncurry νBar)) (hν_top : ∀ y, νBar y (ξ y) ≠ ⊤)
    (x : EuclideanSpace ℝ (Fin d)) :
    microMacroKernel μ ξ μBar0 q0 νBar x =
      (volume.withDensity (microMacroProposalDensity ξ μBar0 q0 νBar x)).withDensity
          (microAcceptProb μ ξ μBar0 νBar x) +
        (1 - ∫⁻ x', microAcceptProb μ ξ μBar0 νBar x x' *
            microMacroProposalDensity ξ μBar0 q0 νBar x x') • Measure.dirac x := by
  have hq_m := measurable_uncurry_microMacroProposalDensity hξ hμ0 hq0 hν
  have hα_m := measurable_uncurry_microAcceptProb hμ hξ hμ0 hν
  have htop := microMacroProposalDensity_ne_top (ξ := ξ) (μBar0 := μBar0) hq0_top hν_top
  have : IsSFiniteKernel
      (proposalDensityKernel volume (microMacroProposalDensity ξ μBar0 q0 νBar)) :=
    isSFiniteKernel_proposalDensityKernel volume htop
  have hr : Measurable (Function.uncurry fun a (_ : EuclideanSpace ℝ (Fin d)) ↦
      1 - ∫⁻ x', microAcceptProb μ ξ μBar0 νBar a x' *
        microMacroProposalDensity ξ μBar0 q0 νBar a x') :=
    (measurable_const.sub ((hα_m.mul hq_m).lintegral_prod_right')).comp measurable_fst
  rw [microMacroKernel_eq hμ hξ hμ0 hq0 hq0_top hν hν_top, add_apply,
    Kernel.withDensity_apply _ hα_m x, proposalDensityKernel_apply volume hq_m x,
    Kernel.withDensity_apply Kernel.id hr x, Kernel.id_apply]
  congr 1
  ext s hs
  rw [withDensity_apply _ hs, smul_apply, smul_eq_mul, lintegral_const,
    Measure.restrict_apply MeasurableSet.univ, univ_inter]

/-- Setwise evaluation of `microMacroKernel` on any measurable set $A \subseteq \mathbb{R}^d$,
matching `\label{eq:mMtransition kernel}` literally. -/
theorem microMacroKernel_apply'
    {μ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hμ : Measurable μ)
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hξ : Measurable ξ)
    {μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hμ0 : Measurable μBar0)
    {q0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hq0 : Measurable (Function.uncurry q0)) (hq0_top : ∀ z z', q0 z z' ≠ ⊤)
    {νBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hν : Measurable (Function.uncurry νBar)) (hν_top : ∀ y, νBar y (ξ y) ≠ ⊤)
    (x : EuclideanSpace ℝ (Fin d)) {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) :
    microMacroKernel μ ξ μBar0 q0 νBar x A =
      (∫⁻ x' in A,
          microAcceptProb μ ξ μBar0 νBar x x' *
            microMacroProposalDensity ξ μBar0 q0 νBar x x') +
        A.indicator 1 x *
          (1 - ∫⁻ y, microAcceptProb μ ξ μBar0 νBar x y *
            microMacroProposalDensity ξ μBar0 q0 νBar x y) := by
  have hq_m := measurable_uncurry_microMacroProposalDensity hξ hμ0 hq0 hν
  have hα_m := measurable_uncurry_microAcceptProb hμ hξ hμ0 hν
  rw [microMacroKernel_apply hμ hξ hμ0 hq0 hq0_top hν hν_top x, add_apply,
    withDensity_apply _ hA,
    setLIntegral_withDensity_eq_setLIntegral_mul volume hq_m.of_uncurry_left
      hα_m.of_uncurry_left hA,
    smul_apply, Measure.dirac_apply' x hA, smul_eq_mul, mul_comm (1 - _) (A.indicator 1 x)]
  congr 1
  refine setLIntegral_congr_fun hA fun x' _ ↦ ?_
  simp [mul_comm]

/-- Explicit fractional expression for `microAcceptProb` matching `\label{eq:fineacceptreject}`
when `μ`, `μBar0`, `νBar` are strictly positive and finite. -/
theorem microAcceptProb_eq_min_ratio
    {μ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {νBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {x x' : EuclideanSpace ℝ (Fin d)}
    (hμx : μ x ≠ 0) (hμx_top : μ x ≠ ⊤)
    (h0x : 0 < μBar0 (ξ x)) (h0x_top : μBar0 (ξ x) ≠ ⊤)
    (h0x' : 0 < μBar0 (ξ x')) (h0x'_top : μBar0 (ξ x') ≠ ⊤)
    (hνx : 0 < νBar x (ξ x)) (hνx_top : νBar x (ξ x) ≠ ⊤)
    (hνx' : 0 < νBar x' (ξ x')) (hνx'_top : νBar x' (ξ x') ≠ ⊤) :
    microAcceptProb μ ξ μBar0 νBar x x' =
      min 1 ((μ x' * (μBar0 (ξ x) * νBar x (ξ x))) /
        (μ x * (μBar0 (ξ x') * νBar x' (ξ x')))) := by
  let a := μBar0 (ξ x) * νBar x (ξ x)
  let b := μBar0 (ξ x') * νBar x' (ξ x')
  have ha0 : a ≠ 0 := mul_ne_zero h0x.ne' hνx.ne'
  have ha_top : a ≠ ⊤ := ENNReal.mul_ne_top h0x_top hνx_top
  have hb0 : b ≠ 0 := mul_ne_zero h0x'.ne' hνx'.ne'
  have hb_top : b ≠ ⊤ := ENNReal.mul_ne_top h0x'_top hνx'_top
  have hden0 : (fun y ↦ μ y / (μBar0 (ξ y) * νBar y (ξ y))) x ≠ 0 :=
    ENNReal.div_ne_zero.mpr ⟨hμx, ha_top⟩
  rw [microAcceptProb_apply,
    targetRatioAcceptProb_of_ne_zero (π := fun y ↦ μ y / (μBar0 (ξ y) * νBar y (ξ y))) hden0]
  congr 1
  change (μ x' / b) / (μ x / a) = (μ x' * a) / (μ x * b)
  rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
    ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.mpr ha_top)) (Or.inl (ENNReal.inv_ne_top.mpr ha0)),
    inv_inv]
  conv_rhs => rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl hμx) (Or.inl hμx_top)]
  ac_rfl

/-- Equivalence between `microAcceptProb` and `mhAcceptProb μ (microMacroProposalDensity ...)`
for strictly positive finite densities (`\label{eq:fineacceptreject}`). -/
theorem microAcceptProb_eq_mhAcceptProb
    {μ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {q0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {νBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {x x' : EuclideanSpace ℝ (Fin d)}
    (hμx : μ x ≠ 0) (hμx_top : μ x ≠ ⊤)
    (h0x : 0 < μBar0 (ξ x)) (h0x_top : μBar0 (ξ x) ≠ ⊤)
    (h0x' : 0 < μBar0 (ξ x')) (h0x'_top : μBar0 (ξ x') ≠ ⊤)
    (hqx : 0 < q0 (ξ x) (ξ x')) (hqx_top : q0 (ξ x) (ξ x') ≠ ⊤)
    (hqx' : 0 < q0 (ξ x') (ξ x)) (hqx'_top : q0 (ξ x') (ξ x) ≠ ⊤)
    (hνx : 0 < νBar x (ξ x)) (hνx_top : νBar x (ξ x) ≠ ⊤)
    (hνx' : 0 < νBar x' (ξ x')) (hνx'_top : νBar x' (ξ x') ≠ ⊤) :
    microAcceptProb μ ξ μBar0 νBar x x' =
      mhAcceptProb μ (microMacroProposalDensity ξ μBar0 q0 νBar) x x' := by
  let q := microMacroProposalDensity ξ μBar0 q0 νBar
  have hflux_fwd_top : μBar0 (ξ x) * q0 (ξ x) (ξ x') ≠ ⊤ := ENNReal.mul_ne_top h0x_top hqx_top
  have hflux_rev_top : μBar0 (ξ x') * q0 (ξ x') (ξ x) ≠ ⊤ := ENNReal.mul_ne_top h0x'_top hqx'_top
  have hcg_pos : 0 < coarseAcceptProb μBar0 q0 (ξ x) (ξ x') * q0 (ξ x) (ξ x') := by
    by_cases hle : μBar0 (ξ x') * q0 (ξ x') (ξ x) ≤ μBar0 (ξ x) * q0 (ξ x) (ξ x')
    · rw [coarseAcceptProb_apply,
        mhAcceptProb_of_mul_ne_zero (mul_ne_zero h0x.ne' hqx.ne')]
      have hmin : min 1 ((μBar0 (ξ x') * q0 (ξ x') (ξ x)) / (μBar0 (ξ x) * q0 (ξ x) (ξ x'))) =
          (μBar0 (ξ x') * q0 (ξ x') (ξ x)) / (μBar0 (ξ x) * q0 (ξ x) (ξ x')) :=
        min_eq_right (ENNReal.div_le_of_le_mul (by rwa [one_mul]))
      rw [hmin]
      exact ENNReal.mul_pos (ENNReal.div_ne_zero.mpr
        ⟨mul_ne_zero h0x'.ne' hqx'.ne', hflux_fwd_top⟩) hqx.ne'
    · rw [coarseAcceptProb_apply,
        mhAcceptProb_of_mul_ne_zero (mul_ne_zero h0x.ne' hqx.ne'),
        min_eq_left (ENNReal.le_div_iff_mul_le (Or.inl (mul_ne_zero h0x.ne' hqx.ne'))
          (Or.inl hflux_fwd_top) |>.mpr (by rw [one_mul]; exact (not_le.mp hle).le)),
        one_mul]
      exact hqx
  have hqx_pos : 0 < q x x' := by
    dsimp only [q]
    rw [microMacroProposalDensity_apply]
    exact ENNReal.mul_pos hνx'.ne' hcg_pos.ne'
  rw [microAcceptProb_eq_min_ratio hμx hμx_top h0x h0x_top h0x' h0x'_top hνx hνx_top
      hνx' hνx'_top,
    mhAcceptProb_of_mul_ne_zero (mul_ne_zero hμx hqx_pos.ne')]
  congr 1
  let cgFwd := coarseAcceptProb μBar0 q0 (ξ x) (ξ x') * q0 (ξ x) (ξ x')
  let cgRev := coarseAcceptProb μBar0 q0 (ξ x') (ξ x) * q0 (ξ x') (ξ x)
  have hdb : μBar0 (ξ x) * cgFwd = μBar0 (ξ x') * cgRev := by
    have hfb := flux_balance_mhAcceptProb hflux_fwd_top hflux_rev_top
    simpa [cgFwd, cgRev, coarseAcceptProb_apply, mul_assoc, mul_left_comm, mul_comm] using hfb
  have hcgFwd_top : cgFwd ≠ ⊤ := ENNReal.mul_ne_top (mhAcceptProb_ne_top _ _ _ _) hqx_top
  have hcgFwd_pos : cgFwd ≠ 0 := hcg_pos.ne'
  have hq_fwd : q x x' = νBar x' (ξ x') * cgFwd := rfl
  have hq_rev : q x' x = νBar x (ξ x) * cgRev := rfl
  rw [hq_fwd, hq_rev]
  have htop_left : μ x * (μBar0 (ξ x') * νBar x' (ξ x')) ≠ ⊤ :=
    ENNReal.mul_ne_top hμx_top (ENNReal.mul_ne_top h0x'_top hνx'_top)
  have htop_right : μ x * (νBar x' (ξ x') * cgFwd) ≠ ⊤ :=
    ENNReal.mul_ne_top hμx_top (ENNReal.mul_ne_top hνx'_top hcgFwd_top)
  have hpos_left : μ x * (μBar0 (ξ x') * νBar x' (ξ x')) ≠ 0 :=
    mul_ne_zero hμx (mul_ne_zero h0x'.ne' hνx'.ne')
  have hpos_right : μ x * (νBar x' (ξ x') * cgFwd) ≠ 0 :=
    mul_ne_zero hμx (mul_ne_zero hνx'.ne' hcgFwd_pos)
  have heq_mul : (μ x' * (μBar0 (ξ x) * νBar x (ξ x))) * (μ x * (νBar x' (ξ x') * cgFwd)) =
      (μ x' * (νBar x (ξ x) * cgRev)) * (μ x * (μBar0 (ξ x') * νBar x' (ξ x'))) := by
    calc (μ x' * (μBar0 (ξ x) * νBar x (ξ x))) * (μ x * (νBar x' (ξ x') * cgFwd))
        = μ x' * νBar x (ξ x) * μ x * νBar x' (ξ x') * (μBar0 (ξ x) * cgFwd) := by ac_rfl
      _ = μ x' * νBar x (ξ x) * μ x * νBar x' (ξ x') * (μBar0 (ξ x') * cgRev) := by rw [hdb]
      _ = (μ x' * (νBar x (ξ x) * cgRev)) * (μ x * (μBar0 (ξ x') * νBar x' (ξ x'))) := by ac_rfl
  have hinv_l : (μ x * (μBar0 (ξ x') * νBar x' (ξ x'))) *
      (μ x * (μBar0 (ξ x') * νBar x' (ξ x')))⁻¹ = 1 :=
    ENNReal.mul_inv_cancel hpos_left htop_left
  have hinv_r : (μ x * (νBar x' (ξ x') * cgFwd)) *
      (μ x * (νBar x' (ξ x') * cgFwd))⁻¹ = 1 :=
    ENNReal.mul_inv_cancel hpos_right htop_right
  calc (μ x' * (μBar0 (ξ x) * νBar x (ξ x))) / (μ x * (μBar0 (ξ x') * νBar x' (ξ x')))
      = (μ x' * (μBar0 (ξ x) * νBar x (ξ x))) *
          (μ x * (μBar0 (ξ x') * νBar x' (ξ x')))⁻¹ * 1 := by
          rw [mul_one, ENNReal.div_eq_inv_mul, mul_comm]
    _ = (μ x' * (μBar0 (ξ x) * νBar x (ξ x))) *
          (μ x * (μBar0 (ξ x') * νBar x' (ξ x')))⁻¹ *
          ((μ x * (νBar x' (ξ x') * cgFwd)) *
            (μ x * (νBar x' (ξ x') * cgFwd))⁻¹) := by rw [hinv_r]
    _ = ((μ x' * (μBar0 (ξ x) * νBar x (ξ x))) * (μ x * (νBar x' (ξ x') * cgFwd))) *
          (μ x * (μBar0 (ξ x') * νBar x' (ξ x')))⁻¹ *
          (μ x * (νBar x' (ξ x') * cgFwd))⁻¹ := by ac_rfl
    _ = ((μ x' * (νBar x (ξ x) * cgRev)) * (μ x * (μBar0 (ξ x') * νBar x' (ξ x')))) *
          (μ x * (μBar0 (ξ x') * νBar x' (ξ x')))⁻¹ *
          (μ x * (νBar x' (ξ x') * cgFwd))⁻¹ := by rw [heq_mul]
    _ = (μ x' * (νBar x (ξ x) * cgRev)) *
          ((μ x * (μBar0 (ξ x') * νBar x' (ξ x'))) *
            (μ x * (μBar0 (ξ x') * νBar x' (ξ x')))⁻¹) *
          (μ x * (νBar x' (ξ x') * cgFwd))⁻¹ := by ac_rfl
    _ = (μ x' * (νBar x (ξ x) * cgRev)) / (μ x * (νBar x' (ξ x') * cgFwd)) := by
          rw [hinv_l, mul_one, ENNReal.div_eq_inv_mul, mul_comm]

end MacroAndMicroDefinitions

section ExactReconstruction

variable {d n : ℕ}

/-- Exact reconstruction property `\label{eq:exactreconstruction5}`: when
$\mu(x) = \bar{\nu}(x \mid \xi(x))\,\bar{\mu}_0(\xi(x))$ holds with positive finite factors,
the microscopic acceptance probability $\alpha_F(x' \mid x)$ is identically $1$. -/
theorem microAcceptProb_eq_one_of_exact
    {μ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {νBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hexact : ∀ y, μ y = μBar0 (ξ y) * νBar y (ξ y))
    (h0_pos : ∀ y, 0 < μBar0 (ξ y)) (h0_top : ∀ y, μBar0 (ξ y) ≠ ⊤)
    (hν_pos : ∀ y, 0 < νBar y (ξ y)) (hν_top : ∀ y, νBar y (ξ y) ≠ ⊤)
    (x x' : EuclideanSpace ℝ (Fin d)) :
    microAcceptProb μ ξ μBar0 νBar x x' = 1 := by
  have hconst : ∀ y, μ y / (μBar0 (ξ y) * νBar y (ξ y)) = 1 := fun y ↦ by
    rw [hexact y]
    exact ENNReal.div_self (mul_ne_zero (h0_pos y).ne' (hν_pos y).ne')
      (ENNReal.mul_ne_top (h0_top y) (hν_top y))
  rw [microAcceptProb_apply, targetRatioAcceptProb_of_ne_zero (by rw [hconst x]; exact one_ne_zero),
    hconst x, hconst x', div_one, min_self]

/-- When exact reconstruction holds, `microMacroKernel` reduces directly to the lifted
proposal density `q` plus the macroscopic rejection atom `(1 - ∫ y, q(x, y)) • δ_x`. -/
theorem microMacroKernel_apply_of_exact
    {μ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hμ : Measurable μ)
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hξ : Measurable ξ)
    {μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hμ0 : Measurable μBar0)
    {q0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hq0 : Measurable (Function.uncurry q0)) (hq0_top : ∀ z z', q0 z z' ≠ ⊤)
    {νBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hν : Measurable (Function.uncurry νBar)) (hν_top : ∀ y, νBar y (ξ y) ≠ ⊤)
    (hexact : ∀ y, μ y = μBar0 (ξ y) * νBar y (ξ y))
    (h0_pos : ∀ y, 0 < μBar0 (ξ y)) (h0_top : ∀ y, μBar0 (ξ y) ≠ ⊤)
    (hν_pos : ∀ y, 0 < νBar y (ξ y)) (x : EuclideanSpace ℝ (Fin d)) :
    microMacroKernel μ ξ μBar0 q0 νBar x =
      volume.withDensity (microMacroProposalDensity ξ μBar0 q0 νBar x) +
        (1 - ∫⁻ x', microMacroProposalDensity ξ μBar0 q0 νBar x x') • Measure.dirac x := by
  have h1 : ∀ y, microAcceptProb μ ξ μBar0 νBar x y = 1 :=
    fun y ↦ microAcceptProb_eq_one_of_exact hexact h0_pos h0_top hν_pos hν_top x y
  rw [microMacroKernel_apply hμ hξ hμ0 hq0 hq0_top hν hν_top x]
  have hwd : (volume.withDensity (microMacroProposalDensity ξ μBar0 q0 νBar x)).withDensity
      (microAcceptProb μ ξ μBar0 νBar x) =
      volume.withDensity (microMacroProposalDensity ξ μBar0 q0 νBar x) := by
    conv_lhs => rw [show microAcceptProb μ ξ μBar0 νBar x = 1 from funext h1, withDensity_one]
  simp_rw [h1, one_mul, hwd]

/-- Instantiation of exact reconstruction on the Gibbs measure `gibbsUnnormDensity β V` using
`rcMarginalDensity β V ξ` and `exactReconstructionDensity β V ξ`. -/
theorem gibbsDensity_eq_marginal_mul_exactReconstruction_ennreal
    {β : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hm_pos : ∀ x, 0 < rcMarginalDensity β V ξ (ξ x)) (x : EuclideanSpace ℝ (Fin d)) :
    ENNReal.ofReal (gibbsDensity β V x) =
      ENNReal.ofReal (rcMarginalDensity β V ξ (ξ x)) *
        ENNReal.ofReal (exactReconstructionDensity β V ξ x (ξ x)) := by
  have h_eq := gibbsDensity_eq_exactReconstructionDensity_mul (β := β) (V := V) (ξ := ξ) (hm_pos x)
  rw [← ENNReal.ofReal_mul (hm_pos x).le, mul_comm, ← h_eq]

/-- Uniqueness of the exact reconstruction factorization (`\label{rem:exactreconstruction}`,
`\label{eq:exactreconstruction5}`): if `μ(y) = μBar0(ξ(y)) * νBar(y | ξ(y))` and `νBar(· | z)`
integrates to `1` on the fiber `rcCoareaMeasure ξ z`, then `μBar0(z)` equals the exact co-area
marginal `∫⁻ y, μ y ∂(rcCoareaMeasure ξ z)` and `νBar(x | ξ(x)) = μ(x) / μBar0(ξ(x))`. -/
theorem eq_marginal_and_ratio_of_exact
    {μ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hξ : Measurable ξ)
    {μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {νBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hν : Measurable (Function.uncurry νBar))
    (hexact : ∀ y, μ y = μBar0 (ξ y) * νBar y (ξ y)) :
    (∀ z, (∫⁻ y, νBar y z ∂(rcCoareaMeasure ξ z) = 1) →
      ∫⁻ y, μ y ∂(rcCoareaMeasure ξ z) = μBar0 z) ∧
    (∀ x, 0 < μBar0 (ξ x) → μBar0 (ξ x) ≠ ⊤ →
      νBar x (ξ x) = μ x / μBar0 (ξ x)) := by
  refine ⟨fun z hfib ↦ ?_, fun x hpos htop ↦ ?_⟩
  · have hae : (fun y ↦ μ y) =ᵐ[rcCoareaMeasure ξ z] fun y ↦ μBar0 z * νBar y z := by
      filter_upwards [ae_rcCoareaMeasure_eq hξ z] with y hy
      rw [hexact y, hy]
    have hνz : Measurable (fun y ↦ νBar y z) :=
      hν.comp (measurable_id.prodMk measurable_const)
    rw [lintegral_congr_ae hae, lintegral_const_mul _ hνz, hfib, mul_one]
  · rw [hexact x, mul_comm, ENNReal.mul_div_cancel_right hpos.ne' htop]

end ExactReconstruction

section MarkovConservation

variable {d n : ℕ}

/-- **Macroscopic kernel detailed balance**: `coarseMHKernel μBar0 q0` is reversible with
respect to `volume.withDensity μBar0`. -/
theorem isReversible_coarseMHKernel
    {μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hμ0 : Measurable μBar0)
    (hμ0_top : ∀ z, μBar0 z ≠ ⊤)
    {q0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hq0 : Measurable (Function.uncurry q0)) (hq0_top : ∀ z z', q0 z z' ≠ ⊤) :
    (coarseMHKernel μBar0 q0).IsReversible (volume.withDensity μBar0) :=
  isReversible_mhKernel volume hμ0 hq0 hμ0_top hq0_top

/-- **Macroscopic kernel stationarity**: `volume.withDensity μBar0` is invariant under
`coarseMHKernel μBar0 q0` whenever `q0 z` integrates to `1` wrt `volume`. -/
theorem invariant_coarseMHKernel
    {μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hμ0 : Measurable μBar0)
    (hμ0_top : ∀ z, μBar0 z ≠ ⊤)
    {q0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hq0 : Measurable (Function.uncurry q0)) (hq0_top : ∀ z z', q0 z z' ≠ ⊤)
    (hq0_prob : ∀ z, ∫⁻ z', q0 z z' = 1) :
    (coarseMHKernel μBar0 q0).Invariant (volume.withDensity μBar0) :=
  invariant_mhKernel volume hμ0 hq0 hμ0_top hq0_top hq0_prob

/-- Upper bound `≤ 1` on the continuous proposal mass `∫⁻ x', q(x' | x) dx'` via the co-area
formula whenever `νBar(· | z)` is a sub-probability density wrt `rcCoareaMeasure ξ z` and
`q0(· | z)` is a sub-probability density wrt `volume`. -/
theorem lintegral_microMacroProposalDensity_le_one
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hξ : IsRegularReactionCoord ξ)
    {μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hμ0 : Measurable μBar0)
    {q0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hq0 : Measurable (Function.uncurry q0))
    {νBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hν : Measurable (Function.uncurry νBar))
    (hν_prob : ∀ z, ∫⁻ x', νBar x' z ∂(rcCoareaMeasure ξ z) ≤ 1)
    (hq0_prob : ∀ z, ∫⁻ z', q0 z z' ≤ 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ x', microMacroProposalDensity ξ μBar0 q0 νBar x x' ≤ 1 := by
  have hq_m : Measurable (microMacroProposalDensity ξ μBar0 q0 νBar x) :=
    (measurable_uncurry_microMacroProposalDensity hξ.1 hμ0 hq0 hν).of_uncurry_left
  rw [lintegral_eq_lintegral_rcCoareaMeasure hξ hq_m]
  have hfiber (z : EuclideanSpace ℝ (Fin n)) :
      ∫⁻ x', microMacroProposalDensity ξ μBar0 q0 νBar x x' ∂(rcCoareaMeasure ξ z) =
        (coarseAcceptProb μBar0 q0 (ξ x) z * q0 (ξ x) z) *
          ∫⁻ x', νBar x' z ∂(rcCoareaMeasure ξ z) := by
    have hae : (fun x' ↦ microMacroProposalDensity ξ μBar0 q0 νBar x x') =ᵐ[rcCoareaMeasure ξ z]
        fun x' ↦ (coarseAcceptProb μBar0 q0 (ξ x) z * q0 (ξ x) z) * νBar x' z := by
      filter_upwards [ae_rcCoareaMeasure_eq hξ.1 z] with x' hx'
      rw [microMacroProposalDensity_apply, hx', mul_comm]
    have hνz : Measurable (fun x' ↦ νBar x' z) :=
      hν.comp (measurable_id.prodMk measurable_const)
    rw [lintegral_congr_ae hae, lintegral_const_mul _ hνz]
  simp_rw [hfiber]
  calc ∫⁻ z, (coarseAcceptProb μBar0 q0 (ξ x) z * q0 (ξ x) z) *
        ∫⁻ x', νBar x' z ∂(rcCoareaMeasure ξ z)
      ≤ ∫⁻ z, (coarseAcceptProb μBar0 q0 (ξ x) z * q0 (ξ x) z) * 1 :=
        lintegral_mono fun z ↦ mul_le_mul_right (hν_prob z) _
    _ ≤ ∫⁻ z, 1 * q0 (ξ x) z := by
        refine lintegral_mono fun z ↦ ?_
        rw [mul_one]
        exact mul_le_mul_left (mhAcceptProb_le_one _ _ _ _) _
    _ = ∫⁻ z, q0 (ξ x) z := by simp
    _ ≤ 1 := hq0_prob (ξ x)

/-- Under the co-area sub-probability bounds on `νBar` and `q0`, `microMacroKernel` is a genuine
`IsMarkovKernel` on `EuclideanSpace ℝ (Fin d)`. -/
theorem isMarkovKernel_microMacroKernel
    {μ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hμ : Measurable μ)
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hξ : IsRegularReactionCoord ξ)
    {μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hμ0 : Measurable μBar0)
    {q0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hq0 : Measurable (Function.uncurry q0)) (hq0_top : ∀ z z', q0 z z' ≠ ⊤)
    {νBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hν : Measurable (Function.uncurry νBar)) (hν_top : ∀ y, νBar y (ξ y) ≠ ⊤)
    (hν_prob : ∀ z, ∫⁻ x', νBar x' z ∂(rcCoareaMeasure ξ z) ≤ 1)
    (hq0_prob : ∀ z, ∫⁻ z', q0 z z' ≤ 1) :
    IsMarkovKernel (microMacroKernel μ ξ μBar0 q0 νBar) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  rw [microMacroKernel_apply' hμ hξ.1 hμ0 hq0 hq0_top hν hν_top x MeasurableSet.univ,
    Measure.restrict_univ, indicator_univ, Pi.one_apply, one_mul]
  have hle : (∫⁻ x', microAcceptProb μ ξ μBar0 νBar x x' *
      microMacroProposalDensity ξ μBar0 q0 νBar x x') ≤ 1 := by
    calc (∫⁻ x', microAcceptProb μ ξ μBar0 νBar x x' *
          microMacroProposalDensity ξ μBar0 q0 νBar x x')
        ≤ ∫⁻ x', 1 * microMacroProposalDensity ξ μBar0 q0 νBar x x' :=
          lintegral_mono fun x' ↦ mul_le_mul_left (microAcceptProb_le_one _ _ _ _ x x') _
      _ = ∫⁻ x', microMacroProposalDensity ξ μBar0 q0 νBar x x' := by simp
      _ ≤ 1 := lintegral_microMacroProposalDensity_le_one hξ hμ0 hq0 hν hν_prob hq0_prob x
  exact add_tsub_cancel_of_le hle

end MarkovConservation

section ConvergenceTheorem

variable {d n : ℕ}

/-- Pointwise flux detailed balance for `microMacroKernel` (`\label{thm:convergence_mM-MCMC}` (i)):
whenever `μ, μBar0, q0` and `y ↦ νBar y (ξ y)` are finite and `μBar0` (on `rcImage ξ`) and
`νBar y (ξ y)` are positive, `μ x * α_F(x, x') * q(x, x') = μ x' * α_F(x', x) * q(x', x)`. -/
theorem flux_balance_microMacroKernel
    {μ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {q0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    {νBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hμ_top : ∀ x, μ x ≠ ⊤)
    (h0_pos : ∀ z ∈ rcImage ξ, 0 < μBar0 z) (h0_top : ∀ z, μBar0 z ≠ ⊤)
    (hq0_top : ∀ z z', q0 z z' ≠ ⊤)
    (hν_pos : ∀ y, 0 < νBar y (ξ y)) (hν_top : ∀ y, νBar y (ξ y) ≠ ⊤)
    (x x' : EuclideanSpace ℝ (Fin d)) :
    μ x * microAcceptProb μ ξ μBar0 νBar x x' *
        microMacroProposalDensity ξ μBar0 q0 νBar x x' =
      μ x' * microAcceptProb μ ξ μBar0 νBar x' x *
        microMacroProposalDensity ξ μBar0 q0 νBar x' x := by
  let a (y : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ := μBar0 (ξ y) * νBar y (ξ y)
  have ha_pos (y : EuclideanSpace ℝ (Fin d)) : a y ≠ 0 :=
    mul_ne_zero (h0_pos (ξ y) ⟨y, rfl⟩).ne' (hν_pos y).ne'
  have ha_top (y : EuclideanSpace ℝ (Fin d)) : a y ≠ ⊤ :=
    ENNReal.mul_ne_top (h0_top (ξ y)) (hν_top y)
  let w (y : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ := μ y / a y
  have hw_top (y : EuclideanSpace ℝ (Fin d)) : w y ≠ ⊤ :=
    ENNReal.div_ne_top (hμ_top y) (ha_pos y)
  have hμ_eq (y : EuclideanSpace ℝ (Fin d)) : μ y = w y * a y := by
    rw [show w y = μ y / a y from rfl,
      ENNReal.div_mul_cancel (ha_pos y) (ha_top y)]
  have htr : w x * targetRatioAcceptProb w x x' = w x' * targetRatioAcceptProb w x' x := by
    rw [mul_targetRatioAcceptProb_eq_min (hw_top x),
      mul_targetRatioAcceptProb_eq_min (hw_top x'), min_comm]
  have hcg : μBar0 (ξ x) * (coarseAcceptProb μBar0 q0 (ξ x) (ξ x') * q0 (ξ x) (ξ x')) =
      μBar0 (ξ x') * (coarseAcceptProb μBar0 q0 (ξ x') (ξ x) * q0 (ξ x') (ξ x)) := by
    have hfb := flux_balance_mhAcceptProb
      (ENNReal.mul_ne_top (h0_top (ξ x)) (hq0_top (ξ x) (ξ x')))
      (ENNReal.mul_ne_top (h0_top (ξ x')) (hq0_top (ξ x') (ξ x)))
    simpa [coarseAcceptProb_apply, mul_assoc, mul_left_comm, mul_comm] using hfb
  calc μ x * microAcceptProb μ ξ μBar0 νBar x x' *
        microMacroProposalDensity ξ μBar0 q0 νBar x x'
      = (w x * (μBar0 (ξ x) * νBar x (ξ x))) * targetRatioAcceptProb w x x' *
          (νBar x' (ξ x') * (coarseAcceptProb μBar0 q0 (ξ x) (ξ x') * q0 (ξ x) (ξ x'))) := by
          rw [hμ_eq x]; rfl
    _ = (w x * targetRatioAcceptProb w x x') * νBar x (ξ x) * νBar x' (ξ x') *
          (μBar0 (ξ x) * (coarseAcceptProb μBar0 q0 (ξ x) (ξ x') * q0 (ξ x) (ξ x'))) := by
          ac_rfl
    _ = (w x' * targetRatioAcceptProb w x' x) * νBar x (ξ x) * νBar x' (ξ x') *
          (μBar0 (ξ x') * (coarseAcceptProb μBar0 q0 (ξ x') (ξ x) * q0 (ξ x') (ξ x))) := by
          rw [htr, hcg]
    _ = (w x' * (μBar0 (ξ x') * νBar x' (ξ x'))) * targetRatioAcceptProb w x' x *
          (νBar x (ξ x) * (coarseAcceptProb μBar0 q0 (ξ x') (ξ x) * q0 (ξ x') (ξ x))) := by
          ac_rfl
    _ = μ x' * microAcceptProb μ ξ μBar0 νBar x' x *
          microMacroProposalDensity ξ μBar0 q0 νBar x' x := by
          rw [← hμ_eq x']; rfl

/-- **Theorem 1 (i) (`\label{thm:convergence_mM-MCMC}`)**: detailed balance (reversibility) of
`microMacroKernel` with respect to the unnormalized target measure `volume.withDensity μ`. -/
theorem isReversible_microMacroKernel
    {μ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hμ : Measurable μ) (hμ_top : ∀ x, μ x ≠ ⊤)
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hξ : Measurable ξ)
    {μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hμ0 : Measurable μBar0)
    (h0_pos : ∀ z ∈ rcImage ξ, 0 < μBar0 z) (h0_top : ∀ z, μBar0 z ≠ ⊤)
    {q0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hq0 : Measurable (Function.uncurry q0)) (hq0_top : ∀ z z', q0 z z' ≠ ⊤)
    {νBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hν : Measurable (Function.uncurry νBar))
    (hν_pos : ∀ y, 0 < νBar y (ξ y)) (hν_top : ∀ y, νBar y (ξ y) ≠ ⊤) :
    (microMacroKernel μ ξ μBar0 q0 νBar).IsReversible (volume.withDensity μ) := by
  have hq_m := measurable_uncurry_microMacroProposalDensity hξ hμ0 hq0 hν
  have hα_m := measurable_uncurry_microAcceptProb hμ hξ hμ0 hν
  let q := microMacroProposalDensity ξ μBar0 q0 νBar
  let α := microAcceptProb μ ξ μBar0 νBar
  intro A B hA hB
  simp_rw [microMacroKernel_apply' hμ hξ hμ0 hq0 hq0_top hν hν_top _ hB,
    microMacroKernel_apply' hμ hξ hμ0 hq0 hq0_top hν hν_top _ hA]
  have hf_m (S : Set (EuclideanSpace ℝ (Fin d))) :
      Measurable (fun x ↦ ∫⁻ x' in S, α x x' * q x x') :=
    (hα_m.mul hq_m).lintegral_prod_right' (ν := volume.restrict S)
  rw [lintegral_add_left (hf_m B), lintegral_add_left (hf_m A)]
  congr 1
  · rw [setLIntegral_withDensity_eq_setLIntegral_mul volume hμ (hf_m B) hA,
      setLIntegral_withDensity_eq_setLIntegral_mul volume hμ (hf_m A) hB]
    simp only [Pi.mul_apply]
    have hpull (S T : Set (EuclideanSpace ℝ (Fin d))) :
        (∫⁻ x in S, μ x * ∫⁻ x' in T, α x x' * q x x') =
          ∫⁻ x in S, ∫⁻ x' in T, μ x * α x x' * q x x' :=
      lintegral_congr fun x ↦ by
        have hm1 : Measurable (fun x' ↦ α x x' * q x x') :=
          hα_m.of_uncurry_left.mul hq_m.of_uncurry_left
        rw [← lintegral_const_mul (μ x) hm1]
        exact lintegral_congr fun x' ↦ (mul_assoc _ _ _).symm
    rw [hpull A B, hpull B A]
    have hswap : (∫⁻ x in A, ∫⁻ x' in B, μ x * α x x' * q x x') =
        ∫⁻ x in A, ∫⁻ x' in B, μ x' * α x' x * q x' x :=
      lintegral_congr fun x ↦ lintegral_congr fun x' ↦
        flux_balance_microMacroKernel hμ_top h0_pos h0_top hq0_top hν_pos hν_top x x'
    rw [hswap]
    exact lintegral_lintegral_swap
      ((((hμ.comp measurable_snd).mul (hα_m.comp measurable_swap)).mul
        (hq_m.comp measurable_swap)).aemeasurable)
  · have hind (S : Set (EuclideanSpace ℝ (Fin d))) :
        (fun x ↦ S.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) x *
          (1 - ∫⁻ y, α x y * q x y)) =
          S.indicator (fun x ↦ 1 - ∫⁻ y, α x y * q x y) := by
      ext x; by_cases hx : x ∈ S <;> simp [hx]
    rw [hind B, hind A, lintegral_indicator hB, lintegral_indicator hA,
      Measure.restrict_restrict hB, Measure.restrict_restrict hA, inter_comm]

/-- Detailed balance of `microMacroKernel` with respect to `normalizedDensityMeasure volume μ`. -/
theorem isReversible_microMacroKernel_normalizedDensityMeasure
    {μ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hμ : Measurable μ) (hμ_top : ∀ x, μ x ≠ ⊤)
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hξ : Measurable ξ)
    {μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hμ0 : Measurable μBar0)
    (h0_pos : ∀ z ∈ rcImage ξ, 0 < μBar0 z) (h0_top : ∀ z, μBar0 z ≠ ⊤)
    {q0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hq0 : Measurable (Function.uncurry q0)) (hq0_top : ∀ z z', q0 z z' ≠ ⊤)
    {νBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hν : Measurable (Function.uncurry νBar))
    (hν_pos : ∀ y, 0 < νBar y (ξ y)) (hν_top : ∀ y, νBar y (ξ y) ≠ ⊤) :
    (microMacroKernel μ ξ μBar0 q0 νBar).IsReversible (normalizedDensityMeasure volume μ) :=
  isReversible_smul_measure
    (isReversible_microMacroKernel hμ hμ_top hξ hμ0 h0_pos h0_top hq0 hq0_top hν hν_pos hν_top) _

/-- **Theorem 1 (ii) (`\label{thm:convergence_mM-MCMC}`)**: stationarity of the target Gibbs
measure `normalizedDensityMeasure volume μ` under `microMacroKernel`. -/
theorem invariant_microMacroKernel
    {μ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hμ : Measurable μ) (hμ_top : ∀ x, μ x ≠ ⊤)
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hξ : IsRegularReactionCoord ξ)
    {μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hμ0 : Measurable μBar0)
    (h0_pos : ∀ z ∈ rcImage ξ, 0 < μBar0 z) (h0_top : ∀ z, μBar0 z ≠ ⊤)
    {q0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hq0 : Measurable (Function.uncurry q0)) (hq0_top : ∀ z z', q0 z z' ≠ ⊤)
    {νBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hν : Measurable (Function.uncurry νBar))
    (hν_pos : ∀ y, 0 < νBar y (ξ y)) (hν_top : ∀ y, νBar y (ξ y) ≠ ⊤)
    (hν_prob : ∀ z, ∫⁻ x', νBar x' z ∂(rcCoareaMeasure ξ z) ≤ 1)
    (hq0_prob : ∀ z, ∫⁻ z', q0 z z' ≤ 1) :
    (microMacroKernel μ ξ μBar0 q0 νBar).Invariant (normalizedDensityMeasure volume μ) := by
  have : IsMarkovKernel (microMacroKernel μ ξ μBar0 q0 νBar) :=
    isMarkovKernel_microMacroKernel hμ hξ hμ0 hq0 hq0_top hν hν_top hν_prob hq0_prob
  exact (isReversible_microMacroKernel_normalizedDensityMeasure hμ hμ_top hξ.1 hμ0 h0_pos h0_top
    hq0 hq0_top hν hν_pos hν_top).invariant

private lemma microMacro_integrand_pos
    {μ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hμ_pos : ∀ x, 0 < μ x) (hμ_top : ∀ x, μ x ≠ ⊤)
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (h0_pos : ∀ z ∈ rcImage ξ, 0 < μBar0 z) (h0_top : ∀ z, μBar0 z ≠ ⊤)
    {q0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hq0_pos : ∀ z ∈ rcImage ξ, ∀ z' ∈ rcImage ξ, 0 < q0 z z') (hq0_top : ∀ z z', q0 z z' ≠ ⊤)
    {νBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hν_pos : ∀ y, 0 < νBar y (ξ y)) (hν_top : ∀ y, νBar y (ξ y) ≠ ⊤)
    (x x' : EuclideanSpace ℝ (Fin d)) :
    0 < microAcceptProb μ ξ μBar0 νBar x x' *
      microMacroProposalDensity ξ μBar0 q0 νBar x x' := by
  have hx_mem : ξ x ∈ rcImage ξ := ⟨x, rfl⟩
  have hx'_mem : ξ x' ∈ rcImage ξ := ⟨x', rfl⟩
  have hα_pos : 0 < microAcceptProb μ ξ μBar0 νBar x x' := by
    rw [microAcceptProb_eq_min_ratio (hμ_pos x).ne' (hμ_top x)
      (h0_pos (ξ x) hx_mem) (h0_top (ξ x)) (h0_pos (ξ x') hx'_mem) (h0_top (ξ x'))
      (hν_pos x) (hν_top x) (hν_pos x') (hν_top x')]
    refine lt_min zero_lt_one (pos_iff_ne_zero.mpr (ENNReal.div_ne_zero.mpr ⟨?_, ?_⟩))
    · exact mul_ne_zero (hμ_pos x').ne' (mul_ne_zero (h0_pos (ξ x) hx_mem).ne'
        (hν_pos x).ne')
    · exact ENNReal.mul_ne_top (hμ_top x) (ENNReal.mul_ne_top (h0_top (ξ x')) (hν_top x'))
  have hq_pos : 0 < microMacroProposalDensity ξ μBar0 q0 νBar x x' := by
    rw [microMacroProposalDensity_apply]
    have hcg : 0 < coarseAcceptProb μBar0 q0 (ξ x) (ξ x') := by
      rw [coarseAcceptProb_apply, mhAcceptProb_of_mul_ne_zero
        (mul_ne_zero (h0_pos (ξ x) hx_mem).ne' (hq0_pos (ξ x) hx_mem (ξ x') hx'_mem).ne')]
      refine lt_min zero_lt_one (pos_iff_ne_zero.mpr (ENNReal.div_ne_zero.mpr ⟨?_, ?_⟩))
      · exact mul_ne_zero (h0_pos (ξ x') hx'_mem).ne'
          (hq0_pos (ξ x') hx'_mem (ξ x) hx_mem).ne'
      · exact ENNReal.mul_ne_top (h0_top (ξ x)) (hq0_top (ξ x) (ξ x'))
    exact ENNReal.mul_pos (hν_pos x').ne'
      (ENNReal.mul_pos hcg.ne' (hq0_pos (ξ x) hx_mem (ξ x') hx'_mem).ne').ne'
  exact ENNReal.mul_pos hα_pos.ne' hq_pos.ne'

private lemma microMacroKernel_pos_of_volume_pos
    {μ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hμ : Measurable μ)
    (hμ_pos : ∀ x, 0 < μ x) (hμ_top : ∀ x, μ x ≠ ⊤)
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hξ : Measurable ξ)
    {μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hμ0 : Measurable μBar0)
    (h0_pos : ∀ z ∈ rcImage ξ, 0 < μBar0 z) (h0_top : ∀ z, μBar0 z ≠ ⊤)
    {q0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hq0 : Measurable (Function.uncurry q0))
    (hq0_pos : ∀ z ∈ rcImage ξ, ∀ z' ∈ rcImage ξ, 0 < q0 z z')
    (hq0_top : ∀ z z', q0 z z' ≠ ⊤)
    {νBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hν : Measurable (Function.uncurry νBar))
    (hν_pos : ∀ y, 0 < νBar y (ξ y)) (hν_top : ∀ y, νBar y (ξ y) ≠ ⊤)
    (x : EuclideanSpace ℝ (Fin d)) {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : MeasurableSet A) (hvolA : 0 < volume A) :
    0 < microMacroKernel μ ξ μBar0 q0 νBar x A := by
  rw [microMacroKernel_apply' hμ hξ hμ0 hq0 hq0_top hν hν_top x hA]
  have hα_m := measurable_uncurry_microAcceptProb hμ hξ hμ0 hν
  have hq_m := measurable_uncurry_microMacroProposalDensity hξ hμ0 hq0 hν
  have hm : Measurable (fun x' ↦ microAcceptProb μ ξ μBar0 νBar x x' *
      microMacroProposalDensity ξ μBar0 q0 νBar x x') :=
    hα_m.of_uncurry_left.mul hq_m.of_uncurry_left
  have hsupp : Function.support (fun x' ↦ microAcceptProb μ ξ μBar0 νBar x x' *
      microMacroProposalDensity ξ μBar0 q0 νBar x x') = Set.univ := by
    ext x'
    simp only [Function.mem_support, ne_eq, mem_univ, iff_true]
    exact (microMacro_integrand_pos hμ_pos hμ_top h0_pos h0_top hq0_pos hq0_top hν_pos hν_top
      x x').ne'
  have hset_pos : 0 < ∫⁻ x' in A, microAcceptProb μ ξ μBar0 νBar x x' *
      microMacroProposalDensity ξ μBar0 q0 νBar x x' := by
    rw [setLIntegral_pos_iff hm, hsupp, univ_inter]
    exact hvolA
  exact hset_pos.trans_le le_self_add

/-- **Theorem 1 (iii) (`\label{thm:convergence_mM-MCMC}`)**: `(normalizedDensityMeasure volume μ)`-
irreducibility of `microMacroKernel` whenever `μ` and `y ↦ νBar y (ξ y)` are strictly positive and
finite and `μBar0, q0` are strictly positive on `H = rcImage ξ` and finite everywhere. -/
theorem isIrreducible_microMacroKernel
    {μ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hμ : Measurable μ)
    (hμ_pos : ∀ x, 0 < μ x) (hμ_top : ∀ x, μ x ≠ ⊤)
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hξ : Measurable ξ)
    {μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hμ0 : Measurable μBar0)
    (h0_pos : ∀ z ∈ rcImage ξ, 0 < μBar0 z) (h0_top : ∀ z, μBar0 z ≠ ⊤)
    {q0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hq0 : Measurable (Function.uncurry q0))
    (hq0_pos : ∀ z ∈ rcImage ξ, ∀ z' ∈ rcImage ξ, 0 < q0 z z') (hq0_top : ∀ z z', q0 z z' ≠ ⊤)
    {νBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hν : Measurable (Function.uncurry νBar))
    (hν_pos : ∀ y, 0 < νBar y (ξ y)) (hν_top : ∀ y, νBar y (ξ y) ≠ ⊤) :
    Kernel.IsIrreducible (normalizedDensityMeasure volume μ)
      (microMacroKernel μ ξ μBar0 q0 νBar) := by
  refine ⟨fun A hA hπA x₀ ↦ ⟨1, ?_⟩⟩
  rw [pow_one]
  have hvolA : 0 < volume A := by
    by_contra h0
    have hvol0 : volume A = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    rw [normalizedDensityMeasure_apply _ _ hA, setLIntegral_measure_zero A μ hvol0,
      mul_zero] at hπA
    exact lt_irrefl 0 hπA
  exact microMacroKernel_pos_of_volume_pos hμ hμ_pos hμ_top hξ hμ0 h0_pos h0_top hq0 hq0_pos
    hq0_top hν hν_pos hν_top x₀ hA hvolA

/-- **Theorem 1 (iv) (general-state-space aperiodicity without requiring diagonal atoms)**:
whenever the lifted acceptance density `α_F(x, x') q(x, x')` is everywhere strictly positive
with respect to Lebesgue measure `volume`, `microMacroKernel` cannot admit any nontrivial cyclic
partition (`IsAperiodicGeneral`). Note this proves genuine aperiodicity directly from positivity
of the 1-step transition density on `ℝ^d`, even in cases where `K(x, {x}) = 0` for all `x`! -/
theorem isAperiodicGeneral_microMacroKernel
    {μ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hμ : Measurable μ)
    (hμ_pos : ∀ x, 0 < μ x) (hμ_top : ∀ x, μ x ≠ ⊤)
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hξ : IsRegularReactionCoord ξ)
    {μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hμ0 : Measurable μBar0)
    (h0_pos : ∀ z ∈ rcImage ξ, 0 < μBar0 z) (h0_top : ∀ z, μBar0 z ≠ ⊤)
    {q0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hq0 : Measurable (Function.uncurry q0))
    (hq0_pos : ∀ z ∈ rcImage ξ, ∀ z' ∈ rcImage ξ, 0 < q0 z z') (hq0_top : ∀ z z', q0 z z' ≠ ⊤)
    {νBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hν : Measurable (Function.uncurry νBar))
    (hν_pos : ∀ y, 0 < νBar y (ξ y)) (hν_top : ∀ y, νBar y (ξ y) ≠ ⊤)
    (hν_prob : ∀ z, ∫⁻ x', νBar x' z ∂(rcCoareaMeasure ξ z) ≤ 1)
    (hq0_prob : ∀ z, ∫⁻ z', q0 z z' ≤ 1) :
    (microMacroKernel μ ξ μBar0 q0 νBar).IsAperiodicGeneral := by
  have : IsMarkovKernel (microMacroKernel μ ξ μBar0 q0 νBar) :=
    isMarkovKernel_microMacroKernel hμ hξ hμ0 hq0 hq0_top hν hν_top hν_prob hq0_prob
  rintro ⟨m, hm, S, hS_meas, hS_ne, hdisj, hstep⟩
  let i₀ : Fin m := ⟨0, by omega⟩
  obtain ⟨x₀, hx₀⟩ := hS_ne i₀
  let i₁ : Fin m := ⟨(i₀.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
  have hdisj_i₀ : Disjoint (S i₀) (S i₁) := hdisj (by
    intro heq
    have hv : (0 + 1) % m = 0 := congrArg Fin.val heq.symm
    rw [Nat.mod_eq_of_lt (by omega)] at hv
    omega)
  have hvol_pos : ∀ i : Fin m, 0 < volume (S i) := by
    intro j
    let i_prev : Fin m := ⟨(j.1 + (m - 1)) % m, Nat.mod_lt _ (by omega)⟩
    have hj_succ : (⟨(i_prev.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = j := by
      ext
      dsimp only [i_prev]
      rw [Nat.mod_add_mod, show j.1 + (m - 1) + 1 = j.1 + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt j.2]
    have hne : i_prev ≠ j := by
      intro heq
      have h1 : (j.1 + (m - 1)) % m = j.1 := congrArg Fin.val heq
      by_cases hlt : j.1 + (m - 1) < m
      · rw [Nat.mod_eq_of_lt hlt] at h1; omega
      · have hmod : (j.1 + (m - 1)) % m = j.1 + (m - 1) - m := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod] at h1; omega
    obtain ⟨y, hy⟩ := hS_ne i_prev
    have hy_not : y ∉ S j := Set.disjoint_left.mp (hdisj hne) hy
    have hstep_j := hj_succ ▸ hstep i_prev y hy
    by_contra h0
    have hvol0 : volume (S j) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    rw [microMacroKernel_apply' hμ hξ.1 hμ0 hq0 hq0_top hν hν_top y (hS_meas j),
      setLIntegral_measure_zero (S j) _ hvol0,
      indicator_of_notMem hy_not, zero_mul, add_zero] at hstep_j
    exact zero_ne_one hstep_j
  have hpos_i0 : 0 < microMacroKernel μ ξ μBar0 q0 νBar x₀ (S i₀) :=
    microMacroKernel_pos_of_volume_pos hμ hμ_pos hμ_top hξ.1 hμ0 h0_pos h0_top hq0 hq0_pos
      hq0_top hν hν_pos hν_top x₀ (hS_meas i₀) (hvol_pos i₀)
  have hzero_i0 : microMacroKernel μ ξ μBar0 q0 νBar x₀ (S i₀) = 0 :=
    measure_mono_null (fun _ hz ↦ Set.disjoint_left.mp hdisj_i₀ hz)
      ((prob_compl_eq_zero_iff (hS_meas i₁)).mpr (hstep i₀ x₀ hx₀))
  exact hpos_i0.ne' hzero_i0

/-- **Diagonal atom criterion (repaired version of `\label{thm:convergence_mM-MCMC}` (iv))**:
whenever the lifted accepted transition integral `∫ y, α_F(x, y) q(x, y) dy < 1` for some
`x ∈ ℝ^d` (equivalently `0 < K_mM(x, {x})`), that state has a positive holding probability. -/
theorem microMacroKernel_singleton_pos_of_lintegral_lt_one
    {μ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hμ : Measurable μ)
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hξ : Measurable ξ)
    {μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hμ0 : Measurable μBar0)
    {q0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hq0 : Measurable (Function.uncurry q0)) (hq0_top : ∀ z z', q0 z z' ≠ ⊤)
    {νBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hν : Measurable (Function.uncurry νBar)) (hν_top : ∀ y, νBar y (ξ y) ≠ ⊤)
    {x : EuclideanSpace ℝ (Fin d)}
    (hlt : (∫⁻ y, microAcceptProb μ ξ μBar0 νBar x y *
      microMacroProposalDensity ξ μBar0 q0 νBar x y) < 1) :
    0 < microMacroKernel μ ξ μBar0 q0 νBar x {x} := by
  rw [microMacroKernel_apply' hμ hξ hμ0 hq0 hq0_top hν hν_top x (measurableSet_singleton x),
    indicator_of_mem (mem_singleton x), Pi.one_apply, one_mul]
  exact lt_of_lt_of_le (tsub_pos_of_lt hlt) le_add_self

/-- **Diagonal atom characterization**: at any `x ∈ ℝ^d` (`d > 0`), `0 < K_mM(x, {x})` iff the
total accepted outgoing mass `∫ α_F(x, y) q(x, y) dy` is strictly less than `1`. -/
theorem microMacroKernel_singleton_pos_iff (hd : 0 < d)
    {μ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hμ : Measurable μ)
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hξ : Measurable ξ)
    {μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hμ0 : Measurable μBar0)
    {q0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hq0 : Measurable (Function.uncurry q0)) (hq0_top : ∀ z z', q0 z z' ≠ ⊤)
    {νBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hν : Measurable (Function.uncurry νBar)) (hν_top : ∀ y, νBar y (ξ y) ≠ ⊤)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 < microMacroKernel μ ξ μBar0 q0 νBar x {x} ↔
      (∫⁻ y, microAcceptProb μ ξ μBar0 νBar x y *
        microMacroProposalDensity ξ μBar0 q0 νBar x y) < 1 := by
  have hsing : (volume : Measure (EuclideanSpace ℝ (Fin d))) {x} = 0 := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    have : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
    exact @measure_singleton _ _ (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (Measure.IsAddHaarMeasure.nullSingletonClass volume) x
  rw [microMacroKernel_apply' hμ hξ hμ0 hq0 hq0_top hν hν_top x (measurableSet_singleton x),
    setLIntegral_measure_zero {x} _ hsing, zero_add,
    indicator_of_mem (mem_singleton x), Pi.one_apply, one_mul, tsub_pos_iff_lt]

/-- Small-set Doeblin minorization for `microMacroKernel` whenever `μ, μBar0, q0, νBar` are
uniformly bounded away from `0` and `∞` on compact balls with `∫ νBar(· | z) ≤ 1` and
`∫ q0(z, ·) ≤ 1`. -/
theorem exists_smallBall_doeblinMinorized_microMacroKernel
    {μ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hμ : Measurable μ)
    (hμ_top : ∀ x, μ x ≠ ⊤) (hμ_int_top : ∫⁻ x, μ x ≠ ⊤)
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hξ : IsRegularReactionCoord ξ)
    {μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hμ0 : Measurable μBar0)
    (h0_pos : ∀ z ∈ rcImage ξ, 0 < μBar0 z) (h0_top : ∀ z, μBar0 z ≠ ⊤)
    {q0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hq0 : Measurable (Function.uncurry q0)) (hq0_top : ∀ z z', q0 z z' ≠ ⊤)
    {νBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hν : Measurable (Function.uncurry νBar))
    (hν_pos : ∀ y, 0 < νBar y (ξ y)) (hν_top : ∀ y, νBar y (ξ y) ≠ ⊤)
    (hν_prob : ∀ z, ∫⁻ x', νBar x' z ∂(rcCoareaMeasure ξ z) ≤ 1)
    (hq0_prob : ∀ z, ∫⁻ z', q0 z z' ≤ 1)
    (hμ_cpt : ∀ ⦃K : Set (EuclideanSpace ℝ (Fin d))⦄, IsCompact K → K.Nonempty →
      ∃ m > (0 : ℝ), ∃ M > (0 : ℝ), ∀ x ∈ K, ENNReal.ofReal m ≤ μ x ∧ μ x ≤ ENNReal.ofReal M)
    (h0_cpt : ∀ ⦃K : Set (EuclideanSpace ℝ (Fin d))⦄, IsCompact K → K.Nonempty →
      ∃ m > (0 : ℝ), ∃ M > (0 : ℝ), ∀ x ∈ K,
        ENNReal.ofReal m ≤ μBar0 (ξ x) ∧ μBar0 (ξ x) ≤ ENNReal.ofReal M)
    (hν_cpt : ∀ ⦃K : Set (EuclideanSpace ℝ (Fin d))⦄, IsCompact K → K.Nonempty →
      ∃ m > (0 : ℝ), ∃ M > (0 : ℝ), ∀ x ∈ K,
        ENNReal.ofReal m ≤ νBar x (ξ x) ∧ νBar x (ξ x) ≤ ENNReal.ofReal M)
    (hq0_cpt : ∀ ⦃K : Set (EuclideanSpace ℝ (Fin d))⦄, IsCompact K → K.Nonempty →
      ∃ ε > (0 : ℝ), ∀ x ∈ K, ∀ y ∈ K, ENNReal.ofReal ε ≤ q0 (ξ x) (ξ y)) :
    ∃ (δ_min : ℝ) (ν_C : Measure (EuclideanSpace ℝ (Fin d))),
      let C := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1
      MeasurableSet C ∧ 0 < δ_min ∧ δ_min ≤ 1 ∧
        0 < normalizedDensityMeasure volume μ C ∧ 0 < ν_C C ∧
        IsSmallSetDoeblinMinorized (microMacroKernel μ ξ μBar0 q0 νBar) C δ_min ν_C := by
  let C : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 1
  have hC_m : MeasurableSet C := Metric.isClosed_closedBall.measurableSet
  have hC_cpt : IsCompact C := isCompact_closedBall 0 1
  have hC_ne : C.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hvolC_pos : 0 < volume C :=
    (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)).trans_le
      (measure_mono Metric.ball_subset_closedBall)
  have hvolC_lt : volume C < ⊤ := hC_cpt.measure_lt_top
  obtain ⟨mμ, hmμ, Mμ, hMμ, hbdμ⟩ := hμ_cpt hC_cpt hC_ne
  obtain ⟨m0, hm0, M0, hM0, hbd0⟩ := h0_cpt hC_cpt hC_ne
  obtain ⟨mν, hmν, Mν, hMν, hbdν⟩ := hν_cpt hC_cpt hC_ne
  obtain ⟨εq, hεq, hbdq⟩ := hq0_cpt hC_cpt hC_ne
  have hcg_lb : ∀ x ∈ C, ∀ y ∈ C,
      ENNReal.ofReal ((m0 * εq) / M0) ≤
        coarseAcceptProb μBar0 q0 (ξ x) (ξ y) * q0 (ξ x) (ξ y) := by
    intro x hx y hy
    have hflux_fwd_top : μBar0 (ξ x) * q0 (ξ x) (ξ y) ≠ ⊤ :=
      ENNReal.mul_ne_top (h0_top (ξ x)) (hq0_top (ξ x) (ξ y))
    have hmul := mul_mhAcceptProb_eq_min hflux_fwd_top
    rw [coarseAcceptProb_apply]
    have hm0_le : ENNReal.ofReal (m0 * εq) ≤
        min (μBar0 (ξ x) * q0 (ξ x) (ξ y)) (μBar0 (ξ y) * q0 (ξ y) (ξ x)) := by
      rw [le_min_iff, ENNReal.ofReal_mul hm0.le]
      exact ⟨mul_le_mul' (hbd0 x hx).1 (hbdq x hx y hy),
        mul_le_mul' (hbd0 y hy).1 (hbdq y hy x hx)⟩
    have hmin_eq : μBar0 (ξ x) * (mhAcceptProb μBar0 q0 (ξ x) (ξ y) * q0 (ξ x) (ξ y)) =
        min (μBar0 (ξ x) * q0 (ξ x) (ξ y)) (μBar0 (ξ y) * q0 (ξ y) (ξ x)) := by
      calc μBar0 (ξ x) * (mhAcceptProb μBar0 q0 (ξ x) (ξ y) * q0 (ξ x) (ξ y))
          = μBar0 (ξ x) * q0 (ξ x) (ξ y) * mhAcceptProb μBar0 q0 (ξ x) (ξ y) := by ac_rfl
        _ = min (μBar0 (ξ x) * q0 (ξ x) (ξ y)) (μBar0 (ξ y) * q0 (ξ y) (ξ x)) := hmul
    calc ENNReal.ofReal ((m0 * εq) / M0)
        = ENNReal.ofReal (m0 * εq) / ENNReal.ofReal M0 :=
          ENNReal.ofReal_div_of_pos hM0
      _ ≤ min (μBar0 (ξ x) * q0 (ξ x) (ξ y)) (μBar0 (ξ y) * q0 (ξ y) (ξ x)) / μBar0 (ξ x) :=
          ENNReal.div_le_div hm0_le (hbd0 x hx).2
      _ = mhAcceptProb μBar0 q0 (ξ x) (ξ y) * q0 (ξ x) (ξ y) := by
          rw [← hmin_eq, mul_comm (μBar0 (ξ x)) _,
            ENNReal.mul_div_cancel_right (h0_pos (ξ x) ⟨x, rfl⟩).ne' (h0_top (ξ x))]
  have hα_lb : ∀ x ∈ C, ∀ y ∈ C,
      ENNReal.ofReal (min 1 ((mμ * (m0 * mν)) / (Mμ * (M0 * Mν)))) ≤
        microAcceptProb μ ξ μBar0 νBar x y := by
    intro x hx y hy
    have hμx_pos : μ x ≠ 0 := (ENNReal.ofReal_pos.mpr hmμ |>.trans_le (hbdμ x hx).1).ne'
    rw [microAcceptProb_eq_min_ratio hμx_pos (hμ_top x)
      (h0_pos (ξ x) ⟨x, rfl⟩) (h0_top (ξ x)) (h0_pos (ξ y) ⟨y, rfl⟩) (h0_top (ξ y))
      (hν_pos x) (hν_top x) (hν_pos y) (hν_top y),
      ENNReal.ofReal_min, ENNReal.ofReal_one, le_min_iff]
    refine ⟨min_le_left _ _, min_le_of_right_le ?_⟩
    rw [ENNReal.ofReal_div_of_pos (mul_pos hMμ (mul_pos hM0 hMν)),
      ENNReal.ofReal_mul hmμ.le, ENNReal.ofReal_mul hm0.le,
      ENNReal.ofReal_mul hMμ.le, ENNReal.ofReal_mul hM0.le]
    exact ENNReal.div_le_div
      (mul_le_mul' (hbdμ y hy).1 (mul_le_mul' (hbd0 x hx).1 (hbdν x hx).1))
      (mul_le_mul' (hbdμ x hx).2 (mul_le_mul' (hbd0 y hy).2 (hbdν y hy).2))
  let c₀ : ℝ := min 1 ((mμ * (m0 * mν)) / (Mμ * (M0 * Mν))) * (mν * ((m0 * εq) / M0))
  have hc₀_pos : 0 < c₀ :=
    mul_pos (lt_min zero_lt_one (div_pos (mul_pos hmμ (mul_pos hm0 hmν))
      (mul_pos hMμ (mul_pos hM0 hMν)))) (mul_pos hmν (div_pos (mul_pos hm0 hεq) hM0))
  let ν_C : Measure (EuclideanSpace ℝ (Fin d)) := (volume C)⁻¹ • volume.restrict C
  have hν_probC : IsProbabilityMeasure ν_C := ⟨by
    rw [smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter, smul_eq_mul,
      ENNReal.inv_mul_cancel hvolC_pos.ne' hvolC_lt.ne]⟩
  have hνC_one : ν_C C = 1 := by
    rw [smul_apply, Measure.restrict_apply hC_m, inter_self, smul_eq_mul,
      ENNReal.inv_mul_cancel hvolC_pos.ne' hvolC_lt.ne]
  let δ_min : ℝ := c₀ * volume.real C
  have hδ_min_pos : 0 < δ_min :=
    mul_pos hc₀_pos (ENNReal.toReal_pos hvolC_pos.ne' hvolC_lt.ne)
  have : IsMarkovKernel (microMacroKernel μ ξ μBar0 q0 νBar) :=
    isMarkovKernel_microMacroKernel hμ hξ hμ0 hq0 hq0_top hν hν_top hν_prob hq0_prob
  have hmin : IsSmallSetDoeblinMinorized (microMacroKernel μ ξ μBar0 q0 νBar) C δ_min ν_C := by
    refine isSmallSetDoeblinMinorized_iff.mpr ⟨hδ_min_pos.le, hν_probC, fun x hx B hB ↦ ?_⟩
    have hstep : ENNReal.ofReal c₀ * volume (B ∩ C) ≤
        microMacroKernel μ ξ μBar0 q0 νBar x B := by
      calc ENNReal.ofReal c₀ * volume (B ∩ C)
          = ∫⁻ _ in B ∩ C, ENNReal.ofReal c₀ := (setLIntegral_const (B ∩ C) _).symm
        _ ≤ ∫⁻ y in B ∩ C,
            microAcceptProb μ ξ μBar0 νBar x y *
              microMacroProposalDensity ξ μBar0 q0 νBar x y := by
            refine setLIntegral_mono' (hB.inter hC_m) fun y hy ↦ ?_
            have hq_lb : ENNReal.ofReal (mν * ((m0 * εq) / M0)) ≤
                microMacroProposalDensity ξ μBar0 q0 νBar x y := by
              rw [microMacroProposalDensity_apply, ENNReal.ofReal_mul hmν.le]
              exact mul_le_mul' (hbdν y hy.2).1 (hcg_lb x hx y hy.2)
            rw [show c₀ = min 1 ((mμ * (m0 * mν)) / (Mμ * (M0 * Mν))) *
                (mν * ((m0 * εq) / M0)) from rfl,
              ENNReal.ofReal_mul (le_min zero_le_one (by positivity))]
            exact mul_le_mul' (hα_lb x hx y hy.2) hq_lb
        _ ≤ ∫⁻ y in B,
            microAcceptProb μ ξ μBar0 νBar x y *
              microMacroProposalDensity ξ μBar0 q0 νBar x y :=
            lintegral_mono_set inter_subset_left
        _ ≤ microMacroKernel μ ξ μBar0 q0 νBar x B := by
            rw [microMacroKernel_apply' hμ hξ.1 hμ0 hq0 hq0_top hν hν_top x hB]
            exact le_self_add
    calc ENNReal.ofReal δ_min * ν_C B
        = ENNReal.ofReal c₀ * volume C * ((volume C)⁻¹ * volume (B ∩ C)) := by
          rw [ENNReal.ofReal_mul hc₀_pos.le, measureReal_def,
            ENNReal.ofReal_toReal hvolC_lt.ne, smul_apply, Measure.restrict_apply hB, smul_eq_mul]
      _ = ENNReal.ofReal c₀ * volume (B ∩ C) := by
          rw [mul_assoc, ← mul_assoc (volume C),
            ENNReal.mul_inv_cancel hvolC_pos.ne' hvolC_lt.ne, one_mul]
      _ ≤ microMacroKernel μ ξ μBar0 q0 νBar x B := hstep
  have hπC_pos : 0 < normalizedDensityMeasure volume μ C := by
    rw [normalizedDensityMeasure_apply _ _ hC_m]
    refine ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr hμ_int_top) (ne_of_gt <|
      (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hmμ).ne' hvolC_pos.ne').trans_le ?_)
    rw [← setLIntegral_const C]
    exact setLIntegral_mono' hC_m fun x hx ↦ (hbdμ x hx).1
  exact ⟨δ_min, ν_C, hC_m, hδ_min_pos, hmin.eps_le_one hC_ne, hπC_pos, hνC_one ▸ zero_lt_one, hmin⟩

private lemma microMacro_target_lintegral_pos
    {μ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hμ_cpt : ∀ ⦃K : Set (EuclideanSpace ℝ (Fin d))⦄, IsCompact K → K.Nonempty →
      ∃ m > (0 : ℝ), ∃ M > (0 : ℝ), ∀ x ∈ K, ENNReal.ofReal m ≤ μ x ∧ μ x ≤ ENNReal.ofReal M) :
    (∀ x, 0 < μ x) ∧ 0 < ∫⁻ x, μ x := by
  have hpos_all (x : EuclideanSpace ℝ (Fin d)) : 0 < μ x :=
    let ⟨m, hm, _, _, hbd⟩ := hμ_cpt isCompact_singleton (singleton_nonempty x)
    (ENNReal.ofReal_pos.mpr hm).trans_le (hbd x (mem_singleton x)).1
  obtain ⟨m, hm, _, _, hbd⟩ := hμ_cpt (isCompact_closedBall 0 1)
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hvol1 : 0 < volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)).trans_le
      (measure_mono Metric.ball_subset_closedBall)
  refine ⟨hpos_all, ?_⟩
  calc (0 : ℝ≥0∞) < ENNReal.ofReal m * volume (Metric.closedBall 0 1) :=
        ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hm).ne' hvol1.ne'
    _ = ∫⁻ _ in Metric.closedBall 0 1, ENNReal.ofReal m := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ x in Metric.closedBall 0 1, μ x :=
        setLIntegral_mono' Metric.isClosed_closedBall.measurableSet fun x hx ↦ (hbd x hx).1
    _ ≤ ∫⁻ x, μ x := setLIntegral_le_lintegral _ _

private lemma measurableSet_frequently_eval_mM
    {α : Type*} [MeasurableSpace α] {A : Set α} (hA : MeasurableSet A) :
    MeasurableSet {ω : ℕ → α | ∃ᶠ n in atTop, ω n ∈ A} := by
  rw [show {ω : ℕ → α | ∃ᶠ n in atTop, ω n ∈ A} = ⋂ m, ⋃ n ≥ m, (fun ω : ℕ → α ↦ ω n) ⁻¹' A by
    ext ω; simp [Filter.frequently_atTop]]
  exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun n ↦
    MeasurableSet.iUnion fun _ ↦ hA.preimage (measurable_pi_apply n)

private lemma preimage_shift_frequently_eval_mM {α : Type*} (A : Set α) :
    TauCeti.Probability.shift α ⁻¹' {ω : ℕ → α | ∃ᶠ n in atTop, ω n ∈ A} =
      {ω : ℕ → α | ∃ᶠ n in atTop, ω n ∈ A} := by
  ext ω; simp only [mem_preimage, mem_ofPred_eq, Filter.frequently_atTop,
    TauCeti.Probability.shift_apply]
  exact ⟨fun h m ↦ let ⟨n, _, hm⟩ := h m; ⟨n + 1, by omega, hm⟩,
    fun h m ↦ let ⟨n, _, hm⟩ := h (m + 1)
      ⟨n - 1, by omega, by rwa [Nat.sub_add_cancel (by omega)]⟩⟩

/-- **Harris recurrence of `microMacroKernel`**: whenever `0 < μ < ∞` with `∫ μ < ∞`,
`y ↦ νBar y (ξ y)` is strictly positive and finite, and `μBar0, q0` are strictly positive on
`rcImage ξ` and finite with the co-area sub-probability bounds, `microMacroKernel` is globally
Harris recurrent with respect to `normalizedDensityMeasure volume μ`. -/
theorem isHarrisRecurrent_microMacroKernel
    {μ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hμ : Measurable μ)
    (hμ_pos : ∀ x, 0 < μ x) (hμ_top : ∀ x, μ x ≠ ⊤)
    (hμ_int_pos : 0 < ∫⁻ x, μ x) (hμ_int_top : ∫⁻ x, μ x ≠ ⊤)
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hξ : IsRegularReactionCoord ξ)
    {μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hμ0 : Measurable μBar0)
    (h0_pos : ∀ z ∈ rcImage ξ, 0 < μBar0 z) (h0_top : ∀ z, μBar0 z ≠ ⊤)
    {q0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hq0 : Measurable (Function.uncurry q0))
    (hq0_pos : ∀ z ∈ rcImage ξ, ∀ z' ∈ rcImage ξ, 0 < q0 z z')
    (hq0_top : ∀ z z', q0 z z' ≠ ⊤)
    {νBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hν : Measurable (Function.uncurry νBar))
    (hν_pos : ∀ y, 0 < νBar y (ξ y)) (hν_top : ∀ y, νBar y (ξ y) ≠ ⊤)
    (hν_prob : ∀ z, ∫⁻ x', νBar x' z ∂(rcCoareaMeasure ξ z) ≤ 1)
    (hq0_prob : ∀ z, ∫⁻ z', q0 z z' ≤ 1) :
    have := isMarkovKernel_microMacroKernel hμ hξ hμ0 hq0 hq0_top hν hν_top hν_prob hq0_prob
    (microMacroKernel μ ξ μBar0 q0 νBar).IsHarrisRecurrent
      (normalizedDensityMeasure volume μ) := by
  let π := normalizedDensityMeasure volume μ
  let κ := microMacroKernel μ ξ μBar0 q0 νBar
  have : IsProbabilityMeasure π :=
    isProbabilityMeasure_normalizedDensityMeasure hμ_int_pos hμ_int_top
  have : IsMarkovKernel κ :=
    isMarkovKernel_microMacroKernel hμ hξ hμ0 hq0 hq0_top hν hν_top hν_prob hq0_prob
  have : Kernel.IsIrreducible π κ :=
    isIrreducible_microMacroKernel hμ hμ_pos hμ_top hξ.1 hμ0 h0_pos h0_top hq0 hq0_pos hq0_top
      hν hν_pos hν_top
  have hinv : κ.Invariant π :=
    invariant_microMacroKernel hμ hμ_top hξ hμ0 h0_pos h0_top hq0 hq0_top hν hν_pos hν_top
      hν_prob hq0_prob
  have hq_m := measurable_uncurry_microMacroProposalDensity hξ.1 hμ0 hq0 hν
  have hα_m := measurable_uncurry_microAcceptProb hμ hξ.1 hμ0 hν
  dsimp only
  rw [Kernel.isHarrisRecurrent_iff]
  intro x₀ A hA hπA
  let E_io : Set (ℕ → EuclideanSpace ℝ (Fin d)) := {ω | ∃ᶠ k in atTop, ω k ∈ A}
  have hE_m : MeasurableSet E_io := measurableSet_frequently_eval_mM hA
  let h : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun y ↦ κ.markovChainKernel y E_ioᶜ
  have hh_m : Measurable h := κ.markovChainKernel.measurable_coe hE_m.compl
  have h_vol_ae : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), h y = 0 := by
    have h0 : ∫⁻ y, h y ∂π = 0 := by
      rw [← Measure.bind_apply hE_m.compl κ.markovChainKernel.aemeasurable,
        ← Measure.markovChainLaw_eq_comp]
      exact (prob_compl_eq_zero_iff hE_m).mpr
        (hinv.markovChainLaw_frequently_eq_one_of_isIrreducible hA hπA)
    rw [lintegral_normalizedDensityMeasure volume hμ hh_m, mul_eq_zero] at h0
    have hlint0 := h0.resolve_left (ENNReal.inv_ne_zero.mpr hμ_int_top)
    have hprod_ae := (lintegral_eq_zero_iff (hμ.mul hh_m)).mp hlint0
    filter_upwards [hprod_ae] with y hy
    rcases mul_eq_zero.mp hy with hμ0y | hhy
    · exact False.elim ((hμ_pos y).ne' hμ0y)
    · exact hhy
  have hh_step : h x₀ = ∫⁻ y, h y ∂(κ x₀) := by
    have hsh := Measure.markovChainLaw_map_shift_iterate (Measure.dirac x₀) κ 1
    rw [pow_one, Measure.dirac_bind κ.measurable] at hsh
    dsimp only [h]
    conv_lhs =>
      rw [Kernel.markovChainKernel_apply,
        show E_ioᶜ = (TauCeti.Probability.shift (EuclideanSpace ℝ (Fin d)))^[1] ⁻¹' E_ioᶜ by
          rw [Function.iterate_one, preimage_compl, preimage_shift_frequently_eval_mM A],
        ← Measure.map_apply (TauCeti.Probability.measurable_shift_iterate 1) hE_m.compl, hsh,
        Measure.markovChainLaw_eq_comp,
        Measure.bind_apply hE_m.compl κ.markovChainKernel.aemeasurable]
  have hacc0 :
      ∫⁻ y, h y ∂((volume.withDensity (microMacroProposalDensity ξ μBar0 q0 νBar x₀)).withDensity
        (microAcceptProb μ ξ μBar0 νBar x₀)) = 0 := by
    refine (lintegral_eq_zero_iff hh_m).mpr ?_
    exact (withDensity_absolutelyContinuous _ _).ae_le
      ((withDensity_absolutelyContinuous _ _).ae_le h_vol_ae)
  let r : ℝ≥0∞ := 1 - ∫⁻ x', microAcceptProb μ ξ μBar0 νBar x₀ x' *
    microMacroProposalDensity ξ μBar0 q0 νBar x₀ x'
  have hr_eq : h x₀ = r * h x₀ := by
    conv_lhs => rw [hh_step]
    change ∫⁻ y, h y ∂(microMacroKernel μ ξ μBar0 q0 νBar x₀) = r * h x₀
    rw [microMacroKernel_apply hμ hξ.1 hμ0 hq0 hq0_top hν hν_top x₀, lintegral_add_measure,
      hacc0, zero_add, lintegral_smul_measure, lintegral_dirac' x₀ hh_m, smul_eq_mul]
  have hint_pos : 0 < ∫⁻ x', microAcceptProb μ ξ μBar0 νBar x₀ x' *
      microMacroProposalDensity ξ μBar0 q0 νBar x₀ x' := by
    have hm : Measurable (fun x' ↦ microAcceptProb μ ξ μBar0 νBar x₀ x' *
        microMacroProposalDensity ξ μBar0 q0 νBar x₀ x') :=
      hα_m.of_uncurry_left.mul hq_m.of_uncurry_left
    have hsupp : Function.support (fun x' ↦ microAcceptProb μ ξ μBar0 νBar x₀ x' *
        microMacroProposalDensity ξ μBar0 q0 νBar x₀ x') = Set.univ := by
      ext x'
      simp only [Function.mem_support, ne_eq, mem_univ, iff_true]
      exact (microMacro_integrand_pos hμ_pos hμ_top h0_pos h0_top hq0_pos hq0_top hν_pos hν_top
        x₀ x').ne'
    rw [lintegral_pos_iff_support hm, hsupp]
    exact isOpen_univ.measure_pos volume univ_nonempty
  have hr_lt : r < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hint_pos.ne'
  have hh0 : h x₀ = 0 := by
    by_contra hh_ne
    have hh_top : h x₀ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one
    exact (ENNReal.mul_lt_of_lt_div (by rwa [ENNReal.div_self hh_ne hh_top])).ne hr_eq.symm
  exact (prob_compl_eq_zero_iff hE_m).mp (by rwa [← Kernel.markovChainKernel_apply])

/-- **Birkhoff $L^1$ Cesàro Ergodic Theorem for `microMacroKernel` (`1`-indexed)**:
for every $g \in L^1(\mu)$, sample-path averages $N^{-1}\sum_{k=1}^N g(x_k)$ converge
almost surely to $\int g\,\mathrm{d}\mu$ from any initial state $x_0 \in \mathbb{R}^d$. -/
theorem ae_tendsto_cesaro_microMacroKernel
    {μ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hμ : Measurable μ)
    (hμ_pos : ∀ x, 0 < μ x) (hμ_top : ∀ x, μ x ≠ ⊤)
    (hμ_int_pos : 0 < ∫⁻ x, μ x) (hμ_int_top : ∫⁻ x, μ x ≠ ⊤)
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hξ : IsRegularReactionCoord ξ)
    {μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hμ0 : Measurable μBar0)
    (h0_pos : ∀ z ∈ rcImage ξ, 0 < μBar0 z) (h0_top : ∀ z, μBar0 z ≠ ⊤)
    {q0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hq0 : Measurable (Function.uncurry q0))
    (hq0_pos : ∀ z ∈ rcImage ξ, ∀ z' ∈ rcImage ξ, 0 < q0 z z')
    (hq0_top : ∀ z z', q0 z z' ≠ ⊤)
    {νBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hν : Measurable (Function.uncurry νBar))
    (hν_pos : ∀ y, 0 < νBar y (ξ y)) (hν_top : ∀ y, νBar y (ξ y) ≠ ⊤)
    (hν_prob : ∀ z, ∫⁻ x', νBar x' z ∂(rcCoareaMeasure ξ z) ≤ 1)
    (hq0_prob : ∀ z, ∫⁻ z', q0 z z' ≤ 1)
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : Integrable g (normalizedDensityMeasure volume μ))
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    have := isMarkovKernel_microMacroKernel hμ hξ hμ0 hq0 hq0_top hν hν_top hν_prob hq0_prob
    ∀ᵐ ω ∂TauCeti.Probability.markovChainLaw (Measure.dirac x₀)
        (microMacroKernel μ ξ μBar0 q0 νBar),
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, g (ω (k + 1))) atTop
        (𝓝 (∫ x, g x ∂(normalizedDensityMeasure volume μ))) := by
  have : IsProbabilityMeasure (normalizedDensityMeasure volume μ) :=
    isProbabilityMeasure_normalizedDensityMeasure hμ_int_pos hμ_int_top
  have : IsMarkovKernel (microMacroKernel μ ξ μBar0 q0 νBar) :=
    isMarkovKernel_microMacroKernel hμ hξ hμ0 hq0 hq0_top hν hν_top hν_prob hq0_prob
  have hharris := isHarrisRecurrent_microMacroKernel hμ hμ_pos hμ_top hμ_int_pos hμ_int_top hξ
    hμ0 h0_pos h0_top hq0 hq0_pos hq0_top hν hν_pos hν_top hν_prob hq0_prob
  have hinv := invariant_microMacroKernel hμ hμ_top hξ hμ0 h0_pos h0_top hq0 hq0_top
    hν hν_pos hν_top hν_prob hq0_prob
  exact hharris.ae_tendsto_cesaro_succ_dirac hinv hg x₀

/-- **Total-variation convergence of `microMacroKernel`** (pointwise via Nummelin–Orey
regeneration on the small ball `closedBall 0 1`). -/
theorem tendsto_tvDist_pow_microMacroKernel
    {μ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hμ : Measurable μ)
    (hμ_top : ∀ x, μ x ≠ ⊤) (hμ_int_top : ∫⁻ x, μ x ≠ ⊤)
    {ξ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hξ : IsRegularReactionCoord ξ)
    {μBar0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hμ0 : Measurable μBar0)
    (h0_pos : ∀ z ∈ rcImage ξ, 0 < μBar0 z) (h0_top : ∀ z, μBar0 z ≠ ⊤)
    {q0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hq0 : Measurable (Function.uncurry q0))
    (hq0_pos : ∀ z ∈ rcImage ξ, ∀ z' ∈ rcImage ξ, 0 < q0 z z')
    (hq0_top : ∀ z z', q0 z z' ≠ ⊤)
    {νBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hν : Measurable (Function.uncurry νBar))
    (hν_pos : ∀ y, 0 < νBar y (ξ y)) (hν_top : ∀ y, νBar y (ξ y) ≠ ⊤)
    (hν_prob : ∀ z, ∫⁻ x', νBar x' z ∂(rcCoareaMeasure ξ z) ≤ 1)
    (hq0_prob : ∀ z, ∫⁻ z', q0 z z' ≤ 1)
    (hμ_cpt : ∀ ⦃K : Set (EuclideanSpace ℝ (Fin d))⦄, IsCompact K → K.Nonempty →
      ∃ m > (0 : ℝ), ∃ M > (0 : ℝ), ∀ x ∈ K, ENNReal.ofReal m ≤ μ x ∧ μ x ≤ ENNReal.ofReal M)
    (h0_cpt : ∀ ⦃K : Set (EuclideanSpace ℝ (Fin d))⦄, IsCompact K → K.Nonempty →
      ∃ m > (0 : ℝ), ∃ M > (0 : ℝ), ∀ x ∈ K,
        ENNReal.ofReal m ≤ μBar0 (ξ x) ∧ μBar0 (ξ x) ≤ ENNReal.ofReal M)
    (hν_cpt : ∀ ⦃K : Set (EuclideanSpace ℝ (Fin d))⦄, IsCompact K → K.Nonempty →
      ∃ m > (0 : ℝ), ∃ M > (0 : ℝ), ∀ x ∈ K,
        ENNReal.ofReal m ≤ νBar x (ξ x) ∧ νBar x (ξ x) ≤ ENNReal.ofReal M)
    (hq0_cpt : ∀ ⦃K : Set (EuclideanSpace ℝ (Fin d))⦄, IsCompact K → K.Nonempty →
      ∃ ε > (0 : ℝ), ∀ x ∈ K, ∀ y ∈ K, ENNReal.ofReal ε ≤ q0 (ξ x) (ξ y))
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    have := isMarkovKernel_microMacroKernel hμ hξ hμ0 hq0 hq0_top hν hν_top hν_prob hq0_prob
    Tendsto (fun k : ℕ ↦
      tvDist (((microMacroKernel μ ξ μBar0 q0 νBar) ^ k) x₀)
        (normalizedDensityMeasure volume μ)) atTop (𝓝 0) := by
  obtain ⟨hμ_pos, hμ_int_pos⟩ := microMacro_target_lintegral_pos hμ_cpt
  have : IsProbabilityMeasure (normalizedDensityMeasure volume μ) :=
    isProbabilityMeasure_normalizedDensityMeasure hμ_int_pos hμ_int_top
  have : IsMarkovKernel (microMacroKernel μ ξ μBar0 q0 νBar) :=
    isMarkovKernel_microMacroKernel hμ hξ hμ0 hq0 hq0_top hν hν_top hν_prob hq0_prob
  have hharris := isHarrisRecurrent_microMacroKernel hμ hμ_pos hμ_top hμ_int_pos hμ_int_top hξ
    hμ0 h0_pos h0_top hq0 hq0_pos hq0_top hν hν_pos hν_top hν_prob hq0_prob
  have hinv := invariant_microMacroKernel hμ hμ_top hξ hμ0 h0_pos h0_top hq0 hq0_top
    hν hν_pos hν_top hν_prob hq0_prob
  obtain ⟨δ_min, ν_C, hC_m, hδ_pos, hδ1, hπC_pos, hνC_pos, hmin⟩ :=
    exists_smallBall_doeblinMinorized_microMacroKernel hμ hμ_top hμ_int_top hξ hμ0 h0_pos h0_top
      hq0 hq0_top hν hν_pos hν_top hν_prob hq0_prob hμ_cpt h0_cpt hν_cpt hq0_cpt
  exact hharris.tendsto_tvDist_pow_of_smallSet_pos hinv hC_m hδ_pos hδ1 hmin hπC_pos hνC_pos x₀

end ConvergenceTheorem

end Papers.arxiv_2002_09324

