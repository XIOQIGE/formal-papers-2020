module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guanyang Wang, "Exact Convergence Analysis of the Independent Metropolis-Hastings Algorithms",
arXiv:2008.02455 (v6), https://arxiv.org/abs/2008.02455. Original paper copyright (c) 2020–2021
Guanyang Wang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Probability.MonteCarlo.MetropolisMinorization.Doeblin
public import Papers.arxiv_2008_02455.Preliminaries

import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Independent Metropolis–Hastings Kernels, Rejection Probabilities, and Ergodicity

This module formalizes the general-state Independent Metropolis–Hastings (IMH) setup,
rejection-probability formulas and bounds, and Mengersen–Tweedie uniform/geometric ergodicity
results from Section 3.1 of Guanyang Wang, *Exact Convergence Analysis of the Independent
Metropolis-Hastings Algorithms* (`arXiv:2008.02455v6`), under standard Lean axioms. Exact
convergence speeds and pointwise convergence rates are developed in
`Papers.arxiv_2008_02455.GeneralIMHConvergence`.

## Main declarations

- **IMH objects**: `Papers.arxiv_2008_02455.imhTarget`, `Papers.arxiv_2008_02455.imhProposal`,
  `Papers.arxiv_2008_02455.imhKernel`, `Papers.arxiv_2008_02455.imhWeight`,
  `Papers.arxiv_2008_02455.imhWeightSup`, `Papers.arxiv_2008_02455.imhSublevel`,
  `Papers.arxiv_2008_02455.imhRejProb`, `Papers.arxiv_2008_02455.mem_support_imhTarget_of_pos`,
  together with `IsMarkovKernel`, `IsProbabilityMeasure`, `IsReversible`, `Invariant`, and
  `imhTarget_singleton_eq_zero`.
- **Lower bound via rejection probability**:
  `Papers.arxiv_2008_02455.imhRejProb_pow_le_kernel_pow_singleton`,
  `Papers.arxiv_2008_02455.imhRejProb_pow_le_probTvDist_of_target_singleton_eq_zero`,
  `Papers.arxiv_2008_02455.imhRejProb_pow_le_probTvDist`.
- **Rejection probability formulas and bounds**:
  `Papers.arxiv_2008_02455.imhRejProb_eq_integral`,
  `Papers.arxiv_2008_02455.imhRejProb_eq_integral_weight_of_pos`,
  `Papers.arxiv_2008_02455.imhRejProb_eq_sub_sub_of_pos`,
  `Papers.arxiv_2008_02455.one_sub_inv_imhWeight_le_imhRejProb`,
  `Papers.arxiv_2008_02455.imhRejProb_le_one_sub_inv_imhWeightSup`,
  `Papers.arxiv_2008_02455.imhRejProb_lt_one`,
  `Papers.arxiv_2008_02455.imhRejProb_eq_one_sub_inv_of_eq_imhWeightSup`.
- **Mengersen–Tweedie minorization, upper bound, and ergodicity equivalence**:
  `Papers.arxiv_2008_02455.satisfiesDoeblinMinorization_imhKernel`,
  `Papers.arxiv_2008_02455.probTvDist_imhKernel_pow_le_mul_dirac`,
  `Papers.arxiv_2008_02455.probTvDist_imhKernel_pow_le`,
  `Papers.arxiv_2008_02455.maxVarDist_imhKernel_le`,
  `Papers.arxiv_2008_02455.isUniformlyErgodic_tfae_bddAbove_imhWeight`,
  `Papers.arxiv_2008_02455.isUniformlyErgodic_imhKernel_iff_bddAbove_imhWeight`,
  `Papers.arxiv_2008_02455.isGeometricallyErgodic_imhKernel_iff_bddAbove_imhWeight`,
  `Papers.arxiv_2008_02455.isUniformlyErgodic_imhKernel_iff_isGeometricallyErgodic`.

## Source correspondence

In `imh.tex` (`arXiv:2008.02455v6`):
- Lemma 1 (`\label{lem: lower bound}`): `imhRejProb_pow_le_kernel_pow_singleton`,
  `imhRejProb_pow_le_probTvDist_of_target_singleton_eq_zero`, `imhRejProb_pow_le_probTvDist`.
- Lemma 2 (`\label{lem: rejection probability}`): `imhRejProb_eq_integral`,
  `imhRejProb_eq_integral_weight_of_pos`, `imhRejProb_eq_sub_sub_of_pos`,
  `imhRejProb_le_one_sub_inv_imhWeightSup`, `imhRejProb_eq_one_sub_inv_of_eq_imhWeightSup`.
- Theorem 1 (`\label{thm: Mengersen Independence}`, part 1):
  `isUniformlyErgodic_tfae_bddAbove_imhWeight`,
  `isUniformlyErgodic_imhKernel_iff_bddAbove_imhWeight`,
  `isGeometricallyErgodic_imhKernel_iff_bddAbove_imhWeight`,
  `isUniformlyErgodic_imhKernel_iff_isGeometricallyErgodic`.
- Theorem 1 (`\label{thm: Mengersen Independence}`, part 2) & Corollary 1
  (`\label{cor: IMH upper bound}`): `satisfiesDoeblinMinorization_imhKernel`,
  `probTvDist_imhKernel_pow_le_mul_dirac`, `probTvDist_imhKernel_pow_le`,
  `maxVarDist_imhKernel_le`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2008_02455

open ProbabilityTheory

/-! ### 1. Independent Metropolis–Hastings target, proposal, kernel, weights, and rejection -/

section Definitions

variable {E : Type*} [MeasurableSpace E]

/-- Target probability measure associated with reference measure `ν` and unnormalized real density
`πDens`: `normalizedDensityMeasure ν (ENNReal.ofReal ∘ πDens)`. -/
noncomputable def imhTarget (ν : Measure E) (πDens : E → ℝ) : Measure E :=
  normalizedDensityMeasure ν (ENNReal.ofReal ∘ πDens)

/-- Definitional unfolding of `Papers.arxiv_2008_02455.imhTarget`. -/
theorem imhTarget_def (ν : Measure E) (πDens : E → ℝ) :
    imhTarget ν πDens = normalizedDensityMeasure ν (ENNReal.ofReal ∘ πDens) :=
  rfl

/-- Setwise evaluation of `Papers.arxiv_2008_02455.imhTarget` on measurable sets. -/
@[simp, grind =]
theorem imhTarget_apply (ν : Measure E) (πDens : E → ℝ) {s : Set E} (hs : MeasurableSet s) :
    imhTarget ν πDens s =
      (∫⁻ x, ENNReal.ofReal (πDens x) ∂ν)⁻¹ * ∫⁻ x in s, ENNReal.ofReal (πDens x) ∂ν :=
  normalizedDensityMeasure_apply ν (ENNReal.ofReal ∘ πDens) hs

/-- Real-valued set evaluation of `Papers.arxiv_2008_02455.imhTarget` on measurable sets. -/
theorem imhTarget_real_apply (ν : Measure E) (πDens : E → ℝ) {s : Set E} (hs : MeasurableSet s) :
    (imhTarget ν πDens).real s =
      (∫⁻ x in s, ENNReal.ofReal (πDens x) ∂ν).toReal /
        (∫⁻ x, ENNReal.ofReal (πDens x) ∂ν).toReal :=
  normalizedDensityMeasure_real_apply ν (ENNReal.ofReal ∘ πDens) hs

/-- When the target density has unit `ν`-integral, `imhTarget ν πDens` equals
`ν.withDensity (ENNReal.ofReal ∘ πDens)`. -/
theorem imhTarget_eq_withDensity {ν : Measure E} {πDens : E → ℝ}
    (hπ_int : ∫⁻ x, ENNReal.ofReal (πDens x) ∂ν = 1) :
    imhTarget ν πDens = ν.withDensity (ENNReal.ofReal ∘ πDens) := by
  rw [imhTarget_def, normalizedDensityMeasure_def]
  change (∫⁻ x, ENNReal.ofReal (πDens x) ∂ν)⁻¹ • ν.withDensity (ENNReal.ofReal ∘ πDens) =
    ν.withDensity (ENNReal.ofReal ∘ πDens)
  rw [hπ_int, inv_one, one_smul]

/-- `imhTarget ν πDens` is a probability measure whenever `0 < ∫⁻ x, ENNReal.ofReal (πDens x) ∂ν`
and `∫⁻ x, ENNReal.ofReal (πDens x) ∂ν ≠ ⊤`. -/
theorem isProbabilityMeasure_imhTarget {ν : Measure E} {πDens : E → ℝ}
    (hpos : 0 < ∫⁻ x, ENNReal.ofReal (πDens x) ∂ν)
    (htop : ∫⁻ x, ENNReal.ofReal (πDens x) ∂ν ≠ ⊤) :
    IsProbabilityMeasure (imhTarget ν πDens) :=
  isProbabilityMeasure_normalizedDensityMeasure hpos htop

/-- `imhTarget ν πDens` is a probability measure when `πDens` has unit `ν`-integral. -/
theorem isProbabilityMeasure_imhTarget_of_eq_one {ν : Measure E} {πDens : E → ℝ}
    (hπ_int : ∫⁻ x, ENNReal.ofReal (πDens x) ∂ν = 1) :
    IsProbabilityMeasure (imhTarget ν πDens) :=
  isProbabilityMeasure_imhTarget (hπ_int ▸ zero_lt_one) (hπ_int ▸ ENNReal.one_ne_top)

/-- When `ν` has zero mass on singletons, every singleton has zero `imhTarget ν πDens`-mass. -/
theorem imhTarget_singleton_eq_zero (ν : Measure E) [NullSingletonClass ν] (πDens : E → ℝ)
    (x : E) : imhTarget ν πDens {x} = 0 := by
  rw [imhTarget_def, normalizedDensityMeasure_def, smul_apply, smul_eq_mul,
    withDensity_absolutelyContinuous ν _ (measure_singleton x), mul_zero]

/-- On a Borel space with an open-positive reference measure `ν`, any point where a continuous
unit-integral target density `πDens` is strictly positive lies in `(imhTarget ν πDens).support`. -/
theorem mem_support_imhTarget_of_pos [TopologicalSpace E] [BorelSpace E]
    (ν : Measure E) [ν.IsOpenPosMeasure] {πDens : E → ℝ} (hπ_cont : Continuous πDens)
    (hπ_int : ∫⁻ y, ENNReal.ofReal (πDens y) ∂ν = 1) {x : E} (hx : 0 < πDens x) :
    x ∈ (imhTarget ν πDens).support := by
  rw [Measure.support_eq_forall_isOpen]
  intro U hxU hU
  let V : Set E := U ∩ {y : E | 0 < πDens y}
  have hV_open : IsOpen V := hU.inter (isOpen_lt continuous_const hπ_cont)
  have hV_ne : V.Nonempty := ⟨x, hxU, hx⟩
  have hνV : 0 < ν V := hV_open.measure_pos ν hV_ne
  have hπV : 0 < imhTarget ν πDens V := by
    rw [imhTarget_apply ν πDens hV_open.measurableSet, hπ_int, inv_one, one_mul, pos_iff_ne_zero]
    intro hlint0
    change (∫⁻ y, (ENNReal.ofReal ∘ πDens) y ∂(ν.restrict V)) = 0 at hlint0
    rw [lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp hπ_cont.measurable)] at hlint0
    have hae_pos : ∀ᵐ y ∂(ν.restrict V), 0 < πDens y :=
      (ae_restrict_mem hV_open.measurableSet).mono fun _ hy ↦ hy.2
    have hfalse : ∀ᵐ y ∂(ν.restrict V), False :=
      (hlint0.and hae_pos).mono fun _ ⟨h0, hp⟩ ↦ by
        linarith [ENNReal.ofReal_eq_zero.mp h0]
    have hνV0 : ν.restrict V Set.univ = 0 := by
      rw [ae_iff] at hfalse
      simpa using hfalse
    rw [Measure.restrict_apply_univ] at hνV0
    exact hνV.ne' hνV0
  exact hπV.trans_le (measure_mono Set.inter_subset_left)

/-- Proposal probability measure associated with reference measure `ν` and proposal density
`pDens`: `normalizedDensityMeasure ν (ENNReal.ofReal ∘ pDens)`. -/
noncomputable def imhProposal (ν : Measure E) (pDens : E → ℝ) : Measure E :=
  normalizedDensityMeasure ν (ENNReal.ofReal ∘ pDens)

/-- Definitional unfolding of `Papers.arxiv_2008_02455.imhProposal`. -/
theorem imhProposal_def (ν : Measure E) (pDens : E → ℝ) :
    imhProposal ν pDens = normalizedDensityMeasure ν (ENNReal.ofReal ∘ pDens) :=
  rfl

/-- Setwise evaluation of `Papers.arxiv_2008_02455.imhProposal` on measurable sets. -/
@[simp, grind =]
theorem imhProposal_apply (ν : Measure E) (pDens : E → ℝ) {s : Set E} (hs : MeasurableSet s) :
    imhProposal ν pDens s =
      (∫⁻ x, ENNReal.ofReal (pDens x) ∂ν)⁻¹ * ∫⁻ x in s, ENNReal.ofReal (pDens x) ∂ν :=
  normalizedDensityMeasure_apply ν (ENNReal.ofReal ∘ pDens) hs

/-- Real-valued set evaluation of `Papers.arxiv_2008_02455.imhProposal` on measurable sets. -/
theorem imhProposal_real_apply (ν : Measure E) (pDens : E → ℝ) {s : Set E} (hs : MeasurableSet s) :
    (imhProposal ν pDens).real s =
      (∫⁻ x in s, ENNReal.ofReal (pDens x) ∂ν).toReal /
        (∫⁻ x, ENNReal.ofReal (pDens x) ∂ν).toReal :=
  normalizedDensityMeasure_real_apply ν (ENNReal.ofReal ∘ pDens) hs

/-- When `pDens` has unit `ν`-integral, `imhProposal ν pDens` is a probability measure. -/
theorem isProbabilityMeasure_imhProposal_of_eq_one {ν : Measure E} {pDens : E → ℝ}
    (hp_int : ∫⁻ x, ENNReal.ofReal (pDens x) ∂ν = 1) :
    IsProbabilityMeasure (imhProposal ν pDens) :=
  isProbabilityMeasure_normalizedDensityMeasure (hp_int ▸ zero_lt_one)
    (hp_int ▸ ENNReal.one_ne_top)

/-- Independent Metropolis–Hastings Markov transition kernel on `E` with reference measure `ν`,
target density `πDens`, and independent proposal density `pDens`. -/
noncomputable def imhKernel (ν : Measure E) [SFinite ν] (πDens pDens : E → ℝ) : Kernel E E :=
  mhKernel ν (ENNReal.ofReal ∘ πDens) (fun _ y ↦ ENNReal.ofReal (pDens y))

/-- Definitional unfolding of `Papers.arxiv_2008_02455.imhKernel`. -/
theorem imhKernel_def (ν : Measure E) [SFinite ν] (πDens pDens : E → ℝ) :
    imhKernel ν πDens pDens =
      mhKernel ν (ENNReal.ofReal ∘ πDens) (fun _ y ↦ ENNReal.ofReal (pDens y)) :=
  rfl

/-- Rejection probability `R(x)` of the Independent Metropolis–Hastings kernel at state `x`. -/
noncomputable def imhRejProb (ν : Measure E) [SFinite ν] (πDens pDens : E → ℝ) (x : E) : ℝ :=
  (acceptRejectRejectionProb (proposalDensityKernel ν (fun _ y ↦ ENNReal.ofReal (pDens y)))
    (mhAcceptProb (ENNReal.ofReal ∘ πDens) (fun _ y ↦ ENNReal.ofReal (pDens y))) x).toReal

/-- Definitional unfolding of `Papers.arxiv_2008_02455.imhRejProb`. -/
theorem imhRejProb_def (ν : Measure E) [SFinite ν] (πDens pDens : E → ℝ) (x : E) :
    imhRejProb ν πDens pDens x =
      (acceptRejectRejectionProb (proposalDensityKernel ν (fun _ y ↦ ENNReal.ofReal (pDens y)))
        (mhAcceptProb (ENNReal.ofReal ∘ πDens) (fun _ y ↦ ENNReal.ofReal (pDens y))) x).toReal :=
  rfl

/-- Nonnegativity of the IMH rejection probability `imhRejProb`. -/
theorem imhRejProb_nonneg (ν : Measure E) [SFinite ν] (πDens pDens : E → ℝ) (x : E) :
    0 ≤ imhRejProb ν πDens pDens x :=
  ENNReal.toReal_nonneg

private lemma measurable_ofReal_comp {f : E → ℝ} (hf : Measurable f) :
    Measurable (ENNReal.ofReal ∘ f) :=
  ENNReal.measurable_ofReal.comp hf

private lemma measurable_uncurry_indep {f : E → ℝ} (hf : Measurable f) :
    Measurable (Function.uncurry fun (_ : E) (y : E) ↦ ENNReal.ofReal (f y)) :=
  (ENNReal.measurable_ofReal.comp hf).comp measurable_snd

private lemma acceptRejectRejectionProb_imh_le_one (ν : Measure E) [SFinite ν]
    {πDens pDens : E → ℝ} (hp : Measurable pDens)
    (hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1) (x : E) :
    acceptRejectRejectionProb (proposalDensityKernel ν (fun _ y ↦ ENNReal.ofReal (pDens y)))
      (mhAcceptProb (ENNReal.ofReal ∘ πDens) (fun _ y ↦ ENNReal.ofReal (pDens y))) x ≤ 1 := by
  have hq := measurable_uncurry_indep hp
  rw [acceptRejectRejectionProb_apply, proposalDensityKernel_apply ν hq x]
  refine (lintegral_mono fun _ ↦ tsub_le_self).trans_eq ?_
  rw [lintegral_const, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hp_int,
    one_mul]

/-- The IMH rejection probability is at most `1` when `pDens` integrates to `1`. -/
theorem imhRejProb_le_one (ν : Measure E) [SFinite ν] {πDens pDens : E → ℝ}
    (hp : Measurable pDens) (hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1) (x : E) :
    imhRejProb ν πDens pDens x ≤ 1 := by
  simpa only [imhRejProb_def, ENNReal.toReal_one] using
    ENNReal.toReal_mono ENNReal.one_ne_top (acceptRejectRejectionProb_imh_le_one ν hp hp_int x)

/-- Lifting `imhRejProb` back to `ℝ≥0∞` recovers `acceptRejectRejectionProb`. -/
theorem ofReal_imhRejProb (ν : Measure E) [SFinite ν] {πDens pDens : E → ℝ}
    (hp : Measurable pDens) (hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1) (x : E) :
    ENNReal.ofReal (imhRejProb ν πDens pDens x) =
      acceptRejectRejectionProb (proposalDensityKernel ν (fun _ y ↦ ENNReal.ofReal (pDens y)))
        (mhAcceptProb (ENNReal.ofReal ∘ πDens) (fun _ y ↦ ENNReal.ofReal (pDens y))) x :=
  ENNReal.ofReal_toReal
    (ne_top_of_le_ne_top ENNReal.one_ne_top (acceptRejectRejectionProb_imh_le_one ν hp hp_int x))

/-- Pointwise measure decomposition of `Papers.arxiv_2008_02455.imhKernel`. -/
@[simp, grind =]
theorem imhKernel_apply (ν : Measure E) [SFinite ν] {πDens pDens : E → ℝ}
    (hπ : Measurable πDens) (hp : Measurable pDens) (x : E) :
    imhKernel ν πDens pDens x =
      (ν.withDensity (fun y ↦ ENNReal.ofReal (pDens y))).withDensity
        (mhAcceptProb (ENNReal.ofReal ∘ πDens) (fun _ y ↦ ENNReal.ofReal (pDens y)) x) +
        acceptRejectRejectionProb (proposalDensityKernel ν (fun _ y ↦ ENNReal.ofReal (pDens y)))
          (mhAcceptProb (ENNReal.ofReal ∘ πDens) (fun _ y ↦ ENNReal.ofReal (pDens y))) x •
          Measure.dirac x :=
  mhKernel_apply ν (measurable_ofReal_comp hπ) (measurable_uncurry_indep hp)
    (fun _ _ ↦ ENNReal.ofReal_ne_top) x

/-- Pointwise measure decomposition of `Papers.arxiv_2008_02455.imhKernel` using `imhRejProb`
when `pDens` integrates to `1`. -/
theorem imhKernel_apply_of_lintegral_eq_one (ν : Measure E) [SFinite ν] {πDens pDens : E → ℝ}
    (hπ : Measurable πDens) (hp : Measurable pDens)
    (hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1) (x : E) :
    imhKernel ν πDens pDens x =
      (ν.withDensity (fun y ↦ ENNReal.ofReal (pDens y))).withDensity
        (mhAcceptProb (ENNReal.ofReal ∘ πDens) (fun _ y ↦ ENNReal.ofReal (pDens y)) x) +
        ENNReal.ofReal (imhRejProb ν πDens pDens x) • Measure.dirac x := by
  rw [imhKernel_apply ν hπ hp x, ofReal_imhRejProb ν hp hp_int x]

/-- For measurable `πDens` and `pDens` with unit `ν`-integral of `pDens`, `imhKernel` is a
Markov kernel. -/
theorem isMarkovKernel_imhKernel (ν : Measure E) [SFinite ν] {πDens pDens : E → ℝ}
    (hπ : Measurable πDens) (hp : Measurable pDens)
    (hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1) :
    IsMarkovKernel (imhKernel ν πDens pDens) :=
  isMarkovKernel_mhKernel ν (measurable_ofReal_comp hπ) (measurable_uncurry_indep hp)
    fun _ ↦ hp_int

/-- Over a $\sigma$-finite reference measure `ν`, `imhKernel ν πDens pDens` is reversible with
respect to `imhTarget ν πDens`. -/
theorem isReversible_imhKernel (ν : Measure E) [SigmaFinite ν] {πDens pDens : E → ℝ}
    (hπ : Measurable πDens) (hp : Measurable pDens) :
    (imhKernel ν πDens pDens).IsReversible (imhTarget ν πDens) :=
  isReversible_mhKernel_normalizedDensityMeasure ν (measurable_ofReal_comp hπ)
    (measurable_uncurry_indep hp) (fun _ ↦ ENNReal.ofReal_ne_top)
    (fun _ _ ↦ ENNReal.ofReal_ne_top)

/-- Over a $\sigma$-finite reference measure `ν`, when `pDens` has unit `ν`-integral,
`imhTarget ν πDens` is invariant under `imhKernel ν πDens pDens`. -/
theorem invariant_imhKernel (ν : Measure E) [SigmaFinite ν] {πDens pDens : E → ℝ}
    (hπ : Measurable πDens) (hp : Measurable pDens)
    (hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1) :
    (imhKernel ν πDens pDens).Invariant (imhTarget ν πDens) :=
  invariant_mhKernel_normalizedDensityMeasure ν (measurable_ofReal_comp hπ)
    (measurable_uncurry_indep hp) (fun _ ↦ ENNReal.ofReal_ne_top)
    (fun _ _ ↦ ENNReal.ofReal_ne_top) (fun _ ↦ hp_int)

/-- Importance weight `w(x) = πDens(x) / pDens(x)`. -/
noncomputable def imhWeight (πDens pDens : E → ℝ) (x : E) : ℝ :=
  πDens x / pDens x

omit [MeasurableSpace E] in
/-- Definitional unfolding of `Papers.arxiv_2008_02455.imhWeight`. -/
theorem imhWeight_def (πDens pDens : E → ℝ) (x : E) :
    imhWeight πDens pDens x = πDens x / pDens x :=
  rfl

omit [MeasurableSpace E] in
/-- Pointwise evaluation of `Papers.arxiv_2008_02455.imhWeight`. -/
@[simp, grind =]
theorem imhWeight_apply (πDens pDens : E → ℝ) (x : E) :
    imhWeight πDens pDens x = πDens x / pDens x :=
  rfl

omit [MeasurableSpace E] in
/-- Nonnegativity of `imhWeight` when both densities are nonnegative. -/
theorem imhWeight_nonneg {πDens pDens : E → ℝ} {x : E} (hπ : 0 ≤ πDens x) (hp : 0 ≤ pDens x) :
    0 ≤ imhWeight πDens pDens x :=
  div_nonneg hπ hp

omit [MeasurableSpace E] in
/-- Supremum importance weight `w⋆ = ⨆ x, w(x)` (equals `0` when unbounded above in `ℝ`). -/
noncomputable def imhWeightSup (πDens pDens : E → ℝ) : ℝ :=
  ⨆ x : E, imhWeight πDens pDens x

omit [MeasurableSpace E] in
/-- Definitional unfolding of `Papers.arxiv_2008_02455.imhWeightSup`. -/
theorem imhWeightSup_def (πDens pDens : E → ℝ) :
    imhWeightSup πDens pDens = ⨆ x : E, imhWeight πDens pDens x :=
  rfl

omit [MeasurableSpace E] in
/-- Pointwise upper bound `w(x) ≤ w⋆` when `imhWeight πDens pDens` is bounded above. -/
theorem le_imhWeightSup {πDens pDens : E → ℝ}
    (hbdd : BddAbove (Set.range (imhWeight πDens pDens))) (x : E) :
    imhWeight πDens pDens x ≤ imhWeightSup πDens pDens :=
  le_ciSup hbdd x

/-- Under unit target and proposal integrals and `pDens y = 0 → πDens y = 0`, any uniform upper
bound `M` on `imhWeight` satisfies `1 ≤ M`. -/
theorem one_le_of_forall_imhWeight_le {ν : Measure E} {πDens pDens : E → ℝ}
    (hπ_int : ∫⁻ y, ENNReal.ofReal (πDens y) ∂ν = 1)
    (hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1)
    (hπ_nn : ∀ y, 0 ≤ πDens y) (hp_nn : ∀ y, 0 ≤ pDens y)
    (hsupp : ∀ y, pDens y = 0 → πDens y = 0) {M : ℝ}
    (hw_le : ∀ y, imhWeight πDens pDens y ≤ M) :
    1 ≤ M := by
  have hM_nn : 0 ≤ M := by
    by_cases hE : Nonempty E
    · obtain ⟨x₀⟩ := hE
      exact (imhWeight_nonneg (hπ_nn x₀) (hp_nn x₀)).trans (hw_le x₀)
    · have : IsEmpty E := not_nonempty_iff.mp hE
      have h0 : (1 : ℝ≥0∞) = 0 := by simp [← hπ_int]
      exact False.elim (one_ne_zero h0)
  have hle_lint : ∀ y, ENNReal.ofReal (πDens y) ≤ ENNReal.ofReal M * ENNReal.ofReal (pDens y) := by
    intro y
    rw [← ENNReal.ofReal_mul hM_nn]
    apply ENNReal.ofReal_le_ofReal
    rcases eq_or_lt_of_le (hp_nn y) with hy0 | hy_pos
    · rw [hsupp y hy0.symm, ← hy0, mul_zero]
    · exact (div_le_iff₀ hy_pos).mp (hw_le y)
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal M := by
    calc (1 : ℝ≥0∞) = ∫⁻ y, ENNReal.ofReal (πDens y) ∂ν := hπ_int.symm
      _ ≤ ∫⁻ y, ENNReal.ofReal M * ENNReal.ofReal (pDens y) ∂ν := lintegral_mono hle_lint
      _ = ENNReal.ofReal M * ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ENNReal.ofReal M := by rw [hp_int, mul_one]
  simpa [ENNReal.toReal_ofReal hM_nn] using ENNReal.toReal_mono ENNReal.ofReal_ne_top h1

/-- Under unit target and proposal integrals and `pDens y = 0 → πDens y = 0`, a bounded
importance weight satisfies `1 ≤ imhWeightSup πDens pDens`. -/
theorem one_le_imhWeightSup {ν : Measure E} {πDens pDens : E → ℝ}
    (hπ_int : ∫⁻ y, ENNReal.ofReal (πDens y) ∂ν = 1)
    (hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1)
    (hπ_nn : ∀ y, 0 ≤ πDens y) (hp_nn : ∀ y, 0 ≤ pDens y)
    (hsupp : ∀ y, pDens y = 0 → πDens y = 0)
    (hbdd : BddAbove (Set.range (imhWeight πDens pDens))) :
    1 ≤ imhWeightSup πDens pDens :=
  one_le_of_forall_imhWeight_le hπ_int hp_int hπ_nn hp_nn hsupp (le_imhWeightSup hbdd)

/-- Weight sublevel set `C(w₀) = {z : E | w(z) ≤ w₀}`. -/
def imhSublevel (πDens pDens : E → ℝ) (w₀ : ℝ) : Set E :=
  {z : E | imhWeight πDens pDens z ≤ w₀}

omit [MeasurableSpace E] in
/-- Definitional unfolding of `Papers.arxiv_2008_02455.imhSublevel`. -/
theorem imhSublevel_def (πDens pDens : E → ℝ) (w₀ : ℝ) :
    imhSublevel πDens pDens w₀ = {z : E | imhWeight πDens pDens z ≤ w₀} :=
  rfl

omit [MeasurableSpace E] in
/-- Membership characterization for `Papers.arxiv_2008_02455.imhSublevel`. -/
@[simp, grind =]
theorem mem_imhSublevel_iff {πDens pDens : E → ℝ} {w₀ : ℝ} {z : E} :
    z ∈ imhSublevel πDens pDens w₀ ↔ imhWeight πDens pDens z ≤ w₀ :=
  Iff.rfl

/-- Measurability of `imhSublevel πDens pDens w₀` when `πDens` and `pDens` are measurable. -/
theorem measurableSet_imhSublevel {πDens pDens : E → ℝ}
    (hπ : Measurable πDens) (hp : Measurable pDens) (w₀ : ℝ) :
    MeasurableSet (imhSublevel πDens pDens w₀) :=
  measurableSet_le (hπ.div hp) measurable_const

end Definitions

/-! ### 2. Lower bound via rejection probability (`\label{lem: lower bound}`) -/

section LowerBound

variable {E : Type*} [MeasurableSpace E]

private lemma ofReal_imhRejProb_le_imhKernel_apply (ν : Measure E) [SFinite ν]
    {πDens pDens : E → ℝ} (hπ : Measurable πDens) (hp : Measurable pDens)
    (hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1) (x : E) {S : Set E}
    (hS : MeasurableSet S) (hx : x ∈ S) :
    ENNReal.ofReal (imhRejProb ν πDens pDens x) ≤ imhKernel ν πDens pDens x S := by
  rw [ofReal_imhRejProb ν hp hp_int x, imhKernel_apply ν hπ hp x, add_apply, smul_apply,
    Measure.dirac_apply' x hS, Set.indicator_of_mem hx, Pi.one_apply, smul_eq_mul, mul_one]
  exact le_add_self

/-- Lower bound on the `n`-step return probability at `x`:
`(imhRejProb ν πDens pDens x) ^ n ≤ ((imhKernel ν πDens pDens ^ n) x).real {x}`. -/
theorem imhRejProb_pow_le_kernel_pow_singleton (ν : Measure E) [SFinite ν]
    {πDens pDens : E → ℝ} (hπ : Measurable πDens) (hp : Measurable pDens)
    (hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1) (n : ℕ) (x : E) :
    (imhRejProb ν πDens pDens x) ^ n ≤ ((imhKernel ν πDens pDens ^ n) x).real {x} := by
  have : IsMarkovKernel (imhKernel ν πDens pDens) := isMarkovKernel_imhKernel ν hπ hp hp_int
  let P : Kernel E E := imhKernel ν πDens pDens
  have hstep : ∀ k : ℕ, ENNReal.ofReal (imhRejProb ν πDens pDens x) ^ k ≤ ((P ^ k) x) {x} := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, pow_zero, Kernel.one_def, Kernel.id_apply,
        Measure.dirac_apply_of_mem (mem_singleton x)]
    | succ k ih =>
      rw [pow_succ, Nat.add_comm k 1]
      let T : Set E := toMeasurable ((P ^ (1 + k)) x) {x}
      have hTm : MeasurableSet T := measurableSet_toMeasurable ((P ^ (1 + k)) x) {x}
      have heq : ((P ^ (1 + k)) x) T = ((P ^ (1 + k)) x) {x} := measure_toMeasurable {x}
      have hlint : ((P ^ (1 + k)) x) T = ∫⁻ y, (P ^ k) y T ∂(P x) := by
        rw [Kernel.pow_add_apply_eq_lintegral P 1 k x hTm, pow_one]
      have hpt : ENNReal.ofReal (imhRejProb ν πDens pDens x) *
          ENNReal.ofReal (imhRejProb ν πDens pDens x) ^ k ≤
          ∫⁻ y, (P ^ k) y T ∂(P x) := by
        have hsing : ENNReal.ofReal (imhRejProb ν πDens pDens x) *
            ENNReal.ofReal (imhRejProb ν πDens pDens x) ^ k ≤
            (P x) {x} * (P ^ k) x T :=
          mul_le_mul' (by
            let S0 : Set E := toMeasurable (P x) {x}
            have hS0m : MeasurableSet S0 := measurableSet_toMeasurable (P x) {x}
            have hxS0 : x ∈ S0 := subset_toMeasurable (P x) {x} (mem_singleton x)
            calc ENNReal.ofReal (imhRejProb ν πDens pDens x)
              _ ≤ P x S0 := ofReal_imhRejProb_le_imhKernel_apply ν hπ hp hp_int x hS0m hxS0
              _ = P x {x} := measure_toMeasurable {x})
            (ih.trans (measure_mono (subset_toMeasurable ((P ^ (1 + k)) x) {x})))
        refine hsing.trans ?_
        rw [mul_comm, ← lintegral_singleton' ((P ^ k).measurable_coe hTm)]
        exact setLIntegral_le_lintegral {x} _
      rw [← hlint, heq] at hpt
      exact (mul_comm _ _).le.trans hpt
  have htr := ENNReal.toReal_mono (measure_ne_top _ _) (hstep n)
  rwa [ENNReal.toReal_pow, ENNReal.toReal_ofReal (imhRejProb_nonneg ν πDens pDens x),
    ← measureReal_def] at htr

/-- Lower bound on `probTvDist ((imhKernel ν πDens pDens ^ n) x) (imhTarget ν πDens)` whenever
the target measure assigns zero mass to `{x}`. -/
theorem imhRejProb_pow_le_probTvDist_of_target_singleton_eq_zero (ν : Measure E) [SFinite ν]
    {πDens pDens : E → ℝ} (hπ : Measurable πDens) (hp : Measurable pDens)
    (hπ_pos : 0 < ∫⁻ y, ENNReal.ofReal (πDens y) ∂ν)
    (hπ_top : ∫⁻ y, ENNReal.ofReal (πDens y) ∂ν ≠ ⊤)
    (hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1)
    {x : E} (hx0 : imhTarget ν πDens {x} = 0) (n : ℕ) :
    (imhRejProb ν πDens pDens x) ^ n ≤
      probTvDist ((imhKernel ν πDens pDens ^ n) x) (imhTarget ν πDens) := by
  have : IsMarkovKernel (imhKernel ν πDens pDens) := isMarkovKernel_imhKernel ν hπ hp hp_int
  have : IsProbabilityMeasure (imhTarget ν πDens) :=
    isProbabilityMeasure_imhTarget hπ_pos hπ_top
  let P : Kernel E E := imhKernel ν πDens pDens
  let S : Set E := toMeasurable (imhTarget ν πDens) {x}
  have hSm : MeasurableSet S := measurableSet_toMeasurable (imhTarget ν πDens) {x}
  have hxS : {x} ⊆ S := subset_toMeasurable (imhTarget ν πDens) {x}
  have hπS : (imhTarget ν πDens).real S = 0 := by
    rw [Measure.real, measure_toMeasurable, hx0, ENNReal.toReal_zero]
  have hpow : (imhRejProb ν πDens pDens x) ^ n ≤ ((P ^ n) x).real S := by
    refine (imhRejProb_pow_le_kernel_pow_singleton ν hπ hp hp_int n x).trans ?_
    exact measureReal_mono hxS
  have htv := abs_measureReal_sub_le_probTvDist ((P ^ n) x) (imhTarget ν πDens) hSm
  rw [hπS, sub_zero, abs_of_nonneg measureReal_nonneg] at htv
  exact hpow.trans htv

/-- Lower bound (`\label{lem: lower bound}`): when `ν` has zero mass on singletons,
`(imhRejProb ν πDens pDens x) ^ n` is bounded above by
`probTvDist ((imhKernel ν πDens pDens ^ n) x) (imhTarget ν πDens)`. -/
theorem imhRejProb_pow_le_probTvDist (ν : Measure E) [SFinite ν] [NullSingletonClass ν]
    {πDens pDens : E → ℝ} (hπ : Measurable πDens) (hp : Measurable pDens)
    (hπ_int : ∫⁻ y, ENNReal.ofReal (πDens y) ∂ν = 1)
    (hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1) (n : ℕ) (x : E) :
    (imhRejProb ν πDens pDens x) ^ n ≤
      probTvDist ((imhKernel ν πDens pDens ^ n) x) (imhTarget ν πDens) :=
  imhRejProb_pow_le_probTvDist_of_target_singleton_eq_zero ν hπ hp
    (hπ_int ▸ zero_lt_one) (hπ_int ▸ ENNReal.one_ne_top) hp_int
    (imhTarget_singleton_eq_zero ν πDens x) n

end LowerBound

/-! ### 3. Rejection probability formulas (`\label{lem: rejection probability}`) -/

section RejectionProbability

variable {E : Type*} [MeasurableSpace E]

private lemma integrable_pDens {ν : Measure E} {pDens : E → ℝ} (hp : Measurable pDens)
    (hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1) (hp_nn : ∀ y, 0 ≤ pDens y) :
    Integrable pDens ν := by
  refine ⟨hp.aestronglyMeasurable, ?_⟩
  have hnorm : (∫⁻ y, ‖pDens y‖ₑ ∂ν) = ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν := by
    refine lintegral_congr fun y ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hp_nn y)]
  rw [HasFiniteIntegral, hnorm, hp_int]
  exact ENNReal.one_lt_top

/-- Integral representation (Eq. 3.5) of `imhRejProb` over the reference measure `ν`. -/
theorem imhRejProb_eq_integral (ν : Measure E) [SFinite ν] {πDens pDens : E → ℝ}
    (hπ : Measurable πDens) (hp : Measurable pDens)
    (hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1)
    (hπ_nn : ∀ y, 0 ≤ πDens y) (hp_nn : ∀ y, 0 ≤ pDens y) (x : E) :
    imhRejProb ν πDens pDens x =
      ∫ y, (1 - if πDens x * pDens y = 0 then 1
        else min 1 ((πDens y * pDens x) / (πDens x * pDens y))) * pDens y ∂ν := by
  let α := mhAcceptProb (ENNReal.ofReal ∘ πDens) (fun _ y ↦ ENNReal.ofReal (pDens y))
  let g : E → ℝ := fun y ↦
    (1 - if πDens x * pDens y = 0 then 1
      else min 1 ((πDens y * pDens x) / (πDens x * pDens y))) * pDens y
  have hα_meas : Measurable (α x) :=
    (measurable_uncurry_mhAcceptProb (measurable_ofReal_comp hπ)
      (measurable_uncurry_indep hp)).of_uncurry_left
  have hα_le : ∀ y, α x y ≤ 1 := fun y ↦ mhAcceptProb_le_one _ _ x y
  have hg_nn : ∀ y, 0 ≤ g y := fun y ↦ by
    refine mul_nonneg ?_ (hp_nn y)
    split_ifs with h0
    · linarith
    · exact sub_nonneg.mpr (min_le_left 1 _)
  have hg_le_p : ∀ y, ‖g y‖ ≤ pDens y := fun y ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn y)]
    refine mul_le_of_le_one_left (hp_nn y) ?_
    split_ifs with h0
    · norm_num
    · have hnonneg : 0 ≤ (πDens y * pDens x) / (πDens x * pDens y) :=
        div_nonneg (mul_nonneg (hπ_nn y) (hp_nn x)) (mul_nonneg (hπ_nn x) (hp_nn y))
      linarith [le_min zero_le_one hnonneg]
  have hg_meas : Measurable g := by
    have hmul1 : Measurable (fun y ↦ πDens x * pDens y) := measurable_const.mul hp
    have hmul2 : Measurable (fun y ↦ πDens y * pDens x) := hπ.mul measurable_const
    have hite : Measurable (fun y ↦ if πDens x * pDens y = 0 then (1 : ℝ)
        else min 1 ((πDens y * pDens x) / (πDens x * pDens y))) :=
      Measurable.ite (hmul1 (measurableSet_singleton 0)) measurable_const
        (measurable_const.min (hmul2.div hmul1))
    exact (measurable_const.sub hite).mul hp
  have hg_int : Integrable g ν :=
    (integrable_pDens hp hp_int hp_nn).mono' hg_meas.aestronglyMeasurable
      (Eventually.of_forall hg_le_p)
  have hof_eq : ∀ y, ENNReal.ofReal (g y) = ENNReal.ofReal (pDens y) * (1 - α x y) := by
    intro y
    have hα_real : (α x y).toReal =
        if πDens x * pDens y = 0 then 1
        else min 1 ((πDens y * pDens x) / (πDens x * pDens y)) :=
      mhAcceptProb_ofReal_toReal (hπ_nn x) (hπ_nn y) (hp_nn y) (hp_nn x)
    have hsub_nn : 0 ≤ 1 - (α x y).toReal := sub_nonneg.mpr (by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hα_le y))
    rw [show g y = (1 - (α x y).toReal) * pDens y by simp [g, hα_real],
      ENNReal.ofReal_mul hsub_nn, mul_comm, ENNReal.ofReal_sub 1 ENNReal.toReal_nonneg,
      ENNReal.ofReal_one, ENNReal.ofReal_toReal (mhAcceptProb_ne_top _ _ x y)]
  have hlint : imhRejProb ν πDens pDens x = (∫⁻ y, ENNReal.ofReal (g y) ∂ν).toReal := by
    rw [imhRejProb_def, acceptRejectRejectionProb_apply,
      proposalDensityKernel_apply ν (measurable_uncurry_indep hp) x]
    have hwd : (∫⁻ θ', (1 - α x θ') ∂(ν.withDensity fun y ↦ ENNReal.ofReal (pDens y))) =
        ∫⁻ y, ENNReal.ofReal (pDens y) * (1 - α x y) ∂ν :=
      lintegral_withDensity_eq_lintegral_mul ν (measurable_ofReal_comp hp)
        (measurable_const.sub hα_meas)
    change (∫⁻ θ', (1 - α x θ') ∂(ν.withDensity fun y ↦ ENNReal.ofReal (pDens y))).toReal =
      (∫⁻ y, ENNReal.ofReal (g y) ∂ν).toReal
    rw [hwd]
    congr 1
    exact lintegral_congr fun y ↦ (hof_eq y).symm
  rw [hlint, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg_nn)
    hg_meas.aestronglyMeasurable]

/-- Weight-ratio integral representation (Eq. 3.5) of `imhRejProb` when `0 < πDens x`. -/
theorem imhRejProb_eq_integral_weight_of_pos (ν : Measure E) [SFinite ν] {πDens pDens : E → ℝ}
    (hπ : Measurable πDens) (hp : Measurable pDens)
    (hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1)
    (hπ_nn : ∀ y, 0 ≤ πDens y) (hp_nn : ∀ y, 0 ≤ pDens y)
    {x : E} (hxπ : 0 < πDens x) :
    imhRejProb ν πDens pDens x =
      ∫ y, (1 - min (imhWeight πDens pDens y / imhWeight πDens pDens x) 1) * pDens y ∂ν := by
  rw [imhRejProb_eq_integral ν hπ hp hp_int hπ_nn hp_nn x]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  rcases eq_or_lt_of_le (hp_nn y) with hy0 | hyp
  · simp [← hy0]
  · have hmul_pos : 0 < πDens x * pDens y := mul_pos hxπ hyp
    dsimp only
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmul_pos.ne', min_comm]
    congr 2
    rw [imhWeight_apply, imhWeight_apply]
    field_simp [hxπ.ne', hyp.ne']

/-- Exact sublevel decomposition (Eq. 3.6) of `imhRejProb` when `0 < πDens x` and `0 < pDens x`:
`R(x) = 1 - π(C(w(x))) / w(x) - P_prop(C(w(x))ᶜ)`. -/
theorem imhRejProb_eq_sub_sub_of_pos (ν : Measure E) [SFinite ν] {πDens pDens : E → ℝ}
    (hπ : Measurable πDens) (hp : Measurable pDens)
    (hπ_int : ∫⁻ y, ENNReal.ofReal (πDens y) ∂ν = 1)
    (hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1)
    (hπ_nn : ∀ y, 0 ≤ πDens y) (hp_nn : ∀ y, 0 ≤ pDens y)
    (hsupp : ∀ y, pDens y = 0 → πDens y = 0)
    {x : E} (hxπ : 0 < πDens x) (hxp : 0 < pDens x) :
    imhRejProb ν πDens pDens x =
      1 - (imhTarget ν πDens).real (imhSublevel πDens pDens (imhWeight πDens pDens x)) /
        imhWeight πDens pDens x -
      (imhProposal ν pDens).real (imhSublevel πDens pDens (imhWeight πDens pDens x))ᶜ := by
  let C : Set E := imhSublevel πDens pDens (imhWeight πDens pDens x)
  have hCm : MeasurableSet C := measurableSet_imhSublevel hπ hp _
  have hw_pos : 0 < imhWeight πDens pDens x := div_pos hxπ hxp
  have hp_int' : Integrable pDens ν := integrable_pDens hp hp_int hp_nn
  have hπ_int' : Integrable πDens ν := integrable_pDens hπ hπ_int hπ_nn
  have hsplit_p : (∫ y in C, pDens y ∂ν) + ∫ y in Cᶜ, pDens y ∂ν = 1 := by
    rw [integral_add_compl hCm hp_int',
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hp_nn) hp.aestronglyMeasurable,
      hp_int, ENNReal.toReal_one]
  have hprop_real : (imhProposal ν pDens).real Cᶜ = ∫ y in Cᶜ, pDens y ∂ν := by
    rw [imhProposal_real_apply ν pDens hCm.compl, hp_int, ENNReal.toReal_one, div_one,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hp_nn) hp.aestronglyMeasurable]
  have htarg_real : (imhTarget ν πDens).real C = ∫ y in C, πDens y ∂ν := by
    rw [imhTarget_real_apply ν πDens hCm, hπ_int, ENNReal.toReal_one, div_one,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hπ_nn) hπ.aestronglyMeasurable]
  let f : E → ℝ := fun y ↦ (1 - min (imhWeight πDens pDens y / imhWeight πDens pDens x) 1) * pDens y
  have hf_int : Integrable f ν := by
    refine hp_int'.mono' (((measurable_const.sub ((hπ.div hp).div_const _ |>.min
      measurable_const)).mul hp).aestronglyMeasurable) (Eventually.of_forall fun y ↦ ?_)
    have hnn : 0 ≤ f y := mul_nonneg (sub_nonneg.mpr (min_le_right _ 1)) (hp_nn y)
    have hle1 : 1 - min (imhWeight πDens pDens y / imhWeight πDens pDens x) 1 ≤ 1 := by
      have hmin_nn : 0 ≤ min (imhWeight πDens pDens y / imhWeight πDens pDens x) 1 :=
        le_min (div_nonneg (imhWeight_nonneg (hπ_nn y) (hp_nn y)) hw_pos.le) zero_le_one
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact mul_le_of_le_one_left (hp_nn y) hle1
  have hf_C : ∫ y in C, f y ∂ν = (∫ y in C, pDens y ∂ν) - (∫ y in C, πDens y ∂ν) /
      imhWeight πDens pDens x := by
    have hcongr : EqOn f (fun y ↦ pDens y - πDens y / imhWeight πDens pDens x) C := by
      intro y hy
      have hy_le : imhWeight πDens pDens y ≤ imhWeight πDens pDens x := hy
      have hdiv_le : imhWeight πDens pDens y / imhWeight πDens pDens x ≤ 1 :=
        (div_le_one hw_pos).mpr hy_le
      have hpw : pDens y * imhWeight πDens pDens y = πDens y := by
        rcases eq_or_lt_of_le (hp_nn y) with hy0 | hyp
        · rw [← hy0, zero_mul, hsupp y hy0.symm]
        · rw [imhWeight_apply, mul_div_cancel₀ _ hyp.ne']
      calc f y
        _ = (1 - imhWeight πDens pDens y / imhWeight πDens pDens x) * pDens y := by
          simp only [f, min_eq_left hdiv_le]
        _ = pDens y - (pDens y * imhWeight πDens pDens y) / imhWeight πDens pDens x := by ring
        _ = pDens y - πDens y / imhWeight πDens pDens x := by rw [hpw]
    rw [setIntegral_congr_fun hCm hcongr,
      integral_sub hp_int'.integrableOn (hπ_int'.div_const _).integrableOn, integral_div]
  have hf_Cc : ∫ y in Cᶜ, f y ∂ν = 0 := by
    have hcongr : EqOn f (fun _ ↦ 0) Cᶜ := by
      intro y hy
      have hy_gt : imhWeight πDens pDens x < imhWeight πDens pDens y := not_le.mp hy
      have hdiv_ge : 1 ≤ imhWeight πDens pDens y / imhWeight πDens pDens x :=
        (one_le_div hw_pos).mpr hy_gt.le
      dsimp only [f]
      rw [min_eq_right hdiv_ge, sub_self, zero_mul]
    rw [setIntegral_congr_fun hCm.compl hcongr, integral_zero]
  rw [imhRejProb_eq_integral_weight_of_pos ν hπ hp hp_int hπ_nn hp_nn hxπ,
    ← integral_add_compl hCm hf_int, hf_C, hf_Cc, add_zero, htarg_real, hprop_real]
  linarith

/-- Pointwise lower bound `1 - 1 / w(x) ≤ imhRejProb ν πDens pDens x` whenever `0 < πDens x` and
`0 < pDens x`. -/
theorem one_sub_inv_imhWeight_le_imhRejProb (ν : Measure E) [SFinite ν] {πDens pDens : E → ℝ}
    (hπ : Measurable πDens) (hp : Measurable pDens)
    (hπ_int : ∫⁻ y, ENNReal.ofReal (πDens y) ∂ν = 1)
    (hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1)
    (hπ_nn : ∀ y, 0 ≤ πDens y) (hp_nn : ∀ y, 0 ≤ pDens y)
    {x : E} (hxπ : 0 < πDens x) (hxp : 0 < pDens x) :
    1 - 1 / imhWeight πDens pDens x ≤ imhRejProb ν πDens pDens x := by
  have hw_pos : 0 < imhWeight πDens pDens x := div_pos hxπ hxp
  have hp_int' : Integrable pDens ν := integrable_pDens hp hp_int hp_nn
  have hπ_int' : Integrable πDens ν := integrable_pDens hπ hπ_int hπ_nn
  have hp1 : ∫ y, pDens y ∂ν = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hp_nn) hp.aestronglyMeasurable,
      hp_int, ENNReal.toReal_one]
  have hπ1 : ∫ y, πDens y ∂ν = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hπ_nn) hπ.aestronglyMeasurable,
      hπ_int, ENNReal.toReal_one]
  let g : E → ℝ := fun y ↦ pDens y - πDens y / imhWeight πDens pDens x
  let f : E → ℝ := fun y ↦ (1 - min (imhWeight πDens pDens y / imhWeight πDens pDens x) 1) * pDens y
  have hg_int : Integrable g ν := hp_int'.sub (hπ_int'.div_const _)
  have hf_int : Integrable f ν := by
    refine hp_int'.mono' (((measurable_const.sub ((hπ.div hp).div_const _ |>.min
      measurable_const)).mul hp).aestronglyMeasurable) (Eventually.of_forall fun y ↦ ?_)
    have hnn : 0 ≤ f y := mul_nonneg (sub_nonneg.mpr (min_le_right _ 1)) (hp_nn y)
    have hmin_nn : 0 ≤ min (imhWeight πDens pDens y / imhWeight πDens pDens x) 1 :=
      le_min (div_nonneg (imhWeight_nonneg (hπ_nn y) (hp_nn y)) hw_pos.le) zero_le_one
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact mul_le_of_le_one_left (hp_nn y) (by linarith)
  have hle : ∀ y, g y ≤ f y := by
    intro y
    rcases eq_or_lt_of_le (hp_nn y) with hy0 | hyp
    · have hf0 : f y = 0 := by simp [f, ← hy0]
      have hg0 : g y ≤ 0 := by
        simp only [g, ← hy0, zero_sub, neg_nonpos]
        exact div_nonneg (hπ_nn y) hw_pos.le
      linarith
    · have hpw : pDens y * imhWeight πDens pDens y = πDens y := by
        rw [imhWeight_apply, mul_div_cancel₀ _ hyp.ne']
      calc g y
        _ = (1 - imhWeight πDens pDens y / imhWeight πDens pDens x) * pDens y := by
          simp only [g]; rw [← hpw]; ring
        _ ≤ f y := mul_le_mul_of_nonneg_right (sub_le_sub_left (min_le_left _ 1) 1) (hp_nn y)
  have hint_le : ∫ y, g y ∂ν ≤ ∫ y, f y ∂ν := integral_mono hg_int hf_int hle
  have hg_val : ∫ y, g y ∂ν = 1 - 1 / imhWeight πDens pDens x := by
    rw [integral_sub hp_int' (hπ_int'.div_const _), integral_div, hp1, hπ1]
  rw [imhRejProb_eq_integral_weight_of_pos ν hπ hp hp_int hπ_nn hp_nn hxπ]
  linarith

/-- Uniform upper bound `imhRejProb ν πDens pDens x ≤ 1 - 1 / imhWeightSup πDens pDens` valid at
every state `x : E` whenever the importance weight is uniformly bounded above. -/
theorem imhRejProb_le_one_sub_inv_imhWeightSup (ν : Measure E) [SFinite ν]
    {πDens pDens : E → ℝ} (hπ : Measurable πDens) (hp : Measurable pDens)
    (hπ_int : ∫⁻ y, ENNReal.ofReal (πDens y) ∂ν = 1)
    (hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1)
    (hπ_nn : ∀ y, 0 ≤ πDens y) (hp_nn : ∀ y, 0 ≤ pDens y)
    (hsupp : ∀ y, pDens y = 0 → πDens y = 0)
    (hbdd : BddAbove (Set.range (imhWeight πDens pDens))) (x : E) :
    imhRejProb ν πDens pDens x ≤ 1 - 1 / imhWeightSup πDens pDens := by
  let wStar := imhWeightSup πDens pDens
  have hw_ge : 1 ≤ wStar := one_le_imhWeightSup hπ_int hp_int hπ_nn hp_nn hsupp hbdd
  have hw_pos : 0 < wStar := zero_lt_one.trans_le hw_ge
  have hr_nn : 0 ≤ 1 - 1 / wStar := sub_nonneg.mpr ((div_le_one hw_pos).mpr hw_ge)
  rcases eq_or_lt_of_le (hπ_nn x) with hxπ0 | hxπ_pos
  · rw [imhRejProb_eq_integral ν hπ hp hp_int hπ_nn hp_nn x]
    have hzero : ∫ y, (1 - if πDens x * pDens y = 0 then (1 : ℝ)
        else min 1 ((πDens y * pDens x) / (πDens x * pDens y))) * pDens y ∂ν = 0 := by
      simp [← hxπ0]
    rw [hzero]
    exact hr_nn
  · have hxp_pos : 0 < pDens x := by
      rcases eq_or_lt_of_le (hp_nn x) with h0 | hpos
      · exact absurd (hsupp x h0.symm) hxπ_pos.ne'
      · exact hpos
    have hwx_pos : 0 < imhWeight πDens pDens x := div_pos hxπ_pos hxp_pos
    have hwx_le : imhWeight πDens pDens x ≤ wStar := le_imhWeightSup hbdd x
    have hp_int' : Integrable pDens ν := integrable_pDens hp hp_int hp_nn
    have hπ_int' : Integrable πDens ν := integrable_pDens hπ hπ_int hπ_nn
    have hp1 : ∫ y, pDens y ∂ν = 1 := by
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hp_nn) hp.aestronglyMeasurable,
        hp_int, ENNReal.toReal_one]
    have hπ1 : ∫ y, πDens y ∂ν = 1 := by
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hπ_nn) hπ.aestronglyMeasurable,
        hπ_int, ENNReal.toReal_one]
    let f : E → ℝ := fun y ↦
      (1 - min (imhWeight πDens pDens y / imhWeight πDens pDens x) 1) * pDens y
    let g : E → ℝ := fun y ↦ pDens y - πDens y / wStar
    have hg_int : Integrable g ν := hp_int'.sub (hπ_int'.div_const _)
    have hf_int : Integrable f ν := by
      refine hp_int'.mono' (((measurable_const.sub ((hπ.div hp).div_const _ |>.min
        measurable_const)).mul hp).aestronglyMeasurable) (Eventually.of_forall fun y ↦ ?_)
      have hnn : 0 ≤ f y := mul_nonneg (sub_nonneg.mpr (min_le_right _ 1)) (hp_nn y)
      have hmin_nn : 0 ≤ min (imhWeight πDens pDens y / imhWeight πDens pDens x) 1 :=
        le_min (div_nonneg (imhWeight_nonneg (hπ_nn y) (hp_nn y)) hwx_pos.le) zero_le_one
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      exact mul_le_of_le_one_left (hp_nn y) (by linarith)
    have hle : ∀ y, f y ≤ g y := by
      intro y
      rcases eq_or_lt_of_le (hp_nn y) with hy0 | hyp
      · simp [f, g, ← hy0, hsupp y hy0.symm]
      · have hwy_nn : 0 ≤ imhWeight πDens pDens y := imhWeight_nonneg (hπ_nn y) hyp.le
        have hwy_le : imhWeight πDens pDens y ≤ wStar := le_imhWeightSup hbdd y
        have hdiv_le_one : imhWeight πDens pDens y / wStar ≤ 1 := (div_le_one hw_pos).mpr hwy_le
        have hdiv_le_div : imhWeight πDens pDens y / wStar ≤
            imhWeight πDens pDens y / imhWeight πDens pDens x :=
          div_le_div_of_nonneg_left hwy_nn hwx_pos hwx_le
        have hle_min : imhWeight πDens pDens y / wStar ≤
            min (imhWeight πDens pDens y / imhWeight πDens pDens x) 1 :=
          le_min hdiv_le_div hdiv_le_one
        have hpw : pDens y * imhWeight πDens pDens y = πDens y := by
          rw [imhWeight_apply, mul_div_cancel₀ _ hyp.ne']
        calc f y
          _ ≤ (1 - imhWeight πDens pDens y / wStar) * pDens y :=
            mul_le_mul_of_nonneg_right (sub_le_sub_left hle_min 1) hyp.le
          _ = pDens y - (pDens y * imhWeight πDens pDens y) / wStar := by ring
          _ = g y := by rw [hpw]
    have hint_le : ∫ y, f y ∂ν ≤ ∫ y, g y ∂ν := integral_mono hf_int hg_int hle
    have hg_val : ∫ y, g y ∂ν = 1 - 1 / wStar := by
      rw [integral_sub hp_int' (hπ_int'.div_const _), integral_div, hp1, hπ1]
    rw [imhRejProb_eq_integral_weight_of_pos ν hπ hp hp_int hπ_nn hp_nn hxπ_pos]
    linarith

/-- Whenever the importance weight is uniformly bounded above, the IMH rejection probability is
strictly less than `1` at every state `x : E`. -/
theorem imhRejProb_lt_one (ν : Measure E) [SFinite ν]
    {πDens pDens : E → ℝ} (hπ : Measurable πDens) (hp : Measurable pDens)
    (hπ_int : ∫⁻ y, ENNReal.ofReal (πDens y) ∂ν = 1)
    (hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1)
    (hπ_nn : ∀ y, 0 ≤ πDens y) (hp_nn : ∀ y, 0 ≤ pDens y)
    (hsupp : ∀ y, pDens y = 0 → πDens y = 0)
    (hbdd : BddAbove (Set.range (imhWeight πDens pDens))) (x : E) :
    imhRejProb ν πDens pDens x < 1 := by
  have hw_pos : 0 < imhWeightSup πDens pDens :=
    zero_lt_one.trans_le (one_le_imhWeightSup hπ_int hp_int hπ_nn hp_nn hsupp hbdd)
  have hle := imhRejProb_le_one_sub_inv_imhWeightSup ν hπ hp hπ_int hp_int hπ_nn hp_nn hsupp hbdd x
  linarith [div_pos zero_lt_one hw_pos]

/-- Rejection probability at a maximizer `xStar` of `imhWeight` (Eq. 3.7):
`imhRejProb ν πDens pDens xStar = 1 - 1 / imhWeightSup πDens pDens`. -/
theorem imhRejProb_eq_one_sub_inv_of_eq_imhWeightSup (ν : Measure E) [SFinite ν]
    {πDens pDens : E → ℝ} (hπ : Measurable πDens) (hp : Measurable pDens)
    (hπ_int : ∫⁻ y, ENNReal.ofReal (πDens y) ∂ν = 1)
    (hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1)
    (hπ_nn : ∀ y, 0 ≤ πDens y) (hp_nn : ∀ y, 0 ≤ pDens y)
    (hsupp : ∀ y, pDens y = 0 → πDens y = 0)
    (hbdd : BddAbove (Set.range (imhWeight πDens pDens)))
    {xStar : E} (hxStar : imhWeight πDens pDens xStar = imhWeightSup πDens pDens) :
    imhRejProb ν πDens pDens xStar = 1 - 1 / imhWeightSup πDens pDens := by
  have hw_ge_one : 1 ≤ imhWeightSup πDens pDens :=
    one_le_imhWeightSup hπ_int hp_int hπ_nn hp_nn hsupp hbdd
  have hw_pos : 0 < imhWeight πDens pDens xStar := by linarith
  have hxp : 0 < pDens xStar := by
    by_contra hle
    have hp0 : pDens xStar = 0 := le_antisymm (not_lt.mp hle) (hp_nn xStar)
    have hw0 : imhWeight πDens pDens xStar = 0 := by simp [imhWeight_apply, hp0]
    linarith
  have hxπ : 0 < πDens xStar := by
    have : imhWeight πDens pDens xStar * pDens xStar = πDens xStar := by
      rw [imhWeight_apply, div_mul_cancel₀ _ hxp.ne']
    nlinarith
  have hsub_univ : imhSublevel πDens pDens (imhWeight πDens pDens xStar) = Set.univ := by
    ext z
    simp only [mem_imhSublevel_iff, mem_univ, iff_true, hxStar]
    exact le_imhWeightSup hbdd z
  have hprob_targ : IsProbabilityMeasure (imhTarget ν πDens) :=
    isProbabilityMeasure_imhTarget_of_eq_one hπ_int
  have hprob_prop : IsProbabilityMeasure (imhProposal ν pDens) :=
    isProbabilityMeasure_imhProposal_of_eq_one hp_int
  rw [imhRejProb_eq_sub_sub_of_pos ν hπ hp hπ_int hp_int hπ_nn hp_nn hsupp hxπ hxp,
    hsub_univ, compl_univ, measureReal_empty, sub_zero, probReal_univ, hxStar]

end RejectionProbability

/-! ### 4. Mengersen–Tweedie minorization, upper bound, and ergodicity equivalence -/

section MengersenTweedie

variable {E : Type*} [MeasurableSpace E]

/-- Doeblin minorization of `imhKernel ν πDens pDens` against `imhTarget ν πDens` with constant
`1 / M` whenever `imhWeight πDens pDens y ≤ M` everywhere (`\label{thm: Mengerson Independence}`
minorization step). -/
theorem satisfiesDoeblinMinorization_imhKernel (ν : Measure E) [SFinite ν]
    {πDens pDens : E → ℝ} (hπ : Measurable πDens) (hp : Measurable pDens)
    (hπ_int : ∫⁻ y, ENNReal.ofReal (πDens y) ∂ν = 1)
    (hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1)
    (hπ_nn : ∀ y, 0 ≤ πDens y) (hp_nn : ∀ y, 0 ≤ pDens y)
    (hsupp : ∀ y, pDens y = 0 → πDens y = 0)
    {M : ℝ} (hw_le : ∀ y, imhWeight πDens pDens y ≤ M) :
    1 ≤ M ∧
      SatisfiesDoeblinMinorization (imhKernel ν πDens pDens) (imhTarget ν πDens) (1 / M) := by
  have hM_ge : 1 ≤ M := one_le_of_forall_imhWeight_le hπ_int hp_int hπ_nn hp_nn hsupp hw_le
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge
  have hdm := satisfiesDoeblinMinorization_mhKernel_independent (μ := ν)
    (p := ENNReal.ofReal ∘ πDens) (g := fun y ↦ ENNReal.ofReal (pDens y))
    (M := ENNReal.ofReal M) (measurable_ofReal_comp hπ) (measurable_ofReal_comp hp)
    hp_int (fun _ ↦ ENNReal.ofReal_ne_top) (ENNReal.ofReal_pos.mpr hM_pos) ENNReal.ofReal_ne_top
    (fun y ↦ by
      rw [Function.comp_apply, ← ENNReal.ofReal_mul hM_pos.le]
      apply ENNReal.ofReal_le_ofReal
      rcases eq_or_lt_of_le (hp_nn y) with hy0 | hyp
      · rw [hsupp y hy0.symm, ← hy0, mul_zero]
      · exact (div_le_iff₀ hyp).mp (hw_le y))
    (hπ_int ▸ zero_lt_one)
  have hπ_int' : (∫⁻ y, (ENNReal.ofReal ∘ πDens) y ∂ν) = 1 := hπ_int
  rw [hπ_int', ← ENNReal.ofReal_one, ← ENNReal.ofReal_div_of_pos hM_pos,
    ENNReal.toReal_ofReal (by positivity)] at hdm
  exact ⟨hM_ge, hdm⟩

/-- Pointwise Doeblin-contraction bound with initial total-variation factor
`probTvDist (Measure.dirac x) (imhTarget ν πDens)`: if `w(y) ≤ M` for all `y`, then
`probTvDist (((imhKernel ν πDens pDens) ^ n) x) (imhTarget ν πDens) ≤`
`(1 - 1 / M) ^ n * probTvDist (Measure.dirac x) (imhTarget ν πDens)`. -/
theorem probTvDist_imhKernel_pow_le_mul_dirac (ν : Measure E) [SigmaFinite ν]
    {πDens pDens : E → ℝ} (hπ : Measurable πDens) (hp : Measurable pDens)
    (hπ_int : ∫⁻ y, ENNReal.ofReal (πDens y) ∂ν = 1)
    (hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1)
    (hπ_nn : ∀ y, 0 ≤ πDens y) (hp_nn : ∀ y, 0 ≤ pDens y)
    (hsupp : ∀ y, pDens y = 0 → πDens y = 0)
    {M : ℝ} (hw_le : ∀ y, imhWeight πDens pDens y ≤ M) (n : ℕ) (x : E) :
    probTvDist (((imhKernel ν πDens pDens) ^ n) x) (imhTarget ν πDens) ≤
      (1 - 1 / M) ^ n * probTvDist (Measure.dirac x) (imhTarget ν πDens) := by
  have : IsMarkovKernel (imhKernel ν πDens pDens) := isMarkovKernel_imhKernel ν hπ hp hp_int
  have : IsProbabilityMeasure (imhTarget ν πDens) :=
    isProbabilityMeasure_imhTarget_of_eq_one hπ_int
  have hinv : (imhKernel ν πDens pDens).Invariant (imhTarget ν πDens) :=
    invariant_imhKernel ν hπ hp hp_int
  obtain ⟨_, hdm⟩ := satisfiesDoeblinMinorization_imhKernel ν hπ hp hπ_int hp_int hπ_nn hp_nn
    hsupp hw_le
  have htv := tvDist_bind_pow_le_of_satisfiesDoeblinMinorization hdm
    (Measure.dirac x) (imhTarget ν πDens) n
  have hbind1 : (Measure.dirac x).bind ((imhKernel ν πDens pDens) ^ n : Kernel E E) =
      ((imhKernel ν πDens pDens) ^ n) x :=
    Measure.dirac_bind ((imhKernel ν πDens pDens ^ n).measurable) x
  have hbind2 : ((imhKernel ν πDens pDens) ^ n : Kernel E E) ∘ₘ (imhTarget ν πDens) =
      imhTarget ν πDens :=
    hinv.pow_comp n
  rw [hbind1] at htv
  change tvDist (((imhKernel ν πDens pDens) ^ n) x)
      (((imhKernel ν πDens pDens) ^ n : Kernel E E) ∘ₘ imhTarget ν πDens) ≤
      (1 - 1 / M) ^ n * tvDist (Measure.dirac x) (imhTarget ν πDens) at htv
  rw [hbind2] at htv
  rw [probTvDist_def, probTvDist_def]
  linarith

/-- Mengersen–Tweedie pointwise upper bound (Theorem 1 part 2, Eq. 3.1): if `w(y) ≤ M` for all `y`,
then `probTvDist (((imhKernel ν πDens pDens) ^ n) x) (imhTarget ν πDens) ≤ (1 - 1 / M) ^ n`. -/
theorem probTvDist_imhKernel_pow_le (ν : Measure E) [SigmaFinite ν]
    {πDens pDens : E → ℝ} (hπ : Measurable πDens) (hp : Measurable pDens)
    (hπ_int : ∫⁻ y, ENNReal.ofReal (πDens y) ∂ν = 1)
    (hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1)
    (hπ_nn : ∀ y, 0 ≤ πDens y) (hp_nn : ∀ y, 0 ≤ pDens y)
    (hsupp : ∀ y, pDens y = 0 → πDens y = 0)
    {M : ℝ} (hw_le : ∀ y, imhWeight πDens pDens y ≤ M) (n : ℕ) (x : E) :
    probTvDist (((imhKernel ν πDens pDens) ^ n) x) (imhTarget ν πDens) ≤ (1 - 1 / M) ^ n := by
  have : IsProbabilityMeasure (imhTarget ν πDens) :=
    isProbabilityMeasure_imhTarget_of_eq_one hπ_int
  have hM_ge : 1 ≤ M := one_le_of_forall_imhWeight_le hπ_int hp_int hπ_nn hp_nn hsupp hw_le
  have hr_nn : 0 ≤ 1 - 1 / M := sub_nonneg.mpr ((div_le_one (zero_lt_one.trans_le hM_ge)).mpr hM_ge)
  exact (probTvDist_imhKernel_pow_le_mul_dirac ν hπ hp hπ_int hp_int hπ_nn hp_nn hsupp hw_le n
    x).trans (mul_le_of_le_one_right (pow_nonneg hr_nn n)
      (probTvDist_le_one (Measure.dirac x) (imhTarget ν πDens)))

/-- Maximal variation distance upper bound (Corollary 1, Eq. 3.3):
`maxVarDist (imhKernel ν πDens pDens) (imhTarget ν πDens) n` is at most
`(1 - 1 / imhWeightSup πDens pDens) ^ n`. -/
theorem maxVarDist_imhKernel_le [TopologicalSpace E] (ν : Measure E) [SigmaFinite ν]
    {πDens pDens : E → ℝ} (hπ : Measurable πDens) (hp : Measurable pDens)
    (hπ_int : ∫⁻ y, ENNReal.ofReal (πDens y) ∂ν = 1)
    (hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1)
    (hπ_nn : ∀ y, 0 ≤ πDens y) (hp_nn : ∀ y, 0 ≤ pDens y)
    (hsupp : ∀ y, pDens y = 0 → πDens y = 0)
    (hbdd : BddAbove (Set.range (imhWeight πDens pDens))) (n : ℕ) :
    maxVarDist (imhKernel ν πDens pDens) (imhTarget ν πDens) n ≤
      (1 - 1 / imhWeightSup πDens pDens) ^ n := by
  have : IsMarkovKernel (imhKernel ν πDens pDens) := isMarkovKernel_imhKernel ν hπ hp hp_int
  have : IsProbabilityMeasure (imhTarget ν πDens) :=
    isProbabilityMeasure_imhTarget_of_eq_one hπ_int
  have hw_ge : 1 ≤ imhWeightSup πDens pDens :=
    one_le_imhWeightSup hπ_int hp_int hπ_nn hp_nn hsupp hbdd
  have hr_nn : 0 ≤ 1 - 1 / imhWeightSup πDens pDens :=
    sub_nonneg.mpr ((div_le_one (lt_of_lt_of_le zero_lt_one hw_ge)).mpr hw_ge)
  exact (maxVarDist_le_iff (pow_nonneg hr_nn n)).mpr fun x _ ↦
    probTvDist_imhKernel_pow_le ν hπ hp hπ_int hp_int hπ_nn hp_nn hsupp
      (le_imhWeightSup hbdd) n x

section Equivalence

variable [TopologicalSpace E] [BorelSpace E]

/-- Three-way Mengersen–Tweedie equivalence (`\label{thm: Mengerson Independence}` part 1):
for continuous densities with `0 < pDens`, `0 ≤ πDens`, unit integrals, an open-positive atomless
$\sigma$-finite reference measure `ν`, the IMH chain is uniformly ergodic iff it is geometrically
ergodic iff `imhWeight πDens pDens` is uniformly bounded above. -/
theorem isUniformlyErgodic_tfae_bddAbove_imhWeight (ν : Measure E) [SigmaFinite ν]
    [ν.IsOpenPosMeasure] [NullSingletonClass ν] {πDens pDens : E → ℝ}
    (hπ_cont : Continuous πDens) (hp_cont : Continuous pDens)
    (hp_pos : ∀ y, 0 < pDens y) (hπ_nn : ∀ y, 0 ≤ πDens y)
    (hπ_int : ∫⁻ y, ENNReal.ofReal (πDens y) ∂ν = 1)
    (hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1) :
    [IsUniformlyErgodic (imhKernel ν πDens pDens) (imhTarget ν πDens),
      IsGeometricallyErgodic (imhKernel ν πDens pDens) (imhTarget ν πDens),
      BddAbove (Set.range (imhWeight πDens pDens))].TFAE := by
  have hπ_meas : Measurable πDens := hπ_cont.measurable
  have hp_meas : Measurable pDens := hp_cont.measurable
  have hsupp : ∀ y, pDens y = 0 → πDens y = 0 := fun y hy ↦ (ne_of_gt (hp_pos y) hy).elim
  have hw_cont : Continuous (imhWeight πDens pDens) :=
    hπ_cont.div hp_cont fun y ↦ (hp_pos y).ne'
  have : IsMarkovKernel (imhKernel ν πDens pDens) :=
    isMarkovKernel_imhKernel ν hπ_meas hp_meas hp_int
  have : IsProbabilityMeasure (imhTarget ν πDens) :=
    isProbabilityMeasure_imhTarget_of_eq_one hπ_int
  tfae_have 1 → 2 := fun h ↦ h.isGeometricallyErgodic
  tfae_have 3 → 1 := by
    intro hbdd
    have hw_ge : 1 ≤ imhWeightSup πDens pDens :=
      one_le_imhWeightSup hπ_int hp_int hπ_nn (fun y ↦ (hp_pos y).le) hsupp hbdd
    let r : ℝ := max (1 / 2 : ℝ) (1 - 1 / imhWeightSup πDens pDens)
    have hr_mem : r ∈ Set.Ioo (0 : ℝ) 1 := by
      refine ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), max_lt (by norm_num) ?_⟩
      have hpos : 0 < 1 / imhWeightSup πDens pDens :=
        div_pos zero_lt_one (lt_of_lt_of_le zero_lt_one hw_ge)
      linarith
    refine isUniformlyErgodic_iff.mpr ⟨1, zero_lt_one, r, hr_mem, fun n x ↦ ?_⟩
    have hle : 1 - 1 / imhWeightSup πDens pDens ≤ r := le_max_right _ _
    have hr0 : 0 ≤ 1 - 1 / imhWeightSup πDens pDens :=
      sub_nonneg.mpr ((div_le_one (lt_of_lt_of_le zero_lt_one hw_ge)).mpr hw_ge)
    refine (probTvDist_imhKernel_pow_le ν hπ_meas hp_meas hπ_int hp_int hπ_nn
      (fun y ↦ (hp_pos y).le) hsupp (le_imhWeightSup hbdd) n x).trans ?_
    rw [one_mul]
    exact pow_le_pow_left₀ hr0 hle n
  tfae_have 2 → 3 := by
    intro hgeo
    by_contra hnot_bdd
    rw [isGeometricallyErgodic_iff] at hgeo
    obtain ⟨r, hr, hae⟩ := hgeo
    let M : ℝ := 2 / (1 - r)
    have h1r : 0 < 1 - r := sub_pos.mpr hr.2
    have hM_gt : 1 < M := by
      rw [lt_div_iff₀ h1r, one_mul]
      linarith [hr.1]
    have hM_pos : 0 < M := zero_lt_one.trans hM_gt
    let U : Set E := {x : E | M < imhWeight πDens pDens x}
    have hU_open : IsOpen U := isOpen_lt continuous_const hw_cont
    have hU_ne : U.Nonempty := by
      rw [not_bddAbove_iff] at hnot_bdd
      obtain ⟨y, hy_mem, hy_gt⟩ := hnot_bdd M
      obtain ⟨x, rfl⟩ := hy_mem
      exact ⟨x, hy_gt⟩
    have hνU : 0 < ν U := hU_open.measure_pos ν hU_ne
    have hπU : 0 < imhTarget ν πDens U := by
      rw [imhTarget_apply ν πDens hU_open.measurableSet, hπ_int, inv_one, one_mul, pos_iff_ne_zero]
      intro hlint0
      change (∫⁻ y, (ENNReal.ofReal ∘ πDens) y ∂(ν.restrict U)) = 0 at hlint0
      rw [lintegral_eq_zero_iff (measurable_ofReal_comp hπ_meas)] at hlint0
      have hae_res : ∀ᵐ y ∂(ν.restrict U), ENNReal.ofReal (πDens y) = 0 := hlint0
      have hae_pos : ∀ᵐ y ∂(ν.restrict U), 0 < πDens y := by
        refine (ae_restrict_mem hU_open.measurableSet).mono fun y hy ↦ ?_
        have hwy : M < πDens y / pDens y := hy
        have hmul : M * pDens y < πDens y := (lt_div_iff₀ (hp_pos y)).mp hwy
        exact (mul_pos hM_pos (hp_pos y)).trans hmul
      have hfalse : ∀ᵐ y ∂(ν.restrict U), False :=
        (hae_res.and hae_pos).mono fun y ⟨h0, hp⟩ ↦ by
          have hle0 : πDens y ≤ 0 := ENNReal.ofReal_eq_zero.mp h0
          linarith
      have hνU0 : ν.restrict U Set.univ = 0 := by
        rw [ae_iff] at hfalse
        simpa using hfalse
      rw [Measure.restrict_apply_univ] at hνU0
      exact hνU.ne' hνU0
    have h_ae_U : ∀ᵐ x ∂((imhTarget ν πDens).restrict U),
        ∃ C > (0 : ℝ), ∀ n : ℕ,
          probTvDist ((imhKernel ν πDens pDens ^ n) x) (imhTarget ν πDens) ≤ C * r ^ n :=
      ae_restrict_of_ae hae
    have hex_x : ∃ x ∈ U, ∃ C > (0 : ℝ), ∀ n : ℕ,
        probTvDist ((imhKernel ν πDens pDens ^ n) x) (imhTarget ν πDens) ≤ C * r ^ n := by
      by_contra hnone
      push Not at hnone
      have hnull : (imhTarget ν πDens).restrict U
          {x | ¬ ∃ C > (0 : ℝ), ∀ n : ℕ,
            probTvDist ((imhKernel ν πDens pDens ^ n) x) (imhTarget ν πDens) ≤ C * r ^ n} = 0 :=
        ae_iff.mp h_ae_U
      have hsub : U ⊆ {x | ¬ ∃ C > (0 : ℝ), ∀ n : ℕ,
          probTvDist ((imhKernel ν πDens pDens ^ n) x) (imhTarget ν πDens) ≤ C * r ^ n} :=
        fun x hx hC ↦ by
          obtain ⟨C, hC0, hb⟩ := hC
          obtain ⟨n, hn⟩ := hnone x hx C hC0
          exact (hb n).not_gt hn
      have hle0 : imhTarget ν πDens U ≤ 0 := by
        calc imhTarget ν πDens U
          _ = (imhTarget ν πDens).restrict U U := by
            rw [Measure.restrict_apply hU_open.measurableSet, inter_self]
          _ ≤ _ := measure_mono hsub
          _ = 0 := hnull
      exact hπU.not_ge hle0
    obtain ⟨x, hxU, C, hC, hbound⟩ := hex_x
    have hxπ : 0 < πDens x := by
      have hmul : M * pDens x < πDens x := (lt_div_iff₀ (hp_pos x)).mp hxU
      exact (mul_pos hM_pos (hp_pos x)).trans hmul
    have hR_gt : (1 + r) / 2 < imhRejProb ν πDens pDens x := by
      have h1M : (1 + r) / 2 = 1 - 1 / M := by
        dsimp [M]
        field_simp [h1r.ne']
        ring
      have hlt_inv : 1 / M > 1 / imhWeight πDens pDens x :=
        div_lt_div_of_pos_left zero_lt_one hM_pos hxU
      have hle_R := one_sub_inv_imhWeight_le_imhRejProb ν hπ_meas hp_meas hπ_int hp_int
        hπ_nn (fun y ↦ (hp_pos y).le) hxπ (hp_pos x)
      linarith
    have hpow_le : ∀ n : ℕ, ((1 + r) / 2) ^ n ≤ C * r ^ n := fun n ↦ by
      have h1 : ((1 + r) / 2) ^ n ≤ (imhRejProb ν πDens pDens x) ^ n :=
        pow_le_pow_left₀ (by linarith [hr.1]) hR_gt.le n
      have h2 := imhRejProb_pow_le_probTvDist ν hπ_meas hp_meas hπ_int hp_int n x
      exact h1.trans (h2.trans (hbound n))
    have hmid_pos : 0 < (1 + r) / 2 := by linarith [hr.1]
    have hratio : r / ((1 + r) / 2) < 1 := by
      rw [div_lt_one hmid_pos]
      linarith [hr.2]
    have htend : Tendsto (fun n : ℕ ↦ C * (r / ((1 + r) / 2)) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (div_nonneg hr.1.le hmid_pos.le) hratio).const_mul C
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) (1 / 2) (by norm_num)
    have hN' := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC.le (pow_nonneg
      (div_nonneg hr.1.le hmid_pos.le) N))] at hN'
    have h1le : 1 ≤ C * (r / ((1 + r) / 2)) ^ N := by
      have hpow := hpow_le N
      have hdiv : C * (r / ((1 + r) / 2)) ^ N = (C * r ^ N) / ((1 + r) / 2) ^ N := by
        rw [div_pow, mul_div_assoc']
      rw [hdiv, one_le_div (pow_pos hmid_pos N)]
      exact hpow
    linarith
  tfae_finish

/-- Equivalence of uniform ergodicity and bounded importance weights for IMH. -/
theorem isUniformlyErgodic_imhKernel_iff_bddAbove_imhWeight (ν : Measure E) [SigmaFinite ν]
    [ν.IsOpenPosMeasure] [NullSingletonClass ν] {πDens pDens : E → ℝ}
    (hπ_cont : Continuous πDens) (hp_cont : Continuous pDens)
    (hp_pos : ∀ y, 0 < pDens y) (hπ_nn : ∀ y, 0 ≤ πDens y)
    (hπ_int : ∫⁻ y, ENNReal.ofReal (πDens y) ∂ν = 1)
    (hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1) :
    IsUniformlyErgodic (imhKernel ν πDens pDens) (imhTarget ν πDens) ↔
      BddAbove (Set.range (imhWeight πDens pDens)) :=
  (isUniformlyErgodic_tfae_bddAbove_imhWeight ν hπ_cont hp_cont hp_pos hπ_nn hπ_int hp_int).out 1 3

/-- Equivalence of geometric ergodicity and bounded importance weights for IMH. -/
theorem isGeometricallyErgodic_imhKernel_iff_bddAbove_imhWeight (ν : Measure E) [SigmaFinite ν]
    [ν.IsOpenPosMeasure] [NullSingletonClass ν] {πDens pDens : E → ℝ}
    (hπ_cont : Continuous πDens) (hp_cont : Continuous pDens)
    (hp_pos : ∀ y, 0 < pDens y) (hπ_nn : ∀ y, 0 ≤ πDens y)
    (hπ_int : ∫⁻ y, ENNReal.ofReal (πDens y) ∂ν = 1)
    (hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1) :
    IsGeometricallyErgodic (imhKernel ν πDens pDens) (imhTarget ν πDens) ↔
      BddAbove (Set.range (imhWeight πDens pDens)) :=
  (isUniformlyErgodic_tfae_bddAbove_imhWeight ν hπ_cont hp_cont hp_pos hπ_nn hπ_int hp_int).out 2 3

/-- Equivalence of uniform ergodicity and geometric ergodicity for IMH. -/
theorem isUniformlyErgodic_imhKernel_iff_isGeometricallyErgodic (ν : Measure E) [SigmaFinite ν]
    [ν.IsOpenPosMeasure] [NullSingletonClass ν] {πDens pDens : E → ℝ}
    (hπ_cont : Continuous πDens) (hp_cont : Continuous pDens)
    (hp_pos : ∀ y, 0 < pDens y) (hπ_nn : ∀ y, 0 ≤ πDens y)
    (hπ_int : ∫⁻ y, ENNReal.ofReal (πDens y) ∂ν = 1)
    (hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1) :
    IsUniformlyErgodic (imhKernel ν πDens pDens) (imhTarget ν πDens) ↔
      IsGeometricallyErgodic (imhKernel ν πDens pDens) (imhTarget ν πDens) :=
  (isUniformlyErgodic_tfae_bddAbove_imhWeight ν hπ_cont hp_cont hp_pos hπ_nn hπ_int hp_int).out 1 2

end Equivalence

end MengersenTweedie

end Papers.arxiv_2008_02455
