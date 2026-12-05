module

/- Source paper attribution (adapted work):
Title: Exact Convergence Rate Analysis of the Independent Metropolis-Hastings Algorithms
Authors: Guanyang Wang
Source: arXiv:2008.02455, https://arxiv.org/abs/2008.02455
Copyright: Copyright (c) 2020 Guanyang Wang
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original author does not endorse this adapted work.
See README.md. -/

public import PaperLib.Probability.MonteCarlo.MetropolisMinorization.RandomWalk
public import Papers.arxiv_2008_02455.Preliminaries
public import TauCeti.Probability.Distributions.Cauchy.Basic

/-!
# Connections with Random-Walk Metropolis–Hastings Algorithms

This module formalizes Section 5 (`\label{sec: connections}`) of Guanyang Wang, *Exact Convergence
Rate Analysis of the Independent Metropolis-Hastings Algorithms* (`arXiv:2008.02455`):

1. **Rejection-probability lower bound and obstruction to geometric ergodicity
   (`\label{cor: rejection probability bounded}`)**:
   For any accept–reject kernel $P = K_{\mathrm{AR}}(Q, \alpha)$ with Markov proposal $Q$ and
   jointly measurable $0 \le \alpha \le 1$, if $\pi(\{x\}) = 0$ then
   $R(x)^n \le d_{\mathrm{TV}}(P^n(x, \cdot), \pi)$. Consequently, when $\pi$ is a probability
   measure with $\pi(\{x\}) = 0$ for all $x$ and $\mathrm{ess\,sup}_\pi R = 1$, $P$ is not
   geometrically ergodic with respect to $\pi$.
2. **Cauchy RWMH counterexample to the Atchadé–Perron conjecture (`\label{thm:counterexample}`)**:
   For `cauchyTargetDens` (standard Cauchy target `cauchyMeasure 0 1`) and step half-width
   $\delta = 1$, `rwRejProb 1 cauchyTargetDens 0 = 1 - Real.pi / 4` and `rwRejProb 1
   cauchyTargetDens x ≤ 9 / 13` for all $x \in \mathbb{R}$ (so $\mathrm{ess\,sup} R < 1$), yet
   $d_{\mathrm{TV}}(P^n(x_0, \cdot), \pi) \ge (2\pi(|x_0| + n + 1))^{-1}$ via interval support
   propagation, so the chain is not geometrically ergodic.
3. **State-dependent convergence rates for uniform-target RWMH (`\label{eg: different rates}`)**:
   For `unifBoxDens` (`uniformMeasure (-1) 1`) and $1 \le \delta < 2$, starting in $[1 - \delta,
   \delta - 1]$ yields exact mixing $d_{\mathrm{TV}}(P^n(x_0, \cdot), \pi) = (1 - \delta^{-1})^n$
   and `HasConvRate` equal to $1 - \delta^{-1} < 1/2$, whereas starting at $y_0 \in [-1, 1]$
   with $|y_0| > \delta - 1$ satisfies $R(y_0) = (\delta - 1 + |y_0|) / (2\delta) > 1 - \delta^{-1}$
   and at $y_0 = \pm 1$ gives $1 / 2 \le \mathrm{convRateLower}(P, \pi, y_0)$.

## Main declarations

- **General rejection lower bound and non-ergodicity**:
  `Papers.«arxiv-2008.02455».acceptRejectRejProb`, `Papers.«arxiv-2008.02455».essSupRejProb`,
  `Papers.«arxiv-2008.02455».acceptRejectRejProb_pow_le_probTvDist`,
  `Papers.«arxiv-2008.02455».not_isGeometricallyErgodic_of_forall_not_ae_le`,
  `Papers.«arxiv-2008.02455».not_isGeometricallyErgodic_of_essSupRejProb_eq_one`,
  `Papers.«arxiv-2008.02455».rwRejProb`, `Papers.«arxiv-2008.02455».rwRejProb_eq_one_sub_integral`,
  `Papers.«arxiv-2008.02455».rwRejProb_pow_le_probTvDist`.
- **Cauchy RWMH counterexample**: `Papers.«arxiv-2008.02455».cauchyTargetDens`,
  `Papers.«arxiv-2008.02455».normalizedDensityMeasure_cauchyTargetDens`,
  `Papers.«arxiv-2008.02455».isMarkovKernel_rwMetropolisKernel_cauchyTargetDens`,
  `Papers.«arxiv-2008.02455».invariant_rwMetropolisKernel_cauchyTargetDens`,
  `Papers.«arxiv-2008.02455».rwRejProb_cauchyTargetDens_zero`,
  `Papers.«arxiv-2008.02455».rwRejProb_cauchyTargetDens_le`,
  `Papers.«arxiv-2008.02455».rwRejProb_cauchyTargetDens_lt_one`,
  `Papers.«arxiv-2008.02455».essSupRejProb_cauchyTargetDens_lt_one`,
  `Papers.«arxiv-2008.02455».one_div_le_probTvDist_rwMetropolisKernel_cauchyTargetDens`,
  `Papers.«arxiv-2008.02455».not_isGeometricallyErgodic_rwMetropolisKernel_cauchyTargetDens`,
  `Papers.«arxiv-2008.02455».rwMetropolisKernel_cauchyTargetDens_counterexample`.
- **State-dependent uniform RWMH rates**: `Papers.«arxiv-2008.02455».unifBoxDens`,
  `Papers.«arxiv-2008.02455».normalizedDensityMeasure_unifBoxDens`,
  `Papers.«arxiv-2008.02455».isMarkovKernel_rwMetropolisKernel_unifBoxDens`,
  `Papers.«arxiv-2008.02455».invariant_rwMetropolisKernel_unifBoxDens`,
  `Papers.«arxiv-2008.02455».rwMetropolisKernel_unifBoxDens_pow_apply_of_mem`,
  `Papers.«arxiv-2008.02455».probTvDist_rwMetropolisKernel_unifBoxDens_pow_of_mem`,
  `Papers.«arxiv-2008.02455».hasConvRate_rwMetropolisKernel_unifBoxDens_of_mem`,
  `Papers.«arxiv-2008.02455».hasConvRate_rwMetropolisKernel_unifBoxDens_zero`,
  `Papers.«arxiv-2008.02455».rwRejProb_unifBoxDens_of_gt`,
  `Papers.«arxiv-2008.02455».pow_le_probTvDist_rwMetropolisKernel_unifBoxDens_of_gt`,
  `Papers.«arxiv-2008.02455».one_sub_inv_lt_rwRejProb_unifBoxDens`,
  `Papers.«arxiv-2008.02455».half_le_convRateLower_rwMetropolisKernel_unifBoxDens_one`,
  `Papers.«arxiv-2008.02455».half_le_convRateLower_rwMetropolisKernel_unifBoxDens_neg_one`,
  `Papers.«arxiv-2008.02455».different_rates_rwMetropolisKernel_unifBoxDens`.

## Source correspondence

In `IMH_exact_convergence.tex` (`arXiv:2008.02455`):
- `\label{cor: rejection probability bounded}`: `acceptRejectRejProb`, `essSupRejProb`,
  `acceptRejectRejProb_pow_le_probTvDist`, `not_isGeometricallyErgodic_of_forall_not_ae_le`,
  `not_isGeometricallyErgodic_of_essSupRejProb_eq_one`.
- `\label{thm:counterexample}`: `cauchyTargetDens`, `normalizedDensityMeasure_cauchyTargetDens`,
  `isMarkovKernel_rwMetropolisKernel_cauchyTargetDens`,
  `invariant_rwMetropolisKernel_cauchyTargetDens`, `rwRejProb_cauchyTargetDens_zero`,
  `rwRejProb_cauchyTargetDens_le`, `essSupRejProb_cauchyTargetDens_lt_one`,
  `one_div_le_probTvDist_rwMetropolisKernel_cauchyTargetDens`,
  `not_isGeometricallyErgodic_rwMetropolisKernel_cauchyTargetDens`,
  `rwMetropolisKernel_cauchyTargetDens_counterexample`.
- `\label{eg: different rates}`: `unifBoxDens`, `normalizedDensityMeasure_unifBoxDens`,
  `rwMetropolisKernel_unifBoxDens_pow_apply_of_mem`,
  `probTvDist_rwMetropolisKernel_unifBoxDens_pow_of_mem`,
  `hasConvRate_rwMetropolisKernel_unifBoxDens_of_mem`,
  `hasConvRate_rwMetropolisKernel_unifBoxDens_zero`, `rwRejProb_unifBoxDens_of_gt`,
  `pow_le_probTvDist_rwMetropolisKernel_unifBoxDens_of_gt`,
  `half_le_convRateLower_rwMetropolisKernel_unifBoxDens_one`,
  `half_le_convRateLower_rwMetropolisKernel_unifBoxDens_neg_one`.

## Formalization notes

- In the proof of `\label{thm:counterexample}` (`IMH_exact_convergence.tex`, line 1412), the
  Cauchy rejection probability at the origin is written as
  $R(0) = 1 - \frac{1}{2}\int_{-1}^{1} \frac{1}{1+s^2}\,\mathrm{d}s = 1 - \frac{\pi}{2}$, whereas
  $\int_{-1}^{1} \frac{1}{1+s^2}\,\mathrm{d}s = \frac{\pi}{2}$ gives $R(0) = 1 - \frac{\pi}{4}$
  (formalized in `rwRejProb_cauchyTargetDens_zero`).
- In `\label{eg: different rates}` (`IMH_exact_convergence.tex`, line 1435), the outer region is
  written "$y_0 > \delta - 1$ or $y < 1 - \delta$" (implicitly within the target support $[-1, 1]$);
  formalized on $y_0 \in [-1, 1]$ with $|y_0| > \delta - 1$.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace Papers.arxiv_2008_02455

open ProbabilityTheory

/-! ### 1. Rejection-probability lower bound and geometric ergodicity obstruction -/

section RejectionLowerBound

variable {E : Type*} [MeasurableSpace E]

/-- Real-valued one-step rejection probability of `acceptRejectKernel Q α` at state `x`,
defined as `(acceptRejectRejectionProb Q α x).toReal`. -/
noncomputable def acceptRejectRejProb (Q : Kernel E E) (α : E → E → ℝ≥0∞) (x : E) : ℝ :=
  (acceptRejectRejectionProb Q α x).toReal

/-- Definitional unfolding of `Papers.«arxiv-2008.02455».acceptRejectRejProb`. -/
theorem acceptRejectRejProb_def (Q : Kernel E E) (α : E → E → ℝ≥0∞) (x : E) :
    acceptRejectRejProb Q α x = (acceptRejectRejectionProb Q α x).toReal :=
  rfl

/-- Pointwise evaluation of `Papers.«arxiv-2008.02455».acceptRejectRejProb`. -/
@[simp, grind =]
theorem acceptRejectRejProb_apply (Q : Kernel E E) (α : E → E → ℝ≥0∞) (x : E) :
    acceptRejectRejProb Q α x = (acceptRejectRejectionProb Q α x).toReal :=
  rfl

/-- `acceptRejectRejProb Q α x` is nonnegative everywhere. -/
theorem acceptRejectRejProb_nonneg (Q : Kernel E E) (α : E → E → ℝ≥0∞) (x : E) :
    0 ≤ acceptRejectRejProb Q α x :=
  ENNReal.toReal_nonneg

/-- For a Markov proposal kernel `Q` and jointly measurable acceptance probability `α ≤ 1`,
`acceptRejectRejProb Q α x ≤ 1`. -/
theorem acceptRejectRejProb_le_one (Q : Kernel E E) [IsMarkovKernel Q] {α : E → E → ℝ≥0∞}
    (hα : Measurable (Function.uncurry α)) (hα_le : ∀ x y, α x y ≤ 1) (x : E) :
    acceptRejectRejProb Q α x ≤ 1 := by
  have hle : acceptRejectRejectionProb Q α x ≤ 1 := by
    rw [acceptRejectRejectionProb_eq_one_sub Q hα x (hα_le x)]
    exact tsub_le_self
  simpa [acceptRejectRejProb_apply] using ENNReal.toReal_mono ENNReal.one_ne_top hle

/-- Measurability of `acceptRejectRejProb Q α` for an s-finite proposal kernel `Q` and jointly
measurable `α`. -/
theorem measurable_acceptRejectRejProb (Q : Kernel E E) [IsSFiniteKernel Q]
    {α : E → E → ℝ≥0∞} (hα : Measurable (Function.uncurry α)) :
    Measurable (acceptRejectRejProb Q α) :=
  (measurable_acceptRejectRejectionProb Q hα).ennreal_toReal

private lemma acceptRejectRejectionProb_pow_le_pow_apply_singleton (Q : Kernel E E)
    [IsMarkovKernel Q] {α : E → E → ℝ≥0∞} (hα : Measurable (Function.uncurry α))
    (x : E) (n : ℕ) :
    acceptRejectRejectionProb Q α x ^ n ≤ (acceptRejectKernel Q α ^ n) x {x} := by
  induction n with
  | zero =>
    have h0 : (acceptRejectKernel Q α ^ 0 : Kernel E E) = Kernel.id := pow_zero _
    rw [pow_zero, h0, Kernel.id_apply, Measure.dirac_apply_of_mem (mem_singleton x)]
  | succ n ih =>
    rw [pow_succ]
    have h1 : acceptRejectRejectionProb Q α x ≤ acceptRejectKernel Q α x {x} := by
      rw [acceptRejectKernel_apply Q hα x, add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply_of_mem (mem_singleton x), mul_one]
      exact le_add_self
    calc
      acceptRejectRejectionProb Q α x ^ n * acceptRejectRejectionProb Q α x
          ≤ (acceptRejectKernel Q α ^ n) x {x} * acceptRejectKernel Q α x {x} :=
        mul_le_mul' ih h1
      _ = (acceptRejectKernel Q α ^ n) x {x} * (acceptRejectKernel Q α ^ 1) x {x} := by
        rw [pow_one]
      _ ≤ (acceptRejectKernel Q α ^ (n + 1)) x {x} :=
        Kernel.pow_apply_singleton_mul_le_pow_add_apply (acceptRejectKernel Q α) n 1 x x

/-- General Metropolis–Hastings rejection lower bound: for `P = acceptRejectKernel Q α` with
Markov proposal `Q` and jointly measurable `0 ≤ α ≤ 1`, if `π {x} = 0` then
`(acceptRejectRejProb Q α x) ^ n ≤ probTvDist ((P ^ n) x) π`. -/
theorem acceptRejectRejProb_pow_le_probTvDist (Q : Kernel E E) [IsMarkovKernel Q]
    {α : E → E → ℝ≥0∞} (hα : Measurable (Function.uncurry α)) (hα_le : ∀ x y, α x y ≤ 1)
    {π : Measure E} [IsProbabilityMeasure π] {x : E} (hπx : π {x} = 0) (n : ℕ) :
    acceptRejectRejProb Q α x ^ n ≤ probTvDist ((acceptRejectKernel Q α ^ n) x) π := by
  let P := acceptRejectKernel Q α
  have : IsMarkovKernel P := isMarkovKernel_acceptRejectKernel Q hα hα_le
  have : IsMarkovKernel (P ^ n) := IsMarkovKernel.pow P n
  let S := toMeasurable π {x}
  have hS : MeasurableSet S := measurableSet_toMeasurable π {x}
  have hπS : π S = 0 := (measure_toMeasurable {x}).trans hπx
  have hπS_real : π.real S = 0 := by simp [Measure.real, hπS]
  have hpow_le : acceptRejectRejectionProb Q α x ^ n ≤ (P ^ n) x S :=
    (acceptRejectRejectionProb_pow_le_pow_apply_singleton Q hα x n).trans
      (measure_mono (subset_toMeasurable π {x}))
  have hpow_real : acceptRejectRejProb Q α x ^ n ≤ ((P ^ n) x).real S := by
    rw [acceptRejectRejProb_apply, ← ENNReal.toReal_pow, Measure.real]
    exact ENNReal.toReal_mono (measure_ne_top ((P ^ n) x) S) hpow_le
  have htv := abs_measureReal_sub_le_probTvDist ((P ^ n) x) π hS
  rw [hπS_real, sub_zero, abs_of_nonneg measureReal_nonneg] at htv
  exact hpow_real.trans htv

/-- Essential supremum of the one-step rejection probability `acceptRejectRejProb Q α` with
respect to `π`. -/
noncomputable def essSupRejProb (Q : Kernel E E) (α : E → E → ℝ≥0∞) (π : Measure E) : ℝ :=
  essSup (acceptRejectRejProb Q α) π

/-- Definitional unfolding of `Papers.«arxiv-2008.02455».essSupRejProb`. -/
theorem essSupRejProb_def (Q : Kernel E E) (α : E → E → ℝ≥0∞) (π : Measure E) :
    essSupRejProb Q α π = essSup (acceptRejectRejProb Q α) π :=
  rfl

/-- If `π` is a probability measure assigning zero mass to every singleton and the one-step
rejection probability of `acceptRejectKernel Q α` is not `π`-a.e. bounded below any `r < 1`, then
`acceptRejectKernel Q α` is not geometrically ergodic with respect to `π`. -/
theorem not_isGeometricallyErgodic_of_forall_not_ae_le (Q : Kernel E E) [IsMarkovKernel Q]
    {α : E → E → ℝ≥0∞} (hα : Measurable (Function.uncurry α)) (hα_le : ∀ x y, α x y ≤ 1)
    {π : Measure E} [IsProbabilityMeasure π] (hπ_atom : ∀ x, π {x} = 0)
    (hsup : ∀ r < (1 : ℝ), ¬ ∀ᵐ x ∂π, acceptRejectRejProb Q α x ≤ r) :
    ¬ IsGeometricallyErgodic (acceptRejectKernel Q α) π := by
  intro hgeo
  obtain ⟨r, hr, hae⟩ := isGeometricallyErgodic_iff.mp hgeo
  refine hsup r hr.2 (hae.mono fun x hx ↦ ?_)
  obtain ⟨C, hC, hbound⟩ := hx
  by_contra! hlt
  have hratio_gt : 1 < acceptRejectRejProb Q α x / r := (one_lt_div hr.1).mpr hlt
  have hpow_le : ∀ n : ℕ, (acceptRejectRejProb Q α x / r) ^ n ≤ C := fun n ↦ by
    have hn : acceptRejectRejProb Q α x ^ n ≤ C * r ^ n :=
      (acceptRejectRejProb_pow_le_probTvDist Q hα hα_le (hπ_atom x) n).trans (hbound n)
    rw [div_pow]
    exact (div_le_iff₀ (pow_pos hr.1 n)).mpr hn
  have htend : Tendsto (fun n : ℕ ↦ (acceptRejectRejProb Q α x / r) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hratio_gt
  obtain ⟨n, hn⟩ := eventually_atTop.mp (htend.eventually_gt_atTop C)
  exact (hn n le_rfl).not_ge (hpow_le n)

/-- If `π` is a probability measure with zero mass on singletons and `essSupRejProb Q α π = 1`,
then `acceptRejectKernel Q α` is not geometrically ergodic with respect to `π`. -/
theorem not_isGeometricallyErgodic_of_essSupRejProb_eq_one (Q : Kernel E E) [IsMarkovKernel Q]
    {α : E → E → ℝ≥0∞} (hα : Measurable (Function.uncurry α)) (hα_le : ∀ x y, α x y ≤ 1)
    {π : Measure E} [IsProbabilityMeasure π] (hπ_atom : ∀ x, π {x} = 0)
    (hess : essSupRejProb Q α π = 1) :
    ¬ IsGeometricallyErgodic (acceptRejectKernel Q α) π := by
  refine not_isGeometricallyErgodic_of_forall_not_ae_le Q hα hα_le hπ_atom fun r hr hae ↦ ?_
  have hbdd : IsBoundedUnder (· ≥ ·) (ae π) (acceptRejectRejProb Q α) :=
    ⟨0, eventually_map.mpr (Eventually.of_forall fun x ↦ acceptRejectRejProb_nonneg Q α x)⟩
  have hle : essSupRejProb Q α π ≤ r := essSup_le_of_ae_le r hae hbdd.isCobounded_le
  linarith

/-- Atomless (`NullSingletonClass`) variant: if `π` is a probability measure with
`NullSingletonClass π` and `essSupRejProb Q α π = 1`, then `acceptRejectKernel Q α` is not
geometrically ergodic with respect to `π`. -/
theorem not_isGeometricallyErgodic_of_essSupRejProb_eq_one_of_nullSingleton (Q : Kernel E E)
    [IsMarkovKernel Q] {α : E → E → ℝ≥0∞} (hα : Measurable (Function.uncurry α))
    (hα_le : ∀ x y, α x y ≤ 1) {π : Measure E} [IsProbabilityMeasure π] [NullSingletonClass π]
    (hess : essSupRejProb Q α π = 1) :
    ¬ IsGeometricallyErgodic (acceptRejectKernel Q α) π :=
  not_isGeometricallyErgodic_of_essSupRejProb_eq_one Q hα hα_le measure_singleton hess

end RejectionLowerBound

section RWMHRejection

/-- One-step rejection probability of the uniform-interval random-walk Metropolis kernel
`rwMetropolisKernel δ p` at state `x : ℝ`. -/
noncomputable def rwRejProb (δ : ℝ) (p : ℝ → ℝ≥0∞) (x : ℝ) : ℝ :=
  acceptRejectRejProb (proposalDensityKernel volume (rwStepDensity δ))
    (targetRatioAcceptProb p) x

/-- Definitional unfolding of `Papers.«arxiv-2008.02455».rwRejProb`. -/
theorem rwRejProb_def (δ : ℝ) (p : ℝ → ℝ≥0∞) (x : ℝ) :
    rwRejProb δ p x =
      acceptRejectRejProb (proposalDensityKernel volume (rwStepDensity δ))
        (targetRatioAcceptProb p) x :=
  rfl

/-- Pointwise evaluation of `Papers.«arxiv-2008.02455».rwRejProb`. -/
@[simp, grind =]
theorem rwRejProb_apply (δ : ℝ) (p : ℝ → ℝ≥0∞) (x : ℝ) :
    rwRejProb δ p x =
      (acceptRejectRejectionProb (proposalDensityKernel volume (rwStepDensity δ))
        (targetRatioAcceptProb p) x).toReal :=
  rfl

/-- For `δ > 0` and Borel measurable `p`, `rwRejProb δ p x` equals
`1 - (1 / (2 * δ)) * ∫ y in (x - δ)..(x + δ), (targetRatioAcceptProb p x y).toReal`. -/
theorem rwRejProb_eq_one_sub_integral {δ : ℝ} (hδ : 0 < δ) {p : ℝ → ℝ≥0∞}
    (hp : Measurable p) (x : ℝ) :
    rwRejProb δ p x =
      1 - (1 / (2 * δ)) * ∫ y in (x - δ)..(x + δ), (targetRatioAcceptProb p x y).toReal := by
  let Q := proposalDensityKernel (volume : Measure ℝ) (rwStepDensity δ)
  have hq := measurable_uncurry_rwStepDensity δ
  have : IsMarkovKernel Q :=
    isMarkovKernel_proposalDensityKernel volume hq (lintegral_rwStepDensity hδ)
  have hα := measurable_uncurry_targetRatioAcceptProb hp
  have hlint_le : (∫⁻ y, targetRatioAcceptProb p x y ∂(Q x)) ≤ 1 :=
    (lintegral_mono (targetRatioAcceptProb_le_one p x)).trans_eq (by simp)
  rw [rwRejProb_apply,
    acceptRejectRejectionProb_eq_one_sub Q hα x (targetRatioAcceptProb_le_one p x),
    ENNReal.toReal_sub_of_le hlint_le ENNReal.one_ne_top, ENNReal.toReal_one]
  congr 1
  have hw_meas : Measurable (rwStepDensity δ x * targetRatioAcceptProb p x) :=
    hq.of_uncurry_left.mul hα.of_uncurry_left
  have hw_lt : ∀ᵐ y : ℝ, (rwStepDensity δ x * targetRatioAcceptProb p x) y < ⊤ :=
    ae_of_all _ fun y ↦ ENNReal.mul_lt_top (rwStepDensity_ne_top δ x y).lt_top
      ((targetRatioAcceptProb_le_one p x y).trans_lt ENNReal.one_lt_top)
  have htoReal : (fun y ↦ ((rwStepDensity δ x * targetRatioAcceptProb p x) y).toReal) =
      (Icc (x - δ) (x + δ)).indicator
        (fun y ↦ (1 / (2 * δ)) * (targetRatioAcceptProb p x y).toReal) := by
    ext y
    simp only [Pi.mul_apply, ENNReal.toReal_mul, one_div]
    by_cases hy : y ∈ Icc (x - δ) (x + δ)
    · rw [rwStepDensity_of_mem hδ hy, indicator_of_mem hy,
        ENNReal.toReal_ofReal (inv_nonneg.mpr (by positivity))]
    · simp [rwStepDensity_of_notMem hy, hy]
  calc
    (∫⁻ y, targetRatioAcceptProb p x y ∂(Q x)).toReal
        = (∫⁻ y, (rwStepDensity δ x * targetRatioAcceptProb p x) y).toReal := by
      rw [proposalDensityKernel_apply volume hq x,
        lintegral_withDensity_eq_lintegral_mul volume hq.of_uncurry_left hα.of_uncurry_left]
    _ = ∫ y, ((rwStepDensity δ x * targetRatioAcceptProb p x) y).toReal := by
      rw [← integral_toReal hw_meas.aemeasurable hw_lt]
    _ = (1 / (2 * δ)) * ∫ y in (x - δ)..(x + δ), (targetRatioAcceptProb p x y).toReal := by
      rw [htoReal, integral_indicator measurableSet_Icc, integral_const_mul,
        MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : x - δ ≤ x + δ)]

/-- Rejection-probability lower bound specialized to `rwMetropolisKernel δ p`: whenever `δ > 0`,
`p` is measurable, `π` is a probability measure, and `π {x} = 0`,
`(rwRejProb δ p x) ^ n ≤ probTvDist ((rwMetropolisKernel δ p ^ n) x) π`. -/
theorem rwRejProb_pow_le_probTvDist {δ : ℝ} (hδ : 0 < δ) {p : ℝ → ℝ≥0∞} (hp : Measurable p)
    {π : Measure ℝ} [IsProbabilityMeasure π] {x : ℝ} (hπx : π {x} = 0) (n : ℕ) :
    rwRejProb δ p x ^ n ≤ probTvDist ((rwMetropolisKernel δ p ^ n) x) π := by
  let Q := proposalDensityKernel (volume : Measure ℝ) (rwStepDensity δ)
  have : IsMarkovKernel Q :=
    isMarkovKernel_proposalDensityKernel volume (measurable_uncurry_rwStepDensity δ)
      (lintegral_rwStepDensity hδ)
  rw [rwRejProb_def, rwMetropolisKernel_eq_acceptRejectKernel δ hp]
  exact acceptRejectRejProb_pow_le_probTvDist Q (measurable_uncurry_targetRatioAcceptProb hp)
    (targetRatioAcceptProb_le_one p) hπx n

end RWMHRejection

/-! ### 2. Cauchy RWMH counterexample (`\label{thm:counterexample}`) -/

section CauchyCounterexample

/-- Unnormalized (actually normalized) standard Cauchy target density on `ℝ`,
`x ↦ ENNReal.ofReal (cauchyPDFReal 0 1 x)`. -/
noncomputable def cauchyTargetDens (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (cauchyPDFReal 0 1 x)

/-- Definitional unfolding of `Papers.«arxiv-2008.02455».cauchyTargetDens`. -/
theorem cauchyTargetDens_def (x : ℝ) :
    cauchyTargetDens x = ENNReal.ofReal (cauchyPDFReal 0 1 x) :=
  rfl

/-- Pointwise evaluation of `Papers.«arxiv-2008.02455».cauchyTargetDens`. -/
@[simp, grind =]
theorem cauchyTargetDens_apply (x : ℝ) :
    cauchyTargetDens x = ENNReal.ofReal (cauchyPDFReal 0 1 x) :=
  rfl

private lemma cauchyTargetDens_eq_cauchyPDF : cauchyTargetDens = cauchyPDF 0 1 :=
  rfl

private lemma measurable_cauchyTargetDens : Measurable cauchyTargetDens :=
  measurable_cauchyPDF 0 1

private lemma cauchyTargetDens_ne_top (x : ℝ) : cauchyTargetDens x ≠ ⊤ :=
  ENNReal.ofReal_ne_top

private lemma cauchyTargetDens_ne_zero (x : ℝ) : cauchyTargetDens x ≠ 0 :=
  ENNReal.ofReal_ne_zero_iff.mpr (cauchyPDF_pos 0 one_ne_zero x)

/-- Normalizing `cauchyTargetDens` against Lebesgue measure recovers `cauchyMeasure 0 1`. -/
theorem normalizedDensityMeasure_cauchyTargetDens :
    normalizedDensityMeasure volume cauchyTargetDens = cauchyMeasure 0 1 := by
  rw [normalizedDensityMeasure_def, cauchyTargetDens_eq_cauchyPDF,
    lintegral_cauchyPDF_eq_one 0 one_ne_zero, inv_one, one_smul,
    cauchyMeasure_of_scale_ne_zero 0 one_ne_zero]

/-- `rwMetropolisKernel 1 cauchyTargetDens` is a Markov transition kernel. -/
theorem isMarkovKernel_rwMetropolisKernel_cauchyTargetDens :
    IsMarkovKernel (rwMetropolisKernel 1 cauchyTargetDens) :=
  isMarkovKernel_rwMetropolisKernel zero_lt_one measurable_cauchyTargetDens

/-- `cauchyMeasure 0 1` is invariant under `rwMetropolisKernel 1 cauchyTargetDens`. -/
theorem invariant_rwMetropolisKernel_cauchyTargetDens :
    (rwMetropolisKernel 1 cauchyTargetDens).Invariant (cauchyMeasure 0 1) := by
  rw [← normalizedDensityMeasure_cauchyTargetDens]
  exact invariant_rwMetropolisKernel_normalizedDensityMeasure zero_lt_one
    measurable_cauchyTargetDens cauchyTargetDens_ne_top

private lemma toReal_targetRatioAcceptProb_cauchyTargetDens (x y : ℝ) :
    (targetRatioAcceptProb cauchyTargetDens x y).toReal =
      min 1 ((x ^ 2 + 1) / (y ^ 2 + 1)) := by
  have hx_pos : 0 < x ^ 2 + 1 := by positivity
  have hy_pos : 0 < y ^ 2 + 1 := by positivity
  have hpdf (z : ℝ) : cauchyPDFReal 0 1 z = Real.pi⁻¹ * (z ^ 2 + 1)⁻¹ := by
    simp [cauchyPDFReal_def]
  have hratio : cauchyPDFReal 0 1 y / cauchyPDFReal 0 1 x = (x ^ 2 + 1) / (y ^ 2 + 1) := by
    rw [hpdf y, hpdf x]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  rw [targetRatioAcceptProb_of_ne_zero (cauchyTargetDens_ne_zero x), cauchyTargetDens_apply,
    cauchyTargetDens_apply, ← ENNReal.ofReal_div_of_pos (cauchyPDF_pos 0 one_ne_zero x),
    hratio, ← ENNReal.ofReal_one, ← ENNReal.ofReal_min,
    ENNReal.toReal_ofReal (le_min zero_le_one (div_nonneg hx_pos.le hy_pos.le))]

/-- At the origin `x = 0`, the rejection probability of `rwMetropolisKernel 1 cauchyTargetDens` is
`1 - Real.pi / 4`. (Note: the proof in the source preprint contains an arithmetic slip writing
`1 - π/2` instead of `1 - π/4`.) -/
theorem rwRejProb_cauchyTargetDens_zero :
    rwRejProb 1 cauchyTargetDens 0 = 1 - Real.pi / 4 := by
  rw [rwRejProb_eq_one_sub_integral zero_lt_one measurable_cauchyTargetDens 0]
  have hfun : (fun y : ℝ ↦ (targetRatioAcceptProb cauchyTargetDens 0 y).toReal) =
      fun y : ℝ ↦ (1 + y ^ 2)⁻¹ := by
    ext y
    rw [toReal_targetRatioAcceptProb_cauchyTargetDens, zero_pow two_ne_zero, zero_add,
      one_div, add_comm (y ^ 2) 1]
    exact min_eq_right (inv_le_one_of_one_le₀ (by linarith [sq_nonneg y]))
  simp_rw [zero_sub, zero_add, hfun, integral_inv_one_add_sq, Real.arctan_one, Real.arctan_neg,
    Real.arctan_one]
  ring

/-- Uniform upper bound `rwRejProb 1 cauchyTargetDens x ≤ 9 / 13` for every `x : ℝ`. -/
theorem rwRejProb_cauchyTargetDens_le (x : ℝ) :
    rwRejProb 1 cauchyTargetDens x ≤ 9 / 13 := by
  rw [rwRejProb_eq_one_sub_integral zero_lt_one measurable_cauchyTargetDens x]
  have hcont : Continuous (fun y : ℝ ↦ (targetRatioAcceptProb cauchyTargetDens x y).toReal) := by
    simp_rw [toReal_targetRatioAcceptProb_cauchyTargetDens]
    refine continuous_const.min (continuous_const.div (by fun_prop) fun y ↦ by positivity)
  have hint : ∀ a b : ℝ,
      IntervalIntegrable (fun y : ℝ ↦ (targetRatioAcceptProb cauchyTargetDens x y).toReal)
        volume a b := fun a b ↦ hcont.intervalIntegrable a b
  have hge : (8 / 13 : ℝ) ≤
      ∫ y in (x - 1)..(x + 1), (targetRatioAcceptProb cauchyTargetDens x y).toReal := by
    rcases le_or_gt (1 / 2 : ℝ) x with hx_hi | hx_lo
    · have hsub : ∫ y in (x - 1)..x, (targetRatioAcceptProb cauchyTargetDens x y).toReal ≤
          ∫ y in (x - 1)..(x + 1), (targetRatioAcceptProb cauchyTargetDens x y).toReal := by
        rw [← intervalIntegral.integral_add_adjacent_intervals (hint (x - 1) x) (hint x (x + 1))]
        have hnn : 0 ≤
            ∫ y in x..(x + 1), (targetRatioAcceptProb cauchyTargetDens x y).toReal :=
          intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ ENNReal.toReal_nonneg
        linarith
      have hleft : (1 : ℝ) ≤
          ∫ y in (x - 1)..x, (targetRatioAcceptProb cauchyTargetDens x y).toReal := by
        calc
          (1 : ℝ) = ∫ _ in (x - 1)..x, (1 : ℝ) := by simp
          _ ≤ ∫ y in (x - 1)..x, (targetRatioAcceptProb cauchyTargetDens x y).toReal := by
            refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
              (hint (x - 1) x) fun y hy ↦ ?_
            rw [toReal_targetRatioAcceptProb_cauchyTargetDens]
            have hysq : y ^ 2 ≤ x ^ 2 := by
              refine sq_le_sq.mpr ?_
              rw [abs_of_nonneg (by linarith : 0 ≤ x)]
              exact abs_le.mpr ⟨by linarith [hy.1], hy.2⟩
            exact le_min le_rfl ((one_le_div (by positivity)).mpr (by linarith))
      linarith
    · rcases le_or_gt x (-1 / 2 : ℝ) with hx_lo' | hx_mid
      · have hsub : ∫ y in x..(x + 1), (targetRatioAcceptProb cauchyTargetDens x y).toReal ≤
            ∫ y in (x - 1)..(x + 1), (targetRatioAcceptProb cauchyTargetDens x y).toReal := by
          rw [← intervalIntegral.integral_add_adjacent_intervals (hint (x - 1) x) (hint x (x + 1))]
          have hnn : 0 ≤
              ∫ y in (x - 1)..x, (targetRatioAcceptProb cauchyTargetDens x y).toReal :=
            intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ ENNReal.toReal_nonneg
          linarith
        have hright : (1 : ℝ) ≤
            ∫ y in x..(x + 1), (targetRatioAcceptProb cauchyTargetDens x y).toReal := by
          calc
            (1 : ℝ) = ∫ _ in x..(x + 1), (1 : ℝ) := by simp
            _ ≤ ∫ y in x..(x + 1), (targetRatioAcceptProb cauchyTargetDens x y).toReal := by
              refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
                (hint x (x + 1)) fun y hy ↦ ?_
              rw [toReal_targetRatioAcceptProb_cauchyTargetDens]
              have hysq : y ^ 2 ≤ x ^ 2 := by
                refine sq_le_sq.mpr ?_
                have hxabs : |x| = -x := abs_of_nonpos (by linarith)
                rw [hxabs]
                exact abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
              exact le_min le_rfl ((one_le_div (by positivity)).mpr (by linarith))
        linarith
      · calc
          (8 / 13 : ℝ) = ∫ _ in (x - 1)..(x + 1), (4 / 13 : ℝ) := by simp; ring
          _ ≤ ∫ y in (x - 1)..(x + 1), (targetRatioAcceptProb cauchyTargetDens x y).toReal := by
            refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
              (hint (x - 1) (x + 1)) fun y hy ↦ ?_
            rw [toReal_targetRatioAcceptProb_cauchyTargetDens]
            have hyabs : |y| ≤ 3 / 2 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
            have hysq : y ^ 2 ≤ 9 / 4 := by
              nlinarith [sq_abs y, abs_nonneg y]
            have hdiv : 4 / 13 ≤ (x ^ 2 + 1) / (y ^ 2 + 1) := by
              rw [le_div_iff₀ (by positivity)]
              nlinarith [sq_nonneg x]
            exact le_min (by norm_num) hdiv
  linarith

/-- The Cauchy RWMH rejection probability is strictly less than `1` everywhere. -/
theorem rwRejProb_cauchyTargetDens_lt_one (x : ℝ) :
    rwRejProb 1 cauchyTargetDens x < 1 :=
  (rwRejProb_cauchyTargetDens_le x).trans_lt (by norm_num)

/-- Essential supremum bound `< 1` for the Cauchy RWMH chain. -/
theorem essSupRejProb_cauchyTargetDens_lt_one :
    essSupRejProb (proposalDensityKernel volume (rwStepDensity 1))
      (targetRatioAcceptProb cauchyTargetDens) (cauchyMeasure 0 1) < 1 := by
  have hbdd : IsBoundedUnder (· ≥ ·) (ae (cauchyMeasure 0 1)) (rwRejProb 1 cauchyTargetDens) :=
    ⟨0, eventually_map.mpr (Eventually.of_forall fun x ↦ acceptRejectRejProb_nonneg _ _ x)⟩
  have hle : essSupRejProb (proposalDensityKernel volume (rwStepDensity 1))
      (targetRatioAcceptProb cauchyTargetDens) (cauchyMeasure 0 1) ≤ 9 / 13 :=
    essSup_le_of_ae_le (9 / 13 : ℝ) (Eventually.of_forall rwRejProb_cauchyTargetDens_le)
      hbdd.isCobounded_le
  linarith

private lemma one_div_le_half_sub_arctan_div_pi {t : ℝ} (ht : 0 ≤ t) :
    1 / (2 * Real.pi * (t + 1)) ≤ 1 / 2 - Real.arctan t / Real.pi := by
  have ht1 : 0 < t + 1 := by linarith
  have hinv_le : (t + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have harc_le : Real.arctan t ≤ Real.arctan (t + 1) :=
    Real.arctan_mono (by linarith)
  have hpi_sub : Real.arctan (t + 1)⁻¹ = Real.pi / 2 - Real.arctan (t + 1) :=
    Real.arctan_inv_of_pos ht1
  have harc_lb : 1 / (2 * (t + 1)) ≤ Real.arctan (t + 1)⁻¹ := by
    have hcont : Continuous (fun y : ℝ ↦ (1 + y ^ 2)⁻¹) :=
      Continuous.inv₀ (by fun_prop) fun y ↦ by positivity
    calc
      1 / (2 * (t + 1)) = ∫ _ in (0 : ℝ)..(t + 1)⁻¹, (1 / 2 : ℝ) := by
        simp [div_eq_mul_inv]
      _ ≤ ∫ y in (0 : ℝ)..(t + 1)⁻¹, (1 + y ^ 2)⁻¹ := by
        refine intervalIntegral.integral_mono_on (inv_nonneg.mpr ht1.le) intervalIntegrable_const
          (hcont.intervalIntegrable _ _) fun y hy ↦ ?_
        have hy1 : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2, hinv_le]
        rw [one_div]
        exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (by linarith)
      _ = Real.arctan (t + 1)⁻¹ := by
        rw [integral_inv_one_add_sq, Real.arctan_zero, sub_zero]
  have hpi_lb : 1 / (2 * (t + 1)) ≤ Real.pi / 2 - Real.arctan t := by linarith
  have hdiv : 1 / (2 * (t + 1)) / Real.pi ≤ (Real.pi / 2 - Real.arctan t) / Real.pi :=
    div_le_div_of_nonneg_right hpi_lb Real.pi_pos.le
  calc
    1 / (2 * Real.pi * (t + 1)) = 1 / (2 * (t + 1)) / Real.pi := by
      field_simp [Real.pi_ne_zero, ht1.ne']
    _ ≤ (Real.pi / 2 - Real.arctan t) / Real.pi := hdiv
    _ = 1 / 2 - Real.arctan t / Real.pi := by field_simp [Real.pi_ne_zero]

/-- Explicit polynomial lower bound on the total-variation distance for the Cauchy RWMH chain:
for every `x₀ : ℝ` and `n : ℕ`,
`(2 * Real.pi * (|x₀| + n + 1))⁻¹ ≤ probTvDist ((rwMetropolisKernel 1 cauchyTargetDens ^ n) x₀)
(cauchyMeasure 0 1)`. -/
theorem one_div_le_probTvDist_rwMetropolisKernel_cauchyTargetDens (x₀ : ℝ) (n : ℕ) :
    1 / (2 * Real.pi * (|x₀| + n + 1)) ≤
      probTvDist ((rwMetropolisKernel 1 cauchyTargetDens ^ n) x₀) (cauchyMeasure 0 1) := by
  have : IsMarkovKernel (rwMetropolisKernel 1 cauchyTargetDens) :=
    isMarkovKernel_rwMetropolisKernel_cauchyTargetDens
  have : IsMarkovKernel (rwMetropolisKernel 1 cauchyTargetDens ^ n) :=
    IsMarkovKernel.pow _ n
  let A : Set ℝ := Ioi (|x₀| + n)
  have hA : MeasurableSet A := measurableSet_Ioi
  have hsupp := rwMetropolisKernel_pow_apply_Icc zero_lt_one measurable_cauchyTargetDens x₀ n
  have hsub : A ⊆ (Icc (x₀ - n * 1) (x₀ + n * 1))ᶜ := by
    intro y hy hyc
    simp only [A, mem_Ioi, mem_Icc, mul_one] at hy hyc
    linarith [le_abs_self x₀]
  have hP0 : (rwMetropolisKernel 1 cauchyTargetDens ^ n) x₀ A = 0 :=
    measure_mono_null hsub ((prob_compl_eq_zero_iff measurableSet_Icc).mpr hsupp)
  have hP0_real : ((rwMetropolisKernel 1 cauchyTargetDens ^ n) x₀).real A = 0 := by
    simp [Measure.real, hP0]
  have hA_compl : A = (Iic (|x₀| + n))ᶜ := by
    ext y; simp [A]
  have hcauchy_real : (cauchyMeasure 0 1).real A =
      1 / 2 - Real.arctan (|x₀| + n) / Real.pi := by
    rw [hA_compl, measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real,
      TauCeti.Probability.cdf_cauchyMeasure_of_scale_ne_zero 0 one_ne_zero]
    simp only [sub_zero, NNReal.coe_one, div_one]
    ring
  have htv := abs_measureReal_sub_le_probTvDist
    ((rwMetropolisKernel 1 cauchyTargetDens ^ n) x₀) (cauchyMeasure 0 1) hA
  rw [hP0_real, zero_sub, abs_neg, abs_of_nonneg measureReal_nonneg, hcauchy_real] at htv
  exact (one_div_le_half_sub_arctan_div_pi (by positivity)).trans htv

/-- The Cauchy RWMH chain is not geometrically ergodic with respect to `cauchyMeasure 0 1`,
disproving the Atchadé–Perron conjecture even though `essSupRejProb < 1`. -/
theorem not_isGeometricallyErgodic_rwMetropolisKernel_cauchyTargetDens :
    ¬ IsGeometricallyErgodic (rwMetropolisKernel 1 cauchyTargetDens) (cauchyMeasure 0 1) := by
  intro hgeo
  obtain ⟨r, hr, hae⟩ := isGeometricallyErgodic_iff.mp hgeo
  obtain ⟨x₀, C, hC, hbound⟩ := hae.exists
  have hle : ∀ n : ℕ, 1 ≤ 2 * Real.pi * C * ((|x₀| + n + 1) * r ^ n) := fun n ↦ by
    have hn := (one_div_le_probTvDist_rwMetropolisKernel_cauchyTargetDens x₀ n).trans (hbound n)
    have hpos : 0 < 2 * Real.pi * (|x₀| + n + 1) := by positivity
    rw [div_le_iff₀ hpos] at hn
    linarith
  have htend_nr : Tendsto (fun n : ℕ ↦ (n : ℝ) * r ^ n) atTop (𝓝 0) :=
    tendsto_self_mul_const_pow_of_lt_one hr.1.le hr.2
  have htend_r : Tendsto (fun n : ℕ ↦ r ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr.1.le hr.2
  have htend : Tendsto (fun n : ℕ ↦ 2 * Real.pi * C * ((|x₀| + n + 1) * r ^ n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (|x₀| + 1) * r ^ n + (n : ℝ) * r ^ n) atTop
        (𝓝 ((|x₀| + 1) * 0 + 0)) :=
      (htend_r.const_mul (|x₀| + 1)).add htend_nr
    simp only [mul_zero, add_zero] at h1
    have h2 : Tendsto (fun n : ℕ ↦ 2 * Real.pi * C * ((|x₀| + 1) * r ^ n + (n : ℝ) * r ^ n))
        atTop (𝓝 (2 * Real.pi * C * 0)) := h1.const_mul _
    rw [mul_zero] at h2
    exact h2.congr fun n ↦ by ring
  obtain ⟨n, hn⟩ := eventually_atTop.mp (htend.eventually (eventually_lt_nhds zero_lt_one))
  exact not_le_of_gt (hn n le_rfl) (hle n)

/-- Counterexample to the Atchadé–Perron conjecture (`\label{thm:counterexample}`): the random-walk
Metropolis–Hastings kernel `rwMetropolisKernel 1 cauchyTargetDens` with stationary Cauchy target
`cauchyMeasure 0 1` satisfies `essSupRejProb < 1` yet fails to be geometrically ergodic. -/
theorem rwMetropolisKernel_cauchyTargetDens_counterexample :
    IsMarkovKernel (rwMetropolisKernel 1 cauchyTargetDens) ∧
      (rwMetropolisKernel 1 cauchyTargetDens).Invariant (cauchyMeasure 0 1) ∧
      essSupRejProb (proposalDensityKernel volume (rwStepDensity 1))
        (targetRatioAcceptProb cauchyTargetDens) (cauchyMeasure 0 1) < 1 ∧
      ¬ IsGeometricallyErgodic (rwMetropolisKernel 1 cauchyTargetDens) (cauchyMeasure 0 1) :=
  ⟨isMarkovKernel_rwMetropolisKernel_cauchyTargetDens,
    invariant_rwMetropolisKernel_cauchyTargetDens,
    essSupRejProb_cauchyTargetDens_lt_one,
    not_isGeometricallyErgodic_rwMetropolisKernel_cauchyTargetDens⟩

end CauchyCounterexample

/-! ### 3. State-dependent convergence rates for uniform-target RWMH
(`\label{eg: different rates}`) -/

section UniformDifferentRates

/-- Unnormalized (actually normalized) uniform density on `[-1, 1]`, supported on `Icc (-1) 1`
(including both endpoints `-1` and `1`). -/
noncomputable def unifBoxDens : ℝ → ℝ≥0∞ :=
  (Icc (-1 : ℝ) 1).indicator (fun _ ↦ ENNReal.ofReal (1 / 2))

/-- Definitional unfolding of `Papers.«arxiv-2008.02455».unifBoxDens`. -/
theorem unifBoxDens_def :
    unifBoxDens = (Icc (-1 : ℝ) 1).indicator (fun _ ↦ ENNReal.ofReal (1 / 2)) :=
  rfl

/-- Pointwise evaluation of `Papers.«arxiv-2008.02455».unifBoxDens`. -/
@[simp, grind =]
theorem unifBoxDens_apply (x : ℝ) :
    unifBoxDens x = (Icc (-1 : ℝ) 1).indicator (fun _ ↦ ENNReal.ofReal (1 / 2)) x :=
  rfl

/-- `unifBoxDens` is Borel measurable. -/
theorem measurable_unifBoxDens : Measurable unifBoxDens :=
  measurable_const.indicator measurableSet_Icc

/-- `unifBoxDens` is finite everywhere. -/
theorem unifBoxDens_ne_top (x : ℝ) : unifBoxDens x ≠ ⊤ := by
  by_cases hx : x ∈ Icc (-1 : ℝ) 1
  · rw [unifBoxDens_apply, indicator_of_mem hx]; exact ENNReal.ofReal_ne_top
  · rw [unifBoxDens_apply, indicator_of_notMem hx]; exact ENNReal.zero_ne_top

private lemma lintegral_unifBoxDens : ∫⁻ x : ℝ, unifBoxDens x = 1 := by
  rw [unifBoxDens_def, lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
    show (1 : ℝ) - (-1) = 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- Normalizing `unifBoxDens` against Lebesgue measure recovers `uniformMeasure (-1) 1`. -/
theorem normalizedDensityMeasure_unifBoxDens :
    normalizedDensityMeasure volume unifBoxDens = TauCeti.Probability.uniformMeasure (-1) 1 := by
  rw [normalizedDensityMeasure_def, lintegral_unifBoxDens, inv_one, one_smul,
    TauCeti.Probability.uniformMeasure_eq_withDensity]
  refine withDensity_congr_ae ?_
  have hne : ∀ᵐ x : ℝ, x ≠ -1 := by
    rw [ae_iff]; simp
  refine hne.mono fun x hx ↦ ?_
  dsimp only
  rw [TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal, unifBoxDens_apply]
  by_cases hmem : x ∈ Ioc (-1 : ℝ) 1
  · have hcc : x ∈ Icc (-1 : ℝ) 1 := Ioc_subset_Icc_self hmem
    rw [indicator_of_mem hcc, TauCeti.Probability.uniformPDFReal_of_mem hmem]
    norm_num
  · have hcc : x ∉ Icc (-1 : ℝ) 1 := fun h ↦ hmem ⟨lt_of_le_of_ne h.1 hx.symm, h.2⟩
    rw [indicator_of_notMem hcc, TauCeti.Probability.uniformPDFReal_of_notMem hmem,
      ENNReal.ofReal_zero]

/-- For every `δ > 0`, `rwMetropolisKernel δ unifBoxDens` is a Markov transition kernel. -/
theorem isMarkovKernel_rwMetropolisKernel_unifBoxDens {δ : ℝ} (hδ : 0 < δ) :
    IsMarkovKernel (rwMetropolisKernel δ unifBoxDens) :=
  isMarkovKernel_rwMetropolisKernel hδ measurable_unifBoxDens

/-- For every `δ > 0`, `uniformMeasure (-1) 1` is invariant under
`rwMetropolisKernel δ unifBoxDens`. -/
theorem invariant_rwMetropolisKernel_unifBoxDens {δ : ℝ} (hδ : 0 < δ) :
    (rwMetropolisKernel δ unifBoxDens).Invariant (TauCeti.Probability.uniformMeasure (-1) 1) := by
  rw [← normalizedDensityMeasure_unifBoxDens]
  exact invariant_rwMetropolisKernel_normalizedDensityMeasure hδ measurable_unifBoxDens
    unifBoxDens_ne_top

private lemma uniformMeasure_singleton_eq_zero (x : ℝ) :
    TauCeti.Probability.uniformMeasure (-1) 1 {x} = 0 := by
  rw [TauCeti.Probability.uniformMeasure_apply]
  have hsub : {x} ∩ Ioc (-1 : ℝ) 1 ⊆ {x} := inter_subset_left
  rw [measure_mono_null hsub Real.volume_singleton, mul_zero]

private lemma targetRatioAcceptProb_unifBoxDens_of_mem {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (y : ℝ) :
    targetRatioAcceptProb unifBoxDens x y = (Icc (-1 : ℝ) 1).indicator 1 y := by
  have hx0 : unifBoxDens x ≠ 0 := by
    rw [unifBoxDens_apply, indicator_of_mem hx]
    exact ENNReal.ofReal_ne_zero_iff.mpr (by norm_num)
  rw [targetRatioAcceptProb_of_ne_zero hx0]
  by_cases hy : y ∈ Icc (-1 : ℝ) 1
  · rw [indicator_of_mem hy, Pi.one_apply, unifBoxDens_apply, indicator_of_mem hy,
      unifBoxDens_apply, indicator_of_mem hx, ENNReal.div_self (by simp) ENNReal.ofReal_ne_top,
      min_self]
  · rw [indicator_of_notMem hy, unifBoxDens_apply, indicator_of_notMem hy, ENNReal.zero_div,
      min_eq_right zero_le]

private lemma rwMetropolisKernel_unifBoxDens_apply_of_mem {δ : ℝ} (hδ1 : 1 ≤ δ) (hδ2 : δ < 2)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (1 - δ) (δ - 1)) :
    rwMetropolisKernel δ unifBoxDens x₀ =
      ENNReal.ofReal (1 - δ⁻¹) • Measure.dirac x₀ +
        ENNReal.ofReal δ⁻¹ • TauCeti.Probability.uniformMeasure (-1) 1 := by
  have hδ : 0 < δ := by linarith
  have hx_box : x₀ ∈ Icc (-1 : ℝ) 1 := by
    simp only [mem_Icc] at hx₀ ⊢
    constructor <;> linarith
  have hIcc_sub : Icc (-1 : ℝ) 1 ⊆ Icc (x₀ - δ) (x₀ + δ) := fun y hy ↦ by
    simp only [mem_Icc] at hx₀ hy ⊢
    constructor <;> linarith
  let Q := proposalDensityKernel (volume : Measure ℝ) (rwStepDensity δ)
  have hq := measurable_uncurry_rwStepDensity δ
  have : IsMarkovKernel Q :=
    isMarkovKernel_proposalDensityKernel volume hq (lintegral_rwStepDensity hδ)
  have hα := measurable_uncurry_targetRatioAcceptProb measurable_unifBoxDens
  have hprod : (fun y ↦ rwStepDensity δ x₀ y * targetRatioAcceptProb unifBoxDens x₀ y) =
      fun y ↦ ENNReal.ofReal δ⁻¹ * unifBoxDens y := by
    ext y
    rw [targetRatioAcceptProb_unifBoxDens_of_mem hx_box y]
    by_cases hy : y ∈ Icc (-1 : ℝ) 1
    · rw [rwStepDensity_of_mem hδ (hIcc_sub hy), indicator_of_mem hy, Pi.one_apply, mul_one,
        unifBoxDens_apply, indicator_of_mem hy, ← ENNReal.ofReal_mul (inv_nonneg.mpr hδ.le)]
      congr 1
      ring
    · rw [indicator_of_notMem hy, mul_zero, unifBoxDens_apply, indicator_of_notMem hy, mul_zero]
  have hacc : (Q x₀).withDensity (targetRatioAcceptProb unifBoxDens x₀) =
      ENNReal.ofReal δ⁻¹ • TauCeti.Probability.uniformMeasure (-1) 1 := by
    rw [proposalDensityKernel_apply volume hq x₀,
      ← withDensity_mul volume hq.of_uncurry_left hα.of_uncurry_left]
    have heq_dens : (rwStepDensity δ x₀ * targetRatioAcceptProb unifBoxDens x₀) =
        ENNReal.ofReal δ⁻¹ • unifBoxDens := by
      ext y; simpa [Pi.mul_apply, smul_eq_mul] using congrFun hprod y
    rw [heq_dens, withDensity_smul _ measurable_unifBoxDens,
      ← normalizedDensityMeasure_unifBoxDens, normalizedDensityMeasure_def, lintegral_unifBoxDens,
      inv_one, one_smul]
  have hrej : acceptRejectRejectionProb Q (targetRatioAcceptProb unifBoxDens) x₀ =
      ENNReal.ofReal (1 - δ⁻¹) := by
    have hlint : ∫⁻ y, targetRatioAcceptProb unifBoxDens x₀ y ∂(Q x₀) = ENNReal.ofReal δ⁻¹ := by
      have h1 := congrArg (fun μ : Measure ℝ ↦ μ univ) hacc
      simpa [withDensity_apply _ MeasurableSet.univ,
        (TauCeti.Probability.isProbabilityMeasure_uniformMeasure
          (by norm_num : (-1 : ℝ) < 1)).measure_univ] using h1
    rw [acceptRejectRejectionProb_eq_one_sub Q hα x₀ (targetRatioAcceptProb_le_one unifBoxDens x₀),
      hlint, ENNReal.ofReal_sub 1 (inv_nonneg.mpr hδ.le), ENNReal.ofReal_one]
  rw [rwMetropolisKernel_eq_acceptRejectKernel δ measurable_unifBoxDens,
    acceptRejectKernel_apply Q hα x₀, hacc, hrej, add_comm]

/-- Exact $n$-step distribution of `rwMetropolisKernel δ unifBoxDens` starting from any
`x₀ ∈ Icc (1 - δ) (δ - 1)` when `1 ≤ δ < 2`:
`ENNReal.ofReal ((1 - δ⁻¹) ^ n) • Measure.dirac x₀ +
ENNReal.ofReal (1 - (1 - δ⁻¹) ^ n) • uniformMeasure (-1) 1`. -/
theorem rwMetropolisKernel_unifBoxDens_pow_apply_of_mem {δ : ℝ} (hδ1 : 1 ≤ δ) (hδ2 : δ < 2)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (1 - δ) (δ - 1)) (n : ℕ) :
    (rwMetropolisKernel δ unifBoxDens ^ n) x₀ =
      ENNReal.ofReal ((1 - δ⁻¹) ^ n) • Measure.dirac x₀ +
        ENNReal.ofReal (1 - (1 - δ⁻¹) ^ n) • TauCeti.Probability.uniformMeasure (-1) 1 := by
  have hδ : 0 < δ := by linarith
  have hinv_nn : 0 ≤ δ⁻¹ := inv_nonneg.mpr hδ.le
  have hinv_le : δ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hδ1
  have hq_nonneg : 0 ≤ 1 - δ⁻¹ := sub_nonneg.mpr hinv_le
  have hq_le : 1 - δ⁻¹ ≤ 1 := sub_le_self 1 hinv_nn
  have : IsMarkovKernel (rwMetropolisKernel δ unifBoxDens) :=
    isMarkovKernel_rwMetropolisKernel_unifBoxDens hδ
  have hinv := invariant_rwMetropolisKernel_unifBoxDens hδ
  induction n with
  | zero =>
    rw [pow_zero, Kernel.one_def, Kernel.id_apply]
    simp
  | succ n ih =>
    let P := rwMetropolisKernel δ unifBoxDens
    let π := TauCeti.Probability.uniformMeasure (-1) 1
    have hcomp : P ^ (n + 1) = (P ^ n) ∘ₖ P := pow_succ P n
    have happly : (P ^ (n + 1)) x₀ = (P x₀).bind (P ^ n) := by
      rw [hcomp, Kernel.comp_apply]
    have hstep := rwMetropolisKernel_unifBoxDens_apply_of_mem hδ1 hδ2 hx₀
    have hbind_pi : π.bind (P ^ n) = π := Kernel.Invariant.pow_comp hinv n
    have hbind : (P x₀).bind (P ^ n) =
        ENNReal.ofReal (1 - δ⁻¹) • (P ^ n) x₀ + ENNReal.ofReal δ⁻¹ • π := by
      rw [hstep]
      ext s hs
      rw [Measure.bind_apply hs (Kernel.aemeasurable _), lintegral_add_measure,
        lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul, smul_eq_mul,
        add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        ← Measure.bind_apply hs (Kernel.aemeasurable _),
        ← Measure.bind_apply hs (Kernel.aemeasurable _),
        Measure.dirac_bind (Kernel.measurable _), hbind_pi]
    rw [happly, hbind, ih, smul_add, smul_smul, smul_smul,
      ← ENNReal.ofReal_mul hq_nonneg, ← ENNReal.ofReal_mul hq_nonneg, add_assoc, ← add_smul,
      ← ENNReal.ofReal_add (mul_nonneg hq_nonneg (sub_nonneg.mpr (pow_le_one₀ hq_nonneg hq_le)))
        hinv_nn]
    congr 2
    · rw [pow_succ']
    · ring_nf

/-- Exact $n$-step total-variation distance for `rwMetropolisKernel δ unifBoxDens` starting from
`x₀ ∈ Icc (1 - δ) (δ - 1)` when `1 ≤ δ < 2`:
`probTvDist ((rwMetropolisKernel δ unifBoxDens ^ n) x₀) (uniformMeasure (-1) 1) = (1 - δ⁻¹) ^ n`. -/
theorem probTvDist_rwMetropolisKernel_unifBoxDens_pow_of_mem {δ : ℝ} (hδ1 : 1 ≤ δ) (hδ2 : δ < 2)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (1 - δ) (δ - 1)) (n : ℕ) :
    probTvDist ((rwMetropolisKernel δ unifBoxDens ^ n) x₀)
        (TauCeti.Probability.uniformMeasure (-1) 1) =
      (1 - δ⁻¹) ^ n := by
  have hδ : 0 < δ := by linarith
  have hinv_nn : 0 ≤ δ⁻¹ := inv_nonneg.mpr hδ.le
  have hinv_le : δ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hδ1
  have hq_nonneg : 0 ≤ 1 - δ⁻¹ := sub_nonneg.mpr hinv_le
  have hq_le : 1 - δ⁻¹ ≤ 1 := sub_le_self 1 hinv_nn
  have ha_nonneg : 0 ≤ (1 - δ⁻¹) ^ n := pow_nonneg hq_nonneg n
  have ha_le : (1 - δ⁻¹) ^ n ≤ 1 := pow_le_one₀ hq_nonneg hq_le
  have h1a_nonneg : 0 ≤ 1 - (1 - δ⁻¹) ^ n := sub_nonneg.mpr ha_le
  have : IsMarkovKernel (rwMetropolisKernel δ unifBoxDens) :=
    isMarkovKernel_rwMetropolisKernel_unifBoxDens hδ
  have : IsMarkovKernel (rwMetropolisKernel δ unifBoxDens ^ n) := IsMarkovKernel.pow _ n
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-1) 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have hpow := rwMetropolisKernel_unifBoxDens_pow_apply_of_mem hδ1 hδ2 hx₀ n
  have hdiff (A : Set ℝ) :
      ((rwMetropolisKernel δ unifBoxDens ^ n) x₀).real A -
          (TauCeti.Probability.uniformMeasure (-1) 1).real A =
        (1 - δ⁻¹) ^ n *
          ((Measure.dirac x₀).real A - (TauCeti.Probability.uniformMeasure (-1) 1).real A) := by
    rw [hpow, Measure.real, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha_nonneg,
      ENNReal.toReal_ofReal h1a_nonneg]
    simp only [Measure.real]
    ring
  refine le_antisymm ?_ ?_
  · rw [probTvDist_eq_iSup_abs_measureReal_sub]
    refine ciSup_le fun A ↦ ?_
    by_cases hA : MeasurableSet A
    · rw [ciSup_pos hA, hdiff A, abs_mul, abs_of_nonneg ha_nonneg]
      have hdir : (Measure.dirac x₀).real A ∈ Icc (0 : ℝ) 1 :=
        ⟨measureReal_nonneg, (measureReal_mono (subset_univ A)).trans_eq probReal_univ⟩
      have hpi : (TauCeti.Probability.uniformMeasure (-1) 1).real A ∈ Icc (0 : ℝ) 1 :=
        ⟨measureReal_nonneg, (measureReal_mono (subset_univ A)).trans_eq probReal_univ⟩
      have habs :
          |(Measure.dirac x₀).real A - (TauCeti.Probability.uniformMeasure (-1) 1).real A| ≤ 1 :=
        abs_le.mpr ⟨by linarith [hdir.1, hpi.2], by linarith [hdir.2, hpi.1]⟩
      exact mul_le_of_le_one_right ha_nonneg habs
    · simp [hA, ha_nonneg]
  · have htv := abs_measureReal_sub_le_probTvDist ((rwMetropolisKernel δ unifBoxDens ^ n) x₀)
      (TauCeti.Probability.uniformMeasure (-1) 1) (measurableSet_singleton x₀)
    rw [hdiff {x₀}] at htv
    have hdir1 : (Measure.dirac x₀).real {x₀} = 1 := by simp [Measure.real]
    have hpi0 : (TauCeti.Probability.uniformMeasure (-1) 1).real {x₀} = 0 := by
      simp [Measure.real, uniformMeasure_singleton_eq_zero x₀]
    rw [hdir1, hpi0, sub_zero, mul_one, abs_of_nonneg ha_nonneg] at htv
    exact htv

/-- Starting at any `x₀ ∈ Icc (1 - δ) (δ - 1)` for `1 ≤ δ < 2`, `rwMetropolisKernel δ unifBoxDens`
has exact convergence rate `1 - δ⁻¹`. -/
theorem hasConvRate_rwMetropolisKernel_unifBoxDens_of_mem {δ : ℝ} (hδ1 : 1 ≤ δ) (hδ2 : δ < 2)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc (1 - δ) (δ - 1)) :
    HasConvRate (rwMetropolisKernel δ unifBoxDens) (TauCeti.Probability.uniformMeasure (-1) 1) x₀
      (1 - δ⁻¹) := by
  have hδ : 0 < δ := by linarith
  have hq_nonneg : 0 ≤ 1 - δ⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hδ1)
  rw [hasConvRate_iff]
  refine tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  dsimp only
  rw [probTvDist_rwMetropolisKernel_unifBoxDens_pow_of_mem hδ1 hδ2 hx₀ n,
    ← Real.rpow_natCast (1 - δ⁻¹) n, ← Real.rpow_mul hq_nonneg, mul_inv_cancel₀ hn_pos.ne',
    Real.rpow_one]

/-- Starting at `0`, `rwMetropolisKernel δ unifBoxDens` has exact convergence rate `1 - δ⁻¹`
whenever `1 ≤ δ < 2`. -/
theorem hasConvRate_rwMetropolisKernel_unifBoxDens_zero {δ : ℝ} (hδ1 : 1 ≤ δ) (hδ2 : δ < 2) :
    HasConvRate (rwMetropolisKernel δ unifBoxDens) (TauCeti.Probability.uniformMeasure (-1) 1) 0
      (1 - δ⁻¹) :=
  hasConvRate_rwMetropolisKernel_unifBoxDens_of_mem hδ1 hδ2 ⟨by linarith, by linarith⟩

/-- For `1 ≤ δ` and `y₀ ∈ Icc (-1) 1` with `δ - 1 < |y₀|`, the rejection probability of
`rwMetropolisKernel δ unifBoxDens` at `y₀` equals `(δ - 1 + |y₀|) / (2 * δ)`. -/
theorem rwRejProb_unifBoxDens_of_gt {δ : ℝ} (hδ1 : 1 ≤ δ)
    {y₀ : ℝ} (hy₀ : y₀ ∈ Icc (-1 : ℝ) 1) (hgt : δ - 1 < |y₀|) :
    rwRejProb δ unifBoxDens y₀ = (δ - 1 + |y₀|) / (2 * δ) := by
  have hδ : 0 < δ := by linarith
  rw [rwRejProb_eq_one_sub_integral hδ measurable_unifBoxDens y₀]
  have hfun : (fun y : ℝ ↦ (targetRatioAcceptProb unifBoxDens y₀ y).toReal) =
      (Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) := by
    ext y
    rw [targetRatioAcceptProb_unifBoxDens_of_mem hy₀ y]
    by_cases hy : y ∈ Icc (-1 : ℝ) 1 <;> simp [hy]
  have hint : ∫ y in (y₀ - δ)..(y₀ + δ), (targetRatioAcceptProb unifBoxDens y₀ y).toReal =
      δ + 1 - |y₀| := by
    rw [hfun, intervalIntegral.integral_of_le (by linarith),
      ← MeasureTheory.integral_Icc_eq_integral_Ioc,
      integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
      setIntegral_const, smul_eq_mul, mul_one, Icc_inter_Icc]
    have hinter : volume (Icc (max (-1) (y₀ - δ)) (min 1 (y₀ + δ))) =
        ENNReal.ofReal (δ + 1 - |y₀|) := by
      rw [Real.volume_Icc]
      rcases lt_or_gt_of_ne (by intro h0; rw [h0, abs_zero] at hgt; linarith : y₀ ≠ 0) with
          hy_neg | hy_pos
      · have hgt' : y₀ < 1 - δ := by
          rw [abs_of_neg hy_neg] at hgt; linarith
        have h1 : max (-1) (y₀ - δ) = -1 := max_eq_left (by linarith)
        have h2 : min 1 (y₀ + δ) = y₀ + δ := min_eq_right (by linarith)
        rw [h1, h2, abs_of_neg hy_neg]
        ring_nf
      · have hgt' : δ - 1 < y₀ := by
          rw [abs_of_pos hy_pos] at hgt; exact hgt
        have h1 : max (-1) (y₀ - δ) = y₀ - δ := max_eq_right (by linarith)
        have h2 : min 1 (y₀ + δ) = 1 := min_eq_left (by linarith)
        rw [h1, h2, abs_of_pos hy_pos]
        ring_nf
    rw [Measure.real, hinter, ENNReal.toReal_ofReal (by linarith [hy₀.1, hy₀.2, abs_le.mpr hy₀])]
  rw [hint]
  field_simp
  ring

/-- Lower bound on `probTvDist` for `y₀ ∈ Icc (-1) 1` with `δ - 1 < |y₀|`:
`((δ - 1 + |y₀|) / (2 * δ)) ^ n ≤
probTvDist ((rwMetropolisKernel δ unifBoxDens ^ n) y₀) (uniformMeasure (-1) 1)`. -/
theorem pow_le_probTvDist_rwMetropolisKernel_unifBoxDens_of_gt {δ : ℝ} (hδ1 : 1 ≤ δ)
    {y₀ : ℝ} (hy₀ : y₀ ∈ Icc (-1 : ℝ) 1) (hgt : δ - 1 < |y₀|) (n : ℕ) :
    ((δ - 1 + |y₀|) / (2 * δ)) ^ n ≤
      probTvDist ((rwMetropolisKernel δ unifBoxDens ^ n) y₀)
        (TauCeti.Probability.uniformMeasure (-1) 1) := by
  have hδ : 0 < δ := by linarith
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-1) 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  rw [← rwRejProb_unifBoxDens_of_gt hδ1 hy₀ hgt]
  exact rwRejProb_pow_le_probTvDist hδ measurable_unifBoxDens
    (uniformMeasure_singleton_eq_zero y₀) n

/-- Strict rate separation: when `1 ≤ δ` and `δ - 1 < |y₀|`,
`1 - δ⁻¹ < (δ - 1 + |y₀|) / (2 * δ)`. -/
theorem one_sub_inv_lt_rwRejProb_unifBoxDens {δ : ℝ} (hδ1 : 1 ≤ δ) {y₀ : ℝ} (hgt : δ - 1 < |y₀|) :
    1 - δ⁻¹ < (δ - 1 + |y₀|) / (2 * δ) := by
  have hδ : 0 < δ := by linarith
  have heq : 1 - δ⁻¹ = (δ - 1 + (δ - 1)) / (2 * δ) := by field_simp; ring
  rw [heq]
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

/-- Starting at `1` when `1 ≤ δ < 2`,
`1 / 2 ≤ convRateLower (rwMetropolisKernel δ unifBoxDens) (uniformMeasure (-1) 1) 1`. -/
theorem half_le_convRateLower_rwMetropolisKernel_unifBoxDens_one {δ : ℝ} (hδ1 : 1 ≤ δ)
    (hδ2 : δ < 2) :
    1 / 2 ≤ convRateLower (rwMetropolisKernel δ unifBoxDens)
      (TauCeti.Probability.uniformMeasure (-1) 1) 1 := by
  have hδ : 0 < δ := by linarith
  have : IsMarkovKernel (rwMetropolisKernel δ unifBoxDens) :=
    isMarkovKernel_rwMetropolisKernel_unifBoxDens hδ
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-1) 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  refine le_convRateLower_of_eventually_le zero_lt_one (by norm_num)
    (Eventually.of_forall fun n ↦ ?_)
  have hpow := pow_le_probTvDist_rwMetropolisKernel_unifBoxDens_of_gt hδ1
    ⟨by norm_num, le_rfl⟩ (by rw [abs_one]; linarith) n
  have hhalf : (δ - 1 + |(1 : ℝ)|) / (2 * δ) = 1 / 2 := by
    rw [abs_one]; field_simp; ring
  rw [hhalf] at hpow
  simpa only [one_mul] using hpow

/-- Starting at `-1` when `1 ≤ δ < 2`,
`1 / 2 ≤ convRateLower (rwMetropolisKernel δ unifBoxDens) (uniformMeasure (-1) 1) (-1)`. -/
theorem half_le_convRateLower_rwMetropolisKernel_unifBoxDens_neg_one {δ : ℝ} (hδ1 : 1 ≤ δ)
    (hδ2 : δ < 2) :
    1 / 2 ≤ convRateLower (rwMetropolisKernel δ unifBoxDens)
      (TauCeti.Probability.uniformMeasure (-1) 1) (-1) := by
  have hδ : 0 < δ := by linarith
  have : IsMarkovKernel (rwMetropolisKernel δ unifBoxDens) :=
    isMarkovKernel_rwMetropolisKernel_unifBoxDens hδ
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (-1) 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  refine le_convRateLower_of_eventually_le zero_lt_one (by norm_num)
    (Eventually.of_forall fun n ↦ ?_)
  have hpow := pow_le_probTvDist_rwMetropolisKernel_unifBoxDens_of_gt hδ1
    ⟨le_rfl, by norm_num⟩ (by rw [abs_neg, abs_one]; linarith) n
  have hhalf : (δ - 1 + |(-1 : ℝ)|) / (2 * δ) = 1 / 2 := by
    rw [abs_neg, abs_one]; field_simp; ring
  rw [hhalf] at hpow
  simpa only [one_mul] using hpow

/-- Summary of state-dependent convergence rates for `rwMetropolisKernel δ unifBoxDens`
(`1 ≤ δ < 2`): starting at `0` yields exact convergence rate `1 - δ⁻¹ < 1 / 2`, whereas starting
at `1` or `-1` yields lower convergence rate at least `1 / 2`. -/
theorem different_rates_rwMetropolisKernel_unifBoxDens {δ : ℝ} (hδ1 : 1 ≤ δ) (hδ2 : δ < 2) :
    HasConvRate (rwMetropolisKernel δ unifBoxDens) (TauCeti.Probability.uniformMeasure (-1) 1) 0
        (1 - δ⁻¹) ∧
      1 - δ⁻¹ < 1 / 2 ∧
      1 / 2 ≤ convRateLower (rwMetropolisKernel δ unifBoxDens)
        (TauCeti.Probability.uniformMeasure (-1) 1) 1 ∧
      1 / 2 ≤ convRateLower (rwMetropolisKernel δ unifBoxDens)
        (TauCeti.Probability.uniformMeasure (-1) 1) (-1) := by
  have hδ : 0 < δ := by linarith
  have hlt : 1 - δ⁻¹ < 1 / 2 := by
    have hinv : (1 / 2 : ℝ) < δ⁻¹ := by
      rw [one_div]
      exact inv_strictAnti₀ hδ hδ2
    linarith
  exact ⟨hasConvRate_rwMetropolisKernel_unifBoxDens_zero hδ1 hδ2, hlt,
    half_le_convRateLower_rwMetropolisKernel_unifBoxDens_one hδ1 hδ2,
    half_le_convRateLower_rwMetropolisKernel_unifBoxDens_neg_one hδ1 hδ2⟩

end UniformDifferentRates

end Papers.arxiv_2008_02455
