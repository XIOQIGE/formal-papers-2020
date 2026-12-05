module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven A. Frank, Frank J. Bruggeman, "The
   fundamental equations of change in statistical ensembles and biological populations",
   arXiv:2010.14544 (v1), https://arxiv.org/abs/2010.14544v1, DOI:
   https://doi.org/10.3390/e22121395. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2010_14544.PriceEquation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Continuous-Time Moment Dynamics and Equivalence with the Price Equation

This module formalizes the continuous-time moment-dynamics equation of Nicholson et al. and its
equivalence with the differential limit of the Price equation from Steven A. Frank and
Frank J. Bruggeman, *The fundamental equations of change in statistical ensembles and biological
populations* (`arXiv:2010.14544v1`).

## Main declarations

- `Papers.arxiv_2010_14544.surprisalRate`: instantaneous rate of change
  $\dot{I}_i = -\dot{p}_i / p_i$ of the surprisal $I_i = -\ln p_i$.
- `Papers.arxiv_2010_14544.relativeRate`: instantaneous relative frequency rate
  $\phi_i = \dot{p}_i / p_i = -\dot{I}_i$.
- `Papers.arxiv_2010_14544.hasDerivAt_surprisal`,
  `Papers.arxiv_2010_14544.integral_surprisalRate_eq_zero`,
  `Papers.arxiv_2010_14544.nicholson_moment_equation`,
  `Papers.arxiv_2010_14544.nicholson_moment_equation_integral`: derivative of $I_i = -\ln p_i$,
  vanishing mean surprisal rate, and Nicholson et al.'s moment-dynamics equation
  $\frac{\mathrm{d}\langle A \rangle}{\mathrm{d}t} = -\mathrm{Cov}(A, \dot{I}) +
  \langle \dot{A} \rangle$.
- `Papers.arxiv_2010_14544.tendsto_inv_mul_fitnessExcess`,
  `Papers.arxiv_2010_14544.tendsto_price_selection_term`,
  `Papers.arxiv_2010_14544.tendsto_price_intrinsic_term`,
  `Papers.arxiv_2010_14544.tendsto_price_equation_diffQuot`: differential-limit derivation
  recovering Nicholson et al.'s equation from the discrete Price equation.
- `Papers.arxiv_2010_14544.hasDerivAt_relativeRate`,
  `Papers.arxiv_2010_14544.canonical_price_equation_continuous`,
  `Papers.arxiv_2010_14544.canonical_price_equation_continuous_variance`: continuous-time
  canonical conservation-law Price equation $\dot{\mathbf{p}} \cdot \boldsymbol{\phi} +
  \mathbf{p} \cdot \dot{\boldsymbol{\phi}} = 0$.
- `Papers.arxiv_2010_14544.exists_moment_dynamics_nontrivial`: joint non-vacuity witness on
  `Fin 3`.

## Source correspondence

In `natPhys.tex`:
- Lines 77--80 (, Nicholson et al. moment-dynamics equation):
  `surprisalRate`, `hasDerivAt_surprisal`, `nicholson_moment_equation`,
  `nicholson_moment_equation_integral`.
- Line 116 (differential limit $\boldsymbol{\phi} \to \mathrm{d}\mathbf{p}/\mathbf{p} =
  \mathrm{d}\ln\mathbf{p} = -\dot{I}$ linking Eq. 2 to Eq. 1):
  `relativeRate`, `tendsto_inv_mul_fitnessExcess`, `tendsto_price_selection_term`,
  `tendsto_price_intrinsic_term`, `tendsto_price_equation_diffQuot`.
- Lines 118--122, 130--141 ( in continuous time):
  `mean_relativeRate_eq_zero`, `hasDerivAt_relativeRate`,
  `canonical_price_equation_continuous`, `canonical_price_equation_continuous_variance`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Topology
open Filter MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2010_14544

section SurprisalAndRelativeRates

variable {X : Type*}

/-- Instantaneous rate of change $\dot{I}_i = -\dot{p}_i / p_i$ of the surprisal
$I_i = -\ln p_i$ along a differentiable probability path. -/
@[expose] noncomputable def surprisalRate (p p' : X → ℝ) (i : X) : ℝ :=
  -(p' i / p i)

/-- Definitional unfolding of `surprisalRate`. -/
lemma surprisalRate_def (p p' : X → ℝ) :
    surprisalRate p p' = fun i ↦ -(p' i / p i) :=
  rfl

/-- Pointwise evaluation of `surprisalRate`. -/
@[simp]
lemma surprisalRate_apply (p p' : X → ℝ) (i : X) :
    surprisalRate p p' i = -(p' i / p i) :=
  rfl

/-- Instantaneous relative frequency change $\phi_i = \dot{p}_i / p_i$ (the continuous-time
counterpart of Fisher's average excess and $-\dot{I}_i$). -/
@[expose] noncomputable def relativeRate (p p' : X → ℝ) (i : X) : ℝ :=
  p' i / p i

/-- Definitional unfolding of `relativeRate`. -/
lemma relativeRate_def (p p' : X → ℝ) :
    relativeRate p p' = fun i ↦ p' i / p i :=
  rfl

/-- Pointwise evaluation of `relativeRate`. -/
@[simp]
lemma relativeRate_apply (p p' : X → ℝ) (i : X) :
    relativeRate p p' i = p' i / p i :=
  rfl

/-- The continuous-time Fisher average excess equals minus the surprisal rate:
$\phi_i = -\dot{I}_i$. -/
lemma relativeRate_eq_neg_surprisalRate (p p' : X → ℝ) (i : X) :
    relativeRate p p' i = -surprisalRate p p' i := by
  simp [relativeRate_apply, surprisalRate_apply]

/-- Derivative of the surprisal $I_i(s) = \mathrm{surprisal}(p_i(s)) = -\ln p_i(s)$ at `t`:
$\dot{I}_i(t) = -\dot{p}_i(t) / p_i(t)$. -/
theorem hasDerivAt_surprisal {p : ℝ → X → ℝ} {p' : X → ℝ} {t : ℝ} (i : X)
    (hp_pos : 0 < p t i) (hp_deriv : HasDerivAt (fun s ↦ p s i) (p' i) t) :
    HasDerivAt (fun s ↦ surprisal (p s i)) (surprisalRate (p t) p' i) t := by
  simp_rw [surprisal_def]
  exact (hp_deriv.log hp_pos.ne').neg

/-- Derivative of $\ln p_i(s)$ at `t` equals `relativeRate (p t) p' i`. -/
theorem hasDerivAt_log_prob {p : ℝ → X → ℝ} {p' : X → ℝ} {t : ℝ} (i : X)
    (hp_pos : 0 < p t i) (hp_deriv : HasDerivAt (fun s ↦ p s i) (p' i) t) :
    HasDerivAt (fun s ↦ Real.log (p s i)) (relativeRate (p t) p' i) t :=
  hp_deriv.log hp_pos.ne'

end SurprisalAndRelativeRates

section FiniteMeasureHelpers

variable {X : Type*}

private lemma measurable_of_finite [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (f : X → ℝ) : Measurable f := fun s _ ↦ (Set.toFinite (f ⁻¹' s)).measurableSet

private lemma memLp_two_toPMF_toMeasure [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {p : X → ℝ} (hp : IsProbDist p) (f : X → ℝ) :
    MemLp f 2 hp.toPMF.toMeasure := by
  have hm : AEStronglyMeasurable f hp.toPMF.toMeasure :=
    (measurable_of_finite f).aestronglyMeasurable
  let C : ℝ := ∑ i : X, |f i|
  refine MemLp.of_bound hm C (ae_of_all _ fun i ↦ ?_)
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (f j)) (Finset.mem_univ i)

private lemma covariance_toPMF_toMeasure_eq_sub [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {p : X → ℝ} (hp : IsProbDist p) (f g : X → ℝ) :
    cov[f, g; hp.toPMF.toMeasure] =
      discreteMean p (fun i ↦ f i * g i) - discreteMean p f * discreteMean p g := by
  have hf : MemLp f 2 hp.toPMF.toMeasure := memLp_two_toPMF_toMeasure hp f
  have hg : MemLp g 2 hp.toPMF.toMeasure := memLp_two_toPMF_toMeasure hp g
  rw [covariance_eq_sub hf hg, discreteMean_eq_integral_toMeasure hp,
    discreteMean_eq_integral_toMeasure hp, discreteMean_eq_integral_toMeasure hp]
  rfl

end FiniteMeasureHelpers

section NicholsonMomentDynamics

variable {X : Type*}

/-- Conservation of total probability $\sum_i p_i(s) = 1$ in a neighborhood of `t` implies that
the time derivatives sum to zero: $\sum_i \dot{p}_i(t) = 0$. -/
theorem sum_deriv_eq_zero_of_eventually_isProbDist [Fintype X] {p : ℝ → X → ℝ} {p' : X → ℝ}
    {t : ℝ} (hp_near : ∀ᶠ s in 𝓝 t, IsProbDist (p s))
    (hp_deriv : ∀ i, HasDerivAt (fun s ↦ p s i) (p' i) t) :
    ∑ i : X, p' i = 0 := by
  have hsum_deriv : HasDerivAt (fun s ↦ ∑ i : X, p s i) (∑ i : X, p' i) t :=
    HasDerivAt.fun_sum fun i _ ↦ hp_deriv i
  have hconst_deriv : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 t := hasDerivAt_const t (1 : ℝ)
  have heq : (fun s ↦ ∑ i : X, p s i) =ᶠ[𝓝 t] fun _ : ℝ ↦ (1 : ℝ) := by
    filter_upwards [hp_near] with s hs
    exact hs.sum_eq_one
  exact hsum_deriv.unique (hconst_deriv.congr_of_eventuallyEq heq)

/-- Mean conservation for continuous-time relative rates:
$\sum_i p_i(t) \phi_i(t) = \sum_i \dot{p}_i(t) = 0$. -/
theorem mean_relativeRate_eq_zero [Fintype X] {p : ℝ → X → ℝ} {p' : X → ℝ} {t : ℝ}
    (hp_near : ∀ᶠ s in 𝓝 t, IsProbDist (p s)) (hp_pos : ∀ i, 0 < p t i)
    (hp_deriv : ∀ i, HasDerivAt (fun s ↦ p s i) (p' i) t) :
    discreteMean (p t) (relativeRate (p t) p') = 0 := by
  rw [discreteMean_def]
  calc ∑ i : X, p t i * relativeRate (p t) p' i
      = ∑ i : X, p' i := Finset.sum_congr rfl fun i _ ↦ by
          rw [relativeRate_apply, mul_div_cancel₀ _ (hp_pos i).ne']
    _ = 0 := sum_deriv_eq_zero_of_eventually_isProbDist hp_near hp_deriv

/-- Measure-integral form of `mean_relativeRate_eq_zero`. -/
theorem integral_relativeRate_eq_zero [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {p : ℝ → X → ℝ} {p' : X → ℝ} {t : ℝ}
    (hp_near : ∀ᶠ s in 𝓝 t, IsProbDist (p s)) (hp_pos : ∀ i, 0 < p t i)
    (hp_deriv : ∀ i, HasDerivAt (fun s ↦ p s i) (p' i) t) :
    ∫ i, relativeRate (p t) p' i ∂(hp_near.self_of_nhds.toPMF.toMeasure) = 0 := by
  rw [← discreteMean_eq_integral_toMeasure hp_near.self_of_nhds]
  exact mean_relativeRate_eq_zero hp_near hp_pos hp_deriv

/-- The population mean of the surprisal rate $\dot{I}_i(t) = -\dot{p}_i(t) / p_i(t)$ vanishes:
$\langle \dot{I}(t) \rangle = 0$. -/
theorem integral_surprisalRate_eq_zero [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {p : ℝ → X → ℝ} {p' : X → ℝ} {t : ℝ}
    (hp_near : ∀ᶠ s in 𝓝 t, IsProbDist (p s)) (hp_pos : ∀ i, 0 < p t i)
    (hp_deriv : ∀ i, HasDerivAt (fun s ↦ p s i) (p' i) t) :
    ∫ i, surprisalRate (p t) p' i ∂(hp_near.self_of_nhds.toPMF.toMeasure) = 0 := by
  rw [← discreteMean_eq_integral_toMeasure hp_near.self_of_nhds, discreteMean_def]
  calc ∑ i : X, p t i * surprisalRate (p t) p' i
      = ∑ i : X, -(p' i) := Finset.sum_congr rfl fun i _ ↦ by
          rw [surprisalRate_apply, mul_neg, mul_div_cancel₀ _ (hp_pos i).ne']
    _ = -(∑ i : X, p' i) := by rw [Finset.sum_neg_distrib]
    _ = 0 := by rw [sum_deriv_eq_zero_of_eventually_isProbDist hp_near hp_deriv, neg_zero]

/-- Covariance identity in continuous time:
$-\mathrm{Cov}_{p(t)}(A(t), \dot{I}(t)) = \sum_i \dot{p}_i(t) A_i(t)$. -/
theorem neg_covariance_surprisalRate_eq [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {p : ℝ → X → ℝ} {p' : X → ℝ} {t : ℝ}
    (hp_near : ∀ᶠ s in 𝓝 t, IsProbDist (p s)) (hp_pos : ∀ i, 0 < p t i)
    (hp_deriv : ∀ i, HasDerivAt (fun s ↦ p s i) (p' i) t) (A : X → ℝ) :
    -cov[A, surprisalRate (p t) p'; hp_near.self_of_nhds.toPMF.toMeasure] =
      ∑ i : X, p' i * A i := by
  have hp_t := hp_near.self_of_nhds
  rw [covariance_toPMF_toMeasure_eq_sub hp_t,
    discreteMean_eq_integral_toMeasure hp_t (surprisalRate (p t) p'),
    integral_surprisalRate_eq_zero hp_near hp_pos hp_deriv, mul_zero, sub_zero, discreteMean_def]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [surprisalRate_apply]
  field_simp [(hp_pos i).ne']

/-- Nicholson et al.'s moment-dynamics equation for locally defined probability curves:
$\frac{\mathrm{d}}{\mathrm{d}t}\langle A \rangle(t) =
-\mathrm{Cov}_{p(t)}(A(t), \dot{I}(t)) + \langle \dot{A}(t) \rangle_{p(t)}$. -/
theorem nicholson_moment_equation [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {p : ℝ → X → ℝ} {p' : X → ℝ} {A : ℝ → X → ℝ} {A' : X → ℝ} {t : ℝ}
    (hp_near : ∀ᶠ s in 𝓝 t, IsProbDist (p s)) (hp_pos : ∀ i, 0 < p t i)
    (hp_deriv : ∀ i, HasDerivAt (fun s ↦ p s i) (p' i) t)
    (hA_deriv : ∀ i, HasDerivAt (fun s ↦ A s i) (A' i) t) :
    HasDerivAt (fun s ↦ discreteMean (p s) (A s))
      (-cov[A t, surprisalRate (p t) p'; hp_near.self_of_nhds.toPMF.toMeasure] +
        ∫ i, A' i ∂(hp_near.self_of_nhds.toPMF.toMeasure)) t := by
  have hterm : ∀ i : X,
      HasDerivAt (fun s ↦ p s i * A s i) (p' i * A t i + p t i * A' i) t :=
    fun i ↦ (hp_deriv i).mul (hA_deriv i)
  have hsum : HasDerivAt (fun s ↦ discreteMean (p s) (A s))
      (∑ i : X, (p' i * A t i + p t i * A' i)) t :=
    HasDerivAt.fun_sum fun i _ ↦ hterm i
  have hrhs :
      (∑ i : X, (p' i * A t i + p t i * A' i)) =
        -cov[A t, surprisalRate (p t) p'; hp_near.self_of_nhds.toPMF.toMeasure] +
          ∫ i, A' i ∂(hp_near.self_of_nhds.toPMF.toMeasure) := by
    rw [Finset.sum_add_distrib, neg_covariance_surprisalRate_eq hp_near hp_pos hp_deriv (A t),
      ← discreteMean_eq_integral_toMeasure hp_near.self_of_nhds, discreteMean_def]
  simpa only [hrhs] using hsum

/-- Measure-integral form of Nicholson et al.'s moment-dynamics equation for a global
probability-distribution path `p : ℝ → X → ℝ`. -/
theorem nicholson_moment_equation_integral [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {p : ℝ → X → ℝ} (hp : ∀ s, IsProbDist (p s))
    {p' : X → ℝ} {A : ℝ → X → ℝ} {A' : X → ℝ} {t : ℝ} (hp_pos : ∀ i, 0 < p t i)
    (hp_deriv : ∀ i, HasDerivAt (fun s ↦ p s i) (p' i) t)
    (hA_deriv : ∀ i, HasDerivAt (fun s ↦ A s i) (A' i) t) :
    HasDerivAt (fun s ↦ ∫ i, A s i ∂((hp s).toPMF.toMeasure))
      (-cov[A t, surprisalRate (p t) p'; (hp t).toPMF.toMeasure] +
        ∫ i, A' i ∂((hp t).toPMF.toMeasure)) t := by
  have h := nicholson_moment_equation (Eventually.of_forall hp) hp_pos hp_deriv hA_deriv
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
  exact (discreteMean_eq_integral_toMeasure (hp s) (A s)).symm

end NicholsonMomentDynamics

section PriceDifferentialLimitEquivalence

variable {X : Type*}

/-- Convergence of the scaled discrete Fisher excess $h^{-1}\phi_i(t, t+h)$ to the continuous
relative rate $\frac{\mathrm{d}}{\mathrm{d}t}\ln p_i(t) = \dot{p}_i(t)/p_i(t) = -\dot{I}_i(t)$ as
$h \to 0$. -/
theorem tendsto_inv_mul_fitnessExcess {p : ℝ → X → ℝ} {p' : X → ℝ} {t : ℝ} (i : X)
    (hp_pos : 0 < p t i) (hp_deriv : HasDerivAt (fun s ↦ p s i) (p' i) t) :
    Tendsto (fun h : ℝ ↦ h⁻¹ * fitnessExcess (p t) (p (t + h)) i)
      (𝓝[≠] 0) (𝓝 (deriv (fun s ↦ Real.log (p s i)) t)) ∧
      deriv (fun s ↦ Real.log (p s i)) t = -surprisalRate (p t) p' i := by
  have hlog : deriv (fun s ↦ Real.log (p s i)) t = -surprisalRate (p t) p' i := by
    rw [(hasDerivAt_log_prob i hp_pos hp_deriv).deriv, relativeRate_eq_neg_surprisalRate]
  refine ⟨?_, hlog⟩
  have hslope : Tendsto (fun h : ℝ ↦ h⁻¹ * (p (t + h) i - p t i)) (𝓝[≠] 0) (𝓝 (p' i)) := by
    simpa only [smul_eq_mul] using (hasDerivAt_iff_tendsto_slope_zero.mp hp_deriv)
  have hdiv : Tendsto (fun h : ℝ ↦ (h⁻¹ * (p (t + h) i - p t i)) / p t i)
      (𝓝[≠] 0) (𝓝 (p' i / p t i)) :=
    hslope.div_const (p t i)
  rw [hlog, surprisalRate_apply, neg_neg]
  refine hdiv.congr' (Eventually.of_forall fun h ↦ ?_)
  simp only [fitnessExcess_apply, mul_div_assoc]

private lemma tendsto_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {g : ι → ℝ}
    {l : Filter ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun h ↦ ∑ i ∈ s, f i h) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Convergence of the selection covariance term $\mathrm{Cov}_{p(t)}(h^{-1}\boldsymbol{\phi}(t,
t+h), \mathbf{z}(t))$ of the discrete Price equation to $-\mathrm{Cov}_{p(t)}(\mathbf{z}(t),
\dot{I}(t))$ as $h \to 0$. -/
theorem tendsto_price_selection_term [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {p : ℝ → X → ℝ} {p' : X → ℝ} {t : ℝ} (hp_near : ∀ᶠ s in 𝓝 t, IsProbDist (p s))
    (hp_pos : ∀ i, 0 < p t i) (hp_deriv : ∀ i, HasDerivAt (fun s ↦ p s i) (p' i) t)
    (z : X → ℝ) :
    Tendsto (fun h : ℝ ↦
        cov[fun i ↦ h⁻¹ * fitnessExcess (p t) (p (t + h)) i, z;
          hp_near.self_of_nhds.toPMF.toMeasure])
      (𝓝[≠] 0) (𝓝 (-cov[z, surprisalRate (p t) p'; hp_near.self_of_nhds.toPMF.toMeasure])) := by
  have hp_t := hp_near.self_of_nhds
  have hshift : Tendsto (fun h : ℝ ↦ t + h) (𝓝[≠] 0) (𝓝 t) := by
    have hcont : ContinuousAt (fun h : ℝ ↦ t + h) 0 := continuousAt_const.add continuousAt_id
    simpa only [add_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hprob_h : ∀ᶠ h in 𝓝[≠] 0, IsProbDist (p (t + h)) := hshift.eventually hp_near
  have hsupp : ∀ i, p t i = 0 → ∀ (q : X → ℝ), q i = 0 := fun i h0 _ ↦
    False.elim ((hp_pos i).ne' h0)
  have hcov_eq : (fun h : ℝ ↦
      cov[fun i ↦ h⁻¹ * fitnessExcess (p t) (p (t + h)) i, z; hp_t.toPMF.toMeasure]) =ᶠ[𝓝[≠] 0]
      fun h : ℝ ↦ ∑ i : X, (h⁻¹ * (p (t + h) i - p t i)) * z i := by
    filter_upwards [hprob_h] with h hh
    rw [covariance_const_mul_left, ← dot_eq_covariance_fitnessExcess hp_t hh
      (fun i hi ↦ hsupp i hi _) z, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hterm : ∀ i ∈ (Finset.univ : Finset X),
      Tendsto (fun h : ℝ ↦ (h⁻¹ * (p (t + h) i - p t i)) * z i)
        (𝓝[≠] 0) (𝓝 (p' i * z i)) := by
    intro i _
    have hslope : Tendsto (fun h : ℝ ↦ h⁻¹ * (p (t + h) i - p t i)) (𝓝[≠] 0) (𝓝 (p' i)) := by
      simpa only [smul_eq_mul] using (hasDerivAt_iff_tendsto_slope_zero.mp (hp_deriv i))
    exact hslope.mul_const (z i)
  have hsum : Tendsto (fun h : ℝ ↦ ∑ i : X, (h⁻¹ * (p (t + h) i - p t i)) * z i)
      (𝓝[≠] 0) (𝓝 (∑ i : X, p' i * z i)) :=
    tendsto_finset_sum Finset.univ hterm
  rw [← neg_covariance_surprisalRate_eq hp_near hp_pos hp_deriv z] at hsum
  exact hsum.congr' hcov_eq.symm

/-- Convergence of the intrinsic reference-frame change term
$\mathbf{p}(t+h) \cdot h^{-1}\Delta\mathbf{z}(t, t+h)$ of the discrete Price equation to
$\langle \dot{\mathbf{z}}(t) \rangle_{p(t)}$ as $h \to 0$. -/
theorem tendsto_price_intrinsic_term [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {p : ℝ → X → ℝ} {p' : X → ℝ} {z : ℝ → X → ℝ} {z' : X → ℝ} {t : ℝ}
    (hp_near : ∀ᶠ s in 𝓝 t, IsProbDist (p s))
    (hp_deriv : ∀ i, HasDerivAt (fun s ↦ p s i) (p' i) t)
    (hz_deriv : ∀ i, HasDerivAt (fun s ↦ z s i) (z' i) t) :
    Tendsto (fun h : ℝ ↦
        discreteMean (p (t + h)) (fun i ↦ h⁻¹ * (z (t + h) i - z t i)))
      (𝓝[≠] 0) (𝓝 (∫ i, z' i ∂(hp_near.self_of_nhds.toPMF.toMeasure))) := by
  have hp_t := hp_near.self_of_nhds
  rw [← discreteMean_eq_integral_toMeasure hp_t, discreteMean_def]
  refine tendsto_finset_sum Finset.univ fun i _ ↦ ?_
  have hp_cont : Tendsto (fun h : ℝ ↦ p (t + h) i) (𝓝[≠] 0) (𝓝 (p t i)) := by
    have hc : ContinuousAt (fun h : ℝ ↦ p (t + h) i) 0 := by
      have h0 : ContinuousAt (fun s : ℝ ↦ p s i) (t + 0) := by
        simpa only [add_zero] using (hp_deriv i).continuousAt
      exact h0.comp (continuousAt_const.add continuousAt_id)
    simpa only [add_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hz_slope : Tendsto (fun h : ℝ ↦ h⁻¹ * (z (t + h) i - z t i)) (𝓝[≠] 0) (𝓝 (z' i)) := by
    simpa only [smul_eq_mul] using (hasDerivAt_iff_tendsto_slope_zero.mp (hz_deriv i))
  exact hp_cont.mul hz_slope

/-- Full differential-limit equivalence between the discrete Price equation and Nicholson et al.'s
moment-dynamics equation: on a punctured neighborhood of $h = 0$, the difference quotient of the
mean equals the sum of the scaled Price-equation covariance and intrinsic-change terms, and both
converge to $-\mathrm{Cov}_{p(t)}(z(t), \dot{I}(t)) + \langle \dot{z}(t) \rangle_{p(t)}$. -/
theorem tendsto_price_equation_diffQuot [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {p : ℝ → X → ℝ} {p' : X → ℝ} {z : ℝ → X → ℝ} {z' : X → ℝ}
    {t : ℝ} (hp_near : ∀ᶠ s in 𝓝 t, IsProbDist (p s)) (hp_pos : ∀ i, 0 < p t i)
    (hp_deriv : ∀ i, HasDerivAt (fun s ↦ p s i) (p' i) t)
    (hz_deriv : ∀ i, HasDerivAt (fun s ↦ z s i) (z' i) t) :
    (∀ᶠ h in 𝓝[≠] 0,
      h⁻¹ * (discreteMean (p (t + h)) (z (t + h)) - discreteMean (p t) (z t)) =
        cov[fun i ↦ h⁻¹ * fitnessExcess (p t) (p (t + h)) i, z t;
          hp_near.self_of_nhds.toPMF.toMeasure] +
        discreteMean (p (t + h)) (fun i ↦ h⁻¹ * (z (t + h) i - z t i))) ∧
      Tendsto (fun h : ℝ ↦
        cov[fun i ↦ h⁻¹ * fitnessExcess (p t) (p (t + h)) i, z t;
          hp_near.self_of_nhds.toPMF.toMeasure] +
        discreteMean (p (t + h)) (fun i ↦ h⁻¹ * (z (t + h) i - z t i)))
        (𝓝[≠] 0)
        (𝓝 (-cov[z t, surprisalRate (p t) p'; hp_near.self_of_nhds.toPMF.toMeasure] +
          ∫ i, z' i ∂(hp_near.self_of_nhds.toPMF.toMeasure))) := by
  have hp_t := hp_near.self_of_nhds
  have hshift : Tendsto (fun h : ℝ ↦ t + h) (𝓝[≠] 0) (𝓝 t) := by
    have hcont : ContinuousAt (fun h : ℝ ↦ t + h) 0 := continuousAt_const.add continuousAt_id
    simpa only [add_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hprob_h : ∀ᶠ h in 𝓝[≠] 0, IsProbDist (p (t + h)) := hshift.eventually hp_near
  refine ⟨?_, ?_⟩
  · filter_upwards [hprob_h] with h hh
    rw [price_equation (p t) (p (t + h)) (z t) (z (t + h)), mul_add, covariance_const_mul_left,
      ← dot_eq_covariance_fitnessExcess hp_t hh (fun i hi ↦ False.elim ((hp_pos i).ne' hi)) (z t),
      Finset.mul_sum, discreteMean_def, discreteMean_def, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  · exact (tendsto_price_selection_term hp_near hp_pos hp_deriv (z t)).add
      (tendsto_price_intrinsic_term hp_near hp_deriv hz_deriv)

end PriceDifferentialLimitEquivalence

section ContinuousCanonicalConservation

variable {X : Type*}

/-- Quotient-rule derivative of the continuous-time relative rate $\phi_i(s) = \dot{p}_i(s) /
p_i(s)$ when $p_i$ is twice differentiable at `t` and $p_i(t) > 0$. -/
theorem hasDerivAt_relativeRate {p p' : ℝ → X → ℝ} {p'' : X → ℝ} {t : ℝ} (i : X)
    (hp_pos : 0 < p t i) (hp_deriv : HasDerivAt (fun s ↦ p s i) (p' t i) t)
    (hp'_deriv : HasDerivAt (fun s ↦ p' s i) (p'' i) t) :
    HasDerivAt (fun s ↦ relativeRate (p s) (p' s) i)
      ((p'' i * p t i - p' t i * p' t i) / p t i ^ 2) t := by
  dsimp only [relativeRate_def]
  exact hp'_deriv.div hp_deriv hp_pos.ne'

/-- Continuous-time canonical conservation-law Price equation:
$\dot{\mathbf{p}} \cdot \boldsymbol{\phi} + \mathbf{p} \cdot \dot{\boldsymbol{\phi}} = 0$. -/
theorem canonical_price_equation_continuous [Fintype X] {p p' : ℝ → X → ℝ} {φ' : X → ℝ} {t : ℝ}
    (hp_near : ∀ᶠ s in 𝓝 t, IsProbDist (p s)) (hp_pos : ∀ i, 0 < p t i)
    (hp_deriv : ∀ᶠ s in 𝓝 t, ∀ i, HasDerivAt (fun u ↦ p u i) (p' s i) s)
    (hφ_deriv : ∀ i, HasDerivAt (fun s ↦ relativeRate (p s) (p' s) i) (φ' i) t) :
    (∑ i : X, p' t i * relativeRate (p t) (p' t) i) + discreteMean (p t) φ' = 0 := by
  have hpos_near : ∀ᶠ s in 𝓝 t, ∀ i : X, 0 < p s i := by
    rw [eventually_all]
    intro i
    have hcont : ContinuousAt (fun s ↦ p s i) t := (hp_deriv.self_of_nhds i).continuousAt
    exact hcont.eventually (Ioi_mem_nhds (hp_pos i))
  have hmean_zero : (fun s ↦ discreteMean (p s) (relativeRate (p s) (p' s))) =ᶠ[𝓝 t]
      fun _ : ℝ ↦ (0 : ℝ) := by
    filter_upwards [hp_near.eventually_nhds, hp_deriv, hpos_near] with s hs_prob hs_deriv hs_pos
    exact mean_relativeRate_eq_zero hs_prob hs_pos hs_deriv
  have hterm : ∀ i : X,
      HasDerivAt (fun s ↦ p s i * relativeRate (p s) (p' s) i)
        (p' t i * relativeRate (p t) (p' t) i + p t i * φ' i) t :=
    fun i ↦ (hp_deriv.self_of_nhds i).mul (hφ_deriv i)
  have hsum_deriv : HasDerivAt (fun s ↦ discreteMean (p s) (relativeRate (p s) (p' s)))
      (∑ i : X, (p' t i * relativeRate (p t) (p' t) i + p t i * φ' i)) t :=
    HasDerivAt.fun_sum fun i _ ↦ hterm i
  have hconst_deriv : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 t := hasDerivAt_const t (0 : ℝ)
  have heq := hsum_deriv.unique (hconst_deriv.congr_of_eventuallyEq hmean_zero)
  simpa only [Finset.sum_add_distrib, discreteMean_def] using heq

/-- Variance-expectation formulation of the continuous-time canonical conservation-law Price
equation: $\mathrm{Var}_{p(t)}(\boldsymbol{\phi}(t)) +
\langle \dot{\boldsymbol{\phi}}(t) \rangle_{p(t)} = 0$. -/
theorem canonical_price_equation_continuous_variance [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {p p' : ℝ → X → ℝ} {φ' : X → ℝ} {t : ℝ}
    (hp_near : ∀ᶠ s in 𝓝 t, IsProbDist (p s)) (hp_pos : ∀ i, 0 < p t i)
    (hp_deriv : ∀ᶠ s in 𝓝 t, ∀ i, HasDerivAt (fun u ↦ p u i) (p' s i) s)
    (hφ_deriv : ∀ i, HasDerivAt (fun s ↦ relativeRate (p s) (p' s) i) (φ' i) t) :
    Var[relativeRate (p t) (p' t); hp_near.self_of_nhds.toPMF.toMeasure] +
      ∫ i, φ' i ∂(hp_near.self_of_nhds.toPMF.toMeasure) = 0 := by
  have hp_t := hp_near.self_of_nhds
  have hmem : AEMeasurable (relativeRate (p t) (p' t)) hp_t.toPMF.toMeasure :=
    (measurable_of_finite _).aemeasurable
  have hvar : Var[relativeRate (p t) (p' t); hp_t.toPMF.toMeasure] =
      ∑ i : X, p' t i * relativeRate (p t) (p' t) i := by
    rw [← covariance_self hmem]
    have hneg := neg_covariance_surprisalRate_eq hp_near hp_pos (hp_deriv.self_of_nhds)
      (relativeRate (p t) (p' t))
    have hsr : surprisalRate (p t) (p' t) = -relativeRate (p t) (p' t) := by
      ext i; simp [surprisalRate_apply, relativeRate_apply]
    rw [hsr, covariance_neg_right, neg_neg] at hneg
    exact hneg
  rw [hvar, ← discreteMean_eq_integral_toMeasure hp_t]
  exact canonical_price_equation_continuous hp_near hp_pos hp_deriv hφ_deriv

end ContinuousCanonicalConservation

section NonVacuityWitness

private noncomputable def quadPath (s : ℝ) : Fin 3 → ℝ :=
  ![1 / 3 + s + s ^ 2, 1 / 3 + s - 2 * s ^ 2, 1 / 3 - 2 * s + s ^ 2]

private noncomputable def quadPathDeriv (s : ℝ) : Fin 3 → ℝ :=
  ![1 + 2 * s, 1 - 4 * s, -2 + 2 * s]

private noncomputable def quadObs (s : ℝ) : Fin 3 → ℝ :=
  ![1 + s, 2 + 3 * s, 4 - s]

private lemma quadPath_pos_near : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i : Fin 3, 0 < quadPath s i := by
  rw [eventually_all]
  intro i
  have hcont : ContinuousAt (fun s ↦ quadPath s i) 0 := by
    fin_cases i <;> dsimp [quadPath] <;> fun_prop
  refine hcont.eventually (Ioi_mem_nhds ?_)
  fin_cases i <;> norm_num [quadPath]

private lemma quadPath_isProbDist_near : ∀ᶠ s in 𝓝 (0 : ℝ), IsProbDist (quadPath s) := by
  filter_upwards [quadPath_pos_near] with s hs_pos
  rw [isProbDist_iff]
  refine ⟨fun i ↦ (hs_pos i).le, ?_⟩
  simp [quadPath, Fin.sum_univ_three]
  ring

private lemma quadPath_hasDerivAt (s : ℝ) (i : Fin 3) :
    HasDerivAt (fun u ↦ quadPath u i) (quadPathDeriv s i) s := by
  fin_cases i
  · dsimp [quadPath, quadPathDeriv]
    exact (((hasDerivAt_const s (1 / 3 : ℝ)).add (hasDerivAt_id s)).add
      (hasDerivAt_pow 2 s)).congr_deriv (by norm_num)
  · dsimp [quadPath, quadPathDeriv]
    exact (((hasDerivAt_const s (1 / 3 : ℝ)).add (hasDerivAt_id s)).sub
      ((hasDerivAt_pow 2 s).const_mul 2)).congr_deriv (by norm_num; ring)
  · dsimp [quadPath, quadPathDeriv]
    exact (((hasDerivAt_const s (1 / 3 : ℝ)).sub ((hasDerivAt_id s).const_mul 2)).add
      (hasDerivAt_pow 2 s)).congr_deriv (by norm_num)

private lemma quadPathDeriv_hasDerivAt_zero (i : Fin 3) :
    HasDerivAt (fun s ↦ quadPathDeriv s i) ((![2, -4, 2] : Fin 3 → ℝ) i) 0 := by
  fin_cases i
  · dsimp [quadPathDeriv]
    exact ((hasDerivAt_const 0 (1 : ℝ)).add ((hasDerivAt_id 0).const_mul 2)).congr_deriv
      (by norm_num)
  · dsimp [quadPathDeriv]
    exact ((hasDerivAt_const 0 (1 : ℝ)).sub ((hasDerivAt_id 0).const_mul 4)).congr_deriv
      (by norm_num)
  · dsimp [quadPathDeriv]
    exact ((hasDerivAt_const 0 (-2 : ℝ)).add ((hasDerivAt_id 0).const_mul 2)).congr_deriv
      (by norm_num)

private lemma quadObs_hasDerivAt_zero (i : Fin 3) :
    HasDerivAt (fun s ↦ quadObs s i) ((![1, 3, -1] : Fin 3 → ℝ) i) 0 := by
  fin_cases i
  · dsimp [quadObs]
    exact ((hasDerivAt_const 0 (1 : ℝ)).add (hasDerivAt_id 0)).congr_deriv (by norm_num)
  · dsimp [quadObs]
    exact ((hasDerivAt_const 0 (2 : ℝ)).add ((hasDerivAt_id 0).const_mul 3)).congr_deriv
      (by norm_num)
  · dsimp [quadObs]
    exact ((hasDerivAt_const 0 (4 : ℝ)).sub (hasDerivAt_id 0)).congr_deriv (by norm_num)

/-- Joint non-vacuity witness for continuous-time moment dynamics and canonical conservation on
`Fin 3`: there exist a locally valid positive probability path `p`, derivative `p'`, observable
`A`, and derivative `A'` satisfying all hypotheses of `nicholson_moment_equation`,
`tendsto_price_equation_diffQuot`, and `canonical_price_equation_continuous_variance` at `t = 0`
with strictly nonzero covariance, intrinsic rate, and fitness variance. -/
theorem exists_moment_dynamics_nontrivial :
    ∃ (p p' A : ℝ → Fin 3 → ℝ) (A' φ' : Fin 3 → ℝ)
      (hp_near : ∀ᶠ s in 𝓝 (0 : ℝ), IsProbDist (p s)),
      (∀ i, 0 < p 0 i) ∧
        (∀ᶠ s in 𝓝 (0 : ℝ), ∀ i, HasDerivAt (fun u ↦ p u i) (p' s i) s) ∧
        (∀ i, HasDerivAt (fun s ↦ A s i) (A' i) 0) ∧
        (∀ i, HasDerivAt (fun s ↦ relativeRate (p s) (p' s) i) (φ' i) 0) ∧
        cov[A 0, surprisalRate (p 0) (p' 0); hp_near.self_of_nhds.toPMF.toMeasure] ≠ 0 ∧
        (∫ i, A' i ∂(hp_near.self_of_nhds.toPMF.toMeasure)) ≠ 0 ∧
        0 < Var[relativeRate (p 0) (p' 0); hp_near.self_of_nhds.toPMF.toMeasure] := by
  let A' : Fin 3 → ℝ := ![1, 3, -1]
  let p'' : Fin 3 → ℝ := ![2, -4, 2]
  let φ' : Fin 3 → ℝ := fun i ↦ (p'' i * quadPath 0 i - quadPathDeriv 0 i * quadPathDeriv 0 i) /
    quadPath 0 i ^ 2
  have hp_pos : ∀ i : Fin 3, 0 < quadPath 0 i := quadPath_pos_near.self_of_nhds
  have hp_deriv : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i : Fin 3,
      HasDerivAt (fun u ↦ quadPath u i) (quadPathDeriv s i) s :=
    Eventually.of_forall fun s i ↦ quadPath_hasDerivAt s i
  have hφ_deriv : ∀ i : Fin 3,
      HasDerivAt (fun s ↦ relativeRate (quadPath s) (quadPathDeriv s) i) (φ' i) 0 :=
    fun i ↦ hasDerivAt_relativeRate i (hp_pos i) (quadPath_hasDerivAt 0 i)
      (quadPathDeriv_hasDerivAt_zero i)
  refine ⟨quadPath, quadPathDeriv, quadObs, A', φ', quadPath_isProbDist_near, hp_pos, hp_deriv,
    quadObs_hasDerivAt_zero, hφ_deriv, ?_, ?_, ?_⟩
  · intro h0
    have hneg := neg_covariance_surprisalRate_eq quadPath_isProbDist_near hp_pos
      (quadPath_hasDerivAt 0) (quadObs 0)
    rw [h0, neg_zero] at hneg
    simp [quadPathDeriv, quadObs, Fin.sum_univ_three] at hneg
    norm_num at hneg
  · rw [← discreteMean_eq_integral_toMeasure quadPath_isProbDist_near.self_of_nhds,
      discreteMean_def]
    simp [quadPath, A', Fin.sum_univ_three]
  · have hmem : AEMeasurable (relativeRate (quadPath 0) (quadPathDeriv 0))
        quadPath_isProbDist_near.self_of_nhds.toPMF.toMeasure :=
      (measurable_of_finite _).aemeasurable
    rw [← covariance_self hmem]
    have hneg := neg_covariance_surprisalRate_eq quadPath_isProbDist_near hp_pos
      (quadPath_hasDerivAt 0) (relativeRate (quadPath 0) (quadPathDeriv 0))
    have hsr : surprisalRate (quadPath 0) (quadPathDeriv 0) =
        -relativeRate (quadPath 0) (quadPathDeriv 0) := by
      ext i; simp [surprisalRate_apply, relativeRate_apply]
    rw [hsr, covariance_neg_right, neg_neg] at hneg
    rw [hneg]
    simp [quadPath, quadPathDeriv, relativeRate_apply, Fin.sum_univ_three]
    norm_num

end NonVacuityWitness

end Papers.arxiv_2010_14544
