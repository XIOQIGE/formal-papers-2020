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

public import PaperLib.InformationTheory.FisherInformation.Score.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2010_14544.MomentDynamics

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Fisher Information Metric and Generalized d'Alembert Principle

This module formalizes the differential-geometric and mechanical unification in Steven A. Frank
and Frank J. Bruggeman, *The fundamental equations of change in statistical ensembles and
biological populations* (`arXiv:2010.14544v1`): the identification of the first Price-equation
term $\mathrm{d}\mathbf{p} \cdot \boldsymbol{\phi}$ with the squared Euclidean norm
$\|\mathrm{d}\mathbf{p} / \sqrt{\mathbf{p}}\|_2^2$ and the canonical Fisher information
(`InformationTheory.fisherInfo`), the relative-differential formulation of direct forces
$\mathbf{F} = \mathrm{d}\ln \mathbf{p}$ and inertial forces $\mathbf{N} = \mathrm{d}\ln
\boldsymbol{\phi} = \mathrm{d}\ln^2 \mathbf{p}$, and the generalized d'Alembert principle
$(\mathbf{F} + \mathbf{N}) \cdot \mathrm{d}\mathbf{p} = 0$.

## Main declarations

- `Papers.arxiv_2010_14544.directForce`, `Papers.arxiv_2010_14544.fisherVector`:
  direct force vector $\mathbf{F} = \boldsymbol{\phi} = \dot{\mathbf{p}} / \mathbf{p}$ and
  Euclidean Fisher velocity vector $\dot{\mathbf{p}} / \sqrt{\mathbf{p}}$.
- `Papers.arxiv_2010_14544.dot_directForce_eq_norm_sq`,
  `Papers.arxiv_2010_14544.dot_directForce_eq_variance_surprisalRate`,
  `Papers.arxiv_2010_14544.hasScoreAt_of_probDist_path`,
  `Papers.arxiv_2010_14544.toReal_fisherInfo_eq_norm_sq`,
  `Papers.arxiv_2010_14544.toReal_fisherInfo_toPMF_toMeasure`: equivalence between
  $\dot{\mathbf{p}} \cdot \boldsymbol{\phi}$, $\|\dot{\mathbf{p}} / \sqrt{\mathbf{p}}\|_2^2$,
  score variance, and `InformationTheory.fisherInfo`.
- `Papers.arxiv_2010_14544.relDerivVal`,
  `Papers.arxiv_2010_14544.hasDerivAt_log_abs_eq_relDerivVal`,
  `Papers.arxiv_2010_14544.hasDerivAt_log_abs_relativeRate`,
  `Papers.arxiv_2010_14544.inertialForce`: relative-differential operator
  $\mathrm{d}\ln x = \dot{x} / x$ and inertial force $\mathbf{N} = \mathrm{d}\ln \boldsymbol{\phi}
  = \mathrm{d}\ln^2 \mathbf{p}$.
- `Papers.arxiv_2010_14544.dot_inertialForce_eq`,
  `Papers.arxiv_2010_14544.dalembert_principle`,
  `Papers.arxiv_2010_14544.dalembert_component_balance`,
  `Papers.arxiv_2010_14544.dalembert_unconditional`,
  `Papers.arxiv_2010_14544.dalembert_binary_force_eq`: inertial work identity
  $\mathbf{p} \cdot \dot{\boldsymbol{\phi}} = \dot{\mathbf{p}} \cdot \mathbf{N}$, generalized
  d'Alembert principle $(\mathbf{F} + \mathbf{N}) \cdot \dot{\mathbf{p}} = 0$, and binary
  one-dimensional balance.
- `Papers.arxiv_2010_14544.exists_fisher_dalembert_nontrivial`,
  `Papers.arxiv_2010_14544.exists_inertial_identity_counterexample_of_zero_deriv`,
  `Papers.arxiv_2010_14544.not_forall_pos_relativeRate`: joint non-vacuity witness and
  sharpness counterexamples.

## Source correspondence

In `natPhys.tex`:
- Lines 132--136 (direct force $\boldsymbol{\phi}$ and Fisher information metric
  $\mathrm{d}\mathbf{p} \cdot \boldsymbol{\phi} = \|\mathrm{d}\mathbf{p}/\sqrt{\mathbf{p}}\|^2
  = \mathcal{F}$):
  `directForce`, `fisherVector`, `dot_directForce_eq_norm_sq`,
  `dot_directForce_eq_variance_surprisalRate`, `hasScoreAt_of_probDist_path`,
  `toReal_fisherInfo_eq_norm_sq`, `toReal_fisherInfo_toPMF_toMeasure`.
- Lines 138--146 (inertial force $\mathbf{N} = \mathrm{d}\ln \boldsymbol{\phi} =
  \mathrm{d}\ln^2 \mathbf{p}$ and $\mathbf{p} \cdot \mathrm{d}\boldsymbol{\phi} =
  \mathrm{d}\mathbf{p} \cdot \mathbf{N}$):
  `relDerivVal`, `hasDerivAt_log_abs_eq_relDerivVal`, `hasDerivAt_log_abs_relativeRate`,
  `inertialForce`, `dot_inertialForce_eq`.
- Lines 148--156 (generalized d'Alembert principle $(\mathbf{F} + \mathbf{N}) \cdot
  \mathrm{d}\mathbf{p} = 0$ and one-dimensional balance):
  `dalembert_principle`, `dalembert_component_balance`, `dalembert_unconditional`,
  `dalembert_binary_force_eq`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ENNReal Topology
open Filter MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2010_14544

section FisherInformationMetric

variable {X : Type*}

/-- Direct force acting on state frequencies, equal to the continuous-time relative rate
$\mathbf{F}_i = \phi_i = \dot{p}_i / p_i$. -/
@[expose] noncomputable def directForce (p p' : X → ℝ) (i : X) : ℝ :=
  relativeRate p p' i

/-- Definitional unfolding of `directForce`. -/
lemma directForce_def (p p' : X → ℝ) :
    directForce p p' = relativeRate p p' :=
  rfl

/-- Pointwise evaluation of `directForce`. -/
@[simp]
lemma directForce_apply (p p' : X → ℝ) (i : X) :
    directForce p p' i = p' i / p i :=
  rfl

/-- The normalized Euclidean velocity vector $\dot{\mathbf{p}} / \sqrt{\mathbf{p}}$ in
`EuclideanSpace ℝ X`, whose squared norm is the Fisher information metric along the curve. -/
@[expose] noncomputable def fisherVector (p p' : X → ℝ) : EuclideanSpace ℝ X :=
  WithLp.toLp 2 (fun i ↦ p' i / √(p i))

/-- Definitional unfolding of `fisherVector`. -/
lemma fisherVector_def (p p' : X → ℝ) :
    fisherVector p p' = WithLp.toLp 2 (fun i ↦ p' i / √(p i)) :=
  rfl

/-- Evaluation of `fisherVector` at coordinate `i`. -/
@[simp]
lemma fisherVector_apply (p p' : X → ℝ) (i : X) :
    fisherVector p p' i = p' i / √(p i) :=
  rfl

/-- Fisher information metric identity for the first term of the continuous Price equation:
$\dot{\mathbf{p}} \cdot \boldsymbol{\phi} = \|\dot{\mathbf{p}} / \sqrt{\mathbf{p}}\|_2^2$. -/
theorem dot_directForce_eq_norm_sq [Fintype X] {p p' : X → ℝ} (hp_pos : ∀ i, 0 < p i) :
    (∑ i : X, p' i * directForce p p' i) = ‖fisherVector p p'‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fisherVector_apply, directForce_apply, Real.norm_eq_abs, sq_abs, div_pow,
    Real.sq_sqrt (hp_pos i).le]
  ring

/-- Equality between $\dot{\mathbf{p}} \cdot \boldsymbol{\phi}$ and the score variance
$\mathrm{Var}_{p(t)}(\dot{I}(t)) = \mathrm{Var}_{p(t)}(\boldsymbol{\phi}(t))$. -/
theorem dot_directForce_eq_variance_surprisalRate [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {p : ℝ → X → ℝ} {p' : X → ℝ} {t : ℝ}
    (hp_near : ∀ᶠ s in 𝓝 t, IsProbDist (p s)) (hp_pos : ∀ i, 0 < p t i)
    (hp_deriv : ∀ i, HasDerivAt (fun s ↦ p s i) (p' i) t) :
    (∑ i : X, p' i * directForce (p t) p' i) =
      Var[surprisalRate (p t) p'; hp_near.self_of_nhds.toPMF.toMeasure] := by
  have hp_t := hp_near.self_of_nhds
  have hmeas : Measurable (surprisalRate (p t) p') := fun s _ ↦
    (Set.toFinite (surprisalRate (p t) p' ⁻¹' s)).measurableSet
  rw [← covariance_self hmeas.aemeasurable]
  have hneg := neg_covariance_surprisalRate_eq hp_near hp_pos hp_deriv (surprisalRate (p t) p')
  rw [covariance_comm] at hneg
  have hsr : ∀ i, p' i * surprisalRate (p t) p' i = -(p' i * directForce (p t) p' i) := by
    intro i; simp [surprisalRate_apply, directForce_apply]
  simp_rw [hsr, Finset.sum_neg_distrib] at hneg
  linarith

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

private lemma toPMF_toMeasure_ac_count [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {p : X → ℝ} (hp : IsProbDist p) :
    hp.toPMF.toMeasure ≪ Measure.count := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hs0 ↦ ?_
  have hs_empty : s = ∅ := by
    by_contra hne
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hle : Measure.count ({x} : Set X) ≤ Measure.count s :=
      measure_mono (Set.singleton_subset_iff.mpr hx)
    rw [Measure.count_singleton, hs0] at hle
    exact one_ne_zero (le_antisymm hle bot_le)
  rw [hs_empty, measure_empty]

private lemma rnDeriv_toPMF_toMeasure_count [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {p : X → ℝ} (hp : IsProbDist p) (i : X) :
    (hp.toPMF.toMeasure.rnDeriv Measure.count i).toReal = p i := by
  have hac := toPMF_toMeasure_ac_count hp
  have hset := Measure.setLIntegral_rnDeriv hac ({i} : Set X)
  rw [lintegral_singleton, Measure.count_singleton, mul_one,
    PMF.toMeasure_apply_singleton _ i (measurableSet_singleton i), hp.toPMF_apply] at hset
  rw [hset, ENNReal.toReal_ofReal (hp.nonneg i)]

private lemma lp_coe_cast_ae [MeasurableSpace X] {μ₁ μ₂ : Measure X} (h : μ₁ = μ₂)
    (u : Lp ℝ 2 μ₁) (f : X → ℝ) (hu : (u : X → ℝ) =ᵐ[μ₁] f) :
    ((h ▸ u : Lp ℝ 2 μ₂) : X → ℝ) =ᵐ[μ₂] f := by
  cases h; exact hu

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {l : Filter ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 0)) :
    Tendsto (fun h ↦ ∑ i ∈ s, f i h) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have h0 : (0 : ℝ) = 0 + 0 := (add_zero 0).symm
    rw [h0]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Canonical bridge to `InformationTheory.HasScoreAt`: a differentiable curve of strictly
positive finite probability distributions admits a quadratic-mean parametric score at `t` equal
almost everywhere to `directForce (p t) p'`. -/
theorem hasScoreAt_of_probDist_path [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {P : ℝ → Measure X} {p : ℝ → X → ℝ} {p' : X → ℝ} {t : ℝ}
    (hP_near : ∀ᶠ s in 𝓝 t, ∃ hs : IsProbDist (p s), P s = hs.toPMF.toMeasure)
    (hp_pos : ∀ i, 0 < p t i) (hp_deriv : ∀ i, HasDerivAt (fun s ↦ p s i) (p' i) t) :
    ∃ u : Lp ℝ 2 (P t),
      ((u : X → ℝ) =ᵐ[P t] directForce (p t) p') ∧ HasScoreAt P t u := by
  obtain ⟨hp_t, hPt⟩ := hP_near.self_of_nhds
  let u₀ : Lp ℝ 2 hp_t.toPMF.toMeasure :=
    (memLp_two_toPMF_toMeasure hp_t (directForce (p t) p')).toLp (directForce (p t) p')
  let u : Lp ℝ 2 (P t) := hPt.symm ▸ u₀
  have hu_ae0 : (u₀ : X → ℝ) =ᵐ[hp_t.toPMF.toMeasure] directForce (p t) p' :=
    MemLp.coeFn_toLp (memLp_two_toPMF_toMeasure hp_t (directForce (p t) p'))
  have hu_ae : (u : X → ℝ) =ᵐ[P t] directForce (p t) p' :=
    lp_coe_cast_ae hPt.symm u₀ (directForce (p t) p') hu_ae0
  have hu_pt : ∀ i : X, u i = directForce (p t) p' i := by
    intro i
    by_contra hne
    have hle : P t {i} ≤ P t {x | u x ≠ directForce (p t) p' x} :=
      measure_mono (Set.singleton_subset_iff.mpr hne)
    rw [ae_iff.mp hu_ae, hPt, PMF.toMeasure_apply_singleton _ i (measurableSet_singleton i),
      hp_t.toPMF_apply] at hle
    have hpos_e : (0 : ℝ≥0∞) < ENNReal.ofReal (p t i) := ENNReal.ofReal_pos.mpr (hp_pos i)
    exact hpos_e.not_ge hle
  have hshift_nhds : Tendsto (fun h : ℝ ↦ t + h) (𝓝 0) (𝓝 t) := by
    have hc : ContinuousAt (fun h : ℝ ↦ t + h) 0 := continuousAt_const.add continuousAt_id
    simpa only [add_zero] using hc.tendsto
  have hP_h : ∀ᶠ h : ℝ in 𝓝 0, ∃ hs : IsProbDist (p (t + h)), P (t + h) = hs.toPMF.toMeasure :=
    hshift_nhds.eventually hP_near
  have hprob_t : IsProbabilityMeasure (P t) := by
    rw [hPt]
    infer_instance
  have hprob_near : ∀ᶠ h in 𝓝 0, IsProbabilityMeasure (P (t + h)) := by
    filter_upwards [hP_h] with h ⟨hs, hPh⟩
    rw [hPh]
    infer_instance
  have hrem_eq :
      (fun h : ℝ ↦ h⁻¹ ^ 2 * MeasureTheory.dqmRemainderSq (P t) (P (t + h)) h u) =ᶠ[𝓝[≠] 0]
      fun h : ℝ ↦ ∑ i : X,
        (h⁻¹ * (√(p (t + h) i) - √(p t i) -
          (h / 2) * directForce (p t) p' i * √(p t i))) ^ 2 := by
    have hP_nhdsWithin : ∀ᶠ h : ℝ in 𝓝[≠] 0,
        ∃ hs : IsProbDist (p (t + h)), P (t + h) = hs.toPMF.toMeasure :=
      hP_h.filter_mono nhdsWithin_le_nhds
    filter_upwards [hP_nhdsWithin] with h ⟨hs, hPh⟩
    have hPt_ac : P t ≪ Measure.count := hPt ▸ toPMF_toMeasure_ac_count hp_t
    have hPh_ac : P (t + h) ≪ Measure.count := hPh ▸ toPMF_toMeasure_ac_count hs
    have : IsProbabilityMeasure (P t) := hprob_t
    have : IsProbabilityMeasure (P (t + h)) := hPh ▸ inferInstance
    rw [MeasureTheory.dqmRemainderSq_eq_integral_of_ac hPt_ac hPh_ac, MeasureTheory.integral_count,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hrn_t : ((P t).rnDeriv Measure.count i).toReal = p t i := by
      rw [hPt]; exact rnDeriv_toPMF_toMeasure_count hp_t i
    have hrn_h : ((P (t + h)).rnDeriv Measure.count i).toReal = p (t + h) i := by
      rw [hPh]; exact rnDeriv_toPMF_toMeasure_count hs i
    rw [hrn_t, hrn_h, hu_pt i]
    ring
  have hterm_lim : ∀ i ∈ (Finset.univ : Finset X),
      Tendsto (fun h : ℝ ↦
        (h⁻¹ * (√(p (t + h) i) - √(p t i) - (h / 2) * directForce (p t) p' i * √(p t i))) ^ 2)
        (𝓝[≠] 0) (𝓝 0) := by
    intro i _
    have hsqrt_deriv : HasDerivAt (fun s ↦ √(p s i)) (p' i / (2 * √(p t i))) t :=
      (hp_deriv i).sqrt (hp_pos i).ne'
    have hderiv_eq : p' i / (2 * √(p t i)) = (1 / 2) * directForce (p t) p' i * √(p t i) := by
      have hsq : √(p t i) ≠ 0 := (Real.sqrt_pos.mpr (hp_pos i)).ne'
      rw [directForce_apply]
      field_simp [(hp_pos i).ne', hsq]
      rw [Real.sq_sqrt (hp_pos i).le]
    rw [hderiv_eq] at hsqrt_deriv
    have hslope : Tendsto (fun h : ℝ ↦ h⁻¹ * (√(p (t + h) i) - √(p t i)))
        (𝓝[≠] 0) (𝓝 ((1 / 2) * directForce (p t) p' i * √(p t i))) := by
      simpa only [smul_eq_mul] using (hasDerivAt_iff_tendsto_slope_zero.mp hsqrt_deriv)
    have hsub : Tendsto (fun h : ℝ ↦
        h⁻¹ * (√(p (t + h) i) - √(p t i)) - (1 / 2) * directForce (p t) p' i * √(p t i))
        (𝓝[≠] 0) (𝓝 0) := by
      simpa only [sub_self] using
        hslope.sub_const ((1 / 2) * directForce (p t) p' i * √(p t i))
    have hmatch :
        (fun h : ℝ ↦
          h⁻¹ * (√(p (t + h) i) - √(p t i) -
            (h / 2) * directForce (p t) p' i * √(p t i))) =ᶠ[𝓝[≠] 0]
        fun h : ℝ ↦
          h⁻¹ * (√(p (t + h) i) - √(p t i)) - (1 / 2) * directForce (p t) p' i * √(p t i) := by
      filter_upwards [self_mem_nhdsWithin] with h hh0
      change h ≠ 0 at hh0
      field_simp [hh0]
    have hzero : Tendsto (fun h : ℝ ↦
        h⁻¹ * (√(p (t + h) i) - √(p t i) - (h / 2) * directForce (p t) p' i * √(p t i)))
        (𝓝[≠] 0) (𝓝 0) := hsub.congr' hmatch.symm
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using hzero.pow 2
  have hsum_lim : Tendsto (fun h : ℝ ↦ ∑ i : X,
      (h⁻¹ * (√(p (t + h) i) - √(p t i) - (h / 2) * directForce (p t) p' i * √(p t i))) ^ 2)
      (𝓝[≠] 0) (𝓝 0) :=
    tendsto_finset_sum_zero Finset.univ hterm_lim
  refine ⟨u, hu_ae, hprob_t, hprob_near, hsum_lim.congr' hrem_eq.symm⟩

/-- Equivalence between `InformationTheory.fisherInfo` (both in `ℝ≥0∞` and its real value) and
the Euclidean norm squared $\|\dot{\mathbf{p}} / \sqrt{\mathbf{p}}\|_2^2 =
\dot{\mathbf{p}} \cdot \boldsymbol{\phi}$ for any locally valid positive probability curve. -/
theorem toReal_fisherInfo_eq_norm_sq [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {P : ℝ → Measure X} {p : ℝ → X → ℝ} {p' : X → ℝ} {t : ℝ}
    (hP_near : ∀ᶠ s in 𝓝 t, ∃ hs : IsProbDist (p s), P s = hs.toPMF.toMeasure)
    (hp_pos : ∀ i, 0 < p t i) (hp_deriv : ∀ i, HasDerivAt (fun s ↦ p s i) (p' i) t) :
    fisherInfo P t = ENNReal.ofReal (‖fisherVector (p t) p'‖ ^ 2) ∧
      (fisherInfo P t).toReal = ‖fisherVector (p t) p'‖ ^ 2 ∧
      (fisherInfo P t).toReal = ∑ i : X, p' i * directForce (p t) p' i := by
  obtain ⟨hp_t, hPt⟩ := hP_near.self_of_nhds
  obtain ⟨u, hu_ae, hscore⟩ := hasScoreAt_of_probDist_path hP_near hp_pos hp_deriv
  have hsq_ae : (fun i : X ↦ u i ^ 2) =ᵐ[P t] fun i : X ↦ directForce (p t) p' i ^ 2 :=
    hu_ae.mono fun i hi ↦ by simp only [hi]
  have hf_eq : (fisherInfo P t).toReal = ∑ i : X, p' i * directForce (p t) p' i := by
    rw [hscore.toReal_fisherInfo_eq_integral_sq, integral_congr_ae hsq_ae, hPt,
      ← discreteMean_eq_integral_toMeasure hp_t, discreteMean_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [directForce_apply]
    field_simp [(hp_pos i).ne']
  have hnorm_eq : (fisherInfo P t).toReal = ‖fisherVector (p t) p'‖ ^ 2 :=
    hf_eq.trans (dot_directForce_eq_norm_sq hp_pos)
  have henn : fisherInfo P t = ENNReal.ofReal (‖fisherVector (p t) p'‖ ^ 2) := by
    rw [hscore.fisherInfo_eq, ← hscore.toReal_fisherInfo, hnorm_eq]
  exact ⟨henn, hnorm_eq, hf_eq⟩

/-- Specialization of `toReal_fisherInfo_eq_norm_sq` to a global probability-distribution path
`(hp s).toPMF.toMeasure`. -/
theorem toReal_fisherInfo_toPMF_toMeasure [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {p : ℝ → X → ℝ} (hp : ∀ s, IsProbDist (p s)) {p' : X → ℝ}
    {t : ℝ} (hp_pos : ∀ i, 0 < p t i) (hp_deriv : ∀ i, HasDerivAt (fun s ↦ p s i) (p' i) t) :
    fisherInfo (fun s ↦ (hp s).toPMF.toMeasure) t =
        ENNReal.ofReal (‖fisherVector (p t) p'‖ ^ 2) ∧
      (fisherInfo (fun s ↦ (hp s).toPMF.toMeasure) t).toReal = ‖fisherVector (p t) p'‖ ^ 2 ∧
      (fisherInfo (fun s ↦ (hp s).toPMF.toMeasure) t).toReal =
        ∑ i : X, p' i * directForce (p t) p' i :=
  toReal_fisherInfo_eq_norm_sq (Eventually.of_forall fun s ↦ ⟨hp s, rfl⟩) hp_pos hp_deriv

end FisherInformationMetric

section RelativeDifferentialAndDAlembert

variable {X : Type*}

/-- Relative differential (logarithmic derivative) $\mathrm{d}\ln x = \dot{x} / x$ at value `x`
with derivative `x'`. -/
@[expose] noncomputable def relDerivVal (x x' : ℝ) : ℝ :=
  x' / x

/-- Definitional unfolding of `relDerivVal`. -/
lemma relDerivVal_def (x x' : ℝ) : relDerivVal x x' = x' / x :=
  rfl

/-- Evaluation of `relDerivVal`. -/
@[simp]
lemma relDerivVal_apply (x x' : ℝ) : relDerivVal x x' = x' / x :=
  rfl

/-- At any point where `f t ≠ 0`, `relDerivVal (f t) f'` is the derivative of
$s \mapsto \ln \lvert f(s) \rvert$. -/
theorem hasDerivAt_log_abs_eq_relDerivVal {f : ℝ → ℝ} {f' t : ℝ}
    (hf_ne : f t ≠ 0) (hf_deriv : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ Real.log |f s|) (relDerivVal (f t) f') t := by
  simpa only [Real.log_abs, relDerivVal_def] using hf_deriv.log hf_ne

/-- Inertial force vector $\mathbf{N} = \mathrm{d}\ln \boldsymbol{\phi} =
\mathrm{d}\ln^2 \mathbf{p}$, given coordinatewise by $N_i = \dot{\phi}_i / \phi_i$. -/
@[expose] noncomputable def inertialForce (φ φ' : X → ℝ) (i : X) : ℝ :=
  relDerivVal (φ i) (φ' i)

/-- Definitional unfolding of `inertialForce`. -/
lemma inertialForce_def (φ φ' : X → ℝ) :
    inertialForce φ φ' = fun i ↦ relDerivVal (φ i) (φ' i) :=
  rfl

/-- Pointwise evaluation of `inertialForce`. -/
@[simp]
lemma inertialForce_apply (φ φ' : X → ℝ) (i : X) :
    inertialForce φ φ' i = φ' i / φ i :=
  rfl

/-- Iterated relative differential $\mathbf{N}_i = \mathrm{d}\ln(\mathrm{d}\ln p_i) =
\mathrm{d}\ln^2 p_i$: for a locally differentiable curve with $p_i(t) > 0$ and $\dot{p}_i(t) \ne 0$,
`inertialForce (directForce (p t) (p' t)) φ' i` is the derivative at `t` of
$s \mapsto \ln \lvert \frac{\mathrm{d}}{\mathrm{d}u}\ln p_i(u)\big|_{u=s} \rvert$. -/
theorem hasDerivAt_log_abs_relativeRate {p p' : ℝ → X → ℝ} {φ' : X → ℝ} {t : ℝ} (i : X)
    (hp_pos : 0 < p t i) (hp'_ne : p' t i ≠ 0)
    (hp_deriv : ∀ᶠ s in 𝓝 t, HasDerivAt (fun u ↦ p u i) (p' s i) s)
    (hφ_deriv : HasDerivAt (fun s ↦ relativeRate (p s) (p' s) i) (φ' i) t) :
    HasDerivAt (fun s ↦ Real.log |deriv (fun u ↦ Real.log (p u i)) s|)
      (inertialForce (directForce (p t) (p' t)) φ' i) t := by
  have hpos_near : ∀ᶠ s in 𝓝 t, 0 < p s i :=
    (hp_deriv.self_of_nhds.continuousAt).eventually (Ioi_mem_nhds hp_pos)
  have heq : (fun s ↦ Real.log |deriv (fun u ↦ Real.log (p u i)) s|) =ᶠ[𝓝 t]
      fun s ↦ Real.log |relativeRate (p s) (p' s) i| := by
    filter_upwards [hp_deriv, hpos_near] with s hs_deriv hs_pos
    rw [(hasDerivAt_log_prob i hs_pos hs_deriv).deriv]
  have hne : relativeRate (p t) (p' t) i ≠ 0 := by
    rw [relativeRate_apply]
    exact div_ne_zero hp'_ne hp_pos.ne'
  have hlog := hasDerivAt_log_abs_eq_relDerivVal
    (f := fun s ↦ relativeRate (p s) (p' s) i) hne hφ_deriv
  have hlog' : HasDerivAt (fun s ↦ Real.log |relativeRate (p s) (p' s) i|)
      (inertialForce (directForce (p t) (p' t)) φ' i) t := by
    rw [inertialForce_apply, directForce_apply, ← relativeRate_apply (p t) (p' t) i,
      ← relDerivVal_apply]
    exact hlog
  exact hlog'.congr_of_eventuallyEq heq

/-- Inertial work identity: when every frequency has nonzero instantaneous velocity
$\dot{p}_i \ne 0$, the second Price term $\mathbf{p} \cdot \dot{\boldsymbol{\phi}}$ equals
$\dot{\mathbf{p}} \cdot \mathbf{N}$ for $\mathbf{N} = \mathrm{d}\ln \boldsymbol{\phi}$. -/
theorem dot_inertialForce_eq [Fintype X] {p p' φ' : X → ℝ}
    (hp_pos : ∀ i, 0 < p i) (hp'_ne : ∀ i, p' i ≠ 0) :
    (∑ i : X, p i * φ' i) = ∑ i : X, p' i * inertialForce (directForce p p') φ' i := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inertialForce_apply, directForce_apply]
  field_simp [(hp_pos i).ne', hp'_ne i]

/-- Generalized d'Alembert principle for probability distributions:
$(\mathbf{F} + \mathbf{N}) \cdot \dot{\mathbf{p}} = 0$, where $\mathbf{F} = \mathrm{d}\ln
\mathbf{p}$ is the direct force and $\mathbf{N} = \mathrm{d}\ln \boldsymbol{\phi} =
\mathrm{d}\ln^2 \mathbf{p}$ is the inertial force. -/
theorem dalembert_principle [Fintype X] {p p' : ℝ → X → ℝ} {φ' : X → ℝ} {t : ℝ}
    (hp_near : ∀ᶠ s in 𝓝 t, IsProbDist (p s)) (hp_pos : ∀ i, 0 < p t i)
    (hp'_ne : ∀ i, p' t i ≠ 0)
    (hp_deriv : ∀ᶠ s in 𝓝 t, ∀ i, HasDerivAt (fun u ↦ p u i) (p' s i) s)
    (hφ_deriv : ∀ i, HasDerivAt (fun s ↦ relativeRate (p s) (p' s) i) (φ' i) t) :
    ∑ i : X,
      (directForce (p t) (p' t) i + inertialForce (directForce (p t) (p' t)) φ' i) * p' t i =
      0 := by
  have hcons := canonical_price_equation_continuous hp_near hp_pos hp_deriv hφ_deriv
  rw [discreteMean_def, dot_inertialForce_eq hp_pos hp'_ne] at hcons
  calc ∑ i : X,
      (directForce (p t) (p' t) i + inertialForce (directForce (p t) (p' t)) φ' i) * p' t i
      = (∑ i : X, p' t i * directForce (p t) (p' t) i) +
          ∑ i : X, p' t i * inertialForce (directForce (p t) (p' t)) φ' i := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
    _ = 0 := hcons

/-- Coordinatewise force-acceleration identity: when $p_i(t) > 0$, $\dot{p}_i(t) \ne 0$, and $p_i$
is twice differentiable at `t` with second derivative `p'' i`, the sum of direct and inertial work
rates $(F_i + N_i)\dot{p}_i$ equals $\ddot{p}_i(t)$, so $F_i + N_i = 0$ whenever
$\ddot{p}_i(t) = 0$. -/
theorem dalembert_component_balance {p p' : ℝ → X → ℝ} {p'' φ' : X → ℝ} {t : ℝ} (i : X)
    (hp_pos : 0 < p t i) (hp'_ne : p' t i ≠ 0)
    (hp_deriv : HasDerivAt (fun s ↦ p s i) (p' t i) t)
    (hp'_deriv : HasDerivAt (fun s ↦ p' s i) (p'' i) t)
    (hφ_deriv : HasDerivAt (fun s ↦ relativeRate (p s) (p' s) i) (φ' i) t) :
    (directForce (p t) (p' t) i + inertialForce (directForce (p t) (p' t)) φ' i) * p' t i =
      p'' i := by
  have hφ_eq : φ' i = (p'' i * p t i - p' t i * p' t i) / p t i ^ 2 :=
    hφ_deriv.unique (hasDerivAt_relativeRate i hp_pos hp_deriv hp'_deriv)
  simp only [directForce_apply, inertialForce_apply]
  rw [hφ_eq]
  field_simp [hp_pos.ne', hp'_ne]
  ring

/-- Unconditional conservation form of the d'Alembert work balance holding without assuming
$\dot{p}_i(t) \ne 0$: $\mathbf{F} \cdot \dot{\mathbf{p}} + \mathbf{p} \cdot \dot{\boldsymbol{\phi}}
= 0$. -/
theorem dalembert_unconditional [Fintype X] {p p' : ℝ → X → ℝ} {φ' : X → ℝ} {t : ℝ}
    (hp_near : ∀ᶠ s in 𝓝 t, IsProbDist (p s)) (hp_pos : ∀ i, 0 < p t i)
    (hp_deriv : ∀ᶠ s in 𝓝 t, ∀ i, HasDerivAt (fun u ↦ p u i) (p' s i) s)
    (hφ_deriv : ∀ i, HasDerivAt (fun s ↦ relativeRate (p s) (p' s) i) (φ' i) t) :
    (∑ i : X, directForce (p t) (p' t) i * p' t i) + (∑ i : X, p t i * φ' i) = 0 := by
  have hcons := canonical_price_equation_continuous hp_near hp_pos hp_deriv hφ_deriv
  rw [discreteMean_def] at hcons
  simpa only [directForce_def, mul_comm] using hcons

/-- One-dimensional / binary total-force balance: on a two-state system (`Fin 2`) with
$\dot{p}_0(t) \ne 0$, total probability conservation forces $F_0 + N_0 = F_1 + N_1$. -/
theorem dalembert_binary_force_eq {p p' : ℝ → Fin 2 → ℝ} {φ' : Fin 2 → ℝ} {t : ℝ}
    (hp_near : ∀ᶠ s in 𝓝 t, IsProbDist (p s)) (hp_pos : ∀ i, 0 < p t i)
    (hp'0_ne : p' t 0 ≠ 0)
    (hp_deriv : ∀ᶠ s in 𝓝 t, ∀ i, HasDerivAt (fun u ↦ p u i) (p' s i) s)
    (hφ_deriv : ∀ i, HasDerivAt (fun s ↦ relativeRate (p s) (p' s) i) (φ' i) t) :
    directForce (p t) (p' t) 0 + inertialForce (directForce (p t) (p' t)) φ' 0 =
      directForce (p t) (p' t) 1 + inertialForce (directForce (p t) (p' t)) φ' 1 := by
  have hsum0 : p' t 0 + p' t 1 = 0 := by
    simpa only [Fin.sum_univ_two] using
      sum_deriv_eq_zero_of_eventually_isProbDist hp_near (hp_deriv.self_of_nhds)
  have hp1 : p' t 1 = -p' t 0 := eq_neg_of_add_eq_zero_right hsum0
  have hp'_ne : ∀ i : Fin 2, p' t i ≠ 0 := by
    intro i
    fin_cases i
    · exact hp'0_ne
    · change p' t 1 ≠ 0
      rw [hp1]
      exact neg_ne_zero.mpr hp'0_ne
  have hdal := dalembert_principle hp_near hp_pos hp'_ne hp_deriv hφ_deriv
  rw [Fin.sum_univ_two, hp1] at hdal
  have hmul :
      ((directForce (p t) (p' t) 0 + inertialForce (directForce (p t) (p' t)) φ' 0) -
        (directForce (p t) (p' t) 1 + inertialForce (directForce (p t) (p' t)) φ' 1)) *
        p' t 0 = 0 := by
    linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hp'0_ne)

end RelativeDifferentialAndDAlembert

section NonVacuityAndSharpness

private noncomputable def fdPath (s : ℝ) : Fin 3 → ℝ :=
  ![1 / 3 + s + s ^ 2, 1 / 3 + s - 2 * s ^ 2, 1 / 3 - 2 * s + s ^ 2]

private noncomputable def fdPathDeriv (s : ℝ) : Fin 3 → ℝ :=
  ![1 + 2 * s, 1 - 4 * s, -2 + 2 * s]

private noncomputable def fdDegPath (s : ℝ) : Fin 3 → ℝ :=
  ![1 / 3 + s ^ 2, 1 / 3 + s - s ^ 2 / 2, 1 / 3 - s - s ^ 2 / 2]

private noncomputable def fdDegPathDeriv (s : ℝ) : Fin 3 → ℝ :=
  ![2 * s, 1 - s, -1 - s]

private lemma fdPath_pos_near : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i : Fin 3, 0 < fdPath s i := by
  rw [eventually_all]
  intro i
  have hcont : ContinuousAt (fun s ↦ fdPath s i) 0 := by
    fin_cases i <;> dsimp [fdPath] <;> fun_prop
  refine hcont.eventually (Ioi_mem_nhds ?_)
  fin_cases i <;> norm_num [fdPath]

private lemma fdPath_isProbDist_near : ∀ᶠ s in 𝓝 (0 : ℝ), IsProbDist (fdPath s) := by
  filter_upwards [fdPath_pos_near] with s hs_pos
  rw [isProbDist_iff]
  refine ⟨fun i ↦ (hs_pos i).le, ?_⟩
  simp [fdPath, Fin.sum_univ_three]
  ring

private lemma fdPath_hasDerivAt (s : ℝ) (i : Fin 3) :
    HasDerivAt (fun u ↦ fdPath u i) (fdPathDeriv s i) s := by
  fin_cases i
  · dsimp [fdPath, fdPathDeriv]
    exact (((hasDerivAt_const s (1 / 3 : ℝ)).add (hasDerivAt_id s)).add
      (hasDerivAt_pow 2 s)).congr_deriv (by norm_num)
  · dsimp [fdPath, fdPathDeriv]
    exact (((hasDerivAt_const s (1 / 3 : ℝ)).add (hasDerivAt_id s)).sub
      ((hasDerivAt_pow 2 s).const_mul 2)).congr_deriv (by norm_num; ring)
  · dsimp [fdPath, fdPathDeriv]
    exact (((hasDerivAt_const s (1 / 3 : ℝ)).sub ((hasDerivAt_id s).const_mul 2)).add
      (hasDerivAt_pow 2 s)).congr_deriv (by norm_num)

private lemma fdPathDeriv_hasDerivAt_zero (i : Fin 3) :
    HasDerivAt (fun s ↦ fdPathDeriv s i) ((![2, -4, 2] : Fin 3 → ℝ) i) 0 := by
  fin_cases i
  · dsimp [fdPathDeriv]
    exact ((hasDerivAt_const 0 (1 : ℝ)).add ((hasDerivAt_id 0).const_mul 2)).congr_deriv
      (by norm_num)
  · dsimp [fdPathDeriv]
    exact ((hasDerivAt_const 0 (1 : ℝ)).sub ((hasDerivAt_id 0).const_mul 4)).congr_deriv
      (by norm_num)
  · dsimp [fdPathDeriv]
    exact ((hasDerivAt_const 0 (-2 : ℝ)).add ((hasDerivAt_id 0).const_mul 2)).congr_deriv
      (by norm_num)

private lemma fdDegPath_pos_near : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i : Fin 3, 0 < fdDegPath s i := by
  rw [eventually_all]
  intro i
  have hcont : ContinuousAt (fun s ↦ fdDegPath s i) 0 := by
    fin_cases i <;> dsimp [fdDegPath] <;> fun_prop
  refine hcont.eventually (Ioi_mem_nhds ?_)
  fin_cases i <;> norm_num [fdDegPath]

private lemma fdDegPath_isProbDist_near : ∀ᶠ s in 𝓝 (0 : ℝ), IsProbDist (fdDegPath s) := by
  filter_upwards [fdDegPath_pos_near] with s hs_pos
  rw [isProbDist_iff]
  refine ⟨fun i ↦ (hs_pos i).le, ?_⟩
  simp [fdDegPath, Fin.sum_univ_three]
  ring

private lemma fdDegPath_hasDerivAt (s : ℝ) (i : Fin 3) :
    HasDerivAt (fun u ↦ fdDegPath u i) (fdDegPathDeriv s i) s := by
  fin_cases i
  · dsimp [fdDegPath, fdDegPathDeriv]
    exact ((hasDerivAt_const s (1 / 3 : ℝ)).add (hasDerivAt_pow 2 s)).congr_deriv (by ring)
  · dsimp [fdDegPath, fdDegPathDeriv]
    exact (((hasDerivAt_const s (1 / 3 : ℝ)).add (hasDerivAt_id s)).sub
      ((hasDerivAt_pow 2 s).div_const 2)).congr_deriv (by ring)
  · dsimp [fdDegPath, fdDegPathDeriv]
    exact (((hasDerivAt_const s (1 / 3 : ℝ)).sub (hasDerivAt_id s)).sub
      ((hasDerivAt_pow 2 s).div_const 2)).congr_deriv (by ring)

private lemma fdDegPathDeriv_hasDerivAt_zero (i : Fin 3) :
    HasDerivAt (fun s ↦ fdDegPathDeriv s i) ((![2, -1, -1] : Fin 3 → ℝ) i) 0 := by
  fin_cases i
  · dsimp [fdDegPathDeriv]
    exact ((hasDerivAt_id 0).const_mul 2).congr_deriv (by norm_num)
  · dsimp [fdDegPathDeriv]
    exact ((hasDerivAt_const 0 (1 : ℝ)).sub (hasDerivAt_id 0)).congr_deriv (by norm_num)
  · dsimp [fdDegPathDeriv]
    exact ((hasDerivAt_const 0 (-1 : ℝ)).sub (hasDerivAt_id 0)).congr_deriv (by norm_num)

/-- Joint non-vacuity witness for the Fisher information metric equivalence and generalized
d'Alembert principle on `Fin 3`: there exist a locally valid positive probability curve `p`,
associated measure path `P`, nonzero velocity `p' 0`, and score `u` with positive Fisher
information `(fisherInfo P 0).toReal = 18 = ‖fisherVector (p 0) (p' 0)‖ ^ 2`, nonzero direct
and inertial forces `F ≠ 0` and `N ≠ 0`, and exact d'Alembert balance `(F + N) · p' 0 = 0`. -/
theorem exists_fisher_dalembert_nontrivial :
    ∃ (p p' : ℝ → Fin 3 → ℝ) (P : ℝ → Measure (Fin 3)) (φ' : Fin 3 → ℝ)
      (u : Lp ℝ 2 (P 0)),
      (∀ᶠ s in 𝓝 (0 : ℝ), ∃ hs : IsProbDist (p s), P s = hs.toPMF.toMeasure) ∧
        (∀ i, 0 < p 0 i) ∧
        (∀ i, p' 0 i ≠ 0) ∧
        (∀ᶠ s in 𝓝 (0 : ℝ), ∀ i, HasDerivAt (fun u ↦ p u i) (p' s i) s) ∧
        (∀ i, HasDerivAt (fun s ↦ relativeRate (p s) (p' s) i) (φ' i) 0) ∧
        HasScoreAt P 0 u ∧
        (fisherInfo P 0).toReal = 18 ∧
        directForce (p 0) (p' 0) ≠ 0 ∧
        inertialForce (directForce (p 0) (p' 0)) φ' ≠ 0 ∧
        ∑ i : Fin 3,
          (directForce (p 0) (p' 0) i +
            inertialForce (directForce (p 0) (p' 0)) φ' i) * p' 0 i = 0 := by
  classical
  let P : ℝ → Measure (Fin 3) := fun s ↦
    if hs : IsProbDist (fdPath s) then hs.toPMF.toMeasure else 0
  let p'' : Fin 3 → ℝ := ![2, -4, 2]
  let φ' : Fin 3 → ℝ := fun i ↦
    (p'' i * fdPath 0 i - fdPathDeriv 0 i * fdPathDeriv 0 i) / fdPath 0 i ^ 2
  have hP_near : ∀ᶠ s in 𝓝 (0 : ℝ), ∃ hs : IsProbDist (fdPath s), P s = hs.toPMF.toMeasure := by
    filter_upwards [fdPath_isProbDist_near] with s hs
    exact ⟨hs, by dsimp only [P]; split_ifs; rfl⟩
  have hp_pos : ∀ i : Fin 3, 0 < fdPath 0 i := fdPath_pos_near.self_of_nhds
  have hp'_ne : ∀ i : Fin 3, fdPathDeriv 0 i ≠ 0 := by
    intro i; fin_cases i <;> norm_num [fdPathDeriv]
  have hp_deriv : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i : Fin 3,
      HasDerivAt (fun u ↦ fdPath u i) (fdPathDeriv s i) s :=
    Eventually.of_forall fun s i ↦ fdPath_hasDerivAt s i
  have hφ_deriv : ∀ i : Fin 3,
      HasDerivAt (fun s ↦ relativeRate (fdPath s) (fdPathDeriv s) i) (φ' i) 0 :=
    fun i ↦ hasDerivAt_relativeRate i (hp_pos i) (fdPath_hasDerivAt 0 i)
      (fdPathDeriv_hasDerivAt_zero i)
  obtain ⟨u, _, hscore⟩ :=
    hasScoreAt_of_probDist_path hP_near hp_pos (hp_deriv.self_of_nhds)
  refine ⟨fdPath, fdPathDeriv, P, φ', u, hP_near, hp_pos, hp'_ne, hp_deriv, hφ_deriv,
    hscore, ?_, ?_, ?_, dalembert_principle fdPath_isProbDist_near hp_pos hp'_ne hp_deriv hφ_deriv⟩
  · have hfi := (toReal_fisherInfo_eq_norm_sq hP_near hp_pos (hp_deriv.self_of_nhds)).2.2
    rw [hfi]
    simp [fdPath, fdPathDeriv, directForce_apply, Fin.sum_univ_three]
    norm_num
  · intro h0
    have h00 := congrFun h0 0
    simp [fdPath, fdPathDeriv, directForce_apply] at h00
  · intro h0
    have h00 := congrFun h0 0
    simp [fdPath, fdPathDeriv, directForce_apply, inertialForce_apply, φ', p''] at h00
    norm_num at h00

/-- Sharpness counterexample for the non-vanishing hypothesis `∀ i, p' t i ≠ 0` in
`dot_inertialForce_eq` and `dalembert_principle`: when `p' 0 0 = 0` while `p'' 0 0 ≠ 0`, no
vector `N : Fin 3 → ℝ` matching `φ' i / φ i` on `{i | φ i ≠ 0}` can satisfy
$\mathbf{p} \cdot \dot{\boldsymbol{\phi}} = \dot{\mathbf{p}} \cdot \mathbf{N}$ or
$(\mathbf{F} + \mathbf{N}) \cdot \dot{\mathbf{p}} = 0$. -/
theorem exists_inertial_identity_counterexample_of_zero_deriv :
    ∃ (p p' : ℝ → Fin 3 → ℝ) (φ' : Fin 3 → ℝ),
      (∀ᶠ s in 𝓝 (0 : ℝ), IsProbDist (p s)) ∧
        (∀ i, 0 < p 0 i) ∧
        (∀ᶠ s in 𝓝 (0 : ℝ), ∀ i, HasDerivAt (fun u ↦ p u i) (p' s i) s) ∧
        (∀ i, HasDerivAt (fun s ↦ relativeRate (p s) (p' s) i) (φ' i) 0) ∧
        p' 0 0 = 0 ∧
        ∀ N : Fin 3 → ℝ,
          (∀ i, directForce (p 0) (p' 0) i ≠ 0 → N i = φ' i / directForce (p 0) (p' 0) i) →
          (∑ i : Fin 3, p 0 i * φ' i) ≠ (∑ i : Fin 3, p' 0 i * N i) ∧
            ∑ i : Fin 3, (directForce (p 0) (p' 0) i + N i) * p' 0 i ≠ 0 := by
  let p'' : Fin 3 → ℝ := ![2, -1, -1]
  let φ' : Fin 3 → ℝ := fun i ↦
    (p'' i * fdDegPath 0 i - fdDegPathDeriv 0 i * fdDegPathDeriv 0 i) / fdDegPath 0 i ^ 2
  have hp_pos : ∀ i : Fin 3, 0 < fdDegPath 0 i := fdDegPath_pos_near.self_of_nhds
  have hp_deriv : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i : Fin 3,
      HasDerivAt (fun u ↦ fdDegPath u i) (fdDegPathDeriv s i) s :=
    Eventually.of_forall fun s i ↦ fdDegPath_hasDerivAt s i
  have hφ_deriv : ∀ i : Fin 3,
      HasDerivAt (fun s ↦ relativeRate (fdDegPath s) (fdDegPathDeriv s) i) (φ' i) 0 :=
    fun i ↦ hasDerivAt_relativeRate i (hp_pos i) (fdDegPath_hasDerivAt 0 i)
      (fdDegPathDeriv_hasDerivAt_zero i)
  refine ⟨fdDegPath, fdDegPathDeriv, φ', fdDegPath_isProbDist_near, hp_pos, hp_deriv, hφ_deriv,
    by simp [fdDegPathDeriv], fun N hN ↦ ?_⟩
  have hN1 : N 1 = -4 := by
    have hne : directForce (fdDegPath 0) (fdDegPathDeriv 0) 1 ≠ 0 := by
      simp [directForce_apply, fdDegPath, fdDegPathDeriv]
    rw [hN 1 hne]
    simp [directForce_apply, fdDegPath, fdDegPathDeriv, φ', p'']
    norm_num
  have hN2 : N 2 = 4 := by
    have hne : directForce (fdDegPath 0) (fdDegPathDeriv 0) 2 ≠ 0 := by
      simp [directForce_apply, fdDegPath, fdDegPathDeriv]
    rw [hN 2 hne]
    simp [directForce_apply, fdDegPath, fdDegPathDeriv, φ', p'']
    norm_num
  have hsum_lhs : (∑ i : Fin 3, fdDegPath 0 i * φ' i) = -6 := by
    simp [fdDegPath, fdDegPathDeriv, φ', p'', Fin.sum_univ_three]
    norm_num
  have hsum_rhs : (∑ i : Fin 3, fdDegPathDeriv 0 i * N i) = -8 := by
    simp [fdDegPathDeriv, Fin.sum_univ_three, hN1, hN2]
    norm_num
  have hdal_lhs : ∑ i : Fin 3,
      (directForce (fdDegPath 0) (fdDegPathDeriv 0) i + N i) * fdDegPathDeriv 0 i = -2 := by
    simp [directForce_apply, fdDegPath, fdDegPathDeriv, Fin.sum_univ_three, hN1, hN2]
    norm_num
  exact ⟨by linarith, by linarith⟩

/-- Impossibility of everywhere-positive relative rates on a finite probability curve: since
$\sum_i p_i(s) = 1$ near `t` forces `X` nonempty and $\sum_i p_i(t)\phi_i(t) = 0$, $\phi_i(t) =
\dot{p}_i(t)/p_i(t)$ cannot be strictly positive for all $i$. Consequently $\mathbf{N} =
\mathrm{d}\ln \boldsymbol{\phi}$ must denote the logarithmic derivative $\dot{\phi}_i / \phi_i
= \frac{\mathrm{d}}{\mathrm{d}t}\ln \lvert \phi_i \rvert$ rather than literal $\ln$ on
$(0, \infty)$. -/
theorem not_forall_pos_relativeRate {X : Type*} [Fintype X] {p : ℝ → X → ℝ}
    {p' : X → ℝ} {t : ℝ} (hp_near : ∀ᶠ s in 𝓝 t, IsProbDist (p s)) (hp_pos : ∀ i, 0 < p t i)
    (hp_deriv : ∀ i, HasDerivAt (fun s ↦ p s i) (p' i) t) :
    ¬ ∀ i, 0 < relativeRate (p t) p' i := by
  intro hpos
  obtain ⟨i₀⟩ := hp_near.self_of_nhds.nonempty
  have hmean := mean_relativeRate_eq_zero hp_near hp_pos hp_deriv
  rw [discreteMean_def] at hmean
  have hle : p t i₀ * relativeRate (p t) p' i₀ ≤ ∑ i : X, p t i * relativeRate (p t) p' i :=
    Finset.single_le_sum (fun i _ ↦ mul_nonneg (hp_pos i).le (hpos i).le) (Finset.mem_univ i₀)
  have hpos_i0 : 0 < p t i₀ * relativeRate (p t) p' i₀ := mul_pos (hp_pos i₀) (hpos i₀)
  linarith

end NonVacuityAndSharpness

end Papers.arxiv_2010_14544
