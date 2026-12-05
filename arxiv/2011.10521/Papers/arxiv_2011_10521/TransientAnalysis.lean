module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weina Wang, Qiaomin Xie, Mor
   Harchol-Balter, "Zero Queueing for Multi-Server Jobs", arXiv:2011.10521 (v2),
   https://arxiv.org/abs/2011.10521. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.Bennett
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Papers.arxiv_2011_10521.CouplingConcentration
public import Papers.arxiv_2011_10521.DiminishingQueueing
public import Papers.arxiv_2011_10521.FluidModel

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable

/-!
# Finite-Time Fluid Approximation, Remark 1, and Conjecture (`arXiv:2011.10521v2`)

This module completes the transient process-level fluid approximation theorem
(Theorem 4.3, Eq. (8)), Remark 1 (Eq. (20), fixed-`n` ergodicity in total variation and weak
convergence, and the open stationary limit-interchange conjecture Eq. (21)), and a joint
three-class non-vacuity witness for Wang--Xie--Harchol-Balter ("Zero Queueing for Multi-Server
Jobs", `arXiv:2011.10521v2`).

## Main declarations

* `scaleClassCount`, `auxQueueScaled`, `scaledFCFSLaw`: arrival-rate-scaled queue-length
  processes and law on `ProbabilityMeasure (Fin K → ℝ)`.
* `one_sub_auxDepRate_div_eq_fluidDrift`, `auxQueueScaled_eq_integral`: Kurtz centered
  integral representation of the scaled auxiliary `M/M/(n / m_i)` queue-length process.
* `auxQueueDevBound`, `auxQueue_finite_time_deviation_le`: Step 1 maximal finite-time deviation
  bound on `[0, T]`.
* `claim1_coupledFCFS_eq_auxQueue`, `coupledFCFS_ne_auxQueue_prob_le`,
  `coupledFCFS_finite_time_deviation_le`, `coupledFCFS_sSup_finite_time_deviation_le`:
  Claim 1 saturation margin and Step 2 finite-time coupled deviation bounds.
* `transient_fluid_approximation_exists`, `transient_fluid_approximation`: Theorem 4.3 (Eq. (8)).
* `transient_pointwise_in_probability`, `transient_pointwise_tendsto_integral`,
  `transient_pointwise_weak`, `transient_iterated_limit`,
  `fixed_n_tendsto_tvDist_stationary`, `StationaryFluidLimitConjecture`: Remark 1
  (Eq. (20), fixed-`n` convergence, and open conjecture Eq. (21)).
* `transientAnalysis_threeClass_witness`: joint non-vacuity witness on `K = 3`.

## Source correspondence

* Section 4 (`results.tex`: Theorem 4.3, Eq. (8)).
* Section 6.2 (`process-level.tex`: proof overview, Eqs. (17)--(19), Remark 1, Eqs. (20)--(21)).
* Appendix A (`proof_process_level.tex`: Steps 1--3, Claim 1, Eqs. (22)--(27)).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators BoundedContinuousFunction ENNReal NNReal Topology

namespace Papers.arxiv_2011_10521

/-! ### Scaled Queue-Length Processes and Kurtz Centered Representation -/

/-- Arrival-rate-scaled job counts `u ↦ (i ↦ X_i(u) / λ_i)` on `List (Fin K)`. -/
def scaleClassCount {K : ℕ} (Q : MultiServerFCFS K) (u : List (Fin K)) : Fin K → ℝ :=
  fun i ↦ (classCount u i : ℝ) / Q.arrivalRate i

/-- Unfolding lemma for `scaleClassCount`. -/
theorem scaleClassCount_def {K : ℕ} (Q : MultiServerFCFS K) :
    scaleClassCount Q = fun u i ↦ (classCount u i : ℝ) / Q.arrivalRate i := by
  rfl

/-- Pointwise evaluation of `scaleClassCount`. -/
@[simp]
theorem scaleClassCount_apply {K : ℕ} (Q : MultiServerFCFS K) (u : List (Fin K)) (i : Fin K) :
    scaleClassCount Q u i = (classCount u i : ℝ) / Q.arrivalRate i := by
  rfl

/-- Measurability of `scaleClassCount Q` on the discrete countable space `List (Fin K)`. -/
theorem measurable_scaleClassCount {K : ℕ} (Q : MultiServerFCFS K) :
    Measurable (scaleClassCount Q) :=
  Measurable.of_discrete

/-- Scaled auxiliary `M/M/(n / m_i)` queue-length process `\tilde{Y}^{(n)}_i(t) = Y_i(t) / λ_i`.
-/
def auxQueueScaled {K : ℕ} (Q : MultiServerFCFS K) (t : ℝ≥0) (ω : CoupledSample K) :
    Fin K → ℝ :=
  fun i ↦ (auxQueue Q t ω i : ℝ) / Q.arrivalRate i

/-- Unfolding lemma for `auxQueueScaled`. -/
theorem auxQueueScaled_def {K : ℕ} (Q : MultiServerFCFS K) (t : ℝ≥0) (ω : CoupledSample K) :
    auxQueueScaled Q t ω = fun i ↦ (auxQueue Q t ω i : ℝ) / Q.arrivalRate i := by
  rfl

/-- Pointwise evaluation of `auxQueueScaled`. -/
@[simp]
theorem auxQueueScaled_apply {K : ℕ} (Q : MultiServerFCFS K) (t : ℝ≥0) (ω : CoupledSample K)
    (i : Fin K) :
    auxQueueScaled Q t ω i = (auxQueue Q t ω i : ℝ) / Q.arrivalRate i := by
  rfl

/-- Coordinate measurability of `auxQueueScaled Q t · i`. -/
theorem measurable_auxQueueScaled_apply {K : ℕ} (Q : MultiServerFCFS K) (t : ℝ≥0) (i : Fin K) :
    Measurable (fun ω ↦ auxQueueScaled Q t ω i) :=
  (Measurable.of_discrete.comp (measurable_auxQueue_apply Q i t)).div_const _

/-- Joint measurability of `auxQueueScaled Q t`. -/
theorem measurable_auxQueueScaled {K : ℕ} (Q : MultiServerFCFS K) (t : ℝ≥0) :
    Measurable (auxQueueScaled Q t) :=
  measurable_pi_iff.mpr fun i ↦ measurable_auxQueueScaled_apply Q t i

/-- At `t = 0`, `auxQueueScaled Q 0 ω` equals `scaleClassCount Q ω.1`. -/
@[simp]
theorem auxQueueScaled_zero {K : ℕ} (Q : MultiServerFCFS K) (ω : CoupledSample K) :
    auxQueueScaled Q 0 ω = scaleClassCount Q ω.1 := by
  ext i
  simp [auxQueueScaled_apply, scaleClassCount_apply]

/-- Law of the scaled FCFS job-count vector at time `t` as a `ProbabilityMeasure`. -/
def scaledFCFSLaw {K : ℕ} (Q : MultiServerFCFS K) (ν₀ : Measure (List (Fin K)))
    [IsProbabilityMeasure ν₀] (t : ℝ≥0) : ProbabilityMeasure (Fin K → ℝ) :=
  ((coupledMeasure Q ν₀).map (fun ω ↦ scaleClassCount Q (coupledFCFS Q t ω))).toProbabilityMeasure

/-- Unfolding lemma for `scaledFCFSLaw`. -/
theorem scaledFCFSLaw_def {K : ℕ} (Q : MultiServerFCFS K) (ν₀ : Measure (List (Fin K)))
    [IsProbabilityMeasure ν₀] (t : ℝ≥0) :
    scaledFCFSLaw Q ν₀ t =
      ((coupledMeasure Q ν₀).map
        (fun ω ↦ scaleClassCount Q (coupledFCFS Q t ω))).toProbabilityMeasure := by
  rfl

/-- Drift identity `1 - μ_i min(c, n / m_i) / λ_i = fluidDrift μ_i ρ_i (c / λ_i)`. -/
theorem one_sub_auxDepRate_div_eq_fluidDrift {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K)
    (c : ℕ) :
    1 - auxDepRate Q i c / Q.arrivalRate i =
      fluidDrift (Q.mu i) (Q.classLoad i) ((c : ℝ) / Q.arrivalRate i) := by
  rw [auxDepRate_apply, fluidDrift_apply, Q.classLoad_apply]
  have hlam_ne : Q.arrivalRate i ≠ 0 := (Q.arrivalRate_pos i).ne'
  have hmu_ne : Q.mu i ≠ 0 := (Q.mu_pos i).ne'
  have hm_ne : (Q.m i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Q.m_pos i).ne'
  have hn_ne : (Q.n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Q.n_pos.ne'
  have hdiv_eq :
      Q.mu i * ((Q.n : ℝ) / (Q.m i : ℝ)) / Q.arrivalRate i =
        1 / (Q.arrivalRate i * (Q.m i : ℝ) / ((Q.n : ℝ) * Q.mu i)) := by
    field_simp [hlam_ne, hmu_ne, hm_ne, hn_ne]
  have hfac_pos : 0 < Q.mu i / Q.arrivalRate i := div_pos (Q.mu_pos i) (Q.arrivalRate_pos i)
  have hmul_c : Q.mu i * ((c : ℝ) / Q.arrivalRate i) = Q.mu i / Q.arrivalRate i * (c : ℝ) := by
    ring
  have hmul_cap : 1 / (Q.arrivalRate i * (Q.m i : ℝ) / ((Q.n : ℝ) * Q.mu i)) =
      Q.mu i / Q.arrivalRate i * ((Q.n : ℝ) / (Q.m i : ℝ)) := by
    rw [← hdiv_eq]; ring
  rcases le_total (c : ℝ) ((Q.n : ℝ) / (Q.m i : ℝ)) with hle | hge
  · have hle' := mul_le_mul_of_nonneg_left hle hfac_pos.le
    rw [← hmul_c, ← hmul_cap] at hle'
    rw [min_eq_left hle, min_eq_left hle']; ring
  · have hge' := mul_le_mul_of_nonneg_left hge hfac_pos.le
    rw [← hmul_c, ← hmul_cap] at hge'
    rw [min_eq_right hge, min_eq_right hge', hdiv_eq]

private lemma measurable_auxQueueScaled_toNNReal {K : ℕ} (Q : MultiServerFCFS K)
    (i : Fin K) (ω : CoupledSample K) :
    Measurable (fun s : ℝ ↦ auxQueueScaled Q s.toNNReal ω i) := by
  have hmono : Monotone (fun s : ℝ ↦ ω.2.1 (Set.Ioc 0 s.toNNReal)) := fun _ _ h ↦
    measure_mono (Set.Ioc_subset_Ioc_right (Real.toNNReal_mono h))
  have hm_clock : Measurable (fun s : ℝ ↦ clockCount ω s.toNNReal) := by
    simpa only [clockCount_def] using Measurable.nat_floor hmono.measurable.ennreal_toNNReal
  have heq : (fun s : ℝ ↦ auxQueueScaled Q s.toNNReal ω i) =
      (fun k : ℕ ↦ ((coupledWalk Q ω k).2 i : ℝ) / Q.arrivalRate i) ∘
        (fun s : ℝ ↦ clockCount ω s.toNNReal) := by
    ext s
    simp only [Function.comp_apply, auxQueueScaled_apply, auxQueue_def]
  rw [heq]
  exact Measurable.of_discrete.comp hm_clock

/-- Pathwise interval integrability of the fluid drift along `auxQueueScaled Q · ω i`. -/
theorem intervalIntegrable_fluidDrift_auxQueue {K : ℕ} (Q : MultiServerFCFS K)
    (i : Fin K) (ω : CoupledSample K) (t : ℝ≥0) :
    IntervalIntegrable
      (fun s : ℝ ↦ fluidDrift (Q.mu i) (Q.classLoad i) (auxQueueScaled Q s.toNNReal ω i))
      volume 0 (t : ℝ) := by
  have hm_drift : Measurable (fun s : ℝ ↦
      fluidDrift (Q.mu i) (Q.classLoad i) (auxQueueScaled Q s.toNNReal ω i)) :=
    (lipschitzWith_fluidDrift (ρ := Q.classLoad i) (Q.mu_pos i).le).continuous.measurable.comp
      (measurable_auxQueueScaled_toNNReal Q i ω)
  refine IntervalIntegrable.mono_fun
    (intervalIntegrable_const (c := 1 + 1 / Q.classLoad i))
    hm_drift.aestronglyMeasurable (ae_of_all _ fun s ↦ ?_)
  have hx_nn : 0 ≤ auxQueueScaled Q s.toNNReal ω i :=
    div_nonneg (Nat.cast_nonneg _) (Q.arrivalRate_pos i).le
  have hρ_inv_nn : 0 ≤ 1 / Q.classLoad i := one_div_nonneg.mpr (Q.classLoad_pos i).le
  have hmin_nn : 0 ≤ min (Q.mu i * auxQueueScaled Q s.toNNReal ω i) (1 / Q.classLoad i) :=
    le_min (mul_nonneg (Q.mu_pos i).le hx_nn) hρ_inv_nn
  have hmin_le : min (Q.mu i * auxQueueScaled Q s.toNNReal ω i) (1 / Q.classLoad i) ≤
      1 / Q.classLoad i := min_le_right _ _
  have habs : |fluidDrift (Q.mu i) (Q.classLoad i) (auxQueueScaled Q s.toNNReal ω i)| ≤
      1 + 1 / Q.classLoad i := by
    rw [fluidDrift_apply, abs_le]
    constructor <;> linarith
  have hconst_nn : 0 ≤ 1 + 1 / Q.classLoad i := add_nonneg zero_le_one hρ_inv_nn
  simpa only [Real.norm_eq_abs, Real.norm_of_nonneg hconst_nn] using habs

/-- Kurtz centered integral representation of `auxQueueScaled Q t ω i` on `[0, t]`. -/
theorem auxQueueScaled_eq_integral {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K)
    (t : ℝ≥0) (ω : CoupledSample K) :
    auxQueueScaled Q t ω i =
      scaleClassCount Q ω.1 i +
        ((coupledArrCount Q i t ω : ℝ) - Q.arrivalRate i * (t : ℝ)) / Q.arrivalRate i -
        ((coupledDepCount Q i t ω : ℝ) - auxDepCompensator Q i t ω) / Q.arrivalRate i +
        ∫ s in (0 : ℝ)..(t : ℝ),
          fluidDrift (Q.mu i) (Q.classLoad i) (auxQueueScaled Q s.toNNReal ω i) := by
  have hint_eq :
      (∫ s in (0 : ℝ)..(t : ℝ),
          fluidDrift (Q.mu i) (Q.classLoad i) (auxQueueScaled Q s.toNNReal ω i)) =
        (t : ℝ) - auxDepCompensator Q i t ω / Q.arrivalRate i := by
    have hfun : (fun s : ℝ ↦
          fluidDrift (Q.mu i) (Q.classLoad i) (auxQueueScaled Q s.toNNReal ω i)) =
        fun s : ℝ ↦ 1 - auxDepRate Q i (auxQueue Q s.toNNReal ω i) / Q.arrivalRate i := by
      ext s
      rw [auxQueueScaled_apply, one_sub_auxDepRate_div_eq_fluidDrift]
    rw [hfun, intervalIntegral.integral_sub (intervalIntegrable_const)
      ((intervalIntegrable_auxDepRate_auxQueue Q i ω t).div_const _)]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
      intervalIntegral.integral_div, auxDepCompensator_def]
  have hreal := auxQueue_real_eq Q i t ω
  have hlam_ne : Q.arrivalRate i ≠ 0 := (Q.arrivalRate_pos i).ne'
  have hscaled : auxQueueScaled Q t ω i =
      scaleClassCount Q ω.1 i + (coupledArrCount Q i t ω : ℝ) / Q.arrivalRate i -
        (coupledDepCount Q i t ω : ℝ) / Q.arrivalRate i := by
    rw [auxQueueScaled_apply, scaleClassCount_apply, hreal]
    field_simp [hlam_ne]
  rw [hscaled, hint_eq]
  field_simp [hlam_ne]
  ring

/-! ### Step 1: Maximal Finite-Time Deviation Bound for `auxQueueScaled` -/

private lemma arrCount_le {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K)
    (ω : CoupledSample K) (k : ℕ) : arrCount Q i ω k ≤ k := by
  rw [arrCount_def]
  calc
    ∑ j ∈ Finset.range k, arrStep Q i (ω.2.2 j)
        ≤ ∑ _j ∈ Finset.range k, 1 := Finset.sum_le_sum fun j _ ↦ by
          rw [arrStep_def]; split_ifs <;> decide
    _ = k := by simp

private lemma auxQueue_le_of_clockCount_le {K : ℕ} (Q : MultiServerFCFS K) (i : Fin K)
    (ω : CoupledSample K) {T s : ℝ≥0} (hs : s ≤ T) (hfin : ω.2.1 (Set.Ioc 0 T) < ∞) :
    auxQueue Q s ω i ≤ classCount ω.1 i + clockCount ω T := by
  have hclk_le : clockCount ω s ≤ clockCount ω T := by
    rw [clockCount_apply, clockCount_apply]
    exact Nat.floor_mono
      (ENNReal.toNNReal_mono hfin.ne (measure_mono (Set.Ioc_subset_Ioc_right hs)))
  rw [auxQueue_def, coupledWalk_snd_eq]
  exact (Nat.sub_le _ _).trans (Nat.add_le_add_left ((arrCount_le Q i ω _).trans hclk_le) _)

/-- Maximal finite-time Bennett--Gronwall deviation tail bound on `[0, T]` for class `i` with
margin `η`. -/
def auxQueueDevBound {K : ℕ} (Q : MultiServerFCFS K) (ν₀ : Measure (List (Fin K)))
    (i : Fin K) (y₀ : ℝ) (T : ℝ≥0) (η : ℝ) : ℝ :=
  let ε' : ℝ := η * Real.exp (-(Q.mu i * (T : ℝ))) / 3
  ν₀.real {u : List (Fin K) | ε' < |scaleClassCount Q u i - y₀|} +
    2 * Real.exp (-(Q.arrivalRate i * (T : ℝ)) * bennettRate (ε' / (T : ℝ))) +
    2 * Real.exp (-(depCapRate Q i * (T : ℝ)) * bennettRate (Q.classLoad i * ε' / (T : ℝ)))

/-- Unfolding lemma for `auxQueueDevBound`. -/
theorem auxQueueDevBound_def {K : ℕ} (Q : MultiServerFCFS K)
    (ν₀ : Measure (List (Fin K))) :
    auxQueueDevBound Q ν₀ = fun (i : Fin K) (y₀ : ℝ) (T : ℝ≥0) (η : ℝ) ↦
      let ε' : ℝ := η * Real.exp (-(Q.mu i * (T : ℝ))) / 3
      ν₀.real {u : List (Fin K) | ε' < |scaleClassCount Q u i - y₀|} +
        2 * Real.exp (-(Q.arrivalRate i * (T : ℝ)) * bennettRate (ε' / (T : ℝ))) +
        2 * Real.exp (-(depCapRate Q i * (T : ℝ)) *
          bennettRate (Q.classLoad i * ε' / (T : ℝ))) :=
  by rfl

/-- Pointwise evaluation of `auxQueueDevBound`. -/
@[simp]
theorem auxQueueDevBound_apply {K : ℕ} (Q : MultiServerFCFS K) (ν₀ : Measure (List (Fin K)))
    (i : Fin K) (y₀ : ℝ) (T : ℝ≥0) (η : ℝ) : auxQueueDevBound Q ν₀ i y₀ T η =
    let ε' : ℝ := η * Real.exp (-(Q.mu i * (T : ℝ))) / 3
    ν₀.real {u : List (Fin K) | ε' < |scaleClassCount Q u i - y₀|} +
      2 * Real.exp (-(Q.arrivalRate i * (T : ℝ)) * bennettRate (ε' / (T : ℝ))) +
      2 * Real.exp (-(depCapRate Q i * (T : ℝ)) * bennettRate (Q.classLoad i * ε' / (T : ℝ))) :=
  by rfl

/-- **Step 1 (Eq. (19) / Eq. (24))**: maximal finite-time deviation tail bound on `[0, T]` for the
scaled auxiliary queue `auxQueueScaled Q · ω i` around the fluid ODE trajectory `fluidSolution`. -/
theorem auxQueue_finite_time_deviation_le {K : ℕ} (Q : MultiServerFCFS K)
    (ν₀ : Measure (List (Fin K))) [IsProbabilityMeasure ν₀] (i : Fin K) (y₀ : ℝ)
    {T : ℝ≥0} (hT : 0 < T) {η : ℝ} (hη : 0 < η) :
    let ε' : ℝ := η * Real.exp (-(Q.mu i * (T : ℝ))) / 3
    (coupledMeasure Q ν₀).real {ω | ∃ t ∈ Set.Icc (0 : ℝ≥0) T,
        η < |auxQueueScaled Q t ω i -
          fluidSolution (ρ := Q.classLoad i) (Q.mu_pos i).le y₀ (t : ℝ)|} ≤
      ν₀.real {u : List (Fin K) | ε' < |scaleClassCount Q u i - y₀|} +
        2 * Real.exp (-(Q.arrivalRate i * (T : ℝ)) * bennettRate (ε' / (T : ℝ))) +
        2 * Real.exp (-(depCapRate Q i * (T : ℝ)) *
          bennettRate (Q.classLoad i * ε' / (T : ℝ))) := by
  intro ε'
  let P := coupledMeasure Q ν₀
  have hprm := isPoissonRandomMeasure_coupledMeasure Q ν₀
  let _ := isLocallyFiniteMeasure_unifRate_nnvolume Q
  have hε'_pos : 0 < ε' := by dsimp only [ε']; positivity
  let BadInf : Set (CoupledSample K) := {ω | ¬ ω.2.1 (Set.Ioc 0 T) < ∞}
  let E₀ : Set (CoupledSample K) := {ω | ε' < |scaleClassCount Q ω.1 i - y₀|}
  let E₁ : Set (CoupledSample K) := {ω | ∃ t ∈ Set.Icc (0 : ℝ≥0) T,
    Q.arrivalRate i * ε' < |(coupledArrCount Q i t ω : ℝ) - Q.arrivalRate i * (t : ℝ)|}
  let E₂ : Set (CoupledSample K) := {ω | ∃ t ∈ Set.Icc (0 : ℝ≥0) T,
    Q.arrivalRate i * ε' < |(coupledDepCount Q i t ω : ℝ) - auxDepCompensator Q i t ω|}
  let Target : Set (CoupledSample K) := {ω | ∃ t ∈ Set.Icc (0 : ℝ≥0) T,
    η < |auxQueueScaled Q t ω i -
      fluidSolution (ρ := Q.classLoad i) (Q.mu_pos i).le y₀ (t : ℝ)|}
  have hsub : Target ⊆ BadInf ∪ (E₀ ∪ (E₁ ∪ E₂)) := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    rcases hnot with ⟨hfin_not, h0_not, h1_not, h2_not⟩
    have hfin : ω.2.1 (Set.Ioc 0 T) < ∞ := not_not.mp hfin_not
    have h0 : |scaleClassCount Q ω.1 i - y₀| ≤ ε' := not_lt.mp h0_not
    have h1 : ∀ t ∈ Set.Icc (0 : ℝ≥0) T,
        |(coupledArrCount Q i t ω : ℝ) - Q.arrivalRate i * (t : ℝ)| ≤
          Q.arrivalRate i * ε' := fun t ht ↦ by
      by_contra hlt; exact h1_not ⟨t, ht, not_le.mp hlt⟩
    have h2 : ∀ t ∈ Set.Icc (0 : ℝ≥0) T,
        |(coupledDepCount Q i t ω : ℝ) - auxDepCompensator Q i t ω| ≤
          Q.arrivalRate i * ε' := fun t ht ↦ by
      by_contra hlt; exact h2_not ⟨t, ht, not_le.mp hlt⟩
    let y : ℝ → ℝ := fluidSolution (ρ := Q.classLoad i) (Q.mu_pos i).le y₀
    let u : ℝ → ℝ := fun s ↦ |auxQueueScaled Q s.toNNReal ω i - y s|
    have hm_aux := measurable_auxQueueScaled_toNNReal Q i ω
    have hy_cont : Continuous y := continuous_fluidSolution (Q.mu_pos i).le y₀
    have hu_meas : Measurable u := continuous_abs.measurable.comp (hm_aux.sub hy_cont.measurable)
    obtain ⟨My, hMy⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hy_cont.continuousOn (s := Set.Icc (0 : ℝ) (T : ℝ)))
    let M : ℝ := ((classCount ω.1 i + clockCount ω T : ℕ) : ℝ) / Q.arrivalRate i + My
    have hu_bdd : ∀ s ∈ Set.Icc (0 : ℝ) (T : ℝ), u s ≤ M := fun s hs ↦ by
      have haux_le : auxQueue Q s.toNNReal ω i ≤ classCount ω.1 i + clockCount ω T :=
        auxQueue_le_of_clockCount_le Q i ω (Real.toNNReal_le_iff_le_coe.mpr hs.2) hfin
      have hscaled_le : |auxQueueScaled Q s.toNNReal ω i| ≤
          ((classCount ω.1 i + clockCount ω T : ℕ) : ℝ) / Q.arrivalRate i := by
        rw [auxQueueScaled_apply,
          abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Q.arrivalRate_pos i).le)]
        exact div_le_div_of_nonneg_right (Nat.cast_le.mpr haux_le) (Q.arrivalRate_pos i).le
      have hy_le : |y s| ≤ My := by simpa [Real.norm_eq_abs] using hMy s hs
      exact (abs_sub _ _).trans (add_le_add hscaled_le hy_le)
    have hu_int : IntervalIntegrable u volume 0 (T : ℝ) := by
      refine IntervalIntegrable.mono_fun (intervalIntegrable_const (c := max M 0))
        hu_meas.aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_uIoc).mpr (ae_of_all _ fun s hs ↦ ?_)
      rw [Set.uIoc_of_le (NNReal.coe_nonneg T)] at hs
      dsimp only
      rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _), Real.norm_of_nonneg (le_max_right _ _)]
      exact (hu_bdd s ⟨hs.1.le, hs.2⟩).trans (le_max_left _ _)
    have hu_le : ∀ s ∈ Set.Icc (0 : ℝ) (T : ℝ), u s ≤ 3 * ε' + Q.mu i * ∫ r in (0 : ℝ)..s, u r :=
      fun s hs ↦ by
        let t' : ℝ≥0 := s.toNNReal
        have ht'_coe : (t' : ℝ) = s := Real.coe_toNNReal s hs.1
        have ht'_icc : t' ∈ Set.Icc (0 : ℝ≥0) T :=
          ⟨bot_le, Real.toNNReal_le_iff_le_coe.mpr hs.2⟩
        have hX := auxQueueScaled_eq_integral Q i t' ω
        have hY : y s = y₀ + ∫ r in (0 : ℝ)..s, fluidDrift (Q.mu i) (Q.classLoad i) (y r) :=
          fluidSolution_eq_integral (Q.mu_pos i).le y₀ s
        have hint_X := intervalIntegrable_fluidDrift_auxQueue Q i ω t'
        have hint_Y : IntervalIntegrable
            (fun r : ℝ ↦ fluidDrift (Q.mu i) (Q.classLoad i) (y r)) volume 0 s :=
          ((lipschitzWith_fluidDrift (Q.mu_pos i).le).continuous.comp hy_cont).intervalIntegrable
            0 s
        rw [ht'_coe] at hX hint_X
        have hsub : auxQueueScaled Q t' ω i - y s =
            (scaleClassCount Q ω.1 i - y₀) +
              ((coupledArrCount Q i t' ω : ℝ) - Q.arrivalRate i * s) / Q.arrivalRate i -
              ((coupledDepCount Q i t' ω : ℝ) - auxDepCompensator Q i t' ω) / Q.arrivalRate i +
              ∫ r in (0 : ℝ)..s,
                (fluidDrift (Q.mu i) (Q.classLoad i) (auxQueueScaled Q r.toNNReal ω i) -
                  fluidDrift (Q.mu i) (Q.classLoad i) (y r)) := by
          rw [hX, hY, intervalIntegral.integral_sub hint_X hint_Y]; ring
        have hterm1 :
            |((coupledArrCount Q i t' ω : ℝ) - Q.arrivalRate i * s) / Q.arrivalRate i| ≤ ε' := by
          rw [abs_div, abs_of_pos (Q.arrivalRate_pos i), div_le_iff₀ (Q.arrivalRate_pos i),
            mul_comm ε', ← ht'_coe]
          exact h1 t' ht'_icc
        have hterm2 :
            |((coupledDepCount Q i t' ω : ℝ) - auxDepCompensator Q i t' ω) / Q.arrivalRate i| ≤
              ε' := by
          rw [abs_div, abs_of_pos (Q.arrivalRate_pos i), div_le_iff₀ (Q.arrivalRate_pos i),
            mul_comm ε']
          exact h2 t' ht'_icc
        have hterm3 :
            |∫ r in (0 : ℝ)..s,
                (fluidDrift (Q.mu i) (Q.classLoad i) (auxQueueScaled Q r.toNNReal ω i) -
                  fluidDrift (Q.mu i) (Q.classLoad i) (y r))| ≤
              Q.mu i * ∫ r in (0 : ℝ)..s, u r := by
          have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
            (f := fun r ↦ fluidDrift (Q.mu i) (Q.classLoad i) (auxQueueScaled Q r.toNNReal ω i) -
              fluidDrift (Q.mu i) (Q.classLoad i) (y r)) hs.1
          simp only [Real.norm_eq_abs] at hnorm
          have hu_s : IntervalIntegrable u volume 0 s := hu_int.mono_set (by
            rw [Set.uIcc_of_le hs.1, Set.uIcc_of_le (NNReal.coe_nonneg T)]
            exact Set.Icc_subset_Icc_right hs.2)
          have hmono_int :
              ∫ r in (0 : ℝ)..s,
                  |fluidDrift (Q.mu i) (Q.classLoad i) (auxQueueScaled Q r.toNNReal ω i) -
                    fluidDrift (Q.mu i) (Q.classLoad i) (y r)| ≤
                ∫ r in (0 : ℝ)..s, Q.mu i * u r := by
            refine intervalIntegral.integral_mono_on hs.1 (hint_X.sub hint_Y).abs
              (hu_s.const_mul _) fun r _ ↦ ?_
            have hdist := (lipschitzWith_fluidDrift
              (ρ := Q.classLoad i) (Q.mu_pos i).le).dist_le_mul
              (auxQueueScaled Q r.toNNReal ω i) (y r)
            rw [Real.dist_eq] at hdist
            exact hdist
          rw [← intervalIntegral.integral_const_mul]
          exact hnorm.trans hmono_int
        let A := scaleClassCount Q ω.1 i - y₀
        let B := ((coupledArrCount Q i t' ω : ℝ) - Q.arrivalRate i * s) / Q.arrivalRate i
        let C := ((coupledDepCount Q i t' ω : ℝ) - auxDepCompensator Q i t' ω) / Q.arrivalRate i
        let D := ∫ r in (0 : ℝ)..s,
          (fluidDrift (Q.mu i) (Q.classLoad i) (auxQueueScaled Q r.toNNReal ω i) -
            fluidDrift (Q.mu i) (Q.classLoad i) (y r))
        have htri : u s ≤ |A| + |B| + |C| + |D| := by
          change |auxQueueScaled Q t' ω i - y s| ≤ _
          rw [hsub]
          linarith [abs_add_le (A + B - C) D, abs_sub (A + B) C, abs_add_le A B]
        linarith
    have hgron := le_mul_exp_end_of_le_add_mul_intervalIntegral (NNReal.coe_nonneg T)
      (Q.mu_pos i).le (by positivity) hu_int hu_bdd hu_le
    rcases hω with ⟨t, ht, hlt⟩
    have hgr := hgron (t : ℝ) ⟨NNReal.coe_nonneg t, NNReal.coe_le_coe.mpr ht.2⟩
    have hcalc : (3 * ε') * Real.exp (Q.mu i * (T : ℝ)) = η := by
      dsimp only [ε']
      calc
        3 * (η * Real.exp (-(Q.mu i * (T : ℝ))) / 3) * Real.exp (Q.mu i * (T : ℝ))
            = η * (Real.exp (-(Q.mu i * (T : ℝ))) * Real.exp (Q.mu i * (T : ℝ))) := by ring
        _ = η := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have ht_eq : |auxQueueScaled Q t ω i - y (t : ℝ)| = u (t : ℝ) := by simp [u, Real.toNNReal_coe]
    linarith [ht_eq ▸ hgr]
  have hBadInf : P.real BadInf = 0 := by
    rw [measureReal_eq_zero_iff]
    exact ae_iff.mp (hprm.ae_lt_top measurableSet_Ioc measure_Ioc_lt_top)
  have hE₀ : P.real E₀ = ν₀.real {u : List (Fin K) | ε' < |scaleClassCount Q u i - y₀|} := by
    rw [Measure.real_def, Measure.real_def, ← map_fst_coupledMeasure Q ν₀,
      Measure.map_apply measurable_fst (Set.to_countable _).measurableSet]
    rfl
  have hE₁ : P.real E₁ ≤
      2 * Real.exp (-(Q.arrivalRate i * (T : ℝ)) * bennettRate (ε' / (T : ℝ))) := by
    have hben := coupledArrCount_maximal_bennett Q ν₀ i hT
      (x := Q.arrivalRate i * ε') (mul_nonneg (Q.arrivalRate_pos i).le hε'_pos.le)
    have hdiv : Q.arrivalRate i * ε' / (Q.arrivalRate i * (T : ℝ)) = ε' / (T : ℝ) := by
      have hlam_ne : Q.arrivalRate i ≠ 0 := (Q.arrivalRate_pos i).ne'
      have hT_ne : (T : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hT).ne'
      field_simp [hlam_ne, hT_ne]
    rwa [hdiv] at hben
  have hE₂ : P.real E₂ ≤
      2 * Real.exp (-(depCapRate Q i * (T : ℝ)) *
        bennettRate (Q.classLoad i * ε' / (T : ℝ))) := by
    have hben := coupledDepCount_maximal_bennett Q ν₀ i hT
      (x := Q.arrivalRate i * ε') (mul_nonneg (Q.arrivalRate_pos i).le hε'_pos.le)
    have hdiv : Q.arrivalRate i * ε' / (depCapRate Q i * (T : ℝ)) =
        Q.classLoad i * ε' / (T : ℝ) := by
      rw [depCapRate_def, Q.classLoad_apply]
      have hmu_ne : Q.mu i ≠ 0 := (Q.mu_pos i).ne'
      have hm_ne : (Q.m i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Q.m_pos i).ne'
      have hn_ne : (Q.n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Q.n_pos.ne'
      have hT_ne : (T : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hT).ne'
      field_simp [hmu_ne, hm_ne, hn_ne, hT_ne]
    rwa [hdiv] at hben
  linarith [measureReal_mono (μ := P) hsub, measureReal_union_le (μ := P) BadInf (E₀ ∪ (E₁ ∪ E₂)),
    measureReal_union_le (μ := P) E₀ (E₁ ∪ E₂), measureReal_union_le (μ := P) E₁ E₂]

/-! ### Claim 1 and Step 2: Pathwise Coupling and Coupled Deviation Bounds -/

/-- **Claim 1 (Eq. (25))**: almost surely under `coupledMeasure Q ν₀`, if every
class of `auxQueueScaled` stays within `claimDelta` of `fluidSolution` on `[0, T]`, then
`classCount (coupledFCFS Q t ω) = auxQueue Q t ω` for all `t ∈ [0, T]`. -/
theorem claim1_coupledFCFS_eq_auxQueue {K : ℕ} (Q : MultiServerFCFS K)
    (ν₀ : Measure (List (Fin K))) [IsProbabilityMeasure ν₀]
    (hload_tot : Q.totalLoad < 1) {y₀ : Fin K → ℝ}
    (hy₀ : ∀ i : Fin K, y₀ i < 1 / (Q.totalLoad * Q.mu i)) (T : ℝ≥0) :
    let _ := Q.neZero_K
    ∀ᵐ ω ∂(coupledMeasure Q ν₀),
      (∀ i : Fin K, ∀ t ∈ Set.Icc (0 : ℝ≥0) T,
        |auxQueueScaled Q t ω i -
          fluidSolution (ρ := Q.classLoad i) (Q.mu_pos i).le (y₀ i) (t : ℝ)| ≤
          claimDelta Q.mu Q.classLoad y₀) →
      ∀ t ∈ Set.Icc (0 : ℝ≥0) T, classCount (coupledFCFS Q t ω) = auxQueue Q t ω := by
  let _ := Q.neZero_K
  filter_upwards [ae_coupledFCFS_eq_auxQueue_of_forall_sum_mul_le Q ν₀ T] with ω hcoupl
  intro hdev
  refine hcoupl fun t ht ↦ ?_
  have hrho_tot : ∑ i : Fin K, Q.classLoad i < 1 := by rwa [← Q.totalLoad_def]
  have hy₀' : ∀ i : Fin K, y₀ i < 1 / ((∑ j : Fin K, Q.classLoad j) * Q.mu i) := by
    simpa only [← Q.totalLoad_def] using hy₀
  have hsum_le : ∑ i : Fin K, Q.classLoad i * Q.mu i * auxQueueScaled Q t ω i ≤ 1 :=
    sum_mul_le_one_of_abs_sub_fluidSolution_le Q.mu_pos Q.classLoad_pos hrho_tot hy₀'
      (NNReal.coe_nonneg t) fun i ↦ hdev i t ht
  have hmul : (Q.n : ℝ) * ∑ i : Fin K, Q.classLoad i * Q.mu i * auxQueueScaled Q t ω i ≤
      (Q.n : ℝ) :=
    (mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _)).trans_eq (mul_one _)
  have hident :
      (Q.n : ℝ) * ∑ i : Fin K, Q.classLoad i * Q.mu i * auxQueueScaled Q t ω i =
        ∑ i : Fin K, (Q.m i : ℝ) * (auxQueue Q t ω i : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [auxQueueScaled_apply]
    have hlam_ne : Q.arrivalRate i ≠ 0 := (Q.arrivalRate_pos i).ne'
    have hrel := Q.arrivalRate_mul_m_eq i
    calc
      (Q.n : ℝ) * (Q.classLoad i * Q.mu i * ((auxQueue Q t ω i : ℝ) / Q.arrivalRate i)) =
          ((Q.n : ℝ) * Q.classLoad i * Q.mu i) * (auxQueue Q t ω i : ℝ) / Q.arrivalRate i := by
        ring
      _ = (Q.arrivalRate i * (Q.m i : ℝ)) * (auxQueue Q t ω i : ℝ) / Q.arrivalRate i := by
        rw [hrel]
      _ = (Q.m i : ℝ) * (auxQueue Q t ω i : ℝ) := by
        field_simp [hlam_ne]
  rw [hident] at hmul
  exact_mod_cast hmul

/-- **Step 2 (Eq. (26))**: probability that `coupledFCFS` and `auxQueue` decouple
on `[0, T]`. -/
theorem coupledFCFS_ne_auxQueue_prob_le {K : ℕ} (Q : MultiServerFCFS K)
    (ν₀ : Measure (List (Fin K))) [IsProbabilityMeasure ν₀]
    (hload_tot : Q.totalLoad < 1) {y₀ : Fin K → ℝ}
    (hy₀ : ∀ i : Fin K, y₀ i < 1 / (Q.totalLoad * Q.mu i))
    {T : ℝ≥0} (hT : 0 < T) :
    let _ := Q.neZero_K
    let δ : ℝ := claimDelta Q.mu Q.classLoad y₀
    (coupledMeasure Q ν₀).real {ω | ∃ t ∈ Set.Icc (0 : ℝ≥0) T,
        classCount (coupledFCFS Q t ω) ≠ auxQueue Q t ω} ≤
      ∑ i : Fin K, auxQueueDevBound Q ν₀ i (y₀ i) T δ := by
  intro _ δ
  let P := coupledMeasure Q ν₀
  have hρ_tot : ∑ i : Fin K, Q.classLoad i < 1 := by rwa [← Q.totalLoad_def]
  have hy₀' : ∀ i : Fin K, y₀ i < 1 / ((∑ j : Fin K, Q.classLoad j) * Q.mu i) := by
    simpa only [← Q.totalLoad_def] using hy₀
  have hδ_pos : 0 < δ := claimDelta_pos Q.mu_pos Q.classLoad_pos hρ_tot hy₀'
  let Good : Set (CoupledSample K) :=
    {ω | (∀ i : Fin K, ∀ t ∈ Set.Icc (0 : ℝ≥0) T,
        |auxQueueScaled Q t ω i -
          fluidSolution (ρ := Q.classLoad i) (Q.mu_pos i).le (y₀ i) (t : ℝ)| ≤ δ) →
      ∀ t ∈ Set.Icc (0 : ℝ≥0) T, classCount (coupledFCFS Q t ω) = auxQueue Q t ω}
  have hBad_null : P.real Goodᶜ = 0 :=
    (measureReal_eq_zero_iff).mpr (ae_iff.mp (claim1_coupledFCFS_eq_auxQueue Q ν₀ hload_tot hy₀ T))
  let Deviate (i : Fin K) : Set (CoupledSample K) :=
    {ω | ∃ t ∈ Set.Icc (0 : ℝ≥0) T,
      δ < |auxQueueScaled Q t ω i -
        fluidSolution (ρ := Q.classLoad i) (Q.mu_pos i).le (y₀ i) (t : ℝ)|}
  have hsub :
      {ω | ∃ t ∈ Set.Icc (0 : ℝ≥0) T, classCount (coupledFCFS Q t ω) ≠ auxQueue Q t ω} ⊆
        Goodᶜ ∪ ⋃ i : Fin K, Deviate i := by
    rintro ω ⟨t, ht, hne⟩
    by_cases hgood : ω ∈ Good
    · right
      rw [Set.mem_iUnion]
      by_contra hnone
      push Not at hnone
      have hle : ∀ i : Fin K, ∀ s ∈ Set.Icc (0 : ℝ≥0) T,
          |auxQueueScaled Q s ω i -
            fluidSolution (ρ := Q.classLoad i) (Q.mu_pos i).le (y₀ i) (s : ℝ)| ≤ δ :=
        fun i s hs ↦ by by_contra hgt; exact hnone i ⟨s, hs, not_le.mp hgt⟩
      exact hne (hgood hle t ht)
    · exact Or.inl hgood
  have hunion :
      P.real {ω | ∃ t ∈ Set.Icc (0 : ℝ≥0) T, classCount (coupledFCFS Q t ω) ≠ auxQueue Q t ω} ≤
        P.real Goodᶜ + ∑ i : Fin K, P.real (Deviate i) :=
    (measureReal_mono hsub).trans
      ((measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_iUnion_fintype_le _)))
  rw [hBad_null, zero_add] at hunion
  exact hunion.trans (Finset.sum_le_sum fun i _ ↦ by
    simpa only [auxQueueDevBound_apply] using
      auxQueue_finite_time_deviation_le Q ν₀ i (y₀ i) hT hδ_pos)

/-- Combined finite-time deviation bound (Appendix A, Eq. (27) in Step 3, `∃ t` form).
-/
theorem coupledFCFS_finite_time_deviation_le {K : ℕ} (Q : MultiServerFCFS K)
    (ν₀ : Measure (List (Fin K))) [IsProbabilityMeasure ν₀]
    (hload_tot : Q.totalLoad < 1) {y₀ : Fin K → ℝ}
    (hy₀ : ∀ i : Fin K, y₀ i < 1 / (Q.totalLoad * Q.mu i))
    {T : ℝ≥0} (hT : 0 < T) {ε : ℝ} (hε : 0 < ε) :
    let _ := Q.neZero_K
    let δ : ℝ := claimDelta Q.mu Q.classLoad y₀
    let ε_i : ℝ := ε / (K : ℝ)
    (coupledMeasure Q ν₀).real {ω | ∃ t ∈ Set.Icc (0 : ℝ≥0) T,
        ε < ∑ i : Fin K, |scaleClassCount Q (coupledFCFS Q t ω) i -
          fluidSolution (ρ := Q.classLoad i) (Q.mu_pos i).le (y₀ i) (t : ℝ)|} ≤
      (∑ i : Fin K, auxQueueDevBound Q ν₀ i (y₀ i) T δ) +
        (∑ i : Fin K, auxQueueDevBound Q ν₀ i (y₀ i) T ε_i) := by
  intro _ δ ε_i
  let P := coupledMeasure Q ν₀
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr Q.K_pos
  have hεi_pos : 0 < ε_i := div_pos hε hK_pos
  let E_ne : Set (CoupledSample K) :=
    {ω | ∃ t ∈ Set.Icc (0 : ℝ≥0) T, classCount (coupledFCFS Q t ω) ≠ auxQueue Q t ω}
  let E_aux (i : Fin K) : Set (CoupledSample K) :=
    {ω | ∃ t ∈ Set.Icc (0 : ℝ≥0) T,
      ε_i < |auxQueueScaled Q t ω i -
        fluidSolution (ρ := Q.classLoad i) (Q.mu_pos i).le (y₀ i) (t : ℝ)|}
  have hsub :
      {ω | ∃ t ∈ Set.Icc (0 : ℝ≥0) T,
          ε < ∑ i : Fin K, |scaleClassCount Q (coupledFCFS Q t ω) i -
            fluidSolution (ρ := Q.classLoad i) (Q.mu_pos i).le (y₀ i) (t : ℝ)|} ⊆
        E_ne ∪ ⋃ i : Fin K, E_aux i := by
    rintro ω ⟨t, ht, hgt⟩
    by_cases hne : ∃ s ∈ Set.Icc (0 : ℝ≥0) T, classCount (coupledFCFS Q s ω) ≠ auxQueue Q s ω
    · exact Or.inl hne
    · right
      rw [Set.mem_iUnion]
      push Not at hne
      have heq_sum :
          (∑ i : Fin K, |scaleClassCount Q (coupledFCFS Q t ω) i -
              fluidSolution (ρ := Q.classLoad i) (Q.mu_pos i).le (y₀ i) (t : ℝ)|) =
            ∑ i : Fin K, |auxQueueScaled Q t ω i -
              fluidSolution (ρ := Q.classLoad i) (Q.mu_pos i).le (y₀ i) (t : ℝ)| :=
        Finset.sum_congr rfl fun i _ ↦ by rw [scaleClassCount_apply, auxQueueScaled_apply, hne t ht]
      rw [heq_sum] at hgt
      by_contra hnone
      push Not at hnone
      have hle_sum :
          (∑ i : Fin K, |auxQueueScaled Q t ω i -
              fluidSolution (ρ := Q.classLoad i) (Q.mu_pos i).le (y₀ i) (t : ℝ)|) ≤ ε :=
        calc
          ∑ i : Fin K, |auxQueueScaled Q t ω i -
              fluidSolution (ρ := Q.classLoad i) (Q.mu_pos i).le (y₀ i) (t : ℝ)|
              ≤ ∑ _i : Fin K, ε_i := Finset.sum_le_sum fun i _ ↦ by
                by_contra hlt; exact hnone i ⟨t, ht, not_le.mp hlt⟩
          _ = (K : ℝ) * (ε / (K : ℝ)) := by simp [ε_i]
          _ = ε := mul_div_cancel₀ ε hK_pos.ne'
      linarith
  have hunion :
      P.real {ω | ∃ t ∈ Set.Icc (0 : ℝ≥0) T,
          ε < ∑ i : Fin K, |scaleClassCount Q (coupledFCFS Q t ω) i -
            fluidSolution (ρ := Q.classLoad i) (Q.mu_pos i).le (y₀ i) (t : ℝ)|} ≤
        P.real E_ne + ∑ i : Fin K, P.real (E_aux i) :=
    (measureReal_mono hsub).trans
      ((measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_iUnion_fintype_le _)))
  exact hunion.trans (add_le_add (coupledFCFS_ne_auxQueue_prob_le Q ν₀ hload_tot hy₀ hT)
    (Finset.sum_le_sum fun i _ ↦ by
      simpa only [auxQueueDevBound_apply] using
        auxQueue_finite_time_deviation_le Q ν₀ i (y₀ i) hT hεi_pos))

private lemma exists_of_lt_sSup_Icc {T : ℝ≥0} {ε : ℝ} (hε : 0 < ε) {f : ℝ≥0 → ℝ}
    (hω : ε < sSup (f '' Set.Icc 0 T)) : ∃ t ∈ Set.Icc (0 : ℝ≥0) T, ε < f t := by
  have hbdd : BddAbove (f '' Set.Icc 0 T) := by
    by_contra hnot
    rw [Real.sSup_of_not_bddAbove hnot] at hω
    linarith
  obtain ⟨_, ⟨t, ht, rfl⟩, hlt⟩ :=
    exists_lt_of_lt_csSup ((Set.nonempty_Icc.mpr bot_le).image f) hω
  exact ⟨t, ht, hlt⟩

/-- Combined finite-time deviation bound (Appendix A, Eq. (27) in Step 3, `sSup` form). -/
theorem coupledFCFS_sSup_finite_time_deviation_le {K : ℕ} (Q : MultiServerFCFS K)
    (ν₀ : Measure (List (Fin K))) [IsProbabilityMeasure ν₀]
    (hload_tot : Q.totalLoad < 1) {y₀ : Fin K → ℝ}
    (hy₀ : ∀ i : Fin K, y₀ i < 1 / (Q.totalLoad * Q.mu i))
    {T : ℝ≥0} (hT : 0 < T) {ε : ℝ} (hε : 0 < ε) :
    let _ := Q.neZero_K
    let δ : ℝ := claimDelta Q.mu Q.classLoad y₀
    let ε_i : ℝ := ε / (K : ℝ)
    (coupledMeasure Q ν₀).real {ω | ε < sSup ((fun t : ℝ≥0 ↦
        ∑ i : Fin K, |scaleClassCount Q (coupledFCFS Q t ω) i -
          fluidSolution (ρ := Q.classLoad i) (Q.mu_pos i).le (y₀ i) (t : ℝ)|) ''
        Set.Icc 0 T)} ≤
      (∑ i : Fin K, auxQueueDevBound Q ν₀ i (y₀ i) T δ) +
        (∑ i : Fin K, auxQueueDevBound Q ν₀ i (y₀ i) T ε_i) :=
  (measureReal_mono fun _ hω ↦ exists_of_lt_sSup_Icc hε hω).trans
    (coupledFCFS_finite_time_deviation_le Q ν₀ hload_tot hy₀ hT hε)

/-! ### Theorem 4.3: Transient Fluid Approximation -/

private lemma fluidSolution_congr {μ₁ μ₂ ρ₁ ρ₂ : ℝ} (hμ : μ₁ = μ₂) (hρ : ρ₁ = ρ₂)
    (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (y₀ t : ℝ) :
    fluidSolution (ρ := ρ₁) hμ₁ y₀ t = fluidSolution (ρ := ρ₂) hμ₂ y₀ t := by
  subst hμ; subst hρ; rfl

private lemma tendsto_inv_mMax_div_n {K : ℕ} (Q : ℕ → MultiServerFCFS K)
    (hm_sub : Tendsto (fun s ↦ ((Q s).mMax : ℝ) / ((Q s).n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun s ↦ ((Q s).n : ℝ) / ((Q s).mMax : ℝ)) atTop atTop := by
  have hpos : ∀ s : ℕ, 0 < ((Q s).mMax : ℝ) / ((Q s).n : ℝ) := fun s ↦
    div_pos (Nat.cast_pos.mpr (Q s).mMax_pos) (Nat.cast_pos.mpr (Q s).n_pos)
  have htend_gt : Tendsto (fun s ↦ ((Q s).mMax : ℝ) / ((Q s).n : ℝ)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hm_sub (Eventually.of_forall hpos)
  exact (tendsto_inv_nhdsGT_zero.comp htend_gt).congr fun s ↦ by
    simp [Function.comp_apply, inv_div]

private lemma tendsto_exp_neg_mul_atTop {f : ℕ → ℝ} (hf : Tendsto f atTop atTop)
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun s ↦ 2 * Real.exp (-(f s * c))) atTop (𝓝 0) := by
  have hexp : Tendsto (fun s ↦ Real.exp (-(f s * c))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hf.atTop_mul_const hc))
  simpa only [mul_zero] using hexp.const_mul 2

private lemma tendsto_transientDevTerm {K : ℕ} (Q : ℕ → MultiServerFCFS K)
    (ν₀ : ℕ → Measure (List (Fin K))) (μ ρ : Fin K → ℝ) (y₀ : Fin K → ℝ)
    (harr : ∀ i : Fin K, Tendsto (fun s ↦ (Q s).arrivalRate i) atTop atTop)
    (hdep : ∀ i : Fin K, Tendsto (fun s ↦ depCapRate (Q s) i) atTop atTop)
    (hρ_pos : ∀ i : Fin K, 0 < ρ i)
    (hinit : ∀ (i : Fin K) {η : ℝ}, 0 < η →
      Tendsto (fun s ↦ (ν₀ s).real {u : List (Fin K) | η < |scaleClassCount (Q s) u i - y₀ i|})
        atTop (𝓝 0))
    {T : ℝ≥0} (hT : 0 < T) (i : Fin K) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun s ↦
      (ν₀ s).real {u : List (Fin K) |
          c * Real.exp (-(μ i * (T : ℝ))) / 3 < |scaleClassCount (Q s) u i - y₀ i|} +
        2 * Real.exp (-((Q s).arrivalRate i * (T : ℝ)) *
          bennettRate (c * Real.exp (-(μ i * (T : ℝ))) / 3 / (T : ℝ))) +
        2 * Real.exp (-(depCapRate (Q s) i * (T : ℝ)) *
          bennettRate (ρ i * (c * Real.exp (-(μ i * (T : ℝ))) / 3) / (T : ℝ))))
      atTop (𝓝 0) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr hT
  have ha : 0 < c * Real.exp (-(μ i * (T : ℝ))) / 3 := by positivity
  have hb : 0 < (T : ℝ) * bennettRate (c * Real.exp (-(μ i * (T : ℝ))) / 3 / (T : ℝ)) :=
    mul_pos hT_pos (bennettRate_pos (div_pos ha hT_pos))
  have hcp : 0 < (T : ℝ) *
      bennettRate (ρ i * (c * Real.exp (-(μ i * (T : ℝ))) / 3) / (T : ℝ)) :=
    mul_pos hT_pos (bennettRate_pos (div_pos (mul_pos (hρ_pos i) ha) hT_pos))
  have h1 := hinit i ha
  have h2 : Tendsto (fun s ↦ 2 * Real.exp (-((Q s).arrivalRate i * (T : ℝ)) *
      bennettRate (c * Real.exp (-(μ i * (T : ℝ))) / 3 / (T : ℝ)))) atTop (𝓝 0) :=
    (tendsto_exp_neg_mul_atTop (harr i) hb).congr fun s ↦ by congr 2; ring
  have h3 : Tendsto (fun s ↦ 2 * Real.exp (-(depCapRate (Q s) i * (T : ℝ)) *
      bennettRate (ρ i * (c * Real.exp (-(μ i * (T : ℝ))) / 3) / (T : ℝ)))) atTop (𝓝 0) :=
    (tendsto_exp_neg_mul_atTop (hdep i) hcp).congr fun s ↦ by congr 2; ring
  simpa only [add_zero] using (h1.add h2).add h3

/-- Theorem 4.3 (`∃ t ∈ [0, T]` form): uniform finite-time convergence in
probability of the arrival-rate-scaled FCFS job counts to the fluid ODE solution. -/
theorem transient_fluid_approximation_exists {K : ℕ} (Q : ℕ → MultiServerFCFS K)
    (ν₀ : ℕ → Measure (List (Fin K))) (hν₀ : ∀ s, IsProbabilityMeasure (ν₀ s))
    (μ ρ : Fin K → ℝ) (hμ : ∀ s i, (Q s).mu i = μ i)
    (hρ : ∀ s i, (Q s).classLoad i = ρ i) (hρ_tot : ∑ i : Fin K, ρ i < 1)
    {y₀ : Fin K → ℝ}
    (hy₀_lt : ∀ i, y₀ i < 1 / ((∑ j : Fin K, ρ j) * μ i))
    (hinit : ∀ (i : Fin K) {η : ℝ}, 0 < η →
      Tendsto (fun s ↦ (ν₀ s).real {u : List (Fin K) | η < |scaleClassCount (Q s) u i - y₀ i|})
        atTop (𝓝 0))
    (hm_sub : Tendsto (fun s ↦ ((Q s).mMax : ℝ) / ((Q s).n : ℝ)) atTop (𝓝 0))
    {T : ℝ≥0} (hT : 0 < T) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun s ↦ (coupledMeasure (Q s) (ν₀ s)).real {ω | ∃ t ∈ Set.Icc (0 : ℝ≥0) T,
      ε < ∑ i : Fin K, |scaleClassCount (Q s) (coupledFCFS (Q s) t ω) i -
        fluidVecSolution (ρ := ρ) (fun i ↦ (hμ 0 i ▸ (Q 0).mu_pos i).le) y₀ (t : ℝ) i|})
      atTop (𝓝 0) := by
  let _ := (Q 0).neZero_K
  have hμ_pos : ∀ i : Fin K, 0 < μ i := fun i ↦ hμ 0 i ▸ (Q 0).mu_pos i
  have hρ_pos : ∀ i : Fin K, 0 < ρ i := fun i ↦ hρ 0 i ▸ (Q 0).classLoad_pos i
  let δ : ℝ := claimDelta μ ρ y₀
  let ε_i : ℝ := ε / (K : ℝ)
  have hδ_pos : 0 < δ := claimDelta_pos hμ_pos hρ_pos hρ_tot hy₀_lt
  have hεi_pos : 0 < ε_i := div_pos hε (Nat.cast_pos.mpr (Q 0).K_pos)
  have hinv_tendsto := tendsto_inv_mMax_div_n Q hm_sub
  have hdiv_le : ∀ s i, ((Q s).n : ℝ) / ((Q s).mMax : ℝ) ≤ ((Q s).n : ℝ) / ((Q s).m i : ℝ) :=
    fun s i ↦ div_le_div_of_nonneg_left (Nat.cast_nonneg _)
      (Nat.cast_pos.mpr ((Q s).m_pos i)) (Nat.cast_le.mpr ((Q s).m_le_mMax i))
  have harr_tendsto : ∀ i : Fin K, Tendsto (fun s ↦ (Q s).arrivalRate i) atTop atTop := fun i ↦ by
    refine tendsto_atTop_mono (fun s ↦ ?_)
      (hinv_tendsto.atTop_mul_const (mul_pos (hρ_pos i) (hμ_pos i)))
    have hrel := (Q s).arrivalRate_mul_m_eq i
    rw [hρ s i, hμ s i] at hrel
    have hm_ne : ((Q s).m i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ((Q s).m_pos i).ne'
    rw [show (Q s).arrivalRate i = ((Q s).n : ℝ) / ((Q s).m i : ℝ) * (ρ i * μ i) from by
      field_simp [hm_ne]; linarith]
    exact mul_le_mul_of_nonneg_right (hdiv_le s i) (mul_pos (hρ_pos i) (hμ_pos i)).le
  have hdep_tendsto : ∀ i : Fin K, Tendsto (fun s ↦ depCapRate (Q s) i) atTop atTop := fun i ↦ by
    refine tendsto_atTop_mono (fun s ↦ ?_) (hinv_tendsto.atTop_mul_const (hμ_pos i))
    rw [depCapRate_def, hμ s i, mul_comm (μ i)]
    exact mul_le_mul_of_nonneg_right (hdiv_le s i) (hμ_pos i).le
  let bound (s : ℕ) : ℝ :=
    (∑ i : Fin K, auxQueueDevBound (Q s) (ν₀ s) i (y₀ i) T δ) +
      (∑ i : Fin K, auxQueueDevBound (Q s) (ν₀ s) i (y₀ i) T ε_i)
  have hbound_lim : Tendsto bound atTop (𝓝 0) := by
    have hsum (c : ℝ) (hc : 0 < c) :
        Tendsto (fun s ↦ ∑ i : Fin K, auxQueueDevBound (Q s) (ν₀ s) i (y₀ i) T c)
          atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ fun i _ ↦
        (tendsto_transientDevTerm Q ν₀ μ ρ y₀ harr_tendsto hdep_tendsto hρ_pos hinit hT i hc
          ).congr fun s ↦ by simp only [auxQueueDevBound_apply, hμ s i, hρ s i]
    simpa only [bound, add_zero] using (hsum δ hδ_pos).add (hsum ε_i hεi_pos)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound_lim
    (fun _ ↦ measureReal_nonneg) fun s ↦ ?_
  let _ := hν₀ s
  have hload_s : (Q s).totalLoad < 1 := by
    rw [(Q s).totalLoad_def]; simpa only [hρ s] using hρ_tot
  have hy₀_s : ∀ i : Fin K, y₀ i < 1 / ((Q s).totalLoad * (Q s).mu i) := fun i ↦ by
    rw [(Q s).totalLoad_def]; simpa only [hρ s, hμ s] using hy₀_lt i
  have hdev := coupledFCFS_finite_time_deviation_le (Q s) (ν₀ s) hload_s hy₀_s hT hε
  have hset_eq :
      {ω : CoupledSample K | ∃ t ∈ Set.Icc (0 : ℝ≥0) T,
          ε < ∑ i : Fin K, |scaleClassCount (Q s) (coupledFCFS (Q s) t ω) i -
            fluidVecSolution (ρ := ρ) (fun i ↦ (hμ_pos i).le) y₀ (t : ℝ) i|} =
        {ω : CoupledSample K | ∃ t ∈ Set.Icc (0 : ℝ≥0) T,
          ε < ∑ i : Fin K, |scaleClassCount (Q s) (coupledFCFS (Q s) t ω) i -
            fluidSolution (ρ := (Q s).classLoad i) ((Q s).mu_pos i).le (y₀ i) (t : ℝ)|} := by
    ext ω
    refine exists_congr fun t ↦ and_congr_right fun _ ↦ iff_of_eq (congrArg (ε < ·) ?_)
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [fluidVecSolution_apply_eq, fluidSolution_congr (hμ s i).symm (hρ s i).symm]
  have hδ_eq : claimDelta (Q s).mu (Q s).classLoad y₀ = δ := by
    have hμ_fun : (Q s).mu = μ := funext (hμ s)
    have hρ_fun : (Q s).classLoad = ρ := funext (hρ s)
    simp only [δ, claimDelta_def, claimAlpha_def, hμ_fun, hρ_fun]
  rw [hset_eq]
  exact hdev.trans_eq (by simp only [bound, ε_i, hδ_eq])

/-- **Theorem 4.3 (Eq. (8))**: uniform supremum convergence in
probability on `[0, T]` of `scaleClassCount (Q s) (coupledFCFS (Q s) t ω)` to `fluidVecSolution`.
-/
theorem transient_fluid_approximation {K : ℕ} (Q : ℕ → MultiServerFCFS K)
    (ν₀ : ℕ → Measure (List (Fin K))) (hν₀ : ∀ s, IsProbabilityMeasure (ν₀ s))
    (μ ρ : Fin K → ℝ) (hμ : ∀ s i, (Q s).mu i = μ i)
    (hρ : ∀ s i, (Q s).classLoad i = ρ i) (hρ_tot : ∑ i : Fin K, ρ i < 1)
    {y₀ : Fin K → ℝ}
    (hy₀_lt : ∀ i, y₀ i < 1 / ((∑ j : Fin K, ρ j) * μ i))
    (hinit : ∀ (i : Fin K) {η : ℝ}, 0 < η →
      Tendsto (fun s ↦ (ν₀ s).real {u : List (Fin K) | η < |scaleClassCount (Q s) u i - y₀ i|})
        atTop (𝓝 0))
    (hm_sub : Tendsto (fun s ↦ ((Q s).mMax : ℝ) / ((Q s).n : ℝ)) atTop (𝓝 0))
    {T : ℝ≥0} (hT : 0 < T) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun s ↦ (coupledMeasure (Q s) (ν₀ s)).real {ω | ε < sSup ((fun t : ℝ≥0 ↦
      ∑ i : Fin K, |scaleClassCount (Q s) (coupledFCFS (Q s) t ω) i -
        fluidVecSolution (ρ := ρ) (fun i ↦ (hμ 0 i ▸ (Q 0).mu_pos i).le) y₀ (t : ℝ) i|) ''
      Set.Icc 0 T)}) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (transient_fluid_approximation_exists Q ν₀ hν₀ μ ρ hμ hρ hρ_tot
      hy₀_lt hinit hm_sub hT hε)
    (fun _ ↦ measureReal_nonneg) fun _ ↦ measureReal_mono fun _ hω ↦
      exists_of_lt_sSup_Icc hε hω

/-! ### Remark 1: Pointwise Weak Convergence, Iterated Limit, Ergodicity, and Conjecture -/

/-- Pointwise convergence in probability of `scaleClassCount (Q s) (coupledFCFS (Q s) t ω)` to
`fluidVecSolution` at any fixed time `t : ℝ≥0`. -/
theorem transient_pointwise_in_probability {K : ℕ} (Q : ℕ → MultiServerFCFS K)
    (ν₀ : ℕ → Measure (List (Fin K))) (hν₀ : ∀ s, IsProbabilityMeasure (ν₀ s))
    (μ ρ : Fin K → ℝ) (hμ : ∀ s i, (Q s).mu i = μ i)
    (hρ : ∀ s i, (Q s).classLoad i = ρ i) (hρ_tot : ∑ i : Fin K, ρ i < 1)
    {y₀ : Fin K → ℝ}
    (hy₀_lt : ∀ i, y₀ i < 1 / ((∑ j : Fin K, ρ j) * μ i))
    (hinit : ∀ (i : Fin K) {η : ℝ}, 0 < η →
      Tendsto (fun s ↦ (ν₀ s).real {u : List (Fin K) | η < |scaleClassCount (Q s) u i - y₀ i|})
        atTop (𝓝 0))
    (hm_sub : Tendsto (fun s ↦ ((Q s).mMax : ℝ) / ((Q s).n : ℝ)) atTop (𝓝 0))
    (t : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun s ↦ (coupledMeasure (Q s) (ν₀ s)).real {ω | ε <
      dist (scaleClassCount (Q s) (coupledFCFS (Q s) t ω))
        (fluidVecSolution (ρ := ρ) (fun i ↦ (hμ 0 i ▸ (Q 0).mu_pos i).le) y₀ (t : ℝ))})
      atTop (𝓝 0) := by
  let T : ℝ≥0 := max t 1
  have hT : 0 < T := lt_of_lt_of_le one_pos (le_max_right t 1)
  have h_ex := transient_fluid_approximation_exists Q ν₀ hν₀ μ ρ hμ hρ hρ_tot
    hy₀_lt hinit hm_sub hT hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_ex
    (fun _ ↦ measureReal_nonneg) fun s ↦ measureReal_mono fun ω hω ↦ ?_
  refine ⟨t, ⟨bot_le, le_max_left t 1⟩, ?_⟩
  change ε < dist _ _ at hω
  let err : Fin K → ℝ := fun i ↦ scaleClassCount (Q s) (coupledFCFS (Q s) t ω) i -
    fluidVecSolution (ρ := ρ) (fun i ↦ (hμ 0 i ▸ (Q 0).mu_pos i).le) y₀ (t : ℝ) i
  refine hω.trans_le ((dist_pi_le_iff (Finset.sum_nonneg fun i _ ↦ abs_nonneg (err i))).mpr
    fun i ↦ ?_)
  rw [Real.dist_eq]
  exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (err j)) (Finset.mem_univ i)

/-- Pointwise convergence of expectations of bounded continuous observables `f : (Fin K → ℝ) →ᵇ ℝ`
at any fixed time `t : ℝ≥0`. -/
theorem transient_pointwise_tendsto_integral {K : ℕ} (Q : ℕ → MultiServerFCFS K)
    (ν₀ : ℕ → Measure (List (Fin K))) (hν₀ : ∀ s, IsProbabilityMeasure (ν₀ s))
    (μ ρ : Fin K → ℝ) (hμ : ∀ s i, (Q s).mu i = μ i)
    (hρ : ∀ s i, (Q s).classLoad i = ρ i) (hρ_tot : ∑ i : Fin K, ρ i < 1)
    {y₀ : Fin K → ℝ}
    (hy₀_lt : ∀ i, y₀ i < 1 / ((∑ j : Fin K, ρ j) * μ i))
    (hinit : ∀ (i : Fin K) {η : ℝ}, 0 < η →
      Tendsto (fun s ↦ (ν₀ s).real {u : List (Fin K) | η < |scaleClassCount (Q s) u i - y₀ i|})
        atTop (𝓝 0))
    (hm_sub : Tendsto (fun s ↦ ((Q s).mMax : ℝ) / ((Q s).n : ℝ)) atTop (𝓝 0))
    (t : ℝ≥0) (f : (Fin K → ℝ) →ᵇ ℝ) :
    Tendsto (fun s ↦ ∫ ω, f (scaleClassCount (Q s) (coupledFCFS (Q s) t ω))
        ∂coupledMeasure (Q s) (ν₀ s))
      atTop (𝓝 (f (fluidVecSolution
        (ρ := ρ) (fun i ↦ (hμ 0 i ▸ (Q 0).mu_pos i).le) y₀ (t : ℝ)))) := by
  let y_t : Fin K → ℝ :=
    fluidVecSolution (ρ := ρ) (fun i ↦ (hμ 0 i ▸ (Q 0).mu_pos i).le) y₀ (t : ℝ)
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨η, hη, hcont⟩ := Metric.continuousAt_iff.mp (f.continuous.continuousAt (x := y_t))
    (δ / 2) (by positivity)
  have hprob_lim := transient_pointwise_in_probability Q ν₀ hν₀ μ ρ hμ hρ hρ_tot
    hy₀_lt hinit hm_sub t (ε := η / 2) (by positivity)
  have hprob_ev : ∀ᶠ s in atTop,
      (2 * ‖f‖ + 1) * (coupledMeasure (Q s) (ν₀ s)).real
        {ω | η / 2 < dist (scaleClassCount (Q s) (coupledFCFS (Q s) t ω)) y_t} < δ / 2 := by
    have hmul : Tendsto (fun s ↦ (2 * ‖f‖ + 1) * (coupledMeasure (Q s) (ν₀ s)).real
        {ω | η / 2 < dist (scaleClassCount (Q s) (coupledFCFS (Q s) t ω)) y_t})
        atTop (𝓝 0) := by
      simpa only [mul_zero] using hprob_lim.const_mul (2 * ‖f‖ + 1)
    exact (tendsto_order.mp hmul).2 (δ / 2) (by positivity)
  obtain ⟨S, hS⟩ := eventually_atTop.mp hprob_ev
  refine ⟨S, fun s hs ↦ ?_⟩
  let _ := hν₀ s
  let P_s := coupledMeasure (Q s) (ν₀ s)
  let X_s : CoupledSample K → (Fin K → ℝ) := fun ω ↦ scaleClassCount (Q s) (coupledFCFS (Q s) t ω)
  have hm_X : Measurable X_s :=
    (measurable_scaleClassCount (Q s)).comp (measurable_coupledFCFS (Q s) t)
  let A : Set (CoupledSample K) := {ω | η / 2 < dist (X_s ω) y_t}
  have hA : MeasurableSet A :=
    ((continuous_id.dist continuous_const).measurable.comp hm_X) measurableSet_Ioi
  have hdiff_bdd : ∀ ω, |f (X_s ω) - f y_t| ≤ 2 * ‖f‖ := fun ω ↦
    (abs_sub _ _).trans ((add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _)).trans_eq
      (by ring))
  have hint_f : Integrable (fun ω ↦ f (X_s ω)) P_s :=
    Integrable.of_bound (f.continuous.measurable.comp hm_X).aestronglyMeasurable ‖f‖
      (ae_of_all _ fun ω ↦ f.norm_coe_le_norm _)
  have hint_abs : Integrable (fun ω ↦ |f (X_s ω) - f y_t|) P_s :=
    ((hint_f.sub (integrable_const (f y_t))).abs)
  have hsub_eq : (∫ ω, f (X_s ω) ∂P_s) - f y_t = ∫ ω, (f (X_s ω) - f y_t) ∂P_s := by
    rw [integral_sub hint_f (integrable_const (f y_t)), integral_const, probReal_univ,
      smul_eq_mul, one_mul]
  have habs_le : |(∫ ω, f (X_s ω) ∂P_s) - f y_t| ≤ ∫ ω, |f (X_s ω) - f y_t| ∂P_s := by
    rw [hsub_eq]
    have hn := norm_integral_le_integral_norm (fun ω ↦ f (X_s ω) - f y_t) (μ := P_s)
    simpa only [Real.norm_eq_abs] using hn
  have hsplit : (∫ ω, |f (X_s ω) - f y_t| ∂P_s) =
      (∫ ω in A, |f (X_s ω) - f y_t| ∂P_s) + ∫ ω in Aᶜ, |f (X_s ω) - f y_t| ∂P_s :=
    (integral_add_compl hA hint_abs).symm
  have hA_int : (∫ ω in A, |f (X_s ω) - f y_t| ∂P_s) ≤ (2 * ‖f‖ + 1) * P_s.real A := by
    have hle := setIntegral_mono_on hint_abs.integrableOn
      (integrableOn_const (C := 2 * ‖f‖ + 1)) hA fun ω _ ↦ (hdiff_bdd ω).trans (by linarith)
    simpa only [setIntegral_const, smul_eq_mul, mul_comm (P_s.real A)] using hle
  have hAc_int : (∫ ω in Aᶜ, |f (X_s ω) - f y_t| ∂P_s) ≤ δ / 2 := by
    have hle := setIntegral_mono_on hint_abs.integrableOn
      (integrableOn_const (C := δ / 2)) hA.compl fun ω hω ↦ by
        have hd : dist (X_s ω) y_t ≤ η / 2 := not_lt.mp hω
        have hlt := hcont (hd.trans_lt (half_lt_self hη))
        rw [Real.dist_eq] at hlt
        exact hlt.le
    rw [setIntegral_const, smul_eq_mul, mul_comm] at hle
    exact hle.trans (mul_le_of_le_one_right (by positivity) measureReal_le_one)
  have hS_lt := hS s hs
  rw [Real.dist_eq]
  linarith

/-- Pointwise weak convergence in `ProbabilityMeasure (Fin K → ℝ)` at any fixed `t : ℝ≥0`. -/
theorem transient_pointwise_weak {K : ℕ} (Q : ℕ → MultiServerFCFS K)
    (ν₀ : ℕ → Measure (List (Fin K))) (hν₀ : ∀ s, IsProbabilityMeasure (ν₀ s))
    (μ ρ : Fin K → ℝ) (hμ : ∀ s i, (Q s).mu i = μ i)
    (hρ : ∀ s i, (Q s).classLoad i = ρ i) (hρ_tot : ∑ i : Fin K, ρ i < 1)
    {y₀ : Fin K → ℝ}
    (hy₀_lt : ∀ i, y₀ i < 1 / ((∑ j : Fin K, ρ j) * μ i))
    (hinit : ∀ (i : Fin K) {η : ℝ}, 0 < η →
      Tendsto (fun s ↦ (ν₀ s).real {u : List (Fin K) | η < |scaleClassCount (Q s) u i - y₀ i|})
        atTop (𝓝 0))
    (hm_sub : Tendsto (fun s ↦ ((Q s).mMax : ℝ) / ((Q s).n : ℝ)) atTop (𝓝 0))
    (t : ℝ≥0) :
    Tendsto (fun s ↦ let _ := hν₀ s; scaledFCFSLaw (Q s) (ν₀ s) t) atTop
      (𝓝 (Measure.dirac (fluidVecSolution (ρ := ρ)
        (fun i ↦ (hμ 0 i ▸ (Q 0).mu_pos i).le) y₀ (t : ℝ))).toProbabilityMeasure) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hlim := transient_pointwise_tendsto_integral Q ν₀ hν₀ μ ρ hμ hρ hρ_tot
    hy₀_lt hinit hm_sub t f
  simp only [Measure.coe_toProbabilityMeasure, integral_dirac]
  refine hlim.congr fun s ↦ ?_
  let _ := hν₀ s
  have hm_X : Measurable (fun ω ↦ scaleClassCount (Q s) (coupledFCFS (Q s) t ω)) :=
    (measurable_scaleClassCount (Q s)).comp (measurable_coupledFCFS (Q s) t)
  rw [scaledFCFSLaw_def, Measure.coe_toProbabilityMeasure,
    integral_map hm_X.aemeasurable f.continuous.aestronglyMeasurable]

/-- **Remark 1 (Eq. (20))**: iterated weak limit
`lim_{t → ∞} lim_{n → ∞} X^(n)(t) / λ^(n) = (1 / μ_i)_i`. -/
theorem transient_iterated_limit {K : ℕ} (Q : ℕ → MultiServerFCFS K)
    (ν₀ : ℕ → Measure (List (Fin K))) (hν₀ : ∀ s, IsProbabilityMeasure (ν₀ s))
    (μ ρ : Fin K → ℝ) (hμ : ∀ s i, (Q s).mu i = μ i)
    (hρ : ∀ s i, (Q s).classLoad i = ρ i) (hρ_tot : ∑ i : Fin K, ρ i < 1)
    {y₀ : Fin K → ℝ}
    (hy₀_lt : ∀ i, y₀ i < 1 / ((∑ j : Fin K, ρ j) * μ i))
    (hinit : ∀ (i : Fin K) {η : ℝ}, 0 < η →
      Tendsto (fun s ↦ (ν₀ s).real {u : List (Fin K) | η < |scaleClassCount (Q s) u i - y₀ i|})
        atTop (𝓝 0))
    (hm_sub : Tendsto (fun s ↦ ((Q s).mMax : ℝ) / ((Q s).n : ℝ)) atTop (𝓝 0)) :
    (∀ t : ℝ≥0, Tendsto (fun s ↦ let _ := hν₀ s; scaledFCFSLaw (Q s) (ν₀ s) t) atTop
      (𝓝 (Measure.dirac (fluidVecSolution (ρ := ρ)
        (fun i ↦ (hμ 0 i ▸ (Q 0).mu_pos i).le) y₀ (t : ℝ))).toProbabilityMeasure)) ∧
    Tendsto (fun t : ℝ≥0 ↦ (Measure.dirac (fluidVecSolution (ρ := ρ)
        (fun i ↦ (hμ 0 i ▸ (Q 0).mu_pos i).le) y₀ (t : ℝ))).toProbabilityMeasure)
      atTop (𝓝 (Measure.dirac (fun i ↦ 1 / μ i)).toProbabilityMeasure) := by
  refine ⟨fun t ↦ transient_pointwise_weak Q ν₀ hν₀ μ ρ hμ hρ hρ_tot hy₀_lt
    hinit hm_sub t, ?_⟩
  let _ := (Q 0).neZero_K
  have hμ_pos : ∀ i : Fin K, 0 < μ i := fun i ↦ hμ 0 i ▸ (Q 0).mu_pos i
  have hρ_pos : ∀ i : Fin K, 0 < ρ i := fun i ↦ hρ 0 i ▸ (Q 0).classLoad_pos i
  have hρ1 : ∀ i : Fin K, ρ i ≤ 1 := fun i ↦
    ((Finset.single_le_sum (fun j _ ↦ (hρ_pos j).le) (Finset.mem_univ i)).trans_lt hρ_tot).le
  have hy₀_le : ∀ i : Fin K, y₀ i ≤ 1 / (μ i * ρ i) := fun i ↦ by
    have hρi_le : ρ i ≤ ∑ j : Fin K, ρ j :=
      Finset.single_le_sum (fun j _ ↦ (hρ_pos j).le) (Finset.mem_univ i)
    have hden : μ i * ρ i ≤ (∑ j : Fin K, ρ j) * μ i := by
      rw [mul_comm (μ i) (ρ i)]
      exact mul_le_mul_of_nonneg_right hρi_le (hμ_pos i).le
    exact (hy₀_lt i).le.trans (one_div_le_one_div_of_le (mul_pos (hμ_pos i) (hρ_pos i)) hden)
  have hfluid_lim : Tendsto (fun t : ℝ≥0 ↦ fluidVecSolution (ρ := ρ)
      (fun i ↦ (hμ_pos i).le) y₀ (t : ℝ)) atTop (𝓝 fun i ↦ 1 / μ i) :=
    (tendsto_fluidVecSolution_atTop hμ_pos hρ_pos hρ1 hy₀_le).comp
      (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  simp only [Measure.coe_toProbabilityMeasure, integral_dirac]
  exact (f.continuous.tendsto _).comp hfluid_lim

private lemma etvDist_map_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {f : α → β} (hf : Measurable f) :
    etvDist (μ.map f) (ν.map f) ≤ etvDist μ ν := by
  rw [etvDist_eq_iSup_sub_add_iSup_sub, etvDist_eq_iSup_sub_add_iSup_sub]
  refine add_le_add (iSup₂_le fun B hB ↦ ?_) (iSup₂_le fun B hB ↦ ?_)
  · rw [Measure.map_apply hf hB, Measure.map_apply hf hB]
    exact le_iSup₂ (f := fun (A : Set α) (_ : MeasurableSet A) ↦ μ A - ν A) (f ⁻¹' B) (hf hB)
  · rw [Measure.map_apply hf hB, Measure.map_apply hf hB]
    exact le_iSup₂ (f := fun (A : Set α) (_ : MeasurableSet A) ↦ ν A - μ A) (f ⁻¹' B) (hf hB)

private lemma tvDist_map_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {f : α → β} (hf : Measurable f) :
    tvDist (μ.map f) (ν.map f) ≤ tvDist μ ν :=
  ENNReal.toReal_mono (etvDist_ne_top _ _) (etvDist_map_le hf)

private lemma abs_integral_sub_le_mul_tvDist {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (μ ν : Measure S) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {g : S → ℝ} {M : ℝ} (hgM : ∀ u, |g u| ≤ M) :
    |∫ u, g u ∂μ - ∫ u, g u ∂ν| ≤ M * tvDist μ ν := by
  have hint_g (η : Measure S) [IsFiniteMeasure η] : Integrable g η :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable M
      (ae_of_all _ fun u ↦ by simpa only [Real.norm_eq_abs] using hgM u)
  rw [integral_countable (hint_g μ), integral_countable (hint_g ν)]
  simp only [smul_eq_mul]
  have hsum_int (η : Measure S) [IsFiniteMeasure η] : Summable fun u ↦ η.real {u} * g u := by
    have h := hint_g η
    rw [← Measure.sum_smul_dirac η] at h
    exact Summable.of_abs ((h.summable_of_dirac).congr fun u ↦ by
      rw [Measure.real_def, Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg])
  have hsum_prod : Summable fun u ↦ M * |μ.real {u} - ν.real {u}| :=
    summable_abs_measureReal_singleton_sub.mul_left M
  have hsum_diff_norm : Summable fun u ↦ ‖(μ.real {u} - ν.real {u}) * g u‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun u ↦ ?_) hsum_prod
    rw [Real.norm_eq_abs, abs_mul, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hgM u) (abs_nonneg _)
  have hsum_diff_abs : Summable fun u ↦ |(μ.real {u} - ν.real {u}) * g u| :=
    hsum_diff_norm.congr fun u ↦ Real.norm_eq_abs _
  have hnorm_le : |∑' u, (μ.real {u} - ν.real {u}) * g u| ≤
      ∑' u, |(μ.real {u} - ν.real {u}) * g u| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_diff_norm
  calc
    |∑' u, μ.real {u} * g u - ∑' u, ν.real {u} * g u|
        = |∑' u, (μ.real {u} - ν.real {u}) * g u| := by
          rw [← (hsum_int μ).tsum_sub (hsum_int ν)]
          congr 1; exact tsum_congr fun u ↦ by ring
    _ ≤ ∑' u, M * |μ.real {u} - ν.real {u}| :=
        hnorm_le.trans (hsum_diff_abs.tsum_le_tsum (fun u ↦ by
          rw [abs_mul, mul_comm M]
          exact mul_le_mul_of_nonneg_left (hgM u) (abs_nonneg _)) hsum_prod)
    _ = M * tvDist μ ν := by rw [tsum_mul_left, tvDist_eq_tsum_abs_singleton]

/-- **Remark 1 (fixed-`n` ergodicity)**: for any system `Q`, any invariant probability measure `π`
of `unifKernel (qRate Q) Q.unifRate`, and any initial distribution `ν₀`, the scaled FCFS law
converges to `π ∘ (scaleClassCount Q)⁻¹` both in total variation and weakly in
`ProbabilityMeasure (Fin K → ℝ)`. -/
theorem fixed_n_tendsto_tvDist_stationary {K : ℕ} (Q : MultiServerFCFS K)
    {π : Measure (List (Fin K))} [IsProbabilityMeasure π]
    (hπ : (unifKernel (qRate Q) Q.unifRate).Invariant π)
    (ν₀ : Measure (List (Fin K))) [IsProbabilityMeasure ν₀] :
    Tendsto (fun t : ℝ≥0 ↦ tvDist ((coupledMeasure Q ν₀).map
      (fun ω ↦ scaleClassCount Q (coupledFCFS Q t ω))) (π.map (scaleClassCount Q)))
      atTop (𝓝 0) ∧
    Tendsto (fun t : ℝ≥0 ↦ scaledFCFSLaw Q ν₀ t) atTop
      (𝓝 (π.map (scaleClassCount Q)).toProbabilityMeasure) := by
  have hq := isUniformizableRate_qRate Q
  let _ := isIrreducible_unifKernel_qRate Q
  have hexit : ∃ x : List (Fin K), exitRate (qRate Q) x < Q.unifRate :=
    ⟨[], by rw [exitRate_qRate_nil]; exact Q.lam_lt_unifRate⟩
  have htv_unscaled : Tendsto (fun t : ℝ≥0 ↦
      tvDist ((coupledMeasure Q ν₀).map (coupledFCFS Q t)) π) atTop (𝓝 0) := by
    have hctmc := (tendsto_tvDist_ctmcSemigroup_of_invariant_of_exitRate_lt hq hexit hπ ν₀).comp
      (NNReal.tendsto_coe_atTop.mpr tendsto_id)
    refine hctmc.congr fun t ↦ ?_
    simp only [Function.comp_apply, id_eq, map_coupledFCFS_eq_ctmcKernel]
  have htv_scaled : Tendsto (fun t : ℝ≥0 ↦ tvDist ((coupledMeasure Q ν₀).map
      (fun ω ↦ scaleClassCount Q (coupledFCFS Q t ω))) (π.map (scaleClassCount Q)))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htv_unscaled
      (fun _ ↦ tvDist_nonneg) fun t ↦ ?_
    have hmap : (coupledMeasure Q ν₀).map (fun ω ↦ scaleClassCount Q (coupledFCFS Q t ω)) =
        ((coupledMeasure Q ν₀).map (coupledFCFS Q t)).map (scaleClassCount Q) :=
      (Measure.map_map (measurable_scaleClassCount Q) (measurable_coupledFCFS Q t)).symm
    rw [hmap]
    exact tvDist_map_le (measurable_scaleClassCount Q)
  refine ⟨htv_scaled, ?_⟩
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have h_eq : ∀ t : ℝ≥0,
      ∫ x, f x ∂(scaledFCFSLaw Q ν₀ t : Measure (Fin K → ℝ)) =
        ∫ u, f (scaleClassCount Q u) ∂((coupledMeasure Q ν₀).map (coupledFCFS Q t)) := by
    intro t
    have hm_X : Measurable (fun ω ↦ scaleClassCount Q (coupledFCFS Q t ω)) :=
      (measurable_scaleClassCount Q).comp (measurable_coupledFCFS Q t)
    rw [scaledFCFSLaw_def, Measure.coe_toProbabilityMeasure,
      integral_map hm_X.aemeasurable f.continuous.aestronglyMeasurable]
    symm
    exact integral_map (measurable_coupledFCFS Q t).aemeasurable
      (f.continuous.measurable.comp (measurable_scaleClassCount Q)).aestronglyMeasurable
  have h_lim_eq :
      ∫ x, f x ∂((π.map (scaleClassCount Q)).toProbabilityMeasure : Measure (Fin K → ℝ)) =
        ∫ u, f (scaleClassCount Q u) ∂π := by
    rw [Measure.coe_toProbabilityMeasure,
      integral_map (measurable_scaleClassCount Q).aemeasurable f.continuous.aestronglyMeasurable]
  simp_rw [h_eq, h_lim_eq]
  have hdiff_lim : Tendsto (fun t : ℝ≥0 ↦
      |∫ u, f (scaleClassCount Q u) ∂((coupledMeasure Q ν₀).map (coupledFCFS Q t)) -
        ∫ u, f (scaleClassCount Q u) ∂π|) atTop (𝓝 0) := by
    have hmaj : Tendsto (fun t : ℝ≥0 ↦
        ‖f‖ * tvDist ((coupledMeasure Q ν₀).map (coupledFCFS Q t)) π) atTop (𝓝 0) := by
      simpa only [mul_zero] using htv_unscaled.const_mul ‖f‖
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmaj
      (fun _ ↦ abs_nonneg _) fun t ↦ ?_
    exact abs_integral_sub_le_mul_tvDist _ π fun u ↦ f.norm_coe_le_norm _
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hdiff_lim)

/-- **Remark 1 open conjecture (Eq. (21))**: interchange of `t → ∞` and
`n → ∞`, asserting that the stationary distribution of the scaled queue-length vector converges
weakly to the fluid equilibrium point `(1 / μ_i)_i`. Formalized strictly as an explicit `Prop`
definition (never an axiom). -/
def StationaryFluidLimitConjecture : Prop :=
  ∀ {K : ℕ} (Q : ℕ → MultiServerFCFS K) (μ ρ : Fin K → ℝ),
    (∀ s i, (Q s).mu i = μ i) →
    (∀ s i, (Q s).classLoad i = ρ i) →
    ∑ i : Fin K, ρ i < 1 →
    Tendsto (fun s ↦ ((Q s).mMax : ℝ) / ((Q s).n : ℝ)) atTop (𝓝 0) →
    ∀ (π : ℕ → ProbabilityMeasure (List (Fin K))),
      (∀ᶠ s in atTop, (unifKernel (qRate (Q s)) (Q s).unifRate).Invariant (π s : Measure _)) →
      Tendsto (fun s ↦
        ((π s : Measure (List (Fin K))).map (scaleClassCount (Q s))).toProbabilityMeasure)
        atTop (𝓝 (Measure.dirac (fun i ↦ 1 / μ i)).toProbabilityMeasure)

/-- Definitional unfolding of `StationaryFluidLimitConjecture`. -/
theorem StationaryFluidLimitConjecture_def :
    StationaryFluidLimitConjecture =
      (∀ {K : ℕ} (Q : ℕ → MultiServerFCFS K) (μ ρ : Fin K → ℝ),
        (∀ s i, (Q s).mu i = μ i) →
        (∀ s i, (Q s).classLoad i = ρ i) →
        ∑ i : Fin K, ρ i < 1 →
        Tendsto (fun s ↦ ((Q s).mMax : ℝ) / ((Q s).n : ℝ)) atTop (𝓝 0) →
        ∀ (π : ℕ → ProbabilityMeasure (List (Fin K))),
          (∀ᶠ s in atTop,
            (unifKernel (qRate (Q s)) (Q s).unifRate).Invariant (π s : Measure _)) →
          Tendsto (fun s ↦
            ((π s : Measure (List (Fin K))).map (scaleClassCount (Q s))).toProbabilityMeasure)
            atTop (𝓝 (Measure.dirac (fun i ↦ 1 / μ i)).toProbabilityMeasure)) := by
  rfl

/-- Characterization of `StationaryFluidLimitConjecture` in terms of bounded continuous
observables along eventually invariant probability measure sequences `π s`. -/
theorem stationaryFluidLimitConjecture_iff :
    StationaryFluidLimitConjecture ↔
      ∀ {K : ℕ} (Q : ℕ → MultiServerFCFS K) (μ ρ : Fin K → ℝ),
        (∀ s i, (Q s).mu i = μ i) →
        (∀ s i, (Q s).classLoad i = ρ i) →
        ∑ i : Fin K, ρ i < 1 →
        Tendsto (fun s ↦ ((Q s).mMax : ℝ) / ((Q s).n : ℝ)) atTop (𝓝 0) →
        ∀ (π : ℕ → Measure (List (Fin K))),
          (∀ᶠ s in atTop, IsProbabilityMeasure (π s) ∧
            (unifKernel (qRate (Q s)) (Q s).unifRate).Invariant (π s)) →
          ∀ f : (Fin K → ℝ) →ᵇ ℝ,
            Tendsto (fun s ↦ ∫ u, f (scaleClassCount (Q s) u) ∂(π s))
              atTop (𝓝 (f (fun i ↦ 1 / μ i))) := by
  constructor
  · intro hconj K Q μ ρ hμ hρ hρ_tot hm_sub π hπ f
    classical
    let π' : ℕ → ProbabilityMeasure (List (Fin K)) := fun s ↦
      if h : IsProbabilityMeasure (π s) then
        @Measure.toProbabilityMeasure _ _ (π s) h
      else
        (Measure.dirac []).toProbabilityMeasure
    have hπ'_coe : ∀ s, IsProbabilityMeasure (π s) →
        (π' s : Measure (List (Fin K))) = π s := fun s hs_prob ↦ by
      dsimp only [π']
      rw [dite_eq_left hs_prob, Measure.coe_toProbabilityMeasure]
    have hinv' : ∀ᶠ s in atTop,
        (unifKernel (qRate (Q s)) (Q s).unifRate).Invariant (π' s : Measure _) := by
      filter_upwards [hπ] with s ⟨hs_prob, hs_inv⟩
      rwa [hπ'_coe s hs_prob]
    have hweak := hconj Q μ ρ hμ hρ hρ_tot hm_sub π' hinv'
    have hlim := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak) f
    simp only [Measure.coe_toProbabilityMeasure, integral_dirac] at hlim
    refine hlim.congr' ?_
    filter_upwards [hπ] with s ⟨hs_prob, _⟩
    rw [hπ'_coe s hs_prob, integral_map (measurable_scaleClassCount (Q s)).aemeasurable
      f.continuous.aestronglyMeasurable]
  · intro hobs K Q μ ρ hμ hρ hρ_tot hm_sub π hinv
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    have hπ : ∀ᶠ s in atTop, IsProbabilityMeasure (π s : Measure (List (Fin K))) ∧
        (unifKernel (qRate (Q s)) (Q s).unifRate).Invariant (π s : Measure _) := by
      filter_upwards [hinv] with s hs_inv
      exact ⟨inferInstance, hs_inv⟩
    have hlim := hobs Q μ ρ hμ hρ hρ_tot hm_sub (fun s ↦ (π s : Measure _)) hπ f
    simp only [Measure.coe_toProbabilityMeasure, integral_dirac]
    refine hlim.congr fun s ↦ ?_
    rw [integral_map (measurable_scaleClassCount (Q s)).aemeasurable
      f.continuous.aestronglyMeasurable]

/-! ### Joint Three-Class Non-Vacuity Witness -/

private lemma nat_add_eight_le_two_pow_half (s : ℕ) : s + 8 ≤ 2 ^ ((s + 8) / 2) := by
  have hk : ∀ j : ℕ, 2 * j + 9 ≤ 2 ^ (j + 4) := fun j ↦ by
    induction j with
    | zero => norm_num
    | succ j ih => rw [Nat.pow_succ]; omega
  rcases Nat.even_or_odd s with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have : (j + j + 8) / 2 = j + 4 := by omega
    rw [this]; have := hk j; omega
  · have : (2 * j + 1 + 8) / 2 = j + 4 := by omega
    rw [this]; exact hk j

private lemma threeClass_mMax_eq (s : ℕ) :
    (![3, s + 8, 2 ^ ((s + 8) / 2)] : Fin 3 → ℕ) 0 ≤ 2 ^ ((s + 8) / 2) ∧
      (![3, s + 8, 2 ^ ((s + 8) / 2)] : Fin 3 → ℕ) 1 ≤ 2 ^ ((s + 8) / 2) ∧
      (![3, s + 8, 2 ^ ((s + 8) / 2)] : Fin 3 → ℕ) 2 ≤ 2 ^ ((s + 8) / 2) := by
  have h1 : 3 ≤ s + 8 := by omega
  have h2 := nat_add_eight_le_two_pow_half s
  exact ⟨h1.trans h2, h2, le_rfl⟩

private lemma count_replicate_append_three (a b c : ℕ) (i : Fin 3) :
    (List.replicate a (0 : Fin 3) ++ List.replicate b (1 : Fin 3) ++
        List.replicate c (2 : Fin 3)).count i =
      ![a, b, c] i := by
  fin_cases i <;> simp [List.count_append, List.count_replicate]

/-- **Joint Non-Vacuity Witness**: concrete three-class scaling family
`n s = 2 ^ (s + 8)`, `m s = ![3, s + 8, 2 ^ ((s + 8) / 2)]`, `μ = ![1/4, 1/2, 1]`,
`ρ = ![1/5, 1/4, 3/10]`, `y₀ = ![2, 5/2, 1/2]` satisfying every hypothesis and conclusion of
`transient_fluid_approximation`, `transient_iterated_limit` (with equilibrium `![4, 2, 1]`),
and `fixed_n_tendsto_tvDist_stationary` at every `s : ℕ`. -/
theorem transientAnalysis_threeClass_witness :
    let n : ℕ → ℕ := fun s ↦ 2 ^ (s + 8)
    let m : ℕ → Fin 3 → ℕ := fun s ↦ ![3, s + 8, 2 ^ ((s + 8) / 2)]
    let μ : Fin 3 → ℝ := ![1 / 4, 1 / 2, 1]
    let ρ : Fin 3 → ℝ := ![1 / 5, 1 / 4, 3 / 10]
    let y₀ : Fin 3 → ℝ := ![2, 5 / 2, 1 / 2]
    let w : ℕ → Fin 3 → ℝ := fun s i ↦ (n s : ℝ) * ρ i * μ i / (m s i : ℝ)
    let Q : ℕ → MultiServerFCFS 3 := fun s ↦
      have hw : ∀ i : Fin 3, 0 < w s i := fun i ↦ by
        have hρi : 0 < ρ i := by dsimp only [ρ]; fin_cases i <;> norm_num
        have hμi : 0 < μ i := by dsimp only [μ]; fin_cases i <;> norm_num
        have hmi : 0 < (m s i : ℝ) := by
          dsimp only [m]
          fin_cases i
          · norm_num
          · change 0 < ((s + 8 : ℕ) : ℝ); positivity
          · change 0 < ((2 ^ ((s + 8) / 2) : ℕ) : ℝ); positivity
        exact div_pos
          (mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.pow_pos (by norm_num))) hρi) hμi) hmi
      { n := n s
        m := m s
        lam := ∑ i : Fin 3, w s i
        p := fun i ↦ w s i / ∑ j : Fin 3, w s j
        mu := μ
        K_pos := by norm_num
        n_pos := Nat.pow_pos (by norm_num)
        m_pos := fun i ↦ by
          dsimp only [m]
          fin_cases i
          · norm_num
          · change 0 < s + 8; omega
          · change 0 < 2 ^ ((s + 8) / 2); exact Nat.pow_pos (by norm_num)
        m_le := fun i ↦ by
          fin_cases i
          · change 3 ≤ 2 ^ (s + 8)
            have h := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : 8 ≤ s + 8)
            exact (by norm_num : 3 ≤ 2 ^ 8).trans h
          · change s + 8 ≤ 2 ^ (s + 8)
            exact Nat.lt_two_pow_self.le
          · change 2 ^ ((s + 8) / 2) ≤ 2 ^ (s + 8)
            exact Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega)
        lam_pos := Finset.sum_pos (fun i _ ↦ hw i) Finset.univ_nonempty
        p_pos := fun i ↦ div_pos (hw i)
          (Finset.sum_pos (fun j _ ↦ hw j) Finset.univ_nonempty)
        p_sum := by
          rw [← Finset.sum_div]
          exact div_self (Finset.sum_pos (fun j _ ↦ hw j) Finset.univ_nonempty).ne'
        mu_pos := fun i ↦ by dsimp only [μ]; fin_cases i <;> norm_num }
    let u₀ : ℕ → List (Fin 3) := fun s ↦
      List.replicate ⌊w s 0 * y₀ 0⌋₊ 0 ++ List.replicate ⌊w s 1 * y₀ 1⌋₊ 1 ++
        List.replicate ⌊w s 2 * y₀ 2⌋₊ 2
    let ν₀ : ℕ → Measure (List (Fin 3)) := fun s ↦ Measure.dirac (u₀ s)
    have hμ_nn : ∀ i : Fin 3, 0 ≤ μ i := fun i ↦ by dsimp only [μ]; fin_cases i <;> norm_num
    (∀ s i, (Q s).mu i = μ i) ∧ (∀ s i, (Q s).classLoad i = ρ i) ∧
      ∑ i : Fin 3, ρ i < 1 ∧ (∀ i, 0 ≤ y₀ i) ∧
      (∀ i, y₀ i < 1 / ((∑ j : Fin 3, ρ j) * μ i)) ∧
      Tendsto (fun s ↦ ((Q s).mMax : ℝ) / ((Q s).n : ℝ)) atTop (𝓝 0) ∧
      (∀ s, (Q s).totalLoad < 1 - ((Q s).mMax : ℝ) / ((Q s).n : ℝ)) ∧
      (∀ {T : ℝ≥0}, 0 < T → ∀ {ε : ℝ}, 0 < ε →
        Tendsto (fun s ↦ (coupledMeasure (Q s) (ν₀ s)).real {ω | ε < sSup ((fun t : ℝ≥0 ↦
          ∑ i : Fin 3, |scaleClassCount (Q s) (coupledFCFS (Q s) t ω) i -
            fluidVecSolution (ρ := ρ) hμ_nn y₀ (t : ℝ) i|) '' Set.Icc 0 T)})
          atTop (𝓝 0)) ∧
      Tendsto (fun t : ℝ≥0 ↦ (Measure.dirac (fluidVecSolution (ρ := ρ)
          hμ_nn y₀ (t : ℝ))).toProbabilityMeasure)
        atTop (𝓝 (Measure.dirac ![4, 2, 1]).toProbabilityMeasure) ∧
      (∀ s : ℕ, ∃! π : Measure (List (Fin 3)),
        IsProbabilityMeasure π ∧ (unifKernel (qRate (Q s)) (Q s).unifRate).Invariant π ∧
        Tendsto (fun t : ℝ≥0 ↦ tvDist ((coupledMeasure (Q s) (ν₀ s)).map
          (fun ω ↦ scaleClassCount (Q s) (coupledFCFS (Q s) t ω)))
          (π.map (scaleClassCount (Q s)))) atTop (𝓝 0) ∧
        ∀ [IsProbabilityMeasure π],
          Tendsto (fun t : ℝ≥0 ↦ let _ : IsProbabilityMeasure (ν₀ s) := inferInstance
            scaledFCFSLaw (Q s) (ν₀ s) t) atTop
            (𝓝 (π.map (scaleClassCount (Q s))).toProbabilityMeasure)) := by
  intro n m μ ρ y₀ w Q u₀ ν₀ hμ_nn
  have hμ : ∀ s i, (Q s).mu i = μ i := fun _ _ ↦ rfl
  have hν₀ : ∀ s, IsProbabilityMeasure (ν₀ s) := fun s ↦ Measure.dirac.isProbabilityMeasure
  have hlam_sum_ne : ∀ s, ∑ j : Fin 3, w s j ≠ 0 := fun s ↦ (Q s).lam_pos.ne'
  have harr_eq : ∀ s i, (Q s).arrivalRate i = w s i := fun s i ↦ by
    rw [(Q s).arrivalRate_apply]
    exact mul_div_cancel₀ _ (hlam_sum_ne s)
  have hw_pos : ∀ s i, 0 < w s i := fun s i ↦ harr_eq s i ▸ (Q s).arrivalRate_pos i
  have hρ : ∀ s i, (Q s).classLoad i = ρ i := fun s i ↦ by
    rw [(Q s).classLoad_apply, harr_eq s i]
    change w s i * (m s i : ℝ) / ((n s : ℝ) * μ i) = ρ i
    have hm_ne : (m s i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ((Q s).m_pos i).ne'
    have hn_ne : (n s : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.pow_pos (by norm_num : 0 < 2))).ne'
    have hμ_ne : μ i ≠ 0 := by dsimp only [μ]; fin_cases i <;> norm_num
    dsimp only [w]
    field_simp [hm_ne, hn_ne, hμ_ne]
  have hρ_sum : ∑ i : Fin 3, ρ i = 3 / 4 := by
    calc
      ∑ i : Fin 3, ρ i = ρ 0 + ρ 1 + ρ 2 := Fin.sum_univ_three _
      _ = 1 / 5 + 1 / 4 + 3 / 10 := rfl
      _ = 3 / 4 := by norm_num
  have hρ_tot : ∑ i : Fin 3, ρ i < 1 := by rw [hρ_sum]; norm_num
  have hy₀_nn : ∀ i, 0 ≤ y₀ i := fun i ↦ by dsimp only [y₀]; fin_cases i <;> norm_num
  have hy₀_lt : ∀ i, y₀ i < 1 / ((∑ j : Fin 3, ρ j) * μ i) := fun i ↦ by
    rw [hρ_sum]; dsimp only [y₀, μ]; fin_cases i <;> norm_num
  have hmMax_eq : ∀ s, (Q s).mMax = 2 ^ ((s + 8) / 2) := fun s ↦ by
    rw [(Q s).mMax_def]
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_)
      (Finset.le_sup' (Q s).m (Finset.mem_univ (2 : Fin 3)))
    fin_cases i
    · exact (threeClass_mMax_eq s).1
    · exact (threeClass_mMax_eq s).2.1
    · exact (threeClass_mMax_eq s).2.2
  have hm_div_eq : ∀ s : ℕ, ((Q s).mMax : ℝ) / ((Q s).n : ℝ) ≤ (1 / 2 : ℝ) ^ ((s + 9) / 2) :=
    fun s ↦ by
      rw [hmMax_eq s]
      change ((2 ^ ((s + 8) / 2) : ℕ) : ℝ) / ((2 ^ (s + 8) : ℕ) : ℝ) ≤ _
      have hsplit : (s + 8) / 2 + (s + 9) / 2 = s + 8 := by omega
      push_cast
      refine le_of_eq ?_
      calc
        (2 : ℝ) ^ ((s + 8) / 2) / (2 : ℝ) ^ (s + 8)
            = (2 : ℝ) ^ ((s + 8) / 2) /
                ((2 : ℝ) ^ ((s + 8) / 2) * (2 : ℝ) ^ ((s + 9) / 2)) := by
              rw [← pow_add, hsplit]
        _ = (1 / 2 : ℝ) ^ ((s + 9) / 2) := by
              rw [div_mul_cancel_left₀ (by positivity), one_div_pow, inv_eq_one_div]
  have hm_sub : Tendsto (fun s ↦ ((Q s).mMax : ℝ) / ((Q s).n : ℝ)) atTop (𝓝 0) := by
    have hdiv_tend : Tendsto (fun s : ℕ ↦ (s + 9) / 2) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun s hs ↦ by omega⟩
    have hpow : Tendsto (fun s : ℕ ↦ (1 / 2 : ℝ) ^ ((s + 9) / 2)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hdiv_tend
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
      (fun s ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hm_div_eq
  have hload_s : ∀ s : ℕ, (Q s).totalLoad < 1 - ((Q s).mMax : ℝ) / ((Q s).n : ℝ) := fun s ↦ by
    have htot : (Q s).totalLoad = 3 / 4 := by
      rw [(Q s).totalLoad_def]; simpa only [hρ s] using hρ_sum
    have hdiv_le : ((Q s).mMax : ℝ) / ((Q s).n : ℝ) ≤ 1 / 16 := by
      refine (hm_div_eq s).trans ?_
      have hge4 : 4 ≤ (s + 9) / 2 := by omega
      have hpow_le : (2 : ℝ) ^ (4 : ℕ) ≤ (2 : ℝ) ^ ((s + 9) / 2) :=
        pow_right_mono₀ (by norm_num) hge4
      rw [one_div_pow, one_div_le_one_div (by positivity) (by norm_num)]
      norm_num at hpow_le ⊢
      exact hpow_le
    linarith
  have hinit : ∀ (i : Fin 3) {η : ℝ}, 0 < η →
      Tendsto (fun s ↦ (ν₀ s).real {u : List (Fin 3) | η < |scaleClassCount (Q s) u i - y₀ i|})
        atTop (𝓝 0) := by
    intro i η hη
    have hw_tendsto : Tendsto (fun s ↦ w s i) atTop atTop := by
      have hinv := tendsto_inv_mMax_div_n Q hm_sub
      have hρi_pos : 0 < ρ i := by dsimp only [ρ]; fin_cases i <;> norm_num
      have hμi_pos : 0 < μ i := by dsimp only [μ]; fin_cases i <;> norm_num
      have hge : ∀ s : ℕ, ((Q s).n : ℝ) / ((Q s).mMax : ℝ) * (ρ i * μ i) ≤ w s i := fun s ↦ by
        have hm_le : ((Q s).m i : ℝ) ≤ ((Q s).mMax : ℝ) := Nat.cast_le.mpr ((Q s).m_le_mMax i)
        have hdiv_le : ((Q s).n : ℝ) / ((Q s).mMax : ℝ) ≤ ((Q s).n : ℝ) / ((Q s).m i : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr ((Q s).m_pos i)) hm_le
        calc
          ((Q s).n : ℝ) / ((Q s).mMax : ℝ) * (ρ i * μ i)
              ≤ ((n s : ℝ) / (m s i : ℝ)) * (ρ i * μ i) :=
                mul_le_mul_of_nonneg_right hdiv_le (mul_pos hρi_pos hμi_pos).le
          _ = w s i := by dsimp only [w]; ring
      exact tendsto_atTop_mono hge (hinv.atTop_mul_const (mul_pos hρi_pos hμi_pos))
    have hev : ∀ᶠ s in atTop, 1 / η < w s i :=
      (tendsto_atTop.mp hw_tendsto) (1 / η + 1) |>.mono fun s hs ↦ by linarith
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with s hs
    have hcount : classCount (u₀ s) i = ⌊w s i * y₀ i⌋₊ := by
      rw [classCount_apply]; dsimp only [u₀]; rw [count_replicate_append_three]
      fin_cases i <;> simp
    have hscale_diff : |scaleClassCount (Q s) (u₀ s) i - y₀ i| ≤ 1 / w s i := by
      rw [scaleClassCount_apply, harr_eq s i, hcount, abs_le]
      have hwy_nn : 0 ≤ w s i * y₀ i := mul_nonneg (hw_pos s i).le (hy₀_nn i)
      have hfl_le : (⌊w s i * y₀ i⌋₊ : ℝ) ≤ w s i * y₀ i := Nat.floor_le hwy_nn
      have hlt_fl : w s i * y₀ i < (⌊w s i * y₀ i⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have hw_ne : w s i ≠ 0 := (hw_pos s i).ne'
      constructor
      · rw [← sub_nonneg, show (⌊w s i * y₀ i⌋₊ : ℝ) / w s i - y₀ i - -(1 / w s i) =
            ((⌊w s i * y₀ i⌋₊ : ℝ) + 1 - w s i * y₀ i) / w s i by field_simp [hw_ne]; ring]
        exact div_nonneg (by linarith) (hw_pos s i).le
      · rw [← sub_nonneg, show 1 / w s i - ((⌊w s i * y₀ i⌋₊ : ℝ) / w s i - y₀ i) =
            (1 + w s i * y₀ i - (⌊w s i * y₀ i⌋₊ : ℝ)) / w s i by field_simp [hw_ne]; ring]
        exact div_nonneg (by linarith) (hw_pos s i).le
    have hnot_mem : u₀ s ∉ {u : List (Fin 3) | η < |scaleClassCount (Q s) u i - y₀ i|} := by
      simp only [Set.mem_ofPred_eq, not_lt]
      have hinv_le : 1 / w s i ≤ η := by
        rw [div_le_iff₀ (hw_pos s i)]
        exact ((div_lt_iff₀ hη).mp hs).le.trans_eq (mul_comm _ _)
      exact hscale_diff.trans hinv_le
    symm
    simp only [ν₀, Measure.real_def, Measure.dirac_apply' _ (Set.to_countable _).measurableSet,
      Set.indicator_of_notMem hnot_mem, ENNReal.toReal_zero]
  refine ⟨hμ, hρ, hρ_tot, hy₀_nn, hy₀_lt, hm_sub, hload_s, ?_, ?_, ?_⟩
  · intro T hT ε hε
    exact transient_fluid_approximation Q ν₀ hν₀ μ ρ hμ hρ hρ_tot hy₀_lt hinit hm_sub
      hT hε
  · have h_it := (transient_iterated_limit Q ν₀ hν₀ μ ρ hμ hρ hρ_tot hy₀_lt hinit hm_sub).2
    have heq : (fun i : Fin 3 ↦ 1 / μ i) = ![4, 2, 1] := by
      funext i; dsimp only [μ]; fin_cases i <;> norm_num
    simpa only [heq] using h_it
  · intro s
    obtain ⟨π, ⟨hπ_prob, hπ_inv⟩, hπ_uniq⟩ := (stability_condition (Q s) (hload_s s)).2
    have hfix := fixed_n_tendsto_tvDist_stationary (Q s) hπ_inv (ν₀ s)
    refine ⟨π, ⟨hπ_prob, hπ_inv, hfix.1, fun {_} ↦ hfix.2⟩,
      fun π' hπ' ↦ hπ_uniq π' ⟨hπ'.1, hπ'.2.1⟩⟩

end Papers.arxiv_2011_10521
