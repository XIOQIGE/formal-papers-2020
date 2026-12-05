module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Linglong Yuan, "Kingman's model with random mutation probabilities: convergence and
condensation I", arXiv:2001.07033 (2020-01-20), https://arxiv.org/abs/2001.07033. Original
paper copyright (c) 2020 Linglong Yuan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.MeasureTheory.Constructions.SuslinProbability
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Topology.UnitInterval
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex
public import TauCeti.MeasureTheory.Measure.Weighted

import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.LowerSemicontinuousLintegral

/-!
# Basic Definitions for Kingman's Model with Random Mutation Probabilities

This module formalizes the foundational objects of Linglong Yuan, *Kingman's model with random
mutation probabilities: convergence and condensation I* (`arXiv:2001.07033`), using Mathlib and
TauCeti canonical carriers on the unit interval `unitInterval` (`I := Set.Icc (0 : ℝ) 1`) and
`MeasureTheory.ProbabilityMeasure unitInterval` (`M₁`).

## Main declarations

- `Papers.arxiv_2001_07033.Fitness`: canonical fitness space `unitInterval`.
- `Papers.arxiv_2001_07033.FitnessLaw`: Borel probability measures on `unitInterval`.
- `Papers.arxiv_2001_07033.supSupport`, `Papers.arxiv_2001_07033.meanFitness`,
  `Papers.arxiv_2001_07033.sizeBiased`, `Papers.arxiv_2001_07033.kingmanStep`,
  `Papers.arxiv_2001_07033.forwardSeq`, `Papers.arxiv_2001_07033.powerTiltedLaw`,
  `Papers.arxiv_2001_07033.moment`: basic operators and moments on `[0, 1]`.
- `Papers.arxiv_2001_07033.distFunc`: cumulative distribution function `D_u(x) = u([0, x])`.
- `Papers.arxiv_2001_07033.upperTruncate`: the upper truncation
  `u^a = u|_{[0, a)} + u([a, 1]) δ_a`.
- `Papers.arxiv_2001_07033.RandomForwardSeq`,
  `Papers.arxiv_2001_07033.IsInvariantMeasure`,
  `Papers.arxiv_2001_07033.HasCondensation`: stochastic model definitions.

## Source correspondence

- Section 2.1 (`Eq. (1)`, `Eq. (2)`, `Eq. (3)`): `sizeBiased`, `kingmanStep`,
  `forwardSeq`, `forwardSeq_expansion`, `powerTiltedLaw`, `moment`, `supSupport`,
  `supSupport_kingmanStep`.
- Section 2.3 (`Eq. (5)`): `RandomForwardSeq`.
- Section 3.2 (Condensation): `HasCondensation`.
- Section 3.3 (`Eq. (10)`): `IsInvariantMeasure`.
- Section 4.1 (`D_u`): `distFunc`.
- Section 4.7 (`u^a`): `upperTruncate`.

## Implementation notes

`Lemma 5` claiming weak continuity of `S_{(\cdot)}` is refuted in `Errata`; `supSupport` is
proved lower semicontinuous and Borel measurable here.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology unitInterval
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Papers.arxiv_2001_07033

/-- Canonical fitness value space `[0, 1]`. -/
abbrev Fitness : Type := unitInterval

/-- Canonical space `M₁` of Borel probability measures on `[0, 1]`. -/
abbrev FitnessLaw : Type := ProbabilityMeasure Fitness

/-- Dirac point mass at fitness `x ∈ [0, 1]`. -/
def diracLaw (x : Fitness) : FitnessLaw :=
  diracProba x

lemma diracLaw_def (x : Fitness) : diracLaw x = diracProba x := rfl

@[simp, grind =]
lemma coe_diracLaw (x : Fitness) : (diracLaw x : Measure Fitness) = Measure.dirac x := rfl

lemma diracLaw_apply (x : Fitness) (s : Set Fitness) :
    (diracLaw x : Measure Fitness) s = s.indicator 1 x :=
  Measure.dirac_apply x s

/-- Bounded continuous function `x ↦ (x : ℝ)` on `[0, 1]`. -/
def fitnessValBCF : Fitness →ᵇ ℝ :=
  ⟨⟨fun x : Fitness ↦ (x : ℝ), continuous_subtype_val⟩, 1,
    fun x y ↦ Real.dist_le_of_mem_Icc_01 x.2 y.2⟩

@[simp, grind =]
lemma fitnessValBCF_apply (x : Fitness) : fitnessValBCF x = x := rfl

/-- First moment (mean fitness) `∫ y u(dy)` of a fitness distribution `u` on `[0, 1]`. -/
def meanFitness (u : FitnessLaw) : ℝ :=
  ∫ x : Fitness, (x : ℝ) ∂(u : Measure Fitness)

lemma meanFitness_def (u : FitnessLaw) :
    meanFitness u = ∫ x : Fitness, (x : ℝ) ∂(u : Measure Fitness) := rfl

lemma continuous_coe_fitness : Continuous (fun x : Fitness ↦ (x : ℝ)) :=
  continuous_subtype_val

@[fun_prop]
lemma measurable_coe_fitness : Measurable (fun x : Fitness ↦ (x : ℝ)) :=
  continuous_coe_fitness.measurable

lemma integrable_coe_fitness (u : FitnessLaw) :
    Integrable (fun x : Fitness ↦ (x : ℝ)) (u : Measure Fitness) :=
  fitnessValBCF.integrable (u : Measure Fitness)

lemma meanFitness_nonneg (u : FitnessLaw) : 0 ≤ meanFitness u :=
  integral_nonneg fun x ↦ x.2.1

lemma meanFitness_le_one (u : FitnessLaw) : meanFitness u ≤ 1 := by
  calc meanFitness u
      = ∫ x : Fitness, (x : ℝ) ∂(u : Measure Fitness) := rfl
    _ ≤ ∫ _ : Fitness, (1 : ℝ) ∂(u : Measure Fitness) :=
        integral_mono (integrable_coe_fitness u) (integrable_const 1) fun x ↦ x.2.2
    _ = 1 := by simp

lemma meanFitness_mem_Icc (u : FitnessLaw) : meanFitness u ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨meanFitness_nonneg u, meanFitness_le_one u⟩

@[simp, grind =]
lemma meanFitness_diracLaw (x : Fitness) : meanFitness (diracLaw x) = x := by
  simp [meanFitness, integral_dirac' (fun y : Fitness ↦ (y : ℝ)) x
    continuous_coe_fitness.stronglyMeasurable]

@[continuity, fun_prop]
lemma continuous_meanFitness : Continuous meanFitness := by
  have h : meanFitness =
      fun u : FitnessLaw ↦ ∫ x : Fitness, fitnessValBCF x ∂(u : Measure Fitness) := rfl
  rw [h]
  exact ProbabilityMeasure.continuous_integral_boundedContinuousFunction fitnessValBCF

@[fun_prop]
lemma measurable_meanFitness : Measurable meanFitness :=
  continuous_meanFitness.measurable

lemma meanFitness_eq_zero_iff (u : FitnessLaw) :
    meanFitness u = 0 ↔ u = diracLaw 0 := by
  constructor
  · intro h0
    have hae : (fun x : Fitness ↦ (x : ℝ)) =ᵐ[(u : Measure Fitness)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun x ↦ x.2.1)
        (integrable_coe_fitness u)).mp h0
    have hnull : (u : Measure Fitness) {x : Fitness | x ≠ 0} = 0 := by
      have heq : {x : Fitness | x ≠ 0} = {x : Fitness | ¬ (x : ℝ) = 0} := by
        ext x
        simp only [Set.mem_ofPred_eq, ne_eq]
        exact unitInterval.coe_ne_zero.symm
      rw [heq]
      exact ae_iff.mp hae
    have hzero : ∀ s : Set Fitness, MeasurableSet s → (0 : Fitness) ∉ s →
        (u : Measure Fitness) s = 0 := fun s _ h0s ↦
      (measure_mono_null · hnull) fun x hx hxeq ↦ h0s (hxeq ▸ hx)
    have hu := Measure.eq_smul_dirac_of_forall_notMem (u : Measure Fitness) 0 hzero
    rw [measure_univ, one_smul] at hu
    exact ProbabilityMeasure.toMeasure_injective hu
  · rintro rfl
    simp

lemma meanFitness_pos_iff (u : FitnessLaw) :
    0 < meanFitness u ↔ u ≠ diracLaw 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (meanFitness_nonneg u), ne_comm]
  exact (meanFitness_eq_zero_iff u).not

/-- Largest fitness value `S_u := sup {x ∈ [0, 1] : u([x, 1]) > 0}`. -/
def supSupport (u : FitnessLaw) : Fitness :=
  sSup {x : Fitness | 0 < (u : Measure Fitness) (Set.Ici x)}

lemma supSupport_def (u : FitnessLaw) :
    supSupport u = sSup {x : Fitness | 0 < (u : Measure Fitness) (Set.Ici x)} := rfl

lemma supSupport_set_nonempty (u : FitnessLaw) :
    {x : Fitness | 0 < (u : Measure Fitness) (Set.Ici x)}.Nonempty := by
  refine ⟨0, ?_⟩
  have hIci : Set.Ici (0 : Fitness) = Set.univ := by
    ext x; simp
  rw [Set.mem_ofPred_eq, hIci]
  simp

lemma measure_Ici_pos_of_lt_supSupport {u : FitnessLaw} {a : Fitness} (ha : a < supSupport u) :
    0 < (u : Measure Fitness) (Set.Ici a) := by
  obtain ⟨x, hx, hax⟩ := exists_lt_of_lt_csSup (supSupport_set_nonempty u) ha
  exact lt_of_lt_of_le hx (measure_mono (Set.Ici_subset_Ici.mpr hax.le))

lemma measure_Ioi_pos_of_lt_supSupport {u : FitnessLaw} {a : Fitness} (ha : a < supSupport u) :
    0 < (u : Measure Fitness) (Set.Ioi a) := by
  obtain ⟨y, hy_gt, hy_lt⟩ := exists_between ha
  exact lt_of_lt_of_le (measure_Ici_pos_of_lt_supSupport hy_lt)
    (measure_mono fun z hz ↦ hy_gt.trans_le hz)

lemma measure_Ioi_supSupport_eq_zero (u : FitnessLaw) :
    (u : Measure Fitness) (Set.Ioi (supSupport u)) = 0 := by
  by_cases hs : supSupport u = 1
  · have hIoi : Set.Ioi (1 : Fitness) = ∅ := by
      ext x
      simp only [Set.mem_Ioi, Set.mem_empty_iff_false, iff_false, not_lt]
      exact unitInterval.le_one'
    rw [hs, hIoi, measure_empty]
  · have hlt_one : (supSupport u : ℝ) < 1 :=
      lt_of_le_of_ne (unitInterval.le_one _) fun h ↦ hs (Subtype.ext h)
    let pts : ℕ → Fitness := fun n ↦
      ⟨min 1 ((supSupport u : ℝ) + 1 / (n + 1 : ℝ)),
        le_min zero_le_one (add_nonneg (unitInterval.nonneg _) (by positivity)),
        min_le_left _ _⟩
    have hpts_gt : ∀ n : ℕ, supSupport u < pts n := fun n ↦ by
      rw [← Subtype.coe_lt_coe]
      refine lt_min hlt_one ?_
      change (supSupport u : ℝ) < (supSupport u : ℝ) + 1 / (n + 1 : ℝ)
      linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity]
    have hiUnion : Set.Ioi (supSupport u) = ⋃ n : ℕ, Set.Ici (pts n) := by
      ext z
      simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ici, ← Subtype.coe_lt_coe,
        ← Subtype.coe_le_coe]
      constructor
      · intro hz
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hz)
        refine ⟨n, le_trans (min_le_right _ _) ?_⟩
        change (supSupport u : ℝ) + 1 / (n + 1 : ℝ) ≤ z
        linarith
      · rintro ⟨n, hn⟩
        exact (Subtype.coe_lt_coe.mpr (hpts_gt n)).trans_le hn
    rw [hiUnion]
    refine measure_iUnion_null fun n ↦ ?_
    by_contra hpos
    have hmem : pts n ∈ {x : Fitness | 0 < (u : Measure Fitness) (Set.Ici x)} :=
      pos_iff_ne_zero.mpr hpos
    exact absurd (hpts_gt n) (not_lt.mpr (le_csSup (OrderTop.bddAbove _) hmem))

lemma ae_le_supSupport (u : FitnessLaw) :
    ∀ᵐ x ∂(u : Measure Fitness), x ≤ supSupport u := by
  rw [ae_iff]
  convert measure_Ioi_supSupport_eq_zero u using 2
  ext x; simp

lemma supSupport_le_iff {u : FitnessLaw} {a : Fitness} :
    supSupport u ≤ a ↔ (u : Measure Fitness) (Set.Ioi a) = 0 := by
  constructor
  · intro ha
    exact measure_mono_null (Set.Ioi_subset_Ioi ha) (measure_Ioi_supSupport_eq_zero u)
  · intro ha
    by_contra hlt
    rw [not_le] at hlt
    exact (measure_Ioi_pos_of_lt_supSupport hlt).ne' ha

lemma lt_supSupport_iff {u : FitnessLaw} {a : Fitness} :
    a < supSupport u ↔ 0 < (u : Measure Fitness) (Set.Ioi a) := by
  rw [← not_le, supSupport_le_iff, pos_iff_ne_zero]

lemma supSupport_eq_zero_iff (u : FitnessLaw) :
    supSupport u = 0 ↔ u = diracLaw 0 := by
  have hle : supSupport u = 0 ↔ supSupport u ≤ 0 := ⟨fun h ↦ h.le, fun h ↦ le_antisymm h bot_le⟩
  rw [hle, supSupport_le_iff]
  constructor
  · intro h0
    have hzero : ∀ s : Set Fitness, MeasurableSet s → (0 : Fitness) ∉ s →
        (u : Measure Fitness) s = 0 := fun s _ h0s ↦
      measure_mono_null (fun x hx ↦ lt_of_le_of_ne (unitInterval.nonneg' : (0 : Fitness) ≤ x)
        fun h0x ↦ h0s (h0x ▸ hx)) h0
    have hu := Measure.eq_smul_dirac_of_forall_notMem (u : Measure Fitness) 0 hzero
    rw [measure_univ, one_smul] at hu
    exact ProbabilityMeasure.toMeasure_injective hu
  · rintro rfl
    simp

@[simp, grind =]
lemma supSupport_diracLaw (x : Fitness) : supSupport (diracLaw x) = x := by
  apply le_antisymm
  · rw [supSupport_le_iff]
    simp
  · refine le_csSup (OrderTop.bddAbove _) ?_
    simp

lemma lowerSemicontinuous_supSupport : LowerSemicontinuous supSupport := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro a
  let ind : Fitness → ℝ≥0∞ := (Set.Ioi a).indicator (fun _ ↦ 1)
  have hind_lsc : LowerSemicontinuous ind := isOpen_Ioi.lowerSemicontinuous_indicator one_pos.le
  have hlsc := TauCeti.lowerSemicontinuous_lintegral_probabilityMeasure hind_lsc
  have hpre : supSupport ⁻¹' Set.Ioi a =
      (fun u : FitnessLaw ↦ ∫⁻ x, ind x ∂(u : Measure Fitness)) ⁻¹' Set.Ioi (0 : ℝ≥0∞) := by
    ext u
    simp only [Set.mem_preimage, Set.mem_Ioi, lt_supSupport_iff, ind,
      lintegral_indicator isOpen_Ioi.measurableSet, lintegral_one, Measure.restrict_apply,
      MeasurableSet.univ, Set.univ_inter]
  rw [hpre]
  exact hlsc.isOpen_preimage 0

@[fun_prop]
lemma measurable_supSupport : Measurable supSupport :=
  lowerSemicontinuous_supSupport.measurable

lemma lintegral_toNNReal_fitness_eq (u : FitnessLaw) :
    ∫⁻ x : Fitness, (unitInterval.toNNReal x : ℝ≥0∞) ∂(u : Measure Fitness) =
      ENNReal.ofReal (meanFitness u) := by
  have h1 : (fun x : Fitness ↦ (unitInterval.toNNReal x : ℝ≥0∞)) =
      fun x : Fitness ↦ ENNReal.ofReal (x : ℝ) := by
    ext x
    rw [ENNReal.ofReal_eq_coe_nnreal x.2.1]
    rfl
  rw [h1, meanFitness_def, ← ofReal_integral_eq_lintegral_ofReal (integrable_coe_fitness u)
    (Eventually.of_forall fun x ↦ x.2.1)]

lemma lintegral_toNNReal_fitness_ne_top (u : FitnessLaw) :
    (∫⁻ x : Fitness, (unitInterval.toNNReal x : ℝ≥0∞) ∂(u : Measure Fitness)) ≠ ⊤ := by
  rw [lintegral_toNNReal_fitness_eq]
  exact ENNReal.ofReal_ne_top

lemma lintegral_toNNReal_fitness_pos {u : FitnessLaw} (h : meanFitness u ≠ 0) :
    0 < ∫⁻ x : Fitness, (unitInterval.toNNReal x : ℝ≥0∞) ∂(u : Measure Fitness) := by
  rw [lintegral_toNNReal_fitness_eq]
  exact ENNReal.ofReal_pos.mpr (lt_of_le_of_ne (meanFitness_nonneg u) h.symm)

/-- One-step size-biased fitness distribution `x u(dx) / ∫ y u(dy)`.
When `u = δ₀` (mean fitness `0`), this defaults to `δ₀`. -/
def sizeBiased (u : FitnessLaw) : FitnessLaw :=
  if h : meanFitness u = 0 then diracLaw 0
  else ⟨(u : Measure Fitness).weighted unitInterval.toNNReal,
    Measure.isProbabilityMeasure_weighted (lintegral_toNNReal_fitness_pos h)
      (lintegral_toNNReal_fitness_ne_top u)⟩

lemma sizeBiased_def (u : FitnessLaw) :
    sizeBiased u = if h : meanFitness u = 0 then diracLaw 0
      else ⟨(u : Measure Fitness).weighted unitInterval.toNNReal,
        Measure.isProbabilityMeasure_weighted (lintegral_toNNReal_fitness_pos h)
          (lintegral_toNNReal_fitness_ne_top u)⟩ := rfl

@[simp, grind =]
lemma sizeBiased_diracLaw_zero : sizeBiased (diracLaw 0) = diracLaw 0 := by
  simp [sizeBiased]

lemma coe_sizeBiased_of_ne_zero {u : FitnessLaw} (h : meanFitness u ≠ 0) :
    (sizeBiased u : Measure Fitness) = (u : Measure Fitness).weighted unitInterval.toNNReal := by
  simp [sizeBiased, h]

lemma coe_sizeBiased_of_pos {u : FitnessLaw} (h : 0 < meanFitness u) :
    (sizeBiased u : Measure Fitness) = (u : Measure Fitness).weighted unitInterval.toNNReal :=
  coe_sizeBiased_of_ne_zero h.ne'

lemma coe_sizeBiased_apply {u : FitnessLaw} (h : 0 < meanFitness u) {s : Set Fitness}
    (hs : MeasurableSet s) :
    (sizeBiased u : Measure Fitness) s =
      (ENNReal.ofReal (meanFitness u))⁻¹ *
        ∫⁻ x in s, ENNReal.ofReal (x : ℝ) ∂(u : Measure Fitness) := by
  rw [coe_sizeBiased_of_pos h, Measure.weighted_apply _ _ hs, lintegral_toNNReal_fitness_eq]
  congr 1
  exact setLIntegral_congr_fun hs fun x _ ↦ by rw [ENNReal.ofReal_eq_coe_nnreal x.2.1]; rfl

lemma coe_sizeBiased_eq_withDensity {u : FitnessLaw} (h : 0 < meanFitness u) :
    (sizeBiased u : Measure Fitness) =
      (u : Measure Fitness).withDensity fun x ↦ ENNReal.ofReal ((x : ℝ) / meanFitness u) := by
  rw [coe_sizeBiased_of_pos h,
    Measure.weighted_eq_withDensity _ unitInterval.toNNReal_continuous.measurable.aemeasurable,
    lintegral_toNNReal_fitness_eq]
  refine withDensity_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr h.le), ENNReal.ofReal_inv_of_pos h,
    ENNReal.ofReal_eq_coe_nnreal x.2.1]
  rfl

lemma integral_sizeBiased {u : FitnessLaw} (h : 0 < meanFitness u)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : Fitness → E) :
    ∫ x, g x ∂(sizeBiased u : Measure Fitness) =
      (meanFitness u)⁻¹ • ∫ x, (x : ℝ) • g x ∂(u : Measure Fitness) := by
  rw [coe_sizeBiased_of_pos h,
    Measure.integral_weighted unitInterval.toNNReal_continuous.measurable.aemeasurable,
    lintegral_toNNReal_fitness_eq, ENNReal.toReal_ofReal h.le]
  rfl

lemma meanFitness_le_meanFitness_sizeBiased (u : FitnessLaw) :
    meanFitness u ≤ meanFitness (sizeBiased u) := by
  by_cases h0 : meanFitness u = 0
  · rw [h0, (meanFitness_eq_zero_iff u).mp h0, sizeBiased_diracLaw_zero, meanFitness_diracLaw]
    rfl
  · have hpos : 0 < meanFitness u := lt_of_le_of_ne (meanFitness_nonneg u) (Ne.symm h0)
    nth_rw 2 [meanFitness_def]
    rw [integral_sizeBiased hpos, smul_eq_mul]
    have hvar : 0 ≤ ∫ x : Fitness, ((x : ℝ) - meanFitness u) ^ 2 ∂(u : Measure Fitness) :=
      integral_nonneg fun x ↦ sq_nonneg _
    have hcont : Continuous (fun x : Fitness ↦ (x : ℝ) ^ 2) := continuous_coe_fitness.pow 2
    have hint_sq : Integrable (fun x : Fitness ↦ (x : ℝ) ^ 2) (u : Measure Fitness) :=
      ⟨hcont.aestronglyMeasurable,
        HasFiniteIntegral.of_bounded (C := 1) (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          nlinarith [x.2.1, x.2.2])⟩
    have hint_2m :
        Integrable (fun x : Fitness ↦ 2 * meanFitness u * (x : ℝ)) (u : Measure Fitness) :=
      (integrable_coe_fitness u).const_mul _
    have hexp :
        ∫ x : Fitness, ((x : ℝ) - meanFitness u) ^ 2 ∂(u : Measure Fitness) =
          ∫ x : Fitness, (x : ℝ) ^ 2 ∂(u : Measure Fitness) - (meanFitness u) ^ 2 := by
      have hsub : (fun x : Fitness ↦ ((x : ℝ) - meanFitness u) ^ 2) =
          fun x : Fitness ↦ ((x : ℝ) ^ 2 - 2 * meanFitness u * (x : ℝ)) + (meanFitness u) ^ 2 := by
        ext x; ring
      have hint12 :
          ∫ x : Fitness, ((x : ℝ) ^ 2 - 2 * meanFitness u * (x : ℝ)) + (meanFitness u) ^ 2
            ∂(u : Measure Fitness) =
            (∫ x : Fitness, ((x : ℝ) ^ 2 - 2 * meanFitness u * (x : ℝ)) ∂(u : Measure Fitness)) +
              ∫ _ : Fitness, (meanFitness u) ^ 2 ∂(u : Measure Fitness) :=
        integral_add (hint_sq.sub hint_2m) (integrable_const _)
      have hint1 :
          ∫ x : Fitness, ((x : ℝ) ^ 2 - 2 * meanFitness u * (x : ℝ)) ∂(u : Measure Fitness) =
            (∫ x : Fitness, (x : ℝ) ^ 2 ∂(u : Measure Fitness)) -
              ∫ x : Fitness, 2 * meanFitness u * (x : ℝ) ∂(u : Measure Fitness) :=
        integral_sub hint_sq hint_2m
      rw [hsub, hint12, hint1, integral_const_mul, integral_const]
      simp only [smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul,
        ← meanFitness_def]
      ring
    have hj : (meanFitness u) ^ 2 ≤ ∫ x : Fitness, (x : ℝ) ^ 2 ∂(u : Measure Fitness) := by
      linarith
    have hsq_eq : ∫ x : Fitness, (x : ℝ) • (x : ℝ) ∂(u : Measure Fitness) =
        ∫ x : Fitness, (x : ℝ) ^ 2 ∂(u : Measure Fitness) :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by simp [sq])
    rw [hsq_eq, inv_mul_eq_div, le_div_iff₀ hpos, ← sq]
    exact hj

lemma supSupport_sizeBiased (u : FitnessLaw) : supSupport (sizeBiased u) = supSupport u := by
  by_cases h0 : meanFitness u = 0
  · rw [(meanFitness_eq_zero_iff u).mp h0, sizeBiased_diracLaw_zero]
  · have hpos : 0 < meanFitness u := lt_of_le_of_ne (meanFitness_nonneg u) (Ne.symm h0)
    apply le_antisymm
    · rw [supSupport_le_iff, coe_sizeBiased_apply hpos measurableSet_Ioi]
      have hnull : (u : Measure Fitness) (Set.Ioi (supSupport u)) = 0 :=
        measure_Ioi_supSupport_eq_zero u
      rw [setLIntegral_measure_zero (Set.Ioi (supSupport u)) _ hnull, mul_zero]
    · by_contra hlt
      rw [not_le] at hlt
      have hu : 0 < (u : Measure Fitness) (Set.Ioi (supSupport (sizeBiased u))) :=
        measure_Ioi_pos_of_lt_supSupport hlt
      have hs : (sizeBiased u : Measure Fitness) (Set.Ioi (supSupport (sizeBiased u))) = 0 :=
        measure_Ioi_supSupport_eq_zero _
      rw [coe_sizeBiased_apply hpos measurableSet_Ioi, mul_eq_zero] at hs
      rcases hs with hinv | hzero
      · exact (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top) hinv
      · have h1 := (lintegral_eq_zero_iff
          (ENNReal.measurable_ofReal.comp measurable_coe_fitness)).mp hzero
        have hae : ∀ᵐ x ∂(u : Measure Fitness), x ∉ Set.Ioi (supSupport (sizeBiased u)) := by
          filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp h1] with x hx hmem
          have hpos_x : (0 : ℝ) < x :=
            lt_of_le_of_lt (unitInterval.nonneg _) (Subtype.coe_lt_coe.mpr hmem)
          exact (ENNReal.ofReal_pos.mpr hpos_x).ne' (hx hmem)
        rw [ae_iff] at hae
        simp only [not_not] at hae
        exact hu.ne' hae

/-- One-step deterministic Kingman map: `(1 - b) * sizeBiased(u) + b * Q`. -/
def kingmanStep (b : Fitness) (Q u : FitnessLaw) : FitnessLaw :=
  ProbabilityMeasure.convexComb
    (a := ENNReal.ofReal (1 - (b : ℝ))) (b := ENNReal.ofReal (b : ℝ))
    (by
      rw [← ENNReal.ofReal_add (unitInterval.one_sub_nonneg b) (unitInterval.nonneg b),
        sub_add_cancel, ENNReal.ofReal_one])
    (sizeBiased u) Q

lemma kingmanStep_def (b : Fitness) (Q u : FitnessLaw) :
    kingmanStep b Q u = ProbabilityMeasure.convexComb
      (a := ENNReal.ofReal (1 - (b : ℝ))) (b := ENNReal.ofReal (b : ℝ))
      (by
        rw [← ENNReal.ofReal_add (unitInterval.one_sub_nonneg b) (unitInterval.nonneg b),
          sub_add_cancel, ENNReal.ofReal_one])
      (sizeBiased u) Q := rfl

@[simp, grind =]
lemma coe_kingmanStep (b : Fitness) (Q u : FitnessLaw) :
    (kingmanStep b Q u : Measure Fitness) =
      ENNReal.ofReal (1 - (b : ℝ)) • (sizeBiased u : Measure Fitness) +
        ENNReal.ofReal (b : ℝ) • (Q : Measure Fitness) :=
  ProbabilityMeasure.toMeasure_convexComb _ _ _

@[simp]
lemma kingmanStep_apply (b : Fitness) (Q u : FitnessLaw) (s : Set Fitness) :
    kingmanStep b Q u s =
      unitInterval.toNNReal (σ b) * sizeBiased u s + unitInterval.toNNReal b * Q s := by
  simp only [kingmanStep, ProbabilityMeasure.convexComb_apply]
  congr 1
  · congr 1
    apply NNReal.coe_injective
    calc (((ENNReal.ofReal (1 - (b : ℝ))).toNNReal : ℝ≥0) : ℝ)
        = (ENNReal.ofReal (1 - (b : ℝ))).toReal := rfl
      _ = 1 - (b : ℝ) := ENNReal.toReal_ofReal (unitInterval.one_sub_nonneg b)
      _ = (unitInterval.toNNReal (σ b) : ℝ) := rfl
  · congr 1
    apply NNReal.coe_injective
    calc (((ENNReal.ofReal (b : ℝ)).toNNReal : ℝ≥0) : ℝ)
        = (ENNReal.ofReal (b : ℝ)).toReal := rfl
      _ = (b : ℝ) := ENNReal.toReal_ofReal (unitInterval.nonneg b)
      _ = (unitInterval.toNNReal b : ℝ) := rfl

@[simp]
lemma kingmanStep_one (Q u : FitnessLaw) : kingmanStep 1 Q u = Q := by
  apply ProbabilityMeasure.toMeasure_injective
  simp

lemma kingmanStep_zero (Q u : FitnessLaw) : kingmanStep 0 Q u = sizeBiased u := by
  apply ProbabilityMeasure.toMeasure_injective
  simp

lemma continuous_sizeBiased_on_pos :
    ContinuousOn sizeBiased {u : FitnessLaw | 0 < meanFitness u} := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral.mpr fun f ↦ ?_
  have h1 : (fun u : {u : FitnessLaw | 0 < meanFitness u} ↦
      ∫ x, f x ∂((({u : FitnessLaw | 0 < meanFitness u}.domRestrict sizeBiased u :
        FitnessLaw) : Measure Fitness))) =
      fun u : {u : FitnessLaw | 0 < meanFitness u} ↦
        (meanFitness u.1)⁻¹ * ∫ x, (x : ℝ) * f x ∂(u.1 : Measure Fitness) := by
    ext u
    rw [Set.domRestrict_apply, integral_sizeBiased u.2, smul_eq_mul]
    rfl
  rw [h1]
  refine (continuous_meanFitness.comp continuous_subtype_val).inv₀ (fun u ↦ u.2.ne') |>.mul ?_
  let g : C(Fitness, ℝ) := ⟨fun x ↦ (x : ℝ) * f x, continuous_coe_fitness.mul f.continuous⟩
  exact (ProbabilityMeasure.continuous_integral_continuousMap g).comp
    (continuous_subtype_val : Continuous fun u : {u : FitnessLaw | 0 < meanFitness u} ↦ u.1)

@[fun_prop]
lemma measurable_sizeBiased : Measurable sizeBiased := by
  classical
  let U : Set FitnessLaw := {u : FitnessLaw | 0 < meanFitness u}
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_meanFitness
  have hcont_sub : Continuous (U.domRestrict sizeBiased) :=
    continuousOn_iff_continuous_domRestrict.mp continuous_sizeBiased_on_pos
  have hmeas_sub : Measurable (U.domRestrict sizeBiased) := hcont_sub.measurable
  intro s hs
  have hpre : sizeBiased ⁻¹' s =
      (Subtype.val '' ((U.domRestrict sizeBiased) ⁻¹' s)) ∪
        (if diracLaw 0 ∈ s then {diracLaw 0} else ∅) := by
    ext u
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_image, Subtype.exists,
      Set.domRestrict_apply]
    by_cases hu : u ∈ U
    · constructor
      · intro hsu; exact Or.inl ⟨u, hu, hsu, rfl⟩
      · rintro (⟨v, hv, hsv, rfl⟩ | hdirac)
        · exact hsv
        · split_ifs at hdirac
          · have hu0 : u = diracLaw 0 := by simpa using hdirac
            exfalso
            have hu' : 0 < meanFitness u := hu
            rw [hu0, meanFitness_diracLaw] at hu'
            simp at hu'
          · simp at hdirac
    · have hu0 : u = diracLaw 0 := by
        rw [Set.mem_ofPred_eq, not_lt] at hu
        exact (meanFitness_eq_zero_iff u).mp (le_antisymm hu (meanFitness_nonneg u))
      subst hu0
      simp only [sizeBiased_diracLaw_zero]
      constructor
      · intro hs0
        refine Or.inr ?_
        simp [hs0]
      · rintro (⟨v, hv, _, hv0⟩ | hdirac)
        · exfalso; have hv' : 0 < meanFitness v := hv
          rw [hv0, meanFitness_diracLaw] at hv'; simp at hv'
        · split_ifs at hdirac with hmem
          · exact hmem
          · simp at hdirac
  rw [hpre]
  refine MeasurableSet.union ?_ ?_
  · exact hU_open.isOpenEmbedding_subtypeVal.measurableEmbedding.measurableSet_image.mpr
      (hmeas_sub hs)
  · split_ifs
    · exact measurableSet_singleton _
    · exact MeasurableSet.empty

@[fun_prop]
lemma measurable_kingmanStep :
    Measurable (fun p : Fitness × FitnessLaw × FitnessLaw ↦ kingmanStep p.1 p.2.1 p.2.2) := by
  refine ProbabilityMeasure.measurable_iff_forall_measurableSet_apply.mpr fun s hs ↦ ?_
  have hfn : (fun p : Fitness × FitnessLaw × FitnessLaw ↦
      ((kingmanStep p.1 p.2.1 p.2.2 : FitnessLaw) : Measure Fitness) s) =
      fun p ↦ ENNReal.ofReal (1 - (p.1 : ℝ)) * (sizeBiased p.2.2 : Measure Fitness) s +
        ENNReal.ofReal (p.1 : ℝ) * (p.2.1 : Measure Fitness) s := by
    ext p
    simp [coe_kingmanStep]
  rw [hfn]
  have hp1 : Measurable fun p : Fitness × FitnessLaw × FitnessLaw ↦ (p.1 : ℝ) :=
    measurable_coe_fitness.comp measurable_fst
  have h1 : Measurable fun p : Fitness × FitnessLaw × FitnessLaw ↦
      ENNReal.ofReal (1 - (p.1 : ℝ)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.sub hp1)
  have h2 : Measurable fun p : Fitness × FitnessLaw × FitnessLaw ↦
      (sizeBiased p.2.2 : Measure Fitness) s :=
    (Measure.measurable_coe hs).comp (measurable_subtype_coe.comp
      (measurable_sizeBiased.comp (measurable_snd.comp measurable_snd)))
  have h3 : Measurable fun p : Fitness × FitnessLaw × FitnessLaw ↦
      ENNReal.ofReal (p.1 : ℝ) :=
    ENNReal.measurable_ofReal.comp hp1
  have h4 : Measurable fun p : Fitness × FitnessLaw × FitnessLaw ↦
      (p.2.1 : Measure Fitness) s :=
    (Measure.measurable_coe hs).comp (measurable_subtype_coe.comp
      (measurable_fst.comp measurable_snd))
  exact (h1.mul h2).add (h3.mul h4)

lemma supSupport_kingmanStep (b : Fitness) (Q u : FitnessLaw) (hb : b < 1) :
    supSupport (kingmanStep b Q u) =
      if b = 0 then supSupport u else max (supSupport u) (supSupport Q) := by
  have hb1 : 0 < 1 - (b : ℝ) := sub_pos.mpr (unitInterval.coe_lt_one.mpr hb)
  have hpos1 : (0 : ℝ≥0∞) < ENNReal.ofReal (1 - (b : ℝ)) := ENNReal.ofReal_pos.mpr hb1
  split_ifs with hb0
  · subst hb0
    rw [kingmanStep_zero, supSupport_sizeBiased]
  · have hpos2 : (0 : ℝ≥0∞) < ENNReal.ofReal (b : ℝ) :=
      ENNReal.ofReal_pos.mpr (unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hb0))
    apply le_antisymm
    · rw [supSupport_le_iff, coe_kingmanStep]
      have h1 : (sizeBiased u : Measure Fitness) (Set.Ioi (max (supSupport u) (supSupport Q))) =
          0 := by
        rw [← supSupport_le_iff, supSupport_sizeBiased]
        exact le_max_left _ _
      have h2 : (Q : Measure Fitness) (Set.Ioi (max (supSupport u) (supSupport Q))) = 0 := by
        rw [← supSupport_le_iff]
        exact le_max_right _ _
      simp [h1, h2]
    · apply max_le
      · rw [← supSupport_sizeBiased u]
        by_contra hlt
        rw [not_le] at hlt
        have hs := measure_Ioi_pos_of_lt_supSupport hlt
        have hzero : (kingmanStep b Q u : Measure Fitness)
            (Set.Ioi (supSupport (kingmanStep b Q u))) = 0 :=
          measure_Ioi_supSupport_eq_zero _
        rw [coe_kingmanStep, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
          add_eq_zero] at hzero
        exact (ENNReal.mul_pos hpos1.ne' hs.ne').ne' hzero.1
      · by_contra hlt
        rw [not_le] at hlt
        have hs := measure_Ioi_pos_of_lt_supSupport hlt
        have hzero : (kingmanStep b Q u : Measure Fitness)
            (Set.Ioi (supSupport (kingmanStep b Q u))) = 0 :=
          measure_Ioi_supSupport_eq_zero _
        rw [coe_kingmanStep, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
          add_eq_zero] at hzero
        exact (ENNReal.mul_pos hpos2.ne' hs.ne').ne' hzero.2

/-- Moment `m_k = ∫ x^k u(dx)` of order `k` for a fitness distribution `u`. -/
def moment (k : ℕ) (u : FitnessLaw) : ℝ :=
  ∫ x : Fitness, (x : ℝ) ^ k ∂(u : Measure Fitness)

lemma moment_def (k : ℕ) (u : FitnessLaw) :
    moment k u = ∫ x : Fitness, (x : ℝ) ^ k ∂(u : Measure Fitness) := rfl

@[simp]
lemma moment_zero (u : FitnessLaw) : moment 0 u = 1 := by
  simp [moment]

@[simp]
lemma moment_one (u : FitnessLaw) : moment 1 u = meanFitness u := by
  simp [moment, meanFitness]

lemma continuous_pow_fitness (k : ℕ) : Continuous (fun x : Fitness ↦ (x : ℝ) ^ k) :=
  continuous_coe_fitness.pow k

lemma integrable_pow_fitness (k : ℕ) (u : FitnessLaw) :
    Integrable (fun x : Fitness ↦ (x : ℝ) ^ k) (u : Measure Fitness) :=
  ⟨(continuous_pow_fitness k).aestronglyMeasurable,
    HasFiniteIntegral.of_bounded (C := 1) (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg x.2.1 _)]
      exact pow_le_one₀ x.2.1 x.2.2)⟩

lemma moment_nonneg (k : ℕ) (u : FitnessLaw) : 0 ≤ moment k u :=
  integral_nonneg fun x ↦ pow_nonneg x.2.1 _

lemma moment_le_one (k : ℕ) (u : FitnessLaw) : moment k u ≤ 1 := by
  calc moment k u
      = ∫ x : Fitness, (x : ℝ) ^ k ∂(u : Measure Fitness) := rfl
    _ ≤ ∫ _ : Fitness, (1 : ℝ) ∂(u : Measure Fitness) :=
        integral_mono (integrable_pow_fitness k u) (integrable_const 1)
          fun x ↦ pow_le_one₀ x.2.1 x.2.2
    _ = 1 := by simp

lemma moment_antitone (u : FitnessLaw) : Antitone (fun k ↦ moment k u) := by
  intro j k hjk
  refine integral_mono (integrable_pow_fitness k u) (integrable_pow_fitness j u) fun x ↦ ?_
  exact pow_le_pow_of_le_one x.2.1 x.2.2 hjk

lemma moment_pos_iff (k : ℕ) (hk : 0 < k) (u : FitnessLaw) :
    0 < moment k u ↔ u ≠ diracLaw 0 := by
  by_cases hu : u = diracLaw 0
  · subst hu
    simp [moment, hk.ne']
  · refine iff_of_true ?_ hu
    have h1 : 0 < meanFitness u := (meanFitness_pos_iff u).mpr hu
    have hae : ¬ (fun x : Fitness ↦ (x : ℝ) ^ k) =ᵐ[(u : Measure Fitness)] 0 := by
      intro hae0
      have h0 : (u : Measure Fitness) {x : Fitness | x ≠ 0} = 0 := by
        have hsub : {x : Fitness | x ≠ 0} ⊆ {x : Fitness | ¬ (x : ℝ) ^ k = 0} := by
          intro x hx hpow
          exact hx (Subtype.ext (pow_eq_zero_iff hk.ne' |>.mp hpow))
        exact MeasureTheory.measure_mono_null hsub (ae_iff.mp hae0)
      have hm0 : meanFitness u = 0 := by
        rw [meanFitness_eq_zero_iff]
        apply ProbabilityMeasure.toMeasure_injective
        have hzero : ∀ s : Set Fitness, MeasurableSet s → (0 : Fitness) ∉ s →
            (u : Measure Fitness) s = 0 := fun s _ h0s ↦
          (MeasureTheory.measure_mono_null · h0) fun x hx hxeq ↦ h0s (hxeq ▸ hx)
        have hu' := Measure.eq_smul_dirac_of_forall_notMem (u : Measure Fitness) 0 hzero
        simpa using hu'
      exact h1.ne' hm0
    have hnn : 0 ≤ moment k u := moment_nonneg k u
    refine lt_of_le_of_ne hnn fun hzero ↦ hae ?_
    exact (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun x ↦ pow_nonneg x.2.1 _)
      (integrable_pow_fitness k u)).mp hzero.symm

lemma lintegral_pow_fitness_eq (k : ℕ) (u : FitnessLaw) :
    ∫⁻ x : Fitness, ((unitInterval.toNNReal x ^ k : ℝ≥0) : ℝ≥0∞) ∂(u : Measure Fitness) =
      ENNReal.ofReal (moment k u) := by
  have h1 : (fun x : Fitness ↦ ((unitInterval.toNNReal x ^ k : ℝ≥0) : ℝ≥0∞)) =
      fun x : Fitness ↦ ENNReal.ofReal ((x : ℝ) ^ k) := by
    ext x
    rw [ENNReal.ofReal_eq_coe_nnreal (pow_nonneg x.2.1 _)]
    rfl
  rw [h1, moment_def, ← ofReal_integral_eq_lintegral_ofReal (integrable_pow_fitness k u)
    (Eventually.of_forall fun x ↦ pow_nonneg x.2.1 _)]

lemma lintegral_pow_fitness_ne_top (k : ℕ) (u : FitnessLaw) :
    (∫⁻ x : Fitness, ((unitInterval.toNNReal x ^ k : ℝ≥0) : ℝ≥0∞)
      ∂(u : Measure Fitness)) ≠ ⊤ := by
  rw [lintegral_pow_fitness_eq]
  exact ENNReal.ofReal_ne_top

lemma lintegral_pow_fitness_pos {k : ℕ} {u : FitnessLaw} (h : moment k u ≠ 0) :
    0 < ∫⁻ x : Fitness, ((unitInterval.toNNReal x ^ k : ℝ≥0) : ℝ≥0∞)
      ∂(u : Measure Fitness) := by
  rw [lintegral_pow_fitness_eq]
  exact ENNReal.ofReal_pos.mpr (lt_of_le_of_ne (moment_nonneg k u) h.symm)

/-- Power-tilted distribution `u^k(dx) := x^k u(dx) / ∫ y^k u(dy)` (with `u^0 = u`, and `u^k = δ₀`
when `u = δ₀` and `k ≥ 1`). -/
def powerTiltedLaw (k : ℕ) (u : FitnessLaw) : FitnessLaw :=
  if h : moment k u = 0 then diracLaw 0
  else ⟨(u : Measure Fitness).weighted (fun x ↦ unitInterval.toNNReal x ^ k),
    Measure.isProbabilityMeasure_weighted (lintegral_pow_fitness_pos h)
      (lintegral_pow_fitness_ne_top k u)⟩

lemma powerTiltedLaw_def (k : ℕ) (u : FitnessLaw) :
    powerTiltedLaw k u =
      if h : moment k u = 0 then diracLaw 0
      else ⟨(u : Measure Fitness).weighted (fun x ↦ unitInterval.toNNReal x ^ k),
        Measure.isProbabilityMeasure_weighted (lintegral_pow_fitness_pos h)
          (lintegral_pow_fitness_ne_top k u)⟩ := rfl

@[simp, grind =]
lemma powerTiltedLaw_zero (u : FitnessLaw) : powerTiltedLaw 0 u = u := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [powerTiltedLaw, moment_zero, one_ne_zero, ↓reduceDIte, pow_zero,
    ProbabilityMeasure.coe_mk]
  exact Measure.weighted_one (u : Measure Fitness)

@[simp, grind =]
lemma powerTiltedLaw_one (u : FitnessLaw) : powerTiltedLaw 1 u = sizeBiased u := by
  apply ProbabilityMeasure.toMeasure_injective
  by_cases h : meanFitness u = 0
  · simp [powerTiltedLaw, sizeBiased, h]
  · simp [powerTiltedLaw, sizeBiased, h, pow_one]

@[simp, grind =]
lemma powerTiltedLaw_diracLaw_zero (k : ℕ) : powerTiltedLaw k (diracLaw 0) = diracLaw 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hm : moment k (diracLaw 0) = 0 := by simp [moment, hk.ne']
    simp [powerTiltedLaw, hm]

lemma coe_powerTiltedLaw_of_pos {k : ℕ} {u : FitnessLaw} (hk : 0 < moment k u) :
    (powerTiltedLaw k u : Measure Fitness) =
      (u : Measure Fitness).weighted fun x ↦ unitInterval.toNNReal x ^ k := by
  simp [powerTiltedLaw, hk.ne']

lemma integral_powerTiltedLaw {k : ℕ} {u : FitnessLaw} (hk : 0 < moment k u)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : Fitness → E) :
    ∫ x, g x ∂(powerTiltedLaw k u : Measure Fitness) =
      (moment k u)⁻¹ • ∫ x, ((x : ℝ) ^ k) • g x ∂(u : Measure Fitness) := by
  have hlin : ∫⁻ x : Fitness, ((unitInterval.toNNReal x ^ k : ℝ≥0) : ℝ≥0∞)
      ∂(u : Measure Fitness) = ENNReal.ofReal (moment k u) := lintegral_pow_fitness_eq k u
  rw [coe_powerTiltedLaw_of_pos hk,
    Measure.integral_weighted (by fun_prop), hlin,
    ENNReal.toReal_ofReal hk.le]
  rfl

lemma sizeBiased_powerTiltedLaw (k : ℕ) (u : FitnessLaw) :
    sizeBiased (powerTiltedLaw k u) = powerTiltedLaw (k + 1) u := by
  by_cases hu : u = diracLaw 0
  · subst hu; simp
  · have hm_k : 0 < moment k u := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · exact (moment_pos_iff k hk u).mpr hu
    have hm_k1 : 0 < moment (k + 1) u := (moment_pos_iff (k + 1) (Nat.succ_pos _) u).mpr hu
    have hmean : meanFitness (powerTiltedLaw k u) = moment (k + 1) u / moment k u := by
      rw [meanFitness_def, integral_powerTiltedLaw hm_k, smul_eq_mul, inv_mul_eq_div, moment_def]
      rfl
    have hmean_pos : 0 < meanFitness (powerTiltedLaw k u) := by
      rw [hmean]; exact div_pos hm_k1 hm_k
    apply ProbabilityMeasure.toMeasure_injective
    rw [coe_sizeBiased_of_pos hmean_pos, coe_powerTiltedLaw_of_pos hm_k1,
      coe_powerTiltedLaw_of_pos hm_k]
    have hlin : ∫⁻ x : Fitness, ((unitInterval.toNNReal x ^ k : ℝ≥0) : ℝ≥0∞)
        ∂(u : Measure Fitness) = ENNReal.ofReal (moment k u) := lintegral_pow_fitness_eq k u
    have hw := Measure.weighted_weighted (μ := (u : Measure Fitness))
      (w := fun x : Fitness ↦ unitInterval.toNNReal x ^ k)
      (v := unitInterval.toNNReal) (by fun_prop)
      (by rw [hlin]; exact ENNReal.ofReal_pos.mpr hm_k)
      (by rw [hlin]; exact ENNReal.ofReal_ne_top)
    rw [hw]
    simp [pow_succ]

lemma coe_powerTiltedLaw_eq_withDensity {k : ℕ} {u : FitnessLaw} (hk : 0 < moment k u) :
    (powerTiltedLaw k u : Measure Fitness) =
      (u : Measure Fitness).withDensity fun x ↦ ENNReal.ofReal ((x : ℝ) ^ k / moment k u) := by
  have hlin : ∫⁻ x : Fitness, ((unitInterval.toNNReal x ^ k : ℝ≥0) : ℝ≥0∞)
      ∂(u : Measure Fitness) = ENNReal.ofReal (moment k u) := lintegral_pow_fitness_eq k u
  rw [coe_powerTiltedLaw_of_pos hk,
    Measure.weighted_eq_withDensity _ (by fun_prop), hlin]
  refine withDensity_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hk.le), ENNReal.ofReal_inv_of_pos hk,
    ENNReal.ofReal_eq_coe_nnreal (pow_nonneg x.2.1 _)]
  rfl

/-- Deterministic forward sequence `(P_n)_{n ≥ 0}` in Kingman's model with mutation sequence `b`
and initial law `P₀`. -/
def forwardSeq (b : ℕ → Fitness) (Q P₀ : FitnessLaw) : ℕ → FitnessLaw
  | 0 => P₀
  | n + 1 => kingmanStep (b (n + 1)) Q (forwardSeq b Q P₀ n)

lemma forwardSeq_zero (b : ℕ → Fitness) (Q P₀ : FitnessLaw) : forwardSeq b Q P₀ 0 = P₀ := rfl

lemma forwardSeq_succ (b : ℕ → Fitness) (Q P₀ : FitnessLaw) (n : ℕ) :
    forwardSeq b Q P₀ (n + 1) = kingmanStep (b (n + 1)) Q (forwardSeq b Q P₀ n) := rfl

lemma meanFitness_forwardSeq_pos (b : ℕ → Fitness) (Q P₀ : FitnessLaw)
    (hQ : Q ≠ diracLaw 0) (hP₀ : P₀ ≠ diracLaw 0) (hb : ∀ n, b n < 1) (k : ℕ) :
    0 < meanFitness (forwardSeq b Q P₀ k) := by
  rw [meanFitness_pos_iff]
  induction k with
  | zero => exact hP₀
  | succ k ih =>
      rw [forwardSeq_succ]
      intro h0
      by_cases hbk : b (k + 1) = 0
      · rw [hbk, kingmanStep_zero] at h0
        have hsup := congrArg supSupport h0
        rw [supSupport_sizeBiased, supSupport_diracLaw, supSupport_eq_zero_iff] at hsup
        exact ih hsup
      · have hQ0 : Q = diracLaw 0 := by
          rw [← supSupport_eq_zero_iff]
          have hsup := congrArg supSupport h0
          rw [supSupport_kingmanStep _ _ _ (hb (k + 1)), supSupport_diracLaw,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hbk)] at hsup
          exact le_antisymm (le_trans (le_max_right _ _) hsup.le) bot_le
        exact hQ hQ0

private lemma withDensity_pow_step (μ : Measure Fitness) (c : ℝ≥0∞) (n : ℕ) :
    (c • (μ.withDensity fun x ↦ ENNReal.ofReal ((x : ℝ) ^ n))).withDensity
        (fun x ↦ ENNReal.ofReal (x : ℝ)) =
      c • (μ.withDensity fun x ↦ ENNReal.ofReal ((x : ℝ) ^ (n + 1))) := by
  rw [withDensity_smul_measure]
  congr 1
  have hm1 : Measurable (fun x : Fitness ↦ ENNReal.ofReal ((x : ℝ) ^ n)) :=
    ENNReal.measurable_ofReal.comp (continuous_pow_fitness n).measurable
  have hm2 : Measurable (fun x : Fitness ↦ ENNReal.ofReal (x : ℝ)) :=
    ENNReal.measurable_ofReal.comp measurable_coe_fitness
  rw [← withDensity_mul μ hm1 hm2]
  refine withDensity_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (pow_nonneg x.2.1 _), pow_succ]

private lemma withDensity_finsetSum {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (f : α → ℝ≥0∞) :
    (∑ j ∈ s, μ j).withDensity f = ∑ j ∈ s, (μ j).withDensity f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, withDensity_add_measure, ih, Finset.sum_insert ha]

lemma forwardSeq_expansion (b : ℕ → Fitness) (Q P₀ : FitnessLaw)
    (hQ : Q ≠ diracLaw 0) (hP₀ : P₀ ≠ diracLaw 0) (hb : ∀ n, b n < 1) (n : ℕ) :
    (forwardSeq b Q P₀ n : Measure Fitness) =
      (∏ l ∈ Finset.range n,
        ENNReal.ofReal ((1 - (b (l + 1) : ℝ)) / meanFitness (forwardSeq b Q P₀ l))) •
          ((P₀ : Measure Fitness).withDensity fun x ↦ ENNReal.ofReal ((x : ℝ) ^ n)) +
      ∑ j ∈ Finset.Icc 1 n,
        ((∏ l ∈ Finset.Ico j n,
          ENNReal.ofReal ((1 - (b (l + 1) : ℝ)) / meanFitness (forwardSeq b Q P₀ l))) *
          ENNReal.ofReal ((b j : ℝ) * moment (n - j) Q)) •
            (powerTiltedLaw (n - j) Q : Measure Fitness) := by
  have hmean_pos := meanFitness_forwardSeq_pos b Q P₀ hQ hP₀ hb
  induction n with
  | zero =>
      simp [forwardSeq_zero]
  | succ n ih =>
      rw [forwardSeq_succ, coe_kingmanStep, coe_sizeBiased_eq_withDensity (hmean_pos n)]
      have hdiv : (fun x : Fitness ↦
          ENNReal.ofReal ((x : ℝ) / meanFitness (forwardSeq b Q P₀ n))) =
          fun x : Fitness ↦ ENNReal.ofReal ((meanFitness (forwardSeq b Q P₀ n))⁻¹) *
            ENNReal.ofReal (x : ℝ) := by
        ext x
        rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr (hmean_pos n).le)]
      have hwd : (forwardSeq b Q P₀ n : Measure Fitness).withDensity
          (fun x ↦ ENNReal.ofReal ((x : ℝ) / meanFitness (forwardSeq b Q P₀ n))) =
          ENNReal.ofReal ((meanFitness (forwardSeq b Q P₀ n))⁻¹) •
            ((forwardSeq b Q P₀ n : Measure Fitness).withDensity
              fun x ↦ ENNReal.ofReal (x : ℝ)) := by
        rw [hdiv]
        exact withDensity_smul' _ _ ENNReal.ofReal_ne_top
      rw [hwd, smul_smul, ← ENNReal.ofReal_mul (unitInterval.one_sub_nonneg _), ← div_eq_mul_inv]
      rw [ih]
      set c := ENNReal.ofReal ((1 - (b (n + 1) : ℝ)) / meanFitness (forwardSeq b Q P₀ n))
      rw [withDensity_add_measure, withDensity_finsetSum, smul_add, Finset.smul_sum]
      have hP0_term :
          c • ((∏ l ∈ Finset.range n,
            ENNReal.ofReal ((1 - (b (l + 1) : ℝ)) / meanFitness (forwardSeq b Q P₀ l))) •
              ((P₀ : Measure Fitness).withDensity fun x ↦
                ENNReal.ofReal ((x : ℝ) ^ n))).withDensity
              (fun x ↦ ENNReal.ofReal (x : ℝ)) =
            (∏ l ∈ Finset.range (n + 1),
              ENNReal.ofReal ((1 - (b (l + 1) : ℝ)) / meanFitness (forwardSeq b Q P₀ l))) •
                ((P₀ : Measure Fitness).withDensity fun x ↦
                  ENNReal.ofReal ((x : ℝ) ^ (n + 1))) := by
        rw [withDensity_pow_step, smul_smul, Finset.prod_range_succ, mul_comm c]
      rw [hP0_term]
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), Nat.sub_self, moment_zero, mul_one,
        powerTiltedLaw_zero, Finset.Ico_self, Finset.prod_empty, one_mul, add_assoc]
      congr 1
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ n := (Finset.mem_Icc.mp hj).2
      have hnj_eq : n + 1 - j = n - j + 1 := by omega
      rw [hnj_eq]
      have hm_nj : 0 < moment (n - j) Q := by
        rcases Nat.eq_zero_or_pos (n - j) with h0 | hk
        · rw [h0, moment_zero]; exact zero_lt_one
        · exact (moment_pos_iff (n - j) hk Q).mpr hQ
      have hm_nj1 : 0 < moment (n - j + 1) Q :=
        (moment_pos_iff (n - j + 1) (Nat.succ_pos _) Q).mpr hQ
      have hwd_Q :
          (powerTiltedLaw (n - j) Q : Measure Fitness).withDensity
            (fun x ↦ ENNReal.ofReal (x : ℝ)) =
            ENNReal.ofReal (moment (n - j + 1) Q / moment (n - j) Q) •
              (powerTiltedLaw (n - j + 1) Q : Measure Fitness) := by
        rw [coe_powerTiltedLaw_eq_withDensity hm_nj, coe_powerTiltedLaw_eq_withDensity hm_nj1]
        have hm1 : Measurable (fun x : Fitness ↦
            ENNReal.ofReal ((x : ℝ) ^ (n - j) / moment (n - j) Q)) :=
          ENNReal.measurable_ofReal.comp ((continuous_pow_fitness (n - j)).measurable.div_const _)
        have hm2 : Measurable (fun x : Fitness ↦ ENNReal.ofReal (x : ℝ)) :=
          ENNReal.measurable_ofReal.comp measurable_coe_fitness
        rw [← withDensity_mul (Q : Measure Fitness) hm1 hm2,
          ← withDensity_smul' (ENNReal.ofReal (moment (n - j + 1) Q / moment (n - j) Q))
            (fun x : Fitness ↦ ENNReal.ofReal ((x : ℝ) ^ (n - j + 1) / moment (n - j + 1) Q))
            ENNReal.ofReal_ne_top]
        refine withDensity_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
        rw [← ENNReal.ofReal_mul (div_nonneg (pow_nonneg x.2.1 _) hm_nj.le),
          ← ENNReal.ofReal_mul (div_nonneg hm_nj1.le hm_nj.le)]
        congr 1
        have hne0 : moment (n - j) Q ≠ 0 := hm_nj.ne'
        field_simp [hne0]
        rw [pow_succ]
      rw [withDensity_smul_measure, smul_smul, hwd_Q, smul_smul,
        Finset.prod_Ico_succ_top hj_le]
      congr 1
      calc c * ((∏ l ∈ Finset.Ico j n,
              ENNReal.ofReal ((1 - (b (l + 1) : ℝ)) / meanFitness (forwardSeq b Q P₀ l))) *
            ENNReal.ofReal ((b j : ℝ) * moment (n - j) Q)) *
            ENNReal.ofReal (moment (n - j + 1) Q / moment (n - j) Q)
          = (∏ l ∈ Finset.Ico j n,
              ENNReal.ofReal ((1 - (b (l + 1) : ℝ)) / meanFitness (forwardSeq b Q P₀ l))) *
            c *
            (ENNReal.ofReal (moment (n - j + 1) Q / moment (n - j) Q) *
              ENNReal.ofReal ((b j : ℝ) * moment (n - j) Q)) := by ac_rfl
        _ = (∏ l ∈ Finset.Ico j n,
              ENNReal.ofReal ((1 - (b (l + 1) : ℝ)) / meanFitness (forwardSeq b Q P₀ l))) *
            c *
            ENNReal.ofReal ((b j : ℝ) * moment (n - j + 1) Q) := by
            congr 1
            rw [← ENNReal.ofReal_mul (div_nonneg hm_nj1.le hm_nj.le)]
            congr 1
            field_simp [hm_nj.ne']

/-- Cumulative distribution function `D_u(x) := u([0, x])` on `[0, 1]`. -/
def distFunc (u : FitnessLaw) (x : Fitness) : ℝ :=
  (u : Measure Fitness).real (Set.Iic x)

lemma distFunc_def (u : FitnessLaw) (x : Fitness) :
    distFunc u x = (u : Measure Fitness).real (Set.Iic x) := rfl

lemma distFunc_nonneg (u : FitnessLaw) (x : Fitness) : 0 ≤ distFunc u x :=
  measureReal_nonneg

lemma distFunc_le_one (u : FitnessLaw) (x : Fitness) : distFunc u x ≤ 1 :=
  measureReal_le_one

lemma distFunc_one (u : FitnessLaw) : distFunc u 1 = 1 := by
  rw [distFunc_def]
  have hIic : Set.Iic (1 : Fitness) = Set.univ := by ext y; simp [unitInterval.le_one']
  rw [hIic]
  simp [Measure.real]

lemma distFunc_monotone (u : FitnessLaw) : Monotone (distFunc u) :=
  fun _ _ hxy ↦ measureReal_mono (Set.Iic_subset_Iic.mpr hxy)

lemma isProbabilityMeasure_upperTruncate (u : FitnessLaw) (a : Fitness) :
    IsProbabilityMeasure
      ((u : Measure Fitness).restrict (Set.Iio a) +
        ((u : Measure Fitness) (Set.Ici a)) • Measure.dirac a) := by
  refine ⟨?_⟩
  rw [add_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_of_mem (Set.mem_univ a), Pi.one_apply, mul_one]
  have hdisj : Disjoint (Set.Iio a) (Set.Ici a) := Set.Iio_disjoint_Ici le_rfl
  have hunion : Set.Iio a ∪ Set.Ici a = Set.univ := Set.Iio_union_Ici
  rw [← measure_union hdisj measurableSet_Ici, hunion, measure_univ]

/-- Upper truncation `u^a := u|_{[0, a)} + u([a, 1]) δ_a`. -/
def upperTruncate (u : FitnessLaw) (a : Fitness) : FitnessLaw :=
  ⟨(u : Measure Fitness).restrict (Set.Iio a) +
      ((u : Measure Fitness) (Set.Ici a)) • Measure.dirac a,
    isProbabilityMeasure_upperTruncate u a⟩

lemma upperTruncate_def (u : FitnessLaw) (a : Fitness) :
    upperTruncate u a =
      ⟨(u : Measure Fitness).restrict (Set.Iio a) +
          ((u : Measure Fitness) (Set.Ici a)) • Measure.dirac a,
        isProbabilityMeasure_upperTruncate u a⟩ := rfl

@[simp, grind =]
lemma coe_upperTruncate (u : FitnessLaw) (a : Fitness) :
    (upperTruncate u a : Measure Fitness) =
      (u : Measure Fitness).restrict (Set.Iio a) +
        ((u : Measure Fitness) (Set.Ici a)) • Measure.dirac a := rfl

lemma supSupport_upperTruncate (u : FitnessLaw) {a : Fitness} (ha : a ≤ supSupport u) :
    supSupport (upperTruncate u a) = a := by
  apply le_antisymm
  · rw [supSupport_le_iff, coe_upperTruncate, add_apply,
      Measure.restrict_apply measurableSet_Ioi]
    have h1 : Set.Ioi a ∩ Set.Iio a = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Iio, Set.mem_empty_iff_false,
        iff_false, not_and, not_lt]; exact le_of_lt
    have h2 : a ∉ Set.Ioi a := fun h ↦ lt_irrefl a h
    simp [h1, h2]
  · by_contra hlt
    rw [not_le] at hlt
    obtain ⟨y, hy_gt, hy_lt⟩ := exists_between hlt
    have hu_pos : 0 < (u : Measure Fitness) (Set.Ici y) :=
      measure_Ici_pos_of_lt_supSupport (hy_lt.trans_le ha)
    have hsplit : (upperTruncate u a : Measure Fitness) (Set.Ici y) =
        (u : Measure Fitness) (Set.Ici y) := by
      rw [coe_upperTruncate, add_apply, Measure.restrict_apply measurableSet_Ici,
        smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Ici,
        Set.indicator_of_mem (Set.mem_Ici.mpr hy_lt.le), Pi.one_apply, mul_one]
      have hdisj : Disjoint (Set.Ici y ∩ Set.Iio a) (Set.Ici a) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h1.2 h2
      have hunion : (Set.Ici y ∩ Set.Iio a) ∪ Set.Ici a = Set.Ici y := by
        ext z
        simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Ici, Set.mem_Iio]
        constructor
        · rintro (⟨hzy, _⟩ | hza)
          · exact hzy
          · exact hy_lt.le.trans hza
        · intro hzy
          rcases lt_or_ge z a with hltz | hgez
          · exact Or.inl ⟨hzy, hltz⟩
          · exact Or.inr hgez
      rw [← measure_union hdisj measurableSet_Ici, hunion]
    have hmem : y ∈ {z : Fitness | 0 < (upperTruncate u a : Measure Fitness) (Set.Ici z)} := by
      rw [Set.mem_ofPred_eq, hsplit]
      exact hu_pos
    exact not_le_of_gt hy_gt (le_csSup (OrderTop.bddAbove _) hmem)

/-- Random forward sequence `(P_n)_{n ≥ 0}` driven by random mutation probabilities `(β_n)_{n ≥ 0}`
with mutation law `Q` and initial law `P₀`. -/
def RandomForwardSeq {Ω : Type*} (β : ℕ → Ω → Fitness) (Q : FitnessLaw) (P₀ : Ω → FitnessLaw)
    (n : ℕ) (ω : Ω) : FitnessLaw :=
  forwardSeq (fun k ↦ β k ω) Q (P₀ ω) n

lemma RandomForwardSeq_def {Ω : Type*} (β : ℕ → Ω → Fitness) (Q : FitnessLaw)
    (P₀ : Ω → FitnessLaw) (n : ℕ) (ω : Ω) :
    RandomForwardSeq β Q P₀ n ω = forwardSeq (fun k ↦ β k ω) Q (P₀ ω) n := rfl

lemma RandomForwardSeq_zero {Ω : Type*} (β : ℕ → Ω → Fitness) (Q : FitnessLaw)
    (P₀ : Ω → FitnessLaw) (ω : Ω) :
    RandomForwardSeq β Q P₀ 0 ω = P₀ ω := rfl

lemma RandomForwardSeq_succ {Ω : Type*} (β : ℕ → Ω → Fitness) (Q : FitnessLaw)
    (P₀ : Ω → FitnessLaw) (n : ℕ) (ω : Ω) :
    RandomForwardSeq β Q P₀ (n + 1) ω =
      kingmanStep (β (n + 1) ω) Q (RandomForwardSeq β Q P₀ n ω) := rfl

/-- A random probability measure `ν : Ω → FitnessLaw` is an *invariant measure* for `(ℒ, Q)`
under `μ` (`Eq. (10)`) if `ν` is measurable, `β` has law `ℒ` and is independent of `ν`, and
`ν` has the same distribution as `(1 - β) sizeBiased(ν) + β Q`. -/
def IsInvariantMeasure {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ℒ : FitnessLaw) (Q : FitnessLaw) (ν : Ω → FitnessLaw) : Prop :=
  Measurable ν ∧
    ∃ (Ω' : Type*) (_ : MeasurableSpace Ω') (μ' : Measure Ω') (_ : IsProbabilityMeasure μ')
      (β' : Ω' → Fitness) (ν' : Ω' → FitnessLaw),
      Measurable β' ∧ Measurable ν' ∧
      μ'.map β' = (ℒ : Measure Fitness) ∧
      μ'.map ν' = μ.map ν ∧
      IndepFun β' ν' μ' ∧
      IdentDistrib ν' (fun ω ↦ kingmanStep (β' ω) Q (ν' ω)) μ' μ'

/-- Condensation at `h` occurs for a limiting law `ℐ` when `Q {h} = 0` and `ℐ {h} > 0` almost
surely (`Section 3.2`). -/
def HasCondensation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Q : FitnessLaw) (h : Fitness) (ℐ : Ω → FitnessLaw) : Prop :=
  (Q : Measure Fitness) {h} = 0 ∧ ∀ᵐ ω ∂μ, 0 < (ℐ ω : Measure Fitness) {h}

end Papers.arxiv_2001_07033
