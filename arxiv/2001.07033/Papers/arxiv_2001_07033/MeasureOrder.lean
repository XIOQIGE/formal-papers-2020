module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Linglong Yuan, "Kingman's model with random mutation probabilities: convergence and
condensation I", arXiv:2001.07033 (2020-01-20), https://arxiv.org/abs/2001.07033. Original
paper copyright (c) 2020 Linglong Yuan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2001_07033.Basic
public import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
public import TauCeti.Probability.StochasticOrder

import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Ext

/-!
# Measure Orderings, Monotone Componentwise TV Convergence, and Comparison Lemma

This module formalizes Section 4.1 and `Lemma 4` (Section 4.7) of
Linglong Yuan, *Kingman's model with random mutation probabilities: convergence and condensation I*
(`arXiv:2001.07033`).

## Main declarations

- `Papers.arxiv_2001_07033.CompOrder`: component ordering `u ≤_a v` on `[0, a]`.
- `Papers.arxiv_2001_07033.CompLtOrder`: strict-interval component ordering `u ≤_{a-} v` on
  `[0, a)`.
- `Papers.arxiv_2001_07033.StochOrder`: first-order stochastic dominance `u ⪯ v`.
- `Papers.arxiv_2001_07033.DistCompOrder`: distributional coupling order `μ ≤_a^d ν`.
- `Papers.arxiv_2001_07033.DistCompLtOrder`: distributional coupling order `μ ≤_{a-}^d ν`.
- `Papers.arxiv_2001_07033.CompOrder.mono_tendsto_tv`: increasing componentwise sequence
  converges in total variation (`≤_a →^{TV}`).
- `Papers.arxiv_2001_07033.CompLtOrder.mono_tendsto_tv`: increasing strict-interval
  componentwise sequence of laws bounded above by `a` converges in total variation
  (`≤_{a-} →^{TV}`).
- `Papers.arxiv_2001_07033.CompLtOrder.stochOrder`: `Remark 5` (`u ≤_{a-} v` and
  `S_u = S_v = a` implies `v ⪯ u`), plus a counterexample showing the converse fails.
- `Papers.arxiv_2001_07033.CompLtOrder.kingmanStep`: single-step monotonicity of Kingman's
  operator.
- `Papers.arxiv_2001_07033.meanFitness_ge_mul_of_distFunc_add_le`: `Lemma 4`.

## Source correspondence

- Section 4.1 (`u ≤_a v`, `u ≤_{a-} v`, `u ⪯ v`, `Eq. (11)`, `Remark 5`):
  `CompOrder`, `CompLtOrder`, `StochOrder`, `DistCompOrder`, `DistCompLtOrder`,
  `CompLtOrder.stochOrder`, `not_compLtOrder_of_stochOrder_example`.
- Section 4.2 (`u_n ≤_a →^{TV} u`, `u_n ≤_{a-} →^{TV} u`): `CompOrder.mono_tendsto_tv`,
  `CompLtOrder.mono_tendsto_tv`, `CompLtOrder.kingmanStep`.
- Section 4.7 (`Lemma 4`): `meanFitness_ge_mul_of_distFunc_add_le`.

-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology unitInterval
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2001_07033

/-- Component ordering `u ≤_a v` on `[0, a]`: `u(A) ≤ v(A)` for every measurable `A ⊆ [0, a]`. -/
def CompOrder (a : Fitness) (u v : Measure Fitness) : Prop :=
  ∀ A : Set Fitness, MeasurableSet A → A ⊆ Set.Iic a → u A ≤ v A

/-- Strict-interval component ordering `u ≤_{a-} v` on `[0, a)`: `u(A) ≤ v(A)` for every
measurable `A ⊆ [0, a)`. -/
def CompLtOrder (a : Fitness) (u v : Measure Fitness) : Prop :=
  ∀ A : Set Fitness, MeasurableSet A → A ⊆ Set.Iio a → u A ≤ v A

/-- First-order stochastic dominance `u ⪯ v` on `FitnessLaw`: `D_u(x) ≥ D_v(x)` for all
`x ∈ [0, 1]`. -/
def StochOrder (u v : FitnessLaw) : Prop :=
  ∀ x : Fitness, distFunc v x ≤ distFunc u x

/-- Distributional component ordering `μ ≤_a^d ν` via a coupling `(μ', ν')` with `μ' ≤_a ν'`
almost surely. -/
def DistCompOrder {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) (a : Fitness)
    (μ : Ω₁ → FitnessLaw) (ν : Ω₂ → FitnessLaw) : Prop :=
  ∃ (Ω' : Type*) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
    (μ' ν' : Ω' → FitnessLaw),
    Measurable μ' ∧ Measurable ν' ∧
    P'.map μ' = P₁.map μ ∧ P'.map ν' = P₂.map ν ∧
    ∀ᵐ ω ∂P', CompOrder a (μ' ω : Measure Fitness) (ν' ω : Measure Fitness)

/-- Distributional strict-interval component ordering `μ ≤_{a-}^d ν` via a coupling `(μ', ν')` with
`μ' ≤_{a-} ν'` almost surely. -/
def DistCompLtOrder {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (P₁ : Measure Ω₁) (P₂ : Measure Ω₂) (a : Fitness)
    (μ : Ω₁ → FitnessLaw) (ν : Ω₂ → FitnessLaw) : Prop :=
  ∃ (Ω' : Type*) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
    (μ' ν' : Ω' → FitnessLaw),
    Measurable μ' ∧ Measurable ν' ∧
    P'.map μ' = P₁.map μ ∧ P'.map ν' = P₂.map ν ∧
    ∀ᵐ ω ∂P', CompLtOrder a (μ' ω : Measure Fitness) (ν' ω : Measure Fitness)

lemma compOrder_def (a : Fitness) (u v : Measure Fitness) :
    CompOrder a u v = ∀ A : Set Fitness, MeasurableSet A → A ⊆ Set.Iic a → u A ≤ v A := rfl

lemma compLtOrder_def (a : Fitness) (u v : Measure Fitness) :
    CompLtOrder a u v = ∀ A : Set Fitness, MeasurableSet A → A ⊆ Set.Iio a → u A ≤ v A := rfl

lemma stochOrder_def (u v : FitnessLaw) :
    StochOrder u v = ∀ x : Fitness, distFunc v x ≤ distFunc u x := rfl

@[simp]
lemma compOrder_iff_restrict_le {a : Fitness} {u v : Measure Fitness} :
    CompOrder a u v ↔ u.restrict (Set.Iic a) ≤ v.restrict (Set.Iic a) := by
  constructor
  · intro h
    refine Measure.le_iff.mpr fun A hA ↦ ?_
    rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
    exact h (A ∩ Set.Iic a) (hA.inter measurableSet_Iic) Set.inter_subset_right
  · intro h A hA hAIic
    have heq := Measure.le_iff.mp h A hA
    rwa [Measure.restrict_apply hA, Measure.restrict_apply hA,
      Set.inter_eq_left.mpr hAIic] at heq

@[simp]
lemma compLtOrder_iff_restrict_le {a : Fitness} {u v : Measure Fitness} :
    CompLtOrder a u v ↔ u.restrict (Set.Iio a) ≤ v.restrict (Set.Iio a) := by
  constructor
  · intro h
    refine Measure.le_iff.mpr fun A hA ↦ ?_
    rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
    exact h (A ∩ Set.Iio a) (hA.inter measurableSet_Iio) Set.inter_subset_right
  · intro h A hA hAIio
    have heq := Measure.le_iff.mp h A hA
    rwa [Measure.restrict_apply hA, Measure.restrict_apply hA,
      Set.inter_eq_left.mpr hAIio] at heq

lemma CompOrder.refl (a : Fitness) (u : Measure Fitness) : CompOrder a u u :=
  fun _ _ _ ↦ le_rfl

lemma CompOrder.trans {a : Fitness} {u v w : Measure Fitness}
    (huv : CompOrder a u v) (hvw : CompOrder a v w) : CompOrder a u w :=
  fun A hA hAIic ↦ (huv A hA hAIic).trans (hvw A hA hAIic)

lemma CompOrder.compLtOrder {a : Fitness} {u v : Measure Fitness} (h : CompOrder a u v) :
    CompLtOrder a u v :=
  fun A hA hAIio ↦ h A hA (hAIio.trans Set.Iio_subset_Iic_self)

lemma CompLtOrder.refl (a : Fitness) (u : Measure Fitness) : CompLtOrder a u u :=
  fun _ _ _ ↦ le_rfl

lemma CompLtOrder.trans {a : Fitness} {u v w : Measure Fitness}
    (huv : CompLtOrder a u v) (hvw : CompLtOrder a v w) : CompLtOrder a u w :=
  fun A hA hAIio ↦ (huv A hA hAIio).trans (hvw A hA hAIio)

lemma CompLtOrder.mono_left {a b : Fitness} (hab : b ≤ a) {u v : Measure Fitness}
    (h : CompLtOrder a u v) : CompLtOrder b u v :=
  fun A hA hAb ↦ h A hA (hAb.trans (Set.Iio_subset_Iio hab))

lemma CompLtOrder.lintegral_mono_on_Iio {a : Fitness} {u v : Measure Fitness}
    (h : CompLtOrder a u v) (f : Fitness → ℝ≥0∞) :
    ∫⁻ x in Set.Iio a, f x ∂u ≤ ∫⁻ x in Set.Iio a, f x ∂v :=
  lintegral_mono' (compLtOrder_iff_restrict_le.mp h) le_rfl

lemma CompLtOrder.setLIntegral_mono {a : Fitness} {u v : Measure Fitness}
    (h : CompLtOrder a u v) {A : Set Fitness} (hA : MeasurableSet A) (hAIio : A ⊆ Set.Iio a)
    (f : Fitness → ℝ≥0∞) :
    ∫⁻ x in A, f x ∂u ≤ ∫⁻ x in A, f x ∂v := by
  have hle : u.restrict A ≤ v.restrict A := by
    refine Measure.le_iff.mpr fun s hs ↦ ?_
    rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
    exact h (s ∩ A) (hs.inter hA) (Set.inter_subset_right.trans hAIio)
  exact lintegral_mono' hle le_rfl

lemma CompOrder.setLIntegral_mono {a : Fitness} {u v : Measure Fitness}
    (h : CompOrder a u v) {A : Set Fitness} (hA : MeasurableSet A) (hAIic : A ⊆ Set.Iic a)
    (f : Fitness → ℝ≥0∞) :
    ∫⁻ x in A, f x ∂u ≤ ∫⁻ x in A, f x ∂v := by
  have hle : u.restrict A ≤ v.restrict A := by
    refine Measure.le_iff.mpr fun s hs ↦ ?_
    rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
    exact h (s ∩ A) (hs.inter hA) (Set.inter_subset_right.trans hAIic)
  exact lintegral_mono' hle le_rfl

/-! ### Stochastic dominance and `Remark 5` -/

lemma StochOrder.refl (u : FitnessLaw) : StochOrder u u := fun _ ↦ le_rfl

lemma StochOrder.trans {u v w : FitnessLaw} (huv : StochOrder u v) (hvw : StochOrder v w) :
    StochOrder u w :=
  fun x ↦ (hvw x).trans (huv x)

lemma StochOrder.antisymm {u v : FitnessLaw} (huv : StochOrder u v) (hvu : StochOrder v u) :
    u = v := by
  apply ProbabilityMeasure.toMeasure_injective
  have hmap : (u : Measure Fitness).map (fun x : Fitness ↦ (x : ℝ)) =
      (v : Measure Fitness).map (fun x : Fitness ↦ (x : ℝ)) := by
    refine Measure.eq_of_cdf _ _ ?_
    ext r
    by_cases hr0 : r < 0
    · have hnull : ∀ w : FitnessLaw,
          ((w : Measure Fitness).map (fun x : Fitness ↦ (x : ℝ))) (Set.Iic r) = 0 := by
        intro w
        rw [Measure.map_apply measurable_coe_fitness measurableSet_Iic]
        have hemp : (fun x : Fitness ↦ (x : ℝ)) ⁻¹' Set.Iic r = ∅ := by
          ext x
          simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
          exact hr0.trans_le x.2.1
        rw [hemp, measure_empty]
      rw [ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_eq_real,
        Measure.real, Measure.real, hnull u, hnull v]
    · push Not at hr0
      by_cases hr1 : 1 ≤ r
      · have huniv : ∀ w : FitnessLaw,
            ((w : Measure Fitness).map (fun x : Fitness ↦ (x : ℝ))) (Set.Iic r) = 1 := by
          intro w
          rw [Measure.map_apply measurable_coe_fitness measurableSet_Iic]
          have hall : (fun x : Fitness ↦ (x : ℝ)) ⁻¹' Set.Iic r = Set.univ := by
            ext x
            simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true]
            exact x.2.2.trans hr1
          rw [hall, measure_univ]
        rw [ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_eq_real,
          Measure.real, Measure.real, huniv u, huniv v]
      · push Not at hr1
        let xr : Fitness := ⟨r, hr0, hr1.le⟩
        have hpre : ∀ w : FitnessLaw,
            ((w : Measure Fitness).map (fun x : Fitness ↦ (x : ℝ))) (Set.Iic r) =
              (w : Measure Fitness) (Set.Iic xr) := by
          intro w
          rw [Measure.map_apply measurable_coe_fitness measurableSet_Iic]
          congr 1
        rw [ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_eq_real,
          Measure.real, Measure.real, hpre u, hpre v]
        exact le_antisymm (hvu xr) (huv xr)
  exact (MeasurableEmbedding.subtype_coe measurableSet_Icc).map_injective hmap

lemma StochOrder.iff_cdf {u v : FitnessLaw} :
    StochOrder u v ↔
      ∀ r : ℝ, cdf ((v : Measure Fitness).map (fun x : Fitness ↦ (x : ℝ))) r ≤
        cdf ((u : Measure Fitness).map (fun x : Fitness ↦ (x : ℝ))) r := by
  have hcdf_eq : ∀ (w : FitnessLaw) (r : ℝ),
      cdf ((w : Measure Fitness).map (fun x : Fitness ↦ (x : ℝ))) r =
        if hr0 : r < 0 then 0
        else if hr1 : 1 ≤ r then 1
        else distFunc w ⟨r, not_lt.mp hr0, (not_le.mp hr1).le⟩ := by
    intro w r
    rw [ProbabilityTheory.cdf_eq_real, Measure.real,
      Measure.map_apply measurable_coe_fitness measurableSet_Iic]
    split_ifs with hr0 hr1
    · have hemp : (fun x : Fitness ↦ (x : ℝ)) ⁻¹' Set.Iic r = ∅ := by
        ext x; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
        exact hr0.trans_le x.2.1
      simp [hemp]
    · have hall : (fun x : Fitness ↦ (x : ℝ)) ⁻¹' Set.Iic r = Set.univ := by
        ext x; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true]
        exact x.2.2.trans hr1
      simp [hall]
    · rw [distFunc_def, Measure.real]
      congr 2
  constructor
  · intro h r
    rw [hcdf_eq v r, hcdf_eq u r]
    split_ifs with hr0 hr1
    · rfl
    · rfl
    · exact h _
  · intro h x
    have hx := h x.1
    rw [hcdf_eq v x.1, hcdf_eq u x.1] at hx
    by_cases hx1 : (1 : ℝ) ≤ x.1
    · have hx_eq : x = 1 := Subtype.ext (le_antisymm x.2.2 hx1)
      subst hx_eq
      simp [distFunc_one]
    · have hx0 : ¬ (x.1 < 0) := not_lt.mpr x.2.1
      simp only [hx0, ↓reduceDIte, hx1] at hx
      exact hx

lemma StochOrder.meanFitness_le {u v : FitnessLaw} (h : StochOrder u v) :
    meanFitness u ≤ meanFitness v := by
  let μ : Measure ℝ := (u : Measure Fitness).map (fun x : Fitness ↦ (x : ℝ))
  let ν : Measure ℝ := (v : Measure Fitness).map (fun x : Fitness ↦ (x : ℝ))
  have hcdf : ∀ x : ℝ, cdf ν x ≤ cdf μ x := StochOrder.iff_cdf.mp h
  have hcoupl := (Measure.exists_isCoupling_ae_fst_le_snd_iff_cdf_le μ ν).mpr hcdf
  rcases hcoupl with ⟨π, hπ, hle⟩
  let _ : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hint_u : meanFitness u = ∫ p : ℝ × ℝ, p.1 ∂π := by
    rw [meanFitness_def]
    change ∫ x : Fitness, id (x : ℝ) ∂(u : Measure Fitness) = ∫ p : ℝ × ℝ, p.1 ∂π
    rw [← integral_map measurable_coe_fitness.aemeasurable
      continuous_id.aestronglyMeasurable]
    have hfst : μ = π.map Prod.fst := hπ.fst_eq.symm
    change ∫ r : ℝ, id r ∂μ = ∫ p : ℝ × ℝ, id p.1 ∂π
    rw [hfst, integral_map measurable_fst.aemeasurable continuous_id.aestronglyMeasurable]
  have hint_v : meanFitness v = ∫ p : ℝ × ℝ, p.2 ∂π := by
    rw [meanFitness_def]
    change ∫ x : Fitness, id (x : ℝ) ∂(v : Measure Fitness) = ∫ p : ℝ × ℝ, p.2 ∂π
    rw [← integral_map measurable_coe_fitness.aemeasurable
      continuous_id.aestronglyMeasurable]
    have hsnd : ν = π.map Prod.snd := hπ.snd_eq.symm
    change ∫ r : ℝ, id r ∂ν = ∫ p : ℝ × ℝ, id p.2 ∂π
    rw [hsnd, integral_map measurable_snd.aemeasurable continuous_id.aestronglyMeasurable]
  have hint1 : Integrable (fun p : ℝ × ℝ ↦ p.1) π := by
    have hb : Integrable id μ := by
      rw [integrable_map_measure continuous_id.aestronglyMeasurable
        measurable_coe_fitness.aemeasurable]
      exact integrable_coe_fitness u
    rw [← hπ.fst_eq] at hb
    exact (integrable_map_measure continuous_id.aestronglyMeasurable
      measurable_fst.aemeasurable).mp hb
  have hint2 : Integrable (fun p : ℝ × ℝ ↦ p.2) π := by
    have hb : Integrable id ν := by
      rw [integrable_map_measure continuous_id.aestronglyMeasurable
        measurable_coe_fitness.aemeasurable]
      exact integrable_coe_fitness v
    rw [← hπ.snd_eq] at hb
    exact (integrable_map_measure continuous_id.aestronglyMeasurable
      measurable_snd.aemeasurable).mp hb
  rw [hint_u, hint_v]
  exact integral_mono_ae hint1 hint2 hle

lemma StochOrder.integral_le_of_monotone {u v : FitnessLaw} (h : StochOrder u v)
    {g : Fitness → ℝ} (hg_mono : Monotone g) (hg_int_u : Integrable g (u : Measure Fitness))
    (hg_int_v : Integrable g (v : Measure Fitness)) :
    ∫ x, g x ∂(u : Measure Fitness) ≤ ∫ x, g x ∂(v : Measure Fitness) := by
  let clamp : ℝ → Fitness := fun r ↦
    ⟨max 0 (min 1 r), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let φ : ℝ → ℝ := fun r ↦ g (clamp r)
  have hclamp_mono : Monotone clamp := fun r₁ r₂ hr ↦
    Subtype.mk_le_mk.mpr (max_le_max_left 0 (min_le_min_left 1 hr))
  have hφ_mono : Monotone φ := hg_mono.comp hclamp_mono
  have hφ_eq : ∀ x : Fitness, φ (x : ℝ) = g x := fun x ↦ by
    have hcl : clamp (x : ℝ) = x := Subtype.ext (by
      change max 0 (min 1 (x : ℝ)) = (x : ℝ)
      rw [min_eq_right x.2.2, max_eq_right x.2.1])
    simp only [φ, hcl]
  let μ : Measure ℝ := (u : Measure Fitness).map (fun x : Fitness ↦ (x : ℝ))
  let ν : Measure ℝ := (v : Measure Fitness).map (fun x : Fitness ↦ (x : ℝ))
  have hcdf : ∀ x : ℝ, cdf ν x ≤ cdf μ x := StochOrder.iff_cdf.mp h
  have hcoupl := (Measure.exists_isCoupling_ae_fst_le_snd_iff_cdf_le μ ν).mpr hcdf
  rcases hcoupl with ⟨π, hπ, hle⟩
  let _ : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hu_eq : ∫ x, g x ∂(u : Measure Fitness) = ∫ p : ℝ × ℝ, φ p.1 ∂π := by
    have h1 : ∫ x, g x ∂(u : Measure Fitness) = ∫ x, φ (x : ℝ) ∂(u : Measure Fitness) :=
      integral_congr_ae (Eventually.of_forall fun x ↦ (hφ_eq x).symm)
    rw [h1, ← integral_map measurable_coe_fitness.aemeasurable
      hφ_mono.measurable.aestronglyMeasurable]
    have hfst : μ = π.map Prod.fst := hπ.fst_eq.symm
    change ∫ r : ℝ, φ r ∂μ = ∫ p : ℝ × ℝ, φ p.1 ∂π
    rw [hfst, integral_map measurable_fst.aemeasurable hφ_mono.measurable.aestronglyMeasurable]
  have hv_eq : ∫ x, g x ∂(v : Measure Fitness) = ∫ p : ℝ × ℝ, φ p.2 ∂π := by
    have h1 : ∫ x, g x ∂(v : Measure Fitness) = ∫ x, φ (x : ℝ) ∂(v : Measure Fitness) :=
      integral_congr_ae (Eventually.of_forall fun x ↦ (hφ_eq x).symm)
    rw [h1, ← integral_map measurable_coe_fitness.aemeasurable
      hφ_mono.measurable.aestronglyMeasurable]
    have hsnd : ν = π.map Prod.snd := hπ.snd_eq.symm
    change ∫ r : ℝ, φ r ∂ν = ∫ p : ℝ × ℝ, φ p.2 ∂π
    rw [hsnd, integral_map measurable_snd.aemeasurable hφ_mono.measurable.aestronglyMeasurable]
  have hint_φu : Integrable φ μ := by
    rw [integrable_map_measure hφ_mono.measurable.aestronglyMeasurable
      measurable_coe_fitness.aemeasurable]
    exact hg_int_u.congr (Eventually.of_forall fun x ↦ (hφ_eq x).symm)
  have hint_φv : Integrable φ ν := by
    rw [integrable_map_measure hφ_mono.measurable.aestronglyMeasurable
      measurable_coe_fitness.aemeasurable]
    exact hg_int_v.congr (Eventually.of_forall fun x ↦ (hφ_eq x).symm)
  have hint1 : Integrable (fun p : ℝ × ℝ ↦ φ p.1) π := by
    rw [← hπ.fst_eq] at hint_φu
    exact (integrable_map_measure hφ_mono.measurable.aestronglyMeasurable
      measurable_fst.aemeasurable).mp hint_φu
  have hint2 : Integrable (fun p : ℝ × ℝ ↦ φ p.2) π := by
    rw [← hπ.snd_eq] at hint_φv
    exact (integrable_map_measure hφ_mono.measurable.aestronglyMeasurable
      measurable_snd.aemeasurable).mp hint_φv
  rw [hu_eq, hv_eq]
  exact integral_mono_ae hint1 hint2 (hle.mono fun _ hp ↦ hφ_mono hp)

lemma StochOrder.moment_le {u v : FitnessLaw} (h : StochOrder u v) (k : ℕ) :
    moment k u ≤ moment k v :=
  h.integral_le_of_monotone (fun _ _ hxy ↦ pow_le_pow_left₀ (unitInterval.nonneg _) hxy k)
    (integrable_pow_fitness k u) (integrable_pow_fitness k v)

/-- `Remark 5`: if `u, v ∈ M₁` satisfy `u ≤_{a-} v` and `supSupport v ≤ a`,
then `v ⪯ u` (in particular when `S_u = S_v = a`). -/
lemma CompLtOrder.stochOrder {a : Fitness} {u v : FitnessLaw}
    (h : CompLtOrder a (u : Measure Fitness) (v : Measure Fitness))
    (hva : supSupport v ≤ a) : StochOrder v u := by
  intro x
  rcases lt_or_ge x a with hxa | hax
  · rw [distFunc_def, distFunc_def, Measure.real, Measure.real]
    have hle := h (Set.Iic x) measurableSet_Iic (fun y hy ↦ (hy : y ≤ x).trans_lt hxa)
    exact ENNReal.toReal_mono (measure_ne_top (v : Measure Fitness) _) hle
  · have hvIic : (v : Measure Fitness) (Set.Iic x) = 1 := by
      have hnull : (v : Measure Fitness) (Set.Iic x)ᶜ = 0 := by
        refine measure_mono_null (fun y hy ↦ ?_) (supSupport_le_iff.mp hva)
        rw [Set.mem_compl_iff, Set.mem_Iic, not_le] at hy
        exact hax.trans_lt hy
      have hunion := measure_add_measure_compl (μ := (v : Measure Fitness))
        (s := Set.Iic x) measurableSet_Iic
      rw [hnull, add_zero, measure_univ] at hunion
      exact hunion
    have hv_real : distFunc v x = 1 := by simp [distFunc_def, Measure.real, hvIic]
    rw [hv_real]
    exact distFunc_le_one u x

/-- Counterexample for the converse of `Remark 5`: there exist `u, v ∈ M₁` with
`S_u = S_v = 1` and `v ⪯ u`, yet `¬ (u ≤_{1-} v)`. -/
lemma not_compLtOrder_of_stochOrder_example :
    ∃ (u v : FitnessLaw),
      supSupport u = 1 ∧ supSupport v = 1 ∧ StochOrder v u ∧
        ¬ CompLtOrder 1 (u : Measure Fitness) (v : Measure Fitness) := by
  let q13 : Fitness := ⟨1 / 3, by norm_num, by norm_num⟩
  let q23 : Fitness := ⟨2 / 3, by norm_num, by norm_num⟩
  have h12 : (ENNReal.ofReal (1 / 2) : ℝ≥0∞) + ENNReal.ofReal (1 / 2) = 1 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  let u : FitnessLaw := ProbabilityMeasure.convexComb h12 (diracLaw q23) (diracLaw 1)
  let v : FitnessLaw := ProbabilityMeasure.convexComb h12 (diracLaw q13) (diracLaw 1)
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 2) := ENNReal.ofReal_pos.mpr (by norm_num)
  have hu_sup : supSupport u = 1 := by
    apply le_antisymm le_top
    refine le_csSup (OrderTop.bddAbove _) ?_
    change 0 < (u : Measure Fitness) (Set.Ici 1)
    rw [ProbabilityMeasure.toMeasure_convexComb]
    simp only [coe_diracLaw, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ measurableSet_Ici]
    rw [Set.indicator_of_mem (Set.mem_Ici.mpr (le_rfl : (1 : Fitness) ≤ 1)),
      Pi.one_apply, mul_one]
    exact lt_of_lt_of_le hpos le_add_self
  have hv_sup : supSupport v = 1 := by
    apply le_antisymm le_top
    refine le_csSup (OrderTop.bddAbove _) ?_
    change 0 < (v : Measure Fitness) (Set.Ici 1)
    rw [ProbabilityMeasure.toMeasure_convexComb]
    simp only [coe_diracLaw, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ measurableSet_Ici]
    rw [Set.indicator_of_mem (Set.mem_Ici.mpr (le_rfl : (1 : Fitness) ≤ 1)),
      Pi.one_apply, mul_one]
    exact lt_of_lt_of_le hpos le_add_self
  have hstoch : StochOrder v u := by
    intro x
    rw [distFunc_def, distFunc_def, Measure.real, Measure.real,
      ProbabilityMeasure.toMeasure_convexComb, ProbabilityMeasure.toMeasure_convexComb]
    have hq : q13 ≤ q23 := by change (1 / 3 : ℝ) ≤ 2 / 3; norm_num
    simp only [coe_diracLaw, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_apply, Set.mem_Iic, Pi.one_apply]
    by_cases hx23 : q23 ≤ x
    · have hx13 : q13 ≤ x := hq.trans hx23
      simp [hx13, hx23]
    · by_cases hx13 : q13 ≤ x
      · simp only [hx23, ↓reduceIte, hx13, mul_zero, mul_one, zero_add]
        refine ENNReal.toReal_mono ?_ le_add_self
        exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by split_ifs <;> simp)⟩
      · simp [hx13, hx23]
  have hnot : ¬ CompLtOrder 1 (u : Measure Fitness) (v : Measure Fitness) := by
    intro hcomp
    have hle := hcomp {q23} (measurableSet_singleton _) fun y hy ↦ by
      rw [Set.mem_singleton_iff.mp hy]
      change (2 / 3 : ℝ) < 1
      norm_num
    rw [ProbabilityMeasure.toMeasure_convexComb, ProbabilityMeasure.toMeasure_convexComb] at hle
    have hne1 : q23 ≠ 1 := by intro h; have := congrArg Subtype.val h; norm_num at this
    have hne2 : q23 ≠ q13 := by intro h; have := congrArg Subtype.val h; norm_num at this
    simp only [coe_diracLaw, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton _)] at hle
    rw [Set.indicator_of_mem (Set.mem_singleton q23),
      Set.indicator_of_notMem (fun h ↦ hne1 (Set.mem_singleton_iff.mp h).symm),
      Set.indicator_of_notMem (fun h ↦ hne2 (Set.mem_singleton_iff.mp h).symm)] at hle
    simp only [Pi.one_apply, mul_one, mul_zero, add_zero] at hle
    exact not_lt_of_ge hle hpos
  exact ⟨u, v, hu_sup, hv_sup, hstoch, hnot⟩

/-! ### Monotone componentwise convergence in total variation (`≤_a →^{TV}` and `≤_{a-} →^{TV}`) -/

private lemma monotone_restrict_tendsto_tv {s : Set Fitness} (hs : MeasurableSet s)
    (u : ℕ → Measure Fitness) (hbdd : ∀ n, u n s ≤ 1)
    (hres_mono : ∀ n, (u n).restrict s ≤ (u (n + 1)).restrict s) :
    ∃ u_inf : Measure Fitness, IsFiniteMeasure u_inf ∧ u_inf sᶜ = 0 ∧
      (∀ n, (u n).restrict s ≤ u_inf) ∧
      Filter.Tendsto (fun n ↦ tvDist ((u n).restrict s) u_inf) Filter.atTop (𝓝 0) := by
  classical
  let μs : ℕ → Measure Fitness := fun n ↦ (u n).restrict s
  have hμs_mono : Monotone μs := monotone_nat_of_le_succ hres_mono
  let ν : Measure Fitness := Measure.ofMeasurable
    (fun A _ ↦ ⨆ n : ℕ, μs n A)
    (by simp [μs])
    (fun f hf hdisj ↦ by
      simp_rw [measure_iUnion hdisj hf]
      refine le_antisymm ?_ ?_
      · exact iSup_le fun n ↦ tsum_le_tsum fun k ↦ le_iSup (fun m ↦ μs m (f k)) n
      · rw [ENNReal.tsum_eq_iSup_nat]
        refine iSup_le fun N ↦ ?_
        rw [ENNReal.finsetSum_iSup_of_monotone fun k _ _ hmn ↦ hμs_mono hmn (f k)]
        exact iSup_mono fun n ↦ sum_le_tsum _)
  have hν_apply : ∀ A : Set Fitness, MeasurableSet A → ν A = ⨆ n : ℕ, μs n A :=
    fun A hA ↦ Measure.ofMeasurable_apply A hA
  have hν_fin : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    rw [hν_apply Set.univ MeasurableSet.univ]
    refine lt_of_le_of_lt (iSup_le fun n ↦ ?_) ENNReal.one_lt_top
    simpa [μs, Measure.restrict_apply MeasurableSet.univ] using hbdd n
  have hν_compl : ν sᶜ = 0 := by
    rw [hν_apply sᶜ hs.compl]
    simp [μs, Measure.restrict_apply hs.compl]
  have hμ_le_ν : ∀ n, μs n ≤ ν := fun n ↦ Measure.le_iff.mpr fun A hA ↦ by
    rw [hν_apply A hA]
    exact le_iSup (fun m ↦ μs m A) n
  have hμ_fin : ∀ n, IsFiniteMeasure (μs n) := fun n ↦
    ⟨(hμ_le_ν n Set.univ).trans_lt hν_fin.measure_univ_lt_top⟩
  have h_etv : ∀ n, etvDist (μs n) ν = ν Set.univ - μs n Set.univ :=
    fun n ↦ etvDist_of_le (hμ_le_ν n)
  have htend_univ : Tendsto (fun n ↦ μs n Set.univ) atTop (𝓝 (ν Set.univ)) := by
    rw [hν_apply Set.univ MeasurableSet.univ]
    exact tendsto_atTop_iSup fun _ _ hmn ↦ hμs_mono hmn Set.univ
  have htend_tv : Tendsto (fun n ↦ tvDist (μs n) ν) atTop (𝓝 0) := by
    have hreal : ∀ n, tvDist (μs n) ν = (ν Set.univ).toReal - (μs n Set.univ).toReal := by
      intro n
      rw [tvDist, h_etv n,
        ENNReal.toReal_sub_of_le (hμ_le_ν n Set.univ) hν_fin.measure_univ_lt_top.ne]
    simp_rw [hreal]
    have htend_real : Tendsto (fun n ↦ (μs n Set.univ).toReal) atTop (𝓝 (ν Set.univ).toReal) :=
      (ENNReal.tendsto_toReal hν_fin.measure_univ_lt_top.ne).comp htend_univ
    simpa only [sub_self] using
      (tendsto_const_nhds (x := (ν Set.univ).toReal)).sub htend_real
  exact ⟨ν, hν_fin, hν_compl, hμ_le_ν, htend_tv⟩

/-- Componentwise monotone TV convergence on `[0, a]`: if `(u_n)` is a sequence of measures
with `u_n ≤_a u_{n+1}` and uniformly bounded mass on `[0, a]`, its restrictions to `[0, a]`
increase in total variation to a finite measure supported on `[0, a]`. In the probability-measure
setting where `u_n` are supported on `[0, a]`, `u_n` themselves converge in TV to a probability
measure `u`. -/
theorem CompOrder.mono_tendsto_tv {a : Fitness} {u : ℕ → FitnessLaw}
    (hmono : ∀ n, CompOrder a (u n : Measure Fitness) (u (n + 1) : Measure Fitness))
    (hsupp : ∀ n, supSupport (u n) ≤ a) :
    ∃ u_inf : FitnessLaw, supSupport u_inf ≤ a ∧
      (∀ n, CompOrder a (u n : Measure Fitness) (u_inf : Measure Fitness)) ∧
      Filter.Tendsto (fun n ↦ tvDist (u n : Measure Fitness) (u_inf : Measure Fitness))
        Filter.atTop (𝓝 0) := by
  have hres_mono : ∀ n, ((u n : Measure Fitness).restrict (Set.Iic a)) ≤
      ((u (n + 1) : Measure Fitness).restrict (Set.Iic a)) :=
    fun n ↦ compOrder_iff_restrict_le.mp (hmono n)
  obtain ⟨ν, hν_fin, hν_compl, hle, htv⟩ :=
    monotone_restrict_tendsto_tv measurableSet_Iic (fun n ↦ (u n : Measure Fitness))
      (fun n ↦ prob_le_one) hres_mono
  have hu_eq : ∀ n, (u n : Measure Fitness).restrict (Set.Iic a) = (u n : Measure Fitness) := by
    intro n
    refine Measure.restrict_eq_self_of_ae_mem ?_
    exact (ae_le_supSupport (u n)).mono fun x hx ↦ hx.trans (hsupp n)
  have hu_univ : ∀ n, ((u n : Measure Fitness).restrict (Set.Iic a)) Set.univ = 1 := by
    intro n; rw [hu_eq n, measure_univ]
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    have h0_to : ∀ n, tvDist ((u n : Measure Fitness).restrict (Set.Iic a)) ν =
        (ν Set.univ).toReal - 1 := by
      intro n
      rw [tvDist, etvDist_of_le (hle n),
        ENNReal.toReal_sub_of_le (hle n Set.univ) hν_fin.measure_univ_lt_top.ne, hu_univ n,
        ENNReal.toReal_one]
    have ht0 : Tendsto (fun _ : ℕ ↦ (ν Set.univ).toReal - 1) atTop (𝓝 0) := by
      simpa only [h0_to] using htv
    have hsub0 : (ν Set.univ).toReal - 1 = 0 := tendsto_const_nhds_iff.mp ht0
    have hreal1 : (ν Set.univ).toReal = 1 := sub_eq_zero.mp hsub0
    rw [← ENNReal.ofReal_toReal hν_fin.measure_univ_lt_top.ne, hreal1, ENNReal.ofReal_one]
  let u_inf : FitnessLaw := ⟨ν, hν_prob⟩
  have hcoe_inf : (u_inf : Measure Fitness) = ν := rfl
  have hsup_inf : supSupport u_inf ≤ a := by
    rw [supSupport_le_iff, hcoe_inf]
    exact measure_mono_null
      (fun y hy ↦ by simp only [Set.mem_compl_iff, Set.mem_Iic, not_le]; exact hy)
      hν_compl
  refine ⟨u_inf, hsup_inf, fun n ↦ ?_, ?_⟩
  · rw [compOrder_iff_restrict_le, hcoe_inf,
      Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hν_compl)]
    exact hle n
  · rw [hcoe_inf]
    simpa only [hu_eq] using htv

/-- Strict-interval componentwise monotone TV convergence (`u_n ≤_{a-} →^{TV} u`): if
`(u_n)` is a sequence of probability measures supported on `[0, a]` with `u_n ≤_{a-} u_{n+1}`,
then `u_n` converges in total variation to a probability measure `u_inf` supported on `[0, a]` with
`u_n ≤_{a-} u_inf` and `u_n({a})` decreasing to `u_inf({a})`. -/
theorem CompLtOrder.mono_tendsto_tv {a : Fitness} {u : ℕ → FitnessLaw}
    (hmono : ∀ n, CompLtOrder a (u n : Measure Fitness) (u (n + 1) : Measure Fitness))
    (hsupp : ∀ n, supSupport (u n) ≤ a) :
    ∃ u_inf : FitnessLaw, supSupport u_inf ≤ a ∧
      (∀ n, CompLtOrder a (u n : Measure Fitness) (u_inf : Measure Fitness)) ∧
      Antitone (fun n ↦ (u n : Measure Fitness) {a}) ∧
      Filter.Tendsto (fun n ↦ (u n : Measure Fitness) {a}) Filter.atTop
        (𝓝 ((u_inf : Measure Fitness) {a})) ∧
      Filter.Tendsto (fun n ↦ tvDist (u n : Measure Fitness) (u_inf : Measure Fitness))
        Filter.atTop (𝓝 0) := by
  have hres_mono : ∀ n, ((u n : Measure Fitness).restrict (Set.Iio a)) ≤
      ((u (n + 1) : Measure Fitness).restrict (Set.Iio a)) :=
    fun n ↦ compLtOrder_iff_restrict_le.mp (hmono n)
  obtain ⟨ν_lt, hν_fin, hν_compl, hle, htv_lt⟩ :=
    monotone_restrict_tendsto_tv measurableSet_Iio (fun n ↦ (u n : Measure Fitness))
      (fun n ↦ prob_le_one) hres_mono
  have hlt_le1 : ∀ n, ((u n : Measure Fitness).restrict (Set.Iio a)) Set.univ ≤ 1 := fun n ↦ by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact prob_le_one
  have hν_le1 : ν_lt Set.univ ≤ 1 := by
    have ht_real : Tendsto
        (fun n ↦ (((u n : Measure Fitness).restrict (Set.Iio a)) Set.univ).toReal)
        atTop (𝓝 (ν_lt Set.univ).toReal) := by
      have heq : ∀ n, (((u n : Measure Fitness).restrict (Set.Iio a)) Set.univ).toReal =
          (ν_lt Set.univ).toReal - tvDist ((u n : Measure Fitness).restrict (Set.Iio a)) ν_lt := by
        intro n
        rw [tvDist, etvDist_of_le (hle n),
          ENNReal.toReal_sub_of_le (hle n Set.univ) hν_fin.measure_univ_lt_top.ne]
        ring
      simp_rw [heq]
      simpa only [sub_zero] using
        (tendsto_const_nhds (x := (ν_lt Set.univ).toReal)).sub htv_lt
    have hbdd : ∀ n, (((u n : Measure Fitness).restrict (Set.Iio a)) Set.univ).toReal ≤ 1 :=
      fun n ↦ by
        simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top (hlt_le1 n)
    have hreal_le : (ν_lt Set.univ).toReal ≤ 1 := le_of_tendsto ht_real (Eventually.of_forall hbdd)
    rw [← ENNReal.ofReal_toReal hν_fin.measure_univ_lt_top.ne, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hreal_le
  have hsplit_u : ∀ n, (u n : Measure Fitness) =
      (u n : Measure Fitness).restrict (Set.Iio a) +
        ((u n : Measure Fitness) {a}) • Measure.dirac a := by
    intro n
    ext s hs
    have hdisj : Disjoint (s ∩ Set.Iio a) (s ∩ {a}) :=
      Set.disjoint_left.mpr fun x hx1 hx2 ↦
        (Set.mem_Iio.mp hx1.2).ne (Set.mem_singleton_iff.mp hx2.2)
    have hunion : (s ∩ Set.Iio a) ∪ (s ∩ {a}) = s ∩ Set.Iic a := by
      ext x
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Iio, Set.mem_singleton_iff, Set.mem_Iic]
      constructor
      · rintro (⟨hxs, hxa⟩ | ⟨hxs, rfl⟩)
        · exact ⟨hxs, hxa.le⟩
        · exact ⟨hxs, le_rfl⟩
      · rintro ⟨hxs, hxa⟩
        rcases lt_or_eq_of_le hxa with hlt | heq
        · exact Or.inl ⟨hxs, hlt⟩
        · exact Or.inr ⟨hxs, heq⟩
    have huIic : (u n : Measure Fitness) s = (u n : Measure Fitness) (s ∩ Set.Iic a) := by
      have hs_eq := measure_inter_add_sdiff (μ := (u n : Measure Fitness)) s
        (measurableSet_Iic : MeasurableSet (Set.Iic a))
      have hdiff0 : (u n : Measure Fitness) (s \ Set.Iic a) = 0 :=
        measure_mono_null (fun y hy ↦ by
          rw [Set.mem_sdiff, Set.mem_Iic, not_le] at hy
          exact hy.2) (supSupport_le_iff.mp (hsupp n))
      rw [hdiff0, add_zero] at hs_eq
      exact hs_eq.symm
    rw [huIic, ← hunion, measure_union hdisj (hs.inter (measurableSet_singleton a)),
      _root_.add_apply, Measure.restrict_apply hs, _root_.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hs]
    congr 1
    by_cases ha : a ∈ s
    · have hsa : s ∩ {a} = {a} := Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr ha)
      rw [hsa, Set.indicator_of_mem ha, Pi.one_apply, mul_one]
    · have hsa : s ∩ {a} = ∅ := Set.inter_singleton_eq_empty.mpr ha
      rw [hsa, measure_empty, Set.indicator_of_notMem ha, mul_zero]
  have hmass_eq : ∀ n, ((u n : Measure Fitness).restrict (Set.Iio a)) Set.univ +
      (u n : Measure Fitness) {a} = 1 := by
    intro n
    have hu1 : (u n : Measure Fitness) Set.univ = 1 := measure_univ
    conv_lhs at hu1 => rw [hsplit_u n]
    rw [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_of_mem (Set.mem_univ a),
      Pi.one_apply, mul_one] at hu1
    exact hu1
  have ha_eq : ∀ n, (u n : Measure Fitness) {a} =
      1 - ((u n : Measure Fitness).restrict (Set.Iio a)) Set.univ := by
    intro n
    exact (ENNReal.sub_eq_of_eq_add_rev' ENNReal.one_ne_top (hmass_eq n).symm).symm
  have hanti_a : Antitone (fun n ↦ (u n : Measure Fitness) {a}) := by
    refine antitone_nat_of_succ_le fun n ↦ ?_
    rw [ha_eq n, ha_eq (n + 1)]
    exact tsub_le_tsub_left (hres_mono n Set.univ) 1
  let c : ℝ≥0∞ := 1 - ν_lt Set.univ
  let u_inf_m : Measure Fitness := ν_lt + c • Measure.dirac a
  have hu_inf_prob : IsProbabilityMeasure u_inf_m := by
    refine ⟨?_⟩
    rw [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_of_mem (Set.mem_univ a),
      Pi.one_apply, mul_one, add_tsub_cancel_of_le hν_le1]
  let u_inf : FitnessLaw := ⟨u_inf_m, hu_inf_prob⟩
  have hsup_inf : supSupport u_inf ≤ a := by
    rw [supSupport_le_iff]
    change (ν_lt + c • Measure.dirac a) (Set.Ioi a) = 0
    rw [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ measurableSet_Ioi,
      Set.indicator_of_notMem (fun h : a ∈ Set.Ioi a ↦ lt_irrefl a h), mul_zero, add_zero]
    exact measure_mono_null (fun y hy ↦ by
      rw [Set.mem_compl_iff, Set.mem_Iio, not_lt]; exact hy.le) hν_compl
  have ha_inf : (u_inf : Measure Fitness) {a} = c := by
    change (ν_lt + c • Measure.dirac a) {a} = c
    have hνa : ν_lt {a} = 0 :=
      measure_mono_null (fun y hy ↦ by simp [Set.mem_singleton_iff.mp hy]) hν_compl
    rw [_root_.add_apply, hνa, zero_add, _root_.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton a),
      Set.indicator_of_mem (Set.mem_singleton a), Pi.one_apply, mul_one]
  have hres_inf : (u_inf : Measure Fitness).restrict (Set.Iio a) = ν_lt := by
    change (ν_lt + c • Measure.dirac a).restrict (Set.Iio a) = ν_lt
    ext s hs
    have hnot : a ∉ s ∩ Set.Iio a := fun hm ↦ lt_irrefl a hm.2
    rw [Measure.restrict_apply hs, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (hs.inter measurableSet_Iio),
      Set.indicator_of_notMem hnot, mul_zero, add_zero]
    have h_res_ν : ν_lt.restrict (Set.Iio a) = ν_lt :=
      Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hν_compl)
    rw [← Measure.restrict_apply hs, h_res_ν]
  have htend_univ_lt : Tendsto (fun n ↦ ((u n : Measure Fitness).restrict (Set.Iio a)) Set.univ)
      atTop (𝓝 (ν_lt Set.univ)) := by
    have h_etv : ∀ n, etvDist ((u n : Measure Fitness).restrict (Set.Iio a)) ν_lt =
        ν_lt Set.univ - ((u n : Measure Fitness).restrict (Set.Iio a)) Set.univ :=
      fun n ↦ etvDist_of_le (hle n)
    have hreal_tend : Tendsto
        (fun n ↦ (((u n : Measure Fitness).restrict (Set.Iio a)) Set.univ).toReal)
        atTop (𝓝 (ν_lt Set.univ).toReal) := by
      have heq : ∀ n, (((u n : Measure Fitness).restrict (Set.Iio a)) Set.univ).toReal =
          (ν_lt Set.univ).toReal - tvDist ((u n : Measure Fitness).restrict (Set.Iio a)) ν_lt := by
        intro n
        rw [tvDist, h_etv n,
          ENNReal.toReal_sub_of_le (hle n Set.univ) hν_fin.measure_univ_lt_top.ne]
        ring
      simp_rw [heq]
      simpa only [sub_zero] using
        (tendsto_const_nhds (x := (ν_lt Set.univ).toReal)).sub htv_lt
    have hof : Tendsto (fun n ↦ ENNReal.ofReal
        (((u n : Measure Fitness).restrict (Set.Iio a)) Set.univ).toReal)
        atTop (𝓝 (ENNReal.ofReal (ν_lt Set.univ).toReal)) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal_tend
    simpa only [ENNReal.ofReal_toReal (measure_ne_top _ _),
      ENNReal.ofReal_toReal hν_fin.measure_univ_lt_top.ne] using hof
  have htend_a : Tendsto (fun n ↦ (u n : Measure Fitness) {a}) atTop
      (𝓝 ((u_inf : Measure Fitness) {a})) := by
    rw [ha_inf]
    simp_rw [ha_eq]
    exact (ENNReal.continuous_sub_left ENNReal.one_ne_top).continuousAt.tendsto.comp htend_univ_lt
  have htv_full : Tendsto (fun n ↦ tvDist (u n : Measure Fitness) (u_inf : Measure Fitness))
      atTop (𝓝 0) := by
    have hetv_le : ∀ n, etvDist (u n : Measure Fitness) (u_inf : Measure Fitness) ≤
        2 * (ν_lt Set.univ - ((u n : Measure Fitness).restrict (Set.Iio a)) Set.univ) := by
      intro n
      rw [etvDist_le_two_mul_iff (by simp)]
      intro A hA
      have hu_A : (u n : Measure Fitness) A =
          ((u n : Measure Fitness).restrict (Set.Iio a)) A +
            (u n : Measure Fitness) {a} * A.indicator 1 a := by
        conv_lhs => rw [hsplit_u n]
        rw [_root_.add_apply, _root_.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA]
      have hinf_A : (u_inf : Measure Fitness) A =
          ν_lt A + c * A.indicator 1 a := by
        change (ν_lt + c • Measure.dirac a) A = _
        rw [_root_.add_apply, _root_.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA]
      have hdiff_c : (u n : Measure Fitness) {a} - c =
          ν_lt Set.univ - ((u n : Measure Fitness).restrict (Set.Iio a)) Set.univ := by
        rw [ha_eq n]
        change 1 - ((u n : Measure Fitness).restrict (Set.Iio a)) Set.univ -
          (1 - ν_lt Set.univ) = _
        rw [← ENNReal.toReal_eq_toReal_iff'
          (ENNReal.sub_ne_top (ENNReal.sub_ne_top ENNReal.one_ne_top))
          (ENNReal.sub_ne_top hν_fin.measure_univ_lt_top.ne)]
        rw [ENNReal.toReal_sub_of_le (tsub_le_tsub_left (hle n Set.univ) 1)
          (ENNReal.sub_ne_top ENNReal.one_ne_top)]
        rw [ENNReal.toReal_sub_of_le (hlt_le1 n) ENNReal.one_ne_top,
          ENNReal.toReal_sub_of_le hν_le1 ENNReal.one_ne_top,
          ENNReal.toReal_sub_of_le (hle n Set.univ) hν_fin.measure_univ_lt_top.ne]
        ring
      by_cases ha : a ∈ A
      · rw [hu_A, hinf_A, Set.indicator_of_mem ha, Pi.one_apply, mul_one, mul_one]
        have h1 : ((u n : Measure Fitness).restrict (Set.Iio a)) A ≤ ν_lt A := hle n A
        have h2 : (u n : Measure Fitness) {a} ≤ c +
            (ν_lt Set.univ - ((u n : Measure Fitness).restrict (Set.Iio a)) Set.univ) := by
          rw [← hdiff_c]
          exact le_add_tsub
        exact (add_le_add h1 h2).trans_eq (add_assoc _ _ _).symm
      · rw [hu_A, hinf_A, Set.indicator_of_notMem ha, mul_zero, add_zero, mul_zero, add_zero]
        exact (hle n A).trans le_self_add
    have htv_le : ∀ n, tvDist (u n : Measure Fitness) (u_inf : Measure Fitness) ≤
        2 * ((ν_lt Set.univ).toReal -
          (((u n : Measure Fitness).restrict (Set.Iio a)) Set.univ).toReal) := by
      intro n
      have hne_rhs : 2 * (ν_lt Set.univ -
          ((u n : Measure Fitness).restrict (Set.Iio a)) Set.univ) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofNat_ne_top
          (ENNReal.sub_ne_top hν_fin.measure_univ_lt_top.ne)
      have hle_n := ENNReal.toReal_mono hne_rhs (hetv_le n)
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat,
        ENNReal.toReal_sub_of_le (hle n Set.univ) hν_fin.measure_univ_lt_top.ne] at hle_n
      exact hle_n
    have htend_rhs : Tendsto (fun n ↦ 2 * ((ν_lt Set.univ).toReal -
        (((u n : Measure Fitness).restrict (Set.Iio a)) Set.univ).toReal)) atTop (𝓝 0) := by
      have hreal : Tendsto
          (fun n ↦ (((u n : Measure Fitness).restrict (Set.Iio a)) Set.univ).toReal)
          atTop (𝓝 (ν_lt Set.univ).toReal) :=
        (ENNReal.tendsto_toReal hν_fin.measure_univ_lt_top.ne).comp htend_univ_lt
      simpa only [sub_self, mul_zero] using
        ((tendsto_const_nhds (x := (ν_lt Set.univ).toReal)).sub hreal).const_mul 2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_rhs
      (fun _ ↦ tvDist_nonneg) htv_le
  refine ⟨u_inf, hsup_inf, fun n ↦ ?_, hanti_a, htend_a, htv_full⟩
  rw [compLtOrder_iff_restrict_le, hres_inf]
  exact hle n

/-- Convergence in total variation implies weak convergence of `FitnessLaw` measures. -/
lemma tendsto_probabilityMeasure_of_tendsto_tv {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {u : ι → FitnessLaw} {u_inf : FitnessLaw}
    (htv : Tendsto (fun i ↦ tvDist (u i : Measure Fitness) (u_inf : Measure Fitness)) l (𝓝 0)) :
    Tendsto u l (𝓝 u_inf) := by
  refine tendsto_of_forall_isOpen_le_liminf' fun G hG ↦ ?_
  have htend_G : Tendsto (fun i ↦ ((u i : Measure Fitness).real G : ℝ)) l
      (𝓝 ((u_inf : Measure Fitness).real G)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp htv) ε hε] with i hi
    rw [Real.dist_eq, sub_zero, abs_of_nonneg tvDist_nonneg] at hi
    exact lt_of_le_of_lt (abs_measureReal_sub_le_tvDist hG.measurableSet) hi
  have htend_enn : Tendsto (fun i ↦ (u i : Measure Fitness) G) l
      (𝓝 ((u_inf : Measure Fitness) G)) := by
    have hof := ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend_G
    simpa only [Function.comp_def, Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top _ _)] using hof
  by_cases hne : l = ⊥
  · rw [hne]; simp
  · have : l.NeBot := ⟨hne⟩
    exact le_of_eq htend_enn.liminf_eq.symm

/-- If `u_n` converges to `u` in total variation, then `meanFitness (u_n) → meanFitness u`. -/
lemma tendsto_meanFitness_of_tendsto_tv {u : ℕ → FitnessLaw} {u_inf : FitnessLaw}
    (htv : Tendsto (fun n ↦ tvDist (u n : Measure Fitness) (u_inf : Measure Fitness))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ meanFitness (u n)) atTop (𝓝 (meanFitness u_inf)) :=
  continuous_meanFitness.continuousAt.tendsto.comp
    (tendsto_probabilityMeasure_of_tendsto_tv htv)

/-- Monotonicity of `sizeBiased` under `≤_{a-}`: if `u₁ ≤_{a-} u₂`, `supSupport u₂ ≤ a`, and
`0 < meanFitness u₂`, then `sizeBiased u₁ ≤_{a-} sizeBiased u₂`. -/
lemma CompLtOrder.sizeBiased {a : Fitness} {u₁ u₂ : FitnessLaw}
    (hcomp : CompLtOrder a (u₁ : Measure Fitness) (u₂ : Measure Fitness))
    (hu₂_supp : supSupport u₂ ≤ a) (hu₂ : 0 < meanFitness u₂) :
    CompLtOrder a (sizeBiased u₁ : Measure Fitness) (sizeBiased u₂ : Measure Fitness) := by
  by_cases hu₁0 : meanFitness u₁ = 0
  · rw [(meanFitness_eq_zero_iff u₁).mp hu₁0, sizeBiased_diracLaw_zero]
    intro A _ hAIio
    by_cases h0A : (0 : Fitness) ∈ A
    · have h0_lt : (0 : Fitness) < a :=
        lt_of_le_of_lt (unitInterval.nonneg' : (0 : Fitness) ≤ 0) (hAIio h0A)
      have h0_le : (u₁ : Measure Fitness) {0} ≤ (u₂ : Measure Fitness) {0} :=
        hcomp {0} (measurableSet_singleton 0) fun _ hy ↦
          (Set.mem_singleton_iff.mp hy).symm ▸ h0_lt
      have hu1_0 : (u₁ : Measure Fitness) {0} = 1 := by
        rw [(meanFitness_eq_zero_iff u₁).mp hu₁0]; simp
      have h0_eq : (u₂ : Measure Fitness) {0} = 1 :=
        le_antisymm prob_le_one (hu1_0 ▸ h0_le)
      have hu2_dirac : u₂ = diracLaw 0 := by
        apply ProbabilityMeasure.toMeasure_injective
        have hzero : ∀ s : Set Fitness, MeasurableSet s → (0 : Fitness) ∉ s →
            (u₂ : Measure Fitness) s = 0 := fun s _ h0s ↦ by
          have hdisj : Disjoint s {0} := Set.disjoint_singleton_right.mpr h0s
          have hle1 : (u₂ : Measure Fitness) s + (u₂ : Measure Fitness) {0} ≤ 1 := by
            rw [← measure_union hdisj (measurableSet_singleton 0)]
            exact prob_le_one
          rw [h0_eq] at hle1
          have hsub : (u₂ : Measure Fitness) s + 1 ≤ 0 + 1 := by simpa using hle1
          exact le_antisymm (ENNReal.le_of_add_le_add_right ENNReal.one_ne_top hsub) bot_le
        have h := Measure.eq_smul_dirac_of_forall_notMem (u₂ : Measure Fitness) 0 hzero
        simpa using h
      rw [hu2_dirac, meanFitness_diracLaw] at hu₂
      exact absurd hu₂ (lt_irrefl 0)
    · simp [h0A]
  · have hu₁_pos : 0 < meanFitness u₁ :=
      lt_of_le_of_ne (meanFitness_nonneg u₁) (Ne.symm hu₁0)
    have hmean_le : meanFitness u₂ ≤ meanFitness u₁ := (hcomp.stochOrder hu₂_supp).meanFitness_le
    intro A hA hAIio
    rw [coe_sizeBiased_apply hu₁_pos hA, coe_sizeBiased_apply hu₂ hA]
    have hinv : (ENNReal.ofReal (meanFitness u₁))⁻¹ ≤ (ENNReal.ofReal (meanFitness u₂))⁻¹ :=
      ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hmean_le)
    have hint : ∫⁻ x in A, ENNReal.ofReal (x : ℝ) ∂(u₁ : Measure Fitness) ≤
        ∫⁻ x in A, ENNReal.ofReal (x : ℝ) ∂(u₂ : Measure Fitness) :=
      hcomp.setLIntegral_mono hA hAIio _
    exact mul_le_mul' hinv hint

/-- Monotonicity of `kingmanStep` under `≤_{a-}`: if `u₁ ≤_{a-} u₂`, `supSupport u₂ ≤ a`, and
`0 < meanFitness u₂`, then `kingmanStep b Q u₁ ≤_{a-} kingmanStep b Q u₂`. -/
lemma CompLtOrder.kingmanStep {a : Fitness} {u₁ u₂ Q : FitnessLaw} (b : Fitness)
    (hcomp : CompLtOrder a (u₁ : Measure Fitness) (u₂ : Measure Fitness))
    (hu₂_supp : supSupport u₂ ≤ a) (hu₂ : 0 < meanFitness u₂) :
    CompLtOrder a (kingmanStep b Q u₁ : Measure Fitness)
      (kingmanStep b Q u₂ : Measure Fitness) := by
  have hsb := hcomp.sizeBiased hu₂_supp hu₂
  intro A hA hAIio
  rw [coe_kingmanStep, coe_kingmanStep, _root_.add_apply, _root_.add_apply,
    _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul]
  exact add_le_add (mul_le_mul_right (hsb A hA hAIio) _) le_rfl

/-- `Lemma 4` (Section 4.7): if `u₁, u₂ ∈ M₁` satisfy `S_{u₁} = S_{u₂} = h`,
`u₁ ≤_{h-} u₂`, and `D_{u₁}(a) + ε ≤ D_{u₂}(a)` for some `a ∈ (0, h)` and `ε > 0`, then
`meanFitness u₁ ≥ c(a, ε) * meanFitness u₂` where `c(a, ε) = (1 - ε * (h - a))⁻¹ > 1`. -/
lemma meanFitness_ge_mul_of_distFunc_add_le {h a : Fitness} {u₁ u₂ : FitnessLaw} {ε : ℝ}
    (hs₁ : supSupport u₁ = h) (hs₂ : supSupport u₂ = h)
    (hcomp : CompLtOrder h (u₁ : Measure Fitness) (u₂ : Measure Fitness))
    (ha0 : 0 < a) (hah : a < h) (hε : 0 < ε)
    (hD : distFunc u₁ a + ε ≤ distFunc u₂ a) :
    (1 - ε * ((h : ℝ) - (a : ℝ)))⁻¹ * meanFitness u₂ ≤ meanFitness u₁ ∧
      1 < (1 - ε * ((h : ℝ) - (a : ℝ)))⁻¹ := by
  have heps_le : ε ≤ distFunc u₂ a - distFunc u₁ a := by linarith
  have hD_le1 : distFunc u₂ a ≤ 1 := distFunc_le_one u₂ a
  have hD_nn : 0 ≤ distFunc u₁ a := distFunc_nonneg u₁ a
  have hha_lt1 : (h : ℝ) - (a : ℝ) < 1 := by
    have h0 : (0 : ℝ) < a := unitInterval.coe_pos.mpr ha0
    have h1 : (h : ℝ) ≤ 1 := unitInterval.le_one h
    linarith
  have hha_pos : 0 < (h : ℝ) - (a : ℝ) := sub_pos.mpr (Subtype.coe_lt_coe.mpr hah)
  have hprod_lt1 : ε * ((h : ℝ) - (a : ℝ)) < 1 := by
    have h1 : ε ≤ 1 := by linarith
    nlinarith
  have hden_pos : 0 < 1 - ε * ((h : ℝ) - (a : ℝ)) := sub_pos.mpr hprod_lt1
  have hc_gt1 : 1 < (1 - ε * ((h : ℝ) - (a : ℝ)))⁻¹ := by
    rw [one_lt_inv₀ hden_pos]
    linarith [mul_pos hε hha_pos]
  refine ⟨?_, hc_gt1⟩
  have hh_int : ∀ w : FitnessLaw, supSupport w ≤ h →
      (h : ℝ) - meanFitness w =
        ∫ x in Set.Iio h, ((h : ℝ) - (x : ℝ)) ∂(w : Measure Fitness) := by
    intro w hw
    have hae : (fun x : Fitness ↦ (h : ℝ) - (x : ℝ)) =ᵐ[(w : Measure Fitness)]
        (Set.Iio h).indicator (fun x : Fitness ↦ (h : ℝ) - (x : ℝ)) := by
      have hae_le := ae_le_supSupport w
      filter_upwards [hae_le] with x hx
      have hxh : x ≤ h := hx.trans hw
      rcases lt_or_eq_of_le hxh with hlt | heq
      · rw [Set.indicator_of_mem (Set.mem_Iio.mpr hlt)]
      · rw [heq, sub_self, Set.indicator_of_notMem (fun hm : h ∈ Set.Iio h ↦ lt_irrefl h hm)]
    rw [← integral_indicator measurableSet_Iio, ← integral_congr_ae hae,
      integral_sub (integrable_const _) (integrable_coe_fitness w)]
    simp [meanFitness_def]
  have hdiff_sub :
      (h : ℝ) - meanFitness u₂ - ((h : ℝ) - meanFitness u₁) =
        ∫ x in Set.Iio h, ((h : ℝ) - (x : ℝ)) ∂(u₂ : Measure Fitness) -
          ∫ x in Set.Iio h, ((h : ℝ) - (x : ℝ)) ∂(u₁ : Measure Fitness) := by
    rw [hh_int u₂ hs₂.le, hh_int u₁ hs₁.le]
  have hIic_sub : Set.Iic a ⊆ Set.Iio h := fun y hy ↦ (hy : y ≤ a).trans_lt hah
  have hunion : Set.Iic a ∪ Set.Ioo a h = Set.Iio h := by
    ext x; simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ioo, Set.mem_Iio]
    constructor
    · rintro (hxa | ⟨_, hxh⟩)
      · exact hxa.trans_lt hah
      · exact hxh
    · intro hxh
      rcases le_or_gt x a with hle | hgt
      · exact Or.inl hle
      · exact Or.inr ⟨hgt, hxh⟩
  have hdisj : Disjoint (Set.Iic a) (Set.Ioo a h) :=
    Set.disjoint_left.mpr fun x h1 h2 ↦ not_le_of_gt h2.1 h1
  have hint_fn : ∀ w : FitnessLaw,
      IntegrableOn (fun x : Fitness ↦ (h : ℝ) - (x : ℝ)) (Set.Iic a) (w : Measure Fitness) ∧
      IntegrableOn (fun x : Fitness ↦ (h : ℝ) - (x : ℝ)) (Set.Ioo a h) (w : Measure Fitness) := by
    intro w
    have hi : Integrable (fun x : Fitness ↦ (h : ℝ) - (x : ℝ)) (w : Measure Fitness) :=
      (integrable_const _).sub (integrable_coe_fitness w)
    exact ⟨hi.integrableOn, hi.integrableOn⟩
  have hsplit_int : ∀ w : FitnessLaw,
      ∫ x in Set.Iio h, ((h : ℝ) - (x : ℝ)) ∂(w : Measure Fitness) =
        (∫ x in Set.Iic a, ((h : ℝ) - (x : ℝ)) ∂(w : Measure Fitness)) +
          (∫ x in Set.Ioo a h, ((h : ℝ) - (x : ℝ)) ∂(w : Measure Fitness)) := by
    intro w
    rw [← hunion, setIntegral_union hdisj measurableSet_Ioo (hint_fn w).1 (hint_fn w).2]
  have hmono_set : ∀ (A : Set Fitness), MeasurableSet A → A ⊆ Set.Iio h →
      ∀ (f : Fitness → ℝ), (∀ x ∈ A, 0 ≤ f x) →
        IntegrableOn f A (u₂ : Measure Fitness) →
        ∫ x in A, f x ∂(u₁ : Measure Fitness) ≤ ∫ x in A, f x ∂(u₂ : Measure Fitness) := by
    intro A hA hAIio f hf_nn hf2
    have hle_m : (u₁ : Measure Fitness).restrict A ≤ (u₂ : Measure Fitness).restrict A := by
      refine Measure.le_iff.mpr fun s hs ↦ ?_
      rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
      exact hcomp (s ∩ A) (hs.inter hA) (Set.inter_subset_right.trans hAIio)
    have hf_ae_nn : 0 ≤ᵐ[(u₂ : Measure Fitness).restrict A] f :=
      (ae_restrict_mem hA).mono fun x hx ↦ hf_nn x hx
    exact integral_mono_measure hle_m hf_ae_nn hf2
  have hIoo_le :
      ∫ x in Set.Ioo a h, ((h : ℝ) - (x : ℝ)) ∂(u₁ : Measure Fitness) ≤
        ∫ x in Set.Ioo a h, ((h : ℝ) - (x : ℝ)) ∂(u₂ : Measure Fitness) :=
    hmono_set (Set.Ioo a h) measurableSet_Ioo (fun _ hx ↦ hx.2) _
      (fun x hx ↦ sub_nonneg.mpr (Subtype.coe_le_coe.mpr hx.2.le))
      (hint_fn u₂).2
  have hIic_diff :
      ((h : ℝ) - (a : ℝ)) * (distFunc u₂ a - distFunc u₁ a) ≤
        ∫ x in Set.Iic a, ((h : ℝ) - (x : ℝ)) ∂(u₂ : Measure Fitness) -
          ∫ x in Set.Iic a, ((h : ℝ) - (x : ℝ)) ∂(u₁ : Measure Fitness) := by
    have hle_m : (u₁ : Measure Fitness).restrict (Set.Iic a) ≤
        (u₂ : Measure Fitness).restrict (Set.Iic a) := by
      refine Measure.le_iff.mpr fun s hs ↦ ?_
      rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
      exact hcomp (s ∩ Set.Iic a) (hs.inter measurableSet_Iic)
        (Set.inter_subset_right.trans hIic_sub)
    have hlin_eq : ∀ w : FitnessLaw,
        ENNReal.ofReal (∫ x in Set.Iic a, ((h : ℝ) - (x : ℝ)) ∂(w : Measure Fitness)) =
          ∫⁻ x in Set.Iic a, ENNReal.ofReal ((h : ℝ) - (x : ℝ)) ∂(w : Measure Fitness) := by
      intro w
      rw [ofReal_integral_eq_lintegral_ofReal (hint_fn w).1]
      exact (ae_restrict_mem measurableSet_Iic).mono fun x hx ↦
        sub_nonneg.mpr (Subtype.coe_le_coe.mpr (hx.trans hah.le))
    have hconst_le :
        ENNReal.ofReal ((h : ℝ) - (a : ℝ)) *
            ((u₂ : Measure Fitness) (Set.Iic a) - (u₁ : Measure Fitness) (Set.Iic a)) +
          ∫⁻ x in Set.Iic a, ENNReal.ofReal ((h : ℝ) - (x : ℝ)) ∂(u₁ : Measure Fitness) ≤
          ∫⁻ x in Set.Iic a, ENNReal.ofReal ((h : ℝ) - (x : ℝ)) ∂(u₂ : Measure Fitness) := by
      let ν := (u₂ : Measure Fitness).restrict (Set.Iic a) -
        (u₁ : Measure Fitness).restrict (Set.Iic a)
      have hν_add : (u₁ : Measure Fitness).restrict (Set.Iic a) + ν =
          (u₂ : Measure Fitness).restrict (Set.Iic a) := by
        rw [add_comm]
        exact Measure.sub_add_cancel_of_le hle_m
      have hlin_add :
          ∫⁻ x, ENNReal.ofReal ((h : ℝ) - (x : ℝ)) ∂(u₂ : Measure Fitness).restrict (Set.Iic a) =
            ∫⁻ x, ENNReal.ofReal ((h : ℝ) - (x : ℝ)) ∂(u₁ : Measure Fitness).restrict (Set.Iic a) +
              ∫⁻ x, ENNReal.ofReal ((h : ℝ) - (x : ℝ)) ∂ν := by
        conv_lhs => rw [← hν_add]
        rw [lintegral_add_measure]
      rw [add_comm, hlin_add]
      refine add_le_add_right ?_ _
      have hν_compl_Iic : ν (Set.Iic a)ᶜ = 0 := by
        change ((u₂ : Measure Fitness).restrict (Set.Iic a) -
            (u₁ : Measure Fitness).restrict (Set.Iic a)) (Set.Iic a)ᶜ = 0
        rw [Measure.sub_apply measurableSet_Iic.compl hle_m,
          Measure.restrict_apply measurableSet_Iic.compl,
          Measure.restrict_apply measurableSet_Iic.compl,
          Set.compl_inter_self]
        simp
      have hs_ν : ν = ν.restrict (Set.Iic a) :=
        (Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hν_compl_Iic)).symm
      have hge_const : ∫⁻ _ in Set.Iic a, ENNReal.ofReal ((h : ℝ) - (a : ℝ)) ∂ν ≤
          ∫⁻ x, ENNReal.ofReal ((h : ℝ) - (x : ℝ)) ∂ν := by
        calc ∫⁻ _ in Set.Iic a, ENNReal.ofReal ((h : ℝ) - (a : ℝ)) ∂ν
            = ∫⁻ _, ENNReal.ofReal ((h : ℝ) - (a : ℝ)) ∂ν.restrict (Set.Iic a) := rfl
          _ = ∫⁻ _, ENNReal.ofReal ((h : ℝ) - (a : ℝ)) ∂ν := by rw [← hs_ν]
          _ ≤ ∫⁻ x, ENNReal.ofReal ((h : ℝ) - (x : ℝ)) ∂ν := by
              refine lintegral_mono_ae ?_
              filter_upwards [ae_iff.mpr hν_compl_Iic] with x hx
              exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (Subtype.coe_le_coe.mpr hx) _)
      refine le_trans ?_ hge_const
      rw [setLIntegral_const, Measure.sub_apply measurableSet_Iic hle_m,
        Measure.restrict_apply measurableSet_Iic, Measure.restrict_apply measurableSet_Iic,
        Set.inter_self]
    have hreal_const := ENNReal.toReal_mono (by
      rw [← hlin_eq u₂]
      exact ENNReal.ofReal_ne_top) hconst_le
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.sub_ne_top (measure_ne_top _ _)))
      (by rw [← hlin_eq u₁]; exact ENNReal.ofReal_ne_top),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hha_pos.le,
      ENNReal.toReal_sub_of_le (hcomp (Set.Iic a) measurableSet_Iic hIic_sub)
        (measure_ne_top _ _),
      ← hlin_eq u₁, ← hlin_eq u₂,
      ENNReal.toReal_ofReal (integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Iic).mono
        fun x hx ↦ sub_nonneg.mpr (Subtype.coe_le_coe.mpr (hx.trans hah.le)))),
      ENNReal.toReal_ofReal (integral_nonneg_of_ae ((ae_restrict_mem measurableSet_Iic).mono
        fun x hx ↦ sub_nonneg.mpr (Subtype.coe_le_coe.mpr (hx.trans hah.le))))] at hreal_const
    rw [distFunc_def, distFunc_def, Measure.real, Measure.real]
    linarith
  have hmean_gap : ((h : ℝ) - (a : ℝ)) * ε ≤ meanFitness u₁ - meanFitness u₂ := by
    have h1 : ((h : ℝ) - (a : ℝ)) * ε ≤ ((h : ℝ) - (a : ℝ)) * (distFunc u₂ a - distFunc u₁ a) :=
      mul_le_mul_of_nonneg_left heps_le hha_pos.le
    have h2 : meanFitness u₁ - meanFitness u₂ =
        (∫ x in Set.Iic a, ((h : ℝ) - (x : ℝ)) ∂(u₂ : Measure Fitness) -
          ∫ x in Set.Iic a, ((h : ℝ) - (x : ℝ)) ∂(u₁ : Measure Fitness)) +
        (∫ x in Set.Ioo a h, ((h : ℝ) - (x : ℝ)) ∂(u₂ : Measure Fitness) -
          ∫ x in Set.Ioo a h, ((h : ℝ) - (x : ℝ)) ∂(u₁ : Measure Fitness)) := by
      have := hdiff_sub
      rw [hsplit_int u₁, hsplit_int u₂] at this
      linarith
    linarith
  have h_mul : ε * ((h : ℝ) - (a : ℝ)) * meanFitness u₁ ≤
      meanFitness u₁ - meanFitness u₂ := by
    have h1 : ε * ((h : ℝ) - (a : ℝ)) * meanFitness u₁ ≤ ε * ((h : ℝ) - (a : ℝ)) * 1 :=
      mul_le_mul_of_nonneg_left (meanFitness_le_one u₁) (mul_nonneg hε.le hha_pos.le)
    linarith
  have hstep : meanFitness u₂ ≤ (1 - ε * ((h : ℝ) - (a : ℝ))) * meanFitness u₁ := by linarith
  rw [inv_mul_le_iff₀ hden_pos]
  exact hstep

end Papers.arxiv_2001_07033
