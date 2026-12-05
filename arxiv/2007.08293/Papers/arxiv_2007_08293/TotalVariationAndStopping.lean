module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Friedrich, Andreas Göbel, Martin S.
   Krejca, Marcus Pappik, "Polymer Dynamics via Cliques: New Conditions for Approximations",
   arXiv:2007.08293, https://arxiv.org/abs/2007.08293, DOI:
   https://doi.org/10.1016/j.tcs.2022.11.035. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.Probability.Process.Stopping
public import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Probability Total Variation Distance and Truncated Stopping Times

Self-contained bridge API on canonical `Mathlib` (`MeasureTheory.tvDist`,
`Submartingale.expected_stoppedValue_mono`) and `TauCeti`
(`TauCeti.MeasureTheory.Measure.TotalVariation.Basic`) carriers for `Papers.arxiv_2007_08293`:

1. **Probability total variation distance (`probTvDist`)**: `probTvDist μ ν = (1 / 2) * tvDist μ ν`
   together with symmetry, triangle inequality, Dirac specialization, and the event-supremum
   identity `probTvDist μ ν = ⨆ A, ⨆ (_ : MeasurableSet A), |μ.real A - ν.real A|` for probability
   measures.
2. **Truncated stopping times (`minStoppingTime`)**: `minStoppingTime τ n ω = (min (τ ω) n).toNat`
   together with measurability, integrability, optional stopping
   (`submartingale_integral_stoppedValue_min_ge`), and monotone convergence
   (`lintegral_stoppingTime_eq_iSup`).

These helpers operate directly on canonical `Mathlib` (`MeasureTheory.tvDist`, `Submartingale`) and
`TauCeti` (`MeasureTheory.etvDist_eq_two_mul_iSup_sub`, `MeasureTheory.tvDist_dirac_left`) carriers
so that `Papers.arxiv_2007_08293` builds cleanly under Lean `v4.36.0` without depending on
upstream modules requiring `v4.36.0` migration.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2007_08293

/-! ### 1. Probability Total Variation Distance -/

section ProbTvDist

variable {E : Type*} [MeasurableSpace E]

/-- Probability total variation distance `d_TV(μ, ν) = (1 / 2) * tvDist μ ν` on canonical
`Mathlib` `MeasureTheory.tvDist`. -/
noncomputable def probTvDist (μ ν : Measure E) : ℝ :=
  (1 / 2 : ℝ) * MeasureTheory.tvDist μ ν

lemma probTvDist_def (μ ν : Measure E) :
    probTvDist μ ν = (1 / 2 : ℝ) * MeasureTheory.tvDist μ ν := by rfl

@[simp]
theorem probTvDist_self (μ : Measure E) : probTvDist μ μ = 0 := by
  rw [probTvDist_def, MeasureTheory.tvDist_self, mul_zero]

theorem probTvDist_comm (μ ν : Measure E) : probTvDist μ ν = probTvDist ν μ := by
  rw [probTvDist_def, probTvDist_def, MeasureTheory.tvDist_comm]

theorem probTvDist_nonneg (μ ν : Measure E) : 0 ≤ probTvDist μ ν := by
  rw [probTvDist_def]
  exact mul_nonneg (by norm_num) MeasureTheory.tvDist_nonneg

theorem probTvDist_le_one (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    probTvDist μ ν ≤ 1 := by
  rw [probTvDist_def]
  have h := MeasureTheory.tvDist_le_add (μ := μ) (ν := ν)
  rw [probReal_univ, probReal_univ] at h
  linarith

theorem probTvDist_triangle (μ ν ρ : Measure E) [IsFiniteMeasure ν] :
    probTvDist μ ρ ≤ probTvDist μ ν + probTvDist ν ρ := by
  rw [probTvDist_def, probTvDist_def, probTvDist_def, ← mul_add]
  exact mul_le_mul_of_nonneg_left (MeasureTheory.tvDist_triangle μ ν ρ) (by norm_num)

theorem probTvDist_dirac_left (x : E) (ν : Measure E)
    [IsProbabilityMeasure ν] :
    probTvDist (Measure.dirac x) ν = 1 - ν.real {x} := by
  rw [probTvDist_def, MeasureTheory.tvDist_dirac_left]
  ring

private lemma ofReal_probTvDist_eq_iSup_sub (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ENNReal.ofReal (probTvDist μ ν) = ⨆ (A : Set E) (_ : MeasurableSet A), μ A - ν A := by
  have huniv : μ Set.univ = ν Set.univ := by simp
  have h2 : ENNReal.ofReal (MeasureTheory.tvDist μ ν) =
      2 * ⨆ (A : Set E) (_ : MeasurableSet A), μ A - ν A := by
    rw [MeasureTheory.ofReal_tvDist, MeasureTheory.etvDist_eq_two_mul_iSup_sub huniv]
  have htv_eq : ENNReal.ofReal (MeasureTheory.tvDist μ ν) =
      2 * ENNReal.ofReal (probTvDist μ ν) := by
    rw [probTvDist_def, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  rw [htv_eq] at h2
  have h2ne0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2netop : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  exact (ENNReal.mul_right_inj h2ne0 h2netop).mp h2

private lemma measureReal_sub_le_probTvDist (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {A : Set E} (hA : MeasurableSet A) :
    μ.real A - ν.real A ≤ probTvDist μ ν := by
  by_cases hle : μ.real A ≤ ν.real A
  · linarith [probTvDist_nonneg μ ν]
  · push Not at hle
    have hμν : ν A ≤ μ A := by
      by_contra hlt
      push Not at hlt
      have hreal : μ.real A ≤ ν.real A := by
        rw [measureReal_def, measureReal_def]
        exact ENNReal.toReal_mono (measure_ne_top ν A) hlt.le
      linarith
    have hsub_le : μ A - ν A ≤ ENNReal.ofReal (probTvDist μ ν) := by
      rw [ofReal_probTvDist_eq_iSup_sub]
      exact le_iSup_of_le A (le_iSup_of_le hA le_rfl)
    have htoReal : (μ A - ν A).toReal ≤ probTvDist μ ν := by
      calc (μ A - ν A).toReal
          ≤ (ENNReal.ofReal (probTvDist μ ν)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hsub_le
        _ = probTvDist μ ν := ENNReal.toReal_ofReal (probTvDist_nonneg μ ν)
    rw [ENNReal.toReal_sub_of_le hμν (measure_ne_top μ A)] at htoReal
    simpa only [measureReal_def] using htoReal

theorem abs_measureReal_sub_le_probTvDist (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {A : Set E} (hA : MeasurableSet A) :
    |μ.real A - ν.real A| ≤ probTvDist μ ν := by
  rw [abs_sub_le_iff]
  refine ⟨measureReal_sub_le_probTvDist μ ν hA, ?_⟩
  rw [probTvDist_comm]
  exact measureReal_sub_le_probTvDist ν μ hA

theorem probTvDist_eq_iSup_abs_measureReal_sub (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    probTvDist μ ν = ⨆ (A : Set E) (_ : MeasurableSet A), |μ.real A - ν.real A| := by
  have hbdd_inner : ∀ A : Set E,
      BddAbove (Set.range fun _ : MeasurableSet A ↦ |μ.real A - ν.real A|) := fun A ↦
    ⟨|μ.real A - ν.real A|, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩
  have hbdd_outer :
      BddAbove (Set.range fun A : Set E ↦ ⨆ (_ : MeasurableSet A), |μ.real A - ν.real A|) := by
    refine ⟨probTvDist μ ν, ?_⟩
    rintro _ ⟨A, rfl⟩
    dsimp only
    by_cases hA : MeasurableSet A
    · rw [ciSup_pos hA]
      exact abs_measureReal_sub_le_probTvDist μ ν hA
    · rw [ciSup_neg hA, Real.sSup_empty]
      exact probTvDist_nonneg μ ν
  refine le_antisymm ?_ ?_
  · have hsup_le :
        (⨆ (A : Set E) (_ : MeasurableSet A), μ A - ν A) ≤
          ENNReal.ofReal (⨆ (A : Set E) (_ : MeasurableSet A), |μ.real A - ν.real A|) := by
      refine iSup_le fun A ↦ iSup_le fun hA ↦ ?_
      have hreal_le : (μ A - ν A).toReal ≤
          ⨆ (B : Set E) (_ : MeasurableSet B), |μ.real B - ν.real B| := by
        have h1 : (μ A - ν A).toReal ≤ |μ.real A - ν.real A| := by
          by_cases hle : ν A ≤ μ A
          · rw [ENNReal.toReal_sub_of_le hle (measure_ne_top μ A), ← measureReal_def,
              ← measureReal_def]
            exact le_abs_self _
          · rw [tsub_eq_zero_of_le (le_of_not_ge hle), ENNReal.toReal_zero]
            exact abs_nonneg _
        have h2 : |μ.real A - ν.real A| ≤
            ⨆ (B : Set E) (_ : MeasurableSet B), |μ.real B - ν.real B| := by
          have hinner : |μ.real A - ν.real A| = ⨆ (_ : MeasurableSet A), |μ.real A - ν.real A| := by
            rw [ciSup_pos hA]
          rw [hinner]
          exact le_ciSup hbdd_outer A
        exact h1.trans h2
      have hne : μ A - ν A ≠ ⊤ :=
        ne_top_of_le_ne_top (measure_ne_top μ A) tsub_le_self
      rw [← ENNReal.ofReal_toReal hne]
      exact ENNReal.ofReal_le_ofReal hreal_le
    rw [← ofReal_probTvDist_eq_iSup_sub] at hsup_le
    have hsup_nn : 0 ≤ ⨆ (A : Set E) (_ : MeasurableSet A), |μ.real A - ν.real A| := by
      have h0 : |μ.real ∅ - ν.real ∅| = 0 := by simp
      have hinner : |μ.real ∅ - ν.real ∅| =
          ⨆ (_ : MeasurableSet (∅ : Set E)), |μ.real ∅ - ν.real ∅| := by
        rw [ciSup_pos MeasurableSet.empty]
      calc (0 : ℝ) = |μ.real ∅ - ν.real ∅| := h0.symm
        _ = ⨆ (_ : MeasurableSet (∅ : Set E)), |μ.real ∅ - ν.real ∅| := hinner
        _ ≤ _ := le_ciSup hbdd_outer ∅
    exact (ENNReal.ofReal_le_ofReal_iff hsup_nn).mp hsup_le
  · refine ciSup_le fun A ↦ ?_
    by_cases hA : MeasurableSet A
    · rw [ciSup_pos hA]
      exact abs_measureReal_sub_le_probTvDist μ ν hA
    · rw [ciSup_neg hA, Real.sSup_empty]
      exact probTvDist_nonneg μ ν

end ProbTvDist

/-! ### 2. Truncated Stopping Times and Optional Stopping -/

section TruncatedStopping

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}

/-- Truncated stopping time `τ ∧ n` taking values in `ℕ`. -/
noncomputable def minStoppingTime (τ : Ω → ℕ∞) (n : ℕ) (ω : Ω) : ℕ :=
  (min (τ ω) (n : ℕ∞)).toNat

lemma minStoppingTime_def (τ : Ω → ℕ∞) (n : ℕ) (ω : Ω) :
    minStoppingTime τ n ω = (min (τ ω) (n : ℕ∞)).toNat := by rfl

@[simp]
lemma minStoppingTime_zero (τ : Ω → ℕ∞) (ω : Ω) : minStoppingTime τ 0 ω = 0 := by
  simp [minStoppingTime_def]

lemma coe_minStoppingTime (τ : Ω → ℕ∞) (n : ℕ) (ω : Ω) :
    (minStoppingTime τ n ω : ℕ∞) = min (τ ω) (n : ℕ∞) := by
  rw [minStoppingTime_def]
  exact ENat.natCast_toNat (ne_top_of_le_ne_top (ENat.natCast_ne_top n) (min_le_right _ _))

lemma minStoppingTime_of_le {τ : Ω → ℕ∞} {n : ℕ} {ω : Ω} (h : τ ω ≤ (n : ℕ∞)) :
    minStoppingTime τ n ω = (τ ω).toNat := by
  simp [minStoppingTime_def, min_eq_left h]

lemma minStoppingTime_of_ge {τ : Ω → ℕ∞} {n : ℕ} {ω : Ω} (h : (n : ℕ∞) ≤ τ ω) :
    minStoppingTime τ n ω = n := by
  simp [minStoppingTime_def, min_eq_right h]

lemma minStoppingTime_le (τ : Ω → ℕ∞) (n : ℕ) (ω : Ω) : minStoppingTime τ n ω ≤ n := by
  have h : (minStoppingTime τ n ω : ℕ∞) ≤ (n : ℕ∞) := by
    rw [coe_minStoppingTime]
    exact min_le_right _ _
  exact_mod_cast h

lemma minStoppingTime_mono (τ : Ω → ℕ∞) (ω : Ω) :
    Monotone (fun n ↦ minStoppingTime τ n ω) := by
  intro a b hab
  have h : (minStoppingTime τ a ω : ℕ∞) ≤ (minStoppingTime τ b ω : ℕ∞) := by
    rw [coe_minStoppingTime, coe_minStoppingTime]
    exact min_le_min_left _ (ENat.natCast_le_natCast.mpr hab)
  exact_mod_cast h

lemma stoppedValue_minStoppingTime {β : Type*} (u : ℕ → Ω → β) (τ : Ω → ℕ∞) (n : ℕ) (ω : Ω) :
    stoppedValue u (fun ω' ↦ (minStoppingTime τ n ω' : ℕ∞)) ω =
      u (minStoppingTime τ n ω) ω := by
  simp [stoppedValue]

lemma isStoppingTime_minStoppingTime {τ : Ω → ℕ∞} (hτ : IsStoppingTime ℱ τ) (n : ℕ) :
    IsStoppingTime ℱ (fun ω ↦ (minStoppingTime τ n ω : ℕ∞)) := by
  have heq : (fun ω ↦ (minStoppingTime τ n ω : ℕ∞)) = fun ω ↦ min (τ ω) (n : ℕ∞) := by
    ext ω
    exact coe_minStoppingTime τ n ω
  rw [heq]
  exact hτ.min (isStoppingTime_const ℱ n)

lemma measurable_minStoppingTime {τ : Ω → ℕ∞} (hτ : IsStoppingTime ℱ τ) (n : ℕ) :
    Measurable (minStoppingTime τ n) := by
  refine measurable_to_countable' fun k ↦ ?_
  have hpre : minStoppingTime τ n ⁻¹' {k} =
      {ω | (minStoppingTime τ n ω : ℕ∞) = (k : ℕ∞)} := by
    ext ω
    simp
  rw [hpre]
  exact ℱ.le k _ ((isStoppingTime_minStoppingTime hτ n).measurableSet_eq k)

lemma measurable_toENNReal_stoppingTime {τ : Ω → ℕ∞} (hτ : IsStoppingTime ℱ τ) :
    Measurable (fun ω ↦ (τ ω : ℝ≥0∞)) := by
  have hτ_meas : Measurable τ := by
    refine measurable_to_countable' fun a ↦ ?_
    induction a with
    | top =>
      have htop : τ ⁻¹' {⊤} = (⋃ k : ℕ, {ω | τ ω = (k : ℕ∞)})ᶜ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion,
          Set.mem_ofPred_eq]
        cases h : τ ω with
        | top => simp
        | coe k => simp
      rw [htop]
      exact (MeasurableSet.iUnion fun k ↦ ℱ.le k _ (hτ.measurableSet_eq k)).compl
    | coe k =>
      exact ℱ.le k _ (hτ.measurableSet_eq k)
  have hcoe : Measurable (ENat.toENNReal : ℕ∞ → ℝ≥0∞) := measurable_of_countable _
  exact hcoe.comp hτ_meas

lemma integrable_minStoppingTime [IsFiniteMeasure μ] {τ : Ω → ℕ∞}
    (hτ : IsStoppingTime ℱ τ) (n : ℕ) :
    Integrable (fun ω ↦ (minStoppingTime τ n ω : ℝ)) μ := by
  refine Integrable.of_bound
    ((measurable_from_top.comp (measurable_minStoppingTime hτ n)).aestronglyMeasurable)
    (n : ℝ) (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast minStoppingTime_le τ n ω

theorem submartingale_integral_stoppedValue_min_ge [SigmaFiniteFiltration μ ℱ]
    {M : ℕ → Ω → ℝ} (hM : Submartingale M ℱ μ) {τ : Ω → ℕ∞}
    (hτ : IsStoppingTime ℱ τ) (n : ℕ) :
    ∫ ω, M 0 ω ∂μ ≤ ∫ ω, stoppedValue M (fun ω' ↦ (minStoppingTime τ n ω' : ℕ∞)) ω ∂μ := by
  have hle : (fun _ : Ω ↦ (0 : ℕ∞)) ≤ fun ω ↦ (minStoppingTime τ n ω : ℕ∞) := fun _ ↦ bot_le
  have hbdd : ∀ ω, (minStoppingTime τ n ω : ℕ∞) ≤ (n : ℕ∞) := fun ω ↦ by
    rw [coe_minStoppingTime]
    exact min_le_right _ _
  have hmono := hM.expected_stoppedValue_mono (isStoppingTime_const ℱ (0 : ℕ))
    (isStoppingTime_minStoppingTime hτ n) hle hbdd
  simpa [stoppedValue] using hmono

theorem lintegral_stoppingTime_eq_iSup [IsFiniteMeasure μ] {τ : Ω → ℕ∞}
    (hτ : IsStoppingTime ℱ τ) :
    ∫⁻ ω, (τ ω : ℝ≥0∞) ∂μ = ⨆ n : ℕ, ENNReal.ofReal (∫ ω, (minStoppingTime τ n ω : ℝ) ∂μ) := by
  have hmeas : ∀ n : ℕ, Measurable fun ω ↦ ((minStoppingTime τ n ω : ℕ) : ℝ≥0∞) := fun n ↦
    (measurable_of_countable _).comp (measurable_minStoppingTime hτ n)
  have hmono : Monotone fun n : ℕ ↦ fun ω ↦ ((minStoppingTime τ n ω : ℕ) : ℝ≥0∞) :=
    fun a b hab ω ↦ Nat.cast_le.mpr (minStoppingTime_mono τ ω hab)
  have hsup : (fun ω ↦ (τ ω : ℝ≥0∞)) = fun ω ↦ ⨆ n : ℕ, ((minStoppingTime τ n ω : ℕ) : ℝ≥0∞) := by
    ext ω
    cases h : τ ω with
    | top =>
      simp only [ENat.toENNReal_top]
      symm
      rw [iSup_eq_top]
      intro b hb
      obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt hb.ne
      refine ⟨k, ?_⟩
      simpa [minStoppingTime_def, h] using hk
    | coe k =>
      symm
      refine le_antisymm (iSup_le fun n ↦ ?_) ?_
      · have hle : minStoppingTime τ n ω ≤ k := by
          have : (minStoppingTime τ n ω : ℕ∞) ≤ (k : ℕ∞) := by
            rw [coe_minStoppingTime, h]
            exact min_le_left _ _
          exact_mod_cast this
        simpa using (Nat.cast_le (α := ℝ≥0∞)).mpr hle
      · refine le_iSup_of_le k ?_
        simp [minStoppingTime_def, h]
  rw [hsup, lintegral_iSup hmeas hmono]
  refine iSup_congr fun n ↦ ?_
  have hint := integrable_minStoppingTime (μ := μ) hτ n
  rw [ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun ω ↦ Nat.cast_nonneg _)]
  refine lintegral_congr fun ω ↦ ?_
  simp

end TruncatedStopping

end Papers.arxiv_2007_08293
