module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason Gaitonde, Eva Tardos, "Virtues of
   Patience in Strategic Queuing Systems", arXiv:2011.10205 (v1),
   https://arxiv.org/abs/2011.10205. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.ShiftedGeometricTail
public import PaperLib.Probability.Martingale.NegativeDriftMoments

import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.Analysis.SpecialFunctions.Exp.Chord
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.Probability.Moments.Azuma

/-!
# Appendix A Probability Tools and Concentration Inequalities

This module formalizes Appendix A of Gaitonde and Tardos (`arXiv:2011.10205v1`) under standard
Lean axioms, together with counterexamples documenting the two repaired typos in the appendix.

## Main declarations

* `Papers.arxiv_2011_10205.first_borel_cantelli` (`_eventually_notMem`): First Borel–Cantelli.
* `Papers.arxiv_2011_10205.azuma_hoeffding_predictable` (`_width`),
  `Papers.arxiv_2011_10205.measureReal_sum_le_of_condExp_ge`,
  `Papers.arxiv_2011_10205.measureReal_sum_ge_of_condExp_le`,
  `Papers.arxiv_2011_10205.exists_martingale_diff_violating_unsquared_azuma`: predictable
  Azuma–Hoeffding, `[0, M]`-window bounds, and unsquared counterexample.
* `Papers.arxiv_2011_10205.witt_shiftedGeometric_lower_tail` (`_le`),
  `Papers.arxiv_2011_10205.witt_shiftedGeometric_upper_tail` (`_ge`),
  `Papers.arxiv_2011_10205.witt_weighted_shiftedGeometric_lower_tail` / `_upper_tail`,
  `Papers.arxiv_2011_10205.uniform_maximal_shiftedGeometric_tail` (`_Icc`): Witt tail bounds.
* `Papers.arxiv_2011_10205.pemantle_rosenthal_uniform_moment` (`_of_integrable`, `_ae_le`,
  `_zero`), `Papers.arxiv_2011_10205.ae_le_threshold_of_strict_neg_drift_of_le_rpow`,
  `Papers.arxiv_2011_10205.exists_neg_drift_unbounded_without_init_control`,
  `Papers.arxiv_2011_10205.exists_neg_drift_infinite_moment_all_steps`: Pemantle–Rosenthal.

## Source correspondence & notes

* Appendix A (`arXiv:2011.10205v1`): Lemma A.1 (`first_borel_cantelli`),
  Lemma A.2 (`azuma_hoeffding_predictable`, unsquared `‖B_k - A_k‖_∞` repaired to
  `‖B_k - A_k‖_∞^2`), Lemma A.3, Proposition A.1, and Theorem A.2
  (`pemantle_rosenthal_uniform_moment`, omitted initial-state condition repaired via `X 0`).
-/

public section

namespace Papers.arxiv_2011_10205

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

universe u

/-! ### First Borel–Cantelli lemma -/

/-- Eventual complement form of the First Borel–Cantelli lemma (`∑' i, P.real (A i) < ∞`). -/
theorem first_borel_cantelli_eventually_notMem {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {A : ℕ → Set Ω} (hsum : Summable (fun i ↦ P.real (A i))) :
    ∀ᵐ ω ∂P, ∀ᶠ i in atTop, ω ∉ A i := by
  rw [ae_iff]; refine measure_mono_null (fun ω hω ↦ ?_)
    (measure_limsup_eq_zero_of_summable_measureReal hsum)
  rw [mem_limsup_iff_frequently_mem]; simpa [Filter.Frequently] using hω

/-- First Borel–Cantelli lemma: if `∑' i, P.real (A i) < ∞`, a.e. finitely many `A i` occur. -/
theorem first_borel_cantelli {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {A : ℕ → Set Ω} (hsum : Summable (fun i ↦ P.real (A i))) :
    ∀ᵐ ω ∂P, {i : ℕ | ω ∈ A i}.Finite := by
  filter_upwards [first_borel_cantelli_eventually_notMem hsum] with ω hω
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hω
  exact (Finset.range N).finite_toSet.subset fun i hi ↦
    Finset.mem_coe.mpr (Finset.mem_range.mpr (by by_contra hge; exact hN i (by omega) hi))

/-! ### Azuma–Hoeffding inequality with predictable random bounds -/

private lemma ae_bounds_of_predictable_martingale_diff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {A B Δ : Ω → ℝ} {c : ℝ} (hΔ_int : Integrable Δ P) (hΔ_mean : P[Δ | m] =ᵐ[P] 0)
    (hA_meas : StronglyMeasurable[m] A) (hB_meas : StronglyMeasurable[m] B)
    (hAB : ∀ᵐ ω ∂P, A ω ≤ Δ ω ∧ Δ ω ≤ B ω) (hc : 0 ≤ c) (hw : ∀ᵐ ω ∂P, B ω - A ω ≤ c) :
    ∀ᵐ ω ∂P, A ω ≤ 0 ∧ 0 ≤ B ω ∧ |A ω| ≤ c ∧ |B ω| ≤ c ∧ |Δ ω| ≤ c := by
  have hA_int : Integrable A P := (hΔ_int.norm.add (integrable_const c)).mono'
    (hA_meas.mono hm).aestronglyMeasurable (by
      filter_upwards [hAB, hw] with ω h1 h2; rw [Real.norm_eq_abs, Pi.add_apply, Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [neg_abs_le (Δ ω)], by linarith [le_abs_self (Δ ω)]⟩)
  have hB_int : Integrable B P := (hΔ_int.norm.add (integrable_const c)).mono'
    (hB_meas.mono hm).aestronglyMeasurable (by
      filter_upwards [hAB, hw] with ω h1 h2; rw [Real.norm_eq_abs, Pi.add_apply, Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [neg_abs_le (Δ ω)], by linarith [le_abs_self (Δ ω)]⟩)
  have hA_le_zero : A ≤ᵐ[P] 0 := by
    filter_upwards [condExp_mono (m := m) hA_int hΔ_int (hAB.mono fun _ h ↦ h.1), hΔ_mean]
      with ω h1 h2; rwa [condExp_of_stronglyMeasurable hm hA_meas hA_int, h2] at h1
  have hB_nonneg : (0 : Ω → ℝ) ≤ᵐ[P] B := by
    filter_upwards [condExp_mono (m := m) hΔ_int hB_int (hAB.mono fun _ h ↦ h.2), hΔ_mean]
      with ω h1 h2; rwa [condExp_of_stronglyMeasurable hm hB_meas hB_int, h2] at h1
  filter_upwards [hA_le_zero, hB_nonneg, hAB, hw] with ω hA0 h0B h1 h2
  change A ω ≤ 0 at hA0; change 0 ≤ B ω at h0B
  exact ⟨hA0, h0B, abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
    abs_le.mpr ⟨by linarith, by linarith⟩⟩

private lemma condExp_exp_mul_le_of_predictable_bounds {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {A B Δ : Ω → ℝ} {c : ℝ} (hΔ_int : Integrable Δ P) (hΔ_mean : P[Δ | m] =ᵐ[P] 0)
    (hA_meas : StronglyMeasurable[m] A) (hB_meas : StronglyMeasurable[m] B)
    (hAB : ∀ᵐ ω ∂P, A ω ≤ Δ ω ∧ Δ ω ≤ B ω) (hc : 0 ≤ c) (hw : ∀ᵐ ω ∂P, B ω - A ω ≤ c) (r : ℝ) :
    Integrable (fun ω ↦ Real.exp (r * Δ ω)) P ∧
      P[fun ω ↦ Real.exp (r * Δ ω) | m] ≤ᵐ[P] fun _ ↦ Real.exp (r ^ 2 * c ^ 2 / 8) := by
  classical
  have hbds := ae_bounds_of_predictable_martingale_diff hm hΔ_int hΔ_mean hA_meas hB_meas hAB hc hw
  have hexp_int : Integrable (fun ω ↦ Real.exp (r * Δ ω)) P := by
    refine (integrable_const (Real.exp (|r| * c))).mono'
      (Real.continuous_exp.comp_aestronglyMeasurable (hΔ_int.aestronglyMeasurable.const_mul r)) ?_
    filter_upwards [hbds] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    exact (le_abs_self _).trans
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hω.2.2.2.2 (abs_nonneg r))
  refine ⟨hexp_int, ?_⟩
  let S : Set Ω := {ω | A ω < B ω}
  have hS_m : MeasurableSet[m] S := measurableSet_lt hA_meas.measurable hB_meas.measurable
  let α_raw : Ω → ℝ :=
    fun ω ↦ (B ω * Real.exp (r * A ω) - A ω * Real.exp (r * B ω)) / (B ω - A ω)
  let β_raw : Ω → ℝ := fun ω ↦ (Real.exp (r * B ω) - Real.exp (r * A ω)) / (B ω - A ω)
  let α_fn : Ω → ℝ := S.piecewise α_raw fun _ ↦ 1; let β_fn : Ω → ℝ := S.piecewise β_raw fun _ ↦ 0
  have hEA_sm := Real.continuous_exp.comp_stronglyMeasurable (hA_meas.const_mul r)
  have hEB_sm := Real.continuous_exp.comp_stronglyMeasurable (hB_meas.const_mul r)
  have hα_sm : StronglyMeasurable[m] α_fn := StronglyMeasurable.piecewise hS_m
    (((hB_meas.mul hEA_sm).sub (hA_meas.mul hEB_sm)).div (hB_meas.sub hA_meas))
    stronglyMeasurable_const
  have hβ_sm : StronglyMeasurable[m] β_fn := StronglyMeasurable.piecewise hS_m
    ((hEB_sm.sub hEA_sm).div (hB_meas.sub hA_meas)) stronglyMeasurable_const
  let K : ℝ := Real.exp (r ^ 2 * c ^ 2 / 8)
  have hα_bds : ∀ᵐ ω ∂P, 0 ≤ α_fn ω ∧ α_fn ω ≤ K := by
    filter_upwards [hbds, hw] with ω ⟨hA0, h0B, _, _, _⟩ hwω
    by_cases hlt : A ω < B ω
    · have hmem : ω ∈ S := hlt
      simp only [α_fn, Set.piecewise_eq_of_mem _ _ _ hmem, α_raw]
      have hba : 0 < B ω - A ω := sub_pos.mpr hlt
      have hnn : 0 ≤ (B ω * Real.exp (r * A ω) - A ω * Real.exp (r * B ω)) / (B ω - A ω) :=
        div_nonneg (by nlinarith [Real.exp_pos (r * A ω), Real.exp_pos (r * B ω)]) hba.le
      refine ⟨hnn, (TauCeti.Probability.chord_le_exp hA0 h0B hlt r).trans (Real.exp_le_exp.mpr ?_)⟩
      have hsq : (B ω - A ω) ^ 2 ≤ c ^ 2 := sq_le_sq' (by linarith) hwω
      rw [coe_nnNorm, Real.norm_eq_abs, abs_of_pos hba,
        show ((B ω - A ω) / 2) ^ 2 * r ^ 2 / 2 = r ^ 2 * (B ω - A ω) ^ 2 / 8 by ring]
      nlinarith [sq_nonneg r]
    · have hnmem : ω ∉ S := hlt; simp only [α_fn, Set.piecewise_eq_of_notMem _ _ _ hnmem]
      exact ⟨zero_le_one, Real.one_le_exp (by positivity)⟩
  have hα_int : Integrable α_fn P :=
    (integrable_const K).mono' (hα_sm.mono hm).aestronglyMeasurable
      (hα_bds.mono fun _ hω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg hω.1]; exact hω.2)
  have hβΔ_int : Integrable (fun ω ↦ β_fn ω * Δ ω) P := by
    refine (integrable_const (2 * Real.exp (|r| * c))).mono'
      ((hβ_sm.mono hm).aestronglyMeasurable.mul hΔ_int.aestronglyMeasurable) ?_
    filter_upwards [hbds, hAB] with ω ⟨_, _, hAc, hBc, _⟩ hABω
    by_cases hlt : A ω < B ω
    · have hmem : ω ∈ S := hlt
      simp only [β_fn, Set.piecewise_eq_of_mem _ _ _ hmem, β_raw]
      have hba : 0 < B ω - A ω := sub_pos.mpr hlt
      have hratio : |Δ ω / (B ω - A ω)| ≤ 1 := by
        rw [abs_div, abs_of_pos hba, div_le_one hba, abs_le]
        exact ⟨by linarith [hABω.1], by linarith [hABω.2]⟩
      have heA : Real.exp (r * A ω) ≤ Real.exp (|r| * c) :=
        Real.exp_le_exp.mpr ((le_abs_self _).trans
          (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hAc (abs_nonneg r)))
      have heB : Real.exp (r * B ω) ≤ Real.exp (|r| * c) :=
        Real.exp_le_exp.mpr ((le_abs_self _).trans
          (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hBc (abs_nonneg r)))
      rw [Real.norm_eq_abs, show ((Real.exp (r * B ω) - Real.exp (r * A ω)) / (B ω - A ω)) * Δ ω =
        (Real.exp (r * B ω) - Real.exp (r * A ω)) * (Δ ω / (B ω - A ω)) by ring, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hratio).trans (abs_sub_le_iff.mpr
        ⟨by linarith [Real.exp_pos (r * A ω)], by linarith [Real.exp_pos (r * B ω)]⟩)
    · have hnmem : ω ∉ S := hlt
      simp only [β_fn, Set.piecewise_eq_of_notMem _ _ _ hnmem, zero_mul, norm_zero]; positivity
  have hptw : (fun ω ↦ Real.exp (r * Δ ω)) ≤ᵐ[P] fun ω ↦ α_fn ω + β_fn ω * Δ ω := by
    filter_upwards [hbds, hAB] with ω ⟨hA0, h0B, _, _, _⟩ hABω
    by_cases hlt : A ω < B ω
    · have hmem : ω ∈ S := hlt
      simp only [α_fn, β_fn, Set.piecewise_eq_of_mem _ _ _ hmem, α_raw, β_raw]
      exact Real.exp_mul_le_add_mul hlt ⟨hABω.1, hABω.2⟩ r
    · have hnmem : ω ∉ S := hlt
      simp [α_fn, β_fn, Set.piecewise_eq_of_notMem _ _ _ hnmem,
        (by linarith [hABω.1, hABω.2] : Δ ω = 0)]
  have hpull : P[fun ω ↦ β_fn ω * Δ ω | m] =ᵐ[P] fun ω ↦ β_fn ω * P[Δ | m] ω :=
    condExp_mul_of_stronglyMeasurable_left hβ_sm hβΔ_int hΔ_int
  filter_upwards [condExp_mono (m := m) hexp_int (hα_int.add hβΔ_int) hptw,
    condExp_add hα_int hβΔ_int m, hpull, hΔ_mean, hα_bds] with ω h1 h2 h3 h4 h5
  rw [h2, Pi.add_apply, condExp_of_stronglyMeasurable hm hα_sm hα_int, h3, h4, Pi.zero_apply,
    mul_zero, add_zero] at h1; exact h1.trans h5.2

private lemma integrable_and_mgf_sum_le_of_predictable_bounds {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {A B Δ : ℕ → Ω → ℝ}
    {c : ℕ → ℝ} (n : ℕ) (hΔ_meas : ∀ k < n, StronglyMeasurable[ℱ (k + 1)] (Δ k))
    (hΔ_int : ∀ k < n, Integrable (Δ k) P) (hΔ_mean : ∀ k < n, P[Δ k | ℱ k] =ᵐ[P] 0)
    (hA_meas : ∀ k < n, StronglyMeasurable[ℱ k] (A k))
    (hB_meas : ∀ k < n, StronglyMeasurable[ℱ k] (B k))
    (hAB : ∀ k < n, ∀ᵐ ω ∂P, A k ω ≤ Δ k ω ∧ Δ k ω ≤ B k ω) (hc : ∀ k < n, 0 ≤ c k)
    (hw : ∀ k < n, ∀ᵐ ω ∂P, B k ω - A k ω ≤ c k) (r : ℝ) :
    Integrable (fun ω ↦ Real.exp (r * ∑ k ∈ Finset.range n, Δ k ω)) P ∧
      ∫ ω, Real.exp (r * ∑ k ∈ Finset.range n, Δ k ω) ∂P ≤
        Real.exp (r ^ 2 * (∑ k ∈ Finset.range n, (c k) ^ 2) / 8) := by
  induction n with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, mul_zero, Real.exp_zero, zero_div]
            exact ⟨integrable_const 1, by simp [probReal_univ]⟩
  | succ m ih =>
    obtain ⟨hint_m, hmgf_m⟩ := ih (fun k hk ↦ hΔ_meas k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hΔ_int k (Nat.lt_succ_of_lt hk)) (fun k hk ↦ hΔ_mean k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hA_meas k (Nat.lt_succ_of_lt hk)) (fun k hk ↦ hB_meas k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hAB k (Nat.lt_succ_of_lt hk)) (fun k hk ↦ hc k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hw k (Nat.lt_succ_of_lt hk))
    have hlt_m : m < m + 1 := Nat.lt_succ_self m
    obtain ⟨hW_int, hW_ce⟩ := condExp_exp_mul_le_of_predictable_bounds (ℱ.le m) (hΔ_int m hlt_m)
      (hΔ_mean m hlt_m) (hA_meas m hlt_m) (hB_meas m hlt_m) (hAB m hlt_m) (hc m hlt_m)
      (hw m hlt_m) r
    have hbds_m := ae_bounds_of_predictable_martingale_diff (ℱ.le m) (hΔ_int m hlt_m)
      (hΔ_mean m hlt_m) (hA_meas m hlt_m) (hB_meas m hlt_m) (hAB m hlt_m) (hc m hlt_m)
      (hw m hlt_m)
    let Z : Ω → ℝ := fun ω ↦ Real.exp (r * ∑ k ∈ Finset.range m, Δ k ω)
    let W : Ω → ℝ := fun ω ↦ Real.exp (r * Δ m ω)
    have hZ_sm : StronglyMeasurable[ℱ m] Z := Real.continuous_exp.comp_stronglyMeasurable
      ((Finset.stronglyMeasurable_fun_sum _ fun k hk ↦
        (hΔ_meas k (Nat.lt_succ_of_lt (Finset.mem_range.mp hk))).mono
          (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk)))).const_mul r)
    have hZW_int : Integrable (fun ω ↦ Z ω * W ω) P := by
      refine (hint_m.const_mul (Real.exp (|r| * c m))).mono'
        (hint_m.aestronglyMeasurable.mul hW_int.aestronglyMeasurable) ?_
      filter_upwards [hbds_m] with ω hω
      have hW_le : W ω ≤ Real.exp (|r| * c m) := Real.exp_le_exp.mpr ((le_abs_self _).trans
        (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hω.2.2.2.2 (abs_nonneg r)))
      rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)),
        mul_comm (Real.exp (|r| * c m))]
      exact mul_le_mul_of_nonneg_left hW_le (Real.exp_nonneg _)
    rw [show (fun ω ↦ Real.exp (r * ∑ k ∈ Finset.range (m + 1), Δ k ω)) = fun ω ↦ Z ω * W ω by
      ext ω; simp [Z, W, Finset.sum_range_succ, mul_add, Real.exp_add]]
    refine ⟨hZW_int, (TauCeti.MeasureTheory.integral_mul_le_of_condExp_le (ℱ.le m)
      hZ_sm.aestronglyMeasurable (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _)
      hint_m hW_int hZW_int hW_ce).trans ((mul_le_mul_of_nonneg_left hmgf_m
        (Real.exp_nonneg _)).trans_eq ?_)⟩
    rw [← Real.exp_add, Finset.sum_range_succ]; congr 1; ring

/-- Azuma–Hoeffding inequality with predictable random bounds (`c_k` width form): for centered
`ℱ (k + 1)`-adapted increments `Δ k ∈ [A k, B k]` with `B k - A k ≤ c k` (`0 ≤ c k`, `t ≥ 0`). -/
theorem azuma_hoeffding_predictable_width {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {A B Δ : ℕ → Ω → ℝ} {c : ℕ → ℝ} (n : ℕ)
    (hΔ_meas : ∀ k < n, StronglyMeasurable[ℱ (k + 1)] (Δ k))
    (hΔ_int : ∀ k < n, Integrable (Δ k) P) (hΔ_mean : ∀ k < n, P[Δ k | ℱ k] =ᵐ[P] 0)
    (hA_meas : ∀ k < n, StronglyMeasurable[ℱ k] (A k))
    (hB_meas : ∀ k < n, StronglyMeasurable[ℱ k] (B k))
    (hAB : ∀ k < n, ∀ᵐ ω ∂P, A k ω ≤ Δ k ω ∧ Δ k ω ≤ B k ω) (hc : ∀ k < n, 0 ≤ c k)
    (hw : ∀ k < n, ∀ᵐ ω ∂P, B k ω - A k ω ≤ c k) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ ∑ k ∈ Finset.range n, Δ k ω} ≤
      Real.exp (-2 * t ^ 2 / ∑ k ∈ Finset.range n, (c k) ^ 2) := by
  let V : ℝ := ∑ k ∈ Finset.range n, (c k) ^ 2
  have hV_nn : 0 ≤ V := Finset.sum_nonneg fun k _ ↦ sq_nonneg (c k)
  rcases hV_nn.eq_or_lt with hV0 | hV_pos
  · rcases ht.eq_or_lt with rfl | ht_pos
    · simp [V, ← hV0]
    · have hc_zero : ∀ k ∈ Finset.range n, c k = 0 := fun k hk ↦ sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (c j)).mp hV0.symm k hk)
      have hΔ_zero : ∀ k ∈ Finset.range n, ∀ᵐ ω ∂P, Δ k ω = 0 := fun k hk ↦ by
        let hlt : k < n := Finset.mem_range.mp hk
        filter_upwards [ae_bounds_of_predictable_martingale_diff (ℱ.le k) (hΔ_int k hlt)
          (hΔ_mean k hlt) (hA_meas k hlt) (hB_meas k hlt) (hAB k hlt) (hc k hlt)
          (hw k hlt)] with ω hω
        exact abs_nonpos_iff.mp (hω.2.2.2.2.trans_eq (hc_zero k hk))
      rw [← Finset.eventually_all] at hΔ_zero
      have hsub : {ω | t ≤ ∑ k ∈ Finset.range n, Δ k ω} ⊆ {ω | ¬ ∑ k ∈ Finset.range n, Δ k ω = 0} :=
        fun _ (hω : t ≤ _) (h0 : _ = 0) ↦ by linarith
      rw [measureReal_def, measure_mono_null hsub (ae_iff.mp (hΔ_zero.mono fun _ ↦
        Finset.sum_eq_zero)), ENNReal.toReal_zero]; exact Real.exp_nonneg _
  · let r : ℝ := 4 * t / V
    obtain ⟨hint, hmgf⟩ := integrable_and_mgf_sum_le_of_predictable_bounds n
      hΔ_meas hΔ_int hΔ_mean hA_meas hB_meas hAB hc hw r
    refine (measure_ge_le_exp_mul_mgf t (div_nonneg (by positivity) hV_pos.le) hint).trans
      ((mul_le_mul_of_nonneg_left hmgf (Real.exp_nonneg _)).trans_eq ?_)
    rw [← Real.exp_add]; congr 1; dsimp only [r, V] at hV_pos ⊢; field_simp [hV_pos.ne']; ring

/-- Azuma–Hoeffding inequality with predictable random bounds (`L^∞` form): for `ℱ (k + 1)`-adapted
martingale differences `Δ k ∈ [A k, B k]` with `eLpNorm (B k - A k) ⊤ P ≠ ⊤` (`t ≥ 0`). -/
theorem azuma_hoeffding_predictable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {A B Δ : ℕ → Ω → ℝ} (n : ℕ)
    (hΔ_meas : ∀ k < n, StronglyMeasurable[ℱ (k + 1)] (Δ k))
    (hΔ_int : ∀ k < n, Integrable (Δ k) P) (hΔ_mean : ∀ k < n, P[Δ k | ℱ k] =ᵐ[P] 0)
    (hA_meas : ∀ k < n, StronglyMeasurable[ℱ k] (A k))
    (hB_meas : ∀ k < n, StronglyMeasurable[ℱ k] (B k))
    (hAB : ∀ k < n, ∀ᵐ ω ∂P, A k ω ≤ Δ k ω ∧ Δ k ω ≤ B k ω)
    (h_essSup : ∀ k < n, eLpNorm (fun ω ↦ B k ω - A k ω) ⊤ P ≠ ⊤) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ ∑ k ∈ Finset.range n, Δ k ω} ≤ Real.exp (-2 * t ^ 2 /
      ∑ k ∈ Finset.range n, ((eLpNorm (fun ω ↦ B k ω - A k ω) ⊤ P).toReal) ^ 2) := by
  refine azuma_hoeffding_predictable_width n hΔ_meas hΔ_int hΔ_mean hA_meas hB_meas hAB
    (fun _ _ ↦ ENNReal.toReal_nonneg) (fun k hk ↦ ?_) ht
  have haesm : AEStronglyMeasurable (fun ω ↦ B k ω - A k ω) P :=
    (((hB_meas k hk).sub (hA_meas k hk)).mono (ℱ.le k)).aestronglyMeasurable
  filter_upwards [ae_le_eLpNormEssSup (f := fun ω ↦ B k ω - A k ω) (μ := P)] with ω hω
  rw [← eLpNorm_exponent_top haesm] at hω
  refine (?_ : B k ω - A k ω ≤ (‖B k ω - A k ω‖ₑ).toReal).trans
    (ENNReal.toReal_mono (h_essSup k hk) hω)
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)]; exact le_abs_self _

/-- Lower-tail Azuma bound for `[0, M]`-valued processes with `P[Y k | ℱ k] ≥ᵐ μ_val`. -/
theorem measureReal_sum_le_of_condExp_ge {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {Y : ℕ → Ω → ℝ} {w : ℕ} {M μ_val u : ℝ}
    (hM : 0 < M) (hu : 0 ≤ u) (hY_meas : ∀ k < w, StronglyMeasurable[ℱ (k + 1)] (Y k))
    (hY_mem : ∀ k < w, ∀ᵐ ω ∂P, Y k ω ∈ Icc 0 M)
    (hY_ce : ∀ k < w, (fun _ ↦ μ_val) ≤ᵐ[P] P[Y k | ℱ k]) :
    P.real {ω | ∑ k ∈ Finset.range w, Y k ω ≤ (w : ℝ) * μ_val - u} ≤
      Real.exp (-2 * u ^ 2 / ((w : ℝ) * M ^ 2)) := by
  have hY_int : ∀ k < w, Integrable (Y k) P := fun k hk ↦
    (integrable_const M).mono' ((hY_meas k hk).mono (ℱ.le (k + 1))).aestronglyMeasurable
      ((hY_mem k hk).mono fun _ hω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg hω.1]; exact hω.2)
  let Δ : ℕ → Ω → ℝ := fun k ω ↦ P[Y k | ℱ k] ω - Y k ω
  have hazuma := azuma_hoeffding_predictable_width (c := fun _ ↦ M) w
    (A := fun k ω ↦ P[Y k | ℱ k] ω - M) (B := fun k ω ↦ P[Y k | ℱ k] ω) (Δ := Δ)
    (fun k hk ↦ (stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_succ k))).sub (hY_meas k hk))
    (fun k hk ↦ integrable_condExp.sub (hY_int k hk))
    (fun k hk ↦ by
      have hce_int : Integrable (P[Y k | ℱ k]) P := integrable_condExp
      filter_upwards [condExp_sub hce_int (hY_int k hk) (ℱ k)] with ω hω
      change P[P[Y k | ℱ k] - Y k | ℱ k] ω = 0
      rw [hω, Pi.sub_apply,
        condExp_of_stronglyMeasurable (ℱ.le k) stronglyMeasurable_condExp hce_int, sub_self])
    (fun _ _ ↦ stronglyMeasurable_condExp.sub stronglyMeasurable_const)
    (fun _ _ ↦ stronglyMeasurable_condExp)
    (fun k hk ↦ (hY_mem k hk).mono fun _ hω ↦ ⟨by dsimp [Δ]; linarith [hω.2],
      by dsimp [Δ]; linarith [hω.1]⟩)
    (fun _ _ ↦ hM.le) (fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ by linarith) hu
  have hall_ce : ∀ᵐ ω ∂P, ∀ k ∈ Finset.range w, μ_val ≤ P[Y k | ℱ k] ω := by
    rw [Finset.eventually_all]; exact fun k hk ↦ hY_ce k (Finset.mem_range.mp hk)
  have hsub_ae : ({ω | ∑ k ∈ Finset.range w, Y k ω ≤ (w : ℝ) * μ_val - u} : Set Ω) ≤ᵐ[P]
      ({ω | u ≤ ∑ k ∈ Finset.range w, Δ k ω} : Set Ω) := by
    filter_upwards [hall_ce] with ω hω hsum_le
    have hce_sum : (w : ℝ) * μ_val ≤ ∑ k ∈ Finset.range w, P[Y k | ℱ k] ω := by
      simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using Finset.sum_le_sum hω
    have hΔ_sum : ∑ k ∈ Finset.range w, Δ k ω = (∑ k ∈ Finset.range w, P[Y k | ℱ k] ω) -
        ∑ k ∈ Finset.range w, Y k ω := by simp [Δ, Finset.sum_sub_distrib]
    change u ≤ ∑ k ∈ Finset.range w, Δ k ω; linarith [mem_ofPred.mp hsum_le]
  exact (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub_ae)).trans
    (hazuma.trans_eq (by simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]))

/-- Upper-tail Azuma–Hoeffding bound for `[0, M]`-valued processes with `P[X k | ℱ k] ≤ᵐ μ_val`. -/
theorem measureReal_sum_ge_of_condExp_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {w : ℕ} {M μ_val u : ℝ}
    (hM : 0 < M) (hu : 0 ≤ u) (hX_meas : ∀ k < w, StronglyMeasurable[ℱ (k + 1)] (X k))
    (hX_mem : ∀ k < w, ∀ᵐ ω ∂P, X k ω ∈ Icc 0 M)
    (hX_ce : ∀ k < w, P[X k | ℱ k] ≤ᵐ[P] fun _ ↦ μ_val) :
    P.real {ω | (w : ℝ) * μ_val + u ≤ ∑ k ∈ Finset.range w, X k ω} ≤
      Real.exp (-2 * u ^ 2 / ((w : ℝ) * M ^ 2)) := by
  let Y : ℕ → Ω → ℝ := fun k ω ↦ M - X k ω
  have hX_int : ∀ k < w, Integrable (X k) P := fun k hk ↦
    (integrable_const M).mono' ((hX_meas k hk).mono (ℱ.le (k + 1))).aestronglyMeasurable
      ((hX_mem k hk).mono fun _ hω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg hω.1]; exact hω.2)
  have hY_ce : ∀ k < w, (fun _ ↦ M - μ_val) ≤ᵐ[P] P[Y k | ℱ k] := fun k hk ↦ by
    filter_upwards [condExp_sub (integrable_const M) (hX_int k hk) (ℱ k), hX_ce k hk] with ω h1 h2
    have heq : P[Y k | ℱ k] ω = P[(fun _ ↦ M) - X k | ℱ k] ω := rfl
    rw [heq, h1, Pi.sub_apply, condExp_const (ℱ.le k) M]; dsimp only at h2 ⊢; linarith
  rw [show {ω | (w : ℝ) * μ_val + u ≤ ∑ k ∈ Finset.range w, X k ω} =
      {ω | ∑ k ∈ Finset.range w, Y k ω ≤ (w : ℝ) * (M - μ_val) - u} by
    ext ω; simp only [mem_ofPred, Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]; constructor <;> intro h <;> linarith]
  exact measureReal_sum_le_of_condExp_ge hM hu
    (fun k hk ↦ stronglyMeasurable_const.sub (hX_meas k hk))
    (fun k hk ↦ (hX_mem k hk).mono fun _ hω ↦ ⟨by linarith [hω.2], by linarith [hω.1]⟩) hY_ce

private def boolStepFiltration : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
  ⟨fun n ↦ if n = 0 then ⊥ else ⊤,
    fun _ _ _ ↦ by dsimp only; split_ifs <;> first | exact le_rfl | exact bot_le | omega,
    fun _ _ _ ↦ trivial⟩

private noncomputable def fairCoinBool : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

private instance instIsProbabilityMeasureFairCoinBool : IsProbabilityMeasure fairCoinBool :=
  ⟨by simp only [fairCoinBool, smul_apply, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
        Set.indicator_univ, Pi.one_apply, smul_eq_mul]
      rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]⟩

private lemma integral_fairCoinBool (f : Bool → ℝ) :
    ∫ b, f b ∂fairCoinBool = (f true + f false) / 2 := by
  rw [fairCoinBool, integral_smul_measure,
    integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_dirac, integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]; ring

/-- Counterexample to an unsquared denominator in predictable Azuma–Hoeffding: on fair-coin `Bool`
with `Δ 0 = ±2`, `A 0 = -2`, `B 0 = 2`, and `t = 2`, `exp (-2) < 1 / 2 = P.real {2 ≤ Δ 0}`. -/
theorem exists_martingale_diff_violating_unsquared_azuma :
    ∃ (P : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (A B Δ : ℕ → Bool → ℝ), IsProbabilityMeasure P ∧
      (∀ k < 1, StronglyMeasurable[ℱ (k + 1)] (Δ k)) ∧ (∀ k < 1, Integrable (Δ k) P) ∧
      (∀ k < 1, P[Δ k | ℱ k] =ᵐ[P] 0) ∧ (∀ k < 1, StronglyMeasurable[ℱ k] (A k)) ∧
      (∀ k < 1, StronglyMeasurable[ℱ k] (B k)) ∧
      (∀ k < 1, ∀ᵐ b ∂P, A k b ≤ Δ k b ∧ Δ k b ≤ B k b) ∧
      (∀ k < 1, eLpNorm (fun b ↦ B k b - A k b) ⊤ P ≠ ⊤) ∧
      Real.exp (-2 * (2 : ℝ) ^ 2 /
          ∑ k ∈ Finset.range 1, (eLpNorm (fun b ↦ B k b - A k b) ⊤ P).toReal) <
        P.real {b : Bool | (2 : ℝ) ≤ ∑ k ∈ Finset.range 1, Δ k b} := by
  let A : ℕ → Bool → ℝ := fun _ _ ↦ -2; let B : ℕ → Bool → ℝ := fun _ _ ↦ 2
  let Δ : ℕ → Bool → ℝ := fun _ b ↦ if b then 2 else -2
  have hnorm4 : eLpNorm (fun b : Bool ↦ B 0 b - A 0 b) ⊤ fairCoinBool = 4 := by
    rw [show (fun b : Bool ↦ B 0 b - A 0 b) = fun _ ↦ (4 : ℝ) by ext _; dsimp [A, B]; norm_num,
      eLpNorm_const (4 : ℝ) (by simp) (IsProbabilityMeasure.ne_zero fairCoinBool)]
    simp [Real.eNorm_eq_ofReal]
  refine ⟨fairCoinBool, boolStepFiltration, A, B, Δ, inferInstance, ?_,
    fun _ _ ↦ Integrable.of_finite, ?_, fun _ _ ↦ stronglyMeasurable_const,
    fun _ _ ↦ stronglyMeasurable_const,
    fun _ _ ↦ ae_of_all _ fun b ↦ by cases b <;> simp [A, B, Δ], ?_, ?_⟩
  · intro k hk; obtain rfl : k = 0 := by omega
    change StronglyMeasurable[⊤] (Δ 0); let : MeasurableSpace Bool := ⊤
    exact Measurable.stronglyMeasurable fun _ _ ↦ trivial
  · intro k hk; obtain rfl : k = 0 := by omega
    change fairCoinBool[Δ 0 | ⊥] =ᵐ[fairCoinBool] 0
    rw [condExp_bot' (Δ 0), probReal_univ, inv_one, one_smul, integral_fairCoinBool]
    exact ae_of_all _ fun _ ↦ by simp [Δ]
  · intro k hk; obtain rfl : k = 0 := by omega
    exact ne_of_eq_of_ne hnorm4 (by simp)
  · rw [Finset.sum_range_one, hnorm4]
    have hprob : fairCoinBool.real {b : Bool | (2 : ℝ) ≤ ∑ k ∈ Finset.range 1, Δ k b} = 1 / 2 := by
      rw [show {b : Bool | (2 : ℝ) ≤ ∑ k ∈ Finset.range 1, Δ k b} = {true} by
        ext b; cases b <;> simp [Δ], measureReal_def, fairCoinBool]; simp [ENNReal.toReal_inv]
    have hexp_neg2 : Real.exp (-2 : ℝ) ≤ 1 / 3 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (2 : ℝ)])
    rw [hprob, show (-2 * (2 : ℝ) ^ 2 / (4 : ℝ≥0∞).toReal) = (-2 : ℝ) by norm_num]; linarith

/-! ### Shifted geometric tail bounds and uniform maximal concentration -/

/-- Witt's strict lower-tail bound (`< -δ`) for independent shifted geometric sums (`p ≠ 0`). -/
theorem witt_shiftedGeometric_lower_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℕ} {p : unitInterval} (hp : p ≠ 0)
    (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (shiftedGeometricMeasure p) P) {δ : ℝ}
    (hδ : 0 < δ) : P.real {ω | (∑ i : Fin n, (X i ω : ℝ)) - (n : ℝ) / (p : ℝ) < -δ} ≤
      Real.exp (-δ ^ 2 / (2 * ((n : ℝ) / (p : ℝ) ^ 2))) :=
  measureReal_sum_shiftedGeometric_sub_lt_neg_le hp hindep hX hδ

/-- Non-strict lower-tail bound (`≤ -δ`) for independent shifted geometric sums. -/
theorem witt_shiftedGeometric_lower_tail_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℕ} {p : unitInterval} (hp : p ≠ 0)
    (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (shiftedGeometricMeasure p) P) {δ : ℝ}
    (hδ : 0 < δ) : P.real {ω | (∑ i : Fin n, (X i ω : ℝ)) - (n : ℝ) / (p : ℝ) ≤ -δ} ≤
      Real.exp (-δ ^ 2 / (2 * ((n : ℝ) / (p : ℝ) ^ 2))) :=
  measureReal_sum_shiftedGeometric_sub_le_neg_le hp hindep hX hδ

/-- Witt's strict upper-tail bound (`> δ`) for independent shifted geometric sums (`p ≠ 0`). -/
theorem witt_shiftedGeometric_upper_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℕ} {p : unitInterval} (hp : p ≠ 0)
    (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (shiftedGeometricMeasure p) P) {δ : ℝ}
    (hδ : 0 < δ) : P.real {ω | δ < (∑ i : Fin n, (X i ω : ℝ)) - (n : ℝ) / (p : ℝ)} ≤
      Real.exp (-(δ / 4) * min (δ / ((n : ℝ) / (p : ℝ) ^ 2)) (p : ℝ)) :=
  measureReal_sum_shiftedGeometric_sub_gt_le hp hindep hX hδ

/-- Non-strict upper-tail bound (`≥ δ`) for independent shifted geometric sums. -/
theorem witt_shiftedGeometric_upper_tail_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℕ} {p : unitInterval} (hp : p ≠ 0)
    (hindep : iIndepFun X P) (hX : ∀ i, HasLaw (X i) (shiftedGeometricMeasure p) P) {δ : ℝ}
    (hδ : 0 < δ) : P.real {ω | δ ≤ (∑ i : Fin n, (X i ω : ℝ)) - (n : ℝ) / (p : ℝ)} ≤
      Real.exp (-(δ / 4) * min (δ / ((n : ℝ) / (p : ℝ) ^ 2)) (p : ℝ)) :=
  measureReal_sum_shiftedGeometric_sub_ge_le hp hindep hX hδ

/-- Predictably `[0, 1]`-weighted lower-tail Witt bound for shifted geometric variables. -/
theorem witt_weighted_shiftedGeometric_lower_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {W : ℕ → Ω → ℝ} {G : ℕ → Ω → ℕ} {p : unitInterval}
    (hp : p ≠ 0) (hW_meas : ∀ k < n, AEMeasurable (W k) P)
    (hW_mem : ∀ k < n, ∀ ω, W k ω ∈ Icc (0 : ℝ) 1)
    (hG_law : ∀ k < n, HasLaw (G k) (shiftedGeometricMeasure p) P)
    (hindep : ∀ k < n,
      (fun ω ↦ (fun j : Fin (k + 1) ↦ W j.1 ω, fun j : Fin k ↦ G j.1 ω)) ⟂ᵢ[P] G k)
    {δ : ℝ} (hδ : 0 < δ) : P.real {ω | ∑ k ∈ Finset.range n, W k ω * ((G k ω : ℝ) - (p : ℝ)⁻¹) ≤
      -δ} ≤ Real.exp (-δ ^ 2 / (2 * ((n : ℝ) / (p : ℝ) ^ 2))) :=
  measureReal_sum_mul_shiftedGeometric_sub_le_neg_le hp hW_meas hW_mem hG_law hindep hδ

/-- Predictably `[0, 1]`-weighted upper-tail Witt bound for shifted geometric variables. -/
theorem witt_weighted_shiftedGeometric_upper_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {W : ℕ → Ω → ℝ} {G : ℕ → Ω → ℕ} {p : unitInterval}
    (hp : p ≠ 0) (hW_meas : ∀ k < n, AEMeasurable (W k) P)
    (hW_mem : ∀ k < n, ∀ ω, W k ω ∈ Icc (0 : ℝ) 1)
    (hG_law : ∀ k < n, HasLaw (G k) (shiftedGeometricMeasure p) P)
    (hindep : ∀ k < n,
      (fun ω ↦ (fun j : Fin (k + 1) ↦ W j.1 ω, fun j : Fin k ↦ G j.1 ω)) ⟂ᵢ[P] G k)
    {δ : ℝ} (hδ : 0 < δ) : P.real {ω | δ ≤ ∑ k ∈ Finset.range n, W k ω * ((G k ω : ℝ) -
      (p : ℝ)⁻¹)} ≤ Real.exp (-(δ / 4) * min (δ / ((n : ℝ) / (p : ℝ) ^ 2)) (p : ℝ)) :=
  measureReal_sum_mul_shiftedGeometric_sub_ge_le hp hW_meas hW_mem hG_law hindep hδ

/-- Uniform maximal shifted-geometric concentration across an `n × w` independent array. -/
theorem uniform_maximal_shiftedGeometric_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n w : ℕ} {G : Fin n → Fin w → Ω → ℕ} {p : Fin n → unitInterval}
    (hp : ∀ i, p i ≠ 0) (hindep : iIndepFun (Function.uncurry G) P)
    (hG : ∀ i j, HasLaw (G i j) (shiftedGeometricMeasure (p i)) P) {ε : ℝ}
    (hε : ε ∈ Icc (0 : ℝ) 1) : P.real {ω | ∃ (i : Fin n) (k : ℕ), k ≤ w ∧
      ε * (w : ℝ) / (p i : ℝ) ≤
        |(∑ j : Fin w with j.1 < k, (G i j ω : ℝ)) - (k : ℝ) / (p i : ℝ)|} ≤
      6 * (n : ℝ) * Real.exp (-ε ^ 2 * (w : ℝ) / 36) :=
  measureReal_exists_abs_sum_shiftedGeometric_sub_ge_le hp hindep hG hε

/-- Positive prefix-length (`1 ≤ k ≤ w`) uniform maximal shifted-geometric concentration. -/
theorem uniform_maximal_shiftedGeometric_tail_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n w : ℕ} {G : Fin n → Fin w → Ω → ℕ} {p : Fin n → unitInterval}
    (hp : ∀ i, p i ≠ 0) (hindep : iIndepFun (Function.uncurry G) P)
    (hG : ∀ i j, HasLaw (G i j) (shiftedGeometricMeasure (p i)) P) {ε : ℝ}
    (hε : ε ∈ Icc (0 : ℝ) 1) : P.real {ω | ∃ (i : Fin n) (k : ℕ), 1 ≤ k ∧ k ≤ w ∧
      ε * (w : ℝ) / (p i : ℝ) ≤
        |(∑ j : Fin w with j.1 < k, (G i j ω : ℝ)) - (k : ℝ) / (p i : ℝ)|} ≤
      6 * (n : ℝ) * Real.exp (-ε ^ 2 * (w : ℝ) / 36) := by
  refine (measureReal_mono fun _ hω ↦ ?_).trans
    (uniform_maximal_shiftedGeometric_tail hp hindep hG hε)
  rcases hω with ⟨i, k, _, hkw, hdev⟩; exact ⟨i, k, hkw, hdev⟩

/-! ### Pemantle–Rosenthal negative-drift moment bounds and initial-state counterexamples -/

/-- Pemantle–Rosenthal uniform `L^r` moment bound under initial `L^p` budget `∫ (X 0) ^ p ≤ M₀`. -/
theorem pemantle_rosenthal_uniform_moment {α β θ p r M₀ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hp : 2 < p) (hθ : 0 < θ) (hr0 : 0 < r) (hrp : r < p - 1) (hM₀ : 0 ≤ M₀) :
    ∃ M > 0, ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
      {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}, StronglyAdapted ℱ X → (∀ n ω, 0 ≤ X n ω) →
      Integrable (fun ω ↦ (X 0 ω) ^ p) P → ∫ ω, (X 0 ω) ^ p ∂P ≤ M₀ →
      (∀ n, Integrable (fun ω ↦ |X (n + 1) ω - X n ω| ^ p) P) →
      (∀ n, ∀ᵐ ω ∂P, β < X n ω → (P[fun ω' ↦ X (n + 1) ω' - X n ω' | ℱ n]) ω ≤ -α) →
      (∀ n, ∀ᵐ ω ∂P, (P[fun ω' ↦ |X (n + 1) ω' - X n ω'| ^ p | ℱ n]) ω ≤ θ) →
      (∀ n, Integrable (fun ω ↦ (X n ω) ^ r) P) ∧ ∀ n, ∫ ω, (X n ω) ^ r ∂P ≤ M :=
  exists_uniform_rpow_moment_bound_of_neg_drift_of_integral_le hα hβ hp hθ hr0 hrp hM₀

/-- Process-level Pemantle–Rosenthal `L^r` bound for nonnegative adapted `X` (`X 0 ∈ L^p`). -/
theorem pemantle_rosenthal_uniform_moment_of_integrable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    {α β θ p r : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 2 < p) (hθ : 0 < θ) (hr0 : 0 < r)
    (hrp : r < p - 1) (hX_adapt : StronglyAdapted ℱ X) (hX_nonneg : ∀ n ω, 0 ≤ X n ω)
    (hX0_int : Integrable (fun ω ↦ (X 0 ω) ^ p) P)
    (hInc_int : ∀ n, Integrable (fun ω ↦ |X (n + 1) ω - X n ω| ^ p) P)
    (hdrift : ∀ n, ∀ᵐ ω ∂P, β < X n ω → (P[fun ω' ↦ X (n + 1) ω' - X n ω' | ℱ n]) ω ≤ -α)
    (hmom : ∀ n, ∀ᵐ ω ∂P, (P[fun ω' ↦ |X (n + 1) ω' - X n ω'| ^ p | ℱ n]) ω ≤ θ) :
    (∀ n, Integrable (fun ω ↦ (X n ω) ^ r) P) ∧ ∃ M > 0, ∀ n, ∫ ω, (X n ω) ^ r ∂P ≤ M :=
  exists_uniform_rpow_moment_bound_of_neg_drift hα hβ hp hθ hr0 hrp hX_adapt hX_nonneg hX0_int
    hInc_int hdrift hmom

/-- Pemantle–Rosenthal uniform `L^r` moment bound for processes with `X 0 ≤ᵐ[P] B₀` (`0 ≤ B₀`). -/
theorem pemantle_rosenthal_uniform_moment_ae_le {α β θ p r B₀ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hp : 2 < p) (hθ : 0 < θ) (hr0 : 0 < r) (hrp : r < p - 1) (hB₀ : 0 ≤ B₀) :
    ∃ M > 0, ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
      {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}, StronglyAdapted ℱ X → (∀ n ω, 0 ≤ X n ω) →
      (∀ᵐ ω ∂P, X 0 ω ≤ B₀) → (∀ n, Integrable (fun ω ↦ |X (n + 1) ω - X n ω| ^ p) P) →
      (∀ n, ∀ᵐ ω ∂P, β < X n ω → (P[fun ω' ↦ X (n + 1) ω' - X n ω' | ℱ n]) ω ≤ -α) →
      (∀ n, ∀ᵐ ω ∂P, (P[fun ω' ↦ |X (n + 1) ω' - X n ω'| ^ p | ℱ n]) ω ≤ θ) →
      (∀ n, Integrable (fun ω ↦ (X n ω) ^ r) P) ∧ ∀ n, ∫ ω, (X n ω) ^ r ∂P ≤ M :=
  exists_uniform_rpow_moment_bound_of_neg_drift_of_ae_le hα hβ hp hθ hr0 hrp hB₀

/-- Pemantle–Rosenthal uniform `L^r` moment bound for processes initialized at `X 0 =ᵐ[P] 0`. -/
theorem pemantle_rosenthal_uniform_moment_zero {α β θ p r : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hp : 2 < p) (hθ : 0 < θ) (hr0 : 0 < r) (hrp : r < p - 1) :
    ∃ M > 0, ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
      {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}, StronglyAdapted ℱ X → (∀ n ω, 0 ≤ X n ω) →
      X 0 =ᵐ[P] 0 → (∀ n, Integrable (fun ω ↦ |X (n + 1) ω - X n ω| ^ p) P) →
      (∀ n, ∀ᵐ ω ∂P, β < X n ω → (P[fun ω' ↦ X (n + 1) ω' - X n ω' | ℱ n]) ω ≤ -α) →
      (∀ n, ∀ᵐ ω ∂P, (P[fun ω' ↦ |X (n + 1) ω' - X n ω'| ^ p | ℱ n]) ω ≤ θ) →
      (∀ n, Integrable (fun ω ↦ (X n ω) ^ r) P) ∧ ∀ n, ∫ ω, (X n ω) ^ r ∂P ≤ M :=
  exists_uniform_rpow_moment_bound_of_neg_drift_zero hα hβ hp hθ hr0 hrp

/-- For `θ ≤ α ^ p`, strict drift `< -α` above `β` and `p`-th moment `≤ θ` force `X n ≤ β` a.e. -/
theorem ae_le_threshold_of_strict_neg_drift_of_le_rpow {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    {α β θ p : ℝ} (hα : 0 < α) (hp : 2 < p) (hθ : θ ≤ α ^ p) (hX_adapt : StronglyAdapted ℱ X)
    (hInc_int : ∀ n, Integrable (fun ω ↦ |X (n + 1) ω - X n ω| ^ p) P)
    (hdrift : ∀ n, ∀ᵐ ω ∂P, β < X n ω → (P[fun ω' ↦ X (n + 1) ω' - X n ω' | ℱ n]) ω < -α)
    (hmom : ∀ n, ∀ᵐ ω ∂P, (P[fun ω' ↦ |X (n + 1) ω' - X n ω'| ^ p | ℱ n]) ω ≤ θ) (n : ℕ) :
    ∀ᵐ ω ∂P, X n ω ≤ β := by
  have hp_pos : 0 < p := by linarith
  have hΔ_int : Integrable (fun ω ↦ X (n + 1) ω - X n ω) P :=
    integrable_sub_of_integrable_abs_sub_rpow (by linarith) hX_adapt hInc_int n
  let g : Ω → ℝ := (fun _ ↦ ((p - 1) / p) * α ^ p) + fun ω ↦ (1 / p) * |X (n + 1) ω - X n ω| ^ p
  have hptw : (fun ω ↦ -(α ^ (p - 1)) * (X (n + 1) ω - X n ω)) ≤ᵐ[P] g := ae_of_all _ fun ω ↦ by
    have hy := Real.geom_mean_le_arith_mean2_weighted (w₁ := (p - 1) / p) (w₂ := 1 / p)
      (p₁ := α ^ p) (p₂ := |X (n + 1) ω - X n ω| ^ p) (div_nonneg (by linarith) hp_pos.le)
      (by positivity) (Real.rpow_nonneg hα.le p) (Real.rpow_nonneg (abs_nonneg _) p)
      (by field_simp; ring)
    rw [show (α ^ p) ^ ((p - 1) / p) = α ^ (p - 1) by
        rw [← Real.rpow_mul hα.le]; congr 1; field_simp,
      show (|X (n + 1) ω - X n ω| ^ p) ^ (1 / p) = |X (n + 1) ω - X n ω| by
        rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]] at hy
    dsimp only [g, Pi.add_apply]
    nlinarith [neg_le_abs (X (n + 1) ω - X n ω), Real.rpow_pos_of_pos hα (p - 1)]
  filter_upwards [condExp_mono (m := ℱ n) (hΔ_int.const_mul (-(α ^ (p - 1))))
      ((integrable_const _).add ((hInc_int n).const_mul (1 / p))) hptw,
    condExp_smul (μ := P) (-(α ^ (p - 1))) (fun ω ↦ X (n + 1) ω - X n ω) (ℱ n),
    condExp_add (integrable_const (((p - 1) / p) * α ^ p)) ((hInc_int n).const_mul (1 / p)) (ℱ n),
    condExp_smul (μ := P) (1 / p) (fun ω ↦ |X (n + 1) ω - X n ω| ^ p) (ℱ n),
    hdrift n, hmom n] with ω h1 h2 h3 h4 hdr hm
  by_contra hgt; push Not at hgt
  change P[(-(α ^ (p - 1))) • fun ω' ↦ X (n + 1) ω' - X n ω' | ℱ n] ω ≤ P[g | ℱ n] ω at h1
  have h4' : P[fun ω' ↦ (1 / p) * |X (n + 1) ω' - X n ω'| ^ p | ℱ n] ω =
      (1 / p) * P[fun ω' ↦ |X (n + 1) ω' - X n ω'| ^ p | ℱ n] ω := h4
  rw [h2, Pi.smul_apply, smul_eq_mul, show g = _ from rfl, h3, Pi.add_apply,
    condExp_const (ℱ.le n), h4'] at h1
  have hαp_eq : α ^ (p - 1) * α = α ^ p := by rw [← Real.rpow_add_one hα.ne', sub_add_cancel]
  have hmul_θ : (1 / p) * P[fun ω' ↦ |X (n + 1) ω' - X n ω'| ^ p | ℱ n] ω ≤ (1 / p) * α ^ p :=
    mul_le_mul_of_nonneg_left (hm.trans hθ) (by positivity)
  have hcomb : ((p - 1) / p) * α ^ p + (1 / p) * α ^ p = α ^ p := by field_simp; ring
  nlinarith [hdr hgt, Real.rpow_pos_of_pos hα (p - 1)]

private def botFiltrationBool : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
  ⟨fun _ ↦ ⊥, fun _ _ _ ↦ le_rfl, fun _ _ _ ↦ trivial⟩

/-- Without initial-state control, for any `0 < α`, `0 < β`, `2 < p`, `α ^ p < θ`, `0 < r`, and
`M : ℝ`, some adapted `X ≥ 0` satisfies the drift and moment bounds while `M < ∫ (X 1) ^ r ∂P`. -/
theorem exists_neg_drift_unbounded_without_init_control {α β θ p r : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hp : 2 < p) (hαθ : α ^ p < θ) (hr0 : 0 < r) (M : ℝ) :
    ∃ (P : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (X : ℕ → Bool → ℝ), IsProbabilityMeasure P ∧
      (∀ n, ℱ n = ⨆ j ≤ n, MeasurableSpace.comap (X j) inferInstance) ∧
      StronglyAdapted ℱ X ∧ (∀ n ω, 0 ≤ X n ω) ∧
      (∀ n, Integrable (fun ω ↦ |X (n + 1) ω - X n ω| ^ p) P) ∧
      (∀ n, ∀ᵐ ω ∂P, β < X n ω → (P[fun ω' ↦ X (n + 1) ω' - X n ω' | ℱ n]) ω < -α) ∧
      (∀ n, ∀ᵐ ω ∂P, (P[fun ω' ↦ |X (n + 1) ω' - X n ω'| ^ p | ℱ n]) ω ≤ θ) ∧
      M < ∫ ω, (X 1 ω) ^ r ∂P ∧ M < ∫ ω, (X 0 ω) ^ r ∂P := by
  have hp_pos : 0 < p := by linarith
  have hαp_pos : 0 < α ^ p := Real.rpow_pos_of_pos hα p; have hθ_pos : 0 < θ := hαp_pos.trans hαθ
  have hα_lt_root : α < θ ^ (1 / p) := by
    have h1 := Real.rpow_lt_rpow hαp_pos.le hαθ (one_div_pos.mpr hp_pos)
    rwa [← Real.rpow_mul hα.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one] at h1
  let γ : ℝ := (α + θ ^ (1 / p)) / 2; have hα_lt_γ : α < γ := by dsimp [γ]; linarith
  have hγ_pos : 0 < γ := hα.trans hα_lt_γ
  have hγp_lt_θ : γ ^ p < θ := by
    have h1 := Real.rpow_lt_rpow hγ_pos.le (show γ < θ ^ (1 / p) by dsimp [γ]; linarith) hp_pos
    rwa [← Real.rpow_mul hθ_pos.le, one_div_mul_cancel hp_pos.ne', Real.rpow_one] at h1
  let T : ℝ := max β ((max M 0 + 1) ^ (1 / r)); obtain ⟨k, hk⟩ := exists_nat_gt (T / γ + 1)
  have hk_γ_gt : T < (k : ℝ) * γ := (div_lt_iff₀ hγ_pos).mp (by linarith)
  let X : ℕ → Bool → ℝ := fun n _ ↦ ((k + 1 - n : ℕ) : ℝ) * γ
  have hhist : ∀ n, botFiltrationBool n = ⨆ j ≤ n, MeasurableSpace.comap (X j) inferInstance :=
    fun n ↦ le_antisymm bot_le <| iSup₂_le fun j _ s ⟨t, _, hs⟩ ↦ by
      subst hs; by_cases hmem : ((k + 1 - j : ℕ) : ℝ) * γ ∈ t
      · rw [show X j ⁻¹' t = Set.univ by ext b; simp [X, hmem]]
        exact @MeasurableSet.univ _ (botFiltrationBool n)
      · rw [show X j ⁻¹' t = ∅ by ext b; simp [X, hmem]]
        exact @MeasurableSet.empty _ (botFiltrationBool n)
  have hadp : StronglyAdapted botFiltrationBool X :=
    fun n ↦ @stronglyMeasurable_const Bool ℝ (botFiltrationBool n) _ (((k + 1 - n : ℕ) : ℝ) * γ)
  have hdrift : ∀ n, ∀ᵐ ω ∂fairCoinBool, β < X n ω →
      (fairCoinBool[fun ω' ↦ X (n + 1) ω' - X n ω' | botFiltrationBool n]) ω < -α := fun n ↦ by
    rw [show (fun ω' : Bool ↦ X (n + 1) ω' - X n ω') =
      fun _ ↦ (((k + 1 - (n + 1) : ℕ) : ℝ) * γ - ((k + 1 - n : ℕ) : ℝ) * γ) from rfl,
      condExp_const (botFiltrationBool.le n)]
    refine ae_of_all _ fun _ hXn ↦ ?_
    have hpos : 0 < ((k + 1 - n : ℕ) : ℝ) * γ := hβ.trans hXn
    have hkn_pos : 0 < k + 1 - n := by by_contra h0; simp [show k + 1 - n = 0 by omega] at hpos
    rw [show ((k + 1 - n : ℕ) : ℝ) = ((k + 1 - (n + 1) : ℕ) : ℝ) + 1 from
      by exact_mod_cast (show k + 1 - (n + 1) + 1 = k + 1 - n by omega).symm]; linarith
  have hmom : ∀ n, ∀ᵐ ω ∂fairCoinBool,
      (fairCoinBool[fun ω' ↦ |X (n + 1) ω' - X n ω'| ^ p | botFiltrationBool n]) ω ≤ θ := fun n ↦ by
    rw [show (fun ω' : Bool ↦ |X (n + 1) ω' - X n ω'| ^ p) =
      fun _ ↦ |((k + 1 - (n + 1) : ℕ) : ℝ) * γ - ((k + 1 - n : ℕ) : ℝ) * γ| ^ p from rfl,
      condExp_const (botFiltrationBool.le n)]
    refine ae_of_all _ fun _ ↦ ?_
    have habs : |((k + 1 - (n + 1) : ℕ) : ℝ) * γ - ((k + 1 - n : ℕ) : ℝ) * γ| ≤ γ := by
      rcases lt_or_ge n (k + 1) with hlt | hge
      · rw [show ((k + 1 - n : ℕ) : ℝ) = ((k + 1 - (n + 1) : ℕ) : ℝ) + 1 from
          by exact_mod_cast (show k + 1 - (n + 1) + 1 = k + 1 - n by omega).symm,
          show ((k + 1 - (n + 1) : ℕ) : ℝ) * γ -
            (((k + 1 - (n + 1) : ℕ) : ℝ) + 1) * γ = -γ by ring, abs_neg, abs_of_pos hγ_pos]
      · simp [show k + 1 - (n + 1) = 0 by omega, show k + 1 - n = 0 by omega, hγ_pos.le]
    exact (Real.rpow_le_rpow (abs_nonneg _) habs hp_pos.le).trans hγp_lt_θ.le
  have hM1_lt : M < ((k : ℝ) * γ) ^ r := by
    have hgt : (max M 0 + 1) ^ (1 / r) < (k : ℝ) * γ := lt_of_le_of_lt (le_max_right _ _) hk_γ_gt
    have hrpow : (((max M 0 + 1) ^ (1 / r)) ^ r) = max M 0 + 1 := by
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hr0.ne', Real.rpow_one]
    linarith [Real.rpow_le_rpow (by positivity) hgt.le hr0.le, le_max_left M 0]
  have hint1 : ∫ ω, (X 1 ω) ^ r ∂fairCoinBool = ((k : ℝ) * γ) ^ r := by
    rw [show (fun ω : Bool ↦ (X 1 ω) ^ r) = fun _ ↦ ((k : ℝ) * γ) ^ r by ext _; simp [X],
      integral_const]; simp only [probReal_univ, one_smul]
  have hint0 : ((k : ℝ) * γ) ^ r ≤ ∫ ω, (X 0 ω) ^ r ∂fairCoinBool := by
    rw [show (fun ω : Bool ↦ (X 0 ω) ^ r) = fun _ ↦ (((k + 1 : ℕ) : ℝ) * γ) ^ r by
      ext _; simp [X], integral_const]; simp only [probReal_univ, one_smul]
    exact Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hγ_pos.le) hr0.le
  exact ⟨fairCoinBool, botFiltrationBool, X, inferInstance, hhist, hadp,
    fun _ _ ↦ by dsimp [X]; positivity, fun _ ↦ Integrable.of_finite, hdrift, hmom,
    by linarith, by linarith⟩

private def topFiltrationNat : Filtration ℕ (inferInstance : MeasurableSpace ℕ) :=
  ⟨fun _ ↦ inferInstance, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩

/-- Infinite-moment counterexample without initial-state control (`p = 4`, `r = 2`, `α = 1 / 2`,
`β = 1`, `θ = 1`): on `ℕ` with weights `∝ (k + 1) ^ (-3)`, `(X n) ^ 2` is non-integrable `∀ n`. -/
theorem exists_neg_drift_infinite_moment_all_steps :
    ∃ (P : Measure ℕ) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace ℕ)) (X : ℕ → ℕ → ℝ),
      IsProbabilityMeasure P ∧
      (∀ n, ℱ n = ⨆ j ≤ n, MeasurableSpace.comap (X j) inferInstance) ∧
      StronglyAdapted ℱ X ∧ (∀ n k, 0 ≤ X n k) ∧
      (∀ n, Integrable (fun k ↦ |X (n + 1) k - X n k| ^ (4 : ℝ)) P) ∧
      (∀ n, ∀ᵐ k ∂P, (1 : ℝ) < X n k →
        (P[fun k' ↦ X (n + 1) k' - X n k' | ℱ n]) k < -(1 / 2 : ℝ)) ∧
      (∀ n, ∀ᵐ k ∂P, (P[fun k' ↦ |X (n + 1) k' - X n k'| ^ (4 : ℝ) | ℱ n]) k ≤ 1) ∧
      ∀ n : ℕ, ¬ Integrable (fun k ↦ (X n k) ^ (2 : ℝ)) P := by
  let w : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1) ^ 3
  have hw_pos : ∀ k, 0 < w k := fun k ↦ by dsimp [w]; positivity
  have hw_sum : Summable w :=
    ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 3))).congr
      fun k ↦ by simp [w, Nat.cast_add_one]
  let Z : ℝ := ∑' k : ℕ, w k; let dens : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (w k / Z)
  have hZ_pos : 0 < Z := lt_of_lt_of_le (hw_pos 0) (hw_sum.le_tsum 0 fun k _ ↦ (hw_pos k).le)
  let P : Measure ℕ := Measure.count.withDensity dens
  have hP_prob : IsProbabilityMeasure P := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count,
      (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ div_nonneg (hw_pos k).le hZ_pos.le)
        (hw_sum.div_const Z)).symm, tsum_div_const, div_self hZ_pos.ne', ENNReal.ofReal_one]⟩
  let _ : IsProbabilityMeasure P := hP_prob
  let X : ℕ → ℕ → ℝ := fun n k ↦ max 0 ((k : ℝ) - (n : ℝ))
  have hhist : ∀ n, topFiltrationNat n = ⨆ j ≤ n, MeasurableSpace.comap (X j) inferInstance :=
    fun n ↦ le_antisymm (fun s _ ↦ by
      have hs_meas_X0 : MeasurableSet[MeasurableSpace.comap (X 0) inferInstance] s :=
        ⟨(Nat.cast : ℕ → ℝ) '' s, ((Set.to_countable s).image _).measurableSet, by
          rw [show X 0 = (Nat.cast : ℕ → ℝ) by ext k; simp [X]]
          exact Function.Injective.preimage_image Nat.cast_injective s⟩
      have hle : MeasurableSpace.comap (X 0) inferInstance ≤
          ⨆ j ≤ n, MeasurableSpace.comap (X j) inferInstance :=
        le_iSup₂_of_le 0 (Nat.zero_le n) le_rfl
      exact hle s hs_meas_X0) (iSup₂_le fun j _ ↦ (measurable_of_countable (X j)).comap_le)
  have hnn : ∀ n k, 0 ≤ X n k := fun _ _ ↦ le_max_left 0 _
  have hstep_val : ∀ n k, X (n + 1) k - X n k = if n + 1 ≤ k then -1 else 0 := fun n k ↦ by
    dsimp [X]; split_ifs with hle
    · have hk_ge : (n : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hle
      rw [Nat.cast_add_one, max_eq_right (by linarith), max_eq_right (by linarith)]; ring
    · have hk_le : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (Nat.not_le.mp hle)
      rw [Nat.cast_add_one, max_eq_left (by linarith), max_eq_left (by linarith), sub_self]
  have hstep_abs : ∀ n k, |X (n + 1) k - X n k| ≤ 1 := fun n k ↦ by
    rw [hstep_val n k]; split_ifs <;> norm_num
  have hstep_int : ∀ n, Integrable (fun k ↦ X (n + 1) k - X n k) P := fun n ↦
    (integrable_const (1 : ℝ)).mono' (measurable_of_countable _).aestronglyMeasurable
      (ae_of_all _ fun k ↦ by rw [Real.norm_eq_abs]; exact hstep_abs n k)
  have hstep_p_int : ∀ n, Integrable (fun k ↦ |X (n + 1) k - X n k| ^ (4 : ℝ)) P := fun n ↦
    (integrable_const (1 : ℝ)).mono' (measurable_of_countable _).aestronglyMeasurable
      (ae_of_all _ fun k ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        simpa using Real.rpow_le_rpow (abs_nonneg _) (hstep_abs n k) (by norm_num : (0 : ℝ) ≤ 4))
  have hdrift : ∀ n, ∀ᵐ k ∂P, (1 : ℝ) < X n k →
      (P[fun k' ↦ X (n + 1) k' - X n k' | topFiltrationNat n]) k < -(1 / 2 : ℝ) := fun n ↦ by
    change ∀ᵐ k ∂P, (1 : ℝ) < X n k →
      (P[fun k' ↦ X (n + 1) k' - X n k' | (inferInstance : MeasurableSpace ℕ)]) k < -(1 / 2 : ℝ)
    rw [condExp_of_stronglyMeasurable le_rfl (measurable_of_countable _).stronglyMeasurable
      (hstep_int n)]
    refine ae_of_all _ fun k hk1 ↦ ?_
    have hgt : (1 : ℝ) < (k : ℝ) - (n : ℝ) := by
      dsimp [X] at hk1; rcases le_total 0 ((k : ℝ) - (n : ℝ)) with h | h
      · rwa [max_eq_right h] at hk1
      · rw [max_eq_left h] at hk1; linarith
    have hle_k : n + 1 ≤ k := Nat.le_of_lt (by exact_mod_cast (show (n : ℝ) + 1 < k by linarith))
    dsimp only; rw [hstep_val n k, ite_eq_left_iff.mpr fun hnot ↦ absurd hle_k hnot]; norm_num
  have hmom : ∀ n, ∀ᵐ k ∂P,
      (P[fun k' ↦ |X (n + 1) k' - X n k'| ^ (4 : ℝ) | topFiltrationNat n]) k ≤ 1 := fun n ↦ by
    change ∀ᵐ k ∂P,
      (P[fun k' ↦ |X (n + 1) k' - X n k'| ^ (4 : ℝ) | (inferInstance : MeasurableSpace ℕ)]) k ≤ 1
    rw [condExp_of_stronglyMeasurable le_rfl (measurable_of_countable _).stronglyMeasurable
      (hstep_p_int n)]
    exact ae_of_all _ fun k ↦ by
      simpa using Real.rpow_le_rpow (abs_nonneg _) (hstep_abs n k) (by norm_num : (0 : ℝ) ≤ 4)
  have hnot_int : ∀ n : ℕ, ¬ Integrable (fun k ↦ (X n k) ^ (2 : ℝ)) P := fun n hint ↦ by
    have hsum_shift := (summable_nat_add_iff (n + 1)).mpr (integrable_count_iff.mp
      ((integrable_withDensity_iff (measurable_of_countable dens)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mp hint))
    let c_pos : ℝ := 1 / (Z * ((n : ℝ) + 2) ^ 3); have hc_pos : 0 < c_pos := by positivity
    have hcmp : ∀ m : ℕ, c_pos * (((m + 1 : ℕ) : ℝ))⁻¹ ≤
        ‖(X n (m + (n + 1))) ^ (2 : ℝ) * (dens (m + (n + 1))).toReal‖ := fun m ↦ by
      have hX_eq : X n (m + (n + 1)) = ((m + 1 : ℕ) : ℝ) := by
        dsimp [X]; push_cast; rw [show (m : ℝ) + ((n : ℝ) + 1) - (n : ℝ) = (m : ℝ) + 1 by ring,
          max_eq_right (by positivity)]
      have hdens_eq : (dens (m + (n + 1))).toReal =
          1 / (Z * (((m + (n + 1) : ℕ) : ℝ) + 1) ^ 3) := by
        dsimp [dens, w]; rw [ENNReal.toReal_ofReal (div_nonneg (by positivity) hZ_pos.le)]
        field_simp [hZ_pos.ne']
      have hnn_rhs : 0 ≤ (X n (m + (n + 1))) ^ (2 : ℝ) * (dens (m + (n + 1))).toReal :=
        mul_nonneg (Real.rpow_nonneg (hnn n _) _) ENNReal.toReal_nonneg
      rw [Real.norm_eq_abs, abs_of_nonneg hnn_rhs, hX_eq, Real.rpow_two, hdens_eq]
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hlin : (((m + (n + 1) : ℕ) : ℝ) + 1) ≤ ((n : ℝ) + 2) * ((m + 1 : ℕ) : ℝ) := by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) n]
      have hdiv : 1 / (Z * ((n : ℝ) + 2) ^ 3 * ((m + 1 : ℕ) : ℝ) ^ 3) ≤
          1 / (Z * (((m + (n + 1) : ℕ) : ℝ) + 1) ^ 3) :=
        one_div_le_one_div_of_le (by positivity) (by
          rw [mul_assoc, ← mul_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlin 3) hZ_pos.le)
      exact (by dsimp [c_pos]; field_simp [hm1_pos.ne', hZ_pos.ne'] :
        c_pos * (((m + 1 : ℕ) : ℝ))⁻¹ = _).trans_le (mul_le_mul_of_nonneg_left hdiv (sq_nonneg _))
    have hharm1 : Summable (fun m : ℕ ↦ (((m + 1 : ℕ) : ℝ))⁻¹) := by
      have h := (Summable.of_nonneg_of_le (fun _ ↦ by positivity) hcmp hsum_shift).mul_left c_pos⁻¹
      simpa [← mul_assoc, inv_mul_cancel₀ hc_pos.ne'] using h
    exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp hharm1)
  exact ⟨P, topFiltrationNat, X, hP_prob, hhist,
    fun n ↦ (measurable_of_countable (X n)).stronglyMeasurable, hnn, hstep_p_int, hdrift, hmom,
    hnot_int⟩

end Papers.arxiv_2011_10205
