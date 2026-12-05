module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christos Tzamos, Emmanouil-Vasileios
   Vlatakis-Gkaragkounis, Ilias Zadik, "Optimal Private Median Estimation under Minimal
   Distributional Assumptions", arXiv:2011.06202v1, https://arxiv.org/abs/2011.06202. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_06202.Defs

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Extension-Lemma Mechanism and Sensitivity Analysis (`arXiv:2011.06202v1`)

Formalizes the restricted flattened-Laplace mechanism, median sensitivity on the repaired typical
set, pure `(ε / 2)`-differential privacy on the typical set, existence and explicit density
realization of the Borgs–Chayes–Smith–Zadik extension, well-posedness (`LipschitzOnWith` and
normalization bounds), and global pure `ε`-differential privacy with exact agreement on
`repTypicalSet`.

## Main declarations

- `Papers.arxiv_2011_06202.restrictedNormConst_eq_centered`,
  `Papers.arxiv_2011_06202.restrictedNormConst_pos`,
  `Papers.arxiv_2011_06202.isProbabilityMeasure_restrictedMech`: translation invariance of
  `restrictedNormConst` on `repTypicalSet`, strict positivity, and probability normalization of
  `restrictedMech`.
- `Papers.arxiv_2011_06202.sensitivity_median`,
  `Papers.arxiv_2011_06202.sensitivity_median_three`: tie-free sensitivity bound for
  `leftMedian` on `repTypicalSet`.
- `Papers.arxiv_2011_06202.clipped_median_diff_le_hammingDist`,
  `Papers.arxiv_2011_06202.restrictedMech_isPureDPOn`: clipped sensitivity and pure
  `(ε / 2)`-differential privacy of `restrictedMech` on `repTypicalSet`.
- `Papers.arxiv_2011_06202.exists_dp_extension_of_restrictedMech`: existence of a global
  `ε`-differentially private extension agreeing with `restrictedMech` on `repTypicalSet`.
- `Papers.arxiv_2011_06202.unnormalizedDensity_eq_zero_notMem`,
  `Papers.arxiv_2011_06202.unnormalizedDensity_lipschitzOn`,
  `Papers.arxiv_2011_06202.extendedNormConst_pos_and_le`,
  `Papers.arxiv_2011_06202.isProbabilityMeasure_explicitExtendedMech`: support, Lipschitz
  regularity, normalization constant bounds, and probability normalization of
  `explicitExtendedMech`.
- `Papers.arxiv_2011_06202.explicitExtendedMech_isPureDPOn`,
  `Papers.arxiv_2011_06202.explicitExtendedMech_isDifferentiallyPrivate`,
  `Papers.arxiv_2011_06202.explicitExtendedMech_eq_restrictedMech`: global pure
  `ε`-differential privacy and exact agreement of `explicitExtendedMech` with `restrictedMech` on
  `repTypicalSet`.

## Source correspondence

- `\label{norm_same}` (`AppendixPreliminaries.tex:32-35, 63-74`):
  `restrictedNormConst_eq_centered`, `restrictedNormConst_pos`,
  `isProbabilityMeasure_restrictedMech`.
- `\label{lemma:sensitivity-median}` (`MainStatistical.tex:68-70`, `AppendixMedian.tex:3-19`):
  `sensitivity_median`, `sensitivity_median_three`.
- `\label{lem:restricted-DP}` (`MainStatistical.tex:71-73`, `AppendixMedian.tex:23-87`):
  `clipped_median_diff_le_hammingDist`, `restrictedMech_isPureDPOn`.
- `\label{extension}`, `\label{extensionApp}` (`MainPreliminaries.tex:7-9`,
  `AppendixPreliminaries.tex:20-22`): `exists_dp_extension_of_restrictedMech`.
- `\label{well_posed}` (`AppendixPreliminaries.tex:48-53, 114-129`):
  `unnormalizedDensity_eq_zero_notMem`, `unnormalizedDensity_lipschitzOn`,
  `extendedNormConst_pos_and_le`, `isProbabilityMeasure_explicitExtendedMech`.
- `\label{prop_replica}` (`AppendixPreliminaries.tex:42-44, 77-111`):
  `explicitExtendedMech_isDifferentiallyPrivate`, `explicitExtendedMech_eq_restrictedMech`.

## Formalization notes

- `MainStatistical.tex:69` states `d_H(X, Y) ≤ Lnr` in `Lemma 3.2`, whereas the
  proof (`AppendixMedian.tex:17`) and repaired `repTypicalSet` require `d_H(X, Y) ≤ Lnr / (2C)`.
- `MainStatistical.tex:38` uses cap `L * r * n`, repaired in `Defs.lean` to `L * r * n / (2 * C)`.
- `AppendixPreliminaries.tex:52, 127` omits the `exp((ε / 2) * d_H)` and `Z_hat` factors in
  `well_posed`; `extendedNormConst_pos_and_le` and `unnormalizedDensity_lipschitzOn` formalize
  the corrected bounds (the literal `≤ 1` inequality is refuted in `Errata.lean`).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2011_06202

/-! ### Restricted Mechanism Normalization and `norm_same` -/

section RestrictedNorm

private lemma continuous_flattenedScore (slope cap ε m : ℝ) :
    Continuous (flattenedScore slope cap ε m) := by
  have hfun : flattenedScore slope cap ε m =
      fun ω ↦ Real.exp (-(ε / 4) * min (slope * |m - ω|) cap) := by
    ext ω; exact flattenedScore_def slope cap ε m ω
  rw [hfun]
  fun_prop

private lemma measurable_flattenedScore (slope cap ε m : ℝ) :
    Measurable (flattenedScore slope cap ε m) :=
  (continuous_flattenedScore slope cap ε m).measurable

/-- Nonnegativity of `restrictedScore`. -/
lemma restrictedScore_nonneg (L R r C ε : ℝ) (n : ℕ) [NeZero n] (X : Fin n → ℝ) (ω : ℝ) :
    0 ≤ restrictedScore L R r C ε n X ω := by
  rw [restrictedScore_def]
  exact Set.indicator_nonneg (fun _ _ ↦ by
    rw [flattenedScore_def]; exact (Real.exp_pos _).le) ω

private lemma measurable_restrictedScore_apply (L R r C ε : ℝ) (n : ℕ) [NeZero n]
    (X : Fin n → ℝ) :
    Measurable (restrictedScore L R r C ε n X) := by
  have hfun : restrictedScore L R r C ε n X =
      (mechDomain R C r).indicator
        (flattenedScore (L * (n : ℝ) / (3 * C)) (L * r * (n : ℝ) / (2 * C)) ε (leftMedian X)) := by
    ext ω; exact restrictedScore_def L R r C ε n X ω
  rw [hfun]
  exact (measurable_flattenedScore _ _ _ _).indicator (measurableSet_mechDomain R C r)

/-- `restrictedScore` is integrable on `mechDomain R C r` with respect to Lebesgue measure. -/
lemma integrableOn_restrictedScore (L R r C ε : ℝ) (n : ℕ) [NeZero n] (X : Fin n → ℝ) :
    IntegrableOn (restrictedScore L R r C ε n X) (mechDomain R C r) volume := by
  have hcont : ContinuousOn (restrictedScore L R r C ε n X) (mechDomain R C r) := by
    refine (continuous_flattenedScore (L * (n : ℝ) / (3 * C)) (L * r * (n : ℝ) / (2 * C)) ε
      (leftMedian X)).continuousOn.congr fun ω hω ↦ ?_
    rw [restrictedScore_def, Set.indicator_of_mem hω]
  rw [mechDomain_def] at hcont ⊢
  exact hcont.integrableOn_Icc

private lemma integrable_restrictedScore_apply (L R r C ε : ℝ) (n : ℕ) [NeZero n]
    (X : Fin n → ℝ) :
    Integrable (restrictedScore L R r C ε n X) volume := by
  have hfun : restrictedScore L R r C ε n X =
      (mechDomain R C r).indicator (restrictedScore L R r C ε n X) := by
    ext ω
    by_cases hω : ω ∈ mechDomain R C r
    · rw [Set.indicator_of_mem hω]
    · rw [Set.indicator_of_notMem hω, restrictedScore_def, Set.indicator_of_notMem hω]
  rw [hfun]
  exact (integrable_indicator_iff (measurableSet_mechDomain R C r)).mpr
    (integrableOn_restrictedScore L R r C ε n X)

private lemma setIntegral_flattenedScore_eq_centered_val {L R r C ε m : ℝ} {n : ℕ}
    (hL : 0 < L) (hr : 0 < r) (hC : 1 / 2 < C)
    (hm : m ∈ Set.Icc (-R - r / 2) (R + r / 2)) :
    ∫ ω in mechDomain R C r,
        flattenedScore (L * (n : ℝ) / (3 * C)) (L * r * (n : ℝ) / (2 * C)) ε m ω =
      (2 * (R + 4 * C * r) - 3 * r) *
          Real.exp (-(ε / 4) * (L * r * (n : ℝ) / (2 * C))) +
        ∫ t in (-((3 / 2 : ℝ) * r))..((3 / 2 : ℝ) * r),
          flattenedScore (L * (n : ℝ) / (3 * C)) (L * r * (n : ℝ) / (2 * C)) ε 0 t := by
  let B : ℝ := R + 4 * C * r
  let s : ℝ := (3 / 2 : ℝ) * r
  let slope : ℝ := L * (n : ℝ) / (3 * C)
  let cap : ℝ := L * r * (n : ℝ) / (2 * C)
  let f : ℝ → ℝ := flattenedScore slope cap ε m
  have hC_pos : 0 < C := by linarith
  have hslope_nn : 0 ≤ slope := by positivity
  have hcap_eq : slope * s = cap := by
    dsimp only [slope, s, cap]
    field_simp [hC_pos.ne']
  have hm1 : -B ≤ m - s := by dsimp only [B, s]; nlinarith [hm.1]
  have hm2 : m - s ≤ m + s := by dsimp only [s]; linarith
  have hm3 : m + s ≤ B := by dsimp only [B, s]; nlinarith [hm.2]
  have hf_cont : Continuous f := continuous_flattenedScore slope cap ε m
  have h_Icc : ∫ ω in mechDomain R C r, f ω = ∫ ω in (-B)..B, f ω := by
    have hneg : -R - 4 * C * r = -B := by dsimp only [B]; ring
    rw [mechDomain_def, hneg]
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc,
      intervalIntegral.integral_of_le (by linarith)]
  have hsplit : ∫ ω in (-B)..B, f ω =
      (∫ ω in (-B)..(m - s), f ω) + (∫ ω in (m - s)..(m + s), f ω) +
        (∫ ω in (m + s)..B, f ω) := by
    have h12 : (∫ ω in (-B)..(m - s), f ω) + (∫ ω in (m - s)..(m + s), f ω) =
        ∫ ω in (-B)..(m + s), f ω :=
      intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)
    rw [h12]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)).symm
  have hleft : ∫ ω in (-B)..(m - s), f ω =
      ((m - s) - (-B)) * Real.exp (-(ε / 4) * cap) := by
    have hcongr : ∫ ω in (-B)..(m - s), f ω =
        ∫ _ in (-B)..(m - s), Real.exp (-(ε / 4) * cap) := by
      refine intervalIntegral.integral_congr fun ω hω ↦ ?_
      rw [Set.uIcc_of_le hm1] at hω
      have hdist : s ≤ |m - ω| := le_trans (by linarith [hω.2]) (le_abs_self (m - ω))
      have hmin : min (slope * |m - ω|) cap = cap :=
        min_eq_right (hcap_eq ▸ mul_le_mul_of_nonneg_left hdist hslope_nn)
      simp [f, flattenedScore_def, hmin]
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
  have hright : ∫ ω in (m + s)..B, f ω =
      (B - (m + s)) * Real.exp (-(ε / 4) * cap) := by
    have hcongr : ∫ ω in (m + s)..B, f ω =
        ∫ _ in (m + s)..B, Real.exp (-(ε / 4) * cap) := by
      refine intervalIntegral.integral_congr fun ω hω ↦ ?_
      rw [Set.uIcc_of_le hm3] at hω
      have hdist : s ≤ |m - ω| := by
        rw [abs_sub_comm]
        exact le_trans (by linarith [hω.1]) (le_abs_self (ω - m))
      have hmin : min (slope * |m - ω|) cap = cap :=
        min_eq_right (hcap_eq ▸ mul_le_mul_of_nonneg_left hdist hslope_nn)
      simp [f, flattenedScore_def, hmin]
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
  have hmid : ∫ ω in (m - s)..(m + s), f ω =
      ∫ t in (-s)..s, flattenedScore slope cap ε 0 t := by
    have hshift := intervalIntegral.integral_comp_add_right f m (a := -s) (b := s)
    have hsub1 : -s + m = m - s := by ring
    have hsub2 : s + m = m + s := by ring
    rw [hsub1, hsub2] at hshift
    rw [← hshift]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp [f, flattenedScore_def, abs_neg]
  rw [h_Icc, hsplit, hleft, hright, hmid]
  dsimp only [B, s, slope, cap]
  ring

/-- Translation invariance of the restricted normalizing constant: for any
`X ∈ repTypicalSet L R r C n` with `0 < L`, `0 < r`, and `1 / 2 < C`, `restrictedNormConst`
equals the integral centered at `0` over `mechDomain R C r`. -/
theorem restrictedNormConst_eq_centered {L R r C ε : ℝ} {n : ℕ} [NeZero n]
    (hL : 0 < L) (hr : 0 < r) (hC : 1 / 2 < C)
    {X : Fin n → ℝ} (hX : X ∈ repTypicalSet L R r C n) :
    restrictedNormConst L R r C ε n X =
      ∫ ω in mechDomain R C r,
        flattenedScore (L * (n : ℝ) / (3 * C)) (L * r * (n : ℝ) / (2 * C)) ε 0 ω := by
  have hm : leftMedian X ∈ Set.Icc (-R - r / 2) (R + r / 2) := (mem_repTypicalSet_iff.mp hX).1
  have h0 : (0 : ℝ) ∈ Set.Icc (-R - r / 2) (R + r / 2) := by
    constructor <;> linarith [hm.1, hm.2]
  have hscore : restrictedNormConst L R r C ε n X =
      ∫ ω in mechDomain R C r,
        flattenedScore (L * (n : ℝ) / (3 * C)) (L * r * (n : ℝ) / (2 * C)) ε
          (leftMedian X) ω := by
    rw [restrictedNormConst_def]
    refine setIntegral_congr_fun (measurableSet_mechDomain R C r) fun ω hω ↦ ?_
    rw [restrictedScore_def, Set.indicator_of_mem hω]
  rw [hscore, setIntegral_flattenedScore_eq_centered_val hL hr hC hm,
    setIntegral_flattenedScore_eq_centered_val hL hr hC h0]

/-- Strict positivity of `restrictedNormConst` whenever `R, r, C > 0` and `0 ≤ ε`. -/
theorem restrictedNormConst_pos {L R r C ε : ℝ} {n : ℕ} [NeZero n]
    (hR : 0 < R) (hr : 0 < r) (hC : 0 < C) (hε : 0 ≤ ε) (X : Fin n → ℝ) :
    0 < restrictedNormConst L R r C ε n X := by
  let B : ℝ := R + 4 * C * r
  let cap : ℝ := L * r * (n : ℝ) / (2 * C)
  let c₀ : ℝ := Real.exp (-(ε / 4) * cap)
  have hc₀_pos : 0 < c₀ := Real.exp_pos _
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hle_score : ∀ ω ∈ mechDomain R C r, c₀ ≤ restrictedScore L R r C ε n X ω := by
    intro ω hω
    rw [restrictedScore_def, Set.indicator_of_mem hω, flattenedScore_def]
    refine Real.exp_le_exp.mpr ?_
    exact mul_le_mul_of_nonpos_left (min_le_right _ _) (by linarith)
  have hint_const : IntegrableOn (fun _ : ℝ ↦ c₀) (mechDomain R C r) volume := by
    rw [mechDomain_def]
    exact continuousOn_const.integrableOn_Icc
  have hmono := setIntegral_mono_on hint_const (integrableOn_restrictedScore L R r C ε n X)
    (measurableSet_mechDomain R C r) hle_score
  have hconst_eval : ∫ _ in mechDomain R C r, c₀ = (2 * B) * c₀ := by
    have hsub : R + 4 * C * r - (-R - 4 * C * r) = 2 * B := by dsimp only [B]; ring
    rw [setIntegral_const, mechDomain_def, measureReal_def, Real.volume_Icc, hsub,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
  have hpos_lower : 0 < (2 * B) * c₀ := mul_pos (by linarith) hc₀_pos
  rw [restrictedNormConst_def]
  linarith [hconst_eval]

/-- For all `X : Fin n → ℝ` (with `R, r, C > 0` and `0 ≤ ε`), `restrictedMech L R r C ε n X` is a
probability measure on `ℝ`. -/
theorem isProbabilityMeasure_restrictedMech {L R r C ε : ℝ} {n : ℕ} [NeZero n]
    (hR : 0 < R) (hr : 0 < r) (hC : 0 < C) (hε : 0 ≤ ε) (X : Fin n → ℝ) :
    IsProbabilityMeasure (restrictedMech L R r C ε n X) := by
  refine ⟨?_⟩
  let Z : ℝ := restrictedNormConst L R r C ε n X
  have hZ_pos : 0 < Z := restrictedNormConst_pos hR hr hC hε X
  have hlint : ∫⁻ ω, ENNReal.ofReal (restrictedScore L R r C ε n X ω) ∂volume =
      ENNReal.ofReal Z := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_restrictedScore_apply L R r C ε n X)
      (ae_of_all volume fun ω ↦ restrictedScore_nonneg L R r C ε n X ω)]
    congr 1
    have hfun : restrictedScore L R r C ε n X =
        (mechDomain R C r).indicator (restrictedScore L R r C ε n X) := by
      ext ω
      by_cases hω : ω ∈ mechDomain R C r
      · rw [Set.indicator_of_mem hω]
      · rw [Set.indicator_of_notMem hω, restrictedScore_def, Set.indicator_of_notMem hω]
    calc
      ∫ ω, restrictedScore L R r C ε n X ω =
          ∫ ω, (mechDomain R C r).indicator (restrictedScore L R r C ε n X) ω := by
        rw [← hfun]
      _ = ∫ ω in mechDomain R C r, restrictedScore L R r C ε n X ω :=
        integral_indicator (measurableSet_mechDomain R C r)
      _ = Z := (restrictedNormConst_def L R r C ε n X).symm
  rw [restrictedMech_def, smul_apply, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, smul_eq_mul, hlint]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hZ_pos).ne' ENNReal.ofReal_lt_top.ne

end RestrictedNorm

/-! ### Median Sensitivity on `repTypicalSet` (`lemma:sensitivity-median`) -/

section MedianSensitivity

private lemma leftMedian_le_and_le_orderStatistic_of_agree {n k : ℕ} [NeZero n]
    {S : Finset (Fin n)} (hS_compl : (Sᶜ).card = k) (hq_lt_S : (n - 1) / 2 < S.card)
    (hqk_lt_n : (n - 1) / 2 + k < n) (Z : Fin S.card → ℝ) (e : Fin S.card ≃o ↥S)
    {W : Fin n → ℝ} (hW_agree : ∀ j : Fin S.card, W (e j).1 = Z j) :
    leftMedian W ≤ TauCeti.orderStatistic ⟨(n - 1) / 2, hq_lt_S⟩ Z ∧
      TauCeti.orderStatistic ⟨(n - 1) / 2, hq_lt_S⟩ Z ≤
        TauCeti.orderStatistic ⟨(n - 1) / 2 + k, hqk_lt_n⟩ W := by
  let q : ℕ := (n - 1) / 2
  let z₀ : ℝ := TauCeti.orderStatistic ⟨q, hq_lt_S⟩ Z
  constructor
  · have hZ_lt : q < (Finset.univ.filter fun j : Fin S.card ↦ Z j ≤ z₀).card :=
      (TauCeti.orderStatistic_le_iff ⟨q, hq_lt_S⟩ Z z₀).mp le_rfl
    have hcard_le : (Finset.univ.filter fun j : Fin S.card ↦ Z j ≤ z₀).card ≤
        (Finset.univ.filter fun i : Fin n ↦ W i ≤ z₀).card := by
      refine Finset.card_le_card_of_injOn (fun j ↦ (e j).1) ?_ ?_
      · intro j hj
        rw [Finset.mem_coe, Finset.mem_filter] at hj ⊢
        exact ⟨Finset.mem_univ _, (hW_agree j).symm ▸ hj.2⟩
      · intro j₁ _ j₂ _ h
        exact e.injective (Subtype.ext h)
    exact (leftMedian_le_iff W z₀).mpr (lt_of_lt_of_le hZ_lt hcard_le)
  · by_contra hlt
    rw [not_le] at hlt
    have hW_lt : q + k < (Finset.univ.filter fun i : Fin n ↦ W i < z₀).card :=
      (TauCeti.orderStatistic_lt_iff ⟨q + k, hqk_lt_n⟩ W z₀).mp hlt
    let T : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ W i < z₀
    have hW_lt' : q + k < T.card := hW_lt
    have hT_sub : T ⊆ (T ∩ S) ∪ Sᶜ := fun i hi ↦ by
      by_cases hiS : i ∈ S <;> simp [hi, hiS]
    have hT_card : T.card ≤ (T ∩ S).card + k := by
      have h1 := (Finset.card_le_card hT_sub).trans (Finset.card_union_le (T ∩ S) (Sᶜ))
      omega
    have hTS_lt : q < (T ∩ S).card := by omega
    let j0 : Fin S.card := ⟨0, by omega⟩
    have hcard_Z : (T ∩ S).card ≤
        (Finset.univ.filter fun j : Fin S.card ↦ Z j < z₀).card := by
      refine Finset.card_le_card_of_injOn
        (fun i ↦ if hi : i ∈ S then e.symm ⟨i, hi⟩ else j0) ?_ ?_
      · intro i hi
        rw [Finset.mem_coe, Finset.mem_inter] at hi
        have hiT : W i < z₀ := (Finset.mem_filter.mp hi.1).2
        dsimp only
        rw [Finset.mem_coe, Finset.mem_filter, dite_eq_left hi.2]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [← hW_agree (e.symm ⟨i, hi.2⟩), e.apply_symm_apply]
        exact hiT
      · intro i₁ hi₁ i₂ hi₂ heq
        have h1 : i₁ ∈ S := (Finset.mem_inter.mp (Finset.mem_coe.mp hi₁)).2
        have h2 : i₂ ∈ S := (Finset.mem_inter.mp (Finset.mem_coe.mp hi₂)).2
        dsimp only at heq
        rw [dite_eq_left h1, dite_eq_left h2] at heq
        have hsub := congrArg (fun j ↦ (e j).1) heq
        simpa using hsub
    have hZ_lt : q < (Finset.univ.filter fun j : Fin S.card ↦ Z j < z₀).card :=
      lt_of_lt_of_le hTS_lt hcard_Z
    exact lt_irrefl z₀ ((TauCeti.orderStatistic_lt_iff ⟨q, hq_lt_S⟩ Z z₀).mpr hZ_lt)

/-- Tie-free sensitivity of `leftMedian` on `repTypicalSet`: for `X, Y ∈ repTypicalSet L R r C n`
within Hamming distance `L * n * r / (2 * C)` (with `L * r ≤ 1 / 2` and `1 / 2 < C`), the
medians differ by at most `hammingDist X Y * C / (L * n)`. -/
theorem sensitivity_median {L R r C : ℝ} {n : ℕ} [NeZero n]
    (hLr : L * r ≤ 1 / 2) (hC : 1 / 2 < C) {X Y : Fin n → ℝ}
    (hX : X ∈ repTypicalSet L R r C n) (hY : Y ∈ repTypicalSet L R r C n)
    (hdist : (hammingDist X Y : ℝ) ≤ L * (n : ℝ) * r / (2 * C)) :
    |leftMedian X - leftMedian Y| ≤ (hammingDist X Y : ℝ) * C / (L * (n : ℝ)) := by
  let k : ℕ := hammingDist X Y
  rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
  · have hXY : X = Y := hammingDist_eq_zero.mp hk0
    subst hXY
    simp
  · have hn_pos : 0 < n := NeZero.pos n
    have hnR_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    have hC_pos : 0 < C := by linarith
    have hk_lt_half : (k : ℝ) < (n : ℝ) / 2 := by
      have h1 : L * (n : ℝ) * r / (2 * C) ≤ ((1 / 2) * (n : ℝ)) / (2 * C) := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        calc
          L * (n : ℝ) * r = (L * r) * (n : ℝ) := by ring
          _ ≤ (1 / 2) * (n : ℝ) := mul_le_mul_of_nonneg_right hLr hnR_pos.le
      have h2 : ((1 / 2) * (n : ℝ)) / (2 * C) < ((1 / 2) * (n : ℝ)) / 1 :=
        div_lt_div_of_pos_left (by positivity) zero_lt_one (by linarith)
      have h3 : ((1 / 2) * (n : ℝ)) / 1 = (n : ℝ) / 2 := by ring
      exact lt_of_le_of_lt (le_trans hdist h1) (h3 ▸ h2)
    have h2k_lt_n : 2 * k < n := by
      have hR : ((2 * k : ℕ) : ℝ) < (n : ℝ) := by
        push_cast
        linarith
      exact_mod_cast hR
    let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ X i = Y i
    have hS_compl : (Sᶜ).card = k := by
      have hfilt : Sᶜ = Finset.univ.filter fun i : Fin n ↦ X i ≠ Y i := by
        ext i; simp [S]
      rw [hfilt]
      rfl
    have hS_card : S.card + k = n := by
      have hc : S.card + (Sᶜ).card = n := by
        rw [Finset.card_compl, Fintype.card_fin]
        exact Nat.add_sub_cancel' (by simpa [Fintype.card_fin] using Finset.card_le_univ S)
      omega
    have hq_lt_S : (n - 1) / 2 < S.card := by omega
    have hqk_lt_n : (n - 1) / 2 + k < n := by omega
    let e : Fin S.card ≃o ↥S := Finset.orderIsoOfFin S rfl
    let Z : Fin S.card → ℝ := fun j ↦ X (e j).1
    let z₀ : ℝ := TauCeti.orderStatistic ⟨(n - 1) / 2, hq_lt_S⟩ Z
    have hZ_X : ∀ j : Fin S.card, X (e j).1 = Z j := fun _ ↦ rfl
    have hZ_Y : ∀ j : Fin S.card, Y (e j).1 = Z j := fun j ↦ by
      have hj : (e j).1 ∈ S := (e j).2
      exact ((Finset.mem_filter.mp hj).2).symm
    obtain ⟨hXm_le, hz_le_X⟩ :=
      leftMedian_le_and_le_orderStatistic_of_agree hS_compl hq_lt_S hqk_lt_n Z e hZ_X
    obtain ⟨hYm_le, hz_le_Y⟩ :=
      leftMedian_le_and_le_orderStatistic_of_agree hS_compl hq_lt_S hqk_lt_n Z e hZ_Y
    have hX_space :
        TauCeti.orderStatistic ⟨(n - 1) / 2 + k, hqk_lt_n⟩ X - leftMedian X ≤
          (k : ℝ) * C / (L * (n : ℝ)) :=
      ((mem_repTypicalSet_iff.mp hX).2 k hk_pos hdist).1 hqk_lt_n
    have hY_space :
        TauCeti.orderStatistic ⟨(n - 1) / 2 + k, hqk_lt_n⟩ Y - leftMedian Y ≤
          (k : ℝ) * C / (L * (n : ℝ)) :=
      ((mem_repTypicalSet_iff.mp hY).2 k hk_pos hdist).1 hqk_lt_n
    have hzX_bound : z₀ - leftMedian X ≤ (k : ℝ) * C / (L * (n : ℝ)) := by linarith
    have hzY_bound : z₀ - leftMedian Y ≤ (k : ℝ) * C / (L * (n : ℝ)) := by linarith
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Corollary matching the `3 * C / (L * n)` sensitivity constant stated in the paper. -/
theorem sensitivity_median_three {L R r C : ℝ} {n : ℕ} [NeZero n]
    (hLr : L * r ≤ 1 / 2) (hC : 1 / 2 < C) {X Y : Fin n → ℝ}
    (hX : X ∈ repTypicalSet L R r C n) (hY : Y ∈ repTypicalSet L R r C n)
    (hdist : (hammingDist X Y : ℝ) ≤ L * (n : ℝ) * r / (2 * C)) :
    |leftMedian X - leftMedian Y| ≤ (3 * C / (L * (n : ℝ))) * (hammingDist X Y : ℝ) := by
  have h1 := sensitivity_median hLr hC hX hY hdist
  have hnn : 0 ≤ (hammingDist X Y : ℝ) * C / (L * (n : ℝ)) :=
    le_trans (abs_nonneg _) h1
  have h3 : (hammingDist X Y : ℝ) * C / (L * (n : ℝ)) ≤
      (3 * C / (L * (n : ℝ))) * (hammingDist X Y : ℝ) := by
    have hmul : (3 * C / (L * (n : ℝ))) * (hammingDist X Y : ℝ) =
        3 * ((hammingDist X Y : ℝ) * C / (L * (n : ℝ))) := by ring
    rw [hmul]
    linarith
  exact h1.trans h3

end MedianSensitivity

/-! ### Restricted Differential Privacy (`lem:restricted-DP`) -/

section RestrictedDP

/-- For all `X, Y ∈ repTypicalSet L R r C n`, the clipped scaled difference of medians is at
most `hammingDist X Y`. -/
theorem clipped_median_diff_le_hammingDist {L R r C : ℝ} {n : ℕ} [NeZero n]
    (hL : 0 < L) (hLr : L * r ≤ 1 / 2) (hC : 1 / 2 < C)
    {X Y : Fin n → ℝ} (hX : X ∈ repTypicalSet L R r C n) (hY : Y ∈ repTypicalSet L R r C n) :
    min ((L * (n : ℝ) / (3 * C)) * |leftMedian X - leftMedian Y|) (L * r * (n : ℝ) / (2 * C)) ≤
      (hammingDist X Y : ℝ) := by
  by_cases hdist : (hammingDist X Y : ℝ) ≤ L * (n : ℝ) * r / (2 * C)
  · refine (min_le_left _ _).trans ?_
    have hsens := sensitivity_median hLr hC hX hY hdist
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    have hC_pos : 0 < C := by linarith
    have hslope_nn : 0 ≤ L * (n : ℝ) / (3 * C) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hsens hslope_nn
    have hsimp : (L * (n : ℝ) / (3 * C)) * ((hammingDist X Y : ℝ) * C / (L * (n : ℝ))) =
        (hammingDist X Y : ℝ) / 3 := by
      field_simp [hL.ne', hC_pos.ne', hn_pos.ne']
    have hdiv3 : (hammingDist X Y : ℝ) / 3 ≤ (hammingDist X Y : ℝ) := by
      have hnn : (0 : ℝ) ≤ (hammingDist X Y : ℝ) := Nat.cast_nonneg _
      linarith
    exact hmul.trans (hsimp ▸ hdiv3)
  · rw [not_le] at hdist
    refine (min_le_right _ _).trans ?_
    have heq : L * r * (n : ℝ) / (2 * C) = L * (n : ℝ) * r / (2 * C) := by ring
    linarith

/-- The flattened-Laplace mechanism `restrictedMech L R r C ε n` is `(ε / 2)`-differentially
private on `repTypicalSet L R r C n` with respect to Hamming distance. -/
theorem restrictedMech_isPureDPOn {L R r C ε : ℝ} {n : ℕ} [NeZero n]
    (hL : 0 < L) (hR : 0 < R) (hr : 0 < r) (hLr : L * r ≤ 1 / 2) (hC : 1 / 2 < C)
    (hε : 0 ≤ ε) :
    InformationTheory.IsPureDPOn (fun X Y : Fin n → ℝ ↦ (hammingDist X Y : ℝ))
      (repTypicalSet L R r C n) (restrictedMech L R r C ε n) (ε / 2) := by
  let Z₀ : ℝ := restrictedNormConst L R r C ε n (0 : Fin n → ℝ)
  have hC_pos : 0 < C := by linarith
  have hZ₀_pos : 0 < Z₀ := restrictedNormConst_pos hR hr hC_pos hε 0
  have h0_mem : (0 : Fin n → ℝ) ∈ repTypicalSet L R r C n :=
    zero_mem_repTypicalSet hL hR hr hC_pos n
  have hZ_const : ∀ X ∈ repTypicalSet L R r C n, restrictedNormConst L R r C ε n X = Z₀ := by
    intro X hX
    rw [restrictedNormConst_eq_centered hL hr hC hX,
      ← restrictedNormConst_eq_centered hL hr hC h0_mem]
  let f : (Fin n → ℝ) → ℝ → ℝ := fun X ω ↦ Z₀⁻¹ * restrictedScore L R r C ε n X ω
  have hmech_eq : ∀ X ∈ repTypicalSet L R r C n,
      restrictedMech L R r C ε n X = volume.withDensity fun ω ↦ ENNReal.ofReal (f X ω) := by
    intro X hX
    rw [restrictedMech_def, hZ_const X hX, ← ENNReal.ofReal_inv_of_pos hZ₀_pos,
      ← withDensity_smul _ (measurable_restrictedScore_apply L R r C ε n X).ennreal_ofReal]
    refine withDensity_congr_ae (ae_of_all volume fun ω ↦ ?_)
    simp [f, ENNReal.ofReal_mul (inv_nonneg.mpr hZ₀_pos.le)]
  have hf_meas : ∀ X ∈ repTypicalSet L R r C n, Measurable (f X) := fun X _ ↦
    measurable_const.mul (measurable_restrictedScore_apply L R r C ε n X)
  have hf_nn : ∀ X ∈ repTypicalSet L R r C n, ∀ ω, 0 ≤ f X ω := fun X _ ω ↦
    mul_nonneg (inv_nonneg.mpr hZ₀_pos.le) (restrictedScore_nonneg L R r C ε n X ω)
  have hf_fin : ∀ X ∈ repTypicalSet L R r C n,
      IsFiniteMeasure (volume.withDensity fun ω ↦ ENNReal.ofReal (f X ω)) := by
    intro X hX
    rw [← hmech_eq X hX]
    have _ := isProbabilityMeasure_restrictedMech (L := L) hR hr hC_pos hε X
    infer_instance
  have hd_symm : ∀ X X' : Fin n → ℝ, (hammingDist X X' : ℝ) = (hammingDist X' X : ℝ) :=
    fun X X' ↦ by rw [hammingDist_comm]
  have hDP_dens : InformationTheory.IsPureDPOn
      (fun X Y : Fin n → ℝ ↦ (hammingDist X Y : ℝ)) (repTypicalSet L R r C n)
      (fun X ↦ volume.withDensity fun ω ↦ ENNReal.ofReal (f X ω)) (ε / 2) := by
    refine (InformationTheory.isPureDPOn_withDensity_iff hd_symm hf_meas hf_nn hf_fin
      (ε / 2)).mpr ?_
    intro X hX X' hX'
    refine ae_of_all volume fun ω ↦ ?_
    by_cases hω : ω ∈ mechDomain R C r
    · let slope : ℝ := L * (n : ℝ) / (3 * C)
      let cap : ℝ := L * r * (n : ℝ) / (2 * C)
      have hslope_nn : 0 ≤ slope := by positivity
      have hcap_nn : 0 ≤ cap := by positivity
      have htri : min (slope * |leftMedian X' - ω|) cap ≤
          min (slope * |leftMedian X - leftMedian X'|) cap +
            min (slope * |leftMedian X - ω|) cap := by
        have hsum : (leftMedian X' - leftMedian X) + (leftMedian X - ω) =
            leftMedian X' - ω := by ring
        have ht := InformationTheory.min_abs_triangle hslope_nn hcap_nn
          (leftMedian X' - leftMedian X) (leftMedian X - ω)
        rwa [hsum, abs_sub_comm (leftMedian X') (leftMedian X)] at ht
      have hclip := clipped_median_diff_le_hammingDist hL hLr hC hX hX'
      have hsub_min : min (slope * |leftMedian X' - ω|) cap -
          min (slope * |leftMedian X - ω|) cap ≤ (hammingDist X X' : ℝ) := by
        linarith
      have hexp_le : -(ε / 4) * min (slope * |leftMedian X - ω|) cap ≤
          (ε / 2) * (hammingDist X X' : ℝ) +
            (-(ε / 4) * min (slope * |leftMedian X' - ω|) cap) := by
        have h1 : (ε / 4) * (min (slope * |leftMedian X' - ω|) cap -
            min (slope * |leftMedian X - ω|) cap) ≤ (ε / 4) * (hammingDist X X' : ℝ) :=
          mul_le_mul_of_nonneg_left hsub_min (by linarith)
        have h2 : (ε / 4) * (hammingDist X X' : ℝ) ≤ (ε / 2) * (hammingDist X X' : ℝ) := by
          have hd_nn : (0 : ℝ) ≤ (hammingDist X X' : ℝ) := Nat.cast_nonneg _
          nlinarith
        linarith
      have hscore_le : restrictedScore L R r C ε n X ω ≤
          Real.exp ((ε / 2) * (hammingDist X X' : ℝ)) * restrictedScore L R r C ε n X' ω := by
        rw [restrictedScore_def, Set.indicator_of_mem hω, flattenedScore_def,
          restrictedScore_def, Set.indicator_of_mem hω, flattenedScore_def, ← Real.exp_add]
        exact Real.exp_le_exp.mpr hexp_le
      dsimp only [f]
      have hmul := mul_le_mul_of_nonneg_left hscore_le (inv_nonneg.mpr hZ₀_pos.le)
      linarith [mul_left_comm Z₀⁻¹ (Real.exp ((ε / 2) * (hammingDist X X' : ℝ)))
        (restrictedScore L R r C ε n X' ω)]
    · simp [f, restrictedScore_def, Set.indicator_of_notMem hω]
  rw [InformationTheory.isPureDPOn_iff] at hDP_dens ⊢
  intro X hX X' hX'
  rw [hmech_eq X hX, hmech_eq X' hX']
  exact hDP_dens X hX X' hX'

end RestrictedDP

/-! ### Existence of Global Extension (`extension` / `extensionApp`) -/

section ExtensionExistence

/-- Applying the Hamming Extension Lemma to `restrictedMech` on `repTypicalSet L R r C n` yields
a global `ε`-differentially private probability-measure mechanism agreeing identically with
`restrictedMech` on `repTypicalSet`. -/
theorem exists_dp_extension_of_restrictedMech {L R r C ε : ℝ} {n : ℕ} [NeZero n]
    (hL : 0 < L) (hR : 0 < R) (hr : 0 < r) (hLr : L * r ≤ 1 / 2) (hC : 1 / 2 < C)
    (hε : 0 ≤ ε) :
    ∃ A : (Fin n → ℝ) → Measure ℝ,
      (∀ X, IsProbabilityMeasure (A X)) ∧
      InformationTheory.IsDifferentiallyPrivate A ε 0 ∧
      ∀ X ∈ repTypicalSet L R r C n, A X = restrictedMech L R r C ε n X := by
  have hC_pos : 0 < C := by linarith
  have hH : (repTypicalSet L R r C n).Nonempty := ⟨0, zero_mem_repTypicalSet hL hR hr hC_pos n⟩
  have hprob : ∀ X ∈ repTypicalSet L R r C n,
      IsProbabilityMeasure (restrictedMech L R r C ε n X) := fun X _ ↦
    isProbabilityMeasure_restrictedMech hR hr hC_pos hε X
  have hDP := restrictedMech_isPureDPOn hL hR hr hLr hC hε (n := n)
  obtain ⟨A, hA_prob, hA_DP, _, hA_eq⟩ :=
    InformationTheory.borgs_extension_lemma_hamming hH hprob (by linarith : 0 ≤ ε / 2) hDP
  have h2 : 2 * (ε / 2) = ε := by ring
  rw [h2] at hA_DP
  exact ⟨A, hA_prob, hA_DP, hA_eq⟩

end ExtensionExistence

/-! ### Well-Posedness of the Explicit Extended Density (`well_posed`) -/

section WellPosed

private noncomputable def scoreExp (L r C ε : ℝ) (n : ℕ) [NeZero n]
    (X X' : Fin n → ℝ) (ω : ℝ) : ℝ :=
  (ε / 2) * (hammingDist X X' : ℝ) -
    (ε / 4) * min ((L * (n : ℝ) / (3 * C)) * |leftMedian X' - ω|) (L * r * (n : ℝ) / (2 * C))

private lemma scoreExp_ge_neg_cap {L r C ε : ℝ} {n : ℕ} [NeZero n]
    (hε : 0 ≤ ε) (X X' : Fin n → ℝ) (ω : ℝ) :
    -(ε / 4) * (L * r * (n : ℝ) / (2 * C)) ≤ scoreExp L r C ε n X X' ω := by
  dsimp only [scoreExp]
  have hhd : 0 ≤ (ε / 2) * (hammingDist X X' : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
  have hmin : (ε / 4) * min ((L * (n : ℝ) / (3 * C)) * |leftMedian X' - ω|)
      (L * r * (n : ℝ) / (2 * C)) ≤ (ε / 4) * (L * r * (n : ℝ) / (2 * C)) :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
  linarith

private lemma scoreExp_bddBelow {L R r C ε : ℝ} {n : ℕ} [NeZero n]
    (hε : 0 ≤ ε) (X : Fin n → ℝ) (ω : ℝ) :
    BddBelow (Set.range fun X' : {X' : Fin n → ℝ // X' ∈ repTypicalSet L R r C n} ↦
      scoreExp L r C ε n X X'.1 ω) := by
  refine ⟨-(ε / 4) * (L * r * (n : ℝ) / (2 * C)), ?_⟩
  rintro _ ⟨X', rfl⟩
  exact scoreExp_ge_neg_cap hε X X'.1 ω

private lemma exp_unnormalizedExponent_eq_ciInf {L R r C ε : ℝ} {n : ℕ} [NeZero n]
    (hL : 0 < L) (hR : 0 < R) (hr : 0 < r) (hC : 0 < C) (hε : 0 ≤ ε)
    (X : Fin n → ℝ) (ω : ℝ) :
    Real.exp (unnormalizedExponent L R r C ε n X ω) =
      ⨅ X' : {X' : Fin n → ℝ // X' ∈ repTypicalSet L R r C n},
        Real.exp (scoreExp L r C ε n X X'.1 ω) := by
  have _ : Nonempty {X' : Fin n → ℝ // X' ∈ repTypicalSet L R r C n} :=
    ⟨⟨0, zero_mem_repTypicalSet hL hR hr hC n⟩⟩
  have hbdd_exp : BddBelow (Set.range fun X' : {X' : Fin n → ℝ // X' ∈ repTypicalSet L R r C n} ↦
      Real.exp (scoreExp L r C ε n X X'.1 ω)) :=
    ⟨0, by rintro _ ⟨_, rfl⟩; exact (Real.exp_pos _).le⟩
  have hbdd_e := scoreExp_bddBelow (L := L) (R := R) (r := r) (C := C) hε X ω
  have h_unfold : unnormalizedExponent L R r C ε n X ω =
      ⨅ X' : {X' : Fin n → ℝ // X' ∈ repTypicalSet L R r C n},
        scoreExp L r C ε n X X'.1 ω :=
    unnormalizedExponent_def L R r C ε n X ω
  rw [h_unfold]
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun X' ↦ Real.exp_le_exp.mpr (ciInf_le hbdd_e X')
  · let M : ℝ := ⨅ X' : {X' : Fin n → ℝ // X' ∈ repTypicalSet L R r C n},
      Real.exp (scoreExp L r C ε n X X'.1 ω)
    have hM_pos : 0 < M := by
      have hlo : Real.exp (-(ε / 4) * (L * r * (n : ℝ) / (2 * C))) ≤ M :=
        le_ciInf fun X' ↦ Real.exp_le_exp.mpr (scoreExp_ge_neg_cap hε X X'.1 ω)
      exact lt_of_lt_of_le (Real.exp_pos _) hlo
    have hlog_le : Real.log M ≤
        ⨅ X' : {X' : Fin n → ℝ // X' ∈ repTypicalSet L R r C n},
          scoreExp L r C ε n X X'.1 ω := by
      refine le_ciInf fun X' ↦ ?_
      rw [Real.log_le_iff_le_exp hM_pos]
      exact ciInf_le hbdd_exp X'
    calc
      M = Real.exp (Real.log M) := (Real.exp_log hM_pos).symm
      _ ≤ Real.exp (⨅ X' : {X' : Fin n → ℝ // X' ∈ repTypicalSet L R r C n},
          scoreExp L r C ε n X X'.1 ω) := Real.exp_le_exp.mpr hlog_le

private lemma abs_exp_neg_sub_exp_neg_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm (Real.exp (-a)), abs_sub_comm a]
    exact this hb ha (le_of_not_ge hab)
  have hge : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith)
  rw [abs_of_nonneg (sub_nonneg.mpr hge), abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab)]
  have hadd : -b = -a + -(b - a) := by ring
  have h1 : 1 - Real.exp (-(b - a)) ≤ b - a := by linarith [Real.add_one_le_exp (-(b - a))]
  have hexp_le_one : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hnn : 0 ≤ 1 - Real.exp (-(b - a)) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  calc
    Real.exp (-a) - Real.exp (-b)
        = Real.exp (-a) * (1 - Real.exp (-(b - a))) := by rw [hadd, Real.exp_add]; ring
    _ ≤ 1 * (b - a) := mul_le_mul hexp_le_one h1 hnn zero_le_one
    _ = b - a := one_mul _

private lemma exp_scoreExp_lipschitzWith {L r C ε : ℝ} {n : ℕ} [NeZero n]
    (hL : 0 < L) (hr : 0 < r) (hC : 0 < C) (hε : 0 ≤ ε)
    (X X' : Fin n → ℝ) :
    LipschitzWith (Real.toNNReal (Real.exp ((ε / 2) * (n : ℝ)) * (ε * L * (n : ℝ) / (12 * C))))
      (fun ω ↦ Real.exp (scoreExp L r C ε n X X' ω)) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro ω₁ ω₂
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  let slope : ℝ := L * (n : ℝ) / (3 * C)
  let cap : ℝ := L * r * (n : ℝ) / (2 * C)
  have hslope_nn : 0 ≤ slope := by positivity
  have hcap_nn : 0 ≤ cap := by positivity
  let a : ℝ := (ε / 4) * min (slope * |leftMedian X' - ω₁|) cap
  let b : ℝ := (ε / 4) * min (slope * |leftMedian X' - ω₂|) cap
  have ha_nn : 0 ≤ a :=
    mul_nonneg (by linarith) (le_min (mul_nonneg hslope_nn (abs_nonneg _)) hcap_nn)
  have hb_nn : 0 ≤ b :=
    mul_nonneg (by linarith) (le_min (mul_nonneg hslope_nn (abs_nonneg _)) hcap_nn)
  have hmin_diff : |min (slope * |leftMedian X' - ω₁|) cap -
      min (slope * |leftMedian X' - ω₂|) cap| ≤ slope * |ω₁ - ω₂| := by
    have h12 : min (slope * |leftMedian X' - ω₁|) cap ≤
        slope * |ω₁ - ω₂| + min (slope * |leftMedian X' - ω₂|) cap := by
      have ht := InformationTheory.min_abs_triangle hslope_nn hcap_nn
        (ω₂ - ω₁) (leftMedian X' - ω₂)
      have hsum : (ω₂ - ω₁) + (leftMedian X' - ω₂) = leftMedian X' - ω₁ := by ring
      rw [hsum, abs_sub_comm ω₂ ω₁] at ht
      exact ht.trans (add_le_add (min_le_left _ _) le_rfl)
    have h21 : min (slope * |leftMedian X' - ω₂|) cap ≤
        slope * |ω₁ - ω₂| + min (slope * |leftMedian X' - ω₁|) cap := by
      have ht := InformationTheory.min_abs_triangle hslope_nn hcap_nn
        (ω₁ - ω₂) (leftMedian X' - ω₁)
      have hsum : (ω₁ - ω₂) + (leftMedian X' - ω₁) = leftMedian X' - ω₂ := by ring
      rw [hsum] at ht
      exact ht.trans (add_le_add (min_le_left _ _) le_rfl)
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hab_diff : |a - b| ≤ (ε * L * (n : ℝ) / (12 * C)) * |ω₁ - ω₂| := by
    have hsub : a - b = (ε / 4) * (min (slope * |leftMedian X' - ω₁|) cap -
        min (slope * |leftMedian X' - ω₂|) cap) := by dsimp only [a, b]; ring
    rw [hsub, abs_mul, abs_of_nonneg (by linarith : 0 ≤ ε / 4)]
    have hcoeff : (ε / 4) * slope = ε * L * (n : ℝ) / (12 * C) := by
      dsimp only [slope]; ring
    calc
      (ε / 4) * |min (slope * |leftMedian X' - ω₁|) cap -
          min (slope * |leftMedian X' - ω₂|) cap|
          ≤ (ε / 4) * (slope * |ω₁ - ω₂|) :=
        mul_le_mul_of_nonneg_left hmin_diff (by linarith)
      _ = (ε * L * (n : ℝ) / (12 * C)) * |ω₁ - ω₂| := by rw [← mul_assoc, hcoeff]
  have hexp_hd : Real.exp ((ε / 2) * (hammingDist X X' : ℝ)) ≤ Real.exp ((ε / 2) * (n : ℝ)) := by
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by linarith))
    have hle : hammingDist X X' ≤ n := by
      simpa [Fintype.card_fin] using (hammingDist_le_card_fintype : hammingDist X X' ≤ _)
    exact_mod_cast hle
  have hrewrite : ∀ ω : ℝ, Real.exp (scoreExp L r C ε n X X' ω) =
      Real.exp ((ε / 2) * (hammingDist X X' : ℝ)) *
        Real.exp (-((ε / 4) * min (slope * |leftMedian X' - ω|) cap)) := fun ω ↦ by
    dsimp only [scoreExp, slope, cap]
    rw [← Real.exp_add, sub_eq_add_neg]
  rw [hrewrite ω₁, hrewrite ω₂, ← mul_sub, abs_mul,
    abs_of_nonneg (Real.exp_pos _).le]
  calc
    Real.exp ((ε / 2) * (hammingDist X X' : ℝ)) * |Real.exp (-a) - Real.exp (-b)|
        ≤ Real.exp ((ε / 2) * (n : ℝ)) * |a - b| :=
      mul_le_mul hexp_hd (abs_exp_neg_sub_exp_neg_le ha_nn hb_nn) (abs_nonneg _)
        (Real.exp_pos _).le
    _ ≤ Real.exp ((ε / 2) * (n : ℝ)) * ((ε * L * (n : ℝ) / (12 * C)) * |ω₁ - ω₂|) :=
      mul_le_mul_of_nonneg_left hab_diff (Real.exp_pos _).le
    _ = (Real.exp ((ε / 2) * (n : ℝ)) * (ε * L * (n : ℝ) / (12 * C))) * |ω₁ - ω₂| := by ring

private lemma lipschitzWith_exp_unnormalizedExponent {L R r C ε : ℝ} {n : ℕ} [NeZero n]
    (hL : 0 < L) (hR : 0 < R) (hr : 0 < r) (hC : 0 < C) (hε : 0 ≤ ε) (X : Fin n → ℝ) :
    LipschitzWith (Real.toNNReal (Real.exp ((ε / 2) * (n : ℝ)) * (ε * L * (n : ℝ) / (12 * C))))
      (fun ω ↦ Real.exp (unnormalizedExponent L R r C ε n X ω)) := by
  let K : ℝ≥0 := Real.toNNReal (Real.exp ((ε / 2) * (n : ℝ)) * (ε * L * (n : ℝ) / (12 * C)))
  have _ : Nonempty {X' : Fin n → ℝ // X' ∈ repTypicalSet L R r C n} :=
    ⟨⟨0, zero_mem_repTypicalSet hL hR hr hC n⟩⟩
  rw [lipschitzWith_iff_dist_le_mul]
  intro ω₁ ω₂
  rw [exp_unnormalizedExponent_eq_ciInf hL hR hr hC hε,
    exp_unnormalizedExponent_eq_ciInf hL hR hr hC hε, Real.dist_eq, Real.dist_eq]
  have hbdd : ∀ ω, BddBelow (Set.range fun X' : {X' : Fin n → ℝ // X' ∈ repTypicalSet L R r C n} ↦
      Real.exp (scoreExp L r C ε n X X'.1 ω)) :=
    fun _ ↦ ⟨0, by rintro _ ⟨_, rfl⟩; exact (Real.exp_pos _).le⟩
  have hpair : ∀ u v : ℝ,
      (⨅ X' : {X' : Fin n → ℝ // X' ∈ repTypicalSet L R r C n},
          Real.exp (scoreExp L r C ε n X X'.1 u)) -
        (⨅ X' : {X' : Fin n → ℝ // X' ∈ repTypicalSet L R r C n},
          Real.exp (scoreExp L r C ε n X X'.1 v)) ≤ (K : ℝ) * |u - v| := by
    intro u v
    have hle : (⨅ X' : {X' : Fin n → ℝ // X' ∈ repTypicalSet L R r C n},
          Real.exp (scoreExp L r C ε n X X'.1 u)) ≤
        (⨅ X' : {X' : Fin n → ℝ // X' ∈ repTypicalSet L R r C n},
          Real.exp (scoreExp L r C ε n X X'.1 v)) + (K : ℝ) * |u - v| := by
      have hstep : ∀ X' : {X' : Fin n → ℝ // X' ∈ repTypicalSet L R r C n},
          (⨅ Y' : {Y' : Fin n → ℝ // Y' ∈ repTypicalSet L R r C n},
            Real.exp (scoreExp L r C ε n X Y'.1 u)) - (K : ℝ) * |u - v| ≤
            Real.exp (scoreExp L r C ε n X X'.1 v) := by
        intro X'
        have hL_X' := exp_scoreExp_lipschitzWith hL hr hC hε X X'.1
        rw [lipschitzWith_iff_dist_le_mul] at hL_X'
        have hd := hL_X' u v
        rw [Real.dist_eq, Real.dist_eq] at hd
        have h1 : Real.exp (scoreExp L r C ε n X X'.1 u) ≤
            Real.exp (scoreExp L r C ε n X X'.1 v) + (K : ℝ) * |u - v| := by
          dsimp only [K]
          linarith [(abs_sub_le_iff.mp hd).1]
        have h2 : (⨅ Y' : {Y' : Fin n → ℝ // Y' ∈ repTypicalSet L R r C n},
            Real.exp (scoreExp L r C ε n X Y'.1 u)) ≤
            Real.exp (scoreExp L r C ε n X X'.1 u) := ciInf_le (hbdd u) X'
        linarith
      linarith [le_ciInf hstep]
    linarith
  change _ ≤ (K : ℝ) * |ω₁ - ω₂|
  exact abs_sub_le_iff.mpr ⟨hpair ω₁ ω₂, by rw [abs_sub_comm ω₁ ω₂]; exact hpair ω₂ ω₁⟩

/-- Outside `mechDomain R C r`, `unnormalizedDensity` vanishes identically. -/
theorem unnormalizedDensity_eq_zero_notMem {L R r C ε : ℝ} {n : ℕ} [NeZero n]
    (X : Fin n → ℝ) {ω : ℝ} (hω : ω ∉ mechDomain R C r) :
    unnormalizedDensity L R r C ε n X ω = 0 := by
  rw [unnormalizedDensity_def, Set.indicator_of_notMem hω]

/-- Nonnegativity of `unnormalizedDensity`. -/
lemma unnormalizedDensity_nonneg (L R r C ε : ℝ) (n : ℕ) [NeZero n] (X : Fin n → ℝ) (ω : ℝ) :
    0 ≤ unnormalizedDensity L R r C ε n X ω := by
  rw [unnormalizedDensity_def]
  exact Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) ω

/-- On `mechDomain R C r`, `unnormalizedDensity L R r C ε n X` is Lipschitz with constant
`Real.toNNReal (Real.exp ((ε / 2) * n) * (ε * L * n / (12 * C)))`. -/
theorem unnormalizedDensity_lipschitzOn {L R r C ε : ℝ} {n : ℕ} [NeZero n]
    (hL : 0 < L) (hR : 0 < R) (hr : 0 < r) (hC : 0 < C) (hε : 0 ≤ ε) (X : Fin n → ℝ) :
    LipschitzOnWith
      (Real.toNNReal (Real.exp ((ε / 2) * (n : ℝ)) * (ε * L * (n : ℝ) / (12 * C))))
      (unnormalizedDensity L R r C ε n X) (mechDomain R C r) := by
  have hLip := (lipschitzWith_exp_unnormalizedExponent hL hR hr hC hε X).lipschitzOnWith
    (s := mechDomain R C r)
  rw [lipschitzOnWith_iff_dist_le_mul] at hLip ⊢
  intro ω₁ hω₁ ω₂ hω₂
  rw [unnormalizedDensity_def, Set.indicator_of_mem hω₁,
    unnormalizedDensity_def, Set.indicator_of_mem hω₂]
  exact hLip ω₁ hω₁ ω₂ hω₂

private lemma measurable_unnormalizedDensity_apply {L R r C ε : ℝ} {n : ℕ} [NeZero n]
    (hL : 0 < L) (hR : 0 < R) (hr : 0 < r) (hC : 0 < C) (hε : 0 ≤ ε) (X : Fin n → ℝ) :
    Measurable (unnormalizedDensity L R r C ε n X) := by
  have hcont := (lipschitzWith_exp_unnormalizedExponent hL hR hr hC hε X).continuous
  have hfun : unnormalizedDensity L R r C ε n X =
      (mechDomain R C r).indicator (fun ω ↦ Real.exp (unnormalizedExponent L R r C ε n X ω)) := by
    ext ω; exact unnormalizedDensity_def L R r C ε n X ω
  rw [hfun]
  exact hcont.measurable.indicator (measurableSet_mechDomain R C r)

/-- `unnormalizedDensity` is integrable on `mechDomain R C r` with respect to Lebesgue measure. -/
lemma integrableOn_unnormalizedDensity {L R r C ε : ℝ} {n : ℕ} [NeZero n]
    (hL : 0 < L) (hR : 0 < R) (hr : 0 < r) (hC : 0 < C) (hε : 0 ≤ ε) (X : Fin n → ℝ) :
    IntegrableOn (unnormalizedDensity L R r C ε n X) (mechDomain R C r) volume := by
  have hcontOn : ContinuousOn (unnormalizedDensity L R r C ε n X) (mechDomain R C r) :=
    (unnormalizedDensity_lipschitzOn hL hR hr hC hε X).continuousOn
  rw [mechDomain_def] at hcontOn ⊢
  exact hcontOn.integrableOn_Icc

private lemma integrable_unnormalizedDensity_apply {L R r C ε : ℝ} {n : ℕ} [NeZero n]
    (hL : 0 < L) (hR : 0 < R) (hr : 0 < r) (hC : 0 < C) (hε : 0 ≤ ε) (X : Fin n → ℝ) :
    Integrable (unnormalizedDensity L R r C ε n X) volume := by
  have hfun : unnormalizedDensity L R r C ε n X =
      (mechDomain R C r).indicator (unnormalizedDensity L R r C ε n X) := by
    ext ω
    by_cases hω : ω ∈ mechDomain R C r
    · rw [Set.indicator_of_mem hω]
    · rw [Set.indicator_of_notMem hω, unnormalizedDensity_eq_zero_notMem X hω]
  rw [hfun]
  exact (integrable_indicator_iff (measurableSet_mechDomain R C r)).mpr
    (integrableOn_unnormalizedDensity hL hR hr hC hε X)

/-- Strict positivity and sharp upper bound for `extendedNormConst`:
`0 < extendedNormConst L R r C ε n X ≤ Real.exp ((ε / 2) * n) * restrictedNormConst ... 0`. -/
theorem extendedNormConst_pos_and_le {L R r C ε : ℝ} {n : ℕ} [NeZero n]
    (hL : 0 < L) (hR : 0 < R) (hr : 0 < r) (hC : 0 < C) (hε : 0 ≤ ε) (X : Fin n → ℝ) :
    0 < extendedNormConst L R r C ε n X ∧
      extendedNormConst L R r C ε n X ≤
        Real.exp ((ε / 2) * (n : ℝ)) * restrictedNormConst L R r C ε n (0 : Fin n → ℝ) := by
  have h0_mem : (0 : Fin n → ℝ) ∈ repTypicalSet L R r C n :=
    zero_mem_repTypicalSet hL hR hr hC n
  have _ : Nonempty {X' : Fin n → ℝ // X' ∈ repTypicalSet L R r C n} := ⟨⟨0, h0_mem⟩⟩
  have hbdd := scoreExp_bddBelow (L := L) (R := R) (r := r) (C := C) hε X
  let B : ℝ := R + 4 * C * r
  let cap : ℝ := L * r * (n : ℝ) / (2 * C)
  let c₀ : ℝ := Real.exp (-(ε / 4) * cap)
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hc₀_pos : 0 < c₀ := Real.exp_pos _
  have hlo : ∀ ω ∈ mechDomain R C r, c₀ ≤ unnormalizedDensity L R r C ε n X ω := by
    intro ω hω
    rw [unnormalizedDensity_def, Set.indicator_of_mem hω]
    refine Real.exp_le_exp.mpr ?_
    rw [unnormalizedExponent_def]
    exact le_ciInf fun X' ↦ scoreExp_ge_neg_cap hε X X'.1 ω
  have hint_const : IntegrableOn (fun _ : ℝ ↦ c₀) (mechDomain R C r) volume := by
    rw [mechDomain_def]; exact continuousOn_const.integrableOn_Icc
  have hmono_lo := setIntegral_mono_on hint_const
    (integrableOn_unnormalizedDensity hL hR hr hC hε X) (measurableSet_mechDomain R C r) hlo
  have hconst_eval : ∫ _ in mechDomain R C r, c₀ = (2 * B) * c₀ := by
    have hsub : R + 4 * C * r - (-R - 4 * C * r) = 2 * B := by dsimp only [B]; ring
    rw [setIntegral_const, mechDomain_def, measureReal_def, Real.volume_Icc, hsub,
      ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
  have hpos : 0 < extendedNormConst L R r C ε n X := by
    rw [extendedNormConst_def]
    linarith [mul_pos (by linarith : 0 < 2 * B) hc₀_pos]
  have hhi_pw : ∀ ω ∈ mechDomain R C r,
      unnormalizedDensity L R r C ε n X ω ≤
        Real.exp ((ε / 2) * (n : ℝ)) * restrictedScore L R r C ε n (0 : Fin n → ℝ) ω := by
    intro ω hω
    rw [unnormalizedDensity_def, Set.indicator_of_mem hω, restrictedScore_def,
      Set.indicator_of_mem hω, flattenedScore_def, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    rw [unnormalizedExponent_def]
    have hle0 := ciInf_le (hbdd ω) ⟨(0 : Fin n → ℝ), h0_mem⟩
    have hhd : hammingDist X (0 : Fin n → ℝ) ≤ n := by
      simpa [Fintype.card_fin] using
        (hammingDist_le_card_fintype : hammingDist X (0 : Fin n → ℝ) ≤ _)
    have hhdR : (hammingDist X (0 : Fin n → ℝ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hhd
    have hmul : (ε / 2) * (hammingDist X (0 : Fin n → ℝ) : ℝ) ≤ (ε / 2) * (n : ℝ) :=
      mul_le_mul_of_nonneg_left hhdR (by linarith)
    change (⨅ X' : {X' : Fin n → ℝ // X' ∈ repTypicalSet L R r C n},
        scoreExp L r C ε n X X'.1 ω) ≤ _
    refine hle0.trans ?_
    dsimp only [scoreExp]
    linarith
  have hmono_hi := setIntegral_mono_on (integrableOn_unnormalizedDensity hL hR hr hC hε X)
    ((integrableOn_restrictedScore L R r C ε n 0).const_mul (Real.exp ((ε / 2) * (n : ℝ))))
    (measurableSet_mechDomain R C r) hhi_pw
  have hZ_le : extendedNormConst L R r C ε n X ≤
      Real.exp ((ε / 2) * (n : ℝ)) * restrictedNormConst L R r C ε n (0 : Fin n → ℝ) := by
    rw [extendedNormConst_def, restrictedNormConst_def, ← integral_const_mul]
    exact hmono_hi
  exact ⟨hpos, hZ_le⟩

/-- For every `X : Fin n → ℝ` (with `L, R, r, C > 0` and `0 ≤ ε`),
`explicitExtendedMech L R r C ε n X` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_explicitExtendedMech {L R r C ε : ℝ} {n : ℕ} [NeZero n]
    (hL : 0 < L) (hR : 0 < R) (hr : 0 < r) (hC : 0 < C) (hε : 0 ≤ ε) (X : Fin n → ℝ) :
    IsProbabilityMeasure (explicitExtendedMech L R r C ε n X) := by
  refine ⟨?_⟩
  let Z : ℝ := extendedNormConst L R r C ε n X
  have hZ_pos : 0 < Z := (extendedNormConst_pos_and_le hL hR hr hC hε X).1
  have hlint : ∫⁻ ω, ENNReal.ofReal (unnormalizedDensity L R r C ε n X ω) ∂volume =
      ENNReal.ofReal Z := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_unnormalizedDensity_apply hL hR hr hC hε X)
      (ae_of_all volume fun ω ↦ unnormalizedDensity_nonneg L R r C ε n X ω)]
    congr 1
    have hfun : unnormalizedDensity L R r C ε n X =
        (mechDomain R C r).indicator (unnormalizedDensity L R r C ε n X) := by
      ext ω
      by_cases hω : ω ∈ mechDomain R C r
      · rw [Set.indicator_of_mem hω]
      · rw [Set.indicator_of_notMem hω, unnormalizedDensity_eq_zero_notMem X hω]
    calc
      ∫ ω, unnormalizedDensity L R r C ε n X ω =
          ∫ ω, (mechDomain R C r).indicator (unnormalizedDensity L R r C ε n X) ω := by
        rw [← hfun]
      _ = ∫ ω in mechDomain R C r, unnormalizedDensity L R r C ε n X ω :=
        integral_indicator (measurableSet_mechDomain R C r)
      _ = Z := (extendedNormConst_def L R r C ε n X).symm
  rw [explicitExtendedMech_def, smul_apply, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, smul_eq_mul, hlint]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hZ_pos).ne' ENNReal.ofReal_lt_top.ne

end WellPosed

/-! ### Global Privacy and Agreement of `explicitExtendedMech` (`prop_replica`) -/

section ExplicitExtendedProperties

private lemma unnormalizedDensity_le_exp_mul {L R r C ε : ℝ} {n : ℕ} [NeZero n]
    (hL : 0 < L) (hR : 0 < R) (hr : 0 < r) (hC : 0 < C) (hε : 0 ≤ ε)
    (X₁ X₂ : Fin n → ℝ) (ω : ℝ) :
    unnormalizedDensity L R r C ε n X₁ ω ≤
      Real.exp ((ε / 2) * (hammingDist X₁ X₂ : ℝ)) * unnormalizedDensity L R r C ε n X₂ ω := by
  by_cases hω : ω ∈ mechDomain R C r
  · have _ : Nonempty {X' : Fin n → ℝ // X' ∈ repTypicalSet L R r C n} :=
      ⟨⟨0, zero_mem_repTypicalSet hL hR hr hC n⟩⟩
    rw [unnormalizedDensity_def, Set.indicator_of_mem hω, unnormalizedDensity_def,
      Set.indicator_of_mem hω, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    rw [unnormalizedExponent_def, unnormalizedExponent_def]
    change (⨅ X' : {X' : Fin n → ℝ // X' ∈ repTypicalSet L R r C n},
        scoreExp L r C ε n X₁ X'.1 ω) ≤
      (ε / 2) * (hammingDist X₁ X₂ : ℝ) +
        ⨅ X' : {X' : Fin n → ℝ // X' ∈ repTypicalSet L R r C n},
          scoreExp L r C ε n X₂ X'.1 ω
    have hstep : ∀ X' : {X' : Fin n → ℝ // X' ∈ repTypicalSet L R r C n},
        (⨅ Y' : {Y' : Fin n → ℝ // Y' ∈ repTypicalSet L R r C n},
          scoreExp L r C ε n X₁ Y'.1 ω) - (ε / 2) * (hammingDist X₁ X₂ : ℝ) ≤
            scoreExp L r C ε n X₂ X'.1 ω := by
      intro X'
      have htri : (hammingDist X₁ X'.1 : ℝ) ≤
          (hammingDist X₁ X₂ : ℝ) + (hammingDist X₂ X'.1 : ℝ) := by
        exact_mod_cast hammingDist_triangle X₁ X₂ X'.1
      have h1 : scoreExp L r C ε n X₁ X'.1 ω ≤
          (ε / 2) * (hammingDist X₁ X₂ : ℝ) + scoreExp L r C ε n X₂ X'.1 ω := by
        dsimp only [scoreExp]
        have hm := mul_le_mul_of_nonneg_left htri (by linarith : 0 ≤ ε / 2)
        linarith
      have h2 : (⨅ Y' : {Y' : Fin n → ℝ // Y' ∈ repTypicalSet L R r C n},
          scoreExp L r C ε n X₁ Y'.1 ω) ≤ scoreExp L r C ε n X₁ X'.1 ω :=
        ciInf_le (scoreExp_bddBelow (L := L) (R := R) (r := r) (C := C) hε X₁ ω) X'
      linarith
    have hinf : (⨅ Y' : {Y' : Fin n → ℝ // Y' ∈ repTypicalSet L R r C n},
        scoreExp L r C ε n X₁ Y'.1 ω) - (ε / 2) * (hammingDist X₁ X₂ : ℝ) ≤
          ⨅ X' : {X' : Fin n → ℝ // X' ∈ repTypicalSet L R r C n},
            scoreExp L r C ε n X₂ X'.1 ω :=
      le_ciInf hstep
    linarith
  · simp [unnormalizedDensity_eq_zero_notMem, hω]

/-- Global `IsPureDPOn` bound for `explicitExtendedMech L R r C ε n` on all of `Fin n → ℝ` at
privacy level `ε`. -/
theorem explicitExtendedMech_isPureDPOn {L R r C ε : ℝ} {n : ℕ} [NeZero n]
    (hL : 0 < L) (hR : 0 < R) (hr : 0 < r) (hC : 0 < C) (hε : 0 ≤ ε) :
    InformationTheory.IsPureDPOn (fun X Y : Fin n → ℝ ↦ (hammingDist X Y : ℝ)) Set.univ
      (explicitExtendedMech L R r C ε n) ε := by
  let g : (Fin n → ℝ) → ℝ → ℝ := fun X ω ↦
    (extendedNormConst L R r C ε n X)⁻¹ * unnormalizedDensity L R r C ε n X ω
  have hZ_pos : ∀ X, 0 < extendedNormConst L R r C ε n X := fun X ↦
    (extendedNormConst_pos_and_le hL hR hr hC hε X).1
  have hmech_eq : ∀ X, explicitExtendedMech L R r C ε n X =
      volume.withDensity fun ω ↦ ENNReal.ofReal (g X ω) := by
    intro X
    rw [explicitExtendedMech_def, ← ENNReal.ofReal_inv_of_pos (hZ_pos X),
      ← withDensity_smul _ (measurable_unnormalizedDensity_apply hL hR hr hC hε X).ennreal_ofReal]
    refine withDensity_congr_ae (ae_of_all volume fun ω ↦ ?_)
    simp [g, ENNReal.ofReal_mul (inv_nonneg.mpr (hZ_pos X).le)]
  have hg_meas : ∀ X ∈ Set.univ, Measurable (g X) := fun X _ ↦
    measurable_const.mul (measurable_unnormalizedDensity_apply hL hR hr hC hε X)
  have hg_nn : ∀ X ∈ Set.univ, ∀ ω, 0 ≤ g X ω := fun X _ ω ↦
    mul_nonneg (inv_nonneg.mpr (hZ_pos X).le) (unnormalizedDensity_nonneg L R r C ε n X ω)
  have hg_fin : ∀ X ∈ Set.univ,
      IsFiniteMeasure (volume.withDensity fun ω ↦ ENNReal.ofReal (g X ω)) := by
    intro X _
    rw [← hmech_eq X]
    have _ := isProbabilityMeasure_explicitExtendedMech hL hR hr hC hε X
    infer_instance
  have hd_symm : ∀ X X' : Fin n → ℝ, (hammingDist X X' : ℝ) = (hammingDist X' X : ℝ) :=
    fun X X' ↦ by rw [hammingDist_comm]
  have hDP_dens : InformationTheory.IsPureDPOn
      (fun X Y : Fin n → ℝ ↦ (hammingDist X Y : ℝ)) Set.univ
      (fun X ↦ volume.withDensity fun ω ↦ ENNReal.ofReal (g X ω)) ε := by
    refine (InformationTheory.isPureDPOn_withDensity_iff hd_symm hg_meas hg_nn hg_fin ε).mpr ?_
    intro X₁ _ X₂ _
    have hZ21 : extendedNormConst L R r C ε n X₂ ≤
        Real.exp ((ε / 2) * (hammingDist X₁ X₂ : ℝ)) * extendedNormConst L R r C ε n X₁ := by
      have hcomm : hammingDist X₂ X₁ = hammingDist X₁ X₂ := hammingDist_comm X₂ X₁
      have hpw : ∀ ω ∈ mechDomain R C r, unnormalizedDensity L R r C ε n X₂ ω ≤
          Real.exp ((ε / 2) * (hammingDist X₁ X₂ : ℝ)) *
            unnormalizedDensity L R r C ε n X₁ ω := fun ω _ ↦ by
        rw [← hcomm]
        exact unnormalizedDensity_le_exp_mul hL hR hr hC hε X₂ X₁ ω
      rw [extendedNormConst_def, extendedNormConst_def, ← integral_const_mul]
      exact setIntegral_mono_on (integrableOn_unnormalizedDensity hL hR hr hC hε X₂)
        ((integrableOn_unnormalizedDensity hL hR hr hC hε X₁).const_mul _)
        (measurableSet_mechDomain R C r) hpw
    have hinv_le : (extendedNormConst L R r C ε n X₁)⁻¹ ≤
        Real.exp ((ε / 2) * (hammingDist X₁ X₂ : ℝ)) *
          (extendedNormConst L R r C ε n X₂)⁻¹ := by
      have h1 := hZ_pos X₁
      have h2 := hZ_pos X₂
      rw [inv_le_iff_one_le_mul₀ h1]
      calc
        1 = extendedNormConst L R r C ε n X₂ * (extendedNormConst L R r C ε n X₂)⁻¹ :=
          (mul_inv_cancel₀ h2.ne').symm
        _ ≤ (Real.exp ((ε / 2) * (hammingDist X₁ X₂ : ℝ)) *
            extendedNormConst L R r C ε n X₁) * (extendedNormConst L R r C ε n X₂)⁻¹ :=
          mul_le_mul_of_nonneg_right hZ21 (inv_nonneg.mpr h2.le)
        _ = (Real.exp ((ε / 2) * (hammingDist X₁ X₂ : ℝ)) *
            (extendedNormConst L R r C ε n X₂)⁻¹) * extendedNormConst L R r C ε n X₁ := by ring
    refine ae_of_all volume fun ω ↦ ?_
    have hdens := unnormalizedDensity_le_exp_mul hL hR hr hC hε X₁ X₂ ω
    have hprod := mul_le_mul hinv_le hdens (unnormalizedDensity_nonneg L R r C ε n X₁ ω)
      (mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr (hZ_pos X₂).le))
    have hexp_eq : Real.exp ((ε / 2) * (hammingDist X₁ X₂ : ℝ)) *
        Real.exp ((ε / 2) * (hammingDist X₁ X₂ : ℝ)) =
        Real.exp (ε * (hammingDist X₁ X₂ : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      g X₁ ω = (extendedNormConst L R r C ε n X₁)⁻¹ * unnormalizedDensity L R r C ε n X₁ ω := rfl
      _ ≤ (Real.exp ((ε / 2) * (hammingDist X₁ X₂ : ℝ)) * (extendedNormConst L R r C ε n X₂)⁻¹) *
          (Real.exp ((ε / 2) * (hammingDist X₁ X₂ : ℝ)) * unnormalizedDensity L R r C ε n X₂ ω) :=
        hprod
      _ = Real.exp (ε * (hammingDist X₁ X₂ : ℝ)) * g X₂ ω := by
        dsimp only [g]; rw [← hexp_eq]; ring
  rw [InformationTheory.isPureDPOn_iff] at hDP_dens ⊢
  intro X₁ h1 X₂ h2
  rw [hmech_eq X₁, hmech_eq X₂]
  exact hDP_dens X₁ h1 X₂ h2

/-- Global pure `ε`-differential privacy of `explicitExtendedMech L R r C ε n`. -/
theorem explicitExtendedMech_isDifferentiallyPrivate {L R r C ε : ℝ} {n : ℕ} [NeZero n]
    (hL : 0 < L) (hR : 0 < R) (hr : 0 < r) (hC : 0 < C) (hε : 0 ≤ ε) :
    InformationTheory.IsDifferentiallyPrivate (explicitExtendedMech L R r C ε n) ε 0 := by
  have _ : ∀ X, IsProbabilityMeasure (explicitExtendedMech L R r C ε n X) := fun X ↦
    isProbabilityMeasure_explicitExtendedMech hL hR hr hC hε X
  exact (InformationTheory.isPureDPOn_univ_hamming_iff hε).mp
    (explicitExtendedMech_isPureDPOn hL hR hr hC hε)

/-- Pointwise equality of `unnormalizedDensity` and `restrictedScore` for every
`X ∈ repTypicalSet L R r C n`. -/
lemma unnormalizedDensity_eq_restrictedScore {L R r C ε : ℝ} {n : ℕ} [NeZero n]
    (hL : 0 < L) (hr : 0 < r) (hLr : L * r ≤ 1 / 2) (hC : 1 / 2 < C) (hε : 0 ≤ ε)
    {X : Fin n → ℝ} (hX : X ∈ repTypicalSet L R r C n) (ω : ℝ) :
    unnormalizedDensity L R r C ε n X ω = restrictedScore L R r C ε n X ω := by
  by_cases hω : ω ∈ mechDomain R C r
  · rw [unnormalizedDensity_def, Set.indicator_of_mem hω, restrictedScore_def,
      Set.indicator_of_mem hω, flattenedScore_def]
    congr 1
    rw [unnormalizedExponent_def]
    change (⨅ X' : {X' : Fin n → ℝ // X' ∈ repTypicalSet L R r C n},
        scoreExp L r C ε n X X'.1 ω) = _
    have _ : Nonempty {X' : Fin n → ℝ // X' ∈ repTypicalSet L R r C n} := ⟨⟨X, hX⟩⟩
    have hbdd := scoreExp_bddBelow (L := L) (R := R) (r := r) (C := C) hε X ω
    refine le_antisymm ?_ ?_
    · have hle := ciInf_le hbdd ⟨X, hX⟩
      simpa [scoreExp, hammingDist_self] using hle
    · refine le_ciInf fun X' ↦ ?_
      let slope : ℝ := L * (n : ℝ) / (3 * C)
      let cap : ℝ := L * r * (n : ℝ) / (2 * C)
      have hC_pos : 0 < C := by linarith
      have hslope_nn : 0 ≤ slope := by positivity
      have hcap_nn : 0 ≤ cap := by dsimp only [cap]; positivity
      have htri : min (slope * |leftMedian X'.1 - ω|) cap ≤
          min (slope * |leftMedian X - leftMedian X'.1|) cap +
            min (slope * |leftMedian X - ω|) cap := by
        have hsum : (leftMedian X'.1 - leftMedian X) + (leftMedian X - ω) =
            leftMedian X'.1 - ω := by ring
        have ht := InformationTheory.min_abs_triangle hslope_nn hcap_nn
          (leftMedian X'.1 - leftMedian X) (leftMedian X - ω)
        rwa [hsum, abs_sub_comm (leftMedian X'.1) (leftMedian X)] at ht
      have hclip := clipped_median_diff_le_hammingDist hL hLr hC hX X'.2
      have hsub_min : min (slope * |leftMedian X'.1 - ω|) cap -
          min (slope * |leftMedian X - ω|) cap ≤ (hammingDist X X'.1 : ℝ) := by
        linarith
      have h1 : (ε / 4) * (min (slope * |leftMedian X'.1 - ω|) cap -
          min (slope * |leftMedian X - ω|) cap) ≤ (ε / 4) * (hammingDist X X'.1 : ℝ) :=
        mul_le_mul_of_nonneg_left hsub_min (by linarith)
      have h2 : (ε / 4) * (hammingDist X X'.1 : ℝ) ≤ (ε / 2) * (hammingDist X X'.1 : ℝ) := by
        have hd_nn : (0 : ℝ) ≤ (hammingDist X X'.1 : ℝ) := Nat.cast_nonneg _
        nlinarith
      dsimp only [scoreExp, slope, cap]
      linarith
  · rw [unnormalizedDensity_eq_zero_notMem X hω, restrictedScore_def, Set.indicator_of_notMem hω]

/-- On `repTypicalSet L R r C n`, `explicitExtendedMech` agrees identically with
`restrictedMech`. -/
theorem explicitExtendedMech_eq_restrictedMech {L R r C ε : ℝ} {n : ℕ} [NeZero n]
    (hL : 0 < L) (hr : 0 < r) (hLr : L * r ≤ 1 / 2) (hC : 1 / 2 < C) (hε : 0 ≤ ε)
    {X : Fin n → ℝ} (hX : X ∈ repTypicalSet L R r C n) :
    explicitExtendedMech L R r C ε n X = restrictedMech L R r C ε n X := by
  have hdens : (fun ω ↦ unnormalizedDensity L R r C ε n X ω) =
      fun ω ↦ restrictedScore L R r C ε n X ω := by
    ext ω; exact unnormalizedDensity_eq_restrictedScore hL hr hLr hC hε hX ω
  have hZ : extendedNormConst L R r C ε n X = restrictedNormConst L R r C ε n X := by
    rw [extendedNormConst_def, restrictedNormConst_def, hdens]
  rw [explicitExtendedMech_def, restrictedMech_def, hZ]
  simp_rw [hdens]

end ExplicitExtendedProperties

end Papers.arxiv_2011_06202
