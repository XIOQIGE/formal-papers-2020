module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandeep Silwal, "A Concentration Inequality
   for the Facility Location Problem", arXiv:2012.04488 (v2), https://arxiv.org/abs/2012.04488.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_04488.Expectation
public import Papers.arxiv_2012_04488.WeakConcentration

import Mathlib.Probability.HasLaw
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Moments.Azuma

/-!
# Insertion Bounds, Variance Estimate, and Martingale MGF Induction (`\label{eq:var}`)

This module provides the geometric insertion estimates (`\label{eq:ref1}`), variance proxy sum
bound (`\label{eq:var}`), and inductive Doob-martingale exponential-moment bounds underlying
Theorem 3.3 (`\label{thm:strong}`, lines 335–369) and the general-domain / general-distribution
remarks (lines 263–265 and 351–359) of Sandeep Silwal, *A Concentration Inequality for the
Facility Location Problem* (`arXiv:2012.04488v2`):

1. **One-Point Insertion and Single-Coordinate Replacement Bounds (`\label{eq:ref1}`)**:
   - General-domain (`{d : ℕ}`, `D : Set (EuclideanSpace ℝ (Fin d))`):
     `indexedFacilityLocationCostIn_le_insert`, `indexedFacilityLocationCostIn_insert_le`,
     `facilityLocationSetCostIn_insert_le`, `facilityLocationCostIn_cons_le`,
     `facilityLocationCostIn_sub_update_le`, `pointRadius_cons_succ_le`.
   - Unit-square specializations (`indexedFacilityLocationCost_le_insert`,
     `indexedFacilityLocationCost_insert_le`, `facilityLocationSetCost_insert_le`,
     `facilityLocationCost_cons_le`, `facilityLocationCost_sub_update_le`).
2. **Variance Proxy Bound (`\label{eq:var}`) and Prefix-Oscillation Martingale MGF**:
   - `rpow_neg_two_thirds_le_three_mul_sub`,
     `sum_rpow_neg_two_thirds_le`: $\sum_{i=0}^{n-1} (i + 1)^{-2/3} \le 3 n^{1/3}$.
   - `integral_exp_mul_sub_integral_le_of_prefix_osc` and
     `integral_exp_mul_sub_integral_le_of_prefix_osc_iid`: general Doob-martingale exponential
     moment bounds for measurable functions bounded on `D^m` under prefix conditional-expectation
     oscillations `φ s` (without requiring `MeasurableSet D`).
3. **General-Domain Independent & I.I.D. Martingale Concentration (lines 263–265, 351–359)**:
   - Arbitrary independent (`μ`) and i.i.d. (`ν`) bounds on `D`:
     `integral_exp_mul_facilityLocationCostIn_sub_expectation_le_indep`,
     `strong_concentration_general_domain_indep_upper_tail`, `_lower_tail`,
     `strong_concentration_general_domain_indep`, and their `iid` counterparts.
   - Unit-square i.i.d. specializations (`integral_exp_mul_sub_integral_le_of_pointRadius_diff_iid`,
     `integral_exp_mul_facilityLocationCost_sub_expectation_le_iid`,
     `strong_concentration_general_iid_upper_tail`, `strong_concentration_general_iid_lower_tail`,
     `strong_concentration_general_iid`).

## Main declarations

* `Papers.«arxiv-2012.04488».indexedFacilityLocationCostIn_le_insert`,
  `Papers.«arxiv-2012.04488».indexedFacilityLocationCostIn_insert_le`,
  `Papers.«arxiv-2012.04488».facilityLocationSetCostIn_insert_le`,
  `Papers.«arxiv-2012.04488».facilityLocationCostIn_cons_le`,
  `Papers.«arxiv-2012.04488».facilityLocationCostIn_sub_update_le`,
  `Papers.«arxiv-2012.04488».pointRadius_cons_succ_le`
* `Papers.«arxiv-2012.04488».indexedFacilityLocationCost_le_insert`,
  `Papers.«arxiv-2012.04488».indexedFacilityLocationCost_insert_le`,
  `Papers.«arxiv-2012.04488».facilityLocationSetCost_insert_le`,
  `Papers.«arxiv-2012.04488».facilityLocationCost_cons_le`,
  `Papers.«arxiv-2012.04488».facilityLocationCost_sub_update_le`
* `Papers.«arxiv-2012.04488».rpow_neg_two_thirds_le_three_mul_sub`,
  `Papers.«arxiv-2012.04488».sum_rpow_neg_two_thirds_le`
* `Papers.«arxiv-2012.04488».integral_exp_mul_sub_integral_le_of_prefix_osc`,
  `Papers.«arxiv-2012.04488».integral_exp_mul_sub_integral_le_of_prefix_osc_iid`
* `Papers.«arxiv-2012.04488».integral_exp_mul_facilityLocationCostIn_sub_expectation_le_indep`,
  `Papers.«arxiv-2012.04488».strong_concentration_general_domain_indep_upper_tail`,
  `Papers.«arxiv-2012.04488».strong_concentration_general_domain_indep_lower_tail`,
  `Papers.«arxiv-2012.04488».strong_concentration_general_domain_indep`
* `Papers.«arxiv-2012.04488».integral_exp_mul_facilityLocationCostIn_sub_expectation_le_iid`,
  `Papers.«arxiv-2012.04488».strong_concentration_general_domain_iid_upper_tail`,
  `Papers.«arxiv-2012.04488».strong_concentration_general_domain_iid_lower_tail`,
  `Papers.«arxiv-2012.04488».strong_concentration_general_domain_iid`
* `Papers.«arxiv-2012.04488».integral_exp_mul_sub_integral_le_of_pointRadius_diff_iid`,
  `Papers.«arxiv-2012.04488».integral_exp_mul_facilityLocationCost_sub_expectation_le_iid`,
  `Papers.«arxiv-2012.04488».strong_concentration_general_iid_upper_tail`,
  `Papers.«arxiv-2012.04488».strong_concentration_general_iid_lower_tail`,
  `Papers.«arxiv-2012.04488».strong_concentration_general_iid`

## Source correspondence

* `main.tex` (`arXiv:2012.04488v2`):
  - `\label{eq:ref1}`, `\label{eq:var}`, and `\label{thm:strong}` (Theorem 3.3, lines 335–369):
    insertion and replacement bounds, variance proxy estimate `sum_rpow_neg_two_thirds_le`,
    and Doob-martingale exponential-moment induction.
  - General-domain and general-distribution remarks (lines 263–265 and 351–359):
    `integral_exp_mul_sub_integral_le_of_prefix_osc`,
    `strong_concentration_general_domain_indep`, `strong_concentration_general_domain_iid`.

## Formalization Notes

See `Papers/arxiv-2012.04488/README.md` and `Papers/arxiv-2012.04488/PrefactorCounterexamples.lean`
(Theorem 3.3 omits the front factor `2` in `exp(-t^2 / sum f(i))` for small `t > 0`; it holds with
prefactor `2` for all `t ≥ 0` and with prefactor `1` in the large-deviation regime).
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2012_04488

private lemma norm_sub_triangle {d : ℕ} (x y z : EuclideanSpace ℝ (Fin d)) :
    ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
  simpa [sub_add_sub_cancel] using norm_add_le (x - y) (y - z)

/-! ### 1. One-Point Insertion and Single-Coordinate Replacement Bounds (`\label{eq:ref1}`) -/

section InsertionBounds

variable {ι : Type*}

private lemma exists_near_optimal_facilitySetIn {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : D.Nonempty) (I : Finset ι) (X : ι → EuclideanSpace ℝ (Fin d)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : Finset (EuclideanSpace ℝ (Fin d)), IsAdmissibleFacilitySetIn D F ∧
      indexedFacilityCost I X F < indexedFacilityLocationCostIn D I X + δ := by
  obtain ⟨p₀, hp₀⟩ := hD
  have hne : (indexedFacilityCost I X '' {F | IsAdmissibleFacilitySetIn D F}).Nonempty :=
    ⟨indexedFacilityCost I X {p₀}, {p₀}, isAdmissibleFacilitySetIn_singleton hp₀, rfl⟩
  have hbdd : BddBelow (indexedFacilityCost I X '' {F | IsAdmissibleFacilitySetIn D F}) :=
    ⟨1, by rintro _ ⟨F, hF, rfl⟩
           exact one_le_indexedFacilityCost I X (isAdmissibleFacilitySetIn_iff.mp hF).1⟩
  have hlt : indexedFacilityLocationCostIn D I X < indexedFacilityLocationCostIn D I X + δ :=
    lt_add_of_pos_right _ hδ
  rw [indexedFacilityLocationCostIn_def] at hlt
  obtain ⟨_, ⟨F, hF, rfl⟩, hnear⟩ := (csInf_lt_iff hbdd hne).mp hlt
  rw [← indexedFacilityLocationCostIn_def] at hnear
  exact ⟨F, hF, hnear⟩

private lemma exists_facility_dist_le_three_mul_indexed_of_near_optimal {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {I : Finset ι}
    {X : ι → EuclideanSpace ℝ (Fin d)} (hX : ∀ j ∈ I, X j ∈ D)
    {F_I : Finset (EuclideanSpace ℝ (Fin d))} (hFI_adm : IsAdmissibleFacilitySetIn D F_I)
    {δ : ℝ} (hFI_near : indexedFacilityCost I X F_I < indexedFacilityLocationCostIn D I X + δ)
    {k : ι} (hk : k ∈ I) (hδ_lt : δ < 2 * indexedPointRadius I X (X k)) :
    ∃ f ∈ F_I, ‖X k - f‖ ≤ 3 * indexedPointRadius I X (X k) := by
  classical
  obtain ⟨hFI_ne, _⟩ := isAdmissibleFacilitySetIn_iff.mp hFI_adm
  set r := indexedPointRadius I X (X k)
  have hr_pos : 0 < r := indexedPointRadius_pos X hk
  by_contra hfar; push Not at hfar
  let F' := insert (X k) F_I
  have hF'_adm : IsAdmissibleFacilitySetIn D F' := hFI_adm.insert (hX k hk)
  have hXk_notMem : X k ∉ F_I := fun hmem ↦ by
    have h0 : ‖X k - X k‖ ≤ 0 := by simp
    linarith [hfar (X k) hmem]
  have hcard : (F'.card : ℝ) = (F_I.card : ℝ) + 1 := by
    rw [Finset.card_insert_of_notMem hXk_notMem, Nat.cast_add, Nat.cast_one]
  set B := indexedBall I X (X k) r
  have hkB : k ∈ B := mem_indexedBall_self X hk hr_pos.le
  have hB_sub : B ⊆ I := fun _ hj ↦ (mem_indexedBall_iff.mp hj).1
  have hk_lt : Metric.infDist (X k) (↑F' : Set (EuclideanSpace ℝ (Fin d))) + 3 * r <
      Metric.infDist (X k) (↑F_I : Set (EuclideanSpace ℝ (Fin d))) := by
    have h0 : Metric.infDist (X k) (↑F' : Set (EuclideanSpace ℝ (Fin d))) = 0 :=
      le_antisymm ((infDist_le_norm_sub_of_mem (Finset.mem_insert_self (X k) F_I)
        (X k)).trans (by simp)) Metric.infDist_nonneg
    obtain ⟨fk, hfkF, _⟩ := exists_mem_norm_sub_eq_infDist hFI_ne (X k)
    linarith [hfar fk hfkF]
  have herase_le :
      ∑ j ∈ B.erase k, Metric.infDist (X j) (↑F' : Set (EuclideanSpace ℝ (Fin d))) +
        ((B.erase k).card : ℝ) * r ≤
        ∑ j ∈ B.erase k, Metric.infDist (X j) (↑F_I : Set (EuclideanSpace ℝ (Fin d))) := by
    have hterm : ∀ j ∈ B.erase k,
        Metric.infDist (X j) (↑F' : Set (EuclideanSpace ℝ (Fin d))) + r ≤
          Metric.infDist (X j) (↑F_I : Set (EuclideanSpace ℝ (Fin d))) := fun j hj ↦ by
      have hdist_kj : ‖X k - X j‖ ≤ r := (mem_indexedBall_iff.mp (Finset.mem_of_mem_erase hj)).2
      have hF'_le : Metric.infDist (X j) (↑F' : Set (EuclideanSpace ℝ (Fin d))) ≤ r := by
        refine (infDist_le_norm_sub_of_mem (Finset.mem_insert_self (X k) F_I) (X j)).trans ?_
        rwa [norm_sub_rev]
      obtain ⟨fj, hfjF, _⟩ := exists_mem_norm_sub_eq_infDist hFI_ne (X j)
      have htri := norm_sub_triangle (X k) (X j) fj
      linarith [hfar fj hfjF]
    have hsum := Finset.sum_le_sum hterm
    rwa [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
  have hcard_erase : ((B.erase k).card : ℝ) + 1 = (B.card : ℝ) := by
    exact_mod_cast Finset.card_erase_add_one hkB
  have hsum_B : ∑ j ∈ B, Metric.infDist (X j) (↑F' : Set (EuclideanSpace ℝ (Fin d))) +
      (B.card : ℝ) * r + 2 * r <
      ∑ j ∈ B, Metric.infDist (X j) (↑F_I : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [← Finset.add_sum_erase B _ hkB,
      ← Finset.add_sum_erase B (fun j ↦ Metric.infDist (X j) (↑F_I : Set _)) hkB]
    have hmul : (B.card : ℝ) * r + 2 * r = 3 * r + ((B.erase k).card : ℝ) * r := by
      rw [← hcard_erase]; ring
    linarith
  have hsum_rest :
      ∑ j ∈ I \ B, Metric.infDist (X j) (↑F' : Set (EuclideanSpace ℝ (Fin d))) ≤
        ∑ j ∈ I \ B, Metric.infDist (X j) (↑F_I : Set (EuclideanSpace ℝ (Fin d))) :=
    Finset.sum_le_sum fun j _ ↦
      infDist_le_infDist_of_subset hFI_ne (Finset.subset_insert (X k) F_I) (X j)
  have hBr_ge_one : 1 ≤ (B.card : ℝ) * r := by
    have hpos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨k, hkB⟩
    exact (div_le_iff₀' hpos).mp (inv_card_indexedBall_le_indexedPointRadius X hk)
  have hcost_lt : indexedFacilityCost I X F' + 2 * r < indexedFacilityCost I X F_I := by
    rw [indexedFacilityCost_def, indexedFacilityCost_def,
      ← Finset.sum_sdiff hB_sub, ← Finset.sum_sdiff hB_sub, hcard]
    linarith
  linarith [indexedFacilityLocationCostIn_le_of_isAdmissible D I X hF'_adm]

/-- Monotonicity of `indexedFacilityLocationCostIn` over a nonempty domain `D` when inserting an
index `i` into `I`. -/
theorem indexedFacilityLocationCostIn_le_insert {d : ℕ} [DecidableEq ι]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : D.Nonempty) (I : Finset ι)
    (i : ι) (X : ι → EuclideanSpace ℝ (Fin d)) :
    indexedFacilityLocationCostIn D I X ≤ indexedFacilityLocationCostIn D (insert i I) X :=
  indexedFacilityLocationCostIn_mono hD (Finset.subset_insert i I) X

/-- Monotonicity of `indexedFacilityLocationCost` when inserting a new index `i` into `I`. -/
theorem indexedFacilityLocationCost_le_insert [DecidableEq ι] (I : Finset ι)
    (i : ι) (X : ι → EuclideanSpace ℝ (Fin 2)) :
    indexedFacilityLocationCost I X ≤ indexedFacilityLocationCost (insert i I) X := by
  rw [indexedFacilityLocationCost_eq_in, indexedFacilityLocationCost_eq_in]
  exact indexedFacilityLocationCostIn_le_insert unitSquare_nonempty I i X

/-- One-point insertion bound (`\label{eq:ref1}`) for `indexedFacilityLocationCostIn` over an
arbitrary domain `D ⊆ ℝ^d`: for any index set `I`, index `i`, and point configuration `X` with
`∀ j ∈ insert i I, X j ∈ D`,
$C(I \cup \{i\}) \le C(I) + 19 r_{X_i}^{I \cup \{i\}}$. -/
theorem indexedFacilityLocationCostIn_insert_le {d : ℕ} [DecidableEq ι]
    {D : Set (EuclideanSpace ℝ (Fin d))} (I : Finset ι) (i : ι)
    {X : ι → EuclideanSpace ℝ (Fin d)} (hX : ∀ j ∈ insert i I, X j ∈ D) :
    indexedFacilityLocationCostIn D (insert i I) X ≤
      indexedFacilityLocationCostIn D I X +
        19 * indexedPointRadius (insert i I) X (X i) := by
  classical
  set J := insert i I
  have hiJ : i ∈ J := Finset.mem_insert_self i I
  set rp := indexedPointRadius J X (X i)
  have hrp_pos : 0 < rp := indexedPointRadius_pos X hiJ
  have hD : D.Nonempty := ⟨X i, hX i hiJ⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  by_cases hhit : ∃ q ∈ I, ‖X i - X q‖ ≤ rp
  · obtain ⟨q, hqI, hdist_iq⟩ := hhit
    have hqJ : q ∈ J := Finset.mem_insert_of_mem hqI
    let mI : ℝ := I.inf' ⟨q, hqI⟩ (fun k ↦ indexedPointRadius I X (X k))
    have hmI_pos : 0 < mI := (Finset.lt_inf'_iff _).mpr fun k hk ↦ indexedPointRadius_pos X hk
    let δ : ℝ := min ε mI
    have hδ_lt : δ < 2 * indexedPointRadius I X (X q) := by
      have hq_le : mI ≤ indexedPointRadius I X (X q) := Finset.inf'_le _ hqI
      linarith [min_le_right ε mI, indexedPointRadius_pos X hqI]
    obtain ⟨F_I, hFI_adm, hFI_near⟩ :=
      exists_near_optimal_facilitySetIn hD I X (lt_min hε hmI_pos)
    have hrqJ_le : indexedPointRadius J X (X q) ≤ 3 * rp :=
      indexedPointRadius_le_three_mul X hiJ (mem_indexedBall_iff.mpr ⟨hqJ, hdist_iq⟩)
    have hrqI_le : indexedPointRadius I X (X q) ≤ 2 * indexedPointRadius J X (X q) := by
      set rqJ := indexedPointRadius J X (X q)
      have hrqJ_nn : 0 ≤ rqJ := indexedPointRadius_nonneg J X (X q)
      refine indexedPointRadius_le_of_one_le_indexedRadiusSum X hqI (by positivity) ?_
      by_cases hiI : i ∈ I
      · have hJI : J = I := Finset.insert_eq_of_mem hiI
        rw [← hJI, ← indexedRadiusSum_indexedPointRadius X hqJ]
        exact indexedRadiusSum_mono_radius J X (X q) (by linarith)
      · have hJ_sum : indexedRadiusSum J X (X q) rqJ =
            max (rqJ - ‖X q - X i‖) 0 + indexedRadiusSum I X (X q) rqJ := by
          rw [indexedRadiusSum_eq_sum_max, indexedRadiusSum_eq_sum_max, Finset.sum_insert hiI]
        rw [indexedRadiusSum_eq_sum_max, ← Finset.add_sum_erase I _ hqI]
        have hJ_split : indexedRadiusSum I X (X q) rqJ =
            max (rqJ - ‖X q - X q‖) 0 + ∑ j ∈ I.erase q, max (rqJ - ‖X q - X j‖) 0 := by
          rw [indexedRadiusSum_eq_sum_max, ← Finset.add_sum_erase I _ hqI]
        have hself2 : max (2 * rqJ - ‖X q - X q‖) 0 = 2 * rqJ := by
          simp [show (0 : ℝ) ≤ 2 * rqJ by positivity]
        have hself1 : max (rqJ - ‖X q - X q‖) 0 = rqJ := by simp [hrqJ_nn]
        have hmax_i : max (rqJ - ‖X q - X i‖) 0 ≤ rqJ :=
          max_le (sub_le_self rqJ (norm_nonneg _)) hrqJ_nn
        have herase_le : ∑ j ∈ I.erase q, max (rqJ - ‖X q - X j‖) 0 ≤
            ∑ j ∈ I.erase q, max (2 * rqJ - ‖X q - X j‖) 0 :=
          Finset.sum_le_sum fun j _ ↦ max_le_max_right 0 (by linarith)
        have h1 : indexedRadiusSum J X (X q) rqJ = 1 := indexedRadiusSum_indexedPointRadius X hqJ
        linarith
    obtain ⟨f, hfFI, hdf⟩ := exists_facility_dist_le_three_mul_indexed_of_near_optimal
      (fun j hj ↦ hX j (Finset.mem_insert_of_mem hj)) hFI_adm hFI_near hqI hδ_lt
    have hXi_dist : Metric.infDist (X i) (↑F_I : Set (EuclideanSpace ℝ (Fin d))) ≤ 19 * rp := by
      refine (infDist_le_norm_sub_of_mem hfFI (X i)).trans ?_
      linarith [norm_sub_triangle (X i) (X q) f]
    have hcost_le : indexedFacilityCost J X F_I ≤
        indexedFacilityCost I X F_I + Metric.infDist (X i) (↑F_I : Set _) := by
      rw [indexedFacilityCost_def, indexedFacilityCost_def]
      by_cases hiI : i ∈ I
      · rw [show J = I from Finset.insert_eq_of_mem hiI]
        linarith [Metric.infDist_nonneg (x := X i) (s := (↑F_I : Set _))]
      · rw [Finset.sum_insert hiI]; linarith
    have hle := (indexedFacilityLocationCostIn_le_of_isAdmissible D J X hFI_adm).trans hcost_le
    linarith [min_le_left ε mI]
  · push Not at hhit
    have hi_not_I : i ∉ I := fun hiI ↦ by
      have h0 : ‖X i - X i‖ ≤ 0 := by simp
      linarith [hhit i hiI]
    have hrp_eq_one : rp = 1 := by
      have h1 : indexedRadiusSum J X (X i) rp = 1 := indexedRadiusSum_indexedPointRadius X hiJ
      rw [indexedRadiusSum_eq_sum_max, Finset.sum_insert hi_not_I] at h1
      have hrest_zero : ∑ j ∈ I, max (rp - ‖X i - X j‖) 0 = 0 :=
        Finset.sum_eq_zero fun j hjI ↦ max_eq_right (by linarith [hhit j hjI])
      have hself : max (rp - ‖X i - X i‖) 0 = rp := by simp [hrp_pos.le]
      linarith
    obtain ⟨F_I, hFI_adm, hFI_near⟩ := exists_near_optimal_facilitySetIn hD I X hε
    obtain ⟨hFI_ne, _⟩ := isAdmissibleFacilitySetIn_iff.mp hFI_adm
    let F' := insert (X i) F_I
    have hF'_adm : IsAdmissibleFacilitySetIn D F' := hFI_adm.insert (hX i hiJ)
    have hF'_card : (F'.card : ℝ) ≤ (F_I.card : ℝ) + 1 := by
      exact_mod_cast Finset.card_insert_le (X i) F_I
    have hXi_zero : Metric.infDist (X i) (↑F' : Set (EuclideanSpace ℝ (Fin d))) = 0 :=
      le_antisymm ((infDist_le_norm_sub_of_mem (Finset.mem_insert_self (X i) F_I)
        (X i)).trans (by simp)) Metric.infDist_nonneg
    have hrest_le :
        ∑ j ∈ I, Metric.infDist (X j) (↑F' : Set (EuclideanSpace ℝ (Fin d))) ≤
          ∑ j ∈ I, Metric.infDist (X j) (↑F_I : Set (EuclideanSpace ℝ (Fin d))) :=
      Finset.sum_le_sum fun j _ ↦
        infDist_le_infDist_of_subset hFI_ne (Finset.subset_insert (X i) F_I) (X j)
    calc indexedFacilityLocationCostIn D J X
        ≤ indexedFacilityCost J X F' :=
          indexedFacilityLocationCostIn_le_of_isAdmissible D J X hF'_adm
      _ = (F'.card : ℝ) + Metric.infDist (X i) (↑F' : Set _) +
            ∑ j ∈ I, Metric.infDist (X j) (↑F' : Set _) := by
          rw [indexedFacilityCost_def, Finset.sum_insert hi_not_I, add_assoc]
      _ ≤ indexedFacilityCost I X F_I + 1 := by rw [indexedFacilityCost_def, hXi_zero]; linarith
      _ ≤ indexedFacilityLocationCostIn D I X + 19 * rp + ε := by rw [hrp_eq_one]; linarith

/-- One-point insertion bound for `indexedFacilityLocationCost` over $[0, 1]^2$:
$C(I \cup \{i\}) \le C(I) + 19 r_{X_i}^{I \cup \{i\}}$. -/
theorem indexedFacilityLocationCost_insert_le [DecidableEq ι] (I : Finset ι) (i : ι)
    {X : ι → EuclideanSpace ℝ (Fin 2)} (hX : ∀ j ∈ insert i I, X j ∈ unitSquare) :
    indexedFacilityLocationCost (insert i I) X ≤
      indexedFacilityLocationCost I X +
        19 * indexedPointRadius (insert i I) X (X i) := by
  rw [indexedFacilityLocationCost_eq_in, indexedFacilityLocationCost_eq_in]
  exact indexedFacilityLocationCostIn_insert_le I i hX

/-- One-point insertion bound (`\label{eq:ref1}`) for finite point sets over an arbitrary domain
`D ⊆ ℝ^d`: for `S ⊆ D` and `p ∈ D`,
$C(S \cup \{p\}) \le C(S) + 19 r_p^{S \cup \{p\}}$. -/
theorem facilityLocationSetCostIn_insert_le {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {S : Finset (EuclideanSpace ℝ (Fin d))}
    (hS : (↑S : Set (EuclideanSpace ℝ (Fin d))) ⊆ D)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ D) :
    facilityLocationSetCostIn D (insert p S) ≤
      facilityLocationSetCostIn D S + 19 * setPointRadius (insert p S) p := by
  rw [facilityLocationSetCostIn_eq_indexed, facilityLocationSetCostIn_eq_indexed,
    setPointRadius_eq_indexedPointRadius]
  exact indexedFacilityLocationCostIn_insert_le S p fun q hq ↦ by
    rcases Finset.mem_insert.mp hq with rfl | hqS
    · exact hp
    · exact hS hqS

/-- One-point insertion bound for finite point sets over $[0, 1]^2$:
$C(S \cup \{p\}) \le C(S) + 19 r_p^{S \cup \{p\}}$. -/
theorem facilityLocationSetCost_insert_le
    {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hS : (↑S : Set (EuclideanSpace ℝ (Fin 2))) ⊆ unitSquare)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ unitSquare) :
    facilityLocationSetCost (insert p S) ≤
      facilityLocationSetCost S + 19 * setPointRadius (insert p S) p := by
  rw [facilityLocationSetCost_eq_in, facilityLocationSetCost_eq_in]
  exact facilityLocationSetCostIn_insert_le hS hp

/-- One-point insertion bound (`\label{eq:ref1}`) for point tuples over an arbitrary domain
`D ⊆ ℝ^d`: for `Y : Fin m → ℝ^d` in `D` and `p ∈ D`,
$C_{m+1}(\mathrm{Fin.cons}\ p\ Y) \le C_m(Y) + 19 r_p(\mathrm{Fin.cons}\ p\ Y)$. -/
theorem facilityLocationCostIn_cons_le {d m : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {Y : Fin m → EuclideanSpace ℝ (Fin d)}
    (hY : ∀ i, Y i ∈ D) {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ D) :
    facilityLocationCostIn D (Fin.cons p Y) ≤
      facilityLocationCostIn D Y + 19 * pointRadius (Fin.cons p Y) p := by
  let I : Finset (Fin (m + 1)) := Finset.univ.erase 0
  have hinsert : insert (0 : Fin (m + 1)) I = Finset.univ :=
    Finset.insert_erase (Finset.mem_univ 0)
  let Z : Fin (m + 1) → EuclideanSpace ℝ (Fin d) := Fin.cons p Y
  have hcost_I : indexedFacilityLocationCostIn D I Z = facilityLocationCostIn D Y := by
    have hcost_eq : ∀ F : Finset (EuclideanSpace ℝ (Fin d)),
        indexedFacilityCost I Z F = indexedFacilityCost Finset.univ Y F := fun F ↦ by
      rw [indexedFacilityCost_def, indexedFacilityCost_def]; congr 1
      have hsum := Fin.sum_univ_succ (fun j : Fin (m + 1) ↦
        Metric.infDist (Z j) (↑F : Set (EuclideanSpace ℝ (Fin d))))
      have herase := Finset.add_sum_erase (Finset.univ : Finset (Fin (m + 1)))
        (fun j : Fin (m + 1) ↦
          Metric.infDist (Z j) (↑F : Set (EuclideanSpace ℝ (Fin d))))
        (Finset.mem_univ 0)
      dsimp only [I, Z] at hsum herase ⊢
      simp only [Fin.cons_succ] at hsum
      linarith
    rw [facilityLocationCostIn_eq_indexed, indexedFacilityLocationCostIn_def,
      indexedFacilityLocationCostIn_def]
    simp_rw [hcost_eq]
  have h1 := indexedFacilityLocationCostIn_insert_le I (0 : Fin (m + 1))
    (X := Z) (fun j _ ↦ Fin.cases hp hY j)
  rw [facilityLocationCostIn_eq_indexed, pointRadius_eq_indexedPointRadius]
  simpa only [hinsert, hcost_I, Z, Fin.cons_zero] using h1

/-- One-point insertion bound for point tuples in $[0, 1]^2$:
$C_{m+1}(\mathrm{Fin.cons}\ p\ Y) \le C_m(Y) + 19 r_p(\mathrm{Fin.cons}\ p\ Y)$. -/
theorem facilityLocationCost_cons_le {m : ℕ}
    {Y : Fin m → EuclideanSpace ℝ (Fin 2)} (hY : ∀ i, Y i ∈ unitSquare)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ unitSquare) :
    facilityLocationCost (Fin.cons p Y) ≤
      facilityLocationCost Y + 19 * pointRadius (Fin.cons p Y) p := by
  rw [facilityLocationCost_eq_in, facilityLocationCost_eq_in]
  exact facilityLocationCostIn_cons_le hY hp

/-- Single-coordinate replacement bound over an arbitrary domain `D ⊆ ℝ^d`: changing the $j$-th
coordinate of `X` from `X j` to `y' ∈ D` decreases `facilityLocationCostIn D` by at most
$19 r_{X_j}(X)$. -/
theorem facilityLocationCostIn_sub_update_le {d n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ i, X i ∈ D) (j : Fin n) {y' : EuclideanSpace ℝ (Fin d)} (hy' : y' ∈ D) :
    facilityLocationCostIn D X - facilityLocationCostIn D (Function.update X j y') ≤
      19 * pointRadius X (X j) := by
  have hY : ∀ i, Function.update X j y' i ∈ D := fun i ↦ by
    by_cases h : i = j <;> simp [h, hy', hX]
  have hdiff := facilityLocationCostIn_le_add_nineteen_mul_sum_ne hX hY
  have hsum_le :
      (∑ i : Fin n,
        Set.indicator {k | X k ≠ Function.update X j y' k} (fun k ↦ pointRadius X (X k)) i) ≤
        pointRadius X (X j) := by
    have hrest : ∀ i : Fin n, i ≠ j →
        Set.indicator {k | X k ≠ Function.update X j y' k}
          (fun k ↦ pointRadius X (X k)) i = 0 := fun i hi ↦ by
      simp [Function.update_of_ne hi]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
      Finset.sum_eq_zero (fun i hi ↦ hrest i (Finset.mem_erase.mp hi).1), add_zero]
    by_cases h : X j = y'
    · rw [Set.indicator_of_notMem (by simp [h])]; exact pointRadius_nonneg X (X j)
    · rw [Set.indicator_of_mem (by simp [h])]
  linarith

/-- Single-coordinate replacement bound in $[0, 1]^2$: changing the $j$-th coordinate of `X` from
`X j` to `y'` decreases `facilityLocationCost` by at most $19 r_{X_j}(X)$. -/
theorem facilityLocationCost_sub_update_le {n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin 2)} (hX : ∀ i, X i ∈ unitSquare)
    (j : Fin n) {y' : EuclideanSpace ℝ (Fin 2)} (hy' : y' ∈ unitSquare) :
    facilityLocationCost X - facilityLocationCost (Function.update X j y') ≤
      19 * pointRadius X (X j) := by
  rw [facilityLocationCost_eq_in, facilityLocationCost_eq_in]
  exact facilityLocationCostIn_sub_update_le hX j hy'

/-- Antitonicity of `pointRadius` under prepending a point via `Fin.cons` in any dimension `d`:
`pointRadius (Fin.cons p W) (W j) ≤ pointRadius W (W j)`. -/
theorem pointRadius_cons_succ_le {d m : ℕ} (p : EuclideanSpace ℝ (Fin d))
    (W : Fin m → EuclideanSpace ℝ (Fin d)) (j : Fin m) :
    pointRadius (Fin.cons p W) (W j) ≤ pointRadius W (W j) := by
  have hcons : W j = (Fin.cons p W : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) j.succ := rfl
  rw [pointRadius_eq_indexedPointRadius, hcons]
  refine indexedPointRadius_le_of_one_le_indexedRadiusSum (Fin.cons p W)
    (Finset.mem_univ j.succ) (pointRadius_nonneg W (W j)) ?_
  rw [← hcons, ← tupleRadiusSum_pointRadius W j, tupleRadiusSum_eq_indexedRadiusSum,
    indexedRadiusSum_eq_sum_max, indexedRadiusSum_eq_sum_max, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  linarith [le_max_right (pointRadius W (W j) - ‖W j - p‖) 0]

end InsertionBounds

/-! ### 2. Variance Bound (`\label{eq:var}`) and Prefix-Oscillation Martingale MGF -/

/-- Elementary algebraic step for the variance sum bound: for every `m : ℕ`,
$(m + 1)^{-2/3} \le 3 (m + 1)^{1/3} - 3 m^{1/3}$. -/
theorem rpow_neg_two_thirds_le_three_mul_sub (m : ℕ) :
    ((m : ℝ) + 1) ^ (-(2 / 3 : ℝ)) ≤
      3 * ((m : ℝ) + 1) ^ (1 / 3 : ℝ) - 3 * (m : ℝ) ^ (1 / 3 : ℝ) := by
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hcube : (27 : ℝ) * (m : ℝ) * ((m : ℝ) + 1) ^ 2 ≤ (3 * (m : ℝ) + 2) ^ 3 := by
    have hdiff : (3 * (m : ℝ) + 2) ^ 3 - 27 * (m : ℝ) * ((m : ℝ) + 1) ^ 2 =
        9 * (m : ℝ) + 8 := by ring
    linarith
  have hrpow := Real.rpow_le_rpow (by positivity) hcube (by positivity : (0 : ℝ) ≤ 1 / 3)
  have hlhs : ((27 : ℝ) * (m : ℝ) * ((m : ℝ) + 1) ^ 2) ^ (1 / 3 : ℝ) =
      3 * (m : ℝ) ^ (1 / 3 : ℝ) * ((m : ℝ) + 1) ^ (2 / 3 : ℝ) := by
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) hm_nn,
      show (27 : ℝ) = (3 : ℝ) ^ (3 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
      show (3 : ℝ) * (1 / 3 : ℝ) = 1 by ring, Real.rpow_one,
      ← Real.rpow_natCast ((m : ℝ) + 1) 2, ← Real.rpow_mul hm1_pos.le]
    norm_num
  have hrhs : ((3 * (m : ℝ) + 2) ^ 3) ^ (1 / 3 : ℝ) = 3 * (m : ℝ) + 2 := by
    rw [← Real.rpow_natCast (3 * (m : ℝ) + 2) 3, ← Real.rpow_mul (by positivity),
      show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one]
  rw [hlhs, hrhs] at hrpow
  have hprod_le : 1 ≤
      (3 * ((m : ℝ) + 1) ^ (1 / 3 : ℝ) - 3 * (m : ℝ) ^ (1 / 3 : ℝ)) *
        ((m : ℝ) + 1) ^ (2 / 3 : ℝ) := by
    rw [sub_mul, mul_assoc, ← Real.rpow_add hm1_pos,
      show (1 / 3 : ℝ) + (2 / 3 : ℝ) = 1 by ring, Real.rpow_one]
    linarith
  have hmul := mul_le_mul_of_nonneg_right hprod_le
    (Real.rpow_nonneg hm1_pos.le (-(2 / 3 : ℝ)))
  rwa [one_mul, mul_assoc, ← Real.rpow_add hm1_pos,
    show (2 / 3 : ℝ) + -(2 / 3 : ℝ) = 0 by ring, Real.rpow_zero, mul_one] at hmul

/-- Variance proxy bound (`\label{eq:var}`): for every `n : ℕ`,
$\sum_{i \in \mathrm{range}(n)} (i + 1)^{-2/3} \le 3 n^{1/3}$. -/
theorem sum_rpow_neg_two_thirds_le (n : ℕ) :
    ∑ i ∈ Finset.range n, ((i : ℝ) + 1) ^ (-(2 / 3 : ℝ)) ≤ 3 * (n : ℝ) ^ (1 / 3 : ℝ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
    linarith [rpow_neg_two_thirds_le_three_mul_sub m]

section PrefixOscillationMGF

private lemma append_cons_comp_apply_lt {n r s : ℕ} {α : Type*} (hrs : r + (s + 1) = n)
    (Z : Fin r → α) (p : α) (W : Fin s → α) {i : Fin n} (hi : i.1 < r) :
    (Fin.append Z (Fin.cons p W) ∘ Fin.cast hrs.symm) i = Z ⟨i.1, hi⟩ := by
  have hc : Fin.cast hrs.symm i = Fin.castAdd (s + 1) ⟨i.1, hi⟩ := by ext; rfl
  simp only [Function.comp_apply, hc, Fin.append_left]

private lemma append_cons_comp_apply_eq {n r s : ℕ} {α : Type*} (hrs : r + (s + 1) = n)
    (Z : Fin r → α) (p : α) (W : Fin s → α) :
    (Fin.append Z (Fin.cons p W) ∘ Fin.cast hrs.symm) ⟨r, by omega⟩ = p := by
  have hc : Fin.cast hrs.symm (⟨r, by omega⟩ : Fin n) = Fin.natAdd r (0 : Fin (s + 1)) := by
    ext; rfl
  simp only [Function.comp_apply, hc, Fin.append_right, Fin.cons_zero]

private lemma append_cons_comp_apply_gt {n r s : ℕ} {α : Type*} (hrs : r + (s + 1) = n)
    (Z : Fin r → α) (p : α) (W : Fin s → α) {i : Fin n} (hi : r < i.1) :
    (Fin.append Z (Fin.cons p W) ∘ Fin.cast hrs.symm) i = W ⟨i.1 - (r + 1), by omega⟩ := by
  have hc : Fin.cast hrs.symm i = Fin.natAdd r (Fin.succ ⟨i.1 - (r + 1), by omega⟩) := by
    ext; dsimp; omega
  simp only [Function.comp_apply, hc, Fin.append_right, Fin.cons_succ]

private lemma abs_integral_le_of_abs_le_pi {k : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Fin k → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    {G : (Fin k → α) → ℝ} {B : ℝ} (hG : ∀ W, |G W| ≤ B) :
    |∫ W, G W ∂Measure.pi μ| ≤ B := by
  have h1 := norm_integral_le_integral_norm G (μ := Measure.pi μ)
  rw [Real.norm_eq_abs] at h1
  refine h1.trans ?_
  calc ∫ W, ‖G W‖ ∂Measure.pi μ
      ≤ ∫ _W, B ∂Measure.pi μ :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const B)
          (ae_of_all _ fun W ↦ by simpa [Real.norm_eq_abs] using hG W)
    _ = B := by rw [integral_const, probReal_univ, one_smul]

private lemma integrable_comp_finCons_pi {m : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Fin (m + 1) → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    {G : (Fin (m + 1) → α) → ℝ} {B : ℝ}
    (hG_meas : Measurable G) (hG_bdd : ∀ Y, |G Y| ≤ B) :
    Integrable (fun q : α × (Fin m → α) ↦ G (Fin.cons q.1 q.2))
      ((μ 0).prod (Measure.pi fun j : Fin m ↦ μ j.succ)) := by
  have hG_int : Integrable G (Measure.pi μ) :=
    Integrable.of_bound hG_meas.aestronglyMeasurable B
      (ae_of_all _ fun Y ↦ by simpa [Real.norm_eq_abs] using hG_bdd Y)
  have hsucc := TauCeti.integrable_pi_succ μ hG_int
  have htail : (fun i : Fin m ↦ μ (Fin.succAbove (0 : Fin (m + 1)) i)) =
      fun j : Fin m ↦ μ j.succ := funext fun i ↦ by rw [Fin.succAbove_zero]
  rw [htail] at hsucc
  simpa only [fun q : α × (Fin m → α) ↦
    MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons q.1 q.2] using hsucc

private lemma integral_pi_succ_of_bdd {m : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Fin (m + 1) → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    {G : (Fin (m + 1) → α) → ℝ} {B : ℝ}
    (hG_meas : Measurable G) (hG_bdd : ∀ Y, |G Y| ≤ B) :
    ∫ Y, G Y ∂Measure.pi μ =
      ∫ p, (∫ W, G (Fin.cons p W) ∂Measure.pi fun j : Fin m ↦ μ j.succ) ∂(μ 0) := by
  have hprod := integrable_comp_finCons_pi μ hG_meas hG_bdd
  have h1 := TauCeti.integral_pi_succ μ G
  have htail : (fun i : Fin m ↦ μ (Fin.succAbove (0 : Fin (m + 1)) i)) =
      fun j : Fin m ↦ μ j.succ := funext fun i ↦ by rw [Fin.succAbove_zero]
  rw [htail] at h1
  rw [h1, integral_prod _ (by
    simpa only [fun q : α × (Fin m → α) ↦
      MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons q.1 q.2] using hprod)]
  simp only [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons]

private lemma fin_append_cons_comp_zero {m : ℕ} {α : Type*} (hrs : 0 + (m + 1) = m + 1)
    (Z : Fin 0 → α) (p : α) (W : Fin m → α) :
    Fin.append Z (Fin.cons p W) ∘ Fin.cast hrs.symm = Fin.cons p W := by
  ext i; dsimp only [Function.comp_apply]
  have hi : Fin.cast hrs.symm i = Fin.natAdd 0 i := by ext; simp
  rw [hi, Fin.append_right]

private lemma fin_cons_append_cons_comp_succ {m r s : ℕ} {α : Type*}
    (hrs : r + (s + 1) = m) (hrs1 : (r + 1) + (s + 1) = m + 1)
    (p : α) (Z : Fin r → α) (q : α) (W : Fin s → α) :
    Fin.cons p (Fin.append Z (Fin.cons q W) ∘ Fin.cast hrs.symm) =
      Fin.append (Fin.cons p Z) (Fin.cons q W) ∘ Fin.cast hrs1.symm := by
  ext i
  refine Fin.cases ?_ ?_ i
  · rw [Fin.cons_zero]
    exact (append_cons_comp_apply_lt hrs1 (Fin.cons p Z) q W (i := 0) (Nat.zero_lt_succ r)).symm
  · intro k
    rw [Fin.cons_succ]
    rcases lt_trichotomy k.1 r with hlt | heq | hgt
    · rw [append_cons_comp_apply_lt hrs Z q W hlt,
        append_cons_comp_apply_lt hrs1 (Fin.cons p Z) q W (show k.succ.1 < r + 1 by simp; omega)]
      rfl
    · have hk : k = ⟨r, by omega⟩ := by ext; exact heq
      have hks : k.succ = ⟨r + 1, by omega⟩ := by ext; simp [heq]
      have h1 : (Fin.append Z (Fin.cons q W) ∘ Fin.cast hrs.symm) k = q := by
        rw [hk, append_cons_comp_apply_eq hrs Z q W]
      have h2 : (Fin.append (Fin.cons p Z) (Fin.cons q W) ∘ Fin.cast hrs1.symm) k.succ = q := by
        rw [hks, append_cons_comp_apply_eq hrs1 (Fin.cons p Z) q W]
      rw [h1, h2]
    · rw [append_cons_comp_apply_gt hrs Z q W hgt,
        append_cons_comp_apply_gt hrs1 (Fin.cons p Z) q W (show r + 1 < k.succ.1 by simp; omega)]
      congr 1; ext; simp

private lemma integral_exp_mul_sub_integral_le_of_prefix_osc_aux {α : Type*} [MeasurableSpace α] :
    ∀ (m : ℕ) (μ : Fin m → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
      {G : (Fin m → α) → ℝ} {B : ℝ},
      Measurable G → (∀ Y, |G Y| ≤ B) →
      ∀ (φ : ℕ → ℝ),
      (∀ (r s : ℕ) (hrs : r + (s + 1) = m) (Z : Fin r → α) (p p' : α),
        |∫ W, G (Fin.append Z (Fin.cons p W) ∘ Fin.cast hrs.symm)
            ∂Measure.pi (fun j : Fin s ↦ μ ⟨r + 1 + j.1, by omega⟩) -
          ∫ W, G (Fin.append Z (Fin.cons p' W) ∘ Fin.cast hrs.symm)
            ∂Measure.pi (fun j : Fin s ↦ μ ⟨r + 1 + j.1, by omega⟩)| ≤ φ s) →
      ∀ t : ℝ,
        ∫ Y, Real.exp (t * (G Y - ∫ Y', G Y' ∂Measure.pi μ)) ∂Measure.pi μ ≤
          Real.exp ((1 / 8 : ℝ) * t ^ 2 * ∑ s ∈ Finset.range m, (φ s) ^ 2)
  | 0, μ, _, G, _, _, _, φ, _, t => by
    have hconst : ∀ Y Y' : Fin 0 → α, G Y = G Y' := fun Y Y' ↦ congrArg G (Subsingleton.elim Y Y')
    have hint : ∫ Y', G Y' ∂Measure.pi μ = G Fin.elim0 := by
      have : (fun Y' : Fin 0 → α ↦ G Y') = fun _ ↦ G Fin.elim0 :=
        funext fun Y' ↦ hconst Y' Fin.elim0
      rw [this, integral_const, probReal_univ, one_smul]
    have hfun :
        (fun Y : Fin 0 → α ↦ Real.exp (t * (G Y - ∫ Y', G Y' ∂Measure.pi μ))) = fun _ ↦ 1 := by
      funext Y; rw [hint, hconst Y Fin.elim0, sub_self, mul_zero, Real.exp_zero]
    rw [hfun, integral_const, probReal_univ, one_smul, Finset.sum_range_zero, mul_zero,
      Real.exp_zero]
  | m + 1, μ, _, G, B, hG_meas, hG_bdd, φ, hosc, t => by
    let μ' : Fin m → Measure α := fun j ↦ μ j.succ
    let Pm : Measure (Fin m → α) := Measure.pi μ'
    let g : α → ℝ := fun p ↦ ∫ W, G (Fin.cons p W) ∂Pm
    have hg_meas : Measurable g :=
      hG_meas.comp_finCons.stronglyMeasurable.integral_prod_right'.measurable
    have hmean_eq : ∫ Y', G Y' ∂Measure.pi μ = ∫ p, g p ∂(μ 0) :=
      integral_pi_succ_of_bdd μ hG_meas hG_bdd
    have hg_osc : ∀ p p' : α, |g p - g p'| ≤ φ m := fun p p' ↦ by
      have h0 : (fun j : Fin m ↦ μ ⟨0 + 1 + j.1, by omega⟩) = μ' :=
        funext fun j ↦ congrArg μ (Fin.ext (by dsimp [μ']; omega))
      have hosc0 := hosc 0 m (Nat.zero_add (m + 1)) Fin.elim0 p p'
      have h_eq (x : α) :
          (fun W : Fin m → α ↦ G (Fin.append Fin.elim0 (Fin.cons x W) ∘
            Fin.cast (Nat.zero_add (m + 1)).symm)) = fun W ↦ G (Fin.cons x W) :=
        funext fun W ↦ congrArg G (fin_append_cons_comp_zero (Nat.zero_add (m + 1)) Fin.elim0 x W)
      rw [h0, h_eq p, h_eq p'] at hosc0
      exact hosc0
    set S_m : ℝ := ∑ s ∈ Finset.range m, (φ s) ^ 2
    set M_m : ℝ := Real.exp ((1 / 8 : ℝ) * t ^ 2 * S_m)
    have hinner : ∀ p : α, ∫ W, Real.exp (t * (G (Fin.cons p W) - g p)) ∂Pm ≤ M_m := fun p ↦
      integral_exp_mul_sub_integral_le_of_prefix_osc_aux m μ'
        (G := fun W ↦ G (Fin.cons p W)) (B := B)
        (hG_meas.comp_finCons.comp (measurable_const.prodMk measurable_id))
        (fun W ↦ hG_bdd (Fin.cons p W)) φ
        (fun r s hrs Z q q' ↦ by
          have hrs1 : (r + 1) + (s + 1) = m + 1 := by omega
          have hμ : (fun j : Fin s ↦ μ' ⟨r + 1 + j.1, by omega⟩) =
              fun j : Fin s ↦ μ ⟨(r + 1) + 1 + j.1, by omega⟩ :=
            funext fun j ↦ congrArg μ (Fin.ext (by dsimp [μ']; omega))
          have hosc1 := hosc (r + 1) s hrs1 (Fin.cons p Z) q q'
          have h_eq (x : α) :
              (fun W : Fin s → α ↦
                G (Fin.append (Fin.cons p Z) (Fin.cons x W) ∘ Fin.cast hrs1.symm)) =
                fun W ↦ G (Fin.cons p (Fin.append Z (Fin.cons x W) ∘ Fin.cast hrs.symm)) :=
            funext fun W ↦ congrArg G (fin_cons_append_cons_comp_succ hrs hrs1 p Z x W).symm
          rw [← hμ, h_eq q, h_eq q'] at hosc1
          exact hosc1)
        t
    set μbar : ℝ := ∫ Y', G Y' ∂Measure.pi μ
    let H : (Fin (m + 1) → α) → ℝ := fun Y ↦ Real.exp (t * (G Y - μbar))
    have hH_meas : Measurable H := by dsimp only [H]; fun_prop
    have hH_bdd : ∀ Y, |H Y| ≤ Real.exp (|t| * (2 * B)) := fun Y ↦ by
      dsimp only [H]; rw [abs_of_pos (Real.exp_pos _)]; refine Real.exp_le_exp.mpr ?_
      have hμbar_le : |μbar| ≤ B := abs_integral_le_of_abs_le_pi μ hG_bdd
      have hdiff_le : |G Y - μbar| ≤ 2 * B := by
        have htri := abs_sub (G Y) μbar; linarith [hG_bdd Y]
      calc t * (G Y - μbar) ≤ |t * (G Y - μbar)| := le_abs_self _
        _ = |t| * |G Y - μbar| := abs_mul t _
        _ ≤ |t| * (2 * B) := mul_le_mul_of_nonneg_left hdiff_le (abs_nonneg t)
    have hH_split : ∫ Y, H Y ∂Measure.pi μ = ∫ p, (∫ W, H (Fin.cons p W) ∂Pm) ∂(μ 0) :=
      integral_pi_succ_of_bdd μ hH_meas hH_bdd
    have hfactor : ∀ p W,
        H (Fin.cons p W) = Real.exp (t * (g p - μbar)) * Real.exp (t * (G (Fin.cons p W) - g p)) :=
      fun p W ↦ by dsimp only [H]; rw [← Real.exp_add]; congr 1; ring
    have houter_int : Integrable (fun p ↦ Real.exp (t * (g p - μbar))) (μ 0) := by
      refine Integrable.of_bound (by fun_prop) (Real.exp (|t| * (2 * B))) (ae_of_all _ fun p ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; refine Real.exp_le_exp.mpr ?_
      have hμbar_le : |μbar| ≤ B := abs_integral_le_of_abs_le_pi μ hG_bdd
      have hgp_le : |g p| ≤ B := abs_integral_le_of_abs_le_pi μ' (fun W ↦ hG_bdd (Fin.cons p W))
      have hdiff_le : |g p - μbar| ≤ 2 * B := by
        have htri := abs_sub (g p) μbar; linarith
      calc t * (g p - μbar) ≤ |t * (g p - μbar)| := le_abs_self _
        _ = |t| * |g p - μbar| := abs_mul t _
        _ ≤ |t| * (2 * B) := mul_le_mul_of_nonneg_left hdiff_le (abs_nonneg t)
    have hslice_int : Integrable (fun p ↦ ∫ W, H (Fin.cons p W) ∂Pm) (μ 0) :=
      (integrable_comp_finCons_pi μ hH_meas hH_bdd).integral_prod_left
    have hpt_le : ∀ p, ∫ W, H (Fin.cons p W) ∂Pm ≤ Real.exp (t * (g p - μbar)) * M_m := fun p ↦ by
      simp only [hfactor p, integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hinner p) (Real.exp_pos _).le
    have hstep1 : ∫ Y, H Y ∂Measure.pi μ ≤ (∫ p, Real.exp (t * (g p - μbar)) ∂(μ 0)) * M_m := by
      rw [hH_split, ← integral_mul_const]
      exact integral_mono hslice_int (houter_int.mul_const M_m) hpt_le
    have hstep2 :
        ∫ p, Real.exp (t * (g p - μbar)) ∂(μ 0) ≤ Real.exp ((1 / 8 : ℝ) * t ^ 2 * (φ m) ^ 2) := by
      rw [show μbar = ∫ p', g p' ∂(μ 0) from hmean_eq]
      refine (MeasureTheory.Measure.integral_exp_mul_sub_integral_le_of_abs_sub_le
        (μ 0) hg_meas.aemeasurable hg_osc t).trans_eq ?_
      congr 1; ring
    calc ∫ Y, H Y ∂Measure.pi μ
        ≤ (∫ p, Real.exp (t * (g p - μbar)) ∂(μ 0)) * M_m := hstep1
      _ ≤ Real.exp ((1 / 8 : ℝ) * t ^ 2 * (φ m) ^ 2) * M_m :=
          mul_le_mul_of_nonneg_right hstep2 (Real.exp_pos _).le
      _ = Real.exp ((1 / 8 : ℝ) * t ^ 2 * ∑ s ∈ Finset.range (m + 1), (φ s) ^ 2) := by
          dsimp only [M_m, S_m]
          rw [← Real.exp_add, Finset.sum_range_succ]; congr 1; ring

/-- General Doob-martingale exponential-moment bound for independent probability measures
`μ : Fin m → Measure (EuclideanSpace ℝ (Fin d))` supported a.e. on an arbitrary nonempty domain
`D` (without requiring `MeasurableSet D`): if `F` is measurable, `|F Y| ≤ B` on `D^m`, and every
conditional-expectation slice at suffix length `s` has oscillation at most `φ s` on `D`, then
$\mathbb{E}[\exp(t (F - \mathbb{E}[F]))] \le
  \exp\left(\frac{1}{8} t^2 \sum_{s < m} \varphi(s)^2\right)$. -/
theorem integral_exp_mul_sub_integral_le_of_prefix_osc {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : D.Nonempty) (m : ℕ)
    (μ : Fin m → Measure (EuclideanSpace ℝ (Fin d))) [∀ i, IsProbabilityMeasure (μ i)]
    (hsupp : ∀ i, ∀ᵐ p ∂μ i, p ∈ D)
    {F : (Fin m → EuclideanSpace ℝ (Fin d)) → ℝ} {B : ℝ}
    (hF_meas : Measurable F) (hF_bdd : ∀ Y, (∀ i, Y i ∈ D) → |F Y| ≤ B)
    (φ : ℕ → ℝ)
    (hosc : ∀ (r s : ℕ) (hrs : r + (s + 1) = m) (Z : Fin r → EuclideanSpace ℝ (Fin d)),
      (∀ j, Z j ∈ D) → ∀ {p p' : EuclideanSpace ℝ (Fin d)}, p ∈ D → p' ∈ D →
        |∫ W, F (Fin.append Z (Fin.cons p W) ∘ Fin.cast hrs.symm)
            ∂Measure.pi (fun j : Fin s ↦ μ ⟨r + 1 + j.1, by omega⟩) -
          ∫ W, F (Fin.append Z (Fin.cons p' W) ∘ Fin.cast hrs.symm)
            ∂Measure.pi (fun j : Fin s ↦ μ ⟨r + 1 + j.1, by omega⟩)| ≤ φ s)
    (t : ℝ) :
    ∫ Y, Real.exp (t * (F Y - ∫ Y', F Y' ∂Measure.pi μ)) ∂Measure.pi μ ≤
      Real.exp ((1 / 8 : ℝ) * t ^ 2 * ∑ s ∈ Finset.range m, (φ s) ^ 2) := by
  classical
  obtain ⟨p₀, hp₀⟩ := hD
  have hnull_compl : ∀ i : Fin m, (μ i) Dᶜ = 0 := fun i ↦ by
    simpa [Set.compl_def] using ae_iff.mp (hsupp i)
  choose N hN_sub hN_meas hN_null using fun i : Fin m ↦
    exists_measurable_superset_of_null (hnull_compl i)
  let S : Fin m → Set (EuclideanSpace ℝ (Fin d)) := fun i ↦ (N i)ᶜ
  have hS_meas : ∀ i : Fin m, MeasurableSet (S i) := fun i ↦ (hN_meas i).compl
  have hS_sub : ∀ i : Fin m, S i ⊆ D := fun i _ hp ↦ by
    by_contra hpD; exact hp (hN_sub i hpD)
  have hS_ae : ∀ i : Fin m, ∀ᵐ p ∂μ i, p ∈ S i := fun i ↦ by
    rw [ae_iff]; simpa [S] using hN_null i
  let clamp : (Fin m → EuclideanSpace ℝ (Fin d)) → (Fin m → EuclideanSpace ℝ (Fin d)) :=
    fun Y i ↦ if Y i ∈ S i then Y i else p₀
  have hclamp_meas : Measurable clamp := Measurable.of_eval fun i ↦
    Measurable.ite ((hS_meas i).preimage (measurable_pi_apply i))
      (measurable_pi_apply i) measurable_const
  have hclamp_mem : ∀ Y i, clamp Y i ∈ D := fun Y i ↦ by
    dsimp only [clamp]; split_ifs with h
    · exact hS_sub i h
    · exact hp₀
  let G : (Fin m → EuclideanSpace ℝ (Fin d)) → ℝ := fun Y ↦ F (clamp Y)
  have hG_meas : Measurable G := hF_meas.comp hclamp_meas
  have hG_bdd : ∀ Y, |G Y| ≤ B := fun Y ↦ hF_bdd (clamp Y) (hclamp_mem Y)
  have hG_ae : G =ᵐ[Measure.pi μ] F := by
    have hae : ∀ᵐ Y ∂Measure.pi μ, ∀ i : Fin m, Y i ∈ S i :=
      Filter.eventually_all.mpr fun i ↦
        (MeasureTheory.measurePreserving_eval μ i).quasiMeasurePreserving.tendsto_ae.eventually
          (hS_ae i)
    filter_upwards [hae] with Y hY
    have hEq : clamp Y = Y := funext fun i ↦ ite_eq_left_iff.mpr fun h ↦ (h (hY i)).elim
    simp [G, hEq]
  have hmean_eq : ∫ Y', F Y' ∂Measure.pi μ = ∫ Y', G Y' ∂Measure.pi μ :=
    integral_congr_ae hG_ae.symm
  have hexp_ae :
      (fun Y ↦ Real.exp (t * (F Y - ∫ Y', F Y' ∂Measure.pi μ))) =ᵐ[Measure.pi μ]
      (fun Y ↦ Real.exp (t * (G Y - ∫ Y', G Y' ∂Measure.pi μ))) := by
    filter_upwards [hG_ae] with Y hY
    rw [hY, hmean_eq]
  rw [integral_congr_ae hexp_ae]
  refine integral_exp_mul_sub_integral_le_of_prefix_osc_aux m μ hG_meas hG_bdd φ
    (fun r s hrs Z p p' ↦ ?_) t
  let μ_s : Fin s → Measure (EuclideanSpace ℝ (Fin d)) := fun j ↦ μ ⟨r + 1 + j.1, by omega⟩
  let Z' : Fin r → EuclideanSpace ℝ (Fin d) := fun j ↦
    if Z j ∈ S ⟨j.1, by omega⟩ then Z j else p₀
  let q : EuclideanSpace ℝ (Fin d) := if p ∈ S ⟨r, by omega⟩ then p else p₀
  let q' : EuclideanSpace ℝ (Fin d) := if p' ∈ S ⟨r, by omega⟩ then p' else p₀
  have hZ'_mem : ∀ j, Z' j ∈ D := fun j ↦ by
    dsimp only [Z']; split_ifs with h
    · exact hS_sub _ h
    · exact hp₀
  have hq_mem : q ∈ D := by
    dsimp only [q]; split_ifs with h
    · exact hS_sub _ h
    · exact hp₀
  have hq'_mem : q' ∈ D := by
    dsimp only [q']; split_ifs with h
    · exact hS_sub _ h
    · exact hp₀
  have hW_ae : ∀ᵐ W ∂Measure.pi μ_s, ∀ j : Fin s, W j ∈ S ⟨r + 1 + j.1, by omega⟩ :=
    Filter.eventually_all.mpr fun j ↦
      (MeasureTheory.measurePreserving_eval μ_s j).quasiMeasurePreserving.tendsto_ae.eventually
        (hS_ae ⟨r + 1 + j.1, by omega⟩)
  have hclamp_slice : ∀ {a : EuclideanSpace ℝ (Fin d)} (qa : EuclideanSpace ℝ (Fin d)),
      qa = (if a ∈ S ⟨r, by omega⟩ then a else p₀) →
      ∀ᵐ W ∂Measure.pi μ_s,
        G (Fin.append Z (Fin.cons a W) ∘ Fin.cast hrs.symm) =
          F (Fin.append Z' (Fin.cons qa W) ∘ Fin.cast hrs.symm) := by
    intro a qa hqa
    filter_upwards [hW_ae] with W hW
    dsimp only [G]; congr 1; funext i
    dsimp only [clamp]
    rcases lt_trichotomy i.1 r with hlt | heq | hgt
    · have h1 := append_cons_comp_apply_lt hrs Z a W hlt
      have h2 := append_cons_comp_apply_lt hrs Z' qa W hlt
      rw [h1, h2]
    · have hidx : i = ⟨r, by omega⟩ := by ext; exact heq
      rw [hidx]
      have h1 := append_cons_comp_apply_eq hrs Z a W
      have h2 := append_cons_comp_apply_eq hrs Z' qa W
      rw [h1, h2]; exact hqa.symm
    · have h1 := append_cons_comp_apply_gt hrs Z a W hgt
      have h2 := append_cons_comp_apply_gt hrs Z' qa W hgt
      have hmem : W ⟨i.1 - (r + 1), by omega⟩ ∈ S i := by
        have hS : S i = S ⟨r + 1 + (i.1 - (r + 1)), by omega⟩ :=
          congrArg S (Fin.ext (by dsimp; omega))
        exact hS ▸ hW ⟨i.1 - (r + 1), by omega⟩
      rw [h1, h2]
      exact ite_eq_left_iff.mpr fun h ↦ (h hmem).elim
  have h1 : ∫ W, G (Fin.append Z (Fin.cons p W) ∘ Fin.cast hrs.symm) ∂Measure.pi μ_s =
      ∫ W, F (Fin.append Z' (Fin.cons q W) ∘ Fin.cast hrs.symm) ∂Measure.pi μ_s :=
    integral_congr_ae (hclamp_slice q rfl)
  have h2 : ∫ W, G (Fin.append Z (Fin.cons p' W) ∘ Fin.cast hrs.symm) ∂Measure.pi μ_s =
      ∫ W, F (Fin.append Z' (Fin.cons q' W) ∘ Fin.cast hrs.symm) ∂Measure.pi μ_s :=
    integral_congr_ae (hclamp_slice q' rfl)
  rw [h1, h2]
  exact hosc r s hrs Z' hZ'_mem hq_mem hq'_mem

/-- I.I.D. specialization of `integral_exp_mul_sub_integral_le_of_prefix_osc` for a probability
measure `ν` supported a.e. on an arbitrary nonempty domain `D` (without requiring
`MeasurableSet D`). -/
theorem integral_exp_mul_sub_integral_le_of_prefix_osc_iid {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : D.Nonempty)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    (hsupp : ∀ᵐ p ∂ν, p ∈ D) (m : ℕ)
    {F : (Fin m → EuclideanSpace ℝ (Fin d)) → ℝ} {B : ℝ}
    (hF_meas : Measurable F) (hF_bdd : ∀ Y, (∀ i, Y i ∈ D) → |F Y| ≤ B)
    (φ : ℕ → ℝ)
    (hosc : ∀ (r s : ℕ) (hrs : r + (s + 1) = m) (Z : Fin r → EuclideanSpace ℝ (Fin d)),
      (∀ j, Z j ∈ D) → ∀ {p p' : EuclideanSpace ℝ (Fin d)}, p ∈ D → p' ∈ D →
        |∫ W, F (Fin.append Z (Fin.cons p W) ∘ Fin.cast hrs.symm)
            ∂Measure.pi (fun _ : Fin s ↦ ν) -
          ∫ W, F (Fin.append Z (Fin.cons p' W) ∘ Fin.cast hrs.symm)
            ∂Measure.pi (fun _ : Fin s ↦ ν)| ≤ φ s)
    (t : ℝ) :
    ∫ Y, Real.exp (t * (F Y - ∫ Y', F Y' ∂Measure.pi (fun _ : Fin m ↦ ν)))
        ∂Measure.pi (fun _ : Fin m ↦ ν) ≤
      Real.exp ((1 / 8 : ℝ) * t ^ 2 * ∑ s ∈ Finset.range m, (φ s) ^ 2) :=
  integral_exp_mul_sub_integral_le_of_prefix_osc hD m (fun _ ↦ ν) (fun _ ↦ hsupp)
    hF_meas hF_bdd φ hosc t

end PrefixOscillationMGF

/-! ### 3. General-Domain Independent & I.I.D. Strong Concentration Bounds -/

section GeneralAndUnitSquareStrongConcentration

private lemma nonempty_of_ae_mem_in {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {D : Set α} (hD : ∀ᵐ x ∂ν, x ∈ D) : D.Nonempty := by
  by_contra hEmpty
  rw [Set.not_nonempty_iff_eq_empty] at hEmpty
  have hnull : ν Set.univ = 0 := by simpa [hEmpty] using ae_iff.mp hD
  have huniv : ν Set.univ = 1 := measure_univ
  simp [hnull] at huniv

private lemma ae_forall_mem_pi_in {d n : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (μ : Fin n → Measure (EuclideanSpace ℝ (Fin d))) [∀ i, IsProbabilityMeasure (μ i)]
    (hsupp : ∀ i, ∀ᵐ p ∂μ i, p ∈ D) :
    ∀ᵐ X ∂Measure.pi μ, ∀ i : Fin n, X i ∈ D :=
  Filter.eventually_all.mpr fun i ↦
    (MeasureTheory.measurePreserving_eval μ i).quasiMeasurePreserving.tendsto_ae.eventually
      (hsupp i)

private lemma integrable_pointRadius_cons_in {d m : ℕ} (p : EuclideanSpace ℝ (Fin d))
    (μ : Measure (Fin m → EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] :
    Integrable (fun Y : Fin m → EuclideanSpace ℝ (Fin d) ↦ pointRadius (Fin.cons p Y) p) μ := by
  refine Integrable.of_bound (measurable_pointRadius_cons m p).aestronglyMeasurable 1
    (ae_of_all _ fun Y ↦ ?_)
  have h0 : 0 ≤ pointRadius (Fin.cons p Y) p := pointRadius_nonneg (Fin.cons p Y) p
  have h1 : pointRadius (Fin.cons p Y) p ≤ 1 := by
    simpa using pointRadius_le_one (Fin.cons p Y) (0 : Fin (m + 1))
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  exact h1

private lemma facilityLocationCostIn_le_add_one {d n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : D.Nonempty)
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : ∀ i, X i ∈ D) :
    facilityLocationCostIn D X ≤ (n : ℝ) + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨p₀, hp₀⟩ := hD
    have hle := facilityLocationCostIn_le_of_isAdmissible D X
      (isAdmissibleFacilitySetIn_singleton hp₀)
    simp only [facilityCost_def, Finset.card_singleton, Nat.cast_one, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero, Nat.cast_zero, zero_add] at hle ⊢
    exact hle
  · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    let F : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image X
    have hF_adm : IsAdmissibleFacilitySetIn D F := by
      rw [isAdmissibleFacilitySetIn_iff]
      refine ⟨Finset.univ_nonempty.image X, fun p hp ↦ ?_⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
      exact hX i
    have hle := facilityLocationCostIn_le_of_isAdmissible D X hF_adm
    have hsum_zero :
        ∑ i : Fin n, Metric.infDist (X i) (↑F : Set (EuclideanSpace ℝ (Fin d))) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ le_antisymm
        ((infDist_le_norm_sub_of_mem (Finset.mem_image_of_mem X (Finset.mem_univ i))
          (X i)).trans (by simp))
        Metric.infDist_nonneg
    have hcard : (F.card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.card_image_le.trans_eq (Fintype.card_fin n))
    rw [facilityCost_def, hsum_zero, add_zero] at hle
    linarith

private lemma measurable_append_cons_comp {d n r s : ℕ} (hrs : r + (s + 1) = n)
    (Z : Fin r → EuclideanSpace ℝ (Fin d)) (a : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun W : Fin s → EuclideanSpace ℝ (Fin d) ↦
      Fin.append Z (Fin.cons a W) ∘ Fin.cast hrs.symm) := by
  refine Measurable.of_eval fun i ↦ ?_
  rcases lt_trichotomy i.1 r with hlt | heq | hgt
  · simp_rw [append_cons_comp_apply_lt hrs Z a _ hlt]; exact measurable_const
  · have hi : i = ⟨r, by omega⟩ := by ext; exact heq
    rw [hi]; simp_rw [append_cons_comp_apply_eq hrs Z a]; exact measurable_const
  · simp_rw [append_cons_comp_apply_gt hrs Z a _ hgt]; exact measurable_pi_apply _

private lemma append_cons_comp_mem {d n r s : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hrs : r + (s + 1) = n) {Z : Fin r → EuclideanSpace ℝ (Fin d)} (hZ : ∀ j, Z j ∈ D)
    {a : EuclideanSpace ℝ (Fin d)} (ha : a ∈ D)
    {W : Fin s → EuclideanSpace ℝ (Fin d)} (hW : ∀ j, W j ∈ D) :
    ∀ i : Fin n, (Fin.append Z (Fin.cons a W) ∘ Fin.cast hrs.symm) i ∈ D := fun i ↦ by
  rcases lt_trichotomy i.1 r with hlt | heq | hgt
  · rw [append_cons_comp_apply_lt hrs Z a W hlt]; exact hZ _
  · have hi : i = ⟨r, by omega⟩ := by ext; exact heq
    rw [hi, append_cons_comp_apply_eq hrs Z a W]; exact ha
  · rw [append_cons_comp_apply_gt hrs Z a W hgt]; exact hW _

private lemma pointRadius_le_of_emb {d n m : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (Y : Fin m → EuclideanSpace ℝ (Fin d))
    (ι_emb : Fin m ↪ Fin n) (i₀ : Fin m) (hX_emb : ∀ j : Fin m, X (ι_emb j) = Y j) :
    pointRadius X (X (ι_emb i₀)) ≤ pointRadius Y (Y i₀) := by
  rw [pointRadius_eq_indexedPointRadius]
  refine indexedPointRadius_le_of_one_le_indexedRadiusSum X (Finset.mem_univ (ι_emb i₀))
    (pointRadius_nonneg Y (Y i₀)) ?_
  have h1 := tupleRadiusSum_pointRadius Y i₀
  rw [← h1, tupleRadiusSum_eq_indexedRadiusSum, indexedRadiusSum_eq_sum_max,
    indexedRadiusSum_eq_sum_max, hX_emb i₀]
  have hsum_eq :
      ∑ j : Fin m, max (pointRadius Y (Y i₀) - ‖Y i₀ - Y j‖) 0 =
        ∑ i ∈ Finset.univ.map ι_emb, max (pointRadius Y (Y i₀) - ‖Y i₀ - X i‖) 0 := by
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hX_emb j]
  rw [hsum_eq]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ le_max_right _ _

private lemma pointRadius_append_cons_comp_le {d n r s : ℕ} (hrs : r + (s + 1) = n)
    (Z : Fin r → EuclideanSpace ℝ (Fin d)) (p : EuclideanSpace ℝ (Fin d))
    (W : Fin s → EuclideanSpace ℝ (Fin d)) :
    pointRadius (Fin.append Z (Fin.cons p W) ∘ Fin.cast hrs.symm) p ≤
      pointRadius (Fin.cons p W) p := by
  let ι_emb : Fin (s + 1) ↪ Fin n :=
    ⟨fun j ↦ ⟨r + j.1, by omega⟩, fun a b h ↦ by
      ext; have := congrArg Fin.val h; dsimp at this; omega⟩
  have hX_emb : ∀ j : Fin (s + 1),
      (Fin.append Z (Fin.cons p W) ∘ Fin.cast hrs.symm) (ι_emb j) =
        (Fin.cons p W : Fin (s + 1) → EuclideanSpace ℝ (Fin d)) j := fun j ↦ by
    dsimp only [Function.comp_apply]
    have hidx : Fin.cast hrs.symm (ι_emb j) = Fin.natAdd r j := by ext; rfl
    rw [hidx, Fin.append_right]
  have hle := pointRadius_le_of_emb (Fin.append Z (Fin.cons p W) ∘ Fin.cast hrs.symm)
    (Fin.cons p W) ι_emb 0 hX_emb
  have h0 : (Fin.append Z (Fin.cons p W) ∘ Fin.cast hrs.symm) (ι_emb 0) = p := by
    rw [hX_emb 0, Fin.cons_zero]
  have hY0 : (Fin.cons p W : Fin (s + 1) → EuclideanSpace ℝ (Fin d)) 0 = p := rfl
  rw [h0, hY0] at hle
  exact hle

private lemma append_cons_comp_eq_update {d n r s : ℕ} (hrs : r + (s + 1) = n)
    (Z : Fin r → EuclideanSpace ℝ (Fin d)) (p p' : EuclideanSpace ℝ (Fin d))
    (W : Fin s → EuclideanSpace ℝ (Fin d)) :
    Fin.append Z (Fin.cons p' W) ∘ Fin.cast hrs.symm =
      Function.update (Fin.append Z (Fin.cons p W) ∘ Fin.cast hrs.symm) ⟨r, by omega⟩ p' := by
  ext i
  rcases lt_trichotomy i.1 r with hlt | heq | hgt
  · have hne : i ≠ ⟨r, by omega⟩ := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp at hv; omega
    rw [Function.update_of_ne hne, append_cons_comp_apply_lt hrs Z p' W hlt,
      append_cons_comp_apply_lt hrs Z p W hlt]
  · have hi_eq : i = ⟨r, by omega⟩ := by ext; exact heq
    rw [hi_eq, Function.update_self, append_cons_comp_apply_eq hrs Z p' W]
  · have hne : i ≠ ⟨r, by omega⟩ := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp at hv; omega
    rw [Function.update_of_ne hne, append_cons_comp_apply_gt hrs Z p' W hgt,
      append_cons_comp_apply_gt hrs Z p W hgt]

private lemma prefix_osc_of_pointRadius_diff {d m : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (μ : Fin m → Measure (EuclideanSpace ℝ (Fin d))) [∀ i, IsProbabilityMeasure (μ i)]
    (hsupp : ∀ i, ∀ᵐ p ∂μ i, p ∈ D)
    {F : (Fin m → EuclideanSpace ℝ (Fin d)) → ℝ} {B : ℝ}
    (hF_meas : Measurable F) (hF_bdd : ∀ Y, (∀ i, Y i ∈ D) → |F Y| ≤ B)
    (hF_diff : ∀ (j : Fin m) (Y : Fin m → EuclideanSpace ℝ (Fin d)),
      (∀ i, Y i ∈ D) → ∀ y' ∈ D, F Y - F (Function.update Y j y') ≤ 19 * pointRadius Y (Y j))
    (φ : ℕ → ℝ)
    (hφ : ∀ (r s : ℕ) (hrs : r + (s + 1) = m) {p : EuclideanSpace ℝ (Fin d)}, p ∈ D →
      ∫ W, pointRadius (Fin.cons p W) p
        ∂Measure.pi (fun j : Fin s ↦ μ ⟨r + 1 + j.1, by omega⟩) ≤ φ s) :
    ∀ (r s : ℕ) (hrs : r + (s + 1) = m) (Z : Fin r → EuclideanSpace ℝ (Fin d)),
      (∀ j, Z j ∈ D) → ∀ {p p' : EuclideanSpace ℝ (Fin d)}, p ∈ D → p' ∈ D →
        |∫ W, F (Fin.append Z (Fin.cons p W) ∘ Fin.cast hrs.symm)
            ∂Measure.pi (fun j : Fin s ↦ μ ⟨r + 1 + j.1, by omega⟩) -
          ∫ W, F (Fin.append Z (Fin.cons p' W) ∘ Fin.cast hrs.symm)
            ∂Measure.pi (fun j : Fin s ↦ μ ⟨r + 1 + j.1, by omega⟩)| ≤ 19 * φ s := by
  intro r s hrs Z hZ
  let μ_s : Fin s → Measure (EuclideanSpace ℝ (Fin d)) := fun j ↦ μ ⟨r + 1 + j.1, by omega⟩
  let Ps : Measure (Fin s → EuclideanSpace ℝ (Fin d)) := Measure.pi μ_s
  have hone : ∀ {a b : EuclideanSpace ℝ (Fin d)}, a ∈ D → b ∈ D →
      ∫ W, F (Fin.append Z (Fin.cons a W) ∘ Fin.cast hrs.symm) ∂Ps -
        ∫ W, F (Fin.append Z (Fin.cons b W) ∘ Fin.cast hrs.symm) ∂Ps ≤ 19 * φ s := by
    intro a b ha hb
    let Xa : (Fin s → EuclideanSpace ℝ (Fin d)) → Fin m → EuclideanSpace ℝ (Fin d) :=
      fun W ↦ Fin.append Z (Fin.cons a W) ∘ Fin.cast hrs.symm
    let Xb : (Fin s → EuclideanSpace ℝ (Fin d)) → Fin m → EuclideanSpace ℝ (Fin d) :=
      fun W ↦ Fin.append Z (Fin.cons b W) ∘ Fin.cast hrs.symm
    have hW_ae : ∀ᵐ W ∂Ps, ∀ j : Fin s, W j ∈ D :=
      ae_forall_mem_pi_in μ_s fun j ↦ hsupp ⟨r + 1 + j.1, by omega⟩
    have hInt_a : Integrable (fun W ↦ F (Xa W)) Ps :=
      Integrable.of_bound
        (hF_meas.comp (measurable_append_cons_comp hrs Z a)).aestronglyMeasurable B
        (by filter_upwards [hW_ae] with W hW
            rw [Real.norm_eq_abs]; exact hF_bdd (Xa W) (append_cons_comp_mem hrs hZ ha hW))
    have hInt_b : Integrable (fun W ↦ F (Xb W)) Ps :=
      Integrable.of_bound
        (hF_meas.comp (measurable_append_cons_comp hrs Z b)).aestronglyMeasurable B
        (by filter_upwards [hW_ae] with W hW
            rw [Real.norm_eq_abs]; exact hF_bdd (Xb W) (append_cons_comp_mem hrs hZ hb hW))
    have hpt : ∀ᵐ W ∂Ps, F (Xa W) - F (Xb W) ≤ 19 * pointRadius (Fin.cons a W) a := by
      filter_upwards [hW_ae] with W hW
      have hupd : Xb W = Function.update (Xa W) ⟨r, by omega⟩ b :=
        append_cons_comp_eq_update hrs Z a b W
      have hsub := hF_diff ⟨r, by omega⟩ (Xa W) (append_cons_comp_mem hrs hZ ha hW) b hb
      have hXa_r : Xa W ⟨r, by omega⟩ = a := append_cons_comp_apply_eq hrs Z a W
      rw [← hupd] at hsub
      change F (Xa W) - F (Xb W) ≤ 19 * pointRadius (Xa W) (Xa W ⟨r, by omega⟩) at hsub
      rw [hXa_r] at hsub
      exact hsub.trans (mul_le_mul_of_nonneg_left
        (pointRadius_append_cons_comp_le hrs Z a W) (by norm_num))
    calc ∫ W, F (Xa W) ∂Ps - ∫ W, F (Xb W) ∂Ps
        = ∫ W, (F (Xa W) - F (Xb W)) ∂Ps := (integral_sub hInt_a hInt_b).symm
      _ ≤ ∫ W, 19 * pointRadius (Fin.cons a W) a ∂Ps :=
          integral_mono_ae (hInt_a.sub hInt_b)
            ((integrable_pointRadius_cons_in a Ps).const_mul 19) hpt
      _ = 19 * ∫ W, pointRadius (Fin.cons a W) a ∂Ps := integral_const_mul 19 _
      _ ≤ 19 * φ s := mul_le_mul_of_nonneg_left (hφ r s hrs ha) (by norm_num)
  intro p p' hp hp'
  exact abs_le.mpr ⟨by linarith [hone hp' hp], hone hp hp'⟩

private lemma subgaussian_chernoff_tail_le {d n : ℕ}
    (P : Measure (Fin n → EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {Z : (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ} {v V t : ℝ}
    (hv : 0 < v) (hV : 4 * v ≤ V) (ht : 0 ≤ t)
    (hint : Integrable (fun X ↦ Real.exp ((t / (2 * v)) * Z X)) P)
    (hmgf : ∫ X, Real.exp ((t / (2 * v)) * Z X) ∂P ≤ Real.exp (v * (t / (2 * v)) ^ 2)) :
    P.real {X | t ≤ Z X} ≤ Real.exp (-(t ^ 2) / V) := by
  have hl_nn : 0 ≤ t / (2 * v) := div_nonneg ht (by positivity)
  have hsub : {X | t ≤ Z X} ⊆
      {X | Real.exp ((t / (2 * v)) * t) ≤ Real.exp ((t / (2 * v)) * Z X)} :=
    fun X hX ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hX hl_nn)
  have hmarkov :
      Real.exp ((t / (2 * v)) * t) * P.real {X | t ≤ Z X} ≤
        ∫ X, Real.exp ((t / (2 * v)) * Z X) ∂P :=
    (mul_le_mul_of_nonneg_left (measureReal_mono (μ := P) hsub)
      (Real.exp_pos _).le).trans
      (mul_meas_ge_le_integral_of_nonneg
        (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) hint _)
  have hle :
      P.real {X | t ≤ Z X} ≤ Real.exp (v * (t / (2 * v)) ^ 2 - (t / (2 * v)) * t) := by
    rw [Real.exp_sub]
    exact (le_div_iff₀' (Real.exp_pos _)).mpr (hmarkov.trans hmgf)
  refine hle.trans (Real.exp_le_exp.mpr ?_)
  have hexp_eq : v * (t / (2 * v)) ^ 2 - (t / (2 * v)) * t = -(t ^ 2) / (4 * v) := by
    field_simp [hv.ne']; ring
  rw [hexp_eq, neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) hV

/-- General-domain independent Doob-martingale exponential-moment bound for
`facilityLocationCostIn D` under arbitrary independent probability measures `μ` a.e. supported
on `D ⊆ ℝ^d` (Remarks lines 263–265 and 351–359). -/
theorem integral_exp_mul_facilityLocationCostIn_sub_expectation_le_indep {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (n : ℕ)
    (μ : Fin n → Measure (EuclideanSpace ℝ (Fin d))) [∀ i, IsProbabilityMeasure (μ i)]
    (hsupp : ∀ i, ∀ᵐ p ∂μ i, p ∈ D) (φ : ℕ → ℝ)
    (hφ : ∀ (r s : ℕ) (hrs : r + (s + 1) = n) {p : EuclideanSpace ℝ (Fin d)}, p ∈ D →
      ∫ W, pointRadius (Fin.cons p W) p
        ∂Measure.pi (fun j : Fin s ↦ μ ⟨r + 1 + j.1, by omega⟩) ≤ φ s)
    (t : ℝ) :
    ∫ X, Real.exp (t * (facilityLocationCostIn D X -
      ∫ X', facilityLocationCostIn D X' ∂Measure.pi μ)) ∂Measure.pi μ ≤
      Real.exp ((19 ^ 2 / 8 : ℝ) * t ^ 2 * ∑ s ∈ Finset.range n, (φ s) ^ 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hconst : ∀ Y Y' : Fin 0 → EuclideanSpace ℝ (Fin d),
        facilityLocationCostIn D Y = facilityLocationCostIn D Y' :=
      fun Y Y' ↦ congrArg (facilityLocationCostIn D) (Subsingleton.elim Y Y')
    have hint : ∫ Y', facilityLocationCostIn D Y' ∂Measure.pi μ =
        facilityLocationCostIn D Fin.elim0 := by
      have : (fun Y' : Fin 0 → EuclideanSpace ℝ (Fin d) ↦ facilityLocationCostIn D Y') =
          fun _ ↦ facilityLocationCostIn D Fin.elim0 := funext fun Y' ↦ hconst Y' Fin.elim0
      rw [this, integral_const, probReal_univ, one_smul]
    have hfun :
        (fun Y : Fin 0 → EuclideanSpace ℝ (Fin d) ↦
          Real.exp (t * (facilityLocationCostIn D Y -
            ∫ Y', facilityLocationCostIn D Y' ∂Measure.pi μ))) = fun _ ↦ 1 := by
      funext Y; rw [hint, hconst Y Fin.elim0, sub_self, mul_zero, Real.exp_zero]
    rw [hfun, integral_const, probReal_univ, one_smul, Finset.sum_range_zero, mul_zero,
      Real.exp_zero]
  · have hD : D.Nonempty := nonempty_of_ae_mem_in (hsupp ⟨0, hn⟩)
    have hF_meas : Measurable (facilityLocationCostIn D (n := n)) :=
      measurable_facilityLocationCostIn hD n
    have hF_bdd : ∀ Y, (∀ i, Y i ∈ D) → |facilityLocationCostIn D Y| ≤ (n : ℝ) + 1 :=
      fun Y hY ↦ by
        rw [abs_of_nonneg (facilityLocationCostIn_nonneg D Y)]
        exact facilityLocationCostIn_le_add_one hD hY
    have hosc := prefix_osc_of_pointRadius_diff μ hsupp hF_meas hF_bdd
      (fun j Y hY y' hy' ↦ facilityLocationCostIn_sub_update_le hY j hy') φ hφ
    refine (integral_exp_mul_sub_integral_le_of_prefix_osc hD n μ hsupp hF_meas hF_bdd
      (fun s ↦ 19 * φ s) hosc t).trans_eq ?_
    congr 1
    have hsum_sq : ∑ s ∈ Finset.range n, (19 * φ s) ^ 2 =
        19 ^ 2 * ∑ s ∈ Finset.range n, (φ s) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hsum_sq]; ring

private lemma integrable_exp_mul_facilityLocationCostIn_sub_expectation_indep {d n : ℕ} (hn : 0 < n)
    {D : Set (EuclideanSpace ℝ (Fin d))}
    (μ : Fin n → Measure (EuclideanSpace ℝ (Fin d))) [∀ i, IsProbabilityMeasure (μ i)]
    (hsupp : ∀ i, ∀ᵐ p ∂μ i, p ∈ D) (t : ℝ) :
    Integrable
      (fun X ↦ Real.exp (t * (facilityLocationCostIn D X -
        ∫ X', facilityLocationCostIn D X' ∂Measure.pi μ)))
      (Measure.pi μ) := by
  have hD : D.Nonempty := nonempty_of_ae_mem_in (hsupp ⟨0, hn⟩)
  set B : ℝ := (n : ℝ) + 1
  set μbar : ℝ := ∫ X', facilityLocationCostIn D X' ∂Measure.pi μ
  have hmeas : Measurable
      (fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦
        Real.exp (t * (facilityLocationCostIn D X - μbar))) := by
    have := measurable_facilityLocationCostIn hD n; fun_prop
  refine Integrable.of_bound hmeas.aestronglyMeasurable (Real.exp (|t| * (B + |μbar|))) ?_
  filter_upwards [ae_forall_mem_pi_in μ hsupp] with X hX
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.mpr ?_
  have hFX_le : |facilityLocationCostIn D X| ≤ B := by
    rw [abs_of_nonneg (facilityLocationCostIn_nonneg D X)]
    exact facilityLocationCostIn_le_add_one hD hX
  have hdiff_le : |facilityLocationCostIn D X - μbar| ≤ B + |μbar| := by
    have htri := abs_sub (facilityLocationCostIn D X) μbar; linarith
  calc t * (facilityLocationCostIn D X - μbar)
      ≤ |t * (facilityLocationCostIn D X - μbar)| := le_abs_self _
    _ = |t| * |facilityLocationCostIn D X - μbar| := abs_mul t _
    _ ≤ |t| * (B + |μbar|) := mul_le_mul_of_nonneg_left hdiff_le (abs_nonneg t)

/-- General-domain independent upper-tail strong concentration bound (lines 351–359). -/
theorem strong_concentration_general_domain_indep_upper_tail {d n : ℕ} (hn : 0 < n)
    {D : Set (EuclideanSpace ℝ (Fin d))}
    (μ : Fin n → Measure (EuclideanSpace ℝ (Fin d))) [∀ i, IsProbabilityMeasure (μ i)]
    (hsupp : ∀ i, ∀ᵐ p ∂μ i, p ∈ D) (φ : ℕ → ℝ)
    (hφ : ∀ (r s : ℕ) (hrs : r + (s + 1) = n) {p : EuclideanSpace ℝ (Fin d)}, p ∈ D →
      ∫ W, pointRadius (Fin.cons p W) p
        ∂Measure.pi (fun j : Fin s ↦ μ ⟨r + 1 + j.1, by omega⟩) ≤ φ s)
    {V t : ℝ} (hV_pos : 0 < V) (hV : ∑ s ∈ Finset.range n, (φ s) ^ 2 ≤ V) (ht : 0 ≤ t) :
    (Measure.pi μ).real
      {X | t ≤ facilityLocationCostIn D X - ∫ X', facilityLocationCostIn D X' ∂Measure.pi μ} ≤
      Real.exp (-(t ^ 2) / ((19 ^ 2 / 2 : ℝ) * V)) := by
  set v : ℝ := (19 ^ 2 / 8 : ℝ) * V
  have hv_pos : 0 < v := by positivity
  refine subgaussian_chernoff_tail_le (Measure.pi μ) hv_pos (by dsimp only [v]; linarith) ht
    (integrable_exp_mul_facilityLocationCostIn_sub_expectation_indep hn μ hsupp _) ?_
  refine (integral_exp_mul_facilityLocationCostIn_sub_expectation_le_indep n μ hsupp φ hφ
    _).trans (Real.exp_le_exp.mpr ?_)
  have hcoeff_nn : 0 ≤ (19 ^ 2 / 8 : ℝ) * (t / (2 * v)) ^ 2 := by positivity
  calc (19 ^ 2 / 8 : ℝ) * (t / (2 * v)) ^ 2 * ∑ s ∈ Finset.range n, (φ s) ^ 2
      ≤ (19 ^ 2 / 8 : ℝ) * (t / (2 * v)) ^ 2 * V := mul_le_mul_of_nonneg_left hV hcoeff_nn
    _ = v * (t / (2 * v)) ^ 2 := by dsimp only [v]; ring

/-- General-domain independent lower-tail strong concentration bound (lines 351–359). -/
theorem strong_concentration_general_domain_indep_lower_tail {d n : ℕ} (hn : 0 < n)
    {D : Set (EuclideanSpace ℝ (Fin d))}
    (μ : Fin n → Measure (EuclideanSpace ℝ (Fin d))) [∀ i, IsProbabilityMeasure (μ i)]
    (hsupp : ∀ i, ∀ᵐ p ∂μ i, p ∈ D) (φ : ℕ → ℝ)
    (hφ : ∀ (r s : ℕ) (hrs : r + (s + 1) = n) {p : EuclideanSpace ℝ (Fin d)}, p ∈ D →
      ∫ W, pointRadius (Fin.cons p W) p
        ∂Measure.pi (fun j : Fin s ↦ μ ⟨r + 1 + j.1, by omega⟩) ≤ φ s)
    {V t : ℝ} (hV_pos : 0 < V) (hV : ∑ s ∈ Finset.range n, (φ s) ^ 2 ≤ V) (ht : 0 ≤ t) :
    (Measure.pi μ).real
      {X | t ≤ (∫ X', facilityLocationCostIn D X' ∂Measure.pi μ) - facilityLocationCostIn D X} ≤
      Real.exp (-(t ^ 2) / ((19 ^ 2 / 2 : ℝ) * V)) := by
  set μbar : ℝ := ∫ X', facilityLocationCostIn D X' ∂Measure.pi μ
  set v : ℝ := (19 ^ 2 / 8 : ℝ) * V
  have hv_pos : 0 < v := by positivity
  refine subgaussian_chernoff_tail_le (Measure.pi μ) hv_pos (by dsimp only [v]; linarith) ht ?_ ?_
  · refine (integrable_exp_mul_facilityLocationCostIn_sub_expectation_indep hn μ hsupp
      (-(t / (2 * v)))).congr (ae_of_all _ fun X ↦ ?_)
    dsimp only [μbar]; congr 1; ring
  · have hEq :
        (fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦
          Real.exp ((t / (2 * v)) * (μbar - facilityLocationCostIn D X))) =
        (fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦
          Real.exp ((-(t / (2 * v))) * (facilityLocationCostIn D X - μbar))) := by
      funext X; congr 1; ring
    rw [hEq]
    refine (integral_exp_mul_facilityLocationCostIn_sub_expectation_le_indep n μ hsupp φ hφ
      _).trans (Real.exp_le_exp.mpr ?_)
    have hcoeff_nn : 0 ≤ (19 ^ 2 / 8 : ℝ) * (-(t / (2 * v))) ^ 2 := by positivity
    calc (19 ^ 2 / 8 : ℝ) * (-(t / (2 * v))) ^ 2 * ∑ s ∈ Finset.range n, (φ s) ^ 2
        ≤ (19 ^ 2 / 8 : ℝ) * (-(t / (2 * v))) ^ 2 * V := mul_le_mul_of_nonneg_left hV hcoeff_nn
      _ = v * (t / (2 * v)) ^ 2 := by dsimp only [v]; ring

/-- General-domain independent two-sided strong concentration around the expectation
(lines 351–359): for any domain `D ⊆ ℝ^d`, independent probability measures `μ` a.e. supported
on `D`, conditional expected-radius envelope `φ` with $\sum_{s < n} \varphi(s)^2 \le V$ (`V > 0`),
and $t \ge 0$, $\Pr(|C_n - \mathbb{E}[C_n]| \ge t) \le 2 \exp(-t^2 / ((19^2 / 2) V))$. -/
theorem strong_concentration_general_domain_indep {d n : ℕ} (hn : 0 < n)
    {D : Set (EuclideanSpace ℝ (Fin d))}
    (μ : Fin n → Measure (EuclideanSpace ℝ (Fin d))) [∀ i, IsProbabilityMeasure (μ i)]
    (hsupp : ∀ i, ∀ᵐ p ∂μ i, p ∈ D) (φ : ℕ → ℝ)
    (hφ : ∀ (r s : ℕ) (hrs : r + (s + 1) = n) {p : EuclideanSpace ℝ (Fin d)}, p ∈ D →
      ∫ W, pointRadius (Fin.cons p W) p
        ∂Measure.pi (fun j : Fin s ↦ μ ⟨r + 1 + j.1, by omega⟩) ≤ φ s)
    {V t : ℝ} (hV_pos : 0 < V) (hV : ∑ s ∈ Finset.range n, (φ s) ^ 2 ≤ V) (ht : 0 ≤ t) :
    (Measure.pi μ).real
      {X | t ≤ |facilityLocationCostIn D X - ∫ X', facilityLocationCostIn D X' ∂Measure.pi μ|} ≤
      2 * Real.exp (-(t ^ 2) / ((19 ^ 2 / 2 : ℝ) * V)) := by
  set μbar : ℝ := ∫ X', facilityLocationCostIn D X' ∂Measure.pi μ
  have hsub : {X : Fin n → EuclideanSpace ℝ (Fin d) | t ≤ |facilityLocationCostIn D X - μbar|} ⊆
      {X | t ≤ facilityLocationCostIn D X - μbar} ∪
        {X | t ≤ μbar - facilityLocationCostIn D X} := by
    intro X hX
    rcases le_abs.mp (show t ≤ |facilityLocationCostIn D X - μbar| from hX) with h | h
    · exact Or.inl h
    · exact Or.inr (show t ≤ μbar - facilityLocationCostIn D X by linarith)
  have hunion := (measureReal_mono (μ := Measure.pi μ) hsub).trans (measureReal_union_le _ _)
  have hup := strong_concentration_general_domain_indep_upper_tail hn μ hsupp φ hφ hV_pos hV ht
  have hlo := strong_concentration_general_domain_indep_lower_tail hn μ hsupp φ hφ hV_pos hV ht
  linarith

/-- General-domain i.i.d. Doob-martingale exponential-moment bound for `facilityLocationCostIn D`
under any probability measure `ν` a.e. supported on `D ⊆ ℝ^d` (lines 263–265, 355–359). -/
theorem integral_exp_mul_facilityLocationCostIn_sub_expectation_le_iid {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    (hsupp : ∀ᵐ p ∂ν, p ∈ D) (φ : ℕ → ℝ)
    (hφ : ∀ (m : ℕ) {p : EuclideanSpace ℝ (Fin d)}, p ∈ D →
      ∫ W, pointRadius (Fin.cons p W) p ∂Measure.pi (fun _ : Fin m ↦ ν) ≤ φ m)
    (n : ℕ) (t : ℝ) :
    ∫ X, Real.exp (t * (facilityLocationCostIn D X -
      ∫ X', facilityLocationCostIn D X' ∂Measure.pi (fun _ : Fin n ↦ ν)))
        ∂Measure.pi (fun _ : Fin n ↦ ν) ≤
      Real.exp ((19 ^ 2 / 8 : ℝ) * t ^ 2 * ∑ i ∈ Finset.range n, (φ i) ^ 2) :=
  integral_exp_mul_facilityLocationCostIn_sub_expectation_le_indep n (fun _ ↦ ν) (fun _ ↦ hsupp)
    φ (fun _ s _ _ hp ↦ hφ s hp) t

/-- General-domain i.i.d. upper-tail strong concentration bound (lines 263–265, 355–359). -/
theorem strong_concentration_general_domain_iid_upper_tail {d n : ℕ} (hn : 0 < n)
    {D : Set (EuclideanSpace ℝ (Fin d))}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    (hsupp : ∀ᵐ p ∂ν, p ∈ D) (φ : ℕ → ℝ)
    (hφ : ∀ (m : ℕ) {p : EuclideanSpace ℝ (Fin d)}, p ∈ D →
      ∫ W, pointRadius (Fin.cons p W) p ∂Measure.pi (fun _ : Fin m ↦ ν) ≤ φ m)
    {V t : ℝ} (hV_pos : 0 < V) (hV : ∑ i ∈ Finset.range n, (φ i) ^ 2 ≤ V) (ht : 0 ≤ t) :
    (Measure.pi (fun _ : Fin n ↦ ν)).real
      {X | t ≤ facilityLocationCostIn D X -
        ∫ X', facilityLocationCostIn D X' ∂Measure.pi (fun _ : Fin n ↦ ν)} ≤
      Real.exp (-(t ^ 2) / ((19 ^ 2 / 2 : ℝ) * V)) :=
  strong_concentration_general_domain_indep_upper_tail hn (fun _ ↦ ν) (fun _ ↦ hsupp)
    φ (fun _ s _ _ hp ↦ hφ s hp) hV_pos hV ht

/-- General-domain i.i.d. lower-tail strong concentration bound (lines 263–265, 355–359). -/
theorem strong_concentration_general_domain_iid_lower_tail {d n : ℕ} (hn : 0 < n)
    {D : Set (EuclideanSpace ℝ (Fin d))}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    (hsupp : ∀ᵐ p ∂ν, p ∈ D) (φ : ℕ → ℝ)
    (hφ : ∀ (m : ℕ) {p : EuclideanSpace ℝ (Fin d)}, p ∈ D →
      ∫ W, pointRadius (Fin.cons p W) p ∂Measure.pi (fun _ : Fin m ↦ ν) ≤ φ m)
    {V t : ℝ} (hV_pos : 0 < V) (hV : ∑ i ∈ Finset.range n, (φ i) ^ 2 ≤ V) (ht : 0 ≤ t) :
    (Measure.pi (fun _ : Fin n ↦ ν)).real
      {X | t ≤ (∫ X', facilityLocationCostIn D X' ∂Measure.pi (fun _ : Fin n ↦ ν)) -
        facilityLocationCostIn D X} ≤
      Real.exp (-(t ^ 2) / ((19 ^ 2 / 2 : ℝ) * V)) :=
  strong_concentration_general_domain_indep_lower_tail hn (fun _ ↦ ν) (fun _ ↦ hsupp)
    φ (fun _ s _ _ hp ↦ hφ s hp) hV_pos hV ht

/-- General-domain i.i.d. two-sided strong concentration around the expectation
(lines 263–265, 355–359). -/
theorem strong_concentration_general_domain_iid {d n : ℕ} (hn : 0 < n)
    {D : Set (EuclideanSpace ℝ (Fin d))}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    (hsupp : ∀ᵐ p ∂ν, p ∈ D) (φ : ℕ → ℝ)
    (hφ : ∀ (m : ℕ) {p : EuclideanSpace ℝ (Fin d)}, p ∈ D →
      ∫ W, pointRadius (Fin.cons p W) p ∂Measure.pi (fun _ : Fin m ↦ ν) ≤ φ m)
    {V t : ℝ} (hV_pos : 0 < V) (hV : ∑ i ∈ Finset.range n, (φ i) ^ 2 ≤ V) (ht : 0 ≤ t) :
    (Measure.pi (fun _ : Fin n ↦ ν)).real
      {X | t ≤ |facilityLocationCostIn D X -
        ∫ X', facilityLocationCostIn D X' ∂Measure.pi (fun _ : Fin n ↦ ν)|} ≤
      2 * Real.exp (-(t ^ 2) / ((19 ^ 2 / 2 : ℝ) * V)) :=
  strong_concentration_general_domain_indep hn (fun _ ↦ ν) (fun _ ↦ hsupp)
    φ (fun _ s _ _ hp ↦ hφ s hp) hV_pos hV ht

/-- Inductive Doob-martingale exponential-moment bound for arbitrary i.i.d. distributions `ν`
supported on `[0, 1]^2` (Remarks lines 263–265 and 351–359): if `φ : ℕ → ℝ` bounds the
conditional expected radius `∫ W, pointRadius (Fin.cons p W) p ∂ν^{⊗m} ≤ φ m` for every
`p ∈ unitSquare`, and `F` satisfies the single-coordinate local-radius increment bound
$F(Y) - F(\mathrm{update}\ Y\ j\ y') \le 19 r_{Y_j}(Y)$ on $[0, 1]^2$, then
$\mathbb{E}[\exp(t (F - \mathbb{E}[F]))] \le
  \exp\left(\frac{19^2}{8} t^2 \sum_{i < m} \varphi(i)^2\right)$. -/
theorem integral_exp_mul_sub_integral_le_of_pointRadius_diff_iid
    (ν : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure ν]
    (hsupp : ∀ᵐ p ∂ν, p ∈ unitSquare) (φ : ℕ → ℝ)
    (hφ : ∀ (m : ℕ) {p : EuclideanSpace ℝ (Fin 2)}, p ∈ unitSquare →
      ∫ W, pointRadius (Fin.cons p W) p ∂Measure.pi (fun _ : Fin m ↦ ν) ≤ φ m) :
    ∀ (m : ℕ) {F : (Fin m → EuclideanSpace ℝ (Fin 2)) → ℝ} {B : ℝ},
      Measurable F →
      (∀ Y, |F Y| ≤ B) →
      (∀ (j : Fin m) (Y : Fin m → EuclideanSpace ℝ (Fin 2)),
        (∀ i, Y i ∈ unitSquare) → ∀ y' ∈ unitSquare,
        F Y - F (Function.update Y j y') ≤ 19 * pointRadius Y (Y j)) →
      ∀ t : ℝ,
        ∫ Y, Real.exp (t * (F Y - ∫ Y', F Y' ∂Measure.pi (fun _ : Fin m ↦ ν)))
            ∂Measure.pi (fun _ : Fin m ↦ ν) ≤
          Real.exp ((19 ^ 2 / 8 : ℝ) * t ^ 2 * ∑ i ∈ Finset.range m, (φ i) ^ 2) := by
  intro m F B hF_meas hF_bdd hF_diff t
  have hosc := prefix_osc_of_pointRadius_diff (fun _ : Fin m ↦ ν) (fun _ ↦ hsupp) hF_meas
    (fun Y _ ↦ hF_bdd Y) hF_diff φ (fun _ s _ _ hp ↦ hφ s hp)
  refine (integral_exp_mul_sub_integral_le_of_prefix_osc_iid unitSquare_nonempty ν hsupp m
    hF_meas (fun Y _ ↦ hF_bdd Y) (fun s ↦ 19 * φ s) hosc t).trans_eq ?_
  congr 1
  have hsum_sq : ∑ s ∈ Finset.range m, (19 * φ s) ^ 2 =
      19 ^ 2 * ∑ s ∈ Finset.range m, (φ s) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hsum_sq]; ring

/-- Sub-Gaussian exponential-moment bound for `facilityLocationCost` under any i.i.d. probability
measure `ν` supported on $[0, 1]^2$ with conditional expected-radius envelope `φ`
(Remarks lines 263–265 and 355–359). -/
theorem integral_exp_mul_facilityLocationCost_sub_expectation_le_iid
    (ν : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure ν]
    (hsupp : ∀ᵐ p ∂ν, p ∈ unitSquare) (φ : ℕ → ℝ)
    (hφ : ∀ (m : ℕ) {p : EuclideanSpace ℝ (Fin 2)}, p ∈ unitSquare →
      ∫ W, pointRadius (Fin.cons p W) p ∂Measure.pi (fun _ : Fin m ↦ ν) ≤ φ m)
    (n : ℕ) (t : ℝ) :
    ∫ X, Real.exp (t * (facilityLocationCost X -
      ∫ X', facilityLocationCost X' ∂Measure.pi (fun _ : Fin n ↦ ν)))
        ∂Measure.pi (fun _ : Fin n ↦ ν) ≤
      Real.exp ((19 ^ 2 / 8 : ℝ) * t ^ 2 * ∑ i ∈ Finset.range n, (φ i) ^ 2) := by
  simp_rw [facilityLocationCost_eq_in]
  exact integral_exp_mul_facilityLocationCostIn_sub_expectation_le_iid ν hsupp φ hφ n t

/-- General-distribution i.i.d. upper-tail strong concentration bound on $[0, 1]^2$:
$\Pr(C_n - \mathbb{E}[C_n] \ge t) \le \exp(-t^2 / ((19^2 / 2) V))$. -/
theorem strong_concentration_general_iid_upper_tail {n : ℕ} (hn : 0 < n)
    (ν : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure ν]
    (hsupp : ∀ᵐ p ∂ν, p ∈ unitSquare) (φ : ℕ → ℝ)
    (hφ : ∀ (m : ℕ) {p : EuclideanSpace ℝ (Fin 2)}, p ∈ unitSquare →
      ∫ W, pointRadius (Fin.cons p W) p ∂Measure.pi (fun _ : Fin m ↦ ν) ≤ φ m)
    {V t : ℝ} (hV_pos : 0 < V) (hV : ∑ i ∈ Finset.range n, (φ i) ^ 2 ≤ V) (ht : 0 ≤ t) :
    (Measure.pi (fun _ : Fin n ↦ ν)).real
      {X | t ≤ facilityLocationCost X -
        ∫ X', facilityLocationCost X' ∂Measure.pi (fun _ : Fin n ↦ ν)} ≤
      Real.exp (-(t ^ 2) / ((19 ^ 2 / 2 : ℝ) * V)) := by
  simp_rw [facilityLocationCost_eq_in]
  exact strong_concentration_general_domain_iid_upper_tail hn ν hsupp φ hφ hV_pos hV ht

/-- General-distribution i.i.d. lower-tail strong concentration bound on $[0, 1]^2$:
$\Pr(C_n - \mathbb{E}[C_n] \le -t) \le \exp(-t^2 / ((19^2 / 2) V))$. -/
theorem strong_concentration_general_iid_lower_tail {n : ℕ} (hn : 0 < n)
    (ν : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure ν]
    (hsupp : ∀ᵐ p ∂ν, p ∈ unitSquare) (φ : ℕ → ℝ)
    (hφ : ∀ (m : ℕ) {p : EuclideanSpace ℝ (Fin 2)}, p ∈ unitSquare →
      ∫ W, pointRadius (Fin.cons p W) p ∂Measure.pi (fun _ : Fin m ↦ ν) ≤ φ m)
    {V t : ℝ} (hV_pos : 0 < V) (hV : ∑ i ∈ Finset.range n, (φ i) ^ 2 ≤ V) (ht : 0 ≤ t) :
    (Measure.pi (fun _ : Fin n ↦ ν)).real
      {X | t ≤ (∫ X', facilityLocationCost X' ∂Measure.pi (fun _ : Fin n ↦ ν)) -
        facilityLocationCost X} ≤
      Real.exp (-(t ^ 2) / ((19 ^ 2 / 2 : ℝ) * V)) := by
  simp_rw [facilityLocationCost_eq_in]
  exact strong_concentration_general_domain_iid_lower_tail hn ν hsupp φ hφ hV_pos hV ht

/-- General-distribution i.i.d. two-sided strong concentration around the expectation on $[0, 1]^2$:
$\Pr(|C_n - \mathbb{E}[C_n]| \ge t) \le 2 \exp(-t^2 / ((19^2 / 2) V))$. -/
theorem strong_concentration_general_iid {n : ℕ} (hn : 0 < n)
    (ν : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure ν]
    (hsupp : ∀ᵐ p ∂ν, p ∈ unitSquare) (φ : ℕ → ℝ)
    (hφ : ∀ (m : ℕ) {p : EuclideanSpace ℝ (Fin 2)}, p ∈ unitSquare →
      ∫ W, pointRadius (Fin.cons p W) p ∂Measure.pi (fun _ : Fin m ↦ ν) ≤ φ m)
    {V t : ℝ} (hV_pos : 0 < V) (hV : ∑ i ∈ Finset.range n, (φ i) ^ 2 ≤ V) (ht : 0 ≤ t) :
    (Measure.pi (fun _ : Fin n ↦ ν)).real
      {X | t ≤ |facilityLocationCost X -
        ∫ X', facilityLocationCost X' ∂Measure.pi (fun _ : Fin n ↦ ν)|} ≤
      2 * Real.exp (-(t ^ 2) / ((19 ^ 2 / 2 : ℝ) * V)) := by
  simp_rw [facilityLocationCost_eq_in]
  exact strong_concentration_general_domain_iid hn ν hsupp φ hφ hV_pos hV ht

end GeneralAndUnitSquareStrongConcentration

end Papers.arxiv_2012_04488
