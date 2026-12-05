module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Avrachenkov, Andrei Bobu,
   Maximilien Dreveton, "Higher-Order Spectral Clustering for Geometric Graphs",
   arXiv:2009.11353 (accepted author version, Journal of Fourier Analysis and Applications 27:22,
   2021), https://arxiv.org/abs/2009.11353, DOI:
   https://doi.org/10.1007/s00041-021-09825-2. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2009_11353.FourierTorus
public import PaperLib.Analysis.SpecialFunctions.ComplexSinc
public import Mathlib.MeasureTheory.Measure.Prod

import all Papers.arxiv_2009_11353.Defs
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Zero Lebesgue Measure of Bad Parameters in the Geometric Block Model

Formalizes Proposition 2 (`cor:gap_between_good_eigenvaue_and_others` in
`hosc_main_text_modified_after_reviews.tex:361-424`) of `arXiv:2009.11353`: for the
`d`-dimensional Geometric Block Model (`0 < d`) with radius parameters `0 < r_out < r_in < 1 / 2`,
the sets `ℬ⁺` and `ℬ⁻` of parameter pairs `(r_in, r_out)` violating the spectral isolation
conditions (9) and (10) have two-dimensional Lebesgue measure zero, and hence their union
`ℬ = ℬ⁺ ∪ ℬ⁻` has Lebesgue measure zero.

## Main definitions

* `Papers.arxiv_2009_11353.gbmBadSetPlus`: parameter pairs `(r_in, r_out)` with
  `0 < r_out < r_in < 1 / 2` violating `IsolationCondMeanSum`.
* `Papers.arxiv_2009_11353.gbmBadSetMinus`: parameter pairs `(r_in, r_out)` with
  `0 < r_out < r_in < 1 / 2` violating `IsolationCondMeanDiff`.
* `Papers.arxiv_2009_11353.gbmBadSet`: union `ℬ⁺ ∪ ℬ⁻` of bad GBM parameter pairs.
* `Papers.arxiv_2009_11353.gbmPlusPoly`, `Papers.arxiv_2009_11353.gbmMinusPoly`: entire
  complex extensions of the GBM Fourier mode functions `x^d (1 ± ∏_j Complex.sinc(2π k_j x))`.

## Main results

* `Papers.arxiv_2009_11353.gbmBadSetPlus_measure_zero`: `volume (gbmBadSetPlus d) = 0`.
* `Papers.arxiv_2009_11353.gbmBadSetMinus_measure_zero`: `volume (gbmBadSetMinus d) = 0`.
* `Papers.arxiv_2009_11353.gbmBadSet_measure_zero`: `volume (gbmBadSet d) = 0`.

## Source correspondence

* Proposition 2 (`cor:gap_between_good_eigenvaue_and_others`,
  `hosc_main_text_modified_after_reviews.tex:361-424`): `gbmBadSetPlus`, `gbmBadSetMinus`,
  `gbmBadSet`, `gbmBadSetPlus_measure_zero`, `gbmBadSetMinus_measure_zero`,
  `gbmBadSet_measure_zero`.
-/

public section

noncomputable section

open MeasureTheory Set Filter PaperLib
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2009_11353

open scoped Papers.arxiv_2009_11353

/-- Bad parameter pairs `(r_in, r_out)` with `0 < r_out < r_in < 1 / 2` where the mean-sum
spectral isolation condition (9) fails for the `d`-dimensional Geometric Block Model. -/
def gbmBadSetPlus (d : ℕ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < 1 / 2 ∧
    ¬ IsolationCondMeanSum (gbmConnectivity (d := d) p.1) (gbmConnectivity (d := d) p.2)}

/-- Bad parameter pairs `(r_in, r_out)` with `0 < r_out < r_in < 1 / 2` where the
mean-difference spectral isolation condition (10) fails for the `d`-dimensional Geometric Block
Model. -/
def gbmBadSetMinus (d : ℕ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < 1 / 2 ∧
    ¬ IsolationCondMeanDiff (gbmConnectivity (d := d) p.1) (gbmConnectivity (d := d) p.2)}

/-- Union `ℬ = ℬ⁺ ∪ ℬ⁻` of all bad parameter pairs `(r_in, r_out)` with
`0 < r_out < r_in < 1 / 2` for the `d`-dimensional Geometric Block Model. -/
@[expose] def gbmBadSet (d : ℕ) : Set (ℝ × ℝ) :=
  gbmBadSetPlus d ∪ gbmBadSetMinus d

theorem gbmBadSet_def (d : ℕ) :
    gbmBadSet d = gbmBadSetPlus d ∪ gbmBadSetMinus d := rfl

@[simp]
theorem mem_gbmBadSetPlus_iff {d : ℕ} {p : ℝ × ℝ} :
    p ∈ gbmBadSetPlus d ↔ 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < 1 / 2 ∧
      ¬ IsolationCondMeanSum (gbmConnectivity (d := d) p.1) (gbmConnectivity (d := d) p.2) :=
  Iff.rfl

@[simp]
theorem mem_gbmBadSetMinus_iff {d : ℕ} {p : ℝ × ℝ} :
    p ∈ gbmBadSetMinus d ↔ 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < 1 / 2 ∧
      ¬ IsolationCondMeanDiff (gbmConnectivity (d := d) p.1) (gbmConnectivity (d := d) p.2) :=
  Iff.rfl

@[simp]
theorem mem_gbmBadSet_iff {d : ℕ} {p : ℝ × ℝ} :
    p ∈ gbmBadSet d ↔ p ∈ gbmBadSetPlus d ∨ p ∈ gbmBadSetMinus d :=
  Iff.rfl

/-- Entire function `z ↦ z^d (1 + ∏_j Complex.sinc(2π k_j z))` in the GBM mode equation. -/
@[expose] def gbmPlusPoly {d : ℕ} (k : Fin d → ℤ) (z : ℂ) : ℂ :=
  z ^ d * (1 + ∏ j : Fin d, Complex.sinc (2 * Real.pi * (k j : ℂ) * z))

/-- Entire function `z ↦ z^d (1 - ∏_j Complex.sinc(2π k_j z))` in the GBM mode equation. -/
@[expose] def gbmMinusPoly {d : ℕ} (k : Fin d → ℤ) (z : ℂ) : ℂ :=
  z ^ d * (1 - ∏ j : Fin d, Complex.sinc (2 * Real.pi * (k j : ℂ) * z))

theorem gbmPlusPoly_def {d : ℕ} (k : Fin d → ℤ) :
    gbmPlusPoly k =
      fun z ↦ z ^ d * (1 + ∏ j : Fin d, Complex.sinc (2 * Real.pi * (k j : ℂ) * z)) := rfl

@[simp]
theorem gbmPlusPoly_apply {d : ℕ} (k : Fin d → ℤ) (z : ℂ) :
    gbmPlusPoly k z = z ^ d * (1 + ∏ j : Fin d, Complex.sinc (2 * Real.pi * (k j : ℂ) * z)) := rfl

theorem gbmMinusPoly_def {d : ℕ} (k : Fin d → ℤ) :
    gbmMinusPoly k =
      fun z ↦ z ^ d * (1 - ∏ j : Fin d, Complex.sinc (2 * Real.pi * (k j : ℂ) * z)) := rfl

@[simp]
theorem gbmMinusPoly_apply {d : ℕ} (k : Fin d → ℤ) (z : ℂ) :
    gbmMinusPoly k z = z ^ d * (1 - ∏ j : Fin d, Complex.sinc (2 * Real.pi * (k j : ℂ) * z)) := rfl

private lemma analyticOnNhd_gbmProd {d : ℕ} (k : Fin d → ℤ) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ ∏ j : Fin d, Complex.sinc (2 * Real.pi * (k j : ℂ) * z))
      Set.univ := by
  have hfactor : ∀ j : Fin d,
      AnalyticOnNhd ℂ (fun z : ℂ ↦ Complex.sinc (2 * Real.pi * (k j : ℂ) * z)) Set.univ := by
    intro j
    have hlin : AnalyticOnNhd ℂ (fun z : ℂ ↦ 2 * (Real.pi : ℂ) * (k j : ℂ) * z) Set.univ :=
      analyticOnNhd_const.mul analyticOnNhd_id
    exact AnalyticOnNhd.comp (fun z _ ↦ Complex.analyticAt_sinc z) hlin (Set.mapsTo_univ _ _)
  suffices h : ∀ s : Finset (Fin d),
      AnalyticOnNhd ℂ (fun z : ℂ ↦ ∏ j ∈ s, Complex.sinc (2 * Real.pi * (k j : ℂ) * z))
        Set.univ from
    h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
      simpa using (analyticOnNhd_const (𝕜 := ℂ) (v := (1 : ℂ)) (s := Set.univ))
  | @insert a s' ha ih =>
      have heq :
          (fun z : ℂ ↦ ∏ j ∈ insert a s', Complex.sinc (2 * Real.pi * (k j : ℂ) * z)) =
          fun z : ℂ ↦ Complex.sinc (2 * Real.pi * (k a : ℂ) * z) *
            ∏ j ∈ s', Complex.sinc (2 * Real.pi * (k j : ℂ) * z) := by
        funext z
        exact Finset.prod_insert ha
      rw [heq]
      exact (hfactor a).mul ih

theorem analyticOnNhd_gbmPlusPoly {d : ℕ} (k : Fin d → ℤ) :
    AnalyticOnNhd ℂ (gbmPlusPoly k) Set.univ := by
  rw [gbmPlusPoly_def]
  have hpow : AnalyticOnNhd ℂ (fun z : ℂ ↦ z ^ d) Set.univ :=
    (differentiable_id.pow d).differentiableOn.analyticOnNhd isOpen_univ
  exact hpow.mul (analyticOnNhd_const.add (analyticOnNhd_gbmProd k))

theorem analyticOnNhd_gbmMinusPoly {d : ℕ} (k : Fin d → ℤ) :
    AnalyticOnNhd ℂ (gbmMinusPoly k) Set.univ := by
  rw [gbmMinusPoly_def]
  have hpow : AnalyticOnNhd ℂ (fun z : ℂ ↦ z ^ d) Set.univ :=
    (differentiable_id.pow d).differentiableOn.analyticOnNhd isOpen_univ
  exact hpow.mul (analyticOnNhd_const.sub (analyticOnNhd_gbmProd k))

theorem continuous_gbmPlusPoly {d : ℕ} (k : Fin d → ℤ) : Continuous (gbmPlusPoly k) :=
  continuous_iff_continuousAt.mpr fun z ↦
    (analyticOnNhd_gbmPlusPoly k z (Set.mem_univ z)).continuousAt

theorem continuous_gbmMinusPoly {d : ℕ} (k : Fin d → ℤ) : Continuous (gbmMinusPoly k) :=
  continuous_iff_continuousAt.mpr fun z ↦
    (analyticOnNhd_gbmMinusPoly k z (Set.mem_univ z)).continuousAt

theorem gbmPlusPoly_ofReal {d : ℕ} (k : Fin d → ℤ) (x : ℝ) :
    gbmPlusPoly k (x : ℂ) =
      ((x ^ d * (1 + ∏ j : Fin d, Real.sinc (2 * Real.pi * (k j : ℝ) * x)) : ℝ) : ℂ) := by
  simp only [gbmPlusPoly_apply]
  have hprod : (∏ j : Fin d, Complex.sinc (2 * (Real.pi : ℂ) * (k j : ℂ) * (x : ℂ))) =
      ((∏ j : Fin d, Real.sinc (2 * Real.pi * (k j : ℝ) * x) : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have harg : 2 * (Real.pi : ℂ) * (k j : ℂ) * (x : ℂ) =
        ((2 * Real.pi * (k j : ℝ) * x : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg, Complex.sinc_ofReal]
  rw [hprod]
  push_cast
  ring

theorem gbmMinusPoly_ofReal {d : ℕ} (k : Fin d → ℤ) (x : ℝ) :
    gbmMinusPoly k (x : ℂ) =
      ((x ^ d * (1 - ∏ j : Fin d, Real.sinc (2 * Real.pi * (k j : ℝ) * x)) : ℝ) : ℂ) := by
  simp only [gbmMinusPoly_apply]
  have hprod : (∏ j : Fin d, Complex.sinc (2 * (Real.pi : ℂ) * (k j : ℂ) * (x : ℂ))) =
      ((∏ j : Fin d, Real.sinc (2 * Real.pi * (k j : ℝ) * x) : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have harg : 2 * (Real.pi : ℂ) * (k j : ℂ) * (x : ℂ) =
        ((2 * Real.pi * (k j : ℝ) * x : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg, Complex.sinc_ofReal]
  rw [hprod]
  push_cast
  ring

private lemma gbm_mode_sum_eq_iff {d : ℕ} {rIn rOut : ℝ}
    (hrOut0 : 0 < rOut) (hrOutIn : rOut < rIn) (hrInHalf : rIn < 1 / 2)
    (k : Fin d → ℤ) :
    torusFourierCoeff (gbmConnectivity (d := d) rIn) k +
        torusFourierCoeff (gbmConnectivity (d := d) rOut) k =
      edgeDensity (gbmConnectivity (d := d) rIn) -
        edgeDensity (gbmConnectivity (d := d) rOut) ↔
      gbmPlusPoly k (rOut : ℂ) = gbmMinusPoly k (rIn : ℂ) := by
  have hrIn0 : 0 < rIn := hrOut0.trans hrOutIn
  have hrOutHalf : rOut < 1 / 2 := hrOutIn.trans hrInHalf
  rw [gbm_fourierCoeff hrIn0 hrInHalf k, gbm_fourierCoeff hrOut0 hrOutHalf k,
    gbm_edgeDensity hrIn0 hrInHalf, gbm_edgeDensity hrOut0 hrOutHalf,
    gbmPlusPoly_ofReal, gbmMinusPoly_ofReal, Complex.ofReal_inj]
  have hpowIn : (2 * rIn) ^ d = (2 : ℝ) ^ d * rIn ^ d := mul_pow 2 rIn d
  have hpowOut : (2 * rOut) ^ d = (2 : ℝ) ^ d * rOut ^ d := mul_pow 2 rOut d
  rw [hpowIn, hpowOut]
  have h2ne : (2 : ℝ) ^ d ≠ 0 := pow_ne_zero d two_ne_zero
  constructor
  · intro h
    apply mul_left_cancel₀ h2ne
    linear_combination h
  · intro h
    have hmul :
        (2 : ℝ) ^ d * (rOut ^ d * (1 + ∏ j : Fin d, Real.sinc (2 * Real.pi * (k j : ℝ) * rOut))) =
          (2 : ℝ) ^ d *
            (rIn ^ d * (1 - ∏ j : Fin d, Real.sinc (2 * Real.pi * (k j : ℝ) * rIn))) :=
      congrArg ((2 : ℝ) ^ d * ·) h
    linear_combination hmul

private lemma gbm_mode_diff_eq_iff {d : ℕ} {rIn rOut : ℝ}
    (hrOut0 : 0 < rOut) (hrOutIn : rOut < rIn) (hrInHalf : rIn < 1 / 2)
    (k : Fin d → ℤ) :
    torusFourierCoeff (gbmConnectivity (d := d) rIn) k -
        torusFourierCoeff (gbmConnectivity (d := d) rOut) k =
      edgeDensity (gbmConnectivity (d := d) rIn) -
        edgeDensity (gbmConnectivity (d := d) rOut) ↔
      gbmMinusPoly k (rOut : ℂ) = gbmMinusPoly k (rIn : ℂ) := by
  have hrIn0 : 0 < rIn := hrOut0.trans hrOutIn
  have hrOutHalf : rOut < 1 / 2 := hrOutIn.trans hrInHalf
  rw [gbm_fourierCoeff hrIn0 hrInHalf k, gbm_fourierCoeff hrOut0 hrOutHalf k,
    gbm_edgeDensity hrIn0 hrInHalf, gbm_edgeDensity hrOut0 hrOutHalf,
    gbmMinusPoly_ofReal, gbmMinusPoly_ofReal, Complex.ofReal_inj]
  have hpowIn : (2 * rIn) ^ d = (2 : ℝ) ^ d * rIn ^ d := mul_pow 2 rIn d
  have hpowOut : (2 * rOut) ^ d = (2 : ℝ) ^ d * rOut ^ d := mul_pow 2 rOut d
  rw [hpowIn, hpowOut]
  have h2ne : (2 : ℝ) ^ d ≠ 0 := pow_ne_zero d two_ne_zero
  constructor
  · intro h
    apply mul_left_cancel₀ h2ne
    linear_combination h
  · intro h
    have hmul :
        (2 : ℝ) ^ d * (rOut ^ d * (1 - ∏ j : Fin d, Real.sinc (2 * Real.pi * (k j : ℝ) * rOut))) =
          (2 : ℝ) ^ d *
            (rIn ^ d * (1 - ∏ j : Fin d, Real.sinc (2 * Real.pi * (k j : ℝ) * rIn))) :=
      congrArg ((2 : ℝ) ^ d * ·) h
    linear_combination hmul

private lemma abs_sinc_le_inv_abs {y : ℝ} (hy : y ≠ 0) : |Real.sinc y| ≤ |y|⁻¹ := by
  rw [Real.sinc_of_ne_zero hy, abs_div, div_eq_mul_inv]
  exact (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one y)
    (inv_nonneg.mpr (abs_nonneg y))).trans_eq (one_mul _)

private lemma abs_prod_sinc_le_half {d : ℕ} {k : Fin d → ℤ} (hk : k ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : ℝ, R ≤ x →
      |∏ j : Fin d, Real.sinc (2 * Real.pi * (k j : ℝ) * x)| ≤ 1 / 2 := by
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin d, k j₀ ≠ 0 := Function.ne_iff.mp hk
  set a : ℝ := 2 * Real.pi * (k j₀ : ℝ)
  have ha : a ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hj₀)
  have ha_pos : 0 < |a| := abs_pos.mpr ha
  refine ⟨2 / |a|, div_pos two_pos ha_pos, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := lt_of_lt_of_le (div_pos two_pos ha_pos) hx
  have hax_ge : 2 ≤ |a * x| := by
    rw [abs_mul, abs_of_pos hx_pos]
    exact (div_le_iff₀' ha_pos).mp hx
  have hax_ne : a * x ≠ 0 := mul_ne_zero ha hx_pos.ne'
  have hj₀_bound : |Real.sinc (a * x)| ≤ 1 / 2 := by
    refine (abs_sinc_le_inv_abs hax_ne).trans ?_
    rw [one_div]
    exact inv_anti₀ two_pos hax_ge
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀), abs_mul]
  have hrest : |∏ j ∈ Finset.univ.erase j₀, Real.sinc (2 * Real.pi * (k j : ℝ) * x)| ≤ 1 := by
    rw [Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) (fun j _ ↦ Real.abs_sinc_le_one _)
  calc |Real.sinc (a * x)| * |∏ j ∈ Finset.univ.erase j₀, Real.sinc (2 * Real.pi * (k j : ℝ) * x)|
      ≤ (1 / 2) * 1 := mul_le_mul hj₀_bound hrest (abs_nonneg _) (by norm_num)
    _ = 1 / 2 := mul_one _

private lemma exists_real_gbmPlusPoly_ne {d : ℕ} (hd : 0 < d) (k : Fin d → ℤ) (c : ℂ) :
    ∃ x : ℝ, gbmPlusPoly k (x : ℂ) ≠ c := by
  by_cases hk : k = 0
  · subst hk
    set x : ℝ := max 1 (|c.re| + 1)
    have hx1 : 1 ≤ x := le_max_left _ _
    have hx_pow : x ≤ x ^ d := le_self_pow₀ hx1 hd.ne'
    refine ⟨x, fun h ↦ ?_⟩
    have hre := congrArg Complex.re h
    rw [gbmPlusPoly_ofReal, Complex.ofReal_re] at hre
    simp only [Pi.zero_apply, Int.cast_zero, mul_zero, zero_mul, Real.sinc_zero,
      Finset.prod_const_one] at hre
    have hc_le : c.re ≤ |c.re| := le_abs_self _
    have hx_gt : |c.re| < x := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    linarith
  · obtain ⟨R, hR0, hR⟩ := abs_prod_sinc_le_half hk
    set x : ℝ := max 1 (max R (2 * |c.re| + 1))
    have hx1 : 1 ≤ x := le_max_left _ _
    have hxR : R ≤ x := (le_max_left _ _).trans (le_max_right _ _)
    have hx_pow : x ≤ x ^ d := le_self_pow₀ hx1 hd.ne'
    have hxd_pos : 0 < x ^ d := lt_of_lt_of_le zero_lt_one (hx1.trans hx_pow)
    have hprod : |∏ j : Fin d, Real.sinc (2 * Real.pi * (k j : ℝ) * x)| ≤ 1 / 2 := hR x hxR
    have hfac : 1 / 2 ≤ 1 + ∏ j : Fin d, Real.sinc (2 * Real.pi * (k j : ℝ) * x) := by
      linarith [(abs_le.mp hprod).1]
    refine ⟨x, fun h ↦ ?_⟩
    have hre := congrArg Complex.re h
    rw [gbmPlusPoly_ofReal, Complex.ofReal_re] at hre
    have hmul_ge : x ^ d * (1 / 2) ≤
        x ^ d * (1 + ∏ j : Fin d, Real.sinc (2 * Real.pi * (k j : ℝ) * x)) :=
      mul_le_mul_of_nonneg_left hfac hxd_pos.le
    have hc_le : c.re ≤ |c.re| := le_abs_self _
    have hx_gt : 2 * |c.re| < x :=
      lt_of_lt_of_le (lt_add_one _) ((le_max_right _ _).trans (le_max_right _ _))
    linarith

private lemma exists_real_gbmMinusPoly_ne {d : ℕ} (hd : 0 < d) {k : Fin d → ℤ} (hk : k ≠ 0)
    (c : ℂ) : ∃ x : ℝ, gbmMinusPoly k (x : ℂ) ≠ c := by
  obtain ⟨R, hR0, hR⟩ := abs_prod_sinc_le_half hk
  set x : ℝ := max 1 (max R (2 * |c.re| + 1))
  have hx1 : 1 ≤ x := le_max_left _ _
  have hxR : R ≤ x := (le_max_left _ _).trans (le_max_right _ _)
  have hx_pow : x ≤ x ^ d := le_self_pow₀ hx1 hd.ne'
  have hxd_pos : 0 < x ^ d := lt_of_lt_of_le zero_lt_one (hx1.trans hx_pow)
  have hprod : |∏ j : Fin d, Real.sinc (2 * Real.pi * (k j : ℝ) * x)| ≤ 1 / 2 := hR x hxR
  have hfac : 1 / 2 ≤ 1 - ∏ j : Fin d, Real.sinc (2 * Real.pi * (k j : ℝ) * x) := by
    linarith [(abs_le.mp hprod).2]
  refine ⟨x, fun h ↦ ?_⟩
  have hre := congrArg Complex.re h
  rw [gbmMinusPoly_ofReal, Complex.ofReal_re] at hre
  have hmul_ge : x ^ d * (1 / 2) ≤
      x ^ d * (1 - ∏ j : Fin d, Real.sinc (2 * Real.pi * (k j : ℝ) * x)) :=
    mul_le_mul_of_nonneg_left hfac hxd_pos.le
  have hc_le : c.re ≤ |c.re| := le_abs_self _
  have hx_gt : 2 * |c.re| < x :=
    lt_of_lt_of_le (lt_add_one _) ((le_max_right _ _).trans (le_max_right _ _))
  linarith

private lemma countable_real_eq_const_of_analyticOnNhd {H : ℂ → ℂ}
    (hH : AnalyticOnNhd ℂ H Set.univ) {c : ℂ} (hne : ∃ z₁ : ℂ, H z₁ ≠ c) :
    {x : ℝ | H (x : ℂ) = c}.Countable := by
  set Z : Set ℝ := {x : ℝ | H (x : ℂ) = c}
  have hiso : ∀ u : Z, ∃ δ : ℝ, 0 < δ ∧ ∀ v : Z, v ≠ u → δ ≤ |v.1 - u.1| := by
    intro u
    have hnot_freq : ¬ (∃ᶠ x in 𝓝[≠] u.1, x ∈ Z) := by
      intro hfreqR
      have htend : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[≠] u.1) (𝓝[≠] (u.1 : ℂ)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact Complex.ofReal_injective.ne hx
      have hfreqC : ∃ᶠ z in 𝓝[≠] (u.1 : ℂ), H z = c :=
        htend.frequently hfreqR
      have heq : H = fun _ ↦ c :=
        hH.eq_of_frequently_eq analyticOnNhd_const hfreqC
      obtain ⟨z₁, hz₁⟩ := hne
      exact hz₁ (congrFun heq z₁)
    rw [Filter.not_frequently, Metric.nhdsWithin_basis_ball.eventually_iff] at hnot_freq
    obtain ⟨δ, hδpos, hδ⟩ := hnot_freq
    refine ⟨δ, hδpos, fun v hvu ↦ ?_⟩
    by_contra! hlt
    have hv_mem : v.1 ∈ Metric.ball u.1 δ ∩ ({u.1} : Set ℝ)ᶜ := by
      refine ⟨?_, Subtype.coe_ne_coe.mpr hvu⟩
      rwa [Metric.mem_ball, Real.dist_eq]
    exact hδ hv_mem v.2
  choose δ hδpos hδspec using hiso
  have hrat : ∀ u : Z, ∃ q : ℚ, u.1 < (q : ℝ) ∧ (q : ℝ) < u.1 + δ u :=
    fun u ↦ exists_rat_btwn (lt_add_of_pos_right u.1 (hδpos u))
  choose q hq1 hq2 using hrat
  have hinj : Function.Injective q := by
    intro u₁ u₂ hqeq
    by_contra hne_u
    rcases lt_trichotomy u₁.1 u₂.1 with hlt | heq_val | hgt
    · have h1 : (q u₂ : ℝ) < u₁.1 + δ u₁ := by rw [← hqeq]; exact hq2 u₁
      have h2 : u₂.1 < u₁.1 + δ u₁ := (hq1 u₂).trans h1
      have habs : |u₂.1 - u₁.1| < δ u₁ := by
        rw [abs_of_pos (sub_pos.mpr hlt)]
        linarith
      exact not_lt_of_ge (hδspec u₁ u₂ (Ne.symm hne_u)) habs
    · exact hne_u (Subtype.ext heq_val)
    · have h1 : (q u₁ : ℝ) < u₂.1 + δ u₂ := by rw [hqeq]; exact hq2 u₂
      have h2 : u₁.1 < u₂.1 + δ u₂ := (hq1 u₁).trans h1
      have habs : |u₁.1 - u₂.1| < δ u₂ := by
        rw [abs_of_pos (sub_pos.mpr hgt)]
        linarith
      exact not_lt_of_ge (hδspec u₂ u₁ hne_u) habs
  exact Set.countable_coe_iff.mp hinj.countable

private def badSlicePlus (d : ℕ) (k : Fin d → ℤ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < 1 / 2 ∧
    gbmPlusPoly k (p.2 : ℂ) = gbmMinusPoly k (p.1 : ℂ)}

private def badSliceMinus (d : ℕ) (k : Fin d → ℤ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < 1 / 2 ∧
    gbmMinusPoly k (p.2 : ℂ) = gbmMinusPoly k (p.1 : ℂ)}

private lemma measurableSet_badSlicePlus (d : ℕ) (k : Fin d → ℤ) :
    MeasurableSet (badSlicePlus d k) := by
  have h1 : MeasurableSet {p : ℝ × ℝ | 0 < p.2} :=
    (isOpen_lt continuous_const continuous_snd).measurableSet
  have h2 : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
    (isOpen_lt continuous_snd continuous_fst).measurableSet
  have h3 : MeasurableSet {p : ℝ × ℝ | p.1 < 1 / 2} :=
    (isOpen_lt continuous_fst continuous_const).measurableSet
  have h4 : MeasurableSet {p : ℝ × ℝ | gbmPlusPoly k (p.2 : ℂ) = gbmMinusPoly k (p.1 : ℂ)} :=
    (isClosed_eq ((continuous_gbmPlusPoly k).comp (Complex.continuous_ofReal.comp continuous_snd))
      ((continuous_gbmMinusPoly k).comp
        (Complex.continuous_ofReal.comp continuous_fst))).measurableSet
  exact h1.inter (h2.inter (h3.inter h4))

private lemma measurableSet_badSliceMinus (d : ℕ) (k : Fin d → ℤ) :
    MeasurableSet (badSliceMinus d k) := by
  have h1 : MeasurableSet {p : ℝ × ℝ | 0 < p.2} :=
    (isOpen_lt continuous_const continuous_snd).measurableSet
  have h2 : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
    (isOpen_lt continuous_snd continuous_fst).measurableSet
  have h3 : MeasurableSet {p : ℝ × ℝ | p.1 < 1 / 2} :=
    (isOpen_lt continuous_fst continuous_const).measurableSet
  have h4 : MeasurableSet {p : ℝ × ℝ | gbmMinusPoly k (p.2 : ℂ) = gbmMinusPoly k (p.1 : ℂ)} :=
    (isClosed_eq ((continuous_gbmMinusPoly k).comp (Complex.continuous_ofReal.comp continuous_snd))
      ((continuous_gbmMinusPoly k).comp
        (Complex.continuous_ofReal.comp continuous_fst))).measurableSet
  exact h1.inter (h2.inter (h3.inter h4))

private lemma volume_badSlicePlus_eq_zero {d : ℕ} (hd : 0 < d) (k : Fin d → ℤ) :
    volume (badSlicePlus d k) = 0 := by
  rw [Measure.volume_eq_prod, Measure.prod_apply (measurableSet_badSlicePlus d k)]
  have hfiber : ∀ rIn : ℝ, (volume : Measure ℝ) (Prod.mk rIn ⁻¹' badSlicePlus d k) = 0 := by
    intro rIn
    obtain ⟨x, hx⟩ := exists_real_gbmPlusPoly_ne hd k (gbmMinusPoly k (rIn : ℂ))
    have hcnt : {rOut : ℝ | gbmPlusPoly k (rOut : ℂ) = gbmMinusPoly k (rIn : ℂ)}.Countable :=
      countable_real_eq_const_of_analyticOnNhd (analyticOnNhd_gbmPlusPoly k) ⟨(x : ℂ), hx⟩
    exact measure_mono_null (fun rOut hrOut ↦ hrOut.2.2.2) (hcnt.measure_zero volume)
  simp_rw [hfiber]
  simp

private lemma volume_badSliceMinus_eq_zero {d : ℕ} (hd : 0 < d) {k : Fin d → ℤ} (hk : k ≠ 0) :
    volume (badSliceMinus d k) = 0 := by
  rw [Measure.volume_eq_prod, Measure.prod_apply (measurableSet_badSliceMinus d k)]
  have hfiber : ∀ rIn : ℝ, (volume : Measure ℝ) (Prod.mk rIn ⁻¹' badSliceMinus d k) = 0 := by
    intro rIn
    obtain ⟨x, hx⟩ := exists_real_gbmMinusPoly_ne hd hk (gbmMinusPoly k (rIn : ℂ))
    have hcnt : {rOut : ℝ | gbmMinusPoly k (rOut : ℂ) = gbmMinusPoly k (rIn : ℂ)}.Countable :=
      countable_real_eq_const_of_analyticOnNhd (analyticOnNhd_gbmMinusPoly k) ⟨(x : ℂ), hx⟩
    exact measure_mono_null (fun rOut hrOut ↦ hrOut.2.2.2) (hcnt.measure_zero volume)
  simp_rw [hfiber]
  simp

/-- Proposition 2 (`cor:gap_between_good_eigenvaue_and_others`, first part): for `0 < d`, the set
`ℬ⁺` of GBM radius pairs `(r_in, r_out)` with `0 < r_out < r_in < 1 / 2` where the mean-sum
isolation condition (9) fails has two-dimensional Lebesgue measure zero. -/
theorem gbmBadSetPlus_measure_zero {d : ℕ} (hd : 0 < d) :
    volume (gbmBadSetPlus d) = 0 := by
  have hsub : gbmBadSetPlus d ⊆ ⋃ k : Fin d → ℤ, badSlicePlus d k := by
    intro p hp
    rcases mem_gbmBadSetPlus_iff.mp hp with ⟨hp2, hp21, hp1, hnot⟩
    change ¬ (∀ k : Fin d → ℤ,
      torusFourierCoeff (gbmConnectivity (d := d) p.1) k +
        torusFourierCoeff (gbmConnectivity (d := d) p.2) k ≠
      edgeDensity (gbmConnectivity (d := d) p.1) -
        edgeDensity (gbmConnectivity (d := d) p.2)) at hnot
    push Not at hnot
    obtain ⟨k, hk⟩ := hnot
    exact Set.mem_iUnion.mpr
      ⟨k, hp2, hp21, hp1, (gbm_mode_sum_eq_iff hp2 hp21 hp1 k).mp hk⟩
  exact measure_mono_null hsub
    (measure_iUnion_null fun k ↦ volume_badSlicePlus_eq_zero hd k)

/-- Proposition 2 (`cor:gap_between_good_eigenvaue_and_others`, second part): for `0 < d`, the set
`ℬ⁻` of GBM radius pairs `(r_in, r_out)` with `0 < r_out < r_in < 1 / 2` where the mean-difference
isolation condition (10) fails has two-dimensional Lebesgue measure zero. -/
theorem gbmBadSetMinus_measure_zero {d : ℕ} (hd : 0 < d) :
    volume (gbmBadSetMinus d) = 0 := by
  have hsub : gbmBadSetMinus d ⊆ ⋃ k : {k : Fin d → ℤ // k ≠ 0}, badSliceMinus d k.1 := by
    intro p hp
    rcases mem_gbmBadSetMinus_iff.mp hp with ⟨hp2, hp21, hp1, hnot⟩
    change ¬ (∀ k : Fin d → ℤ, k ≠ 0 →
      torusFourierCoeff (gbmConnectivity (d := d) p.1) k -
        torusFourierCoeff (gbmConnectivity (d := d) p.2) k ≠
      edgeDensity (gbmConnectivity (d := d) p.1) -
        edgeDensity (gbmConnectivity (d := d) p.2)) at hnot
    push Not at hnot
    obtain ⟨k, hk0, hk⟩ := hnot
    exact Set.mem_iUnion.mpr
      ⟨⟨k, hk0⟩, hp2, hp21, hp1, (gbm_mode_diff_eq_iff hp2 hp21 hp1 k).mp hk⟩
  exact measure_mono_null hsub
    (measure_iUnion_null fun k ↦ volume_badSliceMinus_eq_zero hd k.2)

/-- Proposition 2 (`cor:gap_between_good_eigenvaue_and_others`, union): for `0 < d`, the set
`ℬ = ℬ⁺ ∪ ℬ⁻` of all bad GBM radius pairs `(r_in, r_out)` with `0 < r_out < r_in < 1 / 2` has
two-dimensional Lebesgue measure zero. -/
theorem gbmBadSet_measure_zero {d : ℕ} (hd : 0 < d) :
    volume (gbmBadSet d) = 0 := by
  rw [gbmBadSet_def]
  exact measure_union_null (gbmBadSetPlus_measure_zero hd) (gbmBadSetMinus_measure_zero hd)

end Papers.arxiv_2009_11353
