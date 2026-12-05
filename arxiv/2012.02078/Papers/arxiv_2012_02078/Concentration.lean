/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Green, Aled Walker, "Extremal problems
   for GCDs", arXiv:2012.02078, https://arxiv.org/abs/2012.02078, DOI:
   https://doi.org/10.1017/s0963548321000092. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SequenceSpace.DiagonalConcentration

import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Real

/-!
# Concentrated Measures on $\mathbb{Z}^2$ (Section 2 of `arXiv:2012.02078`)

This module specializes `SequenceSpace.diagonalConcentration_of_isProbabilityMeasure` and
`SequenceSpace.diagonalConcentration_inv_nine_le` to Green and Walker's conjugate-exponent pair
$q = 2 + \varepsilon$, $q' = \frac{2 + \varepsilon}{1 + \varepsilon}$ for $\varepsilon \in (0, 1)$,
proving Lemma 2.1 in both measure-theoretic (`Papers.«arxiv-2012.02078».conc_lem`)
and discrete finite-support (`Papers.«arxiv-2012.02078».conc_lem_finset`) forms, together with a
positive Dirac witness and a compiling counterexample showing the necessity of $\lambda \ge 0$
(`README.md#formalization-notes`).

## Main declarations

* `Papers.«arxiv-2012.02078».conjExponent_two_add`,
  `Papers.«arxiv-2012.02078».three_halves_le_conjExponent`,
  `Papers.«arxiv-2012.02078».conjExponent_lt_two`,
  `Papers.«arxiv-2012.02078».two_div_conjExponent_sub_one`:
  elementary Hölder-conjugate arithmetic for $q = 2 + \varepsilon$ and
  $q' = (2 + \varepsilon) / (1 + \varepsilon)$.
* `Papers.«arxiv-2012.02078».conc_lem`: Lemma 2.1 (repaired with `0 ≤ lam` and
  generalized to arbitrary probability measures on `ℤ × ℤ`).
* `Papers.«arxiv-2012.02078».conc_lem_finset`: discrete finite-support specialization of `conc_lem`
  using the exact same constant `C > 0`.
* `Papers.«arxiv-2012.02078».conc_lem_witness`: joint intended-domain non-vacuity witness for
  `conc_lem`.
* `Papers.«arxiv-2012.02078».erratum_conc_lem_neg_lambda`: 4-point formalization-note
  counterexample showing that omitting `0 ≤ lam` makes Lemma 2.1 false (at `λ = -2`, `c = 1 / 100`,
  `μ = δ_{(0, 20)}`).

## Source correspondence

* `main.tex`, Section 2 (Lemma 2.1, lines 155–200):
  `conc_lem`, `conc_lem_finset`, `conjExponent_two_add`, `two_div_conjExponent_sub_one`.

## Formalization notes

* Missing nonnegativity hypothesis `0 ≤ λ` in Lemma 2.1 (`main.tex`, line 162):
  see `erratum_conc_lem_neg_lambda` and `README.md#formalization-notes`.
-/

@[expose] public section

open Finset MeasureTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2012_02078

section ExponentArithmetic

/-- The Hölder conjugate relation `1 / (2 + ε) + 1 / ((2 + ε) / (1 + ε)) = 1`. -/
lemma conjExponent_two_add {ε : ℝ} (hε0 : 0 < ε) :
    1 / (2 + ε) + 1 / ((2 + ε) / (1 + ε)) = 1 := by
  have h1 : 2 + ε ≠ 0 := by linarith
  have h2 : 1 + ε ≠ 0 := by linarith
  field_simp [h1, h2]
  ring

/-- For `ε < 1`, the conjugate index `(2 + ε) / (1 + ε)` is at least `3 / 2`. -/
lemma three_halves_le_conjExponent {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    3 / 2 ≤ (2 + ε) / (1 + ε) := by
  have hden : 0 < 1 + ε := by linarith
  rw [le_div_iff₀ hden]
  linarith

/-- For `0 < ε`, the conjugate index `(2 + ε) / (1 + ε)` is strictly less than `2`. -/
lemma conjExponent_lt_two {ε : ℝ} (hε0 : 0 < ε) :
    (2 + ε) / (1 + ε) < 2 := by
  have hden : 0 < 1 + ε := by linarith
  rw [div_lt_iff₀ hden]
  linarith

/-- For `0 < ε`, the concentration exponent `2 / ((2 + ε) / (1 + ε) - 1)` simplifies to
`(2 + ε) + ε` (matching `2q / q' = q + ε` with `q = 2 + ε`). -/
lemma two_div_conjExponent_sub_one {ε : ℝ} (hε0 : 0 < ε) :
    2 / ((2 + ε) / (1 + ε) - 1) = (2 + ε) + ε := by
  have hden : 1 + ε ≠ 0 := by linarith
  field_simp [hden]
  ring

end ExponentArithmetic

section ConcentrationLemma

private lemma lp_norm_eq_one_of_finset_sum {p : ℝ} (hp : 1 ≤ p) (sx : Finset ℤ)
    (x : ℤ → ℝ) (hx0 : ∀ i, 0 ≤ x i) (hxs : ∀ i ∉ sx, x i = 0)
    (hx1 : ∑ i ∈ sx, x i ^ p = 1) :
    ∃ hmem : Memℓp x (ENNReal.ofReal p),
      ‖(⟨x, hmem⟩ : lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p))‖ = 1 := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hp_real : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  have hmem : Memℓp x (ENNReal.ofReal p) := by
    refine memℓp_gen (summable_of_ne_finset_zero (s := sx) fun i hi ↦ ?_)
    rw [hp_real, hxs i hi, norm_zero, Real.zero_rpow hp0.ne']
  refine ⟨hmem, ?_⟩
  let : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp⟩
  let xl : lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal p) := ⟨x, hmem⟩
  have hpr : 0 < (ENNReal.ofReal p).toReal := by rwa [hp_real]
  have hslp : HasSum (fun i : ℤ ↦ xl i ^ p) (‖xl‖ ^ p) := by
    have hs := lp.hasSum_norm hpr xl
    have hxl0 : ∀ i, 0 ≤ xl i := hx0
    simpa [hp_real, Real.norm_eq_abs, abs_of_nonneg (hxl0 _)] using hs
  have hhas : HasSum (fun i ↦ xl i ^ p) 1 := by
    rw [← hx1]
    exact hasSum_sum_of_ne_finset_zero fun i hi ↦ by
      dsimp [xl]
      rw [hxs i hi, Real.zero_rpow hp0.ne']
  have hpow : ‖xl‖ ^ p = 1 := hslp.unique hhas
  calc ‖xl‖ = (‖xl‖ ^ p) ^ p⁻¹ := (Real.rpow_rpow_inv (norm_nonneg xl) hp0.ne').symm
    _ = 1 := by rw [hpow, Real.one_rpow]

/-- Diagonal concentration for finitely-supported or arbitrary probability measures on `ℤ × ℤ`
(repaired with `0 ≤ lam`): for `ε ∈ (0, 1)` and `q' = (2 + ε) / (1 + ε)`, there is a constant
`C > 0` depending only on `ε` such that whenever `μ` is a probability measure on `ℤ × ℤ`,
`c ≤ 1`, `0 ≤ lam ≤ 4 / 5`, and `x, y ∈ ℓ^{q'}(ℤ)` are unit nonnegative sequences satisfying
`μ{(i, j)} ≤ c * lam ^ |i - j| * x i * y j` for all `(i, j) ∈ ℤ × ℤ`, we have `1 / 9 ≤ c` and
there exists `k ∈ ℤ` (with `k = 0` or `0 < x k ∧ 0 < y k`) such that
`μ{(i, j) : |i - k| + |j - k| ≥ 2} ≤ C * lam ^ ((2 + ε) + ε)`. -/
theorem conc_lem {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C > 0, ∀ {c lam : ℝ} (μ : Measure (ℤ × ℤ)) [IsProbabilityMeasure μ]
      (x y : lp ((fun _ ↦ ℝ) : ℤ → Type) (ENNReal.ofReal ((2 + ε) / (1 + ε)))),
      c ≤ 1 → 0 ≤ lam → lam ≤ 4 / 5 →
      (∀ i, 0 ≤ x i) → (∀ j, 0 ≤ y j) → ‖x‖ = 1 → ‖y‖ = 1 →
      (∀ i j : ℤ, μ.real {(i, j)} ≤ c * lam ^ (i - j).natAbs * x i * y j) →
      1 / 9 ≤ c ∧ ∃ k : ℤ,
        (k = 0 ∨ (0 < x k ∧ 0 < y k)) ∧
        μ.real {z : ℤ × ℤ | 2 ≤ (z.1 - k).natAbs + (z.2 - k).natAbs} ≤
          C * lam ^ ((2 + ε) + ε) := by
  have h32 : 3 / 2 ≤ (2 + ε) / (1 + ε) := three_halves_le_conjExponent hε0 hε1
  have hq2 : (2 + ε) / (1 + ε) < 2 := conjExponent_lt_two hε0
  have hq1 : 1 < (2 + ε) / (1 + ε) := by linarith
  have hexp : 2 / ((2 + ε) / (1 + ε) - 1) = (2 + ε) + ε := two_div_conjExponent_sub_one hε0
  rcases SequenceSpace.diagonalConcentration_of_three_halves_le h32 hq2 with ⟨C, hC0, hconc⟩
  refine ⟨C, hC0, fun {c lam} μ _ x y hc hlam0 hlam45 hx0 hy0 hx1 hy1 hbd ↦ ?_⟩
  refine ⟨SequenceSpace.diagonalConcentration_inv_nine_le hq1 hq2 hlam0 hlam45 μ x y
    hx0 hy0 hx1 hy1 hbd, ?_⟩
  simpa only [hexp] using hconc μ x y hc hlam0 hlam45 hx0 hy0 hx1 hy1 hbd

/-- Finset specialization of `conc_lem` (repaired with `0 ≤ lam`) for nonnegative discrete
probability weights `w` supported on `S : Finset (ℤ × ℤ)` and finitely supported sequences
`x, y : ℤ → ℝ`. -/
theorem conc_lem_finset {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C > 0, ∀ {c lam : ℝ} (S : Finset (ℤ × ℤ)) (sx sy : Finset ℤ)
      (w : ℤ × ℤ → ℝ) (x y : ℤ → ℝ),
      c ≤ 1 → 0 ≤ lam → lam ≤ 4 / 5 →
      (∀ z ∈ S, 0 ≤ w z) → ∑ z ∈ S, w z = 1 →
      (∀ i, 0 ≤ x i) → (∀ i ∉ sx, x i = 0) → ∑ i ∈ sx, x i ^ ((2 + ε) / (1 + ε)) = 1 →
      (∀ j, 0 ≤ y j) → (∀ j ∉ sy, y j = 0) → ∑ j ∈ sy, y j ^ ((2 + ε) / (1 + ε)) = 1 →
      (∀ i j : ℤ, (if (i, j) ∈ S then w (i, j) else 0) ≤ c * lam ^ (i - j).natAbs * x i * y j) →
      1 / 9 ≤ c ∧ ∃ k : ℤ, (k = 0 ∨ (0 < x k ∧ 0 < y k)) ∧
        ∑ z ∈ S with 2 ≤ (z.1 - k).natAbs + (z.2 - k).natAbs, w z ≤
          C * lam ^ ((2 + ε) + ε) := by
  have hq1 : 1 < (2 + ε) / (1 + ε) :=
    (by norm_num : (1 : ℝ) < 3 / 2).trans_le (three_halves_le_conjExponent hε0 hε1)
  rcases conc_lem hε0 hε1 with ⟨C, hC0, hconc⟩
  refine ⟨C, hC0, fun {c lam} S sx sy w x y hc hlam0 hlam45 hw0 hw1
      hx0 hxs hx1 hy0 hys hy1 hbd ↦ ?_⟩
  rcases lp_norm_eq_one_of_finset_sum hq1.le sx x hx0 hxs hx1 with ⟨hmem_x, hnorm_x⟩
  rcases lp_norm_eq_one_of_finset_sum hq1.le sy y hy0 hys hy1 with ⟨hmem_y, hnorm_y⟩
  let xl : lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal ((2 + ε) / (1 + ε))) := ⟨x, hmem_x⟩
  let yl : lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal ((2 + ε) / (1 + ε))) := ⟨y, hmem_y⟩
  let μ := SequenceSpace.weightedProductMeasure S w
  have hμ : IsProbabilityMeasure μ :=
    SequenceSpace.isProbabilityMeasure_weightedProductMeasure hw0 hw1
  have hbd' : ∀ i j : ℤ, μ.real {(i, j)} ≤ c * lam ^ (i - j).natAbs * xl i * yl j := fun i j ↦ by
    rw [SequenceSpace.measureReal_weightedProductMeasure_singleton hw0]
    exact hbd i j
  rcases hconc μ xl yl hc hlam0 hlam45 hx0 hy0 hnorm_x hnorm_y hbd' with ⟨hc9, k, hksupp, hsum⟩
  refine ⟨hc9, k, hksupp, ?_⟩
  classical
  have hmeas := SequenceSpace.measureReal_weightedProductMeasure_set hw0
    {z : ℤ × ℤ | 2 ≤ (z.1 - k).natAbs + (z.2 - k).natAbs}
  simp only [Set.mem_ofPred_eq] at hmeas
  rwa [← hmeas]

end ConcentrationLemma

section WitnessesAndErrata

/-- Joint intended-domain non-vacuity witness for `conc_lem` on conjugate exponent `q' = 5 / 3`
(`ε = 1 / 2`), `c = 1`, `lam = 1 / 2`, and `μ = Measure.dirac (0, 0)`. -/
theorem conc_lem_witness :
    let ε : ℝ := 1 / 2
    let q' : ℝ := (2 + ε) / (1 + ε)
    let μ : Measure (ℤ × ℤ) := Measure.dirac (0, 0)
    let x : lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal q') := lp.single (ENNReal.ofReal q') 0 1
    let y : lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal q') := lp.single (ENNReal.ofReal q') 0 1
    0 < ε ∧ ε < 1 ∧ IsProbabilityMeasure μ ∧
      (1 : ℝ) ≤ 1 ∧ 0 ≤ (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) ≤ 4 / 5 ∧
      (∀ i, 0 ≤ x i) ∧ (∀ j, 0 ≤ y j) ∧ ‖x‖ = 1 ∧ ‖y‖ = 1 ∧
      (∀ i j : ℤ, μ.real {(i, j)} ≤ (1 : ℝ) * (1 / 2 : ℝ) ^ (i - j).natAbs * x i * y j) ∧
      1 / 9 ≤ (1 : ℝ) ∧
      ∃ k : ℤ, (k = 0 ∨ (0 < x k ∧ 0 < y k)) ∧
        μ.real {z : ℤ × ℤ | 2 ≤ (z.1 - k).natAbs + (z.2 - k).natAbs} ≤
          1 * (1 / 2 : ℝ) ^ ((2 + ε) + ε) := by
  intro ε q' μ x y
  have hq0 : (0 : ℝ≥0∞) < ENNReal.ofReal q' := by norm_num [q', ε]
  refine ⟨by norm_num [ε], by norm_num [ε], inferInstance, le_rfl, by norm_num, by norm_num,
    fun i ↦ ?_, fun j ↦ ?_, ?_, ?_, fun i j ↦ ?_, by norm_num, 0, Or.inl rfl, ?_⟩
  · by_cases hi : i = 0
    · subst hi; simp [x]
    · simp [x, hi]
  · by_cases hj : j = 0
    · subst hj; simp [y]
    · simp [y, hj]
  · simp [x, lp.norm_single hq0]
  · simp [y, lp.norm_single hq0]
  · by_cases hi : i = 0 <;> by_cases hj : j = 0
    · subst hi hj; simp [μ, x, y, measureReal_def]
    · subst hi; simp [μ, x, y, measureReal_def, Ne.symm hj]
    · subst hj; simp [μ, x, y, measureReal_def, Ne.symm hi]
    · simp [μ, x, y, measureReal_def, Ne.symm hi, Ne.symm hj]
  · have hzero : μ.real {z : ℤ × ℤ | 2 ≤ (z.1 - 0).natAbs + (z.2 - 0).natAbs} = 0 := by
      simp [μ, measureReal_def, Measure.dirac_apply' _ .of_discrete]
    rw [hzero]
    positivity

/-- Erratum counterexample for the unguarded diagonal concentration hypothesis: when the omitted
nonnegativity assumption `0 ≤ λ` is absent, taking `ε = 1 / 2` (`q' = 5 / 3`), `c = 1 / 100 ≤ 1`,
`λ = -2 ≤ 4 / 5`, the finitely-supported Dirac probability measure `μ = δ_{(0, 20)}`, and
`x = y = 2 ^ (-3 / 5) * (e₀ + e₂₀)` (`‖x‖ = ‖y‖ = 1`, `x_i, y_j ≥ 0`) satisfies
`μ{(i, j)} ≤ c * λ ^ |i - j| * x_i * y_j` for all `(i, j) ∈ ℤ × ℤ`, yet `c < 1 / 9`. -/
theorem erratum_conc_lem_neg_lambda :
    let ε : ℝ := 1 / 2
    let q' : ℝ := (2 + ε) / (1 + ε)
    ∃ (c lam : ℝ) (μ : Measure (ℤ × ℤ)) (x y : lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal q')),
      0 < ε ∧ ε < 1 ∧
      c ≤ 1 ∧ lam ≤ 4 / 5 ∧
      IsProbabilityMeasure μ ∧ Set.Finite {z : ℤ × ℤ | μ {z} ≠ 0} ∧
      (∀ i, 0 ≤ x i) ∧ (∀ j, 0 ≤ y j) ∧ ‖x‖ = 1 ∧ ‖y‖ = 1 ∧
      (∀ i j : ℤ, μ.real {(i, j)} ≤ c * lam ^ (i - j).natAbs * x i * y j) ∧
      ¬ (1 / 9 ≤ c) := by
  intro ε q'
  have hq' : q' = 5 / 3 := by norm_num [q', ε]
  have h1q : 1 ≤ q' := by rw [hq']; norm_num
  let a : ℝ := (2 : ℝ) ^ (-(3 / 5 : ℝ))
  let xf : ℤ → ℝ := fun i ↦ if i = 0 ∨ i = 20 then a else 0
  have hx0 : ∀ i, 0 ≤ xf i := fun i ↦ by dsimp [xf]; split_ifs <;> positivity
  have hxs : ∀ i ∉ ({0, 20} : Finset ℤ), xf i = 0 := fun i hi ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    dsimp [xf]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hi
  have ha_pow : a ^ q' = 1 / 2 := by
    rw [hq']
    dsimp [a]
    rw [← Real.rpow_mul (by norm_num)]
    norm_num
  have hx1_sum : ∑ i ∈ ({0, 20} : Finset ℤ), xf i ^ q' = 1 := by
    rw [Finset.sum_pair (by decide)]
    have hx0' : xf 0 = a := by simp [xf]
    have hx20' : xf 20 = a := by simp [xf]
    rw [hx0', hx20', ha_pow]
    norm_num
  rcases lp_norm_eq_one_of_finset_sum h1q ({0, 20} : Finset ℤ) xf hx0 hxs hx1_sum with
    ⟨hmem, hnorm⟩
  let x : lp (fun _ : ℤ ↦ ℝ) (ENNReal.ofReal q') := ⟨xf, hmem⟩
  let μ : Measure (ℤ × ℤ) := Measure.dirac (0, 20)
  have hfin : Set.Finite {z : ℤ × ℤ | μ {z} ≠ 0} := by
    refine (Set.finite_singleton (0, 20)).subset fun z hz ↦ ?_
    by_contra hne
    apply hz
    simp only [μ, Measure.dirac_apply' _ .of_discrete, Set.indicator_apply,
      Set.mem_singleton_iff]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne
  refine ⟨1 / 100, -2, μ, x, x, by norm_num [ε], by norm_num [ε], by norm_num, by norm_num,
    inferInstance, hfin, hx0, hx0, hnorm, hnorm, fun i j ↦ ?_, by norm_num⟩
  change μ.real {(i, j)} ≤ (1 / 100 : ℝ) * (-2 : ℝ) ^ (i - j).natAbs * xf i * xf j
  by_cases h020 : i = 0 ∧ j = 20
  · rcases h020 with ⟨rfl, rfl⟩
    have hmu : μ.real {((0 : ℤ), (20 : ℤ))} = 1 := by
      simp [μ, measureReal_def, Measure.dirac_apply' _ .of_discrete]
    have hx0' : xf 0 = a := by simp [xf]
    have hx20' : xf 20 = a := by simp [xf]
    have ha2 : (1 / 4 : ℝ) ≤ a * a := by
      dsimp [a]
      rw [← Real.rpow_add (by norm_num)]
      have hge : (2 : ℝ) ^ (-2 : ℝ) ≤ (2 : ℝ) ^ (-(3 / 5 : ℝ) + -(3 / 5 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      linarith [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num]
    have hpow : (-2 : ℝ) ^ ((0 : ℤ) - 20).natAbs = 1048576 := by norm_num
    rw [hmu, hx0', hx20', hpow]
    nlinarith
  · have hmu0 : μ.real {(i, j)} = 0 := by
      simp only [μ, measureReal_def, Measure.dirac_apply' _ .of_discrete, Set.indicator_apply,
        Set.mem_singleton_iff]
      have hne : (0, 20) ≠ (i, j) := fun h ↦ h020 ⟨(congrArg Prod.fst h).symm,
        (congrArg Prod.snd h).symm⟩
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, ENNReal.toReal_zero]
    rw [hmu0]
    by_cases hsupp : (i = 0 ∨ i = 20) ∧ (j = 0 ∨ j = 20)
    · have heven : ((-2 : ℝ) ^ (i - j).natAbs) ≥ 0 := by
        rcases hsupp with ⟨rfl | rfl, rfl | rfl⟩ <;> norm_num
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) heven) (hx0 i)) (hx0 j)
    · have hzero : xf i * xf j = 0 := by
        dsimp [xf]
        by_cases hi : i = 0 ∨ i = 20
        · have hj : ¬(j = 0 ∨ j = 20) := fun h ↦ hsupp ⟨hi, h⟩
          simp [hj]
        · simp [hi]
      exact le_of_eq <| by
        calc (0 : ℝ) = (1 / 100 : ℝ) * (-2 : ℝ) ^ (i - j).natAbs * (xf i * xf j) := by
              simp [hzero]
          _ = (1 / 100 : ℝ) * (-2 : ℝ) ^ (i - j).natAbs * xf i * xf j := by ring

end WitnessesAndErrata

end Papers.arxiv_2012_02078
