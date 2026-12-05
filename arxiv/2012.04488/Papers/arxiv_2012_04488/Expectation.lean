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

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2012_04488.GridAndRegularity

import Mathlib.Probability.HasLaw
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Expected Facility Location Cost for Uniform Random Points (`\label{thm:expectation}`)

This module formalizes the expectation analysis of Theorem 2.5 (`\label{thm:expectation}`) from
Section 2 (`\label{sec:prelim}`) of Sandeep Silwal, *A Concentration Inequality for the Facility
Location Problem* (`arXiv:2012.04488v2`, lines 249–262):

1. **Pointwise Expected Radius Bounds**:
   - Integrability of `Y ↦ pointRadius (Fin.cons p Y) p` (`integrable_pointRadius_cons`).
   - Pointwise lower and upper bounds
     $\frac{1}{8} (m + 1)^{-1/3} \le \mathbb{E}[r_p(p, Y)] \le 49 (m + 1)^{-1/3}$ for every
     $p \in [0, 1]^2$ and $m$ i.i.d. uniform points $Y_1, \dots, Y_m$
     (`le_integral_pointRadius_cons`, `integral_pointRadius_cons_le`).
2. **Theorem 2.5 (`\label{thm:expectation}`)**:
   - Integrability of `facilityLocationCost` under `uniformSampleMeasure n`
     (`integrable_facilityLocationCost`).
   - Symmetry of $\mathbb{E}[r_{X_i}]$ across coordinates (`integral_pointRadius_eval_eq_zero`,
     `integral_pointRadius_eval_bounds`).
   - Explicit expectation bounds $\frac{1}{24} n^{2/3} \le \mathbb{E}[C_n] \le 5 n^{2/3}$
     (`expectation_facilityLocationCost_bounds`,
     `exists_const_expectation_facilityLocationCost_bounds`).

## Main declarations

* `Papers.«arxiv-2012.04488».integrable_pointRadius_cons`
* `Papers.«arxiv-2012.04488».le_integral_pointRadius_cons`,
  `Papers.«arxiv-2012.04488».integral_pointRadius_cons_le`
* `Papers.«arxiv-2012.04488».integrable_facilityLocationCost`
* `Papers.«arxiv-2012.04488».integral_pointRadius_eval_eq_zero`,
  `Papers.«arxiv-2012.04488».integral_pointRadius_eval_bounds`
* `Papers.«arxiv-2012.04488».expectation_facilityLocationCost_bounds`,
  `Papers.«arxiv-2012.04488».exists_const_expectation_facilityLocationCost_bounds`

## Source correspondence

* `main.tex` (`arXiv:2012.04488v2`):
  - `\label{thm:expectation}` (Theorem 2.5, lines 249–262): `le_integral_pointRadius_cons`,
    `integral_pointRadius_cons_le`, `integral_pointRadius_eval_bounds`,
    `expectation_facilityLocationCost_bounds`,
    `exists_const_expectation_facilityLocationCost_bounds`.

## Formalization Notes

None.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2012_04488

private lemma mul_rpow_neg_one_third_cubed {a : ℝ} (ha : 0 < a) :
    a * (a ^ (-(1 / 3 : ℝ))) ^ 3 = 1 := by
  have hpow : (a ^ (-(1 / 3 : ℝ))) ^ 3 = a ^ (-1 : ℝ) := by
    rw [← Real.rpow_natCast (a ^ (-(1 / 3 : ℝ))) 3, ← Real.rpow_mul ha.le]
    norm_num
  rw [hpow, Real.rpow_neg_one, mul_inv_cancel₀ ha.ne']

private lemma rpow_two_thirds_eq_mul_rpow_neg_one_third {a : ℝ} (ha : 0 < a) :
    a ^ (2 / 3 : ℝ) = a * a ^ (-(1 / 3 : ℝ)) := by
  have h : a ^ (2 / 3 : ℝ) = a ^ (1 + -(1 / 3 : ℝ)) := by congr 1; norm_num
  rw [h, Real.rpow_add ha, Real.rpow_one]

/-! ### 1. Pointwise Expected Radius Bounds $\mathbb{E}[r_p] = \Theta(n^{-1/3})$ -/

private noncomputable def ballInd (p : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    EuclideanSpace ℝ (Fin 2) → ℝ :=
  (Metric.closedBall p r).indicator 1

private lemma measurable_ballInd (p : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    Measurable (ballInd p r) :=
  measurable_const.indicator measurableSet_closedBall

private lemma ballInd_nonneg (p : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ ballInd p r x :=
  Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x

private lemma ballInd_le_one (p : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ballInd p r x ≤ 1 := by
  classical
  unfold ballInd
  rw [Set.indicator_apply]
  split_ifs <;> norm_num

private lemma ballInd_sq (p : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ballInd p r x * ballInd p r x = ballInd p r x := by
  unfold ballInd
  by_cases hx : x ∈ Metric.closedBall p r <;> simp [hx]

private lemma card_ballIndices_cons_eq {m : ℕ} (p : EuclideanSpace ℝ (Fin 2))
    (Y : Fin m → EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) :
    ((ballIndices (Fin.cons p Y) p r).card : ℝ) =
      1 + ∑ j : Fin m, ballInd p r (Y j) := by
  classical
  let X : Fin (m + 1) → EuclideanSpace ℝ (Fin 2) := Fin.cons p Y
  have hcard : ((ballIndices X p r).card : ℝ) =
      ∑ k : Fin (m + 1), (if ‖p - X k‖ ≤ r then (1 : ℝ) else 0) := by
    rw [ballIndices_def, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> simp
  rw [hcard, Fin.sum_univ_succ]
  congr 1
  · simp [X, hr]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    unfold ballInd
    rw [Set.indicator_apply, Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
    rfl

private lemma integral_ballInd_uniformSquareMeasure (p : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    ∫ x, ballInd p r x ∂uniformSquareMeasure =
      (uniformSquareMeasure (Metric.closedBall p r)).toReal := by
  unfold ballInd
  rw [integral_indicator_one measurableSet_closedBall, Measure.real_def]

private lemma integrable_ballInd_comp_eval {m : ℕ} (p : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (j : Fin m) :
    Integrable (fun Y : Fin m → EuclideanSpace ℝ (Fin 2) ↦ ballInd p r (Y j))
      (uniformSampleMeasure m) := by
  refine Integrable.of_bound
    ((measurable_ballInd p r).comp (measurable_pi_apply j)).aestronglyMeasurable 1
    (ae_of_all _ fun Y ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (ballInd_nonneg p r (Y j))]
  exact ballInd_le_one p r (Y j)

private lemma integral_ballInd_comp_eval {m : ℕ} (p : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (j : Fin m) :
    ∫ Y, ballInd p r (Y j) ∂uniformSampleMeasure m =
      (uniformSquareMeasure (Metric.closedBall p r)).toReal := by
  rw [uniformSampleMeasure_def]
  exact ((MeasureTheory.measurePreserving_eval
    (fun _ : Fin m ↦ uniformSquareMeasure) j).hasLaw.integral_comp
    (measurable_ballInd p r).aestronglyMeasurable).trans
    (integral_ballInd_uniformSquareMeasure p r)

/-- Integrability of `Y ↦ pointRadius (Fin.cons p Y) p` under any finite measure `μ`. -/
theorem integrable_pointRadius_cons (m : ℕ) (p : EuclideanSpace ℝ (Fin 2))
    (μ : Measure (Fin m → EuclideanSpace ℝ (Fin 2))) [IsFiniteMeasure μ] :
    Integrable (fun Y : Fin m → EuclideanSpace ℝ (Fin 2) ↦ pointRadius (Fin.cons p Y) p) μ := by
  refine Integrable.of_bound (measurable_pointRadius_cons m p).aestronglyMeasurable 1
    (ae_of_all _ fun Y ↦ ?_)
  have h0 : 0 ≤ pointRadius (Fin.cons p Y) p := pointRadius_nonneg (Fin.cons p Y) p
  have h1 : pointRadius (Fin.cons p Y) p ≤ 1 := by
    simpa using pointRadius_le_one (Fin.cons p Y) (0 : Fin (m + 1))
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  exact h1

/-- Pointwise expected radius lower bound from the proof of Theorem 2.5
(`\label{thm:expectation}`, lines 259–260): for any `m : ℕ` and any point
`p : EuclideanSpace ℝ (Fin 2)`, $\frac{1}{8} (m + 1)^{-1/3} \le \mathbb{E}[r_p(p, Y)]$. -/
theorem le_integral_pointRadius_cons (m : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    (1 / 8 : ℝ) * ((m : ℝ) + 1) ^ (-(1 / 3 : ℝ)) ≤
      ∫ Y, pointRadius (Fin.cons p Y) p ∂uniformSampleMeasure m := by
  set a : ℝ := (m : ℝ) + 1
  have ha_pos : 0 < a := by positivity
  set t : ℝ := a ^ (-(1 / 3 : ℝ))
  have ht_pos : 0 < t := Real.rpow_pos_of_pos ha_pos _
  have hat3 : a * t ^ 3 = 1 := mul_rpow_neg_one_third_cubed ha_pos
  set r : ℝ := t / 4
  have hr_pos : 0 < r := by positivity
  set M : ℝ := a * t ^ 2
  have hM_pos : 0 < M := by positivity
  have hrM : r * (2 * M) = 1 / 2 := by
    dsimp only [r, M]
    calc (t / 4) * (2 * (a * t ^ 2)) = (a * t ^ 3) / 2 := by ring
      _ = 1 / 2 := by rw [hat3]
  let N : (Fin m → EuclideanSpace ℝ (Fin 2)) → ℝ :=
    fun Y ↦ ∑ j : Fin m, ballInd p r (Y j)
  have hN_nonneg : ∀ Y, 0 ≤ N Y :=
    fun Y ↦ Finset.sum_nonneg fun j _ ↦ ballInd_nonneg p r (Y j)
  have hpointwise : ∀ Y : Fin m → EuclideanSpace ℝ (Fin 2),
      r * (1 - N Y / M) ≤ pointRadius (Fin.cons p Y) p := fun Y ↦ by
    rcases le_or_gt (N Y) M with hle | hgt
    · have hcard : ((ballIndices (Fin.cons p Y) p r).card : ℝ) ≤ 2 * M := by
        rw [card_ballIndices_cons_eq p Y hr_pos.le]
        have h1_le_M : 1 ≤ M := by
          have ht_le_one : t ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) m])
              (by norm_num)
          nlinarith [hat3]
        linarith
      rw [ballIndices_eq_indexedBall] at hcard
      have hmin := min_le_indexedPointRadius_of_card_indexedBall_le
        (I := Finset.univ) (Fin.cons p Y) (i := (0 : Fin (m + 1))) (Finset.mem_univ _)
        hr_pos.le (K := 2 * M) hcard
      have hr_le_inv : r ≤ 1 / (2 * M) := by
        rw [le_div_iff₀ (by positivity), hrM]
        norm_num
      have hr_le_rad : r ≤ pointRadius (Fin.cons p Y) p := by
        have hmin_eq : min r (1 / (2 * M)) = r := min_eq_left hr_le_inv
        rw [Fin.cons_zero, hmin_eq, ← pointRadius_eq_indexedPointRadius] at hmin
        exact hmin
      have hsub_le : r * (1 - N Y / M) ≤ r := by
        have hdiv_nn : 0 ≤ N Y / M := div_nonneg (hN_nonneg Y) hM_pos.le
        nlinarith
      exact hsub_le.trans hr_le_rad
    · have hneg : r * (1 - N Y / M) < 0 := by
        have hgt_div : 1 < N Y / M := (one_lt_div hM_pos).mpr hgt
        nlinarith
      exact hneg.le.trans (pointRadius_nonneg (Fin.cons p Y) p)
  have hint_N : Integrable N (uniformSampleMeasure m) :=
    integrable_finsetSum _ fun j _ ↦ integrable_ballInd_comp_eval p r j
  have hint_lhs : Integrable (fun Y ↦ r * (1 - N Y / M)) (uniformSampleMeasure m) :=
    ((integrable_const (1 : ℝ)).sub (hint_N.div_const M)).const_mul r
  have hint_rhs : Integrable (fun Y ↦ pointRadius (Fin.cons p Y) p) (uniformSampleMeasure m) :=
    integrable_pointRadius_cons m p (uniformSampleMeasure m)
  have hint_le : ∫ Y, r * (1 - N Y / M) ∂uniformSampleMeasure m ≤
      ∫ Y, pointRadius (Fin.cons p Y) p ∂uniformSampleMeasure m :=
    integral_mono hint_lhs hint_rhs hpointwise
  have hEN : ∫ Y, N Y ∂uniformSampleMeasure m ≤ M / 4 := by
    dsimp only [N]
    rw [integral_finsetSum _ fun j _ ↦ integrable_ballInd_comp_eval p r j]
    calc ∑ j : Fin m, ∫ Y, ballInd p r (Y j) ∂uniformSampleMeasure m
        = ∑ _j : Fin m, (uniformSquareMeasure (Metric.closedBall p r)).toReal :=
          Finset.sum_congr rfl fun j _ ↦ integral_ballInd_comp_eval p r j
      _ = (m : ℝ) * (uniformSquareMeasure (Metric.closedBall p r)).toReal := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (m : ℝ) * (4 * r ^ 2) :=
          mul_le_mul_of_nonneg_left (uniformSquareMeasure_closedBall_le p hr_pos.le)
            (Nat.cast_nonneg m)
      _ ≤ a * (4 * r ^ 2) := by
          have hm_le_a : (m : ℝ) ≤ a := by dsimp only [a]; linarith
          exact mul_le_mul_of_nonneg_right hm_le_a (by positivity)
      _ = M / 4 := by
          dsimp only [M, r]
          ring
  have hElhs : ∫ Y, r * (1 - N Y / M) ∂uniformSampleMeasure m =
      r * (1 - (∫ Y, N Y ∂uniformSampleMeasure m) / M) := by
    rw [integral_const_mul, integral_sub (integrable_const 1) (hint_N.div_const M),
      integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul,
      integral_div]
  have hdiv_le : (∫ Y, N Y ∂uniformSampleMeasure m) / M ≤ 1 / 4 := by
    rw [div_le_iff₀ hM_pos]
    linarith
  have hbound : (1 / 8 : ℝ) * t ≤ ∫ Y, r * (1 - N Y / M) ∂uniformSampleMeasure m := by
    rw [hElhs]
    dsimp only [r]
    nlinarith
  exact hbound.trans hint_le

private lemma one_div_one_add_le_two_div_add_sq {N K : ℝ} (hN : 0 ≤ N) (hK : 0 < K) :
    1 / (1 + N) ≤ 2 / K + 4 / K ^ 2 * (N - K) ^ 2 := by
  have h1N_pos : 0 < 1 + N := by linarith
  have hsq_nn : 0 ≤ 4 / K ^ 2 * (N - K) ^ 2 := by positivity
  rcases le_or_gt (K / 2) N with hge | hlt
  · have h1 : 1 / (1 + N) ≤ 2 / K := by
      rw [div_le_div_iff₀ h1N_pos hK]
      linarith
    linarith
  · have h1 : 1 / (1 + N) ≤ 1 := (div_le_one h1N_pos).mpr (by linarith)
    have h2 : 1 ≤ 4 / K ^ 2 * (N - K) ^ 2 := by
      rw [div_mul_eq_mul_div, one_le_div (sq_pos_of_pos hK)]
      nlinarith
    have h2K_pos : 0 < 2 / K := by positivity
    linarith

/-- Pointwise expected radius upper bound from the proof of Theorem 2.5
(`\label{thm:expectation}`, lines 254–257) and Theorem 3.3 (`\label{thm:strong}`, line 361):
for any `m : ℕ` and any point `p ∈ unitSquare`,
$\mathbb{E}[r_p(p, Y)] \le 49 (m + 1)^{-1/3}$. -/
theorem integral_pointRadius_cons_le (m : ℕ) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ unitSquare) :
    ∫ Y, pointRadius (Fin.cons p Y) p ∂uniformSampleMeasure m ≤
      49 * ((m : ℝ) + 1) ^ (-(1 / 3 : ℝ)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · calc ∫ Y, pointRadius (Fin.cons p Y) p ∂uniformSampleMeasure 0
        ≤ ∫ _Y, (1 : ℝ) ∂uniformSampleMeasure 0 :=
          integral_mono (integrable_pointRadius_cons 0 p (uniformSampleMeasure 0))
            (integrable_const 1) fun Y ↦ by
              simpa using pointRadius_le_one (Fin.cons p Y) (0 : Fin 1)
      _ = 1 := by simp
      _ ≤ 49 * (((0 : ℕ) : ℝ) + 1) ^ (-(1 / 3 : ℝ)) := by push_cast; norm_num
  · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    set a : ℝ := (m : ℝ) + 1
    have ha_pos : 0 < a := by positivity
    set r : ℝ := a ^ (-(1 / 3 : ℝ))
    have hr_pos : 0 < r := Real.rpow_pos_of_pos ha_pos _
    have hr_le_one : r ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by dsimp only [a]; linarith) (by norm_num)
    have har3 : a * r ^ 3 = 1 := mul_rpow_neg_one_third_cubed ha_pos
    set q : ℝ := (uniformSquareMeasure (Metric.closedBall p r)).toReal
    have hq_ge : r ^ 2 / 4 ≤ q := le_uniformSquareMeasure_closedBall hp hr_pos.le hr_le_one
    have hq_pos : 0 < q := lt_of_lt_of_le (by positivity) hq_ge
    have hq_le_one : q ≤ 1 := by
      have h1 : uniformSquareMeasure (Metric.closedBall p r) ≤ 1 :=
        (measure_mono (Set.subset_univ _)).trans_eq measure_univ
      exact (ENNReal.toReal_mono ENNReal.one_ne_top h1).trans_eq ENNReal.toReal_one
    set K : ℝ := (m : ℝ) * q
    have hK_pos : 0 < K := mul_pos hm_pos hq_pos
    let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ballInd p r x - q
    have hh_meas : Measurable h := (measurable_ballInd p r).sub measurable_const
    have hh_bound : ∀ x, |h x| ≤ 1 := fun x ↦ by
      dsimp only [h]
      have h0 := ballInd_nonneg p r x
      have h1 := ballInd_le_one p r x
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    have hh_mean_zero : ∫ x, h x ∂uniformSquareMeasure = 0 := by
      dsimp only [h]
      rw [integral_sub (Integrable.of_bound (measurable_ballInd p r).aestronglyMeasurable 1
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (ballInd_nonneg p r x)]
            exact ballInd_le_one p r x))
        (integrable_const q),
        integral_ballInd_uniformSquareMeasure, integral_const, Measure.real_def,
        measure_univ, ENNReal.toReal_one, one_smul, sub_self]
    have hh_sq_id : ∀ x, h x * h x = (1 - 2 * q) * ballInd p r x + q ^ 2 := fun x ↦ by
      dsimp only [h]
      have hsq := ballInd_sq p r x
      linear_combination (norm := ring) hsq
    have hh_sq_int : ∫ x, h x * h x ∂uniformSquareMeasure ≤ q := by
      have hEq : (fun x ↦ h x * h x) = fun x ↦ (1 - 2 * q) * ballInd p r x + q ^ 2 :=
        funext hh_sq_id
      have hint_ind : Integrable (ballInd p r) uniformSquareMeasure :=
        Integrable.of_bound (measurable_ballInd p r).aestronglyMeasurable 1
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (ballInd_nonneg p r x)]
            exact ballInd_le_one p r x)
      rw [hEq, integral_add (hint_ind.const_mul (1 - 2 * q)) (integrable_const (q ^ 2)),
        integral_const_mul, integral_ballInd_uniformSquareMeasure, integral_const,
        Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
      nlinarith [sq_nonneg q]
    have hpair_int : ∀ i j : Fin m,
        Integrable (fun Y : Fin m → EuclideanSpace ℝ (Fin 2) ↦ h (Y i) * h (Y j))
          (uniformSampleMeasure m) := fun i j ↦
      Integrable.of_bound
        ((hh_meas.comp (measurable_pi_apply i)).mul
          (hh_meas.comp (measurable_pi_apply j))).aestronglyMeasurable 1
        (ae_of_all _ fun Y ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          nlinarith [hh_bound (Y i), hh_bound (Y j), abs_nonneg (h (Y i)), abs_nonneg (h (Y j))])
    have hpair_eval : ∀ i j : Fin m,
        ∫ Y, h (Y i) * h (Y j) ∂uniformSampleMeasure m =
          if i = j then ∫ x, h x * h x ∂uniformSquareMeasure else 0 := fun i j ↦ by
      split_ifs with hij
      · subst hij
        rw [uniformSampleMeasure_def]
        exact (MeasureTheory.measurePreserving_eval
          (fun _ : Fin m ↦ uniformSquareMeasure) i).hasLaw.integral_comp
          (f := fun x ↦ h x * h x) (hh_meas.mul hh_meas).aestronglyMeasurable
      · rw [uniformSampleMeasure_def]
        exact ((TauCeti.measurePreserving_eval_pair
          (fun _ : Fin m ↦ uniformSquareMeasure) hij).hasLaw.integral_comp
          (f := fun ab : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ h ab.1 * h ab.2)
          ((hh_meas.comp measurable_fst).mul
            (hh_meas.comp measurable_snd)).aestronglyMeasurable).trans
          (by rw [integral_prod_mul h h, hh_mean_zero, zero_mul])
    let N : (Fin m → EuclideanSpace ℝ (Fin 2)) → ℝ :=
      fun Y ↦ ∑ j : Fin m, ballInd p r (Y j)
    have hN_sub_K : ∀ Y, N Y - K = ∑ j : Fin m, h (Y j) := fun Y ↦ by
      dsimp only [N, K, h]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    have hsq_expand : ∀ Y, (N Y - K) ^ 2 = ∑ i : Fin m, ∑ j : Fin m, h (Y i) * h (Y j) :=
      fun Y ↦ by
        rw [hN_sub_K Y, sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
    have hint_sq : Integrable (fun Y ↦ (N Y - K) ^ 2) (uniformSampleMeasure m) := by
      have hEq : (fun Y ↦ (N Y - K) ^ 2) =
          fun Y ↦ ∑ i : Fin m, ∑ j : Fin m, h (Y i) * h (Y j) := funext hsq_expand
      rw [hEq]
      exact integrable_finsetSum _ fun i _ ↦
        integrable_finsetSum _ fun j _ ↦ hpair_int i j
    have hvar_le : ∫ Y, (N Y - K) ^ 2 ∂uniformSampleMeasure m ≤ K := by
      have hEq : (fun Y ↦ (N Y - K) ^ 2) =
          fun Y ↦ ∑ i : Fin m, ∑ j : Fin m, h (Y i) * h (Y j) := funext hsq_expand
      rw [hEq, integral_finsetSum _ fun i _ ↦
        integrable_finsetSum _ fun j _ ↦ hpair_int i j]
      calc ∑ i : Fin m, ∫ Y, (∑ j : Fin m, h (Y i) * h (Y j)) ∂uniformSampleMeasure m
          = ∑ i : Fin m, ∑ j : Fin m, ∫ Y, h (Y i) * h (Y j) ∂uniformSampleMeasure m :=
            Finset.sum_congr rfl fun i _ ↦
              integral_finsetSum _ fun j _ ↦ hpair_int i j
        _ = ∑ _i : Fin m, ∫ x, h x * h x ∂uniformSquareMeasure := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [hpair_eval i]
        _ ≤ ∑ _i : Fin m, q := Finset.sum_le_sum fun _ _ ↦ hh_sq_int
        _ = K := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hpointwise : ∀ Y : Fin m → EuclideanSpace ℝ (Fin 2),
        pointRadius (Fin.cons p Y) p ≤
          (r + 2 / K) + 4 / K ^ 2 * (N Y - K) ^ 2 := fun Y ↦ by
      have hrad_le := indexedPointRadius_le_add_inv_card_indexedBall
        (I := Finset.univ) (Fin.cons p Y) (i := (0 : Fin (m + 1))) (Finset.mem_univ _) hr_pos.le
      rw [Fin.cons_zero, ← pointRadius_eq_indexedPointRadius, ← ballIndices_eq_indexedBall]
        at hrad_le
      have hcard_eq := card_ballIndices_cons_eq p Y hr_pos.le
      have hN_nn : 0 ≤ N Y := Finset.sum_nonneg fun j _ ↦ ballInd_nonneg p r (Y j)
      have hquad := one_div_one_add_le_two_div_add_sq hN_nn hK_pos
      have h1 : pointRadius (Fin.cons p Y) p ≤ r + 1 / (1 + N Y) := by
        rwa [hcard_eq] at hrad_le
      linarith
    have hint_rhs : Integrable (fun Y ↦ (r + 2 / K) + 4 / K ^ 2 * (N Y - K) ^ 2)
        (uniformSampleMeasure m) :=
      (integrable_const (r + 2 / K)).add (hint_sq.const_mul (4 / K ^ 2))
    have hint_le : ∫ Y, pointRadius (Fin.cons p Y) p ∂uniformSampleMeasure m ≤
        (r + 2 / K) + 4 / K ^ 2 * ∫ Y, (N Y - K) ^ 2 ∂uniformSampleMeasure m := by
      refine (integral_mono (integrable_pointRadius_cons m p (uniformSampleMeasure m))
        hint_rhs hpointwise).trans_eq ?_
      rw [integral_add (integrable_const (r + 2 / K)) (hint_sq.const_mul (4 / K ^ 2)),
        integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul,
        integral_const_mul]
    have h6K : (r + 2 / K) + 4 / K ^ 2 * ∫ Y, (N Y - K) ^ 2 ∂uniformSampleMeasure m ≤
        r + 6 / K := by
      have h1 : 4 / K ^ 2 * ∫ Y, (N Y - K) ^ 2 ∂uniformSampleMeasure m ≤ 4 / K ^ 2 * K :=
        mul_le_mul_of_nonneg_left hvar_le (by positivity)
      have h2 : 4 / K ^ 2 * K = 4 / K := by
        field_simp
      have h1' : 4 / K ^ 2 * ∫ Y, (N Y - K) ^ 2 ∂uniformSampleMeasure m ≤ 4 / K :=
        h1.trans_eq h2
      calc (r + 2 / K) + 4 / K ^ 2 * ∫ Y, (N Y - K) ^ 2 ∂uniformSampleMeasure m
          ≤ (r + 2 / K) + 4 / K := add_le_add_right h1' (r + 2 / K)
        _ = r + 6 / K := by ring
    have h6K_le : 6 / K ≤ 48 * r := by
      have ha_le_2m : a ≤ 2 * (m : ℝ) := by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        dsimp only [a]
        linarith
      have hK_ge : a * r ^ 2 / 8 ≤ K := by
        dsimp only [K]
        calc a * r ^ 2 / 8 ≤ (2 * (m : ℝ)) * r ^ 2 / 8 := by nlinarith
          _ = (m : ℝ) * (r ^ 2 / 4) := by ring
          _ ≤ (m : ℝ) * q := mul_le_mul_of_nonneg_left hq_ge (Nat.cast_nonneg m)
      rw [div_le_iff₀ hK_pos]
      calc (6 : ℝ) = 48 * (a * r ^ 3) / 8 := by rw [har3]; norm_num
        _ = 48 * r * (a * r ^ 2 / 8) := by ring
        _ ≤ 48 * r * K := mul_le_mul_of_nonneg_left hK_ge (by positivity)
    have h49 : r + 6 / K ≤ 49 * ((m : ℝ) + 1) ^ (-(1 / 3 : ℝ)) := by
      dsimp only [r, a] at h6K_le ⊢
      linarith
    exact hint_le.trans (h6K.trans h49)

/-! ### 2. Theorem 2.5 (`\label{thm:expectation}`): $\mathbb{E}[C_n] = \Theta(n^{2/3})$ -/

/-- Integrability of `facilityLocationCost` under `uniformSampleMeasure n`. -/
theorem integrable_facilityLocationCost (n : ℕ) :
    Integrable (facilityLocationCost (n := n)) (uniformSampleMeasure n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hconst : ∀ X : Fin 0 → EuclideanSpace ℝ (Fin 2), facilityLocationCost X = 1 := fun X ↦ by
      rw [facilityLocationCost_eq_indexed]
      refine le_antisymm ?_ (one_le_indexedFacilityLocationCost Finset.univ X)
      refine (indexedFacilityLocationCost_le_of_isAdmissible Finset.univ X
        isAdmissibleFacilitySet_singleton_zero).trans ?_
      simp [indexedFacilityCost_def]
    have hEq : (facilityLocationCost (n := 0)) = fun _ ↦ (1 : ℝ) := funext hconst
    rw [hEq]
    exact integrable_const 1
  · refine Integrable.of_bound (measurable_facilityLocationCost n).aestronglyMeasurable
      (5 * (n : ℝ) ^ (2 / 3 : ℝ)) ?_
    filter_upwards [ae_forall_mem_unitSquare_uniformSampleMeasure n] with X hX
    have hnn : 0 ≤ facilityLocationCost X := by
      rw [facilityLocationCost_eq_indexed]
      exact indexedFacilityLocationCost_nonneg Finset.univ X
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact facilityLocationCost_le_five_mul_rpow_two_thirds hn hX

private lemma pointRadius_comp_equiv {n : ℕ} (e : Fin n ≃ Fin n)
    (X : Fin n → EuclideanSpace ℝ (Fin 2)) (p : EuclideanSpace ℝ (Fin 2)) :
    pointRadius (X ∘ e) p = pointRadius X p := by
  rw [pointRadius_def, pointRadius_def]
  congr 1
  ext r
  have hsum : tupleRadiusSum (X ∘ e) p r = tupleRadiusSum X p r := by
    rw [tupleRadiusSum_eq_indexedRadiusSum, tupleRadiusSum_eq_indexedRadiusSum,
      indexedRadiusSum_eq_sum_max, indexedRadiusSum_eq_sum_max]
    exact Equiv.sum_comp e (fun j ↦ max (r - ‖p - X j‖) 0)
  simp [hsum]

/-- For every `i : Fin (m + 1)`, the expected value of `pointRadius X (X i)` under
`uniformSampleMeasure (m + 1)` equals the expected value of `pointRadius X (X 0)`. -/
theorem integral_pointRadius_eval_eq_zero {m : ℕ} (i : Fin (m + 1)) :
    ∫ X, pointRadius X (X i) ∂uniformSampleMeasure (m + 1) =
      ∫ X, pointRadius X (X 0) ∂uniformSampleMeasure (m + 1) := by
  let e : Fin (m + 1) ≃ Fin (m + 1) := Equiv.swap (0 : Fin (m + 1)) i
  have hmp : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) ↦ EuclideanSpace ℝ (Fin 2)) e)
      (uniformSampleMeasure (m + 1)) (uniformSampleMeasure (m + 1)) := by
    simpa [uniformSampleMeasure_def] using
      MeasureTheory.measurePreserving_piCongrLeft
        (fun _ : Fin (m + 1) ↦ uniformSquareMeasure) e
  have hcomp : ∫ X, pointRadius X (X i) ∂uniformSampleMeasure (m + 1) =
      ∫ Y, pointRadius
        (MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) ↦ EuclideanSpace ℝ (Fin 2)) e Y)
        (MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) ↦ EuclideanSpace ℝ (Fin 2)) e Y i)
        ∂uniformSampleMeasure (m + 1) :=
    (hmp.integral_comp'
      (g := fun X : Fin (m + 1) → EuclideanSpace ℝ (Fin 2) ↦ pointRadius X (X i))).symm
  rw [hcomp]
  refine integral_congr_ae (ae_of_all _ fun Y ↦ ?_)
  dsimp only
  have hEqFun :
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) ↦ EuclideanSpace ℝ (Fin 2)) e Y :
        Fin (m + 1) → EuclideanSpace ℝ (Fin 2)) = Y ∘ e.symm := by
    ext k
    simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  rw [hEqFun, pointRadius_comp_equiv e.symm Y]
  simp [e]

/-- Expected value bounds for `pointRadius X (X i)` under `uniformSampleMeasure (m + 1)`:
$\frac{1}{8} (m + 1)^{-1/3} \le \mathbb{E}[r_{X_i}] \le 49 (m + 1)^{-1/3}$. -/
theorem integral_pointRadius_eval_bounds (m : ℕ) (i : Fin (m + 1)) :
    (1 / 8 : ℝ) * ((m : ℝ) + 1) ^ (-(1 / 3 : ℝ)) ≤
        ∫ X, pointRadius X (X i) ∂uniformSampleMeasure (m + 1) ∧
      ∫ X, pointRadius X (X i) ∂uniformSampleMeasure (m + 1) ≤
        49 * ((m : ℝ) + 1) ^ (-(1 / 3 : ℝ)) := by
  rw [integral_pointRadius_eval_eq_zero i]
  let F : (Fin (m + 1) → EuclideanSpace ℝ (Fin 2)) → ℝ := fun X ↦ pointRadius X (X 0)
  have hF_meas : Measurable F := measurable_pointRadius_eval 0
  have hF_bound : ∀ X, |F X| ≤ 1 := fun X ↦ by
    dsimp only [F]
    rw [abs_of_nonneg (pointRadius_nonneg X (X 0))]
    exact pointRadius_le_one X 0
  have hF_int_prod : Integrable
      (fun p : EuclideanSpace ℝ (Fin 2) × (Fin m → EuclideanSpace ℝ (Fin 2)) ↦
        F (Fin.cons p.1 p.2))
      (uniformSquareMeasure.prod (uniformSampleMeasure m)) := by
    simpa only [uniformSampleMeasure_def] using
      MeasureTheory.Measure.integrable_comp_finCons_of_abs_le uniformSquareMeasure hF_meas hF_bound
  have hFubini : ∫ X, F X ∂uniformSampleMeasure (m + 1) =
      ∫ p, (∫ Y, pointRadius (Fin.cons p Y) p ∂uniformSampleMeasure m) ∂uniformSquareMeasure := by
    have h1 := TauCeti.integral_pi_succ (fun _ : Fin (m + 1) ↦ uniformSquareMeasure) F
    have h2 : ∫ q : EuclideanSpace ℝ (Fin 2) × (Fin m → EuclideanSpace ℝ (Fin 2)),
        F ((MeasurableEquiv.piFinSuccAbove
          (fun _ : Fin (m + 1) ↦ EuclideanSpace ℝ (Fin 2)) 0).symm q)
        ∂(uniformSquareMeasure.prod (uniformSampleMeasure m)) =
        ∫ q : EuclideanSpace ℝ (Fin 2) × (Fin m → EuclideanSpace ℝ (Fin 2)),
          F (Fin.cons q.1 q.2)
          ∂(uniformSquareMeasure.prod (uniformSampleMeasure m)) := by
      refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
      simp
    rw [uniformSampleMeasure_def, h1, ← uniformSampleMeasure_def, h2,
      integral_prod _ hF_int_prod]
    rfl
  rw [hFubini]
  have hint_inner : Integrable
      (fun p : EuclideanSpace ℝ (Fin 2) ↦
        ∫ Y, pointRadius (Fin.cons p Y) p ∂uniformSampleMeasure m)
      uniformSquareMeasure := hF_int_prod.integral_prod_left
  constructor
  · calc (1 / 8 : ℝ) * ((m : ℝ) + 1) ^ (-(1 / 3 : ℝ))
        = ∫ _p, (1 / 8 : ℝ) * ((m : ℝ) + 1) ^ (-(1 / 3 : ℝ)) ∂uniformSquareMeasure := by simp
      _ ≤ ∫ p, (∫ Y, pointRadius (Fin.cons p Y) p ∂uniformSampleMeasure m)
            ∂uniformSquareMeasure :=
          integral_mono (integrable_const _) hint_inner fun p ↦
            le_integral_pointRadius_cons m p
  · calc ∫ p, (∫ Y, pointRadius (Fin.cons p Y) p ∂uniformSampleMeasure m)
          ∂uniformSquareMeasure
        ≤ ∫ _p, 49 * ((m : ℝ) + 1) ^ (-(1 / 3 : ℝ)) ∂uniformSquareMeasure := by
          refine integral_mono_ae hint_inner (integrable_const _) ?_
          filter_upwards [ae_mem_unitSquare_uniformSquareMeasure] with p hp
          exact integral_pointRadius_cons_le m hp
      _ = 49 * ((m : ℝ) + 1) ^ (-(1 / 3 : ℝ)) := by simp

/-- Explicit universal-constant expectation bounds for the facility location cost of `n ≥ 1`
i.i.d. uniform points in $[0, 1]^2$:
$\frac{1}{24} n^{2/3} \le \mathbb{E}[C_n] \le 5 n^{2/3}$. -/
theorem expectation_facilityLocationCost_bounds {n : ℕ} (hn : 0 < n) :
    (1 / 24 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) ≤
        ∫ X, facilityLocationCost X ∂uniformSampleMeasure n ∧
      ∫ X, facilityLocationCost X ∂uniformSampleMeasure n ≤
        5 * (n : ℝ) ^ (2 / 3 : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have ha_pos : (0 : ℝ) < ((m : ℝ) + 1) := by positivity
  have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  constructor
  · have hint_rad : ∀ i : Fin (m + 1),
        Integrable (fun X : Fin (m + 1) → EuclideanSpace ℝ (Fin 2) ↦ pointRadius X (X i))
          (uniformSampleMeasure (m + 1)) := fun i ↦
      Integrable.of_bound (measurable_pointRadius_eval i).aestronglyMeasurable 1
        (ae_of_all _ fun X ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (pointRadius_nonneg X (X i))]
          exact pointRadius_le_one X i)
    have hint_sum : Integrable
        (fun X : Fin (m + 1) → EuclideanSpace ℝ (Fin 2) ↦
          (1 / 3 : ℝ) * ∑ i : Fin (m + 1), pointRadius X (X i))
        (uniformSampleMeasure (m + 1)) :=
      (integrable_finsetSum _ fun i _ ↦ hint_rad i).const_mul (1 / 3)
    have hle_cost : ∫ X, (1 / 3 : ℝ) * (∑ i : Fin (m + 1), pointRadius X (X i))
          ∂uniformSampleMeasure (m + 1) ≤
        ∫ X, facilityLocationCost X ∂uniformSampleMeasure (m + 1) := by
      refine integral_mono_ae hint_sum (integrable_facilityLocationCost (m + 1)) ?_
      filter_upwards [ae_forall_mem_unitSquare_uniformSampleMeasure (m + 1)] with X hX
      exact (facilityLocationCost_bounds (Nat.succ_pos m) hX).1
    have hsum_ge : (1 / 8 : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) ≤
        ∫ X, (∑ i : Fin (m + 1), pointRadius X (X i)) ∂uniformSampleMeasure (m + 1) := by
      rw [integral_finsetSum _ fun i _ ↦ hint_rad i, hcast,
        rpow_two_thirds_eq_mul_rpow_neg_one_third ha_pos]
      calc (1 / 8 : ℝ) * (((m : ℝ) + 1) * ((m : ℝ) + 1) ^ (-(1 / 3 : ℝ)))
          = ∑ _i : Fin (m + 1), (1 / 8 : ℝ) * ((m : ℝ) + 1) ^ (-(1 / 3 : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcast]
            ring
        _ ≤ ∑ i : Fin (m + 1), ∫ X, pointRadius X (X i) ∂uniformSampleMeasure (m + 1) :=
            Finset.sum_le_sum fun i _ ↦ (integral_pointRadius_eval_bounds m i).1
    rw [integral_const_mul] at hle_cost
    linarith
  · calc ∫ X, facilityLocationCost X ∂uniformSampleMeasure (m + 1)
        ≤ ∫ _X, 5 * ((m + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) ∂uniformSampleMeasure (m + 1) := by
          refine integral_mono_ae (integrable_facilityLocationCost (m + 1))
            (integrable_const _) ?_
          filter_upwards [ae_forall_mem_unitSquare_uniformSampleMeasure (m + 1)] with X hX
          exact facilityLocationCost_le_five_mul_rpow_two_thirds (Nat.succ_pos m) hX
      _ = 5 * ((m + 1 : ℕ) : ℝ) ^ (2 / 3 : ℝ) := by simp

/-- **Theorem 2.5 (`\label{thm:expectation}`)**: the expected value of the facility location
objective for $n$ i.i.d. uniform points in $[0, 1]^2$ satisfies $\mathbb{E}[C_n] = \Theta(n^{2/3})$:
there exist universal constants $c, C > 0$ such that for all $n \ge 1$,
$c n^{2/3} \le \mathbb{E}[C_n] \le C n^{2/3}$. -/
theorem exists_const_expectation_facilityLocationCost_bounds :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ n : ℕ, 0 < n →
        c * (n : ℝ) ^ (2 / 3 : ℝ) ≤
            ∫ X, facilityLocationCost X ∂uniformSampleMeasure n ∧
          ∫ X, facilityLocationCost X ∂uniformSampleMeasure n ≤
            C * (n : ℝ) ^ (2 / 3 : ℝ) :=
  ⟨1 / 24, 5, by norm_num, by norm_num, fun _ hn ↦ expectation_facilityLocationCost_bounds hn⟩

end Papers.arxiv_2012_04488
