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

public import Papers.arxiv_2012_04488.KMedianRelocation
public import Papers.arxiv_2012_04488.InsertionAndMartingale

import Mathlib.Probability.HasLaw
import TauCeti.MeasureTheory.Integral.Pi

/-!
# $k$-Median Concentration on $[0, 1]^2$ (`Theorem B in \cite{median}`)

This module formalizes and proves under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) the $k$-median concentration inequality on $[0, 1]^2 \subseteq \mathbb{R}^2$ stated
in Section 1 (`Theorem B in \cite{median}`, lines 155–161) of Sandeep Silwal, *A Concentration
Inequality for the Facility Location Problem* (`arXiv:2012.04488v2`), building on the $k$-median
objective, regularity, and deterministic relocation bounds in
`Papers.«arxiv-2012.04488».KMedianRelocation` and the Doob-martingale inequality in
`Papers.«arxiv-2012.04488».InsertionAndMartingale`.

## Main declarations

* Re-exported from `Papers.«arxiv-2012.04488».KMedianRelocation`: `IsAdmissibleKMedianSet`,
  `kMedianSetCost`, `kMedianCost`, `IsOptimalKMedianSet`, `exists_isOptimalKMedianSet`,
  `kMedianCost_cons_sub_le`, `card_ballIndices_mul_le_of_le_infDist`.
* Concentration & witness: `kMedian_concentration_uniform` (prefactor `2` for all $t \ge 0$),
  `kMedian_concentration_uniform_large_dev` (prefactor `1` for $t \ge K \sqrt{n / k}$),
  `kMedianBenchmarkConfig8`, `kMedian_nonvacuity_witness`.

## Source correspondence

* `main.tex` (`arXiv:2012.04488v2`):
  - Section 1 (`Theorem B in \cite{median}`, lines 155–161):
    `kMedian_concentration_uniform`, `kMedian_concentration_uniform_large_dev`.

## Formalization Notes

The literal statement of `Theorem B in \cite{median}` (`main.tex`,
lines 158–161) omits the leading factor `2` (or large-deviation threshold $t \ge K \sqrt{n / k}$);
we formalize both the all-$t \ge 0$ concentration bound with prefactor `2`
(`kMedian_concentration_uniform`) and the prefactor-`1` large-deviation bound
(`kMedian_concentration_uniform_large_dev`), together with the trivial zero-cost regime $n \le k$.
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2012_04488

/-! ### Chebyshev Expectation Bound and Doob-Martingale Concentration -/

private lemma integral_ballCount_sub_sq_le (s : ℕ) (p : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    let q := (uniformSquareMeasure (Metric.closedBall p r)).toReal
    let K := (s : ℝ) * q
    let N : (Fin s → EuclideanSpace ℝ (Fin 2)) → ℝ :=
      fun W ↦ ∑ j : Fin s, (Metric.closedBall p r).indicator 1 (W j)
    Integrable (fun W ↦ (N W - K) ^ 2) (uniformSampleMeasure s) ∧
      ∫ W, (N W - K) ^ 2 ∂uniformSampleMeasure s ≤ K := by
  intro q K N
  let b : EuclideanSpace ℝ (Fin 2) → ℝ := (Metric.closedBall p r).indicator 1
  let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ b x - q
  have hb_meas : Measurable b := measurable_const.indicator measurableSet_closedBall
  have hb_nn : ∀ x, 0 ≤ b x := fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hb_le1 : ∀ x, b x ≤ 1 := fun x ↦ by
    classical
    dsimp only [b]
    rw [Set.indicator_apply]
    split_ifs <;> simp
  have hb_int : Integrable b uniformSquareMeasure :=
    Integrable.of_bound hb_meas.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hb_nn x)]; exact hb_le1 x)
  have hb_mean : ∫ x, b x ∂uniformSquareMeasure = q := by
    dsimp only [b, q]; rw [integral_indicator_one measurableSet_closedBall, Measure.real_def]
  have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
  have hq1 : q ≤ 1 := by
    simpa only [q, Measure.real_def] using
      (measureReal_mono (μ := uniformSquareMeasure) (Set.subset_univ _)).trans_eq probReal_univ
  have hh_meas : Measurable h := hb_meas.sub measurable_const
  have hh_bound : ∀ x, |h x| ≤ 1 := fun x ↦ by
    dsimp only [h]
    rw [abs_le]
    exact ⟨by linarith [hb_nn x, hq1], by linarith [hb_le1 x, hq0]⟩
  have hh_mean_zero : ∫ x, h x ∂uniformSquareMeasure = 0 := by
    dsimp only [h]
    rw [integral_sub hb_int (integrable_const q), hb_mean, integral_const, Measure.real_def,
      measure_univ, ENNReal.toReal_one, one_smul, sub_self]
  have hh_sq_int : ∫ x, h x * h x ∂uniformSquareMeasure ≤ q := by
    have hb_sq : ∀ x, b x * b x = b x := fun x ↦ by
      dsimp only [b]; by_cases hx : x ∈ Metric.closedBall p r <;> simp [hx]
    have hEq : (fun x ↦ h x * h x) = fun x ↦ (1 - 2 * q) * b x + q ^ 2 := funext fun x ↦ by
      dsimp only [h]; linear_combination (norm := ring) hb_sq x
    rw [hEq, integral_add (hb_int.const_mul (1 - 2 * q)) (integrable_const (q ^ 2)),
      integral_const_mul, hb_mean, integral_const, Measure.real_def, measure_univ,
      ENNReal.toReal_one, one_smul]
    nlinarith [sq_nonneg q]
  have hpair_int : ∀ i j : Fin s,
      Integrable (fun W : Fin s → EuclideanSpace ℝ (Fin 2) ↦ h (W i) * h (W j))
        (uniformSampleMeasure s) := fun i j ↦
    Integrable.of_bound
      ((hh_meas.comp (measurable_pi_apply i)).mul
        (hh_meas.comp (measurable_pi_apply j))).aestronglyMeasurable 1
      (ae_of_all _ fun W ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        nlinarith [hh_bound (W i), hh_bound (W j), abs_nonneg (h (W i)), abs_nonneg (h (W j))])
  have hpair_eval : ∀ i j : Fin s,
      ∫ W, h (W i) * h (W j) ∂uniformSampleMeasure s =
        if i = j then ∫ x, h x * h x ∂uniformSquareMeasure else 0 := fun i j ↦ by
    split_ifs with hij
    · subst hij; rw [uniformSampleMeasure_def]
      exact (MeasureTheory.measurePreserving_eval
        (fun _ : Fin s ↦ uniformSquareMeasure) i).hasLaw.integral_comp
        (f := fun x ↦ h x * h x) (hh_meas.mul hh_meas).aestronglyMeasurable
    · rw [uniformSampleMeasure_def]
      exact ((TauCeti.measurePreserving_eval_pair
        (fun _ : Fin s ↦ uniformSquareMeasure) hij).hasLaw.integral_comp
        (f := fun ab : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ h ab.1 * h ab.2)
        ((hh_meas.comp measurable_fst).mul
          (hh_meas.comp measurable_snd)).aestronglyMeasurable).trans
        (by rw [integral_prod_mul h h, hh_mean_zero, zero_mul])
  have hsq_expand : (fun W ↦ (N W - K) ^ 2) =
      fun W ↦ ∑ i : Fin s, ∑ j : Fin s, h (W i) * h (W j) := funext fun W ↦ by
    have hN_sub : N W - K = ∑ j : Fin s, h (W j) := by
      dsimp only [N, K, h, b]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    rw [hN_sub, sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  have hint_sq : Integrable (fun W ↦ (N W - K) ^ 2) (uniformSampleMeasure s) := by
    rw [hsq_expand]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hpair_int i j
  refine ⟨hint_sq, ?_⟩
  rw [hsq_expand, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hpair_int i j]
  calc ∑ i : Fin s, ∫ W, (∑ j : Fin s, h (W i) * h (W j)) ∂uniformSampleMeasure s
      = ∑ i : Fin s, ∑ j : Fin s, ∫ W, h (W i) * h (W j) ∂uniformSampleMeasure s :=
        Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hpair_int i j
    _ = ∑ _i : Fin s, ∫ x, h x * h x ∂uniformSquareMeasure := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [hpair_eval i]
    _ ≤ ∑ _i : Fin s, q := Finset.sum_le_sum fun _ _ ↦ hh_sq_int
    _ = K := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma mem_unitSquare_append {r s : ℕ} {Z : Fin r → EuclideanSpace ℝ (Fin 2)}
    {W : Fin s → EuclideanSpace ℝ (Fin 2)} (hZ : ∀ j, Z j ∈ unitSquare)
    (hW : ∀ j, W j ∈ unitSquare) : ∀ j : Fin (r + s), Fin.append Z W j ∈ unitSquare :=
  Fin.addCases (fun a ↦ by simpa only [Fin.append_left] using hZ a)
    (fun b ↦ by simpa only [Fin.append_right] using hW b)

private lemma integrable_kMedianCost_append_cons {k r s : ℕ} (hk : 0 < k)
    (Z : Fin r → EuclideanSpace ℝ (Fin 2)) (p : EuclideanSpace ℝ (Fin 2))
    (hZ : ∀ j, Z j ∈ unitSquare) (hp : p ∈ unitSquare) :
    Integrable (fun W : Fin s → EuclideanSpace ℝ (Fin 2) ↦
      kMedianCost k (Fin.cons p (Fin.append Z W))) (uniformSampleMeasure s) := by
  have hcont : Continuous (fun W : Fin s → EuclideanSpace ℝ (Fin 2) ↦
      kMedianCost k (Fin.cons p (Fin.append Z W))) :=
    (continuous_kMedianCost k (r + s + 1)).comp (continuous_pi fun i ↦
      Fin.cases (by simpa only [Fin.cons_zero] using continuous_const)
        (fun j ↦ by
          simp only [Fin.cons_succ]
          exact Fin.addCases (fun _ ↦ by simpa only [Fin.append_left] using continuous_const)
            (fun b ↦ by simpa only [Fin.append_right] using continuous_apply b) j) i)
  refine Integrable.of_bound hcont.aestronglyMeasurable (((r + s + 1 : ℕ) : ℝ) * Real.sqrt 2) ?_
  filter_upwards [ae_forall_mem_unitSquare_uniformSampleMeasure s] with W hW
  rw [Real.norm_eq_abs, abs_of_nonneg (kMedianCost_nonneg k _)]
  exact kMedianCost_le_sqrt_two_mul hk (Fin.cases hp (mem_unitSquare_append hZ hW))

private lemma integrable_kMedianCost_append {k r s : ℕ} (hk : 0 < k)
    (Z : Fin r → EuclideanSpace ℝ (Fin 2)) (hZ : ∀ j, Z j ∈ unitSquare) :
    Integrable (fun W : Fin s → EuclideanSpace ℝ (Fin 2) ↦
      kMedianCost k (Fin.append Z W)) (uniformSampleMeasure s) := by
  have hcont : Continuous (fun W : Fin s → EuclideanSpace ℝ (Fin 2) ↦
      kMedianCost k (Fin.append Z W)) :=
    (continuous_kMedianCost k (r + s)).comp (continuous_pi fun j ↦
      Fin.addCases (fun _ ↦ by simpa only [Fin.append_left] using continuous_const)
        (fun b ↦ by simpa only [Fin.append_right] using continuous_apply b) j)
  refine Integrable.of_bound hcont.aestronglyMeasurable (((r + s : ℕ) : ℝ) * Real.sqrt 2) ?_
  filter_upwards [ae_forall_mem_unitSquare_uniformSampleMeasure s] with W hW
  rw [Real.norm_eq_abs, abs_of_nonneg (kMedianCost_nonneg k _)]
  exact kMedianCost_le_sqrt_two_mul hk (mem_unitSquare_append hZ hW)

private noncomputable def kMedianOsc (k n s : ℕ) : ℝ :=
  27 * ((n : ℝ) / ((s : ℝ) + 1)) ^ (1 / 3 : ℝ) * (k : ℝ) ^ (-(1 / 2 : ℝ))

private lemma integral_kMedianCost_cons_sub_zero_le {k n r : ℕ} (hk : 0 < k) (hkn : k < n)
    (hr : r + (0 + 1) = n) {Z : Fin r → EuclideanSpace ℝ (Fin 2)} (hZ : ∀ j, Z j ∈ unitSquare)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ unitSquare) :
    ∫ W, (kMedianCost k (Fin.cons p (Fin.append Z W)) - kMedianCost k (Fin.append Z W))
        ∂uniformSampleMeasure 0 ≤ kMedianOsc k n 0 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_trans hk hkn)
  have hrs_real : ((r : ℝ) + 1) = (n : ℝ) := by exact_mod_cast hr
  let D : (Fin 0 → EuclideanSpace ℝ (Fin 2)) → ℝ :=
    fun W ↦ kMedianCost k (Fin.cons p (Fin.append Z W)) - kMedianCost k (Fin.append Z W)
  have hD_int : Integrable D (uniformSampleMeasure 0) :=
    (integrable_kMedianCost_append_cons hk Z p hZ hp).sub (integrable_kMedianCost_append hk Z hZ)
  have hosc0 : kMedianOsc k n 0 = 27 * (n : ℝ) ^ (1 / 3 : ℝ) * (k : ℝ) ^ (-(1 / 2 : ℝ)) := by
    simp only [kMedianOsc, Nat.cast_zero, zero_add, div_one]
  by_cases hkn23 : (k : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ)
  · have hD_le : ∀ᵐ W ∂uniformSampleMeasure 0, D W ≤ Real.sqrt 2 := by
      filter_upwards [ae_forall_mem_unitSquare_uniformSampleMeasure 0] with W _
      obtain ⟨F, hF⟩ := exists_isOptimalKMedianSet hk (Fin.append Z W)
      obtain ⟨hF_adm, _⟩ := isOptimalKMedianSet_iff.mp hF
      obtain ⟨hF_card, hF_sub⟩ := isAdmissibleKMedianSet_iff.mp hF_adm
      obtain ⟨f₀, hf₀⟩ := Finset.card_pos.mp (by rw [hF_card]; exact hk)
      exact (kMedianCost_cons_sub_le_infDist hF p).trans
        ((infDist_le_norm_sub_of_mem hf₀ p).trans
          (dist_le_sqrt_two_of_mem_unitSquare hp (hF_sub (Finset.mem_coe.mpr hf₀))))
    have h12_le : (k : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
      have h := Real.rpow_le_rpow hk_pos.le hkn23 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_mul hn_pos.le, show (2 / 3 : ℝ) * (1 / 2 : ℝ) = 1 / 3 by norm_num] at h
      exact h
    have h1_le : 1 ≤ (n : ℝ) ^ (1 / 3 : ℝ) * (k : ℝ) ^ (-(1 / 2 : ℝ)) := by
      calc (1 : ℝ) = (k : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) ^ (-(1 / 2 : ℝ)) := by
            rw [← Real.rpow_add hk_pos]; norm_num
        _ ≤ (n : ℝ) ^ (1 / 3 : ℝ) * (k : ℝ) ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right h12_le (Real.rpow_nonneg hk_pos.le _)
    have hsqrt2_le27 : Real.sqrt 2 ≤ 27 := by
      calc Real.sqrt 2 ≤ Real.sqrt (27 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
        _ = 27 := Real.sqrt_sq (by norm_num)
    calc ∫ W, D W ∂uniformSampleMeasure 0
        ≤ ∫ _W, Real.sqrt 2 ∂uniformSampleMeasure 0 :=
          integral_mono_ae hD_int (integrable_const _) hD_le
      _ = Real.sqrt 2 := by simp
      _ ≤ 27 * 1 := by linarith
      _ ≤ 27 * ((n : ℝ) ^ (1 / 3 : ℝ) * (k : ℝ) ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left h1_le (by norm_num)
      _ = kMedianOsc k n 0 := by rw [hosc0]; ring
  · have h23_lt : (n : ℝ) ^ (2 / 3 : ℝ) < (k : ℝ) := lt_of_not_ge hkn23
    have hD_le : ∀ᵐ W ∂uniformSampleMeasure 0, D W ≤ 8 * (n : ℝ) / (k : ℝ) ^ (3 / 2 : ℝ) := by
      filter_upwards [ae_forall_mem_unitSquare_uniformSampleMeasure 0] with W hW
      have hrel := kMedianCost_cons_sub_le hk (mem_unitSquare_append hZ hW) hp
      change D W ≤ 8 * ((r : ℝ) + 1) / (k : ℝ) ^ (3 / 2 : ℝ) at hrel
      rwa [hrs_real] at hrel
    have hk32 : (k : ℝ) ^ (3 / 2 : ℝ) = (k : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ) := by
      calc (k : ℝ) ^ (3 / 2 : ℝ) = (k : ℝ) ^ ((1 : ℝ) + 1 / 2) := by norm_num
        _ = (k : ℝ) ^ (1 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_add hk_pos _ _
        _ = (k : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
    have hn23_pos : 0 < (n : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hn_pos _
    have hdiv : 8 * (n : ℝ) / (k : ℝ) ≤ 8 * (n : ℝ) ^ (1 / 3 : ℝ) := by
      have h1 := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 8 * (n : ℝ) by positivity)
        hn23_pos h23_lt.le
      have hn1 : (n : ℝ) = (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have h2 : 8 * (n : ℝ) / (n : ℝ) ^ (2 / 3 : ℝ) = 8 * (n : ℝ) ^ (1 / 3 : ℝ) := by
        rw [div_eq_iff hn23_pos.ne']
        linear_combination 8 * hn1
      linarith
    have hconst : ∫ _W : Fin 0 → EuclideanSpace ℝ (Fin 2),
        8 * (n : ℝ) / (k : ℝ) ^ (3 / 2 : ℝ) ∂uniformSampleMeasure 0 =
        8 * (n : ℝ) / (k : ℝ) ^ (3 / 2 : ℝ) := by
      rw [integral_const, probReal_univ, one_smul]
    calc ∫ W, D W ∂uniformSampleMeasure 0
        ≤ ∫ _W, 8 * (n : ℝ) / (k : ℝ) ^ (3 / 2 : ℝ) ∂uniformSampleMeasure 0 :=
          integral_mono_ae hD_int (integrable_const _) hD_le
      _ = (8 * (n : ℝ) / (k : ℝ)) * (k : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [hconst, hk32, Real.rpow_neg hk_pos.le]; ring
      _ ≤ (27 * (n : ℝ) ^ (1 / 3 : ℝ)) * (k : ℝ) ^ (-(1 / 2 : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hk_pos.le _)
          linarith [Real.rpow_nonneg hn_pos.le (1 / 3 : ℝ)]
      _ = kMedianOsc k n 0 := by rw [hosc0]

private lemma integral_kMedianCost_cons_sub_pos_le {k n r s : ℕ} (hk : 0 < k) (hkn : k < n)
    (hs : 0 < s) (hrs : r + (s + 1) = n) {Z : Fin r → EuclideanSpace ℝ (Fin 2)}
    (hZ : ∀ j, Z j ∈ unitSquare) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ unitSquare) :
    ∫ W, (kMedianCost k (Fin.cons p (Fin.append Z W)) - kMedianCost k (Fin.append Z W))
        ∂uniformSampleMeasure s ≤ kMedianOsc k n s := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_trans hk hkn)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hrs_real : ((r + s : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hrs
  let D : (Fin s → EuclideanSpace ℝ (Fin 2)) → ℝ :=
    fun W ↦ kMedianCost k (Fin.cons p (Fin.append Z W)) - kMedianCost k (Fin.append Z W)
  have hD_int : Integrable D (uniformSampleMeasure s) :=
    (integrable_kMedianCost_append_cons hk Z p hZ hp).sub (integrable_kMedianCost_append hk Z hZ)
  let rad : ℝ := 4 * ((n : ℝ) / (s : ℝ)) ^ (1 / 3 : ℝ) * (k : ℝ) ^ (-(1 / 2 : ℝ))
  have hrad_pos : 0 < rad := by positivity
  have hns_le : ((n : ℝ) / (s : ℝ)) ^ (1 / 3 : ℝ) ≤
      2 ^ (1 / 3 : ℝ) * ((n : ℝ) / ((s : ℝ) + 1)) ^ (1 / 3 : ℝ) := by
    have hs1 : (s : ℝ) + 1 ≤ 2 * (s : ℝ) := by
      have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
      linarith
    have hdiv : (n : ℝ) / (s : ℝ) ≤ 2 * ((n : ℝ) / ((s : ℝ) + 1)) := by
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      calc (n : ℝ) / (s : ℝ) * ((s : ℝ) + 1)
          ≤ (n : ℝ) / (s : ℝ) * (2 * (s : ℝ)) := mul_le_mul_of_nonneg_left hs1 (by positivity)
        _ = 2 * (n : ℝ) := by field_simp [hs_pos.ne']
    have hr := Real.rpow_le_rpow (by positivity) hdiv (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rwa [Real.mul_rpow (by norm_num) (by positivity)] at hr
  by_cases hrad_le : rad ≤ 1
  · set q := (uniformSquareMeasure (Metric.closedBall p rad)).toReal
    have hq_ge : rad ^ 2 / 4 ≤ q := le_uniformSquareMeasure_closedBall hp hrad_pos.le hrad_le
    have hq_pos : 0 < q := lt_of_lt_of_le (by positivity) hq_ge
    set K := (s : ℝ) * q
    have hK_pos : 0 < K := mul_pos hs_pos hq_pos
    have hK_ge : (s : ℝ) * rad ^ 2 / 4 ≤ K := by
      dsimp only [K]; linarith [mul_le_mul_of_nonneg_left hq_ge hs_pos.le]
    let N : (Fin s → EuclideanSpace ℝ (Fin 2)) → ℝ :=
      fun W ↦ ∑ j : Fin s, (Metric.closedBall p rad).indicator 1 (W j)
    have hN_meas : Measurable N := Finset.measurable_sum Finset.univ fun j _ ↦
      (measurable_const.indicator measurableSet_closedBall).comp (measurable_pi_apply j)
    obtain ⟨hint_sq, hvar_le⟩ := integral_ballCount_sub_sq_le s p rad
    let E : Set (Fin s → EuclideanSpace ℝ (Fin 2)) := {W | N W ≤ K / 2}
    have hE_meas : MeasurableSet E := hN_meas measurableSet_Iic
    have hcheb : (uniformSampleMeasure s).real E ≤ 16 / ((s : ℝ) * rad ^ 2) := by
      have hsub : E ⊆ {W | K ^ 2 / 4 ≤ (N W - K) ^ 2} := fun W hW ↦ by
        change N W ≤ K / 2 at hW; change K ^ 2 / 4 ≤ (N W - K) ^ 2; nlinarith
      have hmarkov := (mul_le_mul_of_nonneg_left
        (measureReal_mono (μ := uniformSampleMeasure s) hsub) (by positivity)).trans
        (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) hint_sq (K ^ 2 / 4))
      have h4K : (uniformSampleMeasure s).real E ≤ 4 / K := by
        have h1 := (le_div_iff₀' (by positivity : 0 < K ^ 2 / 4)).mpr (hmarkov.trans hvar_le)
        have hEq : K / (K ^ 2 / 4) = 4 / K := by field_simp [hK_pos.ne']
        linarith
      exact h4K.trans (by
        have h1 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4) (by positivity) hK_ge
        linarith [show 4 / ((s : ℝ) * rad ^ 2 / 4) = 16 / ((s : ℝ) * rad ^ 2) by ring])
    have hrad3 : (s : ℝ) * rad ^ 3 / 8 = 8 * (n : ℝ) / (k : ℝ) ^ (3 / 2 : ℝ) := by
      have hrpow3 : (((n : ℝ) / (s : ℝ)) ^ (1 / 3 : ℝ)) ^ 3 = (n : ℝ) / (s : ℝ) := by
        rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]; norm_num
      have hk_neg3 : ((k : ℝ) ^ (-(1 / 2 : ℝ))) ^ 3 = (k : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hk_pos.le]; norm_num
      dsimp only [rad]; rw [mul_pow, mul_pow, hrpow3, hk_neg3, Real.rpow_neg hk_pos.le]
      field_simp [hs_pos.ne']; ring
    have hD_ae_le : ∀ᵐ W ∂uniformSampleMeasure s,
        D W ≤ 3 * rad + (8 * (n : ℝ) / (k : ℝ) ^ (3 / 2 : ℝ)) * E.indicator 1 W := by
      filter_upwards [ae_forall_mem_unitSquare_uniformSampleMeasure s] with W hW
      have hSW := mem_unitSquare_append hZ hW
      by_cases hWE : W ∈ E
      · rw [Set.indicator_of_mem hWE, Pi.one_apply, mul_one]
        have hrel := kMedianCost_cons_sub_le hk hSW hp
        rw [hrs_real] at hrel; linarith
      · rw [Set.indicator_of_notMem hWE, mul_zero, add_zero]
        have hNW_gt : K / 2 < N W := lt_of_not_ge hWE
        obtain ⟨F, hF⟩ := exists_isOptimalKMedianSet hk (Fin.append Z W)
        have hinf_lt : Metric.infDist p (↑F : Set (EuclideanSpace ℝ (Fin 2))) < 3 * rad := by
          by_contra hge; push Not at hge
          have hcard_mul := card_ballIndices_mul_le_of_le_infDist hk hSW hF hp hrad_pos hge
          rw [hrs_real] at hcard_mul
          have hN_eq : N W = ((ballIndices W p rad).card : ℝ) := by
            classical
            dsimp only [N]
            rw [ballIndices_def, Finset.card_filter, Nat.cast_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Set.indicator_apply, Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
            split_ifs <;> simp
          have hcard_le : (ballIndices W p rad).card ≤
              (ballIndices (Fin.append Z W) p rad).card := by
            refine Finset.card_le_card_of_injOn (Fin.natAdd r) ?_
              (fun a _ b _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
            intro j hj; rw [Finset.mem_coe, mem_ballIndices_iff] at hj ⊢
            simpa only [Fin.append_right] using hj
          have hcard_real : N W ≤ ((ballIndices (Fin.append Z W) p rad).card : ℝ) := by
            rw [hN_eq]; exact_mod_cast hcard_le
          have hr_rhs : 8 * (n : ℝ) / (k : ℝ) ^ (3 / 2 : ℝ) ≤ (K / 2) * rad := by
            rw [← hrad3, show (s : ℝ) * rad ^ 3 / 8 = ((s : ℝ) * rad ^ 2 / 8) * rad by ring]
            exact mul_le_mul_of_nonneg_right (by linarith [hK_ge]) hrad_pos.le
          nlinarith
        exact (kMedianCost_cons_sub_le_infDist hF p).trans hinf_lt.le
    have hint_ind : Integrable (E.indicator (1 : (Fin s → EuclideanSpace ℝ (Fin 2)) → ℝ))
        (uniformSampleMeasure s) := (integrable_const (1 : ℝ)).indicator hE_meas
    have hint_rhs_eq : ∫ W, (3 * rad + (8 * (n : ℝ) / (k : ℝ) ^ (3 / 2 : ℝ)) * E.indicator 1 W)
        ∂uniformSampleMeasure s =
        3 * rad + (8 * (n : ℝ) / (k : ℝ) ^ (3 / 2 : ℝ)) * (uniformSampleMeasure s).real E := by
      rw [integral_add (integrable_const _) (hint_ind.const_mul _),
        integral_const, probReal_univ, one_smul, integral_const_mul]
      congr 2; exact integral_indicator_one hE_meas
    have hint_mono : ∫ W, D W ∂uniformSampleMeasure s ≤
        3 * rad + (8 * (n : ℝ) / (k : ℝ) ^ (3 / 2 : ℝ)) * (uniformSampleMeasure s).real E :=
      (integral_mono_ae hD_int ((integrable_const (3 * rad)).add (hint_ind.const_mul _))
        hD_ae_le).trans_eq hint_rhs_eq
    have hterm2 : (8 * (n : ℝ) / (k : ℝ) ^ (3 / 2 : ℝ)) * (uniformSampleMeasure s).real E ≤
        2 * rad := by
      calc (8 * (n : ℝ) / (k : ℝ) ^ (3 / 2 : ℝ)) * (uniformSampleMeasure s).real E
          ≤ (8 * (n : ℝ) / (k : ℝ) ^ (3 / 2 : ℝ)) * (16 / ((s : ℝ) * rad ^ 2)) :=
            mul_le_mul_of_nonneg_left hcheb (by positivity)
        _ = ((s : ℝ) * rad ^ 3 / 8) * (16 / ((s : ℝ) * rad ^ 2)) := by rw [hrad3]
        _ = 2 * rad := by field_simp [hs_pos.ne', hrad_pos.ne']; ring
    have h20_le_27 : 20 * (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 27 := by
      have h23 : ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 2 := by
        rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by norm_num)]; norm_num
      have hpow : (20 * (2 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 ≤ 27 ^ 3 := by
        calc (20 * (2 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 20 ^ 3 * ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 := by ring
          _ = 20 ^ 3 * 2 := by rw [h23]
          _ ≤ 27 ^ 3 := by norm_num
      by_contra! hlt
      have hlt3 := pow_lt_pow_left₀ hlt (by norm_num) (by decide : 3 ≠ 0)
      linarith
    have h5rad : 5 * rad ≤ kMedianOsc k n s := by
      calc 5 * rad = 20 * ((n : ℝ) / (s : ℝ)) ^ (1 / 3 : ℝ) * (k : ℝ) ^ (-(1 / 2 : ℝ)) := by
            dsimp only [rad]; ring
        _ ≤ (20 * (2 : ℝ) ^ (1 / 3 : ℝ)) * ((n : ℝ) / ((s : ℝ) + 1)) ^ (1 / 3 : ℝ) *
              (k : ℝ) ^ (-(1 / 2 : ℝ)) := by
            have h1 := mul_le_mul_of_nonneg_left hns_le (by norm_num : (0 : ℝ) ≤ 20)
            have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hk_pos.le (-(1 / 2 : ℝ)))
            exact h2.trans_eq (by ring)
        _ ≤ kMedianOsc k n s := by
            dsimp only [kMedianOsc]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h20_le_27 (by positivity))
              (Real.rpow_nonneg hk_pos.le _)
    exact hint_mono.trans (by linarith)
  · have hrad_gt : 1 < rad := lt_of_not_ge hrad_le
    have hD_le : ∀ᵐ W ∂uniformSampleMeasure s, D W ≤ Real.sqrt 2 := by
      filter_upwards [ae_forall_mem_unitSquare_uniformSampleMeasure s] with W _
      obtain ⟨F, hF⟩ := exists_isOptimalKMedianSet hk (Fin.append Z W)
      obtain ⟨hF_adm, _⟩ := isOptimalKMedianSet_iff.mp hF
      obtain ⟨hF_card, hF_sub⟩ := isAdmissibleKMedianSet_iff.mp hF_adm
      obtain ⟨f₀, hf₀⟩ := Finset.card_pos.mp (by rw [hF_card]; exact hk)
      exact (kMedianCost_cons_sub_le_infDist hF p).trans
        ((infDist_le_norm_sub_of_mem hf₀ p).trans
          (dist_le_sqrt_two_of_mem_unitSquare hp (hF_sub (Finset.mem_coe.mpr hf₀))))
    have h213 : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / 3 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have hsqrt2_le2 : Real.sqrt 2 ≤ 2 := by
      calc Real.sqrt 2 ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
        _ = 2 := Real.sqrt_sq (by norm_num)
    have hsqrt2_le : Real.sqrt 2 ≤ kMedianOsc k n s := by
      calc Real.sqrt 2 ≤ Real.sqrt 2 * rad :=
            le_mul_of_one_le_right (Real.sqrt_nonneg 2) hrad_gt.le
        _ = 4 * Real.sqrt 2 * ((n : ℝ) / (s : ℝ)) ^ (1 / 3 : ℝ) * (k : ℝ) ^ (-(1 / 2 : ℝ)) := by
            dsimp only [rad]; ring
        _ ≤ 8 * ((n : ℝ) / (s : ℝ)) ^ (1 / 3 : ℝ) * (k : ℝ) ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
              (Real.rpow_nonneg hk_pos.le _)
        _ ≤ (8 * (2 : ℝ) ^ (1 / 3 : ℝ)) * ((n : ℝ) / ((s : ℝ) + 1)) ^ (1 / 3 : ℝ) *
              (k : ℝ) ^ (-(1 / 2 : ℝ)) := by
            have h1 := mul_le_mul_of_nonneg_left hns_le (by norm_num : (0 : ℝ) ≤ 8)
            have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hk_pos.le (-(1 / 2 : ℝ)))
            exact h2.trans_eq (by ring)
        _ ≤ kMedianOsc k n s := by
            dsimp only [kMedianOsc]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
              (Real.rpow_nonneg hk_pos.le _)
    calc ∫ W, D W ∂uniformSampleMeasure s
        ≤ ∫ _W, Real.sqrt 2 ∂uniformSampleMeasure s :=
          integral_mono_ae hD_int (integrable_const _) hD_le
      _ = Real.sqrt 2 := by simp
      _ ≤ kMedianOsc k n s := hsqrt2_le

private lemma integral_kMedianCost_cons_sub_le {k n r s : ℕ} (hk : 0 < k) (hkn : k < n)
    (hrs : r + (s + 1) = n) {Z : Fin r → EuclideanSpace ℝ (Fin 2)} (hZ : ∀ j, Z j ∈ unitSquare)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ unitSquare) :
    ∫ W, (kMedianCost k (Fin.cons p (Fin.append Z W)) - kMedianCost k (Fin.append Z W))
        ∂uniformSampleMeasure s ≤ kMedianOsc k n s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact integral_kMedianCost_cons_sub_zero_le hk hkn hrs hZ hp
  · exact integral_kMedianCost_cons_sub_pos_le hk hkn hs hrs hZ hp

private lemma kMedianCost_append_cons_comp_eq {k n r s : ℕ} (hrs : r + (s + 1) = n)
    (Z : Fin r → EuclideanSpace ℝ (Fin 2)) (p : EuclideanSpace ℝ (Fin 2))
    (W : Fin s → EuclideanSpace ℝ (Fin 2)) :
    kMedianCost k (Fin.append Z (Fin.cons p W) ∘ Fin.cast hrs.symm) =
      kMedianCost k (Fin.cons p (Fin.append Z W)) := by
  let e : Fin (r + s + 1) ≃ Fin n :=
    { toFun := Fin.cases ⟨r, by omega⟩
        (fun j ↦ if hj : j.1 < r then ⟨j.1, by omega⟩ else ⟨j.1 + 1, by omega⟩)
      invFun := fun i ↦
        if hi : i.1 < r then Fin.succ ⟨i.1, by omega⟩
        else if heq : i.1 = r then 0
        else Fin.succ ⟨i.1 - 1, by omega⟩
      left_inv := fun i ↦ Fin.cases
        (by dsimp only; rw [Fin.cases_zero]
            split_ifs <;> first | rfl | (exfalso; dsimp at *; omega))
        (fun j ↦ by
          dsimp only; rw [Fin.cases_succ]
          split_ifs <;> first | rfl | (exfalso; dsimp at *; omega)) i
      right_inv := fun i ↦ by
        dsimp only
        split_ifs with hi heq <;> simp only [Fin.cases_zero, Fin.cases_succ]
        · rw [dite_eq_left_iff.mpr (fun nh ↦ (nh hi).elim)]
        · ext; exact heq.symm
        · rw [dite_eq_right_iff.mpr (fun h ↦ by omega)]; ext; dsimp; omega }
  have he_lt : ∀ j : Fin (r + s), j.1 < r → (e j.succ).1 = j.1 := fun j hj ↦ by
    dsimp [e]; split_ifs; rfl
  have he_ge : ∀ j : Fin (r + s), ¬ j.1 < r → (e j.succ).1 = j.1 + 1 := fun j hj ↦ by
    dsimp [e]; split_ifs; rfl
  have hcomp : (Fin.append Z (Fin.cons p W) ∘ Fin.cast hrs.symm) ∘ e =
      Fin.cons p (Fin.append Z W) := by
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · have hc : Fin.cast hrs.symm (e 0) = Fin.natAdd r (0 : Fin (s + 1)) := by ext; rfl
      dsimp only [Function.comp_apply]
      rw [hc, Fin.append_right, Fin.cons_zero, Fin.cons_zero]
    · dsimp only [Function.comp_apply]
      by_cases hj : j.1 < r
      · have hc1 : Fin.cast hrs.symm (e j.succ) = Fin.castAdd (s + 1) ⟨j.1, hj⟩ :=
          Fin.ext (he_lt j hj)
        have hc2 : j = Fin.castAdd s ⟨j.1, hj⟩ := Fin.ext rfl
        rw [hc1, Fin.append_left, Fin.cons_succ]
        conv_rhs => rw [hc2, Fin.append_left]
      · have hc1 : Fin.cast hrs.symm (e j.succ) =
            Fin.natAdd r (Fin.succ ⟨j.1 - r, by omega⟩) := by
          ext; dsimp; rw [he_ge j hj]; omega
        have hc2 : j = Fin.natAdd r ⟨j.1 - r, by omega⟩ := by ext; dsimp; omega
        rw [hc1, Fin.append_right, Fin.cons_succ, Fin.cons_succ]
        conv_rhs => rw [hc2, Fin.append_right]
  rw [← hcomp, kMedianCost_comp_equiv]

private lemma sum_kMedianOsc_sq_le (k n : ℕ) (hk : 0 < k) (hn : 0 < n) :
    ∑ s ∈ Finset.range n, (kMedianOsc k n s) ^ 2 ≤ 2187 * (n : ℝ) / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsum_eq : ∑ s ∈ Finset.range n, (kMedianOsc k n s) ^ 2 =
      27 ^ 2 * (n : ℝ) ^ (2 / 3 : ℝ) * (k : ℝ)⁻¹ *
        ∑ s ∈ Finset.range n, ((s : ℝ) + 1) ^ (-(2 / 3 : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hs1 : (0 : ℝ) < (s : ℝ) + 1 := by positivity
    have hns : (((n : ℝ) / ((s : ℝ) + 1)) ^ (1 / 3 : ℝ)) ^ 2 =
        (n : ℝ) ^ (2 / 3 : ℝ) * ((s : ℝ) + 1) ^ (-(2 / 3 : ℝ)) := by
      rw [Real.div_rpow hn_pos.le hs1.le, div_pow, ← Real.rpow_natCast _ 2,
        ← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le, ← Real.rpow_mul hs1.le,
        Real.rpow_neg hs1.le, div_eq_mul_inv]; norm_num
    have hkk : ((k : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (k : ℝ)⁻¹ := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hk_pos.le,
        show (-(1 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
    dsimp only [kMedianOsc]; rw [mul_pow, mul_pow, hns, hkk]; ring
  rw [hsum_eq]
  calc 27 ^ 2 * (n : ℝ) ^ (2 / 3 : ℝ) * (k : ℝ)⁻¹ *
        ∑ s ∈ Finset.range n, ((s : ℝ) + 1) ^ (-(2 / 3 : ℝ))
      ≤ 27 ^ 2 * (n : ℝ) ^ (2 / 3 : ℝ) * (k : ℝ)⁻¹ * (3 * (n : ℝ) ^ (1 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_rpow_neg_two_thirds_le n) (by positivity)
    _ = 2187 * ((n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)) / (k : ℝ) := by ring
    _ = 2187 * (n : ℝ) / (k : ℝ) := by
        rw [← Real.rpow_add hn_pos, show (2 / 3 : ℝ) + (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one]

private lemma integrable_exp_mul_kMedianCost_sub_expectation (k n : ℕ) (hk : 0 < k) (lam : ℝ) :
    Integrable (fun X : Fin n → EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (lam * (kMedianCost k X -
        ∫ X', kMedianCost k X' ∂uniformSampleMeasure n))) (uniformSampleMeasure n) := by
  set B : ℝ := (n : ℝ) * Real.sqrt 2
  set μbar : ℝ := ∫ X', kMedianCost k X' ∂uniformSampleMeasure n
  have hmeas : Measurable (fun X : Fin n → EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (lam * (kMedianCost k X - μbar))) := by
    have := measurable_kMedianCost k n; fun_prop
  refine Integrable.of_bound hmeas.aestronglyMeasurable (Real.exp (|lam| * (B + |μbar|))) ?_
  filter_upwards [ae_forall_mem_unitSquare_uniformSampleMeasure n] with X hX
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.mpr ?_
  have hFX : |kMedianCost k X| ≤ B := by
    rw [abs_of_nonneg (kMedianCost_nonneg k X)]; exact kMedianCost_le_sqrt_two_mul hk hX
  have hdiff : |kMedianCost k X - μbar| ≤ B + |μbar| := by
    have htri := abs_sub (kMedianCost k X) μbar; linarith
  calc lam * (kMedianCost k X - μbar) ≤ |lam * (kMedianCost k X - μbar)| := le_abs_self _
    _ = |lam| * |kMedianCost k X - μbar| := abs_mul lam _
    _ ≤ |lam| * (B + |μbar|) := mul_le_mul_of_nonneg_left hdiff (abs_nonneg lam)

private lemma kMedian_mgf_bound {k n : ℕ} (hk : 0 < k) (hkn : k < n) (lam : ℝ) :
    ∫ X, Real.exp (lam * (kMedianCost k X -
        ∫ X', kMedianCost k X' ∂uniformSampleMeasure n)) ∂uniformSampleMeasure n ≤
      Real.exp ((2187 / 8 : ℝ) * lam ^ 2 * ((n : ℝ) / (k : ℝ))) := by
  have hn : 0 < n := lt_trans hk hkn
  have hosc : ∀ (r s : ℕ) (hrs : r + (s + 1) = n) (Z : Fin r → EuclideanSpace ℝ (Fin 2)),
      (∀ j, Z j ∈ unitSquare) → ∀ {p p' : EuclideanSpace ℝ (Fin 2)},
      p ∈ unitSquare → p' ∈ unitSquare →
        |∫ W, kMedianCost k (Fin.append Z (Fin.cons p W) ∘ Fin.cast hrs.symm)
            ∂Measure.pi (fun _ : Fin s ↦ uniformSquareMeasure) -
          ∫ W, kMedianCost k (Fin.append Z (Fin.cons p' W) ∘ Fin.cast hrs.symm)
            ∂Measure.pi (fun _ : Fin s ↦ uniformSquareMeasure)| ≤ kMedianOsc k n s := by
    intro r s hrs Z hZ p p' hp hp'
    rw [← uniformSampleMeasure_def]
    simp_rw [kMedianCost_append_cons_comp_eq hrs Z _ _]
    have h0 : ∀ {a : EuclideanSpace ℝ (Fin 2)}, a ∈ unitSquare →
        0 ≤ ∫ W, kMedianCost k (Fin.cons a (Fin.append Z W)) ∂uniformSampleMeasure s -
          ∫ W, kMedianCost k (Fin.append Z W) ∂uniformSampleMeasure s := fun {a} ha ↦ by
      rw [← integral_sub (integrable_kMedianCost_append_cons hk Z a hZ ha)
        (integrable_kMedianCost_append hk Z hZ)]
      exact integral_nonneg fun W ↦ sub_nonneg.mpr (kMedianCost_le_cons k a (Fin.append Z W))
    have hup : ∀ {a : EuclideanSpace ℝ (Fin 2)}, a ∈ unitSquare →
        ∫ W, kMedianCost k (Fin.cons a (Fin.append Z W)) ∂uniformSampleMeasure s -
          ∫ W, kMedianCost k (Fin.append Z W) ∂uniformSampleMeasure s ≤
          kMedianOsc k n s := fun {a} ha ↦ by
      rw [← integral_sub (integrable_kMedianCost_append_cons hk Z a hZ ha)
        (integrable_kMedianCost_append hk Z hZ)]
      exact integral_kMedianCost_cons_sub_le hk hkn hrs hZ ha
    exact abs_sub_le_iff.mpr ⟨by linarith [hup hp, h0 hp'], by linarith [hup hp', h0 hp]⟩
  have hmgf := integral_exp_mul_sub_integral_le_of_prefix_osc_iid unitSquare_nonempty
    uniformSquareMeasure ae_mem_unitSquare_uniformSquareMeasure n (measurable_kMedianCost k n)
    (fun Y hY ↦ by
      rw [abs_of_nonneg (kMedianCost_nonneg k Y)]; exact kMedianCost_le_sqrt_two_mul hk hY)
    (kMedianOsc k n) hosc lam
  rw [← uniformSampleMeasure_def] at hmgf
  refine hmgf.trans (Real.exp_le_exp.mpr ?_)
  have hmul := mul_le_mul_of_nonneg_left (sum_kMedianOsc_sq_le k n hk hn)
    (by positivity : 0 ≤ (1 / 8 : ℝ) * lam ^ 2)
  refine hmul.trans_eq ?_; ring

private lemma kMedian_one_sided_tail_le {k n : ℕ} (hk : 0 < k) (hkn : k < n) {t : ℝ} (ht : 0 ≤ t)
    (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
    (uniformSampleMeasure n).real {X | t ≤ sgn * (kMedianCost k X -
        ∫ X', kMedianCost k X' ∂uniformSampleMeasure n)} ≤
      Real.exp (-(2 / 2187 : ℝ) * t ^ 2 * (k : ℝ) / (n : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_trans hk hkn)
  set v : ℝ := (2187 / 8 : ℝ) * ((n : ℝ) / (k : ℝ))
  have hv_pos : 0 < v := by positivity
  set lam : ℝ := sgn * (t / (2 * v))
  set a : ℝ := t / (2 * v)
  have ha_nn : 0 ≤ a := div_nonneg ht (by positivity)
  have hlam_sq : lam ^ 2 = a ^ 2 := by
    dsimp only [lam, a]; rcases hsgn with rfl | rfl <;> ring
  have hint := integrable_exp_mul_kMedianCost_sub_expectation k n hk lam
  have hexp_eq : (2187 / 8 : ℝ) * lam ^ 2 * ((n : ℝ) / (k : ℝ)) = v * a ^ 2 := by
    dsimp only [v]; rw [hlam_sq]; ring
  have hmgf : ∫ X, Real.exp (lam * (kMedianCost k X -
      ∫ X', kMedianCost k X' ∂uniformSampleMeasure n)) ∂uniformSampleMeasure n ≤
      Real.exp (v * a ^ 2) :=
    (kMedian_mgf_bound hk hkn lam).trans_eq (congrArg Real.exp hexp_eq)
  have hsub : {X : Fin n → EuclideanSpace ℝ (Fin 2) |
      t ≤ sgn * (kMedianCost k X - ∫ X', kMedianCost k X' ∂uniformSampleMeasure n)} ⊆
      {X | Real.exp (a * t) ≤ Real.exp (lam * (kMedianCost k X -
        ∫ X', kMedianCost k X' ∂uniformSampleMeasure n))} := fun X hX ↦ by
    refine Real.exp_le_exp.mpr ?_
    have heq : lam * (kMedianCost k X - ∫ X', kMedianCost k X' ∂uniformSampleMeasure n) =
        a * (sgn * (kMedianCost k X - ∫ X', kMedianCost k X' ∂uniformSampleMeasure n)) := by
      dsimp only [lam, a]; ring
    rw [heq]; exact mul_le_mul_of_nonneg_left hX ha_nn
  have hmarkov : Real.exp (a * t) * (uniformSampleMeasure n).real
      {X | t ≤ sgn * (kMedianCost k X - ∫ X', kMedianCost k X' ∂uniformSampleMeasure n)} ≤
      Real.exp (v * a ^ 2) :=
    (mul_le_mul_of_nonneg_left (measureReal_mono (μ := uniformSampleMeasure n) hsub)
      (Real.exp_pos _).le).trans
      ((mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hint _).trans
        hmgf)
  have hdiv : (uniformSampleMeasure n).real
      {X | t ≤ sgn * (kMedianCost k X - ∫ X', kMedianCost k X' ∂uniformSampleMeasure n)} ≤
      Real.exp (v * a ^ 2 - a * t) := by
    rw [Real.exp_sub]; exact (le_div_iff₀' (Real.exp_pos _)).mpr hmarkov
  refine hdiv.trans_eq (congrArg Real.exp ?_)
  dsimp only [a, v]; field_simp [hn_pos.ne', hk_pos.ne']; ring

/-- **Theorem B in `\cite{median}` (`main.tex`, lines 155–161,
sharp factor `2`, all `t ≥ 0`)**: there exists a universal constant $c > 0$ such that for all
`0 < k`, `0 < n`, and `0 ≤ t`,
$\Pr(|Q_n - \mathbb{E}[Q_n]| \ge t) \le 2 \exp(-c t^2 k / n)$. -/
theorem kMedian_concentration_uniform :
    ∃ c : ℝ, 0 < c ∧
      ∀ {k n : ℕ}, 0 < k → 0 < n → ∀ {t : ℝ}, 0 ≤ t →
        (uniformSampleMeasure n).real
          {X | t ≤ |kMedianCost k X - ∫ X', kMedianCost k X' ∂uniformSampleMeasure n|} ≤
          2 * Real.exp (-c * t ^ 2 * (k : ℝ) / (n : ℝ)) := by
  refine ⟨2 / 2187, by norm_num, fun {k n} hk hn {t} ht ↦ ?_⟩
  by_cases hkn : k < n
  · set μbar := ∫ X', kMedianCost k X' ∂uniformSampleMeasure n
    have hsub : {X : Fin n → EuclideanSpace ℝ (Fin 2) | t ≤ |kMedianCost k X - μbar|} ⊆
        {X | t ≤ 1 * (kMedianCost k X - μbar)} ∪
          {X | t ≤ (-1) * (kMedianCost k X - μbar)} := fun X hX ↦ by
      rcases le_abs.mp (show t ≤ |kMedianCost k X - μbar| from hX) with h | h
      · exact Or.inl (show t ≤ 1 * (kMedianCost k X - μbar) by linarith)
      · exact Or.inr (show t ≤ (-1) * (kMedianCost k X - μbar) by linarith)
    have hunion := (measureReal_mono (μ := uniformSampleMeasure n) hsub).trans
      (measureReal_union_le _ _)
    have hup := kMedian_one_sided_tail_le hk hkn ht 1 (Or.inl rfl)
    have hlo := kMedian_one_sided_tail_le hk hkn ht (-1) (Or.inr rfl)
    linarith
  · have hnk : n ≤ k := not_lt.mp hkn
    have hae : ∀ᵐ X ∂uniformSampleMeasure n, kMedianCost k X = 0 := by
      filter_upwards [ae_forall_mem_unitSquare_uniformSampleMeasure n] with X hX
      exact kMedianCost_eq_zero_of_le hnk hX
    have hmean0 : ∫ X', kMedianCost k X' ∂uniformSampleMeasure n = 0 := by
      rw [integral_congr_ae hae, integral_zero]
    rw [hmean0]
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rw [show -(2 / 2187 : ℝ) * (0 : ℝ) ^ 2 * (k : ℝ) / (n : ℝ) = 0 by ring,
        Real.exp_zero, mul_one]
      have hle1 : (uniformSampleMeasure n).real {X | (0 : ℝ) ≤ |kMedianCost k X - 0|} ≤ 1 :=
        (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      linarith
    · have hnull : (uniformSampleMeasure n) {X | t ≤ |kMedianCost k X - 0|} = 0 := by
        refine measure_mono_null (fun X hX ↦ ?_) (ae_iff.mp hae)
        intro h0; simp only [Set.mem_ofPred_eq, h0, sub_zero, abs_zero] at hX; linarith
      rw [Measure.real_def, hnull, ENNReal.toReal_zero]; positivity

/-- **Theorem B in `\cite{median}` (`main.tex`, lines 155–161,
large-deviation prefactor `1`)**: there exist universal constants $c, K > 0$ such that for all
`0 < k`, `0 < n`, and $t \ge K \sqrt{n / k}$,
$\Pr(|Q_n - \mathbb{E}[Q_n]| \ge t) \le \exp(-c t^2 k / n)$. -/
theorem kMedian_concentration_uniform_large_dev :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧
      ∀ {k n : ℕ}, 0 < k → 0 < n → ∀ {t : ℝ}, K * Real.sqrt ((n : ℝ) / (k : ℝ)) ≤ t →
        (uniformSampleMeasure n).real
          {X | t ≤ |kMedianCost k X - ∫ X', kMedianCost k X' ∂uniformSampleMeasure n|} ≤
          Real.exp (-c * t ^ 2 * (k : ℝ) / (n : ℝ)) := by
  obtain ⟨c₀, hc₀, hbound⟩ := kMedian_concentration_uniform
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨c₀ / 2, Real.sqrt (2 * Real.log 2 / c₀), by positivity, Real.sqrt_pos.mpr (by positivity),
    fun {k n} hk hn {t} ht ↦ ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have ht_nn : 0 ≤ t := (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans ht
  have hsq : (2 * Real.log 2 / c₀) * ((n : ℝ) / (k : ℝ)) ≤ t ^ 2 := by
    have hpow := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) ht 2
    rwa [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hpow
  have hhalf : Real.log 2 ≤ (c₀ / 2) * t ^ 2 * (k : ℝ) / (n : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (c₀ / 2) * (k : ℝ) / (n : ℝ))
    have hEq : (c₀ / 2) * (k : ℝ) / (n : ℝ) * ((2 * Real.log 2 / c₀) * ((n : ℝ) / (k : ℝ))) =
        Real.log 2 := by field_simp [hc₀.ne', hk_pos.ne', hn_pos.ne']
    have hEq2 : (c₀ / 2) * (k : ℝ) / (n : ℝ) * t ^ 2 =
        (c₀ / 2) * t ^ 2 * (k : ℝ) / (n : ℝ) := by ring
    linarith
  have hexp_le : Real.exp (-(c₀ / 2) * t ^ 2 * (k : ℝ) / (n : ℝ)) ≤ 1 / 2 := by
    have h1 : Real.exp (-(c₀ / 2) * t ^ 2 * (k : ℝ) / (n : ℝ)) ≤ Real.exp (-Real.log 2) :=
      Real.exp_le_exp.mpr (by linarith [show -(c₀ / 2) * t ^ 2 * (k : ℝ) / (n : ℝ) =
        -((c₀ / 2) * t ^ 2 * (k : ℝ) / (n : ℝ)) by ring])
    rw [Real.exp_neg, Real.exp_log (by norm_num)] at h1
    linarith
  have hsplit : Real.exp (-c₀ * t ^ 2 * (k : ℝ) / (n : ℝ)) =
      Real.exp (-(c₀ / 2) * t ^ 2 * (k : ℝ) / (n : ℝ)) *
        Real.exp (-(c₀ / 2) * t ^ 2 * (k : ℝ) / (n : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  refine (hbound hk hn ht_nn).trans ?_
  rw [hsplit]
  nlinarith [Real.exp_pos (-(c₀ / 2) * t ^ 2 * (k : ℝ) / (n : ℝ))]

/-- Concrete $8$-point configuration in $[0, 1]^2$ for non-vacuity of $k$-median concentration. -/
noncomputable def kMedianBenchmarkConfig8 : Fin 8 → EuclideanSpace ℝ (Fin 2) :=
  fun i ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(i.1 : ℝ) / 8, ((7 - i.1 : ℕ) : ℝ) / 8]

/-- Non-vacuity witness at `k = 2, n = 8` on `kMedianBenchmarkConfig8` and
`uniformSampleMeasure 8`. -/
theorem kMedian_nonvacuity_witness :
    (∀ i : Fin 8, kMedianBenchmarkConfig8 i ∈ unitSquare) ∧
    0 < kMedianCost 2 kMedianBenchmarkConfig8 ∧
    kMedianCost 2 kMedianBenchmarkConfig8 ≤ 8 * Real.sqrt 2 ∧
    ∃ c : ℝ, 0 < c ∧
      (uniformSampleMeasure 8).real
        {X | 1 ≤ |kMedianCost 2 X - ∫ X', kMedianCost 2 X' ∂uniformSampleMeasure 8|} ≤
        2 * Real.exp (-c * 1 ^ 2 * (2 : ℝ) / (8 : ℝ)) := by
  have hmem : ∀ i : Fin 8, kMedianBenchmarkConfig8 i ∈ unitSquare := fun i ↦ by
    have hi : i.1 < 8 := i.2
    rw [mem_unitSquare_iff]; intro m; fin_cases m
    · change (i.1 : ℝ) / 8 ∈ Set.Icc (0 : ℝ) 1
      exact ⟨by positivity, (div_le_one (by norm_num)).mpr (by exact_mod_cast hi.le)⟩
    · change ((7 - i.1 : ℕ) : ℝ) / 8 ∈ Set.Icc (0 : ℝ) 1
      have hle : 7 - i.1 ≤ 8 := by omega
      exact ⟨by positivity, (div_le_one (by norm_num)).mpr (by exact_mod_cast hle)⟩
  have hpos : 0 < kMedianCost 2 kMedianBenchmarkConfig8 := by
    obtain ⟨F, hF⟩ := exists_isOptimalKMedianSet (k := 2) (by decide) kMedianBenchmarkConfig8
    obtain ⟨hF_adm, hF_cost⟩ := isOptimalKMedianSet_iff.mp hF
    obtain ⟨hF2, _⟩ := isAdmissibleKMedianSet_iff.mp hF_adm
    have hF_ne : F.Nonempty := Finset.card_pos.mp (by rw [hF2]; decide)
    by_contra hle
    have hzero : kMedianSetCost kMedianBenchmarkConfig8 F = 0 :=
      le_antisymm (hF_cost ▸ not_lt.mp hle) (kMedianSetCost_nonneg _ _)
    have hterm : ∀ i : Fin 8, Metric.infDist (kMedianBenchmarkConfig8 i) (↑F : Set _) = 0 := by
      rw [kMedianSetCost_def] at hzero
      exact fun i ↦
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Metric.infDist_nonneg)).mp hzero i
          (Finset.mem_univ i)
    have hsub : Finset.univ.image kMedianBenchmarkConfig8 ⊆ F := fun p hp ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨f, hf, hdf⟩ := exists_mem_norm_sub_eq_infDist hF_ne (kMedianBenchmarkConfig8 i)
      rw [hterm i] at hdf; rwa [sub_eq_zero.mp (norm_eq_zero.mp hdf)]
    have hinj : Function.Injective kMedianBenchmarkConfig8 := fun i j hij ↦ by
      have h0 : kMedianBenchmarkConfig8 i 0 = kMedianBenchmarkConfig8 j 0 :=
        congrArg (fun q ↦ q 0) hij
      change (i.1 : ℝ) / 8 = (j.1 : ℝ) / 8 at h0
      exact Fin.ext (by exact_mod_cast (div_left_inj₀ (by norm_num : (8 : ℝ) ≠ 0)).mp h0)
    have hcard : 8 ≤ F.card := by
      simpa [Finset.card_image_of_injective Finset.univ hinj] using Finset.card_le_card hsub
    omega
  have hle : kMedianCost 2 kMedianBenchmarkConfig8 ≤ 8 * Real.sqrt 2 := by
    simpa using kMedianCost_le_sqrt_two_mul (by decide : 0 < 2) hmem
  obtain ⟨c, hc, hconc⟩ := kMedian_concentration_uniform
  exact ⟨hmem, hpos, hle, c, hc, hconc (by decide) (by decide) zero_le_one⟩

end Papers.arxiv_2012_04488
