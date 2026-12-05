module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Corinzia, Paolo Penna, Wojciech
   Szpankowski, Joachim M. Buhmann, "Statistical and computational thresholds for the planted
   $k$-densest sub-hypergraph problem", arXiv:2011.11500 (v1), https://arxiv.org/abs/2011.11500.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_11500.Defs
public import Papers.arxiv_2011_11500.Estimators

import PaperLib.Probability.GaussianTail.NormalTailBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2011_11500.AsymptoticLemmas
import Papers.arxiv_2011_11500.GaussianLemmas

/-!
# Planted $k$-Densest Sub-Hypergraph: Zero-Overlap Shell Bound (Lemma 3)

This module establishes the sharp Mills-ratio shell-failure bound
$\pi^{-1/2} p^{-\varepsilon}$ for the zero-overlap shell $\mathcal{S}_0(\mathbf{x})$
(Lemma 3, $k' = 0$) for all $p \ge 2$ and $1 \le d \le k \le p$ under standard
Lean axioms. When $M(0) = \binom{p-k}{k} \ge 2$, conditioning on the independent planted-edge
sum $S(\mathbf{x})$ yields an unconditional Mitrinović--Gaussian integral bound
$Q(c) + K Q((b - c)/\sqrt{2}) \le \pi^{-1/2} p^{-\varepsilon}$.

## Main declarations

* `Papers.arxiv_2011_11500.measurableSet_overlapShell_gt`,
  `Papers.arxiv_2011_11500.overlapShell_eq_empty_of_lt`: measurability and emptiness criteria
  for shell-failure events.
* `Papers.arxiv_2011_11500.prob_max_overlapShell_zero_gt_le_inv_sqrt_pi_mul_pow`,
  `Papers.arxiv_2011_11500.jointPlantedLaw_max_overlapShell_zero_gt_le_inv_sqrt_pi_mul_pow`:
  sharp $\pi^{-1/2} p^{-\varepsilon}$ bound on the zero-overlap shell (Lemma 3,
  $k' = 0$).

## Source correspondence

* `appendix/postponed_proofs_reloaded.tex`:
  * Lemma 3 ($k' = 0$): `prob_max_overlapShell_zero_gt_le_inv_sqrt_pi_mul_pow`,
    `jointPlantedLaw_max_overlapShell_zero_gt_le_inv_sqrt_pi_mul_pow`.
-/

public section

noncomputable section

namespace Papers.arxiv_2011_11500

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Papers.arxiv_2011_11500

private lemma measurableSet_of_solution_obs {p k d : ℕ} {P : Solution p k → ObsVec p d → Prop}
    (hP : ∀ x : Solution p k, MeasurableSet {Y : ObsVec p d | P x Y}) :
    MeasurableSet {ω : Solution p k × ObsVec p d | P ω.1 ω.2} := by
  have heq : {ω : Solution p k × ObsVec p d | P ω.1 ω.2} =
      ⋃ x : Solution p k, ({x} : Set (Solution p k)) ×ˢ {Y : ObsVec p d | P x Y} := by
    ext ⟨x, Y⟩
    simp
  rw [heq]
  exact MeasurableSet.iUnion fun x ↦ (measurableSet_singleton x).prod (hP x)

/-- Measurability of the joint overlap-shell failure event. -/
theorem measurableSet_overlapShell_gt {p k d k' : ℕ} :
    MeasurableSet {ω : Solution p k × ObsVec p d |
      ∃ xHat ∈ overlapShell ω.1 k',
        subhypergraphScore d ω.2 ω.1 < subhypergraphScore d ω.2 xHat} := by
  refine measurableSet_of_solution_obs
    (P := fun x Y ↦ ∃ xHat ∈ overlapShell x k',
      subhypergraphScore d Y x < subhypergraphScore d Y xHat) fun x ↦ ?_
  have heq : {Y : ObsVec p d | ∃ xHat ∈ overlapShell x k',
      subhypergraphScore d Y x < subhypergraphScore d Y xHat} =
      ⋃ xHat ∈ overlapShell x k',
        {Y | subhypergraphScore d Y x < subhypergraphScore d Y xHat} := by
    ext Y
    simp
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun xHat _ ↦
    measurableSet_lt (measurable_subhypergraphScore d x) (measurable_subhypergraphScore d xHat)

/-- An overlap shell `overlapShell x k'` is empty when `p - k < k - k'`. -/
theorem overlapShell_eq_empty_of_lt {p k k' : ℕ} (x : Solution p k) (hk' : k' ≤ k)
    (hlt : p - k < k - k') : overlapShell x k' = ∅ := by
  rw [← Finset.card_eq_zero, card_overlapShell x hk', shellCountTotal_def,
    Nat.choose_eq_zero_of_lt hlt, mul_zero]

private lemma mitrinovic_zero_overlap_ratio_le {b c : ℝ}
    (hc_nonneg : 0 ≤ c) (hb_gt : (117 / 100 : ℝ) < b) (hc_lt_b : c < b) :
    Real.sqrt 2 / (c + Real.sqrt (c ^ 2 + 8 / Real.pi)) +
      Real.sqrt (2 / Real.pi) /
        ((b + Real.sqrt (b ^ 2 + 8 / Real.pi)) *
          (((b - c) / Real.sqrt 2) +
            Real.sqrt (((b - c) / Real.sqrt 2) ^ 2 + 8 / Real.pi))) ≤ 1 := by
  have hdiv_pi : (8 : ℝ) / (3.15 : ℝ) < 8 / Real.pi :=
    div_lt_div_of_pos_left (by norm_num) Real.pi_pos Real.pi_lt_d2
  have hb_rad_gt : (197 / 100 : ℝ) < Real.sqrt (b ^ 2 + 8 / Real.pi) := by
    have hsq : (197 / 100 : ℝ) ^ 2 < b ^ 2 + 8 / Real.pi := by
      have h1 : (197 / 100 : ℝ) ^ 2 < (117 / 100 : ℝ) ^ 2 + 8 / (3.15 : ℝ) := by norm_num
      have h2 : (117 / 100 : ℝ) ^ 2 < b ^ 2 := by nlinarith
      linarith
    exact Real.lt_sqrt_of_sq_lt hsq
  have hb_den_gt : (157 / 50 : ℝ) < b + Real.sqrt (b ^ 2 + 8 / Real.pi) := by linarith
  by_cases hc : c ≤ 317 / 1000
  · have ht1_le : Real.sqrt 2 / (c + Real.sqrt (c ^ 2 + 8 / Real.pi)) ≤ 888 / 1000 := by
      have hden : Real.sqrt (8 / Real.pi) ≤ c + Real.sqrt (c ^ 2 + 8 / Real.pi) := by
        have h1 : Real.sqrt (8 / Real.pi) ≤ Real.sqrt (c ^ 2 + 8 / Real.pi) :=
          Real.sqrt_le_sqrt (by linarith [sq_nonneg c])
        linarith
      have hratio : Real.sqrt 2 / Real.sqrt (8 / Real.pi) = Real.sqrt Real.pi / 2 := by
        rw [← Real.sqrt_div (by norm_num),
          show (2 : ℝ) / (8 / Real.pi) = Real.pi / 4 by rw [div_div_eq_mul_div]; ring,
          Real.sqrt_div Real.pi_pos.le,
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hpi_ub : Real.sqrt Real.pi / 2 ≤ 888 / 1000 := by
        have hsq : Real.pi < (888 / 500 : ℝ) ^ 2 := by linarith [Real.pi_lt_d2]
        have hs := (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 888 / 500)).mpr hsq
        linarith
      exact (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) hden).trans
        (hratio.le.trans hpi_ub)
    have hu_gt : (3 / 5 : ℝ) < (b - c) / Real.sqrt 2 := by
      have hbc_gt : (853 / 1000 : ℝ) < b - c := by linarith
      have hsqrt2_lt : Real.sqrt 2 < 853 / 600 := by
        rw [Real.sqrt_lt' (by norm_num)]
        norm_num
      rw [lt_div_iff₀ (Real.sqrt_pos.mpr two_pos)]
      nlinarith [Real.sqrt_pos.mpr two_pos]
    have hu_rad_gt : (17 / 10 : ℝ) < Real.sqrt (((b - c) / Real.sqrt 2) ^ 2 + 8 / Real.pi) := by
      have husq : (3 / 5 : ℝ) ^ 2 < ((b - c) / Real.sqrt 2) ^ 2 := by nlinarith
      have hsq : (17 / 10 : ℝ) ^ 2 < ((b - c) / Real.sqrt 2) ^ 2 + 8 / Real.pi := by
        have h1 : (17 / 10 : ℝ) ^ 2 < (3 / 5 : ℝ) ^ 2 + 8 / (3.15 : ℝ) := by norm_num
        linarith
      exact Real.lt_sqrt_of_sq_lt hsq
    have hden2_gt : (3611 / 500 : ℝ) <
        (b + Real.sqrt (b ^ 2 + 8 / Real.pi)) *
          (((b - c) / Real.sqrt 2) +
            Real.sqrt (((b - c) / Real.sqrt 2) ^ 2 + 8 / Real.pi)) := by
      have h1 : (23 / 10 : ℝ) < ((b - c) / Real.sqrt 2) +
          Real.sqrt (((b - c) / Real.sqrt 2) ^ 2 + 8 / Real.pi) := by linarith
      nlinarith
    have hnum2_lt : Real.sqrt (2 / Real.pi) < 4 / 5 := by
      rw [Real.sqrt_lt' (by norm_num), div_lt_iff₀ Real.pi_pos]
      linarith [Real.pi_gt_d2]
    have ht2_le : Real.sqrt (2 / Real.pi) /
        ((b + Real.sqrt (b ^ 2 + 8 / Real.pi)) *
          (((b - c) / Real.sqrt 2) +
            Real.sqrt (((b - c) / Real.sqrt 2) ^ 2 + 8 / Real.pi))) ≤ 400 / 3611 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  · push Not at hc
    have hc_rad_gt : (81 / 50 : ℝ) < Real.sqrt (c ^ 2 + 8 / Real.pi) := by
      have hcsq : (317 / 1000 : ℝ) ^ 2 < c ^ 2 := by nlinarith
      have hsq : (81 / 50 : ℝ) ^ 2 < c ^ 2 + 8 / Real.pi := by
        have h1 : (81 / 50 : ℝ) ^ 2 < (317 / 1000 : ℝ) ^ 2 + 8 / (3.15 : ℝ) := by norm_num
        linarith
      exact Real.lt_sqrt_of_sq_lt hsq
    have hc_den_gt : (1937 / 1000 : ℝ) < c + Real.sqrt (c ^ 2 + 8 / Real.pi) := by linarith
    have hsqrt2_lt : Real.sqrt 2 < 71 / 50 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have ht1_le : Real.sqrt 2 / (c + Real.sqrt (c ^ 2 + 8 / Real.pi)) ≤ 1420 / 1937 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hden_u : Real.sqrt (8 / Real.pi) ≤
        ((b - c) / Real.sqrt 2) + Real.sqrt (((b - c) / Real.sqrt 2) ^ 2 + 8 / Real.pi) := by
      have h1 : Real.sqrt (8 / Real.pi) ≤ Real.sqrt (((b - c) / Real.sqrt 2) ^ 2 + 8 / Real.pi) :=
        Real.sqrt_le_sqrt (by linarith [sq_nonneg ((b - c) / Real.sqrt 2)])
      have h0 : 0 ≤ (b - c) / Real.sqrt 2 := div_nonneg (sub_nonneg.mpr hc_lt_b.le)
        (Real.sqrt_nonneg _)
      linarith
    have hratio_u : Real.sqrt (2 / Real.pi) / Real.sqrt (8 / Real.pi) = 1 / 2 := by
      rw [← Real.sqrt_div (by positivity),
        show (2 / Real.pi) / (8 / Real.pi) = (1 / 2) ^ 2 by
          field_simp [Real.pi_pos.ne']; norm_num,
        Real.sqrt_sq (by norm_num)]
    have ht2_le : Real.sqrt (2 / Real.pi) /
        ((b + Real.sqrt (b ^ 2 + 8 / Real.pi)) *
          (((b - c) / Real.sqrt 2) +
            Real.sqrt (((b - c) / Real.sqrt 2) ^ 2 + 8 / Real.pi))) ≤ 25 / 157 := by
      have hstep1 : Real.sqrt (2 / Real.pi) /
          ((b + Real.sqrt (b ^ 2 + 8 / Real.pi)) *
            (((b - c) / Real.sqrt 2) +
              Real.sqrt (((b - c) / Real.sqrt 2) ^ 2 + 8 / Real.pi))) ≤
          (1 / 2) / (b + Real.sqrt (b ^ 2 + 8 / Real.pi)) := by
        rw [div_mul_eq_div_div_swap]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) hden_u).trans_eq
          hratio_u
      have hstep2 : (1 / 2 : ℝ) / (b + Real.sqrt (b ^ 2 + 8 / Real.pi)) ≤ 25 / 157 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      exact hstep1.trans hstep2
    linarith

private lemma mitrinovic_zero_overlap_real_le {M p : ℕ} {ε : ℝ}
    (hM : 2 ≤ M) (hp : 2 ≤ p) (hε : 0 < ε) :
    let L : ℝ := ε * Real.log p
    let b : ℝ := Real.sqrt (2 * (Real.log M + L))
    let c : ℝ := Real.sqrt (2 * L)
    gaussianQ c +
      ((M : ℝ) * (Real.sqrt Real.pi)⁻¹ / (b + Real.sqrt (b ^ 2 + 8 / Real.pi))) *
        Real.exp (-(b + c) ^ 2 / 4) * gaussianQ ((b - c) / Real.sqrt 2) ≤
      1 / (Real.sqrt Real.pi * (p : ℝ) ^ ε) := by
  intro L b c
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hlog_pos : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp)
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hM_ge2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hlogM_pos : 0 < Real.log M := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  have hL_pos : 0 < L := mul_pos hε hlog_pos
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hb_pos : 0 < b := by dsimp [b]; positivity
  have hc_lt_b : c < b := Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hu_pos : 0 < (b - c) / Real.sqrt 2 :=
    div_pos (sub_pos.mpr hc_lt_b) (Real.sqrt_pos.mpr two_pos)
  have hexp_L : Real.exp (-L) = (p : ℝ) ^ (-ε) := by
    rw [Real.rpow_def_of_pos hp_pos]
    dsimp [L]
    ring_nf
  have hrpow_inv : (p : ℝ) ^ (-ε) = ((p : ℝ) ^ ε)⁻¹ := Real.rpow_neg hp_pos.le ε
  have hrpow_le_one : (p : ℝ) ^ (-ε) ≤ 1 := by
    rw [← hexp_L, Real.exp_le_one_iff]
    linarith
  have hc_sq : c ^ 2 = 2 * L := Real.sq_sqrt (by positivity)
  have hb_sq : b ^ 2 = 2 * (Real.log M + L) := Real.sq_sqrt (by positivity)
  have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt two_pos.le
  have ht1_mit : gaussianQ c ≤
      (1 / (Real.sqrt Real.pi * (p : ℝ) ^ ε)) *
        (Real.sqrt 2 / (c + Real.sqrt (c ^ 2 + 8 / Real.pi))) := by
    have hmit := gaussianQ_le_mitrinovic hc_pos.le
    have hpdf : gaussianPDFReal 0 1 c =
        (Real.sqrt 2 * Real.sqrt Real.pi)⁻¹ * (p : ℝ) ^ (-ε) := by
      rw [gaussianPDFReal_def]
      simp only [sub_zero, NNReal.coe_one, mul_one]
      rw [Real.sqrt_mul (by norm_num), show -c ^ 2 / 2 = -L by rw [hc_sq]; ring, hexp_L]
    have hsp2 : 2 * (Real.sqrt 2 * Real.sqrt Real.pi)⁻¹ = Real.sqrt 2 * (Real.sqrt Real.pi)⁻¹ := by
      rw [mul_inv, ← mul_assoc]
      congr 1
      calc
        2 * (Real.sqrt 2)⁻¹ = (Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt 2)⁻¹ := by rw [hsq2]
        _ = Real.sqrt 2 := mul_inv_cancel_right₀ h2ne _
    refine hmit.trans_eq ?_
    rw [hpdf, ← mul_assoc, hsp2, hrpow_inv]
    ring
  have ht2_mit :
      ((M : ℝ) * (Real.sqrt Real.pi)⁻¹ / (b + Real.sqrt (b ^ 2 + 8 / Real.pi))) *
          Real.exp (-(b + c) ^ 2 / 4) * gaussianQ ((b - c) / Real.sqrt 2) ≤
        (1 / (Real.sqrt Real.pi * (p : ℝ) ^ ε)) *
          (Real.sqrt (2 / Real.pi) /
            ((b + Real.sqrt (b ^ 2 + 8 / Real.pi)) *
              (((b - c) / Real.sqrt 2) +
                Real.sqrt (((b - c) / Real.sqrt 2) ^ 2 + 8 / Real.pi)))) := by
    set u : ℝ := (b - c) / Real.sqrt 2
    have hmit := gaussianQ_le_mitrinovic hu_pos.le
    have hexp_prod : (M : ℝ) * Real.exp (-(b + c) ^ 2 / 4) * Real.exp (-u ^ 2 / 2) =
        (p : ℝ) ^ (-ε) * (p : ℝ) ^ (-ε) := by
      have hu_sq : u ^ 2 / 2 = (b - c) ^ 2 / 4 := by
        dsimp [u]
        rw [div_pow, Real.sq_sqrt (by norm_num)]
        ring
      have hsum_arg : -(b + c) ^ 2 / 4 + -(u ^ 2 / 2) = -Real.log M + (-L + -L) := by
        rw [hu_sq]
        have hid : -(b + c) ^ 2 / 4 + -((b - c) ^ 2 / 4) = -(b ^ 2 + c ^ 2) / 2 := by ring
        rw [hid, hb_sq, hc_sq]
        ring
      rw [mul_assoc, ← Real.exp_add, show -u ^ 2 / 2 = -(u ^ 2 / 2) by ring, hsum_arg,
        Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log hM_pos, hexp_L, ← mul_assoc,
        mul_inv_cancel₀ hM_pos.ne', one_mul]
    have hpref : 0 ≤ (M : ℝ) * (Real.sqrt Real.pi)⁻¹ / (b + Real.sqrt (b ^ 2 + 8 / Real.pi)) *
        Real.exp (-(b + c) ^ 2 / 4) := by positivity
    have hstep := mul_le_mul_of_nonneg_left hmit hpref
    have hpdf_u : gaussianPDFReal 0 1 u =
        (Real.sqrt 2 * Real.sqrt Real.pi)⁻¹ * Real.exp (-u ^ 2 / 2) := by
      rw [gaussianPDFReal_def]
      simp only [sub_zero, NNReal.coe_one, mul_one]
      rw [Real.sqrt_mul (by norm_num)]
    have h2sp : 2 * (Real.sqrt 2 * Real.sqrt Real.pi)⁻¹ = Real.sqrt (2 / Real.pi) := by
      rw [Real.sqrt_div (by norm_num), mul_inv, ← mul_assoc, div_eq_mul_inv]
      congr 1
      calc
        2 * (Real.sqrt 2)⁻¹ = (Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt 2)⁻¹ := by rw [hsq2]
        _ = Real.sqrt 2 := mul_inv_cancel_right₀ h2ne _
    have hfac_eq :
        ((M : ℝ) * (Real.sqrt Real.pi)⁻¹ / (b + Real.sqrt (b ^ 2 + 8 / Real.pi))) *
            Real.exp (-(b + c) ^ 2 / 4) *
            (2 * gaussianPDFReal 0 1 u / (u + Real.sqrt (u ^ 2 + 8 / Real.pi))) =
          ((1 / (Real.sqrt Real.pi * (p : ℝ) ^ ε)) *
            (Real.sqrt (2 / Real.pi) /
              ((b + Real.sqrt (b ^ 2 + 8 / Real.pi)) *
                (u + Real.sqrt (u ^ 2 + 8 / Real.pi))))) *
            (p : ℝ) ^ (-ε) := by
      rw [hpdf_u, show 2 * ((Real.sqrt 2 * Real.sqrt Real.pi)⁻¹ * Real.exp (-u ^ 2 / 2)) =
        (2 * (Real.sqrt 2 * Real.sqrt Real.pi)⁻¹) * Real.exp (-u ^ 2 / 2) by ring, h2sp]
      calc
        ((M : ℝ) * (Real.sqrt Real.pi)⁻¹ / (b + Real.sqrt (b ^ 2 + 8 / Real.pi))) *
            Real.exp (-(b + c) ^ 2 / 4) *
            (Real.sqrt (2 / Real.pi) * Real.exp (-u ^ 2 / 2) /
              (u + Real.sqrt (u ^ 2 + 8 / Real.pi)))
            = ((M : ℝ) * Real.exp (-(b + c) ^ 2 / 4) * Real.exp (-u ^ 2 / 2)) *
                (Real.sqrt Real.pi)⁻¹ * Real.sqrt (2 / Real.pi) /
                ((b + Real.sqrt (b ^ 2 + 8 / Real.pi)) *
                  (u + Real.sqrt (u ^ 2 + 8 / Real.pi))) := by
              rw [div_mul_eq_mul_div, div_mul_div_comm]
              congr 1
              ring
        _ = ((p : ℝ) ^ (-ε) * (p : ℝ) ^ (-ε)) * (Real.sqrt Real.pi)⁻¹ * Real.sqrt (2 / Real.pi) /
                ((b + Real.sqrt (b ^ 2 + 8 / Real.pi)) *
                  (u + Real.sqrt (u ^ 2 + 8 / Real.pi))) := by
              rw [hexp_prod]
        _ = ((1 / (Real.sqrt Real.pi * (p : ℝ) ^ ε)) *
              (Real.sqrt (2 / Real.pi) /
                ((b + Real.sqrt (b ^ 2 + 8 / Real.pi)) *
                  (u + Real.sqrt (u ^ 2 + 8 / Real.pi))))) *
              (p : ℝ) ^ (-ε) := by
              rw [hrpow_inv]
              ring
    refine hstep.trans ?_
    rw [hfac_eq]
    exact mul_le_of_le_one_right (by positivity) hrpow_le_one
  have hb_gt : (117 / 100 : ℝ) < b := by
    have hsq : (117 / 100 : ℝ) ^ 2 < 2 * (Real.log M + L) := by
      have hlog2_le : Real.log 2 ≤ Real.log M := Real.log_le_log (by norm_num) hM_ge2
      have h1 : (117 / 100 : ℝ) ^ 2 < 2 * Real.log 2 := by linarith [Real.log_two_gt_d9]
      linarith
    exact Real.lt_sqrt_of_sq_lt hsq
  have hsum_ratio := mitrinovic_zero_overlap_ratio_le hc_pos.le hb_gt hc_lt_b
  calc
    gaussianQ c +
        ((M : ℝ) * (Real.sqrt Real.pi)⁻¹ / (b + Real.sqrt (b ^ 2 + 8 / Real.pi))) *
          Real.exp (-(b + c) ^ 2 / 4) * gaussianQ ((b - c) / Real.sqrt 2)
        ≤ (1 / (Real.sqrt Real.pi * (p : ℝ) ^ ε)) *
            (Real.sqrt 2 / (c + Real.sqrt (c ^ 2 + 8 / Real.pi)) +
              Real.sqrt (2 / Real.pi) /
                ((b + Real.sqrt (b ^ 2 + 8 / Real.pi)) *
                  (((b - c) / Real.sqrt 2) +
                    Real.sqrt (((b - c) / Real.sqrt 2) ^ 2 + 8 / Real.pi)))) := by
          rw [mul_add]
          exact add_le_add ht1_mit ht2_mit
    _ ≤ (1 / (Real.sqrt Real.pi * (p : ℝ) ^ ε)) * 1 :=
        mul_le_mul_of_nonneg_left hsum_ratio (by positivity)
    _ = 1 / (Real.sqrt Real.pi * (p : ℝ) ^ ε) := mul_one _

private lemma gaussianPDF_mul_gaussianQ_mitrinovic_le {M : ℕ} {b c t : ℝ}
    (hb : 0 ≤ b) (ht : t ≤ c) :
    gaussianPDF 0 1 t * ENNReal.ofReal ((M : ℝ) * gaussianQ (b + c - t)) ≤
      ENNReal.ofReal ((M : ℝ) * (Real.sqrt Real.pi)⁻¹ / (b + Real.sqrt (b ^ 2 + 8 / Real.pi)) *
        Real.exp (-(b + c) ^ 2 / 4)) *
        gaussianPDF ((b + c) / 2) (1 / 2) t := by
  have hK_nonneg : 0 ≤ (M : ℝ) * (Real.sqrt Real.pi)⁻¹ / (b + Real.sqrt (b ^ 2 + 8 / Real.pi)) *
      Real.exp (-(b + c) ^ 2 / 4) := by positivity
  rw [gaussianPDF_def, gaussianPDF_def,
    ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 t),
    ← ENNReal.ofReal_mul hK_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  have hbct : 0 ≤ b + c - t := by linarith
  have hmit := gaussianQ_le_mitrinovic hbct
  have hden_pos : 0 < b + Real.sqrt (b ^ 2 + 8 / Real.pi) := by
    have : 0 < Real.sqrt (b ^ 2 + 8 / Real.pi) := Real.sqrt_pos.mpr (by positivity)
    linarith
  have hden_le : b + Real.sqrt (b ^ 2 + 8 / Real.pi) ≤
      (b + c - t) + Real.sqrt ((b + c - t) ^ 2 + 8 / Real.pi) := by
    have hsq : b ^ 2 ≤ (b + c - t) ^ 2 := by nlinarith
    exact add_le_add (by linarith) (Real.sqrt_le_sqrt (by linarith))
  have hq_le : gaussianQ (b + c - t) ≤
      2 * gaussianPDFReal 0 1 (b + c - t) / (b + Real.sqrt (b ^ 2 + 8 / Real.pi)) :=
    hmit.trans (div_le_div_of_nonneg_left
      (mul_nonneg two_pos.le (gaussianPDFReal_nonneg 0 1 _)) hden_pos hden_le)
  have hpdf_eq : gaussianPDFReal 0 1 t * (2 * gaussianPDFReal 0 1 (b + c - t)) =
      (Real.sqrt Real.pi)⁻¹ * Real.exp (-(b + c) ^ 2 / 4) *
        gaussianPDFReal ((b + c) / 2) (1 / 2) t := by
    rw [gaussianPDFReal_def, gaussianPDFReal_def]
    simp only [sub_zero, NNReal.coe_one, mul_one, NNReal.coe_div, NNReal.coe_ofNat]
    have hconst : (Real.sqrt (2 * Real.pi))⁻¹ * (2 * (Real.sqrt (2 * Real.pi))⁻¹) =
        (Real.sqrt Real.pi)⁻¹ * (Real.sqrt (2 * Real.pi * (1 / 2)))⁻¹ := by
      rw [show (2 : ℝ) * Real.pi * (1 / 2) = Real.pi by ring]
      have h2pi_sq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
        Real.mul_self_sqrt (by positivity)
      have hpi_sq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
        Real.mul_self_sqrt Real.pi_pos.le
      have h2pi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      field_simp [h2pi_ne, hpi_ne]
      linarith [h2pi_sq, hpi_sq]
    have hexp : Real.exp (-t ^ 2 / 2) * Real.exp (-(b + c - t) ^ 2 / 2) =
        Real.exp (-(b + c) ^ 2 / 4) * Real.exp (-(t - (b + c) / 2) ^ 2 / (2 * (1 / 2))) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    calc
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) *
          (2 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(b + c - t) ^ 2 / 2)))
          = ((Real.sqrt (2 * Real.pi))⁻¹ * (2 * (Real.sqrt (2 * Real.pi))⁻¹)) *
              (Real.exp (-t ^ 2 / 2) * Real.exp (-(b + c - t) ^ 2 / 2)) := by ring
      _ = ((Real.sqrt Real.pi)⁻¹ * (Real.sqrt (2 * Real.pi * (1 / 2)))⁻¹) *
              (Real.exp (-(b + c) ^ 2 / 4) *
                Real.exp (-(t - (b + c) / 2) ^ 2 / (2 * (1 / 2)))) := by rw [hconst, hexp]
      _ = (Real.sqrt Real.pi)⁻¹ * Real.exp (-(b + c) ^ 2 / 4) *
            ((Real.sqrt (2 * Real.pi * (1 / 2)))⁻¹ *
              Real.exp (-(t - (b + c) / 2) ^ 2 / (2 * (1 / 2)))) := by ring
  calc
    gaussianPDFReal 0 1 t * ((M : ℝ) * gaussianQ (b + c - t))
        ≤ gaussianPDFReal 0 1 t *
            ((M : ℝ) * (2 * gaussianPDFReal 0 1 (b + c - t) /
              (b + Real.sqrt (b ^ 2 + 8 / Real.pi)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq_le (Nat.cast_nonneg M))
            (gaussianPDFReal_nonneg 0 1 t)
    _ = (M : ℝ) / (b + Real.sqrt (b ^ 2 + 8 / Real.pi)) *
          (gaussianPDFReal 0 1 t * (2 * gaussianPDFReal 0 1 (b + c - t))) := by ring
    _ = (M : ℝ) * (Real.sqrt Real.pi)⁻¹ / (b + Real.sqrt (b ^ 2 + 8 / Real.pi)) *
          Real.exp (-(b + c) ^ 2 / 4) * gaussianPDFReal ((b + c) / 2) (1 / 2) t := by
        rw [hpdf_eq]
        ring

private lemma prob_max_overlapShell_zero_gt_card_one {p k d : ℕ} {ε γ : ℝ}
    (hp : 2 ≤ p) (hd : 1 ≤ d) (hdk : d ≤ k) (hk_pos : 0 < k) (hε : 0 < ε)
    (hγ : gammaUBEpsilon p k d 0 ε < γ) (x : Solution p k) (hM1 : 1 = shellCountTotal p k 0) :
    (obsLaw d (biasOfSNR p k d γ) x).real
        {Y | ∃ xHat ∈ overlapShell x 0,
          subhypergraphScore d Y x < subhypergraphScore d Y xHat} ≤
      1 / (Real.sqrt Real.pi * (p : ℝ) ^ ε) := by
  let β : ℝ := biasOfSNR p k d γ
  let D : ℕ := edgeDiffCount k d 0
  have hD_pos : 0 < D := edgeDiffCount_pos hd hdk hk_pos
  have hD_eq : D = Nat.choose k d := by
    dsimp [D]
    rw [edgeDiffCount_def, Nat.choose_eq_zero_of_lt hd, Nat.sub_zero]
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hlog_pos : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp)
  have hD_real_pos : (0 : ℝ) < D := by exact_mod_cast hD_pos
  have hsqrtD_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD_real_pos
  obtain ⟨t, ht1, ht2⟩ := exists_threshold_between_deltas hp hd hdk hk_pos hε hγ
  have hΔ_lt : 2 * Real.sqrt (2 * ((D : ℝ) * ε) * Real.log p) < (D : ℝ) * β := by
    have ht12 := ht1.trans ht2
    simp only [Nat.choose_zero_right, ← hM1, logRatio_def, Nat.cast_one, Real.log_one, zero_div,
      zero_add] at ht12
    dsimp [D, β]
    linarith
  have hcard1 : (overlapShell x 0).card = 1 := by
    rw [card_overlapShell x (Nat.zero_le k)]
    exact hM1.symm
  obtain ⟨xHat, hshell_eq⟩ := Finset.card_eq_one.mp hcard1
  have hxHat_mem : xHat ∈ overlapShell x 0 := by
    rw [hshell_eq]
    exact Finset.mem_singleton_self _
  have hov0 : solutionOverlap x xHat = 0 := mem_overlapShell_iff.mp hxHat_mem
  have hdisj : Disjoint (solutionEdges d xHat) (solutionEdges d x) := by
    rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero, Finset.inter_comm,
      card_inter_solutionEdges, hov0, Nat.choose_eq_zero_of_lt hd]
  have hevent : {Y : ObsVec p d | ∃ y ∈ overlapShell x 0,
        subhypergraphScore d Y x < subhypergraphScore d Y y} =
      {Y : ObsVec p d | 0 < subhypergraphScore d Y xHat - subhypergraphScore d Y x} := by
    ext Y
    simp [hshell_eq, sub_pos]
  rw [hevent]
  let μe : Hyperedge p d → ℝ := fun e ↦ if e ∈ solutionEdges d x then β else 0
  let X : Hyperedge p d → ObsVec p d → ℝ := fun e Y ↦
    if e ∈ solutionEdges d xHat then Y e else -Y e
  let P : Measure (ObsVec p d) := obsLaw d β x
  have h_indep_coord : iIndepFun (fun e (Y : ObsVec p d) ↦ Y e) P := by
    rw [show P = Measure.pi fun e : Hyperedge p d ↦ gaussianReal (μe e) 1 from obsLaw_def d β x]
    exact iIndepFun_pi (X := fun _ (r : ℝ) ↦ r) (fun _ ↦ aemeasurable_id)
  have h_indep : iIndepFun X P := by
    have hg_meas : ∀ e : Hyperedge p d,
        Measurable (fun r : ℝ ↦ if e ∈ solutionEdges d xHat then r else -r) := fun e ↦ by
      by_cases h : e ∈ solutionEdges d xHat <;> simp only [h, ↓reduceIte]
      · exact measurable_id
      · exact measurable_neg
    exact (h_indep_coord.comp (fun e r ↦ if e ∈ solutionEdges d xHat then r else -r)
      hg_meas).congr fun _ ↦ Eventually.of_forall fun _ ↦ rfl
  have hX_law : ∀ e ∈ solutionEdges d xHat ∪ solutionEdges d x,
      HasLaw (X e) (gaussianReal (if e ∈ solutionEdges d xHat then μe e else -μe e) 1) P := by
    intro e _
    have heval : HasLaw (fun Y : ObsVec p d ↦ Y e) (gaussianReal (μe e) 1) P :=
      { aemeasurable := (measurable_pi_apply e).aemeasurable
        map_eq := by
          rw [show P = Measure.pi fun e' : Hyperedge p d ↦ gaussianReal (μe e') 1 from
            obsLaw_def d β x]
          exact (measurePreserving_eval _ e).map_eq }
    by_cases he : e ∈ solutionEdges d xHat
    · have hX_eq : X e = fun Y : ObsVec p d ↦ Y e := funext fun Y ↦ by
        simp only [X, he, ↓reduceIte]
      simp only [he, ↓reduceIte]
      rwa [hX_eq]
    · have hX_eq : X e = Neg.neg ∘ (fun Y : ObsVec p d ↦ Y e) := funext fun Y ↦ by
        simp only [X, he, ↓reduceIte, Function.comp_apply]
      simp only [he, ↓reduceIte]
      rw [hX_eq]
      exact
        { aemeasurable := measurable_neg.comp_aemeasurable heval.aemeasurable
          map_eq := by
            have hcomp : Measure.map (Neg.neg ∘ fun Y : ObsVec p d ↦ Y e) P =
                Measure.map Neg.neg (Measure.map (fun Y : ObsVec p d ↦ Y e) P) :=
              (Measure.map_map measurable_neg (measurable_pi_apply e)).symm
            rw [hcomp, heval.map_eq, gaussianReal_map_neg] }
  have hsum_eq : (fun Y : ObsVec p d ↦ ∑ e ∈ solutionEdges d xHat ∪ solutionEdges d x, X e Y) =
      fun Y ↦ subhypergraphScore d Y xHat - subhypergraphScore d Y x := by
    funext Y
    rw [Finset.sum_union hdisj, subhypergraphScore_def, subhypergraphScore_def]
    have h1 : ∑ e ∈ solutionEdges d xHat, X e Y = ∑ e ∈ solutionEdges d xHat, Y e :=
      Finset.sum_congr rfl fun e he ↦ by simp only [X, he, ↓reduceIte]
    have h2 : ∑ e ∈ solutionEdges d x, X e Y = -(∑ e ∈ solutionEdges d x, Y e) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have hnot : e ∉ solutionEdges d xHat := Finset.disjoint_right.mp hdisj he
      simp only [X, hnot, ↓reduceIte]
    rw [h1, h2, sub_eq_add_neg]
  have hmap := gaussianReal_sum_of_iIndepFun h_indep
    (solutionEdges d xHat ∪ solutionEdges d x) hX_law
  rw [hsum_eq] at hmap
  have hmean : (∑ e ∈ solutionEdges d xHat ∪ solutionEdges d x,
      if e ∈ solutionEdges d xHat then μe e else -μe e) = -((D : ℝ) * β) := by
    rw [Finset.sum_union hdisj]
    have s1 : (∑ e ∈ solutionEdges d xHat,
        if e ∈ solutionEdges d xHat then μe e else -μe e) = 0 := by
      refine Finset.sum_eq_zero fun e he ↦ ?_
      have hnot : e ∉ solutionEdges d x := Finset.disjoint_left.mp hdisj he
      simp only [he, ↓reduceIte, μe, hnot]
    have s2 : (∑ e ∈ solutionEdges d x,
        if e ∈ solutionEdges d xHat then μe e else -μe e) = -((D : ℝ) * β) := by
      have hs : (∑ e ∈ solutionEdges d x,
          if e ∈ solutionEdges d xHat then μe e else -μe e) =
          ∑ _e ∈ solutionEdges d x, -β := by
        refine Finset.sum_congr rfl fun e he ↦ ?_
        have hnot : e ∉ solutionEdges d xHat := Finset.disjoint_right.mp hdisj he
        simp only [hnot, ↓reduceIte, μe, he]
      rw [hs, Finset.sum_const, card_solutionEdges, ← hD_eq, nsmul_eq_mul]
      ring
    rw [s1, zero_add, s2]
  have hvar : (∑ _e ∈ solutionEdges d xHat ∪ solutionEdges d x, (1 : ℝ≥0)) = (2 * D : ℕ) := by
    rw [Finset.sum_const, Finset.card_union_of_disjoint hdisj, card_solutionEdges,
      card_solutionEdges, ← hD_eq, nsmul_eq_mul, mul_one, two_mul]
  rw [hmean, hvar] at hmap
  have hdiff_meas : Measurable (fun Y : ObsVec p d ↦
      subhypergraphScore d Y xHat - subhypergraphScore d Y x) :=
    (measurable_subhypergraphScore d xHat).sub (measurable_subhypergraphScore d x)
  have hv2 : (0 : ℝ≥0) < (2 * D : ℕ) := by exact_mod_cast (by omega : 0 < 2 * D)
  have hlaw_diff : HasLaw (fun Y : ObsVec p d ↦
      subhypergraphScore d Y xHat - subhypergraphScore d Y x)
      (gaussianReal (-((D : ℝ) * β)) (2 * D : ℕ)) P :=
    ⟨hdiff_meas.aemeasurable, hmap⟩
  rw [hlaw_diff.measureReal_eq (p := fun r : ℝ ↦ 0 < r) measurableSet_Ioi]
  have hIoi : {r : ℝ | 0 < r} = Set.Ioi (-((D : ℝ) * β) + (D : ℝ) * β) := by
    ext r
    simp
  rw [hIoi, gaussianReal_real_Ioi_eq_gaussianQ _ hv2 ((D : ℝ) * β)]
  let L : ℝ := ε * Real.log p
  have hL_pos : 0 < L := mul_pos hε hlog_pos
  have hexp_L : Real.exp (-L) = (p : ℝ) ^ (-ε) := by
    rw [Real.rpow_def_of_pos hp_pos]
    dsimp [L]
    ring_nf
  have hz_lb : 2 * Real.sqrt L < ((D : ℝ) * β) / Real.sqrt ((2 * D : ℕ) : ℝ) := by
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
    have hsqD : Real.sqrt D * Real.sqrt D = (D : ℝ) := Real.mul_self_sqrt hD_real_pos.le
    have hden_eq : Real.sqrt ((2 * D : ℕ) : ℝ) = Real.sqrt 2 * Real.sqrt D := by
      push_cast
      rw [Real.sqrt_mul (by norm_num)]
    have harg : 2 * ((D : ℝ) * ε) * Real.log p = (D : ℝ) * (2 * L) := by
      dsimp [L]
      ring
    have hnum_lt : 2 * Real.sqrt (2 * L) < Real.sqrt D * β := by
      have hmul_lt : Real.sqrt D * (2 * Real.sqrt (2 * L)) < Real.sqrt D * (Real.sqrt D * β) := by
        calc
          Real.sqrt D * (2 * Real.sqrt (2 * L))
              = 2 * (Real.sqrt D * Real.sqrt (2 * L)) := by ring
          _ = 2 * Real.sqrt (2 * ((D : ℝ) * ε) * Real.log p) := by
              rw [harg, Real.sqrt_mul hD_real_pos.le]
          _ < (D : ℝ) * β := hΔ_lt
          _ = Real.sqrt D * (Real.sqrt D * β) := by rw [← mul_assoc, hsqD]
      exact lt_of_mul_lt_mul_left hmul_lt hsqrtD_pos.le
    rw [hden_eq]
    have hdiv_eq : (D : ℝ) * β / (Real.sqrt 2 * Real.sqrt D) = Real.sqrt D * β / Real.sqrt 2 := by
      calc
        (D : ℝ) * β / (Real.sqrt 2 * Real.sqrt D)
            = ((Real.sqrt D * β) * Real.sqrt D) / (Real.sqrt 2 * Real.sqrt D) := by
              rw [mul_comm (Real.sqrt D * β), ← mul_assoc, hsqD]
        _ = Real.sqrt D * β / Real.sqrt 2 := mul_div_mul_right _ _ hsqrtD_pos.ne'
    rw [hdiv_eq, lt_div_iff₀ hsqrt2_pos]
    have hc_div : 2 * Real.sqrt L * Real.sqrt 2 = 2 * Real.sqrt (2 * L) := by
      rw [mul_assoc, ← Real.sqrt_mul (by positivity)]
      congr 2
      ring
    linarith
  have hQ_le := antitone_gaussianQ hz_lb.le
  have hcher := gaussianQ_le_half_mul_exp_neg_sq_div_two (x := 2 * Real.sqrt L) (by positivity)
  have hexp_2L : (1 / 2 : ℝ) * Real.exp (-(2 * Real.sqrt L) ^ 2 / 2) =
      (1 / 2 : ℝ) * (p : ℝ) ^ (-ε) * (p : ℝ) ^ (-ε) := by
    have hsq : -(2 * Real.sqrt L) ^ 2 / 2 = -L + -L := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      ring
    rw [hsq, Real.exp_add, hexp_L]
    ring
  have hrpow_le_one : (p : ℝ) ^ (-ε) ≤ 1 := by
    rw [← hexp_L, Real.exp_le_one_iff]
    linarith
  have hhalf_le : (1 / 2 : ℝ) ≤ 1 / Real.sqrt Real.pi := by
    have hsqrt_pi_lt : Real.sqrt Real.pi < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith [Real.pi_lt_four]
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr Real.pi_pos) hsqrt_pi_lt.le
  calc
    gaussianQ (((D : ℝ) * β) / Real.sqrt ((2 * D : ℕ) : ℝ))
        ≤ gaussianQ (2 * Real.sqrt L) := hQ_le
    _ ≤ (1 / 2 : ℝ) * Real.exp (-(2 * Real.sqrt L) ^ 2 / 2) := hcher
    _ = (1 / 2 : ℝ) * (p : ℝ) ^ (-ε) * (p : ℝ) ^ (-ε) := hexp_2L
    _ ≤ (1 / 2 : ℝ) * (p : ℝ) ^ (-ε) := by
        have : 0 ≤ (1 / 2 : ℝ) * (p : ℝ) ^ (-ε) := by positivity
        nlinarith
    _ ≤ (1 / Real.sqrt Real.pi) * (p : ℝ) ^ (-ε) :=
        mul_le_mul_of_nonneg_right hhalf_le (by positivity)
    _ = 1 / (Real.sqrt Real.pi * (p : ℝ) ^ ε) := by
        rw [Real.rpow_neg hp_pos.le]
        ring

private lemma prob_max_overlapShell_zero_gt_card_ge_two {p k d : ℕ} {ε γ : ℝ}
    (hp : 2 ≤ p) (hd : 1 ≤ d) (hdk : d ≤ k) (hk_pos : 0 < k) (hε : 0 < ε)
    (hγ : gammaUBEpsilon p k d 0 ε < γ) (x : Solution p k) (hM2 : 2 ≤ shellCountTotal p k 0) :
    (obsLaw d (biasOfSNR p k d γ) x).real
        {Y | ∃ xHat ∈ overlapShell x 0,
          subhypergraphScore d Y x < subhypergraphScore d Y xHat} ≤
      1 / (Real.sqrt Real.pi * (p : ℝ) ^ ε) := by
  let β : ℝ := biasOfSNR p k d γ
  let M : ℕ := shellCountTotal p k 0
  let D : ℕ := edgeDiffCount k d 0
  have hD_pos : 0 < D := edgeDiffCount_pos hd hdk hk_pos
  have hD_eq : D = Nat.choose k d := by
    dsimp [D]
    rw [edgeDiffCount_def, Nat.choose_eq_zero_of_lt hd, Nat.sub_zero]
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hlog_pos : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp)
  have hD_real_pos : (0 : ℝ) < D := by exact_mod_cast hD_pos
  have hsqrtD_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD_real_pos
  obtain ⟨t, ht1, ht2⟩ := exists_threshold_between_deltas hp hd hdk hk_pos hε hγ
  have hΔ_lt : tDelta p ((D : ℝ) * (logRatio p M + ε)) +
      tDelta p ((D : ℝ) * (logRatio p 1 + ε)) < (D : ℝ) * β := by
    have ht12 := ht1.trans ht2
    rw [tDelta_def, tDelta_def]
    simp only [Nat.choose_zero_right, Nat.cast_one] at ht12
    change Real.sqrt (2 * ((D : ℝ) * (logRatio p M + ε)) * Real.log p) <
      (D : ℝ) * β - Real.sqrt (2 * ((D : ℝ) * (logRatio p 1 + ε)) * Real.log p) at ht12
    linarith
  let L : ℝ := ε * Real.log p
  let b : ℝ := Real.sqrt (2 * (Real.log M + L))
  let c : ℝ := Real.sqrt (2 * L)
  let a : ℝ := Real.sqrt D * β
  have hb_eq : tDelta p ((D : ℝ) * (logRatio p M + ε)) / Real.sqrt D = b := by
    rw [tDelta_def, logRatio_def]
    have harg : 2 * ((D : ℝ) * (Real.log M / Real.log p + ε)) * Real.log p =
        (D : ℝ) * (2 * (Real.log M + L)) := by
      dsimp [L]
      field_simp [hlog_pos.ne']
    rw [harg, Real.sqrt_mul hD_real_pos.le, mul_div_cancel_left₀ _ hsqrtD_pos.ne']
  have hc_eq : tDelta p ((D : ℝ) * (logRatio p 1 + ε)) / Real.sqrt D = c := by
    rw [tDelta_def, logRatio_def, Real.log_one, zero_div, zero_add]
    have harg : 2 * ((D : ℝ) * ε) * Real.log p = (D : ℝ) * (2 * L) := by
      dsimp [L]
      ring
    rw [harg, Real.sqrt_mul hD_real_pos.le, mul_div_cancel_left₀ _ hsqrtD_pos.ne']
  have hbc_lt_a : b + c < a := by
    rw [← hb_eq, ← hc_eq, ← add_div, div_lt_iff₀ hsqrtD_pos]
    dsimp [a]
    rw [mul_assoc, mul_comm β (Real.sqrt D), ← mul_assoc, Real.mul_self_sqrt hD_real_pos.le]
    exact hΔ_lt
  let E₀ : Finset (Hyperedge p d) := solutionEdges d x
  let P_in : Hyperedge p d → Prop := fun e ↦ e ∈ E₀
  let μ_coord : Hyperedge p d → Measure ℝ := fun e ↦
    gaussianReal (if e ∈ E₀ then β else 0) 1
  let eqv := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Hyperedge p d ↦ ℝ) P_in
  let μ_in : Measure ({e : Hyperedge p d // P_in e} → ℝ) :=
    Measure.pi fun i ↦ μ_coord i.1
  let μ_out : Measure ({e : Hyperedge p d // ¬ P_in e} → ℝ) :=
    Measure.pi fun i ↦ μ_coord i.1
  have _ : IsProbabilityMeasure μ_in := by dsimp [μ_in]; infer_instance
  have _ : IsProbabilityMeasure μ_out := by dsimp [μ_out]; infer_instance
  have hmp : MeasurePreserving (⇑eqv) (obsLaw d β x) (μ_in.prod μ_out) := by
    rw [obsLaw_def]
    convert measurePreserving_piEquivPiSubtypeProd μ_coord P_in
  let S_in : ({e : Hyperedge p d // P_in e} → ℝ) → ℝ := fun y_in ↦ ∑ i, y_in i
  let S_out : Solution p k → ({e : Hyperedge p d // ¬ P_in e} → ℝ) → ℝ := fun xHat y_out ↦
    ∑ i ∈ Finset.univ.filter (fun i : {e : Hyperedge p d // ¬ P_in e} ↦
      i.1 ∈ solutionEdges d xHat), y_out i
  have hS_in_eq : ∀ y_in y_out,
      subhypergraphScore d (eqv.symm (y_in, y_out)) x = S_in y_in := by
    intro y_in y_out
    rw [subhypergraphScore_def]
    have hsymm : ∀ e : Hyperedge p d, (eqv.symm (y_in, y_out)) e =
        if h : P_in e then y_in ⟨e, h⟩ else y_out ⟨e, h⟩ := fun e ↦ by
      dsimp [eqv]
      rw [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
    calc
      ∑ e ∈ E₀, (eqv.symm (y_in, y_out)) e
          = ∑ e ∈ E₀, (if h : P_in e then y_in ⟨e, h⟩ else y_out ⟨e, h⟩) :=
            Finset.sum_congr rfl fun e _ ↦ hsymm e
      _ = ∑ e ∈ E₀.attach, y_in ⟨e.1, e.2⟩ := by
          rw [← Finset.sum_attach E₀ (fun e ↦ if h : P_in e then y_in ⟨e, h⟩ else y_out ⟨e, h⟩)]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          simp only [P_in, e.2, ↓reduceDIte]
      _ = S_in y_in := by
          dsimp [S_in]
          refine Finset.sum_bij (fun e _ ↦ ⟨e.1, e.2⟩) (fun _ _ ↦ Finset.mem_univ _)
            (fun a₁ _ a₂ _ h ↦ Subtype.ext (congrArg Subtype.val h))
            (fun i _ ↦ ⟨⟨i.1, i.2⟩, Finset.mem_attach _ _, rfl⟩) (fun _ _ ↦ rfl)
  have hS_out_eq : ∀ xHat ∈ overlapShell x 0, ∀ y_in y_out,
      subhypergraphScore d (eqv.symm (y_in, y_out)) xHat = S_out xHat y_out := by
    intro xHat hxHat y_in y_out
    have hov0 : solutionOverlap x xHat = 0 := mem_overlapShell_iff.mp hxHat
    have hdisj : Disjoint E₀ (solutionEdges d xHat) := by
      rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
      dsimp [E₀]
      rw [card_inter_solutionEdges, hov0, Nat.choose_eq_zero_of_lt hd]
    rw [subhypergraphScore_def]
    have hsymm : ∀ e : Hyperedge p d, (eqv.symm (y_in, y_out)) e =
        if h : P_in e then y_in ⟨e, h⟩ else y_out ⟨e, h⟩ := fun e ↦ by
      dsimp [eqv]
      rw [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]
    calc
      ∑ e ∈ solutionEdges d xHat, (eqv.symm (y_in, y_out)) e
          = ∑ e ∈ solutionEdges d xHat,
              (if h : P_in e then y_in ⟨e, h⟩ else y_out ⟨e, h⟩) :=
            Finset.sum_congr rfl fun e _ ↦ hsymm e
      _ = S_out xHat y_out := by
          dsimp [S_out]
          symm
          refine Finset.sum_bij (fun i _ ↦ i.1) (fun _ hi ↦ (Finset.mem_filter.mp hi).2)
            (fun _ _ _ _ h ↦ Subtype.ext h) (fun e he ↦ ?_) (fun i _ ↦ ?_)
          · have hnot : ¬ P_in e := Finset.disjoint_right.mp hdisj he
            exact ⟨⟨e, hnot⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩
          · simp only [i.2, ↓reduceDIte]
  let Event : Set (ObsVec p d) :=
    {Y | ∃ xHat ∈ overlapShell x 0, subhypergraphScore d Y x < subhypergraphScore d Y xHat}
  have hEvent_meas : MeasurableSet Event := by
    have heq : Event = ⋃ xHat ∈ overlapShell x 0,
        {Y | subhypergraphScore d Y x < subhypergraphScore d Y xHat} := by
      ext Y
      simp [Event]
    rw [heq]
    exact Finset.measurableSet_biUnion _ fun xHat _ ↦
      measurableSet_lt (measurable_subhypergraphScore d x) (measurable_subhypergraphScore d xHat)
  let Event' : Set (({e : Hyperedge p d // P_in e} → ℝ) ×
      ({e : Hyperedge p d // ¬ P_in e} → ℝ)) :=
    {(y_in, y_out) | ∃ xHat ∈ overlapShell x 0, S_in y_in < S_out xHat y_out}
  have hEvent'_eq : eqv.symm ⁻¹' Event = Event' := by
    ext ⟨y_in, y_out⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Event, Event']
    constructor <;> rintro ⟨xHat, hxHat, hlt⟩ <;> refine ⟨xHat, hxHat, ?_⟩
    · rwa [← hS_in_eq y_in y_out, ← hS_out_eq xHat hxHat y_in y_out]
    · rwa [hS_in_eq y_in y_out, hS_out_eq xHat hxHat y_in y_out]
  have hEvent'_meas : MeasurableSet Event' := by
    rw [← hEvent'_eq]
    exact hEvent_meas.preimage eqv.symm.measurable
  have hpre : eqv ⁻¹' Event' = Event := by
    rw [← hEvent'_eq]
    ext Y
    simp
  have hmeas_eq : obsLaw d β x Event = (μ_in.prod μ_out) Event' := by
    rw [← hpre]
    exact hmp.measure_preimage hEvent'_meas.nullMeasurableSet
  have hprod : (μ_in.prod μ_out) Event' =
      ∫⁻ y_in, μ_out (Prod.mk y_in ⁻¹' Event') ∂μ_in :=
    Measure.prod_apply hEvent'_meas
  let u : ({e : Hyperedge p d // P_in e} → ℝ) → ℝ :=
    fun y_in ↦ ((D : ℝ) * β - S_in y_in) / Real.sqrt D
  have hu_meas : Measurable u :=
    ((measurable_const.sub (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)).div_const _)
  have hSin_law : HasLaw S_in (gaussianReal ((D : ℝ) * β) D) μ_in := by
    have hmap_in : μ_in.map S_in =
        gaussianReal (∑ _i : {e : Hyperedge p d // P_in e}, β)
          (∑ _i : {e : Hyperedge p d // P_in e}, (1 : ℝ≥0)) := by
      have hμ_in : μ_in = Measure.pi fun _ : {e : Hyperedge p d // P_in e} ↦ gaussianReal β 1 := by
        dsimp [μ_in]
        congr 1
        ext i
        have hi : i.1 ∈ E₀ := i.2
        simp only [μ_coord, hi, ↓reduceIte]
      rw [hμ_in]
      exact gaussianReal_conv_pi_univ (fun _ ↦ β) (fun _ ↦ 1)
    have hcard_in : Fintype.card {e : Hyperedge p d // P_in e} = D := by
      rw [Fintype.card_subtype]
      dsimp [E₀, P_in]
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter, card_solutionEdges, hD_eq]
    rw [Finset.sum_const, Finset.card_univ, hcard_in, nsmul_eq_mul,
      Finset.sum_const, Finset.card_univ, hcard_in, nsmul_eq_mul, mul_one] at hmap_in
    exact ⟨(Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i).aemeasurable, hmap_in⟩
  have hu_law : HasLaw u (gaussianReal 0 1) μ_in := by
    have hsub := gaussianReal_const_sub hSin_law ((D : ℝ) * β)
    have hmul := gaussianReal_const_mul hsub (Real.sqrt D)⁻¹
    have hu_eq : (fun y_in ↦ (Real.sqrt D)⁻¹ * ((D : ℝ) * β - S_in y_in)) = u := by
      funext y_in
      dsimp [u]
      ring
    have hv_eq : NNReal.mk ((Real.sqrt D)⁻¹ ^ 2) (sq_nonneg _) * (D : ℝ≥0) = 1 := by
      ext
      push_cast
      rw [inv_pow, Real.sq_sqrt hD_real_pos.le]
      exact inv_mul_cancel₀ hD_real_pos.ne'
    rw [hu_eq, sub_self, mul_zero, hv_eq] at hmul
    exact hmul
  have hSout_law : ∀ xHat ∈ overlapShell x 0, HasLaw (S_out xHat) (gaussianReal 0 D) μ_out := by
    intro xHat hxHat
    have hov0 : solutionOverlap x xHat = 0 := mem_overlapShell_iff.mp hxHat
    have hdisj : Disjoint E₀ (solutionEdges d xHat) := by
      rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
      dsimp [E₀]
      rw [card_inter_solutionEdges, hov0, Nat.choose_eq_zero_of_lt hd]
    let s_out := Finset.univ.filter (fun i : {e : Hyperedge p d // ¬ P_in e} ↦
      i.1 ∈ solutionEdges d xHat)
    have hs_card : s_out.card = D := by
      have hbij : s_out.card = (solutionEdges d xHat).card := by
        refine Finset.card_bij (fun i _ ↦ i.1) (fun _ hi ↦ (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h ↦ Subtype.ext h) (fun e he ↦ ?_)
        have hnot : ¬ P_in e := Finset.disjoint_right.mp hdisj he
        exact ⟨⟨e, hnot⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩
      rw [hbij, card_solutionEdges, hD_eq]
    have hμ_out : μ_out =
        Measure.pi fun _ : {e : Hyperedge p d // ¬ P_in e} ↦ gaussianReal 0 1 := by
      dsimp [μ_out]
      congr 1
      ext i
      have hnot : i.1 ∉ E₀ := i.2
      simp only [μ_coord, hnot, ↓reduceIte]
    have hmap_out : μ_out.map (S_out xHat) =
        gaussianReal (∑ _i ∈ s_out, (0 : ℝ)) (∑ _i ∈ s_out, (1 : ℝ≥0)) := by
      rw [hμ_out]
      exact gaussianReal_conv_pi s_out (fun _ ↦ 0) (fun _ ↦ 1)
    rw [Finset.sum_const_zero, Finset.sum_const, hs_card, nsmul_eq_mul, mul_one] at hmap_out
    exact ⟨(Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i).aemeasurable, hmap_out⟩
  have hvD : (0 : ℝ≥0) < D := by exact_mod_cast hD_pos
  let g : ℝ → ENNReal := fun t ↦
    if c < t then 1 else ENNReal.ofReal ((M : ℝ) * gaussianQ (b + c - t))
  have hg_meas : Measurable g :=
    Measurable.ite measurableSet_Ioi measurable_const
      (Measurable.ennreal_ofReal (measurable_const.mul
        (continuous_gaussianQ.measurable.comp (measurable_const.sub measurable_id))))
  have hbound_y : ∀ y_in, μ_out (Prod.mk y_in ⁻¹' Event') ≤ g (u y_in) := by
    intro y_in
    by_cases hy : c < u y_in
    · simp only [g, hy, ↓reduceIte]
      exact prob_le_one
    · simp only [g, hy, ↓reduceIte]
      have hpre_eq : Prod.mk y_in ⁻¹' Event' =
          ⋃ xHat ∈ overlapShell x 0, {y_out | S_in y_in < S_out xHat y_out} := by
        ext y_out
        simp [Event']
      rw [hpre_eq]
      refine (measure_biUnion_finset_le (overlapShell x 0)
        (fun xHat ↦ {y_out | S_in y_in < S_out xHat y_out})).trans ?_
      have hterm : ∀ xHat ∈ overlapShell x 0,
          μ_out {y_out | S_in y_in < S_out xHat y_out} ≤
            ENNReal.ofReal (gaussianQ (b + c - u y_in)) := by
        intro xHat hxHat
        have hlaw := hSout_law xHat hxHat
        have hSin_eq : S_in y_in = 0 + Real.sqrt D * (a - u y_in) := by
          have hsq : Real.sqrt D * Real.sqrt D = (D : ℝ) := Real.mul_self_sqrt hD_real_pos.le
          dsimp [u, a]
          rw [zero_add, mul_sub, mul_div_cancel₀ _ hsqrtD_pos.ne', ← mul_assoc, hsq]
          ring
        have hset_out : {y_out | S_in y_in < S_out xHat y_out} =
            S_out xHat ⁻¹' Set.Ioi (0 + Real.sqrt D * (a - u y_in)) := by
          ext y_out
          simp [hSin_eq]
        rw [hset_out, ← Measure.map_apply (Finset.measurable_sum _ fun i _ ↦
          measurable_pi_apply i) measurableSet_Ioi, hlaw.map_eq,
          ← ENNReal.ofReal_toReal (measure_ne_top _ _), ← Measure.real_def,
          gaussianReal_real_Ioi_eq_gaussianQ 0 hvD (Real.sqrt D * (a - u y_in)),
          NNReal.coe_natCast, mul_div_cancel_left₀ _ hsqrtD_pos.ne']
        exact ENNReal.ofReal_le_ofReal (antitone_gaussianQ (by linarith))
      calc
        ∑ xHat ∈ overlapShell x 0, μ_out {y_out | S_in y_in < S_out xHat y_out}
            ≤ ∑ _xHat ∈ overlapShell x 0, ENNReal.ofReal (gaussianQ (b + c - u y_in)) :=
              Finset.sum_le_sum hterm
        _ = ((overlapShell x 0).card : ENNReal) * ENNReal.ofReal (gaussianQ (b + c - u y_in)) := by
            simp [nsmul_eq_mul]
        _ = ENNReal.ofReal ((M : ℝ) * gaussianQ (b + c - u y_in)) := by
            rw [card_overlapShell x (Nat.zero_le k), show shellCountTotal p k 0 = M from rfl,
              ENNReal.ofReal_mul (Nat.cast_nonneg M), ENNReal.ofReal_natCast]
  have hlint_le : ∫⁻ y_in, μ_out (Prod.mk y_in ⁻¹' Event') ∂μ_in ≤
      ∫⁻ t, g t ∂(gaussianReal 0 1) := by
    calc
      ∫⁻ y_in, μ_out (Prod.mk y_in ⁻¹' Event') ∂μ_in
          ≤ ∫⁻ y_in, g (u y_in) ∂μ_in := lintegral_mono hbound_y
      _ = ∫⁻ t, g t ∂(μ_in.map u) := (lintegral_map hg_meas hu_meas).symm
      _ = ∫⁻ t, g t ∂(gaussianReal 0 1) := by rw [hu_law.map_eq]
  have hsplit_int : ∫⁻ t, g t ∂(gaussianReal 0 1) =
      ∫⁻ t in Set.Ioi c, g t ∂(gaussianReal 0 1) +
        ∫⁻ t in (Set.Ioi c)ᶜ, g t ∂(gaussianReal 0 1) :=
    (lintegral_add_compl g measurableSet_Ioi).symm
  have hpart1 : ∫⁻ t in Set.Ioi c, g t ∂(gaussianReal 0 1) = ENNReal.ofReal (gaussianQ c) := by
    have hcongr : ∫⁻ t in Set.Ioi c, g t ∂(gaussianReal 0 1) =
        ∫⁻ _t in Set.Ioi c, (1 : ENNReal) ∂(gaussianReal 0 1) :=
      setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by simp [g, Set.mem_Ioi.mp ht]
    rw [hcongr, setLIntegral_const, one_mul, ← ENNReal.ofReal_toReal (measure_ne_top _ _),
      ← Measure.real_def]
    simpa [zero_add] using congrArg ENNReal.ofReal
      (gaussianReal_real_Ioi_eq_gaussianQ 0 one_pos c)
  let K : ℝ := (M : ℝ) * (Real.sqrt Real.pi)⁻¹ / (b + Real.sqrt (b ^ 2 + 8 / Real.pi)) *
    Real.exp (-(b + c) ^ 2 / 4)
  have hb_nonneg : 0 ≤ b := Real.sqrt_nonneg _
  have hpart2 : ∫⁻ t in (Set.Ioi c)ᶜ, g t ∂(gaussianReal 0 1) ≤
      ENNReal.ofReal (K * gaussianQ ((b - c) / Real.sqrt 2)) := by
    rw [Set.compl_Ioi, gaussianReal_of_var_ne_zero 0 one_ne_zero,
      setLIntegral_withDensity_eq_setLIntegral_mul volume
        (measurable_gaussianPDF 0 1) hg_meas measurableSet_Iic]
    have hmono :
        ∫⁻ t in Set.Iic c, (gaussianPDF 0 1 * g) t ∂volume ≤
          ∫⁻ t in Set.Iic c,
            ENNReal.ofReal K * gaussianPDF ((b + c) / 2) (1 / 2) t ∂volume := by
      refine setLIntegral_mono' measurableSet_Iic fun t ht ↦ ?_
      have hle : t ≤ c := Set.mem_Iic.mp ht
      have hnot : ¬ c < t := not_lt_of_ge hle
      simp only [Pi.mul_apply, g, hnot, ↓reduceIte]
      exact gaussianPDF_mul_gaussianQ_mitrinovic_le hb_nonneg hle
    have hconst_int :
        ∫⁻ t in Set.Iic c, ENNReal.ofReal K * gaussianPDF ((b + c) / 2) (1 / 2) t ∂volume =
          ENNReal.ofReal K * (gaussianReal ((b + c) / 2) (1 / 2)) (Set.Iic c) := by
      rw [lintegral_const_mul _ (measurable_gaussianPDF _ _),
        ← withDensity_apply (gaussianPDF ((b + c) / 2) (1 / 2)) measurableSet_Iic,
        ← gaussianReal_of_var_ne_zero ((b + c) / 2) (by norm_num : (1 / 2 : ℝ≥0) ≠ 0)]
    have hv_half : (0 : ℝ≥0) < (1 / 2 : ℝ≥0) := by norm_num
    have hgauss_half : (gaussianReal ((b + c) / 2) (1 / 2)) (Set.Iic c) =
        ENNReal.ofReal (gaussianQ ((b - c) / Real.sqrt 2)) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← Measure.real_def]
      have hdiv_eq : ((b - c) / 2) / Real.sqrt ((1 / 2 : ℝ≥0) : ℝ) =
          (b - c) / Real.sqrt 2 := by
        have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt two_pos.le
        have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
        calc
          ((b - c) / 2) / Real.sqrt ((1 / 2 : ℝ≥0) : ℝ)
              = (b - c) * Real.sqrt 2 / 2 := by
                push_cast
                rw [Real.sqrt_div (by norm_num), Real.sqrt_one, one_div, div_inv_eq_mul,
                  div_mul_eq_mul_div]
          _ = ((b - c) * Real.sqrt 2) / (Real.sqrt 2 * Real.sqrt 2) := by
                congr 1
                exact hsq2.symm
          _ = (b - c) / Real.sqrt 2 := mul_div_mul_right _ _ h2ne
      have hc_set : Set.Iic c = Set.Iic ((b + c) / 2 - (b - c) / 2) := by
        congr 1
        ring
      rw [hc_set, gaussianReal_real_Iic_eq_gaussianQ ((b + c) / 2) hv_half ((b - c) / 2), hdiv_eq]
    refine hmono.trans_eq ?_
    rw [hconst_int, hgauss_half, ← ENNReal.ofReal_mul (by dsimp [K]; positivity)]
  have hENN_le : obsLaw d β x Event ≤
      ENNReal.ofReal (gaussianQ c + K * gaussianQ ((b - c) / Real.sqrt 2)) := by
    rw [hmeas_eq, hprod]
    refine hlint_le.trans ?_
    rw [hsplit_int, hpart1]
    refine (add_le_add le_rfl hpart2).trans_eq ?_
    rw [← ENNReal.ofReal_add (gaussianQ_nonneg c)
      (mul_nonneg (by dsimp [K]; positivity) (gaussianQ_nonneg _))]
  rw [Measure.real_def]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity)
    (hENN_le.trans (ENNReal.ofReal_le_ofReal ?_))
  exact mitrinovic_zero_overlap_real_le hM2 hp hε

/-- Sharp Mills-ratio shell-failure bound on the zero-overlap shell (Lemma 3,
$k' = 0$): for all $2 \le p$, $1 \le d \le k \le p$, $0 < k$, $0 < \varepsilon$, and
`gammaUBEpsilon p k d 0 ε < γ`, `P_x(∃ xHat ∈ S_0(x), S(x) < S(xHat)) ≤ 1 / (√π * p^ε)`. -/
theorem prob_max_overlapShell_zero_gt_le_inv_sqrt_pi_mul_pow {p k d : ℕ} {ε γ : ℝ}
    (hp : 2 ≤ p) (hd : 1 ≤ d) (hdk : d ≤ k) (hk_pos : 0 < k) (hε : 0 < ε)
    (hγ : gammaUBEpsilon p k d 0 ε < γ) (x : Solution p k) :
    (obsLaw d (biasOfSNR p k d γ) x).real
        {Y | ∃ xHat ∈ overlapShell x 0,
          subhypergraphScore d Y x < subhypergraphScore d Y xHat} ≤
      1 / (Real.sqrt Real.pi * (p : ℝ) ^ ε) := by
  by_cases hpk : k ≤ p - k
  · have hM_pos : 1 ≤ shellCountTotal p k 0 := by
      rw [shellCountTotal_def, Nat.choose_zero_right, Nat.sub_zero, one_mul]
      exact Nat.choose_pos hpk
    rcases eq_or_lt_of_le hM_pos with hM1 | hM2
    · exact prob_max_overlapShell_zero_gt_card_one hp hd hdk hk_pos hε hγ x hM1
    · exact prob_max_overlapShell_zero_gt_card_ge_two hp hd hdk hk_pos hε hγ x hM2
  · have hemp := overlapShell_eq_empty_of_lt x (Nat.zero_le k) (by omega)
    have hset : {Y : ObsVec p d | ∃ xHat ∈ overlapShell x 0,
        subhypergraphScore d Y x < subhypergraphScore d Y xHat} = ∅ := by
      ext Y
      simp [hemp]
    rw [hset, measureReal_empty]
    positivity

/-- Sharp Mills-ratio shell-failure bound on the zero-overlap shell averaged under
`jointPlantedLaw` (Lemma 3, $k' = 0$). -/
theorem jointPlantedLaw_max_overlapShell_zero_gt_le_inv_sqrt_pi_mul_pow {p k d : ℕ} {ε γ : ℝ}
    (hp : 2 ≤ p) (hd : 1 ≤ d) (hdk : d ≤ k) (hkp : k ≤ p) (hk_pos : 0 < k) (hε : 0 < ε)
    (hγ : gammaUBEpsilon p k d 0 ε < γ) :
    (jointPlantedLaw p k d (biasOfSNR p k d γ)).real
        {ω | ∃ xHat ∈ overlapShell ω.1 0,
          subhypergraphScore d ω.2 ω.1 < subhypergraphScore d ω.2 xHat} ≤
      1 / (Real.sqrt Real.pi * (p : ℝ) ^ ε) := by
  rw [jointPlantedLaw_real_eq_avg hkp _ measurableSet_overlapShell_gt]
  have hchoose_pos : (0 : ℝ) < Nat.choose p k := Nat.cast_pos.mpr (Nat.choose_pos hkp)
  calc
    (∑ x : Solution p k, (obsLaw d (biasOfSNR p k d γ) x).real
        {Y | (x, Y) ∈ {ω : Solution p k × ObsVec p d |
          ∃ xHat ∈ overlapShell ω.1 0,
            subhypergraphScore d ω.2 ω.1 < subhypergraphScore d ω.2 xHat}}) /
        (Nat.choose p k : ℝ)
        ≤ (∑ _x : Solution p k, 1 / (Real.sqrt Real.pi * (p : ℝ) ^ ε)) /
            (Nat.choose p k : ℝ) := by
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ ↦ ?_) hchoose_pos.le
      exact prob_max_overlapShell_zero_gt_le_inv_sqrt_pi_mul_pow hp hd hdk hk_pos hε hγ x
    _ = 1 / (Real.sqrt Real.pi * (p : ℝ) ^ ε) := by
      rw [Finset.sum_const, Finset.card_univ, card_solution, nsmul_eq_mul,
        mul_div_cancel_left₀ _ hchoose_pos.ne']

end Papers.arxiv_2011_11500

end
