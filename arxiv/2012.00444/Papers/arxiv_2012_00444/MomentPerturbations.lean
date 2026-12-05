module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arlene K. H. Kim, Adityanand Guntuboyina,
   "Minimax bounds for estimating multivariate Gaussian location mixtures", arXiv:2012.00444,
   https://arxiv.org/abs/2012.00444. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_00444.MomentSpacing

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Perturbed Moment Mixing Measures, $p$-th Moment Bound, and Mixture Densities

Normalized weights `momentLBWeight`, perturbation shifts `momentLBDelta`, perturbed lattice centers
`momentLBCenter`, discrete mixing measures `momentLBMeasure`, $p$-th moment verification
(`momentLBMeasure_mem_momentMixingMeasures`), and induced Gaussian location mixture densities
`momentLBPDF ∈ gaussianLocationMixturesOf d (momentMixingMeasures d p K)` for Theorem 2.3,
following Kim and Guntuboyina (*Minimax bounds for estimating multivariate Gaussian location
mixtures*, `arXiv:2012.00444v1`).

## Main declarations

- `Papers.«arxiv-2012.00444».momentLBWeight`, `Papers.«arxiv-2012.00444».momentLBDelta`,
  `Papers.«arxiv-2012.00444».momentLBCenter`, `Papers.«arxiv-2012.00444».momentLBMeasure`, and
  `Papers.«arxiv-2012.00444».momentLBPDF`: perturbed discrete lattice Gaussian mixtures.
- `Papers.«arxiv-2012.00444».momentLB_sum_rpow_le` and
  `Papers.«arxiv-2012.00444».momentLBPDF_mem_gaussianLocationMixturesOf`: uniform $p$-th moment
  bound `(6 * max (d^p) d)^(1/p)` and membership in `𝓕_{𝒢_2(p, K)}`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2012.00444v1`):
- Section 3.4 (lines 1148–1248): perturbed lattice weights, moment verification, and mixture
  construction.

## Formalization notes

See `README.md#formalization-notes` for the `0 < p < 1` WLOG reduction (`main.tex:1274`) and
the `l = 1` integral endpoint (`main.tex:1292`).
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2012_00444

/-! ### 1. Uniform $p$-th Moment Bound on the Widened Lattice -/

section MomentBound

lemma momentLB_sum_rpow_le {d n : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p)
    (hk0 : 3 ≤ momentGridK0 d n p) (hM : 1 ≤ momentGridM d n p)
    (hloglog : Real.log (Real.log (momentGridK0 d n p : ℝ)) ≤ momentGridM d n p)
    (hMp : (2 : ℝ) ^ d ≤ momentGridM d n p * p) :
    momentLBNormConst d n p *
      ∑ ℓ : Fin d → Fin (momentGridK0 d n p),
        momentLBUnnormWeight d n p ℓ * ‖momentLBPt d n p ℓ‖ ^ p ≤
      6 * max ((d : ℝ) ^ p) (d : ℝ) := by
  have hk0_pos : 1 ≤ momentGridK0 d n p := by omega
  have hM_pos : 0 < momentGridM d n p := lt_of_lt_of_le zero_lt_one hM
  have hM'_ge : momentGridM d n p ≤ momentLBSpacing d n p := momentGridM_le_momentLBSpacing d n p
  have hM'_pos : 0 < momentLBSpacing d n p := lt_of_lt_of_le hM_pos hM'_ge
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  let hd0 : Fin d := ⟨0, hd⟩
  have h1d_coord_le :
      ∑ l₀ : Fin (momentGridK0 d n p), (momentLBCoord d n p l₀)⁻¹ ≤ 3 := by
    have hinv_le : ∀ l₀ : Fin (momentGridK0 d n p),
        (momentLBCoord d n p l₀)⁻¹ ≤ (momentGridCoord d n p l₀)⁻¹ := fun l₀ ↦
      inv_anti₀ (lt_of_lt_of_le zero_lt_one (one_le_momentGridCoord d n p l₀))
        (momentGridCoord_le_momentLBCoord d n p l₀)
    have hgrid_sum : ∑ l₀ : Fin (momentGridK0 d n p), (momentGridCoord d n p l₀)⁻¹ ≤ 3 := by
      have h0 : (momentGridCoord d n p 0)⁻¹ = 1 := by simp
      have h1 : (momentGridCoord d n p 1)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (one_le_momentGridCoord d n p 1)
      have h2 : (momentGridCoord d n p 2)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (one_le_momentGridCoord d n p 2)
      rcases eq_or_lt_of_le hk0 with hk3 | hk4
      · rw [← hk3, Fin.sum_univ_three]
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h0]
        linarith
      · obtain ⟨m, hm⟩ : ∃ m : ℕ, momentGridK0 d n p = m + 4 := ⟨momentGridK0 d n p - 4, by omega⟩
        have hcont_fn : ∀ (u v : ℝ), 3 ≤ u → u ≤ v →
            ContinuousOn (fun x : ℝ ↦ (x * momentGridM d n p * Real.log x)⁻¹) (Set.uIcc u v) := by
          intro u v hu huv
          have hlog_fn : ContinuousOn Real.log (Set.uIcc u v) :=
            Real.continuousOn_log.mono fun x hx ↦ by
              rw [Set.uIcc_of_le huv] at hx
              exact Set.mem_compl_singleton_iff.mpr (by linarith [hx.1])
          refine ContinuousOn.inv₀
            ((continuousOn_id.mul continuousOn_const).mul hlog_fn) fun x hx ↦ ?_
          rw [Set.uIcc_of_le huv] at hx
          have hx3 : (3 : ℝ) ≤ x := le_trans hu hx.1
          have hlog3 : 1 < Real.log 3 := by
            rw [← Real.log_exp 1]
            exact Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_d9.trans (by norm_num))
          have hlogx : 0 < Real.log x := lt_of_lt_of_le (lt_trans zero_lt_one hlog3)
            (Real.log_le_log (by norm_num) hx3)
          positivity
        have hsplit : ∑ l : Fin (momentGridK0 d n p), (momentGridCoord d n p l)⁻¹ =
            (momentGridCoord d n p 0)⁻¹ + (momentGridCoord d n p 1)⁻¹ +
              (momentGridCoord d n p 2)⁻¹ + (momentGridCoord d n p 3)⁻¹ +
              ∑ l : Fin m, (momentGridCoord d n p (l + 4))⁻¹ := by
          rw [hm, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
          simp only [Fin.val_zero, Fin.val_succ]
          ring
        have hlog3 : 1 < Real.log 3 := by
          rw [← Real.log_exp 1]
          exact Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_d9.trans (by norm_num))
        have hlog4 : 1 < Real.log 4 := by
          rw [← Real.log_exp 1]
          exact Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_d9.trans (by norm_num))
        have hhalf_log2 : (1 / 2 : ℝ) < Real.log 2 := by
          have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
          have hlog4' : Real.log 4 = 2 * Real.log 2 := by rw [h4, Real.log_pow]; norm_num
          linarith
        have hpiece : ∀ l : Fin m,
            (momentGridCoord d n p (l + 4))⁻¹ ≤
              ∫ x in ((l : ℝ) + 3)..((l : ℝ) + 4), (x * momentGridM d n p * Real.log x)⁻¹ := by
          intro l
          have hint_le := intervalIntegral.integral_mono_on (μ := volume) (by linarith)
            continuousOn_const.intervalIntegrable
            (hcont_fn ((l : ℝ) + 3) ((l : ℝ) + 4)
              (by linarith [Nat.cast_nonneg (α := ℝ) l])
              (by linarith [Nat.cast_nonneg (α := ℝ) l])).intervalIntegrable
            fun x hx ↦ by
              have hx3 : (3 : ℝ) ≤ x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) l]
              have hlogx : 0 < Real.log x := lt_of_lt_of_le (lt_trans zero_lt_one hlog3)
                (Real.log_le_log (by norm_num) hx3)
              have hlog_le : Real.log x ≤ Real.log ((((l + 4 : ℕ) : ℝ) + 1) * Real.exp 1) := by
                refine Real.log_le_log (by linarith) ?_
                have h1 : x ≤ ((l + 4 : ℕ) : ℝ) + 1 := by push_cast; linarith [hx.2]
                nlinarith [Real.one_le_exp zero_le_one]
              have hbase_le :
                  x * momentGridM d n p * Real.log x ≤ momentGridCoord d n p (l + 4) := by
                rw [momentGridCoord_def]
                have hxl : x ≤ ((l + 4 : ℕ) : ℝ) := by push_cast; exact hx.2
                have ha := mul_le_mul hxl hlog_le hlogx.le (by positivity)
                have hb := mul_le_mul_of_nonneg_left ha hM_pos.le
                linarith
              exact inv_anti₀ (by positivity) hbase_le
          rw [intervalIntegral.integral_const, smul_eq_mul,
            show ((l : ℝ) + 4) - ((l : ℝ) + 3) = 1 by ring, one_mul] at hint_le
          exact hint_le
        have hsum_int : ∑ l : Fin m,
            ∫ x in ((l : ℝ) + 3)..((l : ℝ) + 4), (x * momentGridM d n p * Real.log x)⁻¹ =
            ∫ x in (3 : ℝ)..((m : ℝ) + 3), (x * momentGridM d n p * Real.log x)⁻¹ := by
          rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
            ∫ x in ((k : ℝ) + 3)..((k : ℝ) + 4), (x * momentGridM d n p * Real.log x)⁻¹)]
          have hadj := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (n := m)
            (f := fun x : ℝ ↦ (x * momentGridM d n p * Real.log x)⁻¹)
            (a := fun k : ℕ ↦ (k : ℝ) + 3)
            (fun k _ ↦ by
              push_cast
              exact (hcont_fn ((k : ℝ) + 3) ((k : ℝ) + 1 + 3)
                (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith)).intervalIntegrable)
          simpa [add_assoc, show (1 : ℝ) + 3 = 4 by norm_num] using hadj
        have hftc : ∫ x in (3 : ℝ)..((m : ℝ) + 3), (x * momentGridM d n p * Real.log x)⁻¹ =
            (momentGridM d n p)⁻¹ *
              (Real.log (Real.log ((m : ℝ) + 3)) - Real.log (Real.log 3)) := by
          let G : ℝ → ℝ := fun x ↦ (momentGridM d n p)⁻¹ * Real.log (Real.log x)
          have hderiv : ∀ x ∈ Set.uIcc (3 : ℝ) ((m : ℝ) + 3),
              HasDerivAt G ((x * momentGridM d n p * Real.log x)⁻¹) x := by
            intro x hx
            rw [Set.uIcc_of_le (by linarith [Nat.cast_nonneg (α := ℝ) m])] at hx
            have hx_pos : 0 < x := by linarith [hx.1]
            have hlogx : 0 < Real.log x := lt_of_lt_of_le (lt_trans zero_lt_one hlog3)
              (Real.log_le_log (by norm_num) hx.1)
            have hdG := ((Real.hasDerivAt_log hlogx.ne').comp x
              (Real.hasDerivAt_log hx_pos.ne')).const_mul (momentGridM d n p)⁻¹
            refine hdG.congr_deriv ?_
            rw [mul_inv, mul_inv]
            ring
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
            (hcont_fn 3 ((m : ℝ) + 3) le_rfl
              (by linarith [Nat.cast_nonneg (α := ℝ) m])).intervalIntegrable]
          dsimp only [G]
          ring
        have hlog3_nn : 0 ≤ Real.log (Real.log 3) := Real.log_nonneg hlog3.le
        have hlog_m3 : Real.log (Real.log ((m : ℝ) + 3)) ≤
            Real.log (Real.log (momentGridK0 d n p : ℝ)) := by
          have hm3_le : (m : ℝ) + 3 ≤ (momentGridK0 d n p : ℝ) := by rw [hm]; push_cast; linarith
          have hlog_m3_pos : 0 < Real.log ((m : ℝ) + 3) :=
            lt_of_lt_of_le (lt_trans zero_lt_one hlog3)
              (Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m]))
          exact Real.log_le_log hlog_m3_pos (Real.log_le_log (by positivity) hm3_le)
        have hint_le_one :
            ∫ x in (3 : ℝ)..((m : ℝ) + 3), (x * momentGridM d n p * Real.log x)⁻¹ ≤ 1 := by
          rw [hftc]
          calc (momentGridM d n p)⁻¹ *
                  (Real.log (Real.log ((m : ℝ) + 3)) - Real.log (Real.log 3))
              ≤ (momentGridM d n p)⁻¹ * momentGridM d n p :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ = 1 := inv_mul_cancel₀ hM_pos.ne'
        have h1_half : (momentGridCoord d n p 1)⁻¹ ≤ 2 / 5 := by
          have hlog : 3 / 2 ≤ Real.log (2 * Real.exp 1) := by
            rw [Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp]
            linarith
          have hc1 : 5 / 2 ≤ momentGridCoord d n p 1 := by
            rw [momentGridCoord_def]
            norm_num
            nlinarith
          rw [inv_le_comm₀ (by positivity) (by norm_num)]
          linarith
        have h2_third : (momentGridCoord d n p 2)⁻¹ ≤ 1 / 5 := by
          have hlog : 2 ≤ Real.log (3 * Real.exp 1) := by
            rw [Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp]
            linarith
          have hc2 : 5 ≤ momentGridCoord d n p 2 := by
            rw [momentGridCoord_def]
            norm_num
            nlinarith
          rw [inv_le_comm₀ (by positivity) (by norm_num)]
          linarith
        have h3_quarter : (momentGridCoord d n p 3)⁻¹ ≤ 1 / 7 := by
          have hlog : 2 ≤ Real.log (4 * Real.exp 1) := by
            rw [Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp]
            linarith
          have hc3 : 7 ≤ momentGridCoord d n p 3 := by
            rw [momentGridCoord_def]
            norm_num
            nlinarith
          rw [inv_le_comm₀ (by positivity) (by norm_num)]
          linarith
        calc ∑ l : Fin (momentGridK0 d n p), (momentGridCoord d n p l)⁻¹
            ≤ (1 + 2 / 5 + 1 / 5 + 1 / 7) +
                ∑ l : Fin m,
                  ∫ x in ((l : ℝ) + 3)..((l : ℝ) + 4), (x * momentGridM d n p * Real.log x)⁻¹ := by
              rw [hsplit, h0]
              linarith [Finset.sum_le_sum (s := Finset.univ) fun l _ ↦ hpiece l]
          _ = (1 + 2 / 5 + 1 / 5 + 1 / 7) +
                ∫ x in (3 : ℝ)..((m : ℝ) + 3), (x * momentGridM d n p * Real.log x)⁻¹ := by
              rw [hsum_int]
          _ ≤ (1 + 2 / 5 + 1 / 5 + 1 / 7) + 1 := add_le_add_right hint_le_one _
          _ ≤ 3 := by norm_num
    exact (Finset.sum_le_sum fun l₀ _ ↦ hinv_le l₀).trans hgrid_sum
  have hprod_le_two :
      ∏ j : Fin (d - 1), (1 + (momentLBSpacing d n p * (p + 1 + (j : ℝ)))⁻¹) ≤ 2 := by
    have hle_grid :
        ∏ j : Fin (d - 1), (1 + (momentLBSpacing d n p * (p + 1 + (j : ℝ)))⁻¹) ≤
        ∏ j : Fin (d - 1), (1 + (momentGridM d n p * (p + 1 + (j : ℝ)))⁻¹) := by
      refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ ?_
      have hpos1 : 0 < momentGridM d n p * (p + 1 + (j : ℝ)) := by positivity
      have hmul : momentGridM d n p * (p + 1 + (j : ℝ)) ≤
          momentLBSpacing d n p * (p + 1 + (j : ℝ)) :=
        mul_le_mul_of_nonneg_right hM'_ge (by positivity)
      linarith [inv_anti₀ hpos1 hmul]
    have hgrid_prod :
        ∏ j : Fin (d - 1), (1 + (momentGridM d n p * (p + 1 + (j : ℝ)))⁻¹) ≤ 2 := by
      have hmd : d - 1 ≤ d := Nat.sub_le d 1
      have hmp_pos : 0 < momentGridM d n p * p := mul_pos hM_pos hp
      have hle_pow : ∏ j : Fin (d - 1), (1 + (momentGridM d n p * (p + 1 + (j : ℝ)))⁻¹) ≤
          (1 + (momentGridM d n p * p)⁻¹) ^ d := by
        calc ∏ j : Fin (d - 1), (1 + (momentGridM d n p * (p + 1 + (j : ℝ)))⁻¹)
            ≤ ∏ _j : Fin (d - 1), (1 + (momentGridM d n p * p)⁻¹) := by
              refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ ?_
              have hle : momentGridM d n p * p ≤
                  momentGridM d n p * (p + 1 + (j : ℝ)) :=
                mul_le_mul_of_nonneg_left
                  (by linarith [Nat.cast_nonneg (α := ℝ) j]) hM_pos.le
              linarith [inv_anti₀ hmp_pos hle]
          _ = (1 + (momentGridM d n p * p)⁻¹) ^ (d - 1) := by simp
          _ ≤ (1 + (momentGridM d n p * p)⁻¹) ^ d :=
              pow_le_pow_right₀ (le_add_of_nonneg_right (inv_nonneg.mpr hmp_pos.le)) hmd
      have hbern : ∀ (x : ℝ) (k : ℕ), 0 ≤ x → x ≤ 1 →
          (1 + x) ^ k ≤ 1 + ((2 : ℝ) ^ k - 1) * x := by
        intro x k hx0 hx1
        induction k with
        | zero => simp
        | succ k ih =>
            have hsq : x ^ 2 ≤ x := by nlinarith
            have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
            calc (1 + x) ^ (k + 1) = (1 + x) ^ k * (1 + x) := by ring
              _ ≤ (1 + ((2 : ℝ) ^ k - 1) * x) * (1 + x) :=
                  mul_le_mul_of_nonneg_right ih (by linarith)
              _ = 1 + (2 : ℝ) ^ k * x + ((2 : ℝ) ^ k - 1) * x ^ 2 := by ring
              _ ≤ 1 + (2 : ℝ) ^ k * x + ((2 : ℝ) ^ k - 1) * x := by nlinarith
              _ = 1 + ((2 : ℝ) ^ (k + 1) - 1) * x := by ring
      have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := pow_pos (by norm_num) d
      have h2d_ge : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
      have hmp_ge : (1 : ℝ) ≤ momentGridM d n p * p := le_trans h2d_ge hMp
      have hinv_le : (momentGridM d n p * p)⁻¹ ≤ ((2 : ℝ) ^ d)⁻¹ := inv_anti₀ h2d_pos hMp
      have hxd : ((2 : ℝ) ^ d - 1) * (momentGridM d n p * p)⁻¹ ≤ 1 := by
        calc ((2 : ℝ) ^ d - 1) * (momentGridM d n p * p)⁻¹
            ≤ ((2 : ℝ) ^ d - 1) * ((2 : ℝ) ^ d)⁻¹ :=
              mul_le_mul_of_nonneg_left hinv_le (by linarith)
          _ = 1 - ((2 : ℝ) ^ d)⁻¹ := by
              rw [sub_mul, mul_inv_cancel₀ h2d_pos.ne', one_mul]
          _ ≤ 1 := by linarith [inv_pos.mpr h2d_pos]
      calc ∏ j : Fin (d - 1), (1 + (momentGridM d n p * (p + 1 + (j : ℝ)))⁻¹)
          ≤ (1 + (momentGridM d n p * p)⁻¹) ^ d := hle_pow
        _ ≤ 1 + ((2 : ℝ) ^ d - 1) * (momentGridM d n p * p)⁻¹ :=
            hbern _ d (by positivity) (inv_le_one_of_one_le₀ hmp_ge)
        _ ≤ 2 := by linarith
    exact hle_grid.trans hgrid_prod
  have h1d_split :
      (∑ ℓ : Fin d → Fin (momentGridK0 d n p),
        momentLBUnnormWeight d n p ℓ * (momentLBPt d n p ℓ hd0) ^ p) ≤
      (∑ l₀ : Fin (momentGridK0 d n p), (momentLBCoord d n p l₀)⁻¹) *
        ∏ j : Fin (d - 1), (1 + (momentLBSpacing d n p * (p + 1 + (j : ℝ)))⁻¹) := by
    have hd_succ : (d - 1) + 1 = d := Nat.sub_add_cancel hd
    let e : (Fin (momentGridK0 d n p) × (Fin (d - 1) → Fin (momentGridK0 d n p))) ≃
        (Fin d → Fin (momentGridK0 d n p)) :=
      (Fin.consEquiv fun _ : Fin ((d - 1) + 1) ↦ Fin (momentGridK0 d n p)).trans
        (Equiv.piCongrLeft' (fun _ : Fin ((d - 1) + 1) ↦ Fin (momentGridK0 d n p))
          (finCongr hd_succ))
    rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_le_sum fun l₀ _ ↦ ?_
    have hcoord_pos : 0 < momentLBCoord d n p l₀ :=
      lt_of_lt_of_le zero_lt_one (one_le_momentLBCoord d n p l₀)
    have hterm_eq : ∀ ℓ' : Fin (d - 1) → Fin (momentGridK0 d n p),
        momentLBUnnormWeight d n p (e (l₀, ℓ')) * (momentLBPt d n p (e (l₀, ℓ')) hd0) ^ p =
        (momentLBCoord d n p l₀ +
          ∑ j : Fin (d - 1), (momentLBCoord d n p (ℓ' j) - 1)) ^ (-(p + d)) *
          (momentLBCoord d n p l₀) ^ p := by
      intro ℓ'
      let ℓ₀ : Fin ((d - 1) + 1) → Fin (momentGridK0 d n p) := Fin.cons l₀ ℓ'
      have h0_eq : e (l₀, ℓ') hd0 = l₀ := by
        simp [e, Equiv.piCongrLeft'_apply, hd0]
      have hpt0 : momentLBPt d n p (e (l₀, ℓ')) hd0 = momentLBCoord d n p l₀ := by
        rw [momentLBPt_apply, h0_eq]
      have hsum_eq : (1 + ∑ i : Fin d, (momentLBPt d n p (e (l₀, ℓ')) i - 1)) =
          momentLBCoord d n p l₀ +
            ∑ j : Fin (d - 1), (momentLBCoord d n p (ℓ' j) - 1) := by
        have hsum_congr : ∑ i : Fin d, (momentLBPt d n p (e (l₀, ℓ')) i - 1) =
            ∑ i : Fin ((d - 1) + 1), (momentLBCoord d n p (ℓ₀ i) - 1) := by
          refine (Equiv.sum_comp (finCongr hd_succ)
            (fun i : Fin d ↦ momentLBPt d n p (e (l₀, ℓ')) i - 1)).symm.trans ?_
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [e, ℓ₀, momentLBPt_apply, Equiv.piCongrLeft'_apply]
        rw [hsum_congr, Fin.sum_univ_succ]
        simp only [ℓ₀, Fin.cons_zero, Fin.cons_succ]
        ring
      rw [momentLBUnnormWeight_def, hsum_eq, hpt0]
    simp_rw [hterm_eq, ← Finset.sum_mul]
    have hinner :
        (∑ ℓ' : Fin (d - 1) → Fin (momentGridK0 d n p),
          (momentLBCoord d n p l₀ +
            ∑ j : Fin (d - 1), (momentLBCoord d n p (ℓ' j) - 1)) ^ (-(p + d))) ≤
        (momentLBCoord d n p l₀) ^ (-(p + 1)) *
          ∏ j : Fin (d - 1), (1 + (momentLBSpacing d n p * (p + 1 + (j : ℝ)))⁻¹) := by
      have heq : (∑ ℓ' : Fin (d - 1) → Fin (momentGridK0 d n p),
          (momentLBCoord d n p l₀ +
            ∑ j : Fin (d - 1), (momentLBCoord d n p (ℓ' j) - 1)) ^ (-(p + d))) =
          momentLBInnerSum d n p (d - 1) (p + 1) (momentLBCoord d n p l₀) := by
        rw [momentLBInnerSum_eq_sum]
        refine Finset.sum_congr rfl fun ℓ' _ ↦ ?_
        rw [Nat.cast_sub hd, Nat.cast_one]
        congr 1
        ring
      rw [heq]
      exact momentLBInnerSum_le hk0_pos hM'_pos (d - 1) (by linarith)
        (one_le_momentLBCoord d n p l₀)
    calc (∑ ℓ' : Fin (d - 1) → Fin (momentGridK0 d n p),
            (momentLBCoord d n p l₀ +
              ∑ j : Fin (d - 1), (momentLBCoord d n p (ℓ' j) - 1)) ^ (-(p + d))) *
            (momentLBCoord d n p l₀) ^ p
        ≤ ((momentLBCoord d n p l₀) ^ (-(p + 1)) *
            ∏ j : Fin (d - 1), (1 + (momentLBSpacing d n p * (p + 1 + (j : ℝ)))⁻¹)) *
            (momentLBCoord d n p l₀) ^ p :=
          mul_le_mul_of_nonneg_right hinner (Real.rpow_nonneg hcoord_pos.le p)
      _ = ((momentLBCoord d n p l₀) ^ (-(p + 1)) * (momentLBCoord d n p l₀) ^ p) *
            ∏ j : Fin (d - 1), (1 + (momentLBSpacing d n p * (p + 1 + (j : ℝ)))⁻¹) := by ring
      _ = (momentLBCoord d n p l₀)⁻¹ *
            ∏ j : Fin (d - 1), (1 + (momentLBSpacing d n p * (p + 1 + (j : ℝ)))⁻¹) := by
          rw [← Real.rpow_add hcoord_pos, show -(p + 1) + p = -(1 : ℝ) by ring,
            Real.rpow_neg_one]
  have h1d_le_six :
      (∑ ℓ : Fin d → Fin (momentGridK0 d n p),
        momentLBUnnormWeight d n p ℓ * (momentLBPt d n p ℓ hd0) ^ p) ≤ 6 :=
    h1d_split.trans ((mul_le_mul h1d_coord_le hprod_le_two
      (Finset.prod_nonneg fun _ _ ↦ by positivity) (by norm_num)).trans_eq (by norm_num))
  have hsymm : ∀ i : Fin d,
      (∑ ℓ : Fin d → Fin (momentGridK0 d n p),
        momentLBUnnormWeight d n p ℓ * (momentLBPt d n p ℓ i) ^ p) =
      ∑ ℓ : Fin d → Fin (momentGridK0 d n p),
        momentLBUnnormWeight d n p ℓ * (momentLBPt d n p ℓ hd0) ^ p := by
    intro i
    let σ : Equiv.Perm (Fin d) := Equiv.swap i hd0
    refine Fintype.sum_equiv (Equiv.piCongrLeft' (fun _ : Fin d ↦ Fin (momentGridK0 d n p)) σ)
      _ _ fun ℓ ↦ ?_
    have hw : momentLBUnnormWeight d n p
        (Equiv.piCongrLeft' (fun _ : Fin d ↦ Fin (momentGridK0 d n p)) σ ℓ) =
        momentLBUnnormWeight d n p ℓ := by
      simp only [momentLBUnnormWeight_def, momentLBPt_apply]
      congr 2
      exact Equiv.sum_comp σ fun j : Fin d ↦ momentLBCoord d n p (ℓ j) - 1
    have hc : momentLBPt d n p
        (Equiv.piCongrLeft' (fun _ : Fin d ↦ Fin (momentGridK0 d n p)) σ ℓ) hd0 =
        momentLBPt d n p ℓ i := by
      simp [momentLBPt_apply, σ]
    rw [hw, hc]
  have hnorm_rpow : ∀ ℓ : Fin d → Fin (momentGridK0 d n p),
      ‖momentLBPt d n p ℓ‖ ^ p ≤
        max ((d : ℝ) ^ (p - 1)) 1 * ∑ i : Fin d, (momentLBPt d n p ℓ i) ^ p := by
    intro ℓ
    have hu : ∀ i : Fin d, 0 ≤ momentLBPt d n p ℓ i := fun i ↦
      le_trans zero_le_one (one_le_momentLBPt d n p ℓ i)
    have hsq_le : ∑ i : Fin d, (momentLBPt d n p ℓ i) ^ 2 ≤
        (∑ i : Fin d, momentLBPt d n p ℓ i) ^ 2 := by
      have hdiff : 0 ≤ (∑ i : Fin d, momentLBPt d n p ℓ i) ^ 2 -
          ∑ i : Fin d, (momentLBPt d n p ℓ i) ^ 2 := by
        rw [sq, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_nonneg fun i _ ↦ ?_
        have hi : (momentLBPt d n p ℓ i) ^ 2 ≤
            ∑ j : Fin d, momentLBPt d n p ℓ i * momentLBPt d n p ℓ j := by
          calc (momentLBPt d n p ℓ i) ^ 2 = momentLBPt d n p ℓ i * momentLBPt d n p ℓ i := sq _
            _ ≤ ∑ j : Fin d, momentLBPt d n p ℓ i * momentLBPt d n p ℓ j :=
                Finset.single_le_sum (fun j _ ↦ mul_nonneg (hu i) (hu j)) (Finset.mem_univ i)
        linarith
      linarith
    have hnorm_le_sum : ‖momentLBPt d n p ℓ‖ ^ p ≤ (∑ i : Fin d, momentLBPt d n p ℓ i) ^ p := by
      have h1 : ‖momentLBPt d n p ℓ‖ ^ p = (‖momentLBPt d n p ℓ‖ ^ 2) ^ (p / 2) := by
        rw [← Real.rpow_natCast ‖momentLBPt d n p ℓ‖ 2, ← Real.rpow_mul (norm_nonneg _)]
        congr 1; ring
      rw [h1, EuclideanSpace.real_norm_sq_eq]
      calc (∑ i : Fin d, (momentLBPt d n p ℓ i) ^ 2) ^ (p / 2)
          ≤ ((∑ i : Fin d, momentLBPt d n p ℓ i) ^ 2) ^ (p / 2) :=
            Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsq_le (by positivity)
        _ = (∑ i : Fin d, momentLBPt d n p ℓ i) ^ p := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ hu i)]
            congr 1; ring
    rcases le_or_gt 1 p with hp1 | hp1
    · have hjensen := Real.rpow_arith_mean_le_arith_mean_rpow (s := Finset.univ)
        (w := fun _ : Fin d ↦ (d : ℝ)⁻¹) (z := fun i ↦ momentLBPt d n p ℓ i)
        (fun _ _ ↦ by positivity) (by simp [Finset.card_univ, mul_inv_cancel₀ hd_pos.ne'])
        (fun i _ ↦ hu i) hp1
      simp only [← Finset.mul_sum] at hjensen
      rw [Real.mul_rpow (by positivity) (Finset.sum_nonneg fun i _ ↦ hu i),
        Real.inv_rpow hd_pos.le, ← Real.rpow_neg hd_pos.le] at hjensen
      have h2 : (∑ i : Fin d, momentLBPt d n p ℓ i) ^ p ≤
          (d : ℝ) ^ (p - 1) * ∑ i : Fin d, (momentLBPt d n p ℓ i) ^ p := by
        have hmul := mul_le_mul_of_nonneg_left hjensen (Real.rpow_pos_of_pos hd_pos p).le
        calc (∑ i : Fin d, momentLBPt d n p ℓ i) ^ p
            = ((d : ℝ) ^ p * (d : ℝ) ^ (-p)) * (∑ i : Fin d, momentLBPt d n p ℓ i) ^ p := by
              rw [← Real.rpow_add hd_pos, add_neg_cancel, Real.rpow_zero, one_mul]
          _ = (d : ℝ) ^ p * ((d : ℝ) ^ (-p) * (∑ i : Fin d, momentLBPt d n p ℓ i) ^ p) := by ring
          _ ≤ (d : ℝ) ^ p * ((d : ℝ)⁻¹ * ∑ i : Fin d, (momentLBPt d n p ℓ i) ^ p) := hmul
          _ = ((d : ℝ) ^ p * (d : ℝ) ^ (-(1 : ℝ))) * ∑ i : Fin d, (momentLBPt d n p ℓ i) ^ p := by
              rw [Real.rpow_neg_one]; ring
          _ = (d : ℝ) ^ (p - 1) * ∑ i : Fin d, (momentLBPt d n p ℓ i) ^ p := by
              rw [← Real.rpow_add hd_pos, sub_eq_add_neg]
      exact hnorm_le_sum.trans (h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hu i) p)))
    · have hS_pos : 0 < ∑ i : Fin d, momentLBPt d n p ℓ i :=
        Finset.sum_pos (fun i _ ↦ lt_of_lt_of_le zero_lt_one (one_le_momentLBPt d n p ℓ i))
          ⟨hd0, Finset.mem_univ hd0⟩
      have hsum_le : ∑ i : Fin d, momentLBPt d n p ℓ i ≤
          (∑ i : Fin d, (momentLBPt d n p ℓ i) ^ p) *
            (∑ j : Fin d, momentLBPt d n p ℓ j) ^ (1 - p) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hui := Finset.single_le_sum (fun j _ ↦ hu j) (Finset.mem_univ i)
        calc momentLBPt d n p ℓ i
            = (momentLBPt d n p ℓ i) ^ (p + (1 - p)) := by simp
          _ = (momentLBPt d n p ℓ i) ^ p * (momentLBPt d n p ℓ i) ^ (1 - p) :=
              Real.rpow_add' (hu i) (by norm_num)
          _ ≤ (momentLBPt d n p ℓ i) ^ p * (∑ j : Fin d, momentLBPt d n p ℓ j) ^ (1 - p) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hu i) hui (by linarith))
                (Real.rpow_nonneg (hu i) p)
      have hpos1p : 0 < (∑ j : Fin d, momentLBPt d n p ℓ j) ^ (1 - p) :=
        Real.rpow_pos_of_pos hS_pos (1 - p)
      have h1 : (∑ i : Fin d, momentLBPt d n p ℓ i) ^ p ≤
          ∑ i : Fin d, (momentLBPt d n p ℓ i) ^ p := by
        calc (∑ i : Fin d, momentLBPt d n p ℓ i) ^ p
            = (∑ i : Fin d, momentLBPt d n p ℓ i) ^ (1 + (-(1 - p))) := by congr 1; ring
          _ = (∑ i : Fin d, momentLBPt d n p ℓ i) *
                ((∑ j : Fin d, momentLBPt d n p ℓ j) ^ (1 - p))⁻¹ := by
              rw [Real.rpow_add hS_pos, Real.rpow_one, Real.rpow_neg hS_pos.le]
          _ ≤ ∑ i : Fin d, (momentLBPt d n p ℓ i) ^ p := (mul_inv_le_iff₀ hpos1p).mpr hsum_le
      calc ‖momentLBPt d n p ℓ‖ ^ p
          ≤ (∑ i : Fin d, momentLBPt d n p ℓ i) ^ p := hnorm_le_sum
        _ ≤ 1 * ∑ i : Fin d, (momentLBPt d n p ℓ i) ^ p := by linarith
        _ ≤ max ((d : ℝ) ^ (p - 1)) 1 * ∑ i : Fin d, (momentLBPt d n p ℓ i) ^ p :=
            mul_le_mul_of_nonneg_right (le_max_right _ _)
              (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hu i) p)
  have hsum_nonneg : 0 ≤ ∑ ℓ : Fin d → Fin (momentGridK0 d n p),
      momentLBUnnormWeight d n p ℓ * ‖momentLBPt d n p ℓ‖ ^ p :=
    Finset.sum_nonneg fun ℓ _ ↦
      mul_nonneg (momentLBUnnormWeight_pos d n p ℓ).le (Real.rpow_nonneg (norm_nonneg _) p)
  have hmax_eq : max ((d : ℝ) ^ (p - 1)) 1 * (d : ℝ) = max ((d : ℝ) ^ p) (d : ℝ) := by
    rw [max_mul_of_nonneg _ _ hd_pos.le, one_mul]
    congr 1
    calc (d : ℝ) ^ (p - 1) * (d : ℝ)
        = (d : ℝ) ^ (p - 1) * (d : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (d : ℝ) ^ (p - 1 + 1) := (Real.rpow_add hd_pos _ _).symm
      _ = (d : ℝ) ^ p := by ring_nf
  calc momentLBNormConst d n p *
        ∑ ℓ : Fin d → Fin (momentGridK0 d n p),
          momentLBUnnormWeight d n p ℓ * ‖momentLBPt d n p ℓ‖ ^ p
      ≤ 1 * ∑ ℓ : Fin d → Fin (momentGridK0 d n p),
            momentLBUnnormWeight d n p ℓ * ‖momentLBPt d n p ℓ‖ ^ p :=
        mul_le_mul_of_nonneg_right (momentLBNormConst_le_one d n p hk0_pos) hsum_nonneg
    _ ≤ max ((d : ℝ) ^ (p - 1)) 1 * (d : ℝ) *
          ∑ ℓ : Fin d → Fin (momentGridK0 d n p),
            momentLBUnnormWeight d n p ℓ * (momentLBPt d n p ℓ hd0) ^ p := by
        rw [one_mul]
        have hsum_i :
            (∑ i : Fin d, ∑ ℓ : Fin d → Fin (momentGridK0 d n p),
              momentLBUnnormWeight d n p ℓ * (momentLBPt d n p ℓ i) ^ p) =
            ∑ _i : Fin d, ∑ ℓ : Fin d → Fin (momentGridK0 d n p),
              momentLBUnnormWeight d n p ℓ * (momentLBPt d n p ℓ hd0) ^ p :=
          Finset.sum_congr rfl fun i _ ↦ hsymm i
        calc ∑ ℓ : Fin d → Fin (momentGridK0 d n p),
                momentLBUnnormWeight d n p ℓ * ‖momentLBPt d n p ℓ‖ ^ p
            ≤ ∑ ℓ : Fin d → Fin (momentGridK0 d n p),
                momentLBUnnormWeight d n p ℓ *
                  (max ((d : ℝ) ^ (p - 1)) 1 * ∑ i : Fin d, (momentLBPt d n p ℓ i) ^ p) :=
              Finset.sum_le_sum fun ℓ _ ↦
                mul_le_mul_of_nonneg_left (hnorm_rpow ℓ) (momentLBUnnormWeight_pos d n p ℓ).le
          _ = max ((d : ℝ) ^ (p - 1)) 1 *
                ∑ i : Fin d, ∑ ℓ : Fin d → Fin (momentGridK0 d n p),
                  momentLBUnnormWeight d n p ℓ * (momentLBPt d n p ℓ i) ^ p := by
              rw [Finset.sum_comm, Finset.mul_sum]
              refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ by ring
          _ = max ((d : ℝ) ^ (p - 1)) 1 * (d : ℝ) *
                ∑ ℓ : Fin d → Fin (momentGridK0 d n p),
                  momentLBUnnormWeight d n p ℓ * (momentLBPt d n p ℓ hd0) ^ p := by
              rw [hsum_i]
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
    _ = max ((d : ℝ) ^ p) (d : ℝ) *
          ∑ ℓ : Fin d → Fin (momentGridK0 d n p),
            momentLBUnnormWeight d n p ℓ * (momentLBPt d n p ℓ hd0) ^ p := by rw [hmax_eq]
    _ ≤ max ((d : ℝ) ^ p) (d : ℝ) * 6 :=
        mul_le_mul_of_nonneg_left h1d_le_six (le_trans hd_pos.le (le_max_right _ _))
    _ = 6 * max ((d : ℝ) ^ p) (d : ℝ) := by ring

end MomentBound

/-! ### 2. Perturbed Discrete Lattice Mixing Measures and Mixture Densities -/

section PerturbedMomentMixtures

/-- Normalized probability weight `momentLBNormConst * momentLBUnnormWeight` at grid index `ℓ`. -/
noncomputable def momentLBWeight (d n : ℕ) (p : ℝ)
    (ℓ : Fin d → Fin (momentGridK0 d n p)) : ℝ :=
  momentLBNormConst d n p * momentLBUnnormWeight d n p ℓ

lemma momentLBWeight_def (d n : ℕ) (p : ℝ)
    (ℓ : Fin d → Fin (momentGridK0 d n p)) :
    momentLBWeight d n p ℓ = momentLBNormConst d n p * momentLBUnnormWeight d n p ℓ := by rfl

lemma momentLBWeight_pos (d n : ℕ) (p : ℝ) (hk0 : 1 ≤ momentGridK0 d n p)
    (ℓ : Fin d → Fin (momentGridK0 d n p)) :
    0 < momentLBWeight d n p ℓ := by
  rw [momentLBWeight_def]
  exact mul_pos (momentLBNormConst_pos d n p hk0) (momentLBUnnormWeight_pos d n p ℓ)

lemma sum_momentLBWeight_eq_one (d n : ℕ) (p : ℝ) (hk0 : 1 ≤ momentGridK0 d n p) :
    ∑ ℓ : Fin d → Fin (momentGridK0 d n p), momentLBWeight d n p ℓ = 1 := by
  simp only [momentLBWeight_def]
  rw [← Finset.mul_sum, momentLBNormConst_def]
  have hsum_ne : (∑ ℓ : Fin d → Fin (momentGridK0 d n p), momentLBUnnormWeight d n p ℓ) ≠ 0 :=
    (lt_of_lt_of_le zero_lt_one (one_le_sum_momentLBUnnormWeight d n p hk0)).ne'
  exact inv_mul_cancel₀ hsum_ne

lemma momentLBWeight_le_one (d n : ℕ) (p : ℝ) (hk0 : 1 ≤ momentGridK0 d n p)
    (ℓ : Fin d → Fin (momentGridK0 d n p)) :
    momentLBWeight d n p ℓ ≤ 1 := by
  calc momentLBWeight d n p ℓ
      ≤ ∑ ℓ' : Fin d → Fin (momentGridK0 d n p), momentLBWeight d n p ℓ' :=
        Finset.single_le_sum (fun ℓ' _ ↦ (momentLBWeight_pos d n p hk0 ℓ').le)
          (Finset.mem_univ ℓ)
    _ = 1 := sum_momentLBWeight_eq_one d n p hk0

/-- Perturbation step size `(2 * n * momentLBWeight d n p ℓ)^{-1/2}` for atom `ℓ`. -/
noncomputable def momentLBDelta (d n : ℕ) (p : ℝ)
    (ℓ : Fin d → Fin (momentGridK0 d n p)) : ℝ :=
  (Real.sqrt (2 * (n : ℝ) * momentLBWeight d n p ℓ))⁻¹

lemma momentLBDelta_def (d n : ℕ) (p : ℝ)
    (ℓ : Fin d → Fin (momentGridK0 d n p)) :
    momentLBDelta d n p ℓ = (Real.sqrt (2 * (n : ℝ) * momentLBWeight d n p ℓ))⁻¹ := by rfl

lemma momentLBDelta_pos {d n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hk0 : 1 ≤ momentGridK0 d n p)
    (ℓ : Fin d → Fin (momentGridK0 d n p)) :
    0 < momentLBDelta d n p ℓ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hw_pos : 0 < momentLBWeight d n p ℓ := momentLBWeight_pos d n p hk0 ℓ
  rw [momentLBDelta_def]
  positivity

lemma momentLBDelta_lt_one {d n : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p)
    (hn : 3 ≤ n) (hk0 : 1 ≤ momentGridK0 d n p)
    (hC : 1 / 2 < momentLBNormConst d n p)
    (ℓ : Fin d → Fin (momentGridK0 d n p)) :
    momentLBDelta d n p ℓ < 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlb := momentLBAtom_lb hd hp hn hk0 hC ℓ
  have hgt1 : 1 < 2 * (n : ℝ) * momentLBWeight d n p ℓ := by
    rw [momentLBWeight_def]
    have hmul : 1 < ((n : ℝ) * 2) * (momentLBNormConst d n p * momentLBUnnormWeight d n p ℓ) := by
      have h1 := mul_lt_mul_of_pos_left hlb (by positivity : (0 : ℝ) < (n : ℝ) * 2)
      rwa [mul_inv_cancel₀ (by positivity)] at h1
    linarith
  have hsqrt_gt1 : 1 < Real.sqrt (2 * (n : ℝ) * momentLBWeight d n p ℓ) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (2 * (n : ℝ) * momentLBWeight d n p ℓ) := Real.sqrt_lt_sqrt zero_le_one hgt1
  rw [momentLBDelta_def]
  exact inv_lt_one_of_one_lt₀ hsqrt_gt1

lemma two_mul_n_mul_weight_mul_delta_sq {d n : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hk0 : 1 ≤ momentGridK0 d n p) (ℓ : Fin d → Fin (momentGridK0 d n p)) :
    2 * (n : ℝ) * momentLBWeight d n p ℓ * momentLBDelta d n p ℓ ^ 2 = 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hw_pos : 0 < momentLBWeight d n p ℓ := momentLBWeight_pos d n p hk0 ℓ
  have hprod_pos : 0 < 2 * (n : ℝ) * momentLBWeight d n p ℓ := by positivity
  rw [momentLBDelta_def, inv_pow, Real.sq_sqrt hprod_pos.le, mul_inv_cancel₀ hprod_pos.ne']

/-- Perturbed lattice point shifted diagonally inward by `momentLBDelta / √d`. -/
noncomputable def momentLBPerturbPt (d n : ℕ) (p : ℝ)
    (ℓ : Fin d → Fin (momentGridK0 d n p)) : EuclideanSpace ℝ (Fin d) :=
  momentLBPt d n p ℓ -
    (momentLBDelta d n p ℓ / Real.sqrt (d : ℝ)) • WithLp.toLp 2 fun _ : Fin d ↦ (1 : ℝ)

lemma momentLBPerturbPt_def (d n : ℕ) (p : ℝ)
    (ℓ : Fin d → Fin (momentGridK0 d n p)) :
    momentLBPerturbPt d n p ℓ = momentLBPt d n p ℓ -
      (momentLBDelta d n p ℓ / Real.sqrt (d : ℝ)) • WithLp.toLp 2 fun _ : Fin d ↦ (1 : ℝ) := by
  rfl

lemma norm_momentLBPerturbPt_sub {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) {p : ℝ}
    (hk0 : 1 ≤ momentGridK0 d n p) (ℓ : Fin d → Fin (momentGridK0 d n p)) :
    ‖momentLBPerturbPt d n p ℓ - momentLBPt d n p ℓ‖ = momentLBDelta d n p ℓ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hδ_pos : 0 < momentLBDelta d n p ℓ := momentLBDelta_pos hn hk0 ℓ
  let ones : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun _ : Fin d ↦ (1 : ℝ)
  have hones_norm : ‖ones‖ = Real.sqrt (d : ℝ) := by
    have hsq : ‖ones‖ ^ 2 = (d : ℝ) := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [ones]
    calc ‖ones‖ = Real.sqrt (‖ones‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ = Real.sqrt (d : ℝ) := by rw [hsq]
  rw [momentLBPerturbPt_def, sub_sub_cancel_left, norm_neg, norm_smul,
    Real.norm_of_nonneg (by positivity), hones_norm,
    div_mul_cancel₀ _ (Real.sqrt_pos.mpr hd_pos).ne']

private lemma norm_momentLBPerturbPt_le {d n : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p)
    (hn : 3 ≤ n) (hk0 : 1 ≤ momentGridK0 d n p)
    (hC : 1 / 2 < momentLBNormConst d n p)
    (ℓ : Fin d → Fin (momentGridK0 d n p)) :
    ‖momentLBPerturbPt d n p ℓ‖ ≤ ‖momentLBPt d n p ℓ‖ := by
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hsqrtd_ge1 : (1 : ℝ) ≤ Real.sqrt (d : ℝ) := Real.one_le_sqrt.mpr hd_ge1
  have hδ_pos : 0 < momentLBDelta d n p ℓ := momentLBDelta_pos (by omega) hk0 ℓ
  have hδ_lt1 : momentLBDelta d n p ℓ < 1 := momentLBDelta_lt_one hd hp hn hk0 hC ℓ
  have hshift_nn : 0 ≤ momentLBDelta d n p ℓ / Real.sqrt (d : ℝ) := by positivity
  have hshift_le1 : momentLBDelta d n p ℓ / Real.sqrt (d : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hsq_le : ‖momentLBPerturbPt d n p ℓ‖ ^ 2 ≤ ‖momentLBPt d n p ℓ‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi_ge1 : 1 ≤ momentLBPt d n p ℓ i := one_le_momentLBPt d n p ℓ i
    have hcoord_eq : momentLBPerturbPt d n p ℓ i =
        momentLBPt d n p ℓ i - momentLBDelta d n p ℓ / Real.sqrt (d : ℝ) := by
      simp [momentLBPerturbPt_def]
    rw [hcoord_eq]
    nlinarith
  calc ‖momentLBPerturbPt d n p ℓ‖
      = Real.sqrt (‖momentLBPerturbPt d n p ℓ‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (‖momentLBPt d n p ℓ‖ ^ 2) := Real.sqrt_le_sqrt hsq_le
    _ = ‖momentLBPt d n p ℓ‖ := Real.sqrt_sq (norm_nonneg _)

/-- Center selected by binary hypercube coordinate `α ℓ` (perturbed if `true`, unperturbed else). -/
noncomputable def momentLBCenter (d n : ℕ) (p : ℝ)
    (α : (Fin d → Fin (momentGridK0 d n p)) → Bool)
    (ℓ : Fin d → Fin (momentGridK0 d n p)) : EuclideanSpace ℝ (Fin d) :=
  if α ℓ then momentLBPerturbPt d n p ℓ else momentLBPt d n p ℓ

lemma momentLBCenter_def (d n : ℕ) (p : ℝ)
    (α : (Fin d → Fin (momentGridK0 d n p)) → Bool)
    (ℓ : Fin d → Fin (momentGridK0 d n p)) :
    momentLBCenter d n p α ℓ =
      if α ℓ then momentLBPerturbPt d n p ℓ else momentLBPt d n p ℓ := by rfl

lemma norm_momentLBCenter_sub_momentLBPt_le {d n : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p)
    (hn : 3 ≤ n) (hk0 : 1 ≤ momentGridK0 d n p)
    (hC : 1 / 2 < momentLBNormConst d n p)
    (α : (Fin d → Fin (momentGridK0 d n p)) → Bool)
    (ℓ : Fin d → Fin (momentGridK0 d n p)) :
    ‖momentLBCenter d n p α ℓ - momentLBPt d n p ℓ‖ ≤ 1 := by
  rw [momentLBCenter_def]
  split_ifs with hα
  · rw [norm_momentLBPerturbPt_sub hd (by omega) hk0 ℓ]
    exact (momentLBDelta_lt_one hd hp hn hk0 hC ℓ).le
  · simp

private lemma norm_momentLBCenter_le {d n : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p)
    (hn : 3 ≤ n) (hk0 : 1 ≤ momentGridK0 d n p)
    (hC : 1 / 2 < momentLBNormConst d n p)
    (α : (Fin d → Fin (momentGridK0 d n p)) → Bool)
    (ℓ : Fin d → Fin (momentGridK0 d n p)) :
    ‖momentLBCenter d n p α ℓ‖ ≤ ‖momentLBPt d n p ℓ‖ := by
  rw [momentLBCenter_def]
  split_ifs with hα
  · exact norm_momentLBPerturbPt_le hd hp hn hk0 hC ℓ
  · exact le_rfl

/-- Discrete mixing probability measure supported at `momentLBCenter`. -/
noncomputable def momentLBMeasure (d n : ℕ) (p : ℝ)
    (α : (Fin d → Fin (momentGridK0 d n p)) → Bool) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  ∑ ℓ : Fin d → Fin (momentGridK0 d n p),
    ENNReal.ofReal (momentLBWeight d n p ℓ) • Measure.dirac (momentLBCenter d n p α ℓ)

lemma momentLBMeasure_def (d n : ℕ) (p : ℝ)
    (α : (Fin d → Fin (momentGridK0 d n p)) → Bool) :
    momentLBMeasure d n p α =
      ∑ ℓ : Fin d → Fin (momentGridK0 d n p),
        ENNReal.ofReal (momentLBWeight d n p ℓ) • Measure.dirac (momentLBCenter d n p α ℓ) := by
  rfl

private lemma finset_sum_measure_apply' {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ ℓ ∈ s, μ ℓ) A = ∑ ℓ ∈ s, μ ℓ A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma integrable_finset_sum_measure' {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) {f : α → ℝ} (h : ∀ ℓ ∈ s, Integrable f (μ ℓ)) :
    Integrable f (∑ ℓ ∈ s, μ ℓ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact integrable_add_measure.mpr ⟨h a (Finset.mem_insert_self a s),
        ih fun ℓ hℓ ↦ h ℓ (Finset.mem_insert_of_mem hℓ)⟩

private lemma integral_finset_sum_measure' {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) {f : α → ℝ} (h : ∀ ℓ ∈ s, Integrable f (μ ℓ)) :
    ∫ x, f x ∂(∑ ℓ ∈ s, μ ℓ) = ∑ ℓ ∈ s, ∫ x, f x ∂(μ ℓ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha,
        integral_add_measure (h a (Finset.mem_insert_self a s))
          (integrable_finset_sum_measure' s μ fun ℓ hℓ ↦ h ℓ (Finset.mem_insert_of_mem hℓ)),
        Finset.sum_insert ha, ih fun ℓ hℓ ↦ h ℓ (Finset.mem_insert_of_mem hℓ)]

lemma momentLBMeasure_isProbabilityMeasure (d n : ℕ) (p : ℝ)
    (hk0 : 1 ≤ momentGridK0 d n p) (α : (Fin d → Fin (momentGridK0 d n p)) → Bool) :
    IsProbabilityMeasure (momentLBMeasure d n p α) := by
  refine isProbabilityMeasure_iff.mpr ?_
  rw [momentLBMeasure_def, finset_sum_measure_apply']
  simp only [smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  have hnn : ∀ ℓ ∈ (Finset.univ : Finset (Fin d → Fin (momentGridK0 d n p))),
      0 ≤ momentLBWeight d n p ℓ := fun ℓ _ ↦ (momentLBWeight_pos d n p hk0 ℓ).le
  rw [← ENNReal.ofReal_sum_of_nonneg hnn, sum_momentLBWeight_eq_one d n p hk0, ENNReal.ofReal_one]

private lemma momentLBMeasure_mem_momentMixingMeasures {d n : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p)
    (hn : 3 ≤ n) (hk0 : 3 ≤ momentGridK0 d n p) (hM : 1 ≤ momentGridM d n p)
    (hloglog : Real.log (Real.log (momentGridK0 d n p : ℝ)) ≤ momentGridM d n p)
    (hMp : (2 : ℝ) ^ d ≤ momentGridM d n p * p)
    (α : (Fin d → Fin (momentGridK0 d n p)) → Bool) :
    momentLBMeasure d n p α ∈
      momentMixingMeasures d p ((6 * max ((d : ℝ) ^ p) (d : ℝ)) ^ (1 / p)) := by
  have hk0_pos : 1 ≤ momentGridK0 d n p := by omega
  have hM_pos : 0 < momentGridM d n p := lt_of_lt_of_le zero_lt_one hM
  have hC : 1 / 2 < momentLBNormConst d n p :=
    half_lt_momentLBNormConst d n hp hk0_pos hM_pos hMp
  have hint : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ ^ p)
      (momentLBMeasure d n p α) := by
    rw [momentLBMeasure_def]
    exact integrable_finset_sum_measure' _ _ fun ℓ _ ↦
      (integrable_dirac eNorm_lt_top).smul_measure (by simp)
  rw [mem_momentMixingMeasures_iff]
  refine ⟨momentLBMeasure_isProbabilityMeasure d n p hk0_pos α, hint, ?_⟩
  have hint_eq : ∫ u : EuclideanSpace ℝ (Fin d), ‖u‖ ^ p ∂(momentLBMeasure d n p α) =
      ∑ ℓ : Fin d → Fin (momentGridK0 d n p),
        momentLBWeight d n p ℓ * ‖momentLBCenter d n p α ℓ‖ ^ p := by
    have hdir : ∀ ℓ ∈ (Finset.univ : Finset (Fin d → Fin (momentGridK0 d n p))),
        Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ ^ p)
          (ENNReal.ofReal (momentLBWeight d n p ℓ) •
            Measure.dirac (momentLBCenter d n p α ℓ)) := fun ℓ _ ↦
      (integrable_dirac eNorm_lt_top).smul_measure (by simp)
    rw [momentLBMeasure_def, integral_finset_sum_measure' _ _ hdir]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [integral_smul_measure, integral_dirac, smul_eq_mul,
      ENNReal.toReal_ofReal (momentLBWeight_pos d n p hk0_pos ℓ).le]
  have hint_le : ∫ u : EuclideanSpace ℝ (Fin d), ‖u‖ ^ p ∂(momentLBMeasure d n p α) ≤
      6 * max ((d : ℝ) ^ p) (d : ℝ) := by
    rw [hint_eq]
    calc ∑ ℓ : Fin d → Fin (momentGridK0 d n p),
            momentLBWeight d n p ℓ * ‖momentLBCenter d n p α ℓ‖ ^ p
        ≤ ∑ ℓ : Fin d → Fin (momentGridK0 d n p),
            momentLBWeight d n p ℓ * ‖momentLBPt d n p ℓ‖ ^ p := by
          refine Finset.sum_le_sum fun ℓ _ ↦ ?_
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (norm_nonneg _)
              (norm_momentLBCenter_le hd hp hn hk0_pos hC α ℓ) hp.le)
            (momentLBWeight_pos d n p hk0_pos ℓ).le
      _ = momentLBNormConst d n p *
            ∑ ℓ : Fin d → Fin (momentGridK0 d n p),
              momentLBUnnormWeight d n p ℓ * ‖momentLBPt d n p ℓ‖ ^ p := by
          simp only [momentLBWeight_def]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ℓ _ ↦ by ring
      _ ≤ 6 * max ((d : ℝ) ^ p) (d : ℝ) :=
          momentLB_sum_rpow_le hd hp hk0 hM hloglog hMp
  exact Real.rpow_le_rpow
    (integral_nonneg fun u ↦ Real.rpow_nonneg (norm_nonneg u) p) hint_le (by positivity)

/-- Gaussian location mixture density induced by the discrete mixing measure `momentLBMeasure`. -/
noncomputable def momentLBPDF (d n : ℕ) (p : ℝ)
    (α : (Fin d → Fin (momentGridK0 d n p)) → Bool)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  gaussianLocationMixturePDF d (momentLBMeasure d n p α) x

lemma momentLBPDF_def (d n : ℕ) (p : ℝ)
    (α : (Fin d → Fin (momentGridK0 d n p)) → Bool)
    (x : EuclideanSpace ℝ (Fin d)) :
    momentLBPDF d n p α x = gaussianLocationMixturePDF d (momentLBMeasure d n p α) x := by rfl

lemma momentLBPDF_eq_sum (d n : ℕ) (p : ℝ)
    (hk0 : 1 ≤ momentGridK0 d n p)
    (α : (Fin d → Fin (momentGridK0 d n p)) → Bool)
    (x : EuclideanSpace ℝ (Fin d)) :
    momentLBPDF d n p α x =
      ∑ ℓ : Fin d → Fin (momentGridK0 d n p),
        momentLBWeight d n p ℓ * mvNormalDensity d (x - momentLBCenter d n p α ℓ) := by
  have hint : ∀ ℓ ∈ (Finset.univ : Finset (Fin d → Fin (momentGridK0 d n p))),
      Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ mvNormalDensity d (x - u))
        (ENNReal.ofReal (momentLBWeight d n p ℓ) •
          Measure.dirac (momentLBCenter d n p α ℓ)) := fun ℓ _ ↦
    (integrable_dirac eNorm_lt_top).smul_measure (by simp)
  rw [momentLBPDF_def, momentLBMeasure_def, gaussianLocationMixturePDF_def,
    integral_finset_sum_measure' _ _ hint]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [integral_smul_measure, integral_dirac, smul_eq_mul,
    ENNReal.toReal_ofReal (momentLBWeight_pos d n p hk0 ℓ).le]

lemma momentLBPDF_mem_gaussianLocationMixturesOf {d n : ℕ} (hd : 1 ≤ d) {p K : ℝ}
    (hp : 0 < p) (hn : 3 ≤ n) (hk0 : 3 ≤ momentGridK0 d n p) (hM : 1 ≤ momentGridM d n p)
    (hloglog : Real.log (Real.log (momentGridK0 d n p : ℝ)) ≤ momentGridM d n p)
    (hMp : (2 : ℝ) ^ d ≤ momentGridM d n p * p)
    (hK : (6 * max ((d : ℝ) ^ p) (d : ℝ)) ^ (1 / p) ≤ K)
    (α : (Fin d → Fin (momentGridK0 d n p)) → Bool) :
    momentLBPDF d n p α ∈ gaussianLocationMixturesOf d (momentMixingMeasures d p K) := by
  have hk0_pos : 1 ≤ momentGridK0 d n p := by omega
  rw [mem_gaussianLocationMixturesOf_iff]
  refine ⟨momentLBMeasure d n p α, ?_, momentLBMeasure_isProbabilityMeasure d n p hk0_pos α, rfl⟩
  exact momentMixingMeasures_mono_right d p hK
    (momentLBMeasure_mem_momentMixingMeasures hd hp hn hk0 hM hloglog hMp α)

end PerturbedMomentMixtures

end Papers.arxiv_2012_00444
