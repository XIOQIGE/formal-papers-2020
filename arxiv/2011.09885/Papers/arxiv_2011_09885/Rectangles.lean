/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Barron, "An L^4 Maximal Estimate for
   Quadratic Weyl Sums", arXiv:2011.09885v4, https://arxiv.org/abs/2011.09885, DOI:
   https://doi.org/10.1093/imrn/rnab182. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicAnalysis.PeriodicSchrodinger.BourgainDispersive
public import Papers.arxiv_2011_09885.Defs

import PaperLib.Analysis.HarmonicAnalysis.PeriodicSchrodinger.MoyuaVega
import PaperLib.NumberTheory.ExponentialSum.KusminLandau
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Totient
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# Diophantine Decomposition and Small-$q$ Rectangle Estimates

This module formalizes Sections 2.1 and 2.2 of Alex Barron,
*An $L^4$ maximal estimate for quadratic Weyl sums* (`arXiv:2011.09885v4`):

1. **Dispersive rational-approximation refinement (Lemma 2.2, Lemma 2.3)**:
   `Papers.arxiv_2011_09885.tApprox_of_norm_quadWeylSum_ge`,
   `Papers.arxiv_2011_09885.tApprox_log_of_norm_quadWeylSum_ge`,
   `Papers.arxiv_2011_09885.tApprox_dyadic_of_norm_quadWeylSum_ge`, and
   `Papers.arxiv_2011_09885.tApprox_log_dyadic_of_norm_quadWeylSum_ge`.
2. **Dirichlet approximation on `[0, 1]` and Farey uniqueness (`X = ⨆_q X_q`)**:
   `Papers.arxiv_2011_09885.exists_coprime_rat_approx_Icc` and
   `Papers.arxiv_2011_09885.unique_farey_approx_of_tRange`.
3. **Small-$q$ contribution (Section 2.2, displays (2.7)–(2.9))**:
   `Papers.arxiv_2011_09885.sum_totient_le_sq`,
   `Papers.arxiv_2011_09885.card_coprime_pairs_Icc_le`,
   `Papers.arxiv_2011_09885.smallq_rectangles_L4_le_of_params`, and
   `Papers.arxiv_2011_09885.smallq_rectangles_L4_le`.

## Main declarations

* `Papers.arxiv_2011_09885.tApprox_of_norm_quadWeylSum_ge`,
  `Papers.arxiv_2011_09885.tApprox_log_of_norm_quadWeylSum_ge`,
  `Papers.arxiv_2011_09885.tApprox_dyadic_of_norm_quadWeylSum_ge`,
  `Papers.arxiv_2011_09885.tApprox_log_dyadic_of_norm_quadWeylSum_ge`.
* `Papers.arxiv_2011_09885.exists_coprime_rat_approx_Icc`,
  `Papers.arxiv_2011_09885.unique_farey_approx_of_tRange`.
* `Papers.arxiv_2011_09885.sum_totient_le_sq`,
  `Papers.arxiv_2011_09885.card_coprime_pairs_Icc_le`,
  `Papers.arxiv_2011_09885.smallq_rectangles_L4_le_of_params`,
  `Papers.arxiv_2011_09885.smallq_rectangles_L4_le`.

## Source correspondence

`main.tex`:
* Lemma 2.2: `GaussSum.norm_quadWeylSum_le_bourgain`,
  `GaussSum.norm_quadWeylSum_le_bourgain_log`.
* Lemma 2.3 and displays (2.5)–(2.6):
  `tApprox_of_norm_quadWeylSum_ge`, `tApprox_log_of_norm_quadWeylSum_ge`,
  `tApprox_dyadic_of_norm_quadWeylSum_ge`, `tApprox_log_dyadic_of_norm_quadWeylSum_ge`.
* Disjoint decomposition $X = \bigsqcup_q X_q$ (Section 2.1, line 173):
  `exists_coprime_rat_approx_Icc`, `unique_farey_approx_of_tRange`.
* Section 2.2 and displays (2.7)–(2.9):
  `sum_totient_le_sq`, `card_coprime_pairs_Icc_le`, `smallq_rectangles_L4_le_of_params`,
  `smallq_rectangles_L4_le`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set GaussSum
open scoped ENNReal Real

namespace Papers.arxiv_2011_09885

/-! ### Part 1: Bourgain Dispersive Refinement (`lem:Bourgain` & `lem:tApprox`) -/

private lemma tApprox_of_dispersive_bound {N q : ℕ} (hN : 1 ≤ N) (hq : 1 ≤ q)
    {M c₀ α d : ℝ} (hc₀ : 0 < c₀) (hd : 0 ≤ d)
    (hdisp : c₀ * (N : ℝ) ^ α ≤
      M * (N : ℝ) / (Real.sqrt (q : ℝ) * (1 + (N : ℝ) * Real.sqrt d))) :
    (q : ℝ) ≤ (M / c₀) ^ 2 * (N : ℝ) ^ (2 - 2 * α) ∧
      d ≤ (M / c₀) ^ 2 * (N : ℝ) ^ (2 - 2 * α) / ((q : ℝ) * (N : ℝ) ^ 2) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hsqrtq_pos : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hq_pos
  have hfac_pos : 0 < 1 + (N : ℝ) * Real.sqrt d := by positivity
  have hden_pos : 0 < Real.sqrt (q : ℝ) * (1 + (N : ℝ) * Real.sqrt d) := by positivity
  have hmul : c₀ * (N : ℝ) ^ α * (Real.sqrt (q : ℝ) * (1 + (N : ℝ) * Real.sqrt d)) ≤
      M * (N : ℝ) := (le_div_iff₀ hden_pos).mp hdisp
  have hdiv : Real.sqrt (q : ℝ) * (1 + (N : ℝ) * Real.sqrt d) ≤
      (M / c₀) * (N : ℝ) ^ (1 - α) := by
    have h1 : Real.sqrt (q : ℝ) * (1 + (N : ℝ) * Real.sqrt d) ≤
        M * (N : ℝ) / (c₀ * (N : ℝ) ^ α) := by
      rw [le_div_iff₀ (mul_pos hc₀ (Real.rpow_pos_of_pos hN_pos α))]
      linarith
    refine h1.trans_eq ?_
    have hrpow : (N : ℝ) / (N : ℝ) ^ α = (N : ℝ) ^ (1 - α) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (N : ℝ)]
      exact (Real.rpow_sub hN_pos 1 α).symm
    calc
      M * (N : ℝ) / (c₀ * (N : ℝ) ^ α) = (M / c₀) * ((N : ℝ) / (N : ℝ) ^ α) := by ring
      _ = (M / c₀) * (N : ℝ) ^ (1 - α) := by rw [hrpow]
  have hsq : (q : ℝ) * (1 + (N : ℝ) * Real.sqrt d) ^ 2 ≤
      (M / c₀) ^ 2 * (N : ℝ) ^ (2 - 2 * α) := by
    have hpow2 := pow_le_pow_left₀ hden_pos.le hdiv 2
    rw [mul_pow, Real.sq_sqrt hq_pos.le, mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (1 - α)) 2,
      ← Real.rpow_mul hN_pos.le] at hpow2
    push_cast at hpow2
    rwa [show (1 - α) * 2 = 2 - 2 * α by ring] at hpow2
  have h1sq : (1 : ℝ) ≤ (1 + (N : ℝ) * Real.sqrt d) ^ 2 := by
    have hnn : 0 ≤ (N : ℝ) * Real.sqrt d := mul_nonneg hN_pos.le (Real.sqrt_nonneg d)
    nlinarith
  have hq_le : (q : ℝ) ≤ (M / c₀) ^ 2 * (N : ℝ) ^ (2 - 2 * α) := by
    calc
      (q : ℝ) = (q : ℝ) * 1 := (mul_one _).symm
      _ ≤ (q : ℝ) * (1 + (N : ℝ) * Real.sqrt d) ^ 2 := mul_le_mul_of_nonneg_left h1sq hq_pos.le
      _ ≤ (M / c₀) ^ 2 * (N : ℝ) ^ (2 - 2 * α) := hsq
  have hnsq_le : (N : ℝ) ^ 2 * d ≤ (1 + (N : ℝ) * Real.sqrt d) ^ 2 := by
    have hroot : (N : ℝ) * Real.sqrt d ≤ 1 + (N : ℝ) * Real.sqrt d := by linarith
    have hpow := pow_le_pow_left₀ (by positivity) hroot 2
    rwa [mul_pow, Real.sq_sqrt hd] at hpow
  have hd_le : d ≤ (M / c₀) ^ 2 * (N : ℝ) ^ (2 - 2 * α) / ((q : ℝ) * (N : ℝ) ^ 2) := by
    rw [le_div_iff₀ (mul_pos hq_pos (pow_pos hN_pos 2))]
    calc
      d * ((q : ℝ) * (N : ℝ) ^ 2) = (q : ℝ) * ((N : ℝ) ^ 2 * d) := by ring
      _ ≤ (q : ℝ) * (1 + (N : ℝ) * Real.sqrt d) ^ 2 :=
          mul_le_mul_of_nonneg_left hnsq_le hq_pos.le
      _ ≤ (M / c₀) ^ 2 * (N : ℝ) ^ (2 - 2 * α) := hsq
  exact ⟨hq_le, hd_le⟩

/-- **Refined denominator and time-approximation bounds from Bourgain's estimate** (`lem:tApprox`,
all `N ≥ 1` with `1 + log N`): given `1 ≤ q ≤ N`, coprime `a / q` with `|t_* - a / q| ≤ 1 / (q N)`,
and `c₀ N^α ≤ ‖W_N(x_*, t_*)‖` (`0 < c₀`), both
`q ≤ (C_B / c₀)^2 (1 + log N)^2 N^{2 - 2α}` (`eq:qBoundGeneral`) and
`|t_* - a / q| ≤ (C_B / c₀)^2 (1 + log N)^2 N^{2 - 2α} / (q N^2)` (`eq:tRangeGeneral`) hold. -/
theorem tApprox_of_norm_quadWeylSum_ge {N q : ℕ} (hN : 1 ≤ N) (hq : 1 ≤ q) (hqN : q ≤ N)
    {a : ℤ} (ha : Nat.Coprime a.natAbs q) {x_star t_star c₀ α : ℝ} (hc₀ : 0 < c₀)
    (ht : |t_star - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (N : ℝ)))
    (hge : c₀ * (N : ℝ) ^ α ≤ ‖quadWeylSum N x_star t_star‖) :
    (q : ℝ) ≤ (bourgainDispersiveConst / c₀) ^ 2 * (1 + Real.log (N : ℝ)) ^ 2 *
        (N : ℝ) ^ (2 - 2 * α) ∧
      |t_star - (a : ℝ) / (q : ℝ)| ≤
        (bourgainDispersiveConst / c₀) ^ 2 * (1 + Real.log (N : ℝ)) ^ 2 *
          (N : ℝ) ^ (2 - 2 * α) / ((q : ℝ) * (N : ℝ) ^ 2) := by
  have hdisp : c₀ * (N : ℝ) ^ α ≤
      (bourgainDispersiveConst * (1 + Real.log (N : ℝ))) * (N : ℝ) /
        (Real.sqrt (q : ℝ) * (1 + (N : ℝ) * Real.sqrt |t_star - (a : ℝ) / (q : ℝ)|)) := by
    refine hge.trans ((norm_quadWeylSum_le_bourgain hN hq hqN ha x_star ht).trans_eq ?_)
    ring
  obtain ⟨hq_le, hd_le⟩ := tApprox_of_dispersive_bound hN hq hc₀ (abs_nonneg _) hdisp
  have hsq_eq : (bourgainDispersiveConst * (1 + Real.log (N : ℝ)) / c₀) ^ 2 =
      (bourgainDispersiveConst / c₀) ^ 2 * (1 + Real.log (N : ℝ)) ^ 2 := by ring
  rw [hsq_eq] at hq_le hd_le
  refine ⟨hq_le, hd_le.trans_eq ?_⟩
  ring

/-- **Pure-logarithmic `lem:tApprox` for `N ≥ 2`**
(using `GaussSum.norm_quadWeylSum_le_bourgain_log`):
under the same rational-approximation and lower-bound hypotheses for `N ≥ 2`, yields
`q ≤ (C_B' / c₀)^2 (log N)^2 N^{2 - 2α}` and
`|t_* - a / q| ≤ (C_B' / c₀)^2 (log N)^2 N^{2 - 2α} / (q N^2)` with
`C_B' = bourgainDispersiveConst * (1 + 1 / Real.log 2)`. -/
theorem tApprox_log_of_norm_quadWeylSum_ge {N q : ℕ} (hN : 2 ≤ N) (hq : 1 ≤ q) (hqN : q ≤ N)
    {a : ℤ} (ha : Nat.Coprime a.natAbs q) {x_star t_star c₀ α : ℝ} (hc₀ : 0 < c₀)
    (ht : |t_star - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (N : ℝ)))
    (hge : c₀ * (N : ℝ) ^ α ≤ ‖quadWeylSum N x_star t_star‖) :
    let C_B' : ℝ := bourgainDispersiveConst * (1 + 1 / Real.log 2)
    (q : ℝ) ≤ (C_B' / c₀) ^ 2 * (Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (2 - 2 * α) ∧
      |t_star - (a : ℝ) / (q : ℝ)| ≤
        (C_B' / c₀) ^ 2 * (Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (2 - 2 * α) /
          ((q : ℝ) * (N : ℝ) ^ 2) := by
  intro C_B'
  have hdisp : c₀ * (N : ℝ) ^ α ≤
      (C_B' * Real.log (N : ℝ)) * (N : ℝ) /
        (Real.sqrt (q : ℝ) * (1 + (N : ℝ) * Real.sqrt |t_star - (a : ℝ) / (q : ℝ)|)) := by
    refine hge.trans ((norm_quadWeylSum_le_bourgain_log hN hq hqN ha x_star ht).trans_eq ?_)
    dsimp [C_B']
    ring
  obtain ⟨hq_le, hd_le⟩ :=
    tApprox_of_dispersive_bound (by omega : 1 ≤ N) hq hc₀ (abs_nonneg _) hdisp
  have hsq_eq : (C_B' * Real.log (N : ℝ) / c₀) ^ 2 = (C_B' / c₀) ^ 2 * (Real.log (N : ℝ)) ^ 2 := by
    ring
  rw [hsq_eq] at hq_le hd_le
  refine ⟨hq_le, hd_le.trans_eq ?_⟩
  ring

/-- **Dyadic-parameter `lem:tApprox` (`1 + log N` form, all `N ≥ 1`)**: if
`A₁ * N^{2 - 2α} ≤ (2 : ℝ) ^ m` with `0 < A₁`, then `q` and `|t_* - a / q|` satisfy the literal
dyadic bounds with `(bourgainDispersiveConst / c₀)^2 / A₁` in place of the implicit constant `c`. -/
theorem tApprox_dyadic_of_norm_quadWeylSum_ge {N q m : ℕ} (hN : 1 ≤ N) (hq : 1 ≤ q) (hqN : q ≤ N)
    {a : ℤ} (ha : Nat.Coprime a.natAbs q) {x_star t_star c₀ α A₁ : ℝ} (hc₀ : 0 < c₀)
    (hA₁ : 0 < A₁) (hm : A₁ * (N : ℝ) ^ (2 - 2 * α) ≤ (2 : ℝ) ^ m)
    (ht : |t_star - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (N : ℝ)))
    (hge : c₀ * (N : ℝ) ^ α ≤ ‖quadWeylSum N x_star t_star‖) :
    let c : ℝ := (bourgainDispersiveConst / c₀) ^ 2 / A₁
    (q : ℝ) ≤ c * (1 + Real.log (N : ℝ)) ^ 2 * (2 : ℝ) ^ m ∧
      |t_star - (a : ℝ) / (q : ℝ)| ≤
        c * (1 + Real.log (N : ℝ)) ^ 2 * ((2 : ℝ) ^ m / ((q : ℝ) * (N : ℝ) ^ 2)) := by
  intro c
  obtain ⟨hq_le, hd_le⟩ := tApprox_of_norm_quadWeylSum_ge hN hq hqN ha hc₀ ht hge
  have hNrpow : (N : ℝ) ^ (2 - 2 * α) ≤ (2 : ℝ) ^ m / A₁ := (le_div_iff₀ hA₁).mpr (by linarith)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hc_eq : (bourgainDispersiveConst / c₀) ^ 2 * (1 + Real.log (N : ℝ)) ^ 2 *
      ((2 : ℝ) ^ m / A₁) = c * (1 + Real.log (N : ℝ)) ^ 2 * (2 : ℝ) ^ m := by
    dsimp [c]
    ring
  refine ⟨hq_le.trans ?_, hd_le.trans ?_⟩
  · calc
      (bourgainDispersiveConst / c₀) ^ 2 * (1 + Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (2 - 2 * α)
          ≤ (bourgainDispersiveConst / c₀) ^ 2 * (1 + Real.log (N : ℝ)) ^ 2 *
              ((2 : ℝ) ^ m / A₁) :=
            mul_le_mul_of_nonneg_left hNrpow (by positivity)
      _ = c * (1 + Real.log (N : ℝ)) ^ 2 * (2 : ℝ) ^ m := hc_eq
  · refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hNrpow (by positivity))
      (by positivity)).trans_eq ?_
    rw [hc_eq]; ring

/-- **Dyadic-parameter `lem:tApprox` (pure `log N` form, `N ≥ 2`)**: matches the literal statement
of `lem:tApprox` in `main.tex` when `A₁ * N^{2 - 2α} ≤ (2 : ℝ) ^ m`. -/
theorem tApprox_log_dyadic_of_norm_quadWeylSum_ge {N q m : ℕ} (hN : 2 ≤ N) (hq : 1 ≤ q)
    (hqN : q ≤ N) {a : ℤ} (ha : Nat.Coprime a.natAbs q) {x_star t_star c₀ α A₁ : ℝ}
    (hc₀ : 0 < c₀) (hA₁ : 0 < A₁) (hm : A₁ * (N : ℝ) ^ (2 - 2 * α) ≤ (2 : ℝ) ^ m)
    (ht : |t_star - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (N : ℝ)))
    (hge : c₀ * (N : ℝ) ^ α ≤ ‖quadWeylSum N x_star t_star‖) :
    let c : ℝ := (bourgainDispersiveConst * (1 + 1 / Real.log 2) / c₀) ^ 2 / A₁
    (q : ℝ) ≤ c * (Real.log (N : ℝ)) ^ 2 * (2 : ℝ) ^ m ∧
      |t_star - (a : ℝ) / (q : ℝ)| ≤
        c * (Real.log (N : ℝ)) ^ 2 * ((2 : ℝ) ^ m / ((q : ℝ) * (N : ℝ) ^ 2)) := by
  intro c
  obtain ⟨hq_le, hd_le⟩ := tApprox_log_of_norm_quadWeylSum_ge hN hq hqN ha hc₀ ht hge
  have hNrpow : (N : ℝ) ^ (2 - 2 * α) ≤ (2 : ℝ) ^ m / A₁ := (le_div_iff₀ hA₁).mpr (by linarith)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hc_eq :
      (bourgainDispersiveConst * (1 + 1 / Real.log 2) / c₀) ^ 2 * (Real.log (N : ℝ)) ^ 2 *
          ((2 : ℝ) ^ m / A₁) =
        c * (Real.log (N : ℝ)) ^ 2 * (2 : ℝ) ^ m := by
    dsimp [c]
    ring
  refine ⟨hq_le.trans ?_, hd_le.trans ?_⟩
  · calc
      (bourgainDispersiveConst * (1 + 1 / Real.log 2) / c₀) ^ 2 * (Real.log (N : ℝ)) ^ 2 *
          (N : ℝ) ^ (2 - 2 * α)
          ≤ (bourgainDispersiveConst * (1 + 1 / Real.log 2) / c₀) ^ 2 * (Real.log (N : ℝ)) ^ 2 *
              ((2 : ℝ) ^ m / A₁) :=
            mul_le_mul_of_nonneg_left hNrpow (by positivity)
      _ = c * (Real.log (N : ℝ)) ^ 2 * (2 : ℝ) ^ m := hc_eq
  · refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hNrpow (by positivity))
      (by positivity)).trans_eq ?_
    rw [hc_eq]; ring

/-! ### Part 2: Dirichlet Approximation on `[0, 1]` and Farey Uniqueness -/

/-- **Dirichlet rational approximation on `[0, 1]`**: for every `N ≥ 1` and `t ∈ [0, 1]`, there
exist `a : ℤ` and `q : ℕ` with `1 ≤ q ≤ N`, `0 ≤ a ≤ q`, `Nat.Coprime a.natAbs q`, and
`|t - a / q| ≤ 1 / (q * N)`. -/
theorem exists_coprime_rat_approx_Icc {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (a : ℤ) (q : ℕ), 1 ≤ q ∧ q ≤ N ∧ 0 ≤ a ∧ a ≤ (q : ℤ) ∧ Nat.Coprime a.natAbs q ∧
      |t - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (N : ℝ)) := by
  obtain ⟨r, hr_approx, hr_den⟩ := Real.exists_rat_abs_sub_le_and_den_le t hN
  refine ⟨r.num, r.den, r.pos, hr_den, ?_, ?_, r.reduced, ?_⟩
  · have hq_pos : (0 : ℝ) < (r.den : ℝ) := Nat.cast_pos.mpr r.pos
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hr_pos : (0 : ℝ) < (r : ℝ) + 1 / (r.den : ℝ) := by
      have h1 : t - (r : ℝ) ≤ 1 / (((N : ℝ) + 1) * (r.den : ℝ)) :=
        (abs_sub_le_iff.mp hr_approx).1
      have h2 : 1 / (((N : ℝ) + 1) * (r.den : ℝ)) < 1 / (r.den : ℝ) := by
        rw [one_div_lt_one_div (by positivity) hq_pos]
        nlinarith [hq_pos, hN1]
      linarith [ht.1]
    have hnum_gt : -(1 : ℝ) < (r.num : ℝ) := by
      have hmul := mul_lt_mul_of_pos_right hr_pos hq_pos
      have hcast : (r : ℝ) * (r.den : ℝ) = (r.num : ℝ) := by
        exact_mod_cast Rat.mul_den_eq_num (q := r)
      rw [zero_mul, add_mul, hcast, one_div_mul_cancel hq_pos.ne'] at hmul
      linarith
    exact Int.le_of_sub_one_lt (by exact_mod_cast hnum_gt)
  · have hq_pos : (0 : ℝ) < (r.den : ℝ) := Nat.cast_pos.mpr r.pos
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hr_le : (r : ℝ) < 1 + 1 / (r.den : ℝ) := by
      have h1 : (r : ℝ) - t ≤ 1 / (((N : ℝ) + 1) * (r.den : ℝ)) :=
        (abs_sub_le_iff.mp hr_approx).2
      have h2 : 1 / (((N : ℝ) + 1) * (r.den : ℝ)) < 1 / (r.den : ℝ) := by
        rw [one_div_lt_one_div (by positivity) hq_pos]
        nlinarith [hq_pos, hN1]
      linarith [ht.2]
    have hnum_lt : (r.num : ℝ) < (r.den : ℝ) + 1 := by
      have hmul := mul_lt_mul_of_pos_right hr_le hq_pos
      have hcast : (r : ℝ) * (r.den : ℝ) = (r.num : ℝ) := by
        exact_mod_cast Rat.mul_den_eq_num (q := r)
      rw [hcast, add_mul, one_mul, one_div_mul_cancel hq_pos.ne'] at hmul
      exact hmul
    have hltZ : r.num < (r.den : ℤ) + 1 := by exact_mod_cast hnum_lt
    omega
  · have hcast : ((r.num : ℝ) / (r.den : ℝ)) = (r : ℝ) := by
      exact_mod_cast Rat.num_div_den r
    rw [hcast]
    refine hr_approx.trans ?_
    have hq_pos : (0 : ℝ) < (r.den : ℝ) := Nat.cast_pos.mpr r.pos
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    rw [one_div_le_one_div (by positivity) (mul_pos hq_pos hN_pos)]
    nlinarith

/-- **Farey rational uniqueness for the partition `X = ⨆_q X_q`**: if `3 / 4 ≤ α`, `C > 0`, and
`4 * C^2 * (1 + log N)^4 < N`, then any two coprime pairs `(a₁, q₁)` and `(a₂, q₂)` approximating
the same `t` within `C * (1 + log N)^2 * N^(-2α) / qᵢ` with
`1 ≤ qᵢ ≤ C * (1 + log N)^2 * N^(2 - 2α)` must satisfy `q₁ = q₂ ∧ a₁ = a₂`. -/
theorem unique_farey_approx_of_tRange {N : ℕ} {α C t : ℝ} (hα : 3 / 4 ≤ α) (hC : 0 < C)
    (hN_large : 4 * C ^ 2 * (1 + Real.log (N : ℝ)) ^ 4 < (N : ℝ))
    {a₁ a₂ : ℤ} {q₁ q₂ : ℕ} (hq₁_lo : 1 ≤ q₁) (hq₂_lo : 1 ≤ q₂)
    (hc₁ : Nat.Coprime a₁.natAbs q₁) (hc₂ : Nat.Coprime a₂.natAbs q₂)
    (hq₁_hi : (q₁ : ℝ) ≤ C * (1 + Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (2 - 2 * α))
    (hq₂_hi : (q₂ : ℝ) ≤ C * (1 + Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (2 - 2 * α))
    (ht₁ : |t - (a₁ : ℝ) / (q₁ : ℝ)| ≤
      C * (1 + Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (-2 * α) / (q₁ : ℝ))
    (ht₂ : |t - (a₂ : ℝ) / (q₂ : ℝ)| ≤
      C * (1 + Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (-2 * α) / (q₂ : ℝ)) :
    q₁ = q₂ ∧ a₁ = a₂ := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have hlog_sq : 0 ≤ (1 + Real.log (N : ℝ)) ^ 4 :=
      pow_nonneg (by nlinarith [Real.log_natCast_nonneg N]) 4
    have h0 : 0 ≤ 4 * C ^ 2 * (1 + Real.log (N : ℝ)) ^ 4 := by positivity
    linarith
  have hN1 : 1 ≤ N := Nat.cast_pos.mp hN_pos
  have hq₁_pos : (0 : ℝ) < (q₁ : ℝ) := Nat.cast_pos.mpr hq₁_lo
  have hq₂_pos : (0 : ℝ) < (q₂ : ℝ) := Nat.cast_pos.mpr hq₂_lo
  have hfrac_eq : (a₁ : ℝ) / (q₁ : ℝ) = (a₂ : ℝ) / (q₂ : ℝ) := by
    by_contra hne
    have hnum_ne : a₁ * (q₂ : ℤ) - a₂ * (q₁ : ℤ) ≠ 0 := by
      intro h0
      apply hne
      rw [div_eq_div_iff hq₁_pos.ne' hq₂_pos.ne']
      exact_mod_cast sub_eq_zero.mp h0
    have hsep : 1 / ((q₁ : ℝ) * (q₂ : ℝ)) ≤ |(a₁ : ℝ) / (q₁ : ℝ) - (a₂ : ℝ) / (q₂ : ℝ)| := by
      have hid : (a₁ : ℝ) / (q₁ : ℝ) - (a₂ : ℝ) / (q₂ : ℝ) =
          ((a₁ * (q₂ : ℤ) - a₂ * (q₁ : ℤ) : ℤ) : ℝ) / ((q₁ : ℝ) * (q₂ : ℝ)) := by
        push_cast
        field_simp [hq₁_pos.ne', hq₂_pos.ne']
      rw [hid, abs_div, abs_of_pos (mul_pos hq₁_pos hq₂_pos)]
      refine div_le_div_of_nonneg_right ?_ (mul_pos hq₁_pos hq₂_pos).le
      exact_mod_cast Int.one_le_abs hnum_ne
    have htri : |(a₁ : ℝ) / (q₁ : ℝ) - (a₂ : ℝ) / (q₂ : ℝ)| ≤
        C * (1 + Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (-2 * α) * (1 / (q₁ : ℝ) + 1 / (q₂ : ℝ)) := by
      have hsub : (a₁ : ℝ) / (q₁ : ℝ) - (a₂ : ℝ) / (q₂ : ℝ) =
          ((a₁ : ℝ) / (q₁ : ℝ) - t) + (t - (a₂ : ℝ) / (q₂ : ℝ)) := by ring
      calc
        |(a₁ : ℝ) / (q₁ : ℝ) - (a₂ : ℝ) / (q₂ : ℝ)|
            ≤ |(a₁ : ℝ) / (q₁ : ℝ) - t| + |t - (a₂ : ℝ) / (q₂ : ℝ)| := hsub ▸ abs_add_le _ _
        _ = |t - (a₁ : ℝ) / (q₁ : ℝ)| + |t - (a₂ : ℝ) / (q₂ : ℝ)| := by rw [abs_sub_comm]
        _ ≤ C * (1 + Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (-2 * α) / (q₁ : ℝ) +
              C * (1 + Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (-2 * α) / (q₂ : ℝ) :=
            add_le_add ht₁ ht₂
        _ = C * (1 + Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (-2 * α) *
              (1 / (q₁ : ℝ) + 1 / (q₂ : ℝ)) := by ring
    have h1_le : (1 : ℝ) ≤
        C * (1 + Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (-2 * α) * ((q₁ : ℝ) + (q₂ : ℝ)) := by
      have hcomb := hsep.trans htri
      have hmul := mul_le_mul_of_nonneg_left hcomb (mul_pos hq₁_pos hq₂_pos).le
      rw [mul_one_div_cancel (mul_pos hq₁_pos hq₂_pos).ne'] at hmul
      refine hmul.trans_eq ?_
      field_simp [hq₁_pos.ne', hq₂_pos.ne']; ring
    have hsum_q : (q₁ : ℝ) + (q₂ : ℝ) ≤
        2 * C * (1 + Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (2 - 2 * α) := by linarith
    have hpow_le : (N : ℝ) ^ (2 - 4 * α) ≤ (N : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by linarith)
    have hlog_nn : 0 ≤ 1 + Real.log (N : ℝ) := by linarith [Real.log_natCast_nonneg N]
    have hrhs : C * (1 + Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (-2 * α) * ((q₁ : ℝ) + (q₂ : ℝ)) ≤
        2 * C ^ 2 * (1 + Real.log (N : ℝ)) ^ 4 * (N : ℝ) ^ (-1 : ℝ) := by
      calc
        C * (1 + Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (-2 * α) * ((q₁ : ℝ) + (q₂ : ℝ))
            ≤ C * (1 + Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (-2 * α) *
                (2 * C * (1 + Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (2 - 2 * α)) :=
              mul_le_mul_of_nonneg_left hsum_q (by positivity)
        _ = 2 * C ^ 2 * (1 + Real.log (N : ℝ)) ^ 4 *
              ((N : ℝ) ^ (-2 * α) * (N : ℝ) ^ (2 - 2 * α)) := by ring
        _ = 2 * C ^ 2 * (1 + Real.log (N : ℝ)) ^ 4 * (N : ℝ) ^ (2 - 4 * α) := by
            rw [← Real.rpow_add hN_pos, show -2 * α + (2 - 2 * α) = 2 - 4 * α by ring]
        _ ≤ 2 * C ^ 2 * (1 + Real.log (N : ℝ)) ^ 4 * (N : ℝ) ^ (-1 : ℝ) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
    have hN_le : (N : ℝ) ≤ 2 * C ^ 2 * (1 + Real.log (N : ℝ)) ^ 4 := by
      have hmul := mul_le_mul_of_nonneg_right (h1_le.trans hrhs) hN_pos.le
      rw [one_mul, mul_assoc, Real.rpow_neg_one, inv_mul_cancel₀ hN_pos.ne', mul_one] at hmul
      exact hmul
    have h2pos : 0 ≤ C ^ 2 * (1 + Real.log (N : ℝ)) ^ 4 := by positivity
    linarith
  have hcross : a₁ * (q₂ : ℤ) = a₂ * (q₁ : ℤ) := by
    exact_mod_cast (div_eq_div_iff hq₁_pos.ne' hq₂_pos.ne').mp hfrac_eq
  have hq₁_dvd : q₁ ∣ q₂ := by
    refine hc₁.symm.dvd_of_dvd_mul_left ?_
    refine Int.natCast_dvd_natCast.mp ?_
    have h1 : ((q₁ : ℤ)) ∣ ((a₁.natAbs * q₂ : ℕ) : ℤ) := by
      rw [Nat.cast_mul]
      rcases Int.natAbs_eq a₁ with ha1 | ha1
      · rw [← ha1, hcross]
        exact ⟨a₂, by ring⟩
      · have hneg : (a₁.natAbs : ℤ) = -a₁ := by omega
        rw [hneg, neg_mul, hcross]
        exact ⟨-a₂, by ring⟩
    simpa [Nat.cast_mul] using h1
  have hq₂_dvd : q₂ ∣ q₁ := by
    refine hc₂.symm.dvd_of_dvd_mul_left ?_
    refine Int.natCast_dvd_natCast.mp ?_
    have h2 : ((q₂ : ℤ)) ∣ ((a₂.natAbs * q₁ : ℕ) : ℤ) := by
      rw [Nat.cast_mul]
      rcases Int.natAbs_eq a₂ with ha2 | ha2
      · rw [← ha2, ← hcross]
        exact ⟨a₁, by ring⟩
      · have hneg : (a₂.natAbs : ℤ) = -a₂ := by omega
        rw [hneg, neg_mul, ← hcross]
        exact ⟨-a₁, by ring⟩
    simpa [Nat.cast_mul] using h2
  have hq_eq : q₁ = q₂ := Nat.dvd_antisymm hq₁_dvd hq₂_dvd
  refine ⟨hq_eq, ?_⟩
  subst hq_eq
  exact mul_right_cancel₀ (by exact_mod_cast hq₁_pos.ne') hcross

/-! ### Part 3: Small-$q$ Contribution (`sec:smallq`, `eq:Euler`, `eq:smallqUpper`, `eq:MV`) -/

/-- Upper bound for the sum of Euler's totient function (`eq:Euler`):
`∑ q ∈ Finset.Icc 1 Q, Nat.totient q ≤ Q ^ 2`. -/
theorem sum_totient_le_sq (Q : ℕ) :
    ∑ q ∈ Finset.Icc 1 Q, Nat.totient q ≤ Q ^ 2 := by
  calc
    ∑ q ∈ Finset.Icc 1 Q, Nat.totient q
        ≤ ∑ q ∈ Finset.Icc 1 Q, q := Finset.sum_le_sum fun q _ ↦ Nat.totient_le q
    _ ≤ ∑ _q ∈ Finset.Icc 1 Q, Q := Finset.sum_le_sum fun q hq ↦ (Finset.mem_Icc.mp hq).2
    _ = Q * Q := by simp [Nat.card_Icc]
    _ = Q ^ 2 := (sq Q).symm

/-- Number of reduced Farey pairs `(q, a)` with `1 ≤ q ≤ Q`, `0 ≤ a ≤ q`, and
`Nat.Coprime a q` is at most `Q ^ 2 + 1`. -/
theorem card_coprime_pairs_Icc_le (Q : ℕ) :
    ((Finset.Icc 1 Q ×ˢ Finset.Icc 0 Q).filter
      (fun p : ℕ × ℕ ↦ p.2 ≤ p.1 ∧ Nat.Coprime p.2 p.1)).card ≤ Q ^ 2 + 1 := by
  classical
  let S := (Finset.Icc 1 Q ×ˢ Finset.Icc 0 Q).filter
    (fun p : ℕ × ℕ ↦ p.2 ≤ p.1 ∧ Nat.Coprime p.2 p.1)
  let S0 := S.filter (fun p ↦ p.2 < p.1)
  let S1 := S.filter (fun p ↦ p.2 = p.1)
  have hpart : S.card = S0.card + S1.card := by
    have hdisj : Disjoint S0 S1 := Finset.disjoint_left.mpr fun p hp0 hp1 ↦ by
      have hlt := (Finset.mem_filter.mp hp0).2
      have heq := (Finset.mem_filter.mp hp1).2
      omega
    have hunion : S = S0 ∪ S1 := by
      ext p
      simp only [S0, S1, Finset.mem_union, Finset.mem_filter, S]
      constructor
      · intro hp
        rcases lt_or_eq_of_le hp.2.1 with hlt | heq
        · exact Or.inl ⟨hp, hlt⟩
        · exact Or.inr ⟨hp, heq⟩
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hS0_le : S0.card ≤ ∑ q ∈ Finset.Icc 1 Q, Nat.totient q := by
    have hfib : S0.card = ∑ q ∈ Finset.Icc 1 Q, (S0.filter (fun p ↦ p.1 = q)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext p
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc, S0, S, Finset.mem_product]
        constructor
        · rintro ⟨⟨⟨hq, _⟩, _⟩, _⟩
          exact ⟨p.1, hq, by refine ⟨⟨⟨hq, ?_⟩, ?_⟩, ?_⟩ <;> omega, rfl⟩
        · rintro ⟨q, _, hp, _⟩
          exact hp
      · intro q₁ _ q₂ _ hne
        exact Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne <| by
          have e1 := (Finset.mem_filter.mp hp₁).2
          have e2 := (Finset.mem_filter.mp hp₂).2
          omega
    rw [hfib]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    have hinj : Set.InjOn Prod.snd ((S0.filter (fun p ↦ p.1 = q)) : Set (ℕ × ℕ)) := by
      intro p₁ hp₁ p₂ hp₂ hsnd
      have e1 := (Finset.mem_filter.mp hp₁).2
      have e2 := (Finset.mem_filter.mp hp₂).2
      ext <;> [omega; exact hsnd]
    have himg : (S0.filter (fun p ↦ p.1 = q)).image Prod.snd ⊆
        (Finset.range q).filter (fun a ↦ q.Coprime a) := by
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
      have hp' := Finset.mem_filter.mp hp
      have hp0 := Finset.mem_filter.mp hp'.1
      have hpS := Finset.mem_filter.mp hp0.1
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      rw [← hp'.2]
      exact hpS.2.2.symm
    calc
      (S0.filter (fun p ↦ p.1 = q)).card
          = ((S0.filter (fun p ↦ p.1 = q)).image Prod.snd).card :=
            (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((Finset.range q).filter (fun a ↦ q.Coprime a)).card := Finset.card_le_card himg
      _ = Nat.totient q := (Nat.totient_eq_card_coprime q).symm
  have hS1_le : S1.card ≤ 1 := by
    have hsub : S1 ⊆ ({(1, 1)} : Finset (ℕ × ℕ)) := by
      intro p hp
      have hp1 := Finset.mem_filter.mp hp
      have hpS := Finset.mem_filter.mp hp1.1
      have hp_prod := Finset.mem_product.mp hpS.1
      have hq1 : 1 ≤ p.1 := (Finset.mem_Icc.mp hp_prod.1).1
      have hcop : Nat.Coprime p.1 p.1 := by simpa [hp1.2] using hpS.2.2
      have hp_one : p.1 = 1 := by simpa [Nat.Coprime] using hcop
      simp only [Finset.mem_singleton]
      ext <;> omega
    exact (Finset.card_le_card hsub).trans (by simp)
  calc
    S.card = S0.card + S1.card := hpart
    _ ≤ (∑ q ∈ Finset.Icc 1 Q, Nat.totient q) + 1 := Nat.add_le_add hS0_le hS1_le
    _ ≤ Q ^ 2 + 1 := Nat.add_le_add_right (sum_totient_le_sq Q) 1

private lemma sum_biUnion_le_sum_of_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hu : t a ∪ s.biUnion t = t a ∪ (s.biUnion t \ t a) := by
      ext x; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
    rw [hu, Finset.sum_union disjoint_sdiff_self_right]
    have hsdiff : ∑ b ∈ s.biUnion t \ t a, f b ≤ ∑ b ∈ s.biUnion t, f b :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ ↦ hf _
    linarith

/-- Parameterized small-$q$ $L^4$ rectangle estimate (`sec:smallq`, `eq:smallqUpper`, `eq:MV`):
for `N ≥ 1`, `3/4 ≤ α ≤ 1`, and any one-dimensional collection `𝒬` of rectangles
`Q = I_Q ×ˢ J_Q ⊆ [0, 1] × ℝ` of height `dt ≤ c_t * N^{-4 + 2α}`, if every `Q ∈ 𝒬` has a point
`t_Q ∈ J_Q` within `c_R * (1 + log N)^2 * N^{-2α} / q` of some `a / q` (`1 ≤ q ≤ Q_small`,
`0 ≤ a ≤ q`), then
`N^{4 - 2α} * ∑ Q ∈ 𝒬, ∫ p in Q, ‖W_N(p)‖^4 ≤`
`C_mv * c_t * (1 + 2 * c_R + 2 * c_t) * (Q_small + 1)^2 * (1 + log N)^3 * N^3`. -/
theorem smallq_rectangles_L4_le_of_params :
    ∃ C_mv : ℝ, 0 < C_mv ∧ ∀ {N : ℕ}, 1 ≤ N → ∀ {α c_R c_t : ℝ}, 3 / 4 ≤ α →
      α ≤ 1 → 0 ≤ c_R → 0 < c_t → ∀ (Q_small : ℕ) (𝒬 : Finset (Set (ℝ × ℝ))),
        IsOneDimRectCollection 𝒬 →
        (∀ Q ∈ 𝒬, ∃ x₀ t₀ dx dt, 0 ≤ dx ∧ 0 ≤ dt ∧ dt ≤ c_t * (N : ℝ) ^ (-4 + 2 * α) ∧
          Q = Set.Icc x₀ (x₀ + dx) ×ˢ Set.Icc t₀ (t₀ + dt) ∧
          Set.Icc x₀ (x₀ + dx) ⊆ Set.Icc 0 1) →
        (∀ Q ∈ 𝒬, ∃ (q a : ℕ), 1 ≤ q ∧ q ≤ Q_small ∧ a ≤ q ∧ Nat.Coprime a q ∧
          ∃ t_Q ∈ Prod.snd '' Q, |t_Q - (a : ℝ) / (q : ℝ)| ≤
            c_R * (1 + Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (-2 * α) / (q : ℝ)) →
        (N : ℝ) ^ (4 - 2 * α) * ∑ Q ∈ 𝒬, ∫ p in Q, ‖quadWeylSum N p.1 p.2‖ ^ 4 ≤
          C_mv * c_t * (1 + 2 * c_R + 2 * c_t) * ((Q_small : ℝ) + 1) ^ 2 *
            (1 + Real.log (N : ℝ)) ^ 3 * (N : ℝ) ^ 3 := by
  classical
  obtain ⟨C₀, hC₀_pos, hMV⟩ := AddCircle.moyuaVega_local_L4_one_log_le
  refine ⟨2 * C₀ ^ 4, by positivity,
    fun {N} hN {α c_R c_t} hα hα1 hcR hct Q_small 𝒬 h𝒬 hrect happrox ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog_ge1 : 1 ≤ 1 + Real.log (N : ℝ) := by linarith [Real.log_natCast_nonneg N]
  let L_t : ℝ := c_t * (N : ℝ) ^ (-4 + 2 * α)
  let R₀ : ℝ := c_R * (1 + Real.log (N : ℝ)) ^ 2 * (N : ℝ) ^ (-2 * α)
  let ρ : ℝ := R₀ + L_t
  have hLt_pos : 0 < L_t := mul_pos hct (Real.rpow_pos_of_pos hN_pos _)
  have hR₀_nn : 0 ≤ R₀ := by dsimp [R₀]; positivity
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith
  let P : Finset (ℕ × ℕ) := (Finset.Icc 1 Q_small ×ˢ Finset.Icc 0 Q_small).filter
    (fun p : ℕ × ℕ ↦ p.2 ≤ p.1 ∧ Nat.Coprime p.2 p.1)
  have hP_card : (P.card : ℝ) ≤ ((Q_small : ℝ) + 1) ^ 2 := by
    have hnat : P.card ≤ Q_small ^ 2 + 1 := card_coprime_pairs_Icc_le Q_small
    have hR : (P.card : ℝ) ≤ (Q_small : ℝ) ^ 2 + 1 := by exact_mod_cast hnat
    linarith [Nat.cast_nonneg (α := ℝ) Q_small]
  have hQ_mem_P : ∀ Q ∈ 𝒬, ∃ pair ∈ P, ∃ t_Q ∈ Prod.snd '' Q,
      |t_Q - (pair.2 : ℝ) / (pair.1 : ℝ)| ≤ R₀ / (pair.1 : ℝ) := by
    intro Q hQ
    rcases happrox Q hQ with ⟨q, a, hq1, hqQ, haq, hcop, t_Q, htQ, hdist⟩
    refine ⟨(q, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hq1, hqQ⟩,
      Finset.mem_Icc.mpr ⟨Nat.zero_le a, haq.trans hqQ⟩⟩, haq, hcop⟩, t_Q, htQ, hdist⟩
  let 𝒬_p : ℕ × ℕ → Finset (Set (ℝ × ℝ)) := fun p ↦
    𝒬.filter (fun Q ↦ ∃ t_Q ∈ Prod.snd '' Q, |t_Q - (p.2 : ℝ) / (p.1 : ℝ)| ≤ R₀ / (p.1 : ℝ))
  have hcover : 𝒬 ⊆ P.biUnion 𝒬_p := by
    intro Q hQ
    rcases hQ_mem_P Q hQ with ⟨pair, hp, t_Q, htQ, hdist⟩
    exact Finset.mem_biUnion.mpr ⟨pair, hp, Finset.mem_filter.mpr ⟨hQ, t_Q, htQ, hdist⟩⟩
  have hsum_le_biUnion : ∑ Q ∈ 𝒬, ∫ p in Q, ‖quadWeylSum N p.1 p.2‖ ^ 4 ≤
      ∑ pair ∈ P, ∑ Q ∈ 𝒬_p pair, ∫ p in Q, ‖quadWeylSum N p.1 p.2‖ ^ 4 := by
    have hsub : ∑ Q ∈ 𝒬, ∫ p in Q, ‖quadWeylSum N p.1 p.2‖ ^ 4 ≤
        ∑ Q ∈ P.biUnion 𝒬_p, ∫ p in Q, ‖quadWeylSum N p.1 p.2‖ ^ 4 :=
      Finset.sum_le_sum_of_subset_of_nonneg hcover fun Q _ _ ↦
        setIntegral_nonneg_of_ae (ae_of_all _ fun _ ↦ pow_nonneg (norm_nonneg _) 4)
    exact hsub.trans (sum_biUnion_le_sum_of_nonneg P 𝒬_p
      (fun Q ↦ ∫ p in Q, ‖quadWeylSum N p.1 p.2‖ ^ 4)
      fun _ ↦ setIntegral_nonneg_of_ae (ae_of_all _ fun _ ↦ pow_nonneg (norm_nonneg _) 4))
  have hpair_bound : ∀ pair ∈ P, ∑ Q ∈ 𝒬_p pair, ∫ p in Q, ‖quadWeylSum N p.1 p.2‖ ^ 4 ≤
      2 * L_t * (C₀ ^ 4 * (1 + Real.log (N : ℝ)) * (N : ℝ) ^ 2 *
        max ((N : ℝ)⁻¹) (2 * ρ) * (N : ℝ) ^ 2) := by
    intro pair hpair
    have hq_ge1 : 1 ≤ pair.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp
      (Finset.mem_filter.mp hpair).1).1).1
    have hqR_ge1 : (1 : ℝ) ≤ (pair.1 : ℝ) := by exact_mod_cast hq_ge1
    let t₀ : ℝ := (pair.2 : ℝ) / (pair.1 : ℝ) - ρ
    let g : ℝ → ℝ := fun x ↦
      (AddCircle.periodicSchrodingerMaxOn (fun _ ↦ 1) (Finset.Icc (1 : ℤ) (N : ℤ))
        (Set.Icc t₀ (t₀ + 2 * ρ)) x) ^ 4
    have hsub_𝒬 : 𝒬_p pair ⊆ 𝒬 := Finset.filter_subset _ _
    have h1D : IsOneDimRectCollection (𝒬_p pair) := h𝒬.subset hsub_𝒬
    have hf_cont : Continuous (fun p : ℝ × ℝ ↦ ‖quadWeylSum N p.1 p.2‖ ^ 4) :=
      ((continuous_quadWeylSum N).norm).pow 4
    have hg_cont : Continuous g :=
      (AddCircle.continuous_periodicSchrodingerMaxOn_Icc (fun _ ↦ 1)
        (Finset.Icc (1 : ℤ) (N : ℤ)) t₀ (t₀ + 2 * ρ)).pow 4
    have hg_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g x := fun _ _ ↦ pow_nonneg
      (AddCircle.periodicSchrodingerMaxOn_nonneg _ _ _ _) 4
    have hfg : ∀ Q ∈ 𝒬_p pair, ∀ p ∈ Q, ‖quadWeylSum N p.1 p.2‖ ^ 4 ≤ g p.1 := by
      intro Q hQp p hp
      rcases Finset.mem_filter.mp hQp with ⟨hQ, t_Q, htQ_mem, htQ_dist⟩
      rcases hrect Q hQ with ⟨x₀, s₀, dx, dt, -, -, hdtL, hQeq, -⟩
      rcases htQ_mem with ⟨⟨_, t_Qb⟩, hmem_J, hQ_snd⟩
      have hp_snd : p.2 ∈ Set.Icc s₀ (s₀ + dt) := by
        rw [hQeq, Set.mem_prod] at hp
        exact hp.2
      have htQ_snd : t_Q ∈ Set.Icc s₀ (s₀ + dt) := by
        rw [hQeq, Set.mem_prod] at hmem_J
        rw [← hQ_snd]
        exact hmem_J.2
      have hp_tQ : |p.2 - t_Q| ≤ L_t := (abs_le.mpr ⟨by linarith [hp_snd.1, htQ_snd.2],
        by linarith [hp_snd.2, htQ_snd.1]⟩).trans hdtL
      have hdist_R₀ : |t_Q - (pair.2 : ℝ) / (pair.1 : ℝ)| ≤ R₀ :=
        htQ_dist.trans (div_le_self hR₀_nn hqR_ge1)
      have hp_mem : p.2 ∈ Set.Icc t₀ (t₀ + 2 * ρ) := by
        have habs : |p.2 - (pair.2 : ℝ) / (pair.1 : ℝ)| ≤ ρ := by
          calc
            |p.2 - (pair.2 : ℝ) / (pair.1 : ℝ)|
                ≤ |p.2 - t_Q| + |t_Q - (pair.2 : ℝ) / (pair.1 : ℝ)| := abs_sub_le _ _ _
            _ ≤ L_t + R₀ := add_le_add hp_tQ hdist_R₀
            _ = ρ := by dsimp [ρ]; ring
        have h1 := abs_le.mp habs
        dsimp [t₀]
        exact ⟨by linarith, by linarith⟩
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 4
      rw [quadWeylSum_eq_periodicSchrodingerSum]
      exact AddCircle.norm_periodicSchrodingerSum_le_maxOn _ _ p.1 hp_mem
    have hdom := sum_setIntegral_le_two_mul_integral_sup (f := fun x t ↦ ‖quadWeylSum N x t‖ ^ 4)
      hLt_pos.le h1D (fun Q hQ ↦ hrect Q (hsub_𝒬 hQ)) hf_cont hg_cont hg_nn hfg
    have hMV_app := hMV N t₀ (2 * ρ) (fun _ ↦ 1) hN (by positivity)
    have hIoo_eq : ∀ x : ℝ,
        AddCircle.periodicSchrodingerMaxOn (fun _ ↦ 1) (Finset.Icc (1 : ℤ) (N : ℤ))
          (Set.Ioo t₀ (t₀ + 2 * ρ)) x =
        AddCircle.periodicSchrodingerMaxOn (fun _ ↦ 1) (Finset.Icc (1 : ℤ) (N : ℤ))
          (Set.Icc t₀ (t₀ + 2 * ρ)) x := fun x ↦
      AddCircle.periodicSchrodingerMaxOn_Ioo_eq_Icc _ _ (by linarith) x
    simp_rw [hIoo_eq] at hMV_app
    have hcard_S : ∑ n ∈ Finset.Icc (1 : ℤ) (N : ℤ), ‖(1 : ℂ)‖ ^ 2 = (N : ℝ) := by
      have hcard : (Finset.Icc (1 : ℤ) (N : ℤ)).card = N := by rw [Int.card_Icc]; omega
      simp [hcard]
    rw [hcard_S] at hMV_app
    have hint_nn : 0 ≤ ∫ x in (0 : ℝ)..1, g x :=
      intervalIntegral.integral_nonneg zero_le_one fun x hx ↦ hg_nn x hx
    have hpow4 := pow_le_pow_left₀ (Real.rpow_nonneg hint_nn _) hMV_app 4
    have hlhs_pow : ((∫ x in (0 : ℝ)..1, g x) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) =
        ∫ x in (0 : ℝ)..1, g x := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hint_nn]
      norm_num
    have hlog_nn : 0 ≤ 1 + Real.log (N : ℝ) := by linarith
    have hmax_nn : 0 ≤ max ((N : ℝ)⁻¹) (2 * ρ) := by positivity
    have hrhs_pow : (C₀ * (1 + Real.log (N : ℝ)) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 2) *
          max ((N : ℝ)⁻¹) (2 * ρ) ^ ((1 : ℝ) / 4) * (N : ℝ) ^ ((1 : ℝ) / 2)) ^ (4 : ℕ) =
        C₀ ^ 4 * (1 + Real.log (N : ℝ)) * (N : ℝ) ^ 2 * max ((N : ℝ)⁻¹) (2 * ρ) * (N : ℝ) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow]
      rw [← Real.rpow_natCast ((1 + Real.log (N : ℝ)) ^ ((1 : ℝ) / 4)) 4, ← Real.rpow_mul hlog_nn,
        ← Real.rpow_natCast (max ((N : ℝ)⁻¹) (2 * ρ) ^ ((1 : ℝ) / 4)) 4, ← Real.rpow_mul hmax_nn,
        ← Real.rpow_natCast ((N : ℝ) ^ ((1 : ℝ) / 2)) 4, ← Real.rpow_mul hN_pos.le]
      norm_num
    rw [hlhs_pow, hrhs_pow] at hpow4
    exact hdom.trans (mul_le_mul_of_nonneg_left hpow4 (by positivity))
  have hmax_le : max ((N : ℝ)⁻¹) (2 * ρ) ≤
      (1 + 2 * c_R + 2 * c_t) * (1 + Real.log (N : ℝ)) ^ 2 * (N : ℝ)⁻¹ := by
    have hlog_sq : 1 ≤ (1 + Real.log (N : ℝ)) ^ 2 := by nlinarith
    have hN_inv : (N : ℝ) ^ (-2 * α) ≤ (N : ℝ)⁻¹ := by
      rw [← Real.rpow_neg_one (N : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
    have hN_lt_exp : (N : ℝ) ^ (-4 + 2 * α) ≤ (N : ℝ)⁻¹ := by
      rw [← Real.rpow_neg_one (N : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
    have hR₀_le : R₀ ≤ c_R * (1 + Real.log (N : ℝ)) ^ 2 * (N : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_left hN_inv (by positivity)
    have hLt_le : L_t ≤ c_t * (1 + Real.log (N : ℝ)) ^ 2 * (N : ℝ)⁻¹ := by
      calc
        L_t = c_t * (N : ℝ) ^ (-4 + 2 * α) := rfl
        _ ≤ c_t * (N : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hN_lt_exp hct.le
        _ ≤ c_t * ((1 + Real.log (N : ℝ)) ^ 2 * (N : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hlog_sq) hct.le
        _ = c_t * (1 + Real.log (N : ℝ)) ^ 2 * (N : ℝ)⁻¹ := by ring
    have h1_le : (N : ℝ)⁻¹ ≤ (1 + 2 * c_R + 2 * c_t) * (1 + Real.log (N : ℝ)) ^ 2 * (N : ℝ)⁻¹ := by
      have hfac : 1 ≤ (1 + 2 * c_R + 2 * c_t) * (1 + Real.log (N : ℝ)) ^ 2 := by nlinarith
      exact le_mul_of_one_le_left (by positivity) hfac
    have h2ρ_le : 2 * ρ ≤ (1 + 2 * c_R + 2 * c_t) * (1 + Real.log (N : ℝ)) ^ 2 * (N : ℝ)⁻¹ := by
      have h2 : 2 * ρ ≤ (2 * c_R + 2 * c_t) * (1 + Real.log (N : ℝ)) ^ 2 * (N : ℝ)⁻¹ := by
        dsimp [ρ]; linarith
      have hlog_inv : 0 ≤ (1 + Real.log (N : ℝ)) ^ 2 * (N : ℝ)⁻¹ := by positivity
      linarith
    exact max_le h1_le h2ρ_le
  have hsum_P : ∑ pair ∈ P, ∑ Q ∈ 𝒬_p pair, ∫ p in Q, ‖quadWeylSum N p.1 p.2‖ ^ 4 ≤
      ((Q_small : ℝ) + 1) ^ 2 *
        (2 * L_t * (C₀ ^ 4 * (1 + Real.log (N : ℝ)) * (N : ℝ) ^ 2 *
          ((1 + 2 * c_R + 2 * c_t) * (1 + Real.log (N : ℝ)) ^ 2 * (N : ℝ)⁻¹) * (N : ℝ) ^ 2)) := by
    have heach : ∀ pair ∈ P, ∑ Q ∈ 𝒬_p pair, ∫ p in Q, ‖quadWeylSum N p.1 p.2‖ ^ 4 ≤
        2 * L_t * (C₀ ^ 4 * (1 + Real.log (N : ℝ)) * (N : ℝ) ^ 2 *
          ((1 + 2 * c_R + 2 * c_t) * (1 + Real.log (N : ℝ)) ^ 2 * (N : ℝ)⁻¹) * (N : ℝ) ^ 2) := by
      intro pair hpair
      refine (hpair_bound pair hpair).trans ?_
      have h1 : 0 ≤ 2 * L_t := by positivity
      have h2 : 0 ≤ C₀ ^ 4 * (1 + Real.log (N : ℝ)) * (N : ℝ) ^ 2 := by positivity
      have h3 : 0 ≤ (N : ℝ) ^ 2 := by positivity
      gcongr
    calc
      ∑ pair ∈ P, ∑ Q ∈ 𝒬_p pair, ∫ p in Q, ‖quadWeylSum N p.1 p.2‖ ^ 4
          ≤ ∑ _pair ∈ P, (2 * L_t * (C₀ ^ 4 * (1 + Real.log (N : ℝ)) * (N : ℝ) ^ 2 *
              ((1 + 2 * c_R + 2 * c_t) * (1 + Real.log (N : ℝ)) ^ 2 * (N : ℝ)⁻¹) *
                (N : ℝ) ^ 2)) := Finset.sum_le_sum heach
      _ = (P.card : ℝ) * (2 * L_t * (C₀ ^ 4 * (1 + Real.log (N : ℝ)) * (N : ℝ) ^ 2 *
              ((1 + 2 * c_R + 2 * c_t) * (1 + Real.log (N : ℝ)) ^ 2 * (N : ℝ)⁻¹) *
                (N : ℝ) ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((Q_small : ℝ) + 1) ^ 2 * (2 * L_t * (C₀ ^ 4 * (1 + Real.log (N : ℝ)) * (N : ℝ) ^ 2 *
              ((1 + 2 * c_R + 2 * c_t) * (1 + Real.log (N : ℝ)) ^ 2 * (N : ℝ)⁻¹) *
                (N : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right hP_card (by positivity)
  have hrpow_cancel : (N : ℝ) ^ (4 - 2 * α) * (N : ℝ) ^ (-4 + 2 * α) = 1 := by
    rw [← Real.rpow_add hN_pos, show (4 - 2 * α) + (-4 + 2 * α) = 0 by ring, Real.rpow_zero]
  have hN_pow_eq : (N : ℝ) ^ 2 * (N : ℝ)⁻¹ * (N : ℝ) ^ 2 = (N : ℝ) ^ 3 := by
    field_simp [hN_pos.ne']
  calc
    (N : ℝ) ^ (4 - 2 * α) * ∑ Q ∈ 𝒬, ∫ p in Q, ‖quadWeylSum N p.1 p.2‖ ^ 4
        ≤ (N : ℝ) ^ (4 - 2 * α) *
            (((Q_small : ℝ) + 1) ^ 2 *
              (2 * L_t * (C₀ ^ 4 * (1 + Real.log (N : ℝ)) * (N : ℝ) ^ 2 *
                ((1 + 2 * c_R + 2 * c_t) * (1 + Real.log (N : ℝ)) ^ 2 * (N : ℝ)⁻¹) *
                  (N : ℝ) ^ 2))) :=
          mul_le_mul_of_nonneg_left (hsum_le_biUnion.trans hsum_P) (by positivity)
    _ = 2 * C₀ ^ 4 * c_t * (1 + 2 * c_R + 2 * c_t) * ((Q_small : ℝ) + 1) ^ 2 *
          (1 + Real.log (N : ℝ)) ^ 3 *
          (((N : ℝ) ^ (4 - 2 * α) * (N : ℝ) ^ (-4 + 2 * α)) *
            ((N : ℝ) ^ 2 * (N : ℝ)⁻¹ * (N : ℝ) ^ 2)) := by
          dsimp [L_t]
          ring
    _ = (2 * C₀ ^ 4) * c_t * (1 + 2 * c_R + 2 * c_t) * ((Q_small : ℝ) + 1) ^ 2 *
          (1 + Real.log (N : ℝ)) ^ 3 * (N : ℝ) ^ 3 := by
          rw [hrpow_cancel, hN_pow_eq, one_mul]

/-- **Small-$q$ rectangle $L^4$ estimate (`sec:smallq`, `eq:Euler`, `eq:smallqUpper`, `eq:MV`)**:
for `N ≥ 2`, `3/4 ≤ α ≤ 1`, height `L_t = (1 / (64 * π)) * N^{-4 + 2α}`, and approximation radius
`R₀ = C_B^2 * (1 + log N)^2 * N^{-2α}`, any one-dimensional collection `𝒬` of rectangles
`Q = I_Q ×ˢ J_Q ⊆ [0, 1] × ℝ` of height `dt ≤ L_t` whose time projections contain points `t_Q`
within `R₀ / q` of `a / q` (`1 ≤ q ≤ Q_small`, `0 ≤ a ≤ q`) satisfies
`N^{4 - 2α} * ∑ Q ∈ 𝒬, ∫ p in Q, ‖W_N(p)‖^4 ≤ C_sm * (Q_small + 1)^2 * (1 + log N)^3 * N^3`. -/
theorem smallq_rectangles_L4_le :
    ∃ C_sm : ℝ, 0 < C_sm ∧ ∀ (N : ℕ), 2 ≤ N → ∀ (α : ℝ), 3 / 4 ≤ α → α ≤ 1 →
      ∀ (Q_small : ℕ) (𝒬 : Finset (Set (ℝ × ℝ))),
        IsOneDimRectCollection 𝒬 →
        (∀ Q ∈ 𝒬, ∃ x₀ t₀ dx dt, 0 ≤ dx ∧ 0 ≤ dt ∧
          dt ≤ (1 / (64 * Real.pi)) * (N : ℝ) ^ (-4 + 2 * α) ∧
          Q = Set.Icc x₀ (x₀ + dx) ×ˢ Set.Icc t₀ (t₀ + dt) ∧ Set.Icc x₀ (x₀ + dx) ⊆ Set.Icc 0 1) →
        (∀ Q ∈ 𝒬, ∃ (q a : ℕ), 1 ≤ q ∧ q ≤ Q_small ∧ a ≤ q ∧ Nat.Coprime a q ∧
          ∃ t_Q ∈ Prod.snd '' Q, |t_Q - (a : ℝ) / (q : ℝ)| ≤
            bourgainDispersiveConst ^ 2 * (1 + Real.log (N : ℝ)) ^ 2 *
              (N : ℝ) ^ (-2 * α) / (q : ℝ)) →
        (N : ℝ) ^ (4 - 2 * α) * ∑ Q ∈ 𝒬, ∫ p in Q, ‖quadWeylSum N p.1 p.2‖ ^ 4 ≤
          C_sm * ((Q_small : ℝ) + 1) ^ 2 * (1 + Real.log (N : ℝ)) ^ 3 * (N : ℝ) ^ 3 := by
  obtain ⟨C_mv, hC_mv_pos, hparams⟩ := smallq_rectangles_L4_le_of_params
  let c_R : ℝ := bourgainDispersiveConst ^ 2
  let c_t : ℝ := 1 / (64 * Real.pi)
  refine ⟨C_mv * c_t * (1 + 2 * c_R + 2 * c_t), by positivity,
    fun N hN α hα hα1 Q_small 𝒬 h𝒬 hrect happrox ↦ ?_⟩
  have h1 := hparams (by omega : 1 ≤ N) hα hα1 (sq_nonneg bourgainDispersiveConst)
    (by positivity) Q_small 𝒬 h𝒬 hrect happrox
  simpa [c_R, c_t, mul_assoc] using h1

end Papers.arxiv_2011_09885
end
end
