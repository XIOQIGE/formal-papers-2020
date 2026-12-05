module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Argentieri, "Diophantine sets in
   general are Cantor sets", arXiv:2012.13998, https://arxiv.org/abs/2012.13998. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_13998.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Partial-Quotient Gap Equivalences and Almost-Everywhere Measure Estimates

This module establishes the continued-fraction partial-quotient equivalences for disjointness of
adjacent convergent Diophantine intervals, the almost-everywhere Diophantine property of
$\gamma^{-1}$ at exponent $\tau$, the asymptotic growth characterization when the strong gap
condition fails, and the almost-everywhere equivalence between the weak and strong gap conditions
above the critical threshold $\tau > (3 + \sqrt{17}) / 2$.

## Main declarations

- `Papers.arxiv_2012_13998.tauThreshold`, `three_lt_tauThreshold`, `tauThreshold_sq_sub`,
  `one_lt_sq_sub_three_mul_sub_one`: critical threshold $(3 + \sqrt{17}) / 2$.
- `Papers.arxiv_2012_13998.lemma4_denom_pos`, `lemma4_gap_iff_partial_quotient`: partial-quotient
  equivalence for disjointness of adjacent even convergent intervals.
- `Papers.arxiv_2012_13998.lemma5_ae_diophantine_inv_gamma`: almost-everywhere Diophantine
  property of $1/\gamma$ at exponent $\tau > 1$.
- `Papers.arxiv_2012_13998.lemma6_strong_gap_iff_partial_quotient`: eventual partial-quotient
  equivalence for the strong gap condition when $\tau > 3$.
- `Papers.arxiv_2012_13998.remark1_strong_gap_of_limsup_lt`,
  `remark1_tendsto_of_not_strong_gap`: $\limsup$ criterion and asymptotic ratio along failures.
- `Papers.arxiv_2012_13998.lemma7_ae_gap_iff_strong_gap`: almost-everywhere equivalence between
  weak and strong gap conditions above `tauThreshold`.
- `Papers.arxiv_2012_13998.lemma8_partial_quotient_bound_of_overlap`: almost-everywhere bound
  $a_{n+2} \le C q_n^{2 + \varepsilon}$ when adjacent even convergent intervals overlap.
-/

@[expose] public section

open Filter Set Topology MeasureTheory GenContFract
open GenContFract (of)

namespace Papers.arxiv_2012_13998

/-! ### Critical exponent threshold -/

/-- The critical exponent threshold $(3 + \sqrt{17}) / 2$. -/
noncomputable def tauThreshold : ℝ := (3 + Real.sqrt 17) / 2

/-- Definitional equality for `tauThreshold`. -/
theorem tauThreshold_def : tauThreshold = (3 + Real.sqrt 17) / 2 := rfl

/-- Strict lower bound `3 < tauThreshold`. -/
theorem three_lt_tauThreshold : 3 < tauThreshold := by
  rw [tauThreshold_def]
  have hsq : (3 : ℝ) < Real.sqrt 17 := by
    rw [show (3 : ℝ) = Real.sqrt (3 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- Quadratic identity `tauThreshold ^ 2 - 3 * tauThreshold - 2 = 0`. -/
theorem tauThreshold_sq_sub : tauThreshold ^ 2 - 3 * tauThreshold - 2 = 0 := by
  rw [tauThreshold_def]
  have hsq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  linarith [show ((3 + Real.sqrt 17) / 2) ^ 2 - 3 * ((3 + Real.sqrt 17) / 2) - 2 =
      (Real.sqrt 17 ^ 2 - 17) / 4 by ring]

/-- Above `tauThreshold`, the exponent $\tau^2 - 3\tau - 1$ strictly exceeds $1$. -/
theorem one_lt_sq_sub_three_mul_sub_one {τ : ℝ} (hτ : tauThreshold < τ) :
    1 < τ ^ 2 - 3 * τ - 1 := by
  have h3 : 3 < τ := three_lt_tauThreshold.trans hτ
  have h3t : 3 < tauThreshold := three_lt_tauThreshold
  have hq : tauThreshold ^ 2 - 3 * tauThreshold - 2 = 0 := tauThreshold_sq_sub
  have hprod : 0 < (τ - tauThreshold) * (τ + tauThreshold - 3) :=
    mul_pos (sub_pos.mpr hτ) (by linarith)
  linarith [show (τ - tauThreshold) * (τ + tauThreshold - 3) =
      (τ ^ 2 - 3 * τ - 2) - (tauThreshold ^ 2 - 3 * tauThreshold - 2) by ring]

/-! ### Continued-fraction convergent spacing and denominator growth helpers -/

private lemma den_pos_real (α : ℝ) (n : ℕ) : (0 : ℝ) < (α.convergent n).den :=
  Nat.cast_pos.mpr (α.convergent n).pos

private lemma one_le_den_real (α : ℝ) (n : ℕ) : (1 : ℝ) ≤ (α.convergent n).den :=
  Nat.one_le_cast.mpr (α.convergent n).pos

private lemma den_le_succ_real (α : ℝ) (n : ℕ) :
    ((α.convergent n).den : ℝ) ≤ (α.convergent (n + 1)).den :=
  Nat.cast_le.mpr (Real.monotone_den_convergent α n.le_succ)

/-- Telescoping difference between consecutive even convergents of an irrational number $\alpha$:
$\frac{p_{n+2}}{q_{n+2}} - \frac{p_n}{q_n} =
\frac{1}{q_n q_{n+1}} - \frac{1}{q_{n+1} q_{n+2}}$. -/
theorem convergent_sub_convergent_succ_succ_of_even {α : ℝ} (hα : Irrational α) {n : ℕ}
    (hn : Even n) :
    ((α.convergent (n + 2)).num : ℝ) / ((α.convergent (n + 2)).den : ℝ) -
      ((α.convergent n).num : ℝ) / ((α.convergent n).den : ℝ) =
      1 / (((α.convergent n).den : ℝ) * ((α.convergent (n + 1)).den : ℝ)) -
        1 / (((α.convergent (n + 1)).den : ℝ) * ((α.convergent (n + 2)).den : ℝ)) := by
  have hq0 : ((α.convergent n).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (α.convergent n).pos.ne'
  have hq1 : ((α.convergent (n + 1)).den : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (α.convergent (n + 1)).pos.ne'
  have hq2 : ((α.convergent (n + 2)).den : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (α.convergent (n + 2)).pos.ne'
  have hdet0 : ((α.convergent n).num : ℝ) * ((α.convergent (n + 1)).den : ℝ) -
      ((α.convergent n).den : ℝ) * ((α.convergent (n + 1)).num : ℝ) = -1 := by
    have hd : ((α.convergent n).num * ((α.convergent (n + 1)).den : ℤ) -
        (α.convergent n).den * (α.convergent (n + 1)).num : ℝ) = ((-1 : ℝ) ^ (n + 1)) := by
      exact_mod_cast Real.num_convergent_mul_den_sub (hα.not_of_terminatedAt n)
    rw [(hn.add_one).neg_one_pow] at hd; push_cast at hd; exact hd
  have hdet1 : ((α.convergent (n + 1)).num : ℝ) * ((α.convergent (n + 2)).den : ℝ) -
      ((α.convergent (n + 1)).den : ℝ) * ((α.convergent (n + 2)).num : ℝ) = 1 := by
    have hd : ((α.convergent (n + 1)).num * ((α.convergent (n + 2)).den : ℤ) -
        (α.convergent (n + 1)).den * (α.convergent (n + 2)).num : ℝ) = ((-1 : ℝ) ^ (n + 2)) := by
      exact_mod_cast Real.num_convergent_mul_den_sub (hα.not_of_terminatedAt (n + 1))
    rw [(hn.add even_two).neg_one_pow] at hd; push_cast at hd; exact hd
  have hs1 : ((α.convergent (n + 1)).num : ℝ) / ((α.convergent (n + 1)).den : ℝ) -
      ((α.convergent n).num : ℝ) / ((α.convergent n).den : ℝ) =
      1 / (((α.convergent n).den : ℝ) * ((α.convergent (n + 1)).den : ℝ)) := by
    field_simp [hq0, hq1]; linarith
  have hs2 : ((α.convergent (n + 2)).num : ℝ) / ((α.convergent (n + 2)).den : ℝ) -
      ((α.convergent (n + 1)).num : ℝ) / ((α.convergent (n + 1)).den : ℝ) =
      -(1 / (((α.convergent (n + 1)).den : ℝ) * ((α.convergent (n + 2)).den : ℝ))) := by
    field_simp [hq1, hq2]; linarith
  linarith

/-- Strict growth $q_{n+1} < q_{n+2}$ of convergent denominators for irrational $\alpha$. -/
theorem den_convergent_lt_succ_succ {α : ℝ} (hα : Irrational α) (n : ℕ) :
    (α.convergent (n + 1)).den < (α.convergent (n + 2)).den := by
  have hrec := den_convergent_succ_succ_nat hα n
  have ha : 1 ≤ (partialQuotient α (n + 2)).toNat := by
    have h1 : 1 ≤ partialQuotient α (n + 2) := (partialQuotient_succ_eq_floor hα (n + 1)).2; omega
  have hqn : 0 < (α.convergent n).den := (α.convergent n).pos
  have hqn1 : 0 < (α.convergent (n + 1)).den := (α.convergent (n + 1)).pos
  nlinarith

private lemma den_lt_succ_succ_real {α : ℝ} (hα : Irrational α) (n : ℕ) :
    ((α.convergent (n + 1)).den : ℝ) < (α.convergent (n + 2)).den :=
  Nat.cast_lt.mpr (den_convergent_lt_succ_succ hα n)

/-- Upper bound $\alpha_{n+2} < q_{n+2}$ for the $(n+2)$-nd complete quotient of irrational
$\alpha$. -/
theorem completeQuotient_lt_den_convergent_succ_succ {α : ℝ} (hα : Irrational α) (n : ℕ) :
    completeQuotient α (n + 2) < ((α.convergent (n + 2)).den : ℝ) := by
  have hlt_fl : completeQuotient α (n + 2) < (partialQuotient α (n + 2) : ℝ) + 1 := by
    rw [(partialQuotient_succ_eq_floor hα (n + 1)).1]; exact Int.lt_floor_add_one _
  have hrec : ((α.convergent (n + 2)).den : ℝ) =
      (partialQuotient α (n + 2) : ℝ) * ((α.convergent (n + 1)).den : ℝ) +
        ((α.convergent n).den : ℝ) := by
    exact_mod_cast den_convergent_succ_succ hα n
  have h1 : 1 ≤ partialQuotient α (n + 2) := (partialQuotient_succ_eq_floor hα (n + 1)).2
  have ha_pos : (0 : ℝ) < partialQuotient α (n + 2) := Int.cast_pos.mpr (by omega)
  have hqn_ge1 : (1 : ℝ) ≤ (α.convergent n).den := one_le_den_real α n
  have hqn1_ge1 : (1 : ℝ) ≤ (α.convergent (n + 1)).den := one_le_den_real α (n + 1)
  nlinarith

/-- For $\alpha \in D_{\gamma, \tau}$ with $\gamma > 0$ and $n \ge 1$,
$\frac{1}{\alpha_{n+2} q_n^{\tau - 1}} \le \frac{1}{\gamma} - \frac{q_{n+1}}{q_n^\tau}$, and in
particular $\frac{q_{n+1}}{q_n^\tau} < \frac{1}{\gamma}$. -/
theorem inv_completeQuotient_le_sub_div {γ τ α : ℝ} (hγ : 0 < γ) (hα : α ∈ diophantineSet γ τ)
    {n : ℕ} (hn : 1 ≤ n) :
    1 / (completeQuotient α (n + 2) * ((α.convergent n).den : ℝ) ^ (τ - 1)) ≤
      1 / γ - ((α.convergent (n + 1)).den : ℝ) / ((α.convergent n).den : ℝ) ^ τ := by
  have hirr : Irrational α := irrational_of_mem_diophantineSet hγ hα
  have hgc_le : γ ≤ gammaConv α τ n :=
    (mem_diophantineSet_iff_le_gammaVal.mp hα).2.trans (gammaVal_le α τ (α.convergent n).pos)
  have hinv_le : (gammaConv α τ n)⁻¹ ≤ 1 / γ := by rw [one_div]; exact inv_anti₀ hγ hgc_le
  rw [inv_gammaConv_eq hirr τ (Or.inl hn)] at hinv_le
  linarith

/-! ### Lemma 4: Partial-quotient equivalence for disjoint convergent intervals -/

/-- **Lemma 4 (denominator positivity)**: for $\tau > 1$, $\gamma > 0$,
$\alpha \in D_{\gamma, \tau}$, and every $n \in \mathbb{N}_0$,
$\left(\frac{1}{\gamma} - \frac{q_{n+1}}{q_n^\tau}\right) -
\frac{q_n q_{n+1}}{q_{n+2}^{\tau+1}} > 0$. -/
theorem lemma4_denom_pos {γ τ α : ℝ} (hτ : 1 < τ) (hγ : 0 < γ) (hα : α ∈ diophantineSet γ τ)
    (n : ℕ) :
    0 < (1 / γ - ((α.convergent (n + 1)).den : ℝ) / ((α.convergent n).den : ℝ) ^ τ) -
      ((α.convergent n).den : ℝ) * ((α.convergent (n + 1)).den : ℝ) /
        ((α.convergent (n + 2)).den : ℝ) ^ (τ + 1) := by
  have hirr : Irrational α := irrational_of_mem_diophantineSet hγ hα
  set q0 : ℝ := ((α.convergent n).den : ℝ)
  set q1 : ℝ := ((α.convergent (n + 1)).den : ℝ)
  set q2 : ℝ := ((α.convergent (n + 2)).den : ℝ)
  set a2 : ℝ := completeQuotient α (n + 2)
  have hqn_ge1 : 1 ≤ q0 := one_le_den_real α n
  have hqn1_ge1 : 1 ≤ q1 := one_le_den_real α (n + 1)
  have hqn_pos : 0 < q0 := by linarith
  have hqn1_pos : 0 < q1 := by linarith
  have hqn2_pos : 0 < q2 := den_pos_real α (n + 2)
  have hqn_le_qn1 : q0 ≤ q1 := den_le_succ_real α n
  have hqn1_lt_qn2 : q1 < q2 := den_lt_succ_succ_real hirr n
  have hcq_pos : 0 < a2 :=
    zero_lt_one.trans (exists_stream_completeQuotient hirr (n + 1)).choose_spec.2.2.2.2.2
  have hsub_gt : q0 * q1 / q2 ^ (τ + 1) < 1 / (a2 * q0 ^ (τ - 1)) := by
    rw [div_lt_div_iff₀ (Real.rpow_pos_of_pos hqn2_pos _)
      (mul_pos hcq_pos (Real.rpow_pos_of_pos hqn_pos _)), one_mul]
    set m : ℝ := (partialQuotient α (n + 2) : ℝ)
    have hm1 : 1 ≤ m := by
      dsimp [m]; exact_mod_cast (partialQuotient_succ_eq_floor hirr (n + 1)).2
    have ha2_lt : a2 < m + 1 := by
      have hfl := (partialQuotient_succ_eq_floor hirr (n + 1)).1
      have hlt : completeQuotient α (n + 2) < (⌊completeQuotient α (n + 2)⌋ : ℝ) + 1 :=
        Int.lt_floor_add_one _
      dsimp [a2, m]; rw [hfl]; exact_mod_cast hlt
    have hrec : q2 = m * q1 + q0 := by
      dsimp [q0, q1, q2, m]; exact_mod_cast den_convergent_succ_succ hirr n
    have ha2_q0 : a2 * q0 < q2 := by nlinarith
    have hqn2_rpow : q2 ^ (τ + 1) = q2 * q2 ^ τ := by
      rw [add_comm τ 1, Real.rpow_add hqn2_pos, Real.rpow_one]
    have hqn1_rpow : q1 ^ τ = q1 * q1 ^ (τ - 1) := by
      conv_lhs => rw [show τ = 1 + (τ - 1) by ring]
      rw [Real.rpow_add hqn1_pos, Real.rpow_one]
    have h2 : q0 ^ (τ - 1) ≤ q1 ^ (τ - 1) :=
      Real.rpow_le_rpow hqn_pos.le hqn_le_qn1 (by linarith)
    have h3 : q1 * q0 ^ (τ - 1) ≤ q1 ^ τ := by
      rw [hqn1_rpow]; exact mul_le_mul_of_nonneg_left h2 hqn1_pos.le
    have hq1_q0 : q1 * q0 ^ (τ - 1) < q2 ^ τ :=
      h3.trans_lt (Real.rpow_lt_rpow hqn1_pos.le hqn1_lt_qn2 (by linarith))
    have h4 : (a2 * q0) * (q1 * q0 ^ (τ - 1)) < q2 * q2 ^ τ :=
      mul_lt_mul'' ha2_q0 hq1_q0 (by positivity) (by positivity)
    rw [hqn2_rpow]
    linarith [show q0 * q1 * (a2 * q0 ^ (τ - 1)) = (a2 * q0) * (q1 * q0 ^ (τ - 1)) by ring]
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · have hhalf : γ < 1 / 2 := by
      by_contra hge
      rw [diophantineSet_eq_empty_of_half_le (not_lt.mp hge) τ] at hα
      exact hα
    have hq0 : q0 = 1 := by simp [q0, Real.convergent_zero]
    have h1_lt_inv : (2 : ℝ) < 1 / γ := (lt_div_iff₀ hγ).mpr (by linarith)
    have hq2_ge2 : (2 : ℝ) ≤ q2 := by
      have hrec : q2 = (partialQuotient α 2 : ℝ) * q1 + q0 := by
        dsimp [q0, q1, q2]; exact_mod_cast den_convergent_succ_succ hirr 0
      have ha2 : (1 : ℝ) ≤ partialQuotient α 2 := by
        exact_mod_cast (partialQuotient_succ_eq_floor hirr 1).2
      nlinarith
    have hterm_lt1 : q0 * q1 / q2 ^ (τ + 1) < 1 := by
      rw [hq0, one_mul, div_lt_one (Real.rpow_pos_of_pos hqn2_pos _)]
      refine hqn1_lt_qn2.le.trans_lt ?_
      conv_lhs => rw [← Real.rpow_one q2]
      exact Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith)
    have hq1_eq1 : q1 / q0 ^ τ = q1 := by simp [hq0]
    by_cases hIoo : α ∈ Ioo (0 : ℝ) (1 / 2)
    · have hgc_le : γ ≤ gammaConv α τ 0 :=
        (mem_diophantineSet_iff_le_gammaVal.mp hα).2.trans (gammaVal_le α τ (α.convergent 0).pos)
      have hinv_le : (gammaConv α τ 0)⁻¹ ≤ 1 / γ := by rw [one_div]; exact inv_anti₀ hγ hgc_le
      rw [inv_gammaConv_eq hirr τ (Or.inr hIoo)] at hinv_le
      linarith
    · have hhalf_le : 1 / 2 ≤ α := not_lt.mp fun hlt ↦ hIoo ⟨hα.1.1, hlt⟩
      have hfl0 : ⌊α⌋ = 0 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith [hα.1.1],
        by push_cast; linarith [hα.1.2]⟩
      have hfr_ne : Int.fract α ≠ 0 := fun h0 ↦ hirr.ne_int ⌊α⌋ (sub_eq_zero.mp h0)
      have hden1 : q1 = (⌊(Int.fract α)⁻¹⌋ : ℝ) := by
        simp only [q1, Nat.zero_add]; rw [Real.den_convergent, first_den_eq (of_s_head hfr_ne)]
      have hfr_eq : Int.fract α = α := by simp [Int.fract, hfl0]
      have hinv_lt2 : (Int.fract α)⁻¹ < 2 := by
        rw [hfr_eq]
        have hne : (1 / 2 : ℝ) ≠ α := fun h ↦ hirr.ne_rat (1 / 2) (by push_cast; exact h.symm)
        exact (inv_lt_comm₀ hα.1.1 two_pos).mpr
          (by rw [← one_div]; exact lt_of_le_of_ne hhalf_le hne)
      have hfl1 : ⌊(Int.fract α)⁻¹⌋ = 1 := Int.floor_eq_iff.mpr ⟨by
        have h1 : (1 : ℝ) < (Int.fract α)⁻¹ := by rw [hfr_eq]; exact (one_lt_inv₀ hα.1.1).mpr hα.1.2
        push_cast; linarith, by push_cast; linarith⟩
      rw [hq1_eq1]; rw [hden1, hfl1, Int.cast_one, hq0] at hterm_lt1 ⊢; linarith
  · have hinv := inv_completeQuotient_le_sub_div hγ hα hn1
    change 1 / (a2 * q0 ^ (τ - 1)) ≤ 1 / γ - q1 / q0 ^ τ at hinv
    linarith

private lemma gap_sub_rem_iff_partialQuotient_gt {γ τ α rem : ℝ} (hγ : 0 < γ)
    (hα : α ∈ diophantineSet γ τ) {n : ℕ} (hn : Even n)
    (hD_pos : 0 < (1 / γ - ((α.convergent (n + 1)).den : ℝ) / ((α.convergent n).den : ℝ) ^ τ) -
      ((α.convergent n).den : ℝ) * ((α.convergent (n + 1)).den : ℝ) /
        ((α.convergent (n + 2)).den : ℝ) ^ (τ + 1) -
      ((α.convergent n).den : ℝ) * ((α.convergent (n + 1)).den : ℝ) / γ * rem) :
    ((α.convergent n).num : ℝ) / ((α.convergent n).den : ℝ) +
        γ / ((α.convergent n).den : ℝ) ^ (τ + 1) <
      ((α.convergent (n + 2)).num : ℝ) / ((α.convergent (n + 2)).den : ℝ) -
        γ / ((α.convergent (n + 2)).den : ℝ) ^ (τ + 1) - rem ↔
      (partialQuotient α (n + 2) : ℝ) >
        ((α.convergent n).den : ℝ) / (γ * ((α.convergent (n + 1)).den : ℝ)) *
          (1 / ((1 / γ - ((α.convergent (n + 1)).den : ℝ) / ((α.convergent n).den : ℝ) ^ τ) -
            ((α.convergent n).den : ℝ) * ((α.convergent (n + 1)).den : ℝ) /
              ((α.convergent (n + 2)).den : ℝ) ^ (τ + 1) -
            ((α.convergent n).den : ℝ) * ((α.convergent (n + 1)).den : ℝ) / γ * rem)) -
          ((α.convergent n).den : ℝ) / ((α.convergent (n + 1)).den : ℝ) := by
  have hirr : Irrational α := irrational_of_mem_diophantineSet hγ hα
  set q0 : ℝ := ((α.convergent n).den : ℝ)
  set q1 : ℝ := ((α.convergent (n + 1)).den : ℝ)
  set q2 : ℝ := ((α.convergent (n + 2)).den : ℝ)
  have hqn_pos : 0 < q0 := den_pos_real α n
  have hqn1_pos : 0 < q1 := den_pos_real α (n + 1)
  have hqn2_pos : 0 < q2 := den_pos_real α (n + 2)
  set D := (1 / γ - q1 / q0 ^ τ) - q0 * q1 / q2 ^ (τ + 1) - q0 * q1 / γ * rem
  have htel : ((α.convergent (n + 2)).num : ℝ) / q2 - ((α.convergent n).num : ℝ) / q0 =
      1 / (q0 * q1) - 1 / (q1 * q2) := convergent_sub_convergent_succ_succ_of_even hirr hn
  have hqn_rpow : q0 ^ (τ + 1) = q0 * q0 ^ τ := by
    rw [add_comm τ 1, Real.rpow_add hqn_pos, Real.rpow_one]
  have hrec : q2 = (partialQuotient α (n + 2) : ℝ) * q1 + q0 := by
    dsimp [q0, q1, q2]; exact_mod_cast den_convergent_succ_succ hirr n
  have hstep1 :
      ((α.convergent n).num : ℝ) / q0 + γ / q0 ^ (τ + 1) <
      ((α.convergent (n + 2)).num : ℝ) / q2 - γ / q2 ^ (τ + 1) - rem ↔
      1 / q2 < (γ / q0) * D := by
    have hid : q0 * ((γ / q0) * D - 1 / q2) =
        q0 * q1 * ((((α.convergent (n + 2)).num : ℝ) / q2 - γ / q2 ^ (τ + 1) - rem) -
          (((α.convergent n).num : ℝ) / q0 + γ / q0 ^ (τ + 1))) := by
      have h1 : (((α.convergent (n + 2)).num : ℝ) / q2 - γ / q2 ^ (τ + 1) - rem) -
          (((α.convergent n).num : ℝ) / q0 + γ / q0 ^ (τ + 1)) =
          (1 / (q0 * q1) - 1 / (q1 * q2)) - γ / q2 ^ (τ + 1) - rem - γ / q0 ^ (τ + 1) := by
        linarith
      rw [h1, hqn_rpow]
      dsimp [D]
      field_simp [hqn_pos.ne', hqn1_pos.ne', hqn2_pos.ne', hγ.ne',
        (Real.rpow_pos_of_pos hqn_pos τ).ne', (Real.rpow_pos_of_pos hqn2_pos (τ + 1)).ne']
      ring
    constructor
    · intro hlt
      have hpos : 0 < q0 * ((γ / q0) * D - 1 / q2) := by
        rw [hid]; exact mul_pos (mul_pos hqn_pos hqn1_pos) (sub_pos.mpr hlt)
      linarith [pos_of_mul_pos_right hpos hqn_pos.le]
    · intro hlt
      have hpos : 0 < q0 * q1 * ((((α.convergent (n + 2)).num : ℝ) / q2 - γ / q2 ^ (τ + 1) - rem) -
          (((α.convergent n).num : ℝ) / q0 + γ / q0 ^ (τ + 1))) := by
        rw [← hid]; exact mul_pos hqn_pos (sub_pos.mpr hlt)
      linarith [pos_of_mul_pos_right hpos (mul_pos hqn_pos hqn1_pos).le]
  have hstep2 : 1 / q2 < (γ / q0) * D ↔ q0 / γ * (1 / D) < q2 := by
    rw [one_div, inv_lt_comm₀ hqn2_pos (mul_pos (div_pos hγ hqn_pos) hD_pos)]
    have hinv_eq : ((γ / q0) * D)⁻¹ = q0 / γ * (1 / D) := by
      field_simp [hqn_pos.ne', hγ.ne', hD_pos.ne']
    rw [hinv_eq]
  rw [hstep1, hstep2, gt_iff_lt, sub_lt_iff_lt_add, hrec]
  have hdiv_eq : q0 / (γ * q1) * (1 / D) = (q0 / γ * (1 / D)) / q1 := by ring
  rw [hdiv_eq, div_lt_iff₀ hqn1_pos]
  have hrhs_eq : ((partialQuotient α (n + 2) : ℝ) + q0 / q1) * q1 =
      (partialQuotient α (n + 2) : ℝ) * q1 + q0 := by
    field_simp [hqn1_pos.ne']
  rw [hrhs_eq]

/-- **Lemma 4**: for $\tau > 1$, $\gamma > 0$, $\alpha \in D_{\gamma, \tau}$, and
even $n \in \mathbb{N}_0$, the adjacent even convergent Diophantine intervals are disjoint if and
only if
$$a_{n+2} > \frac{q_n}{\gamma q_{n+1}} \cdot
\frac{1}{\left(\frac{1}{\gamma} - \frac{q_{n+1}}{q_n^\tau}\right) -
\frac{q_n q_{n+1}}{q_{n+2}^{\tau+1}}} - \frac{q_n}{q_{n+1}}.$$ -/
theorem lemma4_gap_iff_partial_quotient {γ τ α : ℝ} (hτ : 1 < τ) (hγ : 0 < γ)
    (hα : α ∈ diophantineSet γ τ) {n : ℕ} (hn : Even n) :
    ((α.convergent n).num : ℝ) / ((α.convergent n).den : ℝ) +
        γ / ((α.convergent n).den : ℝ) ^ (τ + 1) <
      ((α.convergent (n + 2)).num : ℝ) / ((α.convergent (n + 2)).den : ℝ) -
        γ / ((α.convergent (n + 2)).den : ℝ) ^ (τ + 1) ↔
      (partialQuotient α (n + 2) : ℝ) >
        ((α.convergent n).den : ℝ) / (γ * ((α.convergent (n + 1)).den : ℝ)) *
          (1 / ((1 / γ - ((α.convergent (n + 1)).den : ℝ) / ((α.convergent n).den : ℝ) ^ τ) -
            ((α.convergent n).den : ℝ) * ((α.convergent (n + 1)).den : ℝ) /
              ((α.convergent (n + 2)).den : ℝ) ^ (τ + 1))) -
          ((α.convergent n).den : ℝ) / ((α.convergent (n + 1)).den : ℝ) := by
  have hD := lemma4_denom_pos hτ hγ hα n
  simpa only [mul_zero, sub_zero] using
    gap_sub_rem_iff_partialQuotient_gt (rem := 0) hγ hα hn
      (by simpa only [mul_zero, sub_zero] using hD)

/-! ### Lemma 5: Almost-everywhere Diophantine approximation of $1/\gamma$ at exponent $\tau$ -/

private lemma volume_inv_sub_rat_rpow_lt_le {τ a δ : ℝ} (ha0 : 0 < a) (p : ℤ) (q : ℕ) :
    volume {γ ∈ Ico a (1 / 2) | |1 / γ - (p : ℝ) / (q : ℝ) ^ τ| < δ} ≤ ENNReal.ofReal δ := by
  set A := {γ ∈ Ico a (1 / 2) | |1 / γ - (p : ℝ) / (q : ℝ) ^ τ| < δ}
  rcases Set.eq_empty_or_nonempty A with hemp | ⟨γ₀, hγ₀⟩
  · simp [hemp]
  · have hsub : A ⊆ Icc (γ₀ - δ / 2) (γ₀ + δ / 2) := by
      intro γ hγ
      have hγ_pos : 0 < γ := ha0.trans_le hγ.1.1
      have hγ₀_pos : 0 < γ₀ := ha0.trans_le hγ₀.1.1
      have hdiff_inv : |1 / γ - 1 / γ₀| < 2 * δ := by
        calc |1 / γ - 1 / γ₀|
            = |(1 / γ - (p : ℝ) / (q : ℝ) ^ τ) - (1 / γ₀ - (p : ℝ) / (q : ℝ) ^ τ)| := by ring_nf
          _ ≤ |1 / γ - (p : ℝ) / (q : ℝ) ^ τ| + |1 / γ₀ - (p : ℝ) / (q : ℝ) ^ τ| := abs_sub _ _
          _ < δ + δ := add_lt_add hγ.2 hγ₀.2
          _ = 2 * δ := by ring
      have hprod : γ * γ₀ ≤ 1 / 4 := by nlinarith [hγ.1.2, hγ₀.1.2]
      have habs : |γ - γ₀| ≤ δ / 2 := by
        have hid : |γ - γ₀| = γ * γ₀ * |1 / γ - 1 / γ₀| := by
          have heq : γ - γ₀ = -(γ * γ₀ * (1 / γ - 1 / γ₀)) := by
            field_simp [hγ_pos.ne', hγ₀_pos.ne']; ring
          rw [heq, abs_neg, abs_mul, abs_of_pos (mul_pos hγ_pos hγ₀_pos)]
        rw [hid]; nlinarith [abs_nonneg (1 / γ - 1 / γ₀)]
      exact ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩
    refine (measure_mono hsub).trans ?_
    rw [Real.volume_Icc, show (γ₀ + δ / 2) - (γ₀ - δ / 2) = δ by ring]

private lemma volume_bad_slice_le {τ a ε C : ℝ} (hτ : 1 < τ) (ha0 : 0 < a) (hε : 0 < ε)
    (hC0 : 0 < C) (hC1 : C < 1) :
    volume {γ ∈ Ico a (1 / 2) | ∃ (p : ℤ) (q : ℕ), 1 ≤ q ∧
      |1 / γ - (p : ℝ) / (q : ℝ) ^ τ| < C / (q : ℝ) ^ (τ + 1 + ε)} ≤
      ENNReal.ofReal ((1 / a + 2) * C * ∑' q : ℕ, (1 : ℝ) / (q : ℝ) ^ (1 + ε)) := by
  set M : ℕ → ℤ := fun q ↦ ⌊(1 / a + 2) * (q : ℝ) ^ τ⌋
  set S : ℕ → ℤ → Set ℝ := fun q p ↦
    {γ ∈ Ico a (1 / 2) | |1 / γ - (p : ℝ) / (q : ℝ) ^ τ| < C / (q : ℝ) ^ (τ + 1 + ε)}
  have hsub : {γ ∈ Ico a (1 / 2) | ∃ (p : ℤ) (q : ℕ), 1 ≤ q ∧
      |1 / γ - (p : ℝ) / (q : ℝ) ^ τ| < C / (q : ℝ) ^ (τ + 1 + ε)} ⊆
      ⋃ (q : ℕ), ⋃ (_ : 1 ≤ q), ⋃ p ∈ Finset.Icc 1 (M q), S q p := by
    rintro γ ⟨hγI, p, q, hq, hlt⟩
    simp only [mem_iUnion, exists_prop, Finset.mem_Icc]
    have hq_ge1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hq_pos : (0 : ℝ) < q := by linarith
    have hq_tau_pos : (0 : ℝ) < (q : ℝ) ^ τ := Real.rpow_pos_of_pos hq_pos τ
    have hq_exp_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ (τ + 1 + ε) := Real.one_le_rpow hq_ge1 (by linarith)
    have hbound1 : C / (q : ℝ) ^ (τ + 1 + ε) < 1 := by rw [div_lt_one (by linarith)]; linarith
    have hinv_gt2 : (2 : ℝ) < 1 / γ := (lt_div_iff₀ (ha0.trans_le hγI.1)).mpr (by linarith [hγI.2])
    have hinv_le : 1 / γ ≤ 1 / a := one_div_le_one_div_of_le ha0 hγI.1
    have habs_lt1 : |1 / γ - (p : ℝ) / (q : ℝ) ^ τ| < 1 := hlt.trans hbound1
    have hp_div_gt : (1 : ℝ) < (p : ℝ) / (q : ℝ) ^ τ := by linarith [(abs_lt.mp habs_lt1).2]
    have hp_div_lt : (p : ℝ) / (q : ℝ) ^ τ < 1 / a + 2 := by linarith [(abs_lt.mp habs_lt1).1]
    have hp_gt0 : (0 : ℝ) < p := by linarith [(lt_div_iff₀ hq_tau_pos).mp hp_div_gt]
    have hp_ge1 : 1 ≤ p := by
      have : (0 : ℤ) < p := by exact_mod_cast hp_gt0
      omega
    exact ⟨q, hq, p, ⟨hp_ge1, Int.le_floor.mpr ((div_lt_iff₀ hq_tau_pos).mp hp_div_lt).le⟩,
      hγI, hlt⟩
  have hsum_able : Summable (fun q : ℕ ↦ (1 : ℝ) / (q : ℝ) ^ (1 + ε)) :=
    Real.summable_one_div_nat_rpow.mpr (by linarith)
  have hterm_le : ∀ q : ℕ,
      volume (⋃ (_ : 1 ≤ q), ⋃ p ∈ Finset.Icc 1 (M q), S q p) ≤
        ENNReal.ofReal ((1 / a + 2) * C * ((1 : ℝ) / (q : ℝ) ^ (1 + ε))) := by
    intro q
    by_cases hq : 1 ≤ q
    · have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
      have hδ_pos : 0 < C / (q : ℝ) ^ (τ + 1 + ε) := div_pos hC0 (Real.rpow_pos_of_pos hq_pos _)
      have hcard_le : ((Finset.Icc 1 (M q)).card : ℝ) ≤ (1 / a + 2) * (q : ℝ) ^ τ := by
        rw [Int.card_Icc, add_sub_cancel_right]
        have htoNat : ((M q).toNat : ℝ) = (M q : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by positivity))
        rw [htoNat]; exact Int.floor_le _
      have hunion : volume (⋃ (_ : 1 ≤ q), ⋃ p ∈ Finset.Icc 1 (M q), S q p) ≤
          ∑ p ∈ Finset.Icc 1 (M q), ENNReal.ofReal (C / (q : ℝ) ^ (τ + 1 + ε)) := by
        simp only [hq, iUnion_true]
        exact (measure_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum fun p _ ↦ volume_inv_sub_rat_rpow_lt_le ha0 p q)
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hunion
      refine hunion.trans (ENNReal.ofReal_le_ofReal ?_)
      have hpow_eq : (q : ℝ) ^ (τ + 1 + ε) = (q : ℝ) ^ τ * (q : ℝ) ^ (1 + ε) := by
        rw [show τ + 1 + ε = τ + (1 + ε) by ring, Real.rpow_add hq_pos]
      have hprod_eq : (1 / a + 2) * (q : ℝ) ^ τ * (C / (q : ℝ) ^ (τ + 1 + ε)) =
          (1 / a + 2) * C * ((1 : ℝ) / (q : ℝ) ^ (1 + ε)) := by
        rw [hpow_eq]; field_simp [(Real.rpow_pos_of_pos hq_pos τ).ne',
          (Real.rpow_pos_of_pos hq_pos (1 + ε)).ne']
      rw [← hprod_eq]; exact mul_le_mul_of_nonneg_right hcard_le hδ_pos.le
    · simp [hq]
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
  refine (tsum_le_tsum hterm_le).trans ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun q : ℕ ↦ by positivity) (hsum_able.mul_left _),
    tsum_mul_left]

/-- **Lemma 5**: for $\tau > 1$ and almost every $\gamma \in (0, 1/2)$, for every
$\varepsilon > 0$ there exists $C > 0$ such that
$$\left|\frac{1}{\gamma} - \frac{p}{q^\tau}\right| \ge \frac{C}{q^{\tau + 1 + \varepsilon}}$$
for all $p \in \mathbb{Z}$ and $q \ge 1$. -/
theorem lemma5_ae_diophantine_inv_gamma {τ : ℝ} (hτ : 1 < τ) :
    ∀ᵐ γ ∂volume.restrict (Ioo (0 : ℝ) (1 / 2)),
      ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (p : ℤ) (q : ℕ), 1 ≤ q →
        C / (q : ℝ) ^ (τ + 1 + ε) ≤ |1 / γ - (p : ℝ) / (q : ℝ) ^ τ| := by
  rw [ae_restrict_iff' measurableSet_Ioo, ae_iff]
  let aSeq : ℕ → ℝ := fun r ↦ 1 / (r + 3 : ℝ)
  let epsSeq : ℕ → ℝ := fun m ↦ 1 / (m + 1 : ℝ)
  let badSet : ℕ → ℕ → ℕ → Set ℝ := fun r m k ↦
    {γ ∈ Ico (aSeq r) (1 / 2) | ∃ (p : ℤ) (q : ℕ), 1 ≤ q ∧
      |1 / γ - (p : ℝ) / (q : ℝ) ^ τ| < (1 / (k + 2 : ℝ)) / (q : ℝ) ^ (τ + 1 + epsSeq m)}
  have hbad_null : ∀ r m : ℕ, volume (⋂ k : ℕ, badSet r m k) = 0 := by
    intro r m
    have ha0 : 0 < aSeq r := by dsimp [aSeq]; positivity
    have hε : 0 < epsSeq m := by dsimp [epsSeq]; positivity
    set S_sum := ∑' q : ℕ, (1 : ℝ) / (q : ℝ) ^ (1 + epsSeq m)
    have htend : Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((1 / aSeq r + 2) * (1 / (k + 2 : ℝ)) * S_sum))
        atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]; refine ENNReal.tendsto_ofReal ?_
      have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k + 2 : ℝ)) atTop (𝓝 0) := by
        refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
          fun k ↦ ?_
        dsimp; push_cast; ring
      simpa using (tendsto_const_nhds.mul h0).mul tendsto_const_nhds
    refine le_antisymm
      (le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun k ↦ ?_)
      (zero_le (a := volume (⋂ k : ℕ, badSet r m k)))
    refine (measure_mono (iInter_subset _ k)).trans ?_
    exact volume_bad_slice_le hτ ha0 hε (by positivity)
      ((div_lt_one (by positivity)).mpr (by linarith [show (0 : ℝ) ≤ k by positivity]))
  have hsub_all : {γ : ℝ | ¬ (γ ∈ Ioo (0 : ℝ) (1 / 2) →
      ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (p : ℤ) (q : ℕ), 1 ≤ q →
        C / (q : ℝ) ^ (τ + 1 + ε) ≤ |1 / γ - (p : ℝ) / (q : ℝ) ^ τ|)} ⊆
      ⋃ (r : ℕ), ⋃ (m : ℕ), ⋂ (k : ℕ), badSet r m k := by
    intro γ hγ
    simp only [not_imp, not_forall, not_exists, not_and, not_le, mem_ofPred_eq] at hγ
    rcases hγ with ⟨hγI, ε, hε, hfail⟩
    obtain ⟨r, hr⟩ := exists_nat_gt (1 / γ)
    have ha_le : aSeq r ≤ γ := by
      dsimp [aSeq]; rw [div_le_iff₀ (by positivity)]
      have h1 : 1 < γ * (r : ℝ) := (div_lt_iff₀' hγI.1).mp hr; linarith [hγI.1]
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
    have heps_le : epsSeq m ≤ ε := by
      dsimp [epsSeq]; rw [div_le_iff₀ (by positivity)]
      have h1 : 1 < ε * (m : ℝ) := (div_lt_iff₀' hε).mp hm; linarith [hε]
    simp only [mem_iUnion, mem_iInter]
    refine ⟨r, m, fun k ↦ ⟨⟨ha_le, hγI.2⟩, ?_⟩⟩
    obtain ⟨p, q, hq, hlt⟩ := hfail (1 / (k + 2 : ℝ)) (by positivity)
    refine ⟨p, q, hq, hlt.trans_le ?_⟩
    have hq_ge1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    exact div_le_div_of_nonneg_left (by positivity)
      (Real.rpow_pos_of_pos (by linarith) _)
      (Real.rpow_le_rpow_of_exponent_le hq_ge1 (by linarith))
  exact measure_mono_null hsub_all (measure_iUnion_null fun r ↦ measure_iUnion_null (hbad_null r))

/-! ### Lemma 6 and Remark 1: Strong gap equivalence and asymptotic behavior -/

/-- For irrational $\alpha$ and any threshold $M \in \mathbb{R}$, eventually
$M \le q_n(\alpha)$. -/
theorem eventually_le_den_convergent {α : ℝ} (hα : Irrational α) (M : ℝ) :
    ∀ᶠ n in atTop, M ≤ ((α.convergent n).den : ℝ) := by
  obtain ⟨K, hK⟩ := exists_nat_ge M
  exact ((Real.tendsto_den_convergent hα).eventually_ge_atTop K).mono
    fun n hn ↦ hK.trans (by exact_mod_cast hn)

/-- **Lemma 6 (denominator positivity)**: for $\tau > 3$, $\gamma > 0$,
$\alpha \in D_{\gamma, \tau}$, eventually
$$\left(\frac{1}{\gamma} - \frac{q_{n+1}}{q_n^\tau}\right) -
\frac{q_n q_{n+1}}{q_{n+2}^{\tau+1}} - \frac{2 q_n q_{n+1}}{q_{n+2}^{\tau-1}} > 0.$$ -/
theorem lemma6_denom_pos_eventually {γ τ α : ℝ} (hτ : 3 < τ) (hγ : 0 < γ)
    (hα : α ∈ diophantineSet γ τ) :
    ∀ᶠ n in atTop,
      0 < (1 / γ - ((α.convergent (n + 1)).den : ℝ) / ((α.convergent n).den : ℝ) ^ τ) -
        ((α.convergent n).den : ℝ) * ((α.convergent (n + 1)).den : ℝ) /
          ((α.convergent (n + 2)).den : ℝ) ^ (τ + 1) -
        2 * ((α.convergent n).den : ℝ) * ((α.convergent (n + 1)).den : ℝ) /
          ((α.convergent (n + 2)).den : ℝ) ^ (τ - 1) := by
  have hirr : Irrational α := irrational_of_mem_diophantineSet hγ hα
  have hB1 : ∀ᶠ n in atTop, (6 * (2 * γ) ^ (τ - 2)) ^ (1 / (τ * (τ - 2) - τ)) ≤
      ((α.convergent n).den : ℝ) :=
    eventually_le_den_convergent hirr _
  have hB2 : ∀ᶠ n in atTop, (6 * γ) ^ (1 / (τ - 3)) ≤ ((α.convergent (n + 2)).den : ℝ) :=
    (tendsto_add_atTop_nat 2).eventually (eventually_le_den_convergent hirr _)
  filter_upwards [eventually_ge_atTop 1, hB1, hB2] with n hn1 hqn_big hqn2_big
  set q0 : ℝ := ((α.convergent n).den : ℝ)
  set q1 : ℝ := ((α.convergent (n + 1)).den : ℝ)
  set q2 : ℝ := ((α.convergent (n + 2)).den : ℝ)
  set a2 : ℝ := completeQuotient α (n + 2)
  have hqn_ge1 : 1 ≤ q0 := one_le_den_real α n
  have hqn1_ge1 : 1 ≤ q1 := one_le_den_real α (n + 1)
  have hqn_pos : 0 < q0 := by linarith
  have hqn1_pos : 0 < q1 := by linarith
  have hqn2_pos : 0 < q2 := den_pos_real α (n + 2)
  have hqn_lt_qn2 : q0 < q2 := (den_le_succ_real α n).trans_lt (den_lt_succ_succ_real hirr n)
  have hqn1_lt_qn2 : q1 < q2 := den_lt_succ_succ_real hirr n
  have hqn2_ge1 : 1 ≤ q2 := by linarith
  have herr_le : q0 * q1 / q2 ^ (τ + 1) + 2 * q0 * q1 / q2 ^ (τ - 1) ≤
      3 * q0 * q1 / q2 ^ (τ - 1) := by
    have hpow_le : q2 ^ (τ - 1) ≤ q2 ^ (τ + 1) :=
      Real.rpow_le_rpow_of_exponent_le hqn2_ge1 (by linarith)
    have hdiv_le : q0 * q1 / q2 ^ (τ + 1) ≤ q0 * q1 / q2 ^ (τ - 1) :=
      div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hqn2_pos _) hpow_le
    linarith [show 3 * q0 * q1 / q2 ^ (τ - 1) =
        q0 * q1 / q2 ^ (τ - 1) + 2 * q0 * q1 / q2 ^ (τ - 1) by ring]
  by_cases hratio : q1 / q0 ^ τ ≤ 1 / (2 * γ)
  · have hleft : 1 / (2 * γ) ≤ 1 / γ - q1 / q0 ^ τ := by
      have hhalf : 1 / γ - 1 / (2 * γ) = 1 / (2 * γ) := by field_simp [hγ.ne']; ring
      linarith
    have hqn2_rpow : q2 ^ (τ - 1) = q2 * q2 * q2 ^ (τ - 3) := by
      conv_lhs => rw [show τ - 1 = 1 + 1 + (τ - 3) by ring]
      rw [Real.rpow_add hqn2_pos, Real.rpow_add hqn2_pos, Real.rpow_one]
    have hpow_ge : 6 * γ ≤ q2 ^ (τ - 3) := by
      have h1 := Real.rpow_le_rpow (by positivity) hqn2_big (by linarith : 0 ≤ τ - 3)
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith : τ - 3 ≠ 0),
        Real.rpow_one] at h1
    have hright : 3 * q0 * q1 / q2 ^ (τ - 1) < 1 / (2 * γ) := by
      rw [hqn2_rpow, div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
      have hmul1 : q0 * q1 < q2 * q2 := mul_lt_mul'' hqn_lt_qn2 hqn1_lt_qn2 hqn_pos.le hqn1_pos.le
      have hmul2 : 3 * (q0 * q1) * (2 * γ) < (q2 * q2) * (6 * γ) := by
        nlinarith [show 3 * (q0 * q1) * (2 * γ) = 6 * γ * (q0 * q1) by ring,
          show q2 * q2 * (6 * γ) = 6 * γ * (q2 * q2) by ring]
      nlinarith [mul_le_mul_of_nonneg_left hpow_ge (mul_pos hqn2_pos hqn2_pos).le]
    linarith
  · push Not at hratio
    have hcq_pos : 0 < a2 :=
      zero_lt_one.trans (exists_stream_completeQuotient hirr (n + 1)).choose_spec.2.2.2.2.2
    have hcq_lt_2a : a2 < 2 * (partialQuotient α (n + 2) : ℝ) := by
      have hpq := (partialQuotient_succ_eq_floor hirr (n + 1)).1
      have ha1 : (1 : ℝ) ≤ partialQuotient α (n + 2) :=
        by exact_mod_cast (partialQuotient_succ_eq_floor hirr (n + 1)).2
      have hlt_fl : a2 < (partialQuotient α (n + 2) : ℝ) + 1 := by
        rw [hpq]; exact Int.lt_floor_add_one _
      linarith
    have hqn2_gt_half : a2 * q1 / 2 < q2 := by
      have hrec : q2 = (partialQuotient α (n + 2) : ℝ) * q1 + q0 := by
        dsimp [q0, q1, q2]; exact_mod_cast den_convergent_succ_succ hirr n
      nlinarith [mul_lt_mul_of_pos_right hcq_lt_2a hqn1_pos]
    have hqn1_gt : q0 ^ τ / (2 * γ) < q1 := by
      have h := (lt_div_iff₀ (Real.rpow_pos_of_pos hqn_pos τ)).mp hratio
      linarith [show 1 / (2 * γ) * q0 ^ τ = q0 ^ τ / (2 * γ) by ring]
    have hexp_pos : 0 < τ * (τ - 2) - τ := by nlinarith
    have hqn_pow_ge : 6 * (2 * γ) ^ (τ - 2) ≤ q0 ^ (τ * (τ - 2) - τ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hqn_big hexp_pos.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hexp_pos.ne', Real.rpow_one] at h1
    have hqn1_rpow_gt : 6 * q0 ^ τ < q1 ^ (τ - 2) := by
      have h1 : (q0 ^ τ / (2 * γ)) ^ (τ - 2) < q1 ^ (τ - 2) :=
        Real.rpow_lt_rpow (by positivity) hqn1_gt (by linarith)
      rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul hqn_pos.le,
        div_lt_iff₀ (Real.rpow_pos_of_pos (by positivity) (τ - 2))] at h1
      have hsplit : q0 ^ (τ * (τ - 2)) = q0 ^ τ * q0 ^ (τ * (τ - 2) - τ) := by
        conv_lhs => rw [show τ * (τ - 2) = τ + (τ * (τ - 2) - τ) by ring]
        rw [Real.rpow_add hqn_pos]
      rw [hsplit] at h1
      have hmul := mul_le_mul_of_nonneg_left hqn_pow_ge (Real.rpow_pos_of_pos hqn_pos τ).le
      have h_eq1 : q0 ^ τ * (6 * (2 * γ) ^ (τ - 2)) = (6 * q0 ^ τ) * (2 * γ) ^ (τ - 2) := by ring
      have hlt_prod : (6 * q0 ^ τ) * (2 * γ) ^ (τ - 2) < q1 ^ (τ - 2) * (2 * γ) ^ (τ - 2) := by
        linarith
      exact (mul_lt_mul_iff_left₀ (Real.rpow_pos_of_pos (by positivity) (τ - 2))).mp hlt_prod
    have hright : 3 * q0 * q1 / q2 ^ (τ - 1) < 1 / (a2 * q0 ^ (τ - 1)) := by
      rw [div_lt_div_iff₀ (Real.rpow_pos_of_pos hqn2_pos _)
        (mul_pos hcq_pos (Real.rpow_pos_of_pos hqn_pos _)), one_mul]
      have hqn2_rpow : q2 ^ (τ - 1) = q2 * q2 ^ (τ - 2) := by
        conv_lhs => rw [show τ - 1 = 1 + (τ - 2) by ring]
        rw [Real.rpow_add hqn2_pos, Real.rpow_one]
      have hqn_rpow : q0 ^ τ = q0 * q0 ^ (τ - 1) := by
        conv_lhs => rw [show τ = 1 + (τ - 1) by ring]
        rw [Real.rpow_add hqn_pos, Real.rpow_one]
      have hpow12 : q1 ^ (τ - 2) < q2 ^ (τ - 2) :=
        Real.rpow_lt_rpow hqn1_pos.le hqn1_lt_qn2 (by linarith)
      have hprod_lt : (a2 * q1 / 2) * (6 * q0 ^ τ) < q2 * q2 ^ (τ - 2) :=
        mul_lt_mul'' hqn2_gt_half (hqn1_rpow_gt.trans hpow12) (by positivity) (by positivity)
      rw [hqn2_rpow]
      have h_eq : (a2 * q1 / 2) * (6 * q0 ^ τ) = 3 * q0 * q1 * (a2 * q0 ^ (τ - 1)) := by
        rw [hqn_rpow]; ring
      linarith
    have hinv := inv_completeQuotient_le_sub_div hγ hα hn1
    change 1 / (a2 * q0 ^ (τ - 1)) ≤ 1 / γ - q1 / q0 ^ τ at hinv
    linarith

/-- Algebraic equivalence in Lemma 6 whenever the strong-gap denominator is positive. -/
theorem lemma6_strong_gap_iff_of_denom_pos {γ τ α : ℝ} (hγ : 0 < γ)
    (hα : α ∈ diophantineSet γ τ) {n : ℕ} (hn : Even n)
    (hD_pos : 0 < (1 / γ - ((α.convergent (n + 1)).den : ℝ) / ((α.convergent n).den : ℝ) ^ τ) -
      ((α.convergent n).den : ℝ) * ((α.convergent (n + 1)).den : ℝ) /
        ((α.convergent (n + 2)).den : ℝ) ^ (τ + 1) -
      2 * ((α.convergent n).den : ℝ) * ((α.convergent (n + 1)).den : ℝ) /
        ((α.convergent (n + 2)).den : ℝ) ^ (τ - 1)) :
    ((α.convergent n).num : ℝ) / ((α.convergent n).den : ℝ) +
        γ / ((α.convergent n).den : ℝ) ^ (τ + 1) <
      ((α.convergent (n + 2)).num : ℝ) / ((α.convergent (n + 2)).den : ℝ) -
        γ / ((α.convergent (n + 2)).den : ℝ) ^ (τ + 1) -
        2 * γ / ((α.convergent (n + 2)).den : ℝ) ^ (τ - 1) ↔
      (partialQuotient α (n + 2) : ℝ) >
        ((α.convergent n).den : ℝ) / (γ * ((α.convergent (n + 1)).den : ℝ)) *
          (1 / ((1 / γ - ((α.convergent (n + 1)).den : ℝ) / ((α.convergent n).den : ℝ) ^ τ) -
            ((α.convergent n).den : ℝ) * ((α.convergent (n + 1)).den : ℝ) /
              ((α.convergent (n + 2)).den : ℝ) ^ (τ + 1) -
            2 * ((α.convergent n).den : ℝ) * ((α.convergent (n + 1)).den : ℝ) /
              ((α.convergent (n + 2)).den : ℝ) ^ (τ - 1))) -
          ((α.convergent n).den : ℝ) / ((α.convergent (n + 1)).den : ℝ) := by
  have hmul : ((α.convergent n).den : ℝ) * ((α.convergent (n + 1)).den : ℝ) / γ *
      (2 * γ / ((α.convergent (n + 2)).den : ℝ) ^ (τ - 1)) =
      2 * ((α.convergent n).den : ℝ) * ((α.convergent (n + 1)).den : ℝ) /
        ((α.convergent (n + 2)).den : ℝ) ^ (τ - 1) := by
    field_simp [hγ.ne']
  have hD' : 0 < (1 / γ - ((α.convergent (n + 1)).den : ℝ) / ((α.convergent n).den : ℝ) ^ τ) -
      ((α.convergent n).den : ℝ) * ((α.convergent (n + 1)).den : ℝ) /
        ((α.convergent (n + 2)).den : ℝ) ^ (τ + 1) -
      ((α.convergent n).den : ℝ) * ((α.convergent (n + 1)).den : ℝ) / γ *
        (2 * γ / ((α.convergent (n + 2)).den : ℝ) ^ (τ - 1)) := by
    rw [hmul]; exact hD_pos
  have heq := gap_sub_rem_iff_partialQuotient_gt
    (rem := 2 * γ / ((α.convergent (n + 2)).den : ℝ) ^ (τ - 1)) hγ hα hn hD'
  rwa [hmul] at heq

/-- **Lemma 6**: for $\tau > 3$, $\gamma > 0$, $\alpha \in D_{\gamma, \tau}$, there
exists $N \in \mathbb{N}$ such that for all even $n > N$, the denominator is positive and the
strong gap condition holds if and only if
$$a_{n+2} > \frac{q_n}{\gamma q_{n+1}} \cdot
\frac{1}{\left(\frac{1}{\gamma} - \frac{q_{n+1}}{q_n^\tau}\right) -
\frac{q_n q_{n+1}}{q_{n+2}^{\tau+1}} - \frac{2 q_n q_{n+1}}{q_{n+2}^{\tau-1}}} -
\frac{q_n}{q_{n+1}}.$$ -/
theorem lemma6_strong_gap_iff_partial_quotient {γ τ α : ℝ} (hτ : 3 < τ) (hγ : 0 < γ)
    (hα : α ∈ diophantineSet γ τ) :
    ∃ N : ℕ, ∀ n > N, Even n →
      (0 < (1 / γ - ((α.convergent (n + 1)).den : ℝ) / ((α.convergent n).den : ℝ) ^ τ) -
        ((α.convergent n).den : ℝ) * ((α.convergent (n + 1)).den : ℝ) /
          ((α.convergent (n + 2)).den : ℝ) ^ (τ + 1) -
        2 * ((α.convergent n).den : ℝ) * ((α.convergent (n + 1)).den : ℝ) /
          ((α.convergent (n + 2)).den : ℝ) ^ (τ - 1)) ∧
      (((α.convergent n).num : ℝ) / ((α.convergent n).den : ℝ) +
          γ / ((α.convergent n).den : ℝ) ^ (τ + 1) <
        ((α.convergent (n + 2)).num : ℝ) / ((α.convergent (n + 2)).den : ℝ) -
          γ / ((α.convergent (n + 2)).den : ℝ) ^ (τ + 1) -
          2 * γ / ((α.convergent (n + 2)).den : ℝ) ^ (τ - 1) ↔
        (partialQuotient α (n + 2) : ℝ) >
          ((α.convergent n).den : ℝ) / (γ * ((α.convergent (n + 1)).den : ℝ)) *
            (1 / ((1 / γ - ((α.convergent (n + 1)).den : ℝ) / ((α.convergent n).den : ℝ) ^ τ) -
              ((α.convergent n).den : ℝ) * ((α.convergent (n + 1)).den : ℝ) /
                ((α.convergent (n + 2)).den : ℝ) ^ (τ + 1) -
              2 * ((α.convergent n).den : ℝ) * ((α.convergent (n + 1)).den : ℝ) /
                ((α.convergent (n + 2)).den : ℝ) ^ (τ - 1))) -
            ((α.convergent n).den : ℝ) / ((α.convergent (n + 1)).den : ℝ)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (lemma6_denom_pos_eventually hτ hγ hα)
  refine ⟨N, fun n hn hev ↦ ?_⟩
  have hD := hN n hn.le
  exact ⟨hD, lemma6_strong_gap_iff_of_denom_pos hγ hα hev hD⟩

/-- **Remark 1 (quantitative sufficient condition)**: for $\tau > 3$, $\gamma > 0$,
$\alpha \in D_{\gamma, \tau}$, and any $c < 1/\gamma$, there exists $N_c \in \mathbb{N}$ such
that for every even $n > N_c$ satisfying $q_{n+1} / q_n^\tau \le c$, the strong gap inequality
holds at $n$. -/
theorem remark1_strong_gap_of_le_const {γ τ α c : ℝ} (hτ : 3 < τ) (hγ : 0 < γ)
    (hα : α ∈ diophantineSet γ τ) (hc : c < 1 / γ) :
    ∃ N : ℕ, ∀ n > N, Even n →
      ((α.convergent (n + 1)).den : ℝ) / ((α.convergent n).den : ℝ) ^ τ ≤ c →
      ((α.convergent n).num : ℝ) / ((α.convergent n).den : ℝ) +
          γ / ((α.convergent n).den : ℝ) ^ (τ + 1) <
        ((α.convergent (n + 2)).num : ℝ) / ((α.convergent (n + 2)).den : ℝ) -
          γ / ((α.convergent (n + 2)).den : ℝ) ^ (τ + 1) -
          2 * γ / ((α.convergent (n + 2)).den : ℝ) ^ (τ - 1) := by
  have hirr : Irrational α := irrational_of_mem_diophantineSet hγ hα
  set δ := 1 / γ - c
  have hδ : 0 < δ := sub_pos.mpr hc
  set η := min (1 / (8 * γ)) (δ / 2)
  have hη : 0 < η := lt_min (by positivity) (by linarith)
  have hB2 : ∀ᶠ n in atTop, (3 / η) ^ (1 / (τ - 3)) ≤ ((α.convergent (n + 2)).den : ℝ) :=
    (tendsto_add_atTop_nat 2).eventually (eventually_le_den_convergent hirr _)
  have hB0 : ∀ᶠ n in atTop, (8 / δ) ^ (1 / (τ - 1)) ≤ ((α.convergent n).den : ℝ) :=
    eventually_le_den_convergent hirr _
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((lemma6_denom_pos_eventually hτ hγ hα).and (hB2.and hB0))
  refine ⟨N₀, fun n hn hev hle ↦ ?_⟩
  obtain ⟨hD_pos, hqn2_big, hqn_big⟩ := hN₀ n hn.le
  rw [lemma6_strong_gap_iff_of_denom_pos hγ hα hev hD_pos]
  set q0 : ℝ := ((α.convergent n).den : ℝ)
  set q1 : ℝ := ((α.convergent (n + 1)).den : ℝ)
  set q2 : ℝ := ((α.convergent (n + 2)).den : ℝ)
  have hqn_ge1 : 1 ≤ q0 := one_le_den_real α n
  have hqn_pos : 0 < q0 := by linarith
  have hqn1_pos : 0 < q1 := den_pos_real α (n + 1)
  have hqn2_pos : 0 < q2 := den_pos_real α (n + 2)
  have hqn_le_qn1 : q0 ≤ q1 := den_le_succ_real α n
  have hqn1_lt_qn2 : q1 < q2 := den_lt_succ_succ_real hirr n
  have hqn_lt_qn2 : q0 < q2 := hqn_le_qn1.trans_lt hqn1_lt_qn2
  have ha2_ge1 : (1 : ℝ) ≤ partialQuotient α (n + 2) :=
    by exact_mod_cast (partialQuotient_succ_eq_floor hirr (n + 1)).2
  set E := q0 * q1 / q2 ^ (τ + 1) + 2 * q0 * q1 / q2 ^ (τ - 1)
  have hE_lt : E < η := by
    have hpow_le : q2 ^ (τ - 1) ≤ q2 ^ (τ + 1) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ q2) (by linarith)
    have hdiv_le : q0 * q1 / q2 ^ (τ + 1) ≤ q0 * q1 / q2 ^ (τ - 1) :=
      div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hqn2_pos _) hpow_le
    have hqn2_rpow : q2 ^ (τ - 1) = q2 * q2 * q2 ^ (τ - 3) := by
      conv_lhs => rw [show τ - 1 = 1 + 1 + (τ - 3) by ring]
      rw [Real.rpow_add hqn2_pos, Real.rpow_add hqn2_pos, Real.rpow_one]
    have hpow_ge : 3 / η ≤ q2 ^ (τ - 3) := by
      have h1 := Real.rpow_le_rpow (by positivity) hqn2_big (by linarith : 0 ≤ τ - 3)
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith : τ - 3 ≠ 0),
        Real.rpow_one] at h1
    have h3_lt : 3 * q0 * q1 / q2 ^ (τ - 1) < η := by
      rw [hqn2_rpow, div_lt_iff₀ (by positivity)]
      have hmul1 : q0 * q1 < q2 * q2 := mul_lt_mul'' hqn_lt_qn2 hqn1_lt_qn2 hqn_pos.le hqn1_pos.le
      have h3_eq : q2 * q2 * (3 / η) * η = 3 * (q2 * q2) := by field_simp [hη.ne']
      have hmul2 : q2 * q2 * (3 / η) * η ≤ q2 * q2 * q2 ^ (τ - 3) * η :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow_ge (mul_pos hqn2_pos hqn2_pos).le) hη.le
      linarith
    linarith [show E ≤ 3 * q0 * q1 / q2 ^ (τ - 1) by
      dsimp [E]; linarith [show 3 * q0 * q1 / q2 ^ (τ - 1) =
        q0 * q1 / q2 ^ (τ - 1) + 2 * q0 * q1 / q2 ^ (τ - 1) by ring]]
  set D := (1 / γ - q1 / q0 ^ τ) - q0 * q1 / q2 ^ (τ + 1) - 2 * q0 * q1 / q2 ^ (τ - 1)
  have hD_eq : D = 1 / γ - q1 / q0 ^ τ - E := by dsimp [D, E]; ring
  have hprod_gt : 1 / γ < D * (1 + q1 / q0) := by
    by_cases hsmall : q1 / q0 ^ τ ≤ 1 / (4 * γ)
    · have hD_ge : 5 / (8 * γ) < D := by
        have hη1 : η ≤ 1 / (8 * γ) := min_le_left _ _
        have h1 : 1 / γ - 1 / (4 * γ) - 1 / (8 * γ) = 5 / (8 * γ) := by field_simp [hγ.ne']; ring
        linarith
      have hfac_ge : (2 : ℝ) ≤ 1 + q1 / q0 := by linarith [(one_le_div hqn_pos).mpr hqn_le_qn1]
      have h54 : 1 / γ < 5 / (8 * γ) * 2 := by
        rw [div_lt_iff₀ hγ]
        have : 5 / (8 * γ) * 2 * γ = 5 / 4 := by field_simp [hγ.ne']; ring
        linarith
      nlinarith
    · push Not at hsmall
      have hD_gt : δ / 2 < D := by
        have hη2 : η ≤ δ / 2 := min_le_right _ _; dsimp [δ] at hD_eq ⊢; linarith
      have hqn_rpow : q0 ^ τ = q0 * q0 ^ (τ - 1) := by
        conv_lhs => rw [show τ = 1 + (τ - 1) by ring]; rw [Real.rpow_add hqn_pos, Real.rpow_one]
      have hpow_ge : 8 / δ ≤ q0 ^ (τ - 1) := by
        have h1 := Real.rpow_le_rpow (by positivity) hqn_big (by linarith : 0 ≤ τ - 1)
        rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith : τ - 1 ≠ 0),
          Real.rpow_one] at h1
      have hratio_gt : 2 / (γ * δ) < q1 / q0 := by
        have h1 : q0 ^ (τ - 1) / (4 * γ) < q1 / q0 := by
          rw [div_lt_div_iff₀ (by positivity) hqn_pos]
          have h2 := (lt_div_iff₀ (Real.rpow_pos_of_pos hqn_pos τ)).mp hsmall
          rw [hqn_rpow] at h2
          have h2' := mul_lt_mul_of_pos_right h2 (show (0 : ℝ) < 4 * γ by positivity)
          linarith [show 1 / (4 * γ) * (q0 * q0 ^ (τ - 1)) * (4 * γ) = q0 ^ (τ - 1) * q0 by
            field_simp [hγ.ne']]
        have h2 : 2 / (γ * δ) ≤ q0 ^ (τ - 1) / (4 * γ) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h3 := mul_le_mul_of_nonneg_left hpow_ge (show (0 : ℝ) ≤ γ * δ by positivity)
          have h4 : γ * δ * (8 / δ) = 8 * γ := by field_simp [hδ.ne']
          nlinarith [show γ * δ * q0 ^ (τ - 1) = q0 ^ (τ - 1) * (γ * δ) by ring]
        exact h2.trans_lt h1
      have h1_eq : δ / 2 * (2 / (γ * δ)) = 1 / γ := by field_simp [hγ.ne', hδ.ne']
      have hmul := mul_lt_mul'' hD_gt (by linarith : 2 / (γ * δ) < 1 + q1 / q0)
        (by positivity) (by positivity)
      linarith
  have hlt_one : q0 / (γ * q1) * (1 / D) - q0 / q1 < 1 := by
    rw [sub_lt_iff_lt_add, div_mul_eq_mul_div, div_lt_iff₀ (mul_pos hγ hqn1_pos)]
    have hid : q0 * (1 / D) * D = q0 := by field_simp [hD_pos.ne']
    have hid2 : (1 + q0 / q1) * (γ * q1) * D = γ * q0 * (D * (1 + q1 / q0)) := by
      field_simp [hqn1_pos.ne', hqn_pos.ne']; ring
    have hcmp : q0 < γ * q0 * (D * (1 + q1 / q0)) := by
      have hprod_mul := mul_lt_mul_of_pos_left hprod_gt (mul_pos hγ hqn_pos)
      have h1_eq : γ * q0 * (1 / γ) = q0 := by field_simp [hγ.ne']
      rwa [h1_eq] at hprod_mul
    by_contra hge; push Not at hge
    have hmul := mul_le_mul_of_nonneg_right hge hD_pos.le
    rw [hid, hid2] at hmul; linarith
  exact hlt_one.trans_le ha2_ge1

/-- **Remark 1 (sufficient $\limsup$ criterion)**: for $\tau > 3$, $\gamma > 0$, and
$\alpha \in D_{\gamma, \tau}$, if
$\limsup_{k \to \infty} \frac{q_{2k+1}}{q_{2k}^\tau} < \frac{1}{\gamma}$,
then the strong gap condition holds for all sufficiently large $k \in \mathbb{N}$. -/
theorem remark1_strong_gap_of_limsup_lt {γ τ α : ℝ} (hτ : 3 < τ) (hγ : 0 < γ)
    (hα : α ∈ diophantineSet γ τ)
    (hlim : Filter.limsup (fun k : ℕ ↦
      ((α.convergent (2 * k + 1)).den : ℝ) / ((α.convergent (2 * k)).den : ℝ) ^ τ) atTop <
        1 / γ) :
    ∀ᶠ k in atTop,
      ((α.convergent (2 * k)).num : ℝ) / ((α.convergent (2 * k)).den : ℝ) +
          γ / ((α.convergent (2 * k)).den : ℝ) ^ (τ + 1) <
        ((α.convergent (2 * k + 2)).num : ℝ) / ((α.convergent (2 * k + 2)).den : ℝ) -
          γ / ((α.convergent (2 * k + 2)).den : ℝ) ^ (τ + 1) -
          2 * γ / ((α.convergent (2 * k + 2)).den : ℝ) ^ (τ - 1) := by
  have hbdd : atTop.IsBoundedUnder (· ≤ ·) (fun k : ℕ ↦
      ((α.convergent (2 * k + 1)).den : ℝ) / ((α.convergent (2 * k)).den : ℝ) ^ τ) := by
    refine ⟨1 / γ, eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩⟩
    have hirr : Irrational α := irrational_of_mem_diophantineSet hγ hα
    have hcq_pos : 0 < completeQuotient α (2 * k + 2) :=
      zero_lt_one.trans (exists_stream_completeQuotient hirr (2 * k + 1)).choose_spec.2.2.2.2.2
    have hqn_pos : (0 : ℝ) < (α.convergent (2 * k)).den := den_pos_real α (2 * k)
    have hpos : 0 < 1 / (completeQuotient α (2 * k + 2) *
        ((α.convergent (2 * k)).den : ℝ) ^ (τ - 1)) := by positivity
    have hinv := inv_completeQuotient_le_sub_div hγ hα (by omega : 1 ≤ 2 * k)
    change 1 / (completeQuotient α (2 * k + 2) * ((α.convergent (2 * k)).den : ℝ) ^ (τ - 1)) ≤
      1 / γ - ((α.convergent (2 * k + 1)).den : ℝ) / ((α.convergent (2 * k)).den : ℝ) ^ τ at hinv
    exact sub_nonneg.mp (hpos.le.trans hinv)
  set c := (Filter.limsup (fun k : ℕ ↦
    ((α.convergent (2 * k + 1)).den : ℝ) / ((α.convergent (2 * k)).den : ℝ) ^ τ) atTop +
      1 / γ) / 2 with hc
  have hc_gt : Filter.limsup (fun k : ℕ ↦
      ((α.convergent (2 * k + 1)).den : ℝ) / ((α.convergent (2 * k)).den : ℝ) ^ τ) atTop < c := by
    rw [hc]; linarith
  have hc_lt : c < 1 / γ := by rw [hc]; linarith
  have hev_lt := eventually_lt_of_limsup_lt hc_gt hbdd
  obtain ⟨N, hN⟩ := remark1_strong_gap_of_le_const hτ hγ hα hc_lt
  filter_upwards [hev_lt, eventually_gt_atTop N] with k hk_lt hk_gt
  exact hN (2 * k) (by omega) (even_two_mul k) hk_lt.le

/-- **Remark 1 (asymptotic ratio along strong-gap failures)**: for $\tau > 3$, $\gamma > 0$, and
$\alpha \in D_{\gamma, \tau}$, if the strong gap inequality fails for infinitely many $k \in
\mathbb{N}$, then along those indices $k$ we have
$\frac{q_{2k+1}}{q_{2k}^\tau} \to \frac{1}{\gamma}$. -/
theorem remark1_tendsto_of_not_strong_gap {γ τ α : ℝ} (hτ : 3 < τ) (hγ : 0 < γ)
    (hα : α ∈ diophantineSet γ τ)
    (_hfreq : ∃ᶠ k in atTop,
      ¬ (((α.convergent (2 * k)).num : ℝ) / ((α.convergent (2 * k)).den : ℝ) +
          γ / ((α.convergent (2 * k)).den : ℝ) ^ (τ + 1) <
        ((α.convergent (2 * k + 2)).num : ℝ) / ((α.convergent (2 * k + 2)).den : ℝ) -
          γ / ((α.convergent (2 * k + 2)).den : ℝ) ^ (τ + 1) -
          2 * γ / ((α.convergent (2 * k + 2)).den : ℝ) ^ (τ - 1))) :
    Tendsto (fun k : ℕ ↦
        ((α.convergent (2 * k + 1)).den : ℝ) / ((α.convergent (2 * k)).den : ℝ) ^ τ)
      (atTop ⊓ 𝓟 {k : ℕ |
        ¬ (((α.convergent (2 * k)).num : ℝ) / ((α.convergent (2 * k)).den : ℝ) +
            γ / ((α.convergent (2 * k)).den : ℝ) ^ (τ + 1) <
          ((α.convergent (2 * k + 2)).num : ℝ) / ((α.convergent (2 * k + 2)).den : ℝ) -
            γ / ((α.convergent (2 * k + 2)).den : ℝ) ^ (τ + 1) -
            2 * γ / ((α.convergent (2 * k + 2)).den : ℝ) ^ (τ - 1))})
      (𝓝 (1 / γ)) := by
  have hirr : Irrational α := irrational_of_mem_diophantineSet hγ hα
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := remark1_strong_gap_of_le_const hτ hγ hα (show 1 / γ - ε / 2 < 1 / γ by linarith)
  rw [eventually_inf_principal]
  filter_upwards [eventually_gt_atTop (max N 1)] with k hk hnot
  have h1 : 1 ≤ 2 * k := by omega
  have hcq_pos : 0 < completeQuotient α (2 * k + 2) :=
    zero_lt_one.trans (exists_stream_completeQuotient hirr (2 * k + 1)).choose_spec.2.2.2.2.2
  have hqn_pos : (0 : ℝ) < (α.convergent (2 * k)).den := den_pos_real α (2 * k)
  have hpos : 0 < 1 / (completeQuotient α (2 * k + 2) *
      ((α.convergent (2 * k)).den : ℝ) ^ (τ - 1)) := by positivity
  have hupper : ((α.convergent (2 * k + 1)).den : ℝ) / ((α.convergent (2 * k)).den : ℝ) ^ τ <
      1 / γ := by
    linarith [inv_completeQuotient_le_sub_div hγ hα h1]
  have hlower : 1 / γ - ε / 2 <
      ((α.convergent (2 * k + 1)).den : ℝ) / ((α.convergent (2 * k)).den : ℝ) ^ τ := by
    by_contra hle; push Not at hle
    exact hnot (hN (2 * k) (by omega) (even_two_mul k) hle)
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **Remark 1 (denominator sandwich along strong-gap failures)**: for $\tau > 3$,
$0 < C_1 < \gamma < C_2 < 1/2$, and $\alpha \in D_{\gamma, \tau}$, there exists $N \in \mathbb{N}$
such that for all even $n > N$ where the strong gap fails,
$q_n^\tau / C_2 < q_{n+1} < q_n^\tau / C_1$. -/
theorem remark1_eventually_den_between_of_not_strong_gap {γ τ α C₁ C₂ : ℝ} (hτ : 3 < τ)
    (hC₁0 : 0 < C₁) (hC₁γ : C₁ < γ) (hγC₂ : γ < C₂) (hα : α ∈ diophantineSet γ τ) :
    ∃ N : ℕ, ∀ n > N, Even n →
      ¬ (((α.convergent n).num : ℝ) / ((α.convergent n).den : ℝ) +
          γ / ((α.convergent n).den : ℝ) ^ (τ + 1) <
        ((α.convergent (n + 2)).num : ℝ) / ((α.convergent (n + 2)).den : ℝ) -
          γ / ((α.convergent (n + 2)).den : ℝ) ^ (τ + 1) -
          2 * γ / ((α.convergent (n + 2)).den : ℝ) ^ (τ - 1)) →
      ((α.convergent n).den : ℝ) ^ τ / C₂ < ((α.convergent (n + 1)).den : ℝ) ∧
        ((α.convergent (n + 1)).den : ℝ) < ((α.convergent n).den : ℝ) ^ τ / C₁ := by
  have hγ : 0 < γ := hC₁0.trans hC₁γ
  have hC₂ : 0 < C₂ := hγ.trans hγC₂
  have hirr : Irrational α := irrational_of_mem_diophantineSet hγ hα
  obtain ⟨N, hN⟩ := remark1_strong_gap_of_le_const hτ hγ hα (one_div_lt_one_div_of_lt hγ hγC₂)
  refine ⟨max N 1, fun n hn hev hnot ↦ ?_⟩
  have hqn_pos : (0 : ℝ) < (α.convergent n).den := den_pos_real α n
  have hqnt_pos : (0 : ℝ) < ((α.convergent n).den : ℝ) ^ τ := Real.rpow_pos_of_pos hqn_pos τ
  have hcq_pos : 0 < completeQuotient α (n + 2) :=
    zero_lt_one.trans (exists_stream_completeQuotient hirr (n + 1)).choose_spec.2.2.2.2.2
  have hpos : 0 < 1 / (completeQuotient α (n + 2) * ((α.convergent n).den : ℝ) ^ (τ - 1)) := by
    positivity
  have hupper_ratio :
      ((α.convergent (n + 1)).den : ℝ) / ((α.convergent n).den : ℝ) ^ τ < 1 / γ := by
    linarith [inv_completeQuotient_le_sub_div hγ hα (by omega : 1 ≤ n)]
  have hlower_ratio : 1 / C₂ <
      ((α.convergent (n + 1)).den : ℝ) / ((α.convergent n).den : ℝ) ^ τ := by
    by_contra hle; push Not at hle
    exact hnot (hN n (by omega) hev hle)
  refine ⟨?_, ?_⟩
  · rw [div_lt_div_iff₀ hC₂ hqnt_pos] at hlower_ratio
    rw [div_lt_iff₀ hC₂]; linarith
  · have hlt_C1 : ((α.convergent (n + 1)).den : ℝ) / ((α.convergent n).den : ℝ) ^ τ < 1 / C₁ :=
      hupper_ratio.trans (one_div_lt_one_div_of_lt hC₁0 hC₁γ)
    rw [div_lt_div_iff₀ hqnt_pos hC₁0] at hlt_C1
    rw [lt_div_iff₀ hC₁0]; linarith

/-! ### Lemma 7: Almost-everywhere equivalence of weak and strong gap conditions -/

private noncomputable def weakGap (γ τ α : ℝ) (n : ℕ) : Prop :=
  ((α.convergent n).num : ℝ) / ((α.convergent n).den : ℝ) +
      γ / ((α.convergent n).den : ℝ) ^ (τ + 1) <
    ((α.convergent (n + 2)).num : ℝ) / ((α.convergent (n + 2)).den : ℝ) -
      γ / ((α.convergent (n + 2)).den : ℝ) ^ (τ + 1)

private noncomputable def strongGap (γ τ α : ℝ) (n : ℕ) : Prop :=
  ((α.convergent n).num : ℝ) / ((α.convergent n).den : ℝ) +
      γ / ((α.convergent n).den : ℝ) ^ (τ + 1) <
    ((α.convergent (n + 2)).num : ℝ) / ((α.convergent (n + 2)).den : ℝ) -
      γ / ((α.convergent (n + 2)).den : ℝ) ^ (τ + 1) -
      2 * γ / ((α.convergent (n + 2)).den : ℝ) ^ (τ - 1)

private noncomputable def denom6 (γ τ α : ℝ) (n : ℕ) : ℝ :=
  (1 / γ - ((α.convergent (n + 1)).den : ℝ) / ((α.convergent n).den : ℝ) ^ τ) -
    ((α.convergent n).den : ℝ) * ((α.convergent (n + 1)).den : ℝ) /
      ((α.convergent (n + 2)).den : ℝ) ^ (τ + 1) -
    2 * ((α.convergent n).den : ℝ) * ((α.convergent (n + 1)).den : ℝ) /
      ((α.convergent (n + 2)).den : ℝ) ^ (τ - 1)

private noncomputable def gapLowerBound (τ : ℝ) (q p N : ℕ) : ℝ :=
  (1 - (q : ℝ) / ((N : ℝ) * (p : ℝ) + (q : ℝ))) /
    ((p : ℝ) / (q : ℝ) ^ τ + (q : ℝ) * (p : ℝ) / ((N : ℝ) * (p : ℝ) + (q : ℝ)) ^ (τ + 1) +
      2 * (q : ℝ) * (p : ℝ) / ((N : ℝ) * (p : ℝ) + (q : ℝ)) ^ (τ - 1))

private noncomputable def gapUpperBound (τ : ℝ) (q p N : ℕ) : ℝ :=
  (1 - (q : ℝ) / ((N : ℝ) * (p : ℝ) + (q : ℝ))) /
    ((p : ℝ) / (q : ℝ) ^ τ + (q : ℝ) * (p : ℝ) / ((N : ℝ) * (p : ℝ) + (q : ℝ)) ^ (τ + 1))

private lemma gamma_mem_Ico_of_gap_and_not_strong_gap {γ τ α : ℝ} (hτ : 1 < τ) (hγ : 0 < γ)
    (hα : α ∈ diophantineSet γ τ) {n : ℕ} (hn : Even n) (hD6_pos : 0 < denom6 γ τ α n)
    (hweak : weakGap γ τ α n) (hnot_strong : ¬ strongGap γ τ α n) :
    γ ∈ Ico (gapLowerBound τ (α.convergent n).den (α.convergent (n + 1)).den
      (partialQuotient α (n + 2)).toNat)
      (gapUpperBound τ (α.convergent n).den (α.convergent (n + 1)).den
        (partialQuotient α (n + 2)).toNat) := by
  have hirr : Irrational α := irrational_of_mem_diophantineSet hγ hα
  have hD4_pos := lemma4_denom_pos hτ hγ hα n
  have ha_gt := (lemma4_gap_iff_partial_quotient hτ hγ hα hn).mp hweak
  have ha_le : (partialQuotient α (n + 2) : ℝ) ≤
      ((α.convergent n).den : ℝ) / (γ * ((α.convergent (n + 1)).den : ℝ)) *
        (1 / denom6 γ τ α n) - ((α.convergent n).den : ℝ) / ((α.convergent (n + 1)).den : ℝ) :=
    not_lt.mp (mt (lemma6_strong_gap_iff_of_denom_pos hγ hα hn hD6_pos).mpr hnot_strong)
  have ha_pos1 : 1 ≤ partialQuotient α (n + 2) := (partialQuotient_succ_eq_floor hirr (n + 1)).2
  have ha_cast : (((partialQuotient α (n + 2)).toNat : ℕ) : ℝ) =
      (partialQuotient α (n + 2) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ partialQuotient α (n + 2))
  have hrec : ((α.convergent (n + 2)).den : ℝ) =
      (((partialQuotient α (n + 2)).toNat : ℕ) : ℝ) * ((α.convergent (n + 1)).den : ℝ) +
        ((α.convergent n).den : ℝ) := by
    rw [ha_cast]; exact_mod_cast den_convergent_succ_succ hirr n
  set q : ℝ := ((α.convergent n).den : ℝ)
  set p : ℝ := ((α.convergent (n + 1)).den : ℝ)
  set N : ℝ := (((partialQuotient α (n + 2)).toNat : ℕ) : ℝ)
  have hq_pos : 0 < q := den_pos_real α n
  have hp_pos : 0 < p := den_pos_real α (n + 1)
  have hq2_pos : 0 < N * p + q := by rw [← hrec]; exact den_pos_real α (n + 2)
  rw [← ha_cast] at ha_gt ha_le
  set D4 := (1 / γ - p / q ^ τ) - q * p / (N * p + q) ^ (τ + 1)
  set D6 := (1 / γ - p / q ^ τ) - q * p / (N * p + q) ^ (τ + 1) - 2 * q * p / (N * p + q) ^ (τ - 1)
  have hD6_eq : denom6 γ τ α n = D6 := by dsimp [D6]; rw [← hrec]; rfl
  rw [hD6_eq] at hD6_pos ha_le
  have hD4' : 0 < D4 := by dsimp [D4]; rw [← hrec]; exact hD4_pos
  have ha_gt' : q / (γ * p) * (1 / D4) - q / p < N := by dsimp [D4]; rw [← hrec]; exact ha_gt
  have ha_le' : N ≤ q / (γ * p) * (1 / D6) - q / p := ha_le
  refine ⟨?_, ?_⟩
  · dsimp [gapLowerBound]
    change (1 - q / (N * p + q)) /
      (p / q ^ τ + q * p / (N * p + q) ^ (τ + 1) + 2 * q * p / (N * p + q) ^ (τ - 1)) ≤ γ
    have hden_pos : 0 < p / q ^ τ + q * p / (N * p + q) ^ (τ + 1) +
        2 * q * p / (N * p + q) ^ (τ - 1) := by positivity
    rw [div_le_iff₀ hden_pos]
    have h1 : (N * p + q) / q ≤ 1 / (γ * D6) := by
      have hmul :=
        mul_le_mul_of_nonneg_right (le_sub_iff_add_le.mp ha_le') (div_pos hp_pos hq_pos).le
      have hL : (N + q / p) * (p / q) = (N * p + q) / q := by field_simp [hq_pos.ne', hp_pos.ne']
      have hR : (q / (γ * p) * (1 / D6) - q / p + q / p) * (p / q) = 1 / (γ * D6) := by
        field_simp [hq_pos.ne', hp_pos.ne', hγ.ne', hD6_pos.ne']; ring
      linarith
    have h2 : γ * D6 ≤ q / (N * p + q) := by
      rw [le_div_iff₀ hq2_pos]
      have hmul := (le_div_iff₀ (mul_pos hγ hD6_pos)).mp h1
      rw [div_mul_eq_mul_div, div_le_one hq_pos] at hmul
      linarith [show γ * D6 * (N * p + q) = (N * p + q) * (γ * D6) by ring]
    have h3 : γ * D6 = 1 - γ * (p / q ^ τ + q * p / (N * p + q) ^ (τ + 1) +
        2 * q * p / (N * p + q) ^ (τ - 1)) := by
      dsimp [D6]; field_simp [hγ.ne']; ring
    linarith
  · dsimp [gapUpperBound]
    change γ < (1 - q / (N * p + q)) / (p / q ^ τ + q * p / (N * p + q) ^ (τ + 1))
    have hden_pos : 0 < p / q ^ τ + q * p / (N * p + q) ^ (τ + 1) := by positivity
    rw [lt_div_iff₀ hden_pos]
    have h1 : 1 / (γ * D4) < (N * p + q) / q := by
      have hmul := mul_lt_mul_of_pos_right (sub_lt_iff_lt_add.mp ha_gt') (div_pos hp_pos hq_pos)
      have hL : (q / (γ * p) * (1 / D4) - q / p + q / p) * (p / q) = 1 / (γ * D4) := by
        field_simp [hq_pos.ne', hp_pos.ne', hγ.ne', hD4'.ne']; ring
      have hR : (N + q / p) * (p / q) = (N * p + q) / q := by field_simp [hq_pos.ne', hp_pos.ne']
      linarith
    have h2 : q / (N * p + q) < γ * D4 := by
      rw [div_lt_iff₀ hq2_pos]
      have hmul := (div_lt_iff₀ (mul_pos hγ hD4')).mp h1
      rw [div_mul_eq_mul_div, one_lt_div hq_pos] at hmul
      linarith [show γ * D4 * (N * p + q) = (N * p + q) * (γ * D4) by ring]
    have h3 : γ * D4 = 1 - γ * (p / q ^ τ + q * p / (N * p + q) ^ (τ + 1)) := by
      dsimp [D4]; field_simp [hγ.ne']; ring
    linarith

private lemma gapUpperBound_sub_gapLowerBound_le {τ C₂ : ℝ} (hτ : 3 < τ) (hC₂ : 0 < C₂)
    {q p N : ℕ} (hq : 1 ≤ q) (hp : 1 ≤ p) (hN : 1 ≤ N)
    (hp_gt : (q : ℝ) ^ τ / C₂ < (p : ℝ)) :
    0 ≤ gapUpperBound τ q p N - gapLowerBound τ q p N ∧
      gapUpperBound τ q p N - gapLowerBound τ q p N ≤
        2 * C₂ ^ 2 * (q : ℝ) / ((N : ℝ) ^ (τ - 1) * (p : ℝ) ^ (τ - 2)) := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hNpq_pos : 0 < (N : ℝ) * (p : ℝ) + (q : ℝ) := by positivity
  set num := 1 - (q : ℝ) / ((N : ℝ) * (p : ℝ) + (q : ℝ))
  set A := (p : ℝ) / (q : ℝ) ^ τ + (q : ℝ) * (p : ℝ) / ((N : ℝ) * (p : ℝ) + (q : ℝ)) ^ (τ + 1)
  set E := 2 * (q : ℝ) * (p : ℝ) / ((N : ℝ) * (p : ℝ) + (q : ℝ)) ^ (τ - 1)
  have hnum_pos : 0 < num := by
    dsimp [num]; rw [sub_pos, div_lt_one hNpq_pos]; linarith [mul_pos hN_pos hp_pos]
  have hnum_lt1 : num < 1 := by dsimp [num]; linarith [div_pos hq_pos hNpq_pos]
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hE_pos : 0 < E := by dsimp [E]; positivity
  have hdiff_eq : gapUpperBound τ q p N - gapLowerBound τ q p N = num * E / (A * (A + E)) := by
    dsimp [gapUpperBound, gapLowerBound, num, A, E]
    field_simp [hA_pos.ne', (add_pos hA_pos hE_pos).ne']; ring
  refine ⟨by rw [hdiff_eq]; positivity, ?_⟩
  rw [hdiff_eq]
  have hA_gt : 1 / C₂ < A := by
    have hpq : 1 / C₂ < (p : ℝ) / (q : ℝ) ^ τ := by
      rw [div_lt_div_iff₀ hC₂ (Real.rpow_pos_of_pos hq_pos τ)]
      have h := (div_lt_iff₀ hC₂).mp hp_gt
      linarith [show 1 * (q : ℝ) ^ τ = (q : ℝ) ^ τ by ring,
        show (p : ℝ) * C₂ = C₂ * (p : ℝ) by ring]
    dsimp [A]
    linarith [show 0 < (q : ℝ) * (p : ℝ) / ((N : ℝ) * (p : ℝ) + (q : ℝ)) ^ (τ + 1) by positivity]
  have hE_lt : E < 2 * (q : ℝ) / ((N : ℝ) ^ (τ - 1) * (p : ℝ) ^ (τ - 2)) := by
    dsimp [E]
    have hpow1 : ((N : ℝ) * (p : ℝ)) ^ (τ - 1) < ((N : ℝ) * (p : ℝ) + (q : ℝ)) ^ (τ - 1) :=
      Real.rpow_lt_rpow (by positivity) (by linarith) (by linarith)
    have hp_rpow : (p : ℝ) ^ (τ - 1) = (p : ℝ) * (p : ℝ) ^ (τ - 2) := by
      conv_lhs => rw [show τ - 1 = 1 + (τ - 2) by ring]; rw [Real.rpow_add hp_pos, Real.rpow_one]
    rw [div_lt_div_iff₀ (Real.rpow_pos_of_pos hNpq_pos _) (by positivity)]
    rw [Real.mul_rpow hN_pos.le hp_pos.le, hp_rpow] at hpow1
    nlinarith [mul_lt_mul_of_pos_right hpow1 (show 0 < 2 * (q : ℝ) * (p : ℝ) by positivity)]
  have hstep1 : num * E / (A * (A + E)) ≤ C₂ ^ 2 * E := by
    rw [div_le_iff₀ (mul_pos hA_pos (add_pos hA_pos hE_pos))]
    have hA2 : 1 / C₂ ^ 2 < A * (A + E) := by
      rw [show 1 / C₂ ^ 2 = (1 / C₂) * (1 / C₂) by ring]
      exact mul_lt_mul'' hA_gt (by linarith) (by positivity) (by positivity)
    have h2 : 1 ≤ C₂ ^ 2 * (A * (A + E)) := by
      have hmul := mul_lt_mul_of_pos_left hA2 (sq_pos_of_pos hC₂)
      have hc2 : C₂ ^ 2 * (1 / C₂ ^ 2) = 1 := by field_simp [hC₂.ne']
      linarith
    nlinarith [mul_le_mul_of_nonneg_right h2 hE_pos.le]
  calc num * E / (A * (A + E)) ≤ C₂ ^ 2 * E := hstep1
    _ ≤ C₂ ^ 2 * (2 * (q : ℝ) / ((N : ℝ) ^ (τ - 1) * (p : ℝ) ^ (τ - 2))) :=
        mul_le_mul_of_nonneg_left hE_lt.le (sq_nonneg C₂)
    _ = 2 * C₂ ^ 2 * (q : ℝ) / ((N : ℝ) ^ (τ - 1) * (p : ℝ) ^ (τ - 2)) := by ring

private def gapBadPiece (τ C₁ C₂ : ℝ) : Set ℝ :=
  {γ ∈ Ioo C₁ C₂ | ∃ α ∈ diophantineSet γ τ,
    ∃ᶠ k in atTop, weakGap γ τ α (2 * k) ∧ ¬ strongGap γ τ α (2 * k)}

private lemma volume_gapBadPiece_eq_zero {τ C₁ C₂ : ℝ} (hτ : tauThreshold < τ)
    (hC₁0 : 0 < C₁) (hC₁C₂ : C₁ < C₂) :
    volume (gapBadPiece τ C₁ C₂) = 0 := by
  have hτ3 : 3 < τ := three_lt_tauThreshold.trans hτ
  have hexp_gt1 : 1 < τ ^ 2 - 3 * τ - 1 := one_lt_sq_sub_three_mul_sub_one hτ
  have hC₂0 : 0 < C₂ := hC₁0.trans hC₁C₂
  let pSet : ℕ → Finset ℤ := fun q ↦
    (Finset.Icc 1 ⌊(q : ℝ) ^ τ / C₁⌋).filter fun p ↦ (q : ℝ) ^ τ / C₂ < (p : ℝ)
  let U : ℕ → Set ℝ := fun M ↦
    ⋃ (q : ℕ), ⋃ (_ : M < q), ⋃ p ∈ pSet q, ⋃ (N : ℕ), ⋃ (_ : 1 ≤ N),
      Ico (gapLowerBound τ q p.toNat N) (gapUpperBound τ q p.toNat N)
  have hsub_U : ∀ M : ℕ, gapBadPiece τ C₁ C₂ ⊆ U M := by
    intro M γ ⟨hγI, α, hα, hfreq⟩
    have hγ : 0 < γ := hC₁0.trans hγI.1
    have hirr : Irrational α := irrational_of_mem_diophantineSet hγ hα
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (lemma6_denom_pos_eventually hτ3 hγ hα)
    obtain ⟨N₂, hN₂⟩ := remark1_eventually_den_between_of_not_strong_gap (C₁ := C₁) (C₂ := C₂)
      hτ3 hC₁0 hγI.1 hγI.2 hα
    obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp (eventually_le_den_convergent hirr ((M + 1 : ℕ) : ℝ))
    have hev : ∀ᶠ k in atTop, max N₁ (max N₂ N₃) < 2 * k :=
      eventually_atTop.mpr ⟨max N₁ (max N₂ N₃) + 1, fun k hk ↦ by omega⟩
    rcases (hfreq.and_eventually hev).exists with ⟨k, ⟨hweak, hnot_strong⟩, hk_big⟩
    have hsand := hN₂ (2 * k) (by omega) (even_two_mul k) hnot_strong
    have hq_big : M < (α.convergent (2 * k)).den := by
      have : M + 1 ≤ (α.convergent (2 * k)).den := by exact_mod_cast hN₃ (2 * k) (by omega)
      omega
    have ha_pos1 : 1 ≤ partialQuotient α (2 * k + 2) :=
      (partialQuotient_succ_eq_floor hirr (2 * k + 1)).2
    have hmem := gamma_mem_Ico_of_gap_and_not_strong_gap (by linarith) hγ hα (even_two_mul k)
      (hN₁ (2 * k) (by omega)) hweak hnot_strong
    have hp_pos1 : 1 ≤ ((α.convergent (2 * k + 1)).den : ℤ) :=
      by exact_mod_cast (α.convergent (2 * k + 1)).pos
    simp only [U, pSet, mem_iUnion, exists_prop, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨(α.convergent (2 * k)).den, hq_big, ((α.convergent (2 * k + 1)).den : ℤ),
      ⟨⟨hp_pos1, Int.le_floor.mpr hsand.2.le⟩, hsand.1⟩,
      (partialQuotient α (2 * k + 2)).toNat, by omega, hmem⟩
  have hsumN : Summable (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ) ^ (τ - 1)) :=
    Real.summable_one_div_nat_rpow.mpr (by linarith)
  have hsumQ : Summable (fun q : ℕ ↦ (1 : ℝ) / (q : ℝ) ^ (τ ^ 2 - 3 * τ - 1)) :=
    Real.summable_one_div_nat_rpow.mpr hexp_gt1
  generalize hSN : (∑' N : ℕ, (1 : ℝ) / (N : ℝ) ^ (τ - 1)) = SN
  have hSN_nn : 0 ≤ SN := by rw [← hSN]; exact tsum_nonneg fun N : ℕ ↦ by positivity
  set B := 2 * C₂ ^ τ * SN / C₁
  have hq_term : ∀ (M q : ℕ),
      volume (⋃ (_ : M < q), ⋃ p ∈ pSet q, ⋃ (N : ℕ), ⋃ (_ : 1 ≤ N),
        Ico (gapLowerBound τ q p.toNat N) (gapUpperBound τ q p.toNat N)) ≤
        if M < q then ENNReal.ofReal (B * ((1 : ℝ) / (q : ℝ) ^ (τ ^ 2 - 3 * τ - 1))) else 0 := by
    intro M q
    split_ifs with hqM
    · have hq1 : 1 ≤ q := by omega
      have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq1
      have hp_term : ∀ p ∈ pSet q,
          volume (⋃ (N : ℕ), ⋃ (_ : 1 ≤ N),
            Ico (gapLowerBound τ q p.toNat N) (gapUpperBound τ q p.toNat N)) ≤
            ENNReal.ofReal (2 * C₂ ^ τ * SN / (q : ℝ) ^ (τ ^ 2 - 2 * τ - 1)) := by
        intro p hp
        simp only [pSet, Finset.mem_filter, Finset.mem_Icc] at hp
        have hp_cast : ((p.toNat : ℕ) : ℝ) = (p : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ p)
        have hp1 : 1 ≤ p.toNat := by omega
        have hp_gt' : (q : ℝ) ^ τ / C₂ < ((p.toNat : ℕ) : ℝ) := by rw [hp_cast]; exact hp.2
        have hN_term : ∀ N : ℕ,
            volume (⋃ (_ : 1 ≤ N),
              Ico (gapLowerBound τ q p.toNat N) (gapUpperBound τ q p.toNat N)) ≤
              ENNReal.ofReal ((2 * C₂ ^ 2 * (q : ℝ) / ((p.toNat : ℕ) : ℝ) ^ (τ - 2)) *
                ((1 : ℝ) / (N : ℝ) ^ (τ - 1))) := by
          intro N
          by_cases hN : 1 ≤ N
          · simp only [hN, iUnion_true]
            refine (measure_mono Ico_subset_Icc_self).trans ?_
            rw [Real.volume_Icc]
            exact ENNReal.ofReal_le_ofReal
              ((gapUpperBound_sub_gapLowerBound_le hτ3 hC₂0 hq1 hp1 hN hp_gt').2.trans_eq
                (by ring))
          · simp [hN]
        refine ((measure_iUnion_le _).trans (tsum_le_tsum hN_term)).trans ?_
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun N : ℕ ↦ by positivity) (hsumN.mul_left _),
          tsum_mul_left, hSN]
        refine ENNReal.ofReal_le_ofReal ?_
        have hp_rpow : ((q : ℝ) ^ τ / C₂) ^ (τ - 2) ≤ ((p.toNat : ℕ) : ℝ) ^ (τ - 2) :=
          Real.rpow_le_rpow (by positivity) hp_gt'.le (by linarith)
        rw [Real.div_rpow (by positivity) hC₂0.le, ← Real.rpow_mul hq_pos.le] at hp_rpow
        have hp_pos : (0 : ℝ) < (p.toNat : ℕ) := by exact_mod_cast hp1
        have hdiv : 2 * C₂ ^ 2 * (q : ℝ) / ((p.toNat : ℕ) : ℝ) ^ (τ - 2) ≤
            2 * C₂ ^ 2 * (q : ℝ) / ((q : ℝ) ^ (τ * (τ - 2)) / C₂ ^ (τ - 2)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hp_rpow
        have hc2_pow : C₂ ^ 2 * C₂ ^ (τ - 2) = C₂ ^ τ := by
          rw [show C₂ ^ 2 = C₂ ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hC₂0]; congr 1; ring
        have hq_exp : (q : ℝ) ^ (τ * (τ - 2)) = (q : ℝ) * (q : ℝ) ^ (τ ^ 2 - 2 * τ - 1) := by
          conv_lhs => rw [show τ * (τ - 2) = 1 + (τ ^ 2 - 2 * τ - 1) by ring]
          rw [Real.rpow_add hq_pos, Real.rpow_one]
        have heq : 2 * C₂ ^ 2 * (q : ℝ) / ((q : ℝ) ^ (τ * (τ - 2)) / C₂ ^ (τ - 2)) * SN =
            2 * C₂ ^ τ * SN / (q : ℝ) ^ (τ ^ 2 - 2 * τ - 1) := by
          rw [hq_exp, ← hc2_pow]
          field_simp [hq_pos.ne', hC₂0.ne', (Real.rpow_pos_of_pos hq_pos (τ ^ 2 - 2 * τ - 1)).ne']
        linarith [mul_le_mul_of_nonneg_right hdiv hSN_nn]
      simp only [hqM, iUnion_true]
      refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hp_term).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hcard : ((pSet q).card : ℝ) ≤ (q : ℝ) ^ τ / C₁ := by
        have hcard_nat : ((pSet q).card : ℝ) ≤ ((Finset.Icc 1 ⌊(q : ℝ) ^ τ / C₁⌋).card : ℝ) := by
          exact_mod_cast Finset.card_filter_le _ _
        rw [Int.card_Icc] at hcard_nat
        have hfl_nn : 0 ≤ ⌊(q : ℝ) ^ τ / C₁⌋ := Int.floor_nonneg.mpr (by positivity)
        have htoNat : ((⌊(q : ℝ) ^ τ / C₁⌋ + 1 - 1).toNat : ℝ) = (⌊(q : ℝ) ^ τ / C₁⌋ : ℝ) := by
          rw [add_sub_cancel_right]; exact_mod_cast Int.toNat_of_nonneg hfl_nn
        rw [htoNat] at hcard_nat; exact hcard_nat.trans (Int.floor_le _)
      have hq_split : (q : ℝ) ^ (τ ^ 2 - 2 * τ - 1) =
          (q : ℝ) ^ τ * (q : ℝ) ^ (τ ^ 2 - 3 * τ - 1) := by
        conv_lhs => rw [show τ ^ 2 - 2 * τ - 1 = τ + (τ ^ 2 - 3 * τ - 1) by ring]
        rw [Real.rpow_add hq_pos]
      have hprod_eq : ((q : ℝ) ^ τ / C₁) *
          (2 * C₂ ^ τ * SN / (q : ℝ) ^ (τ ^ 2 - 2 * τ - 1)) =
          B * ((1 : ℝ) / (q : ℝ) ^ (τ ^ 2 - 3 * τ - 1)) := by
        dsimp [B]; rw [hq_split]
        field_simp [hC₁0.ne', (Real.rpow_pos_of_pos hq_pos τ).ne',
          (Real.rpow_pos_of_pos hq_pos (τ ^ 2 - 3 * τ - 1)).ne']
      rw [← hprod_eq]; exact mul_le_mul_of_nonneg_right hcard (by positivity)
    · simp [hqM]
  have hvol_U : ∀ M : ℕ, volume (U M) ≤
      ENNReal.ofReal (B * ((∑' q : ℕ, (1 : ℝ) / (q : ℝ) ^ (τ ^ 2 - 3 * τ - 1)) -
        ∑ q ∈ Finset.range (M + 1), (1 : ℝ) / (q : ℝ) ^ (τ ^ 2 - 3 * τ - 1))) := by
    intro M
    refine ((measure_iUnion_le _).trans (tsum_le_tsum (hq_term M))).trans ?_
    have hsum_if : Summable (fun q : ℕ ↦ if M < q then
        B * ((1 : ℝ) / (q : ℝ) ^ (τ ^ 2 - 3 * τ - 1)) else 0) :=
      Summable.of_nonneg_of_le (fun q ↦ by split_ifs <;> positivity)
        (fun q ↦ by split_ifs <;> [exact le_rfl; positivity]) (hsumQ.mul_left B)
    have hsplit_eq : (∑' q : ℕ, if M < q then
        ENNReal.ofReal (B * ((1 : ℝ) / (q : ℝ) ^ (τ ^ 2 - 3 * τ - 1))) else 0) =
        ENNReal.ofReal (∑' k : ℕ,
          B * ((1 : ℝ) / ((k + (M + 1) : ℕ) : ℝ) ^ (τ ^ 2 - 3 * τ - 1))) := by
      have hterm_eq : (fun q : ℕ ↦ if M < q then
          ENNReal.ofReal (B * ((1 : ℝ) / (q : ℝ) ^ (τ ^ 2 - 3 * τ - 1))) else 0) =
          fun q : ℕ ↦ ENNReal.ofReal (if M < q then
            B * ((1 : ℝ) / (q : ℝ) ^ (τ ^ 2 - 3 * τ - 1)) else 0) := by
        ext q; split_ifs <;> simp
      rw [hterm_eq, ← ENNReal.ofReal_tsum_of_nonneg (fun q ↦ by split_ifs <;> positivity) hsum_if]
      congr 1
      have h1 := (hsum_if.sum_add_tsum_nat_add (M + 1)).symm
      have hzero : ∑ q ∈ Finset.range (M + 1), (if M < q then
          B * ((1 : ℝ) / (q : ℝ) ^ (τ ^ 2 - 3 * τ - 1)) else 0) = 0 :=
        Finset.sum_eq_zero fun q hq ↦
          ite_eq_right_iff.mpr fun h ↦ by rw [Finset.mem_range] at hq; omega
      rw [hzero, zero_add] at h1
      exact h1.trans (tsum_congr fun k ↦ ite_eq_left_iff.mpr fun h ↦ by omega)
    rw [hsplit_eq, tsum_mul_left]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
    linarith [hsumQ.sum_add_tsum_nat_add (M + 1)]
  have htend : Tendsto (fun M : ℕ ↦
      ENNReal.ofReal (B * ((∑' q : ℕ, (1 : ℝ) / (q : ℝ) ^ (τ ^ 2 - 3 * τ - 1)) -
        ∑ q ∈ Finset.range (M + 1), (1 : ℝ) / (q : ℝ) ^ (τ ^ 2 - 3 * τ - 1))))
      atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    have hpart := hsumQ.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have hsub0 : Tendsto (fun M : ℕ ↦
        (∑' q : ℕ, (1 : ℝ) / (q : ℝ) ^ (τ ^ 2 - 3 * τ - 1)) -
          ∑ q ∈ Finset.range (M + 1), (1 : ℝ) / (q : ℝ) ^ (τ ^ 2 - 3 * τ - 1))
        atTop (𝓝 0) := by
      have h :=
        (tendsto_const_nhds (x := ∑' q : ℕ, (1 : ℝ) / (q : ℝ) ^ (τ ^ 2 - 3 * τ - 1))).sub hpart
      rwa [sub_self] at h
    have hmul := (tendsto_const_nhds (x := B)).mul hsub0
    rwa [mul_zero] at hmul
  exact le_antisymm
    (le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun M ↦
      (measure_mono (hsub_U M)).trans (hvol_U M))
    (zero_le (a := volume (gapBadPiece τ C₁ C₂)))

/-- **Lemma 7**: for $\tau > (3 + \sqrt{17}) / 2$ and almost every
$\gamma \in (0, 1/2)$, for every $\alpha \in D_{\gamma, \tau}$, eventually for all $k \in
\mathbb{N}$:
$$\frac{p_{2k}}{q_{2k}} + \frac{\gamma}{q_{2k}^{\tau+1}} <
\frac{p_{2k+2}}{q_{2k+2}} - \frac{\gamma}{q_{2k+2}^{\tau+1}} \iff
\frac{p_{2k}}{q_{2k}} + \frac{\gamma}{q_{2k}^{\tau+1}} <
\frac{p_{2k+2}}{q_{2k+2}} - \frac{\gamma}{q_{2k+2}^{\tau+1}} -
\frac{2\gamma}{q_{2k+2}^{\tau-1}}.$$ -/
theorem lemma7_ae_gap_iff_strong_gap {τ : ℝ} (hτ : tauThreshold < τ) :
    ∀ᵐ γ ∂volume.restrict (Ioo (0 : ℝ) (1 / 2)),
      ∀ α ∈ diophantineSet γ τ, ∀ᶠ k in atTop,
        (((α.convergent (2 * k)).num : ℝ) / ((α.convergent (2 * k)).den : ℝ) +
            γ / ((α.convergent (2 * k)).den : ℝ) ^ (τ + 1) <
          ((α.convergent (2 * k + 2)).num : ℝ) / ((α.convergent (2 * k + 2)).den : ℝ) -
            γ / ((α.convergent (2 * k + 2)).den : ℝ) ^ (τ + 1) ↔
        ((α.convergent (2 * k)).num : ℝ) / ((α.convergent (2 * k)).den : ℝ) +
            γ / ((α.convergent (2 * k)).den : ℝ) ^ (τ + 1) <
          ((α.convergent (2 * k + 2)).num : ℝ) / ((α.convergent (2 * k + 2)).den : ℝ) -
            γ / ((α.convergent (2 * k + 2)).den : ℝ) ^ (τ + 1) -
            2 * γ / ((α.convergent (2 * k + 2)).den : ℝ) ^ (τ - 1)) := by
  rw [ae_restrict_iff' measurableSet_Ioo, ae_iff]
  let c1Seq : ℕ → ℝ := fun r ↦ 1 / (r + 5 : ℝ)
  let c2Seq : ℕ → ℝ := fun r ↦ 1 / 2 - 1 / (r + 5 : ℝ)
  have hbad_null : ∀ r : ℕ, volume (gapBadPiece τ (c1Seq r) (c2Seq r)) = 0 := by
    intro r
    refine volume_gapBadPiece_eq_zero hτ (by dsimp [c1Seq]; positivity) ?_
    dsimp [c1Seq, c2Seq]
    have hle : (1 : ℝ) / (r + 5 : ℝ) ≤ 1 / 5 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [show (0 : ℝ) ≤ r by positivity])
    linarith [show (1 : ℝ) / 5 + 1 / 5 < 1 / 2 by norm_num]
  have hsub_all : {γ : ℝ | ¬ (γ ∈ Ioo (0 : ℝ) (1 / 2) →
      ∀ α ∈ diophantineSet γ τ, ∀ᶠ k in atTop,
        weakGap γ τ α (2 * k) ↔ strongGap γ τ α (2 * k))} ⊆
      ⋃ r : ℕ, gapBadPiece τ (c1Seq r) (c2Seq r) := by
    intro γ hγ
    simp only [not_imp, not_forall, not_eventually, mem_ofPred_eq] at hγ
    rcases hγ with ⟨hγI, α, hα, hfreq⟩
    have hmin : 0 < min γ (1 / 2 - γ) := lt_min hγI.1 (sub_pos.mpr hγI.2)
    obtain ⟨r, hr⟩ := exists_nat_gt (1 / min γ (1 / 2 - γ))
    have h1 : 1 < min γ (1 / 2 - γ) * (r : ℝ) := (div_lt_iff₀' hmin).mp hr
    have hc1 : c1Seq r < γ := by
      dsimp [c1Seq]; rw [div_lt_iff₀ (by positivity)]
      nlinarith [hγI.1, show min γ (1 / 2 - γ) ≤ γ from min_le_left _ _]
    have hc2 : γ < c2Seq r := by
      dsimp [c2Seq]
      have hlt : 1 / (r + 5 : ℝ) < 1 / 2 - γ := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith [sub_pos.mpr hγI.2, show min γ (1 / 2 - γ) ≤ 1 / 2 - γ from min_le_right _ _]
      linarith
    refine mem_iUnion.mpr ⟨r, ⟨hc1, hc2⟩, α, hα, hfreq.mono fun k hk ↦ ?_⟩
    by_cases hweak : weakGap γ τ α (2 * k)
    · exact ⟨hweak, fun hstrong ↦ hk ⟨fun _ ↦ hstrong, fun _ ↦ hweak⟩⟩
    · exfalso; apply hk
      refine ⟨fun h ↦ absurd h hweak, fun hstrong ↦ ?_⟩
      have hweak' : ¬ (((α.convergent (2 * k)).num : ℝ) / ((α.convergent (2 * k)).den : ℝ) +
          γ / ((α.convergent (2 * k)).den : ℝ) ^ (τ + 1) <
        ((α.convergent (2 * k + 2)).num : ℝ) / ((α.convergent (2 * k + 2)).den : ℝ) -
          γ / ((α.convergent (2 * k + 2)).den : ℝ) ^ (τ + 1)) := hweak
      have hstrong' : ((α.convergent (2 * k)).num : ℝ) / ((α.convergent (2 * k)).den : ℝ) +
          γ / ((α.convergent (2 * k)).den : ℝ) ^ (τ + 1) <
        ((α.convergent (2 * k + 2)).num : ℝ) / ((α.convergent (2 * k + 2)).den : ℝ) -
          γ / ((α.convergent (2 * k + 2)).den : ℝ) ^ (τ + 1) -
          2 * γ / ((α.convergent (2 * k + 2)).den : ℝ) ^ (τ - 1) := hstrong
      have hq : (0 : ℝ) < (α.convergent (2 * k + 2)).den := den_pos_real α (2 * k + 2)
      have hpos : 0 < 2 * γ / ((α.convergent (2 * k + 2)).den : ℝ) ^ (τ - 1) :=
        by have := hγI.1; positivity
      linarith
  exact measure_mono_null hsub_all (measure_iUnion_null hbad_null)

/-! ### Lemma 8: Polynomial bound on partial quotients when convergent intervals overlap -/

/-- **Lemma 8**: for $\tau > 3$ and almost every $\gamma \in (0, 1/2)$, for every
$\alpha \in D_{\gamma, \tau}$ and every $\varepsilon > 0$, there exist $C > 0$ and
$N \in \mathbb{N}$ such that for all even $n > N$, if the adjacent even convergent intervals
overlap, then $a_{n+2} \le C q_n^{2 + \varepsilon}$. -/
theorem lemma8_partial_quotient_bound_of_overlap {τ : ℝ} (hτ : 3 < τ) :
    ∀ᵐ γ ∂volume.restrict (Ioo (0 : ℝ) (1 / 2)),
      ∀ α ∈ diophantineSet γ τ, ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∃ N : ℕ,
        ∀ n > N, Even n →
          ((α.convergent (n + 2)).num : ℝ) / ((α.convergent (n + 2)).den : ℝ) -
              γ / ((α.convergent (n + 2)).den : ℝ) ^ (τ + 1) ≤
            ((α.convergent n).num : ℝ) / ((α.convergent n).den : ℝ) +
              γ / ((α.convergent n).den : ℝ) ^ (τ + 1) →
          (partialQuotient α (n + 2) : ℝ) ≤ C * ((α.convergent n).den : ℝ) ^ (2 + ε) := by
  have hae5 := lemma5_ae_diophantine_inv_gamma (by linarith : 1 < τ)
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hae5] with γ hγI hdioph α hα ε hε
  have hγ : 0 < γ := hγI.1
  have hirr : Irrational α := irrational_of_mem_diophantineSet hγ hα
  set ε' := min ε ((τ ^ 2 - τ - 2) / 2)
  have hε' : 0 < ε' := lt_min hε (by nlinarith)
  obtain ⟨C₀, hC₀, hbound⟩ := hdioph ε' hε'
  set C₁ := γ / 2
  set C₂ := (γ + 1 / 2) / 2
  obtain ⟨N₁, hN₁⟩ := remark1_eventually_den_between_of_not_strong_gap (C₁ := C₁) (C₂ := C₂) hτ
    (by dsimp [C₁]; linarith) (by dsimp [C₁]; linarith) (by dsimp [C₂]; linarith [hγI.2]) hα
  have hexp_diff : 0 < (τ ^ 2 - 1) - (τ + 1 + ε') := by
    have : ε' ≤ (τ ^ 2 - τ - 2) / 2 := min_le_right _ _; nlinarith
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (eventually_le_den_convergent hirr ((2 * C₂ ^ τ / C₀) ^ (1 / ((τ ^ 2 - 1) - (τ + 1 + ε')))))
  refine ⟨2 * C₂ / (γ * C₀), by positivity, max (max N₁ N₂) 1, fun n hn hev hoverlap ↦ ?_⟩
  set q0 : ℝ := ((α.convergent n).den : ℝ)
  set q1 : ℝ := ((α.convergent (n + 1)).den : ℝ)
  set q2 : ℝ := ((α.convergent (n + 2)).den : ℝ)
  have hqn_ge1 : 1 ≤ q0 := one_le_den_real α n
  have hqn_pos : 0 < q0 := by linarith
  have hqn1_pos : 0 < q1 := den_pos_real α (n + 1)
  have hqn2_pos : 0 < q2 := den_pos_real α (n + 2)
  have hnot_strong : ¬ strongGap γ τ α n := by
    intro hstrong
    have hstrong' : ((α.convergent n).num : ℝ) / q0 + γ / q0 ^ (τ + 1) <
        ((α.convergent (n + 2)).num : ℝ) / q2 - γ / q2 ^ (τ + 1) - 2 * γ / q2 ^ (τ - 1) :=
      hstrong
    have hpos : 0 < 2 * γ / q2 ^ (τ - 1) := by positivity
    linarith
  have hsand : q0 ^ τ / C₂ < q1 ∧ q1 < q0 ^ τ / C₁ := hN₁ n (by omega) hev hnot_strong
  have hcq_pos : 0 < completeQuotient α (n + 2) :=
    zero_lt_one.trans (exists_stream_completeQuotient hirr (n + 1)).choose_spec.2.2.2.2.2
  have hsub_pos : 0 < 1 / γ - q1 / q0 ^ τ := by
    have hinv := inv_completeQuotient_le_sub_div hγ hα (by omega : 1 ≤ n)
    change 1 / (completeQuotient α (n + 2) * q0 ^ (τ - 1)) ≤ 1 / γ - q1 / q0 ^ τ at hinv
    linarith [show 0 < 1 / (completeQuotient α (n + 2) * q0 ^ (τ - 1)) by positivity]
  have hsub_ge : C₀ / q0 ^ (τ + 1 + ε') ≤ 1 / γ - q1 / q0 ^ τ := by
    have hb := hbound ((α.convergent (n + 1)).den : ℤ) (α.convergent n).den (α.convergent n).pos
    push_cast at hb; change C₀ / q0 ^ (τ + 1 + ε') ≤ |1 / γ - q1 / q0 ^ τ| at hb
    rwa [abs_of_pos hsub_pos] at hb
  have htail_le1 : q0 * q1 / q2 ^ (τ + 1) ≤ C₂ ^ τ / q0 ^ (τ ^ 2 - 1) := by
    have hpow2 : q1 ^ (τ + 1) ≤ q2 ^ (τ + 1) :=
      Real.rpow_le_rpow hqn1_pos.le (den_lt_succ_succ_real hirr n).le (by linarith)
    have hstep1 : q0 * q1 / q2 ^ (τ + 1) ≤ q0 / q1 ^ τ := by
      refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hpow2).trans_eq ?_
      rw [add_comm τ 1, Real.rpow_add hqn1_pos, Real.rpow_one]
      field_simp [hqn1_pos.ne', (Real.rpow_pos_of_pos hqn1_pos τ).ne']
    have hpow1 : (q0 ^ τ / C₂) ^ τ ≤ q1 ^ τ :=
      Real.rpow_le_rpow (by positivity) hsand.1.le (by linarith)
    rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul hqn_pos.le] at hpow1
    refine hstep1.trans ((div_le_div_of_nonneg_left hqn_pos.le (by positivity) hpow1).trans_eq ?_)
    have hqn_split : q0 ^ (τ * τ) = q0 * q0 ^ (τ ^ 2 - 1) := by
      conv_lhs => rw [show τ * τ = 1 + (τ ^ 2 - 1) by ring]
      rw [Real.rpow_add hqn_pos, Real.rpow_one]
    rw [hqn_split]; field_simp [hqn_pos.ne', (by positivity : C₂ ^ τ ≠ 0),
      (Real.rpow_pos_of_pos hqn_pos (τ ^ 2 - 1)).ne']
  have htail_le2 : C₂ ^ τ / q0 ^ (τ ^ 2 - 1) ≤ C₀ / (2 * q0 ^ (τ + 1 + ε')) := by
    have hpow_ge : 2 * C₂ ^ τ / C₀ ≤ q0 ^ ((τ ^ 2 - 1) - (τ + 1 + ε')) := by
      have h1 := Real.rpow_le_rpow (by positivity) (hN₂ n (by omega)) hexp_diff.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hexp_diff.ne', Real.rpow_one] at h1
    have hsplit : q0 ^ (τ ^ 2 - 1) = q0 ^ (τ + 1 + ε') * q0 ^ ((τ ^ 2 - 1) - (τ + 1 + ε')) := by
      conv_lhs => rw [show τ ^ 2 - 1 = (τ + 1 + ε') + ((τ ^ 2 - 1) - (τ + 1 + ε')) by ring]
      rw [Real.rpow_add hqn_pos]
    rw [hsplit, div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hpow_ge (show 0 ≤ C₀ * q0 ^ (τ + 1 + ε') by positivity)
    have hL : C₀ * q0 ^ (τ + 1 + ε') * (2 * C₂ ^ τ / C₀) = C₂ ^ τ * (2 * q0 ^ (τ + 1 + ε')) := by
      field_simp [hC₀.ne']
    linarith
  set D4 := (1 / γ - q1 / q0 ^ τ) - q0 * q1 / q2 ^ (τ + 1)
  have hD4_ge : C₀ / (2 * q0 ^ (τ + 1 + ε')) ≤ D4 := by
    dsimp [D4]
    have hhalf : C₀ / q0 ^ (τ + 1 + ε') - C₀ / (2 * q0 ^ (τ + 1 + ε')) =
        C₀ / (2 * q0 ^ (τ + 1 + ε')) := by
      field_simp [(Real.rpow_pos_of_pos hqn_pos (τ + 1 + ε')).ne']; norm_num
    linarith
  have ha_le : (partialQuotient α (n + 2) : ℝ) ≤ q0 / (γ * q1) * (1 / D4) := by
    have h1 := not_lt.mp
      (mt (lemma4_gap_iff_partial_quotient (by linarith) hγ hα hev).mpr (not_lt.mpr hoverlap))
    linarith [div_pos hqn_pos hqn1_pos]
  have h1D4_le : 1 / D4 ≤ 2 * q0 ^ (τ + 1 + ε') / C₀ := by
    rw [one_div]; have hinv := inv_anti₀ (by positivity) hD4_ge
    have h1 : (C₀ / (2 * q0 ^ (τ + 1 + ε')))⁻¹ = 2 * q0 ^ (τ + 1 + ε') / C₀ := by
      field_simp [hC₀.ne', (Real.rpow_pos_of_pos hqn_pos (τ + 1 + ε')).ne']
    rwa [h1] at hinv
  have hqn1_inv_le : q0 / (γ * q1) ≤ C₂ / (γ * q0 ^ (τ - 1)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hqn_rpow : q0 ^ τ = q0 * q0 ^ (τ - 1) := by
      conv_lhs => rw [show τ = 1 + (τ - 1) by ring]; rw [Real.rpow_add hqn_pos, Real.rpow_one]
    have hsand' : q0 ^ τ ≤ q1 * C₂ := by
      linarith [(div_lt_iff₀ (by positivity : 0 < C₂)).mp hsand.1]
    rw [hqn_rpow] at hsand'
    have hmul := mul_le_mul_of_nonneg_left hsand' hγ.le
    linarith [show γ * (q0 * q0 ^ (τ - 1)) = q0 * (γ * q0 ^ (τ - 1)) by ring,
      show γ * (q1 * C₂) = C₂ * (γ * q1) by ring]
  calc (partialQuotient α (n + 2) : ℝ)
      ≤ q0 / (γ * q1) * (1 / D4) := ha_le
    _ ≤ (C₂ / (γ * q0 ^ (τ - 1))) * (2 * q0 ^ (τ + 1 + ε') / C₀) :=
        mul_le_mul hqn1_inv_le h1D4_le
          (one_div_nonneg.mpr (lt_of_lt_of_le (by positivity) hD4_ge).le) (by positivity)
    _ = 2 * C₂ / (γ * C₀) * q0 ^ (2 + ε') := by
        have hsplit : q0 ^ (τ + 1 + ε') = q0 ^ (τ - 1) * q0 ^ (2 + ε') := by
          conv_lhs => rw [show τ + 1 + ε' = (τ - 1) + (2 + ε') by ring]
          rw [Real.rpow_add hqn_pos]
        rw [hsplit]; field_simp [hγ.ne', hC₀.ne', (Real.rpow_pos_of_pos hqn_pos (τ - 1)).ne']
    _ ≤ 2 * C₂ / (γ * C₀) * q0 ^ (2 + ε) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hqn_ge1
          (by linarith [min_le_left ε ((τ ^ 2 - τ - 2) / 2)])) (by positivity)

end Papers.arxiv_2012_13998
