module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Bishop, Michal Ferov, "Density of
   Metric Small Cancellation in Finitely Presented Groups", arXiv:2002.07356 (updated 2020-09-08),
   https://arxiv.org/abs/2002.07356, DOI: https://doi.org/10.46298/jgcc.2020.12.2.6200 (J. Groups
   Complex. Cryptol. 12(2), 2020, gcc:6200). Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.EReal.Operations
public import Papers.arxiv_2002_07356.LowerBound
public import Papers.arxiv_2002_07356.UpperBound

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.GroupTheory.FreeGroup.ProperPower.Basic

/-!
# Parameter Bounds, Upper Asymptotics, and Optimal Relator Lengths

This module formalizes Theorem 1.2 and Section 4 (Propositions 4.1–4.3 and Subsection 4.1) of
Alex Bishop and Michal Ferov, *Density of Metric Small Cancellation in Finitely Presented Groups*
(`arXiv:2002.07356`, DOI `10.46298/jgcc.2020.12.2.6200`).

## Main declarations

* **Proposition 4.1**: `erratum_prop_various_bounds_neg_denom_witness`,
  `lowerProbBound_ge_of_length_ge`, `smallCancProb_ge_of_length_ge`,
  `lowerProbBound_ge_of_rank_ge`, `smallCancProb_ge_of_rank_ge`,
  `lowerProbBound_ge_of_length_or_rank`, `smallCancProb_ge_of_length_or_rank`,
  `prop_various_bounds_length_nonempty_witness`.
* **Propositions 4.2 & 4.3**: `lowerProbBound_ge_of_relatorCount_le`,
  `smallCancProb_ge_of_relatorCount_le`, `relatorCount_le_of_upperProbBound_ge`,
  `relatorCount_le_of_smallCancProb_ge`.
* **Theorem 1.2**: `upperProbBound_pos_iff`, `log_inv_upperProbBound_ge`,
  `log_inv_upperProbBound_ge_of_frCount`, `ereal_log_inv_upperProbBound_ge`,
  `log_inv_upperProbBound_zero_hazard_witness`, `upperProbBound_lt_one_of_two_le`,
  `tendsto_lowerProbBound_self`, `tendsto_upperProbBound`, `tendsto_log_inv_upperProbBound`,
  `eventually_upperProbBound_pos`.
* **Subsection 4.1 & intended-domain witness**: `ceil_mul_eq_succ_iff`,
  `ceil_inv_nat_mul_eq_succ`, `smallCancProb_one_one`, `smallCancProb_le_smallCancProb_one`,
  `joint_bounds_intended_domain_witness`.

## Formalization notes

* **Positive-denominator condition in Proposition 4.1**: the first disjunct requires
  `3 < lam * Real.exp 1 * Real.log (2 * (r : ℝ) - 1)` for the division step in the proof
  (`erratum_prop_various_bounds_neg_denom_witness` at `(2, 1/6, 1, 1, 3, 1/2)`; realized at
  `r = 1025` in `prop_various_bounds_length_nonempty_witness`).
* **Zero-probability logarithm domain in Theorem 1.2**: `log_inv_upperProbBound_ge` guards
  `0 < upperProbBound r lam l m`, while `ereal_log_inv_upperProbBound_ge` gives the unconditional
  extended-real bound avoiding `Real.log (1 / 0) = 0`. See `README.md`.
-/

@[expose] public section

open FreeGroup

namespace Papers.arxiv_2002_07356

section Helpers

private lemma real_log_le_div_exp_one {x : ℝ} (hx : 0 < x) : Real.log x ≤ x / Real.exp 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx (Real.exp_pos 1))
  rw [Real.log_div hx.ne' (Real.exp_pos 1).ne', Real.log_exp] at h; linarith

private lemma one_sub_lowerProbBound_le_cube {r : ℕ} (hr : 2 ≤ r) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1 / 6) {l₁ l₂ : ℕ} (hl : l₁ ≤ l₂) (hl₂ : 1 ≤ l₂) (m : ℕ) :
    1 - lowerProbBound r lam l₁ l₂ m ≤
      8 * (m : ℝ) ^ 2 * (r : ℝ) * (l₂ : ℝ) ^ 3 * (2 * (r : ℝ) - 1) ^ (-(lam * (l₂ : ℝ)) - 1) := by
  by_cases hl₁0 : l₁ = 0
  · subst hl₁0; exact one_sub_lowerProbBound_zero_le hr hlam0 hlam1 hl₂ m
  · have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hl₁_ge : (1 : ℝ) ≤ (l₁ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hl₁0
    have hdiff : (l₂ : ℝ) - (l₁ : ℝ) + 1 ≤ (l₂ : ℝ) := by linarith
    have hb_nn : 0 ≤ (2 * (r : ℝ) - 1) ^ (-(lam * (l₂ : ℝ)) - 1) :=
      Real.rpow_nonneg (by linarith) _
    refine (one_sub_lowerProbBound_le hr hlam0 hlam1 hl hl₂ m).trans ?_
    calc 8 * (m : ℝ) ^ 2 * (r : ℝ) * (l₂ : ℝ) ^ 2 * ((l₂ : ℝ) - (l₁ : ℝ) + 1) *
            (2 * (r : ℝ) - 1) ^ (-(lam * (l₂ : ℝ)) - 1)
        ≤ 8 * (m : ℝ) ^ 2 * (r : ℝ) * (l₂ : ℝ) ^ 2 * (l₂ : ℝ) *
            (2 * (r : ℝ) - 1) ^ (-(lam * (l₂ : ℝ)) - 1) := by gcongr
      _ = 8 * (m : ℝ) ^ 2 * (r : ℝ) * (l₂ : ℝ) ^ 3 *
            (2 * (r : ℝ) - 1) ^ (-(lam * (l₂ : ℝ)) - 1) := by ring

private lemma two_mul_rank_sub_one_gt_one {r : ℕ} (hr : 2 ≤ r) : (1 : ℝ) < 2 * (r : ℝ) - 1 := by
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  linarith

private lemma two_mul_rank_sub_one_pos {r : ℕ} (hr : 2 ≤ r) : (0 : ℝ) < 2 * (r : ℝ) - 1 := by
  linarith [two_mul_rank_sub_one_gt_one hr]

end Helpers

section VariousBoundsAndErratum3

/-- Erratum 3 witness: at `r = 2`, `lam = 1 / 6`, `l₁ = 1`, `l₂ = 1`, `m = 3`, `p = 1 / 2`, the
denominator `lam * Real.exp 1 * Real.log (2 * r - 1) - 3` is strictly negative while the
numerator is positive, so the printed lower bound on `l₂` holds vacuously (`printedRhs < 0 ≤ 1`),
yet `smallCancProb (Fin 2) (1 / 6) 1 1 3 = 0 < 1 / 2` and `lowerProbBound 2 (1 / 6) 1 1 3 < 1 / 2`.
-/
theorem erratum_prop_various_bounds_neg_denom_witness :
    let r : ℕ := 2
    let lam : ℝ := 1 / 6
    let l₁ : ℕ := 1
    let l₂ : ℕ := 1
    let m : ℕ := 3
    let p : ℝ := 1 / 2
    let printedRhs : ℝ :=
      Real.exp 1 *
        ((Real.log (8 * (r : ℝ) * (m : ℝ) ^ 2) - Real.log (1 - p) -
            Real.log (2 * (r : ℝ) - 1)) /
          (lam * Real.exp 1 * Real.log (2 * (r : ℝ) - 1) - 3))
    lam * Real.exp 1 * Real.log (2 * (r : ℝ) - 1) - 3 < 0 ∧
      printedRhs < 0 ∧
      printedRhs ≤ (l₂ : ℝ) ∧
      smallCancProb (Fin 2) lam l₁ l₂ m = 0 ∧
      smallCancProb (Fin 2) lam l₁ l₂ m < p ∧
      lowerProbBound r lam l₁ l₂ m < p := by
  dsimp only
  have hexp_lt : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have hlog3_lt : Real.log (2 * ((2 : ℕ) : ℝ) - 1) < 2 := by
    rw [show (2 * ((2 : ℕ) : ℝ) - 1 : ℝ) = 3 by norm_num]
    exact (Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 3) (by norm_num)).trans_eq
      (by norm_num)
  have hexp_lt : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have hmul := mul_lt_mul'' hexp_lt hlog3_lt (Real.exp_pos 1).le (Real.log_nonneg (by norm_num))
  have hden_neg : (1 / 6 : ℝ) * Real.exp 1 * Real.log (2 * ((2 : ℕ) : ℝ) - 1) - 3 < 0 := by
    calc (1 / 6 : ℝ) * Real.exp 1 * Real.log (2 * ((2 : ℕ) : ℝ) - 1) - 3
        = (1 / 6 : ℝ) * (Real.exp 1 * Real.log (2 * ((2 : ℕ) : ℝ) - 1)) - 3 := by ring
      _ < (1 / 6 : ℝ) * (3 * 2) - 3 := by gcongr
      _ < 0 := by norm_num
  have hnum_pos :
      0 < Real.log (8 * ((2 : ℕ) : ℝ) * ((3 : ℕ) : ℝ) ^ 2) - Real.log (1 - (1 / 2 : ℝ)) -
        Real.log (2 * ((2 : ℕ) : ℝ) - 1) := by
    rw [show (8 * ((2 : ℕ) : ℝ) * ((3 : ℕ) : ℝ) ^ 2 : ℝ) = 144 by norm_num,
      show (1 - (1 / 2 : ℝ) : ℝ) = 1 / 2 by norm_num,
      show (2 * ((2 : ℕ) : ℝ) - 1 : ℝ) = 3 by norm_num,
      ← Real.log_div (by norm_num) (by norm_num), ← Real.log_div (by norm_num) (by norm_num)]
    exact Real.log_pos (by norm_num)
  have hrhs_neg :
      Real.exp 1 *
          ((Real.log (8 * ((2 : ℕ) : ℝ) * ((3 : ℕ) : ℝ) ^ 2) - Real.log (1 - (1 / 2 : ℝ)) -
              Real.log (2 * ((2 : ℕ) : ℝ) - 1)) /
            ((1 / 6 : ℝ) * Real.exp 1 * Real.log (2 * ((2 : ℕ) : ℝ) - 1) - 3)) < 0 :=
    mul_neg_of_pos_of_neg (Real.exp_pos 1) (div_neg_of_pos_of_neg hnum_pos hden_neg)
  have hc : Nat.ceil ((1 / 6 : ℝ) * ((1 : ℕ) : ℝ)) = 1 :=
    (Nat.ceil_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  have hsc : smallCancProb (Fin 2) (1 / 6) 1 1 3 = 0 := by
    refine smallCancProb_eq_zero_of_frCount_lt (Fin 2) (by norm_num) 1 3 ?_
    rw [hc, Fintype.card_fin, frCount_succ]; norm_num
  have hlb_le := lowerProbBound_le_smallCancProb (Fin 2) (by decide)
    (by norm_num : (0 : ℝ) < 1 / 6) (by norm_num : (1 / 6 : ℝ) ≤ 1 / 6) (le_refl 1) 3
  rw [Fintype.card_fin, hsc] at hlb_le
  refine ⟨hden_neg, hrhs_neg, hrhs_neg.le.trans (by norm_num), hsc, ?_, ?_⟩ <;> linarith

/-- Repaired length-threshold lower bound on `lowerProbBound`: for `2 ≤ r`, `0 < lam ≤ 1 / 6`,
`l₁ ≤ l₂`, `1 ≤ l₂`, `p < 1`, the denominator positivity hypothesis
`3 < lam * Real.exp 1 * Real.log (2 * (r : ℝ) - 1)`, and the corresponding length bound on `l₂`,
we have `p ≤ lowerProbBound r lam l₁ l₂ m`. -/
theorem lowerProbBound_ge_of_length_ge {r : ℕ} (hr : 2 ≤ r) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1 / 6) {l₁ l₂ m : ℕ} (hl : l₁ ≤ l₂) (hl₂ : 1 ≤ l₂) {p : ℝ} (hp : p < 1)
    (hden : 3 < lam * Real.exp 1 * Real.log (2 * (r : ℝ) - 1))
    (hl₂_ge :
      Real.exp 1 *
          ((Real.log (8 * (r : ℝ) * (m : ℝ) ^ 2) - Real.log (1 - p) -
              Real.log (2 * (r : ℝ) - 1)) /
            (lam * Real.exp 1 * Real.log (2 * (r : ℝ) - 1) - 3)) ≤
        (l₂ : ℝ)) :
    p ≤ lowerProbBound r lam l₁ l₂ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [lowerProbBound_zero]; exact hp.le
  · have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hl₂_pos : (0 : ℝ) < (l₂ : ℝ) := by exact_mod_cast hl₂
    have hb_pos : 0 < 2 * (r : ℝ) - 1 := two_mul_rank_sub_one_pos hr
    have h1p_pos : 0 < 1 - p := sub_pos.mpr hp
    have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
    set num : ℝ :=
      Real.log (8 * (r : ℝ) * (m : ℝ) ^ 2) - Real.log (1 - p) - Real.log (2 * (r : ℝ) - 1)
    set den : ℝ := lam * Real.exp 1 * Real.log (2 * (r : ℝ) - 1) - 3
    have hden_pos : 0 < den := sub_pos.mpr hden
    have hmul := mul_le_mul_of_nonneg_right hl₂_ge (div_pos hden_pos hexp_pos).le
    have hsimp_lhs : Real.exp 1 * (num / den) * (den / Real.exp 1) = num := by
      calc Real.exp 1 * (num / den) * (den / Real.exp 1)
          = (Real.exp 1 / Real.exp 1) * (den / den) * num := by ring
        _ = num := by rw [div_self hexp_pos.ne', div_self hden_pos.ne']; ring
    have hsimp_rhs :
        (l₂ : ℝ) * (den / Real.exp 1) =
          lam * (l₂ : ℝ) * Real.log (2 * (r : ℝ) - 1) - 3 * ((l₂ : ℝ) / Real.exp 1) := by
      calc (l₂ : ℝ) * ((lam * Real.exp 1 * Real.log (2 * (r : ℝ) - 1) - 3) / Real.exp 1)
          = lam * (l₂ : ℝ) * Real.log (2 * (r : ℝ) - 1) * (Real.exp 1 / Real.exp 1) -
              3 * ((l₂ : ℝ) / Real.exp 1) := by ring
        _ = lam * (l₂ : ℝ) * Real.log (2 * (r : ℝ) - 1) - 3 * ((l₂ : ℝ) / Real.exp 1) := by
            rw [div_self hexp_pos.ne', mul_one]
    rw [hsimp_lhs, hsimp_rhs] at hmul
    have hlog_l₂ := real_log_le_div_exp_one hl₂_pos
    have hlog_ineq :
        Real.log (8 * (r : ℝ) * (m : ℝ) ^ 2) + 3 * Real.log (l₂ : ℝ) +
            (-(lam * (l₂ : ℝ)) - 1) * Real.log (2 * (r : ℝ) - 1) ≤
          Real.log (1 - p) := by linarith
    have hlog_comb :
        Real.log (8 * (r : ℝ) * (m : ℝ) ^ 2) + 3 * Real.log (l₂ : ℝ) +
            (-(lam * (l₂ : ℝ)) - 1) * Real.log (2 * (r : ℝ) - 1) =
          Real.log (8 * (m : ℝ) ^ 2 * (r : ℝ) * (l₂ : ℝ) ^ 3 *
            (2 * (r : ℝ) - 1) ^ (-(lam * (l₂ : ℝ)) - 1)) := by
      rw [show 8 * (r : ℝ) * (m : ℝ) ^ 2 = 8 * (m : ℝ) ^ 2 * (r : ℝ) by ring,
        show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, ← Real.log_pow, ← Real.log_rpow hb_pos,
        ← Real.log_mul (by positivity : 8 * (m : ℝ) ^ 2 * (r : ℝ) ≠ 0) (pow_pos hl₂_pos 3).ne',
        ← Real.log_mul (by positivity : 8 * (m : ℝ) ^ 2 * (r : ℝ) * (l₂ : ℝ) ^ 3 ≠ 0)
          (Real.rpow_pos_of_pos hb_pos _).ne']
    rw [hlog_comb] at hlog_ineq
    have hexp_le := (Real.log_le_log_iff (by positivity) h1p_pos).mp hlog_ineq
    linarith [one_sub_lowerProbBound_le_cube hr hlam0 hlam1 hl hl₂ m]

/-- Repaired length-threshold lower bound on `smallCancProb`: for `2 ≤ Fintype.card α`,
`0 < lam ≤ 1 / 6`, `l₁ ≤ l₂`, `1 ≤ l₂`, `p < 1`, `3 < lam * Real.exp 1 * Real.log (2 * r - 1)`,
and the length bound on `l₂`, we have `p ≤ smallCancProb α lam l₁ l₂ m`. -/
theorem smallCancProb_ge_of_length_ge (α : Type*) [DecidableEq α] [Fintype α]
    (hr : 2 ≤ Fintype.card α) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 6)
    {l₁ l₂ m : ℕ} (hl : l₁ ≤ l₂) (hl₂ : 1 ≤ l₂) {p : ℝ} (hp : p < 1)
    (hden : 3 < lam * Real.exp 1 * Real.log (2 * (Fintype.card α : ℝ) - 1))
    (hl₂_ge :
      Real.exp 1 *
          ((Real.log (8 * (Fintype.card α : ℝ) * (m : ℝ) ^ 2) - Real.log (1 - p) -
              Real.log (2 * (Fintype.card α : ℝ) - 1)) /
            (lam * Real.exp 1 * Real.log (2 * (Fintype.card α : ℝ) - 1) - 3)) ≤
        (l₂ : ℝ)) :
    p ≤ smallCancProb α lam l₁ l₂ m :=
  (lowerProbBound_ge_of_length_ge hr hlam0 hlam1 hl hl₂ hp hden hl₂_ge).trans
    (lowerProbBound_le_smallCancProb α hr hlam0 hlam1 hl m)

/-- Rank-threshold lower bound on `lowerProbBound`: for `2 ≤ r`, `0 < lam ≤ 1 / 6`, `l₁ ≤ l₂`,
`1 ≤ l₂`, `p < 1`, and `(8 * m^2 * l₂^2 * (l₂ - l₁ + 1) / (1 - p)) ^ (1 / (lam * l₂)) ≤ r`,
we have `p ≤ lowerProbBound r lam l₁ l₂ m`. -/
theorem lowerProbBound_ge_of_rank_ge {r : ℕ} (hr : 2 ≤ r) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1 / 6) {l₁ l₂ m : ℕ} (hl : l₁ ≤ l₂) (hl₂ : 1 ≤ l₂) {p : ℝ} (hp : p < 1)
    (hr_ge :
      (8 * (m : ℝ) ^ 2 * (l₂ : ℝ) ^ 2 * ((l₂ : ℝ) - (l₁ : ℝ) + 1) / (1 - p)) ^
          (1 / (lam * (l₂ : ℝ))) ≤
        (r : ℝ)) :
    p ≤ lowerProbBound r lam l₁ l₂ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [lowerProbBound_zero]; exact hp.le
  · have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hb_ge_r : (r : ℝ) ≤ 2 * (r : ℝ) - 1 := by linarith
    have hb_pos : 0 < 2 * (r : ℝ) - 1 := two_mul_rank_sub_one_pos hr
    have hl_le : (l₁ : ℝ) ≤ (l₂ : ℝ) := by exact_mod_cast hl
    have hl₂_pos : (0 : ℝ) < (l₂ : ℝ) := by exact_mod_cast hl₂
    have h1p_pos : 0 < 1 - p := sub_pos.mpr hp
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hdiff_pos : 0 < (l₂ : ℝ) - (l₁ : ℝ) + 1 := by linarith
    set A : ℝ := 8 * (m : ℝ) ^ 2 * (l₂ : ℝ) ^ 2 * ((l₂ : ℝ) - (l₁ : ℝ) + 1) / (1 - p)
    have hA_pos : 0 < A := by positivity
    have hlam_l₂_pos : 0 < lam * (l₂ : ℝ) := mul_pos hlam0 hl₂_pos
    have hpow_le : A ≤ (r : ℝ) ^ (lam * (l₂ : ℝ)) := by
      have h := Real.rpow_le_rpow (Real.rpow_nonneg hA_pos.le _) hr_ge hlam_l₂_pos.le
      rwa [← Real.rpow_mul hA_pos.le, one_div_mul_cancel hlam_l₂_pos.ne', Real.rpow_one] at h
    have hinv_le : (r : ℝ) ^ (-(lam * (l₂ : ℝ))) ≤ 1 / A := by
      rw [Real.rpow_neg hr_pos.le, one_div]
      exact (inv_le_inv₀ (Real.rpow_pos_of_pos hr_pos _) hA_pos).mpr hpow_le
    have hr_bound :
        8 * (m : ℝ) ^ 2 * (l₂ : ℝ) ^ 2 * ((l₂ : ℝ) - (l₁ : ℝ) + 1) *
            (r : ℝ) ^ (-(lam * (l₂ : ℝ))) ≤ 1 - p := by
      have hA_inv : 8 * (m : ℝ) ^ 2 * (l₂ : ℝ) ^ 2 * ((l₂ : ℝ) - (l₁ : ℝ) + 1) * (1 / A) =
          1 - p := by
        dsimp only [A]; field_simp [h1p_pos.ne', hm_pos.ne', hl₂_pos.ne', hdiff_pos.ne']
      calc 8 * (m : ℝ) ^ 2 * (l₂ : ℝ) ^ 2 * ((l₂ : ℝ) - (l₁ : ℝ) + 1) *
              (r : ℝ) ^ (-(lam * (l₂ : ℝ)))
          ≤ 8 * (m : ℝ) ^ 2 * (l₂ : ℝ) ^ 2 * ((l₂ : ℝ) - (l₁ : ℝ) + 1) * (1 / A) :=
            mul_le_mul_of_nonneg_left hinv_le (by positivity)
        _ = 1 - p := hA_inv
    have hr_cmp :
        (r : ℝ) * (2 * (r : ℝ) - 1) ^ (-(lam * (l₂ : ℝ)) - 1) ≤ (r : ℝ) ^ (-(lam * (l₂ : ℝ))) := by
      have hratio : (r : ℝ) / (2 * (r : ℝ) - 1) ≤ 1 := (div_le_one hb_pos).mpr hb_ge_r
      have hrpow_cmp := Real.rpow_le_rpow_of_nonpos hr_pos hb_ge_r
        (by linarith : -(lam * (l₂ : ℝ)) ≤ 0)
      calc (r : ℝ) * (2 * (r : ℝ) - 1) ^ (-(lam * (l₂ : ℝ)) - 1)
          = ((r : ℝ) / (2 * (r : ℝ) - 1)) * (2 * (r : ℝ) - 1) ^ (-(lam * (l₂ : ℝ))) := by
            rw [Real.rpow_sub hb_pos, Real.rpow_one]; ring
        _ ≤ 1 * (2 * (r : ℝ) - 1) ^ (-(lam * (l₂ : ℝ))) :=
            mul_le_mul_of_nonneg_right hratio (Real.rpow_nonneg hb_pos.le _)
        _ ≤ (r : ℝ) ^ (-(lam * (l₂ : ℝ))) := by rw [one_mul]; exact hrpow_cmp
    have herr := one_sub_lowerProbBound_le hr hlam0 hlam1 hl hl₂ m
    have herr' :
        1 - lowerProbBound r lam l₁ l₂ m ≤
          8 * (m : ℝ) ^ 2 * (l₂ : ℝ) ^ 2 * ((l₂ : ℝ) - (l₁ : ℝ) + 1) *
            (r : ℝ) ^ (-(lam * (l₂ : ℝ))) :=
      (herr.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left hr_cmp (by positivity))
    linarith

/-- Rank-threshold lower bound on `smallCancProb`: for `2 ≤ Fintype.card α`, `0 < lam ≤ 1 / 6`,
`l₁ ≤ l₂`, `1 ≤ l₂`, `p < 1`, and the rank threshold bound, `p ≤ smallCancProb α lam l₁ l₂ m`. -/
theorem smallCancProb_ge_of_rank_ge (α : Type*) [DecidableEq α] [Fintype α]
    (hr : 2 ≤ Fintype.card α) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 6)
    {l₁ l₂ m : ℕ} (hl : l₁ ≤ l₂) (hl₂ : 1 ≤ l₂) {p : ℝ} (hp : p < 1)
    (hr_ge :
      (8 * (m : ℝ) ^ 2 * (l₂ : ℝ) ^ 2 * ((l₂ : ℝ) - (l₁ : ℝ) + 1) / (1 - p)) ^
          (1 / (lam * (l₂ : ℝ))) ≤
        (Fintype.card α : ℝ)) :
    p ≤ smallCancProb α lam l₁ l₂ m :=
  (lowerProbBound_ge_of_rank_ge hr hlam0 hlam1 hl hl₂ hp hr_ge).trans
    (lowerProbBound_le_smallCancProb α hr hlam0 hlam1 hl m)

/-- Combined repaired parameter-threshold lower bound (`prop:various-bounds`) on `lowerProbBound`:
if either the repaired length condition or the rank condition holds, then
`p ≤ lowerProbBound r lam l₁ l₂ m`. -/
theorem lowerProbBound_ge_of_length_or_rank {r : ℕ} (hr : 2 ≤ r) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1 / 6) {l₁ l₂ m : ℕ} (hl : l₁ ≤ l₂) (hl₂ : 1 ≤ l₂) {p : ℝ} (hp : p < 1)
    (h :
      (3 < lam * Real.exp 1 * Real.log (2 * (r : ℝ) - 1) ∧
        Real.exp 1 *
            ((Real.log (8 * (r : ℝ) * (m : ℝ) ^ 2) - Real.log (1 - p) -
                Real.log (2 * (r : ℝ) - 1)) /
              (lam * Real.exp 1 * Real.log (2 * (r : ℝ) - 1) - 3)) ≤
          (l₂ : ℝ)) ∨
      (8 * (m : ℝ) ^ 2 * (l₂ : ℝ) ^ 2 * ((l₂ : ℝ) - (l₁ : ℝ) + 1) / (1 - p)) ^
          (1 / (lam * (l₂ : ℝ))) ≤
        (r : ℝ)) :
    p ≤ lowerProbBound r lam l₁ l₂ m := by
  rcases h with ⟨hden, hl₂_ge⟩ | hr_ge
  · exact lowerProbBound_ge_of_length_ge hr hlam0 hlam1 hl hl₂ hp hden hl₂_ge
  · exact lowerProbBound_ge_of_rank_ge hr hlam0 hlam1 hl hl₂ hp hr_ge

/-- Combined repaired parameter-threshold lower bound (`prop:various-bounds`) on `smallCancProb`:
if either the repaired length condition or the rank condition holds, then
`p ≤ smallCancProb α lam l₁ l₂ m`. -/
theorem smallCancProb_ge_of_length_or_rank (α : Type*) [DecidableEq α] [Fintype α]
    (hr : 2 ≤ Fintype.card α) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 6)
    {l₁ l₂ m : ℕ} (hl : l₁ ≤ l₂) (hl₂ : 1 ≤ l₂) {p : ℝ} (hp : p < 1)
    (h :
      (3 < lam * Real.exp 1 * Real.log (2 * (Fintype.card α : ℝ) - 1) ∧
        Real.exp 1 *
            ((Real.log (8 * (Fintype.card α : ℝ) * (m : ℝ) ^ 2) - Real.log (1 - p) -
                Real.log (2 * (Fintype.card α : ℝ) - 1)) /
              (lam * Real.exp 1 * Real.log (2 * (Fintype.card α : ℝ) - 1) - 3)) ≤
          (l₂ : ℝ)) ∨
      (8 * (m : ℝ) ^ 2 * (l₂ : ℝ) ^ 2 * ((l₂ : ℝ) - (l₁ : ℝ) + 1) / (1 - p)) ^
          (1 / (lam * (l₂ : ℝ))) ≤
        (Fintype.card α : ℝ)) :
    p ≤ smallCancProb α lam l₁ l₂ m :=
  (lowerProbBound_ge_of_length_or_rank hr hlam0 hlam1 hl hl₂ hp h).trans
    (lowerProbBound_le_smallCancProb α hr hlam0 hlam1 hl m)

/-- Non-vacuity witness for the repaired first disjunct of `prop:various-bounds`: at `r = 1025`,
`lam = 1 / 6`, `l₁ = 1`, `l₂ = 20`, `m = 1`, `p = 1 / 2`, the denominator condition
`3 < lam * Real.exp 1 * Real.log (2 * r - 1)` and the length condition both hold, yielding
`1 / 2 ≤ lowerProbBound 1025 (1 / 6) 1 20 1 ≤ smallCancProb (Fin 1025) (1 / 6) 1 20 1`. -/
theorem prop_various_bounds_length_nonempty_witness :
    let r : ℕ := 1025
    let lam : ℝ := 1 / 6
    let l₁ : ℕ := 1
    let l₂ : ℕ := 20
    let m : ℕ := 1
    let p : ℝ := 1 / 2
    3 < lam * Real.exp 1 * Real.log (2 * (r : ℝ) - 1) ∧
      Real.exp 1 *
          ((Real.log (8 * (r : ℝ) * (m : ℝ) ^ 2) - Real.log (1 - p) -
              Real.log (2 * (r : ℝ) - 1)) /
            (lam * Real.exp 1 * Real.log (2 * (r : ℝ) - 1) - 3)) ≤
        (l₂ : ℝ) ∧
      p ≤ lowerProbBound r lam l₁ l₂ m ∧
      p ≤ smallCancProb (Fin r) lam l₁ l₂ m := by
  dsimp only
  have hlog_ge : 11 * Real.log 2 ≤ Real.log (2 * ((1025 : ℕ) : ℝ) - 1) := by
    calc
      11 * Real.log 2 = ((11 : ℕ) : ℝ) * Real.log 2 := by norm_num
      _ = Real.log ((2 : ℝ) ^ 11) := (Real.log_pow 2 11).symm
      _ ≤ Real.log (2 * ((1025 : ℕ) : ℝ) - 1) := Real.log_le_log (by positivity) (by norm_num)
  have hden_ge : 3.45 < (1 / 6 : ℝ) * Real.exp 1 * Real.log (2 * ((1025 : ℕ) : ℝ) - 1) := by
    have hlog_gt := (mul_lt_mul_of_pos_left Real.log_two_gt_d9 (by norm_num)).trans_le hlog_ge
    have hprod := mul_lt_mul'' Real.exp_one_gt_d9 hlog_gt (by norm_num) (by norm_num)
    linarith
  have hden : 3 < (1 / 6 : ℝ) * Real.exp 1 * Real.log (2 * ((1025 : ℕ) : ℝ) - 1) := by linarith
  have hnum_eq :
      Real.log (8 * ((1025 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) ^ 2) - Real.log (1 - (1 / 2 : ℝ)) -
          Real.log (2 * ((1025 : ℕ) : ℝ) - 1) =
        Real.log (16400 / 2049) := by
    rw [show (8 * ((1025 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) ^ 2 : ℝ) = 8200 by norm_num,
      show (1 - (1 / 2 : ℝ) : ℝ) = 1 / 2 by norm_num,
      show (2 * ((1025 : ℕ) : ℝ) - 1 : ℝ) = 2049 by norm_num,
      ← Real.log_div (by norm_num) (by norm_num), ← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  have hnum_lt :
      Real.log (8 * ((1025 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) ^ 2) - Real.log (1 - (1 / 2 : ℝ)) -
          Real.log (2 * ((1025 : ℕ) : ℝ) - 1) < 2.8 := by
    rw [hnum_eq]
    have hlog_le : Real.log (16400 / 2049) ≤ 4 * Real.log 2 := by
      calc Real.log (16400 / 2049) ≤ Real.log ((2 : ℝ) ^ 4) :=
            Real.log_le_log (by norm_num) (by norm_num)
        _ = 4 * Real.log 2 := by rw [Real.log_pow]; norm_num
    linarith [Real.log_two_lt_d9]
  have hl2_le :
      Real.exp 1 *
          ((Real.log (8 * ((1025 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) ^ 2) - Real.log (1 - (1 / 2 : ℝ)) -
              Real.log (2 * ((1025 : ℕ) : ℝ) - 1)) /
            ((1 / 6 : ℝ) * Real.exp 1 * Real.log (2 * ((1025 : ℕ) : ℝ) - 1) - 3)) ≤
        ((20 : ℕ) : ℝ) := by
    have hdiv_lt :
        (Real.log (8 * ((1025 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) ^ 2) - Real.log (1 - (1 / 2 : ℝ)) -
            Real.log (2 * ((1025 : ℕ) : ℝ) - 1)) /
            ((1 / 6 : ℝ) * Real.exp 1 * Real.log (2 * ((1025 : ℕ) : ℝ) - 1) - 3) ≤
          2.8 / 0.45 := div_le_div₀ (by norm_num) hnum_lt.le (by norm_num) (by linarith)
    exact (mul_le_mul Real.exp_one_lt_d9.le hdiv_lt
      (div_nonneg (by rw [hnum_eq]; exact Real.log_nonneg (by norm_num)) (by linarith))
      (by norm_num)).trans (by norm_num)
  exact ⟨hden, hl2_le,
    lowerProbBound_ge_of_length_ge (by omega) (by norm_num) (by norm_num) (by omega) (by omega)
      (by norm_num) hden hl2_le,
    smallCancProb_ge_of_length_ge (Fin 1025) (by simp) (by norm_num) (by norm_num) (by omega)
      (by omega) (by norm_num) (by simpa using hden) (by simpa using hl2_le)⟩

end VariousBoundsAndErratum3

section RelatorCountBounds

/-- Sufficient relator-count upper bound (`prop:sufficient bound on m`) for `lowerProbBound`,
generalized to all `m : ℕ`: when `2 ≤ r`, `0 < lam ≤ 1 / 6`, `1 ≤ l`, `p < 1`, and
`m ≤ √((1 - p) * (2r - 1)^(1 + λ l) / (8 r l^2))`, we have `p ≤ lowerProbBound r lam l l m`. -/
theorem lowerProbBound_ge_of_relatorCount_le {r l m : ℕ} (hr : 2 ≤ r) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1 / 6) (hl : 1 ≤ l) {p : ℝ} (hp : p < 1)
    (hm_le :
      (m : ℝ) ≤
        Real.sqrt ((1 - p) * (2 * (r : ℝ) - 1) ^ (1 + lam * (l : ℝ)) /
          (8 * (r : ℝ) * (l : ℝ) ^ 2))) :
    p ≤ lowerProbBound r lam l l m := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have hb_pos : 0 < 2 * (r : ℝ) - 1 := two_mul_rank_sub_one_pos hr
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp
  have hsq :
      (m : ℝ) ^ 2 ≤
        (1 - p) * (2 * (r : ℝ) - 1) ^ (1 + lam * (l : ℝ)) / (8 * (r : ℝ) * (l : ℝ) ^ 2) :=
    (pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le 2).trans_eq (Real.sq_sqrt (by positivity))
  have hmul : 8 * (m : ℝ) ^ 2 * (r : ℝ) * (l : ℝ) ^ 2 ≤
      (1 - p) * (2 * (r : ℝ) - 1) ^ (1 + lam * (l : ℝ)) := by
    have h := (le_div_iff₀ (by positivity : 0 < 8 * (r : ℝ) * (l : ℝ) ^ 2)).mp hsq; linarith
  have hpow_inv :
      (2 * (r : ℝ) - 1) ^ (1 + lam * (l : ℝ)) * (2 * (r : ℝ) - 1) ^ (-(lam * (l : ℝ)) - 1) = 1 := by
    rw [← Real.rpow_add hb_pos, show (1 + lam * (l : ℝ)) + (-(lam * (l : ℝ)) - 1) = 0 by ring,
      Real.rpow_zero]
  have hbound :
      8 * (m : ℝ) ^ 2 * (r : ℝ) * (l : ℝ) ^ 2 * ((l : ℝ) - (l : ℝ) + 1) *
          (2 * (r : ℝ) - 1) ^ (-(lam * (l : ℝ)) - 1) ≤ 1 - p :=
    calc 8 * (m : ℝ) ^ 2 * (r : ℝ) * (l : ℝ) ^ 2 * ((l : ℝ) - (l : ℝ) + 1) *
            (2 * (r : ℝ) - 1) ^ (-(lam * (l : ℝ)) - 1)
        = (8 * (m : ℝ) ^ 2 * (r : ℝ) * (l : ℝ) ^ 2) *
            (2 * (r : ℝ) - 1) ^ (-(lam * (l : ℝ)) - 1) := by ring
      _ ≤ ((1 - p) * (2 * (r : ℝ) - 1) ^ (1 + lam * (l : ℝ))) *
            (2 * (r : ℝ) - 1) ^ (-(lam * (l : ℝ)) - 1) :=
          mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hb_pos.le _)
      _ = 1 - p := by rw [mul_assoc, hpow_inv, mul_one]
  linarith [one_sub_lowerProbBound_le hr hlam0 hlam1 le_rfl hl m]

/-- Sufficient relator-count upper bound (`prop:sufficient bound on m`) for `smallCancProb`,
generalized to all `m : ℕ`: when `2 ≤ Fintype.card α`, `0 < lam ≤ 1 / 6`, `1 ≤ l`, `p < 1`, and
`m ≤ √((1 - p) * (2r - 1)^(1 + λ l) / (8 r l^2))`, we have `p ≤ smallCancProb α lam l l m`. -/
theorem smallCancProb_ge_of_relatorCount_le (α : Type*) [DecidableEq α] [Fintype α]
    (hr : 2 ≤ Fintype.card α) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 6)
    {l m : ℕ} (hl : 1 ≤ l) {p : ℝ} (hp : p < 1)
    (hm_le :
      (m : ℝ) ≤
        Real.sqrt ((1 - p) * (2 * (Fintype.card α : ℝ) - 1) ^ (1 + lam * (l : ℝ)) /
          (8 * (Fintype.card α : ℝ) * (l : ℝ) ^ 2))) :
    p ≤ smallCancProb α lam l l m :=
  (lowerProbBound_ge_of_relatorCount_le hr hlam0 hlam1 hl hp hm_le).trans
    (lowerProbBound_le_smallCancProb α hr hlam0 hlam1 le_rfl m)

/-- Necessary relator-count upper bound (`prop:necessary bound on m`) from `upperProbBound`:
if `2 ≤ r`, `1 ≤ l`, `0 < lam`, `0 < p`, and `p ≤ upperProbBound r lam l m`, then
`(m : ℝ) ≤ 1 + 2 * √(ln(1/p) * (2r - 1)^(1 + ⌈λ l⌉) / (2 l (r - 1)))`. -/
theorem relatorCount_le_of_upperProbBound_ge {r l m : ℕ} {lam p : ℝ} (hr : 2 ≤ r) (hl : 1 ≤ l)
    (hlam0 : 0 < lam) (hp0 : 0 < p) (hp : p ≤ upperProbBound r lam l m) :
    (m : ℝ) ≤
      1 + 2 * Real.sqrt
        (Real.log (1 / p) * (2 * (r : ℝ) - 1) ^ (1 + Nat.ceil (lam * (l : ℝ))) /
          (2 * (l : ℝ) * ((r : ℝ) - 1))) := by
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · have hm1 : (m : ℝ) ≤ 1 := by exact_mod_cast (by omega : m ≤ 1)
    linarith [Real.sqrt_nonneg (Real.log (1 / p) *
      (2 * (r : ℝ) - 1) ^ (1 + Nat.ceil (lam * (l : ℝ))) / (2 * (l : ℝ) * ((r : ℝ) - 1)))]
  · have hfr : 2 * m * l ≤ frCount r (Nat.ceil (lam * (l : ℝ))) := by
      by_contra hlt
      have hlt' : frCount r (Nat.ceil (lam * (l : ℝ))) < 2 * m * l := Nat.lt_of_not_ge hlt
      have hub0 : upperProbBound r lam l m = 0 := by rw [upperProbBound_def]; simp [hlt']
      linarith
    set m' : ℕ := m / 2
    have hm'_pos : 1 ≤ m' := by omega
    have hm_le : (m : ℝ) ≤ 1 + 2 * (m' : ℝ) := by exact_mod_cast (by omega : m ≤ 1 + 2 * m')
    set c : ℕ := Nat.ceil (lam * (l : ℝ))
    have hb_pos : 0 < 2 * (r : ℝ) - 1 := two_mul_rank_sub_one_pos hr
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by linarith
    have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
    have hcr_pos : (0 : ℝ) < (crCount r l : ℝ) := Nat.cast_pos.mpr (crCount_pos r l)
    have homega_pos : 0 < upperOmega r lam l (m' + 1) :=
      upperOmega_pos hr hl hlam0 hfr (by omega)
    have homega_eq :
        upperOmega r lam l (m' + 1) =
          (crCount r l : ℝ) - 4 * (m' : ℝ) * (l : ℝ) * ((r : ℝ) - 1) *
            (2 * (r : ℝ) - 1) ^ ((l : ℤ) - (c : ℤ) - 1) := by rw [upperOmega_def]; push_cast; ring
    set x : ℝ :=
      4 * (m' : ℝ) * (l : ℝ) * ((r : ℝ) - 1) * (2 * (r : ℝ) - 1) ^ ((l : ℤ) - (c : ℤ) - 1) /
        (crCount r l : ℝ)
    have h1x_eq : 1 - x = upperOmega r lam l (m' + 1) / (crCount r l : ℝ) := by
      rw [homega_eq]; dsimp only [x]; field_simp [hcr_pos.ne']
    have h1x_pos : 0 < 1 - x := by rw [h1x_eq]; exact div_pos homega_pos hcr_pos
    have hp_pow : p ≤ (1 - x) ^ m' := by
      have hrhs : ((crCount r l : ℝ) ^ m')⁻¹ * (upperOmega r lam l (m' + 1)) ^ m' =
          (1 - x) ^ m' := by rw [h1x_eq, div_pow, inv_mul_eq_div]
      rw [← hrhs, homega_eq]; exact hp.trans (upperProbBound_le_rough_upper hr hl hlam0 hfr)
    have hlog_p : Real.log p ≤ (m' : ℝ) * Real.log (1 - x) := by
      have h1 := Real.log_le_log hp0 hp_pow; rwa [Real.log_pow] at h1
    have hmx_le : (m' : ℝ) * x ≤ Real.log (1 / p) := by
      rw [one_div, Real.log_inv]
      linarith [mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos h1x_pos] :
        Real.log (1 - x) ≤ -x) (Nat.cast_nonneg m')]
    have hcr_le : (crCount r l : ℝ) ≤ 2 * (2 * (r : ℝ) - 1) ^ l := by
      have hnat : (crCount r l : ℝ) ≤ ((2 * (2 * r - 1) ^ l : ℕ) : ℝ) := by
        exact_mod_cast crCount_le_two_mul_pow (by omega : 1 ≤ r) l
      push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * r)] at hnat; exact hnat
    have hpow_z :
        (2 * (r : ℝ) - 1) ^ ((l : ℤ) - (c : ℤ) - 1) / (2 * (r : ℝ) - 1) ^ l =
          ((2 * (r : ℝ) - 1) ^ (1 + c))⁻¹ := by
      rw [← zpow_natCast (2 * (r : ℝ) - 1) l, ← zpow_natCast (2 * (r : ℝ) - 1) (1 + c),
        ← zpow_neg, ← zpow_sub₀ hb_pos.ne']; congr 1; omega
    have hstep_cr :
        (m' : ℝ) ^ 2 * (2 * (l : ℝ) * ((r : ℝ) - 1)) / (2 * (r : ℝ) - 1) ^ (1 + c) ≤
          (m' : ℝ) * x := by
      have hnum_nn : 0 ≤ 4 * (m' : ℝ) * (l : ℝ) * ((r : ℝ) - 1) *
          (2 * (r : ℝ) - 1) ^ ((l : ℤ) - (c : ℤ) - 1) := by positivity
      calc (m' : ℝ) ^ 2 * (2 * (l : ℝ) * ((r : ℝ) - 1)) / (2 * (r : ℝ) - 1) ^ (1 + c)
          = (m' : ℝ) * (4 * (m' : ℝ) * (l : ℝ) * ((r : ℝ) - 1) *
              (2 * (r : ℝ) - 1) ^ ((l : ℤ) - (c : ℤ) - 1) / (2 * (2 * (r : ℝ) - 1) ^ l)) := by
            rw [show 4 * (m' : ℝ) * (l : ℝ) * ((r : ℝ) - 1) *
                (2 * (r : ℝ) - 1) ^ ((l : ℤ) - (c : ℤ) - 1) / (2 * (2 * (r : ℝ) - 1) ^ l) =
              2 * (m' : ℝ) * (l : ℝ) * ((r : ℝ) - 1) *
                ((2 * (r : ℝ) - 1) ^ ((l : ℤ) - (c : ℤ) - 1) / (2 * (r : ℝ) - 1) ^ l) by ring,
              hpow_z]; ring
        _ ≤ (m' : ℝ) * x := by gcongr; exact div_le_div_of_nonneg_left hnum_nn hcr_pos hcr_le
    have hm'_sq : (m' : ℝ) ^ 2 ≤
        Real.log (1 / p) * (2 * (r : ℝ) - 1) ^ (1 + c) / (2 * (l : ℝ) * ((r : ℝ) - 1)) := by
      rw [le_div_iff₀ (by positivity : 0 < 2 * (l : ℝ) * ((r : ℝ) - 1))]
      exact (div_le_iff₀ (pow_pos hb_pos _)).mp (hstep_cr.trans hmx_le)
    linarith [Real.le_sqrt_of_sq_le hm'_sq]

/-- Necessary relator-count upper bound (`prop:necessary bound on m`) from `smallCancProb`:
if `2 ≤ Fintype.card α`, `1 ≤ l`, `0 < lam ≤ 1`, `0 < p`, and `p ≤ smallCancProb α lam l l m`,
then `(m : ℝ) ≤ 1 + 2 * √(ln(1/p) * (2r - 1)^(1 + ⌈λ l⌉) / (2 l (r - 1)))`. -/
theorem relatorCount_le_of_smallCancProb_ge (α : Type*) [DecidableEq α] [Fintype α]
    (hr : 2 ≤ Fintype.card α) {l m : ℕ} {lam p : ℝ} (hl : 1 ≤ l) (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1) (hp0 : 0 < p) (hp : p ≤ smallCancProb α lam l l m) :
    (m : ℝ) ≤
      1 + 2 * Real.sqrt
        (Real.log (1 / p) * (2 * (Fintype.card α : ℝ) - 1) ^ (1 + Nat.ceil (lam * (l : ℝ))) /
          (2 * (l : ℝ) * ((Fintype.card α : ℝ) - 1))) :=
  relatorCount_le_of_upperProbBound_ge hr hl hlam0 hp0
    (hp.trans (smallCancProb_le_upperProbBound α hr hlam0 hlam1 hl m))

end RelatorCountBounds

section UpperTheorem

/-- Exact positivity characterization of `upperProbBound`: for `2 ≤ r`, `1 ≤ l`, and `0 < lam`,
`0 < upperProbBound r lam l m` iff `2 * m * l ≤ frCount r (Nat.ceil (lam * l))`. -/
theorem upperProbBound_pos_iff {r l : ℕ} {lam : ℝ} (hr : 2 ≤ r) (hl : 1 ≤ l) (hlam0 : 0 < lam)
    (m : ℕ) :
    0 < upperProbBound r lam l m ↔ 2 * m * l ≤ frCount r (Nat.ceil (lam * (l : ℝ))) := by
  refine ⟨fun hpos ↦ ?_, upperProbBound_pos hr hl hlam0⟩
  by_contra hnot
  have hlt : frCount r (Nat.ceil (lam * (l : ℝ))) < 2 * m * l := Nat.lt_of_not_ge hnot
  have h0 : upperProbBound r lam l m = 0 := by rw [upperProbBound_def]; simp [hlt]
  linarith

/-- Quantitative logarithmic lower bound (`thm:upper`) on `Real.log (1 / upperProbBound r lam l m)`
when `2 ≤ r`, `1 ≤ l`, `0 < lam`, `1 ≤ m`, and `0 < upperProbBound r lam l m`. -/
theorem log_inv_upperProbBound_ge {r l m : ℕ} {lam : ℝ} (hr : 2 ≤ r) (hl : 1 ≤ l)
    (hlam0 : 0 < lam) (hm : 1 ≤ m) (hpos : 0 < upperProbBound r lam l m) :
    (1 / 8 : ℝ) * ((m : ℝ) - 1) ^ 2 * (l : ℝ) *
        (2 * (r : ℝ) - 1) ^ (-(Nat.ceil (lam * (l : ℝ)) : ℤ)) ≤
      Real.log (1 / upperProbBound r lam l m) := by
  set p := upperProbBound r lam l m
  set c := Nat.ceil (lam * (l : ℝ))
  have hm_le := relatorCount_le_of_upperProbBound_ge hr hl hlam0 hpos le_rfl
  have hm1_nn : 0 ≤ (m : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hm)
  have hlog_nn : 0 ≤ Real.log (1 / p) :=
    Real.log_nonneg ((one_le_div hpos).mpr (upperProbBound_le_one hr hl hlam0 m))
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have hb_pos : 0 < 2 * (r : ℝ) - 1 := two_mul_rank_sub_one_pos hr
  have hsq : ((m : ℝ) - 1) ^ 2 ≤
      4 * (Real.log (1 / p) * (2 * (r : ℝ) - 1) ^ (1 + c) / (2 * (l : ℝ) * ((r : ℝ) - 1))) := by
    have hpow := pow_le_pow_left₀ hm1_nn (by linarith : (m : ℝ) - 1 ≤ 2 * Real.sqrt
      (Real.log (1 / p) * (2 * (r : ℝ) - 1) ^ (1 + c) / (2 * (l : ℝ) * ((r : ℝ) - 1)))) 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hpow; linarith
  have hstep1 : (1 / 4 : ℝ) * ((m : ℝ) - 1) ^ 2 * (l : ℝ) * (2 * ((r : ℝ) - 1)) /
      (2 * (r : ℝ) - 1) ^ (1 + c) ≤ Real.log (1 / p) := by
    rw [div_le_iff₀ (pow_pos hb_pos _)]
    have hmul := (le_div_iff₀ (by positivity : 0 < 2 * (l : ℝ) * ((r : ℝ) - 1))).mp
      (by linarith [hsq] : ((m : ℝ) - 1) ^ 2 / 4 ≤
        Real.log (1 / p) * (2 * (r : ℝ) - 1) ^ (1 + c) / (2 * (l : ℝ) * ((r : ℝ) - 1)))
    linarith
  have hr_half : (1 / 2 : ℝ) * (2 * (r : ℝ) - 1) ≤ 2 * ((r : ℝ) - 1) := by linarith
  have hpow_z :
      (2 * (r : ℝ) - 1) / (2 * (r : ℝ) - 1) ^ (1 + c) = (2 * (r : ℝ) - 1) ^ (-(c : ℤ)) := by
    rw [pow_add, pow_one, div_mul_eq_div_div, div_self hb_pos.ne', one_div, zpow_neg, zpow_natCast]
  calc (1 / 8 : ℝ) * ((m : ℝ) - 1) ^ 2 * (l : ℝ) * (2 * (r : ℝ) - 1) ^ (-(c : ℤ))
      = (1 / 4 : ℝ) * ((m : ℝ) - 1) ^ 2 * (l : ℝ) * ((1 / 2 : ℝ) * (2 * (r : ℝ) - 1)) /
          (2 * (r : ℝ) - 1) ^ (1 + c) := by rw [← hpow_z]; ring
    _ ≤ (1 / 4 : ℝ) * ((m : ℝ) - 1) ^ 2 * (l : ℝ) * (2 * ((r : ℝ) - 1)) /
          (2 * (r : ℝ) - 1) ^ (1 + c) := by gcongr
    _ ≤ Real.log (1 / p) := hstep1

/-- Variant of `log_inv_upperProbBound_ge` assuming `2 * m * l ≤ frCount r (Nat.ceil (lam * l))`
instead of `0 < upperProbBound r lam l m`. -/
theorem log_inv_upperProbBound_ge_of_frCount {r l m : ℕ} {lam : ℝ} (hr : 2 ≤ r) (hl : 1 ≤ l)
    (hlam0 : 0 < lam) (hm : 1 ≤ m)
    (hfr : 2 * m * l ≤ frCount r (Nat.ceil (lam * (l : ℝ)))) :
    (1 / 8 : ℝ) * ((m : ℝ) - 1) ^ 2 * (l : ℝ) *
        (2 * (r : ℝ) - 1) ^ (-(Nat.ceil (lam * (l : ℝ)) : ℤ)) ≤
      Real.log (1 / upperProbBound r lam l m) :=
  log_inv_upperProbBound_ge hr hl hlam0 hm (upperProbBound_pos hr hl hlam0 hfr)

/-- Unconditional extended-real version of `thm:upper` valid for all `2 ≤ r`, `1 ≤ l`,
`0 < lam`, and `1 ≤ m`, sending `upperProbBound = 0` to `⊤ : EReal`. -/
theorem ereal_log_inv_upperProbBound_ge {r l m : ℕ} {lam : ℝ} (hr : 2 ≤ r) (hl : 1 ≤ l)
    (hlam0 : 0 < lam) (hm : 1 ≤ m) :
    (((1 / 8 : ℝ) * ((m : ℝ) - 1) ^ 2 * (l : ℝ) *
        (2 * (r : ℝ) - 1) ^ (-(Nat.ceil (lam * (l : ℝ)) : ℤ)) : ℝ) : EReal) ≤
      if upperProbBound r lam l m = 0 then (⊤ : EReal)
      else ((Real.log (1 / upperProbBound r lam l m) : ℝ) : EReal) := by
  by_cases h0 : upperProbBound r lam l m = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte, EReal.coe_le_coe_iff]
    exact log_inv_upperProbBound_ge hr hl hlam0 hm
      (lt_of_le_of_ne (upperProbBound_nonneg hr hl hlam0 m) (Ne.symm h0))

/-- Zero-guard hazard witness for `thm:upper`: at `r = 2`, `lam = 1 / 6`, `l = 1`, `m = 3`,
`upperProbBound 2 (1 / 6) 1 3 = 0`, so Mathlib's totalized `Real.log (1 / 0) = 0` fails the
unguarded logarithmic bound `0 < 1 / 6`. -/
theorem log_inv_upperProbBound_zero_hazard_witness :
    upperProbBound 2 (1 / 6) 1 3 = 0 ∧
      Real.log (1 / upperProbBound 2 (1 / 6) 1 3) = 0 ∧
      (1 / 8 : ℝ) * ((3 : ℝ) - 1) ^ 2 * (1 : ℝ) *
          (2 * (2 : ℝ) - 1) ^ (-(Nat.ceil ((1 / 6 : ℝ) * (1 : ℕ)) : ℤ)) = 1 / 6 ∧
      Real.log (1 / upperProbBound 2 (1 / 6) 1 3) <
        (1 / 8 : ℝ) * ((3 : ℝ) - 1) ^ 2 * (1 : ℝ) *
          (2 * (2 : ℝ) - 1) ^ (-(Nat.ceil ((1 / 6 : ℝ) * (1 : ℕ)) : ℤ)) := by
  have hc : Nat.ceil ((1 / 6 : ℝ) * ((1 : ℕ) : ℝ)) = 1 :=
    (Nat.ceil_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  have hfr : frCount 2 (Nat.ceil ((1 / 6 : ℝ) * ((1 : ℕ) : ℝ))) < 2 * 3 * 1 := by
    rw [hc, frCount_succ]; norm_num
  have hub : upperProbBound 2 (1 / 6) 1 3 = 0 := by
    rw [upperProbBound_def]
    simp only [show frCount 2 (Nat.ceil ((1 / 6 : ℝ) * (1 : ℕ))) < 2 * 3 * 1 from hfr, ↓reduceIte]
  have hlog : Real.log (1 / upperProbBound 2 (1 / 6) 1 3) = 0 := by
    rw [hub, div_zero, Real.log_zero]
  have hrhs :
      (1 / 8 : ℝ) * ((3 : ℝ) - 1) ^ 2 * (1 : ℝ) *
          (2 * (2 : ℝ) - 1) ^ (-(Nat.ceil ((1 / 6 : ℝ) * (1 : ℕ)) : ℤ)) = 1 / 6 := by
    rw [hc]; norm_num
  exact ⟨hub, hlog, hrhs, by rw [hlog, hrhs]; norm_num⟩

/-- Non-triviality of `upperProbBound` (`thm:upper` line 79): whenever `2 ≤ r`, `1 ≤ l`,
`0 < lam`, and `2 ≤ m`, `upperProbBound r lam l m < 1`. -/
theorem upperProbBound_lt_one_of_two_le {r l m : ℕ} {lam : ℝ} (hr : 2 ≤ r) (hl : 1 ≤ l)
    (hlam0 : 0 < lam) (hm : 2 ≤ m) :
    upperProbBound r lam l m < 1 := by
  by_cases h0 : upperProbBound r lam l m = 0
  · rw [h0]; norm_num
  · have hpos : 0 < upperProbBound r lam l m :=
      lt_of_le_of_ne (upperProbBound_nonneg hr hl hlam0 m) (Ne.symm h0)
    have hlog := log_inv_upperProbBound_ge hr hl hlam0 (by omega : 1 ≤ m) hpos
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hm)
    have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
    have hb_pos : 0 < 2 * (r : ℝ) - 1 := two_mul_rank_sub_one_pos hr
    have hone_lt : 1 < 1 / upperProbBound r lam l m :=
      (Real.log_pos_iff (one_div_pos.mpr hpos).le).mp (lt_of_lt_of_le (by positivity) hlog)
    rwa [lt_div_iff₀ hpos, one_mul] at hone_lt

/-- Equal-length limit of `lowerProbBound r lam l l m` as `l → ∞` for fixed `2 ≤ r`,
`0 < lam ≤ 1 / 6`, and `m : ℕ`. -/
theorem tendsto_lowerProbBound_self {r : ℕ} (hr : 2 ≤ r) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1 / 6) (m : ℕ) :
    Filter.Tendsto (fun l ↦ lowerProbBound r lam l l m) Filter.atTop (nhds 1) := by
  set b : ℝ := 2 * (r : ℝ) - 1
  have hb1 : 1 < b := two_mul_rank_sub_one_gt_one hr
  have hb0 : 0 < b := two_mul_rank_sub_one_pos hr
  have hlog : 0 < lam * Real.log b := mul_pos hlam0 (Real.log_pos hb1)
  have hlim_exp : Filter.Tendsto (fun l : ℕ ↦ (8 * (m : ℝ) ^ 2 * (r : ℝ) * b⁻¹) *
      ((l : ℝ) ^ (2 : ℝ) * Real.exp (-(lam * Real.log b) * (l : ℝ)))) Filter.atTop (nhds 0) := by
    have hcore := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (lam * Real.log b) hlog).comp
      tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, mul_zero] using
      hcore.const_mul (8 * (m : ℝ) ^ 2 * (r : ℝ) * b⁻¹)
  have hlim_err :
      Filter.Tendsto (fun l : ℕ ↦ 1 - lowerProbBound r lam l l m) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_exp
      (Filter.Eventually.of_forall fun l ↦ by
        linarith [lowerProbBound_le_one (by omega : 1 ≤ r) lam l l m]) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with l hl
    have herr := one_sub_lowerProbBound_le hr hlam0 hlam1 le_rfl hl m
    have hpow_eq : b ^ (-(lam * (l : ℝ)) - 1) =
        b⁻¹ * Real.exp (-(lam * Real.log b) * (l : ℝ)) := by
      rw [sub_eq_add_neg, Real.rpow_add hb0, Real.rpow_neg_one, Real.rpow_def_of_pos hb0, mul_comm]
      congr 2; ring
    exact herr.trans_eq (by
      rw [show (l : ℝ) - (l : ℝ) + 1 = 1 by ring, mul_one, hpow_eq,
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring)
  rw [show (fun l ↦ lowerProbBound r lam l l m) = fun l ↦ 1 - (1 - lowerProbBound r lam l l m)
    from funext fun l ↦ by ring]
  simpa only [sub_zero] using tendsto_const_nhds.sub hlim_err

/-- Asymptotic convergence (`thm:upper`) `upperProbBound r lam l m → 1` as `l → ∞` for fixed
`2 ≤ r`, `0 < lam ≤ 1 / 6`, and `m : ℕ`. -/
theorem tendsto_upperProbBound {r : ℕ} (hr : 2 ≤ r) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1 / 6) (m : ℕ) :
    Filter.Tendsto (fun l ↦ upperProbBound r lam l m) Filter.atTop (nhds 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_lowerProbBound_self hr hlam0 hlam1 m)
    tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with l hl
    have hcard : 2 ≤ Fintype.card (Fin r) := by simpa using hr
    have h1 := lowerProbBound_le_smallCancProb (Fin r) hcard hlam0 hlam1 (le_refl l) m
    have h2 := smallCancProb_le_upperProbBound (Fin r) hcard hlam0 (hlam1.trans (by norm_num)) hl m
    rw [Fintype.card_fin] at h1 h2; exact h1.trans h2
  · filter_upwards [Filter.eventually_ge_atTop 1] with l hl
    exact upperProbBound_le_one hr hl hlam0 m

/-- Asymptotic convergence (`thm:upper`) `Real.log (1 / upperProbBound r lam l m) → 0` as
`l → ∞` for fixed `2 ≤ r`, `0 < lam ≤ 1 / 6`, and `m : ℕ`. -/
theorem tendsto_log_inv_upperProbBound {r : ℕ} (hr : 2 ≤ r) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1 / 6) (m : ℕ) :
    Filter.Tendsto (fun l ↦ Real.log (1 / upperProbBound r lam l m)) Filter.atTop (nhds 0) := by
  have hinv : Filter.Tendsto (fun l ↦ 1 / upperProbBound r lam l m) Filter.atTop (nhds 1) := by
    simpa only [one_div, inv_one] using (tendsto_upperProbBound hr hlam0 hlam1 m).inv₀ one_ne_zero
  simpa only [Function.comp_def, Real.log_one] using
    (Real.continuousAt_log one_ne_zero).tendsto.comp hinv

/-- For fixed `2 ≤ r`, `0 < lam`, and `m : ℕ`, `upperProbBound r lam l m` is eventually strictly
positive as `l → ∞`. -/
theorem eventually_upperProbBound_pos {r : ℕ} (hr : 2 ≤ r) {lam : ℝ} (hlam0 : 0 < lam) (m : ℕ) :
    ∀ᶠ l in Filter.atTop, 0 < upperProbBound r lam l m := by
  set b : ℝ := 2 * (r : ℝ) - 1
  have hb1 : 1 < b := two_mul_rank_sub_one_gt_one hr
  have hb0 : 0 < b := two_mul_rank_sub_one_pos hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hlog : 0 < lam * Real.log b := mul_pos hlam0 (Real.log_pos hb1)
  have hlim : Filter.Tendsto (fun l : ℕ ↦ (l : ℝ) * Real.exp (-(lam * Real.log b) * (l : ℝ)))
      Filter.atTop (nhds 0) := by
    have hcore := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (lam * Real.log b) hlog).comp
      tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, Real.rpow_one] using hcore
  have hev_small := hlim.eventually (gt_mem_nhds (by positivity : 0 < (r : ℝ) / ((m : ℝ) * b + 1)))
  filter_upwards [Filter.eventually_ge_atTop 1, hev_small] with l hl hl_small
  set c : ℕ := Nat.ceil (lam * (l : ℝ))
  have hc1 : 1 ≤ c := Nat.ceil_pos.mpr (mul_pos hlam0 (Nat.cast_pos.mpr hl))
  have hpow_le : b ^ (lam * (l : ℝ)) * b⁻¹ ≤ b ^ (c - 1) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hb0, ← Real.rpow_natCast b (c - 1)]
    refine Real.rpow_le_rpow_of_exponent_le hb1.le ?_
    rw [Nat.cast_sub hc1, Nat.cast_one]; linarith [Nat.le_ceil (lam * (l : ℝ))]
  have hexp_eq : Real.exp (-(lam * Real.log b) * (l : ℝ)) = (b ^ (lam * (l : ℝ)))⁻¹ := by
    rw [Real.rpow_def_of_pos hb0, ← Real.exp_neg]; congr 1; ring
  have hmul : ((m : ℝ) * b + 1) * (l : ℝ) < (r : ℝ) * b ^ (lam * (l : ℝ)) := by
    have hp1 : 0 < b ^ (lam * (l : ℝ)) := Real.rpow_pos_of_pos hb0 _
    have hp2 : 0 < (m : ℝ) * b + 1 := by positivity
    rw [hexp_eq] at hl_small
    have h1 := mul_lt_mul_of_pos_right hl_small (mul_pos hp1 hp2)
    have hlhs : (l : ℝ) * (b ^ (lam * (l : ℝ)))⁻¹ * (b ^ (lam * (l : ℝ)) * ((m : ℝ) * b + 1)) =
        ((m : ℝ) * b + 1) * (l : ℝ) := by field_simp [hp1.ne']
    have hrhs : (r : ℝ) / ((m : ℝ) * b + 1) * (b ^ (lam * (l : ℝ)) * ((m : ℝ) * b + 1)) =
        (r : ℝ) * b ^ (lam * (l : ℝ)) := by field_simp [hp2.ne']
    linarith
  have hfr_real : ((2 * m * l : ℕ) : ℝ) ≤ (frCount r c : ℝ) := by
    rw [frCount_eq_frFormula r hc1, frFormula_def]; push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * r)]
    have hmb : (m : ℝ) * (l : ℝ) ≤ (r : ℝ) * b ^ (c - 1) := by
      have hmb' : (m : ℝ) * b * (l : ℝ) ≤ (r : ℝ) * b ^ (lam * (l : ℝ)) := by
        linarith [(Nat.cast_nonneg l : 0 ≤ (l : ℝ))]
      calc (m : ℝ) * (l : ℝ) = ((m : ℝ) * b * (l : ℝ)) * b⁻¹ := by field_simp [hb0.ne']
        _ ≤ ((r : ℝ) * b ^ (lam * (l : ℝ))) * b⁻¹ :=
            mul_le_mul_of_nonneg_right hmb' (inv_nonneg.mpr hb0.le)
        _ = (r : ℝ) * (b ^ (lam * (l : ℝ)) * b⁻¹) := by ring
        _ ≤ (r : ℝ) * b ^ (c - 1) := mul_le_mul_of_nonneg_left hpow_le hr_pos.le
    linarith
  exact upperProbBound_pos hr hl hlam0 (by exact_mod_cast hfr_real)

end UpperTheorem

section RelatorLengthPlateaus

/-- Plateau characterization (`sec:relator-length`) for `Nat.ceil (lam * l)`: for `0 < lam` and
`l₁ l : ℕ`, `Nat.ceil (lam * l) = l₁ + 1 ↔ (l₁ : ℝ) / lam < l ∧ l ≤ (l₁ + 1 : ℕ) / lam`. -/
theorem ceil_mul_eq_succ_iff {lam : ℝ} (hlam0 : 0 < lam) (l₁ l : ℕ) :
    Nat.ceil (lam * (l : ℝ)) = l₁ + 1 ↔
      (l₁ : ℝ) / lam < (l : ℝ) ∧ (l : ℝ) ≤ ((l₁ + 1 : ℕ) : ℝ) / lam := by
  rw [Nat.ceil_eq_iff (by omega : l₁ + 1 ≠ 0), Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
    ← Nat.cast_add_one, div_lt_iff₀ hlam0, le_div_iff₀ hlam0, mul_comm (l : ℝ) lam]

/-- Inverse-integer plateau specialization (`sec:relator-length`): for `1 ≤ q` and
`q * k + 1 ≤ l < q * (k + 1) + 1`, `Nat.ceil ((1 / q) * l) = k + 1`. -/
theorem ceil_inv_nat_mul_eq_succ {q k l : ℕ} (hq : 1 ≤ q) (hlo : q * k + 1 ≤ l)
    (hhi : l < q * (k + 1) + 1) :
    Nat.ceil ((1 / (q : ℝ)) * (l : ℝ)) = k + 1 := by
  have hlam0 : (0 : ℝ) < 1 / (q : ℝ) := one_div_pos.mpr (by exact_mod_cast hq)
  rw [ceil_mul_eq_succ_iff hlam0 k l]
  exact ⟨by rw [one_div, div_inv_eq_mul, mul_comm]; exact_mod_cast (by omega : q * k < l),
    by rw [one_div, div_inv_eq_mul, mul_comm]; exact_mod_cast (by omega : l ≤ q * (k + 1))⟩

private lemma not_isProperPower_of_length_one {α : Type*} [DecidableEq α] {w : FreeGroup α}
    (hw : w.toWord.length = 1) : ¬ Group.IsProperPower w := by
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hw
  rw [show w = mk [a] by rw [← mk_toWord (x := w), ha]]
  rcases a with ⟨x, _ | _⟩
  · change ¬ Group.IsProperPower (of x)⁻¹
    rw [Group.isProperPower_inv]; exact not_isProperPower_of x
  · change ¬ Group.IsProperPower (of x); exact not_isProperPower_of x

/-- Any single relator of length `1` satisfies metric small cancellation `C'(λ)` for all `0 < λ`,
so `smallCancProb α lam 1 1 1 = 1` whenever `1 ≤ Fintype.card α` and `0 < lam`. -/
theorem smallCancProb_one_one (α : Type*) [DecidableEq α] [Fintype α]
    (hr : 1 ≤ Fintype.card α) {lam : ℝ} (hlam0 : 0 < lam) :
    smallCancProb α lam 1 1 1 = 1 := by
  have hsc_eq : smallCancFinset α lam 1 1 1 = presSpace α 1 1 1 := by
    ext W
    simp only [mem_smallCancFinset_iff, and_iff_left_iff_imp, mem_presSpace_iff]
    intro hW
    have hw_prop := (mem_cycWordSphereFinset_iff α).mp (by simpa using hW 0 :
      W 0 ∈ cycWordSphereFinset α 1)
    have hw1 : W 0 ≠ 1 := fun h ↦ by simp [h] at hw_prop
    rw [show List.ofFn W = [W 0] by simp [List.ofFn_succ], isMetricSmallCancellation_iff_lcp]
    refine ⟨isMinimalRelatorList_singleton_iff.mpr hw1,
      fun v hv ↦ by rw [List.mem_singleton.mp hv]; exact hw_prop.2,
      fun v hv ↦ by rw [List.mem_singleton.mp hv]; exact not_isProperPower_of_length_one hw_prop.1,
      fun u hu v hv huv ↦ ?_⟩
    simp only [mem_cyclicSymmFinset_iff, List.mem_singleton, exists_eq_left] at hu hv
    have hlen1 : ∀ z, (∃ d < (W 0).toWord.length,
        z = cyclicRotate (W 0) d ∨ z = (cyclicRotate (W 0) d)⁻¹) → z.toWord.length = 1 := by
      rintro z ⟨d, hd, rfl | rfl⟩ <;>
        · have hd0 : d = 0 := by omega
          subst hd0; simpa using hw_prop.1
    have hu1 := hlen1 u hu; have hv1 := hlen1 v hv
    have hlcp0 : lcp u v = 0 := by
      by_contra hne0
      have htake : u.toWord.take u.toWord.length = v.toWord.take v.toWord.length := by
        simpa [hu1, hv1] using (le_lcp_iff.mp (Nat.pos_of_ne_zero hne0)).2.2
      rw [List.take_length, List.take_length] at htake; exact huv (toWord_injective htake)
    rw [hlcp0, hu1, hv1, min_self]; simpa using hlam0
  have hpres_pos : 0 < (presSpace α 1 1 1).card := by
    rw [card_presSpace_eq_crRange α hr, crRange_self, crCount_one hr, pow_one]; omega
  rw [smallCancProb_def, hsc_eq, div_self (Nat.cast_ne_zero.mpr hpres_pos.ne')]

/-- Global length-1 maximality for single-relator presentations (`sec:relator-length`), generalized
to all `l : ℕ` and `0 < lam`: for `2 ≤ Fintype.card α` and `0 < lam`,
`smallCancProb α lam l l 1 ≤ smallCancProb α lam 1 1 1`. -/
theorem smallCancProb_le_smallCancProb_one (α : Type*) [DecidableEq α] [Fintype α]
    (hr : 2 ≤ Fintype.card α) {lam : ℝ} (hlam0 : 0 < lam) (l : ℕ) :
    smallCancProb α lam l l 1 ≤ smallCancProb α lam 1 1 1 := by
  rw [smallCancProb_one_one α (by omega) hlam0]
  exact smallCancProb_le_one α lam l l 1

end RelatorLengthPlateaus

section IntendedDomainWitness

private lemma joint_witness_pow48_mem_and_notMem :
    (fun _ : Fin 2 ↦ (of (0 : Fin 3)) ^ 48) ∈ presSpace (Fin 3) 48 48 2 ∧
      (fun _ : Fin 2 ↦ (of (0 : Fin 3)) ^ 48) ∉ smallCancFinset (Fin 3) (1 / 6) 48 48 2 := by
  have hpow48_cr : IsCyclicallyReduced ((of (0 : Fin 3)) ^ 48).toWord := by
    rw [toWord_of_pow]
    simpa using (IsCyclicallyReduced.singleton (x := ((0 : Fin 3), true))).flatten_replicate 48
  have hpow48_len : ((of (0 : Fin 3)) ^ 48).toWord.length = 48 := by simp [toWord_of_pow]
  rw [mem_presSpace_iff, mem_smallCancFinset_iff]
  refine ⟨fun _ ↦ ?_, ?_⟩
  · rw [cycWordBallFinset_self, mem_cycWordSphereFinset_iff]
    exact ⟨hpow48_len, hpow48_cr⟩
  · rintro ⟨_, hsc⟩
    rw [isMetricSmallCancellation_iff_lcp] at hsc
    exact hsc.2.2.1 ((of (0 : Fin 3)) ^ 48) (List.mem_ofFn.mpr ⟨0, rfl⟩)
      (Group.isProperPower_pow (of (0 : Fin 3)) (by omega))

/-- Joint intended-domain non-vacuity witness: on `α = Fin 3`, `lam = 1 / 6`, `l = 48`, `m = 2`,
`p = 1 / 2`, all domain constraints hold, both `smallCancFinset` and its complement in
`presSpace` are explicitly nonempty (witnessed on the failing side by `fun _ ↦ (of 0) ^ 48`),
the sufficient relator-count hypothesis holds, `p ≤ lowerProbBound ≤ smallCancProb ≤ upperProbBound
< 1`, `0 < upperProbBound`, and both the `thm:upper` log bound and the `prop:necessary bound on m`
conclusion hold simultaneously. -/
theorem joint_bounds_intended_domain_witness :
    let lam : ℝ := 1 / 6
    let l : ℕ := 48
    let m : ℕ := 2
    let p : ℝ := 1 / 2
    let r : ℕ := Fintype.card (Fin 3)
    2 ≤ r ∧
      (0 < lam ∧ lam ≤ 1 / 6) ∧
      1 ≤ l ∧
      1 ≤ m ∧
      (0 < p ∧ p < 1) ∧
      (smallCancFinset (Fin 3) lam l l m).Nonempty ∧
      ((fun _ : Fin m ↦ (of (0 : Fin 3)) ^ l) ∈
        presSpace (Fin 3) l l m \ smallCancFinset (Fin 3) lam l l m) ∧
      (presSpace (Fin 3) l l m \ smallCancFinset (Fin 3) lam l l m).Nonempty ∧
      (m : ℝ) ≤
        Real.sqrt ((1 - p) * (2 * (r : ℝ) - 1) ^ (1 + lam * (l : ℝ)) /
          (8 * (r : ℝ) * (l : ℝ) ^ 2)) ∧
      p ≤ lowerProbBound r lam l l m ∧
      lowerProbBound r lam l l m ≤ smallCancProb (Fin 3) lam l l m ∧
      smallCancProb (Fin 3) lam l l m ≤ upperProbBound r lam l m ∧
      upperProbBound r lam l m < 1 ∧
      0 < upperProbBound r lam l m ∧
      (1 / 8 : ℝ) * ((m : ℝ) - 1) ^ 2 * (l : ℝ) *
          (2 * (r : ℝ) - 1) ^ (-(Nat.ceil (lam * (l : ℝ)) : ℤ)) ≤
        Real.log (1 / upperProbBound r lam l m) ∧
      (m : ℝ) ≤
        1 + 2 * Real.sqrt
          (Real.log (1 / p) * (2 * (r : ℝ) - 1) ^ (1 + Nat.ceil (lam * (l : ℝ))) /
            (2 * (l : ℝ) * ((r : ℝ) - 1))) := by
  dsimp only
  have hr : 2 ≤ Fintype.card (Fin 3) := by decide
  have hlam0 : (0 : ℝ) < 1 / 6 := by norm_num
  have hlam1 : (1 / 6 : ℝ) ≤ 1 / 6 := le_rfl
  have hl : 1 ≤ 48 := by omega
  have hm : 1 ≤ 2 := by omega
  have hm_suff :
      ((2 : ℕ) : ℝ) ≤
        Real.sqrt ((1 - (1 / 2 : ℝ)) *
          (2 * (Fintype.card (Fin 3) : ℝ) - 1) ^ (1 + (1 / 6 : ℝ) * ((48 : ℕ) : ℝ)) /
            (8 * (Fintype.card (Fin 3) : ℝ) * ((48 : ℕ) : ℝ) ^ 2)) := by
    rw [Fintype.card_fin 3]
    refine Real.le_sqrt_of_sq_le ?_
    rw [show (1 + (1 / 6 : ℝ) * ((48 : ℕ) : ℝ)) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hlb_ge := lowerProbBound_ge_of_relatorCount_le hr hlam0 hlam1 hl (by norm_num) hm_suff
  have hlb_le := lowerProbBound_le_smallCancProb (Fin 3) hr hlam0 hlam1 (le_refl 48) 2
  have hsc_le := smallCancProb_le_upperProbBound (Fin 3) hr hlam0 (hlam1.trans (by norm_num)) hl 2
  have hub_lt := upperProbBound_lt_one_of_two_le hr hl hlam0 le_rfl
  have hub_pos : 0 < upperProbBound (Fintype.card (Fin 3)) (1 / 6) 48 2 := by linarith
  have hsc_pos : 0 < smallCancProb (Fin 3) (1 / 6) 48 48 2 := by linarith
  have hsc_nonempty : (smallCancFinset (Fin 3) (1 / 6) 48 48 2).Nonempty := by
    rw [← Finset.card_pos]
    by_contra h0
    have hcard0 : (smallCancFinset (Fin 3) (1 / 6) 48 48 2).card = 0 := by omega
    rw [smallCancProb_def, hcard0, Nat.cast_zero, zero_div] at hsc_pos
    exact lt_irrefl 0 hsc_pos
  have hlog_ub := log_inv_upperProbBound_ge hr hl hlam0 hm hub_pos
  have hm_nec := relatorCount_le_of_upperProbBound_ge hr hl hlam0
    (by norm_num : (0 : ℝ) < 1 / 2) (hlb_ge.trans (hlb_le.trans hsc_le))
  refine ⟨hr, ⟨hlam0, hlam1⟩, hl, hm, ⟨by norm_num, by norm_num⟩, hsc_nonempty, ?_,
    ⟨fun _ : Fin 2 ↦ (of (0 : Fin 3)) ^ 48, ?_⟩,
    hm_suff, hlb_ge, hlb_le, hsc_le, hub_lt, hub_pos, hlog_ub, hm_nec⟩
  · rw [Finset.mem_sdiff]; exact joint_witness_pow48_mem_and_notMem
  · rw [Finset.mem_sdiff]; exact joint_witness_pow48_mem_and_notMem

end IntendedDomainWitness

end Papers.arxiv_2002_07356
