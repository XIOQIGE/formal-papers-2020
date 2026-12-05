module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhash Chand Bhoria, Pramod Eyyunni,
   Bibekananda Maji, "Generalization of five q-series identities of Ramanujan and unexplored
   weighted partition identities", arXiv:2011.07767, https://arxiv.org/abs/2011.07767, DOI:
   https://doi.org/10.1007/s11139-021-00529-1. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_07767.MainIdentities

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Theorem 1.1: Dixit--Maji's One-Variable $q$-Series Identities

This module derives the two identities of Dixit and Maji (Theorem 1.1, `(1.11)` and `(1.12)`)
from `theorem_2_1` under standard Lean axioms:

- **First identity (`theorem_1_1_first`, `(1.11)`)**:
  Specialized from `theorem_2_1` at `d = 1`, extending from `c ≠ 1` to `c = 1` via dominated
  convergence along `oneAddDivSeq q`.
- **Second identity (`theorem_1_1_second`, `(1.12)`)**:
  Obtained by expanding `(a q^m / (1 - a q^m) - b q^m / (1 - b q^m))` geometrically and
  applying Heine's first ${}_2\phi_1$ transformation `QCalculus.heine_first_transform`.

## Main declarations

- `Papers.«arxiv-2011.07767».theorem_1_1_first`
- `Papers.«arxiv-2011.07767».theorem_1_1_second`

## Source correspondence

Source file: `main.tex`:
- Section 1 (`L249–258`): Theorem 1.1 (`(1.11)`, `(1.12)`).
-/

public section

namespace Papers.arxiv_2011_07767

/-! ### Section 1: Dixit--Maji Identities `(1.11)` and `(1.12)` -/

private theorem theorem_1_1_first_of_ne {a b c q : ℂ} (hq : ‖q‖ < 1) (ha : ‖a‖ < 1)
    (hcq : ‖c * q‖ < 1) (ha0 : a ≠ 0) (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hab : a ≠ b)
    (hb_ne : ∀ k : ℕ, b * q ^ k ≠ 1) :
    (∑' n : ℕ, TauCeti.qPochhammer (b / a) q (n + 1) * a ^ (n + 1) /
        ((1 - c * q ^ (n + 1)) * TauCeti.qPochhammer b q (n + 1))) =
      ∑' m : ℕ, TauCeti.qPochhammer (b / c) q m * c ^ m / TauCeti.qPochhammer b q m *
        (a * q ^ m / (1 - a * q ^ m) - b * q ^ m / (1 - b * q ^ m)) := by
  have h21 := theorem_2_1 (d := 1) hq (by simpa using ha) hcq ha0 hc0 one_ne_zero
    (by simpa using sub_ne_zero.mpr hab) hb_ne
  have hL :
      (∑' n : ℕ, TauCeti.qPochhammer (b / a) q (n + 1) * TauCeti.qPochhammer (c / 1) q (n + 1) *
          (a * 1) ^ (n + 1) /
          (TauCeti.qPochhammer b q (n + 1) * TauCeti.qPochhammer (c * q) q (n + 1))) =
        (1 - c) * ∑' n : ℕ, TauCeti.qPochhammer (b / a) q (n + 1) * a ^ (n + 1) /
          ((1 - c * q ^ (n + 1)) * TauCeti.qPochhammer b q (n + 1)) := by
    rw [← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
    have hcqn := qPochhammer_ne_zero_of_norm_lt_one hq hcq n
    have hcq1 : 1 - c * q ^ (n + 1) ≠ 0 := by
      rw [pow_succ', ← mul_assoc]; exact one_sub_mul_pow_ne_zero hq hcq n
    have hbn1 : TauCeti.qPochhammer b q (n + 1) ≠ 0 :=
      TauCeti.qPochhammer_ne_zero_iff.mpr fun k _ ↦ hb_ne k
    have hrat := qPochhammer_ratio_succ c q n hcqn hcq1
    simp only [div_one, mul_one]
    calc _ = TauCeti.qPochhammer (b / a) q (n + 1) * a ^ (n + 1) / TauCeti.qPochhammer b q (n + 1) *
            (TauCeti.qPochhammer c q (n + 1) / TauCeti.qPochhammer (c * q) q (n + 1)) := by ring
      _ = _ := by rw [hrat]; field_simp [hcq1, hbn1]
  have hR :
      ((a - b) * (1 - c) / (a * 1 - b)) *
          (∑' m : ℕ, TauCeti.qPochhammer a q m * TauCeti.qPochhammer (b * 1 / c) q m * c ^ m /
            (TauCeti.qPochhammer b q m * TauCeti.qPochhammer (a * 1) q m) *
            (a * 1 * q ^ m / (1 - a * 1 * q ^ m) - b * q ^ m / (1 - b * q ^ m))) =
        (1 - c) * ∑' m : ℕ, TauCeti.qPochhammer (b / c) q m * c ^ m / TauCeti.qPochhammer b q m *
          (a * q ^ m / (1 - a * q ^ m) - b * q ^ m / (1 - b * q ^ m)) := by
    rw [show (a - b) * (1 - c) / (a * 1 - b) = 1 - c by
      rw [mul_one]; field_simp [sub_ne_zero.mpr hab]]
    congr 1; refine tsum_congr fun m ↦ ?_
    have ham := qPochhammer_ne_zero_of_norm_lt_one hq ha m
    simp only [mul_one]; field_simp [ham]
  rw [hL, hR] at h21
  exact mul_left_cancel₀ (sub_ne_zero.mpr hc1.symm) h21

/-- **Theorem 1.1 (`(1.11)`)**: First identity of Dixit and Maji. -/
theorem theorem_1_1_first {a b c q : ℂ} (hq : ‖q‖ < 1) (ha : ‖a‖ < 1) (hcq : ‖c * q‖ < 1)
    (ha0 : a ≠ 0) (hc0 : c ≠ 0) (hb_ne : ∀ k : ℕ, b * q ^ k ≠ 1) :
    (∑' n : ℕ, TauCeti.qPochhammer (b / a) q (n + 1) * a ^ (n + 1) /
        ((1 - c * q ^ (n + 1)) * TauCeti.qPochhammer b q (n + 1))) =
      ∑' m : ℕ, TauCeti.qPochhammer (b / c) q m * c ^ m / TauCeti.qPochhammer b q m *
        (a * q ^ m / (1 - a * q ^ m) - b * q ^ m / (1 - b * q ^ m)) := by
  by_cases hab : a = b
  · subst hab; simp [div_self ha0, TauCeti.qPochhammer_one_left_succ]
  by_cases hc1 : c = 1
  · subst hc1
    by_cases hq0 : q = 0
    · subst hq0
      have hL :
          (∑' n : ℕ, TauCeti.qPochhammer (b / a) 0 (n + 1) * a ^ (n + 1) /
              ((1 - 1 * (0 : ℂ) ^ (n + 1)) * TauCeti.qPochhammer b 0 (n + 1))) =
            (1 - b / a) / (1 - b) * (a * (1 - a)⁻¹) := by
        have hterm :
            (fun n : ℕ ↦ TauCeti.qPochhammer (b / a) 0 (n + 1) * a ^ (n + 1) /
                ((1 - 1 * (0 : ℂ) ^ (n + 1)) * TauCeti.qPochhammer b 0 (n + 1))) =
              fun n : ℕ ↦ ((1 - b / a) / (1 - b)) * (a * a ^ n) := by
          ext n; simp only [TauCeti.qPochhammer_zero_right_succ, pow_succ',
            zero_pow (Nat.succ_ne_zero n), mul_zero, sub_zero, one_mul]; ring
        rw [hterm, tsum_mul_left, tsum_mul_left, tsum_geometric_of_norm_lt_one ha]
      have hR :
          (∑' m : ℕ, TauCeti.qPochhammer (b / 1) 0 m * (1 : ℂ) ^ m / TauCeti.qPochhammer b 0 m *
              (a * (0 : ℂ) ^ m / (1 - a * (0 : ℂ) ^ m) -
                b * (0 : ℂ) ^ m / (1 - b * (0 : ℂ) ^ m))) =
            a / (1 - a) - b / (1 - b) := by
        rw [tsum_eq_single 0] <;> simp +contextual [zero_pow]
      rw [hL, hR]
      have hb0_ne : 1 - b ≠ 0 := sub_ne_zero.mpr (by simpa using (hb_ne 0).symm)
      have ha1_ne : 1 - a ≠ 0 := by simpa using one_sub_mul_pow_ne_zero hq ha 0
      field_simp [ha0, hb0_ne, ha1_ne]; ring
    set ρ : ℝ := (1 + ‖q‖) / 2
    set u : ℕ → ℂ := oneAddDivSeq q
    have hρ0 : 0 ≤ ρ := by dsimp only [ρ]; linarith [norm_nonneg q]
    have hρ1 : ρ < 1 := by dsimp only [ρ]; linarith
    have hu_tend : Filter.Tendsto u Filter.atTop (nhds 1) := tendsto_oneAddDivSeq q
    obtain ⟨Lb, hLb_pos, hLb⟩ := exists_pos_le_norm_qPochhammer hq hb_ne
    obtain ⟨L1b, hL1b_pos, hL1b⟩ := exists_pos_le_norm_one_sub_mul_pow hq hb_ne
    have hL_tend :
        Filter.Tendsto
          (fun k : ℕ ↦ ∑' n : ℕ, TauCeti.qPochhammer (b / a) q (n + 1) * a ^ (n + 1) /
            ((1 - u k * q ^ (n + 1)) * TauCeti.qPochhammer b q (n + 1)))
          Filter.atTop
          (nhds (∑' n : ℕ, TauCeti.qPochhammer (b / a) q (n + 1) * a ^ (n + 1) /
            ((1 - (1 : ℂ) * q ^ (n + 1)) * TauCeti.qPochhammer b q (n + 1)))) := by
      set Eba := Real.exp (‖b / a‖ / (1 - ‖q‖))
      refine tendsto_tsum_of_dominated_convergence
        (bound := fun n : ℕ ↦ (Eba * ‖a‖ / ((1 - ρ) * Lb)) * ‖a‖ ^ n)
        ((summable_geometric_of_lt_one (norm_nonneg a) ha).mul_left _) (fun n ↦ ?_)
        (Filter.Eventually.of_forall fun k n ↦ ?_)
      · have h1q : 1 - (1 : ℂ) * q ^ (n + 1) ≠ 0 := by
          rw [one_mul, pow_succ']; exact one_sub_mul_pow_ne_zero hq hq n
        have hbn : TauCeti.qPochhammer b q (n + 1) ≠ 0 :=
          TauCeti.qPochhammer_ne_zero_iff.mpr fun j _ ↦ hb_ne j
        have hden_ne : (1 - (1 : ℂ) * q ^ (n + 1)) * TauCeti.qPochhammer b q (n + 1) ≠ 0 :=
          mul_ne_zero h1q hbn
        exact tendsto_const_nhds.div
          ((tendsto_const_nhds.sub (hu_tend.mul_const _)).mul_const _) hden_ne
      · rw [norm_div, norm_mul, norm_mul, norm_pow, pow_succ']
        have h1uq : 1 - ρ ≤ ‖1 - u k * q ^ (n + 1)‖ := by
          rw [pow_succ', ← mul_assoc]
          exact norm_one_sub_mul_pow_ge hq (norm_oneAddDivSeq_mul_le hq k) n
        have h1 : ‖TauCeti.qPochhammer (b / a) q (n + 1)‖ ≤ Eba :=
          QCalculus.norm_qPochhammer_le_exp _ hq _
        calc _ ≤ (Eba * (‖a‖ * ‖a‖ ^ n)) / ((1 - ρ) * Lb) :=
              div_le_div₀ (by positivity) (by gcongr) (mul_pos (sub_pos.mpr hρ1) hLb_pos)
                (mul_le_mul h1uq (hLb _) hLb_pos.le (by linarith))
          _ = Eba * ‖a‖ / ((1 - ρ) * Lb) * ‖a‖ ^ n := by ring
    have hR_tend :
        Filter.Tendsto
          (fun k : ℕ ↦ ∑' m : ℕ, TauCeti.qPochhammer (b / u k) q m * (u k) ^ m /
            TauCeti.qPochhammer b q m *
            (a * q ^ m / (1 - a * q ^ m) - b * q ^ m / (1 - b * q ^ m)))
          Filter.atTop
          (nhds (∑' m : ℕ, TauCeti.qPochhammer (b / 1) q m * (1 : ℂ) ^ m /
            TauCeti.qPochhammer b q m *
            (a * q ^ m / (1 - a * q ^ m) - b * q ^ m / (1 - b * q ^ m)))) := by
      set Eb := Real.exp (‖b‖ / (1 - ‖q‖))
      have h1a_pos : 0 < 1 - ‖a‖ := sub_pos.mpr ha
      refine tendsto_tsum_of_dominated_convergence
        (bound := fun m : ℕ ↦ (Eb * ‖a - b‖ / (Lb * ((1 - ‖a‖) * L1b))) * ρ ^ m)
        ((summable_geometric_of_lt_one hρ0 hρ1).mul_left _) (fun m ↦ ?_)
        (Filter.Eventually.of_forall fun k m ↦ ?_)
      · have ht := (((tendsto_qPochhammer_div hu_tend b q m).mul (hu_tend.pow m)).div_const
          (TauCeti.qPochhammer b q m)).mul_const
          (a * q ^ m / (1 - a * q ^ m) - b * q ^ m / (1 - b * q ^ m))
        simpa only [div_one, one_pow] using ht
      · have hne1 : 1 - a * q ^ m ≠ 0 := one_sub_mul_pow_ne_zero hq ha m
        have hne2 : 1 - b * q ^ m ≠ 0 := sub_ne_zero.mpr (hb_ne m).symm
        have hdiff :
            (u k) ^ m * (a * q ^ m / (1 - a * q ^ m) - b * q ^ m / (1 - b * q ^ m)) =
              (a - b) * (u k * q) ^ m / ((1 - a * q ^ m) * (1 - b * q ^ m)) := by
          rw [div_sub_div _ _ hne1 hne2, mul_div_assoc', mul_pow]
          congr 1; ring
        have hrew :
            TauCeti.qPochhammer (b / u k) q m * (u k) ^ m / TauCeti.qPochhammer b q m *
                (a * q ^ m / (1 - a * q ^ m) - b * q ^ m / (1 - b * q ^ m)) =
              TauCeti.qPochhammer (b / u k) q m * ((a - b) * (u k * q) ^ m) /
                (TauCeti.qPochhammer b q m * ((1 - a * q ^ m) * (1 - b * q ^ m))) := by
          calc _ = (TauCeti.qPochhammer (b / u k) q m / TauCeti.qPochhammer b q m) *
                  ((u k) ^ m * (a * q ^ m / (1 - a * q ^ m) - b * q ^ m / (1 - b * q ^ m))) := by
                ring
            _ = _ := by rw [hdiff, div_mul_div_comm]
        rw [hrew, norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow]
        have h1 : ‖TauCeti.qPochhammer (b / u k) q m‖ ≤ Eb := norm_qPochhammer_le_exp_of_le hq
          (by rw [norm_div]; exact div_le_self (norm_nonneg _) (one_le_norm_oneAddDivSeq hq k)) m
        have h1a : 1 - ‖a‖ ≤ ‖1 - a * q ^ m‖ := norm_one_sub_mul_pow_ge hq le_rfl m
        have hden : Lb * ((1 - ‖a‖) * L1b) ≤
            ‖TauCeti.qPochhammer b q m‖ * (‖1 - a * q ^ m‖ * ‖1 - b * q ^ m‖) :=
          mul_le_mul (hLb _) (mul_le_mul h1a (hL1b _) hL1b_pos.le (norm_nonneg _))
            (by positivity) (norm_nonneg _)
        calc _ ≤ (Eb * (‖a - b‖ * ρ ^ m)) / (Lb * ((1 - ‖a‖) * L1b)) :=
              div_le_div₀ (by positivity) (by gcongr; exact norm_oneAddDivSeq_mul_le hq k)
                (by positivity) hden
          _ = Eb * ‖a - b‖ / (Lb * ((1 - ‖a‖) * L1b)) * ρ ^ m := by ring
    exact tendsto_nhds_unique
      (hL_tend.congr fun k ↦ theorem_1_1_first_of_ne hq ha
        ((norm_oneAddDivSeq_mul_le hq k).trans_lt hρ1) ha0 (oneAddDivSeq_ne_zero hq k)
        (oneAddDivSeq_ne_one hq k) hab hb_ne) hR_tend
  · exact theorem_1_1_first_of_ne hq ha hcq ha0 hc0 hc1 hab hb_ne

private lemma summable_theorem_1_1_second_f1 {a b c q : ℂ} (hq : ‖q‖ < 1) (ha : ‖a‖ < 1)
    (hcq : ‖c * q‖ < 1) (hb_lt1 : ‖b‖ < 1) (hb_ne : ∀ k : ℕ, b * q ^ k ≠ 1) :
    Summable fun p : ℕ × ℕ ↦
      (TauCeti.qPochhammer (b / c) q p.1 * c ^ p.1 / TauCeti.qPochhammer b q p.1) *
        ((a ^ (p.2 + 1) - b ^ (p.2 + 1)) * q ^ (p.1 * (p.2 + 1))) := by
  obtain ⟨Lb, hLb_pos, hLb⟩ := exists_pos_le_norm_qPochhammer hq hb_ne
  set Ebc := Real.exp (‖b / c‖ / (1 - ‖q‖))
  have hMab : Summable fun k : ℕ ↦ ‖a‖ ^ (k + 1) + ‖b‖ ^ (k + 1) :=
    ((summable_geometric_of_lt_one (norm_nonneg a) ha).mul_left ‖a‖).congr
      (fun k ↦ by rw [pow_succ']) |>.add
      (((summable_geometric_of_lt_one (norm_nonneg b) hb_lt1).mul_left ‖b‖).congr
        fun k ↦ by rw [pow_succ'])
  have hprod :=
    ((summable_geometric_of_lt_one (norm_nonneg _) hcq).mul_left (Ebc / Lb)).mul_of_nonneg
      hMab (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  refine (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hprod).of_norm
  rw [norm_mul, norm_mul, norm_div, norm_mul, norm_pow, norm_pow, mul_comm p.1 (p.2 + 1), pow_mul]
  have h1 : ‖TauCeti.qPochhammer (b / c) q p.1‖ ≤ Ebc := QCalculus.norm_qPochhammer_le_exp _ hq _
  have h3 : ‖a ^ (p.2 + 1) - b ^ (p.2 + 1)‖ ≤ ‖a‖ ^ (p.2 + 1) + ‖b‖ ^ (p.2 + 1) := by
    simpa [norm_pow] using norm_sub_le (a ^ (p.2 + 1)) (b ^ (p.2 + 1))
  have hq_le : ‖q‖ ^ (p.2 + 1) ≤ ‖q‖ := by
    rw [pow_succ]
    exact mul_le_of_le_one_left (norm_nonneg q) (pow_le_one₀ (norm_nonneg q) hq.le)
  have h4 : ‖c‖ ^ p.1 * (‖q‖ ^ (p.2 + 1)) ^ p.1 ≤ ‖c * q‖ ^ p.1 := by
    rw [norm_mul, mul_pow]; gcongr
  have hdiv : ‖TauCeti.qPochhammer (b / c) q p.1‖ / ‖TauCeti.qPochhammer b q p.1‖ ≤ Ebc / Lb :=
    div_le_div₀ (by positivity) h1 hLb_pos (hLb p.1)
  calc _ = (‖TauCeti.qPochhammer (b / c) q p.1‖ / ‖TauCeti.qPochhammer b q p.1‖) *
          (‖c‖ ^ p.1 * (‖q‖ ^ (p.2 + 1)) ^ p.1) * ‖a ^ (p.2 + 1) - b ^ (p.2 + 1)‖ := by ring
    _ ≤ (Ebc / Lb) * ‖c * q‖ ^ p.1 * (‖a‖ ^ (p.2 + 1) + ‖b‖ ^ (p.2 + 1)) := by gcongr
    _ = _ := by ring

private lemma summable_theorem_1_1_second_f2 {a b c q : ℂ} (hq : ‖q‖ < 1) (ha : ‖a‖ < 1)
    (hcq : ‖c * q‖ < 1) (hb_lt1 : ‖b‖ < 1) (hbc1 : ‖b / c‖ < 1) :
    Summable fun p : ℕ × ℕ ↦
      (TauCeti.qPochhammer c q p.2 * (b / c) ^ p.2 / TauCeti.qPochhammer q q p.2) *
        ((a ^ (p.1 + 1) - b ^ (p.1 + 1)) / (1 - c * q ^ (p.1 + p.2 + 1))) := by
  obtain ⟨Lq, hLq_pos, hLq⟩ :=
    exists_pos_le_norm_qPochhammer hq (mul_pow_ne_one_of_norm_lt_one hq hq)
  set Ec := Real.exp (‖c‖ / (1 - ‖q‖))
  have hMab : Summable fun k : ℕ ↦ ‖a‖ ^ (k + 1) + ‖b‖ ^ (k + 1) :=
    ((summable_geometric_of_lt_one (norm_nonneg a) ha).mul_left ‖a‖).congr
      (fun k ↦ by rw [pow_succ']) |>.add
      (((summable_geometric_of_lt_one (norm_nonneg b) hb_lt1).mul_left ‖b‖).congr
        fun k ↦ by rw [pow_succ'])
  have hS1 : Summable fun m : ℕ ↦ (‖a‖ ^ (m + 1) + ‖b‖ ^ (m + 1)) / (1 - ‖c * q‖) :=
    hMab.div_const (1 - ‖c * q‖)
  have hS2 : Summable fun n : ℕ ↦ (Ec / Lq) * ‖b / c‖ ^ n :=
    (summable_geometric_of_lt_one (norm_nonneg _) hbc1).mul_left (Ec / Lq)
  have hprod := hS1.mul_of_nonneg hS2 (fun m ↦ div_nonneg (by positivity) (sub_pos.mpr hcq).le)
    (fun n ↦ mul_nonneg (div_nonneg (Real.exp_pos _).le hLq_pos.le)
      (pow_nonneg (norm_nonneg _) n))
  refine Summable.of_norm_bounded hprod fun p ↦ ?_
  rw [norm_mul, norm_div, norm_mul, norm_pow, norm_div (a ^ (p.1 + 1) - b ^ (p.1 + 1))]
  have h1 : ‖TauCeti.qPochhammer c q p.2‖ ≤ Ec := QCalculus.norm_qPochhammer_le_exp _ hq _
  have h3 : ‖a ^ (p.1 + 1) - b ^ (p.1 + 1)‖ ≤ ‖a‖ ^ (p.1 + 1) + ‖b‖ ^ (p.1 + 1) := by
    simpa [norm_pow] using norm_sub_le (a ^ (p.1 + 1)) (b ^ (p.1 + 1))
  have h4 : 1 - ‖c * q‖ ≤ ‖1 - c * q ^ (p.1 + p.2 + 1)‖ := by
    rw [show p.1 + p.2 + 1 = 1 + (p.1 + p.2) by omega, pow_add, pow_one, ← mul_assoc]
    exact norm_one_sub_mul_pow_ge hq le_rfl _
  have hdiv1 : ‖a ^ (p.1 + 1) - b ^ (p.1 + 1)‖ / ‖1 - c * q ^ (p.1 + p.2 + 1)‖ ≤
      (‖a‖ ^ (p.1 + 1) + ‖b‖ ^ (p.1 + 1)) / (1 - ‖c * q‖) :=
    div_le_div₀ (by positivity) h3 (sub_pos.mpr hcq) h4
  have hdiv2 : ‖TauCeti.qPochhammer c q p.2‖ * ‖b / c‖ ^ p.2 / ‖TauCeti.qPochhammer q q p.2‖ ≤
      (Ec / Lq) * ‖b / c‖ ^ p.2 := by
    calc _ ≤ Ec * ‖b / c‖ ^ p.2 / Lq := div_le_div₀ (by positivity) (by gcongr) hLq_pos (hLq p.2)
      _ = (Ec / Lq) * ‖b / c‖ ^ p.2 := by ring
  calc (‖TauCeti.qPochhammer c q p.2‖ * ‖b / c‖ ^ p.2 / ‖TauCeti.qPochhammer q q p.2‖) *
        (‖a ^ (p.1 + 1) - b ^ (p.1 + 1)‖ / ‖1 - c * q ^ (p.1 + p.2 + 1)‖)
      = (‖a ^ (p.1 + 1) - b ^ (p.1 + 1)‖ / ‖1 - c * q ^ (p.1 + p.2 + 1)‖) *
          (‖TauCeti.qPochhammer c q p.2‖ * ‖b / c‖ ^ p.2 /
            ‖TauCeti.qPochhammer q q p.2‖) := by ring
    _ ≤ ((‖a‖ ^ (p.1 + 1) + ‖b‖ ^ (p.1 + 1)) / (1 - ‖c * q‖)) *
          ((Ec / Lq) * ‖b / c‖ ^ p.2) :=
        mul_le_mul hdiv1 hdiv2 (by positivity) (by positivity)

private lemma theorem_1_1_second_inner {a b c q : ℂ} (hq : ‖q‖ < 1) (hcq : ‖c * q‖ < 1)
    (hb0 : b ≠ 0) (hc0 : c ≠ 0) (hbc1 : ‖b / c‖ < 1) (hb_ne : ∀ j : ℕ, b * q ^ j ≠ 1) (k : ℕ) :
    (a ^ (k + 1) - b ^ (k + 1)) *
        (∑' m : ℕ, TauCeti.qPochhammer (b / c) q m * c ^ m / TauCeti.qPochhammer b q m *
          q ^ (m * (k + 1))) =
      (TauCeti.qPochhammerInf (b / c) q / TauCeti.qPochhammerInf b q) *
        ∑' n : ℕ, (TauCeti.qPochhammer c q n * (b / c) ^ n / TauCeti.qPochhammer q q n) *
          ((a ^ (k + 1) - b ^ (k + 1)) / (1 - c * q ^ (k + n + 1))) := by
  have hcqk : ‖c * q ^ (k + 1)‖ < 1 := by
    rw [pow_succ', ← mul_assoc]; exact norm_mul_pow_lt_one hq hcq k
  have hH := QCalculus.heine_first_transform q (b := b / c) (c := b) (q := q)
    (z := c * q ^ (k + 1)) hq hcqk hbc1 (div_ne_zero hb0 hc0) hb_ne
    (fun j ↦ by rw [show q * (c * q ^ (k + 1)) * q ^ j = (c * q) * q ^ (k + j + 1) by ring]
                exact mul_pow_ne_one_of_norm_lt_one hq hcq _)
  rw [QCalculus.phi21_eq_tsum, QCalculus.phi21_eq_tsum,
    show b / (b / c) = c by field_simp [hb0, hc0],
    show q * (c * q ^ (k + 1)) = c * q ^ (k + 2) by ring] at hH
  have hphi :
      (∑' m : ℕ, TauCeti.qPochhammer (b / c) q m * c ^ m / TauCeti.qPochhammer b q m *
          q ^ (m * (k + 1))) = QCalculus.phi21 q (b / c) b q (c * q ^ (k + 1)) := by
    rw [QCalculus.phi21_eq_tsum]; refine tsum_congr fun m ↦ ?_
    have hqm := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq m
    rw [mul_pow, ← pow_mul, mul_comm (k + 1) m]; field_simp [hqm]
  have h1ck : 1 - c * q ^ (k + 1) ≠ 0 := by
    rw [pow_succ', ← mul_assoc]; exact one_sub_mul_pow_ne_zero hq hcq k
  have hinf :
      TauCeti.qPochhammerInf (c * q ^ (k + 2)) q /
          TauCeti.qPochhammerInf (c * q ^ (k + 1)) q = (1 - c * q ^ (k + 1))⁻¹ := by
    have hne1 : TauCeti.qPochhammerInf (c * q ^ (k + 1)) q ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero hq fun j ↦ by
        rw [show c * q ^ (k + 1) * q ^ j = (c * q) * q ^ (k + j) by ring]
        exact mul_pow_ne_one_of_norm_lt_one hq hcq _
    have hne2 : TauCeti.qPochhammerInf (c * q ^ (k + 2)) q ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero hq fun j ↦ by
        rw [show c * q ^ (k + 2) * q ^ j = (c * q) * q ^ (k + 1 + j) by ring]
        exact mul_pow_ne_one_of_norm_lt_one hq hcq _
    have hshift := qPochhammerInf_shift_div hq (a := c * q ^ (k + 1))
      (by rw [show c * q ^ (k + 1) * q = c * q ^ (k + 2) by ring]; exact hne2)
    rw [show c * q ^ (k + 1) * q = c * q ^ (k + 2) by ring] at hshift
    field_simp [hne1, hne2, h1ck] at hshift ⊢; exact hshift.symm
  rw [hphi, QCalculus.phi21_eq_tsum, hH]
  rw [show (a ^ (k + 1) - b ^ (k + 1)) *
      ((TauCeti.qPochhammerInf (b / c) q * TauCeti.qPochhammerInf (c * q ^ (k + 2)) q) /
          (TauCeti.qPochhammerInf b q * TauCeti.qPochhammerInf (c * q ^ (k + 1)) q) *
        ∑' n : ℕ, TauCeti.qPochhammer c q n * TauCeti.qPochhammer (c * q ^ (k + 1)) q n /
            (TauCeti.qPochhammer q q n * TauCeti.qPochhammer (c * q ^ (k + 2)) q n) *
          (b / c) ^ n) =
      (TauCeti.qPochhammerInf (b / c) q / TauCeti.qPochhammerInf b q) *
        (((a ^ (k + 1) - b ^ (k + 1)) * (1 - c * q ^ (k + 1))⁻¹) *
          ∑' n : ℕ, TauCeti.qPochhammer c q n * TauCeti.qPochhammer (c * q ^ (k + 1)) q n /
              (TauCeti.qPochhammer q q n * TauCeti.qPochhammer (c * q ^ (k + 2)) q n) *
            (b / c) ^ n) by rw [← hinf]; ring]
  congr 1
  rw [← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hcn' : TauCeti.qPochhammer (c * q ^ (k + 1)) q n ≠ 0 :=
    TauCeti.qPochhammer_ne_zero_iff.mpr fun j _ ↦ by
      rw [show c * q ^ (k + 1) * q ^ j = (c * q) * q ^ (k + j) by ring]
      exact mul_pow_ne_one_of_norm_lt_one hq hcq _
  have h1ckn : 1 - c * q ^ (k + n + 1) ≠ 0 := by
    rw [show k + n + 1 = 1 + (k + n) by omega, pow_add, pow_one, ← mul_assoc]
    exact one_sub_mul_pow_ne_zero hq hcq _
  have hq_eq := qPochhammer_mul_q_eq (c * q ^ (k + 1)) q n h1ck
  rw [show c * q ^ (k + 1) * q = c * q ^ (k + 2) by ring,
    show c * q ^ (k + 1) * q ^ n = c * q ^ (k + n + 1) by ring] at hq_eq
  rw [hq_eq]
  field_simp [h1ck, h1ckn, hcn']

/-- **Theorem 1.1 (`(1.12)`)**: Second identity of Dixit and Maji. -/
theorem theorem_1_1_second {a b c q : ℂ} (hq : ‖q‖ < 1) (ha : ‖a‖ < 1) (hcq : ‖c * q‖ < 1)
    (ha0 : a ≠ 0) (hb : ‖b‖ < min ‖c‖ 1) :
    (∑' n : ℕ, TauCeti.qPochhammer (b / a) q (n + 1) * a ^ (n + 1) /
        ((1 - c * q ^ (n + 1)) * TauCeti.qPochhammer b q (n + 1))) =
      (TauCeti.qPochhammerInf (b / c) q / TauCeti.qPochhammerInf b q) *
        ∑' n : ℕ, TauCeti.qPochhammer c q n * (b / c) ^ n / TauCeti.qPochhammer q q n *
          ∑' m : ℕ, (a ^ (m + 1) - b ^ (m + 1)) / (1 - c * q ^ (m + n + 1)) := by
  have hbc_lt : ‖b‖ < ‖c‖ := lt_of_lt_of_le hb (min_le_left _ _)
  have hb_lt1 : ‖b‖ < 1 := lt_of_lt_of_le hb (min_le_right _ _)
  have hc0 : c ≠ 0 := fun hc ↦ by rw [hc, norm_zero] at hbc_lt; linarith [norm_nonneg b]
  have hbc1 : ‖b / c‖ < 1 := by rw [norm_div, div_lt_one (norm_pos_iff.mpr hc0)]; exact hbc_lt
  have hb_ne : ∀ k : ℕ, b * q ^ k ≠ 1 := mul_pow_ne_one_of_norm_lt_one hq hb_lt1
  by_cases hb0 : b = 0
  · subst hb0
    simp only [zero_div, TauCeti.qPochhammerInf_zero_left, div_one, one_mul, mul_one,
      TauCeti.qPochhammer_zero_left]
    rw [show (∑' n : ℕ, a ^ (n + 1) / (1 - c * q ^ (n + 1))) =
        ∑' m : ℕ, (a ^ (m + 1) - (0 : ℂ) ^ (m + 1)) / (1 - c * q ^ (m + 0 + 1)) by
      exact tsum_congr fun m ↦ by simp [zero_pow (Nat.succ_ne_zero m)]]
    symm; rw [tsum_eq_single 0] <;> simp +contextual [zero_pow]
  rw [theorem_1_1_first hq ha hcq ha0 hc0 hb_ne]
  have hdiff_exp : ∀ m : ℕ,
      a * q ^ m / (1 - a * q ^ m) - b * q ^ m / (1 - b * q ^ m) =
        ∑' k : ℕ, (a ^ (k + 1) - b ^ (k + 1)) * q ^ (m * (k + 1)) := fun m ↦ by
    have hsumA : HasSum (fun k : ℕ ↦ a ^ (k + 1) * q ^ (m * (k + 1)))
        (a * q ^ m / (1 - a * q ^ m)) := by
      have hg :=
        (hasSum_geometric_of_norm_lt_one (norm_mul_pow_lt_one hq ha m)).mul_left (a * q ^ m)
      rw [div_eq_mul_inv]
      exact hg.congr_fun fun k ↦ by rw [← pow_succ', mul_pow, ← pow_mul, mul_comm m (k + 1)]
    have hsumB : HasSum (fun k : ℕ ↦ b ^ (k + 1) * q ^ (m * (k + 1)))
        (b * q ^ m / (1 - b * q ^ m)) := by
      have hg :=
        (hasSum_geometric_of_norm_lt_one (norm_mul_pow_lt_one hq hb_lt1 m)).mul_left (b * q ^ m)
      rw [div_eq_mul_inv]
      exact hg.congr_fun fun k ↦ by rw [← pow_succ', mul_pow, ← pow_mul, mul_comm m (k + 1)]
    exact (hsumA.sub hsumB).tsum_eq.symm.trans (tsum_congr fun k ↦ by ring)
  have hsum_F1 := summable_theorem_1_1_second_f1 hq ha hcq hb_lt1 hb_ne
  have hsum_F2 := summable_theorem_1_1_second_f2 hq ha hcq hb_lt1 hbc1
  have hcomm1 := Summable.tsum_comm (f := fun m k : ℕ ↦
    (TauCeti.qPochhammer (b / c) q m * c ^ m / TauCeti.qPochhammer b q m) *
      ((a ^ (k + 1) - b ^ (k + 1)) * q ^ (m * (k + 1)))) hsum_F1
  have hcomm := Summable.tsum_comm (f := fun k n : ℕ ↦
    (TauCeti.qPochhammer c q n * (b / c) ^ n / TauCeti.qPochhammer q q n) *
      ((a ^ (k + 1) - b ^ (k + 1)) / (1 - c * q ^ (k + n + 1)))) hsum_F2
  calc (∑' m : ℕ, TauCeti.qPochhammer (b / c) q m * c ^ m / TauCeti.qPochhammer b q m *
          (a * q ^ m / (1 - a * q ^ m) - b * q ^ m / (1 - b * q ^ m)))
      = ∑' m : ℕ, ∑' k : ℕ, (TauCeti.qPochhammer (b / c) q m * c ^ m / TauCeti.qPochhammer b q m) *
          ((a ^ (k + 1) - b ^ (k + 1)) * q ^ (m * (k + 1))) :=
        tsum_congr fun m ↦ by rw [hdiff_exp m, tsum_mul_left]
    _ = ∑' k : ℕ, ∑' m : ℕ, (TauCeti.qPochhammer (b / c) q m * c ^ m / TauCeti.qPochhammer b q m) *
          ((a ^ (k + 1) - b ^ (k + 1)) * q ^ (m * (k + 1))) := hcomm1.symm
    _ = ∑' k : ℕ, (TauCeti.qPochhammerInf (b / c) q / TauCeti.qPochhammerInf b q) *
          ∑' n : ℕ, (TauCeti.qPochhammer c q n * (b / c) ^ n / TauCeti.qPochhammer q q n) *
            ((a ^ (k + 1) - b ^ (k + 1)) / (1 - c * q ^ (k + n + 1))) := by
        refine tsum_congr fun k ↦ ?_
        rw [← theorem_1_1_second_inner hq hcq hb0 hc0 hbc1 hb_ne k, ← tsum_mul_left]
        refine tsum_congr fun m ↦ by ring
    _ = (TauCeti.qPochhammerInf (b / c) q / TauCeti.qPochhammerInf b q) *
          ∑' n : ℕ, TauCeti.qPochhammer c q n * (b / c) ^ n / TauCeti.qPochhammer q q n *
            ∑' m : ℕ, (a ^ (m + 1) - b ^ (m + 1)) / (1 - c * q ^ (m + n + 1)) := by
        rw [tsum_mul_left, ← hcomm]
        congr 1; exact tsum_congr fun n ↦ tsum_mul_left


end Papers.arxiv_2011_07767
