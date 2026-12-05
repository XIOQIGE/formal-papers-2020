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

/-!
# Theorem 2.2: Two-Variable Generalization of Andrews--Garvan--Liang and Dixit--Maji `(1.13)`

This module derives Theorem 2.2 (`(2.2)`) and the one-variable Dixit--Maji specialization
`dixit_maji_one_var` (`(1.13)`) from `theorem_2_1` under standard Lean axioms:

- **Theorem 2.2 (`theorem_2_2`, `(2.2)`)**:
  Proved for `‖z * q‖ < 1` (`theorem_2_2_small`) by taking `a → 0` in `theorem_2_1` via
  dominated convergence, and analytically continued to all `z` satisfying `1 - z * q ^ k ≠ 0`
  (`1 ≤ k`) via pole-clearing (`eqOn_ball_of_eqOn_small_ball`).
- **One-variable Dixit--Maji identity (`dixit_maji_one_var`, `(1.13)`)**:
  Obtained from `theorem_2_2` at `d = 1`, extending to `c = 1` via `oneAddDivSeq q`.

## Main declarations

- `Papers.«arxiv-2011.07767».theorem_2_2`
- `Papers.«arxiv-2011.07767».dixit_maji_one_var`

## Source correspondence

Source file: `main.tex`:
- Section 1 (`L262–265`): Dixit--Maji one-variable identity `(1.13)`.
- Section 2 (`L283–288`): Theorem 2.2 (`(2.2)`).
-/

public section

namespace Papers.arxiv_2011_07767

/-! ### Section 2 & 1: Theorem 2.2, Dixit--Maji `(1.13)`, and Andrews--Garvan--Liang `(1.10)` -/

private theorem theorem_2_2_small {c d q z : ℂ} (hq : ‖q‖ < 1) (hcq : ‖c * q‖ < 1)
    (hc0 : c ≠ 0) (hd0 : d ≠ 0) (hzq : ‖z * q‖ < 1) :
    (∑' n : ℕ, (-z) ^ (n + 1) * TauCeti.qPochhammer (c / d) q (n + 1) * d ^ (n + 1) *
        q ^ ((n + 1) * (n + 2) / 2) /
        (TauCeti.qPochhammer (z * q) q (n + 1) * TauCeti.qPochhammer (c * q) q (n + 1))) =
      (z * (c - d) / c) *
        ∑' n : ℕ, TauCeti.qPochhammer (z * d * q / c) q n * (c * q) ^ (n + 1) /
          TauCeti.qPochhammer (z * q) q (n + 1) := by
  by_cases hz0 : z = 0
  · subst hz0; simp
  by_cases hq0 : q = 0
  · subst hq0
    have hL : ∀ n : ℕ, (-z) ^ (n + 1) * TauCeti.qPochhammer (c / d) 0 (n + 1) * d ^ (n + 1) *
        (0 : ℂ) ^ ((n + 1) * (n + 2) / 2) /
        (TauCeti.qPochhammer (z * 0) 0 (n + 1) * TauCeti.qPochhammer (c * 0) 0 (n + 1)) = 0 :=
      fun n ↦ by
        simp [zero_pow (Nat.div_pos (by nlinarith) (by norm_num) :
          0 < (n + 1) * (n + 2) / 2).ne']
    have hR : ∀ n : ℕ, TauCeti.qPochhammer (z * d * 0 / c) 0 n * (c * 0) ^ (n + 1) /
        TauCeti.qPochhammer (z * 0) 0 (n + 1) = 0 :=
      fun n ↦ by simp [zero_pow (Nat.succ_ne_zero n)]
    rw [tsum_congr hL, tsum_congr hR, tsum_zero, mul_zero]
  have hzq_pos : 0 < ‖z * q‖ := norm_pos_iff.mpr (mul_ne_zero hz0 hq0)
  have hzq_ne : ∀ k : ℕ, (z * q) * q ^ k ≠ 1 := mul_pow_ne_one_of_norm_lt_one hq hzq
  obtain ⟨Lzq, hLzq_pos, hLzq⟩ := exists_pos_le_norm_qPochhammer hq hzq_ne
  obtain ⟨Lcq, hLcq_pos, hLcq⟩ :=
    exists_pos_le_norm_qPochhammer hq (mul_pow_ne_one_of_norm_lt_one hq hcq)
  obtain ⟨Lw, hLw_pos, hLw⟩ := exists_pos_le_norm_qPochhammer_of_norm_le_half hq
  set B : ℝ := 1 / (2 * (‖d‖ + 1))
  have hB_pos : 0 < B := by positivity
  have hB_le_one : B ≤ 1 := by
    dsimp only [B]; rw [div_le_one (by positivity)]; linarith [norm_nonneg d]
  have hBd_le : B * ‖d‖ ≤ 1 / 2 := by
    dsimp only [B]; rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [norm_nonneg d]
  obtain ⟨C0, δ0, hC0_nonneg, hδ0_pos, hprod_bd⟩ := prod_sub_pow_bound hq hB_pos hB_le_one
  set δ : ℝ := min δ0 (min 1 (min (1 / (2 * (‖d‖ + 1))) (‖z * q‖ / (2 * (‖d‖ + 1)))))
  have hδ_pos : 0 < δ := lt_min hδ0_pos (lt_min one_pos (lt_min (by positivity) (by positivity)))
  have hδ_le_δ0 : δ ≤ δ0 := min_le_left _ _
  have hδ_le_one : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδd_le_half : δ * ‖d‖ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _))) (norm_nonneg d)).trans hBd_le
  have hδd_lt_zq : δ * ‖d‖ < ‖z * q‖ := by
    calc δ * ‖d‖ ≤ ‖z * q‖ / (2 * (‖d‖ + 1)) * ‖d‖ :=
          mul_le_mul_of_nonneg_right ((min_le_right _ _).trans ((min_le_right _ _).trans
            (min_le_right _ _))) (norm_nonneg d)
      _ ≤ ‖z * q‖ / 2 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [norm_nonneg d]
      _ < ‖z * q‖ := half_lt_self hzq_pos
  set u : ℕ → ℂ := posDivSeq δ
  have hu_tend : Filter.Tendsto u Filter.atTop (nhds 0) := tendsto_posDivSeq δ
  set Lterm : ℕ → ℕ → ℂ := fun k n ↦
    (∏ j ∈ Finset.range (n + 1), (u k - (z * q) * q ^ j)) *
      TauCeti.qPochhammer (c / d) q (n + 1) * d ^ (n + 1) /
      (TauCeti.qPochhammer (z * q) q (n + 1) * TauCeti.qPochhammer (c * q) q (n + 1))
  set Rterm : ℕ → ℕ → ℂ := fun k m ↦
    TauCeti.qPochhammer (u k) q m * TauCeti.qPochhammer (z * d * q / c) q m * c ^ m /
      (TauCeti.qPochhammer (z * q) q m * TauCeti.qPochhammer (u k * d) q m) *
      (u k * d * q ^ m / (1 - u k * d * q ^ m) - z * q * q ^ m / (1 - z * q * q ^ m))
  set pref : ℕ → ℂ := fun k ↦ (u k - z * q) * (d - c) / (u k * d - z * q)
  have h21 : ∀ k : ℕ, (∑' n : ℕ, Lterm k n) = pref k * ∑' m : ℕ, Rterm k m := fun k ↦ by
    have hud_lt : ‖u k * d‖ < 1 := by
      rw [norm_mul]
      exact ((mul_le_mul_of_nonneg_right (norm_posDivSeq_le hδ_pos k) (norm_nonneg d)).trans
        hδd_le_half).trans_lt (by norm_num)
    have hudb : u k * d - z * q ≠ 0 := fun h ↦ by
      have hn : ‖u k * d‖ = ‖z * q‖ := congrArg norm (sub_eq_zero.mp h)
      have hlt : ‖u k * d‖ < ‖z * q‖ := by
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_right (norm_posDivSeq_le hδ_pos k)
          (norm_nonneg d)).trans_lt hδd_lt_zq
      linarith
    have h := theorem_2_1 (a := u k) (b := z * q) (c := c) (d := d) hq hud_lt hcq
      (posDivSeq_ne_zero hδ_pos k) hc0 hd0 hudb hzq_ne
    convert h using 1
    · exact tsum_congr fun n ↦ by
        dsimp only [Lterm]; rw [← qPochhammer_div_mul_pow (posDivSeq_ne_zero hδ_pos k) (n + 1),
          mul_pow]; ring
    · congr 1; exact tsum_congr fun m ↦ by
        dsimp only [Rterm]; rw [show z * q * d / c = z * d * q / c by ring]
  have hL_tend :
      Filter.Tendsto (fun k : ℕ ↦ ∑' n : ℕ, Lterm k n) Filter.atTop
        (nhds (∑' n : ℕ, (-z) ^ (n + 1) * TauCeti.qPochhammer (c / d) q (n + 1) * d ^ (n + 1) *
          q ^ ((n + 1) * (n + 2) / 2) /
          (TauCeti.qPochhammer (z * q) q (n + 1) * TauCeti.qPochhammer (c * q) q (n + 1)))) := by
    set Ecd := Real.exp (‖c / d‖ / (1 - ‖q‖))
    refine tendsto_tsum_of_dominated_convergence
      (bound := fun n : ℕ ↦ (C0 * Ecd / (Lzq * Lcq)) * (1 / 2 : ℝ) ^ (n + 1))
      (((summable_geometric_two).mul_left (1 / 2 : ℝ)).congr (fun n ↦ by rw [pow_succ'])
        |>.mul_left _) (fun n ↦ ?_) (Filter.Eventually.of_forall fun k n ↦ ?_)
    · have hp : Filter.Tendsto (fun k : ℕ ↦ ∏ j ∈ Finset.range (n + 1), (u k - (z * q) * q ^ j))
          Filter.atTop (nhds ((-(z * q)) ^ (n + 1) * q ^ ((n + 1).choose 2))) := by
        rw [← prod_neg_mul_pow (z * q) q (n + 1)]
        exact tendsto_finsetProd _ fun j _ ↦ hu_tend.sub_const _
      have hlim_eq :
          (-(z * q)) ^ (n + 1) * q ^ ((n + 1).choose 2) *
              TauCeti.qPochhammer (c / d) q (n + 1) * d ^ (n + 1) =
            (-z) ^ (n + 1) * TauCeti.qPochhammer (c / d) q (n + 1) * d ^ (n + 1) *
              q ^ ((n + 1) * (n + 2) / 2) := by
        rw [show -(z * q) = (-z) * q by ring, mul_pow, ← choose_two_add_self (n + 1), pow_add]; ring
      have hterm := ((hp.mul_const (TauCeti.qPochhammer (c / d) q (n + 1))).mul_const
        (d ^ (n + 1))).div_const
        (TauCeti.qPochhammer (z * q) q (n + 1) * TauCeti.qPochhammer (c * q) q (n + 1))
      rw [hlim_eq] at hterm
      exact hterm
    · dsimp only [Lterm]; rw [norm_div, norm_mul, norm_mul, norm_mul, norm_pow]
      have h1 := hprod_bd ((norm_posDivSeq_le hδ_pos k).trans hδ_le_δ0) (x := z * q) hzq.le (n + 1)
      have h2 : ‖TauCeti.qPochhammer (c / d) q (n + 1)‖ ≤ Ecd :=
        QCalculus.norm_qPochhammer_le_exp _ hq _
      calc _ ≤ (C0 * B ^ (n + 1) * Ecd * ‖d‖ ^ (n + 1)) / (Lzq * Lcq) :=
            div_le_div₀ (by positivity) (by gcongr) (mul_pos hLzq_pos hLcq_pos)
              (mul_le_mul (hLzq _) (hLcq _) hLcq_pos.le (norm_nonneg _))
        _ = C0 * Ecd / (Lzq * Lcq) * (B * ‖d‖) ^ (n + 1) := by rw [mul_pow]; ring
        _ ≤ C0 * Ecd / (Lzq * Lcq) * (1 / 2 : ℝ) ^ (n + 1) := by gcongr
  have hR_sum_tend :
      Filter.Tendsto (fun k : ℕ ↦ ∑' m : ℕ, Rterm k m) Filter.atTop
        (nhds (∑' m : ℕ, -(z / c) *
          (TauCeti.qPochhammer (z * d * q / c) q m * (c * q) ^ (m + 1) /
            TauCeti.qPochhammer (z * q) q (m + 1)))) := by
    set E1 := Real.exp (1 / (1 - ‖q‖))
    set E2 := Real.exp (‖z * d * q / c‖ / (1 - ‖q‖))
    have h1zq_pos : 0 < 1 - ‖z * q‖ := sub_pos.mpr hzq
    refine tendsto_tsum_of_dominated_convergence
      (bound := fun m : ℕ ↦
        (E1 * E2 * (1 + ‖z * q‖ / (1 - ‖z * q‖)) / (Lzq * Lw)) * ‖c * q‖ ^ m)
      ((summable_geometric_of_lt_one (norm_nonneg _) hcq).mul_left _) (fun m ↦ ?_)
      (Filter.Eventually.of_forall fun k m ↦ ?_)
    · have hp1 : Filter.Tendsto (fun k ↦ TauCeti.qPochhammer (u k) q m) Filter.atTop (nhds 1) := by
        simpa using tendsto_qPochhammer_zero hu_tend 1 q m
      have hp2 := tendsto_qPochhammer_zero hu_tend d q m
      have hnum_d : Filter.Tendsto (fun k : ℕ ↦ u k * d * q ^ m) Filter.atTop (nhds 0) := by
        simpa using (hu_tend.mul_const d).mul_const (q ^ m)
      have hterm1 :
          Filter.Tendsto
            (fun k : ℕ ↦ u k * d * q ^ m / (1 - u k * d * q ^ m) -
              z * q * q ^ m / (1 - z * q * q ^ m))
            Filter.atTop (nhds (-(z * q * q ^ m / (1 - z * q * q ^ m)))) := by
        have hdiv := hnum_d.div (by simpa using tendsto_const_nhds.sub hnum_d) one_ne_zero
        have h0 : Filter.Tendsto (fun k : ℕ ↦ u k * d * q ^ m / (1 - u k * d * q ^ m))
            Filter.atTop (nhds 0) := by simpa using hdiv.congr fun k ↦ Pi.div_apply _ _ k
        simpa using h0.sub_const _
      have hzm : TauCeti.qPochhammer (z * q) q m ≠ 0 :=
        TauCeti.qPochhammer_ne_zero_iff.mpr fun j _ ↦ hzq_ne j
      have hfrac :
          Filter.Tendsto
            (fun k : ℕ ↦ TauCeti.qPochhammer (u k) q m * TauCeti.qPochhammer (z * d * q / c) q m *
              c ^ m / (TauCeti.qPochhammer (z * q) q m * TauCeti.qPochhammer (u k * d) q m))
            Filter.atTop (nhds (TauCeti.qPochhammer (z * d * q / c) q m * c ^ m /
              TauCeti.qPochhammer (z * q) q m)) := by
        have h :=
          ((hp1.mul_const (TauCeti.qPochhammer (z * d * q / c) q m)).mul_const (c ^ m)).div
            (hp2.const_mul (TauCeti.qPochhammer (z * q) q m)) (by simpa using hzm)
        simpa using h.congr fun k ↦ Pi.div_apply _ _ k
      have hlim_eq :
          (TauCeti.qPochhammer (z * d * q / c) q m * c ^ m / TauCeti.qPochhammer (z * q) q m) *
            (-(z * q * q ^ m / (1 - z * q * q ^ m))) =
            -(z / c) * (TauCeti.qPochhammer (z * d * q / c) q m * (c * q) ^ (m + 1) /
              TauCeti.qPochhammer (z * q) q (m + 1)) := by
        have h1zm : 1 - z * q * q ^ m ≠ 0 := sub_ne_zero.mpr (hzq_ne m).symm
        rw [TauCeti.qPochhammer_succ, mul_pow, pow_succ' c m, pow_succ' q m]
        field_simp [hc0, hzm, h1zm]
      exact hlim_eq ▸ hfrac.mul hterm1
    · have hwnorm : ‖u k * d‖ ≤ 1 / 2 := by
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_right (norm_posDivSeq_le hδ_pos k) (norm_nonneg d)).trans
          hδd_le_half
      have h1udm : 1 / 2 ≤ ‖1 - u k * d * q ^ m‖ := by
        linarith [norm_one_sub_mul_pow_ge (x := u k * d) hq hwnorm m]
      have h1zqm : 1 - ‖z * q‖ ≤ ‖1 - z * q * q ^ m‖ := norm_one_sub_mul_pow_ge hq le_rfl m
      have hrew : Rterm k m =
          (TauCeti.qPochhammer (u k) q m * TauCeti.qPochhammer (z * d * q / c) q m /
            (TauCeti.qPochhammer (z * q) q m * TauCeti.qPochhammer (u k * d) q m)) *
            ((c * q) ^ m * (u k * d / (1 - u k * d * q ^ m) - z * q / (1 - z * q * q ^ m))) := by
        dsimp only [Rterm]; rw [mul_pow]; ring
      rw [hrew, norm_mul, norm_div, norm_mul, norm_mul, norm_mul, norm_pow]
      have h1 : ‖TauCeti.qPochhammer (u k) q m‖ ≤ E1 :=
        norm_qPochhammer_le_exp_of_le hq ((norm_posDivSeq_le hδ_pos k).trans hδ_le_one) m
      have h2 : ‖TauCeti.qPochhammer (z * d * q / c) q m‖ ≤ E2 :=
        QCalculus.norm_qPochhammer_le_exp _ hq m
      have hdiff_bd : ‖u k * d / (1 - u k * d * q ^ m) - z * q / (1 - z * q * q ^ m)‖ ≤
          1 + ‖z * q‖ / (1 - ‖z * q‖) := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_div]
          exact (div_le_div₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hwnorm (by norm_num) h1udm).trans
            (by norm_num)
        · rw [norm_div]; exact div_le_div₀ (norm_nonneg _) le_rfl h1zq_pos h1zqm
      have hfrac_bd :
          ‖TauCeti.qPochhammer (u k) q m‖ * ‖TauCeti.qPochhammer (z * d * q / c) q m‖ /
              (‖TauCeti.qPochhammer (z * q) q m‖ * ‖TauCeti.qPochhammer (u k * d) q m‖) ≤
            E1 * E2 / (Lzq * Lw) :=
        div_le_div₀ (by positivity) (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
          (mul_pos hLzq_pos hLw_pos)
          (mul_le_mul (hLzq m) (hLw _ hwnorm m) hLw_pos.le (norm_nonneg _))
      calc _ ≤ (E1 * E2 / (Lzq * Lw)) * (‖c * q‖ ^ m * (1 + ‖z * q‖ / (1 - ‖z * q‖))) := by gcongr
        _ = E1 * E2 * (1 + ‖z * q‖ / (1 - ‖z * q‖)) / (Lzq * Lw) * ‖c * q‖ ^ m := by ring
  have hpref_tend : Filter.Tendsto pref Filter.atTop (nhds (d - c)) := by
    have hnum : Filter.Tendsto (fun k : ℕ ↦ (u k - z * q) * (d - c)) Filter.atTop
        (nhds (-(z * q) * (d - c))) := by
      simpa using (hu_tend.sub_const (z * q)).mul_const (d - c)
    have hden : Filter.Tendsto (fun k : ℕ ↦ u k * d - z * q) Filter.atTop (nhds (-(z * q))) := by
      simpa using (hu_tend.mul_const d).sub_const (z * q)
    have hdiv := hnum.div hden (neg_ne_zero.mpr (mul_ne_zero hz0 hq0))
    have hval : -(z * q) * (d - c) / -(z * q) = d - c := by field_simp [mul_ne_zero hz0 hq0]
    exact hval ▸ hdiv.congr fun k ↦ Pi.div_apply _ _ k
  have hlim := tendsto_nhds_unique (hL_tend.congr fun k ↦ h21 k) (hpref_tend.mul hR_sum_tend)
  rw [tsum_mul_left] at hlim
  rw [hlim, ← mul_assoc, show (d - c) * -(z / c) = z * (c - d) / c by field_simp [hc0]; ring]

/-- **Theorem 2.2 (`(2.2)`)**: Two-variable generalization of the Andrews--Garvan--Liang /
Dixit--Maji identity, valid for all `‖q‖ < 1`, `‖c * q‖ < 1`, `c ≠ 0`, `d ≠ 0`, and
`1 - z * q ^ k ≠ 0` (`1 ≤ k`). -/
theorem theorem_2_2 {c d q z : ℂ} (hq : ‖q‖ < 1) (hcq : ‖c * q‖ < 1) (hc0 : c ≠ 0)
    (hd0 : d ≠ 0) (hz : ∀ k : ℕ, 1 ≤ k → 1 - z * q ^ k ≠ 0) :
    (∑' n : ℕ, (-z) ^ (n + 1) * TauCeti.qPochhammer (c / d) q (n + 1) * d ^ (n + 1) *
        q ^ ((n + 1) * (n + 2) / 2) /
        (TauCeti.qPochhammer (z * q) q (n + 1) * TauCeti.qPochhammer (c * q) q (n + 1))) =
      (z * (c - d) / c) *
        ∑' n : ℕ, TauCeti.qPochhammer (z * d * q / c) q n * (c * q) ^ (n + 1) /
          TauCeti.qPochhammer (z * q) q (n + 1) := by
  by_cases hzq : ‖z * q‖ < 1
  · exact theorem_2_2_small hq hcq hc0 hd0 hzq
  have hq0 : q ≠ 0 := fun hq' ↦ by rw [hq', mul_zero, norm_zero] at hzq; exact hzq one_pos
  have hqnorm_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  set R : ℝ := ‖z‖ + 1
  have hR_pos : 0 < R := by positivity
  set r : ℝ := min R (1 / (2 * ‖q‖))
  have hr_pos : 0 < r := lt_min hR_pos (by positivity)
  have htend_pow : Filter.Tendsto (fun M : ℕ ↦ R * ‖q‖ ^ (M + 1)) Filter.atTop (nhds 0) := by
    simpa [pow_succ', mul_assoc] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).const_mul (R * ‖q‖)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    (htend_pow.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  have hMR : R * ‖q‖ ^ (M + 1) ≤ 1 / 2 := hM M le_rfl
  obtain ⟨Lw, hLw_pos, hLw⟩ := exists_pos_le_norm_qPochhammer_of_norm_le_half hq
  obtain ⟨Lcq, hLcq_pos, hLcq⟩ :=
    exists_pos_le_norm_qPochhammer hq (mul_pow_ne_one_of_norm_lt_one hq hcq)
  let Lc : ℕ → ℂ → ℂ := fun n w ↦
    if _ : n + 1 ≤ M then
      TauCeti.qPochhammer (w * q ^ (n + 2)) q (M - (n + 1)) *
        ((-w) ^ (n + 1) * TauCeti.qPochhammer (c / d) q (n + 1) * d ^ (n + 1) *
          q ^ ((n + 1) * (n + 2) / 2)) / TauCeti.qPochhammer (c * q) q (n + 1)
    else
      (-w) ^ (n + 1) * TauCeti.qPochhammer (c / d) q (n + 1) * d ^ (n + 1) *
        q ^ ((n + 1) * (n + 2) / 2) /
        (TauCeti.qPochhammer (w * q ^ (M + 1)) q (n + 1 - M) *
          TauCeti.qPochhammer (c * q) q (n + 1))
  let Rc : ℕ → ℂ → ℂ := fun n w ↦
    if _ : n + 1 ≤ M then
      TauCeti.qPochhammer (w * q ^ (n + 2)) q (M - (n + 1)) *
        (TauCeti.qPochhammer (w * d * q / c) q n * (c * q) ^ (n + 1))
    else
      TauCeti.qPochhammer (w * d * q / c) q n * (c * q) ^ (n + 1) /
        TauCeti.qPochhammer (w * q ^ (M + 1)) q (n + 1 - M)
  have hwM_ne : ∀ w ∈ Metric.ball (0 : ℂ) R, ∀ t : ℕ,
      TauCeti.qPochhammer (w * q ^ (M + 1)) q t ≠ 0 := by
    intro w hw t hz'
    have hwn : ‖w * q ^ (M + 1)‖ ≤ 1 / 2 := by
      rw [Metric.mem_ball, dist_zero_right] at hw; rw [norm_mul, norm_pow]
      exact (mul_le_mul_of_nonneg_right hw.le (pow_nonneg (norm_nonneg q) _)).trans hMR
    have := hLw (w * q ^ (M + 1)) hwn t; rw [hz', norm_zero] at this; linarith
  have hLc_diff : ∀ n : ℕ, DifferentiableOn ℂ (Lc n) (Metric.ball 0 R) := fun n ↦ by
    have hd1 : Differentiable ℂ fun w ↦ TauCeti.qPochhammer (w * q ^ (n + 2)) q (M - (n + 1)) :=
      differentiable_qPochhammer q _ (by fun_prop)
    have hd2 : Differentiable ℂ fun w ↦ TauCeti.qPochhammer (w * q ^ (M + 1)) q (n + 1 - M) :=
      differentiable_qPochhammer q _ (by fun_prop)
    dsimp only [Lc]; split_ifs
    · exact (by fun_prop : Differentiable ℂ _).differentiableOn
    · exact DifferentiableOn.fun_div (by fun_prop : Differentiable ℂ _).differentiableOn
        (by fun_prop : Differentiable ℂ _).differentiableOn
        fun w hw ↦ mul_ne_zero (hwM_ne w hw _) (qPochhammer_ne_zero_of_norm_lt_one hq hcq _)
  have hRc_diff : ∀ n : ℕ, DifferentiableOn ℂ (Rc n) (Metric.ball 0 R) := fun n ↦ by
    have hd1 : Differentiable ℂ fun w ↦ TauCeti.qPochhammer (w * q ^ (n + 2)) q (M - (n + 1)) :=
      differentiable_qPochhammer q _ (by fun_prop)
    have hd2 : Differentiable ℂ fun w ↦ TauCeti.qPochhammer (w * q ^ (M + 1)) q (n + 1 - M) :=
      differentiable_qPochhammer q _ (by fun_prop)
    have hd3 : Differentiable ℂ fun w ↦ TauCeti.qPochhammer (w * d * q / c) q n :=
      differentiable_qPochhammer q n (by fun_prop)
    dsimp only [Rc]; split_ifs
    · exact (by fun_prop : Differentiable ℂ _).differentiableOn
    · exact DifferentiableOn.fun_div (by fun_prop : Differentiable ℂ _).differentiableOn
        hd2.differentiableOn fun w hw ↦ hwM_ne w hw _
  set Ecd := Real.exp (‖c / d‖ / (1 - ‖q‖))
  set ERq := Real.exp (R / (1 - ‖q‖))
  have h1ERq : 1 ≤ ERq := Real.one_le_exp (div_nonneg hR_pos.le (sub_pos.mpr hq).le)
  set ML : ℕ → ℝ := fun n ↦
    (ERq * Ecd / min (Lw * Lcq) Lcq) * (R * ‖d‖) ^ (n + 1) * ‖q‖ ^ ((n + 1) * (n + 2) / 2)
  have hML_sum : Summable ML :=
    ((summable_pow_mul_tri (norm_nonneg q) hq (R * ‖d‖) (by positivity)).mul_left
      (ERq * Ecd / min (Lw * Lcq) Lcq)).congr fun n ↦ by dsimp only [ML]; ring
  have hML_bd : ∀ n : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) R, ‖Lc n w‖ ≤ ML n := fun n w hw ↦ by
    have hwR : ‖w‖ ≤ R := by rw [Metric.mem_ball, dist_zero_right] at hw; exact hw.le
    have hcd : ‖TauCeti.qPochhammer (c / d) q (n + 1)‖ ≤ Ecd :=
      QCalculus.norm_qPochhammer_le_exp _ hq _
    have hnum_pow :
        ‖(-w) ^ (n + 1) * TauCeti.qPochhammer (c / d) q (n + 1) * d ^ (n + 1) *
            q ^ ((n + 1) * (n + 2) / 2)‖ ≤
          Ecd * (R * ‖d‖) ^ (n + 1) * ‖q‖ ^ ((n + 1) * (n + 2) / 2) := by
      rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_pow, norm_pow, mul_pow]
      calc _ ≤ R ^ (n + 1) * Ecd * ‖d‖ ^ (n + 1) * ‖q‖ ^ ((n + 1) * (n + 2) / 2) := by gcongr
        _ = _ := by ring
    have hden_pos : 0 < min (Lw * Lcq) Lcq := lt_min (mul_pos hLw_pos hLcq_pos) hLcq_pos
    dsimp only [Lc]; split_ifs
    · have hpoch : ‖TauCeti.qPochhammer (w * q ^ (n + 2)) q (M - (n + 1))‖ ≤ ERq :=
        norm_qPochhammer_le_exp_of_le hq (by
          rw [norm_mul, norm_pow]
          exact (mul_le_of_le_one_right (norm_nonneg w)
            (pow_le_one₀ (norm_nonneg q) hq.le)).trans hwR) _
      rw [norm_div, norm_mul]
      calc _ ≤ (ERq * (Ecd * (R * ‖d‖) ^ (n + 1) * ‖q‖ ^ ((n + 1) * (n + 2) / 2))) /
              min (Lw * Lcq) Lcq :=
            div_le_div₀ (by positivity) (mul_le_mul hpoch hnum_pow (norm_nonneg _) (by positivity))
              hden_pos ((min_le_right _ _).trans (hLcq (n + 1)))
        _ = ML n := by dsimp only [ML]; ring
    · have hwn : ‖w * q ^ (M + 1)‖ ≤ 1 / 2 := by
        rw [norm_mul, norm_pow]
        exact (mul_le_mul_of_nonneg_right hwR (pow_nonneg (norm_nonneg q) _)).trans hMR
      have hden : min (Lw * Lcq) Lcq ≤
          ‖TauCeti.qPochhammer (w * q ^ (M + 1)) q (n + 1 - M) *
            TauCeti.qPochhammer (c * q) q (n + 1)‖ := by
        rw [norm_mul]
        exact (min_le_left _ _).trans
          (mul_le_mul (hLw _ hwn _) (hLcq (n + 1)) hLcq_pos.le (norm_nonneg _))
      rw [norm_div]
      calc _ ≤ (Ecd * (R * ‖d‖) ^ (n + 1) * ‖q‖ ^ ((n + 1) * (n + 2) / 2)) /
              min (Lw * Lcq) Lcq :=
            div_le_div₀ (by positivity) hnum_pow hden_pos hden
        _ = (1 * (Ecd * (R * ‖d‖) ^ (n + 1) * ‖q‖ ^ ((n + 1) * (n + 2) / 2))) /
              min (Lw * Lcq) Lcq := by rw [one_mul]
        _ ≤ (ERq * (Ecd * (R * ‖d‖) ^ (n + 1) * ‖q‖ ^ ((n + 1) * (n + 2) / 2))) /
              min (Lw * Lcq) Lcq := by gcongr
        _ = ML n := by dsimp only [ML]; ring
  set ERdqc := Real.exp (R * ‖d * q / c‖ / (1 - ‖q‖))
  set MR : ℕ → ℝ := fun n ↦ (ERq * ERdqc * ‖c * q‖ / min Lw 1) * ‖c * q‖ ^ n
  have hMR_sum : Summable MR := (summable_geometric_of_lt_one (norm_nonneg _) hcq).mul_left _
  have hMR_bd : ∀ n : ℕ, ∀ w ∈ Metric.ball (0 : ℂ) R, ‖Rc n w‖ ≤ MR n := fun n w hw ↦ by
    have hwR : ‖w‖ ≤ R := by rw [Metric.mem_ball, dist_zero_right] at hw; exact hw.le
    have hrd : ‖TauCeti.qPochhammer (w * d * q / c) q n‖ ≤ ERdqc :=
      norm_qPochhammer_le_exp_of_le hq (by
        rw [show w * d * q / c = w * (d * q / c) by ring, norm_mul]
        exact mul_le_mul_of_nonneg_right hwR (norm_nonneg _)) n
    have hmin_pos : 0 < min Lw 1 := lt_min hLw_pos one_pos
    dsimp only [Rc]; split_ifs
    · have hpoch : ‖TauCeti.qPochhammer (w * q ^ (n + 2)) q (M - (n + 1))‖ ≤ ERq :=
        norm_qPochhammer_le_exp_of_le hq (by
          rw [norm_mul, norm_pow]
          exact (mul_le_of_le_one_right (norm_nonneg w)
            (pow_le_one₀ (norm_nonneg q) hq.le)).trans hwR) _
      rw [norm_mul, norm_mul, norm_pow, pow_succ' ‖c * q‖ n]
      calc _ ≤ (ERq * (ERdqc * (‖c * q‖ * ‖c * q‖ ^ n))) / 1 := by rw [div_one]; gcongr
        _ ≤ (ERq * (ERdqc * (‖c * q‖ * ‖c * q‖ ^ n))) / min Lw 1 :=
            div_le_div_of_nonneg_left (by positivity) hmin_pos (min_le_right _ _)
        _ = MR n := by dsimp only [MR]; ring
    · have hwn : ‖w * q ^ (M + 1)‖ ≤ 1 / 2 := by
        rw [norm_mul, norm_pow]
        exact (mul_le_mul_of_nonneg_right hwR (pow_nonneg (norm_nonneg q) _)).trans hMR
      rw [norm_div, norm_mul, norm_pow, pow_succ' ‖c * q‖ n]
      calc _ ≤ (ERdqc * (‖c * q‖ * ‖c * q‖ ^ n)) / min Lw 1 :=
            div_le_div₀ (by positivity) (by gcongr) hmin_pos ((min_le_left _ _).trans (hLw _ hwn _))
        _ = (1 * (ERdqc * (‖c * q‖ * ‖c * q‖ ^ n))) / min Lw 1 := by rw [one_mul]
        _ ≤ (ERq * (ERdqc * (‖c * q‖ * ‖c * q‖ ^ n))) / min Lw 1 := by gcongr
        _ = MR n := by dsimp only [MR]; ring
  set F : ℂ → ℂ := fun w ↦ ∑' n : ℕ, Lc n w
  set G : ℂ → ℂ := fun w ↦ (w * (c - d) / c) * ∑' n : ℕ, Rc n w
  have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 R) :=
    differentiableOn_tsum_of_dominated Metric.isOpen_ball hML_sum hLc_diff hML_bd
  have hG_diff : DifferentiableOn ℂ G (Metric.ball 0 R) := by
    have hsum_rc := differentiableOn_tsum_of_dominated Metric.isOpen_ball hMR_sum hRc_diff hMR_bd
    have hpre : Differentiable ℂ fun w : ℂ ↦ w * (c - d) / c := by fun_prop
    exact hpre.differentiableOn.fun_mul hsum_rc
  have hfactor : ∀ w : ℂ, (∀ k : ℕ, 1 ≤ k → 1 - w * q ^ k ≠ 0) →
      F w = TauCeti.qPochhammer (w * q) q M *
        (∑' n : ℕ, (-w) ^ (n + 1) * TauCeti.qPochhammer (c / d) q (n + 1) * d ^ (n + 1) *
          q ^ ((n + 1) * (n + 2) / 2) /
          (TauCeti.qPochhammer (w * q) q (n + 1) * TauCeti.qPochhammer (c * q) q (n + 1))) ∧
      G w = TauCeti.qPochhammer (w * q) q M *
        ((w * (c - d) / c) *
          ∑' n : ℕ, TauCeti.qPochhammer (w * d * q / c) q n * (c * q) ^ (n + 1) /
            TauCeti.qPochhammer (w * q) q (n + 1)) := fun w hw_ne ↦ by
    have hwq_ne : ∀ j : ℕ, TauCeti.qPochhammer (w * q) q j ≠ 0 := fun j ↦
      TauCeti.qPochhammer_ne_zero_iff.mpr fun k _ h1 ↦ by
        rw [mul_assoc, ← pow_succ'] at h1
        exact hw_ne (k + 1) (by omega) (by rw [h1, sub_self])
    have hsp1 : ∀ n (hn : n + 1 ≤ M),
        TauCeti.qPochhammer (w * q) q M =
          TauCeti.qPochhammer (w * q) q (n + 1) *
            TauCeti.qPochhammer (w * q ^ (n + 2)) q (M - (n + 1)) := fun n hn ↦ by
      have h := TauCeti.qPochhammer_add (w * q) q (n + 1) (M - (n + 1))
      rwa [Nat.add_sub_of_le hn, mul_assoc, ← pow_succ'] at h
    have hsp2 : ∀ n (hn : M ≤ n + 1),
        TauCeti.qPochhammer (w * q) q (n + 1) =
          TauCeti.qPochhammer (w * q) q M *
            TauCeti.qPochhammer (w * q ^ (M + 1)) q (n + 1 - M) := fun n hn ↦ by
      have h := TauCeti.qPochhammer_add (w * q) q M (n + 1 - M)
      rwa [Nat.add_sub_of_le hn, mul_assoc, ← pow_succ'] at h
    refine ⟨?_, ?_⟩
    · dsimp only [F]; rw [← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
      dsimp only [Lc]; split_ifs with hn
      · rw [hsp1 n hn]; field_simp [hwq_ne (n + 1)]
      · rw [hsp2 n (by omega)]; field_simp [hwq_ne M]
    · dsimp only [G]; rw [mul_left_comm (TauCeti.qPochhammer (w * q) q M)]; congr 1
      rw [← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
      dsimp only [Rc]; split_ifs with hn
      · rw [hsp1 n hn]; field_simp [hwq_ne (n + 1)]
      · rw [hsp2 n (by omega)]; field_simp [hwq_ne M]
  have heq_small : ∀ w ∈ Metric.ball (0 : ℂ) r, F w = G w := fun w hw ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hw_lt : ‖w * q‖ < 1 := by
      rw [norm_mul]
      calc ‖w‖ * ‖q‖ < (1 / (2 * ‖q‖)) * ‖q‖ :=
            mul_lt_mul_of_pos_right (hw.trans_le (min_le_right _ _)) hqnorm_pos
        _ = 1 / 2 := by field_simp [hqnorm_pos.ne']
        _ < 1 := by norm_num
    obtain ⟨hFw, hGw⟩ := hfactor w fun k hk ↦ by
      rcases Nat.exists_eq_add_of_le' hk with ⟨j, rfl⟩
      rw [pow_succ', ← mul_assoc]; exact one_sub_mul_pow_ne_zero hq hw_lt j
    rw [hFw, hGw, theorem_2_2_small hq hcq hc0 hd0 hw_lt]
  have heq_z := eqOn_ball_of_eqOn_small_ball hr_pos (min_le_left _ _) hF_diff hG_diff heq_small z
    (by rw [Metric.mem_ball, dist_zero_right]; linarith)
  obtain ⟨hFz, hGz⟩ := hfactor z hz
  rw [hFz, hGz] at heq_z
  have hzM_ne : TauCeti.qPochhammer (z * q) q M ≠ 0 :=
    TauCeti.qPochhammer_ne_zero_iff.mpr fun k _ h1 ↦ by
      rw [mul_assoc, ← pow_succ'] at h1; exact hz (k + 1) (by omega) (by rw [h1, sub_self])
  exact mul_left_cancel₀ hzM_ne heq_z

private theorem dixit_maji_one_var_of_ne {c q z : ℂ} (hq : ‖q‖ < 1) (hcq : ‖c * q‖ < 1)
    (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hz : ∀ k : ℕ, 1 ≤ k → 1 - z * q ^ k ≠ 0) :
    (∑' n : ℕ, (-1 : ℂ) ^ n * z ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2) /
        ((1 - c * q ^ (n + 1)) * TauCeti.qPochhammer (z * q) q (n + 1))) =
      (z / c) *
        ∑' n : ℕ, TauCeti.qPochhammer (z * q / c) q n * (c * q) ^ (n + 1) /
          TauCeti.qPochhammer (z * q) q (n + 1) := by
  have h22 := theorem_2_2 (d := 1) hq hcq hc0 one_ne_zero hz
  have hL :
      (∑' n : ℕ, (-z) ^ (n + 1) * TauCeti.qPochhammer (c / 1) q (n + 1) * (1 : ℂ) ^ (n + 1) *
          q ^ ((n + 1) * (n + 2) / 2) /
          (TauCeti.qPochhammer (z * q) q (n + 1) * TauCeti.qPochhammer (c * q) q (n + 1))) =
        -(1 - c) * ∑' n : ℕ, (-1 : ℂ) ^ n * z ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2) /
          ((1 - c * q ^ (n + 1)) * TauCeti.qPochhammer (z * q) q (n + 1)) := by
    rw [← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
    have hcqn := qPochhammer_ne_zero_of_norm_lt_one hq hcq n
    have hcq1 : 1 - c * q ^ (n + 1) ≠ 0 := by
      rw [pow_succ', ← mul_assoc]; exact one_sub_mul_pow_ne_zero hq hcq n
    have hzq1 : TauCeti.qPochhammer (z * q) q (n + 1) ≠ 0 :=
      TauCeti.qPochhammer_ne_zero_iff.mpr fun k _ h1 ↦ by
        rw [mul_assoc, ← pow_succ'] at h1; exact hz (k + 1) (by omega) (by rw [h1, sub_self])
    have hrat := qPochhammer_ratio_succ c q n hcqn hcq1
    simp only [div_one, one_pow, mul_one]
    rw [neg_eq_neg_one_mul z, mul_pow, pow_succ' (-1 : ℂ) n]
    calc _ = -((-1 : ℂ) ^ n * z ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2) /
            TauCeti.qPochhammer (z * q) q (n + 1)) *
            (TauCeti.qPochhammer c q (n + 1) / TauCeti.qPochhammer (c * q) q (n + 1)) := by ring
      _ = _ := by rw [hrat]; field_simp [hcq1, hzq1]
  have hR :
      (z * (c - 1) / c) *
          (∑' n : ℕ, TauCeti.qPochhammer (z * 1 * q / c) q n * (c * q) ^ (n + 1) /
            TauCeti.qPochhammer (z * q) q (n + 1)) =
        -(1 - c) * ((z / c) *
          ∑' n : ℕ, TauCeti.qPochhammer (z * q / c) q n * (c * q) ^ (n + 1) /
            TauCeti.qPochhammer (z * q) q (n + 1)) := by
    rw [← mul_assoc]; congr 1 <;> [field_simp [hc0]; simp only [mul_one]]; ring
  rw [hL, hR] at h22
  exact mul_left_cancel₀ (neg_ne_zero.mpr (sub_ne_zero.mpr hc1.symm)) h22

/-- **Equation `(1.13)`**: One-variable Dixit--Maji identity. -/
theorem dixit_maji_one_var {c q z : ℂ} (hq : ‖q‖ < 1) (hcq : ‖c * q‖ < 1) (hc0 : c ≠ 0)
    (hz : ∀ k : ℕ, 1 ≤ k → 1 - z * q ^ k ≠ 0) :
    (∑' n : ℕ, (-1 : ℂ) ^ n * z ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2) /
        ((1 - c * q ^ (n + 1)) * TauCeti.qPochhammer (z * q) q (n + 1))) =
      (z / c) *
        ∑' n : ℕ, TauCeti.qPochhammer (z * q / c) q n * (c * q) ^ (n + 1) /
          TauCeti.qPochhammer (z * q) q (n + 1) := by
  by_cases hc1 : c = 1
  · subst hc1
    by_cases hq0 : q = 0
    · subst hq0
      have hL : ∀ n : ℕ, (-1 : ℂ) ^ n * z ^ (n + 1) * (0 : ℂ) ^ ((n + 1) * (n + 2) / 2) /
          ((1 - 1 * (0 : ℂ) ^ (n + 1)) * TauCeti.qPochhammer (z * 0) 0 (n + 1)) = 0 :=
        fun n ↦ by
          simp [zero_pow (Nat.div_pos (by nlinarith) (by norm_num) :
            0 < (n + 1) * (n + 2) / 2).ne']
      have hR : ∀ n : ℕ, TauCeti.qPochhammer (z * 0 / 1) 0 n * ((1 : ℂ) * 0) ^ (n + 1) /
          TauCeti.qPochhammer (z * 0) 0 (n + 1) = 0 :=
        fun n ↦ by simp [zero_pow (Nat.succ_ne_zero n)]
      rw [tsum_congr hL, tsum_congr hR, tsum_zero, mul_zero]
    set ρ : ℝ := (1 + ‖q‖) / 2
    set u : ℕ → ℂ := oneAddDivSeq q
    have hρ0 : 0 ≤ ρ := by dsimp only [ρ]; linarith [norm_nonneg q]
    have hρ1 : ρ < 1 := by dsimp only [ρ]; linarith
    have hu_tend : Filter.Tendsto u Filter.atTop (nhds 1) := tendsto_oneAddDivSeq q
    have hzq_ne : ∀ j : ℕ, (z * q) * q ^ j ≠ 1 := fun j h1 ↦ by
      rw [mul_assoc, ← pow_succ'] at h1; exact hz (j + 1) (by omega) (by rw [h1, sub_self])
    obtain ⟨Lzq, hLzq_pos, hLzq⟩ := exists_pos_le_norm_qPochhammer hq hzq_ne
    have hL_tend :
        Filter.Tendsto
          (fun k : ℕ ↦ ∑' n : ℕ, (-1 : ℂ) ^ n * z ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2) /
            ((1 - u k * q ^ (n + 1)) * TauCeti.qPochhammer (z * q) q (n + 1)))
          Filter.atTop
          (nhds (∑' n : ℕ, (-1 : ℂ) ^ n * z ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2) /
            ((1 - (1 : ℂ) * q ^ (n + 1)) * TauCeti.qPochhammer (z * q) q (n + 1)))) := by
      refine tendsto_tsum_of_dominated_convergence
        (bound := fun n : ℕ ↦
          (1 / ((1 - ρ) * Lzq)) * (‖z‖ ^ (n + 1) * ‖q‖ ^ ((n + 1) * (n + 2) / 2)))
        ((summable_pow_mul_tri (norm_nonneg q) hq ‖z‖ (norm_nonneg z)).mul_left _)
        (fun n ↦ ?_) (Filter.Eventually.of_forall fun k n ↦ ?_)
      · have h1q : 1 - (1 : ℂ) * q ^ (n + 1) ≠ 0 := by
          rw [one_mul, pow_succ']; exact one_sub_mul_pow_ne_zero hq hq n
        have hzq_p : TauCeti.qPochhammer (z * q) q (n + 1) ≠ 0 :=
          TauCeti.qPochhammer_ne_zero_iff.mpr fun j _ ↦ hzq_ne j
        exact tendsto_const_nhds.div
          ((tendsto_const_nhds.sub (hu_tend.mul_const _)).mul_const _) (mul_ne_zero h1q hzq_p)
      · rw [norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
          norm_pow, norm_pow, norm_mul]
        have h1uq : 1 - ρ ≤ ‖1 - u k * q ^ (n + 1)‖ := by
          rw [pow_succ', ← mul_assoc]
          exact norm_one_sub_mul_pow_ge hq (norm_oneAddDivSeq_mul_le hq k) n
        calc _ ≤ (‖z‖ ^ (n + 1) * ‖q‖ ^ ((n + 1) * (n + 2) / 2)) / ((1 - ρ) * Lzq) :=
              div_le_div₀ (by positivity) le_rfl (mul_pos (sub_pos.mpr hρ1) hLzq_pos)
                (mul_le_mul h1uq (hLzq _) hLzq_pos.le (by linarith))
          _ = _ := by ring
    have hR_sum_tend :
        Filter.Tendsto
          (fun k : ℕ ↦ ∑' n : ℕ, TauCeti.qPochhammer (z * q / u k) q n * (u k * q) ^ (n + 1) /
            TauCeti.qPochhammer (z * q) q (n + 1))
          Filter.atTop
          (nhds (∑' n : ℕ, TauCeti.qPochhammer (z * q / 1) q n * ((1 : ℂ) * q) ^ (n + 1) /
            TauCeti.qPochhammer (z * q) q (n + 1))) := by
      set Ezq := Real.exp (‖z * q‖ / (1 - ‖q‖))
      refine tendsto_tsum_of_dominated_convergence
        (bound := fun n : ℕ ↦ (Ezq * ρ / Lzq) * ρ ^ n)
        ((summable_geometric_of_lt_one hρ0 hρ1).mul_left _) (fun n ↦ ?_)
        (Filter.Eventually.of_forall fun k n ↦ ?_)
      · have ht := ((tendsto_qPochhammer_div hu_tend (z * q) q n).mul
          ((hu_tend.mul_const q).pow (n + 1))).div_const
          (TauCeti.qPochhammer (z * q) q (n + 1))
        rw [div_one]; exact ht
      · rw [norm_div, norm_mul, norm_pow, pow_succ']
        have hnorm : ‖z * q / u k‖ ≤ ‖z * q‖ := by
          rw [norm_div]
          exact div_le_self (norm_nonneg (z * q)) (one_le_norm_oneAddDivSeq hq k)
        have h1 : ‖TauCeti.qPochhammer (z * q / u k) q n‖ ≤ Ezq :=
          norm_qPochhammer_le_exp_of_le hq hnorm n
        have hmul_le : ‖u k * q‖ * ‖u k * q‖ ^ n ≤ ρ * ρ ^ n :=
          mul_le_mul (norm_oneAddDivSeq_mul_le hq k)
            (pow_le_pow_left₀ (norm_nonneg _) (norm_oneAddDivSeq_mul_le hq k) n)
            (by positivity) hρ0
        calc _ ≤ (Ezq * (ρ * ρ ^ n)) / Lzq :=
              div_le_div₀ (by positivity) (mul_le_mul h1 hmul_le (by positivity) (by positivity))
                hLzq_pos (hLzq _)
          _ = Ezq * ρ / Lzq * ρ ^ n := by ring
    simpa using tendsto_nhds_unique
      (hL_tend.congr fun k ↦ dixit_maji_one_var_of_ne hq
        ((norm_oneAddDivSeq_mul_le hq k).trans_lt hρ1)
        (oneAddDivSeq_ne_zero hq k) (oneAddDivSeq_ne_one hq k) hz)
      ((tendsto_const_nhds.div hu_tend one_ne_zero).mul hR_sum_tend)
  · exact dixit_maji_one_var_of_ne hq hcq hc0 hc1 hz


end Papers.arxiv_2011_07767
