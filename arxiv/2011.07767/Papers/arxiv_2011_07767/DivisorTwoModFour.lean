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

public import Papers.arxiv_2011_07767.BivariateAGL
public import Papers.arxiv_2011_07767.MultiplicityQSeries

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Analysis.Normed.Ring.InfiniteSum
import TauCeti.NumberTheory.TsumDivisorsAntidiagonal

/-!
# Section 6: `d = -1` Specialization `(6.1)`, Divisor Parity, and Theorem 2.6

This module establishes the `d = -1` specialization `(6.1)` of Theorem 2.2 together with
Glaisher's divisor-parity identity and Theorem 2.6 (`(2.7)`) from Sections 2.1 and 6 of
`arXiv:2011.07767` under standard Lean axioms:

- `agl_bivariate_d_neg_one` (`(6.1)`), `divisor_two_mod_four_qseries` (`(6.2)`).
- `glaisher_divisor_parity` (`∑_{d ∣ n} (-1)^{d + n/d} = d(n) - 4 d_{2,4}(n)`).
- `theorem_2_6` (`(2.7)`) and concrete `n = 6` verification `theorem_2_6_six`.
- Reusable `omegaG` generating-function expansion API (`omegaG`, `omegaG_summable`,
  `omega_L_eq`, `omegaG_compact_term`) shared with `DivisorOverpartition`.

## Main declarations

- `Papers.«arxiv-2011.07767».agl_bivariate_d_neg_one`
- `Papers.«arxiv-2011.07767».divisor_two_mod_four_qseries`
- `Papers.«arxiv-2011.07767».glaisher_divisor_parity`
- `Papers.«arxiv-2011.07767».theorem_2_6`
- `Papers.«arxiv-2011.07767».theorem_2_6_six`

## Source correspondence

Source file: `main.tex`:
- Section 2.1 (`L449–480`): Theorem 2.6 (`(2.7)`) and `n = 6` table.
- Section 6 (`L1138–1147`, `L1175–1179`, `L1210–1244`): eqs. `(6.1)`, `(6.2)`, Glaisher's
  divisor parity identity, and proof of Theorem 2.6.
-/

public section

namespace Papers.arxiv_2011_07767

/-! ### Section 6: Specialization `d = -1`, `(6.1)` and `(6.2)` -/

private lemma continuous_qPochhammer (q : ℂ) (n : ℕ) :
    Continuous (fun w : ℂ ↦ TauCeti.qPochhammer w q n) :=
  (differentiable_qPochhammer q n differentiable_id).continuous

private lemma agl_bivariate_d_neg_one_ne {c q z : ℂ} (hq : ‖q‖ < 1) (hcq : ‖c * q‖ < 1)
    (hc0 : c ≠ 0) (hc1 : c ≠ -1) (hz0 : z ≠ 0) (hz : ∀ k : ℕ, 1 ≤ k → 1 - z * q ^ k ≠ 0) :
    (∑' n : ℕ, z ^ n * TauCeti.qPochhammer (-c * q) q n * q ^ ((n + 1) * (n + 2) / 2) /
        (TauCeti.qPochhammer (z * q) q (n + 1) * TauCeti.qPochhammer (c * q) q (n + 1))) =
      ∑' n : ℕ, TauCeti.qPochhammer (-z * q / c) q n * c ^ n * q ^ (n + 1) /
        TauCeti.qPochhammer (z * q) q (n + 1) := by
  have h22 := theorem_2_2 (d := -1) hq hcq hc0 (by norm_num) hz
  have hL :
      (∑' n : ℕ, (-z) ^ (n + 1) * TauCeti.qPochhammer (c / -1) q (n + 1) * (-1 : ℂ) ^ (n + 1) *
          q ^ ((n + 1) * (n + 2) / 2) /
          (TauCeti.qPochhammer (z * q) q (n + 1) * TauCeti.qPochhammer (c * q) q (n + 1))) =
        (z * (1 + c)) *
          ∑' n : ℕ, z ^ n * TauCeti.qPochhammer (-c * q) q n * q ^ ((n + 1) * (n + 2) / 2) /
            (TauCeti.qPochhammer (z * q) q (n + 1) * TauCeti.qPochhammer (c * q) q (n + 1)) := by
    rw [← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
    rw [div_neg, div_one, TauCeti.qPochhammer_succ_left (-c) q n, sub_neg_eq_add,
      neg_eq_neg_one_mul z, mul_pow, pow_succ' z n]
    have hsq : (-1 : ℂ) ^ (n + 1) * (-1 : ℂ) ^ (n + 1) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    calc (-1 : ℂ) ^ (n + 1) * (z * z ^ n) * ((1 + c) * TauCeti.qPochhammer (-c * q) q n) *
            (-1 : ℂ) ^ (n + 1) * q ^ ((n + 1) * (n + 2) / 2) /
            (TauCeti.qPochhammer (z * q) q (n + 1) * TauCeti.qPochhammer (c * q) q (n + 1))
        = ((-1 : ℂ) ^ (n + 1) * (-1 : ℂ) ^ (n + 1)) * (z * (1 + c)) *
            (z ^ n * TauCeti.qPochhammer (-c * q) q n * q ^ ((n + 1) * (n + 2) / 2) /
              (TauCeti.qPochhammer (z * q) q (n + 1) *
                TauCeti.qPochhammer (c * q) q (n + 1))) := by ring
      _ = _ := by rw [hsq, one_mul]
  have hR :
      (z * (c - -1) / c) *
          (∑' n : ℕ, TauCeti.qPochhammer (z * -1 * q / c) q n * (c * q) ^ (n + 1) /
            TauCeti.qPochhammer (z * q) q (n + 1)) =
        (z * (1 + c)) *
          ∑' n : ℕ, TauCeti.qPochhammer (-z * q / c) q n * c ^ n * q ^ (n + 1) /
            TauCeti.qPochhammer (z * q) q (n + 1) := by
    rw [← tsum_mul_left, ← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
    rw [show z * -1 * q / c = -z * q / c by ring, mul_pow, pow_succ' c n]
    field_simp [hc0]; ring
  rw [hL, hR] at h22
  exact mul_left_cancel₀ (mul_ne_zero hz0 fun h ↦ hc1 (eq_neg_of_add_eq_zero_right h)) h22

/-- **Equation `(6.1)`**: The `d = -1` specialization of `theorem_2_2`. -/
theorem agl_bivariate_d_neg_one {c q z : ℂ} (hq : ‖q‖ < 1) (hcq : ‖c * q‖ < 1) (hc0 : c ≠ 0)
    (hz : ∀ k : ℕ, 1 ≤ k → 1 - z * q ^ k ≠ 0) :
    (∑' n : ℕ, z ^ n * TauCeti.qPochhammer (-c * q) q n * q ^ ((n + 1) * (n + 2) / 2) /
        (TauCeti.qPochhammer (z * q) q (n + 1) * TauCeti.qPochhammer (c * q) q (n + 1))) =
      ∑' n : ℕ, TauCeti.qPochhammer (-z * q / c) q n * c ^ n * q ^ (n + 1) /
        TauCeti.qPochhammer (z * q) q (n + 1) := by
  by_cases hz0 : z = 0
  · subst hz0
    simp only [zero_mul, neg_zero, zero_div, TauCeti.qPochhammer_zero_left, one_mul, div_one]
    rw [tsum_eq_single 0 fun n hn ↦ by simp [zero_pow hn]]
    simp only [pow_zero, one_mul, mul_one, zero_add, Nat.reduceDiv, pow_one,
      TauCeti.qPochhammer_zero, TauCeti.qPochhammer_succ]
    rw [show (fun n : ℕ ↦ c ^ n * q ^ (n + 1)) = fun n ↦ q * (c * q) ^ n by
      ext n; rw [mul_pow, pow_succ']; ring,
      tsum_mul_left, tsum_geometric_of_norm_lt_one hcq, div_eq_mul_inv]
  by_cases hc1 : c = -1
  swap
  · exact agl_bivariate_d_neg_one_ne hq hcq hc0 hc1 hz0 hz
  subst hc1
  set δ : ℝ := min (1 / 2) ((1 - ‖q‖) / (2 * (‖q‖ + 1)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos (sub_pos.mpr hq) (by positivity))
  have hδq : δ * ‖q‖ ≤ (1 - ‖q‖) / 2 := by
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg q)).trans ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [norm_nonneg q]
  set ρ : ℝ := (1 + ‖q‖) / 2
  have hρ0 : 0 ≤ ρ := by dsimp only [ρ]; positivity
  have hρ1 : ρ < 1 := by dsimp only [ρ]; linarith
  let u : ℕ → ℂ := fun k ↦ -1 + posDivSeq δ k
  have hu_lo : ∀ k : ℕ, 1 / 2 ≤ ‖u k‖ := fun k ↦ by
    have hpd := (norm_posDivSeq_le hδ_pos k).trans (min_le_left _ _)
    have hlo : 1 - ‖posDivSeq δ k‖ ≤ ‖u k‖ := by
      simpa [u, sub_neg_eq_add, add_comm] using norm_sub_norm_le (-1 : ℂ) (-posDivSeq δ k)
    linarith
  have hu_ne : ∀ k : ℕ, u k ≠ 0 := fun k h ↦ by
    have := hu_lo k; rw [h, norm_zero] at this; linarith
  have hu_ne1 : ∀ k : ℕ, u k ≠ -1 := fun k h ↦
    posDivSeq_ne_zero hδ_pos k (by simpa [u] using sub_eq_zero.mpr h)
  have huq_le : ∀ k : ℕ, ‖u k * q‖ ≤ ρ := fun k ↦ by
    have hhi : ‖u k‖ ≤ 1 + δ := (norm_add_le (-1 : ℂ) (posDivSeq δ k)).trans
      (by rw [norm_neg, norm_one]; linarith [norm_posDivSeq_le hδ_pos k])
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right hhi (norm_nonneg q)).trans (by dsimp only [ρ]; linarith)
  have hu_tend : Filter.Tendsto u Filter.atTop (nhds (-1)) := by
    rw [← add_zero (-1 : ℂ)]; exact tendsto_const_nhds.add (tendsto_posDivSeq δ)
  have hzq_ne : ∀ j : ℕ, (z * q) * q ^ j ≠ 1 := fun j h1 ↦ by
    rw [mul_assoc, ← pow_succ'] at h1; exact hz (j + 1) (by omega) (by rw [h1, sub_self])
  have hqC : ‖(‖q‖ : ℂ)‖ < 1 := by simpa using hq
  have hρC : ‖(ρ : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_of_nonneg hρ0] using hρ1
  obtain ⟨Lzq, hLzq_pos, hLzq⟩ := exists_pos_le_norm_qPochhammer hq hzq_ne
  obtain ⟨Lρ, hLρ_pos, hLρ⟩ :=
    exists_pos_le_norm_qPochhammer hqC (mul_pow_ne_one_of_norm_lt_one hqC hρC)
  have hLρ_unif : ∀ k t : ℕ, Lρ ≤ ‖TauCeti.qPochhammer (u k * q) q t‖ := fun k t ↦ by
    refine (hLρ t).trans ?_
    rw [TauCeti.qPochhammer_def, TauCeti.qPochhammer_def, norm_prod, norm_prod]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_
    have hsub : 0 ≤ 1 - ρ * ‖q‖ ^ j := by nlinarith [pow_le_one₀ (norm_nonneg q) hq.le (n := j)]
    rw [show (1 : ℂ) - (ρ : ℂ) * (‖q‖ : ℂ) ^ j = ((1 - ρ * ‖q‖ ^ j : ℝ) : ℂ) by
        push_cast; rfl, Complex.norm_real, Real.norm_of_nonneg hsub]
    have hmul : ‖u k * q * q ^ j‖ ≤ ρ * ‖q‖ ^ j := by
      rw [norm_mul, norm_pow]; exact mul_le_mul_of_nonneg_right (huq_le k) (by positivity)
    linarith [show 1 - ‖u k * q * q ^ j‖ ≤ ‖(1 : ℂ) - u k * q * q ^ j‖ by
      simpa using norm_sub_norm_le (1 : ℂ) (u k * q * q ^ j)]
  set EL := Real.exp (1 / (1 - ‖q‖))
  have hL_tend :
      Filter.Tendsto
        (fun k : ℕ ↦ ∑' n : ℕ, z ^ n * TauCeti.qPochhammer (-u k * q) q n *
            q ^ ((n + 1) * (n + 2) / 2) /
            (TauCeti.qPochhammer (z * q) q (n + 1) * TauCeti.qPochhammer (u k * q) q (n + 1)))
        Filter.atTop
        (nhds (∑' n : ℕ, z ^ n * TauCeti.qPochhammer (-(-1) * q) q n *
            q ^ ((n + 1) * (n + 2) / 2) /
            (TauCeti.qPochhammer (z * q) q (n + 1) *
              TauCeti.qPochhammer ((-1 : ℂ) * q) q (n + 1)))) := by
    refine tendsto_tsum_of_dominated_convergence
      (bound := fun n : ℕ ↦
        (EL / (Lzq * Lρ)) * (‖z‖ + 1) ^ (n + 1) * ‖q‖ ^ ((n + 1) * (n + 2) / 2))
      (((summable_pow_mul_tri (norm_nonneg q) hq (‖z‖ + 1) (by positivity)).mul_left
        (EL / (Lzq * Lρ))).congr fun n ↦ by ring)
      (fun n ↦ ?_) (Filter.Eventually.of_forall fun k n ↦ ?_)
    · have hnum : Filter.Tendsto (fun x : ℂ ↦ z ^ n * TauCeti.qPochhammer (-x * q) q n *
          q ^ ((n + 1) * (n + 2) / 2)) (nhds (-1)) (nhds _) :=
        (((continuous_const (y := z ^ n)).mul ((continuous_qPochhammer q n).comp
          (continuous_id.neg.mul (continuous_const (y := q))))).mul
          (continuous_const (y := q ^ ((n + 1) * (n + 2) / 2)))).tendsto (-1)
      have hden : Filter.Tendsto (fun x : ℂ ↦ TauCeti.qPochhammer (z * q) q (n + 1) *
          TauCeti.qPochhammer (x * q) q (n + 1)) (nhds (-1)) (nhds _) :=
        ((continuous_const (y := TauCeti.qPochhammer (z * q) q (n + 1))).mul
          ((continuous_qPochhammer q (n + 1)).comp
            (continuous_id.mul (continuous_const (y := q))))).tendsto (-1)
      exact (hnum.comp hu_tend).div (hden.comp hu_tend) (mul_ne_zero
        (TauCeti.qPochhammer_ne_zero_iff.mpr fun j _ ↦ hzq_ne j)
        (qPochhammer_ne_zero_of_norm_lt_one hq (by simpa using hq) _))
    · have hnum_le : ‖TauCeti.qPochhammer (-u k * q) q n‖ ≤ EL :=
        norm_qPochhammer_le_exp_of_le hq
          (by rw [neg_mul, norm_neg]; exact (huq_le k).trans hρ1.le) n
      have hzn_le : ‖z‖ ^ n ≤ (‖z‖ + 1) ^ (n + 1) :=
        (pow_le_pow_left₀ (norm_nonneg z) (by linarith) n).trans
          (pow_le_pow_right₀ (by linarith [norm_nonneg z]) (Nat.le_succ n))
      rw [norm_div, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
      exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right
          (mul_le_mul hzn_le hnum_le (norm_nonneg _) (by positivity)) (by positivity))
        (mul_pos hLzq_pos hLρ_pos) (mul_le_mul (hLzq _) (hLρ_unif k _) hLρ_pos.le
          (norm_nonneg _))).trans_eq (by ring)
  set ER := Real.exp (2 * ‖z * q‖ / (1 - ‖q‖))
  have hER_pos : 0 < ER := Real.exp_pos _
  have hR_tend :
      Filter.Tendsto
        (fun k : ℕ ↦ ∑' n : ℕ, TauCeti.qPochhammer (-z * q / u k) q n * (u k) ^ n * q ^ (n + 1) /
            TauCeti.qPochhammer (z * q) q (n + 1))
        Filter.atTop
        (nhds (∑' n : ℕ, TauCeti.qPochhammer (-z * q / (-1 : ℂ)) q n * (-1 : ℂ) ^ n *
            q ^ (n + 1) / TauCeti.qPochhammer (z * q) q (n + 1))) := by
    refine tendsto_tsum_of_dominated_convergence
      (bound := fun n : ℕ ↦ (ER * ‖q‖ / Lzq) * ρ ^ n)
      ((summable_geometric_of_lt_one hρ0 hρ1).mul_left _)
      (fun n ↦ ?_) (Filter.Eventually.of_forall fun k n ↦ ?_)
    · have hqp : Filter.Tendsto (fun k : ℕ ↦ TauCeti.qPochhammer (-z * q / u k) q n)
          Filter.atTop (nhds (TauCeti.qPochhammer (-z * q / (-1 : ℂ)) q n)) :=
        ((continuous_qPochhammer q n).tendsto (-z * q / (-1 : ℂ))).comp
          (tendsto_const_nhds.div hu_tend (by norm_num))
      exact ((hqp.mul (hu_tend.pow n)).mul tendsto_const_nhds).div_const _
    · have harg : ‖-z * q / u k‖ ≤ 2 * ‖z * q‖ := by
        rw [norm_div, neg_mul, norm_neg, div_le_iff₀ (by linarith [hu_lo k])]
        exact (by ring : ‖z * q‖ = 2 * ‖z * q‖ * (1 / 2)).trans_le
          (mul_le_mul_of_nonneg_left (hu_lo k) (by positivity))
      have hqp_le := norm_qPochhammer_le_exp_of_le hq harg n
      have hpow_le : ‖(u k) ^ n * q ^ (n + 1)‖ ≤ ρ ^ n * ‖q‖ := by
        rw [pow_succ q n, ← mul_assoc, ← mul_pow, norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (huq_le k) n)
          (norm_nonneg q)
      rw [mul_assoc (TauCeti.qPochhammer (-z * q / u k) q n), norm_div, norm_mul]
      exact (div_le_div₀ (by positivity) (mul_le_mul hqp_le hpow_le (norm_nonneg _) hER_pos.le)
        hLzq_pos (hLzq _)).trans_eq (by ring)
  exact tendsto_nhds_unique (hL_tend.congr fun k ↦ agl_bivariate_d_neg_one_ne hq
    ((huq_le k).trans_lt hρ1) (hu_ne k) (hu_ne1 k) hz0 hz) hR_tend

private lemma one_add_pow_ne_zero {q : ℂ} (hq : ‖q‖ < 1) {k : ℕ} (hk : 1 ≤ k) :
    1 - (-1 : ℂ) * q ^ k ≠ 0 := by
  rcases Nat.exists_eq_add_of_le' hk with ⟨j, rfl⟩
  rw [neg_one_mul, pow_succ', ← neg_mul]
  exact one_sub_mul_pow_ne_zero hq (by simpa using hq) j

/-- **Equation `(6.2)`**: Specialization `c = z = -1` of `(6.1)`. -/
theorem divisor_two_mod_four_qseries {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (-1 : ℂ) ^ n * TauCeti.qPochhammer q q n * q ^ ((n + 1) * (n + 2) / 2) /
        (TauCeti.qPochhammer (-q) q (n + 1)) ^ 2) =
      ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (n + 1) / (1 + q ^ (n + 1)) := by
  have h61 := agl_bivariate_d_neg_one (c := -1) (q := q) (z := -1) hq
    (by simpa using hq) (by norm_num) (fun _ hk ↦ one_add_pow_ne_zero hq hk)
  have hL :
      (∑' n : ℕ, (-1 : ℂ) ^ n * TauCeti.qPochhammer (-(-1) * q) q n *
          q ^ ((n + 1) * (n + 2) / 2) /
          (TauCeti.qPochhammer ((-1 : ℂ) * q) q (n + 1) *
            TauCeti.qPochhammer ((-1 : ℂ) * q) q (n + 1))) =
        ∑' n : ℕ, (-1 : ℂ) ^ n * TauCeti.qPochhammer q q n * q ^ ((n + 1) * (n + 2) / 2) /
          (TauCeti.qPochhammer (-q) q (n + 1)) ^ 2 :=
    tsum_congr fun n ↦ by simp only [neg_neg, one_mul, neg_one_mul, sq]
  have hR :
      (∑' n : ℕ, TauCeti.qPochhammer (-(-1) * q / (-1 : ℂ)) q n * (-1 : ℂ) ^ n * q ^ (n + 1) /
          TauCeti.qPochhammer ((-1 : ℂ) * q) q (n + 1)) =
        ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (n + 1) / (1 + q ^ (n + 1)) := by
    refine tsum_congr fun n ↦ ?_
    have hqn := qPochhammer_ne_zero_of_norm_lt_one hq (by simpa using hq : ‖-q‖ < 1) n
    rw [show -(-1 : ℂ) * q / (-1 : ℂ) = -q by ring, neg_one_mul,
      TauCeti.qPochhammer_succ (-q) q n, neg_mul, sub_neg_eq_add, ← pow_succ']
    field_simp [hqn]
  rw [← hL, ← hR]; exact h61

/-! ### Glaisher's Divisor Parity Identity -/

/-- **Glaisher's divisor-parity identity**:
`∑_{d ∣ n} (-1)^{d + n/d} = d(n) - 4 d_{2,4}(n)` for `0 < n`. -/
theorem glaisher_divisor_parity {n : ℕ} (hn : 0 < n) :
    (∑ d ∈ n.divisors, (-1 : ℤ) ^ (d + n / d)) =
      (n.divisors.card : ℤ) - 4 * (divisorTwoModFour n : ℤ) := by
  set e := n.factorization 2
  set M := n / 2 ^ e
  have hM_not_dvd : ¬ 2 ∣ M := Nat.not_dvd_ordCompl Nat.prime_two hn.ne'
  have hM_ne : M ≠ 0 := fun h0 ↦ hM_not_dvd (h0 ▸ dvd_zero 2)
  have hM_odd : Odd M := Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp hM_not_dvd)
  have hdecomp : 2 ^ e * M = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  set S : Finset (ℕ × ℕ) := Finset.range (e + 1) ×ˢ M.divisors
  have hbij_mem : ∀ x ∈ S, 2 ^ x.1 * x.2 ∈ n.divisors := by
    rintro ⟨a, u⟩ hx; rw [Finset.mem_product, Finset.mem_range, Nat.mem_divisors] at hx
    exact Nat.mem_divisors.mpr
      ⟨hdecomp ▸ mul_dvd_mul (Nat.pow_dvd_pow 2 (Nat.lt_succ_iff.mp hx.1)) hx.2.1, hn.ne'⟩
  have hbij_inj : ∀ x₁ ∈ S, ∀ x₂ ∈ S, 2 ^ x₁.1 * x₁.2 = 2 ^ x₂.1 * x₂.2 → x₁ = x₂ := by
    rintro ⟨a₁, u₁⟩ hx₁ ⟨a₂, u₂⟩ hx₂ heq
    rw [Finset.mem_product, Finset.mem_range, Nat.mem_divisors] at hx₁ hx₂
    have ha : a₁ = a₂ := by
      wlog hle : a₁ ≤ a₂ generalizing a₁ a₂ u₁ u₂
      · exact (this a₂ u₂ hx₂ a₁ u₁ hx₁ heq.symm (le_of_not_ge hle)).symm
      rcases eq_or_lt_of_le hle with rfl | hlt
      · rfl
      · exfalso
        have heq' : 2 ^ a₁ * u₁ = 2 ^ a₁ * (2 ^ (a₂ - a₁) * u₂) := by
          rw [← mul_assoc, ← pow_add, show a₁ + (a₂ - a₁) = a₂ by omega, heq]
        have hu1 := Nat.mul_left_cancel (pow_pos (by decide : 0 < 2) a₁) heq'
        have hdvd : 2 ∣ u₁ := hu1 ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) u₂
        exact hM_not_dvd (hdvd.trans hx₁.2.1)
    subst ha; exact Prod.ext rfl (Nat.mul_left_cancel (pow_pos (by decide : 0 < 2) a₁) heq)
  have hbij_surj : ∀ d ∈ n.divisors, ∃ x, ∃ (_ : x ∈ S), 2 ^ x.1 * x.2 = d := fun d hd ↦ by
    obtain ⟨x, y, hx, hy, rfl⟩ := Nat.dvd_mul.mp (hdecomp.symm ▸ (Nat.mem_divisors.mp hd).1)
    obtain ⟨a, ha, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hx
    exact ⟨(a, y), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ha), Nat.mem_divisors.mpr ⟨hy, hM_ne⟩⟩, rfl⟩
  have hcard_eq : n.divisors.card = (e + 1) * M.divisors.card := by
    rw [← Finset.card_range (e + 1), ← Finset.card_product]
    exact (Finset.card_bij (fun (x : ℕ × ℕ) _ ↦ 2 ^ x.1 * x.2)
      hbij_mem hbij_inj hbij_surj).symm
  have hd24_eq : divisorTwoModFour n = if e = 0 then 0 else M.divisors.card := by
    rw [divisorTwoModFour_def]; split_ifs with he0
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro d hd hmod
      have hnM : n = M := by simpa [he0] using hdecomp.symm
      obtain ⟨k, hk⟩ := hM_odd.of_dvd_nat (hnM ▸ (Nat.mem_divisors.mp hd).1)
      omega
    · refine (Finset.card_bij (fun u _ ↦ 2 * u) ?_ (fun _ _ _ _ h ↦ by omega) ?_).symm
      · intro u hu; rw [Finset.mem_filter]
        have hu_mem : (1, u) ∈ S := Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), hu⟩
        obtain ⟨k, hk⟩ := hM_odd.of_dvd_nat (Nat.mem_divisors.mp hu).1
        exact ⟨by simpa using hbij_mem (1, u) hu_mem, by omega⟩
      · intro d hd; rw [Finset.mem_filter] at hd
        obtain ⟨⟨a, u⟩, hS, rfl⟩ := hbij_surj d hd.1
        rw [Finset.mem_product, Nat.mem_divisors] at hS
        obtain ⟨k, hk⟩ := hM_odd.of_dvd_nat hS.2.1
        rcases a with _ | _ | a
        · dsimp only at hk; simp only [pow_zero, one_mul] at hd; rw [hk] at hd; omega
        · exact ⟨u, Nat.mem_divisors.mpr hS.2, by ring⟩
        · have hm : (2 ^ (a + 2) * u) % 4 = 0 := Nat.dvd_iff_mod_eq_zero.mp
            (dvd_mul_of_dvd_left (by rw [pow_add]; exact dvd_mul_left _ _) u)
          rw [show a + 1 + 1 = a + 2 by omega] at hd; dsimp only at hd; omega
  have hsum_eq :
      (∑ d ∈ n.divisors, (-1 : ℤ) ^ (d + n / d)) =
        ∑ a ∈ Finset.range (e + 1), ∑ u ∈ M.divisors,
          (-1 : ℤ) ^ (2 ^ a * u + 2 ^ (e - a) * (M / u)) := by
    rw [← Finset.sum_bij (fun (x : ℕ × ℕ) _ ↦ 2 ^ x.1 * x.2) hbij_mem hbij_inj hbij_surj
      (g := fun d ↦ (-1 : ℤ) ^ (d + n / d))
      (f := fun x : ℕ × ℕ ↦ (-1 : ℤ) ^ (2 ^ x.1 * x.2 + n / (2 ^ x.1 * x.2))) fun _ _ ↦ rfl,
      Finset.sum_product]
    refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun u hu ↦ ?_
    have hae : a ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hmul : (2 ^ a * u) * (2 ^ (e - a) * (M / u)) = n := by
      rw [mul_mul_mul_comm, ← pow_add, show a + (e - a) = e by omega,
        Nat.mul_div_cancel' (Nat.mem_divisors.mp hu).1, hdecomp]
    rw [Nat.div_eq_of_eq_mul_right
      (mul_pos (pow_pos (by decide) _) (Nat.pos_of_mem_divisors hu)) hmul.symm]
  have hpow_even : ∀ k : ℕ, k ≠ 0 → Even (2 ^ k) := fun k hk ↦
    even_iff_two_dvd.mpr (dvd_pow_self 2 hk)
  have hu_odd : ∀ u ∈ M.divisors, Odd u := fun u hu ↦ hM_odd.of_dvd_nat (Nat.mem_divisors.mp hu).1
  have hMu_odd : ∀ u ∈ M.divisors, Odd (M / u) := fun u hu ↦
    hM_odd.of_dvd_nat (Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hu).1)
  rw [hsum_eq, hcard_eq, hd24_eq]
  rcases e with _ | _ | e
  · simp only [Nat.sub_zero, pow_zero, one_mul, Finset.range_one, Finset.sum_singleton, zero_add,
      ↓reduceIte, Nat.cast_zero, mul_zero, sub_zero]
    rw [Finset.sum_congr rfl fun u hu ↦ ((hu_odd u hu).add_odd (hMu_odd u hu)).neg_one_pow]; simp
  · rw [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
      ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero 0)]
    simp only [Nat.sub_zero, Nat.sub_self, zero_add, pow_zero, pow_one, one_mul]
    rw [Finset.sum_congr rfl fun u hu ↦ ((hu_odd u hu).add_even (even_two_mul _)).neg_one_pow,
      Finset.sum_congr rfl fun u hu ↦ ((even_two_mul _).add_odd (hMu_odd u hu)).neg_one_pow]
    simp; ring
  · rw [Finset.sum_range_succ, Finset.sum_range_succ',
      ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero _)]
    have ha0 : (∑ u ∈ M.divisors, (-1 : ℤ) ^ (2 ^ 0 * u + 2 ^ (e + 2 - 0) * (M / u))) =
        -(M.divisors.card : ℤ) := by
      rw [Finset.sum_congr rfl fun u hu ↦ by
        simpa using ((hu_odd u hu).add_even
          ((hpow_even (e + 2) (by omega)).mul_right _)).neg_one_pow]; simp
    have hae : (∑ u ∈ M.divisors, (-1 : ℤ) ^ (2 ^ (e + 2) * u + 2 ^ (e + 2 - (e + 2)) * (M / u))) =
        -(M.divisors.card : ℤ) := by
      rw [Finset.sum_congr rfl fun u hu ↦ by
        simp only [Nat.sub_self, pow_zero, one_mul]
        exact (((hpow_even (e + 2) (by omega)).mul_right _).add_odd (hMu_odd u hu)).neg_one_pow]
      simp
    have hmid :
        (∑ x ∈ Finset.range (e + 1), ∑ u ∈ M.divisors,
          (-1 : ℤ) ^ (2 ^ (x + 1) * u + 2 ^ (e + 2 - (x + 1)) * (M / u))) =
          (e + 1 : ℤ) * (M.divisors.card : ℤ) := by
      rw [Finset.sum_congr rfl fun x hx ↦ show
          (∑ u ∈ M.divisors, (-1 : ℤ) ^ (2 ^ (x + 1) * u + 2 ^ (e + 2 - (x + 1)) * (M / u))) =
            (M.divisors.card : ℤ) from by
          have hx' := Finset.mem_range.mp hx
          rw [Finset.sum_congr rfl fun u _ ↦ (((hpow_even (x + 1) (by omega)).mul_right _).add
            ((hpow_even (e + 2 - (x + 1)) (by omega)).mul_right _)).neg_one_pow]; simp,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl
    rw [ha0, hae, hmid]; push_cast; ring

/-! ### Theorem 2.6: Compact Partitions and `omegaWeight` -/

private def omegaTerm (s q : ℂ) (L : ℕ) (i : Fin (L + 1)) (k : ℕ) : ℂ :=
  if i = Fin.last L then s ^ k * ((k : ℂ) + 1) * q ^ ((L + 1) * (k + 1))
  else s ^ k * (2 * (k : ℂ) + 1) * q ^ ((i.1 + 1) * (k + 1))

/-- Product kernel indexed by multiplicity tuples `(L, k)` for the `omegaWeight` compact-partition
generating function. -/
def omegaG (s q : ℂ) (t : Σ L : ℕ, (Fin (L + 1) → ℕ)) : ℂ :=
  s ^ t.1 * ∏ i : Fin (t.1 + 1), omegaTerm s q t.1 i (t.2 i)

private lemma omegaTerm_summable_norm {s q : ℂ} (hs : ‖s‖ ≤ 1) (hq : ‖q‖ < 1)
    (L : ℕ) (i : Fin (L + 1)) : Summable fun k : ℕ ↦ ‖omegaTerm s q L i k‖ := by
  have hqi : ‖q‖ ^ (i.1 + 1) < 1 := pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero _)
  have hqi_norm : ‖‖q‖ ^ (i.1 + 1)‖ < 1 := by rwa [Real.norm_of_nonneg (by positivity)]
  have hS : Summable fun k : ℕ ↦ 2 * (((k : ℝ) + 1) * (‖q‖ ^ (i.1 + 1)) ^ k) * ‖q‖ ^ (i.1 + 1) :=
    (((summable_succ_mul_pow_norm hqi_norm).of_norm).mul_left 2).mul_right _
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hS
  have hsk : ‖s‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg s) hs
  have hqn : ‖q ^ ((i.1 + 1) * (k + 1))‖ = (‖q‖ ^ (i.1 + 1)) ^ k * ‖q‖ ^ (i.1 + 1) := by
    rw [norm_pow, mul_add, mul_one, pow_add, pow_mul]
  dsimp only [omegaTerm]; split_ifs with hi
  · subst hi; simp only [Fin.val_last] at hqn ⊢
    rw [norm_mul, norm_mul, norm_pow, hqn,
      show (k : ℂ) + 1 = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h1 : ‖s‖ ^ k * ((k : ℝ) + 1) * ((‖q‖ ^ (L + 1)) ^ k * ‖q‖ ^ (L + 1)) ≤
        1 * ((k : ℝ) + 1) * ((‖q‖ ^ (L + 1)) ^ k * ‖q‖ ^ (L + 1)) := by gcongr
    linarith [show 0 ≤ ((k : ℝ) + 1) * (‖q‖ ^ (L + 1)) ^ k * ‖q‖ ^ (L + 1) by positivity]
  · rw [norm_mul, norm_mul, norm_pow, hqn,
      show 2 * (k : ℂ) + 1 = (((2 * (k : ℝ) + 1 : ℝ)) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h1 : ‖s‖ ^ k * (2 * (k : ℝ) + 1) * ((‖q‖ ^ (i.1 + 1)) ^ k * ‖q‖ ^ (i.1 + 1)) ≤
        1 * (2 * ((k : ℝ) + 1)) * ((‖q‖ ^ (i.1 + 1)) ^ k * ‖q‖ ^ (i.1 + 1)) := by
      gcongr; linarith
    exact h1.trans_eq (by ring)

private lemma omegaTerm_tsum {s q : ℂ} (hs : ‖s‖ ≤ 1) (hq : ‖q‖ < 1)
    (L : ℕ) (i : Fin (L + 1)) :
    (∑' k : ℕ, omegaTerm s q L i k) =
      if i = Fin.last L then q ^ (L + 1) / (1 - s * q ^ (L + 1)) ^ 2
      else q ^ (i.1 + 1) * (1 + s * q ^ (i.1 + 1)) / (1 - s * q ^ (i.1 + 1)) ^ 2 := by
  have hsq : ‖s * q ^ (i.1 + 1)‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg q) _) hs).trans_lt
      (pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero _))
  dsimp only [omegaTerm]; split_ifs with hi
  · subst hi; simp only [Fin.val_last] at hsq
    have h1 : (fun k : ℕ ↦ s ^ k * ((k : ℂ) + 1) * q ^ ((L + 1) * (k + 1))) =
        fun k : ℕ ↦ q ^ (L + 1) * (((k : ℂ) + 1) * (s * q ^ (L + 1)) ^ k) := by
      ext k; rw [mul_pow, pow_mul, pow_succ']; ring
    rw [h1, tsum_mul_left, tsum_succ_mul_pow hsq, inv_pow, div_eq_mul_inv]
  · have h1 : (fun k : ℕ ↦ s ^ k * (2 * (k : ℂ) + 1) * q ^ ((i.1 + 1) * (k + 1))) =
        fun k : ℕ ↦ q ^ (i.1 + 1) * ((2 * (k : ℂ) + 1) * (s * q ^ (i.1 + 1)) ^ k) := by
      ext k; rw [mul_pow, pow_mul, pow_succ']; ring
    rw [h1, tsum_mul_left, tsum_two_mul_add_one_mul_pow hsq, mul_div_assoc']

private lemma omegaTerm_norm_tsum_le {s q : ℂ} (hs : ‖s‖ ≤ 1) (hq : ‖q‖ ≤ 1 / 3)
    (L : ℕ) (i : Fin (L + 1)) :
    (∑' k : ℕ, ‖omegaTerm s q L i k‖) ≤
      if i = Fin.last L then (9 / 4 : ℝ) * ‖q‖ ^ (L + 1) else 1 := by
  have hq1 : ‖q‖ < 1 := hq.trans_lt (by norm_num)
  set x : ℝ := ‖q‖ ^ (i.1 + 1)
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 / 3 := by
    change ‖q‖ ^ (i.1 + 1) ≤ 1 / 3; rw [pow_succ]
    exact (mul_le_of_le_one_left (norm_nonneg q) (pow_le_one₀ (norm_nonneg q) hq1.le)).trans hq
  have hx_lt : ‖x‖ < 1 := by rw [Real.norm_of_nonneg hx0]; exact hx1.trans_lt (by norm_num)
  have hsk : ∀ k : ℕ, ‖s‖ ^ k ≤ 1 := fun k ↦ pow_le_one₀ (norm_nonneg s) hs
  have hsum_bd := omegaTerm_summable_norm hs hq1 L i
  have hqn : ∀ k : ℕ, ‖q ^ ((i.1 + 1) * (k + 1))‖ = x ^ k * x := fun k ↦ by
    change ‖q ^ ((i.1 + 1) * (k + 1))‖ = (‖q‖ ^ (i.1 + 1)) ^ k * ‖q‖ ^ (i.1 + 1)
    rw [norm_pow, mul_add, mul_one, pow_add, pow_mul]
  split_ifs with hi
  · subst hi; simp only [Fin.val_last] at x hx0 hx1 hx_lt hqn
    have hR : Summable fun k : ℕ ↦ x * (((k : ℝ) + 1) * x ^ k) :=
      ((summable_succ_mul_pow_norm hx_lt).of_norm).mul_left x
    have hle : ∀ k : ℕ, ‖omegaTerm s q L (Fin.last L) k‖ ≤ x * (((k : ℝ) + 1) * x ^ k) :=
      fun k ↦ by
      simp only [omegaTerm, ↓reduceIte, norm_mul, norm_pow, hqn,
        show (k : ℂ) + 1 = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ (k : ℝ) + 1)]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hsk k) (by positivity))
        (by positivity)).trans_eq (by ring)
    refine (hsum_bd.tsum_le_tsum hle hR).trans ?_
    rw [tsum_mul_left, tsum_succ_mul_pow hx_lt]
    have hinv : (1 - x)⁻¹ ^ 2 ≤ (9 / 4 : ℝ) := by
      have hle' : (1 - x)⁻¹ ≤ (3 / 2 : ℝ) := by
        simpa [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 2 / 3) (by linarith)
      nlinarith [inv_nonneg.mpr (by linarith : 0 ≤ 1 - x)]
    exact (mul_le_mul_of_nonneg_left hinv hx0).trans_eq (by dsimp [x]; ring)
  · have hR : Summable fun k : ℕ ↦ x * ((2 * (k : ℝ) + 1) * x ^ k) :=
      ((((summable_succ_mul_pow_norm hx_lt).of_norm.mul_left 2).sub
        (summable_geometric_of_norm_lt_one hx_lt)).congr fun k ↦ by ring).mul_left x
    have hle : ∀ k : ℕ, ‖omegaTerm s q L i k‖ ≤ x * ((2 * (k : ℝ) + 1) * x ^ k) := fun k ↦ by
      simp only [omegaTerm, hi, ↓reduceIte, norm_mul, norm_pow, hqn,
        show 2 * (k : ℂ) + 1 = (((2 * (k : ℝ) + 1 : ℝ)) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * (k : ℝ) + 1)]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hsk k) (by positivity))
        (by positivity)).trans_eq (by ring)
    refine (hsum_bd.tsum_le_tsum hle hR).trans ?_
    rw [tsum_mul_left, tsum_two_mul_add_one_mul_pow hx_lt, mul_div_assoc']
    exact div_le_one_of_le₀ (by nlinarith) (sq_nonneg _)

/-- Summability of `omegaG s q` on multiplicity tuples for `‖s‖ ≤ 1` and `‖q‖ ≤ 1 / 3`. -/
lemma omegaG_summable {s q : ℂ} (hs : ‖s‖ ≤ 1) (hq : ‖q‖ ≤ 1 / 3) :
    Summable (omegaG s q) := by
  have hq1 : ‖q‖ < 1 := hq.trans_lt (by norm_num)
  refine summable_sigma_prod (fun L ↦ s ^ L) (omegaTerm s q) ((9 / 4 : ℝ) * ‖q‖) ‖q‖
    (norm_nonneg q) hq1 (fun L ↦ by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg s) hs)
    (omegaTerm_summable_norm hs hq1) fun L ↦ ?_
  refine (Finset.prod_le_prod₀ (fun _ _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
    fun i _ ↦ omegaTerm_norm_tsum_le hs hq L i).trans_eq ?_
  rw [Fin.prod_univ_castSucc]; simp only [Fin.castSucc_ne_last, ↓reduceIte, Finset.prod_const_one,
    one_mul, pow_succ']; ring

/-- Level-`L` generating function evaluation for `omegaG s q`. -/
lemma omega_L_eq {s q : ℂ} (hs : ‖s‖ ≤ 1) (hq : ‖q‖ < 1) (L : ℕ) :
    s ^ L * TauCeti.qPochhammer (-s * q) q L * q ^ ((L + 1) * (L + 2) / 2) /
        (TauCeti.qPochhammer (s * q) q (L + 1)) ^ 2 =
      ∑' k : Fin (L + 1) → ℕ, omegaG s q ⟨L, k⟩ := by
  simp only [omegaG]
  rw [tsum_mul_left, ← TauCeti.prod_tsum_of_summable_norm (omegaTerm_summable_norm hs hq L),
    Finset.prod_congr rfl fun i _ ↦ omegaTerm_tsum hs hq L i, Fin.prod_univ_castSucc]
  simp only [Fin.castSucc_ne_last, ↓reduceIte, Fin.val_castSucc]
  have hq_prod :
      (∏ i : Fin L, q ^ (i.1 + 1) * (1 + s * q ^ (i.1 + 1)) / (1 - s * q ^ (i.1 + 1)) ^ 2) *
          (q ^ (L + 1) / (1 - s * q ^ (L + 1)) ^ 2) =
        ((∏ i : Fin L, (1 + s * q ^ (i.1 + 1))) * ∏ i : Fin (L + 1), q ^ (i.1 + 1)) /
          (∏ i : Fin (L + 1), (1 - s * q ^ (i.1 + 1))) ^ 2 := by
    rw [Fin.prod_univ_castSucc (f := fun i : Fin (L + 1) ↦ q ^ (i.1 + 1)),
      Fin.prod_univ_castSucc (f := fun i : Fin (L + 1) ↦ 1 - s * q ^ (i.1 + 1))]
    simp only [Fin.val_castSucc, Fin.val_last, Finset.prod_div_distrib, Finset.prod_mul_distrib,
      Finset.prod_pow]
    rw [div_mul_div_comm, mul_pow]; ring
  rw [hq_prod, Finset.prod_pow_eq_pow_sum, sum_fin_succ_eq_tri L, TauCeti.qPochhammer_def,
    TauCeti.qPochhammer_def, Fin.prod_univ_eq_prod_range (fun k ↦ 1 + s * q ^ (k + 1)) L,
    Fin.prod_univ_eq_prod_range (fun k ↦ 1 - s * q ^ (k + 1)) (L + 1)]
  have h1 : (∏ x ∈ Finset.range L, (1 + s * q ^ (x + 1))) =
      ∏ x ∈ Finset.range L, (1 - (-s * q) * q ^ x) :=
    Finset.prod_congr rfl fun k _ ↦ by rw [pow_succ']; ring
  have h2 : (∏ x ∈ Finset.range (L + 1), (1 - s * q ^ (x + 1))) =
      ∏ x ∈ Finset.range (L + 1), (1 - s * q * q ^ x) :=
    Finset.prod_congr rfl fun k _ ↦ by rw [pow_succ']; ring
  rw [h1, h2]; ring

/-- Compact-partition evaluation of `omegaG s q` via `compactTupleEquiv.symm`. -/
lemma omegaG_compact_term (s q : ℂ) {m : ℕ} (p : (m + 1).Partition)
    (hp : p ∈ compactPartitions (m + 1)) :
    omegaG s q (compactTupleEquiv.symm ⟨m, ⟨p, hp⟩⟩) =
      (s ^ (p.parts.card - 1) * (omegaWeight p : ℂ)) * q ^ (m + 1) := by
  have hLp : 1 ≤ p.largestPart := Nat.Partition.largestPart_pos (Nat.succ_pos m) p
  set L := p.largestPart - 1
  have hL : p.largestPart = L + 1 := (Nat.sub_add_cancel hLp).symm
  have hmult_pos : ∀ i : Fin (L + 1), 1 ≤ partMult p (i.1 + 1) := fun i ↦
    partMult_pos_iff.mpr ((isCompactPartition_iff.mp (mem_compactPartitions.mp hp)).2
      (i.1 + 1) (by omega) (by omega))
  rw [compactTupleEquiv_symm_apply]
  dsimp only [omegaG]
  change s ^ L * ∏ i : Fin (L + 1), omegaTerm s q L i (partMult p (i.1 + 1) - 1) = _
  have hsplit : ∀ i : Fin (L + 1),
      omegaTerm s q L i (partMult p (i.1 + 1) - 1) =
        s ^ (partMult p (i.1 + 1) - 1) *
          (if i = Fin.last L then (partMult p p.largestPart : ℂ)
           else (2 * (partMult p (i.1 + 1) : ℤ) - 1 : ℂ)) *
          q ^ ((i.1 + 1) * partMult p (i.1 + 1)) := fun i ↦ by
    have hpos := hmult_pos i
    dsimp only [omegaTerm]; split_ifs with hi
    · subst hi; simp only [Fin.val_last] at hpos ⊢
      rw [Nat.sub_add_cancel hpos, hL, Nat.cast_sub hpos, Nat.cast_one]; ring
    · rw [Nat.sub_add_cancel hpos, Nat.cast_sub hpos, Nat.cast_one]; push_cast; ring
  rw [Finset.prod_congr rfl fun i _ ↦ hsplit i, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
    Fin.prod_univ_castSucc]
  simp only [Fin.castSucc_ne_last, ↓reduceIte, Fin.val_castSucc]
  have hIcc_sum : (∑ i : Fin (L + 1), (i.1 + 1) * partMult p (i.1 + 1)) = m + 1 :=
    sum_fin_mul_partMult p (by omega)
  have hIcc_card : L + (∑ i : Fin (L + 1), (partMult p (i.1 + 1) - 1)) = p.parts.card - 1 := by
    have h1 : (∑ i : Fin (L + 1), ((partMult p (i.1 + 1) - 1) + 1)) = p.parts.card := by
      rw [← sum_fin_partMult (L := L) p (by omega)]
      exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hmult_pos i)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] at h1
    omega
  have hIcc_prod :
      (∏ x : Fin L, (2 * (partMult p (x.1 + 1) : ℤ) - 1 : ℂ)) *
          (partMult p p.largestPart : ℂ) =
        (omegaWeight p : ℂ) := by
    rw [omegaWeight_apply, show p.largestPart - 1 = L by omega,
      mul_comm (partMult p p.largestPart : ℤ)]
    push_cast; congr 1
    rw [Fin.prod_univ_eq_prod_range (fun j ↦ (2 * (partMult p (j + 1) : ℂ) - 1)) L,
      ← Finset.Ico_succ_right_eq_Icc, Finset.prod_Ico_eq_prod_range]
    simp [add_comm]
  rw [hIcc_sum, hIcc_prod, ← mul_assoc (s ^ L), ← mul_assoc (s ^ L), ← pow_add, hIcc_card]

private lemma divisor_rhs_tsum {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (n + 1) / (1 + q ^ (n + 1))) =
      ∑' m : ℕ, (∑ d ∈ (m + 1).divisors, (-1 : ℂ) ^ (d + (m + 1) / d)) * q ^ (m + 1) := by
  have hs : Summable fun p : ℕ+ × ℕ+ ↦
      (-1 : ℂ) ^ ((p.1 : ℕ) + p.2) * q ^ ((p.1 : ℕ) * p.2) :=
    TauCeti.summable_mul_pow_mul (K := ℂ) (f := fun p : ℕ+ × ℕ+ ↦ (-1 : ℂ) ^ ((p.1 : ℕ) + p.2))
      hq (C := 1) fun p ↦ by simp [norm_pow]
  have h1 : (∑' p : ℕ+ × ℕ+, (-1 : ℂ) ^ ((p.1 : ℕ) + p.2) * q ^ ((p.1 : ℕ) * p.2)) =
      ∑' n : ℕ, (-1 : ℂ) ^ n * q ^ (n + 1) / (1 + q ^ (n + 1)) := by
    rw [hs.tsum_prod]; dsimp only
    rw [tsum_pnat_eq_tsum_succ
      (f := fun c : ℕ ↦ ∑' k : ℕ+, (-1 : ℂ) ^ (c + (k : ℕ)) * q ^ (c * (k : ℕ)))]
    refine tsum_congr fun n ↦ ?_
    rw [tsum_pnat_eq_tsum_succ
      (f := fun k : ℕ ↦ (-1 : ℂ) ^ (n + 1 + k) * q ^ ((n + 1) * k))]
    have hqn : ‖-q ^ (n + 1)‖ < 1 := by
      rw [norm_neg, norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero _)
    have hstep : (fun k : ℕ ↦ (-1 : ℂ) ^ (n + 1 + (k + 1)) * q ^ ((n + 1) * (k + 1))) =
        fun k : ℕ ↦ ((-1 : ℂ) ^ n * q ^ (n + 1)) * (-q ^ (n + 1)) ^ k := by
      ext k
      rw [neg_pow, pow_add, pow_mul, pow_succ' q n, pow_succ' (-1 : ℂ) n, pow_succ' (-1 : ℂ) k]
      ring
    rw [hstep, tsum_mul_left, tsum_geometric_of_norm_lt_one hqn, sub_neg_eq_add, div_eq_mul_inv]
  have hhas := hs.hasSum.sum_divisorsAntidiagonal
    (f := fun d k ↦ (-1 : ℂ) ^ (d + k) * q ^ (d * k))
  rw [h1] at hhas
  have hhas' := (hasSum_pnat_iff_hasSum_succ (f := fun k : ℕ ↦
    ∑ x ∈ k.divisorsAntidiagonal, (-1 : ℂ) ^ (x.1 + x.2) * q ^ (x.1 * x.2))).mp hhas
  rw [← hhas'.tsum_eq]
  refine tsum_congr fun m ↦ ?_
  rw [Nat.sum_divisorsAntidiagonal' (f := fun d k ↦ (-1 : ℂ) ^ (d + k) * q ^ (d * k)),
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun d hd ↦ by
    rw [Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd), add_comm]

/-- **Theorem 2.6 (`(2.7)`)**: For every positive integer `n`,
`d(n) - 4 d_{2,4}(n) = ∑_{π ∈ P*(n)} (-1)^{#(π) - 1} ω(π)`. -/
theorem theorem_2_6 {n : ℕ} (hn : 0 < n) :
    (n.divisors.card : ℤ) - 4 * (divisorTwoModFour n : ℤ) =
      ∑ p ∈ compactPartitions n, (-1 : ℤ) ^ (p.parts.card - 1) * omegaWeight p := by
  let C : ∀ m, {p : (m + 1).Partition // p ∈ compactPartitions (m + 1)} → ℂ :=
    fun _ p ↦ (-1 : ℂ) ^ (p.1.parts.card - 1) * (omegaWeight p.1 : ℂ)
  let A : ℕ → ℂ := fun m ↦ if m = 0 then 0 else
    ∑ p ∈ compactPartitions m, (-1 : ℂ) ^ (p.parts.card - 1) * (omegaWeight p : ℂ)
  let B : ℕ → ℂ := fun m ↦ if m = 0 then 0 else
    ∑ d ∈ m.divisors, (-1 : ℂ) ^ (d + m / d)
  have hCA : ∀ m : ℕ, (∑ a : {p // p ∈ compactPartitions (m + 1)}, C m a) = A (m + 1) :=
    fun m ↦ by
      dsimp only [A, C]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero m)]
      exact Finset.sum_coe_sort (compactPartitions (m + 1))
        (fun p ↦ (-1 : ℂ) ^ (p.parts.card - 1) * (omegaWeight p : ℂ))
  have hA := reindexed_coeff_summable compactTupleEquiv C A
    (omegaG_summable (s := -1) (q := (1 / 3 : ℂ)) (by norm_num) (by norm_num))
    (fun m p ↦ omegaG_compact_term (-1) (1 / 3 : ℂ) p.1 p.2) (fun m ↦ (hCA m).symm)
  have hB : Summable fun m : ℕ ↦ ‖B m‖ * (1 / 3 : ℝ) ^ m := by
    rw [← summable_nat_add_iff 1]
    have hS : Summable fun m : ℕ ↦ ((m : ℝ) + 1) * (1 / 3 : ℝ) ^ (m + 1) :=
      ((summable_succ_mul_pow_norm (𝕜 := ℝ) (x := 1 / 3) (by norm_num)).of_norm.mul_right
        (1 / 3 : ℝ)).congr fun m ↦ by rw [pow_succ']; ring
    refine hS.of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
    simp only [B, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have hnorm_le : ‖∑ d ∈ (m + 1).divisors, (-1 : ℂ) ^ (d + (m + 1) / d)‖ ≤ (m : ℝ) + 1 := by
      have hsub : (m + 1).divisors ⊆ Finset.Icc 1 (m + 1) := fun d hd ↦
        Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
          Nat.le_of_dvd (Nat.succ_pos m) (Nat.dvd_of_mem_divisors hd)⟩
      refine (norm_sum_le _ _).trans ?_
      simp only [norm_pow, norm_neg, norm_one, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
    exact mul_le_mul_of_nonneg_right hnorm_le (by positivity)
  have hcoef := eq_of_tsum_succ_eq_on_Ioo (A := A) (B := B) rfl rfl hA hB
    (fun q hq_norm hq_lt1 ↦ by
      have hL := reindexed_tsum_eq compactTupleEquiv C
        (omegaG_summable (s := -1) (q := (q : ℂ)) (by norm_num) hq_norm)
        (omega_L_eq (s := -1) (q := (q : ℂ)) (by norm_num) hq_lt1)
        (fun m p ↦ omegaG_compact_term (-1) (q : ℂ) p.1 p.2)
      simp_rw [hCA] at hL; simp only [neg_neg, one_mul, neg_one_mul] at hL
      have hB' : ∀ m : ℕ,
          (∑ d ∈ (m + 1).divisors, (-1 : ℂ) ^ (d + (m + 1) / d)) = B (m + 1) := fun m ↦ by
        dsimp only [B]; exact (ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero m)).symm
      simp_rw [← hB']
      rw [← hL, ← divisor_rhs_tsum hq_lt1]
      exact divisor_two_mod_four_qseries hq_lt1) n
  simp only [A, B, hn.ne', ↓reduceIte] at hcoef
  rw [← glaisher_divisor_parity hn]
  exact Int.cast_injective (α := ℂ) (by push_cast; exact hcoef.symm)

/-- Concrete illustration of `theorem_2_6` at `n = 6`. -/
theorem theorem_2_6_six :
    ((6 : ℕ).divisors.card : ℤ) - 4 * (divisorTwoModFour 6 : ℤ) = -4 ∧
      (∑ p ∈ compactPartitions 6, (-1 : ℤ) ^ (p.parts.card - 1) * omegaWeight p) = -4 := by
  have h1 : ((6 : ℕ).divisors.card : ℤ) - 4 * (divisorTwoModFour 6 : ℤ) = -4 := by
    rw [divisorTwoModFour_def]; decide
  exact ⟨h1, (theorem_2_6 (by decide)).symm.trans h1⟩

end Papers.arxiv_2011_07767
