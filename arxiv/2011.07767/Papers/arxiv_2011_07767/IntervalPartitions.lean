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

public import Papers.arxiv_2011_07767.DixitMaji
public import Papers.arxiv_2011_07767.MultiplicityQSeries

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.NumberTheory.Divisors
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Analysis.Normed.Ring.InfiniteSum

/-!
# Section 6.1 and Theorem 2.8: Interval Partitions and Divisor Identities

Derives Proposition 6.2 (`(6.8)`) and Theorem 2.8 (`(2.10)`) from `theorem_1_1_first`
(`arXiv:2011.07767`) under standard Lean axioms via `dixit_maji_c_zero` (`(6.9)`),
`dixit_maji_c_zero_split` (`(6.10)`–`(6.11)`), and polynomial extension.

## Main declarations

- `Papers.«arxiv-2011.07767».dixit_maji_c_zero`, `dixit_maji_c_zero_split`
- `Papers.«arxiv-2011.07767».proposition_6_2_poly`, `proposition_6_2`
- `Papers.«arxiv-2011.07767».theorem_2_8`, `theorem_2_8_nine`, `theorem_2_8_fifteen`,
  `theorem_2_8_zero_fails`

## Source correspondence

Source file: `main.tex`:
- Section 2.1 (`L504–544`): Theorem `\ref{analogous to FFW}` (`(2.10)`), `n = 9`, `n = 15`.
- Section 6.1 (`L1515–1651`, `L1662–1699`): Proposition `\ref{crightarrow0DM}` (`(6.8)`), eqs.
  `\eqref{c=0DM}`–`\eqref{PI_LHS}`, and proof of Theorem `\ref{analogous to FFW}`.
-/

public section

namespace Papers.arxiv_2011_07767

/-! ### Section 6.1: Confluent `c → 0` Dixit--Maji Limit `(6.9)` and Split `(6.10)`–`(6.11)` -/

private lemma norm_sub_div_q_pow_le {a b q : ℂ} {L1b : ℝ} (hq : ‖q‖ < 1) (ha : ‖a‖ < 1)
    (hL1b_pos : 0 < L1b) (hL1b : ∀ k, L1b ≤ ‖1 - b * q ^ k‖) (m : ℕ) :
    ‖a * q ^ m / (1 - a * q ^ m) - b * q ^ m / (1 - b * q ^ m)‖ ≤
      ‖a‖ / (1 - ‖a‖) + ‖b‖ / L1b := by
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_div, norm_mul, norm_pow]
  · exact div_le_div₀ (by positivity) (mul_le_of_le_one_right (norm_nonneg a)
      (pow_le_one₀ (norm_nonneg q) hq.le)) (sub_pos.mpr ha) (norm_one_sub_mul_pow_ge hq le_rfl m)
  · exact div_le_div₀ (by positivity) (mul_le_of_le_one_right (norm_nonneg b)
      (pow_le_one₀ (norm_nonneg q) hq.le)) hL1b_pos (hL1b m)

/-- **Equation `(6.9)`**: The `c → 0` confluent limit of Dixit--Maji's first identity `(1.11)`. -/
theorem dixit_maji_c_zero {a b q : ℂ} (hq : ‖q‖ < 1) (ha : ‖a‖ < 1) (ha0 : a ≠ 0)
    (hb_ne : ∀ k : ℕ, b * q ^ k ≠ 1) :
    (∑' n : ℕ, TauCeti.qPochhammer (b / a) q (n + 1) * a ^ (n + 1) /
        TauCeti.qPochhammer b q (n + 1)) =
      ∑' m : ℕ, (-1 : ℂ) ^ m * q ^ (m * (m - 1) / 2) * b ^ m / TauCeti.qPochhammer b q m *
        (a * q ^ m / (1 - a * q ^ m) - b * q ^ m / (1 - b * q ^ m)) := by
  set M : ℝ := max ‖b‖ 1; have hM1 : 1 ≤ M := le_max_right _ _
  have hMpos : 0 < M := zero_lt_one.trans_le hM1
  obtain ⟨C, δ, _, hδ, hprod⟩ := prod_sub_pow_bound hq (by positivity : (0 : ℝ) < 1 / (2 * M))
    (by rw [div_le_one (by positivity)]; linarith)
  set δ₀ : ℝ := min (1 / 4) δ; have hδ₀ : 0 < δ₀ := lt_min (by norm_num) hδ
  set u : ℕ → ℂ := posDivSeq δ₀; have hu_ne := posDivSeq_ne_zero hδ₀
  have hu_le4 k : ‖u k‖ ≤ 1 / 4 := (norm_posDivSeq_le hδ₀ k).trans (min_le_left _ _)
  have huq_lt k : ‖u k * q‖ < 1 := by
    rw [norm_mul]; exact (mul_le_mul (hu_le4 k) hq.le (norm_nonneg q) (by norm_num)).trans_lt
      (by norm_num)
  obtain ⟨Lb, hLb_pos, hLb⟩ := exists_pos_le_norm_qPochhammer hq hb_ne
  obtain ⟨L1b, hL1b_pos, hL1b⟩ := exists_pos_le_norm_one_sub_mul_pow hq hb_ne
  set Eba := Real.exp (‖b / a‖ / (1 - ‖q‖))
  have hL_tend : Filter.Tendsto (fun k : ℕ ↦ ∑' n : ℕ,
        TauCeti.qPochhammer (b / a) q (n + 1) * a ^ (n + 1) /
          ((1 - u k * q ^ (n + 1)) * TauCeti.qPochhammer b q (n + 1))) Filter.atTop
      (nhds (∑' n : ℕ, TauCeti.qPochhammer (b / a) q (n + 1) * a ^ (n + 1) /
        TauCeti.qPochhammer b q (n + 1))) := by
    refine tendsto_tsum_of_dominated_convergence
      (bound := fun n : ℕ ↦ (Eba * ‖a‖ / ((3 / 4 : ℝ) * Lb)) * ‖a‖ ^ n)
      ((summable_geometric_of_lt_one (norm_nonneg a) ha).mul_left _) (fun n ↦ ?_)
      (Filter.Eventually.of_forall fun k n ↦ ?_)
    · exact tendsto_const_nhds.div (by simpa using ((tendsto_const_nhds (x := (1 : ℂ))).sub
          ((tendsto_posDivSeq δ₀).mul_const (q ^ (n + 1)))).mul_const _)
        (TauCeti.qPochhammer_ne_zero_iff.mpr fun j _ ↦ hb_ne j)
    · rw [norm_div, norm_mul, norm_mul, norm_pow, pow_succ']
      have h1uq : (3 / 4 : ℝ) ≤ ‖1 - u k * q ^ (n + 1)‖ := by
        linarith [norm_one_sub_mul_pow_ge hq (hu_le4 k) (n + 1)]
      have h1 : ‖TauCeti.qPochhammer (b / a) q (n + 1)‖ ≤ Eba :=
        QCalculus.norm_qPochhammer_le_exp (b / a) hq (n + 1)
      have hnum :
          ‖TauCeti.qPochhammer (b / a) q (n + 1)‖ * (‖a‖ * ‖a‖ ^ n) ≤
            Eba * (‖a‖ * ‖a‖ ^ n) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      have hden :
          (3 / 4 : ℝ) * Lb ≤ ‖1 - u k * q ^ (n + 1)‖ * ‖TauCeti.qPochhammer b q (n + 1)‖ :=
        mul_le_mul h1uq (hLb _) hLb_pos.le (by norm_num)
      calc ‖TauCeti.qPochhammer (b / a) q (n + 1)‖ * (‖a‖ * ‖a‖ ^ n) /
              (‖1 - u k * q ^ (n + 1)‖ * ‖TauCeti.qPochhammer b q (n + 1)‖)
          ≤ Eba * (‖a‖ * ‖a‖ ^ n) / ((3 / 4 : ℝ) * Lb) :=
            div_le_div₀ (by positivity) hnum (mul_pos (by norm_num) hLb_pos) hden
        _ = Eba * ‖a‖ / ((3 / 4 : ℝ) * Lb) * ‖a‖ ^ n := by ring
  set K : ℝ := C / Lb * (‖a‖ / (1 - ‖a‖) + ‖b‖ / L1b)
  have hR_tend : Filter.Tendsto (fun k : ℕ ↦ ∑' m : ℕ,
        TauCeti.qPochhammer (b / u k) q m * (u k) ^ m / TauCeti.qPochhammer b q m *
          (a * q ^ m / (1 - a * q ^ m) - b * q ^ m / (1 - b * q ^ m))) Filter.atTop
      (nhds (∑' m : ℕ, (-1 : ℂ) ^ m * q ^ (m * (m - 1) / 2) * b ^ m /
        TauCeti.qPochhammer b q m *
        (a * q ^ m / (1 - a * q ^ m) - b * q ^ m / (1 - b * q ^ m)))) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun m : ℕ ↦ K * (1 / 2 : ℝ) ^ m)
      (summable_geometric_two.mul_left K) (fun m ↦ ?_) (Filter.Eventually.of_forall fun k m ↦ ?_)
    · have hprod_lim : Filter.Tendsto (fun k : ℕ ↦ TauCeti.qPochhammer (b / u k) q m * (u k) ^ m)
          Filter.atTop (nhds ((-1 : ℂ) ^ m * q ^ (m * (m - 1) / 2) * b ^ m)) := by
        rw [show (fun k : ℕ ↦ TauCeti.qPochhammer (b / u k) q m * (u k) ^ m) =
            fun k ↦ ∏ j ∈ Finset.range m, (u k - b * q ^ j) from
          funext fun k ↦ qPochhammer_div_mul_pow (hu_ne k) m]
        have ht := tendsto_finsetProd (Finset.range m) fun j _ ↦
          (tendsto_posDivSeq δ₀).sub (tendsto_const_nhds (x := b * q ^ j))
        rw [prod_neg_mul_pow, Nat.choose_two_right, neg_eq_neg_one_mul, mul_pow] at ht
        simpa [mul_assoc, mul_left_comm, mul_comm] using ht
      exact (hprod_lim.div_const _).mul_const _
    · rw [qPochhammer_div_mul_pow (hu_ne k) m, norm_mul, norm_div]
      have hnormM (z : ℂ) : ‖z / (M : ℂ)‖ = ‖z‖ / M := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hMpos.le]
      have hscale : (∏ j ∈ Finset.range m, (u k - b * q ^ j)) =
          (M : ℂ) ^ m * ∏ j ∈ Finset.range m, (u k / (M : ℂ) - (b / (M : ℂ)) * q ^ j) := by
        rw [show (M : ℂ) ^ m = ∏ _j ∈ Finset.range m, (M : ℂ) by simp, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j _ ↦ by field_simp [Complex.ofReal_ne_zero.mpr hMpos.ne']
      have huM : ‖u k / (M : ℂ)‖ ≤ δ := (hnormM _).trans_le
        ((div_le_self (norm_nonneg _) hM1).trans
          ((norm_posDivSeq_le hδ₀ k).trans (min_le_right _ _)))
      have hbM : ‖b / (M : ℂ)‖ ≤ 1 := (hnormM _).trans_le ((div_le_one hMpos).mpr (le_max_left _ _))
      have hprod_le : ‖∏ j ∈ Finset.range m, (u k - b * q ^ j)‖ ≤ C * (1 / 2 : ℝ) ^ m := by
        rw [hscale, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hMpos.le]
        refine (mul_le_mul_of_nonneg_left (hprod huM hbM m) (by positivity)).trans_eq ?_
        rw [mul_left_comm, ← mul_pow,
          show M * (1 / (2 * M)) = (1 / 2 : ℝ) by field_simp [hMpos.ne']]
      exact (mul_le_mul (div_le_div₀ (by positivity) hprod_le hLb_pos (hLb m))
        (norm_sub_div_q_pow_le hq ha hL1b_pos hL1b m) (norm_nonneg _) (by positivity)).trans_eq
        (by dsimp only [K]; ring)
  exact tendsto_nhds_unique
    (hL_tend.congr fun k ↦ theorem_1_1_first hq ha (huq_lt k) ha0 (hu_ne k) hb_ne) hR_tend

/-- **Equations `(6.10)`–`(6.11)`**: Splitting the `m = 0, 1` terms after substituting
`a = t q`, `b = t q^2` and multiplying by `q / (1 - q)` in `dixit_maji_c_zero`. -/
theorem dixit_maji_c_zero_split {t q : ℂ} (hq : ‖q‖ < 1) (htq : ‖t * q‖ < 1) (ht0 : t ≠ 0) :
    (∑' n : ℕ,
        (∏ r ∈ Finset.range n, t * (1 - q ^ (r + 2)) / (1 - t * q ^ (r + 2))) *
          (t * q ^ (n + 2) / (1 - t * q ^ (n + 2)))) =
      t * q ^ 2 / ((1 - t * q) * (1 - t * q ^ 2)) -
        (t * q ^ 2) * (t * q ^ 3) / ((1 - t * q ^ 2) ^ 2 * (1 - t * q ^ 3)) +
        ∑' m : ℕ, (-1 : ℂ) ^ (m + 2) * t ^ (m + 3) *
            q ^ (2 * (m + 3) + (m + 2) * (m + 3) / 2) /
          (TauCeti.qPochhammer (t * q ^ 2) q (m + 2) *
            (1 - t * q ^ (m + 3)) * (1 - t * q ^ (m + 4))) := by
  by_cases hq0 : q = 0
  · subst hq0; have hexp m : 2 * (m + 3) + (m + 2) * (m + 3) / 2 ≠ 0 := by omega
    simp [zero_pow (hexp _)]
  have hb_lt : ‖t * q ^ 2‖ < 1 := by
    rw [show t * q ^ 2 = (t * q) * q by ring]; simpa using norm_mul_pow_lt_one hq htq 1
  have hb_ne := mul_pow_ne_one_of_norm_lt_one hq hb_lt
  have h1q : 1 - q ≠ 0 := by simpa using one_sub_mul_pow_ne_zero hq (norm_one (α := ℂ) ▸ hq) 0
  have h1_tq : 1 - t * q ≠ 0 := by simpa using one_sub_mul_pow_ne_zero hq htq 0
  have hne j : 1 - t * q ^ (j + 2) ≠ 0 := by
    rw [show t * q ^ (j + 2) = t * q ^ 2 * q ^ j by ring]; exact sub_ne_zero.mpr (hb_ne j).symm
  have h69 := congrArg ((q / (1 - q)) * ·) (dixit_maji_c_zero hq htq (mul_ne_zero ht0 hq0) hb_ne)
  have hL : q / (1 - q) * (∑' n : ℕ, TauCeti.qPochhammer (t * q ^ 2 / (t * q)) q (n + 1) *
        (t * q) ^ (n + 1) / TauCeti.qPochhammer (t * q ^ 2) q (n + 1)) =
      ∑' n : ℕ, (∏ r ∈ Finset.range n, t * (1 - q ^ (r + 2)) / (1 - t * q ^ (r + 2))) *
        (t * q ^ (n + 2) / (1 - t * q ^ (n + 2))) := by
    rw [← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
    have hnum : TauCeti.qPochhammer q q (n + 1) =
        (1 - q) * ∏ r ∈ Finset.range n, (1 - q ^ (r + 2)) := by
      rw [TauCeti.qPochhammer_succ_left, TauCeti.qPochhammer_def]
      exact congrArg ((1 - q) * ·) (Finset.prod_congr rfl fun r _ ↦ by ring_nf)
    have hden : TauCeti.qPochhammer (t * q ^ 2) q (n + 1) =
        (∏ r ∈ Finset.range n, (1 - t * q ^ (r + 2))) * (1 - t * q ^ (n + 2)) := by
      rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_def,
        show t * q ^ 2 * q ^ n = t * q ^ (n + 2) by ring]
      exact congrArg (· * (1 - t * q ^ (n + 2))) (Finset.prod_congr rfl fun r _ ↦ by ring_nf)
    rw [show t * q ^ 2 / (t * q) = q by field_simp [ht0, hq0], hnum, hden, Finset.prod_div_distrib,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    field_simp [h1q, Finset.prod_ne_zero_iff.mpr fun r _ ↦ hne r, hne n]; ring
  let f : ℕ → ℂ := fun m ↦ (-1 : ℂ) ^ m * q ^ (m * (m - 1) / 2) * (t * q ^ 2) ^ m /
      TauCeti.qPochhammer (t * q ^ 2) q m *
    (t * q * q ^ m / (1 - t * q * q ^ m) - t * q ^ 2 * q ^ m / (1 - t * q ^ 2 * q ^ m))
  have hf : Summable f := by
    obtain ⟨Lb, hLb_pos, hLb⟩ := exists_pos_le_norm_qPochhammer hq hb_ne
    obtain ⟨L1b, hL1b_pos, hL1b⟩ := exists_pos_le_norm_one_sub_mul_pow hq hb_ne
    set M : ℝ := (‖t * q‖ / (1 - ‖t * q‖) + ‖t * q ^ 2‖ / L1b) / Lb
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (norm_nonneg _) hb_lt).mul_left M) fun m ↦ ?_
    dsimp only [f]; rw [norm_mul, norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul, norm_pow, norm_pow]
    have hnum_le : ‖q‖ ^ (m * (m - 1) / 2) * ‖t * q ^ 2‖ ^ m /
        ‖TauCeti.qPochhammer (t * q ^ 2) q m‖ ≤ ‖t * q ^ 2‖ ^ m / Lb := div_le_div₀ (by positivity)
      (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg q) hq.le)) hLb_pos (hLb m)
    exact (mul_le_mul hnum_le (norm_sub_div_q_pow_le hq htq hL1b_pos hL1b m) (norm_nonneg _)
      (by positivity)).trans_eq (by dsimp only [M]; ring)
  have hf01 : q / (1 - q) * (f 0 + f 1) = t * q ^ 2 / ((1 - t * q) * (1 - t * q ^ 2)) -
      (t * q ^ 2) * (t * q ^ 3) / ((1 - t * q ^ 2) ^ 2 * (1 - t * q ^ 3)) := by
    have h0 : 1 - t * q ^ 2 ≠ 0 := by simpa using hne 0
    have hf0 : f 0 = t * q / (1 - t * q) - t * q ^ 2 / (1 - t * q ^ 2) := by
      simp [f]
    have hf1 : f 1 = -(t * q ^ 2) / (1 - t * q ^ 2) *
        (t * q ^ 2 / (1 - t * q ^ 2) - t * q ^ 3 / (1 - t * q ^ 3)) := by
      simp only [f, pow_one, Nat.sub_self, mul_zero, Nat.zero_div, pow_zero, mul_one,
        TauCeti.qPochhammer_one]
      ring
    have h1_tq3 : 1 - t * q ^ 3 ≠ 0 := by simpa using hne 1
    have hf0' : f 0 = t * q * (1 - q) / ((1 - t * q) * (1 - t * q ^ 2)) := by
      rw [hf0]; field_simp [h1_tq, h0]; ring
    have hf1' : f 1 = -(t * q ^ 2) * (t * q ^ 2) * (1 - q) /
        ((1 - t * q ^ 2) ^ 2 * (1 - t * q ^ 3)) := by
      have hd : t * q ^ 2 / (1 - t * q ^ 2) - t * q ^ 3 / (1 - t * q ^ 3) =
          t * q ^ 2 * (1 - q) / ((1 - t * q ^ 2) * (1 - t * q ^ 3)) := by
        field_simp [h0, h1_tq3]; ring
      rw [hf1, hd, div_mul_div_comm]
      congr 1 <;> ring
    rw [hf0', hf1', mul_add]
    have ht1 : q / (1 - q) * (t * q * (1 - q) / ((1 - t * q) * (1 - t * q ^ 2))) =
        t * q ^ 2 / ((1 - t * q) * (1 - t * q ^ 2)) := by
      field_simp [h1q, h1_tq, h0]
    have ht2 : q / (1 - q) * (-(t * q ^ 2) * (t * q ^ 2) * (1 - q) /
        ((1 - t * q ^ 2) ^ 2 * (1 - t * q ^ 3))) =
        -(t * q ^ 2 * (t * q ^ 3) / ((1 - t * q ^ 2) ^ 2 * (1 - t * q ^ 3))) := by
      rw [div_mul_div_comm,
        show q * (-(t * q ^ 2) * (t * q ^ 2) * (1 - q)) =
          (-(t * q ^ 2 * (t * q ^ 3))) * (1 - q) by ring,
        mul_comm (1 - q) _, mul_div_mul_right _ _ h1q, neg_div]
    rw [ht1, ht2, ← sub_eq_add_neg]
  have htail : q / (1 - q) * (∑' m : ℕ, f (m + 2)) =
      ∑' m : ℕ, (-1 : ℂ) ^ (m + 2) * t ^ (m + 3) * q ^ (2 * (m + 3) + (m + 2) * (m + 3) / 2) /
        (TauCeti.qPochhammer (t * q ^ 2) q (m + 2) *
          (1 - t * q ^ (m + 3)) * (1 - t * q ^ (m + 4))) := by
    rw [← tsum_mul_left]; refine tsum_congr fun m ↦ ?_; dsimp only [f]
    have hch := choose_two_add_self (m + 2)
    rw [Nat.choose_two_right, show m + 2 + 1 = m + 3 by omega] at hch
    have hexp : 1 + (m + 2) * (m + 2 - 1) / 2 + 2 * (m + 2) + (m + 3) =
        2 * (m + 3) + (m + 2) * (m + 3) / 2 := by omega
    rw [show t * q * q ^ (m + 2) = t * q ^ (m + 3) by ring,
      show t * q ^ 2 * q ^ (m + 2) = t * q ^ (m + 4) by ring, mul_pow, ← pow_mul,
      show t * q ^ (m + 3) / (1 - t * q ^ (m + 3)) - t * q ^ (m + 4) / (1 - t * q ^ (m + 4)) =
        t * q ^ (m + 3) * (1 - q) / ((1 - t * q ^ (m + 3)) * (1 - t * q ^ (m + 4))) by
        field_simp [hne (m + 1), hne (m + 2)]; ring, ← hexp]
    simp only [pow_add, pow_one]
    field_simp [h1q, qPochhammer_ne_zero_of_norm_lt_one hq hb_lt (m + 2), hne (m + 1), hne (m + 2)]
  rw [← hL, h69, ← hf.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one,
    mul_add, hf01, htail]

/-! ### Section 6.1: Proposition 6.2 (`(6.8)`) -/

private def castPartition {a b : ℕ} (h : a = b) (p : a.Partition) : b.Partition := h ▸ p
@[simp] private lemma castPartition_parts {a b : ℕ} (h : a = b) (p : a.Partition) :
    (castPartition h p).parts = p.parts := by subst h; rfl
private lemma partMult_castPartition {a b : ℕ} (h : a = b) (p : a.Partition) (k : ℕ) :
    partMult (castPartition h p) k = partMult p k := by subst h; rfl

private lemma partMult_one_eq_zero {n : ℕ} {p : n.Partition} (hp : 2 ≤ p.smallestPart) :
    partMult p 1 = 0 :=
  partMult_eq_zero_iff.mpr fun h ↦ by have := Nat.Partition.smallestPart_le_of_mem h; omega

private lemma sigma_subtype_ext {P : ∀ {m : ℕ}, (m + 1).Partition → Prop}
    {x y : Σ m : ℕ, {p : (m + 1).Partition // P p}} (h : x.2.1.parts = y.2.1.parts) : x = y := by
  rcases x with ⟨m₁, ⟨p₁, _⟩⟩; rcases y with ⟨m₂, ⟨p₂, _⟩⟩; dsimp at h
  have hm : m₁ = m₂ := by
    have := congrArg Multiset.sum h; rw [p₁.parts_sum, p₂.parts_sum] at this; omega
  subst hm; congr 1; exact Subtype.ext (Nat.Partition.ext h)

private lemma sigma_fun_ext {d L₁ L₂ : ℕ} {f₁ : Fin (L₁ + d) → ℕ} {f₂ : Fin (L₂ + d) → ℕ}
    (hL : L₁ = L₂) (hf : ∀ i : ℕ, (hi₁ : i < L₁ + d) → f₁ ⟨i, hi₁⟩ = f₂ ⟨i, hL ▸ hi₁⟩) :
    (⟨L₁, f₁⟩ : Σ L : ℕ, (Fin (L + d) → ℕ)) = ⟨L₂, f₂⟩ := by
  subst hL; congr 1; funext i; exact hf i.1 i.2

private lemma tupleWeight_pos_of_last {L : ℕ} {κ : Fin (L + 1) → ℕ} (h : 1 ≤ κ (Fin.last L)) :
    0 < tupleWeight L κ := by
  rw [tupleWeight_apply]
  exact (Nat.mul_pos (Nat.succ_pos _) h).trans_le (Finset.single_le_sum
    (f := fun i : Fin (L + 1) ↦ (i.1 + 1) * κ i) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _))

private noncomputable def tupleZeroToPartition {d : ℕ} (k : Fin (d + 1) → ℕ)
    (hk : 1 ≤ k (Fin.last d)) :
    Σ m : ℕ, {p : (m + 1).Partition // p.largestPart = d + 2 ∧ 2 ≤ p.smallestPart} :=
  let κ : Fin (d + 2) → ℕ := Fin.cases 0 k
  have hlast : 1 ≤ κ (Fin.last (d + 1)) := by simpa [κ, ← Fin.succ_last] using hk
  let x := (equivLargestPartEq (d + 1)).symm ⟨κ, hlast⟩
  have hx : 0 < x.1 := by simpa [x] using tupleWeight_pos_of_last (L := d + 1) hlast
  ⟨x.1 - 1, ⟨castPartition (Nat.sub_add_cancel hx).symm x.2.1,
    ⟨by simpa [Nat.Partition.largestPart_def] using x.2.2, by
      rw [Nat.Partition.smallestPart_def, castPartition_parts, ← Nat.Partition.smallestPart_def,
        two_le_smallestPart_iff_equivLargestPartEq (d + 1) x]; simp [x, κ]⟩⟩⟩

private lemma partMult_tupleZeroToPartition {d : ℕ} (k : Fin (d + 1) → ℕ)
    (hk : 1 ≤ k (Fin.last d)) (i : Fin (d + 1)) :
    partMult (tupleZeroToPartition k hk).2.1 (i.1 + 2) = k i := by
  dsimp only [tupleZeroToPartition]
  rw [partMult_castPartition, show i.1 + 2 = (i.succ : Fin (d + 2)).1 + 1 from by simp,
    partMult_equivLargestPartEq_symm]; simp

private lemma eq_tupleZeroToPartition_parts {m d : ℕ} {p : (m + 1).Partition}
    (hpL : p.largestPart = d + 2) (hp2 : 2 ≤ p.smallestPart) {k : Fin (d + 1) → ℕ}
    (hk : 1 ≤ k (Fin.last d)) (hpm : ∀ i : Fin (d + 1), k i = partMult p (i.1 + 2)) :
    (tupleZeroToPartition k hk).2.1.parts = p.parts := by
  dsimp only [tupleZeroToPartition]; rw [castPartition_parts]
  have heq : (⟨Fin.cases 0 k, by simpa [← Fin.succ_last] using hk⟩ :
      {κ : Fin (d + 2) → ℕ // 1 ≤ κ (Fin.last (d + 1))}) =
      equivLargestPartEq (d + 1) ⟨m + 1, ⟨p, hpL⟩⟩ := by
    ext j; refine Fin.cases ?_ (fun i ↦ ?_) j
    · simpa [Fin.cases_zero, equivLargestPartEq_apply_val] using (partMult_one_eq_zero hp2).symm
    · simp [Fin.cases_succ, equivLargestPartEq_apply_val, add_assoc, hpm i]
  exact congrArg (fun z : (n : ℕ) × {q : n.Partition // q.largestPart = (d + 1) + 1} ↦
    z.2.1.parts) ((equivLargestPartEq (d + 1)).symm_apply_eq.mpr heq)

private noncomputable def geTwoTupleEquiv :
    (Σ L : ℕ, (Fin (L + 1) → ℕ)) ≃
      (Σ m : ℕ, {p : (m + 1).Partition // 2 ≤ p.smallestPart}) where
  toFun t :=
    let z := tupleZeroToPartition (fun i ↦ if i = Fin.last t.1 then t.2 i + 1 else t.2 i) (by simp)
    ⟨z.1, ⟨z.2.1, z.2.2.2⟩⟩
  invFun y := ⟨y.2.1.largestPart - 2, fun i ↦
    if i = Fin.last _ then partMult y.2.1 (i.1 + 2) - 1 else partMult y.2.1 (i.1 + 2)⟩
  left_inv t := by
    rcases t with ⟨L, k⟩; dsimp only
    have hL : (tupleZeroToPartition (fun i ↦ if i = Fin.last L then k i + 1 else k i)
        (by simp)).2.1.largestPart - 2 = L := by rw [(tupleZeroToPartition _ _).2.2.1]; omega
    refine sigma_fun_ext hL fun i hi ↦ ?_
    have hpm := partMult_tupleZeroToPartition (fun i ↦ if i = Fin.last L then k i + 1 else k i)
      (by simp) ⟨i, hL ▸ hi⟩
    dsimp only at hL hpm ⊢; rw [hpm]; simp only [Fin.ext_iff, Fin.val_last, hL]; split_ifs <;> omega
  right_inv y := by
    rcases y with ⟨m, ⟨p, hp⟩⟩; refine sigma_subtype_ext ?_
    have hle : 2 ≤ p.largestPart := hp.trans (Nat.Partition.smallestPart_le_largestPart p)
    have hpL : 1 ≤ partMult p (p.largestPart - 2 + 2) := partMult_pos_iff.mpr
      (by rw [show p.largestPart - 2 + 2 = p.largestPart by omega]
          exact Nat.Partition.largestPart_mem_parts (Nat.succ_pos m) p)
    refine eq_tupleZeroToPartition_parts (d := p.largestPart - 2) (by omega) hp (by simp) fun i ↦ ?_
    dsimp only; split_ifs with hi
    · subst hi; simp only [Fin.val_last]; exact Nat.sub_add_cancel hpL
    · rfl

private lemma norm_mul_qpow_lt_one {t q : ℂ} (ht : ‖t‖ ≤ 1 / 2) (hq : ‖q‖ < 1) (k : ℕ) :
    ‖t * q ^ k‖ < 1 := by
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg t) (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt
    (ht.trans_lt (by norm_num))

private lemma sum_fin_partMult_ge2 {n k : ℕ} (p : n.Partition) (hp2 : 2 ≤ p.smallestPart)
    (hL : p.largestPart ≤ k + 1) : (∑ i : Fin k, partMult p (i.1 + 2)) = p.parts.card := by
  have h := sum_fin_partMult (L := k) p hL
  rw [Fin.sum_univ_succ, Fin.val_zero, zero_add, partMult_one_eq_zero hp2, zero_add] at h
  simpa only [Fin.val_succ, add_assoc] using h

private lemma sum_fin_mul_partMult_ge2 {n k : ℕ} (p : n.Partition) (hp2 : 2 ≤ p.smallestPart)
    (hL : p.largestPart ≤ k + 1) : (∑ i : Fin k, (i.1 + 2) * partMult p (i.1 + 2)) = n := by
  have h := sum_fin_mul_partMult (L := k) p hL
  rw [Fin.sum_univ_succ, Fin.val_zero, zero_add, one_mul, partMult_one_eq_zero hp2, zero_add] at h
  simpa only [Fin.val_succ, add_assoc] using h

private lemma summable_sigma_prod_add {d : ℕ} (c : ℕ → ℂ) (T : ∀ L : ℕ, Fin (L + d) → ℕ → ℂ)
    {q : ℂ} (hq : ‖q‖ < 1) (hc : ∀ L, ‖c L‖ ≤ 1) (hT : ∀ L i, Summable fun k ↦ ‖T L i k‖)
    (hB : ∀ L, (∏ i : Fin (L + d), ∑' k : ℕ, ‖T L i k‖) ≤ ‖q‖ ^ L) :
    Summable fun t : Σ L : ℕ, (Fin (L + d) → ℕ) ↦
      c t.1 * ∏ i : Fin (t.1 + d), T t.1 i (t.2 i) := by
  refine Summable.of_norm ?_; rw [summable_sigma_of_nonneg fun _ ↦ norm_nonneg _]
  refine ⟨fun L ↦ ((TauCeti.summable_norm_prod_of_summable_norm (hT L)).mul_left ‖c L‖).congr
    fun k ↦ by simp [norm_prod], Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦
      norm_nonneg _) (fun L ↦ ?_) (summable_geometric_of_lt_one (norm_nonneg q) hq)⟩
  rw [show (fun k : Fin (L + d) → ℕ ↦ ‖c L * ∏ i, T L i (k i)‖) =
      fun k ↦ ‖c L‖ * ∏ i, ‖T L i (k i)‖ from funext fun k ↦ by simp [norm_prod],
    tsum_mul_left, ← TauCeti.prod_tsum_of_summable_norm
      fun i ↦ (hT L i).congr fun k ↦ (norm_norm _).symm]
  exact (mul_le_mul_of_nonneg_right (hc L) (Finset.prod_nonneg fun _ _ ↦ tsum_nonneg
    fun _ ↦ norm_nonneg _)).trans ((one_mul _).trans_le (hB L))

private lemma tsum_sigma_reindex {α : ℕ → Type*} [∀ m, Fintype (α m)] {d : ℕ}
    (e : (Σ L : ℕ, (Fin (L + d) → ℕ)) ≃ (Σ m : ℕ, α m))
    (G : (Σ L : ℕ, (Fin (L + d) → ℕ)) → ℂ) (C : ∀ m, α m → ℂ) {q : ℂ}
    (hG : Summable G) (hC : ∀ m (a : α m), G (e.symm ⟨m, a⟩) = C m a * q ^ (m + 1)) :
    (∑' L : ℕ, ∑' k : Fin (L + d) → ℕ, G ⟨L, k⟩) =
      ∑' m : ℕ, (∑ a : α m, C m a) * q ^ (m + 1) := by
  have hG' : Summable fun u ↦ G (e.symm u) := e.symm.summable_iff.mpr hG
  rw [← hG.tsum_sigma' fun _ ↦ hG.comp_injective sigma_mk_injective, ← Equiv.tsum_eq e.symm G,
    hG'.tsum_sigma' fun _ ↦ Summable.of_finite]
  exact tsum_congr fun m ↦ by simp_rw [tsum_fintype, hC, ← Finset.sum_mul]

private lemma coeff_summable_of_sigma {α : ℕ → Type*} [∀ m, Fintype (α m)] {d : ℕ}
    (e : (Σ L : ℕ, (Fin (L + d) → ℕ)) ≃ (Σ m : ℕ, α m))
    (G : (Σ L : ℕ, (Fin (L + d) → ℕ)) → ℂ) (C : ∀ m, α m → ℂ) (A : ℕ → ℂ)
    (hG : Summable G) (hC : ∀ m (a : α m), G (e.symm ⟨m, a⟩) = C m a * (1 / 3 : ℂ) ^ (m + 1))
    (hA : ∀ m : ℕ, A (m + 1) = ∑ a : α m, C m a) :
    Summable fun m : ℕ ↦ ‖A m‖ * (1 / 3 : ℝ) ^ m := by
  have hGn := (summable_sigma_of_nonneg fun _ ↦ norm_nonneg _).mp
    (summable_norm_iff.mpr (e.symm.summable_iff.mpr hG))
  rw [← summable_nat_add_iff 1]
  refine hGn.2.of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
  rw [tsum_fintype, hA m, show ((1 / 3 : ℝ) ^ (m + 1)) = ‖(1 / 3 : ℂ) ^ (m + 1)‖ by norm_num,
    ← norm_mul, Finset.sum_mul]
  exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun a _ ↦ congrArg norm (hC m a).symm)

private noncomputable def lhsTerm (t q : ℂ) (L : ℕ) (i : Fin (L + 1)) (k : ℕ) : ℂ :=
  if i = Fin.last L then t ^ (k + 1) * q ^ ((L + 2) * (k + 1))
  else (if k = 0 then t else t ^ k * (t - 1)) * q ^ ((i.1 + 2) * k)

private noncomputable def lhsG (t q : ℂ) (x : Σ L : ℕ, (Fin (L + 1) → ℕ)) : ℂ :=
  ∏ i : Fin (x.1 + 1), lhsTerm t q x.1 i (x.2 i)

private lemma lhsTerm_summable_norm {t q : ℂ} (ht : ‖t‖ ≤ 1 / 2) (hq : ‖q‖ < 1)
    (L : ℕ) (i : Fin (L + 1)) : Summable fun k : ℕ ↦ ‖lhsTerm t q L i k‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (summable_geometric_two.mul_left (3 / 2 : ℝ))
  have ht1 : ‖t - 1‖ ≤ 3 / 2 := (norm_sub_le t 1).trans (by rw [norm_one]; linarith)
  have hq1 m : ‖q‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
  dsimp only [lhsTerm]; split_ifs with hi hk
  · rw [norm_mul, norm_pow, norm_pow, pow_succ']; have := hq1 ((L + 2) * (k + 1))
    have hle : ‖t‖ * ‖t‖ ^ k * ‖q‖ ^ ((L + 2) * (k + 1)) ≤ (1 / 2) * (1 / 2) ^ k * 1 := by gcongr
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]
  · subst hk; simp; linarith
  · rw [norm_mul, norm_mul, norm_pow, norm_pow]; have := hq1 ((i.1 + 2) * k)
    have hle : ‖t‖ ^ k * ‖t - 1‖ * ‖q‖ ^ ((i.1 + 2) * k) ≤ (1 / 2 : ℝ) ^ k * (3 / 2) * 1 := by
      gcongr
    linarith

private lemma lhsTerm_tsum {t q : ℂ} (ht : ‖t‖ ≤ 1 / 2) (hq : ‖q‖ < 1)
    (L : ℕ) (i : Fin (L + 1)) :
    (∑' k : ℕ, lhsTerm t q L i k) =
      if i = Fin.last L then t * q ^ (L + 2) / (1 - t * q ^ (L + 2))
      else t * (1 - q ^ (i.1 + 2)) / (1 - t * q ^ (i.1 + 2)) := by
  have htq := norm_mul_qpow_lt_one ht hq (i.1 + 2)
  have h1tq : 1 - t * q ^ (i.1 + 2) ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have := congrArg norm h; rw [norm_one] at this; linarith
  by_cases hi : i = Fin.last L
  · subst hi; simp only [lhsTerm, ↓reduceIte, Fin.val_last] at htq ⊢
    rw [show (fun k : ℕ ↦ t ^ (k + 1) * q ^ ((L + 2) * (k + 1))) =
        fun k ↦ (t * q ^ (L + 2)) * (t * q ^ (L + 2)) ^ k from funext fun k ↦ by
          rw [mul_pow, ← pow_mul, pow_succ', pow_succ']; ring,
      tsum_mul_left, tsum_geometric_of_norm_lt_one htq, div_eq_mul_inv]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi,
      (lhsTerm_summable_norm ht hq L i).of_norm.tsum_eq_zero_add]
    simp only [lhsTerm, hi, ↓reduceIte, mul_zero, pow_zero, mul_one, Nat.succ_ne_zero]
    rw [show (fun k : ℕ ↦ t ^ (k + 1) * (t - 1) * q ^ ((i.1 + 2) * (k + 1))) =
        fun k ↦ (t * (t - 1) * q ^ (i.1 + 2)) * (t * q ^ (i.1 + 2)) ^ k from funext fun k ↦ by
          rw [mul_pow, ← pow_mul, pow_succ', pow_succ']; ring,
      tsum_mul_left, tsum_geometric_of_norm_lt_one htq]; field_simp [h1tq]; ring

private lemma lhs_L_eq {t q : ℂ} (ht : ‖t‖ ≤ 1 / 2) (hq : ‖q‖ < 1) (L : ℕ) :
    (∏ r ∈ Finset.range L, t * (1 - q ^ (r + 2)) / (1 - t * q ^ (r + 2))) *
        (t * q ^ (L + 2) / (1 - t * q ^ (L + 2))) =
      ∑' k : Fin (L + 1) → ℕ, lhsG t q ⟨L, k⟩ := by
  dsimp only [lhsG]
  rw [← TauCeti.prod_tsum_of_summable_norm (lhsTerm_summable_norm ht hq L),
    Finset.prod_congr rfl fun i _ ↦ lhsTerm_tsum ht hq L i, Fin.prod_univ_castSucc]
  simp only [Fin.castSucc_ne_last, ↓reduceIte, Fin.val_castSucc]
  rw [Fin.prod_univ_eq_prod_range (fun r ↦ t * (1 - q ^ (r + 2)) / (1 - t * q ^ (r + 2))) L]

private lemma lhsG_summable {t q : ℂ} (ht : ‖t‖ ≤ 1 / 2) (hq : ‖q‖ ≤ 1 / 3) :
    Summable (lhsG t q) := by
  have hq1 : ‖q‖ < 1 := hq.trans_lt (by norm_num)
  refine (summable_sigma_prod_add (fun _ ↦ 1) (lhsTerm t q) hq1 (fun _ ↦ by norm_num)
    (lhsTerm_summable_norm ht hq1) fun L ↦ ?_).congr fun _ ↦ one_mul _
  refine (Finset.prod_le_prod₀ (fun _ _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun i _ ↦
    (?_ : (∑' k : ℕ, ‖lhsTerm t q L i k‖) ≤ if i = Fin.last L then ‖q‖ ^ L else 1)).trans_eq
    (by rw [Fin.prod_univ_castSucc]; simp)
  have hS := lhsTerm_summable_norm ht hq1 L i
  by_cases hi : i = Fin.last L
  · subst hi; simp only [↓reduceIte]
    have hpt k : ‖lhsTerm t q L (Fin.last L) k‖ ≤
        ((1 / 2 : ℝ) * ‖q‖ ^ (L + 2)) * (1 / 2 : ℝ) ^ k := by
      simp only [lhsTerm, ↓reduceIte, norm_mul, norm_pow]; rw [pow_succ' ‖t‖ k]
      have hqL : ‖q‖ ^ ((L + 2) * (k + 1)) ≤ ‖q‖ ^ (L + 2) :=
        pow_le_pow_of_le_one (norm_nonneg q) hq1.le (Nat.le_mul_of_pos_right _ k.succ_pos)
      exact (show ‖t‖ * ‖t‖ ^ k * ‖q‖ ^ ((L + 2) * (k + 1)) ≤
        (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k * ‖q‖ ^ (L + 2) by gcongr).trans_eq (by ring)
    refine (hS.tsum_le_tsum hpt (summable_geometric_two.mul_left _)).trans ?_
    rw [tsum_mul_left, tsum_geometric_two,
      show (1 / 2 : ℝ) * ‖q‖ ^ (L + 2) * 2 = ‖q‖ ^ (L + 2) by ring]
    exact pow_le_pow_of_le_one (norm_nonneg q) hq1.le (by omega)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi, hS.tsum_eq_zero_add]
    have h0 : ‖lhsTerm t q L i 0‖ ≤ 1 / 2 := by simpa [lhsTerm, hi] using ht
    have ht1 : ‖t - 1‖ ≤ 3 / 2 := (norm_sub_le t 1).trans (by rw [norm_one]; linarith)
    have hpt k : ‖lhsTerm t q L i (k + 1)‖ ≤ (1 / 4 : ℝ) * (1 / 6 : ℝ) ^ k := by
      simp only [lhsTerm, hi, ↓reduceIte, Nat.succ_ne_zero, norm_mul, norm_pow]
      have hqle : ‖q‖ ^ ((i.1 + 2) * (k + 1)) ≤ (1 / 3 : ℝ) ^ (k + 1) :=
        (pow_le_pow_of_le_one (norm_nonneg q) hq1.le (by nlinarith)).trans
          (pow_le_pow_left₀ (norm_nonneg q) hq _)
      exact (show ‖t‖ ^ (k + 1) * ‖t - 1‖ * ‖q‖ ^ ((i.1 + 2) * (k + 1)) ≤
        (1 / 2 : ℝ) ^ (k + 1) * (3 / 2) * (1 / 3 : ℝ) ^ (k + 1) by gcongr).trans_eq (by
        rw [pow_succ', pow_succ', show (1 / 6 : ℝ) = 1 / 2 * (1 / 3) by norm_num, mul_pow]; ring)
    have htail := ((summable_nat_add_iff 1).mpr hS).tsum_le_tsum hpt
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at htail; linarith

private lemma lhsG_partition_term (t q : ℂ) {m : ℕ} (p : (m + 1).Partition)
    (hp : 2 ≤ p.smallestPart) :
    lhsG t q (geTwoTupleEquiv.symm ⟨m, ⟨p, hp⟩⟩) =
      (t ^ (p.largestPart + p.parts.card - p.numDistinctParts - 1) *
        (t - 1) ^ (p.numDistinctParts - 1)) * q ^ (m + 1) := by
  have hle : 2 ≤ p.largestPart := hp.trans (Nat.Partition.smallestPart_le_largestPart p)
  set L := p.largestPart - 2; have hL : p.largestPart = L + 2 := by omega
  have hpL : 1 ≤ partMult p (L + 2) := partMult_pos_iff.mpr
    (hL ▸ Nat.Partition.largestPart_mem_parts (Nat.succ_pos m) p)
  have hsum_card := sum_fin_partMult_ge2 p hp (by omega : p.largestPart ≤ (L + 1) + 1)
  have hsum_wt := sum_fin_mul_partMult_ge2 p hp (by omega : p.largestPart ≤ (L + 1) + 1)
  let u : Fin (L + 1) → ℕ := fun i ↦ if partMult p (i.1 + 2) ≠ 0 then 1 else 0
  have hu_sum : (∑ i : Fin (L + 1), u i) = p.numDistinctParts := by
    rw [Nat.Partition.numDistinctParts_def]; dsimp only [u]; rw [← Finset.card_filter]
    refine Finset.card_bij (fun (i : Fin (L + 1)) _ ↦ i.1 + 2)
      (fun i hi ↦ Multiset.mem_toFinset.mpr
        (partMult_pos_iff.mp (Nat.pos_of_ne_zero (Finset.mem_filter.mp hi).2)))
      (fun _ _ _ _ h ↦ Fin.ext (by omega)) fun a ha ↦ ?_
    have ham := Multiset.mem_toFinset.mp ha
    have := hp.trans (Nat.Partition.smallestPart_le_of_mem ham)
    have := hL ▸ Nat.Partition.le_largestPart_of_mem ham
    exact ⟨⟨a - 2, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      dsimp; rw [show a - 2 + 2 = a by omega]; exact (partMult_pos_iff.mpr ham).ne'⟩,
      by dsimp; omega⟩
  have hle1 (i : Fin (L + 1)) : u i ≤ 1 := by dsimp [u]; split_ifs <;> omega
  have hd_pos := Nat.Partition.numDistinctParts_pos (Nat.succ_pos m) p
  have hd_le : p.numDistinctParts ≤ L + 1 :=
    hu_sum ▸ (Finset.sum_le_sum fun i _ ↦ hle1 i).trans_eq (by simp)
  change ∏ i : Fin (L + 1), lhsTerm t q L i
      (if i = Fin.last L then partMult p (i.1 + 2) - 1 else partMult p (i.1 + 2)) = _
  have hfac i : lhsTerm t q L i
        (if i = Fin.last L then partMult p (i.1 + 2) - 1 else partMult p (i.1 + 2)) =
      (t ^ (partMult p (i.1 + 2) + (1 - u i)) *
        (t - 1) ^ (if i = Fin.last L then 0 else u i)) *
        q ^ ((i.1 + 2) * partMult p (i.1 + 2)) := by
    by_cases hi : i = Fin.last L
    · subst hi; dsimp only [lhsTerm, u]
      simp only [↓reduceIte, Fin.val_last, Nat.sub_add_cancel hpL, pow_zero, mul_one]
      rw [ite_eq_left_iff.mpr fun h ↦ by omega, Nat.sub_self, add_zero]
    · dsimp only [lhsTerm, u]; simp only [hi, ↓reduceIte]
      by_cases hpm : partMult p (i.1 + 2) = 0
      · simp only [hpm, ↓reduceIte, ne_eq, not_true_eq_false, Nat.sub_zero, zero_add, pow_one,
          pow_zero, mul_one, mul_zero]
      · simp only [hpm, ↓reduceIte, ne_eq, not_false_eq_true, Nat.sub_self, add_zero, pow_one]
  rw [Finset.prod_congr rfl fun i _ ↦ hfac i, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, hsum_wt]
  have ht_exp : (∑ i : Fin (L + 1), (partMult p (i.1 + 2) + (1 - u i))) =
      p.largestPart + p.parts.card - p.numDistinctParts - 1 := by
    have hsum1 : (∑ i : Fin (L + 1), (1 - u i)) + ∑ i : Fin (L + 1), u i = L + 1 :=
      (Finset.sum_add_distrib.symm.trans
        (Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hle1 i))).trans (by simp)
    rw [Finset.sum_add_distrib, hsum_card]; omega
  have ht1_exp :
      (∑ i : Fin (L + 1), if i = Fin.last L then 0 else u i) = p.numDistinctParts - 1 := by
    have hlast : u (Fin.last L) = 1 := by
      dsimp only [u]; rw [Fin.val_last]; exact ite_eq_left_iff.mpr fun h ↦ by omega
    rw [Fin.sum_univ_castSucc, ← hu_sum, Fin.sum_univ_castSucc]
    simp only [Fin.castSucc_ne_last, ↓reduceIte, hlast]; omega
  rw [ht_exp, ht1_exp]

private def twoOnePartition (n k : ℕ) (hk2 : 2 * k ≤ n) : n.Partition where
  parts := Multiset.replicate k 2 + Multiset.replicate (n - 2 * k) 1
  parts_pos := fun {a} ha ↦ by
    simp only [Multiset.mem_add, Multiset.mem_replicate] at ha
    rcases ha with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  parts_sum := by simp; omega

private lemma largestPart_eq_two_info {n : ℕ} {p : n.Partition} (hL2 : p.largestPart = 2) :
    1 ≤ partMult p 2 ∧ partMult p 1 + 2 * partMult p 2 = n ∧
      partMult p 1 + partMult p 2 = p.parts.card := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; simp at hL2
  have hc := sum_partMult_Icc p hL2.le; have hw := sum_mul_partMult_Icc p hL2.le
  rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)] at hc hw
  exact ⟨partMult_pos_iff.mpr (hL2 ▸ Nat.Partition.largestPart_mem_parts hn p), by omega, by omega⟩

private lemma largestPart_eq_two_bij (n : ℕ) (t : ℂ) :
    (∑ p : n.Partition, if p.largestPart = 2 then t ^ p.parts.card else 0) =
      ∑ k ∈ Finset.range (n / 2), t ^ (n - (k + 1)) := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun p _ ↦ partMult p 2 - 1) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h2 ↦ ?_)
    (fun k hk ↦ ?_) (fun p hp ↦ ?_)
  · obtain ⟨_, hw, _⟩ := largestPart_eq_two_info (Finset.mem_filter.mp hp).2
    exact Finset.mem_range.mpr (by omega)
  · have hL1 := (Finset.mem_filter.mp hp₁).2; have hL2 := (Finset.mem_filter.mp hp₂).2
    obtain ⟨_, _, _⟩ := largestPart_eq_two_info hL1
    obtain ⟨_, _, _⟩ := largestPart_eq_two_info hL2
    refine ext_partMult fun k hk ↦ ?_
    rcases Nat.lt_trichotomy k 2 with hk2 | rfl | hk2
    · cases (by omega : k = 1); omega
    · omega
    · rw [partMult_eq_zero_of_gt_largestPart (by omega),
        partMult_eq_zero_of_gt_largestPart (by omega)]
  · rw [Finset.mem_range] at hk
    refine ⟨twoOnePartition n (k + 1) (by omega), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [Nat.Partition.largestPart_eq_iff (by norm_num)]
      refine ⟨Multiset.mem_add.mpr (Or.inl (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)),
        fun a ha ↦ ?_⟩
      simp only [twoOnePartition, Multiset.mem_add, Multiset.mem_replicate] at ha
      rcases ha with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
    · simp [twoOnePartition, partMult_apply, Multiset.count_replicate]
  · obtain ⟨_, _, _⟩ := largestPart_eq_two_info (Finset.mem_filter.mp hp).2
    rw [show p.parts.card = n - (partMult p 2 - 1 + 1) by omega]

private lemma rhs1_tsum_eq {t q : ℂ} (ht : ‖t‖ ≤ 1 / 2) (hq : ‖q‖ < 1) :
    t * q ^ 2 / ((1 - t * q) * (1 - t * q ^ 2)) =
      ∑' m : ℕ, (∑ p : (m + 1).Partition,
        if p.largestPart = 2 then t ^ p.parts.card else 0) * q ^ (m + 1) := by
  have htq1 := norm_mul_qpow_lt_one ht hq 1; simp only [pow_one] at htq1
  have htq2 := norm_mul_qpow_lt_one ht hq 2
  have hS1 : Summable fun a : ℕ ↦ ‖(t * q) ^ a‖ := by
    simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) htq1
  have hS2 : Summable fun b : ℕ ↦ ‖(t * q ^ 2) * (t * q ^ 2) ^ b‖ := by
    simpa [norm_mul, norm_pow] using
      (summable_geometric_of_lt_one (norm_nonneg _) htq2).mul_left (‖t‖ * ‖q‖ ^ 2)
  have hprod_eq : t * q ^ 2 / ((1 - t * q) * (1 - t * q ^ 2)) =
      ∑' x : ℕ × ℕ, t ^ (x.1 + x.2 + 1) * q ^ (x.1 + 2 * (x.2 + 1)) := by
    have hmul := tsum_mul_tsum_of_summable_norm hS1 hS2
    rw [tsum_geometric_of_norm_lt_one htq1, tsum_mul_left (a := t * q ^ 2),
      tsum_geometric_of_norm_lt_one htq2] at hmul
    rw [show t * q ^ 2 / ((1 - t * q) * (1 - t * q ^ 2)) =
        (1 - t * q)⁻¹ * (t * q ^ 2 * (1 - t * q ^ 2)⁻¹) by rw [div_eq_mul_inv, mul_inv]; ring, hmul]
    exact tsum_congr fun x ↦ by rw [mul_pow, mul_pow, ← pow_mul]; simp [pow_add]; ring
  let e : ℕ × ℕ ≃ Σ m : ℕ, Fin ((m + 1) / 2) :=
    { toFun := fun x ↦ ⟨x.1 + 2 * (x.2 + 1) - 1, ⟨x.2, by omega⟩⟩
      invFun := fun y ↦ (y.1 + 1 - 2 * (y.2.1 + 1), y.2.1)
      left_inv := fun x ↦ Prod.ext (by dsimp; omega) rfl
      right_inv := fun ⟨m, j⟩ ↦
        Sigma.ext (by dsimp; omega) ((Fin.heq_ext_iff (by dsimp; omega)).mpr rfl) }
  have hS_prod : Summable fun x : ℕ × ℕ ↦ t ^ (x.1 + x.2 + 1) * q ^ (x.1 + 2 * (x.2 + 1)) :=
    (summable_mul_of_summable_norm hS1 hS2).congr fun x ↦ by
      rw [mul_pow, mul_pow, ← pow_mul]; simp [pow_add]; ring
  have hsig := (e.symm.summable_iff.mpr hS_prod).tsum_sigma' (fun _ ↦ Summable.of_finite)
  dsimp only [Function.comp_def] at hsig
  rw [hprod_eq, (Equiv.tsum_eq e.symm fun x : ℕ × ℕ ↦
      t ^ (x.1 + x.2 + 1) * q ^ (x.1 + 2 * (x.2 + 1))).symm, hsig]
  refine tsum_congr fun m ↦ ?_
  rw [tsum_fintype, largestPart_eq_two_bij (m + 1) t, Finset.sum_mul,
    ← Fin.sum_univ_eq_sum_range (fun k ↦ t ^ ((m + 1) - (k + 1)) * q ^ (m + 1))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; have hk := k.isLt; dsimp [e]
  rw [show m + 1 - 2 * (k.1 + 1) + k.1 + 1 = m + 1 - (k.1 + 1) by omega,
    show m + 1 - 2 * (k.1 + 1) + 2 * (k.1 + 1) = m + 1 by omega]

private lemma sum_subtype_eq_sum_ite {α M : Type*} [Fintype α] [AddCommMonoid M]
    (P : α → Prop) [DecidablePred P] (f : α → M) :
    (∑ a : {a : α // P a}, f a.1) = ∑ a : α, if P a then f a else 0 := by
  rw [← Finset.sum_filter]
  exact Finset.sum_bij (fun a _ ↦ a.1) (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun a ha ↦ ⟨⟨a, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, rfl⟩) fun _ _ ↦ rfl

private lemma sum_interval_two_eq_subtype {M : Type*} [AddCommMonoid M] (n : ℕ)
    (f : n.Partition → M) :
    (∑ a : {p : n.Partition // p ∈ intervalPartitions n ∧ p.smallestPart = 2 ∧ 3 ≤ p.largestPart},
        f a.1) =
      ∑ p ∈ (intervalPartitions n).filter
          (fun p ↦ p.smallestPart = 2 ∧ 3 ≤ p.largestPart), f p := by
  rw [sum_subtype_eq_sum_ite _ f, ← Finset.sum_filter]
  congr 1; ext p; simp

private noncomputable def rhsTerm (t q : ℂ) (L : ℕ) (i : Fin (L + 2)) (k : ℕ) : ℂ :=
  (if i.1 = L then (k : ℂ) + 1 else 1) * t ^ (k + 1) * q ^ ((i.1 + 2) * (k + 1))

private noncomputable def rhsG (t q : ℂ) (x : Σ L : ℕ, (Fin (L + 2) → ℕ)) : ℂ :=
  (-1 : ℂ) ^ (x.1 + 3) * ∏ i : Fin (x.1 + 2), rhsTerm t q x.1 i (x.2 i)

private noncomputable def intervalTwoTupleEquiv :
    (Σ L : ℕ, (Fin (L + 2) → ℕ)) ≃
      (Σ m : ℕ, {p : (m + 1).Partition //
        p ∈ intervalPartitions (m + 1) ∧ p.smallestPart = 2 ∧ 3 ≤ p.largestPart}) where
  toFun t :=
    let z := tupleZeroToPartition (fun i ↦ t.2 i + 1) (Nat.succ_pos _)
    have hmem j (hj2 : 2 ≤ j) (hjL : j ≤ t.1 + 3) : j ∈ z.2.1.parts := partMult_pos_iff.mp (by
      have h := partMult_tupleZeroToPartition (fun i ↦ t.2 i + 1) (Nat.succ_pos _) ⟨j - 2, by omega⟩
      change partMult z.2.1 (j - 2 + 2) = _ at h
      rw [show j - 2 + 2 = j by omega] at h; omega)
    have h2 : z.2.1.smallestPart = 2 :=
      le_antisymm (Nat.Partition.smallestPart_le_of_mem (hmem 2 le_rfl (by omega))) z.2.2.2
    ⟨z.1, ⟨z.2.1, mem_intervalPartitions.mpr (isIntervalPartition_iff.mpr fun j hj1 hj2 ↦
      hmem j (h2 ▸ hj1) (z.2.2.1 ▸ hj2)), h2, by rw [z.2.2.1]; omega⟩⟩
  invFun y := ⟨y.2.1.largestPart - 3, fun i ↦ partMult y.2.1 (i.1 + 2) - 1⟩
  left_inv t := by
    rcases t with ⟨L, k⟩; dsimp only
    have hL : (tupleZeroToPartition (fun i ↦ k i + 1) (Nat.succ_pos _)).2.1.largestPart - 3 = L :=
      by rw [(tupleZeroToPartition _ _).2.2.1]; omega
    refine sigma_fun_ext hL fun i hi ↦ ?_
    have hpm := partMult_tupleZeroToPartition (fun i ↦ k i + 1) (Nat.succ_pos _) ⟨i, hL ▸ hi⟩
    dsimp only at hpm ⊢; rw [hpm]; omega
  right_inv y := by
    rcases y with ⟨m, ⟨p, hint, hs2, hL3⟩⟩; refine sigma_subtype_ext ?_; dsimp only
    exact eq_tupleZeroToPartition_parts (d := p.largestPart - 3 + 1) (by omega) (by omega) (by simp)
      fun i ↦ Nat.sub_add_cancel (partMult_pos_iff.mpr
        ((isIntervalPartition_iff.mp (mem_intervalPartitions.mp hint))
          (i.1 + 2) (by omega) (by omega)))

private lemma rhsTerm_summable_norm {t q : ℂ} (ht : ‖t‖ ≤ 1 / 2) (hq : ‖q‖ < 1)
    (L : ℕ) (i : Fin (L + 2)) : Summable fun k : ℕ ↦ ‖rhsTerm t q L i k‖ := by
  have hx := norm_mul_qpow_lt_one ht hq (i.1 + 2)
  refine ((summable_succ_mul_pow_norm hx).mul_left ‖t * q ^ (i.1 + 2)‖).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  rw [show rhsTerm t q L i k = (t * q ^ (i.1 + 2)) *
      ((if i.1 = L then (k : ℂ) + 1 else 1) * (t * q ^ (i.1 + 2)) ^ k) by
    dsimp only [rhsTerm]; rw [mul_pow, ← pow_mul, pow_succ', pow_succ']; ring]
  simp only [norm_mul, norm_pow]; gcongr; split_ifs
  · rfl
  · have hcast : (k : ℂ) + 1 = ((k + 1 : ℕ) : ℂ) := by norm_cast
    rw [hcast, Complex.norm_natCast]
    exact_mod_cast Nat.succ_pos k

private lemma rhsTerm_tsum {t q : ℂ} (ht : ‖t‖ ≤ 1 / 2) (hq : ‖q‖ < 1)
    (L : ℕ) (i : Fin (L + 2)) :
    (∑' k : ℕ, rhsTerm t q L i k) =
      t * q ^ (i.1 + 2) /
        (if i.1 = L then (1 - t * q ^ (i.1 + 2)) ^ 2 else 1 - t * q ^ (i.1 + 2)) := by
  have hx := norm_mul_qpow_lt_one ht hq (i.1 + 2)
  split_ifs with hi
  · rw [show (fun k : ℕ ↦ rhsTerm t q L i k) =
        fun k : ℕ ↦ (t * q ^ (i.1 + 2)) * (((k : ℂ) + 1) * (t * q ^ (i.1 + 2)) ^ k) from
          funext fun k ↦ by
            dsimp only [rhsTerm]; simp only [hi, ↓reduceIte]
            rw [mul_pow, ← pow_mul, pow_succ', pow_succ']; ring,
      tsum_mul_left, tsum_succ_mul_pow hx, inv_pow, div_eq_mul_inv]
  · rw [show (fun k : ℕ ↦ rhsTerm t q L i k) =
        fun k : ℕ ↦ (t * q ^ (i.1 + 2)) * (t * q ^ (i.1 + 2)) ^ k from funext fun k ↦ by
          dsimp only [rhsTerm]; simp only [hi, ↓reduceIte, one_mul]
          rw [mul_pow, ← pow_mul, pow_succ', pow_succ']; ring,
      tsum_mul_left, tsum_geometric_of_norm_lt_one hx, div_eq_mul_inv]

private lemma rhs_L_zero {t q : ℂ} (ht : ‖t‖ ≤ 1 / 2) (hq : ‖q‖ < 1) :
    -(t * q ^ 2) * (t * q ^ 3) / ((1 - t * q ^ 2) ^ 2 * (1 - t * q ^ 3)) =
      ∑' k : Fin 2 → ℕ, rhsG t q ⟨0, k⟩ := by
  dsimp only [rhsG]
  rw [tsum_mul_left, ← TauCeti.prod_tsum_of_summable_norm (rhsTerm_summable_norm ht hq 0),
    Fin.prod_univ_two, rhsTerm_tsum ht hq 0 0, rhsTerm_tsum ht hq 0 1]
  simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
  rw [div_mul_div_comm, show (-1 : ℂ) ^ (0 + 3) = -1 by norm_num]; ring

private lemma rhs_L_succ {t q : ℂ} (ht : ‖t‖ ≤ 1 / 2) (hq : ‖q‖ < 1) (m : ℕ) :
    (-1 : ℂ) ^ (m + 2) * t ^ (m + 3) * q ^ (2 * (m + 3) + (m + 2) * (m + 3) / 2) /
        (TauCeti.qPochhammer (t * q ^ 2) q (m + 2) *
          (1 - t * q ^ (m + 3)) * (1 - t * q ^ (m + 4))) =
      ∑' k : Fin (m + 3) → ℕ, rhsG t q ⟨m + 1, k⟩ := by
  dsimp only [rhsG]
  rw [tsum_mul_left, ← TauCeti.prod_tsum_of_summable_norm (rhsTerm_summable_norm ht hq (m + 1)),
    Finset.prod_congr rfl fun i _ ↦ rhsTerm_tsum ht hq (m + 1) i, Finset.prod_div_distrib,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_pow_eq_pow_sum]
  have hqsum : (∑ i : Fin (m + 3), (i.1 + 2)) = 2 * (m + 3) + (m + 2) * (m + 3) / 2 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ j) (m + 3), Finset.sum_range_id,
      show m + 3 - 1 = m + 2 by omega, mul_comm (m + 3) (m + 2), mul_comm (m + 3) 2, add_comm]
  have hden : (∏ i : Fin (m + 3),
      if i.1 = m + 1 then (1 - t * q ^ (i.1 + 2)) ^ 2 else 1 - t * q ^ (i.1 + 2)) =
      TauCeti.qPochhammer (t * q ^ 2) q (m + 2) *
        (1 - t * q ^ (m + 3)) * (1 - t * q ^ (m + 4)) := by
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, show m + 2 ≠ m + 1 by omega, ↓reduceIte]
    have hprod : (∏ i : Fin (m + 1), if i.1 = m + 1 then (1 - t * q ^ (i.1 + 2)) ^ 2 else
        1 - t * q ^ (i.1 + 2)) = TauCeti.qPochhammer (t * q ^ 2) q (m + 1) := by
      rw [TauCeti.qPochhammer_def, Fin.prod_univ_eq_prod_range
        (fun k ↦ if k = m + 1 then (1 - t * q ^ (k + 2)) ^ 2 else 1 - t * q ^ (k + 2)) (m + 1)]
      exact Finset.prod_congr rfl fun j hj ↦ by
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by have := Finset.mem_range.mp hj; omega)]; ring
    rw [hprod, TauCeti.qPochhammer_succ (t * q ^ 2) q (m + 1),
      show t * q ^ 2 * q ^ (m + 1) = t * q ^ (m + 3) by ring]; ring
  rw [hqsum, hden, show (-1 : ℂ) ^ (m + 1 + 3) = (-1 : ℂ) ^ (m + 2) by
    rw [show m + 1 + 3 = m + 2 + 2 by omega, pow_add]; norm_num]; ring

private lemma rhsG_summable {t q : ℂ} (ht : ‖t‖ ≤ 1 / 2) (hq : ‖q‖ ≤ 1 / 3) :
    Summable (rhsG t q) := by
  have hq1 : ‖q‖ < 1 := hq.trans_lt (by norm_num)
  refine summable_sigma_prod_add (fun L ↦ (-1 : ℂ) ^ (L + 3)) (rhsTerm t q) hq1
    (fun L ↦ by simp) (rhsTerm_summable_norm ht hq1) fun L ↦ ?_
  refine (Finset.prod_le_prod₀ (fun _ _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun i _ ↦
    (?_ : (∑' k : ℕ, ‖rhsTerm t q L i k‖) ≤ if i = Fin.last (L + 1) then ‖q‖ ^ L else 1)).trans_eq
    (by rw [Fin.prod_univ_castSucc]; simp)
  set x : ℝ := ‖t * q ^ (i.1 + 2)‖
  have hx_le : x ≤ 1 / 18 := by
    dsimp only [x]; rw [norm_mul, norm_pow]
    have hq2 : ‖q‖ ^ (i.1 + 2) ≤ (1 / 3 : ℝ) ^ 2 :=
      (pow_le_pow_of_le_one (norm_nonneg q) hq1.le (by omega)).trans
        (pow_le_pow_left₀ (norm_nonneg q) hq 2)
    nlinarith [norm_nonneg t, pow_nonneg (norm_nonneg q) (i.1 + 2)]
  have hx_norm : ‖x‖ < 1 := by
    rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hx_le.trans_lt (by norm_num)
  have hinv : (1 - x)⁻¹ ≤ 18 / 17 := by
    simpa [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 17 / 18) (by linarith)
  have hS := rhsTerm_summable_norm ht hq1 L i
  by_cases hi : i = Fin.last (L + 1)
  · subst hi; simp only [↓reduceIte]
    have hpt k : ‖rhsTerm t q L (Fin.last (L + 1)) k‖ = x * x ^ k := by
      simp only [rhsTerm, Fin.val_last, show L + 1 ≠ L by omega, ↓reduceIte, one_mul,
        norm_mul, norm_pow, x, pow_succ']; ring
    simp_rw [hpt, tsum_mul_left, tsum_geometric_of_norm_lt_one hx_norm]
    have hq3 : ‖q‖ ^ (L + 3) ≤ ‖q‖ ^ L := by
      rw [pow_add]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg q) hq1.le)
    have hxL : x ≤ (1 / 2) * ‖q‖ ^ L := by
      dsimp only [x]; rw [norm_mul, norm_pow, Fin.val_last, show L + 1 + 2 = L + 3 by omega]
      exact (mul_le_mul ht hq3 (by positivity) (by norm_num)).trans_eq (by ring)
    nlinarith [inv_nonneg.mpr (by linarith : 0 ≤ 1 - x), pow_nonneg (norm_nonneg q) L]
  · simp only [hi, ↓reduceIte]
    have hpt k : ‖rhsTerm t q L i k‖ ≤ x * (((k : ℝ) + 1) * x ^ k) := by
      have hterm : ‖rhsTerm t q L i k‖ = x * (‖if i.1 = L then (k : ℂ) + 1 else 1‖ * x ^ k) := by
        simp only [rhsTerm, x, norm_mul, norm_pow, pow_succ', mul_pow, ← pow_mul]; ring
      have hc : ‖if i.1 = L then (k : ℂ) + 1 else 1‖ ≤ (k : ℝ) + 1 := by
        split_ifs
        · have hcast : (k : ℂ) + 1 = ((k + 1 : ℕ) : ℂ) := by norm_cast
          rw [hcast, Complex.norm_natCast]
          push_cast; rfl
        · rw [norm_one]; exact le_add_of_nonneg_left (Nat.cast_nonneg k)
      exact hterm.le.trans (by gcongr)
    refine (hS.tsum_le_tsum hpt
      (((summable_succ_mul_pow_norm hx_norm).of_norm).mul_left x)).trans ?_
    rw [tsum_mul_left, tsum_succ_mul_pow hx_norm]
    exact (mul_le_mul hx_le (pow_le_pow_left₀ (inv_nonneg.mpr (by linarith)) hinv 2)
      (by positivity) (by norm_num)).trans (by norm_num)

private lemma rhsG_partition_term (t q : ℂ) {m : ℕ} (p : (m + 1).Partition)
    (hp : p ∈ intervalPartitions (m + 1) ∧ p.smallestPart = 2 ∧ 3 ≤ p.largestPart) :
    rhsG t q (intervalTwoTupleEquiv.symm ⟨m, ⟨p, hp⟩⟩) =
      ((-1 : ℂ) ^ p.largestPart * t ^ p.parts.card * (partMult p (p.largestPart - 1) : ℂ)) *
        q ^ (m + 1) := by
  set L := p.largestPart - 3; have hL : p.largestPart = L + 3 := by omega
  have hmem (i : Fin (L + 2)) : 1 ≤ partMult p (i.1 + 2) := partMult_pos_iff.mpr
    ((isIntervalPartition_iff.mp (mem_intervalPartitions.mp hp.1)) (i.1 + 2) (by omega) (by omega))
  have hsum_card := sum_fin_partMult_ge2 p (by omega) (by omega : p.largestPart ≤ (L + 2) + 1)
  have hsum_wt := sum_fin_mul_partMult_ge2 p (by omega) (by omega : p.largestPart ≤ (L + 2) + 1)
  change (-1 : ℂ) ^ (L + 3) * ∏ i : Fin (L + 2), rhsTerm t q L i (partMult p (i.1 + 2) - 1) = _
  have hfac i : rhsTerm t q L i (partMult p (i.1 + 2) - 1) =
      (if i.1 = L then (partMult p (L + 2) : ℂ) else 1) * t ^ partMult p (i.1 + 2) *
        q ^ ((i.1 + 2) * partMult p (i.1 + 2)) := by
    dsimp only [rhsTerm]; rw [Nat.sub_add_cancel (hmem i)]; split_ifs with hi
    · have hpi : ((partMult p (L + 2) - 1 : ℕ) : ℂ) + 1 = (partMult p (L + 2) : ℂ) := by
        exact_mod_cast Nat.sub_add_cancel (hi ▸ hmem i)
      rw [hi, hpi]
    · rfl
  rw [Finset.prod_congr rfl fun i _ ↦ hfac i, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, hsum_card, hsum_wt,
    Finset.prod_eq_single (Fin.castSucc (Fin.last L)) (fun i _ hi ↦ by
      rw [ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by simpa using h)) hi])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [Fin.val_castSucc, Fin.val_last, ↓reduceIte, show L + 2 = p.largestPart - 1 by omega]
  rw [hL]; ring

private lemma rhs23_tsum_eq {t q : ℂ} (ht : ‖t‖ ≤ 1 / 2) (hq : ‖q‖ ≤ 1 / 3) :
    -(t * q ^ 2) * (t * q ^ 3) / ((1 - t * q ^ 2) ^ 2 * (1 - t * q ^ 3)) +
        ∑' m : ℕ, (-1 : ℂ) ^ (m + 2) * t ^ (m + 3) *
            q ^ (2 * (m + 3) + (m + 2) * (m + 3) / 2) /
          (TauCeti.qPochhammer (t * q ^ 2) q (m + 2) *
            (1 - t * q ^ (m + 3)) * (1 - t * q ^ (m + 4))) =
      ∑' m : ℕ, (∑ p ∈ (intervalPartitions (m + 1)).filter
          (fun p ↦ p.smallestPart = 2 ∧ 3 ≤ p.largestPart),
          (-1 : ℂ) ^ p.largestPart * t ^ p.parts.card * (partMult p (p.largestPart - 1) : ℂ)) *
        q ^ (m + 1) := by
  have hq1 : ‖q‖ < 1 := hq.trans_lt (by norm_num)
  have hG := rhsG_summable ht hq
  have hL_sum : Summable fun L : ℕ ↦ ∑' k : Fin (L + 2) → ℕ, rhsG t q ⟨L, k⟩ :=
    hG.sigma' (fun _ ↦ hG.comp_injective sigma_mk_injective)
  rw [rhs_L_zero ht hq1, tsum_congr (rhs_L_succ ht hq1), ← hL_sum.tsum_eq_zero_add,
    tsum_sigma_reindex intervalTwoTupleEquiv (rhsG t q)
      (fun _ a ↦ (-1 : ℂ) ^ a.1.largestPart * t ^ a.1.parts.card *
        (partMult a.1 (a.1.largestPart - 1) : ℂ)) hG (fun _ a ↦ rhsG_partition_term t q a.1 a.2)]
  exact tsum_congr fun m ↦ congrArg (· * q ^ (m + 1)) (sum_interval_two_eq_subtype (m + 1)
    (fun p ↦ (-1 : ℂ) ^ p.largestPart * t ^ p.parts.card * (partMult p (p.largestPart - 1) : ℂ)))

private lemma proposition_6_2_of_norm_le {m : ℕ} {s : ℂ} (hs : ‖s‖ ≤ 1 / 2) (hs0 : s ≠ 0) :
    (∑ p : (m + 1).Partition, if 2 ≤ p.smallestPart then
        s ^ (p.largestPart + p.parts.card - p.numDistinctParts - 1) *
          (s - 1) ^ (p.numDistinctParts - 1) else 0) =
      (∑ p : (m + 1).Partition, if p.largestPart = 2 then s ^ p.parts.card else 0) +
        ∑ p ∈ (intervalPartitions (m + 1)).filter
            (fun p ↦ p.smallestPart = 2 ∧ 3 ≤ p.largestPart),
          (-1 : ℂ) ^ p.largestPart * s ^ p.parts.card * (partMult p (p.largestPart - 1) : ℂ) := by
  let C₁ : ∀ k, {p : (k + 1).Partition // 2 ≤ p.smallestPart} → ℂ := fun _ p ↦
    s ^ (p.1.largestPart + p.1.parts.card - p.1.numDistinctParts - 1) *
      (s - 1) ^ (p.1.numDistinctParts - 1)
  let C₂ : ∀ k, {p : (k + 1).Partition //
      p ∈ intervalPartitions (k + 1) ∧ p.smallestPart = 2 ∧ 3 ≤ p.largestPart} → ℂ := fun _ p ↦
    (-1 : ℂ) ^ p.1.largestPart * s ^ p.1.parts.card * (partMult p.1 (p.1.largestPart - 1) : ℂ)
  let A : ℕ → ℂ := fun k ↦ if k = 0 then 0 else
    ∑ p : k.Partition, if 2 ≤ p.smallestPart then
      s ^ (p.largestPart + p.parts.card - p.numDistinctParts - 1) *
        (s - 1) ^ (p.numDistinctParts - 1)
    else 0
  let B₁ : ℕ → ℂ := fun k ↦ if k = 0 then 0 else
    ∑ p : k.Partition, if p.largestPart = 2 then s ^ p.parts.card else 0
  let B₂ : ℕ → ℂ := fun k ↦ if k = 0 then 0 else
    ∑ p ∈ (intervalPartitions k).filter (fun p ↦ p.smallestPart = 2 ∧ 3 ≤ p.largestPart),
      (-1 : ℂ) ^ p.largestPart * s ^ p.parts.card * (partMult p (p.largestPart - 1) : ℂ)
  have hCA (k : ℕ) : A (k + 1) = ∑ a : {p : (k + 1).Partition // 2 ≤ p.smallestPart}, C₁ k a := by
    simp only [A, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    exact (sum_subtype_eq_sum_ite (fun p : (k + 1).Partition ↦ 2 ≤ p.smallestPart) _).symm
  have hCB2 (k : ℕ) : B₂ (k + 1) = ∑ a : {p : (k + 1).Partition //
      p ∈ intervalPartitions (k + 1) ∧ p.smallestPart = 2 ∧ 3 ≤ p.largestPart}, C₂ k a := by
    simp only [B₂, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    exact (sum_interval_two_eq_subtype (k + 1) (fun p ↦ (-1 : ℂ) ^ p.largestPart *
      s ^ p.parts.card * (partMult p (p.largestPart - 1) : ℂ))).symm
  have hA := coeff_summable_of_sigma geTwoTupleEquiv (lhsG s (1 / 3)) C₁ A
    (lhsG_summable hs (by norm_num)) (fun _ a ↦ lhsG_partition_term s (1 / 3) a.1 a.2) hCA
  have hB2 := coeff_summable_of_sigma intervalTwoTupleEquiv (rhsG s (1 / 3)) C₂ B₂
    (rhsG_summable hs (by norm_num)) (fun _ a ↦ rhsG_partition_term s (1 / 3) a.1 a.2) hCB2
  have hB1 : Summable fun k : ℕ ↦ ‖B₁ k‖ * (1 / 3 : ℝ) ^ k := by
    rw [← summable_nat_add_iff 1]
    have hS : Summable fun k : ℕ ↦ ((k : ℝ) + 1) * (1 / 3 : ℝ) ^ (k + 1) :=
      ((summable_succ_mul_pow_norm (𝕜 := ℝ) (x := 1 / 3) (by norm_num)).of_norm.mul_right
        (1 / 3 : ℝ)).congr fun k ↦ by rw [pow_succ']; ring
    refine hS.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦
      mul_le_mul_of_nonneg_right ?_ (by positivity)
    simp only [B₁, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      largestPart_eq_two_bij (k + 1) s]
    refine (norm_sum_le _ _).trans
      ((Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun j _ ↦ ?_).trans ?_)
    · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg s) (hs.trans (by norm_num))
    · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      exact_mod_cast (Nat.div_le_self (k + 1) 2).trans_eq (by omega)
  have hB : Summable fun k : ℕ ↦ ‖B₁ k + B₂ k‖ * (1 / 3 : ℝ) ^ k :=
    (hB1.add hB2).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ by
      nlinarith [norm_add_le (B₁ k) (B₂ k), pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3) k]
  have hcoef := eq_of_tsum_succ_eq_on_Ioo (A := A) (B := fun k ↦ B₁ k + B₂ k)
    (by simp [A]) (by simp [B₁, B₂]) hA hB (fun q hq_norm hq_lt1 ↦ ?_) (m + 1)
  · simpa only [A, B₁, B₂, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] using hcoef
  · have hL := reindexed_tsum_eq geTwoTupleEquiv C₁ (lhsG_summable hs hq_norm)
      (lhs_L_eq hs hq_lt1) (fun _ a ↦ lhsG_partition_term s (q : ℂ) a.1 a.2)
    simp_rw [← hCA] at hL
    have hSq {F : ℕ → ℂ} (hF : Summable fun k : ℕ ↦ ‖F k‖ * (1 / 3 : ℝ) ^ k) :
        Summable fun k : ℕ ↦ F (k + 1) * (q : ℂ) ^ (k + 1) :=
      ((summable_nat_add_iff 1).mpr hF).of_norm_bounded fun k ↦ by
        rw [norm_mul, norm_pow, Complex.norm_real]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg q)
          (by simpa [Complex.norm_real] using hq_norm) (k + 1)) (norm_nonneg _)
    have hR := congrArg₂ (· + ·) (rhs1_tsum_eq hs hq_lt1) (rhs23_tsum_eq hs hq_norm)
    simp only [show ∀ k,
        (∑ p : (k + 1).Partition, if p.largestPart = 2 then s ^ p.parts.card else 0) =
          B₁ (k + 1) from fun k ↦ by simp [B₁],
      show ∀ k, (∑ p ∈ (intervalPartitions (k + 1)).filter
        (fun p ↦ p.smallestPart = 2 ∧ 3 ≤ p.largestPart),
        (-1 : ℂ) ^ p.largestPart * s ^ p.parts.card * (partMult p (p.largestPart - 1) : ℂ)) =
        B₂ (k + 1) from fun k ↦ by simp [B₂]] at hR
    rw [← (hSq hB1).tsum_add (hSq hB2)] at hR; simp_rw [← add_mul] at hR
    have hsq : ‖s * (q : ℂ)‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_mul hs hq_norm (norm_nonneg _) (by norm_num)).trans_lt (by norm_num)
    rw [← hL, ← hR]; exact (dixit_maji_c_zero_split hq_lt1 hsq hs0).trans (by ring)

/-- **Proposition 6.2 (polynomial form)**: Identity `(6.8)` cleared of `t⁻¹` powers, valid for
all `t : ℂ` and `n : ℕ`. -/
theorem proposition_6_2_poly {n : ℕ} (t : ℂ) :
    (∑ p : n.Partition, if 2 ≤ p.smallestPart then
        t ^ (p.largestPart + p.parts.card - p.numDistinctParts - 1) *
          (t - 1) ^ (p.numDistinctParts - 1) else 0) =
      (∑ p : n.Partition, if p.largestPart = 2 then t ^ p.parts.card else 0) +
        ∑ p ∈ (intervalPartitions n).filter (fun p ↦ p.smallestPart = 2 ∧ 3 ≤ p.largestPart),
          (-1 : ℂ) ^ p.largestPart * t ^ p.parts.card * (partMult p (p.largestPart - 1) : ℂ) := by
  rcases n with _ | m
  · simp [Nat.Partition.smallestPart_zero, Nat.Partition.largestPart_zero]
  let P : Polynomial ℂ := ∑ p ∈ Finset.univ.filter (fun p : (m + 1).Partition ↦ 2 ≤ p.smallestPart),
    Polynomial.X ^ (p.largestPart + p.parts.card - p.numDistinctParts - 1) *
      (Polynomial.X - 1) ^ (p.numDistinctParts - 1)
  let Q : Polynomial ℂ :=
    (∑ p ∈ Finset.univ.filter (fun p : (m + 1).Partition ↦ p.largestPart = 2),
      Polynomial.X ^ p.parts.card) +
      ∑ p ∈ (intervalPartitions (m + 1)).filter (fun p ↦ p.smallestPart = 2 ∧ 3 ≤ p.largestPart),
        Polynomial.C ((-1 : ℂ) ^ p.largestPart * (partMult p (p.largestPart - 1) : ℂ)) *
          Polynomial.X ^ p.parts.card
  have hPQ : P = Q := Polynomial.eq_of_infinite_eval_eq P Q <| by
    have hf_inj : Function.Injective (fun k : ℕ ↦ (((k + 3 : ℕ) : ℂ)⁻¹)) := fun k₁ k₂ h ↦ by
      have h' : ((k₁ + 3 : ℕ) : ℂ) = ((k₂ + 3 : ℕ) : ℂ) := inv_injective h
      exact Nat.add_right_cancel (Nat.cast_injective h')
    refine (Set.infinite_range_of_injective hf_inj).mono ?_
    rintro _ ⟨k, rfl⟩
    have hkn : ‖(((k + 3 : ℕ) : ℂ)⁻¹)‖ ≤ 1 / 2 := by
      rw [norm_inv, Complex.norm_natCast, inv_le_comm₀ (by positivity) (by norm_num)]
      calc (1 / 2 : ℝ)⁻¹ = 2 := by norm_num
        _ ≤ ((k + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 3)
    have hid := proposition_6_2_of_norm_le (m := m) hkn
      (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))
    rw [← Finset.sum_filter, ← Finset.sum_filter] at hid
    simpa only [Set.mem_ofPred_eq, P, Q, Polynomial.eval_add, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_C, mul_right_comm] using hid
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  simpa only [P, Q, Polynomial.eval_add, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_C, mul_right_comm] using congrArg (fun R : Polynomial ℂ ↦ R.eval t) hPQ

/-- **Proposition 6.2 (`(6.8)`)**: One-parameter partition identity for `t ≠ 0`. -/
theorem proposition_6_2 {n : ℕ} {t : ℂ} (ht : t ≠ 0) :
    (∑ p : n.Partition, if 2 ≤ p.smallestPart then
        t ^ (p.largestPart + p.parts.card - 2) * (1 - 1 / t) ^ (p.numDistinctParts - 1) else 0) =
      (∑ p : n.Partition, if p.largestPart = 2 then t ^ p.parts.card else 0) +
        ∑ p ∈ (intervalPartitions n).filter (fun p ↦ p.smallestPart = 2 ∧ 3 ≤ p.largestPart),
          (-1 : ℂ) ^ p.largestPart * t ^ p.parts.card * (partMult p (p.largestPart - 1) : ℂ) := by
  rw [← proposition_6_2_poly (n := n) t]
  refine Finset.sum_congr rfl fun p _ ↦ ?_; split_ifs with hp
  · have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by
      subst h0; simp [Nat.Partition.smallestPart_zero] at hp
    have := Nat.Partition.numDistinctParts_pos hn p
    have := Nat.Partition.numDistinctParts_le_card_parts p
    have := hp.trans (Nat.Partition.smallestPart_le_largestPart p)
    rw [show p.largestPart + p.parts.card - 2 =
        (p.largestPart + p.parts.card - p.numDistinctParts - 1) + (p.numDistinctParts - 1) by omega,
      pow_add, show 1 - 1 / t = (t - 1) * t⁻¹ by field_simp [ht], mul_pow, inv_pow,
      mul_assoc, mul_left_comm (t ^ (p.numDistinctParts - 1)),
      mul_inv_cancel₀ (pow_ne_zero _ ht), mul_one]
  · rfl

/-! ### Section 2.1: Theorem 2.8 (`(2.10)`) and Concrete Verifications -/

private lemma parts_eq_replicate_of_numDistinctParts_one {n : ℕ} (hn : 0 < n) {p : n.Partition}
    (hd : p.numDistinctParts = 1) : p.parts = Multiset.replicate p.parts.card p.smallestPart :=
  Multiset.eq_replicate.mpr ⟨rfl, fun x hx ↦ by
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hd
    have hm := Multiset.mem_toFinset.mpr (Nat.Partition.smallestPart_mem_parts hn p)
    have hx' := Multiset.mem_toFinset.mpr hx
    rw [ha, Finset.mem_singleton] at hm hx'; exact hx'.trans hm.symm⟩

/-- **Theorem 2.8 (`(2.10)`)**: For every positive integer `n`,
`d(n) = 1 + ⌊n / 2⌋ - ∑_{π ∈ D*(n)} (-1)^{#(π) - 1} (s₂(π) - s(π))`. -/
theorem theorem_2_8 {n : ℕ} (hn : 0 < n) :
    (n.divisors.card : ℤ) =
      1 + (n / 2 : ℤ) -
        ∑ p ∈ doubleLargestPartitions n,
          (-1 : ℤ) ^ (p.parts.card - 1) * ((secondSmallestPart p : ℤ) - (p.smallestPart : ℤ)) := by
  have hpoly := proposition_6_2_poly (n := n) (1 : ℂ)
  have hLHS : (∑ p : n.Partition, if 2 ≤ p.smallestPart then
        (1 : ℂ) ^ (p.largestPart + p.parts.card - p.numDistinctParts - 1) *
          ((1 : ℂ) - 1) ^ (p.numDistinctParts - 1) else 0) = ((n.divisors.card : ℤ) - 1 : ℤ) := by
    have hterm (p : n.Partition) : (if 2 ≤ p.smallestPart then
          (1 : ℂ) ^ (p.largestPart + p.parts.card - p.numDistinctParts - 1) *
            ((1 : ℂ) - 1) ^ (p.numDistinctParts - 1) else 0) =
        if 2 ≤ p.smallestPart ∧ p.numDistinctParts = 1 then (1 : ℂ) else 0 := by
      have hd := Nat.Partition.numDistinctParts_pos hn p
      split_ifs with h1 h2 h2
      · simp [h2.2]
      · simp [zero_pow (by omega : p.numDistinctParts - 1 ≠ 0)]
      · omega
      · rfl
    rw [Finset.sum_congr rfl fun p _ ↦ hterm p, ← Finset.sum_filter]
    have hbij : (Finset.univ.filter fun p : n.Partition ↦
        2 ≤ p.smallestPart ∧ p.numDistinctParts = 1).card = (n.divisors.erase 1).card := by
      refine Finset.card_bij (fun p _ ↦ p.smallestPart) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
        fun d hd ↦ ?_
      · obtain ⟨hs2, hd1⟩ := (Finset.mem_filter.mp hp).2
        have hrep := parts_eq_replicate_of_numDistinctParts_one hn hd1
        have hdvd : p.smallestPart ∣ n := ⟨p.parts.card, by
          have hs := p.parts_sum; rw [hrep, Multiset.sum_replicate, smul_eq_mul, mul_comm] at hs
          exact hs.symm⟩
        exact Finset.mem_erase.mpr ⟨by omega, Nat.mem_divisors.mpr ⟨hdvd, hn.ne'⟩⟩
      · have h1 := parts_eq_replicate_of_numDistinctParts_one hn (Finset.mem_filter.mp hp₁).2.2
        have h2 := parts_eq_replicate_of_numDistinctParts_one hn (Finset.mem_filter.mp hp₂).2.2
        have hs1 := p₁.parts_sum; have hs2 := p₂.parts_sum
        rw [h1, Multiset.sum_replicate, smul_eq_mul] at hs1
        rw [h2, Multiset.sum_replicate, smul_eq_mul, ← heq] at hs2
        have hlen :=
          Nat.mul_right_cancel (Nat.Partition.smallestPart_pos hn p₁) (hs1.trans hs2.symm)
        exact Nat.Partition.ext (by rw [h1, h2, hlen, heq])
      · rw [Finset.mem_erase, Nat.mem_divisors] at hd
        have hdpos := Nat.pos_of_dvd_of_pos hd.2.1 hn
        have hqpos := Nat.div_pos (Nat.le_of_dvd hn hd.2.1) hdpos
        let q : n.Partition :=
          { parts := Multiset.replicate (n / d) d
            parts_pos := fun hx ↦ (Multiset.mem_replicate.mp hx).2 ▸ hdpos
            parts_sum := by rw [Multiset.sum_replicate, smul_eq_mul, Nat.div_mul_cancel hd.2.1] }
        have hqs : q.smallestPart = d := (Nat.Partition.smallestPart_eq_iff hdpos).mpr
          ⟨Multiset.mem_replicate.mpr ⟨hqpos.ne', rfl⟩,
            fun a ha ↦ (Multiset.mem_replicate.mp ha).2.symm.le⟩
        have hqd : q.numDistinctParts = 1 := by
          simp [Nat.Partition.numDistinctParts_def, q, Multiset.toFinset_replicate, hqpos.ne']
        exact ⟨q,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (by omega : 2 ≤ d).trans hqs.symm.le, hqd⟩,
          hqs⟩
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, hbij,
      Finset.card_erase_of_mem (Nat.one_mem_divisors.mpr hn.ne')]
    have h1d : 1 ≤ n.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn.ne'⟩
    push_cast [h1d]; ring
  have hRHS1 : (∑ p : n.Partition, if p.largestPart = 2 then (1 : ℂ) ^ p.parts.card else 0) =
      ((n / 2 : ℤ) : ℂ) := by
    rw [largestPart_eq_two_bij n (1 : ℂ)]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      ← Int.cast_natCast (R := ℂ) (n / 2)]
    exact congrArg Int.cast (Int.natCast_ediv n 2).symm
  have hRHS2 :
      (∑ p ∈ (intervalPartitions n).filter (fun p ↦ p.smallestPart = 2 ∧ 3 ≤ p.largestPart),
          (-1 : ℂ) ^ p.largestPart * (1 : ℂ) ^ p.parts.card *
            (partMult p (p.largestPart - 1) : ℂ)) =
        -(((∑ q ∈ doubleLargestPartitions n, (-1 : ℤ) ^ (q.parts.card - 1) *
          ((secondSmallestPart q : ℤ) - (q.smallestPart : ℤ))) : ℤ) : ℂ) := by
    have hneg : (∑ q ∈ doubleLargestPartitions n, (-1 : ℤ) ^ q.parts.card *
          ((secondSmallestPart q : ℤ) - (q.smallestPart : ℤ))) =
        -∑ q ∈ doubleLargestPartitions n, (-1 : ℤ) ^ (q.parts.card - 1) *
          ((secondSmallestPart q : ℤ) - (q.smallestPart : ℤ)) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun q hq ↦ ?_
      have h3 := (mem_doubleLargestPartitions.mp hq).2.2
      have hcard : q.parts.card = (q.parts.card - 1) + 1 := by omega
      conv_lhs => rw [hcard, pow_succ]
      ring
    simpa only [one_pow, mul_one, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg,
      Int.cast_one, Int.cast_natCast] using
      congrArg (Int.cast (R := ℂ))
        ((sum_intervalPartitions_two_partMult_eq_sum_doubleLargestPartitions n).trans hneg)
  rw [hLHS, hRHS1, hRHS2] at hpoly
  have hZ : (n.divisors.card : ℤ) - 1 = (n / 2 : ℤ) - ∑ q ∈ doubleLargestPartitions n,
      (-1 : ℤ) ^ (q.parts.card - 1) * ((secondSmallestPart q : ℤ) - (q.smallestPart : ℤ)) := by
    refine Int.cast_injective (α := ℂ) ?_; push_cast at hpoly ⊢; rw [sub_eq_add_neg]; exact hpoly
  linarith

/-- Concrete verification of `theorem_2_8` at `n = 9`: `d(9) = 3` and the sum over
`doubleLargestPartitions 9` is `2`, giving `1 + 9 / 2 - 2 = 3`. -/
theorem theorem_2_8_nine :
    ((9 : ℕ).divisors.card : ℤ) = 3 ∧
      (∑ p ∈ doubleLargestPartitions 9,
        (-1 : ℤ) ^ (p.parts.card - 1) *
          ((secondSmallestPart p : ℤ) - (p.smallestPart : ℤ))) = 2 ∧
      (1 + (9 / 2 : ℤ) - ∑ p ∈ doubleLargestPartitions 9,
        (-1 : ℤ) ^ (p.parts.card - 1) *
          ((secondSmallestPart p : ℤ) - (p.smallestPart : ℤ))) = 3 := by
  have hd : ((9 : ℕ).divisors.card : ℤ) = 3 := by decide
  have ht := theorem_2_8 (n := 9) (by decide)
  norm_num at ht ⊢; exact ⟨hd, by linarith, by linarith⟩

/-- Concrete verification of `theorem_2_8` at `n = 15`: `d(15) = 4` and the sum over
`doubleLargestPartitions 15` is `4`, giving `1 + 15 / 2 - 4 = 4`. -/
theorem theorem_2_8_fifteen :
    ((15 : ℕ).divisors.card : ℤ) = 4 ∧
      (∑ p ∈ doubleLargestPartitions 15,
        (-1 : ℤ) ^ (p.parts.card - 1) *
          ((secondSmallestPart p : ℤ) - (p.smallestPart : ℤ))) = 4 ∧
      (1 + (15 / 2 : ℤ) - ∑ p ∈ doubleLargestPartitions 15,
        (-1 : ℤ) ^ (p.parts.card - 1) *
          ((secondSmallestPart p : ℤ) - (p.smallestPart : ℤ))) = 4 := by
  have hd : ((15 : ℕ).divisors.card : ℤ) = 4 := by decide
  have ht := theorem_2_8 (n := 15) (by decide)
  norm_num at ht ⊢; exact ⟨hd, by linarith, by linarith⟩

/-- Boundary failure at `n = 0`: `(0 : ℕ).divisors.card = 0 ≠ 1`, confirming that `0 < n` is
necessary in `theorem_2_8`. -/
theorem theorem_2_8_zero_fails :
    ((0 : ℕ).divisors.card : ℤ) ≠
      1 + (0 / 2 : ℤ) - ∑ p ∈ doubleLargestPartitions 0,
        (-1 : ℤ) ^ (p.parts.card - 1) * ((secondSmallestPart p : ℤ) - (p.smallestPart : ℤ)) := by
  have h0 : doubleLargestPartitions 0 = ∅ := by
    ext p; simp only [mem_doubleLargestPartitions, Finset.notMem_empty, iff_false, not_and]
    intro _ _ h; have := p.card_parts_le; omega
  simp [h0]

end Papers.arxiv_2011_07767
