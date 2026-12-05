module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. B. Paris, "On some F\'ejer-type
   trigonometric sums", arXiv:2012.01423, https://arxiv.org/abs/2012.01423. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.RadonTransform.BesselZero

import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic

/-!
# Unit-Argument Bessel Bounds, Stirling Asymptotics, and Decimal Enclosures

Unit-argument positivity, two-sided Gamma bounds, Stirling asymptotics, and tight decimal
enclosures for $J_\nu(1)$ and alternating decimated Bessel series in R. B. Paris, *On some
F\'ejer-type trigonometric sums* (`arXiv:2012.01423v1`). All declarations live strictly in
`namespace Papers.arxiv_2012_01423`.

## Main declarations

* **Gamma bounds, positivity, and Stirling asymptotics**: `mul_one_sub_lt_besselJ_one`,
  `besselJ_one_lt_two_rpow_neg_div_Gamma_of_gt_neg_one`, `besselJ_one_lt_two_rpow_neg_div_Gamma`,
  `besselJ_one_pos_of_ge_neg_three_fourths`, `besselJ_one_pos_of_gt_neg_one_half`,
  `besselJ_one_pos`, `strictAnti_besselJ_natCast_one`, `isEquivalent_besselJ_one_atTop`.
* **Tight decimal enclosures for $J_{2r+1}(1)$**: `besselJ_one_one_tight`,
  `besselJ_one_one_bounds`, `abs_besselJ_one_one_sub_lt`, `besselJ_three_one_tight`,
  `besselJ_three_one_bounds`, `besselJ_five_one_tight`, `besselJ_five_one_bounds`,
  `besselJ_seven_one_bounds`, `besselJ_nine_one_bounds`.
* **Arithmetic-progression Bessel sums**: `summable_besselJ_arith_one`,
  `summable_alternating_besselJ_arith_one`,
  `two_mul_tsum_alternating_besselJ_six_add_three_bounds`,
  `two_mul_tsum_alternating_besselJ_two_add_three_bounds`,
  `two_mul_tsum_alternating_besselJ_ten_add_five_bounds`.

## Source correspondence

From `FejerSums.tex` (`arXiv:2012.01423v1`):
* §3.3 (lines 337–354): `besselJ_one_pos`, `isEquivalent_besselJ_one_atTop`,
  `besselJ_one_one_bounds`, `besselJ_three_one_bounds`, `besselJ_five_one_bounds`,
  `besselJ_seven_one_bounds`, `besselJ_nine_one_bounds`,
  `two_mul_tsum_alternating_besselJ_six_add_three_bounds`,
  `two_mul_tsum_alternating_besselJ_two_add_three_bounds`,
  `two_mul_tsum_alternating_besselJ_ten_add_five_bounds`.
* §4 (line 386): `besselJ_one_lt_two_rpow_neg_div_Gamma`.

## Formalization Notes

* §3.3 (`FejerSums.tex` line 348, `arXiv:2012.01423v1`): the displayed value $-0.0386302$
  evaluates $-2\sum_{j=0}^\infty (-1)^j J_{2j+3}(1)$
  (`two_mul_tsum_alternating_besselJ_two_add_three_bounds`) rather than
  $-2\sum_{j=0}^\infty (-1)^j J_{6j+3}(1) \approx -0.0391267$
  (`two_mul_tsum_alternating_besselJ_six_add_three_bounds`).
-/

public section

noncomputable section

namespace Papers.arxiv_2012_01423

open Filter Set Asymptotics Real
open scoped Nat Topology Real

/-! ### Alternating-series truncation helpers -/

private lemma sum_range_two_mul {α : Type*} [AddCommMonoid α] (f : ℕ → α) (M : ℕ) :
    ∑ j ∈ Finset.range (2 * M), f j = ∑ m ∈ Finset.range M, (f (2 * m) + f (2 * m + 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, add_assoc]

private lemma alternating_remainder_pos {a : ℕ → ℝ} {S : ℝ}
    (hS : HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * a j) S) (N : ℕ)
    (hmono : ∀ m : ℕ, a (2 * m + 1 + N) ≤ a (2 * m + N)) (hstrict : a (N + 1) < a N) :
    0 < (-1 : ℝ) ^ N * (S - ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * a j) := by
  have hshift : HasSum (fun k : ℕ ↦ (-1 : ℝ) ^ k * a (k + N))
      ((-1 : ℝ) ^ N * (S - ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * a j)) :=
    (((hasSum_nat_add_iff' N).mpr hS).mul_left ((-1 : ℝ) ^ N)).congr_fun fun k ↦ by
      rw [← mul_assoc, ← pow_add, show N + (k + N) = 2 * N + k by omega, pow_add, pow_mul,
        neg_one_sq, one_pow, one_mul]
  have htend := hshift.tendsto_sum_nat.comp
    (tendsto_atTop_mono (fun M ↦ Nat.le_mul_of_pos_left M two_pos) tendsto_id)
  have hle : a N - a (N + 1) ≤
      (-1 : ℝ) ^ N * (S - ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * a j) := by
    refine ge_of_tendsto htend ?_
    filter_upwards [eventually_ge_atTop 1] with M hM
    dsimp only [Function.comp_apply]; rw [sum_range_two_mul]
    have hpair (m : ℕ) : (-1 : ℝ) ^ (2 * m) * a (2 * m + N) +
        (-1 : ℝ) ^ (2 * m + 1) * a (2 * m + 1 + N) = a (2 * m + N) - a (2 * m + 1 + N) := by
      rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one]; ring
    simp_rw [hpair]
    simpa [add_comm 1 N] using Finset.single_le_sum (fun m _ ↦ sub_nonneg.mpr (hmono m))
      (Finset.mem_range.mpr hM)
  linarith

private lemma sum_lt_of_alternating_even {a : ℕ → ℝ} {S : ℝ}
    (hS : HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * a j) S) (q : ℕ)
    (hmono : ∀ m : ℕ, a (2 * m + 1 + 2 * q) ≤ a (2 * m + 2 * q))
    (hstrict : a (2 * q + 1) < a (2 * q)) :
    ∑ j ∈ Finset.range (2 * q), (-1 : ℝ) ^ j * a j < S := by
  have h := alternating_remainder_pos hS (2 * q) hmono hstrict
  rw [pow_mul, neg_one_sq, one_pow, one_mul] at h; linarith

private lemma lt_sum_of_alternating_odd {a : ℕ → ℝ} {S : ℝ}
    (hS : HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * a j) S) (q : ℕ)
    (hmono : ∀ m : ℕ, a (2 * m + 1 + (2 * q + 1)) ≤ a (2 * m + (2 * q + 1)))
    (hstrict : a (2 * q + 2) < a (2 * q + 1)) :
    S < ∑ j ∈ Finset.range (2 * q + 1), (-1 : ℝ) ^ j * a j := by
  have h := alternating_remainder_pos hS (2 * q + 1) hmono hstrict
  rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul] at h; linarith

/-! ### Unit-argument Bessel bounds and large-order asymptotics -/

private def besselUnitTerm (ν : ℝ) (j : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (2 * (j : ℝ) + ν) / ((j.factorial : ℝ) * Gamma ((j : ℝ) + ν + 1))

private lemma hasSum_besselUnitTerm (ν : ℝ) :
    HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * besselUnitTerm ν j) (besselJ ν 1) :=
  (hasSum_besselJ ν 1).congr_fun fun j ↦ by dsimp [besselUnitTerm]; ring

private lemma besselUnitTerm_zero (ν : ℝ) :
    besselUnitTerm ν 0 = (2 : ℝ) ^ (-ν) / Gamma (1 + ν) := by
  simp only [besselUnitTerm, Nat.cast_zero, mul_zero, zero_add, Nat.factorial_zero, Nat.cast_one,
    one_mul]
  rw [add_comm ν 1, one_div, inv_rpow zero_le_two, ← rpow_neg zero_le_two]

private lemma besselUnitTerm_pos {ν : ℝ} (hν : -1 < ν) (j : ℕ) : 0 < besselUnitTerm ν j :=
  div_pos (rpow_pos_of_pos (by norm_num) _)
    (mul_pos (Nat.cast_pos.mpr j.factorial_pos)
      (Gamma_pos_of_pos (by linarith [j.cast_nonneg (α := ℝ)])))

private lemma besselUnitTerm_succ {ν : ℝ} (hν : -1 < ν) (j : ℕ) :
    besselUnitTerm ν (j + 1) =
      besselUnitTerm ν j / (4 * ((j : ℝ) + 1) * ((j : ℝ) + ν + 1)) := by
  dsimp [besselUnitTerm]
  have hpos : 0 < (j : ℝ) + ν + 1 := by linarith [j.cast_nonneg (α := ℝ)]
  have hpow : (1 / 2 : ℝ) ^ (2 * ((j + 1 : ℕ) : ℝ) + ν) =
      (1 / 2 : ℝ) ^ (2 * (j : ℝ) + ν) * (1 / 4 : ℝ) := by
    rw [show 2 * ((j + 1 : ℕ) : ℝ) + ν = (2 * (j : ℝ) + ν) + (2 : ℕ) by push_cast; ring,
      rpow_add (by norm_num : (0 : ℝ) < 1 / 2), rpow_natCast]; norm_num
  have hgam : Gamma (((j + 1 : ℕ) : ℝ) + ν + 1) =
      ((j : ℝ) + ν + 1) * Gamma ((j : ℝ) + ν + 1) := by
    rw [show ((j + 1 : ℕ) : ℝ) + ν + 1 = ((j : ℝ) + ν + 1) + 1 by push_cast; ring,
      Gamma_add_one hpos.ne']
  rw [hpow, hgam, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hG : Gamma ((j : ℝ) + ν + 1) ≠ 0 := (Gamma_pos_of_pos hpos).ne'
  have hjf : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hpos.ne', hG, hjf, hj1]

private lemma besselUnitTerm_succ_lt {ν : ℝ} (hν : -1 < ν) {j : ℕ} (hj : 1 ≤ j) :
    besselUnitTerm ν (j + 1) < besselUnitTerm ν j := by
  rw [besselUnitTerm_succ hν]
  have hj1 : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr hj
  exact div_lt_self (besselUnitTerm_pos hν j) (by nlinarith)

/-- Strict lower Gamma bound on $J_\nu(1)$ for $\nu > -1$, obtained by pairing terms $(2m, 2m+1)$
for $m \ge 1$ in the alternating power series at $x = 1$. -/
theorem mul_one_sub_lt_besselJ_one {ν : ℝ} (hν : -1 < ν) :
    (2 : ℝ) ^ (-ν) / Gamma (1 + ν) * (1 - 1 / (4 * (ν + 1))) < besselJ ν 1 := by
  have hlt := sum_lt_of_alternating_even (hasSum_besselUnitTerm ν) 1
    (fun m ↦ (besselUnitTerm_succ_lt hν (by omega)).le) (besselUnitTerm_succ_lt hν (by omega))
  rw [show 2 * 1 = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_one] at hlt
  simp only [pow_zero, one_mul, pow_one, neg_one_mul] at hlt
  rw [besselUnitTerm_succ hν 0, besselUnitTerm_zero, Nat.cast_zero, zero_add, zero_add] at hlt
  convert hlt using 1; ring

/-- Strict upper Gamma bound $J_\nu(1) < 2^{-\nu} / \Gamma(1 + \nu)$ for every $\nu > -1$,
obtained by pairing terms $(2m+1, 2m+2)$ in the alternating power series at $x = 1$. -/
theorem besselJ_one_lt_two_rpow_neg_div_Gamma_of_gt_neg_one {ν : ℝ} (hν : -1 < ν) :
    besselJ ν 1 < (2 : ℝ) ^ (-ν) / Gamma (1 + ν) := by
  simpa [besselUnitTerm_zero] using lt_sum_of_alternating_odd (hasSum_besselUnitTerm ν) 0
    (fun m ↦ (besselUnitTerm_succ_lt hν (by omega)).le) (besselUnitTerm_succ_lt hν (by omega))

/-- Strict upper Gamma bound $J_\nu(1) < 2^{-\nu} / \Gamma(1 + \nu)$ for $\nu > -1/2$. -/
theorem besselJ_one_lt_two_rpow_neg_div_Gamma {ν : ℝ} (hν : -1 / 2 < ν) :
    besselJ ν 1 < (2 : ℝ) ^ (-ν) / Gamma (1 + ν) :=
  besselJ_one_lt_two_rpow_neg_div_Gamma_of_gt_neg_one (by linarith)

/-- Positivity $J_\nu(1) > 0$ for $\nu \ge -3/4$, deduced from the lower Gamma bound
`mul_one_sub_lt_besselJ_one`. (Note that $J_\nu(1)$ changes sign near $\nu \approx -0.7746$,
e.g. $J_{-1/2}(1) = \sqrt{2/\pi}\cos 1 > 0$ whereas $J_{-9/10}(1) < 0$.) -/
theorem besselJ_one_pos_of_ge_neg_three_fourths {ν : ℝ} (hν : -3 / 4 ≤ ν) : 0 < besselJ ν 1 := by
  refine lt_of_le_of_lt ?_ (mul_one_sub_lt_besselJ_one (by linarith))
  exact mul_nonneg (div_nonneg (rpow_nonneg zero_le_two _) (Gamma_pos_of_pos (by linarith)).le)
    (sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith)))

/-- Positivity $J_\nu(1) > 0$ for $\nu > -1/2$. -/
theorem besselJ_one_pos_of_gt_neg_one_half {ν : ℝ} (hν : -1 / 2 < ν) : 0 < besselJ ν 1 :=
  besselJ_one_pos_of_ge_neg_three_fourths (by linarith)

/-- Positivity $J_\nu(1) > 0$ for $\nu \ge 0$. -/
theorem besselJ_one_pos {ν : ℝ} (hν : 0 ≤ ν) : 0 < besselJ ν 1 :=
  besselJ_one_pos_of_ge_neg_three_fourths (by linarith)

/-- Strict decrease of unit-argument Bessel functions $n \mapsto J_n(1)$ along natural orders. -/
theorem strictAnti_besselJ_natCast_one : StrictAnti (fun n : ℕ ↦ besselJ (n : ℝ) 1) := by
  refine strictAnti_nat_of_succ_lt fun n ↦ ?_
  have hlo := mul_one_sub_lt_besselJ_one (ν := (n : ℝ)) (by linarith [n.cast_nonneg (α := ℝ)])
  have hhi := besselJ_one_lt_two_rpow_neg_div_Gamma_of_gt_neg_one (ν := ((n + 1 : ℕ) : ℝ))
    (by linarith [n.cast_nonneg (α := ℝ)])
  rw [add_comm (1 : ℝ) (n : ℝ), Gamma_nat_eq_factorial] at hlo
  rw [add_comm (1 : ℝ), Gamma_nat_eq_factorial, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, show -((n : ℝ) + 1) = -(n : ℝ) - 1 by ring, rpow_sub two_pos, rpow_one] at hhi
  set A := (2 : ℝ) ^ (-(n : ℝ)) / (n.factorial : ℝ)
  have hA : 0 < A := div_pos (rpow_pos_of_pos two_pos _) (Nat.cast_pos.mpr n.factorial_pos)
  have hnf : (n.factorial : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h1 : (2 : ℝ) ^ (-(n : ℝ)) / 2 / (((n : ℝ) + 1) * (n.factorial : ℝ)) ≤ A / 2 := by
    rw [show (2 : ℝ) ^ (-(n : ℝ)) / 2 / (((n : ℝ) + 1) * (n.factorial : ℝ)) =
      A / (2 * ((n : ℝ) + 1)) by dsimp [A]; field_simp [hnf, hn1]]
    exact div_le_div_of_nonneg_left hA.le zero_lt_two (by linarith [n.cast_nonneg (α := ℝ)])
  have h2 : 3 / 4 * A ≤ A * (1 - 1 / (4 * ((n : ℝ) + 1))) := by
    have h4 : 1 / (4 * ((n : ℝ) + 1)) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [n.cast_nonneg (α := ℝ)])
    nlinarith
  rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; rfl]; linarith

/-- Large-order Stirling asymptotic equivalence for $J_\nu(1)$ as $\nu \to +\infty$:
$J_\nu(1) \sim \frac{1}{\sqrt{\pi e}} \left(\frac{2\nu}{e}\right)^{-\nu - 1/2}$. -/
theorem isEquivalent_besselJ_one_atTop :
    IsEquivalent atTop (fun ν : ℝ ↦ besselJ ν 1)
      (fun ν : ℝ ↦ (1 / sqrt (π * exp 1)) * (2 * ν / exp 1) ^ (-ν - 1 / 2)) := by
  let A : ℝ → ℝ := fun ν ↦ (2 : ℝ) ^ (-ν) / Gamma (1 + ν)
  let B : ℝ → ℝ := fun ν ↦ (1 / sqrt (π * exp 1)) * (2 * ν / exp 1) ^ (-ν - 1 / 2)
  have hAB : IsEquivalent atTop (fun ν : ℝ ↦ besselJ ν 1) A := by
    refine isEquivalent_of_tendsto_one ?_
    have hlo_lim : Tendsto (fun ν : ℝ ↦ 1 - 1 / (4 * (ν + 1))) atTop (𝓝 1) := by
      have h0 : Tendsto (fun ν : ℝ ↦ (1 : ℝ) / (4 * (ν + 1))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num : (0 : ℝ) < 4))
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with ν hν
      exact (le_div_iff₀' (div_pos (rpow_pos_of_pos two_pos _)
        (Gamma_pos_of_pos (by linarith)))).mpr (mul_one_sub_lt_besselJ_one (by linarith)).le
    · filter_upwards [eventually_gt_atTop 0] with ν hν
      exact (div_le_one (div_pos (rpow_pos_of_pos two_pos _)
        (Gamma_pos_of_pos (by linarith)))).mpr
        (besselJ_one_lt_two_rpow_neg_div_Gamma (by linarith)).le
  refine hAB.trans (isEquivalent_of_tendsto_one ?_)
  let E : ℝ → ℝ := fun ν ↦ log (Gamma (ν + 1)) -
    ((ν + 1 / 2) * log (ν + 1) - (ν + 1) + log (2 * π) / 2)
  have hE_lim : Tendsto E atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun ν : ℝ ↦ 2 / (ν + 1)) ?_
      (tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds))
    filter_upwards [eventually_gt_atTop 0] with ν hν
    have hs0 : ((ν + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have harg : |((ν + 1 : ℝ) : ℂ).arg| ≤ π - π / 2 := by
      rw [Complex.arg_ofReal_of_nonneg (by positivity), abs_zero]; linarith [pi_pos]
    have hst := TauCeti.abs_log_norm_Gamma_sub_stirling_le (s := ((ν + 1 : ℝ) : ℂ))
      (δ := π / 2) (half_pos pi_pos) (half_lt_self pi_pos) harg hs0
    rw [Complex.Gamma_ofReal, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Gamma_pos_of_pos (by positivity)).le,
      Real.norm_of_nonneg (by positivity), Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Real.cos_pi_div_two, sub_zero, one_pow, one_mul,
      show ν + 1 - 1 / 2 = ν + 1 / 2 by ring] at hst
    simpa [E, Real.norm_eq_abs] using hst
  have hm_lim : Tendsto (fun ν : ℝ ↦ (ν + 1 / 2) * log (1 + 1 / ν) - 1) atTop (𝓝 0) := by
    have hinv : Tendsto (fun ν : ℝ ↦ (1 : ℝ) / ν) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hc : Tendsto (fun ν : ℝ ↦ 1 + 1 / ν) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
    have h2 : Tendsto (fun ν : ℝ ↦ (1 / 2 : ℝ) * log (1 + 1 / ν)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        ((continuousAt_log one_ne_zero).tendsto.comp hc).const_mul (1 / 2 : ℝ)
    convert ((tendsto_mul_log_one_add_div_atTop 1).add h2).sub_const 1 using 1
      <;> [ext ν; skip] <;> norm_num; ring
  have hexp_lim : Tendsto (fun ν : ℝ ↦ exp (-((ν + 1 / 2) * log (1 + 1 / ν) - 1) - E ν))
      atTop (𝓝 1) := by
    simpa [Function.comp_def] using (continuous_exp.tendsto 0).comp
      (show Tendsto _ atTop (𝓝 0) by simpa using hm_lim.neg.sub hE_lim)
  refine hexp_lim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with ν hν
  dsimp only [Pi.div_apply, A, B, E]
  have hGpos : 0 < Gamma (ν + 1) := Gamma_pos_of_pos (by positivity)
  have hGpos' : 0 < Gamma (1 + ν) := by rwa [add_comm]
  have hApos : 0 < (2 : ℝ) ^ (-ν) / Gamma (1 + ν) := div_pos (rpow_pos_of_pos two_pos _) hGpos'
  have hpe : 0 < π * exp 1 := mul_pos pi_pos (exp_pos 1)
  have h2νe : 0 < 2 * ν / exp 1 := div_pos (by positivity) (exp_pos 1)
  have hBpos : 0 < 1 / sqrt (π * exp 1) * (2 * ν / exp 1) ^ (-ν - 1 / 2) :=
    mul_pos (div_pos one_pos (sqrt_pos.mpr hpe)) (rpow_pos_of_pos h2νe _)
  rw [← exp_log (div_pos hApos hBpos)]; congr 1
  rw [log_div hApos.ne' hBpos.ne', log_div (rpow_pos_of_pos two_pos _).ne' hGpos'.ne',
    log_rpow two_pos, add_comm 1 ν, log_mul (div_pos one_pos (sqrt_pos.mpr hpe)).ne'
      (rpow_pos_of_pos h2νe _).ne',
    log_div one_ne_zero (sqrt_pos.mpr hpe).ne', log_one, zero_sub, log_sqrt hpe.le,
    log_mul pi_pos.ne' (exp_pos 1).ne', log_exp, log_rpow h2νe,
    log_div (by positivity) (exp_pos 1).ne', log_mul two_ne_zero hν.ne', log_exp,
    log_mul two_ne_zero pi_pos.ne',
    show log (ν + 1) = log ν + log (1 + 1 / ν) by
      rw [← log_mul hν.ne' (by positivity),
        show ν * (1 + 1 / ν) = ν + 1 by field_simp [hν.ne']]]
  ring

/-! ### Tight decimal enclosures for odd-order $J_{2r+1}(1)$ and decimated Bessel sums -/

private def besselNatTerm (n j : ℕ) : ℝ :=
  (2 : ℝ)⁻¹ ^ (2 * j + n) / (j.factorial * (j + n).factorial)

private lemma besselNatTerm_succ_lt (n : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    besselNatTerm n (j + 1) < besselNatTerm n j := by
  have heq (k : ℕ) : besselNatTerm n k = besselUnitTerm (n : ℝ) k := by
    dsimp [besselNatTerm, besselUnitTerm]
    rw [one_div, show 2 * (k : ℝ) + (n : ℝ) = ((2 * k + n : ℕ) : ℝ) by push_cast; ring,
      rpow_natCast, show (k : ℝ) + (n : ℝ) + 1 = ((k + n : ℕ) : ℝ) + 1 by push_cast; ring,
      Gamma_nat_eq_factorial]
  rw [heq, heq]
  exact besselUnitTerm_succ_lt (by linarith [n.cast_nonneg (α := ℝ)]) hj

private lemma besselJ_natCast_one_enclosure (n qLo qHi : ℕ) (lo hi : ℝ) (hq : 1 ≤ qLo)
    (hlo : lo < ∑ j ∈ Finset.range (2 * qLo), (-1 : ℝ) ^ j * besselNatTerm n j)
    (hhi : ∑ j ∈ Finset.range (2 * qHi + 1), (-1 : ℝ) ^ j * besselNatTerm n j < hi) :
    lo < besselJ (n : ℝ) 1 ∧ besselJ (n : ℝ) 1 < hi := by
  have hs : HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * besselNatTerm n j) (besselJ (n : ℝ) 1) :=
    (hasSum_besselJ_natCast n 1).congr_fun fun j ↦ by
      dsimp [besselNatTerm]; rw [one_div]; ring
  exact ⟨hlo.trans (sum_lt_of_alternating_even hs qLo
      (fun m ↦ by
        rw [show 2 * m + 1 + 2 * qLo = 2 * m + 2 * qLo + 1 by omega]
        exact (besselNatTerm_succ_lt n (j := 2 * m + 2 * qLo) (by omega)).le)
      (besselNatTerm_succ_lt n (j := 2 * qLo) (by omega))),
    (lt_sum_of_alternating_odd hs qHi
      (fun m ↦ by
        rw [show 2 * m + 1 + (2 * qHi + 1) = 2 * m + (2 * qHi + 1) + 1 by omega]
        exact (besselNatTerm_succ_lt n (j := 2 * m + (2 * qHi + 1)) (by omega)).le)
      (besselNatTerm_succ_lt n (j := 2 * qHi + 1) (by omega))).trans hhi⟩

/-- Tight eight-digit enclosure $0.44005058 < J_1(1) < 0.4400506$. -/
theorem besselJ_one_one_tight : 0.44005058 < besselJ 1 1 ∧ besselJ 1 1 < 0.4400506 := by
  simpa using besselJ_natCast_one_enclosure 1 3 2 0.44005058 0.4400506 (by omega)
    (by norm_num [besselNatTerm, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [besselNatTerm, Finset.sum_range_succ, Nat.factorial])

/-- Tight decimal enclosure $0.4400505 < J_1(1) < 0.4400506$. -/
theorem besselJ_one_one_bounds : 0.4400505 < besselJ 1 1 ∧ besselJ 1 1 < 0.4400506 :=
  ⟨by linarith [besselJ_one_one_tight.1], besselJ_one_one_tight.2⟩

/-- Approximation bound $|J_1(1) - 0.4400510| < 10^{-6}$. -/
theorem abs_besselJ_one_one_sub_lt : |besselJ 1 1 - 0.4400510| < 1e-6 :=
  abs_lt.mpr ⟨by linarith [besselJ_one_one_bounds.1], by linarith [besselJ_one_one_bounds.2]⟩

/-- Tight enclosure $0.019563353 < J_3(1) < 0.0195633542$. -/
theorem besselJ_three_one_tight :
    0.019563353 < besselJ 3 1 ∧ besselJ 3 1 < 0.0195633542 := by
  simpa using besselJ_natCast_one_enclosure 3 3 2 0.019563353 0.0195633542 (by omega)
    (by norm_num [besselNatTerm, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [besselNatTerm, Finset.sum_range_succ, Nat.factorial])

/-- Tight decimal enclosure $0.0195633 < J_3(1) < 0.0195634$. -/
theorem besselJ_three_one_bounds : 0.0195633 < besselJ 3 1 ∧ besselJ 3 1 < 0.0195634 :=
  ⟨by linarith [besselJ_three_one_tight.1], by linarith [besselJ_three_one_tight.2]⟩

/-- Tight enclosure $2.4975771 \times 10^{-4} < J_5(1) < 2.4975774 \times 10^{-4}$. -/
theorem besselJ_five_one_tight :
    2.4975771e-4 < besselJ 5 1 ∧ besselJ 5 1 < 2.4975774e-4 := by
  simpa using besselJ_natCast_one_enclosure 5 2 2 2.4975771e-4 2.4975774e-4 (by omega)
    (by norm_num [besselNatTerm, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [besselNatTerm, Finset.sum_range_succ, Nat.factorial])

/-- Tight decimal enclosure $2.49757 \times 10^{-4} < J_5(1) < 2.49758 \times 10^{-4}$. -/
theorem besselJ_five_one_bounds : 2.49757e-4 < besselJ 5 1 ∧ besselJ 5 1 < 2.49758e-4 :=
  ⟨by linarith [besselJ_five_one_tight.1], by linarith [besselJ_five_one_tight.2]⟩

/-- Tight decimal enclosure $1.50232 \times 10^{-6} < J_7(1) < 1.50233 \times 10^{-6}$. -/
theorem besselJ_seven_one_bounds : 1.50232e-6 < besselJ 7 1 ∧ besselJ 7 1 < 1.50233e-6 := by
  simpa using besselJ_natCast_one_enclosure 7 2 2 1.50232e-6 1.50233e-6 (by omega)
    (by norm_num [besselNatTerm, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [besselNatTerm, Finset.sum_range_succ, Nat.factorial])

/-- Tight decimal enclosure $5.24924 \times 10^{-9} < J_9(1) < 5.24926 \times 10^{-9}$. -/
theorem besselJ_nine_one_bounds : 5.24924e-9 < besselJ 9 1 ∧ besselJ 9 1 < 5.24926e-9 := by
  simpa using besselJ_natCast_one_enclosure 9 2 2 5.24924e-9 5.24926e-9 (by omega)
    (by norm_num [besselNatTerm, Finset.sum_range_succ, Nat.factorial])
    (by norm_num [besselNatTerm, Finset.sum_range_succ, Nat.factorial])

/-- Summability of unit-argument Bessel functions $j \mapsto J_{a j + b}(1)$ along any nonconstant
arithmetic progression ($a \ge 1$). -/
theorem summable_besselJ_arith_one {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    Summable (fun j : ℕ ↦ besselJ (a * j + b) 1) := by
  have hinj : Function.Injective (fun j : ℕ ↦ a * j + b) := fun i j hij ↦
    Nat.eq_of_mul_eq_mul_left ha (Nat.add_right_cancel hij)
  refine Summable.of_nonneg_of_le (fun j ↦ (besselJ_one_pos (by positivity)).le) (fun j ↦ ?_)
    ((summable_pow_div_factorial (1 / 2 : ℝ)).comp_injective hinj)
  set m : ℕ := a * j + b
  have hlt := besselJ_one_lt_two_rpow_neg_div_Gamma_of_gt_neg_one (ν := (m : ℝ))
    (by linarith [m.cast_nonneg (α := ℝ)])
  rw [show (a : ℝ) * j + b = (m : ℝ) by dsimp [m]; push_cast; ring]
  refine hlt.le.trans_eq ?_; dsimp only [Function.comp_apply]
  rw [add_comm (1 : ℝ) (m : ℝ), Gamma_nat_eq_factorial m, one_div, inv_pow, ← rpow_natCast,
    ← rpow_neg zero_le_two]

/-- Summability of alternating unit-argument Bessel series
$j \mapsto (-1)^j J_{a j + b}(1)$ along any nonconstant arithmetic progression ($a \ge 1$). -/
theorem summable_alternating_besselJ_arith_one {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    Summable (fun j : ℕ ↦ (-1 : ℝ) ^ j * besselJ (a * j + b) 1) :=
  Summable.of_norm <| (summable_besselJ_arith_one ha b).congr fun j ↦ by
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_eq_abs,
      abs_of_pos (besselJ_one_pos (by positivity))]

private lemma alternating_besselJ_arith_sandwich {a : ℕ} (ha : 1 ≤ a) (b qLo qHi : ℕ) :
    ∑ j ∈ Finset.range (2 * qLo), (-1 : ℝ) ^ j * besselJ (a * j + b) 1 <
      ∑' j : ℕ, (-1 : ℝ) ^ j * besselJ (a * j + b) 1 ∧
      ∑' j : ℕ, (-1 : ℝ) ^ j * besselJ (a * j + b) 1 <
        ∑ j ∈ Finset.range (2 * qHi + 1), (-1 : ℝ) ^ j * besselJ (a * j + b) 1 := by
  have hs := (summable_alternating_besselJ_arith_one ha b).hasSum
  have hanti {u v : ℕ} (huv : u < v) :
      besselJ ((a : ℝ) * v + b) 1 < besselJ ((a : ℝ) * u + b) 1 := by
    rw [show (a : ℝ) * v + b = ((a * v + b : ℕ) : ℝ) by push_cast; ring,
      show (a : ℝ) * u + b = ((a * u + b : ℕ) : ℝ) by push_cast; ring]
    exact strictAnti_besselJ_natCast_one (by nlinarith)
  exact ⟨sum_lt_of_alternating_even hs qLo
      (fun _ ↦ le_of_lt (hanti (by omega))) (hanti (by omega)),
    lt_sum_of_alternating_odd hs qHi
      (fun _ ↦ le_of_lt (hanti (by omega))) (hanti (by omega))⟩

/-- Tight enclosure $0.0391266 < 2\sum_{j=0}^\infty (-1)^j J_{6j+3}(1) < 0.0391268$ for the
period-$6$ alternating Bessel constant governing the leading spike of $S_n^{(3)}(2\pi/3)$. -/
theorem two_mul_tsum_alternating_besselJ_six_add_three_bounds :
    0.0391266 < 2 * ∑' j : ℕ, (-1 : ℝ) ^ j * besselJ (6 * j + 3) 1 ∧
      2 * ∑' j : ℕ, (-1 : ℝ) ^ j * besselJ (6 * j + 3) 1 < 0.0391268 := by
  obtain ⟨hlo, hhi⟩ := alternating_besselJ_arith_sandwich (a := 6) (by omega) 3 1 0
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlo hhi; norm_num at hlo hhi
  exact ⟨by linarith [besselJ_three_one_tight.1, besselJ_nine_one_bounds.2],
    by linarith [besselJ_three_one_tight.2]⟩

/-- Tight enclosure $0.0386301 < 2\sum_{j=0}^\infty (-1)^j J_{2j+3}(1) < 0.0386303$ for the
undecimated alternating Bessel tail $2(J_3(1) - J_5(1) + J_7(1) - \cdots)$. -/
theorem two_mul_tsum_alternating_besselJ_two_add_three_bounds :
    0.0386301 < 2 * ∑' j : ℕ, (-1 : ℝ) ^ j * besselJ (2 * j + 3) 1 ∧
      2 * ∑' j : ℕ, (-1 : ℝ) ^ j * besselJ (2 * j + 3) 1 < 0.0386303 := by
  obtain ⟨hlo, hhi⟩ := alternating_besselJ_arith_sandwich (a := 2) (by omega) 3 2 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlo hhi; norm_num at hlo hhi
  exact ⟨by linarith [besselJ_three_one_tight.1, besselJ_five_one_tight.2,
      besselJ_seven_one_bounds.1, besselJ_nine_one_bounds.2],
    by linarith [besselJ_three_one_tight.2, besselJ_five_one_tight.1,
      besselJ_seven_one_bounds.2]⟩

/-- Tight enclosure $0.000499514 < 2\sum_{j=0}^\infty (-1)^j J_{10j+5}(1) < 0.000499516$ for
the period-$10$ alternating Bessel constant governing the spike of $S_n^{(3)}(2\pi/5)$. -/
theorem two_mul_tsum_alternating_besselJ_ten_add_five_bounds :
    0.000499514 < 2 * ∑' j : ℕ, (-1 : ℝ) ^ j * besselJ (10 * j + 5) 1 ∧
      2 * ∑' j : ℕ, (-1 : ℝ) ^ j * besselJ (10 * j + 5) 1 < 0.000499516 := by
  obtain ⟨hlo, hhi⟩ := alternating_besselJ_arith_sandwich (a := 10) (by omega) 5 1 0
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlo hhi; norm_num at hlo hhi
  have h15 : besselJ 15 1 < 1e-15 := by
    have hlt := besselJ_one_lt_two_rpow_neg_div_Gamma_of_gt_neg_one (ν := (15 : ℝ)) (by norm_num)
    rw [show (1 : ℝ) + 15 = (15 : ℕ) + 1 by norm_num, Gamma_nat_eq_factorial,
      show (-15 : ℝ) = -((15 : ℕ) : ℝ) by norm_num, rpow_neg zero_le_two, rpow_natCast] at hlt
    exact hlt.trans (by norm_num [Nat.factorial])
  exact ⟨by linarith [besselJ_five_one_tight.1], by linarith [besselJ_five_one_tight.2]⟩

end Papers.arxiv_2012_01423

end
