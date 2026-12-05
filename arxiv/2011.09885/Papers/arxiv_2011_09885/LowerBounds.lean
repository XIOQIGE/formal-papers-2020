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

public import PaperLib.NumberTheory.DiophantineApproximation.Metric.OddJarnik
public import Papers.arxiv_2011_09885.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Totient

/-!
# Sharpness Lower Bounds and Divergence-Set Dimension Lower Bound for Quadratic Weyl Sums

This module formalizes the sharpness lower bounds in Section 1 and the Hausdorff dimension lower
bound in Section 4.2 of Alex Barron, *An $L^4$ maximal estimate for quadratic Weyl sums*
(`arXiv:2011.09885v4`), building directly on `GaussSum.norm_quadWeylSum_ge_of_odd`,
`PaperLib.DiophantineApproximation.dimH_jarnikSetCircle`,
`PaperLib.DiophantineApproximation.dimH_oddJarnikSetCircle`, and
`Papers.arxiv_2011_09885.Defs`.

## Main declarations

* Major-arc lower-bound bridges: `Papers.arxiv_2011_09885.weylLower_of_odd`,
  `Papers.arxiv_2011_09885.quadWeylMax_ge_of_odd`.
* Section 1 sharpness lower bounds: `Papers.arxiv_2011_09885.quadWeylMax_ge_half_of_mem_Icc`,
  `Papers.arxiv_2011_09885.exists_pos_Lp_quadWeylMax_ge`,
  `Papers.arxiv_2011_09885.not_exists_quadWeylMax_Lp_bound_of_gt_four`,
  `Papers.arxiv_2011_09885.exists_large_measure_set_quadWeylMax_ge`,
  `Papers.arxiv_2011_09885.not_exists_quadWeylMax_Lp_bound_of_lt_three_quarters`.
* Section 4.2 Jarník bridges and Hausdorff dimension lower bounds:
  `Papers.arxiv_2011_09885.jarnik_dimH_circle`, `Papers.arxiv_2011_09885.oddJarnik_dimH_circle`,
  `Papers.arxiv_2011_09885.oddJarnikSetCircle_subset_weylMaxDivergenceSet`,
  `Papers.arxiv_2011_09885.dimH_weylMaxDivergenceSet_ge`,
  `Papers.arxiv_2011_09885.dimH_weylMaxDivergenceSetReal_ge`.

## Source correspondence

`main.tex`:
* Section 1 sharpness remarks (after Theorem 1.1):
  `quadWeylMax_ge_half_of_mem_Icc`, `exists_pos_Lp_quadWeylMax_ge`,
  `not_exists_quadWeylMax_Lp_bound_of_gt_four`, `exists_large_measure_set_quadWeylMax_ge`,
  `not_exists_quadWeylMax_Lp_bound_of_lt_three_quarters`.
* Theorem 4.1: `jarnik_dimH_circle`.
* Theorem 4.2: `oddJarnik_dimH_circle`.
* Proposition 4.4: `weylLower_of_odd`, `quadWeylMax_ge_of_odd`.
* Display (4.5): `oddJarnikSetCircle_subset_weylMaxDivergenceSet`.
* Proposition 1.1 (lower bound): `dimH_weylMaxDivergenceSet_ge`,
  `dimH_weylMaxDivergenceSetReal_ge`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set GaussSum PaperLib.DiophantineApproximation
open scoped ENNReal Real

namespace Papers.arxiv_2011_09885

/-! ### Part 1: Major-Arc Bridge and Section 1 Sharpness Lower Bounds -/

/-- Odd-denominator major-arc lower bound for `GaussSum.quadWeylSum`: for every $N \ge 1$,
odd $q \le \sqrt{N}$, $a, b \in \mathbb{Z}$ with $\gcd(|a|, q) = 1$, and $x, t \in \mathbb{R}$
satisfying $|x - b / q| \le 1 / (100 N)$ and $|t - a / q| \le 1 / (100 N^2)$,
$\frac{2}{5} \frac{N}{\sqrt{q}} \le \|W_N(x, t)\|$. -/
theorem weylLower_of_odd {N : ℕ} (hN : 1 ≤ N) {q : ℕ} (hq : Odd q)
    (hqN : (q : ℝ) ≤ Real.sqrt (N : ℝ)) {a : ℤ} (b : ℤ) (ha : Nat.Coprime a.natAbs q)
    {x t : ℝ} (hx : |x - (b : ℝ) / (q : ℝ)| ≤ 1 / (100 * (N : ℝ)))
    (ht : |t - (a : ℝ) / (q : ℝ)| ≤ 1 / (100 * (N : ℝ) ^ 2)) :
    (2 / 5 : ℝ) * ((N : ℝ) / Real.sqrt (q : ℝ)) ≤ ‖quadWeylSum N x t‖ :=
  norm_quadWeylSum_ge_of_odd hN hq hqN b ha hx ht

/-- Maximal-function corollary of `Papers.arxiv_2011_09885.weylLower_of_odd`: for every $N \ge 1$,
odd $q \le \sqrt{N}$, $b \in \mathbb{Z}$, and $x \in \mathbb{R}$ with
$|x - b / q| \le 1 / (100 N)$, $\frac{2}{5} \frac{N}{\sqrt{q}} \le \sup_t \|W_N(x, t)\|$. -/
theorem quadWeylMax_ge_of_odd {N : ℕ} (hN : 1 ≤ N) {q : ℕ} (hq : Odd q)
    (hqN : (q : ℝ) ≤ Real.sqrt (N : ℝ)) (b : ℤ) {x : ℝ}
    (hx : |x - (b : ℝ) / (q : ℝ)| ≤ 1 / (100 * (N : ℝ))) :
    (2 / 5 : ℝ) * ((N : ℝ) / Real.sqrt (q : ℝ)) ≤ quadWeylMax N x := by
  have ht : |(1 : ℝ) / (q : ℝ) - ((1 : ℤ) : ℝ) / (q : ℝ)| ≤ 1 / (100 * (N : ℝ) ^ 2) := by
    simp only [Int.cast_one, sub_self, abs_zero]
    positivity
  exact (weylLower_of_odd hN hq hqN (a := 1) b (Nat.coprime_one_left q) hx ht).trans
    (norm_quadWeylSum_le_quadWeylMax N x (1 / (q : ℝ)))

/-- Pointwise sharpness lower bound near the origin: for every $N \ge 1$ and every
$x \in [0, 10^{-6} N^{-1}]$, $\frac{N}{2} \le \sup_{0 < t < 1} \|W_N(x, t)\|$. -/
theorem quadWeylMax_ge_half_of_mem_Icc {N : ℕ} (hN : 1 ≤ N) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) (1 / (10 ^ 6 * (N : ℝ)))) :
    (N : ℝ) / 2 ≤ quadWeylMax N x := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hdiff : ‖quadWeylSum N x 0 - (N : ℂ)‖ ≤ (2 * Real.pi / 10 ^ 6) * (N : ℝ) := by
    have hlip := norm_quadWeylSum_sub_le N x 0 0 0
    rw [quadWeylSum_zero_zero, sub_zero, sub_self, abs_zero, mul_zero, add_zero,
      abs_of_nonneg hx.1] at hlip
    refine hlip.trans ?_
    calc 2 * Real.pi * (N : ℝ) ^ 2 * x
        ≤ 2 * Real.pi * (N : ℝ) ^ 2 * (1 / (10 ^ 6 * (N : ℝ))) :=
          mul_le_mul_of_nonneg_left hx.2 (by positivity)
      _ = (2 * Real.pi / 10 ^ 6) * (N : ℝ) := by field_simp [hN_pos.ne']
  have htri := norm_sub_norm_le (N : ℂ) (quadWeylSum N x 0)
  rw [Complex.norm_natCast, norm_sub_rev] at htri
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hhalf : (N : ℝ) / 2 ≤ ‖quadWeylSum N x 0‖ := by nlinarith
  exact hhalf.trans (norm_quadWeylSum_le_quadWeylMax N x 0)

/-- $L^p([0, 1])$ lower bound from the origin interval $[0, 10^{-6} N^{-1}]$: for every $p > 0$,
there exists $c > 0$ such that for all $N \ge 1$,
$c N^{1 - 1 / p} \le \left(\int_0^1 (\sup_t \|W_N(x, t)\|)^p \, dx\right)^{1 / p}$. -/
theorem exists_pos_Lp_quadWeylMax_ge {p : ℝ} (hp : 0 < p) :
    ∃ c > 0, ∀ N : ℕ, 1 ≤ N →
      c * (N : ℝ) ^ (1 - 1 / p) ≤ (∫ x in (0 : ℝ)..1, (quadWeylMax N x) ^ p) ^ (1 / p) := by
  refine ⟨(1 / 2 : ℝ) * ((10 : ℝ) ^ 6) ^ (-(1 / p)), by positivity, fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set δ : ℝ := 1 / (10 ^ 6 * (N : ℝ))
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_le : δ ≤ 1 := by
    dsimp [δ]
    rw [div_le_one (by positivity)]
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  let f : ℝ → ℝ := fun x ↦ (quadWeylMax N x) ^ p
  have hf_cont : Continuous f :=
    (continuous_quadWeylMax N).rpow_const fun _ ↦ Or.inr hp.le
  have hf_nn : ∀ x : ℝ, 0 ≤ f x := fun x ↦ Real.rpow_nonneg (quadWeylMax_nonneg N x) p
  have hsplit : (∫ x in (0 : ℝ)..δ, f x) + ∫ x in δ..1, f x = ∫ x in (0 : ℝ)..1, f x :=
    intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable 0 δ) (hf_cont.intervalIntegrable δ 1)
  have htail_nn : 0 ≤ ∫ x in δ..1, f x :=
    intervalIntegral.integral_nonneg hδ_le fun x _ ↦ hf_nn x
  have hhead_ge : δ * ((N : ℝ) / 2) ^ p ≤ ∫ x in (0 : ℝ)..δ, f x := by
    have hconst : ∫ _x in (0 : ℝ)..δ, ((N : ℝ) / 2) ^ p = δ * ((N : ℝ) / 2) ^ p := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [← hconst]
    refine intervalIntegral.integral_mono_on hδ_pos.le
      intervalIntegrable_const (hf_cont.intervalIntegrable 0 δ) fun x hx ↦ ?_
    exact Real.rpow_le_rpow (by positivity) (quadWeylMax_ge_half_of_mem_Icc hN hx) hp.le
  have hint_ge : δ * ((N : ℝ) / 2) ^ p ≤ ∫ x in (0 : ℝ)..1, f x := by linarith
  have hrpow := Real.rpow_le_rpow (by positivity) hint_ge (one_div_nonneg.mpr hp.le)
  have hinv_rpow : δ ^ (1 / p) = ((10 : ℝ) ^ 6) ^ (-(1 / p)) * (N : ℝ) ^ (-(1 / p)) := by
    dsimp [δ]
    rw [one_div, Real.inv_rpow (by positivity), Real.mul_rpow (by positivity) hN_pos.le,
      mul_inv, Real.rpow_neg (by positivity), Real.rpow_neg hN_pos.le]
  have hmid_rpow : (((N : ℝ) / 2) ^ p) ^ (1 / p) = (N : ℝ) / 2 := by
    rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp.ne', Real.rpow_one]
  have hN_exp : (N : ℝ) ^ (-(1 / p)) * (N : ℝ) = (N : ℝ) ^ (1 - 1 / p) := by
    calc (N : ℝ) ^ (-(1 / p)) * (N : ℝ)
        = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(1 / p)) := by rw [Real.rpow_one, mul_comm]
      _ = (N : ℝ) ^ (1 + -(1 / p)) := (Real.rpow_add hN_pos 1 (-(1 / p))).symm
      _ = (N : ℝ) ^ (1 - 1 / p) := by rw [sub_eq_add_neg]
  have hcalc : (1 / 2 : ℝ) * ((10 : ℝ) ^ 6) ^ (-(1 / p)) * (N : ℝ) ^ (1 - 1 / p) =
      (δ * ((N : ℝ) / 2) ^ p) ^ (1 / p) := by
    calc (1 / 2 : ℝ) * ((10 : ℝ) ^ 6) ^ (-(1 / p)) * (N : ℝ) ^ (1 - 1 / p)
        = (1 / 2 : ℝ) * ((10 : ℝ) ^ 6) ^ (-(1 / p)) * ((N : ℝ) ^ (-(1 / p)) * (N : ℝ)) := by
          rw [hN_exp]
      _ = ((10 : ℝ) ^ 6) ^ (-(1 / p)) * (N : ℝ) ^ (-(1 / p)) * ((N : ℝ) / 2) := by ring
      _ = (δ * ((N : ℝ) / 2) ^ p) ^ (1 / p) := by
          rw [Real.mul_rpow hδ_pos.le (by positivity), hinv_rpow, hmid_rpow]
  exact hcalc.le.trans hrpow

private lemma not_exists_rpow_le_const_mul_rpow {c C β γ : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hβγ : β < γ) (N₀ : ℕ) :
    ¬ ∀ N : ℕ, N₀ ≤ N → c * (N : ℝ) ^ γ ≤ C * (N : ℝ) ^ β := by
  intro hle
  have hη : 0 < γ - β := sub_pos.mpr hβγ
  have hbase : 0 < C / c + 1 := by positivity
  let N : ℕ := max (max N₀ 1) (Nat.ceil ((C / c + 1) ^ (1 / (γ - β))))
  have hN0 : N₀ ≤ N := (le_max_left N₀ 1).trans (le_max_left _ _)
  have hN1 : 1 ≤ N := (le_max_right N₀ 1).trans (le_max_left _ _)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hN_ge : (C / c + 1) ^ (1 / (γ - β)) ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hpow_ge : C / c + 1 ≤ (N : ℝ) ^ (γ - β) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hbase.le _) hN_ge hη.le
    rwa [← Real.rpow_mul hbase.le, one_div_mul_cancel hη.ne', Real.rpow_one] at h
  have hbound := hle N hN0
  have hpow_le : (N : ℝ) ^ (γ - β) ≤ C / c := by
    rw [Real.rpow_sub hN_pos, div_le_div_iff₀ (Real.rpow_pos_of_pos hN_pos β) hc]
    linarith
  linarith

/-- Failure of the $N^{3/4 + \varepsilon}$ maximal bound in $L^p([0, 1])$ for $p > 4$: for every
$p > 4$, there exists $\varepsilon > 0$ such that no constant $C > 0$ satisfies
$\left(\int_0^1 (\sup_t \|W_N(x, t)\|)^p \, dx\right)^{1 / p} \le C N^{3/4 + \varepsilon}$ for
all $N \ge 1$. -/
theorem not_exists_quadWeylMax_Lp_bound_of_gt_four {p : ℝ} (hp : 4 < p) :
    ∃ ε > 0, ¬ ∃ C > 0, ∀ N : ℕ, 1 ≤ N →
      (∫ x in (0 : ℝ)..1, (quadWeylMax N x) ^ p) ^ (1 / p) ≤ C * (N : ℝ) ^ ((3 : ℝ) / 4 + ε) := by
  have hp0 : 0 < p := by linarith
  have hlt : (3 : ℝ) / 4 < 1 - 1 / p := by
    have h1 : 1 / p < 1 / 4 := one_div_lt_one_div_of_lt (by norm_num) hp
    linarith
  refine ⟨((1 - 1 / p) - 3 / 4) / 2, by linarith, ?_⟩
  rintro ⟨C, hC, hupper⟩
  obtain ⟨c, hc, hlower⟩ := exists_pos_Lp_quadWeylMax_ge hp0
  exact not_exists_rpow_le_const_mul_rpow hc hC (by linarith) 1 fun N hN ↦
    (hlower N hN).trans (hupper N hN)

/-! #### Elementary odd-totient sum lower bound for large-measure major arcs -/

private lemma sum_Icc_odd_eq_sum_range (f : ℕ → ℕ) (M : ℕ) :
    ∑ q ∈ (Finset.Icc 1 M).filter Odd, f q =
      ∑ j ∈ Finset.range ((M + 1) / 2), f (2 * j + 1) := by
  refine Finset.sum_bij' (fun q _ ↦ q / 2) (fun j _ ↦ 2 * j + 1) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqI, ⟨k, rfl⟩⟩
    rw [Finset.mem_Icc] at hqI
    rw [Finset.mem_range]
    omega
  · intro j hj
    rw [Finset.mem_range] at hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨j, rfl⟩⟩
  · intro q hq
    rcases Finset.mem_filter.mp hq with ⟨_, ⟨k, rfl⟩⟩
    omega
  · intro j _
    omega
  · intro q hq
    rcases Finset.mem_filter.mp hq with ⟨_, ⟨k, rfl⟩⟩
    congr 1
    omega

private lemma sum_Icc_odd_id (M : ℕ) :
    ∑ q ∈ (Finset.Icc 1 M).filter Odd, q = ((M + 1) / 2) ^ 2 := by
  rw [sum_Icc_odd_eq_sum_range]
  set m : ℕ := (M + 1) / 2
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma sum_range_odd_totient_le {r : ℕ} (hr : 1 ≤ r) :
    ∑ j ∈ Finset.range r, Nat.totient (2 * j + 1) ≤ 1 + r * (r - 1) := by
  induction r, hr using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_range_succ]
    have hlt : Nat.totient (2 * k + 1) < 2 * k + 1 := Nat.totient_lt (2 * k + 1) (by omega)
    have hstep : 1 + k * (k - 1) + 2 * k = 1 + (k + 1) * k := by
      zify [hk]
      ring
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub]
    omega

private lemma four_mul_sum_Icc_odd_totient_le (X : ℕ) :
    4 * ∑ q ∈ (Finset.Icc 1 X).filter Odd, Nat.totient q ≤ X ^ 2 + 3 := by
  rw [sum_Icc_odd_eq_sum_range]
  rcases eq_or_ne X 0 with rfl | hX
  · simp
  · have hr : 1 ≤ (X + 1) / 2 := by omega
    have hle := sum_range_odd_totient_le hr
    set r : ℕ := (X + 1) / 2
    have h2r : 2 * r - 1 ≤ X := by omega
    have h4 : 4 * (1 + r * (r - 1)) = (2 * r - 1) ^ 2 + 3 := by
      zify [hr, (by omega : 1 ≤ 2 * r)]
      ring
    have hsq : (2 * r - 1) ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left h2r 2
    omega

private lemma sum_Icc_odd_id_eq_sum_totient_div (M : ℕ) :
    ∑ q ∈ (Finset.Icc 1 M).filter Odd, q =
      ∑ k ∈ (Finset.Icc 1 M).filter Odd,
        ∑ d ∈ (Finset.Icc 1 (M / k)).filter Odd, Nat.totient d := by
  have h1 : ∑ q ∈ (Finset.Icc 1 M).filter Odd, q =
      ∑ q ∈ (Finset.Icc 1 M).filter Odd, ∑ d ∈ q.divisors, Nat.totient d :=
    Finset.sum_congr rfl fun q _ ↦ (Nat.sum_totient q).symm
  rw [h1, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun p _ ↦ ⟨p.1 / p.2, p.2⟩) (fun p _ ↦ ⟨p.1 * p.2, p.2⟩)
    ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨hq, hd⟩
    rcases Finset.mem_filter.mp hq with ⟨hqI, hq_odd⟩
    rw [Finset.mem_Icc] at hqI
    rcases Nat.mem_divisors.mp hd with ⟨hdvd, hq_ne⟩
    have hmul : (p.1 / p.2) * p.2 = p.1 := Nat.div_mul_cancel hdvd
    have hodd_pair : Odd (p.1 / p.2) ∧ Odd p.2 := Nat.odd_mul.mp (hmul.symm ▸ hq_odd)
    have hd_pos : 1 ≤ p.2 := Nat.pos_of_dvd_of_pos hdvd (by omega)
    have hk_pos : 1 ≤ p.1 / p.2 :=
      (Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hd_pos)
    have hk_le : p.1 / p.2 ≤ M := (Nat.div_le_self p.1 p.2).trans hqI.2
    have hd_le : p.2 ≤ M / (p.1 / p.2) := by
      rw [Nat.le_div_iff_mul_le hk_pos, mul_comm, hmul]
      exact hqI.2
    exact Finset.mem_sigma.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩, hodd_pair.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩, hodd_pair.2⟩⟩
  · intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨hk, hd⟩
    rcases Finset.mem_filter.mp hk with ⟨hkI, hk_odd⟩
    rcases Finset.mem_filter.mp hd with ⟨hdI, hd_odd⟩
    rw [Finset.mem_Icc] at hkI hdI
    have hmul_pos : 1 ≤ p.1 * p.2 := Nat.mul_pos hkI.1 hdI.1
    have hmul_le : p.1 * p.2 ≤ M := by
      have := (Nat.le_div_iff_mul_le hkI.1).mp hdI.2
      linarith
    exact Finset.mem_sigma.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hmul_pos, hmul_le⟩, hk_odd.mul hd_odd⟩,
        Nat.mem_divisors.mpr ⟨dvd_mul_left p.2 p.1, Nat.ne_of_gt hmul_pos⟩⟩
  · intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨_, hd⟩
    exact Sigma.ext (Nat.div_mul_cancel (Nat.mem_divisors.mp hd).1) (heq_of_eq rfl)
  · intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨_, hd⟩
    have hd_pos : 0 < p.2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    exact Sigma.ext (Nat.mul_div_cancel p.1 hd_pos) (heq_of_eq rfl)

private lemma sum_Ico_inv_odd_sq_le_half {m : ℕ} (hm : 1 ≤ m) :
    ∑ j ∈ Finset.Ico 1 m, (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / 2 := by
  have htele : ∀ n : ℕ, 1 ≤ n →
      ∑ j ∈ Finset.Ico 1 n,
          ((1 : ℝ) / (2 * (j : ℝ) - 1) - 1 / (2 * (j : ℝ) + 1)) =
        1 - 1 / (2 * (n : ℝ) - 1) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp; norm_num
    | succ k hk ih =>
      rw [Finset.sum_Ico_succ_top hk, ih]
      push_cast
      ring
  have hpt : ∀ j ∈ Finset.Ico 1 m,
      (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2 ≤
        (1 / 2 : ℝ) * (1 / (2 * (j : ℝ) - 1) - 1 / (2 * (j : ℝ) + 1)) := by
    intro j hj
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hj).1
    have hpos1 : (0 : ℝ) < 2 * (j : ℝ) - 1 := by linarith
    have hpos2 : (0 : ℝ) < 2 * (j : ℝ) + 1 := by linarith
    have hdiff : (1 / 2 : ℝ) * (1 / (2 * (j : ℝ) - 1) - 1 / (2 * (j : ℝ) + 1)) =
        1 / ((2 * (j : ℝ) - 1) * (2 * (j : ℝ) + 1)) := by
      field_simp
      ring
    rw [hdiff]
    push_cast
    refine one_div_le_one_div_of_le (mul_pos hpos1 hpos2) ?_
    nlinarith
  calc ∑ j ∈ Finset.Ico 1 m, (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2
      ≤ ∑ j ∈ Finset.Ico 1 m,
          (1 / 2 : ℝ) * (1 / (2 * (j : ℝ) - 1) - 1 / (2 * (j : ℝ) + 1)) :=
        Finset.sum_le_sum hpt
    _ = (1 / 2 : ℝ) * (1 - 1 / (2 * (m : ℝ) - 1)) := by
        rw [← Finset.mul_sum, htele m hm]
    _ ≤ 1 / 2 := by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have hinv_nn : (0 : ℝ) ≤ 1 / (2 * (m : ℝ) - 1) := by
          exact one_div_nonneg.mpr (by linarith)
        linarith

private lemma sum_Icc_three_odd_totient_ge {M : ℕ} (hM : 20 ≤ M) :
    (M : ℝ) ^ 2 / 16 ≤
      ((∑ q ∈ (Finset.Icc 3 M).filter Odd, Nat.totient q : ℕ) : ℝ) := by
  let F : ℕ → ℕ := fun X ↦ ∑ d ∈ (Finset.Icc 1 X).filter Odd, Nat.totient d
  set m : ℕ := (M + 1) / 2
  have hm : 1 ≤ m := by omega
  have hid : m ^ 2 = F M + ∑ j ∈ Finset.Ico 1 m, F (M / (2 * j + 1)) := by
    have h := (sum_Icc_odd_id M).symm.trans (sum_Icc_odd_id_eq_sum_totient_div M)
    rw [sum_Icc_odd_eq_sum_range (fun k ↦ F (M / k)) M] at h
    have hsplit : Finset.range m = insert 0 (Finset.Ico 1 m) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp)] at h
    simpa [Nat.div_one] using h
  have htail : ((∑ j ∈ Finset.Ico 1 m, F (M / (2 * j + 1)) : ℕ) : ℝ) ≤
      (M : ℝ) ^ 2 / 8 + (3 / 4 : ℝ) * (m : ℝ) := by
    rw [Nat.cast_sum]
    have hterm : ∀ j ∈ Finset.Ico 1 m,
        (F (M / (2 * j + 1)) : ℝ) ≤
          ((M : ℝ) ^ 2 / 4) * ((1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2) + 3 / 4 := by
      intro j _
      have h4 : (4 : ℝ) * (F (M / (2 * j + 1)) : ℝ) ≤
          ((M / (2 * j + 1) : ℕ) : ℝ) ^ 2 + 3 := by
        exact_mod_cast four_mul_sum_Icc_odd_totient_le (M / (2 * j + 1))
      have hdiv : ((M / (2 * j + 1) : ℕ) : ℝ) ≤ (M : ℝ) / ((2 * j + 1 : ℕ) : ℝ) :=
        Nat.cast_div_le
      have hsq : ((M / (2 * j + 1) : ℕ) : ℝ) ^ 2 ≤
          ((M : ℝ) / ((2 * j + 1 : ℕ) : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hdiv 2
      rw [div_pow] at hsq
      have hdiv_eq : (M : ℝ) ^ 2 / ((2 * j + 1 : ℕ) : ℝ) ^ 2 / 4 =
          ((M : ℝ) ^ 2 / 4) * ((1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2) := by ring
      linarith
    calc ∑ j ∈ Finset.Ico 1 m, (F (M / (2 * j + 1)) : ℝ)
        ≤ ∑ j ∈ Finset.Ico 1 m,
            (((M : ℝ) ^ 2 / 4) * ((1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2) + 3 / 4) :=
          Finset.sum_le_sum hterm
      _ = ((M : ℝ) ^ 2 / 4) * (∑ j ∈ Finset.Ico 1 m, (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2) +
            ((m - 1 : ℕ) : ℝ) * (3 / 4 : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Ico,
            nsmul_eq_mul]
      _ ≤ ((M : ℝ) ^ 2 / 4) * (1 / 2 : ℝ) + (m : ℝ) * (3 / 4 : ℝ) := by
          refine add_le_add (mul_le_mul_of_nonneg_left (sum_Ico_inv_odd_sq_le_half hm)
            (by positivity)) ?_
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le m 1) (by positivity)
      _ = (M : ℝ) ^ 2 / 8 + (3 / 4 : ℝ) * (m : ℝ) := by ring
  have hF_split : F M = 1 + ∑ q ∈ (Finset.Icc 3 M).filter Odd, Nat.totient q := by
    have hset : (Finset.Icc 1 M).filter Odd = insert 1 ((Finset.Icc 3 M).filter Odd) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
      constructor
      · rintro ⟨⟨hq1, hqM⟩, ⟨k, rfl⟩⟩
        rcases k with _ | k
        · left; omega
        · right; exact ⟨⟨by omega, hqM⟩, ⟨k + 1, rfl⟩⟩
      · rintro (rfl | ⟨⟨hq3, hqM⟩, hodd⟩)
        · exact ⟨⟨le_rfl, by omega⟩, ⟨0, rfl⟩⟩
        · exact ⟨⟨by omega, hqM⟩, hodd⟩
    have h1_notMem : (1 : ℕ) ∉ (Finset.Icc 3 M).filter Odd := by simp
    dsimp [F]
    rw [hset, Finset.sum_insert h1_notMem, Nat.totient_one]
  have hidR : (m : ℝ) ^ 2 = (F M : ℝ) +
      ((∑ j ∈ Finset.Ico 1 m, F (M / (2 * j + 1)) : ℕ) : ℝ) := by
    exact_mod_cast hid
  have hF_splitR : (F M : ℝ) =
      1 + ((∑ q ∈ (Finset.Icc 3 M).filter Odd, Nat.totient q : ℕ) : ℝ) := by
    exact_mod_cast hF_split
  have hM_le_2m : (M : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : M ≤ 2 * m)
  have h2m_le : 2 * (m : ℝ) ≤ (M : ℝ) + 1 := by exact_mod_cast (by omega : 2 * m ≤ M + 1)
  have hM20 : (20 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  nlinarith

/-- Large-measure major-arc lower bound (Section 1 sharpness remark): there exist constants
$c_1, c_2 > 0$ and $N_0 \in \mathbb{N}$ such that for every $N \ge N_0$, there is a measurable
subset $E \subseteq [0, 1]$ with $|E| \ge c_1$ on which
$\sup_{0 < t < 1} \|W_N(x, t)\| \ge c_2 N^{3/4}$. -/
theorem exists_large_measure_set_quadWeylMax_ge :
    ∃ c₁ > 0, ∃ c₂ > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∃ E ⊆ Set.Icc (0 : ℝ) 1, MeasurableSet E ∧ ENNReal.ofReal c₁ ≤ volume E ∧
        ∀ x ∈ E, c₂ * (N : ℝ) ^ ((3 : ℝ) / 4) ≤ quadWeylMax N x := by
  refine ⟨1 / 3200, by norm_num, 2 / 5, by norm_num, 400, fun N hN400 ↦ ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  set M : ℕ := Nat.sqrt N
  have hM20 : 20 ≤ M := by
    rw [Nat.le_sqrt]
    omega
  have hM_sq_le : M ^ 2 ≤ N := by
    simpa [sq] using Nat.sqrt_le N
  have hN_lt_sq : N < (M + 1) ^ 2 := by
    simpa [sq] using Nat.lt_succ_sqrt N
  let S : Finset (Σ _ : ℕ, ℕ) :=
    ((Finset.Icc 3 M).filter Odd).sigma fun q ↦ (Finset.Ico 1 q).filter fun b ↦ Nat.Coprime b q
  let r : ℝ := 1 / (100 * (N : ℝ))
  have hr_pos : 0 < r := by dsimp [r]; positivity
  let I : (Σ _ : ℕ, ℕ) → Set ℝ := fun p ↦
    Set.Icc ((p.2 : ℝ) / (p.1 : ℝ) - r) ((p.2 : ℝ) / (p.1 : ℝ) + r)
  let E : Set ℝ := ⋃ p ∈ S, I p
  have hS_sub : E ⊆ Set.Icc (0 : ℝ) 1 := by
    refine Set.iUnion₂_subset fun p hp x hx ↦ ?_
    rcases Finset.mem_sigma.mp hp with ⟨hq, hb⟩
    rcases Finset.mem_filter.mp hq with ⟨hqI, _⟩
    rcases Finset.mem_filter.mp hb with ⟨hbI, _⟩
    rw [Finset.mem_Icc] at hqI
    rw [Finset.mem_Ico] at hbI
    have hq_pos : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast (by omega : 0 < p.1)
    have hq_le_N : (p.1 : ℝ) ≤ (N : ℝ) := by
      have : p.1 ≤ N := hqI.2.trans (Nat.sqrt_le_self N)
      exact_mod_cast this
    have hr_le_inv : r ≤ 1 / (p.1 : ℝ) := by
      dsimp [r]
      exact one_div_le_one_div_of_le hq_pos (by linarith)
    have hb_ge1 : (1 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast hbI.1
    have hb_le : (p.2 : ℝ) ≤ (p.1 : ℝ) - 1 := by
      have : p.2 + 1 ≤ p.1 := hbI.2
      have h1 : ((p.2 + 1 : ℕ) : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast this
      push_cast at h1
      linarith
    have hlo : 0 ≤ (p.2 : ℝ) / (p.1 : ℝ) - r := by
      have h1 : 1 / (p.1 : ℝ) ≤ (p.2 : ℝ) / (p.1 : ℝ) :=
        div_le_div_of_nonneg_right hb_ge1 hq_pos.le
      linarith
    have hhi : (p.2 : ℝ) / (p.1 : ℝ) + r ≤ 1 := by
      have h1 : (p.2 : ℝ) / (p.1 : ℝ) ≤ 1 - 1 / (p.1 : ℝ) := by
        rw [show (1 : ℝ) - 1 / (p.1 : ℝ) = ((p.1 : ℝ) - 1) / (p.1 : ℝ) by
          field_simp [hq_pos.ne']]
        exact div_le_div_of_nonneg_right hb_le hq_pos.le
      linarith
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hE_meas : MeasurableSet E :=
    Finset.measurableSet_biUnion S fun _ _ ↦ measurableSet_Icc
  have hdisj : (S : Set (Σ _ : ℕ, ℕ)).PairwiseDisjoint I := by
    intro p₁ hp₁ p₂ hp₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_sigma.mp hp₁ with ⟨hq₁, hb₁⟩
    rcases Finset.mem_sigma.mp hp₂ with ⟨hq₂, hb₂⟩
    have hq₁I := (Finset.mem_filter.mp hq₁).1
    have hq₂I := (Finset.mem_filter.mp hq₂).1
    have hcop₁ := (Finset.mem_filter.mp hb₁).2
    have hcop₂ := (Finset.mem_filter.mp hb₂).2
    rw [Finset.mem_Icc] at hq₁I hq₂I
    have hq₁_pos : (0 : ℝ) < (p₁.1 : ℝ) := by exact_mod_cast (by omega : 0 < p₁.1)
    have hq₂_pos : (0 : ℝ) < (p₂.1 : ℝ) := by exact_mod_cast (by omega : 0 < p₂.1)
    have hcross_ne : (p₁.2 : ℤ) * (p₂.1 : ℤ) - (p₂.2 : ℤ) * (p₁.1 : ℤ) ≠ 0 := by
      intro h0
      have hnat : p₁.2 * p₂.1 = p₂.2 * p₁.1 := by exact_mod_cast sub_eq_zero.mp h0
      have hdvd1 : p₁.1 ∣ p₂.1 := hcop₁.symm.dvd_of_dvd_mul_left ⟨p₂.2, by linarith⟩
      have hdvd2 : p₂.1 ∣ p₁.1 := hcop₂.symm.dvd_of_dvd_mul_left ⟨p₁.2, by linarith⟩
      have hq_eq : p₁.1 = p₂.1 := Nat.dvd_antisymm hdvd1 hdvd2
      have hb_eq : p₁.2 = p₂.2 := by
        rw [hq_eq] at hnat
        exact Nat.eq_of_mul_eq_mul_right (by omega) hnat
      exact hne (Sigma.ext hq_eq (heq_of_eq hb_eq))
    have h1_le : (1 : ℝ) ≤ |((p₁.2 : ℤ) * (p₂.1 : ℤ) - (p₂.2 : ℤ) * (p₁.1 : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs hcross_ne
    have hsep : 1 / ((p₁.1 : ℝ) * (p₂.1 : ℝ)) ≤
        |(p₁.2 : ℝ) / (p₁.1 : ℝ) - (p₂.2 : ℝ) / (p₂.1 : ℝ)| := by
      rw [div_sub_div _ _ hq₁_pos.ne' hq₂_pos.ne', abs_div,
        abs_of_pos (mul_pos hq₁_pos hq₂_pos)]
      refine div_le_div_of_nonneg_right ?_ (mul_pos hq₁_pos hq₂_pos).le
      simpa [mul_comm] using h1_le
    have hprod_le : (p₁.1 : ℝ) * (p₂.1 : ℝ) ≤ (N : ℝ) := by
      have : p₁.1 * p₂.1 ≤ N := (Nat.mul_le_mul hq₁I.2 hq₂I.2).trans (by simpa [sq] using hM_sq_le)
      exact_mod_cast this
    have hinv_ge : 1 / (N : ℝ) ≤ 1 / ((p₁.1 : ℝ) * (p₂.1 : ℝ)) :=
      one_div_le_one_div_of_le (mul_pos hq₁_pos hq₂_pos) hprod_le
    have hclose : |(p₁.2 : ℝ) / (p₁.1 : ℝ) - (p₂.2 : ℝ) / (p₂.1 : ℝ)| ≤ 2 * r := by
      have h1 : |x - (p₁.2 : ℝ) / (p₁.1 : ℝ)| ≤ r :=
        abs_le.mpr ⟨by linarith [hx₁.1], by linarith [hx₁.2]⟩
      have h2 : |x - (p₂.2 : ℝ) / (p₂.1 : ℝ)| ≤ r :=
        abs_le.mpr ⟨by linarith [hx₂.1], by linarith [hx₂.2]⟩
      calc |(p₁.2 : ℝ) / (p₁.1 : ℝ) - (p₂.2 : ℝ) / (p₂.1 : ℝ)|
          = |((p₁.2 : ℝ) / (p₁.1 : ℝ) - x) + (x - (p₂.2 : ℝ) / (p₂.1 : ℝ))| := by ring_nf
        _ ≤ |(p₁.2 : ℝ) / (p₁.1 : ℝ) - x| + |x - (p₂.2 : ℝ) / (p₂.1 : ℝ)| := abs_add_le _ _
        _ = |x - (p₁.2 : ℝ) / (p₁.1 : ℝ)| + |x - (p₂.2 : ℝ) / (p₂.1 : ℝ)| := by rw [abs_sub_comm]
        _ ≤ r + r := add_le_add h1 h2
        _ = 2 * r := by ring
    have h2r_lt : 2 * r < 1 / (N : ℝ) := by
      dsimp [r]
      have : (2 : ℝ) / (100 * (N : ℝ)) = (1 / 50 : ℝ) * (1 / (N : ℝ)) := by ring
      rw [show 2 * (1 / (100 * (N : ℝ))) = (1 / 50 : ℝ) * (1 / (N : ℝ)) by ring]
      nlinarith [one_div_pos.mpr hN_pos]
    linarith
  have hS_card : S.card = ∑ q ∈ (Finset.Icc 3 M).filter Odd, Nat.totient q := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hq3 : 3 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    rw [Nat.totient_eq_card_coprime]
    congr 1
    ext b
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range, Nat.coprime_comm]
    constructor
    · rintro ⟨⟨_, hbq⟩, hcop⟩; exact ⟨hbq, hcop⟩
    · rintro ⟨hbq, hcop⟩
      refine ⟨⟨?_, hbq⟩, hcop⟩
      by_contra hb0
      have hb_eq : b = 0 := by omega
      rw [hb_eq, Nat.coprime_zero_right] at hcop
      omega
  have hcard_ge : (N : ℝ) / 64 ≤ (S.card : ℝ) := by
    have hM_sq_ge : (N : ℝ) / 4 ≤ (M : ℝ) ^ 2 := by
      have h1 : N ≤ 4 * M ^ 2 := by nlinarith
      have h2 : (N : ℝ) ≤ 4 * (M : ℝ) ^ 2 := by exact_mod_cast h1
      linarith
    rw [hS_card]
    linarith [sum_Icc_three_odd_totient_ge hM20]
  have hvol_E : ENNReal.ofReal (1 / 3200) ≤ volume E := by
    have hvol_eq : volume E = ∑ p ∈ S, volume (I p) :=
      MeasureTheory.measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_Icc
    have hvol_I : ∀ p ∈ S, volume (I p) = ENNReal.ofReal (2 * r) := fun p _ ↦ by
      dsimp [I]
      rw [Real.volume_Icc]
      congr 1
      ring
    rw [hvol_eq, Finset.sum_congr rfl hvol_I, Finset.sum_const, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (1 / 3200 : ℝ)
        = ((N : ℝ) / 64) * (2 * r) := by dsimp [r]; field_simp [hN_pos.ne']; ring
      _ ≤ (S.card : ℝ) * (2 * r) := mul_le_mul_of_nonneg_right hcard_ge (by positivity)
  have hpt : ∀ x ∈ E, (2 / 5 : ℝ) * (N : ℝ) ^ ((3 : ℝ) / 4) ≤ quadWeylMax N x := by
    intro x hx
    rcases Set.mem_iUnion₂.mp hx with ⟨p, hp, hxI⟩
    rcases Finset.mem_sigma.mp hp with ⟨hq, _⟩
    rcases Finset.mem_filter.mp hq with ⟨hqI, hq_odd⟩
    rw [Finset.mem_Icc] at hqI
    have hq_pos : (0 : ℝ) < (p.1 : ℝ) := by exact_mod_cast (by omega : 0 < p.1)
    have hq_le_sqrt : (p.1 : ℝ) ≤ Real.sqrt (N : ℝ) := by
      refine Real.le_sqrt_of_sq_le ?_
      have : p.1 ^ 2 ≤ N := (Nat.pow_le_pow_left hqI.2 2).trans hM_sq_le
      exact_mod_cast this
    have hx_abs : |x - ((p.2 : ℤ) : ℝ) / (p.1 : ℝ)| ≤ 1 / (100 * (N : ℝ)) := by
      rw [Int.cast_natCast]
      exact abs_le.mpr ⟨by linarith [hxI.1], by linarith [hxI.2]⟩
    have hweyl := quadWeylMax_ge_of_odd hN1 hq_odd hq_le_sqrt (p.2 : ℤ) hx_abs
    have hsqrt_le : Real.sqrt (p.1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) := by
      have h1 : Real.sqrt (p.1 : ℝ) ≤ Real.sqrt (Real.sqrt (N : ℝ)) :=
        Real.sqrt_le_sqrt hq_le_sqrt
      refine h1.trans_eq ?_
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le]
      norm_num
    have hdiv_ge : (N : ℝ) ^ ((3 : ℝ) / 4) ≤ (N : ℝ) / Real.sqrt (p.1 : ℝ) := by
      have hratio : (N : ℝ) ^ ((3 : ℝ) / 4) = (N : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 4) := by
        conv_rhs => arg 1; rw [← Real.rpow_one (N : ℝ)]
        rw [← Real.rpow_sub hN_pos]
        norm_num
      rw [hratio]
      exact div_le_div_of_nonneg_left hN_pos.le (Real.sqrt_pos.mpr hq_pos) hsqrt_le
    exact (mul_le_mul_of_nonneg_left hdiv_ge (by norm_num)).trans hweyl
  exact ⟨E, hS_sub, hE_meas, hvol_E, hpt⟩

/-- Failure of any $N^\beta$ maximal bound in $L^p([0, 1])$ for $\beta < 3 / 4$ and $p > 0$:
no constant $C > 0$ satisfies
$\left(\int_0^1 (\sup_t \|W_N(x, t)\|)^p \, dx\right)^{1 / p} \le C N^\beta$ for all $N \ge 1$. -/
theorem not_exists_quadWeylMax_Lp_bound_of_lt_three_quarters {p β : ℝ} (hp : 0 < p)
    (hβ : β < (3 : ℝ) / 4) :
    ¬ ∃ C > 0, ∀ N : ℕ, 1 ≤ N →
      (∫ x in (0 : ℝ)..1, (quadWeylMax N x) ^ p) ^ (1 / p) ≤ C * (N : ℝ) ^ β := by
  rintro ⟨C, hC, hupper⟩
  obtain ⟨c₁, hc₁, c₂, hc₂, N₀, hlarge⟩ := exists_large_measure_set_quadWeylMax_ge
  refine not_exists_rpow_le_const_mul_rpow
    (c := c₁ ^ (1 / p) * c₂) (C := C) (β := β) (γ := (3 : ℝ) / 4)
    (by positivity) hC hβ (max N₀ 1) fun N hN ↦ ?_
  have hN0 : N₀ ≤ N := (le_max_left N₀ 1).trans hN
  have hN1 : 1 ≤ N := (le_max_right N₀ 1).trans hN
  obtain ⟨E, hE_sub, hE_meas, hE_vol, hE_pt⟩ := hlarge N hN0
  let f : ℝ → ℝ := fun x ↦ (quadWeylMax N x) ^ p
  have hf_cont : Continuous f :=
    (continuous_quadWeylMax N).rpow_const fun _ ↦ Or.inr hp.le
  have hf_int_Icc : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume :=
    hf_cont.continuousOn.integrableOn_compact isCompact_Icc
  have hvol_lt_top : volume E < ⊤ :=
    (measure_mono hE_sub).trans_lt (by rw [Real.volume_Icc]; simp)
  have hvol_real : c₁ ≤ (volume E).toReal := by
    have := ENNReal.toReal_mono hvol_lt_top.ne hE_vol
    rwa [ENNReal.toReal_ofReal hc₁.le] at this
  have hE_int : c₁ * (c₂ * (N : ℝ) ^ ((3 : ℝ) / 4)) ^ p ≤ ∫ x in E, f x := by
    have hconst : ∫ _x in E, (c₂ * (N : ℝ) ^ ((3 : ℝ) / 4)) ^ p =
        (volume E).toReal * (c₂ * (N : ℝ) ^ ((3 : ℝ) / 4)) ^ p := by
      rw [setIntegral_const, smul_eq_mul, Measure.real]
    have hmono : ∫ _x in E, (c₂ * (N : ℝ) ^ ((3 : ℝ) / 4)) ^ p ≤ ∫ x in E, f x :=
      setIntegral_mono_on (integrableOn_const hvol_lt_top.ne) (hf_int_Icc.mono_set hE_sub)
        hE_meas fun x hx ↦ Real.rpow_le_rpow (by positivity) (hE_pt x hx) hp.le
    rw [hconst] at hmono
    exact (mul_le_mul_of_nonneg_right hvol_real (by positivity)).trans hmono
  have hint_ge : c₁ * (c₂ * (N : ℝ) ^ ((3 : ℝ) / 4)) ^ p ≤ ∫ x in (0 : ℝ)..1, f x := by
    have hIcc : ∫ x in E, f x ≤ ∫ x in Set.Icc (0 : ℝ) 1, f x :=
      setIntegral_mono_set hf_int_Icc
        (Filter.Eventually.of_forall fun x ↦ Real.rpow_nonneg (quadWeylMax_nonneg N x) p)
        hE_sub.eventuallySubset
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one] at hIcc
    exact hE_int.trans hIcc
  have hrpow := Real.rpow_le_rpow (by positivity) hint_ge (one_div_nonneg.mpr hp.le)
  have hlhs : (c₁ * (c₂ * (N : ℝ) ^ ((3 : ℝ) / 4)) ^ p) ^ (1 / p) =
      c₁ ^ (1 / p) * c₂ * (N : ℝ) ^ ((3 : ℝ) / 4) := by
    rw [Real.mul_rpow hc₁.le (by positivity), ← Real.rpow_mul (by positivity),
      mul_one_div_cancel hp.ne', Real.rpow_one, mul_assoc]
  rw [hlhs] at hrpow
  exact hrpow.trans (hupper N hN1)

/-! ### Part 2: Section 4.2 Jarník Bridges and Hausdorff Dimension Lower Bound -/

/-- Jarník's theorem on `UnitAddCircle`: for every $\beta > 0$,
$\dim_{\mathrm{H}}(\mathcal{J}_{\mathbb{T}}(\beta)) = \frac{2}{2 + \beta}$. -/
theorem jarnik_dimH_circle {β : ℝ} (hβ : 0 < β) :
    dimH (jarnikSetCircle β) = ENNReal.ofReal (2 / (2 + β)) :=
  dimH_jarnikSetCircle hβ

/-- Odd-denominator Jarník theorem on `UnitAddCircle`: for every $\beta > 0$,
$\dim_{\mathrm{H}}(\mathcal{J}_{\mathbb{T},\mathrm{odd}}(\beta)) = \frac{2}{2 + \beta}$. -/
theorem oddJarnik_dimH_circle {β : ℝ} (hβ : 0 < β) :
    dimH (oddJarnikSetCircle β) = ENNReal.ofReal (2 / (2 + β)) :=
  dimH_oddJarnikSetCircle hβ

/-- Inclusion of the odd-denominator Jarník set into the maximal divergence set: for every
$3 / 4 < \alpha < 1$ and every $\delta > 0$,
$\mathcal{J}_{\mathbb{T},\mathrm{odd}}\!\left(\frac{4\alpha - 3}{2(1 - \alpha)}\right) \subseteq
\mathcal{O}_{\alpha - \delta}$. -/
theorem oddJarnikSetCircle_subset_weylMaxDivergenceSet {α δ : ℝ} (hα1 : (3 : ℝ) / 4 < α)
    (hα2 : α < 1) (hδ : 0 < δ) :
    oddJarnikSetCircle ((4 * α - 3) / (2 * (1 - α))) ⊆
      weylMaxDivergenceSet (α - δ) := by
  set β : ℝ := (4 * α - 3) / (2 * (1 - α))
  set γ : ℝ := 1 / (2 * (1 - α))
  have h1α : 0 < 1 - α := sub_pos.mpr hα2
  have hβ_pos : 0 < β := div_pos (by linarith) (by linarith)
  have hγ_pos : 0 < γ := div_pos one_pos (by linarith)
  have h2β : 2 + β = γ := by
    dsimp [β, γ]
    field_simp [h1α.ne']
    ring
  intro x hx
  rw [oddJarnikSetCircle_eq_image] at hx
  rcases hx with ⟨u, hu, rfl⟩
  rw [mem_weylMaxDivergenceSet, Filter.frequently_atTop]
  intro M
  set c' : ℝ := (2 / 5 : ℝ) / (200 : ℝ) ^ (1 - α)
  have hc'_pos : 0 < c' := by dsimp [c']; positivity
  let M₁ : ℕ := max M (max 1 (Nat.ceil (c'⁻¹ ^ (1 / δ))))
  have hM₁_1 : 1 ≤ M₁ := (le_max_left 1 _).trans (le_max_right M _)
  have htend_γ : Tendsto (fun q : ℕ ↦ (q : ℝ) ^ γ / 100) atTop atTop :=
    (Filter.Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 100)
      ((tendsto_rpow_atTop hγ_pos).comp (tendsto_natCast_atTop_atTop (R := ℝ))))
  have htend_β : Tendsto (fun q : ℕ ↦ (q : ℝ) ^ β) atTop atTop :=
    (tendsto_rpow_atTop hβ_pos).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨Q₀, hQ₀⟩ :=
    ((htend_γ.eventually_ge_atTop (M₁ : ℝ)).and
      ((htend_β.eventually_ge_atTop (200 : ℝ)).and
        (Filter.eventually_ge_atTop 1))).exists_forall_of_atTop
  obtain ⟨r, hodd, hrQ, hr_approx⟩ :=
    exists_odd_den_ge_of_mem_oddJarnikSet hu Q₀
  set q : ℕ := r.den
  rcases hQ₀ q hrQ with ⟨hq_γ, hq_β, hq1⟩
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
  set N : ℕ := Nat.floor ((q : ℝ) ^ γ / 100)
  have hM₁_le_N : M₁ ≤ N := Nat.le_floor hq_γ
  have hM_le_N : M ≤ N := (le_max_left M _).trans hM₁_le_N
  have hN1 : 1 ≤ N := hM₁_1.trans hM₁_le_N
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have h100N_le : 100 * (N : ℝ) ≤ (q : ℝ) ^ γ := by
    have hfl : (N : ℝ) ≤ (q : ℝ) ^ γ / 100 := Nat.floor_le (by positivity)
    linarith
  have hqγ_le : (q : ℝ) ^ γ ≤ 200 * (N : ℝ) := by
    have hlt : (q : ℝ) ^ γ / 100 < (N : ℝ) + 1 := Nat.lt_floor_add_one _
    have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    linarith
  have hq_le_sqrt : (q : ℝ) ≤ Real.sqrt (N : ℝ) := by
    refine Real.le_sqrt_of_sq_le ?_
    have hq1R : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    have hq_sq_ge : (1 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
    have hq_split : (q : ℝ) ^ γ = (q : ℝ) ^ 2 * (q : ℝ) ^ β := by
      rw [← h2β, Real.rpow_add hq_pos, Real.rpow_two]
    have h2sq : (q : ℝ) ^ 2 + 1 ≤ (q : ℝ) ^ γ / 100 := by
      rw [hq_split]
      nlinarith
    have hlt : (q : ℝ) ^ γ / 100 < (N : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hx_approx : |u - (r.num : ℝ) / (q : ℝ)| ≤ 1 / (100 * (N : ℝ)) := by
    rw [← Rat.cast_def r]
    refine hr_approx.trans ?_
    rw [h2β, Real.rpow_neg hq_pos.le, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) h100N_le
  have hweyl := quadWeylMax_ge_of_odd hN1 hodd hq_le_sqrt r.num hx_approx
  have hsqrt_q_le : Real.sqrt (q : ℝ) ≤ (200 : ℝ) ^ (1 - α) * (N : ℝ) ^ (1 - α) := by
    have h1 := Real.rpow_le_rpow (by positivity) hqγ_le h1α.le
    rw [← Real.rpow_mul hq_pos.le,
      show γ * (1 - α) = 1 / 2 by dsimp [γ]; field_simp [h1α.ne'],
      ← Real.sqrt_eq_rpow, Real.mul_rpow (by positivity) hN_pos.le] at h1
    exact h1
  have hc'_bound : c' * (N : ℝ) ^ α ≤ (2 / 5 : ℝ) * ((N : ℝ) / Real.sqrt (q : ℝ)) := by
    have hdiv : (N : ℝ) / ((200 : ℝ) ^ (1 - α) * (N : ℝ) ^ (1 - α)) ≤
        (N : ℝ) / Real.sqrt (q : ℝ) :=
      div_le_div_of_nonneg_left hN_pos.le (Real.sqrt_pos.mpr hq_pos) hsqrt_q_le
    calc c' * (N : ℝ) ^ α
        = (2 / 5 : ℝ) * ((N : ℝ) / ((200 : ℝ) ^ (1 - α) * (N : ℝ) ^ (1 - α))) := by
          dsimp [c']
          have hNα : (N : ℝ) / (N : ℝ) ^ (1 - α) = (N : ℝ) ^ α := by
            conv_lhs => arg 1; rw [← Real.rpow_one (N : ℝ)]
            rw [← Real.rpow_sub hN_pos]
            congr 1; ring
          rw [div_mul_eq_div_div_swap, hNα, div_mul_eq_mul_div, mul_div_assoc]
      _ ≤ (2 / 5 : ℝ) * ((N : ℝ) / Real.sqrt (q : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiv (by norm_num)
  have hN_δ : c'⁻¹ ≤ (N : ℝ) ^ δ := by
    have hN_ge_ceil : c'⁻¹ ^ (1 / δ) ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr
        ((le_max_right 1 _).trans ((le_max_right M _).trans hM₁_le_N)))
    have h := Real.rpow_le_rpow (Real.rpow_nonneg (inv_nonneg.mpr hc'_pos.le) _) hN_ge_ceil hδ.le
    rwa [← Real.rpow_mul (inv_nonneg.mpr hc'_pos.le), one_div_mul_cancel hδ.ne',
      Real.rpow_one] at h
  have hfinal : (N : ℝ) ^ (α - δ) ≤ c' * (N : ℝ) ^ α := by
    have h1 : (1 : ℝ) ≤ c' * (N : ℝ) ^ δ := by
      have := mul_le_mul_of_nonneg_left hN_δ hc'_pos.le
      rwa [mul_inv_cancel₀ hc'_pos.ne'] at this
    calc (N : ℝ) ^ (α - δ)
        = 1 * (N : ℝ) ^ (α - δ) := (one_mul _).symm
      _ ≤ (c' * (N : ℝ) ^ δ) * (N : ℝ) ^ (α - δ) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hN_pos.le _)
      _ = c' * ((N : ℝ) ^ δ * (N : ℝ) ^ (α - δ)) := by ring
      _ = c' * (N : ℝ) ^ α := by
          rw [← Real.rpow_add hN_pos, add_sub_cancel]
  refine ⟨N, hM_le_N, ?_⟩
  rw [quadWeylMaxCircle_coe]
  exact hfinal.trans (hc'_bound.trans hweyl)

/-- Hausdorff dimension lower bound for the maximal divergence set on `UnitAddCircle`:
for every $\alpha \in [3 / 4, 1]$,
$4(1 - \alpha) \le \dim_{\mathrm{H}}(\mathcal{O}_{\alpha})$. -/
theorem dimH_weylMaxDivergenceSet_ge {α : ℝ} (hα1 : (3 : ℝ) / 4 ≤ α) (hα2 : α ≤ 1) :
    ENNReal.ofReal (4 * (1 - α)) ≤ dimH (weylMaxDivergenceSet α) := by
  rcases eq_or_lt_of_le hα2 with rfl | hα_lt
  · simp
  · have hstep : ∀ ε : ℝ, 0 < ε → ε < 1 - α →
        ENNReal.ofReal (4 * (1 - (α + ε))) ≤ dimH (weylMaxDivergenceSet α) := by
      intro ε hε hε_lt
      set α' : ℝ := α + ε
      have hα'1 : (3 : ℝ) / 4 < α' := by dsimp [α']; linarith
      have hα'2 : α' < 1 := by dsimp [α']; linarith
      have h1α' : 0 < 1 - α' := sub_pos.mpr hα'2
      set β' : ℝ := (4 * α' - 3) / (2 * (1 - α'))
      have hβ'_pos : 0 < β' := div_pos (by linarith) (by linarith)
      have hsub := oddJarnikSetCircle_subset_weylMaxDivergenceSet hα'1 hα'2 hε
      rw [show α' - ε = α by dsimp [α']; ring] at hsub
      have hdim := (oddJarnik_dimH_circle hβ'_pos).ge.trans (dimH_mono hsub)
      have hcalc : 2 / (2 + β') = 4 * (1 - α') := by
        dsimp [β']
        have h2 : 2 + (4 * α' - 3) / (2 * (1 - α')) = 1 / (2 * (1 - α')) := by
          field_simp [h1α'.ne']
          ring
        rw [h2]
        field_simp [h1α'.ne']
        ring
      rwa [hcalc] at hdim
    by_cases htop : dimH (weylMaxDivergenceSet α) = ⊤
    · rw [htop]; exact le_top
    · rw [ENNReal.ofReal_le_iff_le_toReal htop]
      by_contra hlt
      push Not at hlt
      set d : ℝ := (dimH (weylMaxDivergenceSet α)).toReal
      set ε : ℝ := min ((1 - α) / 2) ((4 * (1 - α) - d) / 8)
      have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
      have hε_lt : ε < 1 - α := (min_le_left _ _).trans_lt (by linarith)
      have hle := (ENNReal.ofReal_le_iff_le_toReal htop).mp (hstep ε hε_pos hε_lt)
      have hε_bound : ε ≤ (4 * (1 - α) - d) / 8 := min_le_right _ _
      linarith

/-- Hausdorff dimension lower bound for the maximal divergence set on $[0, 1]$:
for every $\alpha \in [3 / 4, 1]$,
$4(1 - \alpha) \le \dim_{\mathrm{H}}(\mathcal{O}_{\alpha}^{\mathbb{R}})$. -/
theorem dimH_weylMaxDivergenceSetReal_ge {α : ℝ} (hα1 : (3 : ℝ) / 4 ≤ α) (hα2 : α ≤ 1) :
    ENNReal.ofReal (4 * (1 - α)) ≤ dimH (weylMaxDivergenceSetReal α) := by
  rw [← dimH_coe_unitAddCircle_image_eq, weylMaxDivergenceSet_eq_coe_image]
  exact dimH_weylMaxDivergenceSet_ge hα1 hα2

end Papers.arxiv_2011_09885
end
end
