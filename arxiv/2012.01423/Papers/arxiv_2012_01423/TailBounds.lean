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

public import Papers.arxiv_2012_01423.BesselBounds

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Odd-Order Bessel Tail Bound and Geometric Majorant

Tail bound $B_m$, hyperbolic closed form, geometric majorant $\mathcal{H}_m$, Lemma 1
inequalities, relative asymptotic expansion, odd-order tail majoration, positive period-$6$
Bessel jump constant, and decimal enclosures for $B_1$, $B_2$, and $B_{10}$ in R. B. Paris,
*On some F\'ejer-type trigonometric sums* (`arXiv:2012.01423v1`). All declarations live strictly
in `namespace Papers.arxiv_2012_01423`.

## Main declarations

* **Tail bound $B_m$**: `fejerTailBound`, `fejerTailBound_def`, `hasSum_fejerTailBound`,
  `fejerTailBound_eq_two_sinh_sub`, `fejerTailBound_eq_add_succ`, `fejerTailBound_pos`,
  `strictAnti_fejerTailBound`, `fejerTailBound_lt_fejerTailBound_iff`,
  `fejerTailBound_le_fejerTailBound_iff`, `fejerTailBound_inj`, `tendsto_fejerTailBound_atTop`.
* **Odd-order Bessel tails**: `summable_besselJ_odd_tail`, `two_mul_tsum_besselJ_odd_tail_lt`,
  `two_mul_tsum_besselJ_six_add_three_bounds`.
* **Geometric majorant $\mathcal{H}_m$ and Lemma 1**: `fejerTailMajorant`,
  `fejerTailMajorant_def`, `fejerTailMajorant_two`, `fejerTailMajorant_le_two`,
  `fejerTailBound_sub_one_lt_of_one_le`, `fejerTailBound_sub_one_lt`,
  `isBigO_fejerTailBound_rel_atTop`, `two_mul_fejerTailBound_sub_one_lt_besselJ_one_mul_sin`.
* **Table 1 numerical enclosures**: `fejerTailBound_enclosure`, `fejerTailBound_one_bounds`,
  `fejerTailBound_two_bounds`, `fejerTailBound_ten_bounds`.

## Source correspondence

From `FejerSums.tex` (`arXiv:2012.01423v1`):
* §4, Lemma 1 `\label{e43b}`, `\label{e43c}` (lines 385–424):
  `fejerTailBound`, `fejerTailBound_eq_two_sinh_sub`, `two_mul_tsum_besselJ_odd_tail_lt`,
  `isBigO_fejerTailBound_rel_atTop`, `fejerTailMajorant`, `fejerTailBound_sub_one_lt`,
  `two_mul_fejerTailBound_sub_one_lt_besselJ_one_mul_sin`.
* §4, Table 1 (lines 487–494): `fejerTailBound_one_bounds`, `fejerTailBound_two_bounds`,
  `fejerTailBound_ten_bounds`.
* §5, `\label{e52}` (line 570): `two_mul_tsum_besselJ_six_add_three_bounds`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2012_01423

open Filter Set Asymptotics Real
open scoped Nat Topology Real

/-! ### Tail bound $B_m$ and odd-order Bessel tail majoration -/

/-- The odd-order Bessel tail bound $B_m = \sum_{k=m+1}^\infty \frac{2^{-2k}}{(2k+1)!}$,
indexed by $k \in \mathbb{N}$ starting at $m + 1$. -/
def fejerTailBound (m : ℕ) : ℝ :=
  ∑' k : ℕ, (4 : ℝ)⁻¹ ^ (m + 1 + k) / (2 * (m + 1 + k) + 1).factorial

/-- Unfolds `fejerTailBound` to its defining infinite series. -/
theorem fejerTailBound_def (m : ℕ) :
    fejerTailBound m =
      ∑' k : ℕ, (4 : ℝ)⁻¹ ^ (m + 1 + k) / (2 * (m + 1 + k) + 1).factorial := by rfl

private lemma hasSum_two_sinh_half :
    HasSum (fun k : ℕ ↦ (4 : ℝ)⁻¹ ^ k / (2 * k + 1).factorial) (2 * sinh (1 / 2)) :=
  ((Real.hasSum_sinh (1 / 2)).mul_left 2).congr_fun fun k ↦ by
    rw [pow_succ, pow_mul, show (1 / 2 : ℝ) ^ 2 = (4 : ℝ)⁻¹ by norm_num]; ring

/-- `HasSum` representation of `fejerTailBound m`. -/
theorem hasSum_fejerTailBound (m : ℕ) :
    HasSum (fun k : ℕ ↦ (4 : ℝ)⁻¹ ^ (m + 1 + k) / (2 * (m + 1 + k) + 1).factorial)
      (fejerTailBound m) := by
  have hsum : Summable
      (fun k : ℕ ↦ (4 : ℝ)⁻¹ ^ (m + 1 + k) / (2 * (m + 1 + k) + 1).factorial) := by
    simpa [Nat.add_comm] using (summable_nat_add_iff (m + 1)).mpr hasSum_two_sinh_half.summable
  exact hsum.hasSum

/-- Closed-form hyperbolic identity
$B_m = 2\sinh(1/2) - \sum_{k=0}^m \frac{2^{-2k}}{(2k+1)!}$. -/
theorem fejerTailBound_eq_two_sinh_sub (m : ℕ) :
    fejerTailBound m = 2 * sinh (1 / 2) -
      ∑ k ∈ Finset.range (m + 1), (2 : ℝ) ^ (-(2 * (k : ℤ))) / (2 * k + 1).factorial := by
  have hshift := (hasSum_nat_add_iff' (m + 1)).mpr hasSum_two_sinh_half
  rw [(hasSum_fejerTailBound m).unique (hshift.congr_fun fun k ↦ by rw [Nat.add_comm])]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [zpow_neg, zpow_mul, zpow_natCast, show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num, inv_pow]

/-- One-step recurrence $B_m = \frac{4^{-(m+1)}}{(2m+3)!} + B_{m+1}$. -/
theorem fejerTailBound_eq_add_succ (m : ℕ) :
    fejerTailBound m = (4 : ℝ)⁻¹ ^ (m + 1) / (2 * m + 3).factorial + fejerTailBound (m + 1) := by
  rw [fejerTailBound_def, (hasSum_fejerTailBound m).summable.tsum_eq_zero_add]
  refine congrArg₂ (· + ·)
    (by rw [Nat.add_zero, show 2 * (m + 1) + 1 = 2 * m + 3 by omega]) ?_
  rw [fejerTailBound_def]
  exact tsum_congr fun k ↦ by rw [show m + 1 + (k + 1) = m + 1 + 1 + k by omega]

/-- Positivity $B_m > 0$ for every $m \in \mathbb{N}$. -/
theorem fejerTailBound_pos (m : ℕ) : 0 < fejerTailBound m :=
  Summable.tsum_pos (hasSum_fejerTailBound m).summable (fun _ ↦ by positivity) 0 (by positivity)

/-- Strict decrease of the tail bound sequence $m \mapsto B_m$. -/
theorem strictAnti_fejerTailBound : StrictAnti fejerTailBound :=
  strictAnti_nat_of_succ_lt fun m ↦ by
    rw [fejerTailBound_eq_add_succ m]
    linarith [show (0 : ℝ) < (4 : ℝ)⁻¹ ^ (m + 1) / (2 * m + 3).factorial by positivity]

@[simp, grind =]
theorem fejerTailBound_lt_fejerTailBound_iff {m n : ℕ} :
    fejerTailBound m < fejerTailBound n ↔ n < m := strictAnti_fejerTailBound.lt_iff_gt

@[simp, grind =]
theorem fejerTailBound_le_fejerTailBound_iff {m n : ℕ} :
    fejerTailBound m ≤ fejerTailBound n ↔ n ≤ m := strictAnti_fejerTailBound.le_iff_ge

@[simp, grind =]
theorem fejerTailBound_inj {m n : ℕ} : fejerTailBound m = fejerTailBound n ↔ m = n :=
  strictAnti_fejerTailBound.injective.eq_iff

/-- Decay $B_m \to 0$ as $m \to \infty$. -/
theorem tendsto_fejerTailBound_atTop : Tendsto fejerTailBound atTop (𝓝 0) := by
  have hpart := hasSum_two_sinh_half.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hlim : Tendsto (fun m : ℕ ↦ 2 * sinh (1 / 2) -
      ∑ k ∈ Finset.range (m + 1), (4 : ℝ)⁻¹ ^ k / (2 * k + 1).factorial) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := 2 * sinh (1 / 2))).sub hpart
  refine hlim.congr fun m ↦ ?_
  rw [fejerTailBound_eq_two_sinh_sub]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [zpow_neg, zpow_mul, zpow_natCast, show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num, inv_pow]

/-- Summability of the odd-order unit-argument Bessel tail $k \mapsto J_{2(m+1+k)+1}(1)$. -/
theorem summable_besselJ_odd_tail (m : ℕ) :
    Summable (fun k : ℕ ↦ besselJ (2 * (m + 1 + k) + 1) 1) :=
  (summable_besselJ_arith_one (a := 2) (by omega) (2 * m + 3)).congr fun k ↦ by
    congr 1; push_cast; ring

/-- Strict majoration $2 \sum_{k=m+1}^\infty J_{2k+1}(1) < B_m$ for every $m \in \mathbb{N}$. -/
theorem two_mul_tsum_besselJ_odd_tail_lt (m : ℕ) :
    2 * (∑' k : ℕ, besselJ (2 * (m + 1 + k) + 1) 1) < fejerTailBound m := by
  rw [← tsum_mul_left, fejerTailBound_def]
  have hterm (k : ℕ) : 2 * besselJ (2 * (m + 1 + k) + 1) 1 <
      (4 : ℝ)⁻¹ ^ (m + 1 + k) / (2 * (m + 1 + k) + 1).factorial := by
    set N : ℕ := 2 * (m + 1 + k) + 1
    rw [show (2 : ℝ) * ((m : ℝ) + 1 + k) + 1 = (N : ℝ) by dsimp [N]; push_cast; ring]
    have hlt := besselJ_one_lt_two_rpow_neg_div_Gamma (ν := (N : ℝ))
      (by linarith [N.cast_nonneg (α := ℝ)])
    have hrhs : 2 * ((2 : ℝ) ^ (-(N : ℝ)) / Gamma (1 + (N : ℝ))) =
        (4 : ℝ)⁻¹ ^ (m + 1 + k) / N.factorial := by
      rw [add_comm (1 : ℝ) (N : ℝ), Gamma_nat_eq_factorial N, ← mul_div_assoc]; congr 1
      rw [show -(N : ℝ) = -1 - ((2 * (m + 1 + k) : ℕ) : ℝ) by dsimp [N]; push_cast; ring,
        rpow_sub two_pos, rpow_natCast, pow_mul 2 2, show (2 : ℝ) ^ 2 = 4 by norm_num, inv_pow]
      norm_num; ring
    linarith
  exact Summable.tsum_lt_tsum (i := 0) (fun k ↦ (hterm k).le) (hterm 0)
    ((summable_besselJ_odd_tail m).mul_left 2) (hasSum_fejerTailBound m).summable

/-! ### Geometric majorant $\mathcal{H}_m$, Lemma 1, and numerical enclosures -/

/-- Geometric majorant
$\mathcal{H}_m = \frac{4^{-m}}{(2m)!}\,\frac{16 m^2}{16 m^2 - 1}$ for $(2m + 1) B_{m-1}$. -/
def fejerTailMajorant (m : ℕ) : ℝ :=
  (4 : ℝ)⁻¹ ^ m / (2 * m).factorial * (16 * (m : ℝ) ^ 2 / (16 * (m : ℝ) ^ 2 - 1))

/-- Unfolds `fejerTailMajorant` to its defining closed-form expression. -/
theorem fejerTailMajorant_def (m : ℕ) :
    fejerTailMajorant m =
      (4 : ℝ)⁻¹ ^ m / (2 * m).factorial * (16 * (m : ℝ) ^ 2 / (16 * (m : ℝ) ^ 2 - 1)) := by rfl

@[simp, grind =]
theorem fejerTailMajorant_two : fejerTailMajorant 2 = 1 / 378 := by
  norm_num [fejerTailMajorant_def, Nat.factorial]

/-- For every $m \ge 2$, $\mathcal{H}_m \le \mathcal{H}_2 = 1 / 378$. -/
theorem fejerTailMajorant_le_two {m : ℕ} (hm : 2 ≤ m) : fejerTailMajorant m ≤ 1 / 378 := by
  rw [← fejerTailMajorant_two]
  refine (antitoneOn_nat_Ici_of_succ_le fun k hk ↦ ?_)
    (show (1 : ℕ) ≤ 2 by omega) (show (1 : ℕ) ≤ m by omega) hm
  rw [fejerTailMajorant_def, fejerTailMajorant_def]
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have hd1 : 0 < 16 * (k : ℝ) ^ 2 - 1 := by nlinarith
  have hd2 : 0 < 16 * ((k + 1 : ℕ) : ℝ) ^ 2 - 1 := by push_cast; nlinarith
  exact mul_le_mul
    (div_le_div₀ (by positivity)
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k))
      (by positivity) (Nat.cast_le.mpr (Nat.factorial_le (by omega))))
    (by rw [div_le_div_iff₀ hd2 hd1]; push_cast; nlinarith)
    (div_nonneg (by positivity) hd2.le) (by positivity)

private lemma odd_tail_term_succ (n : ℕ) :
    (4 : ℝ)⁻¹ ^ (n + 1) / (2 * (n + 1) + 1).factorial =
      ((4 : ℝ)⁻¹ ^ n / (2 * n + 1).factorial) /
        (4 * ((2 * n + 2 : ℕ) : ℝ) * ((2 * n + 3 : ℕ) : ℝ)) := by
  have hf : (2 * (n + 1) + 1).factorial =
      (2 * n + 3) * ((2 * n + 2) * (2 * n + 1).factorial) := by
    rw [show 2 * (n + 1) + 1 = (2 * n + 2) + 1 by omega, Nat.factorial_succ,
      show 2 * n + 2 = (2 * n + 1) + 1 by omega, Nat.factorial_succ]
  rw [hf, pow_succ]
  have h1 : ((2 * n + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  have h2 : ((2 * n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have h3 : ((2 * n + 1).factorial : ℝ) ≠ 0 := by positivity
  push_cast at h1 h2 ⊢; field_simp [h1, h2, h3]

/-- Upper bound $B_{m-1} < \frac{\mathcal{H}_m}{2m + 1}$ for every $m \ge 1$. -/
theorem fejerTailBound_sub_one_lt_of_one_le {m : ℕ} (hm : 1 ≤ m) :
    fejerTailBound (m - 1) < fejerTailMajorant m / (2 * m + 1) := by
  have hm1 : m - 1 + 1 = m := by omega
  let u : ℕ → ℝ := fun r ↦ (4 : ℝ)⁻¹ ^ (m + r) / (2 * (m + r) + 1).factorial
  let q : ℝ := (16 * (m : ℝ) ^ 2)⁻¹
  let v : ℕ → ℝ := fun r ↦ ((4 : ℝ)⁻¹ ^ m / (2 * m + 1).factorial) * q ^ r
  have hm_real : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q < 1 := inv_lt_one_of_one_lt₀ (by nlinarith)
  have huv_le (r : ℕ) : u r ≤ v r := by
    induction r with
    | zero => simp [u, v]
    | succ r ih =>
      have hu_step : u (r + 1) =
          u r / (4 * ((2 * (m + r) + 2 : ℕ) : ℝ) * ((2 * (m + r) + 3 : ℕ) : ℝ)) := by
        simpa [u, Nat.add_assoc] using odd_tail_term_succ (m + r)
      calc u (r + 1)
          ≤ u r / (16 * (m : ℝ) ^ 2) := by
            rw [hu_step]
            exact div_le_div_of_nonneg_left (by dsimp [u]; positivity) (by positivity)
              (by push_cast; nlinarith)
        _ ≤ v r * q := by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right ih hq0
        _ = v (r + 1) := by dsimp [v]; rw [pow_succ]; ring
  have huv1 : u 1 < v 1 := by
    have hu_step : u 1 = u 0 / (4 * ((2 * m + 2 : ℕ) : ℝ) * ((2 * m + 3 : ℕ) : ℝ)) := by
      simpa [u] using odd_tail_term_succ m
    dsimp [v, q]; rw [pow_one, hu_step]; dsimp [u]
    exact (div_lt_div_of_pos_left (by positivity) (by positivity)
      (by push_cast; nlinarith)).trans_eq (div_eq_mul_inv _ _)
  have hv_target : ((4 : ℝ)⁻¹ ^ m / (2 * m + 1).factorial) * (1 - q)⁻¹ =
      fejerTailMajorant m / (2 * m + 1) := by
    rw [fejerTailMajorant_def, Nat.factorial_succ (2 * m)]; dsimp [q]
    have hd1 : 16 * (m : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
    have hd2 : (m : ℝ) ≠ 0 := by positivity
    have hd3 : (2 : ℝ) * m + 1 ≠ 0 := by positivity
    have hd4 : ((2 * m).factorial : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [hd1, hd2, hd3, hd4]
  have hv_sum : HasSum v (fejerTailMajorant m / (2 * m + 1)) :=
    hv_target ▸ (hasSum_geometric_of_lt_one hq0 hq1).mul_left _
  rw [fejerTailBound_def, hm1, ← hv_sum.tsum_eq]
  exact Summable.tsum_lt_tsum (i := 1) huv_le huv1
    (by simpa [u, hm1] using (hasSum_fejerTailBound (m - 1)).summable) hv_sum.summable

/-- Upper bound $B_{m-1} < \frac{\mathcal{H}_m}{2m + 1}$ for $m \ge 2$. -/
theorem fejerTailBound_sub_one_lt {m : ℕ} (hm : 2 ≤ m) :
    fejerTailBound (m - 1) < fejerTailMajorant m / (2 * m + 1) :=
  fejerTailBound_sub_one_lt_of_one_le (by omega)

/-- Tight enclosure $0.0391267 < 2\sum_{j=0}^\infty J_{6j+3}(1) < 0.0391268$ for the positive
period-$6$ Bessel sum governing the jump of $S_n^{(4)}$ near $2\pi/3$. -/
theorem two_mul_tsum_besselJ_six_add_three_bounds :
    0.0391267 < 2 * ∑' j : ℕ, besselJ (6 * j + 3) 1 ∧
      2 * ∑' j : ℕ, besselJ (6 * j + 3) 1 < 0.0391268 := by
  have hsum : Summable (fun j : ℕ ↦ besselJ (6 * j + 3) 1) := by
    simpa using summable_besselJ_arith_one (a := 6) (by omega) 3
  rw [hsum.tsum_eq_zero_add, show besselJ (6 * (0 : ℕ) + 3) 1 = besselJ 3 1 by norm_num]
  have htail_pos : 0 < ∑' j : ℕ, besselJ (6 * (j + 1 : ℕ) + 3) 1 :=
    Summable.tsum_pos (hsum.comp_injective Nat.succ_injective)
      (fun _ ↦ (besselJ_one_pos (by positivity)).le) 0 (besselJ_one_pos (by positivity))
  have hinj : Function.Injective (fun j : ℕ ↦ 3 * j) := fun _ _ h ↦
    Nat.eq_of_mul_eq_mul_left (by omega) h
  have hsub : ∑' j : ℕ, besselJ (6 * (j + 1 : ℕ) + 3) 1 ≤
      ∑' k : ℕ, besselJ (2 * ((3 : ℕ) + 1 + k) + 1) 1 :=
    Summable.tsum_le_tsum_of_inj (fun j : ℕ ↦ 3 * j) hinj
      (fun _ _ ↦ (besselJ_one_pos (by positivity)).le)
      (fun j ↦ le_of_eq (by congr 1; push_cast; ring))
      (hsum.comp_injective Nat.succ_injective) (summable_besselJ_odd_tail 3)
  have hb3 : fejerTailBound 3 < 2e-8 :=
    (fejerTailBound_sub_one_lt (m := 4) (by omega)).trans
      (by norm_num [fejerTailMajorant_def, Nat.factorial])
  have hodd := two_mul_tsum_besselJ_odd_tail_lt 3
  exact ⟨by linarith [besselJ_three_one_tight.1], by linarith [besselJ_three_one_tight.2]⟩

/-- Relative asymptotic expansion $B_m / \frac{4^{-(m+1)}}{(2m+3)!} - 1 = O(m^{-2})$ as
$m \to \infty$. -/
theorem isBigO_fejerTailBound_rel_atTop :
    (fun m : ℕ ↦ fejerTailBound m / ((4 : ℝ)⁻¹ ^ (m + 1) / (2 * m + 3).factorial) - 1)
      =O[atTop] (fun m : ℕ ↦ ((m : ℝ) ^ 2)⁻¹) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  let t : ℝ := (4 : ℝ)⁻¹ ^ (m + 1) / (2 * m + 3).factorial
  have ht : 0 < t := by dsimp [t]; positivity
  have hlo : t < fejerTailBound m := by
    rw [fejerTailBound_eq_add_succ m]; dsimp [t]; linarith [fejerTailBound_pos (m + 1)]
  have hhi := fejerTailBound_sub_one_lt_of_one_le (m := m + 1) (by omega)
  simp only [Nat.add_sub_cancel] at hhi
  have hmaj : fejerTailMajorant (m + 1) / (2 * ((m + 1 : ℕ) : ℝ) + 1) =
      t * (16 * ((m + 1 : ℕ) : ℝ) ^ 2 / (16 * ((m + 1 : ℕ) : ℝ) ^ 2 - 1)) := by
    rw [fejerTailMajorant_def]; dsimp [t]
    rw [show 2 * m + 3 = (2 * (m + 1)) + 1 by omega, Nat.factorial_succ]
    have hne1 : ((2 * (m + 1)).factorial : ℝ) ≠ 0 := by positivity
    have hne2 : (2 : ℝ) * ((m + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    push_cast at hne2 ⊢; field_simp [hne1, hne2]
  rw [hmaj] at hhi
  have hm_real : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hpos_rel : 0 < fejerTailBound m / t - 1 := sub_pos.mpr ((one_lt_div ht).mpr hlo)
  have hdiv : fejerTailBound m / t <
      16 * ((m + 1 : ℕ) : ℝ) ^ 2 / (16 * ((m + 1 : ℕ) : ℝ) ^ 2 - 1) := (div_lt_iff₀' ht).mpr hhi
  have hd : 0 < 16 * ((m + 1 : ℕ) : ℝ) ^ 2 - 1 := by push_cast; nlinarith
  have hlt_rel : fejerTailBound m / t - 1 < 1 / (16 * ((m + 1 : ℕ) : ℝ) ^ 2 - 1) := by
    have hid : 16 * ((m + 1 : ℕ) : ℝ) ^ 2 / (16 * ((m + 1 : ℕ) : ℝ) ^ 2 - 1) - 1 =
        1 / (16 * ((m + 1 : ℕ) : ℝ) ^ 2 - 1) := by field_simp [hd.ne']; ring
    linarith
  rw [one_mul, Real.norm_of_nonneg hpos_rel.le, Real.norm_of_nonneg (by positivity)]
  refine hlt_rel.le.trans ?_; rw [one_div]
  exact inv_anti₀ (by positivity) (by push_cast; nlinarith)

/-- Strict inequality $2 B_{m-1} < J_1(1) \sin\left(\frac{\pi}{2m+1}\right)$ for $m \ge 2$. -/
theorem two_mul_fejerTailBound_sub_one_lt_besselJ_one_mul_sin {m : ℕ} (hm : 2 ≤ m) :
    2 * fejerTailBound (m - 1) < besselJ 1 1 * sin (π / (2 * m + 1)) := by
  have hm_real : (2 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm
  have hden : (0 : ℝ) < 2 * m + 1 := by positivity
  have hsin : 2 / (2 * (m : ℝ) + 1) ≤ sin (π / (2 * m + 1)) := by
    have hj := mul_le_sin (div_nonneg pi_pos.le hden.le)
      (div_le_div_of_nonneg_left pi_pos.le two_pos (by linarith))
    rwa [show 2 / π * (π / (2 * (m : ℝ) + 1)) = 2 / (2 * (m : ℝ) + 1) by
      field_simp [pi_pos.ne', hden.ne']] at hj
  calc 2 * fejerTailBound (m - 1)
      < 2 * (fejerTailMajorant m / (2 * m + 1)) := by linarith [fejerTailBound_sub_one_lt hm]
    _ ≤ 2 * ((1 / 378 : ℝ) / (2 * m + 1)) := by gcongr; exact fejerTailMajorant_le_two hm
    _ < besselJ 1 1 * (2 / (2 * m + 1)) := by
        rw [show 2 * ((1 / 378 : ℝ) / (2 * m + 1)) = (1 / 378 : ℝ) * (2 / (2 * m + 1)) by ring]
        gcongr; linarith [besselJ_one_one_bounds.1]
    _ ≤ besselJ 1 1 * sin (π / (2 * m + 1)) :=
        mul_le_mul_of_nonneg_left hsin (besselJ_one_pos zero_le_one).le

/-- Generic three-term enclosure lemma for $B_m$ using the geometric majorant remainder bound
$B_{m+3} < \mathcal{H}_{m+4} / (2(m+4) + 1)$. -/
theorem fejerTailBound_enclosure (m : ℕ) (lo hi : ℝ)
    (hlo : lo < ∑ k ∈ Finset.range 3, (4 : ℝ)⁻¹ ^ (m + 1 + k) / (2 * (m + 1 + k) + 1).factorial)
    (hhi : (∑ k ∈ Finset.range 3, (4 : ℝ)⁻¹ ^ (m + 1 + k) / (2 * (m + 1 + k) + 1).factorial) +
      fejerTailMajorant (m + 4) / (2 * (m + 4) + 1) < hi) :
    lo < fejerTailBound m ∧ fejerTailBound m < hi := by
  have heq : fejerTailBound m =
      (∑ k ∈ Finset.range 3, (4 : ℝ)⁻¹ ^ (m + 1 + k) / (2 * (m + 1 + k) + 1).factorial) +
        fejerTailBound (m + 3) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      fejerTailBound_eq_add_succ m, fejerTailBound_eq_add_succ (m + 1),
      fejerTailBound_eq_add_succ (m + 2)]
    simp only [Nat.add_zero]
    rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega, show m + 1 + 1 = m + 2 by omega,
      show 2 * (m + 2) + 1 = 2 * (m + 1) + 3 by omega, show m + 2 + 1 = m + 3 by omega,
      show 2 * (m + 3) + 1 = 2 * (m + 2) + 3 by omega]; ring
  have hpos := fejerTailBound_pos (m + 3)
  have hrem := fejerTailBound_sub_one_lt_of_one_le (m := m + 4) (by omega)
  rw [show m + 4 - 1 = m + 3 by omega] at hrem
  push_cast at hhi hrem; exact ⟨by linarith, by linarith⟩

/-- Tight decimal enclosure $5.23944 \times 10^{-4} < B_1 < 5.23945 \times 10^{-4}$. -/
theorem fejerTailBound_one_bounds :
    5.23944e-4 < fejerTailBound 1 ∧ fejerTailBound 1 < 5.23945e-4 :=
  fejerTailBound_enclosure 1 5.23944e-4 5.23945e-4
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Finset.sum_range_succ, fejerTailMajorant_def, Nat.factorial])

/-- Tight decimal enclosure $3.11098 \times 10^{-6} < B_2 < 3.11099 \times 10^{-6}$. -/
theorem fejerTailBound_two_bounds :
    3.11098e-6 < fejerTailBound 2 ∧ fejerTailBound 2 < 3.11099e-6 :=
  fejerTailBound_enclosure 2 3.11098e-6 3.11099e-6
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Finset.sum_range_succ, fejerTailMajorant_def, Nat.factorial])

/-- Tight decimal enclosure $9.22628 \times 10^{-30} < B_{10} < 9.22629 \times 10^{-30}$. -/
theorem fejerTailBound_ten_bounds :
    9.22628e-30 < fejerTailBound 10 ∧ fejerTailBound 10 < 9.22629e-30 :=
  fejerTailBound_enclosure 10 9.22628e-30 9.22629e-30
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Finset.sum_range_succ, fejerTailMajorant_def, Nat.factorial])

end Papers.arxiv_2012_01423

end
