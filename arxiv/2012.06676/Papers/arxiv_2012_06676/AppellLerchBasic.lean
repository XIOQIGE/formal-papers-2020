module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank Garvan, "A new approach to the Dyson
   rank conjectures", arXiv:2012.06676, https://arxiv.org/abs/2012.06676, DOI:
   https://doi.org/10.1007/s11139-021-00530-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_06676.Defs

import PaperLib.NumberTheory.QSeries.ThetaFactorization
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Basic Identities for Appell–Lerch Sums and Jacobi Theta Functions

This module proves the fundamental transformation identities for the Hickerson–Mortenson
Appell–Lerch sum $m(x, q, z)$, the Kronecker bilateral sum, and Weierstrass's three-term
Jacobi theta identity used in Frank Garvan's paper *"A new approach to the Dyson rank
conjectures"* (`arXiv:2012.06676`, Eqs. `(eq:mid1a)`–`(eq:mid1d)` and `(eq:weier)`).
All proofs use standard Lean axioms only.

## Main results

* `appellM_mul_q`: quasi-periodicity $m(x, q, q z) = m(x, q, z)$.
* `appellM_inv`: inversion symmetry $m(x, q, z) = x^{-1} m(x^{-1}, q, z^{-1})$.
* `appellM_q_mul`: shift identity $m(q x, q, z) = 1 - x m(x, q, z)$.
* `appellM_sub`: change-of-base identity expressing $m(x, q, z_1) - m(x, q, z_0)$ as a
  quotient of Jacobi theta products.
* `tsum_kronecker`: Kronecker bilateral sum
  $\sum_{n \in \mathbb{Z}} (-1)^n q^{n(n+1)/2} / (1 - a q^n) = (q; q)_\infty^3 / j(a; q)$.
* `weierstrass_three_term`: Weierstrass three-term Jacobi theta identity.
-/

namespace Papers.arxiv_2012_06676

open Complex Filter Metric Set Topology

public section

/-! ### Private analytic and algebraic helpers -/

private lemma one_sub_zpow_mul_ne_zero {w q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hjw : jTheta w q ≠ 0) (r : ℤ) : 1 - q ^ r * w ≠ 0 := by
  intro h
  have h1 : q ^ r * w = 1 := sub_eq_zero.mp h |>.symm
  have hw : w = q ^ (-r) := by
    calc w = q ^ (-r) * (q ^ r * w) := by
          rw [← mul_assoc, ← zpow_add₀ hq0, neg_add_cancel, zpow_zero, one_mul]
      _ = q ^ (-r) := by rw [h1, mul_one]
  exact hjw (hw ▸ jTheta_zpow_eq_zero hq hq0 (-r))

private lemma neg_one_zpow_sub_one (r : ℤ) : (-1 : ℂ) ^ (r - 1) = -((-1 : ℂ) ^ r) := by
  have h : (-1 : ℂ) ^ r = (-1 : ℂ) ^ (r - 1) * (-1 : ℂ) := by
    rw [← zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0), sub_add_cancel]
  rw [h]; ring

private lemma neg_one_zpow_add_one (r : ℤ) : (-1 : ℂ) ^ (r + 1) = -((-1 : ℂ) ^ r) := by
  rw [zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0)]; ring

private lemma tri_shift_sub_one (n : ℤ) :
    (n - 1) * (n - 1 - 1) / 2 + (n - 1) = n * (n - 1) / 2 := by
  have h : (n - 1) * (n - 1 - 1) + (n - 1) * 2 = n * (n - 1) := by ring
  omega

private lemma tri_shift_add_one (r : ℤ) :
    (r + 1) * (r + 1 - 1) / 2 = r * (r - 1) / 2 + r := by
  have h : (r + 1) * (r + 1 - 1) = r * (r - 1) + r * 2 := by ring
  omega

private lemma summable_norm_tri_nat {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hb0 : 0 ≤ b) :
    Summable fun n : ℕ => a ^ (n * (n - 1) / 2) * b ^ n := by
  have htend : Tendsto (fun k : ℕ => a ^ k * b) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ha0 ha1).mul_const b
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp htend (1 / 2) (by norm_num)).imp
    fun K hK => hK K le_rfl
  have hKb : a ^ K * b ≤ 1 / 2 := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg ha0 K) hb0)] at hK
    exact hK.le
  have hgeom : Summable fun n : ℕ => (1 / 2 : ℝ) ^ n :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  rw [← summable_nat_add_iff (2 * K + 1)]
  refine (hgeom.comp_injective (add_left_injective (2 * K + 1))).of_nonneg_of_le
    (fun n => mul_nonneg (pow_nonneg ha0 _) (pow_nonneg hb0 _)) fun n => ?_
  dsimp only [Function.comp_apply]
  set m : ℕ := n + (2 * K + 1)
  have hle : K * m ≤ m * (m - 1) / 2 := by
    have hm1 : 2 * K ≤ m - 1 := by omega
    have h1 : 2 * (K * m) ≤ m * (m - 1) := by
      calc 2 * (K * m) = m * (2 * K) := by ring
        _ ≤ m * (m - 1) := Nat.mul_le_mul_left m hm1
    omega
  calc a ^ (m * (m - 1) / 2) * b ^ m
      ≤ a ^ (K * m) * b ^ m :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ha0 ha1.le hle) (pow_nonneg hb0 m)
    _ = (a ^ K * b) ^ m := by rw [pow_mul, mul_pow]
    _ ≤ (1 / 2 : ℝ) ^ m := pow_le_pow_left₀ (mul_nonneg (pow_nonneg ha0 K) hb0) hKb m

private lemma summable_norm_tri_int {q : ℂ} (z : ℂ) (hq : ‖q‖ < 1) :
    Summable fun r : ℤ => ‖q‖ ^ (r * (r - 1) / 2) * ‖z‖ ^ r := by
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨?_, ?_⟩
  · have h1 := summable_norm_tri_nat (norm_nonneg q) hq (norm_nonneg z)
    refine h1.congr fun n => ?_
    have heq : ((n : ℤ) * ((n : ℤ) - 1) / 2) = ((n * (n - 1) / 2 : ℕ) : ℤ) := by
      cases n with
      | zero => simp
      | succ m =>
        have : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
        rw [this, Nat.add_sub_cancel]
        norm_cast
    rw [heq, zpow_natCast, zpow_natCast]
  · have h1 := summable_norm_tri_nat (norm_nonneg q) hq (inv_nonneg.mpr (norm_nonneg z))
    refine h1.of_nonneg_of_le (fun n => mul_nonneg (zpow_nonneg (norm_nonneg q) _)
      (zpow_nonneg (norm_nonneg z) _)) fun n => ?_
    have heq : ((-(n : ℤ)) * (-(n : ℤ) - 1) / 2) = ((n * (n + 1) / 2 : ℕ) : ℤ) := by
      have hmul : (-(n : ℤ)) * (-(n : ℤ) - 1) = ((n * (n + 1) : ℕ) : ℤ) := by push_cast; ring
      rw [hmul]; norm_cast
    rw [heq, zpow_natCast, zpow_neg, zpow_natCast, ← inv_pow]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (inv_nonneg.mpr (norm_nonneg z)) n)
    refine pow_le_pow_of_le_one (norm_nonneg q) hq.le ?_
    exact Nat.div_le_div_right (Nat.mul_le_mul_left n (by omega))

private lemma exists_bound_one_sub_zpow {q w : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hden : ∀ r : ℤ, 1 - q ^ r * w ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℤ, c ≤ ‖1 - q ^ r * w‖ := by
  by_cases hw : w = 0
  · refine ⟨1, zero_lt_one, fun r => by simp [hw]⟩
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have htend_pos : Tendsto (fun n : ℕ => ‖q‖ ^ n * ‖w‖) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hqpos.le hq).mul_const ‖w‖
  obtain ⟨R₁, hR₁⟩ := Metric.tendsto_atTop.mp htend_pos (1 / 2) (by norm_num)
  have htend_neg : Tendsto (fun n : ℕ => ‖q‖ ^ n * (2 * ‖w‖⁻¹)) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hqpos.le hq).mul_const (2 * ‖w‖⁻¹)
  obtain ⟨R₂, hR₂⟩ := Metric.tendsto_atTop.mp htend_neg 1 zero_lt_one
  let R : ℕ := max R₁ R₂
  let S : Finset ℤ := Finset.Icc (-(R : ℤ)) (R : ℤ)
  have hS : S.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  let m : ℝ := S.inf' hS (fun r => ‖1 - q ^ r * w‖)
  have hm : 0 < m := by
    rw [Finset.lt_inf'_iff]
    intro r _
    exact norm_pos_iff.mpr (hden r)
  refine ⟨min (1 / 2) m, lt_min (by norm_num) hm, fun r => ?_⟩
  by_cases hr : r ∈ S
  · exact le_trans (min_le_right _ _) (Finset.inf'_le _ hr)
  · refine le_trans (min_le_left _ _) ?_
    simp only [S, Finset.mem_Icc, not_and_or, not_le] at hr
    rcases hr with hr_lt | hr_gt
    · let n : ℕ := (-r).toNat
      have hn : -(n : ℤ) = r := by omega
      have hnR : R₂ ≤ n := by omega
      have hlt := hR₂ n hnR
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hqpos.le n)
        (mul_nonneg zero_le_two (inv_nonneg.mpr (norm_nonneg w))))] at hlt
      have h2 : 2 ≤ ‖q ^ r * w‖ := by
        rw [← hn, norm_mul, norm_zpow, zpow_neg, zpow_natCast]
        have hqn : 0 < ‖q‖ ^ n := pow_pos hqpos n
        have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
        have h3 : 2 * ‖q‖ ^ n ≤ ‖w‖ := by
          have := mul_le_mul_of_nonneg_right hlt.le hwn.le
          rw [mul_assoc, mul_assoc, inv_mul_cancel₀ hwn.ne', mul_one, one_mul] at this
          linarith
        calc (2 : ℝ) = 2 * ‖q‖ ^ n * (‖q‖ ^ n)⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ hqn.ne', mul_one]
          _ ≤ ‖w‖ * (‖q‖ ^ n)⁻¹ := mul_le_mul_of_nonneg_right h3 (inv_nonneg.mpr hqn.le)
          _ = (‖q‖ ^ n)⁻¹ * ‖w‖ := mul_comm _ _
      have htri : ‖q ^ r * w‖ - ‖(1 : ℂ)‖ ≤ ‖1 - q ^ r * w‖ := by
        simpa [norm_sub_rev] using norm_sub_norm_le (q ^ r * w) (1 : ℂ)
      rw [norm_one] at htri
      linarith
    · let n : ℕ := r.toNat
      have hn : (n : ℤ) = r := by omega
      have hnR : R₁ ≤ n := by omega
      have hlt := hR₁ n hnR
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hqpos.le n)
        (norm_nonneg w))] at hlt
      have hhalf : ‖q ^ r * w‖ ≤ 1 / 2 := by
        rw [← hn, norm_mul, norm_zpow, zpow_natCast]
        exact hlt.le
      have htri : ‖(1 : ℂ)‖ - ‖q ^ r * w‖ ≤ ‖1 - q ^ r * w‖ := norm_sub_norm_le (1 : ℂ) _
      rw [norm_one] at htri
      linarith

private lemma summable_appellM_term {x q z : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hden : ∀ r : ℤ, 1 - q ^ r * x * z ≠ 0) :
    Summable fun r : ℤ =>
      (-1 : ℂ) ^ r * q ^ (r * (r - 1) / 2) * z ^ r / (1 - q ^ (r - 1) * x * z) := by
  have hden' : ∀ r : ℤ, 1 - q ^ r * (q⁻¹ * x * z) ≠ 0 := by
    intro r
    have h1 : q ^ r * (q⁻¹ * x * z) = q ^ (r - 1) * x * z := by
      rw [sub_eq_add_neg, zpow_add₀ hq0, zpow_neg_one]; ring
    rw [h1]
    exact hden (r - 1)
  obtain ⟨c, hc0, hc⟩ := exists_bound_one_sub_zpow hq hq0 hden'
  have hsum := (summable_norm_tri_int z hq).mul_left c⁻¹
  refine Summable.of_norm_bounded (g := fun r : ℤ => c⁻¹ * (‖q‖ ^ (r * (r - 1) / 2) * ‖z‖ ^ r))
    hsum fun r => ?_
  have hcr : c ≤ ‖1 - q ^ (r - 1) * x * z‖ := by
    have h1 : q ^ r * (q⁻¹ * x * z) = q ^ (r - 1) * x * z := by
      rw [sub_eq_add_neg, zpow_add₀ hq0, zpow_neg_one]; ring
    simpa [h1] using hc r
  rw [norm_div, norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
    norm_zpow, norm_zpow, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hc0 hcr)
    (mul_nonneg (zpow_nonneg (norm_nonneg q) _) (zpow_nonneg (norm_nonneg z) _))

/-! ### Part 1: Basic Appell–Lerch transformation identities (`eq:mid1a`–`eq:mid1c`) -/

/-- Quasi-periodicity of the Appell–Lerch sum in `z`: $m(x, q, q z) = m(x, q, z)$
(Eq. `(eq:mid1a)`). -/
theorem appellM_mul_q {x q z : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hz : z ≠ 0) :
    appellM x q (q * z) = appellM x q z := by
  rw [appellM_def, appellM_def]
  have hj : jTheta (q * z) q = -z⁻¹ * jTheta z q := by
    simpa [zpow_one, zpow_neg_one] using jTheta_zpow_mul hq hq0 hz 1
  rw [hj]
  have hshift :
      (∑' r : ℤ, (-1 : ℂ) ^ r * q ^ (r * (r - 1) / 2) * (q * z) ^ r /
          (1 - q ^ (r - 1) * x * (q * z))) =
        (-z⁻¹) * ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n * (n - 1) / 2) * z ^ n /
          (1 - q ^ (n - 1) * x * z) := by
    rw [← (Equiv.subRight (1 : ℤ)).tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    simp only [Equiv.subRight_apply]
    have hden : q ^ (n - 1 - 1) * x * (q * z) = q ^ (n - 1) * x * z := by
      calc q ^ (n - 1 - 1) * x * (q * z)
          = (q ^ (n - 1 - 1) * q) * x * z := by ring
        _ = q ^ (n - 1) * x * z := by rw [← zpow_add_one₀ hq0, sub_add_cancel]
    have hnum : (-1 : ℂ) ^ (n - 1) * q ^ ((n - 1) * (n - 1 - 1) / 2) * (q * z) ^ (n - 1) =
        -z⁻¹ * ((-1 : ℂ) ^ n * q ^ (n * (n - 1) / 2) * z ^ n) := by
      rw [neg_one_zpow_sub_one, mul_zpow, ← mul_assoc,
        show -((-1 : ℂ) ^ n) * q ^ ((n - 1) * (n - 1 - 1) / 2) * q ^ (n - 1) * z ^ (n - 1) =
          -((-1 : ℂ) ^ n) * (q ^ ((n - 1) * (n - 1 - 1) / 2) * q ^ (n - 1)) * z ^ (n - 1) by ring,
        ← zpow_add₀ hq0, tri_shift_sub_one,
        show z ^ (n - 1) = z⁻¹ * z ^ n by
          rw [sub_eq_add_neg, zpow_add₀ hz, zpow_neg_one, mul_comm]]
      ring
    rw [hden, hnum, mul_div_assoc]
  rw [hshift, mul_inv, mul_comm (-z⁻¹)⁻¹ (jTheta z q)⁻¹, mul_assoc (jTheta z q)⁻¹,
    ← mul_assoc (-z⁻¹)⁻¹, inv_mul_cancel₀ (neg_ne_zero.mpr (inv_ne_zero hz)), one_mul]

/-- Inversion symmetry of the Appell–Lerch sum: $m(x, q, z) = x^{-1} m(x^{-1}, q, z^{-1})$
(Eq. `(eq:mid1b)`). -/
theorem appellM_inv {x q z : ℂ} (hq0 : q ≠ 0) (hx : x ≠ 0) (hz : z ≠ 0) :
    appellM x q z = x⁻¹ * appellM x⁻¹ q z⁻¹ := by
  rw [appellM_def, appellM_def, jTheta_inv hz]
  have hshift :
      (∑' r : ℤ, (-1 : ℂ) ^ r * q ^ (r * (r - 1) / 2) * (z⁻¹) ^ r /
          (1 - q ^ (r - 1) * x⁻¹ * z⁻¹)) =
        (-x * z⁻¹) * ∑' k : ℤ, (-1 : ℂ) ^ k * q ^ (k * (k - 1) / 2) * z ^ k /
          (1 - q ^ (k - 1) * x * z) := by
    rw [← (Equiv.subLeft (2 : ℤ)).tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    simp only [Equiv.subLeft_apply]
    have hpow1 : (-1 : ℂ) ^ (2 - k) = (-1 : ℂ) ^ k := by
      have h1 : (-1 : ℂ) ^ (2 - k) = (-1 : ℂ) ^ (2 : ℤ) * (-1 : ℂ) ^ (-k) := by
        rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
      rw [h1, zpow_neg, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_mul, ← inv_zpow, inv_neg,
        inv_one]
    have htri : (2 - k) * (2 - k - 1) / 2 + (k - 1) = k * (k - 1) / 2 := by
      have h1 : (2 - k) * (2 - k - 1) + (k - 1) * 2 = k * (k - 1) := by ring
      omega
    have hfac : q ^ (2 - k - 1) * x⁻¹ * z⁻¹ = (q ^ (k - 1) * x * z)⁻¹ := by
      rw [show (2 - k - 1 : ℤ) = -(k - 1) by omega, zpow_neg, mul_inv, mul_inv]
    have hnz : q ^ (k - 1) * x * z ≠ 0 :=
      mul_ne_zero (mul_ne_zero (zpow_ne_zero _ hq0) hx) hz
    have hden_eq : 1 - q ^ (2 - k - 1) * x⁻¹ * z⁻¹ =
        -(q ^ (k - 1) * x * z)⁻¹ * (1 - q ^ (k - 1) * x * z) := by
      rw [hfac, mul_sub, mul_one, neg_mul, inv_mul_cancel₀ hnz]
      ring
    rw [hden_eq, hpow1, inv_zpow, ← zpow_neg, show -(2 - k) = k - 2 by omega,
      div_mul_eq_div_div, div_neg, div_inv_eq_mul, mul_div_assoc]
    rw [show -((-1 : ℂ) ^ k * q ^ ((2 - k) * (2 - k - 1) / 2) * z ^ (k - 2) *
        (q ^ (k - 1) * x * z)) =
        -x * z⁻¹ * ((-1 : ℂ) ^ k * q ^ (k * (k - 1) / 2) * z ^ k) by
      have hqmul : q ^ ((2 - k) * (2 - k - 1) / 2) * q ^ (k - 1) = q ^ (k * (k - 1) / 2) := by
        rw [← zpow_add₀ hq0, htri]
      have hzmul : z ^ (k - 2) * z = z⁻¹ * z ^ k := by
        calc z ^ (k - 2) * z = z ^ (k - 2 + 1) := (zpow_add_one₀ hz (k - 2)).symm
          _ = z ^ (-1 + k) := by congr 1; omega
          _ = z⁻¹ * z ^ k := by rw [zpow_add₀ hz, zpow_neg_one]
      calc -((-1 : ℂ) ^ k * q ^ ((2 - k) * (2 - k - 1) / 2) * z ^ (k - 2) *
            (q ^ (k - 1) * x * z))
          = -x * ((-1 : ℂ) ^ k * (q ^ ((2 - k) * (2 - k - 1) / 2) * q ^ (k - 1)) *
              (z ^ (k - 2) * z)) := by ring
        _ = -x * ((-1 : ℂ) ^ k * q ^ (k * (k - 1) / 2) * (z⁻¹ * z ^ k)) := by
              rw [hqmul, hzmul]
        _ = -x * z⁻¹ * ((-1 : ℂ) ^ k * q ^ (k * (k - 1) / 2) * z ^ k) := by ring]
    rw [mul_div_assoc, mul_div_assoc]
  rw [hshift, mul_inv]
  have hcancel : x⁻¹ * ((jTheta z q)⁻¹ * (-z⁻¹)⁻¹ * (-x * z⁻¹)) = (jTheta z q)⁻¹ := by
    have hzx : (-z⁻¹)⁻¹ * (-x * z⁻¹) = x := by
      rw [inv_neg, inv_inv]
      field_simp [hz]
    calc x⁻¹ * ((jTheta z q)⁻¹ * (-z⁻¹)⁻¹ * (-x * z⁻¹))
        = (jTheta z q)⁻¹ * (x⁻¹ * ((-z⁻¹)⁻¹ * (-x * z⁻¹))) := by ring
      _ = (jTheta z q)⁻¹ * (x⁻¹ * x) := by rw [hzx]
      _ = (jTheta z q)⁻¹ := by rw [inv_mul_cancel₀ hx, mul_one]
  calc (jTheta z q)⁻¹ * _ = (x⁻¹ * ((jTheta z q)⁻¹ * (-z⁻¹)⁻¹ * (-x * z⁻¹))) * _ := by
        rw [hcancel]
    _ = _ := by ring

/-- Shift identity in the first argument: $m(q x, q, z) = 1 - x m(x, q, z)$ (Eq. `(eq:mid1c)`). -/
theorem appellM_q_mul {x q z : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hz : z ≠ 0)
    (hjz : jTheta z q ≠ 0) (hjxz : jTheta (x * z) q ≠ 0) :
    appellM (q * x) q z = 1 - x * appellM x q z := by
  have hden : ∀ r : ℤ, 1 - q ^ r * x * z ≠ 0 := fun r => by
    simpa [mul_assoc] using one_sub_zpow_mul_ne_zero hq hq0 hjxz r
  have hsum1 : Summable fun r : ℤ =>
      (-1 : ℂ) ^ r * q ^ (r * (r - 1) / 2) * z ^ r / (1 - q ^ r * x * z) := by
    refine (summable_appellM_term hq hq0 (x := q * x) (z := z) fun r => ?_).congr fun r => ?_
    · have h1 : q ^ r * (q * x) * z = q ^ (r + 1) * x * z := by
        rw [zpow_add_one₀ hq0]; ring
      rw [h1]; exact hden (r + 1)
    · have h1 : q ^ (r - 1) * (q * x) * z = q ^ r * x * z := by
        calc q ^ (r - 1) * (q * x) * z = (q ^ (r - 1) * q) * x * z := by ring
          _ = q ^ r * x * z := by rw [← zpow_add_one₀ hq0, sub_add_cancel]
      rw [h1]
  have hsum2 : Summable fun r : ℤ =>
      x * ((-1 : ℂ) ^ (r + 1) * q ^ ((r + 1) * (r + 1 - 1) / 2) * z ^ (r + 1) /
        (1 - q ^ r * x * z)) := by
    have h0 := (summable_appellM_term hq hq0 hden).comp_injective (add_left_injective (1 : ℤ))
    refine (h0.mul_left x).congr fun r => ?_
    simp [add_sub_cancel_right]
  have hadd : appellM (q * x) q z + x * appellM x q z = 1 := by
    rw [appellM_def, appellM_def]
    have hrew1 : (∑' r : ℤ, (-1 : ℂ) ^ r * q ^ (r * (r - 1) / 2) * z ^ r /
        (1 - q ^ (r - 1) * (q * x) * z)) =
        ∑' r : ℤ, (-1 : ℂ) ^ r * q ^ (r * (r - 1) / 2) * z ^ r / (1 - q ^ r * x * z) := by
      refine tsum_congr fun r => ?_
      have h1 : q ^ (r - 1) * (q * x) * z = q ^ r * x * z := by
        calc q ^ (r - 1) * (q * x) * z = (q ^ (r - 1) * q) * x * z := by ring
          _ = q ^ r * x * z := by rw [← zpow_add_one₀ hq0, sub_add_cancel]
      rw [h1]
    have hrew2 : x * (∑' r : ℤ, (-1 : ℂ) ^ r * q ^ (r * (r - 1) / 2) * z ^ r /
        (1 - q ^ (r - 1) * x * z)) =
        ∑' r : ℤ, x * ((-1 : ℂ) ^ (r + 1) * q ^ ((r + 1) * (r + 1 - 1) / 2) * z ^ (r + 1) /
          (1 - q ^ r * x * z)) := by
      rw [← (Equiv.addRight (1 : ℤ)).tsum_eq, ← tsum_mul_left]
      exact tsum_congr fun r => by simp [Equiv.addRight]
    have hcomb :
        (∑' r : ℤ, (-1 : ℂ) ^ r * q ^ (r * (r - 1) / 2) * z ^ r / (1 - q ^ r * x * z)) +
          (∑' r : ℤ, x * ((-1 : ℂ) ^ (r + 1) * q ^ ((r + 1) * (r + 1 - 1) / 2) * z ^ (r + 1) /
            (1 - q ^ r * x * z))) =
        jTheta z q := by
      rw [← hsum1.tsum_add hsum2, jTheta_eq_tsum hq hz]
      refine tsum_congr fun r => ?_
      rw [neg_one_zpow_add_one, tri_shift_add_one, zpow_add₀ hq0, zpow_add_one₀ hz]
      have hd := hden r
      field_simp [hd]
      ring
    rw [mul_left_comm x (jTheta z q)⁻¹, ← mul_add, hrew1, hrew2, hcomb, inv_mul_cancel₀ hjz]
  exact eq_sub_of_add_eq hadd

/-! ### Part 2: Regularized Appell–Lerch numerator and theta factorization -/

private noncomputable def jThetaQuot (q w : ℂ) : ℂ :=
  TauCeti.qPochhammerInf q q *
    ((∏' n : ℕ, (1 - q ^ (n + 1) * w)) * ∏' n : ℕ, (1 - q ^ (n + 1) * w⁻¹))

private lemma one_sub_mul_jThetaQuot {q : ℂ} (hq : ‖q‖ < 1) (w : ℂ) :
    (1 - w) * jThetaQuot q w = jTheta w q := by
  rw [jThetaQuot, jTheta_def, TauCeti.qTheta_eq_mul_tprod_mul_tprod hq w]
  ring

private lemma jThetaQuot_one {q : ℂ} (hq : ‖q‖ < 1) :
    jThetaQuot q 1 = (TauCeti.qPochhammerInf q q) ^ 3 := by
  have h1 : (∏' n : ℕ, (1 - q ^ (n + 1) * (1 : ℂ))) = TauCeti.qPochhammerInf q q := by
    rw [TauCeti.tprod_one_sub_pow_mul_eq hq 1, mul_one, TauCeti.qPochhammerInf_def]
  rw [jThetaQuot, inv_one, h1]
  ring

private lemma differentiableOn_jThetaQuot {q : ℂ} (hq : ‖q‖ < 1) :
    DifferentiableOn ℂ (jThetaQuot q) {0}ᶜ := by
  have h1 : DifferentiableOn ℂ (fun w : ℂ => ∏' n : ℕ, (1 - q ^ (n + 1) * w)) {0}ᶜ :=
    TauCeti.differentiableOn_tprod_one_sub_pow_mul isOpen_compl_singleton
      (differentiableOn_const q) (fun _ _ => hq) differentiableOn_id
  have h2 : DifferentiableOn ℂ (fun w : ℂ => ∏' n : ℕ, (1 - q ^ (n + 1) * w⁻¹)) {0}ᶜ :=
    TauCeti.differentiableOn_tprod_one_sub_pow_mul isOpen_compl_singleton
      (differentiableOn_const q) (fun _ _ => hq) (differentiableOn_id.inv fun _ hx => hx)
  exact (differentiableOn_const _).mul (h1.mul h2)

private noncomputable def appellTerm (q z x : ℂ) (r : ℤ) : ℂ :=
  -q ^ (r * (r - 1) / 2 + (r - 1) * (r - 2) / 2) * z ^ r * (x * z) ^ (r - 1) *
    jThetaQuot q (q ^ (r - 1) * x * z)

private lemma appellTerm_eq_div {q z x : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hx : x ≠ 0)
    (hz : z ≠ 0) (r : ℤ) (hden : 1 - q ^ (r - 1) * x * z ≠ 0) :
    appellTerm q z x r =
      (-1 : ℂ) ^ r * q ^ (r * (r - 1) / 2) * z ^ r * jTheta (x * z) q /
        (1 - q ^ (r - 1) * x * z) := by
  rw [eq_div_iff hden, appellTerm]
  have hmul : appellTerm q z x r * (1 - q ^ (r - 1) * x * z) =
      -q ^ (r * (r - 1) / 2 + (r - 1) * (r - 2) / 2) * z ^ r * (x * z) ^ (r - 1) *
        jTheta (q ^ (r - 1) * (x * z)) q := by
    rw [appellTerm]
    have hq1 := one_sub_mul_jThetaQuot hq (q ^ (r - 1) * x * z)
    calc -q ^ (r * (r - 1) / 2 + (r - 1) * (r - 2) / 2) * z ^ r * (x * z) ^ (r - 1) *
            jThetaQuot q (q ^ (r - 1) * x * z) * (1 - q ^ (r - 1) * x * z)
        = -q ^ (r * (r - 1) / 2 + (r - 1) * (r - 2) / 2) * z ^ r * (x * z) ^ (r - 1) *
            ((1 - q ^ (r - 1) * x * z) * jThetaQuot q (q ^ (r - 1) * x * z)) := by ring
      _ = -q ^ (r * (r - 1) / 2 + (r - 1) * (r - 2) / 2) * z ^ r * (x * z) ^ (r - 1) *
            jTheta (q ^ (r - 1) * (x * z)) q := by rw [hq1, mul_assoc (q ^ (r - 1))]
  rw [← appellTerm, hmul, jTheta_zpow_mul hq hq0 (mul_ne_zero hx hz) (r - 1)]
  have hsub : (r - 1) - 1 = r - 2 := by omega
  rw [hsub]
  have hqpow : q ^ (r * (r - 1) / 2 + (r - 1) * (r - 2) / 2) * q ^ (-((r - 1) * (r - 2) / 2)) =
      q ^ (r * (r - 1) / 2) := by
    rw [← zpow_add₀ hq0, add_neg_cancel_right]
  have hxzpow : (x * z) ^ (r - 1) * (x * z) ^ (-(r - 1)) = 1 := by
    rw [← zpow_add₀ (mul_ne_zero hx hz), add_neg_cancel, zpow_zero]
  have hsign : -((-1 : ℂ) ^ (r - 1)) = (-1 : ℂ) ^ r := by
    rw [neg_one_zpow_sub_one, neg_neg]
  calc -q ^ (r * (r - 1) / 2 + (r - 1) * (r - 2) / 2) * z ^ r * (x * z) ^ (r - 1) *
        ((-1 : ℂ) ^ (r - 1) * q ^ (-((r - 1) * (r - 2) / 2)) * (x * z) ^ (-(r - 1)) *
          jTheta (x * z) q)
      = -((-1 : ℂ) ^ (r - 1)) *
          (q ^ (r * (r - 1) / 2 + (r - 1) * (r - 2) / 2) * q ^ (-((r - 1) * (r - 2) / 2))) *
          z ^ r * ((x * z) ^ (r - 1) * (x * z) ^ (-(r - 1))) * jTheta (x * z) q := by ring
    _ = (-1 : ℂ) ^ r * q ^ (r * (r - 1) / 2) * z ^ r * jTheta (x * z) q := by
          rw [hsign, hqpow, hxzpow, mul_one]

private noncomputable def appellNum (q z x : ℂ) : ℂ :=
  ∑' r : ℤ, appellTerm q z x r

private lemma appellNum_eq_mul_appellM {q z x : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hx : x ≠ 0)
    (hz : z ≠ 0) (hjz : jTheta z q ≠ 0) (hjxz : jTheta (x * z) q ≠ 0) :
    appellNum q z x = jTheta z q * jTheta (x * z) q * appellM x q z := by
  rw [appellNum, appellM_def, mul_comm (jTheta z q) (jTheta (x * z) q), mul_assoc,
    ← mul_assoc (jTheta z q), mul_inv_cancel₀ hjz, one_mul, ← tsum_mul_left]
  refine tsum_congr fun r => ?_
  have hden : 1 - q ^ (r - 1) * x * z ≠ 0 := by
    simpa [mul_assoc] using one_sub_zpow_mul_ne_zero hq hq0 hjxz (r - 1)
  rw [appellTerm_eq_div hq hq0 hx hz r hden]
  ring

private lemma appellNum_inv {q z : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hz : z ≠ 0) :
    appellNum q z z⁻¹ = -z * (TauCeti.qPochhammerInf q q) ^ 3 := by
  rw [appellNum, tsum_eq_single (1 : ℤ)]
  · simp [appellTerm, inv_mul_cancel₀ hz, jThetaQuot_one hq]
  · intro r hr
    have hqne : q ^ (r - 1) ≠ 1 := by
      intro h1
      have hnorm : ‖q‖ ^ (r - 1) = 1 := by rw [← norm_zpow, h1, norm_one]
      have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
      have hr0 : r - 1 ≠ 0 := sub_ne_zero.mpr hr
      rcases lt_or_gt_of_ne hr0 with hlt | hgt
      · have hgt1 : 1 < ‖q‖ ^ (r - 1) := by
          rw [show r - 1 = -((1 - r).toNat : ℤ) by omega, zpow_neg, zpow_natCast]
          exact (one_lt_inv₀ (pow_pos hqpos _)).mpr (pow_lt_one₀ hqpos.le hq (by omega))
        linarith
      · have hlt1 : ‖q‖ ^ (r - 1) < 1 := by
          rw [show r - 1 = ((r - 1).toNat : ℤ) by omega, zpow_natCast]
          exact pow_lt_one₀ hqpos.le hq (by omega)
        linarith
    have hden : 1 - q ^ (r - 1) * z⁻¹ * z ≠ 0 := by
      rw [mul_assoc, inv_mul_cancel₀ hz, mul_one]
      exact sub_ne_zero.mpr hqne.symm
    rw [appellTerm_eq_div hq hq0 (inv_ne_zero hz) hz r hden, inv_mul_cancel₀ hz]
    have hj1 : jTheta 1 q = 0 := by rw [jTheta_def, TauCeti.qTheta_one, mul_zero]
    rw [hj1, mul_zero, zero_div]

private lemma differentiableOn_appellTerm {q z : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hz : z ≠ 0)
    (r : ℤ) : DifferentiableOn ℂ (fun x => appellTerm q z x r) {0}ᶜ := by
  have h1 : DifferentiableOn ℂ (fun x : ℂ => (x * z) ^ (r - 1)) {0}ᶜ :=
    (differentiableOn_id.mul_const z).zpow (Or.inl fun x hx => mul_ne_zero hx hz)
  have h2 : DifferentiableOn ℂ (fun x : ℂ => jThetaQuot q (q ^ (r - 1) * x * z)) {0}ᶜ :=
    (differentiableOn_jThetaQuot hq).comp
      (((differentiableOn_const _).mul differentiableOn_id).mul_const z)
      (fun x (hx : x ≠ 0) => mul_ne_zero (mul_ne_zero (zpow_ne_zero _ hq0) hx) hz)
  exact ((differentiableOn_const _).mul h1).mul h2

private lemma differentiableOn_appellNum {q z : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hz : z ≠ 0) :
    DifferentiableOn ℂ (appellNum q z) {0}ᶜ := by
  intro x₀ hx₀
  have hx₀' : x₀ ≠ 0 := hx₀
  have hxpos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀'
  set δ : ℝ := ‖x₀‖ / 2 with hδ_def
  have hδ : 0 < δ := half_pos hxpos
  have hK_sub : Metric.closedBall x₀ δ ⊆ {0}ᶜ := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    intro hw0; subst hw0
    rw [zero_sub, norm_neg] at hw
    linarith [hδ_def]
  have hK_norm : ∀ w ∈ Metric.closedBall x₀ δ, δ ≤ ‖w‖ ∧ ‖w‖ ≤ 3 * δ := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    have h1 := norm_sub_norm_le x₀ w
    rw [norm_sub_rev] at h1
    have h2 := norm_sub_norm_le w x₀
    constructor <;> linarith [hδ_def]
  -- Uniform bound on `‖jTheta (w * z) q‖` over `closedBall x₀ δ`
  have hj_diff : DifferentiableOn ℂ (fun w => jTheta (w * z) q) {0}ᶜ := by
    have h := (TauCeti.differentiableOn_qTheta hq).comp (differentiableOn_id.mul_const z)
      (fun w (hw : w ∈ ({0}ᶜ : Set ℂ)) => mul_ne_zero hw hz)
    exact ((differentiableOn_const _).mul h).congr fun w _ => jTheta_def (w * z) q
  obtain ⟨Cj, hCj⟩ := (isCompact_closedBall x₀ δ).exists_bound_of_continuousOn
    (hj_diff.continuousOn.mono hK_sub)
  let C : ℝ := max Cj 0
  have hC0 : 0 ≤ C := le_max_right _ _
  -- Uniform lower bound `1 / 2 ≤ ‖1 - q ^ (r - 1) * w * z‖` outside a finite interval `[-R, R]`
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have htend_pos : Tendsto (fun n : ℕ => ‖q‖ ^ n * (3 * δ * ‖z‖ * ‖q‖⁻¹)) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hqpos.le hq).mul_const _
  obtain ⟨R₁, hR₁⟩ := Metric.tendsto_atTop.mp htend_pos (1 / 2) (by norm_num)
  have htend_neg : Tendsto (fun n : ℕ => ‖q‖ ^ n * (2 * (δ * ‖z‖)⁻¹)) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hqpos.le hq).mul_const _
  obtain ⟨R₂, hR₂⟩ := Metric.tendsto_atTop.mp htend_neg 1 zero_lt_one
  let R : ℕ := max (R₁ + 1) (R₂ + 1)
  let S : Finset ℤ := Finset.Icc (-(R : ℤ)) (R : ℤ)
  have hden_out : ∀ r : ℤ, r ∉ S → ∀ w ∈ Metric.closedBall x₀ δ,
      (1 / 2 : ℝ) ≤ ‖1 - q ^ (r - 1) * w * z‖ := by
    intro r hr w hw
    have ⟨hw_lo, hw_hi⟩ := hK_norm w hw
    simp only [S, Finset.mem_Icc, not_and_or, not_le] at hr
    rcases hr with hr_lt | hr_gt
    · let n : ℕ := (1 - r).toNat
      have hn : -(n : ℤ) = r - 1 := by omega
      have hnR : R₂ ≤ n := by omega
      have hlt := hR₂ n hnR
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
      have h2 : 2 ≤ ‖q ^ (r - 1) * w * z‖ := by
        rw [norm_mul, norm_mul, norm_zpow, ← hn, zpow_neg, zpow_natCast]
        have hqn : 0 < ‖q‖ ^ n := pow_pos hqpos n
        have hδz : 0 < δ * ‖z‖ := mul_pos hδ hzpos
        have h3 : 2 * ‖q‖ ^ n ≤ δ * ‖z‖ := by
          have := mul_le_mul_of_nonneg_right hlt.le hδz.le
          rw [mul_assoc, mul_assoc, inv_mul_cancel₀ hδz.ne', mul_one, one_mul] at this
          linarith
        calc (2 : ℝ) = (‖q‖ ^ n)⁻¹ * (2 * ‖q‖ ^ n) := by
              rw [mul_left_comm, inv_mul_cancel₀ hqn.ne', mul_one]
          _ ≤ (‖q‖ ^ n)⁻¹ * (δ * ‖z‖) := mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hqn.le)
          _ ≤ (‖q‖ ^ n)⁻¹ * (‖w‖ * ‖z‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw_lo hzpos.le)
                (inv_nonneg.mpr hqn.le)
          _ = (‖q‖ ^ n)⁻¹ * ‖w‖ * ‖z‖ := by ring
      have htri : ‖q ^ (r - 1) * w * z‖ - ‖(1 : ℂ)‖ ≤ ‖1 - q ^ (r - 1) * w * z‖ := by
        simpa [norm_sub_rev] using norm_sub_norm_le (q ^ (r - 1) * w * z) (1 : ℂ)
      rw [norm_one] at htri
      linarith
    · let n : ℕ := r.toNat
      have hn : (n : ℤ) = r := by omega
      have hnR : R₁ ≤ n := by omega
      have hlt := hR₁ n hnR
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
      have hhalf : ‖q ^ (r - 1) * w * z‖ ≤ 1 / 2 := by
        rw [norm_mul, norm_mul, norm_zpow, ← hn, sub_eq_add_neg, zpow_add₀ hqpos.ne',
          zpow_natCast, zpow_neg_one]
        calc ‖q‖ ^ n * ‖q‖⁻¹ * ‖w‖ * ‖z‖
            ≤ ‖q‖ ^ n * ‖q‖⁻¹ * (3 * δ) * ‖z‖ := by
              gcongr
          _ = ‖q‖ ^ n * (3 * δ * ‖z‖ * ‖q‖⁻¹) := by ring
          _ ≤ 1 / 2 := hlt.le
      have htri : ‖(1 : ℂ)‖ - ‖q ^ (r - 1) * w * z‖ ≤ ‖1 - q ^ (r - 1) * w * z‖ :=
        norm_sub_norm_le (1 : ℂ) _
      rw [norm_one] at htri
      linarith
  -- Per-term bound on `closedBall x₀ δ` for each `r`
  have hM : ∀ r : ℤ, ∃ M : ℝ, ∀ w ∈ Metric.closedBall x₀ δ, ‖appellTerm q z w r‖ ≤ M := fun r =>
    (isCompact_closedBall x₀ δ).exists_bound_of_continuousOn
      ((differentiableOn_appellTerm hq hq0 hz r).continuousOn.mono hK_sub)
  let u : ℤ → ℝ := fun r =>
    if r ∈ S then Classical.choose (hM r) else 2 * C * (‖q‖ ^ (r * (r - 1) / 2) * ‖z‖ ^ r)
  have hu_sum : Summable u := by
    have hbase := (summable_norm_tri_int z hq).mul_left (2 * C)
    refine hbase.congr_cofinite ?_
    rw [Filter.EventuallyEq, Filter.eventually_cofinite]
    refine S.finite_toSet.subset fun r hr => ?_
    by_contra hnot
    have hnot' : r ∉ S := hnot
    exact hr (by simp [u, hnot'])
  have hdiff_ball : DifferentiableOn ℂ (appellNum q z) (Metric.ball x₀ δ) := by
    refine Complex.differentiableOn_tsum_of_summable_norm hu_sum
      (fun r => (differentiableOn_appellTerm hq hq0 hz r).mono
        (Metric.ball_subset_closedBall.trans hK_sub))
      Metric.isOpen_ball fun r w hw => ?_
    have hwK : w ∈ Metric.closedBall x₀ δ := Metric.ball_subset_closedBall hw
    by_cases hr : r ∈ S
    · simp only [u, hr, ↓reduceIte]
      exact Classical.choose_spec (hM r) w hwK
    · simp only [u, hr, ↓reduceIte]
      have hden_ge := hden_out r hr w hwK
      have hden_ne : 1 - q ^ (r - 1) * w * z ≠ 0 :=
        norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hden_ge)
      rw [appellTerm_eq_div hq hq0 (hK_sub hwK) hz r hden_ne, norm_div, norm_mul, norm_mul,
        norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_zpow, norm_zpow]
      have hle_j : ‖jTheta (w * z) q‖ ≤ C := le_trans (hCj w hwK) (le_max_left _ _)
      have hinv : ‖1 - q ^ (r - 1) * w * z‖⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (norm_pos_iff.mpr hden_ne) zero_lt_two]
        simpa using hden_ge
      rw [div_eq_mul_inv]
      calc ‖q‖ ^ (r * (r - 1) / 2) * ‖z‖ ^ r * ‖jTheta (w * z) q‖ * ‖1 - q ^ (r - 1) * w * z‖⁻¹
          ≤ ‖q‖ ^ (r * (r - 1) / 2) * ‖z‖ ^ r * C * 2 := by
            gcongr
        _ = 2 * C * (‖q‖ ^ (r * (r - 1) / 2) * ‖z‖ ^ r) := by ring
  exact (hdiff_ball.differentiableAt (Metric.ball_mem_nhds x₀ hδ)).differentiableWithinAt

private lemma eventually_jTheta_mul_ne_zero {q w x₀ : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hw : w ≠ 0) (hx₀ : x₀ ≠ 0) :
    ∀ᶠ x in 𝓝[≠] x₀, jTheta (x * w) q ≠ 0 := by
  have hxpos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  set δ : ℝ := ‖x₀‖ / 2 with hδ_def
  have hδ : 0 < δ := half_pos hxpos
  have htend_pos : Tendsto (fun n : ℕ => ‖q‖ ^ n * (δ * ‖w‖)⁻¹) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hqpos.le hq).mul_const _
  obtain ⟨R₁, hR₁⟩ := Metric.tendsto_atTop.mp htend_pos 1 zero_lt_one
  have htend_neg : Tendsto (fun n : ℕ => ‖q‖ ^ n * (3 * δ * ‖w‖)) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hqpos.le hq).mul_const _
  obtain ⟨R₂, hR₂⟩ := Metric.tendsto_atTop.mp htend_neg 1 zero_lt_one
  let R : ℕ := max R₁ R₂
  let S : Finset ℤ := Finset.Icc (-(R : ℤ)) (R : ℤ)
  have hfin : ∀ᶠ x in 𝓝[≠] x₀, ∀ k ∈ S, x ≠ q ^ k * w⁻¹ := by
    rw [Filter.eventually_all_finset]
    intro k _
    by_cases heq : x₀ = q ^ k * w⁻¹
    · rw [heq]
      exact eventually_nhdsWithin_of_forall fun _ hx => hx
    · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds heq)
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds x₀ hδ), hfin] with x hx_ball hx_fin
  apply jTheta_ne_zero hq
  intro k hk
  by_cases hkS : k ∈ S
  · apply hx_fin k hkS
    calc x = (x * w) * w⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hw, mul_one]
      _ = q ^ k * w⁻¹ := by rw [hk]
  · rw [Metric.mem_ball, dist_eq_norm] at hx_ball
    have hx_lo : δ ≤ ‖x‖ := by
      have h := norm_sub_norm_le x₀ x; rw [norm_sub_rev] at h; linarith [hδ_def]
    have hx_hi : ‖x‖ ≤ 3 * δ := by
      have h := norm_sub_norm_le x x₀; linarith [hδ_def]
    have hnorm : ‖x‖ * ‖w‖ = ‖q‖ ^ k := by rw [← norm_mul, hk, norm_zpow]
    simp only [S, Finset.mem_Icc, not_and_or, not_le] at hkS
    rcases hkS with hk_lt | hk_gt
    · let n : ℕ := (-k).toNat
      have hn : -(n : ℤ) = k := by omega
      have hlt := hR₂ n (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
      rw [← hn, zpow_neg, zpow_natCast] at hnorm
      have hqn : 0 < ‖q‖ ^ n := pow_pos hqpos n
      have h1 : 3 * δ * ‖w‖ < (‖q‖ ^ n)⁻¹ := by
        calc 3 * δ * ‖w‖ = (‖q‖ ^ n * (3 * δ * ‖w‖)) * (‖q‖ ^ n)⁻¹ := by
              rw [mul_comm (‖q‖ ^ n), mul_assoc (3 * δ * ‖w‖), mul_inv_cancel₀ hqn.ne', mul_one]
          _ < 1 * (‖q‖ ^ n)⁻¹ := mul_lt_mul_of_pos_right hlt (inv_pos.mpr hqn)
          _ = (‖q‖ ^ n)⁻¹ := one_mul _
      have h2 : ‖x‖ * ‖w‖ ≤ 3 * δ * ‖w‖ := mul_le_mul_of_nonneg_right hx_hi hwpos.le
      linarith
    · let n : ℕ := k.toNat
      have hn : (n : ℤ) = k := by omega
      have hlt := hR₁ n (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
      rw [← hn, zpow_natCast] at hnorm
      have hδw : 0 < δ * ‖w‖ := mul_pos hδ hwpos
      have h1 : ‖q‖ ^ n < δ * ‖w‖ := by
        have := mul_lt_mul_of_pos_right hlt hδw
        rw [mul_assoc, inv_mul_cancel₀ hδw.ne', mul_one, one_mul] at this
        exact this
      have h2 : δ * ‖w‖ ≤ ‖x‖ * ‖w‖ := mul_le_mul_of_nonneg_right hx_lo hwpos.le
      linarith

private lemma appellM_zpow_q_mul {x q z : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hz : z ≠ 0) (k : ℤ) :
    appellM x q (q ^ k * z) = appellM x q z := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one₀ hq0, mul_comm (q ^ (n : ℤ)) q, mul_assoc,
      appellM_mul_q hq hq0 (mul_ne_zero (zpow_ne_zero _ hq0) hz), ih]
  | pred n ih =>
    have hstep := appellM_mul_q (x := x) hq hq0 (z := q ^ (-(n : ℤ) - 1) * z)
      (mul_ne_zero (zpow_ne_zero _ hq0) hz)
    have hmul : q * (q ^ (-(n : ℤ) - 1) * z) = q ^ (-(n : ℤ)) * z := by
      rw [← mul_assoc, mul_comm q, ← zpow_add_one₀ hq0, sub_add_cancel]
    rw [hmul, ih] at hstep
    exact hstep.symm

/-! ### Part 3: Change-of-base identity (`eq:mid1d`) and Kronecker sum -/

/-- Change-of-base identity for Appell–Lerch sums (Eq. `(eq:mid1d)`):
$$m(x, q, z_1) - m(x, q, z_0) =
\frac{z_0 (q; q)_\infty^3 j(z_1/z_0; q) j(x z_0 z_1; q)}
     {j(z_0; q) j(z_1; q) j(x z_0; q) j(x z_1; q)}.$$ -/
theorem appellM_sub {x q z₀ z₁ : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hx : x ≠ 0) (hz₀ : z₀ ≠ 0) (hz₁ : z₁ ≠ 0)
    (hjz₀ : jTheta z₀ q ≠ 0) (hjz₁ : jTheta z₁ q ≠ 0)
    (hjxz₀ : jTheta (x * z₀) q ≠ 0) (hjxz₁ : jTheta (x * z₁) q ≠ 0) :
    appellM x q z₁ - appellM x q z₀ =
      z₀ * (TauCeti.qPochhammerInf q q) ^ 3 * jTheta (z₁ / z₀) q * jTheta (x * z₀ * z₁) q /
        (jTheta z₀ q * jTheta z₁ q * jTheta (x * z₀) q * jTheta (x * z₁) q) := by
  by_cases hratio : jTheta (z₁ / z₀) q = 0
  · have hqth : TauCeti.qTheta q (z₁ / z₀) = 0 := by
      rw [jTheta_def] at hratio
      exact (mul_eq_zero.mp hratio).resolve_left
        (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)
    obtain ⟨k, hk⟩ := (TauCeti.qTheta_eq_zero_iff hq (div_ne_zero hz₁ hz₀)).mp hqth
    have hz1_eq : z₁ = q ^ k * z₀ := by
      calc z₁ = (z₁ / z₀) * z₀ := (div_mul_cancel₀ z₁ hz₀).symm
        _ = q ^ k * z₀ := by rw [hk]
    rw [hz1_eq, appellM_zpow_q_mul hq hq0 hz₀ k, sub_self, ← hz1_eq, hratio, mul_zero, zero_mul,
      zero_div]
  · let F : ℂ → ℂ := fun w =>
      (jTheta z₁ q)⁻¹ * (jTheta (w * z₀) q * appellNum q z₁ w) -
      (jTheta z₀ q)⁻¹ * (jTheta (w * z₁) q * appellNum q z₀ w)
    have hF_eval : ∀ w : ℂ, w ≠ 0 → jTheta (w * z₀) q ≠ 0 → jTheta (w * z₁) q ≠ 0 →
        F w = jTheta (w * z₀) q * jTheta (w * z₁) q * (appellM w q z₁ - appellM w q z₀) := by
      intro w hw hj0 hj1
      simp only [F, appellNum_eq_mul_appellM hq hq0 hw hz₁ hjz₁ hj1,
        appellNum_eq_mul_appellM hq hq0 hw hz₀ hjz₀ hj0]
      field_simp [hjz₀, hjz₁]
    have hF_diff : DifferentiableOn ℂ F {0}ᶜ := by
      have hj0 : DifferentiableOn ℂ (fun w => jTheta (w * z₀) q) {0}ᶜ :=
        ((differentiableOn_const _).mul ((TauCeti.differentiableOn_qTheta hq).comp
          (differentiableOn_id.mul_const z₀)
          (fun w (hw : w ∈ ({0}ᶜ : Set ℂ)) => mul_ne_zero hw hz₀))).congr
          fun w _ => jTheta_def (w * z₀) q
      have hj1 : DifferentiableOn ℂ (fun w => jTheta (w * z₁) q) {0}ᶜ :=
        ((differentiableOn_const _).mul ((TauCeti.differentiableOn_qTheta hq).comp
          (differentiableOn_id.mul_const z₁)
          (fun w (hw : w ∈ ({0}ᶜ : Set ℂ)) => mul_ne_zero hw hz₁))).congr
          fun w _ => jTheta_def (w * z₁) q
      exact ((differentiableOn_const _).mul (hj0.mul (differentiableOn_appellNum hq hq0 hz₁))).sub
        ((differentiableOn_const _).mul (hj1.mul (differentiableOn_appellNum hq hq0 hz₀)))
    have hF_ana : AnalyticOnNhd ℂ F {0}ᶜ := hF_diff.analyticOnNhd isOpen_compl_singleton
    have hF_feq : ∀ w : ℂ, w ≠ 0 → F w = (z₀ * z₁) * (-w) ^ 1 * F (q * w) := by
      intro w hw
      have hcont : ContinuousAt (fun u => F u - (z₀ * z₁) * (-u) ^ 1 * F (q * u)) w := by
        have h1 := (hF_diff.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds hw))
        have h2 := (hF_diff.continuousOn.continuousAt
          (isOpen_compl_singleton.mem_nhds (mul_ne_zero hq0 hw))).comp
          (continuousAt_const.mul continuousAt_id)
        exact h1.sub ((continuousAt_const.mul (continuousAt_id.neg.pow 1)).mul h2)
      have hev : ∀ᶠ u in 𝓝[≠] w, F u - (z₀ * z₁) * (-u) ^ 1 * F (q * u) = 0 := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hw),
          eventually_jTheta_mul_ne_zero hq hq0 hz₀ hw,
          eventually_jTheta_mul_ne_zero hq hq0 hz₁ hw] with u hu hj0 hj1
        have hqj0 : jTheta (q * u * z₀) q ≠ 0 := by
          rw [mul_assoc, show jTheta (q * (u * z₀)) q = -(u * z₀)⁻¹ * jTheta (u * z₀) q by
            simpa [zpow_one, zpow_neg_one] using jTheta_zpow_mul hq hq0 (mul_ne_zero hu hz₀) 1]
          exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero hu hz₀))) hj0
        have hqj1 : jTheta (q * u * z₁) q ≠ 0 := by
          rw [mul_assoc, show jTheta (q * (u * z₁)) q = -(u * z₁)⁻¹ * jTheta (u * z₁) q by
            simpa [zpow_one, zpow_neg_one] using jTheta_zpow_mul hq hq0 (mul_ne_zero hu hz₁) 1]
          exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero hu hz₁))) hj1
        rw [hF_eval u hu hj0 hj1, hF_eval (q * u) (mul_ne_zero hq0 hu) hqj0 hqj1,
          appellM_q_mul hq hq0 hz₁ hjz₁ hj1, appellM_q_mul hq hq0 hz₀ hjz₀ hj0,
          mul_assoc q u z₀, mul_assoc q u z₁,
          show jTheta (q * (u * z₀)) q = -(u * z₀)⁻¹ * jTheta (u * z₀) q by
            simpa [zpow_one, zpow_neg_one] using jTheta_zpow_mul hq hq0 (mul_ne_zero hu hz₀) 1,
          show jTheta (q * (u * z₁)) q = -(u * z₁)⁻¹ * jTheta (u * z₁) q by
            simpa [zpow_one, zpow_neg_one] using jTheta_zpow_mul hq hq0 (mul_ne_zero hu hz₁) 1]
        field_simp [hu, hz₀, hz₁]
        ring
      have hzero : F w - (z₀ * z₁) * (-w) ^ 1 * F (q * w) = 0 :=
        tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds)
          (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))
      exact sub_eq_zero.mp hzero
    have hF_val : F z₀⁻¹ = z₀ * (TauCeti.qPochhammerInf q q) ^ 3 * jTheta (z₁ / z₀) q /
        jTheta z₀ q := by
      have hj1 : jTheta (z₀⁻¹ * z₀) q = 0 := by
        rw [inv_mul_cancel₀ hz₀, jTheta_def, TauCeti.qTheta_one, mul_zero]
      have hdiv : z₀⁻¹ * z₁ = z₁ / z₀ := by rw [div_eq_mul_inv, mul_comm]
      simp only [F, hj1, zero_mul, mul_zero, zero_sub, hdiv, appellNum_inv hq hq0 hz₀]
      field_simp [hjz₀]
    have hF_ne : F z₀⁻¹ ≠ 0 := by
      rw [hF_val]
      exact div_ne_zero
        (mul_ne_zero (mul_ne_zero hz₀
          (pow_ne_zero 3 (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq))) hratio) hjz₀
    obtain ⟨Θ₀, r, _, _, hr_prod, hF_eq⟩ := QSeries.exists_eq_const_mul_prod_qTheta hF_ana hq0 hq
      (mul_ne_zero hz₀ hz₁) le_rfl hF_feq (inv_ne_zero hz₀) hF_ne
    have hr0 : r 0 = (z₀ * z₁)⁻¹ := by simpa using hr_prod
    have hF_form : ∀ w : ℂ, w ≠ 0 → F w = Θ₀ * TauCeti.qTheta q (w * z₀ * z₁) := by
      intro w hw
      have h := hF_eq w hw
      simp only [Fin.prod_univ_one, hr0, div_inv_eq_mul, ← mul_assoc] at h
      exact h
    have hΘ₀ : Θ₀ * TauCeti.qTheta q z₁ = F z₀⁻¹ := by
      have h := hF_form z₀⁻¹ (inv_ne_zero hz₀)
      rw [inv_mul_cancel₀ hz₀, one_mul] at h
      exact h.symm
    have hqP : TauCeti.qPochhammerInf q q ≠ 0 :=
      TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
    have hFx := hF_form x hx
    rw [hF_eval x hx hjxz₀ hjxz₁] at hFx
    have hqth_z₁ : TauCeti.qTheta q z₁ = jTheta z₁ q / TauCeti.qPochhammerInf q q := by
      rw [jTheta_def, mul_div_cancel_left₀ _ hqP]
    have hqth_prod : TauCeti.qTheta q (x * z₀ * z₁) =
        jTheta (x * z₀ * z₁) q / TauCeti.qPochhammerInf q q := by
      rw [jTheta_def, mul_div_cancel_left₀ _ hqP]
    rw [hqth_z₁, hF_val] at hΘ₀
    rw [hqth_prod] at hFx
    have hΘ₀_val : Θ₀ = z₀ * (TauCeti.qPochhammerInf q q) ^ 4 * jTheta (z₁ / z₀) q /
        (jTheta z₀ q * jTheta z₁ q) := by
      have h1 : Θ₀ = (z₀ * (TauCeti.qPochhammerInf q q) ^ 3 * jTheta (z₁ / z₀) q / jTheta z₀ q) /
          (jTheta z₁ q / TauCeti.qPochhammerInf q q) := by
        rw [← hΘ₀, mul_div_cancel_right₀ _ (div_ne_zero hjz₁ hqP)]
      rw [h1]; field_simp [hjz₀, hjz₁, hqP]
    rw [hΘ₀_val] at hFx
    have hstep : jTheta (x * z₀) q * jTheta (x * z₁) q * (appellM x q z₁ - appellM x q z₀) =
        z₀ * (TauCeti.qPochhammerInf q q) ^ 3 * jTheta (z₁ / z₀) q * jTheta (x * z₀ * z₁) q /
          (jTheta z₀ q * jTheta z₁ q) := by
      rw [hFx]; field_simp [hjz₀, hjz₁, hqP]
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero hjz₀ hjz₁) hjxz₀) hjxz₁)]
    have hstep' := congr_arg (· * (jTheta z₀ q * jTheta z₁ q)) hstep
    rw [div_mul_cancel₀ _ (mul_ne_zero hjz₀ hjz₁)] at hstep'
    linear_combination hstep'

/-- Kronecker bilateral sum:
$\sum_{n \in \mathbb{Z}} \frac{(-1)^n q^{n(n+1)/2}}{1 - a q^n}
= \frac{(q; q)_\infty^3}{j(a; q)}$. -/
theorem tsum_kronecker {a q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (ha0 : a ≠ 0)
    (hja : jTheta a q ≠ 0) :
    (∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) / (1 - a * q ^ n)) =
      (TauCeti.qPochhammerInf q q) ^ 3 / jTheta a q := by
  let H : ℂ → ℂ := fun w => -w * appellNum q q w
  have hH_eval : ∀ w : ℂ, w ≠ 0 → jTheta w q ≠ 0 →
      H w = jTheta w q * ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) / (1 - w * q ^ n) := by
    intro w hw hjw
    have hjqw : jTheta (w * q) q ≠ 0 := by
      rw [mul_comm, show jTheta (q * w) q = -w⁻¹ * jTheta w q by
        simpa [zpow_one, zpow_neg_one] using jTheta_zpow_mul hq hq0 hw 1]
      exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hw)) hjw
    have hsum : appellNum q q w =
        jTheta (w * q) q * ∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) / (1 - w * q ^ n) := by
      rw [appellNum, ← tsum_mul_left]
      refine tsum_congr fun n => ?_
      have hden : 1 - q ^ (n - 1) * w * q ≠ 0 := by
        have h1 : q ^ (n - 1) * w * q = q ^ n * w := by
          calc q ^ (n - 1) * w * q = (q ^ (n - 1) * q) * w := by ring
            _ = q ^ n * w := by rw [← zpow_add_one₀ hq0, sub_add_cancel]
        rw [h1]
        exact one_sub_zpow_mul_ne_zero hq hq0 hjw n
      rw [appellTerm_eq_div hq hq0 hw hq0 n hden]
      have h1 : q ^ (n - 1) * w * q = w * q ^ n := by
        calc q ^ (n - 1) * w * q = w * (q ^ (n - 1) * q) := by ring
          _ = w * q ^ n := by rw [← zpow_add_one₀ hq0, sub_add_cancel]
      have h2 : q ^ (n * (n - 1) / 2) * q ^ n = q ^ (n * (n + 1) / 2) := by
        rw [← zpow_add₀ hq0]
        congr 1
        have : n * (n - 1) + n * 2 = n * (n + 1) := by ring
        omega
      rw [h1, ← h2]
      ring
    have hjmul : -w * jTheta (w * q) q = jTheta w q := by
      rw [mul_comm w q, show jTheta (q * w) q = -w⁻¹ * jTheta w q by
        simpa [zpow_one, zpow_neg_one] using jTheta_zpow_mul hq hq0 hw 1]
      field_simp [hw]
    simp only [H, hsum, ← mul_assoc, hjmul]
  have hH_diff : DifferentiableOn ℂ H {0}ᶜ :=
    differentiableOn_id.neg.mul (differentiableOn_appellNum hq hq0 hq0)
  have hH_feq : ∀ w : ℂ, w ≠ 0 → H (q * w) = H w := by
    intro w hw
    have hcont : ContinuousAt (fun u => H (q * u) - H u) w := by
      have h1 := (hH_diff.continuousOn.continuousAt
        (isOpen_compl_singleton.mem_nhds (mul_ne_zero hq0 hw))).comp
        (continuousAt_const.mul continuousAt_id)
      have h2 := hH_diff.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds hw)
      exact h1.sub h2
    have hev : ∀ᶠ u in 𝓝[≠] w, H (q * u) - H u = 0 := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hw),
        eventually_jTheta_mul_ne_zero hq hq0 one_ne_zero hw] with u hu hju
      rw [mul_one] at hju
      have hqu : jTheta (q * u) q ≠ 0 := by
        rw [show jTheta (q * u) q = -u⁻¹ * jTheta u q by
          simpa [zpow_one, zpow_neg_one] using jTheta_zpow_mul hq hq0 hu 1]
        exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hu)) hju
      have hden : ∀ n : ℤ, 1 - u * q ^ n ≠ 0 := fun n => by
        simpa [mul_comm] using one_sub_zpow_mul_ne_zero hq hq0 hju n
      have hsum1 : Summable fun n : ℤ =>
          (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) / (1 - q * u * q ^ n) := by
        have h0 := summable_appellM_term (x := q * u) (q := q) (z := q) hq hq0 fun r => by
          have h1 : q ^ r * (q * u) * q = u * q ^ (r + 2) := by
            rw [show r + 2 = r + 1 + 1 by omega, zpow_add_one₀ hq0, zpow_add_one₀ hq0]; ring
          rw [h1]; exact hden (r + 2)
        refine h0.congr fun n => ?_
        have h1 : q ^ (n - 1) * (q * u) * q = q * u * q ^ n := by
          calc q ^ (n - 1) * (q * u) * q = q * u * (q ^ (n - 1) * q) := by ring
            _ = q * u * q ^ n := by rw [← zpow_add_one₀ hq0, sub_add_cancel]
        have h2 : q ^ (n * (n - 1) / 2) * q ^ n = q ^ (n * (n + 1) / 2) := by
          rw [← zpow_add₀ hq0]; congr 1
          have : n * (n - 1) + n * 2 = n * (n + 1) := by ring
          omega
        rw [h1, mul_assoc ((-1 : ℂ) ^ n), h2]
      have hsum2 : Summable fun n : ℤ =>
          u * ((-1 : ℂ) ^ (n + 1) * q ^ ((n + 1) * (n + 1 + 1) / 2) / (1 - u * q ^ (n + 1))) := by
        have h0 := (summable_appellM_term (x := u) (q := q) (z := q) hq hq0 fun r => by
          have h1 : q ^ r * u * q = u * q ^ (r + 1) := by rw [zpow_add_one₀ hq0]; ring
          rw [h1]; exact hden (r + 1)).comp_injective (add_left_injective (1 : ℤ))
        refine (h0.mul_left u).congr fun n => ?_
        dsimp only [Function.comp_apply]
        have h1 : q ^ (n + 1 - 1) * u * q = u * q ^ (n + 1) := by
          rw [add_sub_cancel_right, zpow_add_one₀ hq0]; ring
        have h2 : q ^ ((n + 1) * (n + 1 - 1) / 2) * q ^ (n + 1) =
            q ^ ((n + 1) * (n + 1 + 1) / 2) := by
          rw [← zpow_add₀ hq0]; congr 1
          have : (n + 1) * (n + 1 - 1) + (n + 1) * 2 = (n + 1) * (n + 1 + 1) := by ring
          omega
        rw [h1, mul_assoc ((-1 : ℂ) ^ (n + 1)), h2]
      have hKadd :
          (∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) / (1 - q * u * q ^ n)) +
            u * (∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) / (1 - u * q ^ n)) = 0 := by
        have hshift : u * (∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) / (1 - u * q ^ n)) =
            ∑' n : ℤ, u * ((-1 : ℂ) ^ (n + 1) * q ^ ((n + 1) * (n + 1 + 1) / 2) /
              (1 - u * q ^ (n + 1))) := by
          rw [← (Equiv.addRight (1 : ℤ)).tsum_eq, ← tsum_mul_left]
          exact tsum_congr fun _ => rfl
        rw [hshift, ← hsum1.tsum_add hsum2]
        have hterm : ∀ n : ℤ,
            (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) / (1 - q * u * q ^ n) +
              u * ((-1 : ℂ) ^ (n + 1) * q ^ ((n + 1) * (n + 1 + 1) / 2) / (1 - u * q ^ (n + 1))) =
            (-1 : ℂ) ^ n * q ^ (n * (n - 1) / 2) * q ^ n := by
          intro n
          have h1 : q * u * q ^ n = u * q ^ (n + 1) := by rw [zpow_add_one₀ hq0]; ring
          have h2 : (n + 1) * (n + 1 + 1) / 2 = n * (n + 1) / 2 + (n + 1) := by
            have : (n + 1) * (n + 1 + 1) = n * (n + 1) + (n + 1) * 2 := by ring
            omega
          have h3 : n * (n + 1) / 2 = n * (n - 1) / 2 + n := by
            have : n * (n + 1) = n * (n - 1) + n * 2 := by ring
            omega
          rw [h1, neg_one_zpow_add_one, h2, zpow_add₀ hq0 (n * (n + 1) / 2) (n + 1)]
          have hd := hden (n + 1)
          have h4 : (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) / (1 - u * q ^ (n + 1)) +
              u * (-((-1 : ℂ) ^ n) * (q ^ (n * (n + 1) / 2) * q ^ (n + 1)) /
                (1 - u * q ^ (n + 1))) = (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) := by
            field_simp [hd]; ring
          rw [h4, h3, zpow_add₀ hq0, mul_assoc]
        simp_rw [hterm]
        rw [← jTheta_eq_tsum hq hq0]
        simpa [zpow_one] using jTheta_zpow_eq_zero hq hq0 1
      rw [hH_eval (q * u) (mul_ne_zero hq0 hu) hqu, hH_eval u hu hju,
        show jTheta (q * u) q = -u⁻¹ * jTheta u q by
          simpa [zpow_one, zpow_neg_one] using jTheta_zpow_mul hq hq0 hu 1]
      have hKeq : (∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) / (1 - q * u * q ^ n)) =
          -u * (∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n * (n + 1) / 2) / (1 - u * q ^ n)) :=
        eq_neg_of_add_eq_zero_left hKadd |>.trans (by ring)
      rw [hKeq]
      field_simp [hu]
      ring
    exact sub_eq_zero.mp (tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)))
  have hHq_inv : H q⁻¹ = (TauCeti.qPochhammerInf q q) ^ 3 := by
    simp only [H, appellNum_inv hq hq0 hq0]
    field_simp [hq0]
  -- Apply theta factorization to `G(w) = H(w) * qTheta q w` (with `N = 1, ω = 1`)
  let G : ℂ → ℂ := fun w => H w * TauCeti.qTheta q w
  have hG_ana : AnalyticOnNhd ℂ G {0}ᶜ :=
    (hH_diff.mul (TauCeti.differentiableOn_qTheta hq)).analyticOnNhd isOpen_compl_singleton
  have hG_feq : ∀ w : ℂ, w ≠ 0 → G w = 1 * (-w) ^ 1 * G (q * w) := by
    intro w hw
    simp only [G, hH_feq w hw, TauCeti.qTheta_mul_left hq hq0 hw, pow_one, one_mul]
    field_simp [hw]
  have hH_ne : H q⁻¹ ≠ 0 := by
    rw [hHq_inv]
    exact pow_ne_zero 3 (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq)
  have hex : ∃ w₀ : ℂ, w₀ ≠ 0 ∧ G w₀ ≠ 0 := by
    have hcontH : ContinuousAt H q⁻¹ :=
      hH_diff.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds (inv_ne_zero hq0))
    have hev : ∀ᶠ w in 𝓝[≠] q⁻¹, w ≠ 0 ∧ H w ≠ 0 ∧ jTheta (w * 1) q ≠ 0 := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds (inv_ne_zero hq0)),
        nhdsWithin_le_nhds (hcontH.eventually_ne hH_ne),
        eventually_jTheta_mul_ne_zero hq hq0 one_ne_zero (inv_ne_zero hq0)] with w hw0 hHw hjw
      exact ⟨hw0, hHw, hjw⟩
    obtain ⟨w₀, hw₀, hHw₀, hjw₀⟩ := hev.exists
    refine ⟨w₀, hw₀, mul_ne_zero hHw₀ ?_⟩
    rw [mul_one, jTheta_def] at hjw₀
    exact (mul_ne_zero_iff.mp hjw₀).2
  obtain ⟨w₀, hw₀, hGw₀⟩ := hex
  obtain ⟨Θ₀, r, _, _, hr_prod, hG_eq⟩ := QSeries.exists_eq_const_mul_prod_qTheta hG_ana hq0 hq
    one_ne_zero le_rfl hG_feq hw₀ hGw₀
  have hr0 : r 0 = 1 := by simpa using hr_prod
  have hH_const : ∀ w : ℂ, w ≠ 0 → jTheta w q ≠ 0 → H w = Θ₀ := by
    intro w hw hjw
    have h := hG_eq w hw
    simp only [G, Fin.prod_univ_one, hr0, div_one] at h
    rw [jTheta_def] at hjw
    exact mul_right_cancel₀ (mul_ne_zero_iff.mp hjw).2 h
  have hΘ₀ : Θ₀ = (TauCeti.qPochhammerInf q q) ^ 3 := by
    have hcontH : ContinuousAt H q⁻¹ :=
      hH_diff.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds (inv_ne_zero hq0))
    have hev : ∀ᶠ w in 𝓝[≠] q⁻¹, H w = Θ₀ := by
      filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds (inv_ne_zero hq0)),
        eventually_jTheta_mul_ne_zero hq hq0 one_ne_zero (inv_ne_zero hq0)] with w hw0 hjw
      rw [mul_one] at hjw
      exact hH_const w hw0 hjw
    have hEq := tendsto_nhds_unique (hcontH.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))
    rw [← hEq, hHq_inv]
  have hHa := hH_const a ha0 hja
  rw [hH_eval a ha0 hja, hΘ₀] at hHa
  exact eq_div_of_mul_eq hja (mul_comm (jTheta a q) _ ▸ hHa)

/-! ### Part 4: Weierstrass three-term Jacobi theta identity (`eq:weier`) -/

/-- Weierstrass three-term Jacobi theta identity (Eq. `(eq:weier)`):
$$j(d; q) j(b c^{-1}; q) j(a b c; q) j(a d; q) -
  j(b; q) j(d c^{-1}; q) j(a c d; q) j(a b; q) +
  b c^{-1} j(c; q) j(a b d; q) j(a c; q) j(d b^{-1}; q) = 0.$$ -/
theorem weierstrass_three_term {a b c d q : ℂ} (hq : ‖q‖ < 1)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    jTheta d q * jTheta (b * c⁻¹) q * jTheta (a * b * c) q * jTheta (a * d) q -
        jTheta b q * jTheta (d * c⁻¹) q * jTheta (a * c * d) q * jTheta (a * b) q +
      b * c⁻¹ * jTheta c q * jTheta (a * b * d) q * jTheta (a * c) q * jTheta (d * b⁻¹) q = 0 := by
  have hW := TauCeti.qTheta_weierstrass_scaled (q := q) (s := a) (x := d) (y := c) (u := b)
    (v := 1) hq ha hd hc hb one_ne_zero
  simp only [mul_one, div_eq_mul_inv, inv_one] at hW
  have h1 : a * d * c = a * c * d := by ring
  have h3 : a * d * b = a * b * d := by ring
  rw [h1, h3] at hW
  simp only [jTheta_def]
  have hW' := congr_arg ((TauCeti.qPochhammerInf q q) ^ 4 * ·) hW
  linear_combination -hW'

end

end Papers.arxiv_2012_06676
