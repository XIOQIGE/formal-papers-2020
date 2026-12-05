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

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecificLimits.Normed
import Papers.arxiv_2012_06676.AppellLerchBasic
import Papers.arxiv_2012_06676.AppellLerchRank
import Papers.arxiv_2012_06676.HickersonMortenson
import Papers.arxiv_2012_06676.JbaPowerSeries
import Papers.arxiv_2012_06676.RankGenFuncBasic

/-!
# Hecke–Rogers Rank Identity `(eq:rankid1)`

This module proves the first Hecke–Rogers rank identity of Theorem `thm:rankids`
(Eq. `(eq:rankid1)`) in Frank Garvan's paper *"A new approach to the Dyson rank conjectures"*
(`arXiv:2012.06676`), in both analytic and formal power series form. All proofs use standard
Lean axioms only.

## Main results

* `rankid1_analytic`: analytic identity
  $(zq)_\infty (z^{-1}q)_\infty (q)_\infty R(z; q) = \frac{1}{2} \sum_{n=0}^\infty (\cdots)$
  for generic $z \in \mathbb{C}^*$ and $0 < \|q\| < 1$.
* `rankid1_ps`: formal power series identity in $\mathbb{C}\llbracket X \rrbracket$ for all
  $z \in \mathbb{C}^*$.
-/

namespace Papers.arxiv_2012_06676

open scoped BigOperators PowerSeries.WithPiTopology
open PowerSeries

public section

/-! ### Section 1: Elementary arithmetic, summability, and Hecke-type double sum -/

private lemma norm_pow_three_lt_one {q : ℂ} (hq1 : ‖q‖ < 1) : ‖q ^ 3‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 three_ne_zero

private lemma two_mul_nat_tri (n : ℕ) : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd

private lemma two_mul_nat_tri_succ (n : ℕ) : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd

private lemma two_dvd_exp1 {n j : ℕ} (h : 3 * j ^ 2 + j ≤ n ^ 2 + n) :
    2 ∣ (n ^ 2 + n - 3 * j ^ 2 - j) := by
  rw [Nat.sub_sub]
  have hn : 2 ∣ n ^ 2 + n := by
    rw [show n ^ 2 + n = n * (n + 1) by ring]; exact (Nat.even_mul_succ_self n).two_dvd
  have hj : 2 ∣ 3 * j ^ 2 + j := by
    rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨6 * k ^ 2 + k, by ring⟩
    · exact ⟨6 * k ^ 2 + 7 * k + 2, by ring⟩
  exact Nat.dvd_sub hn hj

private lemma two_dvd_exp2 {n j : ℕ} (h : 3 * j ^ 2 ≤ n ^ 2 + n) :
    2 ∣ (n ^ 2 + n - 3 * j ^ 2 + j) := by
  have hn : 2 ∣ n ^ 2 + n := by
    rw [show n ^ 2 + n = n * (n + 1) by ring]; exact (Nat.even_mul_succ_self n).two_dvd
  rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact dvd_add (Nat.dvd_sub hn ⟨6 * k ^ 2, by ring⟩) ⟨k, by ring⟩
  · obtain ⟨m, hm⟩ := hn
    refine ⟨m - (6 * k ^ 2 + 6 * k + 1) + k, ?_⟩
    have : 3 * (2 * k + 1) ^ 2 ≤ 2 * m := by linarith
    have : 2 * (6 * k ^ 2 + 6 * k + 1) + 1 = 3 * (2 * k + 1) ^ 2 := by ring
    omega

private lemma exp1_ge_of_le {n j : ℕ} (hj : 2 * j ≤ n) :
    n ^ 2 + 2 * n ≤ 4 * (n ^ 2 + n - 3 * j ^ 2 - j) := by
  rw [Nat.sub_sub]
  have hle : 3 * j ^ 2 + j ≤ n ^ 2 + n := by nlinarith
  zify [hle]; nlinarith

private lemma summable_norm_tri_succ {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hb0 : 0 ≤ b) :
    Summable fun n : ℕ => a ^ (n * (n + 1) / 2) * b ^ n := by
  have htend : Filter.Tendsto (fun k : ℕ => a ^ k * b) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ha0 ha1).mul_const b
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp htend (1 / 2) (by norm_num)).imp
    fun K hK => hK K le_rfl
  have hKb : a ^ K * b ≤ 1 / 2 := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg ha0 K) hb0)] at hK
    exact hK.le
  have hgeom : Summable fun n : ℕ => (1 / 2 : ℝ) ^ n :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  rw [← summable_nat_add_iff (2 * K)]
  refine (hgeom.comp_injective (add_left_injective (2 * K))).of_nonneg_of_le
    (fun n => mul_nonneg (pow_nonneg ha0 _) (pow_nonneg hb0 _)) fun n => ?_
  dsimp only [Function.comp_apply]
  set m : ℕ := n + 2 * K
  have hle : K * m ≤ m * (m + 1) / 2 := by
    have : 2 * (K * m) ≤ m * (m + 1) := by
      calc 2 * (K * m) = m * (2 * K) := by ring
        _ ≤ m * (m + 1) := Nat.mul_le_mul_left m (by omega)
    omega
  calc a ^ (m * (m + 1) / 2) * b ^ m
      ≤ a ^ (K * m) * b ^ m :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ha0 ha1.le hle) (pow_nonneg hb0 m)
    _ = (a ^ K * b) ^ m := by rw [pow_mul, mul_pow]
    _ ≤ (1 / 2 : ℝ) ^ m := pow_le_pow_left₀ (mul_nonneg (pow_nonneg ha0 K) hb0) hKb m

private noncomputable def heckeTerm (z q : ℂ) (p : ℤ × ℤ) : ℂ :=
  if sgInt p.1 = sgInt p.2 then
    (sgInt p.1 : ℂ) * (-1 : ℂ) ^ (p.1 + p.2) * (z * q) ^ p.1 * (z⁻¹ * q) ^ p.2 *
      q ^ ((1 : ℤ) * (p.1 * (p.1 - 1) / 2) + (2 : ℤ) * p.1 * p.2 +
        (1 : ℤ) * (p.2 * (p.2 - 1) / 2))
  else 0

private lemma heckeF_one_two_one_eq_tsum (z q : ℂ) :
    heckeF 1 2 1 (z * q) (z⁻¹ * q) q = ∑' p : ℤ × ℤ, heckeTerm z q p := by
  rw [heckeF_def]
  exact tsum_congr fun p => by simp only [heckeTerm, Nat.cast_one, Nat.cast_ofNat]

private lemma heckeF_one_two_one_inv (z q : ℂ) :
    heckeF 1 2 1 (z⁻¹ * q) (z * q) q = heckeF 1 2 1 (z * q) (z⁻¹ * q) q := by
  rw [heckeF_def, heckeF_def, ← (Equiv.prodComm ℤ ℤ).tsum_eq]
  refine tsum_congr fun ⟨r, s⟩ => ?_
  change (if sgInt s = sgInt r then
      (sgInt s : ℂ) * (-1 : ℂ) ^ (s + r) * (z⁻¹ * q) ^ s * (z * q) ^ r *
        q ^ ((1 : ℕ) * (s * (s - 1) / 2) + (2 : ℕ) * s * r + (1 : ℕ) * (r * (r - 1) / 2))
    else 0) = _
  by_cases h : sgInt r = sgInt s
  · rw [ite_eq_left_iff.mpr fun hc => absurd h.symm hc,
        ite_eq_left_iff.mpr fun hc => absurd h hc, ← h, add_comm s r,
      show (1 : ℕ) * (s * (s - 1) / 2) + (2 : ℕ) * s * r + (1 : ℕ) * (r * (r - 1) / 2) =
        (1 : ℕ) * (r * (r - 1) / 2) + (2 : ℕ) * r * s + (1 : ℕ) * (s * (s - 1) / 2) by
        push_cast; ring]
    ring
  · rw [ite_eq_right_iff.mpr fun hc => absurd hc.symm h,
        ite_eq_right_iff.mpr fun hc => absurd hc h]

private lemma heckeTerm_pos {z q : ℂ} (hz0 : z ≠ 0) (a b : ℕ) :
    heckeTerm z q ((a : ℤ), (b : ℤ)) =
      (-1 : ℂ) ^ (a + b) * z ^ ((a : ℤ) - (b : ℤ)) *
        q ^ (((a + 2 * b) ^ 2 + (a + 2 * b) - 3 * b ^ 2 - b) / 2) := by
  simp only [heckeTerm, sgInt_of_nonneg (Int.natCast_nonneg _), ↓reduceIte, Int.cast_one,
    one_mul, zpow_natCast, mul_pow, inv_pow]
  have hsign : (-1 : ℂ) ^ ((a : ℤ) + (b : ℤ)) = (-1 : ℂ) ^ (a + b) := by
    rw [← Nat.cast_add, zpow_natCast]
  have hzpow : z ^ a * (z ^ b)⁻¹ = z ^ ((a : ℤ) - (b : ℤ)) := by
    rw [sub_eq_add_neg, zpow_add₀ hz0, zpow_neg, zpow_natCast, zpow_natCast]
  have htri : ∀ m : ℕ, (m : ℤ) * ((m : ℤ) - 1) / 2 = ((m * (m - 1) / 2 : ℕ) : ℤ) := fun m => by
    cases m with
    | zero => simp
    | succ k =>
      have : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
      rw [this, Nat.add_sub_cancel]; norm_cast
  have hqexp_nat :
      a + b + (a * (a - 1) / 2 + 2 * a * b + b * (b - 1) / 2) =
        ((a + 2 * b) ^ 2 + (a + 2 * b) - 3 * b ^ 2 - b) / 2 := by
    have hsub : ∀ m : ℕ, m * (m - 1) + m = m ^ 2 := fun m => by
      cases m with | zero => rfl | succ k => simp [sq]; ring
    have hle : 3 * b ^ 2 + b ≤ (a + 2 * b) ^ 2 + (a + 2 * b) := by nlinarith
    have hnum : 2 * (a + b + (a * (a - 1) / 2 + 2 * a * b + b * (b - 1) / 2)) =
        (a + 2 * b) ^ 2 + (a + 2 * b) - (3 * b ^ 2 + b) := by
      have h1 : 2 * (a * (a - 1) / 2) + a = a ^ 2 := by rw [two_mul_nat_tri]; exact hsub a
      have h2 : 2 * (b * (b - 1) / 2) + b = b ^ 2 := by rw [two_mul_nat_tri]; exact hsub b
      zify [hle]; linarith
    rw [Nat.sub_sub]; omega
  set E : ℤ := (a : ℤ) * ((a : ℤ) - 1) / 2 + (2 : ℤ) * (a : ℤ) * (b : ℤ) +
    (b : ℤ) * ((b : ℤ) - 1) / 2
  have hqpow : q ^ a * q ^ b * q ^ E =
      q ^ (((a + 2 * b) ^ 2 + (a + 2 * b) - 3 * b ^ 2 - b) / 2) := by
    dsimp only [E]
    rw [htri a, htri b,
      show ((a * (a - 1) / 2 : ℕ) : ℤ) + (2 : ℤ) * (a : ℤ) * (b : ℤ) +
          ((b * (b - 1) / 2 : ℕ) : ℤ) =
        ((a * (a - 1) / 2 + 2 * a * b + b * (b - 1) / 2 : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, ← pow_add, ← pow_add, hqexp_nat]
  calc (-1 : ℂ) ^ ((a : ℤ) + (b : ℤ)) * (z ^ a * q ^ a) * ((z ^ b)⁻¹ * q ^ b) * q ^ E
      = (-1 : ℂ) ^ ((a : ℤ) + (b : ℤ)) * (z ^ a * (z ^ b)⁻¹) * (q ^ a * q ^ b * q ^ E) := by ring
    _ = _ := by rw [hsign, hzpow, hqpow]

private lemma heckeTerm_neg {z q : ℂ} (hq0 : q ≠ 0) (hz0 : z ≠ 0) (a b : ℕ) :
    heckeTerm z q (-((a : ℤ) + 1), -((b : ℤ) + 1)) =
      (-1 : ℂ) ^ (a + b + 3) * z ^ ((b : ℤ) - (a : ℤ)) *
        q ^ (((a + 2 * b + 2) ^ 2 + (a + 2 * b + 2) - 3 * (b + 1) ^ 2 + (b + 1)) / 2) := by
  simp only [heckeTerm, sgInt_of_neg (by omega : -((a : ℤ) + 1) < 0),
    sgInt_of_neg (by omega : -((b : ℤ) + 1) < 0), ↓reduceIte, Int.cast_neg, Int.cast_one, one_mul]
  have hsign : (-1 : ℂ) * (-1 : ℂ) ^ (-((a : ℤ) + 1) + -((b : ℤ) + 1)) =
      (-1 : ℂ) ^ (a + b + 3) := by
    rw [show -((a : ℤ) + 1) + -((b : ℤ) + 1) = -((a + b + 2 : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one, ← pow_succ']
  have hzpow : (z * q) ^ (-((a : ℤ) + 1)) * (z⁻¹ * q) ^ (-((b : ℤ) + 1)) =
      z ^ ((b : ℤ) - (a : ℤ)) * q ^ (-((a : ℤ) + (b : ℤ) + 2)) := by
    rw [mul_zpow, mul_zpow, inv_zpow, ← zpow_neg]
    have hza : z ^ (-((a : ℤ) + 1)) * z ^ (-(-((b : ℤ) + 1))) = z ^ ((b : ℤ) - (a : ℤ)) := by
      rw [← zpow_add₀ hz0, show -((a : ℤ) + 1) + -(-((b : ℤ) + 1)) = (b : ℤ) - (a : ℤ) by ring]
    have hqa : q ^ (-((a : ℤ) + 1)) * q ^ (-((b : ℤ) + 1)) = q ^ (-((a : ℤ) + (b : ℤ) + 2)) := by
      rw [← zpow_add₀ hq0, show -((a : ℤ) + 1) + -((b : ℤ) + 1) = -((a : ℤ) + (b : ℤ) + 2) by ring]
    linear_combination q ^ (-((a : ℤ) + 1)) * q ^ (-((b : ℤ) + 1)) * hza +
      z ^ ((b : ℤ) - (a : ℤ)) * hqa
  have htri : ∀ m : ℕ, (-((m : ℤ) + 1)) * (-((m : ℤ) + 1) - 1) / 2 =
      (((m + 1) * (m + 2) / 2 : ℕ) : ℤ) := fun m => by
    rw [show (-((m : ℤ) + 1)) * (-((m : ℤ) + 1) - 1) = (((m + 1) * (m + 2) : ℕ) : ℤ) by
      push_cast; ring]; norm_cast
  set E : ℤ := ((-((a : ℤ) + 1)) * (-((a : ℤ) + 1) - 1) / 2) +
    (2 : ℤ) * (-((a : ℤ) + 1)) * (-((b : ℤ) + 1)) +
    ((-((b : ℤ) + 1)) * (-((b : ℤ) + 1) - 1) / 2)
  have hqexp : -((a : ℤ) + (b : ℤ) + 2) + E =
      ((((a + 2 * b + 2) ^ 2 + (a + 2 * b + 2) - 3 * (b + 1) ^ 2 + (b + 1)) / 2 : ℕ) : ℤ) := by
    dsimp only [E]; rw [htri a, htri b]
    have hle : 3 * (b + 1) ^ 2 ≤ (a + 2 * b + 2) ^ 2 + (a + 2 * b + 2) := by nlinarith
    have hha2 : 2 * (((a + 1) * (a + 2) / 2 : ℕ) : ℤ) = ((a : ℤ) + 1) * ((a : ℤ) + 2) := by
      exact_mod_cast two_mul_nat_tri_succ (a + 1)
    have hhb2 : 2 * (((b + 1) * (b + 2) / 2 : ℕ) : ℤ) = ((b : ℤ) + 1) * ((b : ℤ) + 2) := by
      exact_mod_cast two_mul_nat_tri_succ (b + 1)
    have hrhs2 : (2 : ℤ) *
        ((((a + 2 * b + 2) ^ 2 + (a + 2 * b + 2) - 3 * (b + 1) ^ 2 + (b + 1)) / 2 : ℕ) : ℤ) =
        ((a : ℤ) + 2 * (b : ℤ) + 2) ^ 2 + ((a : ℤ) + 2 * (b : ℤ) + 2) -
          3 * ((b : ℤ) + 1) ^ 2 + ((b : ℤ) + 1) := by
      have h : (2 : ℤ) *
          ((((a + 2 * b + 2) ^ 2 + (a + 2 * b + 2) - 3 * (b + 1) ^ 2 + (b + 1)) / 2 : ℕ) : ℤ) =
          (((a + 2 * b + 2) ^ 2 + (a + 2 * b + 2) - 3 * (b + 1) ^ 2 + (b + 1) : ℕ) : ℤ) := by
        exact_mod_cast Nat.mul_div_cancel' (two_dvd_exp2 hle)
      rw [h]; zify [hle]
    linarith
  calc (-1 : ℂ) * (-1 : ℂ) ^ (-((a : ℤ) + 1) + -((b : ℤ) + 1)) *
          (z * q) ^ (-((a : ℤ) + 1)) * (z⁻¹ * q) ^ (-((b : ℤ) + 1)) * q ^ E
      = (-1 : ℂ) ^ (a + b + 3) * z ^ ((b : ℤ) - (a : ℤ)) *
          (q ^ (-((a : ℤ) + (b : ℤ) + 2)) * q ^ E) := by
        rw [← hsign, mul_assoc ((-1 : ℂ) * _), hzpow]; ring
    _ = _ := by rw [← zpow_add₀ hq0, hqexp, zpow_natCast]

private lemma summable_of_tri_bound {f : ℕ × ℕ → ℂ} {q : ℂ} {A B : ℝ} {e : ℕ → ℕ → ℕ}
    (hq1 : ‖q‖ < 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hnorm : ∀ a b : ℕ, ‖f (a, b)‖ ≤ A ^ a * B ^ b * ‖q‖ ^ e a b)
    (hexp : ∀ a b : ℕ, a * (a + 1) / 2 + b * (b + 1) / 2 ≤ e a b) : Summable f := by
  have h1 := summable_norm_tri_succ (norm_nonneg q) hq1 hA
  have h2 := summable_norm_tri_succ (norm_nonneg q) hq1 hB
  refine (h1.mul_of_nonneg h2 (fun _ => by positivity) (fun _ => by positivity)).of_norm_bounded
    fun ⟨a, b⟩ => ?_
  calc ‖f (a, b)‖ ≤ A ^ a * B ^ b * ‖q‖ ^ e a b := hnorm a b
    _ ≤ A ^ a * B ^ b * ‖q‖ ^ (a * (a + 1) / 2 + b * (b + 1) / 2) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg q) hq1.le (hexp a b))
          (by positivity)
    _ = ‖q‖ ^ (a * (a + 1) / 2) * A ^ a * (‖q‖ ^ (b * (b + 1) / 2) * B ^ b) := by
        rw [pow_add]; ring

private lemma summable_heckeTerm_pos {z q : ℂ} (hq1 : ‖q‖ < 1) (hz0 : z ≠ 0) :
    Summable fun p : ℕ × ℕ => heckeTerm z q ((p.1 : ℤ), (p.2 : ℤ)) := by
  refine summable_of_tri_bound hq1 (norm_nonneg z) (norm_nonneg z⁻¹)
    (e := fun a b => ((a + 2 * b) ^ 2 + (a + 2 * b) - 3 * b ^ 2 - b) / 2) (fun a b => ?_)
    (fun a b => ?_)
  · rw [heckeTerm_pos hz0 a b, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
      one_mul, norm_zpow, norm_pow, sub_eq_add_neg, zpow_add₀ (norm_ne_zero_iff.mpr hz0),
      zpow_neg, zpow_natCast, zpow_natCast, norm_inv, inv_pow]
  · rw [Nat.sub_sub]
    have hle : 3 * b ^ 2 + b ≤ (a + 2 * b) ^ 2 + (a + 2 * b) := by nlinarith
    have ha2 := two_mul_nat_tri_succ a; have hb2 := two_mul_nat_tri_succ b
    have h2 : 2 * (a * (a + 1) / 2 + b * (b + 1) / 2) ≤
        (a + 2 * b) ^ 2 + (a + 2 * b) - (3 * b ^ 2 + b) := by zify [hle]; nlinarith
    omega

private lemma summable_heckeTerm_neg {z q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hz0 : z ≠ 0) :
    Summable fun p : ℕ × ℕ => heckeTerm z q (-((p.1 : ℤ) + 1), -((p.2 : ℤ) + 1)) := by
  refine summable_of_tri_bound hq1 (norm_nonneg z⁻¹) (norm_nonneg z)
    (e := fun a b => ((a + 2 * b + 2) ^ 2 + (a + 2 * b + 2) - 3 * (b + 1) ^ 2 + (b + 1)) / 2)
    (fun a b => ?_) (fun a b => ?_)
  · rw [heckeTerm_neg hq0 hz0 a b, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
      one_mul, norm_zpow, norm_pow, sub_eq_add_neg, zpow_add₀ (norm_ne_zero_iff.mpr hz0),
      zpow_neg, zpow_natCast, zpow_natCast, norm_inv, inv_pow, mul_comm (‖z‖ ^ b)]
  · have hle : 3 * (b + 1) ^ 2 ≤ (a + 2 * b + 2) ^ 2 + (a + 2 * b + 2) := by nlinarith
    have ha2 := two_mul_nat_tri_succ a; have hb2 := two_mul_nat_tri_succ b
    have h2 : 2 * (a * (a + 1) / 2 + b * (b + 1) / 2) ≤
        (a + 2 * b + 2) ^ 2 + (a + 2 * b + 2) - 3 * (b + 1) ^ 2 + (b + 1) := by
      zify [hle]; nlinarith
    omega

private def posSigmaEquiv : (Σ n : ℕ, Fin (n / 2 + 1)) ≃ ℕ × ℕ where
  toFun x := (x.1 - 2 * x.2.1, x.2.1)
  invFun p := ⟨p.1 + 2 * p.2, ⟨p.2, by omega⟩⟩
  left_inv := fun ⟨n, ⟨j, hj⟩⟩ =>
    Sigma.ext (by dsimp only; omega) ((Fin.heq_ext_iff (by dsimp only; omega)).mpr rfl)
  right_inv := fun ⟨a, b⟩ => Prod.ext (by dsimp only; omega) rfl

private def negSigmaEquiv : (Σ n : ℕ, Fin (n / 2)) ≃ ℕ × ℕ where
  toFun x := (x.1 - 2 * (x.2.1 + 1), x.2.1)
  invFun p := ⟨p.1 + 2 * p.2 + 2, ⟨p.2, by omega⟩⟩
  left_inv := fun ⟨n, ⟨k, hk⟩⟩ =>
    Sigma.ext (by dsimp only; omega) ((Fin.heq_ext_iff (by dsimp only; omega)).mpr rfl)
  right_inv := fun ⟨a, b⟩ => Prod.ext (by dsimp only; omega) rfl

private noncomputable def heckePosRow (z q : ℂ) (n : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (n / 2 + 1),
    (-1 : ℂ) ^ (n + j) * z ^ ((n : ℤ) - 3 * (j : ℤ)) *
      q ^ ((n ^ 2 + n - 3 * j ^ 2 - j) / 2)

private noncomputable def heckeNegRow (z q : ℂ) (n : ℕ) : ℂ :=
  ∑ j ∈ Finset.Icc 1 (n / 2),
    (-1 : ℂ) ^ (n + j) * z ^ (3 * (j : ℤ) - (n : ℤ) - 1) *
      q ^ ((n ^ 2 + n - 3 * j ^ 2 + j) / 2)

private noncomputable def rhsRow (z q : ℂ) (n : ℕ) : ℂ :=
  (∑ j ∈ Finset.range (n / 2 + 1),
      (-1 : ℂ) ^ (n + j) * (z ^ ((n : ℤ) - 3 * (j : ℤ)) + z ^ (3 * (j : ℤ) - (n : ℤ))) *
        q ^ ((n ^ 2 + n - 3 * j ^ 2 - j) / 2)) +
  (∑ j ∈ Finset.Icc 1 (n / 2),
      (-1 : ℂ) ^ (n + j) *
        (z ^ ((n : ℤ) - 3 * (j : ℤ) + 1) + z ^ (3 * (j : ℤ) - (n : ℤ) - 1)) *
        q ^ ((n ^ 2 + n - 3 * j ^ 2 + j) / 2))

private lemma neg_one_pow_even_add (m k : ℕ) : (-1 : ℂ) ^ (m + 2 * k) = (-1 : ℂ) ^ m := by
  rw [pow_add, pow_mul, show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow, mul_one]

private lemma tsum_heckeTerm_pos_eq {z q : ℂ} (hq1 : ‖q‖ < 1) (hz0 : z ≠ 0) :
    Summable (heckePosRow z q) ∧
      (∑' p : ℕ × ℕ, heckeTerm z q ((p.1 : ℤ), (p.2 : ℤ))) = ∑' n : ℕ, heckePosRow z q n := by
  have hsum : Summable fun x : Σ n : ℕ, Fin (n / 2 + 1) =>
      heckeTerm z q (((posSigmaEquiv x).1 : ℤ), ((posSigmaEquiv x).2 : ℤ)) :=
    (summable_heckeTerm_pos hq1 hz0).comp_injective posSigmaEquiv.injective
  have hrow : ∀ n : ℕ,
      (∑' j : Fin (n / 2 + 1),
        heckeTerm z q (((posSigmaEquiv ⟨n, j⟩).1 : ℤ), ((posSigmaEquiv ⟨n, j⟩).2 : ℤ))) =
      heckePosRow z q n := by
    intro n
    rw [tsum_fintype, heckePosRow]
    change (∑ j : Fin (n / 2 + 1), heckeTerm z q (((n - 2 * j.1 : ℕ) : ℤ), (j.1 : ℤ))) = _
    rw [Fin.sum_univ_eq_sum_range (fun j => heckeTerm z q (((n - 2 * j : ℕ) : ℤ), (j : ℤ)))]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjle : 2 * j ≤ n := by rw [Finset.mem_range] at hj; omega
    rw [heckeTerm_pos hz0 (n - 2 * j) j, Nat.sub_add_cancel hjle,
      show (-1 : ℂ) ^ (n - 2 * j + j) = (-1 : ℂ) ^ (n + j) by
        rw [show n + j = (n - 2 * j + j) + 2 * j by omega, neg_one_pow_even_add],
      show ((n - 2 * j : ℕ) : ℤ) - (j : ℤ) = (n : ℤ) - 3 * (j : ℤ) by omega]
  refine ⟨hsum.sigma.congr hrow, ?_⟩
  rw [← posSigmaEquiv.tsum_eq, hsum.tsum_sigma' fun _ => Summable.of_finite]
  exact tsum_congr hrow

private lemma tsum_heckeTerm_neg_eq {z q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hz0 : z ≠ 0) :
    Summable (heckeNegRow z q) ∧
      (∑' p : ℕ × ℕ, heckeTerm z q (-((p.1 : ℤ) + 1), -((p.2 : ℤ) + 1))) =
        ∑' n : ℕ, heckeNegRow z q n := by
  have hsum : Summable fun x : Σ n : ℕ, Fin (n / 2) =>
      heckeTerm z q (-(((negSigmaEquiv x).1 : ℤ) + 1), -(((negSigmaEquiv x).2 : ℤ) + 1)) :=
    (summable_heckeTerm_neg hq0 hq1 hz0).comp_injective negSigmaEquiv.injective
  have hrow : ∀ n : ℕ,
      (∑' k : Fin (n / 2),
        heckeTerm z q (-(((negSigmaEquiv ⟨n, k⟩).1 : ℤ) + 1),
          -(((negSigmaEquiv ⟨n, k⟩).2 : ℤ) + 1))) =
      heckeNegRow z q n := by
    intro n
    rw [tsum_fintype, heckeNegRow]
    change (∑ k : Fin (n / 2),
      heckeTerm z q (-(((n - 2 * (k.1 + 1) : ℕ) : ℤ) + 1), -((k.1 : ℤ) + 1))) = _
    rw [Fin.sum_univ_eq_sum_range (fun k =>
      heckeTerm z q (-(((n - 2 * (k + 1) : ℕ) : ℤ) + 1), -((k : ℤ) + 1)))]
    refine Finset.sum_bij (fun k _ => k + 1)
      (fun k hk => Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hk; omega))
      (fun _ _ _ _ h => by omega)
      (fun j hj => ⟨j - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega),
        by rw [Finset.mem_Icc] at hj; omega⟩)
      fun k hk => ?_
    have hkle : 2 * (k + 1) ≤ n := by rw [Finset.mem_range] at hk; omega
    rw [heckeTerm_neg hq0 hz0 (n - 2 * (k + 1)) k,
      show n - 2 * (k + 1) + 2 * k + 2 = n by omega,
      show (-1 : ℂ) ^ (n - 2 * (k + 1) + k + 3) = (-1 : ℂ) ^ (n + (k + 1)) by
        rw [show n + (k + 1) = (n - 2 * (k + 1) + k + 3) + 2 * k by omega, neg_one_pow_even_add],
      show (k : ℤ) - ((n - 2 * (k + 1) : ℕ) : ℤ) = 3 * ((k + 1 : ℕ) : ℤ) - (n : ℤ) - 1 by omega]
  refine ⟨hsum.sigma.congr hrow, ?_⟩
  rw [← negSigmaEquiv.tsum_eq, hsum.tsum_sigma' fun _ => Summable.of_finite]
  exact tsum_congr hrow

private lemma heckeF_one_two_one_eq_rows {z q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hz0 : z ≠ 0) :
    heckeF 1 2 1 (z * q) (z⁻¹ * q) q =
      ∑' n : ℕ, (heckePosRow z q n + heckeNegRow z q n) := by
  rw [heckeF_one_two_one_eq_tsum]
  let emb : (ℕ × ℕ) ⊕ (ℕ × ℕ) → ℤ × ℤ := fun s =>
    match s with
    | Sum.inl p => ((p.1 : ℤ), (p.2 : ℤ))
    | Sum.inr p => (-((p.1 : ℤ) + 1), -((p.2 : ℤ) + 1))
  have hemb_inj : Function.Injective emb := by
    rintro (⟨a₁, b₁⟩ | ⟨a₁, b₁⟩) (⟨a₂, b₂⟩ | ⟨a₂, b₂⟩) h <;>
      simp only [emb, Prod.mk.injEq] at h <;>
      first | (congr 1; ext <;> omega) | omega
  have hsupp : Function.support (heckeTerm z q) ⊆ Set.range emb := by
    intro ⟨r, s⟩ hp
    by_cases hsg : sgInt r = sgInt s
    · by_cases hr : 0 ≤ r
      · have hs : 0 ≤ s := by
          by_contra hs'
          rw [sgInt_of_nonneg hr, sgInt_of_neg (not_le.mp hs')] at hsg; omega
        exact ⟨Sum.inl (r.toNat, s.toNat),
          by simp [emb, Int.toNat_of_nonneg hr, Int.toNat_of_nonneg hs]⟩
      · have hs : s < 0 := by
          by_contra hs'
          rw [sgInt_of_neg (not_le.mp hr), sgInt_of_nonneg (not_lt.mp hs')] at hsg; omega
        exact ⟨Sum.inr ((-r - 1).toNat, (-s - 1).toNat), by simp only [emb, Prod.mk.injEq]; omega⟩
    · exact absurd (by simp [heckeTerm, hsg]) hp
  rw [← Function.Injective.tsum_eq hemb_inj hsupp,
    (summable_heckeTerm_pos hq1 hz0).tsum_sum (summable_heckeTerm_neg hq0 hq1 hz0)]
  obtain ⟨hsp, heqp⟩ := tsum_heckeTerm_pos_eq hq1 hz0
  obtain ⟨hsn, heqn⟩ := tsum_heckeTerm_neg_eq hq0 hq1 hz0
  rw [heqp, heqn, ← hsp.tsum_add hsn]

private lemma heckeF_one_two_one_eq_rhs {z q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hz0 : z ≠ 0) :
    heckeF 1 2 1 (z * q) (z⁻¹ * q) q = (2 : ℂ)⁻¹ * ∑' n : ℕ, rhsRow z q n := by
  have havg :
      heckeF 1 2 1 (z * q) (z⁻¹ * q) q =
        (2 : ℂ)⁻¹ * (heckeF 1 2 1 (z * q) (z⁻¹ * q) q + heckeF 1 2 1 (z⁻¹ * q) (z * q) q) := by
    rw [heckeF_one_two_one_inv]; ring
  rw [havg]; congr 1
  have h1 := heckeF_one_two_one_eq_rows hq0 hq1 hz0
  have h2 := heckeF_one_two_one_eq_rows hq0 hq1 (inv_ne_zero hz0)
  rw [inv_inv] at h2
  have hs1 : Summable fun n => heckePosRow z q n + heckeNegRow z q n :=
    (tsum_heckeTerm_pos_eq hq1 hz0).1.add (tsum_heckeTerm_neg_eq hq0 hq1 hz0).1
  have hs2 : Summable fun n => heckePosRow z⁻¹ q n + heckeNegRow z⁻¹ q n :=
    (tsum_heckeTerm_pos_eq hq1 (inv_ne_zero hz0)).1.add
      (tsum_heckeTerm_neg_eq hq0 hq1 (inv_ne_zero hz0)).1
  rw [h1, h2, ← hs1.tsum_add hs2]
  refine tsum_congr fun n => ?_
  have hpos_add : heckePosRow z q n + heckePosRow z⁻¹ q n =
      ∑ j ∈ Finset.range (n / 2 + 1),
        (-1 : ℂ) ^ (n + j) * (z ^ ((n : ℤ) - 3 * (j : ℤ)) + z ^ (3 * (j : ℤ) - (n : ℤ))) *
          q ^ ((n ^ 2 + n - 3 * j ^ 2 - j) / 2) := by
    simp only [heckePosRow, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inv_zpow, ← zpow_neg, show -((n : ℤ) - 3 * (j : ℤ)) = 3 * (j : ℤ) - (n : ℤ) by ring]
    ring
  have hneg_add : heckeNegRow z q n + heckeNegRow z⁻¹ q n =
      ∑ j ∈ Finset.Icc 1 (n / 2),
        (-1 : ℂ) ^ (n + j) *
          (z ^ ((n : ℤ) - 3 * (j : ℤ) + 1) + z ^ (3 * (j : ℤ) - (n : ℤ) - 1)) *
          q ^ ((n ^ 2 + n - 3 * j ^ 2 + j) / 2) := by
    simp only [heckeNegRow, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inv_zpow, ← zpow_neg,
      show -(3 * (j : ℤ) - (n : ℤ) - 1) = (n : ℤ) - 3 * (j : ℤ) + 1 by ring]
    ring
  calc (heckePosRow z q n + heckeNegRow z q n) + (heckePosRow z⁻¹ q n + heckeNegRow z⁻¹ q n)
      = (heckePosRow z q n + heckePosRow z⁻¹ q n) +
          (heckeNegRow z q n + heckeNegRow z⁻¹ q n) := by ring
    _ = rhsRow z q n := by rw [hpos_add, hneg_add, rhsRow]

/-! ### Section 2: Analytic proof of Eq. `(eq:rankid1)` -/

/-- Analytic form of the first Hecke–Rogers rank identity (Eq. `(eq:rankid1)` of Theorem
`thm:rankids`). -/
theorem rankid1_analytic {z q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hz0 : z ≠ 0)
    (hz : ∀ k : ℤ, z ≠ q ^ k) (hz2 : ∀ k : ℤ, z ^ 2 ≠ (q ^ 3) ^ k)
    (hz3 : ∀ k : ℤ, z ^ 3 ≠ (q ^ 3) ^ k) :
    TauCeti.qPochhammerInf (z * q) q * TauCeti.qPochhammerInf (z⁻¹ * q) q *
        TauCeti.qPochhammerInf q q * rankGen z q =
      (2 : ℂ)⁻¹ *
        ∑' n : ℕ,
          ((∑ j ∈ Finset.range (n / 2 + 1),
              (-1 : ℂ) ^ (n + j) *
                (z ^ ((n : ℤ) - 3 * (j : ℤ)) + z ^ (3 * (j : ℤ) - (n : ℤ))) *
                q ^ ((n ^ 2 + n - 3 * j ^ 2 - j) / 2)) +
           (∑ j ∈ Finset.Icc 1 (n / 2),
              (-1 : ℂ) ^ (n + j) *
                (z ^ ((n : ℤ) - 3 * (j : ℤ) + 1) + z ^ (3 * (j : ℤ) - (n : ℤ) - 1)) *
                q ^ ((n ^ 2 + n - 3 * j ^ 2 + j) / 2))) := by
  change _ = (2 : ℂ)⁻¹ * ∑' n : ℕ, rhsRow z q n
  rw [← heckeF_one_two_one_eq_rhs hq0 hq1 hz0]
  have hq3 : ‖q ^ 3‖ < 1 := norm_pow_three_lt_one hq1
  have hq3_ne : q ^ 3 ≠ 0 := pow_ne_zero 3 hq0
  have hz1 : z ≠ 1 := by simpa using hz 0
  have hxq : ∀ k : ℤ, z * q ≠ q ^ k := fun k hk => hz (k - 1) <| by
    calc z = (z * q) * q⁻¹ := by field_simp [hq0]
      _ = q ^ k * q ^ (-1 : ℤ) := by rw [hk, zpow_neg_one]
      _ = q ^ (k - 1) := by rw [← zpow_add₀ hq0, sub_eq_add_neg]
  have hyq : ∀ k : ℤ, z⁻¹ * q ≠ q ^ k := fun k hk => hz (1 - k) <| by
    have h1 : z⁻¹ = q ^ (k - 1) := by
      calc z⁻¹ = (z⁻¹ * q) * q⁻¹ := by field_simp [hq0]
        _ = q ^ k * q ^ (-1 : ℤ) := by rw [hk, zpow_neg_one]
        _ = q ^ (k - 1) := by rw [← zpow_add₀ hq0, sub_eq_add_neg]
    calc z = (z⁻¹)⁻¹ := (inv_inv z).symm
      _ = (q ^ (k - 1))⁻¹ := by rw [h1]
      _ = q ^ (1 - k) := by rw [← zpow_neg]; congr 1; ring
  have hxy : ∀ k : ℤ, (z * q) ^ 1 / (z⁻¹ * q) ^ 1 ≠ (q ^ (1 * (2 * 1 + 1))) ^ k := fun k => by
    rw [show (z * q) ^ 1 / (z⁻¹ * q) ^ 1 = z ^ 2 by field_simp [hq0, hz0]]
    exact hz2 k
  have hHM := hickersonMortenson_thm1_6 (n := 1) (by decide) hq0 hq1
    (mul_ne_zero hz0 hq0) (mul_ne_zero (inv_ne_zero hz0) hq0) hxq hyq hxy
  have hG : heckeG 1 2 1 (z * q) (z⁻¹ * q) q ((z⁻¹ * q) ^ 1 / (z * q) ^ 1)
        ((z * q) ^ 1 / (z⁻¹ * q) ^ 1) =
      jTheta (z * q) q * appellM (z⁻¹ ^ 3 * q) (q ^ 3) (z ^ 2) +
        jTheta (z⁻¹ * q) q * appellM (z ^ 3 * q) (q ^ 3) (z ^ 2)⁻¹ := by
    rw [heckeG_def]
    simp only [Finset.sum_range_one, pow_zero, mul_zero, one_mul, pow_one,
      Nat.cast_one, Nat.cast_zero, zero_mul, sub_zero, Nat.zero_div]
    have he2 : ((2 : ℕ) : ℤ) * (((2 : ℕ) : ℤ) + 1) / 2 - (1 + 1) / 2 = (2 : ℤ) := by norm_num
    have he3 : ((2 : ℕ) : ℤ) ^ 2 - 1 = (3 : ℤ) := by norm_num
    rw [he2, he3, show q ^ (2 : ℤ) = q ^ 2 by norm_cast, show q ^ (3 : ℤ) = q ^ 3 by norm_cast,
      show -(q ^ 2) * (-(z⁻¹ * q) / (-(z * q)) ^ 2) = z⁻¹ ^ 3 * q by field_simp [hq0, hz0],
      show -(q ^ 2) * (-(z * q) / (-(z⁻¹ * q)) ^ 2) = z ^ 3 * q by field_simp [hq0, hz0],
      show z * q / (z⁻¹ * q) = z ^ 2 by field_simp [hq0, hz0],
      show z⁻¹ * q / (z * q) = (z ^ 2)⁻¹ by field_simp [hq0, hz0]]
  have hjz2 : jTheta (z ^ 2) (q ^ 3) ≠ 0 := jTheta_ne_zero hq3 hz2
  have hjz3 : jTheta (z ^ 3) (q ^ 3) ≠ 0 := jTheta_ne_zero hq3 hz3
  have hjxz : jTheta (z⁻¹ ^ 3 * q⁻¹ * z ^ 2) (q ^ 3) ≠ 0 := by
    refine jTheta_ne_zero hq3 fun k hk => hz (-3 * k - 1) ?_
    rw [show z⁻¹ ^ 3 * q⁻¹ * z ^ 2 = (z * q)⁻¹ by field_simp [hq0, hz0]] at hk
    have hzk : z * q = q ^ (-3 * k) := by
      calc z * q = ((z * q)⁻¹)⁻¹ := (inv_inv _).symm
        _ = ((q ^ 3) ^ k)⁻¹ := by rw [hk]
        _ = q ^ (-3 * k) := by
            rw [← zpow_natCast q 3, ← zpow_mul, ← zpow_neg]; congr 1; ring
    calc z = (z * q) * q⁻¹ := by field_simp [hq0]
      _ = q ^ (-3 * k) * q ^ (-1 : ℤ) := by rw [hzk, zpow_neg_one]
      _ = q ^ (-3 * k - 1) := by rw [← zpow_add₀ hq0, sub_eq_add_neg]
  have hm2 : appellM (z ^ 3 * q) (q ^ 3) (z ^ 2)⁻¹ =
      1 - appellM (z⁻¹ ^ 3 * q ^ 2) (q ^ 3) (z ^ 2) := by
    have hshift := appellM_q_mul hq3 hq3_ne (pow_ne_zero 2 hz0) hjz2 hjxz
    have hinv := appellM_inv hq3_ne
      (mul_ne_zero (pow_ne_zero 3 (inv_ne_zero hz0)) (inv_ne_zero hq0)) (pow_ne_zero 2 hz0)
    rw [show q ^ 3 * (z⁻¹ ^ 3 * q⁻¹) = z⁻¹ ^ 3 * q ^ 2 by field_simp [hq0, hz0]] at hshift
    rw [show (z⁻¹ ^ 3 * q⁻¹)⁻¹ = z ^ 3 * q by field_simp [hq0, hz0]] at hinv
    have hcancel : (z⁻¹ ^ 3 * q⁻¹) * appellM (z⁻¹ ^ 3 * q⁻¹) (q ^ 3) (z ^ 2) =
        appellM (z ^ 3 * q) (q ^ 3) (z ^ 2)⁻¹ := by
      rw [hinv, ← mul_assoc,
        show (z⁻¹ ^ 3 * q⁻¹) * (z ^ 3 * q) = 1 by field_simp [hq0, hz0], one_mul]
    rw [hcancel] at hshift
    linear_combination hshift
  have hj1 : jTheta (z⁻¹ * q) q = jTheta z q := by rw [mul_comm, jTheta_mul_inv hq1 hq0 hz0]
  have hj2 : jTheta (z * q) q = -z⁻¹ * jTheta z q := by
    rw [show z * q = q * (z⁻¹)⁻¹ by rw [inv_inv, mul_comm],
      jTheta_mul_inv hq1 hq0 (inv_ne_zero hz0), jTheta_inv hz0]
  have hprod : jTheta z q =
      (1 - z) * TauCeti.qPochhammerInf (z * q) q * TauCeti.qPochhammerInf (z⁻¹ * q) q *
        TauCeti.qPochhammerInf q q := by
    rw [jTheta_eq_prod hq1, TauCeti.qPochhammerInf_eq_mul_shift hq1 z, mul_comm q z⁻¹]
  rw [hHM, hG, hj1, hj2, hm2, rankGen_eq_hmG (q := q) hz0 hz1]
  have hcombo :
      -z⁻¹ * jTheta z q * appellM (z⁻¹ ^ 3 * q) (q ^ 3) (z ^ 2) +
          jTheta z q * (1 - appellM (z⁻¹ ^ 3 * q ^ 2) (q ^ 3) (z ^ 2)) =
        jTheta z q * (1 + z * hmG z q) := by
    rw [hmG_eq_appellM_combo hq0 hq1 hz0 hjz2 hjz3]
    set M1 := appellM (z⁻¹ ^ 3 * q) (q ^ 3) (z ^ 2)
    set M2 := appellM (z⁻¹ ^ 3 * q ^ 2) (q ^ 3) (z ^ 2)
    field_simp [hz0]; ring
  rw [hcombo, hprod]; ring

/-! ### Section 3: Formal power series transfer and Laurent polynomial extension -/

private noncomputable def rhsTermPS (z : ℂ) (n : ℕ) : ℂ⟦X⟧ :=
  (∑ j ∈ Finset.range (n / 2 + 1),
      C ((-1 : ℂ) ^ (n + j) *
        (z ^ ((n : ℤ) - 3 * (j : ℤ)) + z ^ (3 * (j : ℤ) - (n : ℤ)))) *
        X ^ ((n ^ 2 + n - 3 * j ^ 2 - j) / 2)) +
  (∑ j ∈ Finset.Icc 1 (n / 2),
      C ((-1 : ℂ) ^ (n + j) *
        (z ^ ((n : ℤ) - 3 * (j : ℤ) + 1) + z ^ (3 * (j : ℤ) - (n : ℤ) - 1))) *
        X ^ ((n ^ 2 + n - 3 * j ^ 2 + j) / 2))

private lemma exp1_gt_of_ge {n j k : ℕ} (hj : 2 * j ≤ n) (hn : 4 * k + 4 ≤ n) :
    k < (n ^ 2 + n - 3 * j ^ 2 - j) / 2 := by
  have h := exp1_ge_of_le hj; have : 8 * k + 8 ≤ n ^ 2 + 2 * n := by nlinarith
  omega

private lemma coeff_rhsTermPS_eq_zero_of_ge (z : ℂ) {k n : ℕ} (hn : 4 * k + 4 ≤ n) :
    coeff k (rhsTermPS z n) = 0 := by
  rw [rhsTermPS, map_add, map_sum, map_sum, Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
  · intro j hj
    have hgt := exp1_gt_of_ge (j := j) (by rw [Finset.mem_Icc] at hj; omega) hn
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right_iff.mpr (by omega), mul_zero]
  · intro j hj
    have hgt := exp1_gt_of_ge (j := j) (by rw [Finset.mem_range] at hj; omega) hn
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right_iff.mpr (by omega), mul_zero]

private lemma coeff_tsum_rhsTermPS (z : ℂ) (k : ℕ) :
    coeff k (∑' n : ℕ, rhsTermPS z n) =
      ∑ n ∈ Finset.range (4 * k + 4), coeff k (rhsTermPS z n) := by
  have hhas : HasSum (rhsTermPS z) (PowerSeries.mk fun m =>
      ∑ n ∈ Finset.range (4 * m + 4), coeff m (rhsTermPS z n)) := by
    rw [HasSum, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
    intro m; simp_rw [map_sum, coeff_mk]
    exact hasSum_sum_of_ne_finset_zero fun n hn =>
      coeff_rhsTermPS_eq_zero_of_ge z (by rw [Finset.mem_range] at hn; omega)
  rw [hhas.tsum_eq, coeff_mk]

private lemma coeff_zero_rhsTermPS (z : ℂ) :
    coeff 0 (∑' n : ℕ, rhsTermPS z n) = 2 := by
  rw [coeff_tsum_rhsTermPS, Finset.sum_eq_single 0]
  · simp [rhsTermPS]; ring
  · intro n hn hne
    have hn1 : 1 ≤ n := by omega
    have h3 : 3 ≤ n ^ 2 + 2 * n := by nlinarith
    rw [rhsTermPS, map_add, map_sum, map_sum, Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
    · intro j hj
      have hj2 : 2 * j ≤ n := by rw [Finset.mem_Icc] at hj; omega
      have h := exp1_ge_of_le hj2
      obtain ⟨m, hm⟩ := two_dvd_exp2 (show 3 * j ^ 2 ≤ n ^ 2 + n by nlinarith)
      rw [coeff_C_mul, coeff_X_pow, ite_eq_right_iff.mpr (by omega), mul_zero]
    · intro j hj
      have hj2 : 2 * j ≤ n := by rw [Finset.mem_range] at hj; omega
      have h := exp1_ge_of_le hj2
      obtain ⟨m, hm⟩ := two_dvd_exp1 (show 3 * j ^ 2 + j ≤ n ^ 2 + n by nlinarith)
      rw [coeff_C_mul, coeff_X_pow, ite_eq_right_iff.mpr (by omega), mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

private lemma eval_rhsTermPS_row (z q : ℂ) (n : ℕ) :
    (∑' k : ℕ, coeff k (rhsTermPS z n) * q ^ k) = rhsRow z q n := by
  have hmono : ∀ (c : ℂ) (e : ℕ),
      HasSum (fun k : ℕ => coeff k (C c * (X : ℂ⟦X⟧) ^ e) * q ^ k) (c * q ^ e) := fun c e =>
    (hasSum_ite_eq e (c * q ^ e)).congr_fun fun k => by
      rw [coeff_C_mul, coeff_X_pow]; split_ifs with hk <;> simp [hk]
  have hcomb := (hasSum_sum fun j (_ : j ∈ Finset.range (n / 2 + 1)) => hmono
      ((-1 : ℂ) ^ (n + j) * (z ^ ((n : ℤ) - 3 * (j : ℤ)) + z ^ (3 * (j : ℤ) - (n : ℤ))))
      ((n ^ 2 + n - 3 * j ^ 2 - j) / 2)).add
    (hasSum_sum fun j (_ : j ∈ Finset.Icc 1 (n / 2)) => hmono
      ((-1 : ℂ) ^ (n + j) * (z ^ ((n : ℤ) - 3 * (j : ℤ) + 1) + z ^ (3 * (j : ℤ) - (n : ℤ) - 1)))
      ((n ^ 2 + n - 3 * j ^ 2 + j) / 2))
  rw [rhsRow, ← hcomb.tsum_eq]
  refine tsum_congr fun k => ?_
  rw [rhsTermPS, map_add, map_sum, map_sum, add_mul, Finset.sum_mul, Finset.sum_mul]

private lemma norm_unit_zpow_add_le {w : ℂ} (hw : ‖w‖ = 1) (a b : ℤ) :
    ‖w ^ a + w ^ b‖ ≤ 2 := by
  calc ‖w ^ a + w ^ b‖ ≤ ‖w ^ a‖ + ‖w ^ b‖ := norm_add_le _ _
    _ = 2 := by rw [norm_zpow, norm_zpow, hw, one_zpow, one_zpow]; norm_num

private lemma summable_norm_rhsTermPS_double {w q : ℂ} (hw : ‖w‖ = 1) (hq1 : ‖q‖ < 1) :
    Summable fun p : ℕ × ℕ => ‖coeff p.1 (rhsTermPS w p.2) * q ^ p.1‖ := by
  have hmono_le : ∀ (s : Finset ℕ) (a b : ℕ → ℤ) (e : ℕ → ℕ) (n k : ℕ),
      ‖∑ j ∈ s, coeff k (C ((-1 : ℂ) ^ (n + j) * (w ^ a j + w ^ b j)) * X ^ e j) * q ^ k‖ ≤
        ∑ j ∈ s, if k = e j then 2 * ‖q‖ ^ k else (0 : ℝ) := fun s a b e n k =>
    le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j _ => by
      rw [coeff_C_mul, coeff_X_pow]
      split_ifs with hk
      · rw [mul_one, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
        exact mul_le_mul_of_nonneg_right (norm_unit_zpow_add_le hw _ _)
          (pow_nonneg (norm_nonneg q) k)
      · simp)
  have hhas_ite : ∀ (s : Finset ℕ) (e : ℕ → ℕ),
      HasSum (fun k : ℕ => ∑ j ∈ s, if k = e j then 2 * ‖q‖ ^ k else (0 : ℝ))
        (∑ j ∈ s, 2 * ‖q‖ ^ e j) := fun s e =>
    hasSum_sum fun j _ => (hasSum_ite_eq (e j) (2 * ‖q‖ ^ e j)).congr_fun fun k => by
      split_ifs with hk <;> [rw [hk]; rfl]
  have hsum_pow : ∀ (s : Finset ℕ) (e : ℕ → ℕ) (M : ℕ), (∀ j ∈ s, M ≤ e j) →
      ∑ j ∈ s, 2 * ‖q‖ ^ e j ≤ (s.card : ℝ) * (2 * ‖q‖ ^ M) := fun s e M hM => by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg q) hq1.le (hM j hj))
        (by norm_num)
  have hrow_le : ∀ n : ℕ,
      (Summable fun k : ℕ => ‖coeff k (rhsTermPS w n) * q ^ k‖) ∧
        (∑' k : ℕ, ‖coeff k (rhsTermPS w n) * q ^ k‖) ≤
          2 * ((n : ℝ) + 1) * ‖q‖ ^ (if 6 ≤ n then n else 0) := by
    intro n
    set e₁ : ℕ → ℕ := fun j => (n ^ 2 + n - 3 * j ^ 2 - j) / 2
    set e₂ : ℕ → ℕ := fun j => (n ^ 2 + n - 3 * j ^ 2 + j) / 2
    have hterm_le : ∀ k : ℕ, ‖coeff k (rhsTermPS w n) * q ^ k‖ ≤
        (∑ j ∈ Finset.range (n / 2 + 1), if k = e₁ j then 2 * ‖q‖ ^ k else (0 : ℝ)) +
        (∑ j ∈ Finset.Icc 1 (n / 2), if k = e₂ j then 2 * ‖q‖ ^ k else (0 : ℝ)) := fun k => by
      rw [rhsTermPS, map_add, map_sum, map_sum, add_mul, Finset.sum_mul, Finset.sum_mul]
      exact le_trans (norm_add_le _ _)
        (add_le_add (hmono_le _ _ _ e₁ n k) (hmono_le _ _ _ e₂ n k))
    have hmaj := (hhas_ite (Finset.range (n / 2 + 1)) e₁).add (hhas_ite (Finset.Icc 1 (n / 2)) e₂)
    have hrow_sum : Summable fun k : ℕ => ‖coeff k (rhsTermPS w n) * q ^ k‖ :=
      hmaj.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le
    have htsum_le := Summable.tsum_le_tsum hterm_le hrow_sum hmaj.summable
    rw [hmaj.tsum_eq] at htsum_le
    refine ⟨hrow_sum, le_trans htsum_le ?_⟩
    set M : ℕ := if 6 ≤ n then n else 0
    have hM_le : ∀ j : ℕ, 2 * j ≤ n → M ≤ e₁ j := fun j hj => by
      dsimp only [M, e₁]; split_ifs with hn6
      · have h := exp1_ge_of_le hj; have : 8 * n ≤ n ^ 2 + 2 * n := by nlinarith
        omega
      · exact Nat.zero_le _
    have h1 := hsum_pow (Finset.range (n / 2 + 1)) e₁ M fun j hj =>
      hM_le j (by rw [Finset.mem_range] at hj; omega)
    have h2 := hsum_pow (Finset.Icc 1 (n / 2)) e₂ M fun j hj =>
      le_trans (hM_le j (by rw [Finset.mem_Icc] at hj; omega)) (by dsimp only [e₁, e₂]; omega)
    have hcard : ((Finset.range (n / 2 + 1)).card : ℝ) + ((Finset.Icc 1 (n / 2)).card : ℝ) ≤
        (n : ℝ) + 1 := by
      exact_mod_cast (show (Finset.range (n / 2 + 1)).card + (Finset.Icc 1 (n / 2)).card ≤ n + 1 by
        simp [Nat.card_Icc]; omega)
    have hnn : 0 ≤ 2 * ‖q‖ ^ M := by positivity
    calc _ ≤ (((Finset.range (n / 2 + 1)).card : ℝ) + ((Finset.Icc 1 (n / 2)).card : ℝ)) *
            (2 * ‖q‖ ^ M) := by linarith
      _ ≤ ((n : ℝ) + 1) * (2 * ‖q‖ ^ M) := mul_le_mul_of_nonneg_right hcard hnn
      _ = 2 * ((n : ℝ) + 1) * ‖q‖ ^ M := by ring
  have houter_bound : Summable fun n : ℕ =>
      2 * ((n : ℝ) + 1) * ‖q‖ ^ (if 6 ≤ n then n else 0) := by
    rw [← summable_nat_add_iff 6]
    have hbase : Summable fun n : ℕ => 2 * ((n : ℝ) + 1) * ‖q‖ ^ n :=
      (((summable_pow_mul_geometric_of_norm_lt_one (r := ‖q‖) 1 (by simpa using hq1)).add
        (summable_geometric_of_lt_one (norm_nonneg q) hq1)).mul_left 2).congr fun n => by
          simp; ring
    refine (hbase.comp_injective (add_left_injective 6)).congr fun n => ?_
    dsimp only [Function.comp_apply]
    rw [ite_eq_left_iff.mpr (by omega)]
  have houter : Summable fun n : ℕ => ∑' k : ℕ, ‖coeff k (rhsTermPS w n) * q ^ k‖ :=
    houter_bound.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _)
      fun n => (hrow_le n).2
  have hsigma : Summable fun x : Σ _n : ℕ, ℕ => ‖coeff x.2 (rhsTermPS w x.1) * q ^ x.2‖ :=
    (summable_sigma_of_nonneg fun _ => norm_nonneg _).mpr ⟨fun n => (hrow_le n).1, houter⟩
  exact hsigma.comp_injective (i := fun p : ℕ × ℕ => (⟨p.2, p.1⟩ : Σ _ : ℕ, ℕ))
    (by rintro ⟨a, b⟩ ⟨c, d⟩ h; cases h; rfl)

private lemma summable_and_eval_rhsPS {w q : ℂ} (hw : ‖w‖ = 1) (hq1 : ‖q‖ < 1) :
    (Summable fun k : ℕ => coeff k (C (2 : ℂ)⁻¹ * ∑' n : ℕ, rhsTermPS w n) * q ^ k) ∧
      (∑' k : ℕ, coeff k (C (2 : ℂ)⁻¹ * ∑' n : ℕ, rhsTermPS w n) * q ^ k) =
        (2 : ℂ)⁻¹ * ∑' n : ℕ, rhsRow w q n := by
  have hdbl := (summable_norm_rhsTermPS_double hw hq1).of_norm
  have hcol : ∀ k : ℕ,
      (∑' n : ℕ, coeff k (rhsTermPS w n) * q ^ k) =
        coeff k (∑' n : ℕ, rhsTermPS w n) * q ^ k := fun k => by
    rw [tsum_mul_right, coeff_tsum_rhsTermPS]
    congr 1
    exact tsum_eq_sum fun n hn =>
      coeff_rhsTermPS_eq_zero_of_ge w (by rw [Finset.mem_range] at hn; omega)
  have hsum_k : Summable fun k : ℕ => coeff k (∑' n : ℕ, rhsTermPS w n) * q ^ k :=
    hdbl.prod.congr hcol
  refine ⟨(hsum_k.mul_left (2 : ℂ)⁻¹).congr fun k => by rw [coeff_C_mul]; ring, ?_⟩
  have hrew : (fun k : ℕ => coeff k (C (2 : ℂ)⁻¹ * ∑' n : ℕ, rhsTermPS w n) * q ^ k) =
      fun k : ℕ => (2 : ℂ)⁻¹ * (coeff k (∑' n : ℕ, rhsTermPS w n) * q ^ k) := by
    ext k; rw [coeff_C_mul]; ring
  rw [hrew, tsum_mul_left]; congr 1
  simp_rw [← hcol]
  exact (Summable.tsum_comm (f := fun n k => coeff k (rhsTermPS w n) * q ^ k) hdbl.prod_symm).trans
    (tsum_congr fun n => eval_rhsTermPS_row w q n)

private lemma summable_norm_coeff_rankGenSeries_unit {w q : ℂ} (hw : ‖w‖ = 1) (hq1 : ‖q‖ < 1) :
    Summable fun n : ℕ => ‖coeff n (rankGenSeries w) * q ^ n‖ := by
  have hqR : ‖((‖q‖ : ℝ) : ℂ)‖ < 1 := by
    simpa [Complex.norm_real, abs_of_nonneg (norm_nonneg q)] using hq1
  have h1 := summable_rankGenSeries_eval (z := 1) (q := ((‖q‖ : ℝ) : ℂ)) one_ne_zero
    (by simpa using hqR) (by simpa using hqR) hqR
  have hre : Summable fun n : ℕ => (Fintype.card (Nat.Partition n) : ℝ) * ‖q‖ ^ n := by
    refine (Complex.reCLM.summable h1).congr fun n => ?_
    change Complex.re (coeff n (rankGenSeries 1) * ((‖q‖ : ℝ) : ℂ) ^ n) = _
    rw [coeff_rankGenSeries]
    have hc : ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (rankCount m n : ℂ) * (1 : ℂ) ^ m =
        ((Fintype.card (Nat.Partition n) : ℝ) : ℂ) := by
      simp only [one_zpow, mul_one, ← Nat.cast_sum, sum_rankCount_eq_card_partition,
        Complex.ofReal_natCast]
    rw [hc, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  refine hre.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  rw [norm_mul, norm_pow, coeff_rankGenSeries]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg q) n)
  calc ‖∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (rankCount m n : ℂ) * w ^ m‖
      ≤ ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), ‖(rankCount m n : ℂ) * w ^ m‖ := norm_sum_le _ _
    _ = ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (rankCount m n : ℝ) :=
        Finset.sum_congr rfl fun m _ => by
          rw [norm_mul, Complex.norm_natCast, norm_zpow, hw, one_zpow, mul_one]
    _ = (Fintype.card (Nat.Partition n) : ℝ) := by
        rw [← Nat.cast_sum, sum_rankCount_eq_card_partition]

private lemma unit_ne_zpow {u r : ℂ} (hu : ‖u‖ = 1) (hu1 : u ≠ 1) (hr0 : r ≠ 0) (hr1 : ‖r‖ < 1)
    (k : ℤ) : u ≠ r ^ k := by
  intro h
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have hnorm : 1 < ‖r ^ k‖ := by
      have hm : 0 < (-k).toNat := by omega
      rw [show k = -((-k).toNat : ℤ) by omega, norm_zpow, zpow_neg, zpow_natCast]
      exact (one_lt_inv₀ (pow_pos (norm_pos_iff.mpr hr0) _)).mpr
        (pow_lt_one₀ (norm_nonneg r) hr1 hm.ne')
    rw [← h, hu] at hnorm; exact lt_irrefl 1 hnorm
  · exact hu1 (by simpa using h)
  · have hnorm : ‖r ^ k‖ < 1 := by
      have hm : 0 < k.toNat := by omega
      rw [show k = (k.toNat : ℤ) by omega, norm_zpow, zpow_natCast]
      exact pow_lt_one₀ (norm_nonneg r) hr1 hm.ne'
    rw [← h, hu] at hnorm; exact lt_irrefl 1 hnorm

private lemma rankid1_ps_of_unit {w : ℂ} (hw : ‖w‖ = 1) (hw6 : w ^ 6 ≠ 1) :
    qPochInfPS (C w * X) X * qPochInfPS (C w⁻¹ * X) X * JbPS 1 * rankGenSeries w =
      C (2 : ℂ)⁻¹ * ∑' n : ℕ, rhsTermPS w n := by
  have hw0 : w ≠ 0 := by intro h; rw [h, norm_zero] at hw; norm_num at hw
  have hw1 : w ≠ 1 := fun h => hw6 (by rw [h]; norm_num)
  have hw2 : w ^ 2 ≠ 1 := fun h => hw6 (by rw [show w ^ 6 = (w ^ 2) ^ 3 by ring, h]; norm_num)
  have hw3 : w ^ 3 ≠ 1 := fun h => hw6 (by rw [show w ^ 6 = (w ^ 3) ^ 2 by ring, h]; norm_num)
  have h1 : ∀ q : ℂ, ‖q‖ < 1 →
      Summable fun n : ℕ => ‖coeff n (qPochInfPS (C w * X) X) * q ^ n‖ := fun q hq => by
    simpa using summable_norm_coeff_qPochInfPS (c := w) (a := 1) (b := 1) one_pos hq
  have h2 : ∀ q : ℂ, ‖q‖ < 1 →
      Summable fun n : ℕ => ‖coeff n (qPochInfPS (C w⁻¹ * X) X) * q ^ n‖ := fun q hq => by
    simpa using summable_norm_coeff_qPochInfPS (c := w⁻¹) (a := 1) (b := 1) one_pos hq
  refine powerSeries_eq_of_tsum_eq_on_ball (r := 1) zero_lt_one ?_ ?_ ?_
  · intro q hq1
    exact (summable_norm_coeff_mul
      (summable_norm_coeff_mul (summable_norm_coeff_mul (h1 q hq1) (h2 q hq1))
        (summable_norm_coeff_JbPS one_pos hq1))
      (summable_norm_coeff_rankGenSeries_unit hw hq1)).of_norm
  · intro q hq1; exact (summable_and_eval_rhsPS hw hq1).1
  · intro q hq1
    by_cases hq0 : q = 0
    · subst hq0
      have heval0 : ∀ F : ℂ⟦X⟧, (∑' n : ℕ, coeff n F * (0 : ℂ) ^ n) = coeff 0 F := fun F => by
        rw [tsum_eq_single 0 fun n hn => by simp [zero_pow hn]]; simp
      rw [heval0, heval0, coeff_C_mul, coeff_zero_rhsTermPS, coeff_zero_eq_constantCoeff,
        map_mul, map_mul, map_mul, constantCoeff_qPochInfPS (by simp) (by simp),
        constantCoeff_qPochInfPS (by simp) (by simp),
        constantCoeff_JbPS, constantCoeff_rankGenSeries]
      norm_num
    · have h3 := summable_norm_coeff_JbPS one_pos hq1
      have h4 := summable_norm_coeff_rankGenSeries_unit hw hq1
      rw [tsum_coeff_mul (summable_norm_coeff_mul (summable_norm_coeff_mul (h1 q hq1)
          (h2 q hq1)) h3) h4,
        tsum_coeff_mul (summable_norm_coeff_mul (h1 q hq1) (h2 q hq1)) h3,
        tsum_coeff_mul (h1 q hq1) (h2 q hq1)]
      have he1 : (∑' n : ℕ, coeff n (qPochInfPS (C w * X) X) * q ^ n) =
          TauCeti.qPochhammerInf (w * q) q := by
        simpa using tsum_coeff_qPochInfPS_eq_qPochhammerInf (c := w) (a := 1) (b := 1) one_pos hq1
      have he2 : (∑' n : ℕ, coeff n (qPochInfPS (C w⁻¹ * X) X) * q ^ n) =
          TauCeti.qPochhammerInf (w⁻¹ * q) q := by
        simpa using tsum_coeff_qPochInfPS_eq_qPochhammerInf (c := w⁻¹) (a := 1) (b := 1) one_pos
          hq1
      have he3 : (∑' n : ℕ, coeff n (JbPS 1) * q ^ n) = TauCeti.qPochhammerInf q q := by
        rw [tsum_coeff_JbPS_eq_Jb one_pos hq1, Jb_def, pow_one]
      have he4 : (∑' n : ℕ, coeff n (rankGenSeries w) * q ^ n) = rankGen w q :=
        tsum_coeff_rankGenSeries_eq_rankGen hw0 (by rw [norm_mul, hw, one_mul]; exact hq1)
          (by rw [norm_mul, norm_inv, hw, inv_one, one_mul]; exact hq1) hq1
      rw [he1, he2, he3, he4, (summable_and_eval_rhsPS hw hq1).2]
      exact rankid1_analytic hq0 hq1 hw0 (unit_ne_zpow hw hw1 hq0 hq1)
        (unit_ne_zpow (by rw [norm_pow, hw, one_pow]) hw2 (pow_ne_zero 3 hq0)
          (norm_pow_three_lt_one hq1))
        (unit_ne_zpow (by rw [norm_pow, hw, one_pow]) hw3 (pow_ne_zero 3 hq0)
          (norm_pow_three_lt_one hq1))

/-! ### Section 4: Laurent-polynomial uniqueness and extension to all `z ≠ 0` -/

private def IsLaurentPoly (f : ℂ → ℂ) : Prop :=
  ∃ (M : ℕ) (P : Polynomial ℂ), ∀ z : ℂ, z ≠ 0 → z ^ M * f z = P.eval z

private lemma isLaurentPoly_const (c : ℂ) : IsLaurentPoly fun _ => c :=
  ⟨0, Polynomial.C c, fun _ _ => by simp⟩

private lemma isLaurentPoly_zpow (m : ℤ) : IsLaurentPoly fun z => z ^ m := by
  refine ⟨m.natAbs, Polynomial.X ^ (m + (m.natAbs : ℤ)).toNat, fun z hz => ?_⟩
  rw [Polynomial.eval_pow, Polynomial.eval_X, ← zpow_natCast, ← zpow_add₀ hz, ← zpow_natCast]
  congr 1; omega

private lemma isLaurentPoly_add {f g : ℂ → ℂ} (hf : IsLaurentPoly f) (hg : IsLaurentPoly g) :
    IsLaurentPoly fun z => f z + g z := by
  rcases hf with ⟨M₁, P₁, h₁⟩; rcases hg with ⟨M₂, P₂, h₂⟩
  refine ⟨M₁ + M₂, Polynomial.X ^ M₂ * P₁ + Polynomial.X ^ M₁ * P₂, fun z hz => ?_⟩
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  rw [← h₁ z hz, ← h₂ z hz, pow_add]; ring

private lemma isLaurentPoly_mul {f g : ℂ → ℂ} (hf : IsLaurentPoly f) (hg : IsLaurentPoly g) :
    IsLaurentPoly fun z => f z * g z := by
  rcases hf with ⟨M₁, P₁, h₁⟩; rcases hg with ⟨M₂, P₂, h₂⟩
  refine ⟨M₁ + M₂, P₁ * P₂, fun z hz => ?_⟩
  rw [Polynomial.eval_mul, ← h₁ z hz, ← h₂ z hz, pow_add]; ring

private lemma isLaurentPoly_sub {f g : ℂ → ℂ} (hf : IsLaurentPoly f) (hg : IsLaurentPoly g) :
    IsLaurentPoly fun z => f z - g z := by
  simpa [sub_eq_add_neg] using
    isLaurentPoly_add hf (isLaurentPoly_mul (isLaurentPoly_const (-1)) hg)

private lemma isLaurentPoly_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, IsLaurentPoly (f i)) :
    IsLaurentPoly fun z => ∑ i ∈ s, f i z := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isLaurentPoly_const 0
  | @insert a s ha ih =>
    simpa [Finset.sum_insert ha] using isLaurentPoly_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma isLaurentPoly_eq_of_eq_on_unit {f g : ℂ → ℂ} (hf : IsLaurentPoly f)
    (hg : IsLaurentPoly g) (heq : ∀ w : ℂ, ‖w‖ = 1 → w ^ 6 ≠ 1 → f w = g w) :
    ∀ z : ℂ, z ≠ 0 → f z = g z := by
  rcases isLaurentPoly_sub hf hg with ⟨M, P, hP⟩
  let u : ℕ → ℂ := fun k => (((k : ℝ) + 2 : ℂ) + Complex.I) / (((k : ℝ) + 2 : ℂ) - Complex.I)
  have hu_den : ∀ k : ℕ, (((k : ℝ) + 2 : ℂ) - Complex.I) ≠ 0 := fun k h => by
    have hre := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.re_ofNat,
      Complex.I_re, sub_zero, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hu_norm : ∀ k : ℕ, ‖u k‖ = 1 := fun k => by
    dsimp only [u]
    have hconj : starRingEnd ℂ (((k : ℝ) + 2 : ℂ) + Complex.I) =
        (((k : ℝ) + 2 : ℂ) - Complex.I) := by
      simp [map_add, Complex.conj_I, sub_eq_add_neg, map_ofNat]
    rw [norm_div, ← hconj, RCLike.norm_conj, div_self]
    rw [← RCLike.norm_conj, hconj]; exact norm_ne_zero_iff.mpr (hu_den k)
  have hu_inj : Function.Injective u := fun k₁ k₂ h => by
    dsimp only [u] at h
    rw [div_eq_div_iff (hu_den k₁) (hu_den k₂)] at h
    have hsub : 2 * (((k₂ : ℝ) : ℂ) - ((k₁ : ℝ) : ℂ)) * Complex.I = 0 := by linear_combination h
    have hdiff : ((k₂ : ℝ) : ℂ) - ((k₁ : ℝ) : ℂ) = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right Complex.I_ne_zero)).resolve_left
        two_ne_zero
    have hreal : (k₂ : ℝ) = (k₁ : ℝ) := by exact_mod_cast sub_eq_zero.mp hdiff
    exact_mod_cast hreal.symm
  let Q : Polynomial ℂ := P * (Polynomial.X ^ 6 - 1)
  have hQ_root : ∀ k : ℕ, Q.eval (u k) = 0 := fun k => by
    simp only [Q, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one]
    by_cases h6 : (u k) ^ 6 = 1
    · rw [h6, sub_self, mul_zero]
    · have hu0 : u k ≠ 0 := by
        intro h; have := hu_norm k; rw [h, norm_zero] at this; norm_num at this
      rw [← hP (u k) hu0]; dsimp only
      rw [heq (u k) (hu_norm k) h6, sub_self, mul_zero, zero_mul]
  have hQ0 : Q = 0 := by
    by_contra hQne
    let S : Finset ℂ := (Finset.range (Q.roots.card + 1)).image u
    have hsub : S ⊆ Q.roots.toFinset := fun x hx => by
      rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQne).mpr (hQ_root k))
    have hcard1 : S.card = Q.roots.card + 1 := by
      rw [Finset.card_image_of_injective _ hu_inj, Finset.card_range]
    have hcard2 : S.card ≤ Q.roots.card :=
      le_trans (Finset.card_le_card hsub) (Multiset.toFinset_card_le Q.roots)
    omega
  have hX6 : (Polynomial.X ^ 6 - 1 : Polynomial ℂ) ≠ 0 := fun h => by
    have := congrArg (Polynomial.eval (0 : ℂ)) h; simp at this
  have hP0 : P = 0 := (mul_eq_zero.mp hQ0).resolve_right hX6
  intro z hz
  have h0 : z ^ M * (f z - g z) = 0 := by rw [hP z hz, hP0, Polynomial.eval_zero]
  exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (pow_ne_zero M hz))

private lemma isLaurentPoly_coeff_qPochInfPS {g : ℂ → ℂ} (hg : IsLaurentPoly g) (k : ℕ) :
    IsLaurentPoly fun z => coeff k (qPochInfPS (C (g z) * X) X) := by
  have hcoeff : ∀ z : ℂ, coeff k (qPochInfPS (C (g z) * X) X) =
      coeff k (∏ i ∈ Finset.range (k + 1), (1 - C (g z) * (X : ℂ⟦X⟧) * X ^ i)) := fun z => by
    have hp := PowerSeries.hasProd_one_sub_mul_pow (C (g z) * (X : ℂ⟦X⟧)) (q := X) (by simp)
    rw [qPochInfPS_def, hp.tprod_eq, coeff_mk]
  simp_rw [hcoeff]
  suffices ∀ N m : ℕ, IsLaurentPoly fun z =>
      coeff m (∏ i ∈ Finset.range N, (1 - C (g z) * (X : ℂ⟦X⟧) * X ^ i)) from this (k + 1) k
  intro N
  induction N with
  | zero => intro m; simp only [Finset.range_zero, Finset.prod_empty]; exact isLaurentPoly_const _
  | succ N ih =>
    intro m; simp_rw [Finset.prod_range_succ, coeff_mul]
    refine isLaurentPoly_sum _ _ fun ij _ => isLaurentPoly_mul (ih ij.1) ?_
    have hterm : ∀ z : ℂ, coeff ij.2 (1 - C (g z) * (X : ℂ⟦X⟧) * X ^ N) =
        coeff ij.2 (1 : ℂ⟦X⟧) - g z * coeff ij.2 ((X : ℂ⟦X⟧) ^ (N + 1)) := fun z => by
      rw [show C (g z) * (X : ℂ⟦X⟧) * X ^ N = C (g z) * X ^ (N + 1) by
        rw [mul_assoc, ← pow_succ'], map_sub, coeff_C_mul]
    simp_rw [hterm]
    exact isLaurentPoly_sub (isLaurentPoly_const _) (isLaurentPoly_mul hg (isLaurentPoly_const _))

private lemma isLaurentPoly_coeff_mul {F G : ℂ → ℂ⟦X⟧}
    (hF : ∀ m : ℕ, IsLaurentPoly fun z => coeff m (F z))
    (hG : ∀ m : ℕ, IsLaurentPoly fun z => coeff m (G z)) (k : ℕ) :
    IsLaurentPoly fun z => coeff k (F z * G z) := by
  simp_rw [coeff_mul]
  exact isLaurentPoly_sum _ _ fun ij _ => isLaurentPoly_mul (hF ij.1) (hG ij.2)

private lemma isLaurentPoly_coeff_rhsPS (k : ℕ) :
    IsLaurentPoly fun z => coeff k (C (2 : ℂ)⁻¹ * ∑' n : ℕ, rhsTermPS z n) := by
  simp_rw [coeff_C_mul, coeff_tsum_rhsTermPS]
  refine isLaurentPoly_mul (isLaurentPoly_const _) (isLaurentPoly_sum _ _ fun n _ => ?_)
  simp_rw [rhsTermPS, map_add, map_sum, coeff_C_mul, coeff_X_pow]
  refine isLaurentPoly_add (isLaurentPoly_sum _ _ fun j _ => ?_)
    (isLaurentPoly_sum _ _ fun j _ => ?_) <;>
    exact isLaurentPoly_mul (isLaurentPoly_mul (isLaurentPoly_const _)
      (isLaurentPoly_add (isLaurentPoly_zpow _) (isLaurentPoly_zpow _))) (isLaurentPoly_const _)

/-- Formal power series form of the first Hecke–Rogers rank identity (Eq. `(eq:rankid1)` of
Theorem `thm:rankids`), valid for every nonzero complex parameter `z`. -/
theorem rankid1_ps {z : ℂ} (hz : z ≠ 0) :
    qPochInfPS (C z * X) X * qPochInfPS (C z⁻¹ * X) X * JbPS 1 * rankGenSeries z =
      C (2 : ℂ)⁻¹ *
        ∑' n : ℕ,
          ((∑ j ∈ Finset.range (n / 2 + 1),
              C ((-1 : ℂ) ^ (n + j) *
                (z ^ ((n : ℤ) - 3 * (j : ℤ)) + z ^ (3 * (j : ℤ) - (n : ℤ)))) *
                X ^ ((n ^ 2 + n - 3 * j ^ 2 - j) / 2)) +
           (∑ j ∈ Finset.Icc 1 (n / 2),
              C ((-1 : ℂ) ^ (n + j) *
                (z ^ ((n : ℤ) - 3 * (j : ℤ) + 1) + z ^ (3 * (j : ℤ) - (n : ℤ) - 1))) *
                X ^ ((n ^ 2 + n - 3 * j ^ 2 + j) / 2))) := by
  change qPochInfPS (C z * X) X * qPochInfPS (C z⁻¹ * X) X * JbPS 1 * rankGenSeries z =
    C (2 : ℂ)⁻¹ * ∑' n : ℕ, rhsTermPS z n
  ext k
  have hL : IsLaurentPoly fun w =>
      coeff k (qPochInfPS (C w * X) X * qPochInfPS (C w⁻¹ * X) X * JbPS 1 * rankGenSeries w) := by
    have h1 : ∀ m, IsLaurentPoly fun w => coeff m (qPochInfPS (C w * X) X) := fun m =>
      isLaurentPoly_coeff_qPochInfPS (by simpa using isLaurentPoly_zpow 1) m
    have h2 : ∀ m, IsLaurentPoly fun w => coeff m (qPochInfPS (C w⁻¹ * X) X) := fun m =>
      isLaurentPoly_coeff_qPochInfPS (by simpa using isLaurentPoly_zpow (-1)) m
    have h3 : ∀ m, IsLaurentPoly fun _ : ℂ => coeff m (JbPS 1) := fun m => isLaurentPoly_const _
    have h4 : ∀ m, IsLaurentPoly fun w => coeff m (rankGenSeries w) := fun m => by
      simp_rw [coeff_rankGenSeries]
      exact isLaurentPoly_sum _ _ fun j _ =>
        isLaurentPoly_mul (isLaurentPoly_const _) (isLaurentPoly_zpow j)
    exact isLaurentPoly_coeff_mul
      (fun m => isLaurentPoly_coeff_mul (fun r => isLaurentPoly_coeff_mul h1 h2 r) h3 m) h4 k
  exact isLaurentPoly_eq_of_eq_on_unit hL (isLaurentPoly_coeff_rhsPS k)
    (fun w hw hw6 => congrArg (coeff k) (rankid1_ps_of_unit hw hw6)) z hz

end

end Papers.arxiv_2012_06676
