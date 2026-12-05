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
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Papers.arxiv_2012_06676.BradleyThrush
import Papers.arxiv_2012_06676.JbaPowerSeries
import Papers.arxiv_2012_06676.RankGenFuncBasic
import Papers.arxiv_2012_06676.RankLambert

/-!
# Hecke–Rogers Rank Identities `(eq:rankid2)` and `(eq:T4EHRid)`

This module establishes the second Hecke–Rogers identity for the two-variable Dyson rank generating
function $R(z; q)$ (Theorem `thm:rankids`, Eq. `(eq:rankid2)`) and its $z = 1$ specialization
Eq. `(eq:T4EHRid)` from Frank Garvan's paper *"A new approach to the Dyson rank conjectures"*
(`arXiv:2012.06676`), together with reusable summability and Laurent-polynomial unit-circle transfer
helpers used across the remaining rank identity modules. All proofs use only standard Lean axioms.

## Main results

* `leg3`, `jTheta_q_pow_cube`: the Legendre symbol $(n / 3)$ and the theta evaluation
  $j(q^n; q^3) = (-1)^{n+1} (n/3) q^{-(n-1)(n-2)/6} (q; q)_\infty$.
* `IsLaurentPoly`, `laurent_eq_of_unitCircle`, `eval_tsum_ps`: reusable Laurent-polynomial and
  formal-to-analytic transfer helpers.
* `rankid2_analytic`, `rankid2_ps`: analytic and formal power series forms of Eq. `(eq:rankid2)`.
* `theta4PS_mul_JbPS_two`, `eq_T4EHRid`: the theta identity $\theta_4(X) J_2 = J_1^2$ and the
  Hecke–Rogers identity Eq. `(eq:T4EHRid)` for $\theta_4(X) J_1$.
-/

namespace Papers.arxiv_2012_06676

open scoped BigOperators PowerSeries.WithPiTopology
open PowerSeries

public section

/-! ### Section 1: Legendre symbol mod 3 and `jTheta (q ^ n) (q ^ 3)` -/

/-- Legendre symbol $(n / 3)$ valued in `ℂ`: `0` if `3 ∣ n`, `1` if `n ≡ 1 [ZMOD 3]`, and `-1` if
`n ≡ 2 [ZMOD 3]`. -/
def leg3 (n : ℤ) : ℂ :=
  if n % 3 = 0 then 0 else if n % 3 = 1 then 1 else -1

/-- Definitional unfolding of `leg3`. -/
theorem leg3_def (n : ℤ) :
    leg3 n = if n % 3 = 0 then 0 else if n % 3 = 1 then 1 else -1 := by rfl

private lemma six_dvd_mul_succ_of_sub_one_mod_three_ne_zero {x : ℤ} (hx : (x - 1) % 3 ≠ 0) :
    6 ∣ x * (x + 1) := by
  have h2 : 2 ∣ x * (x + 1) := (Int.even_mul_succ_self x).two_dvd
  have h3 : 3 ∣ x * (x + 1) := by
    have hmod : x % 3 = 0 ∨ x % 3 = 2 := by omega
    rcases hmod with h0 | h2'
    · exact dvd_mul_of_dvd_left (Int.dvd_of_emod_eq_zero h0) (x + 1)
    · exact dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero (by omega)) x
  obtain ⟨a, ha⟩ := h2
  obtain ⟨b, hb⟩ := h3
  exact ⟨a - b, by linarith⟩

private lemma leg3_add_mul_three (n k : ℤ) : leg3 (n + 3 * k) = leg3 n := by
  simp only [leg3_def, Int.add_mul_emod_self_left]

private lemma leg3_sub_mul_three (n k : ℤ) : leg3 (n - 3 * k) = leg3 n := by
  rw [sub_eq_add_neg, show -(3 * k) = 3 * (-k) by ring, leg3_add_mul_three]

private lemma leg3_neg (n : ℤ) : leg3 (-n) = -leg3 n := by
  rw [leg3_def, leg3_def]
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h with h0 | h1 | h2
  · have hn : (-n) % 3 = 0 := by omega
    simp [h0, hn]
  · have hn : (-n) % 3 = 2 := by omega
    simp [h1, hn]
  · have hn : (-n) % 3 = 1 := by omega
    simp [h2, hn]

private lemma leg3_mul_three (k : ℤ) : leg3 (3 * k) = 0 := by
  simp [leg3_def]

private lemma leg3_mul_three_add_one (k : ℤ) : leg3 (3 * k + 1) = 1 := by
  have h : (3 * k + 1) % 3 = 1 := by omega
  simp [leg3_def, h]

private lemma leg3_mul_three_add_two (k : ℤ) : leg3 (3 * k + 2) = -1 := by
  have h : (3 * k + 2) % 3 = 2 := by omega
  simp [leg3_def, h]

private lemma norm_leg3_le (n : ℤ) : ‖leg3 n‖ ≤ 1 := by
  rw [leg3_def]
  split_ifs <;> norm_num

private lemma neg_one_zpow_add_two_mul (a b : ℤ) : (-1 : ℂ) ^ (a + 2 * b) = (-1 : ℂ) ^ a := by
  rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul]
  norm_num

private lemma neg_one_zpow_neg (a : ℤ) : (-1 : ℂ) ^ (-a) = (-1 : ℂ) ^ a := by
  have h := neg_one_zpow_add_two_mul (-a) a
  simpa [show -a + 2 * a = a by ring] using h.symm

private lemma neg_one_zpow_sub (a b : ℤ) : (-1 : ℂ) ^ (a - b) = (-1 : ℂ) ^ (a + b) := by
  have h := neg_one_zpow_add_two_mul (a - b) b
  simpa [show a - b + 2 * b = a + b by ring] using h.symm

private lemma qPochhammerInf_self_eq_tprod {q : ℂ} (hq1 : ‖q‖ < 1) :
    TauCeti.qPochhammerInf q q = ∏' n : ℕ, (1 - q ^ (n + 1)) := by
  have h := TauCeti.tprod_one_sub_pow_mul_eq hq1 (1 : ℂ)
  simp only [mul_one, TauCeti.qPochhammerInf_def] at h ⊢
  exact h.symm

private lemma jTheta_self_cube {q : ℂ} (hq1 : ‖q‖ < 1) :
    jTheta q (q ^ 3) = TauCeti.qPochhammerInf q q := by
  have hq3 : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by decide)
  rw [jTheta_def, qPochhammerInf_self_eq_tprod hq3, qPochhammerInf_self_eq_tprod hq1, mul_comm]
  exact TauCeti.qTheta_pow_three_self_mul hq1

/-- Theta evaluation modulo 3:
$j(q^n; q^3) = (-1)^{n+1} (n/3) q^{-(n-1)(n-2)/6} (q; q)_\infty$. -/
theorem jTheta_q_pow_cube {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (n : ℤ) :
    jTheta (q ^ n) (q ^ 3) =
      (-1 : ℂ) ^ (n + 1) * leg3 n * q ^ (-((n - 1) * (n - 2)) / 6) *
        TauCeti.qPochhammerInf q q := by
  have hq3_0 : q ^ 3 ≠ 0 := pow_ne_zero 3 hq0
  have hq3_1 : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by decide)
  set k : ℤ := n / 3
  have hr : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hr with h0 | h1 | h2
  · have hn : n = 3 * k := by omega
    rw [hn, leg3_mul_three, mul_zero, zero_mul, zero_mul]
    have hpow : q ^ (3 * k) = (q ^ 3) ^ k := by rw [← zpow_natCast, ← zpow_mul]; rfl
    rw [hpow, jTheta_zpow_eq_zero hq3_1 hq3_0 k]
  · have hn : n = 3 * k + 1 := by omega
    rw [hn, leg3_mul_three_add_one, mul_one]
    have hpow : q ^ (3 * k + 1) = (q ^ 3) ^ k * q := by
      rw [zpow_add₀ hq0, zpow_one, ← zpow_natCast, ← zpow_mul]; rfl
    rw [hpow, jTheta_zpow_mul hq3_1 hq3_0 hq0 k, jTheta_self_cube hq1]
    have hsign : (-1 : ℂ) ^ (3 * k + 1 + 1) = (-1 : ℂ) ^ k := by
      rw [show 3 * k + 1 + 1 = k + 2 * (k + 1) by ring, neg_one_zpow_add_two_mul]
    have h2 : 2 ∣ k * (k - 1) := by
      rw [show k * (k - 1) = (k - 1) * ((k - 1) + 1) by ring]
      exact (Int.even_mul_succ_self (k - 1)).two_dvd
    have hexp :
        3 * -(k * (k - 1) / 2) + -k = -((3 * k + 1 - 1) * (3 * k + 1 - 2)) / 6 := by
      obtain ⟨t, ht⟩ := h2
      have ht' : k * (k - 1) / 2 = t := by omega
      have hnum : -((3 * k + 1 - 1) * (3 * k + 1 - 2)) = 6 * (-3 * t - k) := by nlinarith
      rw [ht', hnum, Int.mul_ediv_cancel_left _ (by norm_num)]
      ring
    rw [hsign, ← zpow_natCast q 3, ← zpow_mul, mul_assoc ((-1 : ℂ) ^ k), ← zpow_add₀ hq0,
      Nat.cast_ofNat, hexp]
  · have hn : n = 3 * k + 2 := by omega
    rw [hn, leg3_mul_three_add_two]
    have hpow : q ^ (3 * k + 2) = (q ^ 3) ^ k * q ^ 2 := by
      rw [zpow_add₀ hq0, ← zpow_natCast q 2, ← zpow_natCast q 3, ← zpow_mul]; rfl
    have hj2 : jTheta (q ^ 2) (q ^ 3) = TauCeti.qPochhammerInf q q := by
      have hq2 : q ^ 2 = q ^ 3 * q⁻¹ := by field_simp [hq0]
      rw [hq2, jTheta_mul_inv hq3_1 hq3_0 hq0, jTheta_self_cube hq1]
    rw [hpow, jTheta_zpow_mul hq3_1 hq3_0 (pow_ne_zero 2 hq0) k, hj2]
    have hsign : (-1 : ℂ) ^ (3 * k + 2 + 1) * (-1) = (-1 : ℂ) ^ k := by
      calc (-1 : ℂ) ^ (3 * k + 2 + 1) * (-1)
          = (-1 : ℂ) ^ (3 * k + 2 + 1) * (-1 : ℂ) ^ (1 : ℤ) := by simp
        _ = (-1 : ℂ) ^ (k + 2 * (k + 2)) := by
            rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]; congr 1; ring
        _ = (-1 : ℂ) ^ k := neg_one_zpow_add_two_mul k (k + 2)
    have h2 : 2 ∣ k * (k - 1) := by
      rw [show k * (k - 1) = (k - 1) * ((k - 1) + 1) by ring]
      exact (Int.even_mul_succ_self (k - 1)).two_dvd
    have hexp :
        3 * -(k * (k - 1) / 2) + 2 * (-k) = -((3 * k + 2 - 1) * (3 * k + 2 - 2)) / 6 := by
      obtain ⟨t, ht⟩ := h2
      have ht' : k * (k - 1) / 2 = t := by omega
      have hnum : -((3 * k + 2 - 1) * (3 * k + 2 - 2)) = 6 * (-3 * t - 2 * k) := by nlinarith
      rw [ht', hnum, Int.mul_ediv_cancel_left _ (by norm_num)]
      ring
    rw [hsign, ← zpow_natCast q 3, ← zpow_natCast q 2, ← zpow_mul, ← zpow_mul,
      mul_assoc ((-1 : ℂ) ^ k), ← zpow_add₀ hq0, Nat.cast_ofNat, Nat.cast_ofNat, hexp]

private lemma jTheta_neg_two_pred_pow_six {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (n : ℤ) :
    jTheta (q ^ (-2 * (n - 1))) (q ^ 6) =
      (-1 : ℂ) ^ (n + 1) * leg3 (n - 1) * q ^ (-(n * (n + 1) / 3)) *
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) := by
  have hq2_0 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have hq2_1 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by decide)
  have h := jTheta_q_pow_cube hq2_0 hq2_1 (-(n - 1))
  have harg : (q ^ 2) ^ (-(n - 1)) = q ^ (-2 * (n - 1)) := by
    rw [← zpow_natCast q 2, ← zpow_mul]; congr 1; ring
  have hbase : (q ^ 2) ^ 3 = q ^ 6 := by ring
  rw [harg, hbase] at h
  rw [h, leg3_neg]
  by_cases hleg : leg3 (n - 1) = 0
  · simp [hleg]
  · have hndvd : (n - 1) % 3 ≠ 0 := by
      intro h0; exact hleg (by simp [leg3_def, h0])
    have h6 : 6 ∣ n * (n + 1) := six_dvd_mul_succ_of_sub_one_mod_three_ne_zero hndvd
    obtain ⟨t, ht⟩ := h6
    have hsign :
        (-1 : ℂ) ^ (-(n - 1) + 1) * (-leg3 (n - 1)) = (-1 : ℂ) ^ (n + 1) * leg3 (n - 1) := by
      have h1 : (-1 : ℂ) ^ (-(n - 1) + 1) = -((-1 : ℂ) ^ (n + 1)) := by
        calc (-1 : ℂ) ^ (-(n - 1) + 1)
            = (-1 : ℂ) ^ ((n + 1) + 2 * (1 - n) - 1) := by congr 1; ring
          _ = (-1 : ℂ) ^ ((n + 1) + 2 * (1 - n)) * (-1 : ℂ) ^ (-1 : ℤ) :=
              zpow_sub₀ (by norm_num) _ _
          _ = -((-1 : ℂ) ^ (n + 1)) := by rw [neg_one_zpow_add_two_mul]; norm_num
      rw [h1]; ring
    have hexp :
        2 * (-((-(n - 1) - 1) * (-(n - 1) - 2)) / 6) = -(n * (n + 1) / 3) := by
      have hnum : -((-(n - 1) - 1) * (-(n - 1) - 2)) = 6 * (-t) := by nlinarith
      have hnum2 : n * (n + 1) = 3 * (2 * t) := by linarith
      rw [hnum, hnum2, Int.mul_ediv_cancel_left _ (by norm_num),
        Int.mul_ediv_cancel_left _ (by norm_num)]
      ring
    rw [← zpow_natCast q 2, ← zpow_mul, Nat.cast_ofNat, hexp, hsign]

/-! ### Section 2: General summability, involution, and transfer helpers -/

private lemma sum_range_eq_zero_of_involution {N : ℕ} {f : ℕ → ℂ}
    (hf : ∀ n < N, f (N - 1 - n) = -f n) :
    ∑ n ∈ Finset.range N, f n = 0 := by
  have hrev : ∑ n ∈ Finset.range N, f (N - 1 - n) = ∑ n ∈ Finset.range N, f n := by
    refine Finset.sum_bij (fun n _ => N - 1 - n) ?_ ?_ ?_ ?_
    · intro n hn; rw [Finset.mem_range] at hn ⊢; omega
    · intro a ha b hb h; rw [Finset.mem_range] at ha hb; omega
    · intro b hb; rw [Finset.mem_range] at hb
      exact ⟨N - 1 - b, Finset.mem_range.mpr (by omega), by omega⟩
    · intro _ _; rfl
  have hneg : ∑ n ∈ Finset.range N, f (N - 1 - n) = -(∑ n ∈ Finset.range N, f n) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun n hn => hf n (Finset.mem_range.mp hn)
  have h2 : (2 : ℂ) * ∑ n ∈ Finset.range N, f n = 0 := by
    calc (2 : ℂ) * ∑ n ∈ Finset.range N, f n
        = (∑ n ∈ Finset.range N, f n) + (∑ n ∈ Finset.range N, f (N - 1 - n)) := by
            rw [hrev]; ring
      _ = (∑ n ∈ Finset.range N, f n) + -(∑ n ∈ Finset.range N, f n) := by rw [hneg]
      _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Summability of `r ^ e n * B ^ n` when `0 ≤ r < 1` and `e n` grows quadratically
(`n ^ 2 ≤ c * e n`). -/
lemma summable_quad_exp_mul_pow {r B : ℝ} {c : ℕ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hB0 : 0 ≤ B) (hc : 0 < c) {e : ℕ → ℕ} (he : ∀ n : ℕ, n ^ 2 ≤ c * e n) :
    Summable fun n : ℕ => r ^ e n * B ^ n := by
  have htend : Filter.Tendsto (fun k : ℕ => r ^ k * B) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const B
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp htend (1 / 2) (by norm_num)
  have hKB : r ^ K * B ≤ 1 / 2 := by
    have h1 := hK K le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hr0 K) hB0)] at h1
    exact h1.le
  rw [← summable_nat_add_iff (c * K)]
  refine ((summable_geometric_of_lt_one (by norm_num)
    (by norm_num : (1 / 2 : ℝ) < 1)).comp_injective (add_left_injective (c * K))).of_nonneg_of_le
    (fun _ => mul_nonneg (pow_nonneg hr0 _) (pow_nonneg hB0 _)) fun n => ?_
  dsimp only [Function.comp_apply]
  set m : ℕ := n + c * K
  have hKm : K * m ≤ e m := by
    have h1 : c * (K * m) ≤ m ^ 2 := by
      calc c * (K * m) = (c * K) * m := by ring
        _ ≤ m * m := Nat.mul_le_mul_right m (Nat.le_add_left (c * K) n)
        _ = m ^ 2 := (sq m).symm
    have h2 : c * (K * m) ≤ c * e m := h1.trans (he m)
    exact Nat.le_of_mul_le_mul_left h2 hc
  calc r ^ e m * B ^ m
      ≤ r ^ (K * m) * B ^ m :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr0 hr1.le hKm) (pow_nonneg hB0 m)
    _ = (r ^ K * B) ^ m := by rw [pow_mul, mul_pow]
    _ ≤ (1 / 2 : ℝ) ^ m := pow_le_pow_left₀ (mul_nonneg (pow_nonneg hr0 K) hB0) hKB m

/-- Splits a summable `ℕ`-indexed series into residue classes modulo 3. -/
lemma tsum_nat_split_three {f : ℕ → ℂ} (hf : Summable f) :
    (∑' n : ℕ, f n) = ∑' k : ℕ, (f (3 * k) + f (3 * k + 1) + f (3 * k + 2)) := by
  let e : ℕ × Fin 3 ≃ ℕ :=
    { toFun := fun p => 3 * p.1 + p.2.1
      invFun := fun n => (n / 3, ⟨n % 3, Nat.mod_lt n (by decide)⟩)
      left_inv := fun ⟨k, ⟨r, hr⟩⟩ => by
        ext
        · dsimp; omega
        · dsimp; omega
      right_inv := fun n => by dsimp; omega }
  have hprod : Summable fun p : ℕ × Fin 3 => f (e p) := e.summable_iff.mpr hf
  rw [← e.tsum_eq f, hprod.tsum_prod]
  refine tsum_congr fun k => ?_
  rw [tsum_fintype, Fin.sum_univ_three]
  simp [e, add_assoc]

private lemma sum_Icc_two_mul_eq_even_add_odd {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    (∑ j ∈ Finset.Icc 0 (2 * n), f j) =
      (∑ k ∈ Finset.range (n + 1), f (2 * k)) + ∑ k ∈ Finset.range n, f (2 * k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : Finset.Icc 0 (2 * (n + 1)) =
        insert (2 * n + 2) (insert (2 * n + 1) (Finset.Icc 0 (2 * n))) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp), ih,
      Finset.sum_range_succ (fun k => f (2 * k)) (n + 1),
      Finset.sum_range_succ (fun k => f (2 * k + 1)) n]
    have h2 : 2 * (n + 1) = 2 * n + 2 := by ring
    rw [h2, add_comm (f (2 * n + 2)), add_comm (f (2 * n + 1))]
    ac_rfl

/-- Absolute summability of `rankGenSeries z` evaluated at `q` when `‖z‖ = 1` and `‖q‖ < 1`. -/
lemma summable_norm_coeff_rankGenSeries_of_norm_eq_one {z q : ℂ} (hz : ‖z‖ = 1)
    (hq : ‖q‖ < 1) :
    Summable fun n : ℕ => ‖coeff n (rankGenSeries z) * q ^ n‖ := by
  have hq_re : ‖(‖q‖ : ℂ)‖ < 1 := by
    simpa [Complex.norm_real, abs_of_nonneg (norm_nonneg q)] using hq
  have h1 : Summable fun n : ℕ => coeff n (rankGenSeries 1) * (‖q‖ : ℂ) ^ n :=
    summable_rankGenSeries_eval one_ne_zero (by simpa using hq_re) (by simpa using hq_re) hq_re
  have hre : Summable fun n : ℕ => (coeff n (rankGenSeries 1) * (‖q‖ : ℂ) ^ n).re :=
    Complex.reCLM.summable h1
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hre
  have hcoeff1 : (coeff n (rankGenSeries 1) * (‖q‖ : ℂ) ^ n).re =
      (∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (rankCount m n : ℝ)) * ‖q‖ ^ n := by
    rw [coeff_rankGenSeries]
    have hcast :
        (∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (rankCount m n : ℂ) * (1 : ℂ) ^ m) * (‖q‖ : ℂ) ^ n =
          (((∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (rankCount m n : ℝ)) * ‖q‖ ^ n : ℝ) : ℂ) := by
      push_cast
      simp
    rw [hcast, Complex.ofReal_re]
  rw [hcoeff1, norm_mul, norm_pow, coeff_rankGenSeries]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg q) n)
  calc ‖∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (rankCount m n : ℂ) * z ^ m‖
      ≤ ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), ‖(rankCount m n : ℂ) * z ^ m‖ := norm_sum_le _ _
    _ = ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), (rankCount m n : ℝ) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [norm_mul, norm_zpow, hz, one_zpow, mul_one, Complex.norm_natCast]

/-- Evaluates a `PowerSeries.WithPiTopology` infinite sum `∑' n, F n` at `q` when `F n` vanishes
below degree `n` and the double norm sum converges. -/
lemma eval_tsum_ps {F : ℕ → ℂ⟦X⟧} (hsupp : ∀ n d : ℕ, d < n → coeff d (F n) = 0)
    {q : ℂ} (hrow : ∀ n : ℕ, Summable fun d : ℕ => ‖coeff d (F n) * q ^ d‖)
    (houter : Summable fun n : ℕ => ∑' d : ℕ, ‖coeff d (F n) * q ^ d‖) :
    (∀ d : ℕ, coeff d (∑' n : ℕ, F n) = ∑ n ∈ Finset.range (d + 1), coeff d (F n)) ∧
    (Summable fun d : ℕ => ‖coeff d (∑' n : ℕ, F n) * q ^ d‖) ∧
    (∑' d : ℕ, coeff d (∑' n : ℕ, F n) * q ^ d) =
      ∑' n : ℕ, ∑' d : ℕ, coeff d (F n) * q ^ d := by
  have hhas : HasSum F (PowerSeries.mk fun d => ∑ n ∈ Finset.range (d + 1), coeff d (F n)) := by
    rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
    intro d
    rw [coeff_mk]
    exact hasSum_sum_of_ne_finset_zero fun n hn =>
      hsupp n d (by simp only [Finset.mem_range] at hn; omega)
  have hcoeff : ∀ d : ℕ, coeff d (∑' n : ℕ, F n) = ∑ n ∈ Finset.range (d + 1), coeff d (F n) := by
    intro d; rw [hhas.tsum_eq, coeff_mk]
  have hdbl_norm : Summable fun p : ℕ × ℕ => ‖coeff p.2 (F p.1) * q ^ p.2‖ :=
    (summable_prod_of_nonneg fun _ => norm_nonneg _).mpr ⟨hrow, houter⟩
  have hcol_norm : Summable fun d : ℕ => ∑' n : ℕ, ‖coeff d (F n) * q ^ d‖ :=
    hdbl_norm.prod_symm.prod
  have hsum_norm : Summable fun d : ℕ => ‖coeff d (∑' n : ℕ, F n) * q ^ d‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun d => ?_) hcol_norm
    rw [hcoeff d, Finset.sum_mul]
    calc ‖∑ n ∈ Finset.range (d + 1), coeff d (F n) * q ^ d‖
        ≤ ∑ n ∈ Finset.range (d + 1), ‖coeff d (F n) * q ^ d‖ := norm_sum_le _ _
      _ ≤ ∑' n : ℕ, ‖coeff d (F n) * q ^ d‖ :=
          (hdbl_norm.prod_symm.prod_factor d).sum_le_tsum _ (fun _ _ => norm_nonneg _)
  have htsum_eq : (∑' d : ℕ, coeff d (∑' n : ℕ, F n) * q ^ d) =
      ∑' n : ℕ, ∑' d : ℕ, coeff d (F n) * q ^ d := by
    have hcol : ∀ d : ℕ, coeff d (∑' n : ℕ, F n) * q ^ d = ∑' n : ℕ, coeff d (F n) * q ^ d := by
      intro d
      rw [hcoeff d, Finset.sum_mul]
      symm
      exact tsum_eq_sum fun n hn => by
        rw [hsupp n d (by simp only [Finset.mem_range] at hn; omega), zero_mul]
    simp_rw [hcol]
    exact Summable.tsum_comm (f := fun n d => coeff d (F n) * q ^ d) hdbl_norm.of_norm
  exact ⟨hcoeff, hsum_norm, htsum_eq⟩

/-- Evaluation and norm-sum of the single-term power series `C c * X ^ a` at `q`. -/
lemma coeff_C_mul_X_pow_tsum_eval (c q : ℂ) (a : ℕ) :
    (Summable fun d : ℕ => ‖coeff d (C c * (X : ℂ⟦X⟧) ^ a) * q ^ d‖) ∧
    (∑' d : ℕ, coeff d (C c * (X : ℂ⟦X⟧) ^ a) * q ^ d) = c * q ^ a ∧
    (∑' d : ℕ, ‖coeff d (C c * (X : ℂ⟦X⟧) ^ a) * q ^ d‖) = ‖c‖ * ‖q‖ ^ a := by
  have hpt : ∀ d : ℕ, coeff d (C c * (X : ℂ⟦X⟧) ^ a) * q ^ d = if d = a then c * q ^ a else 0 := by
    intro d
    rw [coeff_C_mul, coeff_X_pow]
    split_ifs <;> simp [*]
  have hpt_n : ∀ d : ℕ, ‖coeff d (C c * (X : ℂ⟦X⟧) ^ a) * q ^ d‖ =
      if d = a then ‖c‖ * ‖q‖ ^ a else 0 := by
    intro d; rw [hpt d]; split_ifs <;> simp
  simp_rw [hpt_n, hpt]
  refine ⟨summable_of_ne_finset_zero (s := {a}) fun d hd => by simp_all, ?_, ?_⟩
  · rw [tsum_eq_single a fun d hd => by simp [hd]]; simp
  · rw [tsum_eq_single a fun d hd => by simp [hd]]; simp

/-- `IsLaurentPoly f` means `z ^ M * f z = P.eval z` for some `M : ℕ` and `P : Polynomial ℂ`. -/
def IsLaurentPoly (f : ℂ → ℂ) : Prop :=
  ∃ M : ℕ, ∃ P : Polynomial ℂ, ∀ z : ℂ, z ≠ 0 → z ^ M * f z = P.eval z

/-- Definitional characterization of `IsLaurentPoly`. -/
theorem IsLaurentPoly_def (f : ℂ → ℂ) :
    IsLaurentPoly f ↔ ∃ M : ℕ, ∃ P : Polynomial ℂ, ∀ z : ℂ, z ≠ 0 → z ^ M * f z = P.eval z :=
  Iff.rfl

/-- Constant functions are Laurent polynomials. -/
lemma isLaurentPoly_const (c : ℂ) : IsLaurentPoly (fun _ => c) :=
  ⟨0, Polynomial.C c, fun _ _ => by simp⟩

/-- Integer powers `z ↦ z ^ j` are Laurent polynomials. -/
lemma isLaurentPoly_zpow (j : ℤ) : IsLaurentPoly (fun z => z ^ j) := by
  refine ⟨j.natAbs, Polynomial.X ^ (j + (j.natAbs : ℤ)).toNat, fun z hz => ?_⟩
  rw [Polynomial.eval_pow, Polynomial.eval_X, ← zpow_natCast z j.natAbs, ← zpow_add₀ hz,
    ← zpow_natCast]
  congr 1
  have hnn : 0 ≤ j + (j.natAbs : ℤ) := by
    rcases Int.natAbs_eq j with h | h <;> omega
  rw [Int.toNat_of_nonneg hnn, add_comm]

/-- Sums of Laurent polynomials are Laurent polynomials. -/
lemma isLaurentPoly_add {f g : ℂ → ℂ} (hf : IsLaurentPoly f) (hg : IsLaurentPoly g) :
    IsLaurentPoly (fun z => f z + g z) := by
  obtain ⟨M, P, hP⟩ := hf
  obtain ⟨N, Q, hQ⟩ := hg
  refine ⟨M + N, Polynomial.X ^ N * P + Polynomial.X ^ M * Q, fun z hz => ?_⟩
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  rw [mul_add, ← hP z hz, ← hQ z hz, pow_add]
  ring

/-- Differences of Laurent polynomials are Laurent polynomials. -/
lemma isLaurentPoly_sub {f g : ℂ → ℂ} (hf : IsLaurentPoly f) (hg : IsLaurentPoly g) :
    IsLaurentPoly (fun z => f z - g z) := by
  obtain ⟨M, P, hP⟩ := hf
  obtain ⟨N, Q, hQ⟩ := hg
  refine ⟨M + N, Polynomial.X ^ N * P - Polynomial.X ^ M * Q, fun z hz => ?_⟩
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  rw [mul_sub, ← hP z hz, ← hQ z hz, pow_add]
  ring

/-- Products of Laurent polynomials are Laurent polynomials. -/
lemma isLaurentPoly_mul {f g : ℂ → ℂ} (hf : IsLaurentPoly f) (hg : IsLaurentPoly g) :
    IsLaurentPoly (fun z => f z * g z) := by
  obtain ⟨M, P, hP⟩ := hf
  obtain ⟨N, Q, hQ⟩ := hg
  refine ⟨M + N, P * Q, fun z hz => ?_⟩
  rw [Polynomial.eval_mul, ← hP z hz, ← hQ z hz, pow_add]
  ring

/-- Finite sums of Laurent polynomials are Laurent polynomials. -/
lemma isLaurentPoly_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ}
    (hf : ∀ i ∈ s, IsLaurentPoly (f i)) :
    IsLaurentPoly (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isLaurentPoly_const 0
  | @insert a s ha ih =>
    have hrew : (fun z => ∑ i ∈ insert a s, f i z) = fun z => f a z + ∑ i ∈ s, f i z := by
      ext z; exact Finset.sum_insert ha
    rw [hrew]
    exact isLaurentPoly_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Each coefficient of a product of power series with Laurent-polynomial coefficients is a
Laurent polynomial. -/
lemma isLaurentPoly_coeff_mul {F G : ℂ → ℂ⟦X⟧}
    (hF : ∀ d, IsLaurentPoly fun z => coeff d (F z))
    (hG : ∀ d, IsLaurentPoly fun z => coeff d (G z)) (d : ℕ) :
    IsLaurentPoly fun z => coeff d (F z * G z) := by
  have hrew : (fun z => coeff d (F z * G z)) =
      fun z => ∑ ij ∈ Finset.antidiagonal d, coeff ij.1 (F z) * coeff ij.2 (G z) := by
    ext z; exact PowerSeries.coeff_mul d (F z) (G z)
  rw [hrew]
  exact isLaurentPoly_finset_sum _ fun ij _ => isLaurentPoly_mul (hF ij.1) (hG ij.2)

/-- Each coefficient of `qPochInfPS (C (f z) * X ^ a) (X ^ b)` is a Laurent polynomial in `z` when
`f` is a Laurent polynomial and `0 < b`. -/
lemma isLaurentPoly_coeff_qPochInfPS {f : ℂ → ℂ} (hf : IsLaurentPoly f) {a b : ℕ}
    (hb : 0 < b) (d : ℕ) :
    IsLaurentPoly fun z => coeff d (qPochInfPS (C (f z) * X ^ a) (X ^ b)) := by
  have hrew : (fun z => coeff d (qPochInfPS (C (f z) * X ^ a) (X ^ b))) =
      fun z => coeff d (qPochPS (C (f z) * X ^ a) (X ^ b) (d + 1)) := by
    ext z
    have hXb : constantCoeff ((X : ℂ⟦X⟧) ^ b) = 0 := by simp [hb.ne']
    have hp := PowerSeries.hasProd_one_sub_mul_pow (C (f z) * X ^ a) hXb
    rw [qPochInfPS_def, hp.tprod_eq, coeff_mk, qPochPS_def]
  rw [hrew]
  suffices ∀ N d : ℕ, IsLaurentPoly fun z => coeff d (qPochPS (C (f z) * X ^ a) (X ^ b) N) from
    this (d + 1) d
  intro N
  induction N with
  | zero =>
    intro d
    simpa [qPochPS_zero] using isLaurentPoly_const (coeff d (1 : ℂ⟦X⟧))
  | succ N ih =>
    intro d
    have hstep : ∀ z : ℂ, coeff d (qPochPS (C (f z) * X ^ a) (X ^ b) (N + 1)) =
        coeff d (qPochPS (C (f z) * X ^ a) (X ^ b) N) -
          f z * (if a + b * N ≤ d then
            coeff (d - (a + b * N)) (qPochPS (C (f z) * X ^ a) (X ^ b) N) else 0) := by
      intro z
      rw [qPochPS_succ, ← pow_mul, mul_assoc (C (f z)), ← pow_add, mul_sub, mul_one,
        show qPochPS (C (f z) * X ^ a) (X ^ b) N * (C (f z) * X ^ (a + b * N)) =
          C (f z) * (X ^ (a + b * N) * qPochPS (C (f z) * X ^ a) (X ^ b) N) by ring,
        map_sub, coeff_C_mul, coeff_X_pow_mul']
    simp_rw [hstep]
    by_cases hle : a + b * N ≤ d
    · simp only [hle, ↓reduceIte]
      exact isLaurentPoly_sub (ih d) (isLaurentPoly_mul hf (ih (d - (a + b * N))))
    · simp only [hle, ↓reduceIte, mul_zero, sub_zero]
      exact ih d

/-- Two Laurent polynomials that agree on the unit circle away from `±1` agree on all `z ≠ 0`. -/
lemma laurent_eq_of_unitCircle {f g : ℂ → ℂ} (hf : IsLaurentPoly f) (hg : IsLaurentPoly g)
    (heq : ∀ z : ℂ, ‖z‖ = 1 → z ≠ 1 → z ≠ -1 → f z = g z) :
    ∀ z : ℂ, z ≠ 0 → f z = g z := by
  obtain ⟨M, P, hP⟩ := hf
  obtain ⟨N, Q, hQ⟩ := hg
  set K : ℕ := max M N
  set P' : Polynomial ℂ := Polynomial.X ^ (K - M) * P
  set Q' : Polynomial ℂ := Polynomial.X ^ (K - N) * Q
  have hP' : ∀ z : ℂ, z ≠ 0 → z ^ K * f z = P'.eval z := by
    intro z hz
    simp only [P', Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, ← hP z hz]
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (le_max_left M N)]
  have hQ' : ∀ z : ℂ, z ≠ 0 → z ^ K * g z = Q'.eval z := by
    intro z hz
    simp only [Q', Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, ← hQ z hz]
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (le_max_right M N)]
  let φ : ℕ → ℂ := fun k =>
    let m : ℝ := (k + 1 : ℝ)
    (((m ^ 2 - 1) / (m ^ 2 + 1) : ℝ) : ℂ) + (((2 * m) / (m ^ 2 + 1) : ℝ) : ℂ) * Complex.I
  have hφ_norm : ∀ k : ℕ, ‖φ k‖ = 1 := by
    intro k
    set m : ℝ := (k + 1 : ℝ)
    have hm : 0 < m ^ 2 + 1 := by positivity
    have hns : Complex.normSq (φ k) = 1 := by
      simp only [φ, Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
        Complex.add_im, Complex.mul_im, zero_add]
      field_simp [hm.ne']
      ring
    rw [Complex.norm_def, hns, Real.sqrt_one]
  have hφ_im_pos : ∀ k : ℕ, 0 < (φ k).im := by
    intro k
    simp only [φ, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
    positivity
  have hφ_inj : Function.Injective φ := by
    intro a b h
    have hre := congrArg Complex.re h
    simp only [φ, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero] at hre
    have ha : (0 : ℝ) < (a + 1 : ℝ) ^ 2 + 1 := by positivity
    have hb : (0 : ℝ) < (b + 1 : ℝ) ^ 2 + 1 := by positivity
    rw [div_eq_div_iff ha.ne' hb.ne'] at hre
    have hsq : ((a : ℝ) + 1) ^ 2 = ((b : ℝ) + 1) ^ 2 := by nlinarith
    have hlin : (a : ℝ) + 1 = (b : ℝ) + 1 := by nlinarith
    exact_mod_cast (by linarith : (a : ℝ) = (b : ℝ))
  have hPQ : P' = Q' := by
    by_contra hne
    have hsub_ne : P' - Q' ≠ 0 := sub_ne_zero.mpr hne
    have hroot : ∀ k : ℕ, φ k ∈ (P' - Q').roots.toFinset := by
      intro k
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne, Polynomial.IsRoot.def,
        Polynomial.eval_sub, sub_eq_zero]
      have h0 : φ k ≠ 0 := fun h0 => by
        have := hφ_norm k; rw [h0, norm_zero] at this; norm_num at this
      have h1 : φ k ≠ 1 := fun h1 => by
        have := hφ_im_pos k; rw [h1, Complex.one_im] at this; exact lt_irrefl 0 this
      have hm1 : φ k ≠ -1 := fun hm1 => by
        have := hφ_im_pos k; rw [hm1, Complex.neg_im, Complex.one_im, neg_zero] at this
        exact lt_irrefl 0 this
      rw [← hP' (φ k) h0, ← hQ' (φ k) h0, heq (φ k) (hφ_norm k) h1 hm1]
    have hcard : ∀ n : ℕ, n ≤ (P' - Q').roots.toFinset.card := fun n => by
      have hsub : (Finset.range n).image φ ⊆ (P' - Q').roots.toFinset := by
        intro x hx
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
        exact hroot k
      calc n = (Finset.range n).card := (Finset.card_range n).symm
        _ = ((Finset.range n).image φ).card := (Finset.card_image_of_injective _ hφ_inj).symm
        _ ≤ (P' - Q').roots.toFinset.card := Finset.card_le_card hsub
    exact absurd (hcard ((P' - Q').roots.toFinset.card + 1)) (by omega)
  intro z hz
  apply mul_left_cancel₀ (pow_ne_zero K hz)
  rw [hP' z hz, hQ' z hz, hPQ]

/-! ### Section 3: Equation `(eq:rankid2)` and Corollary `(eq:T4EHRid)` -/

private noncomputable def g2Term (q : ℂ) (m : ℤ) (n : ℕ) : ℂ :=
  leg3 ((n : ℤ) - 1) * q ^ (m * (m - 1) / 2 - m * (n : ℤ) + (n : ℤ) * ((n : ℤ) + 1) / 6)

private lemma summable_g2Term {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (m : ℤ) :
    Summable (g2Term q m) := by
  have hqpos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  let N : ℕ := 6 * m.natAbs + 12
  rw [← summable_nat_add_iff N]
  have hgeom : Summable fun k : ℕ => ‖q‖ ^ (k + N) :=
    (summable_nat_add_iff N).mpr (summable_geometric_of_lt_one hqpos.le hq1)
  refine Summable.of_norm_bounded hgeom fun k => ?_
  set n : ℕ := k + N
  have hexp_ge : (n : ℤ) ≤ m * (m - 1) / 2 - m * (n : ℤ) + (n : ℤ) * ((n : ℤ) + 1) / 6 := by
    have hmn : m ≤ (m.natAbs : ℤ) := Int.le_natAbs
    have hm01 : 0 ≤ m * (m - 1) := by
      rcases le_or_gt m 0 with hm | hm
      · nlinarith
      · have : 1 ≤ m := by omega
        nlinarith
    have h1 : 0 ≤ m * (m - 1) / 2 := Int.ediv_nonneg hm01 (by decide)
    have h2 : 6 * (((m.natAbs : ℤ) + 1) * (n : ℤ)) ≤ (n : ℤ) * ((n : ℤ) + 1) := by
      have hnN : (6 * m.natAbs + 12 : ℤ) ≤ (n : ℤ) := by exact_mod_cast Nat.le_add_left N k
      nlinarith
    have h3 : ((m.natAbs : ℤ) + 1) * (n : ℤ) ≤ (n : ℤ) * ((n : ℤ) + 1) / 6 :=
      Int.le_ediv_of_mul_le (by decide) (by linarith)
    have h4 : m * (n : ℤ) ≤ (m.natAbs : ℤ) * (n : ℤ) := by nlinarith
    linarith
  rw [g2Term, norm_mul, norm_zpow]
  calc ‖leg3 ((n : ℤ) - 1)‖ * ‖q‖ ^ (m * (m - 1) / 2 - m * (n : ℤ) + (n : ℤ) * ((n : ℤ) + 1) / 6)
      ≤ 1 * ‖q‖ ^ (n : ℤ) := by
        refine mul_le_mul (norm_leg3_le _) ?_ (zpow_nonneg hqpos.le _) zero_le_one
        exact zpow_le_zpow_right_of_le_one₀ hqpos hq1.le hexp_ge
    _ = ‖q‖ ^ n := by rw [one_mul, zpow_natCast]

private lemma tsum_g2Term_symm {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (k : ℕ) :
    (∑' n : ℕ, g2Term q (k : ℤ) n) = ∑' n : ℕ, g2Term q (-(k : ℤ)) n := by
  have hsum := summable_g2Term hq0 hq1 (k : ℤ)
  rw [← hsum.sum_add_tsum_nat_add (6 * k)]
  have hpre : ∑ n ∈ Finset.range (6 * k), g2Term q (k : ℤ) n = 0 := by
    refine sum_range_eq_zero_of_involution fun n hn => ?_
    simp only [g2Term]
    have hcast : ((6 * k - 1 - n : ℕ) : ℤ) = 6 * (k : ℤ) - 1 - (n : ℤ) := by omega
    rw [hcast]
    have hleg : leg3 (6 * (k : ℤ) - 1 - (n : ℤ) - 1) = -leg3 ((n : ℤ) - 1) := by
      rw [show 6 * (k : ℤ) - 1 - (n : ℤ) - 1 = -((n : ℤ) - 1) + 3 * (2 * (k : ℤ) - 1) by ring,
        leg3_add_mul_three, leg3_neg]
    rw [hleg]
    by_cases hl : leg3 ((n : ℤ) - 1) = 0
    · simp [hl]
    · have hndvd : ((n : ℤ) - 1) % 3 ≠ 0 := fun h0 => hl (by simp [leg3_def, h0])
      have h6a : 6 ∣ (n : ℤ) * ((n : ℤ) + 1) :=
        six_dvd_mul_succ_of_sub_one_mod_three_ne_zero hndvd
      have h6b : 6 ∣ (6 * (k : ℤ) - 1 - (n : ℤ)) * ((6 * (k : ℤ) - 1 - (n : ℤ)) + 1) :=
        six_dvd_mul_succ_of_sub_one_mod_three_ne_zero (by omega)
      obtain ⟨ta, hta⟩ := h6a
      obtain ⟨tb, htb⟩ := h6b
      have hexp :
          -(k : ℤ) * (6 * (k : ℤ) - 1 - (n : ℤ)) +
              (6 * (k : ℤ) - 1 - (n : ℤ)) * (6 * (k : ℤ) - 1 - (n : ℤ) + 1) / 6 =
            -(k : ℤ) * (n : ℤ) + (n : ℤ) * ((n : ℤ) + 1) / 6 := by
        rw [hta, htb, Int.mul_ediv_cancel_left _ (by norm_num),
          Int.mul_ediv_cancel_left _ (by norm_num)]
        linarith
      have hexp' :
          (k : ℤ) * ((k : ℤ) - 1) / 2 - (k : ℤ) * (6 * (k : ℤ) - 1 - (n : ℤ)) +
              (6 * (k : ℤ) - 1 - (n : ℤ)) * (6 * (k : ℤ) - 1 - (n : ℤ) + 1) / 6 =
            (k : ℤ) * ((k : ℤ) - 1) / 2 - (k : ℤ) * (n : ℤ) + (n : ℤ) * ((n : ℤ) + 1) / 6 := by
        linarith
      rw [hexp', neg_mul]
  rw [hpre, zero_add]
  refine tsum_congr fun r => ?_
  simp only [g2Term]
  have hcast : ((r + 6 * k : ℕ) : ℤ) = (r : ℤ) + 6 * (k : ℤ) := by push_cast; ring
  rw [hcast]
  have hleg : leg3 ((r : ℤ) + 6 * (k : ℤ) - 1) = leg3 ((r : ℤ) - 1) := by
    rw [show (r : ℤ) + 6 * (k : ℤ) - 1 = ((r : ℤ) - 1) + 3 * (2 * (k : ℤ)) by ring,
      leg3_add_mul_three]
  rw [hleg]
  by_cases hl : leg3 ((r : ℤ) - 1) = 0
  · simp [hl]
  · have hndvd : ((r : ℤ) - 1) % 3 ≠ 0 := fun h0 => hl (by simp [leg3_def, h0])
    have h6a : 6 ∣ (r : ℤ) * ((r : ℤ) + 1) :=
      six_dvd_mul_succ_of_sub_one_mod_three_ne_zero hndvd
    have h6b : 6 ∣ ((r : ℤ) + 6 * (k : ℤ)) * ((r : ℤ) + 6 * (k : ℤ) + 1) :=
      six_dvd_mul_succ_of_sub_one_mod_three_ne_zero (by omega)
    have h2k : 2 ∣ (k : ℤ) * ((k : ℤ) - 1) := by
      rw [show (k : ℤ) * ((k : ℤ) - 1) = ((k : ℤ) - 1) * (((k : ℤ) - 1) + 1) by ring]
      exact (Int.even_mul_succ_self ((k : ℤ) - 1)).two_dvd
    have h2k2 : 2 ∣ (-(k : ℤ)) * (-(k : ℤ) - 1) := by
      rw [show (-(k : ℤ)) * (-(k : ℤ) - 1) = (k : ℤ) * ((k : ℤ) + 1) by ring]
      exact (Int.even_mul_succ_self (k : ℤ)).two_dvd
    obtain ⟨ta, hta⟩ := h6a; obtain ⟨tb, htb⟩ := h6b
    obtain ⟨u1, hu1⟩ := h2k; obtain ⟨u2, hu2⟩ := h2k2
    have hexp :
        (k : ℤ) * ((k : ℤ) - 1) / 2 - (k : ℤ) * ((r : ℤ) + 6 * (k : ℤ)) +
            ((r : ℤ) + 6 * (k : ℤ)) * ((r : ℤ) + 6 * (k : ℤ) + 1) / 6 =
          -(k : ℤ) * (-(k : ℤ) - 1) / 2 - -(k : ℤ) * (r : ℤ) + (r : ℤ) * ((r : ℤ) + 1) / 6 := by
      rw [hta, htb, hu1, hu2, Int.mul_ediv_cancel_left _ (by norm_num),
        Int.mul_ediv_cancel_left _ (by norm_num), Int.mul_ediv_cancel_left _ (by norm_num),
        Int.mul_ediv_cancel_left _ (by norm_num)]
      linarith
    rw [hexp]

private lemma tsum_g2Term_eq_natAbs {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (m : ℤ) :
    (∑' n : ℕ, g2Term q m n) = ∑' n : ℕ, g2Term q (-(m.natAbs : ℤ)) n := by
  rcases Int.natAbs_eq m with h | h
  · conv_lhs => rw [h]
    exact tsum_g2Term_symm hq0 hq1 m.natAbs
  · conv_lhs => rw [h]

private noncomputable def h2Term (z q : ℂ) (n : ℕ) (m : ℤ) : ℂ :=
  if 3 * m.natAbs ≤ n then
    (-1 : ℂ) ^ (m + 1) * leg3 ((n : ℤ) - 1) *
      q ^ ((n : ℤ) * ((n : ℤ) + 1) / 6 - m ^ 2) * z ^ m
  else 0

private lemma summable_norm_h2Term {z q : ℂ} (hq1 : ‖q‖ < 1) (hz0 : z ≠ 0) :
    Summable fun p : ℕ × ℤ => ‖h2Term z q p.1 p.2‖ := by
  set R : ℝ := max (max ‖z‖ ‖z‖⁻¹) 1
  have hR1 : 1 ≤ R := le_max_right _ _
  have hR0 : 0 ≤ R := zero_le_one.trans hR1
  have hz_le : ∀ m : ℤ, ‖z ^ m‖ ≤ R ^ m.natAbs := by
    intro m
    rw [norm_zpow]
    rcases Int.natAbs_eq m with h | h
    · conv_lhs => rw [h]
      rw [zpow_natCast]
      exact pow_le_pow_left₀ (norm_nonneg z)
        ((le_max_left ‖z‖ ‖z‖⁻¹).trans (le_max_left _ 1)) _
    · conv_lhs => rw [h]
      rw [zpow_neg, zpow_natCast, ← inv_pow]
      exact pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg z))
        ((le_max_right ‖z‖ ‖z‖⁻¹).trans (le_max_left _ 1)) _
  rw [summable_prod_of_nonneg fun _ => norm_nonneg _]
  refine ⟨fun n => summable_of_ne_finset_zero (s := Finset.Icc (-(n : ℤ)) (n : ℤ)) fun m hm => by
    have hnot : ¬ 3 * m.natAbs ≤ n := by
      simp only [Finset.mem_Icc] at hm; omega
    simp [h2Term, hnot], ?_⟩
  rw [← summable_nat_add_iff 18]
  have hmaj18 : Summable fun k : ℕ => ‖q‖ ^ ((k + 18) ^ 2 / 18) * (3 * (2 * R) ^ (k + 18)) := by
    have h1 : Summable fun k : ℕ => ‖q‖ ^ ((k + 18) ^ 2 / 18) * (2 * R) ^ (k + 18) := by
      have h2 := summable_quad_exp_mul_pow (B := 2 * R) (norm_nonneg q) hq1 (by positivity)
        (by decide : 0 < 36) (e := fun n => if n < 18 then n ^ 2 else n ^ 2 / 18) fun n => by
          by_cases hn : n < 18
          · simp only [hn, ↓reduceIte]; nlinarith
          · simp only [hn, ↓reduceIte]
            have : 18 ≤ n := by omega
            have hrem := Nat.div_add_mod (n ^ 2) 18
            have hmod : n ^ 2 % 18 < 18 := Nat.mod_lt _ (by decide)
            nlinarith
      exact ((summable_nat_add_iff 18).mpr h2).congr fun k => by
        have hnot : ¬ k + 18 < 18 := by omega
        simp [hnot]
    exact (h1.mul_left 3).congr fun k => by ring
  refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _) (fun k => ?_) hmaj18
  set n : ℕ := k + 18
  rw [tsum_eq_sum (s := Finset.Icc (-(n : ℤ)) (n : ℤ)) fun m hm => by
    have hnot : ¬ 3 * m.natAbs ≤ n := by simp only [Finset.mem_Icc] at hm; omega
    simp [h2Term, hnot]]
  have hterm : ∀ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
      ‖h2Term z q n m‖ ≤ ‖q‖ ^ (n ^ 2 / 18) * R ^ n := by
    intro m _
    simp only [h2Term]
    split_ifs with hle
    · by_cases hl : leg3 ((n : ℤ) - 1) = 0
      · simp only [hl, mul_zero, zero_mul, norm_zero]
        positivity
      · have hndvd : ((n : ℤ) - 1) % 3 ≠ 0 := fun h0 => hl (by simp [leg3_def, h0])
        have h6 : 6 ∣ (n : ℤ) * ((n : ℤ) + 1) :=
          six_dvd_mul_succ_of_sub_one_mod_three_ne_zero hndvd
        obtain ⟨t, ht⟩ := h6
        have hm2 : 9 * m ^ 2 ≤ (n : ℤ) ^ 2 := by
          have h1 : (3 * (m.natAbs : ℤ)) ^ 2 ≤ (n : ℤ) ^ 2 := by
            have : 3 * (m.natAbs : ℤ) ≤ (n : ℤ) := by exact_mod_cast hle
            nlinarith
          have h2 : ((m.natAbs : ℤ)) ^ 2 = m ^ 2 := Int.natAbs_sq m
          nlinarith
        have he_ge : ((n ^ 2 / 18 : ℕ) : ℤ) ≤ (n : ℤ) * ((n : ℤ) + 1) / 6 - m ^ 2 := by
          rw [ht, Int.mul_ediv_cancel_left _ (by norm_num)]
          have hdiv : 18 * ((n ^ 2 / 18 : ℕ) : ℤ) ≤ (n : ℤ) ^ 2 := by
            exact_mod_cast Nat.mul_div_le (n ^ 2) 18
          nlinarith
        have he_nn : 0 ≤ (n : ℤ) * ((n : ℤ) + 1) / 6 - m ^ 2 :=
          le_trans (Int.natCast_nonneg _) he_ge
        rw [norm_mul, norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
          norm_zpow]
        have hqpow : ‖q‖ ^ ((n : ℤ) * ((n : ℤ) + 1) / 6 - m ^ 2) ≤ ‖q‖ ^ (n ^ 2 / 18) := by
          rw [← Int.toNat_of_nonneg he_nn, zpow_natCast]
          exact pow_le_pow_of_le_one (norm_nonneg q) hq1.le (by omega)
        have hzp : ‖z ^ m‖ ≤ R ^ n :=
          (hz_le m).trans (pow_le_pow_right₀ hR1 (by omega))
        calc ‖leg3 ((n : ℤ) - 1)‖ * ‖q‖ ^ ((n : ℤ) * ((n : ℤ) + 1) / 6 - m ^ 2) * ‖z ^ m‖
            ≤ 1 * ‖q‖ ^ (n ^ 2 / 18) * R ^ n := by
              refine mul_le_mul (mul_le_mul (norm_leg3_le _) hqpow
                (zpow_nonneg (norm_nonneg q) _) zero_le_one) hzp (norm_nonneg _) (by positivity)
          _ = ‖q‖ ^ (n ^ 2 / 18) * R ^ n := by rw [one_mul]
    · rw [norm_zero]; positivity
  calc ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), ‖h2Term z q n m‖
      ≤ ∑ _m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), ‖q‖ ^ (n ^ 2 / 18) * R ^ n :=
        Finset.sum_le_sum hterm
    _ = ((Finset.Icc (-(n : ℤ)) (n : ℤ)).card : ℝ) * (‖q‖ ^ (n ^ 2 / 18) * R ^ n) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3 * (2 : ℝ) ^ n) * (‖q‖ ^ (n ^ 2 / 18) * R ^ n) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hcard : (Finset.Icc (-(n : ℤ)) (n : ℤ)).card = 2 * n + 1 := by
          rw [Int.card_Icc]; omega
        rw [hcard]
        have h2n : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
        have h3 : (2 * n + 1 : ℕ) ≤ 3 * 2 ^ n := by omega
        exact_mod_cast h3
    _ = ‖q‖ ^ (n ^ 2 / 18) * (3 * (2 * R) ^ n) := by rw [mul_pow]; ring

/-- Analytic Hecke–Rogers identity Eq. `(eq:rankid2)` (`arXiv:2012.06676`, Theorem `thm:rankids`).
-/
theorem rankid2_analytic {z q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hz0 : z ≠ 0)
    (hz : ∀ n : ℤ, 1 - z * q ^ (2 * n) ≠ 0) :
    TauCeti.qPochhammerInf (z * q) q * TauCeti.qPochhammerInf (z⁻¹ * q) q *
        TauCeti.qPochhammerInf q q * rankGen z (q ^ 2) =
      ∑' n : ℕ, ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        (-1 : ℂ) ^ j * z ^ j *
          q ^ ((n * (3 * n + 1) / 2 : ℕ) - j.natAbs ^ 2) * (1 - q ^ (2 * n + 1)) := by
  have hq2_1 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by decide)
  have hq6_0 : q ^ 6 ≠ 0 := pow_ne_zero 6 hq0
  have hq6_1 : ‖q ^ 6‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq1 (by decide)
  have h1z : 1 - z ≠ 0 := by simpa using hz 0
  have hq2Inf : TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2_1 hq2_1
  have hlam := rankGen_eq_lambert hq2_1 hz0 fun n => by
    have hpow : (q ^ 2) ^ n = q ^ (2 * n) := by rw [← zpow_natCast q 2, ← zpow_mul]; rfl
    rw [hpow]
    exact (sub_ne_zero.mp (hz n)).symm
  have hj_prod : jTheta z q =
      (1 - z) * (TauCeti.qPochhammerInf (z * q) q * TauCeti.qPochhammerInf (z⁻¹ * q) q *
        TauCeti.qPochhammerInf q q) := by
    rw [jTheta_eq_prod hq1, TauCeti.qPochhammerInf_eq_mul_shift hq1 z, mul_comm q z⁻¹]
    ring
  have hpk : ‖q ^ 6 * q ^ (-(2 ^ 2 : ℤ))‖ < 1 := by
    have hrew : q ^ 6 * q ^ (-(2 ^ 2 : ℤ)) = q ^ 2 := by
      rw [← zpow_natCast q 6, ← zpow_add₀ hq0]
      norm_num
    rw [hrew]; exact hq2_1
  have hbt := bradleyThrush_thm7_5 (k := 2) hq6_0 hq0 (zpow_ne_zero (-2) hq0) hz0
    hq6_1 hq1 (by decide) hpk (by simpa using hz)
  have hlhs_bt :
      TauCeti.qPochhammerInf (z * q) q * TauCeti.qPochhammerInf (z⁻¹ * q) q *
          TauCeti.qPochhammerInf q q * rankGen z (q ^ 2) =
        (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2))⁻¹ *
          (jTheta z q * ∑' n : ℤ, (-1 : ℂ) ^ n * (q ^ 6) ^ (n * (n + 1) / 2) *
            (q ^ (-2 : ℤ)) ^ n / (1 - z * q ^ ((2 : ℤ) * n))) := by
    rw [hlam]
    have hts :
        (∑' n : ℤ, (-1 : ℂ) ^ n * (q ^ 2) ^ (n * (3 * n + 1) / 2) / (1 - z * (q ^ 2) ^ n)) =
          ∑' n : ℤ, (-1 : ℂ) ^ n * (q ^ 6) ^ (n * (n + 1) / 2) *
            (q ^ (-2 : ℤ)) ^ n / (1 - z * q ^ ((2 : ℤ) * n)) := by
      refine tsum_congr fun n => ?_
      have hden : (q ^ 2) ^ n = q ^ ((2 : ℤ) * n) := by
        rw [← zpow_natCast q 2, ← zpow_mul]; rfl
      have h2a : 2 ∣ n * (3 * n + 1) := by
        rcases Int.even_or_odd n with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · exact ⟨t * (6 * t + 1), by ring⟩
        · exact ⟨(2 * t + 1) * (3 * t + 2), by ring⟩
      have h2b : 2 ∣ n * (n + 1) := (Int.even_mul_succ_self n).two_dvd
      obtain ⟨ta, hta⟩ := h2a; obtain ⟨tb, htb⟩ := h2b
      have hnum : (q ^ 2) ^ (n * (3 * n + 1) / 2) =
          (q ^ 6) ^ (n * (n + 1) / 2) * (q ^ (-2 : ℤ)) ^ n := by
        rw [← zpow_natCast q 2, ← zpow_natCast q 6, ← zpow_mul, ← zpow_mul, ← zpow_mul,
          ← zpow_add₀ hq0]
        congr 1
        rw [hta, htb, Int.mul_ediv_cancel_left _ (by norm_num),
          Int.mul_ediv_cancel_left _ (by norm_num)]
        push_cast
        linarith
      rw [hden, hnum, mul_assoc]
    rw [hts, hj_prod]
    field_simp [h1z, hq2Inf]
  simp only [Nat.cast_ofNat] at hbt
  rw [hlhs_bt, hbt, ← tsum_mul_left]
  -- Simplify each Laurent coefficient using `jTheta_neg_two_pred_pow_six`
  have hstep1 :
      (∑' m : ℤ,
        (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2))⁻¹ *
          ((∑' n : ℕ, (-1 : ℂ) ^ (m + (n : ℤ)) * q ^ (((n : ℤ) - m) * ((n : ℤ) - m + 1) / 2) *
            jTheta (q ^ (-((2 : ℤ) * (n : ℤ))) * (q ^ (-2 : ℤ))⁻¹) (q ^ 6)) * z ^ m)) =
      ∑' m : ℤ, (-1 : ℂ) ^ (m + 1) * (∑' n : ℕ, g2Term q m n) * z ^ m := by
    refine tsum_congr fun m => ?_
    rw [← mul_assoc, ← tsum_mul_left, ← tsum_mul_left]
    congr 1; refine tsum_congr fun n => ?_
    have harg : q ^ (-((2 : ℤ) * (n : ℤ))) * (q ^ (-2 : ℤ))⁻¹ = q ^ (-2 * ((n : ℤ) - 1)) := by
      rw [← zpow_neg, ← zpow_add₀ hq0]; congr 1; ring
    rw [harg, jTheta_neg_two_pred_pow_six hq0 hq1 (n : ℤ), g2Term]
    by_cases hl : leg3 ((n : ℤ) - 1) = 0
    · simp [hl]
    · have hndvd : ((n : ℤ) - 1) % 3 ≠ 0 := fun h0 => hl (by simp [leg3_def, h0])
      have h6 : 6 ∣ (n : ℤ) * ((n : ℤ) + 1) :=
        six_dvd_mul_succ_of_sub_one_mod_three_ne_zero hndvd
      have h2a := (Int.even_mul_succ_self ((n : ℤ) - m)).two_dvd
      have h2m : 2 ∣ m * (m - 1) := by
        rw [show m * (m - 1) = (m - 1) * ((m - 1) + 1) by ring]
        exact (Int.even_mul_succ_self (m - 1)).two_dvd
      obtain ⟨t, ht⟩ := h6; obtain ⟨u, hu⟩ := h2a; obtain ⟨v, hv⟩ := h2m
      have hexp :
          ((n : ℤ) - m) * ((n : ℤ) - m + 1) / 2 + -((n : ℤ) * ((n : ℤ) + 1) / 3) =
            m * (m - 1) / 2 - m * (n : ℤ) + (n : ℤ) * ((n : ℤ) + 1) / 6 := by
        have ht3 : (n : ℤ) * ((n : ℤ) + 1) = 3 * (2 * t) := by linarith
        rw [hu, hv, ht, Int.mul_ediv_cancel_left _ (by norm_num),
          Int.mul_ediv_cancel_left _ (by norm_num), Int.mul_ediv_cancel_left _ (by norm_num)]
        have hdiv3 : 6 * t / 3 = 2 * t := by omega
        rw [hdiv3]; linarith
      have hsign : (-1 : ℂ) ^ (m + (n : ℤ)) * (-1 : ℂ) ^ ((n : ℤ) + 1) = (-1 : ℂ) ^ (m + 1) := by
        rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
          show m + (n : ℤ) + ((n : ℤ) + 1) = (m + 1) + 2 * (n : ℤ) by ring,
          neg_one_zpow_add_two_mul]
      calc (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2))⁻¹ *
              ((-1 : ℂ) ^ (m + (n : ℤ)) * q ^ (((n : ℤ) - m) * ((n : ℤ) - m + 1) / 2) *
                ((-1 : ℂ) ^ ((n : ℤ) + 1) * leg3 ((n : ℤ) - 1) *
                  q ^ (-((n : ℤ) * ((n : ℤ) + 1) / 3)) *
                  TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)))
          = ((-1 : ℂ) ^ (m + (n : ℤ)) * (-1 : ℂ) ^ ((n : ℤ) + 1)) * leg3 ((n : ℤ) - 1) *
              (q ^ (((n : ℤ) - m) * ((n : ℤ) - m + 1) / 2) *
                q ^ (-((n : ℤ) * ((n : ℤ) + 1) / 3))) *
              ((TauCeti.qPochhammerInf (q ^ 2) (q ^ 2))⁻¹ *
                TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) := by ring
        _ = (-1 : ℂ) ^ (m + 1) * (leg3 ((n : ℤ) - 1) *
              q ^ (m * (m - 1) / 2 - m * (n : ℤ) + (n : ℤ) * ((n : ℤ) + 1) / 6)) := by
            rw [hsign, ← zpow_add₀ hq0, hexp, inv_mul_cancel₀ hq2Inf, mul_one]; ring
  rw [hstep1]
  -- Apply symmetry `g2Term q m` -> `g2Term q (-|m|)` and shift `n = r + 3 * |m|`
  have hstep2 :
      (∑' m : ℤ, (-1 : ℂ) ^ (m + 1) * (∑' n : ℕ, g2Term q m n) * z ^ m) =
        ∑' m : ℤ, ∑' n : ℕ, h2Term z q n m := by
    refine tsum_congr fun m => ?_
    rw [tsum_g2Term_eq_natAbs hq0 hq1 m, ← tsum_mul_left, ← tsum_mul_right]
    have hsum_h : Summable fun n : ℕ => h2Term z q n m :=
      (summable_norm_h2Term hq1 hz0).of_norm.prod_symm.prod_factor m
    rw [← hsum_h.sum_add_tsum_nat_add (3 * m.natAbs)]
    have hpre : ∑ n ∈ Finset.range (3 * m.natAbs), h2Term z q n m = 0 :=
      Finset.sum_eq_zero fun n hn => by
        have hnot : ¬ 3 * m.natAbs ≤ n := by rw [Finset.mem_range] at hn; omega
        simp [h2Term, hnot]
    rw [hpre, zero_add]
    refine tsum_congr fun r => ?_
    simp only [h2Term, Nat.le_add_left, ↓reduceIte, g2Term]
    have hcast : ((r + 3 * m.natAbs : ℕ) : ℤ) = (r : ℤ) + 3 * (m.natAbs : ℤ) := by
      push_cast; ring
    rw [hcast]
    have hleg : leg3 ((r : ℤ) + 3 * (m.natAbs : ℤ) - 1) = leg3 ((r : ℤ) - 1) := by
      rw [show (r : ℤ) + 3 * (m.natAbs : ℤ) - 1 = ((r : ℤ) - 1) + 3 * (m.natAbs : ℤ) by ring,
        leg3_add_mul_three]
    rw [hleg]
    by_cases hl : leg3 ((r : ℤ) - 1) = 0
    · simp [hl]
    · set a : ℤ := (m.natAbs : ℤ)
      have ha2 : a ^ 2 = m ^ 2 := Int.natAbs_sq m
      have hndvd : ((r : ℤ) - 1) % 3 ≠ 0 := fun h0 => hl (by simp [leg3_def, h0])
      have h6a : 6 ∣ (r : ℤ) * ((r : ℤ) + 1) :=
        six_dvd_mul_succ_of_sub_one_mod_three_ne_zero hndvd
      have h6b : 6 ∣ ((r : ℤ) + 3 * a) * ((r : ℤ) + 3 * a + 1) :=
        six_dvd_mul_succ_of_sub_one_mod_three_ne_zero (by omega)
      have h2a : 2 ∣ (-a) * (-a - 1) := by
        rw [show (-a) * (-a - 1) = a * (a + 1) by ring]
        exact (Int.even_mul_succ_self a).two_dvd
      obtain ⟨ta, hta⟩ := h6a; obtain ⟨tb, htb⟩ := h6b; obtain ⟨u, hu⟩ := h2a
      have hexp :
          (-a) * (-a - 1) / 2 - (-a) * (r : ℤ) + (r : ℤ) * ((r : ℤ) + 1) / 6 =
            ((r : ℤ) + 3 * a) * ((r : ℤ) + 3 * a + 1) / 6 - m ^ 2 := by
        rw [hta, htb, hu, Int.mul_ediv_cancel_left _ (by norm_num),
          Int.mul_ediv_cancel_left _ (by norm_num), Int.mul_ediv_cancel_left _ (by norm_num),
          ← ha2]
        linarith
      rw [hexp]; ring
  rw [hstep2, Summable.tsum_comm (f := h2Term z q) (summable_norm_h2Term hq1 hz0).of_norm]
  -- Split outer `n` mod 3
  have houter_sum : Summable fun n : ℕ => ∑' m : ℤ, h2Term z q n m :=
    (summable_norm_h2Term hq1 hz0).of_norm.prod
  rw [tsum_nat_split_three houter_sum]
  refine tsum_congr fun k => ?_
  have h0 : (∑' m : ℤ, h2Term z q (3 * k) m) =
      ∑ j ∈ Finset.Icc (-(k : ℤ)) (k : ℤ),
        (-1 : ℂ) ^ j * z ^ j * q ^ ((k * (3 * k + 1) / 2 : ℕ) - j.natAbs ^ 2) := by
    rw [tsum_eq_sum (s := Finset.Icc (-(k : ℤ)) (k : ℤ)) fun m hm => by
      have hnot : ¬ 3 * m.natAbs ≤ 3 * k := by simp only [Finset.mem_Icc] at hm; omega
      simp [h2Term, hnot]]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_le : 3 * j.natAbs ≤ 3 * k := by simp only [Finset.mem_Icc] at hj; omega
    simp only [h2Term, hj_le, ↓reduceIte]
    have hleg : leg3 (((3 * k : ℕ) : ℤ) - 1) = -1 := by
      have : ((3 * k : ℕ) : ℤ) - 1 = 3 * ((k : ℤ) - 1) + 2 := by push_cast; ring
      rw [this, leg3_mul_three_add_two]
    have hsign : (-1 : ℂ) ^ (j + 1) * (-1) = (-1 : ℂ) ^ j := by
      rw [show (-1 : ℂ) ^ (j + 1) = (-1 : ℂ) ^ j * (-1) from zpow_add_one₀ (by norm_num) j]
      ring
    have hexp :
        ((3 * k : ℕ) : ℤ) * (((3 * k : ℕ) : ℤ) + 1) / 6 - j ^ 2 =
          (((k * (3 * k + 1) / 2 : ℕ) - j.natAbs ^ 2 : ℕ) : ℤ) := by
      have hle : j.natAbs ^ 2 ≤ k * (3 * k + 1) / 2 := by
        have hjk : j.natAbs ≤ k := by omega
        have hsq : j.natAbs ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hjk 2
        have h2 : 2 * k ^ 2 ≤ k * (3 * k + 1) := by nlinarith
        omega
      rw [Nat.cast_sub hle, ← Int.natAbs_sq j]
      have h2k : 2 ∣ k * (3 * k + 1) := by
        rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · exact ⟨t * (6 * t + 1), by ring⟩
        · exact ⟨(2 * t + 1) * (3 * t + 2), by ring⟩
      obtain ⟨t, ht⟩ := h2k
      have hdiv1 : k * (3 * k + 1) / 2 = t := by omega
      have hnum : ((3 * k : ℕ) : ℤ) * (((3 * k : ℕ) : ℤ) + 1) = 6 * (t : ℤ) := by
        have htZ : (k : ℤ) * (3 * (k : ℤ) + 1) = 2 * (t : ℤ) := by exact_mod_cast ht
        push_cast; linarith
      rw [hdiv1, hnum, Int.mul_ediv_cancel_left _ (by norm_num), Nat.cast_pow]
    rw [hleg, hexp, zpow_natCast]
    calc (-1 : ℂ) ^ (j + 1) * (-1) * q ^ (k * (3 * k + 1) / 2 - j.natAbs ^ 2) * z ^ j
        = ((-1 : ℂ) ^ (j + 1) * (-1)) * z ^ j * q ^ (k * (3 * k + 1) / 2 - j.natAbs ^ 2) := by
          ring
      _ = _ := by rw [hsign]
  have h1 : (∑' m : ℤ, h2Term z q (3 * k + 1) m) = 0 := by
    have hzero : ∀ m : ℤ, h2Term z q (3 * k + 1) m = 0 := fun m => by
      simp only [h2Term]
      split_ifs
      · have : leg3 (((3 * k + 1 : ℕ) : ℤ) - 1) = 0 := by
          have hrew : ((3 * k + 1 : ℕ) : ℤ) - 1 = 3 * (k : ℤ) := by push_cast; ring
          rw [hrew, leg3_mul_three]
        rw [this, mul_zero, zero_mul, zero_mul]
      · rfl
    simp [hzero]
  have h2 : (∑' m : ℤ, h2Term z q (3 * k + 2) m) =
      ∑ j ∈ Finset.Icc (-(k : ℤ)) (k : ℤ),
        -((-1 : ℂ) ^ j * z ^ j * q ^ ((k * (3 * k + 1) / 2 : ℕ) - j.natAbs ^ 2) *
          q ^ (2 * k + 1)) := by
    rw [tsum_eq_sum (s := Finset.Icc (-(k : ℤ)) (k : ℤ)) fun m hm => by
      have hnot : ¬ 3 * m.natAbs ≤ 3 * k + 2 := by simp only [Finset.mem_Icc] at hm; omega
      simp [h2Term, hnot]]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_le : 3 * j.natAbs ≤ 3 * k + 2 := by simp only [Finset.mem_Icc] at hj; omega
    simp only [h2Term, hj_le, ↓reduceIte]
    have hleg : leg3 (((3 * k + 2 : ℕ) : ℤ) - 1) = 1 := by
      have : ((3 * k + 2 : ℕ) : ℤ) - 1 = 3 * (k : ℤ) + 1 := by push_cast; ring
      rw [this, leg3_mul_three_add_one]
    have hsign : (-1 : ℂ) ^ (j + 1) = -((-1 : ℂ) ^ j) := by
      rw [zpow_add_one₀ (by norm_num)]; ring
    have hexp :
        ((3 * k + 2 : ℕ) : ℤ) * (((3 * k + 2 : ℕ) : ℤ) + 1) / 6 - j ^ 2 =
          ((((k * (3 * k + 1) / 2 : ℕ) - j.natAbs ^ 2) + (2 * k + 1) : ℕ) : ℤ) := by
      have hle : j.natAbs ^ 2 ≤ k * (3 * k + 1) / 2 := by
        have hjk : j.natAbs ≤ k := by omega
        have hsq : j.natAbs ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hjk 2
        have h2' : 2 * k ^ 2 ≤ k * (3 * k + 1) := by nlinarith
        omega
      rw [Nat.cast_add (k * (3 * k + 1) / 2 - j.natAbs ^ 2), Nat.cast_sub hle,
        ← Int.natAbs_sq j]
      have h2k : 2 ∣ k * (3 * k + 1) := by
        rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · exact ⟨t * (6 * t + 1), by ring⟩
        · exact ⟨(2 * t + 1) * (3 * t + 2), by ring⟩
      obtain ⟨t, ht⟩ := h2k
      have hdiv1 : k * (3 * k + 1) / 2 = t := by omega
      have hnum : ((3 * k + 2 : ℕ) : ℤ) * (((3 * k + 2 : ℕ) : ℤ) + 1) =
          6 * ((t : ℤ) + 2 * (k : ℤ) + 1) := by
        have htZ : (k : ℤ) * (3 * (k : ℤ) + 1) = 2 * (t : ℤ) := by exact_mod_cast ht
        push_cast; linarith
      rw [hdiv1, hnum, Int.mul_ediv_cancel_left _ (by norm_num)]
      push_cast; ring
    rw [hleg, mul_one, hexp, zpow_natCast, pow_add, hsign]
    ring
  rw [h0, h1, h2, add_zero, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

private noncomputable def rankid2TermPS (z : ℂ) (n : ℕ) : ℂ⟦X⟧ :=
  ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
    C ((-1 : ℂ) ^ j * z ^ j) *
      X ^ ((n * (3 * n + 1) / 2 : ℕ) - j.natAbs ^ 2) * (1 - X ^ (2 * n + 1))

private lemma rankid2_exp_ge (n : ℕ) {j : ℤ} (hj : j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ)) :
    n ≤ (n * (3 * n + 1) / 2 : ℕ) - j.natAbs ^ 2 := by
  simp only [Finset.mem_Icc] at hj
  have hjn : j.natAbs ≤ n := by omega
  have hsq : j.natAbs ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hjn 2
  cases n with
  | zero => simp
  | succ m =>
    have h5 : 2 * ((m + 1) ^ 2 + (m + 1)) ≤ (m + 1) * (3 * (m + 1) + 1) := by nlinarith
    omega

private lemma coeff_rankid2TermPS_eq_zero {z : ℂ} {n d : ℕ} (hd : d < n) :
    coeff d (rankid2TermPS z n) = 0 := by
  rw [rankid2TermPS, map_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hge := rankid2_exp_ge n hj
  rw [mul_sub, mul_one, map_sub, coeff_C_mul, coeff_X_pow,
    show C ((-1 : ℂ) ^ j * z ^ j) * X ^ ((n * (3 * n + 1) / 2 : ℕ) - j.natAbs ^ 2) *
      X ^ (2 * n + 1) = C ((-1 : ℂ) ^ j * z ^ j) *
      X ^ (((n * (3 * n + 1) / 2 : ℕ) - j.natAbs ^ 2) + (2 * n + 1)) by rw [mul_assoc, ← pow_add],
    coeff_C_mul, coeff_X_pow]
  have h1 : d ≠ (n * (3 * n + 1) / 2 : ℕ) - j.natAbs ^ 2 := by omega
  have h2 : d ≠ ((n * (3 * n + 1) / 2 : ℕ) - j.natAbs ^ 2) + (2 * n + 1) := by omega
  simp [h1, h2]

private lemma rankid2TermPS_eval {z q : ℂ} (hz : ‖z‖ = 1) (hq : ‖q‖ < 1) (n : ℕ) :
    (Summable fun d : ℕ => ‖coeff d (rankid2TermPS z n) * q ^ d‖) ∧
    (∑' d : ℕ, coeff d (rankid2TermPS z n) * q ^ d) =
      ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        (-1 : ℂ) ^ j * z ^ j *
          q ^ ((n * (3 * n + 1) / 2 : ℕ) - j.natAbs ^ 2) * (1 - q ^ (2 * n + 1)) ∧
    (∑' d : ℕ, ‖coeff d (rankid2TermPS z n) * q ^ d‖) ≤
      (2 * n + 1 : ℝ) * (2 * ‖q‖ ^ n) := by
  have hfin : ∀ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
      let a := (n * (3 * n + 1) / 2 : ℕ) - j.natAbs ^ 2
      let b := a + (2 * n + 1)
      let c := (-1 : ℂ) ^ j * z ^ j
      let G := C c * (X : ℂ⟦X⟧) ^ a * (1 - X ^ (2 * n + 1))
      (Summable fun d : ℕ => ‖coeff d G * q ^ d‖) ∧
      (∑' d : ℕ, coeff d G * q ^ d) = c * q ^ a * (1 - q ^ (2 * n + 1)) ∧
      (∑' d : ℕ, ‖coeff d G * q ^ d‖) ≤ 2 * ‖q‖ ^ n := by
    intro j hj
    dsimp only
    set a := (n * (3 * n + 1) / 2 : ℕ) - j.natAbs ^ 2
    set c := (-1 : ℂ) ^ j * z ^ j
    have hsplit : C c * (X : ℂ⟦X⟧) ^ a * (1 - X ^ (2 * n + 1)) =
        C c * X ^ a - C c * X ^ (a + (2 * n + 1)) := by rw [mul_sub, mul_one, mul_assoc, ← pow_add]
    have h1 := coeff_C_mul_X_pow_tsum_eval c q a
    have h2 := coeff_C_mul_X_pow_tsum_eval c q (a + (2 * n + 1))
    have hc : ‖c‖ = 1 := by simp [c, norm_zpow, hz]
    have hge : n ≤ a := rankid2_exp_ge n hj
    have hsn : Summable fun d : ℕ =>
        ‖coeff d (C c * (X : ℂ⟦X⟧) ^ a * (1 - X ^ (2 * n + 1))) * q ^ d‖ := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun d => ?_) (h1.1.add h2.1)
      rw [hsplit, map_sub, sub_mul]
      exact norm_sub_le _ _
    refine ⟨hsn, ?_, ?_⟩
    · have hrew : (fun d : ℕ => coeff d (C c * (X : ℂ⟦X⟧) ^ a * (1 - X ^ (2 * n + 1))) * q ^ d) =
          fun d : ℕ => coeff d (C c * X ^ a) * q ^ d -
            coeff d (C c * X ^ (a + (2 * n + 1))) * q ^ d := by
        ext d; rw [hsplit, map_sub, sub_mul]
      rw [hrew, h1.1.of_norm.tsum_sub h2.1.of_norm, h1.2.1, h2.2.1, pow_add]; ring
    · calc (∑' d : ℕ, ‖coeff d (C c * (X : ℂ⟦X⟧) ^ a * (1 - X ^ (2 * n + 1))) * q ^ d‖)
          ≤ ∑' d : ℕ, (‖coeff d (C c * X ^ a) * q ^ d‖ +
              ‖coeff d (C c * X ^ (a + (2 * n + 1))) * q ^ d‖) :=
            Summable.tsum_le_tsum (fun d => by rw [hsplit, map_sub, sub_mul]; exact norm_sub_le _ _)
              hsn (h1.1.add h2.1)
        _ = ‖c‖ * ‖q‖ ^ a + ‖c‖ * ‖q‖ ^ (a + (2 * n + 1)) := by
            rw [h1.1.tsum_add h2.1, h1.2.2, h2.2.2]
        _ ≤ 1 * ‖q‖ ^ n + 1 * ‖q‖ ^ n := by
            simp only [hc, one_mul]
            exact add_le_add
              (pow_le_pow_of_le_one (norm_nonneg q) hq.le hge)
              (pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega))
        _ = 2 * ‖q‖ ^ n := by ring
  have hsum_maj : Summable fun d : ℕ =>
      ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        ‖coeff d (C ((-1 : ℂ) ^ j * z ^ j) *
          X ^ ((n * (3 * n + 1) / 2 : ℕ) - j.natAbs ^ 2) * (1 - X ^ (2 * n + 1))) * q ^ d‖ :=
    summable_sum fun j hj => (hfin j hj).1
  have hsn : Summable fun d : ℕ => ‖coeff d (rankid2TermPS z n) * q ^ d‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun d => ?_) hsum_maj
    rw [rankid2TermPS, map_sum, Finset.sum_mul]
    exact norm_sum_le _ _
  refine ⟨hsn, ?_, ?_⟩
  · have hrew : (fun d : ℕ => coeff d (rankid2TermPS z n) * q ^ d) =
        fun d : ℕ => ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          coeff d (C ((-1 : ℂ) ^ j * z ^ j) *
            X ^ ((n * (3 * n + 1) / 2 : ℕ) - j.natAbs ^ 2) * (1 - X ^ (2 * n + 1))) * q ^ d := by
      ext d; rw [rankid2TermPS, map_sum, Finset.sum_mul]
    rw [hrew, Summable.tsum_finsetSum fun j hj => (hfin j hj).1.of_norm]
    exact Finset.sum_congr rfl fun j hj => (hfin j hj).2.1
  · calc (∑' d : ℕ, ‖coeff d (rankid2TermPS z n) * q ^ d‖)
        ≤ ∑' d : ℕ, ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
            ‖coeff d (C ((-1 : ℂ) ^ j * z ^ j) *
              X ^ ((n * (3 * n + 1) / 2 : ℕ) - j.natAbs ^ 2) * (1 - X ^ (2 * n + 1))) * q ^ d‖ :=
          Summable.tsum_le_tsum (fun d => by
            rw [rankid2TermPS, map_sum, Finset.sum_mul]; exact norm_sum_le _ _) hsn hsum_maj
      _ = ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
            ∑' d : ℕ, ‖coeff d (C ((-1 : ℂ) ^ j * z ^ j) *
              X ^ ((n * (3 * n + 1) / 2 : ℕ) - j.natAbs ^ 2) * (1 - X ^ (2 * n + 1))) * q ^ d‖ :=
          Summable.tsum_finsetSum fun j hj => (hfin j hj).1
      _ ≤ ∑ _j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), 2 * ‖q‖ ^ n :=
          Finset.sum_le_sum fun j hj => (hfin j hj).2.2
      _ = (2 * n + 1 : ℝ) * (2 * ‖q‖ ^ n) := by
          rw [Finset.sum_const, nsmul_eq_mul, Int.card_Icc]
          have : ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 := by omega
          rw [this]; push_cast; ring

private lemma summable_norm_coeff_expand_two {F : ℂ⟦X⟧} {q : ℂ}
    (hF : Summable fun n : ℕ => ‖coeff n F * (q ^ 2) ^ n‖) :
    (Summable fun d : ℕ => ‖coeff d (PowerSeries.expand 2 (by decide) F) * q ^ d‖) ∧
    (∑' d : ℕ, coeff d (PowerSeries.expand 2 (by decide) F) * q ^ d) =
      ∑' n : ℕ, coeff n F * (q ^ 2) ^ n := by
  have hpt : ∀ d : ℕ, coeff d (PowerSeries.expand 2 (by decide) F) * q ^ d =
      if 2 ∣ d then coeff (d / 2) F * (q ^ 2) ^ (d / 2) else 0 := by
    intro d
    rw [coeff_expand]
    split_ifs with hd
    · obtain ⟨k, rfl⟩ := hd
      rw [Nat.mul_div_cancel_left k (by decide), pow_mul]
    · simp
  have hinj : Function.Injective (fun n : ℕ => 2 * n) := fun a b h => by dsimp only at h; omega
  have hsn : Summable fun d : ℕ => ‖coeff d (PowerSeries.expand 2 (by decide) F) * q ^ d‖ := by
    refine (Function.Injective.summable_iff hinj ?_).mp ?_
    · intro d hd
      have hndvd : ¬ 2 ∣ d := fun ⟨k, hk⟩ => hd ⟨k, hk.symm⟩
      rw [hpt d, ite_eq_right_iff.mpr fun h => absurd h hndvd, norm_zero]
    · refine hF.congr fun n => ?_
      change ‖coeff n F * (q ^ 2) ^ n‖ =
        ‖coeff (2 * n) (PowerSeries.expand 2 (by decide) F) * q ^ (2 * n)‖
      rw [hpt (2 * n), ite_eq_left_iff.mpr fun h => absurd (dvd_mul_right 2 n) h,
        Nat.mul_div_cancel_left n (by decide)]
  refine ⟨hsn, ?_⟩
  refine tsum_eq_tsum_of_ne_zero_bij (fun n => 2 * n.1)
    (fun a b h => Subtype.ext (hinj h)) ?_ ?_
  · intro d hd
    simp only [Function.mem_support, ne_eq] at hd
    have h2 : 2 ∣ d := by
      by_contra h
      exact hd (by rw [hpt d, ite_eq_right_iff.mpr fun h' => absurd h' h])
    obtain ⟨k, rfl⟩ := h2
    refine ⟨⟨k, ?_⟩, rfl⟩
    simp only [Function.mem_support, ne_eq]
    rwa [hpt (2 * k), ite_eq_left_iff.mpr fun h => absurd (dvd_mul_right 2 k) h,
      Nat.mul_div_cancel_left k (by decide)] at hd
  · intro ⟨n, _⟩
    rw [hpt (2 * n), ite_eq_left_iff.mpr fun h => absurd (dvd_mul_right 2 n) h,
      Nat.mul_div_cancel_left n (by decide)]

/-- Formal power series Hecke–Rogers identity Eq. `(eq:rankid2)` (`arXiv:2012.06676`,
Theorem `thm:rankids`). -/
theorem rankid2_ps {z : ℂ} (hz : z ≠ 0) :
    qPochInfPS (C z * X) X * qPochInfPS (C z⁻¹ * X) X * JbPS 1 *
        PowerSeries.expand 2 (by decide) (rankGenSeries z) =
      ∑' n : ℕ, ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        C ((-1 : ℂ) ^ j * z ^ j) *
          X ^ ((n * (3 * n + 1) / 2 : ℕ) - j.natAbs ^ 2) * (1 - X ^ (2 * n + 1)) := by
  have hunit : ∀ w : ℂ, ‖w‖ = 1 → w ≠ 1 → w ≠ -1 →
      qPochInfPS (C w * X) X * qPochInfPS (C w⁻¹ * X) X * JbPS 1 *
          PowerSeries.expand 2 (by decide) (rankGenSeries w) =
        ∑' n : ℕ, rankid2TermPS w n := by
    intro w hw hw1 _
    have hw0 : w ≠ 0 := fun h => by rw [h, norm_zero] at hw; norm_num at hw
    have hrhs_eval : ∀ q : ℂ, ‖q‖ < 1 →
        (Summable fun d : ℕ => ‖coeff d (∑' n : ℕ, rankid2TermPS w n) * q ^ d‖) ∧
        (∑' d : ℕ, coeff d (∑' n : ℕ, rankid2TermPS w n) * q ^ d) =
          ∑' n : ℕ, ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
            (-1 : ℂ) ^ j * w ^ j *
              q ^ ((n * (3 * n + 1) / 2 : ℕ) - j.natAbs ^ 2) * (1 - q ^ (2 * n + 1)) := by
      intro q hq
      have houter : Summable fun n : ℕ => ∑' d : ℕ, ‖coeff d (rankid2TermPS w n) * q ^ d‖ := by
        have hmaj : Summable fun n : ℕ => (2 * n + 1 : ℝ) * (2 * ‖q‖ ^ n) := by
          have hq' : ‖q‖ < 1 := hq
          have hr : ∃ r : ℝ, ‖q‖ < r ∧ r < 1 := ⟨(‖q‖ + 1) / 2, by linarith, by linarith⟩
          obtain ⟨r, hqr, hr1⟩ := hr
          have hr0 : 0 < r := lt_of_le_of_lt (norm_nonneg q) hqr
          have hratio : ‖q‖ / r < 1 := (div_lt_one hr0).mpr hqr
          have htend : Filter.Tendsto (fun n : ℕ => (2 * n + 1 : ℝ) * (‖q‖ / r) ^ n)
              Filter.atTop (nhds 0) := by
            have h1 : Filter.Tendsto (fun n : ℕ => (n : ℝ) * (‖q‖ / r) ^ n) Filter.atTop (nhds 0) :=
              tendsto_self_mul_const_pow_of_lt_one (div_nonneg (norm_nonneg q) hr0.le) hratio
            have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (norm_nonneg q) hr0.le)
              hratio
            simpa [add_mul, mul_assoc] using (h1.const_mul 2).add h2
          obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend 1 zero_lt_one
          rw [← summable_nat_add_iff N]
          refine ((summable_geometric_of_lt_one hr0.le hr1).comp_injective
            (add_left_injective N)).mul_left 2 |>.of_nonneg_of_le
            (fun _ => by positivity) fun k => ?_
          dsimp only [Function.comp_apply]
          have hbd := hN (k + N) (Nat.le_add_left N k)
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hbd
          have hrew : (2 * (k + N : ℕ) + 1 : ℝ) * (2 * ‖q‖ ^ (k + N)) =
              2 * (((2 * (k + N : ℕ) + 1 : ℝ) * (‖q‖ / r) ^ (k + N)) * r ^ (k + N)) := by
            rw [div_pow]; field_simp [pow_ne_zero (k + N) hr0.ne']
          rw [hrew]
          exact mul_le_mul_of_nonneg_left
            (le_trans (mul_le_mul_of_nonneg_right hbd.le (pow_nonneg hr0.le _)) (by rw [one_mul]))
            zero_le_two
        exact Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _)
          (fun n => (rankid2TermPS_eval hw hq n).2.2) hmaj
      have hev := eval_tsum_ps (F := rankid2TermPS w) (fun _ _ hd => coeff_rankid2TermPS_eq_zero hd)
        (fun n => (rankid2TermPS_eval hw hq n).1) houter
      refine ⟨hev.2.1, hev.2.2.trans (tsum_congr fun n => (rankid2TermPS_eval hw hq n).2.1)⟩
    have hlhs_eval : ∀ q : ℂ, ‖q‖ < 1 →
        (Summable fun d : ℕ =>
          ‖coeff d (qPochInfPS (C w * X) X * qPochInfPS (C w⁻¹ * X) X * JbPS 1 *
            PowerSeries.expand 2 (by decide) (rankGenSeries w)) * q ^ d‖) ∧
        (∑' d : ℕ,
          coeff d (qPochInfPS (C w * X) X * qPochInfPS (C w⁻¹ * X) X * JbPS 1 *
            PowerSeries.expand 2 (by decide) (rankGenSeries w)) * q ^ d) =
          TauCeti.qPochhammerInf (w * q) q * TauCeti.qPochhammerInf (w⁻¹ * q) q *
            TauCeti.qPochhammerInf q q * rankGen w (q ^ 2) := by
      intro q hq
      have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
      have h1 : Summable fun d : ℕ => ‖coeff d (qPochInfPS (C w * X) X) * q ^ d‖ := by
        simpa using summable_norm_coeff_qPochInfPS (c := w) (a := 1) (b := 1) one_pos hq
      have h2 : Summable fun d : ℕ => ‖coeff d (qPochInfPS (C w⁻¹ * X) X) * q ^ d‖ := by
        simpa using summable_norm_coeff_qPochInfPS (c := w⁻¹) (a := 1) (b := 1) one_pos hq
      have h3 := summable_norm_coeff_JbPS one_pos hq
      have h4p := summable_norm_coeff_expand_two
        (summable_norm_coeff_rankGenSeries_of_norm_eq_one hw hq2)
      refine ⟨summable_norm_coeff_mul (summable_norm_coeff_mul (summable_norm_coeff_mul h1 h2) h3)
        h4p.1, ?_⟩
      rw [tsum_coeff_mul (summable_norm_coeff_mul (summable_norm_coeff_mul h1 h2) h3) h4p.1,
        tsum_coeff_mul (summable_norm_coeff_mul h1 h2) h3, tsum_coeff_mul h1 h2, h4p.2]
      have he1 : (∑' d : ℕ, coeff d (qPochInfPS (C w * X) X) * q ^ d) =
          TauCeti.qPochhammerInf (w * q) q := by
        simpa using tsum_coeff_qPochInfPS_eq_qPochhammerInf (c := w) (a := 1) (b := 1) one_pos hq
      have he2 : (∑' d : ℕ, coeff d (qPochInfPS (C w⁻¹ * X) X) * q ^ d) =
          TauCeti.qPochhammerInf (w⁻¹ * q) q := by
        simpa using tsum_coeff_qPochInfPS_eq_qPochhammerInf (c := w⁻¹) (a := 1) (b := 1) one_pos hq
      have he3 : (∑' d : ℕ, coeff d (JbPS 1) * q ^ d) = TauCeti.qPochhammerInf q q := by
        simpa [Jb_def] using tsum_coeff_JbPS_eq_Jb one_pos hq
      have he4 : (∑' n : ℕ, coeff n (rankGenSeries w) * (q ^ 2) ^ n) = rankGen w (q ^ 2) :=
        tsum_coeff_rankGenSeries_eq_rankGen hw0
          (by rw [norm_mul, hw, one_mul]; exact hq2)
          (by rw [norm_mul, norm_inv, hw, inv_one, one_mul]; exact hq2) hq2
      rw [he1, he2, he3, he4]
    refine powerSeries_eq_of_tsum_eq_on_ball zero_lt_one (fun q hq => (hlhs_eval q hq).1.of_norm)
      (fun q hq => (hrhs_eval q hq).1.of_norm) fun q hq => ?_
    rw [(hlhs_eval q hq).2, (hrhs_eval q hq).2]
    by_cases hq0 : q = 0
    · subst hq0
      have hlhs0 : rankGen w ((0 : ℂ) ^ 2) = 1 := by
        rw [rankGen_def, zero_pow (by decide), tsum_eq_single (0 : ℕ)]
        · simp
        · intro n hn; rw [zero_pow (pow_ne_zero 2 hn), zero_div]
      rw [hlhs0, mul_zero, mul_zero, TauCeti.qPochhammerInf_zero_left,
        mul_one, mul_one, mul_one]
      symm
      rw [tsum_eq_single (0 : ℕ)]
      · simp
      · intro n hn
        refine Finset.sum_eq_zero fun j hj => ?_
        have hpos : 0 < (n * (3 * n + 1) / 2 : ℕ) - j.natAbs ^ 2 :=
          lt_of_lt_of_le (Nat.pos_of_ne_zero hn) (rankid2_exp_ge n hj)
        rw [zero_pow hpos.ne', mul_zero, zero_mul]
    · refine rankid2_analytic hq0 hq hw0 fun n => ?_
      rcases lt_trichotomy n 0 with hn | rfl | hn
      · intro h
        have hnorm : ‖w * q ^ (2 * n)‖ = 1 := by rw [(sub_eq_zero.mp h).symm, norm_one]
        rw [norm_mul, hw, one_mul, norm_zpow] at hnorm
        have hlt : 1 < ‖q‖ ^ (2 * n) := by
          rw [show 2 * n = -((2 * (-n).toNat : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
          have hpos : 0 < ‖q‖ ^ (2 * (-n).toNat) := pow_pos (norm_pos_iff.mpr hq0) _
          have hlt1 : ‖q‖ ^ (2 * (-n).toNat) < 1 :=
            pow_lt_one₀ (norm_nonneg q) hq (by omega)
          exact one_lt_inv₀ hpos |>.mpr hlt1
        linarith
      · simpa using sub_ne_zero.mpr hw1.symm
      · intro h
        have hnorm : ‖w * q ^ (2 * n)‖ = 1 := by rw [(sub_eq_zero.mp h).symm, norm_one]
        rw [norm_mul, hw, one_mul, norm_zpow] at hnorm
        have hlt : ‖q‖ ^ (2 * n) < 1 := by
          rw [show 2 * n = ((2 * n.toNat : ℕ) : ℤ) by omega, zpow_natCast]
          exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
        linarith
  -- Extend from unit circle to all `z ≠ 0` coefficient-by-coefficient
  ext d
  refine laurent_eq_of_unitCircle ?_ ?_
    (fun w hw hw1 hwm1 => congrArg (coeff d) (hunit w hw hw1 hwm1)) z hz
  · have h1 := isLaurentPoly_coeff_qPochInfPS (f := fun z => z)
      (by simpa using isLaurentPoly_zpow 1) (a := 1) (b := 1) one_pos
    have h2 := isLaurentPoly_coeff_qPochInfPS (f := fun z => z⁻¹)
      (by simpa using isLaurentPoly_zpow (-1)) (a := 1) (b := 1) one_pos
    have h3 : ∀ k, IsLaurentPoly fun _ : ℂ => coeff k (JbPS 1) := fun k => isLaurentPoly_const _
    have h4 : ∀ k, IsLaurentPoly fun z : ℂ =>
        coeff k (PowerSeries.expand 2 (by decide) (rankGenSeries z)) := fun k => by
      simp_rw [coeff_expand]
      split_ifs with h2d
      · simp_rw [coeff_rankGenSeries]
        exact isLaurentPoly_finset_sum _ fun m _ =>
          isLaurentPoly_mul (isLaurentPoly_const _) (isLaurentPoly_zpow m)
      · exact isLaurentPoly_const 0
    exact isLaurentPoly_coeff_mul
      (isLaurentPoly_coeff_mul (isLaurentPoly_coeff_mul (fun k => by simpa using h1 k)
        (fun k => by simpa using h2 k)) h3) h4 d
  · have hrew : ∀ w : ℂ, coeff d (∑' n : ℕ, rankid2TermPS w n) =
        ∑ n ∈ Finset.range (d + 1), coeff d (rankid2TermPS w n) := fun w => by
      have hhas : HasSum (rankid2TermPS w)
          (PowerSeries.mk fun k => ∑ n ∈ Finset.range (k + 1), coeff k (rankid2TermPS w n)) := by
        rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
        intro k; rw [coeff_mk]
        exact hasSum_sum_of_ne_finset_zero fun n hn =>
          coeff_rankid2TermPS_eq_zero (by simp only [Finset.mem_range] at hn; omega)
      rw [hhas.tsum_eq, coeff_mk]
    change IsLaurentPoly fun w : ℂ => coeff d (∑' n : ℕ, rankid2TermPS w n)
    simp_rw [hrew]
    refine isLaurentPoly_finset_sum _ fun n _ => ?_
    simp_rw [rankid2TermPS, map_sum]
    refine isLaurentPoly_finset_sum _ fun j _ => ?_
    have hpt : ∀ w : ℂ,
        coeff d (C ((-1 : ℂ) ^ j * w ^ j) *
          X ^ ((n * (3 * n + 1) / 2 : ℕ) - j.natAbs ^ 2) * (1 - X ^ (2 * n + 1))) =
        ((-1 : ℂ) ^ j * w ^ j) *
          coeff d ((X : ℂ⟦X⟧) ^ ((n * (3 * n + 1) / 2 : ℕ) - j.natAbs ^ 2) *
            (1 - X ^ (2 * n + 1))) := fun w => by
      rw [mul_assoc, coeff_C_mul]
    simp_rw [hpt]
    exact isLaurentPoly_mul (isLaurentPoly_mul (isLaurentPoly_const _) (isLaurentPoly_zpow j))
      (isLaurentPoly_const _)

/-- Theta-product relation $\theta_4(X) J_2 = J_1^2$ in `ℂ⟦X⟧`. -/
theorem theta4PS_mul_JbPS_two : theta4PS * JbPS 2 = JbPS 1 ^ 2 := by
  rw [theta4PS_def, PowerSeries.rescale_neg_one_ramanujanPhi_eq_tprod,
    JbPS_eq_expand (by decide : (2 : ℕ) ≠ 0), JbPS_eq_expand (by decide : (1 : ℕ) ≠ 0),
    PowerSeries.expand_one]
  calc (∏' n : ℕ, (1 - (X : ℂ⟦X⟧) ^ (2 * n + 1))) ^ 2 *
          PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℂ) *
          PowerSeries.expand 2 (by decide) (PowerSeries.pentagonalSeries ℂ)
      = ((∏' n : ℕ, (1 - (X : ℂ⟦X⟧) ^ (2 * n + 1))) *
          PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries ℂ)) ^ 2 := by ring
    _ = PowerSeries.pentagonalSeries ℂ ^ 2 := by
        rw [PowerSeries.tprod_one_sub_odd_mul_expand_two]

/-- Hecke–Rogers identity Eq. `(eq:T4EHRid)` (`arXiv:2012.06676`):
$$\theta_4(X) J_1 = \sum_{n=0}^\infty \sum_{j=-n}^n (-1)^j X^{n(3n+1)/2 - j^2} (1 - X^{2n+1}).$$ -/
theorem eq_T4EHRid :
    theta4PS * JbPS 1 =
      ∑' n : ℕ, ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        C ((-1 : ℂ) ^ j) *
          X ^ ((n * (3 * n + 1) / 2 : ℕ) - j.natAbs ^ 2) * (1 - X ^ (2 * n + 1)) := by
  have h1 := rankid2_ps one_ne_zero
  simp only [inv_one, map_one, one_mul, one_zpow, mul_one] at h1
  rw [← h1]
  have hJ1 : qPochInfPS (X : ℂ⟦X⟧) X = JbPS 1 := by
    rw [JbPS_eq_qPochInfPS (by decide : (1 : ℕ) ≠ 0), pow_one]
  rw [hJ1]
  have hu : IsUnit (JbPS 2) := by
    rw [JbPS_eq_expand (by decide : (2 : ℕ) ≠ 0)]
    exact PowerSeries.isUnit_expand_pentagonalSeries ℂ (by decide)
  apply hu.mul_right_cancel
  calc theta4PS * JbPS 1 * JbPS 2
      = (theta4PS * JbPS 2) * JbPS 1 := by ring
    _ = JbPS 1 ^ 2 * JbPS 1 := by rw [theta4PS_mul_JbPS_two]
    _ = JbPS 1 * JbPS 1 * JbPS 1 * 1 := by ring
    _ = JbPS 1 * JbPS 1 * JbPS 1 *
          PowerSeries.expand 2 (by decide) (rankGenSeries 1 * PowerSeries.pentagonalSeries ℂ) := by
        rw [rankGenSeries_one_mul_pentagonal, map_one]
    _ = JbPS 1 * JbPS 1 * JbPS 1 *
          PowerSeries.expand 2 (by decide) (rankGenSeries 1) * JbPS 2 := by
        rw [map_mul, ← JbPS_eq_expand (by decide : (2 : ℕ) ≠ 0)]; ring

end

end Papers.arxiv_2012_06676
