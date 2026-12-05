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
public import PaperLib.NumberTheory.QSeries.ThetaDissection
import Papers.arxiv_2012_06676.JbaPowerSeries
import Papers.arxiv_2012_06676.RankGenFuncBasic
import Papers.arxiv_2012_06676.ThetaDissections7
import Papers.arxiv_2012_06676.RankId1
import Papers.arxiv_2012_06676.RankId3
import Papers.arxiv_2012_06676.RankId4
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Equations for the Dyson Rank Modulo 7 (Section 5)

This module formalizes Section 5 of Frank Garvan's paper *"A new approach to the Dyson rank
conjectures"* (`arXiv:2012.06676`), establishing the three $7$-dissection identities of Lemma
`lem:zR7dis1` (including the sharp repair with the missing factor $X$ in the third identity and a
counterexample refuting the literal omission), the three linear equations `(eq:EQN71)`–`(eq:EQN73)`
for the $7$-dissection components $R_1(X), R_3(X), R_4(X)$ of $R(\zeta_7; X)$, and their explicit
Jacobi product forms. All proofs use only standard Lean axioms.

## Main results

* `R7q`: $k$-th component $U_{7,k}(R(\zeta_7; X))$ of the $7$-dissection of $R(\zeta_7; X)$.
* `lemma_zR7dis1_part1`, `lemma_zR7dis1_part2`, `lemma_zR7dis1_part3_repaired`,
  `lemma_zR7dis1_part3_literal_counterexample`: Lemma `lem:zR7dis1`, with the repaired third
  identity and a refutation of the literal typo omitting $X$.
* `eq_EQN71`, `eq_EQN72`, `eq_EQN73`: the three linear equations for $R_1(X), R_3(X), R_4(X)$.
* `eq_R1_mod7_prodform`, `eq_R3_mod7_prodform`, `eq_R4_mod7_prodform`: explicit product forms
  $R_1(X) = J_7^2 / J_{7,1}$, $R_3(X) = (\zeta_7^5 + \zeta_7^2 + 1) J_7^2 / J_{7,2}$, and
  $R_4(X) = -(\zeta_7^5 + \zeta_7^2) J_7^2 / J_{7,3}$.
-/

namespace Papers.arxiv_2012_06676

open scoped BigOperators PowerSeries.WithPiTopology
open PowerSeries

public section

/-! ### Section 1: 7-Dissection Definition and Algebraic Helpers -/

/-- The $k$-th component of the $7$-dissection of $R(\zeta_7; X)$:
$R(\zeta_7; X) = \sum_{k=0}^6 X^k R_k(X^7)$. -/
noncomputable def R7q (k : ℕ) : ℂ⟦X⟧ :=
  PowerSeries.dissect 7 k (rankGenSeries zeta7)

theorem R7q_def (k : ℕ) : R7q k = PowerSeries.dissect 7 k (rankGenSeries zeta7) := by rfl

private lemma zeta7_zpow_mod {m : ℤ} {r : ℕ} (h : m % 7 = (r : ℤ)) :
    zeta7 ^ m = zeta7 ^ r := by
  have hm : m = 7 * (m / 7) + (r : ℤ) := by omega
  rw [hm, zpow_add₀ zeta7_ne_zero, zpow_mul, zpow_ofNat, zeta7_pow_seven, one_zpow, one_mul,
    zpow_natCast]

private lemma dissect_sub {m r : ℕ} (F G : ℂ⟦X⟧) :
    PowerSeries.dissect m r (F - G) = PowerSeries.dissect m r F - PowerSeries.dissect m r G := by
  ext n; simp [coeff_dissect]

private lemma dissect_expand_mul {m r : ℕ} (hm : m ≠ 0) (hr : r < m) (A F : ℂ⟦X⟧) :
    PowerSeries.dissect m r (PowerSeries.expand m hm A * F) = A * PowerSeries.dissect m r F := by
  ext n
  rw [coeff_dissect, coeff_mul, coeff_mul]
  let S := (Finset.antidiagonal (m * n + r)).filter fun p => m ∣ p.1
  have hfilt : ∑ p ∈ Finset.antidiagonal (m * n + r),
        coeff p.1 (PowerSeries.expand m hm A) * coeff p.2 F =
      ∑ p ∈ S, coeff p.1 (PowerSeries.expand m hm A) * coeff p.2 F := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun p hp hpS => ?_).symm
    have hndvd : ¬ m ∣ p.1 := fun hd => hpS (Finset.mem_filter.mpr ⟨hp, hd⟩)
    rw [coeff_expand, ite_eq_right_iff.mpr (fun h => absurd h hndvd), zero_mul]
  rw [hfilt]
  symm
  refine Finset.sum_bij (fun q _ => (m * q.1, m * q.2 + r)) ?_ ?_ ?_ ?_
  · intro q hq
    rw [Finset.mem_antidiagonal] at hq
    refine Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr ?_, dvd_mul_right m q.1⟩
    calc m * q.1 + (m * q.2 + r) = m * (q.1 + q.2) + r := by ring
      _ = m * n + r := by rw [hq]
  · intro q₁ _ q₂ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (mul_left_cancel₀ hm h.1) (mul_left_cancel₀ hm (by omega))
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpA, a, ha⟩
    rw [Finset.mem_antidiagonal] at hpA
    have ha_le : a ≤ n := by
      have : m * a ≤ m * n + r := by omega
      have hpos : 0 < m := Nat.pos_of_ne_zero hm
      nlinarith
    refine ⟨(a, n - a), Finset.mem_antidiagonal.mpr (by omega), Prod.ext ha.symm ?_⟩
    dsimp only
    have : m * a + (m * (n - a) + r) = m * n + r := by
      rw [← add_assoc, ← Nat.mul_add, Nat.add_sub_of_le ha_le]
    omega
  · intro q _
    rw [coeff_expand_mul, coeff_dissect]

private lemma dissect_X_pow_mul_le {m r s : ℕ} (hsr : s ≤ r) (G : ℂ⟦X⟧) :
    PowerSeries.dissect m r (X ^ s * G) = PowerSeries.dissect m (r - s) G := by
  ext n
  rw [coeff_dissect, coeff_dissect, coeff_X_pow_mul']
  have hle : s ≤ m * n + r := by omega
  simp only [hle, ↓reduceIte, show m * n + r - s = m * n + (r - s) by omega]

private lemma dissect_X_pow_mul_gt {m r s : ℕ} (hrs : r < s) (hsm : s < m) (G : ℂ⟦X⟧) :
    PowerSeries.dissect m r (X ^ s * G) = X * PowerSeries.dissect m (m + r - s) G := by
  ext n
  cases n with
  | zero =>
    rw [coeff_dissect, coeff_X_pow_mul', coeff_zero_X_mul,
      ite_eq_right_iff.mpr fun h => absurd h (by omega)]
  | succ k =>
    rw [coeff_dissect, coeff_X_pow_mul', coeff_succ_X_mul, coeff_dissect]
    have hle : s ≤ m * (k + 1) + r := by nlinarith
    have heq : m * (k + 1) + r - s = m * k + (m + r - s) := by
      rw [Nat.mul_add, mul_one]; omega
    simp only [hle, ↓reduceIte, heq]

private lemma expand_qPochInfPS_C {c : ℂ} {k : ℕ} (hk : k ≠ 0) :
    PowerSeries.expand k hk (qPochInfPS (C c * X) X) = qPochInfPS (C c * X ^ k) (X ^ k) := by
  have hX : constantCoeff (X : ℂ⟦X⟧) = 0 := by simp
  rw [qPochInfPS_def, qPochInfPS_def,
    PowerSeries.expand_tprod (PowerSeries.multipliable_one_sub_mul_pow _ hX) k hk]
  refine congrArg tprod (funext fun n => ?_)
  simp only [map_sub, map_one, map_mul, map_pow, expand_C, expand_X]

/-! ### Section 2: First Identity of Lemma `lem:zR7dis1` -/

private noncomputable def rankid1Term7 (z : ℂ) (n : ℕ) : ℂ⟦X⟧ :=
  (∑ j ∈ Finset.range (n / 2 + 1),
      C ((-1 : ℂ) ^ (n + j) *
        (z ^ ((n : ℤ) - 3 * (j : ℤ)) + z ^ (3 * (j : ℤ) - (n : ℤ)))) *
        X ^ ((n ^ 2 + n - 3 * j ^ 2 - j) / 2)) +
  (∑ j ∈ Finset.Icc 1 (n / 2),
      C ((-1 : ℂ) ^ (n + j) *
        (z ^ ((n : ℤ) - 3 * (j : ℤ) + 1) + z ^ (3 * (j : ℤ) - (n : ℤ) - 1))) *
        X ^ ((n ^ 2 + n - 3 * j ^ 2 + j) / 2))

private lemma rankid1_exp1_gt {n j m : ℕ} (hj : 2 * j ≤ n) (hn : 4 * m + 4 ≤ n) :
    m < (n ^ 2 + n - 3 * j ^ 2 - j) / 2 := by
  rw [Nat.sub_sub]
  have hle : 3 * j ^ 2 + j ≤ n ^ 2 + n := by nlinarith
  have h4 : n ^ 2 + 2 * n ≤ 4 * (n ^ 2 + n - (3 * j ^ 2 + j)) := by zify [hle]; nlinarith
  have : 8 * m + 8 ≤ n ^ 2 + 2 * n := by nlinarith
  omega

private lemma coeff_tsum_rankid1Term7 (z : ℂ) (k : ℕ) :
    coeff k (∑' n : ℕ, rankid1Term7 z n) =
      ∑ n ∈ Finset.range (4 * k + 4), coeff k (rankid1Term7 z n) := by
  have hzero : ∀ {m n : ℕ}, 4 * m + 4 ≤ n → coeff m (rankid1Term7 z n) = 0 := by
    intro m n hn
    rw [rankid1Term7, map_add, map_sum, map_sum, Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
    · intro j hj
      have hgt := rankid1_exp1_gt (j := j) (by rw [Finset.mem_Icc] at hj; omega) hn
      rw [coeff_C_mul, coeff_X_pow, ite_eq_right_iff.mpr (by omega), mul_zero]
    · intro j hj
      have hgt := rankid1_exp1_gt (j := j) (by rw [Finset.mem_range] at hj; omega) hn
      rw [coeff_C_mul, coeff_X_pow, ite_eq_right_iff.mpr (by omega), mul_zero]
  have hhas : HasSum (rankid1Term7 z) (PowerSeries.mk fun m =>
      ∑ n ∈ Finset.range (4 * m + 4), coeff m (rankid1Term7 z n)) := by
    rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
    intro m
    rw [coeff_mk]
    exact hasSum_sum_of_ne_finset_zero fun n hn =>
      hzero (by simp only [Finset.mem_range] at hn; omega)
  rw [hhas.tsum_eq, coeff_mk]

private lemma two_dvd_rankid1_e1 {n j : ℕ} (h : 3 * j ^ 2 + j ≤ n ^ 2 + n) :
    2 ∣ (n ^ 2 + n - 3 * j ^ 2 - j) := by
  rw [Nat.sub_sub]
  have hn : 2 ∣ n ^ 2 + n := by
    rw [show n ^ 2 + n = n * (n + 1) by ring]; exact (Nat.even_mul_succ_self n).two_dvd
  have hj : 2 ∣ 3 * j ^ 2 + j := by
    rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨6 * k ^ 2 + k, by ring⟩
    · exact ⟨6 * k ^ 2 + 7 * k + 2, by ring⟩
  exact Nat.dvd_sub hn hj

private lemma two_dvd_rankid1_e2 {n j : ℕ} (h : 3 * j ^ 2 ≤ n ^ 2 + n) :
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

private lemma mod7_rankid1_exp1 {n j : ℕ} (hj : 2 * j ≤ n)
    (hm : (n ^ 2 + n - 3 * j ^ 2 - j) / 2 % 7 = 4) :
    ((n : ℤ) - 3 * (j : ℤ)) % 7 = 0 := by
  have hle : 3 * j ^ 2 + j ≤ n ^ 2 + n := by nlinarith
  have hdvd := two_dvd_rankid1_e1 hle
  have h2 : 2 * ((n ^ 2 + n - 3 * j ^ 2 - j) / 2) = n ^ 2 + n - 3 * j ^ 2 - j :=
    Nat.mul_div_cancel' hdvd
  have hcast : (((n : ℤ) : ZMod 7) ^ 2 + ((n : ℤ) : ZMod 7) -
      3 * ((j : ℤ) : ZMod 7) ^ 2 - ((j : ℤ) : ZMod 7)) = 1 := by
    have hz : ((n ^ 2 + n - 3 * j ^ 2 - j : ℕ) : ℤ) =
        (n : ℤ) ^ 2 + (n : ℤ) - 3 * (j : ℤ) ^ 2 - (j : ℤ) := by
      rw [Nat.sub_sub, Nat.cast_sub hle]; push_cast; ring
    have hmod : (((n ^ 2 + n - 3 * j ^ 2 - j : ℕ) : ℤ) : ZMod 7) = 1 := by
      have heq : (n ^ 2 + n - 3 * j ^ 2 - j : ℕ) % 7 = 1 := by omega
      have : ((n ^ 2 + n - 3 * j ^ 2 - j : ℕ) : ZMod 7) = (1 : ZMod 7) := by
        rw [← ZMod.natCast_mod, heq]; rfl
      exact_mod_cast this
    rw [hz] at hmod
    simpa [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow] using hmod
  have hdec : ∀ a b : ZMod 7, a ^ 2 + a - 3 * b ^ 2 - b = 1 → a - 3 * b = 0 := by decide
  have h0 : (((n : ℤ) - 3 * (j : ℤ) : ℤ) : ZMod 7) = 0 := by
    simpa [Int.cast_sub, Int.cast_mul] using hdec _ _ hcast
  have h7 : (7 : ℤ) ∣ (n : ℤ) - 3 * (j : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp h0
  exact Int.emod_eq_zero_of_dvd h7

private lemma mod7_rankid1_exp2 {n j : ℕ} (hj : 2 * j ≤ n)
    (hm : (n ^ 2 + n - 3 * j ^ 2 + j) / 2 % 7 = 4) :
    ((n : ℤ) - 3 * (j : ℤ) + 1) % 7 = 0 := by
  have hle : 3 * j ^ 2 ≤ n ^ 2 + n := by nlinarith
  have hdvd := two_dvd_rankid1_e2 hle
  have h2 : 2 * ((n ^ 2 + n - 3 * j ^ 2 + j) / 2) = n ^ 2 + n - 3 * j ^ 2 + j :=
    Nat.mul_div_cancel' hdvd
  have hcast : (((n : ℤ) : ZMod 7) ^ 2 + ((n : ℤ) : ZMod 7) -
      3 * ((j : ℤ) : ZMod 7) ^ 2 + ((j : ℤ) : ZMod 7)) = 1 := by
    have hz : ((n ^ 2 + n - 3 * j ^ 2 + j : ℕ) : ℤ) =
        (n : ℤ) ^ 2 + (n : ℤ) - 3 * (j : ℤ) ^ 2 + (j : ℤ) := by
      rw [Nat.cast_add, Nat.cast_sub hle]; push_cast; ring
    have hmod : (((n ^ 2 + n - 3 * j ^ 2 + j : ℕ) : ℤ) : ZMod 7) = 1 := by
      have heq : (n ^ 2 + n - 3 * j ^ 2 + j : ℕ) % 7 = 1 := by omega
      have : ((n ^ 2 + n - 3 * j ^ 2 + j : ℕ) : ZMod 7) = (1 : ZMod 7) := by
        rw [← ZMod.natCast_mod, heq]; rfl
      exact_mod_cast this
    rw [hz] at hmod
    simpa [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow] using hmod
  have hdec : ∀ a b : ZMod 7, a ^ 2 + a - 3 * b ^ 2 + b = 1 → a - 3 * b + 1 = 0 := by decide
  have h0 : (((n : ℤ) - 3 * (j : ℤ) + 1 : ℤ) : ZMod 7) = 0 := by
    simpa [Int.cast_add, Int.cast_sub, Int.cast_mul] using hdec _ _ hcast
  have h7 : (7 : ℤ) ∣ (n : ℤ) - 3 * (j : ℤ) + 1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp h0
  exact Int.emod_eq_zero_of_dvd h7

/-- First identity of Lemma `lem:zR7dis1`:
$$U_{7,4}\big((\zeta_7 X)_\infty (\zeta_7^{-1} X)_\infty (X; X)_\infty R(\zeta_7; X)\big)
  = J_7^2.$$ -/
theorem lemma_zR7dis1_part1 :
    PowerSeries.dissect 7 4
      (qPochInfPS (C zeta7 * X) X * qPochInfPS (C zeta7⁻¹ * X) X * JbPS 1 *
        rankGenSeries zeta7) = JbPS 7 ^ 2 := by
  have hz := rankid1_ps zeta7_ne_zero
  have h1 := rankid1_ps (z := 1) one_ne_zero
  have h1_lhs :
      qPochInfPS (C (1 : ℂ) * X) X * qPochInfPS (C (1 : ℂ)⁻¹ * X) X * JbPS 1 * rankGenSeries 1 =
        JbPS 1 ^ 2 := by
    have hq1 : qPochInfPS (C (1 : ℂ) * X) X = JbPS 1 := by
      simpa [pow_one] using (JbPS_eq_qPochInfPS one_ne_zero).symm
    have hJ1 : JbPS 1 = PowerSeries.pentagonalSeries ℂ := by
      rw [JbPS_eq_expand_pentagonal one_ne_zero, PowerSeries.expand_one, AlgHom.id_apply]
    have hcancel : JbPS 1 * rankGenSeries 1 = 1 := by
      rw [hJ1, mul_comm, rankGenSeries_one_mul_pentagonal]
    rw [inv_one, hq1]
    calc JbPS 1 * JbPS 1 * JbPS 1 * rankGenSeries 1
        = JbPS 1 ^ 2 * (JbPS 1 * rankGenSeries 1) := by ring
      _ = JbPS 1 ^ 2 := by rw [hcancel, mul_one]
  rw [h1_lhs] at h1
  have hdis :
      PowerSeries.dissect 7 4
        (qPochInfPS (C zeta7 * X) X * qPochInfPS (C zeta7⁻¹ * X) X * JbPS 1 *
          rankGenSeries zeta7) =
        PowerSeries.dissect 7 4 (JbPS 1 ^ 2) := by
    rw [hz, h1]
    ext k
    rw [coeff_dissect, coeff_dissect]
    change coeff (7 * k + 4) (C (2 : ℂ)⁻¹ * ∑' n : ℕ, rankid1Term7 zeta7 n) =
      coeff (7 * k + 4) (C (2 : ℂ)⁻¹ * ∑' n : ℕ, rankid1Term7 1 n)
    rw [coeff_C_mul, coeff_C_mul, coeff_tsum_rankid1Term7, coeff_tsum_rankid1Term7]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [rankid1Term7, rankid1Term7, map_add, map_add, map_sum, map_sum, map_sum, map_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [coeff_C_mul, coeff_C_mul, coeff_X_pow]
      split_ifs with heq
      · have hmod := mod7_rankid1_exp1 (n := n) (j := j) (by rw [Finset.mem_range] at hj; omega)
          (by rw [← heq]; omega)
        have hmod' : (3 * (j : ℤ) - (n : ℤ)) % 7 = 0 := by omega
        rw [zeta7_zpow_mod hmod, zeta7_zpow_mod hmod', pow_zero, one_zpow, one_zpow]
      · simp
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [coeff_C_mul, coeff_C_mul, coeff_X_pow]
      split_ifs with heq
      · have hmod := mod7_rankid1_exp2 (n := n) (j := j) (by rw [Finset.mem_Icc] at hj; omega)
          (by rw [← heq]; omega)
        have hmod' : (3 * (j : ℤ) - (n : ℤ) - 1) % 7 = 0 := by omega
        rw [zeta7_zpow_mod hmod, zeta7_zpow_mod hmod', pow_zero, one_zpow, one_zpow]
      · simp
  rw [hdis, dissect_seven_four_JbPS_sq]

/-! ### Section 3: Second Identity of Lemma `lem:zR7dis1` -/

private lemma coeff_tsum_heckeV (c : ℕ → ℤ → ℂ) (m : ℕ) :
    coeff m (∑' n : ℕ, ∑ j ∈ Finset.Icc (-((n / 2 : ℕ) : ℤ)) ((n / 2 : ℕ) : ℤ),
        C (c n j) * X ^ heckeV n j) =
      ∑ n ∈ Finset.range (4 * m + 1),
        ∑ j ∈ Finset.Icc (-((n / 2 : ℕ) : ℤ)) ((n / 2 : ℕ) : ℤ),
          if heckeV n j = m then c n j else 0 := by
  let T : ℕ → ℂ⟦X⟧ := fun n =>
    ∑ j ∈ Finset.Icc (-((n / 2 : ℕ) : ℤ)) ((n / 2 : ℕ) : ℤ), C (c n j) * X ^ heckeV n j
  have hT_coeff : ∀ n k : ℕ, coeff k (T n) =
      ∑ j ∈ Finset.Icc (-((n / 2 : ℕ) : ℤ)) ((n / 2 : ℕ) : ℤ),
        if heckeV n j = k then c n j else 0 := fun n k => by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_C_mul, coeff_X_pow]
    by_cases h : heckeV n j = k
    · subst h; simp
    · simp [h, Ne.symm h]
  have hhas : HasSum T (PowerSeries.mk fun k => ∑ n ∈ Finset.range (4 * k + 1), coeff k (T n)) := by
    rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
    intro k
    rw [coeff_mk]
    refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
    rw [Finset.mem_range] at hn
    rw [hT_coeff]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hlb := heckeV_lower_bound hj
    have hne : heckeV n j ≠ k := by nlinarith
    simp [hne]
  change coeff m (∑' n : ℕ, T n) = _
  rw [hhas.tsum_eq, coeff_mk]
  exact Finset.sum_congr rfl fun n _ => hT_coeff n m

private lemma mod7_heckeV {n : ℕ} {j : ℤ}
    (hj : j ∈ Finset.Icc (-((n / 2 : ℕ) : ℤ)) ((n / 2 : ℕ) : ℤ))
    (hm : heckeV n j % 7 = 4) :
    ((n : ℤ) + 1) % 7 = 4 ∧ (-(n : ℤ)) % 7 = 4 := by
  have htwo := two_mul_heckeVInt (n : ℤ) j
  rw [← heckeV_cast hj] at htwo
  have hcast : (((n : ℤ) : ZMod 7) ^ 2 - 3 * (j : ZMod 7) ^ 2 +
      ((n : ℤ) : ZMod 7) - (j : ZMod 7)) = 1 := by
    have hv : ((heckeV n j : ℕ) : ZMod 7) = 4 := by
      rw [← ZMod.natCast_mod, hm]; rfl
    have h2v : ((2 * (heckeV n j : ℤ) : ℤ) : ZMod 7) = 1 := by
      have : (2 : ZMod 7) * ((heckeV n j : ℕ) : ZMod 7) = 1 := by rw [hv]; decide
      simpa using this
    rw [htwo] at h2v
    simpa [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow] using h2v
  have hdec : ∀ a b : ZMod 7, a ^ 2 - 3 * b ^ 2 + a - b = 1 → a = 3 := by decide
  have ha : ((n : ℤ) : ZMod 7) = 3 := hdec _ _ hcast
  have h0 : (((n : ℤ) - 3 : ℤ) : ZMod 7) = 0 := by rw [Int.cast_sub, ha]; norm_num
  have h7 : (7 : ℤ) ∣ (n : ℤ) - 3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp h0
  obtain ⟨q, hq⟩ := h7
  omega

/-- Second identity of Lemma `lem:zR7dis1`:
$$U_{7,4}\big((1 + \zeta_7)(\zeta_7^2 X)_\infty (\zeta_7^{-2} X)_\infty (X; X)_\infty
  R(\zeta_7; X)\big) = 2 \zeta_7^4 J_7^2.$$ -/
theorem lemma_zR7dis1_part2 :
    PowerSeries.dissect 7 4
      (C (1 + zeta7) * qPochInfPS (C (zeta7 ^ 2) * X) X *
        qPochInfPS (C (zeta7⁻¹ ^ 2) * X) X * JbPS 1 * rankGenSeries zeta7) =
      C (2 * zeta7 ^ 4) * JbPS 7 ^ 2 := by
  have hdis :
      PowerSeries.dissect 7 4
        (C (1 + zeta7) * qPochInfPS (C (zeta7 ^ 2) * X) X *
          qPochInfPS (C (zeta7⁻¹ ^ 2) * X) X * JbPS 1 * rankGenSeries zeta7) =
        C (2 * zeta7 ^ 4) * PowerSeries.dissect 7 4 (JbPS 1 ^ 2) := by
    rw [rankid3_ps zeta7_ne_zero, eq_HRE12]
    ext k
    rw [coeff_dissect, coeff_C_mul, coeff_dissect, coeff_tsum_heckeV, coeff_tsum_heckeV,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    split_ifs with heq
    · obtain ⟨h1, h2⟩ := mod7_heckeV hj (by rw [heq]; omega)
      rw [zeta7_zpow_mod h1, zeta7_zpow_mod h2]
      ring
    · rw [mul_zero]
  rw [hdis, dissect_seven_four_JbPS_sq]

/-! ### Section 4: Third Identity of Lemma `lem:zR7dis1` (Repaired & Literal Counterexample) -/

private noncomputable def r4PosTerm (f : ℕ → ℂ) (n : ℕ) : ℂ⟦X⟧ :=
  ∑ j ∈ Finset.range (2 * n + 1),
    C ((-1 : ℂ) ^ n * f j) * X ^ (3 * n ^ 2 + 2 * n - j * (j + 1) / 2)

private noncomputable def r4NegTerm (f : ℕ → ℂ) (n : ℕ) : ℂ⟦X⟧ :=
  if n = 0 then 0 else
    ∑ j ∈ Finset.range (2 * n - 1),
      C ((-1 : ℂ) ^ n * f j) * X ^ (3 * n ^ 2 - 2 * n - j * (j + 1) / 2)

private lemma r4_pos_exp_ge {n j : ℕ} (hj : j < 2 * n + 1) :
    n ≤ 3 * n ^ 2 + 2 * n - j * (j + 1) / 2 := by
  have hmul : j * (j + 1) ≤ 2 * (2 * n ^ 2 + n) := by
    calc j * (j + 1) ≤ (2 * n) * (2 * n + 1) := Nat.mul_le_mul (by omega) (by omega)
      _ = 2 * (2 * n ^ 2 + n) := by ring
  have hdiv : j * (j + 1) / 2 ≤ 2 * n ^ 2 + n := by omega
  have hsum : n + j * (j + 1) / 2 ≤ 3 * n ^ 2 + 2 * n := by nlinarith
  omega

private lemma r4_neg_exp_ge {n j : ℕ} (hn : n ≠ 0) (hj : j < 2 * n - 1) :
    n ≤ 3 * n ^ 2 - 2 * n - j * (j + 1) / 2 := by
  cases n with
  | zero => contradiction
  | succ m =>
    have hmul : j * (j + 1) ≤ 2 * (2 * m ^ 2 + m) := by
      calc j * (j + 1) ≤ (2 * m) * (2 * m + 1) := Nat.mul_le_mul (by omega) (by omega)
        _ = 2 * (2 * m ^ 2 + m) := by ring
    have hdiv : j * (j + 1) / 2 ≤ 2 * m ^ 2 + m := by omega
    have hsq : 3 * (m + 1) ^ 2 = 3 * m ^ 2 + 6 * m + 3 := by ring
    have hsum : (m + 1) + 2 * (m + 1) + j * (j + 1) / 2 ≤ 3 * (m + 1) ^ 2 := by nlinarith
    omega

private lemma coeff_tsum_r4PosTerm (f : ℕ → ℂ) (d : ℕ) :
    coeff d (∑' n : ℕ, r4PosTerm f n) =
      ∑ n ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (2 * n + 1),
        if 3 * n ^ 2 + 2 * n - j * (j + 1) / 2 = d then (-1 : ℂ) ^ n * f j else 0 := by
  have htc : ∀ n k : ℕ, coeff k (r4PosTerm f n) =
      ∑ j ∈ Finset.range (2 * n + 1),
        if 3 * n ^ 2 + 2 * n - j * (j + 1) / 2 = k then (-1 : ℂ) ^ n * f j else 0 := fun n k => by
    rw [r4PosTerm, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeff_C_mul, coeff_X_pow]
    by_cases h : 3 * n ^ 2 + 2 * n - j * (j + 1) / 2 = k
    · subst h; simp
    · simp [h, Ne.symm h]
  have hhas : HasSum (r4PosTerm f) (PowerSeries.mk fun k =>
      ∑ n ∈ Finset.range (k + 1), coeff k (r4PosTerm f n)) := by
    rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
    intro k
    rw [coeff_mk]
    refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
    rw [Finset.mem_range] at hn
    rw [htc]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hge := r4_pos_exp_ge (Finset.mem_range.mp hj)
    simp [show 3 * n ^ 2 + 2 * n - j * (j + 1) / 2 ≠ k by omega]
  rw [hhas.tsum_eq, coeff_mk]
  exact Finset.sum_congr rfl fun n _ => htc n d

private lemma coeff_tsum_r4NegTerm (f : ℕ → ℂ) (d : ℕ) :
    coeff d (∑' n : ℕ, r4NegTerm f n) =
      ∑ n ∈ Finset.range (d + 1), if n = 0 then 0 else ∑ j ∈ Finset.range (2 * n - 1),
        if 3 * n ^ 2 - 2 * n - j * (j + 1) / 2 = d then (-1 : ℂ) ^ n * f j else 0 := by
  have htc : ∀ n k : ℕ, coeff k (r4NegTerm f n) =
      if n = 0 then 0 else ∑ j ∈ Finset.range (2 * n - 1),
        if 3 * n ^ 2 - 2 * n - j * (j + 1) / 2 = k then (-1 : ℂ) ^ n * f j else 0 := fun n k => by
    rw [r4NegTerm]
    split_ifs with hn
    · simp
    · rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [coeff_C_mul, coeff_X_pow]
      by_cases h : 3 * n ^ 2 - 2 * n - j * (j + 1) / 2 = k
      · subst h; simp
      · simp [h, Ne.symm h]
  have hhas : HasSum (r4NegTerm f) (PowerSeries.mk fun k =>
      ∑ n ∈ Finset.range (k + 1), coeff k (r4NegTerm f n)) := by
    rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
    intro k
    rw [coeff_mk]
    refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
    rw [Finset.mem_range] at hn
    rw [htc]
    split_ifs with hn0
    · rfl
    · refine Finset.sum_eq_zero fun j hj => ?_
      have hge := r4_neg_exp_ge hn0 (Finset.mem_range.mp hj)
      simp [show 3 * n ^ 2 - 2 * n - j * (j + 1) / 2 ≠ k by omega]
  rw [hhas.tsum_eq, coeff_mk]
  exact Finset.sum_congr rfl fun n _ => htc n d

private lemma mod7_r4_pos {n j : ℕ} (hj : j < 2 * n + 1)
    (hm : (3 * n ^ 2 + 2 * n - j * (j + 1) / 2) % 7 = 3) :
    n % 7 = 2 ∧ j % 7 = 3 := by
  have hle : j * (j + 1) / 2 ≤ 3 * n ^ 2 + 2 * n := by
    have := r4_pos_exp_ge hj; omega
  have h2j : 2 * (j * (j + 1) / 2) = j * (j + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self j).two_dvd
  have hcast : (6 * (n : ZMod 7) ^ 2 + 4 * (n : ZMod 7) -
      (j : ZMod 7) * ((j : ZMod 7) + 1)) = 6 := by
    have hnat : 2 * (3 * n ^ 2 + 2 * n - j * (j + 1) / 2) + j * (j + 1) =
        6 * n ^ 2 + 4 * n := by
      have := Nat.mul_sub 2 (3 * n ^ 2 + 2 * n) (j * (j + 1) / 2)
      omega
    have hz : ((2 * (3 * n ^ 2 + 2 * n - j * (j + 1) / 2) : ℕ) : ℤ) =
        6 * (n : ℤ) ^ 2 + 4 * (n : ℤ) - (j : ℤ) * ((j : ℤ) + 1) := by
      have hnatZ : ((2 * (3 * n ^ 2 + 2 * n - j * (j + 1) / 2) + j * (j + 1) : ℕ) : ℤ) =
          ((6 * n ^ 2 + 4 * n : ℕ) : ℤ) := by exact_mod_cast hnat
      push_cast at hnatZ ⊢
      linarith
    have hmod : (((2 * (3 * n ^ 2 + 2 * n - j * (j + 1) / 2) : ℕ) : ℤ) : ZMod 7) = 6 := by
      have heq : (2 * (3 * n ^ 2 + 2 * n - j * (j + 1) / 2)) % 7 = 6 := by omega
      have : ((2 * (3 * n ^ 2 + 2 * n - j * (j + 1) / 2) : ℕ) : ZMod 7) = 6 := by
        rw [← ZMod.natCast_mod, heq]; rfl
      exact_mod_cast this
    rw [hz] at hmod
    simpa [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow] using hmod
  have hdec : ∀ a b : ZMod 7, 6 * a ^ 2 + 4 * a - b * (b + 1) = 6 → a = 2 ∧ b = 3 := by decide
  obtain ⟨ha, hb⟩ := hdec _ _ hcast
  exact ⟨by rw [← ZMod.val_natCast (n := 7) n, ha]; decide,
    by rw [← ZMod.val_natCast (n := 7) j, hb]; decide⟩

private lemma mod7_r4_neg {n j : ℕ} (hn : n ≠ 0) (hj : j < 2 * n - 1)
    (hm : (3 * n ^ 2 - 2 * n - j * (j + 1) / 2) % 7 = 3) :
    n % 7 = 5 ∧ j % 7 = 3 := by
  have hle1 : 2 * n ≤ 3 * n ^ 2 := by nlinarith
  have hle2 : j * (j + 1) / 2 ≤ 3 * n ^ 2 - 2 * n := by
    have := r4_neg_exp_ge hn hj; omega
  have h2j : 2 * (j * (j + 1) / 2) = j * (j + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self j).two_dvd
  have hcast : (6 * (n : ZMod 7) ^ 2 - 4 * (n : ZMod 7) -
      (j : ZMod 7) * ((j : ZMod 7) + 1)) = 6 := by
    have hnat : 2 * (3 * n ^ 2 - 2 * n - j * (j + 1) / 2) + j * (j + 1) + 4 * n =
        6 * n ^ 2 := by
      have hsub1 := Nat.mul_sub 2 (3 * n ^ 2 - 2 * n) (j * (j + 1) / 2)
      have hsub2 := Nat.mul_sub 2 (3 * n ^ 2) (2 * n)
      omega
    have hz : ((2 * (3 * n ^ 2 - 2 * n - j * (j + 1) / 2) : ℕ) : ℤ) =
        6 * (n : ℤ) ^ 2 - 4 * (n : ℤ) - (j : ℤ) * ((j : ℤ) + 1) := by
      have hnatZ : ((2 * (3 * n ^ 2 - 2 * n - j * (j + 1) / 2) + j * (j + 1) + 4 * n : ℕ) : ℤ) =
          ((6 * n ^ 2 : ℕ) : ℤ) := by exact_mod_cast hnat
      push_cast at hnatZ ⊢
      linarith
    have hmod : (((2 * (3 * n ^ 2 - 2 * n - j * (j + 1) / 2) : ℕ) : ℤ) : ZMod 7) = 6 := by
      have heq : (2 * (3 * n ^ 2 - 2 * n - j * (j + 1) / 2)) % 7 = 6 := by omega
      have : ((2 * (3 * n ^ 2 - 2 * n - j * (j + 1) / 2) : ℕ) : ZMod 7) = 6 := by
        rw [← ZMod.natCast_mod, heq]; rfl
      exact_mod_cast this
    rw [hz] at hmod
    simpa [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow] using hmod
  have hdec : ∀ a b : ZMod 7, 6 * a ^ 2 - 4 * a - b * (b + 1) = 6 → a = 5 ∧ b = 3 := by decide
  obtain ⟨ha, hb⟩ := hdec _ _ hcast
  exact ⟨by rw [← ZMod.val_natCast (n := 7) n, ha]; decide,
    by rw [← ZMod.val_natCast (n := 7) j, hb]; decide⟩

private lemma r4_pos_exp_scale (k m : ℕ) (hm : m < 2 * k + 1) :
    3 * (7 * k + 2) ^ 2 + 2 * (7 * k + 2) - (7 * m + 3) * (7 * m + 4) / 2 =
      7 * (7 * (3 * k ^ 2 + 2 * k - m * (m + 1) / 2) + 1) + 3 := by
  have h2m : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd
  have htri : (7 * m + 3) * (7 * m + 4) / 2 = 49 * (m * (m + 1) / 2) + 6 := by
    have : (7 * m + 3) * (7 * m + 4) = 2 * (49 * (m * (m + 1) / 2) + 6) := by nlinarith
    omega
  have hle : m * (m + 1) / 2 ≤ 3 * k ^ 2 + 2 * k := by
    have : m * (m + 1) ≤ (2 * k) * (2 * k + 1) := Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  have hsub := Nat.mul_sub 49 (3 * k ^ 2 + 2 * k) (m * (m + 1) / 2)
  have h1 : 3 * (7 * k + 2) ^ 2 + 2 * (7 * k + 2) = 49 * (3 * k ^ 2 + 2 * k) + 16 := by ring
  rw [htri, h1]
  omega

private lemma r4_neg_exp_scale {k m : ℕ} (hk : k ≠ 0) (hm : m < 2 * k - 1) :
    3 * (7 * k - 2) ^ 2 - 2 * (7 * k - 2) - (7 * m + 3) * (7 * m + 4) / 2 =
      7 * (7 * (3 * k ^ 2 - 2 * k - m * (m + 1) / 2) + 1) + 3 := by
  have h2m : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd
  have htri : (7 * m + 3) * (7 * m + 4) / 2 = 49 * (m * (m + 1) / 2) + 6 := by
    have : (7 * m + 3) * (7 * m + 4) = 2 * (49 * (m * (m + 1) / 2) + 6) := by nlinarith
    omega
  have hle1 : 2 * k ≤ 3 * k ^ 2 := by nlinarith
  have hle2 : m * (m + 1) / 2 ≤ 3 * k ^ 2 - 2 * k := by
    have := r4_neg_exp_ge hk hm; omega
  have hsub := Nat.mul_sub 49 (3 * k ^ 2 - 2 * k) (m * (m + 1) / 2)
  have h1 : 3 * (7 * k - 2) ^ 2 - 2 * (7 * k - 2) = 49 * (3 * k ^ 2 - 2 * k) + 16 := by
    have h7k : 2 ≤ 7 * k := by omega
    zify [h7k, hle1, show 2 * (7 * k - 2) ≤ 3 * (7 * k - 2) ^ 2 by nlinarith]
    ring
  rw [htri, h1]
  omega

private lemma dissect_r4PosTerm_two :
    PowerSeries.dissect 7 3 (∑' n : ℕ, r4PosTerm (fun _ => 2) n) =
      X * PowerSeries.expand 7 (by decide) (∑' n : ℕ, r4PosTerm (fun _ => 2) n) := by
  ext d
  rw [coeff_dissect, coeff_tsum_r4PosTerm]
  have hX : coeff d (X * PowerSeries.expand 7 (by decide) (∑' n : ℕ, r4PosTerm (fun _ => 2) n)) =
      if d = 0 then 0 else if 7 ∣ (d - 1) then
        coeff ((d - 1) / 7) (∑' n : ℕ, r4PosTerm (fun _ => 2) n) else 0 := by
    cases d with
    | zero => simp
    | succ d' => simp [coeff_succ_X_mul, coeff_expand]
  rw [hX]
  by_cases hd : d ≠ 0 ∧ 7 ∣ (d - 1)
  · obtain ⟨hd0, r, hr⟩ := hd
    have hd_eq : d = 7 * r + 1 := by omega
    have hdiv : (d - 1) / 7 = r := by omega
    simp only [hd0, ↓reduceIte, show 7 ∣ (d - 1) from ⟨r, hr⟩, hdiv, coeff_tsum_r4PosTerm]
    rw [hd_eq]
    have hkill : ∀ n ∈ Finset.range (7 * (7 * r + 1) + 4),
        (∑ j ∈ Finset.range (2 * n + 1),
          if 3 * n ^ 2 + 2 * n - j * (j + 1) / 2 = 7 * (7 * r + 1) + 3
            then (-1 : ℂ) ^ n * 2 else 0) =
        if n % 7 = 2 ∧ n / 7 < r + 1 then
          ∑ j ∈ Finset.range (2 * n + 1),
            if 3 * n ^ 2 + 2 * n - j * (j + 1) / 2 = 7 * (7 * r + 1) + 3
              then (-1 : ℂ) ^ n * 2 else 0
        else 0 := by
      intro n _
      split_ifs with hcond
      · rfl
      · refine Finset.sum_eq_zero fun j hj => ?_
        split_ifs with heq
        · exfalso
          obtain ⟨hn7, hj7⟩ := mod7_r4_pos (Finset.mem_range.mp hj) (by rw [heq]; omega)
          have hjm : j / 7 < 2 * (n / 7) + 1 := by rw [Finset.mem_range] at hj; omega
          have hsc := r4_pos_exp_scale (n / 7) (j / 7) hjm
          rw [show 7 * (n / 7) + 2 = n by omega, show 7 * (j / 7) + 3 = j by omega,
            show 7 * (j / 7) + 4 = j + 1 by omega] at hsc
          have hr_eq : 3 * (n / 7) ^ 2 + 2 * (n / 7) - (j / 7) * ((j / 7) + 1) / 2 = r := by omega
          have hle := r4_pos_exp_ge hjm
          exact hcond ⟨hn7, by omega⟩
        · rfl
    rw [Finset.sum_congr rfl hkill, ← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun k _ => 7 * k + 2) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_range] at hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩
    · intro k₁ _ k₂ _ h; omega
    · intro n hn
      rcases Finset.mem_filter.mp hn with ⟨_, hn7, hnk⟩
      exact ⟨n / 7, Finset.mem_range.mpr hnk, by omega⟩
    · intro k _
      have hkillj : ∀ j ∈ Finset.range (2 * (7 * k + 2) + 1),
          (if 3 * (7 * k + 2) ^ 2 + 2 * (7 * k + 2) - j * (j + 1) / 2 = 7 * (7 * r + 1) + 3
            then (-1 : ℂ) ^ (7 * k + 2) * 2 else 0) =
          if j % 7 = 3 then
            if 3 * (7 * k + 2) ^ 2 + 2 * (7 * k + 2) - j * (j + 1) / 2 = 7 * (7 * r + 1) + 3
              then (-1 : ℂ) ^ (7 * k + 2) * 2 else 0
          else 0 := by
        intro j hj
        by_cases h3 : j % 7 = 3
        · simp [h3]
        · simp only [h3, ↓reduceIte]
          split_ifs with heq
          · exfalso; exact h3 (mod7_r4_pos (Finset.mem_range.mp hj) (by rw [heq]; omega)).2
          · rfl
      symm
      rw [Finset.sum_congr rfl hkillj, ← Finset.sum_filter]
      symm
      refine Finset.sum_bij (fun m _ => 7 * m + 3) ?_ ?_ ?_ ?_
      · intro m hm
        rw [Finset.mem_range] at hm
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
      · intro m₁ _ m₂ _ h; omega
      · intro j hj
        rcases Finset.mem_filter.mp hj with ⟨hjr, hj3⟩
        rw [Finset.mem_range] at hjr
        exact ⟨j / 7, Finset.mem_range.mpr (by omega), by omega⟩
      · intro m hm
        rw [r4_pos_exp_scale k m (Finset.mem_range.mp hm)]
        have hsign : (-1 : ℂ) ^ (7 * k + 2) = (-1 : ℂ) ^ k := by
          rw [show 7 * k + 2 = k + 2 * (3 * k + 1) by ring, pow_add, pow_mul]
          norm_num
        rw [hsign]
        have hiff : (3 * k ^ 2 + 2 * k - m * (m + 1) / 2 = r) ↔
            (7 * (7 * (3 * k ^ 2 + 2 * k - m * (m + 1) / 2) + 1) + 3 = 7 * (7 * r + 1) + 3) := by
          omega
        simp only [hiff]
  · have hrhs : (if d = 0 then (0 : ℂ) else if 7 ∣ (d - 1) then
        coeff ((d - 1) / 7) (∑' n : ℕ, r4PosTerm (fun _ => 2) n) else 0) = 0 := by
      by_cases hd0 : d = 0
      · simp [hd0]
      · have hndvd : ¬ 7 ∣ (d - 1) := fun h => hd ⟨hd0, h⟩
        simp [hd0, hndvd]
    rw [hrhs]
    refine Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun j hj => ?_
    split_ifs with heq
    · exfalso
      obtain ⟨hn7, hj7⟩ := mod7_r4_pos (Finset.mem_range.mp hj) (by rw [heq]; omega)
      have hjm : j / 7 < 2 * (n / 7) + 1 := by rw [Finset.mem_range] at hj; omega
      have hsc := r4_pos_exp_scale (n / 7) (j / 7) hjm
      rw [show 7 * (n / 7) + 2 = n by omega, show 7 * (j / 7) + 3 = j by omega,
        show 7 * (j / 7) + 4 = j + 1 by omega] at hsc
      have hd1 : d = 7 * (3 * (n / 7) ^ 2 + 2 * (n / 7) - (j / 7) * ((j / 7) + 1) / 2) + 1 := by
        omega
      exact hd ⟨by omega, ⟨3 * (n / 7) ^ 2 + 2 * (n / 7) - (j / 7) * ((j / 7) + 1) / 2, by omega⟩⟩
    · rfl

private lemma dissect_r4NegTerm_two :
    PowerSeries.dissect 7 3 (∑' n : ℕ, r4NegTerm (fun _ => 2) n) =
      X * PowerSeries.expand 7 (by decide) (∑' n : ℕ, r4NegTerm (fun _ => 2) n) := by
  ext d
  rw [coeff_dissect, coeff_tsum_r4NegTerm]
  have hX : coeff d (X * PowerSeries.expand 7 (by decide) (∑' n : ℕ, r4NegTerm (fun _ => 2) n)) =
      if d = 0 then 0 else if 7 ∣ (d - 1) then
        coeff ((d - 1) / 7) (∑' n : ℕ, r4NegTerm (fun _ => 2) n) else 0 := by
    cases d with
    | zero => simp
    | succ d' => simp [coeff_succ_X_mul, coeff_expand]
  rw [hX]
  by_cases hd : d ≠ 0 ∧ 7 ∣ (d - 1)
  · obtain ⟨hd0, r, hr⟩ := hd
    have hd_eq : d = 7 * r + 1 := by omega
    have hdiv : (d - 1) / 7 = r := by omega
    simp only [hd0, ↓reduceIte, show 7 ∣ (d - 1) from ⟨r, hr⟩, hdiv, coeff_tsum_r4NegTerm]
    rw [hd_eq]
    have hkill : ∀ n ∈ Finset.range (7 * (7 * r + 1) + 4),
        (if n = 0 then (0 : ℂ) else ∑ j ∈ Finset.range (2 * n - 1),
          if 3 * n ^ 2 - 2 * n - j * (j + 1) / 2 = 7 * (7 * r + 1) + 3
            then (-1 : ℂ) ^ n * 2 else 0) =
        if n % 7 = 5 ∧ n / 7 + 1 < r + 1 then
          ∑ j ∈ Finset.range (2 * n - 1),
            if 3 * n ^ 2 - 2 * n - j * (j + 1) / 2 = 7 * (7 * r + 1) + 3
              then (-1 : ℂ) ^ n * 2 else 0
        else 0 := by
      intro n _
      by_cases hn0 : n = 0
      · subst hn0; simp
      · simp only [hn0, ↓reduceIte]
        split_ifs with hcond
        · rfl
        · refine Finset.sum_eq_zero fun j hj => ?_
          split_ifs with heq
          · exfalso
            obtain ⟨hn7, hj7⟩ := mod7_r4_neg hn0 (Finset.mem_range.mp hj) (by rw [heq]; omega)
            have hk0 : n / 7 + 1 ≠ 0 := Nat.succ_ne_zero _
            have hjm : j / 7 < 2 * (n / 7 + 1) - 1 := by rw [Finset.mem_range] at hj; omega
            have hsc := r4_neg_exp_scale hk0 hjm
            rw [show 7 * (n / 7 + 1) - 2 = n by omega, show 7 * (j / 7) + 3 = j by omega,
              show 7 * (j / 7) + 4 = j + 1 by omega] at hsc
            have hr_eq : 3 * (n / 7 + 1) ^ 2 - 2 * (n / 7 + 1) - (j / 7) * ((j / 7) + 1) / 2 = r :=
              by omega
            have hle := r4_neg_exp_ge hk0 hjm
            exact hcond ⟨hn7, by omega⟩
          · rfl
    rw [Finset.sum_congr rfl hkill, ← Finset.sum_filter]
    have hkillk : ∀ k ∈ Finset.range (r + 1),
        (if k = 0 then (0 : ℂ) else ∑ j ∈ Finset.range (2 * k - 1),
          if 3 * k ^ 2 - 2 * k - j * (j + 1) / 2 = r then (-1 : ℂ) ^ k * 2 else 0) =
        if k ≠ 0 then ∑ j ∈ Finset.range (2 * k - 1),
          if 3 * k ^ 2 - 2 * k - j * (j + 1) / 2 = r then (-1 : ℂ) ^ k * 2 else 0 else 0 := by
      intro k _; by_cases hk : k = 0 <;> simp [hk]
    rw [Finset.sum_congr rfl hkillk, ← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun k _ => 7 * k - 2) ?_ ?_ ?_ ?_
    · intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hkr, hk0⟩
      rw [Finset.mem_range] at hkr
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩
    · intro k₁ hk₁ k₂ hk₂ h
      have h1 : k₁ ≠ 0 := (Finset.mem_filter.mp hk₁).2
      have h2 : k₂ ≠ 0 := (Finset.mem_filter.mp hk₂).2
      omega
    · intro n hn
      rcases Finset.mem_filter.mp hn with ⟨_, hn7, hnk⟩
      exact ⟨n / 7 + 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hnk, Nat.succ_ne_zero _⟩,
        by omega⟩
    · intro k hk
      have hk0 : k ≠ 0 := (Finset.mem_filter.mp hk).2
      have hn0 : 7 * k - 2 ≠ 0 := by omega
      have hkillj : ∀ j ∈ Finset.range (2 * (7 * k - 2) - 1),
          (if 3 * (7 * k - 2) ^ 2 - 2 * (7 * k - 2) - j * (j + 1) / 2 = 7 * (7 * r + 1) + 3
            then (-1 : ℂ) ^ (7 * k - 2) * 2 else 0) =
          if j % 7 = 3 then
            if 3 * (7 * k - 2) ^ 2 - 2 * (7 * k - 2) - j * (j + 1) / 2 = 7 * (7 * r + 1) + 3
              then (-1 : ℂ) ^ (7 * k - 2) * 2 else 0
          else 0 := by
        intro j hj
        by_cases h3 : j % 7 = 3
        · simp [h3]
        · simp only [h3, ↓reduceIte]
          split_ifs with heq
          · exfalso; exact h3 (mod7_r4_neg hn0 (Finset.mem_range.mp hj) (by rw [heq]; omega)).2
          · rfl
      symm
      rw [Finset.sum_congr rfl hkillj, ← Finset.sum_filter]
      symm
      refine Finset.sum_bij (fun m _ => 7 * m + 3) ?_ ?_ ?_ ?_
      · intro m hm
        rw [Finset.mem_range] at hm
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
      · intro m₁ _ m₂ _ h; omega
      · intro j hj
        rcases Finset.mem_filter.mp hj with ⟨hjr, hj3⟩
        rw [Finset.mem_range] at hjr
        exact ⟨j / 7, Finset.mem_range.mpr (by omega), by omega⟩
      · intro m hm
        rw [r4_neg_exp_scale hk0 (Finset.mem_range.mp hm)]
        have hsign : (-1 : ℂ) ^ (7 * k - 2) = (-1 : ℂ) ^ k := by
          have heq : 7 * k - 2 = k + 2 * (3 * k - 1) := by omega
          rw [heq, pow_add, pow_mul]
          norm_num
        rw [hsign]
        have hiff : (3 * k ^ 2 - 2 * k - m * (m + 1) / 2 = r) ↔
            (7 * (7 * (3 * k ^ 2 - 2 * k - m * (m + 1) / 2) + 1) + 3 = 7 * (7 * r + 1) + 3) := by
          omega
        simp only [hiff]
  · have hrhs : (if d = 0 then (0 : ℂ) else if 7 ∣ (d - 1) then
        coeff ((d - 1) / 7) (∑' n : ℕ, r4NegTerm (fun _ => 2) n) else 0) = 0 := by
      by_cases hd0 : d = 0
      · simp [hd0]
      · have hndvd : ¬ 7 ∣ (d - 1) := fun h => hd ⟨hd0, h⟩
        simp [hd0, hndvd]
    rw [hrhs]
    refine Finset.sum_eq_zero fun n _ => ?_
    split_ifs with hn0
    · rfl
    · refine Finset.sum_eq_zero fun j hj => ?_
      split_ifs with heq
      · exfalso
        obtain ⟨hn7, hj7⟩ := mod7_r4_neg hn0 (Finset.mem_range.mp hj) (by rw [heq]; omega)
        have hk0 : n / 7 + 1 ≠ 0 := Nat.succ_ne_zero _
        have hjm : j / 7 < 2 * (n / 7 + 1) - 1 := by rw [Finset.mem_range] at hj; omega
        have hsc := r4_neg_exp_scale hk0 hjm
        rw [show 7 * (n / 7 + 1) - 2 = n by omega, show 7 * (j / 7) + 3 = j by omega,
          show 7 * (j / 7) + 4 = j + 1 by omega] at hsc
        have hd1 : d = 7 * (3 * (n / 7 + 1) ^ 2 - 2 * (n / 7 + 1) -
            (j / 7) * ((j / 7) + 1) / 2) + 1 := by omega
        exact hd ⟨by omega,
          ⟨3 * (n / 7 + 1) ^ 2 - 2 * (n / 7 + 1) - (j / 7) * ((j / 7) + 1) / 2, by omega⟩⟩
      · rfl

private lemma expand_invOfUnit_JbPS_one :
    PowerSeries.expand 7 (by decide) (invOfUnit (JbPS 1) 1) = invOfUnit (JbPS 7) 1 := by
  have hu : IsUnit (JbPS 7) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_JbPS]; exact isUnit_one)
  apply hu.mul_left_cancel
  rw [PowerSeries.mul_invOfUnit (JbPS 7) 1 (by simp [constantCoeff_JbPS])]
  calc JbPS 7 * PowerSeries.expand 7 (by decide) (invOfUnit (JbPS 1) 1)
      = PowerSeries.expand 7 (by decide) (JbPS 1) *
          PowerSeries.expand 7 (by decide) (invOfUnit (JbPS 1) 1) := by
        rw [expand_JbPS (by decide) (by decide)]
    _ = PowerSeries.expand 7 (by decide) (JbPS 1 * invOfUnit (JbPS 1) 1) := (map_mul _ _ _).symm
    _ = 1 := by rw [PowerSeries.mul_invOfUnit (JbPS 1) 1 (by simp [constantCoeff_JbPS]), map_one]

/-- Repaired third identity of Lemma `lem:zR7dis1` (including the factor $X$ omitted in the
statement of Lemma `lem:zR7dis1`, which is present in Eq. `(eq:EQN73)`):
$$U_{7,3}\big((1 + \zeta_7)(\zeta_7^2 X^2; X^2)_\infty (\zeta_7^{-2} X^2; X^2)_\infty
  (X^2; X^2)_\infty R(\zeta_7; X)\big) = 2 \zeta_7^4 X \frac{J_{14}^3}{J_7}.$$ -/
theorem lemma_zR7dis1_part3_repaired :
    PowerSeries.dissect 7 3
      (C (1 + zeta7) * qPochInfPS (C (zeta7 ^ 2) * X ^ 2) (X ^ 2) *
        qPochInfPS (C (zeta7⁻¹ ^ 2) * X ^ 2) (X ^ 2) * JbPS 2 * rankGenSeries zeta7) =
      C (2 * zeta7 ^ 4) * X * JbPS 14 ^ 3 * invOfUnit (JbPS 7) 1 := by
  have hstep1 :
      PowerSeries.dissect 7 3
        (C (1 + zeta7) * qPochInfPS (C (zeta7 ^ 2) * X ^ 2) (X ^ 2) *
          qPochInfPS (C (zeta7⁻¹ ^ 2) * X ^ 2) (X ^ 2) * JbPS 2 * rankGenSeries zeta7) =
        C (zeta7 ^ 4) * PowerSeries.dissect 7 3 (C 2 * JbPS 2 ^ 3 * invOfUnit (JbPS 1) 1) := by
    rw [rankid4_ps zeta7_ne_zero, eq_rankid4_one]
    ext k
    rw [coeff_dissect, coeff_C_mul, coeff_dissect, map_sub, map_sub]
    change coeff (7 * k + 3) (∑' n : ℕ, r4PosTerm (fun j => zeta7 ^ ((j : ℤ) + 1) +
        zeta7 ^ (-(j : ℤ))) n) -
      coeff (7 * k + 3) (∑' n : ℕ, r4NegTerm (fun j => zeta7 ^ ((j : ℤ) + 1) +
        zeta7 ^ (-(j : ℤ))) n) =
      zeta7 ^ 4 * (coeff (7 * k + 3) (∑' n : ℕ, r4PosTerm (fun _ => 2) n) -
        coeff (7 * k + 3) (∑' n : ℕ, r4NegTerm (fun _ => 2) n))
    rw [coeff_tsum_r4PosTerm, coeff_tsum_r4NegTerm, coeff_tsum_r4PosTerm, coeff_tsum_r4NegTerm,
      mul_sub, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      split_ifs with heq
      · have hj3 := (mod7_r4_pos (Finset.mem_range.mp hj) (by rw [heq]; omega)).2
        have h1 : ((j : ℤ) + 1) % 7 = 4 := by omega
        have h2 : (-(j : ℤ)) % 7 = 4 := by omega
        rw [zeta7_zpow_mod h1, zeta7_zpow_mod h2]; ring
      · rw [mul_zero]
    · refine Finset.sum_congr rfl fun n _ => ?_
      split_ifs with hn0
      · rw [mul_zero]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        split_ifs with heq
        · have hj3 := (mod7_r4_neg hn0 (Finset.mem_range.mp hj) (by rw [heq]; omega)).2
          have h1 : ((j : ℤ) + 1) % 7 = 4 := by omega
          have h2 : (-(j : ℤ)) % 7 = 4 := by omega
          rw [zeta7_zpow_mod h1, zeta7_zpow_mod h2]; ring
        · rw [mul_zero]
  have hstep2 :
      PowerSeries.dissect 7 3 (C 2 * JbPS 2 ^ 3 * invOfUnit (JbPS 1) 1) =
        C 2 * X * JbPS 14 ^ 3 * invOfUnit (JbPS 7) 1 := by
    have hdis :
        PowerSeries.dissect 7 3 (C 2 * JbPS 2 ^ 3 * invOfUnit (JbPS 1) 1) =
          X * PowerSeries.expand 7 (by decide) (C 2 * JbPS 2 ^ 3 * invOfUnit (JbPS 1) 1) := by
      rw [eq_rankid4_one]
      change PowerSeries.dissect 7 3
          ((∑' n : ℕ, r4PosTerm (fun _ => 2) n) - ∑' n : ℕ, r4NegTerm (fun _ => 2) n) =
        X * PowerSeries.expand 7 (by decide)
          ((∑' n : ℕ, r4PosTerm (fun _ => 2) n) - ∑' n : ℕ, r4NegTerm (fun _ => 2) n)
      rw [dissect_sub, map_sub, mul_sub, dissect_r4PosTerm_two, dissect_r4NegTerm_two]
    rw [hdis, map_mul, map_mul, map_pow, expand_C,
      expand_JbPS (by decide : (7 : ℕ) ≠ 0) (by decide : (2 : ℕ) ≠ 0),
      expand_invOfUnit_JbPS_one]
    ring
  rw [hstep1, hstep2]
  have hc : C (zeta7 ^ 4) * C (2 : ℂ) = C (2 * zeta7 ^ 4) := by rw [← map_mul]; ring_nf
  calc C (zeta7 ^ 4) * (C 2 * X * JbPS 14 ^ 3 * invOfUnit (JbPS 7) 1)
      = (C (zeta7 ^ 4) * C 2) * X * JbPS 14 ^ 3 * invOfUnit (JbPS 7) 1 := by ring
    _ = C (2 * zeta7 ^ 4) * X * JbPS 14 ^ 3 * invOfUnit (JbPS 7) 1 := by rw [hc]

/-- Counterexample refuting the literal third identity printed in Lemma `lem:zR7dis1` (which omits
the factor $X$ on the right-hand side): comparing constant coefficients gives $0 \ne 2 \zeta_7^4$.
-/
theorem lemma_zR7dis1_part3_literal_counterexample :
    PowerSeries.dissect 7 3
      (C (1 + zeta7) * qPochInfPS (C (zeta7 ^ 2) * X ^ 2) (X ^ 2) *
        qPochInfPS (C (zeta7⁻¹ ^ 2) * X ^ 2) (X ^ 2) * JbPS 2 * rankGenSeries zeta7) ≠
      C (2 * zeta7 ^ 4) * JbPS 14 ^ 3 * invOfUnit (JbPS 7) 1 := by
  rw [lemma_zR7dis1_part3_repaired]
  intro h
  have h0 := congrArg constantCoeff h
  simp only [map_mul, map_pow, constantCoeff_C, constantCoeff_X, constantCoeff_JbPS,
    PowerSeries.constantCoeff_invOfUnit, Units.val_one, inv_one,
    mul_zero, one_pow, mul_one] at h0
  exact mul_ne_zero two_ne_zero (pow_ne_zero 4 zeta7_ne_zero) h0.symm

/-! ### Section 5: Linear System Eqs. `(eq:EQN71)`–`(eq:EQN73)` -/

private lemma zeta7_sq_mul_coeff1 :
    (1 + zeta7) * (zeta7 + zeta7 ^ 3 + zeta7 ^ 4 + zeta7 ^ 6) = zeta7 ^ 4 := by
  have h7 := zeta7_pow_seven
  have hcyc := zeta7_cyclotomic
  linear_combination h7 + hcyc

private lemma zeta7_sq_mul_coeff3 :
    -(1 + zeta7) * (zeta7 + zeta7 ^ 6) = zeta7 ^ 5 + zeta7 ^ 4 + zeta7 ^ 3 := by
  have h7 := zeta7_pow_seven
  have hcyc := zeta7_cyclotomic
  linear_combination -h7 - hcyc

private lemma mul_zth7dis_sq :
    C (1 + zeta7) * qPochInfPS (C (zeta7 ^ 2) * X) X *
        qPochInfPS (C (zeta7⁻¹ ^ 2) * X) X * JbPS 1 =
      C (zeta7 + 1) * JbaPS 49 21 + C (zeta7 ^ 4) * X * JbaPS 49 14 +
        C (zeta7 ^ 5 + zeta7 ^ 4 + zeta7 ^ 3) * X ^ 3 * JbaPS 49 7 := by
  have h := eq_zth7dis_sq
  rw [← inv_pow] at h
  calc C (1 + zeta7) * qPochInfPS (C (zeta7 ^ 2) * X) X *
          qPochInfPS (C (zeta7⁻¹ ^ 2) * X) X * JbPS 1
      = C (1 + zeta7) * (qPochInfPS (C (zeta7 ^ 2) * X) X *
          qPochInfPS (C (zeta7⁻¹ ^ 2) * X) X * JbPS 1) := by ring
    _ = C (1 + zeta7) * (JbaPS 49 21 +
          C (zeta7 + zeta7 ^ 3 + zeta7 ^ 4 + zeta7 ^ 6) * X * JbaPS 49 14 -
          C (zeta7 + zeta7 ^ 6) * X ^ 3 * JbaPS 49 7) := by rw [h]
    _ = C (zeta7 + 1) * JbaPS 49 21 +
          (C (1 + zeta7) * C (zeta7 + zeta7 ^ 3 + zeta7 ^ 4 + zeta7 ^ 6)) * X * JbaPS 49 14 +
          (C (-(1 + zeta7)) * C (zeta7 + zeta7 ^ 6)) * X ^ 3 * JbaPS 49 7 := by
        rw [map_neg, show 1 + zeta7 = zeta7 + 1 by ring]; ring
    _ = C (zeta7 + 1) * JbaPS 49 21 + C (zeta7 ^ 4) * X * JbaPS 49 14 +
          C (zeta7 ^ 5 + zeta7 ^ 4 + zeta7 ^ 3) * X ^ 3 * JbaPS 49 7 := by
        rw [← map_mul, ← map_mul, zeta7_sq_mul_coeff1, zeta7_sq_mul_coeff3]

/-- First linear equation `(eq:EQN71)` for the $7$-dissection of $R(\zeta_7; X)$:
$$-(\zeta_7^4 + \zeta_7^3) J_{7,1} R_1(X)
  + (\zeta_7^5 + \zeta_7^4 + \zeta_7^3 + \zeta_7^2) J_{7,2} R_3(X)
  + J_{7,3} R_4(X) = J_7^2.$$ -/
theorem eq_EQN71 :
    C (-(zeta7 ^ 4 + zeta7 ^ 3)) * JbaPS 7 1 * R7q 1 +
      C (zeta7 ^ 5 + zeta7 ^ 4 + zeta7 ^ 3 + zeta7 ^ 2) * JbaPS 7 2 * R7q 3 +
      JbaPS 7 3 * R7q 4 = JbPS 7 ^ 2 := by
  have h7 : (7 : ℕ) ≠ 0 := by decide
  have h21 : JbaPS 49 21 = PowerSeries.expand 7 h7 (JbaPS 7 3) := by
    simpa using (expand_JbaPS (k := 7) (b := 7) (a := 3) h7 h7).symm
  have h14 : JbaPS 49 14 = PowerSeries.expand 7 h7 (JbaPS 7 2) := by
    simpa using (expand_JbaPS (k := 7) (b := 7) (a := 2) h7 h7).symm
  have h71 : JbaPS 49 7 = PowerSeries.expand 7 h7 (JbaPS 7 1) := by
    simpa using (expand_JbaPS (k := 7) (b := 7) (a := 1) h7 h7).symm
  have h := lemma_zR7dis1_part1
  rw [eq_zth7dis, h21, h14, h71, sub_mul, add_mul, dissect_sub, dissect_add,
    dissect_expand_mul h7 (by decide),
    show C (zeta7 ^ 2 + zeta7 ^ 3 + zeta7 ^ 4 + zeta7 ^ 5) * X *
        PowerSeries.expand 7 h7 (JbaPS 7 2) * rankGenSeries zeta7 =
      C (zeta7 ^ 2 + zeta7 ^ 3 + zeta7 ^ 4 + zeta7 ^ 5) *
        (X ^ 1 * (PowerSeries.expand 7 h7 (JbaPS 7 2) * rankGenSeries zeta7)) by ring,
    dissect_C_mul, dissect_X_pow_mul_le (by decide), dissect_expand_mul h7 (by decide),
    show C (zeta7 ^ 3 + zeta7 ^ 4) * X ^ 3 *
        PowerSeries.expand 7 h7 (JbaPS 7 1) * rankGenSeries zeta7 =
      C (zeta7 ^ 3 + zeta7 ^ 4) *
        (X ^ 3 * (PowerSeries.expand 7 h7 (JbaPS 7 1) * rankGenSeries zeta7)) by ring,
    dissect_C_mul, dissect_X_pow_mul_le (by decide), dissect_expand_mul h7 (by decide)] at h
  have hc1 : C (-(zeta7 ^ 4 + zeta7 ^ 3)) = -C (zeta7 ^ 3 + zeta7 ^ 4) := by
    rw [← map_neg]; congr 1; ring
  have hc2 : C (zeta7 ^ 5 + zeta7 ^ 4 + zeta7 ^ 3 + zeta7 ^ 2) =
      C (zeta7 ^ 2 + zeta7 ^ 3 + zeta7 ^ 4 + zeta7 ^ 5) := by congr 1; ring
  rw [R7q_def, R7q_def, R7q_def, hc1, hc2]
  linear_combination h

/-- Second linear equation `(eq:EQN72)` for the $7$-dissection of $R(\zeta_7; X)$:
$$(\zeta_7^5 + \zeta_7^4 + \zeta_7^3) J_{7,1} R_1(X)
  + \zeta_7^4 J_{7,2} R_3(X)
  + (\zeta_7 + 1) J_{7,3} R_4(X) = 2 \zeta_7^4 J_7^2.$$ -/
theorem eq_EQN72 :
    C (zeta7 ^ 5 + zeta7 ^ 4 + zeta7 ^ 3) * JbaPS 7 1 * R7q 1 +
      C (zeta7 ^ 4) * JbaPS 7 2 * R7q 3 +
      C (zeta7 + 1) * JbaPS 7 3 * R7q 4 = C (2 * zeta7 ^ 4) * JbPS 7 ^ 2 := by
  have h7 : (7 : ℕ) ≠ 0 := by decide
  have h21 : JbaPS 49 21 = PowerSeries.expand 7 h7 (JbaPS 7 3) := by
    simpa using (expand_JbaPS (k := 7) (b := 7) (a := 3) h7 h7).symm
  have h14 : JbaPS 49 14 = PowerSeries.expand 7 h7 (JbaPS 7 2) := by
    simpa using (expand_JbaPS (k := 7) (b := 7) (a := 2) h7 h7).symm
  have h71 : JbaPS 49 7 = PowerSeries.expand 7 h7 (JbaPS 7 1) := by
    simpa using (expand_JbaPS (k := 7) (b := 7) (a := 1) h7 h7).symm
  have h := lemma_zR7dis1_part2
  rw [mul_zth7dis_sq, h21, h14, h71, add_mul, add_mul, dissect_add, dissect_add,
    show C (zeta7 + 1) * PowerSeries.expand 7 h7 (JbaPS 7 3) * rankGenSeries zeta7 =
      C (zeta7 + 1) * (PowerSeries.expand 7 h7 (JbaPS 7 3) * rankGenSeries zeta7) by ring,
    dissect_C_mul, dissect_expand_mul h7 (by decide),
    show C (zeta7 ^ 4) * X * PowerSeries.expand 7 h7 (JbaPS 7 2) * rankGenSeries zeta7 =
      C (zeta7 ^ 4) *
        (X ^ 1 * (PowerSeries.expand 7 h7 (JbaPS 7 2) * rankGenSeries zeta7)) by ring,
    dissect_C_mul, dissect_X_pow_mul_le (by decide), dissect_expand_mul h7 (by decide),
    show C (zeta7 ^ 5 + zeta7 ^ 4 + zeta7 ^ 3) * X ^ 3 *
        PowerSeries.expand 7 h7 (JbaPS 7 1) * rankGenSeries zeta7 =
      C (zeta7 ^ 5 + zeta7 ^ 4 + zeta7 ^ 3) *
        (X ^ 3 * (PowerSeries.expand 7 h7 (JbaPS 7 1) * rankGenSeries zeta7)) by ring,
    dissect_C_mul, dissect_X_pow_mul_le (by decide), dissect_expand_mul h7 (by decide)] at h
  rw [R7q_def, R7q_def, R7q_def]
  linear_combination h

/-- Third linear equation `(eq:EQN73)` for the $7$-dissection of $R(\zeta_7; X)$:
$$\zeta_7^4 J_{14,4} R_1(X)
  + (\zeta_7 + 1) J_{14,6} R_3(X)
  + (\zeta_7^5 + \zeta_7^4 + \zeta_7^3) X J_{14,2} R_4(X)
  = 2 \zeta_7^4 X \frac{J_{14}^3}{J_7}.$$ -/
theorem eq_EQN73 :
    C (zeta7 ^ 4) * JbaPS 14 4 * R7q 1 +
      C (zeta7 + 1) * JbaPS 14 6 * R7q 3 +
      C (zeta7 ^ 5 + zeta7 ^ 4 + zeta7 ^ 3) * X * JbaPS 14 2 * R7q 4 =
    C (2 * zeta7 ^ 4) * X * JbPS 14 ^ 3 * invOfUnit (JbPS 7) 1 := by
  have h2 : (2 : ℕ) ≠ 0 := by decide
  have h7 : (7 : ℕ) ≠ 0 := by decide
  have hexp :
      C (1 + zeta7) * qPochInfPS (C (zeta7 ^ 2) * X ^ 2) (X ^ 2) *
          qPochInfPS (C (zeta7⁻¹ ^ 2) * X ^ 2) (X ^ 2) * JbPS 2 =
        C (zeta7 + 1) * JbaPS 98 42 + C (zeta7 ^ 4) * X ^ 2 * JbaPS 98 28 +
          C (zeta7 ^ 5 + zeta7 ^ 4 + zeta7 ^ 3) * (X ^ 2) ^ 3 * JbaPS 98 14 := by
    have h0 := congrArg (PowerSeries.expand 2 h2) mul_zth7dis_sq
    simp only [map_add (PowerSeries.expand 2 h2), map_mul (PowerSeries.expand 2 h2),
      map_pow (PowerSeries.expand 2 h2), expand_C, expand_X,
      expand_qPochInfPS_C h2, expand_JbPS h2 one_ne_zero,
      expand_JbaPS h2 (by decide : (49 : ℕ) ≠ 0)] at h0
    exact h0
  have h98_42 : JbaPS 98 42 = PowerSeries.expand 7 h7 (JbaPS 14 6) := by
    simpa using (expand_JbaPS (k := 7) (b := 14) (a := 6) h7 (by decide)).symm
  have h98_28 : JbaPS 98 28 = PowerSeries.expand 7 h7 (JbaPS 14 4) := by
    simpa using (expand_JbaPS (k := 7) (b := 14) (a := 4) h7 (by decide)).symm
  have h98_14 : JbaPS 98 14 = PowerSeries.expand 7 h7 (JbaPS 14 2) := by
    simpa using (expand_JbaPS (k := 7) (b := 14) (a := 2) h7 (by decide)).symm
  have h := lemma_zR7dis1_part3_repaired
  rw [hexp, h98_42, h98_28, h98_14, add_mul, add_mul, dissect_add, dissect_add,
    show C (zeta7 + 1) * PowerSeries.expand 7 h7 (JbaPS 14 6) * rankGenSeries zeta7 =
      C (zeta7 + 1) * (PowerSeries.expand 7 h7 (JbaPS 14 6) * rankGenSeries zeta7) by ring,
    dissect_C_mul, dissect_expand_mul h7 (by decide),
    show C (zeta7 ^ 4) * X ^ 2 * PowerSeries.expand 7 h7 (JbaPS 14 4) * rankGenSeries zeta7 =
      C (zeta7 ^ 4) *
        (X ^ 2 * (PowerSeries.expand 7 h7 (JbaPS 14 4) * rankGenSeries zeta7)) by ring,
    dissect_C_mul, dissect_X_pow_mul_le (by decide), dissect_expand_mul h7 (by decide),
    show C (zeta7 ^ 5 + zeta7 ^ 4 + zeta7 ^ 3) * (X ^ 2) ^ 3 *
        PowerSeries.expand 7 h7 (JbaPS 14 2) * rankGenSeries zeta7 =
      C (zeta7 ^ 5 + zeta7 ^ 4 + zeta7 ^ 3) *
        (X ^ 6 * (PowerSeries.expand 7 h7 (JbaPS 14 2) * rankGenSeries zeta7)) by ring,
    dissect_C_mul, dissect_X_pow_mul_gt (by decide) (by decide),
    dissect_expand_mul h7 (by decide)] at h
  rw [R7q_def, R7q_def, R7q_def]
  linear_combination h

/-! ### Section 6: Product Forms for `R_1(q)`, `R_3(q)`, `R_4(q)` -/

private lemma zeta7_im_pow (k : ℕ) : (zeta7 ^ k).im = Real.sin ((k : ℝ) * (2 * Real.pi / 7)) := by
  rw [zeta7_def, ← Complex.exp_nat_mul]
  have harg : (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I / 7) =
      (((k : ℝ) * (2 * Real.pi / 7) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.exp_ofReal_mul_I_im]

private lemma mod7_det_const_ne_zero :
    (-1 - 2 * zeta7 - zeta7 ^ 2 + 2 * zeta7 ^ 4 + 2 * zeta7 ^ 5 : ℂ) ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  have hz1 : zeta7.im = Real.sin (2 * Real.pi / 7) := by simpa using zeta7_im_pow 1
  simp only [Complex.add_im, Complex.sub_im, Complex.neg_im, Complex.one_im, Complex.mul_im,
    Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero, Complex.zero_im,
    hz1, zeta7_im_pow] at him
  have hs1 : 0 < Real.sin (2 * Real.pi / 7) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hs2 : 0 < Real.sin (4 * Real.pi / 7) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hs4 : Real.sin (8 * Real.pi / 7) = -Real.sin (Real.pi / 7) := by
    rw [show 8 * Real.pi / 7 = Real.pi / 7 + Real.pi by ring, Real.sin_add_pi]
  have hs5 : Real.sin (10 * Real.pi / 7) = -Real.sin (3 * Real.pi / 7) := by
    rw [show 10 * Real.pi / 7 = 3 * Real.pi / 7 + Real.pi by ring, Real.sin_add_pi]
  have hs_pi1 : 0 < Real.sin (Real.pi / 7) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hs_pi3 : 0 < Real.sin (3 * Real.pi / 7) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have h2 : ((2 : ℕ) : ℝ) * (2 * Real.pi / 7) = 4 * Real.pi / 7 := by norm_num; ring
  have h4 : ((4 : ℕ) : ℝ) * (2 * Real.pi / 7) = 8 * Real.pi / 7 := by norm_num; ring
  have h5 : ((5 : ℕ) : ℝ) * (2 * Real.pi / 7) = 10 * Real.pi / 7 := by norm_num; ring
  rw [h2, h4, h5, hs4, hs5] at him
  linarith

private lemma mod7_prodform_cleared :
    JbaPS 7 1 * R7q 1 = JbPS 7 ^ 2 ∧
      JbaPS 7 2 * R7q 3 = C (zeta7 ^ 5 + zeta7 ^ 2 + 1) * JbPS 7 ^ 2 ∧
      JbaPS 7 3 * R7q 4 = C (-(zeta7 ^ 5 + zeta7 ^ 2)) * JbPS 7 ^ 2 := by
  set c₃ : ℂ := zeta7 ^ 5 + zeta7 ^ 2 + 1
  set c₄ : ℂ := -(zeta7 ^ 5 + zeta7 ^ 2)
  set x₁ : ℂ⟦X⟧ := JbaPS 7 1 * R7q 1 - JbPS 7 ^ 2
  set x₃ : ℂ⟦X⟧ := JbaPS 7 2 * R7q 3 - C c₃ * JbPS 7 ^ 2
  set x₄ : ℂ⟦X⟧ := JbaPS 7 3 * R7q 4 - C c₄ * JbPS 7 ^ 2
  set a₁₁ : ℂ⟦X⟧ := C (-(zeta7 ^ 4 + zeta7 ^ 3))
  set a₁₂ : ℂ⟦X⟧ := C (zeta7 ^ 5 + zeta7 ^ 4 + zeta7 ^ 3 + zeta7 ^ 2)
  set a₁₃ : ℂ⟦X⟧ := 1
  set a₂₁ : ℂ⟦X⟧ := C (zeta7 ^ 5 + zeta7 ^ 4 + zeta7 ^ 3)
  set a₂₂ : ℂ⟦X⟧ := C (zeta7 ^ 4)
  set a₂₃ : ℂ⟦X⟧ := C (zeta7 + 1)
  set a₃₁ : ℂ⟦X⟧ := C (zeta7 ^ 4) * JbaPS 14 4 * JbaPS 7 2 * JbaPS 7 3
  set a₃₂ : ℂ⟦X⟧ := C (zeta7 + 1) * JbaPS 14 6 * JbaPS 7 1 * JbaPS 7 3
  set a₃₃ : ℂ⟦X⟧ := C (zeta7 ^ 5 + zeta7 ^ 4 + zeta7 ^ 3) * X * JbaPS 14 2 * JbaPS 7 1 * JbaPS 7 2
  have h7 := zeta7_pow_seven
  have hcyc := zeta7_cyclotomic
  have hsol1 : -(zeta7 ^ 4 + zeta7 ^ 3) +
      (zeta7 ^ 5 + zeta7 ^ 4 + zeta7 ^ 3 + zeta7 ^ 2) * c₃ + c₄ = 1 := by
    dsimp only [c₃, c₄]
    linear_combination (zeta7 ^ 3 + zeta7 ^ 2 + zeta7 + 2) * h7 + hcyc
  have hsol2 : (zeta7 ^ 5 + zeta7 ^ 4 + zeta7 ^ 3) + zeta7 ^ 4 * c₃ + (zeta7 + 1) * c₄ =
      2 * zeta7 ^ 4 := by
    dsimp only [c₃, c₄]
    linear_combination zeta7 ^ 2 * h7
  have hsol3_b : (zeta7 + 1) * c₃ = -(zeta7 ^ 4) := by
    dsimp only [c₃]
    linear_combination hcyc
  have hsol3_c : (zeta7 ^ 5 + zeta7 ^ 4 + zeta7 ^ 3) * c₄ = zeta7 ^ 4 := by
    dsimp only [c₄]
    linear_combination -(zeta7 ^ 3 + zeta7 ^ 2 + zeta7 + 1) * h7 - hcyc
  have hrow1 : a₁₁ * x₁ + a₁₂ * x₃ + a₁₃ * x₄ = 0 := by
    have heq := eq_EQN71
    have hC1 : a₁₁ + a₁₂ * C c₃ + a₁₃ * C c₄ = 1 := by
      dsimp only [a₁₁, a₁₂, a₁₃]
      rw [one_mul, ← map_mul, ← map_add, ← map_add, hsol1, map_one]
    linear_combination heq - JbPS 7 ^ 2 * hC1
  have hrow2 : a₂₁ * x₁ + a₂₂ * x₃ + a₂₃ * x₄ = 0 := by
    have heq := eq_EQN72
    have hC2 : a₂₁ + a₂₂ * C c₃ + a₂₃ * C c₄ = C (2 * zeta7 ^ 4) := by
      dsimp only [a₂₁, a₂₂, a₂₃]
      rw [← map_mul, ← map_mul, ← map_add, ← map_add, hsol2]
    linear_combination heq - JbPS 7 ^ 2 * hC2
  have hrow3 : a₃₁ * x₁ + a₃₂ * x₃ + a₃₃ * x₄ = 0 := by
    have hu7 : IsUnit (JbPS 7) :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_JbPS]; exact isUnit_one)
    apply hu7.mul_left_cancel
    rw [mul_zero]
    have hmul := congrArg (fun F => F * (JbaPS 7 1 * JbaPS 7 2 * JbaPS 7 3 * JbPS 7)) eq_EQN73
    have hinv : invOfUnit (JbPS 7) 1 * JbPS 7 = 1 :=
      PowerSeries.invOfUnit_mul (JbPS 7) 1 (by simp [constantCoeff_JbPS])
    have hth := mod7_theta_eq73_identity
    have hC3b : C (zeta7 + 1) * C c₃ = -C (zeta7 ^ 4) := by
      rw [← map_mul, hsol3_b, map_neg]
    have hC3c : C (zeta7 ^ 5 + zeta7 ^ 4 + zeta7 ^ 3) * C c₄ = C (zeta7 ^ 4) := by
      rw [← map_mul, hsol3_c]
    have h2C : C (2 * zeta7 ^ 4) = 2 * C (zeta7 ^ 4) := by rw [map_mul, map_ofNat]
    linear_combination hmul - C (zeta7 ^ 4) * hth +
      (C (2 * zeta7 ^ 4) * X * JbPS 14 ^ 3 * JbaPS 7 1 * JbaPS 7 2 * JbaPS 7 3) * hinv +
      (X * JbPS 14 ^ 3 * JbaPS 7 1 * JbaPS 7 2 * JbaPS 7 3) * h2C -
      (JbaPS 14 6 * JbaPS 7 1 * JbaPS 7 3 * JbPS 7 ^ 3) * hC3b -
      (X * JbaPS 14 2 * JbaPS 7 1 * JbaPS 7 2 * JbPS 7 ^ 3) * hC3c
  set D : ℂ⟦X⟧ :=
    a₁₁ * (a₂₂ * a₃₃ - a₂₃ * a₃₂) - a₁₂ * (a₂₁ * a₃₃ - a₂₃ * a₃₁) +
      a₁₃ * (a₂₁ * a₃₂ - a₂₂ * a₃₁)
  have hD0 : constantCoeff D = -1 - 2 * zeta7 - zeta7 ^ 2 + 2 * zeta7 ^ 4 + 2 * zeta7 ^ 5 := by
    have h14_4 := constantCoeff_JbaPS (b := 14) (a := 4) (by decide) (by decide)
    have h14_6 := constantCoeff_JbaPS (b := 14) (a := 6) (by decide) (by decide)
    have h14_2 := constantCoeff_JbaPS (b := 14) (a := 2) (by decide) (by decide)
    have h7_1 := constantCoeff_JbaPS (b := 7) (a := 1) (by decide) (by decide)
    have h7_2 := constantCoeff_JbaPS (b := 7) (a := 2) (by decide) (by decide)
    have h7_3 := constantCoeff_JbaPS (b := 7) (a := 3) (by decide) (by decide)
    dsimp only [D, a₁₁, a₁₂, a₁₃, a₂₁, a₂₂, a₂₃, a₃₁, a₃₂, a₃₃]
    simp only [map_add, map_sub, map_mul, map_one, constantCoeff_C, constantCoeff_X,
      h14_4, h14_6, h14_2, h7_1, h7_2, h7_3, mul_zero, mul_one]
    linear_combination (zeta7 ^ 3 + 2 * zeta7 ^ 2 + zeta7 + 2) * h7 + 3 * hcyc
  have huD : IsUnit D :=
    PowerSeries.isUnit_iff_constantCoeff.mpr
      (isUnit_iff_ne_zero.mpr (hD0 ▸ mod7_det_const_ne_zero))
  have hx1 : D * x₁ = 0 := by
    linear_combination (a₂₂ * a₃₃ - a₂₃ * a₃₂) * hrow1 -
      (a₁₂ * a₃₃ - a₁₃ * a₃₂) * hrow2 + (a₁₂ * a₂₃ - a₁₃ * a₂₂) * hrow3
  have hx3 : D * x₃ = 0 := by
    linear_combination -(a₂₁ * a₃₃ - a₂₃ * a₃₁) * hrow1 +
      (a₁₁ * a₃₃ - a₁₃ * a₃₁) * hrow2 - (a₁₁ * a₂₃ - a₁₃ * a₂₁) * hrow3
  have hx4 : D * x₄ = 0 := by
    linear_combination (a₂₁ * a₃₂ - a₂₂ * a₃₁) * hrow1 -
      (a₁₁ * a₃₂ - a₁₂ * a₃₁) * hrow2 + (a₁₁ * a₂₂ - a₁₂ * a₂₁) * hrow3
  exact ⟨sub_eq_zero.mp (huD.mul_left_cancel (by rw [hx1, mul_zero])),
    sub_eq_zero.mp (huD.mul_left_cancel (by rw [hx3, mul_zero])),
    sub_eq_zero.mp (huD.mul_left_cancel (by rw [hx4, mul_zero]))⟩

/-- Product form for the $1 \pmod 7$ component of $R(\zeta_7; X)$ (Section 5):
$$R_1(X) = \frac{J_7^2}{J_{7,1}}.$$ -/
theorem eq_R1_mod7_prodform :
    R7q 1 = JbPS 7 ^ 2 * invOfUnit (JbaPS 7 1) 1 := by
  have hc := constantCoeff_JbaPS (b := 7) (a := 1) (by decide) (by decide)
  rw [PowerSeries.eq_mul_invOfUnit_iff (by simp [hc]), mul_comm]
  exact mod7_prodform_cleared.1

/-- Product form for the $3 \pmod 7$ component of $R(\zeta_7; X)$ (Section 5):
$$R_3(X) = (\zeta_7^5 + \zeta_7^2 + 1) \frac{J_7^2}{J_{7,2}}.$$ -/
theorem eq_R3_mod7_prodform :
    R7q 3 = C (zeta7 ^ 5 + zeta7 ^ 2 + 1) * JbPS 7 ^ 2 * invOfUnit (JbaPS 7 2) 1 := by
  have hc := constantCoeff_JbaPS (b := 7) (a := 2) (by decide) (by decide)
  rw [PowerSeries.eq_mul_invOfUnit_iff (by simp [hc]), mul_comm]
  exact mod7_prodform_cleared.2.1

/-- Product form for the $4 \pmod 7$ component of $R(\zeta_7; X)$ (Section 5):
$$R_4(X) = -(\zeta_7^5 + \zeta_7^2) \frac{J_7^2}{J_{7,3}}.$$ -/
theorem eq_R4_mod7_prodform :
    R7q 4 = C (-(zeta7 ^ 5 + zeta7 ^ 2)) * JbPS 7 ^ 2 * invOfUnit (JbaPS 7 3) 1 := by
  have hc := constantCoeff_JbaPS (b := 7) (a := 3) (by decide) (by decide)
  rw [PowerSeries.eq_mul_invOfUnit_iff (by simp [hc]), mul_comm]
  exact mod7_prodform_cleared.2.2

end

end Papers.arxiv_2012_06676
