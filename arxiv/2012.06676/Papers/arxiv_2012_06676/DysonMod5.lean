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

import PaperLib.NumberTheory.QSeries.ThetaDissection
import Papers.arxiv_2012_06676.JbaPowerSeries
import Papers.arxiv_2012_06676.RankGenFuncBasic
import Papers.arxiv_2012_06676.RankId1
import Papers.arxiv_2012_06676.RankIds24
import Papers.arxiv_2012_06676.ThetaDissections5

/-!
# Proof of Dyson's Mod-5 Rank Conjecture and Mod-5 Product Forms

This module formalizes Section 3 and Eq. `(eq:R124dis5)` of Frank Garvan's paper
*"A new approach to the Dyson rank conjectures"* (`arXiv:2012.06676`), proving Dyson's mod-$5$
rank conjecture, Ramanujan's congruence $p(5n+4) \equiv 0 \pmod{5}$, and the product forms of
the $5$-dissection components of $R(\zeta_5; q^2)$ and $R(\zeta_5; q)$. All proofs use standard
Lean axioms only.

## Main definitions and results

* `R5q2`, `R5q`, `dysonMod5Det`: the $5$-dissection components of $R(\zeta_5; X^2)$ and
  $R(\zeta_5; X)$, and the determinant $D(X)$ of the mod-$5$ linear system.
* `lemma_zR5dis`: Lemma `lem:zR5dis`, $U_{5,2}((\zeta_5 X)_\infty (\zeta_5^{-1} X)_\infty J_1
  R(\zeta_5; X)) = -J_5^2$.
* `eq_U53R2id`, `eq_U54R2id`: Lemma `lem:zR52dis`, evaluating $U_{5,3}$ and $U_{5,4}$ of
  $(\zeta_5 X)_\infty (\zeta_5^{-1} X)_\infty J_1 R(\zeta_5; X^2)$.
* `eq_EQ1`, `eq_EQ2`, `eq_EQ3`: the linear system Eqs. `(eq:EQ1)`–`(eq:EQ3)` for $R_2, R_3, R_4$.
* `eq_EQNSOL3`, `eq_DRC5b`, `eq_DRC5a`: elimination formula Eq. `(eq:EQNSOL3)` and vanishing
  $U_{5,3}(R(\zeta_5; X^2)) = 0$ and $U_{5,4}(R(\zeta_5; X)) = 0$.
* `dyson_rank_conjecture_mod5`, `dyson_rank_conjecture_mod5_eq`, `ramanujan_congruence_mod5`:
  Dyson's mod-$5$ rank conjecture Eq. `(eq:Dysonconj5)` and Ramanujan's congruence Eq.
  `(eq:ramcong5)`.
* `eq_R2_q2_prodform`, `eq_R4_q2_prodform`, `eq_R1_q_prodform`, `eq_R2_q_prodform`:
  product forms Eqs. `(eq:R2+4prodforms)` and `(eq:R124dis5)`.
-/

namespace Papers.arxiv_2012_06676

open scoped BigOperators PowerSeries.WithPiTopology
open PowerSeries

public section

/-! ### Section 1: 5-dissection abbreviations, `dysonMod5Det`, and basic helpers -/

/-- The $k$-th component of the $5$-dissection of $R(\zeta_5; X^2)$:
$R(\zeta_5; X^2) = \sum_{k=0}^4 X^k R_k(X^5)$. -/
noncomputable def R5q2 (k : ℕ) : ℂ⟦X⟧ :=
  PowerSeries.dissect 5 k (PowerSeries.expand 2 (by decide) (rankGenSeries zeta5))

theorem R5q2_def (k : ℕ) :
    R5q2 k = PowerSeries.dissect 5 k (PowerSeries.expand 2 (by decide) (rankGenSeries zeta5)) := by
  rfl

/-- The $k$-th component of the $5$-dissection of $R(\zeta_5; X)$:
$R(\zeta_5; X) = \sum_{k=0}^4 X^k R_k(X^5)$. -/
noncomputable def R5q (k : ℕ) : ℂ⟦X⟧ :=
  PowerSeries.dissect 5 k (rankGenSeries zeta5)

theorem R5q_def (k : ℕ) : R5q k = PowerSeries.dissect 5 k (rankGenSeries zeta5) := by rfl

/-- Garvan's determinant series
$D(X) = J_{5,1}^4 J_{10,4}^2 + J_{5,1}^2 J_{5,2}^2 J_{10,2} J_{10,4} - J_{5,2}^4 J_{10,2}^2$
appearing in the solution of Eqs. `(eq:EQ1)`–`(eq:EQ3)`. -/
noncomputable def dysonMod5Det : ℂ⟦X⟧ :=
  JbaPS 5 1 ^ 4 * JbaPS 10 4 ^ 2 +
    JbaPS 5 1 ^ 2 * JbaPS 5 2 ^ 2 * JbaPS 10 2 * JbaPS 10 4 -
    JbaPS 5 2 ^ 4 * JbaPS 10 2 ^ 2

theorem dysonMod5Det_def :
    dysonMod5Det =
      JbaPS 5 1 ^ 4 * JbaPS 10 4 ^ 2 +
        JbaPS 5 1 ^ 2 * JbaPS 5 2 ^ 2 * JbaPS 10 2 * JbaPS 10 4 -
        JbaPS 5 2 ^ 4 * JbaPS 10 2 ^ 2 := by rfl

@[simp]
theorem constantCoeff_dysonMod5Det : constantCoeff dysonMod5Det = 1 := by
  rw [dysonMod5Det_def]
  simp only [map_sub, map_add, map_mul, map_pow,
    constantCoeff_JbaPS (by decide : 0 < 1) (by decide : 1 < 5),
    constantCoeff_JbaPS (by decide : 0 < 2) (by decide : 2 < 5),
    constantCoeff_JbaPS (by decide : 0 < 2) (by decide : 2 < 10),
    constantCoeff_JbaPS (by decide : 0 < 4) (by decide : 4 < 10)]
  norm_num

private lemma zeta5_inv_eq : zeta5⁻¹ = zeta5 ^ 4 := by
  apply mul_left_cancel₀ zeta5_ne_zero
  rw [mul_inv_cancel₀ zeta5_ne_zero, show zeta5 * zeta5 ^ 4 = zeta5 ^ 5 by ring, zeta5_pow_five]

private lemma zeta5_inv_sq_eq : zeta5⁻¹ ^ 2 = zeta5 ^ 3 := by
  rw [zeta5_inv_eq, ← pow_mul, show (4 * 2 : ℕ) = 5 + 3 by decide, pow_add, zeta5_pow_five,
    one_mul]

private lemma zeta5_zpow_mod {m : ℤ} {r : ℕ} (h : m % 5 = (r : ℤ)) :
    zeta5 ^ m = zeta5 ^ r := by
  have hm : m = 5 * (m / 5) + (r : ℤ) := by omega
  rw [hm, zpow_add₀ zeta5_ne_zero, zpow_mul, zpow_ofNat, zeta5_pow_five, one_zpow, one_mul,
    zpow_natCast]

private lemma zeta5_sq_add_cube_sq :
    (zeta5 ^ 2 + zeta5 ^ 3) ^ 2 = 1 - (zeta5 ^ 2 + zeta5 ^ 3) := by
  have h5 := zeta5_pow_five
  have hcyc := zeta5_cyclotomic
  linear_combination (zeta5 + 2) * h5 + hcyc

private lemma zeta5_add_four_eq : zeta5 + zeta5 ^ 4 = -(1 + zeta5 ^ 2 + zeta5 ^ 3) := by
  linear_combination zeta5_cyclotomic

private lemma zeta5_prod_eq_neg_one :
    (zeta5 ^ 2 + zeta5 ^ 3) * (zeta5 + zeta5 ^ 4) = -1 := by
  have h5 := zeta5_pow_five
  have hcyc := zeta5_cyclotomic
  linear_combination (zeta5 ^ 2 + zeta5) * h5 + hcyc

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

private lemma dissect_X_mul {m r : ℕ} (hr : 0 < r) (G : ℂ⟦X⟧) :
    PowerSeries.dissect m r (X * G) = PowerSeries.dissect m (r - 1) G := by
  ext n
  rw [coeff_dissect, coeff_dissect, ← pow_one (X : ℂ⟦X⟧), coeff_X_pow_mul']
  have hle : 1 ≤ m * n + r := by omega
  simp only [hle, ↓reduceIte, show m * n + r - 1 = m * n + (r - 1) by omega]

private lemma expand_two_injective :
    Function.Injective (PowerSeries.expand 2 (by decide) : ℂ⟦X⟧ →ₐ[ℂ] ℂ⟦X⟧) := by
  intro f g h
  ext n
  have hn := congrArg (coeff (2 * n)) h
  simpa only [coeff_expand_mul] using hn

private lemma expand_two_R5q_one : PowerSeries.expand 2 (by decide) (R5q 1) = R5q2 2 := by
  ext n
  rw [R5q_def, R5q2_def, coeff_expand, coeff_dissect, coeff_dissect, coeff_expand]
  by_cases h2 : 2 ∣ n
  · obtain ⟨k, rfl⟩ := h2
    have h2' : 2 ∣ 5 * (2 * k) + 2 := ⟨5 * k + 1, by ring⟩
    simp only [dvd_mul_right, ↓reduceIte, h2',
      show 5 * (2 * k / 2) + 1 = (5 * (2 * k) + 2) / 2 by omega]
  · have h2' : ¬ 2 ∣ 5 * n + 2 := fun ⟨k, hk⟩ => h2 ⟨k - 2 * n - 1, by omega⟩
    simp only [h2, h2', ↓reduceIte]

private lemma expand_two_R5q_two : PowerSeries.expand 2 (by decide) (R5q 2) = R5q2 4 := by
  ext n
  rw [R5q_def, R5q2_def, coeff_expand, coeff_dissect, coeff_dissect, coeff_expand]
  by_cases h2 : 2 ∣ n
  · obtain ⟨k, rfl⟩ := h2
    have h2' : 2 ∣ 5 * (2 * k) + 4 := ⟨5 * k + 2, by ring⟩
    simp only [dvd_mul_right, ↓reduceIte, h2',
      show 5 * (2 * k / 2) + 2 = (5 * (2 * k) + 4) / 2 by omega]
  · have h2' : ¬ 2 ∣ 5 * n + 4 := fun ⟨k, hk⟩ => h2 ⟨k - 2 * n - 2, by omega⟩
    simp only [h2, h2', ↓reduceIte]

/-! ### Section 2: Lemma `lem:zR5dis` -/

private noncomputable def rankid1Term (z : ℂ) (n : ℕ) : ℂ⟦X⟧ :=
  (∑ j ∈ Finset.range (n / 2 + 1),
      C ((-1 : ℂ) ^ (n + j) *
        (z ^ ((n : ℤ) - 3 * (j : ℤ)) + z ^ (3 * (j : ℤ) - (n : ℤ)))) *
        X ^ ((n ^ 2 + n - 3 * j ^ 2 - j) / 2)) +
  (∑ j ∈ Finset.Icc 1 (n / 2),
      C ((-1 : ℂ) ^ (n + j) *
        (z ^ ((n : ℤ) - 3 * (j : ℤ) + 1) + z ^ (3 * (j : ℤ) - (n : ℤ) - 1))) *
        X ^ ((n ^ 2 + n - 3 * j ^ 2 + j) / 2))

private lemma rankid1_exp1_ge {n j : ℕ} (hj : 2 * j ≤ n) :
    n ^ 2 + 2 * n ≤ 4 * (n ^ 2 + n - 3 * j ^ 2 - j) := by
  rw [Nat.sub_sub]
  have hle : 3 * j ^ 2 + j ≤ n ^ 2 + n := by nlinarith
  zify [hle]; nlinarith

private lemma rankid1_exp1_gt {n j m : ℕ} (hj : 2 * j ≤ n) (hn : 4 * m + 4 ≤ n) :
    m < (n ^ 2 + n - 3 * j ^ 2 - j) / 2 := by
  have h := rankid1_exp1_ge hj
  have : 8 * m + 8 ≤ n ^ 2 + 2 * n := by nlinarith
  omega

private lemma two_dvd_rankid1_exp1 {n j : ℕ} (h : 3 * j ^ 2 + j ≤ n ^ 2 + n) :
    2 ∣ (n ^ 2 + n - 3 * j ^ 2 - j) := by
  rw [Nat.sub_sub]
  have hn : 2 ∣ n ^ 2 + n := by
    rw [show n ^ 2 + n = n * (n + 1) by ring]; exact (Nat.even_mul_succ_self n).two_dvd
  have hj : 2 ∣ 3 * j ^ 2 + j := by
    rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨6 * k ^ 2 + k, by ring⟩
    · exact ⟨6 * k ^ 2 + 7 * k + 2, by ring⟩
  exact Nat.dvd_sub hn hj

private lemma two_dvd_rankid1_exp2 {n j : ℕ} (h : 3 * j ^ 2 ≤ n ^ 2 + n) :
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

private lemma coeff_tsum_rankid1Term (z : ℂ) (k : ℕ) :
    coeff k (∑' n : ℕ, rankid1Term z n) =
      ∑ n ∈ Finset.range (4 * k + 4), coeff k (rankid1Term z n) := by
  have hzero : ∀ {m n : ℕ}, 4 * m + 4 ≤ n → coeff m (rankid1Term z n) = 0 := by
    intro m n hn
    rw [rankid1Term, map_add, map_sum, map_sum, Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
    · intro j hj
      have hgt := rankid1_exp1_gt (j := j) (by rw [Finset.mem_Icc] at hj; omega) hn
      rw [coeff_C_mul, coeff_X_pow, ite_eq_right_iff.mpr (by omega), mul_zero]
    · intro j hj
      have hgt := rankid1_exp1_gt (j := j) (by rw [Finset.mem_range] at hj; omega) hn
      rw [coeff_C_mul, coeff_X_pow, ite_eq_right_iff.mpr (by omega), mul_zero]
  have hhas : HasSum (rankid1Term z) (PowerSeries.mk fun m =>
      ∑ n ∈ Finset.range (4 * m + 4), coeff m (rankid1Term z n)) := by
    rw [HasSum, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
    intro m; simp_rw [map_sum, coeff_mk]
    exact hasSum_sum_of_ne_finset_zero fun n hn => hzero (by rw [Finset.mem_range] at hn; omega)
  rw [hhas.tsum_eq, coeff_mk]

private lemma mod5_rankid1_exp1 {n j : ℕ} (hle : 3 * j ^ 2 + j ≤ n ^ 2 + n)
    (hmod : ((n ^ 2 + n - 3 * j ^ 2 - j) / 2) % 5 = 2) :
    ((n : ℤ) - 3 * (j : ℤ)) % 5 = 0 := by
  have hd := Nat.mul_div_cancel' (two_dvd_rankid1_exp1 hle)
  have h2 : (n ^ 2 + n - 3 * j ^ 2 - j) % 5 = 4 := by omega
  have heq : (n ^ 2 + n) % 5 = (3 * j ^ 2 + j + 4) % 5 := by
    rw [Nat.sub_sub] at h2
    have hadd : n ^ 2 + n = (n ^ 2 + n - (3 * j ^ 2 + j)) + (3 * j ^ 2 + j) :=
      (Nat.sub_add_cancel hle).symm
    omega
  have hn5 : n % 5 < 5 := Nat.mod_lt n (by decide)
  have hj5 : j % 5 < 5 := Nat.mod_lt j (by decide)
  have hmn : (n ^ 2 + n) % 5 = ((n % 5) ^ 2 + n % 5) % 5 := by
    simp [Nat.add_mod, Nat.pow_mod]
  have hmj : (3 * j ^ 2 + j + 4) % 5 = (3 * (j % 5) ^ 2 + j % 5 + 4) % 5 := by
    simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
  rw [hmn, hmj] at heq
  have hpair : n % 5 = 2 ∧ j % 5 = 4 := by
    revert heq; generalize n % 5 = a at hn5; generalize j % 5 = b at hj5
    interval_cases a <;> interval_cases b <;> decide
  omega

private lemma mod5_rankid1_exp2 {n j : ℕ} (hle : 3 * j ^ 2 ≤ n ^ 2 + n)
    (hmod : ((n ^ 2 + n - 3 * j ^ 2 + j) / 2) % 5 = 2) :
    ((n : ℤ) - 3 * (j : ℤ) + 1) % 5 = 0 := by
  have hd := Nat.mul_div_cancel' (two_dvd_rankid1_exp2 hle)
  have h2 : (n ^ 2 + n - 3 * j ^ 2 + j) % 5 = 4 := by omega
  have heq : (n ^ 2 + n + j) % 5 = (3 * j ^ 2 + 4) % 5 := by
    have hadd : n ^ 2 + n + j = (n ^ 2 + n - 3 * j ^ 2 + j) + 3 * j ^ 2 := by omega
    omega
  have hn5 : n % 5 < 5 := Nat.mod_lt n (by decide)
  have hj5 : j % 5 < 5 := Nat.mod_lt j (by decide)
  have hmn : (n ^ 2 + n + j) % 5 = ((n % 5) ^ 2 + n % 5 + j % 5) % 5 := by
    simp [Nat.add_mod, Nat.pow_mod]
  have hmj : (3 * j ^ 2 + 4) % 5 = (3 * (j % 5) ^ 2 + 4) % 5 := by
    simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
  rw [hmn, hmj] at heq
  have hpair : n % 5 = 2 ∧ j % 5 = 1 := by
    revert heq; generalize n % 5 = a at hn5; generalize j % 5 = b at hj5
    interval_cases a <;> interval_cases b <;> decide
  omega

/-- Lemma `lem:zR5dis`:
$$U_{5,2}\big((\zeta_5 X)_\infty (\zeta_5^{-1} X)_\infty J_1 R(\zeta_5; X)\big) = -J_5^2.$$ -/
theorem lemma_zR5dis :
    PowerSeries.dissect 5 2
      (qPochInfPS (C zeta5 * X) X * qPochInfPS (C zeta5⁻¹ * X) X * JbPS 1 *
        rankGenSeries zeta5) = -(JbPS 5 ^ 2) := by
  rw [← eq_sift1]
  have h1 : qPochInfPS (C (1 : ℂ) * X) X * qPochInfPS (C (1 : ℂ)⁻¹ * X) X * JbPS 1 *
      rankGenSeries 1 = JbPS 1 ^ 2 := by
    have hJ1 : qPochInfPS (C (1 : ℂ) * X) X = JbPS 1 := by
      rw [map_one, one_mul, JbPS_eq_qPochInfPS one_ne_zero, pow_one]
    have hcancel : JbPS 1 * rankGenSeries 1 = 1 := by
      rw [JbPS_eq_expand_pentagonal one_ne_zero, PowerSeries.expand_one, AlgHom.id_apply,
        mul_comm, rankGenSeries_one_mul_pentagonal]
    rw [inv_one, hJ1]
    calc JbPS 1 * JbPS 1 * JbPS 1 * rankGenSeries 1
        = JbPS 1 ^ 2 * (JbPS 1 * rankGenSeries 1) := by ring
      _ = JbPS 1 ^ 2 := by rw [hcancel, mul_one]
  rw [← h1]
  have hz := rankid1_ps zeta5_ne_zero
  have ho := rankid1_ps one_ne_zero
  change _ = C (2 : ℂ)⁻¹ * ∑' n : ℕ, rankid1Term zeta5 n at hz
  change _ = C (2 : ℂ)⁻¹ * ∑' n : ℕ, rankid1Term 1 n at ho
  rw [hz, ho]
  ext m
  simp only [coeff_dissect, coeff_C_mul, coeff_tsum_rankid1Term]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [rankid1Term, map_add, map_sum, coeff_C_mul, coeff_X_pow]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    split_ifs with he
    · have hj2 : 2 * j ≤ n := by rw [Finset.mem_range] at hj; omega
      have hle : 3 * j ^ 2 + j ≤ n ^ 2 + n := by nlinarith
      have hm0 : ((n : ℤ) - 3 * (j : ℤ)) % 5 = 0 :=
        mod5_rankid1_exp1 hle (by rw [← he]; omega)
      have hm0' : (3 * (j : ℤ) - (n : ℤ)) % 5 = 0 := by omega
      rw [zeta5_zpow_mod (r := 0) hm0, zeta5_zpow_mod (r := 0) hm0', pow_zero, one_zpow, one_zpow]
    · simp
  · refine Finset.sum_congr rfl fun j hj => ?_
    split_ifs with he
    · have hj2 : 2 * j ≤ n := by rw [Finset.mem_Icc] at hj; omega
      have hle : 3 * j ^ 2 ≤ n ^ 2 + n := by nlinarith
      have hm0 : ((n : ℤ) - 3 * (j : ℤ) + 1) % 5 = 0 :=
        mod5_rankid1_exp2 hle (by rw [← he]; omega)
      have hm0' : (3 * (j : ℤ) - (n : ℤ) - 1) % 5 = 0 := by omega
      rw [zeta5_zpow_mod (r := 0) hm0, zeta5_zpow_mod (r := 0) hm0', pow_zero, one_zpow, one_zpow]
    · simp

/-! ### Section 3: Lemma `lem:zR52dis` (`eq:U53R2id` and `eq:U54R2id`) -/

private noncomputable def rankid2Term (z : ℂ) (n : ℕ) : ℂ⟦X⟧ :=
  ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
    C ((-1 : ℂ) ^ j * z ^ j) *
      X ^ ((n * (3 * n + 1) / 2 : ℕ) - j.natAbs ^ 2) * (1 - X ^ (2 * n + 1))

private lemma two_mul_pent_div (n : ℕ) : 2 * (n * (3 * n + 1) / 2) = n * (3 * n + 1) := by
  refine Nat.mul_div_cancel' ?_
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (3 * (k + k) + 1), by ring⟩
  · exact ⟨(2 * k + 1) * (3 * k + 2), by ring⟩

private lemma rankid2_exp_ge_self {n : ℕ} {j : ℤ} (hj : j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ)) :
    n ≤ n * (3 * n + 1) / 2 - j.natAbs ^ 2 := by
  rw [Finset.mem_Icc] at hj
  have hjle : j.natAbs ≤ n := by omega
  have h2 := two_mul_pent_div n
  have hsq : j.natAbs ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hjle 2
  have hle : j.natAbs ^ 2 ≤ n * (3 * n + 1) / 2 := by nlinarith
  have : 2 * n + 2 * j.natAbs ^ 2 ≤ n * (3 * n + 1) := by nlinarith
  omega

private lemma coeff_tsum_rankid2Term (z : ℂ) (k : ℕ) :
    coeff k (∑' n : ℕ, rankid2Term z n) =
      ∑ n ∈ Finset.range (k + 1), coeff k (rankid2Term z n) := by
  have hzero : ∀ {m n : ℕ}, m + 1 ≤ n → coeff m (rankid2Term z n) = 0 := by
    intro m n hn
    rw [rankid2Term, map_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hge := rankid2_exp_ge_self hj
    rw [mul_sub, mul_one, mul_assoc, ← pow_add, map_sub, coeff_C_mul, coeff_C_mul, coeff_X_pow,
      coeff_X_pow, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), mul_zero,
      sub_self]
  have hhas : HasSum (rankid2Term z) (PowerSeries.mk fun m =>
      ∑ n ∈ Finset.range (m + 1), coeff m (rankid2Term z n)) := by
    rw [HasSum, PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
    intro m; simp_rw [map_sum, coeff_mk]
    exact hasSum_sum_of_ne_finset_zero fun n hn => hzero (by rw [Finset.mem_range] at hn; omega)
  rw [hhas.tsum_eq, coeff_mk]

private lemma two_mul_rankid2Term (z : ℂ) (n : ℕ) :
    C (2 : ℂ) * rankid2Term z n =
      ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        C ((-1 : ℂ) ^ j * (z ^ j + z ^ (-j))) *
          X ^ ((n * (3 * n + 1) / 2 : ℕ) - j.natAbs ^ 2) * (1 - X ^ (2 * n + 1)) := by
  have hneg : rankid2Term z n =
      ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        C ((-1 : ℂ) ^ j * z ^ (-j)) *
          X ^ ((n * (3 * n + 1) / 2 : ℕ) - j.natAbs ^ 2) * (1 - X ^ (2 * n + 1)) := by
    rw [rankid2Term]
    refine Finset.sum_bij (fun j _ => -j) (fun j hj => by simp only [Finset.mem_Icc] at hj ⊢; omega)
      (fun _ _ _ _ h => neg_inj.mp h)
      (fun j hj => ⟨-j, by simp only [Finset.mem_Icc] at hj ⊢; omega, neg_neg j⟩) fun j _ => ?_
    have hsign : (-1 : ℂ) ^ (-j) = (-1 : ℂ) ^ j := by
      rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]
    rw [hsign, Int.natAbs_neg, neg_neg]
  calc C (2 : ℂ) * rankid2Term z n = rankid2Term z n + rankid2Term z n := by
        rw [show (C (2 : ℂ) : ℂ⟦X⟧) = 2 by rw [map_ofNat]]; ring
    _ = _ := by
        conv_lhs => arg 1; rw [rankid2Term]
        conv_lhs => arg 2; rw [hneg]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show (-1 : ℂ) ^ j * (z ^ j + z ^ (-j)) =
          (-1 : ℂ) ^ j * z ^ j + (-1 : ℂ) ^ j * z ^ (-j) by ring, map_add]; ring

private lemma dissect_rankid2_eq {r : ℕ} (hr : r < 5) (c : ℂ)
    (h1 : ∀ (n : ℕ) (j : ℤ), j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) →
      ((n * (3 * n + 1) / 2 : ℕ) - j.natAbs ^ 2) % 5 = r →
      zeta5 ^ j + zeta5 ^ (-j) = c)
    (h2 : ∀ (n : ℕ) (j : ℤ), j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) →
      ((n * (3 * n + 1) / 2 : ℕ) - j.natAbs ^ 2 + (2 * n + 1)) % 5 = r →
      zeta5 ^ j + zeta5 ^ (-j) = c) :
    C (2 : ℂ) * PowerSeries.dissect 5 r
        (qPochInfPS (C zeta5 * X) X * qPochInfPS (C zeta5⁻¹ * X) X * JbPS 1 *
          PowerSeries.expand 2 (by decide) (rankGenSeries zeta5)) =
      C c * PowerSeries.dissect 5 r (theta4PS * JbPS 1) := by
  have hz := rankid2_ps zeta5_ne_zero
  have ht := eq_T4EHRid
  change _ = ∑' n : ℕ, rankid2Term zeta5 n at hz
  have ht' : theta4PS * JbPS 1 = ∑' n : ℕ, rankid2Term 1 n := by
    rw [ht]; congr 1; ext n; simp [rankid2Term]
  rw [hz, ht']
  ext m
  simp only [coeff_C_mul, coeff_dissect, coeff_tsum_rankid2Term, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← coeff_C_mul, two_mul_rankid2Term, map_sum, rankid2Term, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [one_zpow, mul_one, mul_sub, mul_assoc, ← pow_add, map_sub, coeff_C_mul, coeff_X_pow]
  split_ifs with he1 he2 he2
  · rw [h1 n j hj (by rw [← he1]; omega)]; ring
  · rw [h1 n j hj (by rw [← he1]; omega)]; ring
  · rw [h2 n j hj (by rw [← he2]; omega)]; ring
  · ring

private lemma mod5_rankid2_three {n : ℕ} {j : ℤ} (hj : j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ))
    (h : ((n * (3 * n + 1) / 2 : ℕ) - j.natAbs ^ 2) % 5 = 3 ∨
         ((n * (3 * n + 1) / 2 : ℕ) - j.natAbs ^ 2 + (2 * n + 1)) % 5 = 3) :
    zeta5 ^ j + zeta5 ^ (-j) = zeta5 ^ 2 + zeta5 ^ 3 := by
  have hle : j.natAbs ^ 2 ≤ n * (3 * n + 1) / 2 := by
    have := rankid2_exp_ge_self hj; omega
  have h2 := two_mul_pent_div n
  have hj_mod : j.natAbs % 5 = 2 ∨ j.natAbs % 5 = 3 := by
    have hn5 : n % 5 < 5 := Nat.mod_lt n (by decide)
    have hj5 : j.natAbs % 5 < 5 := Nat.mod_lt j.natAbs (by decide)
    rcases h with h1 | h2'
    · have heq : (n * (3 * n + 1)) % 5 = (2 * j.natAbs ^ 2 + 1) % 5 := by omega
      have hmn : (n * (3 * n + 1)) % 5 = (n % 5 * (3 * (n % 5) + 1)) % 5 := by
        simp [Nat.add_mod, Nat.mul_mod]
      have hmj : (2 * j.natAbs ^ 2 + 1) % 5 = (2 * (j.natAbs % 5) ^ 2 + 1) % 5 := by
        simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
      rw [hmn, hmj] at heq
      revert heq; generalize n % 5 = a at hn5; generalize j.natAbs % 5 = b at hj5
      interval_cases a <;> interval_cases b <;> decide
    · have heq : (n * (3 * n + 1) + 4 * n + 2) % 5 = (2 * j.natAbs ^ 2 + 1) % 5 := by omega
      have hmn : (n * (3 * n + 1) + 4 * n + 2) % 5 =
          (n % 5 * (3 * (n % 5) + 1) + 4 * (n % 5) + 2) % 5 := by
        simp [Nat.add_mod, Nat.mul_mod]
      have hmj : (2 * j.natAbs ^ 2 + 1) % 5 = (2 * (j.natAbs % 5) ^ 2 + 1) % 5 := by
        simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
      rw [hmn, hmj] at heq
      revert heq; generalize n % 5 = a at hn5; generalize j.natAbs % 5 = b at hj5
      interval_cases a <;> interval_cases b <;> decide
  have hjz : j % 5 = 2 ∨ j % 5 = 3 := by
    rcases Int.natAbs_eq j with heq | heq <;> omega
  rcases hjz with h2z | h3z
  · rw [zeta5_zpow_mod (r := 2) h2z, zeta5_zpow_mod (r := 3) (by omega)]
  · rw [zeta5_zpow_mod (r := 3) h3z, zeta5_zpow_mod (r := 2) (by omega), add_comm]

private lemma mod5_rankid2_four {n : ℕ} {j : ℤ} (hj : j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ))
    (h : ((n * (3 * n + 1) / 2 : ℕ) - j.natAbs ^ 2) % 5 = 4 ∨
         ((n * (3 * n + 1) / 2 : ℕ) - j.natAbs ^ 2 + (2 * n + 1)) % 5 = 4) :
    zeta5 ^ j + zeta5 ^ (-j) = zeta5 + zeta5 ^ 4 := by
  have hle : j.natAbs ^ 2 ≤ n * (3 * n + 1) / 2 := by
    have := rankid2_exp_ge_self hj; omega
  have h2 := two_mul_pent_div n
  have hj_mod : j.natAbs % 5 = 1 ∨ j.natAbs % 5 = 4 := by
    have hn5 : n % 5 < 5 := Nat.mod_lt n (by decide)
    have hj5 : j.natAbs % 5 < 5 := Nat.mod_lt j.natAbs (by decide)
    rcases h with h1 | h2'
    · have heq : (n * (3 * n + 1)) % 5 = (2 * j.natAbs ^ 2 + 3) % 5 := by omega
      have hmn : (n * (3 * n + 1)) % 5 = (n % 5 * (3 * (n % 5) + 1)) % 5 := by
        simp [Nat.add_mod, Nat.mul_mod]
      have hmj : (2 * j.natAbs ^ 2 + 3) % 5 = (2 * (j.natAbs % 5) ^ 2 + 3) % 5 := by
        simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
      rw [hmn, hmj] at heq
      revert heq; generalize n % 5 = a at hn5; generalize j.natAbs % 5 = b at hj5
      interval_cases a <;> interval_cases b <;> decide
    · have heq : (n * (3 * n + 1) + 4 * n + 2) % 5 = (2 * j.natAbs ^ 2 + 3) % 5 := by omega
      have hmn : (n * (3 * n + 1) + 4 * n + 2) % 5 =
          (n % 5 * (3 * (n % 5) + 1) + 4 * (n % 5) + 2) % 5 := by
        simp [Nat.add_mod, Nat.mul_mod]
      have hmj : (2 * j.natAbs ^ 2 + 3) % 5 = (2 * (j.natAbs % 5) ^ 2 + 3) % 5 := by
        simp [Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
      rw [hmn, hmj] at heq
      revert heq; generalize n % 5 = a at hn5; generalize j.natAbs % 5 = b at hj5
      interval_cases a <;> interval_cases b <;> decide
  have hjz : j % 5 = 1 ∨ j % 5 = 4 := by
    rcases Int.natAbs_eq j with heq | heq <;> omega
  rcases hjz with h1z | h4z
  · rw [zeta5_zpow_mod (r := 1) h1z, zeta5_zpow_mod (r := 4) (by omega), pow_one]
  · rw [zeta5_zpow_mod (r := 4) h4z, zeta5_zpow_mod (r := 1) (by omega), pow_one, add_comm]

/-- First identity of Lemma `lem:zR52dis` (Eq. `(eq:U53R2id)`):
$$U_{5,3}\big((\zeta_5 X)_\infty (\zeta_5^{-1} X)_\infty J_1 R(\zeta_5; X^2)\big)
  = (\zeta_5^2 + \zeta_5^3) \frac{J_5 J_{5,1} J_{10,3}}{J_{5,2}}.$$ -/
theorem eq_U53R2id :
    PowerSeries.dissect 5 3
      (qPochInfPS (C zeta5 * X) X * qPochInfPS (C zeta5⁻¹ * X) X * JbPS 1 *
        PowerSeries.expand 2 (by decide) (rankGenSeries zeta5)) =
      C (zeta5 ^ 2 + zeta5 ^ 3) * JbPS 5 * JbaPS 5 1 * JbaPS 10 3 * invOfUnit (JbaPS 5 2) 1 := by
  have h := dissect_rankid2_eq (r := 3) (by decide) (zeta5 ^ 2 + zeta5 ^ 3)
    (fun _ _ hj hm => mod5_rankid2_three hj (Or.inl hm))
    (fun _ _ hj hm => mod5_rankid2_three hj (Or.inr hm))
  rw [eq_sift2] at h
  have hmul := congrArg (C (2 : ℂ)⁻¹ * ·) h
  have h2 : C (2 : ℂ)⁻¹ * C (2 : ℂ) = (1 : ℂ⟦X⟧) := by rw [← map_mul]; norm_num
  linear_combination hmul -
    (PowerSeries.dissect 5 3 (qPochInfPS (C zeta5 * X) X * qPochInfPS (C zeta5⁻¹ * X) X *
      JbPS 1 * PowerSeries.expand 2 (by decide) (rankGenSeries zeta5)) -
      C (zeta5 ^ 2 + zeta5 ^ 3) * JbPS 5 * JbaPS 5 1 * JbaPS 10 3 * invOfUnit (JbaPS 5 2) 1) * h2

/-- Second identity of Lemma `lem:zR52dis` (Eq. `(eq:U54R2id)`):
$$U_{5,4}\big((\zeta_5 X)_\infty (\zeta_5^{-1} X)_\infty J_1 R(\zeta_5; X^2)\big)
  = (\zeta_5 + \zeta_5^4) \frac{J_5 J_{5,2} J_{10,1}}{J_{5,1}}.$$ -/
theorem eq_U54R2id :
    PowerSeries.dissect 5 4
      (qPochInfPS (C zeta5 * X) X * qPochInfPS (C zeta5⁻¹ * X) X * JbPS 1 *
        PowerSeries.expand 2 (by decide) (rankGenSeries zeta5)) =
      C (zeta5 + zeta5 ^ 4) * JbPS 5 * JbaPS 5 2 * JbaPS 10 1 * invOfUnit (JbaPS 5 1) 1 := by
  have h := dissect_rankid2_eq (r := 4) (by decide) (zeta5 + zeta5 ^ 4)
    (fun _ _ hj hm => mod5_rankid2_four hj (Or.inl hm))
    (fun _ _ hj hm => mod5_rankid2_four hj (Or.inr hm))
  rw [eq_sift3] at h
  have hmul := congrArg (C (2 : ℂ)⁻¹ * ·) h
  have h2 : C (2 : ℂ)⁻¹ * C (2 : ℂ) = (1 : ℂ⟦X⟧) := by rw [← map_mul]; norm_num
  linear_combination hmul -
    (PowerSeries.dissect 5 4 (qPochInfPS (C zeta5 * X) X * qPochInfPS (C zeta5⁻¹ * X) X *
      JbPS 1 * PowerSeries.expand 2 (by decide) (rankGenSeries zeta5)) -
      C (zeta5 + zeta5 ^ 4) * JbPS 5 * JbaPS 5 2 * JbaPS 10 1 * invOfUnit (JbaPS 5 1) 1) * h2

/-! ### Section 4: Linear system Eqs. `(eq:EQ1)`–`(eq:EQ3)` and elimination -/

private lemma dissect_theta5_mul {r : ℕ} (hr0 : 0 < r) (hr5 : r < 5) (F : ℂ⟦X⟧) :
    PowerSeries.dissect 5 r
        (qPochInfPS (C zeta5 * X) X * qPochInfPS (C zeta5⁻¹ * X) X * JbPS 1 * F) =
      C (zeta5 ^ 2 + zeta5 ^ 3) * JbaPS 5 1 * PowerSeries.dissect 5 (r - 1) F +
        JbaPS 5 2 * PowerSeries.dissect 5 r F := by
  have h5 : (5 : ℕ) ≠ 0 := NeZero.ne 5
  have h10 : JbaPS 25 10 = PowerSeries.expand 5 h5 (JbaPS 5 2) := by
    simpa using (expand_JbaPS (k := 5) (b := 5) (a := 2) h5 h5).symm
  have h51 : JbaPS 25 5 = PowerSeries.expand 5 h5 (JbaPS 5 1) := by
    simpa using (expand_JbaPS (k := 5) (b := 5) (a := 1) h5 h5).symm
  rw [eq_5diss1, zeta5_inv_sq_eq, h10, h51, add_mul, dissect_add,
    dissect_expand_mul h5 hr5,
    show C (zeta5 ^ 2 + zeta5 ^ 3) * X * PowerSeries.expand 5 h5 (JbaPS 5 1) * F =
      C (zeta5 ^ 2 + zeta5 ^ 3) * (X * (PowerSeries.expand 5 h5 (JbaPS 5 1) * F)) by ring,
    dissect_C_mul, dissect_X_mul hr0, dissect_expand_mul h5 (by omega)]
  ring

/-- First linear equation Eq. `(eq:EQ1)` for the $5$-dissection of $R(\zeta_5; X^2)$:
$$(\zeta_5^2 + \zeta_5^3) J_{10,2} R_2(X) + J_{10,4} R_4(X) = -J_{10}^2.$$ -/
theorem eq_EQ1 :
    C (zeta5 ^ 2 + zeta5 ^ 3) * JbaPS 10 2 * R5q2 2 + JbaPS 10 4 * R5q2 4 = -(JbPS 10 ^ 2) := by
  have h := lemma_zR5dis
  rw [dissect_theta5_mul (by decide) (by decide)] at h
  have h' : C (zeta5 ^ 2 + zeta5 ^ 3) * JbaPS 5 1 * R5q 1 + JbaPS 5 2 * R5q 2 = -(JbPS 5 ^ 2) := h
  have he := congrArg (PowerSeries.expand 2 (by decide)) h'
  rw [map_add, map_neg, map_mul, map_mul, map_mul, map_pow, expand_C,
    expand_JbaPS (by decide : (2 : ℕ) ≠ 0) (by decide : (5 : ℕ) ≠ 0),
    expand_JbaPS (by decide : (2 : ℕ) ≠ 0) (by decide : (5 : ℕ) ≠ 0),
    expand_JbPS (by decide : (2 : ℕ) ≠ 0) (by decide : (5 : ℕ) ≠ 0),
    expand_two_R5q_one, expand_two_R5q_two] at he
  exact he

/-- Second linear equation Eq. `(eq:EQ2)` for the $5$-dissection of $R(\zeta_5; X^2)$:
$$(\zeta_5^2 + \zeta_5^3) J_{5,1} R_2(X) + J_{5,2} R_3(X)
  = (\zeta_5^2 + \zeta_5^3) \frac{J_{5,1} J_5 J_{10,3}}{J_{5,2}}.$$ -/
theorem eq_EQ2 :
    C (zeta5 ^ 2 + zeta5 ^ 3) * JbaPS 5 1 * R5q2 2 + JbaPS 5 2 * R5q2 3 =
      C (zeta5 ^ 2 + zeta5 ^ 3) * JbaPS 5 1 * JbPS 5 * JbaPS 10 3 * invOfUnit (JbaPS 5 2) 1 := by
  have h := eq_U53R2id
  rw [dissect_theta5_mul (by decide) (by decide)] at h
  simpa only [R5q2_def] using h.trans (by ring)

/-- Third linear equation Eq. `(eq:EQ3)` for the $5$-dissection of $R(\zeta_5; X^2)$:
$$(\zeta_5^2 + \zeta_5^3) J_{5,1} R_3(X) + J_{5,2} R_4(X)
  = (\zeta_5 + \zeta_5^4) \frac{J_{5,2} J_5 J_{10,1}}{J_{5,1}}.$$ -/
theorem eq_EQ3 :
    C (zeta5 ^ 2 + zeta5 ^ 3) * JbaPS 5 1 * R5q2 3 + JbaPS 5 2 * R5q2 4 =
      C (zeta5 + zeta5 ^ 4) * JbaPS 5 2 * JbPS 5 * JbaPS 10 1 * invOfUnit (JbaPS 5 1) 1 := by
  have h := eq_U54R2id
  rw [dissect_theta5_mul (by decide) (by decide)] at h
  simpa only [R5q2_def] using h.trans (by ring)

/-- Elimination formula Eq. `(eq:EQNSOL3)` expressing $R_3(X)$ as a rational combination of
$J_5, J_{10}, J_{5,1}, J_{5,2}, J_{10,1}, J_{10,2}, J_{10,3}, J_{10,4}$ divided by
`dysonMod5Det`. -/
theorem eq_EQNSOL3 :
    R5q2 3 =
      invOfUnit dysonMod5Det 1 *
        (JbPS 5 * JbaPS 5 1 ^ 3 * JbaPS 10 2 * JbaPS 10 3 * JbaPS 10 4 -
          2 * JbPS 5 * JbaPS 5 1 ^ 2 * JbaPS 5 2 * JbaPS 10 1 * JbaPS 10 4 ^ 2 +
          JbPS 5 * JbaPS 5 2 ^ 3 * JbaPS 10 1 * JbaPS 10 2 * JbaPS 10 4 +
          JbPS 10 ^ 2 * JbaPS 5 1 ^ 3 * JbaPS 5 2 * JbaPS 10 4 -
          JbPS 10 ^ 2 * JbaPS 5 1 * JbaPS 5 2 ^ 3 * JbaPS 10 2 -
          JbaPS 5 2 *
            (JbPS 5 * JbaPS 5 1 ^ 2 * JbaPS 10 1 * JbaPS 10 4 ^ 2 +
              JbPS 5 * JbaPS 5 1 * JbaPS 5 2 * JbaPS 10 2 ^ 2 * JbaPS 10 3 -
              JbPS 5 * JbaPS 5 2 ^ 2 * JbaPS 10 1 * JbaPS 10 2 * JbaPS 10 4 -
              JbPS 10 ^ 2 * JbaPS 5 1 ^ 3 * JbaPS 10 4) *
            C (zeta5 ^ 2 + zeta5 ^ 3)) := by
  rw [mul_comm (invOfUnit dysonMod5Det 1),
    PowerSeries.eq_mul_invOfUnit_iff constantCoeff_dysonMod5Det]
  set α : ℂ⟦X⟧ := C (zeta5 ^ 2 + zeta5 ^ 3)
  set β : ℂ⟦X⟧ := C (zeta5 + zeta5 ^ 4)
  set a := JbaPS 5 1
  set b := JbaPS 5 2
  set J5 := JbPS 5
  set J10 := JbPS 10
  set c1 := JbaPS 10 1
  set c2 := JbaPS 10 2
  set c3 := JbaPS 10 3
  set c4 := JbaPS 10 4
  have hα2 : α ^ 2 = 1 - α := by
    rw [show α ^ 2 = C ((zeta5 ^ 2 + zeta5 ^ 3) ^ 2) by simp [α], zeta5_sq_add_cube_sq, map_sub,
      map_one]
  have hβ : β = -1 - α := by
    rw [show β = C (zeta5 + zeta5 ^ 4) from rfl, zeta5_add_four_eq]
    simp only [α, map_neg, map_add, map_one]; ring
  have h1 := eq_EQ1
  have h2 : α * a * b * R5q2 2 + b ^ 2 * R5q2 3 = α * a * J5 * c3 := by
    have hb : b * invOfUnit b 1 = 1 :=
      PowerSeries.mul_invOfUnit b 1 (constantCoeff_JbaPS (by decide) (by decide))
    have h2' := congrArg (b * ·) eq_EQ2
    linear_combination h2' + (α * a * J5 * c3) * hb
  have h3 : α * a ^ 2 * R5q2 3 + a * b * R5q2 4 = β * b * J5 * c1 := by
    have ha : a * invOfUnit a 1 = 1 :=
      PowerSeries.mul_invOfUnit a 1 (constantCoeff_JbaPS (by decide) (by decide))
    have h3' := congrArg (a * ·) eq_EQ3
    linear_combination h3' + (β * b * J5 * c1) * ha
  have helim : (α * a ^ 2 * c4 + b ^ 2 * c2) * R5q2 3 =
      a * b * J10 ^ 2 + α * a * J5 * c2 * c3 + β * b * J5 * c1 * c4 := by
    linear_combination -(a * b) * h1 + c2 * h2 + c4 * h3
  rw [dysonMod5Det_def]
  linear_combination ((1 + α) * a ^ 2 * c4 - b ^ 2 * c2) * helim -
    (a ^ 4 * c4 ^ 2 * R5q2 3 - J5 * a ^ 3 * c2 * c3 * c4 +
      J5 * a ^ 2 * b * c1 * c4 ^ 2) * hα2 +
    (J5 * a ^ 2 * b * c1 * c4 ^ 2 * (1 + α) - J5 * b ^ 3 * c1 * c2 * c4) * hβ

/-- Eq. `(eq:DRC5b)`: $R_3(X) = U_{5,3}(R(\zeta_5; X^2)) = 0$. -/
theorem eq_DRC5b : R5q2 3 = 0 := by
  rw [eq_EQNSOL3]
  have h14 := JbaPS_ten_one_mul_four
  have h23 := JbaPS_ten_two_mul_three
  have hnum :
      JbPS 5 * JbaPS 5 1 ^ 3 * JbaPS 10 2 * JbaPS 10 3 * JbaPS 10 4 -
        2 * JbPS 5 * JbaPS 5 1 ^ 2 * JbaPS 5 2 * JbaPS 10 1 * JbaPS 10 4 ^ 2 +
        JbPS 5 * JbaPS 5 2 ^ 3 * JbaPS 10 1 * JbaPS 10 2 * JbaPS 10 4 +
        JbPS 10 ^ 2 * JbaPS 5 1 ^ 3 * JbaPS 5 2 * JbaPS 10 4 -
        JbPS 10 ^ 2 * JbaPS 5 1 * JbaPS 5 2 ^ 3 * JbaPS 10 2 -
        JbaPS 5 2 *
          (JbPS 5 * JbaPS 5 1 ^ 2 * JbaPS 10 1 * JbaPS 10 4 ^ 2 +
            JbPS 5 * JbaPS 5 1 * JbaPS 5 2 * JbaPS 10 2 ^ 2 * JbaPS 10 3 -
            JbPS 5 * JbaPS 5 2 ^ 2 * JbaPS 10 1 * JbaPS 10 2 * JbaPS 10 4 -
            JbPS 10 ^ 2 * JbaPS 5 1 ^ 3 * JbaPS 10 4) *
          C (zeta5 ^ 2 + zeta5 ^ 3) = 0 := by
    linear_combination
      (JbaPS 5 1 ^ 3 * JbaPS 10 4 -
        JbaPS 5 1 * JbaPS 5 2 ^ 2 * JbaPS 10 2 * C (zeta5 ^ 2 + zeta5 ^ 3)) * h23 +
      (-2 * JbaPS 5 1 ^ 2 * JbaPS 5 2 * JbaPS 10 4 + JbaPS 5 2 ^ 3 * JbaPS 10 2 -
        JbaPS 5 1 ^ 2 * JbaPS 5 2 * JbaPS 10 4 * C (zeta5 ^ 2 + zeta5 ^ 3) +
        JbaPS 5 2 ^ 3 * JbaPS 10 2 * C (zeta5 ^ 2 + zeta5 ^ 3)) * h14
  rw [hnum, mul_zero]

/-- Eq. `(eq:DRC5a)`: $U_{5,4}(R(\zeta_5; X)) = 0$. -/
theorem eq_DRC5a : R5q 4 = 0 := by
  rw [R5q_def, dissect_five_four_iff_expand_two]
  exact eq_DRC5b

/-! ### Section 5: Dyson's mod-5 rank conjecture and Ramanujan's congruence -/

private lemma rankCountMod_eq_emod (r : ℤ) (t n : ℕ) (ht : 0 < t) :
    rankCountMod r t n = rankCountMod ((r % (t : ℤ)).toNat : ℤ) t n := by
  rw [rankCountMod_def, rankCountMod_def]
  congr 1; ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [Int.toNat_of_nonneg (Int.emod_nonneg r (by omega))]
  exact ⟨fun h => h.trans (Int.mod_modEq r (t : ℤ)).symm,
    fun h => h.trans (Int.mod_modEq r (t : ℤ))⟩

/-- Dyson's mod-5 rank conjecture (Eq. `(eq:Dysonconj5)`): for every `n : ℕ` and `r : ℤ`,
$5 N(r, 5, 5n + 4) = p(5n + 4)$. -/
theorem dyson_rank_conjecture_mod5 (n : ℕ) (r : ℤ) :
    5 * rankCountMod r 5 (5 * n + 4) = Fintype.card (Nat.Partition (5 * n + 4)) := by
  rw [rankCountMod_eq_emod r 5 (5 * n + 4) (by decide)]
  have hlt : (r % (5 : ℤ)).toNat < 5 := by
    have := Int.emod_nonneg r (by decide : (5 : ℤ) ≠ 0)
    have := Int.emod_lt_of_pos r (by decide : (0 : ℤ) < 5)
    omega
  exact (dysonMod5_of_dissect_eq_zero eq_DRC5a n _ hlt).2

/-- Equal-distribution form of Dyson's mod-5 rank conjecture:
$N(r_1, 5, 5n + 4) = N(r_2, 5, 5n + 4)$ for all `r₁ r₂ : ℤ`. -/
theorem dyson_rank_conjecture_mod5_eq (n : ℕ) (r₁ r₂ : ℤ) :
    rankCountMod r₁ 5 (5 * n + 4) = rankCountMod r₂ 5 (5 * n + 4) := by
  have h1 := dyson_rank_conjecture_mod5 n r₁
  have h2 := dyson_rank_conjecture_mod5 n r₂
  omega

/-- Ramanujan's mod-5 partition congruence (Eq. `(eq:ramcong5)`):
$5 \mid p(5n + 4)$ for every `n : ℕ`. -/
theorem ramanujan_congruence_mod5 (n : ℕ) :
    5 ∣ Fintype.card (Nat.Partition (5 * n + 4)) :=
  ⟨rankCountMod 0 5 (5 * n + 4), (dyson_rank_conjecture_mod5 n 0).symm⟩

/-! ### Section 6: Product forms Eqs. `(eq:R2+4prodforms)` and `(eq:R124dis5)` -/

/-- First product form of Eq. `(eq:R2+4prodforms)`:
$R_2(X) = U_{5,2}(R(\zeta_5; X^2)) = J_{10}^2 / J_{10,2}$. -/
theorem eq_R2_q2_prodform : R5q2 2 = JbPS 10 ^ 2 * invOfUnit (JbaPS 10 2) 1 := by
  rw [PowerSeries.eq_mul_invOfUnit_iff (constantCoeff_JbaPS (by decide) (by decide))]
  have h2 := eq_EQ2
  rw [eq_DRC5b, mul_zero, add_zero] at h2
  have hα : C (zeta5 ^ 2 + zeta5 ^ 3) * C (-(zeta5 + zeta5 ^ 4)) = (1 : ℂ⟦X⟧) := by
    rw [← map_mul, mul_neg, zeta5_prod_eq_neg_one, neg_neg, map_one]
  have ha : JbaPS 5 1 * invOfUnit (JbaPS 5 1) 1 = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (constantCoeff_JbaPS (by decide) (by decide))
  have hb : JbaPS 5 2 * invOfUnit (JbaPS 5 2) 1 = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (constantCoeff_JbaPS (by decide) (by decide))
  have h23 := JbaPS_ten_two_mul_three
  have hR2 : R5q2 2 = JbPS 5 * JbaPS 10 3 * invOfUnit (JbaPS 5 2) 1 := by
    have hc := congrArg (C (-(zeta5 + zeta5 ^ 4)) * invOfUnit (JbaPS 5 1) 1 * ·) h2
    linear_combination hc -
      (R5q2 2 - JbPS 5 * JbaPS 10 3 * invOfUnit (JbaPS 5 2) 1) *
        (JbaPS 5 1 * invOfUnit (JbaPS 5 1) 1 * hα + ha)
  rw [hR2]
  linear_combination invOfUnit (JbaPS 5 2) 1 * h23 + JbPS 10 ^ 2 * hb

/-- Second product form of Eq. `(eq:R2+4prodforms)`:
$R_4(X) = U_{5,4}(R(\zeta_5; X^2)) = -(1 + \zeta_5^2 + \zeta_5^3) J_{10}^2 / J_{10,4}$. -/
theorem eq_R4_q2_prodform :
    R5q2 4 = C (-(1 + zeta5 ^ 2 + zeta5 ^ 3)) * JbPS 10 ^ 2 * invOfUnit (JbaPS 10 4) 1 := by
  rw [PowerSeries.eq_mul_invOfUnit_iff (constantCoeff_JbaPS (by decide) (by decide))]
  have h3 := eq_EQ3
  rw [eq_DRC5b, mul_zero, zero_add, zeta5_add_four_eq] at h3
  have ha : JbaPS 5 1 * invOfUnit (JbaPS 5 1) 1 = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (constantCoeff_JbaPS (by decide) (by decide))
  have hb : JbaPS 5 2 * invOfUnit (JbaPS 5 2) 1 = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (constantCoeff_JbaPS (by decide) (by decide))
  have h14 := JbaPS_ten_one_mul_four
  have hR4 : R5q2 4 =
      C (-(1 + zeta5 ^ 2 + zeta5 ^ 3)) * JbPS 5 * JbaPS 10 1 * invOfUnit (JbaPS 5 1) 1 := by
    have hc := congrArg (invOfUnit (JbaPS 5 2) 1 * ·) h3
    linear_combination hc -
      (R5q2 4 - C (-(1 + zeta5 ^ 2 + zeta5 ^ 3)) * JbPS 5 * JbaPS 10 1 *
        invOfUnit (JbaPS 5 1) 1) * hb
  rw [hR4]
  linear_combination C (-(1 + zeta5 ^ 2 + zeta5 ^ 3)) * invOfUnit (JbaPS 5 1) 1 * h14 +
    C (-(1 + zeta5 ^ 2 + zeta5 ^ 3)) * JbPS 10 ^ 2 * ha

/-- First product form of Eq. `(eq:R124dis5)`:
$U_{5,1}(R(\zeta_5; X)) = J_5^2 / J_{5,1}$. -/
theorem eq_R1_q_prodform : R5q 1 = JbPS 5 ^ 2 * invOfUnit (JbaPS 5 1) 1 := by
  apply expand_two_injective
  rw [expand_two_R5q_one, eq_R2_q2_prodform, map_mul, map_pow,
    expand_JbPS (by decide : (2 : ℕ) ≠ 0) (by decide : (5 : ℕ) ≠ 0),
    PowerSeries.expand_invOfUnit (by decide : (2 : ℕ) ≠ 0)
      (constantCoeff_JbaPS (by decide) (by decide)),
    expand_JbaPS (by decide : (2 : ℕ) ≠ 0) (by decide : (5 : ℕ) ≠ 0)]

/-- Second product form of Eq. `(eq:R124dis5)`:
$U_{5,2}(R(\zeta_5; X)) = (\zeta_5 + \zeta_5^{-1}) J_5^2 / J_{5,2}$. -/
theorem eq_R2_q_prodform :
    R5q 2 = C (zeta5 + zeta5⁻¹) * JbPS 5 ^ 2 * invOfUnit (JbaPS 5 2) 1 := by
  apply expand_two_injective
  rw [expand_two_R5q_two, eq_R4_q2_prodform, map_mul, map_mul, map_pow, expand_C,
    expand_JbPS (by decide : (2 : ℕ) ≠ 0) (by decide : (5 : ℕ) ≠ 0),
    PowerSeries.expand_invOfUnit (by decide : (2 : ℕ) ≠ 0)
      (constantCoeff_JbaPS (by decide) (by decide)),
    expand_JbaPS (by decide : (2 : ℕ) ≠ 0) (by decide : (5 : ℕ) ≠ 0),
    zeta5_inv_eq, zeta5_add_four_eq]

end

end Papers.arxiv_2012_06676
