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
public import Papers.arxiv_2012_06676.AppellLerchBasic
public import Papers.arxiv_2012_06676.RankLambert

import PaperLib.Analysis.QCalculus.QGauss
import TauCeti.Analysis.Normed.Ring.InfiniteProd
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Appell–Lerch Identities for the Dyson Rank Generating Function

This module establishes the cubic-base Appell–Lerch sum identities relating the universal mock
theta function $g(z, q)$ and the bilateral Dyson rank Lambert series to Hickerson–Mortenson
Appell–Lerch sums in base $q^3$, together with Garvan's six-term Appell–Lerch identity from
*"A new approach to the Dyson rank conjectures"* (`arXiv:2012.06676`). All proofs use standard
Lean axioms only.

## Main results

* `lemma_jzqm`: six-term Appell–Lerch and Jacobi theta identity connecting base $q$ and base $q^3$.
* `lambert_eq_appellM_combo`: expression of the normalized bilateral Dyson rank Lambert series as
  $1 - z^{-1} m(z^{-3} q, q^3, z^2) - m(z^{-3} q^2, q^3, z^2)$.
* `hmG_eq_appellM_combo`: expression of the universal mock theta function $g(z, q)$ as
  $-z^{-2} m(z^{-3} q, q^3, z^2) - z^{-1} m(z^{-3} q^2, q^3, z^2)$.
-/

namespace Papers.arxiv_2012_06676

open scoped BigOperators

public section

/-! ### Private base-`q` to base-`q ^ 3` theta splitting and Weierstrass specialization -/

private lemma norm_pow_three_lt_one {q : ℂ} (hq1 : ‖q‖ < 1) : ‖q ^ 3‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq1 three_ne_zero

private lemma zpow_three_mul (q : ℂ) (n : ℤ) : q ^ (3 * n) = (q ^ 3) ^ n := by
  rw [show (3 : ℤ) * n = ((3 : ℕ) : ℤ) * n by norm_num, zpow_mul, zpow_natCast]

private lemma zpow_two_mul (q : ℂ) (n : ℤ) : q ^ (2 * n) = (q ^ 2) ^ n := by
  rw [show (2 : ℤ) * n = ((2 : ℕ) : ℤ) * n by norm_num, zpow_mul, zpow_natCast]

private lemma qPochhammerInf_self_eq_tprod {q : ℂ} (hq1 : ‖q‖ < 1) :
    TauCeti.qPochhammerInf q q = ∏' n : ℕ, (1 - q ^ (n + 1)) := by
  have h := TauCeti.tprod_one_sub_pow_mul_eq hq1 (1 : ℂ)
  simp only [mul_one, TauCeti.qPochhammerInf_def] at h ⊢
  exact h.symm

private lemma jTheta_q_cube {q : ℂ} (hq1 : ‖q‖ < 1) :
    jTheta q (q ^ 3) = TauCeti.qPochhammerInf q q := by
  rw [jTheta_def, qPochhammerInf_self_eq_tprod (norm_pow_three_lt_one hq1),
    qPochhammerInf_self_eq_tprod hq1, mul_comm, TauCeti.qTheta_pow_three_self_mul hq1]

private lemma jTheta_q_cube_ne_zero {q : ℂ} (hq1 : ‖q‖ < 1) : jTheta q (q ^ 3) ≠ 0 := by
  rw [jTheta_q_cube hq1]
  exact TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq1 hq1

private lemma qTheta_eq_qTheta_pow_three_mul {q w : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (hw : w ≠ 0) :
    TauCeti.qTheta q w =
      TauCeti.qTheta (q ^ 3) w * TauCeti.qTheta (q ^ 3) (q * w) *
        TauCeti.qTheta (q ^ 3) (q ^ 2 * w) := by
  have hq3 : ‖q ^ 3‖ < 1 := norm_pow_three_lt_one hq1
  rw [TauCeti.qTheta_eq_qPochhammerInf_mul hq1,
    TauCeti.qTheta_eq_qPochhammerInf_mul hq3,
    TauCeti.qTheta_eq_qPochhammerInf_mul hq3,
    TauCeti.qTheta_eq_qPochhammerInf_mul hq3,
    QCalculus.qPochhammerInf_eq_mul_cube w hq1,
    QCalculus.qPochhammerInf_eq_mul_cube (q * w⁻¹) hq1]
  have h1 : w * q = q * w := by ring
  have h2 : w * q ^ 2 = q ^ 2 * w := by ring
  have h3 : q * w⁻¹ = q ^ 3 * (q ^ 2 * w)⁻¹ := by field_simp [hq0, hw]
  have h4 : q * w⁻¹ * q = q ^ 3 * (q * w)⁻¹ := by field_simp [hq0, hw]
  have h5 : q * w⁻¹ * q ^ 2 = q ^ 3 * w⁻¹ := by field_simp [hq0, hw]
  rw [h1, h2, h5, h4, ← h3]
  ring

private lemma jTheta_mul_cube_qPochhammerInf {q w : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (hw : w ≠ 0) :
    (TauCeti.qPochhammerInf (q ^ 3) (q ^ 3)) ^ 3 * jTheta w q =
      jTheta q (q ^ 3) * jTheta w (q ^ 3) * jTheta (q * w) (q ^ 3) *
        jTheta (q ^ 2 * w) (q ^ 3) := by
  rw [jTheta_q_cube hq1, jTheta_def, jTheta_def, jTheta_def, jTheta_def,
    qTheta_eq_qTheta_pow_three_mul hq0 hq1 hw]
  ring

private lemma jTheta_cube_factors_ne_zero {q w : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (hw : w ≠ 0) (hjw : jTheta w q ≠ 0) :
    jTheta w (q ^ 3) ≠ 0 ∧ jTheta (q * w) (q ^ 3) ≠ 0 ∧ jTheta (q ^ 2 * w) (q ^ 3) ≠ 0 := by
  have hprod :
      jTheta q (q ^ 3) * jTheta w (q ^ 3) * jTheta (q * w) (q ^ 3) *
        jTheta (q ^ 2 * w) (q ^ 3) ≠ 0 := by
    rw [← jTheta_mul_cube_qPochhammerInf hq0 hq1 hw]
    exact mul_ne_zero
      (pow_ne_zero 3 (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one
        (norm_pow_three_lt_one hq1) (norm_pow_three_lt_one hq1))) hjw
  have h1 := left_ne_zero_of_mul hprod
  have h2 := left_ne_zero_of_mul h1
  exact ⟨right_ne_zero_of_mul h2, right_ne_zero_of_mul h1, right_ne_zero_of_mul hprod⟩

private lemma jTheta_q_mul_inv_cube {q w : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hw : w ≠ 0) :
    jTheta (q * w⁻¹) (q ^ 3) = jTheta (q ^ 2 * w) (q ^ 3) := by
  have harg : q * w⁻¹ = q ^ 3 * (q ^ 2 * w)⁻¹ := by field_simp [hq0, hw]
  rw [harg]
  exact jTheta_mul_inv (norm_pow_three_lt_one hq1) (pow_ne_zero 3 hq0)
    (mul_ne_zero (pow_ne_zero 2 hq0) hw)

private lemma jTheta_q2_mul_inv_cube {q w : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hw : w ≠ 0) :
    jTheta (q ^ 2 * w⁻¹) (q ^ 3) = jTheta (q * w) (q ^ 3) := by
  have harg : q ^ 2 * w⁻¹ = q ^ 3 * (q * w)⁻¹ := by field_simp [hq0, hw]
  rw [harg]
  exact jTheta_mul_inv (norm_pow_three_lt_one hq1) (pow_ne_zero 3 hq0) (mul_ne_zero hq0 hw)

private lemma jTheta_q3_mul {q w : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hw : w ≠ 0) :
    jTheta (q ^ 3 * w) (q ^ 3) = -w⁻¹ * jTheta w (q ^ 3) := by
  simpa [zpow_one, zpow_neg_one] using
    jTheta_zpow_mul (norm_pow_three_lt_one hq1) (pow_ne_zero 3 hq0) hw 1

private lemma jTheta_q2_cube {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    jTheta (q ^ 2) (q ^ 3) = jTheta q (q ^ 3) := by
  have harg : q ^ 2 = q ^ 3 * q⁻¹ := by field_simp [hq0]
  rw [harg]
  exact jTheta_mul_inv (norm_pow_three_lt_one hq1) (pow_ne_zero 3 hq0) hq0

private lemma weierstrass_q3_combo {z q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hz0 : z ≠ 0) :
    z * jTheta z (q ^ 3) * jTheta (q ^ 2 * z) (q ^ 3) * jTheta (q ^ 2 * z ^ 2) (q ^ 3) +
        jTheta z (q ^ 3) * jTheta (q * z) (q ^ 3) * jTheta (q * z ^ 2) (q ^ 3) -
      jTheta (q * z) (q ^ 3) * jTheta (q ^ 2 * z) (q ^ 3) * jTheta (z ^ 2) (q ^ 3) = 0 := by
  have hq3 : ‖q ^ 3‖ < 1 := norm_pow_three_lt_one hq1
  have hW := weierstrass_three_term (a := q) (b := q ^ 2 * z) (c := q * z) (d := z) (q := q ^ 3)
    hq3 hq0 (mul_ne_zero (pow_ne_zero 2 hq0) hz0) (mul_ne_zero hq0 hz0) hz0
  have hbc : q ^ 2 * z * (q * z)⁻¹ = q := by field_simp [hq0, hz0]
  have hdc : z * (q * z)⁻¹ = q⁻¹ := by field_simp [hq0, hz0]
  have hdb : z * (q ^ 2 * z)⁻¹ = (q ^ 2)⁻¹ := by field_simp [hq0, hz0]
  have habc : q * (q ^ 2 * z) * (q * z) = q ^ 3 * (q * z ^ 2) := by ring
  have hacd : q * (q * z) * z = q ^ 2 * z ^ 2 := by ring
  have habd : q * (q ^ 2 * z) * z = q ^ 3 * z ^ 2 := by ring
  have hab : q * (q ^ 2 * z) = q ^ 3 * z := by ring
  have hac : q * (q * z) = q ^ 2 * z := by ring
  rw [hbc, hdc, hdb, habc, hacd, habd, hab, hac,
    jTheta_q3_mul hq0 hq1 (mul_ne_zero hq0 (pow_ne_zero 2 hz0)),
    jTheta_q3_mul hq0 hq1 hz0,
    jTheta_q3_mul hq0 hq1 (pow_ne_zero 2 hz0),
    jTheta_inv hq0, jTheta_inv (pow_ne_zero 2 hq0), jTheta_q2_cube hq0 hq1] at hW
  set jq := jTheta q (q ^ 3)
  set jz := jTheta z (q ^ 3)
  set jqz := jTheta (q * z) (q ^ 3)
  set jq2z := jTheta (q ^ 2 * z) (q ^ 3)
  set jz2 := jTheta (z ^ 2) (q ^ 3)
  set jqz2 := jTheta (q * z ^ 2) (q ^ 3)
  set jq2z2 := jTheta (q ^ 2 * z ^ 2) (q ^ 3)
  have hfac : (-q⁻¹ * (z ^ 2)⁻¹ * jq) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hq0))
      (inv_ne_zero (pow_ne_zero 2 hz0))) (jTheta_q_cube_ne_zero hq1)
  apply mul_left_cancel₀ hfac
  rw [mul_zero]
  have hW' :
      (-q⁻¹ * (z ^ 2)⁻¹ * jq) *
          (z * jz * jq2z * jq2z2 + jz * jqz * jqz2 - jqz * jq2z * jz2) =
        jz * jq * (-(q * z ^ 2)⁻¹ * jqz2) * jqz -
          jq2z * (-q⁻¹ * jq) * jq2z2 * (-z⁻¹ * jz) +
          q * jqz * (-(z ^ 2)⁻¹ * jz2) * jq2z * (-(q ^ 2)⁻¹ * jq) := by
    field_simp [hq0, hz0]
    ring
  rw [hW', hW]

private lemma weierstrass_q3_div_eq_zero {z q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hz0 : z ≠ 0)
    (hjz : jTheta z (q ^ 3) ≠ 0) (hjqz : jTheta (q * z) (q ^ 3) ≠ 0)
    (hjq2z : jTheta (q ^ 2 * z) (q ^ 3) ≠ 0) :
    z * jTheta (q ^ 2 * z ^ 2) (q ^ 3) / jTheta (q * z) (q ^ 3) +
      jTheta (q * z ^ 2) (q ^ 3) / jTheta (q ^ 2 * z) (q ^ 3) -
      jTheta (z ^ 2) (q ^ 3) / jTheta z (q ^ 3) = 0 := by
  have hW := weierstrass_q3_combo hq0 hq1 hz0
  set jz := jTheta z (q ^ 3)
  set jqz := jTheta (q * z) (q ^ 3)
  set jq2z := jTheta (q ^ 2 * z) (q ^ 3)
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hjz hjqz) hjq2z)
  rw [mul_zero, mul_sub, mul_add]
  have h1 : jz * jqz * jq2z * (z * jTheta (q ^ 2 * z ^ 2) (q ^ 3) / jqz) =
      z * jz * jq2z * jTheta (q ^ 2 * z ^ 2) (q ^ 3) := by
    calc jz * jqz * jq2z * (z * jTheta (q ^ 2 * z ^ 2) (q ^ 3) / jqz)
        = z * jz * jq2z * jTheta (q ^ 2 * z ^ 2) (q ^ 3) * (jqz / jqz) := by ring
      _ = z * jz * jq2z * jTheta (q ^ 2 * z ^ 2) (q ^ 3) := by rw [div_self hjqz, mul_one]
  have h2 : jz * jqz * jq2z * (jTheta (q * z ^ 2) (q ^ 3) / jq2z) =
      jz * jqz * jTheta (q * z ^ 2) (q ^ 3) := by
    calc jz * jqz * jq2z * (jTheta (q * z ^ 2) (q ^ 3) / jq2z)
        = jz * jqz * jTheta (q * z ^ 2) (q ^ 3) * (jq2z / jq2z) := by ring
      _ = jz * jqz * jTheta (q * z ^ 2) (q ^ 3) := by rw [div_self hjq2z, mul_one]
  have h3 : jz * jqz * jq2z * (jTheta (z ^ 2) (q ^ 3) / jz) =
      jqz * jq2z * jTheta (z ^ 2) (q ^ 3) := by
    calc jz * jqz * jq2z * (jTheta (z ^ 2) (q ^ 3) / jz)
        = jqz * jq2z * jTheta (z ^ 2) (q ^ 3) * (jz / jz) := by ring
      _ = jqz * jq2z * jTheta (z ^ 2) (q ^ 3) := by rw [div_self hjz, mul_one]
  rw [h1, h2, h3, hW]

/-! ### Part 1: Six-term Appell–Lerch and theta identity (`lemma_jzqm`) -/

/-- Six-term Appell–Lerch and Jacobi theta identity connecting base $q$ and base $q^3$
(Lemma `lem:jzqm`, Eq. `(eq:jzqmid)`):
$$\begin{aligned}
& z j(z^{-1} q; q) m(q, q^3, z) + z j(z^{-2} q; q) m(z^3 q, q^3, z^{-1}) \\
&\quad + z^2 j(z q; q) m(q, q^3, z^{-1}) + z^2 j(z^2 q; q) m(z^{-3} q, q^3, z) \\
&= -j(z^2; q) m(z^{-3} q, q^3, z^2) + z j(z^2; q) m(z^3 q, q^3, z^{-2}).
\end{aligned}$$ -/
theorem lemma_jzqm {z q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hz0 : z ≠ 0)
    (hjz : jTheta z q ≠ 0) (hjz2 : jTheta (z ^ 2) q ≠ 0) :
    z * jTheta (z⁻¹ * q) q * appellM q (q ^ 3) z +
      z * jTheta (z⁻¹ ^ 2 * q) q * appellM (z ^ 3 * q) (q ^ 3) z⁻¹ +
      z ^ 2 * jTheta (z * q) q * appellM q (q ^ 3) z⁻¹ +
      z ^ 2 * jTheta (z ^ 2 * q) q * appellM (z⁻¹ ^ 3 * q) (q ^ 3) z =
    -(jTheta (z ^ 2) q) * appellM (z⁻¹ ^ 3 * q) (q ^ 3) (z ^ 2) +
      z * jTheta (z ^ 2) q * appellM (z ^ 3 * q) (q ^ 3) (z⁻¹ ^ 2) := by
  have hq3 : ‖q ^ 3‖ < 1 := norm_pow_three_lt_one hq1
  have hq3_ne : q ^ 3 ≠ 0 := pow_ne_zero 3 hq0
  have hz2_ne : z ^ 2 ≠ 0 := pow_ne_zero 2 hz0
  have hz3_ne : z ^ 3 ≠ 0 := pow_ne_zero 3 hz0
  obtain ⟨hjz_3, hjqz_3, hjq2z_3⟩ := jTheta_cube_factors_ne_zero hq0 hq1 hz0 hjz
  obtain ⟨hjz2_3, hjqz2_3, hjq2z2_3⟩ := jTheta_cube_factors_ne_zero hq0 hq1 hz2_ne hjz2
  -- Theta non-vanishing on inverted / shifted arguments in base `q ^ 3`
  have hjzi_3 : jTheta z⁻¹ (q ^ 3) ≠ 0 := by
    rw [jTheta_inv hz0]
    exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hz0)) hjz_3
  have hjzi2_3 : jTheta (z⁻¹ ^ 2) (q ^ 3) ≠ 0 := by
    rw [inv_pow, jTheta_inv hz2_ne]
    exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hz2_ne)) hjz2_3
  have hjqzi_3 : jTheta (q * z⁻¹) (q ^ 3) ≠ 0 := by
    rw [jTheta_q_mul_inv_cube hq0 hq1 hz0]; exact hjq2z_3
  have hjqzi2_3 : jTheta (q * z⁻¹ ^ 2) (q ^ 3) ≠ 0 := by
    rw [inv_pow, jTheta_q_mul_inv_cube hq0 hq1 hz2_ne]; exact hjq2z2_3
  -- Base-`q` theta shifts for pairing terms
  have hbase1 : jTheta (z⁻¹ * q) q = jTheta z q := by
    rw [mul_comm]; exact jTheta_mul_inv hq1 hq0 hz0
  have hbase2 : jTheta (z * q) q = -z⁻¹ * jTheta z q := by
    rw [mul_comm]
    simpa [zpow_one, zpow_neg_one] using jTheta_zpow_mul hq1 hq0 hz0 1
  have hbase3 : jTheta (z⁻¹ ^ 2 * q) q = jTheta (z ^ 2) q := by
    rw [inv_pow, mul_comm]; exact jTheta_mul_inv hq1 hq0 hz2_ne
  have hbase4 : jTheta (z ^ 2 * q) q = -(z ^ 2)⁻¹ * jTheta (z ^ 2) q := by
    rw [mul_comm]
    simpa [zpow_one, zpow_neg_one] using jTheta_zpow_mul hq1 hq0 hz2_ne 1
  -- Pair 1 via `appellM_sub` with `x = q`, `z₀ = z`, `z₁ = z⁻¹`
  have hsub1 := appellM_sub (x := q) (q := q ^ 3) (z₀ := z) (z₁ := z⁻¹)
    hq3 hq3_ne hq0 hz0 (inv_ne_zero hz0) hjz_3 hjzi_3 hjqz_3 hjqzi_3
  have hpair1 :
      z * jTheta (z⁻¹ * q) q * appellM q (q ^ 3) z +
        z ^ 2 * jTheta (z * q) q * appellM q (q ^ 3) z⁻¹ =
      -(z * (jTheta q (q ^ 3)) ^ 2 * jTheta (z ^ 2) (q ^ 3) / jTheta z (q ^ 3)) := by
    have hlin :
        z * jTheta (z⁻¹ * q) q * appellM q (q ^ 3) z +
          z ^ 2 * jTheta (z * q) q * appellM q (q ^ 3) z⁻¹ =
        -z * jTheta z q * (appellM q (q ^ 3) z⁻¹ - appellM q (q ^ 3) z) := by
      rw [hbase1, hbase2]
      set jz1 := jTheta z q
      set m1 := appellM q (q ^ 3) z
      set m2 := appellM q (q ^ 3) z⁻¹
      field_simp [hz0]; ring
    rw [hlin, hsub1,
      show z⁻¹ / z = (z ^ 2)⁻¹ by field_simp [hz0],
      show q * z * z⁻¹ = q by field_simp [hz0],
      jTheta_inv hz2_ne, jTheta_inv hz0, jTheta_q_mul_inv_cube hq0 hq1 hz0]
    have hsplit := jTheta_mul_cube_qPochhammerInf hq0 hq1 hz0
    set J3 := TauCeti.qPochhammerInf (q ^ 3) (q ^ 3)
    set jz1 := jTheta z q
    set jq := jTheta q (q ^ 3)
    set jz := jTheta z (q ^ 3)
    set jqz := jTheta (q * z) (q ^ 3)
    set jq2z := jTheta (q ^ 2 * z) (q ^ 3)
    set jz2 := jTheta (z ^ 2) (q ^ 3)
    field_simp [hz0, hjz_3, hjqz_3, hjq2z_3]
    linear_combination -jq * hsplit
  -- Pair 2 via `appellM_sub` with `x = z ^ 3 * q`, `z₀ = z⁻¹ ^ 2`, `z₁ = z⁻¹`
  have hsub2 := appellM_sub (x := z ^ 3 * q) (q := q ^ 3) (z₀ := z⁻¹ ^ 2) (z₁ := z⁻¹)
    hq3 hq3_ne (mul_ne_zero hz3_ne hq0) (pow_ne_zero 2 (inv_ne_zero hz0)) (inv_ne_zero hz0)
    hjzi2_3 hjzi_3
    (by convert hjqz_3 using 2; field_simp [hz0])
    (by convert hjqz2_3 using 2; field_simp [hz0])
  have hpair2 :
      z * jTheta (z⁻¹ ^ 2 * q) q * appellM (z ^ 3 * q) (q ^ 3) z⁻¹ -
        z * jTheta (z ^ 2) q * appellM (z ^ 3 * q) (q ^ 3) (z⁻¹ ^ 2) =
      z ^ 2 * (jTheta q (q ^ 3)) ^ 2 * jTheta (q ^ 2 * z ^ 2) (q ^ 3) / jTheta (q * z) (q ^ 3) := by
    have hlin :
        z * jTheta (z⁻¹ ^ 2 * q) q * appellM (z ^ 3 * q) (q ^ 3) z⁻¹ -
          z * jTheta (z ^ 2) q * appellM (z ^ 3 * q) (q ^ 3) (z⁻¹ ^ 2) =
        z * jTheta (z ^ 2) q *
          (appellM (z ^ 3 * q) (q ^ 3) z⁻¹ - appellM (z ^ 3 * q) (q ^ 3) (z⁻¹ ^ 2)) := by
      rw [hbase3]; ring
    rw [hlin, hsub2,
      show z⁻¹ / z⁻¹ ^ 2 = z by field_simp [hz0],
      show z ^ 3 * q * z⁻¹ ^ 2 * z⁻¹ = q by field_simp [hz0],
      show z ^ 3 * q * z⁻¹ ^ 2 = q * z by field_simp [hz0],
      show z ^ 3 * q * z⁻¹ = q * z ^ 2 by field_simp [hz0],
      inv_pow, jTheta_inv hz2_ne, jTheta_inv hz0]
    have hsplit := jTheta_mul_cube_qPochhammerInf hq0 hq1 hz2_ne
    set J3 := TauCeti.qPochhammerInf (q ^ 3) (q ^ 3)
    set jz2_1 := jTheta (z ^ 2) q
    set jq := jTheta q (q ^ 3)
    set jz := jTheta z (q ^ 3)
    set jqz := jTheta (q * z) (q ^ 3)
    set jz2 := jTheta (z ^ 2) (q ^ 3)
    set jqz2 := jTheta (q * z ^ 2) (q ^ 3)
    set jq2z2 := jTheta (q ^ 2 * z ^ 2) (q ^ 3)
    field_simp [hz0, hjz_3, hjz2_3, hjqz_3, hjqz2_3]
    linear_combination jq * hsplit
  -- Pair 3 via `appellM_sub` with `x = z⁻¹ ^ 3 * q`, `z₀ = z`, `z₁ = z ^ 2`
  have hsub3 := appellM_sub (x := z⁻¹ ^ 3 * q) (q := q ^ 3) (z₀ := z) (z₁ := z ^ 2)
    hq3 hq3_ne (mul_ne_zero (pow_ne_zero 3 (inv_ne_zero hz0)) hq0) hz0 hz2_ne
    hjz_3 hjz2_3
    (by convert hjqzi2_3 using 2; field_simp [hz0])
    (by convert hjqzi_3 using 2; field_simp [hz0])
  have hpair3 :
      z ^ 2 * jTheta (z ^ 2 * q) q * appellM (z⁻¹ ^ 3 * q) (q ^ 3) z +
        jTheta (z ^ 2) q * appellM (z⁻¹ ^ 3 * q) (q ^ 3) (z ^ 2) =
      z * (jTheta q (q ^ 3)) ^ 2 * jTheta (q * z ^ 2) (q ^ 3) / jTheta (q ^ 2 * z) (q ^ 3) := by
    have hlin :
        z ^ 2 * jTheta (z ^ 2 * q) q * appellM (z⁻¹ ^ 3 * q) (q ^ 3) z +
          jTheta (z ^ 2) q * appellM (z⁻¹ ^ 3 * q) (q ^ 3) (z ^ 2) =
        jTheta (z ^ 2) q *
          (appellM (z⁻¹ ^ 3 * q) (q ^ 3) (z ^ 2) - appellM (z⁻¹ ^ 3 * q) (q ^ 3) z) := by
      rw [hbase4]
      set jz2_1 := jTheta (z ^ 2) q
      set m1 := appellM (z⁻¹ ^ 3 * q) (q ^ 3) z
      set m2 := appellM (z⁻¹ ^ 3 * q) (q ^ 3) (z ^ 2)
      field_simp [hz0]; ring
    rw [hlin, hsub3,
      show z ^ 2 / z = z by field_simp [hz0],
      show z⁻¹ ^ 3 * q * z * z ^ 2 = q by field_simp [hz0],
      show z⁻¹ ^ 3 * q * z = q * (z ^ 2)⁻¹ by field_simp [hz0],
      show z⁻¹ ^ 3 * q * z ^ 2 = q * z⁻¹ by field_simp [hz0],
      jTheta_q_mul_inv_cube hq0 hq1 hz2_ne, jTheta_q_mul_inv_cube hq0 hq1 hz0]
    have hsplit := jTheta_mul_cube_qPochhammerInf hq0 hq1 hz2_ne
    set J3 := TauCeti.qPochhammerInf (q ^ 3) (q ^ 3)
    set jz2_1 := jTheta (z ^ 2) q
    set jq := jTheta q (q ^ 3)
    set jz := jTheta z (q ^ 3)
    set jq2z := jTheta (q ^ 2 * z) (q ^ 3)
    set jz2 := jTheta (z ^ 2) (q ^ 3)
    set jqz2 := jTheta (q * z ^ 2) (q ^ 3)
    set jq2z2 := jTheta (q ^ 2 * z ^ 2) (q ^ 3)
    field_simp [hz0, hjz_3, hjz2_3, hjq2z_3, hjq2z2_3]
    linear_combination jq * hsplit
  -- Sum the three pairs and apply the Weierstrass specialization
  have hsum :
      -(z * (jTheta q (q ^ 3)) ^ 2 * jTheta (z ^ 2) (q ^ 3) / jTheta z (q ^ 3)) +
        z ^ 2 * (jTheta q (q ^ 3)) ^ 2 * jTheta (q ^ 2 * z ^ 2) (q ^ 3) / jTheta (q * z) (q ^ 3) +
        z * (jTheta q (q ^ 3)) ^ 2 * jTheta (q * z ^ 2) (q ^ 3) / jTheta (q ^ 2 * z) (q ^ 3) =
      0 := by
    have hW := weierstrass_q3_div_eq_zero hq0 hq1 hz0 hjz_3 hjqz_3 hjq2z_3
    linear_combination z * (jTheta q (q ^ 3)) ^ 2 * hW
  linear_combination hpair1 + hpair2 + hpair3 + hsum

/-! ### Part 2: Bilateral Dyson rank Lambert series as Appell–Lerch sums (`eq:gzqmid`) -/

private lemma one_sub_cube_zpow_ne_zero {z q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (hjz3 : jTheta (z ^ 3) (q ^ 3) ≠ 0) (n : ℤ) : 1 - z ^ 3 * q ^ (3 * n) ≠ 0 := by
  intro h
  have h1 : z ^ 3 * (q ^ 3) ^ n = 1 := by
    rw [← zpow_three_mul]
    exact (sub_eq_zero.mp h).symm
  have hz3_eq : z ^ 3 = (q ^ 3) ^ (-n) := by
    calc z ^ 3 = (z ^ 3 * (q ^ 3) ^ n) * (q ^ 3) ^ (-n) := by
          rw [mul_assoc, ← zpow_add₀ (pow_ne_zero 3 hq0), add_neg_cancel, zpow_zero, mul_one]
      _ = (q ^ 3) ^ (-n) := by rw [h1, one_mul]
  exact hjz3 (hz3_eq ▸ jTheta_zpow_eq_zero (norm_pow_three_lt_one hq1) (pow_ne_zero 3 hq0) (-n))

private lemma z_mul_zpow_ne_one_of_jTheta_cube {z q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (hjz3 : jTheta (z ^ 3) (q ^ 3) ≠ 0) (n : ℤ) : z * q ^ n ≠ 1 := by
  intro h
  apply one_sub_cube_zpow_ne_zero hq0 hq1 hjz3 n
  have h3 : (z * q ^ n) ^ 3 = 1 := by rw [h, one_pow]
  have hexp : z ^ 3 * q ^ (3 * n) = (z * q ^ n) ^ 3 := by
    rw [mul_pow, ← zpow_natCast (q ^ n) 3, ← zpow_mul, mul_comm n ((3 : ℕ) : ℤ)]
    norm_cast
  rw [hexp, h3, sub_self]

private lemma jTheta_ne_zero_of_jTheta_cube {z q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1)
    (hz0 : z ≠ 0) (hjz3 : jTheta (z ^ 3) (q ^ 3) ≠ 0) : jTheta z q ≠ 0 := by
  intro h0
  rw [jTheta_def] at h0
  have hqth : TauCeti.qTheta q z = 0 :=
    (mul_eq_zero.mp h0).resolve_left (TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq1 hq1)
  obtain ⟨k, hk⟩ := (TauCeti.qTheta_eq_zero_iff hq1 hz0).mp hqth
  apply hjz3
  have hz3 : z ^ 3 = (q ^ 3) ^ k := by
    rw [hk, ← zpow_natCast (q ^ k) 3, ← zpow_mul, mul_comm k ((3 : ℕ) : ℤ), zpow_mul, zpow_natCast]
  rw [hz3]
  exact jTheta_zpow_eq_zero (norm_pow_three_lt_one hq1) (pow_ne_zero 3 hq0) k

private lemma norm_one_sub_mul_pow_eventually_ge' {c q : ℂ} (hq : ‖q‖ < 1) :
    ∀ᶠ k : ℕ in Filter.atTop, (1 / 2 : ℝ) ≤ ‖1 - c * q ^ k‖ := by
  have htend : Filter.Tendsto (fun k : ℕ => ‖1 - c * q ^ k‖) Filter.atTop (nhds 1) := by
    have h0 : Filter.Tendsto (fun k : ℕ => c * q ^ k) Filter.atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq)
    simpa using ((tendsto_const_nhds (x := (1 : ℂ))).sub h0).norm
  exact htend.eventually (le_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))

private lemma summable_lambert_cube_part {z q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hz0 : z ≠ 0)
    (k : ℕ) (hk : k ≤ 2) :
    Summable fun n : ℤ =>
      (-1 : ℂ) ^ n * q ^ (n * (3 * n + 1) / 2) * (z * q ^ n) ^ k / (1 - z ^ 3 * q ^ (3 * n)) := by
  have hq3 : ‖q ^ 3‖ < 1 := norm_pow_three_lt_one hq1
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨?_, ?_⟩
  · obtain ⟨N, hN⟩ :=
      Filter.eventually_atTop.mp (norm_one_sub_mul_pow_eventually_ge' (c := z ^ 3) hq3)
    rw [← summable_nat_add_iff N]
    have hgeom : Summable fun m : ℕ => (2 * ‖z‖ ^ k : ℝ) * ‖q‖ ^ (m + N) :=
      ((summable_nat_add_iff N).mpr (summable_geometric_of_lt_one (norm_nonneg q) hq1)).mul_left _
    refine Summable.of_norm_bounded hgeom fun m => ?_
    set n : ℕ := m + N
    have hden := hN n (Nat.le_add_left N m)
    have hq3n : q ^ (3 * (n : ℤ)) = (q ^ 3) ^ n := by
      rw [zpow_three_mul, zpow_natCast]
    have hexp_eq :
        ((n : ℤ) * (3 * (n : ℤ) + 1) / 2) = ((n * (3 * n + 1) / 2 : ℕ) : ℤ) := by
      exact_mod_cast rfl
    have hexp_ge : n ≤ n * (3 * n + 1) / 2 + k * n := by
      cases n with
      | zero => simp
      | succ r =>
        have : 2 * (r + 1) ≤ (r + 1) * (3 * (r + 1) + 1) := by nlinarith
        omega
    rw [hq3n, hexp_eq, zpow_natCast, zpow_natCast, zpow_natCast, mul_pow, ← pow_mul,
      norm_div, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      norm_pow, norm_pow, norm_pow]
    have hpow : ‖q‖ ^ (n * (3 * n + 1) / 2) * ‖q‖ ^ (n * k) ≤ ‖q‖ ^ n := by
      rw [← pow_add, mul_comm n k]
      exact pow_le_pow_of_le_one (norm_nonneg q) hq1.le hexp_ge
    calc ‖q‖ ^ (n * (3 * n + 1) / 2) * (‖z‖ ^ k * ‖q‖ ^ (n * k)) / ‖1 - z ^ 3 * (q ^ 3) ^ n‖
        = ‖z‖ ^ k * (‖q‖ ^ (n * (3 * n + 1) / 2) * ‖q‖ ^ (n * k)) /
            ‖1 - z ^ 3 * (q ^ 3) ^ n‖ := by ring
      _ ≤ ‖z‖ ^ k * ‖q‖ ^ n / (1 / 2 : ℝ) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hpow (by positivity))
            (by norm_num) hden
      _ = 2 * ‖z‖ ^ k * ‖q‖ ^ n := by ring
  · obtain ⟨N, hN⟩ :=
      Filter.eventually_atTop.mp (norm_one_sub_mul_pow_eventually_ge' (c := z⁻¹ ^ 3) hq3)
    rw [← summable_nat_add_iff N]
    have hgeom : Summable fun m : ℕ => (2 * ‖z‖ ^ k * ‖z⁻¹‖ ^ 3 : ℝ) * ‖q‖ ^ (m + N) :=
      ((summable_nat_add_iff N).mpr (summable_geometric_of_lt_one (norm_nonneg q) hq1)).mul_left _
    refine Summable.of_norm_bounded hgeom fun m => ?_
    set n : ℕ := m + N
    have hden := hN n (Nat.le_add_left N m)
    have hq3n : q ^ (3 * (-(n : ℤ))) = ((q ^ 3) ^ n)⁻¹ := by
      rw [zpow_three_mul, zpow_neg, zpow_natCast]
    have hrew :
        (-1 : ℂ) ^ (-(n : ℤ)) * q ^ ((-(n : ℤ)) * (3 * (-(n : ℤ)) + 1) / 2) *
            (z * q ^ (-(n : ℤ))) ^ k / (1 - z ^ 3 * q ^ (3 * (-(n : ℤ)))) =
          (-1 : ℂ) ^ (-(n : ℤ)) * (-z⁻¹ ^ 3) * z ^ k *
            q ^ ((-(n : ℤ)) * (3 * (-(n : ℤ)) + 1) / 2 + (3 - (k : ℤ)) * (n : ℤ)) /
            (1 - z⁻¹ ^ 3 * (q ^ 3) ^ n) := by
      have hqn_ne : (q ^ 3) ^ n ≠ 0 := pow_ne_zero n (pow_ne_zero 3 hq0)
      have hz3_ne : z ^ 3 ≠ 0 := pow_ne_zero 3 hz0
      have hden_eq :
          1 - z ^ 3 * ((q ^ 3) ^ n)⁻¹ =
            -z ^ 3 * ((q ^ 3) ^ n)⁻¹ * (1 - z⁻¹ ^ 3 * (q ^ 3) ^ n) := by
        rw [inv_pow]
        field_simp [hz3_ne, hqn_ne]
        ring
      have hqcomb :
          q ^ ((-(n : ℤ)) * (3 * (-(n : ℤ)) + 1) / 2) * (q ^ (-(n : ℤ))) ^ k * (q ^ 3) ^ n =
            q ^ ((-(n : ℤ)) * (3 * (-(n : ℤ)) + 1) / 2 + (3 - (k : ℤ)) * (n : ℤ)) := by
        rw [← zpow_natCast (q ^ (-(n : ℤ))) k, ← zpow_mul, ← pow_mul, ← zpow_natCast q (3 * n),
          ← zpow_add₀ hq0, ← zpow_add₀ hq0]
        congr 1; push_cast; ring
      rw [hq3n, hden_eq, mul_pow, inv_pow]
      calc (-1 : ℂ) ^ (-(n : ℤ)) * q ^ ((-(n : ℤ)) * (3 * (-(n : ℤ)) + 1) / 2) *
              (z ^ k * (q ^ (-(n : ℤ))) ^ k) /
              (-z ^ 3 * ((q ^ 3) ^ n)⁻¹ * (1 - (z ^ 3)⁻¹ * (q ^ 3) ^ n))
          = (-1 : ℂ) ^ (-(n : ℤ)) * (-(z ^ 3)⁻¹) * z ^ k *
              (q ^ ((-(n : ℤ)) * (3 * (-(n : ℤ)) + 1) / 2) * (q ^ (-(n : ℤ))) ^ k *
                (q ^ 3) ^ n) / (1 - (z ^ 3)⁻¹ * (q ^ 3) ^ n) := by
            field_simp [hz3_ne, hqn_ne]
        _ = _ := by rw [hqcomb]
    rw [hrew, norm_div, norm_mul, norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow,
      one_mul, norm_neg, norm_pow, norm_pow, norm_zpow]
    have hexp_ge : (n : ℤ) ≤ (-(n : ℤ)) * (3 * (-(n : ℤ)) + 1) / 2 + (3 - (k : ℤ)) * (n : ℤ) := by
      have h1 : (-(n : ℤ)) * (3 * (-(n : ℤ)) + 1) = (n : ℤ) * (3 * (n : ℤ) - 1) := by ring
      rw [h1]
      have h2 : 0 ≤ (n : ℤ) * (3 * (n : ℤ) - 1) := by
        cases n with
        | zero => simp
        | succ r =>
          have hr1 : (0 : ℤ) ≤ ((r + 1 : ℕ) : ℤ) := Int.natCast_nonneg _
          have hr2 : (0 : ℤ) ≤ 3 * ((r + 1 : ℕ) : ℤ) - 1 := by omega
          exact mul_nonneg hr1 hr2
      have h3 : (n : ℤ) ≤ (3 - (k : ℤ)) * (n : ℤ) := by nlinarith
      omega
    have hq_le :
        ‖q‖ ^ ((-(n : ℤ)) * (3 * (-(n : ℤ)) + 1) / 2 + (3 - (k : ℤ)) * (n : ℤ)) ≤ ‖q‖ ^ n := by
      have hnn : 0 ≤ (-(n : ℤ)) * (3 * (-(n : ℤ)) + 1) / 2 + (3 - (k : ℤ)) * (n : ℤ) := by
        linarith [Int.natCast_nonneg n]
      set E : ℕ := ((-(n : ℤ)) * (3 * (-(n : ℤ)) + 1) / 2 + (3 - (k : ℤ)) * (n : ℤ)).toNat
      have hE : (E : ℤ) = (-(n : ℤ)) * (3 * (-(n : ℤ)) + 1) / 2 + (3 - (k : ℤ)) * (n : ℤ) :=
        Int.toNat_of_nonneg hnn
      rw [← hE, zpow_natCast]
      exact pow_le_pow_of_le_one (norm_nonneg q) hq1.le (by omega)
    calc ‖z⁻¹‖ ^ 3 * ‖z‖ ^ k *
            ‖q‖ ^ ((-(n : ℤ)) * (3 * (-(n : ℤ)) + 1) / 2 + (3 - (k : ℤ)) * (n : ℤ)) /
            ‖1 - z⁻¹ ^ 3 * (q ^ 3) ^ n‖
        ≤ ‖z⁻¹‖ ^ 3 * ‖z‖ ^ k * ‖q‖ ^ n / (1 / 2 : ℝ) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hq_le (by positivity))
            (by norm_num) hden
      _ = 2 * ‖z‖ ^ k * ‖z⁻¹‖ ^ 3 * ‖q‖ ^ n := by ring

private lemma pent_eq_three_tri_add_two (n : ℤ) :
    n * (3 * n + 1) / 2 = 3 * (n * (n - 1) / 2) + 2 * n := by
  have h : n * (3 * n + 1) = 3 * (n * (n - 1)) + 4 * n := by ring
  have h2 : 2 ∣ n * (n - 1) := by
    rcases Int.even_or_odd n with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact ⟨t * (t + t - 1), by ring⟩
    · exact ⟨(2 * t + 1) * t, by ring⟩
  obtain ⟨s, hs⟩ := h2
  have h3 : n * (3 * n + 1) = 2 * (3 * s + 2 * n) := by linarith
  rw [hs, h3, Int.mul_ediv_cancel_left _ (by norm_num), Int.mul_ediv_cancel_left _ (by norm_num)]

/-- Expression of the normalized bilateral Dyson rank Lambert series in terms of two
Hickerson–Mortenson Appell–Lerch sums in base $q^3$ (Lambert-series side of Eq. `(eq:gzqmid)`):
$$\frac{1}{(q; q)_\infty} \sum_{n=-\infty}^\infty \frac{(-1)^n q^{n(3n+1)/2}}{1 - z q^n}
= 1 - z^{-1} m(z^{-3} q, q^3, z^2) - m(z^{-3} q^2, q^3, z^2).$$ -/
theorem lambert_eq_appellM_combo {z q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hz0 : z ≠ 0)
    (hjz2 : jTheta (z ^ 2) (q ^ 3) ≠ 0) (hjz3 : jTheta (z ^ 3) (q ^ 3) ≠ 0) :
    (TauCeti.qPochhammerInf q q)⁻¹ *
        (∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n * (3 * n + 1) / 2) / (1 - z * q ^ n)) =
      1 - z⁻¹ * appellM (z⁻¹ ^ 3 * q) (q ^ 3) (z ^ 2) -
        appellM (z⁻¹ ^ 3 * q ^ 2) (q ^ 3) (z ^ 2) := by
  have hq3 : ‖q ^ 3‖ < 1 := norm_pow_three_lt_one hq1
  have hq3_ne : q ^ 3 ≠ 0 := pow_ne_zero 3 hq0
  have hz2_ne : z ^ 2 ≠ 0 := pow_ne_zero 2 hz0
  have hz3_ne : z ^ 3 ≠ 0 := pow_ne_zero 3 hz0
  have hjq3 : jTheta q (q ^ 3) ≠ 0 := jTheta_q_cube_ne_zero hq1
  have hjq2_3 : jTheta (q ^ 2) (q ^ 3) ≠ 0 := by rw [jTheta_q2_cube hq0 hq1]; exact hjq3
  have hjz : jTheta z q ≠ 0 := jTheta_ne_zero_of_jTheta_cube hq0 hq1 hz0 hjz3
  obtain ⟨hjz_3, hjqz_3, hjq2z_3⟩ := jTheta_cube_factors_ne_zero hq0 hq1 hz0 hjz
  -- 3-split the Lambert series into `S₀ + S₁ + S₂`
  have hs0 := summable_lambert_cube_part hq0 hq1 hz0 0 (by omega)
  have hs1 := summable_lambert_cube_part hq0 hq1 hz0 1 (by omega)
  have hs2 := summable_lambert_cube_part hq0 hq1 hz0 2 (by omega)
  have hsplit :
      (∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n * (3 * n + 1) / 2) / (1 - z * q ^ n)) =
        (∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n * (3 * n + 1) / 2) * (z * q ^ n) ^ 0 /
            (1 - z ^ 3 * q ^ (3 * n))) +
        (∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n * (3 * n + 1) / 2) * (z * q ^ n) ^ 1 /
            (1 - z ^ 3 * q ^ (3 * n))) +
        (∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n * (3 * n + 1) / 2) * (z * q ^ n) ^ 2 /
            (1 - z ^ 3 * q ^ (3 * n))) := by
    rw [← hs0.tsum_add hs1, ← (hs0.add hs1).tsum_add hs2]
    refine tsum_congr fun n => ?_
    have hden3 : 1 - z ^ 3 * q ^ (3 * n) ≠ 0 := one_sub_cube_zpow_ne_zero hq0 hq1 hjz3 n
    have hden1 : 1 - z * q ^ n ≠ 0 :=
      sub_ne_zero.mpr (z_mul_zpow_ne_one_of_jTheta_cube hq0 hq1 hjz3 n).symm
    have hcube : 1 - z ^ 3 * q ^ (3 * n) =
        (1 - z * q ^ n) * (1 + z * q ^ n + (z * q ^ n) ^ 2) := by
      have hq3n : z ^ 3 * q ^ (3 * n) = (z * q ^ n) ^ 3 := by
        rw [mul_pow, ← zpow_natCast (q ^ n) 3, ← zpow_mul, mul_comm n ((3 : ℕ) : ℤ)]
        norm_cast
      rw [hq3n]; ring
    field_simp [hden1, hden3]
    rw [hcube]; ring
  -- Evaluate `S₀ / (q; q)_∞ = 1 - appellM (z⁻¹ ^ 3 * q ^ 2) (q ^ 3) q`
  have hS0 :
      (TauCeti.qPochhammerInf q q)⁻¹ *
          (∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n * (3 * n + 1) / 2) * (z * q ^ n) ^ 0 /
            (1 - z ^ 3 * q ^ (3 * n))) =
        1 - appellM (z⁻¹ ^ 3 * q ^ 2) (q ^ 3) q := by
    have h1 :
        (TauCeti.qPochhammerInf q q)⁻¹ *
            (∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n * (3 * n + 1) / 2) * (z * q ^ n) ^ 0 /
              (1 - z ^ 3 * q ^ (3 * n))) =
          appellM (z ^ 3 * q) (q ^ 3) (q ^ 2) := by
      rw [appellM_def, jTheta_q2_cube hq0 hq1, jTheta_q_cube hq1]
      congr 1
      refine tsum_congr fun n => ?_
      have hnum : q ^ (n * (3 * n + 1) / 2) = (q ^ 3) ^ (n * (n - 1) / 2) * (q ^ 2) ^ n := by
        rw [pent_eq_three_tri_add_two, zpow_add₀ hq0, zpow_three_mul, zpow_two_mul]
      have hden : (q ^ 3) ^ (n - 1) * (z ^ 3 * q) * q ^ 2 = z ^ 3 * q ^ (3 * n) := by
        have hq3_mul : (q ^ 3) ^ (n - 1) * q ^ 3 = (q ^ 3) ^ n := by
          rw [← zpow_add_one₀ hq3_ne, sub_add_cancel]
        calc (q ^ 3) ^ (n - 1) * (z ^ 3 * q) * q ^ 2
            = z ^ 3 * ((q ^ 3) ^ (n - 1) * q ^ 3) := by ring
          _ = z ^ 3 * q ^ (3 * n) := by rw [hq3_mul, ← zpow_three_mul]
      rw [pow_zero, mul_one, hnum, hden, mul_assoc]
    rw [h1, appellM_inv hq3_ne (mul_ne_zero hz3_ne hq0) (pow_ne_zero 2 hq0)]
    have hmulq : appellM (z ^ 3 * q)⁻¹ (q ^ 3) (q ^ 2)⁻¹ = appellM (z ^ 3 * q)⁻¹ (q ^ 3) q := by
      have hm := appellM_mul_q (x := (z ^ 3 * q)⁻¹) hq3 hq3_ne (inv_ne_zero (pow_ne_zero 2 hq0))
      rw [show q ^ 3 * (q ^ 2)⁻¹ = q by field_simp [hq0]] at hm
      exact hm.symm
    rw [hmulq]
    have hqm := appellM_q_mul (x := (z ^ 3 * q)⁻¹) (q := q ^ 3) (z := q) hq3 hq3_ne hq0 hjq3
      (by
        have harg : (z ^ 3 * q)⁻¹ * q = (z ^ 3)⁻¹ := by field_simp [hq0, hz0]
        rw [harg, jTheta_inv hz3_ne]
        exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hz3_ne)) hjz3)
    have harg : q ^ 3 * (z ^ 3 * q)⁻¹ = z⁻¹ ^ 3 * q ^ 2 := by
      rw [inv_pow]; field_simp [hq0, hz0]
    rw [harg] at hqm
    linear_combination hqm
  -- Evaluate `S₁ / (q; q)_∞ = z * J₃ ^ 3 / (j(q; q ^ 3) * j(z ^ 3; q ^ 3))` via `tsum_kronecker`
  have hS1 :
      (TauCeti.qPochhammerInf q q)⁻¹ *
          (∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n * (3 * n + 1) / 2) * (z * q ^ n) ^ 1 /
            (1 - z ^ 3 * q ^ (3 * n))) =
        z * (TauCeti.qPochhammerInf (q ^ 3) (q ^ 3)) ^ 3 /
          (jTheta q (q ^ 3) * jTheta (z ^ 3) (q ^ 3)) := by
    have hkron := tsum_kronecker (a := z ^ 3) (q := q ^ 3) hq3 hq3_ne hz3_ne hjz3
    have htsum :
        (∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n * (3 * n + 1) / 2) * (z * q ^ n) ^ 1 /
            (1 - z ^ 3 * q ^ (3 * n))) =
          z * ∑' n : ℤ, (-1 : ℂ) ^ n * (q ^ 3) ^ (n * (n + 1) / 2) / (1 - z ^ 3 * (q ^ 3) ^ n) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun n => ?_
      have hnum : q ^ (n * (3 * n + 1) / 2) * q ^ n = (q ^ 3) ^ (n * (n + 1) / 2) := by
        have hexp : n * (3 * n + 1) / 2 + n = 3 * (n * (n + 1) / 2) := by
          have h2 : 2 ∣ n * (n + 1) := by
            rcases Int.even_or_odd n with ⟨t, rfl⟩ | ⟨t, rfl⟩
            · exact ⟨t * (t + t + 1), by ring⟩
            · exact ⟨(2 * t + 1) * (t + 1), by ring⟩
          obtain ⟨s, hs⟩ := h2
          have h3 : n * (3 * n + 1) = 2 * (3 * s - n) := by linarith
          rw [hs, h3, Int.mul_ediv_cancel_left _ (by norm_num),
            Int.mul_ediv_cancel_left _ (by norm_num)]
          ring
        rw [← zpow_add₀ hq0, hexp, zpow_three_mul]
      rw [pow_one, zpow_three_mul]
      calc (-1 : ℂ) ^ n * q ^ (n * (3 * n + 1) / 2) * (z * q ^ n) / (1 - z ^ 3 * (q ^ 3) ^ n)
          = z * ((-1 : ℂ) ^ n * (q ^ (n * (3 * n + 1) / 2) * q ^ n) /
              (1 - z ^ 3 * (q ^ 3) ^ n)) := by ring
        _ = _ := by rw [hnum]
    rw [htsum, hkron, ← jTheta_q_cube hq1]
    set J3 := TauCeti.qPochhammerInf (q ^ 3) (q ^ 3)
    set jq := jTheta q (q ^ 3)
    set jz3 := jTheta (z ^ 3) (q ^ 3)
    field_simp [hjq3, hjz3]
  -- Evaluate `S₂ / (q; q)_∞ = -z⁻¹ * appellM (z⁻¹ ^ 3 * q) (q ^ 3) (q ^ 2)`
  have hS2 :
      (TauCeti.qPochhammerInf q q)⁻¹ *
          (∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n * (3 * n + 1) / 2) * (z * q ^ n) ^ 2 /
            (1 - z ^ 3 * q ^ (3 * n))) =
        -z⁻¹ * appellM (z⁻¹ ^ 3 * q) (q ^ 3) (q ^ 2) := by
    have h1 :
        (TauCeti.qPochhammerInf q q)⁻¹ *
            (∑' n : ℤ, (-1 : ℂ) ^ n * q ^ (n * (3 * n + 1) / 2) * (z * q ^ n) ^ 2 /
              (1 - z ^ 3 * q ^ (3 * n))) =
          -z ^ 2 * q⁻¹ * appellM (z ^ 3 * q⁻¹) (q ^ 3) (q ^ 3 * q) := by
      rw [appellM_def, jTheta_q3_mul hq0 hq1 hq0, jTheta_q_cube hq1]
      have hpre : -z ^ 2 * q⁻¹ * (-q⁻¹ * TauCeti.qPochhammerInf q q)⁻¹ =
          (TauCeti.qPochhammerInf q q)⁻¹ * z ^ 2 := by
        have hqP := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq1 hq1
        field_simp [hq0, hqP]
      rw [← mul_assoc, hpre, mul_assoc]
      congr 1
      rw [← tsum_mul_left]
      refine tsum_congr fun n => ?_
      have hnum :
          q ^ (n * (3 * n + 1) / 2) * (q ^ n) ^ 2 =
            (q ^ 3) ^ (n * (n - 1) / 2) * (q ^ 3 * q) ^ n := by
        have hq4 : (q ^ 3 * q) ^ n = q ^ (4 * n) := by
          rw [show q ^ 3 * q = q ^ (4 : ℕ) by ring, ← zpow_natCast q 4, ← zpow_mul]
          norm_cast
        have hq2n : (q ^ n) ^ 2 = q ^ (2 * n) := by
          rw [← zpow_natCast (q ^ n) 2, ← zpow_mul, mul_comm n ((2 : ℕ) : ℤ)]
          norm_cast
        rw [hq4, hq2n, pent_eq_three_tri_add_two, ← zpow_add₀ hq0, ← zpow_three_mul,
          ← zpow_add₀ hq0]
        congr 1; ring
      have hden : (q ^ 3) ^ (n - 1) * (z ^ 3 * q⁻¹) * (q ^ 3 * q) = z ^ 3 * q ^ (3 * n) := by
        have hq3_mul : (q ^ 3) ^ (n - 1) * q ^ 3 = (q ^ 3) ^ n := by
          rw [← zpow_add_one₀ hq3_ne, sub_add_cancel]
        calc (q ^ 3) ^ (n - 1) * (z ^ 3 * q⁻¹) * (q ^ 3 * q)
            = z ^ 3 * ((q ^ 3) ^ (n - 1) * q ^ 3) * (q⁻¹ * q) := by ring
          _ = z ^ 3 * q ^ (3 * n) := by
              rw [hq3_mul, ← zpow_three_mul, inv_mul_cancel₀ hq0, mul_one]
      rw [mul_pow, hden]
      calc (-1 : ℂ) ^ n * q ^ (n * (3 * n + 1) / 2) * (z ^ 2 * (q ^ n) ^ 2) /
              (1 - z ^ 3 * q ^ (3 * n))
          = z ^ 2 * ((-1 : ℂ) ^ n * (q ^ (n * (3 * n + 1) / 2) * (q ^ n) ^ 2) /
              (1 - z ^ 3 * q ^ (3 * n))) := by ring
        _ = _ := by rw [hnum, mul_assoc ((-1 : ℂ) ^ n)]
    rw [h1, appellM_mul_q hq3 hq3_ne hq0,
      appellM_inv hq3_ne (mul_ne_zero hz3_ne (inv_ne_zero hq0)) hq0]
    have hmulq : appellM (z ^ 3 * q⁻¹)⁻¹ (q ^ 3) q⁻¹ = appellM (z ^ 3 * q⁻¹)⁻¹ (q ^ 3) (q ^ 2) := by
      have hm := appellM_mul_q (x := (z ^ 3 * q⁻¹)⁻¹) hq3 hq3_ne (inv_ne_zero hq0)
      rw [show q ^ 3 * q⁻¹ = q ^ 2 by field_simp [hq0]] at hm
      exact hm.symm
    have harg : (z ^ 3 * q⁻¹)⁻¹ = z⁻¹ ^ 3 * q := by rw [inv_pow]; field_simp [hq0, hz0]
    rw [hmulq, harg]
    have hcoeff : -z ^ 2 * q⁻¹ * (z⁻¹ ^ 3 * q) = -z⁻¹ := by rw [inv_pow]; field_simp [hq0, hz0]
    rw [← mul_assoc, hcoeff]
  -- Apply `appellM_sub` twice to shift base arguments `q, q ^ 2` to `z ^ 2`
  have hjz3_q3 : jTheta (z⁻¹ ^ 3 * q ^ 3) (q ^ 3) = jTheta (z ^ 3) (q ^ 3) := by
    rw [inv_pow, mul_comm]; exact jTheta_mul_inv hq3 hq3_ne hz3_ne
  have hsubD1 := appellM_sub (x := z⁻¹ ^ 3 * q ^ 2) (q := q ^ 3) (z₀ := q) (z₁ := z ^ 2)
    hq3 hq3_ne (mul_ne_zero (pow_ne_zero 3 (inv_ne_zero hz0)) (pow_ne_zero 2 hq0)) hq0 hz2_ne
    hjq3 hjz2
    (by
      have harg : z⁻¹ ^ 3 * q ^ 2 * q = z⁻¹ ^ 3 * q ^ 3 := by ring
      rw [harg, hjz3_q3]; exact hjz3)
    (by
      have harg : z⁻¹ ^ 3 * q ^ 2 * z ^ 2 = q ^ 2 * z⁻¹ := by field_simp [hz0]
      rw [harg, jTheta_q2_mul_inv_cube hq0 hq1 hz0]; exact hjqz_3)
  have hD1 :
      appellM (z⁻¹ ^ 3 * q ^ 2) (q ^ 3) (z ^ 2) - appellM (z⁻¹ ^ 3 * q ^ 2) (q ^ 3) q =
        -(z ^ 2 * (TauCeti.qPochhammerInf (q ^ 3) (q ^ 3)) ^ 3 *
            jTheta (q ^ 2 * z ^ 2) (q ^ 3) * jTheta z (q ^ 3) /
          (jTheta q (q ^ 3) * jTheta (z ^ 3) (q ^ 3) * jTheta (z ^ 2) (q ^ 3) *
            jTheta (q * z) (q ^ 3))) := by
    rw [hsubD1,
      show z⁻¹ ^ 3 * q ^ 2 * q * z ^ 2 = q ^ 3 * z⁻¹ by field_simp [hz0],
      show z⁻¹ ^ 3 * q ^ 2 * q = z⁻¹ ^ 3 * q ^ 3 by ring,
      show z⁻¹ ^ 3 * q ^ 2 * z ^ 2 = q ^ 2 * z⁻¹ by field_simp [hz0],
      jTheta_mul_inv hq3 hq3_ne hz0, hjz3_q3, jTheta_q2_mul_inv_cube hq0 hq1 hz0]
    have hnum_shift :
        jTheta (z ^ 2 / q) (q ^ 3) = -(z ^ 2 / q) * jTheta (q ^ 2 * z ^ 2) (q ^ 3) := by
      have hinv := jTheta_inv (q := q ^ 3) (div_ne_zero hz2_ne hq0)
      have harg : (z ^ 2 / q)⁻¹ = q * (z ^ 2)⁻¹ := by field_simp [hq0, hz0]
      rw [harg, jTheta_q_mul_inv_cube hq0 hq1 hz2_ne] at hinv
      have hmul := congrArg (-(z ^ 2 / q) * ·) hinv
      have hsimp : -(z ^ 2 / q) * (-(q * (z ^ 2)⁻¹) * jTheta (z ^ 2 / q) (q ^ 3)) =
          jTheta (z ^ 2 / q) (q ^ 3) := by
        set jv := jTheta (z ^ 2 / q) (q ^ 3)
        field_simp [hq0, hz0]
      rw [hsimp] at hmul
      exact hmul.symm
    rw [hnum_shift]
    set J3 := TauCeti.qPochhammerInf (q ^ 3) (q ^ 3)
    set jq := jTheta q (q ^ 3)
    set jz := jTheta z (q ^ 3)
    set jqz := jTheta (q * z) (q ^ 3)
    set jz2 := jTheta (z ^ 2) (q ^ 3)
    set jz3 := jTheta (z ^ 3) (q ^ 3)
    set jq2z2 := jTheta (q ^ 2 * z ^ 2) (q ^ 3)
    field_simp [hq0, hjq3, hjz3, hjz2, hjqz_3]
  have hsubD2 := appellM_sub (x := z⁻¹ ^ 3 * q) (q := q ^ 3) (z₀ := q ^ 2) (z₁ := z ^ 2)
    hq3 hq3_ne (mul_ne_zero (pow_ne_zero 3 (inv_ne_zero hz0)) hq0) (pow_ne_zero 2 hq0) hz2_ne
    hjq2_3 hjz2
    (by
      have harg : z⁻¹ ^ 3 * q * q ^ 2 = z⁻¹ ^ 3 * q ^ 3 := by ring
      rw [harg, hjz3_q3]; exact hjz3)
    (by
      have harg : z⁻¹ ^ 3 * q * z ^ 2 = q * z⁻¹ := by field_simp [hz0]
      rw [harg, jTheta_q_mul_inv_cube hq0 hq1 hz0]; exact hjq2z_3)
  have hD2 :
      z⁻¹ * (appellM (z⁻¹ ^ 3 * q) (q ^ 3) (z ^ 2) - appellM (z⁻¹ ^ 3 * q) (q ^ 3) (q ^ 2)) =
        -(z * (TauCeti.qPochhammerInf (q ^ 3) (q ^ 3)) ^ 3 *
            jTheta (q * z ^ 2) (q ^ 3) * jTheta z (q ^ 3) /
          (jTheta q (q ^ 3) * jTheta (z ^ 3) (q ^ 3) * jTheta (z ^ 2) (q ^ 3) *
            jTheta (q ^ 2 * z) (q ^ 3))) := by
    rw [hsubD2,
      show z⁻¹ ^ 3 * q * q ^ 2 * z ^ 2 = q ^ 3 * z⁻¹ by field_simp [hz0],
      show z⁻¹ ^ 3 * q * q ^ 2 = z⁻¹ ^ 3 * q ^ 3 by ring,
      show z⁻¹ ^ 3 * q * z ^ 2 = q * z⁻¹ by field_simp [hz0],
      jTheta_q2_cube hq0 hq1, jTheta_mul_inv hq3 hq3_ne hz0, hjz3_q3,
      jTheta_q_mul_inv_cube hq0 hq1 hz0]
    have hnum_shift :
        jTheta (z ^ 2 / q ^ 2) (q ^ 3) = -(z ^ 2 / q ^ 2) * jTheta (q * z ^ 2) (q ^ 3) := by
      have hinv := jTheta_inv (q := q ^ 3) (div_ne_zero hz2_ne (pow_ne_zero 2 hq0))
      have harg : (z ^ 2 / q ^ 2)⁻¹ = q ^ 2 * (z ^ 2)⁻¹ := by field_simp [hq0, hz0]
      rw [harg, jTheta_q2_mul_inv_cube hq0 hq1 hz2_ne] at hinv
      have hmul := congrArg (-(z ^ 2 / q ^ 2) * ·) hinv
      have hsimp : -(z ^ 2 / q ^ 2) * (-(q ^ 2 * (z ^ 2)⁻¹) * jTheta (z ^ 2 / q ^ 2) (q ^ 3)) =
          jTheta (z ^ 2 / q ^ 2) (q ^ 3) := by
        set jv := jTheta (z ^ 2 / q ^ 2) (q ^ 3)
        field_simp [hq0, hz0]
      rw [hsimp] at hmul
      exact hmul.symm
    rw [hnum_shift]
    set J3 := TauCeti.qPochhammerInf (q ^ 3) (q ^ 3)
    set jq := jTheta q (q ^ 3)
    set jz := jTheta z (q ^ 3)
    set jq2z := jTheta (q ^ 2 * z) (q ^ 3)
    set jz2 := jTheta (z ^ 2) (q ^ 3)
    set jz3 := jTheta (z ^ 3) (q ^ 3)
    set jqz2 := jTheta (q * z ^ 2) (q ^ 3)
    field_simp [hq0, hz0, hjq3, hjz3, hjz2, hjq2z_3]
  -- Combine `S₀ + S₁ + S₂` and apply the Weierstrass specialization
  have hsum :
      -(z ^ 2 * (TauCeti.qPochhammerInf (q ^ 3) (q ^ 3)) ^ 3 *
          jTheta (q ^ 2 * z ^ 2) (q ^ 3) * jTheta z (q ^ 3) /
        (jTheta q (q ^ 3) * jTheta (z ^ 3) (q ^ 3) * jTheta (z ^ 2) (q ^ 3) *
          jTheta (q * z) (q ^ 3))) -
      z * (TauCeti.qPochhammerInf (q ^ 3) (q ^ 3)) ^ 3 *
          jTheta (q * z ^ 2) (q ^ 3) * jTheta z (q ^ 3) /
        (jTheta q (q ^ 3) * jTheta (z ^ 3) (q ^ 3) * jTheta (z ^ 2) (q ^ 3) *
          jTheta (q ^ 2 * z) (q ^ 3)) +
      z * (TauCeti.qPochhammerInf (q ^ 3) (q ^ 3)) ^ 3 /
        (jTheta q (q ^ 3) * jTheta (z ^ 3) (q ^ 3)) = 0 := by
    have hW := weierstrass_q3_div_eq_zero hq0 hq1 hz0 hjz_3 hjqz_3 hjq2z_3
    have hmul := congrArg (-(z * (TauCeti.qPochhammerInf (q ^ 3) (q ^ 3)) ^ 3 *
      jTheta z (q ^ 3) / (jTheta q (q ^ 3) * jTheta (z ^ 3) (q ^ 3) *
        jTheta (z ^ 2) (q ^ 3))) * ·) hW
    rw [mul_zero] at hmul
    rw [← hmul]
    field_simp [hjq3, hjz3, hjz2, hjz_3, hjqz_3, hjq2z_3]
    ring
  rw [hsplit, mul_add, mul_add, hS0, hS1, hS2]
  linear_combination hD1 + hD2 + hsum

/-- Expression of the universal mock theta function $g(z, q)$ in terms of two Hickerson–Mortenson
Appell–Lerch sums in base $q^3$ (Eq. `(eq:gzqmid)`):
$$g(z, q) = -z^{-2} m(z^{-3} q, q^3, z^2) - z^{-1} m(z^{-3} q^2, q^3, z^2).$$ -/
theorem hmG_eq_appellM_combo {z q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) (hz0 : z ≠ 0)
    (hjz2 : jTheta (z ^ 2) (q ^ 3) ≠ 0) (hjz3 : jTheta (z ^ 3) (q ^ 3) ≠ 0) :
    hmG z q =
      -z⁻¹ ^ 2 * appellM (z⁻¹ ^ 3 * q) (q ^ 3) (z ^ 2) -
        z⁻¹ * appellM (z⁻¹ ^ 3 * q ^ 2) (q ^ 3) (z ^ 2) := by
  have hz_all : ∀ n : ℤ, z * q ^ n ≠ 1 := z_mul_zpow_ne_one_of_jTheta_cube hq0 hq1 hjz3
  have hz1 : z ≠ 1 := by simpa using hz_all 0
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  have hR1 := rankGen_eq_hmG (q := q) hz0 hz1
  have hR2 := rankGen_eq_lambert hq1 hz0 hz_all
  have hL := lambert_eq_appellM_combo hq0 hq1 hz0 hjz2 hjz3
  have h1g : 1 + z * hmG z q =
      1 - z⁻¹ * appellM (z⁻¹ ^ 3 * q) (q ^ 3) (z ^ 2) -
        appellM (z⁻¹ ^ 3 * q ^ 2) (q ^ 3) (z ^ 2) := by
    apply mul_left_cancel₀ h1z
    rw [← hR1, hR2, ← hL]
    ring
  set M1 := appellM (z⁻¹ ^ 3 * q) (q ^ 3) (z ^ 2)
  set M2 := appellM (z⁻¹ ^ 3 * q ^ 2) (q ^ 3) (z ^ 2)
  have h1g' : z * hmG z q = -(z⁻¹ * M1) - M2 := by linear_combination h1g
  calc hmG z q = z⁻¹ * (z * hmG z q) := by field_simp [hz0]
    _ = z⁻¹ * (-(z⁻¹ * M1) - M2) := by rw [h1g']
    _ = -z⁻¹ ^ 2 * M1 - z⁻¹ * M2 := by ring

end

end Papers.arxiv_2012_06676
