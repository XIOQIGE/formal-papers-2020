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
public import Papers.arxiv_2012_06676.DysonMod5
public import Papers.arxiv_2012_06676.Mod7
public import Papers.arxiv_2012_06676.RamanujanMod5Parts

import PaperLib.NumberTheory.QSeries.ThetaDissection
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Papers.arxiv_2012_06676.JbaPowerSeries
import Papers.arxiv_2012_06676.RankGenFuncBasic
import Papers.arxiv_2012_06676.RankIds24
import Papers.arxiv_2012_06676.ThetaDissections5

/-!
# Ramanujan's Mod $5$ Rank Identity and Remaining Paper Statements

This module completes Section 4 of Frank Garvan's paper *"A new approach to the Dyson rank
conjectures"* (`arXiv:2012.06676`), deriving the $5$-dissection components $R_0(X)$ and $R_3(X)$
of $R(\zeta_5; X)$ (`eq:R05id`, `eq:R35id`) and Ramanujan's Lost Notebook mod $5$ rank identity
(`eq:Ramid5`), together with the $z = 1$ corollary of `rankid2` (`main.tex:589–598`) and the
formal statement and dissection equivalence of Dyson's mod $7$ rank conjecture (`eq:Dysonconj7`,
`main.tex:1537–1540`). All proofs use standard Lean axioms only.

## Main definitions and results

* `ramA5PS`, `ramB5PS`, `ramC5PS`, `ramD5PS`: the four modular products $A, B, C, D$
  in Ramanujan's mod $5$ rank identity (`main.tex:1215–1218`).
* `eq_Rtwidzqdis`, `eq_U50left`, `eq_U54left`: $5$-dissection expansion of
  $\widetilde{R}(\zeta_5, X)$ and extraction of $U_{5,0}$ and $U_{5,4}$.
* `eq_R05id`, `eq_R35id`: formulas for $R_0(X)$ and $R_3(X)$ in terms of $J_5, J_{5,1}, J_{5,2}$
  and Ramanujan's series $\phi(X), \psi(X)$.
* `eq_Ramid5`: Ramanujan's Lost Notebook mod $5$ rank identity (`eq:Ramid5`).
* `eq_rankid2_one_remark`: the $z = 1$ corollary $(X; X)_\infty^2 (X; X^2)_\infty = \cdots$ from
  Section 2 (`main.tex:589–598`).
* `DysonRankConjectureMod7`, `dysonMod7_iff_dissect_eq_zero`: Dyson's mod $7$ rank conjecture
  (`eq:Dysonconj7`) and its equivalence with $U_{7,5}(R(\zeta_7; X)) = 0$.
-/

namespace Papers.arxiv_2012_06676

open scoped BigOperators PowerSeries.WithPiTopology
open PowerSeries

public section

/-! ### Section 1: Modular Products $A, B, C, D$ in Ramanujan's Mod $5$ Identity -/

/-- Ramanujan's modular product
$A(X) = \frac{(X^2, X^3, X^5; X^5)_\infty}{(X, X^4; X^5)_\infty^2}
= \frac{J_5^2 J_{5,2}}{J_{5,1}^2}$ (`main.tex:1215`). -/
noncomputable def ramA5PS : ℂ⟦X⟧ :=
  JbPS 5 ^ 2 * JbaPS 5 2 * invOfUnit (JbaPS 5 1) 1 ^ 2

theorem ramA5PS_def :
    ramA5PS = JbPS 5 ^ 2 * JbaPS 5 2 * invOfUnit (JbaPS 5 1) 1 ^ 2 := by rfl

/-- Ramanujan's modular product
$B(X) = \frac{(X^5; X^5)_\infty}{(X, X^4; X^5)_\infty} = \frac{J_5^2}{J_{5,1}}$
(`main.tex:1216`). -/
noncomputable def ramB5PS : ℂ⟦X⟧ :=
  JbPS 5 ^ 2 * invOfUnit (JbaPS 5 1) 1

theorem ramB5PS_def :
    ramB5PS = JbPS 5 ^ 2 * invOfUnit (JbaPS 5 1) 1 := by rfl

/-- Ramanujan's modular product
$C(X) = \frac{(X^5; X^5)_\infty}{(X^2, X^3; X^5)_\infty} = \frac{J_5^2}{J_{5,2}}$
(`main.tex:1217`). -/
noncomputable def ramC5PS : ℂ⟦X⟧ :=
  JbPS 5 ^ 2 * invOfUnit (JbaPS 5 2) 1

theorem ramC5PS_def :
    ramC5PS = JbPS 5 ^ 2 * invOfUnit (JbaPS 5 2) 1 := by rfl

/-- Ramanujan's modular product
$D(X) = \frac{(X, X^4, X^5; X^5)_\infty}{(X^2, X^3; X^5)_\infty^2}
= \frac{J_{5,1} J_5^2}{J_{5,2}^2}$ (`main.tex:1218`). -/
noncomputable def ramD5PS : ℂ⟦X⟧ :=
  JbaPS 5 1 * JbPS 5 ^ 2 * invOfUnit (JbaPS 5 2) 1 ^ 2

theorem ramD5PS_def :
    ramD5PS = JbaPS 5 1 * JbPS 5 ^ 2 * invOfUnit (JbaPS 5 2) 1 ^ 2 := by rfl

/-! ### Section 2: $5$-Dissection of $\widetilde{R}(\zeta_5, X)$ and Formulas for $R_0, R_3$ -/

private lemma zeta5_inv_sq_eq : zeta5⁻¹ ^ 2 = (zeta5 ^ 2)⁻¹ := inv_pow zeta5 2

private lemma zeta5_sq_combo : (zeta5 ^ 2) ^ 2 + (zeta5 ^ 2)⁻¹ ^ 2 = zeta5 + zeta5 ^ 4 := by
  have hinv2 : (zeta5 ^ 2)⁻¹ = zeta5 ^ 3 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 zeta5_ne_zero)
    rw [mul_inv_cancel₀ (pow_ne_zero 2 zeta5_ne_zero), ← pow_add,
      show (2 : ℕ) + 3 = 5 by decide, zeta5_pow_five]
  rw [hinv2]
  have h6 : zeta5 ^ 6 = zeta5 := by
    rw [show (6 : ℕ) = 5 + 1 by decide, pow_add, zeta5_pow_five, pow_one, one_mul]
  calc (zeta5 ^ 2) ^ 2 + (zeta5 ^ 3) ^ 2 = zeta5 ^ 4 + zeta5 ^ 6 := by ring
    _ = zeta5 + zeta5 ^ 4 := by rw [h6, add_comm]

private lemma rankGenSeries_zeta5_dissect :
    rankGenSeries zeta5 =
      PowerSeries.expand 5 (by decide) (R5q 0) +
        X * PowerSeries.expand 5 (by decide) (JbPS 5 ^ 2 * invOfUnit (JbaPS 5 1) 1) +
        X ^ 2 * C (zeta5 + zeta5 ^ 4) *
          PowerSeries.expand 5 (by decide) (JbPS 5 ^ 2 * invOfUnit (JbaPS 5 2) 1) +
        X ^ 3 * PowerSeries.expand 5 (by decide) (R5q 3) := by
  have hsum := sum_Ustar_eq (by decide : (5 : ℕ) ≠ 0) (rankGenSeries zeta5)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one] at hsum
  simp only [Ustar_def, NeZero.ne 5, ↓reduceDIte, ← R5q_def] at hsum
  have h1 := eq_R1_q_prodform
  have h2 := eq_R2_q_prodform
  have hinv1 : zeta5⁻¹ = zeta5 ^ 4 := by
    apply mul_left_cancel₀ zeta5_ne_zero
    rw [mul_inv_cancel₀ zeta5_ne_zero, ← pow_succ', zeta5_pow_five]
  rw [hinv1] at h2
  have h4 := eq_DRC5a
  rw [← hsum, h1, h2, h4]
  simp only [map_zero, mul_zero, add_zero, pow_zero, one_mul, pow_one, map_mul, expand_C]
  ring

/-- Garvan's Eq. `(eq:Rtwidzqdis)` (`main.tex:1460–1466`):
$$\widetilde{R}(\zeta_5, X) = (1+\zeta_5)\bigl(J_{25,10} + X(\zeta_5+\zeta_5^4)J_{25,5}\bigr)
  \Bigl(R_0(X^5) + X \frac{J_{25}^2}{J_{25,5}} + X^2 (\zeta_5+\zeta_5^4)\frac{J_{25}^2}{J_{25,10}}
  + X^3 R_3(X^5)\Bigr).$$ -/
theorem eq_Rtwidzqdis :
    RtwidPS zeta5 =
      C (1 + zeta5) * (JbaPS 25 10 + X * C (zeta5 + zeta5 ^ 4) * JbaPS 25 5) *
        (PowerSeries.expand 5 (by decide) (R5q 0) +
          X * PowerSeries.expand 5 (by decide) (JbPS 5 ^ 2 * invOfUnit (JbaPS 5 1) 1) +
          X ^ 2 * C (zeta5 + zeta5 ^ 4) *
            PowerSeries.expand 5 (by decide) (JbPS 5 ^ 2 * invOfUnit (JbaPS 5 2) 1) +
          X ^ 3 * PowerSeries.expand 5 (by decide) (R5q 3)) := by
  have hprim2 : IsPrimitiveRoot (zeta5 ^ 2) 5 := isPrimitiveRoot_zeta5.pow_of_coprime 2 (by decide)
  have hdiss := eq_5diss1_of_isPrimitiveRoot hprim2
  rw [zeta5_sq_combo] at hdiss
  rw [RtwidPS_def, mul_assoc (C (1 + zeta5)), mul_assoc (C (1 + zeta5)), zeta5_inv_sq_eq,
    hdiss, rankGenSeries_zeta5_dissect]
  ring

/-- Garvan's Eq. `(eq:U50left)` (`main.tex:1470`):
$$U_{5,0}\bigl(\widetilde{R}(\zeta_5, X)\bigr) = (1 + \zeta_5) J_{5,2} R_0(X).$$ -/
theorem eq_U50left :
    PowerSeries.dissect 5 0 (RtwidPS zeta5) = C (1 + zeta5) * JbaPS 5 2 * R5q 0 := by
  have h5 : (5 : ℕ) ≠ 0 := NeZero.ne 5
  set A0 := JbaPS 5 2
  set A1 := C (zeta5 + zeta5 ^ 4) * JbaPS 5 1
  set B0 := R5q 0
  set B1 := JbPS 5 ^ 2 * invOfUnit (JbaPS 5 1) 1
  set B2 := C (zeta5 + zeta5 ^ 4) * (JbPS 5 ^ 2 * invOfUnit (JbaPS 5 2) 1)
  set B3 := R5q 3
  have hexp : RtwidPS zeta5 =
      X ^ 0 * PowerSeries.expand 5 h5 (C (1 + zeta5) * A0 * B0) +
      X ^ 1 * PowerSeries.expand 5 h5 (C (1 + zeta5) * (A0 * B1 + A1 * B0)) +
      X ^ 2 * PowerSeries.expand 5 h5 (C (1 + zeta5) * (A0 * B2 + A1 * B1)) +
      X ^ 3 * PowerSeries.expand 5 h5 (C (1 + zeta5) * (A0 * B3 + A1 * B2)) +
      X ^ 4 * PowerSeries.expand 5 h5 (C (1 + zeta5) * A1 * B3) := by
    rw [eq_Rtwidzqdis]
    have h25_10 : JbaPS 25 10 = PowerSeries.expand 5 h5 A0 := by
      simpa [A0] using (expand_JbaPS (a := 2) h5 h5).symm
    have h25_5 : JbaPS 25 5 = PowerSeries.expand 5 h5 (JbaPS 5 1) := by
      simpa using (expand_JbaPS (a := 1) h5 h5).symm
    rw [h25_10, h25_5]
    simp only [A1, B0, B1, B2, B3, map_mul, map_add, expand_C, pow_zero, one_mul, pow_one]
    ring
  rw [hexp, dissect_add, dissect_add, dissect_add, dissect_add,
    dissect_X_pow_mul_expand h5 (by decide) (by decide),
    dissect_X_pow_mul_expand h5 (by decide) (by decide),
    dissect_X_pow_mul_expand h5 (by decide) (by decide),
    dissect_X_pow_mul_expand h5 (by decide) (by decide),
    dissect_X_pow_mul_expand h5 (by decide) (by decide)]
  simp only [↓reduceIte, show (0 : ℕ) ≠ 1 by decide, show (0 : ℕ) ≠ 2 by decide,
    show (0 : ℕ) ≠ 3 by decide, show (0 : ℕ) ≠ 4 by decide, add_zero, A0, B0]

/-- Companion $U_{5,4}$ extraction from Eq. `(eq:Rtwidzqdis)` (`main.tex:1478`):
$$U_{5,4}\bigl(\widetilde{R}(\zeta_5, X)\bigr)
  = (1 + \zeta_5)(\zeta_5 + \zeta_5^4) J_{5,1} R_3(X).$$ -/
theorem eq_U54left :
    PowerSeries.dissect 5 4 (RtwidPS zeta5) =
      C ((1 + zeta5) * (zeta5 + zeta5 ^ 4)) * JbaPS 5 1 * R5q 3 := by
  have h5 : (5 : ℕ) ≠ 0 := NeZero.ne 5
  set A0 := JbaPS 5 2
  set A1 := C (zeta5 + zeta5 ^ 4) * JbaPS 5 1
  set B0 := R5q 0
  set B1 := JbPS 5 ^ 2 * invOfUnit (JbaPS 5 1) 1
  set B2 := C (zeta5 + zeta5 ^ 4) * (JbPS 5 ^ 2 * invOfUnit (JbaPS 5 2) 1)
  set B3 := R5q 3
  have hexp : RtwidPS zeta5 =
      X ^ 0 * PowerSeries.expand 5 h5 (C (1 + zeta5) * A0 * B0) +
      X ^ 1 * PowerSeries.expand 5 h5 (C (1 + zeta5) * (A0 * B1 + A1 * B0)) +
      X ^ 2 * PowerSeries.expand 5 h5 (C (1 + zeta5) * (A0 * B2 + A1 * B1)) +
      X ^ 3 * PowerSeries.expand 5 h5 (C (1 + zeta5) * (A0 * B3 + A1 * B2)) +
      X ^ 4 * PowerSeries.expand 5 h5 (C (1 + zeta5) * A1 * B3) := by
    rw [eq_Rtwidzqdis]
    have h25_10 : JbaPS 25 10 = PowerSeries.expand 5 h5 A0 := by
      simpa [A0] using (expand_JbaPS (a := 2) h5 h5).symm
    have h25_5 : JbaPS 25 5 = PowerSeries.expand 5 h5 (JbaPS 5 1) := by
      simpa using (expand_JbaPS (a := 1) h5 h5).symm
    rw [h25_10, h25_5]
    simp only [A1, B0, B1, B2, B3, map_mul, map_add, expand_C, pow_zero, one_mul, pow_one]
    ring
  rw [hexp, dissect_add, dissect_add, dissect_add, dissect_add,
    dissect_X_pow_mul_expand h5 (by decide) (by decide),
    dissect_X_pow_mul_expand h5 (by decide) (by decide),
    dissect_X_pow_mul_expand h5 (by decide) (by decide),
    dissect_X_pow_mul_expand h5 (by decide) (by decide),
    dissect_X_pow_mul_expand h5 (by decide) (by decide)]
  simp only [↓reduceIte, show (4 : ℕ) ≠ 0 by decide, show (4 : ℕ) ≠ 1 by decide,
    show (4 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 3 by decide, zero_add, A1, B3, map_mul]
  ring

private lemma one_add_zeta5_ne_zero : (1 + zeta5 : ℂ) ≠ 0 := by
  intro h
  have h2 : zeta5 = -1 := by linear_combination h
  have h5 := zeta5_pow_five
  rw [h2] at h5
  norm_num at h5

private lemma zeta5_add_four_ne_zero : (zeta5 + zeta5 ^ 4 : ℂ) ≠ 0 := by
  intro h
  have hmul : zeta5 * (zeta5 + zeta5 ^ 4) = 0 := by rw [h, mul_zero]
  have h2 : zeta5 ^ 2 + 1 = 0 := by
    linear_combination hmul - zeta5_pow_five
  have h3 : (zeta5 ^ 2 - 1) * (zeta5 ^ 2 + 1) = zeta5 ^ 4 - 1 := by ring
  rw [h2, mul_zero] at h3
  have h4 : zeta5 ^ 4 = 1 := by linear_combination -h3
  have h5 : zeta5 = 1 := by
    have hz : zeta5 * zeta5 ^ 4 = 1 := by rw [← pow_succ', zeta5_pow_five]
    rw [h4, mul_one] at hz
    exact hz
  exact zeta5_ne_one h5

private lemma zeta5_pows_reduce :
    zeta5 ^ 6 = zeta5 ∧ zeta5 ^ 7 = zeta5 ^ 2 ∧ zeta5 ^ 8 = zeta5 ^ 3 ∧
      zeta5 ^ 9 = zeta5 ^ 4 ∧ zeta5 ^ 12 = zeta5 ^ 2 := by
  have h6 : zeta5 ^ 6 = zeta5 := by
    rw [show (6 : ℕ) = 5 + 1 by decide, pow_add, zeta5_pow_five, pow_one, one_mul]
  have h7 : zeta5 ^ 7 = zeta5 ^ 2 := by
    rw [show (7 : ℕ) = 5 + 2 by decide, pow_add, zeta5_pow_five, one_mul]
  have h8 : zeta5 ^ 8 = zeta5 ^ 3 := by
    rw [show (8 : ℕ) = 5 + 3 by decide, pow_add, zeta5_pow_five, one_mul]
  have h9 : zeta5 ^ 9 = zeta5 ^ 4 := by
    rw [show (9 : ℕ) = 5 + 4 by decide, pow_add, zeta5_pow_five, one_mul]
  have h12 : zeta5 ^ 12 = zeta5 ^ 2 := by
    rw [show (12 : ℕ) = 5 + 7 by decide, pow_add, zeta5_pow_five, one_mul, h7]
  exact ⟨h6, h7, h8, h9, h12⟩

/-- Garvan's Eq. `(eq:R05id)` (`main.tex:1253–1255`):
$$R_0(X) = \frac{J_5^2 J_{5,2}}{J_{5,1}^2} + (\zeta_5^4 + \zeta_5 - 2)\phi(X).$$ -/
theorem eq_R05id :
    R5q 0 =
      JbPS 5 ^ 2 * JbaPS 5 2 * invOfUnit (JbaPS 5 1) 1 ^ 2 +
        C (zeta5 ^ 4 + zeta5 - 2) * ramanujanPhi5PS := by
  have heq := eq_U50left.symm.trans eq_U50
  have hu : IsUnit (C (1 + zeta5) * JbaPS 5 2) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_mul, constantCoeff_C,
      constantCoeff_JbaPS (by decide) (by decide), mul_one]
    exact isUnit_iff_ne_zero.mpr one_add_zeta5_ne_zero
  apply hu.mul_left_cancel
  have hcyc : -(2 + 2 * zeta5 + zeta5 ^ 3) = (1 + zeta5) * (zeta5 ^ 4 + zeta5 - 2) := by
    ring_nf
    rw [zeta5_pow_five]
    linear_combination (-1 : ℂ) * zeta5_cyclotomic
  calc C (1 + zeta5) * JbaPS 5 2 * R5q 0
      = C (1 + zeta5) * JbPS 5 ^ 2 * JbaPS 5 2 ^ 2 * invOfUnit (JbaPS 5 1) 1 ^ 2 -
          C (2 + 2 * zeta5 + zeta5 ^ 3) * (RtwidQ15PS - JbaPS 5 2) := heq
    _ = C (1 + zeta5) * JbPS 5 ^ 2 * JbaPS 5 2 ^ 2 * invOfUnit (JbaPS 5 1) 1 ^ 2 +
          C (-(2 + 2 * zeta5 + zeta5 ^ 3)) * (JbaPS 5 2 * ramanujanPhi5PS) := by
          rw [eq_Rtwidq15, mul_add, mul_one, add_sub_cancel_left, map_neg]; ring
    _ = C (1 + zeta5) * JbaPS 5 2 *
          (JbPS 5 ^ 2 * JbaPS 5 2 * invOfUnit (JbaPS 5 1) 1 ^ 2 +
            C (zeta5 ^ 4 + zeta5 - 2) * ramanujanPhi5PS) := by
          rw [hcyc, map_mul]; ring

/-- Garvan's Eq. `(eq:R35id)` (`main.tex:1257–1261`):
$$R_3(X) = -(\zeta_5^4 + \zeta_5)\frac{J_{5,1} J_5^2}{J_{5,2}^2}
  + (2\zeta_5^3 + 2\zeta_5^2 + 1)\frac{\psi(X)}{X}.$$ -/
theorem eq_R35id :
    R5q 3 =
      C (-(zeta5 ^ 4 + zeta5)) * JbaPS 5 1 * JbPS 5 ^ 2 * invOfUnit (JbaPS 5 2) 1 ^ 2 +
        C (2 * zeta5 ^ 3 + 2 * zeta5 ^ 2 + 1) * ramanujanPsi5DivXPS := by
  have heq := eq_U54left.symm.trans eq_U54
  have hu : IsUnit (C ((1 + zeta5) * (zeta5 + zeta5 ^ 4)) * JbaPS 5 1) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_mul, constantCoeff_C,
      constantCoeff_JbaPS (by decide) (by decide), mul_one]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero one_add_zeta5_ne_zero zeta5_add_four_ne_zero)
  apply hu.mul_left_cancel
  obtain ⟨h6, h7, h8, h9, _⟩ := zeta5_pows_reduce
  have hcyc1 : zeta5 ^ 2 + zeta5 ^ 4 =
      ((1 + zeta5) * (zeta5 + zeta5 ^ 4)) * (-(zeta5 ^ 4 + zeta5)) := by
    ring_nf
    rw [zeta5_pow_five, h6, h8, h9]
    linear_combination (2 : ℂ) * zeta5_cyclotomic
  have hcyc2 : 2 + 2 * zeta5 + zeta5 ^ 3 =
      -(((1 + zeta5) * (zeta5 + zeta5 ^ 4)) * (2 * zeta5 ^ 3 + 2 * zeta5 ^ 2 + 1)) := by
    ring_nf
    rw [zeta5_pow_five, h6, h7, h8]
    linear_combination (5 : ℂ) * zeta5_cyclotomic
  have hC1 : C (zeta5 ^ 2 + zeta5 ^ 4) =
      C ((1 + zeta5) * (zeta5 + zeta5 ^ 4)) * C (-(zeta5 ^ 4 + zeta5)) := by
    rw [hcyc1, map_mul]
  have hC2 : C (2 + 2 * zeta5 + zeta5 ^ 3) =
      -(C ((1 + zeta5) * (zeta5 + zeta5 ^ 4)) * C (2 * zeta5 ^ 3 + 2 * zeta5 ^ 2 + 1)) := by
    rw [hcyc2, map_neg, map_mul]
  calc C ((1 + zeta5) * (zeta5 + zeta5 ^ 4)) * JbaPS 5 1 * R5q 3
      = C (zeta5 ^ 2 + zeta5 ^ 4) * JbPS 5 ^ 2 * JbaPS 5 1 ^ 2 *
          invOfUnit (JbaPS 5 2) 1 ^ 2 -
          C (2 + 2 * zeta5 + zeta5 ^ 3) * (JbaPS 5 1 * ramanujanPsi5DivXPS) := heq
    _ = C ((1 + zeta5) * (zeta5 + zeta5 ^ 4)) * JbaPS 5 1 *
          (C (-(zeta5 ^ 4 + zeta5)) * JbaPS 5 1 * JbPS 5 ^ 2 * invOfUnit (JbaPS 5 2) 1 ^ 2 +
            C (2 * zeta5 ^ 3 + 2 * zeta5 ^ 2 + 1) * ramanujanPsi5DivXPS) := by
          rw [hC1, hC2]; ring

/-! ### Section 3: Ramanujan's Lost Notebook Mod $5$ Rank Identity (`eq:Ramid5`) -/

/-- Ramanujan's Lost Notebook mod $5$ rank identity (Eq. `(eq:Ramid5)`, `main.tex:1205–1210`):
$$R(\zeta_5; X) = A(X^5) + (\zeta_5 + \zeta_5^{-1} - 2)\phi(X^5) + X B(X^5)
  + (\zeta_5 + \zeta_5^{-1}) X^2 C(X^5)
  - (\zeta_5 + \zeta_5^{-1}) X^3 \Bigl\{ D(X^5)
    - (\zeta_5^2 + \zeta_5^{-2} - 2)\frac{\psi(X^5)}{X^5} \Bigr\},$$
where $\psi(X^5)/X^5$ is `PowerSeries.expand 5 _ ramanujanPsi5DivXPS`. -/
theorem eq_Ramid5 :
    rankGenSeries zeta5 =
      PowerSeries.expand 5 (by decide) ramA5PS +
        C (zeta5 + zeta5⁻¹ - 2) * PowerSeries.expand 5 (by decide) ramanujanPhi5PS +
        X * PowerSeries.expand 5 (by decide) ramB5PS +
        C (zeta5 + zeta5⁻¹) * X ^ 2 * PowerSeries.expand 5 (by decide) ramC5PS -
        C (zeta5 + zeta5⁻¹) * X ^ 3 *
          (PowerSeries.expand 5 (by decide) ramD5PS -
            C (zeta5 ^ 2 + zeta5⁻¹ ^ 2 - 2) *
              PowerSeries.expand 5 (by decide) ramanujanPsi5DivXPS) := by
  have hinv1 : zeta5⁻¹ = zeta5 ^ 4 := by
    apply mul_left_cancel₀ zeta5_ne_zero
    rw [mul_inv_cancel₀ zeta5_ne_zero, ← pow_succ', zeta5_pow_five]
  obtain ⟨h6, _, _, h9, h12⟩ := zeta5_pows_reduce
  have hcoeff3 : -(zeta5 + zeta5⁻¹) * -(zeta5 ^ 2 + zeta5⁻¹ ^ 2 - 2) =
      2 * zeta5 ^ 3 + 2 * zeta5 ^ 2 + 1 := by
    rw [hinv1]
    ring_nf
    rw [h6, h9, h12]
    linear_combination (-1 : ℂ) * zeta5_cyclotomic
  have hC3 : C (2 * zeta5 ^ 3 + 2 * zeta5 ^ 2 + 1) =
      -C (zeta5 + zeta5⁻¹) * -C (zeta5 ^ 2 + zeta5⁻¹ ^ 2 - 2) := by
    rw [← hcoeff3, map_mul, map_neg, map_neg]
  rw [rankGenSeries_zeta5_dissect, eq_R05id, eq_R35id, ramA5PS_def, ramB5PS_def, ramC5PS_def,
    ramD5PS_def]
  simp only [map_add, map_sub, map_neg, map_mul, expand_C, hC3, hinv1, add_comm (zeta5 ^ 4) zeta5]
  ring

/-! ### Section 4: Section 2 Remark ($z = 1$ of `rankid2`) and Mod-$7$ Dissection Equivalence -/

/-- Remark (`main.tex:589–598`): setting $z = 1$ in `rankid2` yields
$$(X; X)_\infty^2 (X; X^2)_\infty
  = \sum_{n=0}^\infty \sum_{j=-n}^n (-1)^j X^{n(3n+1)/2 - j^2}(1 - X^{2n+1}).$$ -/
theorem eq_rankid2_one_remark :
    JbPS 1 ^ 2 * qPochInfPS X (X ^ 2) =
      ∑' n : ℕ, ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        C ((-1 : ℂ) ^ j) *
          X ^ ((n * (3 * n + 1) / 2 : ℕ) - j.natAbs ^ 2) * (1 - X ^ (2 * n + 1)) := by
  have hpow : ∀ n : ℕ, (X : ℂ⟦X⟧) * (X ^ 2) ^ n = X ^ (2 * n + 1) := fun n => by
    rw [← pow_mul, ← pow_succ', add_comm (2 * n) 1]
  have hprod : qPochInfPS X (X ^ 2) * JbPS 2 = JbPS 1 := by
    rw [qPochInfPS_def, JbPS_eq_expand (by decide : (2 : ℕ) ≠ 0),
      JbPS_eq_expand (by decide : (1 : ℕ) ≠ 0), PowerSeries.expand_one]
    simp_rw [hpow]
    exact PowerSeries.tprod_one_sub_odd_mul_expand_two
  have hu : IsUnit (JbPS 2) := by
    rw [JbPS_eq_expand (by decide : (2 : ℕ) ≠ 0)]
    exact PowerSeries.isUnit_expand_pentagonalSeries ℂ (by decide)
  rw [← eq_T4EHRid]
  apply hu.mul_right_cancel
  calc JbPS 1 ^ 2 * qPochInfPS X (X ^ 2) * JbPS 2
      = JbPS 1 ^ 2 * (qPochInfPS X (X ^ 2) * JbPS 2) := by ring
    _ = JbPS 1 ^ 2 * JbPS 1 := by rw [hprod]
    _ = theta4PS * JbPS 2 * JbPS 1 := by rw [theta4PS_mul_JbPS_two]
    _ = theta4PS * JbPS 1 * JbPS 2 := by ring

/-- Dyson's mod-$7$ rank conjecture (`conj:DRC`, Eq. `(eq:Dysonconj7)`, `main.tex:281–283`),
stated as a `Prop` (not proved in Garvan `arXiv:2012.06676`; see Section 5,
  `main.tex:1611–1615`). -/
def DysonRankConjectureMod7 : Prop :=
  ∀ (n : ℕ) (r : ℤ), 7 * rankCountMod r 7 (7 * n + 5) = Fintype.card (Nat.Partition (7 * n + 5))

theorem DysonRankConjectureMod7_def :
    DysonRankConjectureMod7 ↔
      ∀ (n : ℕ) (r : ℤ),
        7 * rankCountMod r 7 (7 * n + 5) = Fintype.card (Nat.Partition (7 * n + 5)) :=
  Iff.rfl

private lemma rankCountMod_eq_emod7 (r : ℤ) (n : ℕ) :
    rankCountMod r 7 n = rankCountMod ((r % (7 : ℤ)).toNat : ℤ) 7 n := by
  rw [rankCountMod_def, rankCountMod_def]
  congr 1; ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [Int.toNat_of_nonneg (Int.emod_nonneg r (by decide))]
  exact ⟨fun h => h.trans (Int.mod_modEq r 7).symm, fun h => h.trans (Int.mod_modEq r 7)⟩

private lemma nat_eq_of_sum_zeta7_eq_zero {c : ℕ → ℕ}
    (h : ∑ r ∈ Finset.range 7, (c r : ℂ) * zeta7 ^ r = 0) :
    ∀ r ∈ Finset.range 7, c r = c 0 := by
  have hp : Nat.Prime 7 := by decide
  have : Fact (7 : ℕ).Prime := ⟨hp⟩
  let P : Polynomial ℚ := ∑ r ∈ Finset.range 7, Polynomial.C (c r : ℚ) * Polynomial.X ^ r
  have haeval : Polynomial.aeval zeta7 P = 0 := by
    simp only [P, map_sum, map_mul, Polynomial.aeval_X_pow, map_natCast]; exact h
  have hdvd : minpoly ℚ zeta7 ∣ P := minpoly.dvd ℚ zeta7 haeval
  have hmin : minpoly ℚ zeta7 = Polynomial.cyclotomic 7 ℚ :=
    (isPrimitiveRoot_zeta7.minpoly_eq_cyclotomic_of_irreducible
      (Polynomial.cyclotomic.irreducible_rat hp.pos)).symm
  rw [hmin] at hdvd
  obtain ⟨Q, hPQ⟩ := hdvd
  have hcyc : Polynomial.cyclotomic 7 ℚ = ∑ r ∈ Finset.range 7, Polynomial.X ^ r :=
    Polynomial.cyclotomic_prime ℚ 7
  have hdeg_cyc : (Polynomial.cyclotomic 7 ℚ).natDegree = 6 := by
    rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime hp]
  have hdeg_P : P.natDegree ≤ 6 := by
    refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_le]; refine ⟨Nat.zero_le _, fun r hr => ?_⟩
    rw [Finset.mem_range] at hr
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    rw [Polynomial.natDegree_X_pow]; omega
  have hcoeff_P : ∀ r ∈ Finset.range 7, P.coeff r = (c r : ℚ) := fun r hr => by
    change (Polynomial.lcoeff ℚ r) P = (c r : ℚ)
    simp only [P, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single r]
    · simp
    · intro j _ hne; simp [hne.symm]
    · intro hnot; exact absurd hr hnot
  have hQ_const : Q = Polynomial.C (Q.coeff 0) := by
    by_cases hQ0 : Q = 0
    · simp [hQ0]
    · have hdeg_add : (Polynomial.cyclotomic 7 ℚ).natDegree + Q.natDegree = P.natDegree := by
        rw [hPQ, Polynomial.natDegree_mul (Polynomial.cyclotomic_ne_zero 7 ℚ) hQ0]
      exact Polynomial.eq_C_of_natDegree_eq_zero (by omega)
  have hcoeff_eq : ∀ r ∈ Finset.range 7, (c r : ℚ) = Q.coeff 0 := fun r hr => by
    rw [← hcoeff_P r hr, hPQ, hQ_const, hcyc, Polynomial.coeff_mul_C]
    have hsum : (∑ x ∈ Finset.range 7, (Polynomial.X : Polynomial ℚ) ^ x).coeff r = 1 := by
      change (Polynomial.lcoeff ℚ r) (∑ x ∈ Finset.range 7, (Polynomial.X : Polynomial ℚ) ^ x) = 1
      simp only [map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single r]
      · simp
      · intro j _ hne; simp [hne.symm]
      · intro hnot; exact absurd hr hnot
    rw [hsum, one_mul, Polynomial.coeff_C_zero]
  intro r hr
  exact Nat.cast_injective
    ((hcoeff_eq r hr).trans (hcoeff_eq 0 (Finset.mem_range.mpr (by decide))).symm)

/-- Equivalence between Dyson's mod-$7$ rank conjecture (`eq:Dysonconj7`) and the vanishing
$U_{7,5}(R(\zeta_7; X)) = R_5(X) = 0$ (`main.tex:1537–1540`). -/
theorem dysonMod7_iff_dissect_eq_zero :
    DysonRankConjectureMod7 ↔ R7q 5 = 0 := by
  rw [DysonRankConjectureMod7_def, R7q_def, PowerSeries.ext_iff]
  simp only [PowerSeries.coeff_dissect, coeff_rankGenSeries_zeta7, map_zero]
  constructor
  · intro h n
    have heq : ∀ r ∈ Finset.range 7,
        (rankCountMod (r : ℤ) 7 (7 * n + 5) : ℂ) * zeta7 ^ r =
          (rankCountMod 0 7 (7 * n + 5) : ℂ) * zeta7 ^ r := by
      intro r _
      have h1 := h n (r : ℤ)
      have h0 := h n 0
      congr 1
      exact_mod_cast (by omega : rankCountMod (r : ℤ) 7 (7 * n + 5) = rankCountMod 0 7 (7 * n + 5))
    calc ∑ r ∈ Finset.range 7, (rankCountMod (r : ℤ) 7 (7 * n + 5) : ℂ) * zeta7 ^ r
        = ∑ r ∈ Finset.range 7, (rankCountMod 0 7 (7 * n + 5) : ℂ) * zeta7 ^ r :=
          Finset.sum_congr rfl heq
      _ = (rankCountMod 0 7 (7 * n + 5) : ℂ) *
            (1 + zeta7 + zeta7 ^ 2 + zeta7 ^ 3 + zeta7 ^ 4 + zeta7 ^ 5 + zeta7 ^ 6) := by
          simp only [Finset.sum_range_succ]; ring
      _ = 0 := by rw [zeta7_cyclotomic, mul_zero]
  · intro h n r
    have heq := nat_eq_of_sum_zeta7_eq_zero (h n)
    rw [rankCountMod_eq_emod7 r (7 * n + 5)]
    have hlt : (r % (7 : ℤ)).toNat < 7 := by
      have := Int.emod_nonneg r (by decide : (7 : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos r (by decide : (0 : ℤ) < 7)
      omega
    have hr0 := heq (r % (7 : ℤ)).toNat (Finset.mem_range.mpr hlt)
    rw [← sum_rankCountMod_eq_card_partition (by decide : 0 < 7) (7 * n + 5), hr0]
    calc 7 * rankCountMod 0 7 (7 * n + 5)
        = ∑ _j ∈ Finset.range 7, rankCountMod 0 7 (7 * n + 5) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ = ∑ j ∈ Finset.range 7, rankCountMod (j : ℤ) 7 (7 * n + 5) :=
          Finset.sum_congr rfl fun j hj => (heq j hj).symm

end

end Papers.arxiv_2012_06676
