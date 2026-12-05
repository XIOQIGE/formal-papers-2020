module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murad Alim, "Difference equation for the
   Gromov-Witten potential of the resolved conifold", arXiv:2011.12759,
   https://arxiv.org/abs/2011.12759, DOI: https://doi.org/10.1016/j.geomphys.2022.104688.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ComplexPolylog
public import Papers.arxiv_2011_12759.Potential

/-!
# Formalization Notes Counterexamples and Repairs

This module provides formal counterexamples and sharp repairs under standard Lean axioms for two
published formula discrepancies in Murad Alim, *Difference equation for the Gromov-Witten
potential of the resolved conifold* (`arXiv:2011.12759`, DOI `10.1016/j.geomphys.2022.104688`).

## Main declarations

* `Papers.arxiv_2011_12759.negConstSinSqInvLaurent`: formal Laurent series obtained from
  `(2 sin(s / 2))^{-2}` by flipping the constant term from `+1 / 12` to `-1 / 12`.
* `Papers.arxiv_2011_12759.coeff_two_sinSqSeries_mul_negConstSinSqInvLaurent`,
  `Papers.arxiv_2011_12759.sinSqSeries_mul_negConstSinSqInvLaurent_ne_one`,
  `Papers.arxiv_2011_12759.sinSqSeries_mul_negConstSinSqInvLaurent_ne_one_complex`,
  `Papers.arxiv_2011_12759.coeff_zero_negConstSinSqInvLaurent_ne_conifoldGenusCoeff_one`,
  `Papers.arxiv_2011_12759.sinSqSeries_mul_sinSqInvLaurent_repaired`:
  counterexamples and repair for the constant-term sign discrepancy in Equation (4.3).
* `Papers.arxiv_2011_12759.zeroIndexedPolylogZero`: formal `n = 0`-indexed weight-`0`
  polylogarithm series `∑_{n ≥ 0} X^n`.
* `Papers.arxiv_2011_12759.zeroIndexedPolylogZero_ne_formalPolylog_zero`,
  `Papers.arxiv_2011_12759.zeroIndexedPolylogZero_ne_eulerTheta_li1`,
  `Papers.arxiv_2011_12759.tsum_zeroIndexedPolylogZero_ne_complex_polylog`,
  `Papers.arxiv_2011_12759.zeroIndexedPolylogZero_tsum_ne_complex_polylog`,
  `Papers.arxiv_2011_12759.formalPolylog_one_indexed_repaired`,
  `Papers.arxiv_2011_12759.complexPolylog_one_indexed_repaired`:
  counterexamples and repairs for the lower summation index discrepancy in Equation (2.6).

## Source correspondence

Source file: `main.tex` (`arXiv:2011.12759`):

* Section 4, Proof of Corollary 3, eq. (4.3) (line 246): prints the constant term of the Laurent
  expansion of `(2 sin(s / 2))^{-2}` as `-1 / 12` rather than `+1 / 12`, conflicting both with the
  multiplicative inverse relation `(2 sin(s / 2))^2 · (2 sin(s / 2))^{-2} = 1` and with the
  `g = 1` coefficient `+1 / 12` used immediately below in eq. (4.4) (lines 250-251). Modeled by
  `negConstSinSqInvLaurent`, refuted in `sinSqSeries_mul_negConstSinSqInvLaurent_ne_one` and
  `coeff_zero_negConstSinSqInvLaurent_ne_conifoldGenusCoeff_one`, and repaired in
  `sinSqSeries_mul_sinSqInvLaurent_repaired`.
* Section 2, eq. (2.6) (line 167): prints the lower summation index of `Li_s(z)` as `n = 0` rather
  than `n = 1`. At weight `s = 0` (where `n^0 = 1` for all `n ≥ 0`, with no division by zero), the
  `n = 0`-indexed series has constant term `1`, conflicting with the Euler derivative identity
  `θ_q Li_1(q) = Li_0(q)` of Section 3, eq. (3.2) (line 185) and shifting the analytic value on
  the open unit disk `‖z‖ < 1` by `+1`. Modeled by `zeroIndexedPolylogZero`, refuted in
  `zeroIndexedPolylogZero_ne_eulerTheta_li1` and `tsum_zeroIndexedPolylogZero_ne_complex_polylog`,
  and repaired in `formalPolylog_one_indexed_repaired` and `complexPolylog_one_indexed_repaired`.

## Formalization Notes

Documents and repairs the constant-term sign discrepancy in Section 4, Equation (4.3)
(`main.tex:246`) and the polylogarithm lower summation index discrepancy in Section 2,
Equation (2.6) (`main.tex:167`); see `README.md#formalization-notes`.
-/

public section

open scoped Nat PowerSeries

namespace Papers.arxiv_2011_12759

section LaurentConstantTermSign

variable (A : Type*) [CommRing A] [Algebra ℚ A]

/-- Formal Laurent series obtained from `(2 sin(s / 2))^{-2}` by flipping the constant term from
`+1 / 12` to `-1 / 12` while keeping all other coefficients unchanged. -/
noncomputable def negConstSinSqInvLaurent : LaurentSeries A :=
  LaurentSeries.sinSqInvLaurent A - HahnSeries.C (algebraMap ℚ A (1 / 6 : ℚ))

variable {A}

/-- Definitional expansion of `negConstSinSqInvLaurent`. -/
theorem negConstSinSqInvLaurent_def :
    negConstSinSqInvLaurent A =
      LaurentSeries.sinSqInvLaurent A - HahnSeries.C (algebraMap ℚ A (1 / 6 : ℚ)) := by
  rfl

/-- The constant coefficient of `negConstSinSqInvLaurent A` is `-1 / 12`. -/
@[simp, grind =]
theorem coeff_zero_negConstSinSqInvLaurent :
    (negConstSinSqInvLaurent A).coeff 0 = algebraMap ℚ A (-1 / 12 : ℚ) := by
  rw [negConstSinSqInvLaurent_def, HahnSeries.coeff_sub, LaurentSeries.coeff_zero_sinSqInvLaurent,
    HahnSeries.C_apply, HahnSeries.coeff_single_same, ← map_sub]
  congr 1
  norm_num

/-- Every non-constant coefficient of `negConstSinSqInvLaurent A` agrees with `sinSqInvLaurent A`.
-/
theorem coeff_negConstSinSqInvLaurent_of_ne_zero {m : ℤ} (hm : m ≠ 0) :
    (negConstSinSqInvLaurent A).coeff m = (LaurentSeries.sinSqInvLaurent A).coeff m := by
  rw [negConstSinSqInvLaurent_def, HahnSeries.coeff_sub, HahnSeries.C_apply,
    HahnSeries.coeff_single_of_ne hm, sub_zero]

/-- The polar coefficient `[s^{-2}]` of `negConstSinSqInvLaurent A` is `1`. -/
@[simp, grind =]
theorem coeff_neg_two_negConstSinSqInvLaurent :
    (negConstSinSqInvLaurent A).coeff (-2) = 1 := by
  rw [coeff_negConstSinSqInvLaurent_of_ne_zero (by decide)]
  simp [LaurentSeries.coeff_sinSqInvLaurent]

/-- For `g ≥ 2`, the `[s^{2g - 2}]` coefficient of `negConstSinSqInvLaurent A` equals
`(-1)^{g-1} B_{2g} / (2g (2g - 2)!)`. -/
theorem coeff_two_mul_sub_two_negConstSinSqInvLaurent {g : ℕ} (hg : 2 ≤ g) :
    (negConstSinSqInvLaurent A).coeff (2 * (g : ℤ) - 2) =
      algebraMap ℚ A
        ((-1 : ℚ) ^ (g - 1) * bernoulli (2 * g) / ((2 * g : ℚ) * ((2 * g - 2)! : ℚ))) := by
  rw [coeff_negConstSinSqInvLaurent_of_ne_zero (by omega),
    LaurentSeries.coeff_two_mul_sub_two_sinSqInvLaurent (by omega)]

private lemma coeff_two_sinSqSeries :
    PowerSeries.coeff 2 (PowerSeries.sinSqSeries A) = 1 := by
  have hcos : PowerSeries.coeff 2 (PowerSeries.cos A) = algebraMap ℚ A (-1 / 2 : ℚ) := by
    have hdef : PowerSeries.coeff 2 (PowerSeries.cos A) =
        if Even (2 : ℕ) then algebraMap ℚ A ((-1 : ℚ) ^ (2 / 2) / ((2 : ℕ)! : ℚ)) else 0 :=
      PowerSeries.coeff_mk 2 _
    rw [hdef]
    split_ifs with hev
    · congr 1
    · exact absurd (⟨1, rfl⟩ : Even 2) hev
  rw [PowerSeries.sinSqSeries_eq_two_mul_one_sub_cos,
    show (2 : A⟦X⟧) = PowerSeries.C (2 : A) from rfl,
    PowerSeries.coeff_C_mul, map_sub, PowerSeries.coeff_one,
    ite_eq_right_iff.mpr fun h ↦ absurd h (by decide), hcos, zero_sub,
    (map_ofNat (algebraMap ℚ A) 2).symm, ← map_neg, ← map_mul]
  have hq : (2 : ℚ) * -(-1 / 2 : ℚ) = 1 := by norm_num
  rw [hq, map_one]

/-- Product expansion of `(2 sin(s / 2))^2` against `negConstSinSqInvLaurent A`. -/
theorem sinSqSeries_mul_negConstSinSqInvLaurent_eq :
    HahnSeries.ofPowerSeries ℤ A (PowerSeries.sinSqSeries A) * negConstSinSqInvLaurent A =
      1 - HahnSeries.C (algebraMap ℚ A (1 / 6 : ℚ)) *
        HahnSeries.ofPowerSeries ℤ A (PowerSeries.sinSqSeries A) := by
  rw [negConstSinSqInvLaurent_def, mul_sub, LaurentSeries.sinSqSeries_mul_sinSqInvLaurent,
    mul_comm (HahnSeries.ofPowerSeries ℤ A (PowerSeries.sinSqSeries A))]

/-- Counterexample at degree `2`: multiplying `(2 sin(s / 2))^2` by `negConstSinSqInvLaurent A`
yields coefficient `-1 / 6` at `s^2` instead of `0`. -/
theorem coeff_two_sinSqSeries_mul_negConstSinSqInvLaurent :
    (HahnSeries.ofPowerSeries ℤ A (PowerSeries.sinSqSeries A) *
        negConstSinSqInvLaurent A).coeff 2 =
      algebraMap ℚ A (-1 / 6 : ℚ) := by
  have hone : (1 : LaurentSeries A).coeff 2 = 0 := by simp [HahnSeries.coeff_one]
  rw [sinSqSeries_mul_negConstSinSqInvLaurent_eq, HahnSeries.coeff_sub, hone, HahnSeries.C_apply,
    HahnSeries.coeff_single_mul, sub_zero, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl,
    HahnSeries.ofPowerSeries_apply_coeff, coeff_two_sinSqSeries, mul_one, zero_sub, ← map_neg]
  congr 1
  norm_num

/-- Over any nontrivial `ℚ`-algebra `A`, `negConstSinSqInvLaurent A` fails to be the multiplicative
inverse of `(2 sin(s / 2))^2` in `A⸨s⸩`. -/
theorem sinSqSeries_mul_negConstSinSqInvLaurent_ne_one [Nontrivial A] :
    HahnSeries.ofPowerSeries ℤ A (PowerSeries.sinSqSeries A) * negConstSinSqInvLaurent A ≠ 1 := by
  intro h
  have h2 := congrArg (fun F : LaurentSeries A ↦ F.coeff 2) h
  have hone : (1 : LaurentSeries A).coeff 2 = 0 := by simp [HahnSeries.coeff_one]
  rw [coeff_two_sinSqSeries_mul_negConstSinSqInvLaurent, hone, ← map_zero (algebraMap ℚ A)] at h2
  have hq : (-1 / 6 : ℚ) = 0 := (algebraMap ℚ A).injective h2
  norm_num at hq

/-- Complex specialization of `sinSqSeries_mul_negConstSinSqInvLaurent_ne_one`. -/
theorem sinSqSeries_mul_negConstSinSqInvLaurent_ne_one_complex :
    HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.sinSqSeries ℂ) * negConstSinSqInvLaurent ℂ ≠ 1 :=
  sinSqSeries_mul_negConstSinSqInvLaurent_ne_one

/-- Direct conflict with the genus-`1` resolved-conifold coefficient: the constant term `-1 / 12`
of `negConstSinSqInvLaurent A` does not equal `conifoldGenusCoeff A 1 = 1 / 12`. -/
theorem coeff_zero_negConstSinSqInvLaurent_ne_conifoldGenusCoeff_one [Nontrivial A] :
    (negConstSinSqInvLaurent A).coeff 0 ≠ conifoldGenusCoeff A 1 := by
  rw [coeff_zero_negConstSinSqInvLaurent, conifoldGenusCoeff_one]
  intro h
  have hq : (-1 / 12 : ℚ) = (1 / 12 : ℚ) := (algebraMap ℚ A).injective h
  norm_num at hq

/-- Sharp repair: `LaurentSeries.sinSqInvLaurent A` is the exact multiplicative inverse of
`(2 sin(s / 2))^2` in `A⸨s⸩` and has constant coefficient `+1 / 12`. -/
theorem sinSqSeries_mul_sinSqInvLaurent_repaired :
    HahnSeries.ofPowerSeries ℤ A (PowerSeries.sinSqSeries A) *
        LaurentSeries.sinSqInvLaurent A = 1 ∧
      (LaurentSeries.sinSqInvLaurent A).coeff 0 = algebraMap ℚ A (1 / 12 : ℚ) :=
  ⟨LaurentSeries.sinSqSeries_mul_sinSqInvLaurent, LaurentSeries.coeff_zero_sinSqInvLaurent⟩

end LaurentConstantTermSign

section PolylogLowerIndex

variable (A : Type*) [CommRing A]

/-- Formal `n = 0`-indexed weight-`0` polylogarithm series `∑_{n ≥ 0} X^n ∈ A⟦X⟧`, obtained by
starting the summation at `n = 0` with `n^0 = 1`. -/
def zeroIndexedPolylogZero : A⟦X⟧ :=
  PowerSeries.mk fun _ ↦ (1 : A)

variable {A}

/-- Definitional expansion of `zeroIndexedPolylogZero`. -/
theorem zeroIndexedPolylogZero_def :
    zeroIndexedPolylogZero A = PowerSeries.mk fun _ ↦ (1 : A) := by
  rfl

/-- Every coefficient of `zeroIndexedPolylogZero A` is `1`. -/
@[simp, grind =]
theorem coeff_zeroIndexedPolylogZero (n : ℕ) :
    PowerSeries.coeff n (zeroIndexedPolylogZero A) = 1 := by
  rw [zeroIndexedPolylogZero_def, PowerSeries.coeff_mk]

/-- The constant term of `zeroIndexedPolylogZero A` is `1`. -/
@[simp, grind =]
theorem constantCoeff_zeroIndexedPolylogZero :
    PowerSeries.constantCoeff (zeroIndexedPolylogZero A) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_zeroIndexedPolylogZero]

/-- Over any nontrivial `ℚ`-algebra `A`, the `n = 0`-indexed weight-`0` series disagrees with the
standard `n = 1`-indexed formal polylogarithm `Li_0`. -/
theorem zeroIndexedPolylogZero_ne_formalPolylog_zero [Algebra ℚ A] [Nontrivial A] :
    zeroIndexedPolylogZero A ≠ PowerSeries.formalPolylog A 0 := by
  intro h
  have h0 := congrArg PowerSeries.constantCoeff h
  rw [constantCoeff_zeroIndexedPolylogZero, PowerSeries.constantCoeff_formalPolylog] at h0
  exact one_ne_zero h0

/-- Formal counterexample to `θ_q Li_1 = Li_0` under `n = 0` indexing: over any nontrivial
`ℚ`-algebra `A`, `θ_q(Li_1)` has constant term `0` whereas `zeroIndexedPolylogZero A` has
constant term `1`. -/
theorem zeroIndexedPolylogZero_ne_eulerTheta_li1 [Algebra ℚ A] [Nontrivial A] :
    PowerSeries.eulerTheta A (PowerSeries.formalPolylog A 1) ≠ zeroIndexedPolylogZero A := by
  intro h
  have h0 := congrArg PowerSeries.constantCoeff h
  rw [PowerSeries.eulerTheta_formalPolylog, show (1 : ℤ) - 1 = 0 by rfl,
    PowerSeries.constantCoeff_formalPolylog, constantCoeff_zeroIndexedPolylogZero] at h0
  exact zero_ne_one h0

/-- On the entire open unit disk `‖z‖ < 1`, the `n = 0`-indexed analytic series at weight `s = 0`
exceeds `Complex.polylog 0 z` by `1`. -/
theorem tsum_zeroIndexedPolylogZero_eq_one_add_polylog {z : ℂ} (hz : ‖z‖ < 1) :
    (∑' n : ℕ, PowerSeries.coeff n (zeroIndexedPolylogZero ℂ) * z ^ n /
        ((n : ℂ) ^ (0 : ℂ))) = 1 + Complex.polylog 0 z := by
  have hterm :
      (fun n : ℕ ↦ PowerSeries.coeff n (zeroIndexedPolylogZero ℂ) * z ^ n /
        ((n : ℂ) ^ (0 : ℂ))) = fun n : ℕ ↦ z ^ n := by
    funext n
    rw [coeff_zeroIndexedPolylogZero, one_mul, Complex.cpow_zero, div_one]
  rw [hterm, (summable_geometric_of_norm_lt_one hz).tsum_eq_zero_add, pow_zero,
    Complex.polylog_def]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [Complex.cpow_zero, div_one]

private lemma tsum_zeroIndexedPolylogZero_at_zero :
    (∑' n : ℕ, PowerSeries.coeff n (zeroIndexedPolylogZero ℂ) * (0 : ℂ) ^ n /
        ((n : ℂ) ^ (0 : ℂ))) = 1 := by
  have h0 := tsum_zeroIndexedPolylogZero_eq_one_add_polylog (z := 0) (by simp)
  simpa only [Complex.polylog_zero, add_zero] using h0

/-- Analytic counterexample on the open unit disk: for every `z : ℂ` with `‖z‖ < 1`, the
`n = 0`-indexed weight-`0` series disagrees with `Complex.polylog 0 z`. -/
theorem tsum_zeroIndexedPolylogZero_ne_complex_polylog {z : ℂ} (hz : ‖z‖ < 1) :
    (∑' n : ℕ, PowerSeries.coeff n (zeroIndexedPolylogZero ℂ) * z ^ n /
        ((n : ℂ) ^ (0 : ℂ))) ≠ Complex.polylog 0 z := by
  rw [tsum_zeroIndexedPolylogZero_eq_one_add_polylog hz]
  intro h
  have h1 : (1 : ℂ) = 0 := by linear_combination h
  exact one_ne_zero h1

/-- Analytic counterexample at `z = 0`: evaluating `zeroIndexedPolylogZero ℂ` at `z = 0` sums to
`1`, whereas `Complex.polylog 0 0 = 0`. -/
theorem zeroIndexedPolylogZero_tsum_ne_complex_polylog :
    (∑' n : ℕ, PowerSeries.coeff n (zeroIndexedPolylogZero ℂ) * (0 : ℂ) ^ n /
        ((n : ℂ) ^ (0 : ℂ))) ≠ Complex.polylog 0 0 := by
  rw [tsum_zeroIndexedPolylogZero_at_zero, Complex.polylog_zero]
  exact one_ne_zero

/-- Sharp formal repair: starting the polylogarithm summation at `n = 1` gives `Li_0` zero
constant term and restores `θ_q Li_1 = Li_0`. -/
theorem formalPolylog_one_indexed_repaired [Algebra ℚ A] :
    PowerSeries.eulerTheta A (PowerSeries.formalPolylog A 1) = PowerSeries.formalPolylog A 0 ∧
      PowerSeries.constantCoeff (PowerSeries.formalPolylog A 0) = 0 :=
  ⟨by simp, PowerSeries.constantCoeff_formalPolylog 0⟩

/-- Sharp analytic repair on the open unit disk: `Complex.polylog` (indexed from `n = 1`) vanishes
at `z = 0` and satisfies `z (d/dz) Li_1(z) = Li_0(z)` for every `‖z‖ < 1`. -/
theorem complexPolylog_one_indexed_repaired {z : ℂ} (hz : ‖z‖ < 1) :
    z * deriv (Complex.polylog 1) z = Complex.polylog 0 z ∧ Complex.polylog 0 0 = 0 :=
  ⟨by simpa using Complex.mul_deriv_polylog 1 hz, Complex.polylog_zero 0⟩

end PolylogLowerIndex

end Papers.arxiv_2011_12759
