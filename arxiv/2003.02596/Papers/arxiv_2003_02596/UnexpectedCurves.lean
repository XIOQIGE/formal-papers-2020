module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Kabat, Beata Strycharz-Szemberg,
   "Diminished Fermat-type arrangements and unexpected curves", arXiv:2003.02596v1,
   https://arxiv.org/abs/2003.02596v1, DOI: https://doi.org/10.5802/crmath.77. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.ProjectiveSpace.UnexpectedHypersurface.FatPoints
public import Papers.arxiv_2003_02596.Arrangements
public import Papers.arxiv_2003_02596.DualLinearSystem
public import Papers.arxiv_2003_02596.VanishingIdeals

import Mathlib.Tactic.FinCases

/-!
# Unexpected Curves for Diminished Fermat-Type Arrangements

This module proves the main unexpected-curve theorems of Jakub Kabat and Beata Strycharz-Szemberg,
*Diminished Fermat-type arrangements and unexpected curves* (`arXiv:2003.02596v1`, 2020-03-05;
DOI `10.5802/crmath.77`, 2020-09-14), together with the explicit degree-`7` and degree-`5`
formulas, arrangement-singularity bridge, independent-condition checks, and joint non-vacuity
witnesses.

## Main declarations

- `unexpectedCurvePoly_mem_vanishingIdeal`: `γ_{m, v} ∈ I(Z_m)` for every `m ≥ 1`.
- `unexpectedCurvePoly_three_eq` and `bmssDualPoly_three_eq`: explicit degree-`7` and degree-`5`
  formulas for `γ_P(x : y : z)` and `γ_Q(a : b : c)`.
- `hasUnexpectedCurve_diminishedPoints`, `hasUnexpectedCurve_diminishedPoints_ge_three`, and
  `hasUnexpectedCurve_diminishedPoints_three`: `Z_m` has `U(2m + 1, 3)` for every `m ≥ 2` (and in
  particular `m ≥ 3` and `m = 3`).
- `setOf_two_le_lineCount_L3_eq_diminishedPoints_three`: the singular locus of `L3 ε` equals `Z₃`.
- `imposesIndependentConditions_diminishedPoints_two` and
  `not_imposesIndependentConditions_diminishedPoints_four`: `Z₂` imposes independent conditions in
  degree `5` while `Z₄` fails independence in degree `9` while retaining `U(9, 3)`.
- `unexpectedCurvePoly_witness_mem_inf` and `dualLinearSystem_witness_mem_inf`: joint non-vacuity
  witnesses for the primary and dual linear systems.

## Source correspondence

- `unexpectedCurvePoly_three_eq`, `hasUnexpectedCurve_diminishedPoints_three`: Section 2,
  Eq. (6) and Theorem 4.
- `bmssDualPoly_three_eq`: Section 2.1, displayed degree-`5` formula for `γ_Q(a : b : c)`.
- `hasUnexpectedCurve_diminishedPoints_ge_three`: Section 3, Theorem 8.
- `setOf_two_le_lineCount_L3_eq_diminishedPoints_three`: Section 2 (Eq. (2)).

## Formalization notes

- At `m = 1`, `dualGenPoly 1` has base point `[1 : 1 : 1]`
  (`not_isBasePointFreeHomogeneous_dualGenPoly_one`), documenting the missing `2 ≤ m` condition in
  Section 3.1 and Lemma 9 (`Diminished_Fermat.tex:362-382`). See `Papers.arxiv_2003_02596.Errata`
  and `README.md#formalization-notes`.

All definitions and theorems are verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2003_02596

open MvPolynomial
open PaperLib
open scoped LinearAlgebra.Projectivization

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### 1. Explicit formulas and ideal membership -/

/-- For every `m ≥ 1` and `v : Fin 3 → ℂ`, the unexpected curve polynomial
`unexpectedCurvePoly m v` lies in the vanishing ideal `I(Z_m)`. -/
theorem unexpectedCurvePoly_mem_vanishingIdeal {m : ℕ} (hm : 1 ≤ m) (v : Fin 3 → ℂ) :
    unexpectedCurvePoly m v ∈ Projectivization.vanishingIdeal (diminishedPoints m) := by
  rw [vanishingIdeal_diminishedPoints_eq_span hm, unexpectedCurvePoly_def]
  exact Ideal.sum_mem _ fun k _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)

/-- Explicit degree-`7` expression for `unexpectedCurvePoly 3 ![a, b, c]` in terms of the six
ideal generators `zGenPoly 3` of `I(Z₃)`. -/
theorem unexpectedCurvePoly_three_eq (a b c : ℂ) :
    unexpectedCurvePoly 3 ![a, b, c] =
      MvPolynomial.C (a ^ 2 * (5 * c ^ 3 - a ^ 3)) * zGenPoly 3 0 +
      MvPolynomial.C (b ^ 2 * (b ^ 3 - 5 * c ^ 3)) * zGenPoly 3 1 +
      MvPolynomial.C (c ^ 2 * (c ^ 3 - 5 * a ^ 3)) * zGenPoly 3 2 +
      MvPolynomial.C (c ^ 2 * (5 * b ^ 3 - c ^ 3)) * zGenPoly 3 3 +
      MvPolynomial.C (5 * b ^ 2 * (a ^ 3 - c ^ 3)) * zGenPoly 3 4 +
      MvPolynomial.C (5 * a ^ 2 * (c ^ 3 - b ^ 3)) * zGenPoly 3 5 := by
  rw [unexpectedCurvePoly_def, Fin.sum_univ_six]
  simp only [dualGenPoly_apply, dualGenPolyR_def]
  dsimp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  simp only [map_mul, map_sub, map_pow, eval_C, eval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]

/-- Explicit degree-`5` nine-term expression for the BMSS dual polynomial
`bmssDualPoly 3 ![x, y, z]`. -/
theorem bmssDualPoly_three_eq (x y z : ℂ) :
    bmssDualPoly 3 ![x, y, z] =
      MvPolynomial.C (x * (z ^ 6 - y ^ 6)) * MvPolynomial.X 0 ^ 5 +
      MvPolynomial.C (y * (x ^ 6 - z ^ 6)) * MvPolynomial.X 1 ^ 5 +
      MvPolynomial.C (z * (y ^ 6 - x ^ 6)) * MvPolynomial.X 2 ^ 5 +
      MvPolynomial.C (5 * y * (x ^ 3 + z ^ 3) * (y ^ 3 + z ^ 3)) *
        MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 2 -
      MvPolynomial.C (5 * x * (x ^ 3 + z ^ 3) * (y ^ 3 + z ^ 3)) *
        MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 3 -
      MvPolynomial.C (5 * z * (x ^ 3 + y ^ 3) * (z ^ 3 + y ^ 3)) *
        MvPolynomial.X 0 ^ 3 * MvPolynomial.X 2 ^ 2 +
      MvPolynomial.C (5 * x * (x ^ 3 + y ^ 3) * (z ^ 3 + y ^ 3)) *
        MvPolynomial.X 0 ^ 2 * MvPolynomial.X 2 ^ 3 +
      MvPolynomial.C (5 * z * (x ^ 3 + y ^ 3) * (x ^ 3 + z ^ 3)) *
        MvPolynomial.X 1 ^ 3 * MvPolynomial.X 2 ^ 2 -
      MvPolynomial.C (5 * y * (x ^ 3 + y ^ 3) * (x ^ 3 + z ^ 3)) *
        MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 ^ 3 := by
  rw [bmssDualPoly_def, bmssDualPolyR_def]
  dsimp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

/-! ### 2. Unexpected curves `U(2m + 1, 3)` and `U(7, 3)` -/

/-- For every `m ≥ 2`, the diminished Fermat point set `Z_m` admits an unexpected curve of degree
`2 * m + 1` with multiplicity `3` at a general point (`U(2m + 1, 3)` property). -/
theorem hasUnexpectedCurve_diminishedPoints {m : ℕ} (hm : 2 ≤ m) :
    Projectivization.HasUnexpectedCurve (diminishedPoints m) (2 * m + 1) 3 := by
  rw [Projectivization.hasUnexpectedCurve_iff]
  refine Projectivization.hasUnexpectedHypersurface_of_pderiv_pderiv_eval_eq_zero
    (by omega : 2 ≤ 2 * m + 1) (diminishedPoints m)
    (le_of_eq (by
      rw [finrank_idealHomogPiece_vanishingIdeal_diminishedPoints hm,
        Projectivization.fatPointConditions_two_three]))
    (zGenPoly m) (zGenPoly_isHomogeneous m)
    (fun k ↦ by
      rw [vanishingIdeal_diminishedPoints_eq_span (by omega : 1 ≤ m)]
      exact Ideal.subset_span ⟨k, rfl⟩)
    (linearIndependent_zGenPoly hm)
    (dualGenPoly m) (isBasePointFreeHomogeneous_dualGenPoly hm)
    (fun v i j ↦ by
      simpa [unexpectedCurvePoly_def] using
        eval_pderiv_pderiv_unexpectedCurvePoly_eq_zero hm v i j)

/-- For every `m ≥ 3`, the diminished Fermat point set `Z_m` has the `U(2m + 1, 3)` property. -/
theorem hasUnexpectedCurve_diminishedPoints_ge_three {m : ℕ} (hm : 3 ≤ m) :
    Projectivization.HasUnexpectedCurve (diminishedPoints m) (2 * m + 1) 3 :=
  hasUnexpectedCurve_diminishedPoints (by omega)

/-- The `30`-point set `Z = Z₃` has the `U(7, 3)` property. -/
theorem hasUnexpectedCurve_diminishedPoints_three :
    Projectivization.HasUnexpectedCurve (diminishedPoints 3) 7 3 :=
  hasUnexpectedCurve_diminishedPoints_ge_three (by decide : 3 ≤ 3)

/-! ### 3. Arrangement bridge, independent conditions, sharpness, and non-vacuity -/

/-- The complete intersection grid `W₆ = fermatGrid 6` consists of `36` points. -/
theorem fermatGrid_six_ncard : (fermatGrid 6).ncard = 36 := by
  simpa using fermatGrid_ncard (by decide : 1 ≤ 6)

/-- The complete intersection grid `W₃ = fermatGrid 3` consists of `9` points. -/
theorem fermatGrid_three_ncard : (fermatGrid 3).ncard = 9 := by
  simpa using fermatGrid_ncard (by decide : 1 ≤ 3)

/-- For any primitive `3`-rd root of unity `ε`, the singular points of the `9`-line arrangement
`L3 ε` (points lying on at least `2` lines of `L3 ε`) are precisely `Z = diminishedPoints 3`. -/
theorem setOf_two_le_lineCount_L3_eq_diminishedPoints_three {ε : ℂ} (hε : IsPrimitiveRoot ε 3) :
    {P : ℙ ℂ (Fin 3 → ℂ) | 2 ≤ lineCount (L3 ε) P} = diminishedPoints 3 := by
  ext P
  simp only [Set.mem_ofPred_eq, mem_diminishedPoints_iff, diminishedGrid_def]
  have hle := lineCount_L3_le_three hε P
  constructor
  · intro h2
    rcases Nat.eq_or_lt_of_le hle with h3 | hlt
    · exact Or.inr ((mem_coordPoints_iff_lineCount_L3_eq_three hε P).mpr h3)
    · have h2eq : lineCount (L3 ε) P = 2 := by omega
      left
      rw [show (2 * 3 : ℕ) = 6 by decide, ← setOf_lineCount_L3_eq_two hε]
      exact h2eq
  · rintro (hY | hX)
    · rw [show (2 * 3 : ℕ) = 6 by decide, ← setOf_lineCount_L3_eq_two hε] at hY
      exact le_of_eq hY.symm
    · rw [(mem_coordPoints_iff_lineCount_L3_eq_three hε P).mp hX]
      decide

/-- In the `m = 2` case, the `15`-point set `Z₂` imposes independent conditions on forms of
degree `5` (`21 - 15 = 6`). -/
theorem imposesIndependentConditions_diminishedPoints_two :
    Projectivization.ImposesIndependentConditions (diminishedPoints 2) 5 := by
  rw [Projectivization.imposesIndependentConditions_iff_finrank_idealHomogPiece]
  refine ⟨diminishedPoints_finite (by decide : 1 ≤ 2), ?_⟩
  have hfr := finrank_idealHomogPiece_vanishingIdeal_diminishedPoints (by decide : 2 ≤ 2)
  rw [show 2 * 2 + 1 = 5 by decide] at hfr
  have hcard : (diminishedPoints 2).ncard = 15 := by
    simpa using diminishedPoints_ncard (by decide : 1 ≤ 2)
  have hch : Nat.choose (2 + 5) 2 = 21 := by decide
  rw [hfr, hcard, hch]
  norm_num

/-- In the `m = 4` case, the `51`-point set `Z₄` does not impose independent conditions on forms
of degree `9` (`55 - 51 = 4 ≠ 6`), even though `Z₄` still has the `U(9, 3)` property. -/
theorem not_imposesIndependentConditions_diminishedPoints_four :
    ¬ Projectivization.ImposesIndependentConditions (diminishedPoints 4) 9 := by
  rw [Projectivization.imposesIndependentConditions_iff_finrank_idealHomogPiece]
  rintro ⟨_, heq⟩
  have hfr := finrank_idealHomogPiece_vanishingIdeal_diminishedPoints (by decide : 2 ≤ 4)
  rw [show 2 * 4 + 1 = 9 by decide] at hfr
  have hcard : (diminishedPoints 4).ncard = 51 := by
    simpa using diminishedPoints_ncard (by decide : 1 ≤ 4)
  have hch : Nat.choose (2 + 9) 2 = 55 := by decide
  rw [hfr, hcard, hch] at heq
  norm_num at heq

/-- Sharpness at `m = 1`: the six degree-`1` dual generators `dualGenPoly 1` vanish simultaneously
at `[1 : 1 : 1]`, so base-point-freeness fails for `m = 1`. -/
theorem not_isBasePointFreeHomogeneous_dualGenPoly_one :
    ¬ MvPolynomial.IsBasePointFreeHomogeneous 1 (dualGenPoly 1) := by
  intro h
  have hv : (![(1 : ℂ), 1, 1] : Fin 3 → ℂ) ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 0)
  apply h.eval_ne_zero hv
  ext k
  rw [dualGenPoly_apply, dualGenPolyR_def]
  fin_cases k <;> simp

/-- Joint non-vacuity witness for `hasUnexpectedCurve_diminishedPoints`: for every `m ≥ 2` and
every `P : ℙ²(ℂ)`, `unexpectedCurvePoly m P.rep` is a nonzero degree-`(2m + 1)` form lying
simultaneously in `[I(Z_m)]_{2m + 1}` and `[I_P^3]_{2m + 1}`. -/
theorem unexpectedCurvePoly_witness_mem_inf {m : ℕ} (hm : 2 ≤ m) (P : ℙ ℂ (Fin 3 → ℂ)) :
    unexpectedCurvePoly m P.rep ≠ 0 ∧
      (⟨unexpectedCurvePoly m P.rep, unexpectedCurvePoly_isHomogeneous m P.rep⟩ :
          MvPolynomial.homogeneousSubmodule (Fin 3) ℂ (2 * m + 1)) ∈
        MvPolynomial.idealHomogPiece (Projectivization.vanishingIdeal (diminishedPoints m))
            (2 * m + 1) ⊓
          MvPolynomial.idealHomogPiece (Projectivization.fatPointIdeal P 3) (2 * m + 1) := by
  refine ⟨unexpectedCurvePoly_ne_zero hm P, ⟨?_, ?_⟩⟩
  · exact (MvPolynomial.mem_idealHomogPiece_iff).mpr
      (unexpectedCurvePoly_mem_vanishingIdeal (by omega : 1 ≤ m) P.rep)
  · exact (MvPolynomial.mem_idealHomogPiece_iff).mpr
      (unexpectedCurvePoly_mem_fatPointIdeal hm P)

/-- Joint non-vacuity witness for `dualLinearSystem m`: for every `m ≥ 2`, at `Q₀ = [1 : 1 : 0]`
outside `Z_m`, `bmssDualPoly m Q₀.rep` is a nonzero form in
`dualLinearSystem m ⊓ [I_{Q₀}^3]_{2m - 1}`. -/
theorem dualLinearSystem_witness_mem_inf {m : ℕ} (hm : 2 ≤ m) :
    ∃ Q₀ : ℙ ℂ (Fin 3 → ℂ),
      Q₀ ∉ diminishedPoints m ∧
      bmssDualPoly m Q₀.rep ≠ 0 ∧
      (⟨bmssDualPoly m Q₀.rep, bmssDualPoly_isHomogeneous m Q₀.rep⟩ :
          MvPolynomial.homogeneousSubmodule (Fin 3) ℂ (2 * m - 1)) ∈
        dualLinearSystem m ⊓
          MvPolynomial.idealHomogPiece (Projectivization.fatPointIdeal Q₀ 3) (2 * m - 1) := by
  have hv : (![(1 : ℂ), 1, 0] : Fin 3 → ℂ) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  let Q₀ : ℙ ℂ (Fin 3 → ℂ) := Projectivization.mk ℂ ![1, 1, 0] hv
  have hQ₀_not : Q₀ ∉ diminishedPoints m := by
    intro hmem
    have hz := (forall_eval_zGenPoly_eq_zero_iff (by omega : 1 ≤ m) Q₀).mpr hmem 0
    obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ ![1, 1, 0] hv
    have hev : eval Q₀.rep (zGenPoly m 0) =
        (c : ℂ) ^ (2 * m + 1) * eval ![1, 1, 0] (zGenPoly m 0) := by
      rw [← hc, Units.smul_def, (zGenPoly_isHomogeneous m 0).eval_smul]
    have h0' : eval (![(1 : ℂ), 1, 0]) (zGenPoly m 0) = 1 := by
      rw [zGenPoly_apply, zGenPolyR_def]
      simp [show 2 * m ≠ 0 by omega]
    rw [hz, h0', mul_one] at hev
    exact pow_ne_zero (2 * m + 1) c.ne_zero hev.symm
  refine ⟨Q₀, hQ₀_not, bmssDualPoly_ne_zero_of_notMem_diminishedPoints hm hQ₀_not, ⟨?_, ?_⟩⟩
  · exact bmssDualPoly_mem_dualLinearSystem (by omega : 1 ≤ m) Q₀.rep
  · exact (MvPolynomial.mem_idealHomogPiece_iff).mpr (bmssDualPoly_mem_fatPointIdeal hm Q₀)

end Papers.arxiv_2003_02596
