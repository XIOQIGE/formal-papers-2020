/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Rodríguez-Cuadrado, Jesús San
   Martín, "The Takagi Curve and the $\beta$-Cantor Function from Mechanical Laws",
   arXiv:2012.01005, https://arxiv.org/abs/2012.01005. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_01005.CantorIterations
public import Papers.arxiv_2012_01005.Dimension
public import Papers.arxiv_2012_01005.HorizontalAsymptotics

import Mathlib.Analysis.SpecialFunctions.Sqrt


/-!
# Source Statement Discrepancy Counterexamples

This module provides compiling Lean 4 disproofs on genuine physical binary tree trusses
(`IsPhysicalTruss T`) for every discrepancy in `arXiv:2012.01005v1` documented in
`README.md#formalization-notes`:

1. **Eqs. (24)–(27) [TeX `\label{eq:28}`–`\label{eq:31}`]** (`vertical.tex`, `a = 16`):
   spurious factor `1 / a` in the linear-in-`P` vertical bending term.
2. **Eq. (37b) [TeX `\label{eq:43b}`]** (`horizontal.tex`, `a = 8`): spurious `1 - 1 / 16^P`
   (instead of `1 - (1/2)^P`) and sign error on the `C_{P, 1}` term.
3. **Eq. (40b) [TeX `\label{eq:46b}`]** (`horizontal.tex`, `u = 4`): missing `- P` inside
   `2 C_{P, 1} - P`.
4. **Eqs. (43), (45), (46), (47), (48), (50), (51), (54) [TeX `\label{eq:49}`, `\label{eq:51}`–
   `\label{eq:54}`, `\label{eq:60}`]** (`horizontal.tex`):
   sign errors on the axial `- P / (4 E A)` term (Eq. (46) [TeX `\label{eq:52}`]) and shear
   `C_{P, ·}` terms (Eqs. (43), (45), (47), (48), (50), (51), (54)).
5. **Eq. (56b) [TeX `\label{eq:62b}`]** (`horizontal.tex`, `a = 4 u`, `A = 6 I / (5 L^2)`):
   boundary convergence at fixed node `w_P = 1` when `a = 16, v < 4`.
6. **Eq. (57c) [TeX `\label{eq:63c}`]** (`horizontal.tex`, `u = v`, `E A u = G A^* v`):
   boundary convergence at fixed node `w_P = 2` for `a = 26 + 2 * √105 > 16`.
7. **Eq. (58b) [TeX `\label{eq:64b}`]** (`horizontal.tex`, general regime): accidental
   cancellation of the leading `2^P` growth terms at fixed `w_P = 1` when `a ≥ 16, u ≥ 4`
   without any of Cancellation Cases 1–3 (`a = 32, u = 8, A = 2 I / L^2`).
8. **Eq. (61) [TeX `\label{eq:67}`]** (`horizontal.tex`, midpoint `x = 1/2`): limit of rescaled
   finite sums at `x = 1/2` is the left endpoint `t` of the central gap plateau `[t, 1 - t]`
   rather than `1 - t`.
9. **Eqs. (60)–(61) [TeX `\label{eq:66}`–`\label{eq:67}`]** (`horizontal.tex`, supercritical
   `8 < a < 16`): `betaCantorRightInverse (a / 16)` fails to be injective on `[0, 1]` (e.g.
   at `a = 8 (√5 - 1)` where `t = (√5 - 1)/2` gives equal values at `1/2` and `3/8`), so
   no left inverse exists on `[0, 1]`.
10. **Eqs. (62)–(65) [TeX `\label{eq:68}`–`\label{eq:70}`, `D_\Psi + 1/D_C = 2`]**
    (`dimension.tex`): separation of the geometric fractal-dimension regimes for the Takagi graph
    (`1 < a < 8` vs `8 ≤ a < 16`) and middle-`β` Cantor set (`β < 0` and `D_C > 1` for
    `8 < a < 16`).

## Source correspondence

- `vertical.tex`
  (Eqs. (24)–(27) [TeX `\label{eq:28}`–`\label{eq:31}`]).
- `horizontal.tex` (Eqs. (37b), (40b), (43), (45)–(48),
  (50)–(51), (54), (56b), (57c), (58b), (60)–(61) [TeX `\label{eq:43b}`,
  `\label{eq:51}`–`\label{eq:54}`, `\label{eq:56}`–`\label{eq:57}`,
  `\label{eq:66}`–`\label{eq:67}`]).
- `dimension.tex`
  (Eqs. (62)–(65) [TeX `\label{eq:68}`–`\label{eq:70}`, `D_\Psi + 1/D_C = 2`]).
-/

@[expose] public section

open Filter Topology

namespace Papers.arxiv_2012_01005

section CounterexampleTrusses

private noncomputable def trussWith (P : ℕ) (a u v : ℝ) : BinaryTreeTruss :=
  { benchmarkTruss P with inertiaRatio := a, areaRatio := u, shearAreaRatio := v }

private lemma trussWith_levels (P : ℕ) (a u v : ℝ) : (trussWith P a u v).levels = P := rfl
private lemma trussWith_inertiaRatio (P : ℕ) (a u v : ℝ) :
    (trussWith P a u v).inertiaRatio = a := rfl
private lemma trussWith_areaRatio (P : ℕ) (a u v : ℝ) :
    (trussWith P a u v).areaRatio = u := rfl
private lemma trussWith_shearAreaRatio (P : ℕ) (a u v : ℝ) :
    (trussWith P a u v).shearAreaRatio = v := rfl

private lemma isPhysicalTruss_trussWith {P : ℕ} (hP : 0 < P) {a u v : ℝ}
    (ha : 1 < a) (hu : 1 < u) (hv : 1 < v) :
    IsPhysicalTruss (trussWith P a u v) := by
  have hB := isPhysicalTruss_benchmarkTruss hP
  exact ⟨hB.levels_pos, hB.barLength_pos, hB.angle_pos, hB.angle_lt_half_pi,
    hB.youngModulus_pos, hB.shearModulus_pos, hB.inertia_pos, ha,
    hB.area_pos, hu, hB.shearArea_pos, hv⟩

private noncomputable def symShearTruss (P : ℕ) (a u : ℝ) : BinaryTreeTruss :=
  { levels := P
    barLength := 1 / 2
    angle := Real.pi / 3
    youngModulus := 10 ^ 10
    shearModulus := 5 * 10 ^ 8
    inertia := 1 / 1000
    inertiaRatio := a
    area := 1 / 100
    areaRatio := u
    shearArea := 1 / 5
    shearAreaRatio := u }

private lemma isPhysicalTruss_symShearTruss {P : ℕ} (hP : 0 < P) {a u : ℝ}
    (ha : 1 < a) (hu : 1 < u) :
    IsPhysicalTruss (symShearTruss P a u) := by
  have hB := isPhysicalTruss_benchmarkTruss hP
  exact ⟨hP, by norm_num [symShearTruss], hB.angle_pos, hB.angle_lt_half_pi,
    by norm_num [symShearTruss], by norm_num [symShearTruss], by norm_num [symShearTruss],
    ha, by norm_num [symShearTruss], hu, by norm_num [symShearTruss], hu⟩

private lemma symShearTruss_cancel_uv (P : ℕ) (a u : ℝ) :
    (symShearTruss P a u).areaRatio = (symShearTruss P a u).shearAreaRatio ∧
    (symShearTruss P a u).youngModulus * (symShearTruss P a u).area *
        (symShearTruss P a u).areaRatio =
      (symShearTruss P a u).shearModulus * (symShearTruss P a u).shearArea *
        (symShearTruss P a u).shearAreaRatio := by
  refine ⟨rfl, ?_⟩
  simp only [symShearTruss]; norm_num

private noncomputable def cancelAuTruss (P : ℕ) : BinaryTreeTruss :=
  { benchmarkTruss P with
    inertia := 1 / 1000
    inertiaRatio := 16
    area := 6 * (1 / 1000 : ℝ) / (5 * (1 / 2 : ℝ) ^ 2)
    areaRatio := 4
    shearArea := 1 / 100
    shearAreaRatio := 3 }

private lemma isPhysicalTruss_cancelAuTruss {P : ℕ} (hP : 0 < P) :
    IsPhysicalTruss (cancelAuTruss P) := by
  have hB := isPhysicalTruss_benchmarkTruss hP
  refine ⟨hB.levels_pos, hB.barLength_pos, hB.angle_pos, hB.angle_lt_half_pi,
    hB.youngModulus_pos, hB.shearModulus_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals dsimp [cancelAuTruss]; norm_num

private noncomputable def rootUvTruss (P : ℕ) : BinaryTreeTruss :=
  symShearTruss P (26 + 2 * Real.sqrt 105) 3

private lemma rootUvTruss_inertiaRatio_gt_16 (P : ℕ) :
    16 < (rootUvTruss P).inertiaRatio := by
  have hs : 0 ≤ Real.sqrt 105 := Real.sqrt_nonneg 105
  change 16 < 26 + 2 * Real.sqrt 105; linarith

private lemma isPhysicalTruss_rootUvTruss {P : ℕ} (hP : 0 < P) :
    IsPhysicalTruss (rootUvTruss P) := by
  have hs : 0 ≤ Real.sqrt 105 := Real.sqrt_nonneg 105
  exact isPhysicalTruss_symShearTruss hP (by linarith) (by norm_num)

private noncomputable def noCancelFixedOneTruss (P : ℕ) : BinaryTreeTruss :=
  { levels := P
    barLength := 1 / 2
    angle := Real.pi / 3
    youngModulus := 10 ^ 10
    shearModulus := 5 * 10 ^ 8
    inertia := 1 / 1000
    inertiaRatio := 32
    area := 2 * (1 / 1000 : ℝ) / (1 / 2 : ℝ) ^ 2
    areaRatio := 8
    shearArea := 1 / 100
    shearAreaRatio := 2 }

private lemma isPhysicalTruss_noCancelFixedOneTruss {P : ℕ} (hP : 0 < P) :
    IsPhysicalTruss (noCancelFixedOneTruss P) := by
  have hB := isPhysicalTruss_benchmarkTruss hP
  exact ⟨hP, by norm_num [noCancelFixedOneTruss], hB.angle_pos, hB.angle_lt_half_pi,
    by norm_num [noCancelFixedOneTruss], by norm_num [noCancelFixedOneTruss],
    by norm_num [noCancelFixedOneTruss], by norm_num [noCancelFixedOneTruss],
    by norm_num [noCancelFixedOneTruss], by norm_num [noCancelFixedOneTruss],
    by norm_num [noCancelFixedOneTruss], by norm_num [noCancelFixedOneTruss]⟩

private noncomputable def goldenSupercriticalTruss (P : ℕ) : BinaryTreeTruss :=
  { benchmarkTruss P with inertiaRatio := 8 * (Real.sqrt 5 - 1) }

private lemma goldenSupercriticalTruss_inertiaRatio_bounds :
    8 < 8 * (Real.sqrt 5 - 1) ∧ 8 * (Real.sqrt 5 - 1) < 16 := by
  have h2 : (2 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h3 : Real.sqrt 5 < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  constructor <;> linarith

private lemma isPhysicalTruss_goldenSupercriticalTruss {P : ℕ} (hP : 0 < P) :
    IsPhysicalTruss (goldenSupercriticalTruss P) := by
  have hB := isPhysicalTruss_benchmarkTruss hP
  have h8 : 8 < 8 * (Real.sqrt 5 - 1) := goldenSupercriticalTruss_inertiaRatio_bounds.1
  exact ⟨hB.levels_pos, hB.barLength_pos, hB.angle_pos, hB.angle_lt_half_pi,
    hB.youngModulus_pos, hB.shearModulus_pos, hB.inertia_pos,
    by dsimp [goldenSupercriticalTruss]; linarith,
    hB.area_pos, hB.one_lt_areaRatio, hB.shearArea_pos, hB.one_lt_shearAreaRatio⟩

private lemma verticalBending_pos (T : BinaryTreeTruss) [hT : IsPhysicalTruss T] :
    0 < T.cosAngle ^ 2 * T.barLength ^ 3 / (T.youngModulus * T.inertia) := by
  have := T.cosAngle_pos; have := hT.barLength_pos
  have := hT.youngModulus_pos; have := hT.inertia_pos; positivity

private lemma horizontalCommon_pos (T : BinaryTreeTruss) [hT : IsPhysicalTruss T] :
    0 < 2 * T.cosAngle * T.sinAngle * T.barLength := by
  have := T.cosAngle_pos; have := T.sinAngle_pos; have := hT.barLength_pos; positivity

private lemma sawtooth_coord_one (P : ℕ) : sawtooth (horizontalNodeCoord P 1) = 0 := by
  rw [horizontalNodeCoord_def]
  simp [sawtooth_def, Real.distToNat_zero]

private lemma partial_two_two_pos {r : ℝ} (hr : 0 < r) :
    0 < Real.dyadicPowerSeriesPartial 2 r (sawtooth (horizontalNodeCoord 2 2)) := by
  have hcoord : horizontalNodeCoord 2 2 = 1 / 3 := by
    rw [horizontalNodeCoord_def]; norm_num
  have hsaw : sawtooth (horizontalNodeCoord 2 2) = 1 / 3 := by
    rw [hcoord, sawtooth_def, Real.distToNat_eq_of_mem_Icc_zero_half ⟨by norm_num, by norm_num⟩]
  rw [hsaw, Real.dyadicPowerSeriesPartial_def, Finset.sum_range_succ, Finset.sum_range_one]
  have hd1 : Real.dyadicDigit (1 / 3 : ℝ) 1 = 0 := by
    simpa using Real.dyadicDigit_third 0
  have hd2 : Real.dyadicDigit (1 / 3 : ℝ) 2 = 1 := by
    simpa using Real.dyadicDigit_third 1
  rw [hd1, hd2]
  norm_num; positivity

end CounterexampleTrusses

/-! ### Disproofs for Vertical Displacements: Eqs. (24)–(27)
[TeX `\label{eq:28}`–`\label{eq:31}`] -/

section VerticalErrata

/-- Counterexample to printed Eqs. (24)–(27) [TeX `\label{eq:28}`–`\label{eq:31}`] (`vertical.tex`),
showing that the literal printed right-hand side containing the extra factor `1 / a` in
`(5 c^2 L^3 P) / (12 E I a)` strictly disagrees with `verticalDisplacement` on physical `a = 16`
trusses across all four `(u, v)` subcases (`u, v ∈ {3, 4}`). -/
theorem erratum_eq28_to_31_printed_false :
    ∃ (T28 T29 T30 T31 : BinaryTreeTruss),
      IsPhysicalTruss T28 ∧ T28.inertiaRatio = 16 ∧ T28.areaRatio ≠ 4 ∧ T28.shearAreaRatio ≠ 4 ∧
        verticalDisplacement T28 1 ≠
          (5 * T28.cosAngle ^ 2 * T28.barLength ^ 3 * (T28.levels : ℝ)) /
              (12 * T28.youngModulus * T28.inertia * T28.inertiaRatio) -
            (T28.cosAngle ^ 2 * T28.barLength ^ 3) / (T28.youngModulus * T28.inertia) *
              takagiPartialAt 1 T28.levels (verticalNodeCoord T28.levels 1) +
            (2 * T28.sinAngle ^ 2 * T28.barLength) / (T28.youngModulus * T28.area * T28.areaRatio) *
              ((1 - (T28.areaRatio / 4) ^ T28.levels) / (4 / T28.areaRatio - 1)) +
            (2 * T28.cosAngle ^ 2 * T28.barLength) /
                (T28.shearModulus * T28.shearArea * T28.shearAreaRatio) *
              ((1 - (T28.shearAreaRatio / 4) ^ T28.levels) / (4 / T28.shearAreaRatio - 1)) ∧
      IsPhysicalTruss T29 ∧ T29.inertiaRatio = 16 ∧ T29.areaRatio ≠ 4 ∧ T29.shearAreaRatio = 4 ∧
        verticalDisplacement T29 1 ≠
          (5 * T29.cosAngle ^ 2 * T29.barLength ^ 3 * (T29.levels : ℝ)) /
              (12 * T29.youngModulus * T29.inertia * T29.inertiaRatio) -
            (T29.cosAngle ^ 2 * T29.barLength ^ 3) / (T29.youngModulus * T29.inertia) *
              takagiPartialAt 1 T29.levels (verticalNodeCoord T29.levels 1) +
            (2 * T29.sinAngle ^ 2 * T29.barLength) / (T29.youngModulus * T29.area * T29.areaRatio) *
              ((1 - (T29.areaRatio / 4) ^ T29.levels) / (4 / T29.areaRatio - 1)) +
            (T29.cosAngle ^ 2 * T29.barLength * (T29.levels : ℝ)) /
              (2 * T29.shearModulus * T29.shearArea) ∧
      IsPhysicalTruss T30 ∧ T30.inertiaRatio = 16 ∧ T30.areaRatio = 4 ∧ T30.shearAreaRatio ≠ 4 ∧
        verticalDisplacement T30 1 ≠
          (5 * T30.cosAngle ^ 2 * T30.barLength ^ 3 * (T30.levels : ℝ)) /
              (12 * T30.youngModulus * T30.inertia * T30.inertiaRatio) -
            (T30.cosAngle ^ 2 * T30.barLength ^ 3) / (T30.youngModulus * T30.inertia) *
              takagiPartialAt 1 T30.levels (verticalNodeCoord T30.levels 1) +
            (T30.sinAngle ^ 2 * T30.barLength * (T30.levels : ℝ)) /
              (2 * T30.youngModulus * T30.area) +
            (2 * T30.cosAngle ^ 2 * T30.barLength) /
                (T30.shearModulus * T30.shearArea * T30.shearAreaRatio) *
              ((1 - (T30.shearAreaRatio / 4) ^ T30.levels) / (4 / T30.shearAreaRatio - 1)) ∧
      IsPhysicalTruss T31 ∧ T31.inertiaRatio = 16 ∧ T31.areaRatio = 4 ∧ T31.shearAreaRatio = 4 ∧
        verticalDisplacement T31 1 ≠
          (5 * T31.cosAngle ^ 2 * T31.barLength ^ 3 * (T31.levels : ℝ)) /
              (12 * T31.youngModulus * T31.inertia * T31.inertiaRatio) -
            (T31.cosAngle ^ 2 * T31.barLength ^ 3) / (T31.youngModulus * T31.inertia) *
              takagiPartialAt 1 T31.levels (verticalNodeCoord T31.levels 1) +
            (T31.sinAngle ^ 2 * T31.barLength * (T31.levels : ℝ)) /
              (2 * T31.youngModulus * T31.area) +
            (T31.cosAngle ^ 2 * T31.barLength * (T31.levels : ℝ)) /
              (2 * T31.shearModulus * T31.shearArea) := by
  let T28 := trussWith 1 16 3 3
  let T29 := trussWith 1 16 3 4
  let T30 := trussWith 1 16 4 3
  let T31 := trussWith 1 16 4 4
  have hP28 : IsPhysicalTruss T28 := isPhysicalTruss_trussWith one_pos (by norm_num)
    (by norm_num) (by norm_num)
  have hP29 : IsPhysicalTruss T29 := isPhysicalTruss_trussWith one_pos (by norm_num)
    (by norm_num) (by norm_num)
  have hP30 : IsPhysicalTruss T30 := isPhysicalTruss_trussWith one_pos (by norm_num)
    (by norm_num) (by norm_num)
  have hP31 : IsPhysicalTruss T31 := isPhysicalTruss_trussWith one_pos (by norm_num)
    (by norm_num) (by norm_num)
  refine ⟨T28, T29, T30, T31, hP28, rfl, by norm_num [T28, trussWith_areaRatio],
    by norm_num [T28, trussWith_shearAreaRatio], ?_,
    hP29, rfl, by norm_num [T29, trussWith_areaRatio], rfl, ?_,
    hP30, rfl, rfl, by norm_num [T30, trussWith_shearAreaRatio], ?_,
    hP31, rfl, rfl, rfl, ?_⟩
  · have hpos := verticalBending_pos T28
    rw [verticalDisplacement_eq_of_eq_ne_ne T28 le_rfl
      (by norm_num [T28, trussWith_levels]) rfl
      (by norm_num [T28, trussWith_areaRatio])
      (by norm_num [T28, trussWith_shearAreaRatio])]
    intro h
    have hdiff : (5 * T28.cosAngle ^ 2 * T28.barLength ^ 3 * (T28.levels : ℝ)) /
          (12 * T28.youngModulus * T28.inertia) =
        (5 * T28.cosAngle ^ 2 * T28.barLength ^ 3 * (T28.levels : ℝ)) /
          (12 * T28.youngModulus * T28.inertia * T28.inertiaRatio) := by linarith
    rw [trussWith_levels, trussWith_inertiaRatio] at hdiff
    have hcoeff : (5 / 12 : ℝ) * (T28.cosAngle ^ 2 * T28.barLength ^ 3 /
        (T28.youngModulus * T28.inertia)) =
        (5 / 192 : ℝ) * (T28.cosAngle ^ 2 * T28.barLength ^ 3 /
          (T28.youngModulus * T28.inertia)) := by
      linarith [show (5 * T28.cosAngle ^ 2 * T28.barLength ^ 3 * ((1 : ℕ) : ℝ)) /
            (12 * T28.youngModulus * T28.inertia) =
          (5 / 12 : ℝ) * (T28.cosAngle ^ 2 * T28.barLength ^ 3 /
            (T28.youngModulus * T28.inertia)) by push_cast; ring,
        show (5 * T28.cosAngle ^ 2 * T28.barLength ^ 3 * ((1 : ℕ) : ℝ)) /
            (12 * T28.youngModulus * T28.inertia * 16) =
          (5 / 192 : ℝ) * (T28.cosAngle ^ 2 * T28.barLength ^ 3 /
            (T28.youngModulus * T28.inertia)) by push_cast; ring]
    linarith
  · have hpos := verticalBending_pos T29
    rw [verticalDisplacement_eq_of_eq_ne_eq T29 le_rfl
      (by norm_num [T29, trussWith_levels]) rfl
      (by norm_num [T29, trussWith_areaRatio]) rfl]
    intro h
    have hdiff : (5 * T29.cosAngle ^ 2 * T29.barLength ^ 3 * (T29.levels : ℝ)) /
          (12 * T29.youngModulus * T29.inertia) =
        (5 * T29.cosAngle ^ 2 * T29.barLength ^ 3 * (T29.levels : ℝ)) /
          (12 * T29.youngModulus * T29.inertia * T29.inertiaRatio) := by linarith
    rw [trussWith_levels, trussWith_inertiaRatio] at hdiff
    have hcoeff : (5 / 12 : ℝ) * (T29.cosAngle ^ 2 * T29.barLength ^ 3 /
        (T29.youngModulus * T29.inertia)) =
        (5 / 192 : ℝ) * (T29.cosAngle ^ 2 * T29.barLength ^ 3 /
          (T29.youngModulus * T29.inertia)) := by
      linarith [show (5 * T29.cosAngle ^ 2 * T29.barLength ^ 3 * ((1 : ℕ) : ℝ)) /
            (12 * T29.youngModulus * T29.inertia) =
          (5 / 12 : ℝ) * (T29.cosAngle ^ 2 * T29.barLength ^ 3 /
            (T29.youngModulus * T29.inertia)) by push_cast; ring,
        show (5 * T29.cosAngle ^ 2 * T29.barLength ^ 3 * ((1 : ℕ) : ℝ)) /
            (12 * T29.youngModulus * T29.inertia * 16) =
          (5 / 192 : ℝ) * (T29.cosAngle ^ 2 * T29.barLength ^ 3 /
            (T29.youngModulus * T29.inertia)) by push_cast; ring]
    linarith
  · have hpos := verticalBending_pos T30
    rw [verticalDisplacement_eq_of_eq_eq_ne T30 le_rfl
      (by norm_num [T30, trussWith_levels]) rfl rfl
      (by norm_num [T30, trussWith_shearAreaRatio])]
    intro h
    have hdiff : (5 * T30.cosAngle ^ 2 * T30.barLength ^ 3 * (T30.levels : ℝ)) /
          (12 * T30.youngModulus * T30.inertia) =
        (5 * T30.cosAngle ^ 2 * T30.barLength ^ 3 * (T30.levels : ℝ)) /
          (12 * T30.youngModulus * T30.inertia * T30.inertiaRatio) := by linarith
    rw [trussWith_levels, trussWith_inertiaRatio] at hdiff
    have hcoeff : (5 / 12 : ℝ) * (T30.cosAngle ^ 2 * T30.barLength ^ 3 /
        (T30.youngModulus * T30.inertia)) =
        (5 / 192 : ℝ) * (T30.cosAngle ^ 2 * T30.barLength ^ 3 /
          (T30.youngModulus * T30.inertia)) := by
      linarith [show (5 * T30.cosAngle ^ 2 * T30.barLength ^ 3 * ((1 : ℕ) : ℝ)) /
            (12 * T30.youngModulus * T30.inertia) =
          (5 / 12 : ℝ) * (T30.cosAngle ^ 2 * T30.barLength ^ 3 /
            (T30.youngModulus * T30.inertia)) by push_cast; ring,
        show (5 * T30.cosAngle ^ 2 * T30.barLength ^ 3 * ((1 : ℕ) : ℝ)) /
            (12 * T30.youngModulus * T30.inertia * 16) =
          (5 / 192 : ℝ) * (T30.cosAngle ^ 2 * T30.barLength ^ 3 /
            (T30.youngModulus * T30.inertia)) by push_cast; ring]
    linarith
  · have hpos := verticalBending_pos T31
    rw [verticalDisplacement_eq_of_eq_eq_eq T31 le_rfl
      (by norm_num [T31, trussWith_levels]) rfl rfl rfl]
    intro h
    have hdiff : (5 * T31.cosAngle ^ 2 * T31.barLength ^ 3 * (T31.levels : ℝ)) /
          (12 * T31.youngModulus * T31.inertia) =
        (5 * T31.cosAngle ^ 2 * T31.barLength ^ 3 * (T31.levels : ℝ)) /
          (12 * T31.youngModulus * T31.inertia * T31.inertiaRatio) := by linarith
    rw [trussWith_levels, trussWith_inertiaRatio] at hdiff
    have hcoeff : (5 / 12 : ℝ) * (T31.cosAngle ^ 2 * T31.barLength ^ 3 /
        (T31.youngModulus * T31.inertia)) =
        (5 / 192 : ℝ) * (T31.cosAngle ^ 2 * T31.barLength ^ 3 /
          (T31.youngModulus * T31.inertia)) := by
      linarith [show (5 * T31.cosAngle ^ 2 * T31.barLength ^ 3 * ((1 : ℕ) : ℝ)) /
            (12 * T31.youngModulus * T31.inertia) =
          (5 / 12 : ℝ) * (T31.cosAngle ^ 2 * T31.barLength ^ 3 /
            (T31.youngModulus * T31.inertia)) by push_cast; ring,
        show (5 * T31.cosAngle ^ 2 * T31.barLength ^ 3 * ((1 : ℕ) : ℝ)) /
            (12 * T31.youngModulus * T31.inertia * 16) =
          (5 / 192 : ℝ) * (T31.cosAngle ^ 2 * T31.barLength ^ 3 /
            (T31.youngModulus * T31.inertia)) by push_cast; ring]
    linarith

end VerticalErrata

/-! ### Disproofs for Finite Horizontal Formulas: Eqs. (37b), (40b), (43), (45)–(48), (50), (51),
(54) [TeX `\label{eq:43b}`–`\label{eq:60}`] -/

section FiniteHorizontalErrata

/-- Counterexample to printed Eq. (37b) [TeX `\label{eq:43b}`] (`horizontal.tex`, `a = 8`): both the
`1 - 1 / 16^P` numerator and the negative sign before `(1 / 2^{P+2}) C_{P, 1}` fail on a physical
`P = 1, a = 8` truss at end node `w = 1` (`C_{1, 1}(0) = 0`). -/
theorem erratum_eq43b_printed_false :
    ∃ T : BinaryTreeTruss, IsPhysicalTruss T ∧ T.inertiaRatio = 8 ∧
      horizontalBendingTerm T 1 ≠
        (4 * T.cosAngle * T.sinAngle * T.barLength ^ 3) / (T.youngModulus * T.inertia) * (
          5 / 3 * ((1 - 1 / (16 : ℝ) ^ T.levels) / 8) -
          5 / 12 * Real.dyadicPowerSeriesPartial T.levels (1 / 2)
            (sawtooth (horizontalNodeCoord T.levels 1)) -
          (T.levels : ℝ) / (2 : ℝ) ^ (T.levels + 3) -
          1 / (2 : ℝ) ^ (T.levels + 2) *
            Real.dyadicPowerSeriesPartial T.levels 1
              (sawtooth (horizontalNodeCoord T.levels 1))) := by
  let T := trussWith 1 8 3 3
  have hPT : IsPhysicalTruss T := isPhysicalTruss_trussWith one_pos (by norm_num)
    (by norm_num) (by norm_num)
  refine ⟨T, hPT, rfl, ?_⟩
  rw [horizontalBendingTerm_eq_of_eq_eight T rfl le_rfl
    (by norm_num [T, trussWith_levels])]
  rw [trussWith_levels, sawtooth_coord_one, Real.dyadicPowerSeriesPartial_zero_arg,
    Real.dyadicPowerSeriesPartial_zero_arg]
  have hpos :
      0 < (4 * T.cosAngle * T.sinAngle * T.barLength ^ 3) / (T.youngModulus * T.inertia) := by
    have := T.cosAngle_pos; have := T.sinAngle_pos; have := hPT.barLength_pos
    have := hPT.youngModulus_pos; have := hPT.inertia_pos; positivity
  intro h
  have hc := mul_left_cancel₀ hpos.ne' h
  norm_num at hc

/-- Counterexample to printed Eq. (40b) [TeX `\label{eq:46b}`] (`horizontal.tex`, `u = 4`):
dropping `- P` inside `2 C_{P, 1}(\sigma(z^*(w))) - P` fails on a physical `P = 1, u = 4` truss at
`w = 1`. -/
theorem erratum_eq46b_printed_false :
    ∃ T : BinaryTreeTruss, IsPhysicalTruss T ∧ T.areaRatio = 4 ∧
      horizontalAxialTerm T 1 ≠
        (T.cosAngle * T.sinAngle * T.barLength) / (2 * T.youngModulus * T.area) *
          (2 * Real.dyadicPowerSeriesPartial T.levels 1
            (sawtooth (horizontalNodeCoord T.levels 1))) := by
  let T := trussWith 1 9 4 3
  have hPT : IsPhysicalTruss T := isPhysicalTruss_trussWith one_pos (by norm_num)
    (by norm_num) (by norm_num)
  refine ⟨T, hPT, rfl, ?_⟩
  rw [horizontalAxialTerm_eq_of_eq T rfl le_rfl (by norm_num [T, trussWith_levels]),
    trussWith_levels, sawtooth_coord_one, Real.dyadicPowerSeriesPartial_zero_arg]
  have hpos : 0 < (T.cosAngle * T.sinAngle * T.barLength) / (2 * T.youngModulus * T.area) := by
    have := T.cosAngle_pos; have := T.sinAngle_pos; have := hPT.barLength_pos
    have := hPT.youngModulus_pos; have := hPT.area_pos; positivity
  intro h
  have hc := mul_left_cancel₀ hpos.ne' h
  norm_num at hc

/-- Counterexamples to literal printed Eqs. (43), (45), and (46) [TeX `\label{eq:49}`,
`\label{eq:52}`] (`horizontal.tex`, `a ∉ {8, 16}`): Eqs. (43) and (45)
[TeX `\label{eq:49}`, `\label{eq:51}`] print `+ 2 / (G A^* v) C_{P, v/4}` instead of `-`, and
Eq. (46) [TeX `\label{eq:52}`] prints `+ P / (4 E A)` instead of `-`; all three disagree with
`horizontalDisplacement` on `P = 2, w = 2`. -/
theorem erratum_eq49_51_52_printed_false :
    (∃ T : BinaryTreeTruss, IsPhysicalTruss T ∧
      T.inertiaRatio ≠ 8 ∧ T.inertiaRatio ≠ 16 ∧ T.areaRatio ≠ 4 ∧ T.shearAreaRatio ≠ 4 ∧
      horizontalDisplacement T 2 ≠ 2 * T.cosAngle * T.sinAngle * T.barLength * (
        (10 * T.barLength ^ 2) / (3 * T.youngModulus * T.inertia) *
          ((1 - (T.inertiaRatio / 16) ^ T.levels) / (16 - T.inertiaRatio)) -
        (20 * T.barLength ^ 2) / (3 * T.youngModulus * T.inertia * T.inertiaRatio) *
          Real.dyadicPowerSeriesPartial T.levels (T.inertiaRatio / 16)
            (sawtooth (horizontalNodeCoord T.levels 2)) -
        2 * T.barLength ^ 2 * (((1 / 2 : ℝ) ^ T.levels - (T.inertiaRatio / 16) ^ T.levels) /
          (T.youngModulus * T.inertia * (8 - T.inertiaRatio))) +
        T.barLength ^ 2 /
          ((2 : ℝ) ^ ((T.levels : ℤ) - 2) * T.youngModulus * T.inertia * T.inertiaRatio) *
          Real.dyadicPowerSeriesPartial T.levels (T.inertiaRatio / 8)
            (sawtooth (horizontalNodeCoord T.levels 2)) +
        2 / (T.youngModulus * T.area * T.areaRatio) * Real.dyadicPowerSeriesPartial T.levels
          (T.areaRatio / 4) (sawtooth (horizontalNodeCoord T.levels 2)) -
        1 / (T.youngModulus * T.area * T.areaRatio) *
          ((1 - (T.areaRatio / 4) ^ T.levels) / (4 / T.areaRatio - 1)) +
        1 / (T.shearModulus * T.shearArea * T.shearAreaRatio) *
          ((1 - (T.shearAreaRatio / 4) ^ T.levels) / (4 / T.shearAreaRatio - 1)) +
        2 / (T.shearModulus * T.shearArea * T.shearAreaRatio) * Real.dyadicPowerSeriesPartial
          T.levels (T.shearAreaRatio / 4) (sawtooth (horizontalNodeCoord T.levels 2)))) ∧
    (∃ T : BinaryTreeTruss, IsPhysicalTruss T ∧
      T.inertiaRatio ≠ 8 ∧ T.inertiaRatio ≠ 16 ∧ T.areaRatio = 4 ∧ T.shearAreaRatio ≠ 4 ∧
      horizontalDisplacement T 2 ≠ 2 * T.cosAngle * T.sinAngle * T.barLength * (
        (10 * T.barLength ^ 2) / (3 * T.youngModulus * T.inertia) *
          ((1 - (T.inertiaRatio / 16) ^ T.levels) / (16 - T.inertiaRatio)) -
        (20 * T.barLength ^ 2) / (3 * T.youngModulus * T.inertia * T.inertiaRatio) *
          Real.dyadicPowerSeriesPartial T.levels (T.inertiaRatio / 16)
            (sawtooth (horizontalNodeCoord T.levels 2)) -
        2 * T.barLength ^ 2 * (((1 / 2 : ℝ) ^ T.levels - (T.inertiaRatio / 16) ^ T.levels) /
          (T.youngModulus * T.inertia * (8 - T.inertiaRatio))) +
        T.barLength ^ 2 /
          ((2 : ℝ) ^ ((T.levels : ℤ) - 2) * T.youngModulus * T.inertia * T.inertiaRatio) *
          Real.dyadicPowerSeriesPartial T.levels (T.inertiaRatio / 8)
            (sawtooth (horizontalNodeCoord T.levels 2)) +
        1 / (2 * T.youngModulus * T.area) *
          Real.dyadicPowerSeriesPartial T.levels 1 (sawtooth (horizontalNodeCoord T.levels 2)) -
        (T.levels : ℝ) / (4 * T.youngModulus * T.area) +
        1 / (T.shearModulus * T.shearArea * T.shearAreaRatio) *
          ((1 - (T.shearAreaRatio / 4) ^ T.levels) / (4 / T.shearAreaRatio - 1)) +
        2 / (T.shearModulus * T.shearArea * T.shearAreaRatio) * Real.dyadicPowerSeriesPartial
          T.levels (T.shearAreaRatio / 4) (sawtooth (horizontalNodeCoord T.levels 2)))) ∧
    (∃ T : BinaryTreeTruss, IsPhysicalTruss T ∧
      T.inertiaRatio ≠ 8 ∧ T.inertiaRatio ≠ 16 ∧ T.areaRatio = 4 ∧ T.shearAreaRatio = 4 ∧
      horizontalDisplacement T 2 ≠ 2 * T.cosAngle * T.sinAngle * T.barLength * (
        (10 * T.barLength ^ 2) / (3 * T.youngModulus * T.inertia) *
          ((1 - (T.inertiaRatio / 16) ^ T.levels) / (16 - T.inertiaRatio)) -
        (20 * T.barLength ^ 2) / (3 * T.youngModulus * T.inertia * T.inertiaRatio) *
          Real.dyadicPowerSeriesPartial T.levels (T.inertiaRatio / 16)
            (sawtooth (horizontalNodeCoord T.levels 2)) -
        2 * T.barLength ^ 2 * (((1 / 2 : ℝ) ^ T.levels - (T.inertiaRatio / 16) ^ T.levels) /
          (T.youngModulus * T.inertia * (8 - T.inertiaRatio))) +
        T.barLength ^ 2 /
          ((2 : ℝ) ^ ((T.levels : ℤ) - 2) * T.youngModulus * T.inertia * T.inertiaRatio) *
          Real.dyadicPowerSeriesPartial T.levels (T.inertiaRatio / 8)
            (sawtooth (horizontalNodeCoord T.levels 2)) +
        1 / (2 * T.youngModulus * T.area) *
          Real.dyadicPowerSeriesPartial T.levels 1 (sawtooth (horizontalNodeCoord T.levels 2)) +
        (T.levels : ℝ) / (4 * T.youngModulus * T.area) +
        (T.levels : ℝ) / (4 * T.shearModulus * T.shearArea) -
        1 / (2 * T.shearModulus * T.shearArea) *
          Real.dyadicPowerSeriesPartial T.levels 1
            (sawtooth (horizontalNodeCoord T.levels 2)))) := by
  let T49 := trussWith 2 9 3 3
  let T51 := trussWith 2 9 4 3
  let T52 := trussWith 2 9 4 4
  have hP49 := isPhysicalTruss_trussWith (P := 2) (by norm_num) (a := 9) (u := 3) (v := 3)
    (by norm_num) (by norm_num) (by norm_num)
  have hP51 := isPhysicalTruss_trussWith (P := 2) (by norm_num) (a := 9) (u := 4) (v := 3)
    (by norm_num) (by norm_num) (by norm_num)
  have hP52 := isPhysicalTruss_trussWith (P := 2) (by norm_num) (a := 9) (u := 4) (v := 4)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨⟨T49, hP49, by norm_num [T49, trussWith_inertiaRatio],
      by norm_num [T49, trussWith_inertiaRatio], by norm_num [T49, trussWith_areaRatio],
      by norm_num [T49, trussWith_shearAreaRatio], ?_⟩,
    ⟨T51, hP51, by norm_num [T51, trussWith_inertiaRatio],
      by norm_num [T51, trussWith_inertiaRatio], rfl,
      by norm_num [T51, trussWith_shearAreaRatio], ?_⟩,
    ⟨T52, hP52, by norm_num [T52, trussWith_inertiaRatio],
      by norm_num [T52, trussWith_inertiaRatio], rfl, rfl, ?_⟩⟩
  · have hpos := horizontalCommon_pos T49
    rw [horizontalDisplacement_eq_of_ne_of_ne_of_ne T49
      (by norm_num [T49, trussWith_inertiaRatio]) (by norm_num [T49, trussWith_inertiaRatio])
      (by norm_num [T49, trussWith_areaRatio]) (by norm_num [T49, trussWith_shearAreaRatio])
      (by norm_num) (by norm_num [T49, trussWith_levels])]
    have hps := partial_two_two_pos (r := T49.shearAreaRatio / 4) (by
      rw [trussWith_shearAreaRatio]; norm_num)
    have hterm : 0 < 2 * T49.cosAngle * T49.sinAngle * T49.barLength *
        (2 / (T49.shearModulus * T49.shearArea * T49.shearAreaRatio) *
          Real.dyadicPowerSeriesPartial T49.levels (T49.shearAreaRatio / 4)
            (sawtooth (horizontalNodeCoord T49.levels 2))) := by
      have := hP49.shearModulus_pos; have := hP49.shearArea_pos; have := hP49.shearAreaRatio_pos
      rw [trussWith_levels] at *; positivity
    intro h; linarith
  · have hpos := horizontalCommon_pos T51
    rw [horizontalDisplacement_eq_of_ne_of_eq_of_ne T51
      (by norm_num [T51, trussWith_inertiaRatio]) (by norm_num [T51, trussWith_inertiaRatio])
      rfl (by norm_num [T51, trussWith_shearAreaRatio])
      (by norm_num) (by norm_num [T51, trussWith_levels])]
    have hps := partial_two_two_pos (r := T51.shearAreaRatio / 4) (by
      rw [trussWith_shearAreaRatio]; norm_num)
    have hterm : 0 < 2 * T51.cosAngle * T51.sinAngle * T51.barLength *
        (2 / (T51.shearModulus * T51.shearArea * T51.shearAreaRatio) *
          Real.dyadicPowerSeriesPartial T51.levels (T51.shearAreaRatio / 4)
            (sawtooth (horizontalNodeCoord T51.levels 2))) := by
      have := hP51.shearModulus_pos; have := hP51.shearArea_pos; have := hP51.shearAreaRatio_pos
      rw [trussWith_levels] at *; positivity
    intro h; linarith
  · have hpos := horizontalCommon_pos T52
    rw [horizontalDisplacement_eq_of_ne_of_eq_of_eq T52
      (by norm_num [T52, trussWith_inertiaRatio]) (by norm_num [T52, trussWith_inertiaRatio])
      rfl rfl (by norm_num) (by norm_num [T52, trussWith_levels])]
    have hterm : 0 < 2 * T52.cosAngle * T52.sinAngle * T52.barLength *
        ((T52.levels : ℝ) / (4 * T52.youngModulus * T52.area)) := by
      have := hP52.levels_pos; have := hP52.youngModulus_pos; have := hP52.area_pos
      positivity
    intro h; linarith

/-- Counterexamples to literal printed Eqs. (47), (48), and (50) [TeX `\label{eq:53}`,
`\label{eq:56}`] (`horizontal.tex`, `a = 8`): Eq. (47) [TeX `\label{eq:53}`]
prints `+ 2 / (G A^* v) C_{P, v/4}` instead of `-`, and Eqs. (48) and (50) [TeX `\label{eq:54}`,
`\label{eq:56}`] print `+ 1 / (2 G A^*) C_{P, 1}` instead of `-`; all three disagree with
`horizontalDisplacement` on `P = 2, w = 2`. -/
theorem erratum_eq53_54_56_printed_false :
    (∃ T : BinaryTreeTruss, IsPhysicalTruss T ∧
      T.inertiaRatio = 8 ∧ T.areaRatio ≠ 4 ∧ T.shearAreaRatio ≠ 4 ∧
      horizontalDisplacement T 2 ≠ 2 * T.cosAngle * T.sinAngle * T.barLength * (
        (10 * T.barLength ^ 2) / (3 * T.youngModulus * T.inertia) *
          ((1 - (1 / 2 : ℝ) ^ T.levels) / 8) -
        (5 * T.barLength ^ 2) / (6 * T.youngModulus * T.inertia) *
          Real.dyadicPowerSeriesPartial T.levels (1 / 2)
            (sawtooth (horizontalNodeCoord T.levels 2)) -
        (T.barLength ^ 2 * (T.levels : ℝ)) /
          ((2 : ℝ) ^ (T.levels + 2) * T.youngModulus * T.inertia) +
        T.barLength ^ 2 / ((2 : ℝ) ^ (T.levels + 1) * T.youngModulus * T.inertia) *
          Real.dyadicPowerSeriesPartial T.levels 1 (sawtooth (horizontalNodeCoord T.levels 2)) +
        2 / (T.youngModulus * T.area * T.areaRatio) * Real.dyadicPowerSeriesPartial T.levels
          (T.areaRatio / 4) (sawtooth (horizontalNodeCoord T.levels 2)) -
        1 / (T.youngModulus * T.area * T.areaRatio) *
          ((1 - (T.areaRatio / 4) ^ T.levels) / (4 / T.areaRatio - 1)) +
        1 / (T.shearModulus * T.shearArea * T.shearAreaRatio) *
          ((1 - (T.shearAreaRatio / 4) ^ T.levels) / (4 / T.shearAreaRatio - 1)) +
        2 / (T.shearModulus * T.shearArea * T.shearAreaRatio) * Real.dyadicPowerSeriesPartial
          T.levels (T.shearAreaRatio / 4) (sawtooth (horizontalNodeCoord T.levels 2)))) ∧
    (∃ T : BinaryTreeTruss, IsPhysicalTruss T ∧
      T.inertiaRatio = 8 ∧ T.areaRatio ≠ 4 ∧ T.shearAreaRatio = 4 ∧
      horizontalDisplacement T 2 ≠ 2 * T.cosAngle * T.sinAngle * T.barLength * (
        (10 * T.barLength ^ 2) / (3 * T.youngModulus * T.inertia) *
          ((1 - (1 / 2 : ℝ) ^ T.levels) / 8) -
        (5 * T.barLength ^ 2) / (6 * T.youngModulus * T.inertia) *
          Real.dyadicPowerSeriesPartial T.levels (1 / 2)
            (sawtooth (horizontalNodeCoord T.levels 2)) -
        (T.barLength ^ 2 * (T.levels : ℝ)) /
          ((2 : ℝ) ^ (T.levels + 2) * T.youngModulus * T.inertia) +
        T.barLength ^ 2 / ((2 : ℝ) ^ (T.levels + 1) * T.youngModulus * T.inertia) *
          Real.dyadicPowerSeriesPartial T.levels 1 (sawtooth (horizontalNodeCoord T.levels 2)) +
        2 / (T.youngModulus * T.area * T.areaRatio) * Real.dyadicPowerSeriesPartial T.levels
          (T.areaRatio / 4) (sawtooth (horizontalNodeCoord T.levels 2)) -
        1 / (T.youngModulus * T.area * T.areaRatio) *
          ((1 - (T.areaRatio / 4) ^ T.levels) / (4 / T.areaRatio - 1)) +
        (T.levels : ℝ) / (4 * T.shearModulus * T.shearArea) +
        1 / (2 * T.shearModulus * T.shearArea) *
          Real.dyadicPowerSeriesPartial T.levels 1 (sawtooth (horizontalNodeCoord T.levels 2)))) ∧
    (∃ T : BinaryTreeTruss, IsPhysicalTruss T ∧
      T.inertiaRatio = 8 ∧ T.areaRatio = 4 ∧ T.shearAreaRatio = 4 ∧
      horizontalDisplacement T 2 ≠ 2 * T.cosAngle * T.sinAngle * T.barLength * (
        (10 * T.barLength ^ 2) / (3 * T.youngModulus * T.inertia) *
          ((1 - (1 / 2 : ℝ) ^ T.levels) / 8) -
        (5 * T.barLength ^ 2) / (6 * T.youngModulus * T.inertia) *
          Real.dyadicPowerSeriesPartial T.levels (1 / 2)
            (sawtooth (horizontalNodeCoord T.levels 2)) -
        (T.barLength ^ 2 * (T.levels : ℝ)) /
          ((2 : ℝ) ^ (T.levels + 2) * T.youngModulus * T.inertia) +
        T.barLength ^ 2 / ((2 : ℝ) ^ (T.levels + 1) * T.youngModulus * T.inertia) *
          Real.dyadicPowerSeriesPartial T.levels 1 (sawtooth (horizontalNodeCoord T.levels 2)) +
        1 / (2 * T.youngModulus * T.area) *
          Real.dyadicPowerSeriesPartial T.levels 1 (sawtooth (horizontalNodeCoord T.levels 2)) -
        (T.levels : ℝ) / (4 * T.youngModulus * T.area) +
        (T.levels : ℝ) / (4 * T.shearModulus * T.shearArea) +
        1 / (2 * T.shearModulus * T.shearArea) *
          Real.dyadicPowerSeriesPartial T.levels 1
            (sawtooth (horizontalNodeCoord T.levels 2)))) := by
  let T53 := trussWith 2 8 3 3
  let T54 := trussWith 2 8 3 4
  let T56 := trussWith 2 8 4 4
  have hP53 := isPhysicalTruss_trussWith (P := 2) (by norm_num) (a := 8) (u := 3) (v := 3)
    (by norm_num) (by norm_num) (by norm_num)
  have hP54 := isPhysicalTruss_trussWith (P := 2) (by norm_num) (a := 8) (u := 3) (v := 4)
    (by norm_num) (by norm_num) (by norm_num)
  have hP56 := isPhysicalTruss_trussWith (P := 2) (by norm_num) (a := 8) (u := 4) (v := 4)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨⟨T53, hP53, rfl, by norm_num [T53, trussWith_areaRatio],
      by norm_num [T53, trussWith_shearAreaRatio], ?_⟩,
    ⟨T54, hP54, rfl, by norm_num [T54, trussWith_areaRatio], rfl, ?_⟩,
    ⟨T56, hP56, rfl, rfl, rfl, ?_⟩⟩
  · have hpos := horizontalCommon_pos T53
    rw [horizontalDisplacement_eq_of_eq_eight_of_ne_of_ne T53 rfl
      (by norm_num [T53, trussWith_areaRatio]) (by norm_num [T53, trussWith_shearAreaRatio])
      (by norm_num) (by norm_num [T53, trussWith_levels])]
    have hps := partial_two_two_pos (r := T53.shearAreaRatio / 4) (by
      rw [trussWith_shearAreaRatio]; norm_num)
    have hterm : 0 < 2 * T53.cosAngle * T53.sinAngle * T53.barLength *
        (2 / (T53.shearModulus * T53.shearArea * T53.shearAreaRatio) *
          Real.dyadicPowerSeriesPartial T53.levels (T53.shearAreaRatio / 4)
            (sawtooth (horizontalNodeCoord T53.levels 2))) := by
      have := hP53.shearModulus_pos; have := hP53.shearArea_pos; have := hP53.shearAreaRatio_pos
      rw [trussWith_levels] at *; positivity
    intro h; linarith
  · have hpos := horizontalCommon_pos T54
    rw [horizontalDisplacement_eq_of_eq_eight_of_ne_of_eq T54 rfl
      (by norm_num [T54, trussWith_areaRatio]) rfl
      (by norm_num) (by norm_num [T54, trussWith_levels])]
    have hps := partial_two_two_pos (r := 1) one_pos
    have hterm : 0 < 2 * T54.cosAngle * T54.sinAngle * T54.barLength *
        (1 / (2 * T54.shearModulus * T54.shearArea) *
          Real.dyadicPowerSeriesPartial T54.levels 1
            (sawtooth (horizontalNodeCoord T54.levels 2))) := by
      have := hP54.shearModulus_pos; have := hP54.shearArea_pos
      rw [trussWith_levels] at *; positivity
    intro h; linarith
  · have hpos := horizontalCommon_pos T56
    rw [horizontalDisplacement_eq_of_eq_eight_of_eq_of_eq T56 rfl rfl rfl
      (by norm_num) (by norm_num [T56, trussWith_levels])]
    have hps := partial_two_two_pos (r := 1) one_pos
    have hterm : 0 < 2 * T56.cosAngle * T56.sinAngle * T56.barLength *
        (1 / (2 * T56.shearModulus * T56.shearArea) *
          Real.dyadicPowerSeriesPartial T56.levels 1
            (sawtooth (horizontalNodeCoord T56.levels 2))) := by
      have := hP56.shearModulus_pos; have := hP56.shearArea_pos
      rw [trussWith_levels] at *; positivity
    intro h; linarith

/-- Counterexamples to literal printed Eqs. (51) and (54) [TeX `\label{eq:57}`, `\label{eq:60}`]
(`horizontal.tex`, `a = 16`): Eq. (51) [TeX `\label{eq:57}`] prints `+ 2 / (G A^* v) C_{P, v/4}`
instead of `-`, and Eq. (54) [TeX `\label{eq:60}`] prints `+ 1 / (2 G A^*) C_{P, 1}` instead of
`-`; both disagree with `horizontalDisplacement` on `P = 2, w = 2`. -/
theorem erratum_eq57_60_printed_false :
    (∃ T : BinaryTreeTruss, IsPhysicalTruss T ∧
      T.inertiaRatio = 16 ∧ T.areaRatio ≠ 4 ∧ T.shearAreaRatio ≠ 4 ∧
      horizontalDisplacement T 2 ≠ 2 * T.cosAngle * T.sinAngle * T.barLength * (
        (5 * (T.levels : ℝ) * T.barLength ^ 2) / (24 * T.youngModulus * T.inertia) -
        (5 * T.barLength ^ 2) / (12 * T.youngModulus * T.inertia) *
          Real.dyadicPowerSeriesPartial T.levels 1 (sawtooth (horizontalNodeCoord T.levels 2)) +
        T.barLength ^ 2 / (T.youngModulus * T.inertia) * (((1 / 2 : ℝ) ^ T.levels - 1) / 4) +
        T.barLength ^ 2 / ((2 : ℝ) ^ (T.levels + 2) * T.youngModulus * T.inertia) *
          Real.dyadicPowerSeriesPartial T.levels 2 (sawtooth (horizontalNodeCoord T.levels 2)) +
        2 / (T.youngModulus * T.area * T.areaRatio) * Real.dyadicPowerSeriesPartial T.levels
          (T.areaRatio / 4) (sawtooth (horizontalNodeCoord T.levels 2)) -
        1 / (T.youngModulus * T.area * T.areaRatio) *
          ((1 - (T.areaRatio / 4) ^ T.levels) / (4 / T.areaRatio - 1)) +
        1 / (T.shearModulus * T.shearArea * T.shearAreaRatio) *
          ((1 - (T.shearAreaRatio / 4) ^ T.levels) / (4 / T.shearAreaRatio - 1)) +
        2 / (T.shearModulus * T.shearArea * T.shearAreaRatio) * Real.dyadicPowerSeriesPartial
          T.levels (T.shearAreaRatio / 4) (sawtooth (horizontalNodeCoord T.levels 2)))) ∧
    (∃ T : BinaryTreeTruss, IsPhysicalTruss T ∧
      T.inertiaRatio = 16 ∧ T.areaRatio = 4 ∧ T.shearAreaRatio = 4 ∧
      horizontalDisplacement T 2 ≠ 2 * T.cosAngle * T.sinAngle * T.barLength * (
        (5 * (T.levels : ℝ) * T.barLength ^ 2) / (24 * T.youngModulus * T.inertia) -
        (5 * T.barLength ^ 2) / (12 * T.youngModulus * T.inertia) *
          Real.dyadicPowerSeriesPartial T.levels 1 (sawtooth (horizontalNodeCoord T.levels 2)) +
        T.barLength ^ 2 / (T.youngModulus * T.inertia) * (((1 / 2 : ℝ) ^ T.levels - 1) / 4) +
        T.barLength ^ 2 / ((2 : ℝ) ^ (T.levels + 2) * T.youngModulus * T.inertia) *
          Real.dyadicPowerSeriesPartial T.levels 2 (sawtooth (horizontalNodeCoord T.levels 2)) +
        1 / (2 * T.youngModulus * T.area) *
          Real.dyadicPowerSeriesPartial T.levels 1 (sawtooth (horizontalNodeCoord T.levels 2)) -
        (T.levels : ℝ) / (4 * T.youngModulus * T.area) +
        (T.levels : ℝ) / (4 * T.shearModulus * T.shearArea) +
        1 / (2 * T.shearModulus * T.shearArea) *
          Real.dyadicPowerSeriesPartial T.levels 1
            (sawtooth (horizontalNodeCoord T.levels 2)))) := by
  let T57 := trussWith 2 16 3 3
  let T60 := trussWith 2 16 4 4
  have hP57 := isPhysicalTruss_trussWith (P := 2) (by norm_num) (a := 16) (u := 3) (v := 3)
    (by norm_num) (by norm_num) (by norm_num)
  have hP60 := isPhysicalTruss_trussWith (P := 2) (by norm_num) (a := 16) (u := 4) (v := 4)
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨⟨T57, hP57, rfl, by norm_num [T57, trussWith_areaRatio],
      by norm_num [T57, trussWith_shearAreaRatio], ?_⟩,
    ⟨T60, hP60, rfl, rfl, rfl, ?_⟩⟩
  · have hpos := horizontalCommon_pos T57
    rw [horizontalDisplacement_eq_of_eq_sixteen_of_ne_of_ne T57 rfl
      (by norm_num [T57, trussWith_areaRatio]) (by norm_num [T57, trussWith_shearAreaRatio])
      (by norm_num) (by norm_num [T57, trussWith_levels])]
    have hps := partial_two_two_pos (r := T57.shearAreaRatio / 4) (by
      rw [trussWith_shearAreaRatio]; norm_num)
    have hterm : 0 < 2 * T57.cosAngle * T57.sinAngle * T57.barLength *
        (2 / (T57.shearModulus * T57.shearArea * T57.shearAreaRatio) *
          Real.dyadicPowerSeriesPartial T57.levels (T57.shearAreaRatio / 4)
            (sawtooth (horizontalNodeCoord T57.levels 2))) := by
      have := hP57.shearModulus_pos; have := hP57.shearArea_pos; have := hP57.shearAreaRatio_pos
      rw [trussWith_levels] at *; positivity
    intro h; linarith
  · have hpos := horizontalCommon_pos T60
    rw [horizontalDisplacement_eq_of_eq_sixteen_of_eq_of_eq T60 rfl rfl rfl
      (by norm_num) (by norm_num [T60, trussWith_levels])]
    have hps := partial_two_two_pos (r := 1) one_pos
    have hterm : 0 < 2 * T60.cosAngle * T60.sinAngle * T60.barLength *
        (1 / (2 * T60.shearModulus * T60.shearArea) *
          Real.dyadicPowerSeriesPartial T60.levels 1
            (sawtooth (horizontalNodeCoord T60.levels 2))) := by
      have := hP60.shearModulus_pos; have := hP60.shearArea_pos
      rw [trussWith_levels] at *; positivity
    intro h; linarith

end FiniteHorizontalErrata

/-! ### Disproofs for Asymptotic Regimes and Fractal Dimensions -/

section AsymptoticAndDimensionErrata

/-- Counterexample to unconditional fixed-`w` divergence in Eq. (56b) [TeX `\label{eq:62b}`]
(`horizontal.tex`): in Cancellation Case 2 (`a = 4 u`, `A = 6 I / (5 L^2)`) with `a = 16, v < 4`,
the displacement at fixed left end node `w = 1` converges to a finite value. -/
theorem erratum_eq62b_fixed_w_one_converges :
    ∃ T : BinaryTreeTruss, IsPhysicalTruss T ∧
      T.inertiaRatio = 16 ∧ T.shearAreaRatio < 4 ∧
      T.inertiaRatio = 4 * T.areaRatio ∧
      T.area = 6 * T.inertia / (5 * T.barLength ^ 2) ∧
      ∃ L : ℝ, Tendsto (fun P : ℕ ↦ horizontalDisplacement (T.withLevels P) 1) atTop (𝓝 L) := by
  let T := cancelAuTruss 1
  have hPT : IsPhysicalTruss T := isPhysicalTruss_cancelAuTruss one_pos
  have hA : T.area = 6 * T.inertia / (5 * T.barLength ^ 2) := rfl
  refine ⟨T, hPT, rfl, by norm_num [T, cancelAuTruss], by norm_num [T, cancelAuTruss], hA, _,
    tendsto_horizontalDisplacement_cancel_au_at_one_of_eq_sixteen T rfl
      (by norm_num [T, cancelAuTruss]) (by norm_num [T, cancelAuTruss]) hA⟩

/-- Counterexample to unconditional fixed-`w` divergence in Eq. (57c) [TeX `\label{eq:63c}`]
(`horizontal.tex`): in Cancellation Case 3 (`u = v`, `E A u = G A^* v`) at
`a = 26 + 2 * √105 > 16`, the displacement at fixed node `w = 2` converges because the leading
exponential terms cancel. -/
theorem erratum_eq63c_fixed_w_two_root_converges :
    ∃ T : BinaryTreeTruss, IsPhysicalTruss T ∧ 16 < T.inertiaRatio ∧
      T.areaRatio = T.shearAreaRatio ∧
      T.youngModulus * T.area * T.areaRatio = T.shearModulus * T.shearArea * T.shearAreaRatio ∧
      ∃ L : ℝ, Tendsto (fun P : ℕ ↦ horizontalDisplacement (T.withLevels P) 2) atTop (𝓝 L) := by
  let T := rootUvTruss 1
  have hPT : IsPhysicalTruss T := isPhysicalTruss_rootUvTruss one_pos
  have h16 : 16 < T.inertiaRatio := rootUvTruss_inertiaRatio_gt_16 1
  have hroot : 4 * (T.inertiaRatio / 16) ^ 2 - 13 * (T.inertiaRatio / 16) + 4 = 0 := by
    have hsq : Real.sqrt 105 ^ 2 = 105 := Real.sq_sqrt (by norm_num)
    change 4 * ((26 + 2 * Real.sqrt 105) / 16) ^ 2 -
      13 * ((26 + 2 * Real.sqrt 105) / 16) + 4 = 0
    linear_combination (4 / 64 : ℝ) * hsq
  obtain ⟨huv, hEA⟩ := symShearTruss_cancel_uv 1 (26 + 2 * Real.sqrt 105) 3
  exact ⟨T, hPT, h16, huv, hEA, _,
    tendsto_horizontalDisplacement_cancel_uv_at_two_root T h16 hroot huv hEA⟩

/-- Counterexample to unconditional divergence in Eq. (58b) [TeX `\label{eq:64b}`]
(`horizontal.tex`, general regime): even when `a ≥ 16` and `u ≥ 4` and none of Cancellation
Cases 1–3 hold (`a = 32, u = 8, A = 2 I / L^2, v = 2`), the leading `2^P` exponential growth terms
cancel accidentally at fixed left end node `w = 1` (`5/24 - 1/12 - 1/8 = 0`), so the displacement
converges to a finite limit as `P → ∞`. -/
theorem erratum_eq64b_fixed_w_one_no_cancel_converges :
    ∃ T : BinaryTreeTruss, IsPhysicalTruss T ∧
      16 ≤ T.inertiaRatio ∧ 4 ≤ T.areaRatio ∧
      (∀ P : ℕ, ¬ (T.inertiaRatio = 2 * T.shearAreaRatio ∧
        T.shearArea = (2 : ℝ) ^ P * T.youngModulus * T.inertia /
          (T.shearModulus * T.barLength ^ 2))) ∧
      ¬ (T.inertiaRatio = 4 * T.areaRatio ∧
        T.area = 6 * T.inertia / (5 * T.barLength ^ 2)) ∧
      ¬ (T.areaRatio = T.shearAreaRatio ∧
        T.youngModulus * T.area * T.areaRatio =
          T.shearModulus * T.shearArea * T.shearAreaRatio) ∧
      ∃ L : ℝ, Tendsto (fun P : ℕ ↦ horizontalDisplacement (T.withLevels P) 1) atTop (𝓝 L) := by
  let T := noCancelFixedOneTruss 1
  have hPT : IsPhysicalTruss T := isPhysicalTruss_noCancelFixedOneTruss one_pos
  have hE : T.youngModulus ≠ 0 := hPT.youngModulus_pos.ne'
  have hI : T.inertia ≠ 0 := hPT.inertia_pos.ne'
  have hG : T.shearModulus ≠ 0 := hPT.shearModulus_pos.ne'
  have hAs : T.shearArea ≠ 0 := hPT.shearArea_pos.ne'
  have hL_ne : T.barLength ≠ 0 := hPT.barLength_pos.ne'
  have hA_eq : T.area = 2 * T.inertia / T.barLength ^ 2 := rfl
  let c : ℝ := 1 / (2 * T.shearModulus * T.shearArea) -
    T.barLength ^ 2 / (12 * T.youngModulus * T.inertia)
  let L : ℝ := 2 * T.cosAngle * T.sinAngle * T.barLength * c
  refine ⟨T, hPT, by norm_num [T, noCancelFixedOneTruss], by norm_num [T, noCancelFixedOneTruss],
    fun P h ↦ by norm_num [T, noCancelFixedOneTruss] at h,
    fun h ↦ by norm_num [T, noCancelFixedOneTruss] at h,
    fun h ↦ by norm_num [T, noCancelFixedOneTruss] at h, L, ?_⟩
  have heq : ∀ᶠ P : ℕ in atTop,
      horizontalDisplacement (T.withLevels P) 1 =
        2 * T.cosAngle * T.sinAngle * T.barLength * (c + (-c) * (1 / 2 : ℝ) ^ P) := by
    filter_upwards [eventually_ge_atTop 1] with P hP
    have hPT_P : IsPhysicalTruss (T.withLevels P) := isPhysicalTruss_withLevels T hP
    rw [horizontalDisplacement_eq_sum (T.withLevels P) le_rfl Nat.one_le_two_pow]
    simp only [BinaryTreeTruss.withLevels_levels, BinaryTreeTruss.withLevels_barLength,
      BinaryTreeTruss.withLevels_angle, BinaryTreeTruss.withLevels_youngModulus,
      BinaryTreeTruss.withLevels_inertia, BinaryTreeTruss.withLevels_inertiaRatio,
      BinaryTreeTruss.withLevels_area, BinaryTreeTruss.withLevels_areaRatio,
      BinaryTreeTruss.withLevels_shearModulus, BinaryTreeTruss.withLevels_shearArea,
      BinaryTreeTruss.withLevels_shearAreaRatio, BinaryTreeTruss.cosAngle_def,
      BinaryTreeTruss.sinAngle_def]
    have ha32 : T.inertiaRatio = 32 := rfl
    have hu8 : T.areaRatio = 8 := rfl
    have hv2 : T.shearAreaRatio = 2 := rfl
    rw [ha32, hu8, hv2, hA_eq]
    norm_num only
    have hsum : ∑ i ∈ Finset.Icc 1 P,
          horizontalOrientationSign P 1 i *
            ((10 * T.barLength ^ 2) / (3 * T.youngModulus * T.inertia * 32) * (2 : ℝ) ^ i -
              T.barLength ^ 2 / ((2 : ℝ) ^ (P - 1) * T.youngModulus * T.inertia * 32) *
                (4 : ℝ) ^ i -
              1 / (T.youngModulus * (2 * T.inertia / T.barLength ^ 2) * 8) * (2 : ℝ) ^ i +
              1 / (T.shearModulus * T.shearArea * 2) * (1 / 2 : ℝ) ^ i) =
        (10 * T.barLength ^ 2) / (3 * T.youngModulus * T.inertia * 32) * geomSumIcc 2 P -
          T.barLength ^ 2 / ((2 : ℝ) ^ (P - 1) * T.youngModulus * T.inertia * 32) *
            geomSumIcc 4 P -
          1 / (T.youngModulus * (2 * T.inertia / T.barLength ^ 2) * 8) * geomSumIcc 2 P +
          1 / (T.shearModulus * T.shearArea * 2) * geomSumIcc (1 / 2) P := by
      simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hpull : ∀ (k r : ℝ),
          ∑ i ∈ Finset.Icc 1 P, horizontalOrientationSign P 1 i * (k * r ^ i) =
            k * geomSumIcc r P := fun k r ↦ by
        simp_rw [mul_left_comm (horizontalOrientationSign P 1 _) k, ← Finset.mul_sum,
          sum_orientationSign_one_mul_pow]
      rw [hpull, hpull, hpull, hpull]
    rw [hsum, geomSumIcc_eq_of_ne (by norm_num : (2 : ℝ) ≠ 1),
      geomSumIcc_eq_of_ne (by norm_num : (4 : ℝ) ≠ 1),
      geomSumIcc_eq_of_ne (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have h4P : (4 : ℝ) ^ P = ((2 : ℝ) ^ P) ^ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 P, pow_mul]
    have h2P : (2 : ℝ) ^ P = 2 * (2 : ℝ) ^ (P - 1) := by
      exact_mod_cast (show 2 ^ P = 2 * 2 ^ (P - 1) by
        conv_lhs => rw [← Nat.sub_add_cancel hP, pow_succ'])
    have h2P1_ne : (2 : ℝ) ^ (P - 1) ≠ 0 := by positivity
    rw [h4P, one_div_pow, h2P]
    dsimp [c]
    field_simp [hE, hI, hG, hAs, hL_ne, h2P1_ne]
    ring
  refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
  have hlim := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)).const_mul (-c)).const_add c |>.const_mul
    (2 * T.cosAngle * T.sinAngle * T.barLength)
  simpa [L] using hlim

/-- Counterexample at the midpoint `x = 1/2` (`horizontal.tex`, Section 4.4 / Eq. (61)
[TeX `\label{eq:67}`]): for any truss in Cancellation Case 3 with `1 < a < 8` (say `a = 4`,
`t = 1/4`), along `w_P = 2^{P-1}` (`z_P^*(w_P) → 1/2`), the finite-level horizontal displacement
converges to the left plateau value corresponding to `t = 1/4`, which strictly differs from
substituting `C_t(1/2) = 1/4` into Eq. (57a) [TeX `\label{eq:63a}`] (`1 - t = 3/4 ≠ 1/4`). -/
theorem erratum_midpoint_left_limit_vs_direct_eval :
    ∃ T : BinaryTreeTruss, IsPhysicalTruss T ∧ T.inertiaRatio < 8 ∧
      T.areaRatio = T.shearAreaRatio ∧
      T.youngModulus * T.area * T.areaRatio = T.shearModulus * T.shearArea * T.shearAreaRatio ∧
      ∃ L : ℝ,
        Tendsto
          (fun P : ℕ ↦ horizontalDisplacement (T.withLevels P) (rightDyadicNodeIndex (1 / 2) P))
          atTop (𝓝 L) ∧
        L ≠ (20 * T.cosAngle * T.sinAngle * T.barLength ^ 3) / (3 * T.youngModulus * T.inertia) *
          (1 / (16 - T.inertiaRatio) -
            (2 / T.inertiaRatio) *
              Real.dyadicPowerSeries (T.inertiaRatio / 16) (sawtooth (1 / 2))) := by
  let T := symShearTruss 1 4 3
  have hPT : IsPhysicalTruss T := isPhysicalTruss_symShearTruss one_pos (by norm_num) (by norm_num)
  obtain ⟨huv, hEA⟩ := symShearTruss_cancel_uv 1 4 3
  obtain ⟨ht, _⟩ := tendsto_horizontalDisplacement_betaCantor_at_half T
    (by norm_num [T, symShearTruss]) huv hEA
  refine ⟨T, hPT, by norm_num [T, symShearTruss], huv, hEA, _, ht, ?_⟩
  have hsaw : sawtooth (1 / 2 : ℝ) = 1 / 2 := by rw [sawtooth_def, Real.distToNat_half]
  have hc : Real.dyadicPowerSeries ((4 : ℝ) / 16) (1 / 2) = 1 / 4 := by
    rw [show (4 : ℝ) / 16 = 1 / 4 by norm_num, Real.dyadicPowerSeries_half_arg]
  have ha4 : T.inertiaRatio = 4 := rfl
  rw [hsaw, ha4, hc]
  have hpos : 0 < (20 * T.cosAngle * T.sinAngle * T.barLength ^ 3) /
      (3 * T.youngModulus * T.inertia) := by
    have := T.cosAngle_pos; have := T.sinAngle_pos; have := hPT.barLength_pos
    have := hPT.youngModulus_pos; have := hPT.inertia_pos; positivity
  intro h
  have hval := mul_left_cancel₀ hpos.ne' h
  norm_num at hval

private def threeEighthsDigits (n : ℕ) : Fin 2 :=
  match n with
  | 1 => 1
  | 2 => 1
  | _ => 0

/-- Counterexample to invertibility of `betaCantorRightInverse (a / 16)` in the supercritical
regime `8 < a < 16` (`\beta = 1 - a / 8 < 0`, `horizontal.tex`, Eqs. (60)–(61)
[TeX `\label{eq:66}`–`\label{eq:67}`]): at `a = 8 (√5 - 1)` (`t = (√5 - 1)/2` satisfying
`t^2 + t = 1`), `betaCantorRightInverse (a / 16)` assigns the same value at `1 / 2` and `3 / 8`
(`t = t^2 + t^3`), so no left inverse exists on `[0, 1]`. -/
theorem erratum_supercritical_betaCantor_not_invertible :
    ∃ T : BinaryTreeTruss, IsPhysicalTruss T ∧
      8 < T.inertiaRatio ∧ T.inertiaRatio < 16 ∧ trussBeta T.inertiaRatio < 0 ∧
      betaCantorRightInverse (T.inertiaRatio / 16) (sawtooth (1 / 2)) =
        betaCantorRightInverse (T.inertiaRatio / 16) (sawtooth (3 / 8)) ∧
      sawtooth (1 / 2) ≠ sawtooth (3 / 8) ∧
      ¬ ∃ f : ℝ → ℝ, ∀ y ∈ Set.Icc (0 : ℝ) 1,
        f (betaCantorRightInverse (T.inertiaRatio / 16) y) = y := by
  let T := goldenSupercriticalTruss 1
  have hPT : IsPhysicalTruss T := isPhysicalTruss_goldenSupercriticalTruss one_pos
  obtain ⟨ha8, ha16⟩ := goldenSupercriticalTruss_inertiaRatio_bounds
  have ha_eq : T.inertiaRatio = 8 * (Real.sqrt 5 - 1) := rfl
  have hbeta : trussBeta T.inertiaRatio < 0 := by
    rw [trussBeta_def, ha_eq]
    linarith
  let t : ℝ := (Real.sqrt 5 - 1) / 2
  have ht_eq_ratio : T.inertiaRatio / 16 = t := by
    rw [ha_eq]
    dsimp [t]
    ring
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have ht_quad : t ^ 2 + t = 1 := by
    dsimp [t]
    linear_combination (1 / 4 : ℝ) * hsq5
  have ht_lt_one : t < 1 := by
    have h3 : Real.sqrt 5 < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    dsimp [t]
    linarith
  have ht_abs : |t| < 1 := by
    have h2 : (2 : ℝ) < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num)
    exact abs_lt.mpr ⟨by dsimp [t]; linarith, ht_lt_one⟩
  have hprop : Real.IsProperDigits threeEighthsDigits := fun N ↦ by
    refine ⟨N + 3, by omega, ?_⟩
    have h0 : threeEighthsDigits (N + 3) = 0 := rfl
    rw [h0]
    simp
  have hof : Real.ofDigits threeEighthsDigits = 3 / 8 := by
    have hsum := (Real.summable_ofDigitsTerm (digits := threeEighthsDigits)).sum_add_tsum_nat_add 3
    have htail : ∑' i : ℕ, Real.ofDigitsTerm threeEighthsDigits (i + 3) = 0 := by
      have hzero : ∀ i : ℕ, Real.ofDigitsTerm threeEighthsDigits (i + 3) = 0 := fun i ↦ by
        have hd : threeEighthsDigits (i + 3) = 0 := rfl
        simp [Real.ofDigitsTerm, hd]
      simp [hzero]
    have hhead : ∑ i ∈ Finset.range 3, Real.ofDigitsTerm threeEighthsDigits i = 3 / 8 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp [Real.ofDigitsTerm, threeEighthsDigits]
      norm_num
    rw [hhead, htail, add_zero] at hsum
    exact hsum.symm
  have hdig : Real.digits (3 / 8 : ℝ) 2 = threeEighthsDigits := by
    rw [← hof]
    exact Real.digits_ofDigits_of_isProperDigits one_lt_two hprop
  have hmem38 : (3 / 8 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hdy38 : Real.dyadicPowerSeries t (3 / 8) = t ^ 2 + t ^ 3 := by
    have hsum := (Real.summable_dyadicPowerSeries t (3 / 8) ht_abs).sum_add_tsum_nat_add 3
    have htail : ∑' n : ℕ, Real.dyadicDigit (3 / 8) (n + 3 + 1) * t ^ (n + 3 + 1) = 0 := by
      have hzero : ∀ n : ℕ,
          Real.dyadicDigit (3 / 8) (n + 3 + 1) * t ^ (n + 3 + 1) = 0 := fun n ↦ by
        rw [Real.dyadicDigit_of_mem_Ico hmem38 (n + 3), hdig]
        have hd : threeEighthsDigits (n + 3) = 0 := rfl
        simp [hd]
      simp [hzero]
    have hhead : ∑ n ∈ Finset.range 3,
        Real.dyadicDigit (3 / 8) (n + 1) * t ^ (n + 1) = t ^ 2 + t ^ 3 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      rw [Real.dyadicDigit_of_mem_Ico hmem38 0, Real.dyadicDigit_of_mem_Ico hmem38 1,
        Real.dyadicDigit_of_mem_Ico hmem38 2, hdig]
      simp [threeEighthsDigits]
    rw [hhead, htail, add_zero] at hsum
    exact hsum.symm.trans rfl
  have hsaw_half : sawtooth (1 / 2 : ℝ) = 1 / 2 := by
    rw [sawtooth_def, Real.distToNat_half]
  have hsaw_38 : sawtooth (3 / 8 : ℝ) = 3 / 8 := by
    rw [sawtooth_def, Real.distToNat_eq_of_mem_Icc_zero_half ⟨by norm_num, by norm_num⟩]
  have hcoll : betaCantorRightInverse (T.inertiaRatio / 16) (sawtooth (1 / 2)) =
      betaCantorRightInverse (T.inertiaRatio / 16) (sawtooth (3 / 8)) := by
    rw [ht_eq_ratio, hsaw_half, hsaw_38, betaCantorRightInverse_def,
      betaCantorRightInverse_def, Real.dyadicPowerSeries_half_arg, hdy38]
    congr 1
    linear_combination -t * ht_quad
  have hne : sawtooth (1 / 2 : ℝ) ≠ sawtooth (3 / 8) := by
    rw [hsaw_half, hsaw_38]
    norm_num
  refine ⟨T, hPT, ha_eq ▸ ha8, ha_eq ▸ ha16, hbeta, hcoll, hne, ?_⟩
  rintro ⟨f, hf⟩
  have h12_mem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h38_mem : (3 / 8 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h1 := hf (1 / 2) h12_mem
  have h2 := hf (3 / 8) h38_mem
  rw [← hsaw_half, hcoll, hsaw_38] at h1
  linarith [h1, h2]

/-- Counterexample to applying Eq. (62) [TeX `\label{eq:68}`] (`D_\Psi`) on `1 < a < 8` and
Eq. (64) [TeX `\label{eq:70}`] (`D_C`) on `8 < a < 16` as geometric box-counting / Hausdorff
dimensions (`dimension.tex`, Eqs. (62)–(65) [TeX `\label{eq:68}`–`\label{eq:70}`,
`D_\Psi + 1/D_C = 2`]):
1. At `subcriticalTruss 1` (`a = 2 < 8`), `D_\Psi(2) = -1 < 1 = \dim_B(\Gamma_{1/8})`.
2. At `benchmarkTruss 1` (`a = 9 > 8`), `D_C(9/16) > 1` (exceeding ambient dimension `1` of `ℝ`)
   while `\beta = 1 - 9/8 = -1/8 < 0`. -/
theorem erratum_dimension_regime_split :
    (takagiAnalyticDim (subcriticalTruss 1).inertiaRatio = -1 ∧
      (ENNReal.ofReal (takagiAnalyticDim (subcriticalTruss 1).inertiaRatio) ≠
        Metric.upperBoxDim (Real.expTakagiGraph ((subcriticalTruss 1).inertiaRatio / 16)))) ∧
    (1 < horizontalAnalyticDim (benchmarkTruss 1).inertiaRatio ∧
      trussBeta (benchmarkTruss 1).inertiaRatio < 0) := by
  obtain ⟨_, _, _, _, hTU, htak, _⟩ := subcriticalTruss_dimension_summary one_pos
  obtain ⟨_, _, hC, hbeta, _⟩ := benchmarkTruss_dimension_summary one_pos
  refine ⟨⟨htak, ?_⟩, hC, by rw [hbeta]; norm_num⟩
  rw [htak, hTU, ENNReal.ofReal_of_nonpos (by norm_num)]
  exact zero_ne_one

end AsymptoticAndDimensionErrata

end Papers.arxiv_2012_01005
