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

public import PaperLib.Analysis.SpecialFunctions.BetaCantor.Basic
public import PaperLib.Analysis.SpecialFunctions.ExponentialTakagi.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus


/-!
# Binary Tree Truss Model, Principle of Virtual Work, and Lever-Arm Identities

This module formalizes the mechanical model and shared geometric/analytic foundations of
Rodríguez-Cuadrado and San Martín (`arXiv:2012.01005v1`):

- **Truss parameters and physical assumptions**: `BinaryTreeTruss`, `IsPhysicalTruss`,
  `BinaryTreeTruss.withLevels`, and the benchmark truss `benchmarkTruss` ($P$ levels, bar length
  $L_i = L \cdot 2^{1-i}$, angle $\theta \in (0, \pi/2)$, Young's and shear moduli $E, G$, and
  geometric decay ratios $a, u, v > 1$ for inertia $I_i$, area $A_i$, and shear area $A_i^*$).
- **2D binary tree geometry and loaded-bar path**: `loadedBarIndex`, `barSign`, and
  `BinaryTreeTruss.nodePos`, proving `loadedBarIndex_mem_Icc`, `loadedBarIndex_parent`,
  `nodePos_vertical_dist`, and `nodePos_horizontal_dist` directly from 2D Euclidean coordinates.
- **Principle of Virtual Work**: `pvwBendingTerm`, `pvwAxialIntegralTerm`, `pvwAxialTerm`,
  `pvwShearIntegralTerm`, `pvwShearTerm`, `pvwTotalIntegral`, `pvwTotal`, and
  `pvwTotalIntegral_eq_pvwTotal`.
- **Real load system and static equilibrium**: `realEndNodeLoad`, `sum_realEndNodeLoad`,
  `realVerticalForceAtLevel`, `realBendingMoment`, `realAxialStress`, and `realShearStress`.
- **End-node coordinates, sawtooth distance, and diagonal limit bridges**: `verticalNodeCoord`,
  `horizontalNodeCoord`, `sawtooth`, `horizontalLeverArm`, `verticalLeverArm`,
  `tendsto_expTakagiPartial_of_tendsto`,
  `tendsto_dyadicPowerSeriesPartial_of_tendsto_of_not_dyadic`, `approxNodeIndex`, and
  `rightDyadicNodeIndex` (including `tendsto_dyadicPowerSeriesPartial_sawtooth_rightDyadic` on
  $[0, 1] \setminus \{1/2\}$, `tendsto_betaCantorFn_dyadicPowerSeriesPartial_sawtooth_rightDyadic`
  on all of $[0, 1]$, and the sharpness witness
  `not_tendsto_dyadicPowerSeriesPartial_sawtooth_at_half` at $x = 1/2$).

## Main declarations

- `BinaryTreeTruss`, `IsPhysicalTruss`, `BinaryTreeTruss.withLevels`, `benchmarkTruss`
- `BinaryTreeTruss.cosAngle`, `BinaryTreeTruss.sinAngle`, `BinaryTreeTruss.barLengthAt`,
  `BinaryTreeTruss.inertiaAt`, `BinaryTreeTruss.areaAt`, `BinaryTreeTruss.shearAreaAt`
- `loadedBarIndex`, `barSign`, `BinaryTreeTruss.nodePos`, `nodePos_vertical_dist`,
  `nodePos_horizontal_dist`
- `pvwBendingTerm`, `pvwAxialIntegralTerm`, `pvwAxialTerm`, `pvwShearIntegralTerm`,
  `pvwShearTerm`, `pvwTotalIntegral`, `pvwTotal`, `pvwTotalIntegral_eq_pvwTotal`
- `realEndNodeLoad`, `sum_realEndNodeLoad`, `realVerticalForceAtLevel`, `realBendingMoment`,
  `realAxialStress`, `realShearStress`
- `verticalNodeCoord`, `horizontalNodeCoord`, `sawtooth`, `horizontalLeverArm`,
  `verticalLeverArm`, `tendsto_expTakagiPartial_of_tendsto`,
  `tendsto_dyadicPowerSeriesPartial_of_tendsto_of_not_dyadic`, `approxNodeIndex`,
  `rightDyadicNodeIndex`

## Source correspondence

- `modelo.tex` (Section 2, Eqs. (1)–(8), Figs. 2–3
  [TeX `\label{fig:struc}`–`\label{fig:real}`]): truss structure, PVW, and real stresses.
- `vertical.tex` (Eqs. (13)–(14)): vertical-analysis end-node
  coordinates $z(w)$ and horizontal lever arms $DH_{i, j_i^*}(w)$.
- `horizontal.tex` (Eqs. (33)–(34), (38), (59)
  [TeX `\label{eq:37}`–`\label{eq:38}`, `\label{eq:65}`]): $z^*(w)$, $DV$.

## Formalization Notes

None in Section 2 (`modelo.tex`). Note for the diagonal limit bridges of Section 4: because
$\sigma(y) \le 1/2$ everywhere with equality only at $y = 1/2$, while $z_P^*(w) = (w-1)/(2^P-1)$
has odd denominator $2^P - 1$ and never hits $1/2$, $\sigma(z_P^*(w_P))$ approaches $1/2$ strictly
from the left whenever $z_P^*(w_P) \to 1/2$, so $C_{P,t}(\sigma(z_P^*(w_P))) \to t^2/(1-t)$ rather
than $C_t(1/2) = t$ for $t \notin \{0, 1/2\}$ (though composition with the $\beta$-Cantor
staircase $f_\beta$ still converges to $\sigma(1/2) = 1/2$ since $[t, 1-t]$ is the central
plateau gap of $f_\beta$).
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2012_01005

/-! ### Section 1: Binary Tree Truss Parameters and Physical Assumptions -/

section TrussParameters

/-- Geometric and material parameters of a symmetric $P$-level binary tree truss. -/
@[ext]
structure BinaryTreeTruss where
  /-- Number of branching levels $P$. -/
  levels : ℕ
  /-- Length $L$ of first-level bars. -/
  barLength : ℝ
  /-- Inclination angle $\theta$ of every bar with respect to the horizontal axis. -/
  angle : ℝ
  /-- Young's modulus $E$ of the bars. -/
  youngModulus : ℝ
  /-- Shear modulus $G$ of the bars. -/
  shearModulus : ℝ
  /-- Second moment of area $I$ of first-level bars. -/
  inertia : ℝ
  /-- Inter-level inertia reduction ratio $a$. -/
  inertiaRatio : ℝ
  /-- Cross-sectional area $A$ of first-level bars. -/
  area : ℝ
  /-- Inter-level cross-sectional area reduction ratio $u$. -/
  areaRatio : ℝ
  /-- Cross-sectional shear area $A^*$ of first-level bars. -/
  shearArea : ℝ
  /-- Inter-level shear area reduction ratio $v$. -/
  shearAreaRatio : ℝ

/-- Physical admissibility conditions for a binary tree truss: positive dimensions and moduli,
acute bar angle $\theta \in (0, \pi / 2)$, and strict reduction ratios $a, u, v > 1$. -/
class IsPhysicalTruss (T : BinaryTreeTruss) : Prop where
  /-- The structure has at least one level ($P > 0$). -/
  levels_pos : 0 < T.levels
  /-- First-level bar length $L$ is strictly positive. -/
  barLength_pos : 0 < T.barLength
  /-- Inclination angle $\theta$ is strictly positive. -/
  angle_pos : 0 < T.angle
  /-- Inclination angle $\theta$ is strictly acute ($\theta < \pi / 2$). -/
  angle_lt_half_pi : T.angle < Real.pi / 2
  /-- Young's modulus $E$ is strictly positive. -/
  youngModulus_pos : 0 < T.youngModulus
  /-- Shear modulus $G$ is strictly positive. -/
  shearModulus_pos : 0 < T.shearModulus
  /-- First-level moment of inertia $I$ is strictly positive. -/
  inertia_pos : 0 < T.inertia
  /-- Inertia reduction ratio satisfies $a > 1$. -/
  one_lt_inertiaRatio : 1 < T.inertiaRatio
  /-- First-level cross-sectional area $A$ is strictly positive. -/
  area_pos : 0 < T.area
  /-- Area reduction ratio satisfies $u > 1$. -/
  one_lt_areaRatio : 1 < T.areaRatio
  /-- First-level shear area $A^*$ is strictly positive. -/
  shearArea_pos : 0 < T.shearArea
  /-- Shear area reduction ratio satisfies $v > 1$. -/
  one_lt_shearAreaRatio : 1 < T.shearAreaRatio

namespace IsPhysicalTruss

/-- Positivity of the inertia reduction ratio $a$. -/
theorem inertiaRatio_pos (T : BinaryTreeTruss) [hT : IsPhysicalTruss T] : 0 < T.inertiaRatio :=
  zero_lt_one.trans hT.one_lt_inertiaRatio

/-- Positivity of the area reduction ratio $u$. -/
theorem areaRatio_pos (T : BinaryTreeTruss) [hT : IsPhysicalTruss T] : 0 < T.areaRatio :=
  zero_lt_one.trans hT.one_lt_areaRatio

/-- Positivity of the shear area reduction ratio $v$. -/
theorem shearAreaRatio_pos (T : BinaryTreeTruss) [hT : IsPhysicalTruss T] :
    0 < T.shearAreaRatio :=
  zero_lt_one.trans hT.one_lt_shearAreaRatio

end IsPhysicalTruss

/-- Replace the level count of a binary tree truss `T` with `P` while keeping all bar
lengths, angles, and material parameters unchanged. -/
def BinaryTreeTruss.withLevels (T : BinaryTreeTruss) (P : ℕ) : BinaryTreeTruss :=
  { T with levels := P }

/-- Definitional unfolding of `BinaryTreeTruss.withLevels`. -/
theorem BinaryTreeTruss.withLevels_def (T : BinaryTreeTruss) (P : ℕ) :
    T.withLevels P = { T with levels := P } := rfl

@[simp, grind =] theorem BinaryTreeTruss.withLevels_levels (T : BinaryTreeTruss) (P : ℕ) :
    (T.withLevels P).levels = P := rfl

@[simp, grind =] theorem BinaryTreeTruss.withLevels_barLength (T : BinaryTreeTruss) (P : ℕ) :
    (T.withLevels P).barLength = T.barLength := rfl

@[simp, grind =] theorem BinaryTreeTruss.withLevels_angle (T : BinaryTreeTruss) (P : ℕ) :
    (T.withLevels P).angle = T.angle := rfl

@[simp, grind =] theorem BinaryTreeTruss.withLevels_youngModulus (T : BinaryTreeTruss) (P : ℕ) :
    (T.withLevels P).youngModulus = T.youngModulus := rfl

@[simp, grind =] theorem BinaryTreeTruss.withLevels_shearModulus (T : BinaryTreeTruss) (P : ℕ) :
    (T.withLevels P).shearModulus = T.shearModulus := rfl

@[simp, grind =] theorem BinaryTreeTruss.withLevels_inertia (T : BinaryTreeTruss) (P : ℕ) :
    (T.withLevels P).inertia = T.inertia := rfl

@[simp, grind =] theorem BinaryTreeTruss.withLevels_inertiaRatio (T : BinaryTreeTruss) (P : ℕ) :
    (T.withLevels P).inertiaRatio = T.inertiaRatio := rfl

@[simp, grind =] theorem BinaryTreeTruss.withLevels_area (T : BinaryTreeTruss) (P : ℕ) :
    (T.withLevels P).area = T.area := rfl

@[simp, grind =] theorem BinaryTreeTruss.withLevels_areaRatio (T : BinaryTreeTruss) (P : ℕ) :
    (T.withLevels P).areaRatio = T.areaRatio := rfl

@[simp, grind =] theorem BinaryTreeTruss.withLevels_shearArea (T : BinaryTreeTruss) (P : ℕ) :
    (T.withLevels P).shearArea = T.shearArea := rfl

@[simp, grind =] theorem BinaryTreeTruss.withLevels_shearAreaRatio (T : BinaryTreeTruss)
    (P : ℕ) : (T.withLevels P).shearAreaRatio = T.shearAreaRatio := rfl

/-- Changing the level count of a physical truss to any `P > 0` preserves `IsPhysicalTruss`. -/
theorem isPhysicalTruss_withLevels (T : BinaryTreeTruss) [hT : IsPhysicalTruss T]
    {P : ℕ} (hP : 0 < P) : IsPhysicalTruss (T.withLevels P) :=
  ⟨hP, hT.barLength_pos, hT.angle_pos, hT.angle_lt_half_pi, hT.youngModulus_pos,
    hT.shearModulus_pos, hT.inertia_pos, hT.one_lt_inertiaRatio, hT.area_pos,
    hT.one_lt_areaRatio, hT.shearArea_pos, hT.one_lt_shearAreaRatio⟩

/-- Benchmark $P$-level truss with $\theta = \pi / 3$, $E = 10^{10}$, $G = 5 \cdot 10^8$,
$L = 1/2$, $I = 3.1416 \cdot 10^{-4}$, $A = 3.1416 \cdot 10^{-2}$,
$A^* = 2.8274 \cdot 10^{-2}$, $a = 9$, $u = 3$, and $v = 3$. -/
noncomputable def benchmarkTruss (P : ℕ) : BinaryTreeTruss where
  levels := P
  barLength := 1 / 2
  angle := Real.pi / 3
  youngModulus := 10 ^ 10
  shearModulus := 5 * 10 ^ 8
  inertia := 3.1416 * 10 ^ (-4 : ℤ)
  inertiaRatio := 9
  area := 3.1416 * 10 ^ (-2 : ℤ)
  areaRatio := 3
  shearArea := 2.8274 * 10 ^ (-2 : ℤ)
  shearAreaRatio := 3

/-- Definitional unfolding of `benchmarkTruss`. -/
theorem benchmarkTruss_def (P : ℕ) :
    benchmarkTruss P =
      { levels := P
        barLength := 1 / 2
        angle := Real.pi / 3
        youngModulus := 10 ^ 10
        shearModulus := 5 * 10 ^ 8
        inertia := 3.1416 * 10 ^ (-4 : ℤ)
        inertiaRatio := 9
        area := 3.1416 * 10 ^ (-2 : ℤ)
        areaRatio := 3
        shearArea := 2.8274 * 10 ^ (-2 : ℤ)
        shearAreaRatio := 3 } := rfl

/-- For every `P > 0`, `benchmarkTruss P` satisfies all physical truss assumptions. -/
theorem isPhysicalTruss_benchmarkTruss {P : ℕ} (hP : 0 < P) :
    IsPhysicalTruss (benchmarkTruss P) := by
  rw [benchmarkTruss_def]
  exact ⟨hP, by norm_num, by positivity, by linarith [Real.pi_pos], by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end TrussParameters

/-! ### Section 2: Level-Dependent Geometric and Material Properties -/

section LevelProperties

/-- Cosine $c = \cos\theta$ of the bar inclination angle. -/
noncomputable def BinaryTreeTruss.cosAngle (T : BinaryTreeTruss) : ℝ := Real.cos T.angle

/-- Sine $s = \sin\theta$ of the bar inclination angle. -/
noncomputable def BinaryTreeTruss.sinAngle (T : BinaryTreeTruss) : ℝ := Real.sin T.angle

/-- Length $L_i = L \cdot 2^{1 - i}$ of each bar at level $i$. -/
noncomputable def BinaryTreeTruss.barLengthAt (T : BinaryTreeTruss) (i : ℕ) : ℝ :=
  T.barLength * (2 : ℝ) ^ (1 - (i : ℤ))

/-- Moment of inertia $I_i = I \cdot a^{1 - i}$ of each bar at level $i$. -/
noncomputable def BinaryTreeTruss.inertiaAt (T : BinaryTreeTruss) (i : ℕ) : ℝ :=
  T.inertia * T.inertiaRatio ^ (1 - (i : ℤ))

/-- Cross-sectional area $A_i = A \cdot u^{1 - i}$ of each bar at level $i$. -/
noncomputable def BinaryTreeTruss.areaAt (T : BinaryTreeTruss) (i : ℕ) : ℝ :=
  T.area * T.areaRatio ^ (1 - (i : ℤ))

/-- Cross-sectional shear area $A_i^* = A^* \cdot v^{1 - i}$ of each bar at level $i$. -/
noncomputable def BinaryTreeTruss.shearAreaAt (T : BinaryTreeTruss) (i : ℕ) : ℝ :=
  T.shearArea * T.shearAreaRatio ^ (1 - (i : ℤ))

@[simp, grind =] theorem BinaryTreeTruss.cosAngle_def (T : BinaryTreeTruss) :
    T.cosAngle = Real.cos T.angle := rfl

@[simp, grind =] theorem BinaryTreeTruss.sinAngle_def (T : BinaryTreeTruss) :
    T.sinAngle = Real.sin T.angle := rfl

@[simp, grind =] theorem BinaryTreeTruss.barLengthAt_def (T : BinaryTreeTruss) (i : ℕ) :
    T.barLengthAt i = T.barLength * (2 : ℝ) ^ (1 - (i : ℤ)) := rfl

@[simp, grind =] theorem BinaryTreeTruss.inertiaAt_def (T : BinaryTreeTruss) (i : ℕ) :
    T.inertiaAt i = T.inertia * T.inertiaRatio ^ (1 - (i : ℤ)) := rfl

@[simp, grind =] theorem BinaryTreeTruss.areaAt_def (T : BinaryTreeTruss) (i : ℕ) :
    T.areaAt i = T.area * T.areaRatio ^ (1 - (i : ℤ)) := rfl

@[simp, grind =] theorem BinaryTreeTruss.shearAreaAt_def (T : BinaryTreeTruss) (i : ℕ) :
    T.shearAreaAt i = T.shearArea * T.shearAreaRatio ^ (1 - (i : ℤ)) := rfl

/-- Positivity of $c = \cos\theta$ for a physical truss. -/
theorem BinaryTreeTruss.cosAngle_pos (T : BinaryTreeTruss) [hT : IsPhysicalTruss T] :
    0 < T.cosAngle :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hT.angle_pos, Real.pi_pos], hT.angle_lt_half_pi⟩

/-- Positivity of $s = \sin\theta$ for a physical truss. -/
theorem BinaryTreeTruss.sinAngle_pos (T : BinaryTreeTruss) [hT : IsPhysicalTruss T] :
    0 < T.sinAngle :=
  Real.sin_pos_of_pos_of_lt_pi hT.angle_pos (by linarith [hT.angle_lt_half_pi, Real.pi_pos])

/-- Positivity of the level-$i$ bar length $L_i$ for a physical truss. -/
theorem BinaryTreeTruss.barLengthAt_pos (T : BinaryTreeTruss) [hT : IsPhysicalTruss T] (i : ℕ) :
    0 < T.barLengthAt i :=
  mul_pos hT.barLength_pos (zpow_pos zero_lt_two _)

/-- Positivity of the level-$i$ moment of inertia $I_i$ for a physical truss. -/
theorem BinaryTreeTruss.inertiaAt_pos (T : BinaryTreeTruss) [hT : IsPhysicalTruss T] (i : ℕ) :
    0 < T.inertiaAt i :=
  mul_pos hT.inertia_pos (zpow_pos (IsPhysicalTruss.inertiaRatio_pos T) _)

/-- Positivity of the level-$i$ cross-sectional area $A_i$ for a physical truss. -/
theorem BinaryTreeTruss.areaAt_pos (T : BinaryTreeTruss) [hT : IsPhysicalTruss T] (i : ℕ) :
    0 < T.areaAt i :=
  mul_pos hT.area_pos (zpow_pos (IsPhysicalTruss.areaRatio_pos T) _)

/-- Positivity of the level-$i$ shear area $A_i^*$ for a physical truss. -/
theorem BinaryTreeTruss.shearAreaAt_pos (T : BinaryTreeTruss) [hT : IsPhysicalTruss T] (i : ℕ) :
    0 < T.shearAreaAt i :=
  mul_pos hT.shearArea_pos (zpow_pos (IsPhysicalTruss.shearAreaRatio_pos T) _)

end LevelProperties

/-! ### Section 3: End-Node Coordinates, Sawtooth Distance, and Lever Arms -/

section CoordinatesAndLeverArms

/-- Vertical-displacement end-node coordinate $z(w) \in [0, 1]$ for $1 \le w \le 2^P$:
$z(w) = \frac{w - 1}{2^P - 1}\left(1 - \frac{1}{2^P}\right) + \frac{1}{2^{P+1}}$. -/
noncomputable def verticalNodeCoord (P w : ℕ) : ℝ :=
  ((w : ℝ) - 1) / ((2 : ℝ) ^ P - 1) * (1 - 1 / (2 : ℝ) ^ P) + 1 / (2 : ℝ) ^ (P + 1)

/-- Definitional unfolding of `verticalNodeCoord`. -/
theorem verticalNodeCoord_def (P w : ℕ) :
    verticalNodeCoord P w =
      ((w : ℝ) - 1) / ((2 : ℝ) ^ P - 1) * (1 - 1 / (2 : ℝ) ^ P) + 1 / (2 : ℝ) ^ (P + 1) := rfl

/-- Closed-form simplification $z(w) = \frac{2w - 1}{2^{P+1}}$ for $P \ge 1$. -/
theorem verticalNodeCoord_eq {P : ℕ} (hP : 1 ≤ P) (w : ℕ) :
    verticalNodeCoord P w = (2 * (w : ℝ) - 1) / (2 : ℝ) ^ (P + 1) := by
  have hsub_ne : (2 : ℝ) ^ P - 1 ≠ 0 :=
    sub_ne_zero.mpr (one_lt_pow₀ one_lt_two (by omega)).ne'
  have hpow_ne : (2 : ℝ) ^ P ≠ 0 := by positivity
  rw [verticalNodeCoord_def, pow_succ]
  field_simp [hsub_ne, hpow_ne]; ring

/-- Every end-node coordinate $z(w)$ for $1 \le w \le 2^P$ ($P \ge 1$) lies in $[0, 1]$. -/
theorem verticalNodeCoord_mem_Icc {P w : ℕ} (hP : 1 ≤ P) (hw1 : 1 ≤ w) (hwP : w ≤ 2 ^ P) :
    verticalNodeCoord P w ∈ Set.Icc (0 : ℝ) 1 := by
  rw [verticalNodeCoord_eq hP w, Set.mem_Icc]
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (P + 1) := by positivity
  have hw1' : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw1
  have hwP' : (w : ℝ) ≤ (2 : ℝ) ^ P := by exact_mod_cast hwP
  refine ⟨div_nonneg (by linarith) hpow_pos.le, ?_⟩
  rw [div_le_one hpow_pos, pow_succ']; linarith

/-- Horizontal-displacement end-node coordinate $z^*(w) = \frac{w - 1}{2^P - 1}$. -/
noncomputable def horizontalNodeCoord (P w : ℕ) : ℝ :=
  ((w : ℝ) - 1) / ((2 : ℝ) ^ P - 1)

/-- Definitional unfolding of `horizontalNodeCoord`. -/
theorem horizontalNodeCoord_def (P w : ℕ) :
    horizontalNodeCoord P w = ((w : ℝ) - 1) / ((2 : ℝ) ^ P - 1) := rfl

/-- Every end-node coordinate $z^*(w)$ for $1 \le w \le 2^P$ ($P \ge 1$) lies in $[0, 1]$. -/
theorem horizontalNodeCoord_mem_Icc {P w : ℕ} (hP : 1 ≤ P) (hw1 : 1 ≤ w) (hwP : w ≤ 2 ^ P) :
    horizontalNodeCoord P w ∈ Set.Icc (0 : ℝ) 1 := by
  rw [horizontalNodeCoord_def, Set.mem_Icc]
  have hsub_pos : (0 : ℝ) < (2 : ℝ) ^ P - 1 := sub_pos.mpr (one_lt_pow₀ one_lt_two (by omega))
  have hw1' : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw1
  have hwP' : (w : ℝ) ≤ (2 : ℝ) ^ P := by exact_mod_cast hwP
  exact ⟨div_nonneg (by linarith) hsub_pos.le, (div_le_one hsub_pos).mpr (by linarith)⟩

/-- Uniform proximity $|z(w) - z^*(w)| \le 2^{-(P+1)}$ between the two end-node coordinate
conventions for $1 \le w \le 2^P$ ($P \ge 1$). -/
theorem abs_verticalNodeCoord_sub_horizontalNodeCoord_le {P w : ℕ} (hP : 1 ≤ P)
    (hw1 : 1 ≤ w) (hwP : w ≤ 2 ^ P) :
    |verticalNodeCoord P w - horizontalNodeCoord P w| ≤ 1 / (2 : ℝ) ^ (P + 1) := by
  have hsub_pos : (0 : ℝ) < (2 : ℝ) ^ P - 1 := sub_pos.mpr (one_lt_pow₀ one_lt_two (by omega))
  have hpow1_pos : (0 : ℝ) < (2 : ℝ) ^ (P + 1) := by positivity
  have hw1' : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw1
  have hwP' : (w : ℝ) ≤ (2 : ℝ) ^ P := by exact_mod_cast hwP
  have hdiff : verticalNodeCoord P w - horizontalNodeCoord P w =
      ((2 : ℝ) ^ P - 2 * (w : ℝ) + 1) / ((2 : ℝ) ^ (P + 1) * ((2 : ℝ) ^ P - 1)) := by
    rw [verticalNodeCoord_eq hP w, horizontalNodeCoord_def, pow_succ]
    field_simp [hsub_pos.ne']; ring
  rw [hdiff, abs_div, abs_of_pos (mul_pos hpow1_pos hsub_pos)]
  have habs_num : |(2 : ℝ) ^ P - 2 * (w : ℝ) + 1| ≤ (2 : ℝ) ^ P - 1 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  calc |(2 : ℝ) ^ P - 2 * (w : ℝ) + 1| / ((2 : ℝ) ^ (P + 1) * ((2 : ℝ) ^ P - 1))
      ≤ ((2 : ℝ) ^ P - 1) / ((2 : ℝ) ^ (P + 1) * ((2 : ℝ) ^ P - 1)) :=
        div_le_div_of_nonneg_right habs_num (mul_pos hpow1_pos hsub_pos).le
    _ = 1 / (2 : ℝ) ^ (P + 1) := by field_simp [hsub_pos.ne']

/-- Sawtooth distance function $\sigma(x) = \min_{k \in \mathbb{N}} |x - k|$. -/
noncomputable def sawtooth (x : ℝ) : ℝ := Real.distToNat x

@[simp, grind =] theorem sawtooth_def (x : ℝ) : sawtooth x = Real.distToNat x := rfl

/-- For nonnegative $x$, `sawtooth x` coincides with `Real.distToInt x`. -/
theorem sawtooth_eq_distToInt_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    sawtooth x = Real.distToInt x :=
  Real.distToNat_eq_distToInt_of_nonneg hx

private lemma sawtooth_eq_half_sub_abs {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    sawtooth y = 1 / 2 - |y - 1 / 2| := by
  rcases le_total y (1 / 2) with hy_le | hy_ge
  · rw [sawtooth_def, Real.distToNat_eq_of_mem_Icc_zero_half ⟨hy.1, hy_le⟩,
      abs_of_nonpos (by linarith)]; ring
  · rw [sawtooth_def, Real.distToNat_eq_of_mem_Icc_half_one ⟨hy_ge, hy.2⟩,
      abs_of_nonneg (by linarith)]; ring

/-- Horizontal lever arm $DH_{i, j_i^*}(w)$ from the bottom end of the level-$i$ loaded bar
to end node $w$. -/
noncomputable def BinaryTreeTruss.horizontalLeverArm (T : BinaryTreeTruss) (i w : ℕ) : ℝ :=
  4 * T.cosAngle * T.barLength *
    (1 / (2 : ℝ) ^ i -
      sawtooth ((2 : ℝ) ^ (i - 1) * verticalNodeCoord T.levels w) / (2 : ℝ) ^ (i - 1))

/-- Vertical lever arm $DV_{i, j_i^*}(w)$ from the bottom end of the level-$i$ loaded bar
to end node $w$. -/
noncomputable def BinaryTreeTruss.verticalLeverArm (T : BinaryTreeTruss) (i _w : ℕ) : ℝ :=
  T.sinAngle * T.barLength * ((2 : ℝ) ^ (2 - (i : ℤ)) - (2 : ℝ) ^ (1 - (T.levels : ℤ)))

@[simp, grind =]
theorem BinaryTreeTruss.horizontalLeverArm_def (T : BinaryTreeTruss) (i w : ℕ) :
    T.horizontalLeverArm i w =
      4 * T.cosAngle * T.barLength *
        (1 / (2 : ℝ) ^ i -
          sawtooth ((2 : ℝ) ^ (i - 1) * verticalNodeCoord T.levels w) / (2 : ℝ) ^ (i - 1)) := rfl

@[simp, grind =]
theorem BinaryTreeTruss.verticalLeverArm_def (T : BinaryTreeTruss) (i w : ℕ) :
    T.verticalLeverArm i w =
      T.sinAngle * T.barLength *
        ((2 : ℝ) ^ (2 - (i : ℤ)) - (2 : ℝ) ^ (1 - (T.levels : ℤ))) := rfl

end CoordinatesAndLeverArms

/-! ### Section 4: Genuine 2D Binary Tree Geometry and Loaded-Bar Path -/

section TreeGeometry

/-- Index $j_i^* \in \{1, \dots, 2^i\}$ of the unique level-$i$ bar carrying the unit virtual
load applied to end node $w \in \{1, \dots, 2^P\}$. -/
def loadedBarIndex (P i w : ℕ) : ℕ :=
  (w - 1) / 2 ^ (P - i) + 1

/-- Definitional unfolding of `loadedBarIndex`. -/
theorem loadedBarIndex_def (P i w : ℕ) :
    loadedBarIndex P i w = (w - 1) / 2 ^ (P - i) + 1 := rfl

/-- Orientation sign of bar $j$: $+1$ for odd (left-branching) bars and $-1$ for even
(right-branching) bars. -/
noncomputable def barSign (j : ℕ) : ℝ :=
  if j % 2 = 1 then 1 else -1

/-- Definitional unfolding of `barSign`. -/
theorem barSign_def (j : ℕ) : barSign j = if j % 2 = 1 then 1 else -1 := rfl

/-- 2D Euclidean coordinates $(x_{i, n}, y_{i, n})$ of node $n \in \{1, \dots, 2^i\}$ at level $i$,
starting from $(0, 0)$ at level $0$ and branching by length $L_{i+1}$ at angle $\theta$. -/
noncomputable def BinaryTreeTruss.nodePos (T : BinaryTreeTruss) : ℕ → ℕ → ℝ × ℝ
  | 0, _ => (0, 0)
  | i + 1, n =>
    let parent := T.nodePos i ((n + 1) / 2)
    (parent.1 - barSign n * T.barLengthAt (i + 1) * T.cosAngle,
     parent.2 + T.barLengthAt (i + 1) * T.sinAngle)

/-- At level `0`, `BinaryTreeTruss.nodePos` is at the origin `(0, 0)`. -/
@[simp] theorem BinaryTreeTruss.nodePos_zero (T : BinaryTreeTruss) (n : ℕ) :
    T.nodePos 0 n = (0, 0) := rfl

/-- Inductive step for `BinaryTreeTruss.nodePos` from level `i` to level `i + 1`. -/
theorem BinaryTreeTruss.nodePos_succ (T : BinaryTreeTruss) (i n : ℕ) :
    T.nodePos (i + 1) n =
      ((T.nodePos i ((n + 1) / 2)).1 - barSign n * T.barLengthAt (i + 1) * T.cosAngle,
       (T.nodePos i ((n + 1) / 2)).2 + T.barLengthAt (i + 1) * T.sinAngle) := rfl

/-- For $i \le P$ and $1 \le w \le 2^P$, the loaded bar index $j_i^*$ lies in
$\{1, \dots, 2^i\}$. -/
theorem loadedBarIndex_mem_Icc {P i w : ℕ} (hiP : i ≤ P)
    (hw1 : 1 ≤ w) (hwP : w ≤ 2 ^ P) :
    loadedBarIndex P i w ∈ Finset.Icc 1 (2 ^ i) := by
  rw [Finset.mem_Icc, loadedBarIndex_def]
  constructor
  · exact Nat.succ_le_succ (Nat.zero_le _)
  · suffices hdiv : (w - 1) / 2 ^ (P - i) < 2 ^ i from Nat.succ_le_of_lt hdiv
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.add_sub_of_le hiP]
    exact Nat.lt_of_lt_of_le (Nat.sub_lt hw1 zero_lt_one) hwP

/-- Parent relation along the loaded-bar path: for $i < P$, $(j_{i+1}^* + 1) / 2 = j_i^*$. -/
theorem loadedBarIndex_parent {P i w : ℕ} (hiP : i < P) :
    (loadedBarIndex P (i + 1) w + 1) / 2 = loadedBarIndex P i w := by
  rw [loadedBarIndex_def, loadedBarIndex_def]
  have hsub : P - i = P - (i + 1) + 1 := by omega
  rw [show (w - 1) / 2 ^ (P - (i + 1)) + 1 + 1 = (w - 1) / 2 ^ (P - (i + 1)) + 2 by omega,
    Nat.add_div_right _ (by decide : 0 < 2), Nat.div_div_eq_div_mul, ← pow_succ, ← hsub]

private lemma nodePos_snd (T : BinaryTreeTruss) (i n : ℕ) :
    (T.nodePos i n).2 = T.barLength * T.sinAngle * (2 - (2 : ℝ) ^ (1 - (i : ℤ))) := by
  induction i generalizing n with
  | zero => simp
  | succ i ih =>
    rw [BinaryTreeTruss.nodePos_succ, ih ((n + 1) / 2), BinaryTreeTruss.barLengthAt_def]
    have hpow : (2 : ℝ) ^ (1 - (i : ℤ)) = 2 * (2 : ℝ) ^ (1 - ((i + 1 : ℕ) : ℤ)) := by
      rw [show (1 : ℤ) - (i : ℤ) = 1 + (1 - ((i + 1 : ℕ) : ℤ)) by omega,
        zpow_add₀ two_ne_zero, zpow_one]
    rw [hpow]; ring

private lemma nodePos_fst (T : BinaryTreeTruss) :
    ∀ (i n : ℕ), 1 ≤ n → n ≤ 2 ^ i →
      (T.nodePos i n).1 =
        4 * T.cosAngle * T.barLength * ((2 * (n : ℝ) - 1) / (2 : ℝ) ^ (i + 1) - 1 / 2)
  | 0, n, hn1, hn2 => by
    have hn : n = 1 := by simp at hn2; omega
    subst hn; simp; norm_num
  | i + 1, n, hn1, hn2 => by
    rw [BinaryTreeTruss.nodePos_succ,
      nodePos_fst T i ((n + 1) / 2) (by omega) (by rw [pow_succ'] at hn2; omega),
      BinaryTreeTruss.barLengthAt_def]
    have hpow : (2 : ℝ) ^ (1 - ((i + 1 : ℕ) : ℤ)) = 4 / (2 : ℝ) ^ (i + 2) := by
      rw [show (1 : ℤ) - ((i + 1 : ℕ) : ℤ) = -((i : ℤ)) by omega,
        zpow_neg, zpow_natCast, pow_add]; ring
    have hparent_lin : 4 * (((n + 1) / 2 : ℕ) : ℝ) - 2 - barSign n = 2 * (n : ℝ) - 1 := by
      rw [barSign_def]; split_ifs
      · have : (((n + 1) / 2 : ℕ) : ℝ) * 2 = (n : ℝ) + 1 :=
          by exact_mod_cast (by omega : ((n + 1) / 2 : ℕ) * 2 = n + 1)
        linarith
      · have : (((n + 1) / 2 : ℕ) : ℝ) * 2 = (n : ℝ) :=
          by exact_mod_cast (by omega : ((n + 1) / 2 : ℕ) * 2 = n)
        linarith
    have hne1 : (2 : ℝ) ^ (i + 1) ≠ 0 := by positivity
    rw [hpow, show i + 1 + 1 = i + 2 by omega,
      show (2 : ℝ) ^ (i + 2) = 2 * (2 : ℝ) ^ (i + 1) by rw [pow_succ']]
    field_simp [hne1]
    calc T.cosAngle * T.barLength *
          (2 * (2 * (((n + 1) / 2 : ℕ) : ℝ) - 1) - (2 : ℝ) ^ (i + 1) - barSign n)
        = T.cosAngle * T.barLength *
            ((4 * (((n + 1) / 2 : ℕ) : ℝ) - 2 - barSign n) - (2 : ℝ) ^ (i + 1)) := by ring
      _ = T.cosAngle * T.barLength * (2 * (n : ℝ) - 1 - (2 : ℝ) ^ (i + 1)) := by
          rw [hparent_lin]

/-- Vertical distance between end node $w$ and the bottom end of its level-$i$ loaded bar
equals `T.verticalLeverArm i w` for every $i \ge 1$. -/
theorem nodePos_vertical_dist (T : BinaryTreeTruss) {i w : ℕ} (hi1 : 1 ≤ i) :
    (T.nodePos T.levels w).2 -
      (T.nodePos (i - 1) (loadedBarIndex T.levels (i - 1) w)).2 =
      T.verticalLeverArm i w := by
  rw [nodePos_snd, nodePos_snd, BinaryTreeTruss.verticalLeverArm_def]
  have hexp : (1 : ℤ) - ((i - 1 : ℕ) : ℤ) = 2 - (i : ℤ) := by omega
  rw [hexp]; ring

/-- Horizontal distance between end node $w$ and the bottom end of its level-$i$ loaded bar
equals `T.horizontalLeverArm i w` for every physical truss `T`. -/
theorem nodePos_horizontal_dist (T : BinaryTreeTruss) [hT : IsPhysicalTruss T] {i w : ℕ}
    (hi1 : 1 ≤ i) (hiP : i ≤ T.levels) (hw1 : 1 ≤ w) (hwP : w ≤ 2 ^ T.levels) :
    |(T.nodePos T.levels w).1 -
      (T.nodePos (i - 1) (loadedBarIndex T.levels (i - 1) w)).1| =
      T.horizontalLeverArm i w := by
  set P := T.levels; set k := i - 1
  have hik : i = k + 1 := by omega
  have hP1 : 1 ≤ P := by omega
  have hj_mem := Finset.mem_Icc.mp (loadedBarIndex_mem_Icc (by omega : k ≤ P) hw1 hwP)
  rw [nodePos_fst T P w hw1 hwP, nodePos_fst T k (loadedBarIndex P k w) hj_mem.1 hj_mem.2,
    BinaryTreeTruss.horizontalLeverArm_def]
  have hfactor :
      4 * T.cosAngle * T.barLength * ((2 * (w : ℝ) - 1) / (2 : ℝ) ^ (P + 1) - 1 / 2) -
        4 * T.cosAngle * T.barLength *
          ((2 * (loadedBarIndex P k w : ℝ) - 1) / (2 : ℝ) ^ (k + 1) - 1 / 2) =
      (4 * T.cosAngle * T.barLength) *
        ((2 * (w : ℝ) - 1) / (2 : ℝ) ^ (P + 1) -
          (2 * (loadedBarIndex P k w : ℝ) - 1) / (2 : ℝ) ^ (k + 1)) := by ring
  have hpos_pref : 0 ≤ 4 * T.cosAngle * T.barLength := by
    have := T.cosAngle_pos.le; have := hT.barLength_pos.le; positivity
  rw [hfactor, abs_mul, abs_of_nonneg hpos_pref]
  congr 1
  let q : ℕ := (w - 1) / 2 ^ (P - k)
  let r : ℕ := (w - 1) % 2 ^ (P - k)
  have hqr : 2 ^ (P - k) * q + r = w - 1 := Nat.div_add_mod (w - 1) (2 ^ (P - k))
  have hr_lt : r < 2 ^ (P - k) := Nat.mod_lt (w - 1) (by positivity)
  have hw_eq : (w : ℝ) = (2 : ℝ) ^ (P - k) * (q : ℝ) + (r : ℝ) + 1 := by
    exact_mod_cast (by omega : w = 2 ^ (P - k) * q + r + 1)
  have hj_eq : (loadedBarIndex P k w : ℝ) = (q : ℝ) + 1 := by
    exact_mod_cast (rfl : loadedBarIndex P k w = q + 1)
  have hpow_Pk : (2 : ℝ) ^ (P + 1) = (2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (P - k) := by
    rw [← pow_add, show k + 1 + (P - k) = P + 1 by omega]
  have hpow_kPk1 : (2 : ℝ) ^ (P + 1) = (2 : ℝ) ^ k * (2 : ℝ) ^ (P - k + 1) := by
    rw [← pow_add, show k + (P - k + 1) = P + 1 by omega]
  have hnePk : (2 : ℝ) ^ (P - k) ≠ 0 := by positivity
  have hnek1 : (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
  have hnek : (2 : ℝ) ^ k ≠ 0 := by positivity
  let y : ℝ := (2 * (r : ℝ) + 1) / (2 : ℝ) ^ (P - k + 1)
  have hy_mem : y ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
    have hr_le : (r : ℝ) ≤ (2 : ℝ) ^ (P - k) - 1 := by
      have h1le : 1 ≤ 2 ^ (P - k) := Nat.one_le_two_pow
      simpa [Nat.cast_sub h1le] using
        (Nat.cast_le.mpr (by omega : r ≤ 2 ^ (P - k) - 1) : (r : ℝ) ≤ ((2 ^ (P - k) - 1 : ℕ) : ℝ))
    rw [pow_succ']; linarith
  have harg : (2 : ℝ) ^ k * verticalNodeCoord P w = y + (q : ℝ) := by
    dsimp [y]; rw [verticalNodeCoord_eq hP1 w, hw_eq, hpow_kPk1, pow_succ]
    field_simp [hnek, hnePk]; ring
  have hsaw : sawtooth ((2 : ℝ) ^ k * verticalNodeCoord P w) = 1 / 2 - |y - 1 / 2| := by
    rw [harg, sawtooth_def, Real.distToNat_add_natCast hy_mem.1 q, ← sawtooth_def,
      sawtooth_eq_half_sub_abs hy_mem]
  have hlhs : (2 * (w : ℝ) - 1) / (2 : ℝ) ^ (P + 1) -
      (2 * (loadedBarIndex P k w : ℝ) - 1) / (2 : ℝ) ^ (k + 1) =
      (2 * (r : ℝ) + 1 - (2 : ℝ) ^ (P - k)) / (2 : ℝ) ^ (P + 1) := by
    rw [hw_eq, hj_eq, hpow_Pk]; field_simp [hnek1, hnePk]; ring
  have hrhs : 1 / (2 : ℝ) ^ i -
      sawtooth ((2 : ℝ) ^ (i - 1) * verticalNodeCoord P w) / (2 : ℝ) ^ (i - 1) =
      |2 * (r : ℝ) + 1 - (2 : ℝ) ^ (P - k)| / (2 : ℝ) ^ (P + 1) := by
    rw [hik, Nat.add_sub_cancel, hsaw]
    have hy_sub : y - 1 / 2 = (2 * (r : ℝ) + 1 - (2 : ℝ) ^ (P - k)) / (2 : ℝ) ^ (P - k + 1) := by
      dsimp [y]; rw [pow_succ']; field_simp [hnePk]
    rw [hy_sub, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (P - k + 1)),
      hpow_kPk1, pow_succ]
    field_simp [hnek, hnePk]; ring
  rw [hlhs, hrhs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (P + 1))]

end TreeGeometry

/-! ### Section 5: Principle of Virtual Work -/

section PrincipleOfVirtualWork

/-- Bending-moment virtual work term
$\sum_{i=1}^P \sum_{j=1}^{2^i} \int_0^{L_i} \frac{M_{i,j}^V(x) M_{i,j}^R(x)}{E I_i} \, dx$. -/
noncomputable def BinaryTreeTruss.pvwBendingTerm (T : BinaryTreeTruss)
    (MV MR : ℕ → ℕ → ℝ → ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 T.levels, ∑ j ∈ Finset.Icc 1 (2 ^ i),
    ∫ x in (0 : ℝ)..(T.barLengthAt i),
      (MV i j x * MR i j x) / (T.youngModulus * T.inertiaAt i)

theorem BinaryTreeTruss.pvwBendingTerm_def (T : BinaryTreeTruss) (MV MR : ℕ → ℕ → ℝ → ℝ) :
    T.pvwBendingTerm MV MR = ∑ i ∈ Finset.Icc 1 T.levels, ∑ j ∈ Finset.Icc 1 (2 ^ i),
      ∫ x in (0 : ℝ)..(T.barLengthAt i),
        (MV i j x * MR i j x) / (T.youngModulus * T.inertiaAt i) := rfl

/-- Integral axial-stress virtual work term
$\sum_{i=1}^P \sum_{j=1}^{2^i} \int_0^{L_i} \frac{N_{i,j}^V(x) N_{i,j}^R(x)}{E A_i} \, dx$. -/
noncomputable def BinaryTreeTruss.pvwAxialIntegralTerm (T : BinaryTreeTruss)
    (NV NR : ℕ → ℕ → ℝ → ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 T.levels, ∑ j ∈ Finset.Icc 1 (2 ^ i),
    ∫ x in (0 : ℝ)..(T.barLengthAt i),
      (NV i j x * NR i j x) / (T.youngModulus * T.areaAt i)

/-- Constant-stress axial virtual work term
$\sum_{i=1}^P \sum_{j=1}^{2^i} \frac{N_{i,j}^V N_{i,j}^R L 2^{1-i}}{E A_i}$. -/
noncomputable def BinaryTreeTruss.pvwAxialTerm (T : BinaryTreeTruss)
    (NV NR : ℕ → ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 T.levels, ∑ j ∈ Finset.Icc 1 (2 ^ i),
    (NV i j * NR i j * T.barLengthAt i) / (T.youngModulus * T.areaAt i)

theorem BinaryTreeTruss.pvwAxialTerm_def (T : BinaryTreeTruss) (NV NR : ℕ → ℕ → ℝ) :
    T.pvwAxialTerm NV NR = ∑ i ∈ Finset.Icc 1 T.levels, ∑ j ∈ Finset.Icc 1 (2 ^ i),
      (NV i j * NR i j * T.barLengthAt i) / (T.youngModulus * T.areaAt i) := rfl

/-- Integral shear-stress virtual work term
$\sum_{i=1}^P \sum_{j=1}^{2^i} \int_0^{L_i} \frac{T_{i,j}^V(x) T_{i,j}^R(x)}{G A_i^*} \, dx$. -/
noncomputable def BinaryTreeTruss.pvwShearIntegralTerm (T : BinaryTreeTruss)
    (TV TR : ℕ → ℕ → ℝ → ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 T.levels, ∑ j ∈ Finset.Icc 1 (2 ^ i),
    ∫ x in (0 : ℝ)..(T.barLengthAt i),
      (TV i j x * TR i j x) / (T.shearModulus * T.shearAreaAt i)

/-- Constant-stress shear virtual work term
$\sum_{i=1}^P \sum_{j=1}^{2^i} \frac{T_{i,j}^V T_{i,j}^R L 2^{1-i}}{G A_i^*}$. -/
noncomputable def BinaryTreeTruss.pvwShearTerm (T : BinaryTreeTruss)
    (TV TR : ℕ → ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 T.levels, ∑ j ∈ Finset.Icc 1 (2 ^ i),
    (TV i j * TR i j * T.barLengthAt i) / (T.shearModulus * T.shearAreaAt i)

theorem BinaryTreeTruss.pvwShearTerm_def (T : BinaryTreeTruss) (TV TR : ℕ → ℕ → ℝ) :
    T.pvwShearTerm TV TR = ∑ i ∈ Finset.Icc 1 T.levels, ∑ j ∈ Finset.Icc 1 (2 ^ i),
      (TV i j * TR i j * T.barLengthAt i) / (T.shearModulus * T.shearAreaAt i) := rfl

/-- Total internal virtual work in integral form. -/
noncomputable def BinaryTreeTruss.pvwTotalIntegral (T : BinaryTreeTruss)
    (MV MR NV NR TV TR : ℕ → ℕ → ℝ → ℝ) : ℝ :=
  T.pvwBendingTerm MV MR + T.pvwAxialIntegralTerm NV NR + T.pvwShearIntegralTerm TV TR

/-- Total internal virtual work with bar-wise constant axial and shear stresses. -/
noncomputable def BinaryTreeTruss.pvwTotal (T : BinaryTreeTruss)
    (MV MR : ℕ → ℕ → ℝ → ℝ) (NV NR TV TR : ℕ → ℕ → ℝ) : ℝ :=
  T.pvwBendingTerm MV MR + T.pvwAxialTerm NV NR + T.pvwShearTerm TV TR

theorem BinaryTreeTruss.pvwTotal_def (T : BinaryTreeTruss)
    (MV MR : ℕ → ℕ → ℝ → ℝ) (NV NR TV TR : ℕ → ℕ → ℝ) :
    T.pvwTotal MV MR NV NR TV TR =
      T.pvwBendingTerm MV MR + T.pvwAxialTerm NV NR + T.pvwShearTerm TV TR := rfl

/-- For bar-wise constant axial and shear stresses, the integral virtual work `pvwTotalIntegral`
reduces to `pvwTotal`. -/
theorem BinaryTreeTruss.pvwTotalIntegral_eq_pvwTotal (T : BinaryTreeTruss)
    (MV MR : ℕ → ℕ → ℝ → ℝ) (NV NR TV TR : ℕ → ℕ → ℝ) :
    T.pvwTotalIntegral MV MR (fun i j _ ↦ NV i j) (fun i j _ ↦ NR i j)
      (fun i j _ ↦ TV i j) (fun i j _ ↦ TR i j) =
      T.pvwTotal MV MR NV NR TV TR := by
  simp only [BinaryTreeTruss.pvwTotalIntegral, BinaryTreeTruss.pvwTotal,
    BinaryTreeTruss.pvwAxialIntegralTerm, BinaryTreeTruss.pvwAxialTerm,
    BinaryTreeTruss.pvwShearIntegralTerm, BinaryTreeTruss.pvwShearTerm]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring

end PrincipleOfVirtualWork

/-! ### Section 6: Real Load System and Static Equilibrium -/

section RealLoadSystem

/-- Downward vertical load $1 / 2^P$ applied to each end node of a $P$-level truss under
unit total vertical load $F = 1$. -/
noncomputable def realEndNodeLoad (P : ℕ) : ℝ := 1 / (2 : ℝ) ^ P

/-- Definitional unfolding of `realEndNodeLoad`. -/
theorem realEndNodeLoad_def (P : ℕ) : realEndNodeLoad P = 1 / (2 : ℝ) ^ P := rfl

/-- The $2^P$ end-node loads sum to the unit total load $1$. -/
theorem sum_realEndNodeLoad (P : ℕ) :
    ∑ _w ∈ Finset.Icc 1 (2 ^ P), realEndNodeLoad P = 1 := by
  rw [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul, realEndNodeLoad_def]
  have hpow : (2 : ℝ) ^ P ≠ 0 := by positivity
  push_cast; field_simp [hpow]

/-- Vertical force $2^{-i}$ transmitted through each level-$i$ bar. -/
noncomputable def realVerticalForceAtLevel (i : ℕ) : ℝ := (2 : ℝ) ^ (-(i : ℤ))

/-- Definitional unfolding of `realVerticalForceAtLevel`. -/
theorem realVerticalForceAtLevel_def (i : ℕ) :
    realVerticalForceAtLevel i = (2 : ℝ) ^ (-(i : ℤ)) := rfl

/-- Each level-$i$ bar ($i \le P$) collects the vertical loads of its $2^{P - i}$ descendant
end nodes, totaling $2^{P - i} \cdot 2^{-P} = 2^{-i}$. -/
theorem realVerticalForceAtLevel_eq_mul {P i : ℕ} (hi : i ≤ P) :
    (2 ^ (P - i) : ℝ) * realEndNodeLoad P = realVerticalForceAtLevel i := by
  rw [realEndNodeLoad_def, realVerticalForceAtLevel_def, zpow_neg, zpow_natCast]
  have hpow : (2 : ℝ) ^ P = (2 : ℝ) ^ i * (2 : ℝ) ^ (P - i) := by
    rw [← pow_add, Nat.add_sub_of_le hi]
  rw [hpow]; field_simp [pow_ne_zero i (two_ne_zero' ℝ), pow_ne_zero (P - i) (two_ne_zero' ℝ)]

/-- Real bending moment $M_{i,j}^R(x) = c \, 2^{-i} (L \, 2^{1-i} - x)$ along a level-$i$ bar. -/
noncomputable def BinaryTreeTruss.realBendingMoment (T : BinaryTreeTruss) (i _j : ℕ) (x : ℝ) : ℝ :=
  T.cosAngle * (2 : ℝ) ^ (-(i : ℤ)) * (T.barLengthAt i - x)

/-- Real axial stress $N_{i,j}^R = s \, 2^{-i}$ along a level-$i$ bar. -/
noncomputable def BinaryTreeTruss.realAxialStress (T : BinaryTreeTruss) (i _j : ℕ) : ℝ :=
  T.sinAngle * (2 : ℝ) ^ (-(i : ℤ))

/-- Real shear stress $T_{i,j}^R = c \, 2^{-i}$ along a level-$i$ bar. -/
noncomputable def BinaryTreeTruss.realShearStress (T : BinaryTreeTruss) (i _j : ℕ) : ℝ :=
  T.cosAngle * (2 : ℝ) ^ (-(i : ℤ))

@[simp, grind =]
theorem BinaryTreeTruss.realBendingMoment_def (T : BinaryTreeTruss) (i j : ℕ) (x : ℝ) :
    T.realBendingMoment i j x = T.cosAngle * (2 : ℝ) ^ (-(i : ℤ)) * (T.barLengthAt i - x) := rfl

@[simp, grind =]
theorem BinaryTreeTruss.realAxialStress_def (T : BinaryTreeTruss) (i j : ℕ) :
    T.realAxialStress i j = T.sinAngle * (2 : ℝ) ^ (-(i : ℤ)) := rfl

@[simp, grind =]
theorem BinaryTreeTruss.realShearStress_def (T : BinaryTreeTruss) (i j : ℕ) :
    T.realShearStress i j = T.cosAngle * (2 : ℝ) ^ (-(i : ℤ)) := rfl

/-- At the bottom end $x = 0$, the real bending moment equals $c \, L \, 2^{1 - 2i}$. -/
theorem BinaryTreeTruss.realBendingMoment_zero (T : BinaryTreeTruss) (i j : ℕ) :
    T.realBendingMoment i j 0 = T.cosAngle * T.barLength * (2 : ℝ) ^ (1 - 2 * (i : ℤ)) := by
  rw [BinaryTreeTruss.realBendingMoment_def, BinaryTreeTruss.barLengthAt_def, sub_zero]
  have hexp : -(i : ℤ) + (1 - (i : ℤ)) = 1 - 2 * (i : ℤ) := by omega
  calc T.cosAngle * (2 : ℝ) ^ (-(i : ℤ)) * (T.barLength * (2 : ℝ) ^ (1 - (i : ℤ)))
      = T.cosAngle * T.barLength * ((2 : ℝ) ^ (-(i : ℤ)) * (2 : ℝ) ^ (1 - (i : ℤ))) := by ring
    _ = T.cosAngle * T.barLength * (2 : ℝ) ^ (-(i : ℤ) + (1 - (i : ℤ))) := by
        rw [← zpow_add₀ two_ne_zero]
    _ = T.cosAngle * T.barLength * (2 : ℝ) ^ (1 - 2 * (i : ℤ)) := by rw [hexp]

/-- At the upper end $x = L_i$, the real bending moment vanishes. -/
theorem BinaryTreeTruss.realBendingMoment_barLengthAt (T : BinaryTreeTruss) (i j : ℕ) :
    T.realBendingMoment i j (T.barLengthAt i) = 0 := by simp [BinaryTreeTruss.realBendingMoment_def]

/-- Static equilibrium decomposition of the real axial stress:
$N_{i,j}^R = \sin\theta \cdot 2^{-i}$. -/
theorem BinaryTreeTruss.realAxialStress_eq_sin_mul (T : BinaryTreeTruss) (i j : ℕ) :
    T.realAxialStress i j = T.sinAngle * realVerticalForceAtLevel i := rfl

/-- Static equilibrium decomposition of the real shear stress:
$T_{i,j}^R = \cos\theta \cdot 2^{-i}$. -/
theorem BinaryTreeTruss.realShearStress_eq_cos_mul (T : BinaryTreeTruss) (i j : ℕ) :
    T.realShearStress i j = T.cosAngle * realVerticalForceAtLevel i := rfl

export BinaryTreeTruss
  (horizontalLeverArm verticalLeverArm pvwBendingTerm pvwAxialIntegralTerm pvwAxialTerm
   pvwShearIntegralTerm pvwShearTerm pvwTotalIntegral pvwTotal pvwTotalIntegral_eq_pvwTotal
   realBendingMoment realAxialStress realShearStress realBendingMoment_zero
   realBendingMoment_barLengthAt realAxialStress_eq_sin_mul realShearStress_eq_cos_mul)

end RealLoadSystem

/-! ### Section 7: Diagonal Limit Bridges and Node Approximants -/

section ConvergenceHelpers

/-- Diagonal convergence of exponential Takagi partial sums: if $|r| < 1$, $u_k \to x$,
and $N_k \to \infty$, then $\Psi_{r, N_k}(u_k) \to \Psi_r(x)$. -/
theorem tendsto_expTakagiPartial_of_tendsto {r x : ℝ} (hr : |r| < 1)
    {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 x)) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    Tendsto (fun k ↦ Real.expTakagiPartial r (N k) (u k)) atTop (𝓝 (Real.expTakagi r x)) := by
  have hcont : Tendsto (fun k ↦ Real.expTakagi r (u k)) atTop (𝓝 (Real.expTakagi r x)) :=
    (Real.continuous_expTakagi hr).continuousAt.tendsto.comp hu
  have hpow : Tendsto (fun n : ℕ ↦ |r| ^ n / (2 * (1 - |r|))) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg r) hr).div_const (2 * (1 - |r|))
  have hdiff : Tendsto
      (fun k ↦ Real.expTakagiPartial r (N k) (u k) - Real.expTakagi r (u k)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k ↦ ?_) (hpow.comp hN)
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact Real.abs_expTakagi_sub_expTakagiPartial_le hr (N k) (u k)
  simpa using hdiff.add hcont

private lemma dyadicPowerSeriesPartial_eq_of_mem_Ico {u₀ : ℝ} (hu0 : u₀ ∈ Set.Ico (0 : ℝ) 1)
    (K : ℕ) (t : ℝ) :
    let a := Real.digits u₀ 2
    let tail := Real.ofDigits (fun i ↦ a (i + K))
    ∀ u : ℝ, u₀ - ((2 : ℝ) ^ K)⁻¹ * tail ≤ u → u < u₀ + ((2 : ℝ) ^ K)⁻¹ * (1 - tail) →
      Real.dyadicPowerSeriesPartial K t u = Real.dyadicPowerSeriesPartial K t u₀ := by
  intro a tail u hlo hhi
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
  let z : ℝ := (2 : ℝ) ^ K * (u - u₀) + tail
  have hz_mem : z ∈ Set.Ico (0 : ℝ) 1 := ⟨by
      have h1 : -tail ≤ (2 : ℝ) ^ K * (u - u₀) :=
        calc -tail = (2 : ℝ) ^ K * (-(((2 : ℝ) ^ K)⁻¹ * tail)) := by field_simp [hpow_pos.ne']
          _ ≤ (2 : ℝ) ^ K * (u - u₀) := mul_le_mul_of_nonneg_left (by linarith) hpow_pos.le
      linarith, by
      have h2 : (2 : ℝ) ^ K * (u - u₀) < 1 - tail :=
        calc (2 : ℝ) ^ K * (u - u₀) < (2 : ℝ) ^ K * (((2 : ℝ) ^ K)⁻¹ * (1 - tail)) :=
              mul_lt_mul_of_pos_left (by linarith) hpow_pos
          _ = 1 - tail := by field_simp [hpow_pos.ne']
      linarith⟩
  let b : ℕ → Fin 2 := fun i ↦ if i < K then a i else Real.digits z 2 (i - K)
  have hb_prop : Real.IsProperDigits b := by
    rw [← Real.isProperDigits_shift_iff (k := K)]
    exact (funext fun i ↦ by simp [b] : (fun i ↦ b (i + K)) = Real.digits z 2) ▸
      Real.isProperDigits_digits one_lt_two hz_mem
  have hof : Real.ofDigits b = u := by
    have ha_split : (∑ i ∈ Finset.range K, Real.ofDigitsTerm a i) +
        ((2 : ℝ) ^ K)⁻¹ * tail = u₀ := by
      simpa [tail] using (Real.ofDigits_eq_sum_add_ofDigits a K).symm.trans
        (Real.ofDigits_digits one_lt_two hu0)
    rw [Real.ofDigits_eq_sum_add_ofDigits b K]
    have hpre : ∑ i ∈ Finset.range K, Real.ofDigitsTerm b i =
        ∑ i ∈ Finset.range K, Real.ofDigitsTerm a i := Finset.sum_congr rfl fun i hi ↦ by
      simp only [Real.ofDigitsTerm, b, Finset.mem_range.mp hi, ↓reduceIte]
    have hsuf : Real.ofDigits (fun i ↦ b (i + K)) = z := by
      rw [show (fun i ↦ b (i + K)) = Real.digits z 2 from funext fun i ↦ by simp [b],
        Real.ofDigits_digits one_lt_two hz_mem]
    have hinv : ((2 : ℝ) ^ K)⁻¹ * (2 : ℝ) ^ K = 1 := inv_mul_cancel₀ hpow_pos.ne'
    rw [hpre, hsuf]
    calc (∑ i ∈ Finset.range K, Real.ofDigitsTerm a i) + ((2 : ℝ) ^ K)⁻¹ * z
        = ((∑ i ∈ Finset.range K, Real.ofDigitsTerm a i) + ((2 : ℝ) ^ K)⁻¹ * tail) +
            (((2 : ℝ) ^ K)⁻¹ * (2 : ℝ) ^ K) * (u - u₀) := by dsimp [z]; ring
      _ = u₀ + 1 * (u - u₀) := by rw [ha_split, hinv]
      _ = u := by ring
  have hu_mem : u ∈ Set.Ico (0 : ℝ) 1 := hof ▸ hb_prop.ofDigits_mem_Ico one_lt_two
  have hdig_u : Real.digits u 2 = b :=
    hof ▸ Real.digits_ofDigits_of_isProperDigits one_lt_two hb_prop
  rw [Real.dyadicPowerSeriesPartial_def, Real.dyadicPowerSeriesPartial_def]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [Real.dyadicDigit_of_mem_Ico hu_mem n, Real.dyadicDigit_of_mem_Ico hu0 n, hdig_u]
  simp only [b, Finset.mem_range.mp hn, ↓reduceIte]; dsimp only [a]

private lemma abs_dyadicPowerSeriesPartial_sub_le {t : ℝ} (ht : |t| < 1) {K N : ℕ}
    (hKN : K ≤ N) (u target : ℝ) :
    |Real.dyadicPowerSeriesPartial N t u - target| ≤
      2 * (|t| ^ (K + 1) / (1 - |t|)) + |Real.dyadicPowerSeriesPartial K t u - target| := by
  have hb1 := Real.abs_dyadicPowerSeries_sub_partial_le ht N u
  have hb2 := Real.abs_dyadicPowerSeries_sub_partial_le ht K u
  have hpow_le : |t| ^ (N + 1) / (1 - |t|) ≤ |t| ^ (K + 1) / (1 - |t|) :=
    div_le_div_of_nonneg_right (pow_le_pow_of_le_one (abs_nonneg t) ht.le (by omega))
      (sub_pos.mpr ht).le
  have h12 := abs_add_le
    (Real.dyadicPowerSeriesPartial N t u - Real.dyadicPowerSeries t u)
    (Real.dyadicPowerSeries t u - Real.dyadicPowerSeriesPartial K t u)
  have h123 := abs_add_le
    ((Real.dyadicPowerSeriesPartial N t u - Real.dyadicPowerSeries t u) +
      (Real.dyadicPowerSeries t u - Real.dyadicPowerSeriesPartial K t u))
    (Real.dyadicPowerSeriesPartial K t u - target)
  have hsplit : Real.dyadicPowerSeriesPartial N t u - target =
      ((Real.dyadicPowerSeriesPartial N t u - Real.dyadicPowerSeries t u) +
        (Real.dyadicPowerSeries t u - Real.dyadicPowerSeriesPartial K t u)) +
      (Real.dyadicPowerSeriesPartial K t u - target) := by ring
  rw [abs_sub_comm (Real.dyadicPowerSeriesPartial N t u)] at h12
  rw [hsplit]; linarith

private lemma tendsto_dyadicPowerSeriesPartial_of_mem_nhds {t u₀ : ℝ} (ht : |t| < 1)
    {u : ℕ → ℝ} {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (hmatch : ∀ K : ℕ, ∀ᶠ k in atTop,
      Real.dyadicPowerSeriesPartial K t (u k) = Real.dyadicPowerSeriesPartial K t u₀) :
    Tendsto (fun k ↦ Real.dyadicPowerSeriesPartial (N k) t (u k))
      atTop (𝓝 (Real.dyadicPowerSeries t u₀)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlim : Tendsto (fun K : ℕ ↦ 3 * (|t| ^ (K + 1) / (1 - |t|))) atTop (𝓝 0) := by
    simpa using ((((tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg t) ht).comp
      (tendsto_add_atTop_nat 1)).div_const (1 - |t|)).const_mul 3)
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
  have hK_lt : 3 * (|t| ^ (K + 1) / (1 - |t|)) < ε := by
    have h0 : 0 ≤ 3 * (|t| ^ (K + 1) / (1 - |t|)) :=
      mul_nonneg (by norm_num) (div_nonneg (by positivity) (sub_pos.mpr ht).le)
    have hdist := hK K le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h0] at hdist; exact hdist
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (hmatch K)
  obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp (tendsto_atTop.mp hN K)
  refine ⟨max M₁ M₂, fun k hk ↦ ?_⟩
  have hmid := abs_dyadicPowerSeriesPartial_sub_le ht (hM₂ k (le_trans (le_max_right _ _) hk))
    (u k) (Real.dyadicPowerSeries t u₀)
  rw [hM₁ k (le_trans (le_max_left _ _) hk)] at hmid
  have hb3 := Real.abs_dyadicPowerSeries_sub_partial_le ht K u₀
  rw [abs_sub_comm] at hb3
  rw [Real.dist_eq]; linarith

private lemma ofDigits_digits_shift_mem_Ico {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) (K : ℕ) :
    Real.ofDigits (fun i ↦ Real.digits u 2 (i + K)) ∈ Set.Ico (0 : ℝ) 1 :=
  (Real.isProperDigits_shift_iff.mpr (Real.isProperDigits_digits one_lt_two hu)).ofDigits_mem_Ico
    one_lt_two

/-- Diagonal convergence of dyadic power series partial sums at any non-dyadic limit point `x`:
if `|t| < 1`, `u k → x`, `N k → ∞`, and `x` is not a dyadic rational, then
`dyadicPowerSeriesPartial (N k) t (u k) → dyadicPowerSeries t x`. -/
theorem tendsto_dyadicPowerSeriesPartial_of_tendsto_of_not_dyadic {t x : ℝ} (ht : |t| < 1)
    {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 x))
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (hx_nd : ∀ k : ℕ, ¬ ∃ m : ℤ, (2 : ℝ) ^ k * x = m) :
    Tendsto (fun k ↦ Real.dyadicPowerSeriesPartial (N k) t (u k))
      atTop (𝓝 (Real.dyadicPowerSeries t x)) := by
  by_cases hx_mem : x ∈ Set.Icc (0 : ℝ) 1
  · have hx_ico : x ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨hx_mem.1, lt_of_le_of_ne hx_mem.2 fun h ↦ hx_nd 0 ⟨1, by simp [h]⟩⟩
    refine tendsto_dyadicPowerSeriesPartial_of_mem_nhds ht hN fun K ↦ ?_
    let a := Real.digits x 2
    let tail := Real.ofDigits (fun i ↦ a (i + K))
    have htail_mem : tail ∈ Set.Ico (0 : ℝ) 1 := ofDigits_digits_shift_mem_Ico hx_ico K
    have htail_pos : 0 < tail := by
      refine lt_of_le_of_ne htail_mem.1 fun htail0 ↦ ?_
      refine hx_nd K ⟨∑ i ∈ Finset.range K, (a i : ℤ) * (2 : ℤ) ^ (K - 1 - i), ?_⟩
      have hmul := Real.mul_pow_ofDigits_eq a K
      rw [Real.ofDigits_digits one_lt_two hx_ico] at hmul
      change (2 : ℝ) ^ K * x = (∑ i ∈ Finset.range K, (a i : ℝ) * (2 : ℝ) ^ (K - 1 - i)) + tail
        at hmul
      push_cast; rw [← htail0, add_zero] at hmul; exact hmul
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
    have hlo := sub_lt_self x (mul_pos (inv_pos.mpr hpow_pos) htail_pos)
    have hhi := lt_add_of_pos_right x (mul_pos (inv_pos.mpr hpow_pos) (sub_pos.mpr htail_mem.2))
    filter_upwards [hu (Ioo_mem_nhds hlo hhi)] with k hk
    exact dyadicPowerSeriesPartial_eq_of_mem_Ico hx_ico K t (u k) hk.1.le hk.2
  · have hx_zero : Real.dyadicPowerSeries t x = 0 := by
      rw [Real.dyadicPowerSeries_def]
      simp_rw [Real.dyadicDigit_of_notMem_Icc hx_mem, zero_mul, tsum_zero]
    rw [hx_zero]
    have h_ev : ∀ᶠ k in atTop, Real.dyadicPowerSeriesPartial (N k) t (u k) = 0 := by
      filter_upwards [hu (isClosed_Icc.isOpen_compl.mem_nhds hx_mem)] with k hk
      rw [Real.dyadicPowerSeriesPartial_def]
      simp_rw [Real.dyadicDigit_of_notMem_Icc hk, zero_mul, Finset.sum_const_zero]
    exact tendsto_const_nhds.congr' (h_ev.mono fun _ h ↦ h.symm)

private lemma tendsto_dyadicPowerSeriesPartial_of_tendsto_right {t u₀ : ℝ} (ht : |t| < 1)
    (hu0 : u₀ ∈ Set.Ico (0 : ℝ) 1) {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 u₀))
    (hge : ∀ᶠ k in atTop, u₀ ≤ u k) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    Tendsto (fun k ↦ Real.dyadicPowerSeriesPartial (N k) t (u k))
      atTop (𝓝 (Real.dyadicPowerSeries t u₀)) := by
  refine tendsto_dyadicPowerSeriesPartial_of_mem_nhds ht hN fun K ↦ ?_
  let tail := Real.ofDigits (fun i ↦ Real.digits u₀ 2 (i + K))
  have htail_mem : tail ∈ Set.Ico (0 : ℝ) 1 := ofDigits_digits_shift_mem_Ico hu0 K
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
  have htail_nn : 0 ≤ ((2 : ℝ) ^ K)⁻¹ * tail := mul_nonneg (inv_pos.mpr hpow_pos).le htail_mem.1
  filter_upwards [hge, hu (Iio_mem_nhds
    (lt_add_of_pos_right u₀ (mul_pos (inv_pos.mpr hpow_pos) (sub_pos.mpr htail_mem.2))))]
    with k hk_ge hk_lt
  exact dyadicPowerSeriesPartial_eq_of_mem_Ico hu0 K t (u k) (by linarith) hk_lt

private lemma mul_two_pow_sub_one_le {x : ℝ} (hx : x ≤ 1) (P : ℕ) :
    x * ((2 : ℝ) ^ P - 1) ≤ ((2 ^ P - 1 : ℕ) : ℝ) := by
  have h1le : 1 ≤ 2 ^ P := Nat.one_le_two_pow
  have hsub_nn : (0 : ℝ) ≤ (2 : ℝ) ^ P - 1 := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ P := by exact_mod_cast h1le
    linarith
  rw [Nat.cast_sub h1le]; push_cast; nlinarith

private lemma abs_nat_div_sub_le {x D : ℝ} {m : ℕ} (hD : 0 < D)
    (h1 : (m : ℝ) ≤ x * D) (h2 : x * D ≤ (m : ℝ) + 1) :
    |(m : ℝ) / D - x| ≤ 1 / D := by
  have hdiv : 1 / D * D = 1 := one_div_mul_cancel hD.ne'
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · rw [sub_le_iff_le_add, div_le_iff₀ hD, add_mul, hdiv]; linarith
  · rw [sub_le_comm, le_div_iff₀ hD, sub_mul, hdiv]; linarith

/-- Canonical node index in $\{1, \dots, 2^P\}$ whose normalized coordinate converges to
$x \in [0, 1]$ as $P \to \infty$. -/
noncomputable def approxNodeIndex (x : ℝ) (P : ℕ) : ℕ :=
  min (Nat.floor (x * ((2 : ℝ) ^ P - 1)) + 1) (2 ^ P)

/-- Definitional unfolding of `approxNodeIndex`. -/
theorem approxNodeIndex_def (x : ℝ) (P : ℕ) :
    approxNodeIndex x P = min (Nat.floor (x * ((2 : ℝ) ^ P - 1)) + 1) (2 ^ P) := rfl

/-- For every $x \in \mathbb{R}$ and $P \in \mathbb{N}$, `approxNodeIndex x P` lies in
$\{1, \dots, 2^P\}$. -/
theorem approxNodeIndex_mem_Icc (x : ℝ) (P : ℕ) :
    1 ≤ approxNodeIndex x P ∧ approxNodeIndex x P ≤ 2 ^ P :=
  ⟨le_min (by omega) Nat.one_le_two_pow, min_le_right _ _⟩

private lemma tendsto_inv_two_pow_sub_one :
    Tendsto (fun P : ℕ ↦ 1 / ((2 : ℝ) ^ P - 1)) atTop (𝓝 0) :=
  (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (-1 : ℝ)
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))).congr fun _ ↦ (one_div _).symm

/-- Convergence of the horizontal-analysis node coordinate $z_P^*(\mathrm{approxNodeIndex}\;x\;P)$
to $x$ for every $x \in [0, 1]$. -/
theorem tendsto_horizontalNodeCoord_approxNodeIndex {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun P : ℕ ↦ horizontalNodeCoord P (approxNodeIndex x P)) atTop (𝓝 x) := by
  have hbound : ∀ᶠ P : ℕ in atTop,
      ‖horizontalNodeCoord P (approxNodeIndex x P) - x‖ ≤ 1 / ((2 : ℝ) ^ P - 1) := by
    filter_upwards [eventually_ge_atTop 1] with P hP
    have hsub_pos : (0 : ℝ) < (2 : ℝ) ^ P - 1 := sub_pos.mpr (one_lt_pow₀ one_lt_two (by omega))
    have hfl_le : Nat.floor (x * ((2 : ℝ) ^ P - 1)) ≤ 2 ^ P - 1 :=
      Nat.floor_le_of_le (mul_two_pow_sub_one_le hx.2 P)
    have hmin_eq : approxNodeIndex x P = Nat.floor (x * ((2 : ℝ) ^ P - 1)) + 1 :=
      min_eq_left (Nat.add_le_of_le_sub Nat.one_le_two_pow hfl_le)
    rw [Real.norm_eq_abs, horizontalNodeCoord_def, hmin_eq]
    have hcast : ((Nat.floor (x * ((2 : ℝ) ^ P - 1)) + 1 : ℕ) : ℝ) - 1 =
        (Nat.floor (x * ((2 : ℝ) ^ P - 1)) : ℝ) := by push_cast; ring
    rw [hcast]
    exact abs_nat_div_sub_le hsub_pos (Nat.floor_le (mul_nonneg hx.1 hsub_pos.le))
      (Nat.lt_floor_add_one _).le
  exact tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm' hbound tendsto_inv_two_pow_sub_one)

/-- Convergence of the vertical-analysis node coordinate $z_P(\mathrm{approxNodeIndex}\;x\;P)$
to $x$ for every $x \in [0, 1]$. -/
theorem tendsto_verticalNodeCoord_approxNodeIndex {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun P : ℕ ↦ verticalNodeCoord P (approxNodeIndex x P)) atTop (𝓝 x) := by
  have hdiff :
      Tendsto (fun P : ℕ ↦
        verticalNodeCoord P (approxNodeIndex x P) -
          horizontalNodeCoord P (approxNodeIndex x P)) atTop (𝓝 0) := by
    have hbound : ∀ᶠ P : ℕ in atTop,
        ‖verticalNodeCoord P (approxNodeIndex x P) -
          horizontalNodeCoord P (approxNodeIndex x P)‖ ≤ 1 / (2 : ℝ) ^ (P + 1) := by
      filter_upwards [eventually_ge_atTop 1] with P hP
      have hmem := approxNodeIndex_mem_Icc x P
      simpa [Real.norm_eq_abs] using
        abs_verticalNodeCoord_sub_horizontalNodeCoord_le hP hmem.1 hmem.2
    have hlim : Tendsto (fun P : ℕ ↦ 1 / (2 : ℝ) ^ (P + 1)) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp
        ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 1))).congr
        fun _ ↦ (one_div _).symm
    exact squeeze_zero_norm' hbound hlim
  simpa using hdiff.add (tendsto_horizontalNodeCoord_approxNodeIndex hx)

/-- Sawtooth-monotone dyadic node approximant in $\{1, \dots, 2^P\}$: approaches $x$ from the
right on $[0, 1/2)$ and from the left on $(1/2, 1]$ so that $\sigma(z_P^*(w_P))$ approaches
$\sigma(x)$ from above on $[0, 1] \setminus \{1/2\}$, while approaching $(1/2)^-$ at $x = 1/2$. -/
noncomputable def rightDyadicNodeIndex (x : ℝ) (P : ℕ) : ℕ :=
  if x < 1 / 2 then
    min (Nat.ceil (x * ((2 : ℝ) ^ P - 1)) + 1) (2 ^ P)
  else if x = 1 / 2 then
    2 ^ (P - 1)
  else
    min (Nat.floor (x * ((2 : ℝ) ^ P - 1)) + 1) (2 ^ P)

/-- Definitional unfolding of `rightDyadicNodeIndex`. -/
theorem rightDyadicNodeIndex_def (x : ℝ) (P : ℕ) :
    rightDyadicNodeIndex x P =
      if x < 1 / 2 then
        min (Nat.ceil (x * ((2 : ℝ) ^ P - 1)) + 1) (2 ^ P)
      else if x = 1 / 2 then
        2 ^ (P - 1)
      else
        min (Nat.floor (x * ((2 : ℝ) ^ P - 1)) + 1) (2 ^ P) := rfl

/-- For every $x \in \mathbb{R}$ and $P \in \mathbb{N}$, `rightDyadicNodeIndex x P` lies in
$\{1, \dots, 2^P\}$. -/
theorem rightDyadicNodeIndex_mem_Icc (x : ℝ) (P : ℕ) :
    1 ≤ rightDyadicNodeIndex x P ∧ rightDyadicNodeIndex x P ≤ 2 ^ P := by
  rw [rightDyadicNodeIndex_def]
  split_ifs
  · exact ⟨le_min (by omega) Nat.one_le_two_pow, min_le_right _ _⟩
  · exact ⟨Nat.one_le_two_pow, Nat.pow_le_pow_right (by decide) (Nat.sub_le P 1)⟩
  · exact ⟨le_min (by omega) Nat.one_le_two_pow, min_le_right _ _⟩

private lemma horizontalNodeCoord_rightDyadic_lt {x : ℝ} (hx0 : 0 ≤ x) (hx_half : x < 1 / 2)
    {P : ℕ} (hP : 1 ≤ P) :
    x ≤ horizontalNodeCoord P (rightDyadicNodeIndex x P) ∧
      horizontalNodeCoord P (rightDyadicNodeIndex x P) ≤ x + 1 / ((2 : ℝ) ^ P - 1) := by
  have hsub_pos : (0 : ℝ) < (2 : ℝ) ^ P - 1 := sub_pos.mpr (one_lt_pow₀ one_lt_two (by omega))
  have hceil_le : Nat.ceil (x * ((2 : ℝ) ^ P - 1)) ≤ 2 ^ P - 1 :=
    Nat.ceil_le.mpr (mul_two_pow_sub_one_le (by linarith) P)
  have hidx : rightDyadicNodeIndex x P = Nat.ceil (x * ((2 : ℝ) ^ P - 1)) + 1 := by
    rw [rightDyadicNodeIndex_def, ite_eq_left hx_half]
    exact min_eq_left (Nat.add_le_of_le_sub Nat.one_le_two_pow hceil_le)
  rw [horizontalNodeCoord_def, hidx]
  have hcast : ((Nat.ceil (x * ((2 : ℝ) ^ P - 1)) + 1 : ℕ) : ℝ) - 1 =
      (Nat.ceil (x * ((2 : ℝ) ^ P - 1)) : ℝ) := by push_cast; ring
  rw [hcast]
  have hc1 := Nat.le_ceil (x * ((2 : ℝ) ^ P - 1))
  have hc2 := Nat.ceil_lt_add_one (mul_nonneg hx0 hsub_pos.le)
  have hdiv_inv : 1 / ((2 : ℝ) ^ P - 1) * ((2 : ℝ) ^ P - 1) = 1 := one_div_mul_cancel hsub_pos.ne'
  refine ⟨(le_div_iff₀ hsub_pos).mpr hc1, ?_⟩
  rw [div_le_iff₀ hsub_pos, add_mul, hdiv_inv]; linarith

private lemma horizontalNodeCoord_rightDyadic_gt {x : ℝ} (hx_half : 1 / 2 < x) (hx1 : x ≤ 1)
    {P : ℕ} (hP : 1 ≤ P) :
    x - 1 / ((2 : ℝ) ^ P - 1) ≤ horizontalNodeCoord P (rightDyadicNodeIndex x P) ∧
      horizontalNodeCoord P (rightDyadicNodeIndex x P) ≤ x := by
  have hsub_pos : (0 : ℝ) < (2 : ℝ) ^ P - 1 := sub_pos.mpr (one_lt_pow₀ one_lt_two (by omega))
  have hfl_le : Nat.floor (x * ((2 : ℝ) ^ P - 1)) ≤ 2 ^ P - 1 :=
    Nat.floor_le_of_le (mul_two_pow_sub_one_le hx1 P)
  have hidx : rightDyadicNodeIndex x P = Nat.floor (x * ((2 : ℝ) ^ P - 1)) + 1 := by
    rw [rightDyadicNodeIndex_def, ite_eq_right (not_lt.mpr hx_half.le), ite_eq_right hx_half.ne']
    exact min_eq_left (Nat.add_le_of_le_sub Nat.one_le_two_pow hfl_le)
  rw [horizontalNodeCoord_def, hidx]
  have hcast : ((Nat.floor (x * ((2 : ℝ) ^ P - 1)) + 1 : ℕ) : ℝ) - 1 =
      (Nat.floor (x * ((2 : ℝ) ^ P - 1)) : ℝ) := by push_cast; ring
  rw [hcast]
  have hf1 := Nat.floor_le (mul_nonneg (by linarith : 0 ≤ x) hsub_pos.le)
  have hf2 := Nat.lt_floor_add_one (x * ((2 : ℝ) ^ P - 1))
  have hdiv_inv : 1 / ((2 : ℝ) ^ P - 1) * ((2 : ℝ) ^ P - 1) = 1 := one_div_mul_cancel hsub_pos.ne'
  refine ⟨?_, (div_le_iff₀ hsub_pos).mpr hf1⟩
  rw [le_div_iff₀ hsub_pos, sub_mul, hdiv_inv]; linarith

private lemma horizontalNodeCoord_rightDyadic_half {P : ℕ} (hP : 1 ≤ P) :
    horizontalNodeCoord P (rightDyadicNodeIndex (1 / 2) P) =
      1 / 2 - 1 / (2 * ((2 : ℝ) ^ P - 1)) := by
  have hidx : rightDyadicNodeIndex (1 / 2) P = 2 ^ (P - 1) := by
    rw [rightDyadicNodeIndex_def, ite_eq_right (by norm_num : ¬ (1 / 2 : ℝ) < 1 / 2),
      ite_eq_left rfl]
  rw [horizontalNodeCoord_def, hidx]
  have hpow : (2 : ℝ) ^ P = 2 * (2 : ℝ) ^ (P - 1) := by
    have hnat : 2 ^ P = 2 * 2 ^ (P - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hP, pow_succ']
    exact_mod_cast hnat
  have hsub_ne : (2 : ℝ) ^ P - 1 ≠ 0 :=
    sub_ne_zero.mpr (one_lt_pow₀ one_lt_two (by omega)).ne'
  push_cast; field_simp [hsub_ne]; linarith

/-- Convergence of the horizontal-analysis node coordinate
$z_P^*(\mathrm{rightDyadicNodeIndex}\;x\;P)$ to $x$ for every $x \in [0, 1]$. -/
theorem tendsto_horizontalNodeCoord_rightDyadic {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun P : ℕ ↦ horizontalNodeCoord P (rightDyadicNodeIndex x P)) atTop (𝓝 x) := by
  have hbound : ∀ᶠ P : ℕ in atTop,
      ‖horizontalNodeCoord P (rightDyadicNodeIndex x P) - x‖ ≤ 1 / ((2 : ℝ) ^ P - 1) := by
    filter_upwards [eventually_ge_atTop 1] with P hP
    have hsub_pos : (0 : ℝ) < (2 : ℝ) ^ P - 1 := sub_pos.mpr (one_lt_pow₀ one_lt_two (by omega))
    rw [Real.norm_eq_abs]
    rcases lt_trichotomy x (1 / 2) with hx_lt | rfl | hx_gt
    · obtain ⟨h1, h2⟩ := horizontalNodeCoord_rightDyadic_lt hx.1 hx_lt hP
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [horizontalNodeCoord_rightDyadic_half hP]
      have hnonneg : 0 ≤ 1 / (2 * ((2 : ℝ) ^ P - 1)) := by positivity
      rw [show 1 / 2 - 1 / (2 * ((2 : ℝ) ^ P - 1)) - 1 / 2 =
          -(1 / (2 * ((2 : ℝ) ^ P - 1))) by ring, abs_neg, abs_of_nonneg hnonneg]
      exact div_le_div_of_nonneg_left zero_le_one hsub_pos (by linarith)
    · obtain ⟨h1, h2⟩ := horizontalNodeCoord_rightDyadic_gt hx_gt hx.2 hP
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm' hbound tendsto_inv_two_pow_sub_one)

/-- Diagonal convergence of $C_{P, t}(\sigma(z_P^*(\mathrm{rightDyadicNodeIndex}\;x\;P)))$ to
$C_t(\sigma(x))$ for $|t| < 1$ and every $x \in [0, 1] \setminus \{1 / 2\}$ (including every
dyadic rational other than $1 / 2$). -/
theorem tendsto_dyadicPowerSeriesPartial_sawtooth_rightDyadic {t x : ℝ} (ht : |t| < 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hx_half : x ≠ 1 / 2) :
    Tendsto
      (fun P : ℕ ↦
        Real.dyadicPowerSeriesPartial P t
          (sawtooth (horizontalNodeCoord P (rightDyadicNodeIndex x P))))
      atTop (𝓝 (Real.dyadicPowerSeries t (sawtooth x))) := by
  have hsaw_tend :
      Tendsto (fun P : ℕ ↦ sawtooth (horizontalNodeCoord P (rightDyadicNodeIndex x P)))
        atTop (𝓝 (sawtooth x)) :=
    Real.continuous_distToNat.continuousAt.tendsto.comp
      (tendsto_horizontalNodeCoord_rightDyadic hx)
  rcases lt_or_gt_of_ne hx_half with hx_lt | hx_gt
  · have hsaw_x : sawtooth x = x :=
      Real.distToNat_eq_of_mem_Icc_zero_half ⟨hx.1, hx_lt.le⟩
    have hsaw_x_ico : sawtooth x ∈ Set.Ico (0 : ℝ) 1 := by
      rw [hsaw_x]; exact ⟨hx.1, by linarith⟩
    have hge : ∀ᶠ P : ℕ in atTop,
        sawtooth x ≤ sawtooth (horizontalNodeCoord P (rightDyadicNodeIndex x P)) := by
      filter_upwards [eventually_ge_atTop 1,
        (tendsto_horizontalNodeCoord_rightDyadic hx) (Iio_mem_nhds hx_lt)] with P hP hlt
      obtain ⟨h1, _⟩ := horizontalNodeCoord_rightDyadic_lt hx.1 hx_lt hP
      have hmem := rightDyadicNodeIndex_mem_Icc x P
      have hcc := horizontalNodeCoord_mem_Icc hP hmem.1 hmem.2
      rw [hsaw_x, sawtooth_def, Real.distToNat_eq_of_mem_Icc_zero_half ⟨hcc.1, hlt.le⟩]
      exact h1
    exact tendsto_dyadicPowerSeriesPartial_of_tendsto_right ht hsaw_x_ico hsaw_tend hge tendsto_id
  · have hsaw_x : sawtooth x = 1 - x :=
      Real.distToNat_eq_of_mem_Icc_half_one ⟨hx_gt.le, hx.2⟩
    have hsaw_x_ico : sawtooth x ∈ Set.Ico (0 : ℝ) 1 := by
      rw [hsaw_x]; exact ⟨by linarith [hx.2], by linarith⟩
    have hge : ∀ᶠ P : ℕ in atTop,
        sawtooth x ≤ sawtooth (horizontalNodeCoord P (rightDyadicNodeIndex x P)) := by
      filter_upwards [eventually_ge_atTop 1,
        (tendsto_horizontalNodeCoord_rightDyadic hx) (Ioi_mem_nhds hx_gt)] with P hP hgt
      obtain ⟨_, h2⟩ := horizontalNodeCoord_rightDyadic_gt hx_gt hx.2 hP
      have hmem := rightDyadicNodeIndex_mem_Icc x P
      have hcc := horizontalNodeCoord_mem_Icc hP hmem.1 hmem.2
      rw [hsaw_x, sawtooth_def, Real.distToNat_eq_of_mem_Icc_half_one ⟨hgt.le, hcc.2⟩]
      linarith
    exact tendsto_dyadicPowerSeriesPartial_of_tendsto_right ht hsaw_x_ico hsaw_tend hge tendsto_id

/-- At $t = 1 / 2$, $C_{P, 1/2}(\sigma(z_P^*(\mathrm{rightDyadicNodeIndex}\;x\;P)))$ converges
to $C_{1/2}(\sigma(x)) = \sigma(x)$ for every $x \in [0, 1]$ without exception. -/
theorem tendsto_dyadicPowerSeriesPartial_sawtooth_rightDyadic_half {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto
      (fun P : ℕ ↦
        Real.dyadicPowerSeriesPartial P (1 / 2)
          (sawtooth (horizontalNodeCoord P (rightDyadicNodeIndex x P))))
      atTop (𝓝 (Real.dyadicPowerSeries (1 / 2) (sawtooth x))) := by
  have hsaw_x_mem : sawtooth x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Real.distToNat_nonneg x, (Real.distToNat_le_half_of_nonneg hx.1).trans (by norm_num)⟩
  rw [Real.dyadicPowerSeries_half hsaw_x_mem]
  have hsaw_tend :
      Tendsto (fun P : ℕ ↦ sawtooth (horizontalNodeCoord P (rightDyadicNodeIndex x P)))
        atTop (𝓝 (sawtooth x)) :=
    Real.continuous_distToNat.continuousAt.tendsto.comp (tendsto_horizontalNodeCoord_rightDyadic hx)
  have hbound : ∀ᶠ P : ℕ in atTop,
      ‖Real.dyadicPowerSeriesPartial P (1 / 2)
        (sawtooth (horizontalNodeCoord P (rightDyadicNodeIndex x P))) -
        sawtooth (horizontalNodeCoord P (rightDyadicNodeIndex x P))‖ ≤
      (1 / 2 : ℝ) ^ (P + 1) / (1 - (1 / 2 : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with P hP
    have hmem := rightDyadicNodeIndex_mem_Icc x P
    have hcc := horizontalNodeCoord_mem_Icc hP hmem.1 hmem.2
    have hsaw_mem :
        sawtooth (horizontalNodeCoord P (rightDyadicNodeIndex x P)) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨Real.distToNat_nonneg _, (Real.distToNat_le_half_of_nonneg hcc.1).trans (by norm_num)⟩
    have habs := Real.abs_dyadicPowerSeries_sub_partial_le (by norm_num : |(1 / 2 : ℝ)| < 1) P
      (sawtooth (horizontalNodeCoord P (rightDyadicNodeIndex x P)))
    rw [Real.dyadicPowerSeries_half hsaw_mem, abs_sub_comm] at habs
    simpa [Real.norm_eq_abs] using habs
  have hlim : Tendsto (fun P : ℕ ↦ (1 / 2 : ℝ) ^ (P + 1) / (1 - (1 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).comp (tendsto_add_atTop_nat 1)).div_const (1 - (1 / 2 : ℝ))
  simpa using (squeeze_zero_norm' hbound hlim).add hsaw_tend

private lemma half_dyadic_approx (K : ℕ) (hK : 1 ≤ K) :
    ∃ d : ℕ → Fin 2, Real.IsProperDigits d ∧ Real.ofDigits d = 1 / 2 - (1 / 2 : ℝ) ^ K ∧
      (∀ n < K, (d n : ℝ) = if n = 0 then 0 else 1) ∧ (∀ i, d (i + K) = 0) := by
  let d : ℕ → Fin 2 := fun m ↦ if m < K then (if m = 0 then 0 else 1) else 0
  refine ⟨d, fun M ↦ ⟨max M K, le_max_left M K, by simp [d, not_lt.mpr (le_max_right M K)]⟩,
    ?_, fun n hnK ↦ by simp only [d, hnK, ↓reduceIte]; split_ifs <;> simp,
    fun i ↦ by simp [d]⟩
  have hsum : ∀ M ≥ 1,
      (∑ m ∈ Finset.range M, (if m = 0 then (0 : ℝ) else (1 / 2 : ℝ) ^ (m + 1))) =
        1 / 2 - (1 / 2 : ℝ) ^ M := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => simp
    | succ M hM ih =>
      rw [Finset.sum_range_succ _ M, ih]
      split_ifs with h0 <;> [omega; ring]
  rw [Real.ofDigits_eq_sum_add_ofDigits d K]
  have htail0 : Real.ofDigits (fun i ↦ d (i + K)) = 0 :=
    Real.ofDigits_eq_zero_iff.mpr fun i ↦ by simp [d]
  rw [htail0, mul_zero, add_zero, ← hsum K hK]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  simp only [Real.ofDigitsTerm, d, Finset.mem_range.mp hm, ↓reduceIte]
  split_ifs <;> simp

/-- At $x = 1 / 2$, $C_{P, t}(\sigma(z_P^*(\mathrm{rightDyadicNodeIndex}\;(1/2)\;P)))$
converges to the left-hand limit $\frac{t^2}{1 - t}$ for every $|t| < 1$. -/
theorem tendsto_dyadicPowerSeriesPartial_sawtooth_rightDyadic_at_half {t : ℝ} (ht : |t| < 1) :
    Tendsto
      (fun P : ℕ ↦
        Real.dyadicPowerSeriesPartial P t
          (sawtooth (horizontalNodeCoord P (rightDyadicNodeIndex (1 / 2) P))))
      atTop (𝓝 (t ^ 2 / (1 - t))) := by
  let u : ℕ → ℝ := fun P ↦ sawtooth (horizontalNodeCoord P (rightDyadicNodeIndex (1 / 2) P))
  change Tendsto (fun P : ℕ ↦ Real.dyadicPowerSeriesPartial P t (u P)) atTop (𝓝 (t ^ 2 / (1 - t)))
  have hu_eq : ∀ P ≥ 1, u P = 1 / 2 - 1 / (2 * ((2 : ℝ) ^ P - 1)) := fun P hP ↦ by
    dsimp [u]; rw [horizontalNodeCoord_rightDyadic_half hP]
    have hpow_ge : (2 : ℝ) ≤ (2 : ℝ) ^ P := by
      exact_mod_cast (Nat.le_self_pow (by omega : P ≠ 0) 2)
    have hsub_pos : 0 < 2 * ((2 : ℝ) ^ P - 1) := by linarith
    exact Real.distToNat_eq_of_mem_Icc_zero_half
      ⟨by have : 1 / (2 * ((2 : ℝ) ^ P - 1)) ≤ 1 / 2 :=
            div_le_div_of_nonneg_left zero_le_one zero_lt_two (by linarith)
          linarith, sub_le_self _ (div_nonneg zero_le_one hsub_pos.le)⟩
  have hmatch : ∀ K ≥ 1, ∀ P ≥ K + 2,
      Real.dyadicPowerSeriesPartial K t (u P) =
        ∑ n ∈ Finset.range K, (if n = 0 then (0 : ℝ) else t ^ (n + 1)) := by
    intro K hK P hP
    obtain ⟨d, hd_prop, hd_of, hd_pre, hd_suf⟩ := half_dyadic_approx K hK
    set s : ℝ := 1 / 2 - (1 / 2 : ℝ) ^ K
    have hs_ico : s ∈ Set.Ico (0 : ℝ) 1 := by
      have : (0 : ℝ) < (1 / 2 : ℝ) ^ K := by positivity
      have : (1 / 2 : ℝ) ^ K ≤ 1 / 2 := pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
      exact ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩
    have hdig : Real.digits s 2 = d :=
      hd_of ▸ Real.digits_ofDigits_of_isProperDigits one_lt_two hd_prop
    have htail_zero : Real.ofDigits (fun i ↦ Real.digits s 2 (i + K)) = 0 :=
      Real.ofDigits_eq_zero_iff.mpr fun i ↦ by rw [hdig, hd_suf i]; rfl
    have hlo : s - ((2 : ℝ) ^ K)⁻¹ * Real.ofDigits (fun i ↦ Real.digits s 2 (i + K)) ≤ u P := by
      rw [htail_zero, mul_zero, sub_zero, hu_eq P (by omega)]
      have h2K_le : (2 : ℝ) ^ K ≤ 2 * ((2 : ℝ) ^ P - 1) := by
        have h1le : 1 ≤ 2 ^ P := Nat.one_le_two_pow
        have hnat : 2 ^ K ≤ 2 * (2 ^ P - 1) := by
          have : 2 ^ (K + 2) ≤ 2 ^ P := Nat.pow_le_pow_right (by decide) hP
          rw [pow_add] at this; omega
        simpa [Nat.cast_sub h1le] using
          (Nat.cast_le.mpr hnat : ((2 ^ K : ℕ) : ℝ) ≤ ((2 * (2 ^ P - 1) : ℕ) : ℝ))
      have hdiv : 1 / (2 * ((2 : ℝ) ^ P - 1)) ≤ (1 / 2 : ℝ) ^ K :=
        (one_div_pow (2 : ℝ) K).symm ▸ one_div_le_one_div_of_le (by positivity) h2K_le
      dsimp [s]; linarith
    have hhi :
        u P < s + ((2 : ℝ) ^ K)⁻¹ * (1 - Real.ofDigits (fun i ↦ Real.digits s 2 (i + K))) := by
      rw [htail_zero, sub_zero, mul_one, hu_eq P (by omega), ← one_div, ← one_div_pow]
      have : (1 : ℝ) < (2 : ℝ) ^ P := one_lt_pow₀ one_lt_two (by omega)
      have : 0 < 1 / (2 * ((2 : ℝ) ^ P - 1)) := by positivity
      dsimp [s]; linarith
    rw [dyadicPowerSeriesPartial_eq_of_mem_Ico hs_ico K t (u P) hlo hhi,
      Real.dyadicPowerSeriesPartial_def]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Real.dyadicDigit_of_mem_Ico hs_ico n, hdig, hd_pre n (Finset.mem_range.mp hn)]
    split_ifs <;> simp
  have hsum_lim :
      Tendsto (fun K : ℕ ↦ ∑ n ∈ Finset.range K, (if n = 0 then (0 : ℝ) else t ^ (n + 1)))
        atTop (𝓝 (t ^ 2 / (1 - t))) := by
    have hhas : HasSum (fun m : ℕ ↦ t ^ 2 * t ^ m) (t ^ 2 / (1 - t)) := by
      simpa [div_eq_mul_inv] using (hasSum_geometric_of_abs_lt_one ht).mul_left (t ^ 2)
    have hshift :
        (fun K : ℕ ↦ ∑ n ∈ Finset.range (K + 1), (if n = 0 then (0 : ℝ) else t ^ (n + 1))) =
        fun K : ℕ ↦ ∑ m ∈ Finset.range K, t ^ 2 * t ^ m := by
      ext K; rw [Finset.sum_range_succ']
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, add_zero]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [pow_add]; ring
    rw [← tendsto_add_atTop_iff_nat 1, hshift]; exact hhas.tendsto_sum_nat
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htail_lim : Tendsto (fun K : ℕ ↦ 2 * (|t| ^ (K + 1) / (1 - |t|))) atTop (𝓝 0) := by
    simpa using ((((tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg t) ht).comp
      (tendsto_add_atTop_nat 1)).div_const (1 - |t|)).const_mul 2)
  obtain ⟨K₁, hK₁⟩ := (Metric.tendsto_atTop.mp htail_lim) (ε / 2) (half_pos hε)
  obtain ⟨K₂, hK₂⟩ := (Metric.tendsto_atTop.mp hsum_lim) (ε / 2) (half_pos hε)
  let K := max (max K₁ K₂) 1
  have h0 : 0 ≤ 2 * (|t| ^ (K + 1) / (1 - |t|)) :=
    mul_nonneg zero_le_two (div_nonneg (by positivity) (sub_pos.mpr ht).le)
  have hK_tail : 2 * (|t| ^ (K + 1) / (1 - |t|)) < ε / 2 := by
    have hdist := hK₁ K (le_trans (le_max_left _ _) (le_max_left _ _))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h0] at hdist; exact hdist
  have hK_sum :
      |(∑ n ∈ Finset.range K, (if n = 0 then (0 : ℝ) else t ^ (n + 1))) - t ^ 2 / (1 - t)| <
        ε / 2 := by
    simpa [Real.dist_eq] using hK₂ K (le_trans (le_max_right _ _) (le_max_left _ _))
  refine ⟨K + 2, fun P hP ↦ ?_⟩
  have hmid := abs_dyadicPowerSeriesPartial_sub_le ht (by omega : K ≤ P) (u P) (t ^ 2 / (1 - t))
  rw [hmatch K (le_max_right _ _) P hP] at hmid
  rw [Real.dist_eq]; linarith

/-- When composed with the $\beta$-Cantor staircase $f_\beta$ ($t = (1 - \beta) / 2$), the
diagonal approximants converge to $\sigma(x)$ for **every** $x \in [0, 1]$, including $x = 1/2$
(where the jump $[t, 1 - t]$ of $\frac{1-t}{t} C_t$ lies inside the central plateau gap of
$f_\beta$). -/
theorem tendsto_betaCantorFn_dyadicPowerSeriesPartial_sawtooth_rightDyadic
    {β x : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    let t := (1 - β) / 2
    Tendsto
      (fun P : ℕ ↦
        Real.betaCantorFn β ((1 - t) / t *
          Real.dyadicPowerSeriesPartial P t
            (sawtooth (horizontalNodeCoord P (rightDyadicNodeIndex x P)))))
      atTop (𝓝 (sawtooth x)) := by
  intro t
  have ht_pos : 0 < t := by dsimp [t]; linarith [hβ.2]
  have ht_lt : t < 1 := by dsimp [t]; linarith [hβ.1]
  have ht_abs : |t| < 1 := abs_lt.mpr ⟨by linarith, ht_lt⟩
  have hcont : Continuous (fun y : ℝ ↦ Real.betaCantorFn β ((1 - t) / t * y)) :=
    (Real.continuous_betaCantorFn hβ).comp (continuous_const.mul continuous_id)
  by_cases hx_half : x = 1 / 2
  · subst hx_half
    have hcomp := hcont.continuousAt.tendsto.comp
      (tendsto_dyadicPowerSeriesPartial_sawtooth_rightDyadic_at_half ht_abs)
    have hval : Real.betaCantorFn β ((1 - t) / t * (t ^ 2 / (1 - t))) = sawtooth (1 / 2) := by
      have harg : (1 - t) / t * (t ^ 2 / (1 - t)) = t := by
        field_simp [ht_pos.ne', (sub_ne_zero.mpr ht_lt.ne')]
      have hmem : t ∈ Set.Icc ((1 - β) / 2) ((1 + β) / 2) :=
        ⟨le_rfl, by dsimp [t]; linarith [hβ.1]⟩
      rw [harg, Real.betaCantorFn_middle_gap hβ hmem, sawtooth_def, Real.distToNat_half]
    rwa [hval] at hcomp
  · have hcomp := hcont.continuousAt.tendsto.comp
      (tendsto_dyadicPowerSeriesPartial_sawtooth_rightDyadic ht_abs hx hx_half)
    have hsaw_mem : sawtooth x ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨Real.distToNat_nonneg x, (Real.distToNat_le_half_of_nonneg hx.1).trans (by norm_num)⟩
    have hval : Real.betaCantorFn β ((1 - t) / t * Real.dyadicPowerSeries t (sawtooth x)) =
        sawtooth x :=
      Real.betaCantorFn_inv_dyadicPowerSeries hβ hsaw_mem
    rwa [hval] at hcomp

/-- Sharpness witness at $x = 1/2$: for $t = 1/4$ and **any** choice of node indices
$w_P \in \{1, \dots, 2^P\}$, $C_{P, 1/4}(\sigma(z_P^*(w_P)))$ cannot converge to
$C_{1/4}(\sigma(1/2)) = 1/4$ (its limit is instead $1/12$). -/
theorem not_tendsto_dyadicPowerSeriesPartial_sawtooth_at_half (w : ℕ → ℕ)
    (hw : ∀ P ≥ 1, 1 ≤ w P ∧ w P ≤ 2 ^ P) :
    ¬ Tendsto
      (fun P : ℕ ↦
        Real.dyadicPowerSeriesPartial P (1 / 4) (sawtooth (horizontalNodeCoord P (w P))))
      atTop (𝓝 (Real.dyadicPowerSeries (1 / 4) (sawtooth (1 / 2)))) := by
  intro htend
  rw [sawtooth_def, Real.distToNat_half, Real.dyadicPowerSeries_half_arg] at htend
  have hle : ∀ P ≥ 1,
      Real.dyadicPowerSeriesPartial P (1 / 4) (sawtooth (horizontalNodeCoord P (w P))) ≤
        1 / 12 := by
    intro P hP
    obtain ⟨hw1, hwP⟩ := hw P hP
    have hcc := horizontalNodeCoord_mem_Icc hP hw1 hwP
    have hne_half : horizontalNodeCoord P (w P) ≠ 1 / 2 := by
      rw [horizontalNodeCoord_def]
      intro heq
      have hsub_ne : (2 : ℝ) ^ P - 1 ≠ 0 :=
        sub_ne_zero.mpr (one_lt_pow₀ one_lt_two (by omega)).ne'
      have hmul : 2 * ((w P : ℝ) - 1) = (2 : ℝ) ^ P - 1 := by
        field_simp [hsub_ne] at heq; linarith
      have hnat : 2 * (w P - 1) = 2 ^ P - 1 := by
        have h1le : 1 ≤ 2 ^ P := Nat.one_le_two_pow
        have hcast : ((2 * (w P - 1) : ℕ) : ℝ) = ((2 ^ P - 1 : ℕ) : ℝ) := by
          push_cast [Nat.cast_sub hw1, Nat.cast_sub h1le]; exact hmul
        exact Nat.cast_injective hcast
      have heven : 2 ∣ 2 ^ P := dvd_pow_self 2 (by omega)
      omega
    have hsaw_lt : sawtooth (horizontalNodeCoord P (w P)) < 1 / 2 := by
      rcases lt_or_gt_of_ne hne_half with hlt | hgt
      · rw [sawtooth_def, Real.distToNat_eq_of_mem_Icc_zero_half ⟨hcc.1, hlt.le⟩]; exact hlt
      · rw [sawtooth_def, Real.distToNat_eq_of_mem_Icc_half_one ⟨hgt.le, hcc.2⟩]; linarith
    have hsaw_ico : sawtooth (horizontalNodeCoord P (w P)) ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨Real.distToNat_nonneg _, by linarith⟩
    have hdig1 : Real.dyadicDigit (sawtooth (horizontalNodeCoord P (w P))) 1 = 0 := by
      rw [Real.dyadicDigit_of_mem_Ico hsaw_ico 0]
      have hmul := Real.mul_ofDigits_eq_add_ofDigits_shift
        (Real.digits (sawtooth (horizontalNodeCoord P (w P))) 2)
      rw [Real.ofDigits_digits one_lt_two hsaw_ico,
        show ((2 : ℕ) : ℝ) = 2 from Nat.cast_ofNat] at hmul
      have htail_nn : 0 ≤ Real.ofDigits
          (fun i ↦ Real.digits (sawtooth (horizontalNodeCoord P (w P))) 2 (i + 1)) :=
        Real.ofDigits_nonneg _
      have hd0_zero : (Real.digits (sawtooth (horizontalNodeCoord P (w P))) 2 0 : ℕ) = 0 := by
        by_contra hne0
        have hd0_ge1 : (1 : ℝ) ≤
            ((Real.digits (sawtooth (horizontalNodeCoord P (w P))) 2 0 : ℕ) : ℝ) :=
          by exact_mod_cast (Nat.pos_of_ne_zero hne0)
        linarith
      exact_mod_cast hd0_zero
    rw [Real.dyadicPowerSeriesPartial_def]; obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hP
    rw [Finset.sum_range_succ', hdig1, zero_mul, add_zero]
    have hsum_le : ∑ n ∈ Finset.range M,
          Real.dyadicDigit (sawtooth (horizontalNodeCoord (M + 1) (w (M + 1)))) (n + 2) *
            (1 / 4 : ℝ) ^ (n + 2) ≤
        ∑ n ∈ Finset.range M, (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ n := by
      refine Finset.sum_le_sum fun n _ ↦ ?_
      have hd_le := Real.dyadicDigit_le_one
        (sawtooth (horizontalNodeCoord (M + 1) (w (M + 1)))) (n + 2)
      rw [show (1 / 4 : ℝ) ^ (n + 2) = (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ n by rw [pow_add]; ring]
      exact (mul_le_mul_of_nonneg_right hd_le (by positivity)).trans_eq (one_mul _)
    have hgeom_le : ∑ n ∈ Finset.range M, (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ n ≤ 1 / 12 := by
      have hhas : HasSum (fun n : ℕ ↦ (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ n) (1 / 12) := by
        convert (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
          (by norm_num : (1 / 4 : ℝ) < 1)).mul_left (1 / 16 : ℝ) using 1; norm_num
      exact hhas.summable.sum_le_tsum (Finset.range M) (fun _ _ ↦ by positivity) |>.trans_eq
        hhas.tsum_eq
    exact hsum_le.trans hgeom_le
  have hlim_le : (1 / 4 : ℝ) ≤ 1 / 12 := le_of_tendsto htend (eventually_atTop.mpr ⟨1, hle⟩)
  norm_num at hlim_le

end ConvergenceHelpers

end Papers.arxiv_2012_01005
