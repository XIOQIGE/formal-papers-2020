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

public import Papers.arxiv_2012_01005.Model

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic


/-!
# Vertical Displacements and the Exponential Takagi Curve

This module formalizes the vertical displacement analysis (`arXiv:2012.01005v1`) of a symmetric
$P$-level binary tree truss under a unit vertical end-node load, both in the finite $P$-level
structure and in the infinite-level limit $P \to \infty$:

- **Virtual load system for vertical displacement**: `verticalVirtualMomentBase`,
  `verticalVirtualMomentBase_eq`, `verticalVirtualBendingMoment`, `verticalVirtualAxialStress`,
  `verticalVirtualShearStress`, `verticalDisplacement`, `verticalBendingTerm`,
  `verticalAxialTerm`, `verticalShearTerm`, and `verticalDisplacement_eq_sum_loadedBar`.
- **Closed-form finite-structure formulas**: `takagiPartialAt`,
  `verticalBarBendingIntegral_eq`, `verticalBendingTerm_eq_sum`,
  `verticalBendingTerm_eq_of_ne`, `verticalBendingTerm_eq_of_eq`, `verticalAxialTerm_eq_sum`,
  `verticalAxialTerm_eq_of_ne`, `verticalAxialTerm_eq_of_eq`, `verticalShearTerm_eq_sum`,
  `verticalShearTerm_eq_of_ne`, `verticalShearTerm_eq_of_eq`, and the eight parameter-regime
  total displacement formulas (`verticalDisplacement_eq_of_ne_ne_ne` through
  `verticalDisplacement_eq_of_eq_eq_eq`) together with the unified sum formula
  `verticalDisplacement_eq_sum`.
- **Infinite-level limit and collapse regimes**: `verticalDisplacementInf`,
  `tendsto_takagiPartial_verticalNodeCoord`, `tendsto_verticalDisplacement_of_tendsto`,
  `tendsto_verticalDisplacement_approxNodeIndex`, and
  `tendsto_verticalDisplacement_atTop_of_ge_four`.

## Main declarations

- `verticalVirtualMomentBase`, `verticalVirtualMomentBase_eq`,
  `verticalVirtualBendingMoment`, `verticalVirtualAxialStress`, `verticalVirtualShearStress`
- `verticalDisplacement`, `verticalBendingTerm`, `verticalAxialTerm`, `verticalShearTerm`,
  `verticalDisplacement_eq_sum_loadedBar`
- `takagiPartialAt`, `verticalBarBendingIntegral_eq`
- `verticalBendingTerm_eq_sum`, `verticalBendingTerm_eq_of_ne`, `verticalBendingTerm_eq_of_eq`
- `verticalAxialTerm_eq_sum`, `verticalAxialTerm_eq_of_ne`, `verticalAxialTerm_eq_of_eq`
- `verticalShearTerm_eq_sum`, `verticalShearTerm_eq_of_ne`, `verticalShearTerm_eq_of_eq`
- `verticalDisplacement_eq_of_ne_ne_ne`, `verticalDisplacement_eq_of_ne_ne_eq`,
  `verticalDisplacement_eq_of_ne_eq_ne`, `verticalDisplacement_eq_of_ne_eq_eq`,
  `verticalDisplacement_eq_of_eq_ne_ne`, `verticalDisplacement_eq_of_eq_ne_eq`,
  `verticalDisplacement_eq_of_eq_eq_ne`, `verticalDisplacement_eq_of_eq_eq_eq`,
  `verticalDisplacement_eq_sum`
- `verticalDisplacementInf`, `tendsto_takagiPartial_verticalNodeCoord`,
  `tendsto_verticalDisplacement_of_tendsto`, `tendsto_verticalDisplacement_approxNodeIndex`,
  `tendsto_verticalDisplacement_atTop_of_ge_four`

## Source correspondence

- `vertical.tex` (Section 3, Eqs. (9)–(29)
  [TeX `\label{eq:9}`–`\label{eq:33}`], Figs. 4–5 [TeX `\label{fig:vvirtual}`,
  `\label{fig:vdesp}`]): vertical virtual load system, finite-level bending/axial/shear
  displacement terms, total vertical displacements, infinite-level convergence to the exponential
  Takagi curve $\Psi_{a/16}$, and structural collapse for $u \ge 4$ or $v \ge 4$.

## Formalization Notes

In `vertical.tex` (`arXiv:2012.01005v1`), Eqs. (24)–(27)
[TeX `\label{eq:28}`–`\label{eq:31}`] for the critical inertia ratio $a = 16$ retain an extraneous
factor of $a$ in the denominator of the first term, printing $\frac{5 c^2 L^3 P}{12 E I a}$
instead of $\frac{5 c^2 L^3 P}{12 E I}$ (already obtained in Eq. (16b) [TeX `\label{eq:18b}`]
via $\frac{20}{3 a} = \frac{5}{12}$ at $a = 16$). The theorems
`verticalDisplacement_eq_of_eq_ne_ne` through `verticalDisplacement_eq_of_eq_eq_eq` formalize the
repaired identity with $\frac{5 c^2 L^3 P}{12 E I}$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2012_01005

/-! ### Virtual Load System for Vertical Displacement -/

section VirtualLoadSystem

/-- Virtual bending moment $Q_{i, j_i^*} = DH_{i, j_i^*}(w)$ at the bottom end of the level-$i$
loaded bar under a unit downward vertical load at end node $w$. -/
noncomputable def verticalVirtualMomentBase (T : BinaryTreeTruss) (i w : ℕ) : ℝ :=
  T.horizontalLeverArm i w

/-- Definitional unfolding of `verticalVirtualMomentBase`. -/
@[simp, grind =]
theorem verticalVirtualMomentBase_def (T : BinaryTreeTruss) (i w : ℕ) :
    verticalVirtualMomentBase T i w = T.horizontalLeverArm i w := rfl

/-- Expanded lever-arm form of the virtual base bending moment for $i \ge 1$:
$Q_{i, j_i^*} = \frac{c L}{2^{i-2}} - \frac{c L \sigma(2^{i-1} z(w))}{2^{i-3}}$. -/
theorem verticalVirtualMomentBase_eq (T : BinaryTreeTruss) {i : ℕ} (hi : 1 ≤ i) (w : ℕ) :
    verticalVirtualMomentBase T i w =
      T.cosAngle * T.barLength / (2 : ℝ) ^ ((i : ℤ) - 2) -
        T.cosAngle * T.barLength *
          sawtooth ((2 : ℝ) ^ (i - 1) * verticalNodeCoord T.levels w) /
          (2 : ℝ) ^ ((i : ℤ) - 3) := by
  rw [verticalVirtualMomentBase_def, BinaryTreeTruss.horizontalLeverArm_def]
  have hi_sub : ((i - 1 : ℕ) : ℤ) = (i : ℤ) - 1 := by omega
  have h1 : 4 / (2 : ℝ) ^ i = 1 / (2 : ℝ) ^ ((i : ℤ) - 2) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, ← zpow_natCast (2 : ℝ) i,
      ← zpow_sub₀ two_ne_zero, one_div, ← zpow_neg, neg_sub]
  have h2 : 4 / (2 : ℝ) ^ (i - 1) = 1 / (2 : ℝ) ^ ((i : ℤ) - 3) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, ← zpow_natCast (2 : ℝ) (i - 1), hi_sub,
      ← zpow_sub₀ two_ne_zero, one_div, ← zpow_neg]
    ring_nf
  calc 4 * T.cosAngle * T.barLength *
        (1 / (2 : ℝ) ^ i -
          sawtooth ((2 : ℝ) ^ (i - 1) * verticalNodeCoord T.levels w) / (2 : ℝ) ^ (i - 1))
      = T.cosAngle * T.barLength * (4 / (2 : ℝ) ^ i) -
          T.cosAngle * T.barLength *
            sawtooth ((2 : ℝ) ^ (i - 1) * verticalNodeCoord T.levels w) *
            (4 / (2 : ℝ) ^ (i - 1)) := by ring
    _ = T.cosAngle * T.barLength / (2 : ℝ) ^ ((i : ℤ) - 2) -
          T.cosAngle * T.barLength *
            sawtooth ((2 : ℝ) ^ (i - 1) * verticalNodeCoord T.levels w) /
            (2 : ℝ) ^ ((i : ℤ) - 3) := by
        rw [h1, h2]; ring

/-- Virtual bending moment $M_{i, j}^V(x)$ along bar $j$ at level $i$ for vertical displacement
of end node $w$. -/
noncomputable def verticalVirtualBendingMoment (T : BinaryTreeTruss) (w i j : ℕ) (x : ℝ) : ℝ :=
  if j = loadedBarIndex T.levels i w then verticalVirtualMomentBase T i w - T.cosAngle * x else 0

/-- Definitional unfolding of `verticalVirtualBendingMoment`. -/
@[simp, grind =]
theorem verticalVirtualBendingMoment_def (T : BinaryTreeTruss) (w i j : ℕ) (x : ℝ) :
    verticalVirtualBendingMoment T w i j x =
      if j = loadedBarIndex T.levels i w then verticalVirtualMomentBase T i w - T.cosAngle * x
      else 0 := rfl

/-- Virtual axial stress $N_{i, j}^V$ along bar $j$ at level $i$ for vertical displacement of end
node $w$. -/
noncomputable def verticalVirtualAxialStress (T : BinaryTreeTruss) (w i j : ℕ) : ℝ :=
  if j = loadedBarIndex T.levels i w then T.sinAngle else 0

/-- Definitional unfolding of `verticalVirtualAxialStress`. -/
@[simp, grind =]
theorem verticalVirtualAxialStress_def (T : BinaryTreeTruss) (w i j : ℕ) :
    verticalVirtualAxialStress T w i j =
      if j = loadedBarIndex T.levels i w then T.sinAngle else 0 := rfl

/-- Virtual shear stress $T_{i, j}^V$ along bar $j$ at level $i$ for vertical displacement of end
node $w$. -/
noncomputable def verticalVirtualShearStress (T : BinaryTreeTruss) (w i j : ℕ) : ℝ :=
  if j = loadedBarIndex T.levels i w then T.cosAngle else 0

/-- Definitional unfolding of `verticalVirtualShearStress`. -/
@[simp, grind =]
theorem verticalVirtualShearStress_def (T : BinaryTreeTruss) (w i j : ℕ) :
    verticalVirtualShearStress T w i j =
      if j = loadedBarIndex T.levels i w then T.cosAngle else 0 := rfl

/-- Total vertical displacement $V\delta_{P, w}^R$ of end node $w$ under the real load system,
computed via the Principle of Virtual Work. -/
noncomputable def verticalDisplacement (T : BinaryTreeTruss) (w : ℕ) : ℝ :=
  T.pvwTotal (verticalVirtualBendingMoment T w) T.realBendingMoment
    (verticalVirtualAxialStress T w) T.realAxialStress
    (verticalVirtualShearStress T w) T.realShearStress

/-- Definitional unfolding of `verticalDisplacement`. -/
@[simp, grind =]
theorem verticalDisplacement_def (T : BinaryTreeTruss) (w : ℕ) :
    verticalDisplacement T w =
      T.pvwTotal (verticalVirtualBendingMoment T w) T.realBendingMoment
        (verticalVirtualAxialStress T w) T.realAxialStress
        (verticalVirtualShearStress T w) T.realShearStress := rfl

/-- Bending-moment virtual work contribution to the vertical displacement of end node $w$. -/
noncomputable def verticalBendingTerm (T : BinaryTreeTruss) (w : ℕ) : ℝ :=
  T.pvwBendingTerm (verticalVirtualBendingMoment T w) T.realBendingMoment

/-- Definitional unfolding of `verticalBendingTerm`. -/
@[simp, grind =]
theorem verticalBendingTerm_def (T : BinaryTreeTruss) (w : ℕ) :
    verticalBendingTerm T w =
      T.pvwBendingTerm (verticalVirtualBendingMoment T w) T.realBendingMoment := rfl

/-- Axial-stress virtual work contribution to the vertical displacement of end node $w$. -/
noncomputable def verticalAxialTerm (T : BinaryTreeTruss) (w : ℕ) : ℝ :=
  T.pvwAxialTerm (verticalVirtualAxialStress T w) T.realAxialStress

/-- Definitional unfolding of `verticalAxialTerm`. -/
@[simp, grind =]
theorem verticalAxialTerm_def (T : BinaryTreeTruss) (w : ℕ) :
    verticalAxialTerm T w =
      T.pvwAxialTerm (verticalVirtualAxialStress T w) T.realAxialStress := rfl

/-- Shear-stress virtual work contribution to the vertical displacement of end node $w$. -/
noncomputable def verticalShearTerm (T : BinaryTreeTruss) (w : ℕ) : ℝ :=
  T.pvwShearTerm (verticalVirtualShearStress T w) T.realShearStress

/-- Definitional unfolding of `verticalShearTerm`. -/
@[simp, grind =]
theorem verticalShearTerm_def (T : BinaryTreeTruss) (w : ℕ) :
    verticalShearTerm T w =
      T.pvwShearTerm (verticalVirtualShearStress T w) T.realShearStress := rfl

/-- Decomposition of total vertical displacement into bending, axial, and shear terms. -/
theorem verticalDisplacement_eq_add (T : BinaryTreeTruss) (w : ℕ) :
    verticalDisplacement T w =
      verticalBendingTerm T w + verticalAxialTerm T w + verticalShearTerm T w := rfl

/-- For $1 \le w \le 2^P$, only the single loaded bar $j_i^*$ contributes to `verticalBendingTerm`
at each level $i \in \{1, \dots, P\}$. -/
theorem verticalBendingTerm_eq_loadedBar (T : BinaryTreeTruss) {w : ℕ}
    (hw1 : 1 ≤ w) (hwP : w ≤ 2 ^ T.levels) :
    verticalBendingTerm T w =
      ∑ i ∈ Finset.Icc 1 T.levels,
        ∫ x in (0 : ℝ)..(T.barLengthAt i),
          (verticalVirtualBendingMoment T w i (loadedBarIndex T.levels i w) x *
            T.realBendingMoment i (loadedBarIndex T.levels i w) x) /
          (T.youngModulus * T.inertiaAt i) := by
  change
    (∑ i ∈ Finset.Icc 1 T.levels, ∑ j ∈ Finset.Icc 1 (2 ^ i),
      ∫ x in (0 : ℝ)..(T.barLengthAt i),
        (verticalVirtualBendingMoment T w i j x * T.realBendingMoment i j x) /
          (T.youngModulus * T.inertiaAt i)) = _
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hiP : i ≤ T.levels := (Finset.mem_Icc.mp hi).2
  refine Finset.sum_eq_single (loadedBarIndex T.levels i w) ?_ ?_
  · intro j _ hj
    simp [verticalVirtualBendingMoment_def, hj]
  · intro hmem
    exact absurd (loadedBarIndex_mem_Icc hiP hw1 hwP) hmem

/-- For $1 \le w \le 2^P$, only the single loaded bar $j_i^*$ contributes to `verticalAxialTerm`
at each level $i \in \{1, \dots, P\}$. -/
theorem verticalAxialTerm_eq_loadedBar (T : BinaryTreeTruss) {w : ℕ}
    (hw1 : 1 ≤ w) (hwP : w ≤ 2 ^ T.levels) :
    verticalAxialTerm T w =
      ∑ i ∈ Finset.Icc 1 T.levels,
        (verticalVirtualAxialStress T w i (loadedBarIndex T.levels i w) *
          T.realAxialStress i (loadedBarIndex T.levels i w) * T.barLengthAt i) /
        (T.youngModulus * T.areaAt i) := by
  change
    (∑ i ∈ Finset.Icc 1 T.levels, ∑ j ∈ Finset.Icc 1 (2 ^ i),
      (verticalVirtualAxialStress T w i j * T.realAxialStress i j * T.barLengthAt i) /
        (T.youngModulus * T.areaAt i)) = _
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hiP : i ≤ T.levels := (Finset.mem_Icc.mp hi).2
  refine Finset.sum_eq_single (loadedBarIndex T.levels i w) ?_ ?_
  · intro j _ hj
    simp [verticalVirtualAxialStress_def, hj]
  · intro hmem
    exact absurd (loadedBarIndex_mem_Icc hiP hw1 hwP) hmem

/-- For $1 \le w \le 2^P$, only the single loaded bar $j_i^*$ contributes to `verticalShearTerm`
at each level $i \in \{1, \dots, P\}$. -/
theorem verticalShearTerm_eq_loadedBar (T : BinaryTreeTruss) {w : ℕ}
    (hw1 : 1 ≤ w) (hwP : w ≤ 2 ^ T.levels) :
    verticalShearTerm T w =
      ∑ i ∈ Finset.Icc 1 T.levels,
        (verticalVirtualShearStress T w i (loadedBarIndex T.levels i w) *
          T.realShearStress i (loadedBarIndex T.levels i w) * T.barLengthAt i) /
        (T.shearModulus * T.shearAreaAt i) := by
  change
    (∑ i ∈ Finset.Icc 1 T.levels, ∑ j ∈ Finset.Icc 1 (2 ^ i),
      (verticalVirtualShearStress T w i j * T.realShearStress i j * T.barLengthAt i) /
        (T.shearModulus * T.shearAreaAt i)) = _
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hiP : i ≤ T.levels := (Finset.mem_Icc.mp hi).2
  refine Finset.sum_eq_single (loadedBarIndex T.levels i w) ?_ ?_
  · intro j _ hj
    simp [verticalVirtualShearStress_def, hj]
  · intro hmem
    exact absurd (loadedBarIndex_mem_Icc hiP hw1 hwP) hmem

/-- Reduction of the total vertical displacement $V\delta_{P, w}^R$ for $1 \le w \le 2^P$ to a
single sum over the loaded bar $j_i^*$ at each level $i \in \{1, \dots, P\}$. -/
theorem verticalDisplacement_eq_sum_loadedBar (T : BinaryTreeTruss) {w : ℕ}
    (hw1 : 1 ≤ w) (hwP : w ≤ 2 ^ T.levels) :
    verticalDisplacement T w =
      (∑ i ∈ Finset.Icc 1 T.levels,
        ∫ x in (0 : ℝ)..(T.barLengthAt i),
          (verticalVirtualBendingMoment T w i (loadedBarIndex T.levels i w) x *
            T.realBendingMoment i (loadedBarIndex T.levels i w) x) /
          (T.youngModulus * T.inertiaAt i)) +
      (∑ i ∈ Finset.Icc 1 T.levels,
        (verticalVirtualAxialStress T w i (loadedBarIndex T.levels i w) *
          T.realAxialStress i (loadedBarIndex T.levels i w) * T.barLengthAt i) /
        (T.youngModulus * T.areaAt i)) +
      (∑ i ∈ Finset.Icc 1 T.levels,
        (verticalVirtualShearStress T w i (loadedBarIndex T.levels i w) *
          T.realShearStress i (loadedBarIndex T.levels i w) * T.barLengthAt i) /
        (T.shearModulus * T.shearAreaAt i)) := by
  rw [verticalDisplacement_eq_add, verticalBendingTerm_eq_loadedBar T hw1 hwP,
    verticalAxialTerm_eq_loadedBar T hw1 hwP, verticalShearTerm_eq_loadedBar T hw1 hwP]

end VirtualLoadSystem

/-! ### Closed-Form Evaluation of Virtual Work Components -/

section ComponentEvaluation

/-- Finite exponential Takagi partial sum $\phi(x; r, P - 1) = \sum_{i=1}^P r^{i-1}
\sigma(2^{i-1} x)$ (for $x \ge 0$), defined via `Real.expTakagiPartial r P x`. -/
noncomputable def takagiPartialAt (r : ℝ) (P : ℕ) (x : ℝ) : ℝ :=
  Real.expTakagiPartial r P x

/-- Definitional unfolding of `takagiPartialAt`. -/
@[simp, grind =]
theorem takagiPartialAt_def (r : ℝ) (P : ℕ) (x : ℝ) :
    takagiPartialAt r P x = Real.expTakagiPartial r P x := rfl

/-- For $x \ge 0$, `takagiPartialAt r P x` equals the $1$-indexed sum
$\sum_{i=1}^P r^{i-1} \sigma(2^{i-1} x)$. -/
theorem takagiPartialAt_eq_sum (r : ℝ) (P : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    takagiPartialAt r P x =
      ∑ i ∈ Finset.Icc 1 P, r ^ (i - 1) * sawtooth ((2 : ℝ) ^ (i - 1) * x) := by
  rw [takagiPartialAt_def, Real.expTakagiPartial_eq_sum_distToNat hx]
  refine Finset.sum_nbij' (fun n ↦ n + 1) (fun i ↦ i - 1) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    rw [Finset.mem_range] at hn
    rw [Finset.mem_Icc]; omega
  · intro i hi
    rw [Finset.mem_Icc] at hi
    rw [Finset.mem_range]; omega
  · intro n _; omega
  · intro i hi
    rw [Finset.mem_Icc] at hi; omega
  · intro n _
    rw [Nat.add_sub_cancel, sawtooth_def]

/-- Exact single-bar bending virtual work integral on the level-$i$ loaded bar $j_i^*$ for
$i \ge 1$. -/
theorem verticalBarBendingIntegral_eq (T : BinaryTreeTruss) [hT : IsPhysicalTruss T]
    {i : ℕ} (hi1 : 1 ≤ i) (w : ℕ) :
    (1 / (T.youngModulus * T.inertiaAt i)) *
      ∫ x in (0 : ℝ)..(T.barLengthAt i),
        verticalVirtualBendingMoment T w i (loadedBarIndex T.levels i w) x *
          T.realBendingMoment i (loadedBarIndex T.levels i w) x =
      20 * T.cosAngle ^ 2 * T.barLength ^ 3 /
          (3 * T.youngModulus * T.inertia * T.inertiaRatio) *
          (T.inertiaRatio / 16) ^ i -
        T.cosAngle ^ 2 * T.barLength ^ 3 / (T.youngModulus * T.inertia) *
          (T.inertiaRatio / 16) ^ (i - 1) *
          sawtooth ((2 : ℝ) ^ (i - 1) * verticalNodeCoord T.levels w) := by
  set L_i : ℝ := T.barLengthAt i
  set Q : ℝ := verticalVirtualMomentBase T i w
  set c : ℝ := T.cosAngle
  set q : ℝ := (2 : ℝ) ^ (-(i : ℤ))
  have hpoly :
      (fun x : ℝ ↦
        verticalVirtualBendingMoment T w i (loadedBarIndex T.levels i w) x *
          T.realBendingMoment i (loadedBarIndex T.levels i w) x) =
      fun x : ℝ ↦
        (Q * c * q * L_i - c * q * (Q + c * L_i) * x) + c ^ 2 * q * x ^ 2 := by
    funext x
    simp only [verticalVirtualBendingMoment_def, ↓reduceIte,
      BinaryTreeTruss.realBendingMoment_def]
    change (Q - c * x) * (c * q * (L_i - x)) =
      (Q * c * q * L_i - c * q * (Q + c * L_i) * x) + c ^ 2 * q * x ^ 2
    ring
  have h0_int : IntervalIntegrable (fun _ : ℝ ↦ Q * c * q * L_i) volume 0 L_i :=
    intervalIntegrable_const
  have h1_int : IntervalIntegrable (fun x : ℝ ↦ c * q * (Q + c * L_i) * x) volume 0 L_i :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 L_i
  have h2_int : IntervalIntegrable (fun x : ℝ ↦ c ^ 2 * q * x ^ 2) volume 0 L_i :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 L_i
  have hint :
      (∫ x in (0 : ℝ)..L_i,
        verticalVirtualBendingMoment T w i (loadedBarIndex T.levels i w) x *
          T.realBendingMoment i (loadedBarIndex T.levels i w) x) =
        L_i ^ 2 * c * q * (Q / 2 - c * L_i / 6) := by
    rw [hpoly, intervalIntegral.integral_add (h0_int.sub h1_int) h2_int,
      intervalIntegral.integral_sub h0_int h1_int, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_id, integral_pow 2]
    norm_num
    ring
  dsimp only [Q] at hint
  rw [hint, verticalVirtualMomentBase_eq T hi1 w]
  set σ : ℝ := sawtooth ((2 : ℝ) ^ (i - 1) * verticalNodeCoord T.levels w)
  have hE_ne : T.youngModulus ≠ 0 := hT.youngModulus_pos.ne'
  have hI_ne : T.inertia ≠ 0 := hT.inertia_pos.ne'
  have ha_ne : T.inertiaRatio ≠ 0 := (IsPhysicalTruss.inertiaRatio_pos T).ne'
  have hi_sub : ((i - 1 : ℕ) : ℤ) = (i : ℤ) - 1 := by omega
  have hL_sq : L_i ^ 2 = T.barLength ^ 2 * (2 : ℝ) ^ (2 - 2 * (i : ℤ)) := by
    change (T.barLength * (2 : ℝ) ^ (1 - (i : ℤ))) ^ 2 =
      T.barLength ^ 2 * (2 : ℝ) ^ (2 - 2 * (i : ℤ))
    rw [mul_pow, sq ((2 : ℝ) ^ (1 - (i : ℤ))), ← zpow_add₀ two_ne_zero]
    congr 1; ring_nf
  have hL_eq : L_i = T.barLength * (2 : ℝ) ^ (1 - (i : ℤ)) := rfl
  have hI_inv : (T.inertiaAt i)⁻¹ = T.inertia⁻¹ * T.inertiaRatio ^ ((i : ℤ) - 1) := by
    rw [BinaryTreeTruss.inertiaAt_def, mul_inv, ← zpow_neg, neg_sub]
  have hp1 : (2 : ℝ) ^ (2 - 2 * (i : ℤ)) * q *
      ((2 : ℝ) ^ ((i : ℤ) - 2))⁻¹ = 16 * (16 : ℝ) ^ (-(i : ℤ)) := by
    dsimp [q]
    rw [← zpow_neg, ← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero,
      show (16 : ℝ) = (2 : ℝ) ^ (4 : ℤ) by norm_num, ← zpow_mul,
      show 2 - 2 * (i : ℤ) + -(i : ℤ) + -((i : ℤ) - 2) = 4 + 4 * -(i : ℤ) by ring,
      zpow_add₀ two_ne_zero]
  have hp2 : (2 : ℝ) ^ (2 - 2 * (i : ℤ)) * q *
      (2 : ℝ) ^ (1 - (i : ℤ)) = 8 * (16 : ℝ) ^ (-(i : ℤ)) := by
    dsimp [q]
    rw [← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero,
      show (16 : ℝ) = (2 : ℝ) ^ (4 : ℤ) by norm_num, ← zpow_mul,
      show 2 - 2 * (i : ℤ) + -(i : ℤ) + (1 - (i : ℤ)) = 3 + 4 * -(i : ℤ) by ring,
      zpow_add₀ two_ne_zero]
    norm_num
  have hp3 : (2 : ℝ) ^ (2 - 2 * (i : ℤ)) * q *
      ((2 : ℝ) ^ ((i : ℤ) - 3))⁻¹ = 32 * (16 : ℝ) ^ (-(i : ℤ)) := by
    dsimp [q]
    rw [← zpow_neg, ← zpow_add₀ two_ne_zero, ← zpow_add₀ two_ne_zero,
      show (16 : ℝ) = (2 : ℝ) ^ (4 : ℤ) by norm_num, ← zpow_mul,
      show 2 - 2 * (i : ℤ) + -(i : ℤ) + -((i : ℤ) - 3) = 5 + 4 * -(i : ℤ) by ring,
      zpow_add₀ two_ne_zero]
    norm_num
  have ha_pow : (T.inertiaRatio / 16) ^ i =
      T.inertiaRatio * T.inertiaRatio ^ ((i : ℤ) - 1) * (16 : ℝ) ^ (-(i : ℤ)) := by
    rw [div_pow, div_eq_mul_inv, ← zpow_natCast T.inertiaRatio i, ← zpow_natCast (16 : ℝ) i,
      ← zpow_neg]
    have ha_split : T.inertiaRatio ^ (i : ℤ) = T.inertiaRatio * T.inertiaRatio ^ ((i : ℤ) - 1) := by
      conv_lhs => rw [show (i : ℤ) = 1 + ((i : ℤ) - 1) by omega, zpow_add₀ ha_ne, zpow_one]
    rw [ha_split]
  have ha_pow1 : (T.inertiaRatio / 16) ^ (i - 1) =
      16 * T.inertiaRatio ^ ((i : ℤ) - 1) * (16 : ℝ) ^ (-(i : ℤ)) := by
    rw [div_pow, div_eq_mul_inv, ← zpow_natCast T.inertiaRatio (i - 1),
      ← zpow_natCast (16 : ℝ) (i - 1), hi_sub, ← zpow_neg]
    have hexp : -((i : ℤ) - 1) = 1 + -(i : ℤ) := by omega
    rw [hexp, zpow_add₀ (by norm_num : (16 : ℝ) ≠ 0), zpow_one]
    ring
  calc (1 / (T.youngModulus * T.inertiaAt i)) *
        (L_i ^ 2 * c * q * ((c * T.barLength / (2 : ℝ) ^ ((i : ℤ) - 2) -
          c * T.barLength * σ / (2 : ℝ) ^ ((i : ℤ) - 3)) / 2 - c * L_i / 6))
      = (T.youngModulus⁻¹ * (T.inertiaAt i)⁻¹) *
          (L_i ^ 2 * q * c ^ 2 * T.barLength * ((2 : ℝ) ^ ((i : ℤ) - 2))⁻¹ / 2 -
            L_i ^ 2 * q * c ^ 2 * T.barLength * σ * ((2 : ℝ) ^ ((i : ℤ) - 3))⁻¹ / 2 -
            L_i ^ 2 * q * c ^ 2 * L_i / 6) := by
          rw [one_div, mul_inv]; ring
    _ = (T.youngModulus⁻¹ * (T.inertia⁻¹ * T.inertiaRatio ^ ((i : ℤ) - 1))) *
          (T.barLength ^ 3 * c ^ 2 *
              ((2 : ℝ) ^ (2 - 2 * (i : ℤ)) * q * ((2 : ℝ) ^ ((i : ℤ) - 2))⁻¹) / 2 -
            T.barLength ^ 3 * c ^ 2 * σ *
              ((2 : ℝ) ^ (2 - 2 * (i : ℤ)) * q * ((2 : ℝ) ^ ((i : ℤ) - 3))⁻¹) / 2 -
            T.barLength ^ 3 * c ^ 2 *
              ((2 : ℝ) ^ (2 - 2 * (i : ℤ)) * q * (2 : ℝ) ^ (1 - (i : ℤ))) / 6) := by
          rw [hI_inv, hL_sq]
          conv_lhs =>
            arg 2; arg 2
            rw [hL_eq]
          ring
    _ = (T.youngModulus⁻¹ * (T.inertia⁻¹ * T.inertiaRatio ^ ((i : ℤ) - 1))) *
          (T.barLength ^ 3 * c ^ 2 * (16 * (16 : ℝ) ^ (-(i : ℤ))) / 2 -
            T.barLength ^ 3 * c ^ 2 * σ * (32 * (16 : ℝ) ^ (-(i : ℤ))) / 2 -
            T.barLength ^ 3 * c ^ 2 * (8 * (16 : ℝ) ^ (-(i : ℤ))) / 6) := by
          rw [hp1, hp2, hp3]
    _ = 20 * c ^ 2 * T.barLength ^ 3 / (3 * T.youngModulus * T.inertia * T.inertiaRatio) *
          (T.inertiaRatio * T.inertiaRatio ^ ((i : ℤ) - 1) * (16 : ℝ) ^ (-(i : ℤ))) -
        c ^ 2 * T.barLength ^ 3 / (T.youngModulus * T.inertia) *
          (16 * T.inertiaRatio ^ ((i : ℤ) - 1) * (16 : ℝ) ^ (-(i : ℤ))) * σ := by
          field_simp [hE_ne, hI_ne, ha_ne]; ring
    _ = 20 * c ^ 2 * T.barLength ^ 3 / (3 * T.youngModulus * T.inertia * T.inertiaRatio) *
          (T.inertiaRatio / 16) ^ i -
        c ^ 2 * T.barLength ^ 3 / (T.youngModulus * T.inertia) *
          (T.inertiaRatio / 16) ^ (i - 1) * σ := by
          rw [ha_pow, ha_pow1]

/-- Sum decomposition of `verticalBendingTerm` into the geometric series in $a / 16$ and the
sawtooth series. -/
theorem verticalBendingTerm_eq_sum (T : BinaryTreeTruss) [hT : IsPhysicalTruss T]
    {w : ℕ} (hw1 : 1 ≤ w) (hwP : w ≤ 2 ^ T.levels) :
    verticalBendingTerm T w =
      20 * T.cosAngle ^ 2 * T.barLength ^ 3 /
          (3 * T.youngModulus * T.inertia * T.inertiaRatio) *
          (∑ i ∈ Finset.Icc 1 T.levels, (T.inertiaRatio / 16) ^ i) -
        T.cosAngle ^ 2 * T.barLength ^ 3 / (T.youngModulus * T.inertia) *
          (∑ i ∈ Finset.Icc 1 T.levels,
            (T.inertiaRatio / 16) ^ (i - 1) *
              sawtooth ((2 : ℝ) ^ (i - 1) * verticalNodeCoord T.levels w)) := by
  rw [verticalBendingTerm_eq_loadedBar T hw1 hwP]
  have hterm : ∀ i ∈ Finset.Icc 1 T.levels,
      (∫ x in (0 : ℝ)..(T.barLengthAt i),
        (verticalVirtualBendingMoment T w i (loadedBarIndex T.levels i w) x *
          T.realBendingMoment i (loadedBarIndex T.levels i w) x) /
        (T.youngModulus * T.inertiaAt i)) =
      20 * T.cosAngle ^ 2 * T.barLength ^ 3 /
          (3 * T.youngModulus * T.inertia * T.inertiaRatio) * (T.inertiaRatio / 16) ^ i -
        T.cosAngle ^ 2 * T.barLength ^ 3 / (T.youngModulus * T.inertia) *
          ((T.inertiaRatio / 16) ^ (i - 1) *
            sawtooth ((2 : ℝ) ^ (i - 1) * verticalNodeCoord T.levels w)) := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    rw [intervalIntegral.integral_div, div_eq_mul_inv, mul_comm, ← one_div]
    rw [verticalBarBendingIntegral_eq T hi1 w]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

private lemma sum_Icc_pow_eq_of_ne {r : ℝ} (hr0 : r ≠ 0) (hr1 : r ≠ 1) (P : ℕ) :
    (∑ i ∈ Finset.Icc 1 P, r ^ i) = (1 - r ^ P) / (r⁻¹ - 1) := by
  have hreindex : (∑ i ∈ Finset.Icc 1 P, r ^ i) = r * ∑ n ∈ Finset.range P, r ^ n := by
    rw [Finset.mul_sum]
    refine Finset.sum_nbij' (fun i ↦ i - 1) (fun n ↦ n + 1) ?_ ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
    · intro n hn; rw [Finset.mem_range] at hn; rw [Finset.mem_Icc]; omega
    · intro i hi; rw [Finset.mem_Icc] at hi; omega
    · intro n _; omega
    · intro i hi
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      rw [← pow_succ', Nat.sub_add_cancel hi1]
  have hden : r⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr (inv_ne_one.mpr hr1)
  rw [hreindex, eq_div_iff hden]
  calc (r * ∑ n ∈ Finset.range P, r ^ n) * (r⁻¹ - 1)
      = (r * r⁻¹ - r) * ∑ n ∈ Finset.range P, r ^ n := by ring
    _ = -((r - 1) * ∑ n ∈ Finset.range P, r ^ n) := by rw [mul_inv_cancel₀ hr0]; ring
    _ = -(r ^ P - 1) := by rw [mul_geom_sum]
    _ = 1 - r ^ P := by ring

/-- Closed-form bending virtual work term for $a \ne 16$. -/
theorem verticalBendingTerm_eq_of_ne (T : BinaryTreeTruss) [hT : IsPhysicalTruss T]
    {w : ℕ} (hw1 : 1 ≤ w) (hwP : w ≤ 2 ^ T.levels) (ha : T.inertiaRatio ≠ 16) :
    verticalBendingTerm T w =
      20 * T.cosAngle ^ 2 * T.barLength ^ 3 /
          (3 * T.youngModulus * T.inertia * T.inertiaRatio) *
          ((1 - (T.inertiaRatio / 16) ^ T.levels) / (16 / T.inertiaRatio - 1)) -
        T.cosAngle ^ 2 * T.barLength ^ 3 / (T.youngModulus * T.inertia) *
          takagiPartialAt (T.inertiaRatio / 16) T.levels (verticalNodeCoord T.levels w) := by
  have ha0 : T.inertiaRatio ≠ 0 := (IsPhysicalTruss.inertiaRatio_pos T).ne'
  have hr0 : T.inertiaRatio / 16 ≠ 0 := div_ne_zero ha0 (by norm_num)
  have hr1 : T.inertiaRatio / 16 ≠ 1 := fun h ↦ ha (by linarith)
  have hz_nn : 0 ≤ verticalNodeCoord T.levels w :=
    (verticalNodeCoord_mem_Icc hT.levels_pos hw1 hwP).1
  rw [verticalBendingTerm_eq_sum T hw1 hwP, sum_Icc_pow_eq_of_ne hr0 hr1 T.levels,
    inv_div, takagiPartialAt_eq_sum (T.inertiaRatio / 16) T.levels hz_nn]

/-- Closed-form bending virtual work term at the critical inertia ratio $a = 16$. -/
theorem verticalBendingTerm_eq_of_eq (T : BinaryTreeTruss) [hT : IsPhysicalTruss T]
    {w : ℕ} (hw1 : 1 ≤ w) (hwP : w ≤ 2 ^ T.levels) (ha : T.inertiaRatio = 16) :
    verticalBendingTerm T w =
      5 * T.cosAngle ^ 2 * T.barLength ^ 3 * (T.levels : ℝ) /
          (12 * T.youngModulus * T.inertia) -
        T.cosAngle ^ 2 * T.barLength ^ 3 / (T.youngModulus * T.inertia) *
          takagiPartialAt 1 T.levels (verticalNodeCoord T.levels w) := by
  have hz_nn : 0 ≤ verticalNodeCoord T.levels w :=
    (verticalNodeCoord_mem_Icc hT.levels_pos hw1 hwP).1
  rw [verticalBendingTerm_eq_sum T hw1 hwP, ha, div_self (by norm_num : (16 : ℝ) ≠ 0)]
  simp only [one_pow, Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul,
    mul_one]
  rw [takagiPartialAt_eq_sum 1 T.levels hz_nn]
  simp only [one_pow, one_mul]
  ring

/-- Sum decomposition of `verticalAxialTerm` into the geometric series in $u / 4$. -/
theorem verticalAxialTerm_eq_sum (T : BinaryTreeTruss) [hT : IsPhysicalTruss T]
    {w : ℕ} (hw1 : 1 ≤ w) (hwP : w ≤ 2 ^ T.levels) :
    verticalAxialTerm T w =
      2 * T.sinAngle ^ 2 * T.barLength / (T.youngModulus * T.area * T.areaRatio) *
        (∑ i ∈ Finset.Icc 1 T.levels, (T.areaRatio / 4) ^ i) := by
  rw [verticalAxialTerm_eq_loadedBar T hw1 hwP, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [verticalVirtualAxialStress_def, ↓reduceIte, BinaryTreeTruss.realAxialStress_def,
    BinaryTreeTruss.barLengthAt_def, BinaryTreeTruss.areaAt_def]
  have hE_ne : T.youngModulus ≠ 0 := hT.youngModulus_pos.ne'
  have hA_ne : T.area ≠ 0 := hT.area_pos.ne'
  have hu_ne : T.areaRatio ≠ 0 := (IsPhysicalTruss.areaRatio_pos T).ne'
  have hp2 : (2 : ℝ) ^ (-(i : ℤ)) * (2 : ℝ) ^ (1 - (i : ℤ)) =
      2 * (4 : ℝ) ^ (-(i : ℤ)) := by
    rw [← zpow_add₀ two_ne_zero, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, ← zpow_mul,
      show -(i : ℤ) + (1 - (i : ℤ)) = 1 + 2 * -(i : ℤ) by ring,
      zpow_add₀ two_ne_zero, zpow_one]
  have hpow : (T.areaRatio / 4) ^ i =
      T.areaRatio * T.areaRatio ^ ((i : ℤ) - 1) * (4 : ℝ) ^ (-(i : ℤ)) := by
    rw [div_pow, div_eq_mul_inv, ← zpow_natCast T.areaRatio i, ← zpow_natCast (4 : ℝ) i,
      ← zpow_neg]
    have hu_split : T.areaRatio ^ (i : ℤ) = T.areaRatio * T.areaRatio ^ ((i : ℤ) - 1) := by
      conv_lhs => rw [show (i : ℤ) = 1 + ((i : ℤ) - 1) by omega, zpow_add₀ hu_ne, zpow_one]
    rw [hu_split]
  calc (T.sinAngle * (T.sinAngle * (2 : ℝ) ^ (-(i : ℤ))) *
          (T.barLength * (2 : ℝ) ^ (1 - (i : ℤ)))) /
        (T.youngModulus * (T.area * T.areaRatio ^ (1 - (i : ℤ))))
      = T.sinAngle ^ 2 * T.barLength *
          ((2 : ℝ) ^ (-(i : ℤ)) * (2 : ℝ) ^ (1 - (i : ℤ))) *
          (T.youngModulus⁻¹ * (T.area⁻¹ * T.areaRatio ^ ((i : ℤ) - 1))) := by
          rw [div_eq_mul_inv, mul_inv, mul_inv, ← zpow_neg, neg_sub]; ring
    _ = T.sinAngle ^ 2 * T.barLength * (2 * (4 : ℝ) ^ (-(i : ℤ))) *
          (T.youngModulus⁻¹ * (T.area⁻¹ * T.areaRatio ^ ((i : ℤ) - 1))) := by rw [hp2]
    _ = 2 * T.sinAngle ^ 2 * T.barLength / (T.youngModulus * T.area * T.areaRatio) *
          (T.areaRatio * T.areaRatio ^ ((i : ℤ) - 1) * (4 : ℝ) ^ (-(i : ℤ))) := by
          field_simp [hE_ne, hA_ne, hu_ne]
    _ = 2 * T.sinAngle ^ 2 * T.barLength / (T.youngModulus * T.area * T.areaRatio) *
          (T.areaRatio / 4) ^ i := by rw [hpow]

/-- Closed-form axial virtual work term for $u \ne 4$. -/
theorem verticalAxialTerm_eq_of_ne (T : BinaryTreeTruss) [hT : IsPhysicalTruss T]
    {w : ℕ} (hw1 : 1 ≤ w) (hwP : w ≤ 2 ^ T.levels) (hu : T.areaRatio ≠ 4) :
    verticalAxialTerm T w =
      2 * T.sinAngle ^ 2 * T.barLength / (T.youngModulus * T.area * T.areaRatio) *
        ((1 - (T.areaRatio / 4) ^ T.levels) / (4 / T.areaRatio - 1)) := by
  have hu0 : T.areaRatio ≠ 0 := (IsPhysicalTruss.areaRatio_pos T).ne'
  have hr0 : T.areaRatio / 4 ≠ 0 := div_ne_zero hu0 (by norm_num)
  have hr1 : T.areaRatio / 4 ≠ 1 := fun h ↦ hu (by linarith)
  rw [verticalAxialTerm_eq_sum T hw1 hwP, sum_Icc_pow_eq_of_ne hr0 hr1 T.levels, inv_div]

/-- Closed-form axial virtual work term at the critical area ratio $u = 4$. -/
theorem verticalAxialTerm_eq_of_eq (T : BinaryTreeTruss) [hT : IsPhysicalTruss T]
    {w : ℕ} (hw1 : 1 ≤ w) (hwP : w ≤ 2 ^ T.levels) (hu : T.areaRatio = 4) :
    verticalAxialTerm T w =
      T.sinAngle ^ 2 * T.barLength * (T.levels : ℝ) / (2 * T.youngModulus * T.area) := by
  rw [verticalAxialTerm_eq_sum T hw1 hwP, hu, div_self (by norm_num : (4 : ℝ) ≠ 0)]
  simp only [one_pow, Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul,
    mul_one]
  ring

/-- Sum decomposition of `verticalShearTerm` into the geometric series in $v / 4$. -/
theorem verticalShearTerm_eq_sum (T : BinaryTreeTruss) [hT : IsPhysicalTruss T]
    {w : ℕ} (hw1 : 1 ≤ w) (hwP : w ≤ 2 ^ T.levels) :
    verticalShearTerm T w =
      2 * T.cosAngle ^ 2 * T.barLength / (T.shearModulus * T.shearArea * T.shearAreaRatio) *
        (∑ i ∈ Finset.Icc 1 T.levels, (T.shearAreaRatio / 4) ^ i) := by
  rw [verticalShearTerm_eq_loadedBar T hw1 hwP, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [verticalVirtualShearStress_def, ↓reduceIte, BinaryTreeTruss.realShearStress_def,
    BinaryTreeTruss.barLengthAt_def, BinaryTreeTruss.shearAreaAt_def]
  have hG_ne : T.shearModulus ≠ 0 := hT.shearModulus_pos.ne'
  have hAs_ne : T.shearArea ≠ 0 := hT.shearArea_pos.ne'
  have hv_ne : T.shearAreaRatio ≠ 0 := (IsPhysicalTruss.shearAreaRatio_pos T).ne'
  have hp2 : (2 : ℝ) ^ (-(i : ℤ)) * (2 : ℝ) ^ (1 - (i : ℤ)) =
      2 * (4 : ℝ) ^ (-(i : ℤ)) := by
    rw [← zpow_add₀ two_ne_zero, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, ← zpow_mul,
      show -(i : ℤ) + (1 - (i : ℤ)) = 1 + 2 * -(i : ℤ) by ring,
      zpow_add₀ two_ne_zero, zpow_one]
  have hpow : (T.shearAreaRatio / 4) ^ i =
      T.shearAreaRatio * T.shearAreaRatio ^ ((i : ℤ) - 1) * (4 : ℝ) ^ (-(i : ℤ)) := by
    rw [div_pow, div_eq_mul_inv, ← zpow_natCast T.shearAreaRatio i, ← zpow_natCast (4 : ℝ) i,
      ← zpow_neg]
    have hv_split :
        T.shearAreaRatio ^ (i : ℤ) = T.shearAreaRatio * T.shearAreaRatio ^ ((i : ℤ) - 1) := by
      conv_lhs => rw [show (i : ℤ) = 1 + ((i : ℤ) - 1) by omega, zpow_add₀ hv_ne, zpow_one]
    rw [hv_split]
  calc (T.cosAngle * (T.cosAngle * (2 : ℝ) ^ (-(i : ℤ))) *
          (T.barLength * (2 : ℝ) ^ (1 - (i : ℤ)))) /
        (T.shearModulus * (T.shearArea * T.shearAreaRatio ^ (1 - (i : ℤ))))
      = T.cosAngle ^ 2 * T.barLength *
          ((2 : ℝ) ^ (-(i : ℤ)) * (2 : ℝ) ^ (1 - (i : ℤ))) *
          (T.shearModulus⁻¹ * (T.shearArea⁻¹ * T.shearAreaRatio ^ ((i : ℤ) - 1))) := by
          rw [div_eq_mul_inv, mul_inv, mul_inv, ← zpow_neg, neg_sub]; ring
    _ = T.cosAngle ^ 2 * T.barLength * (2 * (4 : ℝ) ^ (-(i : ℤ))) *
          (T.shearModulus⁻¹ * (T.shearArea⁻¹ * T.shearAreaRatio ^ ((i : ℤ) - 1))) := by rw [hp2]
    _ = 2 * T.cosAngle ^ 2 * T.barLength / (T.shearModulus * T.shearArea * T.shearAreaRatio) *
          (T.shearAreaRatio * T.shearAreaRatio ^ ((i : ℤ) - 1) * (4 : ℝ) ^ (-(i : ℤ))) := by
          field_simp [hG_ne, hAs_ne, hv_ne]
    _ = 2 * T.cosAngle ^ 2 * T.barLength / (T.shearModulus * T.shearArea * T.shearAreaRatio) *
          (T.shearAreaRatio / 4) ^ i := by rw [hpow]

/-- Closed-form shear virtual work term for $v \ne 4$. -/
theorem verticalShearTerm_eq_of_ne (T : BinaryTreeTruss) [hT : IsPhysicalTruss T]
    {w : ℕ} (hw1 : 1 ≤ w) (hwP : w ≤ 2 ^ T.levels) (hv : T.shearAreaRatio ≠ 4) :
    verticalShearTerm T w =
      2 * T.cosAngle ^ 2 * T.barLength / (T.shearModulus * T.shearArea * T.shearAreaRatio) *
        ((1 - (T.shearAreaRatio / 4) ^ T.levels) / (4 / T.shearAreaRatio - 1)) := by
  have hv0 : T.shearAreaRatio ≠ 0 := (IsPhysicalTruss.shearAreaRatio_pos T).ne'
  have hr0 : T.shearAreaRatio / 4 ≠ 0 := div_ne_zero hv0 (by norm_num)
  have hr1 : T.shearAreaRatio / 4 ≠ 1 := fun h ↦ hv (by linarith)
  rw [verticalShearTerm_eq_sum T hw1 hwP, sum_Icc_pow_eq_of_ne hr0 hr1 T.levels, inv_div]

/-- Closed-form shear virtual work term at the critical shear area ratio $v = 4$. -/
theorem verticalShearTerm_eq_of_eq (T : BinaryTreeTruss) [hT : IsPhysicalTruss T]
    {w : ℕ} (hw1 : 1 ≤ w) (hwP : w ≤ 2 ^ T.levels) (hv : T.shearAreaRatio = 4) :
    verticalShearTerm T w =
      T.cosAngle ^ 2 * T.barLength * (T.levels : ℝ) / (2 * T.shearModulus * T.shearArea) := by
  rw [verticalShearTerm_eq_sum T hw1 hwP, hv, div_self (by norm_num : (4 : ℝ) ≠ 0)]
  simp only [one_pow, Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul,
    mul_one]
  ring

end ComponentEvaluation

/-! ### Total Vertical Displacements in the Finite Structure -/

section TotalFiniteDisplacements

/-- Total vertical displacement $V\delta_{P, w}^R$ for $a \ne 16$, $u \ne 4$, and $v \ne 4$. -/
theorem verticalDisplacement_eq_of_ne_ne_ne (T : BinaryTreeTruss) [hT : IsPhysicalTruss T]
    {w : ℕ} (hw1 : 1 ≤ w) (hwP : w ≤ 2 ^ T.levels)
    (ha : T.inertiaRatio ≠ 16) (hu : T.areaRatio ≠ 4) (hv : T.shearAreaRatio ≠ 4) :
    verticalDisplacement T w =
      20 * T.cosAngle ^ 2 * T.barLength ^ 3 /
          (3 * T.youngModulus * T.inertia * T.inertiaRatio) *
          ((1 - (T.inertiaRatio / 16) ^ T.levels) / (16 / T.inertiaRatio - 1)) -
        T.cosAngle ^ 2 * T.barLength ^ 3 / (T.youngModulus * T.inertia) *
          takagiPartialAt (T.inertiaRatio / 16) T.levels (verticalNodeCoord T.levels w) +
        2 * T.sinAngle ^ 2 * T.barLength / (T.youngModulus * T.area * T.areaRatio) *
          ((1 - (T.areaRatio / 4) ^ T.levels) / (4 / T.areaRatio - 1)) +
        2 * T.cosAngle ^ 2 * T.barLength / (T.shearModulus * T.shearArea * T.shearAreaRatio) *
          ((1 - (T.shearAreaRatio / 4) ^ T.levels) / (4 / T.shearAreaRatio - 1)) := by
  rw [verticalDisplacement_eq_add, verticalBendingTerm_eq_of_ne T hw1 hwP ha,
    verticalAxialTerm_eq_of_ne T hw1 hwP hu, verticalShearTerm_eq_of_ne T hw1 hwP hv]

/-- Total vertical displacement $V\delta_{P, w}^R$ for $a \ne 16$, $u \ne 4$, and $v = 4$. -/
theorem verticalDisplacement_eq_of_ne_ne_eq (T : BinaryTreeTruss) [hT : IsPhysicalTruss T]
    {w : ℕ} (hw1 : 1 ≤ w) (hwP : w ≤ 2 ^ T.levels)
    (ha : T.inertiaRatio ≠ 16) (hu : T.areaRatio ≠ 4) (hv : T.shearAreaRatio = 4) :
    verticalDisplacement T w =
      20 * T.cosAngle ^ 2 * T.barLength ^ 3 /
          (3 * T.youngModulus * T.inertia * T.inertiaRatio) *
          ((1 - (T.inertiaRatio / 16) ^ T.levels) / (16 / T.inertiaRatio - 1)) -
        T.cosAngle ^ 2 * T.barLength ^ 3 / (T.youngModulus * T.inertia) *
          takagiPartialAt (T.inertiaRatio / 16) T.levels (verticalNodeCoord T.levels w) +
        2 * T.sinAngle ^ 2 * T.barLength / (T.youngModulus * T.area * T.areaRatio) *
          ((1 - (T.areaRatio / 4) ^ T.levels) / (4 / T.areaRatio - 1)) +
        T.cosAngle ^ 2 * T.barLength * (T.levels : ℝ) / (2 * T.shearModulus * T.shearArea) := by
  rw [verticalDisplacement_eq_add, verticalBendingTerm_eq_of_ne T hw1 hwP ha,
    verticalAxialTerm_eq_of_ne T hw1 hwP hu, verticalShearTerm_eq_of_eq T hw1 hwP hv]

/-- Total vertical displacement $V\delta_{P, w}^R$ for $a \ne 16$, $u = 4$, and $v \ne 4$. -/
theorem verticalDisplacement_eq_of_ne_eq_ne (T : BinaryTreeTruss) [hT : IsPhysicalTruss T]
    {w : ℕ} (hw1 : 1 ≤ w) (hwP : w ≤ 2 ^ T.levels)
    (ha : T.inertiaRatio ≠ 16) (hu : T.areaRatio = 4) (hv : T.shearAreaRatio ≠ 4) :
    verticalDisplacement T w =
      20 * T.cosAngle ^ 2 * T.barLength ^ 3 /
          (3 * T.youngModulus * T.inertia * T.inertiaRatio) *
          ((1 - (T.inertiaRatio / 16) ^ T.levels) / (16 / T.inertiaRatio - 1)) -
        T.cosAngle ^ 2 * T.barLength ^ 3 / (T.youngModulus * T.inertia) *
          takagiPartialAt (T.inertiaRatio / 16) T.levels (verticalNodeCoord T.levels w) +
        T.sinAngle ^ 2 * T.barLength * (T.levels : ℝ) / (2 * T.youngModulus * T.area) +
        2 * T.cosAngle ^ 2 * T.barLength / (T.shearModulus * T.shearArea * T.shearAreaRatio) *
          ((1 - (T.shearAreaRatio / 4) ^ T.levels) / (4 / T.shearAreaRatio - 1)) := by
  rw [verticalDisplacement_eq_add, verticalBendingTerm_eq_of_ne T hw1 hwP ha,
    verticalAxialTerm_eq_of_eq T hw1 hwP hu, verticalShearTerm_eq_of_ne T hw1 hwP hv]

/-- Total vertical displacement $V\delta_{P, w}^R$ for $a \ne 16$, $u = 4$, and $v = 4$. -/
theorem verticalDisplacement_eq_of_ne_eq_eq (T : BinaryTreeTruss) [hT : IsPhysicalTruss T]
    {w : ℕ} (hw1 : 1 ≤ w) (hwP : w ≤ 2 ^ T.levels)
    (ha : T.inertiaRatio ≠ 16) (hu : T.areaRatio = 4) (hv : T.shearAreaRatio = 4) :
    verticalDisplacement T w =
      20 * T.cosAngle ^ 2 * T.barLength ^ 3 /
          (3 * T.youngModulus * T.inertia * T.inertiaRatio) *
          ((1 - (T.inertiaRatio / 16) ^ T.levels) / (16 / T.inertiaRatio - 1)) -
        T.cosAngle ^ 2 * T.barLength ^ 3 / (T.youngModulus * T.inertia) *
          takagiPartialAt (T.inertiaRatio / 16) T.levels (verticalNodeCoord T.levels w) +
        T.sinAngle ^ 2 * T.barLength * (T.levels : ℝ) / (2 * T.youngModulus * T.area) +
        T.cosAngle ^ 2 * T.barLength * (T.levels : ℝ) / (2 * T.shearModulus * T.shearArea) := by
  rw [verticalDisplacement_eq_add, verticalBendingTerm_eq_of_ne T hw1 hwP ha,
    verticalAxialTerm_eq_of_eq T hw1 hwP hu, verticalShearTerm_eq_of_eq T hw1 hwP hv]

/-- Repaired total vertical displacement $V\delta_{P, w}^R$ for $a = 16$, $u \ne 4$, and
$v \ne 4$ (with first term $\frac{5 c^2 L^3 P}{12 E I}$). -/
theorem verticalDisplacement_eq_of_eq_ne_ne (T : BinaryTreeTruss) [hT : IsPhysicalTruss T]
    {w : ℕ} (hw1 : 1 ≤ w) (hwP : w ≤ 2 ^ T.levels)
    (ha : T.inertiaRatio = 16) (hu : T.areaRatio ≠ 4) (hv : T.shearAreaRatio ≠ 4) :
    verticalDisplacement T w =
      5 * T.cosAngle ^ 2 * T.barLength ^ 3 * (T.levels : ℝ) /
          (12 * T.youngModulus * T.inertia) -
        T.cosAngle ^ 2 * T.barLength ^ 3 / (T.youngModulus * T.inertia) *
          takagiPartialAt 1 T.levels (verticalNodeCoord T.levels w) +
        2 * T.sinAngle ^ 2 * T.barLength / (T.youngModulus * T.area * T.areaRatio) *
          ((1 - (T.areaRatio / 4) ^ T.levels) / (4 / T.areaRatio - 1)) +
        2 * T.cosAngle ^ 2 * T.barLength / (T.shearModulus * T.shearArea * T.shearAreaRatio) *
          ((1 - (T.shearAreaRatio / 4) ^ T.levels) / (4 / T.shearAreaRatio - 1)) := by
  rw [verticalDisplacement_eq_add, verticalBendingTerm_eq_of_eq T hw1 hwP ha,
    verticalAxialTerm_eq_of_ne T hw1 hwP hu, verticalShearTerm_eq_of_ne T hw1 hwP hv]

/-- Repaired total vertical displacement $V\delta_{P, w}^R$ for $a = 16$, $u \ne 4$, and
$v = 4$ (with first term $\frac{5 c^2 L^3 P}{12 E I}$). -/
theorem verticalDisplacement_eq_of_eq_ne_eq (T : BinaryTreeTruss) [hT : IsPhysicalTruss T]
    {w : ℕ} (hw1 : 1 ≤ w) (hwP : w ≤ 2 ^ T.levels)
    (ha : T.inertiaRatio = 16) (hu : T.areaRatio ≠ 4) (hv : T.shearAreaRatio = 4) :
    verticalDisplacement T w =
      5 * T.cosAngle ^ 2 * T.barLength ^ 3 * (T.levels : ℝ) /
          (12 * T.youngModulus * T.inertia) -
        T.cosAngle ^ 2 * T.barLength ^ 3 / (T.youngModulus * T.inertia) *
          takagiPartialAt 1 T.levels (verticalNodeCoord T.levels w) +
        2 * T.sinAngle ^ 2 * T.barLength / (T.youngModulus * T.area * T.areaRatio) *
          ((1 - (T.areaRatio / 4) ^ T.levels) / (4 / T.areaRatio - 1)) +
        T.cosAngle ^ 2 * T.barLength * (T.levels : ℝ) / (2 * T.shearModulus * T.shearArea) := by
  rw [verticalDisplacement_eq_add, verticalBendingTerm_eq_of_eq T hw1 hwP ha,
    verticalAxialTerm_eq_of_ne T hw1 hwP hu, verticalShearTerm_eq_of_eq T hw1 hwP hv]

/-- Repaired total vertical displacement $V\delta_{P, w}^R$ for $a = 16$, $u = 4$, and
$v \ne 4$ (with first term $\frac{5 c^2 L^3 P}{12 E I}$). -/
theorem verticalDisplacement_eq_of_eq_eq_ne (T : BinaryTreeTruss) [hT : IsPhysicalTruss T]
    {w : ℕ} (hw1 : 1 ≤ w) (hwP : w ≤ 2 ^ T.levels)
    (ha : T.inertiaRatio = 16) (hu : T.areaRatio = 4) (hv : T.shearAreaRatio ≠ 4) :
    verticalDisplacement T w =
      5 * T.cosAngle ^ 2 * T.barLength ^ 3 * (T.levels : ℝ) /
          (12 * T.youngModulus * T.inertia) -
        T.cosAngle ^ 2 * T.barLength ^ 3 / (T.youngModulus * T.inertia) *
          takagiPartialAt 1 T.levels (verticalNodeCoord T.levels w) +
        T.sinAngle ^ 2 * T.barLength * (T.levels : ℝ) / (2 * T.youngModulus * T.area) +
        2 * T.cosAngle ^ 2 * T.barLength / (T.shearModulus * T.shearArea * T.shearAreaRatio) *
          ((1 - (T.shearAreaRatio / 4) ^ T.levels) / (4 / T.shearAreaRatio - 1)) := by
  rw [verticalDisplacement_eq_add, verticalBendingTerm_eq_of_eq T hw1 hwP ha,
    verticalAxialTerm_eq_of_eq T hw1 hwP hu, verticalShearTerm_eq_of_ne T hw1 hwP hv]

/-- Repaired total vertical displacement $V\delta_{P, w}^R$ for $a = 16$, $u = 4$, and
$v = 4$ (with first term $\frac{5 c^2 L^3 P}{12 E I}$). -/
theorem verticalDisplacement_eq_of_eq_eq_eq (T : BinaryTreeTruss) [hT : IsPhysicalTruss T]
    {w : ℕ} (hw1 : 1 ≤ w) (hwP : w ≤ 2 ^ T.levels)
    (ha : T.inertiaRatio = 16) (hu : T.areaRatio = 4) (hv : T.shearAreaRatio = 4) :
    verticalDisplacement T w =
      5 * T.cosAngle ^ 2 * T.barLength ^ 3 * (T.levels : ℝ) /
          (12 * T.youngModulus * T.inertia) -
        T.cosAngle ^ 2 * T.barLength ^ 3 / (T.youngModulus * T.inertia) *
          takagiPartialAt 1 T.levels (verticalNodeCoord T.levels w) +
        T.sinAngle ^ 2 * T.barLength * (T.levels : ℝ) / (2 * T.youngModulus * T.area) +
        T.cosAngle ^ 2 * T.barLength * (T.levels : ℝ) / (2 * T.shearModulus * T.shearArea) := by
  rw [verticalDisplacement_eq_add, verticalBendingTerm_eq_of_eq T hw1 hwP ha,
    verticalAxialTerm_eq_of_eq T hw1 hwP hu, verticalShearTerm_eq_of_eq T hw1 hwP hv]

/-- Unified branchless sum formula for `verticalDisplacement T w`, valid for all physical
reduction ratios $a, u, v > 1$. -/
theorem verticalDisplacement_eq_sum (T : BinaryTreeTruss) [hT : IsPhysicalTruss T]
    {w : ℕ} (hw1 : 1 ≤ w) (hwP : w ≤ 2 ^ T.levels) :
    verticalDisplacement T w =
      20 * T.cosAngle ^ 2 * T.barLength ^ 3 /
          (3 * T.youngModulus * T.inertia * T.inertiaRatio) *
          (∑ i ∈ Finset.Icc 1 T.levels, (T.inertiaRatio / 16) ^ i) -
        T.cosAngle ^ 2 * T.barLength ^ 3 / (T.youngModulus * T.inertia) *
          takagiPartialAt (T.inertiaRatio / 16) T.levels (verticalNodeCoord T.levels w) +
        2 * T.sinAngle ^ 2 * T.barLength / (T.youngModulus * T.area * T.areaRatio) *
          (∑ i ∈ Finset.Icc 1 T.levels, (T.areaRatio / 4) ^ i) +
        2 * T.cosAngle ^ 2 * T.barLength / (T.shearModulus * T.shearArea * T.shearAreaRatio) *
          (∑ i ∈ Finset.Icc 1 T.levels, (T.shearAreaRatio / 4) ^ i) := by
  have hz_nn : 0 ≤ verticalNodeCoord T.levels w :=
    (verticalNodeCoord_mem_Icc hT.levels_pos hw1 hwP).1
  rw [verticalDisplacement_eq_add, verticalBendingTerm_eq_sum T hw1 hwP,
    verticalAxialTerm_eq_sum T hw1 hwP, verticalShearTerm_eq_sum T hw1 hwP,
    takagiPartialAt_eq_sum (T.inertiaRatio / 16) T.levels hz_nn]

end TotalFiniteDisplacements

/-! ### Infinite-Level Limit: Emergence of the Exponential Takagi Curve and Collapse Regimes -/

section InfiniteLevelLimit

/-- Infinite-level vertical displacement profile $V\delta_{P \to \infty}^R(x)$ for $1 < a < 16$,
$1 < u < 4$, and $1 < v < 4$. -/
noncomputable def verticalDisplacementInf (T : BinaryTreeTruss) (x : ℝ) : ℝ :=
  20 * T.cosAngle ^ 2 * T.barLength ^ 3 /
      (3 * T.youngModulus * T.inertia * (16 - T.inertiaRatio)) -
    T.cosAngle ^ 2 * T.barLength ^ 3 / (T.youngModulus * T.inertia) *
      Real.expTakagi (T.inertiaRatio / 16) x +
    2 * T.sinAngle ^ 2 * T.barLength / (T.youngModulus * T.area * (4 - T.areaRatio)) +
    2 * T.cosAngle ^ 2 * T.barLength / (T.shearModulus * T.shearArea * (4 - T.shearAreaRatio))

/-- Definitional unfolding of `verticalDisplacementInf`. -/
@[simp, grind =]
theorem verticalDisplacementInf_def (T : BinaryTreeTruss) (x : ℝ) :
    verticalDisplacementInf T x =
      20 * T.cosAngle ^ 2 * T.barLength ^ 3 /
          (3 * T.youngModulus * T.inertia * (16 - T.inertiaRatio)) -
        T.cosAngle ^ 2 * T.barLength ^ 3 / (T.youngModulus * T.inertia) *
          Real.expTakagi (T.inertiaRatio / 16) x +
        2 * T.sinAngle ^ 2 * T.barLength / (T.youngModulus * T.area * (4 - T.areaRatio)) +
        2 * T.cosAngle ^ 2 * T.barLength /
          (T.shearModulus * T.shearArea * (4 - T.shearAreaRatio)) := rfl

/-- Convergence of the finite Takagi partial sums along any convergent sequence of end-node
coordinates $z_P(w_P) \to x$ for $1 < a < 16$. -/
theorem tendsto_takagiPartial_verticalNodeCoord {a x : ℝ} (ha1 : 1 < a) (ha16 : a < 16)
    {w : ℕ → ℕ} (hw : Tendsto (fun P ↦ verticalNodeCoord P (w P)) atTop (𝓝 x)) :
    Tendsto (fun P ↦ takagiPartialAt (a / 16) P (verticalNodeCoord P (w P)))
      atTop (𝓝 (Real.expTakagi (a / 16) x)) := by
  have hr : |a / 16| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  simpa only [takagiPartialAt_def, id_eq] using
    tendsto_expTakagiPartial_of_tendsto hr hw tendsto_id

private lemma tendsto_geom_ratio_limit {K r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun P : ℕ ↦ K * ((1 - r ^ P) / (r⁻¹ - 1))) atTop (𝓝 (K / (r⁻¹ - 1))) := by
  have hpow : Tendsto (fun P : ℕ ↦ 1 - r ^ P) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1)
  have hdiv : Tendsto (fun P : ℕ ↦ K * ((1 - r ^ P) / (r⁻¹ - 1))) atTop
      (𝓝 (K * ((1 - 0) / (r⁻¹ - 1)))) :=
    tendsto_const_nhds.mul (hpow.div_const (r⁻¹ - 1))
  simpa only [sub_zero, mul_one_div] using hdiv

/-- Convergence of the finite-structure vertical displacements $V\delta_{P, w_P}^R$ to
`verticalDisplacementInf T x` as $P \to \infty$ whenever $1 < a < 16$, $1 < u < 4$,
$1 < v < 4$, $1 \le w_P \le 2^P$, and $z_P(w_P) \to x$. -/
theorem tendsto_verticalDisplacement_of_tendsto (T : BinaryTreeTruss) [hT : IsPhysicalTruss T]
    (ha : T.inertiaRatio < 16) (hu : T.areaRatio < 4) (hv : T.shearAreaRatio < 4)
    {w : ℕ → ℕ} (hw_mem : ∀ P, 1 ≤ w P ∧ w P ≤ 2 ^ P)
    {x : ℝ} (hw : Tendsto (fun P ↦ verticalNodeCoord P (w P)) atTop (𝓝 x)) :
    Tendsto (fun P ↦ verticalDisplacement (T.withLevels P) (w P))
      atTop (𝓝 (verticalDisplacementInf T x)) := by
  have ha_pos : 0 < T.inertiaRatio := IsPhysicalTruss.inertiaRatio_pos T
  have hu_pos : 0 < T.areaRatio := IsPhysicalTruss.areaRatio_pos T
  have hv_pos : 0 < T.shearAreaRatio := IsPhysicalTruss.shearAreaRatio_pos T
  have ha_ne : T.inertiaRatio ≠ 16 := ha.ne
  have hu_ne : T.areaRatio ≠ 4 := hu.ne
  have hv_ne : T.shearAreaRatio ≠ 4 := hv.ne
  have h_eq : ∀ᶠ P : ℕ in atTop,
      verticalDisplacement (T.withLevels P) (w P) =
        20 * T.cosAngle ^ 2 * T.barLength ^ 3 /
            (3 * T.youngModulus * T.inertia * T.inertiaRatio) *
            ((1 - (T.inertiaRatio / 16) ^ P) / (16 / T.inertiaRatio - 1)) -
          T.cosAngle ^ 2 * T.barLength ^ 3 / (T.youngModulus * T.inertia) *
            takagiPartialAt (T.inertiaRatio / 16) P (verticalNodeCoord P (w P)) +
          2 * T.sinAngle ^ 2 * T.barLength / (T.youngModulus * T.area * T.areaRatio) *
            ((1 - (T.areaRatio / 4) ^ P) / (4 / T.areaRatio - 1)) +
          2 * T.cosAngle ^ 2 * T.barLength /
            (T.shearModulus * T.shearArea * T.shearAreaRatio) *
            ((1 - (T.shearAreaRatio / 4) ^ P) / (4 / T.shearAreaRatio - 1)) := by
    filter_upwards [eventually_ge_atTop 1] with P hP
    have hTP : IsPhysicalTruss (T.withLevels P) := isPhysicalTruss_withLevels T hP
    exact verticalDisplacement_eq_of_ne_ne_ne (T.withLevels P) (hw_mem P).1 (hw_mem P).2
      ha_ne hu_ne hv_ne
  refine Tendsto.congr' (h_eq.mono fun _ h ↦ h.symm) ?_
  have ht1 : Tendsto
      (fun P : ℕ ↦
        20 * T.cosAngle ^ 2 * T.barLength ^ 3 /
            (3 * T.youngModulus * T.inertia * T.inertiaRatio) *
            ((1 - (T.inertiaRatio / 16) ^ P) / (16 / T.inertiaRatio - 1)))
      atTop
      (𝓝 (20 * T.cosAngle ^ 2 * T.barLength ^ 3 /
        (3 * T.youngModulus * T.inertia * (16 - T.inertiaRatio)))) := by
    have hlim := tendsto_geom_ratio_limit
      (K := 20 * T.cosAngle ^ 2 * T.barLength ^ 3 /
        (3 * T.youngModulus * T.inertia * T.inertiaRatio))
      (div_pos ha_pos (by norm_num)) (div_lt_one (by norm_num) |>.mpr ha)
    have hsimp :
        20 * T.cosAngle ^ 2 * T.barLength ^ 3 /
            (3 * T.youngModulus * T.inertia * T.inertiaRatio) /
            (16 / T.inertiaRatio - 1) =
          20 * T.cosAngle ^ 2 * T.barLength ^ 3 /
            (3 * T.youngModulus * T.inertia * (16 - T.inertiaRatio)) := by
      field_simp [ha_pos.ne', (sub_pos.mpr ha).ne']
    rw [inv_div, hsimp] at hlim
    exact hlim
  have ht2 : Tendsto
      (fun P : ℕ ↦
        T.cosAngle ^ 2 * T.barLength ^ 3 / (T.youngModulus * T.inertia) *
          takagiPartialAt (T.inertiaRatio / 16) P (verticalNodeCoord P (w P)))
      atTop
      (𝓝 (T.cosAngle ^ 2 * T.barLength ^ 3 / (T.youngModulus * T.inertia) *
        Real.expTakagi (T.inertiaRatio / 16) x)) :=
    tendsto_const_nhds.mul
      (tendsto_takagiPartial_verticalNodeCoord hT.one_lt_inertiaRatio ha hw)
  have ht3 : Tendsto
      (fun P : ℕ ↦
        2 * T.sinAngle ^ 2 * T.barLength / (T.youngModulus * T.area * T.areaRatio) *
          ((1 - (T.areaRatio / 4) ^ P) / (4 / T.areaRatio - 1)))
      atTop
      (𝓝 (2 * T.sinAngle ^ 2 * T.barLength / (T.youngModulus * T.area * (4 - T.areaRatio)))) := by
    have hlim := tendsto_geom_ratio_limit
      (K := 2 * T.sinAngle ^ 2 * T.barLength / (T.youngModulus * T.area * T.areaRatio))
      (div_pos hu_pos (by norm_num)) (div_lt_one (by norm_num) |>.mpr hu)
    have hsimp :
        2 * T.sinAngle ^ 2 * T.barLength / (T.youngModulus * T.area * T.areaRatio) /
            (4 / T.areaRatio - 1) =
          2 * T.sinAngle ^ 2 * T.barLength / (T.youngModulus * T.area * (4 - T.areaRatio)) := by
      field_simp [hu_pos.ne', (sub_pos.mpr hu).ne']
    rw [inv_div, hsimp] at hlim
    exact hlim
  have ht4 : Tendsto
      (fun P : ℕ ↦
        2 * T.cosAngle ^ 2 * T.barLength /
            (T.shearModulus * T.shearArea * T.shearAreaRatio) *
            ((1 - (T.shearAreaRatio / 4) ^ P) / (4 / T.shearAreaRatio - 1)))
      atTop
      (𝓝 (2 * T.cosAngle ^ 2 * T.barLength /
        (T.shearModulus * T.shearArea * (4 - T.shearAreaRatio)))) := by
    have hlim := tendsto_geom_ratio_limit
      (K := 2 * T.cosAngle ^ 2 * T.barLength /
        (T.shearModulus * T.shearArea * T.shearAreaRatio))
      (div_pos hv_pos (by norm_num)) (div_lt_one (by norm_num) |>.mpr hv)
    have hsimp :
        2 * T.cosAngle ^ 2 * T.barLength /
            (T.shearModulus * T.shearArea * T.shearAreaRatio) /
            (4 / T.shearAreaRatio - 1) =
          2 * T.cosAngle ^ 2 * T.barLength /
            (T.shearModulus * T.shearArea * (4 - T.shearAreaRatio)) := by
      field_simp [hv_pos.ne', (sub_pos.mpr hv).ne']
    rw [inv_div, hsimp] at hlim
    exact hlim
  rw [verticalDisplacementInf_def]
  exact ((ht1.sub ht2).add ht3).add ht4

/-- Convergence of the canonical dyadic node approximants `approxNodeIndex x P` to
`verticalDisplacementInf T x` for every $x \in [0, 1]$ when $1 < a < 16$, $1 < u < 4$, and
$1 < v < 4$. -/
theorem tendsto_verticalDisplacement_approxNodeIndex (T : BinaryTreeTruss) [hT : IsPhysicalTruss T]
    (ha : T.inertiaRatio < 16) (hu : T.areaRatio < 4) (hv : T.shearAreaRatio < 4)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun P ↦ verticalDisplacement (T.withLevels P) (approxNodeIndex x P))
      atTop (𝓝 (verticalDisplacementInf T x)) :=
  tendsto_verticalDisplacement_of_tendsto T ha hu hv (approxNodeIndex_mem_Icc x)
    (tendsto_verticalNodeCoord_approxNodeIndex hx)

private lemma sum_Icc_pow_ge_natCast {r : ℝ} (hr : 1 ≤ r) (P : ℕ) :
    (P : ℝ) ≤ ∑ i ∈ Finset.Icc 1 P, r ^ i := by
  calc (P : ℝ) = ∑ _i ∈ Finset.Icc 1 P, (1 : ℝ) := by
        simp [Finset.sum_const, Nat.card_Icc]
    _ ≤ ∑ i ∈ Finset.Icc 1 P, r ^ i :=
        Finset.sum_le_sum fun i _ ↦ one_le_pow₀ hr

/-- Structural collapse regime: for $1 < a < 16$ and $u \ge 4$ or $v \ge 4$, the vertical
displacement $V\delta_{P, w_P}^R$ diverges to $+\infty$ as $P \to \infty$ for every sequence of
end-node indices $w_P \in \{1, \dots, 2^P\}$. -/
theorem tendsto_verticalDisplacement_atTop_of_ge_four (T : BinaryTreeTruss)
    [hT : IsPhysicalTruss T] (ha : T.inertiaRatio < 16)
    (huv : 4 ≤ T.areaRatio ∨ 4 ≤ T.shearAreaRatio)
    {w : ℕ → ℕ} (hw_mem : ∀ P, 1 ≤ w P ∧ w P ≤ 2 ^ P) :
    Tendsto (fun P ↦ verticalDisplacement (T.withLevels P) (w P)) atTop atTop := by
  have hc_pos : 0 < T.cosAngle := T.cosAngle_pos
  have hs_pos : 0 < T.sinAngle := T.sinAngle_pos
  have hL_pos : 0 < T.barLength := hT.barLength_pos
  have hE_pos : 0 < T.youngModulus := hT.youngModulus_pos
  have hG_pos : 0 < T.shearModulus := hT.shearModulus_pos
  have hI_pos : 0 < T.inertia := hT.inertia_pos
  have hA_pos : 0 < T.area := hT.area_pos
  have hAs_pos : 0 < T.shearArea := hT.shearArea_pos
  have ha_pos : 0 < T.inertiaRatio := IsPhysicalTruss.inertiaRatio_pos T
  have hu_pos : 0 < T.areaRatio := IsPhysicalTruss.areaRatio_pos T
  have hv_pos : 0 < T.shearAreaRatio := IsPhysicalTruss.shearAreaRatio_pos T
  set r : ℝ := T.inertiaRatio / 16
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := (div_lt_one (by norm_num)).mpr ha
  have hr_abs : |r| < 1 := abs_lt.mpr ⟨by linarith, hr1⟩
  set C_bend : ℝ := T.cosAngle ^ 2 * T.barLength ^ 3 / (T.youngModulus * T.inertia)
  have hC_bend_nn : 0 ≤ C_bend := by positivity
  set M : ℝ := C_bend * (1 / (2 * (1 - r)))
  have h_bend_lower : ∀ P ≥ 1,
      -M ≤ 20 * T.cosAngle ^ 2 * T.barLength ^ 3 /
          (3 * T.youngModulus * T.inertia * T.inertiaRatio) *
          (∑ i ∈ Finset.Icc 1 P, r ^ i) -
        C_bend * takagiPartialAt r P (verticalNodeCoord P (w P)) := by
    intro P hP
    have hsum_nn : 0 ≤ 20 * T.cosAngle ^ 2 * T.barLength ^ 3 /
        (3 * T.youngModulus * T.inertia * T.inertiaRatio) *
        (∑ i ∈ Finset.Icc 1 P, r ^ i) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ pow_nonneg hr0 i)
    have hz_nn : 0 ≤ verticalNodeCoord P (w P) :=
      (verticalNodeCoord_mem_Icc hP (hw_mem P).1 (hw_mem P).2).1
    have htak_le : takagiPartialAt r P (verticalNodeCoord P (w P)) ≤ 1 / (2 * (1 - r)) := by
      rw [takagiPartialAt_def]
      have hrem : 0 ≤ Real.expTakagi r (verticalNodeCoord P (w P)) -
          Real.expTakagiPartial r P (verticalNodeCoord P (w P)) := by
        rw [Real.expTakagi_sub_expTakagiPartial hr_abs P (verticalNodeCoord P (w P))]
        exact mul_nonneg (pow_nonneg hr0 P) (Real.expTakagi_nonneg hr0 _)
      exact (sub_nonneg.mp hrem).trans (Real.expTakagi_le hr0 hr1 _)
    have hmul_le : C_bend * takagiPartialAt r P (verticalNodeCoord P (w P)) ≤ M :=
      mul_le_mul_of_nonneg_left htak_le hC_bend_nn
    linarith
  have h_axial_nn : ∀ P : ℕ,
      0 ≤ 2 * T.sinAngle ^ 2 * T.barLength / (T.youngModulus * T.area * T.areaRatio) *
        (∑ i ∈ Finset.Icc 1 P, (T.areaRatio / 4) ^ i) := fun P ↦
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ pow_nonneg (by positivity) i)
  have h_shear_nn : ∀ P : ℕ,
      0 ≤ 2 * T.cosAngle ^ 2 * T.barLength /
          (T.shearModulus * T.shearArea * T.shearAreaRatio) *
          (∑ i ∈ Finset.Icc 1 P, (T.shearAreaRatio / 4) ^ i) := fun P ↦
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ pow_nonneg (by positivity) i)
  rcases huv with hu4 | hv4
  · set K : ℝ := 2 * T.sinAngle ^ 2 * T.barLength / (T.youngModulus * T.area * T.areaRatio)
    have hK_pos : 0 < K := by positivity
    have h_bound : ∀ᶠ P : ℕ in atTop,
        -M + K * (P : ℝ) ≤ verticalDisplacement (T.withLevels P) (w P) := by
      filter_upwards [eventually_ge_atTop 1] with P hP
      have hTP : IsPhysicalTruss (T.withLevels P) := isPhysicalTruss_withLevels T hP
      rw [verticalDisplacement_eq_sum (T.withLevels P) (hw_mem P).1 (hw_mem P).2]
      simp only [BinaryTreeTruss.withLevels_levels, BinaryTreeTruss.withLevels_barLength,
        BinaryTreeTruss.withLevels_angle, BinaryTreeTruss.withLevels_youngModulus,
        BinaryTreeTruss.withLevels_shearModulus, BinaryTreeTruss.withLevels_inertia,
        BinaryTreeTruss.withLevels_inertiaRatio, BinaryTreeTruss.withLevels_area,
        BinaryTreeTruss.withLevels_areaRatio, BinaryTreeTruss.withLevels_shearArea,
        BinaryTreeTruss.withLevels_shearAreaRatio, BinaryTreeTruss.cosAngle_def,
        BinaryTreeTruss.sinAngle_def]
      have h1 : -M ≤ _ := h_bend_lower P hP
      have h2 : K * (P : ℝ) ≤ K * (∑ i ∈ Finset.Icc 1 P, (T.areaRatio / 4) ^ i) :=
        mul_le_mul_of_nonneg_left
          (sum_Icc_pow_ge_natCast ((one_le_div (by norm_num : (0 : ℝ) < 4)).mpr hu4) P)
          hK_pos.le
      have h3 : (0 : ℝ) ≤ _ := h_shear_nn P
      dsimp only [C_bend, K, r] at h1 h2 h3 ⊢
      simp only [BinaryTreeTruss.cosAngle_def, BinaryTreeTruss.sinAngle_def] at h1 h2 h3 ⊢
      linarith
    have hlin : Tendsto (fun P : ℕ ↦ -M + K * (P : ℝ)) atTop atTop :=
      tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop hK_pos)
    exact tendsto_atTop_mono' atTop h_bound hlin
  · set K : ℝ :=
      2 * T.cosAngle ^ 2 * T.barLength / (T.shearModulus * T.shearArea * T.shearAreaRatio)
    have hK_pos : 0 < K := by positivity
    have h_bound : ∀ᶠ P : ℕ in atTop,
        -M + K * (P : ℝ) ≤ verticalDisplacement (T.withLevels P) (w P) := by
      filter_upwards [eventually_ge_atTop 1] with P hP
      have hTP : IsPhysicalTruss (T.withLevels P) := isPhysicalTruss_withLevels T hP
      rw [verticalDisplacement_eq_sum (T.withLevels P) (hw_mem P).1 (hw_mem P).2]
      simp only [BinaryTreeTruss.withLevels_levels, BinaryTreeTruss.withLevels_barLength,
        BinaryTreeTruss.withLevels_angle, BinaryTreeTruss.withLevels_youngModulus,
        BinaryTreeTruss.withLevels_shearModulus, BinaryTreeTruss.withLevels_inertia,
        BinaryTreeTruss.withLevels_inertiaRatio, BinaryTreeTruss.withLevels_area,
        BinaryTreeTruss.withLevels_areaRatio, BinaryTreeTruss.withLevels_shearArea,
        BinaryTreeTruss.withLevels_shearAreaRatio, BinaryTreeTruss.cosAngle_def,
        BinaryTreeTruss.sinAngle_def]
      have h1 : -M ≤ _ := h_bend_lower P hP
      have h2 : (0 : ℝ) ≤ _ := h_axial_nn P
      have h3 : K * (P : ℝ) ≤ K * (∑ i ∈ Finset.Icc 1 P, (T.shearAreaRatio / 4) ^ i) :=
        mul_le_mul_of_nonneg_left
          (sum_Icc_pow_ge_natCast ((one_le_div (by norm_num : (0 : ℝ) < 4)).mpr hv4) P)
          hK_pos.le
      dsimp only [C_bend, K, r] at h1 h2 h3 ⊢
      simp only [BinaryTreeTruss.cosAngle_def, BinaryTreeTruss.sinAngle_def] at h1 h2 h3 ⊢
      linarith
    have hlin : Tendsto (fun P : ℕ ↦ -M + K * (P : ℝ)) atTop atTop :=
      tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop hK_pos)
    exact tendsto_atTop_mono' atTop h_bound hlin

/-- Benchmark non-vacuity and convergence witness on `benchmarkTruss` ($a = 9$, $u = 3$,
$v = 3$). -/
theorem tendsto_verticalDisplacement_benchmarkTruss {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun P ↦ verticalDisplacement (benchmarkTruss P) (approxNodeIndex x P))
      atTop (𝓝 (verticalDisplacementInf (benchmarkTruss 1) x)) := by
  have : IsPhysicalTruss (benchmarkTruss 1) := isPhysicalTruss_benchmarkTruss one_pos
  have ha : (benchmarkTruss 1).inertiaRatio < 16 := by rw [benchmarkTruss_def]; norm_num
  have hu : (benchmarkTruss 1).areaRatio < 4 := by rw [benchmarkTruss_def]; norm_num
  have hv : (benchmarkTruss 1).shearAreaRatio < 4 := by rw [benchmarkTruss_def]; norm_num
  have htruss : ∀ P : ℕ, (benchmarkTruss 1).withLevels P = benchmarkTruss P := fun P ↦ by
    ext <;> rfl
  simpa only [htruss] using
    tendsto_verticalDisplacement_approxNodeIndex (benchmarkTruss 1) ha hu hv hx

end InfiniteLevelLimit

end Papers.arxiv_2012_01005
