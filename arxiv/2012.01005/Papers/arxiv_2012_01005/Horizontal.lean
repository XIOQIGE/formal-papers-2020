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

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus


/-!
# Finite-Level Horizontal Displacements of Binary Tree Trusses

This module formalizes Sections 4.1–4.2 of Rodríguez-Cuadrado and San Martín
(`arXiv:2012.01005v1`, Eqs. (30)–(54) [TeX \label{eq:34}–\label{eq:60}]); infinite-level limits
($P \to \infty$), the connection to the inverse $\beta$-Cantor staircase function, and
intermediate-level fractal iterations are formalized in
`Papers.arxiv_2012_01005.HorizontalInfinite`,
`Papers.arxiv_2012_01005.HorizontalAsymptotics`, and
`Papers.arxiv_2012_01005.CantorIterations`:

1. **Virtual load system for horizontal displacement**: unit leftward virtual horizontal load at
   end node $w \in \{1, \dots, 2^P\}$, orientation signs `horizontalOrientationSign`, base virtual
   moment `horizontalVirtualMomentBase`, virtual stresses `horizontalVirtualBendingMoment`,
   `horizontalVirtualAxialStress`, and `horizontalVirtualShearStress`, and total horizontal
   displacement `horizontalDisplacement` via the Principle of Virtual Work. On the left half
   ($1 \le w \le 2^{P-1}$), `horizontalOrientationSign P w i = barSign (loadedBarIndex P i w)`
   (`horizontalOrientationSign_eq_barSign`), corresponding to a unit leftward load. On the right
   half ($2^{P-1} < w \le 2^P$), by axial symmetry about the base vertical axis
   (`horizontalOrientationSign_mirror`, `horizontalDisplacement_mirror`),
   `horizontalOrientationSign P w i = -barSign (loadedBarIndex P i w)`, so
   `horizontalDisplacement T w` computes the symmetric outward (rightward on the right half)
   horizontal displacement magnitude matching the paper's left-half symmetry reduction in
   Section 4.1.
2. **Closed-form finite-level evaluations**: exact series and closed-form branch formulas for the
   bending (`horizontalBendingTerm_eq_sum` and branches $a \notin \{8, 16\}$, $a = 8$, $a = 16$),
   axial (`horizontalAxialTerm_eq_sum` and branches $u \ne 4$, $u = 4$), and shear
   (`horizontalShearTerm_eq_sum` and branches $v \ne 4$, $v = 4$) terms.
3. **Complete 12-case classification of finite-level horizontal displacements**: unified sum
   `horizontalDisplacement_eq_sum` and all 12 explicit branch equations across
   $(a \notin \{8, 16\} / a = 8 / a = 16) \times (u \ne 4 / u = 4) \times (v \ne 4 / v = 4)$
   (Eqs. (43)–(54) [TeX \label{eq:49}–\label{eq:60}]).

## Main declarations

- `horizontalOrientationSign`, `horizontalOrientationSign_mirror`,
  `horizontalOrientationSign_eq_barSign`, `horizontalVirtualMomentBase`,
  `horizontalVirtualBendingMoment`, `horizontalVirtualAxialStress`,
  `horizontalVirtualShearStress`, `horizontalDisplacement`, `horizontalDisplacement_mirror`
- `horizontalBendingTerm_eq_sum`, `horizontalBendingTerm_eq_of_ne`,
  `horizontalBendingTerm_eq_of_eq_eight`, `horizontalBendingTerm_eq_of_eq_sixteen`
- `horizontalAxialTerm_eq_sum`, `horizontalAxialTerm_eq_of_ne`, `horizontalAxialTerm_eq_of_eq`
- `horizontalShearTerm_eq_sum`, `horizontalShearTerm_eq_of_ne`, `horizontalShearTerm_eq_of_eq`
- `horizontalDisplacement_eq_sum` and the 12 branch theorems

## Source correspondence

- `horizontal.tex` (Sections 4.1–4.2, Eqs. (30)–(54)
  [TeX \label{eq:34}–\label{eq:60}]).

## Formalization Notes

In `horizontal.tex`:
- **Eq. (37b) [TeX \label{eq:43b}]** (`a = 8` bending term): the first term prints `1 - 1/16^P`
  instead of `1 - (1/2)^P`, and the fourth term prints `- 1 / 2^{P+2} C_{P,1}` instead of `+`.
  Both typos are absent from Eqs. (47)–(50) [TeX \label{eq:53}–\label{eq:56}] and are repaired in
  `horizontalBendingTerm_eq_of_eq_eight`.
- **Eq. (40b) [TeX \label{eq:46b}]** (`u = 4` axial term): drops `- P` inside
  `2 C_{P,1}(\sigma(z^*(w))) - P`; repaired in `horizontalAxialTerm_eq_of_eq`.
- **Eqs. (43), (45), (46), (47), (48), (50), (51), (54) [TeX \label{eq:49}, \label{eq:60}]**:
  Eq. (46) [TeX \label{eq:52}] prints `+ P / (4 E A)` instead of `- P / (4 E A)`; Eqs. (43),
  (45), (47), (51) [TeX \label{eq:49}, \label{eq:57}] print
  `+ 2 / (G A^* v) C_{P, v/4}` instead of `-`; Eqs. (48), (50), (54) [TeX \label{eq:54},
  \label{eq:60}] print `+ 1 / (2 G A^*) C_{P, 1}` instead of `-`. All 12 branch
  theorems formalize the exact PVW sums.
- **Eq. (56b) [TeX \label{eq:62b}]** (`a = 4u, A = 6I/(5L^2)`): at the boundary `a = 16, v < 4`,
  the displacement diverges at non-dyadic points such as `x = 1/3`
  (`not_convergent_horizontalDisplacement_cancel_au_third_of_ge_sixteen`), whereas at `w = 1`
  (`z_P^*(1) = 0`) it converges to `(2 c s L)/(G A^*(4 - v)) - (c s L^3)/(2 E I)`
  (`tendsto_horizontalDisplacement_cancel_au_at_one_of_eq_sixteen`), while diverging at `w = 1` for
  `a > 16` (`not_convergent_horizontalDisplacement_cancel_au_at_one_of_gt_sixteen`).
- **Eq. (57c) [TeX \label{eq:63c}]** (`u = v, E A u = G A^* v, a \ge 16`): diverges at `w = 1`, at
  `x = 1/3`, and for every fixed `w \ge 1` when `a = 16`, though for `a = 26 + 2\sqrt{105}` at
  fixed `w = 2` the leading exponential terms cancel and the sequence converges
  (`tendsto_horizontalDisplacement_cancel_uv_at_two_root`).
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2012_01005

/-! ### Section 1: Virtual Load System for Horizontal Displacements -/

section VirtualLoadSystem

/-- Orientation sign $1 - 2\rho_i(\sigma(z^*(w))) \in \{-1, +1\}$ of the level-$i$ loaded bar
at end node $w \in \{1, \dots, 2^P\}$. On the left half ($1 \le w \le 2^{P-1}$),
`horizontalOrientationSign P w i = barSign (loadedBarIndex P i w)`, corresponding to a unit
leftward virtual horizontal load at end node $w$. On the right half ($2^{P-1} < w \le 2^P$), by
axial symmetry about the base vertical axis (`horizontalOrientationSign_mirror`),
`horizontalOrientationSign P w i = -barSign (loadedBarIndex P i w)`, matching the paper's
left-half symmetry reduction in Section 4.1. -/
noncomputable def horizontalOrientationSign (P w i : ℕ) : ℝ :=
  1 - 2 * Real.dyadicDigit (sawtooth (horizontalNodeCoord P w)) i

/-- Definitional unfolding of `horizontalOrientationSign`. -/
theorem horizontalOrientationSign_def (P w i : ℕ) :
    horizontalOrientationSign P w i =
      1 - 2 * Real.dyadicDigit (sawtooth (horizontalNodeCoord P w)) i := rfl

/-- Every orientation sign `horizontalOrientationSign P w i` lies in `{-1, 1}`. -/
theorem horizontalOrientationSign_mem (P w i : ℕ) :
    horizontalOrientationSign P w i = 1 ∨ horizontalOrientationSign P w i = -1 := by
  rw [horizontalOrientationSign_def]
  rcases Real.dyadicDigit_mem_zero_one (sawtooth (horizontalNodeCoord P w)) i with h | h <;>
    rw [h] <;> [left; right] <;> norm_num

/-- The square of `horizontalOrientationSign P w i` is `1`. -/
@[simp]
theorem horizontalOrientationSign_sq (P w i : ℕ) : horizontalOrientationSign P w i ^ 2 = 1 := by
  rcases horizontalOrientationSign_mem P w i with h | h <;> rw [h] <;> norm_num

/-- The absolute value of `horizontalOrientationSign P w i` is `1`. -/
@[simp]
theorem abs_horizontalOrientationSign (P w i : ℕ) : |horizontalOrientationSign P w i| = 1 := by
  rcases horizontalOrientationSign_mem P w i with h | h <;> rw [h] <;> norm_num

private lemma horizontalNodeCoord_mirror {P w : ℕ} (hP : 1 ≤ P) (hwP : w ≤ 2 ^ P) :
    horizontalNodeCoord P (2 ^ P + 1 - w) = 1 - horizontalNodeCoord P w := by
  rw [horizontalNodeCoord_def, horizontalNodeCoord_def]
  have hsub_ne : (2 : ℝ) ^ P - 1 ≠ 0 :=
    (sub_pos.mpr (one_lt_pow₀ one_lt_two (by omega))).ne'
  have hle : w ≤ 2 ^ P + 1 := by omega
  push_cast [Nat.cast_sub hle]
  field_simp [hsub_ne]; ring

private lemma sawtooth_one_sub {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    sawtooth (1 - x) = sawtooth x := by
  rcases le_total x (1 / 2) with hx_le | hx_ge
  · have h1 : 1 - x ∈ Set.Icc ((1 : ℝ) / 2) 1 := ⟨by linarith, by linarith [hx.1]⟩
    rw [sawtooth_def, sawtooth_def, Real.distToNat_eq_of_mem_Icc_half_one h1,
      Real.distToNat_eq_of_mem_Icc_zero_half ⟨hx.1, hx_le⟩]
    ring
  · have h1 : 1 - x ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hx.2], by linarith⟩
    rw [sawtooth_def, sawtooth_def, Real.distToNat_eq_of_mem_Icc_zero_half h1,
      Real.distToNat_eq_of_mem_Icc_half_one ⟨hx_ge, hx.2⟩]

/-- Axial mirror symmetry of `horizontalOrientationSign`: reflecting end node $w$ to
$2^P + 1 - w$ leaves `horizontalOrientationSign P w i` invariant. -/
theorem horizontalOrientationSign_mirror {P w i : ℕ} (hP : 1 ≤ P) (hw1 : 1 ≤ w)
    (hwP : w ≤ 2 ^ P) :
    horizontalOrientationSign P (2 ^ P + 1 - w) i = horizontalOrientationSign P w i := by
  rw [horizontalOrientationSign_def, horizontalOrientationSign_def,
    horizontalNodeCoord_mirror hP hwP,
    sawtooth_one_sub (horizontalNodeCoord_mem_Icc hP hw1 hwP)]

private def leftNodeDigits (P w m : ℕ) : Fin 2 :=
  if ((w - 1) / 2 ^ (P - 1 - m % P)) % 2 = 1 then 1 else 0

private lemma leftNodeDigits_val (P w m : ℕ) :
    ((leftNodeDigits P w m : Fin 2) : ℕ) = ((w - 1) / 2 ^ (P - 1 - m % P)) % 2 := by
  rw [leftNodeDigits]
  split_ifs with h
  · simp [h]
  · have hlt : ((w - 1) / 2 ^ (P - 1 - m % P)) % 2 < 2 := Nat.mod_lt _ (by decide)
    simp; omega

private lemma periodic_leftNodeDigits (P w : ℕ) :
    Function.Periodic (leftNodeDigits P w) P := fun m ↦ by
  simp [leftNodeDigits, Nat.add_mod_right]

private lemma isProperDigits_leftNodeDigits {P w : ℕ} (hP : 1 ≤ P) (hw : w ≤ 2 ^ (P - 1)) :
    Real.IsProperDigits (leftNodeDigits P w) := by
  rw [Real.isProperDigits_iff]
  intro N
  refine ⟨(N + 1) * P, Nat.le_trans (Nat.le_succ N) (Nat.le_mul_of_pos_right (N + 1) hP), ?_⟩
  rw [leftNodeDigits_val, Nat.mul_mod_left, Nat.sub_zero]
  have hlt : w - 1 < 2 ^ (P - 1) := by
    have hpow : 1 ≤ 2 ^ (P - 1) := Nat.one_le_two_pow
    omega
  rw [Nat.div_eq_of_lt hlt]
  decide

private lemma sum_range_binary_digits :
    ∀ (P n : ℕ), n < 2 ^ P →
      ∑ j ∈ Finset.range P, ((n / 2 ^ (P - 1 - j)) % 2) * 2 ^ (P - 1 - j) = n
  | 0, n, hn => by
    have : n = 0 := by simp at hn; omega
    subst this; simp
  | P + 1, n, hn => by
    rw [Finset.sum_range_succ]
    have hlast : (P + 1) - 1 - P = 0 := by omega
    rw [hlast, pow_zero, Nat.div_one, mul_one]
    have hsum :
        ∑ j ∈ Finset.range P, ((n / 2 ^ ((P + 1) - 1 - j)) % 2) * 2 ^ ((P + 1) - 1 - j) =
          (∑ j ∈ Finset.range P, (((n / 2) / 2 ^ (P - 1 - j)) % 2) * 2 ^ (P - 1 - j)) * 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjP : j < P := Finset.mem_range.mp hj
      have hexp : (P + 1) - 1 - j = (P - 1 - j) + 1 := by omega
      rw [hexp, pow_succ', Nat.div_div_eq_div_mul]; ring
    have hn2 : n / 2 < 2 ^ P := by
      rw [pow_succ'] at hn
      omega
    rw [hsum, sum_range_binary_digits P (n / 2) hn2]
    have hmod := Nat.div_add_mod n 2
    omega

private lemma ofDigits_leftNodeDigits {P w : ℕ} (hP : 1 ≤ P) (hw1 : 1 ≤ w)
    (hwP : w ≤ 2 ^ P) :
    Real.ofDigits (leftNodeDigits P w) = horizontalNodeCoord P w := by
  rw [Real.ofDigits_eq_div_of_periodic one_lt_two hP (periodic_leftNodeDigits P w),
    horizontalNodeCoord_def]
  have hcast :
      ∑ j ∈ Finset.range P,
          ((leftNodeDigits P w j : Fin 2) : ℝ) * ((2 : ℕ) : ℝ) ^ (P - 1 - j) =
        ((∑ j ∈ Finset.range P, ((w - 1) / 2 ^ (P - 1 - j)) % 2 * 2 ^ (P - 1 - j) : ℕ) : ℝ) := by
    push_cast
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [leftNodeDigits_val, Nat.mod_eq_of_lt (Finset.mem_range.mp hj)]
  rw [hcast, sum_range_binary_digits P (w - 1) (by omega), Nat.cast_sub hw1, Nat.cast_one]
  norm_num

private lemma horizontalOrientationSign_eq_barSign_left {P w i : ℕ} (hi1 : 1 ≤ i) (hiP : i ≤ P)
    (hw1 : 1 ≤ w) (hw_left : w ≤ 2 ^ (P - 1)) :
    horizontalOrientationSign P w i = barSign (loadedBarIndex P i w) := by
  have hP : 1 ≤ P := hi1.trans hiP
  have hwP : w ≤ 2 ^ P := hw_left.trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le P 1))
  have hprop := isProperDigits_leftNodeDigits hP hw_left
  have hof := ofDigits_leftNodeDigits hP hw1 hwP
  have hmem_Ico : horizontalNodeCoord P w ∈ Set.Ico (0 : ℝ) 1 := by
    rw [← hof]; exact hprop.ofDigits_mem_Ico one_lt_two
  have hle_half : horizontalNodeCoord P w ≤ 1 / 2 := by
    rw [horizontalNodeCoord_def]
    have hsub_pos : (0 : ℝ) < (2 : ℝ) ^ P - 1 := sub_pos.mpr (one_lt_pow₀ one_lt_two (by omega))
    rw [div_le_div_iff₀ hsub_pos zero_lt_two, one_mul]
    have h2P : 2 ^ P = 2 * 2 ^ (P - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hP, pow_succ']
    have hnat : 2 * (w - 1) ≤ 2 ^ P - 1 := by omega
    have h1le : 1 ≤ 2 ^ P := Nat.one_le_two_pow
    have hcast : ((2 * (w - 1) : ℕ) : ℝ) ≤ ((2 ^ P - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    push_cast [Nat.cast_sub hw1, Nat.cast_sub h1le] at hcast
    linarith
  have hsaw : sawtooth (horizontalNodeCoord P w) = Real.ofDigits (leftNodeDigits P w) := by
    rw [sawtooth_def, Real.distToNat_eq_of_mem_Icc_zero_half ⟨hmem_Ico.1, hle_half⟩, hof]
  have hdig :
      Real.dyadicDigit (sawtooth (horizontalNodeCoord P w)) i =
        (leftNodeDigits P w (i - 1) : ℝ) := by
    have hi_eq : i = (i - 1) + 1 := (Nat.sub_add_cancel hi1).symm
    rw [hsaw]
    conv_lhs => rw [hi_eq]
    rw [Real.dyadicDigit_of_mem_Ico (hprop.ofDigits_mem_Ico one_lt_two),
      Real.digits_ofDigits_of_isProperDigits one_lt_two hprop]
  rw [horizontalOrientationSign_def, hdig, barSign_def, loadedBarIndex_def]
  have hmod_i : (i - 1) % P = i - 1 := Nat.mod_eq_of_lt (by omega)
  have hexp : P - 1 - (i - 1) = P - i := by omega
  have hq : ((leftNodeDigits P w (i - 1) : Fin 2) : ℕ) = ((w - 1) / 2 ^ (P - i)) % 2 := by
    rw [leftNodeDigits_val, hmod_i, hexp]
  rcases Nat.mod_two_eq_zero_or_one ((w - 1) / 2 ^ (P - i)) with h0 | h1
  · have hfin : leftNodeDigits P w (i - 1) = 0 := by ext; exact hq.trans h0
    have hbar : ((w - 1) / 2 ^ (P - i) + 1) % 2 = 1 := by omega
    rw [hfin, hbar]; norm_num
  · have hfin : leftNodeDigits P w (i - 1) = 1 := by ext; exact hq.trans h1
    have hbar : ((w - 1) / 2 ^ (P - i) + 1) % 2 ≠ 1 := by omega
    rw [hfin, ite_eq_right_iff.mpr (fun h ↦ absurd h hbar)]; norm_num

private lemma loadedBarIndex_mirror_add {P i w : ℕ} (hiP : i ≤ P)
    (hw1 : 1 ≤ w) (hwP : w ≤ 2 ^ P) :
    loadedBarIndex P i (2 ^ P + 1 - w) + loadedBarIndex P i w = 2 ^ i + 1 := by
  rw [loadedBarIndex_def, loadedBarIndex_def]
  set d := 2 ^ (P - i)
  have hd_pos : 0 < d := by positivity
  have h2P : 2 ^ P = 2 ^ i * d := by
    rw [← pow_add, Nat.add_sub_of_le hiP]
  set q := (w - 1) / d
  set r := (w - 1) % d
  have hqr : d * q + r = w - 1 := Nat.div_add_mod (w - 1) d
  have hr_lt : r < d := Nat.mod_lt (w - 1) hd_pos
  have hq_lt : q < 2 ^ i := by
    rw [Nat.div_lt_iff_lt_mul hd_pos, ← h2P]
    omega
  have h2i_pos : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have h2P_split : 2 ^ P - 1 = (2 ^ i - 1) * d + (d - 1) := by
    rw [h2P]
    conv_lhs => rw [← Nat.sub_add_cancel h2i_pos, Nat.add_mul, Nat.one_mul]
    omega
  have hq_mul : (2 ^ i - 1 - q) * d + q * d = (2 ^ i - 1) * d := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : q ≤ 2 ^ i - 1)]
  have hsum_nat : (2 ^ i - 1 - q) * d + (d - 1 - r) + (d * q + r) = 2 ^ P - 1 := by
    rw [h2P_split, Nat.mul_comm d q]
    omega
  have hw'_sub : 2 ^ P + 1 - w - 1 = (2 ^ i - 1 - q) * d + (d - 1 - r) := by omega
  have hdiv' : (2 ^ P + 1 - w - 1) / d = 2 ^ i - 1 - q := by
    rw [hw'_sub, Nat.add_comm, Nat.add_mul_div_right _ _ hd_pos,
      Nat.div_eq_of_lt (by omega : d - 1 - r < d), Nat.zero_add]
  rw [hdiv']
  change (2 ^ i - 1 - q + 1) + (q + 1) = 2 ^ i + 1
  omega

/-- Bridge between the dyadic orientation sign `horizontalOrientationSign P w i` and the tree
bar orientation `barSign (loadedBarIndex P i w)`: on the left half (`1 ≤ w ≤ 2 ^ (P - 1)`),
`horizontalOrientationSign P w i = barSign (loadedBarIndex P i w)` (unit leftward load); on the
right half (`2 ^ (P - 1) < w ≤ 2 ^ P`), `horizontalOrientationSign P w i = -barSign (...)`,
reflecting the symmetric unit rightward load under the left-half reduction of Section 4.1. -/
theorem horizontalOrientationSign_eq_barSign {P w i : ℕ} (hi1 : 1 ≤ i) (hiP : i ≤ P)
    (hw1 : 1 ≤ w) (hwP : w ≤ 2 ^ P) :
    horizontalOrientationSign P w i =
      if w ≤ 2 ^ (P - 1) then barSign (loadedBarIndex P i w)
      else -barSign (loadedBarIndex P i w) := by
  split_ifs with hw_left
  · exact horizontalOrientationSign_eq_barSign_left hi1 hiP hw1 hw_left
  · have hP : 1 ≤ P := hi1.trans hiP
    have h2P : 2 ^ P = 2 * 2 ^ (P - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hP, pow_succ']
    have hw1' : 1 ≤ 2 ^ P + 1 - w := by omega
    have hw_left' : 2 ^ P + 1 - w ≤ 2 ^ (P - 1) := by omega
    rw [← horizontalOrientationSign_mirror hP hw1 hwP,
      horizontalOrientationSign_eq_barSign_left hi1 hiP hw1' hw_left']
    have hadd := loadedBarIndex_mirror_add hiP hw1 hwP
    have h2i_even : 2 ^ i % 2 = 0 :=
      Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 (by omega))
    rw [barSign_def, barSign_def]
    split_ifs with h1 h2 <;> [omega; norm_num; norm_num; omega]

/-- Base virtual bending moment $H_{i, j_i^*} = s L ((1/2)^{i - 2} - (1/2)^{P - 1})$ at the
lower end of the level-$i$ loaded bar. -/
noncomputable def horizontalVirtualMomentBase (T : BinaryTreeTruss) (i : ℕ) : ℝ :=
  T.sinAngle * T.barLength * ((1 / 2 : ℝ) ^ ((i : ℤ) - 2) - (1 / 2 : ℝ) ^ ((T.levels : ℤ) - 1))

/-- Definitional unfolding of `horizontalVirtualMomentBase`. -/
theorem horizontalVirtualMomentBase_def (T : BinaryTreeTruss) (i : ℕ) :
    horizontalVirtualMomentBase T i =
      T.sinAngle * T.barLength *
        ((1 / 2 : ℝ) ^ ((i : ℤ) - 2) - (1 / 2 : ℝ) ^ ((T.levels : ℤ) - 1)) := rfl

/-- `horizontalVirtualMomentBase T i` coincides with `T.verticalLeverArm i w`. -/
theorem horizontalVirtualMomentBase_eq_verticalLeverArm (T : BinaryTreeTruss) (i w : ℕ) :
    horizontalVirtualMomentBase T i = T.verticalLeverArm i w := by
  rw [horizontalVirtualMomentBase_def, T.verticalLeverArm_def]
  simp_rw [one_div, inv_zpow, ← zpow_neg]
  rw [show -((i : ℤ) - 2) = 2 - (i : ℤ) by omega,
    show -((T.levels : ℤ) - 1) = 1 - (T.levels : ℤ) by omega]

/-- Geometric 2D coordinate characterization of `horizontalVirtualMomentBase T i` for $i \ge 1$. -/
theorem horizontalVirtualMomentBase_eq_nodePos_dist (T : BinaryTreeTruss) {i w : ℕ}
    (hi1 : 1 ≤ i) :
    horizontalVirtualMomentBase T i =
      (T.nodePos T.levels w).2 -
        (T.nodePos (i - 1) (loadedBarIndex T.levels (i - 1) w)).2 := by
  rw [horizontalVirtualMomentBase_eq_verticalLeverArm T i w, nodePos_vertical_dist T hi1]

/-- Virtual bending moment $M_{i, j}^V(x)$ along bar $j$ at level $i$ under the horizontal
virtual load at end node $w$ (Eq. (30) [TeX \label{eq:34}]). On the left half
($1 \le w \le 2^{P-1}$), `horizontalOrientationSign P w i = barSign (loadedBarIndex P i w)`
corresponds to a unit leftward virtual load; on the right half ($2^{P-1} < w \le 2^P$), axial
mirror symmetry (`horizontalOrientationSign_mirror`, `horizontalOrientationSign_eq_barSign`)
gives `-barSign (loadedBarIndex P i w)`, matching the paper's left-half symmetry reduction in
Section 4.1. -/
noncomputable def horizontalVirtualBendingMoment (T : BinaryTreeTruss) (w i j : ℕ) (x : ℝ) : ℝ :=
  if j = loadedBarIndex T.levels i w then
    (horizontalVirtualMomentBase T i - T.sinAngle * x) * horizontalOrientationSign T.levels w i
  else 0

/-- Definitional unfolding of `horizontalVirtualBendingMoment`. -/
theorem horizontalVirtualBendingMoment_def (T : BinaryTreeTruss) (w i j : ℕ) (x : ℝ) :
    horizontalVirtualBendingMoment T w i j x =
      if j = loadedBarIndex T.levels i w then
        (horizontalVirtualMomentBase T i - T.sinAngle * x) * horizontalOrientationSign T.levels w i
      else 0 := rfl

/-- Evaluation of `horizontalVirtualBendingMoment` on the loaded bar $j = j_i^*$. -/
@[simp, grind =]
theorem horizontalVirtualBendingMoment_loaded (T : BinaryTreeTruss) (w i : ℕ) (x : ℝ) :
    horizontalVirtualBendingMoment T w i (loadedBarIndex T.levels i w) x =
      (horizontalVirtualMomentBase T i - T.sinAngle * x) * horizontalOrientationSign T.levels w i :=
  by simp [horizontalVirtualBendingMoment_def]

/-- Vanishing of `horizontalVirtualBendingMoment` off the loaded bar $j \ne j_i^*$. -/
@[simp, grind =]
theorem horizontalVirtualBendingMoment_of_ne (T : BinaryTreeTruss) {w i j : ℕ}
    (hj : j ≠ loadedBarIndex T.levels i w) (x : ℝ) :
    horizontalVirtualBendingMoment T w i j x = 0 := by simp [horizontalVirtualBendingMoment_def, hj]

/-- Virtual axial stress $N_{i, j}^V = c(2\rho_i(\sigma(z^*(w))) - 1)$ on bar $j$ at level $i$
(Eq. (31) [TeX \label{eq:35}]). On the left half ($1 \le w \le 2^{P-1}$),
`horizontalOrientationSign P w i = barSign (loadedBarIndex P i w)` corresponds to a unit leftward
virtual load at $w$; on the right half ($2^{P-1} < w \le 2^P$), by axial mirror symmetry
(`horizontalOrientationSign_mirror`, `horizontalOrientationSign_eq_barSign`),
`horizontalOrientationSign P w i = -barSign (loadedBarIndex P i w)`, matching Section 4.1. -/
noncomputable def horizontalVirtualAxialStress (T : BinaryTreeTruss) (w i j : ℕ) : ℝ :=
  if j = loadedBarIndex T.levels i w then
    T.cosAngle * (-horizontalOrientationSign T.levels w i)
  else 0

/-- Definitional unfolding of `horizontalVirtualAxialStress`. -/
theorem horizontalVirtualAxialStress_def (T : BinaryTreeTruss) (w i j : ℕ) :
    horizontalVirtualAxialStress T w i j =
      if j = loadedBarIndex T.levels i w then T.cosAngle * (-horizontalOrientationSign T.levels w i)
      else 0 := rfl

/-- Evaluation of `horizontalVirtualAxialStress` on the loaded bar $j = j_i^*$. -/
@[simp, grind =]
theorem horizontalVirtualAxialStress_loaded (T : BinaryTreeTruss) (w i : ℕ) :
    horizontalVirtualAxialStress T w i (loadedBarIndex T.levels i w) =
      T.cosAngle * (-horizontalOrientationSign T.levels w i) := by
  simp [horizontalVirtualAxialStress_def]

/-- Vanishing of `horizontalVirtualAxialStress` off the loaded bar $j \ne j_i^*$. -/
@[simp, grind =]
theorem horizontalVirtualAxialStress_of_ne (T : BinaryTreeTruss) {w i j : ℕ}
    (hj : j ≠ loadedBarIndex T.levels i w) :
    horizontalVirtualAxialStress T w i j = 0 := by simp [horizontalVirtualAxialStress_def, hj]

/-- Virtual shear stress $T_{i, j}^V = s(1 - 2\rho_i(\sigma(z^*(w))))$ on bar $j$ at level $i$
(Eq. (32) [TeX \label{eq:36}]). On the left half ($1 \le w \le 2^{P-1}$),
`horizontalOrientationSign P w i = barSign (loadedBarIndex P i w)` corresponds to a unit leftward
virtual load at $w$; on the right half ($2^{P-1} < w \le 2^P$), by axial mirror symmetry
(`horizontalOrientationSign_mirror`, `horizontalOrientationSign_eq_barSign`),
`horizontalOrientationSign P w i = -barSign (loadedBarIndex P i w)`, matching Section 4.1. -/
noncomputable def horizontalVirtualShearStress (T : BinaryTreeTruss) (w i j : ℕ) : ℝ :=
  if j = loadedBarIndex T.levels i w then T.sinAngle * horizontalOrientationSign T.levels w i else 0

/-- Definitional unfolding of `horizontalVirtualShearStress`. -/
theorem horizontalVirtualShearStress_def (T : BinaryTreeTruss) (w i j : ℕ) :
    horizontalVirtualShearStress T w i j =
      if j = loadedBarIndex T.levels i w then T.sinAngle * horizontalOrientationSign T.levels w i
      else 0 := rfl

/-- Evaluation of `horizontalVirtualShearStress` on the loaded bar $j = j_i^*$. -/
@[simp, grind =]
theorem horizontalVirtualShearStress_loaded (T : BinaryTreeTruss) (w i : ℕ) :
    horizontalVirtualShearStress T w i (loadedBarIndex T.levels i w) =
      T.sinAngle * horizontalOrientationSign T.levels w i := by
  simp [horizontalVirtualShearStress_def]

/-- Vanishing of `horizontalVirtualShearStress` off the loaded bar $j \ne j_i^*$. -/
@[simp, grind =]
theorem horizontalVirtualShearStress_of_ne (T : BinaryTreeTruss) {w i j : ℕ}
    (hj : j ≠ loadedBarIndex T.levels i w) :
    horizontalVirtualShearStress T w i j = 0 := by simp [horizontalVirtualShearStress_def, hj]

/-- Bending virtual work contribution to horizontal displacement at end node $w$. -/
noncomputable def horizontalBendingTerm (T : BinaryTreeTruss) (w : ℕ) : ℝ :=
  T.pvwBendingTerm (horizontalVirtualBendingMoment T w) T.realBendingMoment

/-- Definitional unfolding of `horizontalBendingTerm`. -/
theorem horizontalBendingTerm_def (T : BinaryTreeTruss) (w : ℕ) :
    horizontalBendingTerm T w =
      T.pvwBendingTerm (horizontalVirtualBendingMoment T w) T.realBendingMoment := rfl

/-- Axial virtual work contribution to horizontal displacement at end node $w$. -/
noncomputable def horizontalAxialTerm (T : BinaryTreeTruss) (w : ℕ) : ℝ :=
  T.pvwAxialTerm (horizontalVirtualAxialStress T w) T.realAxialStress

/-- Definitional unfolding of `horizontalAxialTerm`. -/
theorem horizontalAxialTerm_def (T : BinaryTreeTruss) (w : ℕ) :
    horizontalAxialTerm T w =
      T.pvwAxialTerm (horizontalVirtualAxialStress T w) T.realAxialStress := rfl

/-- Shear virtual work contribution to horizontal displacement at end node $w$. -/
noncomputable def horizontalShearTerm (T : BinaryTreeTruss) (w : ℕ) : ℝ :=
  T.pvwShearTerm (horizontalVirtualShearStress T w) T.realShearStress

/-- Definitional unfolding of `horizontalShearTerm`. -/
theorem horizontalShearTerm_def (T : BinaryTreeTruss) (w : ℕ) :
    horizontalShearTerm T w =
      T.pvwShearTerm (horizontalVirtualShearStress T w) T.realShearStress := rfl

/-- Total horizontal displacement magnitude $H\delta_{P, w}^R$ of end node $w$ via PVW. On the
left half ($1 \le w \le 2^{P-1}$),
`horizontalOrientationSign P w i = barSign (loadedBarIndex P i w)`
(`horizontalOrientationSign_eq_barSign`), so `horizontalDisplacement T w` computes the leftward
horizontal displacement under a unit leftward virtual load at $w$. On the right half
($2^{P-1} < w \le 2^P$), by axial symmetry about the base vertical axis
(`horizontalDisplacement_mirror`, `horizontalOrientationSign_mirror`),
`horizontalOrientationSign P w i = -barSign (loadedBarIndex P i w)`, so
`horizontalDisplacement T w` computes the symmetric outward (rightward on the right half)
horizontal displacement magnitude matching the paper's left-half symmetry reduction in
Section 4.1. -/
noncomputable def horizontalDisplacement (T : BinaryTreeTruss) (w : ℕ) : ℝ :=
  T.pvwTotal (horizontalVirtualBendingMoment T w) T.realBendingMoment
    (horizontalVirtualAxialStress T w) T.realAxialStress
    (horizontalVirtualShearStress T w) T.realShearStress

/-- Definitional unfolding of `horizontalDisplacement`. -/
theorem horizontalDisplacement_def (T : BinaryTreeTruss) (w : ℕ) :
    horizontalDisplacement T w =
      T.pvwTotal (horizontalVirtualBendingMoment T w) T.realBendingMoment
        (horizontalVirtualAxialStress T w) T.realAxialStress
        (horizontalVirtualShearStress T w) T.realShearStress := rfl

/-- Decomposition of `horizontalDisplacement` into bending, axial, and shear terms. -/
theorem horizontalDisplacement_eq_add (T : BinaryTreeTruss) (w : ℕ) :
    horizontalDisplacement T w =
      horizontalBendingTerm T w + horizontalAxialTerm T w + horizontalShearTerm T w := rfl

/-- Equivalence of `horizontalDisplacement` with the full integral Principle of Virtual Work. -/
theorem horizontalDisplacement_eq_pvwTotalIntegral (T : BinaryTreeTruss) (w : ℕ) :
    horizontalDisplacement T w =
      T.pvwTotalIntegral (horizontalVirtualBendingMoment T w) T.realBendingMoment
        (fun i j _ ↦ horizontalVirtualAxialStress T w i j) (fun i j _ ↦ T.realAxialStress i j)
        (fun i j _ ↦ horizontalVirtualShearStress T w i j)
        (fun i j _ ↦ T.realShearStress i j) :=
  (T.pvwTotalIntegral_eq_pvwTotal _ _ _ _ _ _).symm

/-- Mirror symmetry of finite-level horizontal displacement magnitudes across the base vertical
symmetry axis: reflecting end node $w$ to $2^P + 1 - w$ preserves `horizontalDisplacement T w`
(outward leftward on the left half $1 \le w \le 2^{P-1}$, outward rightward on the right half
$2^{P-1} < w \le 2^P$). -/
theorem horizontalDisplacement_mirror (T : BinaryTreeTruss) [hT : IsPhysicalTruss T]
    {w : ℕ} (hw1 : 1 ≤ w) (hwP : w ≤ 2 ^ T.levels) :
    horizontalDisplacement T (2 ^ T.levels + 1 - w) = horizontalDisplacement T w := by
  have hw1' : 1 ≤ 2 ^ T.levels + 1 - w := by omega
  have hwP' : 2 ^ T.levels + 1 - w ≤ 2 ^ T.levels := by omega
  have hsign : ∀ i,
      horizontalOrientationSign T.levels (2 ^ T.levels + 1 - w) i =
        horizontalOrientationSign T.levels w i :=
    fun i ↦ horizontalOrientationSign_mirror hT.levels_pos hw1 hwP
  have hbend :
      horizontalBendingTerm T (2 ^ T.levels + 1 - w) = horizontalBendingTerm T w := by
    simp only [horizontalBendingTerm_def, T.pvwBendingTerm_def]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiP : i ≤ T.levels := (Finset.mem_Icc.mp hi).2
    rw [Finset.sum_eq_single (loadedBarIndex T.levels i (2 ^ T.levels + 1 - w))
      (fun j _ hj ↦ by simp [horizontalVirtualBendingMoment_of_ne T hj])
      (fun h ↦ absurd (loadedBarIndex_mem_Icc hiP hw1' hwP') h)]
    rw [Finset.sum_eq_single (loadedBarIndex T.levels i w)
      (fun j _ hj ↦ by simp [horizontalVirtualBendingMoment_of_ne T hj])
      (fun h ↦ absurd (loadedBarIndex_mem_Icc hiP hw1 hwP) h)]
    simp_rw [horizontalVirtualBendingMoment_loaded, T.realBendingMoment_def, hsign]
  have haxial :
      horizontalAxialTerm T (2 ^ T.levels + 1 - w) = horizontalAxialTerm T w := by
    simp only [horizontalAxialTerm_def, T.pvwAxialTerm_def]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiP : i ≤ T.levels := (Finset.mem_Icc.mp hi).2
    rw [Finset.sum_eq_single (loadedBarIndex T.levels i (2 ^ T.levels + 1 - w))
      (fun j _ hj ↦ by simp [horizontalVirtualAxialStress_of_ne T hj])
      (fun h ↦ absurd (loadedBarIndex_mem_Icc hiP hw1' hwP') h)]
    rw [Finset.sum_eq_single (loadedBarIndex T.levels i w)
      (fun j _ hj ↦ by simp [horizontalVirtualAxialStress_of_ne T hj])
      (fun h ↦ absurd (loadedBarIndex_mem_Icc hiP hw1 hwP) h)]
    simp_rw [horizontalVirtualAxialStress_loaded, T.realAxialStress_def, hsign]
  have hshear :
      horizontalShearTerm T (2 ^ T.levels + 1 - w) = horizontalShearTerm T w := by
    simp only [horizontalShearTerm_def, T.pvwShearTerm_def]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiP : i ≤ T.levels := (Finset.mem_Icc.mp hi).2
    rw [Finset.sum_eq_single (loadedBarIndex T.levels i (2 ^ T.levels + 1 - w))
      (fun j _ hj ↦ by simp [horizontalVirtualShearStress_of_ne T hj])
      (fun h ↦ absurd (loadedBarIndex_mem_Icc hiP hw1' hwP') h)]
    rw [Finset.sum_eq_single (loadedBarIndex T.levels i w)
      (fun j _ hj ↦ by simp [horizontalVirtualShearStress_of_ne T hj])
      (fun h ↦ absurd (loadedBarIndex_mem_Icc hiP hw1 hwP) h)]
    simp_rw [horizontalVirtualShearStress_loaded, T.realShearStress_def, hsign]
  rw [horizontalDisplacement_eq_add, horizontalDisplacement_eq_add, hbend, haxial, hshear]

end VirtualLoadSystem

/-! ### Section 2: Closed-Form Bending, Axial, and Shear Terms -/

section FiniteComponentTerms

private lemma sum_Icc_one_eq_range (P : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.Icc 1 P, f i = ∑ n ∈ Finset.range P, f (n + 1) :=
  Finset.sum_bij (fun i _ ↦ i - 1)
    (fun _ hi ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; omega))
    (fun _ hi₁ _ hi₂ h ↦ by rw [Finset.mem_Icc] at hi₁ hi₂; omega)
    (fun n hn ↦ ⟨n + 1, Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp hn⟩,
      Nat.add_sub_cancel n 1⟩)
    (fun _ hi ↦ by rw [Finset.mem_Icc] at hi; rw [Nat.sub_add_cancel hi.1])

private lemma sum_Icc_one_pow {r : ℝ} (hr : r ≠ 1) (P : ℕ) :
    ∑ i ∈ Finset.Icc 1 P, r ^ i = r * (1 - r ^ P) / (1 - r) := by
  rw [sum_Icc_one_eq_range]; simp_rw [pow_succ', ← Finset.mul_sum, geom_sum_eq hr]
  have hne : 1 - r ≠ 0 := sub_ne_zero.mpr hr.symm
  field_simp [hne]; ring

private lemma sum_Icc_one_dyadicDigit (P : ℕ) (t x : ℝ) :
    ∑ i ∈ Finset.Icc 1 P, Real.dyadicDigit x i * t ^ i = Real.dyadicPowerSeriesPartial P t x := by
  rw [sum_Icc_one_eq_range, Real.dyadicPowerSeriesPartial_def]

private lemma integral_linear_mul_sub (H s L : ℝ) :
    ∫ x in (0 : ℝ)..L, (H - s * x) * (L - x) = H * L ^ 2 / 2 - s * L ^ 3 / 6 := by
  let F : ℝ → ℝ := fun x ↦ H * L * x - ((H + s * L) / 2) * x ^ 2 + (s / 3) * x ^ 3
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) L, HasDerivAt F ((H - s * x) * (L - x)) x := fun x _ ↦ by
    convert ((hasDerivAt_id x).const_mul (H * L)).sub
      ((hasDerivAt_pow 2 x).const_mul ((H + s * L) / 2)) |>.add
      ((hasDerivAt_pow 3 x).const_mul (s / 3)) using 1
    · ext y; dsimp [F]
    · norm_num; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 L)]
  dsimp [F]; ring

private lemma zpow_two_sub_eq_inv_two_pow (i : ℕ) :
    (1 / 2 : ℝ) ^ ((i : ℤ) - 2) = 4 / (2 : ℝ) ^ i := by
  have hne : (2 : ℝ) ^ i ≠ 0 := by positivity
  rw [one_div, inv_zpow, ← zpow_neg, show -((i : ℤ) - 2) = 2 - (i : ℤ) by omega,
    zpow_sub₀ two_ne_zero, zpow_natCast]
  field_simp [hne]; norm_num

private lemma inv_two_pow_sub_one_eq {P : ℕ} (hP : 1 ≤ P) :
    (1 / 2 : ℝ) ^ ((P : ℤ) - 1) = 1 / (2 : ℝ) ^ (P - 1) := by
  rw [one_div, inv_zpow, ← zpow_neg, show -((P : ℤ) - 1) = -((P - 1 : ℕ) : ℤ) by omega,
    zpow_neg, zpow_natCast, one_div]

private lemma zpow_one_sub_eq_inv_pow {r : ℝ} (hr : r ≠ 0) (i : ℕ) :
    r ^ (1 - (i : ℤ)) = r / r ^ i := by
  rw [zpow_sub₀ hr, zpow_one, zpow_natCast]

private lemma zpow_neg_natCast_eq (i : ℕ) : (2 : ℝ) ^ (-(i : ℤ)) = 1 / (2 : ℝ) ^ i := by
  rw [zpow_neg, zpow_natCast, one_div]

private lemma two_pow_levels_eq (T : BinaryTreeTruss) [hT : IsPhysicalTruss T] :
    (2 : ℝ) ^ T.levels = 2 * (2 : ℝ) ^ (T.levels - 1) := by
  have hnat : 2 ^ T.levels = 2 * 2 ^ (T.levels - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hT.levels_pos, pow_succ']
  exact_mod_cast hnat

private lemma horizontalBendingTerm_level_eq (T : BinaryTreeTruss) [hT : IsPhysicalTruss T]
    {i w : ℕ} (hi : i ∈ Finset.Icc 1 T.levels) (hw1 : 1 ≤ w) (hwP : w ≤ 2 ^ T.levels) :
    (∑ j ∈ Finset.Icc 1 (2 ^ i),
      ∫ x in (0 : ℝ)..(T.barLengthAt i),
        (horizontalVirtualBendingMoment T w i j x * T.realBendingMoment i j x) /
          (T.youngModulus * T.inertiaAt i)) =
    (4 * T.cosAngle * T.sinAngle * T.barLength ^ 3) /
      (T.youngModulus * T.inertia * T.inertiaRatio) *
      horizontalOrientationSign T.levels w i *
      ((5 / 3 : ℝ) * (T.inertiaRatio / 16) ^ i -
        (1 / (2 : ℝ) ^ T.levels) * (T.inertiaRatio / 8) ^ i) := by
  have hj_mem := loadedBarIndex_mem_Icc (Finset.mem_Icc.mp hi).2 hw1 hwP
  rw [Finset.sum_eq_single (loadedBarIndex T.levels i w)
    (fun j _ hj ↦ by simp [horizontalVirtualBendingMoment_of_ne T hj]) (fun h ↦ absurd hj_mem h)]
  simp_rw [horizontalVirtualBendingMoment_loaded, T.realBendingMoment_def, div_eq_mul_inv,
    intervalIntegral.integral_mul_const,
    show ∀ x : ℝ, (horizontalVirtualMomentBase T i - T.sinAngle * x) *
      horizontalOrientationSign T.levels w i *
      (T.cosAngle * (2 : ℝ) ^ (-(i : ℤ)) * (T.barLengthAt i - x)) =
      (horizontalOrientationSign T.levels w i * T.cosAngle * (2 : ℝ) ^ (-(i : ℤ))) *
        ((horizontalVirtualMomentBase T i - T.sinAngle * x) * (T.barLengthAt i - x))
      from fun _ ↦ by ring,
    intervalIntegral.integral_const_mul,
    integral_linear_mul_sub (horizontalVirtualMomentBase T i) T.sinAngle (T.barLengthAt i),
    horizontalVirtualMomentBase_def, T.barLengthAt_def, T.inertiaAt_def,
    zpow_two_sub_eq_inv_two_pow, inv_two_pow_sub_one_eq hT.levels_pos,
    zpow_one_sub_eq_inv_pow two_ne_zero,
    zpow_one_sub_eq_inv_pow (IsPhysicalTruss.inertiaRatio_pos T).ne', zpow_neg_natCast_eq]
  have ha : T.inertiaRatio ≠ 0 := (IsPhysicalTruss.inertiaRatio_pos T).ne'
  rw [show (T.inertiaRatio * 16⁻¹) ^ i = T.inertiaRatio ^ i / (2 : ℝ) ^ (i * 4) by
      rw [mul_pow, inv_pow, show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_mul, mul_comm 4 i,
        div_eq_mul_inv, mul_comm],
    show (T.inertiaRatio * 8⁻¹) ^ i = T.inertiaRatio ^ i / (2 : ℝ) ^ (i * 3) by
      rw [mul_pow, inv_pow, show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul, mul_comm 3 i,
        div_eq_mul_inv, mul_comm],
    two_pow_levels_eq T]
  field_simp [hT.youngModulus_pos.ne', hT.inertia_pos.ne', ha,
    (by positivity : (2 : ℝ) ^ i ≠ 0), (by positivity : (2 : ℝ) ^ (T.levels - 1) ≠ 0),
    pow_ne_zero i ha]
  simp only [← pow_mul]; ring

/-- Closed-form series representation of the horizontal bending virtual work term
(Eq. (36) [TeX \label{eq:42}]). -/
theorem horizontalBendingTerm_eq_sum (T : BinaryTreeTruss) [hT : IsPhysicalTruss T]
    {w : ℕ} (hw1 : 1 ≤ w) (hwP : w ≤ 2 ^ T.levels) :
    horizontalBendingTerm T w =
      (4 * T.cosAngle * T.sinAngle * T.barLength ^ 3) /
        (T.youngModulus * T.inertia * T.inertiaRatio) *
        ((5 / 3 : ℝ) * ∑ i ∈ Finset.Icc 1 T.levels, (T.inertiaRatio / 16) ^ i -
         (10 / 3 : ℝ) * ∑ i ∈ Finset.Icc 1 T.levels,
           Real.dyadicDigit (sawtooth (horizontalNodeCoord T.levels w)) i *
             (T.inertiaRatio / 16) ^ i -
         (1 / (2 : ℝ) ^ T.levels) * ∑ i ∈ Finset.Icc 1 T.levels, (T.inertiaRatio / 8) ^ i +
         (1 / (2 : ℝ) ^ (T.levels - 1)) * ∑ i ∈ Finset.Icc 1 T.levels,
           Real.dyadicDigit (sawtooth (horizontalNodeCoord T.levels w)) i *
             (T.inertiaRatio / 8) ^ i) := by
  change (∑ i ∈ Finset.Icc 1 T.levels, ∑ j ∈ Finset.Icc 1 (2 ^ i),
    ∫ x in (0 : ℝ)..(T.barLengthAt i),
      (horizontalVirtualBendingMoment T w i j x * T.realBendingMoment i j x) /
        (T.youngModulus * T.inertiaAt i)) = _
  rw [Finset.sum_congr rfl fun i hi ↦ horizontalBendingTerm_level_eq T hi hw1 hwP]
  simp_rw [horizontalOrientationSign_def]
  have h2P1 : (2 : ℝ) ^ (T.levels - 1) ≠ 0 := by positivity
  rw [Finset.sum_congr rfl (fun i _ ↦ show
      (4 * T.cosAngle * T.sinAngle * T.barLength ^ 3) /
        (T.youngModulus * T.inertia * T.inertiaRatio) *
        (1 - 2 * Real.dyadicDigit (sawtooth (horizontalNodeCoord T.levels w)) i) *
        ((5 / 3 : ℝ) * (T.inertiaRatio / 16) ^ i -
          (1 / (2 : ℝ) ^ T.levels) * (T.inertiaRatio / 8) ^ i) =
      (4 * T.cosAngle * T.sinAngle * T.barLength ^ 3) /
        (T.youngModulus * T.inertia * T.inertiaRatio) *
        ((5 / 3 : ℝ) * (T.inertiaRatio / 16) ^ i -
          (10 / 3 : ℝ) * (Real.dyadicDigit (sawtooth (horizontalNodeCoord T.levels w)) i *
            (T.inertiaRatio / 16) ^ i) -
          (1 / (2 : ℝ) ^ T.levels) * (T.inertiaRatio / 8) ^ i +
          (1 / (2 : ℝ) ^ (T.levels - 1)) * (Real.dyadicDigit
            (sawtooth (horizontalNodeCoord T.levels w)) i * (T.inertiaRatio / 8) ^ i))
      from by rw [two_pow_levels_eq T]; field_simp [h2P1]; ring), ← Finset.mul_sum]
  congr 1; simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- Closed-form horizontal bending virtual work term for $a \notin \{8, 16\}$
(Eq. (37a) [TeX \label{eq:43a}]). -/
theorem horizontalBendingTerm_eq_of_ne (T : BinaryTreeTruss) [hT : IsPhysicalTruss T]
    (ha8 : T.inertiaRatio ≠ 8) (ha16 : T.inertiaRatio ≠ 16)
    {w : ℕ} (hw1 : 1 ≤ w) (hwP : w ≤ 2 ^ T.levels) :
    horizontalBendingTerm T w =
      (4 * T.cosAngle * T.sinAngle * T.barLength ^ 3) / (T.youngModulus * T.inertia) *
        ((5 - 5 * (T.inertiaRatio / 16) ^ T.levels) / (48 - 3 * T.inertiaRatio) -
         (10 / (3 * T.inertiaRatio)) *
           Real.dyadicPowerSeriesPartial T.levels (T.inertiaRatio / 16)
             (sawtooth (horizontalNodeCoord T.levels w)) -
         ((1 / 2 : ℝ) ^ T.levels - (T.inertiaRatio / 16) ^ T.levels) / (8 - T.inertiaRatio) +
         (1 / ((2 : ℝ) ^ (T.levels - 1) * T.inertiaRatio)) *
           Real.dyadicPowerSeriesPartial T.levels (T.inertiaRatio / 8)
             (sawtooth (horizontalNodeCoord T.levels w))) := by
  rw [horizontalBendingTerm_eq_sum T hw1 hwP,
    sum_Icc_one_pow (show T.inertiaRatio / 16 ≠ 1 from fun h ↦ ha16 (by linarith)),
    sum_Icc_one_pow (show T.inertiaRatio / 8 ≠ 1 from fun h ↦ ha8 (by linarith)),
    sum_Icc_one_dyadicDigit, sum_Icc_one_dyadicDigit,
    show (T.inertiaRatio / 16) ^ T.levels = T.inertiaRatio ^ T.levels / ((2 : ℝ) ^ T.levels) ^ 4 by
      rw [div_pow, show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_mul, mul_comm 4 _, pow_mul],
    show (T.inertiaRatio / 8) ^ T.levels = T.inertiaRatio ^ T.levels / ((2 : ℝ) ^ T.levels) ^ 3 by
      rw [div_pow, show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul, mul_comm 3 _, pow_mul],
    one_div_pow, show 48 - 3 * T.inertiaRatio = 3 * (16 - T.inertiaRatio) by ring]
  field_simp [hT.youngModulus_pos.ne', hT.inertia_pos.ne',
    (IsPhysicalTruss.inertiaRatio_pos T).ne', sub_ne_zero.mpr ha8.symm,
    sub_ne_zero.mpr ha16.symm, (by positivity : (2 : ℝ) ^ T.levels ≠ 0),
    (by positivity : (2 : ℝ) ^ (T.levels - 1) ≠ 0)]

/-- Repaired closed-form horizontal bending virtual work term for $a = 8$
(Eq. (37b) [TeX \label{eq:43b}]). -/
theorem horizontalBendingTerm_eq_of_eq_eight (T : BinaryTreeTruss) [hT : IsPhysicalTruss T]
    (ha8 : T.inertiaRatio = 8) {w : ℕ} (hw1 : 1 ≤ w) (hwP : w ≤ 2 ^ T.levels) :
    horizontalBendingTerm T w =
      (4 * T.cosAngle * T.sinAngle * T.barLength ^ 3) / (T.youngModulus * T.inertia) *
        ((5 / 3 : ℝ) * ((1 - (1 / 2 : ℝ) ^ T.levels) / 8) -
         (5 / 12 : ℝ) * Real.dyadicPowerSeriesPartial T.levels (1 / 2)
           (sawtooth (horizontalNodeCoord T.levels w)) -
         (T.levels : ℝ) / (2 : ℝ) ^ (T.levels + 3) +
         (1 / (2 : ℝ) ^ (T.levels + 2)) * Real.dyadicPowerSeriesPartial T.levels 1
           (sawtooth (horizontalNodeCoord T.levels w))) := by
  rw [horizontalBendingTerm_eq_sum T hw1 hwP, ha8]; norm_num only
  rw [sum_Icc_one_pow (by norm_num : (1 / 2 : ℝ) ≠ 1), sum_Icc_one_dyadicDigit,
    sum_Icc_one_dyadicDigit]
  simp only [one_pow, Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul, mul_one]
  have hP := hT.levels_pos
  rw [show T.levels + 3 = (T.levels - 1) + 4 by omega,
    show T.levels + 2 = (T.levels - 1) + 3 by omega, pow_add, pow_add, one_div_pow]
  field_simp [hT.youngModulus_pos.ne', hT.inertia_pos.ne',
    (by positivity : (2 : ℝ) ^ (T.levels - 1) ≠ 0)]
  rw [two_pow_levels_eq T]; ring

/-- Closed-form horizontal bending virtual work term for $a = 16$
(Eq. (37c) [TeX \label{eq:43c}]). -/
theorem horizontalBendingTerm_eq_of_eq_sixteen (T : BinaryTreeTruss) [hT : IsPhysicalTruss T]
    (ha16 : T.inertiaRatio = 16) {w : ℕ} (hw1 : 1 ≤ w) (hwP : w ≤ 2 ^ T.levels) :
    horizontalBendingTerm T w =
      (4 * T.cosAngle * T.sinAngle * T.barLength ^ 3) / (T.youngModulus * T.inertia) *
        ((5 * (T.levels : ℝ)) / 48 -
         (5 / 24 : ℝ) * Real.dyadicPowerSeriesPartial T.levels 1
           (sawtooth (horizontalNodeCoord T.levels w)) +
         ((1 / 2 : ℝ) ^ T.levels - 1) / 8 +
         (1 / (2 : ℝ) ^ (T.levels + 3)) * Real.dyadicPowerSeriesPartial T.levels 2
           (sawtooth (horizontalNodeCoord T.levels w))) := by
  rw [horizontalBendingTerm_eq_sum T hw1 hwP, ha16]; norm_num only
  rw [sum_Icc_one_pow (by norm_num : (2 : ℝ) ≠ 1), sum_Icc_one_dyadicDigit,
    sum_Icc_one_dyadicDigit]
  simp only [one_pow, Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul, mul_one]
  have hP := hT.levels_pos
  rw [show T.levels + 3 = (T.levels - 1) + 4 by omega, pow_add, one_div_pow]
  field_simp [hT.youngModulus_pos.ne', hT.inertia_pos.ne',
    (by positivity : (2 : ℝ) ^ (T.levels - 1) ≠ 0)]
  rw [two_pow_levels_eq T]; ring

/-- Closed-form series representation of the horizontal axial virtual work term
(Eq. (39) [TeX \label{eq:45}]). -/
theorem horizontalAxialTerm_eq_sum (T : BinaryTreeTruss) [hT : IsPhysicalTruss T]
    {w : ℕ} (hw1 : 1 ≤ w) (hwP : w ≤ 2 ^ T.levels) :
    horizontalAxialTerm T w =
      (2 * T.cosAngle * T.sinAngle * T.barLength) / (T.youngModulus * T.area * T.areaRatio) *
        ∑ i ∈ Finset.Icc 1 T.levels,
          (2 * Real.dyadicDigit (sawtooth (horizontalNodeCoord T.levels w)) i - 1) *
            (T.areaRatio / 4) ^ i := by
  change (∑ i ∈ Finset.Icc 1 T.levels, ∑ j ∈ Finset.Icc 1 (2 ^ i),
    (horizontalVirtualAxialStress T w i j * T.realAxialStress i j * T.barLengthAt i) /
      (T.youngModulus * T.areaAt i)) = _
  have hu : T.areaRatio ≠ 0 := (IsPhysicalTruss.areaRatio_pos T).ne'
  rw [Finset.sum_congr rfl (fun i hi ↦ ?_), ← Finset.mul_sum]
  have hj_mem := loadedBarIndex_mem_Icc (Finset.mem_Icc.mp hi).2 hw1 hwP
  rw [Finset.sum_eq_single (loadedBarIndex T.levels i w)
    (fun j _ hj ↦ by simp [horizontalVirtualAxialStress_of_ne T hj]) (fun h ↦ absurd hj_mem h),
    horizontalVirtualAxialStress_loaded, horizontalOrientationSign_def, T.realAxialStress_def,
    T.barLengthAt_def, T.areaAt_def, zpow_one_sub_eq_inv_pow two_ne_zero,
    zpow_one_sub_eq_inv_pow hu, zpow_neg_natCast_eq, div_pow,
    show (4 : ℝ) ^ i = ((2 : ℝ) ^ i) ^ 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 i, pow_mul]]
  field_simp [hT.youngModulus_pos.ne', hT.area_pos.ne', hu,
    (by positivity : (2 : ℝ) ^ i ≠ 0), pow_ne_zero i hu]; ring

/-- Closed-form horizontal axial virtual work term for $u \ne 4$
(Eq. (40a) [TeX \label{eq:46a}]). -/
theorem horizontalAxialTerm_eq_of_ne (T : BinaryTreeTruss) [hT : IsPhysicalTruss T]
    (hu4 : T.areaRatio ≠ 4) {w : ℕ} (hw1 : 1 ≤ w) (hwP : w ≤ 2 ^ T.levels) :
    horizontalAxialTerm T w =
      (2 * T.cosAngle * T.sinAngle * T.barLength) / (T.youngModulus * T.area * T.areaRatio) *
        (2 * Real.dyadicPowerSeriesPartial T.levels (T.areaRatio / 4)
           (sawtooth (horizontalNodeCoord T.levels w)) -
         (1 - (T.areaRatio / 4) ^ T.levels) / (4 / T.areaRatio - 1)) := by
  rw [horizontalAxialTerm_eq_sum T hw1 hwP]; congr 1
  simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, sum_Icc_one_dyadicDigit,
    sum_Icc_one_pow (show T.areaRatio / 4 ≠ 1 from fun h ↦ hu4 (by linarith)), one_mul]
  congr 1; field_simp [(IsPhysicalTruss.areaRatio_pos T).ne', sub_ne_zero.mpr hu4.symm]

/-- Repaired closed-form horizontal axial virtual work term for $u = 4$
(Eq. (40b) [TeX \label{eq:46b}]). -/
theorem horizontalAxialTerm_eq_of_eq (T : BinaryTreeTruss) [hT : IsPhysicalTruss T]
    (hu4 : T.areaRatio = 4) {w : ℕ} (hw1 : 1 ≤ w) (hwP : w ≤ 2 ^ T.levels) :
    horizontalAxialTerm T w =
      (T.cosAngle * T.sinAngle * T.barLength) / (2 * T.youngModulus * T.area) *
        (2 * Real.dyadicPowerSeriesPartial T.levels 1
           (sawtooth (horizontalNodeCoord T.levels w)) - (T.levels : ℝ)) := by
  rw [horizontalAxialTerm_eq_sum T hw1 hwP, hu4]; norm_num only
  simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum,
    sum_Icc_one_dyadicDigit, one_pow, Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right,
    nsmul_eq_mul, mul_one]
  ring

/-- Closed-form series representation of the horizontal shear virtual work term
(Eq. (41) [TeX \label{eq:47}]). -/
theorem horizontalShearTerm_eq_sum (T : BinaryTreeTruss) [hT : IsPhysicalTruss T]
    {w : ℕ} (hw1 : 1 ≤ w) (hwP : w ≤ 2 ^ T.levels) :
    horizontalShearTerm T w =
      (2 * T.cosAngle * T.sinAngle * T.barLength) /
        (T.shearModulus * T.shearArea * T.shearAreaRatio) *
        ∑ i ∈ Finset.Icc 1 T.levels,
          (1 - 2 * Real.dyadicDigit (sawtooth (horizontalNodeCoord T.levels w)) i) *
            (T.shearAreaRatio / 4) ^ i := by
  change (∑ i ∈ Finset.Icc 1 T.levels, ∑ j ∈ Finset.Icc 1 (2 ^ i),
    (horizontalVirtualShearStress T w i j * T.realShearStress i j * T.barLengthAt i) /
      (T.shearModulus * T.shearAreaAt i)) = _
  have hv : T.shearAreaRatio ≠ 0 := (IsPhysicalTruss.shearAreaRatio_pos T).ne'
  rw [Finset.sum_congr rfl (fun i hi ↦ ?_), ← Finset.mul_sum]
  have hj_mem := loadedBarIndex_mem_Icc (Finset.mem_Icc.mp hi).2 hw1 hwP
  rw [Finset.sum_eq_single (loadedBarIndex T.levels i w)
    (fun j _ hj ↦ by simp [horizontalVirtualShearStress_of_ne T hj]) (fun h ↦ absurd hj_mem h),
    horizontalVirtualShearStress_loaded, horizontalOrientationSign_def, T.realShearStress_def,
    T.barLengthAt_def, T.shearAreaAt_def, zpow_one_sub_eq_inv_pow two_ne_zero,
    zpow_one_sub_eq_inv_pow hv, zpow_neg_natCast_eq, div_pow,
    show (4 : ℝ) ^ i = ((2 : ℝ) ^ i) ^ 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 i, pow_mul]]
  field_simp [hT.shearModulus_pos.ne', hT.shearArea_pos.ne', hv,
    (by positivity : (2 : ℝ) ^ i ≠ 0), pow_ne_zero i hv]

/-- Closed-form horizontal shear virtual work term for $v \ne 4$
(Eq. (42a) [TeX \label{eq:48a}]). -/
theorem horizontalShearTerm_eq_of_ne (T : BinaryTreeTruss) [hT : IsPhysicalTruss T]
    (hv4 : T.shearAreaRatio ≠ 4) {w : ℕ} (hw1 : 1 ≤ w) (hwP : w ≤ 2 ^ T.levels) :
    horizontalShearTerm T w =
      (2 * T.cosAngle * T.sinAngle * T.barLength) /
        (T.shearModulus * T.shearArea * T.shearAreaRatio) *
        ((1 - (T.shearAreaRatio / 4) ^ T.levels) / (4 / T.shearAreaRatio - 1) -
         2 * Real.dyadicPowerSeriesPartial T.levels (T.shearAreaRatio / 4)
           (sawtooth (horizontalNodeCoord T.levels w))) := by
  rw [horizontalShearTerm_eq_sum T hw1 hwP]; congr 1
  simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum,
    sum_Icc_one_dyadicDigit,
    sum_Icc_one_pow (show T.shearAreaRatio / 4 ≠ 1 from fun h ↦ hv4 (by linarith))]
  congr 1; field_simp [(IsPhysicalTruss.shearAreaRatio_pos T).ne', sub_ne_zero.mpr hv4.symm]

/-- Closed-form horizontal shear virtual work term for $v = 4$
(Eq. (42b) [TeX \label{eq:48b}]). -/
theorem horizontalShearTerm_eq_of_eq (T : BinaryTreeTruss) [hT : IsPhysicalTruss T]
    (hv4 : T.shearAreaRatio = 4) {w : ℕ} (hw1 : 1 ≤ w) (hwP : w ≤ 2 ^ T.levels) :
    horizontalShearTerm T w =
      (T.cosAngle * T.sinAngle * T.barLength) / (2 * T.shearModulus * T.shearArea) *
        ((T.levels : ℝ) -
         2 * Real.dyadicPowerSeriesPartial T.levels 1
           (sawtooth (horizontalNodeCoord T.levels w))) := by
  rw [horizontalShearTerm_eq_sum T hw1 hwP, hv4]; norm_num only
  simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum,
    sum_Icc_one_dyadicDigit, one_pow, Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right,
    nsmul_eq_mul, mul_one]
  ring

end FiniteComponentTerms

/-! ### Section 3: Total Horizontal Displacements in the Finite Structure -/

section FiniteTotalDisplacements

/-- Unified series formula for total finite-level horizontal displacement
(Eq. (55) [TeX \label{eq:61}]). -/
theorem horizontalDisplacement_eq_sum (T : BinaryTreeTruss) [hT : IsPhysicalTruss T]
    {w : ℕ} (hw1 : 1 ≤ w) (hwP : w ≤ 2 ^ T.levels) :
    horizontalDisplacement T w =
      2 * T.cosAngle * T.sinAngle * T.barLength *
        ∑ i ∈ Finset.Icc 1 T.levels,
          horizontalOrientationSign T.levels w i *
            ((10 * T.barLength ^ 2) /
               (3 * T.youngModulus * T.inertia * T.inertiaRatio) *
               (T.inertiaRatio / 16) ^ i -
             T.barLength ^ 2 /
               ((2 : ℝ) ^ (T.levels - 1) * T.youngModulus * T.inertia * T.inertiaRatio) *
               (T.inertiaRatio / 8) ^ i -
             1 / (T.youngModulus * T.area * T.areaRatio) * (T.areaRatio / 4) ^ i +
             1 / (T.shearModulus * T.shearArea * T.shearAreaRatio) *
               (T.shearAreaRatio / 4) ^ i) := by
  rw [horizontalDisplacement_eq_add, horizontalBendingTerm_eq_sum T hw1 hwP,
    horizontalAxialTerm_eq_sum T hw1 hwP, horizontalShearTerm_eq_sum T hw1 hwP,
    mul_add, mul_sub, mul_sub]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [horizontalOrientationSign_def, two_pow_levels_eq T]
  field_simp [hT.youngModulus_pos.ne', hT.inertia_pos.ne', (IsPhysicalTruss.inertiaRatio_pos T).ne',
    hT.area_pos.ne', (IsPhysicalTruss.areaRatio_pos T).ne', hT.shearModulus_pos.ne',
    hT.shearArea_pos.ne', (IsPhysicalTruss.shearAreaRatio_pos T).ne',
    (by positivity : (2 : ℝ) ^ (T.levels - 1) ≠ 0)]; ring

private lemma horizontalBendingTerm_norm_ne (T : BinaryTreeTruss) [hT : IsPhysicalTruss T]
    (ha8 : T.inertiaRatio ≠ 8) (ha16 : T.inertiaRatio ≠ 16)
    {w : ℕ} (hw1 : 1 ≤ w) (hwP : w ≤ 2 ^ T.levels) :
    horizontalBendingTerm T w = (2 * T.cosAngle * T.sinAngle * T.barLength) * (
      (10 * T.barLength ^ 2) / (3 * T.youngModulus * T.inertia) *
        ((1 - (T.inertiaRatio / 16) ^ T.levels) / (16 - T.inertiaRatio)) -
      (20 * T.barLength ^ 2) / (3 * T.youngModulus * T.inertia * T.inertiaRatio) *
        Real.dyadicPowerSeriesPartial T.levels (T.inertiaRatio / 16)
          (sawtooth (horizontalNodeCoord T.levels w)) -
      2 * T.barLength ^ 2 * (((1 / 2 : ℝ) ^ T.levels - (T.inertiaRatio / 16) ^ T.levels) /
        (T.youngModulus * T.inertia * (8 - T.inertiaRatio))) +
      T.barLength ^ 2 /
        ((2 : ℝ) ^ ((T.levels : ℤ) - 2) * T.youngModulus * T.inertia * T.inertiaRatio) *
        Real.dyadicPowerSeriesPartial T.levels (T.inertiaRatio / 8)
          (sawtooth (horizontalNodeCoord T.levels w))) := by
  rw [horizontalBendingTerm_eq_of_ne T ha8 ha16 hw1 hwP,
    show (2 : ℝ) ^ (T.levels - 1) = 2 * (2 : ℝ) ^ ((T.levels : ℤ) - 2) by
      rw [← zpow_natCast, Nat.cast_sub hT.levels_pos, Nat.cast_one,
        show ((T.levels : ℤ) - 1) = 1 + ((T.levels : ℤ) - 2) by omega,
        zpow_add₀ two_ne_zero, zpow_one],
    show (T.inertiaRatio / 16) ^ T.levels = T.inertiaRatio ^ T.levels / ((2 : ℝ) ^ T.levels) ^ 4 by
      rw [div_pow, show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_mul, mul_comm 4 _, pow_mul],
    one_div_pow, show 48 - 3 * T.inertiaRatio = 3 * (16 - T.inertiaRatio) by ring]
  field_simp [hT.youngModulus_pos.ne', hT.inertia_pos.ne', (IsPhysicalTruss.inertiaRatio_pos T).ne',
    sub_ne_zero.mpr ha8.symm, sub_ne_zero.mpr ha16.symm,
    (by positivity : (2 : ℝ) ^ T.levels ≠ 0), (by positivity : (2 : ℝ) ^ ((T.levels : ℤ) - 2) ≠ 0)]
  ring

private lemma horizontalBendingTerm_norm_eight (T : BinaryTreeTruss) [hT : IsPhysicalTruss T]
    (ha8 : T.inertiaRatio = 8) {w : ℕ} (hw1 : 1 ≤ w) (hwP : w ≤ 2 ^ T.levels) :
    horizontalBendingTerm T w = (2 * T.cosAngle * T.sinAngle * T.barLength) * (
      (10 * T.barLength ^ 2) / (3 * T.youngModulus * T.inertia) *
        ((1 - (1 / 2 : ℝ) ^ T.levels) / 8) -
      (5 * T.barLength ^ 2) / (6 * T.youngModulus * T.inertia) *
        Real.dyadicPowerSeriesPartial T.levels (1 / 2)
          (sawtooth (horizontalNodeCoord T.levels w)) -
      (T.barLength ^ 2 * (T.levels : ℝ)) / ((2 : ℝ) ^ (T.levels + 2) * T.youngModulus * T.inertia) +
      T.barLength ^ 2 / ((2 : ℝ) ^ (T.levels + 1) * T.youngModulus * T.inertia) *
        Real.dyadicPowerSeriesPartial T.levels 1 (sawtooth (horizontalNodeCoord T.levels w))) := by
  rw [horizontalBendingTerm_eq_of_eq_eight T ha8 hw1 hwP,
    show T.levels + 3 = T.levels + 1 + 2 by omega,
    show T.levels + 2 = T.levels + 1 + 1 by omega, pow_add, pow_add, pow_succ]
  field_simp [hT.youngModulus_pos.ne', hT.inertia_pos.ne', (by positivity : (2 : ℝ) ^ T.levels ≠ 0)]
  ring

private lemma horizontalBendingTerm_norm_sixteen (T : BinaryTreeTruss) [hT : IsPhysicalTruss T]
    (ha16 : T.inertiaRatio = 16) {w : ℕ} (hw1 : 1 ≤ w) (hwP : w ≤ 2 ^ T.levels) :
    horizontalBendingTerm T w = (2 * T.cosAngle * T.sinAngle * T.barLength) * (
      (5 * (T.levels : ℝ) * T.barLength ^ 2) / (24 * T.youngModulus * T.inertia) -
      (5 * T.barLength ^ 2) / (12 * T.youngModulus * T.inertia) *
        Real.dyadicPowerSeriesPartial T.levels 1 (sawtooth (horizontalNodeCoord T.levels w)) +
      T.barLength ^ 2 / (T.youngModulus * T.inertia) * (((1 / 2 : ℝ) ^ T.levels - 1) / 4) +
      T.barLength ^ 2 / ((2 : ℝ) ^ (T.levels + 2) * T.youngModulus * T.inertia) *
        Real.dyadicPowerSeriesPartial T.levels 2 (sawtooth (horizontalNodeCoord T.levels w))) := by
  rw [horizontalBendingTerm_eq_of_eq_sixteen T ha16 hw1 hwP,
    show T.levels + 3 = T.levels + 2 + 1 by omega, pow_succ _ (T.levels + 2), pow_add]
  field_simp [hT.youngModulus_pos.ne', hT.inertia_pos.ne', (by positivity : (2 : ℝ) ^ T.levels ≠ 0)]
  ring

/-- Total horizontal displacement for $a \notin \{8, 16\}, u \ne 4, v \ne 4$
(repaired Eq. (43) [TeX \label{eq:49}]). -/
theorem horizontalDisplacement_eq_of_ne_of_ne_of_ne (T : BinaryTreeTruss) [hT : IsPhysicalTruss T]
    (ha8 : T.inertiaRatio ≠ 8) (ha16 : T.inertiaRatio ≠ 16) (hu4 : T.areaRatio ≠ 4)
    (hv4 : T.shearAreaRatio ≠ 4) {w : ℕ} (hw1 : 1 ≤ w) (hwP : w ≤ 2 ^ T.levels) :
    horizontalDisplacement T w = 2 * T.cosAngle * T.sinAngle * T.barLength * (
      (10 * T.barLength ^ 2) / (3 * T.youngModulus * T.inertia) *
        ((1 - (T.inertiaRatio / 16) ^ T.levels) / (16 - T.inertiaRatio)) -
      (20 * T.barLength ^ 2) / (3 * T.youngModulus * T.inertia * T.inertiaRatio) *
        Real.dyadicPowerSeriesPartial T.levels (T.inertiaRatio / 16)
          (sawtooth (horizontalNodeCoord T.levels w)) -
      2 * T.barLength ^ 2 * (((1 / 2 : ℝ) ^ T.levels - (T.inertiaRatio / 16) ^ T.levels) /
        (T.youngModulus * T.inertia * (8 - T.inertiaRatio))) +
      T.barLength ^ 2 /
        ((2 : ℝ) ^ ((T.levels : ℤ) - 2) * T.youngModulus * T.inertia * T.inertiaRatio) *
        Real.dyadicPowerSeriesPartial T.levels (T.inertiaRatio / 8)
          (sawtooth (horizontalNodeCoord T.levels w)) +
      2 / (T.youngModulus * T.area * T.areaRatio) * Real.dyadicPowerSeriesPartial T.levels
        (T.areaRatio / 4) (sawtooth (horizontalNodeCoord T.levels w)) -
      1 / (T.youngModulus * T.area * T.areaRatio) *
        ((1 - (T.areaRatio / 4) ^ T.levels) / (4 / T.areaRatio - 1)) +
      1 / (T.shearModulus * T.shearArea * T.shearAreaRatio) *
        ((1 - (T.shearAreaRatio / 4) ^ T.levels) / (4 / T.shearAreaRatio - 1)) -
      2 / (T.shearModulus * T.shearArea * T.shearAreaRatio) * Real.dyadicPowerSeriesPartial
        T.levels (T.shearAreaRatio / 4) (sawtooth (horizontalNodeCoord T.levels w))) := by
  rw [horizontalDisplacement_eq_add, horizontalBendingTerm_norm_ne T ha8 ha16 hw1 hwP,
    horizontalAxialTerm_eq_of_ne T hu4 hw1 hwP, horizontalShearTerm_eq_of_ne T hv4 hw1 hwP]; ring

/-- Total horizontal displacement for $a \notin \{8, 16\}, u \ne 4, v = 4$
(Eq. (44) [TeX \label{eq:50}]). -/
theorem horizontalDisplacement_eq_of_ne_of_ne_of_eq (T : BinaryTreeTruss) [hT : IsPhysicalTruss T]
    (ha8 : T.inertiaRatio ≠ 8) (ha16 : T.inertiaRatio ≠ 16) (hu4 : T.areaRatio ≠ 4)
    (hv4 : T.shearAreaRatio = 4) {w : ℕ} (hw1 : 1 ≤ w) (hwP : w ≤ 2 ^ T.levels) :
    horizontalDisplacement T w = 2 * T.cosAngle * T.sinAngle * T.barLength * (
      (10 * T.barLength ^ 2) / (3 * T.youngModulus * T.inertia) *
        ((1 - (T.inertiaRatio / 16) ^ T.levels) / (16 - T.inertiaRatio)) -
      (20 * T.barLength ^ 2) / (3 * T.youngModulus * T.inertia * T.inertiaRatio) *
        Real.dyadicPowerSeriesPartial T.levels (T.inertiaRatio / 16)
          (sawtooth (horizontalNodeCoord T.levels w)) -
      2 * T.barLength ^ 2 * (((1 / 2 : ℝ) ^ T.levels - (T.inertiaRatio / 16) ^ T.levels) /
        (T.youngModulus * T.inertia * (8 - T.inertiaRatio))) +
      T.barLength ^ 2 /
        ((2 : ℝ) ^ ((T.levels : ℤ) - 2) * T.youngModulus * T.inertia * T.inertiaRatio) *
        Real.dyadicPowerSeriesPartial T.levels (T.inertiaRatio / 8)
          (sawtooth (horizontalNodeCoord T.levels w)) +
      2 / (T.youngModulus * T.area * T.areaRatio) * Real.dyadicPowerSeriesPartial T.levels
        (T.areaRatio / 4) (sawtooth (horizontalNodeCoord T.levels w)) -
      1 / (T.youngModulus * T.area * T.areaRatio) *
        ((1 - (T.areaRatio / 4) ^ T.levels) / (4 / T.areaRatio - 1)) +
      (T.levels : ℝ) / (4 * T.shearModulus * T.shearArea) -
      1 / (2 * T.shearModulus * T.shearArea) *
        Real.dyadicPowerSeriesPartial T.levels 1 (sawtooth (horizontalNodeCoord T.levels w))) := by
  rw [horizontalDisplacement_eq_add, horizontalBendingTerm_norm_ne T ha8 ha16 hw1 hwP,
    horizontalAxialTerm_eq_of_ne T hu4 hw1 hwP, horizontalShearTerm_eq_of_eq T hv4 hw1 hwP]; ring

/-- Total horizontal displacement for $a \notin \{8, 16\}, u = 4, v \ne 4$
(repaired Eq. (45) [TeX \label{eq:51}]). -/
theorem horizontalDisplacement_eq_of_ne_of_eq_of_ne (T : BinaryTreeTruss) [hT : IsPhysicalTruss T]
    (ha8 : T.inertiaRatio ≠ 8) (ha16 : T.inertiaRatio ≠ 16) (hu4 : T.areaRatio = 4)
    (hv4 : T.shearAreaRatio ≠ 4) {w : ℕ} (hw1 : 1 ≤ w) (hwP : w ≤ 2 ^ T.levels) :
    horizontalDisplacement T w = 2 * T.cosAngle * T.sinAngle * T.barLength * (
      (10 * T.barLength ^ 2) / (3 * T.youngModulus * T.inertia) *
        ((1 - (T.inertiaRatio / 16) ^ T.levels) / (16 - T.inertiaRatio)) -
      (20 * T.barLength ^ 2) / (3 * T.youngModulus * T.inertia * T.inertiaRatio) *
        Real.dyadicPowerSeriesPartial T.levels (T.inertiaRatio / 16)
          (sawtooth (horizontalNodeCoord T.levels w)) -
      2 * T.barLength ^ 2 * (((1 / 2 : ℝ) ^ T.levels - (T.inertiaRatio / 16) ^ T.levels) /
        (T.youngModulus * T.inertia * (8 - T.inertiaRatio))) +
      T.barLength ^ 2 /
        ((2 : ℝ) ^ ((T.levels : ℤ) - 2) * T.youngModulus * T.inertia * T.inertiaRatio) *
        Real.dyadicPowerSeriesPartial T.levels (T.inertiaRatio / 8)
          (sawtooth (horizontalNodeCoord T.levels w)) +
      1 / (2 * T.youngModulus * T.area) *
        Real.dyadicPowerSeriesPartial T.levels 1 (sawtooth (horizontalNodeCoord T.levels w)) -
      (T.levels : ℝ) / (4 * T.youngModulus * T.area) +
      1 / (T.shearModulus * T.shearArea * T.shearAreaRatio) *
        ((1 - (T.shearAreaRatio / 4) ^ T.levels) / (4 / T.shearAreaRatio - 1)) -
      2 / (T.shearModulus * T.shearArea * T.shearAreaRatio) * Real.dyadicPowerSeriesPartial
        T.levels (T.shearAreaRatio / 4) (sawtooth (horizontalNodeCoord T.levels w))) := by
  rw [horizontalDisplacement_eq_add, horizontalBendingTerm_norm_ne T ha8 ha16 hw1 hwP,
    horizontalAxialTerm_eq_of_eq T hu4 hw1 hwP, horizontalShearTerm_eq_of_ne T hv4 hw1 hwP]; ring

/-- Total horizontal displacement for $a \notin \{8, 16\}, u = 4, v = 4$
(repaired Eq. (46) [TeX \label{eq:52}]). -/
theorem horizontalDisplacement_eq_of_ne_of_eq_of_eq (T : BinaryTreeTruss) [hT : IsPhysicalTruss T]
    (ha8 : T.inertiaRatio ≠ 8) (ha16 : T.inertiaRatio ≠ 16) (hu4 : T.areaRatio = 4)
    (hv4 : T.shearAreaRatio = 4) {w : ℕ} (hw1 : 1 ≤ w) (hwP : w ≤ 2 ^ T.levels) :
    horizontalDisplacement T w = 2 * T.cosAngle * T.sinAngle * T.barLength * (
      (10 * T.barLength ^ 2) / (3 * T.youngModulus * T.inertia) *
        ((1 - (T.inertiaRatio / 16) ^ T.levels) / (16 - T.inertiaRatio)) -
      (20 * T.barLength ^ 2) / (3 * T.youngModulus * T.inertia * T.inertiaRatio) *
        Real.dyadicPowerSeriesPartial T.levels (T.inertiaRatio / 16)
          (sawtooth (horizontalNodeCoord T.levels w)) -
      2 * T.barLength ^ 2 * (((1 / 2 : ℝ) ^ T.levels - (T.inertiaRatio / 16) ^ T.levels) /
        (T.youngModulus * T.inertia * (8 - T.inertiaRatio))) +
      T.barLength ^ 2 /
        ((2 : ℝ) ^ ((T.levels : ℤ) - 2) * T.youngModulus * T.inertia * T.inertiaRatio) *
        Real.dyadicPowerSeriesPartial T.levels (T.inertiaRatio / 8)
          (sawtooth (horizontalNodeCoord T.levels w)) +
      1 / (2 * T.youngModulus * T.area) *
        Real.dyadicPowerSeriesPartial T.levels 1 (sawtooth (horizontalNodeCoord T.levels w)) -
      (T.levels : ℝ) / (4 * T.youngModulus * T.area) +
      (T.levels : ℝ) / (4 * T.shearModulus * T.shearArea) -
      1 / (2 * T.shearModulus * T.shearArea) *
        Real.dyadicPowerSeriesPartial T.levels 1 (sawtooth (horizontalNodeCoord T.levels w))) := by
  rw [horizontalDisplacement_eq_add, horizontalBendingTerm_norm_ne T ha8 ha16 hw1 hwP,
    horizontalAxialTerm_eq_of_eq T hu4 hw1 hwP, horizontalShearTerm_eq_of_eq T hv4 hw1 hwP]; ring

/-- Total horizontal displacement for $a = 8, u \ne 4, v \ne 4$
(repaired Eq. (47) [TeX \label{eq:53}]). -/
theorem horizontalDisplacement_eq_of_eq_eight_of_ne_of_ne (T : BinaryTreeTruss)
    [hT : IsPhysicalTruss T] (ha8 : T.inertiaRatio = 8) (hu4 : T.areaRatio ≠ 4)
    (hv4 : T.shearAreaRatio ≠ 4) {w : ℕ} (hw1 : 1 ≤ w) (hwP : w ≤ 2 ^ T.levels) :
    horizontalDisplacement T w = 2 * T.cosAngle * T.sinAngle * T.barLength * (
      (10 * T.barLength ^ 2) / (3 * T.youngModulus * T.inertia) *
        ((1 - (1 / 2 : ℝ) ^ T.levels) / 8) -
      (5 * T.barLength ^ 2) / (6 * T.youngModulus * T.inertia) *
        Real.dyadicPowerSeriesPartial T.levels (1 / 2)
          (sawtooth (horizontalNodeCoord T.levels w)) -
      (T.barLength ^ 2 * (T.levels : ℝ)) / ((2 : ℝ) ^ (T.levels + 2) * T.youngModulus * T.inertia) +
      T.barLength ^ 2 / ((2 : ℝ) ^ (T.levels + 1) * T.youngModulus * T.inertia) *
        Real.dyadicPowerSeriesPartial T.levels 1 (sawtooth (horizontalNodeCoord T.levels w)) +
      2 / (T.youngModulus * T.area * T.areaRatio) * Real.dyadicPowerSeriesPartial T.levels
        (T.areaRatio / 4) (sawtooth (horizontalNodeCoord T.levels w)) -
      1 / (T.youngModulus * T.area * T.areaRatio) *
        ((1 - (T.areaRatio / 4) ^ T.levels) / (4 / T.areaRatio - 1)) +
      1 / (T.shearModulus * T.shearArea * T.shearAreaRatio) *
        ((1 - (T.shearAreaRatio / 4) ^ T.levels) / (4 / T.shearAreaRatio - 1)) -
      2 / (T.shearModulus * T.shearArea * T.shearAreaRatio) * Real.dyadicPowerSeriesPartial
        T.levels (T.shearAreaRatio / 4) (sawtooth (horizontalNodeCoord T.levels w))) := by
  rw [horizontalDisplacement_eq_add, horizontalBendingTerm_norm_eight T ha8 hw1 hwP,
    horizontalAxialTerm_eq_of_ne T hu4 hw1 hwP, horizontalShearTerm_eq_of_ne T hv4 hw1 hwP]; ring

/-- Total horizontal displacement for $a = 8, u \ne 4, v = 4$
(repaired Eq. (48) [TeX \label{eq:54}]). -/
theorem horizontalDisplacement_eq_of_eq_eight_of_ne_of_eq (T : BinaryTreeTruss)
    [hT : IsPhysicalTruss T] (ha8 : T.inertiaRatio = 8) (hu4 : T.areaRatio ≠ 4)
    (hv4 : T.shearAreaRatio = 4) {w : ℕ} (hw1 : 1 ≤ w) (hwP : w ≤ 2 ^ T.levels) :
    horizontalDisplacement T w = 2 * T.cosAngle * T.sinAngle * T.barLength * (
      (10 * T.barLength ^ 2) / (3 * T.youngModulus * T.inertia) *
        ((1 - (1 / 2 : ℝ) ^ T.levels) / 8) -
      (5 * T.barLength ^ 2) / (6 * T.youngModulus * T.inertia) *
        Real.dyadicPowerSeriesPartial T.levels (1 / 2)
          (sawtooth (horizontalNodeCoord T.levels w)) -
      (T.barLength ^ 2 * (T.levels : ℝ)) / ((2 : ℝ) ^ (T.levels + 2) * T.youngModulus * T.inertia) +
      T.barLength ^ 2 / ((2 : ℝ) ^ (T.levels + 1) * T.youngModulus * T.inertia) *
        Real.dyadicPowerSeriesPartial T.levels 1 (sawtooth (horizontalNodeCoord T.levels w)) +
      2 / (T.youngModulus * T.area * T.areaRatio) * Real.dyadicPowerSeriesPartial T.levels
        (T.areaRatio / 4) (sawtooth (horizontalNodeCoord T.levels w)) -
      1 / (T.youngModulus * T.area * T.areaRatio) *
        ((1 - (T.areaRatio / 4) ^ T.levels) / (4 / T.areaRatio - 1)) +
      (T.levels : ℝ) / (4 * T.shearModulus * T.shearArea) -
      1 / (2 * T.shearModulus * T.shearArea) *
        Real.dyadicPowerSeriesPartial T.levels 1 (sawtooth (horizontalNodeCoord T.levels w))) := by
  rw [horizontalDisplacement_eq_add, horizontalBendingTerm_norm_eight T ha8 hw1 hwP,
    horizontalAxialTerm_eq_of_ne T hu4 hw1 hwP, horizontalShearTerm_eq_of_eq T hv4 hw1 hwP]; ring

/-- Total horizontal displacement for $a = 8, u = 4, v \ne 4$
(Eq. (49) [TeX \label{eq:55}]). -/
theorem horizontalDisplacement_eq_of_eq_eight_of_eq_of_ne (T : BinaryTreeTruss)
    [hT : IsPhysicalTruss T] (ha8 : T.inertiaRatio = 8) (hu4 : T.areaRatio = 4)
    (hv4 : T.shearAreaRatio ≠ 4) {w : ℕ} (hw1 : 1 ≤ w) (hwP : w ≤ 2 ^ T.levels) :
    horizontalDisplacement T w = 2 * T.cosAngle * T.sinAngle * T.barLength * (
      (10 * T.barLength ^ 2) / (3 * T.youngModulus * T.inertia) *
        ((1 - (1 / 2 : ℝ) ^ T.levels) / 8) -
      (5 * T.barLength ^ 2) / (6 * T.youngModulus * T.inertia) *
        Real.dyadicPowerSeriesPartial T.levels (1 / 2)
          (sawtooth (horizontalNodeCoord T.levels w)) -
      (T.barLength ^ 2 * (T.levels : ℝ)) / ((2 : ℝ) ^ (T.levels + 2) * T.youngModulus * T.inertia) +
      T.barLength ^ 2 / ((2 : ℝ) ^ (T.levels + 1) * T.youngModulus * T.inertia) *
        Real.dyadicPowerSeriesPartial T.levels 1 (sawtooth (horizontalNodeCoord T.levels w)) +
      1 / (2 * T.youngModulus * T.area) *
        Real.dyadicPowerSeriesPartial T.levels 1 (sawtooth (horizontalNodeCoord T.levels w)) -
      (T.levels : ℝ) / (4 * T.youngModulus * T.area) +
      1 / (T.shearModulus * T.shearArea * T.shearAreaRatio) *
        ((1 - (T.shearAreaRatio / 4) ^ T.levels) / (4 / T.shearAreaRatio - 1)) -
      2 / (T.shearModulus * T.shearArea * T.shearAreaRatio) * Real.dyadicPowerSeriesPartial
        T.levels (T.shearAreaRatio / 4) (sawtooth (horizontalNodeCoord T.levels w))) := by
  rw [horizontalDisplacement_eq_add, horizontalBendingTerm_norm_eight T ha8 hw1 hwP,
    horizontalAxialTerm_eq_of_eq T hu4 hw1 hwP, horizontalShearTerm_eq_of_ne T hv4 hw1 hwP]; ring

/-- Total horizontal displacement for $a = 8, u = 4, v = 4$
(repaired Eq. (50) [TeX \label{eq:56}]). -/
theorem horizontalDisplacement_eq_of_eq_eight_of_eq_of_eq (T : BinaryTreeTruss)
    [hT : IsPhysicalTruss T] (ha8 : T.inertiaRatio = 8) (hu4 : T.areaRatio = 4)
    (hv4 : T.shearAreaRatio = 4) {w : ℕ} (hw1 : 1 ≤ w) (hwP : w ≤ 2 ^ T.levels) :
    horizontalDisplacement T w = 2 * T.cosAngle * T.sinAngle * T.barLength * (
      (10 * T.barLength ^ 2) / (3 * T.youngModulus * T.inertia) *
        ((1 - (1 / 2 : ℝ) ^ T.levels) / 8) -
      (5 * T.barLength ^ 2) / (6 * T.youngModulus * T.inertia) *
        Real.dyadicPowerSeriesPartial T.levels (1 / 2)
          (sawtooth (horizontalNodeCoord T.levels w)) -
      (T.barLength ^ 2 * (T.levels : ℝ)) / ((2 : ℝ) ^ (T.levels + 2) * T.youngModulus * T.inertia) +
      T.barLength ^ 2 / ((2 : ℝ) ^ (T.levels + 1) * T.youngModulus * T.inertia) *
        Real.dyadicPowerSeriesPartial T.levels 1 (sawtooth (horizontalNodeCoord T.levels w)) +
      1 / (2 * T.youngModulus * T.area) *
        Real.dyadicPowerSeriesPartial T.levels 1 (sawtooth (horizontalNodeCoord T.levels w)) -
      (T.levels : ℝ) / (4 * T.youngModulus * T.area) +
      (T.levels : ℝ) / (4 * T.shearModulus * T.shearArea) -
      1 / (2 * T.shearModulus * T.shearArea) *
        Real.dyadicPowerSeriesPartial T.levels 1 (sawtooth (horizontalNodeCoord T.levels w))) := by
  rw [horizontalDisplacement_eq_add, horizontalBendingTerm_norm_eight T ha8 hw1 hwP,
    horizontalAxialTerm_eq_of_eq T hu4 hw1 hwP, horizontalShearTerm_eq_of_eq T hv4 hw1 hwP]; ring

/-- Total horizontal displacement for $a = 16, u \ne 4, v \ne 4$
(repaired Eq. (51) [TeX \label{eq:57}]). -/
theorem horizontalDisplacement_eq_of_eq_sixteen_of_ne_of_ne (T : BinaryTreeTruss)
    [hT : IsPhysicalTruss T] (ha16 : T.inertiaRatio = 16) (hu4 : T.areaRatio ≠ 4)
    (hv4 : T.shearAreaRatio ≠ 4) {w : ℕ} (hw1 : 1 ≤ w) (hwP : w ≤ 2 ^ T.levels) :
    horizontalDisplacement T w = 2 * T.cosAngle * T.sinAngle * T.barLength * (
      (5 * (T.levels : ℝ) * T.barLength ^ 2) / (24 * T.youngModulus * T.inertia) -
      (5 * T.barLength ^ 2) / (12 * T.youngModulus * T.inertia) *
        Real.dyadicPowerSeriesPartial T.levels 1 (sawtooth (horizontalNodeCoord T.levels w)) +
      T.barLength ^ 2 / (T.youngModulus * T.inertia) * (((1 / 2 : ℝ) ^ T.levels - 1) / 4) +
      T.barLength ^ 2 / ((2 : ℝ) ^ (T.levels + 2) * T.youngModulus * T.inertia) *
        Real.dyadicPowerSeriesPartial T.levels 2 (sawtooth (horizontalNodeCoord T.levels w)) +
      2 / (T.youngModulus * T.area * T.areaRatio) * Real.dyadicPowerSeriesPartial T.levels
        (T.areaRatio / 4) (sawtooth (horizontalNodeCoord T.levels w)) -
      1 / (T.youngModulus * T.area * T.areaRatio) *
        ((1 - (T.areaRatio / 4) ^ T.levels) / (4 / T.areaRatio - 1)) +
      1 / (T.shearModulus * T.shearArea * T.shearAreaRatio) *
        ((1 - (T.shearAreaRatio / 4) ^ T.levels) / (4 / T.shearAreaRatio - 1)) -
      2 / (T.shearModulus * T.shearArea * T.shearAreaRatio) * Real.dyadicPowerSeriesPartial
        T.levels (T.shearAreaRatio / 4) (sawtooth (horizontalNodeCoord T.levels w))) := by
  rw [horizontalDisplacement_eq_add, horizontalBendingTerm_norm_sixteen T ha16 hw1 hwP,
    horizontalAxialTerm_eq_of_ne T hu4 hw1 hwP, horizontalShearTerm_eq_of_ne T hv4 hw1 hwP]; ring

/-- Total horizontal displacement for $a = 16, u \ne 4, v = 4$
(Eq. (52) [TeX \label{eq:58}]). -/
theorem horizontalDisplacement_eq_of_eq_sixteen_of_ne_of_eq (T : BinaryTreeTruss)
    [hT : IsPhysicalTruss T] (ha16 : T.inertiaRatio = 16) (hu4 : T.areaRatio ≠ 4)
    (hv4 : T.shearAreaRatio = 4) {w : ℕ} (hw1 : 1 ≤ w) (hwP : w ≤ 2 ^ T.levels) :
    horizontalDisplacement T w = 2 * T.cosAngle * T.sinAngle * T.barLength * (
      (5 * (T.levels : ℝ) * T.barLength ^ 2) / (24 * T.youngModulus * T.inertia) -
      (5 * T.barLength ^ 2) / (12 * T.youngModulus * T.inertia) *
        Real.dyadicPowerSeriesPartial T.levels 1 (sawtooth (horizontalNodeCoord T.levels w)) +
      T.barLength ^ 2 / (T.youngModulus * T.inertia) * (((1 / 2 : ℝ) ^ T.levels - 1) / 4) +
      T.barLength ^ 2 / ((2 : ℝ) ^ (T.levels + 2) * T.youngModulus * T.inertia) *
        Real.dyadicPowerSeriesPartial T.levels 2 (sawtooth (horizontalNodeCoord T.levels w)) +
      2 / (T.youngModulus * T.area * T.areaRatio) * Real.dyadicPowerSeriesPartial T.levels
        (T.areaRatio / 4) (sawtooth (horizontalNodeCoord T.levels w)) -
      1 / (T.youngModulus * T.area * T.areaRatio) *
        ((1 - (T.areaRatio / 4) ^ T.levels) / (4 / T.areaRatio - 1)) +
      (T.levels : ℝ) / (4 * T.shearModulus * T.shearArea) -
      1 / (2 * T.shearModulus * T.shearArea) *
        Real.dyadicPowerSeriesPartial T.levels 1 (sawtooth (horizontalNodeCoord T.levels w))) := by
  rw [horizontalDisplacement_eq_add, horizontalBendingTerm_norm_sixteen T ha16 hw1 hwP,
    horizontalAxialTerm_eq_of_ne T hu4 hw1 hwP, horizontalShearTerm_eq_of_eq T hv4 hw1 hwP]; ring

/-- Total horizontal displacement for $a = 16, u = 4, v \ne 4$
(Eq. (53) [TeX \label{eq:59}]). -/
theorem horizontalDisplacement_eq_of_eq_sixteen_of_eq_of_ne (T : BinaryTreeTruss)
    [hT : IsPhysicalTruss T] (ha16 : T.inertiaRatio = 16) (hu4 : T.areaRatio = 4)
    (hv4 : T.shearAreaRatio ≠ 4) {w : ℕ} (hw1 : 1 ≤ w) (hwP : w ≤ 2 ^ T.levels) :
    horizontalDisplacement T w = 2 * T.cosAngle * T.sinAngle * T.barLength * (
      (5 * (T.levels : ℝ) * T.barLength ^ 2) / (24 * T.youngModulus * T.inertia) -
      (5 * T.barLength ^ 2) / (12 * T.youngModulus * T.inertia) *
        Real.dyadicPowerSeriesPartial T.levels 1 (sawtooth (horizontalNodeCoord T.levels w)) +
      T.barLength ^ 2 / (T.youngModulus * T.inertia) * (((1 / 2 : ℝ) ^ T.levels - 1) / 4) +
      T.barLength ^ 2 / ((2 : ℝ) ^ (T.levels + 2) * T.youngModulus * T.inertia) *
        Real.dyadicPowerSeriesPartial T.levels 2 (sawtooth (horizontalNodeCoord T.levels w)) +
      1 / (2 * T.youngModulus * T.area) *
        Real.dyadicPowerSeriesPartial T.levels 1 (sawtooth (horizontalNodeCoord T.levels w)) -
      (T.levels : ℝ) / (4 * T.youngModulus * T.area) +
      1 / (T.shearModulus * T.shearArea * T.shearAreaRatio) *
        ((1 - (T.shearAreaRatio / 4) ^ T.levels) / (4 / T.shearAreaRatio - 1)) -
      2 / (T.shearModulus * T.shearArea * T.shearAreaRatio) * Real.dyadicPowerSeriesPartial
        T.levels (T.shearAreaRatio / 4) (sawtooth (horizontalNodeCoord T.levels w))) := by
  rw [horizontalDisplacement_eq_add, horizontalBendingTerm_norm_sixteen T ha16 hw1 hwP,
    horizontalAxialTerm_eq_of_eq T hu4 hw1 hwP, horizontalShearTerm_eq_of_ne T hv4 hw1 hwP]; ring

/-- Total horizontal displacement for $a = 16, u = 4, v = 4$
(repaired Eq. (54) [TeX \label{eq:60}]). -/
theorem horizontalDisplacement_eq_of_eq_sixteen_of_eq_of_eq (T : BinaryTreeTruss)
    [hT : IsPhysicalTruss T] (ha16 : T.inertiaRatio = 16) (hu4 : T.areaRatio = 4)
    (hv4 : T.shearAreaRatio = 4) {w : ℕ} (hw1 : 1 ≤ w) (hwP : w ≤ 2 ^ T.levels) :
    horizontalDisplacement T w = 2 * T.cosAngle * T.sinAngle * T.barLength * (
      (5 * (T.levels : ℝ) * T.barLength ^ 2) / (24 * T.youngModulus * T.inertia) -
      (5 * T.barLength ^ 2) / (12 * T.youngModulus * T.inertia) *
        Real.dyadicPowerSeriesPartial T.levels 1 (sawtooth (horizontalNodeCoord T.levels w)) +
      T.barLength ^ 2 / (T.youngModulus * T.inertia) * (((1 / 2 : ℝ) ^ T.levels - 1) / 4) +
      T.barLength ^ 2 / ((2 : ℝ) ^ (T.levels + 2) * T.youngModulus * T.inertia) *
        Real.dyadicPowerSeriesPartial T.levels 2 (sawtooth (horizontalNodeCoord T.levels w)) +
      1 / (2 * T.youngModulus * T.area) *
        Real.dyadicPowerSeriesPartial T.levels 1 (sawtooth (horizontalNodeCoord T.levels w)) -
      (T.levels : ℝ) / (4 * T.youngModulus * T.area) +
      (T.levels : ℝ) / (4 * T.shearModulus * T.shearArea) -
      1 / (2 * T.shearModulus * T.shearArea) *
        Real.dyadicPowerSeriesPartial T.levels 1 (sawtooth (horizontalNodeCoord T.levels w))) := by
  rw [horizontalDisplacement_eq_add, horizontalBendingTerm_norm_sixteen T ha16 hw1 hwP,
    horizontalAxialTerm_eq_of_eq T hu4 hw1 hwP, horizontalShearTerm_eq_of_eq T hv4 hw1 hwP]; ring

end FiniteTotalDisplacements

end Papers.arxiv_2012_01005
