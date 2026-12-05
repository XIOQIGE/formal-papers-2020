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

public import Papers.arxiv_2012_01005.HorizontalInfinite

import Mathlib.Analysis.SpecificLimits.Basic


/-!
# Infinite-Level Horizontal Displacements: Case 3 and General Regime

This module continues the formalization of Section 4.3
(`horizontal.tex`, Eqs. (57a)–(59)
[TeX \label{eq:63a}–\label{eq:65}]) of Rodríguez-Cuadrado and San Martín
(`arXiv:2012.01005v1`), covering Cancellation Case 3 ($u = v$, $E A u = G A^* v$) and the general
non-cancelling regime:

- **Cancellation Case 3** ($u = v$, $E A u = G A^* v$, Eqs. (57a)–(57c)
  [TeX \label{eq:63a}–\label{eq:63c}]): finite-level
  elimination `horizontalDisplacement_cancel_uv_eq`, convergence for $a \in (1, 16) \setminus \{8\}$
  and $a = 8$ (`tendsto_horizontalDisplacement_cancel_uv_of_ne_eight`,
  `tendsto_horizontalDisplacement_cancel_uv_of_eq_eight`), divergence for $a \ge 16$ along $w_P = 1$
  and $z_P^* \to 1/3$ (`not_convergent_horizontalDisplacement_cancel_uv_at_one_of_ge_sixteen`,
  `not_convergent_horizontalDisplacement_cancel_uv_third_of_ge_sixteen`), and the special root
  `tendsto_horizontalDisplacement_cancel_uv_at_two_root` at fixed $w_P = 2$ for
  $a = 26 + 2\sqrt{105} > 16$.
- **General regime without cancellations** (Eqs. (58a)–(59)
  [TeX \label{eq:64a}–\label{eq:65}]): limit profile `horizontalDisplacementInf`, convergence for
  $1 < a < 16, 1 < u < 4, 1 < v < 4$ (`tendsto_horizontalDisplacement_of_tendsto_of_not_dyadic`,
  `tendsto_horizontalDisplacement_rightDyadic`,
  `tendsto_horizontalDisplacement_rightDyadic_of_eq_eight_two_two`), and divergence across
  non-cancelling supercritical regimes
  (`not_convergent_horizontalDisplacement_third_of_ge_sixteen`,
  `not_convergent_horizontalDisplacement_at_one_of_no_cancel_ge`,
  `exists_not_convergent_horizontalDisplacement_of_ge_sixteen`,
  `exists_not_convergent_horizontalDisplacement_of_no_cancel_ge`).

## Main declarations

- `horizontalDisplacement_cancel_uv_eq`, `tendsto_horizontalDisplacement_cancel_uv_of_ne_eight`,
  `tendsto_horizontalDisplacement_cancel_uv_of_eq_eight`,
  `not_convergent_horizontalDisplacement_cancel_uv_at_one_of_ge_sixteen`,
  `not_convergent_horizontalDisplacement_cancel_uv_third_of_ge_sixteen`,
  `tendsto_horizontalDisplacement_cancel_uv_at_two_root`
- `horizontalDisplacementInf`, `horizontalDisplacementInf_def`,
  `tendsto_horizontalDisplacement_of_tendsto_of_not_dyadic`,
  `tendsto_horizontalDisplacement_rightDyadic`,
  `tendsto_horizontalDisplacement_rightDyadic_of_eq_eight_two_two`,
  `not_convergent_horizontalDisplacement_third_of_ge_sixteen`,
  `not_convergent_horizontalDisplacement_at_one_of_no_cancel_ge`,
  `exists_not_convergent_horizontalDisplacement_of_ge_sixteen`,
  `exists_not_convergent_horizontalDisplacement_of_no_cancel_ge`

## Source correspondence

- `horizontal.tex` (Section 4.3, Eqs. (57a)–(59)
  [TeX \label{eq:63a}–\label{eq:65}]).

## Formalization Notes

- **Eq. (57c) [TeX \label{eq:63c}]** ($u = v$, $E A u = G A^* v$, $a \ge 16$): diverges along
  $w_P = 1$ and along `rightDyadicNodeIndex (1 / 3) P`, but at fixed node $w_P = 2$ and
  $a = 26 + 2\sqrt{105} > 16$ the exponential growth factors cancel and $H\delta_{P, 2}^R$ converges
  (`tendsto_horizontalDisplacement_cancel_uv_at_two_root`).
- **Eq. (58b) [TeX \label{eq:64b}]** (general regime): divergence when $1 < a < 16$ and
  $(u \ge 4 \lor v \ge 4)$ requires excluding Cancellation Case 3 ($u = v, E A u = G A^* v$).
  Even without Cancellation Cases 1–3 (e.g. $a = 32, u = 8, A = 2 I / L^2, v = 2$), fixed
  $w_P = 1$ can accidentally cancel and converge (`erratum_eq64b_fixed_w_one_no_cancel_converges`),
  whereas an admissible diverging sequence $w_P \in \{1, \dots, 2^P\}$ always exists whenever
  $a \ge 16 \lor u \ge 4 \lor v \ge 4$ and $\neg (u = v \land E A u = G A^* v)$
  (`exists_not_convergent_horizontalDisplacement_of_no_cancel_ge`).
-/

@[expose] public section

open Filter MeasureTheory Topology

namespace Papers.arxiv_2012_01005

section InfiniteAsymptotics

private lemma two_pow_eq_two_mul_pred {P : ℕ} (hP : 1 ≤ P) :
    (2 : ℝ) ^ P = 2 * (2 : ℝ) ^ (P - 1) := by
  have hnat : 2 ^ P = 2 * 2 ^ (P - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hP, pow_succ']
  exact_mod_cast hnat

private lemma tendsto_two_mul_atTop : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun _ ha ↦ by omega⟩

private lemma tendsto_two_mul_add_one_atTop : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun _ ha ↦ by omega⟩

private lemma not_convergent_of_even_atTop {f : ℕ → ℝ}
    (hf : Tendsto (fun k : ℕ ↦ f (2 * k)) atTop atTop) :
    ¬ ∃ L : ℝ, Tendsto f atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hsub : Tendsto (fun k : ℕ ↦ f (2 * k)) atTop (𝓝 L) :=
    hL.comp tendsto_two_mul_atTop
  obtain ⟨k, hk⟩ := eventually_atTop.mp
    ((hf.eventually (eventually_gt_atTop (L + 1))).and
      (hsub.eventually (eventually_lt_nhds (by linarith : L < L + 1))))
  linarith [(hk k le_rfl).1, (hk k le_rfl).2]

private lemma not_convergent_of_even_atBot {f : ℕ → ℝ}
    (hf : Tendsto (fun k : ℕ ↦ f (2 * k)) atTop atBot) :
    ¬ ∃ L : ℝ, Tendsto f atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hsub : Tendsto (fun k : ℕ ↦ f (2 * k)) atTop (𝓝 L) :=
    hL.comp tendsto_two_mul_atTop
  obtain ⟨k, hk⟩ := eventually_atTop.mp
    ((hf.eventually (eventually_lt_atBot (L - 1))).and
      (hsub.eventually (eventually_gt_nhds (by linarith : L - 1 < L))))
  linarith [(hk k le_rfl).1, (hk k le_rfl).2]

private lemma not_convergent_of_even_odd_ne {f : ℕ → ℝ} {L₁ L₂ : ℝ}
    (he : Tendsto (fun k : ℕ ↦ f (2 * k)) atTop (𝓝 L₁))
    (ho : Tendsto (fun k : ℕ ↦ f (2 * k + 1)) atTop (𝓝 L₂)) (hne : L₁ ≠ L₂) :
    ¬ ∃ L : ℝ, Tendsto f atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have h1 := tendsto_nhds_unique he (hL.comp tendsto_two_mul_atTop)
  have h2 := tendsto_nhds_unique ho (hL.comp tendsto_two_mul_add_one_atTop)
  exact hne (h1.trans h2.symm)

private lemma not_convergent_of_atTop {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) :
    ¬ ∃ L : ℝ, Tendsto f atTop (𝓝 L) :=
  not_convergent_of_even_atTop (hf.comp tendsto_two_mul_atTop)

private lemma not_convergent_of_atBot {f : ℕ → ℝ} (hf : Tendsto f atTop atBot) :
    ¬ ∃ L : ℝ, Tendsto f atTop (𝓝 L) :=
  not_convergent_of_even_atBot (hf.comp tendsto_two_mul_atTop)

private lemma not_convergent_of_norm_atTop {f : ℕ → ℝ}
    (hf : Tendsto (fun P : ℕ ↦ |f P|) atTop atTop) :
    ¬ ∃ L : ℝ, Tendsto f atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  exact not_convergent_of_atTop hf ⟨|L|, hL.abs⟩

private lemma geomSumIcc_eq_of_one_lt {r : ℝ} (hr : 1 < r) (P : ℕ) :
    geomSumIcc r P = r * (r ^ P - 1) / (r - 1) := by
  rw [geomSumIcc_eq_of_ne hr.ne']
  field_simp [(by linarith : r - 1 ≠ 0), (by linarith : 1 - r ≠ 0)]
  ring

/-! ### Cancellation Case 3 ($u = v$, $E A u = G A^* v$)
Eqs. (57a)–(57c) [TeX \label{eq:63a}–\label{eq:63c}]. -/

/-- Cancellation Case 3 ($u = v$, $E A u = G A^* v$): exact elimination of the $(u/4)^i$ and
$(v/4)^i$ series in finite structures, leaving only the $(a/16)^i$ and $(a/8)^i$ bending series. -/
theorem horizontalDisplacement_cancel_uv_eq (T : BinaryTreeTruss) [hT : IsPhysicalTruss T]
    (huv : T.areaRatio = T.shearAreaRatio)
    (hEA : T.youngModulus * T.area * T.areaRatio =
      T.shearModulus * T.shearArea * T.shearAreaRatio)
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
               (T.inertiaRatio / 8) ^ i) := by
  rw [horizontalDisplacement_eq_sum T hw1 hwP]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1
  have hdiv :
      1 / (T.youngModulus * T.area * T.areaRatio) * (T.areaRatio / 4) ^ i =
        1 / (T.shearModulus * T.shearArea * T.shearAreaRatio) * (T.shearAreaRatio / 4) ^ i := by
    rw [hEA, huv]
  linarith

private lemma horizontalDisplacement_cancel_uv_split (T : BinaryTreeTruss) [hT : IsPhysicalTruss T]
    (huv : T.areaRatio = T.shearAreaRatio)
    (hEA : T.youngModulus * T.area * T.areaRatio =
      T.shearModulus * T.shearArea * T.shearAreaRatio)
    {P w : ℕ} (hP : 1 ≤ P) (hw1 : 1 ≤ w) (hwP : w ≤ 2 ^ P) :
    horizontalDisplacement (T.withLevels P) w =
      (2 * T.cosAngle * T.sinAngle * T.barLength ^ 3) /
        (T.youngModulus * T.inertia * T.inertiaRatio) *
        ((10 : ℝ) / 3 * ∑ i ∈ Finset.Icc 1 P,
            horizontalOrientationSign P w i * (T.inertiaRatio / 16) ^ i -
          (1 / (2 : ℝ) ^ (P - 1)) * ∑ i ∈ Finset.Icc 1 P,
            horizontalOrientationSign P w i * (T.inertiaRatio / 8) ^ i) := by
  have hTP : IsPhysicalTruss (T.withLevels P) := isPhysicalTruss_withLevels T hP
  rw [horizontalDisplacement_cancel_uv_eq (T.withLevels P) huv hEA hw1 hwP]
  simp only [BinaryTreeTruss.cosAngle_def, BinaryTreeTruss.sinAngle_def,
    BinaryTreeTruss.withLevels_angle, BinaryTreeTruss.withLevels_levels,
    BinaryTreeTruss.withLevels_barLength, BinaryTreeTruss.withLevels_youngModulus,
    BinaryTreeTruss.withLevels_inertia, BinaryTreeTruss.withLevels_inertiaRatio]
  have ht1 : ∀ i : ℕ, horizontalOrientationSign P w i *
      ((10 * T.barLength ^ 2) / (3 * T.youngModulus * T.inertia * T.inertiaRatio) *
        (T.inertiaRatio / 16) ^ i) =
      (T.barLength ^ 2 / (T.youngModulus * T.inertia * T.inertiaRatio)) * ((10 : ℝ) / 3) *
        (horizontalOrientationSign P w i * (T.inertiaRatio / 16) ^ i) := fun _ ↦ by ring
  have ht2 : ∀ i : ℕ, horizontalOrientationSign P w i *
      (T.barLength ^ 2 / ((2 : ℝ) ^ (P - 1) * T.youngModulus * T.inertia * T.inertiaRatio) *
        (T.inertiaRatio / 8) ^ i) =
      (T.barLength ^ 2 / (T.youngModulus * T.inertia * T.inertiaRatio)) *
        (1 / (2 : ℝ) ^ (P - 1)) *
        (horizontalOrientationSign P w i * (T.inertiaRatio / 8) ^ i) := fun _ ↦ by ring
  simp_rw [mul_sub, Finset.sum_sub_distrib, ht1, ht2, ← Finset.mul_sum]
  ring

/-- Convergence in Cancellation Case 3 ($u = v$, $E A u = G A^* v$) for
$1 < a < 16$ along `rightDyadicNodeIndex x P` for
$x \in [0, 1] \setminus \{1/2\}$ (Eq. (57a) [TeX \label{eq:63a}]). -/
theorem tendsto_horizontalDisplacement_cancel_uv_of_ne_eight (T : BinaryTreeTruss)
    [hT : IsPhysicalTruss T] (ha16 : T.inertiaRatio < 16)
    (huv : T.areaRatio = T.shearAreaRatio)
    (hEA : T.youngModulus * T.area * T.areaRatio =
      T.shearModulus * T.shearArea * T.shearAreaRatio)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hx_half : x ≠ 1 / 2) :
    Tendsto (fun P : ℕ ↦ horizontalDisplacement (T.withLevels P) (rightDyadicNodeIndex x P)) atTop
      (𝓝 ((20 * T.cosAngle * T.sinAngle * T.barLength ^ 3) / (3 * T.youngModulus * T.inertia) *
        (1 / (16 - T.inertiaRatio) -
          (2 / T.inertiaRatio) * Real.dyadicPowerSeries (T.inertiaRatio / 16) (sawtooth x)))) := by
  have ha_pos := IsPhysicalTruss.inertiaRatio_pos T
  have heq : ∀ᶠ P : ℕ in atTop,
      horizontalDisplacement (T.withLevels P) (rightDyadicNodeIndex x P) = _ :=
    eventually_atTop.mpr ⟨1, fun P hP ↦ horizontalDisplacement_cancel_uv_split T huv hEA hP
      (rightDyadicNodeIndex_mem_Icc x P).1 (rightDyadicNodeIndex_mem_Icc x P).2⟩
  have h1 := (tendsto_signedDyadicGeomSum_rightDyadic (r := T.inertiaRatio / 16) (by positivity)
    (by linarith) hx hx_half).const_mul ((10 : ℝ) / 3)
  have h2 := tendsto_inv_two_pow_mul_signed ha_pos ha16 (rightDyadicNodeIndex x)
  refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
  convert (h1.sub h2).const_mul
    ((2 * T.cosAngle * T.sinAngle * T.barLength ^ 3) /
      (T.youngModulus * T.inertia * T.inertiaRatio)) using 2
  simp only [sub_zero]
  field_simp [hT.youngModulus_pos.ne', hT.inertia_pos.ne', ha_pos.ne',
    (by linarith : 16 - T.inertiaRatio ≠ 0), (by linarith : 1 - T.inertiaRatio / 16 ≠ 0)]
  ring

/-- Convergence in Cancellation Case 3 ($u = v$, $E A u = G A^* v$) at $a = 8$ along
`rightDyadicNodeIndex x P` for **all** $x \in [0, 1]$ (including $x = 1/2$,
Eq. (57b) [TeX \label{eq:63b}]). -/
theorem tendsto_horizontalDisplacement_cancel_uv_of_eq_eight (T : BinaryTreeTruss)
    [hT : IsPhysicalTruss T] (ha8 : T.inertiaRatio = 8)
    (huv : T.areaRatio = T.shearAreaRatio)
    (hEA : T.youngModulus * T.area * T.areaRatio =
      T.shearModulus * T.shearArea * T.shearAreaRatio)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun P : ℕ ↦ horizontalDisplacement (T.withLevels P) (rightDyadicNodeIndex x P)) atTop
      (𝓝 ((5 * T.cosAngle * T.sinAngle * T.barLength ^ 3) / (3 * T.youngModulus * T.inertia) *
        (1 / 2 - Real.dyadicPowerSeries (1 / 2) (sawtooth x)))) := by
  have heq : ∀ᶠ P : ℕ in atTop,
      horizontalDisplacement (T.withLevels P) (rightDyadicNodeIndex x P) = _ :=
    eventually_atTop.mpr ⟨1, fun P hP ↦ horizontalDisplacement_cancel_uv_split T huv hEA hP
      (rightDyadicNodeIndex_mem_Icc x P).1 (rightDyadicNodeIndex_mem_Icc x P).2⟩
  have h1 := (tendsto_signedDyadicGeomSum_rightDyadic_half hx).const_mul ((10 : ℝ) / 3)
  have h2 := tendsto_inv_two_pow_mul_signed (by linarith : (0 : ℝ) < T.inertiaRatio)
    (by linarith : T.inertiaRatio < 16) (rightDyadicNodeIndex x)
  rw [ha8] at heq h2
  refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
  have heq1 : (fun P : ℕ ↦
      (2 * T.cosAngle * T.sinAngle * T.barLength ^ 3) / (T.youngModulus * T.inertia * 8) *
        ((10 : ℝ) / 3 * ∑ i ∈ Finset.Icc 1 P,
            horizontalOrientationSign P (rightDyadicNodeIndex x P) i * (8 / 16 : ℝ) ^ i -
          1 / (2 : ℝ) ^ (P - 1) * ∑ i ∈ Finset.Icc 1 P,
            horizontalOrientationSign P (rightDyadicNodeIndex x P) i * (8 / 8 : ℝ) ^ i)) =
      fun P : ℕ ↦
      (2 * T.cosAngle * T.sinAngle * T.barLength ^ 3) / (T.youngModulus * T.inertia * 8) *
        ((10 : ℝ) / 3 * ∑ i ∈ Finset.Icc 1 P,
            horizontalOrientationSign P (rightDyadicNodeIndex x P) i * (1 / 2 : ℝ) ^ i -
          1 / (2 : ℝ) ^ (P - 1) * ∑ i ∈ Finset.Icc 1 P,
            horizontalOrientationSign P (rightDyadicNodeIndex x P) i * (8 / 8 : ℝ) ^ i) := by
    simp only [show (8 : ℝ) / 16 = 1 / 2 by norm_num]
  rw [heq1]
  convert (h1.sub h2).const_mul
    ((2 * T.cosAngle * T.sinAngle * T.barLength ^ 3) / (T.youngModulus * T.inertia * 8)) using 2
  rw [sub_zero]
  field_simp [hT.youngModulus_pos.ne', hT.inertia_pos.ne']; ring

/-- Divergence in Cancellation Case 3 at $w_P = 1$ for **every** $a \ge 16$ (including $a = 16$,
where the $(a/8)^i$ term stays bounded while the $(a/16)^i$ term diverges linearly,
Eq. (57c) [TeX \label{eq:63c}]). -/
theorem not_convergent_horizontalDisplacement_cancel_uv_at_one_of_ge_sixteen
    (T : BinaryTreeTruss) [hT : IsPhysicalTruss T] (ha16 : 16 ≤ T.inertiaRatio)
    (huv : T.areaRatio = T.shearAreaRatio)
    (hEA : T.youngModulus * T.area * T.areaRatio =
      T.shearModulus * T.shearArea * T.shearAreaRatio) :
    ¬ ∃ L : ℝ, Tendsto (fun P : ℕ ↦ horizontalDisplacement (T.withLevels P) 1) atTop (𝓝 L) := by
  have ha_pos := IsPhysicalTruss.inertiaRatio_pos T
  let C : ℝ :=
    (2 * T.cosAngle * T.sinAngle * T.barLength ^ 3) / (T.youngModulus * T.inertia * T.inertiaRatio)
  have hC_pos : 0 < C := by
    have := T.cosAngle_pos; have := T.sinAngle_pos; have := hT.barLength_pos
    have := hT.youngModulus_pos; have := hT.inertia_pos; positivity
  rcases eq_or_lt_of_le ha16 with ha_eq | ha_gt
  · have hatTop : Tendsto (fun P : ℕ ↦ horizontalDisplacement (T.withLevels P) 1) atTop atTop := by
      have heq : ∀ᶠ P : ℕ in atTop, horizontalDisplacement (T.withLevels P) 1 =
          C * ((10 : ℝ) / 3 * (P : ℝ) + -(4 - 4 * (1 / 2 : ℝ) ^ P)) := by
        filter_upwards [eventually_ge_atTop 1] with P hP
        rw [horizontalDisplacement_cancel_uv_split T huv hEA hP le_rfl Nat.one_le_two_pow,
          sum_orientationSign_one_mul_pow, sum_orientationSign_one_mul_pow, ← ha_eq,
          show (16 : ℝ) / 16 = 1 by norm_num, geomSumIcc_one,
          show (16 : ℝ) / 8 = 2 by norm_num, geomSumIcc_eq_of_one_lt (by norm_num : (1 : ℝ) < 2),
          two_pow_eq_two_mul_pred hP]
        have h2P1 : (2 : ℝ) ^ (P - 1) ≠ 0 := by positivity
        change (2 * T.cosAngle * T.sinAngle * T.barLength ^ 3) /
            (T.youngModulus * T.inertia * 16) * _ = C * _
        rw [show C = (2 * T.cosAngle * T.sinAngle * T.barLength ^ 3) /
            (T.youngModulus * T.inertia * 16) by dsimp [C]; rw [← ha_eq]]
        congr 1
        have h2P_eq : (2 : ℝ) ^ P = 2 * (2 : ℝ) ^ (P - 1) := two_pow_eq_two_mul_pred hP
        have h2mul : 1 / (2 : ℝ) ^ (P - 1) * (2 * (2 * (2 : ℝ) ^ (P - 1) - 1) / (2 - 1)) =
            4 - 4 * (1 / (2 : ℝ)) ^ P := by
          have h1 : (1 / (2 : ℝ)) ^ P = 1 / (2 * (2 : ℝ) ^ (P - 1)) := by
            rw [one_div_pow, h2P_eq, one_div]
          rw [h1]; field_simp [h2P1]; ring
        rw [h2mul]; ring
      refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
      have h1 : Tendsto (fun P : ℕ ↦ (10 : ℝ) / 3 * (P : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
      have h2 : Tendsto (fun P : ℕ ↦ -(4 - 4 * (1 / 2 : ℝ) ^ P)) atTop (𝓝 (-4)) := by
        simpa using ((tendsto_const_nhds (x := (4 : ℝ))).sub
          ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num)).const_mul 4)).neg
      exact (h1.atTop_add h2).const_mul_atTop hC_pos
    exact not_convergent_of_atTop hatTop
  · have hatTop : Tendsto (fun P : ℕ ↦ horizontalDisplacement (T.withLevels P) 1) atTop atTop := by
      refine Tendsto.congr' (eventually_atTop.mpr ⟨1, fun P hP ↦ ?_⟩)
        ((tendsto_bending_at_one_of_gt_sixteen ha_gt).const_mul_atTop hC_pos)
      dsimp only
      rw [horizontalDisplacement_cancel_uv_split T huv hEA hP le_rfl Nat.one_le_two_pow,
        sum_orientationSign_one_mul_pow, sum_orientationSign_one_mul_pow]
    exact not_convergent_of_atTop hatTop

/-- Non-convergence in Cancellation Case 3 along `rightDyadicNodeIndex (1 / 3) P` for
**every** $a \ge 16$ (including $a = 16$, Eq. (57c) [TeX \label{eq:63c}]). -/
theorem not_convergent_horizontalDisplacement_cancel_uv_third_of_ge_sixteen
    (T : BinaryTreeTruss) [hT : IsPhysicalTruss T] (ha16 : 16 ≤ T.inertiaRatio)
    (huv : T.areaRatio = T.shearAreaRatio)
    (hEA : T.youngModulus * T.area * T.areaRatio =
      T.shearModulus * T.shearArea * T.shearAreaRatio) :
    ¬ ∃ L : ℝ, Tendsto
      (fun P : ℕ ↦ horizontalDisplacement (T.withLevels P) (rightDyadicNodeIndex (1 / 3) P))
      atTop (𝓝 L) := by
  have ha_pos := IsPhysicalTruss.inertiaRatio_pos T
  let C : ℝ :=
    (2 * T.cosAngle * T.sinAngle * T.barLength ^ 3) / (T.youngModulus * T.inertia * T.inertiaRatio)
  have hC_pos : 0 < C := by
    have := T.cosAngle_pos; have := T.sinAngle_pos; have := hT.barLength_pos
    have := hT.youngModulus_pos; have := hT.inertia_pos; positivity
  rcases eq_or_lt_of_le ha16 with ha_eq | ha_gt
  · have heven : Tendsto (fun k : ℕ ↦
        horizontalDisplacement (T.withLevels (2 * k)) (rightDyadicNodeIndex (1 / 3) (2 * k)))
        atTop (𝓝 (C * (4 / 3))) := by
      have hb : Tendsto (fun k : ℕ ↦
          C * -((1 / (2 : ℝ) ^ (2 * k - 1)) * ∑ i ∈ Finset.Icc 1 (2 * k),
            horizontalOrientationSign (2 * k) (rightDyadicNodeIndex (1 / 3) (2 * k)) i *
              (2 : ℝ) ^ i))
          atTop (𝓝 (C * (4 / 3))) := by
        simpa [show -(C * (-4 / 3)) = C * (4 / 3) by ring] using
          (tendsto_inv_two_pow_mul_signedThird_two_mul_sixteen.neg.const_mul C)
      refine Tendsto.congr' (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩) hb
      dsimp only
      rw [horizontalDisplacement_cancel_uv_split T huv hEA (by omega)
          (rightDyadicNodeIndex_mem_Icc (1 / 3) (2 * k)).1
          (rightDyadicNodeIndex_mem_Icc (1 / 3) (2 * k)).2,
        ← ha_eq, show (16 : ℝ) / 16 = 1 by norm_num, signedThird_two_mul_one hk,
        show (16 : ℝ) / 8 = 2 by norm_num,
        show C = (2 * T.cosAngle * T.sinAngle * T.barLength ^ 3) /
          (T.youngModulus * T.inertia * 16) by dsimp [C]; rw [← ha_eq]]
      ring
    have hodd : Tendsto (fun k : ℕ ↦
        horizontalDisplacement (T.withLevels (2 * k + 1))
          (rightDyadicNodeIndex (1 / 3) (2 * k + 1)))
        atTop (𝓝 (C * (-2 / 3))) := by
      have hlim : Tendsto (fun k : ℕ ↦
          C * ((10 : ℝ) / 3 * (-1) - (1 / (2 : ℝ) ^ ((2 * k + 1) - 1)) *
            ∑ i ∈ Finset.Icc 1 (2 * k + 1), horizontalOrientationSign (2 * k + 1)
              (rightDyadicNodeIndex (1 / 3) (2 * k + 1)) i * (2 : ℝ) ^ i))
          atTop (𝓝 (C * ((10 : ℝ) / 3 * (-1) - (-8 / 3)))) :=
        ((tendsto_const_nhds.sub
          tendsto_inv_two_pow_mul_signedThird_two_mul_add_one_sixteen).const_mul C)
      refine Tendsto.congr' (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
        (by rwa [show C * ((10 : ℝ) / 3 * (-1) - (-8 / 3)) = C * (-2 / 3) by ring] at hlim)
      dsimp only
      rw [horizontalDisplacement_cancel_uv_split T huv hEA (by omega)
          (rightDyadicNodeIndex_mem_Icc (1 / 3) (2 * k + 1)).1
          (rightDyadicNodeIndex_mem_Icc (1 / 3) (2 * k + 1)).2,
        ← ha_eq, show (16 : ℝ) / 16 = 1 by norm_num, signedThird_two_mul_add_one_one hk,
        show (16 : ℝ) / 8 = 2 by norm_num,
        show C = (2 * T.cosAngle * T.sinAngle * T.barLength ^ 3) /
          (T.youngModulus * T.inertia * 16) by dsimp [C]; rw [← ha_eq]]
    exact not_convergent_of_even_odd_ne heven hodd fun h ↦ by
      have := mul_left_cancel₀ hC_pos.ne' h; linarith
  · have heven : Tendsto (fun k : ℕ ↦
        horizontalDisplacement (T.withLevels (2 * k)) (rightDyadicNodeIndex (1 / 3) (2 * k)))
        atTop atBot := by
      refine Tendsto.congr' (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
        ((tendsto_bending_third_even_of_gt_sixteen ha_gt).const_mul_atBot hC_pos)
      dsimp only
      rw [horizontalDisplacement_cancel_uv_split T huv hEA (by omega)
        (rightDyadicNodeIndex_mem_Icc (1 / 3) (2 * k)).1
        (rightDyadicNodeIndex_mem_Icc (1 / 3) (2 * k)).2]
    exact not_convergent_of_even_atBot heven

private def secondNodeDigits (P m : ℕ) : Fin 2 :=
  if m % P = P - 1 then 1 else 0

private lemma orientationSign_at_two_eq {P : ℕ} (hP : 2 ≤ P) {i : ℕ} (hi1 : 1 ≤ i) (hiP : i ≤ P) :
    horizontalOrientationSign P 2 i = if i = P then -1 else 1 := by
  have hper : Function.Periodic (secondNodeDigits P) P := fun m ↦ by
    simp [secondNodeDigits]
  have hprop : Real.IsProperDigits (secondNodeDigits P) := fun N ↦
    ⟨(N + 1) * P, by nlinarith, by
      have hm : ((N + 1) * P) % P = 0 := Nat.mul_mod_left _ _
      simp [secondNodeDigits, hm, show 0 ≠ P - 1 by omega]⟩
  have hof : Real.ofDigits (secondNodeDigits P) = 1 / ((2 : ℝ) ^ P - 1) := by
    rw [Real.ofDigits_eq_div_of_periodic one_lt_two (by omega : 0 < P) hper]
    have hsum : ∑ j ∈ Finset.range P,
        ((secondNodeDigits P j : ℕ) : ℝ) * (2 : ℝ) ^ (P - 1 - j) = 1 := by
      rw [Finset.sum_eq_single (P - 1)]
      · have hm : (P - 1) % P = P - 1 := Nat.mod_eq_of_lt (by omega)
        simp [secondNodeDigits, hm]
      · intro j hj hne
        have hj_lt := Finset.mem_range.mp hj
        have hm : j % P = j := Nat.mod_eq_of_lt hj_lt
        simp [secondNodeDigits, hm, hne]
      · intro hmem
        exact absurd (Finset.mem_range.mpr (by omega)) hmem
    simp only [Nat.cast_ofNat]
    rw [hsum]
  have hcoord : horizontalNodeCoord P 2 = Real.ofDigits (secondNodeDigits P) := by
    rw [horizontalNodeCoord_def, hof]; norm_num
  have hmem := horizontalNodeCoord_mem_Icc (by omega : 1 ≤ P) (by omega : 1 ≤ 2)
    (by have : 2 ^ 2 ≤ 2 ^ P := Nat.pow_le_pow_right (by decide) hP; omega)
  have hle : horizontalNodeCoord P 2 ≤ 1 / 2 := by
    rw [horizontalNodeCoord_def]
    have h2P : (4 : ℝ) ≤ (2 : ℝ) ^ P := by
      exact_mod_cast (show 2 ^ 2 ≤ 2 ^ P from Nat.pow_le_pow_right (by decide) hP)
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; norm_num; linarith
  have hsaw : sawtooth (horizontalNodeCoord P 2) = Real.ofDigits (secondNodeDigits P) := by
    rw [sawtooth_def, Real.distToNat_eq_of_mem_Icc_zero_half ⟨hmem.1, hle⟩, hcoord]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi1
  have hico := hprop.ofDigits_mem_Ico one_lt_two
  rw [horizontalOrientationSign_def, hsaw, Real.dyadicDigit_of_mem_Ico hico,
    Real.digits_ofDigits_of_isProperDigits one_lt_two hprop, secondNodeDigits,
    Nat.mod_eq_of_lt (by omega : k < P)]
  split_ifs with h1 h2 h3
  · norm_num
  · omega
  · omega
  · norm_num

private lemma sum_orientationSign_two_mul_pow {P : ℕ} (hP : 2 ≤ P) {r : ℝ} (hr : r ≠ 1) :
    ∑ i ∈ Finset.Icc 1 P, horizontalOrientationSign P 2 i * r ^ i =
      (r ^ P * (2 - r) - r) / (r - 1) := by
  have hsplit : Finset.Icc 1 P = insert P (Finset.Icc 1 (P - 1)) := by
    ext i; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have hnotmem : P ∉ Finset.Icc 1 (P - 1) := by
    simp only [Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert hnotmem, orientationSign_at_two_eq hP (by omega) le_rfl,
    ite_eq_left rfl]
  have hpre : ∑ i ∈ Finset.Icc 1 (P - 1), horizontalOrientationSign P 2 i * r ^ i =
      geomSumIcc r (P - 1) := by
    rw [geomSumIcc_def]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_mem := Finset.mem_Icc.mp hi
    rw [orientationSign_at_two_eq hP hi_mem.1 (by omega), ite_eq_right (by omega), one_mul]
  rw [hpre, geomSumIcc_eq_of_ne hr]
  have hpow : r ^ P = r * r ^ (P - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ P), pow_succ']
  rw [hpow]
  field_simp [sub_ne_zero.mpr hr, sub_ne_zero.mpr hr.symm]; ring

/-- Special convergence root at fixed node $w_P = 2$ in Cancellation Case 3 ($u = v$,
$E A u = G A^* v$) for $a > 16$ satisfying $4 (a/16)^2 - 13 (a/16) + 4 = 0$ (i.e.
$a = 26 + 2\sqrt{105}$), where the exponential growth factors cancel (counterexample to
unconditional fixed-$w$ divergence in Eq. (57c) [TeX \label{eq:63c}]). -/
theorem tendsto_horizontalDisplacement_cancel_uv_at_two_root (T : BinaryTreeTruss)
    [hT : IsPhysicalTruss T] (ha16 : 16 < T.inertiaRatio)
    (hroot : 4 * (T.inertiaRatio / 16) ^ 2 - 13 * (T.inertiaRatio / 16) + 4 = 0)
    (huv : T.areaRatio = T.shearAreaRatio)
    (hEA : T.youngModulus * T.area * T.areaRatio =
      T.shearModulus * T.shearArea * T.shearAreaRatio) :
    let M : ℝ := T.inertiaRatio / 16
    Tendsto (fun P : ℕ ↦ horizontalDisplacement (T.withLevels P) 2) atTop
      (𝓝 (-((2 * T.cosAngle * T.sinAngle * T.barLength ^ 3) /
        (T.youngModulus * T.inertia * T.inertiaRatio)) * (10 * M / (3 * (M - 1))))) := by
  intro M
  have hM_gt : 1 < M := by dsimp [M]; linarith
  have hM2_ne : 2 * M ≠ 1 := by linarith
  have hM_ne : M ≠ 1 := hM_gt.ne'
  have hcoeff : (10 : ℝ) / 3 * (2 - M) / (M - 1) - (4 - 4 * M) / (2 * M - 1) = 0 := by
    have hnum : 10 * (2 - M) * (2 * M - 1) - 3 * (4 - 4 * M) * (M - 1) =
        -2 * (4 * M ^ 2 - 13 * M + 4) := by ring
    have hzero : 10 * (2 - M) * (2 * M - 1) - 3 * (4 - 4 * M) * (M - 1) = 0 := by
      rw [hnum, show M = T.inertiaRatio / 16 from rfl, hroot, mul_zero]
    field_simp [sub_ne_zero.mpr hM_ne, sub_ne_zero.mpr hM2_ne]
    linarith [hzero]
  have heq : ∀ᶠ P : ℕ in atTop, horizontalDisplacement (T.withLevels P) 2 =
      ((2 * T.cosAngle * T.sinAngle * T.barLength ^ 3) /
        (T.youngModulus * T.inertia * T.inertiaRatio)) *
        (-(10 * M / (3 * (M - 1))) + (4 * M / (2 * M - 1)) * (1 / 2 : ℝ) ^ P) := by
    filter_upwards [eventually_ge_atTop 2] with P hP
    have h2le : 2 ^ 2 ≤ 2 ^ P := Nat.pow_le_pow_right (by decide) hP
    rw [horizontalDisplacement_cancel_uv_split T huv hEA (by omega) (by omega) (by omega),
      show T.inertiaRatio / 16 = M from rfl,
      show T.inertiaRatio / 8 = 2 * M from by dsimp [M]; ring,
      sum_orientationSign_two_mul_pow hP hM_ne, sum_orientationSign_two_mul_pow hP hM2_ne,
      mul_pow, one_div_pow]
    have h2P : (2 : ℝ) ^ P = 2 * (2 : ℝ) ^ (P - 1) := two_pow_eq_two_mul_pred (by omega)
    have h2P1 : (2 : ℝ) ^ (P - 1) ≠ 0 := by positivity
    have hstep :
        (10 : ℝ) / 3 * ((M ^ P * (2 - M) - M) / (M - 1)) -
          1 / (2 : ℝ) ^ (P - 1) *
            (((2 : ℝ) ^ P * M ^ P * (2 - 2 * M) - 2 * M) / (2 * M - 1)) =
        ((10 : ℝ) / 3 * (2 - M) / (M - 1) - (4 - 4 * M) / (2 * M - 1)) * M ^ P +
          (-(10 * M / (3 * (M - 1))) + (4 * M / (2 * M - 1)) * (1 / (2 : ℝ) ^ P)) := by
      have hterm :
          1 / (2 : ℝ) ^ (P - 1) *
              (((2 : ℝ) ^ P * M ^ P * (2 - 2 * M) - 2 * M) / (2 * M - 1)) =
            ((4 - 4 * M) / (2 * M - 1)) * M ^ P - (4 * M / (2 * M - 1)) * (1 / (2 : ℝ) ^ P) := by
        rw [h2P]
        have hP2 : (2 * (2 : ℝ) ^ (P - 1)) ≠ 0 := by positivity
        have hM2s : 2 * M - 1 ≠ 0 := sub_ne_zero.mpr hM2_ne
        field_simp [h2P1, hP2, hM2s]; ring
      have hterm2 :
          (10 : ℝ) / 3 * ((M ^ P * (2 - M) - M) / (M - 1)) =
            ((10 : ℝ) / 3 * (2 - M) / (M - 1)) * M ^ P - 10 * M / (3 * (M - 1)) := by
        field_simp [sub_ne_zero.mpr hM_ne]
      rw [hterm, hterm2]; ring
    rw [hstep, hcoeff, zero_mul, zero_add]
  refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
  have hlim : Tendsto (fun P : ℕ ↦
      -(10 * M / (3 * (M - 1))) + (4 * M / (2 * M - 1)) * (1 / 2 : ℝ) ^ P)
      atTop (𝓝 (-(10 * M / (3 * (M - 1))))) := by
    simpa using tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul (4 * M / (2 * M - 1)))
  convert hlim.const_mul
    ((2 * T.cosAngle * T.sinAngle * T.barLength ^ 3) /
      (T.youngModulus * T.inertia * T.inertiaRatio)) using 2
  ring

/-! ### General Regime Without Cancellations
Eqs. (58a)–(59) [TeX \label{eq:64a}–\label{eq:65}]. -/

/-- Infinite-level horizontal displacement $H\delta_{P \to \infty}^R(x)$ at normalized position
$x \in [0, 1]$ in the general convergent regime $1 < a < 16, 1 < u < 4, 1 < v < 4$
(Eq. (58a) [TeX \label{eq:64a}]). -/
noncomputable def horizontalDisplacementInf (T : BinaryTreeTruss) (x : ℝ) : ℝ :=
  2 * T.cosAngle * T.sinAngle * T.barLength * (
    (10 * T.barLength ^ 2) / (3 * T.youngModulus * T.inertia * (16 - T.inertiaRatio)) -
    (20 * T.barLength ^ 2) / (3 * T.youngModulus * T.inertia * T.inertiaRatio) *
      Real.dyadicPowerSeries (T.inertiaRatio / 16) (sawtooth x) +
    2 / (T.youngModulus * T.area * T.areaRatio) *
      Real.dyadicPowerSeries (T.areaRatio / 4) (sawtooth x) -
    1 / (T.youngModulus * T.area * (4 - T.areaRatio)) +
    1 / (T.shearModulus * T.shearArea * (4 - T.shearAreaRatio)) -
    2 / (T.shearModulus * T.shearArea * T.shearAreaRatio) *
      Real.dyadicPowerSeries (T.shearAreaRatio / 4) (sawtooth x))

/-- Definitional unfolding of `horizontalDisplacementInf`. -/
theorem horizontalDisplacementInf_def (T : BinaryTreeTruss) (x : ℝ) :
    horizontalDisplacementInf T x = 2 * T.cosAngle * T.sinAngle * T.barLength * (
      (10 * T.barLength ^ 2) / (3 * T.youngModulus * T.inertia * (16 - T.inertiaRatio)) -
      (20 * T.barLength ^ 2) / (3 * T.youngModulus * T.inertia * T.inertiaRatio) *
        Real.dyadicPowerSeries (T.inertiaRatio / 16) (sawtooth x) +
      2 / (T.youngModulus * T.area * T.areaRatio) *
        Real.dyadicPowerSeries (T.areaRatio / 4) (sawtooth x) -
      1 / (T.youngModulus * T.area * (4 - T.areaRatio)) +
      1 / (T.shearModulus * T.shearArea * (4 - T.shearAreaRatio)) -
      2 / (T.shearModulus * T.shearArea * T.shearAreaRatio) *
        Real.dyadicPowerSeries (T.shearAreaRatio / 4) (sawtooth x)) := rfl

private lemma horizontalDisplacement_general_split (T : BinaryTreeTruss) [hT : IsPhysicalTruss T]
    {P w : ℕ} (hP : 1 ≤ P) (hw1 : 1 ≤ w) (hwP : w ≤ 2 ^ P) :
    horizontalDisplacement (T.withLevels P) w = 2 * T.cosAngle * T.sinAngle * T.barLength * (
      (10 * T.barLength ^ 2) / (3 * T.youngModulus * T.inertia * T.inertiaRatio) *
        ∑ i ∈ Finset.Icc 1 P, horizontalOrientationSign P w i * (T.inertiaRatio / 16) ^ i -
      (T.barLength ^ 2 / (T.youngModulus * T.inertia * T.inertiaRatio)) *
        ((1 / (2 : ℝ) ^ (P - 1)) * ∑ i ∈ Finset.Icc 1 P,
          horizontalOrientationSign P w i * (T.inertiaRatio / 8) ^ i) -
      1 / (T.youngModulus * T.area * T.areaRatio) *
        ∑ i ∈ Finset.Icc 1 P, horizontalOrientationSign P w i * (T.areaRatio / 4) ^ i +
      1 / (T.shearModulus * T.shearArea * T.shearAreaRatio) *
        ∑ i ∈ Finset.Icc 1 P, horizontalOrientationSign P w i * (T.shearAreaRatio / 4) ^ i) := by
  have hTP : IsPhysicalTruss (T.withLevels P) := isPhysicalTruss_withLevels T hP
  rw [horizontalDisplacement_eq_sum (T.withLevels P) hw1 hwP]
  simp only [BinaryTreeTruss.withLevels_levels, BinaryTreeTruss.withLevels_barLength,
    BinaryTreeTruss.withLevels_youngModulus, BinaryTreeTruss.withLevels_shearModulus,
    BinaryTreeTruss.withLevels_inertia, BinaryTreeTruss.withLevels_inertiaRatio,
    BinaryTreeTruss.withLevels_area, BinaryTreeTruss.withLevels_areaRatio,
    BinaryTreeTruss.withLevels_shearArea, BinaryTreeTruss.withLevels_shearAreaRatio,
    BinaryTreeTruss.cosAngle_def, BinaryTreeTruss.sinAngle_def]
  congr 1
  simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    show ∀ c r : ℝ, ∀ i : ℕ, horizontalOrientationSign P w i * (c * r ^ i) =
      c * (horizontalOrientationSign P w i * r ^ i) from fun _ _ _ ↦ by ring, ← Finset.mul_sum]
  ring

/-- Convergence of $H\delta_{P, w_P}^R \to H\delta_\infty^R(x)$ for $1 < a < 16$, $1 < u < 4$,
$1 < v < 4$ along any node sequence $w_P$ with $z^*(w_P) \to x$
(Eq. (58a) [TeX \label{eq:64a}]). -/
theorem tendsto_horizontalDisplacement_of_tendsto_of_not_dyadic (T : BinaryTreeTruss)
    [hT : IsPhysicalTruss T] (ha16 : T.inertiaRatio < 16) (hu4 : T.areaRatio < 4)
    (hv4 : T.shearAreaRatio < 4) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) {w : ℕ → ℕ}
    (hw1 : ∀ P, 1 ≤ P → 1 ≤ w P) (hwP : ∀ P, 1 ≤ P → w P ≤ 2 ^ P)
    (hw : Tendsto (fun P ↦ horizontalNodeCoord P (w P)) atTop (𝓝 x))
    (hnd : ∀ k : ℕ, ¬ ∃ m : ℤ, (2 : ℝ) ^ k * x = m) :
    Tendsto (fun P : ℕ ↦ horizontalDisplacement (T.withLevels P) (w P)) atTop
      (𝓝 (horizontalDisplacementInf T x)) := by
  have ha_pos := IsPhysicalTruss.inertiaRatio_pos T
  have hu_pos := IsPhysicalTruss.areaRatio_pos T
  have hv_pos := IsPhysicalTruss.shearAreaRatio_pos T
  have heq : ∀ᶠ P : ℕ in atTop, horizontalDisplacement (T.withLevels P) (w P) = _ :=
    eventually_atTop.mpr ⟨1, fun P hP ↦
      horizontalDisplacement_general_split T hP (hw1 P hP) (hwP P hP)⟩
  have h1 := (tendsto_signedDyadicGeomSum (r := T.inertiaRatio / 16) (by positivity)
    (by linarith) hx hw hnd).const_mul
    ((10 * T.barLength ^ 2) / (3 * T.youngModulus * T.inertia * T.inertiaRatio))
  have h2 := (tendsto_inv_two_pow_mul_signed ha_pos ha16 w).const_mul
    (T.barLength ^ 2 / (T.youngModulus * T.inertia * T.inertiaRatio))
  have h3 := (tendsto_signedDyadicGeomSum (r := T.areaRatio / 4) (by positivity) (by linarith)
    hx hw hnd).const_mul (1 / (T.youngModulus * T.area * T.areaRatio))
  have h4 := (tendsto_signedDyadicGeomSum (r := T.shearAreaRatio / 4) (by positivity) (by linarith)
    hx hw hnd).const_mul (1 / (T.shearModulus * T.shearArea * T.shearAreaRatio))
  refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
  rw [horizontalDisplacementInf_def]
  convert (((h1.sub h2).sub h3).add h4).const_mul
    (2 * T.cosAngle * T.sinAngle * T.barLength) using 2
  simp only [mul_zero, sub_zero]
  field_simp [hT.youngModulus_pos.ne', hT.inertia_pos.ne', ha_pos.ne', hT.area_pos.ne', hu_pos.ne',
    hT.shearModulus_pos.ne', hT.shearArea_pos.ne', hv_pos.ne',
    (by linarith : 16 - T.inertiaRatio ≠ 0), (by linarith : 1 - T.inertiaRatio / 16 ≠ 0),
    (by linarith : 4 - T.areaRatio ≠ 0), (by linarith : 1 - T.areaRatio / 4 ≠ 0),
    (by linarith : 4 - T.shearAreaRatio ≠ 0), (by linarith : 1 - T.shearAreaRatio / 4 ≠ 0)]
  ring

/-- Convergence of $H\delta_{P, w_P}^R \to H\delta_\infty^R(x)$ along `rightDyadicNodeIndex x P`
for $1 < a < 16, 1 < u < 4, 1 < v < 4$ and all $x \in [0, 1] \setminus \{1/2\}$
(Eq. (58a) [TeX \label{eq:64a}]). -/
theorem tendsto_horizontalDisplacement_rightDyadic (T : BinaryTreeTruss) [hT : IsPhysicalTruss T]
    (ha16 : T.inertiaRatio < 16) (hu4 : T.areaRatio < 4) (hv4 : T.shearAreaRatio < 4)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hx_half : x ≠ 1 / 2) :
    Tendsto (fun P : ℕ ↦ horizontalDisplacement (T.withLevels P) (rightDyadicNodeIndex x P)) atTop
      (𝓝 (horizontalDisplacementInf T x)) := by
  have ha_pos := IsPhysicalTruss.inertiaRatio_pos T
  have hu_pos := IsPhysicalTruss.areaRatio_pos T
  have hv_pos := IsPhysicalTruss.shearAreaRatio_pos T
  have heq : ∀ᶠ P : ℕ in atTop,
      horizontalDisplacement (T.withLevels P) (rightDyadicNodeIndex x P) = _ :=
    eventually_atTop.mpr ⟨1, fun P hP ↦ horizontalDisplacement_general_split T hP
      (rightDyadicNodeIndex_mem_Icc x P).1 (rightDyadicNodeIndex_mem_Icc x P).2⟩
  have h1 := (tendsto_signedDyadicGeomSum_rightDyadic (r := T.inertiaRatio / 16) (by positivity)
    (by linarith) hx hx_half).const_mul
    ((10 * T.barLength ^ 2) / (3 * T.youngModulus * T.inertia * T.inertiaRatio))
  have h2 := (tendsto_inv_two_pow_mul_signed ha_pos ha16 (rightDyadicNodeIndex x)).const_mul
    (T.barLength ^ 2 / (T.youngModulus * T.inertia * T.inertiaRatio))
  have h3 := (tendsto_signedDyadicGeomSum_rightDyadic (r := T.areaRatio / 4) (by positivity)
    (by linarith) hx hx_half).const_mul (1 / (T.youngModulus * T.area * T.areaRatio))
  have h4 := (tendsto_signedDyadicGeomSum_rightDyadic (r := T.shearAreaRatio / 4) (by positivity)
    (by linarith) hx hx_half).const_mul (1 / (T.shearModulus * T.shearArea * T.shearAreaRatio))
  refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
  rw [horizontalDisplacementInf_def]
  convert (((h1.sub h2).sub h3).add h4).const_mul
    (2 * T.cosAngle * T.sinAngle * T.barLength) using 2
  simp only [mul_zero, sub_zero]
  field_simp [hT.youngModulus_pos.ne', hT.inertia_pos.ne', ha_pos.ne', hT.area_pos.ne', hu_pos.ne',
    hT.shearModulus_pos.ne', hT.shearArea_pos.ne', hv_pos.ne',
    (by linarith : 16 - T.inertiaRatio ≠ 0), (by linarith : 1 - T.inertiaRatio / 16 ≠ 0),
    (by linarith : 4 - T.areaRatio ≠ 0), (by linarith : 1 - T.areaRatio / 4 ≠ 0),
    (by linarith : 4 - T.shearAreaRatio ≠ 0), (by linarith : 1 - T.shearAreaRatio / 4 ≠ 0)]
  ring

/-- Convergence of $H\delta_{P, w_P}^R \to H\delta_\infty^R(x)$ at $(a, u, v) = (8, 2, 2)$ for
**all** $x \in [0, 1]$ (including the midpoint $x = 1/2$). -/
theorem tendsto_horizontalDisplacement_rightDyadic_of_eq_eight_two_two (T : BinaryTreeTruss)
    [hT : IsPhysicalTruss T] (ha8 : T.inertiaRatio = 8) (hu2 : T.areaRatio = 2)
    (hv2 : T.shearAreaRatio = 2) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun P : ℕ ↦ horizontalDisplacement (T.withLevels P) (rightDyadicNodeIndex x P)) atTop
      (𝓝 (horizontalDisplacementInf T x)) := by
  have heq : ∀ᶠ P : ℕ in atTop,
      horizontalDisplacement (T.withLevels P) (rightDyadicNodeIndex x P) = _ :=
    eventually_atTop.mpr ⟨1, fun P hP ↦ horizontalDisplacement_general_split T hP
      (rightDyadicNodeIndex_mem_Icc x P).1 (rightDyadicNodeIndex_mem_Icc x P).2⟩
  have h1 := (tendsto_signedDyadicGeomSum_rightDyadic_half hx).const_mul
    ((10 * T.barLength ^ 2) / (3 * T.youngModulus * T.inertia * T.inertiaRatio))
  have h2 := (tendsto_inv_two_pow_mul_signed (by linarith : (0 : ℝ) < T.inertiaRatio)
    (by linarith : T.inertiaRatio < 16) (rightDyadicNodeIndex x)).const_mul
    (T.barLength ^ 2 / (T.youngModulus * T.inertia * T.inertiaRatio))
  have h3 := (tendsto_signedDyadicGeomSum_rightDyadic_half hx).const_mul
    (1 / (T.youngModulus * T.area * T.areaRatio))
  have h4 := (tendsto_signedDyadicGeomSum_rightDyadic_half hx).const_mul
    (1 / (T.shearModulus * T.shearArea * T.shearAreaRatio))
  rw [ha8] at heq h2
  rw [hu2, hv2] at heq
  refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
  rw [horizontalDisplacementInf_def]
  have heq1 : (fun P : ℕ ↦
      2 * T.cosAngle * T.sinAngle * T.barLength *
        (10 * T.barLength ^ 2 / (3 * T.youngModulus * T.inertia * 8) *
              ∑ i ∈ Finset.Icc 1 P,
                horizontalOrientationSign P (rightDyadicNodeIndex x P) i * (8 / 16 : ℝ) ^ i -
            T.barLength ^ 2 / (T.youngModulus * T.inertia * 8) *
              (1 / (2 : ℝ) ^ (P - 1) * ∑ i ∈ Finset.Icc 1 P,
                horizontalOrientationSign P (rightDyadicNodeIndex x P) i * (8 / 8 : ℝ) ^ i) -
          1 / (T.youngModulus * T.area * 2) *
            ∑ i ∈ Finset.Icc 1 P,
              horizontalOrientationSign P (rightDyadicNodeIndex x P) i * (2 / 4 : ℝ) ^ i +
        1 / (T.shearModulus * T.shearArea * 2) *
          ∑ i ∈ Finset.Icc 1 P,
            horizontalOrientationSign P (rightDyadicNodeIndex x P) i * (2 / 4 : ℝ) ^ i)) =
      fun P : ℕ ↦
      2 * T.cosAngle * T.sinAngle * T.barLength *
        (10 * T.barLength ^ 2 / (3 * T.youngModulus * T.inertia * T.inertiaRatio) *
              ∑ i ∈ Finset.Icc 1 P,
                horizontalOrientationSign P (rightDyadicNodeIndex x P) i * (1 / 2 : ℝ) ^ i -
            T.barLength ^ 2 / (T.youngModulus * T.inertia * 8) *
              (1 / (2 : ℝ) ^ (P - 1) * ∑ i ∈ Finset.Icc 1 P,
                horizontalOrientationSign P (rightDyadicNodeIndex x P) i * (8 / 8 : ℝ) ^ i) -
          1 / (T.youngModulus * T.area * T.areaRatio) *
            ∑ i ∈ Finset.Icc 1 P,
              horizontalOrientationSign P (rightDyadicNodeIndex x P) i * (1 / 2 : ℝ) ^ i +
        1 / (T.shearModulus * T.shearArea * T.shearAreaRatio) *
          ∑ i ∈ Finset.Icc 1 P,
            horizontalOrientationSign P (rightDyadicNodeIndex x P) i * (1 / 2 : ℝ) ^ i) := by
    rw [ha8, hu2, hv2]
    simp only [show (8 : ℝ) / 16 = 1 / 2 by norm_num, show (2 : ℝ) / 4 = 1 / 2 by norm_num]
  rw [heq1]
  convert (((h1.sub h2).sub h3).add h4).const_mul
    (2 * T.cosAngle * T.sinAngle * T.barLength) using 2
  rw [ha8, hu2, hv2]
  simp only [show (8 : ℝ) / 16 = 1 / 2 by norm_num, show (2 : ℝ) / 4 = 1 / 2 by norm_num,
    mul_zero, sub_zero]
  field_simp [hT.youngModulus_pos.ne', hT.inertia_pos.ne', hT.area_pos.ne',
    hT.shearModulus_pos.ne', hT.shearArea_pos.ne']; ring

/-- Divergence in the general regime when $a \ge 16$ and $1 < u < 4, 1 < v < 4$ along
`rightDyadicNodeIndex (1 / 3) P` (Eq. (58b) [TeX \label{eq:64b}]). -/
theorem not_convergent_horizontalDisplacement_third_of_ge_sixteen (T : BinaryTreeTruss)
    [hT : IsPhysicalTruss T] (ha16 : 16 ≤ T.inertiaRatio) (hu4 : T.areaRatio < 4)
    (hv4 : T.shearAreaRatio < 4) :
    ¬ ∃ L : ℝ, Tendsto
      (fun P : ℕ ↦ horizontalDisplacement (T.withLevels P) (rightDyadicNodeIndex (1 / 3) P))
      atTop (𝓝 L) := by
  have ha_pos := IsPhysicalTruss.inertiaRatio_pos T
  have hu_pos := IsPhysicalTruss.areaRatio_pos T
  have hv_pos := IsPhysicalTruss.shearAreaRatio_pos T
  let K : ℝ := 2 * T.cosAngle * T.sinAngle * T.barLength
  let Cb : ℝ := T.barLength ^ 2 / (T.youngModulus * T.inertia * T.inertiaRatio)
  let Cu : ℝ := 1 / (T.youngModulus * T.area * T.areaRatio)
  let Cv : ℝ := 1 / (T.shearModulus * T.shearArea * T.shearAreaRatio)
  have hK_pos : 0 < K := by
    have := T.cosAngle_pos; have := T.sinAngle_pos; have := hT.barLength_pos; positivity
  have hCb_pos : 0 < Cb := by
    have := hT.barLength_pos; have := hT.youngModulus_pos; have := hT.inertia_pos; positivity
  have hthird_mem : (1 / 3 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hthird_ne : (1 / 3 : ℝ) ≠ 1 / 2 := by norm_num
  have huv_even : Tendsto (fun k : ℕ ↦
      -(Cu * ∑ i ∈ Finset.Icc 1 (2 * k), horizontalOrientationSign (2 * k)
          (rightDyadicNodeIndex (1 / 3) (2 * k)) i * (T.areaRatio / 4) ^ i) +
        Cv * ∑ i ∈ Finset.Icc 1 (2 * k), horizontalOrientationSign (2 * k)
          (rightDyadicNodeIndex (1 / 3) (2 * k)) i * (T.shearAreaRatio / 4) ^ i)
      atTop (𝓝 (-(Cu * ((T.areaRatio / 4) / (1 - T.areaRatio / 4) -
          2 * Real.dyadicPowerSeries (T.areaRatio / 4) (sawtooth (1 / 3)))) +
        Cv * ((T.shearAreaRatio / 4) / (1 - T.shearAreaRatio / 4) -
          2 * Real.dyadicPowerSeries (T.shearAreaRatio / 4) (sawtooth (1 / 3))))) := by
    have h2mul : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun _ ha ↦ by omega⟩
    have hu := ((tendsto_signedDyadicGeomSum_rightDyadic (r := T.areaRatio / 4) (by positivity)
      (by linarith) hthird_mem hthird_ne).comp h2mul).const_mul Cu
    have hv := ((tendsto_signedDyadicGeomSum_rightDyadic (r := T.shearAreaRatio / 4)
      (by positivity) (by linarith) hthird_mem hthird_ne).comp h2mul).const_mul Cv
    exact hu.neg.add hv
  rcases eq_or_lt_of_le ha16 with ha_eq | ha_gt
  · have huv_odd : Tendsto (fun k : ℕ ↦
        -(Cu * ∑ i ∈ Finset.Icc 1 (2 * k + 1), horizontalOrientationSign (2 * k + 1)
            (rightDyadicNodeIndex (1 / 3) (2 * k + 1)) i * (T.areaRatio / 4) ^ i) +
          Cv * ∑ i ∈ Finset.Icc 1 (2 * k + 1), horizontalOrientationSign (2 * k + 1)
            (rightDyadicNodeIndex (1 / 3) (2 * k + 1)) i * (T.shearAreaRatio / 4) ^ i)
        atTop (𝓝 (-(Cu * ((T.areaRatio / 4) / (1 - T.areaRatio / 4) -
            2 * Real.dyadicPowerSeries (T.areaRatio / 4) (sawtooth (1 / 3)))) +
          Cv * ((T.shearAreaRatio / 4) / (1 - T.shearAreaRatio / 4) -
            2 * Real.dyadicPowerSeries (T.shearAreaRatio / 4) (sawtooth (1 / 3))))) := by
      have h2mul1 : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
        tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun _ ha ↦ by omega⟩
      have hu := ((tendsto_signedDyadicGeomSum_rightDyadic (r := T.areaRatio / 4) (by positivity)
        (by linarith) hthird_mem hthird_ne).comp h2mul1).const_mul Cu
      have hv := ((tendsto_signedDyadicGeomSum_rightDyadic (r := T.shearAreaRatio / 4)
        (by positivity) (by linarith) hthird_mem hthird_ne).comp h2mul1).const_mul Cv
      exact hu.neg.add hv
    have heven : Tendsto (fun k : ℕ ↦
        horizontalDisplacement (T.withLevels (2 * k)) (rightDyadicNodeIndex (1 / 3) (2 * k)))
        atTop (𝓝 (K * (Cb * (4 / 3) +
          (-(Cu * ((T.areaRatio / 4) / (1 - T.areaRatio / 4) -
              2 * Real.dyadicPowerSeries (T.areaRatio / 4) (sawtooth (1 / 3)))) +
            Cv * ((T.shearAreaRatio / 4) / (1 - T.shearAreaRatio / 4) -
              2 * Real.dyadicPowerSeries (T.shearAreaRatio / 4) (sawtooth (1 / 3))))))) := by
      have hb : Tendsto (fun k : ℕ ↦
          Cb * -((1 / (2 : ℝ) ^ (2 * k - 1)) * ∑ i ∈ Finset.Icc 1 (2 * k),
            horizontalOrientationSign (2 * k) (rightDyadicNodeIndex (1 / 3) (2 * k)) i *
              (2 : ℝ) ^ i))
          atTop (𝓝 (Cb * (4 / 3))) := by
        simpa [show -(Cb * (-4 / 3)) = Cb * (4 / 3) by ring] using
          (tendsto_inv_two_pow_mul_signedThird_two_mul_sixteen.neg.const_mul Cb)
      refine Tendsto.congr' (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
        ((hb.add huv_even).const_mul K)
      dsimp only
      rw [horizontalDisplacement_general_split T (by omega)
          (rightDyadicNodeIndex_mem_Icc (1 / 3) (2 * k)).1
          (rightDyadicNodeIndex_mem_Icc (1 / 3) (2 * k)).2,
        ← ha_eq, show (16 : ℝ) / 16 = 1 by norm_num, signedThird_two_mul_one hk,
        show (16 : ℝ) / 8 = 2 by norm_num,
        show Cb = T.barLength ^ 2 / (T.youngModulus * T.inertia * 16) by
          dsimp [Cb]; rw [← ha_eq]]
      dsimp [K, Cu, Cv]; ring
    have hodd : Tendsto (fun k : ℕ ↦
        horizontalDisplacement (T.withLevels (2 * k + 1))
          (rightDyadicNodeIndex (1 / 3) (2 * k + 1)))
        atTop (𝓝 (K * (Cb * (-2 / 3) +
          (-(Cu * ((T.areaRatio / 4) / (1 - T.areaRatio / 4) -
              2 * Real.dyadicPowerSeries (T.areaRatio / 4) (sawtooth (1 / 3)))) +
            Cv * ((T.shearAreaRatio / 4) / (1 - T.shearAreaRatio / 4) -
              2 * Real.dyadicPowerSeries (T.shearAreaRatio / 4) (sawtooth (1 / 3))))))) := by
      have hb : Tendsto (fun k : ℕ ↦
          Cb * ((10 : ℝ) / 3 * (-1) - (1 / (2 : ℝ) ^ ((2 * k + 1) - 1)) *
            ∑ i ∈ Finset.Icc 1 (2 * k + 1), horizontalOrientationSign (2 * k + 1)
              (rightDyadicNodeIndex (1 / 3) (2 * k + 1)) i * (2 : ℝ) ^ i))
          atTop (𝓝 (Cb * (-2 / 3))) := by
        have ht := ((tendsto_const_nhds (x := (10 : ℝ) / 3 * (-1))).sub
          tendsto_inv_two_pow_mul_signedThird_two_mul_add_one_sixteen).const_mul Cb
        rwa [show Cb * (10 / 3 * -1 - -8 / 3) = Cb * (-2 / 3) by ring] at ht
      refine Tendsto.congr' (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
        ((hb.add huv_odd).const_mul K)
      dsimp only
      rw [horizontalDisplacement_general_split T (by omega)
          (rightDyadicNodeIndex_mem_Icc (1 / 3) (2 * k + 1)).1
          (rightDyadicNodeIndex_mem_Icc (1 / 3) (2 * k + 1)).2,
        ← ha_eq, show (16 : ℝ) / 16 = 1 by norm_num, signedThird_two_mul_add_one_one hk,
        show (16 : ℝ) / 8 = 2 by norm_num,
        show Cb = T.barLength ^ 2 / (T.youngModulus * T.inertia * 16) by
          dsimp [Cb]; rw [← ha_eq]]
      dsimp [K, Cu, Cv]; ring
    exact not_convergent_of_even_odd_ne heven hodd fun h ↦ by
      have hc : Cb * (4 / 3) = Cb * (-2 / 3) := by
        have := mul_left_cancel₀ hK_pos.ne' h; linarith
      linarith [mul_left_cancel₀ hCb_pos.ne' hc]
  · have heven : Tendsto (fun k : ℕ ↦
        horizontalDisplacement (T.withLevels (2 * k)) (rightDyadicNodeIndex (1 / 3) (2 * k)))
        atTop atBot := by
      refine Tendsto.congr' (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
        (((tendsto_bending_third_even_of_gt_sixteen ha_gt).const_mul_atBot hCb_pos).atBot_add
          huv_even |>.const_mul_atBot hK_pos)
      dsimp only
      rw [horizontalDisplacement_general_split T (by omega)
        (rightDyadicNodeIndex_mem_Icc (1 / 3) (2 * k)).1
        (rightDyadicNodeIndex_mem_Icc (1 / 3) (2 * k)).2]
      change _ = K * _
      dsimp [K, Cb, Cu, Cv]; ring
    exact not_convergent_of_even_atBot heven

/-- Divergence in the general regime at $w_P = 1$ whenever $1 < a < 16$ and
$(u \ge 4 \lor v \ge 4)$ without exact axial-shear cancellation
$\neg (u = v \land E A u = G A^* v)$ (Eq. (58b) [TeX \label{eq:64b}]). -/
theorem not_convergent_horizontalDisplacement_at_one_of_no_cancel_ge (T : BinaryTreeTruss)
    [hT : IsPhysicalTruss T] (ha16 : T.inertiaRatio < 16)
    (hge : 4 ≤ T.areaRatio ∨ 4 ≤ T.shearAreaRatio)
    (hne : ¬ (T.areaRatio = T.shearAreaRatio ∧
      T.youngModulus * T.area * T.areaRatio =
        T.shearModulus * T.shearArea * T.shearAreaRatio)) :
    ¬ ∃ L : ℝ, Tendsto (fun P : ℕ ↦ horizontalDisplacement (T.withLevels P) 1) atTop (𝓝 L) := by
  have ha_pos := IsPhysicalTruss.inertiaRatio_pos T
  have hu_pos := IsPhysicalTruss.areaRatio_pos T
  have hv_pos := IsPhysicalTruss.shearAreaRatio_pos T
  let K : ℝ := 2 * T.cosAngle * T.sinAngle * T.barLength
  let Cb : ℝ := T.barLength ^ 2 / (T.youngModulus * T.inertia * T.inertiaRatio)
  let Cu : ℝ := 1 / (T.youngModulus * T.area * T.areaRatio)
  let Cv : ℝ := 1 / (T.shearModulus * T.shearArea * T.shearAreaRatio)
  have hK_pos : 0 < K := by
    have := T.cosAngle_pos; have := T.sinAngle_pos; have := hT.barLength_pos; positivity
  have hCu_pos : 0 < Cu := by have := hT.youngModulus_pos; have := hT.area_pos; positivity
  have hCv_pos : 0 < Cv := by have := hT.shearModulus_pos; have := hT.shearArea_pos; positivity
  have hne_pair : ¬ (T.areaRatio / 4 = T.shearAreaRatio / 4 ∧ Cu = Cv) := by
    rintro ⟨h1, h2⟩
    refine hne ⟨by linarith, ?_⟩
    dsimp [Cu, Cv] at h2
    field_simp [hT.youngModulus_pos.ne', hT.area_pos.ne', hu_pos.ne',
      hT.shearModulus_pos.ne', hT.shearArea_pos.ne', hv_pos.ne'] at h2
    exact h2.symm
  have huv_norm : Tendsto (fun P : ℕ ↦
      |-(Cu * geomSumIcc (T.areaRatio / 4) P) + Cv * geomSumIcc (T.shearAreaRatio / 4) P|)
      atTop atTop := by
    simp_rw [show ∀ P : ℕ,
        -(Cu * geomSumIcc (T.areaRatio / 4) P) + Cv * geomSumIcc (T.shearAreaRatio / 4) P =
          -(Cu * geomSumIcc (T.areaRatio / 4) P - Cv * geomSumIcc (T.shearAreaRatio / 4) P)
        from fun _ ↦ by ring, abs_neg]
    exact tendsto_sub_geomSumIcc_norm_atTop hCu_pos hCv_pos (by positivity) (by positivity)
      (by rcases hge with h | h <;> [left; right] <;> linarith) hne_pair
  have hb_lim := (tendsto_bending_at_one_of_lt_sixteen ha_pos ha16).const_mul Cb
  have hnorm : Tendsto (fun P : ℕ ↦ |horizontalDisplacement (T.withLevels P) 1|) atTop atTop := by
    have heq : ∀ᶠ P : ℕ in atTop,
        |horizontalDisplacement (T.withLevels P) 1| =
          K * |(Cb * ((10 : ℝ) / 3 * geomSumIcc (T.inertiaRatio / 16) P -
              (1 / (2 : ℝ) ^ (P - 1)) * geomSumIcc (T.inertiaRatio / 8) P)) +
            (-(Cu * geomSumIcc (T.areaRatio / 4) P) +
              Cv * geomSumIcc (T.shearAreaRatio / 4) P)| := by
      filter_upwards [eventually_ge_atTop 1] with P hP
      rw [horizontalDisplacement_general_split T hP le_rfl Nat.one_le_two_pow,
        sum_orientationSign_one_mul_pow, sum_orientationSign_one_mul_pow,
        sum_orientationSign_one_mul_pow, sum_orientationSign_one_mul_pow]
      have hinner :
          (10 * T.barLength ^ 2) / (3 * T.youngModulus * T.inertia * T.inertiaRatio) *
              geomSumIcc (T.inertiaRatio / 16) P -
            Cb * ((1 / (2 : ℝ) ^ (P - 1)) * geomSumIcc (T.inertiaRatio / 8) P) -
            Cu * geomSumIcc (T.areaRatio / 4) P +
            Cv * geomSumIcc (T.shearAreaRatio / 4) P =
            Cb * ((10 : ℝ) / 3 * geomSumIcc (T.inertiaRatio / 16) P -
                (1 / (2 : ℝ) ^ (P - 1)) * geomSumIcc (T.inertiaRatio / 8) P) +
              (-(Cu * geomSumIcc (T.areaRatio / 4) P) +
                Cv * geomSumIcc (T.shearAreaRatio / 4) P) := by
        dsimp [Cb]; ring
      change |K * _| = _
      rw [hinner, abs_mul, abs_of_pos hK_pos]
    refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm)
      ((tendsto_atTop_mono (fun P ↦ ?_)
        (huv_norm.atTop_add hb_lim.abs.neg)).const_mul_atTop hK_pos)
    have htri := abs_add_le
      (Cb * ((10 : ℝ) / 3 * geomSumIcc (T.inertiaRatio / 16) P -
          (1 / (2 : ℝ) ^ (P - 1)) * geomSumIcc (T.inertiaRatio / 8) P) +
        (-(Cu * geomSumIcc (T.areaRatio / 4) P) + Cv * geomSumIcc (T.shearAreaRatio / 4) P))
      (-(Cb * ((10 : ℝ) / 3 * geomSumIcc (T.inertiaRatio / 16) P -
          (1 / (2 : ℝ) ^ (P - 1)) * geomSumIcc (T.inertiaRatio / 8) P)))
    have hsimp :
        (Cb * ((10 : ℝ) / 3 * geomSumIcc (T.inertiaRatio / 16) P -
            (1 / (2 : ℝ) ^ (P - 1)) * geomSumIcc (T.inertiaRatio / 8) P) +
          (-(Cu * geomSumIcc (T.areaRatio / 4) P) + Cv * geomSumIcc (T.shearAreaRatio / 4) P)) +
        -(Cb * ((10 : ℝ) / 3 * geomSumIcc (T.inertiaRatio / 16) P -
            (1 / (2 : ℝ) ^ (P - 1)) * geomSumIcc (T.inertiaRatio / 8) P)) =
          -(Cu * geomSumIcc (T.areaRatio / 4) P) + Cv * geomSumIcc (T.shearAreaRatio / 4) P := by
      ring
    rw [hsimp, abs_neg] at htri; linarith
  exact not_convergent_of_norm_atTop hnorm

private lemma not_convergent_of_div_atTop {f g : ℕ → ℝ} {L₀ : ℝ}
    (hg : Tendsto g atTop atTop) (hf : Tendsto (fun P : ℕ ↦ f P / g P) atTop (𝓝 L₀))
    (hL₀ : L₀ ≠ 0) : ¬ ∃ L : ℝ, Tendsto f atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hg0 : Tendsto (fun P ↦ (g P)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hg
  have h0 : Tendsto (fun P ↦ f P / g P) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hL.mul hg0
  exact hL₀ (tendsto_nhds_unique hf h0)

private lemma ha_tendsto_geomSumIcc_of_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (geomSumIcc r) atTop (𝓝 (r / (1 - r))) := by
  rw [show geomSumIcc r = fun P : ℕ ↦ r * (1 - r ^ P) / (1 - r) from
    funext (geomSumIcc_eq_of_ne hr1.ne)]
  simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)).const_mul r).div_const (1 - r)

private lemma tendsto_geomSumIcc_div_natCast_of_le_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    Tendsto (fun P : ℕ ↦ geomSumIcc r P / (P : ℝ)) atTop (𝓝 (if r = 1 then 1 else 0)) := by
  rcases eq_or_lt_of_le hr1 with rfl | hr1'
  · simp only [↓reduceIte]
    refine Tendsto.congr' (eventually_atTop.mpr ⟨1, fun P hP ↦ ?_⟩) tendsto_const_nhds
    dsimp only; rw [geomSumIcc_one, div_self (Nat.cast_ne_zero.mpr (by omega))]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr1'.ne]
    simpa [div_eq_mul_inv] using (ha_tendsto_geomSumIcc_of_lt_one hr0 hr1').mul
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)

private lemma exists_tendsto_signedThird_even_odd {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∃ Lₑ Lₒ : ℝ,
      Tendsto (fun k : ℕ ↦ ∑ i ∈ Finset.Icc 1 (2 * k),
        horizontalOrientationSign (2 * k) (rightDyadicNodeIndex (1 / 3) (2 * k)) i * r ^ i)
        atTop (𝓝 Lₑ) ∧
      Tendsto (fun k : ℕ ↦ ∑ i ∈ Finset.Icc 1 (2 * k + 1),
        horizontalOrientationSign (2 * k + 1)
          (rightDyadicNodeIndex (1 / 3) (2 * k + 1)) i * r ^ i)
        atTop (𝓝 Lₒ) ∧
      Lₑ - Lₒ = if r = 1 then 1 else 0 := by
  rcases eq_or_lt_of_le hr1 with rfl | hr1'
  · refine ⟨0, -1, ?_, ?_, by simp⟩
    · refine Tendsto.congr' (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩) tendsto_const_nhds
      dsimp only; exact (signedThird_two_mul_one hk).symm
    · refine Tendsto.congr' (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩) tendsto_const_nhds
      dsimp only; exact (signedThird_two_mul_add_one_one hk).symm
  · let L : ℝ := r / (1 - r) - 2 * Real.dyadicPowerSeries r (sawtooth (1 / 3))
    have hL := tendsto_signedDyadicGeomSum_rightDyadic hr0 hr1'
      ⟨by norm_num, by norm_num⟩ (by norm_num : (1 / 3 : ℝ) ≠ 1 / 2)
    exact ⟨L, L, hL.comp tendsto_two_mul_atTop, hL.comp tendsto_two_mul_add_one_atTop,
      by simp [hr1'.ne]⟩

private lemma tendsto_geomSumIcc_div_pow {r R : ℝ} (hr0 : 0 ≤ r) (hR : 1 < R) (hrR : r ≤ R) :
    Tendsto (fun P : ℕ ↦ geomSumIcc r P / R ^ P) atTop (𝓝 (if r = R then R / (R - 1) else 0)) := by
  have hR_pos : 0 < R := by linarith
  have hinv_lim : Tendsto (fun P : ℕ ↦ (1 / R) ^ P) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one hR_pos).mpr hR)
  rcases eq_or_lt_of_le hrR with hr_eq | hrR'
  · simp only [hr_eq, ↓reduceIte]
    have heq : ∀ P : ℕ,
        geomSumIcc R P / R ^ P = (R / (R - 1)) * (1 - (1 / R) ^ P) := fun P ↦ by
      have hRP : R ^ P ≠ 0 := by positivity
      rw [geomSumIcc_eq_of_one_lt hR, one_div_pow]
      field_simp [hRP, (by linarith : R - 1 ≠ 0)]
    simp_rw [heq]
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv_lim).const_mul (R / (R - 1))
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrR'.ne]
    rcases lt_trichotomy r 1 with hr1 | rfl | hr1
    · have h1 := ha_tendsto_geomSumIcc_of_lt_one hr0 hr1
      have h2 : Tendsto (fun P : ℕ ↦ (R ^ P)⁻¹) atTop (𝓝 0) := by
        simpa [one_div_pow] using hinv_lim
      simpa [div_eq_mul_inv] using h1.mul h2
    · simp_rw [geomSumIcc_one]
      simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 hR
    · have hrR1 : r / R < 1 := (div_lt_one hR_pos).mpr hrR'
      have heq : ∀ P : ℕ,
          geomSumIcc r P / R ^ P = (r / (r - 1)) * ((r / R) ^ P - (1 / R) ^ P) := fun P ↦ by
        have hRP : R ^ P ≠ 0 := by positivity
        rw [geomSumIcc_eq_of_one_lt hr1, div_pow, one_div_pow]
        field_simp [hRP, (by linarith : r - 1 ≠ 0)]
      simp_rw [heq]
      have hlim := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hrR1).sub
        hinv_lim).const_mul (r / (r - 1))
      simpa using hlim

private lemma tendsto_signed_at_two_div_pow {r R : ℝ} (hr0 : 0 ≤ r) (hR : 1 < R) (hrR : r ≤ R) :
    Tendsto (fun P : ℕ ↦
      (∑ i ∈ Finset.Icc 1 P, horizontalOrientationSign P 2 i * r ^ i) / R ^ P)
      atTop (𝓝 (if r = R then (2 - R) / (R - 1) else 0)) := by
  have hR_pos : 0 < R := by linarith
  have hinv_lim : Tendsto (fun P : ℕ ↦ (1 / R) ^ P) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one hR_pos).mpr hR)
  by_cases hr1 : r = 1
  · subst hr1
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hR.ne]
    have heq : ∀ᶠ P : ℕ in atTop,
        (∑ i ∈ Finset.Icc 1 P, horizontalOrientationSign P 2 i * (1 : ℝ) ^ i) / R ^ P =
          (P : ℝ) / R ^ P - 2 * (1 / R) ^ P := by
      filter_upwards [eventually_ge_atTop 2] with P hP
      have hsplit : Finset.Icc 1 P = insert P (Finset.Icc 1 (P - 1)) := by
        ext i; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hnotmem : P ∉ Finset.Icc 1 (P - 1) := by simp only [Finset.mem_Icc]; omega
      have hpre : ∑ i ∈ Finset.Icc 1 (P - 1), horizontalOrientationSign P 2 i * (1 : ℝ) ^ i =
          (P : ℝ) - 1 := by
        have hsum : ∑ i ∈ Finset.Icc 1 (P - 1), horizontalOrientationSign P 2 i * (1 : ℝ) ^ i =
            geomSumIcc 1 (P - 1) := by
          rw [geomSumIcc_def]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi_mem := Finset.mem_Icc.mp hi
          rw [orientationSign_at_two_eq hP hi_mem.1 (by omega), ite_eq_right (by omega), one_mul]
        rw [hsum, geomSumIcc_one, Nat.cast_sub (by omega), Nat.cast_one]
      rw [hsplit, Finset.sum_insert hnotmem, orientationSign_at_two_eq hP (by omega) le_rfl,
        ite_eq_left rfl, one_pow, mul_one, hpre, one_div_pow]
      have hRP : R ^ P ≠ 0 := by positivity
      field_simp [hRP]; ring
    refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
    simpa using (tendsto_pow_const_div_const_pow_of_one_lt 1 hR).sub (hinv_lim.const_mul 2)
  · have heq : ∀ᶠ P : ℕ in atTop,
        (∑ i ∈ Finset.Icc 1 P, horizontalOrientationSign P 2 i * r ^ i) / R ^ P =
          ((2 - r) / (r - 1)) * (r / R) ^ P - (r / (r - 1)) * (1 / R) ^ P := by
      filter_upwards [eventually_ge_atTop 2] with P hP
      have hRP : R ^ P ≠ 0 := by positivity
      rw [sum_orientationSign_two_mul_pow hP hr1, div_pow, one_div_pow]
      field_simp [hRP, sub_ne_zero.mpr hr1]
    refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
    rcases eq_or_lt_of_le hrR with hr_eq | hrR'
    · simp only [hr_eq, ↓reduceIte, div_self hR_pos.ne', one_pow, mul_one]
      simpa using tendsto_const_nhds.sub (hinv_lim.const_mul (R / (R - 1)))
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrR'.ne]
      have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        ((div_lt_one hR_pos).mpr hrR')).const_mul ((2 - r) / (r - 1))
      simpa using h1.sub (hinv_lim.const_mul (r / (r - 1)))

private lemma tendsto_inv_two_pow_geomSumIcc_two_mul_div_pow {M R : ℝ} (hM1 : 1 ≤ M)
    (hR : 1 < R) (hMR : M ≤ R) :
    Tendsto (fun P : ℕ ↦ ((1 / (2 : ℝ) ^ (P - 1)) * geomSumIcc (2 * M) P) / R ^ P)
      atTop (𝓝 (if M = R then 4 * R / (2 * R - 1) else 0)) := by
  have hR_pos : 0 < R := by linarith
  have h2R_lim : Tendsto (fun P : ℕ ↦ (1 / (2 * R)) ^ P) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      ((div_lt_one (by positivity)).mpr (by linarith))
  have heq : ∀ᶠ P : ℕ in atTop,
      ((1 / (2 : ℝ) ^ (P - 1)) * geomSumIcc (2 * M) P) / R ^ P =
        (4 * M / (2 * M - 1)) * ((M / R) ^ P - (1 / (2 * R)) ^ P) := by
    filter_upwards [eventually_ge_atTop 1] with P hP
    have h2P1 : (2 : ℝ) ^ (P - 1) ≠ 0 := by positivity
    have hRP : R ^ P ≠ 0 := by positivity
    rw [geomSumIcc_eq_of_one_lt (by linarith : 1 < 2 * M), mul_pow, div_pow, div_pow, mul_pow,
      one_pow, two_pow_eq_two_mul_pred hP]
    field_simp [h2P1, hRP, (by linarith : 2 * M - 1 ≠ 0)]; ring
  refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
  rcases eq_or_lt_of_le hMR with hM_eq | hMR'
  · simp only [hM_eq, ↓reduceIte, div_self hR_pos.ne', one_pow]
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h2R_lim).const_mul (4 * R / (2 * R - 1))
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hMR'.ne]
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      ((div_lt_one hR_pos).mpr hMR')).sub h2R_lim
    simpa using h1.const_mul (4 * M / (2 * M - 1))

private lemma tendsto_inv_two_pow_signed_at_two_two_mul_div_pow {M R : ℝ} (hM1 : 1 ≤ M)
    (hR : 1 < R) (hMR : M ≤ R) :
    Tendsto (fun P : ℕ ↦
      ((1 / (2 : ℝ) ^ (P - 1)) *
        ∑ i ∈ Finset.Icc 1 P, horizontalOrientationSign P 2 i * (2 * M) ^ i) / R ^ P)
      atTop (𝓝 (if M = R then 4 * (1 - R) / (2 * R - 1) else 0)) := by
  have hR_pos : 0 < R := by linarith
  have h2R_lim : Tendsto (fun P : ℕ ↦ (1 / (2 * R)) ^ P) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      ((div_lt_one (by positivity)).mpr (by linarith))
  have heq : ∀ᶠ P : ℕ in atTop,
      ((1 / (2 : ℝ) ^ (P - 1)) *
        ∑ i ∈ Finset.Icc 1 P, horizontalOrientationSign P 2 i * (2 * M) ^ i) / R ^ P =
        (4 * (1 - M) / (2 * M - 1)) * (M / R) ^ P -
          (4 * M / (2 * M - 1)) * (1 / (2 * R)) ^ P := by
    filter_upwards [eventually_ge_atTop 2] with P hP
    have h2P1 : (2 : ℝ) ^ (P - 1) ≠ 0 := by positivity
    have hRP : R ^ P ≠ 0 := by positivity
    rw [sum_orientationSign_two_mul_pow hP (by linarith : 2 * M ≠ 1), mul_pow, div_pow, div_pow,
      mul_pow, one_pow, two_pow_eq_two_mul_pred (by omega : 1 ≤ P)]
    field_simp [h2P1, hRP, (by linarith : 2 * M - 1 ≠ 0)]; ring
  refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
  rcases eq_or_lt_of_le hMR with hM_eq | hMR'
  · simp only [hM_eq, ↓reduceIte, div_self hR_pos.ne', one_pow, mul_one]
    simpa using tendsto_const_nhds.sub (h2R_lim.const_mul (4 * R / (2 * R - 1)))
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hMR'.ne]
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      ((div_lt_one hR_pos).mpr hMR')).const_mul (4 * (1 - M) / (2 * M - 1))
    simpa using h1.sub (h2R_lim.const_mul (4 * M / (2 * M - 1)))

private lemma truss_coeff_pos (T : BinaryTreeTruss) [hT : IsPhysicalTruss T] :
    0 < 2 * T.cosAngle * T.sinAngle * T.barLength ∧
    0 < T.barLength ^ 2 / (T.youngModulus * T.inertia * T.inertiaRatio) ∧
    0 < 1 / (T.youngModulus * T.area * T.areaRatio) ∧
    0 < 1 / (T.shearModulus * T.shearArea * T.shearAreaRatio) := by
  have := T.cosAngle_pos; have := T.sinAngle_pos; have := hT.barLength_pos
  have := hT.youngModulus_pos; have := hT.inertia_pos; have := IsPhysicalTruss.inertiaRatio_pos T
  have := hT.area_pos; have := IsPhysicalTruss.areaRatio_pos T
  have := hT.shearModulus_pos; have := hT.shearArea_pos
  have := IsPhysicalTruss.shearAreaRatio_pos T
  exact ⟨by positivity, by positivity, by positivity, by positivity⟩

/-- Universal divergence in the general regime when $a \ge 16$: there exists an admissible node
sequence $w_P \in \{1, \dots, 2^P\}$ whose horizontal displacement fails to converge as
$P \to \infty$ (Eq. (58b) [TeX \label{eq:64b}], covering both cancelling and non-cancelling cases
for $a \ge 16$). -/
theorem exists_not_convergent_horizontalDisplacement_of_ge_sixteen (T : BinaryTreeTruss)
    [hT : IsPhysicalTruss T] (ha16 : 16 ≤ T.inertiaRatio) :
    ∃ w : ℕ → ℕ, (∀ P, 1 ≤ P → 1 ≤ w P ∧ w P ≤ 2 ^ P) ∧
      ¬ ∃ L : ℝ, Tendsto
        (fun P : ℕ ↦ horizontalDisplacement (T.withLevels P) (w P)) atTop (𝓝 L) := by
  obtain ⟨hK_pos, hCb_pos, hCu_pos, hCv_pos⟩ := truss_coeff_pos T
  set K : ℝ := 2 * T.cosAngle * T.sinAngle * T.barLength
  set Cb : ℝ := T.barLength ^ 2 / (T.youngModulus * T.inertia * T.inertiaRatio)
  set Cu : ℝ := 1 / (T.youngModulus * T.area * T.areaRatio)
  set Cv : ℝ := 1 / (T.shearModulus * T.shearArea * T.shearAreaRatio)
  let M : ℝ := T.inertiaRatio / 16
  let ru : ℝ := T.areaRatio / 4
  let rv : ℝ := T.shearAreaRatio / 4
  let R : ℝ := max M (max ru rv)
  have hu_pos := IsPhysicalTruss.areaRatio_pos T
  have hv_pos := IsPhysicalTruss.shearAreaRatio_pos T
  have hM_ge : 1 ≤ M := by dsimp [M]; linarith
  have hM_pos : 0 < M := by linarith
  have hru_pos : 0 < ru := by dsimp [ru]; positivity
  have hrv_pos : 0 < rv := by dsimp [rv]; positivity
  have hMR : M ≤ R := le_max_left _ _
  have hruR : ru ≤ R := le_trans (le_max_left _ _) (le_max_right _ _)
  have hrvR : rv ≤ R := le_trans (le_max_right _ _) (le_max_right _ _)
  have hR_ge : 1 ≤ R := hM_ge.trans hMR
  have hM_def : T.inertiaRatio / 16 = M := rfl
  have h2M_def : T.inertiaRatio / 8 = 2 * M := by dsimp [M]; ring
  have hru_def : T.areaRatio / 4 = ru := rfl
  have hrv_def : T.shearAreaRatio / 4 = rv := rfl
  have h10Cb : (10 * T.barLength ^ 2) / (3 * T.youngModulus * T.inertia * T.inertiaRatio) =
      (10 : ℝ) / 3 * Cb := by dsimp [Cb]; ring
  have hCb_def : T.barLength ^ 2 / (T.youngModulus * T.inertia * T.inertiaRatio) = Cb := rfl
  have hCu_def : 1 / (T.youngModulus * T.area * T.areaRatio) = Cu := rfl
  have hCv_def : 1 / (T.shearModulus * T.shearArea * T.shearAreaRatio) = Cv := rfl
  rcases eq_or_lt_of_le hR_ge with hR_eq | hR_gt
  · have hM_eq : M = 1 := le_antisymm (hMR.trans hR_eq.symm.le) hM_ge
    have hru_le : ru ≤ 1 := hruR.trans hR_eq.symm.le
    have hrv_le : rv ≤ 1 := hrvR.trans hR_eq.symm.le
    have ha_eq : T.inertiaRatio = 16 := by dsimp [M] at hM_eq; linarith
    let s1 : ℝ := (10 : ℝ) / 3 * Cb - (if ru = 1 then Cu else 0) + (if rv = 1 then Cv else 0)
    let d3 : ℝ := 2 * Cb - (if ru = 1 then Cu else 0) + (if rv = 1 then Cv else 0)
    by_cases hs1 : s1 ≠ 0
    · refine ⟨fun _ ↦ 1, fun _ _ ↦ ⟨le_rfl, Nat.one_le_two_pow⟩, ?_⟩
      have heq : ∀ᶠ P : ℕ in atTop,
          horizontalDisplacement (T.withLevels P) 1 / (P : ℝ) =
            K * ((10 : ℝ) / 3 * Cb * (geomSumIcc M P / (P : ℝ)) -
              Cb * (((1 / (2 : ℝ) ^ (P - 1)) * geomSumIcc (2 * M) P) / (P : ℝ)) -
              Cu * (geomSumIcc ru P / (P : ℝ)) +
              Cv * (geomSumIcc rv P / (P : ℝ))) := by
        filter_upwards [eventually_ge_atTop 1] with P hP
        rw [horizontalDisplacement_general_split T hP le_rfl Nat.one_le_two_pow,
          sum_orientationSign_one_mul_pow, sum_orientationSign_one_mul_pow,
          sum_orientationSign_one_mul_pow, sum_orientationSign_one_mul_pow,
          hM_def, h2M_def, hru_def, hrv_def, h10Cb, hCb_def, hCu_def, hCv_def]
        have hPn : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        change (K * _) / (P : ℝ) = _
        field_simp [hPn]
      have hb1 := (tendsto_geomSumIcc_div_natCast_of_le_one hM_pos.le hM_eq.le).const_mul
        ((10 : ℝ) / 3 * Cb)
      have hb2 : Tendsto (fun P : ℕ ↦
          Cb * (((1 / (2 : ℝ) ^ (P - 1)) * geomSumIcc (2 * M) P) / (P : ℝ))) atTop (𝓝 0) := by
        have h2 : Tendsto (fun P : ℕ ↦
            ((1 / (2 : ℝ) ^ (P - 1)) * geomSumIcc (2 * M) P) / (P : ℝ)) atTop (𝓝 0) := by
          have heq2 : ∀ᶠ P : ℕ in atTop,
              ((1 / (2 : ℝ) ^ (P - 1)) * geomSumIcc (2 * M) P) / (P : ℝ) =
                (4 - 4 * (1 / 2 : ℝ) ^ P) * (P : ℝ)⁻¹ := by
            filter_upwards [eventually_ge_atTop 1] with P hP
            have h2P1 : (2 : ℝ) ^ (P - 1) ≠ 0 := by positivity
            rw [hM_eq, show (2 : ℝ) * 1 = 2 by norm_num,
              geomSumIcc_eq_of_one_lt (by norm_num : (1 : ℝ) < 2), one_div_pow,
              two_pow_eq_two_mul_pred hP, div_eq_mul_inv]
            congr 1; field_simp [h2P1]; ring
          refine Tendsto.congr' (heq2.mono fun _ h ↦ h.symm) ?_
          have h4 : Tendsto (fun P : ℕ ↦ (4 : ℝ) - 4 * (1 / 2 : ℝ) ^ P) atTop (𝓝 4) := by
            simpa using tendsto_const_nhds.sub
              ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
                (by norm_num)).const_mul 4)
          simpa using h4.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
        simpa using h2.const_mul Cb
      have hu1 := (tendsto_geomSumIcc_div_natCast_of_le_one hru_pos.le hru_le).const_mul Cu
      have hv1 := (tendsto_geomSumIcc_div_natCast_of_le_one hrv_pos.le hrv_le).const_mul Cv
      have hlim : Tendsto (fun P : ℕ ↦ horizontalDisplacement (T.withLevels P) 1 / (P : ℝ))
          atTop (𝓝 (K * s1)) := by
        refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
        convert (((hb1.sub hb2).sub hu1).add hv1).const_mul K using 2
        simp only [hM_eq, ↓reduceIte]; dsimp [s1]; split_ifs <;> ring
      exact not_convergent_of_div_atTop tendsto_natCast_atTop_atTop hlim
        (mul_ne_zero hK_pos.ne' hs1)
    · have hd3_ne : d3 ≠ 0 := by
        have hs0 : s1 = 0 := not_ne_iff.mp hs1
        dsimp [s1, d3] at *; linarith
      refine ⟨rightDyadicNodeIndex (1 / 3), fun P _ ↦ rightDyadicNodeIndex_mem_Icc (1 / 3) P, ?_⟩
      obtain ⟨Lu_e, Lu_o, hLu_e, hLu_o, hLu_diff⟩ :=
        exists_tendsto_signedThird_even_odd hru_pos.le hru_le
      obtain ⟨Lv_e, Lv_o, hLv_e, hLv_o, hLv_diff⟩ :=
        exists_tendsto_signedThird_even_odd hrv_pos.le hrv_le
      have heven : Tendsto (fun k : ℕ ↦
          horizontalDisplacement (T.withLevels (2 * k)) (rightDyadicNodeIndex (1 / 3) (2 * k)))
          atTop (𝓝 (K * (Cb * (4 / 3) - Cu * Lu_e + Cv * Lv_e))) := by
        have hb : Tendsto (fun k : ℕ ↦
            Cb * -((1 / (2 : ℝ) ^ (2 * k - 1)) * ∑ i ∈ Finset.Icc 1 (2 * k),
              horizontalOrientationSign (2 * k) (rightDyadicNodeIndex (1 / 3) (2 * k)) i *
                (2 : ℝ) ^ i))
            atTop (𝓝 (Cb * (4 / 3))) := by
          simpa [show -(Cb * (-4 / 3)) = Cb * (4 / 3) by ring] using
            tendsto_inv_two_pow_mul_signedThird_two_mul_sixteen.neg.const_mul Cb
        refine Tendsto.congr' (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
          (((hb.sub (hLu_e.const_mul Cu)).add (hLv_e.const_mul Cv)).const_mul K)
        dsimp only
        rw [horizontalDisplacement_general_split T (by omega)
            (rightDyadicNodeIndex_mem_Icc (1 / 3) (2 * k)).1
            (rightDyadicNodeIndex_mem_Icc (1 / 3) (2 * k)).2,
          ha_eq, show (16 : ℝ) / 16 = 1 by norm_num, signedThird_two_mul_one hk,
          show (16 : ℝ) / 8 = 2 by norm_num, hru_def, hrv_def,
          show T.barLength ^ 2 / (T.youngModulus * T.inertia * 16) = Cb by
            dsimp [Cb]; rw [← ha_eq]]
        change K * _ = K * _; ring
      have hodd : Tendsto (fun k : ℕ ↦
          horizontalDisplacement (T.withLevels (2 * k + 1))
            (rightDyadicNodeIndex (1 / 3) (2 * k + 1)))
          atTop (𝓝 (K * (Cb * (-2 / 3) - Cu * Lu_o + Cv * Lv_o))) := by
        have hb : Tendsto (fun k : ℕ ↦
            Cb * ((10 : ℝ) / 3 * (-1) - (1 / (2 : ℝ) ^ ((2 * k + 1) - 1)) *
              ∑ i ∈ Finset.Icc 1 (2 * k + 1), horizontalOrientationSign (2 * k + 1)
                (rightDyadicNodeIndex (1 / 3) (2 * k + 1)) i * (2 : ℝ) ^ i))
            atTop (𝓝 (Cb * (-2 / 3))) := by
          have ht := ((tendsto_const_nhds (x := (10 : ℝ) / 3 * (-1))).sub
            tendsto_inv_two_pow_mul_signedThird_two_mul_add_one_sixteen).const_mul Cb
          rwa [show Cb * (10 / 3 * -1 - -8 / 3) = Cb * (-2 / 3) by ring] at ht
        refine Tendsto.congr' (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
          (((hb.sub (hLu_o.const_mul Cu)).add (hLv_o.const_mul Cv)).const_mul K)
        dsimp only
        rw [horizontalDisplacement_general_split T (by omega)
            (rightDyadicNodeIndex_mem_Icc (1 / 3) (2 * k + 1)).1
            (rightDyadicNodeIndex_mem_Icc (1 / 3) (2 * k + 1)).2,
          ha_eq, show (16 : ℝ) / 16 = 1 by norm_num, signedThird_two_mul_add_one_one hk,
          show (16 : ℝ) / 8 = 2 by norm_num, hru_def, hrv_def,
          show (10 * T.barLength ^ 2) / (3 * T.youngModulus * T.inertia * 16) =
              (10 : ℝ) / 3 * Cb by dsimp [Cb]; rw [← ha_eq]; ring,
          show T.barLength ^ 2 / (T.youngModulus * T.inertia * 16) = Cb by
            dsimp [Cb]; rw [← ha_eq]]
        change K * _ = K * _; ring
      refine not_convergent_of_even_odd_ne heven hodd fun heq_lim ↦ hd3_ne ?_
      have h1 : Cb * (4 / 3) - Cu * Lu_e + Cv * Lv_e =
          Cb * (-2 / 3) - Cu * Lu_o + Cv * Lv_o := mul_left_cancel₀ hK_pos.ne' heq_lim
      have h2 : 2 * Cb - Cu * (Lu_e - Lu_o) + Cv * (Lv_e - Lv_o) = 0 := by linarith
      rw [hLu_diff, hLv_diff] at h2
      dsimp [d3]; split_ifs at h2 ⊢ <;> linarith
  · by_cases hcancel : T.areaRatio = T.shearAreaRatio ∧
        T.youngModulus * T.area * T.areaRatio = T.shearModulus * T.shearArea * T.shearAreaRatio
    · exact ⟨fun _ ↦ 1, fun _ _ ↦ ⟨le_rfl, Nat.one_le_two_pow⟩,
        not_convergent_horizontalDisplacement_cancel_uv_at_one_of_ge_sixteen
          T ha16 hcancel.1 hcancel.2⟩
    · have hne_pair : ¬ (ru = rv ∧ Cu = Cv) := by
        rintro ⟨h1, h2⟩
        refine hcancel ⟨by dsimp [ru, rv] at h1; linarith, ?_⟩
        dsimp [Cu, Cv] at h2
        field_simp [hT.youngModulus_pos.ne', hT.area_pos.ne', hu_pos.ne',
          hT.shearModulus_pos.ne', hT.shearArea_pos.ne', hv_pos.ne'] at h2
        exact h2.symm
      let A : ℝ := (if M = R then (10 : ℝ) / 3 * Cb else 0) -
        (if ru = R then Cu else 0) + (if rv = R then Cv else 0)
      let B : ℝ := if M = R then Cb else 0
      let L₁ : ℝ := A * (R / (R - 1)) - B * (4 * R / (2 * R - 1))
      let L₂ : ℝ := A * ((2 - R) / (R - 1)) - B * (4 * (1 - R) / (2 * R - 1))
      have hL : L₁ ≠ 0 ∨ L₂ ≠ 0 := by
        rcases eq_or_lt_of_le hMR with hMR_eq | hMR_lt
        · have hB : B = Cb := ite_eq_left_iff.mpr fun h ↦ absurd hMR_eq h
          have hcomb : R * L₂ - (2 - R) * L₁ = 4 * R * Cb / (2 * R - 1) := by
            dsimp [L₁, L₂]; rw [hB]
            field_simp [(by linarith : R - 1 ≠ 0), (by linarith : 2 * R - 1 ≠ 0)]; ring
          have hpos : 0 < R * L₂ - (2 - R) * L₁ := by
            rw [hcomb]; exact div_pos (by nlinarith) (by linarith)
          by_contra h; push Not at h
          rw [h.1, h.2, mul_zero, mul_zero, sub_zero] at hpos; linarith
        · have hB : B = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hMR_lt.ne
          have hmax : ru = R ∨ rv = R := by
            have hle : R ≤ max M (max ru rv) := le_rfl
            rcases le_max_iff.mp hle with hRM | hRuv
            · exact absurd hRM (not_le.mpr hMR_lt)
            · rcases le_max_iff.mp hRuv with h1 | h2
              · exact Or.inl (le_antisymm hruR h1)
              · exact Or.inr (le_antisymm hrvR h2)
          have hA : A ≠ 0 := by
            dsimp [A]
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hMR_lt.ne), zero_sub]
            by_cases hru : ru = R <;> by_cases hrv : rv = R
            · simp only [hru, hrv, ↓reduceIte]
              exact fun h ↦ hne_pair ⟨hru.trans hrv.symm, by linarith⟩
            · simp [hru, hrv, hCu_pos.ne']
            · simp [hru, hrv, hCv_pos.ne']
            · rcases hmax with h | h <;> contradiction
          left
          dsimp [L₁]; rw [hB, zero_mul, sub_zero]
          exact mul_ne_zero hA (div_ne_zero (by linarith) (by linarith))
      have hg : Tendsto (fun P : ℕ ↦ K * R ^ P) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt hR_gt).const_mul_atTop hK_pos
      rcases hL with hL1 | hL2
      · have heq1 : ∀ᶠ P : ℕ in atTop,
            horizontalDisplacement (T.withLevels P) 1 / (K * R ^ P) =
              (10 : ℝ) / 3 * Cb * (geomSumIcc M P / R ^ P) -
                Cb * (((1 / (2 : ℝ) ^ (P - 1)) * geomSumIcc (2 * M) P) / R ^ P) -
                Cu * (geomSumIcc ru P / R ^ P) +
                Cv * (geomSumIcc rv P / R ^ P) := by
          filter_upwards [eventually_ge_atTop 1] with P hP
          rw [horizontalDisplacement_general_split T hP le_rfl Nat.one_le_two_pow,
            sum_orientationSign_one_mul_pow, sum_orientationSign_one_mul_pow,
            sum_orientationSign_one_mul_pow, sum_orientationSign_one_mul_pow,
            hM_def, h2M_def, hru_def, hrv_def, h10Cb, hCb_def, hCu_def, hCv_def]
          have hRP : R ^ P ≠ 0 := by positivity
          change (K * _) / (K * R ^ P) = _
          field_simp [hK_pos.ne', hRP]
        have hD1 : Tendsto (fun P : ℕ ↦
            horizontalDisplacement (T.withLevels P) 1 / (K * R ^ P)) atTop (𝓝 L₁) := by
          refine Tendsto.congr' (heq1.mono fun _ h ↦ h.symm) ?_
          have hb1 := (tendsto_geomSumIcc_div_pow hM_pos.le hR_gt hMR).const_mul
            ((10 : ℝ) / 3 * Cb)
          have hb2 := (tendsto_inv_two_pow_geomSumIcc_two_mul_div_pow
            hM_ge hR_gt hMR).const_mul Cb
          have hu1 := (tendsto_geomSumIcc_div_pow hru_pos.le hR_gt hruR).const_mul Cu
          have hv1 := (tendsto_geomSumIcc_div_pow hrv_pos.le hR_gt hrvR).const_mul Cv
          convert ((hb1.sub hb2).sub hu1).add hv1 using 2
          dsimp [L₁, A, B]; split_ifs <;> ring
        exact ⟨fun _ ↦ 1, fun _ _ ↦ ⟨le_rfl, Nat.one_le_two_pow⟩,
          not_convergent_of_div_atTop hg hD1 hL1⟩
      · have heq2 : ∀ᶠ P : ℕ in atTop,
            horizontalDisplacement (T.withLevels P) 2 / (K * R ^ P) =
              (10 : ℝ) / 3 * Cb *
                  ((∑ i ∈ Finset.Icc 1 P, horizontalOrientationSign P 2 i * M ^ i) / R ^ P) -
                Cb * (((1 / (2 : ℝ) ^ (P - 1)) *
                  ∑ i ∈ Finset.Icc 1 P, horizontalOrientationSign P 2 i * (2 * M) ^ i) / R ^ P) -
                Cu *
                  ((∑ i ∈ Finset.Icc 1 P, horizontalOrientationSign P 2 i * ru ^ i) / R ^ P) +
                Cv *
                  ((∑ i ∈ Finset.Icc 1 P, horizontalOrientationSign P 2 i * rv ^ i) / R ^ P) := by
          filter_upwards [eventually_ge_atTop 2] with P hP
          have h2le : 2 ^ 2 ≤ 2 ^ P := Nat.pow_le_pow_right (by decide) hP
          rw [horizontalDisplacement_general_split T (by omega) (by omega) (by omega),
            hM_def, h2M_def, hru_def, hrv_def, h10Cb, hCb_def, hCu_def, hCv_def]
          have hRP : R ^ P ≠ 0 := by positivity
          change (K * _) / (K * R ^ P) = _
          field_simp [hK_pos.ne', hRP]
        have hD2 : Tendsto (fun P : ℕ ↦
            horizontalDisplacement (T.withLevels P) 2 / (K * R ^ P)) atTop (𝓝 L₂) := by
          refine Tendsto.congr' (heq2.mono fun _ h ↦ h.symm) ?_
          have hb1 := (tendsto_signed_at_two_div_pow hM_pos.le hR_gt hMR).const_mul
            ((10 : ℝ) / 3 * Cb)
          have hb2 := (tendsto_inv_two_pow_signed_at_two_two_mul_div_pow
            hM_ge hR_gt hMR).const_mul Cb
          have hu1 := (tendsto_signed_at_two_div_pow hru_pos.le hR_gt hruR).const_mul Cu
          have hv1 := (tendsto_signed_at_two_div_pow hrv_pos.le hR_gt hrvR).const_mul Cv
          convert ((hb1.sub hb2).sub hu1).add hv1 using 2
          dsimp [L₂, A, B]; split_ifs <;> ring
        refine ⟨fun _ ↦ 2, ?_, not_convergent_of_div_atTop hg hD2 hL2⟩
        intro P hP
        refine ⟨by norm_num, ?_⟩
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ P := Nat.pow_le_pow_right (by decide) hP

/-- Universal divergence in the general regime without exact axial-shear cancellation: whenever
$a \ge 16 \lor u \ge 4 \lor v \ge 4$ and $\neg (u = v \land E A u = G A^* v)$, there exists an
admissible node sequence $w_P \in \{1, \dots, 2^P\}$ whose horizontal displacement fails to converge
as $P \to \infty$ (covering the full Eq. (58b) [TeX \label{eq:64b}] regime without cancellations;
only Cancellation Case 3 ($u = v, E A u = G A^* v$) when $a < 16, u = v \ge 4$ escapes divergence
along `rightDyadicNodeIndex`, whereas Cancellation Case 2 ($a = 4u, A = 6 I / (5 L^2)$) still
diverges across $16 \le a \lor 4 \le u \lor 4 \le v$ via
`exists_not_convergent_horizontalDisplacement_cancel_au_of_ge`). -/
theorem exists_not_convergent_horizontalDisplacement_of_no_cancel_ge (T : BinaryTreeTruss)
    [hT : IsPhysicalTruss T]
    (hge : 16 ≤ T.inertiaRatio ∨ 4 ≤ T.areaRatio ∨ 4 ≤ T.shearAreaRatio)
    (hne : ¬ (T.areaRatio = T.shearAreaRatio ∧
      T.youngModulus * T.area * T.areaRatio =
        T.shearModulus * T.shearArea * T.shearAreaRatio)) :
    ∃ w : ℕ → ℕ, (∀ P, 1 ≤ P → 1 ≤ w P ∧ w P ≤ 2 ^ P) ∧
      ¬ ∃ L : ℝ, Tendsto
        (fun P : ℕ ↦ horizontalDisplacement (T.withLevels P) (w P)) atTop (𝓝 L) := by
  by_cases ha16 : 16 ≤ T.inertiaRatio
  · exact exists_not_convergent_horizontalDisplacement_of_ge_sixteen T ha16
  · have ha_lt : T.inertiaRatio < 16 := not_le.mp ha16
    exact ⟨fun _ ↦ 1, fun _ _ ↦ ⟨le_rfl, Nat.one_le_two_pow⟩,
      not_convergent_horizontalDisplacement_at_one_of_no_cancel_ge
        T ha_lt (hge.resolve_left ha16) hne⟩

end InfiniteAsymptotics

end Papers.arxiv_2012_01005
