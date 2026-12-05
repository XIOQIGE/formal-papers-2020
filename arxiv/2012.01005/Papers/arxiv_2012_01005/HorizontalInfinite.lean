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

public import Papers.arxiv_2012_01005.Horizontal

import Mathlib.Analysis.SpecificLimits.Basic


/-!
# Infinite-Level Horizontal Displacements: Cancellation Cases 1–2

This module formalizes the first part of Section 4.3
(`horizontal.tex`, Eqs. (55)–(56b)
[TeX `\label{eq:61}`–`\label{eq:62b}`]) of Rodríguez-Cuadrado and San Martín (`arXiv:2012.01005v1`),
establishing signed geometric summation theorems and analyzing Cancellation Cases 1 and 2 in the
infinite-level limit $P \to \infty$ (Cancellation Case 3 and the general non-cancelling regime are
in `Papers.arxiv_2012_01005.HorizontalAsymptotics`):

- **Cancellation Case 1** ($a = 2v$, $A^*(P) = 2^P E I / (G L^2)$): finite-level elimination
  `horizontalDisplacement_cancel_av_eq` and divergence $A^*(P) \to +\infty$
  (`tendsto_cancel_av_shearArea_atTop`).
- **Cancellation Case 2** ($a = 4u$, $A = \frac{6 I}{5 L^2}$, Eqs. (56a)–(56b)
  [TeX `\label{eq:62a}`–`\label{eq:62b}`]): finite-level elimination
  `horizontalDisplacement_cancel_au_eq`, convergence to the $C_{v/4}(\sigma(x))$
  profile for $1 < a < 16$ and $1 < v < 4$ (`tendsto_horizontalDisplacement_cancel_au_of_tendsto`,
  `tendsto_horizontalDisplacement_cancel_au`, `tendsto_horizontalDisplacement_cancel_au_of_eq_two`),
  boundary convergence at $w_P = 1$ when $a = 16$
  (`tendsto_horizontalDisplacement_cancel_au_at_one_of_eq_sixteen`), and divergence across the
  supercritical regime $a \ge 16 \lor v \ge 4$
  (`not_convergent_horizontalDisplacement_cancel_au_third_of_ge_sixteen`,
  `not_convergent_horizontalDisplacement_cancel_au_at_one_of_gt_sixteen`,
  `not_convergent_horizontalDisplacement_cancel_au_at_one_of_ge_four`,
  `exists_not_convergent_horizontalDisplacement_cancel_au_of_ge`).

## Main declarations

- `geomSumIcc`, `sum_orientationSign_mul_pow`, `tendsto_signedDyadicGeomSum_rightDyadic`,
  `tendsto_signedDyadicGeomSum_rightDyadic_half`
- `horizontalDisplacement_cancel_av_eq`, `tendsto_cancel_av_shearArea_atTop`
- `horizontalDisplacement_cancel_au_eq`, `tendsto_horizontalDisplacement_cancel_au_of_tendsto`,
  `tendsto_horizontalDisplacement_cancel_au`, `tendsto_horizontalDisplacement_cancel_au_of_eq_two`,
  `tendsto_horizontalDisplacement_cancel_au_at_one_of_eq_sixteen`,
  `not_convergent_horizontalDisplacement_cancel_au_third_of_ge_sixteen`,
  `not_convergent_horizontalDisplacement_cancel_au_at_one_of_gt_sixteen`,
  `not_convergent_horizontalDisplacement_cancel_au_at_one_of_ge_four`,
  `exists_not_convergent_horizontalDisplacement_cancel_au_of_ge`

## Source correspondence

- `horizontal.tex` (Section 4.3, Eqs. (55)–(56b)
  [TeX `\label{eq:61}`–`\label{eq:62b}`]).

## Formalization Notes

- **Eq. (56b) [TeX `\label{eq:62b}`]** ($a = 4u$, $A = \frac{6 I}{5 L^2}$): claims divergence
  whenever $a \ge 16$ or $v \ge 4$. At $a = 16$ with $1 < v < 4$, the node sequence $w_P = 1$
  ($z_P^*(1) = 0$) converges to $\frac{2 c s L}{G A^* (4 - v)} - \frac{c s L^3}{2 E I}$
  (`tendsto_horizontalDisplacement_cancel_au_at_one_of_eq_sixteen`), whereas
  `rightDyadicNodeIndex (1 / 3) P` diverges
  (`not_convergent_horizontalDisplacement_cancel_au_third_of_ge_sixteen`).
-/

@[expose] public section

open Filter MeasureTheory Topology

namespace Papers.arxiv_2012_01005

/-! ### Geometric and Signed-Dyadic Summation Helpers -/

section InfiniteLimits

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

/-- Finite geometric sum $\sum_{i=1}^P r^i$. -/
noncomputable def geomSumIcc (r : ℝ) (P : ℕ) : ℝ := ∑ i ∈ Finset.Icc 1 P, r ^ i

/-- Definitional unfolding of `geomSumIcc`. -/
theorem geomSumIcc_def (r : ℝ) (P : ℕ) :
    geomSumIcc r P = ∑ i ∈ Finset.Icc 1 P, r ^ i := rfl

/-- Closed form of `geomSumIcc r P` for $r \ne 1$. -/
theorem geomSumIcc_eq_of_ne {r : ℝ} (hr : r ≠ 1) (P : ℕ) :
    geomSumIcc r P = r * (1 - r ^ P) / (1 - r) := sum_Icc_one_pow hr P

/-- Evaluation of `geomSumIcc 1 P`. -/
@[simp]
theorem geomSumIcc_one (P : ℕ) : geomSumIcc 1 P = P := by simp [geomSumIcc_def]

private lemma two_pow_eq_two_mul_pred {P : ℕ} (hP : 1 ≤ P) :
    (2 : ℝ) ^ P = 2 * (2 : ℝ) ^ (P - 1) := by
  have hnat : 2 ^ P = 2 * 2 ^ (P - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hP, pow_succ']
  exact_mod_cast hnat

private lemma tendsto_geomSumIcc_of_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (geomSumIcc r) atTop (𝓝 (r / (1 - r))) := by
  rw [show geomSumIcc r = fun P : ℕ ↦ r * (1 - r ^ P) / (1 - r) from
    funext (geomSumIcc_eq_of_ne hr1.ne)]
  simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)).const_mul r).div_const (1 - r)

private lemma tendsto_inv_two_pow_mul_geomSumIcc {r : ℝ} (hr0 : 0 ≤ r) (hr2 : r < 2) :
    Tendsto (fun P : ℕ ↦ (1 / (2 : ℝ) ^ (P - 1)) * geomSumIcc r P) atTop (𝓝 0) := by
  rcases le_or_gt r 1 with hr1 | hr1
  · have hbound : ∀ᶠ P : ℕ in atTop,
        ‖(1 / (2 : ℝ) ^ (P - 1)) * geomSumIcc r P‖ ≤ 4 * (3 / 4 : ℝ) ^ P := by
      filter_upwards [eventually_ge_atTop 1] with P hP
      have hgeom_nonneg : 0 ≤ geomSumIcc r P := Finset.sum_nonneg fun i _ ↦ pow_nonneg hr0 i
      have hgeom_le : geomSumIcc r P ≤ (P : ℝ) :=
        (Finset.sum_le_sum fun i _ ↦ (pow_le_one₀ hr0 hr1).trans_eq (one_pow i).symm).trans_eq
          (geomSumIcc_one P)
      have hP_le : (P : ℝ) ≤ 2 * (3 / 2 : ℝ) ^ P := by
        have := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 2) P; norm_num at this; linarith
      have h2P1 : (2 : ℝ) ^ (P - 1) ≠ 0 := by positivity
      rw [Real.norm_of_nonneg (by positivity)]
      calc (1 / (2 : ℝ) ^ (P - 1)) * geomSumIcc r P
          ≤ (1 / (2 : ℝ) ^ (P - 1)) * (2 * (3 / 2 : ℝ) ^ P) :=
            mul_le_mul_of_nonneg_left (hgeom_le.trans hP_le) (by positivity)
        _ = 4 * (3 / 4 : ℝ) ^ P := by
            rw [div_pow, div_pow, show (4 : ℝ) ^ P = (2 ^ 2) ^ P by norm_num, ← pow_mul,
              mul_comm 2 P, pow_mul, two_pow_eq_two_mul_pred hP]; field_simp [h2P1]; ring
    exact squeeze_zero_norm' hbound (by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4)
        (by norm_num)).const_mul 4)
  · have heq : ∀ᶠ P : ℕ in atTop,
        (1 / (2 : ℝ) ^ (P - 1)) * geomSumIcc r P =
          (2 * r / (r - 1)) * ((r / 2) ^ P - (2 : ℝ)⁻¹ ^ P) := by
      filter_upwards [eventually_ge_atTop 1] with P hP
      have h2P1 : (2 : ℝ) ^ (P - 1) ≠ 0 := by positivity
      rw [geomSumIcc_eq_of_ne hr1.ne', div_pow, inv_pow, two_pow_eq_two_mul_pred hP]
      field_simp [h2P1, sub_ne_zero.mpr hr1.ne', sub_ne_zero.mpr hr1.ne]; ring
    have hlim : Tendsto (fun P : ℕ ↦ (2 * r / (r - 1)) * ((r / 2) ^ P - (2 : ℝ)⁻¹ ^ P))
        atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := r / 2) (by positivity)
        (by linarith)).sub (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num)
        (by norm_num))).const_mul (2 * r / (r - 1))
    exact hlim.congr' (heq.mono fun _ h ↦ h.symm)

private lemma tendsto_inv_two_pow_mul_dyadicPowerSeriesPartial {a : ℝ} (ha0 : 0 < a)
    (ha16 : a < 16) (y : ℕ → ℝ) :
    Tendsto (fun P : ℕ ↦
      (1 / (2 : ℝ) ^ (P - 1)) * Real.dyadicPowerSeriesPartial P (a / 8) (y P)) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun P ↦ ?_)
    (tendsto_inv_two_pow_mul_geomSumIcc (r := a / 8) (by positivity) (by linarith))
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), Real.dyadicPowerSeriesPartial_def,
    geomSumIcc_def, sum_Icc_one_eq_range]
  refine mul_le_mul_of_nonneg_left
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)) (by positivity)
  rw [abs_mul, abs_of_nonneg (Real.dyadicDigit_nonneg _ _), abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (by positivity) (Real.dyadicDigit_le_one _ _)

private lemma tendsto_dyadicPowerSeriesPartial_sawtooth_of_not_dyadic {t x : ℝ} (ht : |t| < 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) {w : ℕ → ℕ}
    (hw : Tendsto (fun P ↦ horizontalNodeCoord P (w P)) atTop (𝓝 x))
    (hnd : ∀ k : ℕ, ¬ ∃ m : ℤ, (2 : ℝ) ^ k * x = m) :
    Tendsto (fun P : ℕ ↦ Real.dyadicPowerSeriesPartial P t (sawtooth (horizontalNodeCoord P (w P))))
      atTop (𝓝 (Real.dyadicPowerSeries t (sawtooth x))) := by
  have hsaw : Tendsto (fun P : ℕ ↦ sawtooth (horizontalNodeCoord P (w P))) atTop (𝓝 (sawtooth x)) :=
    Real.continuous_distToNat.continuousAt.tendsto.comp hw
  have hx_ne : x ≠ 1 / 2 := fun h ↦ hnd 1 ⟨1, by norm_num [h]⟩
  refine tendsto_dyadicPowerSeriesPartial_of_tendsto_of_not_dyadic ht hsaw tendsto_id fun k ↦ ?_
  rcases lt_or_gt_of_ne hx_ne with hlt | hgt
  · rw [sawtooth_def, Real.distToNat_eq_of_mem_Icc_zero_half ⟨hx.1, hlt.le⟩]; exact hnd k
  · rw [sawtooth_def, Real.distToNat_eq_of_mem_Icc_half_one ⟨hgt.le, hx.2⟩]
    rintro ⟨m, hm⟩; exact hnd k ⟨(2 ^ k : ℤ) - m, by push_cast; linarith⟩

/-- Signed geometric sum identity
$\sum_{i=1}^P (1 - 2\rho_i(\sigma(z^*(w)))) r^i = \sum_{i=1}^P r^i - 2 C_{P, r}(\sigma(z^*(w)))$. -/
theorem sum_orientationSign_mul_pow (P w : ℕ) (r : ℝ) :
    ∑ i ∈ Finset.Icc 1 P, horizontalOrientationSign P w i * r ^ i =
      geomSumIcc r P -
        2 * Real.dyadicPowerSeriesPartial P r (sawtooth (horizontalNodeCoord P w)) := by
  simp_rw [horizontalOrientationSign_def, sub_mul, one_mul, Finset.sum_sub_distrib,
    mul_assoc, ← Finset.mul_sum, sum_Icc_one_dyadicDigit, geomSumIcc_def]

/-- At the left end node $w = 1$, the signed geometric sum reduces to `geomSumIcc r P`. -/
theorem sum_orientationSign_one_mul_pow (P : ℕ) (r : ℝ) :
    ∑ i ∈ Finset.Icc 1 P, horizontalOrientationSign P 1 i * r ^ i = geomSumIcc r P := by
  have hcoord : horizontalNodeCoord P 1 = 0 := by simp [horizontalNodeCoord_def]
  have hsaw : sawtooth 0 = 0 := by simp [sawtooth_def]
  rw [sum_orientationSign_mul_pow, hcoord, hsaw, Real.dyadicPowerSeriesPartial_def]
  simp_rw [Real.dyadicDigit_zero, zero_mul, Finset.sum_const_zero]
  ring

/-- Convergence of the signed geometric sum along any node sequence converging to a non-dyadic
$x \in [0, 1]$ for $0 \le r < 1$. -/
theorem tendsto_signedDyadicGeomSum {r x : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) {w : ℕ → ℕ}
    (hw : Tendsto (fun P ↦ horizontalNodeCoord P (w P)) atTop (𝓝 x))
    (hnd : ∀ k : ℕ, ¬ ∃ m : ℤ, (2 : ℝ) ^ k * x = m) :
    Tendsto (fun P : ℕ ↦ ∑ i ∈ Finset.Icc 1 P, horizontalOrientationSign P (w P) i * r ^ i)
      atTop (𝓝 (r / (1 - r) - 2 * Real.dyadicPowerSeries r (sawtooth x))) := by
  simp_rw [sum_orientationSign_mul_pow]
  exact (tendsto_geomSumIcc_of_lt_one hr0 hr1).sub
    ((tendsto_dyadicPowerSeriesPartial_sawtooth_of_not_dyadic
      (by rw [abs_of_nonneg hr0]; exact hr1) hx hw hnd).const_mul 2)

/-- Convergence of the signed geometric series along `rightDyadicNodeIndex x P` for
$0 \le r < 1$ and $x \in [0, 1] \setminus \{1/2\}$. -/
theorem tendsto_signedDyadicGeomSum_rightDyadic {r x : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hx_half : x ≠ 1 / 2) :
    Tendsto (fun P : ℕ ↦
        ∑ i ∈ Finset.Icc 1 P, horizontalOrientationSign P (rightDyadicNodeIndex x P) i * r ^ i)
      atTop (𝓝 (r / (1 - r) - 2 * Real.dyadicPowerSeries r (sawtooth x))) := by
  simp_rw [sum_orientationSign_mul_pow]
  exact (tendsto_geomSumIcc_of_lt_one hr0 hr1).sub
    ((tendsto_dyadicPowerSeriesPartial_sawtooth_rightDyadic
      (by rw [abs_of_nonneg hr0]; exact hr1) hx hx_half).const_mul 2)

/-- Convergence of the signed geometric series at ratio $r = 1/2$ along `rightDyadicNodeIndex x P`
for **all** $x \in [0, 1]$ (including $x = 1/2$). -/
theorem tendsto_signedDyadicGeomSum_rightDyadic_half {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun P : ℕ ↦ ∑ i ∈ Finset.Icc 1 P,
        horizontalOrientationSign P (rightDyadicNodeIndex x P) i * (1 / 2 : ℝ) ^ i)
      atTop (𝓝 (1 - 2 * Real.dyadicPowerSeries (1 / 2) (sawtooth x))) := by
  simp_rw [sum_orientationSign_mul_pow]
  have h1 := tendsto_geomSumIcc_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  rw [show (1 / 2 : ℝ) / (1 - 1 / 2) = 1 by norm_num] at h1
  exact h1.sub ((tendsto_dyadicPowerSeriesPartial_sawtooth_rightDyadic_half hx).const_mul 2)

/-- Vanishing of the $2^{-(P-1)}$-damped $(a/8)^i$ signed sum for $0 < a < 16$. -/
theorem tendsto_inv_two_pow_mul_signed {a : ℝ} (ha0 : 0 < a) (ha16 : a < 16)
    (w : ℕ → ℕ) :
    Tendsto (fun P : ℕ ↦
      (1 / (2 : ℝ) ^ (P - 1)) *
        ∑ i ∈ Finset.Icc 1 P, horizontalOrientationSign P (w P) i * (a / 8) ^ i) atTop (𝓝 0) := by
  simp_rw [sum_orientationSign_mul_pow, mul_sub, mul_left_comm (1 / (2 : ℝ) ^ _) 2]
  simpa using (tendsto_inv_two_pow_mul_geomSumIcc (r := a / 8) (by positivity) (by linarith)).sub
    ((tendsto_inv_two_pow_mul_dyadicPowerSeriesPartial ha0 ha16
      (fun P ↦ sawtooth (horizontalNodeCoord P (w P)))).const_mul 2)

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

private noncomputable def thirdPartial (k : ℕ) (t : ℝ) : ℝ :=
  if t ^ 2 = 1 then (k : ℝ) else t ^ 2 * (1 - t ^ (2 * k)) / (1 - t ^ 2)

private lemma dyadicPowerSeriesPartial_two_mul_third (k : ℕ) (t : ℝ) :
    Real.dyadicPowerSeriesPartial (2 * k) t (1 / 3) = thirdPartial k t := by
  induction k with
  | zero => simp [thirdPartial]
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Real.dyadicPowerSeriesPartial_succ,
      Real.dyadicPowerSeriesPartial_succ, ih, one_div, Real.dyadicDigit_third,
      Real.dyadicDigit_third, show (Real.thirdBinaryDigits (2 * k) : ℝ) = 0 by
        simp only [Real.thirdBinaryDigits_apply, Nat.mul_mod_right, CharP.cast_eq_zero],
      show (Real.thirdBinaryDigits (2 * k + 1) : ℝ) = 1 by
        simp only [Real.thirdBinaryDigits_apply, Nat.mul_add_mod_self_left, Nat.mod_succ,
          ↓reduceIte, Fin.val_one, Nat.cast_one],
      zero_mul, add_zero, one_mul]
    dsimp [thirdPartial]; split_ifs with ht2
    · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul, ht2, one_pow]; push_cast; linarith
    · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
      field_simp [sub_ne_zero.mpr (Ne.symm ht2)]; ring

private lemma three_dvd_four_pow_sub_one (k : ℕ) : 3 ∣ 4 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih
    have h1 : 1 ≤ 4 ^ k := Nat.one_le_pow _ _ (by decide)
    exact ⟨4 * m + 1, by rw [pow_succ']; omega⟩

private lemma horizontalNodeCoord_two_mul_third {k : ℕ} (hk : 1 ≤ k) :
    horizontalNodeCoord (2 * k) (rightDyadicNodeIndex (1 / 3) (2 * k)) = 1 / 3 := by
  obtain ⟨N, hN⟩ := three_dvd_four_pow_sub_one k
  have h2k : 2 ^ (2 * k) - 1 = 3 * N := by rw [pow_mul]; exact hN
  have h1le : 1 ≤ 2 ^ (2 * k) := Nat.one_le_two_pow
  have hsub_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * k) - 1 :=
    sub_pos.mpr (one_lt_pow₀ one_lt_two (by omega))
  have harg : (1 / 3 : ℝ) * ((2 : ℝ) ^ (2 * k) - 1) = (N : ℝ) := by
    have hcast : ((2 ^ (2 * k) - 1 : ℕ) : ℝ) = ((3 * N : ℕ) : ℝ) := congrArg Nat.cast h2k
    push_cast [Nat.cast_sub h1le] at hcast; linarith
  have hidx : rightDyadicNodeIndex (1 / 3) (2 * k) = N + 1 := by
    rw [rightDyadicNodeIndex_def, ite_eq_left (by norm_num : (1 / 3 : ℝ) < 1 / 2), harg,
      Nat.ceil_natCast]
    exact min_eq_left (by omega)
  rw [horizontalNodeCoord_def, hidx]; push_cast; rw [← harg]; field_simp [hsub_pos.ne']; ring

private def thirdOddDigits (k n : ℕ) : Fin 2 :=
  let m := n % (2 * k + 1)
  if m = 2 * k ∨ m % 2 = 1 then 1 else 0

private lemma sum_thirdOddDigits (k : ℕ) :
    3 * ∑ i ∈ Finset.range (2 * k + 1), (thirdOddDigits k i : ℝ) * (2 : ℝ) ^ (2 * k - i) =
      2 * (4 : ℝ) ^ k + 1 := by
  induction k with
  | zero =>
    have h0 : thirdOddDigits 0 0 = 1 := by decide
    simp [h0]; norm_num
  | succ k ih =>
    have hcongr : ∑ i ∈ Finset.range (2 * k),
        (thirdOddDigits (k + 1) i : ℝ) * (2 : ℝ) ^ (2 * (k + 1) - i) =
        ∑ i ∈ Finset.range (2 * k), 4 * ((thirdOddDigits k i : ℝ) * (2 : ℝ) ^ (2 * k - i)) :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hi_lt := Finset.mem_range.mp hi
        have hd : thirdOddDigits (k + 1) i = thirdOddDigits k i := by
          simp only [thirdOddDigits, Nat.mod_eq_of_lt (by omega : i < 2 * (k + 1) + 1),
            Nat.mod_eq_of_lt (by omega : i < 2 * k + 1),
            show i ≠ 2 * (k + 1) by omega, show i ≠ 2 * k by omega]
        rw [hd, show 2 * (k + 1) - i = (2 * k - i) + 2 by omega, pow_add]; ring
    have h2k1 : thirdOddDigits (k + 1) (2 * k) = 0 := by
      simp [thirdOddDigits, Nat.mod_eq_of_lt (by omega : 2 * k < 2 * (k + 1) + 1),
        show 2 * k ≠ 2 * (k + 1) by omega]
    have h2k0 : thirdOddDigits k (2 * k) = 1 := by
      simp [thirdOddDigits, Nat.mod_eq_of_lt (by omega : 2 * k < 2 * k + 1)]
    have hpre : ∑ i ∈ Finset.range (2 * k + 1),
        (thirdOddDigits (k + 1) i : ℝ) * (2 : ℝ) ^ (2 * (k + 1) - i) =
        4 * (∑ i ∈ Finset.range (2 * k + 1),
          (thirdOddDigits k i : ℝ) * (2 : ℝ) ^ (2 * k - i)) - 4 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, hcongr, h2k1, h2k0]
      simp_rw [mul_add, Finset.mul_sum]; norm_num
    have h1 : thirdOddDigits (k + 1) ((2 * k + 1) + 1) = 1 := by
      simp [thirdOddDigits, show (2 * k + 1) + 1 = 2 * (k + 1) by omega]
    have h2 : thirdOddDigits (k + 1) (2 * k + 1) = 1 := by
      simp [thirdOddDigits, Nat.mod_eq_of_lt (by omega : 2 * k + 1 < 2 * (k + 1) + 1),
        show (2 * k + 1) % 2 = 1 by omega]
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, hpre, h1, h2,
      show 2 * (k + 1) - ((2 * k + 1) + 1) = 0 by omega, pow_zero,
      show 2 * (k + 1) - (2 * k + 1) = 1 by omega, pow_one,
      show (4 : ℝ) ^ (k + 1) = 4 * (4 : ℝ) ^ k by ring]
    norm_num; linarith

private lemma rightDyadicNodeIndex_two_mul_add_one_third (k : ℕ) :
    ∃ N : ℕ, 4 ^ k - 1 = 3 * N ∧
      rightDyadicNodeIndex (1 / 3) (2 * k + 1) = 2 * N + 2 := by
  obtain ⟨N, hN⟩ := three_dvd_four_pow_sub_one k
  have h1le4 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
  have h2pow : (2 : ℝ) ^ (2 * k + 1) = 2 * (4 : ℝ) ^ k := by rw [pow_succ', pow_mul]; norm_num
  have h4cast : (4 : ℝ) ^ k = 3 * (N : ℝ) + 1 := by
    have hc : ((4 ^ k - 1 : ℕ) : ℝ) = ((3 * N : ℕ) : ℝ) := congrArg Nat.cast hN
    push_cast [Nat.cast_sub h1le4] at hc; linarith
  have hceil : ⌈(1 / 3 : ℝ)⌉₊ = 1 :=
    (Nat.ceil_eq_iff (by decide : 1 ≠ 0)).mpr ⟨by norm_num, by norm_num⟩
  refine ⟨N, hN, ?_⟩
  rw [rightDyadicNodeIndex_def, ite_eq_left (by norm_num : (1 / 3 : ℝ) < 1 / 2),
    show (1 / 3 : ℝ) * ((2 : ℝ) ^ (2 * k + 1) - 1) = 1 / 3 + ((2 * N : ℕ) : ℝ) by
      rw [h2pow, h4cast]; push_cast; ring,
    Nat.ceil_add_natCast (by norm_num : (0 : ℝ) ≤ 1 / 3), hceil,
    show 1 + 2 * N + 1 = 2 * N + 2 by omega]
  refine min_eq_left ?_
  have : 4 ^ k = 3 * N + 1 := by omega
  rw [pow_succ', pow_mul]; norm_num; omega

private lemma dyadicPowerSeriesPartial_two_mul_add_one_third {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    Real.dyadicPowerSeriesPartial (2 * k + 1) t
        (horizontalNodeCoord (2 * k + 1) (rightDyadicNodeIndex (1 / 3) (2 * k + 1))) =
      thirdPartial k t + t ^ (2 * k + 1) := by
  have hper : Function.Periodic (thirdOddDigits k) (2 * k + 1) := fun n ↦ by simp [thirdOddDigits]
  have hprop : Real.IsProperDigits (thirdOddDigits k) := fun N ↦ ⟨N * (2 * k + 1),
    Nat.le_mul_of_pos_right N (by omega), by
    have hm : (N * (2 * k + 1)) % (2 * k + 1) = 0 := Nat.mul_mod_left _ _
    simp [thirdOddDigits, hm, show 0 ≠ 2 * k by omega]⟩
  have h2pow : (2 : ℝ) ^ (2 * k + 1) = 2 * (4 : ℝ) ^ k := by rw [pow_succ', pow_mul]; norm_num
  have hof : Real.ofDigits (thirdOddDigits k) =
      (2 * (4 : ℝ) ^ k + 1) / (3 * (2 * (4 : ℝ) ^ k - 1)) := by
    rw [Real.ofDigits_eq_div_of_periodic one_lt_two (by omega : 0 < 2 * k + 1) hper]
    simp_rw [show ∀ i, 2 * k + 1 - 1 - i = 2 * k - i from fun i ↦ by omega]
    simp only [Nat.cast_ofNat]
    have h4gt : (1 : ℝ) < 2 * (4 : ℝ) ^ k := by
      have : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      linarith
    have hsum := sum_thirdOddDigits k
    rw [h2pow]; field_simp [sub_ne_zero.mpr h4gt.ne']; linarith
  obtain ⟨N, hN, hidx⟩ := rightDyadicNodeIndex_two_mul_add_one_third k
  have h1le4 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
  have h4cast : (4 : ℝ) ^ k = 3 * (N : ℝ) + 1 := by
    have hc : ((4 ^ k - 1 : ℕ) : ℝ) = ((3 * N : ℕ) : ℝ) := congrArg Nat.cast hN
    push_cast [Nat.cast_sub h1le4] at hc; linarith
  have hu_eq : horizontalNodeCoord (2 * k + 1) (rightDyadicNodeIndex (1 / 3) (2 * k + 1)) =
      Real.ofDigits (thirdOddDigits k) := by
    rw [horizontalNodeCoord_def, hidx, hof, h2pow, h4cast]; push_cast; field_simp; ring
  have hdig := Real.digits_ofDigits_of_isProperDigits one_lt_two hprop
  have hu_ico := hprop.ofDigits_mem_Ico one_lt_two
  rw [hu_eq, Real.dyadicPowerSeriesPartial_succ]
  have hpre : Real.dyadicPowerSeriesPartial (2 * k) t (Real.ofDigits (thirdOddDigits k)) =
      thirdPartial k t := by
    rw [← dyadicPowerSeriesPartial_two_mul_third k t, Real.dyadicPowerSeriesPartial_def,
      Real.dyadicPowerSeriesPartial_def]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn_lt := Finset.mem_range.mp hn
    rw [Real.dyadicDigit_of_mem_Ico hu_ico, hdig, one_div, Real.dyadicDigit_third]
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · simp only [thirdOddDigits, Real.thirdBinaryDigits_apply,
        Nat.mod_eq_of_lt (by omega : n < 2 * k + 1), show n ≠ 2 * k by omega, h0, zero_ne_one,
        or_self, ↓reduceIte, Fin.val_zero, CharP.cast_eq_zero]
    · simp only [thirdOddDigits, Real.thirdBinaryDigits_apply,
        Nat.mod_eq_of_lt (by omega : n < 2 * k + 1), h1, or_true, ↓reduceIte,
        Fin.val_one, Nat.cast_one]
  rw [hpre, show Real.dyadicDigit (Real.ofDigits (thirdOddDigits k)) (2 * k + 1) = 1 by
    rw [Real.dyadicDigit_of_mem_Ico hu_ico, hdig]
    simp [thirdOddDigits, Nat.mod_eq_of_lt (by omega : 2 * k < 2 * k + 1)], one_mul]

private lemma sawtooth_horizontalNodeCoord_two_mul_add_one_third {k : ℕ} (hk : 1 ≤ k) :
    sawtooth (horizontalNodeCoord (2 * k + 1) (rightDyadicNodeIndex (1 / 3) (2 * k + 1))) =
      horizontalNodeCoord (2 * k + 1) (rightDyadicNodeIndex (1 / 3) (2 * k + 1)) := by
  have hmem := horizontalNodeCoord_mem_Icc (by omega : 1 ≤ 2 * k + 1)
    (rightDyadicNodeIndex_mem_Icc (1 / 3) (2 * k + 1)).1
    (rightDyadicNodeIndex_mem_Icc (1 / 3) (2 * k + 1)).2
  have hle :
      horizontalNodeCoord (2 * k + 1) (rightDyadicNodeIndex (1 / 3) (2 * k + 1)) ≤ 1 / 2 := by
    obtain ⟨N, hN, hidx⟩ := rightDyadicNodeIndex_two_mul_add_one_third k
    have h1le4 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
    have h4cast : (4 : ℝ) ^ k = 3 * (N : ℝ) + 1 := by
      have hc : ((4 ^ k - 1 : ℕ) : ℝ) = ((3 * N : ℕ) : ℝ) := congrArg Nat.cast hN
      push_cast [Nat.cast_sub h1le4] at hc; linarith
    have h2pow : (2 : ℝ) ^ (2 * k + 1) = 2 * (4 : ℝ) ^ k := by rw [pow_succ', pow_mul]; norm_num
    rw [horizontalNodeCoord_def, hidx]; push_cast; rw [h2pow, h4cast]
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
      have h4ge : 4 ≤ 4 ^ k := Nat.le_self_pow (by omega) 4
      have hNnat : 1 ≤ N := by omega
      exact_mod_cast hNnat
    have hden : (0 : ℝ) < 2 * (3 * (N : ℝ) + 1) - 1 := by linarith
    rw [div_le_div_iff₀ hden (by norm_num)]
    linarith [hN1]
  rw [sawtooth_def, Real.distToNat_eq_of_mem_Icc_zero_half ⟨hmem.1, hle⟩]

private lemma signedThird_two_mul {k : ℕ} (hk : 1 ≤ k) (r : ℝ) :
    ∑ i ∈ Finset.Icc 1 (2 * k),
        horizontalOrientationSign (2 * k) (rightDyadicNodeIndex (1 / 3) (2 * k)) i * r ^ i =
      geomSumIcc r (2 * k) - 2 * thirdPartial k r := by
  rw [sum_orientationSign_mul_pow, horizontalNodeCoord_two_mul_third hk,
    show sawtooth (1 / 3 : ℝ) = 1 / 3 by
      rw [sawtooth_def]; exact Real.distToNat_eq_of_mem_Icc_zero_half (by norm_num),
    dyadicPowerSeriesPartial_two_mul_third]

private lemma signedThird_two_mul_add_one {k : ℕ} (hk : 1 ≤ k) (r : ℝ) :
    ∑ i ∈ Finset.Icc 1 (2 * k + 1),
        horizontalOrientationSign (2 * k + 1) (rightDyadicNodeIndex (1 / 3) (2 * k + 1)) i *
          r ^ i =
      geomSumIcc r (2 * k + 1) - 2 * (thirdPartial k r + r ^ (2 * k + 1)) := by
  rw [sum_orientationSign_mul_pow, sawtooth_horizontalNodeCoord_two_mul_add_one_third hk,
    dyadicPowerSeriesPartial_two_mul_add_one_third hk]

/-- At $r = 1$, the even-level signed sum along `rightDyadicNodeIndex (1 / 3)` vanishes. -/
theorem signedThird_two_mul_one {k : ℕ} (hk : 1 ≤ k) :
    ∑ i ∈ Finset.Icc 1 (2 * k),
        horizontalOrientationSign (2 * k) (rightDyadicNodeIndex (1 / 3) (2 * k)) i * (1 : ℝ) ^ i =
      0 := by
  rw [signedThird_two_mul hk 1, geomSumIcc_one]; simp [thirdPartial]

/-- At $r = 1$, the odd-level signed sum along `rightDyadicNodeIndex (1 / 3)` equals $-1$. -/
theorem signedThird_two_mul_add_one_one {k : ℕ} (hk : 1 ≤ k) :
    ∑ i ∈ Finset.Icc 1 (2 * k + 1),
        horizontalOrientationSign (2 * k + 1) (rightDyadicNodeIndex (1 / 3) (2 * k + 1)) i *
          (1 : ℝ) ^ i =
      -1 := by
  rw [signedThird_two_mul_add_one hk 1, geomSumIcc_one]; simp [thirdPartial]; ring

/-- Even-level limit $-4/3$ of the damped $r = 2$ signed sum along
`rightDyadicNodeIndex (1 / 3)`. -/
theorem tendsto_inv_two_pow_mul_signedThird_two_mul_sixteen :
    Tendsto (fun k : ℕ ↦
      (1 / (2 : ℝ) ^ (2 * k - 1)) * ∑ i ∈ Finset.Icc 1 (2 * k),
        horizontalOrientationSign (2 * k) (rightDyadicNodeIndex (1 / 3) (2 * k)) i *
          (2 : ℝ) ^ i) atTop (𝓝 (-4 / 3)) := by
  have heq : ∀ᶠ k : ℕ in atTop,
      (1 / (2 : ℝ) ^ (2 * k - 1)) * ∑ i ∈ Finset.Icc 1 (2 * k),
        horizontalOrientationSign (2 * k) (rightDyadicNodeIndex (1 / 3) (2 * k)) i *
          (2 : ℝ) ^ i = -4 / 3 + (4 / 3) * (1 / 4 : ℝ) ^ k := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [signedThird_two_mul hk 2, geomSumIcc_eq_of_ne (by norm_num : (2 : ℝ) ≠ 1)]
    dsimp [thirdPartial]
    rw [ite_eq_right (by norm_num : ¬ (2 : ℝ) ^ 2 = 1)]
    have hpow : (2 : ℝ) ^ (2 * k) = (4 : ℝ) ^ k := by rw [pow_mul]; norm_num
    have h2 : (4 : ℝ) ^ k = 2 * (2 : ℝ) ^ (2 * k - 1) :=
      hpow.symm.trans (two_pow_eq_two_mul_pred (by omega))
    have h2k1 : (2 : ℝ) ^ (2 * k - 1) ≠ 0 := by positivity
    rw [one_div_pow, hpow, h2]; field_simp [h2k1]; ring
  have hlim : Tendsto (fun k : ℕ ↦ -4 / 3 + (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ k) atTop (𝓝 (-4 / 3)) := by
    simpa using tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)).const_mul (4 / 3 : ℝ))
  exact hlim.congr' (heq.mono fun _ h ↦ h.symm)

/-- Odd-level limit $-8/3$ of the damped $r = 2$ signed sum along `rightDyadicNodeIndex (1 / 3)`. -/
theorem tendsto_inv_two_pow_mul_signedThird_two_mul_add_one_sixteen :
    Tendsto (fun k : ℕ ↦
      (1 / (2 : ℝ) ^ ((2 * k + 1) - 1)) * ∑ i ∈ Finset.Icc 1 (2 * k + 1),
        horizontalOrientationSign (2 * k + 1) (rightDyadicNodeIndex (1 / 3) (2 * k + 1)) i *
          (2 : ℝ) ^ i) atTop (𝓝 (-8 / 3)) := by
  have heq : ∀ᶠ k : ℕ in atTop,
      (1 / (2 : ℝ) ^ ((2 * k + 1) - 1)) * ∑ i ∈ Finset.Icc 1 (2 * k + 1),
        horizontalOrientationSign (2 * k + 1) (rightDyadicNodeIndex (1 / 3) (2 * k + 1)) i *
          (2 : ℝ) ^ i = -8 / 3 + (2 / 3) * (1 / 4 : ℝ) ^ k := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [signedThird_two_mul_add_one hk 2, geomSumIcc_eq_of_ne (by norm_num : (2 : ℝ) ≠ 1)]
    dsimp [thirdPartial]
    rw [ite_eq_right (by norm_num : ¬ (2 : ℝ) ^ 2 = 1)]
    have hpow : (2 : ℝ) ^ (2 * k) = (4 : ℝ) ^ k := by rw [pow_mul]; norm_num
    have h4 : (4 : ℝ) ^ k ≠ 0 := by positivity
    rw [pow_succ', one_div_pow, hpow]
    field_simp [h4]; ring
  have hlim : Tendsto (fun k : ℕ ↦ -8 / 3 + (2 / 3 : ℝ) * (1 / 4 : ℝ) ^ k) atTop (𝓝 (-8 / 3)) := by
    simpa using tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)).const_mul (2 / 3 : ℝ))
  exact hlim.congr' (heq.mono fun _ h ↦ h.symm)

/-- Closed form of the even-level signed sum along `rightDyadicNodeIndex (1 / 3)` for $r > 1$. -/
theorem signedThird_two_mul_eq_of_one_lt {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 1 < r) :
    ∑ i ∈ Finset.Icc 1 (2 * k),
        horizontalOrientationSign (2 * k) (rightDyadicNodeIndex (1 / 3) (2 * k)) i * r ^ i =
      -(r / (r + 1)) * (r ^ (2 * k) - 1) := by
  rw [signedThird_two_mul hk r, geomSumIcc_eq_of_ne hr.ne']
  dsimp [thirdPartial]
  rw [ite_eq_right (by nlinarith : ¬ r ^ 2 = 1)]
  field_simp [(by linarith : 1 - r ≠ 0), (by linarith : r + 1 ≠ 0),
    (by nlinarith : 1 - r ^ 2 ≠ 0)]
  ring

/-- Closed form of the damped even-level $(a/8)^i$ signed sum along `rightDyadicNodeIndex (1 / 3)`
for $a > 8$. -/
theorem inv_two_pow_mul_signedThird_two_mul_eq {k : ℕ} (hk : 1 ≤ k) {a : ℝ} (ha8 : 8 < a) :
    (1 / (2 : ℝ) ^ (2 * k - 1)) * ∑ i ∈ Finset.Icc 1 (2 * k),
        horizontalOrientationSign (2 * k) (rightDyadicNodeIndex (1 / 3) (2 * k)) i *
          (a / 8) ^ i =
      -((2 * a) / (a + 8)) * ((a / 16) ^ (2 * k) - (1 / 4 : ℝ) ^ k) := by
  set Y : ℝ := (2 : ℝ) ^ (2 * k - 1)
  have hY : Y ≠ 0 := by positivity
  have h2 : (2 : ℝ) ^ (2 * k) = 2 * Y := two_pow_eq_two_mul_pred (by omega)
  have h4 : (4 : ℝ) ^ k = 2 * Y := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, h2]
  have h8 : (8 : ℝ) ^ (2 * k) = 8 * Y ^ 3 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul, mul_comm 3, pow_mul, h2]; ring
  have h16 : (16 : ℝ) ^ (2 * k) = 16 * Y ^ 4 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_mul, mul_comm 4, pow_mul, h2]; ring
  rw [signedThird_two_mul_eq_of_one_lt hk (by linarith : 1 < a / 8)]
  simp only [div_pow, one_pow]
  rw [h8, h16, h4]
  change (1 / Y) * (-(a / 8 / (a / 8 + 1)) * (a ^ (2 * k) / (8 * Y ^ 3) - 1)) =
    -(2 * a / (a + 8)) * (a ^ (2 * k) / (16 * Y ^ 4) - 1 / (2 * Y))
  field_simp [hY, (by linarith : a + 8 ≠ 0), (by linarith : a / 8 + 1 ≠ 0)]
  ring

private lemma geomSumIcc_eq_of_one_lt {r : ℝ} (hr : 1 < r) (P : ℕ) :
    geomSumIcc r P = r * (r ^ P - 1) / (r - 1) := by
  rw [geomSumIcc_eq_of_ne hr.ne']
  field_simp [(by linarith : r - 1 ≠ 0), (by linarith : 1 - r ≠ 0)]
  ring

private lemma geomSumIcc_nonneg {r : ℝ} (hr : 0 ≤ r) (P : ℕ) : 0 ≤ geomSumIcc r P :=
  Finset.sum_nonneg fun i _ ↦ pow_nonneg hr i

private lemma tendsto_geomSumIcc_atTop {r : ℝ} (hr : 1 ≤ r) :
    Tendsto (geomSumIcc r) atTop atTop := by
  refine tendsto_atTop_mono (fun P ↦ ?_) tendsto_natCast_atTop_atTop
  rw [← geomSumIcc_one P]
  exact Finset.sum_le_sum fun i _ ↦ (one_pow i).trans_le (one_le_pow₀ hr)

private lemma tendsto_inv_two_pow_mul_geomSumIcc_atTop {r : ℝ} (hr : 2 < r) :
    Tendsto (fun P : ℕ ↦ (1 / (2 : ℝ) ^ (P - 1)) * geomSumIcc r P) atTop atTop := by
  have heq : ∀ᶠ P : ℕ in atTop,
      (1 / (2 : ℝ) ^ (P - 1)) * geomSumIcc r P =
        (2 * r / (r - 1)) * ((r / 2) ^ P - (2 : ℝ)⁻¹ ^ P) := by
    filter_upwards [eventually_ge_atTop 1] with P hP
    have h2P1 : (2 : ℝ) ^ (P - 1) ≠ 0 := by positivity
    rw [geomSumIcc_eq_of_one_lt (by linarith), div_pow, inv_pow, two_pow_eq_two_mul_pred hP]
    field_simp [h2P1, (by linarith : r - 1 ≠ 0)]
  refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
  have hsub : Tendsto (fun P : ℕ ↦ (r / 2) ^ P + (-(2 : ℝ)⁻¹ ^ P)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by linarith)).atTop_add
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).neg
  have hpos : (0 : ℝ) < 2 * r / (r - 1) := div_pos (by positivity) (by linarith)
  simpa [sub_eq_add_neg] using hsub.const_mul_atTop hpos

private lemma inv_two_pow_mul_geomSumIcc_two_mul {M : ℝ} (hM : 1 < M) {P : ℕ} (hP : 1 ≤ P) :
    (1 / (2 : ℝ) ^ (P - 1)) * geomSumIcc (2 * M) P =
      (4 * M / (2 * M - 1)) * (M ^ P - (1 / 2 : ℝ) ^ P) := by
  have h2P1 : (2 : ℝ) ^ (P - 1) ≠ 0 := by positivity
  rw [geomSumIcc_eq_of_one_lt (by linarith : 1 < 2 * M), mul_pow, one_div_pow,
    two_pow_eq_two_mul_pred hP]
  field_simp [h2P1, (by linarith : 2 * M - 1 ≠ 0)]; ring

/-- Divergence to $+\infty$ of the $(a/16)^i$ minus damped $(a/8)^i$ bending sum at $w_P = 1$
when $a > 16$. -/
theorem tendsto_bending_at_one_of_gt_sixteen {a : ℝ} (ha16 : 16 < a) :
    Tendsto (fun P : ℕ ↦
      (10 : ℝ) / 3 * geomSumIcc (a / 16) P - (1 / (2 : ℝ) ^ (P - 1)) * geomSumIcc (a / 8) P)
      atTop atTop := by
  set M : ℝ := a / 16
  have hM : 1 < M := by dsimp [M]; linarith
  have hM1 : M - 1 ≠ 0 := by linarith
  have h2M1 : 2 * M - 1 ≠ 0 := by linarith
  have heq : ∀ᶠ P : ℕ in atTop,
      (10 : ℝ) / 3 * geomSumIcc (a / 16) P - (1 / (2 : ℝ) ^ (P - 1)) * geomSumIcc (a / 8) P =
        ((2 * M * (4 * M + 1)) / (3 * (M - 1) * (2 * M - 1))) * M ^ P +
          (4 * M / (2 * M - 1) * (1 / 2 : ℝ) ^ P - 10 * M / (3 * (M - 1))) := by
    filter_upwards [eventually_ge_atTop 1] with P hP
    rw [show a / 16 = M from rfl, show a / 8 = 2 * M from by dsimp [M]; ring,
      geomSumIcc_eq_of_one_lt hM, inv_two_pow_mul_geomSumIcc_two_mul hM hP]
    have hA : (10 : ℝ) / 3 * (M * (M ^ P - 1) / (M - 1)) =
        (10 * M / (3 * (M - 1))) * M ^ P - 10 * M / (3 * (M - 1)) := by field_simp [hM1]
    have hC : 10 * M / (3 * (M - 1)) - 4 * M / (2 * M - 1) =
        (2 * M * (4 * M + 1)) / (3 * (M - 1) * (2 * M - 1)) := by
      rw [div_sub_div _ _ (mul_ne_zero three_ne_zero hM1) h2M1]; congr 1; ring
    rw [hA, ← hC]; ring
  refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
  have hpos : 0 < (2 * M * (4 * M + 1)) / (3 * (M - 1) * (2 * M - 1)) :=
    div_pos (by nlinarith) (by nlinarith)
  have h1 : Tendsto (fun P : ℕ ↦
      ((2 * M * (4 * M + 1)) / (3 * (M - 1) * (2 * M - 1))) * M ^ P) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hM).const_mul_atTop hpos
  have h2 : Tendsto (fun P : ℕ ↦
      4 * M / (2 * M - 1) * (1 / 2 : ℝ) ^ P - 10 * M / (3 * (M - 1)))
      atTop (𝓝 (-(10 * M / (3 * (M - 1))))) := by
    simpa [sub_eq_add_neg, add_comm] using
      (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul (4 * M / (2 * M - 1))).sub_const (10 * M / (3 * (M - 1))))
  exact h1.atTop_add h2

/-- Convergence to $\frac{10 a}{3 (16 - a)}$ of the bending sum at $w_P = 1$
when $0 < a < 16$. -/
theorem tendsto_bending_at_one_of_lt_sixteen {a : ℝ} (ha0 : 0 < a) (ha16 : a < 16) :
    Tendsto (fun P : ℕ ↦
      (10 : ℝ) / 3 * geomSumIcc (a / 16) P - (1 / (2 : ℝ) ^ (P - 1)) * geomSumIcc (a / 8) P)
      atTop (𝓝 ((10 * a) / (3 * (16 - a)))) := by
  have h1 := (tendsto_geomSumIcc_of_lt_one (r := a / 16) (by positivity) (by linarith)).const_mul
    ((10 : ℝ) / 3)
  have h2 := tendsto_inv_two_pow_mul_geomSumIcc (r := a / 8) (by positivity) (by linarith)
  have hlim_eq : ((10 : ℝ) / 3 * (a / 16 / (1 - a / 16)) - 0) = (10 * a) / (3 * (16 - a)) := by
    have hsub : 1 - a / 16 = (16 - a) / 16 := by ring
    rw [hsub]; field_simp [(by linarith : 16 - a ≠ 0)]; ring
  simpa [hlim_eq] using h1.sub h2

/-- Even-level divergence to $-\infty$ of the bending sum along `rightDyadicNodeIndex (1 / 3)`
when $a > 16$. -/
theorem tendsto_bending_third_even_of_gt_sixteen {a : ℝ} (ha16 : 16 < a) :
    Tendsto (fun k : ℕ ↦
      (10 : ℝ) / 3 * ∑ i ∈ Finset.Icc 1 (2 * k),
          horizontalOrientationSign (2 * k) (rightDyadicNodeIndex (1 / 3) (2 * k)) i *
            (a / 16) ^ i -
        (1 / (2 : ℝ) ^ (2 * k - 1)) * ∑ i ∈ Finset.Icc 1 (2 * k),
          horizontalOrientationSign (2 * k) (rightDyadicNodeIndex (1 / 3) (2 * k)) i *
            (a / 8) ^ i) atTop atBot := by
  have heq : ∀ᶠ k : ℕ in atTop,
      (10 : ℝ) / 3 * ∑ i ∈ Finset.Icc 1 (2 * k),
          horizontalOrientationSign (2 * k) (rightDyadicNodeIndex (1 / 3) (2 * k)) i *
            (a / 16) ^ i -
        (1 / (2 : ℝ) ^ (2 * k - 1)) * ∑ i ∈ Finset.Icc 1 (2 * k),
          horizontalOrientationSign (2 * k) (rightDyadicNodeIndex (1 / 3) (2 * k)) i *
            (a / 8) ^ i =
        -((4 * a * (a - 4)) / (3 * (a + 8) * (a + 16))) * (a / 16) ^ (2 * k) +
          ((10 * a) / (3 * (a + 16)) - (2 * a) / (a + 8) * (1 / 4 : ℝ) ^ k) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [signedThird_two_mul_eq_of_one_lt hk (by linarith : 1 < a / 16),
      inv_two_pow_mul_signedThird_two_mul_eq hk (by linarith : 8 < a)]
    rw [show a / 16 + 1 = (a + 16) / 16 by ring]
    field_simp [(by linarith : a + 16 ≠ 0), (by linarith : a + 8 ≠ 0)]; ring
  refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
  have hneg : -((4 * a * (a - 4)) / (3 * (a + 8) * (a + 16))) < 0 :=
    neg_neg_of_pos (div_pos (by nlinarith) (by nlinarith))
  have h1 : Tendsto (fun k : ℕ ↦
      -((4 * a * (a - 4)) / (3 * (a + 8) * (a + 16))) * (a / 16) ^ (2 * k)) atTop atBot :=
    ((tendsto_pow_atTop_atTop_of_one_lt (by linarith : 1 < a / 16)).comp
      tendsto_two_mul_atTop).const_mul_atTop_of_neg hneg
  have h2 : Tendsto (fun k : ℕ ↦
      (10 * a) / (3 * (a + 16)) - (2 * a) / (a + 8) * (1 / 4 : ℝ) ^ k)
      atTop (𝓝 ((10 * a) / (3 * (a + 16)))) := by
    simpa using tendsto_const_nhds.sub ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)).const_mul ((2 * a) / (a + 8)))
  exact h1.atBot_add h2

/-- Divergence to $+\infty$ of $|c_1 \sum_{i=1}^P r_1^i - c_2 \sum_{i=1}^P r_2^i|$ whenever
$c_1, c_2, r_1, r_2 > 0$, $\max(r_1, r_2) \ge 1$, and $(r_1, c_1) \ne (r_2, c_2)$. -/
theorem tendsto_sub_geomSumIcc_norm_atTop {c₁ c₂ r₁ r₂ : ℝ} (hc1 : 0 < c₁) (hc2 : 0 < c₂)
    (hr1 : 0 < r₁) (hr2 : 0 < r₂) (hge : 1 ≤ r₁ ∨ 1 ≤ r₂)
    (hne : ¬ (r₁ = r₂ ∧ c₁ = c₂)) :
    Tendsto (fun P : ℕ ↦ |c₁ * geomSumIcc r₁ P - c₂ * geomSumIcc r₂ P|) atTop atTop := by
  have hmono : ∀ {c₁ c₂ a b : ℝ}, 0 < c₁ → 0 < c₂ → 0 < a → a < b → 1 ≤ b →
      Tendsto (fun P : ℕ ↦ |c₁ * geomSumIcc a P - c₂ * geomSumIcc b P|) atTop atTop := by
    intro c₁ c₂ a b hc1 hc2 ha0 hab hb1_le
    by_cases ha1 : a < 1
    · have hbd : ∀ P : ℕ, geomSumIcc a P ≤ a / (1 - a) := fun P ↦ by
        rw [geomSumIcc_eq_of_ne ha1.ne]
        refine div_le_div_of_nonneg_right ?_ (sub_pos.mpr ha1).le
        have : 0 ≤ a ^ P := pow_nonneg ha0.le P
        nlinarith
      have hlow : Tendsto (fun P : ℕ ↦ c₂ * geomSumIcc b P + -(c₁ * (a / (1 - a)))) atTop atTop :=
        ((tendsto_geomSumIcc_atTop hb1_le).const_mul_atTop hc2).atTop_add tendsto_const_nhds
      refine tendsto_atTop_mono (fun P ↦ ?_) hlow
      have h1 : c₂ * geomSumIcc b P + -(c₁ * (a / (1 - a))) ≤
          -(c₁ * geomSumIcc a P - c₂ * geomSumIcc b P) := by
        linarith [mul_le_mul_of_nonneg_left (hbd P) hc1.le]
      exact h1.trans (neg_le_abs _)
    · have ha1_ge : 1 ≤ a := not_lt.mp ha1
      have hb1 : 1 < b := lt_of_le_of_lt ha1_ge hab
      have hdiv : Tendsto (fun P : ℕ ↦ geomSumIcc a P / geomSumIcc b P) atTop (𝓝 0) := by
        rcases eq_or_lt_of_le ha1_ge with rfl | ha1'
        · simp_rw [geomSumIcc_one]
          have heq : ∀ᶠ P : ℕ in atTop,
              (P : ℝ) / geomSumIcc b P = ((b - 1) / b) * ((P : ℝ) / (b ^ P - 1)) := by
            filter_upwards [eventually_ge_atTop 1] with P hP
            have hbP1 : b ^ P - 1 ≠ 0 := sub_ne_zero.mpr (one_lt_pow₀ hb1 (by omega)).ne'
            rw [geomSumIcc_eq_of_one_lt hb1]
            field_simp [hbP1, (by linarith : b - 1 ≠ 0)]
          refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
          have hP_le : ∀ P : ℕ, (P : ℝ) ≤ (2 / (b - 1)) * ((1 + b) / 2) ^ P := fun P ↦ by
            have hpow := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ (b - 1) / 2) P
            have h1 : (1 : ℝ) + (b - 1) / 2 = (1 + b) / 2 := by ring
            rw [h1] at hpow
            calc (P : ℝ) = (2 / (b - 1)) * ((P : ℝ) * ((b - 1) / 2)) := by
                  field_simp [(by linarith : b - 1 ≠ 0)]
              _ ≤ (2 / (b - 1)) * ((1 + b) / 2) ^ P :=
                  mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          have hlim : Tendsto (fun P : ℕ ↦ (P : ℝ) / (b ^ P - 1)) atTop (𝓝 0) := by
            refine squeeze_zero' (Filter.Eventually.of_forall fun P ↦ by
              have : (0 : ℝ) ≤ b ^ P - 1 := sub_nonneg.mpr (one_le_pow₀ hb1.le)
              positivity) ?_ (by
                simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
                  (r := ((1 + b) / 2) / b) (by positivity)
                  ((div_lt_one (by linarith)).mpr (by linarith))).const_mul (4 / (b - 1)))
            filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hb1).eventually_ge_atTop 2]
              with P hb2
            have hbP_pos : (0 : ℝ) < b ^ P := by positivity
            calc (P : ℝ) / (b ^ P - 1)
                ≤ ((2 / (b - 1)) * ((1 + b) / 2) ^ P) / (b ^ P / 2) :=
                  div_le_div₀ (by positivity) (hP_le P) (by positivity) (by linarith)
              _ = (4 / (b - 1)) * (((1 + b) / 2) / b) ^ P := by
                  rw [div_pow, div_pow, show (1 + b : ℝ) ^ P = ((1 + b) / 2) ^ P * (2 : ℝ) ^ P by
                    rw [← mul_pow]; congr 1; ring]
                  field_simp [hbP_pos.ne', (by positivity : (2 : ℝ) ^ P ≠ 0),
                    (by linarith : b - 1 ≠ 0)]; ring
          simpa using hlim.const_mul ((b - 1) / b)
        · have heq : ∀ᶠ P : ℕ in atTop,
              geomSumIcc a P / geomSumIcc b P =
                ((a * (b - 1)) / (b * (a - 1))) * ((a ^ P - 1) / (b ^ P - 1)) := by
            filter_upwards [eventually_ge_atTop 1] with P hP
            have hbP1 : b ^ P - 1 ≠ 0 := sub_ne_zero.mpr (one_lt_pow₀ hb1 (by omega)).ne'
            rw [geomSumIcc_eq_of_one_lt ha1', geomSumIcc_eq_of_one_lt hb1]
            field_simp [hbP1, (by linarith : a - 1 ≠ 0), (by linarith : b - 1 ≠ 0)]
          refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
          have hlim : Tendsto (fun P : ℕ ↦ (a ^ P - 1) / (b ^ P - 1)) atTop (𝓝 0) := by
            refine squeeze_zero' (Filter.Eventually.of_forall fun P ↦ by
              have h1 : (0 : ℝ) ≤ a ^ P - 1 := sub_nonneg.mpr (one_le_pow₀ ha1'.le)
              have h2 : (0 : ℝ) ≤ b ^ P - 1 := sub_nonneg.mpr (one_le_pow₀ hb1.le)
              positivity) ?_ (by
                simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := a / b)
                  (by positivity) ((div_lt_one (by linarith)).mpr hab)).const_mul 2)
            filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hb1).eventually_ge_atTop 2]
              with P hb2
            have hbP_pos : (0 : ℝ) < b ^ P := by positivity
            calc (a ^ P - 1) / (b ^ P - 1)
                ≤ a ^ P / (b ^ P / 2) :=
                  div_le_div₀ (by positivity) (by linarith) (by positivity) (by linarith)
              _ = 2 * (a / b) ^ P := by rw [div_pow]; field_simp [hbP_pos.ne']
          simpa using hlim.const_mul ((a * (b - 1)) / (b * (a - 1)))
      have hfactor : Tendsto (fun P : ℕ ↦ c₂ - c₁ * (geomSumIcc a P / geomSumIcc b P))
          atTop (𝓝 c₂) := by
        simpa using tendsto_const_nhds.sub (hdiv.const_mul c₁)
      have hprod : Tendsto (fun P : ℕ ↦
          (c₂ - c₁ * (geomSumIcc a P / geomSumIcc b P)) * geomSumIcc b P) atTop atTop :=
        hfactor.pos_mul_atTop hc2 (tendsto_geomSumIcc_atTop hb1.le)
      refine tendsto_atTop_mono' atTop ?_ hprod
      filter_upwards [(tendsto_geomSumIcc_atTop hb1.le).eventually_gt_atTop 0] with P hgb
      have heq : (c₂ - c₁ * (geomSumIcc a P / geomSumIcc b P)) * geomSumIcc b P =
          -(c₁ * geomSumIcc a P - c₂ * geomSumIcc b P) := by
        field_simp [hgb.ne']; ring
      rw [heq]; exact neg_le_abs _
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · have hr2_ge : 1 ≤ r₂ := by rcases hge with h | h <;> linarith
    exact hmono hc1 hc2 hr1 hlt hr2_ge
  · have hr1_ge : 1 ≤ r₁ := by rcases hge with h | h <;> exact h
    have hc_ne : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr fun h ↦ hne ⟨rfl, h⟩
    have heq : ∀ P : ℕ, |c₁ * geomSumIcc r₁ P - c₂ * geomSumIcc r₁ P| =
        |c₁ - c₂| * geomSumIcc r₁ P := fun P ↦ by
      rw [← sub_mul, abs_mul, abs_of_nonneg (geomSumIcc_nonneg hr1.le P)]
    simp_rw [heq]
    exact (tendsto_geomSumIcc_atTop hr1_ge).const_mul_atTop (abs_pos.mpr hc_ne)
  · have hr1_ge : 1 ≤ r₁ := by rcases hge with h | h <;> linarith
    have hsymm : ∀ P : ℕ, |c₁ * geomSumIcc r₁ P - c₂ * geomSumIcc r₂ P| =
        |c₂ * geomSumIcc r₂ P - c₁ * geomSumIcc r₁ P| := fun P ↦ abs_sub_comm _ _
    simp_rw [hsymm]
    exact hmono hc2 hc1 hr2 hgt hr1_ge

private lemma not_convergent_of_norm_atTop {f : ℕ → ℝ}
    (hf : Tendsto (fun P : ℕ ↦ |f P|) atTop atTop) :
    ¬ ∃ L : ℝ, Tendsto f atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  exact not_convergent_of_atTop hf ⟨|L|, hL.abs⟩

private lemma abs_add_ge_sub_abs (a b : ℝ) : |a| + -|b| ≤ |a + b| := by
  have h := abs_add_le (a + b) (-b); rw [add_neg_cancel_right, abs_neg] at h; linarith

/-! ### Cancellation Case 1 ($a = 2v$, $A^*(P) = 2^P E I / (G L^2)$)
Eq. (55) [TeX \label{eq:61}]. -/

/-- Cancellation Case 1 ($a = 2v$, $A^*(P) = 2^P E I / (G L^2)$): exact elimination of the
$(a/8)^i$ and $(v/4)^i$ series in finite structures (Eq. (55) [TeX \label{eq:61}]). -/
theorem horizontalDisplacement_cancel_av_eq (T : BinaryTreeTruss) [hT : IsPhysicalTruss T]
    (hav : T.inertiaRatio = 2 * T.shearAreaRatio)
    (hAs : T.shearArea =
      (2 : ℝ) ^ T.levels * T.youngModulus * T.inertia / (T.shearModulus * T.barLength ^ 2))
    {w : ℕ} (hw1 : 1 ≤ w) (hwP : w ≤ 2 ^ T.levels) :
    horizontalDisplacement T w =
      2 * T.cosAngle * T.sinAngle * T.barLength *
        ∑ i ∈ Finset.Icc 1 T.levels,
          horizontalOrientationSign T.levels w i *
            ((10 * T.barLength ^ 2) /
               (3 * T.youngModulus * T.inertia * T.inertiaRatio) *
               (T.inertiaRatio / 16) ^ i -
             1 / (T.youngModulus * T.area * T.areaRatio) * (T.areaRatio / 4) ^ i) := by
  rw [horizontalDisplacement_eq_sum T hw1 hwP]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1
  rw [hav, hAs, two_pow_eq_two_mul_pred hT.levels_pos]
  field_simp [hT.youngModulus_pos.ne', hT.inertia_pos.ne', hT.shearModulus_pos.ne',
    hT.barLength_pos.ne', (IsPhysicalTruss.shearAreaRatio_pos T).ne',
    (by positivity : (2 : ℝ) ^ (T.levels - 1) ≠ 0)]; ring

/-- In Cancellation Case 1 ($a = 2v$), the required first-level shear area
$A^*(P) = 2^P E I / (G L^2)$ diverges to $+\infty$ as $P \to \infty$. -/
theorem tendsto_cancel_av_shearArea_atTop {E I G L : ℝ} (hE : 0 < E) (hI : 0 < I)
    (hG : 0 < G) (hL : 0 < L) :
    Tendsto (fun P : ℕ ↦ (2 : ℝ) ^ P * E * I / (G * L ^ 2)) atTop atTop := by
  rw [show (fun P : ℕ ↦ (2 : ℝ) ^ P * E * I / (G * L ^ 2)) =
    fun P : ℕ ↦ (2 : ℝ) ^ P * (E * I / (G * L ^ 2)) from funext fun P ↦ by ring]
  exact (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const (by positivity)

/-! ### Cancellation Case 2 ($a = 4u$, $A = \frac{6 I}{5 L^2}$)
Eqs. (56a)–(56b) [TeX \label{eq:62a}–\label{eq:62b}]. -/

/-- Cancellation Case 2 ($a = 4u$, $A = \frac{6 I}{5 L^2}$): exact elimination of the
$(a/16)^i$ and $(u/4)^i$ series in finite structures. -/
theorem horizontalDisplacement_cancel_au_eq (T : BinaryTreeTruss) [hT : IsPhysicalTruss T]
    (hau : T.inertiaRatio = 4 * T.areaRatio)
    (hA : T.area = 6 * T.inertia / (5 * T.barLength ^ 2))
    {w : ℕ} (hw1 : 1 ≤ w) (hwP : w ≤ 2 ^ T.levels) :
    horizontalDisplacement T w =
      2 * T.cosAngle * T.sinAngle * T.barLength *
        ∑ i ∈ Finset.Icc 1 T.levels,
          horizontalOrientationSign T.levels w i *
            (1 / (T.shearModulus * T.shearArea * T.shearAreaRatio) *
               (T.shearAreaRatio / 4) ^ i -
             T.barLength ^ 2 /
               ((2 : ℝ) ^ (T.levels - 1) * T.youngModulus * T.inertia * T.inertiaRatio) *
               (T.inertiaRatio / 8) ^ i) := by
  rw [horizontalDisplacement_eq_sum T hw1 hwP]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1
  rw [hau, hA]
  field_simp [hT.youngModulus_pos.ne', hT.inertia_pos.ne', hT.barLength_pos.ne',
    (IsPhysicalTruss.areaRatio_pos T).ne']; ring

private lemma horizontalDisplacement_cancel_au_split (T : BinaryTreeTruss) [hT : IsPhysicalTruss T]
    (hau : T.inertiaRatio = 4 * T.areaRatio)
    (hA : T.area = 6 * T.inertia / (5 * T.barLength ^ 2)) {P w : ℕ} (hP : 1 ≤ P)
    (hw1 : 1 ≤ w) (hwP : w ≤ 2 ^ P) :
    horizontalDisplacement (T.withLevels P) w = 2 * T.cosAngle * T.sinAngle * T.barLength * (
      (1 / (T.shearModulus * T.shearArea * T.shearAreaRatio)) *
        ∑ i ∈ Finset.Icc 1 P, horizontalOrientationSign P w i * (T.shearAreaRatio / 4) ^ i -
      (T.barLength ^ 2 / (T.youngModulus * T.inertia * T.inertiaRatio)) *
        ((1 / (2 : ℝ) ^ (P - 1)) * ∑ i ∈ Finset.Icc 1 P,
          horizontalOrientationSign P w i * (T.inertiaRatio / 8) ^ i)) := by
  have hTP : IsPhysicalTruss (T.withLevels P) := isPhysicalTruss_withLevels T hP
  rw [horizontalDisplacement_cancel_au_eq (T.withLevels P) hau hA hw1 hwP]
  simp only [BinaryTreeTruss.withLevels_levels, BinaryTreeTruss.withLevels_barLength,
    BinaryTreeTruss.withLevels_youngModulus, BinaryTreeTruss.withLevels_shearModulus,
    BinaryTreeTruss.withLevels_inertia, BinaryTreeTruss.withLevels_inertiaRatio,
    BinaryTreeTruss.withLevels_shearArea, BinaryTreeTruss.withLevels_shearAreaRatio,
    BinaryTreeTruss.cosAngle_def, BinaryTreeTruss.sinAngle_def]
  congr 1
  simp_rw [mul_sub, Finset.sum_sub_distrib,
    show ∀ c r : ℝ, ∀ i : ℕ, horizontalOrientationSign P w i * (c * r ^ i) =
      c * (horizontalOrientationSign P w i * r ^ i) from fun _ _ _ ↦ by ring, ← Finset.mul_sum]
  ring

/-- Convergence in Cancellation Case 2 ($a = 4u$, $A = \frac{6 I}{5 L^2}$, $1 < a < 16$,
$1 < v < 4$) for any node sequence $w_P$ with $z^*(w_P) \to x$
(Eq. (56a) [TeX \label{eq:62a}]). -/
theorem tendsto_horizontalDisplacement_cancel_au_of_tendsto (T : BinaryTreeTruss)
    [hT : IsPhysicalTruss T] (ha16 : T.inertiaRatio < 16) (hv4 : T.shearAreaRatio < 4)
    (hau : T.inertiaRatio = 4 * T.areaRatio)
    (hA : T.area = 6 * T.inertia / (5 * T.barLength ^ 2)) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) {w : ℕ → ℕ}
    (hw1 : ∀ P, 1 ≤ P → 1 ≤ w P) (hwP : ∀ P, 1 ≤ P → w P ≤ 2 ^ P)
    (hw : Tendsto (fun P ↦ horizontalNodeCoord P (w P)) atTop (𝓝 x))
    (hnd : ∀ k : ℕ, ¬ ∃ m : ℤ, (2 : ℝ) ^ k * x = m) :
    Tendsto (fun P : ℕ ↦ horizontalDisplacement (T.withLevels P) (w P)) atTop
      (𝓝 (2 * T.cosAngle * T.sinAngle * T.barLength / (T.shearModulus * T.shearArea) *
        (1 / (4 - T.shearAreaRatio) -
          (2 / T.shearAreaRatio) *
            Real.dyadicPowerSeries (T.shearAreaRatio / 4) (sawtooth x)))) := by
  have hv_pos := IsPhysicalTruss.shearAreaRatio_pos T
  have heq : ∀ᶠ P : ℕ in atTop, horizontalDisplacement (T.withLevels P) (w P) = _ :=
    eventually_atTop.mpr ⟨1, fun P hP ↦
      horizontalDisplacement_cancel_au_split T hau hA hP (hw1 P hP) (hwP P hP)⟩
  have h1 := (tendsto_signedDyadicGeomSum (r := T.shearAreaRatio / 4) (by positivity)
    (by linarith) hx hw hnd).const_mul (1 / (T.shearModulus * T.shearArea * T.shearAreaRatio))
  have h2 := (tendsto_inv_two_pow_mul_signed (IsPhysicalTruss.inertiaRatio_pos T) ha16 w).const_mul
    (T.barLength ^ 2 / (T.youngModulus * T.inertia * T.inertiaRatio))
  refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
  convert (h1.sub h2).const_mul (2 * T.cosAngle * T.sinAngle * T.barLength) using 1
  simp only [mul_zero, sub_zero]
  field_simp [hT.shearModulus_pos.ne', hT.shearArea_pos.ne', hv_pos.ne',
    (by linarith : 4 - T.shearAreaRatio ≠ 0),
    (by linarith : 1 - T.shearAreaRatio / 4 ≠ 0)]

/-- Convergence in Cancellation Case 2 ($a = 4u$, $A = \frac{6 I}{5 L^2}$, $1 < a < 16$,
$1 < v < 4$) along `rightDyadicNodeIndex x P` for $x \in [0, 1] \setminus \{1/2\}$
(Eq. (56a) [TeX \label{eq:62a}]). -/
theorem tendsto_horizontalDisplacement_cancel_au (T : BinaryTreeTruss) [hT : IsPhysicalTruss T]
    (ha16 : T.inertiaRatio < 16) (hv4 : T.shearAreaRatio < 4)
    (hau : T.inertiaRatio = 4 * T.areaRatio)
    (hA : T.area = 6 * T.inertia / (5 * T.barLength ^ 2)) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hx_half : x ≠ 1 / 2) :
    Tendsto (fun P : ℕ ↦ horizontalDisplacement (T.withLevels P) (rightDyadicNodeIndex x P)) atTop
      (𝓝 (2 * T.cosAngle * T.sinAngle * T.barLength / (T.shearModulus * T.shearArea) *
        (1 / (4 - T.shearAreaRatio) -
          (2 / T.shearAreaRatio) *
            Real.dyadicPowerSeries (T.shearAreaRatio / 4) (sawtooth x)))) := by
  have hv_pos := IsPhysicalTruss.shearAreaRatio_pos T
  have heq : ∀ᶠ P : ℕ in atTop,
      horizontalDisplacement (T.withLevels P) (rightDyadicNodeIndex x P) = _ :=
    eventually_atTop.mpr ⟨1, fun P hP ↦ horizontalDisplacement_cancel_au_split T hau hA hP
      (rightDyadicNodeIndex_mem_Icc x P).1 (rightDyadicNodeIndex_mem_Icc x P).2⟩
  have h1 := (tendsto_signedDyadicGeomSum_rightDyadic (r := T.shearAreaRatio / 4) (by positivity)
    (by linarith) hx hx_half).const_mul (1 / (T.shearModulus * T.shearArea * T.shearAreaRatio))
  have h2 := (tendsto_inv_two_pow_mul_signed (IsPhysicalTruss.inertiaRatio_pos T) ha16
    (rightDyadicNodeIndex x)).const_mul
    (T.barLength ^ 2 / (T.youngModulus * T.inertia * T.inertiaRatio))
  refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
  convert (h1.sub h2).const_mul (2 * T.cosAngle * T.sinAngle * T.barLength) using 1
  simp only [mul_zero, sub_zero]
  field_simp [hT.shearModulus_pos.ne', hT.shearArea_pos.ne', hv_pos.ne',
    (by linarith : 4 - T.shearAreaRatio ≠ 0),
    (by linarith : 1 - T.shearAreaRatio / 4 ≠ 0)]

/-- Convergence in Cancellation Case 2 at $v = 2$ for every $x \in [0, 1]$ (including $x = 1/2$). -/
theorem tendsto_horizontalDisplacement_cancel_au_of_eq_two (T : BinaryTreeTruss)
    [hT : IsPhysicalTruss T] (ha16 : T.inertiaRatio < 16) (hv2 : T.shearAreaRatio = 2)
    (hau : T.inertiaRatio = 4 * T.areaRatio)
    (hA : T.area = 6 * T.inertia / (5 * T.barLength ^ 2)) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun P : ℕ ↦ horizontalDisplacement (T.withLevels P) (rightDyadicNodeIndex x P)) atTop
      (𝓝 (2 * T.cosAngle * T.sinAngle * T.barLength / (T.shearModulus * T.shearArea) *
        (1 / 2 - Real.dyadicPowerSeries (1 / 2) (sawtooth x)))) := by
  have heq : ∀ᶠ P : ℕ in atTop,
      horizontalDisplacement (T.withLevels P) (rightDyadicNodeIndex x P) = _ :=
    eventually_atTop.mpr ⟨1, fun P hP ↦ horizontalDisplacement_cancel_au_split T hau hA hP
      (rightDyadicNodeIndex_mem_Icc x P).1 (rightDyadicNodeIndex_mem_Icc x P).2⟩
  have h1 := (tendsto_signedDyadicGeomSum_rightDyadic_half hx).const_mul
    (1 / (T.shearModulus * T.shearArea * T.shearAreaRatio))
  have h2 := (tendsto_inv_two_pow_mul_signed (IsPhysicalTruss.inertiaRatio_pos T) ha16
    (rightDyadicNodeIndex x)).const_mul
    (T.barLength ^ 2 / (T.youngModulus * T.inertia * T.inertiaRatio))
  refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
  have hlim_eq :
      (2 * T.cosAngle * T.sinAngle * T.barLength) *
          (1 / (T.shearModulus * T.shearArea * T.shearAreaRatio) *
              (1 - 2 * Real.dyadicPowerSeries (1 / 2) (sawtooth x)) -
            T.barLength ^ 2 / (T.youngModulus * T.inertia * T.inertiaRatio) * 0) =
        2 * T.cosAngle * T.sinAngle * T.barLength / (T.shearModulus * T.shearArea) *
          (1 / 2 - Real.dyadicPowerSeries (1 / 2) (sawtooth x)) := by
    rw [hv2]; field_simp [hT.shearModulus_pos.ne', hT.shearArea_pos.ne']; ring
  have h1' : Tendsto (fun P : ℕ ↦
      (1 / (T.shearModulus * T.shearArea * T.shearAreaRatio)) *
        ∑ i ∈ Finset.Icc 1 P,
          horizontalOrientationSign P (rightDyadicNodeIndex x P) i * (T.shearAreaRatio / 4) ^ i)
      atTop (𝓝 (1 / (T.shearModulus * T.shearArea * T.shearAreaRatio) *
        (1 - 2 * Real.dyadicPowerSeries (1 / 2) (sawtooth x)))) := by
    simpa only [hv2, show (2 : ℝ) / 4 = 1 / 2 by norm_num] using h1
  exact hlim_eq ▸ (h1'.sub h2).const_mul (2 * T.cosAngle * T.sinAngle * T.barLength)

/-- Boundary convergence in Cancellation Case 2 at $a = 16$, $1 < v < 4$ along the left end node
$w_P = 1$ ($z_P^*(1) = 0$), where the $(a/8)^i$ term contributes a finite boundary offset
$-\frac{c s L^3}{2 E I}$ (refining Eq. (56b) [TeX \label{eq:62b}] at $w = 1$). -/
theorem tendsto_horizontalDisplacement_cancel_au_at_one_of_eq_sixteen (T : BinaryTreeTruss)
    [hT : IsPhysicalTruss T] (ha16 : T.inertiaRatio = 16) (hv4 : T.shearAreaRatio < 4)
    (hau : T.inertiaRatio = 4 * T.areaRatio)
    (hA : T.area = 6 * T.inertia / (5 * T.barLength ^ 2)) :
    Tendsto (fun P : ℕ ↦ horizontalDisplacement (T.withLevels P) 1) atTop
      (𝓝 ((2 * T.cosAngle * T.sinAngle * T.barLength) /
        (T.shearModulus * T.shearArea * (4 - T.shearAreaRatio)) -
        (T.cosAngle * T.sinAngle * T.barLength ^ 3) / (2 * T.youngModulus * T.inertia))) := by
  have hv_pos := IsPhysicalTruss.shearAreaRatio_pos T
  have heq : ∀ᶠ P : ℕ in atTop, horizontalDisplacement (T.withLevels P) 1 =
      2 * T.cosAngle * T.sinAngle * T.barLength * (
        (1 / (T.shearModulus * T.shearArea * T.shearAreaRatio)) *
          geomSumIcc (T.shearAreaRatio / 4) P -
        (T.barLength ^ 2 / (16 * T.youngModulus * T.inertia)) *
          (4 - 4 * (1 / 2 : ℝ) ^ P)) := by
    filter_upwards [eventually_ge_atTop 1] with P hP
    have h2P1 : (2 : ℝ) ^ (P - 1) ≠ 0 := by positivity
    have h2P : (2 : ℝ) ^ P = 2 * (2 : ℝ) ^ (P - 1) := two_pow_eq_two_mul_pred hP
    rw [horizontalDisplacement_cancel_au_split T hau hA hP le_rfl Nat.one_le_two_pow,
      sum_orientationSign_one_mul_pow, sum_orientationSign_one_mul_pow, ha16,
      show (16 : ℝ) / 8 = 2 by norm_num, geomSumIcc_eq_of_one_lt (by norm_num : (1 : ℝ) < 2),
      one_div_pow, h2P]
    field_simp [h2P1]; ring
  have h1 := (tendsto_geomSumIcc_of_lt_one (r := T.shearAreaRatio / 4) (by positivity)
    (by linarith)).const_mul (1 / (T.shearModulus * T.shearArea * T.shearAreaRatio))
  have h2 : Tendsto (fun P : ℕ ↦
      (T.barLength ^ 2 / (16 * T.youngModulus * T.inertia)) * (4 - 4 * (1 / 2 : ℝ) ^ P))
      atTop (𝓝 ((T.barLength ^ 2 / (16 * T.youngModulus * T.inertia)) * 4)) := by
    simpa using ((tendsto_const_nhds (x := (4 : ℝ))).sub
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul 4)).const_mul (T.barLength ^ 2 / (16 * T.youngModulus * T.inertia))
  refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
  have hlim_eq :
      (2 * T.cosAngle * T.sinAngle * T.barLength) *
          ((1 / (T.shearModulus * T.shearArea * T.shearAreaRatio)) *
              ((T.shearAreaRatio / 4) / (1 - T.shearAreaRatio / 4)) -
            (T.barLength ^ 2 / (16 * T.youngModulus * T.inertia)) * 4) =
        (2 * T.cosAngle * T.sinAngle * T.barLength) /
            (T.shearModulus * T.shearArea * (4 - T.shearAreaRatio)) -
          (T.cosAngle * T.sinAngle * T.barLength ^ 3) / (2 * T.youngModulus * T.inertia) := by
    rw [show 1 - T.shearAreaRatio / 4 = (4 - T.shearAreaRatio) / 4 by ring]
    field_simp [hT.shearModulus_pos.ne', hT.shearArea_pos.ne', hv_pos.ne',
      hT.youngModulus_pos.ne', hT.inertia_pos.ne', (by linarith : 4 - T.shearAreaRatio ≠ 0)]
    ring
  exact hlim_eq ▸ (h1.sub h2).const_mul (2 * T.cosAngle * T.sinAngle * T.barLength)

/-- Non-convergence in Cancellation Case 2 for every $a \ge 16$ (including $a = 16$) when
$1 < v < 4$ along `rightDyadicNodeIndex (1 / 3) P` (Eq. (56b) [TeX \label{eq:62b}]). -/
theorem not_convergent_horizontalDisplacement_cancel_au_third_of_ge_sixteen
    (T : BinaryTreeTruss) [hT : IsPhysicalTruss T] (ha16 : 16 ≤ T.inertiaRatio)
    (hv4 : T.shearAreaRatio < 4) (hau : T.inertiaRatio = 4 * T.areaRatio)
    (hA : T.area = 6 * T.inertia / (5 * T.barLength ^ 2)) :
    ¬ ∃ L : ℝ, Tendsto
      (fun P : ℕ ↦ horizontalDisplacement (T.withLevels P) (rightDyadicNodeIndex (1 / 3) P))
      atTop (𝓝 L) := by
  have hv_pos := IsPhysicalTruss.shearAreaRatio_pos T
  let C₁ : ℝ := 1 / (T.shearModulus * T.shearArea * T.shearAreaRatio)
  let C₂ : ℝ := T.barLength ^ 2 / (T.youngModulus * T.inertia * T.inertiaRatio)
  let K : ℝ := 2 * T.cosAngle * T.sinAngle * T.barLength
  have hK_pos : 0 < K := by
    have := T.cosAngle_pos; have := T.sinAngle_pos; have := hT.barLength_pos; positivity
  have hC2_pos : 0 < C₂ := by
    have := hT.barLength_pos; have := hT.youngModulus_pos; have := hT.inertia_pos; positivity
  have hS1_even : Tendsto (fun k : ℕ ↦
      ∑ i ∈ Finset.Icc 1 (2 * k), horizontalOrientationSign (2 * k)
        (rightDyadicNodeIndex (1 / 3) (2 * k)) i * (T.shearAreaRatio / 4) ^ i)
      atTop (𝓝 ((T.shearAreaRatio / 4) / (1 - T.shearAreaRatio / 4) -
        2 * Real.dyadicPowerSeries (T.shearAreaRatio / 4) (sawtooth (1 / 3)))) :=
    (tendsto_signedDyadicGeomSum_rightDyadic (r := T.shearAreaRatio / 4) (by positivity)
      (by linarith) (by norm_num) (by norm_num)).comp tendsto_two_mul_atTop
  rcases eq_or_lt_of_le ha16 with ha_eq | ha_gt
  · have hS1_odd : Tendsto (fun k : ℕ ↦
        ∑ i ∈ Finset.Icc 1 (2 * k + 1), horizontalOrientationSign (2 * k + 1)
          (rightDyadicNodeIndex (1 / 3) (2 * k + 1)) i * (T.shearAreaRatio / 4) ^ i)
        atTop (𝓝 ((T.shearAreaRatio / 4) / (1 - T.shearAreaRatio / 4) -
          2 * Real.dyadicPowerSeries (T.shearAreaRatio / 4) (sawtooth (1 / 3)))) :=
      (tendsto_signedDyadicGeomSum_rightDyadic (r := T.shearAreaRatio / 4) (by positivity)
        (by linarith) (by norm_num) (by norm_num)).comp tendsto_two_mul_add_one_atTop
    have heven : Tendsto (fun k : ℕ ↦
        horizontalDisplacement (T.withLevels (2 * k)) (rightDyadicNodeIndex (1 / 3) (2 * k)))
        atTop (𝓝 (K * (C₁ * ((T.shearAreaRatio / 4) / (1 - T.shearAreaRatio / 4) -
          2 * Real.dyadicPowerSeries (T.shearAreaRatio / 4) (sawtooth (1 / 3))) -
          C₂ * (-4 / 3)))) := by
      refine Tendsto.congr' (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
        (((hS1_even.const_mul C₁).sub
          (tendsto_inv_two_pow_mul_signedThird_two_mul_sixteen.const_mul C₂)).const_mul K)
      dsimp only [K, C₁, C₂]
      rw [horizontalDisplacement_cancel_au_split T hau hA (by omega)
        (rightDyadicNodeIndex_mem_Icc (1 / 3) (2 * k)).1
        (rightDyadicNodeIndex_mem_Icc (1 / 3) (2 * k)).2, ← ha_eq,
        show (16 : ℝ) / 8 = 2 by norm_num]
    have hodd : Tendsto (fun k : ℕ ↦
        horizontalDisplacement (T.withLevels (2 * k + 1))
          (rightDyadicNodeIndex (1 / 3) (2 * k + 1)))
        atTop (𝓝 (K * (C₁ * ((T.shearAreaRatio / 4) / (1 - T.shearAreaRatio / 4) -
          2 * Real.dyadicPowerSeries (T.shearAreaRatio / 4) (sawtooth (1 / 3))) -
          C₂ * (-8 / 3)))) := by
      refine Tendsto.congr' (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
        (((hS1_odd.const_mul C₁).sub
          (tendsto_inv_two_pow_mul_signedThird_two_mul_add_one_sixteen.const_mul C₂)).const_mul K)
      dsimp only [K, C₁, C₂]
      rw [horizontalDisplacement_cancel_au_split T hau hA (by omega)
        (rightDyadicNodeIndex_mem_Icc (1 / 3) (2 * k + 1)).1
        (rightDyadicNodeIndex_mem_Icc (1 / 3) (2 * k + 1)).2, ← ha_eq,
        show (16 : ℝ) / 8 = 2 by norm_num]
    exact not_convergent_of_even_odd_ne heven hodd fun h ↦ by
      have hc : C₂ * (-4 / 3) = C₂ * (-8 / 3) := by
        have := mul_left_cancel₀ hK_pos.ne' h; linarith
      linarith [mul_left_cancel₀ hC2_pos.ne' hc]
  · have hS2 : Tendsto (fun k : ℕ ↦
        -((1 / (2 : ℝ) ^ (2 * k - 1)) * ∑ i ∈ Finset.Icc 1 (2 * k),
          horizontalOrientationSign (2 * k) (rightDyadicNodeIndex (1 / 3) (2 * k)) i *
            (T.inertiaRatio / 8) ^ i)) atTop atTop := by
      have heq : ∀ᶠ k : ℕ in atTop,
          -((1 / (2 : ℝ) ^ (2 * k - 1)) * ∑ i ∈ Finset.Icc 1 (2 * k),
            horizontalOrientationSign (2 * k) (rightDyadicNodeIndex (1 / 3) (2 * k)) i *
              (T.inertiaRatio / 8) ^ i) =
            (2 * T.inertiaRatio / (T.inertiaRatio + 8)) *
              ((T.inertiaRatio / 16) ^ (2 * k) + (-(1 / 4 : ℝ) ^ k)) := by
        filter_upwards [eventually_ge_atTop 1] with k hk
        rw [inv_two_pow_mul_signedThird_two_mul_eq hk (by linarith : 8 < T.inertiaRatio)]; ring
      refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
      have hpow : Tendsto (fun k : ℕ ↦ (T.inertiaRatio / 16) ^ (2 * k)) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt (by linarith : 1 < T.inertiaRatio / 16)).comp
          tendsto_two_mul_atTop
      have hcoef : (0 : ℝ) < 2 * T.inertiaRatio / (T.inertiaRatio + 8) := by positivity
      exact (hpow.atTop_add (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num)).neg).const_mul_atTop hcoef
    have heven : Tendsto (fun k : ℕ ↦
        horizontalDisplacement (T.withLevels (2 * k)) (rightDyadicNodeIndex (1 / 3) (2 * k)))
        atTop atTop := by
      refine Tendsto.congr' (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
        (((hS1_even.const_mul C₁).add_atTop (hS2.const_mul_atTop hC2_pos)).const_mul_atTop hK_pos)
      dsimp only
      rw [horizontalDisplacement_cancel_au_split T hau hA (by omega)
        (rightDyadicNodeIndex_mem_Icc (1 / 3) (2 * k)).1
        (rightDyadicNodeIndex_mem_Icc (1 / 3) (2 * k)).2]; ring
    exact not_convergent_of_even_atTop heven

private lemma horizontalDisplacement_cancel_au_at_one (T : BinaryTreeTruss)
    [hT : IsPhysicalTruss T] (hau : T.inertiaRatio = 4 * T.areaRatio)
    (hA : T.area = 6 * T.inertia / (5 * T.barLength ^ 2)) {P : ℕ} (hP : 1 ≤ P) :
    horizontalDisplacement (T.withLevels P) 1 =
      (2 * T.cosAngle * T.sinAngle * T.barLength) * (
        (1 / (T.shearModulus * T.shearArea * T.shearAreaRatio)) *
          geomSumIcc (T.shearAreaRatio / 4) P -
        (T.barLength ^ 2 / (T.youngModulus * T.inertia * T.inertiaRatio)) *
          ((1 / (2 : ℝ) ^ (P - 1)) * geomSumIcc (T.inertiaRatio / 8) P)) := by
  rw [horizontalDisplacement_cancel_au_split T hau hA hP le_rfl Nat.one_le_two_pow,
    sum_orientationSign_one_mul_pow, sum_orientationSign_one_mul_pow]

/-- Non-convergence in Cancellation Case 2 at $w_P = 1$ when $a > 16$ and $1 < v < 4$
(Eq. (56b) [TeX \label{eq:62b}]). -/
theorem not_convergent_horizontalDisplacement_cancel_au_at_one_of_gt_sixteen
    (T : BinaryTreeTruss) [hT : IsPhysicalTruss T] (ha16 : 16 < T.inertiaRatio)
    (hv4 : T.shearAreaRatio < 4) (hau : T.inertiaRatio = 4 * T.areaRatio)
    (hA : T.area = 6 * T.inertia / (5 * T.barLength ^ 2)) :
    ¬ ∃ L : ℝ, Tendsto (fun P : ℕ ↦ horizontalDisplacement (T.withLevels P) 1) atTop (𝓝 L) := by
  have hv_pos := IsPhysicalTruss.shearAreaRatio_pos T
  have hK_pos : 0 < 2 * T.cosAngle * T.sinAngle * T.barLength := by
    have := T.cosAngle_pos; have := T.sinAngle_pos; have := hT.barLength_pos; positivity
  have hC2_pos : 0 < T.barLength ^ 2 / (T.youngModulus * T.inertia * T.inertiaRatio) := by
    have := hT.barLength_pos; have := hT.youngModulus_pos; have := hT.inertia_pos; positivity
  have h1 := (tendsto_geomSumIcc_of_lt_one (r := T.shearAreaRatio / 4) (by positivity)
    (by linarith)).const_mul (1 / (T.shearModulus * T.shearArea * T.shearAreaRatio))
  have h2 := (tendsto_inv_two_pow_mul_geomSumIcc_atTop (r := T.inertiaRatio / 8)
    (by linarith)).const_mul_atTop hC2_pos
  have hatBot : Tendsto (fun P : ℕ ↦ horizontalDisplacement (T.withLevels P) 1) atTop atBot := by
    refine Tendsto.congr' (eventually_atTop.mpr ⟨1, fun P hP ↦ ?_⟩)
      ((h1.add_atBot (Filter.tendsto_neg_atTop_atBot.comp h2)).const_mul_atBot hK_pos)
    dsimp only [Function.comp_apply]
    rw [horizontalDisplacement_cancel_au_at_one T hau hA hP]; ring
  exact not_convergent_of_atBot hatBot

/-- Non-convergence in Cancellation Case 2 at $w_P = 1$ when $1 < a \le 16$ and $v \ge 4$
(Eq. (56b) [TeX \label{eq:62b}]). -/
theorem not_convergent_horizontalDisplacement_cancel_au_at_one_of_ge_four
    (T : BinaryTreeTruss) [hT : IsPhysicalTruss T] (ha16 : T.inertiaRatio ≤ 16)
    (hv4 : 4 ≤ T.shearAreaRatio) (hau : T.inertiaRatio = 4 * T.areaRatio)
    (hA : T.area = 6 * T.inertia / (5 * T.barLength ^ 2)) :
    ¬ ∃ L : ℝ, Tendsto (fun P : ℕ ↦ horizontalDisplacement (T.withLevels P) 1) atTop (𝓝 L) := by
  have ha_pos := IsPhysicalTruss.inertiaRatio_pos T
  have hv_pos := IsPhysicalTruss.shearAreaRatio_pos T
  have hK_pos : 0 < 2 * T.cosAngle * T.sinAngle * T.barLength := by
    have := T.cosAngle_pos; have := T.sinAngle_pos; have := hT.barLength_pos; positivity
  have hC1_pos : 0 < 1 / (T.shearModulus * T.shearArea * T.shearAreaRatio) := by
    have := hT.shearModulus_pos; have := hT.shearArea_pos; positivity
  have h1 := (tendsto_geomSumIcc_atTop (r := T.shearAreaRatio / 4) (by linarith)).const_mul_atTop
    hC1_pos
  let C₂ : ℝ := T.barLength ^ 2 / (T.youngModulus * T.inertia * T.inertiaRatio)
  rcases eq_or_lt_of_le ha16 with ha_eq | ha_lt
  · have h2 : Tendsto (fun P : ℕ ↦
        C₂ * ((1 / (2 : ℝ) ^ (P - 1)) * geomSumIcc (T.inertiaRatio / 8) P)) atTop (𝓝 (C₂ * 4)) := by
      have heq : ∀ᶠ P : ℕ in atTop,
          (1 / (2 : ℝ) ^ (P - 1)) * geomSumIcc (T.inertiaRatio / 8) P =
            4 - 4 * (1 / 2 : ℝ) ^ P := by
        filter_upwards [eventually_ge_atTop 1] with P hP
        have h2P1 : (2 : ℝ) ^ (P - 1) ≠ 0 := by positivity
        have h2P : (2 : ℝ) ^ P = 2 * (2 : ℝ) ^ (P - 1) := two_pow_eq_two_mul_pred hP
        rw [ha_eq, show (16 : ℝ) / 8 = 2 by norm_num,
          geomSumIcc_eq_of_one_lt (by norm_num : (1 : ℝ) < 2), one_div_pow, h2P]
        field_simp [h2P1]; ring
      simpa using (((tendsto_const_nhds (x := (4 : ℝ))).sub
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num)).const_mul 4)).congr' (heq.mono fun _ h ↦ h.symm)).const_mul C₂
    have hatTop : Tendsto (fun P : ℕ ↦ horizontalDisplacement (T.withLevels P) 1) atTop atTop := by
      refine Tendsto.congr' (eventually_atTop.mpr ⟨1, fun P hP ↦ ?_⟩)
        ((h1.atTop_add h2.neg).const_mul_atTop hK_pos)
      dsimp only; rw [horizontalDisplacement_cancel_au_at_one T hau hA hP]; ring
    exact not_convergent_of_atTop hatTop
  · have h2 := (tendsto_inv_two_pow_mul_geomSumIcc (r := T.inertiaRatio / 8) (by positivity)
      (by linarith)).const_mul C₂
    have hatTop : Tendsto (fun P : ℕ ↦ horizontalDisplacement (T.withLevels P) 1) atTop atTop := by
      refine Tendsto.congr' (eventually_atTop.mpr ⟨1, fun P hP ↦ ?_⟩)
        ((h1.atTop_add h2.neg).const_mul_atTop hK_pos)
      dsimp only; rw [horizontalDisplacement_cancel_au_at_one T hau hA hP]; ring
    exact not_convergent_of_atTop hatTop

/-- Universal divergence in Cancellation Case 2: for every $(a, v)$ with $a \ge 16$ or $v \ge 4$
(without extra side conditions), there exists an admissible node sequence
$w_P \in \{1, \dots, 2^P\}$ whose horizontal displacement fails to converge as $P \to \infty$
(Eq. (56b) [TeX \label{eq:62b}]). -/
theorem exists_not_convergent_horizontalDisplacement_cancel_au_of_ge
    (T : BinaryTreeTruss) [hT : IsPhysicalTruss T]
    (hge : 16 ≤ T.inertiaRatio ∨ 4 ≤ T.shearAreaRatio)
    (hau : T.inertiaRatio = 4 * T.areaRatio)
    (hA : T.area = 6 * T.inertia / (5 * T.barLength ^ 2)) :
    ∃ w : ℕ → ℕ, (∀ P, 1 ≤ P → 1 ≤ w P ∧ w P ≤ 2 ^ P) ∧
      ¬ ∃ L : ℝ, Tendsto (fun P : ℕ ↦ horizontalDisplacement (T.withLevels P) (w P))
        atTop (𝓝 L) := by
  by_cases hv4 : T.shearAreaRatio < 4
  · exact ⟨rightDyadicNodeIndex (1 / 3), fun P _ ↦ rightDyadicNodeIndex_mem_Icc (1 / 3) P,
      not_convergent_horizontalDisplacement_cancel_au_third_of_ge_sixteen
        T (hge.resolve_right (not_le.mpr hv4)) hv4 hau hA⟩
  · have hv_ge : 4 ≤ T.shearAreaRatio := not_lt.mp hv4
    by_cases ha16 : T.inertiaRatio ≤ 16
    · exact ⟨fun _ ↦ 1, fun _ _ ↦ ⟨le_rfl, Nat.one_le_two_pow⟩,
        not_convergent_horizontalDisplacement_cancel_au_at_one_of_ge_four T ha16 hv_ge hau hA⟩
    · have ha_gt : 16 < T.inertiaRatio := not_le.mp ha16
      have hv_pos := IsPhysicalTruss.shearAreaRatio_pos T
      let K : ℝ := 2 * T.cosAngle * T.sinAngle * T.barLength
      let C₁ : ℝ := 1 / (T.shearModulus * T.shearArea * T.shearAreaRatio)
      let C₂ : ℝ := T.barLength ^ 2 / (T.youngModulus * T.inertia * T.inertiaRatio)
      have hK_pos : 0 < K := by
        have := T.cosAngle_pos; have := T.sinAngle_pos; have := hT.barLength_pos; positivity
      have hC1_pos : 0 < C₁ := by
        have := hT.shearModulus_pos; have := hT.shearArea_pos; positivity
      have hC2_pos : 0 < C₂ := by
        have := hT.barLength_pos; have := hT.youngModulus_pos; have := hT.inertia_pos; positivity
      let M : ℝ := T.inertiaRatio / 16
      have hM_gt : 1 < M := by dsimp [M]; linarith
      have ha8M : T.inertiaRatio / 8 = 2 * M := by dsimp [M]; ring
      let α₁ : ℝ := C₁ * (T.shearAreaRatio / 4) / (T.shearAreaRatio / 4 - 1) -
        4 * C₂ * M / (2 * M - 1)
      let α₃ : ℝ := -(C₁ * (T.shearAreaRatio / 4) / (T.shearAreaRatio / 4 + 1)) +
        4 * C₂ * M / (2 * M + 1)
      by_cases hv_eq : T.shearAreaRatio = 4
      · refine ⟨fun _ ↦ 1, fun _ _ ↦ ⟨le_rfl, Nat.one_le_two_pow⟩, not_convergent_of_atBot ?_⟩
        have heq : ∀ᶠ P : ℕ in atTop, horizontalDisplacement (T.withLevels P) 1 =
            K * (-(4 * C₂ * M / (2 * M - 1)) * M ^ P +
              (C₁ * (P : ℝ) + 4 * C₂ * M / (2 * M - 1) * (1 / 2 : ℝ) ^ P)) := by
          filter_upwards [eventually_ge_atTop 1] with P hP
          rw [horizontalDisplacement_cancel_au_at_one T hau hA hP, hv_eq,
            show (4 : ℝ) / 4 = 1 by norm_num, geomSumIcc_one, ha8M,
            inv_two_pow_mul_geomSumIcc_two_mul hM_gt hP]
          have hC1_eq : 1 / (T.shearModulus * T.shearArea * 4) = C₁ := by dsimp [C₁]; rw [hv_eq]
          rw [hC1_eq]; change K * _ = _; ring
        refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
        have hdom : Tendsto (fun P : ℕ ↦
            -(4 * C₂ * M / (2 * M - 1)) * M ^ P + C₁ * (P : ℝ)) atTop atBot := by
          have hP : Tendsto (fun P : ℕ ↦ (P : ℝ) / M ^ P) atTop (𝓝 0) := by
            have hle : ∀ P : ℕ, (P : ℝ) ≤ (2 / (M - 1)) * ((1 + M) / 2) ^ P := fun P ↦ by
              have hpow := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ (M - 1) / 2) P
              have h1 : (1 : ℝ) + (M - 1) / 2 = (1 + M) / 2 := by ring
              rw [h1] at hpow
              calc (P : ℝ) = (2 / (M - 1)) * ((P : ℝ) * ((M - 1) / 2)) := by
                    field_simp [(by linarith : M - 1 ≠ 0)]
                _ ≤ (2 / (M - 1)) * ((1 + M) / 2) ^ P :=
                    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            refine squeeze_zero (fun P ↦ by positivity) (fun P ↦ ?_) (by
              simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := ((1 + M) / 2) / M)
                (by positivity) ((div_lt_one (by positivity)).mpr (by linarith))).const_mul
                (2 / (M - 1)))
            have hdivP : (((1 + M) / 2) / M) ^ P = ((1 + M) / 2) ^ P / M ^ P := div_pow _ _ P
            change (P : ℝ) / M ^ P ≤ (2 / (M - 1)) * (((1 + M) / 2) / M) ^ P
            rw [hdivP]
            exact (div_le_div_of_nonneg_right (hle P) (by positivity)).trans_eq (by ring)
          have hfac : Tendsto (fun P : ℕ ↦
              4 * C₂ * M / (2 * M - 1) - C₁ * ((P : ℝ) / M ^ P))
              atTop (𝓝 (4 * C₂ * M / (2 * M - 1))) := by
            simpa using tendsto_const_nhds.sub (hP.const_mul C₁)
          have hprod : Tendsto (fun P : ℕ ↦
              (4 * C₂ * M / (2 * M - 1) - C₁ * ((P : ℝ) / M ^ P)) * M ^ P) atTop atTop :=
            hfac.pos_mul_atTop (div_pos (by positivity) (by linarith))
              (tendsto_pow_atTop_atTop_of_one_lt hM_gt)
          have hprod_eq : (fun P : ℕ ↦ -(4 * C₂ * M / (2 * M - 1)) * M ^ P + C₁ * (P : ℝ)) =ᶠ[atTop]
              fun P : ℕ ↦ -((4 * C₂ * M / (2 * M - 1) - C₁ * ((P : ℝ) / M ^ P)) * M ^ P) := by
            filter_upwards [eventually_ge_atTop 1] with P _
            have hMP : M ^ P ≠ 0 := by positivity
            field_simp [hMP]; ring
          exact (Filter.tendsto_neg_atTop_atBot.comp hprod).congr' hprod_eq.symm
        have hrem : Tendsto (fun P : ℕ ↦
            4 * C₂ * M / (2 * M - 1) * (1 / 2 : ℝ) ^ P) atTop (𝓝 0) := by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num)).const_mul (4 * C₂ * M / (2 * M - 1))
        refine (Tendsto.congr' (eventually_atTop.mpr ⟨1, fun P _ ↦ by ring⟩)
          (hdom.atBot_add hrem)).const_mul_atBot hK_pos
      · have hv_gt : 4 < T.shearAreaRatio := lt_of_le_of_ne hv_ge (Ne.symm hv_eq)
        let r₁ : ℝ := T.shearAreaRatio / 4
        have hr1_gt : 1 < r₁ := by dsimp [r₁]; linarith
        by_cases hrate : r₁ = M
        · have hcomb : (2 * M - 1) * α₁ + (2 * M + 1) * α₃ =
              2 * C₁ * M ^ 2 / (M ^ 2 - 1) := by
            dsimp [α₁, α₃, r₁] at *; rw [hrate]
            field_simp [(by linarith : M - 1 ≠ 0), (by linarith : 2 * M - 1 ≠ 0),
              (by linarith : M + 1 ≠ 0), (by linarith : 2 * M + 1 ≠ 0),
              (by nlinarith : M ^ 2 - 1 ≠ 0)]; ring
          have hpos_comb : 0 < (2 * M - 1) * α₁ + (2 * M + 1) * α₃ := by
            rw [hcomb]; exact div_pos (by positivity) (by nlinarith)
          have hne_or : α₁ ≠ 0 ∨ α₃ ≠ 0 := by
            by_contra h; push Not at h
            rw [h.1, h.2, mul_zero, mul_zero, add_zero] at hpos_comb; linarith
          rcases hne_or with hα1 | hα3
          · refine ⟨fun _ ↦ 1, fun _ _ ↦ ⟨le_rfl, Nat.one_le_two_pow⟩,
              not_convergent_of_norm_atTop ?_⟩
            have heq : ∀ᶠ P : ℕ in atTop,
                |horizontalDisplacement (T.withLevels P) 1| =
                  K * |α₁ * M ^ P + (4 * C₂ * M / (2 * M - 1) * (1 / 2 : ℝ) ^ P -
                    C₁ * M / (M - 1))| := by
              filter_upwards [eventually_ge_atTop 1] with P hP
              rw [horizontalDisplacement_cancel_au_at_one T hau hA hP]
              change |K * (C₁ * geomSumIcc r₁ P -
                C₂ * ((1 / (2 : ℝ) ^ (P - 1)) * geomSumIcc (T.inertiaRatio / 8) P))| = _
              rw [hrate, geomSumIcc_eq_of_one_lt hM_gt, ha8M,
                inv_two_pow_mul_geomSumIcc_two_mul hM_gt hP]
              have hinner :
                  C₁ * (M * (M ^ P - 1) / (M - 1)) -
                    C₂ * (4 * M / (2 * M - 1) * (M ^ P - (1 / 2 : ℝ) ^ P)) =
                    α₁ * M ^ P + (4 * C₂ * M / (2 * M - 1) * (1 / 2 : ℝ) ^ P -
                      C₁ * M / (M - 1)) := by
                have hr1M : T.shearAreaRatio / 4 = M := hrate
                dsimp [α₁]; rw [hr1M]; ring
              rw [hinner, abs_mul, abs_of_pos hK_pos]
            refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
            have hmain : Tendsto (fun P : ℕ ↦ |α₁ * M ^ P|) atTop atTop := by
              simp_rw [abs_mul, abs_of_pos (by positivity : 0 < M ^ _)]
              exact (tendsto_pow_atTop_atTop_of_one_lt hM_gt).const_mul_atTop (abs_pos.mpr hα1)
            have hrem : Tendsto (fun P : ℕ ↦
                |4 * C₂ * M / (2 * M - 1) * (1 / 2 : ℝ) ^ P - C₁ * M / (M - 1)|)
                atTop (𝓝 |-(C₁ * M / (M - 1))|) := by
              simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
                (by norm_num)).const_mul (4 * C₂ * M / (2 * M - 1))).sub_const
                (C₁ * M / (M - 1))).abs
            exact (tendsto_atTop_mono (fun P ↦ abs_add_ge_sub_abs _ _)
              (hmain.atTop_add hrem.neg)).const_mul_atTop hK_pos
          · refine ⟨rightDyadicNodeIndex (1 / 3), fun P _ ↦ rightDyadicNodeIndex_mem_Icc (1 / 3) P,
              ?_⟩
            have heven : Tendsto (fun k : ℕ ↦
                |(fun P ↦ horizontalDisplacement (T.withLevels P)
                  (rightDyadicNodeIndex (1 / 3) P)) (2 * k)|) atTop atTop := by
              have heq : ∀ᶠ k : ℕ in atTop,
                  |horizontalDisplacement (T.withLevels (2 * k))
                    (rightDyadicNodeIndex (1 / 3) (2 * k))| =
                    K * |α₃ * M ^ (2 * k) + (C₁ * M / (M + 1) -
                      4 * C₂ * M / (2 * M + 1) * (1 / 4 : ℝ) ^ k)| := by
                filter_upwards [eventually_ge_atTop 1] with k hk
                rw [horizontalDisplacement_cancel_au_split T hau hA (by omega)
                    (rightDyadicNodeIndex_mem_Icc (1 / 3) (2 * k)).1
                    (rightDyadicNodeIndex_mem_Icc (1 / 3) (2 * k)).2]
                change |K * (C₁ * ∑ i ∈ Finset.Icc 1 (2 * k),
                    horizontalOrientationSign (2 * k) (rightDyadicNodeIndex (1 / 3) (2 * k)) i *
                      r₁ ^ i -
                  C₂ * ((1 / (2 : ℝ) ^ (2 * k - 1)) * ∑ i ∈ Finset.Icc 1 (2 * k),
                    horizontalOrientationSign (2 * k) (rightDyadicNodeIndex (1 / 3) (2 * k)) i *
                      (T.inertiaRatio / 8) ^ i))| = _
                rw [signedThird_two_mul_eq_of_one_lt hk hr1_gt,
                  inv_two_pow_mul_signedThird_two_mul_eq hk (by linarith : 8 < T.inertiaRatio)]
                have hinner :
                    C₁ * (-(r₁ / (r₁ + 1)) * (r₁ ^ (2 * k) - 1)) -
                      C₂ * (-((2 * T.inertiaRatio) / (T.inertiaRatio + 8)) *
                        ((T.inertiaRatio / 16) ^ (2 * k) - (1 / 4 : ℝ) ^ k)) =
                      α₃ * M ^ (2 * k) + (C₁ * M / (M + 1) -
                        4 * C₂ * M / (2 * M + 1) * (1 / 4 : ℝ) ^ k) := by
                  have haM : T.inertiaRatio = 16 * M := by dsimp [M]; ring
                  have hr1M : T.shearAreaRatio / 4 = M := hrate
                  rw [hrate, haM]
                  dsimp [α₃]; rw [hr1M, show (16 * M) / 16 = M by ring]
                  field_simp [(by linarith : M + 1 ≠ 0), (by linarith : 16 * M + 8 ≠ 0),
                    (by linarith : 2 * M + 1 ≠ 0)]; ring
                rw [hinner, abs_mul, abs_of_pos hK_pos]
              refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
              have hmain : Tendsto (fun k : ℕ ↦ |α₃ * M ^ (2 * k)|) atTop atTop := by
                simp_rw [abs_mul, abs_of_pos (by positivity : 0 < M ^ _)]
                exact ((tendsto_pow_atTop_atTop_of_one_lt hM_gt).comp
                  tendsto_two_mul_atTop).const_mul_atTop (abs_pos.mpr hα3)
              have hrem : Tendsto (fun k : ℕ ↦
                  |C₁ * M / (M + 1) - 4 * C₂ * M / (2 * M + 1) * (1 / 4 : ℝ) ^ k|)
                  atTop (𝓝 |C₁ * M / (M + 1)|) := by
                simpa using (tendsto_const_nhds.sub ((tendsto_pow_atTop_nhds_zero_of_lt_one
                  (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)).const_mul
                  (4 * C₂ * M / (2 * M + 1)))).abs
              exact (tendsto_atTop_mono (fun k ↦ abs_add_ge_sub_abs _ _)
                (hmain.atTop_add hrem.neg)).const_mul_atTop hK_pos
            exact fun ⟨L, hL⟩ ↦ not_convergent_of_even_atTop heven ⟨|L|, hL.abs⟩
        · refine ⟨fun _ ↦ 1, fun _ _ ↦ ⟨le_rfl, Nat.one_le_two_pow⟩,
            not_convergent_of_norm_atTop ?_⟩
          let c₂ : ℝ := 4 * C₂ * (M - 1) / (2 * M - 1)
          have hc2_pos : 0 < c₂ := div_pos (by nlinarith) (by linarith)
          have hsub : Tendsto (fun P : ℕ ↦
              |C₁ * geomSumIcc r₁ P - c₂ * geomSumIcc M P|) atTop atTop :=
            tendsto_sub_geomSumIcc_norm_atTop hC1_pos hc2_pos (by positivity) (by positivity)
              (Or.inl hr1_gt.le) fun h ↦ hrate h.1
          have heq : ∀ᶠ P : ℕ in atTop,
              |horizontalDisplacement (T.withLevels P) 1| =
                K * |(C₁ * geomSumIcc r₁ P - c₂ * geomSumIcc M P) +
                  4 * C₂ * M / (2 * M - 1) * ((1 / 2 : ℝ) ^ P - 1)| := by
            filter_upwards [eventually_ge_atTop 1] with P hP
            rw [horizontalDisplacement_cancel_au_at_one T hau hA hP]
            change |K * (C₁ * geomSumIcc r₁ P -
              C₂ * ((1 / (2 : ℝ) ^ (P - 1)) * geomSumIcc (T.inertiaRatio / 8) P))| = _
            rw [ha8M, inv_two_pow_mul_geomSumIcc_two_mul hM_gt hP, geomSumIcc_eq_of_one_lt hM_gt]
            have hinner :
                C₁ * geomSumIcc r₁ P -
                  C₂ * (4 * M / (2 * M - 1) * (M ^ P - (1 / 2 : ℝ) ^ P)) =
                  (C₁ * geomSumIcc r₁ P - c₂ * (M * (M ^ P - 1) / (M - 1))) +
                    4 * C₂ * M / (2 * M - 1) * ((1 / 2 : ℝ) ^ P - 1) := by
              dsimp [c₂]
              field_simp [(by linarith : M - 1 ≠ 0), (by linarith : 2 * M - 1 ≠ 0)]; ring
            rw [hinner, abs_mul, abs_of_pos hK_pos]
          have hrem : Tendsto (fun P : ℕ ↦
              |4 * C₂ * M / (2 * M - 1) * ((1 / 2 : ℝ) ^ P - 1)|)
              atTop (𝓝 |-(4 * C₂ * M / (2 * M - 1))|) := by
            simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
              (by norm_num)).sub_const (1 : ℝ)).const_mul (4 * C₂ * M / (2 * M - 1))).abs
          exact Tendsto.congr' (heq.mono fun _ h ↦ h.symm)
            ((tendsto_atTop_mono (fun P ↦ abs_add_ge_sub_abs _ _)
              (hsub.atTop_add hrem.neg)).const_mul_atTop hK_pos)

end InfiniteLimits

end Papers.arxiv_2012_01005
