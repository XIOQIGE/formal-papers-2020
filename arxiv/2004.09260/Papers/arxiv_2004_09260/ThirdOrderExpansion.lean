module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Gournay, "Balancing non-rectangular
   tables", arXiv:2004.09260 (v3), https://arxiv.org/abs/2004.09260. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Papers.arxiv_2004_09260.EqualHovering
public import Papers.arxiv_2004_09260.FourierModes

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Third-Order Expansion and Rational Degenerate Terrains (`arXiv:2004.09260v3`)

This module formalizes Section 5.2 (Proposition 5.2, `wobbly28.tex`, lines 727–804) of Antoine
Gournay, *Balancing non-rectangular tables* (`arXiv:2004.09260v3`):

1. **Radial Lipschitz extension (`radialExtend`)**: extending a function from the closed unit disc
   `Metric.closedBall (0 : ℂ) 1` via `z ↦ g(z / |z|)` outside the disc preserves its Lipschitz
   constant.
2. **Complex gradient (`gradC`) and second-order Taylor remainder**: explicit gradient
   `gradC g z = ⟨fderiv ℝ g z 1, fderiv ℝ g z I⟩` and exact second-order Taylor estimate on the
   closed unit disc.
3. **Proposition 5.2 (`RigidTable.abs_wobbleAC_sub_thirdOrder_le`,
   `RigidTable.thirdOrderRem_div_pow_five_monotone_and_tendsto`)**: for `r = 1` and
   `g = ε g₁ + ε³ g₃` on the closed unit disc, exact third-order approximation
   `|w_AC(θ) - ε F_0^{(1)}(θ) - ε³ (w_3(θ) + F_0^{(3)}(θ))| ≤ R(ε)` together with monotonicity
   and finite `ε → 0⁺` limit of `R(ε) / ε⁵`.

## Main declarations

* `Papers.arxiv_2004_09260.radialProj`, `Papers.arxiv_2004_09260.radialExtend`
* `Papers.arxiv_2004_09260.gradC`
* `Papers.arxiv_2004_09260.RigidTable.idealTilt`,
  `Papers.arxiv_2004_09260.RigidTable.thirdOrderWobble`,
  `Papers.arxiv_2004_09260.RigidTable.thirdOrderRem`
* `Papers.arxiv_2004_09260.RigidTable.abs_wobbleAC_sub_thirdOrder_le` (Proposition 5.2)
* `Papers.arxiv_2004_09260.RigidTable.thirdOrderRem_div_pow_five_monotone_and_tendsto`
  (Proposition 5.2, monotonicity & limit)
-/

public section

namespace Papers.arxiv_2004_09260

open Filter Topology

/-! ### 1. Radial Projection and Lipschitz Extension from the Closed Unit Disc -/

/-- Radial projection onto the closed unit disc `Metric.closedBall (0 : ℂ) 1`. -/
@[expose]
noncomputable def radialProj (z : ℂ) : ℂ :=
  if ‖z‖ ≤ 1 then z else (‖z‖⁻¹ : ℝ) • z

/-- Radial extension of `g : ℂ → ℝ` from the closed unit disc: `g(z)` for `‖z‖ ≤ 1` and
`g(z / ‖z‖)` for `‖z‖ > 1` (`§5.2`, line 739). -/
@[expose]
noncomputable def radialExtend (g : ℂ → ℝ) (z : ℂ) : ℝ :=
  g (radialProj z)

theorem radialProj_eq_self {z : ℂ} (hz : ‖z‖ ≤ 1) : radialProj z = z := by
  simp [radialProj, hz]

theorem radialExtend_eq_self (g : ℂ → ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1) : radialExtend g z = g z := by
  simp [radialExtend, radialProj_eq_self hz]

theorem norm_radialProj_le_one (z : ℂ) : ‖radialProj z‖ ≤ 1 := by
  by_cases hz : ‖z‖ ≤ 1
  · simp [radialProj, hz]
  · have hpos : 0 < ‖z‖ := by linarith
    simp [radialProj, hz, inv_mul_cancel₀ hpos.ne']

theorem radialProj_mem_closedBall (z : ℂ) : radialProj z ∈ Metric.closedBall (0 : ℂ) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_radialProj_le_one z

/-- Radial projection onto the closed unit disc is `1`-Lipschitz. -/
theorem norm_radialProj_sub_le (x y : ℂ) : ‖radialProj x - radialProj y‖ ≤ ‖x - y‖ := by
  have hcase_in_out : ∀ {u v : ℂ}, ‖u‖ ≤ 1 → 1 < ‖v‖ →
      ‖u - (‖v‖⁻¹ : ℝ) • v‖ ≤ ‖u - v‖ := by
    intro u v hu hv
    have hv_pos : 0 < ‖v‖ := by linarith
    have hcs : inner ℝ u v ≤ ‖u‖ * ‖v‖ := real_inner_le_norm u v
    have hnorm_v1 : ‖(‖v‖⁻¹ : ℝ) • v‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
    have hsq1 : ‖u - (‖v‖⁻¹ : ℝ) • v‖ ^ 2 = ‖u‖ ^ 2 - 2 * ‖v‖⁻¹ * inner ℝ u v + 1 := by
      rw [norm_sub_sq_real, hnorm_v1, one_pow, real_inner_smul_right]; ring
    have hsq2 : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * inner ℝ u v + ‖v‖ ^ 2 := by
      rw [norm_sub_sq_real]
    have hdiff : ‖u - v‖ ^ 2 - ‖u - (‖v‖⁻¹ : ℝ) • v‖ ^ 2 =
        (‖v‖ - 1) * (‖v‖ + 1 - 2 * ‖v‖⁻¹ * inner ℝ u v) := by
      rw [hsq1, hsq2]
      have : ‖v‖ * ‖v‖⁻¹ = 1 := mul_inv_cancel₀ hv_pos.ne'
      linear_combination (2 * inner ℝ u v) * this
    have hinner_le : ‖v‖⁻¹ * inner ℝ u v ≤ 1 := by
      calc
        ‖v‖⁻¹ * inner ℝ u v ≤ ‖v‖⁻¹ * (‖u‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hv_pos.le)
        _ = ‖u‖ * (‖v‖⁻¹ * ‖v‖) := by ring
        _ = ‖u‖ := by rw [inv_mul_cancel₀ hv_pos.ne', mul_one]
        _ ≤ 1 := hu
    have hge : 0 ≤ ‖u - v‖ ^ 2 - ‖u - (‖v‖⁻¹ : ℝ) • v‖ ^ 2 := by
      rw [hdiff]; exact mul_nonneg (by linarith) (by linarith)
    nlinarith [norm_nonneg (u - (‖v‖⁻¹ : ℝ) • v), norm_nonneg (u - v)]
  by_cases hx : ‖x‖ ≤ 1
  · by_cases hy : ‖y‖ ≤ 1
    · simp [radialProj, hx, hy]
    · push Not at hy
      simpa [radialProj, hx, not_le.mpr hy] using hcase_in_out hx hy
  · push Not at hx
    by_cases hy : ‖y‖ ≤ 1
    · rw [norm_sub_rev (radialProj x), norm_sub_rev x]
      simpa [radialProj, not_le.mpr hx, hy] using hcase_in_out hy hx
    · push Not at hy
      have hx_pos : 0 < ‖x‖ := by linarith
      have hy_pos : 0 < ‖y‖ := by linarith
      have hnx1 : ‖(‖x‖⁻¹ : ℝ) • x‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
      have hny1 : ‖(‖y‖⁻¹ : ℝ) • y‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le), inv_mul_cancel₀ hy_pos.ne']
      have hcs : inner ℝ x y ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
      have hsq1 : ‖(‖x‖⁻¹ : ℝ) • x - (‖y‖⁻¹ : ℝ) • y‖ ^ 2 =
          2 - 2 * (‖x‖⁻¹ * ‖y‖⁻¹ * inner ℝ x y) := by
        rw [norm_sub_sq_real, hnx1, hny1, real_inner_smul_left, real_inner_smul_right]; ring
      have hsq2 : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * inner ℝ x y + ‖y‖ ^ 2 := by
        rw [norm_sub_sq_real]
      have hdiff : ‖x - y‖ ^ 2 - ‖(‖x‖⁻¹ : ℝ) • x - (‖y‖⁻¹ : ℝ) • y‖ ^ 2 =
          (‖x‖ - ‖y‖) ^ 2 +
            2 * (‖x‖ * ‖y‖ - 1) * (1 - ‖x‖⁻¹ * ‖y‖⁻¹ * inner ℝ x y) := by
        rw [hsq1, hsq2]
        have hxy : (‖x‖ * ‖y‖) * (‖x‖⁻¹ * ‖y‖⁻¹) = 1 := by
          field_simp [hx_pos.ne', hy_pos.ne']
        linear_combination (2 * inner ℝ x y) * hxy
      have hprod_gt : 1 < ‖x‖ * ‖y‖ := by nlinarith
      have hcos_le : ‖x‖⁻¹ * ‖y‖⁻¹ * inner ℝ x y ≤ 1 := by
        calc
          ‖x‖⁻¹ * ‖y‖⁻¹ * inner ℝ x y ≤ (‖x‖⁻¹ * ‖y‖⁻¹) * (‖x‖ * ‖y‖) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
          _ = 1 := by field_simp [hx_pos.ne', hy_pos.ne']
      have hge : 0 ≤ ‖x - y‖ ^ 2 - ‖(‖x‖⁻¹ : ℝ) • x - (‖y‖⁻¹ : ℝ) • y‖ ^ 2 := by
        rw [hdiff]
        have h2 : 0 ≤ 2 * (‖x‖ * ‖y‖ - 1) * (1 - ‖x‖⁻¹ * ‖y‖⁻¹ * inner ℝ x y) := by
          have : 0 ≤ ‖x‖ * ‖y‖ - 1 := by linarith
          have : 0 ≤ 1 - ‖x‖⁻¹ * ‖y‖⁻¹ * inner ℝ x y := by linarith
          positivity
        nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
      simp only [radialProj, not_le.mpr hx, not_le.mpr hy, ↓reduceIte]
      nlinarith [norm_nonneg ((‖x‖⁻¹ : ℝ) • x - (‖y‖⁻¹ : ℝ) • y), norm_nonneg (x - y)]

/-- Radial extension preserves any Lipschitz constant from `Metric.closedBall (0 : ℂ) 1`. -/
theorem lipschitzWith_radialExtend {g : ℂ → ℝ} {L : NNReal}
    (hg : LipschitzOnWith L g (Metric.closedBall 0 1)) :
    LipschitzWith L (radialExtend g) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  have h := hg.dist_le_mul (radialProj x) (radialProj_mem_closedBall x)
    (radialProj y) (radialProj_mem_closedBall y)
  calc
    dist (radialExtend g x) (radialExtend g y)
      ≤ (L : ℝ) * dist (radialProj x) (radialProj y) := h
    _ ≤ (L : ℝ) * dist x y := by
        rw [Complex.dist_eq, Complex.dist_eq]
        exact mul_le_mul_of_nonneg_left (norm_radialProj_sub_le x y) (NNReal.coe_nonneg L)

/-! ### 2. Complex Gradient and Second-Order Taylor Remainder on the Closed Unit Disc -/

/-- The gradient of `g : ℂ → ℝ` at `z`, identified with a complex number so that
`⟨gradC g z, w⟩ = fderiv ℝ g z w` for all `w : ℂ`. -/
@[expose]
noncomputable def gradC (g : ℂ → ℝ) (z : ℂ) : ℂ :=
  ⟨fderiv ℝ g z 1, fderiv ℝ g z Complex.I⟩

theorem inner_gradC (g : ℂ → ℝ) (z w : ℂ) :
    inner ℝ (gradC g z) w = fderiv ℝ g z w := by
  have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by
    apply Complex.ext <;> simp
  conv_rhs => rw [hw]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, complex_inner_eq]
  simp only [gradC]; ring

theorem norm_gradC_eq (g : ℂ → ℝ) (z : ℂ) : ‖gradC g z‖ = ‖fderiv ℝ g z‖ := by
  apply le_antisymm
  · by_cases hv : gradC g z = 0
    · simp [hv]
    · have hpos : 0 < ‖gradC g z‖ := norm_pos_iff.mpr hv
      have h1 : ‖gradC g z‖ ^ 2 ≤ ‖fderiv ℝ g z‖ * ‖gradC g z‖ := by
        calc
          ‖gradC g z‖ ^ 2 = inner ℝ (gradC g z) (gradC g z) :=
            (real_inner_self_eq_norm_sq _).symm
          _ = fderiv ℝ g z (gradC g z) := inner_gradC g z (gradC g z)
          _ ≤ |fderiv ℝ g z (gradC g z)| := le_abs_self _
          _ = ‖fderiv ℝ g z (gradC g z)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖fderiv ℝ g z‖ * ‖gradC g z‖ := ContinuousLinearMap.le_opNorm _ _
      nlinarith
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_
    rw [← inner_gradC g z w, Real.norm_eq_abs]
    exact abs_real_inner_le_norm (gradC g z) w

theorem gradC_eq_of_hasFDerivAt {g : ℂ → ℝ} {z v : ℂ} {L : ℂ →L[ℝ] ℝ}
    (h : HasFDerivAt g L z) (hL : ∀ w, L w = inner ℝ v w) :
    gradC g z = v := by
  have hfd := h.fderiv
  apply Complex.ext
  · simp [gradC, hfd, hL]
  · simp [gradC, hfd, hL]

/-- Mean value bound on the closed unit disc from a uniform gradient bound. -/
theorem lipschitzOn_closedBall_of_gradC_le {g : ℂ → ℝ} {L : NNReal}
    (hg : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, DifferentiableAt ℝ g z)
    (hL : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖gradC g z‖ ≤ (L : ℝ)) :
    LipschitzOnWith L g (Metric.closedBall 0 1) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  have hconv : Convex ℝ (Metric.closedBall (0 : ℂ) 1) := convex_closedBall 0 1
  have hbound := hconv.norm_image_sub_le_of_norm_fderiv_le hg
    (fun z hz ↦ by rw [← norm_gradC_eq]; exact hL z hz) hy hx
  simpa [Real.dist_eq, Complex.dist_eq] using hbound

/-- Second-order Taylor bound on the closed unit disc from a uniform `D² g` bound (`§5.2`,
line 792). -/
theorem taylor_second_order_closedBall {g : ℂ → ℝ} {M : ℝ} (_hM : 0 ≤ M)
    (hg : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 g z)
    (hD2 : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ M)
    {u x : ℂ} (hu : u ∈ Metric.closedBall (0 : ℂ) 1) (hx : x ∈ Metric.closedBall (0 : ℂ) 1) :
    |g x - g u - inner ℝ (gradC g u) (x - u)| ≤ (1 / 2) * M * ‖x - u‖ ^ 2 := by
  set v : ℂ := x - u
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, u + t • v ∈ Metric.closedBall (0 : ℂ) 1 := by
    intro t ht
    have hcomb : u + t • v = (1 - t) • u + t • x := by simp only [v]; module
    rw [hcomb]
    exact (convex_closedBall (0 : ℂ) 1) hu hx (by linarith [ht.2]) ht.1 (by ring)
  have hfd_diff : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, DifferentiableAt ℝ (fderiv ℝ g) z := by
    intro z hz
    have hcd1 : ContDiffAt ℝ 1 (fderiv ℝ g) z :=
      (hg z hz).fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
    exact hcd1.differentiableAt one_ne_zero
  have hfd_lip : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ g (u + t • v) - fderiv ℝ g u‖ ≤ M * (t * ‖v‖) := by
    intro t ht
    have hbound := (convex_closedBall (0 : ℂ) 1).norm_image_sub_le_of_norm_fderiv_le
      hfd_diff hD2 hu (hseg t ht)
    have hnorm : ‖(u + t • v) - u‖ = t * ‖v‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    rwa [hnorm] at hbound
  let h : ℝ → ℝ := fun t ↦ g (u + t • v) - t * inner ℝ (gradC g u) v
  let h' : ℝ → ℝ := fun t ↦ fderiv ℝ g (u + t • v) v - inner ℝ (gradC g u) v
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt h (h' t) t := by
    intro t ht
    have hline : HasDerivAt (fun s : ℝ ↦ u + s • v) v t := by
      simpa using (hasDerivAt_id t).smul_const v |>.const_add u
    have hg_diff : HasFDerivAt g (fderiv ℝ g (u + t • v)) (u + t • v) :=
      ((hg _ (hseg t ht)).differentiableAt (by norm_num)).hasFDerivAt
    have h1 : HasDerivAt (fun s : ℝ ↦ g (u + s • v)) (fderiv ℝ g (u + t • v) v) t :=
      hg_diff.comp_hasDerivAt (l := g) t hline
    have h2 : HasDerivAt (fun s : ℝ ↦ s * inner ℝ (gradC g u) v) (inner ℝ (gradC g u) v) t := by
      simpa using (hasDerivAt_id t).mul_const (inner ℝ (gradC g u) v)
    exact h1.sub h2
  have hcont : ContinuousOn h' (Set.Icc 0 1) := by
    have hfd_cont : ContinuousOn (fderiv ℝ g) (Metric.closedBall (0 : ℂ) 1) :=
      fun z hz ↦ (hfd_diff z hz).continuousAt.continuousWithinAt
    have hline_cont : Continuous (fun t : ℝ ↦ u + t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have h1 : ContinuousOn (fun t : ℝ ↦ fderiv ℝ g (u + t • v)) (Set.Icc 0 1) :=
      hfd_cont.comp hline_cont.continuousOn fun t ht ↦ hseg t ht
    have heval : Continuous (fun L : ℂ →L[ℝ] ℝ ↦ L v) :=
      (ContinuousLinearMap.apply ℝ ℝ v).continuous
    exact (heval.comp_continuousOn h1).sub continuousOn_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hderiv t (by simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using ht))
    (hcont.intervalIntegrable_of_Icc zero_le_one)
  have hval : h 1 - h 0 = g x - g u - inner ℝ (gradC g u) v := by
    simp only [h, one_smul, zero_smul, add_zero, one_mul, zero_mul, sub_zero, v, add_sub_cancel]
    ring
  rw [hval] at hftc
  rw [← hftc]
  have hbound_int : ∀ t ∈ Set.Icc (0 : ℝ) 1, |h' t| ≤ (M * ‖v‖ ^ 2) * t := by
    intro t ht
    have heq : h' t = (fderiv ℝ g (u + t • v) - fderiv ℝ g u) v := by
      simp only [h', sub_apply, inner_gradC]
    rw [heq, ← Real.norm_eq_abs]
    calc
      ‖(fderiv ℝ g (u + t • v) - fderiv ℝ g u) v‖
        ≤ ‖fderiv ℝ g (u + t • v) - fderiv ℝ g u‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (M * (t * ‖v‖)) * ‖v‖ := mul_le_mul_of_nonneg_right (hfd_lip t ht) (norm_nonneg v)
      _ = (M * ‖v‖ ^ 2) * t := by ring
  have hint_id : ∫ t in (0 : ℝ)..1, t = 1 / 2 := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := (1 : ℝ))
      (f := fun t : ℝ ↦ t * t / 2) (f' := fun t : ℝ ↦ t)
      (fun t _ ↦ by
        have hd : HasDerivAt (fun x : ℝ ↦ x * x / 2) ((1 * t + t * 1) / 2) t :=
          ((hasDerivAt_id' t).mul (hasDerivAt_id' t)).div_const (2 : ℝ)
        simpa [show (1 * t + t * 1) / (2 : ℝ) = t by ring] using hd)
      (continuous_id.intervalIntegrable _ _)
    norm_num at h1; exact h1
  calc
    |∫ t in (0 : ℝ)..1, h' t|
      ≤ ∫ t in (0 : ℝ)..1, |h' t| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, (M * ‖v‖ ^ 2) * t :=
          intervalIntegral.integral_mono_on zero_le_one
            (hcont.abs.intervalIntegrable_of_Icc zero_le_one)
            ((continuous_const.mul continuous_id).intervalIntegrable _ _)
            hbound_int
    _ = (1 / 2) * M * ‖v‖ ^ 2 := by
          rw [intervalIntegral.integral_const_mul, hint_id]; ring

/-! ### 3. Proposition 5.2 (Exact Third-Order Expansion and Remainder Monotonicity) -/

/-- The idealised tilt `q_0(θ)` of a terrain `g` at rotation angle `θ` (`§5.2`, lines 747–752):
the unique vector with `(u_A - u_C) · q_0(θ) = g(u_A) - g(u_C)` and
`(u_B - u_D) · q_0(θ) = g(u_B) - g(u_D)`. -/
@[expose]
noncomputable def RigidTable.idealTilt (T : RigidTable) (g : ℂ → ℝ) (θ : ℝ) : ℂ :=
  T.hoverMap g θ 0

theorem RigidTable.idealTilt_inner_AC (T : RigidTable) (g : ℂ → ℝ) (θ : ℝ) :
    inner ℝ (rot θ * T.foot .A - rot θ * T.foot .C) (T.idealTilt g θ) =
      g (rot θ * T.foot .A) - g (rot θ * T.foot .C) := by
  have hcross : (star (rot θ * T.diagDir1) * (rot θ * T.diagDir2)).im ≠ 0 := by
    rw [im_star_rot_mul]; exact T.diagDir_cross_ne_zero
  have h := inner_left_solve2 hcross
    ((g (footHoriz (rot θ * T.foot .A) 0) - g (footHoriz (rot θ * T.foot .C) 0)) / T.diag1)
    ((g (footHoriz (rot θ * T.foot .B) 0) - g (footHoriz (rot θ * T.foot .D) 0)) / T.diag2)
  change inner ℝ (rot θ * T.diagDir1) (T.idealTilt g θ) = _ at h
  have hfh : ∀ u : ℂ, footHoriz u 0 = u := fun u ↦ by simp [footHoriz_eq, tiltShift_eq]
  simp only [hfh] at h
  have hd : rot θ * T.diagDir1 = (T.diag1⁻¹ : ℝ) • (rot θ * T.foot .A - rot θ * T.foot .C) := by
    rw [RigidTable.diagDir1_eq, Complex.real_smul, Complex.real_smul, mul_sub]; ring
  rw [hd, real_inner_smul_left, inv_mul_eq_div, div_left_inj₀ T.diag1_pos.ne'] at h
  exact h

theorem RigidTable.idealTilt_inner_BD (T : RigidTable) (g : ℂ → ℝ) (θ : ℝ) :
    inner ℝ (rot θ * T.foot .B - rot θ * T.foot .D) (T.idealTilt g θ) =
      g (rot θ * T.foot .B) - g (rot θ * T.foot .D) := by
  have hcross : (star (rot θ * T.diagDir1) * (rot θ * T.diagDir2)).im ≠ 0 := by
    rw [im_star_rot_mul]; exact T.diagDir_cross_ne_zero
  have h := inner_right_solve2 hcross
    ((g (footHoriz (rot θ * T.foot .A) 0) - g (footHoriz (rot θ * T.foot .C) 0)) / T.diag1)
    ((g (footHoriz (rot θ * T.foot .B) 0) - g (footHoriz (rot θ * T.foot .D) 0)) / T.diag2)
  change inner ℝ (rot θ * T.diagDir2) (T.idealTilt g θ) = _ at h
  have hfh : ∀ u : ℂ, footHoriz u 0 = u := fun u ↦ by simp [footHoriz_eq, tiltShift_eq]
  simp only [hfh] at h
  have hd : rot θ * T.diagDir2 = (T.diag2⁻¹ : ℝ) • (rot θ * T.foot .B - rot θ * T.foot .D) := by
    rw [RigidTable.diagDir2_eq, Complex.real_smul, Complex.real_smul, mul_sub]; ring
  rw [hd, real_inner_smul_left, inv_mul_eq_div, div_left_inj₀ T.diag2_pos.ne'] at h
  exact h

theorem RigidTable.eq_idealTilt_of_inner (T : RigidTable) {g : ℂ → ℝ} {θ : ℝ} {q : ℂ}
    (hAC : inner ℝ (rot θ * T.foot .A - rot θ * T.foot .C) q =
      g (rot θ * T.foot .A) - g (rot θ * T.foot .C))
    (hBD : inner ℝ (rot θ * T.foot .B - rot θ * T.foot .D) q =
      g (rot θ * T.foot .B) - g (rot θ * T.foot .D)) :
    q = T.idealTilt g θ := by
  have hcross : (star (rot θ * T.diagDir1) * (rot θ * T.diagDir2)).im ≠ 0 := by
    rw [im_star_rot_mul]; exact T.diagDir_cross_ne_zero
  have hfh : ∀ u : ℂ, footHoriz u 0 = u := fun u ↦ by simp [footHoriz_eq, tiltShift_eq]
  rw [RigidTable.idealTilt, RigidTable.hoverMap_eq]
  simp only [hfh]
  refine eq_solve2_of_inner_eq hcross ?_ ?_
  · have hd : rot θ * T.diagDir1 = (T.diag1⁻¹ : ℝ) • (rot θ * T.foot .A - rot θ * T.foot .C) := by
      rw [RigidTable.diagDir1_eq, Complex.real_smul, Complex.real_smul, mul_sub]; ring
    rw [hd, real_inner_smul_left, inv_mul_eq_div, hAC]
  · have hd : rot θ * T.diagDir2 = (T.diag2⁻¹ : ℝ) • (rot θ * T.foot .B - rot θ * T.foot .D) := by
      rw [RigidTable.diagDir2_eq, Complex.real_smul, Complex.real_smul, mul_sub]; ring
    rw [hd, real_inner_smul_left, inv_mul_eq_div, hBD]

/-- The third-order wobbling term `w_3(θ)` of Proposition 5.2 (`wobbly28.tex`, line 773):
`w_3(θ) = -(1/2) ∑_E c_E (∇g₁(u_E) · q_0(θ)) (u_E · q_0(θ))`. -/
@[expose]
noncomputable def RigidTable.thirdOrderWobble (T : RigidTable) (g₁ : ℂ → ℝ) (θ : ℝ) : ℝ :=
  -(1 / 2) * ∑ E : TableLeg,
    T.cWeight E *
      inner ℝ (gradC g₁ (rot θ * T.foot E)) (T.idealTilt g₁ θ) *
      inner ℝ (rot θ * T.foot E) (T.idealTilt g₁ θ)

/-- The explicit fifth-order remainder `R(ε)` of Proposition 5.2 (`wobbly28.tex`, lines 756–766). -/
@[expose]
noncomputable def RigidTable.thirdOrderRem (T : RigidTable)
    (L₁ M₁ L₃ P P₃ ε : ℝ) : ℝ :=
  let L := ε * L₁ + ε ^ 3 * L₃
  let t₀ := L * T.K
  let t₁ := min t₀ (ε * P + ε ^ 3 * P₃ + (2 * T.K * L / T.dMin) * fHalf (t₀ ^ 2) * t₀ ^ 2)
  let Φ₁ := fHalf (t₁ ^ 2) * t₁ ^ 2
  let δ := ε ^ 3 * P₃ + (2 * T.K * L / T.dMin) * Φ₁
  ε * M₁ * Φ₁ ^ 2 +
    2 * ε * L₁ * ((fHalf (t₁ ^ 2) - 1 / 2) * t₁ ^ 2 + (1 / 2) * (t₁ + ε * P) * δ) +
    2 * ε ^ 3 * L₃ * Φ₁

private theorem fHalf_monotoneOn : MonotoneOn fHalf (Set.Icc (0 : ℝ) 1) := by
  intro a ha b hb hab
  rw [fHalf_eq, fHalf_eq]
  have h1 : 0 < 1 + Real.sqrt (1 - b) := by linarith [Real.sqrt_nonneg (1 - b)]
  have h2 : 1 + Real.sqrt (1 - b) ≤ 1 + Real.sqrt (1 - a) := by
    gcongr
  exact one_div_le_one_div_of_le h1 h2

private theorem fHalf_ge_half {s : ℝ} (hs : 0 ≤ s) : 1 / 2 ≤ fHalf s := by
  rw [fHalf_eq]
  have hrt : Real.sqrt (1 - s) ≤ 1 := by
    have h1 : Real.sqrt (1 - s) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
    rwa [Real.sqrt_one] at h1
  have hden : 0 < 1 + Real.sqrt (1 - s) := by linarith [Real.sqrt_nonneg (1 - s)]
  rw [div_le_div_iff₀ two_pos hden]; linarith

private theorem fHalf_sub_half_eq {s : ℝ} (hs : s ≤ 1) :
    fHalf s - 1 / 2 = s / (2 * (1 + Real.sqrt (1 - s)) ^ 2) := by
  rw [fHalf_eq]
  have hden : 1 + Real.sqrt (1 - s) ≠ 0 := by linarith [Real.sqrt_nonneg (1 - s)]
  have hsq : Real.sqrt (1 - s) ^ 2 = 1 - s := Real.sq_sqrt (by linarith)
  field_simp [hden]
  linear_combination -hsq

/-- **Proposition 5.2** (`wobbly28.tex`, lines 755–799): exact third-order approximation of
`w_AC(θ)` on `g = ε g₁ + ε³ g₃` (for `r = 1`), with remainder bounded by `R(ε)`. -/
theorem RigidTable.abs_wobbleAC_sub_thirdOrder_le (T : RigidTable) (hr : T.radius = 1)
    {g g₁ g₃ : ℂ → ℝ} {L : NNReal} (hg : LipschitzWith L g) (hL : T.SmallL L)
    {L₁ M₁ L₃ P P₃ ε : ℝ} (hε : 0 < ε) (hL₁_nn : 0 ≤ L₁) (hM₁_nn : 0 ≤ M₁)
    (hL₃_nn : 0 ≤ L₃) (_hP_nn : 0 ≤ P) (_hP₃_nn : 0 ≤ P₃)
    (hL_eq : (L : ℝ) = ε * L₁ + ε ^ 3 * L₃)
    (hg_eq : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, g z = ε * g₁ z + ε ^ 3 * g₃ z)
    (hg₁_cd : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 g₁ z)
    (hgrad₁ : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖gradC g₁ z‖ ≤ L₁)
    (hD2₁ : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ‖fderiv ℝ (fderiv ℝ g₁) z‖ ≤ M₁)
    (hlip₃ : ∀ x ∈ Metric.closedBall (0 : ℂ) 1, ∀ y ∈ Metric.closedBall (0 : ℂ) 1,
      |g₃ x - g₃ y| ≤ L₃ * ‖x - y‖)
    (hP : ∀ θ : ℝ, ‖T.idealTilt g₁ θ‖ ≤ P)
    (hP₃ : ∀ θ : ℝ, ‖T.idealTilt g₃ θ‖ ≤ P₃)
    (θ : ℝ) :
    |T.wobbleAC g hg hL θ - ε * T.idealWobble g₁ θ -
        ε ^ 3 * (T.thirdOrderWobble g₁ θ + T.idealWobble g₃ θ)| ≤
      T.thirdOrderRem L₁ M₁ L₃ P P₃ ε := by
  set q := T.tiltAC g hg hL θ
  set q₀ := T.idealTilt g₁ θ
  set q₃ := T.idealTilt g₃ θ
  set u : TableLeg → ℂ := fun E ↦ rot θ * T.foot E
  set Φ : TableLeg → ℂ := fun E ↦ tiltShift (u E) q
  set x : TableLeg → ℂ := fun E ↦ footHoriz (u E) q
  have hu_norm : ∀ E : TableLeg, ‖u E‖ = 1 := fun E ↦ by
    simp [u, T.norm_foot, hr]
  have hu_mem : ∀ E : TableLeg, u E ∈ Metric.closedBall (0 : ℂ) 1 := fun E ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, hu_norm]
  have hq_le_t0 : ‖q‖ ≤ (L : ℝ) * T.K := T.norm_tiltAC_le hg hL θ
  have hq_le_half : ‖q‖ ≤ 1 / 2 := hq_le_t0.trans hL.2.1
  have hx_mem : ∀ E : TableLeg, x E ∈ Metric.closedBall (0 : ℂ) 1 := fun E ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 := norm_footHoriz_le (u E) q (by linarith)
    rwa [hu_norm] at h1
  set t₀ : ℝ := (L : ℝ) * T.K
  have ht₀_nn : 0 ≤ t₀ := mul_nonneg (NNReal.coe_nonneg L) T.K_pos.le
  have ht₀_le : t₀ ≤ 1 / 2 := hL.2.1
  have hPhi_le : ∀ {t : ℝ}, ‖q‖ ≤ t → t ≤ 1 → ∀ E : TableLeg,
      ‖Φ E‖ ≤ fHalf (t ^ 2) * t ^ 2 := by
    intro t hqt ht1 E
    have ht_nn : 0 ≤ t := (norm_nonneg q).trans hqt
    have hq2_le : ‖q‖ ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (norm_nonneg q) hqt 2
    have hcs : |inner ℝ (u E) q| ≤ ‖q‖ := by
      have h := abs_real_inner_le_norm (u E) q
      rwa [hu_norm, one_mul] at h
    have hf_le : fHalf (‖q‖ ^ 2) ≤ fHalf (t ^ 2) :=
      fHalf_monotoneOn ⟨sq_nonneg _, by nlinarith [norm_nonneg q]⟩
        ⟨sq_nonneg _, by nlinarith⟩ hq2_le
    have hf_nn : 0 ≤ fHalf (‖q‖ ^ 2) :=
      (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (fHalf_ge_half (sq_nonneg _))
    rw [show Φ E = (fHalf (‖q‖ ^ 2) * inner ℝ (u E) q) • q by simp [Φ, tiltShift_eq, mul_smul]]
    calc
      ‖(fHalf (‖q‖ ^ 2) * inner ℝ (u E) q) • q‖
        = |fHalf (‖q‖ ^ 2) * inner ℝ (u E) q| * ‖q‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ = fHalf (‖q‖ ^ 2) * |inner ℝ (u E) q| * ‖q‖ := by
            rw [abs_mul, abs_of_nonneg hf_nn]
      _ ≤ fHalf (‖q‖ ^ 2) * ‖q‖ * ‖q‖ := by gcongr
      _ = fHalf (‖q‖ ^ 2) * ‖q‖ ^ 2 := by ring
      _ ≤ fHalf (t ^ 2) * t ^ 2 := mul_le_mul hf_le hq2_le (sq_nonneg _) (hf_nn.trans hf_le)
  -- Tilt bound: `‖q - ε q₀ - ε³ q₃‖ ≤ (2 K L / d_min) * MΦ` whenever `∀ E, ‖Φ E‖ ≤ MΦ`
  have hQ0_eq : T.hoverMap g θ 0 = ε • q₀ + ε ^ 3 • q₃ := by
    have hfh0 : ∀ z : ℂ, footHoriz z 0 = z := fun z ↦ by simp [footHoriz_eq, tiltShift_eq]
    have hcross : (star (rot θ * T.diagDir1) * (rot θ * T.diagDir2)).im ≠ 0 := by
      rw [im_star_rot_mul]; exact T.diagDir_cross_ne_zero
    symm
    refine eq_solve2_of_inner_eq hcross ?_ ?_
    · have h1 := T.idealTilt_inner_AC g₁ θ
      have h3 := T.idealTilt_inner_AC g₃ θ
      have hd : rot θ * T.diagDir1 = (T.diag1⁻¹ : ℝ) • (u .A - u .C) := by
        rw [RigidTable.diagDir1_eq, Complex.real_smul, Complex.real_smul, mul_sub]; ring
      rw [hd, real_inner_smul_left, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        h1, h3, hfh0, hfh0, hg_eq _ (hu_mem .A), hg_eq _ (hu_mem .C)]
      field_simp [T.diag1_pos.ne']; ring
    · have h1 := T.idealTilt_inner_BD g₁ θ
      have h3 := T.idealTilt_inner_BD g₃ θ
      have hd : rot θ * T.diagDir2 = (T.diag2⁻¹ : ℝ) • (u .B - u .D) := by
        rw [RigidTable.diagDir2_eq, Complex.real_smul, Complex.real_smul, mul_sub]; ring
      rw [hd, real_inner_smul_left, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        h1, h3, hfh0, hfh0, hg_eq _ (hu_mem .B), hg_eq _ (hu_mem .D)]
      field_simp [T.diag2_pos.ne']; ring
  have hlip_g : ∀ a b : ℂ, |g a - g b| ≤ (L : ℝ) * ‖a - b‖ := fun a b ↦ by
    simpa [Real.dist_eq, Complex.dist_eq] using hg.dist_le_mul a b
  have htilt_err : ∀ {MΦ : ℝ}, 0 ≤ MΦ → (∀ E : TableLeg, ‖Φ E‖ ≤ MΦ) →
      ‖q - (ε • q₀ + ε ^ 3 • q₃)‖ ≤ (2 * T.K * (L : ℝ) / T.dMin) * MΦ := by
    intro MΦ hMΦ_nn hMΦ
    have hfh0 : ∀ z : ℂ, footHoriz z 0 = z := fun z ↦ by simp [footHoriz_eq, tiltShift_eq]
    have hsub : q - (ε • q₀ + ε ^ 3 • q₃) =
        solve2 (rot θ * T.diagDir1) (rot θ * T.diagDir2)
          (((g (x .A) - g (x .C)) - (g (u .A) - g (u .C))) / T.diag1)
          (((g (x .B) - g (x .D)) - (g (u .B) - g (u .D))) / T.diag2) := by
      have hq_fix : q = T.hoverMap g θ q := (T.hoverMap_tiltAC hg hL θ).symm
      rw [hq_fix, ← hQ0_eq, RigidTable.hoverMap_eq, RigidTable.hoverMap_eq, ← solve2_linear_sub]
      simp only [hfh0, sub_div, x, u]
    rw [hsub]
    have hpair : ∀ E₁ E₂ : TableLeg, ∀ d : ℝ, T.dMin ≤ d →
        |((g (x E₁) - g (x E₂)) - (g (u E₁) - g (u E₂))) / d| ≤
          2 * (L : ℝ) * MΦ / T.dMin := by
      intro E₁ E₂ d hd
      have hd_pos : 0 < d := T.dMin_pos.trans_le hd
      rw [abs_div, abs_of_pos hd_pos]
      have hfoot : ∀ E : TableLeg, |g (x E) - g (u E)| ≤ (L : ℝ) * MΦ := fun E ↦ by
        have h1 := hlip_g (x E) (u E)
        have h2 : ‖x E - u E‖ = ‖Φ E‖ := by simp [x, Φ, footHoriz_eq]
        rw [h2] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (hMΦ E) (NNReal.coe_nonneg L))
      have htri : |(g (x E₁) - g (x E₂)) - (g (u E₁) - g (u E₂))| ≤ 2 * (L : ℝ) * MΦ := by
        have heq : (g (x E₁) - g (x E₂)) - (g (u E₁) - g (u E₂)) =
            (g (x E₁) - g (u E₁)) - (g (x E₂) - g (u E₂)) := by ring
        rw [heq]
        linarith [abs_sub (g (x E₁) - g (u E₁)) (g (x E₂) - g (u E₂)), hfoot E₁, hfoot E₂]
      exact div_le_div₀ (by positivity) htri T.dMin_pos hd
    have hM_nn : 0 ≤ 2 * (L : ℝ) * MΦ / T.dMin := by have := T.dMin_pos; positivity
    have hbound := T.norm_solve2_le θ hM_nn
      (hpair .A .C T.diag1 (min_le_left _ _)) (hpair .B .D T.diag2 (min_le_right _ _))
    calc
      ‖solve2 (rot θ * T.diagDir1) (rot θ * T.diagDir2) _ _‖
        ≤ T.K * (2 * (L : ℝ) * MΦ / T.dMin) := hbound
      _ = (2 * T.K * (L : ℝ) / T.dMin) * MΦ := by ring
  -- Refine tilt bound to `‖q‖ ≤ t₁`, `‖Φ E‖ ≤ Φ₁`, `‖q - ε • q₀‖ ≤ δ`
  set t₁ : ℝ := min t₀
    (ε * P + ε ^ 3 * P₃ + (2 * T.K * (L : ℝ) / T.dMin) * fHalf (t₀ ^ 2) * t₀ ^ 2)
  have hq_le_t1 : ‖q‖ ≤ t₁ := by
    refine le_min hq_le_t0 ?_
    have hMΦ0 : ∀ E : TableLeg, ‖Φ E‖ ≤ fHalf (t₀ ^ 2) * t₀ ^ 2 :=
      hPhi_le hq_le_t0 (by linarith)
    have hMΦ0_nn : 0 ≤ fHalf (t₀ ^ 2) * t₀ ^ 2 :=
      mul_nonneg ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (fHalf_ge_half (sq_nonneg _))) (sq_nonneg _)
    have herr := htilt_err hMΦ0_nn hMΦ0
    have hbase : ‖ε • q₀ + ε ^ 3 • q₃‖ ≤ ε * P + ε ^ 3 * P₃ := by
      calc
        ‖ε • q₀ + ε ^ 3 • q₃‖ ≤ ‖ε • q₀‖ + ‖ε ^ 3 • q₃‖ := norm_add_le _ _
        _ = ε * ‖q₀‖ + ε ^ 3 * ‖q₃‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg hε.le,
                Real.norm_of_nonneg (by positivity)]
        _ ≤ ε * P + ε ^ 3 * P₃ := add_le_add
              (mul_le_mul_of_nonneg_left (hP θ) hε.le)
              (mul_le_mul_of_nonneg_left (hP₃ θ) (by positivity))
    calc
      ‖q‖ = ‖(q - (ε • q₀ + ε ^ 3 • q₃)) + (ε • q₀ + ε ^ 3 • q₃)‖ := by abel_nf
      _ ≤ ‖q - (ε • q₀ + ε ^ 3 • q₃)‖ + ‖ε • q₀ + ε ^ 3 • q₃‖ := norm_add_le _ _
      _ ≤ (2 * T.K * (L : ℝ) / T.dMin) * (fHalf (t₀ ^ 2) * t₀ ^ 2) + (ε * P + ε ^ 3 * P₃) :=
          add_le_add herr hbase
      _ = ε * P + ε ^ 3 * P₃ + (2 * T.K * (L : ℝ) / T.dMin) * fHalf (t₀ ^ 2) * t₀ ^ 2 := by ring
  have ht₁_le_half : t₁ ≤ 1 / 2 := (min_le_left _ _).trans ht₀_le
  have ht₁_nn : 0 ≤ t₁ := (norm_nonneg q).trans hq_le_t1
  set Φ₁ : ℝ := fHalf (t₁ ^ 2) * t₁ ^ 2
  have hΦ₁_nn : 0 ≤ Φ₁ :=
    mul_nonneg ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (fHalf_ge_half (sq_nonneg _))) (sq_nonneg _)
  have hPhi_le_1 : ∀ E : TableLeg, ‖Φ E‖ ≤ Φ₁ := hPhi_le hq_le_t1 (by linarith)
  set δ : ℝ := ε ^ 3 * P₃ + (2 * T.K * (L : ℝ) / T.dMin) * Φ₁
  have hq_sub_eq0 : ‖q - ε • q₀‖ ≤ δ := by
    have herr := htilt_err hΦ₁_nn hPhi_le_1
    calc
      ‖q - ε • q₀‖ = ‖(q - (ε • q₀ + ε ^ 3 • q₃)) + ε ^ 3 • q₃‖ := by abel_nf
      _ ≤ ‖q - (ε • q₀ + ε ^ 3 • q₃)‖ + ‖ε ^ 3 • q₃‖ := norm_add_le _ _
      _ ≤ (2 * T.K * (L : ℝ) / T.dMin) * Φ₁ + ε ^ 3 * P₃ := by
            refine add_le_add herr ?_
            rw [norm_smul, Real.norm_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left (hP₃ θ) (by positivity)
      _ = δ := by ring
  -- Foot shift approximation `‖Φ E - (ε²/2)(u_E · q₀) q₀‖`
  have hshift_approx : ∀ E : TableLeg,
      ‖Φ E - (ε ^ 2 / 2 * inner ℝ (u E) q₀) • q₀‖ ≤
        (fHalf (t₁ ^ 2) - 1 / 2) * t₁ ^ 2 + (1 / 2) * (t₁ + ε * P) * δ := by
    intro E
    have hsplit : Φ E - (ε ^ 2 / 2 * inner ℝ (u E) q₀) • q₀ =
        ((fHalf (‖q‖ ^ 2) - 1 / 2) * inner ℝ (u E) q) • q +
          (1 / 2 : ℝ) • (inner ℝ (u E) q • (q - ε • q₀) +
            inner ℝ (u E) (q - ε • q₀) • (ε • q₀)) := by
      rw [inner_sub_right, real_inner_smul_right]
      simp only [Φ, tiltShift_eq, Complex.real_smul]
      push_cast; ring
    rw [hsplit]
    have h1 : ‖((fHalf (‖q‖ ^ 2) - 1 / 2) * inner ℝ (u E) q) • q‖ ≤
        (fHalf (t₁ ^ 2) - 1 / 2) * t₁ ^ 2 := by
      have hf_nn : 0 ≤ fHalf (‖q‖ ^ 2) - 1 / 2 := sub_nonneg.mpr (fHalf_ge_half (sq_nonneg _))
      have hf_le : fHalf (‖q‖ ^ 2) - 1 / 2 ≤ fHalf (t₁ ^ 2) - 1 / 2 :=
        sub_le_sub_right (fHalf_monotoneOn ⟨sq_nonneg _, by nlinarith [norm_nonneg q]⟩
          ⟨sq_nonneg _, by nlinarith⟩ (pow_le_pow_left₀ (norm_nonneg q) hq_le_t1 2)) _
      have hcs : |inner ℝ (u E) q| ≤ ‖q‖ := by
        have := abs_real_inner_le_norm (u E) q; rwa [hu_norm, one_mul] at this
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hf_nn]
      calc
        (fHalf (‖q‖ ^ 2) - 1 / 2) * |inner ℝ (u E) q| * ‖q‖
          ≤ (fHalf (‖q‖ ^ 2) - 1 / 2) * ‖q‖ * ‖q‖ := by gcongr
        _ = (fHalf (‖q‖ ^ 2) - 1 / 2) * ‖q‖ ^ 2 := by ring
        _ ≤ (fHalf (t₁ ^ 2) - 1 / 2) * t₁ ^ 2 := by
            have hq2 : ‖q‖ ^ 2 ≤ t₁ ^ 2 := pow_le_pow_left₀ (norm_nonneg q) hq_le_t1 2
            exact mul_le_mul hf_le hq2 (sq_nonneg _) (hf_nn.trans hf_le)
    have h2 : ‖(1 / 2 : ℝ) • (inner ℝ (u E) q • (q - ε • q₀) +
        inner ℝ (u E) (q - ε • q₀) • (ε • q₀))‖ ≤ (1 / 2) * (t₁ + ε * P) * δ := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      have ha : ‖inner ℝ (u E) q • (q - ε • q₀)‖ ≤ t₁ * δ := by
        rw [norm_smul, Real.norm_eq_abs]
        have hcs : |inner ℝ (u E) q| ≤ t₁ := by
          have := abs_real_inner_le_norm (u E) q
          rw [hu_norm, one_mul] at this; exact this.trans hq_le_t1
        exact mul_le_mul hcs hq_sub_eq0 (norm_nonneg _) ht₁_nn
      have hb : ‖inner ℝ (u E) (q - ε • q₀) • (ε • q₀)‖ ≤ (ε * P) * δ := by
        rw [norm_smul, Real.norm_eq_abs, norm_smul, Real.norm_of_nonneg hε.le]
        have hcs : |inner ℝ (u E) (q - ε • q₀)| ≤ δ := by
          have := abs_real_inner_le_norm (u E) (q - ε • q₀)
          rw [hu_norm, one_mul] at this; exact this.trans hq_sub_eq0
        have hP' : ε * ‖q₀‖ ≤ ε * P := mul_le_mul_of_nonneg_left (hP θ) hε.le
        have hδ_nn : 0 ≤ δ := (norm_nonneg _).trans hq_sub_eq0
        have := mul_le_mul hcs hP' (by positivity) hδ_nn
        linarith
      calc
        (1 / 2) * ‖inner ℝ (u E) q • (q - ε • q₀) + inner ℝ (u E) (q - ε • q₀) • (ε • q₀)‖
          ≤ (1 / 2) * (‖inner ℝ (u E) q • (q - ε • q₀)‖ +
              ‖inner ℝ (u E) (q - ε • q₀) • (ε • q₀)‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
        _ ≤ (1 / 2) * (t₁ * δ + (ε * P) * δ) := by linarith
        _ = (1 / 2) * (t₁ + ε * P) * δ := by ring
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  -- Assemble the heights identity and triangle inequality
  let ρ : TableLeg → ℝ := fun E ↦ g₁ (x E) - g₁ (u E) + inner ℝ (gradC g₁ (u E)) (Φ E)
  have hρ_le : ∀ E : TableLeg, |ρ E| ≤ (1 / 2) * M₁ * Φ₁ ^ 2 := by
    intro E
    have htay := taylor_second_order_closedBall hM₁_nn hg₁_cd hD2₁ (hu_mem E) (hx_mem E)
    have hxu : x E - u E = -Φ E := by simp [x, Φ, footHoriz_eq]
    rw [hxu, inner_neg_right, sub_neg_eq_add, norm_neg] at htay
    have hΦ2 : ‖Φ E‖ ^ 2 ≤ Φ₁ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hPhi_le_1 E) 2
    exact htay.trans (mul_le_mul_of_nonneg_left hΦ2 (by positivity))
  have hdecomp : T.wobbleAC g hg hL θ - ε * T.idealWobble g₁ θ -
      ε ^ 3 * (T.thirdOrderWobble g₁ θ + T.idealWobble g₃ θ) =
      (-ε * ∑ E : TableLeg, T.cWeight E *
        inner ℝ (gradC g₁ (u E)) (Φ E - (ε ^ 2 / 2 * inner ℝ (u E) q₀) • q₀)) +
      (ε * ∑ E : TableLeg, T.cWeight E * ρ E) +
      (ε ^ 3 * ∑ E : TableLeg, T.cWeight E * (g₃ (x E) - g₃ (u E))) := by
    rw [T.wobbleAC_eq_sum hg hL θ, RigidTable.idealWobble_apply, RigidTable.idealWobble_apply,
      RigidTable.thirdOrderWobble]
    have hgx : ∀ E : TableLeg, g (footHoriz (rot θ * T.foot E) (T.tiltAC g hg hL θ)) =
        ε * g₁ (x E) + ε ^ 3 * g₃ (x E) := fun E ↦ hg_eq (x E) (hx_mem E)
    simp_rw [hgx, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun E _ ↦ ?_
    rw [inner_sub_right, real_inner_smul_right]
    simp only [ρ, u, q₀]
    ring
  rw [hdecomp]
  have hterm1 : |-ε * ∑ E : TableLeg, T.cWeight E *
      inner ℝ (gradC g₁ (u E)) (Φ E - (ε ^ 2 / 2 * inner ℝ (u E) q₀) • q₀)| ≤
      2 * ε * L₁ * ((fHalf (t₁ ^ 2) - 1 / 2) * t₁ ^ 2 + (1 / 2) * (t₁ + ε * P) * δ) := by
    rw [abs_mul, abs_neg, abs_of_pos hε]
    set B := (fHalf (t₁ ^ 2) - 1 / 2) * t₁ ^ 2 + (1 / 2) * (t₁ + ε * P) * δ
    have hsum_le : |∑ E : TableLeg, T.cWeight E *
        inner ℝ (gradC g₁ (u E)) (Φ E - (ε ^ 2 / 2 * inner ℝ (u E) q₀) • q₀)| ≤
        2 * L₁ * B := by
      calc
        |∑ E : TableLeg, T.cWeight E *
            inner ℝ (gradC g₁ (u E)) (Φ E - (ε ^ 2 / 2 * inner ℝ (u E) q₀) • q₀)|
          ≤ ∑ E : TableLeg, |T.cWeight E| *
              |inner ℝ (gradC g₁ (u E)) (Φ E - (ε ^ 2 / 2 * inner ℝ (u E) q₀) • q₀)| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
              refine Finset.sum_congr rfl fun E _ ↦ abs_mul _ _
        _ ≤ ∑ E : TableLeg, |T.cWeight E| * (L₁ * B) := by
              refine Finset.sum_le_sum fun E _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              exact (abs_real_inner_le_norm _ _).trans
                (mul_le_mul (hgrad₁ (u E) (hu_mem E)) (hshift_approx E) (norm_nonneg _) hL₁_nn)
        _ = (∑ E : TableLeg, |T.cWeight E|) * (L₁ * B) := (Finset.sum_mul ..).symm
        _ = 2 * L₁ * B := by rw [T.sum_abs_cWeight]; ring
    calc
      ε * |∑ E : TableLeg, T.cWeight E *
          inner ℝ (gradC g₁ (u E)) (Φ E - (ε ^ 2 / 2 * inner ℝ (u E) q₀) • q₀)|
        ≤ ε * (2 * L₁ * B) := mul_le_mul_of_nonneg_left hsum_le hε.le
      _ = 2 * ε * L₁ * B := by ring
  have hterm2 : |ε * ∑ E : TableLeg, T.cWeight E * ρ E| ≤ ε * M₁ * Φ₁ ^ 2 := by
    rw [abs_mul, abs_of_pos hε]
    have hsum_le : |∑ E : TableLeg, T.cWeight E * ρ E| ≤ M₁ * Φ₁ ^ 2 := by
      calc
        |∑ E : TableLeg, T.cWeight E * ρ E|
          ≤ ∑ E : TableLeg, |T.cWeight E| * |ρ E| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
              refine Finset.sum_congr rfl fun E _ ↦ abs_mul _ _
        _ ≤ ∑ E : TableLeg, |T.cWeight E| * ((1 / 2) * M₁ * Φ₁ ^ 2) :=
              Finset.sum_le_sum fun E _ ↦ mul_le_mul_of_nonneg_left (hρ_le E) (abs_nonneg _)
        _ = (∑ E : TableLeg, |T.cWeight E|) * ((1 / 2) * M₁ * Φ₁ ^ 2) := (Finset.sum_mul ..).symm
        _ = M₁ * Φ₁ ^ 2 := by rw [T.sum_abs_cWeight]; ring
    calc
      ε * |∑ E : TableLeg, T.cWeight E * ρ E| ≤ ε * (M₁ * Φ₁ ^ 2) :=
        mul_le_mul_of_nonneg_left hsum_le hε.le
      _ = ε * M₁ * Φ₁ ^ 2 := by ring
  have hterm3 : |ε ^ 3 * ∑ E : TableLeg, T.cWeight E * (g₃ (x E) - g₃ (u E))| ≤
      2 * ε ^ 3 * L₃ * Φ₁ := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < ε ^ 3)]
    have hsum_le : |∑ E : TableLeg, T.cWeight E * (g₃ (x E) - g₃ (u E))| ≤ 2 * L₃ * Φ₁ := by
      calc
        |∑ E : TableLeg, T.cWeight E * (g₃ (x E) - g₃ (u E))|
          ≤ ∑ E : TableLeg, |T.cWeight E| * |g₃ (x E) - g₃ (u E)| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
              refine Finset.sum_congr rfl fun E _ ↦ abs_mul _ _
        _ ≤ ∑ E : TableLeg, |T.cWeight E| * (L₃ * Φ₁) := by
              refine Finset.sum_le_sum fun E _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              have h1 := hlip₃ (x E) (hx_mem E) (u E) (hu_mem E)
              have h2 : ‖x E - u E‖ = ‖Φ E‖ := by simp [x, Φ, footHoriz_eq]
              rw [h2] at h1
              exact h1.trans (mul_le_mul_of_nonneg_left (hPhi_le_1 E) hL₃_nn)
        _ = (∑ E : TableLeg, |T.cWeight E|) * (L₃ * Φ₁) := (Finset.sum_mul ..).symm
        _ = 2 * L₃ * Φ₁ := by rw [T.sum_abs_cWeight]; ring
    calc
      ε ^ 3 * |∑ E : TableLeg, T.cWeight E * (g₃ (x E) - g₃ (u E))| ≤ ε ^ 3 * (2 * L₃ * Φ₁) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 2 * ε ^ 3 * L₃ * Φ₁ := by ring
  have hrem_eq : T.thirdOrderRem L₁ M₁ L₃ P P₃ ε =
      ε * M₁ * Φ₁ ^ 2 +
        2 * ε * L₁ * ((fHalf (t₁ ^ 2) - 1 / 2) * t₁ ^ 2 + (1 / 2) * (t₁ + ε * P) * δ) +
        2 * ε ^ 3 * L₃ * Φ₁ := by
    simp only [RigidTable.thirdOrderRem, ← hL_eq, t₀, t₁, Φ₁, δ]
  rw [hrem_eq]
  have htri1 := abs_add_le
    ((-ε * ∑ E : TableLeg, T.cWeight E *
      inner ℝ (gradC g₁ (u E)) (Φ E - (ε ^ 2 / 2 * inner ℝ (u E) q₀) • q₀)) +
      (ε * ∑ E : TableLeg, T.cWeight E * ρ E))
    (ε ^ 3 * ∑ E : TableLeg, T.cWeight E * (g₃ (x E) - g₃ (u E)))
  have htri2 := abs_add_le
    (-ε * ∑ E : TableLeg, T.cWeight E *
      inner ℝ (gradC g₁ (u E)) (Φ E - (ε ^ 2 / 2 * inner ℝ (u E) q₀) • q₀))
    (ε * ∑ E : TableLeg, T.cWeight E * ρ E)
  linarith

/-- **Proposition 5.2 (monotonicity and `ε → 0⁺` limit)**: `R(ε) / ε⁵` is non-decreasing on the
domain `{ε > 0 | (ε L₁ + ε³ L₃) K ≤ 1/2}` and tends to a finite limit as `ε → 0⁺`. -/
theorem RigidTable.thirdOrderRem_div_pow_five_monotone_and_tendsto (T : RigidTable)
    {L₁ M₁ L₃ P P₃ : ℝ} (hL₁ : 0 ≤ L₁) (hM₁ : 0 ≤ M₁) (hL₃ : 0 ≤ L₃) (hP : 0 ≤ P)
    (hP₃ : 0 ≤ P₃) :
    MonotoneOn (fun ε : ℝ ↦ T.thirdOrderRem L₁ M₁ L₃ P P₃ ε / ε ^ 5)
      {ε : ℝ | 0 < ε ∧ (ε * L₁ + ε ^ 3 * L₃) * T.K ≤ 1 / 2} ∧
    ∃ C : ℝ, Tendsto (fun ε : ℝ ↦ T.thirdOrderRem L₁ M₁ L₃ P P₃ ε / ε ^ 5) (𝓝[>] 0) (𝓝 C) := by
  have hK_pos := T.K_pos
  have hd_pos := T.dMin_pos
  -- Rewrite `R(ε) / ε⁵` in terms of rescaled non-decreasing quantities
  let Lbar : ℝ → ℝ := fun ε ↦ L₁ + ε ^ 2 * L₃
  let t0bar : ℝ → ℝ := fun ε ↦ Lbar ε * T.K
  let t1bar : ℝ → ℝ := fun ε ↦
    min (t0bar ε)
      (P + ε ^ 2 * P₃ + (2 * T.K * Lbar ε / T.dMin) * fHalf ((ε * t0bar ε) ^ 2) *
        (ε * t0bar ε) ^ 2)
  let Phi1bar : ℝ → ℝ := fun ε ↦ fHalf ((ε * t1bar ε) ^ 2) * t1bar ε ^ 2
  let deltabar : ℝ → ℝ := fun ε ↦ P₃ + (2 * T.K * Lbar ε / T.dMin) * Phi1bar ε
  let Rbar : ℝ → ℝ := fun ε ↦
    M₁ * Phi1bar ε ^ 2 +
      2 * L₁ * (t1bar ε ^ 4 / (2 * (1 + Real.sqrt (1 - (ε * t1bar ε) ^ 2)) ^ 2) +
        (1 / 2) * (t1bar ε + P) * deltabar ε) +
      2 * L₃ * Phi1bar ε
  have hR_eq : ∀ ε : ℝ, 0 < ε → (ε * L₁ + ε ^ 3 * L₃) * T.K ≤ 1 / 2 →
      T.thirdOrderRem L₁ M₁ L₃ P P₃ ε / ε ^ 5 = Rbar ε := by
    intro ε hε hhalf
    have hL_eq : ε * L₁ + ε ^ 3 * L₃ = ε * Lbar ε := by simp only [Lbar]; ring
    have ht0_eq : (ε * L₁ + ε ^ 3 * L₃) * T.K = ε * t0bar ε := by
      simp only [t0bar, Lbar]; ring
    have ht1_eq : min ((ε * L₁ + ε ^ 3 * L₃) * T.K)
        (ε * P + ε ^ 3 * P₃ + (2 * T.K * (ε * L₁ + ε ^ 3 * L₃) / T.dMin) *
          fHalf (((ε * L₁ + ε ^ 3 * L₃) * T.K) ^ 2) *
          ((ε * L₁ + ε ^ 3 * L₃) * T.K) ^ 2) = ε * t1bar ε := by
      have hmul_min : ε * t1bar ε = min (ε * t0bar ε)
          (ε * (P + ε ^ 2 * P₃ + (2 * T.K * Lbar ε / T.dMin) *
            fHalf ((ε * t0bar ε) ^ 2) * (ε * t0bar ε) ^ 2)) :=
        mul_min_of_nonneg _ _ hε.le
      rw [hmul_min]
      congr 1
      rw [ht0_eq, hL_eq]
      ring
    have ht1_le1 : (ε * t1bar ε) ^ 2 ≤ 1 := by
      have h1 : ε * t1bar ε ≤ ε * t0bar ε := mul_le_mul_of_nonneg_left (min_le_left _ _) hε.le
      have h2 : 0 ≤ ε * t1bar ε := by
        rw [← ht1_eq]
        refine le_min (by positivity) ?_
        have hf0 : 0 ≤ fHalf (((ε * L₁ + ε ^ 3 * L₃) * T.K) ^ 2) :=
          (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (fHalf_ge_half (sq_nonneg _))
        positivity
      nlinarith
    have hPhi_eq : fHalf ((ε * t1bar ε) ^ 2) * (ε * t1bar ε) ^ 2 = ε ^ 2 * Phi1bar ε := by
      simp only [Phi1bar]; ring
    have hdelta_eq : ε ^ 3 * P₃ + (2 * T.K * (ε * Lbar ε) / T.dMin) * (ε ^ 2 * Phi1bar ε) =
        ε ^ 3 * deltabar ε := by simp only [deltabar]; ring
    have hfsub := fHalf_sub_half_eq ht1_le1
    unfold RigidTable.thirdOrderRem
    dsimp only
    rw [ht1_eq, hL_eq, hPhi_eq, hdelta_eq, hfsub]
    simp only [Rbar]
    field_simp [hε.ne']
  have hS_sub : ∀ ε ∈ {ε : ℝ | 0 < ε ∧ (ε * L₁ + ε ^ 3 * L₃) * T.K ≤ 1 / 2},
      0 ≤ t1bar ε ∧ ε * t1bar ε ≤ 1 / 2 ∧ ε * t0bar ε ≤ 1 / 2 := by
    intro ε hε
    have ht0 : ε * t0bar ε ≤ 1 / 2 := by
      have heq : ε * t0bar ε = (ε * L₁ + ε ^ 3 * L₃) * T.K := by simp only [t0bar, Lbar]; ring
      rw [heq]; exact hε.2
    have ht0_nn : 0 ≤ t0bar ε := by simp only [t0bar, Lbar]; have := hε.1; positivity
    have hf_nn : 0 ≤ fHalf ((ε * t0bar ε) ^ 2) :=
      (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (fHalf_ge_half (sq_nonneg _))
    have ht1_nn : 0 ≤ t1bar ε := by
      refine le_min ht0_nn ?_
      have := hε.1; simp only [Lbar]; positivity
    have ht1_le : ε * t1bar ε ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hε.1.le).trans ht0
    exact ⟨ht1_nn, ht1_le, ht0⟩
  constructor
  · intro a ha b hb hab
    dsimp only
    rw [hR_eq a ha.1 ha.2, hR_eq b hb.1 hb.2]
    obtain ⟨ht1a_nn, ht1a_le, ht0a_le⟩ := hS_sub a ha
    obtain ⟨ht1b_nn, ht1b_le, ht0b_le⟩ := hS_sub b hb
    have ha2b2 : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha.1.le hab 2
    have hLbar_le : Lbar a ≤ Lbar b := by simp only [Lbar]; gcongr
    have ht0bar_le : t0bar a ≤ t0bar b := mul_le_mul_of_nonneg_right hLbar_le hK_pos.le
    have hat0_nn : 0 ≤ a * t0bar a := by simp only [t0bar, Lbar]; have := ha.1; positivity
    have hbt0_nn : 0 ≤ b * t0bar b := by simp only [t0bar, Lbar]; have := hb.1; positivity
    have hat0_le_bt0 : a * t0bar a ≤ b * t0bar b :=
      mul_le_mul hab ht0bar_le (by simp only [t0bar, Lbar]; have := ha.1; positivity) hb.1.le
    have hf0_le : fHalf ((a * t0bar a) ^ 2) ≤ fHalf ((b * t0bar b) ^ 2) :=
      fHalf_monotoneOn ⟨sq_nonneg _, by nlinarith [hat0_nn, ht0a_le]⟩
        ⟨sq_nonneg _, by nlinarith [hbt0_nn, ht0b_le]⟩
        (pow_le_pow_left₀ hat0_nn hat0_le_bt0 2)
    have ht1bar_le : t1bar a ≤ t1bar b := by
      refine min_le_min ht0bar_le ?_
      have h1 : P + a ^ 2 * P₃ ≤ P + b ^ 2 * P₃ := by gcongr
      have h2 : 2 * T.K * Lbar a / T.dMin ≤ 2 * T.K * Lbar b / T.dMin := by gcongr
      have h3 : (a * t0bar a) ^ 2 ≤ (b * t0bar b) ^ 2 :=
        pow_le_pow_left₀ hat0_nn hat0_le_bt0 2
      have h4 : fHalf ((a * t0bar a) ^ 2) * (a * t0bar a) ^ 2 ≤
          fHalf ((b * t0bar b) ^ 2) * (b * t0bar b) ^ 2 :=
        mul_le_mul hf0_le h3 (sq_nonneg _)
          ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (fHalf_ge_half (sq_nonneg _)))
      have h5 : (2 * T.K * Lbar a / T.dMin) * (fHalf ((a * t0bar a) ^ 2) * (a * t0bar a) ^ 2) ≤
          (2 * T.K * Lbar b / T.dMin) * (fHalf ((b * t0bar b) ^ 2) * (b * t0bar b) ^ 2) :=
        mul_le_mul h2 h4
          (mul_nonneg ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (fHalf_ge_half (sq_nonneg _)))
            (sq_nonneg _))
          (by simp only [Lbar]; have := hb.1; positivity)
      linarith
    have hat1_nn : 0 ≤ a * t1bar a := mul_nonneg ha.1.le ht1a_nn
    have hbt1_nn : 0 ≤ b * t1bar b := mul_nonneg hb.1.le ht1b_nn
    have hat1_le_bt1 : a * t1bar a ≤ b * t1bar b :=
      mul_le_mul hab ht1bar_le ht1a_nn hb.1.le
    have hf1_le : fHalf ((a * t1bar a) ^ 2) ≤ fHalf ((b * t1bar b) ^ 2) :=
      fHalf_monotoneOn ⟨sq_nonneg _, by nlinarith [hat1_nn, ht1a_le]⟩
        ⟨sq_nonneg _, by nlinarith [hbt1_nn, ht1b_le]⟩
        (pow_le_pow_left₀ hat1_nn hat1_le_bt1 2)
    have hPhi_le : Phi1bar a ≤ Phi1bar b :=
      mul_le_mul hf1_le (pow_le_pow_left₀ ht1a_nn ht1bar_le 2) (sq_nonneg _)
        ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (fHalf_ge_half (sq_nonneg _)))
    have hPhi_nn_a : 0 ≤ Phi1bar a :=
      mul_nonneg ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (fHalf_ge_half (sq_nonneg _))) (sq_nonneg _)
    have hdelta_le : deltabar a ≤ deltabar b := by
      simp only [deltabar]
      have h2 : 2 * T.K * Lbar a / T.dMin ≤ 2 * T.K * Lbar b / T.dMin := by gcongr
      have := mul_le_mul h2 hPhi_le hPhi_nn_a (by simp only [Lbar]; have := hb.1; positivity)
      linarith
    have hden_le : 2 * (1 + Real.sqrt (1 - (b * t1bar b) ^ 2)) ^ 2 ≤
        2 * (1 + Real.sqrt (1 - (a * t1bar a) ^ 2)) ^ 2 := by
      have hsq_le : (a * t1bar a) ^ 2 ≤ (b * t1bar b) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg ha.1.le ht1a_nn) hat1_le_bt1 2
      have hrt : Real.sqrt (1 - (b * t1bar b) ^ 2) ≤ Real.sqrt (1 - (a * t1bar a) ^ 2) :=
        Real.sqrt_le_sqrt (by linarith)
      have h1 : 0 ≤ 1 + Real.sqrt (1 - (b * t1bar b) ^ 2) := by
        linarith [Real.sqrt_nonneg (1 - (b * t1bar b) ^ 2)]
      nlinarith
    have hfrac_le : t1bar a ^ 4 / (2 * (1 + Real.sqrt (1 - (a * t1bar a) ^ 2)) ^ 2) ≤
        t1bar b ^ 4 / (2 * (1 + Real.sqrt (1 - (b * t1bar b) ^ 2)) ^ 2) :=
      div_le_div₀ (pow_nonneg ht1b_nn 4) (pow_le_pow_left₀ ht1a_nn ht1bar_le 4)
        (by have := Real.sqrt_nonneg (1 - (b * t1bar b) ^ 2); positivity) hden_le
    have hdel_nn : 0 ≤ deltabar a := by
      simp only [deltabar, Lbar]; have := ha.1; positivity
    have hmid_le : (1 / 2) * (t1bar a + P) * deltabar a ≤
        (1 / 2) * (t1bar b + P) * deltabar b := by
      have := mul_le_mul (add_le_add_right ht1bar_le P) hdelta_le hdel_nn (by linarith)
      linarith
    have hPhi2_le : Phi1bar a ^ 2 ≤ Phi1bar b ^ 2 := pow_le_pow_left₀ hPhi_nn_a hPhi_le 2
    simp only [Rbar]
    gcongr
  · -- Finite limit `Rbar 0` as `ε → 0⁺`
    refine ⟨Rbar 0, ?_⟩
    have hcont_f : ContinuousAt (fun s : ℝ ↦ fHalf s) 0 := by
      have h1 : ContinuousAt (fun s : ℝ ↦ 1 + Real.sqrt (1 - s)) 0 :=
        continuousAt_const.add
          (Real.continuous_sqrt.continuousAt.comp (continuousAt_const.sub continuousAt_id))
      exact continuousAt_const.div h1 (by norm_num)
    have hcont_Lbar : ContinuousAt Lbar 0 :=
      continuousAt_const.add ((continuousAt_id.pow 2).mul continuousAt_const)
    have hcont_t0bar : ContinuousAt t0bar 0 := hcont_Lbar.mul continuousAt_const
    have hcont_et0sq : ContinuousAt (fun ε : ℝ ↦ (ε * t0bar ε) ^ 2) 0 :=
      (continuousAt_id.mul hcont_t0bar).pow 2
    have hcont_t1bar : ContinuousAt t1bar 0 := by
      refine hcont_t0bar.min ?_
      have hf0 : ContinuousAt (fun ε : ℝ ↦ fHalf ((ε * t0bar ε) ^ 2)) 0 :=
        ContinuousAt.comp (g := fHalf) (by simpa using hcont_f) hcont_et0sq
      exact (continuousAt_const.add ((continuousAt_id.pow 2).mul continuousAt_const)).add
        ((((continuousAt_const.mul hcont_Lbar).div_const T.dMin).mul hf0).mul hcont_et0sq)
    have hcont_et1sq : ContinuousAt (fun ε : ℝ ↦ (ε * t1bar ε) ^ 2) 0 :=
      (continuousAt_id.mul hcont_t1bar).pow 2
    have hcont_Phi : ContinuousAt Phi1bar 0 :=
      (ContinuousAt.comp (g := fHalf) (by simpa using hcont_f) hcont_et1sq).mul
        (hcont_t1bar.pow 2)
    have hcont_delta : ContinuousAt deltabar 0 :=
      continuousAt_const.add (((continuousAt_const.mul hcont_Lbar).div_const T.dMin).mul hcont_Phi)
    have hcont_den : ContinuousAt
        (fun ε : ℝ ↦ 2 * (1 + Real.sqrt (1 - (ε * t1bar ε) ^ 2)) ^ 2) 0 :=
      continuousAt_const.mul ((continuousAt_const.add
        (Real.continuous_sqrt.continuousAt.comp (continuousAt_const.sub hcont_et1sq))).pow 2)
    have hcont_Rbar : ContinuousAt Rbar 0 := by
      refine ((continuousAt_const.mul (hcont_Phi.pow 2)).add ?_).add
        (continuousAt_const.mul hcont_Phi)
      refine continuousAt_const.mul ?_
      refine ((hcont_t1bar.pow 4).div hcont_den (by norm_num)).add ?_
      exact (continuousAt_const.mul (hcont_t1bar.add continuousAt_const)).mul hcont_delta
    have hsmall_ev : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        0 < ε ∧ (ε * L₁ + ε ^ 3 * L₃) * T.K ≤ 1 / 2 := by
      have hcont_L : ContinuousAt (fun ε : ℝ ↦ (ε * L₁ + ε ^ 3 * L₃) * T.K) 0 :=
        ((continuousAt_id.mul continuousAt_const).add
          ((continuousAt_id.pow 3).mul continuousAt_const)).mul continuousAt_const
      have hlt : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ), (ε * L₁ + ε ^ 3 * L₃) * T.K < 1 / 2 :=
        hcont_L.eventually (gt_mem_nhds (by norm_num))
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hlt] with ε hε1 hε2
      exact ⟨hε1, hε2.le⟩
    refine (hcont_Rbar.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [hsmall_ev] with ε ⟨hε1, hε2⟩
    exact (hR_eq ε hε1 hε2).symm

theorem radialExtend_eq (g : ℂ → ℝ) (z : ℂ) : radialExtend g z = g (radialProj z) := rfl

theorem gradC_eq (g : ℂ → ℝ) (z : ℂ) : gradC g z = ⟨fderiv ℝ g z 1, fderiv ℝ g z Complex.I⟩ := rfl

theorem RigidTable.idealTilt_eq (T : RigidTable) (g : ℂ → ℝ) (θ : ℝ) :
    T.idealTilt g θ = T.hoverMap g θ 0 := rfl

theorem RigidTable.thirdOrderWobble_eq (T : RigidTable) (g₁ : ℂ → ℝ) (θ : ℝ) :
    T.thirdOrderWobble g₁ θ =
      -(1 / 2) * ∑ E : TableLeg,
        T.cWeight E *
          inner ℝ (gradC g₁ (rot θ * T.foot E)) (T.idealTilt g₁ θ) *
          inner ℝ (rot θ * T.foot E) (T.idealTilt g₁ θ) := rfl

theorem RigidTable.thirdOrderRem_eq (T : RigidTable) (L₁ M₁ L₃ P P₃ ε : ℝ) :
    T.thirdOrderRem L₁ M₁ L₃ P P₃ ε =
      let L := ε * L₁ + ε ^ 3 * L₃
      let t₀ := L * T.K
      let t₁ := min t₀ (ε * P + ε ^ 3 * P₃ + (2 * T.K * L / T.dMin) * fHalf (t₀ ^ 2) * t₀ ^ 2)
      let Φ₁ := fHalf (t₁ ^ 2) * t₁ ^ 2
      let δ := ε ^ 3 * P₃ + (2 * T.K * L / T.dMin) * Φ₁
      ε * M₁ * Φ₁ ^ 2 +
        2 * ε * L₁ * ((fHalf (t₁ ^ 2) - 1 / 2) * t₁ ^ 2 + (1 / 2) * (t₁ + ε * P) * δ) +
        2 * ε ^ 3 * L₃ * Φ₁ := rfl

end Papers.arxiv_2004_09260
