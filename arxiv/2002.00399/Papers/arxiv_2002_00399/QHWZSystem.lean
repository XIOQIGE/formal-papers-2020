/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Holmes, Rajan Puri, "Non-uniqueness
   for the ab-family of equations", arXiv:2002.00399v1, https://arxiv.org/abs/2002.00399v1
   (published in Journal of Mathematical Analysis and Applications 493 (2021), 124563,
   https://doi.org/10.1016/j.jmaa.2020.124563). Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2002_00399.Defs

import PaperLib.Analysis.ODE.AutonomousJet
import PaperLib.Analysis.ODE.CompactExit
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Smooth Flow, First Integrals, and Uniform Bounds for the `(q, h, w, z)` and Ordered Peakon ODEs

This module formalizes the local and maximal smooth Cauchy theory, exact first integrals, and
repaired uniform boundedness estimates for the reduced `(q, h, w, z)` ODE system of
*Non-uniqueness for the ab-family of equations* by John Holmes and Rajan Puri
(`arXiv:2002.00399v1`), together with the smooth ordered `4 × 4` two-peakon system obtained by
resolving the signum and absolute value terms on `q₁ < q₂`.

## Main declarations

- `Papers.arxiv_2002_00399.exists_isQHWZSol_smooth`, `Papers.arxiv_2002_00399.isQHWZSol_eqOn`,
  `Papers.arxiv_2002_00399.exists_global_or_maximal_isQHWZSol`: local smooth existence, overlap
  uniqueness, and global-or-blowup maximal dichotomy for `Papers.arxiv_2002_00399.IsQHWZSol`.
- `Papers.arxiv_2002_00399.qhwzZFormula`, `Papers.arxiv_2002_00399.qhwzAuxF`,
  `Papers.arxiv_2002_00399.isQHWZSol_z_eq`,
  `Papers.arxiv_2002_00399.isQHWZSol_z_eq_ne_one_third`,
  `Papers.arxiv_2002_00399.isQHWZSol_h_sq_eq`, `Papers.arxiv_2002_00399.isQHWZSol_w_sq_eq`: exact
  integrating-factor first integrals expressing `z(t)`, `h(t)²`, and `w(t)²` as functions of `q(t)`
  without dividing by `z` or `q'`.
- `Papers.arxiv_2002_00399.isQHWZSol_bounded_of_abKernelFactor_ne_zero`,
  `Papers.arxiv_2002_00399.isQHWZSol_bounded_of_nonneg_of_mem_Ioo`: uniform bounds on `h, w, z` on
  compact `q`-intervals avoiding zeros of `abKernelFactor` and globally on `0 ≤ q` for
  `a ∈ (0, 1)`.
- `Papers.arxiv_2002_00399.orderedTwoPeakonQ1RHS`, `Papers.arxiv_2002_00399.orderedTwoPeakonQ2RHS`,
  `Papers.arxiv_2002_00399.orderedTwoPeakonP1RHS`, `Papers.arxiv_2002_00399.orderedTwoPeakonP2RHS`,
  `Papers.arxiv_2002_00399.IsOrderedTwoPeakonSol`,
  `Papers.arxiv_2002_00399.isTwoPeakonODESol_of_isOrderedTwoPeakonSol`,
  `Papers.arxiv_2002_00399.isQHWZSol_of_isOrderedTwoPeakonSol`,
  `Papers.arxiv_2002_00399.isOrderedTwoPeakonSol_eqOn_Ico`,
  `Papers.arxiv_2002_00399.exists_maximal_orderedTwoPeakonSol`: smooth ordered `4 × 4` two-peakon
  flow and bridges to `Papers.arxiv_2002_00399.IsTwoPeakonODESol` and
  `Papers.arxiv_2002_00399.IsQHWZSol`.

## Source correspondence

- `ab-family-illposedness_submitted.tex`:
  - Section 2, Eq. (12) and Proposition 2.2 (smooth local existence, uniqueness, maximal extension,
    and uniform boundedness, lines 272–348): `Papers.arxiv_2002_00399.exists_isQHWZSol_smooth`,
    `Papers.arxiv_2002_00399.isQHWZSol_eqOn`,
    `Papers.arxiv_2002_00399.exists_global_or_maximal_isQHWZSol`,
    `Papers.arxiv_2002_00399.isQHWZSol_bounded_of_abKernelFactor_ne_zero`,
    `Papers.arxiv_2002_00399.isQHWZSol_bounded_of_nonneg_of_mem_Ioo`.
  - Eq. (14): `Papers.arxiv_2002_00399.qhwzZFormula`, `Papers.arxiv_2002_00399.isQHWZSol_z_eq`,
    `Papers.arxiv_2002_00399.isQHWZSol_z_eq_ne_one_third`.
  - Eq. (15) and the `h² = h₀² + 2 F₁(q)`, `w² = w₀² + 2 F₂(q)` identities:
    `Papers.arxiv_2002_00399.qhwzAuxF`, `Papers.arxiv_2002_00399.isQHWZSol_h_sq_eq`,
    `Papers.arxiv_2002_00399.isQHWZSol_w_sq_eq`.
  - Eq. (8) (smooth ordered `q₁ < q₂` continuation):
    `Papers.arxiv_2002_00399.orderedTwoPeakonQ1RHS`,
    `Papers.arxiv_2002_00399.orderedTwoPeakonQ2RHS`,
    `Papers.arxiv_2002_00399.orderedTwoPeakonP1RHS`,
    `Papers.arxiv_2002_00399.orderedTwoPeakonP2RHS`,
    `Papers.arxiv_2002_00399.IsOrderedTwoPeakonSol`,
    `Papers.arxiv_2002_00399.isTwoPeakonODESol_of_isOrderedTwoPeakonSol`,
    `Papers.arxiv_2002_00399.isQHWZSol_of_isOrderedTwoPeakonSol`,
    `Papers.arxiv_2002_00399.exists_maximal_orderedTwoPeakonSol`.
-/

public noncomputable section

namespace Papers.arxiv_2002_00399

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Interval Topology

/-! ## 1. Autonomous `ℝ⁴` Smooth Maximal Flow Infrastructure -/

private def packFin4 (a₀ a₁ a₂ a₃ : ℝ) : Fin 4 → ℝ
  | 0 => a₀
  | 1 => a₁
  | 2 => a₂
  | 3 => a₃

@[simp]
private lemma packFin4_zero (a₀ a₁ a₂ a₃ : ℝ) : packFin4 a₀ a₁ a₂ a₃ 0 = a₀ := rfl

@[simp]
private lemma packFin4_one (a₀ a₁ a₂ a₃ : ℝ) : packFin4 a₀ a₁ a₂ a₃ 1 = a₁ := rfl

@[simp]
private lemma packFin4_two (a₀ a₁ a₂ a₃ : ℝ) : packFin4 a₀ a₁ a₂ a₃ 2 = a₂ := rfl

@[simp]
private lemma packFin4_three (a₀ a₁ a₂ a₃ : ℝ) : packFin4 a₀ a₁ a₂ a₃ 3 = a₃ := rfl

private lemma norm_le_sum_abs_fin4 (x : Fin 4 → ℝ) :
    ‖x‖ ≤ |x 0| + |x 1| + |x 2| + |x 3| := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs]
  fin_cases i <;> dsimp <;>
    linarith [abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 2), abs_nonneg (x 3)]

private lemma contDiffOn_infty_of_hasDerivAt_open {v : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    {x : ℝ → (Fin 4 → ℝ)} {s : Set ℝ} (hs : IsOpen s)
    (hx : ∀ t ∈ s, HasDerivAt x (v (x t)) t) (hv : ContDiff ℝ ∞ v) :
    ContDiffOn ℝ ∞ x s := by
  rw [contDiffOn_infty]
  intro k
  have hk : ContDiff ℝ (k : ℕ∞ω) v := hv.of_le (by simp)
  exact (ODE.contDiffOn_of_hasDerivAt_autonomous hs hx hk).of_le (by norm_cast; omega)

private lemma paste_backward_forward_fin4 {v : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    {x₀ : Fin 4 → ℝ} {y xf : ℝ → (Fin 4 → ℝ)} {J : Set ℝ}
    (hy0 : y 0 = x₀) (hxf0 : xf 0 = x₀)
    (hy_left : HasDerivWithinAt (fun s ↦ y (-s)) (v x₀) (Iic 0) 0)
    (hxf_right : HasDerivWithinAt xf (v x₀) (Ici 0) 0)
    (hy_neg : ∀ t ∈ J, t < 0 → HasDerivAt (fun s ↦ y (-s)) (v (y (-t))) t)
    (hxf_pos : ∀ t ∈ J, 0 < t → HasDerivAt xf (v (xf t)) t) :
    (if (0 : ℝ) ≤ 0 then xf 0 else y (-0)) = x₀ ∧
      ∀ t ∈ J, HasDerivAt (fun s ↦ if 0 ≤ s then xf s else y (-s))
        (v (if 0 ≤ t then xf t else y (-t))) t := by
  let x : ℝ → (Fin 4 → ℝ) := fun s ↦ if 0 ≤ s then xf s else y (-s)
  have hx_nn : ∀ s, 0 ≤ s → x s = xf s := fun s hs ↦ ite_eq_left hs
  have hx_neg : ∀ s, s < 0 → x s = y (-s) := fun s hs ↦ ite_eq_right (not_le.mpr hs)
  have hx0 : x 0 = x₀ := (hx_nn 0 le_rfl).trans hxf0
  have hx_ic : EqOn x (fun s ↦ y (-s)) (Iic 0) := fun s hs ↦ by
    rcases hs.eq_or_lt with rfl | hlt
    · simp [hx0, hy0]
    · exact hx_neg s hlt
  refine ⟨hx0, fun t ht ↦ ?_⟩
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · have hev : x =ᶠ[𝓝 t] fun s ↦ y (-s) := by
      filter_upwards [Iio_mem_nhds hlt] with s hs using hx_neg s hs
    rw [show (if 0 ≤ t then xf t else y (-t)) = y (-t) from hx_neg t hlt]
    exact (hy_neg t ht hlt).congr_of_eventuallyEq hev
  · rw [show (if (0 : ℝ) ≤ 0 then xf 0 else y (-0)) = x₀ from hx0,
      ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (0 : ℝ))]
    exact (hy_left.congr hx_ic (by simp [hx0, hy0])).union
      (hxf_right.congr (fun s hs ↦ hx_nn s hs) (hx0.trans hxf0.symm))
  · have hev : x =ᶠ[𝓝 t] xf := by
      filter_upwards [Ioi_mem_nhds hgt] with s (hs : 0 < s) using hx_nn s hs.le
    rw [show (if 0 ≤ t then xf t else y (-t)) = xf t from hx_nn t hgt.le]
    exact (hxf_pos t ht hgt).congr_of_eventuallyEq hev

private lemma exists_maximal_smooth_flow_fin4 {v : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    (hv : ContDiff ℝ ∞ v) (x₀ : Fin 4 → ℝ) :
    (∃ δ > 0, ∃ x : ℝ → (Fin 4 → ℝ),
      x 0 = x₀ ∧ ContDiffOn ℝ ∞ x (Ioi (-δ)) ∧ ∀ t ∈ Ioi (-δ), HasDerivAt x (v (x t)) t) ∨
    (∃ δ > 0, ∃ T_max > 0, ∃ x : ℝ → (Fin 4 → ℝ),
      x 0 = x₀ ∧ ContDiffOn ℝ ∞ x (Ioo (-δ) T_max) ∧
      (∀ t ∈ Ioo (-δ) T_max, HasDerivAt x (v (x t)) t) ∧
      Tendsto (fun t ↦ |x t 0| + |x t 1| + |x t 2| + |x t 3|) (𝓝[<] T_max) atTop) := by
  have hv_lip : LocallyLipschitzOn univ v :=
    ((hv.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).locallyLipschitz).locallyLipschitzOn
  have hnv_lip : LocallyLipschitzOn univ (-v) :=
    ((hv.neg.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).locallyLipschitz).locallyLipschitzOn
  obtain ⟨δ, hδ, y, hy⟩ := ODE.exists_localForwardODESol isOpen_univ hnv_lip (mem_univ x₀)
  have hy_zero : y 0 = x₀ := hy.apply_zero
  have hy_left : HasDerivWithinAt (fun s ↦ y (-s)) (v x₀) (Iic 0) 0 := by
    have hd0 : HasDerivWithinAt y ((-v) (y (-0))) (Ici 0) (-0) := by
      simpa using hy.hasDerivWithinAt_Ici ⟨le_rfl, hδ⟩
    have hcomp := hd0.scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt
      (fun s (hs : s ∈ Iic (0 : ℝ)) ↦ show -s ∈ Ici (0 : ℝ) from neg_nonneg.mpr hs)
    simpa [Function.comp_def, hy_zero] using hcomp
  have hy_neg_deriv : ∀ t ∈ Ioo (-δ) 0, HasDerivAt (fun s ↦ y (-s)) (v (y (-t))) t := by
    intro t ht
    have hnt : -t ∈ Ioo 0 δ := ⟨neg_pos.mpr ht.2, neg_lt.mpr ht.1⟩
    simpa [Function.comp_def] using (hy.hasDerivAt hnt).scomp t (hasDerivAt_neg t)
  rcases ODE.exists_globalForwardODESol_or_compact_exit isOpen_univ hv_lip (mem_univ x₀) with
    ⟨xf, hxf, _⟩ | ⟨T_max, hT_max, xf, _, hxf, _, hexit⟩
  · left
    have hd_r : HasDerivWithinAt xf (v x₀) (Ici 0) 0 := by
      simpa [hxf.apply_zero] using hxf.hasDerivWithinAt le_rfl
    obtain ⟨hx0, hx_deriv⟩ := paste_backward_forward_fin4 (J := Ioi (-δ))
      hy_zero hxf.apply_zero hy_left hd_r
      (fun t ht hlt ↦ hy_neg_deriv t ⟨ht, hlt⟩)
      (fun t _ hgt ↦ hxf.hasDerivAt hgt)
    exact ⟨δ, hδ, _, hx0, contDiffOn_infty_of_hasDerivAt_open isOpen_Ioi hx_deriv hv, hx_deriv⟩
  · right
    have hd_r : HasDerivWithinAt xf (v x₀) (Ici 0) 0 := by
      have hd : HasDerivWithinAt xf (v x₀) (Ico 0 T_max) 0 := by
        simpa [hxf.apply_zero] using hxf.hasDerivWithinAt ⟨le_rfl, hT_max⟩
      exact hd.mono_of_mem_nhdsWithin
        (mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds hT_max))
          fun _ hs ↦ ⟨hs.1, hs.2⟩)
    obtain ⟨hx0, hx_deriv⟩ := paste_backward_forward_fin4 (J := Ioo (-δ) T_max)
      hy_zero hxf.apply_zero hy_left hd_r
      (fun t ht hlt ↦ hy_neg_deriv t ⟨ht.1, hlt⟩)
      (fun t ht hgt ↦ hxf.hasDerivAt ⟨hgt, ht.2⟩)
    let x : ℝ → (Fin 4 → ℝ) := fun s ↦ if 0 ≤ s then xf s else y (-s)
    have hnorm : Tendsto (fun t ↦ ‖xf t‖) (𝓝[<] T_max) atTop :=
      ODE.tendsto_norm_atTop_of_compact_exit fun K hK ↦ hexit K hK (subset_univ K)
    have hnorm_x : Tendsto (fun t ↦ ‖x t‖) (𝓝[<] T_max) atTop :=
      hnorm.congr' <| by
        filter_upwards [Ioo_mem_nhdsLT hT_max] with t ht; dsimp [x]; rw [ite_eq_left ht.1.le]
    have hblow : Tendsto (fun t ↦ |x t 0| + |x t 1| + |x t 2| + |x t 3|) (𝓝[<] T_max) atTop :=
      tendsto_atTop_mono (fun t ↦ norm_le_sum_abs_fin4 (x t)) hnorm_x
    exact ⟨δ, hδ, T_max, hT_max, x, hx0,
      contDiffOn_infty_of_hasDerivAt_open isOpen_Ioo hx_deriv hv, hx_deriv, hblow⟩

private lemma eqOn_Ico_fin4_of_contDiff {v : (Fin 4 → ℝ) → (Fin 4 → ℝ)}
    (hv : ContDiff ℝ ∞ v) {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    {x₁ x₂ : ℝ → (Fin 4 → ℝ)} (h0 : x₁ 0 = x₂ 0)
    (hd₁ : ∀ t ∈ Ico 0 T₁, ∀ i, HasDerivWithinAt (fun u ↦ x₁ u i) (v (x₁ t) i) (Ico 0 T₁) t)
    (hd₂ : ∀ t ∈ Ico 0 T₂, ∀ i, HasDerivWithinAt (fun u ↦ x₂ u i) (v (x₂ t) i) (Ico 0 T₂) t) :
    EqOn x₁ x₂ (Ico 0 (min T₁ T₂)) := by
  let Tm := min T₁ T₂
  have hTm : 0 < Tm := lt_min hT₁ hT₂
  have hsub₁ : Ico 0 Tm ⊆ Ico 0 T₁ := Ico_subset_Ico_right (min_le_left T₁ T₂)
  have hsub₂ : Ico 0 Tm ⊆ Ico 0 T₂ := Ico_subset_Ico_right (min_le_right T₁ T₂)
  have hx₁ : ODE.IsForwardODESolIco v univ (x₁ 0) Tm x₁ :=
    ODE.isForwardODESolIco_iff.mpr ⟨hTm, rfl, fun _ _ ↦ mem_univ _,
      fun t ht ↦ hasDerivWithinAt_pi.mpr fun i ↦ (hd₁ t (hsub₁ ht) i).mono hsub₁⟩
  have hx₂ : ODE.IsForwardODESolIco v univ (x₁ 0) Tm x₂ :=
    ODE.isForwardODESolIco_iff.mpr ⟨hTm, h0.symm, fun _ _ ↦ mem_univ _,
      fun t ht ↦ hasDerivWithinAt_pi.mpr fun i ↦ (hd₂ t (hsub₂ ht) i).mono hsub₂⟩
  exact ODE.eqOn_Ico_of_locallyLipschitzOn
    (((hv.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).locallyLipschitz).locallyLipschitzOn) hx₁ hx₂

private lemma eq_const_of_hasDerivWithinAt_zero_Ico {T : ℝ} {g : ℝ → ℝ}
    (hg : ∀ t ∈ Ico 0 T, HasDerivWithinAt g 0 (Ico 0 T) t) :
    ∀ t ∈ Ico 0 T, g t = g 0 := by
  intro t ht
  have hT : 0 < T := ht.1.trans_lt ht.2
  have hle := (convex_Ico 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hg
    (fun _ _ ↦ by simp) ⟨le_rfl, hT⟩ ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  exact hle

/-! ## 2. Smooth Local Existence, Uniqueness, and Maximal Dichotomy of the `(q, h, w, z)` System -/

private def qhwzVecField (a b : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  packFin4
    (x 1 * x 2 * abKernelFactor a (x 0))
    (-(2 - b) * x 2 * x 3 * (1 + Real.exp (-x 0)) * Real.exp (-x 0))
    (-(2 - b) * x 1 * x 3 * (1 - Real.exp (-x 0)) * Real.exp (-x 0))
    ((2 - b) * x 1 * x 2 * x 3 * Real.exp (-2 * x 0))

private lemma contDiff_abKernelFactor (a : ℝ) : ContDiff ℝ ∞ (abKernelFactor a) := by
  have heq : abKernelFactor a = fun q : ℝ ↦ 1 - a - (1 - 3 * a) * Real.exp (-2 * q) :=
    funext (abKernelFactor_def a)
  rw [heq]
  fun_prop

private lemma contDiff_qhwzVecField (a b : ℝ) : ContDiff ℝ ∞ (qhwzVecField a b) := by
  rw [contDiff_pi]
  intro i
  have hL := contDiff_abKernelFactor a
  fin_cases i
  · change ContDiff ℝ ∞ (fun x : Fin 4 → ℝ ↦ x 1 * x 2 * abKernelFactor a (x 0))
    exact ((contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 1).mul
      (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 2)).mul
      (hL.comp (contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 0))
  · change ContDiff ℝ ∞
      (fun x : Fin 4 → ℝ ↦ -(2 - b) * x 2 * x 3 * (1 + Real.exp (-x 0)) * Real.exp (-x 0))
    fun_prop
  · change ContDiff ℝ ∞
      (fun x : Fin 4 → ℝ ↦ -(2 - b) * x 1 * x 3 * (1 - Real.exp (-x 0)) * Real.exp (-x 0))
    fun_prop
  · change ContDiff ℝ ∞
      (fun x : Fin 4 → ℝ ↦ (2 - b) * x 1 * x 2 * x 3 * Real.exp (-2 * x 0))
    fun_prop

/-- Global-or-blowup maximal smooth forward dichotomy for the `(q, h, w, z)` initial value problem:
either a `C^∞` solution exists on `[0, ∞)`, or there is a finite horizon `T_max > 0` carrying a
`C^∞` solution on `[0, T_max)` whose norm `|q(t)| + |h(t)| + |w(t)| + |z(t)|` diverges to `+∞` as
`t → T_max⁻`. -/
theorem exists_global_or_maximal_isQHWZSol (a b μ h₀ w₀ z₀ : ℝ) :
    (∃ q h w z : ℝ → ℝ,
      ContDiffOn ℝ ∞ q (Set.Ici 0) ∧ ContDiffOn ℝ ∞ h (Set.Ici 0) ∧
      ContDiffOn ℝ ∞ w (Set.Ici 0) ∧ ContDiffOn ℝ ∞ z (Set.Ici 0) ∧
      ∀ T > 0, IsQHWZSol a b μ h₀ w₀ z₀ T q h w z) ∨
    (∃ T_max > 0, ∃ q h w z : ℝ → ℝ,
      ContDiffOn ℝ ∞ q (Set.Ico 0 T_max) ∧ ContDiffOn ℝ ∞ h (Set.Ico 0 T_max) ∧
      ContDiffOn ℝ ∞ w (Set.Ico 0 T_max) ∧ ContDiffOn ℝ ∞ z (Set.Ico 0 T_max) ∧
      IsQHWZSol a b μ h₀ w₀ z₀ T_max q h w z ∧
      Tendsto (fun t ↦ |q t| + |h t| + |w t| + |z t|) (𝓝[<] T_max) atTop) := by
  rcases exists_maximal_smooth_flow_fin4 (contDiff_qhwzVecField a b) (packFin4 μ h₀ w₀ z₀) with
    ⟨δ, hδ, x, hx0, hsmooth, hderiv⟩ | ⟨δ, hδ, T_max, hT_max, x, hx0, hsmooth, hderiv, hblow⟩
  · left
    have hsub : Ici (0 : ℝ) ⊆ Ioi (-δ) := fun t ht ↦ show -δ < t by
      have ht0 : 0 ≤ t := ht
      linarith
    have hs_ci := hsmooth.mono hsub
    rw [contDiffOn_pi] at hs_ci
    refine ⟨fun t ↦ x t 0, fun t ↦ x t 1, fun t ↦ x t 2, fun t ↦ x t 3,
      hs_ci 0, hs_ci 1, hs_ci 2, hs_ci 3, fun T hT ↦ ?_⟩
    rw [isQHWZSol_iff]
    refine ⟨hT, congrFun hx0 0, congrFun hx0 1, congrFun hx0 2, congrFun hx0 3, fun t ht ↦ ?_⟩
    have hd := hasDerivAt_pi.mp (hderiv t (hsub ht.1))
    exact ⟨(hd 0).hasDerivWithinAt, (hd 1).hasDerivWithinAt,
      (hd 2).hasDerivWithinAt, (hd 3).hasDerivWithinAt⟩
  · right
    have hsub : Ico (0 : ℝ) T_max ⊆ Ioo (-δ) T_max := fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩
    have hs_co := hsmooth.mono hsub
    rw [contDiffOn_pi] at hs_co
    refine ⟨T_max, hT_max, fun t ↦ x t 0, fun t ↦ x t 1, fun t ↦ x t 2, fun t ↦ x t 3,
      hs_co 0, hs_co 1, hs_co 2, hs_co 3, ?_, hblow⟩
    rw [isQHWZSol_iff]
    refine ⟨hT_max, congrFun hx0 0, congrFun hx0 1, congrFun hx0 2, congrFun hx0 3, fun t ht ↦ ?_⟩
    have hd := hasDerivAt_pi.mp (hderiv t (hsub ht))
    exact ⟨(hd 0).hasDerivWithinAt, (hd 1).hasDerivWithinAt,
      (hd 2).hasDerivWithinAt, (hd 3).hasDerivWithinAt⟩

/-- For all real parameters `a, b` and initial values `μ, h₀, w₀, z₀`, the `(q, h, w, z)` initial
value problem admits a `C^∞` solution on `[0, T)` for some positive horizon `T > 0`. -/
theorem exists_isQHWZSol_smooth (a b μ h₀ w₀ z₀ : ℝ) :
    ∃ T > 0, ∃ q h w z : ℝ → ℝ,
      ContDiffOn ℝ ∞ q (Set.Ico 0 T) ∧ ContDiffOn ℝ ∞ h (Set.Ico 0 T) ∧
      ContDiffOn ℝ ∞ w (Set.Ico 0 T) ∧ ContDiffOn ℝ ∞ z (Set.Ico 0 T) ∧
      IsQHWZSol a b μ h₀ w₀ z₀ T q h w z := by
  rcases exists_global_or_maximal_isQHWZSol a b μ h₀ w₀ z₀ with
    ⟨q, h, w, z, hq, hh, hw, hz, hsol⟩ | ⟨T_max, hT, q, h, w, z, hq, hh, hw, hz, hsol, _⟩
  · exact ⟨1, zero_lt_one, q, h, w, z, hq.mono Ico_subset_Ici_self, hh.mono Ico_subset_Ici_self,
      hw.mono Ico_subset_Ici_self, hz.mono Ico_subset_Ici_self, hsol 1 zero_lt_one⟩
  · exact ⟨T_max, hT, q, h, w, z, hq, hh, hw, hz, hsol⟩

/-- Uniqueness of solutions to the `(q, h, w, z)` initial value problem: any two solutions sharing
the same parameters and initial values agree on `[0, min T₁ T₂)`. -/
theorem isQHWZSol_eqOn {a b μ h₀ w₀ z₀ T₁ T₂ : ℝ} {q₁ h₁ w₁ z₁ q₂ h₂ w₂ z₂ : ℝ → ℝ}
    (h₁_sol : IsQHWZSol a b μ h₀ w₀ z₀ T₁ q₁ h₁ w₁ z₁)
    (h₂_sol : IsQHWZSol a b μ h₀ w₀ z₀ T₂ q₂ h₂ w₂ z₂) :
    Set.EqOn q₁ q₂ (Set.Ico 0 (min T₁ T₂)) ∧ Set.EqOn h₁ h₂ (Set.Ico 0 (min T₁ T₂)) ∧
      Set.EqOn w₁ w₂ (Set.Ico 0 (min T₁ T₂)) ∧ Set.EqOn z₁ z₂ (Set.Ico 0 (min T₁ T₂)) := by
  rw [isQHWZSol_iff] at h₁_sol h₂_sol
  obtain ⟨hT₁, hq₁0, hh₁0, hw₁0, hz₁0, hd₁⟩ := h₁_sol
  obtain ⟨hT₂, hq₂0, hh₂0, hw₂0, hz₂0, hd₂⟩ := h₂_sol
  have heq := eqOn_Ico_fin4_of_contDiff (contDiff_qhwzVecField a b) hT₁ hT₂
    (x₁ := fun t ↦ packFin4 (q₁ t) (h₁ t) (w₁ t) (z₁ t))
    (x₂ := fun t ↦ packFin4 (q₂ t) (h₂ t) (w₂ t) (z₂ t))
    (by ext i; fin_cases i <;> simp [hq₁0, hh₁0, hw₁0, hz₁0, hq₂0, hh₂0, hw₂0, hz₂0])
    (fun t ht i ↦ by obtain ⟨dq, dh, dw, dz⟩ := hd₁ t ht; fin_cases i; exacts [dq, dh, dw, dz])
    (fun t ht i ↦ by obtain ⟨dq, dh, dw, dz⟩ := hd₂ t ht; fin_cases i; exacts [dq, dh, dw, dz])
  exact ⟨fun t ht ↦ congrFun (heq ht) 0, fun t ht ↦ congrFun (heq ht) 1,
    fun t ht ↦ congrFun (heq ht) 2, fun t ht ↦ congrFun (heq ht) 3⟩

/-! ## 3. Exact First Integrals of the `(q, h, w, z)` System -/

/-- Exact closed-form expression for `z` as a function of `q = s` along the `(q, h, w, z)` flow:
exponential in `exp(-2s)` at `a = 1 / 3` (where `abKernelFactor (1 / 3) s = 2 / 3`), and power-law
`z₀ * (L_a(s) / L_a(μ))^((2 - b) / (2 * (1 - 3a)))` for `a ≠ 1 / 3`. -/
def qhwzZFormula (a b μ z₀ s : ℝ) : ℝ :=
  if a = 1 / 3 then
    z₀ * Real.exp ((3 * (2 - b) / 4) * (Real.exp (-2 * μ) - Real.exp (-2 * s)))
  else
    z₀ * (abKernelFactor a s / abKernelFactor a μ) ^ ((2 - b) / (2 * (1 - 3 * a)))

theorem qhwzZFormula_def (a b μ z₀ s : ℝ) :
    qhwzZFormula a b μ z₀ s =
      if a = 1 / 3 then
        z₀ * Real.exp ((3 * (2 - b) / 4) * (Real.exp (-2 * μ) - Real.exp (-2 * s)))
      else
        z₀ * (abKernelFactor a s / abKernelFactor a μ) ^ ((2 - b) / (2 * (1 - 3 * a))) := by rfl

/-- Auxiliary integrand `f(s) = -(2 - b) * qhwzZFormula a b μ z₀ s * exp(-s) / abKernelFactor a s`
governing the quadratic first integrals for `h²` and `w²`. -/
def qhwzAuxF (a b μ z₀ s : ℝ) : ℝ :=
  -(2 - b) * qhwzZFormula a b μ z₀ s * Real.exp (-s) / abKernelFactor a s

theorem qhwzAuxF_def (a b μ z₀ s : ℝ) :
    qhwzAuxF a b μ z₀ s =
      -(2 - b) * qhwzZFormula a b μ z₀ s * Real.exp (-s) / abKernelFactor a s := by rfl

private lemma hasDerivAt_abKernelFactor (a s : ℝ) :
    HasDerivAt (abKernelFactor a) (2 * (1 - 3 * a) * Real.exp (-2 * s)) s := by
  have heq : abKernelFactor a = fun u : ℝ ↦ 1 - a - (1 - 3 * a) * Real.exp (-2 * u) :=
    funext (abKernelFactor_def a)
  rw [heq]
  have hd := (((hasDerivAt_id' s).const_mul (-2 : ℝ)).exp.const_mul (1 - 3 * a)).const_sub (1 - a)
  exact hd.congr_deriv (by ring)

/-- Exact `z`-integral along any `(q, h, w, z)` trajectory on `[0, T)` on which `abKernelFactor a`
never vanishes along `q(t)`. Proved by differentiating an integrating-factor product without
dividing by `z` or `q'`. -/
theorem isQHWZSol_z_eq {a b μ h₀ w₀ z₀ T : ℝ} {q h w z : ℝ → ℝ}
    (hsol : IsQHWZSol a b μ h₀ w₀ z₀ T q h w z)
    (hL : ∀ t ∈ Set.Ico 0 T, abKernelFactor a (q t) ≠ 0) :
    ∀ t ∈ Set.Ico 0 T, z t = qhwzZFormula a b μ z₀ (q t) := by
  rw [isQHWZSol_iff] at hsol
  obtain ⟨hT, hq0, _, _, hz0, hd⟩ := hsol
  intro t ht
  rw [qhwzZFormula_def]
  split_ifs with ha
  · subst ha
    let E : ℝ → ℝ := fun τ ↦ Real.exp ((3 * (2 - b) / 4) * Real.exp (-2 * q τ))
    have hG : ∀ τ ∈ Ico 0 T, HasDerivWithinAt (fun u ↦ z u * E u) 0 (Ico 0 T) τ := by
      intro τ hτ
      obtain ⟨hdq, _, _, hdz⟩ := hd τ hτ
      rw [abKernelFactor_one_third] at hdq
      have hd_exp : HasDerivWithinAt (fun u ↦ Real.exp (-2 * q u))
          (Real.exp (-2 * q τ) * (-2 * (h τ * w τ * (2 / 3)))) (Ico 0 T) τ := by
        simpa [mul_comm] using (hdq.const_mul (-2 : ℝ)).exp
      have hdE : HasDerivWithinAt E
          (E τ * ((3 * (2 - b) / 4) * (Real.exp (-2 * q τ) * (-2 * (h τ * w τ * (2 / 3))))))
          (Ico 0 T) τ := by
        simpa [E, mul_comm] using (hd_exp.const_mul (3 * (2 - b) / 4)).exp
      exact (hdz.mul hdE).congr_deriv (by dsimp [E]; ring)
    have heq := eq_const_of_hasDerivWithinAt_zero_Ico hG t ht
    dsimp [E] at heq
    rw [hq0, hz0] at heq
    calc z t = z t * Real.exp ((3 * (2 - b) / 4) * Real.exp (-2 * q t)) *
          Real.exp (-((3 * (2 - b) / 4) * Real.exp (-2 * q t))) := by
            rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ = z₀ * Real.exp ((3 * (2 - b) / 4) * Real.exp (-2 * μ)) *
          Real.exp (-((3 * (2 - b) / 4) * Real.exp (-2 * q t))) := by rw [heq]
      _ = z₀ * Real.exp ((3 * (2 - b) / 4) * (Real.exp (-2 * μ) - Real.exp (-2 * q t))) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  · have h13a : 1 - 3 * a ≠ 0 := fun h0 ↦ ha (by linarith)
    have hLμ : abKernelFactor a μ ≠ 0 := by rw [← hq0]; exact hL 0 ⟨le_rfl, hT⟩
    let γ : ℝ := (2 - b) / (2 * (1 - 3 * a))
    let R : ℝ → ℝ := fun τ ↦ abKernelFactor a (q τ) / abKernelFactor a μ
    have hR_pos : ∀ τ ∈ Ico 0 T, 0 < R τ := by
      intro τ hτ
      have hq_cont : ContinuousOn q (Ico 0 T) := fun u hu ↦ (hd u hu).1.continuousWithinAt
      have hR_cont : ContinuousOn R (Ico 0 T) :=
        (((contDiff_abKernelFactor a).continuous.comp_continuousOn hq_cont).div_const _)
      have hR0 : R 0 = 1 := by simp [R, hq0, div_self hLμ]
      have hR_ne : ∀ u ∈ Ico 0 T, R u ≠ 0 := fun u hu ↦ div_ne_zero (hL u hu) hLμ
      by_contra hle
      have hlt : R τ < 0 := lt_of_le_of_ne (not_lt.mp hle) (hR_ne τ hτ)
      have hmem : (0 : ℝ) ∈ Icc (R τ) (R 0) := by rw [hR0]; exact ⟨hlt.le, zero_le_one⟩
      obtain ⟨u, hu, hu0⟩ := isPreconnected_Ico.intermediate_value hτ ⟨le_rfl, hT⟩ hR_cont hmem
      exact hR_ne u hu hu0
    have hG : ∀ τ ∈ Ico 0 T, HasDerivWithinAt (fun u ↦ z u * R u ^ (-γ)) 0 (Ico 0 T) τ := by
      intro τ hτ
      obtain ⟨hdq, _, _, hdz⟩ := hd τ hτ
      have hRτ_ne : R τ ≠ 0 := (hR_pos τ hτ).ne'
      have hdL : HasDerivWithinAt (fun u ↦ abKernelFactor a (q u))
          (2 * (1 - 3 * a) * Real.exp (-2 * q τ) * (h τ * w τ * abKernelFactor a (q τ)))
          (Ico 0 T) τ :=
        (hasDerivAt_abKernelFactor a (q τ)).comp_hasDerivWithinAt τ hdq
      have hdR : HasDerivWithinAt R
          (2 * (1 - 3 * a) * Real.exp (-2 * q τ) * h τ * w τ * R τ) (Ico 0 T) τ := by
        refine (hdL.div_const (abKernelFactor a μ)).congr_deriv ?_
        dsimp [R]; ring
      have hdrpow : HasDerivWithinAt (fun u ↦ R u ^ (-γ))
          (-(2 - b) * h τ * w τ * Real.exp (-2 * q τ) * R τ ^ (-γ)) (Ico 0 T) τ := by
        refine (hdR.rpow_const (Or.inl hRτ_ne)).congr_deriv ?_
        have hpow : R τ * R τ ^ (-γ - 1) = R τ ^ (-γ) := by
          rw [Real.rpow_sub_one hRτ_ne, mul_div_cancel₀ _ hRτ_ne]
        have hγ : 2 * (1 - 3 * a) * (-γ) = -(2 - b) := by
          dsimp [γ]; field_simp [h13a]
        calc (2 * (1 - 3 * a) * Real.exp (-2 * q τ) * h τ * w τ * R τ) * (-γ) * R τ ^ (-γ - 1)
            = (2 * (1 - 3 * a) * (-γ)) * h τ * w τ * Real.exp (-2 * q τ) *
                (R τ * R τ ^ (-γ - 1)) := by ring
          _ = -(2 - b) * h τ * w τ * Real.exp (-2 * q τ) * R τ ^ (-γ) := by rw [hγ, hpow]
      exact (hdz.mul hdrpow).congr_deriv (by ring)
    have heq := eq_const_of_hasDerivWithinAt_zero_Ico hG t ht
    have h0_val : z 0 * R 0 ^ (-γ) = z₀ := by
      simp [R, hq0, hz0, div_self hLμ]
    rw [h0_val] at heq
    have hmul : R t ^ (-γ) * R t ^ γ = 1 := by
      rw [← Real.rpow_add (hR_pos t ht), neg_add_cancel, Real.rpow_zero]
    calc z t = z t * (R t ^ (-γ) * R t ^ γ) := by rw [hmul, mul_one]
      _ = (z t * R t ^ (-γ)) * R t ^ γ := by ring
      _ = z₀ * R t ^ γ := by rw [heq]

/-- Specialization of `Papers.arxiv_2002_00399.isQHWZSol_z_eq` to `a ≠ 1 / 3`, giving the
power-law first
integral `z(t) = z₀ * (L_a(q(t)) / L_a(μ))^((2 - b) / (2 * (1 - 3a)))`. -/
theorem isQHWZSol_z_eq_ne_one_third {a b μ h₀ w₀ z₀ T : ℝ} {q h w z : ℝ → ℝ}
    (ha : a ≠ 1 / 3) (hsol : IsQHWZSol a b μ h₀ w₀ z₀ T q h w z)
    (hL : ∀ t ∈ Set.Ico 0 T, abKernelFactor a (q t) ≠ 0) :
    ∀ t ∈ Set.Ico 0 T,
      z t = z₀ * (abKernelFactor a (q t) / abKernelFactor a μ) ^ ((2 - b) / (2 * (1 - 3 * a))) := by
  intro t ht
  rw [isQHWZSol_z_eq hsol hL t ht, qhwzZFormula_def, ite_eq_right ha]

private lemma continuousOn_qhwzZFormula {a b μ z₀ : ℝ} (hLμ : abKernelFactor a μ ≠ 0) :
    ContinuousOn (qhwzZFormula a b μ z₀) {s : ℝ | abKernelFactor a s ≠ 0} := by
  have heq : qhwzZFormula a b μ z₀ = fun s ↦ qhwzZFormula a b μ z₀ s := rfl
  rw [heq]
  by_cases ha : a = 1 / 3
  · have hf : (fun s ↦ qhwzZFormula a b μ z₀ s) =
        fun s ↦ z₀ * Real.exp ((3 * (2 - b) / 4) * (Real.exp (-2 * μ) - Real.exp (-2 * s))) := by
      ext s; rw [qhwzZFormula_def, ite_eq_left ha]
    rw [hf]
    exact (by fun_prop : Continuous _).continuousOn
  · have hf : (fun s ↦ qhwzZFormula a b μ z₀ s) = fun s ↦
        z₀ * (abKernelFactor a s / abKernelFactor a μ) ^ ((2 - b) / (2 * (1 - 3 * a))) := by
      ext s; rw [qhwzZFormula_def, ite_eq_right ha]
    rw [hf]
    have hbase : ContinuousOn (fun s ↦ abKernelFactor a s / abKernelFactor a μ)
        {s : ℝ | abKernelFactor a s ≠ 0} :=
      ((contDiff_abKernelFactor a).continuous.div_const _).continuousOn
    refine continuousOn_const.mul fun s (hs : abKernelFactor a s ≠ 0) ↦ ?_
    exact (hbase s hs).rpow_const (Or.inl (div_ne_zero hs hLμ))

private lemma continuousOn_qhwzAuxF {a b μ z₀ : ℝ} (hLμ : abKernelFactor a μ ≠ 0) :
    ContinuousOn (qhwzAuxF a b μ z₀) {s : ℝ | abKernelFactor a s ≠ 0} := by
  have hf : qhwzAuxF a b μ z₀ =
      fun s ↦ -(2 - b) * qhwzZFormula a b μ z₀ s * Real.exp (-s) / abKernelFactor a s :=
    funext (qhwzAuxF_def a b μ z₀)
  rw [hf]
  exact (((continuousOn_const.mul (continuousOn_qhwzZFormula hLμ)).mul
    (Real.continuous_exp.comp continuous_neg).continuousOn).div
    (contDiff_abKernelFactor a).continuous.continuousOn fun _ hs ↦ hs)

private lemma hasDerivWithinAt_qhwz_integral {a b μ z₀ T : ℝ} {q dq : ℝ → ℝ} (ψ : ℝ → ℝ)
    (hLμ : abKernelFactor a μ ≠ 0) (hψ : Continuous ψ)
    (hL : ∀ t ∈ Ico 0 T, ∀ s ∈ uIcc μ (q t), abKernelFactor a s ≠ 0)
    (hdq : ∀ t ∈ Ico 0 T, HasDerivWithinAt q (dq t) (Ico 0 T) t) :
    ∀ t ∈ Ico 0 T, HasDerivWithinAt
      (fun u ↦ ∫ s in μ..q u, ψ s * qhwzAuxF a b μ z₀ s)
      (ψ (q t) * qhwzAuxF a b μ z₀ (q t) * dq t) (Ico 0 T) t := by
  let U : Set ℝ := {s : ℝ | abKernelFactor a s ≠ 0}
  have hU_open : IsOpen U := isOpen_ne_fun (contDiff_abKernelFactor a).continuous continuous_const
  let g : ℝ → ℝ := fun s ↦ ψ s * qhwzAuxF a b μ z₀ s
  have hg_cont : ContinuousOn g U := hψ.continuousOn.mul (continuousOn_qhwzAuxF hLμ)
  intro τ hτ
  have hsub : uIcc μ (q τ) ⊆ U := hL τ hτ
  have hqτU : q τ ∈ U := hsub right_mem_uIcc
  exact (intervalIntegral.integral_hasDerivAt_right
    (hg_cont.mono hsub).intervalIntegrable
    (hg_cont.stronglyMeasurableAtFilter hU_open (q τ) hqτU)
    (hg_cont.continuousAt (hU_open.mem_nhds hqτU))).comp_hasDerivWithinAt τ (hdq τ hτ)

private lemma qhwz_sq_eq_aux {a b μ y₀ z₀ T : ℝ} {q y other z : ℝ → ℝ} {ψ : ℝ → ℝ}
    (hT : 0 < T) (hq0 : q 0 = μ) (hy0 : y 0 = y₀) (hψ : Continuous ψ)
    (hz_eq : ∀ t ∈ Ico 0 T, z t = qhwzZFormula a b μ z₀ (q t))
    (hL : ∀ t ∈ Ico 0 T, ∀ s ∈ uIcc μ (q t), abKernelFactor a s ≠ 0)
    (hdq : ∀ t ∈ Ico 0 T, HasDerivWithinAt q (y t * other t * abKernelFactor a (q t)) (Ico 0 T) t)
    (hdy : ∀ t ∈ Ico 0 T,
      HasDerivWithinAt y (-(2 - b) * other t * z t * ψ (q t) * Real.exp (-q t)) (Ico 0 T) t) :
    ∀ t ∈ Ico 0 T, y t ^ 2 = y₀ ^ 2 + 2 * ∫ s in μ..q t, ψ s * qhwzAuxF a b μ z₀ s := by
  have hd_int := hasDerivWithinAt_qhwz_integral (b := b) (z₀ := z₀)
    ψ (hL 0 ⟨le_rfl, hT⟩ μ left_mem_uIcc) hψ hL hdq
  let G : ℝ → ℝ := fun τ ↦ y τ ^ 2 - 2 * ∫ s in μ..q τ, ψ s * qhwzAuxF a b μ z₀ s
  have hG_deriv : ∀ τ ∈ Ico 0 T, HasDerivWithinAt G 0 (Ico 0 T) τ := fun τ hτ ↦ by
    refine (((hdy τ hτ).pow 2).sub ((hd_int τ hτ).const_mul 2)).congr_deriv ?_
    have hLq_ne : abKernelFactor a (q τ) ≠ 0 := hL τ hτ (q τ) right_mem_uIcc
    simp only [Nat.cast_ofNat]
    rw [qhwzAuxF_def, ← hz_eq τ hτ]
    field_simp [hLq_ne]
    ring
  intro t ht
  have heq := eq_const_of_hasDerivWithinAt_zero_Ico hG_deriv t ht
  dsimp [G] at heq
  rw [hq0, hy0, intervalIntegral.integral_same, mul_zero, sub_zero] at heq
  linarith

/-- Exact quadratic first integral for `h(t)²` along any `(q, h, w, z)` trajectory on `[0, T)`
whenever `abKernelFactor a` avoids `0` on the interval between `μ` and `q(t)`. -/
theorem isQHWZSol_h_sq_eq {a b μ h₀ w₀ z₀ T : ℝ} {q h w z : ℝ → ℝ}
    (hsol : IsQHWZSol a b μ h₀ w₀ z₀ T q h w z)
    (hL : ∀ t ∈ Set.Ico 0 T, ∀ s ∈ Set.uIcc μ (q t), abKernelFactor a s ≠ 0) :
    ∀ t ∈ Set.Ico 0 T,
      h t ^ 2 = h₀ ^ 2 + 2 * ∫ s in μ..q t, (1 + Real.exp (-s)) * qhwzAuxF a b μ z₀ s := by
  have hz_eq := isQHWZSol_z_eq hsol (fun t ht ↦ hL t ht (q t) right_mem_uIcc)
  obtain ⟨hT, hq0, hh0, _, _, hd⟩ := isQHWZSol_iff.mp hsol
  exact qhwz_sq_eq_aux hT hq0 hh0 (by fun_prop) hz_eq hL
    (fun τ hτ ↦ (hd τ hτ).1) (fun τ hτ ↦ (hd τ hτ).2.1)

/-- Exact quadratic first integral for `w(t)²` along any `(q, h, w, z)` trajectory on `[0, T)`
whenever `abKernelFactor a` avoids `0` on the interval between `μ` and `q(t)`. -/
theorem isQHWZSol_w_sq_eq {a b μ h₀ w₀ z₀ T : ℝ} {q h w z : ℝ → ℝ}
    (hsol : IsQHWZSol a b μ h₀ w₀ z₀ T q h w z)
    (hL : ∀ t ∈ Set.Ico 0 T, ∀ s ∈ Set.uIcc μ (q t), abKernelFactor a s ≠ 0) :
    ∀ t ∈ Set.Ico 0 T,
      w t ^ 2 = w₀ ^ 2 + 2 * ∫ s in μ..q t, (1 - Real.exp (-s)) * qhwzAuxF a b μ z₀ s := by
  have hz_eq := isQHWZSol_z_eq hsol (fun t ht ↦ hL t ht (q t) right_mem_uIcc)
  obtain ⟨hT, hq0, _, hw0, _, hd⟩ := isQHWZSol_iff.mp hsol
  exact qhwz_sq_eq_aux hT hq0 hw0 (by fun_prop) hz_eq hL
    (fun τ hτ ↦ (hd τ hτ).1.congr_deriv (by ring)) (fun τ hτ ↦ (hd τ hτ).2.2.1)

/-! ## 4. Repaired Uniform Boundedness Estimates -/

private lemma exists_bound_integral_qhwzAuxF {a b μ z₀ q_min q_max : ℝ}
    (hμ : μ ∈ Icc q_min q_max) (hL : ∀ s ∈ Icc q_min q_max, abKernelFactor a s ≠ 0)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    ∃ C ≥ 0, ∀ s ∈ Icc q_min q_max, |∫ u in μ..s, ψ u * qhwzAuxF a b μ z₀ u| ≤ C := by
  have hc : ContinuousOn (fun u ↦ |ψ u * qhwzAuxF a b μ z₀ u|) (Icc q_min q_max) :=
    continuous_abs.comp_continuousOn
      (hψ.continuousOn.mul ((continuousOn_qhwzAuxF (hL μ hμ)).mono hL))
  obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn ⟨μ, hμ⟩ hc
  let M := |ψ s₀ * qhwzAuxF a b μ z₀ s₀|
  refine ⟨M * (q_max - q_min), mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (hμ.1.trans hμ.2)),
    fun s hs ↦ ?_⟩
  have hb : ∀ u ∈ uIoc μ s, ‖ψ u * qhwzAuxF a b μ z₀ u‖ ≤ M := fun u hu ↦ by
    rw [Real.norm_eq_abs]; exact hs₀ (uIcc_subset_Icc hμ hs (uIoc_subset_uIcc hu))
  have hlen : |s - μ| ≤ q_max - q_min :=
    abs_sub_le_iff.mpr ⟨by linarith [hs.2, hμ.1], by linarith [hμ.2, hs.1]⟩
  have hex : |∫ u in μ..s, ψ u * qhwzAuxF a b μ z₀ u| ≤ M * |s - μ| := by
    simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const hb
  exact hex.trans (mul_le_mul_of_nonneg_left hlen (abs_nonneg _))

/-- Uniform `h, w, z` bound on any compact interval `[q_min, q_max]` containing `μ` on which
`abKernelFactor a` has no zeros, independent of the time horizon `T`. -/
theorem isQHWZSol_bounded_of_abKernelFactor_ne_zero (a b μ h₀ w₀ z₀ q_min q_max : ℝ)
    (hμ : μ ∈ Set.Icc q_min q_max)
    (hL : ∀ s ∈ Set.Icc q_min q_max, abKernelFactor a s ≠ 0) :
    ∃ M ≥ 0, ∀ {T : ℝ} {q h w z : ℝ → ℝ},
      IsQHWZSol a b μ h₀ w₀ z₀ T q h w z →
      (∀ t ∈ Set.Ico 0 T, q t ∈ Set.Icc q_min q_max) →
      ∀ t ∈ Set.Ico 0 T, |h t| ≤ M ∧ |w t| ≤ M ∧ |z t| ≤ M := by
  have hcz : ContinuousOn (fun s ↦ |qhwzZFormula a b μ z₀ s|) (Icc q_min q_max) :=
    continuous_abs.comp_continuousOn ((continuousOn_qhwzZFormula (hL μ hμ)).mono hL)
  obtain ⟨sz, _, hMz⟩ := isCompact_Icc.exists_isMaxOn ⟨μ, hμ⟩ hcz
  obtain ⟨C₁, _, hC₁⟩ := exists_bound_integral_qhwzAuxF (b := b) (z₀ := z₀) hμ hL
    (ψ := fun s ↦ 1 + Real.exp (-s)) (by fun_prop)
  obtain ⟨C₂, _, hC₂⟩ := exists_bound_integral_qhwzAuxF (b := b) (z₀ := z₀) hμ hL
    (ψ := fun s ↦ 1 - Real.exp (-s)) (by fun_prop)
  let Mz := |qhwzZFormula a b μ z₀ sz|
  let Mh := Real.sqrt (h₀ ^ 2 + 2 * C₁)
  let Mw := Real.sqrt (w₀ ^ 2 + 2 * C₂)
  refine ⟨max Mz (max Mh Mw), le_max_of_le_left (abs_nonneg _), ?_⟩
  intro T q h w z hsol hqK t ht
  have hLu : ∀ τ ∈ Ico 0 T, ∀ s ∈ uIcc μ (q τ), abKernelFactor a s ≠ 0 :=
    fun τ hτ s hs ↦ hL s (uIcc_subset_Icc hμ (hqK τ hτ) hs)
  have hzt : |z t| ≤ Mz := by
    rw [isQHWZSol_z_eq hsol (fun τ hτ ↦ hL (q τ) (hqK τ hτ)) t ht]; exact hMz (hqK t ht)
  have hht : |h t| ≤ Mh := by
    simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt (show h t ^ 2 ≤ h₀ ^ 2 + 2 * C₁ by
      rw [isQHWZSol_h_sq_eq hsol hLu t ht]
      linarith [le_abs_self (∫ s in μ..q t, (1 + Real.exp (-s)) * qhwzAuxF a b μ z₀ s),
        hC₁ (q t) (hqK t ht)])
  have hwt : |w t| ≤ Mw := by
    simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt (show w t ^ 2 ≤ w₀ ^ 2 + 2 * C₂ by
      rw [isQHWZSol_w_sq_eq hsol hLu t ht]
      linarith [le_abs_self (∫ s in μ..q t, (1 - Real.exp (-s)) * qhwzAuxF a b μ z₀ s),
        hC₂ (q t) (hqK t ht)])
  exact ⟨hht.trans (le_trans (le_max_left _ _) (le_max_right _ _)),
    hwt.trans (le_trans (le_max_right _ _) (le_max_right _ _)), hzt.trans (le_max_left _ _)⟩

private lemma abKernelFactor_bounds_of_nonneg (a : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    min (1 - a) (2 * a) ≤ abKernelFactor a s ∧ abKernelFactor a s ≤ max (1 - a) (2 * a) := by
  let θ := Real.exp (-2 * s)
  have hθ0 : 0 ≤ θ := (Real.exp_pos _).le
  have hθ1 : 0 ≤ 1 - θ := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have hconv : abKernelFactor a s = (1 - θ) * (1 - a) + θ * (2 * a) := by
    dsimp [θ]; rw [abKernelFactor_def]; ring
  rw [hconv]
  constructor
  · calc min (1 - a) (2 * a)
        = (1 - θ) * min (1 - a) (2 * a) + θ * min (1 - a) (2 * a) := by ring
      _ ≤ (1 - θ) * (1 - a) + θ * (2 * a) :=
        add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hθ1)
          (mul_le_mul_of_nonneg_left (min_le_right _ _) hθ0)
  · calc (1 - θ) * (1 - a) + θ * (2 * a)
        ≤ (1 - θ) * max (1 - a) (2 * a) + θ * max (1 - a) (2 * a) :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hθ1)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hθ0)
      _ = max (1 - a) (2 * a) := by ring

private lemma integral_exp_neg_le_one {a₀ : ℝ} (ha₀ : 0 ≤ a₀) (b₀ : ℝ) :
    ∫ u in a₀..b₀, Real.exp (-u) ≤ 1 := by
  have hd : ∀ u ∈ uIcc a₀ b₀, HasDerivAt (fun s ↦ -Real.exp (-s)) (Real.exp (-u)) u :=
    fun u _ ↦ ((hasDerivAt_neg u).exp.neg).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_exp.comp continuous_neg).intervalIntegrable a₀ b₀)]
  have h1 : Real.exp (-a₀) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h2 : 0 < Real.exp (-b₀) := Real.exp_pos _
  linarith

/-- Global uniform boundedness of `h, w, z` along `0 ≤ q` when `a ∈ (0, 1)` and `0 ≤ μ`: here
`abKernelFactor a s ≥ min (1 - a) (2 * a) > 0` for all `s ≥ 0` and `qhwzAuxF` is exponentially
integrable on `[0, ∞)`. -/
theorem isQHWZSol_bounded_of_nonneg_of_mem_Ioo {a : ℝ} (ha : a ∈ Set.Ioo 0 1)
    (b : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) (h₀ w₀ z₀ : ℝ) :
    ∃ M ≥ 0, ∀ {T : ℝ} {q h w z : ℝ → ℝ},
      IsQHWZSol a b μ h₀ w₀ z₀ T q h w z →
      (∀ t ∈ Set.Ico 0 T, 0 ≤ q t) →
      ∀ t ∈ Set.Ico 0 T, |h t| ≤ M ∧ |w t| ≤ M ∧ |z t| ≤ M := by
  let m_a := min (1 - a) (2 * a)
  let M_a := max (1 - a) (2 * a)
  have hm_pos : 0 < m_a := lt_min (sub_pos.mpr ha.2) (by linarith [ha.1])
  have hM_pos : 0 < M_a := hm_pos.trans_le min_le_max
  let γ := (2 - b) / (2 * (1 - 3 * a))
  let Cz := max (|z₀| * Real.exp |3 * (2 - b) / 4|) (|z₀| * (M_a / m_a) ^ |γ|)
  have hCz_nn : 0 ≤ Cz := le_max_of_le_left (by positivity)
  let Cint := 2 * |2 - b| * Cz / m_a
  have hCint_nn : 0 ≤ Cint := div_nonneg (by positivity) hm_pos.le
  let Mh := Real.sqrt (h₀ ^ 2 + 2 * Cint)
  let Mw := Real.sqrt (w₀ ^ 2 + 2 * Cint)
  have hz_bound : ∀ s ≥ 0, |qhwzZFormula a b μ z₀ s| ≤ Cz := by
    intro s hs
    rw [qhwzZFormula_def]
    split_ifs with ha3
    · refine (le_of_eq (abs_mul z₀ _)).trans (le_trans ?_ (le_max_left _ _))
      rw [abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg z₀)
      have heμ0 : 0 ≤ Real.exp (-2 * μ) := (Real.exp_pos _).le
      have heμ1 : Real.exp (-2 * μ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hes0 : 0 ≤ Real.exp (-2 * s) := (Real.exp_pos _).le
      have hes1 : Real.exp (-2 * s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hdiff : |Real.exp (-2 * μ) - Real.exp (-2 * s)| ≤ 1 :=
        abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      calc (3 * (2 - b) / 4) * (Real.exp (-2 * μ) - Real.exp (-2 * s))
          ≤ |(3 * (2 - b) / 4) * (Real.exp (-2 * μ) - Real.exp (-2 * s))| := le_abs_self _
        _ = |3 * (2 - b) / 4| * |Real.exp (-2 * μ) - Real.exp (-2 * s)| := abs_mul _ _
        _ ≤ |3 * (2 - b) / 4| * 1 := mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
        _ = |3 * (2 - b) / 4| := mul_one _
    · have hs_b := abKernelFactor_bounds_of_nonneg a hs
      have hμ_b := abKernelFactor_bounds_of_nonneg a hμ
      have hLs_pos : 0 < abKernelFactor a s := hm_pos.trans_le hs_b.1
      have hLμ_pos : 0 < abKernelFactor a μ := hm_pos.trans_le hμ_b.1
      let r := abKernelFactor a s / abKernelFactor a μ
      have hr_pos : 0 < r := div_pos hLs_pos hLμ_pos
      have hr_le : r ≤ M_a / m_a := by
        dsimp [r]; gcongr
        · exact hs_b.2
        · exact hμ_b.1
      have hinv_le : r⁻¹ ≤ M_a / m_a := by
        dsimp [r]; rw [inv_div]; gcongr
        · exact hμ_b.2
        · exact hs_b.1
      have hrpow_le : r ^ γ ≤ (M_a / m_a) ^ |γ| := by
        rcases le_or_gt 0 γ with hγ | hγ
        · rw [abs_of_nonneg hγ]
          exact Real.rpow_le_rpow hr_pos.le hr_le hγ
        · rw [abs_of_neg hγ]
          have hinv_rpow : r ^ γ = (r⁻¹) ^ (-γ) := by
            rw [Real.inv_rpow hr_pos.le, ← Real.rpow_neg hr_pos.le, neg_neg]
          rw [hinv_rpow]
          exact Real.rpow_le_rpow (inv_pos.mpr hr_pos).le hinv_le (neg_nonneg.mpr hγ.le)
      refine (le_of_eq (abs_mul z₀ _)).trans (le_trans ?_ (le_max_right _ _))
      rw [abs_of_pos (Real.rpow_pos_of_pos hr_pos γ)]
      exact mul_le_mul_of_nonneg_left hrpow_le (abs_nonneg z₀)
  have hf_bound : ∀ u ≥ 0, |qhwzAuxF a b μ z₀ u| ≤ (|2 - b| * Cz / m_a) * Real.exp (-u) := by
    intro u hu
    have hu_b := abKernelFactor_bounds_of_nonneg a hu
    have hLu_pos : 0 < abKernelFactor a u := hm_pos.trans_le hu_b.1
    rw [qhwzAuxF_def, abs_div, abs_mul, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _),
      abs_of_pos hLu_pos]
    have hnum_le : |2 - b| * |qhwzZFormula a b μ z₀ u| * Real.exp (-u) ≤
        |2 - b| * Cz * Real.exp (-u) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hz_bound u hu) (abs_nonneg _)) (Real.exp_pos _).le
    calc |2 - b| * |qhwzZFormula a b μ z₀ u| * Real.exp (-u) / abKernelFactor a u
        ≤ (|2 - b| * Cz * Real.exp (-u)) / m_a := by
          gcongr; exact hu_b.1
      _ = (|2 - b| * Cz / m_a) * Real.exp (-u) := by ring
  have hint_bound : ∀ (ψ : ℝ → ℝ), Continuous ψ → (∀ u ≥ 0, |ψ u| ≤ 2) →
      ∀ s ≥ 0, |∫ u in μ..s, ψ u * qhwzAuxF a b μ z₀ u| ≤ Cint := by
    intro ψ _ hψ_le s hs
    have hpt : ∀ u ≥ 0, ‖ψ u * qhwzAuxF a b μ z₀ u‖ ≤ Cint * Real.exp (-u) := by
      intro u hu
      rw [Real.norm_eq_abs, abs_mul]
      calc |ψ u| * |qhwzAuxF a b μ z₀ u|
          ≤ 2 * ((|2 - b| * Cz / m_a) * Real.exp (-u)) :=
            mul_le_mul (hψ_le u hu) (hf_bound u hu) (abs_nonneg _) (by positivity)
        _ = Cint * Real.exp (-u) := by dsimp [Cint]; ring
    let a₀ := min μ s
    let b₀ := max μ s
    have ha₀ : 0 ≤ a₀ := le_min hμ hs
    have hab : a₀ ≤ b₀ := min_le_max
    have hmaj_int : IntervalIntegrable (fun u ↦ Cint * Real.exp (-u)) volume a₀ b₀ :=
      (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).intervalIntegrable a₀ b₀
    have hab_bound : ‖∫ u in a₀..b₀, ψ u * qhwzAuxF a b μ z₀ u‖ ≤ Cint := by
      calc ‖∫ u in a₀..b₀, ψ u * qhwzAuxF a b μ z₀ u‖
          ≤ ∫ u in a₀..b₀, Cint * Real.exp (-u) :=
            intervalIntegral.norm_integral_le_of_norm_le hab
              (Eventually.of_forall fun u hu ↦ hpt u (ha₀.trans hu.1.le)) hmaj_int
        _ = Cint * ∫ u in a₀..b₀, Real.exp (-u) := intervalIntegral.integral_const_mul _ _
        _ ≤ Cint * 1 := mul_le_mul_of_nonneg_left (integral_exp_neg_le_one ha₀ b₀) hCint_nn
        _ = Cint := mul_one _
    rcases le_total μ s with hμs | hsμ
    · simpa [Real.norm_eq_abs, a₀, b₀, min_eq_left hμs, max_eq_right hμs] using hab_bound
    · rw [intervalIntegral.integral_symm, abs_neg]
      simpa [Real.norm_eq_abs, a₀, b₀, min_eq_right hsμ, max_eq_left hsμ] using hab_bound
  refine ⟨max Cz (max Mh Mw), le_max_of_le_left hCz_nn, ?_⟩
  intro T q h w z hsol hq_nn t ht
  have hLu : ∀ τ ∈ Ico 0 T, ∀ s ∈ uIcc μ (q τ), abKernelFactor a s ≠ 0 := by
    intro τ hτ s hs
    have hs0 : 0 ≤ s := (le_min hμ (hq_nn τ hτ)).trans hs.1
    exact (hm_pos.trans_le (abKernelFactor_bounds_of_nonneg a hs0).1).ne'
  have hzt : |z t| ≤ Cz := by
    rw [isQHWZSol_z_eq hsol (fun τ hτ ↦ hLu τ hτ (q τ) right_mem_uIcc) t ht]
    exact hz_bound (q t) (hq_nn t ht)
  have hb1 : |∫ u in μ..q t, (1 + Real.exp (-u)) * qhwzAuxF a b μ z₀ u| ≤ Cint := by
    refine hint_bound (fun u ↦ 1 + Real.exp (-u)) (by fun_prop) (fun u hu ↦ ?_) (q t) (hq_nn t ht)
    rw [abs_of_pos (by positivity)]
    linarith [Real.exp_le_one_iff.mpr (show -u ≤ 0 by linarith)]
  have hb2 : |∫ u in μ..q t, (1 - Real.exp (-u)) * qhwzAuxF a b μ z₀ u| ≤ Cint := by
    refine hint_bound (fun u ↦ 1 - Real.exp (-u)) (by fun_prop) (fun u hu ↦ ?_) (q t) (hq_nn t ht)
    have he0 : 0 < Real.exp (-u) := Real.exp_pos _
    have he1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [abs_le]; constructor <;> linarith
  have hht : |h t| ≤ Mh := by
    have hsq : h t ^ 2 ≤ h₀ ^ 2 + 2 * Cint := by
      rw [isQHWZSol_h_sq_eq hsol hLu t ht]
      linarith [le_abs_self (∫ s in μ..q t, (1 + Real.exp (-s)) * qhwzAuxF a b μ z₀ s)]
    simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq
  have hwt : |w t| ≤ Mw := by
    have hsq : w t ^ 2 ≤ w₀ ^ 2 + 2 * Cint := by
      rw [isQHWZSol_w_sq_eq hsol hLu t ht]
      linarith [le_abs_self (∫ s in μ..q t, (1 - Real.exp (-s)) * qhwzAuxF a b μ z₀ s)]
    simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq
  exact ⟨hht.trans (le_trans (le_max_left _ _) (le_max_right _ _)),
    hwt.trans (le_trans (le_max_right _ _) (le_max_right _ _)),
    hzt.trans (le_max_left _ _)⟩

/-! ## 5. Smooth Ordered `4 × 4` Two-Peakon System -/

/-- Smooth right-hand side for `q₁'` in the ordered (`q₁ < q₂`) two-peakon ODE system, obtained by
replacing `|q₁ - q₂|` with `q₂ - q₁`. -/
def orderedTwoPeakonQ1RHS (a q₁ q₂ p₁ p₂ : ℝ) : ℝ :=
  (1 - a) * p₁ ^ 2 + 2 * p₁ * p₂ * Real.exp (-(q₂ - q₁)) +
    (1 - 3 * a) * p₂ ^ 2 * Real.exp (-2 * (q₂ - q₁))

theorem orderedTwoPeakonQ1RHS_def (a q₁ q₂ p₁ p₂ : ℝ) :
    orderedTwoPeakonQ1RHS a q₁ q₂ p₁ p₂ =
      (1 - a) * p₁ ^ 2 + 2 * p₁ * p₂ * Real.exp (-(q₂ - q₁)) +
        (1 - 3 * a) * p₂ ^ 2 * Real.exp (-2 * (q₂ - q₁)) := by rfl

/-- Smooth right-hand side for `q₂'` in the ordered (`q₁ < q₂`) two-peakon ODE system, obtained by
replacing `|q₁ - q₂|` with `q₂ - q₁`. -/
def orderedTwoPeakonQ2RHS (a q₁ q₂ p₁ p₂ : ℝ) : ℝ :=
  (1 - a) * p₂ ^ 2 + 2 * p₁ * p₂ * Real.exp (-(q₂ - q₁)) +
    (1 - 3 * a) * p₁ ^ 2 * Real.exp (-2 * (q₂ - q₁))

theorem orderedTwoPeakonQ2RHS_def (a q₁ q₂ p₁ p₂ : ℝ) :
    orderedTwoPeakonQ2RHS a q₁ q₂ p₁ p₂ =
      (1 - a) * p₂ ^ 2 + 2 * p₁ * p₂ * Real.exp (-(q₂ - q₁)) +
        (1 - 3 * a) * p₁ ^ 2 * Real.exp (-2 * (q₂ - q₁)) := by rfl

/-- Smooth right-hand side for `p₁'` in the ordered (`q₁ < q₂`) two-peakon ODE system, obtained by
replacing `|q₁ - q₂|` with `q₂ - q₁` and `scalarSgn (q₂ - q₁)` with `1`. -/
def orderedTwoPeakonP1RHS (b q₁ q₂ p₁ p₂ : ℝ) : ℝ :=
  (2 - b) * p₁ * p₂ * Real.exp (-(q₂ - q₁)) * (p₁ + p₂ * Real.exp (-(q₂ - q₁)))

theorem orderedTwoPeakonP1RHS_def (b q₁ q₂ p₁ p₂ : ℝ) :
    orderedTwoPeakonP1RHS b q₁ q₂ p₁ p₂ =
      (2 - b) * p₁ * p₂ * Real.exp (-(q₂ - q₁)) * (p₁ + p₂ * Real.exp (-(q₂ - q₁))) := by rfl

/-- Smooth right-hand side for `p₂'` in the ordered (`q₁ < q₂`) two-peakon ODE system, obtained by
replacing `|q₁ - q₂|` with `q₂ - q₁` and `scalarSgn (q₁ - q₂)` with `-1`. -/
def orderedTwoPeakonP2RHS (b q₁ q₂ p₁ p₂ : ℝ) : ℝ :=
  -(2 - b) * p₁ * p₂ * Real.exp (-(q₂ - q₁)) * (p₁ * Real.exp (-(q₂ - q₁)) + p₂)

theorem orderedTwoPeakonP2RHS_def (b q₁ q₂ p₁ p₂ : ℝ) :
    orderedTwoPeakonP2RHS b q₁ q₂ p₁ p₂ =
      -(2 - b) * p₁ * p₂ * Real.exp (-(q₂ - q₁)) * (p₁ * Real.exp (-(q₂ - q₁)) + p₂) := by rfl

/-- Classical two-sided differentiable solution of the smooth ordered `4 × 4` two-peakon ODE system
on a time set `I ⊆ ℝ`. -/
def IsOrderedTwoPeakonSol (a b : ℝ) (I : Set ℝ) (q₁ q₂ p₁ p₂ : ℝ → ℝ) : Prop :=
  ∀ t ∈ I, HasDerivAt q₁ (orderedTwoPeakonQ1RHS a (q₁ t) (q₂ t) (p₁ t) (p₂ t)) t ∧
    HasDerivAt q₂ (orderedTwoPeakonQ2RHS a (q₁ t) (q₂ t) (p₁ t) (p₂ t)) t ∧
    HasDerivAt p₁ (orderedTwoPeakonP1RHS b (q₁ t) (q₂ t) (p₁ t) (p₂ t)) t ∧
    HasDerivAt p₂ (orderedTwoPeakonP2RHS b (q₁ t) (q₂ t) (p₁ t) (p₂ t)) t

theorem isOrderedTwoPeakonSol_def (a b : ℝ) (I : Set ℝ) (q₁ q₂ p₁ p₂ : ℝ → ℝ) :
    IsOrderedTwoPeakonSol a b I q₁ q₂ p₁ p₂ =
      (∀ t ∈ I, HasDerivAt q₁ (orderedTwoPeakonQ1RHS a (q₁ t) (q₂ t) (p₁ t) (p₂ t)) t ∧
        HasDerivAt q₂ (orderedTwoPeakonQ2RHS a (q₁ t) (q₂ t) (p₁ t) (p₂ t)) t ∧
        HasDerivAt p₁ (orderedTwoPeakonP1RHS b (q₁ t) (q₂ t) (p₁ t) (p₂ t)) t ∧
        HasDerivAt p₂ (orderedTwoPeakonP2RHS b (q₁ t) (q₂ t) (p₁ t) (p₂ t)) t) := by rfl

@[simp, grind =]
theorem isOrderedTwoPeakonSol_iff {a b : ℝ} {I : Set ℝ} {q₁ q₂ p₁ p₂ : ℝ → ℝ} :
    IsOrderedTwoPeakonSol a b I q₁ q₂ p₁ p₂ ↔
      ∀ t ∈ I, HasDerivAt q₁ (orderedTwoPeakonQ1RHS a (q₁ t) (q₂ t) (p₁ t) (p₂ t)) t ∧
        HasDerivAt q₂ (orderedTwoPeakonQ2RHS a (q₁ t) (q₂ t) (p₁ t) (p₂ t)) t ∧
        HasDerivAt p₁ (orderedTwoPeakonP1RHS b (q₁ t) (q₂ t) (p₁ t) (p₂ t)) t ∧
        HasDerivAt p₂ (orderedTwoPeakonP2RHS b (q₁ t) (q₂ t) (p₁ t) (p₂ t)) t := by rfl

/-- Restricting a solution of the smooth ordered two-peakon system from `I` to `J ⊆ I`. -/
theorem IsOrderedTwoPeakonSol.mono {a b : ℝ} {I J : Set ℝ} {q₁ q₂ p₁ p₂ : ℝ → ℝ}
    (h : IsOrderedTwoPeakonSol a b I q₁ q₂ p₁ p₂) (hJI : J ⊆ I) :
    IsOrderedTwoPeakonSol a b J q₁ q₂ p₁ p₂ := fun t ht ↦ h t (hJI ht)

/-- On any time set `I` where `q₁(t) < q₂(t)` holds, every solution of the smooth ordered two-peakon
system is a classical solution of `Papers.arxiv_2002_00399.IsTwoPeakonODESol`. -/
theorem isTwoPeakonODESol_of_isOrderedTwoPeakonSol {a b : ℝ} {I : Set ℝ} {q₁ q₂ p₁ p₂ : ℝ → ℝ}
    (h : IsOrderedTwoPeakonSol a b I q₁ q₂ p₁ p₂) (hlt : ∀ t ∈ I, q₁ t < q₂ t) :
    IsTwoPeakonODESol a b I q₁ q₂ p₁ p₂ := by
  rw [isTwoPeakonODESol_iff]
  intro t ht
  obtain ⟨hdq₁, hdq₂, hdp₁, hdp₂⟩ := h t ht
  have hqt : q₁ t < q₂ t := hlt t ht
  have habs : |q₁ t - q₂ t| = q₂ t - q₁ t := by rw [abs_of_neg (sub_neg.mpr hqt)]; ring
  refine ⟨hdq₁.congr_deriv ?_, hdq₂.congr_deriv ?_, hdp₁.congr_deriv ?_, hdp₂.congr_deriv ?_⟩
  · rw [orderedTwoPeakonQ1RHS_def, twoPeakonQ1RHS_def, habs]
  · rw [orderedTwoPeakonQ2RHS_def, twoPeakonQ2RHS_def, habs]
  · rw [orderedTwoPeakonP1RHS_def, twoPeakonP1RHS_def, ODE.scalarSgn_of_pos (sub_pos.mpr hqt), habs]
    ring
  · rw [orderedTwoPeakonP2RHS_def, twoPeakonP2RHS_def, ODE.scalarSgn_of_neg (sub_neg.mpr hqt), habs]
    ring

/-- Every solution `(q₁, q₂, p₁, p₂)` of the smooth ordered two-peakon system on `[0, T)` induces a
solution `(q₂ - q₁, p₂ - p₁, p₁ + p₂, p₁ p₂)` of `Papers.arxiv_2002_00399.IsQHWZSol` on `[0, T)`
without requiring `q₁(t) < q₂(t)`. -/
theorem isQHWZSol_of_isOrderedTwoPeakonSol {a b T : ℝ} {q₁ q₂ p₁ p₂ : ℝ → ℝ}
    (hT : 0 < T) (hode : IsOrderedTwoPeakonSol a b (Set.Ico 0 T) q₁ q₂ p₁ p₂) :
    IsQHWZSol a b (q₂ 0 - q₁ 0) (p₂ 0 - p₁ 0) (p₁ 0 + p₂ 0) (p₁ 0 * p₂ 0) T
      (fun t ↦ q₂ t - q₁ t) (fun t ↦ p₂ t - p₁ t)
      (fun t ↦ p₁ t + p₂ t) (fun t ↦ p₁ t * p₂ t) := by
  rw [isQHWZSol_iff]
  refine ⟨hT, rfl, rfl, rfl, rfl, fun t ht ↦ ?_⟩
  obtain ⟨hdq₁, hdq₂, hdp₁, hdp₂⟩ := hode t ht
  have hexp_sq : Real.exp (-(q₂ t - q₁ t)) * Real.exp (-(q₂ t - q₁ t)) =
      Real.exp (-2 * (q₂ t - q₁ t)) := by
    rw [← Real.exp_add]; congr 1; ring
  refine ⟨(hdq₂.sub hdq₁).hasDerivWithinAt.congr_deriv ?_,
    (hdp₂.sub hdp₁).hasDerivWithinAt.congr_deriv ?_,
    (hdp₁.add hdp₂).hasDerivWithinAt.congr_deriv ?_,
    (hdp₁.mul hdp₂).hasDerivWithinAt.congr_deriv ?_⟩
  · rw [orderedTwoPeakonQ2RHS_def, orderedTwoPeakonQ1RHS_def, abKernelFactor_def]; ring
  · rw [orderedTwoPeakonP2RHS_def, orderedTwoPeakonP1RHS_def]; ring
  · rw [orderedTwoPeakonP1RHS_def, orderedTwoPeakonP2RHS_def]; ring
  · rw [orderedTwoPeakonP1RHS_def, orderedTwoPeakonP2RHS_def]
    linear_combination (2 - b) * (p₂ t - p₁ t) * (p₁ t + p₂ t) * (p₁ t * p₂ t) * hexp_sq

private def orderedPeakonVecField (a b : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  packFin4
    (orderedTwoPeakonQ1RHS a (x 0) (x 1) (x 2) (x 3))
    (orderedTwoPeakonQ2RHS a (x 0) (x 1) (x 2) (x 3))
    (orderedTwoPeakonP1RHS b (x 0) (x 1) (x 2) (x 3))
    (orderedTwoPeakonP2RHS b (x 0) (x 1) (x 2) (x 3))

private lemma contDiff_orderedPeakonVecField (a b : ℝ) :
    ContDiff ℝ ∞ (orderedPeakonVecField a b) := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · change ContDiff ℝ ∞
      (fun x : Fin 4 → ℝ ↦ (1 - a) * x 2 ^ 2 + 2 * x 2 * x 3 * Real.exp (-(x 1 - x 0)) +
        (1 - 3 * a) * x 3 ^ 2 * Real.exp (-2 * (x 1 - x 0)))
    fun_prop
  · change ContDiff ℝ ∞
      (fun x : Fin 4 → ℝ ↦ (1 - a) * x 3 ^ 2 + 2 * x 2 * x 3 * Real.exp (-(x 1 - x 0)) +
        (1 - 3 * a) * x 2 ^ 2 * Real.exp (-2 * (x 1 - x 0)))
    fun_prop
  · change ContDiff ℝ ∞
      (fun x : Fin 4 → ℝ ↦
        (2 - b) * x 2 * x 3 * Real.exp (-(x 1 - x 0)) * (x 2 + x 3 * Real.exp (-(x 1 - x 0))))
    fun_prop
  · change ContDiff ℝ ∞
      (fun x : Fin 4 → ℝ ↦
        -(2 - b) * x 2 * x 3 * Real.exp (-(x 1 - x 0)) * (x 2 * Real.exp (-(x 1 - x 0)) + x 3))
    fun_prop

/-- Overlap uniqueness on `[0, min T₁ T₂)` for solutions of
`Papers.arxiv_2002_00399.IsOrderedTwoPeakonSol`
sharing the same initial state at `t = 0`. -/
theorem isOrderedTwoPeakonSol_eqOn_Ico {a b T₁ T₂ : ℝ} {q₁ q₂ p₁ p₂ r₁ r₂ s₁ s₂ : ℝ → ℝ}
    (hT₁ : 0 < T₁) (hT₂ : 0 < T₂)
    (h₁ : IsOrderedTwoPeakonSol a b (Set.Ico 0 T₁) q₁ q₂ p₁ p₂)
    (h₂ : IsOrderedTwoPeakonSol a b (Set.Ico 0 T₂) r₁ r₂ s₁ s₂)
    (hq₁0 : q₁ 0 = r₁ 0) (hq₂0 : q₂ 0 = r₂ 0) (hp₁0 : p₁ 0 = s₁ 0) (hp₂0 : p₂ 0 = s₂ 0) :
    Set.EqOn q₁ r₁ (Set.Ico 0 (min T₁ T₂)) ∧ Set.EqOn q₂ r₂ (Set.Ico 0 (min T₁ T₂)) ∧
      Set.EqOn p₁ s₁ (Set.Ico 0 (min T₁ T₂)) ∧ Set.EqOn p₂ s₂ (Set.Ico 0 (min T₁ T₂)) := by
  have heq := eqOn_Ico_fin4_of_contDiff (contDiff_orderedPeakonVecField a b) hT₁ hT₂
    (x₁ := fun t ↦ packFin4 (q₁ t) (q₂ t) (p₁ t) (p₂ t))
    (x₂ := fun t ↦ packFin4 (r₁ t) (r₂ t) (s₁ t) (s₂ t))
    (by ext i; fin_cases i <;> simp [hq₁0, hq₂0, hp₁0, hp₂0])
    (fun t ht i ↦ by
      obtain ⟨dq₁, dq₂, dp₁, dp₂⟩ := h₁ t ht
      fin_cases i; exacts [dq₁.hasDerivWithinAt, dq₂.hasDerivWithinAt, dp₁.hasDerivWithinAt,
        dp₂.hasDerivWithinAt])
    (fun t ht i ↦ by
      obtain ⟨dr₁, dr₂, ds₁, ds₂⟩ := h₂ t ht
      fin_cases i; exacts [dr₁.hasDerivWithinAt, dr₂.hasDerivWithinAt, ds₁.hasDerivWithinAt,
        ds₂.hasDerivWithinAt])
  exact ⟨fun t ht ↦ congrFun (heq ht) 0, fun t ht ↦ congrFun (heq ht) 1,
    fun t ht ↦ congrFun (heq ht) 2, fun t ht ↦ congrFun (heq ht) 3⟩

/-- Maximal smooth flow dichotomy for the ordered `4 × 4` two-peakon ODE system: from any initial
state `(q₁₀, q₂₀, p₁₀, p₂₀)`, there exists `δ > 0` such that either a `C^∞` solution exists on
`(-δ, ∞)` or there is `T_max > 0` carrying a `C^∞` solution on `(-δ, T_max)` with
`|q₁(t)| + |q₂(t)| + |p₁(t)| + |p₂(t)| → +∞` as `t → T_max⁻`. -/
theorem exists_maximal_orderedTwoPeakonSol (a b q₁₀ q₂₀ p₁₀ p₂₀ : ℝ) :
    (∃ δ > 0, ∃ q₁ q₂ p₁ p₂ : ℝ → ℝ,
      q₁ 0 = q₁₀ ∧ q₂ 0 = q₂₀ ∧ p₁ 0 = p₁₀ ∧ p₂ 0 = p₂₀ ∧
      ContDiffOn ℝ ∞ q₁ (Set.Ioi (-δ)) ∧ ContDiffOn ℝ ∞ q₂ (Set.Ioi (-δ)) ∧
      ContDiffOn ℝ ∞ p₁ (Set.Ioi (-δ)) ∧ ContDiffOn ℝ ∞ p₂ (Set.Ioi (-δ)) ∧
      IsOrderedTwoPeakonSol a b (Set.Ioi (-δ)) q₁ q₂ p₁ p₂) ∨
    (∃ δ > 0, ∃ T_max > 0, ∃ q₁ q₂ p₁ p₂ : ℝ → ℝ,
      q₁ 0 = q₁₀ ∧ q₂ 0 = q₂₀ ∧ p₁ 0 = p₁₀ ∧ p₂ 0 = p₂₀ ∧
      ContDiffOn ℝ ∞ q₁ (Set.Ioo (-δ) T_max) ∧ ContDiffOn ℝ ∞ q₂ (Set.Ioo (-δ) T_max) ∧
      ContDiffOn ℝ ∞ p₁ (Set.Ioo (-δ) T_max) ∧ ContDiffOn ℝ ∞ p₂ (Set.Ioo (-δ) T_max) ∧
      IsOrderedTwoPeakonSol a b (Set.Ioo (-δ) T_max) q₁ q₂ p₁ p₂ ∧
      Tendsto (fun t ↦ |q₁ t| + |q₂ t| + |p₁ t| + |p₂ t|) (𝓝[<] T_max) atTop) := by
  rcases exists_maximal_smooth_flow_fin4 (contDiff_orderedPeakonVecField a b)
      (packFin4 q₁₀ q₂₀ p₁₀ p₂₀) with
    ⟨δ, hδ, x, hx0, hsmooth, hderiv⟩ | ⟨δ, hδ, T_max, hT_max, x, hx0, hsmooth, hderiv, hblow⟩
  · left
    rw [contDiffOn_pi] at hsmooth
    refine ⟨δ, hδ, fun t ↦ x t 0, fun t ↦ x t 1, fun t ↦ x t 2, fun t ↦ x t 3,
      congrFun hx0 0, congrFun hx0 1, congrFun hx0 2, congrFun hx0 3,
      hsmooth 0, hsmooth 1, hsmooth 2, hsmooth 3, fun t ht ↦ ?_⟩
    have hd := hasDerivAt_pi.mp (hderiv t ht)
    exact ⟨hd 0, hd 1, hd 2, hd 3⟩
  · right
    rw [contDiffOn_pi] at hsmooth
    refine ⟨δ, hδ, T_max, hT_max, fun t ↦ x t 0, fun t ↦ x t 1, fun t ↦ x t 2, fun t ↦ x t 3,
      congrFun hx0 0, congrFun hx0 1, congrFun hx0 2, congrFun hx0 3,
      hsmooth 0, hsmooth 1, hsmooth 2, hsmooth 3, fun t ht ↦ ?_, hblow⟩
    have hd := hasDerivAt_pi.mp (hderiv t ht)
    exact ⟨hd 0, hd 1, hd 2, hd 3⟩

end Papers.arxiv_2002_00399
