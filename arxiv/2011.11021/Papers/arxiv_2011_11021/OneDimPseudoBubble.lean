module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adem Kaya, "Application of adapted-bubbles
   to the Helmholtz equation with large wave numbers in 2d", arXiv:2011.11021,
   https://arxiv.org/abs/2011.11021, DOI: https://doi.org/10.4208/nmtma.OA-2022-0083. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2011_11021.OneDimFEMStencil
public import Papers.arxiv_2011_11021.OneDimRFB
public import Papers.arxiv_2011_11021.OneDimRFBExact

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# 1D Midpoint Tent Pseudo-Bubbles, Condensed Stencil, and Pollution Thresholds

This module formalizes the continuous piecewise-linear midpoint tent pseudo-bubble, its exact
element stiffness/mass/cross integrals, the Galerkin Ritz midpoint height $\alpha_1$, condensed
two-element variational assembly of the 1D pseudo-bubble stencil, plane-wave truncation bounds,
and sharp pollution-reduction threshold equivalences from Sections 3.2–3.3 of Adem Kaya,
*Application of adapted-bubbles to the Helmholtz equation with large wave numbers in 2d*
(`arXiv:2011.11021v2`), under standard Lean axioms.

## Main declarations

* `tentBubble1D`, `tentBubble1D_elem_integrals`, `pseudoBubbleAlpha1`,
  `pseudoBubbleAlpha1_galerkin_iff`: continuous piecewise-linear midpoint tent pseudo-bubble,
  exact stiffness/mass/cross element integrals, and unique Galerkin Ritz characterization of
  $\alpha_1$.
* `pseudoBubbleStencilDiscrete1D`, `pseudoBubbleStencil1D`,
  `twoElem_pseudoBubble_pairing_eq_stencil`: condensed two-element variational assembly of the
  1D pseudo-bubble stencil.
* `pseudoBubbleCoeffC4`, `pseudoBubbleCoeffC6`, `pseudoBubbleStencil1D_sin_truncation_bound`,
  `pseudoBubbleStencil1D_sin_truncation_isBigO`, `pseudoBubbleCoeffC4_abs_lt_iff`,
  `pseudoBubbleCoeffC4_eq_zero_iff`, `pseudoBubbleStencil1D_fourthOrder_at_sqrt3`,
  `pseudoBubbleCoeffC6_abs_lt_iff`, `oneDim_pseudoBubble_intended_witness`: plane-wave truncation
  expansion, explicit uniform bound, sharp iff threshold equivalences ($c h < \sqrt{15/2}$,
  $c h = \sqrt{3}$, $c h < \sqrt{57/16}$), and joint non-vacuity verification on the 1D domain.

## Source correspondence

* Sections 3.2–3.3 (Eqs. (13)–(16)): midpoint tent pseudo-bubble, Ritz height, condensed
  finite-difference stencil, and pollution-reduction threshold analysis.
-/

public section

open scoped Topology
open Filter

namespace Papers.arxiv_2011_11021

/-! ### 1. 1D Midpoint Tent Pseudo-Bubble, Ritz Height, and Condensed Stencil -/

/-- Continuous piecewise-linear midpoint tent basis function $b^T(x)$ supported on $[a, a + h]$
with peak height $1$ at the midpoint $a + h / 2$:
$b^T(x) = \max(0, 1 - |2 (x - a) / h - 1|)$. -/
noncomputable def tentBubble1D (a h x : ℝ) : ℝ :=
  max 0 (1 - |2 * (x - a) / h - 1|)

theorem tentBubble1D_def (a h x : ℝ) :
    tentBubble1D a h x = max 0 (1 - |2 * (x - a) / h - 1|) := by
  rfl

theorem continuous_tentBubble1D (a h : ℝ) :
    Continuous (tentBubble1D a h) := by
  change Continuous (fun x ↦ max 0 (1 - |2 * (x - a) / h - 1|))
  fun_prop

theorem tentBubble1D_nonneg (a h x : ℝ) :
    0 ≤ tentBubble1D a h x :=
  le_max_left _ _

theorem tentBubble1D_le_one (a h x : ℝ) :
    tentBubble1D a h x ≤ 1 := by
  rw [tentBubble1D_def]
  exact max_le zero_le_one (sub_le_self 1 (abs_nonneg _))

theorem tentBubble1D_endpoints {a h : ℝ} (hh : h ≠ 0) :
    tentBubble1D a h a = 0 ∧ tentBubble1D a h (a + h) = 0 ∧
      tentBubble1D a h (a + h / 2) = 1 := by
  simp only [tentBubble1D_def, sub_self, mul_zero, zero_div, zero_sub, abs_neg, abs_one,
    max_self, add_sub_cancel_left]
  refine ⟨trivial, ?_, ?_⟩
  · have h2 : 2 * h / h - 1 = 1 := by field_simp [hh]; ring
    rw [h2, abs_one, sub_self, max_self]
  · have hm : 2 * (h / 2) / h - 1 = 0 := by field_simp [hh]; ring
    rw [hm, abs_zero, sub_zero, max_eq_right zero_le_one]

theorem tentBubble1D_eq_left {a h x : ℝ} (hh : 0 < h) (hxa : a ≤ x) (hxm : x ≤ a + h / 2) :
    tentBubble1D a h x = 2 * (x - a) / h := by
  rw [tentBubble1D_def]
  have hle : 2 * (x - a) / h - 1 ≤ 0 := by
    rw [sub_nonpos, div_le_one hh]
    linarith
  have hge0 : 0 ≤ 2 * (x - a) / h := div_nonneg (by linarith) hh.le
  rw [abs_of_nonpos hle, show 1 - -(2 * (x - a) / h - 1) = 2 * (x - a) / h by ring,
    max_eq_right hge0]

theorem tentBubble1D_eq_right {a h x : ℝ} (hh : 0 < h) (hxm : a + h / 2 ≤ x) (hxb : x ≤ a + h) :
    tentBubble1D a h x = 2 * (a + h - x) / h := by
  rw [tentBubble1D_def]
  have hge : 0 ≤ 2 * (x - a) / h - 1 := by
    rw [sub_nonneg, one_le_div hh]
    linarith
  have hge0 : 0 ≤ 2 * (a + h - x) / h := div_nonneg (by linarith) hh.le
  have hrew : 1 - (2 * (x - a) / h - 1) = 2 * (a + h - x) / h := by
    field_simp [hh.ne']
    ring
  rw [abs_of_nonneg hge, hrew, max_eq_right hge0]

private theorem deriv_tentBubble1D_left {a h x : ℝ} (hh : 0 < h)
    (hx : x ∈ Set.Ioo a (a + h / 2)) :
    HasDerivAt (tentBubble1D a h) (2 / h) x ∧ deriv (tentBubble1D a h) x = 2 / h := by
  have hmem : Set.Ioo a (a + h / 2) ∈ 𝓝 x := isOpen_Ioo.mem_nhds hx
  have heq : tentBubble1D a h =ᶠ[𝓝 x] fun y ↦ 2 * (y - a) / h :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Ioo a (a + h / 2), hmem,
      fun y hy ↦ tentBubble1D_eq_left hh hy.1.le hy.2.le⟩
  have hd : HasDerivAt (fun y ↦ 2 * (y - a) / h) (2 / h) x := by
    simpa [mul_div_assoc] using (((hasDerivAt_id x).sub_const a).const_mul 2).div_const h
  have hd' := hd.congr_of_eventuallyEq heq
  exact ⟨hd', hd'.deriv⟩

private theorem deriv_tentBubble1D_right {a h x : ℝ} (hh : 0 < h)
    (hx : x ∈ Set.Ioo (a + h / 2) (a + h)) :
    HasDerivAt (tentBubble1D a h) (-2 / h) x ∧ deriv (tentBubble1D a h) x = -2 / h := by
  have hmem : Set.Ioo (a + h / 2) (a + h) ∈ 𝓝 x := isOpen_Ioo.mem_nhds hx
  have heq : tentBubble1D a h =ᶠ[𝓝 x] fun y ↦ 2 * (a + h - y) / h :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Ioo (a + h / 2) (a + h), hmem,
      fun y hy ↦ tentBubble1D_eq_right hh hy.1.le hy.2.le⟩
  have hd : HasDerivAt (fun y ↦ 2 * (a + h - y) / h) (-2 / h) x := by
    have h1 : HasDerivAt (fun y ↦ a + h - y) (-1) x := (hasDerivAt_id x).const_sub (a + h)
    convert (h1.const_mul 2).div_const h using 1
    ring
  have hd' := hd.congr_of_eventuallyEq heq
  exact ⟨hd', hd'.deriv⟩

/-- Exact element integrals of the midpoint tent pseudo-bubble `tentBubble1D a h` on `[a, a + h]`
for $0 < h$: stiffness $\int (b^T)'^2 = 4 / h$, mass $\int (b^T)^2 = h / 3$, cross mass
$\int \psi_i b^T = h / 4$ ($i = 0, 1$), and gradient orthogonality $\int (b^T)' \psi_i' = 0$. -/
theorem tentBubble1D_elem_integrals {a h : ℝ} (hh : 0 < h) (i : Fin 2) :
    (∫ x in a..(a + h), deriv (tentBubble1D a h) x * deriv (tentBubble1D a h) x = 4 / h) ∧
      (∫ x in a..(a + h), tentBubble1D a h x * tentBubble1D a h x = h / 3) ∧
      (∫ x in a..(a + h), localShape1D a (a + h) i x * tentBubble1D a h x = h / 4) ∧
      (∫ x in a..(a + h), deriv (tentBubble1D a h) x * deriv (localShape1D a (a + h) i) x = 0) := by
  let m := a + h / 2
  have hlt1 : a ≤ m := by dsimp [m]; linarith
  have hlt2 : m ≤ a + h := by dsimp [m]; linarith
  have hgrad_sq : ∫ x in a..(a + h),
      deriv (tentBubble1D a h) x * deriv (tentBubble1D a h) x = 4 / h := by
    have hint1 : IntervalIntegrable
        (fun x ↦ deriv (tentBubble1D a h) x * deriv (tentBubble1D a h) x)
        MeasureTheory.volume a m := by
      refine (intervalIntegrable_const (c := (2 / h) * (2 / h))).congr_uIoo fun x hx ↦ ?_
      rw [Set.uIoo_of_le hlt1] at hx
      rw [(deriv_tentBubble1D_left hh hx).2]
    have hint2 : IntervalIntegrable
        (fun x ↦ deriv (tentBubble1D a h) x * deriv (tentBubble1D a h) x)
        MeasureTheory.volume m (a + h) := by
      refine (intervalIntegrable_const (c := (-2 / h) * (-2 / h))).congr_uIoo fun x hx ↦ ?_
      rw [Set.uIoo_of_le hlt2] at hx
      rw [(deriv_tentBubble1D_right hh hx).2]
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have hL : ∫ x in a..m, deriv (tentBubble1D a h) x * deriv (tentBubble1D a h) x =
        ∫ x in a..m, (2 / h) * (2 / h) := by
      refine intervalIntegral.integral_congr_Ioo_of_le hlt1 fun x hx ↦ ?_
      rw [(deriv_tentBubble1D_left hh hx).2]
    have hR : ∫ x in m..(a + h), deriv (tentBubble1D a h) x * deriv (tentBubble1D a h) x =
        ∫ x in m..(a + h), (-2 / h) * (-2 / h) := by
      refine intervalIntegral.integral_congr_Ioo_of_le hlt2 fun x hx ↦ ?_
      rw [(deriv_tentBubble1D_right hh hx).2]
    rw [hL, hR, intervalIntegral.integral_const, intervalIntegral.integral_const,
      smul_eq_mul, smul_eq_mul]
    dsimp [m]
    field_simp [hh.ne']
    ring
  have hmass_sq : ∫ x in a..(a + h), tentBubble1D a h x * tentBubble1D a h x = h / 3 := by
    have hcont : Continuous (fun x ↦ tentBubble1D a h x * tentBubble1D a h x) :=
      (continuous_tentBubble1D a h).mul (continuous_tentBubble1D a h)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable a m) (hcont.intervalIntegrable m (a + h))]
    have hL : ∫ x in a..m, tentBubble1D a h x * tentBubble1D a h x =
        ∫ x in a..m, (2 * (x - a) / h) * (2 * (x - a) / h) := by
      refine intervalIntegral.integral_congr_Ioo_of_le hlt1 fun x hx ↦ ?_
      rw [tentBubble1D_eq_left hh hx.1.le hx.2.le]
    have hR : ∫ x in m..(a + h), tentBubble1D a h x * tentBubble1D a h x =
        ∫ x in m..(a + h), (2 * (a + h - x) / h) * (2 * (a + h - x) / h) := by
      refine intervalIntegral.integral_congr_Ioo_of_le hlt2 fun x hx ↦ ?_
      rw [tentBubble1D_eq_right hh hx.1.le hx.2.le]
    have hL_val : ∫ x in a..m, (2 * (x - a) / h) * (2 * (x - a) / h) = h / 6 := by
      have hc : Continuous (fun x ↦ (2 * (x - a) / h) * (2 * (x - a) / h)) := by fun_prop
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x ↦ 4 * (x - a) ^ 3 / (3 * h ^ 2))
        (f' := fun x ↦ (2 * (x - a) / h) * (2 * (x - a) / h)) (fun x _ ↦ by
          have hlin : HasDerivAt (fun y ↦ y - a) 1 x := (hasDerivAt_id x).sub_const a
          have hd := (((hasDerivAt_pow 3 (x - a)).comp x hlin).const_mul 4).div_const (3 * h ^ 2)
          have hfn : (fun x ↦ 4 * ((fun x ↦ x ^ 3) ∘ (fun y ↦ y - a)) x / (3 * h ^ 2)) =
              fun x ↦ 4 * (x - a) ^ 3 / (3 * h ^ 2) := rfl
          rw [hfn] at hd
          refine hd.congr_deriv ?_
          norm_num; field_simp [hh.ne']; ring)
        (hc.intervalIntegrable a m)
      rw [hftc]
      dsimp [m]
      field_simp [hh.ne']
      ring
    have hR_val : ∫ x in m..(a + h), (2 * (a + h - x) / h) * (2 * (a + h - x) / h) = h / 6 := by
      have hc : Continuous (fun x ↦ (2 * (a + h - x) / h) * (2 * (a + h - x) / h)) := by fun_prop
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x ↦ -4 * (a + h - x) ^ 3 / (3 * h ^ 2))
        (f' := fun x ↦ (2 * (a + h - x) / h) * (2 * (a + h - x) / h)) (fun x _ ↦ by
          have hlin : HasDerivAt (fun y ↦ a + h - y) (-1) x := (hasDerivAt_id x).const_sub (a + h)
          have hd := (((hasDerivAt_pow 3 (a + h - x)).comp x hlin).const_mul (-4)).div_const
            (3 * h ^ 2)
          have hfn : (fun x ↦ -4 * ((fun x ↦ x ^ 3) ∘ (fun y ↦ a + h - y)) x / (3 * h ^ 2)) =
              fun x ↦ -4 * (a + h - x) ^ 3 / (3 * h ^ 2) := rfl
          rw [hfn] at hd
          refine hd.congr_deriv ?_
          norm_num; field_simp [hh.ne']; ring)
        (hc.intervalIntegrable m (a + h))
      rw [hftc]
      dsimp [m]
      field_simp [hh.ne']
      ring
    rw [hL, hR, hL_val, hR_val]
    ring
  have hcross : ∫ x in a..(a + h), localShape1D a (a + h) i x * tentBubble1D a h x = h / 4 := by
    have hcont : Continuous (fun x ↦ localShape1D a (a + h) i x * tentBubble1D a h x) :=
      ((contDiff_localShape1D a (a + h) i).continuous).mul (continuous_tentBubble1D a h)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable a m) (hcont.intervalIntegrable m (a + h))]
    fin_cases i
    · have hL : ∫ x in a..m, localShape1D a (a + h) 0 x * tentBubble1D a h x =
          ∫ x in a..m, ((a + h - x) / h) * (2 * (x - a) / h) := by
        refine intervalIntegral.integral_congr_Ioo_of_le hlt1 fun x hx ↦ ?_
        rw [localShape1D_zero, show a + h - a = h by ring,
          tentBubble1D_eq_left hh hx.1.le hx.2.le]
      have hR : ∫ x in m..(a + h), localShape1D a (a + h) 0 x * tentBubble1D a h x =
          ∫ x in m..(a + h), ((a + h - x) / h) * (2 * (a + h - x) / h) := by
        refine intervalIntegral.integral_congr_Ioo_of_le hlt2 fun x hx ↦ ?_
        rw [localShape1D_zero, show a + h - a = h by ring,
          tentBubble1D_eq_right hh hx.1.le hx.2.le]
      have hL_val : ∫ x in a..m, ((a + h - x) / h) * (2 * (x - a) / h) = h / 6 := by
        have hc : Continuous (fun x ↦ ((a + h - x) / h) * (2 * (x - a) / h)) := by fun_prop
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun x ↦ (x - a) ^ 2 * (3 * h - 2 * (x - a)) / (3 * h ^ 2))
          (f' := fun x ↦ ((a + h - x) / h) * (2 * (x - a) / h)) (fun x _ ↦ by
            have hlin : HasDerivAt (fun y ↦ y - a) 1 x := (hasDerivAt_id x).sub_const a
            have h1 := (hasDerivAt_pow 2 (x - a)).comp x hlin
            have h2 : HasDerivAt (fun y ↦ 3 * h - 2 * (y - a)) (-2) x := by
              convert (hasDerivAt_const x (3 * h)).sub (hlin.const_mul 2) using 1
              norm_num
            have hd := (h1.mul h2).div_const (3 * h ^ 2)
            have hfn : (fun x ↦ ((((fun x ↦ x ^ 2) ∘ fun y ↦ y - a) : ℝ → ℝ) *
                  fun y ↦ 3 * h - 2 * (y - a)) x / (3 * h ^ 2)) =
                fun x ↦ (x - a) ^ 2 * (3 * h - 2 * (x - a)) / (3 * h ^ 2) := rfl
            rw [hfn] at hd
            refine hd.congr_deriv ?_
            change (2 * (x - a) ^ 1 * 1 * (3 * h - 2 * (x - a)) +
                (x - a) ^ 2 * -2) / (3 * h ^ 2) = _
            field_simp [hh.ne']; ring)
          (hc.intervalIntegrable a m)
        rw [hftc]
        dsimp [m]
        field_simp [hh.ne']
        ring
      have hR_val : ∫ x in m..(a + h), ((a + h - x) / h) * (2 * (a + h - x) / h) = h / 12 := by
        have hc : Continuous (fun x ↦ ((a + h - x) / h) * (2 * (a + h - x) / h)) := by fun_prop
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun x ↦ -2 * (a + h - x) ^ 3 / (3 * h ^ 2))
          (f' := fun x ↦ ((a + h - x) / h) * (2 * (a + h - x) / h)) (fun x _ ↦ by
            have hlin : HasDerivAt (fun y ↦ a + h - y) (-1) x := (hasDerivAt_id x).const_sub (a + h)
            have hd := (((hasDerivAt_pow 3 (a + h - x)).comp x hlin).const_mul (-2)).div_const
              (3 * h ^ 2)
            have hfn : (fun x ↦ -2 * ((fun x ↦ x ^ 3) ∘ (fun y ↦ a + h - y)) x / (3 * h ^ 2)) =
                fun x ↦ -2 * (a + h - x) ^ 3 / (3 * h ^ 2) := rfl
            rw [hfn] at hd
            refine hd.congr_deriv ?_
            norm_num; field_simp [hh.ne'])
          (hc.intervalIntegrable m (a + h))
        rw [hftc]
        dsimp [m]
        field_simp [hh.ne']
        ring
      change (∫ x in a..m, localShape1D a (a + h) 0 x * tentBubble1D a h x) +
        (∫ x in m..(a + h), localShape1D a (a + h) 0 x * tentBubble1D a h x) = h / 4
      rw [hL, hR, hL_val, hR_val]
      ring
    · have hL : ∫ x in a..m, localShape1D a (a + h) 1 x * tentBubble1D a h x =
          ∫ x in a..m, ((x - a) / h) * (2 * (x - a) / h) := by
        refine intervalIntegral.integral_congr_Ioo_of_le hlt1 fun x hx ↦ ?_
        rw [localShape1D_one, show a + h - a = h by ring,
          tentBubble1D_eq_left hh hx.1.le hx.2.le]
      have hR : ∫ x in m..(a + h), localShape1D a (a + h) 1 x * tentBubble1D a h x =
          ∫ x in m..(a + h), ((x - a) / h) * (2 * (a + h - x) / h) := by
        refine intervalIntegral.integral_congr_Ioo_of_le hlt2 fun x hx ↦ ?_
        rw [localShape1D_one, show a + h - a = h by ring,
          tentBubble1D_eq_right hh hx.1.le hx.2.le]
      have hL_val : ∫ x in a..m, ((x - a) / h) * (2 * (x - a) / h) = h / 12 := by
        have hc : Continuous (fun x ↦ ((x - a) / h) * (2 * (x - a) / h)) := by fun_prop
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun x ↦ 2 * (x - a) ^ 3 / (3 * h ^ 2))
          (f' := fun x ↦ ((x - a) / h) * (2 * (x - a) / h)) (fun x _ ↦ by
            have hlin : HasDerivAt (fun y ↦ y - a) 1 x := (hasDerivAt_id x).sub_const a
            have hd := (((hasDerivAt_pow 3 (x - a)).comp x hlin).const_mul 2).div_const
              (3 * h ^ 2)
            have hfn : (fun x ↦ 2 * ((fun x ↦ x ^ 3) ∘ (fun y ↦ y - a)) x / (3 * h ^ 2)) =
                fun x ↦ 2 * (x - a) ^ 3 / (3 * h ^ 2) := rfl
            rw [hfn] at hd
            refine hd.congr_deriv ?_
            norm_num; field_simp [hh.ne'])
          (hc.intervalIntegrable a m)
        rw [hftc]
        dsimp [m]
        field_simp [hh.ne']
        ring
      have hR_val : ∫ x in m..(a + h), ((x - a) / h) * (2 * (a + h - x) / h) = h / 6 := by
        have hc : Continuous (fun x ↦ ((x - a) / h) * (2 * (a + h - x) / h)) := by fun_prop
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun x ↦ (a + h - x) ^ 2 * (3 * h - 2 * (a + h - x)) / (-3 * h ^ 2))
          (f' := fun x ↦ ((x - a) / h) * (2 * (a + h - x) / h)) (fun x _ ↦ by
            have hlin : HasDerivAt (fun y ↦ a + h - y) (-1) x := (hasDerivAt_id x).const_sub (a + h)
            have h1 := (hasDerivAt_pow 2 (a + h - x)).comp x hlin
            have h2 : HasDerivAt (fun y ↦ 3 * h - 2 * (a + h - y)) 2 x := by
              convert (hasDerivAt_const x (3 * h)).sub (hlin.const_mul 2) using 1
              norm_num
            have hd := (h1.mul h2).div_const (-3 * h ^ 2)
            have hfn : (fun x ↦ ((((fun x ↦ x ^ 2) ∘ fun y ↦ a + h - y) : ℝ → ℝ) *
                  fun y ↦ 3 * h - 2 * (a + h - y)) x / (-3 * h ^ 2)) =
                fun x ↦ (a + h - x) ^ 2 * (3 * h - 2 * (a + h - x)) / (-3 * h ^ 2) := rfl
            rw [hfn] at hd
            refine hd.congr_deriv ?_
            change (2 * (a + h - x) ^ 1 * (-1) * (3 * h - 2 * (a + h - x)) +
                (a + h - x) ^ 2 * 2) / (-3 * h ^ 2) = _
            field_simp [hh.ne']; ring)
          (hc.intervalIntegrable m (a + h))
        rw [hftc]
        dsimp [m]
        field_simp [hh.ne']
        ring
      change (∫ x in a..m, localShape1D a (a + h) 1 x * tentBubble1D a h x) +
        (∫ x in m..(a + h), localShape1D a (a + h) 1 x * tentBubble1D a h x) = h / 4
      rw [hL, hR, hL_val, hR_val]
      ring
  have hgrad_orth : ∫ x in a..(a + h),
      deriv (tentBubble1D a h) x * deriv (localShape1D a (a + h) i) x = 0 := by
    have huB_diff : ∀ x ∈ Set.Ioo a (a + h) \ {m},
        HasDerivAt (tentBubble1D a h) (deriv (tentBubble1D a h) x) x := by
      intro x hx
      have hne : x ≠ m := fun heq ↦ hx.2 (Set.mem_singleton_iff.mpr heq)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h := deriv_tentBubble1D_left hh ⟨hx.1.1, hlt⟩
        rw [h.2]
        exact h.1
      · have h := deriv_tentBubble1D_right hh ⟨hgt, hx.1.2⟩
        rw [h.2]
        exact h.1
    have huB_int : IntervalIntegrable (deriv (tentBubble1D a h))
        MeasureTheory.volume a (a + h) := by
      have hi1 : IntervalIntegrable (deriv (tentBubble1D a h)) MeasureTheory.volume a m := by
        refine (intervalIntegrable_const (c := 2 / h)).congr_uIoo fun x hx ↦ ?_
        rw [Set.uIoo_of_le hlt1] at hx
        exact (deriv_tentBubble1D_left hh hx).2.symm
      have hi2 : IntervalIntegrable (deriv (tentBubble1D a h)) MeasureTheory.volume m (a + h) := by
        refine (intervalIntegrable_const (c := -2 / h)).congr_uIoo fun x hx ↦ ?_
        rw [Set.uIoo_of_le hlt2] at hx
        exact (deriv_tentBubble1D_right hh hx).2.symm
      exact hi1.trans hi2
    have hend := tentBubble1D_endpoints (a := a) hh.ne'
    fin_cases i
    · have haff : ∀ x ∈ Set.Ioo a (a + h),
          localShape1D a (a + h) 0 x = (a + h) / h + (-1 / h) * x := fun x _ ↦ by
        simp only [localShape1D_zero, show a + h - a = h by ring]
        ring
      exact (helmholtzElemForm1D_bubble_piecewise (c := 0) (by linarith : a ≤ a + h)
        (Set.finite_singleton m) (continuous_tentBubble1D a h).continuousOn huB_diff
        huB_int hend.1 hend.2.1 haff).1
    · have haff : ∀ x ∈ Set.Ioo a (a + h),
          localShape1D a (a + h) 1 x = (-a) / h + (1 / h) * x := fun x _ ↦ by
        simp only [localShape1D_one, show a + h - a = h by ring]
        ring
      exact (helmholtzElemForm1D_bubble_piecewise (c := 0) (by linarith : a ≤ a + h)
        (Set.finite_singleton m) (continuous_tentBubble1D a h).continuousOn huB_diff
        huB_int hend.1 hend.2.1 haff).1
  exact ⟨hgrad_sq, hmass_sq, hcross, hgrad_orth⟩

/-- Optimal Galerkin Ritz midpoint height $\alpha_1$ for the 1D midpoint tent pseudo-bubble:
$\alpha_1 = \frac{3 c^2 h^2}{4 (12 - c^2 h^2)}$. -/
noncomputable def pseudoBubbleAlpha1 (c h : ℝ) : ℝ :=
  3 * c ^ 2 * h ^ 2 / (4 * (12 - c ^ 2 * h ^ 2))

theorem pseudoBubbleAlpha1_def (c h : ℝ) :
    pseudoBubbleAlpha1 c h = 3 * c ^ 2 * h ^ 2 / (4 * (12 - c ^ 2 * h ^ 2)) := by
  rfl

/-- Unique Galerkin Ritz variational characterization of `pseudoBubbleAlpha1`: for $0 < h$,
$c^2 h^2 \neq 12$, and $i \in \{0, 1\}$, $\alpha_1 = \mathrm{pseudoBubbleAlpha1}(c, h)$ is the
unique real scalar solving $a_{[a, a+h]}(\alpha_1 b^T, b^T) = (c^2 \psi_i, b^T)_{[a, a+h]}$. -/
theorem pseudoBubbleAlpha1_galerkin_iff {c a h α₁ : ℝ} (hh : 0 < h)
    (hdenom : c ^ 2 * h ^ 2 ≠ 12) (i : Fin 2) :
    helmholtzElemForm1D c a (a + h) (fun x ↦ α₁ * tentBubble1D a h x) (tentBubble1D a h) =
        l2InnerElem1D a (a + h) (fun x ↦ c ^ 2 * localShape1D a (a + h) i x)
          (tentBubble1D a h) ↔
      α₁ = pseudoBubbleAlpha1 c h := by
  have hint := tentBubble1D_elem_integrals (a := a) (h := h) hh i
  rw [helmholtzElemForm1D_smul_left, helmholtzElemForm1D_def, hint.1, hint.2.1,
    l2InnerElem1D_smul_left, l2InnerElem1D_def, hint.2.2.1, pseudoBubbleAlpha1_def]
  constructor
  · intro heq
    have hmul : α₁ * ((12 - c ^ 2 * h ^ 2) / (3 * h)) = c ^ 2 * (h / 4) := by
      convert heq using 1
      field_simp [hh.ne']
      ring
    have hsub : 12 - c ^ 2 * h ^ 2 ≠ 0 := sub_ne_zero.mpr hdenom.symm
    have hsol : α₁ = (c ^ 2 * (h / 4)) / ((12 - c ^ 2 * h ^ 2) / (3 * h)) :=
      eq_div_of_mul_eq (div_ne_zero hsub (by positivity)) hmul
    rw [hsol]
    field_simp [hh.ne', hsub]
  · intro hα
    rw [hα]
    have hsub : 12 - c ^ 2 * h ^ 2 ≠ 0 := sub_ne_zero.mpr hdenom.symm
    field_simp [hh.ne', hsub]
    ring

/-- Discrete 3-point 1D condensed pseudo-bubble stencil operator scaled by $1 / h$. -/
noncomputable def pseudoBubbleStencilDiscrete1D (c h α₁ U_prev U_curr U_next : ℝ) : ℝ :=
  femStencilDiscrete1D c h U_prev U_curr U_next -
    α₁ * c ^ 2 * (U_next + 2 * U_curr + U_prev) / 4

theorem pseudoBubbleStencilDiscrete1D_def (c h α₁ U_prev U_curr U_next : ℝ) :
    pseudoBubbleStencilDiscrete1D c h α₁ U_prev U_curr U_next =
      femStencilDiscrete1D c h U_prev U_curr U_next -
        α₁ * c ^ 2 * (U_next + 2 * U_curr + U_prev) / 4 := by
  rfl

/-- Continuum 3-point 1D condensed pseudo-bubble stencil operator applied to $u : \mathbb{R} \to
\mathbb{R}$. -/
noncomputable def pseudoBubbleStencil1D (c h α₁ : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  pseudoBubbleStencilDiscrete1D c h α₁ (u (x - h)) (u x) (u (x + h))

theorem pseudoBubbleStencil1D_def (c h α₁ : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    pseudoBubbleStencil1D c h α₁ u x =
      pseudoBubbleStencilDiscrete1D c h α₁ (u (x - h)) (u x) (u (x + h)) := by
  rfl

@[simp, grind =]
theorem pseudoBubbleStencil1D_apply (c h α₁ : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    pseudoBubbleStencil1D c h α₁ u x =
      femStencil1D c h u x - α₁ * c ^ 2 * (u (x + h) + 2 * u x + u (x - h)) / 4 := by
  rw [pseudoBubbleStencil1D_def, pseudoBubbleStencilDiscrete1D_def, femStencil1D_def]

/-- Genuine two-element variational assembly of the condensed 1D pseudo-bubble stencil: adding the
midpoint tent pseudo-bubbles $u_{B,\mathrm{left}} = (U_{j-1} + U_j)\alpha_1 b^T_{\mathrm{left}}$
and $u_{B,\mathrm{right}} = (U_j + U_{j+1})\alpha_1 b^T_{\mathrm{right}}$ to the nodal trial
function on $[x_j - h, x_j]$ and $[x_j, x_j + h]$, pairing with the nodal hat test functions at
$x_j$, and scaling by $1 / h$ yields `pseudoBubbleStencilDiscrete1D` identically. -/
theorem twoElem_pseudoBubble_pairing_eq_stencil {c h α₁ x_j U_prev U_curr U_next : ℝ}
    (hh : 0 < h) :
    let uL_left := fun x ↦ U_prev * localShape1D (x_j - h) x_j 0 x +
      U_curr * localShape1D (x_j - h) x_j 1 x
    let uL_right := fun x ↦ U_curr * localShape1D x_j (x_j + h) 0 x +
      U_next * localShape1D x_j (x_j + h) 1 x
    let uB_left := fun x ↦ (U_prev + U_curr) * α₁ * tentBubble1D (x_j - h) h x
    let uB_right := fun x ↦ (U_curr + U_next) * α₁ * tentBubble1D x_j h x
    (helmholtzElemForm1D c (x_j - h) x_j (uL_left + uB_left) (localShape1D (x_j - h) x_j 1) +
      helmholtzElemForm1D c x_j (x_j + h) (uL_right + uB_right)
        (localShape1D x_j (x_j + h) 0)) / h =
      pseudoBubbleStencilDiscrete1D c h α₁ U_prev U_curr U_next := by
  intro uL_left uL_right uB_left uB_right
  have htent_elem : ∀ a : ℝ, ∀ j : Fin 2,
      helmholtzElemForm1D c a (a + h) (tentBubble1D a h) (localShape1D a (a + h) j) =
        -c ^ 2 * (h / 4) := fun a j ↦ by
    have hint := tentBubble1D_elem_integrals (a := a) (h := h) hh j
    rw [helmholtzElemForm1D_def, hint.2.2.2, zero_sub]
    have hcomm : ∫ x in a..(a + h), tentBubble1D a h x * localShape1D a (a + h) j x = h / 4 := by
      simpa [mul_comm] using hint.2.2.1
    rw [hcomm]
    ring
  have haddL : helmholtzElemForm1D c (x_j - h) x_j (uL_left + uB_left)
        (localShape1D (x_j - h) x_j 1) =
      helmholtzElemForm1D c (x_j - h) x_j uL_left (localShape1D (x_j - h) x_j 1) +
        helmholtzElemForm1D c (x_j - h) x_j uB_left (localShape1D (x_j - h) x_j 1) := by
    let mL := (x_j - h) + h / 2
    have hltL1 : x_j - h ≤ mL := by dsimp [mL]; linarith
    have hltL2 : mL ≤ x_j := by dsimp [mL]; linarith
    have hdiffL : ∀ x ∈ Set.Ioo (x_j - h) x_j, DifferentiableAt ℝ uL_left x := fun x _ ↦ by
      have h0 : ContDiff ℝ 1 (localShape1D (x_j - h) x_j 0) :=
        (contDiff_localShape1D _ _ 0).of_le le_top
      have h1 : ContDiff ℝ 1 (localShape1D (x_j - h) x_j 1) :=
        (contDiff_localShape1D _ _ 1).of_le le_top
      exact ((contDiff_const.mul h0).add (contDiff_const.mul h1)).differentiable (by decide) x
    have hdiffBL : ∀ x ∈ Set.Ioo (x_j - h) x_j \ {mL}, DifferentiableAt ℝ uB_left x := by
      intro x hx
      have hne : x ≠ mL := fun heq ↦ hx.2 (Set.mem_singleton_iff.mpr heq)
      have htent_diff : DifferentiableAt ℝ (tentBubble1D (x_j - h) h) x := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (deriv_tentBubble1D_left hh ⟨hx.1.1, hlt⟩).1.differentiableAt
        · exact (deriv_tentBubble1D_right hh ⟨hgt, by linarith [hx.1.2]⟩).1.differentiableAt
      exact differentiableAt_const _ |>.mul htent_diff
    have hduL : IntervalIntegrable
        (fun x ↦ deriv uL_left x * deriv (localShape1D (x_j - h) x_j 1) x)
        MeasureTheory.volume (x_j - h) x_j := by
      have hcL : ContDiff ℝ 1 uL_left :=
        (contDiff_const.mul ((contDiff_localShape1D _ _ 0).of_le le_top)).add
          (contDiff_const.mul ((contDiff_localShape1D _ _ 1).of_le le_top))
      have hc1 : ContDiff ℝ 1 (localShape1D (x_j - h) x_j 1) :=
        (contDiff_localShape1D _ _ 1).of_le le_top
      exact ((contDiff_one_iff_deriv.mp hcL).2.mul
        (contDiff_one_iff_deriv.mp hc1).2).intervalIntegrable _ _
    have hduBL : IntervalIntegrable
        (fun x ↦ deriv uB_left x * deriv (localShape1D (x_j - h) x_j 1) x)
        MeasureTheory.volume (x_j - h) x_j := by
      have hi1 : IntervalIntegrable
          (fun x ↦ deriv uB_left x * deriv (localShape1D (x_j - h) x_j 1) x)
          MeasureTheory.volume (x_j - h) mL := by
        refine (intervalIntegrable_const (c :=
            ((U_prev + U_curr) * α₁ * (2 / h)) * (1 / h))).congr_uIoo fun x hx ↦ ?_
        rw [Set.uIoo_of_le hltL1] at hx
        have hdt := (deriv_tentBubble1D_left hh hx).2
        have hdB : deriv uB_left x = (U_prev + U_curr) * α₁ * (2 / h) := by
          change deriv (fun y ↦ (U_prev + U_curr) * α₁ * tentBubble1D (x_j - h) h y) x = _
          rw [deriv_const_mul_field, hdt]
        rw [hdB, deriv_localShape1D_one, show x_j - (x_j - h) = h by ring]
      have hi2 : IntervalIntegrable
          (fun x ↦ deriv uB_left x * deriv (localShape1D (x_j - h) x_j 1) x)
          MeasureTheory.volume mL x_j := by
        refine (intervalIntegrable_const (c :=
            ((U_prev + U_curr) * α₁ * (-2 / h)) * (1 / h))).congr_uIoo fun x hx ↦ ?_
        rw [Set.uIoo_of_le hltL2] at hx
        have hdt := (deriv_tentBubble1D_right hh ⟨hx.1, by linarith [hx.2]⟩).2
        have hdB : deriv uB_left x = (U_prev + U_curr) * α₁ * (-2 / h) := by
          change deriv (fun y ↦ (U_prev + U_curr) * α₁ * tentBubble1D (x_j - h) h y) x = _
          rw [deriv_const_mul_field, hdt]
        rw [hdB, deriv_localShape1D_one, show x_j - (x_j - h) = h by ring]
      exact hi1.trans hi2
    have huL_int : IntervalIntegrable
        (fun x ↦ uL_left x * localShape1D (x_j - h) x_j 1 x)
        MeasureTheory.volume (x_j - h) x_j := by
      have hcL : Continuous uL_left :=
        (continuous_const.mul (contDiff_localShape1D _ _ 0).continuous).add
          (continuous_const.mul (contDiff_localShape1D _ _ 1).continuous)
      exact (hcL.mul (contDiff_localShape1D _ _ 1).continuous).intervalIntegrable _ _
    have huBL_int : IntervalIntegrable
        (fun x ↦ uB_left x * localShape1D (x_j - h) x_j 1 x)
        MeasureTheory.volume (x_j - h) x_j := by
      have hcBL : Continuous uB_left :=
        continuous_const.mul (continuous_tentBubble1D (x_j - h) h)
      exact (hcBL.mul (contDiff_localShape1D _ _ 1).continuous).intervalIntegrable _ _
    exact helmholtzElemForm1D_add_left_of_finite_exceptions c (by linarith)
      (Set.finite_singleton mL) (fun x hx ↦ hdiffL x hx.1) hdiffBL
      hduL hduBL huL_int huBL_int
  have haddR : helmholtzElemForm1D c x_j (x_j + h) (uL_right + uB_right)
        (localShape1D x_j (x_j + h) 0) =
      helmholtzElemForm1D c x_j (x_j + h) uL_right (localShape1D x_j (x_j + h) 0) +
        helmholtzElemForm1D c x_j (x_j + h) uB_right (localShape1D x_j (x_j + h) 0) := by
    let mR := x_j + h / 2
    have hltR1 : x_j ≤ mR := by dsimp [mR]; linarith
    have hltR2 : mR ≤ x_j + h := by dsimp [mR]; linarith
    have hdiffR : ∀ x ∈ Set.Ioo x_j (x_j + h), DifferentiableAt ℝ uL_right x := fun x _ ↦ by
      have h0 : ContDiff ℝ 1 (localShape1D x_j (x_j + h) 0) :=
        (contDiff_localShape1D _ _ 0).of_le le_top
      have h1 : ContDiff ℝ 1 (localShape1D x_j (x_j + h) 1) :=
        (contDiff_localShape1D _ _ 1).of_le le_top
      exact ((contDiff_const.mul h0).add (contDiff_const.mul h1)).differentiable (by decide) x
    have hdiffBR : ∀ x ∈ Set.Ioo x_j (x_j + h) \ {mR}, DifferentiableAt ℝ uB_right x := by
      intro x hx
      have hne : x ≠ mR := fun heq ↦ hx.2 (Set.mem_singleton_iff.mpr heq)
      have htent_diff : DifferentiableAt ℝ (tentBubble1D x_j h) x := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (deriv_tentBubble1D_left hh ⟨hx.1.1, hlt⟩).1.differentiableAt
        · exact (deriv_tentBubble1D_right hh ⟨hgt, hx.1.2⟩).1.differentiableAt
      exact differentiableAt_const _ |>.mul htent_diff
    have hduR : IntervalIntegrable
        (fun x ↦ deriv uL_right x * deriv (localShape1D x_j (x_j + h) 0) x)
        MeasureTheory.volume x_j (x_j + h) := by
      have hcR : ContDiff ℝ 1 uL_right :=
        (contDiff_const.mul ((contDiff_localShape1D _ _ 0).of_le le_top)).add
          (contDiff_const.mul ((contDiff_localShape1D _ _ 1).of_le le_top))
      have hc0 : ContDiff ℝ 1 (localShape1D x_j (x_j + h) 0) :=
        (contDiff_localShape1D _ _ 0).of_le le_top
      exact ((contDiff_one_iff_deriv.mp hcR).2.mul
        (contDiff_one_iff_deriv.mp hc0).2).intervalIntegrable _ _
    have hduBR : IntervalIntegrable
        (fun x ↦ deriv uB_right x * deriv (localShape1D x_j (x_j + h) 0) x)
        MeasureTheory.volume x_j (x_j + h) := by
      have hi1 : IntervalIntegrable
          (fun x ↦ deriv uB_right x * deriv (localShape1D x_j (x_j + h) 0) x)
          MeasureTheory.volume x_j mR := by
        refine (intervalIntegrable_const (c :=
            ((U_curr + U_next) * α₁ * (2 / h)) * (-1 / h))).congr_uIoo fun x hx ↦ ?_
        rw [Set.uIoo_of_le hltR1] at hx
        have hdt := (deriv_tentBubble1D_left hh hx).2
        have hdB : deriv uB_right x = (U_curr + U_next) * α₁ * (2 / h) := by
          change deriv (fun y ↦ (U_curr + U_next) * α₁ * tentBubble1D x_j h y) x = _
          rw [deriv_const_mul_field, hdt]
        rw [hdB, deriv_localShape1D_zero, show x_j + h - x_j = h by ring]
      have hi2 : IntervalIntegrable
          (fun x ↦ deriv uB_right x * deriv (localShape1D x_j (x_j + h) 0) x)
          MeasureTheory.volume mR (x_j + h) := by
        refine (intervalIntegrable_const (c :=
            ((U_curr + U_next) * α₁ * (-2 / h)) * (-1 / h))).congr_uIoo fun x hx ↦ ?_
        rw [Set.uIoo_of_le hltR2] at hx
        have hdt := (deriv_tentBubble1D_right hh hx).2
        have hdB : deriv uB_right x = (U_curr + U_next) * α₁ * (-2 / h) := by
          change deriv (fun y ↦ (U_curr + U_next) * α₁ * tentBubble1D x_j h y) x = _
          rw [deriv_const_mul_field, hdt]
        rw [hdB, deriv_localShape1D_zero, show x_j + h - x_j = h by ring]
      exact hi1.trans hi2
    have huR_int : IntervalIntegrable
        (fun x ↦ uL_right x * localShape1D x_j (x_j + h) 0 x)
        MeasureTheory.volume x_j (x_j + h) := by
      have hcR : Continuous uL_right :=
        (continuous_const.mul (contDiff_localShape1D _ _ 0).continuous).add
          (continuous_const.mul (contDiff_localShape1D _ _ 1).continuous)
      exact (hcR.mul (contDiff_localShape1D _ _ 0).continuous).intervalIntegrable _ _
    have huBR_int : IntervalIntegrable
        (fun x ↦ uB_right x * localShape1D x_j (x_j + h) 0 x)
        MeasureTheory.volume x_j (x_j + h) := by
      have hcBR : Continuous uB_right :=
        continuous_const.mul (continuous_tentBubble1D x_j h)
      exact (hcBR.mul (contDiff_localShape1D _ _ 0).continuous).intervalIntegrable _ _
    exact helmholtzElemForm1D_add_left_of_finite_exceptions c (by linarith)
      (Set.finite_singleton mR) (fun x hx ↦ hdiffR x hx.1) hdiffBR
      hduR hduBR huR_int huBR_int
  have hBL : helmholtzElemForm1D c (x_j - h) x_j uB_left (localShape1D (x_j - h) x_j 1) =
      (U_prev + U_curr) * α₁ * (-c ^ 2 * (h / 4)) := by
    dsimp [uB_left]
    rw [helmholtzElemForm1D_smul_left]
    have hx := htent_elem (x_j - h) 1
    rw [show (x_j - h) + h = x_j by ring] at hx
    rw [hx]
  have hBR : helmholtzElemForm1D c x_j (x_j + h) uB_right (localShape1D x_j (x_j + h) 0) =
      (U_curr + U_next) * α₁ * (-c ^ 2 * (h / 4)) := by
    dsimp [uB_right]
    rw [helmholtzElemForm1D_smul_left, htent_elem x_j 0]
  rw [haddL, haddR, hBL, hBR]
  have hlin := twoElem_fem_pairing_eq_femStencilDiscrete1D (c := c) (h := h) (x_j := x_j)
    (U_prev := U_prev) (U_curr := U_curr) (U_next := U_next) hh
  have hsplit : (helmholtzElemForm1D c (x_j - h) x_j uL_left (localShape1D (x_j - h) x_j 1) +
        (U_prev + U_curr) * α₁ * (-c ^ 2 * (h / 4)) +
      (helmholtzElemForm1D c x_j (x_j + h) uL_right (localShape1D x_j (x_j + h) 0) +
        (U_curr + U_next) * α₁ * (-c ^ 2 * (h / 4)))) / h =
      (helmholtzElemForm1D c (x_j - h) x_j uL_left (localShape1D (x_j - h) x_j 1) +
        helmholtzElemForm1D c x_j (x_j + h) uL_right (localShape1D x_j (x_j + h) 0)) / h +
      ((U_prev + U_curr) * α₁ * (-c ^ 2 * (h / 4)) +
        (U_curr + U_next) * α₁ * (-c ^ 2 * (h / 4))) / h := by ring
  rw [hsplit, hlin, pseudoBubbleStencilDiscrete1D_def]
  field_simp [hh.ne']
  ring

/-! ### 2. Plane-Wave Truncation Error of 1D Pseudo-Bubbles and Sharp Thresholds -/

/-- Dimensionless coefficient of $c^4 h^2$ in the 1D pseudo-bubble plane-wave truncation
expansion: $\frac{1}{12} - \frac{3}{4(12 - c^2 h^2)}$. -/
noncomputable def pseudoBubbleCoeffC4 (c h : ℝ) : ℝ :=
  1 / 12 - 3 / (4 * (12 - c ^ 2 * h ^ 2))

theorem pseudoBubbleCoeffC4_def (c h : ℝ) :
    pseudoBubbleCoeffC4 c h = 1 / 12 - 3 / (4 * (12 - c ^ 2 * h ^ 2)) := by
  rfl

/-- Dimensionless coefficient of $c^6 h^4$ in the 1D pseudo-bubble plane-wave truncation
expansion: $-\frac{1}{90} + \frac{3}{16(12 - c^2 h^2)}$. -/
noncomputable def pseudoBubbleCoeffC6 (c h : ℝ) : ℝ :=
  -1 / 90 + 3 / (16 * (12 - c ^ 2 * h ^ 2))

theorem pseudoBubbleCoeffC6_def (c h : ℝ) :
    pseudoBubbleCoeffC6 c h = -1 / 90 + 3 / (16 * (12 - c ^ 2 * h ^ 2)) := by
  rfl

/-- Explicit uniform remainder bound for the 1D midpoint pseudo-bubble stencil on the plane wave
$u(t) = \sin(c t)$ whenever $|c h| \le 3$ and $h \neq 0$:
$$\left|\mathrm{pseudoBubbleStencil1D}(c, h, \alpha_1(c, h), \sin(c\cdot), x) - \sin(c x)\left(
c^4 h^2 C_4(c, h) + c^6 h^4 C_6(c, h)\right)\right| \le \frac{1}{150} c^8 h^6 |\sin(c x)|.$$ -/
theorem pseudoBubbleStencil1D_sin_truncation_bound {c x h : ℝ} (hh : h ≠ 0) (hch : |c * h| ≤ 3) :
    |pseudoBubbleStencil1D c h (pseudoBubbleAlpha1 c h) (fun t ↦ Real.sin (c * t)) x -
        Real.sin (c * x) *
          (c ^ 4 * h ^ 2 * pseudoBubbleCoeffC4 c h +
            c ^ 6 * h ^ 4 * pseudoBubbleCoeffC6 c h)| ≤
      (1 / 150) * c ^ 8 * h ^ 6 * |Real.sin (c * x)| := by
  have hsq_le : c ^ 2 * h ^ 2 ≤ 9 := by
    have h1 : (c * h) ^ 2 ≤ 3 ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hch 2
    linarith
  have hdenom_ge : 3 ≤ 12 - c ^ 2 * h ^ 2 := by linarith
  have hdenom_pos : 0 < 12 - c ^ 2 * h ^ 2 := by linarith
  have hdenom_ne : 12 - c ^ 2 * h ^ 2 ≠ 0 := hdenom_pos.ne'
  rw [pseudoBubbleStencil1D_apply]
  have hadd : Real.sin (c * (x + h)) + 2 * Real.sin (c * x) + Real.sin (c * (x - h)) =
      2 * Real.sin (c * x) * (1 + Real.cos (c * h)) := by
    rw [show c * (x + h) = c * x + c * h by ring, show c * (x - h) = c * x - c * h by ring,
      Real.sin_add, Real.sin_sub]
    ring
  let r₃ := Real.cos (c * h) - (1 - (c * h) ^ 2 / 2)
  have hr₃ : |r₃| ≤ (c * h) ^ 4 / 24 := cos_taylor2_remainder_bound (c * h)
  have hcos : 1 + Real.cos (c * h) = 2 - (c * h) ^ 2 / 2 + r₃ := by
    dsimp [r₃]; ring
  have hbub_eq : pseudoBubbleAlpha1 c h * c ^ 2 *
        (Real.sin (c * (x + h)) + 2 * Real.sin (c * x) + Real.sin (c * (x - h))) / 4 =
      Real.sin (c * x) * (3 * c ^ 4 * h ^ 2 / (4 * (12 - c ^ 2 * h ^ 2)) -
        3 * c ^ 6 * h ^ 4 / (16 * (12 - c ^ 2 * h ^ 2))) +
        Real.sin (c * x) * (pseudoBubbleAlpha1 c h * c ^ 2 * r₃ / 2) := by
    rw [hadd, hcos, pseudoBubbleAlpha1_def]
    field_simp [hdenom_ne]
    ring
  have hcoeff_eq : c ^ 4 * h ^ 2 * pseudoBubbleCoeffC4 c h +
        c ^ 6 * h ^ 4 * pseudoBubbleCoeffC6 c h =
      (c ^ 4 * h ^ 2 / 12 - c ^ 6 * h ^ 4 / 90) -
        (3 * c ^ 4 * h ^ 2 / (4 * (12 - c ^ 2 * h ^ 2)) -
          3 * c ^ 6 * h ^ 4 / (16 * (12 - c ^ 2 * h ^ 2))) := by
    rw [pseudoBubbleCoeffC4_def, pseudoBubbleCoeffC6_def]
    ring
  have hdiff_eq : femStencil1D c h (fun t ↦ Real.sin (c * t)) x -
        pseudoBubbleAlpha1 c h * c ^ 2 *
          (Real.sin (c * (x + h)) + 2 * Real.sin (c * x) + Real.sin (c * (x - h))) / 4 -
        Real.sin (c * x) * (c ^ 4 * h ^ 2 * pseudoBubbleCoeffC4 c h +
          c ^ 6 * h ^ 4 * pseudoBubbleCoeffC6 c h) =
      (femStencil1D c h (fun t ↦ Real.sin (c * t)) x -
        Real.sin (c * x) * (c ^ 4 * h ^ 2 / 12 - c ^ 6 * h ^ 4 / 90)) -
        Real.sin (c * x) * (pseudoBubbleAlpha1 c h * c ^ 2 * r₃ / 2) := by
    rw [hbub_eq, hcoeff_eq]
    ring
  rw [hdiff_eq]
  have htri : |(femStencil1D c h (fun t ↦ Real.sin (c * t)) x -
        Real.sin (c * x) * (c ^ 4 * h ^ 2 / 12 - c ^ 6 * h ^ 4 / 90)) -
        Real.sin (c * x) * (pseudoBubbleAlpha1 c h * c ^ 2 * r₃ / 2)| ≤
      |femStencil1D c h (fun t ↦ Real.sin (c * t)) x -
        Real.sin (c * x) * (c ^ 4 * h ^ 2 / 12 - c ^ 6 * h ^ 4 / 90)| +
        |Real.sin (c * x) * (pseudoBubbleAlpha1 c h * c ^ 2 * r₃ / 2)| := by
    have h := abs_add_le
      (femStencil1D c h (fun t ↦ Real.sin (c * t)) x -
        Real.sin (c * x) * (c ^ 4 * h ^ 2 / 12 - c ^ 6 * h ^ 4 / 90))
      (-(Real.sin (c * x) * (pseudoBubbleAlpha1 c h * c ^ 2 * r₃ / 2)))
    simpa [sub_eq_add_neg] using h
  have hfem := femStencil1D_sin_truncation_bound c x hh
  have hα_nonneg : 0 ≤ pseudoBubbleAlpha1 c h := by
    rw [pseudoBubbleAlpha1_def]
    positivity
  have hα_le : pseudoBubbleAlpha1 c h ≤ c ^ 2 * h ^ 2 / 4 := by
    rw [pseudoBubbleAlpha1_def]
    have hnum_nonneg : 0 ≤ c ^ 2 * h ^ 2 := by positivity
    calc 3 * c ^ 2 * h ^ 2 / (4 * (12 - c ^ 2 * h ^ 2))
        ≤ 3 * c ^ 2 * h ^ 2 / (4 * 3) := by gcongr
      _ = c ^ 2 * h ^ 2 / 4 := by ring
  have hbub_bound : |Real.sin (c * x) * (pseudoBubbleAlpha1 c h * c ^ 2 * r₃ / 2)| ≤
      (1 / 192) * c ^ 8 * h ^ 6 * |Real.sin (c * x)| := by
    rw [abs_mul, abs_div, abs_mul, abs_mul, abs_of_nonneg hα_nonneg,
      abs_of_nonneg (sq_nonneg c), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hstep1 : pseudoBubbleAlpha1 c h * c ^ 2 * |r₃| / 2 ≤
        (c ^ 2 * h ^ 2 / 4) * c ^ 2 * ((c * h) ^ 4 / 24) / 2 := by gcongr
    have hstep2 : (c ^ 2 * h ^ 2 / 4) * c ^ 2 * ((c * h) ^ 4 / 24) / 2 =
        (1 / 192) * c ^ 8 * h ^ 6 := by ring
    rw [hstep2] at hstep1
    have hmul := mul_le_mul_of_nonneg_left hstep1 (abs_nonneg (Real.sin (c * x)))
    refine hmul.trans_eq ?_
    ring
  have hcomb : (1 / 1680) * c ^ 8 * h ^ 6 * |Real.sin (c * x)| +
        (1 / 192) * c ^ 8 * h ^ 6 * |Real.sin (c * x)| ≤
      (1 / 150) * c ^ 8 * h ^ 6 * |Real.sin (c * x)| := by
    have hpos : 0 ≤ c ^ 8 * h ^ 6 * |Real.sin (c * x)| := by positivity
    nlinarith [show (1 / 1680 : ℝ) + 1 / 192 ≤ 1 / 150 by norm_num]
  exact htri.trans ((add_le_add hfem hbub_bound).trans hcomb)

/-- Asymptotic $O(h^6)$ plane-wave truncation expansion for the 1D midpoint pseudo-bubble stencil
with the Galerkin Ritz height $\alpha_1(c, h)$: for any $c, x \in \mathbb{R}$,
$\mathrm{pseudoBubbleStencil1D}(c, h, \alpha_1(c, h), \sin(c\cdot), x) -
\sin(c x)\left(c^4 h^2 C_4(c, h) + c^6 h^4 C_6(c, h)\right) = O(h^6)$ as $h \to 0$ ($h \neq 0$). -/
theorem pseudoBubbleStencil1D_sin_truncation_isBigO (c x : ℝ) :
    (fun h : ℝ ↦ pseudoBubbleStencil1D c h (pseudoBubbleAlpha1 c h)
          (fun t ↦ Real.sin (c * t)) x -
        Real.sin (c * x) *
          (c ^ 4 * h ^ 2 * pseudoBubbleCoeffC4 c h +
            c ^ 6 * h ^ 4 * pseudoBubbleCoeffC6 c h)) =O[𝓝[≠] 0]
      (fun h : ℝ ↦ h ^ 6) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨(1 / 150) * c ^ 8 * |Real.sin (c * x)|, ?_⟩
  have hch_ev : ∀ᶠ h in 𝓝[≠] (0 : ℝ), |c * h| ≤ 3 := by
    have hδ : (0 : ℝ) < 3 / (|c| + 1) := by positivity
    have hball : Metric.ball (0 : ℝ) (3 / (|c| + 1)) ∈ 𝓝[≠] (0 : ℝ) :=
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 hδ)
    filter_upwards [hball] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    rw [abs_mul]
    have hlt : |c| * |h| ≤ (|c| + 1) * (3 / (|c| + 1)) :=
      mul_le_mul (by linarith) hh.le (abs_nonneg h) (by positivity)
    have h3 : (|c| + 1) * (3 / (|c| + 1)) = 3 := by
      have hpos : |c| + 1 ≠ 0 := by positivity
      field_simp [hpos]
    linarith
  filter_upwards [self_mem_nhdsWithin, hch_ev] with h (hh : h ≠ 0) hch
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  have hb := pseudoBubbleStencil1D_sin_truncation_bound (c := c) (x := x) hh hch
  have h6 : |h| ^ 6 = h ^ 6 := by
    have : |h| ^ 6 = (|h| ^ 2) ^ 3 := by ring
    rw [this, sq_abs]
    ring
  rw [h6]
  refine hb.trans_eq ?_
  ring

private theorem ch_lt_sqrt_iff {c h r : ℝ} (hc : 0 < c) (hh : 0 < h) (hr : 0 ≤ r) :
    c * h < Real.sqrt r ↔ c ^ 2 * h ^ 2 < r := by
  have hch_pos : 0 < c * h := mul_pos hc hh
  constructor
  · intro hlt
    have h2 := pow_lt_pow_left₀ hlt hch_pos.le (by decide : 2 ≠ 0)
    have hr2 : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr
    nlinarith
  · intro hlt
    have hsq_eq : Real.sqrt ((c * h) ^ 2) = c * h := Real.sqrt_sq hch_pos.le
    rw [← hsq_eq, show (c * h) ^ 2 = c ^ 2 * h ^ 2 by ring]
    exact Real.sqrt_lt_sqrt (by positivity) hlt

private theorem pseudoBubbleCoeffC4_eq_of_lt {c h : ℝ} (hc : 0 < c) (hh : 0 < h)
    (hlt : c * h < Real.sqrt 12) :
    0 < 12 - c ^ 2 * h ^ 2 ∧
      pseudoBubbleCoeffC4 c h = (3 - c ^ 2 * h ^ 2) / (12 * (12 - c ^ 2 * h ^ 2)) := by
  have hsq : c ^ 2 * h ^ 2 < 12 := (ch_lt_sqrt_iff hc hh (by norm_num)).mp hlt
  have hden : 0 < 12 - c ^ 2 * h ^ 2 := by linarith
  refine ⟨hden, ?_⟩
  rw [pseudoBubbleCoeffC4_def]
  field_simp [hden.ne']
  ring

/-- Sharp pollution-reduction threshold for the $c^4 h^2$ coefficient: for $0 < c$, $0 < h$,
and $c h < \sqrt{12}$, $|C_4(c, h)| < 1 / 12 \iff c h < \sqrt{15 / 2}$. -/
theorem pseudoBubbleCoeffC4_abs_lt_iff {c h : ℝ} (hc : 0 < c) (hh : 0 < h)
    (hlt : c * h < Real.sqrt 12) :
    |pseudoBubbleCoeffC4 c h| < 1 / 12 ↔ c * h < Real.sqrt (15 / 2) := by
  obtain ⟨hden, hval⟩ := pseudoBubbleCoeffC4_eq_of_lt hc hh hlt
  rw [hval, abs_div, abs_of_pos (mul_pos (by norm_num) hden),
    div_lt_iff₀ (mul_pos (by norm_num) hden), ch_lt_sqrt_iff hc hh (by norm_num), abs_lt]
  constructor
  · intro ⟨hlo, _⟩
    linarith
  · intro hlt15
    refine ⟨by linarith, by linarith [sq_nonneg (c * h)]⟩

/-- Sharp fourth-order cancellation point for the $c^4 h^2$ coefficient: for $0 < c$, $0 < h$,
and $c h < \sqrt{12}$, $C_4(c, h) = 0 \iff c h = \sqrt{3}$. -/
theorem pseudoBubbleCoeffC4_eq_zero_iff {c h : ℝ} (hc : 0 < c) (hh : 0 < h)
    (hlt : c * h < Real.sqrt 12) :
    pseudoBubbleCoeffC4 c h = 0 ↔ c * h = Real.sqrt 3 := by
  have hch_pos : 0 < c * h := mul_pos hc hh
  obtain ⟨hden, hval⟩ := pseudoBubbleCoeffC4_eq_of_lt hc hh hlt
  rw [hval, div_eq_zero_iff]
  have hne : 12 * (12 - c ^ 2 * h ^ 2) ≠ 0 := (mul_pos (by norm_num) hden).ne'
  simp only [hne, or_false]
  constructor
  · intro hzero
    have hsq3 : (c * h) ^ 2 = 3 := by linarith
    calc c * h = Real.sqrt ((c * h) ^ 2) := (Real.sqrt_sq hch_pos.le).symm
      _ = Real.sqrt 3 := by rw [hsq3]
  · intro heq
    have hsq3 : (c * h) ^ 2 = 3 := by
      rw [heq]
      exact Real.sq_sqrt (by norm_num)
    linarith

/-- Fourth-order plane-wave accuracy at $c h = \sqrt{3}$: when $c > 0$, $h > 0$, and
$c h = \sqrt{3}$, the $c^4 h^2$ term vanishes and `pseudoBubbleStencil1D` is $O(c^6 h^4)$
uniformly on $\sin(c t)$ with explicit constant bound. -/
theorem pseudoBubbleStencil1D_fourthOrder_at_sqrt3 {c h x : ℝ} (hc : 0 < c) (hh : 0 < h)
    (hch : c * h = Real.sqrt 3) :
    pseudoBubbleCoeffC4 c h = 0 ∧
      |pseudoBubbleStencil1D c h (pseudoBubbleAlpha1 c h) (fun t ↦ Real.sin (c * t)) x -
          Real.sin (c * x) * (c ^ 6 * h ^ 4 * pseudoBubbleCoeffC6 c h)| ≤
        (1 / 150) * c ^ 8 * h ^ 6 * |Real.sin (c * x)| := by
  have hlt12 : c * h < Real.sqrt 12 := by
    rw [hch]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hC4 : pseudoBubbleCoeffC4 c h = 0 :=
    (pseudoBubbleCoeffC4_eq_zero_iff hc hh hlt12).mpr hch
  have hle3 : |c * h| ≤ 3 := by
    rw [abs_of_pos (mul_pos hc hh), hch]
    exact (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
  have hb := pseudoBubbleStencil1D_sin_truncation_bound (c := c) (x := x) hh.ne' hle3
  rw [hC4, mul_zero, zero_add] at hb
  exact ⟨hC4, hb⟩

/-- Sharp pollution-reduction threshold for the $c^6 h^4$ coefficient: for $0 < c$, $0 < h$,
and $c h < \sqrt{12}$, $|C_6(c, h)| < 1 / 90 \iff c h < \sqrt{57 / 16}$. -/
theorem pseudoBubbleCoeffC6_abs_lt_iff {c h : ℝ} (hc : 0 < c) (hh : 0 < h)
    (hlt : c * h < Real.sqrt 12) :
    |pseudoBubbleCoeffC6 c h| < 1 / 90 ↔ c * h < Real.sqrt (57 / 16) := by
  have hsq : c ^ 2 * h ^ 2 < 12 := (ch_lt_sqrt_iff hc hh (by norm_num)).mp hlt
  have hden : 0 < 12 - c ^ 2 * h ^ 2 := by linarith
  have hval : pseudoBubbleCoeffC6 c h =
      (78 + 16 * c ^ 2 * h ^ 2) / (1440 * (12 - c ^ 2 * h ^ 2)) := by
    rw [pseudoBubbleCoeffC6_def]
    field_simp [hden.ne']
    ring
  have hpos_num : 0 < 78 + 16 * c ^ 2 * h ^ 2 := by positivity
  rw [hval, abs_of_pos (div_pos hpos_num (mul_pos (by norm_num) hden)),
    div_lt_iff₀ (mul_pos (by norm_num) hden), ch_lt_sqrt_iff hc hh (by norm_num)]
  constructor
  · intro hlt1; linarith
  · intro hlt2; linarith

/-- Joint intended-domain 1D non-vacuity verification at wave number $c = 100$ and uniform mesh
width $h = 1 / 100$ ($c h = 1 < \sqrt{57 / 16} < \sqrt{15 / 2} < \pi$): the midpoint tent
pseudo-bubble satisfies the Ritz projection equation with $\alpha_1 = 3 / 44$, both plane-wave
pollution coefficients $C_4$ and $C_6$ are strictly smaller in magnitude than standard 1D FEM
($1 / 12$ and $1 / 90$), and the exact 1D basis bubbles on $[0, h]$ are strictly positive and
strictly concave half-waves. -/
theorem oneDim_pseudoBubble_intended_witness :
    let c : ℝ := 100
    let h : ℝ := 1 / 100
    pseudoBubbleAlpha1 c h = 3 / 44 ∧
      (∀ i : Fin 2,
        helmholtzElemForm1D c 0 (0 + h) (fun x ↦ pseudoBubbleAlpha1 c h * tentBubble1D 0 h x)
          (tentBubble1D 0 h) =
        l2InnerElem1D 0 (0 + h) (fun x ↦ c ^ 2 * localShape1D 0 (0 + h) i x)
          (tentBubble1D 0 h)) ∧
      |pseudoBubbleCoeffC4 c h| < 1 / 12 ∧
      |pseudoBubbleCoeffC6 c h| < 1 / 90 ∧
      (∀ i : Fin 2,
        StrictConcaveOn ℝ (Set.Icc (0 : ℝ) h) (exactBasisBubble1D c 0 h i) ∧
          ∀ x ∈ Set.Ioo (0 : ℝ) h, 0 < exactBasisBubble1D c 0 h i x) := by
  intro c h
  have hc : 0 < c := by dsimp [c]; norm_num
  have hh : 0 < h := by dsimp [h]; norm_num
  have hch1 : c * h = 1 := by dsimp [c, h]; norm_num
  have hdenom : c ^ 2 * h ^ 2 ≠ 12 := by
    have : c ^ 2 * h ^ 2 = 1 := by dsimp [c, h]; norm_num
    linarith
  have hlt12 : c * h < Real.sqrt 12 := by
    rw [hch1, show (1 : ℝ) = Real.sqrt 1 by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlt15 : c * h < Real.sqrt (15 / 2) := by
    rw [hch1, show (1 : ℝ) = Real.sqrt 1 by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlt57 : c * h < Real.sqrt (57 / 16) := by
    rw [hch1, show (1 : ℝ) = Real.sqrt 1 by norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hα : pseudoBubbleAlpha1 c h = 3 / 44 := by
    rw [pseudoBubbleAlpha1_def]
    dsimp [c, h]
    norm_num
  have hpi : c * (h - 0) < Real.pi := by
    rw [sub_zero, hch1]
    linarith [Real.pi_gt_three]
  refine ⟨hα, fun i ↦ (pseudoBubbleAlpha1_galerkin_iff hh hdenom i).mpr rfl,
    (pseudoBubbleCoeffC4_abs_lt_iff hc hh hlt12).mpr hlt15,
    (pseudoBubbleCoeffC6_abs_lt_iff hc hh hlt12).mpr hlt57,
    fun i ↦ exactBasisBubble1D_pos_of_lt_pi hh hc hpi i⟩

end Papers.arxiv_2011_11021
