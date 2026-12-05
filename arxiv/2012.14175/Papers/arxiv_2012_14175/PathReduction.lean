module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Li, David Sauzin, Shanzhong Sun,
   "Hadamard Product and Resurgence Theory", arXiv:2012.14175v1, https://arxiv.org/abs/2012.14175v1.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2012_14175.Continuability
public import TauCeti.Analysis.Complex.Conformal.Continuation.Basic

import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Complex.Conformal.Continuation.Trans
import TauCeti.Analysis.Complex.Conformal.Monodromy

/-!
# Path Reduction to `C^1` Paths with Lipschitz Derivative Starting Near `0`

This module formalizes the path reduction argument from Section 2 of *Hadamard Product and
Resurgence Theory* (`arXiv:2012.14175v1`, lines 1385–1390): for a closed discrete set `Ω ⊆ ℂ`
and a germ `f` with `0 < f.radius`, proving `IsOmContinuable Ω f` reduces to checking analytic
continuation along `C^1` paths `γ : ℝ → ℂ` in `ℂ \ Ω` whose derivative `deriv γ` is globally
Lipschitz and whose initial point satisfies `0 < ‖γ 0‖ < r_bound`.

## Main declarations

* `Papers.«arxiv-2012.14175».continuesAlong_of_continuesAlong_c1Lip_near_zero`: Section 2 path
  reduction from arbitrary continuous paths to `C^1` paths with Lipschitz derivative starting in a
  punctured disc `0 < ‖γ 0‖ < r_bound`.

## Source correspondence

* Section 2 (`arXiv:2012.14175v1`, lines 1352–1390).
-/

public section

open Complex Filter Metric PowerSeries Set Topology unitInterval
open scoped ContDiff ENNReal NNReal

namespace Papers.arxiv_2012_14175

private noncomputable def cubicStep (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if 1 ≤ u then 1 else 3 * u ^ 2 - 2 * u ^ 3

private noncomputable def cubicStepDeriv (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if 1 ≤ u then 0 else 6 * u * (1 - u)

private lemma cubicStep_of_le_zero {u : ℝ} (hu : u ≤ 0) : cubicStep u = 0 := ite_eq_left hu

private lemma cubicStep_of_one_le {u : ℝ} (hu : 1 ≤ u) : cubicStep u = 1 := by
  rw [cubicStep, ite_eq_right (by linarith), ite_eq_left hu]

private lemma cubicStep_mem_Icc (u : ℝ) : cubicStep u ∈ Icc (0 : ℝ) 1 := by
  dsimp [cubicStep]
  split_ifs with h0 h1
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · push Not at h0 h1
    constructor
    · nlinarith
    · have hsq : 0 ≤ (1 - u) ^ 2 * (1 + 2 * u) := mul_nonneg (sq_nonneg _) (by linarith)
      linarith

private lemma hasDerivAt_cubicStep (u : ℝ) : HasDerivAt cubicStep (cubicStepDeriv u) u := by
  rcases lt_trichotomy u 0 with h0 | rfl | h0
  · have hev : cubicStep =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) :=
      eventuallyEq_of_mem (Iio_mem_nhds h0) fun x hx ↦ cubicStep_of_le_zero (le_of_lt hx)
    simpa [cubicStepDeriv, h0.le] using (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev
  · have hleft : HasDerivWithinAt cubicStep 0 (Iic 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Iic 0) (0 : ℝ)).congr
        (fun x hx ↦ cubicStep_of_le_zero hx) (cubicStep_of_le_zero le_rfl)
    have hright : HasDerivWithinAt cubicStep 0 (Ici 0) 0 := by
      have hpoly : HasDerivWithinAt (fun x : ℝ ↦ 3 * x ^ 2 - 2 * x ^ 3) 0 (Ici 0) 0 :=
        ((((hasDerivAt_id (0 : ℝ)).pow 2).const_mul 3).sub
          (((hasDerivAt_id (0 : ℝ)).pow 3).const_mul 2)).congr_deriv (by simp [id])
          |>.hasDerivWithinAt
      refine hpoly.congr_of_eventuallyEq_of_mem ?_ (mem_Ici.mpr le_rfl)
      filter_upwards [Ico_mem_nhdsGE (zero_lt_one)] with x hx
      rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
      · simp [cubicStep]
      · simp [cubicStep, hx_pos.not_ge, hx.2.not_ge]
    simpa [Iic_union_Ici, cubicStepDeriv] using (hleft.union hright).hasDerivAt (by simp)
  · rcases lt_trichotomy u 1 with h1 | rfl | h1
    · have hpoly : HasDerivAt (fun x : ℝ ↦ 3 * x ^ 2 - 2 * x ^ 3) (6 * u * (1 - u)) u :=
        ((((hasDerivAt_id u).pow 2).const_mul 3).sub
          (((hasDerivAt_id u).pow 3).const_mul 2)).congr_deriv (by simp [id]; ring)
      have hev : cubicStep =ᶠ[𝓝 u] fun x : ℝ ↦ 3 * x ^ 2 - 2 * x ^ 3 :=
        eventuallyEq_of_mem ((isOpen_Ioo (a := (0 : ℝ)) (b := 1)).mem_nhds ⟨h0, h1⟩)
          fun x hx ↦ by simp [cubicStep, hx.1.not_ge, hx.2.not_ge]
      simpa [cubicStepDeriv, h0.not_ge, h1.not_ge] using hpoly.congr_of_eventuallyEq hev
    · have hleft : HasDerivWithinAt cubicStep 0 (Iic 1) 1 := by
        have hpoly : HasDerivWithinAt (fun x : ℝ ↦ 3 * x ^ 2 - 2 * x ^ 3) 0 (Iic 1) 1 :=
          ((((hasDerivAt_id (1 : ℝ)).pow 2).const_mul 3).sub
            (((hasDerivAt_id (1 : ℝ)).pow 3).const_mul 2)).congr_deriv (by simp [id]; ring)
            |>.hasDerivWithinAt
        refine hpoly.congr_of_eventuallyEq_of_mem ?_ (mem_Iic.mpr le_rfl)
        filter_upwards [Ioc_mem_nhdsLE (zero_lt_one)] with x hx
        rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
        · norm_num [cubicStep]
        · simp [cubicStep, hx.1.not_ge, hx_lt.not_ge]
      have hright : HasDerivWithinAt cubicStep 0 (Ici 1) 1 :=
        (hasDerivWithinAt_const (1 : ℝ) (Ici 1) (1 : ℝ)).congr
          (fun x hx ↦ cubicStep_of_one_le hx) (cubicStep_of_one_le le_rfl)
      simpa [Iic_union_Ici, cubicStepDeriv] using (hleft.union hright).hasDerivAt (by simp)
    · have hev : cubicStep =ᶠ[𝓝 u] fun _ ↦ (1 : ℝ) :=
        eventuallyEq_of_mem (Ioi_mem_nhds h1) fun x hx ↦ cubicStep_of_one_le (le_of_lt hx)
      simpa [cubicStepDeriv, show ¬ u ≤ 0 by linarith, h1.le] using
        (hasDerivAt_const u (1 : ℝ)).congr_of_eventuallyEq hev

private lemma lipschitzWith_cubicStepDeriv : LipschitzWith 6 cubicStepDeriv := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.dist_eq]
  have hclamp : cubicStepDeriv = fun u : ℝ ↦
      6 * (projIcc (0 : ℝ) 1 zero_le_one u : ℝ) * (1 - (projIcc (0 : ℝ) 1 zero_le_one u : ℝ)) := by
    ext u
    dsimp [cubicStepDeriv]
    rcases le_or_gt u 0 with h0 | h0
    · rw [ite_eq_left h0, projIcc_of_le_left zero_le_one h0]; norm_num
    · rcases le_or_gt 1 u with h1 | h1
      · rw [ite_eq_right h0.not_ge, ite_eq_left h1, projIcc_of_right_le zero_le_one h1]; norm_num
      · rw [ite_eq_right h0.not_ge, ite_eq_right h1.not_ge,
          projIcc_of_mem zero_le_one ⟨h0.le, h1.le⟩]
  rw [hclamp]
  set px : ℝ := (projIcc (0 : ℝ) 1 zero_le_one x : ℝ)
  set py : ℝ := (projIcc (0 : ℝ) 1 zero_le_one y : ℝ)
  have hpx : px ∈ Icc (0 : ℝ) 1 := (projIcc (0 : ℝ) 1 zero_le_one x).2
  have hpy : py ∈ Icc (0 : ℝ) 1 := (projIcc (0 : ℝ) 1 zero_le_one y).2
  have hfac :
      6 * px * (1 - px) - 6 * py * (1 - py) = 6 * (1 - px - py) * (px - py) := by ring
  have hmid : |1 - px - py| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hpx.2, hpy.2], by linarith [hpx.1, hpy.1]⟩
  have hproj : |px - py| ≤ |x - y| := by
    have hcl (u : ℝ) : (projIcc (0 : ℝ) 1 zero_le_one u : ℝ) = min 1 (max 0 u) := by
      rcases le_or_gt u 0 with h0 | h0
      · rw [projIcc_of_le_left zero_le_one h0, max_eq_left h0, min_eq_right zero_le_one]
      · rcases le_or_gt 1 u with h1 | h1
        · rw [projIcc_of_right_le zero_le_one h1, max_eq_right (zero_le_one.trans h1),
            min_eq_left h1]
        · rw [projIcc_of_mem zero_le_one ⟨h0.le, h1.le⟩, max_eq_right h0.le, min_eq_right h1.le]
    dsimp [px, py]
    rw [hcl x, hcl y, abs_le]
    have hmax1 : max 0 x ≤ max 0 y + |x - y| :=
      max_le (le_add_of_le_of_nonneg (le_max_left 0 y) (abs_nonneg _))
        (by linarith [le_max_right (0 : ℝ) y, le_abs_self (x - y)])
    have hmax2 : max 0 y ≤ max 0 x + |x - y| :=
      max_le (le_add_of_le_of_nonneg (le_max_left 0 x) (abs_nonneg _))
        (by linarith [le_max_right (0 : ℝ) x, neg_le_abs (x - y)])
    have hmin1 : min 1 (max 0 x) ≤ min 1 (max 0 y) + |x - y| := by
      rw [← min_add_add_right]
      exact le_min (le_add_of_le_of_nonneg (min_le_left _ _) (abs_nonneg _))
        ((min_le_right _ _).trans hmax1)
    have hmin2 : min 1 (max 0 y) ≤ min 1 (max 0 x) + |x - y| := by
      rw [← min_add_add_right]
      exact le_min (le_add_of_le_of_nonneg (min_le_left _ _) (abs_nonneg _))
        ((min_le_right _ _).trans hmax2)
    constructor <;> linarith
  calc
    |6 * px * (1 - px) - 6 * py * (1 - py)|
      = 6 * |1 - px - py| * |px - py| := by
          rw [hfac, abs_mul, abs_mul, abs_of_nonneg (by positivity)]
    _ ≤ 6 * 1 * |x - y| := by gcongr
    _ = ((6 : ℝ≥0) : ℝ) * |x - y| := by norm_num

private lemma contDiff_cubicStep : ContDiff ℝ 1 cubicStep := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun u ↦ (hasDerivAt_cubicStep u).differentiableAt, ?_⟩
  rw [show deriv cubicStep = cubicStepDeriv from funext fun u ↦ (hasDerivAt_cubicStep u).deriv]
  exact lipschitzWith_cubicStepDeriv.continuous

private noncomputable def smoothConcat (p : ℝ → ℂ) (w₁ : ℂ) (u : ℝ) : ℂ :=
  if u ≤ 1 / 2 then p (2 * u) else p 1 + cubicStep (2 * u - 1) • (w₁ - p 1)

private lemma smoothConcat_props {p : ℝ → ℂ} {z₀ w₀ w₁ : ℂ} {L : ℝ≥0}
    (hp_cd : ContDiff ℝ 1 p) (hp_lip : LipschitzWith L (deriv p))
    (hp_left : ∀ u ≤ 0, p u = z₀) (hp_right : ∀ u ≥ 1, p u = w₀) :
    ContDiff ℝ 1 (smoothConcat p w₁) ∧
    (∃ L' : ℝ≥0, LipschitzWith L' (deriv (smoothConcat p w₁))) ∧
    (∀ u ≤ 0, smoothConcat p w₁ u = z₀) ∧
    (∀ u ≥ 1, smoothConcat p w₁ u = w₁) := by
  have hw₀ : p 1 = w₀ := hp_right 1 le_rfl
  let g₁ : ℝ → ℂ := fun u ↦ p (2 * u)
  let g₂ : ℝ → ℂ := fun u ↦ p 1 + cubicStep (2 * u - 1) • (w₁ - p 1)
  have hderiv₁ : ∀ u, HasDerivAt g₁ ((2 : ℝ) • deriv p (2 * u)) u := fun u ↦
    (hp_cd.differentiable (by simp) (2 * u)).hasDerivAt.scomp u
      (by simpa using (hasDerivAt_id u).const_mul 2)
  have hderiv₂ : ∀ u, HasDerivAt g₂ ((2 * cubicStepDeriv (2 * u - 1)) • (w₁ - p 1)) u := fun u ↦ by
    have hinner :
        HasDerivAt (fun x : ℝ ↦ cubicStep (2 * x - 1)) (2 * cubicStepDeriv (2 * u - 1)) u := by
      have hg : HasDerivAt (fun x : ℝ ↦ 2 * x - 1) 2 u := by
        simpa using ((hasDerivAt_id u).const_mul 2).sub_const 1
      have h := (hasDerivAt_cubicStep (2 * u - 1)).scomp u hg
      exact h.congr_deriv (by simp [smul_eq_mul])
    simpa [g₂] using (hinner.smul_const (w₁ - p 1)).const_add (p 1)
  let d : ℝ → ℂ := fun u ↦
    if u ≤ 1 / 2 then (2 : ℝ) • deriv p (2 * u) else (2 * cubicStepDeriv (2 * u - 1)) • (w₁ - p 1)
  have hd_half : (2 : ℝ) • deriv p (2 * (1 / 2 : ℝ)) = 0 := by
    have hderiv1 : deriv p 1 = 0 := by
      have hw : HasDerivWithinAt p 0 (Ici 1) 1 :=
        (hasDerivWithinAt_const (1 : ℝ) (Ici 1) w₀).congr (fun x hx ↦ hp_right x hx) hw₀
      have h1 : derivWithin p (Ici 1) 1 = deriv p 1 :=
        (hp_cd.differentiable (by simp) 1).hasDerivAt.hasDerivWithinAt.derivWithin
          (uniqueDiffWithinAt_Ici 1)
      exact h1.symm.trans (hw.derivWithin (uniqueDiffWithinAt_Ici 1))
    norm_num [hderiv1]
  have hd_hasDeriv : ∀ u : ℝ, HasDerivAt (smoothConcat p w₁) (d u) u := fun u ↦ by
    rcases lt_trichotomy u (1 / 2) with hu | rfl | hu
    · rw [show d u = (2 : ℝ) • deriv p (2 * u) from ite_eq_left hu.le]
      exact (hderiv₁ u).congr_of_eventuallyEq
        (eventuallyEq_of_mem (Iio_mem_nhds hu) fun x hx ↦ ite_eq_left (le_of_lt hx))
    · have hleft : HasDerivWithinAt (smoothConcat p w₁) (d (1 / 2)) (Iic (1 / 2)) (1 / 2) := by
        rw [show d (1 / 2) = (2 : ℝ) • deriv p (2 * (1 / 2)) from ite_eq_left le_rfl]
        exact (hderiv₁ (1 / 2)).hasDerivWithinAt.congr
          (fun x hx ↦ ite_eq_left (mem_Iic.mp hx)) (ite_eq_left le_rfl)
      have hright : HasDerivWithinAt (smoothConcat p w₁) (d (1 / 2)) (Ici (1 / 2)) (1 / 2) := by
        have hd2 : (2 * cubicStepDeriv (2 * (1 / 2 : ℝ) - 1)) • (w₁ - p 1) = d (1 / 2) := by
          simp only [d, le_rfl, ↓reduceIte, hd_half]; norm_num [cubicStepDeriv]
        rw [← hd2]
        refine (hderiv₂ (1 / 2)).hasDerivWithinAt.congr_of_eventuallyEq_of_mem
          ?_ (mem_Ici.mpr le_rfl)
        filter_upwards [self_mem_nhdsWithin] with x hx
        rcases eq_or_lt_of_le hx with rfl | hx_gt
        · simp [smoothConcat, g₂, cubicStep]
        · rw [smoothConcat, ite_eq_right hx_gt.not_ge]
      simpa [Iic_union_Ici] using (hleft.union hright).hasDerivAt (by simp)
    · rw [show d u = (2 * cubicStepDeriv (2 * u - 1)) • (w₁ - p 1) from ite_eq_right hu.not_ge]
      exact (hderiv₂ u).congr_of_eventuallyEq
        (eventuallyEq_of_mem (Ioi_mem_nhds hu) fun x hx ↦ ite_eq_right (not_le_of_gt hx))
  have hd_eq : deriv (smoothConcat p w₁) = d := funext fun u ↦ (hd_hasDeriv u).deriv
  have hd_lip : ∃ L' : ℝ≥0, LipschitzWith L' d := by
    let d₁ : ℝ → ℂ := fun u ↦ (2 : ℝ) • deriv p (2 * u)
    let d₂ : ℝ → ℂ := fun u ↦ (2 * cubicStepDeriv (2 * u - 1)) • (w₁ - p 1)
    have hd₁_lip : LipschitzWith (4 * L) d₁ := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [dist_eq_norm, show d₁ x - d₁ y = (2 : ℝ) • (deriv p (2 * x) - deriv p (2 * y)) by
        simp [d₁, smul_sub], norm_smul, Real.norm_of_nonneg (by positivity)]
      calc
        2 * ‖deriv p (2 * x) - deriv p (2 * y)‖
          ≤ 2 * ((L : ℝ) * dist (2 * x) (2 * y)) := by
            rw [← dist_eq_norm]; gcongr; exact hp_lip.dist_le_mul _ _
        _ = 2 * ((L : ℝ) * (2 * dist x y)) := by
          rw [Real.dist_eq, Real.dist_eq, show 2 * x - 2 * y = 2 * (x - y) by ring,
            abs_mul, abs_of_nonneg (by positivity)]
        _ = ((4 * L : ℝ≥0) : ℝ) * dist x y := by push_cast; ring
    have hd₂_lip : LipschitzWith (24 * ‖w₁ - p 1‖₊) d₂ := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [dist_eq_norm]
      have hsub : d₂ x - d₂ y =
          (2 * (cubicStepDeriv (2 * x - 1) - cubicStepDeriv (2 * y - 1))) • (w₁ - p 1) := by
        dsimp [d₂]; simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      have hcs : |cubicStepDeriv (2 * x - 1) - cubicStepDeriv (2 * y - 1)| ≤
          6 * (2 * dist x y) := by
        refine (lipschitzWith_cubicStepDeriv.dist_le_mul (2 * x - 1) (2 * y - 1)).trans_eq ?_
        rw [Real.dist_eq, show (2 * x - 1) - (2 * y - 1) = 2 * (x - y) by ring,
          abs_mul, abs_of_nonneg (by positivity)]
        norm_num [Real.dist_eq]
      calc
        2 * |cubicStepDeriv (2 * x - 1) - cubicStepDeriv (2 * y - 1)| * ‖w₁ - p 1‖
          ≤ 2 * (6 * (2 * dist x y)) * ‖w₁ - p 1‖ := by gcongr
        _ = ((24 * ‖w₁ - p 1‖₊ : ℝ≥0) : ℝ) * dist x y := by push_cast; ring
    have hd₁_half : d₁ (1 / 2) = 0 := hd_half
    have hd₂_half : d₂ (1 / 2) = 0 := by norm_num [d₂, cubicStepDeriv]
    refine ⟨max (4 * L) (24 * ‖w₁ - p 1‖₊), LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    set L' : ℝ := max ((4 * L : ℝ≥0) : ℝ) ((24 * ‖w₁ - p 1‖₊ : ℝ≥0) : ℝ)
    have hL'1 : ((4 * L : ℝ≥0) : ℝ) ≤ L' := le_max_left _ _
    have hL'2 : ((24 * ‖w₁ - p 1‖₊ : ℝ≥0) : ℝ) ≤ L' := le_max_right _ _
    rw [show ((max (4 * L) (24 * ‖w₁ - p 1‖₊) : ℝ≥0) : ℝ) = L' by push_cast; rfl]
    rcases le_or_gt x (1 / 2) with hx | hx <;> rcases le_or_gt y (1 / 2) with hy | hy
    · simp only [d, ite_eq_left hx, ite_eq_left hy]
      exact (hd₁_lip.dist_le_mul x y).trans (mul_le_mul_of_nonneg_right hL'1 dist_nonneg)
    · simp only [d, ite_eq_left hx, ite_eq_right hy.not_ge]
      calc
        dist (d₁ x) (d₂ y) ≤ dist (d₁ x) (d₁ (1 / 2)) + dist (d₂ (1 / 2)) (d₂ y) := by
          rw [hd₁_half, hd₂_half]; exact dist_triangle (d₁ x) 0 (d₂ y)
        _ ≤ L' * dist x (1 / 2) + L' * dist (1 / 2) y := add_le_add
          ((hd₁_lip.dist_le_mul x (1 / 2)).trans (mul_le_mul_of_nonneg_right hL'1 dist_nonneg))
          ((hd₂_lip.dist_le_mul (1 / 2) y).trans (mul_le_mul_of_nonneg_right hL'2 dist_nonneg))
        _ = L' * dist x y := by
          rw [Real.dist_eq, Real.dist_eq, Real.dist_eq,
            abs_of_nonpos (sub_nonpos.mpr hx), abs_of_nonpos (sub_nonpos.mpr hy.le),
            abs_of_nonpos (sub_nonpos.mpr (hx.trans hy.le))]
          ring
    · simp only [d, ite_eq_right hx.not_ge, ite_eq_left hy]
      calc
        dist (d₂ x) (d₁ y) ≤ dist (d₂ x) (d₂ (1 / 2)) + dist (d₁ (1 / 2)) (d₁ y) := by
          rw [hd₁_half, hd₂_half]; exact dist_triangle (d₂ x) 0 (d₁ y)
        _ ≤ L' * dist x (1 / 2) + L' * dist (1 / 2) y := add_le_add
          ((hd₂_lip.dist_le_mul x (1 / 2)).trans (mul_le_mul_of_nonneg_right hL'2 dist_nonneg))
          ((hd₁_lip.dist_le_mul (1 / 2) y).trans (mul_le_mul_of_nonneg_right hL'1 dist_nonneg))
        _ = L' * dist x y := by
          rw [Real.dist_eq, Real.dist_eq, Real.dist_eq,
            abs_of_nonneg (sub_nonneg.mpr hx.le), abs_of_nonneg (sub_nonneg.mpr hy),
            abs_of_nonneg (sub_nonneg.mpr (hy.trans hx.le))]
          ring
    · simp only [d, ite_eq_right hx.not_ge, ite_eq_right hy.not_ge]
      exact (hd₂_lip.dist_le_mul x y).trans (mul_le_mul_of_nonneg_right hL'2 dist_nonneg)
  refine ⟨?_, ?_, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · rw [contDiff_one_iff_deriv]
    obtain ⟨_, hdlip⟩ := hd_lip
    exact ⟨fun u ↦ (hd_hasDeriv u).differentiableAt, hd_eq ▸ hdlip.continuous⟩
  · rw [hd_eq]; exact hd_lip
  · rw [smoothConcat, ite_eq_left (by linarith : u ≤ 1 / 2)]; exact hp_left (2 * u) (by linarith)
  · rw [smoothConcat, ite_eq_right (by linarith : ¬ u ≤ 1 / 2),
      cubicStep_of_one_le (by linarith : 1 ≤ 2 * u - 1), one_smul]
    ring

private lemma exists_mem_sphere_not_mem_lines {r : ℝ} (hr : 0 < r) (γ₀ : ℂ) (S : Finset ℂ)
    (hS : ∀ α ∈ S, α ≠ γ₀) :
    ∃ z₀ : ℂ, ‖z₀‖ = r ∧ ∀ α ∈ S, ∀ t : ℝ, (1 - t) • γ₀ + t • z₀ ≠ α := by
  let c : ℕ → ℂ := fun k ↦ (1 + Complex.I * (k : ℂ)) / (1 - Complex.I * (k : ℂ))
  have hc_norm (k : ℕ) : ‖c k‖ = 1 := by
    have hden : 1 - Complex.I * (k : ℂ) ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; simp at this
    rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hden)]
    have hconj : starRingEnd ℂ (1 + Complex.I * (k : ℂ)) = 1 - Complex.I * (k : ℂ) := by
      simp [Complex.conj_I, sub_eq_add_neg]
    simpa [hconj] using (Complex.norm_conj (1 + Complex.I * (k : ℂ))).symm
  have hc_inj : Function.Injective c := by
    intro m n hmn
    have hm : 1 - Complex.I * (m : ℂ) ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp at this
    have hn : 1 - Complex.I * (n : ℂ) ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp at this
    have him := congrArg Complex.im ((div_eq_div_iff hm hn).mp hmn)
    simp only [Complex.mul_im, Complex.add_im, Complex.sub_im, Complex.add_re, Complex.sub_re,
      Complex.one_im, Complex.one_re, Complex.I_im, Complex.I_re, Complex.natCast_im,
      Complex.natCast_re] at him
    have : (m : ℝ) = (n : ℝ) := by linarith
    exact Nat.cast_injective this
  have hbad_fin : ∀ α ∈ S,
      {k : ℕ | ∃ t : ℝ, (1 - t) • γ₀ + t • ((r : ℂ) * c k) = α}.Finite := by
    intro α hα
    have hne : α - γ₀ ≠ 0 := sub_ne_zero.mpr (hS α hα)
    let A : ℝ := ‖α - γ₀‖ ^ 2
    let B : ℝ := 2 * (γ₀.re * (α - γ₀).re + γ₀.im * (α - γ₀).im)
    let C : ℝ := ‖γ₀‖ ^ 2 - r ^ 2
    have hA : 0 < A := sq_pos_of_pos (norm_pos_iff.mpr hne)
    let disc : ℝ := B ^ 2 - 4 * A * C
    have hroot : ∀ k : ℕ, (∃ t : ℝ, (1 - t) • γ₀ + t • ((r : ℂ) * c k) = α) →
        ∃ s : ℝ, (A * s ^ 2 + B * s + C = 0) ∧ (r : ℂ) * c k = γ₀ + (s : ℂ) * (α - γ₀) := by
      rintro k ⟨t, ht⟩
      have ht0 : t ≠ 0 := by
        rintro rfl
        simp only [sub_zero, one_smul, zero_smul, add_zero] at ht
        exact hS α hα ht.symm
      have hz : (r : ℂ) * c k = γ₀ + ((t⁻¹ : ℝ) : ℂ) * (α - γ₀) := by
        have h1 : (t : ℂ) * ((r : ℂ) * c k - γ₀) = α - γ₀ := by
          calc
            (t : ℂ) * ((r : ℂ) * c k - γ₀)
              = ((1 - t) • γ₀ + t • ((r : ℂ) * c k)) - γ₀ := by
                simp only [Complex.real_smul, ofReal_sub, ofReal_one]; ring
            _ = α - γ₀ := by rw [ht]
        have h2 : (r : ℂ) * c k - γ₀ = ((t⁻¹ : ℝ) : ℂ) * (α - γ₀) := by
          rw [← h1, ← mul_assoc]
          simp [ofReal_ne_zero.mpr ht0]
        exact eq_add_of_sub_eq' h2
      refine ⟨t⁻¹, ?_, hz⟩
      have hnorm : ‖(r : ℂ) * c k‖ ^ 2 = r ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, hc_norm k, mul_one]
      rw [hz] at hnorm
      have hsq : ‖γ₀ + ((t⁻¹ : ℝ) : ℂ) * (α - γ₀)‖ ^ 2 =
          A * (t⁻¹) ^ 2 + B * t⁻¹ + C + r ^ 2 := by
        simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          add_zero, A, B, C]
        ring
      linarith
    have hroots_fin : {s : ℝ | A * s ^ 2 + B * s + C = 0}.Finite := by
      let r₁ : ℝ := (-B + Real.sqrt disc) / (2 * A)
      let r₂ : ℝ := (-B - Real.sqrt disc) / (2 * A)
      refine ((Set.finite_singleton r₂).insert r₁).subset fun s hs ↦ ?_
      have hsq : (2 * A * s + B) ^ 2 = disc := by
        change A * s ^ 2 + B * s + C = 0 at hs
        dsimp [disc]; nlinarith
      have hsq_sqrt : (2 * A * s + B) ^ 2 = (Real.sqrt disc) ^ 2 := by
        rw [hsq, Real.sq_sqrt (by rw [← hsq]; positivity)]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_sqrt with h | h
      · left; dsimp [r₁]; rw [eq_div_iff (by positivity)]; linarith
      · right; dsimp [r₂]; rw [mem_singleton_iff, eq_div_iff (by positivity)]; linarith
    let f_s : ℝ → ℂ := fun s ↦ γ₀ + (s : ℂ) * (α - γ₀)
    have hinj_rc : Function.Injective fun k : ℕ ↦ (r : ℂ) * c k :=
      fun m n h ↦ hc_inj (mul_left_cancel₀ (ofReal_ne_zero.mpr hr.ne') h)
    refine ((hroots_fin.image f_s).preimage hinj_rc.injOn).subset fun k hk ↦ ?_
    obtain ⟨s, hs0, hseq⟩ := hroot k hk
    exact ⟨s, hs0, hseq.symm⟩
  have hunion_fin : (⋃ α ∈ S, {k : ℕ | ∃ t : ℝ, (1 - t) • γ₀ + t • ((r : ℂ) * c k) = α}).Finite :=
    S.finite_toSet.biUnion fun α hα ↦ hbad_fin α hα
  obtain ⟨k, hk⟩ := (Set.infinite_univ.sdiff hunion_fin).nonempty
  refine ⟨(r : ℂ) * c k, ?_, fun α hα t ht ↦ hk.2 (mem_biUnion hα ⟨t, ht⟩)⟩
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, hc_norm k, mul_one]

private lemma reparam_concat_step {δ α : I → ℂ} {z₀ w₀ : ℂ} {k N : ℕ} (hk : k ≠ 0)
    (hN : (0 : ℝ) < N) (hδ_cont : Continuous δ) (hα_cont : Continuous α) (hα0 : α 0 = w₀)
    (hδ0 : δ 0 = z₀) (hw0 : δ (projIcc (0 : ℝ) 1 zero_le_one ((k : ℝ) / N)) = w₀)
    (hα_eq : α = fun t : I ↦ δ (projIcc (0 : ℝ) 1 zero_le_one (((k : ℝ) + t) / N))) :
    ∃ (p_k : Path z₀ w₀) (p_step : Path w₀ (α 1)) (φ : I → I),
      (⇑p_k = fun t : I ↦ δ (projIcc (0 : ℝ) 1 zero_le_one ((k : ℝ) / N * t))) ∧
      (⇑p_step = α) ∧ Continuous φ ∧ φ 0 = 0 ∧ φ 1 = 1 ∧
      EqOn (fun t : I ↦ δ (projIcc (0 : ℝ) 1 zero_le_one (((k + 1 : ℕ) : ℝ) / N * t)))
        (⇑(p_k.trans p_step) ∘ φ) univ := by
  let ι : ℝ → I := projIcc (0 : ℝ) 1 zero_le_one
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  let p_k : Path z₀ w₀ :=
    ⟨⟨fun t : I ↦ δ (ι ((k : ℝ) / N * t)),
      hδ_cont.comp (continuous_projIcc.comp (by fun_prop))⟩,
      by simp only [ι, mul_zero, projIcc_left, Set.Icc.coe_zero]; exact hδ0,
      by simpa [ι] using hw0⟩
  let p_step : Path w₀ (α 1) := ⟨⟨α, hα_cont⟩, hα0, rfl⟩
  let c₀ : ℝ := (k : ℝ) / ((k : ℝ) + 1)
  let φ_fun : ℝ → ℝ := fun t ↦
    if t ≤ c₀ then (((k : ℝ) + 1) / (2 * (k : ℝ))) * t
    else 1 / 2 + (((k : ℝ) + 1) / 2) * (t - c₀)
  have hφ_cont_fun : Continuous φ_fun := by
    refine continuous_if_le continuous_id continuous_const (by fun_prop) (by fun_prop) fun t ht ↦ ?_
    rw [ht]
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    simp only [c₀, sub_self, mul_zero, add_zero]
    field_simp [hk_pos.ne', hk1]
  let φ : I → I := fun t ↦ ι (φ_fun t)
  have hφ_mem : ∀ t : I, φ_fun (t : ℝ) ∈ Icc (0 : ℝ) 1 := fun t ↦ by
    dsimp [φ_fun]
    split_ifs with ht
    · exact ⟨mul_nonneg (by positivity) t.2.1, calc
        (((k : ℝ) + 1) / (2 * (k : ℝ))) * t ≤ (((k : ℝ) + 1) / (2 * (k : ℝ))) * c₀ := by gcongr
        _ = 1 / 2 := by dsimp [c₀]; field_simp [hk_pos.ne']
        _ ≤ 1 := by norm_num⟩
    · push Not at ht
      have hrw : 1 - c₀ = 1 / ((k : ℝ) + 1) := by dsimp [c₀]; field_simp; ring
      exact ⟨by have : 0 ≤ ((k : ℝ) + 1) / 2 * ((t : ℝ) - c₀) :=
          mul_nonneg (by positivity) (sub_nonneg.mpr ht.le); linarith,
        calc 1 / 2 + (((k : ℝ) + 1) / 2) * ((t : ℝ) - c₀)
            ≤ 1 / 2 + (((k : ℝ) + 1) / 2) * (1 - c₀) := by gcongr; exact t.2.2
          _ = 1 := by rw [hrw]; field_simp; ring⟩
  refine ⟨p_k, p_step, φ, rfl, rfl,
    continuous_projIcc.comp (hφ_cont_fun.comp continuous_subtype_val), ?_, ?_, ?_⟩
  · ext; simp [φ, φ_fun, ι, show (0 : ℝ) ≤ c₀ by positivity]
  · ext
    have hc0_lt : ¬ (1 : ℝ) ≤ c₀ :=
      not_le.mpr (by dsimp [c₀]; rw [div_lt_one (by positivity)]; linarith)
    simp only [φ, ι, projIcc_of_mem zero_le_one (hφ_mem 1), Set.Icc.coe_one, φ_fun]
    rw [ite_eq_right hc0_lt]
    have hrw : 1 - c₀ = 1 / ((k : ℝ) + 1) := by dsimp [c₀]; field_simp; ring
    rw [hrw]; field_simp; ring
  · intro t _
    symm
    dsimp [Function.comp_apply]
    by_cases ht : (t : ℝ) ≤ c₀
    · have hφ_le : (φ t : ℝ) ≤ 1 / 2 := by
        rw [show (φ t : ℝ) = φ_fun t from by simp [φ, ι, projIcc_of_mem zero_le_one (hφ_mem t)]]
        simp only [φ_fun, ite_eq_left ht]
        calc
          (((k : ℝ) + 1) / (2 * (k : ℝ))) * t ≤ (((k : ℝ) + 1) / (2 * (k : ℝ))) * c₀ := by gcongr
          _ = 1 / 2 := by dsimp [c₀]; field_simp [hk_pos.ne']
      have hmem1 : 2 * (φ t : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [(φ t).2.1], by linarith⟩
      have heq1 : ((ι (2 * (φ t : ℝ)) : I) : ℝ) = 2 * (φ t : ℝ) := by
        simp [ι, projIcc_of_mem zero_le_one hmem1]
      rw [← Path.extend_extends', Path.extend_trans_of_le_half p_k p_step (by simpa using hφ_le),
        ← heq1, Path.extend_extends' p_k]
      have h2φ : ((ι (2 * (φ t : ℝ)) : I) : ℝ) = (((k : ℝ) + 1) / (k : ℝ)) * t := by
        rw [heq1, show (φ t : ℝ) = φ_fun t from
          by simp [φ, ι, projIcc_of_mem zero_le_one (hφ_mem t)]]
        simp only [φ_fun, ite_eq_left ht]; ring
      change δ (ι ((k : ℝ) / N * ((ι (2 * (φ t : ℝ)) : I) : ℝ))) =
        δ (ι (((k + 1 : ℕ) : ℝ) / N * (t : ℝ)))
      rw [h2φ]
      congr 2; push_cast; field_simp [hk_pos.ne']
    · push Not at ht
      have hφ_gt : 1 / 2 < (φ t : ℝ) := by
        rw [show (φ t : ℝ) = φ_fun t from by simp [φ, ι, projIcc_of_mem zero_le_one (hφ_mem t)]]
        simp only [φ_fun, ite_eq_right ht.not_ge]
        linarith [mul_pos (show 0 < ((k : ℝ) + 1) / 2 by positivity) (sub_pos.mpr ht)]
      have hmem2 : 2 * (φ t : ℝ) - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [(φ t).2.2]⟩
      have heq2 : ((ι (2 * (φ t : ℝ) - 1) : I) : ℝ) = 2 * (φ t : ℝ) - 1 := by
        simp [ι, projIcc_of_mem zero_le_one hmem2]
      rw [← Path.extend_extends', Path.extend_trans_of_half_le p_k p_step (by linarith),
        ← heq2, Path.extend_extends' p_step]
      have h2φ : ((ι (2 * (φ t : ℝ) - 1) : I) : ℝ) = ((k : ℝ) + 1) * t - k := by
        rw [heq2, show (φ t : ℝ) = φ_fun t from
          by simp [φ, ι, projIcc_of_mem zero_le_one (hφ_mem t)]]
        simp only [φ_fun, ite_eq_right ht.not_ge, c₀]
        have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hk1]; ring
      change α (ι (2 * (φ t : ℝ) - 1)) = δ (ι (((k + 1 : ℕ) : ℝ) / N * (t : ℝ)))
      rw [hα_eq]
      dsimp only
      rw [h2φ]
      congr 2; push_cast; ring

/-- **Path reduction (Section 2)**: to establish that `f` is `Ω`-continuable (when `0 < f.radius`
and `Ω` is closed and discrete), it suffices to show `f.evalAt` continues along every `C^1` path
`γ : ℝ → ℂ` in `ℂ \ Ω` with globally Lipschitz derivative and `0 < ‖γ 0‖ < r_bound`. -/
theorem continuesAlong_of_continuesAlong_c1Lip_near_zero {Ω : Set ℂ}
    {f : PowerSeries ℂ} (hf0 : 0 < f.radius) (hΩ : IsClosed Ω) (hΩd : DiscreteTopology Ω)
    {r_bound : ℝ} (hr_bound : 0 < r_bound)
    (hc1 : ∀ (γ : ℝ → ℂ) (L : ℝ≥0),
      ContDiff ℝ 1 γ → LipschitzWith L (deriv γ) → (∀ t : I, γ t ∉ Ω) →
      0 < ‖γ 0‖ → ‖γ 0‖ < r_bound → γ (0 : ℝ) ∈ openDiscOfConvergence f →
      TauCeti.ContinuesAlong f.evalAt (fun t : I ↦ γ t)) :
    IsOmContinuable Ω f := by
  refine ⟨hf0, fun γ hγc hγΩ hγ0 ↦ ?_⟩
  obtain ⟨r₁_nn, hr₁_pos_nn, hr₁_f⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hf0
  let r₀ : ℝ := min (min (r₁_nn : ℝ) r_bound) 1 / 2
  have hr₀_pos : 0 < r₀ := by
    have hr1 : 0 < (r₁_nn : ℝ) := NNReal.coe_pos.mpr (by exact_mod_cast hr₁_pos_nn)
    positivity
  have hr₀_lt_bound : r₀ < r_bound := by
    have : r₀ ≤ r_bound / 2 := by
      dsimp [r₀]
      linarith [min_le_left (min (r₁_nn : ℝ) r_bound) 1, min_le_right (r₁_nn : ℝ) r_bound]
    linarith
  have hr₀_lt_r1 : r₀ < (r₁_nn : ℝ) := by
    have : r₀ ≤ (r₁_nn : ℝ) / 2 := by
      dsimp [r₀]
      linarith [min_le_left (min (r₁_nn : ℝ) r_bound) 1, min_le_left (r₁_nn : ℝ) r_bound]
    have hr1 : 0 < (r₁_nn : ℝ) := NNReal.coe_pos.mpr (by exact_mod_cast hr₁_pos_nn)
    linarith
  have hS0_fin : (Ω ∩ closedBall (0 : ℂ) (max ‖γ 0‖ r₀)).Finite :=
    (isClosed_and_discreteTopology_iff_finite_inter_closedBall Ω).mp ⟨hΩ, hΩd⟩
      (max ‖γ 0‖ r₀) (lt_of_lt_of_le hr₀_pos (le_max_right _ _))
  obtain ⟨z₀, hz₀_norm, hz₀_avoid⟩ := exists_mem_sphere_not_mem_lines hr₀_pos (γ 0) hS0_fin.toFinset
    fun α hα heq ↦ hγΩ 0 (heq ▸ (hS0_fin.mem_toFinset.mp hα).1)
  have hz₀_pos : 0 < ‖z₀‖ := hz₀_norm.symm ▸ hr₀_pos
  have hz₀_lt_bound : ‖z₀‖ < r_bound := hz₀_norm.symm ▸ hr₀_lt_bound
  have hz₀_disc : z₀ ∈ openDiscOfConvergence f := by
    rw [mem_openDiscOfConvergence]
    have h1 : (‖z₀‖₊ : ℝ≥0∞) < (r₁_nn : ℝ≥0∞) := by
      rw [ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nnNorm, hz₀_norm]
      exact hr₀_lt_r1
    exact h1.trans hr₁_f
  have hz₀_compl : z₀ ∉ Ω := fun hzΩ ↦ hz₀_avoid z₀
    (hS0_fin.mem_toFinset.mpr ⟨hzΩ, mem_closedBall_zero_iff.mpr (hz₀_norm ▸ le_max_right _ _)⟩)
    1 (by simp)
  let seg_fun : I → ℂ := fun t ↦ (1 - (t : ℝ)) • z₀ + (t : ℝ) • γ 0
  have hseg_disc : ∀ t : I, seg_fun t ∈ openDiscOfConvergence f := fun t ↦
    (convex_openDiscOfConvergence f) hz₀_disc hγ0 (sub_nonneg.mpr t.2.2) t.2.1 (by ring)
  have hseg_compl : ∀ t : I, seg_fun t ∉ Ω := fun t htΩ ↦ by
    have h1t : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have hnorm_le : ‖seg_fun t‖ ≤ max ‖γ 0‖ r₀ := by
      calc
        ‖(1 - (t : ℝ)) • z₀ + (t : ℝ) • γ 0‖
          ≤ (1 - (t : ℝ)) * ‖z₀‖ + (t : ℝ) * ‖γ 0‖ :=
            (norm_add_le _ _).trans (add_le_add
              (by rw [norm_smul, Real.norm_of_nonneg h1t])
              (by rw [norm_smul, Real.norm_of_nonneg ht0]))
        _ ≤ (1 - (t : ℝ)) * max ‖γ 0‖ r₀ + (t : ℝ) * max ‖γ 0‖ r₀ :=
            add_le_add (mul_le_mul_of_nonneg_left (hz₀_norm ▸ le_max_right _ _) h1t)
              (mul_le_mul_of_nonneg_left (le_max_left _ _) ht0)
        _ = max ‖γ 0‖ r₀ := by ring
    exact hz₀_avoid (seg_fun t)
      (hS0_fin.mem_toFinset.mpr ⟨htΩ, mem_closedBall_zero_iff.mpr hnorm_le⟩)
      (1 - (t : ℝ)) (by simp [seg_fun]; ring_nf)
  let p_seg : Path z₀ (γ 0) := ⟨⟨seg_fun, by fun_prop⟩, by simp [seg_fun], by simp [seg_fun]⟩
  let p_γ : Path (γ 0) (γ 1) := ⟨⟨γ, hγc⟩, rfl, rfl⟩
  let δ : I → ℂ := ⇑(p_seg.trans p_γ)
  have hδ_cont : Continuous δ := (p_seg.trans p_γ).continuous
  have hδ_compl : ∀ t : I, δ t ∉ Ω := fun t ↦ by
    have hmem : δ t ∈ range (p_seg.trans p_γ) := mem_range_self t
    rw [Path.trans_range] at hmem
    rcases hmem with ⟨s, hs⟩ | ⟨s, hs⟩ <;> rw [← hs]
    · exact hseg_compl s
    · exact hγΩ s
  obtain ⟨ε, hε_pos, hε_compl⟩ :=
    (isCompact_range hδ_cont).exists_thickening_subset_open hΩ.isOpen_compl
      (range_subset_iff.mpr hδ_compl)
  obtain ⟨η, hη_pos, hη_uc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hδ_cont) (ε / 2) (half_pos hε_pos)
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (1 / η)
  have hN_pos : 0 < N := by
    by_contra h
    have hN0 : N = 0 := by omega
    rw [hN0, Nat.cast_zero] at hN_gt
    exact absurd (div_pos one_pos hη_pos) hN_gt.not_gt
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  let ι : ℝ → I := projIcc (0 : ℝ) 1 zero_le_one
  have hind : ∀ k : ℕ, k ≤ N →
      ∃ (F_k : I → ℂ → ℂ) (σ_k : ℝ → ℂ) (L_k : ℝ≥0),
        TauCeti.IsAnalyticContinuationAlong F_k (fun t : I ↦ δ (ι ((k : ℝ) / N * t))) univ ∧
        F_k 0 =ᶠ[𝓝 z₀] f.evalAt ∧ ContDiff ℝ 1 σ_k ∧ LipschitzWith L_k (deriv σ_k) ∧
        (∀ t : I, σ_k t ∉ Ω) ∧ (∀ u ≤ 0, σ_k u = z₀) ∧
        (∀ u ≥ 1, σ_k u = δ (ι ((k : ℝ) / N))) ∧
        ∃ G_k : I → ℂ → ℂ,
          TauCeti.IsAnalyticContinuationAlong G_k (fun t : I ↦ σ_k t) univ ∧
          G_k 0 =ᶠ[𝓝 z₀] f.evalAt ∧ G_k 1 =ᶠ[𝓝 (δ (ι ((k : ℝ) / N)))] F_k 1 := by
    intro k hk
    induction k with
    | zero =>
      have h0 : δ (ι ((0 : ℕ) / (N : ℝ))) = z₀ := by
        simp only [Nat.cast_zero, zero_div, ι, projIcc_left]; exact (p_seg.trans p_γ).source
      have hconst0 : TauCeti.IsAnalyticContinuationAlong (fun _ : I ↦ f.evalAt)
          (fun t : I ↦ δ (ι (((0 : ℕ) : ℝ) / N * t))) univ :=
        (TauCeti.IsAnalyticContinuationAlong.const continuousOn_const fun _ _ ↦
          analyticOnNhd_evalAt_openDiscOfConvergence f z₀ hz₀_disc).congr_path
          (fun _ _ ↦ by
            simp only [Nat.cast_zero, zero_div, zero_mul, ι, projIcc_left]
            exact (p_seg.trans p_γ).source)
      refine ⟨fun _ ↦ f.evalAt, fun _ ↦ z₀, 0,
        hconst0, .rfl, contDiff_const, ?_, fun _ ↦ hz₀_compl, fun _ _ ↦ rfl,
        fun _ _ ↦ h0.symm, fun _ ↦ f.evalAt,
        TauCeti.IsAnalyticContinuationAlong.const continuousOn_const fun _ _ ↦
          analyticOnNhd_evalAt_openDiscOfConvergence f z₀ hz₀_disc,
        .rfl, .rfl⟩
      simp only [deriv_const']; exact LipschitzWith.const 0
    | succ k ih =>
      obtain ⟨F_k, σ_k, L_k, hF_k, hF_k0, hσ_cd, hσ_lip, hσ_compl, hσ_left, hσ_right,
        G_k, hG_k, hG_k0, hG_k1⟩ := ih (Nat.le_of_succ_le hk)
      let t_k : I := ι ((k : ℝ) / N)
      let w₀ : ℂ := δ t_k
      let α : I → ℂ := fun t ↦ δ (ι (((k : ℝ) + t) / N))
      have hα_cont : Continuous α := hδ_cont.comp (continuous_projIcc.comp (by fun_prop))
      have hα0 : α 0 = w₀ := by dsimp [α, w₀, t_k]; simp
      have hα_ball : ∀ t : I, α t ∈ ball w₀ (ε / 2) := fun t ↦ by
        rw [mem_ball, dist_comm]; apply hη_uc
        have hmem_k : (k : ℝ) / N ∈ Icc (0 : ℝ) 1 :=
          ⟨by positivity, (div_le_one hN_real).mpr (by exact_mod_cast Nat.le_of_succ_le hk)⟩
        have hmem_kt : ((k : ℝ) + t) / N ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (add_nonneg (Nat.cast_nonneg k) t.2.1) hN_real.le,
            (div_le_one hN_real).mpr (by
              have h1 : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
              linarith [t.2.2])⟩
        rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
        dsimp [t_k, ι]
        rw [projIcc_of_mem zero_le_one hmem_kt, projIcc_of_mem zero_le_one hmem_k,
          show ((k : ℝ) + t) / N - (k : ℝ) / N = (t : ℝ) / N by ring,
          abs_of_nonneg (div_nonneg t.2.1 hN_real.le)]
        calc
          (t : ℝ) / N ≤ 1 / N := div_le_div_of_nonneg_right t.2.2 hN_real.le
          _ < η := (div_lt_iff₀ hN_real).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hη_pos).mp hN_gt)
      let K : I × I → ℂ := fun p ↦ w₀ + cubicStep p.2 • (α p.1 - w₀)
      have hK_cont : Continuous K := Continuous.add continuous_const
        (Continuous.smul (contDiff_cubicStep.continuous.comp
          (continuous_subtype_val.comp continuous_snd))
          ((hα_cont.comp continuous_fst).sub continuous_const))
      have hK_compl : ∀ p : I × I, K p ∉ Ω := fun p ↦ by
        have hmem : (cubicStep (p.2 : ℝ) : ℝ) ∈ Icc (0 : ℝ) 1 := cubicStep_mem_Icc p.2
        have hball : K p ∈ ball w₀ (ε / 2) := by
          rw [mem_ball, dist_eq_norm, show K p - w₀ = cubicStep (p.2 : ℝ) • (α p.1 - w₀) by
            simp [K], norm_smul, Real.norm_of_nonneg hmem.1]
          have hα_dist : ‖α p.1 - w₀‖ < ε / 2 := by
            simpa [dist_eq_norm] using mem_ball.mp (hα_ball p.1)
          exact (mul_le_mul_of_nonneg_right hmem.2 (norm_nonneg _)).trans_lt
            (by simpa using hα_dist)
        exact hε_compl (mem_thickening_iff.mpr ⟨w₀, mem_range_self t_k,
          (mem_ball.mp hball).trans (half_lt_self hε_pos)⟩)
      have hrow : ∀ t : I, ∃ f_t H_t : I → ℂ → ℂ,
          TauCeti.IsAnalyticContinuationAlong f_t (fun x : I ↦ K (t, x)) univ ∧
          f_t 0 =ᶠ[𝓝 w₀] F_k 1 ∧
          TauCeti.IsAnalyticContinuationAlong H_t (fun u : I ↦ smoothConcat σ_k (α t) u) univ ∧
          H_t 0 =ᶠ[𝓝 z₀] f.evalAt ∧ H_t 1 =ᶠ[𝓝 (α t)] f_t 1 := fun t ↦ by
        let σ_t := smoothConcat σ_k (α t)
        obtain ⟨hσt_cd, ⟨Lt, hσt_lip⟩, hσt_left, hσt_right⟩ :=
          smoothConcat_props hσ_cd hσ_lip hσ_left hσ_right
        have hσt_compl : ∀ u : I, σ_t u ∉ Ω := fun u ↦ by
          by_cases hu : (u : ℝ) ≤ 1 / 2
          · have hmem1 : 2 * (u : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [u.2.1], by linarith⟩
            have heq1 : ((ι (2 * (u : ℝ)) : I) : ℝ) = 2 * u := by
              simp [ι, projIcc_of_mem zero_le_one hmem1]
            rw [show σ_t u = σ_k (ι (2 * u)) by
              dsimp [σ_t, smoothConcat]; rw [ite_eq_left hu, heq1]]
            exact hσ_compl _
          · push Not at hu
            have hmem2 : 2 * (u : ℝ) - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [u.2.2]⟩
            rw [show σ_t u = K (t, ι (2 * u - 1)) by
              simp only [σ_t, smoothConcat, ite_eq_right hu.not_ge, K, ι,
                projIcc_of_mem zero_le_one hmem2, hσ_right 1 le_rfl, w₀, t_k]]
            exact hK_compl (t, ι (2 * u - 1))
        have hσt_0 : σ_t (0 : ℝ) = z₀ := hσt_left 0 le_rfl
        have hcont_σt : TauCeti.ContinuesAlong f.evalAt (fun u : I ↦ σ_t u) :=
          hc1 σ_t Lt hσt_cd hσt_lip hσt_compl
            (hσt_0.symm ▸ hz₀_pos) (hσt_0.symm ▸ hz₀_lt_bound) (hσt_0.symm ▸ hz₀_disc)
        obtain ⟨H, hH, hH0⟩ := TauCeti.continuesAlong_iff_exists.mp hcont_σt
        let q₁ : Path z₀ w₀ := ⟨⟨fun u : I ↦ σ_k u, hσ_cd.continuous.comp continuous_subtype_val⟩,
          hσ_left 0 le_rfl, hσ_right 1 le_rfl⟩
        let q₂ : Path w₀ (α t) :=
          ⟨⟨fun x : I ↦ K (t, x), hK_cont.comp (continuous_const.prodMk continuous_id)⟩,
            by simp [K, cubicStep_of_le_zero le_rfl], by simp [K, cubicStep_of_one_le le_rfl]⟩
        have hpath_eq : (fun u : I ↦ σ_t u) = ⇑(q₁.trans q₂) := by
          ext u
          by_cases hu : (u : ℝ) ≤ 1 / 2
          · have hmem1 : 2 * (u : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [u.2.1], by linarith⟩
            have heq1 : ((ι (2 * (u : ℝ)) : I) : ℝ) = 2 * u := by
              simp [ι, projIcc_of_mem zero_le_one hmem1]
            rw [← Path.extend_extends', Path.extend_trans_of_le_half q₁ q₂ (by simpa using hu),
              ← heq1, Path.extend_extends' q₁]
            dsimp only [σ_t, smoothConcat]
            rw [ite_eq_left hu]
            change σ_k (2 * ↑u) = σ_k ↑(ι (2 * ↑u))
            rw [heq1]
          · push Not at hu
            have hmem2 : 2 * (u : ℝ) - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [u.2.2]⟩
            have heq : ((ι (2 * (u : ℝ) - 1) : I) : ℝ) = 2 * u - 1 := by
              simp [ι, projIcc_of_mem zero_le_one hmem2]
            rw [← Path.extend_extends', Path.extend_trans_of_half_le q₁ q₂ (by linarith),
              ← heq, Path.extend_extends' q₂]
            dsimp only [σ_t, smoothConcat]
            rw [ite_eq_right hu.not_ge]
            change σ_k 1 + cubicStep (2 * ↑u - 1) • (α t - σ_k 1) =
              w₀ + cubicStep ↑(ι (2 * ↑u - 1)) • (α t - w₀)
            rw [heq, hσ_right 1 le_rfl]
        have hH_trans : TauCeti.IsAnalyticContinuationAlong H (⇑(q₁.trans q₂)) univ :=
          hpath_eq ▸ hH
        have hzero : projIcc (0 : ℝ) 1 zero_le_one (((0 : I) : ℝ) / 2) = 0 := by
          ext; norm_num [coe_projIcc]
        have hmid_eq : H (ι ((1 : ℝ) / 2)) =ᶠ[𝓝 w₀] G_k 1 := by
          have heq := hH_trans.left_of_trans.eventuallyEq hG_k isPreconnected_univ
            (mem_univ 0) (mem_univ 1) (by
              simp only [q₁.source]
              rw [hzero]
              exact (show H 0 =ᶠ[𝓝 z₀] f.evalAt by simpa [hσt_0] using hH0).trans hG_k0.symm)
          simpa [q₁.target] using heq
        have hjunc : ι ((((0 : I) : ℝ) + 1) / 2) = ι ((1 : ℝ) / 2) := by
          ext; norm_num [ι, coe_projIcc]
        have hone : ι ((((1 : I) : ℝ) + 1) / 2) = 1 := by
          ext; norm_num [ι, coe_projIcc]
        refine ⟨fun x ↦ H (ι (((x : ℝ) + 1) / 2)), H, hH_trans.right_of_trans, ?_, hH,
          by simpa [hσt_0] using hH0, ?_⟩
        · dsimp only; rw [hjunc]; exact hmid_eq.trans hG_k1
        · dsimp only; rw [hone]
      choose f_hom H_hom hf_hom hf_hom0 hH_hom hH_hom0 hH_hom1 using hrow
      have hstart_hom : TauCeti.IsAnalyticContinuationAlong (fun _ : I ↦ F_k 1)
          (fun t : I ↦ K (t, 0)) univ := by
        rw [show (fun t : I ↦ K (t, 0)) = fun _ : I ↦ w₀ by ext t; simp [K, cubicStep]]
        exact .const continuousOn_const fun _ _ ↦ by
          simpa [w₀, t_k] using hF_k.analyticAt 1 (mem_univ 1)
      have hα_cont_fam : TauCeti.IsAnalyticContinuationAlong (fun t : I ↦ f_hom t 1) α univ := by
        have hK1 : (fun t : I ↦ K (t, 1)) = α := by
          ext t; simp [K, cubicStep_of_one_le le_rfl]
        rw [← hK1]
        exact TauCeti.monodromy_theorem_of_free_homotopy hK_cont hf_hom
          (hstart_hom.congr fun t _ ↦ by
            rw [show K (t, 0) = w₀ by simp [K, cubicStep]]
            exact hf_hom0 t)
      have hf0_const : f_hom 0 1 =ᶠ[𝓝 w₀] F_k 1 := by
        have hf0_row : TauCeti.IsAnalyticContinuationAlong (f_hom 0) (fun _ : I ↦ w₀) univ :=
          (show (fun x : I ↦ K (0, x)) = fun _ : I ↦ w₀ by ext x; simp [K, hα0]) ▸ hf_hom 0
        have hconst_row : TauCeti.IsAnalyticContinuationAlong (fun _ : I ↦ F_k 1)
            (fun _ : I ↦ w₀) univ :=
          .const continuousOn_const fun _ _ ↦ by
            simpa [w₀, t_k] using hF_k.analyticAt 1 (mem_univ 1)
        exact hf0_row.eventuallyEq hconst_row isPreconnected_univ (mem_univ 0) (mem_univ 1)
          (hf_hom0 0)
      let σ_next := smoothConcat σ_k (α 1)
      obtain ⟨hσn_cd, ⟨Ln, hσn_lip⟩, hσn_left, hσn_right⟩ :=
        smoothConcat_props hσ_cd hσ_lip hσ_left hσ_right
      have hσn_compl : ∀ u : I, σ_next u ∉ Ω := fun u ↦ by
        by_cases hu : (u : ℝ) ≤ 1 / 2
        · have hmem1 : 2 * (u : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [u.2.1], by linarith⟩
          have heq : ((ι (2 * (u : ℝ)) : I) : ℝ) = 2 * u := by
            simp [ι, projIcc_of_mem zero_le_one hmem1]
          rw [show σ_next u = σ_k (ι (2 * u)) by
            simp only [σ_next, smoothConcat, ite_eq_left hu, heq]]
          exact hσ_compl _
        · push Not at hu
          have hmem2 : 2 * (u : ℝ) - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [u.2.2]⟩
          rw [show σ_next u = K (1, ι (2 * u - 1)) by
            simp only [σ_next, smoothConcat, ite_eq_right hu.not_ge, K, ι,
              projIcc_of_mem zero_le_one hmem2, hσ_right 1 le_rfl, w₀, t_k]]
          exact hK_compl (1, ι (2 * u - 1))
      have hα1_eq : α 1 = δ (ι (((k + 1 : ℕ) : ℝ) / N)) := by simp [α]
      have hσn_right' : ∀ u ≥ 1, σ_next u = δ (ι (((k + 1 : ℕ) : ℝ) / N)) := fun u hu ↦
        (hσn_right u hu).trans hα1_eq
      by_cases hk0 : k = 0
      · subst hk0
        have hpath0 : (fun t : I ↦ δ (ι (((0 + 1 : ℕ) : ℝ) / N * t))) = α := by
          ext t; simp [α, div_eq_inv_mul]
        have hw0_eq : w₀ = z₀ := by
          simp only [w₀, t_k, Nat.cast_zero, zero_div, ι, projIcc_left]
          exact (p_seg.trans p_γ).source
        have hF_k1_eq : F_k 1 =ᶠ[𝓝 z₀] f.evalAt :=
          (hF_k.congr_path (fun t _ ↦ by
            simp only [Nat.cast_zero, zero_div, zero_mul, ι, projIcc_left]
            exact (p_seg.trans p_γ).source.symm)).eventuallyEq_of_mapsTo isPreconnected_univ
            (isOpen_openDiscOfConvergence f)
            (analyticOnNhd_evalAt_openDiscOfConvergence f).differentiableOn
            (fun _ _ ↦ hz₀_disc) (mem_univ 0) (mem_univ 1)
            (by simpa [ι, (p_seg.trans p_γ).source] using hF_k0)
        refine ⟨fun t ↦ f_hom t 1, σ_next, Ln, hpath0.symm ▸ hα_cont_fam,
          (hw0_eq ▸ hf0_const).trans hF_k1_eq, hσn_cd, hσn_lip,
          hσn_compl, hσn_left, hσn_right', H_hom 1, hH_hom 1, hH_hom0 1,
          by simpa [hα1_eq] using hH_hom1 1⟩
      · obtain ⟨p_k, p_step, φ, hp_k_eq, hp_step_eq, hφ_cont, hφ0, hφ1, hreparam⟩ :=
          reparam_concat_step hk0 hN_real hδ_cont hα_cont hα0 (p_seg.trans p_γ).source rfl rfl
        have hF_k' : TauCeti.IsAnalyticContinuationAlong F_k (⇑p_k) univ := by
          rw [hp_k_eq]; exact hF_k
        have hα' : TauCeti.IsAnalyticContinuationAlong (fun t : I ↦ f_hom t 1) (⇑p_step) univ := by
          rw [hp_step_eq]; exact hα_cont_fam
        have hconcat_fam := hF_k'.trans hα' hf0_const.symm
        have hF_next := (hconcat_fam.reparam hφ_cont.continuousOn (mapsTo_univ _ _)).congr_path
          hreparam
        refine ⟨fun t ↦ TauCeti.transFamily F_k (fun s ↦ f_hom s 1) (φ t), σ_next, Ln,
          hF_next, ?_, hσn_cd, hσn_lip, hσn_compl, hσn_left, hσn_right',
          H_hom 1, hH_hom 1, hH_hom0 1, by simpa [hφ1, hα1_eq] using hH_hom1 1⟩
        simpa [hφ0, ι, (p_seg.trans p_γ).source, TauCeti.transFamily_zero] using hF_k0
  obtain ⟨F_N, _, _, hF_N, hF_N0, _, _, _, _, _, _, _, _, _⟩ := hind N le_rfl
  have hpath_N : (fun t : I ↦ δ (ι ((N : ℝ) / N * t))) = ⇑(p_seg.trans p_γ) := by
    ext t; simp [δ, ι, div_self hN_real.ne']
  have hF_trans : TauCeti.IsAnalyticContinuationAlong F_N (⇑(p_seg.trans p_γ)) univ :=
    hpath_N ▸ hF_N
  have hzero : ι (((0 : I) : ℝ) / 2) = 0 := by ext; norm_num [ι, coe_projIcc]
  have hmid : F_N (ι ((1 : ℝ) / 2)) =ᶠ[𝓝 (γ 0)] f.evalAt := by
    have hstart : (fun s : I ↦ F_N (ι ((s : ℝ) / 2))) 0 =ᶠ[𝓝 (p_seg 0)] f.evalAt := by
      dsimp only; rw [hzero, p_seg.source]; exact hF_N0
    have heq := hF_trans.left_of_trans.eventuallyEq_of_mapsTo isPreconnected_univ
      (isOpen_openDiscOfConvergence f)
      (analyticOnNhd_evalAt_openDiscOfConvergence f).differentiableOn
      (fun s _ ↦ hseg_disc s) (mem_univ 0) (mem_univ 1) hstart
    simpa [p_seg.target] using heq
  have hjunc : ι ((((0 : I) : ℝ) + 1) / 2) = ι ((1 : ℝ) / 2) := by
    ext; norm_num [ι, coe_projIcc]
  refine TauCeti.continuesAlong_iff_exists.mpr
    ⟨fun t : I ↦ F_N (ι (((t : ℝ) + 1) / 2)), hF_trans.right_of_trans, ?_⟩
  simpa [hjunc, p_γ] using hmid

end Papers.arxiv_2012_14175
