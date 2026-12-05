module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yekaterina Epshteyn, Thuong Nguyen,
   "Adaptive Central-Upwind Scheme on Triangular Grids for the Saint-Venant System",
   arXiv:2011.06143 (v1), https://arxiv.org/abs/2011.06143v1. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.AdaptiveMarking
public import Papers.arxiv_2011_06143.SaintVenantSystem
public import Papers.arxiv_2011_06143.TriangularGrid

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Weak Local Residual (WLR) A Posteriori Error Estimator

Weak Local Residual (WLR) a posteriori error estimator for the adaptive central-upwind scheme on
unstructured triangular grids, formalized from Sections 3.4 and 4.2 of Epshteyn and Nguyen
(`arXiv:2011.06143v1`) under standard Lean axioms. We construct the localized temporal and spatial
hat basis functions, prove the exact Bochner space-time integral identity reducing the weak
mass-balance truncation error to the closed-form nodal estimator, connect cell indicators and
tolerances to `FiniteElement.AdaptiveMarking`, prove exact vanishing on lake-at-rest states and on
steady spatially uniform flows over closed vertex stars, establish temporal and spatial jump
sensitivity, and formalize the multi-level WLR and surface-gradient refinement criteria.

## Main declarations
* `triMaxAltitude`, `wlrScaleDelta`, `timeHatFun`, `timeHatFun_peak`, `timeHatFun_left_end`,
  `timeHatFun_right_end`, `timeHatFun_nonneg`, `continuous_timeHatFun`,
  `hasDerivAt_timeHatFun_left`, `hasDerivAt_timeHatFun_right`, `integral_timeHatFun_left`,
  `integral_timeHatFun_right`, `integral_deriv_timeHatFun_left`, `integral_deriv_timeHatFun_right`.
* `hatGradDenom`, `hatGradX`, `hatGradY`, `spatialHatPiece`, `spatialHatStar`,
  `hatGradDenom_eq_two_signedArea`, `hatGradDenom_ne_zero`, `spatialHatPiece_eq_baryCoord`,
  `spatialHatPiece_vertex_self`, `spatialHatPiece_vertex_other`, `partialX_spatialHatPiece`,
  `partialY_spatialHatPiece`, `integral_spatialHatPiece_closedInterior`.
* `wlrTestFun`, `wlrErrorIntegral`, `wlrTermU`, `wlrTermF`, `wlrTermG`, `wlrErrorFormula`,
  `wlrErrorIntegral_eq_formula`, `wlrErrorIntegral_eq_Icc`.
* `wlrCellError`, `wlrTolerance`, `wlrFlaggedCells`, `wlrErrorFormula_lakeAtRest`, `cyclicNext`,
  `IsClosedVertexStar`, `sum_hatGradX_mul_triArea_closedStar_eq_zero`,
  `sum_hatGradY_mul_triArea_closedStar_eq_zero`, `wlrErrorFormula_closedStar_steadyUniform`,
  `wlrErrorFormula_temporalJump_ne_zero`, `wlrErrorFormula_spatialJump_witness`,
  `wlrMultiLevelFlag`, `gradMultiLevelFlag`, `wlr_vs_grad_multiLevel_separation`.

## Source correspondence
* Section 3.4, test function  (`(3.7)`), temporal hat
   (`(3.8)`), spatial hat  (`(3.9)`), linear piece gradient
   (`(3.10)`), piecewise constant state  (`(3.11)`), weak error
  integral  (`(3.12)`), algebraic WLR formula  (`(3.13)`), cell
  indicator  (`(3.14)`), and tolerance  (`(3.15)`).
* Section 4.2 (Example 2, lines 1957–1966), multi-level WLR vs. surface-gradient marking criteria.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2011_06143

open FiniteElement.TaylorHood MeasureTheory
open scoped Topology

private lemma eq_fin3 (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
private lemma volume_real_Ioo_of_le {a b : ℝ} (hab : a ≤ b) :
    (volume : Measure ℝ).real (Set.Ioo a b) = b - a := by
  rw [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

/-! ### 1. Space-Time Scaling Parameter and Temporal Hat Function -/

/-- Maximum of the three altitudes of a planar triangle `T`. -/
noncomputable def triMaxAltitude (T : Affine.Triangle ℝ Vec2) : ℝ :=
  max (triAltitude T 0) (max (triAltitude T 1) (triAltitude T 2))
theorem triMaxAltitude_def (T : Affine.Triangle ℝ Vec2) :
    triMaxAltitude T = max (triAltitude T 0) (max (triAltitude T 1) (triAltitude T 2)) := by rfl
/-- Every altitude of `T` is bounded above by `triMaxAltitude T`. -/
theorem triAltitude_le_triMaxAltitude (T : Affine.Triangle ℝ Vec2) (k : Fin 3) :
    triAltitude T k ≤ triMaxAltitude T := by
  rcases eq_fin3 k with rfl | rfl | rfl <;> simp [triMaxAltitude_def]

/-- Space-time normalization scale `Δ = max(max_{j,k} r_{jk}, Δt)` across `mesh`. -/
noncomputable def wlrScaleDelta {α : Type*} (mesh : Finset α)
    (triOf : α → Affine.Triangle ℝ Vec2) (dt : ℝ) : ℝ :=
  max (FiniteElement.maxIndicator mesh (fun j ↦ triMaxAltitude (triOf j))) dt
theorem wlrScaleDelta_def {α : Type*} (mesh : Finset α) (triOf : α → Affine.Triangle ℝ Vec2)
    (dt : ℝ) : wlrScaleDelta mesh triOf dt =
      max (FiniteElement.maxIndicator mesh (fun j ↦ triMaxAltitude (triOf j))) dt := by rfl
/-- Positivity of `wlrScaleDelta` whenever `0 < dt`. -/
theorem wlrScaleDelta_pos {α : Type*} (mesh : Finset α) (triOf : α → Affine.Triangle ℝ Vec2)
    {dt : ℝ} (hdt : 0 < dt) : 0 < wlrScaleDelta mesh triOf dt :=
  hdt.trans_le (by rw [wlrScaleDelta_def]; exact le_max_right _ _)
/-- Every cell altitude in `mesh` is bounded above by `wlrScaleDelta mesh triOf dt`. -/
theorem triAltitude_le_wlrScaleDelta {α : Type*} {mesh : Finset α}
    (triOf : α → Affine.Triangle ℝ Vec2) (dt : ℝ) {j : α} (hj : j ∈ mesh) (k : Fin 3) :
    triAltitude (triOf j) k ≤ wlrScaleDelta mesh triOf dt := by
  rw [wlrScaleDelta_def]; exact (triAltitude_le_triMaxAltitude (triOf j) k).trans
    ((FiniteElement.le_maxIndicator (η := fun i ↦ triMaxAltitude (triOf i)) hj).trans
      (le_max_left _ _))

/-- Localized piecewise-linear temporal hat function centered at `t_half` with half-width `dt`,
supported on `[t_half - dt, t_half + dt]`. -/
noncomputable def timeHatFun (t_half dt t : ℝ) : ℝ :=
  if t_half - dt ≤ t ∧ t ≤ t_half then (t - (t_half - dt)) / dt
  else if t_half < t ∧ t ≤ t_half + dt then ((t_half + dt) - t) / dt else 0
theorem timeHatFun_def (t_half dt : ℝ) : timeHatFun t_half dt = fun t ↦
    if t_half - dt ≤ t ∧ t ≤ t_half then (t - (t_half - dt)) / dt
    else if t_half < t ∧ t ≤ t_half + dt then ((t_half + dt) - t) / dt else 0 := by rfl
theorem timeHatFun_apply (t_half dt t : ℝ) : timeHatFun t_half dt t =
    if t_half - dt ≤ t ∧ t ≤ t_half then (t - (t_half - dt)) / dt
    else if t_half < t ∧ t ≤ t_half + dt then ((t_half + dt) - t) / dt else 0 := by rfl
/-- Left-branch evaluation of `timeHatFun` on `[t_half - dt, t_half]`. -/
theorem timeHatFun_left_of_mem_Icc {t_half dt t : ℝ} (ht : t ∈ Set.Icc (t_half - dt) t_half) :
    timeHatFun t_half dt t = (t - (t_half - dt)) / dt := by
  rw [Set.mem_Icc] at ht; rw [timeHatFun_apply, ite_eq_left_iff.mpr fun hnot ↦ (hnot ht).elim]
/-- Right-branch evaluation of `timeHatFun` on `(t_half, t_half + dt]`. -/
theorem timeHatFun_right_of_mem_Ioc {t_half dt t : ℝ} (ht : t ∈ Set.Ioc t_half (t_half + dt)) :
    timeHatFun t_half dt t = ((t_half + dt) - t) / dt := by
  rw [Set.mem_Ioc] at ht; rw [timeHatFun_apply,
    ite_eq_right_iff.mpr fun h ↦ (not_lt_of_ge h.2 ht.1).elim,
    ite_eq_left_iff.mpr fun hnot ↦ (hnot ht).elim]
/-- Peak value `timeHatFun t_half dt t_half = 1` at the midpoint `t_half` for `0 < dt`. -/
@[grind =] theorem timeHatFun_peak {t_half dt : ℝ} (hdt : 0 < dt) :
    timeHatFun t_half dt t_half = 1 := by
  rw [timeHatFun_left_of_mem_Icc ⟨by linarith, le_rfl⟩, sub_sub_cancel, div_self hdt.ne']
/-- Vanishing at the left support endpoint `t_half - dt` for `0 < dt`. -/
@[grind =] theorem timeHatFun_left_end {t_half dt : ℝ} (hdt : 0 < dt) :
    timeHatFun t_half dt (t_half - dt) = 0 := by
  rw [timeHatFun_left_of_mem_Icc ⟨le_rfl, by linarith⟩, sub_self, zero_div]
/-- Vanishing at the right support endpoint `t_half + dt` for `0 < dt`. -/
@[grind =] theorem timeHatFun_right_end {t_half dt : ℝ} (hdt : 0 < dt) :
    timeHatFun t_half dt (t_half + dt) = 0 := by
  rw [timeHatFun_right_of_mem_Ioc ⟨by linarith, le_rfl⟩, sub_self, zero_div]
/-- Vanishing of `timeHatFun` outside the open support `(t_half - dt, t_half + dt)`. -/
theorem timeHatFun_eq_zero_of_notMem_Ioo {t_half dt t : ℝ} (hdt : 0 < dt)
    (ht : t ∉ Set.Ioo (t_half - dt) (t_half + dt)) : timeHatFun t_half dt t = 0 := by
  rw [timeHatFun_apply]; split_ifs with hL hR
  · rw [le_antisymm (by by_contra h; exact ht ⟨lt_of_not_ge h, by linarith [hL.2]⟩) hL.1,
      sub_self, zero_div]
  · rw [le_antisymm hR.2 (by by_contra h; exact ht ⟨by linarith [hR.1], lt_of_not_ge h⟩),
      sub_self, zero_div]
  · rfl
/-- Pointwise nonnegativity of `timeHatFun` for `0 < dt`. -/
theorem timeHatFun_nonneg {t_half dt : ℝ} (hdt : 0 < dt) (t : ℝ) :
    0 ≤ timeHatFun t_half dt t := by
  rw [timeHatFun_apply]; split_ifs with hL hR
  · exact div_nonneg (sub_nonneg.mpr hL.1) hdt.le
  · exact div_nonneg (sub_nonneg.mpr hR.2) hdt.le
  · exact le_rfl
/-- Pointwise upper bound `timeHatFun t_half dt t ≤ 1` for `0 < dt`. -/
theorem timeHatFun_le_one {t_half dt : ℝ} (hdt : 0 < dt) (t : ℝ) :
    timeHatFun t_half dt t ≤ 1 := by
  rw [timeHatFun_apply]; split_ifs with hL hR
  · rw [div_le_one hdt]; linarith [hL.2]
  · rw [div_le_one hdt]; linarith [hR.1]
  · exact zero_le_one
/-- Global continuity of `timeHatFun t_half dt` on `ℝ` for `0 < dt`. -/
theorem continuous_timeHatFun {t_half dt : ℝ} (hdt : 0 < dt) :
    Continuous (timeHatFun t_half dt) := by
  have heq : timeHatFun t_half dt = fun t ↦ max 0 (1 - |t - t_half| / dt) := by
    ext t; rw [timeHatFun_apply]; split_ifs with hL hR
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hL.2), show 1 - (t_half - t) / dt =
        (t - (t_half - dt)) / dt by have := hdt.ne'; field_simp; ring,
        max_eq_right (div_nonneg (sub_nonneg.mpr hL.1) hdt.le)]
    · rw [abs_of_pos (sub_pos.mpr hR.1), show 1 - (t - t_half) / dt =
        (t_half + dt - t) / dt by have := hdt.ne'; field_simp; ring,
        max_eq_right (div_nonneg (sub_nonneg.mpr hR.2) hdt.le)]
    · symm; refine max_eq_left ?_
      have hge : dt ≤ |t - t_half| := by
        rcases le_or_gt t t_half with hle | hgt
        · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
          linarith [lt_of_not_ge fun hge' ↦ hL ⟨hge', hle⟩]
        · rw [abs_of_pos (sub_pos.mpr hgt)]; linarith [lt_of_not_ge fun hle' ↦ hR ⟨hgt, hle'⟩]
      linarith [(one_le_div hdt).mpr hge]
  rw [heq]; exact continuous_const.max
    (continuous_const.sub (((continuous_id.sub continuous_const).abs).div_const dt))
/-- Exact derivative `1 / dt` of `timeHatFun t_half dt` on `Set.Ioo (t_half - dt) t_half`. -/
theorem hasDerivAt_timeHatFun_left {t_half dt t : ℝ} (ht : t ∈ Set.Ioo (t_half - dt) t_half) :
    HasDerivAt (timeHatFun t_half dt) (1 / dt) t := by
  refine (((hasDerivAt_id t).sub_const (t_half - dt)).div_const dt).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  exact timeHatFun_left_of_mem_Icc ⟨hs.1.le, hs.2.le⟩
/-- Pointwise `deriv` evaluation of `timeHatFun` on `Set.Ioo (t_half - dt) t_half`. -/
theorem deriv_timeHatFun_left {t_half dt t : ℝ} (ht : t ∈ Set.Ioo (t_half - dt) t_half) :
    deriv (timeHatFun t_half dt) t = 1 / dt := (hasDerivAt_timeHatFun_left ht).deriv
/-- Exact derivative `-1 / dt` of `timeHatFun t_half dt` on `Set.Ioo t_half (t_half + dt)`. -/
theorem hasDerivAt_timeHatFun_right {t_half dt t : ℝ} (ht : t ∈ Set.Ioo t_half (t_half + dt)) :
    HasDerivAt (timeHatFun t_half dt) (-1 / dt) t := by
  refine (((hasDerivAt_id t).const_sub (t_half + dt)).div_const dt).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  exact timeHatFun_right_of_mem_Ioc ⟨hs.1, hs.2.le⟩
/-- Pointwise `deriv` evaluation of `timeHatFun` on `Set.Ioo t_half (t_half + dt)`. -/
theorem deriv_timeHatFun_right {t_half dt t : ℝ} (ht : t ∈ Set.Ioo t_half (t_half + dt)) :
    deriv (timeHatFun t_half dt) t = -1 / dt := (hasDerivAt_timeHatFun_right ht).deriv
/-- Exact Bochner integral `dt / 2` of `timeHatFun` over `(t_half - dt, t_half)` for `0 < dt`. -/
theorem integral_timeHatFun_left {t_half dt : ℝ} (hdt : 0 < dt) :
    (∫ t in Set.Ioo (t_half - dt) t_half, timeHatFun t_half dt t) = dt / 2 := by
  rw [setIntegral_congr_fun measurableSet_Ioo fun _ ht ↦
      timeHatFun_left_of_mem_Icc ⟨ht.1.le, ht.2.le⟩, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith : t_half - dt ≤ t_half)]
  let G : ℝ → ℝ := fun s ↦ (s - (t_half - dt)) * (s - (t_half - dt)) / (2 * dt)
  have hG : ∀ s ∈ Set.uIcc (t_half - dt) t_half, HasDerivAt G ((s - (t_half - dt)) / dt) s :=
    fun s _ ↦ ((((hasDerivAt_id s).sub_const _).fun_mul
      ((hasDerivAt_id s).sub_const _)).div_const (2 * dt)).congr_deriv
      (by dsimp only [id]; have := hdt.ne'; field_simp; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG
    (((continuous_id.sub continuous_const).div_const dt).intervalIntegrable _ _)]
  dsimp only [G]; have := hdt.ne'; field_simp; ring
/-- Exact Bochner integral `dt / 2` of `timeHatFun` over `(t_half, t_half + dt)` for `0 < dt`. -/
theorem integral_timeHatFun_right {t_half dt : ℝ} (hdt : 0 < dt) :
    (∫ t in Set.Ioo t_half (t_half + dt), timeHatFun t_half dt t) = dt / 2 := by
  rw [setIntegral_congr_fun measurableSet_Ioo fun _ ht ↦
      timeHatFun_right_of_mem_Ioc ⟨ht.1, ht.2.le⟩, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith : t_half ≤ t_half + dt)]
  let G : ℝ → ℝ := fun s ↦ -(((t_half + dt) - s) * ((t_half + dt) - s) / (2 * dt))
  have hG : ∀ s ∈ Set.uIcc t_half (t_half + dt), HasDerivAt G (((t_half + dt) - s) / dt) s :=
    fun s _ ↦ (((((hasDerivAt_id s).const_sub _).fun_mul
      ((hasDerivAt_id s).const_sub _)).div_const (2 * dt)).neg).congr_deriv
      (by dsimp only [id]; have := hdt.ne'; field_simp; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG
    (((continuous_const.sub continuous_id).div_const dt).intervalIntegrable _ _)]
  dsimp only [G]; have := hdt.ne'; field_simp; ring
/-- Exact Bochner integral `1` of `deriv (timeHatFun t_half dt)` over `(t_half - dt, t_half)`. -/
theorem integral_deriv_timeHatFun_left {t_half dt : ℝ} (hdt : 0 < dt) :
    (∫ t in Set.Ioo (t_half - dt) t_half, deriv (timeHatFun t_half dt) t) = 1 := by
  rw [setIntegral_congr_fun measurableSet_Ioo fun _ ht ↦ deriv_timeHatFun_left ht,
    setIntegral_const, smul_eq_mul, volume_real_Ioo_of_le (by linarith), sub_sub_cancel,
    mul_one_div_cancel hdt.ne']
/-- Exact Bochner integral `-1` of `deriv (timeHatFun t_half dt)` over `(t_half, t_half + dt)`. -/
theorem integral_deriv_timeHatFun_right {t_half dt : ℝ} (hdt : 0 < dt) :
    (∫ t in Set.Ioo t_half (t_half + dt), deriv (timeHatFun t_half dt) t) = -1 := by
  rw [setIntegral_congr_fun measurableSet_Ioo fun _ ht ↦ deriv_timeHatFun_right ht,
    setIntegral_const, smul_eq_mul, volume_real_Ioo_of_le (by linarith), add_sub_cancel_left]
  have := hdt.ne'; field_simp

/-! ### 2. Spatial Hat Basis Functions and Explicit Piecewise-Linear Gradients -/

/-- Vertex-relative determinant `(y_3 - y_i)(x_2 - x_i) - (y_2 - y_i)(x_3 - x_i)` appearing in the
denominator of the spatial hat gradient on triangle `T` at local vertex `i`. -/
def hatGradDenom (T : Affine.Triangle ℝ Vec2) (i : Fin 3) : ℝ :=
  (T.points (edgeEndIdx i) 1 - T.points i 1) * (T.points (edgeStartIdx i) 0 - T.points i 0) -
    (T.points (edgeStartIdx i) 1 - T.points i 1) * (T.points (edgeEndIdx i) 0 - T.points i 0)
theorem hatGradDenom_def (T : Affine.Triangle ℝ Vec2) (i : Fin 3) : hatGradDenom T i =
    (T.points (edgeEndIdx i) 1 - T.points i 1) * (T.points (edgeStartIdx i) 0 - T.points i 0) -
      (T.points (edgeStartIdx i) 1 - T.points i 1) *
        (T.points (edgeEndIdx i) 0 - T.points i 0) := by rfl
/-- First-coordinate constant gradient `a_c^{(i)} = (y_2 - y_3) / hatGradDenom T i`. -/
noncomputable def hatGradX (T : Affine.Triangle ℝ Vec2) (i : Fin 3) : ℝ :=
  (T.points (edgeStartIdx i) 1 - T.points (edgeEndIdx i) 1) / hatGradDenom T i
theorem hatGradX_def (T : Affine.Triangle ℝ Vec2) (i : Fin 3) :
    hatGradX T i = (T.points (edgeStartIdx i) 1 - T.points (edgeEndIdx i) 1) / hatGradDenom T i :=
  by rfl
/-- Second-coordinate constant gradient `b_c^{(i)} = (x_3 - x_2) / hatGradDenom T i`. -/
noncomputable def hatGradY (T : Affine.Triangle ℝ Vec2) (i : Fin 3) : ℝ :=
  (T.points (edgeEndIdx i) 0 - T.points (edgeStartIdx i) 0) / hatGradDenom T i
theorem hatGradY_def (T : Affine.Triangle ℝ Vec2) (i : Fin 3) :
    hatGradY T i = (T.points (edgeEndIdx i) 0 - T.points (edgeStartIdx i) 0) / hatGradDenom T i :=
  by rfl
/-- Affine hat basis piece `a_c^{(i)} (x - x_i) + b_c^{(i)} (y - y_i) + 1` on triangle `T`. -/
noncomputable def spatialHatPiece (T : Affine.Triangle ℝ Vec2) (i : Fin 3) (x : Vec2) : ℝ :=
  hatGradX T i * (x 0 - T.points i 0) + hatGradY T i * (x 1 - T.points i 1) + 1
theorem spatialHatPiece_def (T : Affine.Triangle ℝ Vec2) (i : Fin 3) : spatialHatPiece T i =
    fun x ↦ hatGradX T i * (x 0 - T.points i 0) + hatGradY T i * (x 1 - T.points i 1) + 1 := by rfl
theorem spatialHatPiece_apply (T : Affine.Triangle ℝ Vec2) (i : Fin 3) (x : Vec2) :
    spatialHatPiece T i x =
      hatGradX T i * (x 0 - T.points i 0) + hatGradY T i * (x 1 - T.points i 1) + 1 := by rfl
/-- Cyclic invariance of `hatGradDenom`: `hatGradDenom T i = 2 * triSignedArea2D T`. -/
@[simp, grind =] theorem hatGradDenom_eq_two_signedArea (T : Affine.Triangle ℝ Vec2) (i : Fin 3) :
    hatGradDenom T i = 2 * triSignedArea2D T := by
  rw [hatGradDenom_def, triSignedArea2D_def]; rcases eq_fin3 i with rfl | rfl | rfl <;>
  · simp only [edgeStartIdx_zero, edgeEndIdx_zero, edgeStartIdx_one, edgeEndIdx_one,
      edgeStartIdx_two, edgeEndIdx_two]; ring
/-- Every nondegenerate planar triangle has nonzero `hatGradDenom`. -/
theorem hatGradDenom_ne_zero (T : Affine.Triangle ℝ Vec2) (i : Fin 3) : hatGradDenom T i ≠ 0 := by
  rw [hatGradDenom_eq_two_signedArea]; exact mul_ne_zero two_ne_zero (triSignedArea2D_ne_zero T)
/-- Exact identification of `spatialHatPiece T i` with `baryCoord T i`. -/
theorem spatialHatPiece_eq_baryCoord (T : Affine.Triangle ℝ Vec2) (i : Fin 3) (x : Vec2) :
    spatialHatPiece T i x = baryCoord T i x := by
  rw [spatialHatPiece_apply, hatGradX_def, hatGradY_def, hatGradDenom_eq_two_signedArea,
    ← baryCoordGradX_def, ← baryCoordGradY_def, ← baryCoord_eq_grad_form]
/-- `spatialHatPiece T i` takes value `1` at vertex `i` of `T`. -/
@[simp, grind =] theorem spatialHatPiece_vertex_self (T : Affine.Triangle ℝ Vec2) (i : Fin 3) :
    spatialHatPiece T i (T.points i) = 1 := by
  rw [spatialHatPiece_eq_baryCoord, baryCoord_vertex, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
/-- `spatialHatPiece T i` vanishes at both opposite vertices `j ≠ i` of `T`. -/
@[grind =] theorem spatialHatPiece_vertex_other (T : Affine.Triangle ℝ Vec2) {i j : Fin 3}
    (hne : j ≠ i) : spatialHatPiece T i (T.points j) = 0 := by
  rw [spatialHatPiece_eq_baryCoord, baryCoord_vertex,
    ite_eq_right_iff.mpr fun h ↦ (hne h.symm).elim]

private lemma hasDerivAt_spatialHatPiece_x (T : Affine.Triangle ℝ Vec2) (i : Fin 3) (x : Vec2) :
    HasDerivAt (fun s : ℝ ↦
      spatialHatPiece T i (x + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))
      (hatGradX T i) 0 := by
  rw [show (fun s : ℝ ↦ spatialHatPiece T i (x + s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) =
      fun s ↦ hatGradX T i * s + spatialHatPiece T i x by ext s; simp [spatialHatPiece_apply]; ring]
  exact (((hasDerivAt_id (0 : ℝ)).const_mul (hatGradX T i)).add_const _).congr_deriv (by ring)
private lemma hasDerivAt_spatialHatPiece_y (T : Affine.Triangle ℝ Vec2) (i : Fin 3) (x : Vec2) :
    HasDerivAt (fun s : ℝ ↦
      spatialHatPiece T i (x + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
      (hatGradY T i) 0 := by
  rw [show (fun s : ℝ ↦ spatialHatPiece T i (x + s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) =
      fun s ↦ hatGradY T i * s + spatialHatPiece T i x by ext s; simp [spatialHatPiece_apply]; ring]
  exact (((hasDerivAt_id (0 : ℝ)).const_mul (hatGradY T i)).add_const _).congr_deriv (by ring)
/-- Every `spatialHatPiece T i` has genuine coordinate partial derivatives at every `x : Vec2`. -/
theorem hasScalarPartialsAt2D_spatialHatPiece (T : Affine.Triangle ℝ Vec2) (i : Fin 3)
    (x : Vec2) : HasScalarPartialsAt2D (spatialHatPiece T i) x :=
  ⟨(hasDerivAt_spatialHatPiece_x T i x).differentiableAt,
    (hasDerivAt_spatialHatPiece_y T i x).differentiableAt⟩
/-- Exact first-coordinate partial derivative `partialX (spatialHatPiece T i) x = hatGradX T i`. -/
@[simp, grind =] theorem partialX_spatialHatPiece (T : Affine.Triangle ℝ Vec2) (i : Fin 3)
    (x : Vec2) : partialX (spatialHatPiece T i) x = hatGradX T i :=
  (hasDerivAt_spatialHatPiece_x T i x).deriv
/-- Exact second-coordinate partial derivative `partialY (spatialHatPiece T i) x = hatGradY T i`. -/
@[simp, grind =] theorem partialY_spatialHatPiece (T : Affine.Triangle ℝ Vec2) (i : Fin 3)
    (x : Vec2) : partialY (spatialHatPiece T i) x = hatGradY T i :=
  (hasDerivAt_spatialHatPiece_y T i x).deriv
private lemma integrableOn_spatialHatPiece_closedInterior (T : Affine.Triangle ℝ Vec2)
    (i : Fin 3) : IntegrableOn (spatialHatPiece T i) T.closedInterior volume := by
  rw [funext (spatialHatPiece_eq_baryCoord T i)]; exact integrableOn_baryCoord_closedInterior T i
/-- Exact 2-D Bochner integral `triArea T / 3` of `spatialHatPiece T i` over `T.closedInterior`. -/
@[simp, grind =] theorem integral_spatialHatPiece_closedInterior (T : Affine.Triangle ℝ Vec2)
    (i : Fin 3) : (∫ x in T.closedInterior, spatialHatPiece T i x) = triArea T / 3 := by
  simp_rw [spatialHatPiece_eq_baryCoord]; exact integral_baryCoord_closedInterior T i

/-- Global compactly-supported piecewise-linear hat function over a vertex star of `C` triangles. -/
noncomputable def spatialHatStar {C : ℕ} (tris : Fin C → Affine.Triangle ℝ Vec2)
    (nodeIdx : Fin C → Fin 3) (x : Vec2) : ℝ :=
  @dite ℝ (∃ c : Fin C, x ∈ (tris c).closedInterior) (Classical.propDecidable _)
    (fun h ↦ spatialHatPiece (tris (Classical.choose h)) (nodeIdx (Classical.choose h)) x)
    (fun _ ↦ 0)
theorem spatialHatStar_def {C : ℕ} (tris : Fin C → Affine.Triangle ℝ Vec2)
    (nodeIdx : Fin C → Fin 3) : spatialHatStar tris nodeIdx = fun x ↦
      @dite ℝ (∃ c : Fin C, x ∈ (tris c).closedInterior) (Classical.propDecidable _)
        (fun h ↦ spatialHatPiece (tris (Classical.choose h)) (nodeIdx (Classical.choose h)) x)
        (fun _ ↦ 0) := by rfl
/-- Outside the union of star triangles, `spatialHatStar` vanishes identically. -/
theorem spatialHatStar_eq_zero_of_forall_notMem {C : ℕ} (tris : Fin C → Affine.Triangle ℝ Vec2)
    (nodeIdx : Fin C → Fin 3) {x : Vec2} (hx : ∀ c : Fin C, x ∉ (tris c).closedInterior) :
    spatialHatStar tris nodeIdx x = 0 := by
  classical rw [spatialHatStar_def]; dsimp only; split_ifs with h
  · exact (hx (Classical.choose h) (Classical.choose_spec h)).elim
  · rfl
/-- At the shared node `v₀` of any nonempty vertex star, `spatialHatStar` evaluates to `1`. -/
theorem spatialHatStar_center {C : ℕ} {v₀ : Vec2} {tris : Fin C → Affine.Triangle ℝ Vec2}
    {nodeIdx : Fin C → Fin 3} (hC : 0 < C) (hv₀ : ∀ c : Fin C, (tris c).points (nodeIdx c) = v₀) :
    spatialHatStar tris nodeIdx v₀ = 1 := by
  classical rw [spatialHatStar_def]; dsimp only; split_ifs with h
  · exact (congrArg (spatialHatPiece (tris (Classical.choose h)) (nodeIdx (Classical.choose h)))
      (hv₀ (Classical.choose h)).symm).trans (spatialHatPiece_vertex_self _ _)
  · exact (h ⟨⟨0, hC⟩,
      hv₀ ⟨0, hC⟩ ▸ (tris ⟨0, hC⟩).point_mem_closedInterior (nodeIdx ⟨0, hC⟩)⟩).elim
/-- On any overlap-compatible star, `spatialHatStar` restricts on cell `c` to `spatialHatPiece`. -/
theorem spatialHatStar_eq_piece {C : ℕ} {tris : Fin C → Affine.Triangle ℝ Vec2}
    {nodeIdx : Fin C → Fin 3}
    (hcompat : ∀ c₁ c₂ : Fin C, ∀ y : Vec2,
      y ∈ (tris c₁).closedInterior → y ∈ (tris c₂).closedInterior →
      spatialHatPiece (tris c₁) (nodeIdx c₁) y = spatialHatPiece (tris c₂) (nodeIdx c₂) y)
    (c : Fin C) {x : Vec2} (hx : x ∈ (tris c).closedInterior) :
    spatialHatStar tris nodeIdx x = spatialHatPiece (tris c) (nodeIdx c) x := by
  classical rw [spatialHatStar_def]; dsimp only; split_ifs with h
  · exact hcompat (Classical.choose h) c x (Classical.choose_spec h) hx
  · exact (h ⟨c, hx⟩).elim

/-! ### 3. Space-Time Test Function and Exact Bochner Integral Derivation of the WLR Formula -/

/-- Localized space-time test function `(1 / Δ) * spatialHatPiece T i x * timeHatFun t_half dt t`
centered at time `t_half`. -/
noncomputable def wlrTestFun (Δ t_half dt : ℝ) (T : Affine.Triangle ℝ Vec2) (i : Fin 3)
    (t : ℝ) (x : Vec2) : ℝ := (1 / Δ) * spatialHatPiece T i x * timeHatFun t_half dt t
theorem wlrTestFun_def (Δ t_half dt : ℝ) (T : Affine.Triangle ℝ Vec2) (i : Fin 3) :
    wlrTestFun Δ t_half dt T i = fun t x ↦
      (1 / Δ) * spatialHatPiece T i x * timeHatFun t_half dt t := by rfl
theorem wlrTestFun_apply (Δ t_half dt : ℝ) (T : Affine.Triangle ℝ Vec2) (i : Fin 3)
    (t : ℝ) (x : Vec2) : wlrTestFun Δ t_half dt T i t x =
      (1 / Δ) * spatialHatPiece T i x * timeHatFun t_half dt t := by rfl

/-- Weak Local Residual (WLR) space-time truncation error integral summed over the `C` triangles
sharing a mesh vertex across `[t_half - dt, t_half]` and `[t_half, t_half + dt]`. -/
noncomputable def wlrErrorIntegral {C : ℕ} (Δ t_half dt : ℝ)
    (tris : Fin C → Affine.Triangle ℝ Vec2) (nodeIdx : Fin C → Fin 3)
    (w_n w_np1 hu_n hu_np1 hv_n hv_np1 : Fin C → ℝ) : ℝ :=
  (∑ c : Fin C, ∫ t in Set.Ioo (t_half - dt) t_half, ∫ x in (tris c).closedInterior,
    (w_n c * partialT (wlrTestFun Δ t_half dt (tris c) (nodeIdx c)) t x +
      hu_n c * partialX (wlrTestFun Δ t_half dt (tris c) (nodeIdx c) t) x +
      hv_n c * partialY (wlrTestFun Δ t_half dt (tris c) (nodeIdx c) t) x)) +
  (∑ c : Fin C, ∫ t in Set.Ioo t_half (t_half + dt), ∫ x in (tris c).closedInterior,
    (w_np1 c * partialT (wlrTestFun Δ t_half dt (tris c) (nodeIdx c)) t x +
      hu_np1 c * partialX (wlrTestFun Δ t_half dt (tris c) (nodeIdx c) t) x +
      hv_np1 c * partialY (wlrTestFun Δ t_half dt (tris c) (nodeIdx c) t) x))
theorem wlrErrorIntegral_def {C : ℕ} (Δ t_half dt : ℝ) (tris : Fin C → Affine.Triangle ℝ Vec2)
    (nodeIdx : Fin C → Fin 3) (w_n w_np1 hu_n hu_np1 hv_n hv_np1 : Fin C → ℝ) :
    wlrErrorIntegral Δ t_half dt tris nodeIdx w_n w_np1 hu_n hu_np1 hv_n hv_np1 =
      (∑ c : Fin C, ∫ t in Set.Ioo (t_half - dt) t_half, ∫ x in (tris c).closedInterior,
        (w_n c * partialT (wlrTestFun Δ t_half dt (tris c) (nodeIdx c)) t x +
          hu_n c * partialX (wlrTestFun Δ t_half dt (tris c) (nodeIdx c) t) x +
          hv_n c * partialY (wlrTestFun Δ t_half dt (tris c) (nodeIdx c) t) x)) +
      (∑ c : Fin C, ∫ t in Set.Ioo t_half (t_half + dt), ∫ x in (tris c).closedInterior,
        (w_np1 c * partialT (wlrTestFun Δ t_half dt (tris c) (nodeIdx c)) t x +
          hu_np1 c * partialX (wlrTestFun Δ t_half dt (tris c) (nodeIdx c) t) x +
          hv_np1 c * partialY (wlrTestFun Δ t_half dt (tris c) (nodeIdx c) t) x)) := by rfl
/-- Equivalence of open-interval (`Set.Ioo`) and closed-interval (`Set.Icc`) temporal integrals. -/
theorem wlrErrorIntegral_eq_Icc {C : ℕ} (Δ t_half dt : ℝ) (tris : Fin C → Affine.Triangle ℝ Vec2)
    (nodeIdx : Fin C → Fin 3) (w_n w_np1 hu_n hu_np1 hv_n hv_np1 : Fin C → ℝ) :
    wlrErrorIntegral Δ t_half dt tris nodeIdx w_n w_np1 hu_n hu_np1 hv_n hv_np1 =
      (∑ c : Fin C, ∫ t in Set.Icc (t_half - dt) t_half, ∫ x in (tris c).closedInterior,
        (w_n c * partialT (wlrTestFun Δ t_half dt (tris c) (nodeIdx c)) t x +
          hu_n c * partialX (wlrTestFun Δ t_half dt (tris c) (nodeIdx c) t) x +
          hv_n c * partialY (wlrTestFun Δ t_half dt (tris c) (nodeIdx c) t) x)) +
      (∑ c : Fin C, ∫ t in Set.Icc t_half (t_half + dt), ∫ x in (tris c).closedInterior,
        (w_np1 c * partialT (wlrTestFun Δ t_half dt (tris c) (nodeIdx c)) t x +
          hu_np1 c * partialX (wlrTestFun Δ t_half dt (tris c) (nodeIdx c) t) x +
          hv_np1 c * partialY (wlrTestFun Δ t_half dt (tris c) (nodeIdx c) t) x)) := by
  rw [wlrErrorIntegral_def]; simp_rw [integral_Icc_eq_integral_Ioo]

/-- Temporal mass-jump contribution `∑ c, (1 / 3) |T_c| (w_c^n - w_c^{n+1})` in the WLR formula. -/
noncomputable def wlrTermU {C : ℕ} (tris : Fin C → Affine.Triangle ℝ Vec2)
    (w_n w_np1 : Fin C → ℝ) : ℝ := ∑ c : Fin C, (1 / 3 : ℝ) * triArea (tris c) * (w_n c - w_np1 c)
theorem wlrTermU_def {C : ℕ} (tris : Fin C → Affine.Triangle ℝ Vec2) (w_n w_np1 : Fin C → ℝ) :
    wlrTermU tris w_n w_np1 = ∑ c : Fin C, (1 / 3 : ℝ) * triArea (tris c) * (w_n c - w_np1 c) := by
  rfl
/-- Horizontal `x`-discharge contribution `∑ c, a_c^{(i)} (dt / 2) |T_c| (hu_c^n + hu_c^{n+1})`. -/
noncomputable def wlrTermF {C : ℕ} (dt : ℝ) (tris : Fin C → Affine.Triangle ℝ Vec2)
    (nodeIdx : Fin C → Fin 3) (hu_n hu_np1 : Fin C → ℝ) : ℝ :=
  ∑ c : Fin C, hatGradX (tris c) (nodeIdx c) * (dt / 2) * triArea (tris c) * (hu_n c + hu_np1 c)
theorem wlrTermF_def {C : ℕ} (dt : ℝ) (tris : Fin C → Affine.Triangle ℝ Vec2)
    (nodeIdx : Fin C → Fin 3) (hu_n hu_np1 : Fin C → ℝ) : wlrTermF dt tris nodeIdx hu_n hu_np1 =
      ∑ c : Fin C,
        hatGradX (tris c) (nodeIdx c) * (dt / 2) * triArea (tris c) * (hu_n c + hu_np1 c) := by rfl
/-- Horizontal `y`-discharge contribution `∑ c, b_c^{(i)} (dt / 2) |T_c| (hv_c^n + hv_c^{n+1})`. -/
noncomputable def wlrTermG {C : ℕ} (dt : ℝ) (tris : Fin C → Affine.Triangle ℝ Vec2)
    (nodeIdx : Fin C → Fin 3) (hv_n hv_np1 : Fin C → ℝ) : ℝ :=
  ∑ c : Fin C, hatGradY (tris c) (nodeIdx c) * (dt / 2) * triArea (tris c) * (hv_n c + hv_np1 c)
theorem wlrTermG_def {C : ℕ} (dt : ℝ) (tris : Fin C → Affine.Triangle ℝ Vec2)
    (nodeIdx : Fin C → Fin 3) (hv_n hv_np1 : Fin C → ℝ) : wlrTermG dt tris nodeIdx hv_n hv_np1 =
      ∑ c : Fin C,
        hatGradY (tris c) (nodeIdx c) * (dt / 2) * triArea (tris c) * (hv_n c + hv_np1 c) := by rfl
/-- Closed-form algebraic nodal WLR error estimator `(1 / Δ) * (wlrTermU + wlrTermF + wlrTermG)`. -/
noncomputable def wlrErrorFormula {C : ℕ} (Δ dt : ℝ) (tris : Fin C → Affine.Triangle ℝ Vec2)
    (nodeIdx : Fin C → Fin 3) (w_n w_np1 hu_n hu_np1 hv_n hv_np1 : Fin C → ℝ) : ℝ :=
  (1 / Δ) * (wlrTermU tris w_n w_np1 + wlrTermF dt tris nodeIdx hu_n hu_np1 +
    wlrTermG dt tris nodeIdx hv_n hv_np1)
theorem wlrErrorFormula_def {C : ℕ} (Δ dt : ℝ) (tris : Fin C → Affine.Triangle ℝ Vec2)
    (nodeIdx : Fin C → Fin 3) (w_n w_np1 hu_n hu_np1 hv_n hv_np1 : Fin C → ℝ) :
    wlrErrorFormula Δ dt tris nodeIdx w_n w_np1 hu_n hu_np1 hv_n hv_np1 =
      (1 / Δ) * (wlrTermU tris w_n w_np1 + wlrTermF dt tris nodeIdx hu_n hu_np1 +
        wlrTermG dt tris nodeIdx hv_n hv_np1) := by rfl

private lemma partialX_wlrTestFun (Δ t_half dt : ℝ) (T : Affine.Triangle ℝ Vec2) (i : Fin 3)
    (t : ℝ) (x : Vec2) : partialX (wlrTestFun Δ t_half dt T i t) x =
      (1 / Δ) * hatGradX T i * timeHatFun t_half dt t := by
  rw [show wlrTestFun Δ t_half dt T i t =
      fun y ↦ ((1 / Δ) * timeHatFun t_half dt t) * spatialHatPiece T i y by
      ext y; rw [wlrTestFun_apply]; ring,
    partialX_smul _ (hasScalarPartialsAt2D_spatialHatPiece T i x), partialX_spatialHatPiece]; ring
private lemma partialY_wlrTestFun (Δ t_half dt : ℝ) (T : Affine.Triangle ℝ Vec2) (i : Fin 3)
    (t : ℝ) (x : Vec2) : partialY (wlrTestFun Δ t_half dt T i t) x =
      (1 / Δ) * hatGradY T i * timeHatFun t_half dt t := by
  rw [show wlrTestFun Δ t_half dt T i t =
      fun y ↦ ((1 / Δ) * timeHatFun t_half dt t) * spatialHatPiece T i y by
      ext y; rw [wlrTestFun_apply]; ring,
    partialY_smul _ (hasScalarPartialsAt2D_spatialHatPiece T i x), partialY_spatialHatPiece]; ring

private lemma integral_cell_wlr_slice {Δ t_half dt a b slope : ℝ} (hdt : 0 < dt) (hab : b - a = dt)
    (hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt (timeHatFun t_half dt) slope t)
    (hint_hat : (∫ t in Set.Ioo a b, timeHatFun t_half dt t) = dt / 2)
    (T : Affine.Triangle ℝ Vec2) (i : Fin 3) (w_val hu_val hv_val : ℝ) :
    (∫ t in Set.Ioo a b, ∫ x in T.closedInterior,
      (w_val * partialT (wlrTestFun Δ t_half dt T i) t x +
        hu_val * partialX (wlrTestFun Δ t_half dt T i t) x +
        hv_val * partialY (wlrTestFun Δ t_half dt T i t) x)) =
      (1 / Δ) * ((dt * slope) * (1 / 3 : ℝ) * triArea T * w_val +
        hatGradX T i * (dt / 2) * triArea T * hu_val +
        hatGradY T i * (dt / 2) * triArea T * hv_val) := by
  have hinner : ∀ t ∈ Set.Ioo a b, (∫ x in T.closedInterior,
      (w_val * partialT (wlrTestFun Δ t_half dt T i) t x +
        hu_val * partialX (wlrTestFun Δ t_half dt T i t) x +
        hv_val * partialY (wlrTestFun Δ t_half dt T i t) x)) =
      (w_val * (1 / Δ) * slope) * (triArea T / 3) +
        (triArea T * (1 / Δ) * (hu_val * hatGradX T i + hv_val * hatGradY T i)) *
          timeHatFun t_half dt t := fun t ht ↦ by
    have hpt : ∀ x : Vec2, partialT (wlrTestFun Δ t_half dt T i) t x =
        (1 / Δ) * spatialHatPiece T i x * slope := fun x ↦ by
      rw [partialT_def]; exact ((hderiv t ht).const_mul ((1 / Δ) * spatialHatPiece T i x)).deriv
    rw [integral_congr_ae (Filter.Eventually.of_forall fun x ↦ show _ =
        (w_val * (1 / Δ) * slope) * spatialHatPiece T i x +
          ((1 / Δ) * (hu_val * hatGradX T i + hv_val * hatGradY T i) * timeHatFun t_half dt t) by
        rw [hpt x, partialX_wlrTestFun, partialY_wlrTestFun]; ring),
      integral_add ((integrableOn_spatialHatPiece_closedInterior T i).const_mul _)
        (continuous_const.continuousOn.integrableOn_compact T.isCompact_closedInterior),
      integral_const_mul, integral_spatialHatPiece_closedInterior, integral_const_closedInterior]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo hinner, integral_add
      ((continuous_const.continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Set.Ioo_subset_Icc_self)
      ((((continuous_timeHatFun hdt).continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Set.Ioo_subset_Icc_self).const_mul _),
    setIntegral_const, smul_eq_mul, volume_real_Ioo_of_le (by linarith), hab, integral_const_mul,
    hint_hat]; ring

/-- **Exact WLR Bochner Integral Derivation**: for `0 < dt`, any scaling parameter `Δ`, any star of
`C` triangles `tris`, vertex indices `nodeIdx`, and cell averages `(w_n, w_np1, hu_n, hu_np1,
hv_n, hv_np1)`, `wlrErrorIntegral` equals the algebraic estimator `wlrErrorFormula`. -/
theorem wlrErrorIntegral_eq_formula {C : ℕ} (Δ t_half : ℝ) {dt : ℝ} (hdt : 0 < dt)
    (tris : Fin C → Affine.Triangle ℝ Vec2) (nodeIdx : Fin C → Fin 3)
    (w_n w_np1 hu_n hu_np1 hv_n hv_np1 : Fin C → ℝ) :
    wlrErrorIntegral Δ t_half dt tris nodeIdx w_n w_np1 hu_n hu_np1 hv_n hv_np1 =
      wlrErrorFormula Δ dt tris nodeIdx w_n w_np1 hu_n hu_np1 hv_n hv_np1 := by
  have hmulR : dt * (-1 / dt) = -1 := by have := hdt.ne'; field_simp
  rw [wlrErrorIntegral_def, wlrErrorFormula_def, wlrTermU_def, wlrTermF_def, wlrTermG_def,
    Finset.sum_congr rfl fun c _ ↦
      (integral_cell_wlr_slice hdt (sub_sub_cancel t_half dt)
        (fun _ ht ↦ hasDerivAt_timeHatFun_left ht) (integral_timeHatFun_left hdt)
        (tris c) (nodeIdx c) (w_n c) (hu_n c) (hv_n c)).trans
        (by rw [mul_one_div_cancel hdt.ne', one_mul]),
    Finset.sum_congr rfl fun c _ ↦
      (integral_cell_wlr_slice hdt (add_sub_cancel_left t_half dt)
        (fun _ ht ↦ hasDerivAt_timeHatFun_right ht) (integral_timeHatFun_right hdt)
        (tris c) (nodeIdx c) (w_np1 c) (hu_np1 c) (hv_np1 c)).trans (by rw [hmulR]),
    ← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-! ### 4. Cell WLR Indicator, Tolerance, Steady-Flow Vanishing, and Multi-Level Marking -/

/-- Elementwise WLR cell error indicator `e_j = max_{k=1,2,3} |E_{jk}^{n+1/2}|`. -/
def wlrCellError (E_node : Fin 3 → ℝ) : ℝ := max |E_node 0| (max |E_node 1| |E_node 2|)
theorem wlrCellError_def (E_node : Fin 3 → ℝ) :
    wlrCellError E_node = max |E_node 0| (max |E_node 1| |E_node 2|) := by rfl
/-- Nonnegativity of `wlrCellError`. -/
theorem wlrCellError_nonneg (E_node : Fin 3 → ℝ) : 0 ≤ wlrCellError E_node :=
  (abs_nonneg (E_node 0)).trans (by rw [wlrCellError_def]; exact le_max_left _ _)
/-- Every nodal residual magnitude `|E_node k|` is bounded above by `wlrCellError E_node`. -/
theorem abs_le_wlrCellError (E_node : Fin 3 → ℝ) (k : Fin 3) :
    |E_node k| ≤ wlrCellError E_node := by
  rcases eq_fin3 k with rfl | rfl | rfl <;> simp [wlrCellError_def]
/-- Vanishing characterization of `wlrCellError`. -/
theorem wlrCellError_eq_zero_iff (E_node : Fin 3 → ℝ) :
    wlrCellError E_node = 0 ↔ ∀ k : Fin 3, E_node k = 0 := by
  refine ⟨fun hz k ↦ abs_eq_zero.mp
    (le_antisymm ((abs_le_wlrCellError E_node k).trans hz.le) (abs_nonneg _)), fun h ↦ ?_⟩
  rw [wlrCellError_def, h 0, h 1, h 2]; simp
/-- Zero nodal residuals give `wlrCellError = 0`. -/
@[simp, grind =] theorem wlrCellError_zero : wlrCellError (fun _ ↦ 0) = 0 := by
  rw [wlrCellError_def]; simp

/-- Global WLR error tolerance `ω = σ * max_{j ∈ mesh} e_j` via `FiniteElement.maxIndicator`. -/
noncomputable def wlrTolerance {α : Type*} (mesh : Finset α) (e : α → ℝ) (σ : ℝ) : ℝ :=
  σ * FiniteElement.maxIndicator mesh e
theorem wlrTolerance_def {α : Type*} (mesh : Finset α) (e : α → ℝ) (σ : ℝ) :
    wlrTolerance mesh e σ = σ * FiniteElement.maxIndicator mesh e := by rfl
/-- Nonnegativity of `wlrTolerance` for `0 ≤ σ` and nonnegative cell indicators `e`. -/
theorem wlrTolerance_nonneg {α : Type*} {mesh : Finset α} {e : α → ℝ} {σ : ℝ}
    (hσ : 0 ≤ σ) (he : ∀ j ∈ mesh, 0 ≤ e j) : 0 ≤ wlrTolerance mesh e σ :=
  mul_nonneg hσ (FiniteElement.maxIndicator_nonneg he)

/-- Subset of mesh cells flagged for refinement (`e_j > ω`) via
`FiniteElement.globalThresholdMark`. -/
noncomputable def wlrFlaggedCells {α : Type*} (mesh : Finset α) (e : α → ℝ) (σ : ℝ) : Finset α :=
  FiniteElement.globalThresholdMark mesh e σ
theorem wlrFlaggedCells_def {α : Type*} (mesh : Finset α) (e : α → ℝ) (σ : ℝ) :
    wlrFlaggedCells mesh e σ = FiniteElement.globalThresholdMark mesh e σ := by rfl
@[simp, grind =] theorem mem_wlrFlaggedCells {α : Type*} {mesh : Finset α} {e : α → ℝ}
    {σ : ℝ} {j : α} : j ∈ wlrFlaggedCells mesh e σ ↔ j ∈ mesh ∧ wlrTolerance mesh e σ < e j := by
  rw [wlrFlaggedCells_def, wlrTolerance_def, FiniteElement.mem_globalThresholdMark]
/-- Every WLR-flagged cell belongs to `mesh`. -/
theorem wlrFlaggedCells_subset {α : Type*} (mesh : Finset α) (e : α → ℝ) (σ : ℝ) :
    wlrFlaggedCells mesh e σ ⊆ mesh := by
  rw [wlrFlaggedCells_def]; exact FiniteElement.globalThresholdMark_subset mesh e σ
/-- Failing `FiniteElement.IsWithinTolerance mesh e tol` (`0 ≤ tol`, `σ < 1`) yields nonempty
WLR marking. -/
theorem wlrFlaggedCells_nonempty_of_not_isWithinTolerance {α : Type*} {mesh : Finset α}
    {e : α → ℝ} {tol σ : ℝ} (htol : 0 ≤ tol)
    (hnot : ¬ FiniteElement.IsWithinTolerance mesh e tol) (hσ : σ < 1) :
    (wlrFlaggedCells mesh e σ).Nonempty := by
  rw [wlrFlaggedCells_def]
  exact FiniteElement.globalThresholdMark_nonempty_of_not_isWithinTolerance htol hnot hσ
/-- Dörfler bulk-marking guarantee for `wlrFlaggedCells` for nonnegative indicators and `σ < 1`. -/
theorem isDorflerMarked_wlrFlaggedCells {α : Type*} {mesh : Finset α} {e : α → ℝ} {σ : ℝ}
    (he : ∀ j ∈ mesh, 0 ≤ e j) (hσ : σ < 1) :
    FiniteElement.IsDorflerMarked mesh (wlrFlaggedCells mesh e σ) e
      (1 / (1 + ((mesh.card - 1 : ℕ) : ℝ) * σ ^ 2)) := by
  rw [wlrFlaggedCells_def]; exact FiniteElement.isDorflerMarked_globalThresholdMark he hσ
/-- Identically zero cell indicators yield zero-tolerance satisfaction and an empty flagged set. -/
theorem wlrFlaggedCells_eq_empty_of_eq_zero {α : Type*} (mesh : Finset α) {e : α → ℝ}
    (he : ∀ j ∈ mesh, e j = 0) (σ : ℝ) :
    FiniteElement.IsWithinTolerance mesh e 0 ∧ wlrFlaggedCells mesh e σ = ∅ := by
  have hmax : FiniteElement.maxIndicator mesh e = 0 := by
    by_cases hne : mesh.Nonempty
    · exact le_antisymm ((FiniteElement.maxIndicator_le_iff hne).mpr fun j hj ↦ (he j hj).le)
        (FiniteElement.maxIndicator_nonneg fun j hj ↦ (he j hj).ge)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, FiniteElement.maxIndicator_empty]
  refine ⟨by rw [FiniteElement.isWithinTolerance_iff, hmax],
    Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦ ?_⟩
  rw [mem_wlrFlaggedCells, wlrTolerance_def, hmax, mul_zero] at hj
  rw [he j hj.1] at hj; exact lt_irrefl 0 hj.2

/-- **Lake-at-Rest Vanishing of WLR Error**: on any lake-at-rest state (`w_np1 = w_n` and zero
discharges), regardless of bottom topography or star geometry, `wlrErrorFormula = 0`. -/
theorem wlrErrorFormula_lakeAtRest {C : ℕ} (Δ dt : ℝ) (tris : Fin C → Affine.Triangle ℝ Vec2)
    (nodeIdx : Fin C → Fin 3) {w_n w_np1 hu_n hu_np1 hv_n hv_np1 : Fin C → ℝ}
    (hw : ∀ c : Fin C, w_np1 c = w_n c)
    (hhu_n : ∀ c : Fin C, hu_n c = 0) (hhu_np1 : ∀ c : Fin C, hu_np1 c = 0)
    (hhv_n : ∀ c : Fin C, hv_n c = 0) (hhv_np1 : ∀ c : Fin C, hv_np1 c = 0) :
    wlrErrorFormula Δ dt tris nodeIdx w_n w_np1 hu_n hu_np1 hv_n hv_np1 = 0 := by
  rw [wlrErrorFormula_def, wlrTermU_def, wlrTermF_def, wlrTermG_def,
    Finset.sum_eq_zero fun c _ ↦ by rw [hw c, sub_self, mul_zero],
    Finset.sum_eq_zero fun c _ ↦ by rw [hhu_n c, hhu_np1 c, add_zero, mul_zero],
    Finset.sum_eq_zero fun c _ ↦ by rw [hhv_n c, hhv_np1 c, add_zero, mul_zero],
    add_zero, add_zero, mul_zero]
/-- On any lake-at-rest state with `0 < dt`, `wlrErrorIntegral` vanishes identically. -/
theorem wlrErrorIntegral_lakeAtRest {C : ℕ} (Δ t_half : ℝ) {dt : ℝ} (hdt : 0 < dt)
    (tris : Fin C → Affine.Triangle ℝ Vec2) (nodeIdx : Fin C → Fin 3)
    {w_n w_np1 hu_n hu_np1 hv_n hv_np1 : Fin C → ℝ}
    (hw : ∀ c : Fin C, w_np1 c = w_n c)
    (hhu_n : ∀ c : Fin C, hu_n c = 0) (hhu_np1 : ∀ c : Fin C, hu_np1 c = 0)
    (hhv_n : ∀ c : Fin C, hv_n c = 0) (hhv_np1 : ∀ c : Fin C, hv_np1 c = 0) :
    wlrErrorIntegral Δ t_half dt tris nodeIdx w_n w_np1 hu_n hu_np1 hv_n hv_np1 = 0 := by
  rw [wlrErrorIntegral_eq_formula Δ t_half hdt]
  exact wlrErrorFormula_lakeAtRest Δ dt tris nodeIdx hw hhu_n hhu_np1 hhv_n hhv_np1

/-- Cyclic successor `(c + 1) mod C` on `Fin C`, well-defined as a permutation for every `C : ℕ`. -/
def cyclicNext {C : ℕ} (c : Fin C) : Fin C :=
  ⟨(c.val + 1) % C, Nat.mod_lt _ (Nat.zero_lt_of_lt c.isLt)⟩
theorem cyclicNext_def {C : ℕ} (c : Fin C) :
    cyclicNext c = ⟨(c.val + 1) % C, Nat.mod_lt _ (Nat.zero_lt_of_lt c.isLt)⟩ := by rfl

private def cyclicNextEquiv (C : ℕ) : Fin C ≃ Fin C where
  toFun := cyclicNext
  invFun c := ⟨(c.val + C - 1) % C, Nat.mod_lt _ (Nat.zero_lt_of_lt c.isLt)⟩
  left_inv c := by
    ext; dsimp only [cyclicNext]; have hc := c.isLt
    by_cases hlast : c.val + 1 = C
    · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega : c.val + 1 < C),
        show c.val + 1 + C - 1 = c.val + C by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hc]
  right_inv c := by
    ext; dsimp only [cyclicNext]; have hc := c.isLt
    rcases Nat.eq_zero_or_pos c.val with h0 | hpos
    · rw [h0, zero_add, Nat.mod_eq_of_lt (show C - 1 < C by omega),
        show C - 1 + 1 = C by omega, Nat.mod_self]
    · rw [show c.val + C - 1 = (c.val - 1) + C by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (show c.val - 1 < C by omega), show c.val - 1 + 1 = c.val by omega,
        Nat.mod_eq_of_lt hc]

/-- Closed positively-oriented vertex star of `C` triangles cyclically surrounding `v₀`. -/
def IsClosedVertexStar {C : ℕ} (v₀ : Vec2) (tris : Fin C → Affine.Triangle ℝ Vec2)
    (nodeIdx : Fin C → Fin 3) : Prop :=
  0 < C ∧ (∀ c : Fin C, (tris c).points (nodeIdx c) = v₀) ∧
    (∀ c : Fin C, 0 < triSignedArea2D (tris c)) ∧
    (∀ c : Fin C, (tris c).points (edgeEndIdx (nodeIdx c)) =
      (tris (cyclicNext c)).points (edgeStartIdx (nodeIdx (cyclicNext c))))
theorem isClosedVertexStar_def {C : ℕ} (v₀ : Vec2) (tris : Fin C → Affine.Triangle ℝ Vec2)
    (nodeIdx : Fin C → Fin 3) : IsClosedVertexStar v₀ tris nodeIdx =
      (0 < C ∧ (∀ c : Fin C, (tris c).points (nodeIdx c) = v₀) ∧
        (∀ c : Fin C, 0 < triSignedArea2D (tris c)) ∧
        (∀ c : Fin C, (tris c).points (edgeEndIdx (nodeIdx c)) =
          (tris (cyclicNext c)).points (edgeStartIdx (nodeIdx (cyclicNext c))))) := by rfl
@[simp, grind =] theorem isClosedVertexStar_iff {C : ℕ} (v₀ : Vec2)
    (tris : Fin C → Affine.Triangle ℝ Vec2) (nodeIdx : Fin C → Fin 3) :
    IsClosedVertexStar v₀ tris nodeIdx ↔
      0 < C ∧ (∀ c : Fin C, (tris c).points (nodeIdx c) = v₀) ∧
        (∀ c : Fin C, 0 < triSignedArea2D (tris c)) ∧
        (∀ c : Fin C, (tris c).points (edgeEndIdx (nodeIdx c)) =
          (tris (cyclicNext c)).points (edgeStartIdx (nodeIdx (cyclicNext c)))) := by exact Iff.rfl
/-- Adjacent triangles in any `IsClosedVertexStar` share their common interior spoke edge. -/
theorem IsClosedVertexStar.sharesEdge_cyclicNext {C : ℕ} {v₀ : Vec2}
    {tris : Fin C → Affine.Triangle ℝ Vec2} {nodeIdx : Fin C → Fin 3}
    (hstar : IsClosedVertexStar v₀ tris nodeIdx) (c : Fin C) :
    SharesEdge (tris c) (edgeStartIdx (nodeIdx c))
      (tris (cyclicNext c)) (edgeEndIdx (nodeIdx (cyclicNext c))) := by
  obtain ⟨_, hv₀, _, hcyc⟩ := hstar
  have hA : edgeStartIdx (edgeStartIdx (nodeIdx c)) = edgeEndIdx (nodeIdx c) ∧
      edgeEndIdx (edgeStartIdx (nodeIdx c)) = nodeIdx c := by
    rcases eq_fin3 (nodeIdx c) with h | h | h <;> simp [h]
  have hB : edgeStartIdx (edgeEndIdx (nodeIdx (cyclicNext c))) = nodeIdx (cyclicNext c) ∧
      edgeEndIdx (edgeEndIdx (nodeIdx (cyclicNext c))) =
        edgeStartIdx (nodeIdx (cyclicNext c)) := by
    rcases eq_fin3 (nodeIdx (cyclicNext c)) with h | h | h <;> simp [h]
  rw [sharesEdge_iff]
  exact Or.inr ⟨by rw [hA.1, hB.2, hcyc c], by rw [hA.2, hB.1, hv₀ c, hv₀ (cyclicNext c)]⟩

/-- **Closed-Star Horizontal `x`-Gradient Sum Identity**: for any cyclic fan of positively oriented
triangles whose opposite outer edges close cyclically, the area-weighted `hatGradX` sum is `0`. -/
theorem sum_hatGradX_mul_triArea_closedStar_eq_zero {C : ℕ}
    {tris : Fin C → Affine.Triangle ℝ Vec2} {nodeIdx : Fin C → Fin 3}
    (hpos : ∀ c : Fin C, 0 < triSignedArea2D (tris c))
    (hcyc : ∀ c : Fin C, (tris c).points (edgeEndIdx (nodeIdx c)) =
      (tris (cyclicNext c)).points (edgeStartIdx (nodeIdx (cyclicNext c)))) :
    (∑ c : Fin C, hatGradX (tris c) (nodeIdx c) * triArea (tris c)) = 0 := by
  let f : Fin C → ℝ := fun c ↦ (tris c).points (edgeStartIdx (nodeIdx c)) 1
  have hterm : ∀ c : Fin C, hatGradX (tris c) (nodeIdx c) * triArea (tris c) =
      (1 / 2 : ℝ) * (f c - f (cyclicNext c)) := fun c ↦ by
    have := (hpos c).ne'
    rw [hatGradX_def, hatGradDenom_eq_two_signedArea, triArea_def, abs_of_pos (hpos c), hcyc c]
    dsimp only [f]; field_simp
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [show (∑ c : Fin C, f (cyclicNext c)) = ∑ c : Fin C, f c from
    Equiv.sum_comp (cyclicNextEquiv C) f, sub_self, mul_zero]
/-- **Closed-Star Horizontal `y`-Gradient Sum Identity**: for any cyclic fan of positively oriented
triangles whose opposite outer edges close cyclically, the area-weighted `hatGradY` sum is `0`. -/
theorem sum_hatGradY_mul_triArea_closedStar_eq_zero {C : ℕ}
    {tris : Fin C → Affine.Triangle ℝ Vec2} {nodeIdx : Fin C → Fin 3}
    (hpos : ∀ c : Fin C, 0 < triSignedArea2D (tris c))
    (hcyc : ∀ c : Fin C, (tris c).points (edgeEndIdx (nodeIdx c)) =
      (tris (cyclicNext c)).points (edgeStartIdx (nodeIdx (cyclicNext c)))) :
    (∑ c : Fin C, hatGradY (tris c) (nodeIdx c) * triArea (tris c)) = 0 := by
  let f : Fin C → ℝ := fun c ↦ (tris c).points (edgeStartIdx (nodeIdx c)) 0
  have hterm : ∀ c : Fin C, hatGradY (tris c) (nodeIdx c) * triArea (tris c) =
      (1 / 2 : ℝ) * (f (cyclicNext c) - f c) := fun c ↦ by
    have := (hpos c).ne'
    rw [hatGradY_def, hatGradDenom_eq_two_signedArea, triArea_def, abs_of_pos (hpos c), hcyc c]
    dsimp only [f]; field_simp
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [show (∑ c : Fin C, f (cyclicNext c)) = ∑ c : Fin C, f c from
    Equiv.sum_comp (cyclicNextEquiv C) f, sub_self, mul_zero]

/-- **Steady Spatially-Uniform Flow Vanishing on Closed Stars**: on any closed positively-oriented
vertex star, every steady state (`w_np1 = w_n`) with spatially uniform horizontal discharges
(`hu_n = hu_np1 = q_x`, `hv_n = hv_np1 = q_y`) yields identically zero WLR error. -/
theorem wlrErrorFormula_closedStar_steadyUniform {C : ℕ} (Δ dt q_x q_y : ℝ)
    {tris : Fin C → Affine.Triangle ℝ Vec2} {nodeIdx : Fin C → Fin 3}
    (hpos : ∀ c : Fin C, 0 < triSignedArea2D (tris c))
    (hcyc : ∀ c : Fin C, (tris c).points (edgeEndIdx (nodeIdx c)) =
      (tris (cyclicNext c)).points (edgeStartIdx (nodeIdx (cyclicNext c))))
    {w_n w_np1 hu_n hu_np1 hv_n hv_np1 : Fin C → ℝ} (hw : ∀ c : Fin C, w_np1 c = w_n c)
    (hhu_n : ∀ c : Fin C, hu_n c = q_x) (hhu_np1 : ∀ c : Fin C, hu_np1 c = q_x)
    (hhv_n : ∀ c : Fin C, hv_n c = q_y) (hhv_np1 : ∀ c : Fin C, hv_np1 c = q_y) :
    wlrErrorFormula Δ dt tris nodeIdx w_n w_np1 hu_n hu_np1 hv_n hv_np1 = 0 := by
  have hF : wlrTermF dt tris nodeIdx hu_n hu_np1 =
      (dt * q_x) * ∑ c : Fin C, hatGradX (tris c) (nodeIdx c) * triArea (tris c) := by
    rw [wlrTermF_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ ↦ by rw [hhu_n c, hhu_np1 c]; ring
  have hG : wlrTermG dt tris nodeIdx hv_n hv_np1 =
      (dt * q_y) * ∑ c : Fin C, hatGradY (tris c) (nodeIdx c) * triArea (tris c) := by
    rw [wlrTermG_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ ↦ by rw [hhv_n c, hhv_np1 c]; ring
  rw [wlrErrorFormula_def, wlrTermU_def,
    Finset.sum_eq_zero fun c _ ↦ by rw [hw c, sub_self, mul_zero], hF, hG,
    sum_hatGradX_mul_triArea_closedStar_eq_zero hpos hcyc,
    sum_hatGradY_mul_triArea_closedStar_eq_zero hpos hcyc, mul_zero, mul_zero, add_zero, add_zero,
    mul_zero]

/-- **Temporal Jump Sensitivity**: on any nonempty star (`0 < C`) with `Δ ≠ 0` and zero discharge,
a nontrivial uniform temporal jump `w₀ ≠ w₁` (`w_n = w₀`, `w_np1 = w₁`) gives nonzero WLR error. -/
theorem wlrErrorFormula_temporalJump_ne_zero {C : ℕ} (hC : 0 < C) {Δ : ℝ} (hΔ : Δ ≠ 0) (dt : ℝ)
    (tris : Fin C → Affine.Triangle ℝ Vec2) (nodeIdx : Fin C → Fin 3) {w₀ w₁ : ℝ} (hw : w₀ ≠ w₁)
    {w_n w_np1 hu_n hu_np1 hv_n hv_np1 : Fin C → ℝ}
    (hw_n : ∀ c : Fin C, w_n c = w₀) (hw_np1 : ∀ c : Fin C, w_np1 c = w₁)
    (hhu_n : ∀ c : Fin C, hu_n c = 0) (hhu_np1 : ∀ c : Fin C, hu_np1 c = 0)
    (hhv_n : ∀ c : Fin C, hv_n c = 0) (hhv_np1 : ∀ c : Fin C, hv_np1 c = 0) :
    wlrErrorFormula Δ dt tris nodeIdx w_n w_np1 hu_n hu_np1 hv_n hv_np1 ≠ 0 := by
  have hU : wlrTermU tris w_n w_np1 = (1 / 3 : ℝ) * (w₀ - w₁) * ∑ c : Fin C, triArea (tris c) := by
    rw [wlrTermU_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ ↦ by rw [hw_n c, hw_np1 c]; ring
  have hsum_pos : 0 < ∑ c : Fin C, triArea (tris c) :=
    Finset.sum_pos (fun c _ ↦ triArea_pos (tris c)) ⟨⟨0, hC⟩, Finset.mem_univ _⟩
  rw [wlrErrorFormula_def, wlrTermF_def,
    Finset.sum_eq_zero fun c _ ↦ by rw [hhu_n c, hhu_np1 c, add_zero, mul_zero], wlrTermG_def,
    Finset.sum_eq_zero fun c _ ↦ by rw [hhv_n c, hhv_np1 c, add_zero, mul_zero], hU, add_zero,
    add_zero]
  exact mul_ne_zero (one_div_ne_zero hΔ)
    (mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hw)) hsum_pos.ne')

private lemma affineIndependent_mk3 {p₀ p₁ p₂ : Vec2}
    (hdet : (p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₂ 0 - p₀ 0) * (p₁ 1 - p₀ 1) ≠ 0) :
    AffineIndependent ℝ ![p₀, p₁, p₂] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ ![p₀, p₁, p₂] 0,
    ← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin 3))]
  refine Fintype.linearIndependent_iff.mpr fun g hg j ↦ ?_
  have h0 := congrArg (fun u : Vec2 ↦ u 0) hg; have h1 := congrArg (fun u : Vec2 ↦ u 1) hg
  simp only [Fin.sum_univ_two, Function.comp_apply, finSuccAboveEquiv_apply, Fin.succAbove_zero,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, vsub_eq_sub, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Nat.succ_eq_add_one, Nat.reduceAdd,
    Matrix.tail_cons, Matrix.head_cons, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
    PiLp.zero_apply, smul_eq_mul] at h0 h1
  have hg0 : g 0 * ((p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₂ 0 - p₀ 0) * (p₁ 1 - p₀ 1)) = 0 := by
    linear_combination (p₂ 1 - p₀ 1) * h0 - (p₂ 0 - p₀ 0) * h1
  have hg1 : g 1 * ((p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₂ 0 - p₀ 0) * (p₁ 1 - p₀ 1)) = 0 := by
    linear_combination (p₁ 0 - p₀ 0) * h1 - (p₁ 1 - p₀ 1) * h0
  fin_cases j <;> [exact (mul_eq_zero.mp hg0).resolve_right hdet;
    exact (mul_eq_zero.mp hg1).resolve_right hdet]

private noncomputable def quadTri0 : Affine.Triangle ℝ Vec2 :=
  ⟨![vec2 0 0, vec2 1 0, vec2 0 1], affineIndependent_mk3 (by simp)⟩
private noncomputable def quadTri1 : Affine.Triangle ℝ Vec2 :=
  ⟨![vec2 0 0, vec2 0 1, vec2 (-1) 0], affineIndependent_mk3 (by simp)⟩
private noncomputable def quadTri2 : Affine.Triangle ℝ Vec2 :=
  ⟨![vec2 0 0, vec2 (-1) 0, vec2 0 (-1)], affineIndependent_mk3 (by simp)⟩
private noncomputable def quadTri3 : Affine.Triangle ℝ Vec2 :=
  ⟨![vec2 0 0, vec2 0 (-1), vec2 1 0], affineIndependent_mk3 (by simp)⟩

/-- Concrete instantiation of `IsClosedVertexStar` on the four unit-quadrant triangles around
`vec2 0 0`. -/
theorem exists_isClosedVertexStar_four_quadrants :
    ∃ (tris : Fin 4 → Affine.Triangle ℝ Vec2) (nodeIdx : Fin 4 → Fin 3),
      IsClosedVertexStar (vec2 0 0) tris nodeIdx := by
  refine ⟨![quadTri0, quadTri1, quadTri2, quadTri3], fun _ ↦ 0, by decide, fun c ↦ ?_,
    fun c ↦ ?_, fun c ↦ ?_⟩
  · fin_cases c <;> rfl
  · fin_cases c <;> { rw [triSignedArea2D_def]; simp [quadTri0, quadTri1, quadTri2, quadTri3] }
  · fin_cases c <;> simp [cyclicNext_def, quadTri0, quadTri1, quadTri2, quadTri3]

/-- **Spatial Jump Sensitivity Witness**: explicit conforming 2-triangle patch sharing an interior
edge at `vec2 0 0` on which steady water elevation (`w_n = w_np1`) with a spatial jump in horizontal
discharge `hu` yields strictly nonzero WLR residual (`wlrErrorFormula ≠ 0`). -/
theorem wlrErrorFormula_spatialJump_witness {Δ dt : ℝ} (hΔ : Δ ≠ 0) (hdt : 0 < dt) :
    ∃ (tris : Fin 2 → Affine.Triangle ℝ Vec2) (nodeIdx : Fin 2 → Fin 3) (w hu : Fin 2 → ℝ),
      SharesEdge (tris 0) 1 (tris 1) 2 ∧ hu 0 ≠ hu 1 ∧
      wlrErrorFormula Δ dt tris nodeIdx w w hu hu (fun _ ↦ 0) (fun _ ↦ 0) ≠ 0 := by
  refine ⟨![quadTri0, quadTri1], fun _ ↦ 0, fun _ ↦ 1, ![1, 0], ?_, by norm_num, ?_⟩
  · rw [sharesEdge_iff]; exact Or.inr ⟨by simp [quadTri0, quadTri1], by simp [quadTri0, quadTri1]⟩
  · have harea0 : triArea quadTri0 = 1 / 2 := by
      rw [triArea_def, triSignedArea2D_def]; simp [quadTri0]
    have harea1 : triArea quadTri1 = 1 / 2 := by
      rw [triArea_def, triSignedArea2D_def]; simp [quadTri1]
    have hgx0 : hatGradX quadTri0 0 = -1 := by
      rw [hatGradX_def, hatGradDenom_eq_two_signedArea, triSignedArea2D_def]; simp [quadTri0]
    rw [wlrErrorFormula_def, wlrTermU_def, wlrTermF_def, wlrTermG_def]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, mul_zero,
      add_zero, zero_add, harea0, harea1, hgx0]
    rw [show (1 / Δ) * (-1 * (dt / 2) * (1 / 2) * (1 + 1)) = -(dt / (2 * Δ)) by ring]
    exact neg_ne_zero.mpr (div_ne_zero hdt.ne' (mul_ne_zero two_ne_zero hΔ))

/-- Multi-level WLR refinement criterion `e_j > ω * 2 ^ ((m : ℤ) - 1)` flagging cell `j` for `m`
refinement levels without truncated natural-number subtraction. -/
def wlrMultiLevelFlag (ω e_j : ℝ) (m : ℕ) : Prop := ω * (2 : ℝ) ^ ((m : ℤ) - 1) < e_j
theorem wlrMultiLevelFlag_def (ω e_j : ℝ) (m : ℕ) :
    wlrMultiLevelFlag ω e_j m = (ω * (2 : ℝ) ^ ((m : ℤ) - 1) < e_j) := by rfl
@[simp, grind =] theorem wlrMultiLevelFlag_iff (ω e_j : ℝ) (m : ℕ) :
    wlrMultiLevelFlag ω e_j m ↔ ω * (2 : ℝ) ^ ((m : ℤ) - 1) < e_j := by exact Iff.rfl
/-- At single refinement level `m = 1`, `wlrMultiLevelFlag` reduces to `ω < e_j`. -/
theorem wlrMultiLevelFlag_one (ω e_j : ℝ) : wlrMultiLevelFlag ω e_j 1 ↔ ω < e_j := by simp
/-- Multi-level unlimited water-surface gradient refinement criterion
`wx ^ 2 + wy ^ 2 > 0.0005 * 2 ^ ((m : ℤ) - 1)` without truncated natural-number subtraction. -/
def gradMultiLevelFlag (wx wy : ℝ) (m : ℕ) : Prop :=
  (5e-4 : ℝ) * (2 : ℝ) ^ ((m : ℤ) - 1) < wx ^ 2 + wy ^ 2
theorem gradMultiLevelFlag_def (wx wy : ℝ) (m : ℕ) :
    gradMultiLevelFlag wx wy m = ((5e-4 : ℝ) * (2 : ℝ) ^ ((m : ℤ) - 1) < wx ^ 2 + wy ^ 2) := by
  rfl
@[simp, grind =] theorem gradMultiLevelFlag_iff (wx wy : ℝ) (m : ℕ) :
    gradMultiLevelFlag wx wy m ↔ (5e-4 : ℝ) * (2 : ℝ) ^ ((m : ℤ) - 1) < wx ^ 2 + wy ^ 2 := by
  exact Iff.rfl
/-- Downward monotonicity of `wlrMultiLevelFlag` across refinement levels `m₁ ≤ m₂` for `0 ≤ ω`. -/
theorem wlrMultiLevelFlag_anti_level {ω e_j : ℝ} (hω : 0 ≤ ω) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    (hflag : wlrMultiLevelFlag ω e_j m₂) : wlrMultiLevelFlag ω e_j m₁ := by
  rw [wlrMultiLevelFlag_iff] at hflag ⊢
  exact lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left
      (zpow_le_zpow_right₀ (by norm_num) (by omega : (m₁ : ℤ) - 1 ≤ (m₂ : ℤ) - 1)) hω)
    hflag
/-- Downward monotonicity of `gradMultiLevelFlag` across refinement levels `m₁ ≤ m₂`. -/
theorem gradMultiLevelFlag_anti_level {wx wy : ℝ} {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    (hflag : gradMultiLevelFlag wx wy m₂) : gradMultiLevelFlag wx wy m₁ := by
  rw [gradMultiLevelFlag_iff] at hflag ⊢
  exact lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left
      (zpow_le_zpow_right₀ (by norm_num) (by omega : (m₁ : ℤ) - 1 ≤ (m₂ : ℤ) - 1))
      (by norm_num)) hflag
/-- **Scale-Invariance and Subtle-Feature Separation** (`wlrMultiLevelFlag` vs.
`gradMultiLevelFlag`): WLR multi-level marking relative to `wlrTolerance mesh e σ` is invariant
under positive amplitude rescaling `lam > 0`, whereas `gradMultiLevelFlag` misses small-gradient
features (`wx ^ 2 + wy ^ 2 ≤ 5e-4`) at every positive refinement level `1 ≤ m`. -/
theorem wlr_vs_grad_multiLevel_separation {α : Type*} (mesh : Finset α) (e : α → ℝ) (σ : ℝ) :
    (∀ {lam : ℝ}, 0 < lam → ∀ j m,
      wlrMultiLevelFlag (wlrTolerance mesh (fun i ↦ lam * e i) σ) (lam * e j) m ↔
        wlrMultiLevelFlag (wlrTolerance mesh e σ) (e j) m) ∧
    (∀ {wx wy : ℝ} {m : ℕ}, 1 ≤ m → wx ^ 2 + wy ^ 2 ≤ 5e-4 → ¬ gradMultiLevelFlag wx wy m) := by
  refine ⟨fun {lam} hlam j m ↦ ?_, fun {wx wy m} hm hsmall hgrad ↦ ?_⟩
  · have hmax : FiniteElement.maxIndicator mesh (fun i ↦ lam * e i) =
        lam * FiniteElement.maxIndicator mesh e := by
      by_cases hne : mesh.Nonempty
      · refine le_antisymm
          ((FiniteElement.maxIndicator_le_iff hne).mpr fun i hi ↦
            mul_le_mul_of_nonneg_left (FiniteElement.le_maxIndicator hi) hlam.le) ?_
        obtain ⟨i₀, hi₀, heq⟩ := FiniteElement.exists_mem_eq_maxIndicator (η := e) hne
        rw [← heq]; exact FiniteElement.le_maxIndicator (η := fun i ↦ lam * e i) hi₀
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, FiniteElement.maxIndicator_empty,
          FiniteElement.maxIndicator_empty, mul_zero]
    rw [wlrMultiLevelFlag_iff, wlrMultiLevelFlag_iff, wlrTolerance_def, wlrTolerance_def, hmax,
      show σ * (lam * FiniteElement.maxIndicator mesh e) * (2 : ℝ) ^ ((m : ℤ) - 1) =
        lam * (σ * FiniteElement.maxIndicator mesh e * (2 : ℝ) ^ ((m : ℤ) - 1)) by ring]
    exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  · rw [gradMultiLevelFlag_iff] at hgrad
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ ((m : ℤ) - 1) :=
      one_le_zpow₀ (by norm_num) (by omega : (0 : ℤ) ≤ (m : ℤ) - 1)
    linarith [mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 5e-4)]

end Papers.arxiv_2011_06143
