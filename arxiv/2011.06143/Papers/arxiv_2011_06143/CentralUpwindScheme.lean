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

public import Papers.arxiv_2011_06143.SaintVenantSystem
public import Papers.arxiv_2011_06143.TriangularGrid

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Second-Order Central-Upwind Scheme on Triangular Grids

Spatial and explicit draining-step discretization of the two-dimensional Saint-Venant shallow-water
system on unstructured triangular grids, formalized from Section 2 of Epshteyn and Nguyen
(`arXiv:2011.06143v1`, lines 560–736) under standard Lean axioms.

## Main declarations
* `pwLinearRecon`, `pwLinearRecon_at_center`, `pwLinearRecon_avg_midpoints`,
  `pwLinearRecon_integral_closedInterior`, `midpointConservativeState`,
  `waterDepth_midpointConservativeState`, `FloodState`, `cellAvgBed`, `cellMaxBed`,
  `classifyFloodState`, `wetDryWaterSurface`, `piecewiseLinearBed_le_wetDryWaterSurface`,
  `wetDryWaterSurface_lakeAtRest_submerged`, `wetDryWaterSurface_lakeAtRest_shoreline`.
* `oneSidedSpeedIn`, `oneSidedSpeedOut`, `oneSidedSpeedIn_nonneg`, `oneSidedSpeedOut_nonneg`,
  `oneSidedSpeedIn_neg_normal`, `oneSidedSpeedOut_neg_normal`, `oneSidedSpeedIn_dry_rest`,
  `oneSidedSpeedOut_dry_rest`, `oneSidedSpeedIn_add_out_pos`.
* `centralUpwindFlux`, `centralAvgFlux`, `centralUpwindFluxSafe`, `centralUpwindFlux_consistent`,
  `centralAvgFlux_consistent`, `centralUpwindFluxSafe_consistent`, `centralUpwindFlux_skewSymm`,
  `centralAvgFlux_skewSymm`, `centralUpwindFluxSafe_skewSymm`, `centralUpwindFlux_lakeAtRest`,
  `centralUpwindFluxSafe_lakeAtRest`, `sum_skewSymm_edge_flux_eq_zero`, `centralUpwindFlux_mass_le`.
* `SatisfiesCellCFL`, `cellOutflow`, `drainingStepRatio`, `drainingStep`, `edgeDrainingStep`,
  `erratum1_drainingStepRatio_gt_dt_counterexample`, `dt_le_drainingStepRatio_of_cfl`,
  `min_dt_drainingStepRatio_eq_dt_of_cfl`, `drainingStep_eq_dt_of_cfl`,
  `edgeDrainingStep_mul_skewSymm`, `drainingEuler_depth_nonneg`,
  `standardEuler_depth_nonneg_of_cfl`.
* `wellBalancedSourceX`, `wellBalancedSourceY`, `wellBalancedSource`, `semidiscreteRHS`,
  `drainingEulerUpdate`, `wellBalanced_drainingEuler_lakeAtRest`,
  `wellBalanced_semidiscrete_lakeAtRest`, `drainingEulerUpdate_lakeAtRest`.

## Source correspondence
* Section 2, semi-discrete ODE  `(2.2)` and central-upwind flux
   `(2.3)` with Remark 2.1 fallback (`arXiv:2011.06143v1`, lines 568–585, 655–665):
  `semidiscreteRHS`, `centralUpwindFlux`, `centralAvgFlux`, `centralUpwindFluxSafe`,
  `centralUpwindFlux_consistent`, `centralUpwindFlux_skewSymm`, `sum_skewSymm_edge_flux_eq_zero`,
  `centralUpwindFlux_mass_le`.
* Section 2, piecewise linear reconstruction  `(2.4)` and
  wet/dry water-surface reconstruction  `(2.5)`–`(2.6)` (`arXiv:2011.06143v1`,
  lines 587–637): `pwLinearRecon`, `midpointConservativeState`, `FloodState`,
  `classifyFloodState`, `wetDryWaterSurface`, `piecewiseLinearBed_le_wetDryWaterSurface`.
* Section 2, one-sided local speeds  `(2.7)`, CFL
  `(2.8)`, and local draining time steps `(2.9)` (`arXiv:2011.06143v1`, lines 638–702):
  `oneSidedSpeedIn`, `oneSidedSpeedOut`, `SatisfiesCellCFL`, `cellOutflow`, `drainingStepRatio`,
  `drainingStep`, `edgeDrainingStep`, `drainingEuler_depth_nonneg`.
* Section 2, well-balanced quadrature –
  `(2.10)`–`(2.11)` (`arXiv:2011.06143v1`, lines 704–728): `wellBalancedSourceX`,
  `wellBalancedSourceY`, `wellBalancedSource`, `wellBalanced_drainingEuler_lakeAtRest`,
  `wellBalanced_semidiscrete_lakeAtRest`.

## Formalization Notes
* **Erratum 1 (Section 2, line 686, `arXiv:2011.06143v1`)**: After defining the draining time-step
  quotient $\Delta t_j^{\mathrm{drain}} := |T_j|\,\bar{h}_j^n / \sum_{k=1}^3 \max(0, H^{(1)}_{jk})$
  (`drainingStepRatio`), line 686 states that "for fully flooded cells
  $\Delta t_j^{\mathrm{drain}} = \Delta t$". Taken literally for the unclipped quotient, this
  equality fails: on a fully flooded cell satisfying the strict CFL condition `(2.8)`, the quotient
  strictly exceeds $\Delta t$ whenever net outflow is positive. We exhibit a CFL-admissible fully
  flooded cell (`erratum1_drainingStepRatio_gt_dt_counterexample`) with $\Delta t = 1 / 100 < 1 / 2
  = \Delta t_j^{\mathrm{drain}}$, and prove the sharp repair (`dt_le_drainingStepRatio_of_cfl`,
  `min_dt_drainingStepRatio_eq_dt_of_cfl`, `drainingStep_eq_dt_of_cfl`): on every CFL-admissible
  fully flooded cell, $\Delta t \le \Delta t_j^{\mathrm{drain}}$, so clipping by
  $\min(\Delta t, \cdot)$ as in `(2.9)` recovers $\Delta t$ exactly.
-/

public section

namespace Papers.arxiv_2011_06143

open FiniteElement.TaylorHood MeasureTheory

private lemma eq_fin3_local (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
private lemma mat_cons_two_local {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl

/-! ### 1. Piecewise Linear Reconstruction and Wet/Dry Surface Correction `(2.4)`–`(2.6)` -/

/-- Cell-centered affine reconstruction `u_c + ux (x_0 - c_0) + uy (x_1 - c_1)` around `c`. -/
def pwLinearRecon (u_c ux uy : ℝ) (c x : Vec2) : ℝ :=
  u_c + ux * (x 0 - c 0) + uy * (x 1 - c 1)
theorem pwLinearRecon_def (u_c ux uy : ℝ) (c : Vec2) :
    pwLinearRecon u_c ux uy c = fun x ↦ u_c + ux * (x 0 - c 0) + uy * (x 1 - c 1) := by rfl
theorem pwLinearRecon_apply (u_c ux uy : ℝ) (c x : Vec2) :
    pwLinearRecon u_c ux uy c x = u_c + ux * (x 0 - c 0) + uy * (x 1 - c 1) := by rfl
@[simp, grind =] theorem pwLinearRecon_at_center (u_c ux uy : ℝ) (c : Vec2) :
    pwLinearRecon u_c ux uy c c = u_c := by simp [pwLinearRecon_apply]
@[simp, grind =] theorem pwLinearRecon_zero_slopes (u_c : ℝ) (c x : Vec2) :
    pwLinearRecon u_c 0 0 c x = u_c := by simp [pwLinearRecon_apply]

/-- Exact Bochner integral of `pwLinearRecon` over `T.closedInterior` for any center `c`. -/
theorem integral_pwLinearRecon_closedInterior (T : Affine.Triangle ℝ Vec2)
    (u_c ux uy : ℝ) (c : Vec2) :
    (∫ x in T.closedInterior, pwLinearRecon u_c ux uy c x) =
      triArea T * pwLinearRecon u_c ux uy c (triBarycenter T) := by
  have hfun : (fun x : Vec2 ↦ pwLinearRecon u_c ux uy c x) =
      fun x : Vec2 ↦ ux * x 0 + uy * x 1 + (u_c - ux * c 0 - uy * c 1) :=
    funext fun x ↦ by rw [pwLinearRecon_apply]; ring
  rw [hfun, integral_affine_closedInterior, pwLinearRecon_apply]; ring

/-- Normalized Lebesgue integral of a barycenter-centered linear reconstruction equals `u_c`. -/
theorem pwLinearRecon_integral_closedInterior (T : Affine.Triangle ℝ Vec2) (u_c ux uy : ℝ) :
    (1 / triArea T) *
      (∫ x in T.closedInterior, pwLinearRecon u_c ux uy (triBarycenter T) x) = u_c := by
  rw [integral_pwLinearRecon_closedInterior, pwLinearRecon_at_center]
  have hA := triArea_ne_zero T; field_simp

/-- Three-edge-midpoint average of a barycenter-centered linear reconstruction equals `u_c`. -/
theorem pwLinearRecon_avg_midpoints (T : Affine.Triangle ℝ Vec2) (u_c ux uy : ℝ) :
    (1 / 3 : ℝ) * ∑ k : Fin 3,
      pwLinearRecon u_c ux uy (triBarycenter T) (triEdgeMidpoint T k) = u_c := by
  have hquad := (average_affine_eq_barycenter_and_midpoints T ux uy
    (u_c - ux * triBarycenter T 0 - uy * triBarycenter T 1)).2.2
  have hfun : ∀ x : Vec2, ux * x 0 + uy * x 1 +
      (u_c - ux * triBarycenter T 0 - uy * triBarycenter T 1) =
      pwLinearRecon u_c ux uy (triBarycenter T) x := fun x ↦ by rw [pwLinearRecon_apply]; ring
  simp_rw [hfun] at hquad; rw [← hquad, pwLinearRecon_at_center]

/-- Reconstructed conservative equilibrium state `(w_M, (w_M - B_M) u_M, (w_M - B_M) v_M)^T` at an
edge midpoint from reconstructed `(w_M, u_M, v_M)` and midpoint bed elevation `B_M`. -/
def midpointConservativeState (w_M u_M v_M B_M : ℝ) : StateVec :=
  ![w_M, (w_M - B_M) * u_M, (w_M - B_M) * v_M]
theorem midpointConservativeState_def (w_M u_M v_M B_M : ℝ) :
    midpointConservativeState w_M u_M v_M B_M =
      ![w_M, (w_M - B_M) * u_M, (w_M - B_M) * v_M] := by rfl
@[simp, grind =] theorem midpointConservativeState_zero (w_M u_M v_M B_M : ℝ) :
    midpointConservativeState w_M u_M v_M B_M 0 = w_M := by rfl
@[simp, grind =] theorem midpointConservativeState_one (w_M u_M v_M B_M : ℝ) :
    midpointConservativeState w_M u_M v_M B_M 1 = (w_M - B_M) * u_M := by rfl
@[simp, grind =] theorem midpointConservativeState_two (w_M u_M v_M B_M : ℝ) :
    midpointConservativeState w_M u_M v_M B_M 2 = (w_M - B_M) * v_M := by rfl
theorem waterDepth_midpointConservativeState (w_M u_M v_M B_M : ℝ) :
    waterDepth (midpointConservativeState w_M u_M v_M B_M) B_M = w_M - B_M := by simp
theorem midpointConservativeState_lakeAtRest (w_M B_M : ℝ) :
    midpointConservativeState w_M 0 0 B_M = ![w_M, 0, 0] := by ext i; fin_cases i <;> simp

/-- Wet/dry flooding classification of a triangular cell. -/
inductive FloodState : Type
  /-- Dry cell (`w_bar ≤ cellAvgBed`). -/
  | dry
  /-- Partially flooded cell (`cellAvgBed < w_bar < cellMaxBed`). -/
  | partiallyFlooded
  /-- Fully flooded cell (`cellAvgBed < w_bar` and `cellMaxBed ≤ w_bar`). -/
  | fullyFlooded
  deriving DecidableEq, Repr

/-- Cell-average bottom elevation `(B_hat 0 + B_hat 1 + B_hat 2) / 3` from vertex bed values. -/
noncomputable def cellAvgBed (B_hat : Fin 3 → ℝ) : ℝ := (B_hat 0 + B_hat 1 + B_hat 2) / 3
theorem cellAvgBed_def (B_hat : Fin 3 → ℝ) :
    cellAvgBed B_hat = (B_hat 0 + B_hat 1 + B_hat 2) / 3 := by rfl
/-- Maximum vertex bottom elevation `max (B_hat 0) (max (B_hat 1) (B_hat 2))` on a cell. -/
def cellMaxBed (B_hat : Fin 3 → ℝ) : ℝ := max (B_hat 0) (max (B_hat 1) (B_hat 2))
theorem cellMaxBed_def (B_hat : Fin 3 → ℝ) :
    cellMaxBed B_hat = max (B_hat 0) (max (B_hat 1) (B_hat 2)) := by rfl

theorem le_cellMaxBed (B_hat : Fin 3 → ℝ) (k : Fin 3) : B_hat k ≤ cellMaxBed B_hat := by
  rw [cellMaxBed_def]; rcases eq_fin3_local k with rfl | rfl | rfl
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

theorem cellAvgBed_le_cellMaxBed (B_hat : Fin 3 → ℝ) : cellAvgBed B_hat ≤ cellMaxBed B_hat := by
  rw [cellAvgBed_def]
  linarith [le_cellMaxBed B_hat 0, le_cellMaxBed B_hat 1, le_cellMaxBed B_hat 2]

theorem piecewiseLinearBed_barycenter_eq_cellAvgBed (T : Affine.Triangle ℝ Vec2)
    (B_hat : Fin 3 → ℝ) : piecewiseLinearBed T B_hat (triBarycenter T) = cellAvgBed B_hat := by
  rw [piecewiseLinearBed_barycenter, cellAvgBed_def]; ring

theorem piecewiseLinearBed_le_cellMaxBed (T : Affine.Triangle ℝ Vec2) (B_hat : Fin 3 → ℝ)
    {x : Vec2} (hx : x ∈ T.closedInterior) :
    piecewiseLinearBed T B_hat x ≤ cellMaxBed B_hat := by
  have hb := (mem_closedInterior_iff_baryCoord_nonneg T x).mp hx
  have hsum := sum_baryCoord T x; rw [Fin.sum_univ_three] at hsum
  have hm0 := mul_le_mul_of_nonneg_left (le_cellMaxBed B_hat 0) (hb 0)
  have hm1 := mul_le_mul_of_nonneg_left (le_cellMaxBed B_hat 1) (hb 1)
  have hm2 := mul_le_mul_of_nonneg_left (le_cellMaxBed B_hat 2) (hb 2)
  rw [piecewiseLinearBed_apply, Fin.sum_univ_three]
  linarith [show (baryCoord T 0 x + baryCoord T 1 x + baryCoord T 2 x) * cellMaxBed B_hat =
    cellMaxBed B_hat by rw [hsum, one_mul]]

/-- Classifies a triangular cell as `dry`, `partiallyFlooded`, or `fullyFlooded` by comparing
`w_bar` against `cellAvgBed B_hat` and `cellMaxBed B_hat`. -/
noncomputable def classifyFloodState (w_bar : ℝ) (B_hat : Fin 3 → ℝ) : FloodState :=
  if w_bar ≤ cellAvgBed B_hat then FloodState.dry
  else if w_bar < cellMaxBed B_hat then FloodState.partiallyFlooded
  else FloodState.fullyFlooded
theorem classifyFloodState_def (w_bar : ℝ) (B_hat : Fin 3 → ℝ) :
    classifyFloodState w_bar B_hat = if w_bar ≤ cellAvgBed B_hat then FloodState.dry
      else if w_bar < cellMaxBed B_hat then FloodState.partiallyFlooded
      else FloodState.fullyFlooded := by rfl

@[simp, grind =] theorem classifyFloodState_eq_dry_iff (w_bar : ℝ) (B_hat : Fin 3 → ℝ) :
    classifyFloodState w_bar B_hat = FloodState.dry ↔ w_bar ≤ cellAvgBed B_hat := by
  rw [classifyFloodState_def]; split_ifs with h1 h2 <;> simp [h1]

@[simp, grind =] theorem classifyFloodState_eq_partiallyFlooded_iff (w_bar : ℝ)
    (B_hat : Fin 3 → ℝ) :
    classifyFloodState w_bar B_hat = FloodState.partiallyFlooded ↔
      cellAvgBed B_hat < w_bar ∧ w_bar < cellMaxBed B_hat := by
  rw [classifyFloodState_def]; split_ifs with h1 h2
  · simp [not_lt_of_ge h1]
  · simp [not_le.mp h1, h2]
  · simp [not_lt.mp h2]

@[simp, grind =] theorem classifyFloodState_eq_fullyFlooded_iff (w_bar : ℝ) (B_hat : Fin 3 → ℝ) :
    classifyFloodState w_bar B_hat = FloodState.fullyFlooded ↔
      cellAvgBed B_hat < w_bar ∧ cellMaxBed B_hat ≤ w_bar := by
  rw [classifyFloodState_def]; split_ifs with h1 h2
  · simp [not_lt_of_ge h1]
  · simp [not_le_of_gt h2]
  · simp [not_le.mp h1, not_lt.mp h2]

/-- Positivity-preserving piecewise linear water-surface reconstruction on cell `T`: returns
`piecewiseLinearBed` on dry cells, the two-piece `w_wet` / `piecewiseLinearBed` surface on partially
flooded cells, and the cell-centered linear reconstruction on fully flooded cells. -/
noncomputable def wetDryWaterSurface (T : Affine.Triangle ℝ Vec2) (B_hat : Fin 3 → ℝ)
    (w_bar wx wy : ℝ) (T_wet : Set Vec2) (w_wet : Vec2 → ℝ) (x : Vec2) : ℝ :=
  match classifyFloodState w_bar B_hat with
  | FloodState.dry => piecewiseLinearBed T B_hat x
  | FloodState.partiallyFlooded =>
      @ite ℝ (x ∈ T_wet) (Classical.propDecidable _) (w_wet x) (piecewiseLinearBed T B_hat x)
  | FloodState.fullyFlooded => pwLinearRecon w_bar wx wy (triBarycenter T) x
theorem wetDryWaterSurface_def (T : Affine.Triangle ℝ Vec2) (B_hat : Fin 3 → ℝ)
    (w_bar wx wy : ℝ) (T_wet : Set Vec2) (w_wet : Vec2 → ℝ) (x : Vec2) :
    wetDryWaterSurface T B_hat w_bar wx wy T_wet w_wet x =
      match classifyFloodState w_bar B_hat with
      | FloodState.dry => piecewiseLinearBed T B_hat x
      | FloodState.partiallyFlooded =>
          @ite ℝ (x ∈ T_wet) (Classical.propDecidable _) (w_wet x) (piecewiseLinearBed T B_hat x)
      | FloodState.fullyFlooded => pwLinearRecon w_bar wx wy (triBarycenter T) x := by rfl

/-- Pointwise nonnegativity of reconstructed water depth `wetDryWaterSurface - piecewiseLinearBed`
under the wet-part and limited-slope positivity guards. -/
theorem piecewiseLinearBed_le_wetDryWaterSurface (T : Affine.Triangle ℝ Vec2) (B_hat : Fin 3 → ℝ)
    (w_bar wx wy : ℝ) (T_wet : Set Vec2) (w_wet : Vec2 → ℝ) (x : Vec2)
    (hwet : x ∈ T_wet → piecewiseLinearBed T B_hat x ≤ w_wet x)
    (hfull : cellMaxBed B_hat ≤ w_bar →
      piecewiseLinearBed T B_hat x ≤ pwLinearRecon w_bar wx wy (triBarycenter T) x) :
    piecewiseLinearBed T B_hat x ≤ wetDryWaterSurface T B_hat w_bar wx wy T_wet w_wet x := by
  classical
  rw [wetDryWaterSurface_def]; cases hst : classifyFloodState w_bar B_hat with
  | dry => exact le_rfl
  | partiallyFlooded =>
      dsimp only; split_ifs with hx
      · exact hwet hx
      · exact le_rfl
  | fullyFlooded => exact hfull ((classifyFloodState_eq_fullyFlooded_iff w_bar B_hat).mp hst).2

/-- With zero limited slopes, `wetDryWaterSurface` dominates `piecewiseLinearBed` throughout
`T.closedInterior` under the wet-region guard alone. -/
theorem piecewiseLinearBed_le_wetDryWaterSurface_zero_slopes (T : Affine.Triangle ℝ Vec2)
    (B_hat : Fin 3 → ℝ) (w_bar : ℝ) (T_wet : Set Vec2) (w_wet : Vec2 → ℝ) {x : Vec2}
    (hx : x ∈ T.closedInterior) (hwet : x ∈ T_wet → piecewiseLinearBed T B_hat x ≤ w_wet x) :
    piecewiseLinearBed T B_hat x ≤ wetDryWaterSurface T B_hat w_bar 0 0 T_wet w_wet x := by
  refine piecewiseLinearBed_le_wetDryWaterSurface T B_hat w_bar 0 0 T_wet w_wet x hwet fun hmax ↦ ?_
  rw [pwLinearRecon_zero_slopes]; exact (piecewiseLinearBed_le_cellMaxBed T B_hat hx).trans hmax

/-- Submerged lake-at-rest preservation: whenever `cellMaxBed B_hat ≤ w₀`, `wetDryWaterSurface`
with zero slopes identically reproduces the flat water elevation `w₀` everywhere in the plane. -/
theorem wetDryWaterSurface_lakeAtRest_submerged (T : Affine.Triangle ℝ Vec2) (B_hat : Fin 3 → ℝ)
    {w₀ : ℝ} (hw₀ : cellMaxBed B_hat ≤ w₀) (T_wet : Set Vec2) (w_wet : Vec2 → ℝ) (x : Vec2) :
    wetDryWaterSurface T B_hat w₀ 0 0 T_wet w_wet x = w₀ := by
  rw [wetDryWaterSurface_def]; cases hst : classifyFloodState w₀ B_hat with
  | dry =>
      have havg : w₀ ≤ cellAvgBed B_hat := (classifyFloodState_eq_dry_iff w₀ B_hat).mp hst
      rw [cellAvgBed_def] at havg
      have hb0 := le_cellMaxBed B_hat 0; have hb1 := le_cellMaxBed B_hat 1
      have hb2 := le_cellMaxBed B_hat 2
      have heq0 : B_hat 0 = w₀ := by linarith
      have heq1 : B_hat 1 = w₀ := by linarith
      have heq2 : B_hat 2 = w₀ := by linarith
      have hsum := sum_baryCoord T x; rw [Fin.sum_univ_three] at hsum
      rw [piecewiseLinearBed_apply, Fin.sum_univ_three, heq0, heq1, heq2]
      linear_combination w₀ * hsum
  | partiallyFlooded => linarith [((classifyFloodState_eq_partiallyFlooded_iff w₀ B_hat).mp hst).2]
  | fullyFlooded => exact pwLinearRecon_zero_slopes w₀ (triBarycenter T) x

/-- Shoreline lake-at-rest preservation: across dry, partially flooded, and fully flooded regimes
with wet region `{y | piecewiseLinearBed T B_hat y ≤ w₀}` and flat wet surface `w₀`,
`wetDryWaterSurface` reproduces `max w₀ (piecewiseLinearBed T B_hat x)` on `T.closedInterior`. -/
theorem wetDryWaterSurface_lakeAtRest_shoreline (T : Affine.Triangle ℝ Vec2) (B_hat : Fin 3 → ℝ)
    (w₀ w_bar : ℝ)
    (hdry : w_bar ≤ cellAvgBed B_hat → ∀ y ∈ T.closedInterior, w₀ ≤ piecewiseLinearBed T B_hat y)
    (hfull : cellMaxBed B_hat ≤ w_bar → w_bar = w₀) {x : Vec2} (hx : x ∈ T.closedInterior) :
    wetDryWaterSurface T B_hat w_bar 0 0 {y | piecewiseLinearBed T B_hat y ≤ w₀} (fun _ ↦ w₀) x =
      max w₀ (piecewiseLinearBed T B_hat x) := by
  classical
  rw [wetDryWaterSurface_def]; cases hst : classifyFloodState w_bar B_hat with
  | dry =>
      exact (max_eq_right (hdry ((classifyFloodState_eq_dry_iff w_bar B_hat).mp hst) x hx)).symm
  | partiallyFlooded =>
      dsimp only; split_ifs with hle
      · exact (max_eq_left hle).symm
      · exact (max_eq_right (not_le.mp hle).le).symm
  | fullyFlooded =>
      have hw : w_bar = w₀ := hfull ((classifyFloodState_eq_fullyFlooded_iff w_bar B_hat).mp hst).2
      have hbed : piecewiseLinearBed T B_hat x ≤ w₀ :=
        (piecewiseLinearBed_le_cellMaxBed T B_hat hx).trans
          (hw ▸ ((classifyFloodState_eq_fullyFlooded_iff w_bar B_hat).mp hst).2)
      rw [pwLinearRecon_zero_slopes, hw, max_eq_left hbed]

/-! ### 2. One-Sided Local Speeds of Propagation `(2.7)` -/

/-- Inward one-sided local speed of propagation `-min(λ_-(L), λ_-(R), 0)` across an edge. -/
noncomputable def oneSidedSpeedIn (g : ℝ) (n : Vec2) (h_L u_L v_L h_R u_R v_R : ℝ) : ℝ :=
  -min (min (sweNormalSpeedMinus g n h_L u_L v_L) (sweNormalSpeedMinus g n h_R u_R v_R)) 0
theorem oneSidedSpeedIn_def (g : ℝ) (n : Vec2) (h_L u_L v_L h_R u_R v_R : ℝ) :
    oneSidedSpeedIn g n h_L u_L v_L h_R u_R v_R =
      -min (min (sweNormalSpeedMinus g n h_L u_L v_L) (sweNormalSpeedMinus g n h_R u_R v_R)) 0 := by
  rfl

/-- Outward one-sided local speed of propagation `max(λ_+(L), λ_+(R), 0)` across an edge. -/
noncomputable def oneSidedSpeedOut (g : ℝ) (n : Vec2) (h_L u_L v_L h_R u_R v_R : ℝ) : ℝ :=
  max (max (sweNormalSpeedPlus g n h_L u_L v_L) (sweNormalSpeedPlus g n h_R u_R v_R)) 0
theorem oneSidedSpeedOut_def (g : ℝ) (n : Vec2) (h_L u_L v_L h_R u_R v_R : ℝ) :
    oneSidedSpeedOut g n h_L u_L v_L h_R u_R v_R =
      max (max (sweNormalSpeedPlus g n h_L u_L v_L) (sweNormalSpeedPlus g n h_R u_R v_R)) 0 := by
  rfl

theorem oneSidedSpeedIn_nonneg (g : ℝ) (n : Vec2) (h_L u_L v_L h_R u_R v_R : ℝ) :
    0 ≤ oneSidedSpeedIn g n h_L u_L v_L h_R u_R v_R := by
  rw [oneSidedSpeedIn_def, neg_nonneg]; exact min_le_right _ 0
theorem oneSidedSpeedOut_nonneg (g : ℝ) (n : Vec2) (h_L u_L v_L h_R u_R v_R : ℝ) :
    0 ≤ oneSidedSpeedOut g n h_L u_L v_L h_R u_R v_R := by
  rw [oneSidedSpeedOut_def]; exact le_max_right _ 0

@[simp, grind =] theorem oneSidedSpeedIn_neg_normal (g : ℝ) (n : Vec2)
    (h_L u_L v_L h_R u_R v_R : ℝ) :
    oneSidedSpeedIn g (-n) h_R u_R v_R h_L u_L v_L =
      oneSidedSpeedOut g n h_L u_L v_L h_R u_R v_R := by
  rw [oneSidedSpeedIn_def, oneSidedSpeedOut_def, sweNormalSpeedMinus_neg, sweNormalSpeedMinus_neg,
    min_neg_neg, ← neg_zero, min_neg_neg, neg_neg, neg_zero,
    max_comm (sweNormalSpeedPlus g n h_R u_R v_R)]

@[simp, grind =] theorem oneSidedSpeedOut_neg_normal (g : ℝ) (n : Vec2)
    (h_L u_L v_L h_R u_R v_R : ℝ) :
    oneSidedSpeedOut g (-n) h_R u_R v_R h_L u_L v_L =
      oneSidedSpeedIn g n h_L u_L v_L h_R u_R v_R := by
  simpa using (oneSidedSpeedIn_neg_normal g (-n) h_R u_R v_R h_L u_L v_L).symm

@[simp, grind =] theorem oneSidedSpeedIn_dry_rest (g : ℝ) (n : Vec2) :
    oneSidedSpeedIn g n 0 0 0 0 0 0 = 0 := by simp [oneSidedSpeedIn_def, sweNormalSpeedMinus_def]
@[simp, grind =] theorem oneSidedSpeedOut_dry_rest (g : ℝ) (n : Vec2) :
    oneSidedSpeedOut g n 0 0 0 0 0 0 = 0 := by simp [oneSidedSpeedOut_def, sweNormalSpeedPlus_def]

theorem sweNormalSpeedPlus_le_oneSidedSpeedOut_left (g : ℝ) (n : Vec2)
    (h_L u_L v_L h_R u_R v_R : ℝ) :
    sweNormalSpeedPlus g n h_L u_L v_L ≤ oneSidedSpeedOut g n h_L u_L v_L h_R u_R v_R := by
  rw [oneSidedSpeedOut_def]; exact (le_max_left _ _).trans (le_max_left _ _)
theorem sweNormalSpeedPlus_le_oneSidedSpeedOut_right (g : ℝ) (n : Vec2)
    (h_L u_L v_L h_R u_R v_R : ℝ) :
    sweNormalSpeedPlus g n h_R u_R v_R ≤ oneSidedSpeedOut g n h_L u_L v_L h_R u_R v_R := by
  rw [oneSidedSpeedOut_def]; exact (le_max_right _ _).trans (le_max_left _ _)
theorem neg_oneSidedSpeedIn_le_sweNormalSpeedMinus_left (g : ℝ) (n : Vec2)
    (h_L u_L v_L h_R u_R v_R : ℝ) :
    -oneSidedSpeedIn g n h_L u_L v_L h_R u_R v_R ≤ sweNormalSpeedMinus g n h_L u_L v_L := by
  rw [oneSidedSpeedIn_def, neg_neg]; exact (min_le_left _ _).trans (min_le_left _ _)
theorem neg_oneSidedSpeedIn_le_sweNormalSpeedMinus_right (g : ℝ) (n : Vec2)
    (h_L u_L v_L h_R u_R v_R : ℝ) :
    -oneSidedSpeedIn g n h_L u_L v_L h_R u_R v_R ≤ sweNormalSpeedMinus g n h_R u_R v_R := by
  rw [oneSidedSpeedIn_def, neg_neg]; exact (min_le_left _ _).trans (min_le_right _ _)

/-- Strict positivity of `a_in + a_out` whenever `0 < g` and (`0 < h_L` or `0 < h_R`). -/
theorem oneSidedSpeedIn_add_out_pos {g : ℝ} (n : Vec2) {h_L u_L v_L h_R u_R v_R : ℝ}
    (hg : 0 < g) (hwet : 0 < h_L ∨ 0 < h_R) :
    0 < oneSidedSpeedIn g n h_L u_L v_L h_R u_R v_R +
      oneSidedSpeedOut g n h_L u_L v_L h_R u_R v_R := by
  rcases hwet with hhL | hhR
  · obtain ⟨_, _⟩ := sweNormalSpeedMinus_lt_and_lt_sweNormalSpeedPlus n (u := u_L) (v := v_L) hg hhL
    linarith [neg_oneSidedSpeedIn_le_sweNormalSpeedMinus_left g n h_L u_L v_L h_R u_R v_R,
      sweNormalSpeedPlus_le_oneSidedSpeedOut_left g n h_L u_L v_L h_R u_R v_R]
  · obtain ⟨_, _⟩ := sweNormalSpeedMinus_lt_and_lt_sweNormalSpeedPlus n (u := u_R) (v := v_R) hg hhR
    linarith [neg_oneSidedSpeedIn_le_sweNormalSpeedMinus_right g n h_L u_L v_L h_R u_R v_R,
      sweNormalSpeedPlus_le_oneSidedSpeedOut_right g n h_L u_L v_L h_R u_R v_R]

/-! ### 3. Central-Upwind Numerical Flux `(2.3)` and Small-Speed Fallback -/

/-- Kurganov–Petrova central-upwind numerical flux across an edge of length `ℓ` and outer unit
normal `n` with midpoint bed elevation `B_M`, speeds `a_in`, `a_out`, and states `U_L`, `U_R`. -/
noncomputable def centralUpwindFlux (g B_M ℓ : ℝ) (n : Vec2) (a_in a_out : ℝ)
    (U_L U_R : StateVec) : StateVec :=
  (ℓ * n 0 / (a_in + a_out)) • (a_in • sweFluxF g B_M U_R + a_out • sweFluxF g B_M U_L) +
  (ℓ * n 1 / (a_in + a_out)) • (a_in • sweFluxG g B_M U_R + a_out • sweFluxG g B_M U_L) -
  (ℓ * (a_in * a_out / (a_in + a_out))) • (U_R - U_L)
theorem centralUpwindFlux_def (g B_M ℓ : ℝ) (n : Vec2) (a_in a_out : ℝ) (U_L U_R : StateVec) :
    centralUpwindFlux g B_M ℓ n a_in a_out U_L U_R =
      (ℓ * n 0 / (a_in + a_out)) • (a_in • sweFluxF g B_M U_R + a_out • sweFluxF g B_M U_L) +
      (ℓ * n 1 / (a_in + a_out)) • (a_in • sweFluxG g B_M U_R + a_out • sweFluxG g B_M U_L) -
      (ℓ * (a_in * a_out / (a_in + a_out))) • (U_R - U_L) := by rfl

theorem centralUpwindFlux_eq_normalFlux (g B_M ℓ : ℝ) (n : Vec2) (a_in a_out : ℝ)
    (U_L U_R : StateVec) :
    centralUpwindFlux g B_M ℓ n a_in a_out U_L U_R =
      (ℓ / (a_in + a_out)) • (a_in • sweNormalFlux g B_M n U_R +
        a_out • sweNormalFlux g B_M n U_L - (a_in * a_out) • (U_R - U_L)) := by
  ext i; simp only [centralUpwindFlux_def, sweNormalFlux_def, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]; ring

/-- Arithmetic-average numerical flux used when `a_in + a_out` falls below a threshold `σ`. -/
noncomputable def centralAvgFlux (g B_M ℓ : ℝ) (n : Vec2) (U_L U_R : StateVec) : StateVec :=
  (ℓ * n 0 / 2) • (sweFluxF g B_M U_R + sweFluxF g B_M U_L) +
  (ℓ * n 1 / 2) • (sweFluxG g B_M U_R + sweFluxG g B_M U_L)
theorem centralAvgFlux_def (g B_M ℓ : ℝ) (n : Vec2) (U_L U_R : StateVec) :
    centralAvgFlux g B_M ℓ n U_L U_R =
      (ℓ * n 0 / 2) • (sweFluxF g B_M U_R + sweFluxF g B_M U_L) +
      (ℓ * n 1 / 2) • (sweFluxG g B_M U_R + sweFluxG g B_M U_L) := by rfl

theorem centralAvgFlux_eq_normalFlux (g B_M ℓ : ℝ) (n : Vec2) (U_L U_R : StateVec) :
    centralAvgFlux g B_M ℓ n U_L U_R =
      (ℓ / 2) • (sweNormalFlux g B_M n U_R + sweNormalFlux g B_M n U_L) := by
  ext i; simp only [centralAvgFlux_def, sweNormalFlux_def, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]; ring

/-- Regularized central-upwind numerical flux switching to `centralAvgFlux` whenever
`a_in + a_out < σ`. -/
noncomputable def centralUpwindFluxSafe (g σ B_M ℓ : ℝ) (n : Vec2) (a_in a_out : ℝ)
    (U_L U_R : StateVec) : StateVec :=
  if a_in + a_out < σ then centralAvgFlux g B_M ℓ n U_L U_R
  else centralUpwindFlux g B_M ℓ n a_in a_out U_L U_R
theorem centralUpwindFluxSafe_def (g σ B_M ℓ : ℝ) (n : Vec2) (a_in a_out : ℝ)
    (U_L U_R : StateVec) :
    centralUpwindFluxSafe g σ B_M ℓ n a_in a_out U_L U_R =
      if a_in + a_out < σ then centralAvgFlux g B_M ℓ n U_L U_R
      else centralUpwindFlux g B_M ℓ n a_in a_out U_L U_R := by rfl

theorem centralUpwindFlux_consistent (g B_M ℓ : ℝ) (n : Vec2) {a_in a_out : ℝ}
    (ha : a_in + a_out ≠ 0) (U : StateVec) :
    centralUpwindFlux g B_M ℓ n a_in a_out U U = ℓ • sweNormalFlux g B_M n U := by
  rw [centralUpwindFlux_eq_normalFlux]; ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, sub_self,
    mul_zero, sub_zero]
  rw [show a_in * sweNormalFlux g B_M n U i + a_out * sweNormalFlux g B_M n U i =
      (a_in + a_out) * sweNormalFlux g B_M n U i by ring]; field_simp [ha]

theorem centralAvgFlux_consistent (g B_M ℓ : ℝ) (n : Vec2) (U : StateVec) :
    centralAvgFlux g B_M ℓ n U U = ℓ • sweNormalFlux g B_M n U := by
  rw [centralAvgFlux_eq_normalFlux]; ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem centralUpwindFluxSafe_consistent (g : ℝ) {σ : ℝ} (hσ : 0 < σ) (B_M ℓ : ℝ) (n : Vec2)
    (a_in a_out : ℝ) (U : StateVec) :
    centralUpwindFluxSafe g σ B_M ℓ n a_in a_out U U = ℓ • sweNormalFlux g B_M n U := by
  rw [centralUpwindFluxSafe_def]; split_ifs with hlt
  · exact centralAvgFlux_consistent g B_M ℓ n U
  · exact centralUpwindFlux_consistent g B_M ℓ n (by linarith) U

@[simp, grind =] theorem centralUpwindFlux_skewSymm (g B_M ℓ : ℝ) (n : Vec2) (a_in a_out : ℝ)
    (U_L U_R : StateVec) :
    centralUpwindFlux g B_M ℓ (-n) a_out a_in U_R U_L =
      -centralUpwindFlux g B_M ℓ n a_in a_out U_L U_R := by
  rw [centralUpwindFlux_eq_normalFlux, centralUpwindFlux_eq_normalFlux, sweNormalFlux_neg,
    sweNormalFlux_neg]; ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, add_comm a_out]
  ring

@[simp, grind =] theorem centralAvgFlux_skewSymm (g B_M ℓ : ℝ) (n : Vec2) (U_L U_R : StateVec) :
    centralAvgFlux g B_M ℓ (-n) U_R U_L = -centralAvgFlux g B_M ℓ n U_L U_R := by
  rw [centralAvgFlux_eq_normalFlux, centralAvgFlux_eq_normalFlux, sweNormalFlux_neg,
    sweNormalFlux_neg]; ext i
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring

@[simp, grind =] theorem centralUpwindFluxSafe_skewSymm (g σ B_M ℓ : ℝ) (n : Vec2)
    (a_in a_out : ℝ) (U_L U_R : StateVec) :
    centralUpwindFluxSafe g σ B_M ℓ (-n) a_out a_in U_R U_L =
      -centralUpwindFluxSafe g σ B_M ℓ n a_in a_out U_L U_R := by
  rw [centralUpwindFluxSafe_def, centralUpwindFluxSafe_def, add_comm a_out a_in]; split_ifs
  · exact centralAvgFlux_skewSymm g B_M ℓ n U_L U_R
  · exact centralUpwindFlux_skewSymm g B_M ℓ n a_in a_out U_L U_R

private lemma sweNormalFlux_lakeAtRest (g B_M : ℝ) (n : Vec2) (w_M : ℝ) :
    sweNormalFlux g B_M n ![w_M, 0, 0] =
      ![0, n 0 * (g / 2 * (w_M - B_M) ^ 2), n 1 * (g / 2 * (w_M - B_M) ^ 2)] := by
  rw [sweNormalFlux_def, sweFluxF_lakeAtRest, sweFluxG_lakeAtRest]; ext i; fin_cases i <;> simp

theorem centralUpwindFlux_lakeAtRest (g B_M ℓ : ℝ) (n : Vec2) {a_in a_out : ℝ}
    (ha : a_in + a_out ≠ 0) (w_M : ℝ) :
    centralUpwindFlux g B_M ℓ n a_in a_out ![w_M, 0, 0] ![w_M, 0, 0] =
      ![0, ℓ * n 0 * (g / 2 * (w_M - B_M) ^ 2), ℓ * n 1 * (g / 2 * (w_M - B_M) ^ 2)] := by
  rw [centralUpwindFlux_consistent g B_M ℓ n ha, sweNormalFlux_lakeAtRest]
  ext i; fin_cases i <;> simp [mul_assoc]

theorem centralUpwindFluxSafe_lakeAtRest (g : ℝ) {σ : ℝ} (hσ : 0 < σ) (B_M ℓ : ℝ) (n : Vec2)
    (a_in a_out w_M : ℝ) :
    centralUpwindFluxSafe g σ B_M ℓ n a_in a_out ![w_M, 0, 0] ![w_M, 0, 0] =
      ![0, ℓ * n 0 * (g / 2 * (w_M - B_M) ^ 2), ℓ * n 1 * (g / 2 * (w_M - B_M) ^ 2)] := by
  rw [centralUpwindFluxSafe_consistent g hσ B_M ℓ n a_in a_out, sweNormalFlux_lakeAtRest]
  ext i; fin_cases i <;> simp [mul_assoc]

/-- Exact discrete global conservation over any finite cell index set `ι` under an involutive
half-edge pairing carrying skew-symmetric fluxes. -/
theorem sum_skewSymm_edge_flux_eq_zero {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]
    (pair : ι × Fin 3 → ι × Fin 3) (hinv : Function.Involutive pair) (H : ι → Fin 3 → V)
    (hskew : ∀ j k, H (pair (j, k)).1 (pair (j, k)).2 = -H j k) :
    ∑ j : ι, ∑ k : Fin 3, H j k = 0 := by
  let perm := Function.Involutive.toPerm pair hinv
  rw [← Fintype.sum_prod_type']
  have hneg : (∑ p : ι × Fin 3, H p.1 p.2) = -∑ p : ι × Fin 3, H p.1 p.2 := by
    calc (∑ p : ι × Fin 3, H p.1 p.2)
        = ∑ p : ι × Fin 3, H (perm p).1 (perm p).2 :=
          (Equiv.sum_comp perm (fun p : ι × Fin 3 ↦ H p.1 p.2)).symm
      _ = ∑ p : ι × Fin 3, -H p.1 p.2 := Finset.sum_congr rfl fun ⟨j, k⟩ _ ↦ by
          simpa [perm] using hskew j k
      _ = -∑ p : ι × Fin 3, H p.1 p.2 := Finset.sum_neg_distrib (f := fun p : ι × Fin 3 ↦ H p.1 p.2)
  have htwo : (2 : ℝ) • ∑ p : ι × Fin 3, H p.1 p.2 = 0 := by
    rw [two_smul]; nth_rw 1 [hneg]; exact neg_add_cancel _
  simpa [smul_smul] using congrArg ((1 / 2 : ℝ) • ·) htwo

/-- Fundamental outward mass-flux upper bound `H_0 ≤ ℓ * a_out * h_L` for positivity
preservation. -/
theorem centralUpwindFlux_mass_le (g : ℝ) (n : Vec2) {h_L u_L v_L h_R u_R v_R B_M ℓ : ℝ}
    (hhL : 0 ≤ h_L) (hhR : 0 ≤ h_R) (hℓ : 0 ≤ ℓ)
    (ha : 0 < oneSidedSpeedIn g n h_L u_L v_L h_R u_R v_R +
      oneSidedSpeedOut g n h_L u_L v_L h_R u_R v_R) :
    centralUpwindFlux g B_M ℓ n
      (oneSidedSpeedIn g n h_L u_L v_L h_R u_R v_R)
      (oneSidedSpeedOut g n h_L u_L v_L h_R u_R v_R)
      (midpointConservativeState (h_L + B_M) u_L v_L B_M)
      (midpointConservativeState (h_R + B_M) u_R v_R B_M) 0 ≤
      ℓ * oneSidedSpeedOut g n h_L u_L v_L h_R u_R v_R * h_L := by
  set a_in := oneSidedSpeedIn g n h_L u_L v_L h_R u_R v_R
  set a_out := oneSidedSpeedOut g n h_L u_L v_L h_R u_R v_R
  have hain := oneSidedSpeedIn_nonneg g n h_L u_L v_L h_R u_R v_R
  have haout := oneSidedSpeedOut_nonneg g n h_L u_L v_L h_R u_R v_R
  have hunL : n 0 * u_L + n 1 * v_L ≤ a_out := by
    have hp := sweNormalSpeedPlus_le_oneSidedSpeedOut_left g n h_L u_L v_L h_R u_R v_R
    rw [sweNormalSpeedPlus_def] at hp; linarith [Real.sqrt_nonneg (g * h_L)]
  have hunR : n 0 * u_R + n 1 * v_R ≤ a_out := by
    have hp := sweNormalSpeedPlus_le_oneSidedSpeedOut_right g n h_L u_L v_L h_R u_R v_R
    rw [sweNormalSpeedPlus_def] at hp; linarith [Real.sqrt_nonneg (g * h_R)]
  rw [centralUpwindFlux_eq_normalFlux]
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, sweNormalFlux_zero,
    midpointConservativeState_zero, midpointConservativeState_one, midpointConservativeState_two,
    add_sub_cancel_right, add_sub_add_right_eq_sub]
  rw [div_mul_eq_mul_div, div_le_iff₀ ha]
  have h1 : a_in * h_R * (n 0 * u_R + n 1 * v_R - a_out) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hain hhR) (by linarith)
  have h2 : a_out * h_L * (n 0 * u_L + n 1 * v_L + a_in) ≤ a_out * h_L * (a_in + a_out) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg haout hhL)
  have hbr : a_in * (n 0 * (h_R * u_R) + n 1 * (h_R * v_R)) +
      a_out * (n 0 * (h_L * u_L) + n 1 * (h_L * v_L)) - a_in * a_out * (h_R - h_L) ≤
      a_out * h_L * (a_in + a_out) := by linarith
  calc ℓ * (a_in * (n 0 * (h_R * u_R) + n 1 * (h_R * v_R)) +
        a_out * (n 0 * (h_L * u_L) + n 1 * (h_L * v_L)) - a_in * a_out * (h_R - h_L))
      ≤ ℓ * (a_out * h_L * (a_in + a_out)) := mul_le_mul_of_nonneg_left hbr hℓ
    _ = ℓ * a_out * h_L * (a_in + a_out) := by ring

/-! ### 4. CFL Condition `(2.8)`, Draining Time Step `(2.9)`, Erratum 1, and Positivity -/

/-- Strict cell-level CFL condition `dt < (1 / 6) * (r_k / max(a_in k, a_out k))`. -/
def SatisfiesCellCFL (dt : ℝ) (T : Affine.Triangle ℝ Vec2) (a_in a_out : Fin 3 → ℝ) : Prop :=
  ∀ k : Fin 3, 0 < max (a_in k) (a_out k) →
    dt < (1 / 6 : ℝ) * (triAltitude T k / max (a_in k) (a_out k))
theorem satisfiesCellCFL_def (dt : ℝ) (T : Affine.Triangle ℝ Vec2) (a_in a_out : Fin 3 → ℝ) :
    SatisfiesCellCFL dt T a_in a_out = (∀ k : Fin 3, 0 < max (a_in k) (a_out k) →
      dt < (1 / 6 : ℝ) * (triAltitude T k / max (a_in k) (a_out k))) := by rfl
@[simp, grind =] theorem satisfiesCellCFL_iff (dt : ℝ) (T : Affine.Triangle ℝ Vec2)
    (a_in a_out : Fin 3 → ℝ) :
    SatisfiesCellCFL dt T a_in a_out ↔ ∀ k : Fin 3, 0 < max (a_in k) (a_out k) →
      dt < (1 / 6 : ℝ) * (triAltitude T k / max (a_in k) (a_out k)) := by exact Iff.rfl

theorem six_mul_dt_mul_max_le_triAltitude {dt : ℝ} {T : Affine.Triangle ℝ Vec2}
    {a_in a_out : Fin 3 → ℝ} (hcfl : SatisfiesCellCFL dt T a_in a_out)
    (ha : ∀ k : Fin 3, 0 ≤ a_in k) (k : Fin 3) :
    6 * dt * max (a_in k) (a_out k) ≤ triAltitude T k := by
  rcases ((ha k).trans (le_max_left _ _)).eq_or_lt with hzero | hpos
  · rw [← hzero, mul_zero]; exact (triAltitude_pos T k).le
  · have hmul := mul_lt_mul_of_pos_right (hcfl k hpos) (mul_pos (by norm_num : (0 : ℝ) < 6) hpos)
    have hne : max (a_in k) (a_out k) ≠ 0 := hpos.ne'
    have hrhs : (1 / 6 : ℝ) * (triAltitude T k / max (a_in k) (a_out k)) *
        (6 * max (a_in k) (a_out k)) = triAltitude T k := by field_simp
    linarith

/-- Total outward mass-flux rate `∑ k, max 0 (H0 k)` across the three edges of a cell. -/
def cellOutflow (H0 : Fin 3 → ℝ) : ℝ := ∑ k : Fin 3, max 0 (H0 k)
theorem cellOutflow_def (H0 : Fin 3 → ℝ) : cellOutflow H0 = ∑ k : Fin 3, max 0 (H0 k) := by rfl
@[simp, grind =] theorem cellOutflow_zero : cellOutflow (fun _ ↦ 0) = 0 := by simp [cellOutflow_def]
theorem cellOutflow_nonneg (H0 : Fin 3 → ℝ) : 0 ≤ cellOutflow H0 :=
  Finset.sum_nonneg fun k _ ↦ le_max_left 0 (H0 k)

/-- Unclipped draining time-step quotient `|T| * h_bar / cellOutflow H0`. -/
noncomputable def drainingStepRatio (T : Affine.Triangle ℝ Vec2) (h_bar : ℝ)
    (H0 : Fin 3 → ℝ) : ℝ := triArea T * h_bar / cellOutflow H0
theorem drainingStepRatio_def (T : Affine.Triangle ℝ Vec2) (h_bar : ℝ) (H0 : Fin 3 → ℝ) :
    drainingStepRatio T h_bar H0 = triArea T * h_bar / cellOutflow H0 := by rfl

/-- Totalized and clipped cell draining time step: `0` on dry cells (`h_bar ≤ 0`), `dt` when
`cellOutflow H0 ≤ 0`, and `min dt (drainingStepRatio T h_bar H0)` when `0 < cellOutflow H0`. -/
noncomputable def drainingStep (dt : ℝ) (T : Affine.Triangle ℝ Vec2) (h_bar : ℝ)
    (H0 : Fin 3 → ℝ) : ℝ :=
  if h_bar ≤ 0 then 0 else if cellOutflow H0 ≤ 0 then dt else min dt (drainingStepRatio T h_bar H0)
theorem drainingStep_def (dt : ℝ) (T : Affine.Triangle ℝ Vec2) (h_bar : ℝ) (H0 : Fin 3 → ℝ) :
    drainingStep dt T h_bar H0 = if h_bar ≤ 0 then 0 else if cellOutflow H0 ≤ 0 then dt
      else min dt (drainingStepRatio T h_bar H0) := by rfl
theorem drainingStep_dry (dt : ℝ) (T : Affine.Triangle ℝ Vec2) {h_bar : ℝ} (hh : h_bar ≤ 0)
    (H0 : Fin 3 → ℝ) : drainingStep dt T h_bar H0 = 0 := by
  rw [drainingStep_def, ite_eq_left_iff.mpr fun h ↦ absurd hh h]
theorem drainingStep_nonneg {dt : ℝ} (hdt : 0 ≤ dt) (T : Affine.Triangle ℝ Vec2) (h_bar : ℝ)
    (H0 : Fin 3 → ℝ) : 0 ≤ drainingStep dt T h_bar H0 := by
  rw [drainingStep_def]; split_ifs with hh hout
  · exact le_rfl
  · exact hdt
  · exact le_min hdt (div_nonneg (mul_nonneg (triArea_nonneg T) (not_le.mp hh).le)
      (not_le.mp hout).le)
theorem drainingStep_le_dt {dt : ℝ} (hdt : 0 ≤ dt) (T : Affine.Triangle ℝ Vec2) (h_bar : ℝ)
    (H0 : Fin 3 → ℝ) : drainingStep dt T h_bar H0 ≤ dt := by
  rw [drainingStep_def]; split_ifs
  · exact hdt
  · exact le_rfl
  · exact min_le_left _ _

/-- Local edge draining time step switching between `min dt dt_drain_j` on outflow edges
(`0 < H0_jk`) and `min dt dt_drain_nb` on inflow/zero-flux edges (`H0_jk ≤ 0`). -/
noncomputable def edgeDrainingStep (dt dt_drain_j dt_drain_nb H0_jk : ℝ) : ℝ :=
  if 0 < H0_jk then min dt dt_drain_j else min dt dt_drain_nb
theorem edgeDrainingStep_def (dt dt_drain_j dt_drain_nb H0_jk : ℝ) :
    edgeDrainingStep dt dt_drain_j dt_drain_nb H0_jk =
      if 0 < H0_jk then min dt dt_drain_j else min dt dt_drain_nb := by rfl
theorem edgeDrainingStep_nonneg {dt d_j d_nb : ℝ} (hdt : 0 ≤ dt) (hdj : 0 ≤ d_j)
    (hdnb : 0 ≤ d_nb) (H0_jk : ℝ) : 0 ≤ edgeDrainingStep dt d_j d_nb H0_jk := by
  rw [edgeDrainingStep_def]; split_ifs
  · exact le_min hdt hdj
  · exact le_min hdt hdnb
theorem edgeDrainingStep_le_dt (dt d_j d_nb H0_jk : ℝ) :
    edgeDrainingStep dt d_j d_nb H0_jk ≤ dt := by
  rw [edgeDrainingStep_def]; split_ifs <;> exact min_le_left _ _

private noncomputable def unitRightTriangle : Affine.Triangle ℝ Vec2 where
  points := ![vec2 0 0, vec2 1 0, vec2 0 1]
  independent := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0,
      ← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin 3))]
    refine Fintype.linearIndependent_iff.mpr fun g hg j ↦ ?_
    have h0 := congrArg (fun u : Vec2 ↦ u 0) hg; have h1 := congrArg (fun u : Vec2 ↦ u 1) hg
    simp only [Fin.sum_univ_two, Function.comp_apply, finSuccAboveEquiv_apply, Fin.succAbove_zero,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply,
      PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      mat_cons_two_local, vec2_zero, vec2_one] at h0 h1
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith

/-- Counterexample for Erratum 1: on the unit right triangle `(0, 0), (1, 0), (0, 1)` with `g = 1`,
flat bed `B = 0`, uniform fully flooded state `(h, u, v) = (1, 1, 0)`, and `dt = 1 / 100`, the cell
is `fullyFlooded`, `SatisfiesCellCFL` holds, `0 < cellOutflow H0`, yet
`dt < drainingStepRatio T 1 H0` (`1 / 100 < 1 / 2`), refuting `drainingStepRatio = dt`. -/
theorem erratum1_drainingStepRatio_gt_dt_counterexample :
    ∃ (T : Affine.Triangle ℝ Vec2),
      let g : ℝ := 1; let dt : ℝ := 1 / 100
      let a_in : Fin 3 → ℝ := fun k ↦ oneSidedSpeedIn g (triOuterNormal T k) 1 1 0 1 1 0
      let a_out : Fin 3 → ℝ := fun k ↦ oneSidedSpeedOut g (triOuterNormal T k) 1 1 0 1 1 0
      let H0 : Fin 3 → ℝ := fun k ↦
        centralUpwindFlux g 0 (triEdgeLength T k) (triOuterNormal T k) (a_in k) (a_out k)
          (midpointConservativeState 1 1 0 0) (midpointConservativeState 1 1 0 0) 0
      classifyFloodState 1 (fun _ ↦ 0) = FloodState.fullyFlooded ∧
      SatisfiesCellCFL dt T a_in a_out ∧ 0 < cellOutflow H0 ∧
      dt < drainingStepRatio T 1 H0 ∧ drainingStepRatio T 1 H0 ≠ dt := by
  let T := unitRightTriangle; refine ⟨T, ?_⟩; dsimp only
  set a_in : Fin 3 → ℝ := fun k ↦ oneSidedSpeedIn 1 (triOuterNormal T k) 1 1 0 1 1 0
  set a_out : Fin 3 → ℝ := fun k ↦ oneSidedSpeedOut 1 (triOuterNormal T k) 1 1 0 1 1 0
  set H0 : Fin 3 → ℝ := fun k ↦ centralUpwindFlux 1 0 (triEdgeLength T k) (triOuterNormal T k)
    (a_in k) (a_out k) (midpointConservativeState 1 1 0 0) (midpointConservativeState 1 1 0 0) 0
  have hsgn_pos : triSignedArea2D T = 1 / 2 := by
    rw [triSignedArea2D_def]; dsimp only [T, unitRightTriangle]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mat_cons_two_local, vec2_zero, vec2_one]
    norm_num
  have harea : triArea T = 1 / 2 := by rw [triArea_def, hsgn_pos]; norm_num
  have horient : triOrientationSign T = 1 := by rw [triOrientationSign_def, hsgn_pos]; norm_num
  have hlen0_le : triEdgeLength T 0 ≤ 2 := by
    have hsq : triEdgeLength T 0 ^ 2 = 2 := by
      rw [triEdgeLength_def, norm_sq_eq_coord_sum]; dsimp only [T, unitRightTriangle]
      simp [triEdgeVec_apply, mat_cons_two_local]; norm_num
    nlinarith [triEdgeLength_pos T 0]
  have hlen1 : triEdgeLength T 1 = 1 := by
    have hsq : triEdgeLength T 1 ^ 2 = 1 := by
      rw [triEdgeLength_def, norm_sq_eq_coord_sum]; dsimp only [T, unitRightTriangle]
      simp [triEdgeVec_apply, mat_cons_two_local]
    nlinarith [triEdgeLength_pos T 1]
  have hlen2 : triEdgeLength T 2 = 1 := by
    have hsq : triEdgeLength T 2 ^ 2 = 1 := by
      rw [triEdgeLength_def, norm_sq_eq_coord_sum]; dsimp only [T, unitRightTriangle]
      simp [triEdgeVec_apply]
    nlinarith [triEdgeLength_pos T 2]
  have hmax_le2 : ∀ k : Fin 3, max (a_in k) (a_out k) ≤ 2 := fun k ↦ by
    have hn2 : (triOuterNormal T k 0) ^ 2 + (triOuterNormal T k 1) ^ 2 = 1 := by
      have h := norm_sq_eq_coord_sum (triOuterNormal T k)
      rw [norm_triOuterNormal, one_pow] at h; exact h.symm
    have hl : -1 ≤ triOuterNormal T k 0 := by nlinarith [sq_nonneg (triOuterNormal T k 1)]
    have hu : triOuterNormal T k 0 ≤ 1 := by nlinarith [sq_nonneg (triOuterNormal T k 1)]
    dsimp only [a_in, a_out]
    rw [oneSidedSpeedIn_def, oneSidedSpeedOut_def, sweNormalSpeedMinus_def, sweNormalSpeedPlus_def]
    simp only [mul_one, mul_zero, add_zero, Real.sqrt_one, min_self, max_self]
    have hmin_ge : -2 ≤ min (triOuterNormal T k 0 - 1) 0 := le_min (by linarith) (by norm_num)
    exact max_le (by linarith) (max_le (by linarith) (by norm_num))
  have halt_ge : ∀ k : Fin 3, 1 / 2 ≤ triAltitude T k := fun k ↦ by
    rw [triAltitude_def, harea]; rcases eq_fin3_local k with rfl | rfl | rfl
    · rw [le_div_iff₀ (triEdgeLength_pos T 0)]; linarith
    · rw [hlen1]; norm_num
    · rw [hlen2]; norm_num
  have hH0_val : ∀ k : Fin 3, H0 k = triEdgeVec T k 1 := fun k ↦ by
    have ha_pos : 0 < a_in k + a_out k := oneSidedSpeedIn_add_out_pos (triOuterNormal T k)
      (h_L := 1) (u_L := 1) (v_L := 0) (h_R := 1) (u_R := 1) (v_R := 0) one_pos (Or.inl one_pos)
    dsimp only [H0]
    rw [centralUpwindFlux_consistent 1 0 (triEdgeLength T k) (triOuterNormal T k) ha_pos.ne']
    simp only [Pi.smul_apply, smul_eq_mul, sweNormalFlux_zero, midpointConservativeState_one,
      midpointConservativeState_two, sub_zero, mul_one, mul_zero, add_zero, triOuterNormal_def,
      horient, PiLp.smul_apply, vec2_zero]
    have hlne := triEdgeLength_ne_zero T k; field_simp
  have houtflow : cellOutflow H0 = 1 := by
    simp_rw [cellOutflow_def, hH0_val, Fin.sum_univ_three]; dsimp only [T, unitRightTriangle]
    simp only [triEdgeVec_apply, edgeStartIdx_zero, edgeEndIdx_zero, edgeStartIdx_one,
      edgeEndIdx_one, edgeStartIdx_two, edgeEndIdx_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      mat_cons_two_local, vec2_one]; norm_num
  have hratio : drainingStepRatio T 1 H0 = 1 / 2 := by
    rw [drainingStepRatio_def, harea, houtflow]; norm_num
  refine ⟨?_, ?_, by rw [houtflow]; norm_num, by rw [hratio]; norm_num, by rw [hratio]; norm_num⟩
  · rw [classifyFloodState_eq_fullyFlooded_iff, cellAvgBed_def, cellMaxBed_def]; norm_num
  · intro k hpos
    have hdiv := div_le_div₀ (triAltitude_pos T k).le (halt_ge k) hpos (hmax_le2 k)
    linarith

private lemma dt_mul_max_flux_le_third_area (T : Affine.Triangle ℝ Vec2) {dt : ℝ} (hdt : 0 ≤ dt)
    {h_M a_in a_out H0 : Fin 3 → ℝ} (hhM : ∀ k : Fin 3, 0 ≤ h_M k)
    (hH0 : ∀ k : Fin 3, H0 k ≤ triEdgeLength T k * a_out k * h_M k)
    (hcfl : ∀ k : Fin 3, 6 * dt * max (a_in k) (a_out k) ≤ triAltitude T k) (k : Fin 3) :
    dt * max 0 (H0 k) ≤ (1 / 3 : ℝ) * triArea T * h_M k := by
  rw [mul_max_of_nonneg _ _ hdt, mul_zero]
  refine max_le (mul_nonneg (mul_nonneg (by norm_num) (triArea_nonneg T)) (hhM k)) ?_
  calc dt * H0 k
      ≤ dt * (triEdgeLength T k * a_out k * h_M k) := mul_le_mul_of_nonneg_left (hH0 k) hdt
    _ ≤ dt * (triEdgeLength T k * max (a_in k) (a_out k) * h_M k) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (triEdgeLength_pos T k).le) (hhM k)) hdt
    _ = (1 / 6 : ℝ) * triEdgeLength T k * h_M k * (6 * dt * max (a_in k) (a_out k)) := by ring
    _ ≤ (1 / 6 : ℝ) * triEdgeLength T k * h_M k * triAltitude T k :=
        mul_le_mul_of_nonneg_left (hcfl k)
          (mul_nonneg (mul_nonneg (by norm_num) (triEdgeLength_pos T k).le) (hhM k))
    _ = (1 / 3 : ℝ) * ((1 / 2 : ℝ) * triEdgeLength T k * triAltitude T k) * h_M k := by ring
    _ = (1 / 3 : ℝ) * triArea T * h_M k := by rw [← triArea_eq_half_edgeLength_mul_altitude]

/-- Sharp repair for Erratum 1: on any triangular cell `T` whose midpoint depths `h_M` average to
`h_bar`, if `H0 k ≤ ℓ_k * a_out k * h_M k`, `6 * dt * max (a_in k) (a_out k) ≤ triAltitude T k`,
and `0 < cellOutflow H0`, then `dt ≤ drainingStepRatio T h_bar H0`. -/
theorem dt_le_drainingStepRatio_of_cfl (T : Affine.Triangle ℝ Vec2) {dt h_bar : ℝ} (hdt : 0 ≤ dt)
    {h_M a_in a_out H0 : Fin 3 → ℝ} (hhM : ∀ k : Fin 3, 0 ≤ h_M k)
    (hh_bar : h_bar = (1 / 3 : ℝ) * ∑ k : Fin 3, h_M k)
    (hH0 : ∀ k : Fin 3, H0 k ≤ triEdgeLength T k * a_out k * h_M k)
    (hcfl : ∀ k : Fin 3, 6 * dt * max (a_in k) (a_out k) ≤ triAltitude T k)
    (hout : 0 < cellOutflow H0) :
    dt ≤ drainingStepRatio T h_bar H0 := by
  rw [drainingStepRatio_def, le_div_iff₀ hout]
  have hsum : ∑ k : Fin 3, dt * max 0 (H0 k) ≤ ∑ k : Fin 3, (1 / 3 : ℝ) * triArea T * h_M k :=
    Finset.sum_le_sum fun k _ ↦ dt_mul_max_flux_le_third_area T hdt hhM hH0 hcfl k
  rw [← Finset.mul_sum, ← cellOutflow_def] at hsum
  calc dt * cellOutflow H0
      ≤ ∑ k : Fin 3, (1 / 3 : ℝ) * triArea T * h_M k := hsum
    _ = triArea T * ((1 / 3 : ℝ) * ∑ k : Fin 3, h_M k) := by simp only [Fin.sum_univ_three]; ring
    _ = triArea T * h_bar := by rw [← hh_bar]

theorem min_dt_drainingStepRatio_eq_dt_of_cfl (T : Affine.Triangle ℝ Vec2) {dt h_bar : ℝ}
    (hdt : 0 ≤ dt) {h_M a_in a_out H0 : Fin 3 → ℝ} (hhM : ∀ k : Fin 3, 0 ≤ h_M k)
    (hh_bar : h_bar = (1 / 3 : ℝ) * ∑ k : Fin 3, h_M k)
    (hH0 : ∀ k : Fin 3, H0 k ≤ triEdgeLength T k * a_out k * h_M k)
    (hcfl : ∀ k : Fin 3, 6 * dt * max (a_in k) (a_out k) ≤ triAltitude T k)
    (hout : 0 < cellOutflow H0) :
    min dt (drainingStepRatio T h_bar H0) = dt :=
  min_eq_left (dt_le_drainingStepRatio_of_cfl T hdt hhM hh_bar hH0 hcfl hout)

theorem drainingStep_eq_dt_of_cfl (T : Affine.Triangle ℝ Vec2) {dt h_bar : ℝ} (hdt : 0 ≤ dt)
    (hh_pos : 0 < h_bar) {h_M a_in a_out H0 : Fin 3 → ℝ} (hhM : ∀ k : Fin 3, 0 ≤ h_M k)
    (hh_bar : h_bar = (1 / 3 : ℝ) * ∑ k : Fin 3, h_M k)
    (hH0 : ∀ k : Fin 3, H0 k ≤ triEdgeLength T k * a_out k * h_M k)
    (hcfl : ∀ k : Fin 3, 6 * dt * max (a_in k) (a_out k) ≤ triAltitude T k) :
    drainingStep dt T h_bar H0 = dt := by
  rw [drainingStep_def]; split_ifs with hdry hout
  · linarith
  · rfl
  · exact min_dt_drainingStepRatio_eq_dt_of_cfl T hdt hhM hh_bar hH0 hcfl (not_le.mp hout)

/-- Mass-conservation skew-symmetry of local edge draining time steps across a shared edge. -/
theorem edgeDrainingStep_mul_skewSymm (dt d_j d_k : ℝ) {H0_jk H0_kj : ℝ}
    (hH : H0_kj = -H0_jk) :
    edgeDrainingStep dt d_k d_j H0_kj * H0_kj =
      -(edgeDrainingStep dt d_j d_k H0_jk * H0_jk) := by
  rw [hH, edgeDrainingStep_def, edgeDrainingStep_def]; split_ifs with h1 h2 h2
  · linarith
  · ring
  · ring
  · have hz : H0_jk = 0 := by linarith
    simp [hz]

/-- Positivity preservation of the draining forward-Euler water-depth update on any triangle `T`. -/
theorem drainingEuler_depth_nonneg (T : Affine.Triangle ℝ Vec2) {h_bar dt : ℝ}
    (hh : 0 ≤ h_bar) (hdt : 0 ≤ dt) (d_nb H0 : Fin 3 → ℝ) (hd_nb : ∀ k : Fin 3, 0 ≤ d_nb k) :
    0 ≤ h_bar - (1 / triArea T) * ∑ k : Fin 3,
      edgeDrainingStep dt (drainingStep dt T h_bar H0) (d_nb k) (H0 k) * H0 k := by
  set d_j := drainingStep dt T h_bar H0
  have hterm : ∀ k : Fin 3,
      edgeDrainingStep dt d_j (d_nb k) (H0 k) * H0 k ≤ d_j * max 0 (H0 k) := fun k ↦ by
    rw [edgeDrainingStep_def]; split_ifs with hpos
    · rw [max_eq_right hpos.le]; exact mul_le_mul_of_nonneg_right (min_le_right dt d_j) hpos.le
    · rw [max_eq_left (not_lt.mp hpos), mul_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (le_min hdt (hd_nb k)) (not_lt.mp hpos)
  have hsum_le : ∑ k : Fin 3, edgeDrainingStep dt d_j (d_nb k) (H0 k) * H0 k ≤
      d_j * cellOutflow H0 := by
    calc ∑ k : Fin 3, edgeDrainingStep dt d_j (d_nb k) (H0 k) * H0 k
        ≤ ∑ k : Fin 3, d_j * max 0 (H0 k) := Finset.sum_le_sum fun k _ ↦ hterm k
      _ = d_j * cellOutflow H0 := by rw [← Finset.mul_sum, cellOutflow_def]
  have hd_prod : d_j * cellOutflow H0 ≤ triArea T * h_bar := by
    simp only [d_j, drainingStep_def]; split_ifs with hdry hout
    · rw [zero_mul]; exact mul_nonneg (triArea_nonneg T) hh
    · rw [le_antisymm hout (cellOutflow_nonneg H0), mul_zero]
      exact mul_nonneg (triArea_nonneg T) hh
    · have ho_pos : 0 < cellOutflow H0 := not_le.mp hout
      calc min dt (drainingStepRatio T h_bar H0) * cellOutflow H0
          ≤ drainingStepRatio T h_bar H0 * cellOutflow H0 :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) ho_pos.le
        _ = triArea T * h_bar := by rw [drainingStepRatio_def, div_mul_cancel₀ _ ho_pos.ne']
  have hA := triArea_pos T
  have hdiv : (1 / triArea T) *
      ∑ k : Fin 3, edgeDrainingStep dt d_j (d_nb k) (H0 k) * H0 k ≤ h_bar := by
    calc (1 / triArea T) * ∑ k : Fin 3, edgeDrainingStep dt d_j (d_nb k) (H0 k) * H0 k
        ≤ (1 / triArea T) * (triArea T * h_bar) :=
          mul_le_mul_of_nonneg_left (hsum_le.trans hd_prod) (one_div_nonneg.mpr hA.le)
      _ = h_bar := by field_simp [hA.ne']
  linarith

/-- Positivity preservation of the unclipped forward-Euler water-depth update under CFL. -/
theorem standardEuler_depth_nonneg_of_cfl (T : Affine.Triangle ℝ Vec2) {dt h_bar : ℝ}
    (hdt : 0 ≤ dt) {h_M a_in a_out H0 : Fin 3 → ℝ} (hhM : ∀ k : Fin 3, 0 ≤ h_M k)
    (hh_bar : h_bar = (1 / 3 : ℝ) * ∑ k : Fin 3, h_M k)
    (hH0 : ∀ k : Fin 3, H0 k ≤ triEdgeLength T k * a_out k * h_M k)
    (hcfl : ∀ k : Fin 3, 6 * dt * max (a_in k) (a_out k) ≤ triAltitude T k) :
    0 ≤ h_bar - (dt / triArea T) * ∑ k : Fin 3, H0 k := by
  have hterm : ∀ k : Fin 3, dt * H0 k ≤ (1 / 3 : ℝ) * triArea T * h_M k := fun k ↦
    (mul_le_mul_of_nonneg_left (le_max_right 0 (H0 k)) hdt).trans
      (dt_mul_max_flux_le_third_area T hdt hhM hH0 hcfl k)
  have hsum : dt * ∑ k : Fin 3, H0 k ≤ triArea T * h_bar := by
    calc dt * ∑ k : Fin 3, H0 k
        = ∑ k : Fin 3, dt * H0 k := Finset.mul_sum _ _ _
      _ ≤ ∑ k : Fin 3, (1 / 3 : ℝ) * triArea T * h_M k := Finset.sum_le_sum fun k _ ↦ hterm k
      _ = triArea T * ((1 / 3 : ℝ) * ∑ k : Fin 3, h_M k) := by simp only [Fin.sum_univ_three]; ring
      _ = triArea T * h_bar := by rw [← hh_bar]
  have hA := triArea_pos T
  have hdiv : (dt / triArea T) * ∑ k : Fin 3, H0 k ≤ h_bar := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hA]; linarith
  linarith

/-! ### 5. Well-Balanced Source Quadrature `(2.10)`–`(2.11)` and Lake-at-Rest Preservation -/

/-- Well-balanced cell-average `x`-momentum bed-slope source quadrature on triangle `T`. -/
noncomputable def wellBalancedSourceX (g dt : ℝ) (T : Affine.Triangle ℝ Vec2)
    (dt_jk w_M B_M w_V B_V wx_V : Fin 3 → ℝ) : ℝ :=
  (g / (2 * triArea T)) * ∑ k : Fin 3,
    triEdgeLength T k * triOuterNormal T k 0 * (dt_jk k / dt) * (w_M k - B_M k) ^ 2 -
  (g / 3) * ∑ κ : Fin 3, (w_V κ - B_V κ) * wx_V κ
theorem wellBalancedSourceX_def (g dt : ℝ) (T : Affine.Triangle ℝ Vec2)
    (dt_jk w_M B_M w_V B_V wx_V : Fin 3 → ℝ) :
    wellBalancedSourceX g dt T dt_jk w_M B_M w_V B_V wx_V =
      (g / (2 * triArea T)) * ∑ k : Fin 3,
        triEdgeLength T k * triOuterNormal T k 0 * (dt_jk k / dt) * (w_M k - B_M k) ^ 2 -
      (g / 3) * ∑ κ : Fin 3, (w_V κ - B_V κ) * wx_V κ := by rfl

/-- Well-balanced cell-average `y`-momentum bed-slope source quadrature on triangle `T`. -/
noncomputable def wellBalancedSourceY (g dt : ℝ) (T : Affine.Triangle ℝ Vec2)
    (dt_jk w_M B_M w_V B_V wy_V : Fin 3 → ℝ) : ℝ :=
  (g / (2 * triArea T)) * ∑ k : Fin 3,
    triEdgeLength T k * triOuterNormal T k 1 * (dt_jk k / dt) * (w_M k - B_M k) ^ 2 -
  (g / 3) * ∑ κ : Fin 3, (w_V κ - B_V κ) * wy_V κ
theorem wellBalancedSourceY_def (g dt : ℝ) (T : Affine.Triangle ℝ Vec2)
    (dt_jk w_M B_M w_V B_V wy_V : Fin 3 → ℝ) :
    wellBalancedSourceY g dt T dt_jk w_M B_M w_V B_V wy_V =
      (g / (2 * triArea T)) * ∑ k : Fin 3,
        triEdgeLength T k * triOuterNormal T k 1 * (dt_jk k / dt) * (w_M k - B_M k) ^ 2 -
      (g / 3) * ∑ κ : Fin 3, (w_V κ - B_V κ) * wy_V κ := by rfl

/-- Full three-component well-balanced cell-average source vector `(0, S_x, S_y)^T`. -/
noncomputable def wellBalancedSource (g dt : ℝ) (T : Affine.Triangle ℝ Vec2)
    (dt_jk w_M B_M w_V B_V wx_V wy_V : Fin 3 → ℝ) : StateVec :=
  ![0, wellBalancedSourceX g dt T dt_jk w_M B_M w_V B_V wx_V,
    wellBalancedSourceY g dt T dt_jk w_M B_M w_V B_V wy_V]
theorem wellBalancedSource_def (g dt : ℝ) (T : Affine.Triangle ℝ Vec2)
    (dt_jk w_M B_M w_V B_V wx_V wy_V : Fin 3 → ℝ) :
    wellBalancedSource g dt T dt_jk w_M B_M w_V B_V wx_V wy_V =
      ![0, wellBalancedSourceX g dt T dt_jk w_M B_M w_V B_V wx_V,
        wellBalancedSourceY g dt T dt_jk w_M B_M w_V B_V wy_V] := by rfl
@[simp, grind =] theorem wellBalancedSource_zero (g dt : ℝ) (T : Affine.Triangle ℝ Vec2)
    (dt_jk w_M B_M w_V B_V wx_V wy_V : Fin 3 → ℝ) :
    wellBalancedSource g dt T dt_jk w_M B_M w_V B_V wx_V wy_V 0 = 0 := by rfl
@[simp, grind =] theorem wellBalancedSource_one (g dt : ℝ) (T : Affine.Triangle ℝ Vec2)
    (dt_jk w_M B_M w_V B_V wx_V wy_V : Fin 3 → ℝ) :
    wellBalancedSource g dt T dt_jk w_M B_M w_V B_V wx_V wy_V 1 =
      wellBalancedSourceX g dt T dt_jk w_M B_M w_V B_V wx_V := by rfl
@[simp, grind =] theorem wellBalancedSource_two (g dt : ℝ) (T : Affine.Triangle ℝ Vec2)
    (dt_jk w_M B_M w_V B_V wx_V wy_V : Fin 3 → ℝ) :
    wellBalancedSource g dt T dt_jk w_M B_M w_V B_V wx_V wy_V 2 =
      wellBalancedSourceY g dt T dt_jk w_M B_M w_V B_V wy_V := by rfl

theorem wellBalancedSource_flatBed_lakeAtRest (g : ℝ) {dt : ℝ} (hdt : dt ≠ 0)
    (T : Affine.Triangle ℝ Vec2) (w₀ B₀ : ℝ) (w_V B_V : Fin 3 → ℝ) :
    wellBalancedSource g dt T (fun _ ↦ dt) (fun _ ↦ w₀) (fun _ ↦ B₀) w_V B_V
      (fun _ ↦ 0) (fun _ ↦ 0) = 0 := by
  have hn0 := congrArg (fun v : Vec2 ↦ v 0) (sum_triEdgeLength_smul_triOuterNormal T)
  have hn1 := congrArg (fun v : Vec2 ↦ v 1) (sum_triEdgeLength_smul_triOuterNormal T)
  simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
    smul_eq_mul] at hn0 hn1
  ext i; fin_cases i
  · rfl
  · simp only [Fin.mk_one, wellBalancedSource_one, wellBalancedSourceX_def, div_self hdt, mul_zero,
      Finset.sum_const_zero, sub_zero, Pi.zero_apply, Fin.sum_univ_three]
    linear_combination (g / (2 * triArea T)) * (w₀ - B₀) ^ 2 * hn0
  · simp only [Fin.reduceFinMk, wellBalancedSource_two, wellBalancedSourceY_def, div_self hdt,
      mul_zero, Finset.sum_const_zero, sub_zero, Pi.zero_apply, Fin.sum_univ_three]
    linear_combination (g / (2 * triArea T)) * (w₀ - B₀) ^ 2 * hn1

/-- Semi-discrete central-upwind ODE right-hand side `-(1 / |T|) • ∑ k, H k + S_bar`. -/
noncomputable def semidiscreteRHS (T : Affine.Triangle ℝ Vec2) (H : Fin 3 → StateVec)
    (S_bar : StateVec) : StateVec := -(1 / triArea T) • (∑ k : Fin 3, H k) + S_bar
theorem semidiscreteRHS_def (T : Affine.Triangle ℝ Vec2) (H : Fin 3 → StateVec)
    (S_bar : StateVec) :
    semidiscreteRHS T H S_bar = -(1 / triArea T) • (∑ k : Fin 3, H k) + S_bar := by rfl

/-- Draining forward-Euler cell-average update `U_bar - (1 / |T|) • ∑ k, dt_jk k • H k + dt • S_bar`
serving as the stage evolution operator of the central-upwind scheme. -/
noncomputable def drainingEulerUpdate (dt : ℝ) (T : Affine.Triangle ℝ Vec2) (U_bar : StateVec)
    (dt_jk : Fin 3 → ℝ) (H : Fin 3 → StateVec) (S_bar : StateVec) : StateVec :=
  U_bar - (1 / triArea T) • (∑ k : Fin 3, dt_jk k • H k) + dt • S_bar
theorem drainingEulerUpdate_def (dt : ℝ) (T : Affine.Triangle ℝ Vec2) (U_bar : StateVec)
    (dt_jk : Fin 3 → ℝ) (H : Fin 3 → StateVec) (S_bar : StateVec) :
    drainingEulerUpdate dt T U_bar dt_jk H S_bar =
      U_bar - (1 / triArea T) • (∑ k : Fin 3, dt_jk k • H k) + dt • S_bar := by rfl

/-- Exact lake-at-rest well-balancing for the draining forward-Euler increment across arbitrary edge
draining steps `dt_jk`. -/
theorem wellBalanced_drainingEuler_lakeAtRest (g : ℝ) {dt : ℝ} (hdt : 0 < dt)
    (T : Affine.Triangle ℝ Vec2) (dt_jk w_M B_M w_V B_V : Fin 3 → ℝ) (H : Fin 3 → StateVec)
    (hH : ∀ k : Fin 3, H k =
      ![0, triEdgeLength T k * triOuterNormal T k 0 * (g / 2 * (w_M k - B_M k) ^ 2),
        triEdgeLength T k * triOuterNormal T k 1 * (g / 2 * (w_M k - B_M k) ^ 2)]) :
    -(1 / triArea T) • (∑ k : Fin 3, dt_jk k • H k) +
      dt • wellBalancedSource g dt T dt_jk w_M B_M w_V B_V (fun _ ↦ 0) (fun _ ↦ 0) = 0 := by
  have hdt_ne : dt ≠ 0 := hdt.ne'; have hA_ne : triArea T ≠ 0 := triArea_ne_zero T
  ext i; fin_cases i
  · simp [Fin.sum_univ_three, hH]
  · simp only [Fin.mk_one, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      wellBalancedSource_one, wellBalancedSourceX_def, mul_zero, Finset.sum_const_zero, sub_zero,
      Fin.sum_univ_three, hH, Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp [hdt_ne, hA_ne]; ring
  · simp only [Fin.reduceFinMk, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      wellBalancedSource_two, wellBalancedSourceY_def, mul_zero, Finset.sum_const_zero, sub_zero,
      Fin.sum_univ_three, hH, mat_cons_two_local]
    field_simp [hdt_ne, hA_ne]; ring

/-- End-to-end draining forward-Euler lake-at-rest preservation wired directly to
`centralUpwindFluxSafe`. -/
theorem drainingEulerUpdate_lakeAtRest (g : ℝ) {σ dt : ℝ} (hσ : 0 < σ) (hdt : 0 < dt)
    (T : Affine.Triangle ℝ Vec2) (U_bar : StateVec)
    (dt_jk a_in a_out w_M B_M w_V B_V : Fin 3 → ℝ) :
    drainingEulerUpdate dt T U_bar dt_jk
      (fun k ↦ centralUpwindFluxSafe g σ (B_M k) (triEdgeLength T k) (triOuterNormal T k)
        (a_in k) (a_out k) ![w_M k, 0, 0] ![w_M k, 0, 0])
      (wellBalancedSource g dt T dt_jk w_M B_M w_V B_V (fun _ ↦ 0) (fun _ ↦ 0)) = U_bar := by
  have hbal := wellBalanced_drainingEuler_lakeAtRest g hdt T dt_jk w_M B_M w_V B_V
    (fun k ↦ centralUpwindFluxSafe g σ (B_M k) (triEdgeLength T k) (triOuterNormal T k)
      (a_in k) (a_out k) ![w_M k, 0, 0] ![w_M k, 0, 0])
    (fun k ↦ centralUpwindFluxSafe_lakeAtRest g hσ (B_M k) (triEdgeLength T k)
      (triOuterNormal T k) (a_in k) (a_out k) (w_M k))
  rw [neg_smul] at hbal; rw [drainingEulerUpdate_def, sub_eq_add_neg, add_assoc, hbal, add_zero]

/-- Exact lake-at-rest well-balancing of the semi-discrete central-upwind ODE right-hand side
(`dt_jk = fun _ ↦ dt`). -/
theorem wellBalanced_semidiscrete_lakeAtRest (g : ℝ) {dt : ℝ} (hdt : 0 < dt)
    (T : Affine.Triangle ℝ Vec2) (w_M B_M w_V B_V : Fin 3 → ℝ) (H : Fin 3 → StateVec)
    (hH : ∀ k : Fin 3, H k =
      ![0, triEdgeLength T k * triOuterNormal T k 0 * (g / 2 * (w_M k - B_M k) ^ 2),
        triEdgeLength T k * triOuterNormal T k 1 * (g / 2 * (w_M k - B_M k) ^ 2)]) :
    -(1 / triArea T) • (∑ k : Fin 3, H k) +
      wellBalancedSource g dt T (fun _ ↦ dt) w_M B_M w_V B_V (fun _ ↦ 0) (fun _ ↦ 0) = 0 := by
  have hbal := wellBalanced_drainingEuler_lakeAtRest g hdt T (fun _ ↦ dt) w_M B_M w_V B_V H hH
  rw [← Finset.smul_sum, smul_comm, ← smul_add] at hbal
  exact (smul_eq_zero.mp hbal).resolve_left hdt.ne'

end Papers.arxiv_2011_06143
