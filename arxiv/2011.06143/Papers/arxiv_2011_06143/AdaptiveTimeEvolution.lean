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

public import PaperLib.NumericalAnalysis.TimeIntegration.ExplicitHeun
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2011_06143.CentralUpwindScheme

import Mathlib.Tactic.Positivity

/-!
# Adaptive Time Evolution and Conservative Mesh Projection

Local time-stepping cell levels, CFL-preserving adaptive second-order strong stability preserving
Runge-Kutta (SSPRK2) time integration, inter-level linear time interpolation, and conservative
inter-mesh cell-average projection on unstructured triangular grids for the two-dimensional
Saint-Venant system, formalized from Sections 3.1–3.3 of Epshteyn and Nguyen (`arXiv:2011.06143v1`,
lines 761–1137) under standard Lean axioms.

## Main declarations
* `cellLevel`, `IsPositiveCellLevel`, `erratum3_positiveCellLevel_ne_zero`,
  `erratum3_coarsest_cell_gets_level_one`, `erratum3_mesh_level_zero_empty`,
  `cellLevel_le_iff_mul`, `cellLevel_le_iff`, `ratio_le_two_pow_cellLevel`, `cellLevel_minimal`,
  `cellLevel_eq_zero_iff`, `cellLevel_self`, `cellLevel_dyadic_pow`,
  `cellLevel_regularChild_dyadic`, `two_zpow_neg_cellLevel_mul_le`.
* `refTimeStep`, `speedRatioMu`, `localTimeStep`, `localTimeStep_pos`, `satisfiesCellCFL_of_le`,
  `localTimeStep_satisfiesCellCFL`, `localTimeStep_cellLevel_satisfiesCellCFL`,
  `localTimeStep_satisfiesCellCFL_mesh`, `sum_localTimeStep_eq_dt_of_le_one`,
  `erratum4_unclipped_localTimeStep_no_sync`, `erratum4_unclipped_localTimeStep_no_sync_evolved`,
  `clippedLocalTimeStep`, `clippedLocalTimeStep_le_localTimeStep`,
  `clippedLocalTimeStep_satisfiesCellCFL`, `clippedTimeGrid`, `clippedTimeGrid_le_end`,
  `clippedTimeGrid_mono`, `clippedTimeGrid_eq_end_of_le_one`, `clippedTimeGrid_sync_exists`.
* `adaptiveEulerStage`, `adaptiveEulerStage_eq_drainingEulerUpdate`,
  `adaptiveEulerStage_uniform_dt_jk`, `adaptiveSSPRK2Step`, `adaptiveSSPRK2Step_eq_heunStep`,
  `adaptiveSSPRK2Step_eq_heunTableau_explicitStep`,
  `adaptiveSSPRK2Step_uniform_eq_heunStep_semidiscreteRHS`, `adaptiveSSPRK2_isOrderTwo`,
  `norm_adaptiveSSPRK2Step_local_error_le`, `adaptiveSSPRK2Step_depth_nonneg`,
  `adaptiveSSPRK2Step_depth_nonneg_of_stages`, `adaptiveEulerStage_draining_depth_nonneg`,
  `adaptiveSSPRK2Step_draining_depth_nonneg`, `adaptiveSSPRK2Step_lakeAtRest`,
  `adaptiveSSPRK2Step_centralUpwind_lakeAtRest`, `timeInterpState`, `timeInterpState_left`,
  `timeInterpState_right`, `timeInterpState_depth_nonneg`, `timeInterpState_lakeAtRest`.
* `projectKeep`, `projectCoarsen`, `erratum2_coarsen_oldTime_violates_conservation`,
  `erratum2_coarsen_oldTime_violates_conservation_evolved`, `projectCoarsen_conserves`,
  `projectCoarsen_depth_nonneg`, `projectCoarsen_regularChild_depth_nonneg`, `projectCoarsen_const`,
  `projectCoarsen_regularChild_const`, `projectCoarsen_bisectChild_const`,
  `projectCoarsen_wetDryChild_const`, `projectRefineAffine`,
  `projectRefineAffine_eq_cellAvg_integral`, `projectRefineAffine_conserves_of_barycenter`,
  `projectRefineAffine_regularChild_conserves`, `projectRefineAffine_bisectChild_conserves`,
  `projectRefineAffine_wetDryChild_conserves`, `projectRefineAffine_zero_slope`,
  `projectRefineAffine_depth_nonneg_of_mem_closedInterior`.

## Source correspondence
* Section 3.1 (, lines 761–816) and Section 3.2 (, Cases 1–3,
  lines 979–1012): `projectKeep`, `projectCoarsen`, `projectCoarsen_conserves`,
  `projectRefineAffine`, `projectRefineAffine_eq_cellAvg_integral`,
  `projectRefineAffine_regularChild_conserves`, `projectRefineAffine_bisectChild_conserves`,
  `projectRefineAffine_wetDryChild_conserves`.
* Section 3.3, cell levels  `(3.1)`, global maximum wave speed
   `(3.2)`, reference time step  `(3.3)`, and local time
  step  `(3.4)` (`arXiv:2011.06143v1`, lines 1041–1095): `cellLevel`,
  `refTimeStep`, `speedRatioMu`, `localTimeStep`, `localTimeStep_satisfiesCellCFL`,
  `sum_localTimeStep_eq_dt_of_le_one`, `clippedLocalTimeStep`, `clippedTimeGrid`,
  `clippedTimeGrid_sync_exists`.
* Section 3.3, adaptive SSPRK2 stages –
  `(3.5a)`–`(3.5b)` and Remark 3.1 inter-level linear time interpolation (`arXiv:2011.06143v1`,
  lines 1096–1137): `adaptiveEulerStage`, `adaptiveSSPRK2Step`, `adaptiveSSPRK2Step_eq_heunStep`,
  `adaptiveSSPRK2_isOrderTwo`, `adaptiveSSPRK2Step_draining_depth_nonneg`,
  `adaptiveSSPRK2Step_centralUpwind_lakeAtRest`, `timeInterpState`.

## Formalization Notes
* **Erratum 2 (Section 3.2, Case 2, lines 998–1001, `arXiv:2011.06143v1`)**: After evolving the
  solution from $t^n$ to $\bar{\bm{U}}^{n+1}$ on $\mathcal{T}^{n,\mathcal{M}_n}$ (lines 979–982),
  Case 2 writes $\bar{U}_j^{n+1} = \frac{1}{|T_j^{n+1,\mathcal{M}_{n+1}}|} \sum_{s=1}^S
  \bar{U}_{j_s}^n |T_{j_s}^{n,\mathcal{M}_n}|$ with time superscript $n$ instead of $n+1$. Using
  pre-evolution values $\bar{U}_{j_s}^n$ violates conservation of the scheme-evolved solution under
  nonzero boundary inflow (`erratum2_coarsen_oldTime_violates_conservation_evolved`,
  `erratum2_coarsen_oldTime_violates_conservation`); evaluating `projectCoarsen` on
  $\bar{U}_{j_s}^{n+1}$ restores exact conservation (`projectCoarsen_conserves`).
* **Erratum 3 (Section 3.3, `(3.1)`, lines 1046–1051, `arXiv:2011.06143v1`)**: Line 1047 defines
  a cell's level $l$ as "the smallest positive integer" satisfying
  $2^l \ge \max_j(\min_k r_{jk}) / \min_k r_{jk}$, whereas lines 772, 1043, and 1058 index cell
  levels by $l = 0, 1, \dots, L$ and define the reference step $\Delta t \equiv \Delta t_0^{n,0}$
  on the coarsest level $l = 0$. Requiring $l > 0$ excludes $l = 0$ for every cell
  (`erratum3_positiveCellLevel_ne_zero`, `erratum3_mesh_level_zero_empty`) and places coarsest
  cells in level $l = 1$ (`erratum3_coarsest_cell_gets_level_one`). Defining `cellLevel` over
  `l : ℕ` assigns coarsest cells to $l = 0$ (`cellLevel_eq_zero_iff`) while maintaining the sharp
  dyadic bound (`cellLevel_le_iff`).
* **Erratum 4 (Section 3.3, `(3.4)`, lines 1079–1096, `arXiv:2011.06143v1`)**: Lines 1079–1086
  partition $[t^n, t^{n+1}] = [t^n, t^n + \Delta t]$ into $\mathcal{P}_l$ substeps of length
  $\Delta t_l^{n,p} = 2^{-l}\Delta t / \max(\mu_l^{n,p}, 1)$ with $t_l^{n,\mathcal{P}_l} =
  t^{n+1}$. While $\mathcal{P}_l = 2^l$ substeps sum to $\Delta t$ when $\mu_l^{n,p} \le 1$
  (`sum_localTimeStep_eq_dt_of_le_one`), an increase in wave speed ($\mu_l^{n,p} > 1$) prevents
  any integer number of unclipped steps `(3.4)` from summing to $\Delta t$
  (`erratum4_unclipped_localTimeStep_no_sync`, `erratum4_unclipped_localTimeStep_no_sync_evolved`).
  Clipping via `clippedLocalTimeStep` preserves CFL (`clippedLocalTimeStep_satisfiesCellCFL`) and
  synchronizes at $t^n + \Delta t$ in finitely many steps whenever $\mu_l^{n,p}$ is bounded above
  (`clippedTimeGrid_sync_exists`).
-/

public section

namespace Papers.arxiv_2011_06143

open FiniteElement.TaylorHood MeasureTheory

/-! ### 1. Dyadic Cell Levels `(3.1)` and Erratum 3 -/

/-- Nonnegative integer dyadic cell level `⌈log₂ ⌈r_max / r_j⌉₊⌉` assigning coarsest cells
(`r_max ≤ r_j`) to level `0` and finer cells to the smallest `l : ℕ` with `r_max / r_j ≤ 2 ^ l`. -/
noncomputable def cellLevel (r_max r_j : ℝ) : ℕ := Nat.clog 2 ⌈r_max / r_j⌉₊
theorem cellLevel_def (r_max r_j : ℝ) : cellLevel r_max r_j = Nat.clog 2 ⌈r_max / r_j⌉₊ := by rfl
@[simp, grind =] theorem cellLevel_zero_left (r_j : ℝ) : cellLevel 0 r_j = 0 := by
  simp [cellLevel_def]

/-- Literal "smallest positive integer" dyadic level predicate `0 < l ∧ r_max / r_j ≤ 2 ^ l`
minimal among positive integers `0 < k`. -/
def IsPositiveCellLevel (r_max r_j : ℝ) (l : ℕ) : Prop :=
  0 < l ∧ r_max / r_j ≤ (2 : ℝ) ^ l ∧ ∀ k : ℕ, 0 < k → r_max / r_j ≤ (2 : ℝ) ^ k → l ≤ k
theorem isPositiveCellLevel_def (r_max r_j : ℝ) (l : ℕ) :
    IsPositiveCellLevel r_max r_j l = (0 < l ∧ r_max / r_j ≤ (2 : ℝ) ^ l ∧
      ∀ k : ℕ, 0 < k → r_max / r_j ≤ (2 : ℝ) ^ k → l ≤ k) := by rfl
@[simp, grind =] theorem isPositiveCellLevel_iff (r_max r_j : ℝ) (l : ℕ) :
    IsPositiveCellLevel r_max r_j l ↔ 0 < l ∧ r_max / r_j ≤ (2 : ℝ) ^ l ∧
      ∀ k : ℕ, 0 < k → r_max / r_j ≤ (2 : ℝ) ^ k → l ≤ k := by exact Iff.rfl

/-- Under `IsPositiveCellLevel`, no cell can ever belong to level `0`. -/
theorem erratum3_positiveCellLevel_ne_zero {r_max r_j : ℝ} {l : ℕ}
    (hl : IsPositiveCellLevel r_max r_j l) : l ≠ 0 := hl.1.ne'

/-- Under `IsPositiveCellLevel`, even a coarsest cell achieving `r_j = r_max > 0` is assigned to
level `1` rather than level `0`. -/
theorem erratum3_coarsest_cell_gets_level_one {r_max : ℝ} (hr : 0 < r_max) :
    IsPositiveCellLevel r_max r_max 1 := by
  rw [isPositiveCellLevel_iff, div_self hr.ne']; exact ⟨Nat.one_pos, by norm_num, fun _ hk _ ↦ hk⟩

/-- Mesh-level witness on genuine triangular cells: for any nonempty finite triangulation `mesh`
with global maximum minimum altitude `r_max`, `IsPositiveCellLevel` leaves level `0` empty and
forces every coarsest cell achieving `triMinAltitude (mesh j) = r_max` into level `1`. -/
theorem erratum3_mesh_level_zero_empty {ι : Type*} [Fintype ι] [Nonempty ι]
    (mesh : ι → Affine.Triangle ℝ Vec2) :
    let r_max := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ triMinAltitude (mesh i))
    (∀ j : ι, ¬ IsPositiveCellLevel r_max (triMinAltitude (mesh j)) 0) ∧
    ∃ j₀ : ι, triMinAltitude (mesh j₀) = r_max ∧
      IsPositiveCellLevel r_max (triMinAltitude (mesh j₀)) 1 := by
  dsimp only
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i ↦ triMinAltitude (mesh i))
  refine ⟨fun _ hj ↦ erratum3_positiveCellLevel_ne_zero hj rfl, j₀, hj₀.symm, ?_⟩
  rw [hj₀]
  exact erratum3_coarsest_cell_gets_level_one (triMinAltitude_pos (mesh j₀))

/-- Division-free Galois characterization of `cellLevel` for positive cell altitude `0 < r_j`. -/
theorem cellLevel_le_iff_mul {r_max r_j : ℝ} (hr_j : 0 < r_j) (l : ℕ) :
    cellLevel r_max r_j ≤ l ↔ r_max ≤ (2 : ℝ) ^ l * r_j := by
  rw [cellLevel_def, Nat.clog_le_iff_le_pow one_lt_two, Nat.ceil_le, Nat.cast_pow, Nat.cast_ofNat,
    div_le_iff₀ hr_j]

/-- Sharp repaired Galois characterization: for `0 < r_j`, `cellLevel ≤ l ↔ r_max / r_j ≤ 2 ^ l`. -/
theorem cellLevel_le_iff {r_max r_j : ℝ} (hr_j : 0 < r_j) (l : ℕ) :
    cellLevel r_max r_j ≤ l ↔ r_max / r_j ≤ (2 : ℝ) ^ l := by
  rw [cellLevel_le_iff_mul hr_j, div_le_iff₀ hr_j]

/-- Dyadic upper bound `r_max / r_j ≤ 2 ^ (cellLevel r_max r_j)` for `0 < r_j`. -/
theorem ratio_le_two_pow_cellLevel {r_max r_j : ℝ} (hr_j : 0 < r_j) :
    r_max / r_j ≤ (2 : ℝ) ^ cellLevel r_max r_j := (cellLevel_le_iff hr_j _).mp le_rfl

/-- Minimality of `cellLevel r_max r_j` among all `k : ℕ` satisfying `r_max / r_j ≤ 2 ^ k`. -/
theorem cellLevel_minimal {r_max r_j : ℝ} (hr_j : 0 < r_j) {k : ℕ}
    (hk : r_max / r_j ≤ (2 : ℝ) ^ k) : cellLevel r_max r_j ≤ k := (cellLevel_le_iff hr_j k).mpr hk

/-- Coarsest-level characterization: for `0 < r_j`, `cellLevel r_max r_j = 0` iff `r_max ≤ r_j`. -/
theorem cellLevel_eq_zero_iff {r_max r_j : ℝ} (hr_j : 0 < r_j) :
    cellLevel r_max r_j = 0 ↔ r_max ≤ r_j := by
  rw [← Nat.le_zero, cellLevel_le_iff_mul hr_j, pow_zero, one_mul]
theorem cellLevel_self {r_max : ℝ} (hr : 0 < r_max) : cellLevel r_max r_max = 0 :=
  (cellLevel_eq_zero_iff hr).mpr le_rfl

/-- Exact level identification on dyadic altitudes `r_max / 2 ^ m` (`0 < r_max`). -/
theorem cellLevel_dyadic_pow {r_max : ℝ} (hr : 0 < r_max) (m : ℕ) :
    cellLevel r_max (r_max / (2 : ℝ) ^ m) = m := by
  have hr_j : 0 < r_max / (2 : ℝ) ^ m := div_pos hr (by positivity)
  refine le_antisymm (by rw [cellLevel_le_iff_mul hr_j, mul_div_cancel₀ _ (by positivity)]) ?_
  cases m with
  | zero => exact Nat.zero_le _
  | succ k =>
    refine Nat.lt_iff_add_one_le.mp (lt_of_not_ge fun hle ↦ ?_)
    have hmul := (cellLevel_le_iff_mul hr_j k).mp hle
    have hpow : (2 : ℝ) ^ k * (r_max / (2 : ℝ) ^ (k + 1)) = r_max / 2 := by
      rw [pow_succ]; field_simp
    rw [hpow] at hmul; linarith

/-- Regular 1-to-4 midpoint refinement increments the dyadic cell level from `m` to `m + 1`. -/
theorem cellLevel_regularChild_dyadic (T : Affine.Triangle ℝ Vec2) {r_max : ℝ} (hr : 0 < r_max)
    {m : ℕ} (hT : triMinAltitude T = r_max / (2 : ℝ) ^ m) (s : Fin 4) :
    cellLevel r_max (triMinAltitude (regularChild T s)) = m + 1 := by
  rw [triMinAltitude_regularChild, hT, div_div, ← pow_succ, cellLevel_dyadic_pow hr (m + 1)]

/-- Scaled altitude lower bound `2 ^ (-cellLevel r_max r_j) * r_max ≤ r_j` for `0 < r_j`. -/
theorem two_zpow_neg_cellLevel_mul_le {r_max r_j : ℝ} (hr_j : 0 < r_j) :
    (2 : ℝ) ^ (-(cellLevel r_max r_j : ℤ)) * r_max ≤ r_j := by
  have hmul := (cellLevel_le_iff_mul hr_j (cellLevel r_max r_j)).mp le_rfl
  rw [zpow_neg, zpow_natCast]
  calc ((2 : ℝ) ^ cellLevel r_max r_j)⁻¹ * r_max
      ≤ ((2 : ℝ) ^ cellLevel r_max r_j)⁻¹ * ((2 : ℝ) ^ cellLevel r_max r_j * r_j) :=
        mul_le_mul_of_nonneg_left hmul (by positivity)
    _ = r_j := inv_mul_cancel_left₀ (by positivity) r_j

/-! ### 2. Reference & Local Time Steps `(3.2)`–`(3.4)`, Local CFL, and Erratum 4 -/

/-- Reference macro-step `Δt = 0.9 * r_max / (6 * a_max)` on the coarsest cell level `l = 0`. -/
noncomputable def refTimeStep (r_max a_max : ℝ) : ℝ := (9 / 10 : ℝ) * r_max / (6 * a_max)
theorem refTimeStep_def (r_max a_max : ℝ) :
    refTimeStep r_max a_max = (9 / 10 : ℝ) * r_max / (6 * a_max) := by rfl
@[simp, grind =] theorem refTimeStep_zero_left (a_max : ℝ) : refTimeStep 0 a_max = 0 := by
  simp [refTimeStep_def]
theorem refTimeStep_pos {r_max a_max : ℝ} (hr : 0 < r_max) (ha : 0 < a_max) :
    0 < refTimeStep r_max a_max := by rw [refTimeStep_def]; positivity
theorem refTimeStep_nonneg {r_max a_max : ℝ} (hr : 0 ≤ r_max) (ha : 0 ≤ a_max) :
    0 ≤ refTimeStep r_max a_max := by rw [refTimeStep_def]; positivity

/-- Ratio `μ = a_level / a_max` comparing the current level wave-speed bound to `a_max`. -/
noncomputable def speedRatioMu (a_level a_max : ℝ) : ℝ := a_level / a_max
theorem speedRatioMu_def (a_level a_max : ℝ) : speedRatioMu a_level a_max = a_level / a_max := by
  rfl
@[simp, grind =] theorem speedRatioMu_zero_left (a_max : ℝ) : speedRatioMu 0 a_max = 0 := by
  simp [speedRatioMu_def]
theorem speedRatioMu_le_one_iff {a_level a_max : ℝ} (ha : 0 < a_max) :
    speedRatioMu a_level a_max ≤ 1 ↔ a_level ≤ a_max := by rw [speedRatioMu_def, div_le_one ha]

/-- Adaptive local time step `Δt_l = 2 ^ (-l) * Δt / max(μ, 1)` on cell level `l`. -/
noncomputable def localTimeStep (dt : ℝ) (l : ℕ) (μ : ℝ) : ℝ :=
  (2 : ℝ) ^ (-(l : ℤ)) * dt / max μ 1
theorem localTimeStep_def (dt : ℝ) (l : ℕ) (μ : ℝ) :
    localTimeStep dt l μ = (2 : ℝ) ^ (-(l : ℤ)) * dt / max μ 1 := by rfl
@[simp, grind =] theorem localTimeStep_zero_dt (l : ℕ) (μ : ℝ) : localTimeStep 0 l μ = 0 := by
  simp [localTimeStep_def]
theorem localTimeStep_level_zero_of_le_one (dt : ℝ) {μ : ℝ} (hμ : μ ≤ 1) :
    localTimeStep dt 0 μ = dt := by
  rw [localTimeStep_def, Nat.cast_zero, neg_zero, zpow_zero, one_mul, max_eq_right hμ, div_one]
theorem localTimeStep_pos {dt : ℝ} (hdt : 0 < dt) (l : ℕ) (μ : ℝ) :
    0 < localTimeStep dt l μ := by
  rw [localTimeStep_def]
  exact div_pos (mul_pos (zpow_pos two_pos _) hdt) (zero_lt_one.trans_le (le_max_right μ 1))
theorem localTimeStep_nonneg {dt : ℝ} (hdt : 0 ≤ dt) (l : ℕ) (μ : ℝ) :
    0 ≤ localTimeStep dt l μ := by
  rw [localTimeStep_def]
  exact div_nonneg (mul_nonneg (zpow_nonneg zero_le_two _) hdt)
    (zero_le_one.trans (le_max_right μ 1))
theorem satisfiesCellCFL_of_le {dt' dt : ℝ} (hle : dt' ≤ dt) {T : Affine.Triangle ℝ Vec2}
    {a_in a_out : Fin 3 → ℝ} (hcfl : SatisfiesCellCFL dt T a_in a_out) :
    SatisfiesCellCFL dt' T a_in a_out := by
  rw [satisfiesCellCFL_iff] at hcfl ⊢; exact fun k hk ↦ hle.trans_lt (hcfl k hk)

/-- Local CFL stability theorem: for any triangle `T` with altitude lower bound `0 < r_j ≤ r_jk`
assigned to dyadic level `cellLevel r_max r_j ≤ l` and local wave speeds bounded by `a_level` with
`0 < a_max`, `localTimeStep (refTimeStep r_max a_max) l (speedRatioMu a_level a_max)` strictly
satisfies `SatisfiesCellCFL` on `T`. -/
theorem localTimeStep_satisfiesCellCFL {r_max a_max r_j a_level : ℝ}
    (ha_max : 0 < a_max) (T : Affine.Triangle ℝ Vec2) (hr_j : 0 < r_j)
    (hr_alt : ∀ k : Fin 3, r_j ≤ triAltitude T k) {l : ℕ}
    (hl : cellLevel r_max r_j ≤ l) {a_in a_out : Fin 3 → ℝ}
    (ha_level : ∀ k : Fin 3, max (a_in k) (a_out k) ≤ a_level) :
    SatisfiesCellCFL (localTimeStep (refTimeStep r_max a_max) l (speedRatioMu a_level a_max))
      T a_in a_out := by
  rw [satisfiesCellCFL_iff]; intro k hk_pos
  set s := max (a_in k) (a_out k)
  have hs_le_max : s ≤ max a_level a_max := (ha_level k).trans (le_max_left _ _)
  have hden_eq : 6 * a_max * max (speedRatioMu a_level a_max) 1 = 6 * max a_level a_max := by
    rw [speedRatioMu_def, mul_assoc, mul_max_of_nonneg _ _ ha_max.le,
      mul_div_cancel₀ _ ha_max.ne', mul_one]
  have hdt_eq : localTimeStep (refTimeStep r_max a_max) l (speedRatioMu a_level a_max) =
      ((9 / 10 : ℝ) * ((2 : ℝ) ^ (-(l : ℤ)) * r_max)) / (6 * max a_level a_max) := by
    rw [localTimeStep_def, refTimeStep_def, ← hden_eq]; ring_nf
  rw [hdt_eq]
  have h6s_pos : 0 < 6 * s := by positivity
  have hden_pos : 0 < 6 * max a_level a_max := h6s_pos.trans_le (by linarith)
  have hrhs_pos : 0 < (1 / 6 : ℝ) * (triAltitude T k / s) :=
    mul_pos (by norm_num) (div_pos (triAltitude_pos T k) hk_pos)
  rcases le_or_gt r_max 0 with hrmax | hrmax
  · have hnum_np : (9 / 10 : ℝ) * ((2 : ℝ) ^ (-(l : ℤ)) * r_max) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by norm_num)
        (mul_nonpos_of_nonneg_of_nonpos (zpow_nonneg zero_le_two _) hrmax)
    exact (div_nonpos_of_nonpos_of_nonneg hnum_np hden_pos.le).trans_lt hrhs_pos
  · have hzpow_le : (2 : ℝ) ^ (-(l : ℤ)) ≤ (2 : ℝ) ^ (-(cellLevel r_max r_j : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) (Int.neg_le_neg (Nat.cast_le.mpr hl))
    have halt_bound : (2 : ℝ) ^ (-(l : ℤ)) * r_max ≤ triAltitude T k :=
      ((mul_le_mul_of_nonneg_right hzpow_le hrmax.le).trans
        (two_zpow_neg_cellLevel_mul_le hr_j)).trans (hr_alt k)
    have hnum_nn : 0 ≤ (9 / 10 : ℝ) * ((2 : ℝ) ^ (-(l : ℤ)) * r_max) :=
      mul_nonneg (by norm_num) (mul_nonneg (zpow_nonneg zero_le_two _) hrmax.le)
    have hnum_lt : (9 / 10 : ℝ) * ((2 : ℝ) ^ (-(l : ℤ)) * r_max) < triAltitude T k := by
      linarith [triAltitude_pos T k]
    calc ((9 / 10 : ℝ) * ((2 : ℝ) ^ (-(l : ℤ)) * r_max)) / (6 * max a_level a_max)
        ≤ ((9 / 10 : ℝ) * ((2 : ℝ) ^ (-(l : ℤ)) * r_max)) / (6 * s) :=
          div_le_div_of_nonneg_left hnum_nn h6s_pos (by linarith)
      _ < triAltitude T k / (6 * s) := div_lt_div_of_pos_right hnum_lt h6s_pos
      _ = (1 / 6 : ℝ) * (triAltitude T k / s) := by ring

/-- Specialization of `localTimeStep_satisfiesCellCFL` at `l = cellLevel r_max r_j`. -/
theorem localTimeStep_cellLevel_satisfiesCellCFL {r_max a_max r_j a_level : ℝ}
    (ha_max : 0 < a_max) (T : Affine.Triangle ℝ Vec2) (hr_j : 0 < r_j)
    (hr_alt : ∀ k : Fin 3, r_j ≤ triAltitude T k) {a_in a_out : Fin 3 → ℝ}
    (ha_level : ∀ k : Fin 3, max (a_in k) (a_out k) ≤ a_level) :
    SatisfiesCellCFL
      (localTimeStep (refTimeStep r_max a_max) (cellLevel r_max r_j) (speedRatioMu a_level a_max))
      T a_in a_out :=
  localTimeStep_satisfiesCellCFL ha_max T hr_j hr_alt le_rfl ha_level

/-- Mesh-wide local CFL theorem: on any finite nonempty triangulation `mesh`, every cell `j`
evolves under a strictly CFL-admissible local time step at `cellLevel r_max (triMinAltitude _)`. -/
theorem localTimeStep_satisfiesCellCFL_mesh {ι : Type*} [Fintype ι] [Nonempty ι]
    (mesh : ι → Affine.Triangle ℝ Vec2) {a_max a_level : ℝ} (ha_max : 0 < a_max)
    (a_in a_out : ι → Fin 3 → ℝ) (j : ι)
    (ha_level : ∀ k : Fin 3, max (a_in j k) (a_out j k) ≤ a_level) :
    let r_max := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ triMinAltitude (mesh i))
    let l := cellLevel r_max (triMinAltitude (mesh j))
    SatisfiesCellCFL (localTimeStep (refTimeStep r_max a_max) l (speedRatioMu a_level a_max))
      (mesh j) (a_in j) (a_out j) :=
  localTimeStep_cellLevel_satisfiesCellCFL ha_max (mesh j) (triMinAltitude_pos (mesh j))
    (triMinAltitude_le (mesh j)) ha_level

/-- Exact `2 ^ l`-substep synchronization when local wave speeds never exceed `a_max` (`μ ≤ 1`). -/
theorem sum_localTimeStep_eq_dt_of_le_one (dt : ℝ) (l : ℕ) {μ : ℕ → ℝ}
    (hμ : ∀ p < 2 ^ l, μ p ≤ 1) :
    ∑ p ∈ Finset.range (2 ^ l), localTimeStep dt l (μ p) = dt := by
  have hterm : ∀ p ∈ Finset.range (2 ^ l),
      localTimeStep dt l (μ p) = (2 : ℝ) ^ (-(l : ℤ)) * dt := fun p hp ↦ by
    rw [localTimeStep_def, max_eq_right (hμ p (Finset.mem_range.mp hp)), div_one]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat, zpow_neg, zpow_natCast, ← mul_assoc,
    mul_inv_cancel₀ (by positivity), one_mul]

/-- Counterexample for Erratum 4: for `0 < dt` and `μ 0 = 2`, `μ p = 1` (`p ≥ 1`), no integer
number `P : ℕ` of unclipped level-`1` substeps sums to `dt`. -/
theorem erratum4_unclipped_localTimeStep_no_sync {dt : ℝ} (hdt : 0 < dt) :
    let μ : ℕ → ℝ := fun p ↦ if p = 0 then (2 : ℝ) else 1
    ∀ P : ℕ, ∑ p ∈ Finset.range P, localTimeStep dt 1 (μ p) ≠ dt := by
  intro μ P
  have h0 : localTimeStep dt 1 (μ 0) = dt / 4 := by
    simp only [μ, ↓reduceIte, localTimeStep_def]; norm_num; ring
  have hpos_step : ∀ p : ℕ, p ≠ 0 → localTimeStep dt 1 (μ p) = dt / 2 := fun p hp ↦ by
    simp only [μ, hp, ↓reduceIte, localTimeStep_def]; norm_num; ring
  match P with
  | 0 => simp [hdt.ne]
  | 1 => rw [Finset.sum_range_one, h0]; linarith
  | 2 => rw [Finset.sum_range_succ, Finset.sum_range_one, h0, hpos_step 1 one_ne_zero]; linarith
  | Q + 3 =>
    have hge := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega : 3 ≤ Q + 3))
      (fun p _ _ ↦ localTimeStep_nonneg hdt.le 1 (μ p))
    have hsum3 : ∑ p ∈ Finset.range 3, localTimeStep dt 1 (μ p) = 5 * dt / 4 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, h0,
        hpos_step 1 one_ne_zero, hpos_step 2 (by decide)]; ring
    linarith

/-- Genuine wave-speed counterexample for Erratum 4 respecting `μ 0 ≤ 1` at `t^n`: with `g = 1`,
initial `(h, u) = (1, 0)` (`μ 0 = 1`), and substep `p = 1` `(h, u) = (1, 1)` (`μ 1 = 2`), no `P`
unclipped level-`1` substeps sum to `dt`. -/
theorem erratum4_unclipped_localTimeStep_no_sync_evolved {dt : ℝ} (hdt : 0 < dt) :
    let n : Vec2 := vec2 1 0
    let a_max : ℝ := oneSidedSpeedOut 1 n 1 0 0 1 0 0
    let a_sub1 : ℝ := oneSidedSpeedOut 1 n 1 1 0 1 1 0
    let μ : ℕ → ℝ := fun p ↦ if p = 1 then speedRatioMu a_sub1 a_max else speedRatioMu a_max a_max
    μ 0 ≤ 1 ∧ ∀ P : ℕ, ∑ p ∈ Finset.range P, localTimeStep dt 1 (μ p) ≠ dt := by
  dsimp only
  have hamax : oneSidedSpeedOut 1 (vec2 1 0) 1 0 0 1 0 0 = 1 := by
    rw [oneSidedSpeedOut_def, sweNormalSpeedPlus_def, vec2_zero, vec2_one]; norm_num
  have hasub1 : oneSidedSpeedOut 1 (vec2 1 0) 1 1 0 1 1 0 = 2 := by
    rw [oneSidedSpeedOut_def, sweNormalSpeedPlus_def, vec2_zero, vec2_one]; norm_num
  set μ : ℕ → ℝ := fun p ↦
    if p = 1 then speedRatioMu (oneSidedSpeedOut 1 (vec2 1 0) 1 1 0 1 1 0)
      (oneSidedSpeedOut 1 (vec2 1 0) 1 0 0 1 0 0)
    else speedRatioMu (oneSidedSpeedOut 1 (vec2 1 0) 1 0 0 1 0 0)
      (oneSidedSpeedOut 1 (vec2 1 0) 1 0 0 1 0 0)
  have hμ0 : μ 0 = 1 := by simp [μ, hamax, speedRatioMu_def]
  have hμ_ge2 : ∀ p : ℕ, p ≠ 1 → localTimeStep dt 1 (μ p) = dt / 2 := fun p hp ↦ by
    simp only [μ, hp, ↓reduceIte, hamax, speedRatioMu_def, localTimeStep_def]; norm_num; ring
  have hstep1 : localTimeStep dt 1 (μ 1) = dt / 4 := by
    simp only [μ, ↓reduceIte, hamax, hasub1, speedRatioMu_def, localTimeStep_def]; norm_num; ring
  refine ⟨by linarith, fun P ↦ ?_⟩
  match P with
  | 0 => simp [hdt.ne]
  | 1 => rw [Finset.sum_range_one, hμ_ge2 0 (by decide)]; linarith
  | 2 => rw [Finset.sum_range_succ, Finset.sum_range_one, hμ_ge2 0 (by decide), hstep1]; linarith
  | Q + 3 =>
    have hge := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega : 3 ≤ Q + 3))
      (fun p _ _ ↦ localTimeStep_nonneg hdt.le 1 (μ p))
    have hsum3 : ∑ p ∈ Finset.range 3, localTimeStep dt 1 (μ p) = 5 * dt / 4 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
        hμ_ge2 0 (by decide), hstep1, hμ_ge2 2 (by decide)]; ring
    linarith

/-- Synchronizing local time step `min(localTimeStep dt l μ, t_end - t_curr)` clipping the final
substep of level `l` cleanly to the macro-step endpoint `t_end`. -/
noncomputable def clippedLocalTimeStep (t_end t_curr dt : ℝ) (l : ℕ) (μ : ℝ) : ℝ :=
  min (localTimeStep dt l μ) (t_end - t_curr)
theorem clippedLocalTimeStep_def (t_end t_curr dt : ℝ) (l : ℕ) (μ : ℝ) :
    clippedLocalTimeStep t_end t_curr dt l μ = min (localTimeStep dt l μ) (t_end - t_curr) := by
  rfl
theorem clippedLocalTimeStep_le_localTimeStep (t_end t_curr dt : ℝ) (l : ℕ) (μ : ℝ) :
    clippedLocalTimeStep t_end t_curr dt l μ ≤ localTimeStep dt l μ := min_le_left _ _
theorem clippedLocalTimeStep_satisfiesCellCFL (t_end t_curr : ℝ) {r_max a_max r_j a_level : ℝ}
    (ha_max : 0 < a_max) (T : Affine.Triangle ℝ Vec2) (hr_j : 0 < r_j)
    (hr_alt : ∀ k : Fin 3, r_j ≤ triAltitude T k) {l : ℕ}
    (hl : cellLevel r_max r_j ≤ l) {a_in a_out : Fin 3 → ℝ}
    (ha_level : ∀ k : Fin 3, max (a_in k) (a_out k) ≤ a_level) :
    SatisfiesCellCFL
      (clippedLocalTimeStep t_end t_curr (refTimeStep r_max a_max) l (speedRatioMu a_level a_max))
      T a_in a_out :=
  satisfiesCellCFL_of_le (clippedLocalTimeStep_le_localTimeStep _ _ _ _ _)
    (localTimeStep_satisfiesCellCFL ha_max T hr_j hr_alt hl ha_level)

/-- Recursive substep time grid `t_l^{n,p}` advancing from `t_n` toward `t_n + dt` via
`clippedLocalTimeStep`. -/
noncomputable def clippedTimeGrid (t_n dt : ℝ) (l : ℕ) (μ : ℕ → ℝ) : ℕ → ℝ
  | 0 => t_n
  | p + 1 =>
      let t_p := clippedTimeGrid t_n dt l μ p
      t_p + clippedLocalTimeStep (t_n + dt) t_p dt l (μ p)
@[simp, grind =] theorem clippedTimeGrid_zero (t_n dt : ℝ) (l : ℕ) (μ : ℕ → ℝ) :
    clippedTimeGrid t_n dt l μ 0 = t_n := by rfl
@[simp, grind =] theorem clippedTimeGrid_succ (t_n dt : ℝ) (l : ℕ) (μ : ℕ → ℝ) (p : ℕ) :
    clippedTimeGrid t_n dt l μ (p + 1) = clippedTimeGrid t_n dt l μ p +
      clippedLocalTimeStep (t_n + dt) (clippedTimeGrid t_n dt l μ p) dt l (μ p) := by rfl
theorem clippedTimeGrid_le_end (t_n : ℝ) {dt : ℝ} (hdt : 0 ≤ dt) (l : ℕ) (μ : ℕ → ℝ) (p : ℕ) :
    clippedTimeGrid t_n dt l μ p ≤ t_n + dt := by
  cases p with
  | zero => simp [hdt]
  | succ q =>
    rw [clippedTimeGrid_succ, clippedLocalTimeStep_def]
    linarith [min_le_right (localTimeStep dt l (μ q)) (t_n + dt - clippedTimeGrid t_n dt l μ q)]
theorem clippedTimeGrid_mono (t_n : ℝ) {dt : ℝ} (hdt : 0 ≤ dt) (l : ℕ) (μ : ℕ → ℝ) :
    Monotone (clippedTimeGrid t_n dt l μ) := by
  refine monotone_nat_of_le_succ fun p ↦ ?_
  have hstep : 0 ≤ clippedLocalTimeStep (t_n + dt) (clippedTimeGrid t_n dt l μ p) dt l (μ p) :=
    le_min (localTimeStep_nonneg hdt l (μ p))
      (sub_nonneg.mpr (clippedTimeGrid_le_end t_n hdt l μ p))
  rw [clippedTimeGrid_succ]; linarith
theorem clippedTimeGrid_eq_end_of_le_one (t_n : ℝ) {dt : ℝ} (hdt : 0 ≤ dt) (l : ℕ) {μ : ℕ → ℝ}
    (hμ : ∀ p < 2 ^ l, μ p ≤ 1) : clippedTimeGrid t_n dt l μ (2 ^ l) = t_n + dt := by
  suffices hrec : ∀ k ≤ 2 ^ l,
      clippedTimeGrid t_n dt l μ k = t_n + (k : ℝ) * ((2 : ℝ) ^ (-(l : ℤ)) * dt) by
    rw [hrec (2 ^ l) le_rfl, Nat.cast_pow, Nat.cast_ofNat, zpow_neg, zpow_natCast, ← mul_assoc,
      mul_inv_cancel₀ (by positivity), one_mul]
  intro k hk; induction k with
  | zero => simp
  | succ m ih =>
    have hm_lt : m < 2 ^ l := Nat.lt_of_succ_le hk
    rw [clippedTimeGrid_succ, ih hm_lt.le, clippedLocalTimeStep_def, localTimeStep_def,
      max_eq_right (hμ m hm_lt), div_one]
    have hm1 : ((m : ℝ) + 1) ≤ (2 : ℝ) ^ l := by exact_mod_cast hk
    have hprod : ((m : ℝ) + 1) * ((2 : ℝ) ^ (-(l : ℤ)) * dt) ≤ dt := by
      rw [zpow_neg, zpow_natCast]
      calc ((m : ℝ) + 1) * (((2 : ℝ) ^ l)⁻¹ * dt)
          ≤ (2 : ℝ) ^ l * (((2 : ℝ) ^ l)⁻¹ * dt) :=
            mul_le_mul_of_nonneg_right hm1 (by positivity)
        _ = dt := mul_inv_cancel_left₀ (by positivity) dt
    rw [min_eq_left (by linarith), Nat.cast_succ]; ring

/-- Sharp repair for Erratum 4: whenever `0 < dt` and `μ p ≤ M` (`1 ≤ M`), `clippedTimeGrid`
achieves exact synchronization `t_n + dt` in finitely many substeps `P : ℕ`. -/
theorem clippedTimeGrid_sync_exists (t_n : ℝ) {dt M : ℝ} (hdt : 0 < dt) (hM : 1 ≤ M) (l : ℕ)
    {μ : ℕ → ℝ} (hμ : ∀ p : ℕ, μ p ≤ M) :
    ∃ P : ℕ, clippedTimeGrid t_n dt l μ P = t_n + dt := by
  let δ : ℝ := (2 : ℝ) ^ (-(l : ℤ)) * dt / M
  have hδ_pos : 0 < δ := div_pos (mul_pos (zpow_pos two_pos _) hdt) (zero_lt_one.trans_le hM)
  have hδ_le : ∀ p : ℕ, δ ≤ localTimeStep dt l (μ p) := fun p ↦ by
    rw [localTimeStep_def]
    exact div_le_div_of_nonneg_left (mul_nonneg (zpow_nonneg zero_le_two _) hdt.le)
      (zero_lt_one.trans_le (le_max_right (μ p) 1)) (max_le (hμ p) hM)
  let P : ℕ := ⌈dt / δ⌉₊ + 1
  refine ⟨P, le_antisymm (clippedTimeGrid_le_end t_n hdt.le l μ P) ?_⟩
  by_contra hlt_not
  have hlt : clippedTimeGrid t_n dt l μ P < t_n + dt := not_le.mp hlt_not
  have hgrow : ∀ k ≤ P, t_n + (k : ℝ) * δ ≤ clippedTimeGrid t_n dt l μ k := by
    intro k hk; induction k with
    | zero => simp
    | succ m ih =>
      have hsucc_lt : clippedTimeGrid t_n dt l μ (m + 1) < t_n + dt :=
        (clippedTimeGrid_mono t_n hdt.le l μ hk).trans_lt hlt
      have hmin : clippedLocalTimeStep (t_n + dt) (clippedTimeGrid t_n dt l μ m) dt l (μ m) =
          localTimeStep dt l (μ m) := by
        rw [clippedLocalTimeStep_def]
        rcases min_choice (localTimeStep dt l (μ m))
          (t_n + dt - clippedTimeGrid t_n dt l μ m) with h1 | h2
        · exact h1
        · exfalso; rw [clippedTimeGrid_succ, clippedLocalTimeStep_def, h2] at hsucc_lt; linarith
      rw [clippedTimeGrid_succ, hmin, Nat.cast_succ]
      linarith [ih (Nat.le_of_succ_le hk), hδ_le m]
  have hlt_P : dt / δ < (P : ℝ) := by
    dsimp only [P]; rw [Nat.cast_add, Nat.cast_one]; linarith [Nat.le_ceil (dt / δ)]
  linarith [hgrow P le_rfl, (div_lt_iff₀ hδ_pos).mp hlt_P]

/-! ### 3. Adaptive SSPRK2 `(3.5a)`–`(3.5b)`, Heun Bridge, and Time Interpolation -/

/-- Single adaptive draining forward-Euler stage `U - (1 / |T|) • ∑ k, dt_jk k • H k + dt_l • S`
on cell `T` with local level step `dt_l` and edge draining steps `dt_jk`. -/
noncomputable def adaptiveEulerStage (T : Affine.Triangle ℝ Vec2) (dt_l : ℝ) (dt_jk : Fin 3 → ℝ)
    (H : Fin 3 → StateVec) (S U : StateVec) : StateVec :=
  U - (1 / triArea T) • (∑ k : Fin 3, dt_jk k • H k) + dt_l • S
theorem adaptiveEulerStage_def (T : Affine.Triangle ℝ Vec2) (dt_l : ℝ) (dt_jk : Fin 3 → ℝ)
    (H : Fin 3 → StateVec) (S : StateVec) :
    adaptiveEulerStage T dt_l dt_jk H S =
      fun U ↦ U - (1 / triArea T) • (∑ k : Fin 3, dt_jk k • H k) + dt_l • S := by rfl
theorem adaptiveEulerStage_apply (T : Affine.Triangle ℝ Vec2) (dt_l : ℝ) (dt_jk : Fin 3 → ℝ)
    (H : Fin 3 → StateVec) (S U : StateVec) :
    adaptiveEulerStage T dt_l dt_jk H S U =
      U - (1 / triArea T) • (∑ k : Fin 3, dt_jk k • H k) + dt_l • S := by rfl
@[simp, grind =] theorem adaptiveEulerStage_zero_steps (T : Affine.Triangle ℝ Vec2)
    (H : Fin 3 → StateVec) (S U : StateVec) :
    adaptiveEulerStage T 0 (fun _ ↦ 0) H S U = U := by simp [adaptiveEulerStage_apply]

/-- Identification of `adaptiveEulerStage` with `drainingEulerUpdate`. -/
theorem adaptiveEulerStage_eq_drainingEulerUpdate (T : Affine.Triangle ℝ Vec2) (dt_l : ℝ)
    (dt_jk : Fin 3 → ℝ) (H : Fin 3 → StateVec) (S U : StateVec) :
    adaptiveEulerStage T dt_l dt_jk H S U = drainingEulerUpdate dt_l T U dt_jk H S := by
  rw [adaptiveEulerStage_apply, drainingEulerUpdate_def]

/-- When `dt_jk = dt_l`, `adaptiveEulerStage` reduces to forward Euler of `semidiscreteRHS`. -/
theorem adaptiveEulerStage_uniform_dt_jk (T : Affine.Triangle ℝ Vec2) (dt_l : ℝ)
    (H : Fin 3 → StateVec) (S U : StateVec) :
    adaptiveEulerStage T dt_l (fun _ ↦ dt_l) H S U = U + dt_l • semidiscreteRHS T H S := by
  rw [adaptiveEulerStage_apply, semidiscreteRHS_def, ← Finset.smul_sum]
  ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Two-stage strong stability preserving Runge-Kutta step `(1 / 2) • U + (1 / 2) • R₂ (R₁ U)`. -/
noncomputable def adaptiveSSPRK2Step (R₁ R₂ : StateVec → StateVec) (U : StateVec) : StateVec :=
  (1 / 2 : ℝ) • U + (1 / 2 : ℝ) • R₂ (R₁ U)
theorem adaptiveSSPRK2Step_def (R₁ R₂ : StateVec → StateVec) :
    adaptiveSSPRK2Step R₁ R₂ = fun U ↦ (1 / 2 : ℝ) • U + (1 / 2 : ℝ) • R₂ (R₁ U) := by rfl
theorem adaptiveSSPRK2Step_apply (R₁ R₂ : StateVec → StateVec) (U : StateVec) :
    adaptiveSSPRK2Step R₁ R₂ U = (1 / 2 : ℝ) • U + (1 / 2 : ℝ) • R₂ (R₁ U) := by rfl
@[simp, grind =] theorem adaptiveSSPRK2Step_id (U : StateVec) :
    adaptiveSSPRK2Step id id U = U := by
  ext i; simp only [adaptiveSSPRK2Step_apply, id_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Canonical equivalence between `adaptiveSSPRK2Step` with forward-Euler stages `V + dt • L V` and
`heunStep L dt` from `PaperLib.NumericalAnalysis.TimeIntegration.ExplicitHeun`. -/
theorem adaptiveSSPRK2Step_eq_heunStep (L : StateVec → StateVec) (dt : ℝ) (U : StateVec) :
    adaptiveSSPRK2Step (fun V ↦ V + dt • L V) (fun V ↦ V + dt • L V) U = heunStep L dt U := by
  ext i
  simp only [adaptiveSSPRK2Step_apply, heunStep_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring
theorem adaptiveSSPRK2Step_eq_heunTableau_explicitStep (L : StateVec → StateVec) (dt : ℝ)
    (U : StateVec) :
    adaptiveSSPRK2Step (fun V ↦ V + dt • L V) (fun V ↦ V + dt • L V) U =
      heunTableau.explicitStep L dt U := by
  rw [adaptiveSSPRK2Step_eq_heunStep, heunTableau_explicitStep_eq_heunStep]
theorem adaptiveSSPRK2Step_uniform_eq_heunStep_semidiscreteRHS (T : Affine.Triangle ℝ Vec2)
    (dt_l : ℝ) (H : StateVec → Fin 3 → StateVec) (S : StateVec → StateVec) (U : StateVec) :
    adaptiveSSPRK2Step
      (fun V ↦ adaptiveEulerStage T dt_l (fun _ ↦ dt_l) (H V) (S V) V)
      (fun V ↦ adaptiveEulerStage T dt_l (fun _ ↦ dt_l) (H V) (S V) V) U =
    heunStep (fun V ↦ semidiscreteRHS T (H V) (S V)) dt_l U := by
  simp_rw [adaptiveEulerStage_uniform_dt_jk, adaptiveSSPRK2Step_eq_heunStep]

/-- Classical second-order Butcher accuracy of `adaptiveSSPRK2Step` via `heunTableau_isOrderTwo`. -/
theorem adaptiveSSPRK2_isOrderTwo :
    heunTableau.IsExplicit ∧ heunTableau.IsOrderTwo ∧
      ∀ (L : StateVec → StateVec) (dt : ℝ) (U : StateVec),
        adaptiveSSPRK2Step (fun V ↦ V + dt • L V) (fun V ↦ V + dt • L V) U =
          heunTableau.explicitStep L dt U :=
  ⟨heunTableau_isExplicit, heunTableau_isOrderTwo, adaptiveSSPRK2Step_eq_heunTableau_explicitStep⟩

/-- Sharp third-order one-step local truncation error `(L_lip * M₂ / 4 + M₃ / 12) * dt ^ 3` for
`adaptiveSSPRK2Step` along any `C^3` trajectory of `y' = L ∘ y` on `[0, dt]`. -/
theorem norm_adaptiveSSPRK2Step_local_error_le {L : StateVec → StateVec} {y : ℝ → StateVec}
    {L_lip dt M₂ M₃ : ℝ} (hdt : 0 < dt) (hL_lip : 0 ≤ L_lip)
    (hL : ∀ U V : StateVec, ‖L U - L V‖ ≤ L_lip * ‖U - V‖)
    (hy : ContDiffOn ℝ 3 y (Set.Icc 0 dt))
    (hy_ode : ∀ t ∈ Set.Icc 0 dt, HasDerivWithinAt y (L (y t)) (Set.Icc 0 dt) t)
    (hM₂ : ∀ t ∈ Set.Icc 0 dt, ‖iteratedDerivWithin 2 y (Set.Icc 0 dt) t‖ ≤ M₂)
    (hM₃ : ∀ t ∈ Set.Icc 0 dt, ‖iteratedDerivWithin 3 y (Set.Icc 0 dt) t‖ ≤ M₃) :
    ‖adaptiveSSPRK2Step (fun V ↦ V + dt • L V) (fun V ↦ V + dt • L V) (y 0) - y dt‖ ≤
      (L_lip * M₂ / 4 + M₃ / 12) * dt ^ 3 := by
  rw [adaptiveSSPRK2Step_eq_heunStep]
  exact norm_heunStep_local_error_le hdt hL_lip hL hy hy_ode hM₂ hM₃

/-- Affine combination linearity of `waterDepth · B` whenever scalar weights sum to `1`. -/
theorem waterDepth_affineComb {α β : ℝ} (hαβ : α + β = 1) (U V : StateVec) (B : ℝ) :
    waterDepth (α • U + β • V) B = α * waterDepth U B + β * waterDepth V B := by
  simp only [waterDepth_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  nth_rw 1 [← one_mul B]; rw [← hαβ]; ring
theorem adaptiveSSPRK2Step_depth_nonneg_of_stages {R₁ R₂ : StateVec → StateVec} {U : StateVec}
    {B_j : ℝ} (hU : 0 ≤ waterDepth U B_j) (hR₂ : 0 ≤ waterDepth (R₂ (R₁ U)) B_j) :
    0 ≤ waterDepth (adaptiveSSPRK2Step R₁ R₂ U) B_j := by
  rw [adaptiveSSPRK2Step_apply, waterDepth_affineComb (by norm_num)]; linarith

/-- Strong stability preserving depth nonnegativity of `adaptiveSSPRK2Step` whenever both stage
operators preserve `0 ≤ waterDepth · B_j`. -/
theorem adaptiveSSPRK2Step_depth_nonneg {R₁ R₂ : StateVec → StateVec} {B_j : ℝ}
    (hR₁ : ∀ V : StateVec, 0 ≤ waterDepth V B_j → 0 ≤ waterDepth (R₁ V) B_j)
    (hR₂ : ∀ V : StateVec, 0 ≤ waterDepth V B_j → 0 ≤ waterDepth (R₂ V) B_j)
    {U : StateVec} (hU : 0 ≤ waterDepth U B_j) :
    0 ≤ waterDepth (adaptiveSSPRK2Step R₁ R₂ U) B_j :=
  adaptiveSSPRK2Step_depth_nonneg_of_stages hU (hR₂ (R₁ U) (hR₁ U hU))

/-- Unconditional positivity preservation of `adaptiveEulerStage` equipped with `edgeDrainingStep`,
`drainingStep`, and `wellBalancedSource` on any triangle `T`. -/
theorem adaptiveEulerStage_draining_depth_nonneg (g : ℝ) (T : Affine.Triangle ℝ Vec2)
    {dt_l B_j : ℝ} (hdt : 0 ≤ dt_l) {U : StateVec} (hU : 0 ≤ waterDepth U B_j)
    (d_nb : Fin 3 → ℝ) (hd_nb : ∀ k : Fin 3, 0 ≤ d_nb k) (H : Fin 3 → StateVec)
    (w_M B_M w_V B_V wx_V wy_V : Fin 3 → ℝ) :
    let d_j := drainingStep dt_l T (waterDepth U B_j) (fun k ↦ H k 0)
    let dt_jk : Fin 3 → ℝ := fun k ↦ edgeDrainingStep dt_l d_j (d_nb k) (H k 0)
    let S := wellBalancedSource g dt_l T dt_jk w_M B_M w_V B_V wx_V wy_V
    0 ≤ waterDepth (adaptiveEulerStage T dt_l dt_jk H S U) B_j := by
  dsimp only
  have h0 := drainingEuler_depth_nonneg T hU hdt d_nb (fun k ↦ H k 0) hd_nb
  simp only [waterDepth_apply, adaptiveEulerStage_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul, wellBalancedSource_zero, mul_zero, add_zero] at h0 ⊢
  linarith

/-- End-to-end positivity preservation of `adaptiveSSPRK2Step` built from concrete draining
`adaptiveEulerStage` maps and `wellBalancedSource`. -/
theorem adaptiveSSPRK2Step_draining_depth_nonneg (g : ℝ) (T : Affine.Triangle ℝ Vec2)
    {dt_l B_j : ℝ} (hdt : 0 ≤ dt_l) (d_nb₁ d_nb₂ : StateVec → Fin 3 → ℝ)
    (hd₁ : ∀ V k, 0 ≤ d_nb₁ V k) (hd₂ : ∀ V k, 0 ≤ d_nb₂ V k)
    (H₁ H₂ : StateVec → Fin 3 → StateVec)
    (w_M₁ B_M₁ w_V₁ B_V₁ wx_V₁ wy_V₁ w_M₂ B_M₂ w_V₂ B_V₂ wx_V₂ wy_V₂ : StateVec → Fin 3 → ℝ)
    {U : StateVec} (hU : 0 ≤ waterDepth U B_j) :
    let R₁ : StateVec → StateVec := fun V ↦
      let dt_jk : Fin 3 → ℝ := fun k ↦ edgeDrainingStep dt_l
        (drainingStep dt_l T (waterDepth V B_j) (fun j ↦ H₁ V j 0)) (d_nb₁ V k) (H₁ V k 0)
      adaptiveEulerStage T dt_l dt_jk (H₁ V)
        (wellBalancedSource g dt_l T dt_jk (w_M₁ V) (B_M₁ V) (w_V₁ V) (B_V₁ V) (wx_V₁ V) (wy_V₁ V))
        V
    let R₂ : StateVec → StateVec := fun V ↦
      let dt_jk : Fin 3 → ℝ := fun k ↦ edgeDrainingStep dt_l
        (drainingStep dt_l T (waterDepth V B_j) (fun j ↦ H₂ V j 0)) (d_nb₂ V k) (H₂ V k 0)
      adaptiveEulerStage T dt_l dt_jk (H₂ V)
        (wellBalancedSource g dt_l T dt_jk (w_M₂ V) (B_M₂ V) (w_V₂ V) (B_V₂ V) (wx_V₂ V) (wy_V₂ V))
        V
    0 ≤ waterDepth (adaptiveSSPRK2Step R₁ R₂ U) B_j :=
  adaptiveSSPRK2Step_depth_nonneg
    (fun _ hV ↦ adaptiveEulerStage_draining_depth_nonneg g T hdt hV _ (hd₁ _) _ _ _ _ _ _ _)
    (fun _ hV ↦ adaptiveEulerStage_draining_depth_nonneg g T hdt hV _ (hd₂ _) _ _ _ _ _ _ _) hU

/-- Fixed-point steady-state preservation of `adaptiveSSPRK2Step`. -/
theorem adaptiveSSPRK2Step_lakeAtRest {R₁ R₂ : StateVec → StateVec} {U : StateVec}
    (h₁ : R₁ U = U) (h₂ : R₂ U = U) : adaptiveSSPRK2Step R₁ R₂ U = U := by
  rw [adaptiveSSPRK2Step_apply, h₁, h₂, ← add_smul]; norm_num

/-- End-to-end lake-at-rest preservation of `adaptiveSSPRK2Step` wired directly to
`adaptiveEulerStage`, `centralUpwindFluxSafe`, and `wellBalancedSource`. -/
theorem adaptiveSSPRK2Step_centralUpwind_lakeAtRest (g : ℝ) {σ dt_l : ℝ} (hσ : 0 < σ)
    (hdt : 0 < dt_l) (T : Affine.Triangle ℝ Vec2) (U_bar : StateVec)
    (dt_jk₁ a_in₁ a_out₁ w_M₁ B_M₁ w_V₁ B_V₁ dt_jk₂ a_in₂ a_out₂ w_M₂ B_M₂ w_V₂ B_V₂ : Fin 3 → ℝ) :
    let R₁ : StateVec → StateVec := adaptiveEulerStage T dt_l dt_jk₁
      (fun k ↦ centralUpwindFluxSafe g σ (B_M₁ k) (triEdgeLength T k) (triOuterNormal T k)
        (a_in₁ k) (a_out₁ k) ![w_M₁ k, 0, 0] ![w_M₁ k, 0, 0])
      (wellBalancedSource g dt_l T dt_jk₁ w_M₁ B_M₁ w_V₁ B_V₁ (fun _ ↦ 0) (fun _ ↦ 0))
    let R₂ : StateVec → StateVec := adaptiveEulerStage T dt_l dt_jk₂
      (fun k ↦ centralUpwindFluxSafe g σ (B_M₂ k) (triEdgeLength T k) (triOuterNormal T k)
        (a_in₂ k) (a_out₂ k) ![w_M₂ k, 0, 0] ![w_M₂ k, 0, 0])
      (wellBalancedSource g dt_l T dt_jk₂ w_M₂ B_M₂ w_V₂ B_V₂ (fun _ ↦ 0) (fun _ ↦ 0))
    adaptiveSSPRK2Step R₁ R₂ U_bar = U_bar := by
  refine adaptiveSSPRK2Step_lakeAtRest ?_ ?_ <;>
  · rw [adaptiveEulerStage_eq_drainingEulerUpdate]
    exact drainingEulerUpdate_lakeAtRest g hσ hdt T U_bar _ _ _ _ _ _ _

/-- Inter-level linear interpolation in time matching neighboring cells on distinct time levels
`[t₀, t₁]` at intermediate time `t`. -/
noncomputable def timeInterpState (t₀ t₁ t : ℝ) (U₀ U₁ : StateVec) : StateVec :=
  ((t₁ - t) / (t₁ - t₀)) • U₀ + ((t - t₀) / (t₁ - t₀)) • U₁
theorem timeInterpState_def (t₀ t₁ t : ℝ) (U₀ U₁ : StateVec) :
    timeInterpState t₀ t₁ t U₀ U₁ =
      ((t₁ - t) / (t₁ - t₀)) • U₀ + ((t - t₀) / (t₁ - t₀)) • U₁ := by rfl
theorem timeInterpState_left {t₀ t₁ : ℝ} (ht : t₀ ≠ t₁) (U₀ U₁ : StateVec) :
    timeInterpState t₀ t₁ t₀ U₀ U₁ = U₀ := by
  have hne : t₁ - t₀ ≠ 0 := sub_ne_zero.mpr ht.symm
  rw [timeInterpState_def, div_self hne, sub_self, zero_div, one_smul, zero_smul, add_zero]
theorem timeInterpState_right {t₀ t₁ : ℝ} (ht : t₀ ≠ t₁) (U₀ U₁ : StateVec) :
    timeInterpState t₀ t₁ t₁ U₀ U₁ = U₁ := by
  have hne : t₁ - t₀ ≠ 0 := sub_ne_zero.mpr ht.symm
  rw [timeInterpState_def, sub_self, zero_div, div_self hne, zero_smul, one_smul, zero_add]
theorem timeInterpState_depth_nonneg {t₀ t₁ t : ℝ} (ht₀₁ : t₀ < t₁) (ht : t ∈ Set.Icc t₀ t₁)
    {U₀ U₁ : StateVec} {B : ℝ} (h₀ : 0 ≤ waterDepth U₀ B) (h₁ : 0 ≤ waterDepth U₁ B) :
    0 ≤ waterDepth (timeInterpState t₀ t₁ t U₀ U₁) B := by
  have hlen : 0 < t₁ - t₀ := sub_pos.mpr ht₀₁
  have hw_sum : (t₁ - t) / (t₁ - t₀) + (t - t₀) / (t₁ - t₀) = 1 := by
    rw [← add_div, show (t₁ - t) + (t - t₀) = t₁ - t₀ by ring, div_self hlen.ne']
  rw [timeInterpState_def, waterDepth_affineComb hw_sum]
  exact add_nonneg (mul_nonneg (div_nonneg (sub_nonneg.mpr ht.2) hlen.le) h₀)
    (mul_nonneg (div_nonneg (sub_nonneg.mpr ht.1) hlen.le) h₁)
theorem timeInterpState_lakeAtRest {t₀ t₁ : ℝ} (ht : t₀ ≠ t₁) (t : ℝ) (U : StateVec) :
    timeInterpState t₀ t₁ t U U = U := by
  have hne : t₁ - t₀ ≠ 0 := sub_ne_zero.mpr ht.symm
  rw [timeInterpState_def, ← add_smul, ← add_div, show (t₁ - t) + (t - t₀) = t₁ - t₀ by ring,
    div_self hne, one_smul]

/-! ### 4. Conservative Mesh Projection (Cases 1–3) and Erratum 2 -/

/-- Unchanged cell-average transfer on unrefined/uncoarsened cells retained across meshes. -/
def projectKeep (U : StateVec) : StateVec := U
theorem projectKeep_def : projectKeep = fun U ↦ U := by rfl
@[simp, grind =] theorem projectKeep_apply (U : StateVec) : projectKeep U = U := by rfl

/-- Area-weighted conservative coarsening projection `(1 / |T_parent|) • ∑ s, |children s| • U s`
aggregating `S` deactivated child cells onto their reactivated parent triangle `T_parent`. -/
noncomputable def projectCoarsen {S : ℕ} (T_parent : Affine.Triangle ℝ Vec2)
    (children : Fin S → Affine.Triangle ℝ Vec2) (U_child : Fin S → StateVec) : StateVec :=
  (1 / triArea T_parent) • ∑ s : Fin S, triArea (children s) • U_child s
theorem projectCoarsen_def {S : ℕ} (T_parent : Affine.Triangle ℝ Vec2)
    (children : Fin S → Affine.Triangle ℝ Vec2) (U_child : Fin S → StateVec) :
    projectCoarsen T_parent children U_child =
      (1 / triArea T_parent) • ∑ s : Fin S, triArea (children s) • U_child s := by rfl

/-- Counterexample for Erratum 2: on `regularChild T` (`S = 4`), using pre-evolution states
`U_n s = ![1, 0, 0]` instead of evolved states `U_np1 s = ![2, 0, 0]` violates conservation. -/
theorem erratum2_coarsen_oldTime_violates_conservation (T : Affine.Triangle ℝ Vec2) :
    let U_n : Fin 4 → StateVec := fun _ ↦ ![1, 0, 0]
    let U_np1 : Fin 4 → StateVec := fun _ ↦ ![2, 0, 0]
    triArea T • projectCoarsen T (regularChild T) U_n ≠
      ∑ s : Fin 4, triArea (regularChild T s) • U_np1 s := by
  intro U_n U_np1 heq
  have h0 := congrArg (fun V : StateVec ↦ V 0) heq
  simp only [U_n, U_np1, projectCoarsen_def, Fin.sum_univ_four, triArea_regularChild,
    Pi.smul_apply, Pi.add_apply, Matrix.cons_val_zero, smul_eq_mul] at h0
  have hA_ne : triArea T ≠ 0 := (triArea_pos T).ne'
  field_simp [hA_ne] at h0; linarith [triArea_pos T]

/-- Sharp repair for Erratum 2: applying `projectCoarsen` to evolved child states `U_np1`
strictly conserves total mass and horizontal momentum across `T_parent`. -/
theorem projectCoarsen_conserves {S : ℕ} (T_parent : Affine.Triangle ℝ Vec2)
    (children : Fin S → Affine.Triangle ℝ Vec2) (U_np1 : Fin S → StateVec) :
    triArea T_parent • projectCoarsen T_parent children U_np1 =
      ∑ s : Fin S, triArea (children s) • U_np1 s := by
  rw [projectCoarsen_def, smul_smul, mul_one_div_cancel (triArea_ne_zero T_parent), one_smul]

/-- Scheme-evolved counterexample for Erratum 2: on `regularChild T` (`g = 1`, flat bed `B = 0`),
evolving wet states `U_n s = ![1, 0, 0]` (`0 < waterDepth`) via `adaptiveSSPRK2Step` and
`adaptiveEulerStage` with `centralUpwindFlux`, `drainingStep`, `edgeDrainingStep`, and
`wellBalancedSource` under a strictly CFL-admissible positive local time step `dt_l > 0` with
boundary reservoir inflow `![4, 0, 0]` on `(s, k) = (0, 0)` produces wet states `U_np1` for which
`projectCoarsen T (regularChild T) U_n` violates conservation of `∑ s, |regularChild T s| • U_np1`.
-/
theorem erratum2_coarsen_oldTime_violates_conservation_evolved (T : Affine.Triangle ℝ Vec2) :
    let C := regularChild T
    let r_max := triMinAltitude T
    let dt := refTimeStep r_max 2
    let dt_l := localTimeStep dt 1 (speedRatioMu 2 2)
    let U_n : Fin 4 → StateVec := fun _ ↦ ![1, 0, 0]
    let h_ext : Fin 4 → Fin 3 → ℝ := fun s k ↦ if s = 0 ∧ k = 0 then 4 else 1
    let a_in : Fin 4 → Fin 3 → ℝ := fun s k ↦
      oneSidedSpeedIn 1 (triOuterNormal (C s) k) 1 0 0 (h_ext s k) 0 0
    let a_out : Fin 4 → Fin 3 → ℝ := fun s k ↦
      oneSidedSpeedOut 1 (triOuterNormal (C s) k) 1 0 0 (h_ext s k) 0 0
    let H : Fin 4 → Fin 3 → StateVec := fun s k ↦
      centralUpwindFlux 1 0 (triEdgeLength (C s) k) (triOuterNormal (C s) k)
        (a_in s k) (a_out s k) ![1, 0, 0] ![h_ext s k, 0, 0]
    let dt_jk : Fin 4 → Fin 3 → ℝ := fun s k ↦
      edgeDrainingStep dt_l (drainingStep dt_l (C s) 1 (fun j ↦ H s j 0)) dt_l (H s k 0)
    let S : Fin 4 → StateVec := fun s ↦
      wellBalancedSource 1 dt_l (C s) (dt_jk s) (fun _ ↦ 1) 0 (fun _ ↦ 1) 0 0 0
    let R : Fin 4 → StateVec → StateVec := fun s ↦
      adaptiveEulerStage (C s) dt_l (dt_jk s) (H s) (S s)
    let U_np1 : Fin 4 → StateVec := fun s ↦ adaptiveSSPRK2Step (R s) (R s) (U_n s)
    0 < dt_l ∧
    (∀ s : Fin 4, cellLevel r_max (triMinAltitude (C s)) = 1 ∧
      SatisfiesCellCFL dt_l (C s) (a_in s) (a_out s) ∧
      0 < waterDepth (U_n s) 0 ∧ 0 < waterDepth (U_np1 s) 0) ∧
    triArea T • projectCoarsen T C U_n ≠ ∑ s : Fin 4, triArea (C s) • U_np1 s := by
  intro C r_max dt dt_l U_n h_ext a_in a_out H dt_jk S R U_np1
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hdt_pos : 0 < dt := refTimeStep_pos (triMinAltitude_pos T) two_pos
  have hdtl_pos : 0 < dt_l := localTimeStep_pos hdt_pos 1 _
  have hlev : ∀ s : Fin 4, cellLevel r_max (triMinAltitude (C s)) = 1 := fun s ↦ by
    simpa [C, r_max] using cellLevel_regularChild_dyadic T (triMinAltitude_pos T)
      (by simp : triMinAltitude T = triMinAltitude T / (2 : ℝ) ^ 0) s
  have hain : ∀ s k, a_in s k = if s = 0 ∧ k = 0 then 2 else 1 := fun s k ↦ by
    dsimp only [a_in, h_ext]; split_ifs <;>
    · simp only [oneSidedSpeedIn_def, sweNormalSpeedMinus_def, mul_zero, add_zero, zero_sub,
        one_mul, Real.sqrt_one, hsqrt4]; norm_num
  have haout : ∀ s k, a_out s k = if s = 0 ∧ k = 0 then 2 else 1 := fun s k ↦ by
    dsimp only [a_out, h_ext]; split_ifs <;>
    · simp only [oneSidedSpeedOut_def, sweNormalSpeedPlus_def, mul_zero, add_zero, zero_add,
        one_mul, Real.sqrt_one, hsqrt4]; norm_num
  have hcfl : ∀ s : Fin 4, SatisfiesCellCFL dt_l (C s) (a_in s) (a_out s) := fun s ↦
    localTimeStep_satisfiesCellCFL two_pos (C s) (triMinAltitude_pos (C s))
      (triMinAltitude_le (C s)) (hlev s).le fun k ↦ by
        rw [hain, haout]; split_ifs <;> norm_num
  have hH0 : ∀ s k, H s k 0 = if s = 0 ∧ k = 0 then -3 * triEdgeLength (C 0) 0 else 0 :=
    fun s k ↦ by
      have hm2 : ∀ a : ℝ, (![a, 0, 0] : StateVec) 2 = 0 := fun _ ↦ rfl
      dsimp only [H, h_ext]
      rw [hain, haout, centralUpwindFlux_def]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sweFluxF_zero,
        sweFluxG_zero, Matrix.cons_val_zero, Matrix.cons_val_one, hm2]
      split_ifs with hsk
      · rcases hsk with ⟨rfl, rfl⟩; ring
      · ring
  have hH0_np : ∀ s k, H s k 0 ≤ 0 := fun s k ↦ by
    rw [hH0]; split_ifs
    · linarith [triEdgeLength_pos (C 0) 0]
    · exact le_rfl
  have hdt_jk : ∀ s k, dt_jk s k = dt_l := fun s k ↦ by
    have hout_np : cellOutflow (fun j ↦ H s j 0) ≤ 0 := by
      rw [cellOutflow_def]
      exact Finset.sum_nonpos fun j _ ↦ max_le le_rfl (hH0_np s j)
    have hdj : drainingStep dt_l (C s) 1 (fun j ↦ H s j 0) = dt_l := by
      rw [drainingStep_def, ite_eq_right_iff.mpr (by norm_num),
        ite_eq_left_iff.mpr fun h ↦ (h hout_np).elim]
    dsimp only [dt_jk]; rw [hdj, edgeDrainingStep_def]; split_ifs <;> exact min_self dt_l
  have h10_3 : (1 : Fin 3) ≠ 0 := by decide
  have h20_3 : (2 : Fin 3) ≠ 0 := by decide
  have hUnp1_0 : ∀ s : Fin 4, U_np1 s 0 =
      if s = 0 then 1 + 3 * dt_l * triEdgeLength (C 0) 0 / triArea (C 0) else 1 := fun s ↦ by
    dsimp only [U_np1, R, S, U_n]
    simp only [adaptiveSSPRK2Step_apply, adaptiveEulerStage_apply, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, wellBalancedSource_zero, mul_zero, add_zero,
      Matrix.cons_val_zero, hdt_jk, hH0, Fin.sum_univ_three]
    by_cases hs : s = 0
    · subst hs; simp only [and_self, ↓reduceIte, h10_3, h20_3, and_false]; ring
    · simp only [hs, false_and, ↓reduceIte]; ring
  refine ⟨hdtl_pos, fun s ↦ ⟨hlev s, hcfl s, by simp [U_n], ?_⟩, fun heq ↦ ?_⟩
  · rw [waterDepth_apply, hUnp1_0, sub_zero]; split_ifs
    · have hpos : 0 < 3 * dt_l * triEdgeLength (C 0) 0 / triArea (C 0) :=
        div_pos (mul_pos (mul_pos (by norm_num) hdtl_pos) (triEdgeLength_pos (C 0) 0))
          (triArea_pos (C 0))
      linarith
    · norm_num
  · have h10_4 : (1 : Fin 4) ≠ 0 := by decide
    have h20_4 : (2 : Fin 4) ≠ 0 := by decide
    have h30_4 : (3 : Fin 4) ≠ 0 := by decide
    have h0 := congrArg (fun V : StateVec ↦ V 0) heq
    have hcoarsen : (triArea T • projectCoarsen T C U_n) 0 = triArea T := by
      rw [projectCoarsen_conserves]
      simp only [U_n, C, Fin.sum_univ_four, triArea_regularChild, Pi.smul_apply, Pi.add_apply,
        Matrix.cons_val_zero, smul_eq_mul]; ring
    rw [hcoarsen] at h0
    simp only [Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hUnp1_0, ↓reduceIte,
      h10_4, h20_4, h30_4] at h0
    have hA0 : triArea (C 0) ≠ 0 := (triArea_pos (C 0)).ne'
    have hsumA : triArea (C 0) + triArea (C 1) + triArea (C 2) + triArea (C 3) = triArea T := by
      simp only [C, triArea_regularChild]; ring
    have hsimp : triArea (C 0) * (1 + 3 * dt_l * triEdgeLength (C 0) 0 / triArea (C 0)) +
        triArea (C 1) * 1 + triArea (C 2) * 1 + triArea (C 3) * 1 =
        triArea T + 3 * dt_l * triEdgeLength (C 0) 0 := by
      calc triArea (C 0) * (1 + 3 * dt_l * triEdgeLength (C 0) 0 / triArea (C 0)) +
            triArea (C 1) * 1 + triArea (C 2) * 1 + triArea (C 3) * 1
          = (triArea (C 0) + triArea (C 1) + triArea (C 2) + triArea (C 3)) +
              triArea (C 0) * (3 * dt_l * triEdgeLength (C 0) 0 / triArea (C 0)) := by ring
        _ = triArea T + 3 * dt_l * triEdgeLength (C 0) 0 := by
              rw [hsumA, mul_div_cancel₀ _ hA0]
    rw [hsimp] at h0
    linarith [mul_pos hdtl_pos (triEdgeLength_pos (C 0) 0)]

/-- Positivity preservation of `projectCoarsen` under area-weighted bed averaging. -/
theorem projectCoarsen_depth_nonneg {S : ℕ} (T_parent : Affine.Triangle ℝ Vec2)
    (children : Fin S → Affine.Triangle ℝ Vec2) {U_np1 : Fin S → StateVec}
    {B_parent : ℝ} {B_child : Fin S → ℝ}
    (hB : triArea T_parent * B_parent = ∑ s : Fin S, triArea (children s) * B_child s)
    (hdepth : ∀ s : Fin S, 0 ≤ waterDepth (U_np1 s) (B_child s)) :
    0 ≤ waterDepth (projectCoarsen T_parent children U_np1) B_parent := by
  have hcons := congrArg (fun V : StateVec ↦ V 0)
    (projectCoarsen_conserves T_parent children U_np1)
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul] at hcons
  refine nonneg_of_mul_nonneg_right ?_ (triArea_pos T_parent)
  rw [waterDepth_apply, mul_sub, hcons, hB, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun s _ ↦ ?_
  rw [← mul_sub, ← waterDepth_apply]; exact mul_nonneg (triArea_nonneg (children s)) (hdepth s)

/-- Unconditional positivity preservation of `projectCoarsen` on `regularChild T` over the
continuous piecewise linear bed `piecewiseLinearBed T B_hat`. -/
theorem projectCoarsen_regularChild_depth_nonneg (T : Affine.Triangle ℝ Vec2) (B_hat : Fin 3 → ℝ)
    {U_np1 : Fin 4 → StateVec}
    (hdepth : ∀ s : Fin 4, 0 ≤ waterDepth (U_np1 s)
      (piecewiseLinearBed T B_hat (triBarycenter (regularChild T s)))) :
    0 ≤ waterDepth (projectCoarsen T (regularChild T) U_np1) (cellAvgBed B_hat) := by
  refine projectCoarsen_depth_nonneg T (regularChild T) ?_ hdepth
  have hbary := avg_triBarycenter_regularChild T
  have hb0 := congrArg (fun v : Vec2 ↦ v 0) hbary; have hb1 := congrArg (fun v : Vec2 ↦ v 1) hbary
  simp only [Fin.sum_univ_four, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul] at hb0 hb1
  rw [← piecewiseLinearBed_barycenter_eq_cellAvgBed T B_hat]
  simp only [Fin.sum_univ_four, triArea_regularChild, piecewiseLinearBed_apply,
    Fin.sum_univ_three, baryCoord_eq_grad_form]
  linear_combination
    -triArea T * (baryCoordGradX T 0 * B_hat 0 + baryCoordGradX T 1 * B_hat 1 +
      baryCoordGradX T 2 * B_hat 2) * hb0
    - triArea T * (baryCoordGradY T 0 * B_hat 0 + baryCoordGradY T 1 * B_hat 1 +
      baryCoordGradY T 2 * B_hat 2) * hb1

/-- Constant-state (lake-at-rest) preservation of `projectCoarsen` under area partitioning. -/
theorem projectCoarsen_const {S : ℕ} (T_parent : Affine.Triangle ℝ Vec2)
    (children : Fin S → Affine.Triangle ℝ Vec2)
    (hArea : ∑ s : Fin S, triArea (children s) = triArea T_parent) (U₀ : StateVec) :
    projectCoarsen T_parent children (fun _ ↦ U₀) = U₀ := by
  rw [projectCoarsen_def, ← Finset.sum_smul, hArea, smul_smul,
    one_div_mul_cancel (triArea_ne_zero T_parent), one_smul]
theorem projectCoarsen_regularChild_const (T : Affine.Triangle ℝ Vec2) (U₀ : StateVec) :
    projectCoarsen T (regularChild T) (fun _ ↦ U₀) = U₀ :=
  projectCoarsen_const T (regularChild T) (sum_triArea_regularChild T) U₀
theorem projectCoarsen_bisectChild_const (T : Affine.Triangle ℝ Vec2) (k : Fin 3) (U₀ : StateVec) :
    projectCoarsen T (bisectChild T k) (fun _ ↦ U₀) = U₀ :=
  projectCoarsen_const T (bisectChild T k) (sum_triArea_bisectChild T k) U₀
theorem projectCoarsen_wetDryChild_const (T : Affine.Triangle ℝ Vec2) {α β : ℝ}
    (hα : α ∈ Set.Ioo 0 1) (hβ : β ∈ Set.Ioo 0 1) (U₀ : StateVec) :
    projectCoarsen T (wetDryChild T hα hβ) (fun _ ↦ U₀) = U₀ :=
  projectCoarsen_const T (wetDryChild T hα hβ) (sum_triArea_wetDryChild T hα hβ) U₀

/-- Refinement cell-average projection evaluating the parent triangle's barycenter-centered
piecewise linear reconstruction at `triBarycenter T_child`. -/
noncomputable def projectRefineAffine (T_parent T_child : Affine.Triangle ℝ Vec2)
    (U_bar Ux Uy : StateVec) : StateVec :=
  fun i ↦ pwLinearRecon (U_bar i) (Ux i) (Uy i) (triBarycenter T_parent) (triBarycenter T_child)
theorem projectRefineAffine_def (T_parent T_child : Affine.Triangle ℝ Vec2)
    (U_bar Ux Uy : StateVec) :
    projectRefineAffine T_parent T_child U_bar Ux Uy =
      fun i ↦ pwLinearRecon (U_bar i) (Ux i) (Uy i)
        (triBarycenter T_parent) (triBarycenter T_child) := by rfl
theorem projectRefineAffine_apply (T_parent T_child : Affine.Triangle ℝ Vec2)
    (U_bar Ux Uy : StateVec) (i : Fin 3) :
    projectRefineAffine T_parent T_child U_bar Ux Uy i =
      pwLinearRecon (U_bar i) (Ux i) (Uy i)
        (triBarycenter T_parent) (triBarycenter T_child) := by rfl
@[simp, grind =] theorem projectRefineAffine_self (T : Affine.Triangle ℝ Vec2)
    (U_bar Ux Uy : StateVec) :
    projectRefineAffine T T U_bar Ux Uy = U_bar := by ext i; simp [projectRefineAffine_apply]
@[simp, grind =] theorem projectRefineAffine_zero_slope (T_parent T_child : Affine.Triangle ℝ Vec2)
    (U_bar : StateVec) : projectRefineAffine T_parent T_child U_bar 0 0 = U_bar := by
  ext i; simp [projectRefineAffine_apply]
theorem projectRefineAffine_eq_cellAvg_integral (T_parent T_child : Affine.Triangle ℝ Vec2)
    (U_bar Ux Uy : StateVec) (i : Fin 3) :
    (1 / triArea T_child) *
      (∫ x in T_child.closedInterior,
        pwLinearRecon (U_bar i) (Ux i) (Uy i) (triBarycenter T_parent) x) =
      projectRefineAffine T_parent T_child U_bar Ux Uy i := by
  rw [integral_pwLinearRecon_closedInterior, projectRefineAffine_apply]
  have hA := triArea_ne_zero T_child; field_simp

private lemma vec2_sum_apply {ι : Type*} (s : Finset ι) (f : ι → Vec2) (c : Fin 2) :
    (∑ i ∈ s, f i) c = ∑ i ∈ s, f i c :=
  map_sum (AddMonoidHom.mk' (fun v : Vec2 ↦ v c) fun _ _ ↦ rfl) f s

/-- General conservation law for `projectRefineAffine` across any child partition preserving total
area and area-weighted barycenter. -/
theorem projectRefineAffine_conserves_of_barycenter {S : ℕ} (T_parent : Affine.Triangle ℝ Vec2)
    (children : Fin S → Affine.Triangle ℝ Vec2)
    (hArea : ∑ s : Fin S, triArea (children s) = triArea T_parent)
    (hBary : ∑ s : Fin S, triArea (children s) • triBarycenter (children s) =
      triArea T_parent • triBarycenter T_parent) (U_bar Ux Uy : StateVec) :
    ∑ s : Fin S, triArea (children s) •
      projectRefineAffine T_parent (children s) U_bar Ux Uy = triArea T_parent • U_bar := by
  have hb0 := congrArg (fun v : Vec2 ↦ v 0) hBary; have hb1 := congrArg (fun v : Vec2 ↦ v 1) hBary
  simp only [vec2_sum_apply, PiLp.smul_apply, smul_eq_mul] at hb0 hb1
  ext i; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, projectRefineAffine_apply,
    pwLinearRecon_apply]
  have hsplit : ∀ s : Fin S,
      triArea (children s) * (U_bar i + Ux i * (triBarycenter (children s) 0 -
        triBarycenter T_parent 0) + Uy i * (triBarycenter (children s) 1 -
        triBarycenter T_parent 1)) =
      triArea (children s) * (U_bar i - Ux i * triBarycenter T_parent 0 -
        Uy i * triBarycenter T_parent 1) +
      Ux i * (triArea (children s) * triBarycenter (children s) 0) +
      Uy i * (triArea (children s) * triBarycenter (children s) 1) := fun _ ↦ by ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hArea, hb0, hb1]
  ring

theorem projectRefineAffine_regularChild_conserves (T : Affine.Triangle ℝ Vec2)
    (U_bar Ux Uy : StateVec) :
    ∑ s : Fin 4, triArea (regularChild T s) •
      projectRefineAffine T (regularChild T s) U_bar Ux Uy = triArea T • U_bar :=
  projectRefineAffine_conserves_of_barycenter T (regularChild T) (sum_triArea_regularChild T)
    (sum_triArea_smul_triBarycenter_regularChild T) U_bar Ux Uy
theorem projectRefineAffine_bisectChild_conserves (T : Affine.Triangle ℝ Vec2) (k : Fin 3)
    (U_bar Ux Uy : StateVec) :
    ∑ s : Fin 2, triArea (bisectChild T k s) •
      projectRefineAffine T (bisectChild T k s) U_bar Ux Uy = triArea T • U_bar :=
  projectRefineAffine_conserves_of_barycenter T (bisectChild T k) (sum_triArea_bisectChild T k)
    (sum_triArea_smul_triBarycenter_bisectChild T k) U_bar Ux Uy
theorem projectRefineAffine_wetDryChild_conserves (T : Affine.Triangle ℝ Vec2) {α β : ℝ}
    (hα : α ∈ Set.Ioo 0 1) (hβ : β ∈ Set.Ioo 0 1) (U_bar Ux Uy : StateVec) :
    ∑ s : Fin 3, triArea (wetDryChild T hα hβ s) •
      projectRefineAffine T (wetDryChild T hα hβ s) U_bar Ux Uy = triArea T • U_bar :=
  projectRefineAffine_conserves_of_barycenter T (wetDryChild T hα hβ)
    (sum_triArea_wetDryChild T hα hβ) (sum_triArea_smul_triBarycenter_wetDryChild T hα hβ)
    U_bar Ux Uy

/-- Positivity preservation of `projectRefineAffine` on any child triangle whose barycenter lies in
`T_parent.closedInterior` when the parent reconstruction dominates `B_hat` at parent vertices. -/
theorem projectRefineAffine_depth_nonneg_of_mem_closedInterior
    (T_parent T_child : Affine.Triangle ℝ Vec2) (B_hat : Fin 3 → ℝ) (U_bar Ux Uy : StateVec)
    (hmem : triBarycenter T_child ∈ T_parent.closedInterior)
    (hvert : ∀ j : Fin 3, B_hat j ≤
      pwLinearRecon (U_bar 0) (Ux 0) (Uy 0) (triBarycenter T_parent) (T_parent.points j)) :
    0 ≤ waterDepth (projectRefineAffine T_parent T_child U_bar Ux Uy)
      (piecewiseLinearBed T_parent B_hat (triBarycenter T_child)) := by
  set x := triBarycenter T_child
  have hb_nn := (mem_closedInterior_iff_baryCoord_nonneg T_parent x).mp hmem
  have hb_sum : ∑ j : Fin 3, baryCoord T_parent j x = 1 := sum_baryCoord T_parent x
  have hb_pts : ∑ j : Fin 3, baryCoord T_parent j x • T_parent.points j = x :=
    sum_baryCoord_smul_points T_parent x
  have hp0 := congrArg (fun v : Vec2 ↦ v 0) hb_pts; have hp1 := congrArg (fun v : Vec2 ↦ v 1) hb_pts
  simp only [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hb_sum hp0 hp1
  have hle_sum : ∑ j : Fin 3, baryCoord T_parent j x * B_hat j ≤
      ∑ j : Fin 3, baryCoord T_parent j x *
        pwLinearRecon (U_bar 0) (Ux 0) (Uy 0) (triBarycenter T_parent) (T_parent.points j) :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hvert j) (hb_nn j)
  have haff : ∑ j : Fin 3, baryCoord T_parent j x *
      pwLinearRecon (U_bar 0) (Ux 0) (Uy 0) (triBarycenter T_parent) (T_parent.points j) =
      pwLinearRecon (U_bar 0) (Ux 0) (Uy 0) (triBarycenter T_parent) x := by
    simp only [Fin.sum_univ_three, pwLinearRecon_apply]
    linear_combination
      (U_bar 0 - Ux 0 * triBarycenter T_parent 0 - Uy 0 * triBarycenter T_parent 1) * hb_sum
      + Ux 0 * hp0 + Uy 0 * hp1
  rw [waterDepth_apply, projectRefineAffine_apply, piecewiseLinearBed_apply, sub_nonneg, ← haff]
  exact hle_sum

end Papers.arxiv_2011_06143
