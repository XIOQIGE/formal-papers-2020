module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Karban, David Pánek, Tamás Orosz, Ivo
   Doležel, "Semi-Analytical Solution for a Multi-Objective TEAM Benchmark Problem",
   arXiv:2008.06954, https://arxiv.org/abs/2008.06954v1. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.Magnetostatics.CircularCoil
public import PaperLib.Optimization.Multiobjective.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Objective TEAM Benchmark Problem and Reference Solenoid Layout

Formalization of Sections 2 and 5 of Pavel Karban, David Pánek, Tamás Orosz, and Ivo Doležel,
*Semi-Analytical Solution for a Multi-Objective TEAM Benchmark Problem* (`arXiv:2008.06954v1`),
together with a removable-singularity check at $R = 0$ for the off-axis vector-potential formula.

## Main declarations

* `Papers.arxiv_2008_06954.upperTurnOfRadius`, `Papers.arxiv_2008_06954.feasibleRadiusBox`,
  `Papers.arxiv_2008_06954.minRadiusDesign`,
  `Papers.arxiv_2008_06954.minRadiusDesign_mem_feasibleRadiusBox`: parametric massive circular
  turns, feasible inner-radius box $[r_{\min}, r_{\max}]^N$, and uniform minimum-radius design.
* `Papers.arxiv_2008_06954.symmetricTurnMeridianFlux`,
  `Papers.arxiv_2008_06954.designMeridianFlux`, `Papers.arxiv_2008_06954.fieldDiscrepancyObj`,
  `Papers.arxiv_2008_06954.windingMassObj`, `Papers.arxiv_2008_06954.windingMassObj_eq_affine`,
  `Papers.arxiv_2008_06954.windingMassObj_eq_sum_volume`,
  `Papers.arxiv_2008_06954.windingMassObj_strictMono`,
  `Papers.arxiv_2008_06954.minRadiusDesign_unique_min_windingMassObj`: symmetric $2N$-turn
  superposition, worst-case field uniformity discrepancy $F_1(r)$, and strictly monotone affine
  winding mass objective $F_2(r)$.
* `Papers.arxiv_2008_06954.teamObjectiveVec`,
  `Papers.arxiv_2008_06954.minRadiusDesign_isEfficient`,
  `Papers.arxiv_2008_06954.uniqueFieldMinimizer_isEfficient`,
  `Papers.arxiv_2008_06954.weightedSumMinimizer_isEfficient`: Pareto efficiency (`IsEfficient`)
  of the minimum-radius boundary design, any unique field-uniformity minimizer, and any positive
  weighted-sum scalarization minimizer.
* `Papers.arxiv_2008_06954.teamConductorHeight`, `Papers.arxiv_2008_06954.teamConductorWidth`,
  `Papers.arxiv_2008_06954.teamRadiusMin`, `Papers.arxiv_2008_06954.teamRadiusMax`,
  `Papers.arxiv_2008_06954.teamCurrentDensity`, `Papers.arxiv_2008_06954.teamTurnCurrent`,
  `Papers.arxiv_2008_06954.teamTargetAxialFlux`, `Papers.arxiv_2008_06954.teamUpperZ₁`,
  `Papers.arxiv_2008_06954.teamUpperZ₂`, `Papers.arxiv_2008_06954.teamReferenceRadii`,
  `Papers.arxiv_2008_06954.teamReferenceRadii_mem_feasibleRadiusBox`,
  `Papers.arxiv_2008_06954.teamComparisonLine_lt_teamReferenceRadii`,
  `Papers.arxiv_2008_06954.teamReferenceRadii_totalVolume`,
  `Papers.arxiv_2008_06954.teamReferenceRadii_midplane_radial_zero`,
  `Papers.arxiv_2008_06954.teamReferenceRadii_center_axial_pos`: concrete 20-turn TEAM benchmark
  parameters and geometric/field verification of the 10-parameter reference solenoid layout.
* `Papers.arxiv_2008_06954.unitSymmetricTurn`,
  `Papers.arxiv_2008_06954.potentialFormula_zero_radius_discrepancy`: on-axis ($R = 0$)
  removable-singularity discrepancy between the literal $1/R$ formula and the Biot--Savart axial
  flux density.

## Source correspondence

* `pp_main.tex`:
  - Section 2 (, Eqs. (1)–(2)): `upperTurnOfRadius`, `feasibleRadiusBox`,
    `minRadiusDesign`, `symmetricTurnMeridianFlux`, `designMeridianFlux`, `fieldDiscrepancyObj`,
    `windingMassObj`, `teamObjectiveVec`, `minRadiusDesign_isEfficient`,
    `uniqueFieldMinimizer_isEfficient`, `weightedSumMinimizer_isEfficient`, and benchmark constants.
  - Section 5:
    `teamUpperZ₁`, `teamUpperZ₂`, `teamReferenceRadii`,
    `teamReferenceRadii_mem_feasibleRadiusBox`, `teamComparisonLine_lt_teamReferenceRadii`,
    `teamReferenceRadii_totalVolume`, `teamReferenceRadii_midplane_radial_zero`,
    `teamReferenceRadii_center_axial_pos`.

## Formalization Notes

* In `pp_main.tex` Eq. (8), the axial magnetic flux density is
  written with an explicit $1/R$ prefactor inherited from $B_z = R^{-1}\partial_R(R A_\varphi)$.
  That expression has a removable singularity at $R = 0$ (where $C / 0 = 0$ in totalized real
  arithmetic), whereas the Biot--Savart integral and logarithmic corner sum are smooth across
  $R = 0$ and strictly positive on the symmetry axis for $\mu_0 I > 0$
  (`potentialFormula_zero_radius_discrepancy`).
-/

public section

namespace Papers.arxiv_2008_06954

open PaperLib.Magnetostatics MeasureTheory Multiobjective
open scoped Interval

/-! ### 1. Parametric Symmetric Solenoid Turns and Feasible Design Box -/

/-- Upper-half massive circular current turn of rectangular meridian cross section
$[r, r + \Delta r] \times [Z_1, Z_2]$ ($r > 0$, $\Delta r > 0$, $Z_1 < Z_2$) carrying total
azimuthal current $I$. -/
@[expose] def upperTurnOfRadius {Δr Z₁ Z₂ : ℝ} (I : ℝ) (hΔr : 0 < Δr) (hZ : Z₁ < Z₂) {r : ℝ}
    (hr : 0 < r) : MassiveCircularTurn where
  R₁ := r
  R₂ := r + Δr
  Z₁ := Z₁
  Z₂ := Z₂
  I := I
  hR₁ := hr
  hR := lt_add_of_pos_right r hΔr
  hZ := hZ

theorem upperTurnOfRadius_def {Δr Z₁ Z₂ : ℝ} (I : ℝ) (hΔr : 0 < Δr) (hZ : Z₁ < Z₂) {r : ℝ}
    (hr : 0 < r) :
    upperTurnOfRadius I hΔr hZ hr =
      { R₁ := r, R₂ := r + Δr, Z₁ := Z₁, Z₂ := Z₂, I := I,
        hR₁ := hr, hR := lt_add_of_pos_right r hΔr, hZ := hZ } := rfl

@[simp, grind =]
theorem upperTurnOfRadius_R₁ {Δr Z₁ Z₂ : ℝ} (I : ℝ) (hΔr : 0 < Δr) (hZ : Z₁ < Z₂) {r : ℝ}
    (hr : 0 < r) :
    (upperTurnOfRadius I hΔr hZ hr).R₁ = r := rfl

@[simp, grind =]
theorem upperTurnOfRadius_R₂ {Δr Z₁ Z₂ : ℝ} (I : ℝ) (hΔr : 0 < Δr) (hZ : Z₁ < Z₂) {r : ℝ}
    (hr : 0 < r) :
    (upperTurnOfRadius I hΔr hZ hr).R₂ = r + Δr := rfl

@[simp, grind =]
theorem upperTurnOfRadius_Z₁ {Δr Z₁ Z₂ : ℝ} (I : ℝ) (hΔr : 0 < Δr) (hZ : Z₁ < Z₂) {r : ℝ}
    (hr : 0 < r) :
    (upperTurnOfRadius I hΔr hZ hr).Z₁ = Z₁ := rfl

@[simp, grind =]
theorem upperTurnOfRadius_Z₂ {Δr Z₁ Z₂ : ℝ} (I : ℝ) (hΔr : 0 < Δr) (hZ : Z₁ < Z₂) {r : ℝ}
    (hr : 0 < r) :
    (upperTurnOfRadius I hΔr hZ hr).Z₂ = Z₂ := rfl

@[simp, grind =]
theorem upperTurnOfRadius_I {Δr Z₁ Z₂ : ℝ} (I : ℝ) (hΔr : 0 < Δr) (hZ : Z₁ < Z₂) {r : ℝ}
    (hr : 0 < r) :
    (upperTurnOfRadius I hΔr hZ hr).I = I := rfl

/-- Feasible design box $[r_{\min}, r_{\max}]^N \subset \mathbb{R}^N$ of inner turn radii. -/
@[expose] def feasibleRadiusBox {N : ℕ} (rMin rMax : ℝ) : Set (Fin N → ℝ) :=
  {r | ∀ k, rMin ≤ r k ∧ r k ≤ rMax}

theorem feasibleRadiusBox_def {N : ℕ} (rMin rMax : ℝ) :
    feasibleRadiusBox rMin rMax = {r : Fin N → ℝ | ∀ k, rMin ≤ r k ∧ r k ≤ rMax} := rfl

@[simp, grind =]
theorem mem_feasibleRadiusBox_iff {N : ℕ} {rMin rMax : ℝ} {r : Fin N → ℝ} :
    r ∈ feasibleRadiusBox rMin rMax ↔ ∀ k, rMin ≤ r k ∧ r k ≤ rMax := Iff.rfl

/-- Uniform minimum-radius design vector $r_k = r_{\min}$ for every turn $k \in \mathrm{Fin}\,N$. -/
@[expose] def minRadiusDesign (N : ℕ) (rMin : ℝ) : Fin N → ℝ :=
  fun _ ↦ rMin

theorem minRadiusDesign_def (N : ℕ) (rMin : ℝ) :
    minRadiusDesign N rMin = fun _ ↦ rMin := rfl

@[simp, grind =]
theorem minRadiusDesign_apply (N : ℕ) (rMin : ℝ) (k : Fin N) :
    minRadiusDesign N rMin k = rMin := rfl

/-- Feasibility of `minRadiusDesign N rMin` whenever `rMin ≤ rMax`. -/
theorem minRadiusDesign_mem_feasibleRadiusBox {N : ℕ} {rMin rMax : ℝ} (h : rMin ≤ rMax) :
    minRadiusDesign N rMin ∈ feasibleRadiusBox rMin rMax :=
  fun _ ↦ ⟨le_rfl, h⟩

/-! ### 2. Two-Objective TEAM Benchmark Functions -/

/-- Meridian magnetic flux density vector $(B_R, B_Z) \in \mathbb{R}^2$ generated by a circular
turn `T` together with its axial midplane reflection `T.reflectZ`. -/
@[expose] noncomputable def symmetricTurnMeridianFlux (T : MassiveCircularTurn) (μ₀ R Z : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![T.radialFluxDensity μ₀ R Z + T.reflectZ.radialFluxDensity μ₀ R Z,
    T.axialFluxDensity μ₀ R Z + T.reflectZ.axialFluxDensity μ₀ R Z]

theorem symmetricTurnMeridianFlux_def (T : MassiveCircularTurn) (μ₀ R Z : ℝ) :
    symmetricTurnMeridianFlux T μ₀ R Z =
      WithLp.toLp 2 ![T.radialFluxDensity μ₀ R Z + T.reflectZ.radialFluxDensity μ₀ R Z,
        T.axialFluxDensity μ₀ R Z + T.reflectZ.axialFluxDensity μ₀ R Z] := rfl

@[simp, grind =]
theorem symmetricTurnMeridianFlux_apply_zero (T : MassiveCircularTurn) (μ₀ R Z : ℝ) :
    symmetricTurnMeridianFlux T μ₀ R Z 0 =
      T.radialFluxDensity μ₀ R Z + T.reflectZ.radialFluxDensity μ₀ R Z := rfl

@[simp, grind =]
theorem symmetricTurnMeridianFlux_apply_one (T : MassiveCircularTurn) (μ₀ R Z : ℝ) :
    symmetricTurnMeridianFlux T μ₀ R Z 1 =
      T.axialFluxDensity μ₀ R Z + T.reflectZ.axialFluxDensity μ₀ R Z := rfl

/-- Cancellation of the radial flux density on the midplane $Z = 0$ inside the bore
$0 \le R < T.R_1$. -/
theorem symmetricTurnMeridianFlux_midplane_zero (T : MassiveCircularTurn) {R : ℝ} (hR : 0 ≤ R)
    (hR₁ : R < T.R₁) (μ₀ : ℝ) :
    symmetricTurnMeridianFlux T μ₀ R 0 0 = 0 := by
  simp only [symmetricTurnMeridianFlux_apply_zero]
  have h := T.radialFluxDensity_reflectZ hR hR₁ μ₀ 0
  rw [neg_zero] at h
  linarith

/-- Strict positivity of the axial flux density at the geometric center $(0, 0)$ when
$\mu_0 I > 0$. -/
theorem symmetricTurnMeridianFlux_center_one_pos (T : MassiveCircularTurn) {μ₀ : ℝ}
    (hμI : 0 < μ₀ * T.I) :
    0 < symmetricTurnMeridianFlux T μ₀ 0 0 1 := by
  simp only [symmetricTurnMeridianFlux_apply_one]
  have h1 : 0 < T.axialFluxDensity μ₀ 0 0 := T.axialFluxDensity_zero_obs_pos hμI 0
  have h2 : 0 < T.reflectZ.axialFluxDensity μ₀ 0 0 :=
    T.reflectZ.axialFluxDensity_zero_obs_pos (by simpa using hμI) 0
  linarith

/-- Total meridian magnetic flux density vector $(B_R, B_Z) \in \mathbb{R}^2$ at $(R, Z)$ generated
by a midplane-symmetric $2N$-turn solenoid with inner radii $r : \mathrm{Fin}\,N \to \mathbb{R}$
($r_k \ge r_{\min} > 0$), radial thickness $\Delta r > 0$, upper axial bounds $[Z_{1,k}, Z_{2,k}]$,
and common turn current $I$. -/
@[expose] noncomputable def designMeridianFlux {N : ℕ} {Δr : ℝ} (hΔr : 0 < Δr)
    {Z₁ Z₂ : Fin N → ℝ} (hZ : ∀ k, Z₁ k < Z₂ k) (I μ₀ : ℝ) {rMin : ℝ} (hrMin : 0 < rMin)
    (r : Fin N → ℝ) (hr : ∀ k, rMin ≤ r k) (R Z : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ∑ k : Fin N,
    symmetricTurnMeridianFlux
      (upperTurnOfRadius I hΔr (hZ k) (lt_of_lt_of_le hrMin (hr k))) μ₀ R Z

theorem designMeridianFlux_def {N : ℕ} {Δr : ℝ} (hΔr : 0 < Δr) {Z₁ Z₂ : Fin N → ℝ}
    (hZ : ∀ k, Z₁ k < Z₂ k) (I μ₀ : ℝ) {rMin : ℝ} (hrMin : 0 < rMin) (r : Fin N → ℝ)
    (hr : ∀ k, rMin ≤ r k) (R Z : ℝ) :
    designMeridianFlux hΔr hZ I μ₀ hrMin r hr R Z =
      ∑ k : Fin N,
        symmetricTurnMeridianFlux
          (upperTurnOfRadius I hΔr (hZ k) (lt_of_lt_of_le hrMin (hr k))) μ₀ R Z := rfl

@[simp, grind =]
theorem designMeridianFlux_apply_zero {N : ℕ} {Δr : ℝ} (hΔr : 0 < Δr) {Z₁ Z₂ : Fin N → ℝ}
    (hZ : ∀ k, Z₁ k < Z₂ k) (I μ₀ : ℝ) {rMin : ℝ} (hrMin : 0 < rMin) (r : Fin N → ℝ)
    (hr : ∀ k, rMin ≤ r k) (R Z : ℝ) :
    designMeridianFlux hΔr hZ I μ₀ hrMin r hr R Z 0 =
      ∑ k : Fin N,
        symmetricTurnMeridianFlux
          (upperTurnOfRadius I hΔr (hZ k) (lt_of_lt_of_le hrMin (hr k))) μ₀ R Z 0 := by
  simp [designMeridianFlux_def]

@[simp, grind =]
theorem designMeridianFlux_apply_one {N : ℕ} {Δr : ℝ} (hΔr : 0 < Δr) {Z₁ Z₂ : Fin N → ℝ}
    (hZ : ∀ k, Z₁ k < Z₂ k) (I μ₀ : ℝ) {rMin : ℝ} (hrMin : 0 < rMin) (r : Fin N → ℝ)
    (hr : ∀ k, rMin ≤ r k) (R Z : ℝ) :
    designMeridianFlux hΔr hZ I μ₀ hrMin r hr R Z 1 =
      ∑ k : Fin N,
        symmetricTurnMeridianFlux
          (upperTurnOfRadius I hΔr (hZ k) (lt_of_lt_of_le hrMin (hr k))) μ₀ R Z 1 := by
  simp [designMeridianFlux_def]

/-- First TEAM benchmark objective $F_1(r) = \sup_{q \in \mathrm{Fin}\,n_p}
\|\mathbf{B}(r_q, z_q; r) - \mathbf{B}_0(r_q, z_q)\|_2$ measuring worst-case field discrepancy
across $n_p > 0$ control points, extended by `0` outside
$\{r \mid \forall k, r_{\min} \le r_k\}$. -/
@[expose] noncomputable def fieldDiscrepancyObj {N np : ℕ} (hnp : 0 < np) {Δr : ℝ}
    (hΔr : 0 < Δr) {Z₁ Z₂ : Fin N → ℝ} (hZ : ∀ k, Z₁ k < Z₂ k) (I μ₀ : ℝ) {rMin : ℝ}
    (hrMin : 0 < rMin) (pts : Fin np → ℝ × ℝ) (B₀ : Fin np → EuclideanSpace ℝ (Fin 2))
    (r : Fin N → ℝ) : ℝ :=
  if hr : ∀ k, rMin ≤ r k then
    Finset.sup' Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hnp⟩⟩) fun q ↦
      ‖designMeridianFlux hΔr hZ I μ₀ hrMin r hr (pts q).1 (pts q).2 - B₀ q‖
  else 0

theorem fieldDiscrepancyObj_def {N np : ℕ} (hnp : 0 < np) {Δr : ℝ} (hΔr : 0 < Δr)
    {Z₁ Z₂ : Fin N → ℝ} (hZ : ∀ k, Z₁ k < Z₂ k) (I μ₀ : ℝ) {rMin : ℝ} (hrMin : 0 < rMin)
    (pts : Fin np → ℝ × ℝ) (B₀ : Fin np → EuclideanSpace ℝ (Fin 2)) (r : Fin N → ℝ) :
    fieldDiscrepancyObj hnp hΔr hZ I μ₀ hrMin pts B₀ r =
      if hr : ∀ k, rMin ≤ r k then
        Finset.sup' Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hnp⟩⟩) fun q ↦
          ‖designMeridianFlux hΔr hZ I μ₀ hrMin r hr (pts q).1 (pts q).2 - B₀ q‖
      else 0 := rfl

/-- Evaluation of `fieldDiscrepancyObj` on any radius vector satisfying `∀ k, rMin ≤ r k`. -/
theorem fieldDiscrepancyObj_apply {N np : ℕ} (hnp : 0 < np) {Δr : ℝ} (hΔr : 0 < Δr)
    {Z₁ Z₂ : Fin N → ℝ} (hZ : ∀ k, Z₁ k < Z₂ k) (I μ₀ : ℝ) {rMin : ℝ} (hrMin : 0 < rMin)
    (pts : Fin np → ℝ × ℝ) (B₀ : Fin np → EuclideanSpace ℝ (Fin 2)) {r : Fin N → ℝ}
    (hr : ∀ k, rMin ≤ r k) :
    fieldDiscrepancyObj hnp hΔr hZ I μ₀ hrMin pts B₀ r =
      Finset.sup' Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hnp⟩⟩) fun q ↦
        ‖designMeridianFlux hΔr hZ I μ₀ hrMin r hr (pts q).1 (pts q).2 - B₀ q‖ := by
  rw [fieldDiscrepancyObj_def]
  split_ifs
  rfl

/-- Nonnegativity of `fieldDiscrepancyObj` for every radius vector `r : Fin N → ℝ`. -/
theorem fieldDiscrepancyObj_nonneg {N np : ℕ} (hnp : 0 < np) {Δr : ℝ} (hΔr : 0 < Δr)
    {Z₁ Z₂ : Fin N → ℝ} (hZ : ∀ k, Z₁ k < Z₂ k) (I μ₀ : ℝ) {rMin : ℝ} (hrMin : 0 < rMin)
    (pts : Fin np → ℝ × ℝ) (B₀ : Fin np → EuclideanSpace ℝ (Fin 2)) (r : Fin N → ℝ) :
    0 ≤ fieldDiscrepancyObj hnp hΔr hZ I μ₀ hrMin pts B₀ r := by
  rw [fieldDiscrepancyObj_def]
  split_ifs with hr
  · exact le_trans (norm_nonneg _)
      (Finset.le_sup' (fun q : Fin np ↦
        ‖designMeridianFlux hΔr hZ I μ₀ hrMin r hr (pts q).1 (pts q).2 - B₀ q‖)
        (Finset.mem_univ (⟨0, hnp⟩ : Fin np)))
  · exact le_rfl

/-- Pointwise upper bound on the control-point flux discrepancy by `fieldDiscrepancyObj`. -/
theorem norm_sub_le_fieldDiscrepancyObj {N np : ℕ} (hnp : 0 < np) {Δr : ℝ} (hΔr : 0 < Δr)
    {Z₁ Z₂ : Fin N → ℝ} (hZ : ∀ k, Z₁ k < Z₂ k) (I μ₀ : ℝ) {rMin : ℝ} (hrMin : 0 < rMin)
    (pts : Fin np → ℝ × ℝ) (B₀ : Fin np → EuclideanSpace ℝ (Fin 2)) {r : Fin N → ℝ}
    (hr : ∀ k, rMin ≤ r k) (q : Fin np) :
    ‖designMeridianFlux hΔr hZ I μ₀ hrMin r hr (pts q).1 (pts q).2 - B₀ q‖ ≤
      fieldDiscrepancyObj hnp hΔr hZ I μ₀ hrMin pts B₀ r := by
  rw [fieldDiscrepancyObj_apply hnp hΔr hZ I μ₀ hrMin pts B₀ hr]
  exact Finset.le_sup' (fun q' : Fin np ↦
    ‖designMeridianFlux hΔr hZ I μ₀ hrMin r hr (pts q').1 (pts q').2 - B₀ q'‖)
    (Finset.mem_univ q)

/-- Second TEAM benchmark objective $F_2(r)$ measuring total winding mass (or conductor volume
when $\rho_{\mathrm{mat}} = 1$) of the $2N$-turn symmetric solenoid as a function of inner turn
radii $r : \mathrm{Fin}\,N \to \mathbb{R}$. -/
@[expose] noncomputable def windingMassObj {N : ℕ} (ρMat Δr : ℝ) (Z₁ Z₂ : Fin N → ℝ)
    (r : Fin N → ℝ) : ℝ :=
  ∑ k : Fin N, ρMat * (2 * (Real.pi * ((r k + Δr) ^ 2 - r k ^ 2) * (Z₂ k - Z₁ k)))

theorem windingMassObj_def {N : ℕ} (ρMat Δr : ℝ) (Z₁ Z₂ r : Fin N → ℝ) :
    windingMassObj ρMat Δr Z₁ Z₂ r =
      ∑ k : Fin N, ρMat * (2 * (Real.pi * ((r k + Δr) ^ 2 - r k ^ 2) * (Z₂ k - Z₁ k))) := rfl

/-- Exact affine expansion of `windingMassObj` in the inner turn radii $r_k$. -/
theorem windingMassObj_eq_affine {N : ℕ} (ρMat Δr : ℝ) (Z₁ Z₂ r : Fin N → ℝ) :
    windingMassObj ρMat Δr Z₁ Z₂ r =
      2 * Real.pi * ρMat * Δr * ∑ k : Fin N, (Z₂ k - Z₁ k) * (2 * r k + Δr) := by
  rw [windingMassObj_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Identification of `windingMassObj` with the sum of solid annular turn volumes scaled by
$2 \rho_{\mathrm{mat}}$. -/
theorem windingMassObj_eq_sum_volume {N : ℕ} (ρMat : ℝ) {Δr : ℝ} (hΔr : 0 < Δr)
    {Z₁ Z₂ : Fin N → ℝ} (hZ : ∀ k, Z₁ k < Z₂ k) (I : ℝ) {r : Fin N → ℝ} (hr : ∀ k, 0 < r k) :
    windingMassObj ρMat Δr Z₁ Z₂ r =
      ∑ k : Fin N,
        ρMat * (2 * volume.real (upperTurnOfRadius I hΔr (hZ k) (hr k)).volumeDomain) := by
  rw [windingMassObj_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [(upperTurnOfRadius I hΔr (hZ k) (hr k)).volume_real_volumeDomain]
  simp only [upperTurnOfRadius_R₂, upperTurnOfRadius_R₁, upperTurnOfRadius_Z₂,
    upperTurnOfRadius_Z₁]

/-- Strict coordinatewise monotonicity of `windingMassObj` for $\rho_{\mathrm{mat}} > 0$,
$\Delta r > 0$, and $Z_{1,k} < Z_{2,k}$. -/
theorem windingMassObj_strictMono {N : ℕ} {ρMat Δr : ℝ} (hρ : 0 < ρMat) (hΔr : 0 < Δr)
    {Z₁ Z₂ : Fin N → ℝ} (hZ : ∀ k, Z₁ k < Z₂ k) {r₁ r₂ : Fin N → ℝ}
    (hle : r₁ ≤ r₂) (hne : r₁ ≠ r₂) :
    windingMassObj ρMat Δr Z₁ Z₂ r₁ < windingMassObj ρMat Δr Z₁ Z₂ r₂ := by
  rw [windingMassObj_eq_affine, windingMassObj_eq_affine]
  have hcoeff : 0 < 2 * Real.pi * ρMat * Δr := by
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  refine mul_lt_mul_of_pos_left ?_ hcoeff
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hne
  have hk₀_lt : r₁ k₀ < r₂ k₀ := lt_of_le_of_ne (hle k₀) hk₀
  refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨k₀, Finset.mem_univ k₀, ?_⟩
  · have hZk : 0 < Z₂ k - Z₁ k := sub_pos.mpr (hZ k)
    have hlin : 2 * r₁ k + Δr ≤ 2 * r₂ k + Δr := by linarith [hle k]
    exact mul_le_mul_of_nonneg_left hlin hZk.le
  · have hZk₀ : 0 < Z₂ k₀ - Z₁ k₀ := sub_pos.mpr (hZ k₀)
    have hlin₀ : 2 * r₁ k₀ + Δr < 2 * r₂ k₀ + Δr := by linarith
    exact mul_lt_mul_of_pos_left hlin₀ hZk₀

/-- Unique global minimization of `windingMassObj` on `feasibleRadiusBox rMin rMax` at
`minRadiusDesign N rMin`. -/
theorem minRadiusDesign_unique_min_windingMassObj {N : ℕ} {ρMat Δr rMin rMax : ℝ}
    (hρ : 0 < ρMat) (hΔr : 0 < Δr) {Z₁ Z₂ : Fin N → ℝ} (hZ : ∀ k, Z₁ k < Z₂ k)
    {r : Fin N → ℝ} (hr : r ∈ feasibleRadiusBox rMin rMax)
    (hne : r ≠ minRadiusDesign N rMin) :
    windingMassObj ρMat Δr Z₁ Z₂ (minRadiusDesign N rMin) < windingMassObj ρMat Δr Z₁ Z₂ r :=
  windingMassObj_strictMono hρ hΔr hZ (fun k ↦ (hr k).1) hne.symm

/-! ### 3. Multi-Objective Pareto Efficiency Theorems -/

/-- Two-criterion TEAM benchmark objective vector `(F₁(r), F₂(r)) ∈ ℝ²` combining field uniformity
discrepancy (`fieldDiscrepancyObj`) and winding mass (`windingMassObj`). -/
@[expose] noncomputable def teamObjectiveVec {N np : ℕ} (hnp : 0 < np) (ρMat : ℝ) {Δr : ℝ}
    (hΔr : 0 < Δr) {Z₁ Z₂ : Fin N → ℝ} (hZ : ∀ k, Z₁ k < Z₂ k) (I μ₀ : ℝ)
    {rMin : ℝ} (hrMin : 0 < rMin) (pts : Fin np → ℝ × ℝ)
    (B₀ : Fin np → EuclideanSpace ℝ (Fin 2)) (r : Fin N → ℝ) : Fin 2 → ℝ :=
  ![fieldDiscrepancyObj hnp hΔr hZ I μ₀ hrMin pts B₀ r, windingMassObj ρMat Δr Z₁ Z₂ r]

theorem teamObjectiveVec_def {N np : ℕ} (hnp : 0 < np) (ρMat : ℝ) {Δr : ℝ}
    (hΔr : 0 < Δr) {Z₁ Z₂ : Fin N → ℝ} (hZ : ∀ k, Z₁ k < Z₂ k) (I μ₀ : ℝ)
    {rMin : ℝ} (hrMin : 0 < rMin) (pts : Fin np → ℝ × ℝ)
    (B₀ : Fin np → EuclideanSpace ℝ (Fin 2)) (r : Fin N → ℝ) :
    teamObjectiveVec hnp ρMat hΔr hZ I μ₀ hrMin pts B₀ r =
      ![fieldDiscrepancyObj hnp hΔr hZ I μ₀ hrMin pts B₀ r, windingMassObj ρMat Δr Z₁ Z₂ r] := rfl

@[simp, grind =]
theorem teamObjectiveVec_apply_zero {N np : ℕ} (hnp : 0 < np) (ρMat : ℝ) {Δr : ℝ}
    (hΔr : 0 < Δr) {Z₁ Z₂ : Fin N → ℝ} (hZ : ∀ k, Z₁ k < Z₂ k) (I μ₀ : ℝ)
    {rMin : ℝ} (hrMin : 0 < rMin) (pts : Fin np → ℝ × ℝ)
    (B₀ : Fin np → EuclideanSpace ℝ (Fin 2)) (r : Fin N → ℝ) :
    teamObjectiveVec hnp ρMat hΔr hZ I μ₀ hrMin pts B₀ r 0 =
      fieldDiscrepancyObj hnp hΔr hZ I μ₀ hrMin pts B₀ r := rfl

@[simp, grind =]
theorem teamObjectiveVec_apply_one {N np : ℕ} (hnp : 0 < np) (ρMat : ℝ) {Δr : ℝ}
    (hΔr : 0 < Δr) {Z₁ Z₂ : Fin N → ℝ} (hZ : ∀ k, Z₁ k < Z₂ k) (I μ₀ : ℝ)
    {rMin : ℝ} (hrMin : 0 < rMin) (pts : Fin np → ℝ × ℝ)
    (B₀ : Fin np → EuclideanSpace ℝ (Fin 2)) (r : Fin N → ℝ) :
    teamObjectiveVec hnp ρMat hΔr hZ I μ₀ hrMin pts B₀ r 1 =
      windingMassObj ρMat Δr Z₁ Z₂ r := rfl

/-- Pareto efficiency (`IsEfficient`) of the minimum-radius boundary design
`minRadiusDesign N rMin` on `feasibleRadiusBox rMin rMax`. -/
theorem minRadiusDesign_isEfficient {N np : ℕ} (hnp : 0 < np) {ρMat Δr : ℝ} (hρ : 0 < ρMat)
    (hΔr : 0 < Δr) {Z₁ Z₂ : Fin N → ℝ} (hZ : ∀ k, Z₁ k < Z₂ k) (I μ₀ : ℝ) {rMin rMax : ℝ}
    (hrMin : 0 < rMin) (hBox : rMin ≤ rMax) (pts : Fin np → ℝ × ℝ)
    (B₀ : Fin np → EuclideanSpace ℝ (Fin 2)) :
    IsEfficient (feasibleRadiusBox rMin rMax)
      (teamObjectiveVec hnp ρMat hΔr hZ I μ₀ hrMin pts B₀) (minRadiusDesign N rMin) := by
  rw [isEfficient_iff_forall_lt]
  refine ⟨minRadiusDesign_mem_feasibleRadiusBox hBox, fun r hr hle i hlt ↦ ?_⟩
  by_cases heq : r = minRadiusDesign N rMin
  · subst heq
    exact lt_irrefl _ hlt
  · have hmass : windingMassObj ρMat Δr Z₁ Z₂ (minRadiusDesign N rMin) <
        windingMassObj ρMat Δr Z₁ Z₂ r :=
      minRadiusDesign_unique_min_windingMassObj hρ hΔr hZ hr heq
    have hle1 : windingMassObj ρMat Δr Z₁ Z₂ r ≤
        windingMassObj ρMat Δr Z₁ Z₂ (minRadiusDesign N rMin) := hle 1
    linarith

/-- Pareto efficiency (`IsEfficient`) of any unique minimizer `rStar ∈ feasibleRadiusBox rMin rMax`
of the field uniformity objective `fieldDiscrepancyObj`. -/
theorem uniqueFieldMinimizer_isEfficient {N np : ℕ} (hnp : 0 < np) (ρMat : ℝ) {Δr : ℝ}
    (hΔr : 0 < Δr) {Z₁ Z₂ : Fin N → ℝ} (hZ : ∀ k, Z₁ k < Z₂ k) (I μ₀ : ℝ) {rMin rMax : ℝ}
    (hrMin : 0 < rMin) (pts : Fin np → ℝ × ℝ) (B₀ : Fin np → EuclideanSpace ℝ (Fin 2))
    {rStar : Fin N → ℝ} (hrStar : rStar ∈ feasibleRadiusBox rMin rMax)
    (hmin : ∀ r ∈ feasibleRadiusBox rMin rMax,
      fieldDiscrepancyObj hnp hΔr hZ I μ₀ hrMin pts B₀ rStar ≤
        fieldDiscrepancyObj hnp hΔr hZ I μ₀ hrMin pts B₀ r)
    (huniq : ∀ r ∈ feasibleRadiusBox rMin rMax,
      fieldDiscrepancyObj hnp hΔr hZ I μ₀ hrMin pts B₀ r ≤
        fieldDiscrepancyObj hnp hΔr hZ I μ₀ hrMin pts B₀ rStar → r = rStar) :
    IsEfficient (feasibleRadiusBox rMin rMax)
      (teamObjectiveVec hnp ρMat hΔr hZ I μ₀ hrMin pts B₀) rStar := by
  rw [isEfficient_iff_forall_lt]
  refine ⟨hrStar, fun r hr hle i hlt ↦ ?_⟩
  have heq : r = rStar := huniq r hr (hle 0)
  subst heq
  exact lt_irrefl _ hlt

/-- Pareto efficiency (`IsEfficient`) of any feasible minimizer `rStar` of a strictly positive
weighted sum $w_1 F_1(r) + w_2 F_2(r)$ ($w_1 > 0$, $w_2 > 0$). -/
theorem weightedSumMinimizer_isEfficient {N np : ℕ} (hnp : 0 < np) (ρMat : ℝ) {Δr : ℝ}
    (hΔr : 0 < Δr) {Z₁ Z₂ : Fin N → ℝ} (hZ : ∀ k, Z₁ k < Z₂ k) (I μ₀ : ℝ) {rMin rMax : ℝ}
    (hrMin : 0 < rMin) (pts : Fin np → ℝ × ℝ) (B₀ : Fin np → EuclideanSpace ℝ (Fin 2))
    {w₁ w₂ : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    {rStar : Fin N → ℝ} (hrStar : rStar ∈ feasibleRadiusBox rMin rMax)
    (hmin : ∀ r ∈ feasibleRadiusBox rMin rMax,
      w₁ * fieldDiscrepancyObj hnp hΔr hZ I μ₀ hrMin pts B₀ rStar +
          w₂ * windingMassObj ρMat Δr Z₁ Z₂ rStar ≤
        w₁ * fieldDiscrepancyObj hnp hΔr hZ I μ₀ hrMin pts B₀ r +
          w₂ * windingMassObj ρMat Δr Z₁ Z₂ r) :
    IsEfficient (feasibleRadiusBox rMin rMax)
      (teamObjectiveVec hnp ρMat hΔr hZ I μ₀ hrMin pts B₀) rStar := by
  refine isEfficient_of_isMinOn_weightedObj (w := ![w₁, w₂]) hrStar
    (fun i ↦ by fin_cases i <;> assumption) fun r hr ↦ ?_
  change weightedObj ![w₁, w₂] (teamObjectiveVec hnp ρMat hΔr hZ I μ₀ hrMin pts B₀) rStar ≤
    weightedObj ![w₁, w₂] (teamObjectiveVec hnp ρMat hΔr hZ I μ₀ hrMin pts B₀) r
  rw [weightedObj_fin_two, weightedObj_fin_two]
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, teamObjectiveVec_apply_zero,
    teamObjectiveVec_apply_one] using hmin r hr

/-! ### 4. Concrete TEAM Benchmark Parameters and Section 5 Reference Solenoid Layout -/

/-- Axial conductor height $1.5\,\mathrm{mm} = 0.0015\,\mathrm{m}$ of each TEAM turn. -/
@[expose] def teamConductorHeight : ℝ := 0.0015

/-- Radial conductor width $1.0\,\mathrm{mm} = 0.001\,\mathrm{m}$ of each TEAM turn. -/
@[expose] def teamConductorWidth : ℝ := 0.001

/-- Strict positivity of `teamConductorWidth`. -/
theorem teamConductorWidth_pos : 0 < teamConductorWidth := by
  dsimp only [teamConductorWidth]
  norm_num

/-- Lower inner-radius bound $r_{\min} = 5\,\mathrm{mm} = 0.005\,\mathrm{m}$. -/
@[expose] def teamRadiusMin : ℝ := 0.005

/-- Strict positivity of `teamRadiusMin`. -/
theorem teamRadiusMin_pos : 0 < teamRadiusMin := by
  dsimp only [teamRadiusMin]
  norm_num

/-- Upper inner-radius bound $r_{\max} = 50\,\mathrm{mm} = 0.050\,\mathrm{m}$. -/
@[expose] def teamRadiusMax : ℝ := 0.050

/-- Prescribed azimuthal current density $J_\varphi = 2\,\mathrm{A/mm^2} = 2 \times 10^6\,
\mathrm{A/m^2}$. -/
@[expose] def teamCurrentDensity : ℝ := 2000000

/-- Total azimuthal current $I = 3\,\mathrm{A}$ carried by each turn of cross section
$1.5\,\mathrm{mm} \times 1.0\,\mathrm{mm}$. -/
@[expose] def teamTurnCurrent : ℝ := 3

/-- Target uniform axial magnetic flux density $B_{0,z} = 2\,\mathrm{mT} = 0.002\,\mathrm{T}$. -/
@[expose] def teamTargetAxialFlux : ℝ := 0.002

/-- Lower axial coordinate $Z_{1,k} = 0.0005 + 0.002 k\,\mathrm{m}$ of upper-half turn
$k \in \mathrm{Fin}\,10$. -/
@[expose] def teamUpperZ₁ (k : Fin 10) : ℝ := 0.0005 + 0.002 * (k : ℝ)

/-- Upper axial coordinate $Z_{2,k} = Z_{1,k} + 0.0015\,\mathrm{m}$ of upper-half turn
$k \in \mathrm{Fin}\,10$. -/
@[expose] def teamUpperZ₂ (k : Fin 10) : ℝ := teamUpperZ₁ k + teamConductorHeight

/-- Strict axial ordering $Z_{1,k} < Z_{2,k}$ for every upper-half turn $k \in \mathrm{Fin}\,10$. -/
theorem teamUpperZ₁_lt_teamUpperZ₂ (k : Fin 10) : teamUpperZ₁ k < teamUpperZ₂ k := by
  dsimp only [teamUpperZ₂, teamConductorHeight]
  linarith

/-- Pairwise disjointness $Z_{2,k} < Z_{1,j}$ for $k < j$ in the 10-turn upper-half stack. -/
theorem teamUpperZ₂_lt_teamUpperZ₁_of_lt {k j : Fin 10} (hkj : k < j) :
    teamUpperZ₂ k < teamUpperZ₁ j := by
  have hk : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hkj
  dsimp only [teamUpperZ₂, teamUpperZ₁, teamConductorHeight]
  linarith

/-- Ten-parameter reference upper-half inner-radius vector (in meters) examined in Section 5 of
`arXiv:2008.06954v1`. -/
@[expose] def teamReferenceRadii : Fin 10 → ℝ :=
  ![0.00808, 0.0149, 0.00674, 0.0167, 0.00545, 0.0106, 0.0117, 0.0111, 0.01369, 0.00619]

/-- Feasibility of `teamReferenceRadii` inside `[teamRadiusMin, teamRadiusMax]`. -/
theorem teamReferenceRadii_mem_feasibleRadiusBox :
    teamReferenceRadii ∈ feasibleRadiusBox teamRadiusMin teamRadiusMax := by
  intro k
  fin_cases k <;>
    dsimp only [teamReferenceRadii, teamRadiusMin, teamRadiusMax] <;>
    norm_num

/-- Strict separation `0.003 < teamReferenceRadii k` confirming that the Section 5 comparison line
$r = 0.003\,\mathrm{m}$ lies strictly inside the central bore of every turn. -/
theorem teamComparisonLine_lt_teamReferenceRadii :
    ∀ k : Fin 10, 0.003 < teamReferenceRadii k := by
  intro k
  fin_cases k <;>
    dsimp only [teamReferenceRadii] <;>
    norm_num

private lemma teamReferenceRadii_lower_bound (k : Fin 10) :
    0.00545 ≤ teamReferenceRadii k := by
  fin_cases k <;>
    dsimp only [teamReferenceRadii] <;>
    norm_num

/-- Exact total conductor volume $(6609 / 10^{10})\pi\,\mathrm{m}^3$ of the 20-turn reference
solenoid assembly. -/
theorem teamReferenceRadii_totalVolume :
    windingMassObj 1 teamConductorWidth teamUpperZ₁ teamUpperZ₂ teamReferenceRadii =
      (6609 / 10000000000 : ℝ) * Real.pi := by
  rw [windingMassObj_eq_affine]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, teamConductorWidth, teamUpperZ₂, teamUpperZ₁,
    teamConductorHeight, teamReferenceRadii, Matrix.cons_val_zero]
  norm_num
  ring

/-- Vanishing of the radial flux density of the 20-turn reference solenoid on the axial midplane
$Z = 0$ for every bore radius $0 \le R < 0.00545\,\mathrm{m}$. -/
theorem teamReferenceRadii_midplane_radial_zero {μ₀ R : ℝ} (hR : 0 ≤ R) (hR₁ : R < 0.00545) :
    designMeridianFlux teamConductorWidth_pos teamUpperZ₁_lt_teamUpperZ₂ teamTurnCurrent μ₀
      teamRadiusMin_pos teamReferenceRadii
      (fun k ↦ (mem_feasibleRadiusBox_iff.mp teamReferenceRadii_mem_feasibleRadiusBox k).1)
      R 0 0 = 0 := by
  rw [designMeridianFlux_apply_zero]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hkR₁ : R < (upperTurnOfRadius teamTurnCurrent teamConductorWidth_pos
      (teamUpperZ₁_lt_teamUpperZ₂ k)
      (lt_of_lt_of_le teamRadiusMin_pos
        (mem_feasibleRadiusBox_iff.mp teamReferenceRadii_mem_feasibleRadiusBox k).1)).R₁ := by
    rw [upperTurnOfRadius_R₁]
    exact lt_of_lt_of_le hR₁ (teamReferenceRadii_lower_bound k)
  exact symmetricTurnMeridianFlux_midplane_zero _ hR hkR₁ μ₀

/-- Strict positivity of the axial magnetic flux density of the 20-turn reference solenoid at the
geometric center $(0, 0)$ whenever $\mu_0 > 0$. -/
theorem teamReferenceRadii_center_axial_pos {μ₀ : ℝ} (hμ₀ : 0 < μ₀) :
    0 < designMeridianFlux teamConductorWidth_pos teamUpperZ₁_lt_teamUpperZ₂ teamTurnCurrent μ₀
      teamRadiusMin_pos teamReferenceRadii
      (fun k ↦ (mem_feasibleRadiusBox_iff.mp teamReferenceRadii_mem_feasibleRadiusBox k).1)
      0 0 1 := by
  rw [designMeridianFlux_apply_one]
  refine Finset.sum_pos (fun k _ ↦ ?_) Finset.univ_nonempty
  refine symmetricTurnMeridianFlux_center_one_pos _ ?_
  rw [upperTurnOfRadius_I]
  dsimp only [teamTurnCurrent]
  positivity

/-! ### 5. Removable-Singularity Counterexample at `R = 0` -/

/-- Unit symmetric circular turn of rectangular meridian cross section $[1, 2] \times [-1, 1]$
carrying unit azimuthal current $I = 1$. -/
@[expose] def unitSymmetricTurn : MassiveCircularTurn where
  R₁ := 1
  R₂ := 2
  Z₁ := -1
  Z₂ := 1
  I := 1
  hR₁ := zero_lt_one
  hR := one_lt_two
  hZ := by norm_num

/-- Removable-singularity discrepancy at $R = 0$: the literal $1/R$ vector-potential formula
evaluates to `0` at $R = 0$ (where $C / 0 = 0$), whereas the true axial magnetic flux density
`unitSymmetricTurn.axialFluxDensity (4 * Real.pi) 0 0` is strictly positive. -/
theorem potentialFormula_zero_radius_discrepancy :
    (unitSymmetricTurn.coilConstant (4 * Real.pi) / 0) *
        (∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ r in (1 : ℝ)..2, ∫ z in (-1 : ℝ)..1,
          axialPotentialIntegrand r 0 φ z 0) = 0 ∧
      0 < unitSymmetricTurn.axialFluxDensity (4 * Real.pi) 0 0 := by
  refine ⟨by simp only [div_zero, zero_mul], ?_⟩
  refine unitSymmetricTurn.axialFluxDensity_zero_obs_pos ?_ 0
  have hpi : 0 < Real.pi := Real.pi_pos
  dsimp only [unitSymmetricTurn]
  positivity

end Papers.arxiv_2008_06954

end
