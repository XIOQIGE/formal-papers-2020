module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. S. Matveev, V. V. Magerkin, "Robotic
   Following of Flexible Extended Objects: Relevant Technical Facts on the Kinematics of a
   Moving Continuum", arXiv:2012.13240 (v1), https://arxiv.org/abs/2012.13240. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_13240.Section1.CurveKinematics

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Section 1 Robot Kinematics Relative to Moving Planar Curves (`lem.prrp`, `lem.supplmat`)

This module formalizes the single-robot projection regularity and moving-frame kinematic
identities of Section 1 (`sec1`) of Matveev and Magerkin (`arXiv:2012.13240v1`), lines 187--192,
262, and 499--671 of `tech.tex`.

## Main declarations

* `IsW21Loc`, `IsPlanarRobot`: local Sobolev regularity `W^{2,1}_{loc}(Δ → F)` (`tech.tex` line
  262) and double-integrator planar robot trajectories (`\eqref{1}`, `tech.tex` lines 189--190,
  501).
* `robotProj`, `robotSignedDist`, `projTangentialSpeed`, `robotVelTan`, `robotVelNorm`,
  `robotAccelTan`, `robotAccelNorm`: projected position `ϱ_i(t)`, signed distance `d_i(t)`,
  projection tangential speed `\st_i`, and tangential/normal components of robot velocity and
  acceleration.
* `angularVel_eq_inner_arcDeriv`, `hasDerivAt_unitTangent_proj_time`,
  `hasDerivAt_unitNormal_proj_time`, `arcDeriv_velNormal_eq_angularVel`, `curvRate_eq`,
  `hasDerivAt_velNormal_proj_time`: explicit formulas for `ω`, `℘`, and projected
  frame/normal-velocity derivatives.
* `isW21Loc_robotProj`, `isW21Loc_robotSignedDist`, `hasDerivAt_robotProj_sub_curveProj`,
  `inner_deriv_robotProj_unitNormal`, `hasDerivAt_unitTangent_robotProj`,
  `hasDerivAt_unitNormal_robotProj`, `hasDerivAt_curveVelNormal_robotProj`, `thm_prrp`: Theorem
  `lem.prrp` (`\eqref{tan.vel1}`--`\eqref{dot.ln}`, `tech.tex` lines 502--536).
* `robotVel_eq_frame`, `deriv_robotSignedDist_eq`, `projTangentialSpeed_eq`,
  `angularVel_add_curv_mul_projTangentialSpeed`, `projTangentialSpeed_eq_sub`,
  `hasDerivAt_deriv_robotSignedDist`, `hasDerivAt_robotVelTan`, `hasDerivAt_robotVelNorm`,
  `hasDerivAt_angularVel_robotProj`, `hasDerivAt_signedCurv_robotProj`, `thm_supplmat`: Theorem
  `lem.supplmat` (`\eqref{vel}`--`\eqref{dot.omega}`, `tech.tex` lines 595--621).

## Source correspondence

* `tech.tex` (`sec1`, lines 187--192, 262, 499--671): `\eqref{1}`,
  `lem.prrp`, `\eqref{tan.vel1}`, `\eqref{tan.vel}`, `\eqref{tan.vel3}`, `\eqref{dot.ln}`,
  `lem.supplmat`, `\eqref{vel}`, `\eqref{accel.norm}`, `\eqref{accekl.tau}`,
  `\eqref{accekl.n}`, `\eqref{dot.omega}`, and `\eqref{sprime0}`--`\eqref{sprime2}`.
-/

public section

namespace Papers.arxiv_2012_13240

open Filter MeasureTheory Metric Set Topology
open scoped Real InnerProductSpace EuclideanSpace Interval

/-! ### Local Sobolev Space `W^{2,1}_{loc}` and Planar Robot Trajectories -/

/-- Local Sobolev regularity `W^{2,1}_{loc}(Δ → F)` (`tech.tex` line 262): `g` is differentiable
on `Δ`, and on every compact subinterval `[a, b] ⊆ Δ`, `deriv g` is the antiderivative of
`deriv (deriv g)`. -/
def IsW21Loc {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Δ : Set ℝ) (g : ℝ → F) : Prop :=
  DifferentiableOn ℝ g Δ ∧
    ∀ a b : ℝ, a ≤ b → Set.Icc a b ⊆ Δ →
      IntervalIntegrable (deriv g) volume a b ∧
      IntervalIntegrable (deriv (deriv g)) volume a b ∧
      ∀ t ∈ Set.Icc a b, deriv g t - deriv g a = ∫ s in a..t, deriv (deriv g) s

theorem IsW21Loc.continuousOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Δ : Set ℝ} {g : ℝ → F} (hg : IsW21Loc Δ g) : ContinuousOn g Δ :=
  hg.1.continuousOn

theorem IsW21Loc.differentiableAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Δ : Set ℝ} (hΔ : IsOpen Δ) {g : ℝ → F} (hg : IsW21Loc Δ g) {t : ℝ} (ht : t ∈ Δ) :
    DifferentiableAt ℝ g t :=
  (hg.1 t ht).differentiableAt (hΔ.mem_nhds ht)

theorem IsW21Loc.absolutelyContinuousOnInterval_deriv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {Δ : Set ℝ} {g : ℝ → F} (hg : IsW21Loc Δ g) {a b : ℝ}
    (hab : a ≤ b) (hsub : Set.Icc a b ⊆ Δ) :
    AbsolutelyContinuousOnInterval (deriv g) a b := by
  obtain ⟨_, hi2, hftc⟩ := hg.2 a b hab hsub
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ deriv g a) a b :=
    (contDiffOn_const (c := deriv g a)).absolutelyContinuousOnInterval
  have hac : AbsolutelyContinuousOnInterval (fun t ↦ deriv g a + ∫ s in a..t, deriv (deriv g) s)
      a b :=
    hconst.add (hi2.absolutelyContinuousOnInterval_intervalIntegral' (left_mem_uIcc))
  refine hac.congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le hab] at ht
  dsimp only
  rw [← hftc t ht, add_sub_cancel]

theorem IsW21Loc.continuousOn_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Δ : Set ℝ} (hΔ : IsOpen Δ) {g : ℝ → F} (hg : IsW21Loc Δ g) :
    ContinuousOn (deriv g) Δ := by
  intro t ht
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hΔ t ht
  have hsub : Set.Icc (t - r / 2) (t + r / 2) ⊆ Δ := fun s hs ↦ hr_sub <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hc := (hg.absolutelyContinuousOnInterval_deriv (by linarith) hsub).continuousOn
  rw [Set.uIcc_of_le (by linarith)] at hc
  exact (hc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))).continuousWithinAt

theorem IsW21Loc.contDiffOn_one {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Δ : Set ℝ} (hΔ : IsOpen Δ) {g : ℝ → F} (hg : IsW21Loc Δ g) :
    ContDiffOn ℝ 1 g Δ := by
  rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 by norm_num,
    contDiffOn_succ_iff_fderiv_of_isOpen hΔ, contDiffOn_zero]
  refine ⟨hg.1, by simp, ?_⟩
  have hfd : fderiv ℝ g = fun t ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (deriv g t) :=
    funext fun t ↦ ContinuousLinearMap.ext fun u ↦ by
      simp [fderiv_eq_smul_deriv]
  rw [hfd]
  exact (ContinuousLinearMap.smulRightL ℝ ℝ F (1 : ℝ →L[ℝ] ℝ)).continuous.comp_continuousOn
    (hg.continuousOn_deriv hΔ)

theorem IsW21Loc.absolutelyContinuousOnInterval {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {Δ : Set ℝ} (hΔ : IsOpen Δ) {g : ℝ → F} (hg : IsW21Loc Δ g) {a b : ℝ}
    (hab : a ≤ b) (hsub : Set.Icc a b ⊆ Δ) :
    AbsolutelyContinuousOnInterval g a b := by
  have hsub' : Set.uIcc a b ⊆ Δ := Set.uIcc_of_le hab ▸ hsub
  exact ((hg.contDiffOn_one hΔ).mono hsub').absolutelyContinuousOnInterval

theorem IsW21Loc.ae_differentiableAt_deriv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {Δ : Set ℝ} (hΔ : IsOpen Δ) {g : ℝ → F}
    (hg : IsW21Loc Δ g) :
    ∀ᵐ t ∂volume, t ∈ Δ → DifferentiableAt ℝ (deriv g) t := by
  let S : Set (ℚ × ℚ) := {p | (p.1 : ℝ) < p.2 ∧ Set.Icc (p.1 : ℝ) p.2 ⊆ Δ}
  have hS_ct : S.Countable := Set.to_countable S
  have hS_ae : ∀ p ∈ S,
      ∀ᵐ t ∂volume, t ∈ Set.uIcc (p.1 : ℝ) p.2 → DifferentiableAt ℝ (deriv g) t := fun p hp ↦
    (hg.absolutelyContinuousOnInterval_deriv
      hp.1.le hp.2).boundedVariationOn.ae_differentiableAt_of_mem_uIcc
  filter_upwards [(ae_ball_iff hS_ct).mpr hS_ae] with t ht htΔ
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hΔ t htΔ
  obtain ⟨q₁, hq₁a, hq₁b⟩ := exists_rat_btwn (show t - r / 2 < t by linarith)
  obtain ⟨q₂, hq₂a, hq₂b⟩ := exists_rat_btwn (show t < t + r / 2 by linarith)
  have hp : (q₁, q₂) ∈ S := ⟨hq₁b.trans hq₂a, fun s hs ↦ hr_sub <| by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
  refine ht (q₁, q₂) hp ?_
  rw [Set.uIcc_of_le (hq₁b.le.trans hq₂a.le)]
  exact ⟨hq₁b.le, hq₂a.le⟩

theorem IsW21Loc.of_absolutelyContinuousOnInterval_deriv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {Δ : Set ℝ} {g : ℝ → F}
    (hd : DifferentiableOn ℝ g Δ)
    (hac : ∀ a b : ℝ, a ≤ b → Set.Icc a b ⊆ Δ → AbsolutelyContinuousOnInterval (deriv g) a b) :
    IsW21Loc Δ g := by
  refine ⟨hd, fun a b hab hsub ↦ ?_⟩
  have h := hac a b hab hsub
  refine ⟨h.continuousOn.intervalIntegrable,
    h.intervalIntegrable_deriv_of_finiteDimensional, fun t ht ↦ ?_⟩
  have hsub_t : Set.uIcc a t ⊆ Set.uIcc a b := by
    rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le hab]
    exact Set.Icc_subset_Icc_right ht.2
  exact (h.mono hsub_t).integral_deriv_eq_sub_of_finiteDimensional.symm

theorem IsW21Loc.id (Δ : Set ℝ) : IsW21Loc Δ (_root_.id : ℝ → ℝ) := by
  refine ⟨differentiableOn_id, fun a b _ _ ↦ ?_⟩
  have hd : deriv (_root_.id : ℝ → ℝ) = fun _ ↦ (1 : ℝ) := funext fun x ↦ deriv_id x
  refine ⟨?_, ?_, fun t _ ↦ ?_⟩
  · rw [hd]; exact continuous_const.intervalIntegrable a b
  · rw [hd]; simp
  · rw [hd]; simp

theorem IsW21Loc.prodMk {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [FiniteDimensional ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
    {Δ : Set ℝ} (hΔ : IsOpen Δ) {g₁ : ℝ → F₁} {g₂ : ℝ → F₂}
    (hg₁ : IsW21Loc Δ g₁) (hg₂ : IsW21Loc Δ g₂) :
    IsW21Loc Δ (fun t ↦ (g₁ t, g₂ t)) := by
  refine IsW21Loc.of_absolutelyContinuousOnInterval_deriv
    (hg₁.1.prodMk hg₂.1) fun a b hab hsub ↦ ?_
  have hd_eq : ∀ t ∈ Δ, deriv (fun s ↦ (g₁ s, g₂ s)) t = (deriv g₁ t, deriv g₂ t) := fun t ht ↦ by
    have hfd := ((hg₁.differentiableAt hΔ ht).hasFDerivAt.prodMk
      (hg₂.differentiableAt hΔ ht).hasFDerivAt).fderiv
    change fderiv ℝ (fun s ↦ (g₁ s, g₂ s)) t 1 = (fderiv ℝ g₁ t 1, fderiv ℝ g₂ t 1)
    rw [hfd]; rfl
  have hac1 := hg₁.absolutelyContinuousOnInterval_deriv hab hsub
  have hac2 := hg₂.absolutelyContinuousOnInterval_deriv hab hsub
  refine (hac1.prodMk hac2).congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le hab] at ht
  exact (hd_eq t (hsub ht)).symm

/-- Composition of a `W^{2,1}_{loc}` curve with a `C²` map on an open set preserves
`W^{2,1}_{loc}`. -/
theorem IsW21Loc.comp_contDiffOn {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {Δ : Set ℝ} (hΔ : IsOpen Δ) {U : Set E} (hU : IsOpen U) {g : ℝ → E}
    (hg : IsW21Loc Δ g) (hmap : Set.MapsTo g Δ U) {φ : E → G} (hφ : ContDiffOn ℝ 2 φ U) :
    IsW21Loc Δ (φ ∘ g) := by
  have hd_at : ∀ t ∈ Δ, HasDerivAt (φ ∘ g) (fderiv ℝ φ (g t) (deriv g t)) t := fun t ht ↦
    ((hφ.contDiffAt (hU.mem_nhds (hmap ht))).differentiableAt
      two_ne_zero).hasFDerivAt.comp_hasDerivAt
      t (hg.differentiableAt hΔ ht).hasDerivAt
  refine IsW21Loc.of_absolutelyContinuousOnInterval_deriv
    (fun t ht ↦ (hd_at t ht).differentiableAt.differentiableWithinAt) fun a b hab hsub ↦ ?_
  let γ : ℝ → E × E := fun t ↦ (g t, deriv g t)
  have hγ_ac : AbsolutelyContinuousOnInterval γ a b :=
    (hg.absolutelyContinuousOnInterval hΔ hab hsub).prodMk
      (hg.absolutelyContinuousOnInterval_deriv hab hsub)
  let ψ : E × E → G := fun p ↦ fderiv ℝ φ p.1 p.2
  have hψ_cd : ContDiffOn ℝ 1 ψ (U ×ˢ Set.univ) := by
    have h1 : ContDiffOn ℝ 1 (fderiv ℝ φ) U :=
      ((contDiffOn_succ_iff_fderiv_of_isOpen hU).mp hφ).2.2
    exact (h1.comp contDiffOn_fst fun p (hp : p ∈ U ×ˢ Set.univ) ↦ hp.1).clm_apply contDiffOn_snd
  have hcomp_ac : AbsolutelyContinuousOnInterval (ψ ∘ γ) a b := by
    refine hγ_ac.comp_of_contDiffAt ?_
    rintro _ ⟨t, ht, rfl⟩
    rw [Set.uIcc_of_le hab] at ht
    exact hψ_cd.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hmap (hsub ht), trivial⟩)
  refine hcomp_ac.congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le hab] at ht
  exact (hd_at t (hsub ht)).deriv.symm

/-- Double-integrator planar robot trajectory `r_i ∈ W^{2,1}_{loc}(Δ → ℝ²)` (`\eqref{1}`,
`tech.tex` lines 189--190, 501). -/
def IsPlanarRobot (Δ : Set ℝ) (r : ℝ → E2) : Prop :=
  IsW21Loc Δ r

theorem isPlanarRobot_def (Δ : Set ℝ) (r : ℝ → E2) :
    IsPlanarRobot Δ r ↔ IsW21Loc Δ r := Iff.rfl

/-! ### Robot-Relative Kinematic Quantities (`tech.tex` lines 220--229, 597--598) -/

/-- Projected position `ϱ_i(t) = π[r_i(t), t]` of robot `r` onto `Γ(t)`. -/
noncomputable def robotProj (S : MovingCurveSystem) (r : ℝ → E2) (t : ℝ) : E2 :=
  curveProj S (r t) t

theorem robotProj_def (S : MovingCurveSystem) (r : ℝ → E2) (t : ℝ) :
    robotProj S r t = curveProj S (r t) t := by rfl

theorem robotProj_mem_curve (S : MovingCurveSystem) (r : ℝ → E2) (t : ℝ) :
    robotProj S r t ∈ curve S t :=
  curveProj_mem_curve S (r t) t

/-- Signed distance `d_i(t) = d[r_i(t), t]` from robot `r` to `Γ(t)`. -/
noncomputable def robotSignedDist (S : MovingCurveSystem) (r : ℝ → E2) (t : ℝ) : ℝ :=
  signedDist S (r t) t

theorem robotSignedDist_def (S : MovingCurveSystem) (r : ℝ → E2) (t : ℝ) :
    robotSignedDist S r t = signedDist S (r t) t := by rfl

/-- Tangential speed `\st_i(t) = ⟪\dot{ϱ}_i(t), τ[ϱ_i(t), t]⟫` of the projection `ϱ_i(t)`. -/
noncomputable def projTangentialSpeed (S : MovingCurveSystem) (r : ℝ → E2) (t : ℝ) : ℝ :=
  ⟪deriv (robotProj S r) t, unitTangent S (robotProj S r t) t⟫_ℝ

theorem projTangentialSpeed_def (S : MovingCurveSystem) (r : ℝ → E2) (t : ℝ) :
    projTangentialSpeed S r t =
      ⟪deriv (robotProj S r) t, unitTangent S (robotProj S r t) t⟫_ℝ := by rfl

/-- Tangential velocity component `v_{i,τ}(t) = ⟪\dot{r}_i(t), τ[ϱ_i(t), t]⟫`. -/
noncomputable def robotVelTan (S : MovingCurveSystem) (r : ℝ → E2) (t : ℝ) : ℝ :=
  ⟪deriv r t, unitTangent S (robotProj S r t) t⟫_ℝ

/-- Normal velocity component `v_{i,n}(t) = ⟪\dot{r}_i(t), n[ϱ_i(t), t]⟫`. -/
noncomputable def robotVelNorm (S : MovingCurveSystem) (r : ℝ → E2) (t : ℝ) : ℝ :=
  ⟪deriv r t, unitNormal S (robotProj S r t) t⟫_ℝ

/-- Tangential acceleration component `a_{i,τ}(t) = ⟪\ddot{r}_i(t), τ[ϱ_i(t), t]⟫`. -/
noncomputable def robotAccelTan (S : MovingCurveSystem) (r : ℝ → E2) (t : ℝ) : ℝ :=
  ⟪deriv (deriv r) t, unitTangent S (robotProj S r t) t⟫_ℝ

/-- Normal acceleration component `a_{i,n}(t) = ⟪\ddot{r}_i(t), n[ϱ_i(t), t]⟫`. -/
noncomputable def robotAccelNorm (S : MovingCurveSystem) (r : ℝ → E2) (t : ℝ) : ℝ :=
  ⟪deriv (deriv r) t, unitNormal S (robotProj S r t) t⟫_ℝ

/-! ### Explicit Formulas for `ω`, `℘`, and Projected Time Derivatives -/

/-- Angular velocity formula `ω(ϱ, t) = ⟪n, V'_ϱ⟫ - κ V_τ` (`rate.str`, `tech.tex` line 378). -/
theorem angularVel_eq_inner_arcDeriv (S : MovingCurveSystem) {t : ℝ} {ϱ : E2}
    (hϱ : ϱ ∈ curve S t) :
    angularVel S ϱ t =
      ⟪unitNormal S ϱ t, arcDeriv S (fun q ↦ curveVel S q t) ϱ t⟫_ℝ -
        signedCurv S ϱ t * ⟪curveVel S ϱ t, unitTangent S ϱ t⟫_ℝ := by
  rw [angularVel_def]
  have hd : HasDerivAt (fun θ ↦ unitTangent S (curveProj S ϱ (t + θ)) (t + θ))
      ((⟪unitNormal S ϱ t, arcDeriv S (fun q ↦ curveVel S q t) ϱ t⟫_ℝ -
        signedCurv S ϱ t * ⟪curveVel S ϱ t, unitTangent S ϱ t⟫_ℝ) •
        unitNormal S ϱ t) 0 := by
    have h0 : HasDerivAt (fun θ : ℝ ↦ t + θ) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add t
    have h1 : HasDerivAt (fun u ↦ unitTangent S (curveProj S ϱ u) u)
        ((⟪unitNormal S ϱ t, arcDeriv S (fun q ↦ curveVel S q t) ϱ t⟫_ℝ -
          signedCurv S ϱ t * ⟪curveVel S ϱ t, unitTangent S ϱ t⟫_ℝ) •
          unitNormal S ϱ t) (t + 0) := by
      simpa using hasDerivAt_unitTangent_proj_time_explicit S hϱ
    simpa [Function.comp_def] using h1.scomp (0 : ℝ) h0
  rw [hd.deriv, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_unitNormal, one_pow, mul_one]

/-- Time derivative of `θ ↦ τ(π(ϱ, θ), θ)` written via `angularVel`. -/
theorem hasDerivAt_unitTangent_proj_time (S : MovingCurveSystem) {t : ℝ} {ϱ : E2}
    (hϱ : ϱ ∈ curve S t) :
    HasDerivAt (fun θ ↦ unitTangent S (curveProj S ϱ θ) θ)
      (angularVel S ϱ t • unitNormal S ϱ t) t := by
  rw [angularVel_eq_inner_arcDeriv S hϱ]
  exact hasDerivAt_unitTangent_proj_time_explicit S hϱ

/-- Time derivative of `θ ↦ n(π(ϱ, θ), θ)` written via `angularVel`. -/
theorem hasDerivAt_unitNormal_proj_time (S : MovingCurveSystem) {t : ℝ} {ϱ : E2}
    (hϱ : ϱ ∈ curve S t) :
    HasDerivAt (fun θ ↦ unitNormal S (curveProj S ϱ θ) θ)
      (-(angularVel S ϱ t) • unitTangent S ϱ t) t := by
  rw [angularVel_eq_inner_arcDeriv S hϱ]
  exact hasDerivAt_unitNormal_proj_time_explicit S hϱ

/-- Arc-length derivative `(V_n)'_ϱ = ⟪V'_ϱ, n⟫ - κ V_τ = ω` (`dif.vn`, `rate.str`,
`tech.tex` lines 378, 424). -/
theorem arcDeriv_velNormal_eq_angularVel (S : MovingCurveSystem) {t : ℝ} {ϱ : E2}
    (hϱ : ϱ ∈ curve S t) :
    arcDeriv S (fun q ↦ ⟪curveVel S q t, unitNormal S q t⟫_ℝ) ϱ t = angularVel S ϱ t := by
  rw [arcDeriv_velNormal S hϱ, angularVel_eq_inner_arcDeriv S hϱ,
    real_inner_comm (unitNormal S ϱ t) (arcDeriv S (fun q ↦ curveVel S q t) ϱ t)]

/-- Curvature rate `℘(ϱ, t)` (`tech.tex` line 245) equals
`deriv (fun θ ↦ signedCurv S (curveProj S ϱ θ) θ) t`. -/
theorem curvRate_eq (S : MovingCurveSystem) (ϱ : E2) (t : ℝ) :
    curvRate S ϱ t = deriv (fun θ ↦ signedCurv S (curveProj S ϱ θ) θ) t := by
  rw [curvRate_def, deriv_comp_const_add (fun u ↦ signedCurv S (curveProj S ϱ u) u) t 0, add_zero]

/-- Normal velocity derivative along `π(ϱ, ·)` written via `angularVel` (`vn.pror`). -/
theorem hasDerivAt_velNormal_proj_time (S : MovingCurveSystem) {t : ℝ} {ϱ : E2}
    (hϱ : ϱ ∈ curve S t) :
    HasDerivAt (fun θ ↦ ⟪curveVel S (curveProj S ϱ θ) θ, unitNormal S (curveProj S ϱ θ) θ⟫_ℝ)
      (⟪deriv (fun θ ↦ curveVel S (paramCurve S θ (paramPreimage S ϱ t)) θ) t,
          unitNormal S ϱ t⟫_ℝ -
        (2 * angularVel S ϱ t * ⟪curveVel S ϱ t, unitTangent S ϱ t⟫_ℝ +
          signedCurv S ϱ t * ⟪curveVel S ϱ t, unitTangent S ϱ t⟫_ℝ ^ 2)) t := by
  rw [angularVel_eq_inner_arcDeriv S hϱ]
  exact thm_velNormal_proj_time_deriv S hϱ

/-! ### Theorem `lem.prrp`: Regularity and Kinematics of Robot Projection -/

/-- Whenever a planar robot moves in `Z_op`, its projection `ϱ_i(t)` is of class `W^{2,1}_{loc}`
(`lem.prrp`, `tech.tex` line 504). -/
theorem isW21Loc_robotProj {S : MovingCurveSystem} {dMin dMax : ℝ}
    (hF : AssFocal S dMin dMax) {Δ : Set ℝ} (hΔ : IsOpen Δ) {r : ℝ → E2}
    (hr : IsPlanarRobot Δ r) (hop : ∀ t ∈ Δ, (r t, t) ∈ OpZone S dMin dMax) :
    IsW21Loc Δ (robotProj S r) := by
  have hp : IsW21Loc Δ (fun t ↦ (r t, t)) := hr.prodMk hΔ (IsW21Loc.id Δ)
  exact hp.comp_contDiffOn hΔ (isOpen_opZone S dMin dMax) hop (hF.contDiffOn_curveProj_opZone)

/-- Whenever a planar robot moves in `Z_op`, its signed distance `d_i(t)` is of class
`W^{2,1}_{loc}` (`lem.prrp`, `tech.tex` line 504). -/
theorem isW21Loc_robotSignedDist {S : MovingCurveSystem} {dMin dMax : ℝ}
    (hF : AssFocal S dMin dMax) {Δ : Set ℝ} (hΔ : IsOpen Δ) {r : ℝ → E2}
    (hr : IsPlanarRobot Δ r) (hop : ∀ t ∈ Δ, (r t, t) ∈ OpZone S dMin dMax) :
    IsW21Loc Δ (robotSignedDist S r) := by
  have hp : IsW21Loc Δ (fun t ↦ (r t, t)) := hr.prodMk hΔ (IsW21Loc.id Δ)
  exact hp.comp_contDiffOn hΔ (isOpen_opZone S dMin dMax) hop (hF.contDiffOn_signedDist_opZone)

private lemma paramSignedSpeed_eq_mul_norm (S : MovingCurveSystem) (t s : ℝ) :
    paramSignedSpeed S t s = curveParamBeta S * ‖deriv (paramCurve S t) s‖ := by
  have h1 := deriv_paramCurve_eq_smul_unitTangentParam S t s
  rw [unitTangentParam_def, EuclideanGeometry.planarUnitTangent_def, smul_smul, smul_smul] at h1
  have hn : ‖deriv (paramCurve S t) s‖ ≠ 0 := norm_ne_zero_iff.mpr (deriv_paramCurve_ne_zero S t s)
  have hsc : paramSignedSpeed S t s * curveParamBeta S * ‖deriv (paramCurve S t) s‖⁻¹ = 1 := by
    have heq : (paramSignedSpeed S t s * curveParamBeta S * ‖deriv (paramCurve S t) s‖⁻¹ - 1) •
        deriv (paramCurve S t) s = 0 := by
      rw [sub_smul, one_smul]; exact sub_eq_zero.mpr h1.symm
    rcases smul_eq_zero.mp heq with h | h
    · exact sub_eq_zero.mp h
    · exact False.elim (deriv_paramCurve_ne_zero S t s h)
  calc paramSignedSpeed S t s
      = (paramSignedSpeed S t s * curveParamBeta S * ‖deriv (paramCurve S t) s‖⁻¹) *
          (curveParamBeta S * ‖deriv (paramCurve S t) s‖) := by
        have hsq : curveParamBeta S * curveParamBeta S = 1 := curveParamBeta_mul_self S
        calc paramSignedSpeed S t s
            = paramSignedSpeed S t s * ((curveParamBeta S * curveParamBeta S) *
                (‖deriv (paramCurve S t) s‖⁻¹ * ‖deriv (paramCurve S t) s‖)) := by
              rw [hsq, inv_mul_cancel₀ hn, mul_one, mul_one]
          _ = (paramSignedSpeed S t s * curveParamBeta S * ‖deriv (paramCurve S t) s‖⁻¹) *
                (curveParamBeta S * ‖deriv (paramCurve S t) s‖) := by ring
    _ = curveParamBeta S * ‖deriv (paramCurve S t) s‖ := by rw [hsc, one_mul]

private lemma deriv_paramCurve_time_eq_curveVel (S : MovingCurveSystem) (t s : ℝ) :
    deriv (fun θ ↦ paramCurve S θ s) t = curveVel S (paramCurve S t s) t := by
  have hf := hasDerivAt_curveFlow (S := S) (t := t) (θ := t) (paramCurve_mem_curve S t s)
  have hfun : (fun u ↦ curveFlow S u t (paramCurve S t s)) = fun u ↦ paramCurve S u s :=
    funext fun u ↦ curveFlow_paramCurve S u t s
  rw [hfun, curveFlow_paramCurve] at hf
  exact hf.deriv

private lemma hasDerivAt_twoVar_chain {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (F : ℝ × ℝ → G) {t u₀ u' : ℝ} (hF : DifferentiableAt ℝ F (t, u₀))
    {u : ℝ → ℝ} (hu0 : u t = u₀) (hu : HasDerivAt u u' t) :
    HasDerivAt (fun θ ↦ F (θ, u θ))
      (fderiv ℝ F (t, u₀) ((1 : ℝ), (0 : ℝ)) + u' • fderiv ℝ F (t, u₀) ((0 : ℝ), (1 : ℝ))) t := by
  have hd : DifferentiableAt ℝ F (t, u t) := by rw [hu0]; exact hF
  have hpair : HasDerivAt (fun θ : ℝ ↦ (θ, u θ)) ((1 : ℝ), u') t := (hasDerivAt_id t).prodMk hu
  have hc := hd.hasFDerivAt.comp_hasDerivAt t hpair
  have hvec : ((1 : ℝ), u') = (1 : ℝ) • ((1 : ℝ), (0 : ℝ)) + u' • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  refine hc.congr_deriv ?_
  rw [hu0, hvec, map_add, map_smul, map_smul, one_smul]

private lemma partial_time_paramCurve (S : MovingCurveSystem) {t : ℝ} {ϱ : E2}
    (hϱ : ϱ ∈ curve S t) :
    fderiv ℝ (Function.uncurry (paramCurve S)) (t, paramPreimage S ϱ t) ((1 : ℝ), (0 : ℝ)) =
      curveVel S ϱ t := by
  set u₀ := paramPreimage S ϱ t
  have hγu₀ : paramCurve S t u₀ = ϱ := paramCurve_paramPreimage hϱ
  have hline : HasDerivAt (fun θ : ℝ ↦ (θ, u₀)) ((1 : ℝ), (0 : ℝ)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t u₀)
  have hd0 : DifferentiableAt ℝ (Function.uncurry (paramCurve S)) (t, u₀) :=
    ((contDiff_paramCurve S).differentiable (by decide)) (t, u₀)
  rw [← (hd0.hasFDerivAt.comp_hasDerivAt t hline).deriv]
  change deriv (fun θ ↦ Function.uncurry (paramCurve S) (θ, u₀)) t = curveVel S ϱ t
  have hvel : (fun θ ↦ Function.uncurry (paramCurve S) (θ, u₀)) =
      fun θ ↦ curveFlow S θ t ϱ := funext fun θ ↦ by
    change paramCurve S θ u₀ = curveFlow S θ t ϱ
    rw [← hγu₀, curveFlow_paramCurve]
  rw [hvel, (hasDerivAt_curveFlow hϱ).deriv, curveFlow_self hϱ]

private lemma partial_space_paramCurve (S : MovingCurveSystem) {t : ℝ} {ϱ : E2}
    (hϱ : ϱ ∈ curve S t) :
    fderiv ℝ (Function.uncurry (paramCurve S)) (t, paramPreimage S ϱ t) ((0 : ℝ), (1 : ℝ)) =
      paramSignedSpeed S t (paramPreimage S ϱ t) • unitTangent S ϱ t := by
  set u₀ := paramPreimage S ϱ t
  have hγu₀ : paramCurve S t u₀ = ϱ := paramCurve_paramPreimage hϱ
  have hline : HasDerivAt (fun s : ℝ ↦ (t, s)) ((0 : ℝ), (1 : ℝ)) u₀ :=
    (hasDerivAt_const u₀ t).prodMk (hasDerivAt_id u₀)
  have hd0 : DifferentiableAt ℝ (Function.uncurry (paramCurve S)) (t, u₀) :=
    ((contDiff_paramCurve S).differentiable (by decide)) (t, u₀)
  rw [← (hd0.hasFDerivAt.comp_hasDerivAt u₀ hline).deriv]
  change deriv (paramCurve S t) u₀ = _
  rw [deriv_paramCurve_eq_smul_unitTangentParam, ← hγu₀, unitTangent_paramCurve]

private lemma exists_projParamLift_at_pt (S : MovingCurveSystem) {t : ℝ} {ϱ : E2}
    (hϱ : ϱ ∈ curve S t) :
    ∃ u_lift : E2 × ℝ → ℝ,
      u_lift (ϱ, t) = paramPreimage S ϱ t ∧
      (∀ᶠ θ : ℝ in 𝓝 t, curveProj S ϱ θ = paramCurve S θ (u_lift (ϱ, θ))) ∧
      HasDerivAt (fun θ ↦ u_lift (ϱ, θ))
        (-⟪curveVel S ϱ t, unitTangent S ϱ t⟫_ℝ /
          paramSignedSpeed S t (paramPreimage S ϱ t)) t := by
  set u₀ := paramPreimage S ϱ t
  have hγu₀ : paramCurve S t u₀ = ϱ := paramCurve_paramPreimage hϱ
  obtain ⟨u_lift, hu0, hu_cd, hu_eq⟩ := exists_contDiffAt_projParamLift S t u₀
  rw [hγu₀] at hu0 hu_cd hu_eq
  have ht_tend : Tendsto (fun θ : ℝ ↦ (ϱ, θ)) (𝓝 t) (𝓝 (ϱ, t)) :=
    (continuous_const.prodMk continuous_id).continuousAt.tendsto
  have hproj_ev := ht_tend.eventually hu_eq
  have hu_cd1 : ContDiffAt ℝ 1 u_lift (ϱ, t) := hu_cd.of_le (by norm_num)
  have hα_cd : ContDiffAt ℝ 1 (fun θ ↦ u_lift (ϱ, θ)) t :=
    hu_cd1.comp t (contDiffAt_const.prodMk contDiffAt_id)
  have hα_d := (hα_cd.differentiableAt one_ne_zero).hasDerivAt
  have hpc_lift := hasDerivAt_twoVar_chain (Function.uncurry (paramCurve S))
    (((contDiff_paramCurve S).differentiable (by decide)) (t, u₀)) hu0 hα_d
  rw [partial_time_paramCurve S hϱ, partial_space_paramCurve S hϱ] at hpc_lift
  have hpc_d := (hpc_lift.congr_of_eventuallyEq hproj_ev).unique (thm_proj_time_deriv S hϱ)
  have hτ_inner := congrArg (fun w ↦ ⟪w, unitTangent S ϱ t⟫_ℝ) hpc_d
  simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_unitTangent,
    one_pow, mul_one, inner_unitNormal_unitTangent, mul_zero] at hτ_inner
  have hu_deriv : deriv (fun θ ↦ u_lift (ϱ, θ)) t =
      -⟪curveVel S ϱ t, unitTangent S ϱ t⟫_ℝ / paramSignedSpeed S t u₀ := by
    rw [eq_div_iff (paramSignedSpeed_ne_zero S t u₀)]; linarith
  exact ⟨u_lift, hu0, hproj_ev, hu_deriv ▸ hα_d⟩

private lemma exists_local_C1_robotProjParamLift {S : MovingCurveSystem} {dMin dMax : ℝ}
    (hF : AssFocal S dMin dMax) {Δ : Set ℝ} (hΔ : IsOpen Δ) {r : ℝ → E2}
    (hr : IsPlanarRobot Δ r) (hop : ∀ t ∈ Δ, (r t, t) ∈ OpZone S dMin dMax)
    {t : ℝ} (ht : t ∈ Δ) :
    ∃ u_i : ℝ → ℝ,
      u_i t = paramPreimage S (robotProj S r t) t ∧
      ContDiffAt ℝ 1 u_i t ∧
      (∀ᶠ θ : ℝ in 𝓝 t, robotProj S r θ = paramCurve S θ (u_i θ)) ∧
      HasDerivAt u_i
        ((projTangentialSpeed S r t - ⟪curveVel S (robotProj S r t) t,
            unitTangent S (robotProj S r t) t⟫_ℝ) /
          paramSignedSpeed S t (paramPreimage S (robotProj S r t) t)) t := by
  set ϱ := robotProj S r t
  have hϱ : ϱ ∈ curve S t := robotProj_mem_curve S r t
  set u₀ := paramPreimage S ϱ t
  have hγu₀ : paramCurve S t u₀ = ϱ := paramCurve_paramPreimage hϱ
  obtain ⟨u_lift, hu0, hu_cd, hu_eq⟩ := exists_contDiffAt_projParamLift S t u₀
  rw [hγu₀] at hu0 hu_cd hu_eq
  have hproj_w21 := isW21Loc_robotProj hF hΔ hr hop
  have hproj_cd1 : ContDiffAt ℝ 1 (robotProj S r) t :=
    (hproj_w21.contDiffOn_one hΔ).contDiffAt (hΔ.mem_nhds ht)
  let u_i : ℝ → ℝ := fun θ ↦ u_lift (robotProj S r θ, θ)
  have hu_cd1 : ContDiffAt ℝ 1 u_lift (ϱ, t) := hu_cd.of_le (by norm_num)
  have hpair : ContDiffAt ℝ 1 (fun θ : ℝ ↦ (robotProj S r θ, θ)) t :=
    hproj_cd1.prodMk contDiffAt_id
  have hu_i_cd : ContDiffAt ℝ 1 u_i t := ContDiffAt.comp t hu_cd1 hpair
  have hu_i_t : u_i t = u₀ := hu0
  have hu_i_ev : ∀ᶠ θ : ℝ in 𝓝 t, robotProj S r θ = paramCurve S θ (u_i θ) := by
    have htend : Tendsto (fun θ : ℝ ↦ (robotProj S r θ, θ)) (𝓝 t) (𝓝 (ϱ, t)) :=
      (hproj_cd1.continuousAt.prodMk continuousAt_id).tendsto
    filter_upwards [htend.eventually hu_eq] with θ hθ
    rw [curveProj_of_mem (robotProj_mem_curve S r θ)] at hθ
    exact hθ
  have hu_i_diff : DifferentiableAt ℝ u_i t := hu_i_cd.differentiableAt one_ne_zero
  have hd0 : DifferentiableAt ℝ (Function.uncurry (paramCurve S)) (t, u₀) :=
    ((contDiff_paramCurve S).differentiable (by decide)) (t, u₀)
  have hcomp := hasDerivAt_twoVar_chain (Function.uncurry (paramCurve S)) hd0 hu_i_t
    hu_i_diff.hasDerivAt
  rw [partial_time_paramCurve S hϱ, partial_space_paramCurve S hϱ, smul_smul] at hcomp
  have hproj_deriv : deriv (robotProj S r) t =
      curveVel S ϱ t + (deriv u_i t * paramSignedSpeed S t u₀) • unitTangent S ϱ t :=
    (hcomp.congr_of_eventuallyEq hu_i_ev).deriv
  have hinner := congrArg (fun w ↦ ⟪w, unitTangent S ϱ t⟫_ℝ) hproj_deriv
  simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_unitTangent,
    one_pow, mul_one] at hinner
  have hu_deriv : deriv u_i t =
      (projTangentialSpeed S r t - ⟪curveVel S ϱ t, unitTangent S ϱ t⟫_ℝ) /
        paramSignedSpeed S t u₀ := by
    rw [eq_div_iff (paramSignedSpeed_ne_zero S t u₀), projTangentialSpeed_def]
    linarith
  exact ⟨u_i, hu_i_t, hu_i_cd, hu_i_ev, hu_deriv ▸ hu_i_diff.hasDerivAt⟩

/-- Velocity decomposition of the projection `ϱ_i(t)` (`\eqref{tan.vel1}`, `\eqref{tan.vel}`,
`tech.tex` lines 510--513). -/
theorem hasDerivAt_robotProj {S : MovingCurveSystem} {dMin dMax : ℝ}
    (hF : AssFocal S dMin dMax) {Δ : Set ℝ} (hΔ : IsOpen Δ) {r : ℝ → E2}
    (hr : IsPlanarRobot Δ r) (hop : ∀ t ∈ Δ, (r t, t) ∈ OpZone S dMin dMax)
    {t : ℝ} (ht : t ∈ Δ) :
    HasDerivAt (robotProj S r)
      (projTangentialSpeed S r t • unitTangent S (robotProj S r t) t +
        ⟪curveVel S (robotProj S r t) t, unitNormal S (robotProj S r t) t⟫_ℝ •
          unitNormal S (robotProj S r t) t) t := by
  set ϱ := robotProj S r t
  have hϱ : ϱ ∈ curve S t := robotProj_mem_curve S r t
  set u₀ := paramPreimage S ϱ t
  obtain ⟨u_i, hu_i_t, _, hu_i_ev, hu_i_d⟩ := exists_local_C1_robotProjParamLift hF hΔ hr hop ht
  have hd0 : DifferentiableAt ℝ (Function.uncurry (paramCurve S)) (t, u₀) :=
    ((contDiff_paramCurve S).differentiable (by decide)) (t, u₀)
  have hcomp := hasDerivAt_twoVar_chain (Function.uncurry (paramCurve S)) hd0 hu_i_t hu_i_d
  rw [partial_time_paramCurve S hϱ, partial_space_paramCurve S hϱ, smul_smul,
    div_mul_cancel₀ _ (paramSignedSpeed_ne_zero S t u₀)] at hcomp
  refine (hcomp.congr_of_eventuallyEq hu_i_ev).congr_deriv ?_
  have hdecomp := eq_inner_smul_add_inner_smul_unitNormalParam S t u₀ (curveVel S ϱ t)
  rw [← unitTangent_paramCurve, ← unitNormal_paramCurve, paramCurve_paramPreimage hϱ] at hdecomp
  conv_lhs => arg 1; rw [hdecomp]
  module

/-- Infinitesimal displacement `ϱ_i(t + dt) - π[ϱ_i(t), t + dt] = \st_i τ dt + o(dt)`
(`\eqref{tan.vel1}`, `tech.tex` line 510). -/
theorem hasDerivAt_robotProj_sub_curveProj {S : MovingCurveSystem} {dMin dMax : ℝ}
    (hF : AssFocal S dMin dMax) {Δ : Set ℝ} (hΔ : IsOpen Δ) {r : ℝ → E2}
    (hr : IsPlanarRobot Δ r) (hop : ∀ t ∈ Δ, (r t, t) ∈ OpZone S dMin dMax)
    {t : ℝ} (ht : t ∈ Δ) :
    HasDerivAt (fun θ ↦ robotProj S r (t + θ) - curveProj S (robotProj S r t) (t + θ))
      (projTangentialSpeed S r t • unitTangent S (robotProj S r t) t) 0 := by
  have h1 := hasDerivAt_robotProj hF hΔ hr hop ht
  have h2 := thm_proj_time_deriv S (robotProj_mem_curve S r t)
  have h0 : HasDerivAt (fun θ : ℝ ↦ t + θ) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add t
  have h1a : HasDerivAt (robotProj S r)
      (projTangentialSpeed S r t • unitTangent S (robotProj S r t) t +
        ⟪curveVel S (robotProj S r t) t, unitNormal S (robotProj S r t) t⟫_ℝ •
          unitNormal S (robotProj S r t) t) (t + 0) := by
    simpa using h1
  have h2a : HasDerivAt (fun u ↦ curveProj S (robotProj S r t) u)
      (⟪curveVel S (robotProj S r t) t, unitNormal S (robotProj S r t) t⟫_ℝ •
        unitNormal S (robotProj S r t) t) (t + 0) := by
    simpa using h2
  have h1' := h1a.scomp (0 : ℝ) h0
  have h2' := h2a.scomp (0 : ℝ) h0
  refine (h1'.sub h2').congr_deriv ?_
  simp only [one_smul, add_sub_cancel_right]

/-- Normal component of projection velocity equals normal curve velocity
`⟪\dot{ϱ}_i(t), n[ϱ_i(t), t]⟫ = V_n[ϱ_i(t), t]` (`\eqref{tan.vel}`, `tech.tex` line 513). -/
theorem inner_deriv_robotProj_unitNormal {S : MovingCurveSystem} {dMin dMax : ℝ}
    (hF : AssFocal S dMin dMax) {Δ : Set ℝ} (hΔ : IsOpen Δ) {r : ℝ → E2}
    (hr : IsPlanarRobot Δ r) (hop : ∀ t ∈ Δ, (r t, t) ∈ OpZone S dMin dMax)
    {t : ℝ} (ht : t ∈ Δ) :
    ⟪deriv (robotProj S r) t, unitNormal S (robotProj S r t) t⟫_ℝ =
      ⟪curveVel S (robotProj S r t) t, unitNormal S (robotProj S r t) t⟫_ℝ := by
  rw [(hasDerivAt_robotProj hF hΔ hr hop ht).deriv, inner_add_left,
    real_inner_smul_left, real_inner_smul_left, inner_unitTangent_unitNormal,
    real_inner_self_eq_norm_sq, norm_unitNormal]
  ring

/-- Time derivative of the unit tangent along the robot projection
`dτ[ϱ_i(t), t]/dt = (ω + κ \st_i) n` (`\eqref{tan.vel3}`, `tech.tex` line 517). -/
theorem hasDerivAt_unitTangent_robotProj {S : MovingCurveSystem} {dMin dMax : ℝ}
    (hF : AssFocal S dMin dMax) {Δ : Set ℝ} (hΔ : IsOpen Δ) {r : ℝ → E2}
    (hr : IsPlanarRobot Δ r) (hop : ∀ t ∈ Δ, (r t, t) ∈ OpZone S dMin dMax)
    {t : ℝ} (ht : t ∈ Δ) :
    HasDerivAt (fun θ ↦ unitTangent S (robotProj S r θ) θ)
      ((angularVel S (robotProj S r t) t +
        signedCurv S (robotProj S r t) t * projTangentialSpeed S r t) •
        unitNormal S (robotProj S r t) t) t := by
  set ϱ := robotProj S r t
  have hϱ : ϱ ∈ curve S t := robotProj_mem_curve S r t
  set u₀ := paramPreimage S ϱ t
  have hγu₀ : paramCurve S t u₀ = ϱ := paramCurve_paramPreimage hϱ
  obtain ⟨u_i, hu_i_t, _, hu_i_ev, hu_i_d⟩ := exists_local_C1_robotProjParamLift hF hΔ hr hop ht
  have htan_ev : (fun θ ↦ unitTangent S (robotProj S r θ) θ) =ᶠ[𝓝 t]
      (fun θ ↦ unitTangentParam S θ (u_i θ)) :=
    hu_i_ev.mono fun θ hθ ↦ by dsimp only; rw [hθ, unitTangent_paramCurve]
  have hd0 : DifferentiableAt ℝ (Function.uncurry (unitTangentParam S)) (t, u₀) :=
    ((contDiff_unitTangentParam S).differentiable two_ne_zero) (t, u₀)
  have he2 : fderiv ℝ (Function.uncurry (unitTangentParam S)) (t, u₀) ((0 : ℝ), (1 : ℝ)) =
      (paramSignedSpeed S t u₀ * signedCurv S ϱ t) • unitNormal S ϱ t := by
    have hline : HasDerivAt (fun s : ℝ ↦ (t, s)) ((0 : ℝ), (1 : ℝ)) u₀ :=
      (hasDerivAt_const u₀ t).prodMk (hasDerivAt_id u₀)
    rw [← (hd0.hasFDerivAt.comp_hasDerivAt u₀ hline).deriv]
    change deriv (unitTangentParam S t) u₀ = _
    rw [(hasDerivAt_unitTangentParam S t u₀).deriv, ← paramSignedSpeed_eq_mul_norm S t u₀,
      ← signedCurv_paramCurve, ← unitNormal_paramCurve, hγu₀]
  have he1 : fderiv ℝ (Function.uncurry (unitTangentParam S)) (t, u₀) ((1 : ℝ), (0 : ℝ)) =
      ⟪unitNormal S ϱ t, arcDeriv S (fun q ↦ curveVel S q t) ϱ t⟫_ℝ • unitNormal S ϱ t := by
    obtain ⟨u_lift, hu0, hproj_ev, hα_d⟩ := exists_projParamLift_at_pt S hϱ
    have hc_lift := hasDerivAt_twoVar_chain (Function.uncurry (unitTangentParam S)) hd0 hu0 hα_d
    have htan_lift : (fun θ ↦ unitTangent S (curveProj S ϱ θ) θ) =ᶠ[𝓝 t]
        fun θ ↦ unitTangentParam S θ (u_lift (ϱ, θ)) :=
      hproj_ev.mono fun θ hθ ↦ by dsimp only; rw [hθ, unitTangent_paramCurve]
    have hproj_d := (hc_lift.congr_of_eventuallyEq htan_lift).unique
      (hasDerivAt_unitTangent_proj_time_explicit S hϱ)
    rw [he2] at hproj_d
    have hn_inner := congrArg (fun w ↦ ⟪w, unitNormal S ϱ t⟫_ℝ) hproj_d
    simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_unitNormal,
      one_pow, mul_one] at hn_inner
    have he1_decomp := eq_inner_smul_add_inner_smul_unitNormalParam S t u₀
      (fderiv ℝ (Function.uncurry (unitTangentParam S)) (t, u₀) ((1 : ℝ), (0 : ℝ)))
    rw [← unitTangent_paramCurve, ← unitNormal_paramCurve, hγu₀] at he1_decomp
    have he1_τ : ⟪fderiv ℝ (Function.uncurry (unitTangentParam S)) (t, u₀) ((1 : ℝ), (0 : ℝ)),
        unitTangent S ϱ t⟫_ℝ = 0 := by
      have hτ_eq : (fun θ ↦ ⟪unitTangentParam S θ (u_lift (ϱ, θ)),
          unitTangentParam S θ (u_lift (ϱ, θ))⟫_ℝ) = fun _ ↦ (1 : ℝ) :=
        funext fun θ ↦ by rw [real_inner_self_eq_norm_sq, norm_unitTangentParam, one_pow]
      have hd1 := hc_lift.inner ℝ hc_lift
      change HasDerivAt (fun θ ↦ ⟪unitTangentParam S θ (u_lift (ϱ, θ)),
          unitTangentParam S θ (u_lift (ϱ, θ))⟫_ℝ) _ t at hd1
      rw [hτ_eq] at hd1
      dsimp only [Function.uncurry] at hd1
      rw [hu0, ← unitTangent_paramCurve S t u₀, hγu₀] at hd1
      have h0 := hd1.unique (hasDerivAt_const t (1 : ℝ))
      simp only [he2, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        inner_unitNormal_unitTangent, inner_unitTangent_unitNormal, mul_zero,
        add_zero] at h0
      have hcomm := real_inner_comm
        (fderiv ℝ (Function.uncurry (unitTangentParam S)) (t, u₀) ((1 : ℝ), (0 : ℝ)))
        (unitTangent S ϱ t)
      linarith
    rw [he1_τ, zero_smul, zero_add] at he1_decomp
    rw [he1_decomp]
    congr 1
    have hprod_eq : (-⟪curveVel S ϱ t, unitTangent S ϱ t⟫_ℝ / paramSignedSpeed S t u₀) *
          (paramSignedSpeed S t u₀ * signedCurv S ϱ t) =
        -(signedCurv S ϱ t * ⟪curveVel S ϱ t, unitTangent S ϱ t⟫_ℝ) := by
      field_simp [paramSignedSpeed_ne_zero S t u₀]
    linarith
  have hc := hasDerivAt_twoVar_chain (Function.uncurry (unitTangentParam S)) hd0 hu_i_t hu_i_d
  refine (hc.congr_of_eventuallyEq htan_ev).congr_deriv ?_
  rw [he1, he2, smul_smul, ← add_smul, angularVel_eq_inner_arcDeriv S hϱ]
  congr 1
  dsimp only [ϱ, u₀]
  field_simp [paramSignedSpeed_ne_zero S t (paramPreimage S (robotProj S r t) t)]
  ring

/-- Time derivative of the unit normal along the robot projection
`dn[ϱ_i(t), t]/dt = -(ω + κ \st_i) τ` (`\eqref{tan.vel3}`, `tech.tex` line 517). -/
theorem hasDerivAt_unitNormal_robotProj {S : MovingCurveSystem} {dMin dMax : ℝ}
    (hF : AssFocal S dMin dMax) {Δ : Set ℝ} (hΔ : IsOpen Δ) {r : ℝ → E2}
    (hr : IsPlanarRobot Δ r) (hop : ∀ t ∈ Δ, (r t, t) ∈ OpZone S dMin dMax)
    {t : ℝ} (ht : t ∈ Δ) :
    HasDerivAt (fun θ ↦ unitNormal S (robotProj S r θ) θ)
      (-(angularVel S (robotProj S r t) t +
        signedCurv S (robotProj S r t) t * projTangentialSpeed S r t) •
        unitTangent S (robotProj S r t) t) t := by
  have hfun : (fun θ ↦ unitNormal S (robotProj S r θ) θ) =
      ⇑EuclideanGeometry.rot90CLM ∘ fun θ ↦ unitTangent S (robotProj S r θ) θ := by
    funext θ
    set s := paramPreimage S (robotProj S r θ) θ
    have hs : paramCurve S θ s = robotProj S r θ :=
      paramCurve_paramPreimage (robotProj_mem_curve S r θ)
    rw [Function.comp_apply, EuclideanGeometry.rot90CLM_apply, ← hs, unitNormal_paramCurve,
      unitTangent_paramCurve, unitNormalParam_eq_rot90]
  rw [hfun]
  refine (EuclideanGeometry.rot90CLM.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_unitTangent_robotProj hF hΔ hr hop ht)).congr_deriv ?_
  set ϱ := robotProj S r t
  set u₀ := paramPreimage S ϱ t
  have hγu₀ : paramCurve S t u₀ = ϱ := paramCurve_paramPreimage (robotProj_mem_curve S r t)
  rw [← hγu₀, unitNormal_paramCurve, unitTangent_paramCurve, EuclideanGeometry.rot90CLM_apply,
    EuclideanGeometry.rot90_smul, unitNormalParam_eq_rot90, EuclideanGeometry.rot90_rot90,
    smul_neg, neg_smul]

/-- Time derivative of `V_n[ϱ_i(t), t]` (`\eqref{dot.ln}`, `tech.tex` line 525). -/
theorem hasDerivAt_curveVelNormal_robotProj {S : MovingCurveSystem} {dMin dMax : ℝ}
    (hF : AssFocal S dMin dMax) {Δ : Set ℝ} (hΔ : IsOpen Δ) {r : ℝ → E2}
    (hr : IsPlanarRobot Δ r) (hop : ∀ t ∈ Δ, (r t, t) ∈ OpZone S dMin dMax)
    {t : ℝ} (ht : t ∈ Δ) :
    HasDerivAt (fun θ ↦ ⟪curveVel S (robotProj S r θ) θ, unitNormal S (robotProj S r θ) θ⟫_ℝ)
      (projTangentialSpeed S r t * angularVel S (robotProj S r t) t -
        signedCurv S (robotProj S r t) t *
          ⟪curveVel S (robotProj S r t) t, unitTangent S (robotProj S r t) t⟫_ℝ ^ 2 -
        2 * angularVel S (robotProj S r t) t *
          ⟪curveVel S (robotProj S r t) t, unitTangent S (robotProj S r t) t⟫_ℝ +
        ⟪curveAccel S (robotProj S r t) t, unitNormal S (robotProj S r t) t⟫_ℝ) t := by
  set ϱ := robotProj S r t
  have hϱ : ϱ ∈ curve S t := robotProj_mem_curve S r t
  set u₀ := paramPreimage S ϱ t
  have hγu₀ : paramCurve S t u₀ = ϱ := paramCurve_paramPreimage hϱ
  obtain ⟨u_i, hu_i_t, _, hu_i_ev, hu_i_d⟩ := exists_local_C1_robotProjParamLift hF hΔ hr hop ht
  let W : ℝ × ℝ → E2 := fun p ↦ deriv (fun ξ ↦ paramCurve S ξ p.2) p.1
  have hW_cd : ContDiff ℝ 1 W := by
    have h1 : ContDiff ℝ 2 (fderiv ℝ (Function.uncurry (paramCurve S))) :=
      (contDiff_paramCurve S).fderiv_right (by decide)
    have h2 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦
        fderiv ℝ (Function.uncurry (paramCurve S)) p ((1 : ℝ), (0 : ℝ))) :=
      h1.clm_apply contDiff_const
    have heq : W = fun p : ℝ × ℝ ↦
        fderiv ℝ (Function.uncurry (paramCurve S)) p ((1 : ℝ), (0 : ℝ)) := by
      funext p
      have hd := ((contDiff_paramCurve S).differentiable (by decide)) (p.1, p.2)
      have hline : HasDerivAt (fun ξ : ℝ ↦ (ξ, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
        (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
      exact (hd.hasFDerivAt.comp_hasDerivAt p.1 hline).deriv
    rw [heq]; exact h2.of_le (by decide)
  have hd0 : DifferentiableAt ℝ W (t, u₀) := (hW_cd.differentiable one_ne_zero) (t, u₀)
  have hc_W := hasDerivAt_twoVar_chain W hd0 hu_i_t hu_i_d
  have he1 : fderiv ℝ W (t, u₀) ((1 : ℝ), (0 : ℝ)) = curveAccel S ϱ t := by
    have hline : HasDerivAt (fun θ : ℝ ↦ (θ, u₀)) ((1 : ℝ), (0 : ℝ)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t u₀)
    rw [← (hd0.hasFDerivAt.comp_hasDerivAt t hline).deriv]
    change deriv (fun θ ↦ W (θ, u₀)) t = curveAccel S ϱ t
    have hacc : (fun θ ↦ W (θ, u₀)) =
        fun θ ↦ deriv (fun u ↦ S.Phi (refPreimage S ϱ t) u) θ := funext fun θ ↦ by
      dsimp only [W]
      simp_rw [paramCurve_def]
      rw [← hγu₀, refPreimage_paramCurve]
    rw [hacc]
    exact (curveAccel_def S ϱ t).symm
  have he2 : fderiv ℝ W (t, u₀) ((0 : ℝ), (1 : ℝ)) =
      paramSignedSpeed S t u₀ • arcDeriv S (fun q ↦ curveVel S q t) ϱ t := by
    have hline : HasDerivAt (fun s : ℝ ↦ (t, s)) ((0 : ℝ), (1 : ℝ)) u₀ :=
      (hasDerivAt_const u₀ t).prodMk (hasDerivAt_id u₀)
    rw [← (hd0.hasFDerivAt.comp_hasDerivAt u₀ hline).deriv]
    change deriv (fun s ↦ deriv (fun ξ ↦ paramCurve S ξ s) t) u₀ = _
    have harc := arcDeriv_paramCurve_eq_inv_smul S (fun q ↦ curveVel S q t) t u₀
    rw [hγu₀] at harc
    have hmul := congrArg (paramSignedSpeed S t u₀ • ·) harc
    rw [smul_smul, mul_inv_cancel₀ (paramSignedSpeed_ne_zero S t u₀), one_smul] at hmul
    have hvel : (fun s ↦ deriv (fun ξ ↦ paramCurve S ξ s) t) =
        fun s ↦ curveVel S (paramCurve S t s) t :=
      funext fun s ↦ deriv_paramCurve_time_eq_curveVel S t s
    rw [hvel, ← hmul]
  have hV_ev : (fun θ ↦ curveVel S (robotProj S r θ) θ) =ᶠ[𝓝 t]
      (fun θ ↦ W (θ, u_i θ)) :=
    hu_i_ev.mono fun θ hθ ↦ by
      dsimp only [W]
      rw [hθ, deriv_paramCurve_time_eq_curveVel S θ (u_i θ)]
  have hV_d : HasDerivAt (fun θ ↦ curveVel S (robotProj S r θ) θ)
      (curveAccel S ϱ t +
        (projTangentialSpeed S r t - ⟪curveVel S ϱ t, unitTangent S ϱ t⟫_ℝ) •
          arcDeriv S (fun q ↦ curveVel S q t) ϱ t) t := by
    refine (hc_W.congr_of_eventuallyEq hV_ev).congr_deriv ?_
    rw [he1, he2, smul_smul, div_mul_cancel₀ _ (paramSignedSpeed_ne_zero S t u₀)]
  have hprod := hV_d.inner ℝ (hasDerivAt_unitNormal_robotProj hF hΔ hr hop ht)
  refine hprod.congr_deriv ?_
  rw [angularVel_eq_inner_arcDeriv S hϱ]
  simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (arcDeriv S (fun q ↦ curveVel S q t) ϱ t) (unitNormal S ϱ t)]
  ring

/-- Bundled Theorem `lem.prrp` (`\eqref{tan.vel1}`--`\eqref{dot.ln}`, `tech.tex` lines 502--536). -/
theorem thm_prrp {S : MovingCurveSystem} {dMin dMax : ℝ}
    (hF : AssFocal S dMin dMax) {Δ : Set ℝ} (hΔ : IsOpen Δ) {r : ℝ → E2}
    (hr : IsPlanarRobot Δ r) (hop : ∀ t ∈ Δ, (r t, t) ∈ OpZone S dMin dMax) :
    IsW21Loc Δ (robotProj S r) ∧
    IsW21Loc Δ (robotSignedDist S r) ∧
    (∀ t ∈ Δ,
      HasDerivAt (fun θ ↦ robotProj S r (t + θ) - curveProj S (robotProj S r t) (t + θ))
        (projTangentialSpeed S r t • unitTangent S (robotProj S r t) t) 0 ∧
      ⟪deriv (robotProj S r) t, unitNormal S (robotProj S r t) t⟫_ℝ =
        ⟪curveVel S (robotProj S r t) t, unitNormal S (robotProj S r t) t⟫_ℝ ∧
      HasDerivAt (fun θ ↦ unitTangent S (robotProj S r θ) θ)
        ((angularVel S (robotProj S r t) t +
          signedCurv S (robotProj S r t) t * projTangentialSpeed S r t) •
          unitNormal S (robotProj S r t) t) t ∧
      HasDerivAt (fun θ ↦ unitNormal S (robotProj S r θ) θ)
        (-(angularVel S (robotProj S r t) t +
          signedCurv S (robotProj S r t) t * projTangentialSpeed S r t) •
          unitTangent S (robotProj S r t) t) t ∧
      HasDerivAt (fun θ ↦ ⟪curveVel S (robotProj S r θ) θ, unitNormal S (robotProj S r θ) θ⟫_ℝ)
        (projTangentialSpeed S r t * angularVel S (robotProj S r t) t -
          signedCurv S (robotProj S r t) t *
            ⟪curveVel S (robotProj S r t) t, unitTangent S (robotProj S r t) t⟫_ℝ ^ 2 -
          2 * angularVel S (robotProj S r t) t *
            ⟪curveVel S (robotProj S r t) t, unitTangent S (robotProj S r t) t⟫_ℝ +
          ⟪curveAccel S (robotProj S r t) t, unitNormal S (robotProj S r t) t⟫_ℝ) t) :=
  ⟨isW21Loc_robotProj hF hΔ hr hop, isW21Loc_robotSignedDist hF hΔ hr hop, fun _ ht ↦
    ⟨hasDerivAt_robotProj_sub_curveProj hF hΔ hr hop ht,
     inner_deriv_robotProj_unitNormal hF hΔ hr hop ht,
     hasDerivAt_unitTangent_robotProj hF hΔ hr hop ht,
     hasDerivAt_unitNormal_robotProj hF hΔ hr hop ht,
     hasDerivAt_curveVelNormal_robotProj hF hΔ hr hop ht⟩⟩

/-! ### Theorem `lem.supplmat`: Robot Kinematic Identities in the Moving Frenet Frame -/

/-- Robot velocity decomposition `\dot{r}_i = (V_n - \dot{d}_i) n + (\st_i(1 + κ d_i) + ω d_i) τ`
(`\eqref{vel}`, `tech.tex` line 603). -/
theorem robotVel_eq_frame {S : MovingCurveSystem} {dMin dMax : ℝ}
    (hF : AssFocal S dMin dMax) {Δ : Set ℝ} (hΔ : IsOpen Δ) {r : ℝ → E2}
    (hr : IsPlanarRobot Δ r) (hop : ∀ t ∈ Δ, (r t, t) ∈ OpZone S dMin dMax)
    {t : ℝ} (ht : t ∈ Δ) :
    deriv r t =
      (⟪curveVel S (robotProj S r t) t, unitNormal S (robotProj S r t) t⟫_ℝ -
        deriv (robotSignedDist S r) t) • unitNormal S (robotProj S r t) t +
      (projTangentialSpeed S r t *
          (1 + signedCurv S (robotProj S r t) t * robotSignedDist S r t) +
        angularVel S (robotProj S r t) t * robotSignedDist S r t) •
        unitTangent S (robotProj S r t) t := by
  have hrepr : r = robotProj S r -
      robotSignedDist S r • fun θ ↦ unitNormal S (robotProj S r θ) θ :=
    funext fun θ ↦ eq_curveProj_sub_signedDist_smul_unitNormal S (r θ) θ
  have hd_r : HasDerivAt r (deriv r t) t := (hr.differentiableAt hΔ ht).hasDerivAt
  have hd_d : HasDerivAt (robotSignedDist S r) (deriv (robotSignedDist S r) t) t :=
    ((isW21Loc_robotSignedDist hF hΔ hr hop).differentiableAt hΔ ht).hasDerivAt
  have hd_n := hasDerivAt_unitNormal_robotProj hF hΔ hr hop ht
  have hd_rhs := (hasDerivAt_robotProj hF hΔ hr hop ht).sub (hd_d.smul hd_n)
  rw [← hrepr] at hd_rhs
  rw [hd_r.unique hd_rhs]
  module

/-- Rate of signed distance `\dot{d}_i = V_n - v_{i,n}` (`\eqref{sprime0}`, `tech.tex` line 632). -/
theorem deriv_robotSignedDist_eq {S : MovingCurveSystem} {dMin dMax : ℝ}
    (hF : AssFocal S dMin dMax) {Δ : Set ℝ} (hΔ : IsOpen Δ) {r : ℝ → E2}
    (hr : IsPlanarRobot Δ r) (hop : ∀ t ∈ Δ, (r t, t) ∈ OpZone S dMin dMax)
    {t : ℝ} (ht : t ∈ Δ) :
    deriv (robotSignedDist S r) t =
      ⟪curveVel S (robotProj S r t) t, unitNormal S (robotProj S r t) t⟫_ℝ -
        robotVelNorm S r t := by
  have hv := congrArg (fun w ↦ ⟪w, unitNormal S (robotProj S r t) t⟫_ℝ)
    (robotVel_eq_frame hF hΔ hr hop ht)
  simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_unitNormal,
    one_pow, mul_one, inner_unitTangent_unitNormal, mul_zero, add_zero] at hv
  change robotVelNorm S r t = _ at hv
  linarith

/-- Projection tangential speed `\st_i = (v_{i,τ} - ω d_i)/(1 + κ d_i)`
(`\eqref{sprime}`, `tech.tex` line 635). -/
theorem projTangentialSpeed_eq {S : MovingCurveSystem} {dMin dMax : ℝ}
    (hF : AssFocal S dMin dMax) {Δ : Set ℝ} (hΔ : IsOpen Δ) {r : ℝ → E2}
    (hr : IsPlanarRobot Δ r) (hop : ∀ t ∈ Δ, (r t, t) ∈ OpZone S dMin dMax)
    {t : ℝ} (ht : t ∈ Δ) :
    projTangentialSpeed S r t =
      (robotVelTan S r t - angularVel S (robotProj S r t) t * robotSignedDist S r t) /
        (1 + signedCurv S (robotProj S r t) t * robotSignedDist S r t) := by
  have hv := congrArg (fun w ↦ ⟪w, unitTangent S (robotProj S r t) t⟫_ℝ)
    (robotVel_eq_frame hF hΔ hr hop ht)
  simp only [inner_add_left, real_inner_smul_left, inner_unitNormal_unitTangent, mul_zero, zero_add,
    real_inner_self_eq_norm_sq, norm_unitTangent, one_pow, mul_one] at hv
  change robotVelTan S r t = _ at hv
  have hnf : 1 + signedCurv S (robotProj S r t) t * robotSignedDist S r t ≠ 0 :=
    (hF.one_add_curv_mul_pos (hop t ht)).ne'
  rw [eq_div_iff hnf]
  linarith

/-- Angular-rate identity `ω + κ \st_i = (ω + κ v_{i,τ})/(1 + κ d_i)`
(`\eqref{sprime1}`, `tech.tex` line 638). -/
theorem angularVel_add_curv_mul_projTangentialSpeed {S : MovingCurveSystem} {dMin dMax : ℝ}
    (hF : AssFocal S dMin dMax) {Δ : Set ℝ} (hΔ : IsOpen Δ) {r : ℝ → E2}
    (hr : IsPlanarRobot Δ r) (hop : ∀ t ∈ Δ, (r t, t) ∈ OpZone S dMin dMax)
    {t : ℝ} (ht : t ∈ Δ) :
    angularVel S (robotProj S r t) t +
        signedCurv S (robotProj S r t) t * projTangentialSpeed S r t =
      (angularVel S (robotProj S r t) t +
          signedCurv S (robotProj S r t) t * robotVelTan S r t) /
        (1 + signedCurv S (robotProj S r t) t * robotSignedDist S r t) := by
  rw [projTangentialSpeed_eq hF hΔ hr hop ht]
  have hnf : 1 + signedCurv S (robotProj S r t) t * robotSignedDist S r t ≠ 0 :=
    (hF.one_add_curv_mul_pos (hop t ht)).ne'
  field_simp [hnf]
  ring

/-- Projection tangential speed `\st_i = v_{i,τ} - (ω + κ \st_i) d_i`
(`\eqref{sprime2}`, `tech.tex` line 641). -/
theorem projTangentialSpeed_eq_sub {S : MovingCurveSystem} {dMin dMax : ℝ}
    (hF : AssFocal S dMin dMax) {Δ : Set ℝ} (hΔ : IsOpen Δ) {r : ℝ → E2}
    (hr : IsPlanarRobot Δ r) (hop : ∀ t ∈ Δ, (r t, t) ∈ OpZone S dMin dMax)
    {t : ℝ} (ht : t ∈ Δ) :
    projTangentialSpeed S r t =
      robotVelTan S r t -
        (angularVel S (robotProj S r t) t +
          signedCurv S (robotProj S r t) t * projTangentialSpeed S r t) *
          robotSignedDist S r t := by
  have hv := congrArg (fun w ↦ ⟪w, unitTangent S (robotProj S r t) t⟫_ℝ)
    (robotVel_eq_frame hF hΔ hr hop ht)
  simp only [inner_add_left, real_inner_smul_left, inner_unitNormal_unitTangent, mul_zero, zero_add,
    real_inner_self_eq_norm_sq, norm_unitTangent, one_pow, mul_one] at hv
  change robotVelTan S r t = _ at hv
  linarith

/-- Second time derivative of signed distance `\ddot{d}_i` (`\eqref{accel.norm}`,
`tech.tex` line 606). -/
theorem hasDerivAt_deriv_robotSignedDist {S : MovingCurveSystem} {dMin dMax : ℝ}
    (hF : AssFocal S dMin dMax) {Δ : Set ℝ} (hΔ : IsOpen Δ) {r : ℝ → E2}
    (hr : IsPlanarRobot Δ r) (hop : ∀ t ∈ Δ, (r t, t) ∈ OpZone S dMin dMax)
    {t : ℝ} (ht : t ∈ Δ) (hd2 : DifferentiableAt ℝ (deriv r) t) :
    HasDerivAt (deriv (robotSignedDist S r))
      ((signedCurv S (robotProj S r t) t * robotVelTan S r t ^ 2 +
          2 * robotVelTan S r t * angularVel S (robotProj S r t) t -
          angularVel S (robotProj S r t) t ^ 2 * robotSignedDist S r t) /
        (1 + signedCurv S (robotProj S r t) t * robotSignedDist S r t) -
        signedCurv S (robotProj S r t) t *
          ⟪curveVel S (robotProj S r t) t, unitTangent S (robotProj S r t) t⟫_ℝ ^ 2 -
        2 * angularVel S (robotProj S r t) t *
          ⟪curveVel S (robotProj S r t) t, unitTangent S (robotProj S r t) t⟫_ℝ +
        ⟪curveAccel S (robotProj S r t) t, unitNormal S (robotProj S r t) t⟫_ℝ -
        robotAccelNorm S r t) t := by
  have heq : deriv (robotSignedDist S r) =ᶠ[𝓝 t]
      fun θ ↦ ⟪curveVel S (robotProj S r θ) θ, unitNormal S (robotProj S r θ) θ⟫_ℝ -
        ⟪deriv r θ, unitNormal S (robotProj S r θ) θ⟫_ℝ :=
    Filter.Eventually.mono (hΔ.mem_nhds ht) fun θ hθ ↦ deriv_robotSignedDist_eq hF hΔ hr hop hθ
  have h1 := hasDerivAt_curveVelNormal_robotProj hF hΔ hr hop ht
  have h2 := hd2.hasDerivAt.inner ℝ (hasDerivAt_unitNormal_robotProj hF hΔ hr hop ht)
  refine ((h1.sub h2).congr_of_eventuallyEq heq).congr_deriv ?_
  rw [angularVel_add_curv_mul_projTangentialSpeed hF hΔ hr hop ht,
    projTangentialSpeed_eq hF hΔ hr hop ht]
  simp only [real_inner_smul_right]
  have hvt : ⟪deriv r t, unitTangent S (robotProj S r t) t⟫_ℝ = robotVelTan S r t := rfl
  have han : ⟪deriv (deriv r) t, unitNormal S (robotProj S r t) t⟫_ℝ = robotAccelNorm S r t := rfl
  rw [hvt, han]
  have hnf : 1 + signedCurv S (robotProj S r t) t * robotSignedDist S r t ≠ 0 :=
    (hF.one_add_curv_mul_pos (hop t ht)).ne'
  field_simp [hnf]
  ring

/-- Time derivative of tangential velocity `\dot{v}_{i,τ}` (`\eqref{accekl.tau}`,
`tech.tex` lines 609--611). -/
theorem hasDerivAt_robotVelTan {S : MovingCurveSystem} {dMin dMax : ℝ}
    (hF : AssFocal S dMin dMax) {Δ : Set ℝ} (hΔ : IsOpen Δ) {r : ℝ → E2}
    (hr : IsPlanarRobot Δ r) (hop : ∀ t ∈ Δ, (r t, t) ∈ OpZone S dMin dMax)
    {t : ℝ} (ht : t ∈ Δ) (hd2 : DifferentiableAt ℝ (deriv r) t) :
    HasDerivAt (robotVelTan S r)
      (robotAccelTan S r t +
        (angularVel S (robotProj S r t) t +
          signedCurv S (robotProj S r t) t * projTangentialSpeed S r t) *
          robotVelNorm S r t) t := by
  have hprod := hd2.hasDerivAt.inner ℝ (hasDerivAt_unitTangent_robotProj hF hΔ hr hop ht)
  refine hprod.congr_deriv ?_
  simp only [real_inner_smul_right]
  have hvn : ⟪deriv r t, unitNormal S (robotProj S r t) t⟫_ℝ = robotVelNorm S r t := rfl
  have hat : ⟪deriv (deriv r) t, unitTangent S (robotProj S r t) t⟫_ℝ = robotAccelTan S r t := rfl
  rw [hvn, hat]
  ring

/-- Time derivative of normal velocity `\dot{v}_{i,n}` (`\eqref{accekl.n}`,
`tech.tex` lines 613--616). -/
theorem hasDerivAt_robotVelNorm {S : MovingCurveSystem} {dMin dMax : ℝ}
    (hF : AssFocal S dMin dMax) {Δ : Set ℝ} (hΔ : IsOpen Δ) {r : ℝ → E2}
    (hr : IsPlanarRobot Δ r) (hop : ∀ t ∈ Δ, (r t, t) ∈ OpZone S dMin dMax)
    {t : ℝ} (ht : t ∈ Δ) (hd2 : DifferentiableAt ℝ (deriv r) t) :
    HasDerivAt (robotVelNorm S r)
      (robotAccelNorm S r t -
        (angularVel S (robotProj S r t) t +
          signedCurv S (robotProj S r t) t * projTangentialSpeed S r t) *
          robotVelTan S r t) t := by
  have hprod := hd2.hasDerivAt.inner ℝ (hasDerivAt_unitNormal_robotProj hF hΔ hr hop ht)
  refine hprod.congr_deriv ?_
  simp only [real_inner_smul_right]
  have hvt : ⟪deriv r t, unitTangent S (robotProj S r t) t⟫_ℝ = robotVelTan S r t := rfl
  have han : ⟪deriv (deriv r) t, unitNormal S (robotProj S r t) t⟫_ℝ = robotAccelNorm S r t := rfl
  rw [hvt, han]
  ring

private lemma contDiff_angularVelParam_uncurry (S : MovingCurveSystem) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ angularVel S (paramCurve S p.1 p.2) p.1) := by
  have heq : (fun p : ℝ × ℝ ↦ angularVel S (paramCurve S p.1 p.2) p.1) =
      fun p : ℝ × ℝ ↦
        ⟪unitNormalParam S p.1 p.2,
          arcDeriv S (fun q ↦ curveVel S q p.1) (paramCurve S p.1 p.2) p.1⟫_ℝ -
        signedCurvParam S p.1 p.2 *
          ⟪curveVel S (paramCurve S p.1 p.2) p.1, unitTangentParam S p.1 p.2⟫_ℝ := by
    funext p
    rw [angularVel_eq_inner_arcDeriv S (paramCurve_mem_curve S p.1 p.2),
      unitNormal_paramCurve, signedCurv_paramCurve, unitTangent_paramCurve]
  rw [heq]
  have hn_cd : ContDiff ℝ 1 (Function.uncurry (unitNormalParam S)) :=
    (contDiff_unitNormalParam S).of_le (by decide)
  have hτ_cd : ContDiff ℝ 1 (Function.uncurry (unitTangentParam S)) :=
    (contDiff_unitTangentParam S).of_le (by decide)
  have hκ_cd : ContDiff ℝ 1 (Function.uncurry (signedCurvParam S)) :=
    contDiff_signedCurvParam S
  have hder_cd : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ deriv (paramCurve S p.1) p.2) := by
    have heq2 : (fun p : ℝ × ℝ ↦ deriv (paramCurve S p.1) p.2) =
        fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry (paramCurve S)) p ((0 : ℝ), (1 : ℝ)) := by
      funext p
      have hd := ((contDiff_paramCurve S).differentiable (by decide)) (p.1, p.2)
      have hline : HasDerivAt (fun s : ℝ ↦ (p.1, s)) ((0 : ℝ), (1 : ℝ)) p.2 :=
        (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
      exact (hd.hasFDerivAt.comp_hasDerivAt p.2 hline).deriv
    rw [heq2]
    exact ((contDiff_paramCurve S).fderiv_right (by decide)).clm_apply contDiff_const
  have hV_cd : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ curveVel S (paramCurve S p.1 p.2) p.1) := by
    have hV_eq : (fun p : ℝ × ℝ ↦ curveVel S (paramCurve S p.1 p.2) p.1) =
        fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry (paramCurve S)) p ((1 : ℝ), (0 : ℝ)) := by
      funext p
      rw [← deriv_paramCurve_time_eq_curveVel S p.1 p.2]
      have hd := ((contDiff_paramCurve S).differentiable (by decide)) (p.1, p.2)
      have hline : HasDerivAt (fun θ : ℝ ↦ (θ, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
        (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
      exact (hd.hasFDerivAt.comp_hasDerivAt p.1 hline).deriv
    rw [hV_eq]
    exact ((contDiff_paramCurve S).fderiv_right (by decide)).clm_apply contDiff_const
  have hV'_cd : ContDiff ℝ 1
      (fun p : ℝ × ℝ ↦ arcDeriv S (fun q ↦ curveVel S q p.1) (paramCurve S p.1 p.2) p.1) := by
    have hV'_eq : (fun p : ℝ × ℝ ↦
        arcDeriv S (fun q ↦ curveVel S q p.1) (paramCurve S p.1 p.2) p.1) =
        fun p : ℝ × ℝ ↦
          (curveParamBeta S * ‖deriv (paramCurve S p.1) p.2‖)⁻¹ •
            fderiv ℝ (fun q : ℝ × ℝ ↦ curveVel S (paramCurve S q.1 q.2) q.1) p
              ((0 : ℝ), (1 : ℝ)) := by
      funext p
      rw [arcDeriv_paramCurve]
      congr 1
      have hd := (hV_cd.differentiable two_ne_zero) (p.1, p.2)
      have hline : HasDerivAt (fun s : ℝ ↦ (p.1, s)) ((0 : ℝ), (1 : ℝ)) p.2 :=
        (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
      exact (hd.hasFDerivAt.comp_hasDerivAt p.2 hline).deriv
    rw [hV'_eq]
    have hnorm_cd : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ ‖deriv (paramCurve S p.1) p.2‖) :=
      (hder_cd.norm ℝ fun p ↦ deriv_paramCurve_ne_zero S p.1 p.2).of_le (by decide)
    have hden : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ curveParamBeta S * ‖deriv (paramCurve S p.1) p.2‖) :=
      contDiff_const.mul hnorm_cd
    exact (hden.inv fun p ↦ mul_ne_zero (curveParamBeta_ne_zero S)
      (norm_ne_zero_iff.mpr (deriv_paramCurve_ne_zero S p.1 p.2))).smul
      ((hV_cd.fderiv_right (by decide)).clm_apply contDiff_const)
  exact (hn_cd.inner ℝ hV'_cd).sub (hκ_cd.mul ((hV_cd.of_le (by decide)).inner ℝ hτ_cd))

/-- Time derivative of angular velocity `\dot{ω} = ω'_ϱ \st_i + ε` (`\eqref{dot.omega}`,
`tech.tex` line 619). -/
theorem hasDerivAt_angularVel_robotProj {S : MovingCurveSystem} {dMin dMax : ℝ}
    (hF : AssFocal S dMin dMax) {Δ : Set ℝ} (hΔ : IsOpen Δ) {r : ℝ → E2}
    (hr : IsPlanarRobot Δ r) (hop : ∀ t ∈ Δ, (r t, t) ∈ OpZone S dMin dMax)
    {t : ℝ} (ht : t ∈ Δ) :
    HasDerivAt (fun θ ↦ angularVel S (robotProj S r θ) θ)
      (arcDeriv S (fun q ↦ angularVel S q t) (robotProj S r t) t *
        projTangentialSpeed S r t + angularAccel S (robotProj S r t) t) t := by
  set ϱ := robotProj S r t
  have hϱ : ϱ ∈ curve S t := robotProj_mem_curve S r t
  set u₀ := paramPreimage S ϱ t
  have hγu₀ : paramCurve S t u₀ = ϱ := paramCurve_paramPreimage hϱ
  let G : ℝ × ℝ → ℝ := fun p ↦ angularVel S (paramCurve S p.1 p.2) p.1
  have hG_cd : ContDiff ℝ 1 G := contDiff_angularVelParam_uncurry S
  have hd_G : DifferentiableAt ℝ G (t, u₀) := (hG_cd.differentiable one_ne_zero) (t, u₀)
  have he2 : fderiv ℝ G (t, u₀) ((0 : ℝ), (1 : ℝ)) =
      paramSignedSpeed S t u₀ * arcDeriv S (fun q ↦ angularVel S q t) ϱ t := by
    have hline2 : HasDerivAt (fun s : ℝ ↦ (t, s)) ((0 : ℝ), (1 : ℝ)) u₀ :=
      (hasDerivAt_const u₀ t).prodMk (hasDerivAt_id u₀)
    rw [← (hd_G.hasFDerivAt.comp_hasDerivAt u₀ hline2).deriv]
    change deriv (fun s ↦ angularVel S (paramCurve S t s) t) u₀ = _
    have harc := arcDeriv_paramCurve_eq_inv_smul S (fun q ↦ angularVel S q t) t u₀
    rw [hγu₀, smul_eq_mul] at harc
    have hmul := congrArg (paramSignedSpeed S t u₀ * ·) harc
    rw [← mul_assoc, mul_inv_cancel₀ (paramSignedSpeed_ne_zero S t u₀), one_mul] at hmul
    exact hmul.symm
  have he1 : fderiv ℝ G (t, u₀) ((1 : ℝ), (0 : ℝ)) =
      angularAccel S ϱ t +
        ⟪curveVel S ϱ t, unitTangent S ϱ t⟫_ℝ * arcDeriv S (fun q ↦ angularVel S q t) ϱ t := by
    obtain ⟨u_lift, hu0, hu_eq, hα⟩ := exists_projParamLift_at_pt S hϱ
    have hc := hasDerivAt_twoVar_chain G hd_G hu0 hα
    have hproj_ev : (fun θ ↦ angularVel S (curveProj S ϱ θ) θ) =ᶠ[𝓝 t]
        (fun θ ↦ G (θ, u_lift (ϱ, θ))) :=
      hu_eq.mono fun θ hθ ↦ by dsimp only [G]; rw [hθ]
    have hacc_eq : angularAccel S ϱ t = deriv (fun θ ↦ angularVel S (curveProj S ϱ θ) θ) t := by
      rw [angularAccel_def,
        deriv_comp_const_add (fun u ↦ angularVel S (curveProj S ϱ u) u) t 0, add_zero]
    rw [hacc_eq, (hc.congr_of_eventuallyEq hproj_ev).deriv, he2, smul_eq_mul]
    change (fderiv ℝ G (t, u₀)) ((1 : ℝ), (0 : ℝ)) =
      (fderiv ℝ G (t, u₀)) ((1 : ℝ), (0 : ℝ)) +
        -⟪curveVel S ϱ t, unitTangent S ϱ t⟫_ℝ / paramSignedSpeed S t u₀ *
          (paramSignedSpeed S t u₀ * arcDeriv S (fun q ↦ angularVel S q t) ϱ t) +
        ⟪curveVel S ϱ t, unitTangent S ϱ t⟫_ℝ * arcDeriv S (fun q ↦ angularVel S q t) ϱ t
    field_simp [paramSignedSpeed_ne_zero S t u₀]
    ring
  obtain ⟨u_i, hu_i_t, _, hu_i_ev, hu_i_d⟩ := exists_local_C1_robotProjParamLift hF hΔ hr hop ht
  have hc_i := hasDerivAt_twoVar_chain G hd_G hu_i_t hu_i_d
  have hf_ev : (fun θ ↦ angularVel S (robotProj S r θ) θ) =ᶠ[𝓝 t] (fun θ ↦ G (θ, u_i θ)) :=
    hu_i_ev.mono fun θ hθ ↦ by dsimp only [G]; rw [hθ]
  refine (hc_i.congr_of_eventuallyEq hf_ev).congr_deriv ?_
  rw [he1, he2, smul_eq_mul]
  dsimp only [ϱ, u₀]
  field_simp [paramSignedSpeed_ne_zero S t (paramPreimage S (robotProj S r t) t)]
  ring

/-- Time derivative of signed curvature `\dot{κ} = κ'_ϱ \st_i + ℘` (`\eqref{dot.omega}`,
`tech.tex` line 619). -/
theorem hasDerivAt_signedCurv_robotProj {S : MovingCurveSystem} {dMin dMax : ℝ}
    (hF : AssFocal S dMin dMax) {Δ : Set ℝ} (hΔ : IsOpen Δ) {r : ℝ → E2}
    (hr : IsPlanarRobot Δ r) (hop : ∀ t ∈ Δ, (r t, t) ∈ OpZone S dMin dMax)
    {t : ℝ} (ht : t ∈ Δ) :
    HasDerivAt (fun θ ↦ signedCurv S (robotProj S r θ) θ)
      (arcDeriv S (fun q ↦ signedCurv S q t) (robotProj S r t) t *
        projTangentialSpeed S r t + curvRate S (robotProj S r t) t) t := by
  set ϱ := robotProj S r t
  have hϱ : ϱ ∈ curve S t := robotProj_mem_curve S r t
  set u₀ := paramPreimage S ϱ t
  have hγu₀ : paramCurve S t u₀ = ϱ := paramCurve_paramPreimage hϱ
  let G : ℝ × ℝ → ℝ := Function.uncurry (signedCurvParam S)
  have hG_cd : ContDiff ℝ 1 G := contDiff_signedCurvParam S
  have hd_G : DifferentiableAt ℝ G (t, u₀) := (hG_cd.differentiable one_ne_zero) (t, u₀)
  have he2 : fderiv ℝ G (t, u₀) ((0 : ℝ), (1 : ℝ)) =
      paramSignedSpeed S t u₀ * arcDeriv S (fun q ↦ signedCurv S q t) ϱ t := by
    have hline2 : HasDerivAt (fun s : ℝ ↦ (t, s)) ((0 : ℝ), (1 : ℝ)) u₀ :=
      (hasDerivAt_const u₀ t).prodMk (hasDerivAt_id u₀)
    rw [← (hd_G.hasFDerivAt.comp_hasDerivAt u₀ hline2).deriv]
    change deriv (signedCurvParam S t) u₀ = _
    have harc := arcDeriv_paramCurve_eq_inv_smul S (fun q ↦ signedCurv S q t) t u₀
    rw [hγu₀, smul_eq_mul] at harc
    have hmul := congrArg (paramSignedSpeed S t u₀ * ·) harc
    rw [← mul_assoc, mul_inv_cancel₀ (paramSignedSpeed_ne_zero S t u₀), one_mul] at hmul
    simp_rw [signedCurv_paramCurve] at hmul
    exact hmul.symm
  have he1 : fderiv ℝ G (t, u₀) ((1 : ℝ), (0 : ℝ)) =
      curvRate S ϱ t +
        ⟪curveVel S ϱ t, unitTangent S ϱ t⟫_ℝ * arcDeriv S (fun q ↦ signedCurv S q t) ϱ t := by
    obtain ⟨u_lift, hu0, hu_eq, hα⟩ := exists_projParamLift_at_pt S hϱ
    have hc := hasDerivAt_twoVar_chain G hd_G hu0 hα
    have hproj_ev : (fun θ ↦ signedCurv S (curveProj S ϱ θ) θ) =ᶠ[𝓝 t]
        (fun θ ↦ G (θ, u_lift (ϱ, θ))) :=
      hu_eq.mono fun θ hθ ↦ by
        change signedCurv S (curveProj S ϱ θ) θ = signedCurvParam S θ (u_lift (ϱ, θ))
        rw [hθ, signedCurv_paramCurve]
    rw [curvRate_eq, (hc.congr_of_eventuallyEq hproj_ev).deriv, he2, smul_eq_mul]
    change (fderiv ℝ G (t, u₀)) ((1 : ℝ), (0 : ℝ)) =
      (fderiv ℝ G (t, u₀)) ((1 : ℝ), (0 : ℝ)) +
        -⟪curveVel S ϱ t, unitTangent S ϱ t⟫_ℝ / paramSignedSpeed S t u₀ *
          (paramSignedSpeed S t u₀ * arcDeriv S (fun q ↦ signedCurv S q t) ϱ t) +
        ⟪curveVel S ϱ t, unitTangent S ϱ t⟫_ℝ * arcDeriv S (fun q ↦ signedCurv S q t) ϱ t
    field_simp [paramSignedSpeed_ne_zero S t u₀]
    ring
  obtain ⟨u_i, hu_i_t, _, hu_i_ev, hu_i_d⟩ := exists_local_C1_robotProjParamLift hF hΔ hr hop ht
  have hc_i := hasDerivAt_twoVar_chain G hd_G hu_i_t hu_i_d
  have hf_ev : (fun θ ↦ signedCurv S (robotProj S r θ) θ) =ᶠ[𝓝 t] (fun θ ↦ G (θ, u_i θ)) :=
    hu_i_ev.mono fun θ hθ ↦ by
      change signedCurv S (robotProj S r θ) θ = signedCurvParam S θ (u_i θ)
      rw [hθ, signedCurv_paramCurve]
  refine (hc_i.congr_of_eventuallyEq hf_ev).congr_deriv ?_
  rw [he1, he2, smul_eq_mul]
  dsimp only [ϱ, u₀]
  field_simp [paramSignedSpeed_ne_zero S t (paramPreimage S (robotProj S r t) t)]
  ring

/-- Bundled Theorem `lem.supplmat` (`\eqref{vel}`--`\eqref{dot.omega}`, `tech.tex` lines 595--621).
Equations `\eqref{vel}` and `\eqref{dot.omega}` hold at every `t ∈ Δ`, while `\eqref{accel.norm}`,
`\eqref{accekl.tau}`, and `\eqref{accekl.n}` hold at every differentiability point of `\dot{r}`
(hence almost everywhere on `Δ`). -/
theorem thm_supplmat {S : MovingCurveSystem} {dMin dMax : ℝ}
    (hF : AssFocal S dMin dMax) {Δ : Set ℝ} (hΔ : IsOpen Δ) {r : ℝ → E2}
    (hr : IsPlanarRobot Δ r) (hop : ∀ t ∈ Δ, (r t, t) ∈ OpZone S dMin dMax) :
    (∀ t ∈ Δ,
      deriv r t =
        (⟪curveVel S (robotProj S r t) t, unitNormal S (robotProj S r t) t⟫_ℝ -
          deriv (robotSignedDist S r) t) • unitNormal S (robotProj S r t) t +
        (projTangentialSpeed S r t *
            (1 + signedCurv S (robotProj S r t) t * robotSignedDist S r t) +
          angularVel S (robotProj S r t) t * robotSignedDist S r t) •
          unitTangent S (robotProj S r t) t ∧
      HasDerivAt (fun θ ↦ angularVel S (robotProj S r θ) θ)
        (arcDeriv S (fun q ↦ angularVel S q t) (robotProj S r t) t *
          projTangentialSpeed S r t + angularAccel S (robotProj S r t) t) t ∧
      HasDerivAt (fun θ ↦ signedCurv S (robotProj S r θ) θ)
        (arcDeriv S (fun q ↦ signedCurv S q t) (robotProj S r t) t *
          projTangentialSpeed S r t + curvRate S (robotProj S r t) t) t) ∧
    (∀ t ∈ Δ, DifferentiableAt ℝ (deriv r) t →
      HasDerivAt (deriv (robotSignedDist S r))
        ((signedCurv S (robotProj S r t) t * robotVelTan S r t ^ 2 +
            2 * robotVelTan S r t * angularVel S (robotProj S r t) t -
            angularVel S (robotProj S r t) t ^ 2 * robotSignedDist S r t) /
          (1 + signedCurv S (robotProj S r t) t * robotSignedDist S r t) -
          signedCurv S (robotProj S r t) t *
            ⟪curveVel S (robotProj S r t) t, unitTangent S (robotProj S r t) t⟫_ℝ ^ 2 -
          2 * angularVel S (robotProj S r t) t *
            ⟪curveVel S (robotProj S r t) t, unitTangent S (robotProj S r t) t⟫_ℝ +
          ⟪curveAccel S (robotProj S r t) t, unitNormal S (robotProj S r t) t⟫_ℝ -
          robotAccelNorm S r t) t ∧
      HasDerivAt (robotVelTan S r)
        (robotAccelTan S r t +
          (angularVel S (robotProj S r t) t +
            signedCurv S (robotProj S r t) t * projTangentialSpeed S r t) *
            robotVelNorm S r t) t ∧
      HasDerivAt (robotVelNorm S r)
        (robotAccelNorm S r t -
          (angularVel S (robotProj S r t) t +
            signedCurv S (robotProj S r t) t * projTangentialSpeed S r t) *
            robotVelTan S r t) t) :=
  ⟨fun _ ht ↦ ⟨robotVel_eq_frame hF hΔ hr hop ht,
     hasDerivAt_angularVel_robotProj hF hΔ hr hop ht,
     hasDerivAt_signedCurv_robotProj hF hΔ hr hop ht⟩,
   fun _ ht hd2 ↦ ⟨hasDerivAt_deriv_robotSignedDist hF hΔ hr hop ht hd2,
     hasDerivAt_robotVelTan hF hΔ hr hop ht hd2,
     hasDerivAt_robotVelNorm hF hΔ hr hop ht hd2⟩⟩

end Papers.arxiv_2012_13240
