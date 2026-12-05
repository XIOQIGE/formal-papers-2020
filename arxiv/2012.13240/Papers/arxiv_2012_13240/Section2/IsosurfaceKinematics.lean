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

public import Papers.arxiv_2012_13240.Section2.IsosurfaceDefs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Three-Dimensional Isosurface Kinematics and Robot Motion Relations

Formalization of the second part of Section 2 (`\label{sec.3d}`, lines 1076–1238) from
`arXiv:2012.13240v1`: spatial derivatives of front velocity and unit normal (`\label{lem.bfor}`,
`\eqref{lrho}`–`\eqref{nnn}`), robot kinematic equations along trajectories (`\label{lem.veloc}`,
`\eqref{ddot1}`–`\eqref{ddot2}`), the repaired second-derivative formula for `f(t) = F(r(t), t)`
carrying the missing spatial-density factor `\rho`, and an explicit counterexample to the
unscaled printed equation `\eqref{ddot2}`.

## Main declarations

- `hasDerivAt_frontVel_tangent`, `hasDerivAt_frontVel_normal`, `hasDerivAt_isoNormal_normal`,
  `thm_bfor`: Theorem `\label{lem.bfor}` (`\eqref{lrho}`, `\eqref{lambdan}`, `\eqref{nnn}`).
- `fieldAlongRobot`, `altAlongRobot`, `fDotDivRho`, `lambdaHat`, `velHorizontalNormSq`,
  `velHorizontalSpeed`, `velTangentialComponent`: kinematic quantities along a trajectory.
- `thm_veloc_ddot1`, `thm_veloc_full_vel`, `thm_veloc_dot_rho`, `thm_veloc_dot_normal`,
  `thm_veloc_dot_lambda`, `thm_veloc_ddot2_repaired`, `thm_veloc`: Theorem `\label{lem.veloc}`
  with the repaired `\ddot{f}` formula.
- `counterexample_ddot2_unscaled`: counterexample demonstrating that `\eqref{ddot2}` requires
  the leading `\rho` factor derived in the proof.

## Source correspondence

- `\label{lem.bfor}`, `\eqref{lrho}`–`\eqref{nnn}`:
  `tech.tex` lines 1076–1129.
- `\label{lem.veloc}`, `\eqref{ddot1}`–`\eqref{ddot2}`:
  `tech.tex` lines 1131–1238.
-/

public section

namespace Papers.arxiv_2012_13240

open Filter Set ContinuousLinearMap
open scoped RealInnerProductSpace Topology

/-! ### Private calculus helpers -/

section Helpers

private lemma hasDerivAt_inner_real {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g : ℝ → E} {f' g' : E} {x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t ↦ ⟪f t, g t⟫) (⟪f x, g'⟫ + ⟪f', g x⟫) x :=
  hf.inner ℝ hg

private lemma hasDerivAt_space_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E3 × ℝ → E} {φ' : E3 × ℝ →L[ℝ] E} {r v : E3} {t : ℝ}
    (hφ : HasFDerivAt φ φ' (r, t)) :
    HasDerivAt (fun s : ℝ ↦ φ (r + s • v, t)) (φ' (v, 0)) 0 := by
  have hpath : HasDerivAt (fun s : ℝ ↦ (r + s • v, t)) (v, (0 : ℝ)) (0 : ℝ) := by
    simpa using ((((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add r).hasFDerivAt.prodMk
      (hasDerivAt_const (0 : ℝ) t).hasFDerivAt).hasDerivAt
  have hφ0 : HasFDerivAt φ φ' (r + (0 : ℝ) • v, t) := by simpa using hφ
  exact hφ0.comp_hasDerivAt (0 : ℝ) hpath

private lemma hasDerivAt_along_robot {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E3 × ℝ → E} {φ' : E3 × ℝ →L[ℝ] E} {r e : ℝ → E3} {v t : ℝ}
    (hφ : HasFDerivAt φ φ' (r t, t)) (hr : HasDerivAt r (v • e t) t) :
    HasDerivAt (fun θ ↦ φ (r θ, θ)) (φ' (v • e t, 1)) t := by
  have hpath : HasDerivAt (fun θ ↦ (r θ, θ)) (v • e t, (1 : ℝ)) t := by
    simpa using (hr.hasFDerivAt.prodMk (hasDerivAt_id' t).hasFDerivAt).hasDerivAt
  exact HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (l := φ) (f := fun θ ↦ (r θ, θ)) t hφ hpath

private lemma assSmoothn_open {F : E3 → ℝ → ℝ} {U WZ : Set (E3 × ℝ)}
    (hAss : AssSmoothn F U WZ) : IsOpen U :=
  (assSmoothn_def F U WZ ▸ hAss).1

private lemma assSmoothn_subset {F : E3 → ℝ → ℝ} {U WZ : Set (E3 × ℝ)}
    (hAss : AssSmoothn F U WZ) : WZ ⊆ U :=
  (assSmoothn_def F U WZ ▸ hAss).2.1

private lemma assSmoothn_contDiffAt {F : E3 → ℝ → ℝ} {U WZ : Set (E3 × ℝ)}
    (hAss : AssSmoothn F U WZ) {p : E3 × ℝ} (hp : p ∈ U) :
    ContDiffAt ℝ 2 (Function.uncurry F) p :=
  ((assSmoothn_def F U WZ ▸ hAss).2.2.1 p hp).contDiffAt ((assSmoothn_open hAss).mem_nhds hp)

private lemma assSmoothn_grad_ne_zero {F : E3 → ℝ → ℝ} {U WZ : Set (E3 × ℝ)}
    (hAss : AssSmoothn F U WZ) {p : E3 × ℝ} (hp : p ∈ U) :
    spatialGrad F p.1 p.2 ≠ 0 :=
  (assSmoothn_def F U WZ ▸ hAss).2.2.2 p hp

private lemma isRobotMotion_at {r e u : ℝ → E3} {v : ℝ} {I : Set ℝ}
    (hmot : IsRobotMotion r e u v I) {t : ℝ} (ht : t ∈ I) :
    ‖e t‖ = 1 ∧ HasDerivAt r (v • e t) t ∧ HasDerivAt e (u t) t ∧ ⟪u t, e t⟫ = 0 :=
  (isRobotMotion_def r e u v I ▸ hmot).2 t ht

end Helpers

/-! ### Spatial derivatives of front velocity and normal (`\label{lem.bfor}`) -/

section Bfor

/-- Tangential directional derivative `\eqref{lrho}` of the front velocity `\lambda`. -/
theorem hasDerivAt_frontVel_tangent {F : E3 → ℝ → ℝ} {r : E3} {t : ℝ}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (r, t)) (hgrad : spatialGrad F r t ≠ 0)
    {T : E3} (hT : ⟪T, isoNormal F r t⟫ = 0) :
    HasDerivAt (fun s ↦ frontVel F (r + s • T) t)
      (tripleProd (orbitalAngVel F r t) T (isoNormal F r t)) (0 : ℝ) := by
  have hd := hasDerivAt_space_line (v := T) (hasFDerivAt_frontVel hF hgrad)
  refine hd.congr_deriv ?_
  set N := isoNormal F r t
  set w := gradTimeDerivF F r t + frontVel F r t • spatialHess F r t N
  have hN := norm_isoNormal hgrad
  have hcr : cross3 N (cross3 (isoNormal F r t) w) = -tangentProj3 N w := by
    rw [tangentProj3_eq_neg_cross3_cross3 hN, neg_neg]
  have htp : tripleProd (orbitalAngVel F r t) T N =
      -⟪T, ‖spatialGrad F r t‖⁻¹ • tangentProj3 N w⟫ := by
    rw [tripleProd_cyclic_left, tripleProd_def, orbitalAngVel_eq hF hgrad,
      cross3_smul_right, cross3_smul_right, hcr, smul_neg, inner_neg_right]
  rw [htp, real_inner_smul_right, tangentProj3_def, inner_sub_right, real_inner_smul_right,
    hT, mul_zero, sub_zero, real_inner_comm]
  simp only [smul_apply, add_apply, comp_apply, coe_fst', coe_snd', innerSL_apply_apply,
    smul_eq_mul, mul_zero, add_zero, spatialDensity_def, w, N]
  rw [real_inner_comm T w, neg_mul]

/-- Normal directional derivative `\eqref{lambdan}` of the front velocity `\lambda`. -/
theorem hasDerivAt_frontVel_normal {F : E3 → ℝ → ℝ} {r : E3} {t : ℝ}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (r, t)) (hgrad : spatialGrad F r t ≠ 0) :
    HasDerivAt (fun s ↦ frontVel F (r + s • isoNormal F r t) t)
      (-densityTimeGrowth F r t) (0 : ℝ) := by
  have hd := hasDerivAt_space_line (v := isoNormal F r t) (hasFDerivAt_frontVel hF hgrad)
  refine hd.congr_deriv ?_
  rw [densityTimeGrowth_eq hF hgrad]
  simp only [smul_apply, add_apply, comp_apply, coe_fst', coe_snd', innerSL_apply_apply,
    smul_eq_mul, mul_zero, add_zero, spatialDensity_def, div_eq_inv_mul]
  ring

/-- Normal directional derivative `\eqref{nnn}` of the unit normal `N`. -/
theorem hasDerivAt_isoNormal_normal {F : E3 → ℝ → ℝ} {r : E3} {t : ℝ}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (r, t)) (hgrad : spatialGrad F r t ≠ 0) :
    HasDerivAt (fun s ↦ isoNormal F (r + s • isoNormal F r t) t)
      (densityTangentialGrad F r t) (0 : ℝ) := by
  have hd := hasDerivAt_space_line (v := isoNormal F r t) (hasFDerivAt_isoNormal hF hgrad)
  refine hd.congr_deriv ?_
  rw [densityTangentialGrad_eq hF hgrad]
  simp only [smul_apply, comp_apply, sub_apply, id_apply, smulRight_apply, innerSL_apply_apply,
    add_apply, coe_fst', coe_snd', zero_smul, add_zero, spatialDensity_def, tangentProj3_def,
    real_inner_comm]

/-- Theorem `\label{lem.bfor}` (`\eqref{lrho}`, `\eqref{lambdan}`, `\eqref{nnn}`): spatial
directional derivatives of `\lambda` and `N` in the working zone. -/
theorem thm_bfor {F : E3 → ℝ → ℝ} {U WZ : Set (E3 × ℝ)}
    (hAss : AssSmoothn F U WZ) {r : E3} {t : ℝ} (hp : (r, t) ∈ WZ) :
    (∀ T : E3, ⟪T, isoNormal F r t⟫ = 0 →
      HasDerivAt (fun s ↦ frontVel F (r + s • T) t)
        (tripleProd (orbitalAngVel F r t) T (isoNormal F r t)) (0 : ℝ)) ∧
    HasDerivAt (fun s ↦ frontVel F (r + s • isoNormal F r t) t)
      (-densityTimeGrowth F r t) (0 : ℝ) ∧
    HasDerivAt (fun s ↦ isoNormal F (r + s • isoNormal F r t) t)
      (densityTangentialGrad F r t) (0 : ℝ) := by
  have hpU := assSmoothn_subset hAss hp
  have hF := assSmoothn_contDiffAt hAss hpU
  have hgrad := assSmoothn_grad_ne_zero hAss hpU
  exact ⟨fun _ hT ↦ hasDerivAt_frontVel_tangent hF hgrad hT,
    hasDerivAt_frontVel_normal hF hgrad, hasDerivAt_isoNormal_normal hF hgrad⟩

end Bfor

/-! ### Kinematic quantities along a robot trajectory -/

section TrajectoryDefs

/-- Field value `f(t) := F(r(t), t)` along a robot trajectory `r`. -/
noncomputable def fieldAlongRobot (F : E3 → ℝ → ℝ) (r : ℝ → E3) (t : ℝ) : ℝ := F (r t) t
lemma fieldAlongRobot_def (F : E3 → ℝ → ℝ) (r : ℝ → E3) (t : ℝ) :
    fieldAlongRobot F r t = F (r t) t := by rfl
@[simp] lemma fieldAlongRobot_apply (F : E3 → ℝ → ℝ) (r : ℝ → E3) (t : ℝ) :
    fieldAlongRobot F r t = F (r t) t := by rfl

/-- Robot altitude `h(t) := \langle r(t), h \rangle` along a trajectory `r`. -/
noncomputable def altAlongRobot (hVec : E3) (r : ℝ → E3) (t : ℝ) : ℝ := ⟪r t, hVec⟫
lemma altAlongRobot_def (hVec : E3) (r : ℝ → E3) (t : ℝ) :
    altAlongRobot hVec r t = ⟪r t, hVec⟫ := by rfl
@[simp] lemma altAlongRobot_apply (hVec : E3) (r : ℝ → E3) (t : ℝ) :
    altAlongRobot hVec r t = ⟪r t, hVec⟫ := by rfl

/-- Density-normalized field rate `\dot{f}^\rho := \dot{f} / \rho`. -/
noncomputable def fDotDivRho (F : E3 → ℝ → ℝ) (r : ℝ → E3) (t : ℝ) : ℝ :=
  deriv (fieldAlongRobot F r) t / spatialDensity F (r t) t
lemma fDotDivRho_def (F : E3 → ℝ → ℝ) (r : ℝ → E3) (t : ℝ) :
    fDotDivRho F r t = deriv (fieldAlongRobot F r) t / spatialDensity F (r t) t := by rfl

/-- Relative normal speed `\widehat{\lambda} := \dot{f}^\rho + \lambda`. -/
noncomputable def lambdaHat (F : E3 → ℝ → ℝ) (r : ℝ → E3) (t : ℝ) : ℝ :=
  fDotDivRho F r t + frontVel F (r t) t
lemma lambdaHat_def (F : E3 → ℝ → ℝ) (r : ℝ → E3) (t : ℝ) :
    lambdaHat F r t = fDotDivRho F r t + frontVel F (r t) t := by rfl

/-- Radicand of the horizontal-section tangential speed `(\mathbf{V}^\tau)^2`
in `\eqref{def.vtau}`. -/
noncomputable def velHorizontalNormSq (F : E3 → ℝ → ℝ) (hVec : E3) (r : ℝ → E3) (v t : ℝ) : ℝ :=
  v ^ 2 * cosHorizAngle F hVec (r t) t ^ 2 -
    (deriv (altAlongRobot hVec r) t ^ 2 + lambdaHat F r t ^ 2 -
      2 * deriv (altAlongRobot hVec r) t * lambdaHat F r t * sinHorizAngle F hVec (r t) t)
lemma velHorizontalNormSq_def (F : E3 → ℝ → ℝ) (hVec : E3) (r : ℝ → E3) (v t : ℝ) :
    velHorizontalNormSq F hVec r v t =
      v ^ 2 * cosHorizAngle F hVec (r t) t ^ 2 -
        (deriv (altAlongRobot hVec r) t ^ 2 + lambdaHat F r t ^ 2 -
          2 * deriv (altAlongRobot hVec r) t * lambdaHat F r t * sinHorizAngle F hVec (r t) t) := by
  rfl

/-- Horizontal-section tangential speed `\mathbf{V}^\tau` in `\eqref{def.vtau}`. -/
noncomputable def velHorizontalSpeed (F : E3 → ℝ → ℝ) (hVec : E3) (r : ℝ → E3) (v t : ℝ) : ℝ :=
  Real.sqrt (velHorizontalNormSq F hVec r v t)
lemma velHorizontalSpeed_def (F : E3 → ℝ → ℝ) (hVec : E3) (r : ℝ → E3) (v t : ℝ) :
    velHorizontalSpeed F hVec r v t = Real.sqrt (velHorizontalNormSq F hVec r v t) := by rfl

/-- Tangential velocity vector `\mathbf{V}` in `\eqref{def.vast}`
for branch sign `sign \in \{\pm 1\}`. -/
noncomputable def velTangentialComponent (sign : ℝ) (F : E3 → ℝ → ℝ) (hVec : E3)
    (r : ℝ → E3) (v t : ℝ) : E3 :=
  ((sign * velHorizontalSpeed F hVec r v t) / cosHorizAngle F hVec (r t) t) •
      horizTangent F hVec (r t) t +
    ((lambdaHat F r t * sinHorizAngle F hVec (r t) t - deriv (altAlongRobot hVec r) t) /
      cosHorizAngle F hVec (r t) t) • tanProjVert F hVec (r t) t
lemma velTangentialComponent_def (sign : ℝ) (F : E3 → ℝ → ℝ) (hVec : E3)
    (r : ℝ → E3) (v t : ℝ) :
    velTangentialComponent sign F hVec r v t =
      ((sign * velHorizontalSpeed F hVec r v t) / cosHorizAngle F hVec (r t) t) •
          horizTangent F hVec (r t) t +
        ((lambdaHat F r t * sinHorizAngle F hVec (r t) t - deriv (altAlongRobot hVec r) t) /
          cosHorizAngle F hVec (r t) t) • tanProjVert F hVec (r t) t := by
  rfl

end TrajectoryDefs

/-! ### Robot kinematics relative to the isosurface (`\label{lem.veloc}`) -/

section Veloc

/-- First-order kinematic equations `\eqref{ddot1}` for `\dot{h}`, `\ddot{h}`, and `\dot{f}`. -/
theorem thm_veloc_ddot1 {F : E3 → ℝ → ℝ} {U WZ : Set (E3 × ℝ)}
    (hAss : AssSmoothn F U WZ) {hVec : E3} {r e u : ℝ → E3} {v : ℝ} {I : Set ℝ}
    (hmot : IsRobotMotion r e u v I) {t : ℝ} (ht : t ∈ I) (hp : (r t, t) ∈ WZ) :
    HasDerivAt (altAlongRobot hVec r) (v * ⟪e t, hVec⟫) t ∧
    HasDerivAt (fun θ ↦ v * ⟪e θ, hVec⟫) (v * ⟪u t, hVec⟫) t ∧
    HasDerivAt (fieldAlongRobot F r)
      (spatialDensity F (r t) t * (v * ⟪isoNormal F (r t) t, e t⟫ - frontVel F (r t) t)) t := by
  obtain ⟨_, hr, he, _⟩ := isRobotMotion_at hmot ht
  have hpU := assSmoothn_subset hAss hp
  have hF := assSmoothn_contDiffAt hAss hpU
  have hgrad := assSmoothn_grad_ne_zero hAss hpU
  have hh1 : HasDerivAt (altAlongRobot hVec r) (v * ⟪e t, hVec⟫) t := by
    have h1 := hasDerivAt_inner_real hr (hasDerivAt_const t hVec)
    rw [inner_zero_right, zero_add, real_inner_smul_left] at h1
    exact h1
  have hh2 : HasDerivAt (fun θ ↦ v * ⟪e θ, hVec⟫) (v * ⟪u t, hVec⟫) t := by
    simpa using (hasDerivAt_inner_real he (hasDerivAt_const t hVec)).const_mul v
  have hf1 : HasDerivAt (fieldAlongRobot F r)
      (spatialDensity F (r t) t * (v * ⟪isoNormal F (r t) t, e t⟫ - frontVel F (r t) t)) t := by
    have hd := hasDerivAt_along_robot (hasFDerivAt_field (hF.differentiableAt two_ne_zero)) hr
    refine hd.congr_deriv ?_
    simp only [add_apply, comp_apply, coe_fst', coe_snd', innerSL_apply_apply,
      real_inner_smul_right, smul_apply, smul_eq_mul, frontVel_eq hF hgrad, spatialDensity_def]
    rw [isoNormal_def, real_inner_smul_left]
    field_simp [norm_ne_zero_iff.mpr hgrad]
    ring
  exact ⟨hh1, hh2, hf1⟩

private lemma lambdaHat_eq_inner {F : E3 → ℝ → ℝ} {U WZ : Set (E3 × ℝ)}
    (hAss : AssSmoothn F U WZ) {r e u : ℝ → E3} {v : ℝ} {I : Set ℝ}
    (hmot : IsRobotMotion r e u v I) {t : ℝ} (ht : t ∈ I) (hp : (r t, t) ∈ WZ) :
    lambdaHat F r t = v * ⟪isoNormal F (r t) t, e t⟫ := by
  have hpU := assSmoothn_subset hAss hp
  have hgrad := assSmoothn_grad_ne_zero hAss hpU
  have hρ0 : spatialDensity F (r t) t ≠ 0 := spatialDensity_ne_zero hgrad
  have hf := (thm_veloc_ddot1 (hVec := 0) hAss hmot ht hp).2.2
  rw [lambdaHat_def, fDotDivRho_def, hf.deriv, mul_div_cancel_left₀ _ hρ0, sub_add_cancel]

/-- Velocity decomposition `\eqref{full.vel}` and tangential speed `\eqref{def.vast}`,
`\eqref{def.vtau}`. -/
theorem thm_veloc_full_vel {F : E3 → ℝ → ℝ} {U WZ : Set (E3 × ℝ)}
    (hAss : AssSmoothn F U WZ) {hVec : E3} (hh : ‖hVec‖ = 1)
    {r e u : ℝ → E3} {v : ℝ} {I : Set ℝ}
    (hmot : IsRobotMotion r e u v I) {t : ℝ} (ht : t ∈ I) (hp : (r t, t) ∈ WZ)
    (hlt : |sinHorizAngle F hVec (r t) t| < 1) :
    let sign : ℝ := if 0 ≤ ⟪-(v • e t), horizTangent F hVec (r t) t⟫ then 1 else -1
    0 ≤ velHorizontalNormSq F hVec r v t ∧
    (sign = 1 ∨ sign = -1) ∧
    ⟪velTangentialComponent sign F hVec r v t, isoNormal F (r t) t⟫ = 0 ∧
    v • e t = lambdaHat F r t • isoNormal F (r t) t -
      velTangentialComponent sign F hVec r v t := by
  intro sign
  have hpU := assSmoothn_subset hAss hp
  have hgrad := assSmoothn_grad_ne_zero hAss hpU
  have he_norm : ‖e t‖ = 1 := (isRobotMotion_at hmot ht).1
  have horth := orthonormal_isosurfaceFrame hh hgrad hlt
  let N := isoNormal F (r t) t
  let htan := tanProjVert F hVec (r t) t
  let τ := horizTangent F hVec (r t) t
  let s := sinHorizAngle F hVec (r t) t
  let c := cosHorizAngle F hVec (r t) t
  have hcpos : 0 < c := cosHorizAngle_pos_of_abs_lt hlt
  have hsc : s ^ 2 + c ^ 2 = 1 := sinHorizAngle_sq_add_cosHorizAngle_sq hh hgrad
  have hN : ‖N‖ = 1 := norm_isoNormal hgrad
  have hN_htan : ⟪N, htan⟫ = 0 := by
    simpa [N, htan] using horth.2 (i := 0) (j := 1) (by decide)
  have hN_τ : ⟪N, τ⟫ = 0 := by
    simpa [N, τ] using horth.2 (i := 0) (j := 2) (by decide)
  have hhtan_norm : ‖htan‖ = 1 := by simpa [htan] using horth.1 1
  have hτ_norm : ‖τ‖ = 1 := by simpa [τ] using horth.1 2
  have hN_coord : ⟪v • e t, N⟫ = lambdaHat F r t := by
    rw [real_inner_smul_left, real_inner_comm, lambdaHat_eq_inner hAss hmot ht hp]
  have hhdot : deriv (altAlongRobot hVec r) t = v * ⟪e t, hVec⟫ :=
    (thm_veloc_ddot1 hAss hmot ht hp).1.deriv
  have hhtan_coord : ⟪v • e t, htan⟫ =
      (deriv (altAlongRobot hVec r) t - lambdaHat F r t * s) / c := by
    have hh_eq : hVec = s • N + c • htan :=
      hVec_eq_sin_smul_isoNormal_add_cos_smul_tanProjVert hlt
    have h1 : deriv (altAlongRobot hVec r) t = s * lambdaHat F r t + c * ⟪v • e t, htan⟫ := by
      rw [hhdot, ← real_inner_smul_left, hh_eq, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, hN_coord]
    rw [h1]; field_simp [hcpos.ne']; ring
  have hrepr : v • e t = ⟪v • e t, N⟫ • N + ⟪v • e t, htan⟫ • htan + ⟪v • e t, τ⟫ • τ :=
    isosurfaceFrame_repr hh hgrad hlt (v • e t)
  have hnorm_sq : v ^ 2 = ⟪v • e t, N⟫ ^ 2 + ⟪v • e t, htan⟫ ^ 2 + ⟪v • e t, τ⟫ ^ 2 := by
    have hve : ‖v • e t‖ ^ 2 = v ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, he_norm, one_pow, mul_one]
    have hortho_sum : ‖⟪v • e t, N⟫ • N + ⟪v • e t, htan⟫ • htan + ⟪v • e t, τ⟫ • τ‖ ^ 2 =
        ⟪v • e t, N⟫ ^ 2 + ⟪v • e t, htan⟫ ^ 2 + ⟪v • e t, τ⟫ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        hN_htan, hN_τ,
        show ⟪htan, N⟫ = 0 by rw [real_inner_comm, hN_htan],
        show ⟪τ, N⟫ = 0 by rw [real_inner_comm, hN_τ],
        show ⟪htan, τ⟫ = 0 by simpa [htan, τ] using horth.2 (i := 1) (j := 2) (by decide),
        show ⟪τ, htan⟫ = 0 by simpa [htan, τ] using horth.2 (i := 2) (j := 1) (by decide)]
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        hN, hhtan_norm, hτ_norm]
      ring
    exact Eq.trans hve.symm ((congrArg (fun x ↦ ‖x‖ ^ 2) hrepr).trans hortho_sum)
  have hrad : velHorizontalNormSq F hVec r v t = (c * ⟪v • e t, τ⟫) ^ 2 := by
    rw [velHorizontalNormSq_def]
    have hmul : c ^ 2 * v ^ 2 =
        c ^ 2 * (⟪v • e t, N⟫ ^ 2 + ⟪v • e t, htan⟫ ^ 2 + ⟪v • e t, τ⟫ ^ 2) :=
      congrArg (fun x ↦ c ^ 2 * x) hnorm_sq
    rw [hN_coord, hhtan_coord] at hmul
    have hsq_c : c ^ 2 = 1 - s ^ 2 := by linarith
    calc
      v ^ 2 * c ^ 2 - (deriv (altAlongRobot hVec r) t ^ 2 + lambdaHat F r t ^ 2 -
          2 * deriv (altAlongRobot hVec r) t * lambdaHat F r t * s)
        = c ^ 2 * v ^ 2 - (deriv (altAlongRobot hVec r) t ^ 2 + lambdaHat F r t ^ 2 -
          2 * deriv (altAlongRobot hVec r) t * lambdaHat F r t * s) := by ring
      _ = c ^ 2 * (lambdaHat F r t ^ 2 +
            ((deriv (altAlongRobot hVec r) t - lambdaHat F r t * s) / c) ^ 2 +
            ⟪v • e t, τ⟫ ^ 2) -
          (deriv (altAlongRobot hVec r) t ^ 2 + lambdaHat F r t ^ 2 -
            2 * deriv (altAlongRobot hVec r) t * lambdaHat F r t * s) := by rw [hmul]
      _ = c ^ 2 * lambdaHat F r t ^ 2 + (deriv (altAlongRobot hVec r) t - lambdaHat F r t * s) ^ 2 +
            (c * ⟪v • e t, τ⟫) ^ 2 -
          (deriv (altAlongRobot hVec r) t ^ 2 + lambdaHat F r t ^ 2 -
            2 * deriv (altAlongRobot hVec r) t * lambdaHat F r t * s) := by
          field_simp [hcpos.ne']
      _ = (1 - s ^ 2) * lambdaHat F r t ^ 2 +
            (deriv (altAlongRobot hVec r) t - lambdaHat F r t * s) ^ 2 +
            (c * ⟪v • e t, τ⟫) ^ 2 -
          (deriv (altAlongRobot hVec r) t ^ 2 + lambdaHat F r t ^ 2 -
            2 * deriv (altAlongRobot hVec r) t * lambdaHat F r t * s) := by rw [hsq_c]
      _ = (c * ⟪v • e t, τ⟫) ^ 2 := by ring
  have hnonneg : 0 ≤ velHorizontalNormSq F hVec r v t := by rw [hrad]; positivity
  have hsign_cases : sign = 1 ∨ sign = -1 := by
    dsimp only [sign]; split_ifs <;> simp
  have hspeed : velHorizontalSpeed F hVec r v t = c * |⟪v • e t, τ⟫| := by
    rw [velHorizontalSpeed_def, hrad, Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos hcpos]
  have hτ_coeff : (sign * velHorizontalSpeed F hVec r v t) / c = -⟪v • e t, τ⟫ := by
    rw [hspeed]
    have hdiv : (sign * (c * |⟪v • e t, τ⟫|)) / c = sign * |⟪v • e t, τ⟫| := by
      field_simp [hcpos.ne']
    rw [hdiv]
    dsimp only [sign]
    split_ifs with hpos
    · rw [inner_neg_left] at hpos
      have hle : ⟪v • e t, τ⟫ ≤ 0 := by linarith
      rw [abs_of_nonpos hle]; ring
    · rw [inner_neg_left, not_le] at hpos
      have hgt : 0 < ⟪v • e t, τ⟫ := by linarith
      rw [abs_of_pos hgt]; ring
  have hV_eq : velTangentialComponent sign F hVec r v t =
      (-⟪v • e t, τ⟫) • τ + (-⟪v • e t, htan⟫) • htan := by
    rw [velTangentialComponent_def, hτ_coeff, hhtan_coord]
    congr 2
    dsimp only [s, c]
    field_simp [hcpos.ne']; ring
  have h1 : ⟪τ, N⟫ = 0 := by rw [real_inner_comm]; exact hN_τ
  have h2 : ⟪htan, N⟫ = 0 := by rw [real_inner_comm]; exact hN_htan
  have hV_orth : ⟪velTangentialComponent sign F hVec r v t, N⟫ = 0 := by
    simp only [hV_eq, inner_add_left, real_inner_smul_left, h1, h2]
    ring
  have hdecomp : v • e t = lambdaHat F r t • N - velTangentialComponent sign F hVec r v t := by
    rw [hrepr, hN_coord, hV_eq, neg_smul, neg_smul, sub_eq_add_neg, neg_add, neg_neg, neg_neg]
    abel
  exact ⟨hnonneg, hsign_cases, hV_orth, hdecomp⟩

private lemma inner_tangential_of_decomp {F : E3 → ℝ → ℝ} {U WZ : Set (E3 × ℝ)}
    (hAss : AssSmoothn F U WZ) {r e u : ℝ → E3} {v : ℝ} {I : Set ℝ}
    (hmot : IsRobotMotion r e u v I) {t : ℝ} (ht : t ∈ I) (hp : (r t, t) ∈ WZ)
    {V : E3} (hV : v • e t = lambdaHat F r t • isoNormal F (r t) t - V) :
    ⟪V, isoNormal F (r t) t⟫ = 0 := by
  have hpU := assSmoothn_subset hAss hp
  have hgrad := assSmoothn_grad_ne_zero hAss hpU
  have hN := norm_isoNormal hgrad
  have hV_eq : V = lambdaHat F r t • isoNormal F (r t) t - v • e t := by rw [hV]; abel
  rw [hV_eq, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hN, one_pow,
    mul_one, real_inner_smul_left, real_inner_comm (isoNormal F (r t) t) (e t),
    lambdaHat_eq_inner hAss hmot ht hp, sub_self]

/-- Derivative `\eqref{dot.rho1}` of the spatial density `\rho(r(t), t)` along the robot path. -/
theorem thm_veloc_dot_rho {F : E3 → ℝ → ℝ} {U WZ : Set (E3 × ℝ)}
    (hAss : AssSmoothn F U WZ) {r e u : ℝ → E3} {v : ℝ} {I : Set ℝ}
    (hmot : IsRobotMotion r e u v I) {t : ℝ} (ht : t ∈ I) (hp : (r t, t) ∈ WZ)
    {V : E3} (hV : v • e t = lambdaHat F r t • isoNormal F (r t) t - V) :
    HasDerivAt (fun θ ↦ spatialDensity F (r θ) θ)
      (deriv (fieldAlongRobot F r) t * densityNormalGrowth F (r t) t -
        spatialDensity F (r t) t * ⟪densityTangentialGrad F (r t) t, V⟫ +
        spatialDensity F (r t) t * densityTimeGrowth F (r t) t) t := by
  have hpU := assSmoothn_subset hAss hp
  have hF := assSmoothn_contDiffAt hAss hpU
  have hgrad := assSmoothn_grad_ne_zero hAss hpU
  have hρ0 : spatialDensity F (r t) t ≠ 0 := spatialDensity_ne_zero hgrad
  have hd := hasDerivAt_along_robot (hasFDerivAt_spatialDensity hF hgrad)
    (isRobotMotion_at hmot ht).2.1
  refine hd.congr_deriv ?_
  have hV_orth : ⟪V, isoNormal F (r t) t⟫ = 0 := inner_tangential_of_decomp hAss hmot ht hp hV
  have hV_orth' : ⟪isoNormal F (r t) t, V⟫ = 0 := by rw [real_inner_comm]; exact hV_orth
  have hsymm : ⟪isoNormal F (r t) t, spatialHess F (r t) t V⟫ =
      ⟪spatialHess F (r t) t (isoNormal F (r t) t), V⟫ := by
    rw [real_inner_comm, inner_spatialHess_symm hF (isoNormal F (r t) t) V]
  have htan_inner : ⟪spatialHess F (r t) t (isoNormal F (r t) t), V⟫ =
      spatialDensity F (r t) t * ⟪densityTangentialGrad F (r t) t, V⟫ := by
    rw [densityTangentialGrad_eq hF hgrad, spatialDensity_def, real_inner_smul_left,
      tangentProj3_def, inner_sub_left, real_inner_smul_left, hV_orth', mul_zero, sub_zero,
      ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hgrad), one_mul]
  have hnorm_inner : ⟪isoNormal F (r t) t, spatialHess F (r t) t (isoNormal F (r t) t)⟫ =
      spatialDensity F (r t) t * densityNormalGrowth F (r t) t := by
    rw [densityNormalGrowth_eq hF hgrad, spatialDensity_def, real_inner_comm,
      mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hgrad)]
  have htime_inner : ⟪isoNormal F (r t) t, gradTimeDerivF F (r t) t⟫ =
      spatialDensity F (r t) t * densityTimeGrowth F (r t) t -
        frontVel F (r t) t * (spatialDensity F (r t) t * densityNormalGrowth F (r t) t) := by
    rw [densityTimeGrowth_eq hF hgrad, densityNormalGrowth_eq hF hgrad, spatialDensity_def,
      inner_add_left, real_inner_smul_left,
      real_inner_comm (isoNormal F (r t) t) (gradTimeDerivF F (r t) t)]
    field_simp [norm_ne_zero_iff.mpr hgrad]; ring
  simp only [comp_apply, add_apply, coe_fst', coe_snd', smulRight_apply, innerSL_apply_apply,
    one_smul]
  rw [hV, lambdaHat_def, fDotDivRho_def, add_smul, map_sub, map_add, map_smul, map_smul,
    inner_add_right, inner_sub_right, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, hsymm, htan_inner, hnorm_inner, htime_inner]
  field_simp [hρ0]; ring

/-- Derivative `\eqref{dot.nn1}` of the unit normal `N(r(t), t)` along the robot path. -/
theorem thm_veloc_dot_normal {F : E3 → ℝ → ℝ} {U WZ : Set (E3 × ℝ)}
    (hAss : AssSmoothn F U WZ) {r e u : ℝ → E3} {v : ℝ} {I : Set ℝ}
    (hmot : IsRobotMotion r e u v I) {t : ℝ} (ht : t ∈ I) (hp : (r t, t) ∈ WZ)
    {V : E3} (hV : v • e t = lambdaHat F r t • isoNormal F (r t) t - V) :
    HasDerivAt (fun θ ↦ isoNormal F (r θ) θ)
      (fDotDivRho F r t • densityTangentialGrad F (r t) t +
        shapeOp F (r t) t V + cross3 (orbitalAngVel F (r t) t) (isoNormal F (r t) t)) t := by
  have hpU := assSmoothn_subset hAss hp
  have hF := assSmoothn_contDiffAt hAss hpU
  have hgrad := assSmoothn_grad_ne_zero hAss hpU
  have hd := hasDerivAt_along_robot (hasFDerivAt_isoNormal hF hgrad)
    (isRobotMotion_at hmot ht).2.1
  refine hd.congr_deriv ?_
  let P : E3 →L[ℝ] E3 := ContinuousLinearMap.id ℝ E3 -
    (innerSL ℝ (isoNormal F (r t) t)).smulRight (isoNormal F (r t) t)
  have hP_apply : ∀ w : E3, (spatialDensity F (r t) t)⁻¹ • P w =
      ‖spatialGrad F (r t) t‖⁻¹ • tangentProj3 (isoNormal F (r t) t) w := fun w ↦ by
    simp [P, spatialDensity_def, tangentProj3_def, real_inner_comm]
  have h1 : (spatialDensity F (r t) t)⁻¹ • P (spatialHess F (r t) t (isoNormal F (r t) t)) =
      densityTangentialGrad F (r t) t := by
    rw [hP_apply, densityTangentialGrad_eq hF hgrad]
  have h2 : (spatialDensity F (r t) t)⁻¹ • P (spatialHess F (r t) t V) =
      -shapeOp F (r t) t V := by
    rw [hP_apply, shapeOp_eq hF hgrad V, neg_neg]
  have h3 : (spatialDensity F (r t) t)⁻¹ •
      (frontVel F (r t) t • P (spatialHess F (r t) t (isoNormal F (r t) t))) +
        (spatialDensity F (r t) t)⁻¹ • P (gradTimeDerivF F (r t) t) =
      cross3 (orbitalAngVel F (r t) t) (isoNormal F (r t) t) := by
    rw [← smul_add, ← map_smul, ← map_add, hP_apply, orbitalAngVel_eq hF hgrad,
      cross3_smul_right, cross3_smul_left, cross3_anticomm _ (isoNormal F (r t) t),
      ← tangentProj3_eq_neg_cross3_cross3 (norm_isoNormal hgrad), add_comm]
  simp only [smul_apply, comp_apply, add_apply, coe_fst', coe_snd', smulRight_apply, one_smul]
  rw [hV, lambdaHat_def, add_smul, map_sub, map_add, map_add, map_smul, map_smul]
  dsimp only [P] at h1 h2 h3
  rw [map_sub, map_add, map_smul, map_smul, smul_add, smul_sub, smul_add,
    smul_comm (spatialDensity F (r t) t)⁻¹ (fDotDivRho F r t), h1, h2, sub_neg_eq_add,
    add_right_comm (_ + _) (shapeOp F (r t) t V), add_assoc (fDotDivRho F r t • _),
    h3, add_right_comm (fDotDivRho F r t • _)]

/-- Derivative `\eqref{dot.ll1}` of the front velocity `\lambda(r(t), t)` along the robot path. -/
theorem thm_veloc_dot_lambda {F : E3 → ℝ → ℝ} {U WZ : Set (E3 × ℝ)}
    (hAss : AssSmoothn F U WZ) {r e u : ℝ → E3} {v : ℝ} {I : Set ℝ}
    (hmot : IsRobotMotion r e u v I) {t : ℝ} (ht : t ∈ I) (hp : (r t, t) ∈ WZ)
    {V : E3} (hV : v • e t = lambdaHat F r t • isoNormal F (r t) t - V) :
    HasDerivAt (fun θ ↦ frontVel F (r θ) θ)
      (frontAccel F (r t) t - tripleProd (orbitalAngVel F (r t) t) V (isoNormal F (r t) t) -
        fDotDivRho F r t * densityTimeGrowth F (r t) t) t := by
  have hpU := assSmoothn_subset hAss hp
  have hF := assSmoothn_contDiffAt hAss hpU
  have hgrad := assSmoothn_grad_ne_zero hAss hpU
  have hd := hasDerivAt_along_robot (hasFDerivAt_frontVel hF hgrad)
    (isRobotMotion_at hmot ht).2.1
  refine hd.congr_deriv ?_
  have hV_orth : ⟪V, isoNormal F (r t) t⟫ = 0 := inner_tangential_of_decomp hAss hmot ht hp hV
  have h1 : -(spatialDensity F (r t) t)⁻¹ *
      ⟪gradTimeDerivF F (r t) t +
          frontVel F (r t) t • spatialHess F (r t) t (isoNormal F (r t) t),
        isoNormal F (r t) t⟫ = -densityTimeGrowth F (r t) t := by
    rw [densityTimeGrowth_eq hF hgrad]
    simp [spatialDensity_def, div_eq_inv_mul]
  have h2 : -(spatialDensity F (r t) t)⁻¹ *
      ⟪gradTimeDerivF F (r t) t +
          frontVel F (r t) t • spatialHess F (r t) t (isoNormal F (r t) t), V⟫ =
      tripleProd (orbitalAngVel F (r t) t) V (isoNormal F (r t) t) := by
    have hcr : cross3 (isoNormal F (r t) t)
        (cross3 (isoNormal F (r t) t)
          (gradTimeDerivF F (r t) t +
            frontVel F (r t) t • spatialHess F (r t) t (isoNormal F (r t) t))) =
        -tangentProj3 (isoNormal F (r t) t)
          (gradTimeDerivF F (r t) t +
            frontVel F (r t) t • spatialHess F (r t) t (isoNormal F (r t) t)) := by
      rw [tangentProj3_eq_neg_cross3_cross3 (norm_isoNormal hgrad), neg_neg]
    rw [tripleProd_cyclic_left, tripleProd_def, orbitalAngVel_eq hF hgrad, cross3_smul_right,
      cross3_smul_right, real_inner_smul_right, hcr, inner_neg_right, tangentProj3_def,
      inner_sub_right, real_inner_smul_right, hV_orth, mul_zero, sub_zero, real_inner_comm]
    simp [spatialDensity_def]
  have h3 : -(spatialDensity F (r t) t)⁻¹ *
      (frontVel F (r t) t *
          ⟪gradTimeDerivF F (r t) t +
              frontVel F (r t) t • spatialHess F (r t) t (isoNormal F (r t) t),
            isoNormal F (r t) t⟫ +
        (secondTimeDerivF F (r t) t +
          frontVel F (r t) t * ⟪gradTimeDerivF F (r t) t, isoNormal F (r t) t⟫)) =
      frontAccel F (r t) t := by
    rw [frontAccel_eq hF hgrad, densityTimeGrowth_eq hF hgrad]
    simp [spatialDensity_def, div_eq_inv_mul]; ring
  simp only [smul_apply, add_apply, comp_apply, coe_fst', coe_snd', innerSL_apply_apply,
    smul_eq_mul, mul_one]
  rw [hV, lambdaHat_def, add_smul, inner_sub_right, inner_add_right,
    real_inner_smul_right, real_inner_smul_right]
  calc
    -(spatialDensity F (r t) t)⁻¹ *
        (fDotDivRho F r t *
            ⟪gradTimeDerivF F (r t) t +
                frontVel F (r t) t • spatialHess F (r t) t (isoNormal F (r t) t),
              isoNormal F (r t) t⟫ +
          frontVel F (r t) t *
            ⟪gradTimeDerivF F (r t) t +
                frontVel F (r t) t • spatialHess F (r t) t (isoNormal F (r t) t),
              isoNormal F (r t) t⟫ -
          ⟪gradTimeDerivF F (r t) t +
              frontVel F (r t) t • spatialHess F (r t) t (isoNormal F (r t) t), V⟫ +
          (secondTimeDerivF F (r t) t +
            frontVel F (r t) t * ⟪gradTimeDerivF F (r t) t, isoNormal F (r t) t⟫))
      = fDotDivRho F r t *
          (-(spatialDensity F (r t) t)⁻¹ *
            ⟪gradTimeDerivF F (r t) t +
                frontVel F (r t) t • spatialHess F (r t) t (isoNormal F (r t) t),
              isoNormal F (r t) t⟫) -
          (-(spatialDensity F (r t) t)⁻¹ *
            ⟪gradTimeDerivF F (r t) t +
                frontVel F (r t) t • spatialHess F (r t) t (isoNormal F (r t) t), V⟫) +
          (-(spatialDensity F (r t) t)⁻¹ *
            (frontVel F (r t) t *
                ⟪gradTimeDerivF F (r t) t +
                    frontVel F (r t) t • spatialHess F (r t) t (isoNormal F (r t) t),
                  isoNormal F (r t) t⟫ +
              (secondTimeDerivF F (r t) t +
                frontVel F (r t) t * ⟪gradTimeDerivF F (r t) t, isoNormal F (r t) t⟫))) := by
          ring
    _ = fDotDivRho F r t * (-densityTimeGrowth F (r t) t) -
          tripleProd (orbitalAngVel F (r t) t) V (isoNormal F (r t) t) +
          frontAccel F (r t) t := by rw [h1, h2, h3]
    _ = frontAccel F (r t) t -
          tripleProd (orbitalAngVel F (r t) t) V (isoNormal F (r t) t) -
          fDotDivRho F r t * densityTimeGrowth F (r t) t := by ring

/-- Repaired second time derivative `\eqref{ddot2}` of `f(t) = F(r(t), t)` along the robot path,
carrying the leading spatial-density factor `\rho` omitted in the printed statement of
`\eqref{ddot2}` (`tech.tex` line 1163). -/
theorem thm_veloc_ddot2_repaired {F : E3 → ℝ → ℝ} {U WZ : Set (E3 × ℝ)}
    (hAss : AssSmoothn F U WZ) {r e u : ℝ → E3} {v : ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hmot : IsRobotMotion r e u v I) {t : ℝ} (ht : t ∈ I)
    (hp : (r t, t) ∈ WZ)
    {V : E3} (hV : v • e t = lambdaHat F r t • isoNormal F (r t) t - V) :
    HasDerivAt (deriv (fieldAlongRobot F r))
      (spatialDensity F (r t) t *
        (v * ⟪isoNormal F (r t) t, u t⟫ - secondFundForm F (r t) t V +
          2 * tripleProd (orbitalAngVel F (r t) t) V (isoNormal F (r t) t) -
          frontAccel F (r t) t +
          fDotDivRho F r t *
            (fDotDivRho F r t * densityNormalGrowth F (r t) t -
              2 * ⟪densityTangentialGrad F (r t) t, V⟫ +
              2 * densityTimeGrowth F (r t) t))) t := by
  have hpU := assSmoothn_subset hAss hp
  have hF := assSmoothn_contDiffAt hAss hpU
  have hgrad := assSmoothn_grad_ne_zero hAss hpU
  have hρ0 : spatialDensity F (r t) t ≠ 0 := spatialDensity_ne_zero hgrad
  have hcont_r : ContinuousAt r t := (isRobotMotion_at hmot ht).2.1.continuousAt
  have hpath_cont : ContinuousAt (fun θ ↦ (r θ, θ)) t := hcont_r.prodMk continuousAt_id
  have hev_I : ∀ᶠ θ in 𝓝 t, θ ∈ I := hI.mem_nhds ht
  have hev_U : ∀ᶠ θ in 𝓝 t, (r θ, θ) ∈ U :=
    hpath_cont.tendsto ((assSmoothn_open hAss).mem_nhds hpU)
  have hev_fdot : deriv (fieldAlongRobot F r) =ᶠ[𝓝 t]
      fun θ ↦ spatialDensity F (r θ) θ *
        (v * ⟪isoNormal F (r θ) θ, e θ⟫ - frontVel F (r θ) θ) := by
    filter_upwards [hev_I, hev_U] with θ hθI hθU
    have hθF := assSmoothn_contDiffAt hAss hθU
    have hθg : spatialGrad F (r θ) θ ≠ 0 := assSmoothn_grad_ne_zero hAss hθU
    obtain ⟨_, hrθ, _, _⟩ := isRobotMotion_at hmot hθI
    have hdθ : HasDerivAt (fieldAlongRobot F r)
        (spatialDensity F (r θ) θ * (v * ⟪isoNormal F (r θ) θ, e θ⟫ - frontVel F (r θ) θ)) θ := by
      have hd := hasDerivAt_along_robot
        (hasFDerivAt_field (hθF.differentiableAt two_ne_zero)) hrθ
      refine hd.congr_deriv ?_
      simp only [add_apply, comp_apply, coe_fst', coe_snd', innerSL_apply_apply,
        real_inner_smul_right, smul_apply, smul_eq_mul, frontVel_eq hθF hθg, spatialDensity_def]
      rw [isoNormal_def, real_inner_smul_left]
      field_simp [norm_ne_zero_iff.mpr hθg]; ring
    exact hdθ.deriv
  have hd_ρ := thm_veloc_dot_rho hAss hmot ht hp hV
  have hd_N := thm_veloc_dot_normal hAss hmot ht hp hV
  have hd_lam := thm_veloc_dot_lambda hAss hmot ht hp hV
  have hd_e := (isRobotMotion_at hmot ht).2.2.1
  have hd_inner : HasDerivAt (fun θ ↦ v * ⟪isoNormal F (r θ) θ, e θ⟫ - frontVel F (r θ) θ)
      (v * (⟪isoNormal F (r t) t, u t⟫ +
        ⟪fDotDivRho F r t • densityTangentialGrad F (r t) t +
          shapeOp F (r t) t V + cross3 (orbitalAngVel F (r t) t) (isoNormal F (r t) t), e t⟫) -
        (frontAccel F (r t) t - tripleProd (orbitalAngVel F (r t) t) V (isoNormal F (r t) t) -
          fDotDivRho F r t * densityTimeGrowth F (r t) t)) t :=
    ((hasDerivAt_inner_real hd_N hd_e).const_mul v).sub hd_lam
  have hd_prod := hd_ρ.mul hd_inner
  refine (hd_prod.congr_of_eventuallyEq hev_fdot).congr_deriv ?_
  set N := isoNormal F (r t) t
  set ρ := spatialDensity F (r t) t
  set fdr := fDotDivRho F r t
  set gtan := densityTangentialGrad F (r t) t
  set gn := densityNormalGrowth F (r t) t
  set gt := densityTimeGrowth F (r t) t
  set ω := orbitalAngVel F (r t) t
  set S_V := shapeOp F (r t) t V
  have hN := norm_isoNormal hgrad
  have hgtan_N : ⟪gtan, N⟫ = 0 := by
    rw [show gtan = densityTangentialGrad F (r t) t from rfl, densityTangentialGrad_eq hF hgrad,
      real_inner_smul_left, inner_tangentProj3_left hN, mul_zero]
  have hSV_N : ⟪S_V, N⟫ = 0 := by
    rw [show S_V = shapeOp F (r t) t V from rfl, shapeOp_eq hF hgrad V, inner_neg_left,
      real_inner_smul_left, inner_tangentProj3_left hN, mul_zero, neg_zero]
  have hωN_N : ⟪cross3 ω N, N⟫ = 0 := by
    rw [real_inner_comm]; exact inner_cross3_self ω N
  have hdN_V : v * ⟪fdr • gtan + S_V + cross3 ω N, e t⟫ =
      -fdr * ⟪gtan, V⟫ - secondFundForm F (r t) t V + tripleProd ω V N := by
    have hve : v * ⟪fdr • gtan + S_V + cross3 ω N, e t⟫ =
        ⟪fdr • gtan + S_V + cross3 ω N, v • e t⟫ := by
      rw [real_inner_smul_right]
    rw [hve, hV, lambdaHat_def, add_smul, sub_eq_add_neg, inner_add_right, inner_add_right,
      inner_neg_right, real_inner_smul_right, real_inner_smul_right]
    have horth_N : ⟪fdr • gtan + S_V + cross3 ω N, N⟫ = 0 := by
      rw [inner_add_left, inner_add_left, real_inner_smul_left, hgtan_N, hSV_N, hωN_N]; ring
    rw [horth_N, mul_zero, mul_zero, add_zero, zero_add, inner_add_left, inner_add_left,
      real_inner_smul_left, ← secondFundForm_def,
      show ⟪cross3 ω N, V⟫ = -tripleProd ω V N by
        rw [real_inner_comm, ← tripleProd_def, tripleProd_cyclic_right,
          tripleProd_cyclic_right, tripleProd_swap_right]]
    ring
  have hfdr_eq : v * ⟪N, e t⟫ - frontVel F (r t) t = fdr := by
    have h1 : lambdaHat F r t = v * ⟪N, e t⟫ := lambdaHat_eq_inner hAss hmot ht hp
    rw [lambdaHat_def] at h1
    linarith
  have hfdot_eq : deriv (fieldAlongRobot F r) t = ρ * fdr := by
    rw [show fdr = fDotDivRho F r t from rfl, fDotDivRho_def, mul_div_cancel₀ _ hρ0]
  rw [hfdr_eq, hfdot_eq, mul_add v, hdN_V]
  ring

/-- Theorem `\label{lem.veloc}` (`\eqref{ddot1}`, `\eqref{full.vel}`, `\eqref{def.vast}`,
`\eqref{def.vtau}`, `\eqref{dot.rho1}`, `\eqref{dot.nn1}`, `\eqref{dot.ll1}`, and repaired
`\eqref{ddot2}`): complete kinematic relations for a robot moving in the working zone where the
isosurface normal is not vertical. -/
theorem thm_veloc {F : E3 → ℝ → ℝ} {U WZ : Set (E3 × ℝ)}
    (hAss : AssSmoothn F U WZ) {hVec : E3} (hh : ‖hVec‖ = 1)
    {r e u : ℝ → E3} {v : ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hmot : IsRobotMotion r e u v I) {t : ℝ} (ht : t ∈ I)
    (hp : (r t, t) ∈ WZ) (hlt : |sinHorizAngle F hVec (r t) t| < 1) :
    let sign : ℝ := if 0 ≤ ⟪-(v • e t), horizTangent F hVec (r t) t⟫ then 1 else -1
    let V : E3 := velTangentialComponent sign F hVec r v t
    HasDerivAt (altAlongRobot hVec r) (v * ⟪e t, hVec⟫) t ∧
    HasDerivAt (fun θ ↦ v * ⟪e θ, hVec⟫) (v * ⟪u t, hVec⟫) t ∧
    HasDerivAt (fieldAlongRobot F r)
      (spatialDensity F (r t) t * (v * ⟪isoNormal F (r t) t, e t⟫ - frontVel F (r t) t)) t ∧
    0 ≤ velHorizontalNormSq F hVec r v t ∧
    (sign = 1 ∨ sign = -1) ∧
    ⟪V, isoNormal F (r t) t⟫ = 0 ∧
    v • e t = lambdaHat F r t • isoNormal F (r t) t - V ∧
    HasDerivAt (fun θ ↦ spatialDensity F (r θ) θ)
      (deriv (fieldAlongRobot F r) t * densityNormalGrowth F (r t) t -
        spatialDensity F (r t) t * ⟪densityTangentialGrad F (r t) t, V⟫ +
        spatialDensity F (r t) t * densityTimeGrowth F (r t) t) t ∧
    HasDerivAt (fun θ ↦ isoNormal F (r θ) θ)
      (fDotDivRho F r t • densityTangentialGrad F (r t) t +
        shapeOp F (r t) t V + cross3 (orbitalAngVel F (r t) t) (isoNormal F (r t) t)) t ∧
    HasDerivAt (fun θ ↦ frontVel F (r θ) θ)
      (frontAccel F (r t) t - tripleProd (orbitalAngVel F (r t) t) V (isoNormal F (r t) t) -
        fDotDivRho F r t * densityTimeGrowth F (r t) t) t ∧
    HasDerivAt (deriv (fieldAlongRobot F r))
      (spatialDensity F (r t) t *
        (v * ⟪isoNormal F (r t) t, u t⟫ - secondFundForm F (r t) t V +
          2 * tripleProd (orbitalAngVel F (r t) t) V (isoNormal F (r t) t) -
          frontAccel F (r t) t +
          fDotDivRho F r t *
            (fDotDivRho F r t * densityNormalGrowth F (r t) t -
              2 * ⟪densityTangentialGrad F (r t) t, V⟫ +
              2 * densityTimeGrowth F (r t) t))) t := by
  intro sign V
  obtain ⟨hh1, hh2, hf1⟩ := thm_veloc_ddot1 hAss hmot ht hp
  obtain ⟨hnonneg, hsign, hV_orth, hV⟩ := thm_veloc_full_vel hAss hh hmot ht hp hlt
  exact ⟨hh1, hh2, hf1, hnonneg, hsign, hV_orth, hV,
    thm_veloc_dot_rho hAss hmot ht hp hV,
    thm_veloc_dot_normal hAss hmot ht hp hV,
    thm_veloc_dot_lambda hAss hmot ht hp hV,
    thm_veloc_ddot2_repaired hAss hI hmot ht hp hV⟩

end Veloc

/-! ### Counterexample to the unscaled printed equation `\eqref{ddot2}` -/

section Counterexample

/-- Explicit counterexample showing that the printed equation `\eqref{ddot2}` (`tech.tex` line 1163)
is false without the missing factor `\rho`: for `F(q, \theta) = 2\langle q, e_2\rangle` (`\rho = 2`)
and a unit-speed circular trajectory `r(\theta) = \sin\theta\,e_0 + (1 - \cos\theta)\,e_2` at
`\theta = 0`, all hypotheses of Theorem `\ref{lem.veloc}` hold, `\ddot{f}(0) = 2`, and the
unscaled right-hand side of `\eqref{ddot2}` equals `1 \neq 2`. -/
theorem counterexample_ddot2_unscaled :
    ∃ (F : E3 → ℝ → ℝ) (U WZ : Set (E3 × ℝ)) (hVec : E3) (r e u : ℝ → E3) (v t : ℝ),
      ‖hVec‖ = 1 ∧ AssSmoothn F U WZ ∧ IsRobotMotion r e u v Set.univ ∧
        (∀ θ, (r θ, θ) ∈ WZ ∧ |sinHorizAngle F hVec (r θ) θ| < 1) ∧
        ContinuousAt u t ∧
        let sign : ℝ := if 0 ≤ ⟪-(v • e t), horizTangent F hVec (r t) t⟫ then 1 else -1
        let V : E3 := velTangentialComponent sign F hVec r v t
        let unscaledRhs : ℝ :=
          v * ⟪isoNormal F (r t) t, u t⟫ - secondFundForm F (r t) t V +
            2 * tripleProd (orbitalAngVel F (r t) t) V (isoNormal F (r t) t) -
            frontAccel F (r t) t +
            fDotDivRho F r t *
              (fDotDivRho F r t * densityNormalGrowth F (r t) t -
                2 * ⟪densityTangentialGrad F (r t) t, V⟫ +
                2 * densityTimeGrowth F (r t) t)
        deriv (deriv (fieldAlongRobot F r)) t = 2 ∧
          unscaledRhs = 1 ∧
          deriv (deriv (fieldAlongRobot F r)) t ≠ unscaledRhs := by
  let e₀ : E3 := EuclideanSpace.single 0 1
  let e₂ : E3 := EuclideanSpace.single 2 1
  let F : E3 → ℝ → ℝ := fun q _ ↦ 2 * ⟪q, e₂⟫
  let WZ := WorkingZone F e₀ (-4) 4 (-4) 4
  let r : ℝ → E3 := fun θ ↦ Real.sin θ • e₀ + (1 - Real.cos θ) • e₂
  let e : ℝ → E3 := fun θ ↦ Real.cos θ • e₀ + Real.sin θ • e₂
  let u : ℝ → E3 := fun θ ↦ (-Real.sin θ) • e₀ + Real.cos θ • e₂
  have he0_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he2_norm : ‖e₂‖ = 1 := by simp [e₂]
  have he02 : ⟪e₀, e₂⟫ = 0 := by simp [e₀, e₂, EuclideanSpace.inner_single_left]
  have he20 : ⟪e₂, e₀⟫ = 0 := by rw [real_inner_comm, he02]
  have hgrad : ∀ q θ, spatialGrad F q θ = (2 : ℝ) • e₂ := fun q θ ↦ by
    rw [spatialGrad_def]
    have hfd : HasFDerivAt (fun q' ↦ 2 * ⟪q', e₂⟫) ((2 : ℝ) • innerSL ℝ e₂) q := by
      have h1 : HasFDerivAt (fun w ↦ ⟪e₂, w⟫) (innerSL ℝ e₂) q := (innerSL ℝ e₂).hasFDerivAt
      have h2 : HasFDerivAt (fun w ↦ ⟪w, e₂⟫) (innerSL ℝ e₂) q := by
        convert h1 using 1; ext w; simp [real_inner_comm]
      simpa using h2.const_mul (2 : ℝ)
    exact (hasGradientAt_iff_hasFDerivAt.mpr (by
      convert hfd using 1
      exact ContinuousLinearMap.ext fun w ↦ by
        simp [InnerProductSpace.toDual_apply_apply])).gradient
  have hρ : ∀ q θ, spatialDensity F q θ = 2 := fun q θ ↦ by
    rw [spatialDensity_def, hgrad, norm_smul, Real.norm_of_nonneg (by norm_num), he2_norm, mul_one]
  have hN : ∀ q θ, isoNormal F q θ = e₂ := fun q θ ↦ by
    rw [isoNormal_def, hgrad, norm_smul, Real.norm_of_nonneg (by norm_num), he2_norm, mul_one,
      smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
  have hAss : AssSmoothn F Set.univ WZ := by
    rw [assSmoothn_def]
    refine ⟨isOpen_univ, Set.subset_univ _, ?_, fun p _ ↦ ?_⟩
    · have hFun : Function.uncurry F =
          fun p : E3 × ℝ ↦ (2 : ℝ) * ((innerSL ℝ e₂).comp (fst ℝ E3 ℝ)) p :=
        funext fun ⟨q, θ⟩ ↦ by simp [F, real_inner_comm]
      rw [hFun]
      exact (contDiff_const.mul ((innerSL ℝ e₂).comp (fst ℝ E3 ℝ)).contDiff).contDiffOn
    · rw [hgrad p.1 p.2]; intro h0; have := congr_arg norm h0
      simp [norm_smul, he2_norm] at this
  have hmot : IsRobotMotion r e u 1 Set.univ := by
    rw [isRobotMotion_def]
    refine ⟨one_pos, fun θ _ ↦ ⟨?_, ?_, ?_, ?_⟩⟩
    · have hsq : ‖e θ‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [e, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
          he02, he20]
        rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, he0_norm, he2_norm]
        linear_combination Real.sin_sq_add_cos_sq θ
      exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (e θ)])
    · have hr1 := ((Real.hasDerivAt_sin θ).smul_const e₀).add
        (((hasDerivAt_const θ (1 : ℝ)).sub (Real.hasDerivAt_cos θ)).smul_const e₂)
      exact hr1.congr_deriv (by simp [e])
    · have he1 := ((Real.hasDerivAt_cos θ).smul_const e₀).add
        ((Real.hasDerivAt_sin θ).smul_const e₂)
      exact he1.congr_deriv (by simp [u])
    · simp only [u, e, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, he0_norm, he2_norm, one_pow, he02, he20]
      ring
  have hWZ : ∀ θ, (r θ, θ) ∈ WZ ∧ |sinHorizAngle F e₀ (r θ) θ| < 1 := fun θ ↦ by
    have h1 : ⟪r θ, e₀⟫ = Real.sin θ := by
      simp [r, inner_add_left, real_inner_smul_left, he0_norm, he20]
    have h2 : ⟪r θ, e₂⟫ = 1 - Real.cos θ := by
      simp [r, inner_add_left, real_inner_smul_left, he2_norm, he02]
    have hs : sinHorizAngle F e₀ (r θ) θ = 0 := by simp [sinHorizAngle_def, hN, he20]
    have hsin_b := Real.sin_le_one θ
    have hsin_b' := Real.neg_one_le_sin θ
    have hcos_b := Real.cos_le_one θ
    have hcos_b' := Real.neg_one_le_cos θ
    dsimp only [WZ]
    rw [mem_workingZone_iff]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · simp only [F, h2]; linarith
    · simp only [F, h2]; linarith
    · rw [h1]; linarith
    · rw [h1]; linarith
    · simp [hs]
  have hu_cont : ContinuousAt u 0 :=
    ((Real.continuous_sin.neg.smul continuous_const).add
      (Real.continuous_cos.smul continuous_const)).continuousAt
  refine ⟨F, Set.univ, WZ, e₀, r, e, u, 1, 0, he0_norm, hAss, hmot, hWZ, hu_cont, ?_⟩
  intro sign V unscaledRhs
  have hf_eq : fieldAlongRobot F r = fun θ ↦ 2 * (1 - Real.cos θ) := funext fun θ ↦ by
    simp [F, r, inner_add_left, real_inner_smul_left, he2_norm, he02]
  have hf_deriv : deriv (fieldAlongRobot F r) = fun θ ↦ 2 * Real.sin θ := funext fun θ ↦ by
    rw [hf_eq]
    exact (((hasDerivAt_const θ (1 : ℝ)).sub (Real.hasDerivAt_cos θ)).const_mul 2 |>.congr_deriv
      (by ring)).deriv
  have hddot : deriv (deriv (fieldAlongRobot F r)) 0 = 2 := by
    rw [hf_deriv]
    simp [((Real.hasDerivAt_sin 0).const_mul 2).deriv]
  have hF0 : ContDiffAt ℝ 2 (Function.uncurry F) (r 0, 0) :=
    assSmoothn_contDiffAt hAss (p := (r 0, 0)) trivial
  have hgrad0 : spatialGrad F (r 0) 0 ≠ 0 :=
    assSmoothn_grad_ne_zero hAss (p := (r 0, 0)) trivial
  have htd : ∀ q θ, timeDerivF F q θ = 0 := fun q θ ↦ by
    rw [timeDerivF_def]; exact (hasDerivAt_const θ (2 * ⟪q, e₂⟫)).deriv
  have hgtd : ∀ q θ, gradTimeDerivF F q θ = 0 := fun q θ ↦ by
    simp [gradTimeDerivF_def, htd]
  have hstd : ∀ q θ, secondTimeDerivF F q θ = 0 := fun q θ ↦ by
    simp [secondTimeDerivF_def, htd]
  have hhess : ∀ q θ, spatialHess F q θ = 0 := fun q θ ↦ by
    rw [spatialHess_def]; simp_rw [hgrad]
    exact (hasFDerivAt_const ((2 : ℝ) • e₂) q).fderiv
  have hlam0 : frontVel F (r 0) 0 = 0 := by
    rw [frontVel_eq hF0 hgrad0, htd, neg_zero, zero_div]
  have hgt0 : densityTimeGrowth F (r 0) 0 = 0 := by
    rw [densityTimeGrowth_eq hF0 hgrad0, hgtd, hlam0, zero_smul, add_zero, inner_zero_left,
      zero_div]
  have hω0 : orbitalAngVel F (r 0) 0 = 0 := by
    rw [orbitalAngVel_eq hF0 hgrad0, hgtd, hlam0, zero_smul, add_zero, smul_zero, cross3_zero_right]
  have hα0 : frontAccel F (r 0) 0 = 0 := by
    rw [frontAccel_eq hF0 hgrad0, hstd, hlam0, hgt0]; ring
  have hII0 : secondFundForm F (r 0) 0 V = 0 := by
    rw [secondFundForm_def, shapeOp_eq hF0 hgrad0 V, hhess]; simp [tangentProj3_def]
  have hdtg0 : densityTangentialGrad F (r 0) 0 = 0 := by
    rw [densityTangentialGrad_eq hF0 hgrad0, hhess]; simp [tangentProj3_def]
  have hdng0 : densityNormalGrowth F (r 0) 0 = 0 := by
    rw [densityNormalGrowth_eq hF0 hgrad0, hhess]; simp
  have hfdr0 : fDotDivRho F r 0 = 0 := by
    rw [fDotDivRho_def, hf_deriv, hρ]; simp
  have hu0 : u 0 = e₂ := by simp [u]
  have hrhs : unscaledRhs = 1 := by
    dsimp only [unscaledRhs]
    rw [hN, hu0, real_inner_self_eq_norm_sq, he2_norm, one_pow, one_mul, hII0, hω0,
      tripleProd_def, inner_zero_left, hα0, hfdr0, hdng0, hdtg0, hgt0]
    ring
  exact ⟨hddot, hrhs, by rw [hddot, hrhs]; norm_num⟩

end Counterexample

end Papers.arxiv_2012_13240
