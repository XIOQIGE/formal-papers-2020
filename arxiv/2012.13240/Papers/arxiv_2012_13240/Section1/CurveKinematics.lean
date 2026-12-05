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

public import Papers.arxiv_2012_13240.Section1.CurveDefs
public import Papers.arxiv_2012_13240.Section1.CurveProjection

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 1 Curve Kinematics: Projection Derivatives, Stretch Rate, and Angular Velocity

This module formalizes the second theorem of Section 1 (`sec1`) of Matveev and Magerkin
(`arXiv:2012.13240v1`), lines 361--497 of `tech.tex`, together
with local `C^2` projection lifting and parametric derivative identities used in subsequent
sections.

## Main declarations

* `exists_contDiffAt_projParamLift`: local `C^2` parameter lift `u_lift(r, θ)` near
  `(paramCurve S t u₀, t)` satisfying `curveProj S r θ = paramCurve S θ (u_lift (r, θ))`.
* `thm_proj_time_deriv` (`proj`): time derivative of `θ ↦ curveProj S ϱ θ` at `θ = t`.
* `hasDerivAt_norm_deriv_paramCurve_time`, `hasDerivAt_stretch_quotient` (`rate.str`),
  `arcDeriv_velNormal`, `hasDerivAt_unitTangent_proj_time_explicit`,
  `hasDerivAt_unitNormal_proj_time_explicit`: quotient limit for `ς` and explicit moving-frame
  derivatives along `θ ↦ curveProj S ϱ θ`.
* `thm_proj_arc_stretch` (`dot.ln1`), `hasDerivAt_deriv_paramCurve_proj`: arc-length stretch
  rate of `π(·, θ)` at `θ = t`.
* `thm_curv_proj_time_deriv` (`kappa.prir`): time derivative of
  `θ ↦ signedCurv S (curveProj S ϱ θ) θ`.
* `hasDerivAt_curveVel_proj_time`, `thm_velNormal_proj_time_deriv` (`vn.pror`): time derivative of
  `θ ↦ ⟪curveVel S (curveProj S ϱ θ) θ, unitNormal S (curveProj S ϱ θ) θ⟫_ℝ`.

(The `angularVel` and `curveAccel` rewritings, `thm_stretchRate`, and bundled
`thm_curve_kinematics` are completed in `Section1/RobotKinematics.lean` and
`Section1/ArcLength.lean`.)

## Source correspondence

* `tech.tex` (`sec1`, lines 361--497): `proj`, `dot.ln1`,
  `kappa.prir`, `vn.pror`, `rate.str`, `dif.vn`, and `polza`.
-/

public section

namespace Papers.arxiv_2012_13240

open Filter MeasureTheory Metric Set Topology
open scoped Real InnerProductSpace EuclideanSpace Interval

/-! ### Orthonormal Frame Decomposition and Signed Parameter Speed -/

/-- Decompose any planar vector `w : E2` in the orthonormal frame
`(unitTangentParam, unitNormalParam)`. -/
theorem eq_inner_smul_add_inner_smul_unitNormalParam (S : MovingCurveSystem) (t s : ℝ) (w : E2) :
    w = ⟪w, unitTangentParam S t s⟫_ℝ • unitTangentParam S t s +
      ⟪w, unitNormalParam S t s⟫_ℝ • unitNormalParam S t s := by
  set τ := unitTangentParam S t s
  set n := unitNormalParam S t s
  have hτ : ‖τ‖ = 1 := norm_unitTangentParam S t s
  have hn : ‖n‖ = 1 := norm_unitNormalParam S t s
  have hτn : ⟪τ, n⟫_ℝ = 0 := inner_unitTangentParam_unitNormalParam S t s
  have hnτ : ⟪n, τ⟫_ℝ = 0 := by rw [real_inner_comm, hτn]
  let v := w - (⟪w, τ⟫_ℝ • τ + ⟪w, n⟫_ℝ • n)
  have hvτ : ⟪v, τ⟫_ℝ = 0 := by
    simp [v, inner_sub_left, inner_add_left, real_inner_smul_left, hτ, hnτ]
  have hvn : ⟪v, n⟫_ℝ = 0 := by
    simp [v, inner_sub_left, inner_add_left, real_inner_smul_left, hn, hτn]
  have hrot : n = EuclideanGeometry.rot90 τ := unitNormalParam_eq_rot90 S t s
  have hv0 : v = 0 := by
    have h0 : -v 1 * τ 0 + v 0 * τ 1 = 0 := by
      have := hvn; rw [hrot, EuclideanSpace.inner_eq_star_dotProduct] at this
      simp [dotProduct, Fin.sum_univ_two, EuclideanGeometry.rot90_apply_zero,
        EuclideanGeometry.rot90_apply_one] at this; linarith
    have h1 : v 0 * τ 0 + v 1 * τ 1 = 0 := by
      have := hvτ; rw [EuclideanSpace.inner_eq_star_dotProduct] at this
      simp [dotProduct, Fin.sum_univ_two] at this; linarith
    have hτsq : τ 0 ^ 2 + τ 1 ^ 2 = 1 := by
      have := congrArg (· ^ 2) hτ
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct] at this
      simp [dotProduct, Fin.sum_univ_two] at this; linarith [sq (τ 0), sq (τ 1)]
    ext i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, PiLp.zero_apply] <;>
      nlinarith [sq (τ 0), sq (τ 1), mul_eq_zero_of_left h1 (τ 0), mul_eq_zero_of_left h1 (τ 1),
        mul_eq_zero_of_left h0 (τ 0), mul_eq_zero_of_left h0 (τ 1)]
  exact sub_eq_zero.mp hv0

/-- A planar vector orthogonal to `unitTangentParam` is a scalar multiple of `unitNormalParam`. -/
theorem eq_inner_smul_unitNormalParam_of_inner_eq_zero {S : MovingCurveSystem} {t s : ℝ} {w : E2}
    (hw : ⟪w, unitTangentParam S t s⟫_ℝ = 0) :
    w = ⟪w, unitNormalParam S t s⟫_ℝ • unitNormalParam S t s := by
  have h := eq_inner_smul_add_inner_smul_unitNormalParam S t s w
  rw [hw, zero_smul, zero_add] at h
  exact h

/-- Signed speed `β * ‖∂_s γ_t(s)‖` along `paramCurve S t`. -/
noncomputable def paramSignedSpeed (S : MovingCurveSystem) (t s : ℝ) : ℝ :=
  curveParamBeta S * ‖deriv (paramCurve S t) s‖

theorem paramSignedSpeed_ne_zero (S : MovingCurveSystem) (t s : ℝ) :
    paramSignedSpeed S t s ≠ 0 :=
  mul_ne_zero (curveParamBeta_ne_zero S) (norm_ne_zero_iff.mpr (deriv_paramCurve_ne_zero S t s))

@[simp]
theorem paramSignedSpeed_mul_self (S : MovingCurveSystem) (t s : ℝ) :
    paramSignedSpeed S t s * paramSignedSpeed S t s = ‖deriv (paramCurve S t) s‖ ^ 2 := by
  unfold paramSignedSpeed
  calc (curveParamBeta S * ‖deriv (paramCurve S t) s‖) *
        (curveParamBeta S * ‖deriv (paramCurve S t) s‖)
      = (curveParamBeta S * curveParamBeta S) * ‖deriv (paramCurve S t) s‖ ^ 2 := by ring
    _ = ‖deriv (paramCurve S t) s‖ ^ 2 := by rw [curveParamBeta_mul_self, one_mul]

theorem deriv_paramCurve_eq_smul_unitTangentParam (S : MovingCurveSystem) (t s : ℝ) :
    deriv (paramCurve S t) s = paramSignedSpeed S t s • unitTangentParam S t s := by
  rw [paramSignedSpeed, unitTangentParam_def, EuclideanGeometry.planarUnitTangent_def,
    smul_smul, smul_smul, mul_assoc]
  have hn : ‖deriv (paramCurve S t) s‖ ≠ 0 := norm_ne_zero_iff.mpr (deriv_paramCurve_ne_zero S t s)
  have h1 : curveParamBeta S * ‖deriv (paramCurve S t) s‖ *
      (curveParamBeta S * ‖deriv (paramCurve S t) s‖⁻¹) = 1 := by
    calc curveParamBeta S * ‖deriv (paramCurve S t) s‖ *
          (curveParamBeta S * ‖deriv (paramCurve S t) s‖⁻¹)
        = (curveParamBeta S * curveParamBeta S) *
            (‖deriv (paramCurve S t) s‖ * ‖deriv (paramCurve S t) s‖⁻¹) := by ring
      _ = 1 := by rw [curveParamBeta_mul_self, mul_inv_cancel₀ hn, mul_one]
  rw [h1, one_smul]

theorem arcDeriv_paramCurve_eq_inv_smul (S : MovingCurveSystem)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E2 → F) (t s : ℝ) :
    arcDeriv S f (paramCurve S t s) t =
      (paramSignedSpeed S t s)⁻¹ • deriv (fun u ↦ f (paramCurve S t u)) s := by
  rw [arcDeriv_paramCurve, paramSignedSpeed]

/-! ### Local `C^2` Parameter Lift of `curveProj` -/

/-- Local `C^2` parameter lift `u_lift : E2 × ℝ → ℝ` around `(paramCurve S t u₀, t)` such that
`curveProj S r θ = paramCurve S θ (u_lift (r, θ))` for `(r, θ)` near `(paramCurve S t u₀, t)`. -/
theorem exists_contDiffAt_projParamLift (S : MovingCurveSystem) (t u₀ : ℝ) :
    ∃ u_lift : E2 × ℝ → ℝ,
      u_lift (paramCurve S t u₀, t) = u₀ ∧
      ContDiffAt ℝ 2 u_lift (paramCurve S t u₀, t) ∧
      ∀ᶠ p : E2 × ℝ in 𝓝 (paramCurve S t u₀, t),
        curveProj S p.1 p.2 = paramCurve S p.2 (u_lift p) := by
  obtain ⟨M, hM_open, hp₀M, hM_unp, hM_nf, _, _⟩ :=
    exists_open_nhds_uniqueNearest_and_contDiffOn S (paramCurve_mem_curve S t u₀)
  obtain ⟨U, hU_open, hp₀U, _, u_lift, hu_cd, hu0, hu_eq⟩ :=
    exists_local_C2_paramLift_curveProj S hM_open hM_unp hM_nf hp₀M
      (curveProj_of_mem (paramCurve_mem_curve S t u₀)).symm
  exact ⟨u_lift, hu0, hu_cd.contDiffAt (hU_open.mem_nhds hp₀U),
    Filter.Eventually.mono (hU_open.mem_nhds hp₀U) fun p hp ↦ (hu_eq p hp).symm⟩

/-! ### Mixed Partial Derivatives and Chain Rule along `paramCurve` -/

private lemma deriv_deriv_comm_of_contDiffAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} {t₀ s₀ : ℝ} (hf : ContDiffAt ℝ 2 f (t₀, s₀)) :
    deriv (fun t ↦ deriv (fun s ↦ f (t, s)) s₀) t₀ =
      deriv (fun s ↦ deriv (fun t ↦ f (t, s)) t₀) s₀ := by
  let df := fderiv ℝ f
  have hdf_cd : ContDiffAt ℝ 1 df (t₀, s₀) := hf.fderiv_right (by decide)
  have hdf_diff : DifferentiableAt ℝ df (t₀, s₀) := hdf_cd.differentiableAt one_ne_zero
  have hf_ev : ∀ᶠ p : ℝ × ℝ in 𝓝 (t₀, s₀), DifferentiableAt ℝ f p := by
    obtain ⟨U, hU_nhds, hU_cd⟩ := hf.contDiffOn (m := 2) le_rfl (by simp)
    rcases _root_.mem_nhds_iff.mp hU_nhds with ⟨V, hVU, hV_open, hp₀V⟩
    filter_upwards [hV_open.mem_nhds hp₀V] with p hp
    exact ((hU_cd.mono hVU p hp).contDiffAt (hV_open.mem_nhds hp)).differentiableAt two_ne_zero
  have h1 : deriv (fun t ↦ deriv (fun s ↦ f (t, s)) s₀) t₀ =
      fderiv ℝ df (t₀, s₀) ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) := by
    have hev : (fun t ↦ deriv (fun s ↦ f (t, s)) s₀) =ᶠ[𝓝 t₀]
        (fun t ↦ df (t, s₀) ((0 : ℝ), (1 : ℝ))) := by
      have ht_tend : Tendsto (fun t : ℝ ↦ (t, s₀)) (𝓝 t₀) (𝓝 (t₀, s₀)) :=
        (continuous_id.prodMk continuous_const).continuousAt.tendsto
      filter_upwards [ht_tend.eventually hf_ev] with t ht
      have hline : HasDerivAt (fun s : ℝ ↦ (t, s)) ((0 : ℝ), (1 : ℝ)) s₀ :=
        (hasDerivAt_const s₀ t).prodMk (hasDerivAt_id s₀)
      exact (ht.hasFDerivAt.comp_hasDerivAt s₀ hline).deriv
    rw [hev.deriv_eq]
    have hline1 : HasDerivAt (fun t : ℝ ↦ (t, s₀)) ((1 : ℝ), (0 : ℝ)) t₀ :=
      (hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ s₀)
    have hcomp := (hdf_diff.hasFDerivAt.comp_hasDerivAt t₀ hline1)
    have happ := (ContinuousLinearMap.apply ℝ F ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt t₀
      hcomp
    exact happ.deriv
  have h2 : deriv (fun s ↦ deriv (fun t ↦ f (t, s)) t₀) s₀ =
      fderiv ℝ df (t₀, s₀) ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ)) := by
    have hev : (fun s ↦ deriv (fun t ↦ f (t, s)) t₀) =ᶠ[𝓝 s₀]
        (fun s ↦ df (t₀, s) ((1 : ℝ), (0 : ℝ))) := by
      have hs_tend : Tendsto (fun s : ℝ ↦ (t₀, s)) (𝓝 s₀) (𝓝 (t₀, s₀)) :=
        (continuous_const.prodMk continuous_id).continuousAt.tendsto
      filter_upwards [hs_tend.eventually hf_ev] with s hs
      have hline : HasDerivAt (fun t : ℝ ↦ (t, s)) ((1 : ℝ), (0 : ℝ)) t₀ :=
        (hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ s)
      exact (hs.hasFDerivAt.comp_hasDerivAt t₀ hline).deriv
    rw [hev.deriv_eq]
    have hline2 : HasDerivAt (fun s : ℝ ↦ (t₀, s)) ((0 : ℝ), (1 : ℝ)) s₀ :=
      (hasDerivAt_const s₀ t₀).prodMk (hasDerivAt_id s₀)
    have hcomp := (hdf_diff.hasFDerivAt.comp_hasDerivAt s₀ hline2)
    have happ := (ContinuousLinearMap.apply ℝ F ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt s₀
      hcomp
    exact happ.deriv
  rw [h1, h2]
  exact hf.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField])
    ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))

private lemma hasDerivAt_paramCurve_time (S : MovingCurveSystem) (t s : ℝ) :
    HasDerivAt (fun θ ↦ paramCurve S θ s) (curveVel S (paramCurve S t s) t) t := by
  have hf := hasDerivAt_curveFlow (S := S) (t := t) (θ := t) (paramCurve_mem_curve S t s)
  have hfun : (fun u ↦ curveFlow S u t (paramCurve S t s)) = fun u ↦ paramCurve S u s :=
    funext fun u ↦ curveFlow_paramCurve S u t s
  rw [hfun, curveFlow_paramCurve] at hf
  exact hf

private lemma hasDerivAt_paramCurve_comp (S : MovingCurveSystem) {α : ℝ → ℝ} {α' t : ℝ}
    (hα : HasDerivAt α α' t) :
    HasDerivAt (fun θ ↦ paramCurve S θ (α θ))
      (curveVel S (paramCurve S t (α t)) t +
        (α' * paramSignedSpeed S t (α t)) • unitTangentParam S t (α t)) t := by
  have hd : DifferentiableAt ℝ (Function.uncurry (paramCurve S)) (t, α t) :=
    ((contDiff_paramCurve S).differentiable (by decide)) (t, α t)
  have hpair : HasDerivAt (fun θ : ℝ ↦ (θ, α θ)) ((1 : ℝ), α') t :=
    (hasDerivAt_id t).prodMk hα
  have hcomp := hd.hasFDerivAt.comp_hasDerivAt t hpair
  have he1 : fderiv ℝ (Function.uncurry (paramCurve S)) (t, α t) ((1 : ℝ), (0 : ℝ)) =
      curveVel S (paramCurve S t (α t)) t := by
    have hline : HasDerivAt (fun θ : ℝ ↦ (θ, α t)) ((1 : ℝ), (0 : ℝ)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t (α t))
    rw [← (hd.hasFDerivAt.comp_hasDerivAt t hline).deriv]
    exact (hasDerivAt_paramCurve_time S t (α t)).deriv
  have he2 : fderiv ℝ (Function.uncurry (paramCurve S)) (t, α t) ((0 : ℝ), (1 : ℝ)) =
      paramSignedSpeed S t (α t) • unitTangentParam S t (α t) := by
    have hline : HasDerivAt (fun s : ℝ ↦ (t, s)) ((0 : ℝ), (1 : ℝ)) (α t) :=
      (hasDerivAt_const (α t) t).prodMk (hasDerivAt_id (α t))
    rw [← (hd.hasFDerivAt.comp_hasDerivAt (α t) hline).deriv]
    change deriv (paramCurve S t) (α t) = _
    rw [deriv_paramCurve_eq_smul_unitTangentParam]
  have hvec : ((1 : ℝ), α') = (1 : ℝ) • ((1 : ℝ), (0 : ℝ)) + α' • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  refine hcomp.congr_deriv ?_
  rw [hvec, map_add, map_smul, map_smul, one_smul, he1, he2, smul_smul]

private lemma contDiff_deriv_paramCurve_uncurry (S : MovingCurveSystem) :
    ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ deriv (paramCurve S p.1) p.2) := by
  have h1 : ContDiff ℝ 2 (fderiv ℝ (Function.uncurry (paramCurve S))) :=
    (contDiff_paramCurve S).fderiv_right (by decide)
  have h2 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦
      fderiv ℝ (Function.uncurry (paramCurve S)) p ((0 : ℝ), (1 : ℝ))) :=
    h1.clm_apply contDiff_const
  have heq : (fun p : ℝ × ℝ ↦ deriv (paramCurve S p.1) p.2) =
      fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry (paramCurve S)) p ((0 : ℝ), (1 : ℝ)) := by
    funext p
    have hd := ((contDiff_paramCurve S).differentiable (by decide)) (p.1, p.2)
    have hline : HasDerivAt (fun u : ℝ ↦ (p.1, u)) ((0 : ℝ), (1 : ℝ)) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    exact (hd.hasFDerivAt.comp_hasDerivAt p.2 hline).deriv
  rw [heq]; exact h2

private lemma hasDerivAt_deriv_paramCurve_time (S : MovingCurveSystem) (t s : ℝ) :
    HasDerivAt (fun θ ↦ deriv (paramCurve S θ) s)
      (paramSignedSpeed S t s •
        arcDeriv S (fun q ↦ curveVel S q t) (paramCurve S t s) t) t := by
  have hcd : ContDiff ℝ 2 (fun θ : ℝ ↦ deriv (paramCurve S θ) s) :=
    (contDiff_deriv_paramCurve_uncurry S).comp (contDiff_id.prodMk contDiff_const)
  have hd := (hcd.differentiable two_ne_zero t).hasDerivAt
  refine hd.congr_deriv ?_
  have hcomm := deriv_deriv_comm_of_contDiffAt
    (((contDiff_paramCurve S).contDiffAt (x := (t, s))).of_le (by decide))
  dsimp only [Function.uncurry] at hcomm
  rw [hcomm, arcDeriv_paramCurve_eq_inv_smul, smul_smul,
    mul_inv_cancel₀ (paramSignedSpeed_ne_zero S t s), one_smul]
  congr 1; funext u; exact (hasDerivAt_paramCurve_time S t u).deriv

private lemma hasDerivAt_deriv_paramCurve_comp (S : MovingCurveSystem) {α : ℝ → ℝ} {α' t : ℝ}
    (hα : HasDerivAt α α' t) :
    HasDerivAt (fun θ ↦ deriv (paramCurve S θ) (α θ))
      (paramSignedSpeed S t (α t) •
        arcDeriv S (fun q ↦ curveVel S q t) (paramCurve S t (α t)) t +
        α' • deriv (deriv (paramCurve S t)) (α t)) t := by
  have hg_cd := contDiff_deriv_paramCurve_uncurry S
  have hd : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ deriv (paramCurve S p.1) p.2) (t, α t) :=
    hg_cd.differentiable two_ne_zero (t, α t)
  have hpair : HasDerivAt (fun θ : ℝ ↦ (θ, α θ)) ((1 : ℝ), α') t :=
    (hasDerivAt_id t).prodMk hα
  have hcomp := hd.hasFDerivAt.comp_hasDerivAt t hpair
  have he1 : fderiv ℝ (fun p : ℝ × ℝ ↦ deriv (paramCurve S p.1) p.2) (t, α t) ((1 : ℝ), (0 : ℝ)) =
      paramSignedSpeed S t (α t) •
        arcDeriv S (fun q ↦ curveVel S q t) (paramCurve S t (α t)) t := by
    have hline : HasDerivAt (fun θ : ℝ ↦ (θ, α t)) ((1 : ℝ), (0 : ℝ)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t (α t))
    rw [← (hd.hasFDerivAt.comp_hasDerivAt t hline).deriv]
    change deriv (fun θ ↦ deriv (paramCurve S θ) (α t)) t = _
    rw [(hasDerivAt_deriv_paramCurve_time S t (α t)).deriv]
  have he2 : fderiv ℝ (fun p : ℝ × ℝ ↦ deriv (paramCurve S p.1) p.2) (t, α t) ((0 : ℝ), (1 : ℝ)) =
      deriv (deriv (paramCurve S t)) (α t) := by
    have hline : HasDerivAt (fun s : ℝ ↦ (t, s)) ((0 : ℝ), (1 : ℝ)) (α t) :=
      (hasDerivAt_const (α t) t).prodMk (hasDerivAt_id (α t))
    have hd2 : DifferentiableAt ℝ (deriv (paramCurve S t)) (α t) :=
      (hg_cd.comp (contDiff_const.prodMk contDiff_id)).differentiable two_ne_zero (α t)
    rw [← (hd.hasFDerivAt.comp_hasDerivAt (α t) hline).deriv]
    exact hd2.hasDerivAt.deriv
  have hvec : ((1 : ℝ), α') = (1 : ℝ) • ((1 : ℝ), (0 : ℝ)) + α' • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  refine hcomp.congr_deriv ?_
  rw [hvec, map_add, map_smul, map_smul, one_smul, he1, he2]

/-! ### Time Derivative of Nearest-Point Projection (`proj`) -/

private lemma hasDerivAt_projParamLift_and_signedDist (S : MovingCurveSystem) {t : ℝ} {ϱ : E2}
    (hϱ : ϱ ∈ curve S t) {u_lift : E2 × ℝ → ℝ}
    (hu0 : u_lift (ϱ, t) = paramPreimage S ϱ t)
    (hu_cd : ContDiffAt ℝ 2 u_lift (ϱ, t))
    (hu_eq : ∀ᶠ p : E2 × ℝ in 𝓝 (ϱ, t), curveProj S p.1 p.2 = paramCurve S p.2 (u_lift p)) :
    HasDerivAt (fun θ ↦ u_lift (ϱ, θ))
      (-⟪curveVel S ϱ t, unitTangent S ϱ t⟫_ℝ /
        paramSignedSpeed S t (paramPreimage S ϱ t)) t ∧
    HasDerivAt (fun θ ↦ signedDist S ϱ θ) ⟪curveVel S ϱ t, unitNormal S ϱ t⟫_ℝ t := by
  set u₀ := paramPreimage S ϱ t
  have hγu₀ : paramCurve S t u₀ = ϱ := paramCurve_paramPreimage hϱ
  let α : ℝ → ℝ := fun θ ↦ u_lift (ϱ, θ)
  have hα0 : α t = u₀ := hu0
  have hα_cd : ContDiffAt ℝ 2 α t :=
    hu_cd.comp t (contDiffAt_const.prodMk contDiffAt_id)
  have hα_diff : DifferentiableAt ℝ α t := hα_cd.differentiableAt two_ne_zero
  have ht_tend : Tendsto (fun θ : ℝ ↦ (ϱ, θ)) (𝓝 t) (𝓝 (ϱ, t)) :=
    (continuous_const.prodMk continuous_id).continuousAt.tendsto
  have hproj_ev : ∀ᶠ θ in 𝓝 t, curveProj S ϱ θ = paramCurve S θ (α θ) :=
    ht_tend.eventually hu_eq
  have hsd_ev : (fun θ ↦ signedDist S ϱ θ) =ᶠ[𝓝 t]
      (fun θ ↦ ⟪paramCurve S θ (α θ) - ϱ, unitNormalParam S θ (α θ)⟫_ℝ) := by
    refine hproj_ev.mono fun θ hθ ↦ ?_
    dsimp only
    have hoff := eq_curveProj_sub_signedDist_smul_unitNormal S ϱ θ
    have hnorm : unitNormal S (curveProj S ϱ θ) θ = unitNormalParam S θ (α θ) := by
      rw [hθ, unitNormal_paramCurve]
    have hdiff : paramCurve S θ (α θ) - ϱ =
        signedDist S ϱ θ • unitNormalParam S θ (α θ) := by
      calc paramCurve S θ (α θ) - ϱ
          = curveProj S ϱ θ - (curveProj S ϱ θ -
              signedDist S ϱ θ • unitNormalParam S θ (α θ)) := by
            rw [← hθ, ← hnorm]; conv_lhs => arg 2; rw [hoff]
        _ = signedDist S ϱ θ • unitNormalParam S θ (α θ) := by module
    rw [hdiff, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_unitNormalParam,
      one_pow, mul_one]
  have hsd_cd : ContDiffAt ℝ 2 (fun θ ↦ signedDist S ϱ θ) t := by
    have h1 : ContDiffAt ℝ 2 (fun θ ↦ paramCurve S θ (α θ) - ϱ) t :=
      (((contDiff_paramCurve S).of_le (by decide)).contDiffAt.comp t
        (contDiffAt_id.prodMk hα_cd)).sub contDiffAt_const
    have h2 : ContDiffAt ℝ 2 (fun θ ↦ unitNormalParam S θ (α θ)) t :=
      ((contDiff_unitNormalParam S).contDiffAt.comp t (contDiffAt_id.prodMk hα_cd))
    exact (h1.inner ℝ h2).congr_of_eventuallyEq hsd_ev
  have hsd_diff : DifferentiableAt ℝ (fun θ ↦ signedDist S ϱ θ) t :=
    hsd_cd.differentiableAt two_ne_zero
  have hsd0 : signedDist S ϱ t = 0 := signedDist_eq_zero_iff.mpr hϱ
  have hident_ev : (fun _ : ℝ ↦ ϱ) =ᶠ[𝓝 t]
      (fun θ ↦ paramCurve S θ (α θ) - signedDist S ϱ θ • unitNormalParam S θ (α θ)) := by
    refine hproj_ev.mono fun θ hθ ↦ ?_
    dsimp only
    have hoff := eq_curveProj_sub_signedDist_smul_unitNormal S ϱ θ
    have hnorm : unitNormal S (curveProj S ϱ θ) θ = unitNormalParam S θ (α θ) := by
      rw [hθ, unitNormal_paramCurve]
    rw [← hθ, ← hnorm, ← hoff]
  have h1 := hasDerivAt_paramCurve_comp S hα_diff.hasDerivAt
  rw [hα0, ← unitTangent_paramCurve, hγu₀] at h1
  have hn_diff : DifferentiableAt ℝ (fun θ ↦ unitNormalParam S θ (α θ)) t :=
    (((contDiff_unitNormalParam S).contDiffAt.comp t
      (contDiffAt_id.prodMk hα_cd)).differentiableAt two_ne_zero)
  have h2 : HasDerivAt (fun θ ↦ signedDist S ϱ θ • unitNormalParam S θ (α θ))
      (deriv (fun θ ↦ signedDist S ϱ θ) t • unitNormal S ϱ t) t := by
    have hsm := hsd_diff.hasDerivAt.smul hn_diff.hasDerivAt
    rw [hsd0, zero_smul, zero_add, hα0, ← unitNormal_paramCurve, hγu₀] at hsm
    exact hsm
  have hzero : curveVel S ϱ t + (deriv α t * paramSignedSpeed S t u₀) • unitTangent S ϱ t -
      deriv (fun θ ↦ signedDist S ϱ θ) t • unitNormal S ϱ t = 0 := by
    have hd0 := (h1.sub h2).congr_of_eventuallyEq hident_ev
    exact hd0.unique (hasDerivAt_const t ϱ)
  have hvec_eq : curveVel S ϱ t + (deriv α t * paramSignedSpeed S t u₀) • unitTangent S ϱ t =
      deriv (fun θ ↦ signedDist S ϱ θ) t • unitNormal S ϱ t := sub_eq_zero.mp hzero
  have hτ_inner := congrArg (fun w ↦ ⟪w, unitTangent S ϱ t⟫_ℝ) hvec_eq
  simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_unitTangent,
    one_pow, mul_one, inner_unitNormal_unitTangent, mul_zero] at hτ_inner
  have hα_deriv : deriv α t = -⟪curveVel S ϱ t, unitTangent S ϱ t⟫_ℝ / paramSignedSpeed S t u₀ := by
    rw [eq_div_iff (paramSignedSpeed_ne_zero S t u₀)]; linarith
  have hn_inner := congrArg (fun w ↦ ⟪w, unitNormal S ϱ t⟫_ℝ) hvec_eq
  simp only [inner_add_left, real_inner_smul_left, inner_unitTangent_unitNormal, mul_zero,
    add_zero, real_inner_self_eq_norm_sq, norm_unitNormal, one_pow, mul_one] at hn_inner
  exact ⟨hα_deriv ▸ hα_diff.hasDerivAt, hn_inner.symm ▸ hsd_diff.hasDerivAt⟩

private lemma exists_projParamLift_at_point (S : MovingCurveSystem) {t : ℝ} {ϱ : E2}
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
  obtain ⟨hα, _⟩ := hasDerivAt_projParamLift_and_signedDist S hϱ hu0 hu_cd hu_eq
  have ht_tend : Tendsto (fun θ : ℝ ↦ (ϱ, θ)) (𝓝 t) (𝓝 (ϱ, t)) :=
    (continuous_const.prodMk continuous_id).continuousAt.tendsto
  exact ⟨u_lift, hu0, ht_tend.eventually hu_eq, hα⟩

/-- Time derivative of the nearest-point projection `θ ↦ π(ϱ, θ)` at `θ = t` for `ϱ ∈ Γ(t)`
(`proj`, `tech.tex` line 366). -/
theorem thm_proj_time_deriv (S : MovingCurveSystem) {t : ℝ} {ϱ : E2} (hϱ : ϱ ∈ curve S t) :
    HasDerivAt (fun θ ↦ curveProj S ϱ θ)
      (⟪curveVel S ϱ t, unitNormal S ϱ t⟫_ℝ • unitNormal S ϱ t) t := by
  set u₀ := paramPreimage S ϱ t
  have hγu₀ : paramCurve S t u₀ = ϱ := paramCurve_paramPreimage hϱ
  obtain ⟨u_lift, hu0, hproj_ev, hα⟩ := exists_projParamLift_at_point S hϱ
  have h1 := hasDerivAt_paramCurve_comp S hα
  rw [hu0, hγu₀] at h1
  refine (h1.congr_of_eventuallyEq hproj_ev).congr_deriv ?_
  rw [show paramPreimage S ϱ t = u₀ from rfl,
    div_mul_cancel₀ _ (paramSignedSpeed_ne_zero S t u₀), neg_smul, ← hγu₀,
    unitTangent_paramCurve, unitNormal_paramCurve]
  have hdecomp :=
    eq_inner_smul_add_inner_smul_unitNormalParam S t u₀ (curveVel S (paramCurve S t u₀) t)
  conv_lhs => arg 1; rw [hdecomp]
  module

/-! ### Frame Time Derivatives, Angular Velocity (`rate.str`), and Stretch Rate (`rate.str`) -/

theorem hasDerivAt_norm_deriv_paramCurve_time (S : MovingCurveSystem) (t s : ℝ) :
    HasDerivAt (fun θ ↦ ‖deriv (paramCurve S θ) s‖)
      ((curveParamBeta S * paramSignedSpeed S t s) *
        ⟪unitTangentParam S t s,
          arcDeriv S (fun q ↦ curveVel S q t) (paramCurve S t s) t⟫_ℝ) t := by
  have hder := hasDerivAt_deriv_paramCurve_time S t s
  have hne : deriv (paramCurve S t) s ≠ 0 := deriv_paramCurve_ne_zero S t s
  have hfun_norm : (fun θ ↦ ‖deriv (paramCurve S θ) s‖) =
      fun θ ↦ Real.sqrt ⟪deriv (paramCurve S θ) s, deriv (paramCurve S θ) s⟫_ℝ := by
    funext θ
    rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [hfun_norm]
  have hpos_sq : ⟪deriv (paramCurve S t) s, deriv (paramCurve S t) s⟫_ℝ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
  refine ((hder.inner ℝ hder).sqrt hpos_sq).congr_deriv ?_
  have hγ : deriv (paramCurve S t) s = paramSignedSpeed S t s • unitTangentParam S t s :=
    deriv_paramCurve_eq_smul_unitTangentParam S t s
  have hnorm : ‖deriv (paramCurve S t) s‖ = curveParamBeta S * paramSignedSpeed S t s := by
    rw [paramSignedSpeed, ← mul_assoc, curveParamBeta_mul_self, one_mul]
  rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _), hnorm, hγ,
    real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm]
  have hv_ne : paramSignedSpeed S t s ≠ 0 := paramSignedSpeed_ne_zero S t s
  have hβ_ne : curveParamBeta S ≠ 0 := curveParamBeta_ne_zero S
  field_simp [hv_ne, hβ_ne]
  ring_nf
  rw [curveParamBeta_sq]; ring

private lemma hasDerivAt_unitTangentParam_time (S : MovingCurveSystem) (t s : ℝ) :
    HasDerivAt (fun θ ↦ unitTangentParam S θ s)
      (⟪unitNormalParam S t s,
          arcDeriv S (fun q ↦ curveVel S q t) (paramCurve S t s) t⟫_ℝ •
        unitNormalParam S t s) t := by
  have hfun : (fun θ ↦ unitTangentParam S θ s) =
      fun θ ↦ (curveParamBeta S * ‖deriv (paramCurve S θ) s‖⁻¹) • deriv (paramCurve S θ) s := by
    funext θ
    rw [unitTangentParam_def, EuclideanGeometry.planarUnitTangent_def, smul_smul]
  rw [hfun]
  have hnorm_d := hasDerivAt_norm_deriv_paramCurve_time S t s
  have hnorm_ne : ‖deriv (paramCurve S t) s‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (deriv_paramCurve_ne_zero S t s)
  have hsc : HasDerivAt (fun θ ↦ curveParamBeta S * ‖deriv (paramCurve S θ) s‖⁻¹)
      (curveParamBeta S *
        (-((curveParamBeta S * paramSignedSpeed S t s) *
            ⟪unitTangentParam S t s,
              arcDeriv S (fun q ↦ curveVel S q t) (paramCurve S t s) t⟫_ℝ) /
          ‖deriv (paramCurve S t) s‖ ^ 2)) t :=
    (hnorm_d.inv hnorm_ne).const_mul (curveParamBeta S)
  have hsm := hsc.smul (hasDerivAt_deriv_paramCurve_time S t s)
  refine hsm.congr_deriv ?_
  set v₀ := paramSignedSpeed S t s
  set τ₀ := unitTangentParam S t s
  set n₀ := unitNormalParam S t s
  set V' := arcDeriv S (fun q ↦ curveVel S q t) (paramCurve S t s) t
  have hv₀_ne : v₀ ≠ 0 := paramSignedSpeed_ne_zero S t s
  have hβ_ne : curveParamBeta S ≠ 0 := curveParamBeta_ne_zero S
  have hγ : deriv (paramCurve S t) s = v₀ • τ₀ := deriv_paramCurve_eq_smul_unitTangentParam S t s
  have hnorm : ‖deriv (paramCurve S t) s‖ = curveParamBeta S * v₀ := by
    dsimp only [v₀]; rw [paramSignedSpeed, ← mul_assoc, curveParamBeta_mul_self, one_mul]
  rw [hnorm, hγ, smul_smul, smul_smul]
  have hβv_ne : curveParamBeta S * v₀ ≠ 0 := mul_ne_zero hβ_ne hv₀_ne
  have hc1 : curveParamBeta S * (-((curveParamBeta S * v₀) * ⟪τ₀, V'⟫_ℝ) /
      (curveParamBeta S * v₀) ^ 2) * v₀ = -⟪τ₀, V'⟫_ℝ := by
    field_simp [hβv_ne]
  have hc2 : curveParamBeta S * (curveParamBeta S * v₀)⁻¹ * v₀ = 1 := by
    field_simp [hv₀_ne, hβ_ne]
  rw [hc1, hc2, one_smul]
  have hdecomp := eq_inner_smul_add_inner_smul_unitNormalParam S t s V'
  dsimp only [τ₀, n₀, V'] at hdecomp ⊢
  conv_lhs => arg 1; rw [hdecomp]
  rw [real_inner_comm (x := unitTangentParam S t s),
    real_inner_comm (x := unitNormalParam S t s)]
  module

private lemma hasDerivAt_unitTangentParam_comp (S : MovingCurveSystem) {α : ℝ → ℝ} {α' t : ℝ}
    (hα : HasDerivAt α α' t) :
    HasDerivAt (fun θ ↦ unitTangentParam S θ (α θ))
      ((⟪unitNormalParam S t (α t),
          arcDeriv S (fun q ↦ curveVel S q t) (paramCurve S t (α t)) t⟫_ℝ +
        α' * paramSignedSpeed S t (α t) * signedCurvParam S t (α t)) •
        unitNormalParam S t (α t)) t := by
  have hd : DifferentiableAt ℝ (Function.uncurry (unitTangentParam S)) (t, α t) :=
    ((contDiff_unitTangentParam S).differentiable two_ne_zero) (t, α t)
  have hpair : HasDerivAt (fun θ : ℝ ↦ (θ, α θ)) ((1 : ℝ), α') t :=
    (hasDerivAt_id t).prodMk hα
  have hcomp := hd.hasFDerivAt.comp_hasDerivAt t hpair
  have he1 : fderiv ℝ (Function.uncurry (unitTangentParam S)) (t, α t) ((1 : ℝ), (0 : ℝ)) =
      ⟪unitNormalParam S t (α t),
        arcDeriv S (fun q ↦ curveVel S q t) (paramCurve S t (α t)) t⟫_ℝ •
      unitNormalParam S t (α t) := by
    have hline : HasDerivAt (fun θ : ℝ ↦ (θ, α t)) ((1 : ℝ), (0 : ℝ)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t (α t))
    rw [← (hd.hasFDerivAt.comp_hasDerivAt t hline).deriv]
    exact (hasDerivAt_unitTangentParam_time S t (α t)).deriv
  have he2 : fderiv ℝ (Function.uncurry (unitTangentParam S)) (t, α t) ((0 : ℝ), (1 : ℝ)) =
      (paramSignedSpeed S t (α t) * signedCurvParam S t (α t)) •
        unitNormalParam S t (α t) := by
    have hline : HasDerivAt (fun s : ℝ ↦ (t, s)) ((0 : ℝ), (1 : ℝ)) (α t) :=
      (hasDerivAt_const (α t) t).prodMk (hasDerivAt_id (α t))
    rw [← (hd.hasFDerivAt.comp_hasDerivAt (α t) hline).deriv]
    change deriv (unitTangentParam S t) (α t) = _
    rw [(hasDerivAt_unitTangentParam S t (α t)).deriv, paramSignedSpeed]
  have hvec : ((1 : ℝ), α') = (1 : ℝ) • ((1 : ℝ), (0 : ℝ)) + α' • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  refine hcomp.congr_deriv ?_
  rw [hvec, map_add, map_smul, map_smul, one_smul, he1, he2, smul_smul, ← add_smul]
  congr 1; ring

/-- Time derivative of `θ ↦ τ(π(ϱ, θ), θ)` at `θ = t` (`def.omega`, `tech.tex` line 235). -/
theorem hasDerivAt_unitTangent_proj_time_explicit (S : MovingCurveSystem) {t : ℝ} {ϱ : E2}
    (hϱ : ϱ ∈ curve S t) :
    HasDerivAt (fun θ ↦ unitTangent S (curveProj S ϱ θ) θ)
      ((⟪unitNormal S ϱ t, arcDeriv S (fun q ↦ curveVel S q t) ϱ t⟫_ℝ -
        signedCurv S ϱ t * ⟪curveVel S ϱ t, unitTangent S ϱ t⟫_ℝ) •
        unitNormal S ϱ t) t := by
  set u₀ := paramPreimage S ϱ t
  have hγu₀ : paramCurve S t u₀ = ϱ := paramCurve_paramPreimage hϱ
  obtain ⟨u_lift, hu0, hu_eq, hα⟩ := exists_projParamLift_at_point S hϱ
  have htan_ev : (fun θ ↦ unitTangent S (curveProj S ϱ θ) θ) =ᶠ[𝓝 t]
      (fun θ ↦ unitTangentParam S θ (u_lift (ϱ, θ))) :=
    hu_eq.mono fun θ hθ ↦ by dsimp only; rw [hθ, unitTangent_paramCurve]
  have h1 := hasDerivAt_unitTangentParam_comp S hα
  rw [hu0, ← unitNormal_paramCurve, ← signedCurv_paramCurve, hγu₀] at h1
  refine (h1.congr_of_eventuallyEq htan_ev).congr_deriv ?_
  congr 1
  rw [show paramPreimage S ϱ t = u₀ from rfl,
    div_mul_cancel₀ _ (paramSignedSpeed_ne_zero S t u₀)]; ring

/-- Time derivative of `θ ↦ n(π(ϱ, θ), θ)` at `θ = t`. -/
theorem hasDerivAt_unitNormal_proj_time_explicit (S : MovingCurveSystem) {t : ℝ} {ϱ : E2}
    (hϱ : ϱ ∈ curve S t) :
    HasDerivAt (fun θ ↦ unitNormal S (curveProj S ϱ θ) θ)
      (-(⟪unitNormal S ϱ t, arcDeriv S (fun q ↦ curveVel S q t) ϱ t⟫_ℝ -
        signedCurv S ϱ t * ⟪curveVel S ϱ t, unitTangent S ϱ t⟫_ℝ) •
        unitTangent S ϱ t) t := by
  have hfun : (fun θ ↦ unitNormal S (curveProj S ϱ θ) θ) =
      ⇑EuclideanGeometry.rot90CLM ∘ fun θ ↦ unitTangent S (curveProj S ϱ θ) θ := by
    funext θ
    set s := paramPreimage S (curveProj S ϱ θ) θ
    have hs : paramCurve S θ s = curveProj S ϱ θ :=
      paramCurve_paramPreimage (curveProj_mem_curve S ϱ θ)
    rw [Function.comp_apply, EuclideanGeometry.rot90CLM_apply, ← hs, unitNormal_paramCurve,
      unitTangent_paramCurve, unitNormalParam_eq_rot90]
  rw [hfun]
  refine (EuclideanGeometry.rot90CLM.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_unitTangent_proj_time_explicit S hϱ)).congr_deriv ?_
  set u₀ := paramPreimage S ϱ t
  have hγu₀ : paramCurve S t u₀ = ϱ := paramCurve_paramPreimage hϱ
  rw [← hγu₀, unitNormal_paramCurve, unitTangent_paramCurve, EuclideanGeometry.rot90CLM_apply,
    EuclideanGeometry.rot90_smul, unitNormalParam_eq_rot90, EuclideanGeometry.rot90_rot90,
    smul_neg, neg_smul]

private lemma contDiff_curveVel_paramCurve (S : MovingCurveSystem) (t : ℝ) :
    ContDiff ℝ 2 (fun s ↦ curveVel S (paramCurve S t s) t) := by
  have heq : (fun s ↦ curveVel S (paramCurve S t s) t) =
      fun s ↦ deriv (fun θ ↦ paramCurve S θ s) t :=
    funext fun s ↦ (hasDerivAt_paramCurve_time S t s).deriv.symm
  rw [heq]
  have h1 : ContDiff ℝ 2 (fderiv ℝ (Function.uncurry (paramCurve S))) :=
    (contDiff_paramCurve S).fderiv_right (by decide)
  have h2 : ContDiff ℝ 2 (fun u : ℝ ↦
      fderiv ℝ (Function.uncurry (paramCurve S)) (t, u) ((1 : ℝ), (0 : ℝ))) :=
    (h1.comp (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const
  have heq2 : (fun u : ℝ ↦ deriv (fun θ ↦ paramCurve S θ u) t) =
      fun u : ℝ ↦ fderiv ℝ (Function.uncurry (paramCurve S)) (t, u) ((1 : ℝ), (0 : ℝ)) := by
    funext u
    have hd := ((contDiff_paramCurve S).differentiable (by decide)) (t, u)
    have hline : HasDerivAt (fun θ : ℝ ↦ (θ, u)) ((1 : ℝ), (0 : ℝ)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t u)
    exact (hd.hasFDerivAt.comp_hasDerivAt t hline).deriv
  rw [heq2]; exact h2

/-- Arc-length derivative of the normal velocity component `V_n = ⟪V, n⟫` (`dif.vn`,
`tech.tex` line 424). -/
theorem arcDeriv_velNormal (S : MovingCurveSystem) {t : ℝ} {ϱ : E2} (hϱ : ϱ ∈ curve S t) :
    arcDeriv S (fun q ↦ ⟪curveVel S q t, unitNormal S q t⟫_ℝ) ϱ t =
      ⟪arcDeriv S (fun q ↦ curveVel S q t) ϱ t, unitNormal S ϱ t⟫_ℝ -
        signedCurv S ϱ t * ⟪curveVel S ϱ t, unitTangent S ϱ t⟫_ℝ := by
  set u₀ := paramPreimage S ϱ t
  have hγu₀ : paramCurve S t u₀ = ϱ := paramCurve_paramPreimage hϱ
  rw [← hγu₀, arcDeriv_paramCurve_eq_inv_smul]
  have hV_d : HasDerivAt (fun u ↦ curveVel S (paramCurve S t u) t)
      (paramSignedSpeed S t u₀ •
        arcDeriv S (fun q ↦ curveVel S q t) (paramCurve S t u₀) t) u₀ := by
    have hd := ((contDiff_curveVel_paramCurve S t).differentiable two_ne_zero u₀).hasDerivAt
    refine hd.congr_deriv ?_
    rw [arcDeriv_paramCurve_eq_inv_smul, smul_smul,
      mul_inv_cancel₀ (paramSignedSpeed_ne_zero S t u₀), one_smul]
  have hn_fun : (fun u ↦ unitNormal S (paramCurve S t u) t) = unitNormalParam S t :=
    funext (unitNormal_paramCurve S t)
  have hn_d : HasDerivAt (fun u ↦ unitNormal S (paramCurve S t u) t)
      (-(paramSignedSpeed S t u₀ * signedCurv S (paramCurve S t u₀) t) •
        unitTangent S (paramCurve S t u₀) t) u₀ := by
    rw [hn_fun, unitTangent_paramCurve, signedCurv_paramCurve, paramSignedSpeed]
    exact hasDerivAt_unitNormalParam S t u₀
  have hprod := hV_d.inner ℝ hn_d
  rw [hprod.deriv, smul_eq_mul, real_inner_smul_left, real_inner_smul_right, mul_add]
  have hv_ne : paramSignedSpeed S t u₀ ≠ 0 := paramSignedSpeed_ne_zero S t u₀
  have hc1 : (paramSignedSpeed S t u₀)⁻¹ *
      (paramSignedSpeed S t u₀ *
        ⟪arcDeriv S (fun q ↦ curveVel S q t) (paramCurve S t u₀) t,
          unitNormal S (paramCurve S t u₀) t⟫_ℝ) =
      ⟪arcDeriv S (fun q ↦ curveVel S q t) (paramCurve S t u₀) t,
        unitNormal S (paramCurve S t u₀) t⟫_ℝ := by
    rw [← mul_assoc, inv_mul_cancel₀ hv_ne, one_mul]
  have hc2 : (paramSignedSpeed S t u₀)⁻¹ *
      (-(paramSignedSpeed S t u₀ * signedCurv S (paramCurve S t u₀) t) *
        ⟪curveVel S (paramCurve S t u₀) t, unitTangent S (paramCurve S t u₀) t⟫_ℝ) =
      -(signedCurv S (paramCurve S t u₀) t *
        ⟪curveVel S (paramCurve S t u₀) t, unitTangent S (paramCurve S t u₀) t⟫_ℝ) := by
    field_simp [hv_ne]
  rw [hc1, hc2]; ring

private noncomputable def localArcLength (S : MovingCurveSystem) (t s₁ s₂ : ℝ) : ℝ :=
  curveParamBeta S * ∫ u in s₁..s₂, ‖deriv (paramCurve S t) u‖

private lemma exists_min_speed (S : MovingCurveSystem) (t : ℝ) :
    ∃ m : ℝ, 0 < m ∧ ∀ u, m ≤ ‖deriv (paramCurve S t) u‖ := by
  have hg_cont : Continuous (fun u ↦ ‖deriv (paramCurve S t) u‖) :=
    ((contDiff_deriv_paramCurve_uncurry S).comp
      (contDiff_const.prodMk contDiff_id)).continuous.norm
  obtain ⟨u₀, -, hu₀⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr S.hP.le⟩
    hg_cont.continuousOn
  refine ⟨‖deriv (paramCurve S t) u₀‖,
    norm_pos_iff.mpr (deriv_paramCurve_ne_zero S t u₀), fun u ↦ ?_⟩
  have hper : ‖deriv (paramCurve S t) (u - (⌊u / S.P⌋ : ℝ) * S.P)‖ =
      ‖deriv (paramCurve S t) u‖ := by
    have hder := deriv_comp_add_const (paramCurve S t) (-⌊u / S.P⌋ • S.P) u
    have hfun : (fun x ↦ paramCurve S t (x + -⌊u / S.P⌋ • S.P)) = paramCurve S t :=
      funext fun x ↦ by
        rw [neg_zsmul, ← sub_eq_add_neg]
        exact (periodic_paramCurve S t).sub_zsmul_eq (x := x) ⌊u / S.P⌋
    rw [hfun] at hder
    simpa [sub_eq_add_neg, zsmul_eq_mul] using congrArg norm hder.symm
  have hshift : u - (⌊u / S.P⌋ : ℝ) * S.P ∈ Set.Icc 0 S.P :=
    ⟨sub_nonneg.mpr ((le_div_iff₀ S.hP).mp (Int.floor_le (u / S.P))),
     by have := (div_lt_iff₀ S.hP).mp (Int.lt_floor_add_one (u / S.P)); linarith⟩
  exact hper ▸ hu₀ hshift

private lemma existsUnique_localArcParamOfLength (S : MovingCurveSystem) (t s₀ δ : ℝ) :
    ∃! s : ℝ, localArcLength S t s₀ s = δ := by
  let g : ℝ → ℝ := fun u ↦ ‖deriv (paramCurve S t) u‖
  have hg_cont : Continuous g :=
    ((contDiff_deriv_paramCurve_uncurry S).comp (contDiff_const.prodMk contDiff_id)).continuous.norm
  have hg_pos : ∀ u, 0 < g u := fun u ↦ norm_pos_iff.mpr (deriv_paramCurve_ne_zero S t u)
  obtain ⟨m, hm_pos, hm_le⟩ := exists_min_speed S t
  let I : ℝ → ℝ := fun s ↦ ∫ u in s₀..s, g u
  have hI_deriv : ∀ s, HasDerivAt I (g s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable s₀ s)
      hg_cont.stronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt
  have hI_strict : StrictMono I :=
    strictMono_of_deriv_pos fun s ↦ by rw [(hI_deriv s).deriv]; exact hg_pos s
  have hI_cont : Continuous I := continuous_iff_continuousAt.mpr fun s ↦ (hI_deriv s).continuousAt
  set δ' : ℝ := curveParamBeta S * δ
  set a : ℝ := min s₀ (s₀ + (δ' - 1) / m)
  set b : ℝ := max s₀ (s₀ + (δ' + 1) / m)
  have ha_le_s₀ : a ≤ s₀ := min_le_left _ _
  have hs₀_le_b : s₀ ≤ b := le_max_left _ _
  have hIa : I a ≤ δ' := by
    have hint : ∫ _ in a..s₀, m ≤ ∫ u in a..s₀, g u :=
      intervalIntegral.integral_mono_on ha_le_s₀ (continuous_const.intervalIntegrable a s₀)
        (hg_cont.intervalIntegrable a s₀) fun u _ ↦ hm_le u
    rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_symm s₀ a] at hint
    have ha2 : a ≤ s₀ + (δ' - 1) / m := min_le_right _ _
    have hmul : 1 - δ' ≤ (s₀ - a) * m := by
      have : (1 - δ') / m ≤ s₀ - a := by
        rw [show (1 - δ') / m = -((δ' - 1) / m) by ring]; linarith
      calc 1 - δ' = ((1 - δ') / m) * m := (div_mul_cancel₀ _ hm_pos.ne').symm
        _ ≤ (s₀ - a) * m := mul_le_mul_of_nonneg_right this hm_pos.le
    change (s₀ - a) * m ≤ -I a at hint
    linarith
  have hIb : δ' ≤ I b := by
    have hint : ∫ _ in s₀..b, m ≤ ∫ u in s₀..b, g u :=
      intervalIntegral.integral_mono_on hs₀_le_b (continuous_const.intervalIntegrable s₀ b)
        (hg_cont.intervalIntegrable s₀ b) fun u _ ↦ hm_le u
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint
    have hb2 : s₀ + (δ' + 1) / m ≤ b := le_max_right _ _
    have hmul : δ' + 1 ≤ (b - s₀) * m := by
      have : (δ' + 1) / m ≤ b - s₀ := by linarith
      calc δ' + 1 = ((δ' + 1) / m) * m := (div_mul_cancel₀ _ hm_pos.ne').symm
        _ ≤ (b - s₀) * m := mul_le_mul_of_nonneg_right this hm_pos.le
    change (b - s₀) * m ≤ I b at hint
    linarith
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc (ha_le_s₀.trans hs₀_le_b) hI_cont.continuousOn
    ⟨hIa, hIb⟩
  refine ⟨s, ?_, fun s' hs' ↦ hI_strict.injective ?_⟩
  · change curveParamBeta S * I s = δ
    rw [hs, ← mul_assoc, curveParamBeta_mul_self, one_mul]
  · rw [hs]
    have h1 : curveParamBeta S * I s' = δ := hs'
    calc I s' = (curveParamBeta S * curveParamBeta S) * I s' := by
            rw [curveParamBeta_mul_self, one_mul]
      _ = curveParamBeta S * (curveParamBeta S * I s') := by ring
      _ = δ' := by rw [h1]

/-- Unique curve parameter `u(δ)` at signed arc length `δ` from `s₀` along `Γ(t)`. -/
noncomputable def localArcParamOfLength (S : MovingCurveSystem) (t s₀ δ : ℝ) : ℝ :=
  (existsUnique_localArcParamOfLength S t s₀ δ).choose

private lemma localArcLength_localArcParamOfLength (S : MovingCurveSystem) (t s₀ δ : ℝ) :
    localArcLength S t s₀ (localArcParamOfLength S t s₀ δ) = δ :=
  (existsUnique_localArcParamOfLength S t s₀ δ).choose_spec.1

theorem arcLengthOnParam_localArcParamOfLength (S : MovingCurveSystem) (t s₀ δ : ℝ) :
    arcLengthOnParam S t s₀ (localArcParamOfLength S t s₀ δ) = δ := by
  rw [arcLengthOnParam_def]; exact localArcLength_localArcParamOfLength S t s₀ δ

private lemma localArcParamOfLength_localArcLength (S : MovingCurveSystem) (t s₀ s : ℝ) :
    localArcParamOfLength S t s₀ (localArcLength S t s₀ s) = s :=
  ((existsUnique_localArcParamOfLength S t s₀ (localArcLength S t s₀ s)).choose_spec.2 s rfl).symm

private lemma hasDerivAt_localArcParamOfLength (S : MovingCurveSystem) (t s₀ : ℝ) :
    HasDerivAt (localArcParamOfLength S t s₀) (paramSignedSpeed S t s₀)⁻¹ 0 := by
  have hg_cont : Continuous (fun u ↦ ‖deriv (paramCurve S t) u‖) :=
    ((contDiff_deriv_paramCurve_uncurry S).comp (contDiff_const.prodMk contDiff_id)).continuous.norm
  have hL_deriv : HasDerivAt (localArcLength S t s₀) (paramSignedSpeed S t s₀) s₀ := by
    have hi := intervalIntegral.integral_hasDerivAt_right
      (hg_cont.intervalIntegrable s₀ s₀)
      hg_cont.stronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt
    have hfun : (fun y ↦ curveParamBeta S * ∫ u in s₀..y, ‖deriv (paramCurve S t) u‖) =
        localArcLength S t s₀ := rfl
    rw [← hfun, paramSignedSpeed]
    exact hi.const_mul (curveParamBeta S)
  obtain ⟨m, hm_pos, hm_le⟩ := exists_min_speed S t
  have hu0 : localArcParamOfLength S t s₀ 0 = s₀ := by
    have h0 : localArcLength S t s₀ s₀ = 0 := by
      rw [localArcLength, intervalIntegral.integral_same (μ := volume), mul_zero]
    rw [← h0]; exact localArcParamOfLength_localArcLength S t s₀ s₀
  have hu_cont : ContinuousAt (localArcParamOfLength S t s₀) 0 := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε * m, mul_pos hε hm_pos, fun {δ} hδ ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at hδ
    rw [Real.dist_eq, hu0]
    set u := localArcParamOfLength S t s₀ δ
    have hLu : localArcLength S t s₀ u = δ := localArcLength_localArcParamOfLength S t s₀ δ
    have habsL : |localArcLength S t s₀ u| = |∫ v in s₀..u, ‖deriv (paramCurve S t) v‖| := by
      rw [localArcLength, abs_mul, abs_curveParamBeta, one_mul]
    have hbound : m * |u - s₀| ≤ |∫ v in s₀..u, ‖deriv (paramCurve S t) v‖| := by
      rcases le_total s₀ u with hle | hge
      · have hint := intervalIntegral.integral_mono_on hle
          (intervalIntegrable_const (μ := volume)) (hg_cont.intervalIntegrable s₀ u)
          fun v _ ↦ hm_le v
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hint
        rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg (le_trans (by positivity) hint)]
        exact hint
      · have hint := intervalIntegral.integral_mono_on hge
          (intervalIntegrable_const (μ := volume)) (hg_cont.intervalIntegrable u s₀)
          fun v _ ↦ hm_le v
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm,
          intervalIntegral.integral_symm (μ := volume) s₀ u] at hint
        rw [abs_of_nonpos (sub_nonpos.mpr hge), neg_sub,
          abs_of_nonpos (by nlinarith [hint, hm_pos, sub_nonneg.mpr hge])]
        exact hint
    have hmul : m * |u - s₀| < m * ε := by
      calc m * |u - s₀| ≤ |localArcLength S t s₀ u| := habsL ▸ hbound
        _ = |δ| := by rw [hLu]
        _ < ε * m := hδ
        _ = m * ε := mul_comm ε m
    exact lt_of_mul_lt_mul_left hmul hm_pos.le
  have hL0 : HasDerivAt (localArcLength S t s₀) (paramSignedSpeed S t s₀)
      (localArcParamOfLength S t s₀ 0) := by
    rwa [hu0]
  exact HasDerivAt.of_local_left_inverse hu_cont hL0
    (paramSignedSpeed_ne_zero S t s₀)
    (Filter.Eventually.of_forall (localArcLength_localArcParamOfLength S t s₀))

private lemma abs_sub_le_of_mem_uIcc {a b y : ℝ} (hy : y ∈ Set.uIcc a b) : |y - a| ≤ |b - a| := by
  rcases le_total a b with hle | hge
  · rw [uIcc_of_le hle] at hy
    rw [abs_of_nonneg (sub_nonneg.mpr hy.1), abs_of_nonneg (sub_nonneg.mpr hle)]; linarith [hy.2]
  · rw [uIcc_of_ge hge] at hy
    rw [abs_of_nonpos (sub_nonpos.mpr hy.2), abs_of_nonpos (sub_nonpos.mpr hge)]; linarith [hy.1]

/-- Stretch-rate limit formula (`rate.str`, `tech.tex` line 378). -/
theorem hasDerivAt_stretch_quotient (S : MovingCurveSystem) {t : ℝ} {ϱ : E2}
    (hϱ : ϱ ∈ curve S t) :
    Tendsto (fun p : ℝ × ℝ ↦
        ((curveParamBeta S * ∫ s in (paramPreimage S ϱ t)..
            (localArcParamOfLength S t (paramPreimage S ϱ t) p.2),
          ‖deriv (paramCurve S p.1) s‖) - p.2) / ((p.1 - t) * p.2))
      (𝓝[{p : ℝ × ℝ | p.1 ≠ t ∧ p.2 ≠ 0}] (t, 0))
      (𝓝 ⟪unitTangent S ϱ t, arcDeriv S (fun q ↦ curveVel S q t) ϱ t⟫_ℝ) := by
  set s₀ := paramPreimage S ϱ t
  have hγs₀ : paramCurve S t s₀ = ϱ := paramCurve_paramPreimage hϱ
  let f : ℝ × ℝ → ℝ := fun p ↦ ‖deriv (paramCurve S p.1) p.2‖
  have hf_cd : ContDiff ℝ 2 f :=
    (contDiff_deriv_paramCurve_uncurry S).norm ℝ fun p ↦ deriv_paramCurve_ne_zero S p.1 p.2
  have hf_cd1 : ContDiff ℝ 1 f := hf_cd.of_le (by decide)
  let g : ℝ × ℝ → ℝ := fun p ↦ deriv (fun θ ↦ f (θ, p.2)) p.1
  have hg_cont : Continuous g := by
    have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf_cd.fderiv_right (by decide)
    have h2 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ fderiv ℝ f p ((1 : ℝ), (0 : ℝ))) :=
      h1.clm_apply contDiff_const
    have heq : g = fun p : ℝ × ℝ ↦ fderiv ℝ f p ((1 : ℝ), (0 : ℝ)) := by
      funext p
      have hd := (hf_cd.differentiable two_ne_zero) (p.1, p.2)
      have hline : HasDerivAt (fun θ : ℝ ↦ (θ, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
        (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
      exact (hd.hasFDerivAt.comp_hasDerivAt p.1 hline).deriv
    rw [heq]; exact h2.continuous
  have hg_at : g (t, s₀) = (curveParamBeta S * paramSignedSpeed S t s₀) *
      ⟪unitTangent S ϱ t, arcDeriv S (fun q ↦ curveVel S q t) ϱ t⟫_ℝ := by
    dsimp only [g, f]
    rw [(hasDerivAt_norm_deriv_paramCurve_time S t s₀).deriv, hγs₀, ← hγs₀,
      unitTangent_paramCurve]
  let u : ℝ → ℝ := localArcParamOfLength S t s₀
  have hu_deriv := hasDerivAt_localArcParamOfLength S t s₀
  have hu0 : u 0 = s₀ := by
    dsimp only [u]
    have h0 : localArcLength S t s₀ s₀ = 0 := by
      rw [localArcLength, intervalIntegral.integral_same (μ := volume), mul_zero]
    rw [← h0]; exact localArcParamOfLength_localArcLength S t s₀ s₀
  have hF_deriv : ∀ (θ δ : ℝ),
      HasDerivAt (fun ξ ↦ localArcLength S ξ s₀ (u δ))
        (curveParamBeta S * ∫ s in s₀..(u δ), g (θ, s)) θ := by
    intro θ δ
    have hi := (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
      (f := fun ξ s ↦ f (ξ, s)) (x₀ := θ) (u := Set.univ) univ_mem
      (a := s₀) (b := u δ) hf_cd1.contDiffOn).hasDerivAt
    have hint_f : IntervalIntegrable
        (fun s ↦ fderiv ℝ (fun ξ ↦ f (ξ, s)) θ) volume s₀ (u δ) := by
      have heq : (fun s ↦ fderiv ℝ (fun ξ ↦ f (ξ, s)) θ) = fun s ↦
          (fderiv ℝ f (θ, s)).comp ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) := by
        funext s
        have hd := (hf_cd.differentiable two_ne_zero) (θ, s)
        have hline : HasFDerivAt (fun ξ : ℝ ↦ (ξ, s))
            ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) θ :=
          (hasFDerivAt_id θ).prodMk (hasFDerivAt_const s θ)
        exact (hd.hasFDerivAt.comp θ hline).fderiv
      rw [heq]
      exact (((hf_cd.fderiv_right (m := 1) (by decide)).continuous.comp
        (continuous_const.prodMk continuous_id)).clm_comp continuous_const).intervalIntegrable
        s₀ (u δ)
    have heq_int : (∫ s in s₀..(u δ), fderiv ℝ (fun ξ ↦ f (ξ, s)) θ) 1 =
        ∫ s in s₀..(u δ), g (θ, s) := by
      rw [ContinuousLinearMap.intervalIntegral_apply hint_f]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      have hd := ((hf_cd.differentiable two_ne_zero) (θ, s)).comp θ
        ((differentiableAt_id : DifferentiableAt ℝ id θ).prodMk
          (differentiableAt_const (c := s) (x := θ)))
      exact hd.hasFDerivAt.hasDerivAt.deriv
    rw [heq_int] at hi
    simpa [localArcLength, f] using hi.const_mul (curveParamBeta S)
  let Fnhds := 𝓝[{p : ℝ × ℝ | p.1 ≠ t ∧ p.2 ≠ 0}] (t, 0)
  have : Fnhds.NeBot := neBot_stretchRate_filter t
  rw [Metric.tendsto_nhds]
  intro ε hε
  set L₀ := ⟪unitTangent S ϱ t, arcDeriv S (fun q ↦ curveVel S q t) ϱ t⟫_ℝ
  set v₀ := paramSignedSpeed S t s₀
  have hv₀_ne : v₀ ≠ 0 := paramSignedSpeed_ne_zero S t s₀
  have hu_slope : Tendsto (fun δ : ℝ ↦ (u δ - s₀) / δ) (𝓝[≠] 0) (𝓝 v₀⁻¹) := by
    have hs := hasDerivAt_iff_tendsto_slope.mp hu_deriv
    have hfun : slope u 0 = fun δ ↦ (u δ - s₀) / δ := by
      funext δ; rw [slope_def_field, hu0, sub_zero]
    rwa [hfun] at hs
  have hu_bound : ∀ᶠ δ : ℝ in 𝓝[≠] 0, |(u δ - s₀) / δ| ≤ |v₀⁻¹| + 1 := by
    refine (Metric.tendsto_nhds.mp hu_slope 1 zero_lt_one).mono fun δ hδ ↦ ?_
    rw [Real.dist_eq] at hδ
    have htri := abs_sub_abs_le_abs_sub ((u δ - s₀) / δ) v₀⁻¹
    linarith
  have hmain_lim : Tendsto (fun δ : ℝ ↦ curveParamBeta S * ((u δ - s₀) / δ) * g (t, s₀))
      (𝓝[≠] 0) (𝓝 L₀) := by
    have hval : curveParamBeta S * v₀⁻¹ * g (t, s₀) = L₀ := by
      rw [hg_at]; dsimp only [v₀, L₀]
      have h1 : curveParamBeta S * (paramSignedSpeed S t s₀)⁻¹ *
          (curveParamBeta S * paramSignedSpeed S t s₀ *
            ⟪unitTangent S ϱ t, arcDeriv S (fun q ↦ curveVel S q t) ϱ t⟫_ℝ) =
          (curveParamBeta S ^ 2) *
            ((paramSignedSpeed S t s₀)⁻¹ * paramSignedSpeed S t s₀) *
            ⟪unitTangent S ϱ t, arcDeriv S (fun q ↦ curveVel S q t) ϱ t⟫_ℝ := by ring
      rw [h1, curveParamBeta_sq, inv_mul_cancel₀ hv₀_ne, one_mul, one_mul]
    rw [← hval]
    exact (tendsto_const_nhds.mul hu_slope).mul tendsto_const_nhds
  have hmain_ev : ∀ᶠ δ : ℝ in 𝓝[≠] 0,
      |curveParamBeta S * ((u δ - s₀) / δ) * g (t, s₀) - L₀| < ε / 2 := by
    simpa [Real.dist_eq] using Metric.tendsto_nhds.mp hmain_lim (ε / 2) (half_pos hε)
  set η : ℝ := (ε / 2) / (|v₀⁻¹| + 1)
  have hη_pos : 0 < η := div_pos (half_pos hε) (by positivity)
  obtain ⟨δ_g, hδ_g, hg_ball⟩ := Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := (t, s₀)))
    η hη_pos
  have hu_close : ∀ᶠ δ : ℝ in 𝓝 0, |u δ - s₀| < δ_g := by
    simpa [u, hu0, Real.dist_eq] using Metric.tendsto_nhds.mp hu_deriv.continuousAt.tendsto
      δ_g hδ_g
  have hp_θ : ∀ᶠ p : ℝ × ℝ in Fnhds, |p.1 - t| < δ_g := by
    have hc : ContinuousAt (fun p : ℝ × ℝ ↦ p.1) (t, 0) := continuous_fst.continuousAt
    simpa [Real.dist_eq] using
      (Metric.tendsto_nhds.mp hc.tendsto δ_g hδ_g).filter_mono nhdsWithin_le_nhds
  have hp_δ : ∀ᶠ p : ℝ × ℝ in Fnhds, p.2 ∈ ({(0 : ℝ)}ᶜ : Set ℝ) :=
    eventually_nhdsWithin_of_forall fun p hp ↦ hp.2
  have hp_δ_tend : Tendsto (fun p : ℝ × ℝ ↦ p.2) Fnhds (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, hp_δ⟩
  filter_upwards [self_mem_nhdsWithin, hp_θ, hp_δ_tend.eventually hu_bound,
    hp_δ_tend.eventually hmain_ev,
    (continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually hu_close]
    with p ⟨hpt, hpδ⟩ hθ_lt hbd hmain hu_lt
  have hFL : localArcLength S t s₀ (u p.2) = p.2 :=
    localArcLength_localArcParamOfLength S t s₀ p.2
  let H : ℝ → ℝ := fun x ↦
    localArcLength S x s₀ (u p.2) - (x - t) * (curveParamBeta S * (u p.2 - s₀) * g (t, s₀))
  have hH_deriv : ∀ x,
      HasDerivAt H (curveParamBeta S * ∫ s in s₀..(u p.2), (g (x, s) - g (t, s₀))) x := by
    intro x
    have hlin : HasDerivAt (fun y ↦ (y - t) * (curveParamBeta S * (u p.2 - s₀) * g (t, s₀)))
        (curveParamBeta S * (u p.2 - s₀) * g (t, s₀)) x := by
      simpa using ((hasDerivAt_id x).sub_const t).mul_const _
    refine ((hF_deriv x p.2).sub hlin).congr_deriv ?_
    have hi1 : IntervalIntegrable (fun s ↦ g (x, s)) volume s₀ (u p.2) :=
      (hg_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable s₀ (u p.2)
    have hi2 : IntervalIntegrable (fun _ : ℝ ↦ g (t, s₀)) volume s₀ (u p.2) :=
      continuous_const.intervalIntegrable s₀ (u p.2)
    rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hH_bound : ∀ x ∈ uIcc t p.1,
      ‖curveParamBeta S * ∫ s in s₀..(u p.2), (g (x, s) - g (t, s₀))‖ ≤ η * |u p.2 - s₀| := by
    intro x hx
    have hg_diff : ∀ s ∈ uIcc s₀ (u p.2), |g (x, s) - g (t, s₀)| ≤ η := fun s hs ↦ by
      have hpd : dist (x, s) (t, s₀) < δ_g := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        exact max_lt ((abs_sub_le_of_mem_uIcc hx).trans_lt hθ_lt)
          ((abs_sub_le_of_mem_uIcc hs).trans_lt hu_lt)
      exact (Real.dist_eq _ _ ▸ hg_ball hpd).le
    rw [Real.norm_eq_abs, abs_mul, abs_curveParamBeta, one_mul]
    have hint_abs : ∀ a b : ℝ, a ≤ b → (∀ s ∈ Set.Icc a b, |g (x, s) - g (t, s₀)| ≤ η) →
        |∫ s in a..b, (g (x, s) - g (t, s₀))| ≤ η * (b - a) := fun a b hab hsub ↦ by
      have hi := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
        (f := fun s ↦ g (x, s) - g (t, s₀)) hab
      have hm := intervalIntegral.integral_mono_on hab
        (hg_cont.comp (continuous_const.prodMk continuous_id) |>.sub continuous_const
          |>.abs.intervalIntegrable a b)
        (intervalIntegrable_const (μ := volume)) hsub
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hm
      exact hi.trans hm
    rcases le_total s₀ (u p.2) with hle | hge
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hint_abs s₀ (u p.2) hle fun s hs ↦ hg_diff s (uIcc_of_le hle ▸ hs)
    · rw [intervalIntegral.integral_symm (μ := volume) (u p.2) s₀, abs_neg,
        abs_of_nonpos (sub_nonpos.mpr hge), neg_sub]
      exact hint_abs (u p.2) s₀ hge fun s hs ↦ hg_diff s (uIcc_of_ge hge ▸ hs)
  have hmvt := (convex_uIcc t p.1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ ↦ (hH_deriv x).hasDerivWithinAt) hH_bound left_mem_uIcc right_mem_uIcc
  have hHt : H t = p.2 := by dsimp only [H]; rw [sub_self, zero_mul, sub_zero, hFL]
  rw [hHt, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  have hsplit : (localArcLength S p.1 s₀ (u p.2) - p.2) / ((p.1 - t) * p.2) -
      curveParamBeta S * ((u p.2 - s₀) / p.2) * g (t, s₀) =
      (H p.1 - p.2) / ((p.1 - t) * p.2) := by
    dsimp only [H]
    field_simp [sub_ne_zero.mpr hpt, hpδ]
    ring
  have herr_le : |(localArcLength S p.1 s₀ (u p.2) - p.2) / ((p.1 - t) * p.2) -
      curveParamBeta S * ((u p.2 - s₀) / p.2) * g (t, s₀)| ≤ ε / 2 := by
    rw [hsplit, abs_div, abs_mul]
    have hden : 0 < |p.1 - t| * |p.2| := mul_pos (abs_pos.mpr (sub_ne_zero.mpr hpt))
      (abs_pos.mpr hpδ)
    calc |H p.1 - p.2| / (|p.1 - t| * |p.2|)
        ≤ (η * |u p.2 - s₀| * |p.1 - t|) / (|p.1 - t| * |p.2|) :=
          div_le_div_of_nonneg_right hmvt hden.le
      _ = η * |(u p.2 - s₀) / p.2| := by
          rw [abs_div]; field_simp [abs_ne_zero.mpr (sub_ne_zero.mpr hpt), abs_ne_zero.mpr hpδ]
      _ ≤ η * (|v₀⁻¹| + 1) := mul_le_mul_of_nonneg_left hbd hη_pos.le
      _ = ε / 2 := div_mul_cancel₀ _ (by positivity)
  rw [Real.dist_eq]
  have htri := abs_add_le
    ((localArcLength S p.1 s₀ (u p.2) - p.2) / ((p.1 - t) * p.2) -
      curveParamBeta S * ((u p.2 - s₀) / p.2) * g (t, s₀))
    (curveParamBeta S * ((u p.2 - s₀) / p.2) * g (t, s₀) - L₀)
  have heq_sub : (localArcLength S p.1 s₀ (u p.2) - p.2) / ((p.1 - t) * p.2) - L₀ =
      ((localArcLength S p.1 s₀ (u p.2) - p.2) / ((p.1 - t) * p.2) -
        curveParamBeta S * ((u p.2 - s₀) / p.2) * g (t, s₀)) +
        (curveParamBeta S * ((u p.2 - s₀) / p.2) * g (t, s₀) - L₀) := by ring
  change |(localArcLength S p.1 s₀ (u p.2) - p.2) / ((p.1 - t) * p.2) - L₀| < ε
  rw [heq_sub]; linarith

/-! ### Projection Arc-Length Stretch (`dot.ln1`), Curvature Rate (`kappa.prir`), and Normal
Velocity Rate (`vn.pror`) -/

private lemma contDiff_arcDeriv_curveVel_paramCurve (S : MovingCurveSystem) (t : ℝ) :
    ContDiff ℝ 1 (fun s ↦ arcDeriv S (fun r ↦ curveVel S r t) (paramCurve S t s) t) := by
  have heq : (fun s ↦ arcDeriv S (fun r ↦ curveVel S r t) (paramCurve S t s) t) =
      fun s ↦ (paramSignedSpeed S t s)⁻¹ •
        fderiv ℝ (fun u ↦ curveVel S (paramCurve S t u) t) s 1 := by
    funext s
    rw [arcDeriv_paramCurve_eq_inv_smul]
    have hd := ((contDiff_curveVel_paramCurve S t).differentiable two_ne_zero s).hasFDerivAt
    rw [← hd.hasDerivAt.deriv]
  rw [heq]
  have hv_u : ContDiff ℝ 1 (paramSignedSpeed S t) :=
    ((((contDiff_deriv_paramCurve_uncurry S).comp
      ((contDiff_const (c := t)).prodMk contDiff_id)).norm ℝ fun s ↦
        deriv_paramCurve_ne_zero S t s).const_smul (curveParamBeta S)).of_le (by decide)
  exact (hv_u.inv fun s ↦ paramSignedSpeed_ne_zero S t s).smul
    (((contDiff_curveVel_paramCurve S t).fderiv_right (m := 1) (by decide)).clm_apply
      contDiff_const)

/-- Arc-length derivative of `π(·, θ)` differentiated in time at `θ = t` (`pi.rho`,
`tech.tex` line 438). -/
theorem hasDerivAt_deriv_paramCurve_proj (S : MovingCurveSystem) {t : ℝ} {ϱ : E2}
    (hϱ : ϱ ∈ curve S t) :
    HasDerivAt (fun θ ↦ arcDeriv S (fun q ↦ curveProj S q θ) ϱ t)
      ((⟪unitNormal S ϱ t, arcDeriv S (fun q ↦ curveVel S q t) ϱ t⟫_ℝ -
          signedCurv S ϱ t * ⟪curveVel S ϱ t, unitTangent S ϱ t⟫_ℝ) •
        unitNormal S ϱ t -
        (signedCurv S ϱ t * ⟪curveVel S ϱ t, unitNormal S ϱ t⟫_ℝ) •
          unitTangent S ϱ t) t := by
  set u₀ := paramPreimage S ϱ t
  have hγu₀ : paramCurve S t u₀ = ϱ := paramCurve_paramPreimage hϱ
  obtain ⟨u_lift, _, hu_cd, hu_eq⟩ := exists_contDiffAt_projParamLift S t u₀
  rw [hγu₀] at hu_cd hu_eq
  let w : ℝ × ℝ → ℝ := fun p ↦ u_lift (paramCurve S t p.2, p.1)
  have hw_cd : ContDiffAt ℝ 2 w (t, u₀) := by
    have hmap : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ (paramCurve S t p.2, p.1)) :=
      (((contDiff_paramCurve_apply S t).of_le (by decide)).comp contDiff_snd).prodMk contDiff_fst
    have hu_cd' : ContDiffAt ℝ 2 u_lift (paramCurve S t (t, u₀).2, (t, u₀).1) := by
      dsimp only; rw [hγu₀]; exact hu_cd
    exact hu_cd'.comp (t, u₀) hmap.contDiffAt
  let F : ℝ × ℝ → E2 := fun p ↦ paramCurve S p.1 (w p)
  have hF_cd : ContDiffAt ℝ 2 F (t, u₀) :=
    ((contDiff_paramCurve S).of_le (by decide)).contDiffAt.comp (t, u₀)
      (contDiffAt_fst.prodMk hw_cd)
  have hF_eq : ∀ᶠ p : ℝ × ℝ in 𝓝 (t, u₀), F p = curveProj S (paramCurve S t p.2) p.1 := by
    have htend : Tendsto (fun p : ℝ × ℝ ↦ (paramCurve S t p.2, p.1)) (𝓝 (t, u₀)) (𝓝 (ϱ, t)) := by
      have hc : Continuous (fun p : ℝ × ℝ ↦ (paramCurve S t p.2, p.1)) :=
        ((contDiff_paramCurve_apply S t).continuous.comp continuous_snd).prodMk continuous_fst
      rw [← hγu₀]; exact hc.continuousAt.tendsto
    exact (htend.eventually hu_eq).mono fun p hp ↦ hp.symm
  obtain ⟨U, hU_eq, hU_open, hU_mem⟩ := _root_.eventually_nhds_iff.mp hF_eq
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp (hU_open.mem_nhds hU_mem)
  have hderiv_s_ev : (fun θ ↦ deriv (fun s ↦ curveProj S (paramCurve S t s) θ) u₀) =ᶠ[𝓝 t]
      (fun θ ↦ deriv (fun s ↦ F (θ, s)) u₀) :=
    Filter.mem_of_superset (Metric.ball_mem_nhds t hr_pos) fun θ hθ ↦ by
      change deriv (fun s ↦ curveProj S (paramCurve S t s) θ) u₀ = deriv (fun s ↦ F (θ, s)) u₀
      refine Filter.EventuallyEq.deriv_eq <|
        Filter.mem_of_superset (Metric.ball_mem_nhds u₀ hr_pos) fun s hs ↦ ?_
      change curveProj S (paramCurve S t s) θ = F (θ, s)
      exact (hU_eq (θ, s) (hr_sub (by
        rw [Metric.mem_ball, Prod.dist_eq] at *; exact max_lt hθ hs))).symm
  have hF_s_cd : ContDiffAt ℝ 1 (fun θ ↦ deriv (fun s ↦ F (θ, s)) u₀) t := by
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ F) (t, u₀) := hF_cd.fderiv_right (m := 1) (by decide)
    have h2 : ContDiffAt ℝ 1 (fun θ ↦ fderiv ℝ F (θ, u₀) ((0 : ℝ), (1 : ℝ))) t :=
      (h1.comp t (contDiffAt_id.prodMk contDiffAt_const)).clm_apply contDiffAt_const
    have heq : (fun θ ↦ deriv (fun s ↦ F (θ, s)) u₀) =ᶠ[𝓝 t]
        (fun θ ↦ fderiv ℝ F (θ, u₀) ((0 : ℝ), (1 : ℝ))) := by
      have hline_tend : Tendsto (fun θ : ℝ ↦ (θ, u₀)) (𝓝 t) (𝓝 (t, u₀)) :=
        (continuous_id.prodMk continuous_const).continuousAt.tendsto
      refine (hline_tend.eventually (hF_cd.eventually (by decide))).mono fun θ hθ ↦ ?_
      change deriv (fun s ↦ F (θ, s)) u₀ = fderiv ℝ F (θ, u₀) ((0 : ℝ), (1 : ℝ))
      have hd : DifferentiableAt ℝ F (θ, u₀) := hθ.differentiableAt two_ne_zero
      have hline : HasDerivAt (fun s : ℝ ↦ (θ, s)) ((0 : ℝ), (1 : ℝ)) u₀ :=
        (hasDerivAt_const u₀ θ).prodMk (hasDerivAt_id u₀)
      exact (hd.hasFDerivAt.comp_hasDerivAt u₀ hline).deriv
    exact h2.congr_of_eventuallyEq heq
  have hcomm := deriv_deriv_comm_of_contDiffAt hF_cd
  have hF_θ_ev : (fun s ↦ deriv (fun θ ↦ F (θ, s)) t) =ᶠ[𝓝 u₀]
      (fun s ↦ ⟪curveVel S (paramCurve S t s) t, unitNormal S (paramCurve S t s) t⟫_ℝ •
        unitNormal S (paramCurve S t s) t) := by
    refine Filter.mem_of_superset (Metric.ball_mem_nhds u₀ hr_pos) fun s hs ↦ ?_
    change deriv (fun θ ↦ F (θ, s)) t =
      ⟪curveVel S (paramCurve S t s) t, unitNormal S (paramCurve S t s) t⟫_ℝ •
        unitNormal S (paramCurve S t s) t
    have heq_θ : (fun θ ↦ F (θ, s)) =ᶠ[𝓝 t] (fun θ ↦ curveProj S (paramCurve S t s) θ) :=
      Filter.mem_of_superset (Metric.ball_mem_nhds t hr_pos) fun θ hθ ↦ by
        change F (θ, s) = curveProj S (paramCurve S t s) θ
        exact hU_eq (θ, s) (hr_sub (by
          rw [Metric.mem_ball, Prod.dist_eq] at *; exact max_lt hθ hs))
    rw [heq_θ.deriv_eq, (thm_proj_time_deriv S (paramCurve_mem_curve S t s)).deriv]
  have hvn_cd : ContDiff ℝ 2
      (fun s ↦ ⟪curveVel S (paramCurve S t s) t, unitNormal S (paramCurve S t s) t⟫_ℝ) := by
    have hn_cd : ContDiff ℝ 2 (fun s ↦ unitNormal S (paramCurve S t s) t) := by
      have hfn : (fun s ↦ unitNormal S (paramCurve S t s) t) = unitNormalParam S t :=
        funext (unitNormal_paramCurve S t)
      rw [hfn]
      exact (contDiff_unitNormalParam S).comp ((contDiff_const (c := t)).prodMk contDiff_id)
    exact (contDiff_curveVel_paramCurve S t).inner ℝ hn_cd
  have hvn_d : HasDerivAt
      (fun s ↦ ⟪curveVel S (paramCurve S t s) t, unitNormal S (paramCurve S t s) t⟫_ℝ)
      (paramSignedSpeed S t u₀ *
        (⟪arcDeriv S (fun q ↦ curveVel S q t) ϱ t, unitNormal S ϱ t⟫_ℝ -
          signedCurv S ϱ t * ⟪curveVel S ϱ t, unitTangent S ϱ t⟫_ℝ)) u₀ := by
    have hd := (hvn_cd.differentiable two_ne_zero u₀).hasDerivAt
    refine hd.congr_deriv ?_
    have harc := arcDeriv_paramCurve_eq_inv_smul S
      (fun q ↦ ⟪curveVel S q t, unitNormal S q t⟫_ℝ) t u₀
    rw [hγu₀, smul_eq_mul] at harc
    have hmul := congrArg (paramSignedSpeed S t u₀ * ·) harc
    rw [← mul_assoc, mul_inv_cancel₀ (paramSignedSpeed_ne_zero S t u₀), one_mul] at hmul
    rw [← hmul, arcDeriv_velNormal S hϱ]
  have hn_d : HasDerivAt (fun s ↦ unitNormal S (paramCurve S t s) t)
      (-(paramSignedSpeed S t u₀ * signedCurv S ϱ t) • unitTangent S ϱ t) u₀ := by
    have hfn : (fun s ↦ unitNormal S (paramCurve S t s) t) = unitNormalParam S t :=
      funext (unitNormal_paramCurve S t)
    rw [hfn, ← hγu₀, unitTangent_paramCurve, signedCurv_paramCurve, paramSignedSpeed]
    exact hasDerivAt_unitNormalParam S t u₀
  have hprod := hvn_d.smul hn_d
  rw [hγu₀] at hprod
  have hF_s_d : HasDerivAt (fun θ ↦ deriv (fun s ↦ F (θ, s)) u₀)
      (paramSignedSpeed S t u₀ •
        ((⟪unitNormal S ϱ t, arcDeriv S (fun q ↦ curveVel S q t) ϱ t⟫_ℝ -
            signedCurv S ϱ t * ⟪curveVel S ϱ t, unitTangent S ϱ t⟫_ℝ) •
          unitNormal S ϱ t -
          (signedCurv S ϱ t * ⟪curveVel S ϱ t, unitNormal S ϱ t⟫_ℝ) •
            unitTangent S ϱ t)) t := by
    have hd := (hF_s_cd.differentiableAt one_ne_zero).hasDerivAt
    refine hd.congr_deriv ?_
    have hsmul_pi : (fun s ↦
        ⟪curveVel S (paramCurve S t s) t, unitNormal S (paramCurve S t s) t⟫_ℝ •
          unitNormal S (paramCurve S t s) t) =
        (fun s ↦ ⟪curveVel S (paramCurve S t s) t, unitNormal S (paramCurve S t s) t⟫_ℝ) •
          (fun s ↦ unitNormal S (paramCurve S t s) t) := rfl
    rw [hcomm, hF_θ_ev.deriv_eq, hsmul_pi, hprod.deriv,
      real_inner_comm (unitNormal S ϱ t) (arcDeriv S (fun q ↦ curveVel S q t) ϱ t)]
    module
  have harc_fun : (fun θ ↦ arcDeriv S (fun q ↦ curveProj S q θ) ϱ t) =
      fun θ ↦ (paramSignedSpeed S t u₀)⁻¹ • deriv (fun s ↦ curveProj S (paramCurve S t s) θ) u₀ :=
    funext fun θ ↦ by rw [← hγu₀, arcDeriv_paramCurve_eq_inv_smul]
  rw [harc_fun]
  refine ((hF_s_d.congr_of_eventuallyEq hderiv_s_ev).const_smul
    (paramSignedSpeed S t u₀)⁻¹).congr_deriv ?_
  rw [smul_smul, inv_mul_cancel₀ (paramSignedSpeed_ne_zero S t u₀), one_smul]

/-- Time derivative of the arc-length stretch factor `‖π'_ϱ(ϱ, θ)‖` at `θ = t` (`dot.ln1`,
`tech.tex` line 369). -/
theorem thm_proj_arc_stretch (S : MovingCurveSystem) {t : ℝ} {ϱ : E2}
    (hϱ : ϱ ∈ curve S t) :
    HasDerivAt (fun θ ↦ ‖arcDeriv S (fun q ↦ curveProj S q θ) ϱ t‖)
      (-(signedCurv S ϱ t * ⟪curveVel S ϱ t, unitNormal S ϱ t⟫_ℝ)) t := by
  have hder := hasDerivAt_deriv_paramCurve_proj S hϱ
  have hat : arcDeriv S (fun q ↦ curveProj S q t) ϱ t = unitTangent S ϱ t := by
    set u₀ := paramPreimage S ϱ t
    have hγu₀ : paramCurve S t u₀ = ϱ := paramCurve_paramPreimage hϱ
    have hfn : (fun s ↦ curveProj S (paramCurve S t s) t) = paramCurve S t :=
      funext fun s ↦ curveProj_of_mem (paramCurve_mem_curve S t s)
    rw [← hγu₀, arcDeriv_paramCurve_eq_inv_smul, unitTangent_paramCurve, hfn,
      deriv_paramCurve_eq_smul_unitTangentParam, smul_smul,
      inv_mul_cancel₀ (paramSignedSpeed_ne_zero S t u₀), one_smul]
  have hne : arcDeriv S (fun q ↦ curveProj S q t) ϱ t ≠ 0 := by
    rw [hat]; intro h0; have := congrArg norm h0; simp [norm_unitTangent] at this
  have hnorm_fun : (fun θ ↦ ‖arcDeriv S (fun q ↦ curveProj S q θ) ϱ t‖) =
      fun θ ↦ Real.sqrt ⟪arcDeriv S (fun q ↦ curveProj S q θ) ϱ t,
        arcDeriv S (fun q ↦ curveProj S q θ) ϱ t⟫_ℝ :=
    funext fun θ ↦ by rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [hnorm_fun]
  have hpos_sq : ⟪arcDeriv S (fun q ↦ curveProj S q t) ϱ t,
      arcDeriv S (fun q ↦ curveProj S q t) ϱ t⟫_ℝ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
  refine ((hder.inner ℝ hder).sqrt hpos_sq).congr_deriv ?_
  rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _), hat, norm_unitTangent,
    inner_sub_right, inner_sub_left, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_left, inner_unitTangent_unitNormal,
    inner_unitNormal_unitTangent, real_inner_self_eq_norm_sq, norm_unitTangent]
  ring

private lemma hasDerivAt_signedCurvParam_time (S : MovingCurveSystem) (t s : ℝ) :
    HasDerivAt (fun θ ↦ signedCurvParam S θ s)
      (arcDeriv S (fun q ↦ ⟪unitNormal S q t, arcDeriv S (fun r ↦ curveVel S r t) q t⟫_ℝ)
          (paramCurve S t s) t -
        signedCurvParam S t s *
          ⟪unitTangentParam S t s,
            arcDeriv S (fun q ↦ curveVel S q t) (paramCurve S t s) t⟫_ℝ) t := by
  have hcurv_eq : ∀ θ u : ℝ, signedCurvParam S θ u =
      (paramSignedSpeed S θ u)⁻¹ *
        ⟪deriv (unitTangentParam S θ) u, unitNormalParam S θ u⟫_ℝ := fun θ u ↦ by
    rw [(hasDerivAt_unitTangentParam S θ u).deriv, real_inner_smul_left,
      real_inner_self_eq_norm_sq, norm_unitNormalParam, one_pow, mul_one,
      ← paramSignedSpeed, ← mul_assoc, inv_mul_cancel₀ (paramSignedSpeed_ne_zero S θ u), one_mul]
  have hfun : (fun θ ↦ signedCurvParam S θ s) =
      fun θ ↦ (paramSignedSpeed S θ s)⁻¹ *
        ⟪deriv (unitTangentParam S θ) s, unitNormalParam S θ s⟫_ℝ :=
    funext fun θ ↦ hcurv_eq θ s
  rw [hfun]
  have hv_d : HasDerivAt (fun θ ↦ paramSignedSpeed S θ s)
      (paramSignedSpeed S t s *
        ⟪unitTangentParam S t s,
          arcDeriv S (fun q ↦ curveVel S q t) (paramCurve S t s) t⟫_ℝ) t := by
    refine ((hasDerivAt_norm_deriv_paramCurve_time S t s).const_mul
      (curveParamBeta S)).congr_deriv ?_
    ring_nf; rw [curveParamBeta_sq]; ring
  have hvinv_d := hv_d.inv (paramSignedSpeed_ne_zero S t s)
  have hT_cd : ContDiff ℝ 2 (Function.uncurry (unitTangentParam S)) := contDiff_unitTangentParam S
  have hcomm := deriv_deriv_comm_of_contDiffAt
    ((hT_cd.contDiffAt (x := (t, s))).of_le (by decide))
  change deriv (fun θ ↦ deriv (unitTangentParam S θ) s) t =
    deriv (fun u ↦ deriv (fun θ ↦ unitTangentParam S θ u) t) s at hcomm
  have hTs_cd : ContDiff ℝ 1 (fun θ ↦ deriv (unitTangentParam S θ) s) := by
    have h1 : ContDiff ℝ 1 (fderiv ℝ (Function.uncurry (unitTangentParam S))) :=
      hT_cd.fderiv_right (by decide)
    have h2 : ContDiff ℝ 1 (fun θ ↦
        fderiv ℝ (Function.uncurry (unitTangentParam S)) (θ, s) ((0 : ℝ), (1 : ℝ))) :=
      (h1.comp (contDiff_id.prodMk contDiff_const)).clm_apply contDiff_const
    have heq : (fun θ ↦ deriv (unitTangentParam S θ) s) =
        fun θ ↦ fderiv ℝ (Function.uncurry (unitTangentParam S)) (θ, s) ((0 : ℝ), (1 : ℝ)) := by
      funext θ
      have hd := (hT_cd.differentiable two_ne_zero) (θ, s)
      have hline : HasDerivAt (fun u : ℝ ↦ (θ, u)) ((0 : ℝ), (1 : ℝ)) s :=
        (hasDerivAt_const s θ).prodMk (hasDerivAt_id s)
      exact (hd.hasFDerivAt.comp_hasDerivAt s hline).deriv
    rw [heq]; exact h2
  have hn_d : HasDerivAt (fun θ ↦ unitNormalParam S θ s)
      (-(⟪unitNormalParam S t s,
          arcDeriv S (fun q ↦ curveVel S q t) (paramCurve S t s) t⟫_ℝ •
        unitTangentParam S t s)) t := by
    have hfn : (fun θ ↦ unitNormalParam S θ s) =
        ⇑EuclideanGeometry.rot90CLM ∘ fun θ ↦ unitTangentParam S θ s :=
      funext fun θ ↦ by
        rw [Function.comp_apply, EuclideanGeometry.rot90CLM_apply, unitNormalParam_eq_rot90]
    rw [hfn]
    refine (EuclideanGeometry.rot90CLM.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_unitTangentParam_time S t s)).congr_deriv ?_
    rw [EuclideanGeometry.rot90CLM_apply, EuclideanGeometry.rot90_smul, unitNormalParam_eq_rot90,
      EuclideanGeometry.rot90_rot90, smul_neg]
  have hα_cd : ContDiff ℝ 1
      (fun u ↦ ⟪unitNormalParam S t u,
        arcDeriv S (fun q ↦ curveVel S q t) (paramCurve S t u) t⟫_ℝ) :=
    (((contDiff_unitNormalParam S).comp
      ((contDiff_const (c := t)).prodMk contDiff_id)).of_le (by decide)).inner ℝ
      (contDiff_arcDeriv_curveVel_paramCurve S t)
  have hα_d : HasDerivAt
      (fun u ↦ ⟪unitNormalParam S t u,
        arcDeriv S (fun q ↦ curveVel S q t) (paramCurve S t u) t⟫_ℝ)
      (paramSignedSpeed S t s *
        arcDeriv S (fun q ↦ ⟪unitNormal S q t, arcDeriv S (fun r ↦ curveVel S r t) q t⟫_ℝ)
          (paramCurve S t s) t) s := by
    have hd := (hα_cd.differentiable one_ne_zero s).hasDerivAt
    refine hd.congr_deriv ?_
    have harc := arcDeriv_paramCurve_eq_inv_smul S
      (fun q ↦ ⟪unitNormal S q t, arcDeriv S (fun r ↦ curveVel S r t) q t⟫_ℝ) t s
    rw [smul_eq_mul] at harc
    have hmul := congrArg (paramSignedSpeed S t s * ·) harc
    rw [← mul_assoc, mul_inv_cancel₀ (paramSignedSpeed_ne_zero S t s), one_mul] at hmul
    simp_rw [unitNormal_paramCurve] at hmul
    rw [← hmul]
  have hTs_d : HasDerivAt (fun θ ↦ deriv (unitTangentParam S θ) s)
      (deriv (fun u ↦ deriv (fun θ ↦ unitTangentParam S θ u) t) s) t := by
    rw [← hcomm]; exact (hTs_cd.differentiable one_ne_zero t).hasDerivAt
  refine (hvinv_d.mul (hTs_d.inner ℝ hn_d)).congr_deriv ?_
  have hTθ_fun : (fun u ↦ deriv (fun θ ↦ unitTangentParam S θ u) t) =
      (fun u ↦ ⟪unitNormalParam S t u,
        arcDeriv S (fun q ↦ curveVel S q t) (paramCurve S t u) t⟫_ℝ) •
        unitNormalParam S t :=
    funext fun u ↦ (hasDerivAt_unitTangentParam_time S t u).deriv
  rw [hTθ_fun, (hα_d.smul (hasDerivAt_unitNormalParam S t s)).deriv,
    (hasDerivAt_unitTangentParam S t s).deriv]
  simp only [Pi.inv_apply, inner_add_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_unitNormalParam, one_pow, mul_one,
    inner_unitTangentParam_unitNormalParam, mul_zero, neg_smul, inner_neg_right,
    inner_neg_left, real_inner_comm (unitTangentParam S t s) (unitNormalParam S t s)]
  have hv_ne : curveParamBeta S * ‖deriv (paramCurve S t) s‖ ≠ 0 :=
    paramSignedSpeed_ne_zero S t s
  dsimp only [paramSignedSpeed]
  field_simp [hv_ne, curveParamBeta_ne_zero S,
    norm_ne_zero_iff.mpr (deriv_paramCurve_ne_zero S t s)]
  ring

private lemma hasDerivAt_proj_lift_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : MovingCurveSystem) {t : ℝ} {ϱ : E2} (hϱ : ϱ ∈ curve S t)
    (G : ℝ × ℝ → F) (hG : ContDiff ℝ 1 G) (e1 e2 : F)
    (he1 : deriv (fun θ ↦ G (θ, paramPreimage S ϱ t)) t = e1)
    (he2 : deriv (fun s ↦ G (t, s)) (paramPreimage S ϱ t) = e2) :
    ∃ u_lift : E2 × ℝ → ℝ,
      u_lift (ϱ, t) = paramPreimage S ϱ t ∧
      (∀ᶠ θ : ℝ in 𝓝 t, curveProj S ϱ θ = paramCurve S θ (u_lift (ϱ, θ))) ∧
      HasDerivAt (fun θ ↦ G (θ, u_lift (ϱ, θ)))
        (e1 + (-⟪curveVel S ϱ t, unitTangent S ϱ t⟫_ℝ /
          paramSignedSpeed S t (paramPreimage S ϱ t)) • e2) t := by
  set u₀ := paramPreimage S ϱ t
  obtain ⟨u_lift, hu0, hu_eq, hα⟩ := exists_projParamLift_at_point S hϱ
  refine ⟨u_lift, hu0, hu_eq, ?_⟩
  have hd : DifferentiableAt ℝ G (t, u_lift (ϱ, t)) := by
    rw [hu0]; exact (hG.differentiable one_ne_zero) (t, u₀)
  have hd0 : DifferentiableAt ℝ G (t, u₀) := (hG.differentiable one_ne_zero) (t, u₀)
  have hpair : HasDerivAt (fun θ ↦ (θ, u_lift (ϱ, θ)))
      ((1 : ℝ), -⟪curveVel S ϱ t, unitTangent S ϱ t⟫_ℝ / paramSignedSpeed S t u₀) t :=
    (hasDerivAt_id t).prodMk hα
  have hcomp := hd.hasFDerivAt.comp_hasDerivAt t hpair
  have hfe1 : fderiv ℝ G (t, u₀) ((1 : ℝ), (0 : ℝ)) = e1 := by
    have hline : HasDerivAt (fun θ : ℝ ↦ (θ, u₀)) ((1 : ℝ), (0 : ℝ)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t u₀)
    rw [← (hd0.hasFDerivAt.comp_hasDerivAt t hline).deriv]; exact he1
  have hfe2 : fderiv ℝ G (t, u₀) ((0 : ℝ), (1 : ℝ)) = e2 := by
    have hline : HasDerivAt (fun s : ℝ ↦ (t, s)) ((0 : ℝ), (1 : ℝ)) u₀ :=
      (hasDerivAt_const u₀ t).prodMk (hasDerivAt_id u₀)
    rw [← (hd0.hasFDerivAt.comp_hasDerivAt u₀ hline).deriv]; exact he2
  have hvec : ((1 : ℝ), -⟪curveVel S ϱ t, unitTangent S ϱ t⟫_ℝ / paramSignedSpeed S t u₀) =
      (1 : ℝ) • ((1 : ℝ), (0 : ℝ)) +
        (-⟪curveVel S ϱ t, unitTangent S ϱ t⟫_ℝ /
          paramSignedSpeed S t u₀) • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  refine hcomp.congr_deriv ?_
  rw [show (t, u_lift (ϱ, t)) = (t, u₀) from Prod.ext rfl hu0, hvec, map_add, map_smul, map_smul,
    one_smul, hfe1, hfe2]

/-- Time derivative of curvature along the projected trajectory `θ ↦ κ(π(ϱ, θ), θ)` at `θ = t`
(`kappa.prir`, `tech.tex` line 372). -/
theorem thm_curv_proj_time_deriv (S : MovingCurveSystem) {t : ℝ} {ϱ : E2}
    (hϱ : ϱ ∈ curve S t) :
    HasDerivAt (fun θ ↦ signedCurv S (curveProj S ϱ θ) θ)
      (arcDeriv S (fun q ↦
          ⟪unitNormal S q t, arcDeriv S (fun r ↦ curveVel S r t) q t⟫_ℝ -
            signedCurv S q t * ⟪curveVel S q t, unitTangent S q t⟫_ℝ) ϱ t +
        signedCurv S ϱ t ^ 2 * ⟪curveVel S ϱ t, unitNormal S ϱ t⟫_ℝ) t := by
  set u₀ := paramPreimage S ϱ t
  have hγu₀ : paramCurve S t u₀ = ϱ := paramCurve_paramPreimage hϱ
  have he1 : deriv (fun θ ↦ Function.uncurry (signedCurvParam S) (θ, u₀)) t =
      arcDeriv S (fun q ↦ ⟪unitNormal S q t, arcDeriv S (fun r ↦ curveVel S r t) q t⟫_ℝ) ϱ t -
        signedCurv S ϱ t * ⟪unitTangent S ϱ t, arcDeriv S (fun q ↦ curveVel S q t) ϱ t⟫_ℝ := by
    change deriv (fun θ ↦ signedCurvParam S θ u₀) t = _
    rw [(hasDerivAt_signedCurvParam_time S t u₀).deriv, hγu₀, ← hγu₀,
      signedCurv_paramCurve, unitTangent_paramCurve]
  have he2 : deriv (fun s ↦ Function.uncurry (signedCurvParam S) (t, s)) u₀ =
      paramSignedSpeed S t u₀ * arcDeriv S (fun q ↦ signedCurv S q t) ϱ t := by
    change deriv (signedCurvParam S t) u₀ = _
    have harc := arcDeriv_paramCurve_eq_inv_smul S (fun q ↦ signedCurv S q t) t u₀
    rw [hγu₀, smul_eq_mul] at harc
    have hmul := congrArg (paramSignedSpeed S t u₀ * ·) harc
    rw [← mul_assoc, mul_inv_cancel₀ (paramSignedSpeed_ne_zero S t u₀), one_mul] at hmul
    simp_rw [signedCurv_paramCurve] at hmul
    rw [← hmul]
  obtain ⟨u_lift, _, hu_eq, hcomp⟩ :=
    hasDerivAt_proj_lift_comp S hϱ (Function.uncurry (signedCurvParam S))
      (contDiff_signedCurvParam S) _ _ he1 he2
  have hcurv_ev : (fun θ ↦ signedCurv S (curveProj S ϱ θ) θ) =ᶠ[𝓝 t]
      (fun θ ↦ Function.uncurry (signedCurvParam S) (θ, u_lift (ϱ, θ))) :=
    hu_eq.mono fun θ hθ ↦ by
      change signedCurv S (curveProj S ϱ θ) θ = signedCurvParam S θ (u_lift (ϱ, θ))
      rw [hθ, signedCurv_paramCurve]
  have harc_expand :
      arcDeriv S (fun q ↦
          ⟪unitNormal S q t, arcDeriv S (fun r ↦ curveVel S r t) q t⟫_ℝ -
            signedCurv S q t * ⟪curveVel S q t, unitTangent S q t⟫_ℝ) ϱ t =
      arcDeriv S (fun q ↦ ⟪unitNormal S q t, arcDeriv S (fun r ↦ curveVel S r t) q t⟫_ℝ) ϱ t -
        (arcDeriv S (fun q ↦ signedCurv S q t) ϱ t * ⟪curveVel S ϱ t, unitTangent S ϱ t⟫_ℝ +
          signedCurv S ϱ t *
            (⟪arcDeriv S (fun q ↦ curveVel S q t) ϱ t, unitTangent S ϱ t⟫_ℝ +
              signedCurv S ϱ t * ⟪curveVel S ϱ t, unitNormal S ϱ t⟫_ℝ)) := by
    rw [← hγu₀, arcDeriv_paramCurve_eq_inv_smul, arcDeriv_paramCurve_eq_inv_smul,
      arcDeriv_paramCurve_eq_inv_smul, arcDeriv_paramCurve_eq_inv_smul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul]
    have hcd_n : ContDiff ℝ 1 (fun s ↦ unitNormal S (paramCurve S t s) t) := by
      rw [show (fun s ↦ unitNormal S (paramCurve S t s) t) = unitNormalParam S t from
        funext (unitNormal_paramCurve S t)]
      exact ((contDiff_unitNormalParam S).comp
        ((contDiff_const (c := t)).prodMk contDiff_id)).of_le (by decide)
    have hcd_κ : ContDiff ℝ 1 (fun s ↦ signedCurv S (paramCurve S t s) t) := by
      rw [show (fun s ↦ signedCurv S (paramCurve S t s) t) = signedCurvParam S t from
        funext (signedCurv_paramCurve S t)]
      exact (contDiff_signedCurvParam S).comp ((contDiff_const (c := t)).prodMk contDiff_id)
    have hcd_τ : ContDiff ℝ 2 (fun s ↦ unitTangent S (paramCurve S t s) t) := by
      rw [show (fun s ↦ unitTangent S (paramCurve S t s) t) = unitTangentParam S t from
        funext (unitTangent_paramCurve S t)]
      exact (contDiff_unitTangentParam S).comp ((contDiff_const (c := t)).prodMk contDiff_id)
    have hd1 := ((hcd_n.inner ℝ (contDiff_arcDeriv_curveVel_paramCurve S t)).differentiable
      one_ne_zero u₀).hasDerivAt
    have hdκ := (hcd_κ.differentiable one_ne_zero u₀).hasDerivAt
    have hdV := ((contDiff_curveVel_paramCurve S t).differentiable two_ne_zero u₀).hasDerivAt
    have hdτ := (hcd_τ.differentiable two_ne_zero u₀).hasDerivAt
    have hτ_val : deriv (fun s ↦ unitTangent S (paramCurve S t s) t) u₀ =
        paramSignedSpeed S t u₀ •
          (signedCurv S (paramCurve S t u₀) t • unitNormal S (paramCurve S t u₀) t) := by
      have harc := arcDeriv_paramCurve_eq_inv_smul S (fun q ↦ unitTangent S q t) t u₀
      have hmul := congrArg (paramSignedSpeed S t u₀ • ·) harc
      rw [smul_smul, mul_inv_cancel₀ (paramSignedSpeed_ne_zero S t u₀), one_smul] at hmul
      rw [← hmul, arcDeriv_unitTangent (paramCurve_mem_curve S t u₀)]
    have hfun_eq : (fun u ↦
        ⟪unitNormal S (paramCurve S t u) t,
          arcDeriv S (fun r ↦ curveVel S r t) (paramCurve S t u) t⟫_ℝ -
          signedCurv S (paramCurve S t u) t *
            ⟪curveVel S (paramCurve S t u) t, unitTangent S (paramCurve S t u) t⟫_ℝ) =
        (fun x ↦ ⟪unitNormal S (paramCurve S t x) t,
          arcDeriv S (fun r ↦ curveVel S r t) (paramCurve S t x) t⟫_ℝ) -
          (fun s ↦ signedCurv S (paramCurve S t s) t) *
            (fun s ↦ ⟪curveVel S (paramCurve S t s) t, unitTangent S (paramCurve S t s) t⟫_ℝ) := rfl
    rw [hfun_eq, (hd1.sub (hdκ.mul (hdV.inner ℝ hdτ))).deriv, hτ_val,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_left]
    field_simp [paramSignedSpeed_ne_zero S t u₀]; ring
  refine (hcomp.congr_of_eventuallyEq hcurv_ev).congr_deriv ?_
  rw [show paramPreimage S ϱ t = u₀ from rfl, smul_eq_mul, harc_expand,
    real_inner_comm (arcDeriv S (fun q ↦ curveVel S q t) ϱ t) (unitTangent S ϱ t)]
  field_simp [paramSignedSpeed_ne_zero S t u₀]; ring

/-- Time derivative of `θ ↦ V(π(ϱ, θ), θ)` at `θ = t`. -/
theorem hasDerivAt_curveVel_proj_time (S : MovingCurveSystem) {t : ℝ} {ϱ : E2}
    (hϱ : ϱ ∈ curve S t) :
    HasDerivAt (fun θ ↦ curveVel S (curveProj S ϱ θ) θ)
      (deriv (fun θ ↦ curveVel S (paramCurve S θ (paramPreimage S ϱ t)) θ) t -
        ⟪curveVel S ϱ t, unitTangent S ϱ t⟫_ℝ •
          arcDeriv S (fun q ↦ curveVel S q t) ϱ t) t := by
  set u₀ := paramPreimage S ϱ t
  have hγu₀ : paramCurve S t u₀ = ϱ := paramCurve_paramPreimage hϱ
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
  have he1 : deriv (fun θ ↦ W (θ, u₀)) t =
      deriv (fun θ ↦ curveVel S (paramCurve S θ u₀) θ) t := by
    congr 1; funext θ
    change deriv (fun ξ ↦ paramCurve S ξ u₀) θ = curveVel S (paramCurve S θ u₀) θ
    exact (hasDerivAt_paramCurve_time S θ u₀).deriv
  have he2 : deriv (fun s ↦ W (t, s)) u₀ =
      paramSignedSpeed S t u₀ • arcDeriv S (fun q ↦ curveVel S q t) ϱ t := by
    change deriv (fun s ↦ deriv (fun ξ ↦ paramCurve S ξ s) t) u₀ = _
    have harc := arcDeriv_paramCurve_eq_inv_smul S (fun q ↦ curveVel S q t) t u₀
    rw [hγu₀] at harc
    have hmul := congrArg (paramSignedSpeed S t u₀ • ·) harc
    rw [smul_smul, mul_inv_cancel₀ (paramSignedSpeed_ne_zero S t u₀), one_smul] at hmul
    simp_rw [fun s ↦ (hasDerivAt_paramCurve_time S t s).deriv]
    rw [← hmul]
  obtain ⟨u_lift, _, hu_eq, hcomp⟩ := hasDerivAt_proj_lift_comp S hϱ W hW_cd _ _ he1 he2
  have hvel_ev : (fun θ ↦ curveVel S (curveProj S ϱ θ) θ) =ᶠ[𝓝 t]
      (fun θ ↦ W (θ, u_lift (ϱ, θ))) :=
    hu_eq.mono fun θ hθ ↦ by
      dsimp only [W]; rw [hθ, ← (hasDerivAt_paramCurve_time S θ (u_lift (ϱ, θ))).deriv]
  refine (hcomp.congr_of_eventuallyEq hvel_ev).congr_deriv ?_
  rw [show paramPreimage S ϱ t = u₀ from rfl, smul_smul,
    div_mul_cancel₀ _ (paramSignedSpeed_ne_zero S t u₀), neg_smul, sub_eq_add_neg]

/-- Time derivative of the normal velocity `θ ↦ V_n(π(ϱ, θ), θ)` at `θ = t` (`vn.pror`,
`tech.tex` line 375). -/
theorem thm_velNormal_proj_time_deriv (S : MovingCurveSystem) {t : ℝ} {ϱ : E2}
    (hϱ : ϱ ∈ curve S t) :
    HasDerivAt (fun θ ↦ ⟪curveVel S (curveProj S ϱ θ) θ, unitNormal S (curveProj S ϱ θ) θ⟫_ℝ)
      (⟪deriv (fun θ ↦ curveVel S (paramCurve S θ (paramPreimage S ϱ t)) θ) t,
          unitNormal S ϱ t⟫_ℝ -
        (2 * (⟪unitNormal S ϱ t, arcDeriv S (fun q ↦ curveVel S q t) ϱ t⟫_ℝ -
            signedCurv S ϱ t * ⟪curveVel S ϱ t, unitTangent S ϱ t⟫_ℝ) *
          ⟪curveVel S ϱ t, unitTangent S ϱ t⟫_ℝ +
          signedCurv S ϱ t * ⟪curveVel S ϱ t, unitTangent S ϱ t⟫_ℝ ^ 2)) t := by
  have hV := hasDerivAt_curveVel_proj_time S hϱ
  have hn := hasDerivAt_unitNormal_proj_time_explicit S hϱ
  have hprod := hV.inner ℝ hn
  rw [curveProj_of_mem hϱ] at hprod
  refine hprod.congr_deriv ?_
  simp only [inner_sub_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (unitNormal S ϱ t) (arcDeriv S (fun q ↦ curveVel S q t) ϱ t)]
  ring

end Papers.arxiv_2012_13240
