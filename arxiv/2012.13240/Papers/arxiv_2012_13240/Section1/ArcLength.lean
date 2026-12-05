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

public import Papers.arxiv_2012_13240.Section1.RobotKinematics

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Section 1 Stretch Rate and Inter-Robot Arc-Length Kinematics (`rate.str`, `lengh`, `lengh.acc`)

This module completes the formalization of Section 1 (`sec1`) of Matveev and Magerkin
(`arXiv:2012.13240v1`), lines 250--260, 361--382, and 673--845 of
`tech.tex`.

## Main declarations

* `thm_stretchRate`: stretch-rate formula `ς(ϱ, t) = ⟪τ(ϱ, t), V'_ϱ(ϱ, t)⟫` (`\eqref{rate.str}`,
  `tech.tex` line 378).
* `thm_curv_proj_time_deriv_angularVel`, `thm_velNormal_proj_time_deriv_accel`,
  `thm_curve_kinematics`: bundled moving-curve kinematics combining `\eqref{proj}`,
  `\eqref{dot.ln1}`, `\eqref{kappa.prir}`, `\eqref{vn.pror}`, and `\eqref{rate.str}`
  (`tech.tex` lines 361--382).
* `robotProjParamSpeed`, `robotProjParamLift`: global `C¹` parameter lift `u_i(t)` on an open
  interval `Δ` satisfying `ϱ_i(t) = Φ(u_i(t), t)`.
* `arcLengthBetweenLifts`, `robotArcLength`, `curveLineIntegral`: signed arc length
  `L_t[ϱ_i(t) → ϱ_j(t)]` and curvilinear integral `\oint_{ϱ_i(t)}^{ϱ_j(t)} g(ϱ) ds` along
  counterclockwise `Γ(t)`.
* `thm_arcLength_deriv`: first time derivative `\frac{d}{dt} L_t[ϱ_i(t) → ϱ_j(t)]`
  (`\eqref{lengh}`, `tech.tex` line 678).
* `arcLengthLambda`, `hasDerivAt_projTangentialSpeed`, `thm_arcLength_second_deriv`,
  `thm_arcLength_kinematics`: second time derivative `\frac{d^2}{dt^2} L_t[ϱ_i(t) → ϱ_j(t)]`
  (`\eqref{lengh.acc}` and `\eqref{def.lambda}`, `tech.tex` lines 680--688).
* `breathingCircle_twoRobots_witness`: non-degenerate two-robot witness in the operational zone
  of the breathing circle verifying joint satisfaction of all Section 1 hypotheses.

## Source correspondence

* `tech.tex` (`sec1`, lines 250--260, 361--382, 673--845):
  `\eqref{def.rstretch}`, `\eqref{proj}`, `\eqref{dot.ln1}`, `\eqref{kappa.prir}`,
  `\eqref{vn.pror}`, `\eqref{rate.str}`, `\eqref{lengh}`, `\eqref{lengh.acc}`,
  `\eqref{def.lambda}`, `\eqref{der.dhdhf}`, and `\eqref{fgf.dd}`.
-/

public section

namespace Papers.arxiv_2012_13240

open Filter MeasureTheory Metric Set Topology
open scoped Real InnerProductSpace EuclideanSpace Interval

/-! ### Stretch Rate Formula (`rate.str`) -/

/-- Stretch rate `ς(ϱ, t) = ⟪τ(ϱ, t), V'_ϱ(ϱ, t)⟫` (`\eqref{rate.str}`, `tech.tex` line 378). -/
theorem thm_stretchRate (S : MovingCurveSystem) {t : ℝ} {ϱ : E2} (hϱ : ϱ ∈ curve S t) :
    stretchRate S ϱ t =
      ⟪unitTangent S ϱ t, arcDeriv S (fun q ↦ curveVel S q t) ϱ t⟫_ℝ := by
  rw [stretchRate_def]
  have hlim := hasDerivAt_stretch_quotient S hϱ
  have h_eq : (fun p : ℝ × ℝ ↦
      (arcLengthOnParam S p.1 (paramPreimage S ϱ t)
          (arcParamOfLength S t (paramPreimage S ϱ t) p.2) - p.2) / ((p.1 - t) * p.2)) =
      fun p : ℝ × ℝ ↦
        ((curveParamBeta S * ∫ s in (paramPreimage S ϱ t)..
            (localArcParamOfLength S t (paramPreimage S ϱ t) p.2),
          ‖deriv (paramCurve S p.1) s‖) - p.2) / ((p.1 - t) * p.2) := by
    funext p
    rw [arcLengthOnParam_def]
    have hu_eq : arcParamOfLength S t (paramPreimage S ϱ t) p.2 =
        localArcParamOfLength S t (paramPreimage S ϱ t) p.2 := by
      calc arcParamOfLength S t (paramPreimage S ϱ t) p.2
          = arcParamOfLength S t (paramPreimage S ϱ t)
              (arcLengthOnParam S t (paramPreimage S ϱ t)
                (localArcParamOfLength S t (paramPreimage S ϱ t) p.2)) := by
            rw [arcLengthOnParam_localArcParamOfLength]
        _ = localArcParamOfLength S t (paramPreimage S ϱ t) p.2 :=
            arcParamOfLength_arcLengthOnParam S t _ _
    rw [hu_eq]
  dsimp only
  rw [h_eq]
  exact @Filter.Tendsto.limUnder_eq _ _ _ _ _ _ (neBot_stretchRate_filter t) _ hlim

/-- Curvature time derivative along the projected trajectory written via `angularVel`
(`\eqref{kappa.prir}`, `tech.tex` line 372). -/
theorem thm_curv_proj_time_deriv_angularVel (S : MovingCurveSystem) {t : ℝ} {ϱ : E2}
    (hϱ : ϱ ∈ curve S t) :
    HasDerivAt (fun θ ↦ signedCurv S (curveProj S ϱ θ) θ)
      (arcDeriv S (fun q ↦ angularVel S q t) ϱ t +
        signedCurv S ϱ t ^ 2 * ⟪curveVel S ϱ t, unitNormal S ϱ t⟫_ℝ) t := by
  have hd := thm_curv_proj_time_deriv S hϱ
  have harc : arcDeriv S (fun q ↦
      ⟪unitNormal S q t, arcDeriv S (fun r ↦ curveVel S r t) q t⟫_ℝ -
        signedCurv S q t * ⟪curveVel S q t, unitTangent S q t⟫_ℝ) ϱ t =
      arcDeriv S (fun q ↦ angularVel S q t) ϱ t := by
    rw [← paramCurve_paramPreimage hϱ, arcDeriv_paramCurve_eq_inv_smul,
      arcDeriv_paramCurve_eq_inv_smul]
    congr 2; funext u
    exact (angularVel_eq_inner_arcDeriv S (paramCurve_mem_curve S t u)).symm
  rwa [harc] at hd

/-- Normal velocity time derivative along the projected trajectory written via `curveAccel` and
`angularVel` (`\eqref{vn.pror}`, `tech.tex` line 375). -/
theorem thm_velNormal_proj_time_deriv_accel (S : MovingCurveSystem) {t : ℝ} {ϱ : E2}
    (hϱ : ϱ ∈ curve S t) :
    HasDerivAt (fun θ ↦ ⟪curveVel S (curveProj S ϱ θ) θ, unitNormal S (curveProj S ϱ θ) θ⟫_ℝ)
      (⟪curveAccel S ϱ t, unitNormal S ϱ t⟫_ℝ -
        (2 * angularVel S ϱ t * ⟪curveVel S ϱ t, unitTangent S ϱ t⟫_ℝ +
          signedCurv S ϱ t * ⟪curveVel S ϱ t, unitTangent S ϱ t⟫_ℝ ^ 2)) t := by
  have hd := hasDerivAt_velNormal_proj_time S hϱ
  have hfn : (fun θ ↦ curveVel S (paramCurve S θ (paramPreimage S ϱ t)) θ) =
      fun θ ↦ deriv (fun u ↦ S.Phi (refPreimage S ϱ t) u) θ := funext fun θ ↦ by
    rw [curveVel_def, refPreimage_paramCurve, gammaRef_paramPreimage hϱ]
  rwa [hfn, ← curveAccel_def] at hd

/-- Bundled moving-curve kinematics theorem (`\eqref{proj}`, `\eqref{dot.ln1}`,
`\eqref{kappa.prir}`, `\eqref{vn.pror}`, and `\eqref{rate.str}`, `tech.tex` lines 361--382), valid
for every `MovingCurveSystem` (even without assuming the global derivative bounds
`SatisfiesDerivativeBounds`). -/
theorem thm_curve_kinematics (S : MovingCurveSystem) {t : ℝ} {ϱ : E2} (hϱ : ϱ ∈ curve S t) :
    HasDerivAt (fun θ ↦ curveProj S ϱ θ)
      (⟪curveVel S ϱ t, unitNormal S ϱ t⟫_ℝ • unitNormal S ϱ t) t ∧
    HasDerivAt (fun θ ↦ ‖arcDeriv S (fun q ↦ curveProj S q θ) ϱ t‖)
      (-(signedCurv S ϱ t * ⟪curveVel S ϱ t, unitNormal S ϱ t⟫_ℝ)) t ∧
    HasDerivAt (fun θ ↦ signedCurv S (curveProj S ϱ θ) θ)
      (arcDeriv S (fun q ↦ angularVel S q t) ϱ t +
        signedCurv S ϱ t ^ 2 * ⟪curveVel S ϱ t, unitNormal S ϱ t⟫_ℝ) t ∧
    HasDerivAt (fun θ ↦ ⟪curveVel S (curveProj S ϱ θ) θ, unitNormal S (curveProj S ϱ θ) θ⟫_ℝ)
      (⟪curveAccel S ϱ t, unitNormal S ϱ t⟫_ℝ -
        (2 * angularVel S ϱ t * ⟪curveVel S ϱ t, unitTangent S ϱ t⟫_ℝ +
          signedCurv S ϱ t * ⟪curveVel S ϱ t, unitTangent S ϱ t⟫_ℝ ^ 2)) t ∧
    stretchRate S ϱ t =
      ⟪unitTangent S ϱ t, arcDeriv S (fun q ↦ curveVel S q t) ϱ t⟫_ℝ ∧
    angularVel S ϱ t =
      ⟪unitNormal S ϱ t, arcDeriv S (fun q ↦ curveVel S q t) ϱ t⟫_ℝ -
        signedCurv S ϱ t * ⟪curveVel S ϱ t, unitTangent S ϱ t⟫_ℝ :=
  ⟨thm_proj_time_deriv S hϱ, thm_proj_arc_stretch S hϱ,
   thm_curv_proj_time_deriv_angularVel S hϱ, thm_velNormal_proj_time_deriv_accel S hϱ,
   thm_stretchRate S hϱ, angularVel_eq_inner_arcDeriv S hϱ⟩

/-! ### Regularity Helpers Along `paramCurve` -/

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

private lemma curveVelOnParam_eq (S : MovingCurveSystem) (s t : ℝ) :
    curveVelOnParam S s t = deriv (fun θ ↦ paramCurve S θ s) t := by
  rw [← curveVel_paramCurve, curveVel_def, refPreimage_paramCurve]
  congr 1; funext θ; exact (paramCurve_def S θ s).symm

private lemma contDiff_curveVelOnParam (S : MovingCurveSystem) :
    ContDiff ℝ 2 (Function.uncurry (curveVelOnParam S)) := by
  have h1 : ContDiff ℝ 2 (fderiv ℝ (Function.uncurry (paramCurve S))) :=
    (contDiff_paramCurve S).fderiv_right (by decide)
  have h2 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦
      fderiv ℝ (Function.uncurry (paramCurve S)) (p.2, p.1) ((1 : ℝ), (0 : ℝ))) :=
    (h1.comp (contDiff_snd.prodMk contDiff_fst)).clm_apply contDiff_const
  have heq : Function.uncurry (curveVelOnParam S) = fun p : ℝ × ℝ ↦
      fderiv ℝ (Function.uncurry (paramCurve S)) (p.2, p.1) ((1 : ℝ), (0 : ℝ)) := by
    funext p
    rw [Function.uncurry_apply_pair, curveVelOnParam_eq]
    have hd := ((contDiff_paramCurve S).differentiable (by decide)) (p.2, p.1)
    have hline : HasDerivAt (fun θ : ℝ ↦ (θ, p.1)) ((1 : ℝ), (0 : ℝ)) p.2 :=
      (hasDerivAt_id p.2).prodMk (hasDerivAt_const p.2 p.1)
    exact (hd.hasFDerivAt.comp_hasDerivAt p.2 hline).deriv
  rw [heq]; exact h2

private lemma contDiff_curveVel_paramCurve (S : MovingCurveSystem) (t : ℝ) :
    ContDiff ℝ 2 (fun s ↦ curveVel S (paramCurve S t s) t) := by
  have heq : (fun s ↦ curveVel S (paramCurve S t s) t) =
      fun s ↦ curveVelOnParam S s t := funext (curveVel_paramCurve S t)
  rw [heq]
  exact (contDiff_curveVelOnParam S).comp (contDiff_id.prodMk contDiff_const)

/-! ### Global `C¹` Parameter Lift and Signed Arc Length Between Two Robots -/

/-- Parameter speed `\dot{u}_i(t) = (\st_i(t) - V_τ[ϱ_i(t), t]) / v_s(ϱ_i(t), t)` of a smooth
lifting `ϱ_i(t) = Φ(u_i(t), t)`. -/
noncomputable def robotProjParamSpeed (S : MovingCurveSystem) (r : ℝ → E2) (t : ℝ) : ℝ :=
  (projTangentialSpeed S r t -
    ⟪curveVel S (robotProj S r t) t, unitTangent S (robotProj S r t) t⟫_ℝ) /
    paramSignedSpeed S t (paramPreimage S (robotProj S r t) t)

private lemma paramSignedSpeed_periodic (S : MovingCurveSystem) (t : ℝ) :
    Function.Periodic (paramSignedSpeed S t) S.P := fun s ↦ by
  have h1 : deriv (paramCurve S t) (s + S.P) = deriv (paramCurve S t) s := by
    have hfn : (fun x ↦ paramCurve S t (x + S.P)) = paramCurve S t :=
      funext (periodic_paramCurve S t)
    rw [← deriv_comp_add_const (paramCurve S t) S.P s, hfn]
  have h2 := deriv_paramCurve_eq_smul_unitTangentParam S t (s + S.P)
  have h3 := deriv_paramCurve_eq_smul_unitTangentParam S t s
  rw [h1, unitTangentParam_periodic S t s] at h2
  have h4 : (paramSignedSpeed S t (s + S.P) - paramSignedSpeed S t s) •
      unitTangentParam S t s = 0 := by
    rw [sub_smul, sub_eq_zero]; exact h2.symm.trans h3
  rcases smul_eq_zero.mp h4 with hs | hτ
  · exact sub_eq_zero.mp hs
  · have hn := norm_unitTangentParam S t s
    rw [hτ, norm_zero] at hn
    exact False.elim (zero_ne_one hn)

private lemma paramCurve_eq_iff (S : MovingCurveSystem) (t a b : ℝ) :
    paramCurve S t a = paramCurve S t b ↔ ∃ k : ℤ, a = b + (k : ℝ) * S.P := by
  constructor
  · intro hab
    set ka : ℤ := ⌊a / S.P⌋
    set kb : ℤ := ⌊b / S.P⌋
    set a' : ℝ := a - (ka : ℝ) * S.P
    set b' : ℝ := b - (kb : ℝ) * S.P
    have ha'_mem : a' ∈ Set.Ico 0 S.P :=
      ⟨sub_nonneg.mpr ((le_div_iff₀ S.hP).mp (Int.floor_le (a / S.P))),
       by have := (div_lt_iff₀ S.hP).mp (Int.lt_floor_add_one (a / S.P)); linarith⟩
    have hb'_mem : b' ∈ Set.Ico 0 S.P :=
      ⟨sub_nonneg.mpr ((le_div_iff₀ S.hP).mp (Int.floor_le (b / S.P))),
       by have := (div_lt_iff₀ S.hP).mp (Int.lt_floor_add_one (b / S.P)); linarith⟩
    have ha'_eq : paramCurve S t a' = paramCurve S t a := by
      simpa [a', sub_eq_add_neg, zsmul_eq_mul] using
        (periodic_paramCurve S t).sub_zsmul_eq (x := a) ka
    have hb'_eq : paramCurve S t b' = paramCurve S t b := by
      simpa [b', sub_eq_add_neg, zsmul_eq_mul] using
        (periodic_paramCurve S t).sub_zsmul_eq (x := b) kb
    have heq := injOn_paramCurve S t ha'_mem hb'_mem (ha'_eq.trans (hab.trans hb'_eq.symm))
    refine ⟨ka - kb, ?_⟩
    push_cast
    dsimp only [a', b'] at heq
    linarith
  · rintro ⟨k, rfl⟩
    exact (periodic_paramCurve S t).int_mul k b

private lemma paramSignedSpeed_paramPreimage_eq (S : MovingCurveSystem) {t s : ℝ} :
    paramSignedSpeed S t (paramPreimage S (paramCurve S t s) t) = paramSignedSpeed S t s := by
  obtain ⟨k, hk⟩ := (paramCurve_eq_iff S t (paramPreimage S (paramCurve S t s) t) s).mp
    (paramCurve_paramPreimage (paramCurve_mem_curve S t s))
  rw [hk]
  exact (paramSignedSpeed_periodic S t).int_mul k s

private lemma paramSignedSpeed_eq_mul_norm (S : MovingCurveSystem) (t s : ℝ) :
    paramSignedSpeed S t s = curveParamBeta S * ‖deriv (paramCurve S t) s‖ := by
  have h := deriv_paramCurve_eq_smul_unitTangentParam S t s
  rw [unitTangentParam_def, EuclideanGeometry.planarUnitTangent_def, smul_smul, smul_smul] at h
  have hn : ‖deriv (paramCurve S t) s‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (deriv_paramCurve_ne_zero S t s)
  have hsc : paramSignedSpeed S t s * curveParamBeta S * ‖deriv (paramCurve S t) s‖⁻¹ = 1 := by
    have heq : (paramSignedSpeed S t s * curveParamBeta S *
        ‖deriv (paramCurve S t) s‖⁻¹ - 1) • deriv (paramCurve S t) s = 0 := by
      rw [sub_smul, one_smul]; exact sub_eq_zero.mpr h.symm
    rcases smul_eq_zero.mp heq with h' | h'
    · exact sub_eq_zero.mp h'
    · exact False.elim (deriv_paramCurve_ne_zero S t s h')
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

private lemma partial_time_paramCurve_uncurry (S : MovingCurveSystem) (t s : ℝ) :
    fderiv ℝ (Function.uncurry (paramCurve S)) (t, s) ((1 : ℝ), (0 : ℝ)) =
      curveVel S (paramCurve S t s) t := by
  have hd0 : DifferentiableAt ℝ (Function.uncurry (paramCurve S)) (t, s) :=
    ((contDiff_paramCurve S).differentiable (by decide)) (t, s)
  have hline : HasDerivAt (fun θ : ℝ ↦ (θ, s)) ((1 : ℝ), (0 : ℝ)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t s)
  rw [← (hd0.hasFDerivAt.comp_hasDerivAt t hline).deriv]
  exact (curveVelOnParam_eq S s t).symm.trans (curveVel_paramCurve S t s).symm

private lemma partial_space_paramCurve_uncurry (S : MovingCurveSystem) (t s : ℝ) :
    fderiv ℝ (Function.uncurry (paramCurve S)) (t, s) ((0 : ℝ), (1 : ℝ)) =
      paramSignedSpeed S t s • unitTangent S (paramCurve S t s) t := by
  have hd0 : DifferentiableAt ℝ (Function.uncurry (paramCurve S)) (t, s) :=
    ((contDiff_paramCurve S).differentiable (by decide)) (t, s)
  have hline : HasDerivAt (fun u : ℝ ↦ (t, u)) ((0 : ℝ), (1 : ℝ)) s :=
    (hasDerivAt_const s t).prodMk (hasDerivAt_id s)
  rw [← (hd0.hasFDerivAt.comp_hasDerivAt s hline).deriv]
  change deriv (paramCurve S t) s = _
  rw [deriv_paramCurve_eq_smul_unitTangentParam, unitTangent_paramCurve]

private lemma hasDerivAt_twoVar_chain_real
    (F : ℝ × ℝ → ℝ) {t u₀ u' : ℝ} (hF : DifferentiableAt ℝ F (t, u₀))
    {u : ℝ → ℝ} (hu0 : u t = u₀) (hu : HasDerivAt u u' t) :
    HasDerivAt (fun θ ↦ F (θ, u θ))
      (fderiv ℝ F (t, u₀) ((1 : ℝ), (0 : ℝ)) + u' * fderiv ℝ F (t, u₀) ((0 : ℝ), (1 : ℝ))) t := by
  have hd : DifferentiableAt ℝ F (t, u t) := by rw [hu0]; exact hF
  have hpair : HasDerivAt (fun θ : ℝ ↦ (θ, u θ)) ((1 : ℝ), u') t := (hasDerivAt_id t).prodMk hu
  have hc := hd.hasFDerivAt.comp_hasDerivAt t hpair
  have hvec : ((1 : ℝ), u') = (1 : ℝ) • ((1 : ℝ), (0 : ℝ)) + u' • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  refine hc.congr_deriv ?_
  rw [hu0, hvec, map_add, map_smul, map_smul, one_smul, smul_eq_mul]

private lemma hasDerivAt_of_local_lift {S : MovingCurveSystem} {r : ℝ → E2}
    {t : ℝ} {u : ℝ → ℝ} (hu_cd : ContDiffAt ℝ 1 u t)
    (hu_ev : ∀ᶠ θ : ℝ in 𝓝 t, robotProj S r θ = paramCurve S θ (u θ)) :
    HasDerivAt u (robotProjParamSpeed S r t) t := by
  set ϱ := robotProj S r t
  have hγu : paramCurve S t (u t) = ϱ := hu_ev.self_of_nhds.symm
  have hu_diff : DifferentiableAt ℝ u t := hu_cd.differentiableAt one_ne_zero
  have hd0 : DifferentiableAt ℝ (Function.uncurry (paramCurve S)) (t, u t) :=
    ((contDiff_paramCurve S).differentiable (by decide)) (t, u t)
  have hpair_d : HasDerivAt (fun θ : ℝ ↦ (θ, u θ)) ((1 : ℝ), deriv u t) t :=
    (hasDerivAt_id t).prodMk hu_diff.hasDerivAt
  have hvec : ((1 : ℝ), deriv u t) =
      (1 : ℝ) • ((1 : ℝ), (0 : ℝ)) + deriv u t • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  have hproj_deriv : deriv (robotProj S r) t =
      curveVel S ϱ t + (deriv u t * paramSignedSpeed S t (u t)) • unitTangent S ϱ t := by
    have hc := hd0.hasFDerivAt.comp_hasDerivAt t hpair_d
    have hcd := (hc.congr_of_eventuallyEq hu_ev).deriv
    rw [hvec, map_add, map_smul, map_smul, one_smul, partial_time_paramCurve_uncurry,
      partial_space_paramCurve_uncurry, hγu, smul_smul] at hcd
    exact hcd
  have hinner := congrArg (fun w ↦ ⟪w, unitTangent S ϱ t⟫_ℝ) hproj_deriv
  simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_unitTangent,
    one_pow, mul_one] at hinner
  have hspd_eq : paramSignedSpeed S t (u t) = paramSignedSpeed S t (paramPreimage S ϱ t) := by
    rw [← hγu, paramSignedSpeed_paramPreimage_eq]
  have hu_deriv : deriv u t = robotProjParamSpeed S r t := by
    rw [robotProjParamSpeed, eq_div_iff (paramSignedSpeed_ne_zero S t (paramPreimage S ϱ t)),
      projTangentialSpeed_def, ← hspd_eq]
    linarith
  exact hu_deriv ▸ hu_diff.hasDerivAt

private lemma exists_local_C1_lift {S : MovingCurveSystem} {dMin dMax : ℝ}
    (hF : AssFocal S dMin dMax) {Δ : Set ℝ} (hΔ : IsOpen Δ) {r : ℝ → E2}
    (hr : IsPlanarRobot Δ r) (hop : ∀ t ∈ Δ, (r t, t) ∈ OpZone S dMin dMax)
    {t : ℝ} (ht : t ∈ Δ) :
    ∃ u_i : ℝ → ℝ,
      u_i t = paramPreimage S (robotProj S r t) t ∧
      ContDiffAt ℝ 1 u_i t ∧
      (∀ᶠ θ : ℝ in 𝓝 t, robotProj S r θ = paramCurve S θ (u_i θ)) ∧
      HasDerivAt u_i (robotProjParamSpeed S r t) t := by
  set ϱ := robotProj S r t
  set u₀ := paramPreimage S ϱ t
  have hγu₀ : paramCurve S t u₀ = ϱ := paramCurve_paramPreimage (robotProj_mem_curve S r t)
  obtain ⟨u_lift, hu0, hu_cd, hu_eq⟩ := exists_contDiffAt_projParamLift S t u₀
  rw [hγu₀] at hu0 hu_cd hu_eq
  have hproj_cd1 : ContDiffAt ℝ 1 (robotProj S r) t :=
    ((isW21Loc_robotProj hF hΔ hr hop).contDiffOn_one hΔ).contDiffAt (hΔ.mem_nhds ht)
  let u_i : ℝ → ℝ := fun θ ↦ u_lift (robotProj S r θ, θ)
  have hu_cd1 : ContDiffAt ℝ 1 u_lift (ϱ, t) := hu_cd.of_le (by norm_num)
  have hpair_cd : ContDiffAt ℝ 1 (fun θ : ℝ ↦ (robotProj S r θ, θ)) t :=
    hproj_cd1.prodMk contDiffAt_id
  have hu_i_cd : ContDiffAt ℝ 1 u_i t := ContDiffAt.comp t hu_cd1 hpair_cd
  have hu_i_ev : ∀ᶠ θ : ℝ in 𝓝 t, robotProj S r θ = paramCurve S θ (u_i θ) := by
    have htend : Tendsto (fun θ : ℝ ↦ (robotProj S r θ, θ)) (𝓝 t) (𝓝 (ϱ, t)) :=
      (hproj_cd1.continuousAt.prodMk continuousAt_id).tendsto
    filter_upwards [htend.eventually hu_eq] with θ hθ
    rwa [curveProj_of_mem (robotProj_mem_curve S r θ)] at hθ
  exact ⟨u_i, hu0, hu_i_cd, hu_i_ev, hasDerivAt_of_local_lift hu_i_cd hu_i_ev⟩

/-- Continuity of `robotProjParamSpeed S r` on `Δ`. -/
theorem continuousOn_robotProjParamSpeed {S : MovingCurveSystem} {dMin dMax : ℝ}
    (hF : AssFocal S dMin dMax) {Δ : Set ℝ} (hΔ : IsOpen Δ) {r : ℝ → E2}
    (hr : IsPlanarRobot Δ r) (hop : ∀ t ∈ Δ, (r t, t) ∈ OpZone S dMin dMax) :
    ContinuousOn (robotProjParamSpeed S r) Δ := by
  intro t ht
  obtain ⟨u_i, _, hu_i_cd, hu_i_ev, _⟩ := exists_local_C1_lift hF hΔ hr hop ht
  have hu_cont : ContinuousAt u_i t := hu_i_cd.continuousAt
  have hd_cont : ContinuousAt (deriv (robotProj S r)) t :=
    ((isW21Loc_robotProj hF hΔ hr hop).continuousOn_deriv hΔ).continuousAt (hΔ.mem_nhds ht)
  let g : ℝ → ℝ := fun θ ↦
    (⟪deriv (robotProj S r) θ, unitTangentParam S θ (u_i θ)⟫_ℝ -
      ⟪curveVelOnParam S (u_i θ) θ, unitTangentParam S θ (u_i θ)⟫_ℝ) /
      paramSignedSpeed S θ (u_i θ)
  have hev : robotProjParamSpeed S r =ᶠ[𝓝 t] g := by
    filter_upwards [hu_i_ev] with θ hθ
    dsimp only [robotProjParamSpeed, g]
    rw [projTangentialSpeed_def, hθ, unitTangent_paramCurve, curveVel_paramCurve,
      paramSignedSpeed_paramPreimage_eq]
  have hτ_cont : ContinuousAt (fun θ ↦ unitTangentParam S θ (u_i θ)) t :=
    (contDiff_unitTangentParam S).continuous.continuousAt.comp
      (continuousAt_id.prodMk hu_cont)
  have hV_cont : ContinuousAt (fun θ ↦ curveVelOnParam S (u_i θ) θ) t :=
    (contDiff_curveVelOnParam S).continuous.continuousAt.comp
      (hu_cont.prodMk continuousAt_id)
  have hder_at : ContinuousAt (fun θ ↦ deriv (paramCurve S θ) (u_i θ)) t :=
    (contDiff_deriv_paramCurve_uncurry S).continuous.continuousAt.comp
      (continuousAt_id.prodMk hu_cont)
  have hspd_eq : (fun θ ↦ paramSignedSpeed S θ (u_i θ)) =
      fun θ ↦ curveParamBeta S * ‖deriv (paramCurve S θ) (u_i θ)‖ :=
    funext fun θ ↦ paramSignedSpeed_eq_mul_norm S θ (u_i θ)
  have hspd_cont : ContinuousAt (fun θ ↦ paramSignedSpeed S θ (u_i θ)) t := by
    rw [hspd_eq]
    exact continuousAt_const.mul hder_at.norm
  have hg_cont : ContinuousAt g t :=
    ((hd_cont.inner hτ_cont).sub (hV_cont.inner hτ_cont)).div hspd_cont
      (paramSignedSpeed_ne_zero S t (u_i t))
  exact (hg_cont.congr hev.symm).continuousWithinAt

/-- Global `C¹` parameter lift `u_i(t)` on an open interval `Δ` initialized at `t₀ ∈ Δ`. -/
noncomputable def robotProjParamLift (S : MovingCurveSystem) (r : ℝ → E2) (t₀ t : ℝ) : ℝ :=
  paramPreimage S (robotProj S r t₀) t₀ + ∫ θ in t₀..t, robotProjParamSpeed S r θ

theorem robotProjParamLift_self (S : MovingCurveSystem) (r : ℝ → E2) (t₀ : ℝ) :
    robotProjParamLift S r t₀ t₀ = paramPreimage S (robotProj S r t₀) t₀ := by
  simp [robotProjParamLift]

/-- Derivative of the global parameter lift `robotProjParamLift S r t₀` on an open interval `Δ`. -/
theorem hasDerivAt_robotProjParamLift {S : MovingCurveSystem} {dMin dMax : ℝ}
    (hF : AssFocal S dMin dMax) {Δ : Set ℝ} (hΔ : IsOpen Δ) (hΔc : Δ.OrdConnected)
    {r : ℝ → E2} (hr : IsPlanarRobot Δ r) (hop : ∀ t ∈ Δ, (r t, t) ∈ OpZone S dMin dMax)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ Δ) (ht : t ∈ Δ) :
    HasDerivAt (robotProjParamLift S r t₀) (robotProjParamSpeed S r t) t := by
  have hc := continuousOn_robotProjParamSpeed hF hΔ hr hop
  have hint : IntervalIntegrable (robotProjParamSpeed S r) volume t₀ t :=
    (hc.mono (hΔc.uIcc_subset ht₀ ht)).intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter (robotProjParamSpeed S r) (𝓝 t) volume :=
    hc.stronglyMeasurableAtFilter hΔ t ht
  have hd := intervalIntegral.integral_hasDerivAt_right hint hmeas
    (hc.continuousAt (hΔ.mem_nhds ht))
  exact hd.const_add (paramPreimage S (robotProj S r t₀) t₀)

/-- Global lifting property `Φ(u_i(t), t) = ϱ_i(t)` for all `t ∈ Δ` on an open interval `Δ`. -/
theorem paramCurve_robotProjParamLift {S : MovingCurveSystem} {dMin dMax : ℝ}
    (hF : AssFocal S dMin dMax) {Δ : Set ℝ} (hΔ : IsOpen Δ) (hΔc : Δ.OrdConnected)
    {r : ℝ → E2} (hr : IsPlanarRobot Δ r) (hop : ∀ t ∈ Δ, (r t, t) ∈ OpZone S dMin dMax)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ Δ) (ht : t ∈ Δ) :
    paramCurve S t (robotProjParamLift S r t₀ t) = robotProj S r t := by
  let u := robotProjParamLift S r t₀
  let U : Set ℝ := {s ∈ Δ | paramCurve S s (u s) = robotProj S r s}
  let V : Set ℝ := {s ∈ Δ | paramCurve S s (u s) ≠ robotProj S r s}
  have hu_cont : ContinuousOn u Δ := fun s hs ↦
    (hasDerivAt_robotProjParamLift hF hΔ hΔc hr hop ht₀ hs).continuousAt.continuousWithinAt
  have hdiff_cont : ContinuousOn (fun s ↦ paramCurve S s (u s) - robotProj S r s) Δ :=
    ((contDiff_paramCurve S).continuous.comp_continuousOn
      (continuousOn_id.prodMk hu_cont)).sub (isW21Loc_robotProj hF hΔ hr hop).continuousOn
  have hV_open : IsOpen V := by
    have heq : V = Δ ∩ (fun s ↦ paramCurve S s (u s) - robotProj S r s) ⁻¹' ({(0 : E2)}ᶜ) := by
      ext s; simp [V, sub_eq_zero]
    rw [heq]
    exact hdiff_cont.isOpen_inter_preimage hΔ isOpen_compl_singleton
  have hU_open : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro s ⟨hsΔ, hsE⟩
    have heq0 : paramCurve S s (u s) =
        paramCurve S s (paramPreimage S (robotProj S r s) s) :=
      hsE.trans (paramCurve_paramPreimage (robotProj_mem_curve S r s)).symm
    obtain ⟨k, hk⟩ := (paramCurve_eq_iff S s (u s) _).mp heq0
    obtain ⟨v, hv_s, hv_cd, hv_ev, _⟩ := exists_local_C1_lift hF hΔ hr hop hsΔ
    have h_ev : ∀ᶠ ξ : ℝ in 𝓝 s,
        ξ ∈ Δ ∧ ContDiffAt ℝ 1 v ξ ∧
          (∀ᶠ ζ : ℝ in 𝓝 ξ, robotProj S r ζ = paramCurve S ζ (v ζ)) :=
      Filter.eventually_and.mpr ⟨hΔ.mem_nhds hsΔ, Filter.eventually_and.mpr
        ⟨hv_cd.eventually (by decide), eventually_eventually_nhds.mpr hv_ev⟩⟩
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp h_ev
    have hderiv0 : (Metric.ball s δ).EqOn (deriv (fun ζ ↦ u ζ - v ζ)) 0 := by
      intro ξ hξ
      obtain ⟨hξΔ, hξ_cd, hξ_ev⟩ := hδ hξ
      have hdu := hasDerivAt_robotProjParamLift hF hΔ hΔc hr hop ht₀ hξΔ
      have hdv := hasDerivAt_of_local_lift hξ_cd hξ_ev
      exact (hdu.sub hdv).deriv.trans (sub_self _)
    have hd_on : DifferentiableOn ℝ (fun ξ ↦ u ξ - v ξ) (Metric.ball s δ) := fun ξ hξ ↦
      let ⟨hξΔ, hξ_cd, hξ_ev⟩ := hδ hξ
      ((hasDerivAt_robotProjParamLift hF hΔ hΔc hr hop ht₀ hξΔ).sub
        (hasDerivAt_of_local_lift hξ_cd hξ_ev)).differentiableAt.differentiableWithinAt
    refine Filter.mem_of_superset (Metric.ball_mem_nhds s hδ_pos) fun ξ hξ ↦ ?_
    have hconst := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball s δ).isPreconnected
      hd_on hderiv0 hξ (Metric.mem_ball_self hδ_pos)
    have hu_eq : u ξ = v ξ + (k : ℝ) * S.P := by linarith [hk, hv_s, hconst]
    have hv_pt : robotProj S r ξ = paramCurve S ξ (v ξ) := (hδ hξ).2.2.self_of_nhds
    exact ⟨(hδ hξ).1, by rw [hu_eq, (periodic_paramCurve S ξ).int_mul, ← hv_pt]⟩
  have hUV : Disjoint U V := Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ ↦ h2.2 h1.2
  have hsub : Δ ⊆ U ∪ V := fun s hs ↦ by
    by_cases h : paramCurve S s (u s) = robotProj S r s
    · exact Or.inl ⟨hs, h⟩
    · exact Or.inr ⟨hs, h⟩
  have ht₀_mem : t₀ ∈ U := ⟨ht₀, by
    dsimp only [u]; rw [robotProjParamLift_self]
    exact paramCurve_paramPreimage (robotProj_mem_curve S r t₀)⟩
  exact (hΔc.isPreconnected.subset_left_of_subset_union hU_open hV_open hUV hsub
    ⟨t₀, ht₀, ht₀_mem⟩ ht).2

/-! ### Signed Inter-Robot Arc Length and Curvilinear Integrals -/

/-- Signed counterclockwise arc length `L_t` between parameter lifts `u_i(t)` and `u_j(t)`. -/
noncomputable def arcLengthBetweenLifts (S : MovingCurveSystem) (u_i u_j : ℝ → ℝ) (t : ℝ) : ℝ :=
  arcLengthOnParam S t (u_i t) (u_j t)

/-- Signed counterclockwise arc length `L_t[ϱ_i(t) → ϱ_j(t)]` between the projections of robots
`r_i` and `r_j` along canonical parameter lifts initialized at `t₀`. -/
noncomputable def robotArcLength (S : MovingCurveSystem) (r_i r_j : ℝ → E2) (t₀ t : ℝ) : ℝ :=
  arcLengthBetweenLifts S (robotProjParamLift S r_i t₀) (robotProjParamLift S r_j t₀) t

/-- Curvilinear integral `\oint_{ϱ_i(t)}^{ϱ_j(t)} g(ϱ) ds` along counterclockwise `Γ(t)`
(`ds = \beta ‖\partial_s \Phi‖ du`, `tech.tex` line 260). -/
noncomputable def curveLineIntegral (S : MovingCurveSystem) (u_i u_j : ℝ → ℝ)
    (g : E2 → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (u_i t)..(u_j t), paramSignedSpeed S t s * g (paramCurve S t s)

theorem arcLengthBetweenLifts_symm (S : MovingCurveSystem) (u_i u_j : ℝ → ℝ) (t : ℝ) :
    arcLengthBetweenLifts S u_j u_i t = -arcLengthBetweenLifts S u_i u_j t :=
  arcLengthOnParam_symm S t (u_i t) (u_j t)

theorem arcLengthBetweenLifts_add (S : MovingCurveSystem) (u₁ u₂ u₃ : ℝ → ℝ) (t : ℝ) :
    arcLengthBetweenLifts S u₁ u₂ t + arcLengthBetweenLifts S u₂ u₃ t =
      arcLengthBetweenLifts S u₁ u₃ t :=
  arcLengthOnParam_add S t (u₁ t) (u₂ t) (u₃ t)

/-! ### Leibniz Differentiation Rule for Parametric Interval Integrals -/

private lemma hasDerivAt_intervalIntegral_right_var
    {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 1 (Function.uncurry f)) (c : ℝ)
    {b : ℝ → ℝ} {b' t : ℝ} (hb : HasDerivAt b b' t) :
    HasDerivAt (fun θ ↦ ∫ s in c..(b θ), f θ s)
      ((∫ s in c..(b t), deriv (fun ξ ↦ f ξ s) t) + b' * f t (b t)) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have h1 : HasDerivAt (fun θ ↦ ∫ s in c..(b t), f θ s)
      (∫ s in c..(b t), deriv (fun ξ ↦ f ξ s) t) t := by
    have hi := (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
      (f := fun ξ s ↦ f ξ s) (x₀ := t) (u := Set.univ) univ_mem
      (a := c) (b := b t) hf.contDiffOn).hasDerivAt
    have hint_f : IntervalIntegrable
        (fun s ↦ fderiv ℝ (fun ξ ↦ f ξ s) t) volume c (b t) := by
      have heq : (fun s ↦ fderiv ℝ (fun ξ ↦ f ξ s) t) = fun s ↦
          (fderiv ℝ (Function.uncurry f) (t, s)).comp
            ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) := by
        funext s
        have hd := (hf.differentiable one_ne_zero) (t, s)
        have hline : HasFDerivAt (fun ξ : ℝ ↦ (ξ, s))
            ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) t :=
          (hasFDerivAt_id t).prodMk (hasFDerivAt_const s t)
        exact (hd.hasFDerivAt.comp t hline).fderiv
      rw [heq]
      exact (((hf.fderiv_right (m := 0) le_rfl).continuous.comp
        (continuous_const.prodMk continuous_id)).clm_comp continuous_const).intervalIntegrable
        c (b t)
    have heq_int : (∫ s in c..(b t), fderiv ℝ (fun ξ ↦ f ξ s) t) 1 =
        ∫ s in c..(b t), deriv (fun ξ ↦ f ξ s) t := by
      rw [ContinuousLinearMap.intervalIntegral_apply hint_f]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      have hd := ((hf.differentiable one_ne_zero) (t, s)).comp t
        ((differentiableAt_id : DifferentiableAt ℝ id t).prodMk
          (differentiableAt_const (c := s) (x := t)))
      exact hd.hasFDerivAt.hasDerivAt.deriv
    rwa [heq_int] at hi
  have h1_sl := hasDerivAt_iff_tendsto_slope_zero.mp h1
  have h2 : HasDerivAt (fun θ ↦ (b θ - b t) * f t (b t)) (b' * f t (b t)) t :=
    (hb.sub_const (b t)).mul_const (f t (b t))
  have h2_sl := hasDerivAt_iff_tendsto_slope_zero.mp h2
  have hrem : Tendsto (fun h : ℝ ↦ h⁻¹ • ∫ s in (b t)..(b (t + h)), (f (t + h) s - f t (b t)))
      (𝓝[≠] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set M : ℝ := |b'| + 1
    have hM : 0 < M := by positivity
    have hb_sl := hasDerivAt_iff_tendsto_slope_zero.mp hb
    have hb_bound : ∀ᶠ h : ℝ in 𝓝[≠] 0, |b (t + h) - b t| ≤ M * |h| := by
      filter_upwards [Metric.tendsto_nhds.mp hb_sl 1 zero_lt_one, self_mem_nhdsWithin] with
        h hh hh_ne
      rw [Real.dist_eq, smul_eq_mul] at hh
      have htri : |h⁻¹ * (b (t + h) - b t)| ≤ |b'| + 1 := by
        have := abs_sub_abs_le_abs_sub (h⁻¹ * (b (t + h) - b t)) b'
        linarith
      rw [abs_mul, abs_inv] at htri
      have hmul := mul_le_mul_of_nonneg_left htri (abs_nonneg h)
      rw [← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hh_ne), one_mul] at hmul
      linarith
    have hf_cont : ContinuousAt (Function.uncurry f) (t, b t) :=
      hf.continuous.continuousAt
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuousAt_iff.mp hf_cont ((ε / 2) / M) (div_pos (half_pos hε) hM)
    have hb0 : ContinuousAt b (t + 0) := by simpa using hb.continuousAt
    have hb_cont : ContinuousAt (fun h : ℝ ↦ b (t + h)) 0 :=
      hb0.comp (continuousAt_const.add continuousAt_id)
    have hb_near : ∀ᶠ h : ℝ in 𝓝[≠] 0, |b (t + h) - b t| < δ := by
      have htend : Tendsto (fun h : ℝ ↦ b (t + h)) (𝓝[≠] 0) (𝓝 (b t)) := by
        simpa using hb_cont.tendsto.mono_left (nhdsWithin_le_nhds (s := ({(0 : ℝ)}ᶜ : Set ℝ)))
      filter_upwards [Metric.tendsto_nhds.mp htend δ hδ_pos] with h hh
      simpa [Real.dist_eq] using hh
    have hh_near : ∀ᶠ h : ℝ in 𝓝[≠] 0, |h| < δ := by
      have htend : Tendsto (fun h : ℝ ↦ h) (𝓝[≠] 0) (𝓝 0) :=
        continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
      filter_upwards [Metric.tendsto_nhds.mp htend δ hδ_pos] with h hh
      simpa [Real.dist_eq] using hh
    filter_upwards [hb_bound, hb_near, hh_near] with h hbd hbn hhn
    rw [Real.dist_eq, sub_zero, smul_eq_mul, abs_mul, abs_inv]
    have hint_le : |∫ s in (b t)..(b (t + h)), (f (t + h) s - f t (b t))| ≤
        ((ε / 2) / M) * |b (t + h) - b t| := by
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
      have hs_dist : |s - b t| ≤ |b (t + h) - b t| := by
        have hmem := Set.uIoc_subset_uIcc hs
        rcases le_total (b t) (b (t + h)) with hle | hge
        · rw [Set.uIcc_of_le hle] at hmem
          rw [abs_of_nonneg (sub_nonneg.mpr hmem.1), abs_of_nonneg (sub_nonneg.mpr hle)]
          linarith [hmem.2]
        · rw [Set.uIcc_of_ge hge] at hmem
          rw [abs_of_nonpos (sub_nonpos.mpr hmem.2), abs_of_nonpos (sub_nonpos.mpr hge)]
          linarith [hmem.1]
      have hp_dist : dist (t + h, s) (t, b t) < δ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, add_sub_cancel_left]
        exact max_lt hhn (hs_dist.trans_lt hbn)
      have hf_val := hδ hp_dist
      rw [Real.dist_eq] at hf_val
      exact (Real.norm_eq_abs _).symm ▸ hf_val.le
    have hprod : |∫ s in (b t)..(b (t + h)), (f (t + h) s - f t (b t))| ≤ (ε / 2) * |h| := by
      calc |∫ s in (b t)..(b (t + h)), (f (t + h) s - f t (b t))|
          ≤ ((ε / 2) / M) * |b (t + h) - b t| := hint_le
        _ ≤ ((ε / 2) / M) * (M * |h|) :=
            mul_le_mul_of_nonneg_left hbd (div_nonneg (half_pos hε).le hM.le)
        _ = (ε / 2) * |h| := by field_simp [hM.ne']
    rcases eq_or_ne |h| 0 with h0 | hne
    · simp [h0, hε]
    · calc |h|⁻¹ * |∫ s in (b t)..(b (t + h)), (f (t + h) s - f t (b t))|
          ≤ |h|⁻¹ * ((ε / 2) * |h|) :=
            mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr (abs_nonneg h))
        _ = ε / 2 := by field_simp [hne]
        _ < ε := half_lt_self hε
  have hsum := (h1_sl.add h2_sl).add hrem
  rw [add_zero] at hsum
  refine hsum.congr fun h ↦ ?_
  have hc1 : Continuous (fun s ↦ f (t + h) s) :=
    hf.continuous.comp (continuous_const.prodMk continuous_id)
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hc1.intervalIntegrable (μ := volume) c (b t))
    (hc1.intervalIntegrable (μ := volume) (b t) (b (t + h)))
  have hconst_int : ∫ s in (b t)..(b (t + h)), f (t + h) s =
      (b (t + h) - b t) * f t (b t) +
        ∫ s in (b t)..(b (t + h)), (f (t + h) s - f t (b t)) := by
    have hsub := intervalIntegral.integral_sub
      (hc1.intervalIntegrable (μ := volume) (b t) (b (t + h)))
      ((continuous_const (y := f t (b t))).intervalIntegrable (μ := volume) (b t) (b (t + h)))
    rw [intervalIntegral.integral_const, smul_eq_mul] at hsub
    linarith
  rw [← hadj, hconst_int]
  simp only [smul_eq_mul]
  ring

private lemma hasDerivAt_intervalIntegral_endpoints
    {f : ℝ → ℝ → ℝ} (hf : ContDiff ℝ 1 (Function.uncurry f))
    {a b : ℝ → ℝ} {a' b' t : ℝ} (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) :
    HasDerivAt (fun θ ↦ ∫ s in (a θ)..(b θ), f θ s)
      ((∫ s in (a t)..(b t), deriv (fun ξ ↦ f ξ s) t) + b' * f t (b t) - a' * f t (a t)) t := by
  have h1 := hasDerivAt_intervalIntegral_right_var hf (a t) hb
  have h2 := hasDerivAt_intervalIntegral_right_var hf (a t) ha
  have hsub := h1.sub h2
  have heq : ((fun θ ↦ ∫ s in (a t)..(b θ), f θ s) - fun θ ↦ ∫ s in (a t)..(a θ), f θ s) =
      fun θ ↦ ∫ s in (a θ)..(b θ), f θ s := by
    funext θ
    dsimp only [Pi.sub_apply]
    have hc : Continuous (f θ) := hf.continuous.comp (continuous_const.prodMk continuous_id)
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) (a θ) (a t))
      (hc.intervalIntegrable (μ := volume) (a t) (b θ))
    rw [intervalIntegral.integral_symm (a t) (a θ)] at hadj
    linarith
  rw [heq] at hsub
  refine hsub.congr_deriv ?_
  rw [intervalIntegral.integral_same (μ := volume)]
  ring

/-! ### Integration by Parts Along `Γ(t)` and First Arc-Length Derivative (`\eqref{lengh}`) -/

private lemma hasDerivAt_arcDeriv_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : MovingCurveSystem) (f : E2 → F) (t s : ℝ)
    (hf : DifferentiableAt ℝ (fun u ↦ f (paramCurve S t u)) s) :
    HasDerivAt (fun u ↦ f (paramCurve S t u))
      (paramSignedSpeed S t s • arcDeriv S f (paramCurve S t s) t) s := by
  refine hf.hasDerivAt.congr_deriv ?_
  rw [arcDeriv_paramCurve_eq_inv_smul, smul_smul,
    mul_inv_cancel₀ (paramSignedSpeed_ne_zero S t s), one_smul]

private lemma integral_paramSignedSpeed_mul_arcDeriv_eq_sub
    (S : MovingCurveSystem) (t u₁ u₂ : ℝ) {g : E2 → ℝ}
    (hg : ContDiff ℝ 1 (fun s ↦ g (paramCurve S t s))) :
    ∫ s in u₁..u₂, paramSignedSpeed S t s * arcDeriv S g (paramCurve S t s) t =
      g (paramCurve S t u₂) - g (paramCurve S t u₁) := by
  have heq : (fun s ↦ paramSignedSpeed S t s * arcDeriv S g (paramCurve S t s) t) =
      deriv (fun s ↦ g (paramCurve S t s)) := by
    funext s
    rw [arcDeriv_paramCurve_eq_inv_smul, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (paramSignedSpeed_ne_zero S t s), one_mul]
  rw [heq]
  exact (hg.contDiffOn.absolutelyContinuousOnInterval
    (a := u₁) (b := u₂)).integral_deriv_eq_sub_of_finiteDimensional

private lemma contDiff_curveVelTan_paramCurve (S : MovingCurveSystem) (t : ℝ) :
    ContDiff ℝ 1 (fun s ↦ ⟪curveVel S (paramCurve S t s) t,
      unitTangent S (paramCurve S t s) t⟫_ℝ) := by
  have hV : ContDiff ℝ 1 (fun s ↦ curveVel S (paramCurve S t s) t) :=
    ((contDiff_curveVel_paramCurve S t).of_le (by decide))
  have hτ : ContDiff ℝ 1 (fun s ↦ unitTangent S (paramCurve S t s) t) := by
    have heq : (fun s ↦ unitTangent S (paramCurve S t s) t) = unitTangentParam S t :=
      funext (unitTangent_paramCurve S t)
    rw [heq]
    exact ((contDiff_unitTangentParam S).comp
      ((contDiff_const (c := t)).prodMk contDiff_id)).of_le (by decide)
  exact ContDiff.inner ℝ hV hτ

private lemma arcDeriv_velTangent (S : MovingCurveSystem) {t : ℝ} {ϱ : E2}
    (hϱ : ϱ ∈ curve S t) :
    arcDeriv S (fun q ↦ ⟪curveVel S q t, unitTangent S q t⟫_ℝ) ϱ t =
      ⟪unitTangent S ϱ t, arcDeriv S (fun q ↦ curveVel S q t) ϱ t⟫_ℝ +
        signedCurv S ϱ t * ⟪curveVel S ϱ t, unitNormal S ϱ t⟫_ℝ := by
  set u₀ := paramPreimage S ϱ t
  have hγu₀ : paramCurve S t u₀ = ϱ := paramCurve_paramPreimage hϱ
  rw [← hγu₀, arcDeriv_paramCurve_eq_inv_smul]
  have hV_d := hasDerivAt_arcDeriv_comp S (fun q ↦ curveVel S q t) t u₀
    ((contDiff_curveVel_paramCurve S t).differentiable two_ne_zero u₀)
  have hτ_fun : (fun u ↦ unitTangent S (paramCurve S t u) t) = unitTangentParam S t :=
    funext (unitTangent_paramCurve S t)
  have hτ_d : HasDerivAt (fun u ↦ unitTangent S (paramCurve S t u) t)
      ((paramSignedSpeed S t u₀ * signedCurv S (paramCurve S t u₀) t) •
        unitNormal S (paramCurve S t u₀) t) u₀ := by
    rw [hτ_fun, unitNormal_paramCurve, signedCurv_paramCurve, paramSignedSpeed_eq_mul_norm]
    exact hasDerivAt_unitTangentParam S t u₀
  have hprod := HasDerivAt.inner ℝ hV_d hτ_d
  rw [hprod.deriv, smul_eq_mul, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (arcDeriv S (fun q ↦ curveVel S q t) (paramCurve S t u₀) t)
      (unitTangent S (paramCurve S t u₀) t)]
  field_simp [paramSignedSpeed_ne_zero S t u₀]
  ring

/-- First time derivative of signed inter-robot arc length `\frac{d}{dt} L_t[ϱ_i(t) → ϱ_j(t)]`
(`\eqref{lengh}`, `tech.tex` line 678). -/
theorem thm_arcLength_deriv {S : MovingCurveSystem} {dMin dMax : ℝ}
    (hF : AssFocal S dMin dMax) {Δ : Set ℝ} (hΔ : IsOpen Δ) (hΔc : Δ.OrdConnected)
    {r_i r_j : ℝ → E2} (hri : IsPlanarRobot Δ r_i) (hrj : IsPlanarRobot Δ r_j)
    (hopi : ∀ t ∈ Δ, (r_i t, t) ∈ OpZone S dMin dMax)
    (hopj : ∀ t ∈ Δ, (r_j t, t) ∈ OpZone S dMin dMax)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ Δ) (ht : t ∈ Δ) :
    HasDerivAt (robotArcLength S r_i r_j t₀)
      (projTangentialSpeed S r_j t - projTangentialSpeed S r_i t -
        curveLineIntegral S (robotProjParamLift S r_i t₀) (robotProjParamLift S r_j t₀)
          (fun q ↦ signedCurv S q t * ⟪curveVel S q t, unitNormal S q t⟫_ℝ) t) t := by
  let u_i := robotProjParamLift S r_i t₀
  let u_j := robotProjParamLift S r_j t₀
  have hui_d := hasDerivAt_robotProjParamLift hF hΔ hΔc hri hopi ht₀ ht
  have huj_d := hasDerivAt_robotProjParamLift hF hΔ hΔc hrj hopj ht₀ ht
  have hui_pt : paramCurve S t (u_i t) = robotProj S r_i t :=
    paramCurve_robotProjParamLift hF hΔ hΔc hri hopi ht₀ ht
  have huj_pt : paramCurve S t (u_j t) = robotProj S r_j t :=
    paramCurve_robotProjParamLift hF hΔ hΔc hrj hopj ht₀ ht
  let f : ℝ → ℝ → ℝ := fun θ s ↦ ‖deriv (paramCurve S θ) s‖
  have hf_cd : ContDiff ℝ 1 (Function.uncurry f) :=
    ((contDiff_deriv_paramCurve_uncurry S).norm ℝ fun p ↦
      deriv_paramCurve_ne_zero S p.1 p.2).of_le (by decide)
  have hint_d := (hasDerivAt_intervalIntegral_endpoints hf_cd hui_d huj_d).const_mul
    (curveParamBeta S)
  have heq_fn : (fun θ ↦ curveParamBeta S * ∫ s in (u_i θ)..(u_j θ), f θ s) =
      robotArcLength S r_i r_j t₀ := by
    funext θ
    dsimp only [robotArcLength, arcLengthBetweenLifts, f]
    rw [arcLengthOnParam_def]
  rw [heq_fn] at hint_d
  refine hint_d.congr_deriv ?_
  have hpart_t : ∀ s : ℝ, curveParamBeta S * deriv (fun ξ ↦ f ξ s) t =
      paramSignedSpeed S t s *
        ⟪unitTangent S (paramCurve S t s) t,
          arcDeriv S (fun q ↦ curveVel S q t) (paramCurve S t s) t⟫_ℝ := by
    intro s
    dsimp only [f]
    rw [(hasDerivAt_norm_deriv_paramCurve_time S t s).deriv, unitTangent_paramCurve,
      ← mul_assoc, ← mul_assoc, curveParamBeta_mul_self, one_mul]
  have hint_mul : curveParamBeta S * ∫ s in (u_i t)..(u_j t), deriv (fun ξ ↦ f ξ s) t =
      ∫ s in (u_i t)..(u_j t),
        paramSignedSpeed S t s *
          ⟪unitTangent S (paramCurve S t s) t,
            arcDeriv S (fun q ↦ curveVel S q t) (paramCurve S t s) t⟫_ℝ := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; funext s; exact hpart_t s
  have hibp := integral_paramSignedSpeed_mul_arcDeriv_eq_sub S t (u_i t) (u_j t)
    (g := fun q ↦ ⟪curveVel S q t, unitTangent S q t⟫_ℝ) (contDiff_curveVelTan_paramCurve S t)
  have harc_expand : (fun s ↦ paramSignedSpeed S t s *
      arcDeriv S (fun q ↦ ⟪curveVel S q t, unitTangent S q t⟫_ℝ) (paramCurve S t s) t) =
      fun s ↦
        paramSignedSpeed S t s *
          ⟪unitTangent S (paramCurve S t s) t,
            arcDeriv S (fun q ↦ curveVel S q t) (paramCurve S t s) t⟫_ℝ +
        paramSignedSpeed S t s *
          (signedCurv S (paramCurve S t s) t *
            ⟪curveVel S (paramCurve S t s) t, unitNormal S (paramCurve S t s) t⟫_ℝ) := by
    funext s
    rw [arcDeriv_velTangent S (paramCurve_mem_curve S t s)]
    ring
  have h1_cont : Continuous (fun s ↦ ‖deriv (paramCurve S t) s‖) :=
    ((contDiff_deriv_paramCurve_uncurry S).comp
      ((contDiff_const (c := t)).prodMk contDiff_id)).continuous.norm
  have hcont_l : Continuous (fun s ↦ paramSignedSpeed S t s *
      ⟪unitTangent S (paramCurve S t s) t,
        arcDeriv S (fun q ↦ curveVel S q t) (paramCurve S t s) t⟫_ℝ) := by
    simp_rw [paramSignedSpeed_eq_mul_norm, unitTangent_paramCurve]
    have hτ : Continuous (fun s ↦ unitTangentParam S t s) :=
      ((contDiff_unitTangentParam S).comp
        ((contDiff_const (c := t)).prodMk contDiff_id)).continuous
    have hV' := ((contDiff_curveVel_paramCurve S t).fderiv_right (m := 1) (by decide)).continuous
    refine (continuous_const.mul h1_cont).mul (hτ.inner ?_)
    have heq : (fun s ↦ arcDeriv S (fun q ↦ curveVel S q t) (paramCurve S t s) t) =
        fun s ↦ (curveParamBeta S * ‖deriv (paramCurve S t) s‖)⁻¹ •
          fderiv ℝ (fun u ↦ curveVel S (paramCurve S t u) t) s 1 := by
      funext s
      rw [arcDeriv_paramCurve, fderiv_eq_smul_deriv, one_smul]
    rw [heq]
    exact ((continuous_const.mul h1_cont).inv₀ fun s ↦ mul_ne_zero (curveParamBeta_ne_zero S)
      (norm_ne_zero_iff.mpr (deriv_paramCurve_ne_zero S t s))).smul
        (hV'.clm_apply continuous_const)
  have hcont_r : Continuous (fun s ↦ paramSignedSpeed S t s *
      (signedCurv S (paramCurve S t s) t *
        ⟪curveVel S (paramCurve S t s) t, unitNormal S (paramCurve S t s) t⟫_ℝ)) := by
    simp_rw [paramSignedSpeed_eq_mul_norm]
    have hκ := ((contDiff_signedCurvParam S).comp
      ((contDiff_const (c := t)).prodMk contDiff_id)).continuous
    have hV := (contDiff_curveVel_paramCurve S t).continuous
    have hn := ((contDiff_unitNormalParam S).comp
      ((contDiff_const (c := t)).prodMk contDiff_id)).continuous
    simp_rw [signedCurv_paramCurve, unitNormal_paramCurve]
    exact (continuous_const.mul h1_cont).mul (hκ.mul (hV.inner hn))
  rw [harc_expand, intervalIntegral.integral_add
    (hcont_l.intervalIntegrable _ _) (hcont_r.intervalIntegrable _ _)] at hibp
  have hb_end : ∀ (r : ℝ → E2) (ur : ℝ), paramCurve S t ur = robotProj S r t →
      robotProjParamSpeed S r t * (curveParamBeta S * f t ur) =
        projTangentialSpeed S r t -
          ⟪curveVel S (robotProj S r t) t, unitTangent S (robotProj S r t) t⟫_ℝ := fun r ur hur ↦ by
    have hspd : curveParamBeta S * f t ur =
        paramSignedSpeed S t (paramPreimage S (robotProj S r t) t) := by
      dsimp only [f]
      rw [← hur, paramSignedSpeed_paramPreimage_eq, ← paramSignedSpeed_eq_mul_norm]
    rw [hspd, robotProjParamSpeed,
      div_mul_cancel₀ _ (paramSignedSpeed_ne_zero S t (paramPreimage S (robotProj S r t) t))]
  rw [mul_sub, mul_add, hint_mul, ← mul_assoc,
    mul_comm (curveParamBeta S) (robotProjParamSpeed S r_j t),
    mul_assoc (robotProjParamSpeed S r_j t), hb_end r_j (u_j t) huj_pt,
    ← mul_assoc (curveParamBeta S), mul_comm (curveParamBeta S) (robotProjParamSpeed S r_i t),
    mul_assoc (robotProjParamSpeed S r_i t), hb_end r_i (u_i t) hui_pt]
  rw [hui_pt, huj_pt] at hibp
  dsimp only [curveLineIntegral, u_i, u_j] at hibp ⊢
  linarith

/-! ### Auxiliary Function `\lambda_k` (`\eqref{def.lambda}`) and Second Arc-Length Derivative
(`\eqref{lengh.acc}`) -/

/-- Auxiliary scalar `\lambda_k(t)` appearing in `\frac{d^2}{dt^2} L_t[ϱ_i(t) → ϱ_j(t)]`
(`\eqref{def.lambda}`, `tech.tex` lines 685--688). -/
noncomputable def arcLengthLambda (S : MovingCurveSystem) (r : ℝ → E2) (t : ℝ) : ℝ :=
  let ϱ := robotProj S r t
  let ω := angularVel S ϱ t
  let κ := signedCurv S ϱ t
  let Vn := ⟪curveVel S ϱ t, unitNormal S ϱ t⟫_ℝ
  let d := robotSignedDist S r t
  let dDot := deriv (robotSignedDist S r) t
  let st := projTangentialSpeed S r t
  let ωDot := deriv (fun θ ↦ angularVel S (robotProj S r θ) θ) t
  let κDot := deriv (fun θ ↦ signedCurv S (robotProj S r θ) θ) t
  let aτ := robotAccelTan S r t
  ω * Vn -
    (2 * dDot * (ω + κ * st) +
      (ωDot + κDot * st + κ * aτ + (st * κ + ω) * κ * Vn) * d) / (1 + κ * d)

/-- Time derivative of the projection tangential speed `\frac{d}{dt} \st_k`
(`tech.tex` lines 737--811). -/
theorem hasDerivAt_projTangentialSpeed {S : MovingCurveSystem} {dMin dMax : ℝ}
    (hF : AssFocal S dMin dMax) {Δ : Set ℝ} (hΔ : IsOpen Δ) {r : ℝ → E2}
    (hr : IsPlanarRobot Δ r) (hop : ∀ t ∈ Δ, (r t, t) ∈ OpZone S dMin dMax)
    {t : ℝ} (ht : t ∈ Δ) (hd2 : DifferentiableAt ℝ (deriv r) t) :
    HasDerivAt (projTangentialSpeed S r)
      (robotAccelTan S r t + arcLengthLambda S r t +
        signedCurv S (robotProj S r t) t * projTangentialSpeed S r t *
          ⟪curveVel S (robotProj S r t) t, unitNormal S (robotProj S r t) t⟫_ℝ) t := by
  have heq : projTangentialSpeed S r =ᶠ[𝓝 t]
      fun θ ↦ (robotVelTan S r θ -
        angularVel S (robotProj S r θ) θ * robotSignedDist S r θ) /
        (1 + signedCurv S (robotProj S r θ) θ * robotSignedDist S r θ) :=
    Filter.Eventually.mono (hΔ.mem_nhds ht) fun θ hθ ↦ projTangentialSpeed_eq hF hΔ hr hop hθ
  have hv_d := hasDerivAt_robotVelTan hF hΔ hr hop ht hd2
  have hω_d := hasDerivAt_angularVel_robotProj hF hΔ hr hop ht
  have hκ_d := hasDerivAt_signedCurv_robotProj hF hΔ hr hop ht
  have hd_d : HasDerivAt (robotSignedDist S r) (deriv (robotSignedDist S r) t) t :=
    ((isW21Loc_robotSignedDist hF hΔ hr hop).differentiableAt hΔ ht).hasDerivAt
  have hden_ne : 1 + signedCurv S (robotProj S r t) t * robotSignedDist S r t ≠ 0 := by
    rw [robotProj_def, robotSignedDist_def]
    exact (hF.one_add_curv_mul_pos (hop t ht)).ne'
  have hnum_d := hv_d.sub (hω_d.mul hd_d)
  have hden_d := (hasDerivAt_const t (1 : ℝ)).add (hκ_d.mul hd_d)
  have hquot := (HasDerivAt.div hnum_d hden_d hden_ne).congr_of_eventuallyEq heq
  refine hquot.congr_deriv ?_
  have hd_val := deriv_robotSignedDist_eq hF hΔ hr hop ht
  have hst_val := projTangentialSpeed_eq_sub hF hΔ hr hop ht
  have hωDot : arcDeriv S (fun q ↦ angularVel S q t) (robotProj S r t) t *
      projTangentialSpeed S r t + angularAccel S (robotProj S r t) t =
      deriv (fun θ ↦ angularVel S (robotProj S r θ) θ) t := hω_d.deriv.symm
  have hκDot : arcDeriv S (fun q ↦ signedCurv S q t) (robotProj S r t) t *
      projTangentialSpeed S r t + curvRate S (robotProj S r t) t =
      deriv (fun θ ↦ signedCurv S (robotProj S r θ) θ) t := hκ_d.deriv.symm
  have hvτ : robotVelTan S r t =
      projTangentialSpeed S r t *
          (1 + signedCurv S (robotProj S r t) t * robotSignedDist S r t) +
        angularVel S (robotProj S r t) t * robotSignedDist S r t := by
    linarith [hst_val]
  have hvn : robotVelNorm S r t =
      ⟪curveVel S (robotProj S r t) t, unitNormal S (robotProj S r t) t⟫_ℝ -
        deriv (robotSignedDist S r) t := by
    linarith [hd_val]
  rw [hωDot, hκDot]
  dsimp only [arcLengthLambda]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
  rw [hvτ, hvn]
  field_simp [hden_ne]
  ring

private lemma hasDerivAt_paramSignedSpeed_time (S : MovingCurveSystem) (t s : ℝ) :
    HasDerivAt (fun ξ ↦ paramSignedSpeed S ξ s)
      (paramSignedSpeed S t s *
        ⟪unitTangent S (paramCurve S t s) t,
          arcDeriv S (fun q ↦ curveVel S q t) (paramCurve S t s) t⟫_ℝ) t := by
  have heq : (fun ξ ↦ paramSignedSpeed S ξ s) =
      fun ξ ↦ curveParamBeta S * ‖deriv (paramCurve S ξ) s‖ :=
    funext fun ξ ↦ paramSignedSpeed_eq_mul_norm S ξ s
  rw [heq]
  refine ((hasDerivAt_norm_deriv_paramCurve_time S t s).const_mul (curveParamBeta S)).congr_deriv ?_
  rw [unitTangent_paramCurve, ← mul_assoc, ← mul_assoc, curveParamBeta_mul_self, one_mul]

private lemma hasDerivAt_curveVel_paramCurve_time (S : MovingCurveSystem) (t s : ℝ) :
    HasDerivAt (fun ξ ↦ curveVel S (paramCurve S ξ s) ξ)
      (curveAccel S (paramCurve S t s) t) t := by
  set ϱ := paramCurve S t s
  have heq : (fun ξ ↦ curveVel S (paramCurve S ξ s) ξ) =
      fun ξ ↦ deriv (fun u ↦ S.Phi (refPreimage S ϱ t) u) ξ := by
    funext ξ
    rw [curveVel_def]
    congr 1; funext u
    rw [refPreimage_paramCurve]
    dsimp only [ϱ]
    rw [refPreimage_paramCurve]
  rw [heq]
  have hcd : ContDiff ℝ 2 (fun ξ ↦ S.Phi (refPreimage S ϱ t) ξ) := by
    have hfn : (fun ξ ↦ S.Phi (refPreimage S ϱ t) ξ) = fun ξ ↦ paramCurve S ξ s :=
      funext fun ξ ↦ by dsimp only [ϱ]; rw [refPreimage_paramCurve, paramCurve_def]
    rw [hfn]; exact (contDiff_paramCurve_time S s).of_le (by decide)
  exact (hcd.differentiable_deriv_two t).hasDerivAt.congr_deriv (curveAccel_def S ϱ t).symm

private lemma exists_projParamLift_deriv (S : MovingCurveSystem) (t s : ℝ) :
    ∃ u_lift : E2 × ℝ → ℝ,
      u_lift (paramCurve S t s, t) = s ∧
      (∀ᶠ ξ : ℝ in 𝓝 t,
        curveProj S (paramCurve S t s) ξ = paramCurve S ξ (u_lift (paramCurve S t s, ξ))) ∧
      HasDerivAt (fun ξ ↦ u_lift (paramCurve S t s, ξ))
        (-⟪curveVel S (paramCurve S t s) t, unitTangent S (paramCurve S t s) t⟫_ℝ /
          paramSignedSpeed S t s) t := by
  set ϱ := paramCurve S t s
  have hϱ : ϱ ∈ curve S t := paramCurve_mem_curve S t s
  obtain ⟨u_lift, hu0, hu_cd, hu_eq⟩ := exists_contDiffAt_projParamLift S t s
  have ht_tend : Tendsto (fun ξ : ℝ ↦ (ϱ, ξ)) (𝓝 t) (𝓝 (ϱ, t)) :=
    (continuous_const.prodMk continuous_id).continuousAt.tendsto
  have hproj_ev := ht_tend.eventually hu_eq
  have hα_cd : ContDiffAt ℝ 1 (fun ξ ↦ u_lift (ϱ, ξ)) t :=
    (hu_cd.of_le (by norm_num)).comp t (contDiffAt_const.prodMk contDiffAt_id)
  have hα_d := (hα_cd.differentiableAt one_ne_zero).hasDerivAt
  have hpc_d0 : DifferentiableAt ℝ (Function.uncurry (paramCurve S)) (t, s) :=
    ((contDiff_paramCurve S).differentiable (by decide)) (t, s)
  have hpair : HasDerivAt (fun ξ : ℝ ↦ (ξ, u_lift (ϱ, ξ)))
      ((1 : ℝ), deriv (fun ξ ↦ u_lift (ϱ, ξ)) t) t := (hasDerivAt_id t).prodMk hα_d
  have hpc_at : DifferentiableAt ℝ (Function.uncurry (paramCurve S)) (t, u_lift (ϱ, t)) := by
    rw [hu0]; exact hpc_d0
  have hvec : ((1 : ℝ), deriv (fun ξ ↦ u_lift (ϱ, ξ)) t) =
      (1 : ℝ) • ((1 : ℝ), (0 : ℝ)) +
        deriv (fun ξ ↦ u_lift (ϱ, ξ)) t • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  have hpc_c := hpc_at.hasFDerivAt.comp_hasDerivAt t hpair
  have hpc_u := (hpc_c.congr_of_eventuallyEq hproj_ev).unique (thm_proj_time_deriv S hϱ)
  rw [hu0, hvec, map_add, map_smul, map_smul, one_smul, partial_time_paramCurve_uncurry,
    partial_space_paramCurve_uncurry, smul_smul] at hpc_u
  have hτ_in := congrArg (fun w ↦ ⟪w, unitTangent S ϱ t⟫_ℝ) hpc_u
  dsimp only [ϱ] at hτ_in
  simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_unitTangent,
    one_pow, mul_one, inner_unitNormal_unitTangent, mul_zero] at hτ_in
  have hα_val : deriv (fun ξ ↦ u_lift (ϱ, ξ)) t =
      -⟪curveVel S ϱ t, unitTangent S ϱ t⟫_ℝ / paramSignedSpeed S t s := by
    rw [eq_div_iff (paramSignedSpeed_ne_zero S t s)]; linarith
  exact ⟨u_lift, hu0, hproj_ev, hα_val ▸ hα_d⟩

private lemma hasDerivAt_signedCurvParam_time (S : MovingCurveSystem) (t s : ℝ) :
    HasDerivAt (fun ξ ↦ signedCurvParam S ξ s)
      (arcDeriv S (fun q ↦ angularVel S q t) (paramCurve S t s) t +
        signedCurv S (paramCurve S t s) t ^ 2 *
          ⟪curveVel S (paramCurve S t s) t, unitNormal S (paramCurve S t s) t⟫_ℝ +
        ⟪curveVel S (paramCurve S t s) t, unitTangent S (paramCurve S t s) t⟫_ℝ *
          arcDeriv S (fun q ↦ signedCurv S q t) (paramCurve S t s) t) t := by
  set ϱ := paramCurve S t s
  have hϱ : ϱ ∈ curve S t := paramCurve_mem_curve S t s
  obtain ⟨u_lift, hu0, hproj_ev, hα_d⟩ := exists_projParamLift_deriv S t s
  have hd_G : DifferentiableAt ℝ (Function.uncurry (signedCurvParam S)) (t, s) :=
    ((contDiff_signedCurvParam S).differentiable one_ne_zero) (t, s)
  have hc_G := hasDerivAt_twoVar_chain_real (Function.uncurry (signedCurvParam S))
    hd_G hu0 hα_d
  have hκ_ev : (fun ξ ↦ signedCurv S (curveProj S ϱ ξ) ξ) =ᶠ[𝓝 t]
      fun ξ ↦ signedCurvParam S ξ (u_lift (ϱ, ξ)) :=
    hproj_ev.mono fun ξ hξ ↦ by dsimp only; rw [hξ, signedCurv_paramCurve]
  have he1_G : fderiv ℝ (Function.uncurry (signedCurvParam S)) (t, s) ((1 : ℝ), (0 : ℝ)) =
      deriv (fun ξ ↦ signedCurvParam S ξ s) t := by
    have hline : HasDerivAt (fun ξ : ℝ ↦ (ξ, s)) ((1 : ℝ), (0 : ℝ)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t s)
    exact (hd_G.hasFDerivAt.comp_hasDerivAt t hline).deriv.symm
  have he2_G : fderiv ℝ (Function.uncurry (signedCurvParam S)) (t, s) ((0 : ℝ), (1 : ℝ)) =
      paramSignedSpeed S t s * arcDeriv S (fun q ↦ signedCurv S q t) ϱ t := by
    have hline : HasDerivAt (fun u : ℝ ↦ (t, u)) ((0 : ℝ), (1 : ℝ)) s :=
      (hasDerivAt_const s t).prodMk (hasDerivAt_id s)
    rw [← (hd_G.hasFDerivAt.comp_hasDerivAt s hline).deriv]
    have hd_s := hasDerivAt_arcDeriv_comp S (fun q ↦ signedCurv S q t) t s <| by
      have hfn : (fun u ↦ signedCurv S (paramCurve S t u) t) = signedCurvParam S t :=
        funext (signedCurv_paramCurve S t)
      rw [hfn]
      exact ((contDiff_signedCurvParam S).comp
        ((contDiff_const (c := t)).prodMk contDiff_id)).differentiable one_ne_zero s
    simp_rw [signedCurv_paramCurve] at hd_s
    exact hd_s.deriv
  have hκ_u := (hc_G.congr_of_eventuallyEq hκ_ev).unique
    (thm_curv_proj_time_deriv_angularVel S hϱ)
  rw [he1_G, he2_G] at hκ_u
  have hκ_diff : DifferentiableAt ℝ (fun ξ ↦ signedCurvParam S ξ s) t := by
    have hline : HasDerivAt (fun ξ : ℝ ↦ (ξ, s)) ((1 : ℝ), (0 : ℝ)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t s)
    exact (hd_G.hasFDerivAt.comp_hasDerivAt t hline).differentiableAt
  have hκ_val : deriv (fun ξ ↦ signedCurvParam S ξ s) t =
      arcDeriv S (fun q ↦ angularVel S q t) ϱ t +
        signedCurv S ϱ t ^ 2 * ⟪curveVel S ϱ t, unitNormal S ϱ t⟫_ℝ +
        ⟪curveVel S ϱ t, unitTangent S ϱ t⟫_ℝ * arcDeriv S (fun q ↦ signedCurv S q t) ϱ t := by
    have hsp := paramSignedSpeed_ne_zero S t s
    field_simp [hsp] at hκ_u ⊢
    linarith
  exact hκ_val ▸ hκ_diff.hasDerivAt

private lemma hasDerivAt_unitNormalParam_time (S : MovingCurveSystem) (t s : ℝ) :
    HasDerivAt (fun ξ ↦ unitNormalParam S ξ s)
      (-(angularVel S (paramCurve S t s) t +
          signedCurv S (paramCurve S t s) t *
            ⟪curveVel S (paramCurve S t s) t, unitTangent S (paramCurve S t s) t⟫_ℝ) •
        unitTangent S (paramCurve S t s) t) t := by
  set ϱ := paramCurve S t s
  have hϱ : ϱ ∈ curve S t := paramCurve_mem_curve S t s
  obtain ⟨u_lift, hu0, hproj_ev, hα_d⟩ := exists_projParamLift_deriv S t s
  have hd_N : DifferentiableAt ℝ (Function.uncurry (unitNormalParam S)) (t, s) :=
    ((contDiff_unitNormalParam S).differentiable two_ne_zero) (t, s)
  have hpairN : HasDerivAt (fun ξ : ℝ ↦ (ξ, u_lift (ϱ, ξ)))
      ((1 : ℝ), -⟪curveVel S ϱ t, unitTangent S ϱ t⟫_ℝ / paramSignedSpeed S t s) t :=
    (hasDerivAt_id t).prodMk hα_d
  have hd_N_at : DifferentiableAt ℝ (Function.uncurry (unitNormalParam S)) (t, u_lift (ϱ, t)) := by
    rw [hu0]; exact hd_N
  have hc_N := hd_N_at.hasFDerivAt.comp_hasDerivAt t hpairN
  have hn_ev : (fun ξ ↦ unitNormal S (curveProj S ϱ ξ) ξ) =ᶠ[𝓝 t]
      fun ξ ↦ unitNormalParam S ξ (u_lift (ϱ, ξ)) :=
    hproj_ev.mono fun ξ hξ ↦ by dsimp only; rw [hξ, unitNormal_paramCurve]
  have he2_N : fderiv ℝ (Function.uncurry (unitNormalParam S)) (t, s) ((0 : ℝ), (1 : ℝ)) =
      -(paramSignedSpeed S t s * signedCurv S ϱ t) • unitTangent S ϱ t := by
    have hline : HasDerivAt (fun u : ℝ ↦ (t, u)) ((0 : ℝ), (1 : ℝ)) s :=
      (hasDerivAt_const s t).prodMk (hasDerivAt_id s)
    rw [← (hd_N.hasFDerivAt.comp_hasDerivAt s hline).deriv]
    change deriv (unitNormalParam S t) s = _
    rw [(hasDerivAt_unitNormalParam S t s).deriv, signedCurv_paramCurve, unitTangent_paramCurve,
      paramSignedSpeed_eq_mul_norm]
  have hvec2 : ((1 : ℝ), -⟪curveVel S ϱ t, unitTangent S ϱ t⟫_ℝ / paramSignedSpeed S t s) =
      (1 : ℝ) • ((1 : ℝ), (0 : ℝ)) +
        (-⟪curveVel S ϱ t, unitTangent S ϱ t⟫_ℝ / paramSignedSpeed S t s) •
          ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  have hn_u := (hc_N.congr_of_eventuallyEq hn_ev).unique (hasDerivAt_unitNormal_proj_time S hϱ)
  rw [hu0, hvec2, map_add, map_smul, map_smul, one_smul, he2_N, smul_smul] at hn_u
  have hline1 : HasDerivAt (fun ξ : ℝ ↦ (ξ, s)) ((1 : ℝ), (0 : ℝ)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t s)
  have hd_t := hd_N.hasFDerivAt.comp_hasDerivAt t hline1
  refine hd_t.congr_deriv ?_
  change fderiv ℝ (Function.uncurry (unitNormalParam S)) (t, s) ((1 : ℝ), (0 : ℝ)) = _
  have hsc : (-⟪curveVel S ϱ t, unitTangent S ϱ t⟫_ℝ / paramSignedSpeed S t s) *
      -(paramSignedSpeed S t s * signedCurv S ϱ t) =
      signedCurv S ϱ t * ⟪curveVel S ϱ t, unitTangent S ϱ t⟫_ℝ := by
    field_simp [paramSignedSpeed_ne_zero S t s]
  rw [hsc] at hn_u
  have hadd := congrArg (· - (signedCurv S ϱ t * ⟪curveVel S ϱ t, unitTangent S ϱ t⟫_ℝ) •
    unitTangent S ϱ t) hn_u
  simp only [add_sub_cancel_right] at hadd
  rw [hadd]
  module

private lemma hasDerivAt_curveLineIntegral_curvVelNormal
    {S : MovingCurveSystem} {dMin dMax : ℝ}
    (hF : AssFocal S dMin dMax) {Δ : Set ℝ} (hΔ : IsOpen Δ) (hΔc : Δ.OrdConnected)
    {r_i r_j : ℝ → E2} (hri : IsPlanarRobot Δ r_i) (hrj : IsPlanarRobot Δ r_j)
    (hopi : ∀ t ∈ Δ, (r_i t, t) ∈ OpZone S dMin dMax)
    (hopj : ∀ t ∈ Δ, (r_j t, t) ∈ OpZone S dMin dMax)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ Δ) (ht : t ∈ Δ) :
    HasDerivAt
      (fun θ ↦ curveLineIntegral S (robotProjParamLift S r_i t₀) (robotProjParamLift S r_j t₀)
        (fun q ↦ signedCurv S q θ * ⟪curveVel S q θ, unitNormal S q θ⟫_ℝ) θ)
      (signedCurv S (robotProj S r_j t) t *
          ⟪curveVel S (robotProj S r_j t) t, unitNormal S (robotProj S r_j t) t⟫_ℝ *
          projTangentialSpeed S r_j t -
        signedCurv S (robotProj S r_i t) t *
          ⟪curveVel S (robotProj S r_i t) t, unitNormal S (robotProj S r_i t) t⟫_ℝ *
          projTangentialSpeed S r_i t +
        curveLineIntegral S (robotProjParamLift S r_i t₀) (robotProjParamLift S r_j t₀)
          (fun q ↦
            arcDeriv S (fun p ↦ angularVel S p t) q t *
              ⟪curveVel S q t, unitNormal S q t⟫_ℝ -
            2 * angularVel S q t * signedCurv S q t *
              ⟪curveVel S q t, unitTangent S q t⟫_ℝ +
            signedCurv S q t * ⟪curveAccel S q t, unitNormal S q t⟫_ℝ -
            signedCurv S q t ^ 2 *
              ⟪curveVel S q t, unitTangent S q t⟫_ℝ ^ 2) t) t := by
  let u_i := robotProjParamLift S r_i t₀
  let u_j := robotProjParamLift S r_j t₀
  have hui_d := hasDerivAt_robotProjParamLift hF hΔ hΔc hri hopi ht₀ ht
  have huj_d := hasDerivAt_robotProjParamLift hF hΔ hΔc hrj hopj ht₀ ht
  have hui_pt : paramCurve S t (u_i t) = robotProj S r_i t :=
    paramCurve_robotProjParamLift hF hΔ hΔc hri hopi ht₀ ht
  have huj_pt : paramCurve S t (u_j t) = robotProj S r_j t :=
    paramCurve_robotProjParamLift hF hΔ hΔc hrj hopj ht₀ ht
  let M : ℝ → ℝ → ℝ := fun θ s ↦
    paramSignedSpeed S θ s * signedCurvParam S θ s *
      ⟪curveVel S (paramCurve S θ s) θ, unitNormalParam S θ s⟫_ℝ
  have hM_eq : (fun θ ↦ curveLineIntegral S u_i u_j
      (fun q ↦ signedCurv S q θ * ⟪curveVel S q θ, unitNormal S q θ⟫_ℝ) θ) =
      fun θ ↦ ∫ s in (u_i θ)..(u_j θ), M θ s := by
    funext θ
    dsimp only [curveLineIntegral, M]
    congr 1; funext s
    rw [signedCurv_paramCurve, unitNormal_paramCurve, mul_assoc]
  have hM_cd : ContDiff ℝ 1 (Function.uncurry M) := by
    have hspd_cd : ContDiff ℝ 1 (Function.uncurry (paramSignedSpeed S)) := by
      have heq : Function.uncurry (paramSignedSpeed S) =
          fun p : ℝ × ℝ ↦ curveParamBeta S * ‖deriv (paramCurve S p.1) p.2‖ :=
        funext fun p ↦ paramSignedSpeed_eq_mul_norm S p.1 p.2
      rw [heq]
      exact contDiff_const.mul (((contDiff_deriv_paramCurve_uncurry S).norm ℝ fun p ↦
        deriv_paramCurve_ne_zero S p.1 p.2).of_le (by decide))
    have hV_cd : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ curveVel S (paramCurve S p.1 p.2) p.1) := by
      have heq : (fun p : ℝ × ℝ ↦ curveVel S (paramCurve S p.1 p.2) p.1) =
          fun p : ℝ × ℝ ↦ curveVelOnParam S p.2 p.1 := funext fun p ↦ curveVel_paramCurve S p.1 p.2
      rw [heq]
      exact ((contDiff_curveVelOnParam S).comp (contDiff_snd.prodMk contDiff_fst)).of_le (by decide)
    exact (hspd_cd.mul (contDiff_signedCurvParam S)).mul
      (ContDiff.inner ℝ hV_cd ((contDiff_unitNormalParam S).of_le (by decide)))
  rw [hM_eq]
  refine (hasDerivAt_intervalIntegral_endpoints hM_cd hui_d huj_d).congr_deriv ?_
  have hpart_M : ∀ s : ℝ, deriv (fun ξ ↦ M ξ s) t =
      paramSignedSpeed S t s *
        (arcDeriv S (fun p ↦ angularVel S p t) (paramCurve S t s) t *
          ⟪curveVel S (paramCurve S t s) t, unitNormal S (paramCurve S t s) t⟫_ℝ -
        2 * angularVel S (paramCurve S t s) t * signedCurv S (paramCurve S t s) t *
          ⟪curveVel S (paramCurve S t s) t, unitTangent S (paramCurve S t s) t⟫_ℝ +
        signedCurv S (paramCurve S t s) t *
          ⟪curveAccel S (paramCurve S t s) t, unitNormal S (paramCurve S t s) t⟫_ℝ -
        signedCurv S (paramCurve S t s) t ^ 2 *
          ⟪curveVel S (paramCurve S t s) t, unitTangent S (paramCurve S t s) t⟫_ℝ ^ 2) +
      paramSignedSpeed S t s *
        arcDeriv S (fun q ↦ signedCurv S q t * ⟪curveVel S q t, unitNormal S q t⟫_ℝ *
          ⟪curveVel S q t, unitTangent S q t⟫_ℝ) (paramCurve S t s) t := by
    intro s
    set ϱ := paramCurve S t s
    have hϱ : ϱ ∈ curve S t := paramCurve_mem_curve S t s
    have hdM : HasDerivAt (fun ξ ↦ M ξ s) _ t :=
      ((hasDerivAt_paramSignedSpeed_time S t s).mul (hasDerivAt_signedCurvParam_time S t s)).mul
        (HasDerivAt.inner ℝ (hasDerivAt_curveVel_paramCurve_time S t s)
          (hasDerivAt_unitNormalParam_time S t s))
    rw [hdM.deriv]
    simp only [Pi.mul_apply, real_inner_smul_right]
    have harc_g : arcDeriv S (fun q ↦ signedCurv S q t * ⟪curveVel S q t, unitNormal S q t⟫_ℝ *
        ⟪curveVel S q t, unitTangent S q t⟫_ℝ) ϱ t =
        arcDeriv S (fun q ↦ signedCurv S q t) ϱ t * ⟪curveVel S ϱ t, unitNormal S ϱ t⟫_ℝ *
          ⟪curveVel S ϱ t, unitTangent S ϱ t⟫_ℝ +
        signedCurv S ϱ t * angularVel S ϱ t * ⟪curveVel S ϱ t, unitTangent S ϱ t⟫_ℝ +
        signedCurv S ϱ t * ⟪curveVel S ϱ t, unitNormal S ϱ t⟫_ℝ *
          (⟪unitTangent S ϱ t, arcDeriv S (fun q ↦ curveVel S q t) ϱ t⟫_ℝ +
            signedCurv S ϱ t * ⟪curveVel S ϱ t, unitNormal S ϱ t⟫_ℝ) := by
      set hu₀ := paramPreimage S ϱ t
      have hγu₀ : paramCurve S t hu₀ = ϱ := paramCurve_paramPreimage hϱ
      rw [← hγu₀, arcDeriv_paramCurve_eq_inv_smul]
      have hκ_d := hasDerivAt_arcDeriv_comp S (fun q ↦ signedCurv S q t) t hu₀ <| by
        have hfn : (fun u ↦ signedCurv S (paramCurve S t u) t) = signedCurvParam S t :=
          funext (signedCurv_paramCurve S t)
        rw [hfn]
        exact ((contDiff_signedCurvParam S).comp
          ((contDiff_const (c := t)).prodMk contDiff_id)).differentiable one_ne_zero hu₀
      have hVn_d := hasDerivAt_arcDeriv_comp S
        (fun q ↦ ⟪curveVel S q t, unitNormal S q t⟫_ℝ) t hu₀ <| by
        have hfn : (fun u ↦ ⟪curveVel S (paramCurve S t u) t,
              unitNormal S (paramCurve S t u) t⟫_ℝ) =
            fun u ↦ ⟪curveVel S (paramCurve S t u) t, unitNormalParam S t u⟫_ℝ :=
          funext fun u ↦ by rw [unitNormal_paramCurve]
        rw [hfn]
        exact (ContDiff.inner ℝ ((contDiff_curveVel_paramCurve S t).of_le (by decide))
          (((contDiff_unitNormalParam S).comp
            ((contDiff_const (c := t)).prodMk contDiff_id)).of_le
              (by decide))).differentiable one_ne_zero hu₀
      have hVτ_d := hasDerivAt_arcDeriv_comp S
        (fun q ↦ ⟪curveVel S q t, unitTangent S q t⟫_ℝ) t hu₀
        ((contDiff_curveVelTan_paramCurve S t).differentiable one_ne_zero hu₀)
      rw [hγu₀, arcDeriv_velNormal_eq_angularVel S hϱ] at hVn_d
      rw [hγu₀, arcDeriv_velTangent S hϱ] at hVτ_d
      rw [hγu₀] at hκ_d
      have hp3 : HasDerivAt (fun u ↦ signedCurv S (paramCurve S t u) t *
            ⟪curveVel S (paramCurve S t u) t, unitNormal S (paramCurve S t u) t⟫_ℝ *
            ⟪curveVel S (paramCurve S t u) t, unitTangent S (paramCurve S t u) t⟫_ℝ)
          _ hu₀ := (hκ_d.mul hVn_d).mul hVτ_d
      rw [hp3.deriv, hγu₀, smul_eq_mul]
      field_simp [paramSignedSpeed_ne_zero S t hu₀]
      simp only [Pi.mul_apply, hγu₀]
      ring
    rw [harc_g]
    dsimp only [ϱ]
    simp only [← signedCurv_paramCurve, ← unitNormal_paramCurve]
    ring
  have hcd_g : ContDiff ℝ 1 (fun s ↦
      signedCurv S (paramCurve S t s) t * ⟪curveVel S (paramCurve S t s) t,
        unitNormal S (paramCurve S t s) t⟫_ℝ *
      ⟪curveVel S (paramCurve S t s) t, unitTangent S (paramCurve S t s) t⟫_ℝ) := by
    have h1 : ContDiff ℝ 1 (fun s ↦ signedCurv S (paramCurve S t s) t) := by
      have hfn : (fun s ↦ signedCurv S (paramCurve S t s) t) = signedCurvParam S t :=
        funext (signedCurv_paramCurve S t)
      rw [hfn]
      exact (contDiff_signedCurvParam S).comp ((contDiff_const (c := t)).prodMk contDiff_id)
    have h2 : ContDiff ℝ 1 (fun s ↦ ⟪curveVel S (paramCurve S t s) t,
        unitNormal S (paramCurve S t s) t⟫_ℝ) := by
      have hfn : (fun s ↦ ⟪curveVel S (paramCurve S t s) t, unitNormal S (paramCurve S t s) t⟫_ℝ) =
          fun s ↦ ⟪curveVel S (paramCurve S t s) t, unitNormalParam S t s⟫_ℝ :=
        funext fun s ↦ by rw [unitNormal_paramCurve]
      rw [hfn]
      exact ContDiff.inner ℝ ((contDiff_curveVel_paramCurve S t).of_le (by decide))
        (((contDiff_unitNormalParam S).comp
          ((contDiff_const (c := t)).prodMk contDiff_id)).of_le (by decide))
    exact (h1.mul h2).mul (contDiff_curveVelTan_paramCurve S t)
  have hibp2 : ∫ s in (u_i t)..(u_j t),
      paramSignedSpeed S t s *
        arcDeriv S (fun q ↦ signedCurv S q t * ⟪curveVel S q t, unitNormal S q t⟫_ℝ *
          ⟪curveVel S q t, unitTangent S q t⟫_ℝ) (paramCurve S t s) t =
      signedCurv S (robotProj S r_j t) t *
          ⟪curveVel S (robotProj S r_j t) t, unitNormal S (robotProj S r_j t) t⟫_ℝ *
          ⟪curveVel S (robotProj S r_j t) t, unitTangent S (robotProj S r_j t) t⟫_ℝ -
        signedCurv S (robotProj S r_i t) t *
          ⟪curveVel S (robotProj S r_i t) t, unitNormal S (robotProj S r_i t) t⟫_ℝ *
          ⟪curveVel S (robotProj S r_i t) t, unitTangent S (robotProj S r_i t) t⟫_ℝ := by
    have hsub := integral_paramSignedSpeed_mul_arcDeriv_eq_sub S t (u_i t) (u_j t)
      (g := fun q ↦ signedCurv S q t * ⟪curveVel S q t, unitNormal S q t⟫_ℝ *
        ⟪curveVel S q t, unitTangent S q t⟫_ℝ) hcd_g
    rw [hui_pt, huj_pt] at hsub
    exact hsub
  have hc_M_deriv : Continuous (fun s ↦ deriv (fun ξ ↦ M ξ s) t) := by
    have hfd : Continuous (fun s ↦ fderiv ℝ (Function.uncurry M) (t, s) ((1 : ℝ), (0 : ℝ))) :=
      ((hM_cd.fderiv_right (m := 0) le_rfl).clm_apply
        (contDiff_const (c := ((1 : ℝ), (0 : ℝ))))).continuous.comp
        ((continuous_const (y := t)).prodMk continuous_id)
    have heq : (fun s ↦ deriv (fun ξ ↦ M ξ s) t) =
        fun s ↦ fderiv ℝ (Function.uncurry M) (t, s) ((1 : ℝ), (0 : ℝ)) := by
      funext s
      have hd := (hM_cd.differentiable one_ne_zero) (t, s)
      have hline : HasDerivAt (fun ξ : ℝ ↦ (ξ, s)) ((1 : ℝ), (0 : ℝ)) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t s)
      exact (hd.hasFDerivAt.comp_hasDerivAt t hline).deriv
    rw [heq]; exact hfd
  have hc_g_deriv : Continuous (fun s ↦ paramSignedSpeed S t s *
      arcDeriv S (fun q ↦ signedCurv S q t * ⟪curveVel S q t, unitNormal S q t⟫_ℝ *
        ⟪curveVel S q t, unitTangent S q t⟫_ℝ) (paramCurve S t s) t) := by
    have heq : (fun s ↦ paramSignedSpeed S t s *
        arcDeriv S (fun q ↦ signedCurv S q t * ⟪curveVel S q t, unitNormal S q t⟫_ℝ *
          ⟪curveVel S q t, unitTangent S q t⟫_ℝ) (paramCurve S t s) t) =
        deriv (fun s ↦ signedCurv S (paramCurve S t s) t *
          ⟪curveVel S (paramCurve S t s) t, unitNormal S (paramCurve S t s) t⟫_ℝ *
          ⟪curveVel S (paramCurve S t s) t, unitTangent S (paramCurve S t s) t⟫_ℝ) := by
      funext s
      rw [arcDeriv_paramCurve_eq_inv_smul, smul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ (paramSignedSpeed_ne_zero S t s), one_mul]
    rw [heq]
    exact hcd_g.continuous_deriv_one
  have hc_int1 : Continuous (fun s ↦ paramSignedSpeed S t s *
      (arcDeriv S (fun p ↦ angularVel S p t) (paramCurve S t s) t *
        ⟪curveVel S (paramCurve S t s) t, unitNormal S (paramCurve S t s) t⟫_ℝ -
      2 * angularVel S (paramCurve S t s) t * signedCurv S (paramCurve S t s) t *
        ⟪curveVel S (paramCurve S t s) t, unitTangent S (paramCurve S t s) t⟫_ℝ +
      signedCurv S (paramCurve S t s) t *
        ⟪curveAccel S (paramCurve S t s) t, unitNormal S (paramCurve S t s) t⟫_ℝ -
      signedCurv S (paramCurve S t s) t ^ 2 *
        ⟪curveVel S (paramCurve S t s) t, unitTangent S (paramCurve S t s) t⟫_ℝ ^ 2)) :=
    (hc_M_deriv.sub hc_g_deriv).congr fun s ↦ by dsimp only [Pi.sub_apply]; linarith [hpart_M s]
  have hint_M : ∫ s in (u_i t)..(u_j t), deriv (fun ξ ↦ M ξ s) t =
      (∫ s in (u_i t)..(u_j t), paramSignedSpeed S t s *
        (arcDeriv S (fun p ↦ angularVel S p t) (paramCurve S t s) t *
          ⟪curveVel S (paramCurve S t s) t, unitNormal S (paramCurve S t s) t⟫_ℝ -
        2 * angularVel S (paramCurve S t s) t * signedCurv S (paramCurve S t s) t *
          ⟪curveVel S (paramCurve S t s) t, unitTangent S (paramCurve S t s) t⟫_ℝ +
        signedCurv S (paramCurve S t s) t *
          ⟪curveAccel S (paramCurve S t s) t, unitNormal S (paramCurve S t s) t⟫_ℝ -
        signedCurv S (paramCurve S t s) t ^ 2 *
          ⟪curveVel S (paramCurve S t s) t, unitTangent S (paramCurve S t s) t⟫_ℝ ^ 2)) +
      (∫ s in (u_i t)..(u_j t), paramSignedSpeed S t s *
        arcDeriv S (fun q ↦ signedCurv S q t * ⟪curveVel S q t, unitNormal S q t⟫_ℝ *
          ⟪curveVel S q t, unitTangent S q t⟫_ℝ) (paramCurve S t s) t) := by
    rw [← intervalIntegral.integral_add (hc_int1.intervalIntegrable _ _)
      (hc_g_deriv.intervalIntegrable _ _)]
    congr 1; funext s; exact hpart_M s
  have hM_end : ∀ (r : ℝ → E2) (ur : ℝ), paramCurve S t ur = robotProj S r t →
      robotProjParamSpeed S r t * M t ur =
        signedCurv S (robotProj S r t) t *
            ⟪curveVel S (robotProj S r t) t, unitNormal S (robotProj S r t) t⟫_ℝ *
            projTangentialSpeed S r t -
          signedCurv S (robotProj S r t) t *
            ⟪curveVel S (robotProj S r t) t, unitNormal S (robotProj S r t) t⟫_ℝ *
            ⟪curveVel S (robotProj S r t) t, unitTangent S (robotProj S r t) t⟫_ℝ :=
    fun r ur hur ↦ by
    dsimp only [M]
    rw [← signedCurv_paramCurve, ← unitNormal_paramCurve, hur,
      ← paramSignedSpeed_paramPreimage_eq (s := ur), hur, robotProjParamSpeed]
    have hsp := paramSignedSpeed_ne_zero S t (paramPreimage S (robotProj S r t) t)
    field_simp [hsp]
  rw [hint_M, hibp2, hM_end r_j (u_j t) huj_pt, hM_end r_i (u_i t) hui_pt]
  dsimp only [curveLineIntegral, u_i, u_j]
  ring

/-- Second time derivative of signed inter-robot arc length `\frac{d^2}{dt^2} L_t[ϱ_i(t) → ϱ_j(t)]`
(`\eqref{lengh.acc}`, `tech.tex` line 680). -/
theorem thm_arcLength_second_deriv {S : MovingCurveSystem} {dMin dMax : ℝ}
    (hF : AssFocal S dMin dMax) {Δ : Set ℝ} (hΔ : IsOpen Δ) (hΔc : Δ.OrdConnected)
    {r_i r_j : ℝ → E2} (hri : IsPlanarRobot Δ r_i) (hrj : IsPlanarRobot Δ r_j)
    (hopi : ∀ t ∈ Δ, (r_i t, t) ∈ OpZone S dMin dMax)
    (hopj : ∀ t ∈ Δ, (r_j t, t) ∈ OpZone S dMin dMax)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ Δ) (ht : t ∈ Δ)
    (hdi : DifferentiableAt ℝ (deriv r_i) t) (hdj : DifferentiableAt ℝ (deriv r_j) t) :
    HasDerivAt (deriv (robotArcLength S r_i r_j t₀))
      (robotAccelTan S r_j t - robotAccelTan S r_i t +
        arcLengthLambda S r_j t - arcLengthLambda S r_i t -
        curveLineIntegral S (robotProjParamLift S r_i t₀) (robotProjParamLift S r_j t₀)
          (fun q ↦
            arcDeriv S (fun p ↦ angularVel S p t) q t *
              ⟪curveVel S q t, unitNormal S q t⟫_ℝ -
            2 * angularVel S q t * signedCurv S q t *
              ⟪curveVel S q t, unitTangent S q t⟫_ℝ +
            signedCurv S q t * ⟪curveAccel S q t, unitNormal S q t⟫_ℝ -
            signedCurv S q t ^ 2 *
              ⟪curveVel S q t, unitTangent S q t⟫_ℝ ^ 2) t) t := by
  have heq : deriv (robotArcLength S r_i r_j t₀) =ᶠ[𝓝 t]
      fun θ ↦ projTangentialSpeed S r_j θ - projTangentialSpeed S r_i θ -
        curveLineIntegral S (robotProjParamLift S r_i t₀) (robotProjParamLift S r_j t₀)
          (fun q ↦ signedCurv S q θ * ⟪curveVel S q θ, unitNormal S q θ⟫_ℝ) θ :=
    Filter.Eventually.mono (hΔ.mem_nhds ht) fun θ hθ ↦
      (thm_arcLength_deriv hF hΔ hΔc hri hrj hopi hopj ht₀ hθ).deriv
  have hstj := hasDerivAt_projTangentialSpeed hF hΔ hrj hopj ht hdj
  have hsti := hasDerivAt_projTangentialSpeed hF hΔ hri hopi ht hdi
  have hD := hasDerivAt_curveLineIntegral_curvVelNormal hF hΔ hΔc hri hrj hopi hopj ht₀ ht
  refine (((hstj.sub hsti).sub hD).congr_of_eventuallyEq heq).congr_deriv ?_
  ring

/-- Bundled Theorem of Section 1 (`\eqref{lengh}` and `\eqref{lengh.acc}`, `tech.tex` lines
674--690): first and second derivatives of `L_t[ϱ_i(t) → ϱ_j(t)]` for two planar robots in
`Z_op`. -/
theorem thm_arcLength_kinematics {S : MovingCurveSystem} {dMin dMax : ℝ}
    (hF : AssFocal S dMin dMax) {Δ : Set ℝ} (hΔ : IsOpen Δ) (hΔc : Δ.OrdConnected)
    {r_i r_j : ℝ → E2} (hri : IsPlanarRobot Δ r_i) (hrj : IsPlanarRobot Δ r_j)
    (hopi : ∀ t ∈ Δ, (r_i t, t) ∈ OpZone S dMin dMax)
    (hopj : ∀ t ∈ Δ, (r_j t, t) ∈ OpZone S dMin dMax)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Δ) :
    (∀ t ∈ Δ,
      HasDerivAt (robotArcLength S r_i r_j t₀)
        (projTangentialSpeed S r_j t - projTangentialSpeed S r_i t -
          curveLineIntegral S (robotProjParamLift S r_i t₀) (robotProjParamLift S r_j t₀)
            (fun q ↦ signedCurv S q t * ⟪curveVel S q t, unitNormal S q t⟫_ℝ) t) t) ∧
    (∀ t ∈ Δ, DifferentiableAt ℝ (deriv r_i) t → DifferentiableAt ℝ (deriv r_j) t →
      HasDerivAt (deriv (robotArcLength S r_i r_j t₀))
        (robotAccelTan S r_j t - robotAccelTan S r_i t +
          arcLengthLambda S r_j t - arcLengthLambda S r_i t -
          curveLineIntegral S (robotProjParamLift S r_i t₀) (robotProjParamLift S r_j t₀)
            (fun q ↦
              arcDeriv S (fun p ↦ angularVel S p t) q t *
                ⟪curveVel S q t, unitNormal S q t⟫_ℝ -
              2 * angularVel S q t * signedCurv S q t *
                ⟪curveVel S q t, unitTangent S q t⟫_ℝ +
              signedCurv S q t * ⟪curveAccel S q t, unitNormal S q t⟫_ℝ -
              signedCurv S q t ^ 2 *
                ⟪curveVel S q t, unitTangent S q t⟫_ℝ ^ 2) t) t) :=
  ⟨fun _ ht ↦ thm_arcLength_deriv hF hΔ hΔc hri hrj hopi hopj ht₀ ht,
   fun _ ht hdi hdj ↦ thm_arcLength_second_deriv hF hΔ hΔc hri hrj hopi hopj ht₀ ht hdi hdj⟩

/-! ### Non-Trivial Two-Robot Witness in `Z_op` -/

private lemma isPlanarRobot_paramCurve (S : MovingCurveSystem) (s : ℝ) :
    IsPlanarRobot Set.univ (fun t ↦ paramCurve S t s) := by
  have hc : ContDiff ℝ 3 (fun t ↦ paramCurve S t s) := contDiff_paramCurve_time S s
  have hc2 : ContDiff ℝ (1 + 1) (fun t ↦ paramCurve S t s) := hc.of_le (by decide)
  have hc1 : ContDiff ℝ 1 (deriv (fun t ↦ paramCurve S t s)) := hc2.deriv'
  rw [isPlanarRobot_def]
  exact IsW21Loc.of_absolutelyContinuousOnInterval_deriv
    (ContDiff.differentiable hc (by decide)).differentiableOn fun a b _ _ ↦
      hc1.contDiffOn.absolutelyContinuousOnInterval

/-- Non-degenerate operational-zone witness: two distinct boundary-tracking trajectories
`r₁(t) = paramCurve breathingCircleSystem t 0` and
`r₂(t) = paramCurve breathingCircleSystem t (P / 2)` stay in `OpZone breathingCircleSystem (-1/2) 1`
for all `t ∈ ℝ`, simultaneously satisfying every hypothesis of `thm_prrp`, `thm_supplmat`, and
`thm_arcLength_kinematics`. -/
theorem breathingCircle_twoRobots_witness :
    ∃ (r₁ r₂ : ℝ → E2),
      (∀ t : ℝ, r₁ t ≠ r₂ t) ∧
      IsPlanarRobot Set.univ r₁ ∧
      IsPlanarRobot Set.univ r₂ ∧
      (∀ t ∈ (Set.univ : Set ℝ), (r₁ t, t) ∈ OpZone breathingCircleSystem (-1 / 2) 1) ∧
      (∀ t ∈ (Set.univ : Set ℝ), (r₂ t, t) ∈ OpZone breathingCircleSystem (-1 / 2) 1) ∧
      (∀ t : ℝ, DifferentiableAt ℝ (deriv r₁) t) ∧
      (∀ t : ℝ, DifferentiableAt ℝ (deriv r₂) t) := by
  let S := breathingCircleSystem
  refine ⟨fun t ↦ paramCurve S t 0, fun t ↦ paramCurve S t (S.P / 2), ?_,
    isPlanarRobot_paramCurve S 0, isPlanarRobot_paramCurve S (S.P / 2), ?_, ?_, ?_, ?_⟩
  · intro t h
    have h0 : (0 : ℝ) ∈ Set.Ico 0 S.P := ⟨le_rfl, S.hP⟩
    have hhalf : S.P / 2 ∈ Set.Ico 0 S.P := ⟨by linarith [S.hP], by linarith [S.hP]⟩
    have heq := injOn_paramCurve S t h0 hhalf h
    linarith [S.hP]
  · intro t _
    rw [mem_opZone_iff, signedDist_eq_zero_iff.mpr (paramCurve_mem_curve S t 0)]
    norm_num
  · intro t _
    rw [mem_opZone_iff, signedDist_eq_zero_iff.mpr (paramCurve_mem_curve S t (S.P / 2))]
    norm_num
  · intro t
    exact ((contDiff_paramCurve_time S 0).of_le (by decide)).differentiable_deriv_two t
  · intro t
    exact ((contDiff_paramCurve_time S (S.P / 2)).of_le (by decide)).differentiable_deriv_two t

end Papers.arxiv_2012_13240
