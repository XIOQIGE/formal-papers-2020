module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryeongkyung Yoon, Harish S. Bhat, Braxton
   Osting, "A non-autonomous equation discovery method for time signal classification",
   arXiv:2011.11096 (v1), https://arxiv.org/abs/2011.11096v1, DOI:
   https://doi.org/10.1137/21M1405216. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_11096.AdjointODEGradient
public import Papers.arxiv_2011_11096.Dictionaries

import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Local ODE-Constrained Adjoint Gradients Without Global Lipschitz Assumptions

This module removes the global Lipschitz hypothesis from the end-to-end Theorem 2.2
formalization in `AdjointODEGradient`, extending it
to arbitrary $C^1$ dictionaries $\Xi$ (including higher-degree polynomial dictionaries such as
`polyBasisM2K2`) along any local solution family of the NAED initial value problem, under standard
Lean axioms:

1. **$C^1$ Radial Cutoff and Globally Lipschitz Localization (`radialCutoff`, `cutoffDict`)**:
   smooth cubic Hermite radial cutoff equal to $1$ on $B_R(0)$ and $0$ outside
   $\overline{B}_{R+1}(0)$,
   preserving `ContDiff ℝ 1`, `naedDictMap`, and `fderiv` on $B_R(0)$ while rendering
   `naedDictMap (cutoffDict ξ R)` globally Lipschitz on $\mathbb{R}^m$.
2. **Local Persistence and Uniqueness (`exists_local_naedSolution_family_of_contDiff`)**:
   any base solution family $h_i$ on $[0, T_i]$ persists uniquely in a neighborhood of
   $(\beta, B)$ as solutions to the untruncated $C^1$ NAED ODE without global Lipschitz bounds.
3. **Unrestricted Local Theorem 2.2**:
   full Fréchet differentiability and directional/Frobenius gradient identities with respect to
   $b$, $A$, and $(\beta, B)$ under both `(11b)` adjoint and Appendix A Lagrangian terminal
   conventions for any $C^1$ dictionary (`hasFDerivAt_localNAEDLoss_b`,
   `hasFDerivAt_localNAEDLoss_A`, `hasFDerivAt_localNAEDLoss_of_adjointTerminal`,
   `hasFDerivAt_localNAEDLoss_of_lagrangianTerminal`,
   `naed_local_directionalDeriv_loss_of_adjointTerminal`,
   `naed_local_directionalDeriv_loss_of_lagrangianTerminal`).
4. **Non-Globally-Lipschitz Degree-2 Polynomial Witness**:
   explicit witness `naed_local_adjoint_gradient_poly2_witness` on `polyBasisM2K2` proving
   `ContDiff ℝ 1`, failure of global Lipschitz continuity, local ODE persistence, and the full
   Theorem 2.2 Fréchet gradient identity.
-/

public section

namespace Papers.arxiv_2011_11096

open Filter Function MeasureTheory Metric Set
open scoped BigOperators NNReal RealInnerProductSpace Topology

/-! ### Section 1: $C^1$ Radial Cutoff and Globally Lipschitz Localization -/

private noncomputable def hermiteStep (u : ℝ) : ℝ :=
  if u ≤ 0 then 1
  else if u < 1 then 1 - 3 * u ^ 2 + 2 * u ^ 3
  else 0

private noncomputable def hermiteStepDeriv (u : ℝ) : ℝ :=
  -6 * max (min u 1) 0 + 6 * (max (min u 1) 0) ^ 2

private lemma hermiteStep_eq_one_of_nonpos {u : ℝ} (hu : u ≤ 0) : hermiteStep u = 1 := by
  simp [hermiteStep, hu]

private lemma hermiteStep_eq_zero_of_one_le {u : ℝ} (hu : 1 ≤ u) : hermiteStep u = 0 := by
  have h1 : ¬ u ≤ 0 := by linarith
  have h2 : ¬ u < 1 := not_lt.mpr hu
  simp [hermiteStep, h1, h2]

private lemma hermiteStep_eq_cubic {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    hermiteStep u = 1 - 3 * u ^ 2 + 2 * u ^ 3 := by
  simp [hermiteStep, not_le.mpr hu0, hu1]

private lemma hermiteStepDeriv_of_nonpos {u : ℝ} (hu : u ≤ 0) : hermiteStepDeriv u = 0 := by
  have hmin : min u 1 ≤ 0 := (min_le_left u 1).trans hu
  simp [hermiteStepDeriv, max_eq_right hmin]

private lemma hermiteStepDeriv_of_one_le {u : ℝ} (hu : 1 ≤ u) : hermiteStepDeriv u = 0 := by
  have hmin : min u 1 = 1 := min_eq_right hu
  simp [hermiteStepDeriv, hmin]

private lemma hermiteStepDeriv_of_Ioo {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    hermiteStepDeriv u = -6 * u + 6 * u ^ 2 := by
  have hmin : min u 1 = u := min_eq_left hu1.le
  have hmax : max u 0 = u := max_eq_left hu0.le
  simp [hermiteStepDeriv, hmin, hmax]

private lemma hasDerivAt_hermiteStep (u : ℝ) :
    HasDerivAt hermiteStep (hermiteStepDeriv u) u := by
  rcases lt_trichotomy u 0 with hu_neg | rfl | hu_pos
  · rw [hermiteStepDeriv_of_nonpos hu_neg.le]
    refine (hasDerivAt_const u (1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hu_neg] with s hs
    exact hermiteStep_eq_one_of_nonpos hs.le
  · rw [hermiteStepDeriv_of_nonpos le_rfl, hasDerivAt_iff_tendsto_slope_zero]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero' (g := fun v : ℝ ↦ 5 * |v|)
        (.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)]
        with v hv
      have hv_abs : |v| < 1 := by simpa [Real.dist_eq] using hv
      rw [zero_add, hermiteStep_eq_one_of_nonpos le_rfl]
      rcases le_or_gt v 0 with hv0 | hv0
      · rw [hermiteStep_eq_one_of_nonpos hv0, sub_self, smul_zero, norm_zero]
        positivity
      · have hv1 : v < 1 := (le_abs_self v).trans_lt hv_abs
        rw [hermiteStep_eq_cubic hv0 hv1, smul_eq_mul]
        have hval : v⁻¹ * (1 - 3 * v ^ 2 + 2 * v ^ 3 - 1) = -3 * v + 2 * v ^ 2 := by
          have hne : v ≠ 0 := hv0.ne'
          field_simp; ring
        rw [hval, Real.norm_eq_abs]
        have hv_sq : |v ^ 2| ≤ |v| := by
          rw [abs_pow, sq]
          exact mul_le_of_le_one_left (abs_nonneg v) hv_abs.le
        calc |-3 * v + 2 * v ^ 2| ≤ |-3 * v| + |2 * v ^ 2| := abs_add_le _ _
          _ = 3 * |v| + 2 * |v ^ 2| := by rw [abs_mul, abs_mul]; norm_num
          _ ≤ 3 * |v| + 2 * |v| := by gcongr
          _ = 5 * |v| := by ring
    · simpa using ((continuous_abs.tendsto (0 : ℝ)).const_mul 5).mono_left nhdsWithin_le_nhds
  · rcases lt_trichotomy u 1 with hu_lt1 | rfl | hu_gt1
    · rw [hermiteStepDeriv_of_Ioo hu_pos hu_lt1]
      have hpoly : HasDerivAt (fun s : ℝ ↦ 1 - 3 * s ^ 2 + 2 * s ^ 3) (-6 * u + 6 * u ^ 2) u := by
        have h2 := ((hasDerivAt_pow 2 u).const_mul 3).const_sub 1
        have h3 := (hasDerivAt_pow 3 u).const_mul 2
        refine (h2.add h3).congr_deriv ?_; ring
      refine hpoly.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hu_pos, hu_lt1⟩] with s hs
      exact hermiteStep_eq_cubic hs.1 hs.2
    · rw [hermiteStepDeriv_of_one_le le_rfl, hasDerivAt_iff_tendsto_slope_zero]
      refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
        squeeze_zero' (g := fun v : ℝ ↦ 5 * |v|)
          (.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)]
          with v hv
        have hv_abs : |v| < 1 := by simpa [Real.dist_eq] using hv
        rw [hermiteStep_eq_zero_of_one_le le_rfl]
        rcases le_or_gt 0 v with hv0 | hv0
        · rw [hermiteStep_eq_zero_of_one_le (by linarith), sub_self, smul_zero, norm_zero]
          positivity
        · have hv_gt : -1 < v := by linarith [(neg_le_abs v).trans_lt hv_abs]
          rw [hermiteStep_eq_cubic (by linarith) (by linarith), sub_zero, smul_eq_mul]
          have hval : v⁻¹ * (1 - 3 * (1 + v) ^ 2 + 2 * (1 + v) ^ 3) = 3 * v + 2 * v ^ 2 := by
            have hne : v ≠ 0 := hv0.ne
            field_simp; ring
          rw [hval, Real.norm_eq_abs]
          have hv_sq : |v ^ 2| ≤ |v| := by
            rw [abs_pow, sq]
            exact mul_le_of_le_one_left (abs_nonneg v) hv_abs.le
          calc |3 * v + 2 * v ^ 2| ≤ |3 * v| + |2 * v ^ 2| := abs_add_le _ _
            _ = 3 * |v| + 2 * |v ^ 2| := by rw [abs_mul, abs_mul]; norm_num
            _ ≤ 3 * |v| + 2 * |v| := by gcongr
            _ = 5 * |v| := by ring
      · simpa using ((continuous_abs.tendsto (0 : ℝ)).const_mul 5).mono_left nhdsWithin_le_nhds
    · rw [hermiteStepDeriv_of_one_le hu_gt1.le]
      refine (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hu_gt1] with s hs
      exact hermiteStep_eq_zero_of_one_le hs.le

private lemma contDiff_hermiteStep : ContDiff ℝ 1 hermiteStep := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun u ↦ (hasDerivAt_hermiteStep u).differentiableAt, ?_⟩
  have hderiv : deriv hermiteStep = hermiteStepDeriv :=
    funext fun u ↦ (hasDerivAt_hermiteStep u).deriv
  rw [hderiv]
  unfold hermiteStepDeriv
  fun_prop

/-- Smooth ($C^1$) compactly supported radial cutoff on $\mathbb{R}^m$, equal to $1$ on
$B_R(0)$ and $0$ outside $\overline{B}_{R+1}(0)$ for $R > 0$, constructed via a cubic Hermite
transition in $\|w\|^2$. -/
noncomputable def radialCutoff {m : ℕ} (R : ℝ) (w : EuclideanSpace ℝ (Fin m)) : ℝ :=
  hermiteStep ((‖w‖ ^ 2 - R ^ 2) / ((R + 1) ^ 2 - R ^ 2))

theorem radialCutoff_eq_one_of_mem_ball {m : ℕ} {R : ℝ} (hR : 0 < R)
    {w : EuclideanSpace ℝ (Fin m)} (hw : w ∈ Metric.ball 0 R) :
    radialCutoff R w = 1 := by
  rw [Metric.mem_ball, dist_zero_right] at hw
  have hden : 0 < (R + 1) ^ 2 - R ^ 2 := by nlinarith
  have hnum : ‖w‖ ^ 2 - R ^ 2 ≤ 0 := by nlinarith [norm_nonneg w]
  exact hermiteStep_eq_one_of_nonpos (div_nonpos_of_nonpos_of_nonneg hnum hden.le)

theorem radialCutoff_eq_zero_of_notMem_closedBall {m : ℕ} {R : ℝ} (hR : 0 < R)
    {w : EuclideanSpace ℝ (Fin m)} (hw : w ∉ Metric.closedBall 0 (R + 1)) :
    radialCutoff R w = 0 := by
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hw
  have hden : 0 < (R + 1) ^ 2 - R ^ 2 := by nlinarith
  have hle : (R + 1) ^ 2 - R ^ 2 ≤ ‖w‖ ^ 2 - R ^ 2 := by nlinarith
  exact hermiteStep_eq_zero_of_one_le ((one_le_div hden).mpr hle)

theorem contDiff_radialCutoff {m : ℕ} {R : ℝ} (hR : 0 < R) :
    ContDiff ℝ 1 (radialCutoff (m := m) R) := by
  have hsq : ContDiff ℝ 1 (fun w : EuclideanSpace ℝ (Fin m) ↦ ‖w‖ ^ 2) := contDiff_norm_sq ℝ
  exact contDiff_hermiteStep.comp
    ((hsq.sub contDiff_const).div contDiff_const fun _ ↦ by nlinarith)

/-- Radially truncated dictionary obtained by multiplying each dictionary function $\xi_j$ by
`radialCutoff R`. -/
noncomputable def cutoffDict {m d : ℕ} (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ) (R : ℝ)
    (j : Fin d) (w : EuclideanSpace ℝ (Fin m)) : ℝ :=
  radialCutoff R w * ξ j w

theorem cutoffDict_def {m d : ℕ} (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ) (R : ℝ)
    (j : Fin d) (w : EuclideanSpace ℝ (Fin m)) :
    cutoffDict ξ R j w = radialCutoff R w * ξ j w := by rfl

@[grind =]
theorem naedDictMap_cutoffDict_apply {m d : ℕ} (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (R : ℝ) (w : EuclideanSpace ℝ (Fin m)) (j : Fin d) :
    naedDictMap (cutoffDict ξ R) w j = radialCutoff R w * ξ j w := by rfl

private lemma naedDictMap_cutoffDict_eq_smul {m d : ℕ}
    (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ) (R : ℝ) :
    naedDictMap (cutoffDict ξ R) = fun w ↦ radialCutoff R w • naedDictMap ξ w := by
  ext w j; rfl

/-- If `naedDictMap ξ` is $C^1$ and $R > 0$, then the truncated dictionary
`naedDictMap (cutoffDict ξ R)` is also $C^1$. -/
theorem contDiff_naedDictMap_cutoffDict {m d : ℕ}
    {ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ} (hΞ : ContDiff ℝ 1 (naedDictMap ξ))
    {R : ℝ} (hR : 0 < R) :
    ContDiff ℝ 1 (naedDictMap (cutoffDict ξ R)) := by
  rw [naedDictMap_cutoffDict_eq_smul]
  exact (contDiff_radialCutoff hR).smul hΞ

/-- On the open ball $B_R(0)$ ($R > 0$), `naedDictMap (cutoffDict ξ R)` coincides identically with
`naedDictMap ξ`. -/
theorem naedDictMap_cutoffDict_eq_of_mem_ball {m d : ℕ}
    (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ) {R : ℝ} (hR : 0 < R)
    {w : EuclideanSpace ℝ (Fin m)} (hw : w ∈ Metric.ball 0 R) :
    naedDictMap (cutoffDict ξ R) w = naedDictMap ξ w := by
  ext j
  rw [naedDictMap_cutoffDict_apply, radialCutoff_eq_one_of_mem_ball hR hw, one_mul,
    naedDictMap_apply]

/-- On the open ball $B_R(0)$ ($R > 0$), the Fréchet derivative of `naedDictMap (cutoffDict ξ R)`
coincides with `fderiv ℝ (naedDictMap ξ)`. -/
theorem fderiv_naedDictMap_cutoffDict_eq_of_mem_ball {m d : ℕ}
    (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ) {R : ℝ} (hR : 0 < R)
    {w : EuclideanSpace ℝ (Fin m)} (hw : w ∈ Metric.ball 0 R) :
    fderiv ℝ (naedDictMap (cutoffDict ξ R)) w = fderiv ℝ (naedDictMap ξ) w := by
  refine Filter.EventuallyEq.fderiv_eq ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds hw] with v hv
  exact naedDictMap_cutoffDict_eq_of_mem_ball ξ hR hv

/-- Every $C^1$ dictionary truncated by `cutoffDict ξ R` ($R > 0$) is globally Lipschitz on
$\mathbb{R}^m$. -/
theorem exists_lipschitz_naedDictMap_cutoffDict {m d : ℕ}
    {ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ} (hΞ : ContDiff ℝ 1 (naedDictMap ξ))
    {R : ℝ} (hR : 0 < R) :
    ∃ L_cut : ℝ, 0 ≤ L_cut ∧
      ∀ w₁ w₂ : EuclideanSpace ℝ (Fin m),
        ‖naedDictMap (cutoffDict ξ R) w₁ - naedDictMap (cutoffDict ξ R) w₂‖ ≤
          L_cut * ‖w₁ - w₂‖ := by
  have hcut_c1 := contDiff_naedDictMap_cutoffDict hΞ hR
  have hdiff : Differentiable ℝ (naedDictMap (cutoffDict ξ R)) :=
    (contDiff_one_iff_fderiv.mp hcut_c1).1
  have hfderiv_cont : Continuous (fderiv ℝ (naedDictMap (cutoffDict ξ R))) :=
    (contDiff_one_iff_fderiv.mp hcut_c1).2
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) (R + 1)).exists_bound_of_continuousOn
    hfderiv_cont.continuousOn
  let L_cut : ℝ := max M 0
  have hL_nonneg : 0 ≤ L_cut := le_max_right M 0
  let L_nn : ℝ≥0 := ⟨L_cut, hL_nonneg⟩
  have hL_coe : (L_nn : ℝ) = L_cut := rfl
  have hbound : ∀ w : EuclideanSpace ℝ (Fin m),
      ‖fderiv ℝ (naedDictMap (cutoffDict ξ R)) w‖₊ ≤ L_nn := fun w ↦ by
    change ‖fderiv ℝ (naedDictMap (cutoffDict ξ R)) w‖ ≤ L_cut
    by_cases hw : w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) (R + 1)
    · exact (hM w hw).trans (le_max_left M 0)
    · have hev : naedDictMap (cutoffDict ξ R) =ᶠ[𝓝 w]
          fun _ ↦ (0 : EuclideanSpace ℝ (Fin d)) := by
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hw] with v hv
        ext j
        rw [naedDictMap_cutoffDict_apply, radialCutoff_eq_zero_of_notMem_closedBall hR hv,
          zero_mul, PiLp.zero_apply]
      rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]
      exact hL_nonneg
  have hlip := lipschitzWith_of_nnNorm_fderiv_le hdiff hbound
  refine ⟨L_cut, hL_nonneg, fun w₁ w₂ ↦ ?_⟩
  rw [← hL_coe]
  simpa only [dist_eq_norm] using hlip.dist_le_mul w₁ w₂

private lemma exists_bound_naedDictMap_cutoffDict {m d : ℕ}
    {ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ} (hΞ : ContDiff ℝ 1 (naedDictMap ξ))
    {R : ℝ} (hR : 0 < R) :
    ∃ M_Ξ : ℝ, 0 ≤ M_Ξ ∧
      ∀ w : EuclideanSpace ℝ (Fin m), ‖naedDictMap (cutoffDict ξ R) w‖ ≤ M_Ξ := by
  have hcont := (contDiff_naedDictMap_cutoffDict hΞ hR).continuous
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) (R + 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max M 0, le_max_right M 0, fun w ↦ ?_⟩
  by_cases hw : w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) (R + 1)
  · exact (hM w hw).trans (le_max_left M 0)
  · have hzero : naedDictMap (cutoffDict ξ R) w = 0 := by
      ext j
      rw [naedDictMap_cutoffDict_apply, radialCutoff_eq_zero_of_notMem_closedBall hR hw,
        zero_mul, PiLp.zero_apply]
    rw [hzero, norm_zero]
    exact le_max_right M 0

/-! ### Section 2: Local Persistence and Uniqueness for Any $C^1$ Dictionary -/

private lemma naed_unique_of_mem_ball_right {m n d : ℕ}
    (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ) (hΞ : ContDiff ℝ 1 (naedDictMap ξ))
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (h₀ : EuclideanSpace ℝ (Fin m))
    {R T : ℝ} (hR : 0 < R) (hT : 0 ≤ T)
    {h h' : ℝ → EuclideanSpace ℝ (Fin m)}
    (hh : IsNAEDSolutionOn ξ β B x h₀ (Icc 0 T) h)
    (hh_ball : ∀ t ∈ Icc 0 T, h t ∈ Metric.ball 0 R)
    (hh' : IsNAEDSolutionOn ξ β B x h₀ (Icc 0 T) h') :
    EqOn h' h (Icc 0 T) := by
  obtain ⟨L_R, hL_R, hlip_R⟩ :=
    exists_lipschitz_naedDictMap_cutoffDict hΞ (by positivity : 0 < R + 1)
  let K : Set (EuclideanSpace ℝ (Fin m)) := Metric.closedBall 0 R
  have hK_lip : ∀ u ∈ K, ∀ v ∈ K, ‖naedDictMap ξ u - naedDictMap ξ v‖ ≤ L_R * ‖u - v‖ := by
    intro u hu v hv
    have hu' : u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) (R + 1) :=
      Metric.closedBall_subset_ball (by linarith) hu
    have hv' : v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) (R + 1) :=
      Metric.closedBall_subset_ball (by linarith) hv
    rw [← naedDictMap_cutoffDict_eq_of_mem_ball ξ (by positivity) hu',
      ← naedDictMap_cutoffDict_eq_of_mem_ball ξ (by positivity) hv']
    exact hlip_R u v
  have hvf_lip : ∀ t : ℝ,
      LipschitzOnWith ⟨L_R * ‖β‖, mul_nonneg hL_R (norm_nonneg β)⟩
        (fun w ↦ naedVectorField ξ β B w (x t)) K := fun t ↦ by
    refine LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_
    simp only [dist_eq_norm, naedVectorField_sub_same_input]
    calc ‖β (naedDictMap ξ u - naedDictMap ξ v)‖
        ≤ ‖β‖ * ‖naedDictMap ξ u - naedDictMap ξ v‖ := β.le_opNorm _
      _ ≤ ‖β‖ * (L_R * ‖u - v‖) := mul_le_mul_of_nonneg_left (hK_lip u hu v hv) (norm_nonneg β)
      _ = L_R * ‖β‖ * ‖u - v‖ := by ring
  have hh_in_K : ∀ t ∈ Icc 0 T, h t ∈ K := fun t ht ↦ Metric.ball_subset_closedBall (hh_ball t ht)
  have h_loc_unique : ∀ t₁ ∈ Icc 0 T, (∀ s ∈ Ico 0 t₁, h' s ∈ K) → EqOn h' h (Icc 0 t₁) := by
    intro t₁ ht₁ hh'_K
    have hsub : Icc 0 t₁ ⊆ Icc 0 T := Icc_subset_Icc_right ht₁.2
    refine ODE_solution_unique_of_mem_Icc_right
      (v := fun t w ↦ naedVectorField ξ β B w (x t)) (s := fun _ ↦ K)
      (K := ⟨L_R * ‖β‖, mul_nonneg hL_R (norm_nonneg β)⟩)
      (fun t _ ↦ hvf_lip t)
      (hh'.continuousOn.mono hsub)
      (fun t ht ↦ ((hh'.hasDerivWithinAt t (hsub (Ico_subset_Icc_self ht))).mono hsub)
        |>.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
      hh'_K
      (hh.continuousOn.mono hsub)
      (fun t ht ↦ ((hh.hasDerivWithinAt t (hsub (Ico_subset_Icc_self ht))).mono hsub)
        |>.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
      (fun t ht ↦ hh_in_K t (hsub (Ico_subset_Icc_self ht)))
      (hh'.init.trans hh.init.symm)
  let S : Set ℝ := (fun t ↦ ‖h' t‖) ⁻¹' Ici R ∩ Icc 0 T
  by_cases hS : S.Nonempty
  · exfalso
    have hS_closed : IsClosed S := by
      have hcont : ContinuousOn (fun t ↦ ‖h' t‖) (Icc 0 T) := hh'.continuousOn.norm
      dsimp only [S]; rw [Set.inter_comm]
      exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.2.1⟩
    have ht_mem : sInf S ∈ S := hS_closed.csInf_mem hS hS_bdd
    have ht_Icc : sInf S ∈ Icc 0 T := ht_mem.2
    have h_before : ∀ s ∈ Ico 0 (sInf S), h' s ∈ K := fun s hs ↦ by
      have hs_not : s ∉ S := notMem_of_lt_csInf hs.2 hS_bdd
      have hs_Icc : s ∈ Icc 0 T := ⟨hs.1, hs.2.le.trans ht_Icc.2⟩
      have hs_lt : ‖h' s‖ < R := by
        by_contra hge; exact hs_not ⟨not_lt.mp hge, hs_Icc⟩
      exact mem_closedBall_iff_norm.mpr (by simpa using hs_lt.le)
    have heq : h' (sInf S) = h (sInf S) :=
      h_loc_unique (sInf S) ht_Icc h_before ⟨ht_Icc.1, le_rfl⟩
    have h_ge : R ≤ ‖h' (sInf S)‖ := ht_mem.1
    have h_lt : ‖h (sInf S)‖ < R := by
      simpa [Metric.mem_ball, dist_zero_right] using hh_ball (sInf S) ht_Icc
    linarith [heq ▸ h_ge]
  · rw [not_nonempty_iff_eq_empty] at hS
    refine h_loc_unique T ⟨hT, le_rfl⟩ fun s hs ↦ ?_
    have hs_lt : ‖h' s‖ < R := by
      by_contra hge
      have : s ∈ S := ⟨not_lt.mp hge, Ico_subset_Icc_self hs⟩
      rw [hS] at this; exact this
    exact mem_closedBall_iff_norm.mpr (by simpa using hs_lt.le)

private lemma eventually_naedTrajectory_cutoff_sub_lt {m n d : ℕ}
    {ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ} (hΞ : ContDiff ℝ 1 (naedDictMap ξ))
    {R : ℝ} (hR : 0 < R)
    {L_cut : ℝ} (hL : 0 ≤ L_cut)
    (hLip : ∀ w₁ w₂, ‖naedDictMap (cutoffDict ξ R) w₁ - naedDictMap (cutoffDict ξ R) w₂‖ ≤
      L_cut * ‖w₁ - w₂‖)
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h₀ : EuclideanSpace ℝ (Fin m)) {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : Continuous x)
    {T : ℝ} (hT : 0 ≤ T) :
    ∀ᶠ p in 𝓝 (β, B), ∀ t ∈ Icc 0 T,
      ‖naedTrajectory (naedDictMap (cutoffDict ξ R)) p.1 p.2 h₀ x t -
        naedTrajectory (naedDictMap (cutoffDict ξ R)) β B h₀ x t‖ < 1 := by
  obtain ⟨M_Ξ, hM_Ξ_nonneg, hM_Ξ⟩ := exists_bound_naedDictMap_cutoffDict hΞ hR
  let Ξ_cut := naedDictMap (cutoffDict ξ R)
  have hS1_nonneg : 0 ≤ signalL1Norm T x := signalL1Norm_nonneg hT x
  have h_fac_pos : 0 < M_Ξ * T + signalL1Norm T x + 1 := by
    linarith [mul_nonneg hM_Ξ_nonneg hT, hS1_nonneg]
  let C_p : ℝ := (M_Ξ * T + signalL1Norm T x + 1) * Real.exp (L_cut * ‖β‖ * T)
  have hC_pos : 0 < C_p := mul_pos h_fac_pos (Real.exp_pos _)
  let δ : ℝ := 1 / C_p
  have hδ_pos : 0 < δ := by positivity
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds (β, B) hδ_pos) fun p hp t ht ↦ ?_
  have hp_lt : ‖p - (β, B)‖ < δ := by rwa [Metric.mem_ball, dist_eq_norm] at hp
  have hp1_le : ‖p.1 - β‖ ≤ ‖p - (β, B)‖ := norm_fst_le (p - (β, B))
  have hp2_le : ‖p.2 - B‖ ≤ ‖p - (β, B)‖ := norm_snd_le (p - (β, B))
  have hφ_lip := lipschitzWith_naedDrift hL hLip β
  have hψ_lip := lipschitzWith_naedDrift hL hLip p.1
  have hpert : ∀ w : EuclideanSpace ℝ (Fin m),
      ‖p.1 (Ξ_cut w) - β (Ξ_cut w)‖ ≤ ‖p - (β, B)‖ * M_Ξ := fun w ↦ by
    have heq : p.1 (Ξ_cut w) - β (Ξ_cut w) = (p.1 - β) (Ξ_cut w) := rfl
    rw [heq]
    exact ((p.1 - β).le_opNorm _).trans
      (mul_le_mul hp1_le (hM_Ξ w) (norm_nonneg _) (norm_nonneg _))
  have hw_bound : ∀ s ∈ Icc 0 T,
      ‖(integratedForcingPath p.2 x s - integratedForcingPath p.2 x 0) -
        (integratedForcingPath B x s - integratedForcingPath B x 0)‖ ≤
        ‖p - (β, B)‖ * signalL1Norm T x := fun s hs ↦ by
    rw [integratedForcingPath_zero, integratedForcingPath_zero, sub_zero, sub_zero,
      integratedForcingPath_def, integratedForcingPath_def]
    have hi1 : IntervalIntegrable (fun τ ↦ p.2 (x τ)) volume 0 s :=
      (p.2.continuous.comp hx).intervalIntegrable 0 s
    have hi2 : IntervalIntegrable (fun τ ↦ B (x τ)) volume 0 s :=
      (B.continuous.comp hx).intervalIntegrable 0 s
    have hinorm : IntervalIntegrable (fun τ ↦ ‖p.2 - B‖ * ‖x τ‖) volume 0 s :=
      (hx.norm.const_mul ‖p.2 - B‖).intervalIntegrable 0 s
    rw [← intervalIntegral.integral_sub hi1 hi2]
    have hcongr : (fun τ ↦ p.2 (x τ) - B (x τ)) = fun τ ↦ (p.2 - B) (x τ) := by
      ext τ; simp
    rw [hcongr]
    calc ‖∫ τ in (0 : ℝ)..s, (p.2 - B) (x τ)‖
        ≤ ∫ τ in (0 : ℝ)..s, ‖p.2 - B‖ * ‖x τ‖ :=
          intervalIntegral.norm_integral_le_of_norm_le hs.1
            (.of_forall fun τ _ ↦ (p.2 - B).le_opNorm (x τ)) hinorm
      _ = ‖p.2 - B‖ * signalL1Norm s x := by
          rw [intervalIntegral.integral_const_mul, signalL1Norm_def]
      _ ≤ ‖p - (β, B)‖ * signalL1Norm T x :=
          mul_le_mul hp2_le (signalL1Norm_mono_horizon hs.2 hx) (signalL1Norm_nonneg hs.1 x)
            (norm_nonneg _)
  have hgron' := ProbabilityTheory.norm_pathwiseFlow_sub_le
    (T := T) (δ_φ := ‖p - (β, B)‖ * M_Ξ) (δ_w := ‖p - (β, B)‖ * signalL1Norm T x)
    (mul_nonneg (norm_nonneg _) hM_Ξ_nonneg) hφ_lip hψ_lip
    (fun w ↦ by simpa only [norm_sub_rev] using hpert w)
    (continuous_integratedForcingPath B hx) (continuous_integratedForcingPath p.2 hx)
    (fun s hs ↦ by simpa only [norm_sub_rev] using hw_bound s hs) h₀ h₀ ht
  rw [norm_sub_rev] at hgron'
  have hK1_coe : ((⟨L_cut * ‖β‖, mul_nonneg hL (norm_nonneg β)⟩ : ℝ≥0) : ℝ) = L_cut * ‖β‖ := rfl
  have hexp_base : Real.exp (L_cut * ‖β‖ * t) ≤ Real.exp (L_cut * ‖β‖ * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hL (norm_nonneg _)))
  simp_rw [naedTrajectory_def]
  calc ‖ProbabilityTheory.pathwiseFlow (fun w ↦ p.1 (Ξ_cut w)) (integratedForcingPath p.2 x)
          h₀ t -
        ProbabilityTheory.pathwiseFlow (fun w ↦ β (Ξ_cut w)) (integratedForcingPath B x)
          h₀ t‖
      ≤ (‖h₀ - h₀‖ + ‖p - (β, B)‖ * M_Ξ * T + ‖p - (β, B)‖ * signalL1Norm T x) *
          Real.exp (L_cut * ‖β‖ * t) := by
        rw [← hK1_coe]; exact hgron'
    _ ≤ ‖p - (β, B)‖ * C_p := by
        rw [sub_self, norm_zero, zero_add]
        have h1 : ‖p - (β, B)‖ * M_Ξ * T + ‖p - (β, B)‖ * signalL1Norm T x ≤
            ‖p - (β, B)‖ * (M_Ξ * T + signalL1Norm T x + 1) := by
          nlinarith [norm_nonneg (p - (β, B))]
        calc (‖p - (β, B)‖ * M_Ξ * T + ‖p - (β, B)‖ * signalL1Norm T x) *
              Real.exp (L_cut * ‖β‖ * t)
            ≤ (‖p - (β, B)‖ * (M_Ξ * T + signalL1Norm T x + 1)) * Real.exp (L_cut * ‖β‖ * T) :=
              mul_le_mul h1 hexp_base (Real.exp_pos _).le (mul_nonneg (norm_nonneg _) h_fac_pos.le)
          _ = ‖p - (β, B)‖ * C_p := by dsimp [C_p]; ring
    _ < δ * C_p := mul_lt_mul_of_pos_right hp_lt hC_pos
    _ = 1 := by dsimp [δ]; field_simp

/-- **Local Persistence and Uniqueness for Any $C^1$ Dictionary**: given any $C^1$ dictionary
$\Xi = \mathrm{naedDictMap}\ \xi$, continuous forcing signals $x_i$, horizons $T_i \ge 0$, and
base solutions $h_i$ solving `IsNAEDSolutionOn ξ β B (x i) h₀ (Icc 0 (T i)) (h i)`, there
exist $R > 0$ and $L_{\mathrm{cut}} \ge 0$ such that the truncated trajectories
$H(p, i) = \mathrm{naedTrajectory}\ (\mathrm{naedDictMap}\ (\mathrm{cutoffDict}\ \xi\ R))\ p.1\
p.2\ h_0\ (x_i)$ agree with $h_i$ at $(\beta, B)$ and, for all $p$ in a neighborhood of
$(\beta, B)$, stay inside $B_R(0)$ on $[0, T_i]$, solve the untruncated ODE
`IsNAEDSolutionOn ξ p.1 p.2 (x i) h₀ (Icc 0 (T i)) (H p i)`, and are locally unique on
$[0, T_i]$. -/
theorem exists_local_naedSolution_family_of_contDiff {m n d N : ℕ}
    {ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ} (hΞ : ContDiff ℝ 1 (naedDictMap ξ))
    (h₀ : EuclideanSpace ℝ (Fin m)) (x : Fin N → ℝ → EuclideanSpace ℝ (Fin n))
    (hx : ∀ i : Fin N, Continuous (x i)) (T : Fin N → ℝ) (hT : ∀ i : Fin N, 0 ≤ T i)
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h : Fin N → ℝ → EuclideanSpace ℝ (Fin m))
    (hh : ∀ i : Fin N, IsNAEDSolutionOn ξ β B (x i) h₀ (Icc 0 (T i)) (h i)) :
    ∃ R > 0, ∃ L_cut ≥ 0,
      (∀ w₁ w₂, ‖naedDictMap (cutoffDict ξ R) w₁ - naedDictMap (cutoffDict ξ R) w₂‖ ≤
        L_cut * ‖w₁ - w₂‖) ∧
      (∀ i : Fin N,
        EqOn (naedTrajectory (naedDictMap (cutoffDict ξ R)) β B h₀ (x i)) (h i) (Icc 0 (T i))) ∧
      ∀ᶠ p in 𝓝 (β, B), ∀ i : Fin N,
        (∀ t ∈ Icc 0 (T i),
          naedTrajectory (naedDictMap (cutoffDict ξ R)) p.1 p.2 h₀ (x i) t ∈ Metric.ball 0 R) ∧
        IsNAEDSolutionOn ξ p.1 p.2 (x i) h₀ (Icc 0 (T i))
          (naedTrajectory (naedDictMap (cutoffDict ξ R)) p.1 p.2 h₀ (x i)) ∧
        ∀ h' : ℝ → EuclideanSpace ℝ (Fin m),
          IsNAEDSolutionOn ξ p.1 p.2 (x i) h₀ (Icc 0 (T i)) h' →
            EqOn h' (naedTrajectory (naedDictMap (cutoffDict ξ R)) p.1 p.2 h₀ (x i)) (Icc 0 (T i))
              := by
  have hM : ∀ i : Fin N, ∃ M_i : ℝ, ∀ t ∈ Icc 0 (T i), ‖h i t‖ ≤ M_i := fun i ↦
    (isCompact_Icc (a := 0) (b := T i)).exists_bound_of_continuousOn (hh i).continuousOn
  choose M hM_bound using hM
  let R : ℝ := 1 + ∑ i : Fin N, max (M i) 0
  have hR_pos : 0 < R := by
    have hsum_nonneg : 0 ≤ ∑ i : Fin N, max (M i) 0 :=
      Finset.sum_nonneg fun i _ ↦ le_max_right _ _
    linarith
  have hh_lt_R1 : ∀ i : Fin N, ∀ t ∈ Icc 0 (T i), ‖h i t‖ ≤ R - 1 := fun i t ht ↦ by
    have h1 : ‖h i t‖ ≤ max (M i) 0 := (hM_bound i t ht).trans (le_max_left _ _)
    have h2 : max (M i) 0 ≤ ∑ j : Fin N, max (M j) 0 :=
      Finset.single_le_sum (fun j _ ↦ le_max_right (M j) 0) (Finset.mem_univ i)
    linarith
  obtain ⟨L_cut, hL_cut, hLip_cut⟩ := exists_lipschitz_naedDictMap_cutoffDict hΞ hR_pos
  have hh_cut_sol : ∀ i : Fin N,
      IsNAEDSolutionOn (cutoffDict ξ R) β B (x i) h₀ (Icc 0 (T i)) (h i) := fun i ↦ by
    refine IsNAEDSolutionOn.of_hasDerivWithinAt (hh i).init fun t ht ↦ ?_
    have ht_ball : h i t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) R := by
      rw [Metric.mem_ball, dist_zero_right]
      linarith [hh_lt_R1 i t ht]
    have hvf : naedVectorField (cutoffDict ξ R) β B (h i t) (x i t) =
        naedVectorField ξ β B (h i t) (x i t) := by
      simp [naedVectorField_def, naedDictMap_cutoffDict_eq_of_mem_ball ξ hR_pos ht_ball]
    rw [hvf]
    exact (hh i).hasDerivWithinAt t ht
  have h_base_eq : ∀ i : Fin N,
      EqOn (naedTrajectory (naedDictMap (cutoffDict ξ R)) β B h₀ (x i)) (h i) (Icc 0 (T i)) :=
    fun i ↦ (eqOn_naedTrajectory_of_isNAEDSolutionOn (cutoffDict ξ R) hL_cut (hT i) hLip_cut
      β B h₀ (hx i) (hh_cut_sol i)).symm
  have h_ev_all : ∀ᶠ p in 𝓝 (β, B), ∀ i : Fin N, ∀ t ∈ Icc 0 (T i),
      ‖naedTrajectory (naedDictMap (cutoffDict ξ R)) p.1 p.2 h₀ (x i) t -
        naedTrajectory (naedDictMap (cutoffDict ξ R)) β B h₀ (x i) t‖ < 1 :=
    Filter.eventually_all.mpr fun i ↦
      eventually_naedTrajectory_cutoff_sub_lt hΞ hR_pos hL_cut hLip_cut β B h₀ (hx i) (hT i)
  refine ⟨R, hR_pos, L_cut, hL_cut, hLip_cut, h_base_eq, ?_⟩
  filter_upwards [h_ev_all] with p hp i
  have hp_ball : ∀ t ∈ Icc 0 (T i),
      naedTrajectory (naedDictMap (cutoffDict ξ R)) p.1 p.2 h₀ (x i) t ∈ Metric.ball 0 R :=
    fun t ht ↦ by
    rw [Metric.mem_ball, dist_zero_right]
    have hdiff := hp i t ht
    have hbase := h_base_eq i ht
    have hnorm_base : ‖naedTrajectory (naedDictMap (cutoffDict ξ R)) β B h₀ (x i) t‖ ≤ R - 1 := by
      rw [hbase]; exact hh_lt_R1 i t ht
    calc ‖naedTrajectory (naedDictMap (cutoffDict ξ R)) p.1 p.2 h₀ (x i) t‖
        = ‖(naedTrajectory (naedDictMap (cutoffDict ξ R)) p.1 p.2 h₀ (x i) t -
              naedTrajectory (naedDictMap (cutoffDict ξ R)) β B h₀ (x i) t) +
            naedTrajectory (naedDictMap (cutoffDict ξ R)) β B h₀ (x i) t‖ := by
          rw [sub_add_cancel]
      _ ≤ ‖naedTrajectory (naedDictMap (cutoffDict ξ R)) p.1 p.2 h₀ (x i) t -
              naedTrajectory (naedDictMap (cutoffDict ξ R)) β B h₀ (x i) t‖ +
            ‖naedTrajectory (naedDictMap (cutoffDict ξ R)) β B h₀ (x i) t‖ := norm_add_le _ _
      _ < 1 + (R - 1) := by linarith
      _ = R := by ring
  have hp_sol_cut := isNAEDSolutionOn_naedTrajectory (cutoffDict ξ R) hL_cut (hT i) hLip_cut
    p.1 p.2 h₀ (hx i)
  have hp_sol : IsNAEDSolutionOn ξ p.1 p.2 (x i) h₀ (Icc 0 (T i))
      (naedTrajectory (naedDictMap (cutoffDict ξ R)) p.1 p.2 h₀ (x i)) := by
    refine IsNAEDSolutionOn.of_hasDerivWithinAt hp_sol_cut.init fun t ht ↦ ?_
    have hvf : naedVectorField ξ p.1 p.2
          (naedTrajectory (naedDictMap (cutoffDict ξ R)) p.1 p.2 h₀ (x i) t) (x i t) =
        naedVectorField (cutoffDict ξ R) p.1 p.2
          (naedTrajectory (naedDictMap (cutoffDict ξ R)) p.1 p.2 h₀ (x i) t) (x i t) := by
      simp [naedVectorField_def, naedDictMap_cutoffDict_eq_of_mem_ball ξ hR_pos (hp_ball t ht)]
    rw [hvf]
    exact hp_sol_cut.hasDerivWithinAt t ht
  exact ⟨hp_ball, hp_sol, fun h' hh' ↦
    naed_unique_of_mem_ball_right ξ hΞ p.1 p.2 (x i) h₀ hR_pos (hT i) hp_sol hp_ball hh'⟩

/-! ### Section 3: Unrestricted Local Theorem 2.2 Without Global Lipschitz -/

/-- **Local Theorem 2.2 Bias Gradient**: for any NAED solution family $h_i$ on
$[0, T_i]$ (no global Lipschitz hypothesis required), the Fréchet derivative of $b' \mapsto
\mathrm{naedLoss}\ y\ A\ b'\ (fun\ i \mapsto h\ i\ (T\ i))$ at $b$ is represented by
`naedGradB`. -/
theorem hasFDerivAt_localNAEDLoss_b {m n d N : ℕ} {Y : Type*} [Fintype Y]
    (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (y : Fin N → EuclideanSpace ℝ Y) (hy : ∀ i : Fin N, ∑ j : Y, y i j = 1)
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ Y) (b : EuclideanSpace ℝ Y)
    (h₀ : EuclideanSpace ℝ (Fin m)) (x : Fin N → ℝ → EuclideanSpace ℝ (Fin n)) (T : Fin N → ℝ)
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h : Fin N → ℝ → EuclideanSpace ℝ (Fin m))
    (hh : ∀ i : Fin N, IsNAEDSolutionOn ξ β B (x i) h₀ (Icc 0 (T i)) (h i)) :
    HasFDerivAt (fun b' : EuclideanSpace ℝ Y ↦ naedLoss y A b' (fun i ↦ h i (T i)))
      (innerSL ℝ (naedGradB y A b (fun i ↦ h i (T i)))) b ∧
      ∀ i : Fin N, IsNAEDSolutionOn ξ β B (x i) h₀ (Icc 0 (T i)) (h i) :=
  ⟨hasFDerivAt_naedLoss_b y A b _ hy, hh⟩

/-- **Local Theorem 2.2 Readout Matrix Gradient**: for any NAED solution family
$h_i$ on $[0, T_i]$ (no global Lipschitz hypothesis required), the Fréchet derivative of $A' \mapsto
\mathrm{naedLoss}\ y\ A'\ b\ (fun\ i \mapsto h\ i\ (T\ i))$ at $A$ is `naedLossFDerivA`. -/
theorem hasFDerivAt_localNAEDLoss_A {m n d N : ℕ} {Y : Type*} [Fintype Y]
    (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ)
    (y : Fin N → EuclideanSpace ℝ Y) (hy : ∀ i : Fin N, ∑ j : Y, y i j = 1)
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ Y) (b : EuclideanSpace ℝ Y)
    (h₀ : EuclideanSpace ℝ (Fin m)) (x : Fin N → ℝ → EuclideanSpace ℝ (Fin n)) (T : Fin N → ℝ)
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (h : Fin N → ℝ → EuclideanSpace ℝ (Fin m))
    (hh : ∀ i : Fin N, IsNAEDSolutionOn ξ β B (x i) h₀ (Icc 0 (T i)) (h i)) :
    HasFDerivAt (fun A' : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ Y ↦
        naedLoss y A' b (fun i ↦ h i (T i)))
      (naedLossFDerivA y A b (fun i ↦ h i (T i))) A ∧
      ∀ i : Fin N, IsNAEDSolutionOn ξ β B (x i) h₀ (Icc 0 (T i)) (h i) :=
  ⟨hasFDerivAt_naedLoss_A y A b _ hy, hh⟩

/-- Clamping `t` into `[0, T]` turns any `ContinuousOn h (Icc 0 T)` trajectory into a globally
continuous extension on `ℝ` agreeing with `h` on `Icc 0 T`. -/
private lemma continuous_clampIcc {E : Type*} [TopologicalSpace E] {h : ℝ → E} {T : ℝ}
    (hT : 0 ≤ T) (hh : ContinuousOn h (Icc 0 T)) :
    Continuous (fun t : ℝ ↦ h (max 0 (min t T))) :=
  hh.comp_continuous ((continuous_const).max (continuous_id.min continuous_const))
    fun t ↦ ⟨le_max_left 0 _, max_le hT (min_le_right t T)⟩

/-- Canonical adjoint trajectory for a base solution `h_i` continuous on `[0, T_i]` solves
`IsNAEDAdjointSolutionOn ξ β h_i T_i lam_T (Icc 0 T_i)` on `[0, T_i]`. -/
theorem isNAEDAdjointSolutionOn_naedAdjointTrajectory_clamp {m d : ℕ}
    {ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ} (hΞ : ContDiff ℝ 1 (naedDictMap ξ))
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    {h_i : ℝ → EuclideanSpace ℝ (Fin m)} {T_i : ℝ} (hT : 0 ≤ T_i)
    (hh_cont : ContinuousOn h_i (Icc 0 T_i)) (lam_T : EuclideanSpace ℝ (Fin m)) :
    IsNAEDAdjointSolutionOn ξ β h_i T_i lam_T (Icc 0 T_i)
      (naedAdjointTrajectory ξ β (fun t ↦ h_i (max 0 (min t T_i))) T_i lam_T) := by
  have hsol_ext := isNAEDAdjointSolutionOn_naedAdjointTrajectory hΞ β
    (continuous_clampIcc hT hh_cont) T_i lam_T
  rw [uIcc_of_le hT] at hsol_ext
  refine IsNAEDAdjointSolutionOn.of_hasDerivWithinAt hsol_ext.terminal fun t ht ↦ ?_
  have hclamp : max 0 (min t T_i) = t := by rw [min_eq_left ht.2, max_eq_right ht.1]
  simpa only [hclamp] using hsol_ext.hasDerivWithinAt t ht

/-- **Local Theorem 2.2 for Any Adjoint Solution `lam` (No Global Lipschitz)**:
for any $C^1$ dictionary $\Xi$, probability-simplex labels, continuous $x_i$, horizons $T_i \ge 0$,
any local forward solution family $H$ near $(\beta, B)$, and any `lam` solving the `(11a)`–`(11b)`
adjoint equation along $H(\beta, B)$ on $[0, T_i]$, the joint loss $p \mapsto J(H(p)(T))$ is
Fréchet differentiable at $(\beta, B)$ with derivative
`naedLossFDerivBetaBAdj ξ (H (β, B)) lam x T`. -/
theorem hasFDerivAt_localNAEDLoss_of_adjointSolution {m n d N : ℕ} {Y : Type*} [Fintype Y]
    (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ) (hΞ : ContDiff ℝ 1 (naedDictMap ξ))
    (y : Fin N → EuclideanSpace ℝ Y) (hy : ∀ i : Fin N, ∑ j : Y, y i j = 1)
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ Y) (b : EuclideanSpace ℝ Y)
    (h₀ : EuclideanSpace ℝ (Fin m)) (x : Fin N → ℝ → EuclideanSpace ℝ (Fin n))
    (hx : ∀ i : Fin N, Continuous (x i)) (T : Fin N → ℝ) (hT : ∀ i : Fin N, 0 ≤ T i)
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (H : ((EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)) ×
        (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))) →
      Fin N → ℝ → EuclideanSpace ℝ (Fin m))
    (hH : ∀ᶠ p in 𝓝 (β, B),
      ∀ i : Fin N, IsNAEDSolutionOn ξ p.1 p.2 (x i) h₀ (Icc 0 (T i)) (H p i))
    (lam : Fin N → ℝ → EuclideanSpace ℝ (Fin m))
    (hlam : ∀ i : Fin N, IsNAEDAdjointSolutionOn ξ β (H (β, B) i) (T i)
      (naedAdjointTerminal N (y i) A b (H (β, B) i (T i))) (Icc 0 (T i)) (lam i)) :
    HasFDerivAt
      (fun p : (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)) ×
          (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) ↦
        naedLoss y A b (fun i ↦ H p i (T i)))
      (naedLossFDerivBetaBAdj ξ (H (β, B)) lam x T) (β, B) := by
  have hh_base : ∀ i : Fin N,
      IsNAEDSolutionOn ξ β B (x i) h₀ (Icc 0 (T i)) (H (β, B) i) := hH.self_of_nhds
  obtain ⟨R, hR, L_cut, hL_cut, hLip_cut, hBase_eq, hPersist⟩ :=
    exists_local_naedSolution_family_of_contDiff hΞ h₀ x hx T hT β B (H (β, B)) hh_base
  let ξ_cut := cutoffDict ξ R
  let h_cut := fun i : Fin N ↦ naedTrajectory (naedDictMap ξ_cut) β B h₀ (x i)
  let lam_cut := fun i : Fin N ↦
    naedAdjointTrajectory ξ_cut β (h_cut i) (T i)
      (naedAdjointTerminal N (y i) A b (h_cut i (T i)))
  have hcut_c1 := contDiff_naedDictMap_cutoffDict hΞ hR
  have hfd_cut := hasFDerivAt_naedODEConstrainedLoss_of_adjointTerminal
    ξ_cut hcut_c1 hL_cut hLip_cut y hy A b h₀ x hx T hT β B
  have h_ev_loss :
      (fun p : (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)) ×
          (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) ↦
        naedLoss y A b (fun i ↦ H p i (T i))) =ᶠ[𝓝 (β, B)]
      (fun p ↦ naedODEConstrainedLoss ξ_cut y A b h₀ x T p.1 p.2) := by
    filter_upwards [hH, hPersist] with p hp_H hp_pers
    rw [naedODEConstrainedLoss_def]
    exact congrArg (naedLoss y A b)
      (funext fun i ↦ (hp_pers i).2.2 (H p i) (hp_H i) ⟨hT i, le_rfl⟩)
  have h_lam_eq : ∀ i : Fin N, EqOn (lam i) (lam_cut i) (uIcc 0 (T i)) := fun i ↦ by
    have hh_cut_cont : Continuous (h_cut i) := continuous_iff_continuousAt.mpr fun u ↦
      (hasDerivAt_naedTrajectory ξ_cut hL_cut hLip_cut β B h₀ (hx i) u).continuousAt
    have h_lam_cut_sol : IsNAEDAdjointSolutionOn ξ_cut β (h_cut i) (T i)
        (naedAdjointTerminal N (y i) A b (h_cut i (T i))) (uIcc 0 (T i)) (lam i) := by
      have hTi_mem : T i ∈ Icc 0 (T i) := ⟨hT i, le_rfl⟩
      have hTi_eq : h_cut i (T i) = H (β, B) i (T i) := hBase_eq i hTi_mem
      refine IsNAEDAdjointSolutionOn.of_hasDerivWithinAt
        (by rw [(hlam i).terminal, hTi_eq]) fun t ht ↦ ?_
      rw [uIcc_of_le (hT i)] at ht
      have ht_ball : h_cut i t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) R :=
        (hPersist.self_of_nhds i).1 t ht
      have ht_eq : h_cut i t = H (β, B) i t := hBase_eq i ht
      have hfderiv : fderiv ℝ (naedDictMap ξ_cut) (h_cut i t) =
          fderiv ℝ (naedDictMap ξ) (H (β, B) i t) := by
        rw [fderiv_naedDictMap_cutoffDict_eq_of_mem_ball ξ hR ht_ball, ht_eq]
      have hvf : naedAdjointVectorField ξ_cut β (h_cut i t) (lam i t) =
          naedAdjointVectorField ξ β (H (β, B) i t) (lam i t) := by
        rw [naedAdjointVectorField_def, naedAdjointVectorField_def, hfderiv]
      rw [hvf, uIcc_of_le (hT i)]
      exact (hlam i).hasDerivWithinAt t ht
    exact eqOn_naedAdjointTrajectory_of_isNAEDAdjointSolutionOn hcut_c1 β hh_cut_cont (T i) _
      h_lam_cut_sol
  have h_fderiv_eq : naedLossFDerivBetaBAdj ξ_cut h_cut lam_cut x T =
      naedLossFDerivBetaBAdj ξ (H (β, B)) lam x T := by
    apply ContinuousLinearMap.ext; rintro ⟨δβ, δB⟩
    rw [naedLossFDerivBetaBAdj_apply, naedLossFDerivBetaBAdj_apply]
    have h_beta : naedGradBetaAdj ξ_cut h_cut lam_cut T =
        naedGradBetaAdj ξ (H (β, B)) lam T := by
      ext j k
      simp only [naedGradBetaAdj_def, Matrix.of_apply]
      refine Finset.sum_congr rfl fun i _ ↦ intervalIntegral.integral_congr fun t ht ↦ ?_
      have ht_icc : t ∈ Icc 0 (T i) := by rwa [uIcc_of_le (hT i)] at ht
      have ht_ball : h_cut i t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) R :=
        (hPersist.self_of_nhds i).1 t ht_icc
      have ht_eq : h_cut i t = H (β, B) i t := hBase_eq i ht_icc
      rw [← h_lam_eq i ht, naedDictMap_cutoffDict_eq_of_mem_ball ξ hR ht_ball, ht_eq]
    have h_B : naedGradBInputAdj x lam_cut T = naedGradBInputAdj x lam T := by
      ext j k
      simp only [naedGradBInputAdj_def, Matrix.of_apply]
      refine Finset.sum_congr rfl fun i _ ↦ intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [← h_lam_eq i ht]
    rw [h_beta, h_B]
  exact (hfd_cut.congr_of_eventuallyEq h_ev_loss).congr_fderiv h_fderiv_eq

/-- **Local Theorem 2.2 under `(11b)` Adjoint Terminal Condition (No Global
Lipschitz)**: for any $C^1$ dictionary $\Xi$, probability-simplex labels $\sum_j (y_i)_j = 1$,
continuous input signals $x_i$, horizons $T_i \ge 0$, and any local solution family $H$, the joint
parameter map $p \mapsto \mathrm{naedLoss}\ y\ A\ b\ (\mathrm{fun}\ i \mapsto H\ p\ i\ (T_i))$ is
Fréchet differentiable at $(\beta, B)$ with derivative
`naedLossFDerivBetaBAdj ξ (H (β, B)) lam x T`. -/
theorem hasFDerivAt_localNAEDLoss_of_adjointTerminal {m n d N : ℕ} {Y : Type*} [Fintype Y]
    (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ) (hΞ : ContDiff ℝ 1 (naedDictMap ξ))
    (y : Fin N → EuclideanSpace ℝ Y) (hy : ∀ i : Fin N, ∑ j : Y, y i j = 1)
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ Y) (b : EuclideanSpace ℝ Y)
    (h₀ : EuclideanSpace ℝ (Fin m)) (x : Fin N → ℝ → EuclideanSpace ℝ (Fin n))
    (hx : ∀ i : Fin N, Continuous (x i)) (T : Fin N → ℝ) (hT : ∀ i : Fin N, 0 ≤ T i)
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (H : ((EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)) ×
        (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))) →
      Fin N → ℝ → EuclideanSpace ℝ (Fin m))
    (hH : ∀ᶠ p in 𝓝 (β, B),
      ∀ i : Fin N, IsNAEDSolutionOn ξ p.1 p.2 (x i) h₀ (Icc 0 (T i)) (H p i)) :
    let h_ext := fun i : Fin N ↦ fun t : ℝ ↦ H (β, B) i (max 0 (min t (T i)))
    let lam := fun i : Fin N ↦
      naedAdjointTrajectory ξ β (h_ext i) (T i)
        (naedAdjointTerminal N (y i) A b (H (β, B) i (T i)))
    HasFDerivAt
      (fun p : (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)) ×
          (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) ↦
        naedLoss y A b (fun i ↦ H p i (T i)))
      (naedLossFDerivBetaBAdj ξ (H (β, B)) lam x T) (β, B) := by
  intro h_ext lam
  refine hasFDerivAt_localNAEDLoss_of_adjointSolution ξ hΞ y hy A b h₀ x hx T hT β B H hH lam ?_
  intro i
  exact isNAEDAdjointSolutionOn_naedAdjointTrajectory_clamp hΞ β (hT i)
    (hH.self_of_nhds i).continuousOn _

/-- **Local Theorem 2.2 (, `(10a)`–`(10b)`) under Appendix A Lagrangian Terminal
Condition (No Global Lipschitz)**. -/
theorem hasFDerivAt_localNAEDLoss_of_lagrangianTerminal {m n d N : ℕ} {Y : Type*} [Fintype Y]
    (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ) (hΞ : ContDiff ℝ 1 (naedDictMap ξ))
    (y : Fin N → EuclideanSpace ℝ Y) (hy : ∀ i : Fin N, ∑ j : Y, y i j = 1)
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ Y) (b : EuclideanSpace ℝ Y)
    (h₀ : EuclideanSpace ℝ (Fin m)) (x : Fin N → ℝ → EuclideanSpace ℝ (Fin n))
    (hx : ∀ i : Fin N, Continuous (x i)) (T : Fin N → ℝ) (hT : ∀ i : Fin N, 0 ≤ T i)
    (β : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (H : ((EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)) ×
        (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))) →
      Fin N → ℝ → EuclideanSpace ℝ (Fin m))
    (hH : ∀ᶠ p in 𝓝 (β, B),
      ∀ i : Fin N, IsNAEDSolutionOn ξ p.1 p.2 (x i) h₀ (Icc 0 (T i)) (H p i)) :
    let h_ext := fun i : Fin N ↦ fun t : ℝ ↦ H (β, B) i (max 0 (min t (T i)))
    let lam_lag := fun i : Fin N ↦
      naedAdjointTrajectory ξ β (h_ext i) (T i)
        (-naedAdjointTerminal N (y i) A b (H (β, B) i (T i)))
    HasFDerivAt
      (fun p : (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)) ×
          (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) ↦
        naedLoss y A b (fun i ↦ H p i (T i)))
      (naedLossFDerivBetaBLag ξ (H (β, B)) lam_lag x T) (β, B) := by
  intro h_ext lam_lag
  let lam := fun i : Fin N ↦
    naedAdjointTrajectory ξ β (h_ext i) (T i)
      (naedAdjointTerminal N (y i) A b (H (β, B) i (T i)))
  have hfd := hasFDerivAt_localNAEDLoss_of_adjointTerminal ξ hΞ y hy A b h₀ x hx T hT β B H hH
  refine hfd.congr_fderiv ?_
  apply ContinuousLinearMap.ext; rintro ⟨δβ, δB⟩
  have hlam_rel : ∀ i : Fin N, ∀ t : ℝ, lam_lag i t = -lam i t := fun i t ↦
    naedAdjointTrajectory_neg_terminal ξ β (h_ext i) (T i) _ t
  rw [naedLossFDerivBetaBAdj_apply, naedLossFDerivBetaBLag_apply]
  have h_beta_eq : naedGradBetaLag ξ (H (β, B)) lam_lag T =
      naedGradBetaAdj ξ (H (β, B)) lam T := by
    ext j k; simp_rw [naedGradBetaLag_def, Matrix.neg_apply, naedGradBetaAdj_def, Matrix.of_apply,
      hlam_rel, euclideanOuter_apply, PiLp.neg_apply, neg_mul, intervalIntegral.integral_neg,
      Finset.sum_neg_distrib, neg_neg]
  have h_B_eq : naedGradBInputLag x lam_lag T = naedGradBInputAdj x lam T := by
    ext j k; simp_rw [naedGradBInputLag_def, Matrix.neg_apply, naedGradBInputAdj_def,
      Matrix.of_apply, hlam_rel, euclideanOuter_apply, PiLp.neg_apply, neg_mul,
      intervalIntegral.integral_neg, Finset.sum_neg_distrib, neg_neg]
  rw [h_beta_eq, h_B_eq]

private lemma hasDerivAt_prod_linear_local {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (a₁ v₁ : E₁) (a₂ v₂ : E₂) :
    HasDerivAt (fun s : ℝ ↦ (a₁ + s • v₁, a₂ + s • v₂)) (v₁, v₂) 0 :=
  ((((hasDerivAt_id (0 : ℝ)).smul_const v₁).const_add a₁).hasFDerivAt.prodMk
    (((hasDerivAt_id (0 : ℝ)).smul_const v₂).const_add a₂).hasFDerivAt).hasDerivAt.congr_deriv
    (by simp)

/-- **Local Theorem 2.2 Directional and Frobenius Gradient Identity under
`(11b)` Adjoint Terminal Condition (No Global Lipschitz)**. -/
theorem naed_local_directionalDeriv_loss_of_adjointTerminal {m n d N : ℕ} {Y : Type*} [Fintype Y]
    (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ) (hΞ : ContDiff ℝ 1 (naedDictMap ξ))
    (y : Fin N → EuclideanSpace ℝ Y) (hy : ∀ i : Fin N, ∑ j : Y, y i j = 1)
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ Y) (b : EuclideanSpace ℝ Y)
    (h₀ : EuclideanSpace ℝ (Fin m)) (x : Fin N → ℝ → EuclideanSpace ℝ (Fin n))
    (hx : ∀ i : Fin N, Continuous (x i)) (T : Fin N → ℝ) (hT : ∀ i : Fin N, 0 ≤ T i)
    (β δβ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B δB : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (H : ((EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)) ×
        (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))) →
      Fin N → ℝ → EuclideanSpace ℝ (Fin m))
    (hH : ∀ᶠ p in 𝓝 (β, B),
      ∀ i : Fin N, IsNAEDSolutionOn ξ p.1 p.2 (x i) h₀ (Icc 0 (T i)) (H p i)) :
    let h_ext := fun i : Fin N ↦ fun t : ℝ ↦ H (β, B) i (max 0 (min t (T i)))
    let lam := fun i : Fin N ↦
      naedAdjointTrajectory ξ β (h_ext i) (T i)
        (naedAdjointTerminal N (y i) A b (H (β, B) i (T i)))
    let toMatBeta := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
    let toMatB := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
    HasDerivAt
        (fun s : ℝ ↦ naedLoss y A b (fun i ↦ H (β + s • δβ, B + s • δB) i (T i)))
        (∑ i : Fin N, ∫ t in (0 : ℝ)..(T i),
          (⟪lam i t, δβ (naedDictMap ξ (H (β, B) i t))⟫ + ⟪lam i t, δB (x i t)⟫)) 0 ∧
      (∑ i : Fin N, ∫ t in (0 : ℝ)..(T i),
          (⟪lam i t, δβ (naedDictMap ξ (H (β, B) i t))⟫ + ⟪lam i t, δB (x i t)⟫)) =
        frobeniusInner (naedGradBetaAdj ξ (H (β, B)) lam T) (toMatBeta δβ.toLinearMap) +
          frobeniusInner (naedGradBInputAdj x lam T) (toMatB δB.toLinearMap) := by
  intro h_ext lam toMatBeta toMatB
  have hlam_sol : ∀ i : Fin N, IsNAEDAdjointSolutionOn ξ β (H (β, B) i) (T i)
      (naedAdjointTerminal N (y i) A b (H (β, B) i (T i))) (Icc 0 (T i)) (lam i) := fun i ↦
    isNAEDAdjointSolutionOn_naedAdjointTrajectory_clamp hΞ β (hT i)
      (hH.self_of_nhds i).continuousOn _
  have h_eq :
      naedLossFDerivBetaBAdj ξ (H (β, B)) lam x T (δβ, δB) =
        ∑ i : Fin N, ∫ t in (0 : ℝ)..(T i),
          (⟪lam i t, δβ (naedDictMap ξ (H (β, B) i t))⟫ + ⟪lam i t, δB (x i t)⟫) :=
    naedLossFDerivBetaBAdj_apply_eq_integral hΞ.continuous T
      (fun i ↦ by rw [uIcc_of_le (hT i)]; exact (hH.self_of_nhds i).continuousOn)
      (fun i ↦ by rw [uIcc_of_le (hT i)]; exact (hlam_sol i).continuousOn)
      (fun i ↦ (hx i).continuousOn) δβ δB
  have hfd : HasFDerivAt
      (fun p : (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)) ×
          (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) ↦
        naedLoss y A b (fun i ↦ H p i (T i)))
      (naedLossFDerivBetaBAdj ξ (H (β, B)) lam x T)
      ((fun s : ℝ ↦ (β + s • δβ, B + s • δB)) 0) := by
    simpa only [zero_smul, add_zero] using
      hasFDerivAt_localNAEDLoss_of_adjointTerminal ξ hΞ y hy A b h₀ x hx T hT β B H hH
  refine ⟨?_, ?_⟩
  · simpa only [Function.comp_def, h_eq] using
      hfd.comp_hasDerivAt 0 (hasDerivAt_prod_linear_local β δβ B δB)
  · rw [← h_eq, naedLossFDerivBetaBAdj_apply]

/-- **Local Theorem 2.2 (, `(10a)`–`(10b)`) Directional and Frobenius Gradient
Identity under Appendix A Lagrangian Terminal Condition (No Global Lipschitz)**. -/
theorem naed_local_directionalDeriv_loss_of_lagrangianTerminal {m n d N : ℕ} {Y : Type*}
    [Fintype Y]
    (ξ : Fin d → EuclideanSpace ℝ (Fin m) → ℝ) (hΞ : ContDiff ℝ 1 (naedDictMap ξ))
    (y : Fin N → EuclideanSpace ℝ Y) (hy : ∀ i : Fin N, ∑ j : Y, y i j = 1)
    (A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ Y) (b : EuclideanSpace ℝ Y)
    (h₀ : EuclideanSpace ℝ (Fin m)) (x : Fin N → ℝ → EuclideanSpace ℝ (Fin n))
    (hx : ∀ i : Fin N, Continuous (x i)) (T : Fin N → ℝ) (hT : ∀ i : Fin N, 0 ≤ T i)
    (β δβ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (B δB : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (H : ((EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)) ×
        (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))) →
      Fin N → ℝ → EuclideanSpace ℝ (Fin m))
    (hH : ∀ᶠ p in 𝓝 (β, B),
      ∀ i : Fin N, IsNAEDSolutionOn ξ p.1 p.2 (x i) h₀ (Icc 0 (T i)) (H p i)) :
    let h_ext := fun i : Fin N ↦ fun t : ℝ ↦ H (β, B) i (max 0 (min t (T i)))
    let lam_lag := fun i : Fin N ↦
      naedAdjointTrajectory ξ β (h_ext i) (T i)
        (-naedAdjointTerminal N (y i) A b (H (β, B) i (T i)))
    let toMatBeta := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
    let toMatB := LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
    HasDerivAt
        (fun s : ℝ ↦ naedLoss y A b (fun i ↦ H (β + s • δβ, B + s • δB) i (T i)))
        (- ∑ i : Fin N, ∫ t in (0 : ℝ)..(T i),
          (⟪lam_lag i t, δβ (naedDictMap ξ (H (β, B) i t))⟫ + ⟪lam_lag i t, δB (x i t)⟫)) 0 ∧
      (- ∑ i : Fin N, ∫ t in (0 : ℝ)..(T i),
          (⟪lam_lag i t, δβ (naedDictMap ξ (H (β, B) i t))⟫ + ⟪lam_lag i t, δB (x i t)⟫)) =
        frobeniusInner (naedGradBetaLag ξ (H (β, B)) lam_lag T) (toMatBeta δβ.toLinearMap) +
          frobeniusInner (naedGradBInputLag x lam_lag T) (toMatB δB.toLinearMap) := by
  intro h_ext lam_lag toMatBeta toMatB
  let lam := fun i : Fin N ↦
    naedAdjointTrajectory ξ β (h_ext i) (T i)
      (naedAdjointTerminal N (y i) A b (H (β, B) i (T i)))
  obtain ⟨h_deriv, h_frob⟩ := naed_local_directionalDeriv_loss_of_adjointTerminal
    ξ hΞ y hy A b h₀ x hx T hT β δβ B δB H hH
  have hlam_rel : ∀ i : Fin N, ∀ t : ℝ, lam_lag i t = -lam i t := fun i t ↦
    naedAdjointTrajectory_neg_terminal ξ β (h_ext i) (T i) _ t
  have h_sum_eq :
      (- ∑ i : Fin N, ∫ t in (0 : ℝ)..(T i),
        (⟪lam_lag i t, δβ (naedDictMap ξ (H (β, B) i t))⟫ + ⟪lam_lag i t, δB (x i t)⟫)) =
      ∑ i : Fin N, ∫ t in (0 : ℝ)..(T i),
        (⟪lam i t, δβ (naedDictMap ξ (H (β, B) i t))⟫ + ⟪lam i t, δB (x i t)⟫) := by
    simp_rw [hlam_rel, inner_neg_left, ← neg_add, intervalIntegral.integral_neg,
      Finset.sum_neg_distrib, neg_neg]
  have h_beta_eq : naedGradBetaLag ξ (H (β, B)) lam_lag T =
      naedGradBetaAdj ξ (H (β, B)) lam T := by
    ext j k; simp_rw [naedGradBetaLag_def, Matrix.neg_apply, naedGradBetaAdj_def, Matrix.of_apply,
      hlam_rel, euclideanOuter_apply, PiLp.neg_apply, neg_mul, intervalIntegral.integral_neg,
      Finset.sum_neg_distrib, neg_neg]
  have h_B_eq : naedGradBInputLag x lam_lag T = naedGradBInputAdj x lam T := by
    ext j k; simp_rw [naedGradBInputLag_def, Matrix.neg_apply, naedGradBInputAdj_def,
      Matrix.of_apply, hlam_rel, euclideanOuter_apply, PiLp.neg_apply, neg_mul,
      intervalIntegral.integral_neg, Finset.sum_neg_distrib, neg_neg]
  rw [h_sum_eq, h_beta_eq, h_B_eq]; exact ⟨h_deriv, h_frob⟩

/-! ### Section 4: Concrete Non-Globally-Lipschitz Degree-2 Polynomial Dictionary Witness -/

/-- **Degree-2 Polynomial Dictionary Witness for Local Theorem 2.2**: on the 3-element quadratic
Taylor dictionary `ξ j h := polyBasisM2K2 h j` ($m = 2, d = 3, n = 2, N = 1, Y = \mathrm{Fin}\ 2,
T_0 = 1$), $\Xi$ is $C^1$ and genuinely not globally Lipschitz on $\mathbb{R}^2$, yet there exists
a local NAED solution family $H$ near nonzero $(\beta, B)$ satisfying the full Theorem 2.2
Fréchet derivative formula `naedLossFDerivBetaBAdj`. -/
theorem naed_local_adjoint_gradient_poly2_witness :
    let ξ : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ := fun j h ↦ polyBasisM2K2 h j
    let β : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi
          ![(EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ),
            (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)])
    let B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let b : EuclideanSpace ℝ (Fin 2) := 0
    let h₀ : EuclideanSpace ℝ (Fin 2) := 0
    let y : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, 0]
    let T : Fin 1 → ℝ := fun _ ↦ 1
    let h_base : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ t • (WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2))
    let x : Fin 1 → ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun _ t ↦ WithLp.toLp 2 ![1, 1] - β (naedDictMap ξ (h_base t))
    let lam : Fin 1 → ℝ → EuclideanSpace ℝ (Fin 2) := fun i ↦
      naedAdjointTrajectory ξ β h_base (T i) (naedAdjointTerminal 1 (y i) A b (h_base (T i)))
    β ≠ 0 ∧ B ≠ 0 ∧ A ≠ 0 ∧ ContDiff ℝ 1 (naedDictMap ξ) ∧
      (¬ ∃ L_Ξ : ℝ, 0 ≤ L_Ξ ∧
        ∀ h₁ h₂, ‖naedDictMap ξ h₁ - naedDictMap ξ h₂‖ ≤ L_Ξ * ‖h₁ - h₂‖) ∧
      ∃ H : ((EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2)) ×
          (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))) →
          Fin 1 → ℝ → EuclideanSpace ℝ (Fin 2),
        (∀ᶠ p in 𝓝 (β, B),
          ∀ i : Fin 1, IsNAEDSolutionOn ξ p.1 p.2 (x i) h₀ (Icc 0 (T i)) (H p i)) ∧
        (∀ i : Fin 1, EqOn (H (β, B) i) h_base (Icc 0 (T i))) ∧
        HasFDerivAt
          (fun p : (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2)) ×
              (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) ↦
            naedLoss y A b (fun i ↦ H p i (T i)))
          (naedLossFDerivBetaBAdj ξ (H (β, B)) lam x T) (β, B) := by
  intro ξ β B A b h₀ y T h_base x lam
  have hβ_ne : β ≠ 0 := fun hzero ↦ by
    have h0 := congrArg
      (fun M : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
        M (WithLp.toLp 2 ![1, 0, 0]) 0) hzero
    simp [β] at h0
  have hv_ne : (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun hzero ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hzero
    simp at h0
  have hB_ne : B ≠ 0 := fun hzero ↦
    hv_ne (congrArg (fun M : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦
      M (WithLp.toLp 2 ![1, 0])) hzero)
  have hξ_cinf : ∀ j : Fin 3, ContDiff ℝ ⊤ (ξ j) := fun j ↦ by
    fin_cases j
    · simpa [ξ, polyBasisM2K2_zero] using contDiff_taylorMonomial ![2, 0]
    · simpa [ξ, polyBasisM2K2_one] using contDiff_taylorMonomial ![1, 1]
    · simpa [ξ, polyBasisM2K2_two] using contDiff_taylorMonomial ![0, 2]
  have hΞ_c1 : ContDiff ℝ 1 (naedDictMap ξ) :=
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.contDiff.comp
      (contDiff_pi.mpr hξ_cinf)).of_le le_top
  have h_not_lip : ¬ ∃ L_Ξ : ℝ, 0 ≤ L_Ξ ∧
      ∀ h₁ h₂, ‖naedDictMap ξ h₁ - naedDictMap ξ h₂‖ ≤ L_Ξ * ‖h₁ - h₂‖ := by
    rintro ⟨L_Ξ, hL_nonneg, hLip⟩
    let h₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2 * L_Ξ + 2, 0]
    let h₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2 * L_Ξ + 1, 0]
    have hdiff_norm : ‖h₁ - h₂‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two]
      simp [h₁, h₂]; ring
    have h0_diff : |naedDictMap ξ h₁ 0 - naedDictMap ξ h₂ 0| = 2 * L_Ξ + 3 / 2 := by
      simp only [naedDictMap_apply, ξ, polyBasisM2K2_def, h₁, h₂]
      norm_num
      have hpos : 0 ≤ 2 * L_Ξ + 3 / 2 := by linarith
      rw [show (2 * L_Ξ + 2) ^ 2 / 2 - (2 * L_Ξ + 1) ^ 2 / 2 = 2 * L_Ξ + 3 / 2 by ring,
        abs_of_nonneg hpos]
    have hcoord_le : |naedDictMap ξ h₁ 0 - naedDictMap ξ h₂ 0| ≤
        ‖naedDictMap ξ h₁ - naedDictMap ξ h₂‖ := by
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using
        PiLp.norm_apply_le (naedDictMap ξ h₁ - naedDictMap ξ h₂) 0
    have hcontra := hcoord_le.trans ((hLip h₁ h₂).trans_eq (by rw [hdiff_norm, mul_one]))
    linarith
  have hh_base_cont : Continuous h_base := continuous_id.smul continuous_const
  have hx_cont : ∀ i : Fin 1, Continuous (x i) := fun _ ↦
    continuous_const.sub (β.continuous.comp (hΞ_c1.continuous.comp hh_base_cont))
  have hh_base_sol : ∀ i : Fin 1,
      IsNAEDSolutionOn ξ β B (x i) h₀ (Icc 0 (T i)) h_base := fun _ ↦ by
    refine IsNAEDSolutionOn.of_hasDerivWithinAt (by simp [h_base, h₀]) fun t _ ↦ ?_
    have hd : HasDerivAt h_base (WithLp.toLp 2 ![1, 1]) t := by
      simpa using (hasDerivAt_id t).smul_const (WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2))
    have hvf : naedVectorField ξ β B (h_base t) (x 0 t) = WithLp.toLp 2 ![1, 1] := by
      simp [naedVectorField_def, B, x]
    rw [hvf]
    exact hd.hasDerivWithinAt
  have hT_nonneg : ∀ i : Fin 1, 0 ≤ T i := fun _ ↦ zero_le_one
  have hy_sum : ∀ i : Fin 1, ∑ j : Fin 2, y i j = 1 := fun _ ↦ by simp [y, Fin.sum_univ_two]
  obtain ⟨R, hR, _, _, _, hBase_eq, hPersist⟩ :=
    exists_local_naedSolution_family_of_contDiff hΞ_c1 h₀ x hx_cont T hT_nonneg β B
      (fun _ ↦ h_base) hh_base_sol
  let H : ((EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2)) ×
      (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))) →
      Fin 1 → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun p i ↦ naedTrajectory (naedDictMap (cutoffDict ξ R)) p.1 p.2 h₀ (x i)
  have hH_sol : ∀ᶠ p in 𝓝 (β, B),
      ∀ i : Fin 1, IsNAEDSolutionOn ξ p.1 p.2 (x i) h₀ (Icc 0 (T i)) (H p i) := by
    filter_upwards [hPersist] with p hp i
    exact (hp i).2.1
  have hlam_sol : ∀ i : Fin 1, IsNAEDAdjointSolutionOn ξ β (H (β, B) i) (T i)
      (naedAdjointTerminal 1 (y i) A b (H (β, B) i (T i))) (Icc 0 (T i)) (lam i) := fun i ↦ by
    have hsol := isNAEDAdjointSolutionOn_naedAdjointTrajectory hΞ_c1 β hh_base_cont (T i)
      (naedAdjointTerminal 1 (y i) A b (h_base (T i)))
    rw [uIcc_of_le (hT_nonneg i)] at hsol
    have hTi_eq : H (β, B) i (T i) = h_base (T i) := hBase_eq i ⟨hT_nonneg i, le_rfl⟩
    have hterm : lam i (T i) = naedAdjointTerminal 1 (y i) A b (h_base (T i)) := hsol.terminal
    refine IsNAEDAdjointSolutionOn.of_hasDerivWithinAt (by rw [hterm, hTi_eq]) fun t ht ↦ ?_
    have ht_eq : H (β, B) i t = h_base t := hBase_eq i ht
    simpa only [ht_eq] using hsol.hasDerivWithinAt t ht
  have hfd := hasFDerivAt_localNAEDLoss_of_adjointSolution ξ hΞ_c1 y hy_sum A b h₀ x hx_cont
    T hT_nonneg β B H hH_sol lam hlam_sol
  exact ⟨hβ_ne, hB_ne, hB_ne, hΞ_c1, h_not_lip, H, hH_sol, hBase_eq, hfd⟩

end Papers.arxiv_2011_11096
