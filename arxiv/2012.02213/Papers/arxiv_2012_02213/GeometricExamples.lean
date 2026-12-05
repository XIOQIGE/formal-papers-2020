module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Pedro Felzenszwalb, Caroline Klivans, and
Alice Paul, "Iterated Linear Optimization", arXiv:2012.02213 (v1),
https://arxiv.org/abs/2012.02213v1. Original paper copyright (c) 2020 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2012_02213.IteratedOpt

/-!
# Geometric Fixed-Point Examples: Closed Balls, Planar Ellipses, and Circular Cones

This module formalizes the convex geometric examples of iterated linear optimization:

1. **Off-centered and centered closed balls (`Metric.closedBall c r`)**:
   explicit boundary support maximizer `c + (r / ‖x‖) • x` (`x ≠ 0`) in any real inner product
   space, fixed-point classification `{0, diskFarFixedPt c r, diskNearFixedPt c r}` when `c ≠ 0`
   and `‖c‖ ≤ r`, global convergence to `diskFarFixedPt c r` off `{-(t • c) | 0 ≤ t}` in finite
   dimensions, attractiveness of `diskFarFixedPt c r`, off-ray repulsion and failure of literal
   repulsion at `diskNearFixedPt c r`, concrete planar witnesses on `Metric.closedBall (1/2, 0) 1`,
   and classification of fixed points and boundary stability on `Metric.closedBall 0 r`.
2. **Origin-centered planar ellipses (`Papers.arxiv_2012_02213.planarEllipse a b`)**:
   support maximizer formula, five-point fixed-point classification `{0, (±a, 0), (0, ±b)}` when
   `0 < b < a`, open half-plane convergence (`0 < u₀ → (a, 0)` and `u₀ < 0 → (-a, 0)`),
   attractiveness of `(±a, 0)`, and off-ray repulsion (with failure of literal repulsion) of
   `(0, ±b)`.
3. **Three-dimensional right circular cone (`Papers.arxiv_2012_02213.circularCone`)**:
   convex compact cone containing `0` in its interior, single-step convergence to `coneApex` above
   `2 * u₂ = √(u₀ ^ 2 + u₁ ^ 2)` (giving attractiveness of `coneApex`), single-step projection onto
   `coneBaseRim` off the vertical axis below the separatrix (and throughout a `1/2`-neighborhood of
   `coneBaseRim`), and non-attractiveness and non-repulsion of individual fixed points on both
   `coneBaseRim` and the middle lateral circle `coneMidCircle`.

## Main declarations

* `Papers.arxiv_2012_02213.linOptSet_closedBall_of_ne_zero`,
  `Papers.arxiv_2012_02213.diskFarFixedPt`, `Papers.arxiv_2012_02213.diskNearFixedPt`,
  `Papers.arxiv_2012_02213.isLinOptFixedPt_closedBall_iff`,
  `Papers.arxiv_2012_02213.tendsto_diskFarFixedPt_of_isLinOptIterSeq`,
  `Papers.arxiv_2012_02213.isAttractiveLinOptFixedPt_diskFarFixedPt`,
  `Papers.arxiv_2012_02213.not_isRepellingLinOptFixedPt_diskNearFixedPt`,
  `Papers.arxiv_2012_02213.isRayRepellingLinOptFixedPt_diskNearFixedPt`,
  `Papers.arxiv_2012_02213.offCenterDisk_zero_and_ray_counterexample`,
  `Papers.arxiv_2012_02213.offCenterDisk_offRay_near_repelling_tendsto`,
  `Papers.arxiv_2012_02213.isLinOptFixedPt_closedBall_zero_iff`,
  `Papers.arxiv_2012_02213.not_isAttractiveLinOptFixedPt_closedBall_zero_of_mem_sphere`,
  `Papers.arxiv_2012_02213.not_isRayRepellingLinOptFixedPt_closedBall_zero_of_mem_sphere`,
  `Papers.arxiv_2012_02213.not_isRepellingLinOptFixedPt_closedBall_zero_of_mem_sphere`.
* `Papers.arxiv_2012_02213.planarEllipse`, `Papers.arxiv_2012_02213.ellipseMajorPos`,
  `Papers.arxiv_2012_02213.ellipseMajorNeg`, `Papers.arxiv_2012_02213.ellipseMinorPos`,
  `Papers.arxiv_2012_02213.ellipseMinorNeg`,
  `Papers.arxiv_2012_02213.linOptSet_planarEllipse_of_ne_zero`,
  `Papers.arxiv_2012_02213.isLinOptFixedPt_planarEllipse_iff`,
  `Papers.arxiv_2012_02213.tendsto_ellipseMajorPos_of_pos_ofLp_zero`,
  `Papers.arxiv_2012_02213.tendsto_ellipseMajorNeg_of_neg_ofLp_zero`,
  `Papers.arxiv_2012_02213.isAttractiveLinOptFixedPt_ellipseMajorPos`,
  `Papers.arxiv_2012_02213.isAttractiveLinOptFixedPt_ellipseMajorNeg`,
  `Papers.arxiv_2012_02213.isRayRepellingLinOptFixedPt_ellipseMinorPos`,
  `Papers.arxiv_2012_02213.isRayRepellingLinOptFixedPt_ellipseMinorNeg`.
* `Papers.arxiv_2012_02213.circularCone`, `Papers.arxiv_2012_02213.coneApex`,
  `Papers.arxiv_2012_02213.coneBaseRim`, `Papers.arxiv_2012_02213.coneMidCircle`,
  `Papers.arxiv_2012_02213.coneBaseProj`,
  `Papers.arxiv_2012_02213.linOptSet_circularCone_of_lt_two_mul`,
  `Papers.arxiv_2012_02213.isAttractiveLinOptFixedPt_coneApex`,
  `Papers.arxiv_2012_02213.linOptSet_circularCone_of_two_mul_lt`,
  `Papers.arxiv_2012_02213.linOptSet_circularCone_of_neg_axis`,
  `Papers.arxiv_2012_02213.circularCone_neg_axis_counterexample`,
  `Papers.arxiv_2012_02213.linOptSet_circularCone_subset_coneBaseRim_of_dist_lt`,
  `Papers.arxiv_2012_02213.isLinOptFixedPt_circularCone_of_mem_coneBaseRim`,
  `Papers.arxiv_2012_02213.isLinOptFixedPt_circularCone_of_mem_coneMidCircle`,
  `Papers.arxiv_2012_02213.not_isRayRepellingLinOptFixedPt_circularCone_of_mem_coneMidCircle`,
  `Papers.arxiv_2012_02213.not_isRepellingLinOptFixedPt_circularCone_of_mem_coneMidCircle`.

## Source correspondence

Corresponds to `iteration.tex` (`arXiv:2012.02213v1`), Section 3:
*  (lines 252–268): closed-ball support maximizers, `diskFarFixedPt`,
  `diskNearFixedPt`, global off-ray convergence, planar witnesses, and origin-centered spheres.
*  (lines 270–277): `planarEllipse`, fixed-point classification, open
  half-plane convergence, and major/minor endpoint stability.
* Circular cone example (lines 333–343): `circularCone`, `coneApex`, `coneBaseRim`,
  `coneMidCircle`, single-step separatrix dynamics, negative-axis counterexample, and circle
  fixed-point stability.

## Formalization Notes

* Statement discrepancies in  and
  (`iteration.tex`, lines 256–265 and 272–276,
  `arXiv:2012.02213v1`): when `0 ∈ Δ`, `0` is an additional fixed point since `linOptSet Δ 0 = Δ`
  (`isLinOptFixedPt_closedBall_iff`, `isLinOptFixedPt_planarEllipse_iff`), and on an off-centered
  disk `Metric.closedBall c r` (`0 < ‖c‖ < r`), initial points `-(t • c)` (`t ≥ 0`) along the
  radial segment to `R = diskNearFixedPt c r` can remain at `0` (`t = 0`) or step to `R` (`t > 0`)
  instead of converging to `A = diskFarFixedPt c r` (`offCenterDisk_zero_and_ray_counterexample`);
  excluding `{-(t • c) | 0 ≤ t}` restores global convergence to `A`
  (`tendsto_diskFarFixedPt_of_isLinOptIterSeq`). Likewise, `R` and `(0, ±b)` satisfy
  `Papers.arxiv_2012_02213.IsRayRepellingLinOptFixedPt` rather than
  `Papers.arxiv_2012_02213.IsRepellingLinOptFixedPt`.
* Statement discrepancy in the circular cone example
  (`iteration.tex`, lines 336–340, `arXiv:2012.02213v1`): because
  `coneMidCircle` is a continuum circle of fixed points, constant trajectories at nearby fixed
  points `q ∈ coneMidCircle \ {p}` prevent any `p ∈ coneMidCircle` from satisfying
  `Papers.arxiv_2012_02213.IsRepellingLinOptFixedPt` or
  `Papers.arxiv_2012_02213.IsRayRepellingLinOptFixedPt`
  (`not_isRepellingLinOptFixedPt_circularCone_of_mem_coneMidCircle`,
  `not_isRayRepellingLinOptFixedPt_circularCone_of_mem_coneMidCircle`), and on the negative
  vertical axis `u₀ = u₁ = 0`, `u₂ < 0`, `linOptSet circularCone u` is the entire circular base
  disk `{z ∈ circularCone | z.ofLp 2 = -1}` rather than `coneBaseRim` alone
  (`linOptSet_circularCone_of_neg_axis`, `circularCone_neg_axis_counterexample`), with the base
  center `(0, 0, -1)` as an additional fixed point (`linOptSet_circularCone_of_two_mul_lt` gives
  `coneBaseRim` off-axis).
-/

@[expose] public section

open Filter Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2012_02213

open Optimization

/-! ### 1. Off-centered and centered closed balls -/

section ClosedBallGeneral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma not_stability_of_circle_fixedPts {Δ : Set E} {c₀ u v : E}
    (hv : v ≠ 0) (huv : ⟪u, v⟫_ℝ = 0) (hcv : ⟪c₀, v⟫_ℝ = 0)
    (hfp : ∀ θ : ℝ, IsLinOptFixedPt Δ (c₀ + Real.cos θ • u + Real.sin θ • v)) :
    ¬ IsAttractiveLinOptFixedPt Δ (c₀ + u) ∧ ¬ IsRayRepellingLinOptFixedPt Δ (c₀ + u) ∧
      ¬ IsRepellingLinOptFixedPt Δ (c₀ + u) := by
  let γ : ℝ → E := fun θ ↦ c₀ + Real.cos θ • u + Real.sin θ • v
  have hcont : Continuous γ :=
    (continuous_const.add (Real.continuous_cos.smul continuous_const)).add
      (Real.continuous_sin.smul continuous_const)
  have hγ0 : γ 0 = c₀ + u := by simp [γ]
  have hnear : ∀ ε > 0, ∃ q, IsLinOptFixedPt Δ q ∧ ‖(c₀ + u) - q‖ < ε ∧ q ≠ c₀ + u ∧
      ¬ ∃ c : ℝ, 0 < c ∧ q = c • (c₀ + u) := fun ε hε ↦ by
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := 0)) ε hε
    let θ : ℝ := min (δ / 2) 1
    have hθ_pos : 0 < θ := lt_min (half_pos hδ_pos) zero_lt_one
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos
      ((min_le_right _ _).trans_lt (by linarith [Real.two_le_pi]))
    have hdist : ‖(c₀ + u) - γ θ‖ < ε := by
      have h := @hδ θ (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hθ_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos))
      simpa [hγ0, dist_eq_norm, norm_sub_rev] using h
    have hnot_span : ∀ c : ℝ, γ θ ≠ c • (c₀ + u) := fun c hcy ↦ by
      have h1 : ⟪γ θ, v⟫_ℝ = Real.sin θ * ‖v‖ ^ 2 := by
        dsimp [γ]
        rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          hcv, huv, real_inner_self_eq_norm_sq]
        ring
      have h2 : ⟪c • (c₀ + u), v⟫_ℝ = 0 := by
        rw [real_inner_smul_left, inner_add_left, hcv, huv]; ring
      rw [hcy, h2] at h1
      linarith [mul_pos hsin_pos (sq_pos_of_pos (norm_pos_iff.mpr hv))]
    exact ⟨γ θ, hfp θ, hdist, fun h ↦ hnot_span 1 (by simpa using h),
      fun ⟨c, _, hc⟩ ↦ hnot_span c hc⟩
  have hnot_attr : ¬ IsAttractiveLinOptFixedPt Δ (c₀ + u) := fun hattr ↦ by
    obtain ⟨_, ε, hε, hconv⟩ := isAttractiveLinOptFixedPt_iff.mp hattr
    obtain ⟨q, hq_fp, hq_dist, hq_ne, _⟩ := hnear ε hε
    exact hq_ne (tendsto_nhds_unique tendsto_const_nhds
      (hconv (fun _ ↦ q) (isLinOptIterSeq_const hq_fp) hq_dist))
  have hnot_ray : ¬ IsRayRepellingLinOptFixedPt Δ (c₀ + u) := fun hrep ↦ by
    obtain ⟨_, ε, hε, hescape⟩ := isRayRepellingLinOptFixedPt_iff.mp hrep
    obtain ⟨q, hq_fp, hq_dist, _, hq_not_ray⟩ := hnear ε hε
    obtain ⟨_, hk⟩ := hescape (fun _ ↦ q) (isLinOptIterSeq_const hq_fp) hq_dist hq_not_ray
    rw [norm_sub_rev] at hk; linarith
  exact ⟨hnot_attr, hnot_ray, fun h ↦ hnot_ray h.isRayRepellingLinOptFixedPt⟩

/-- Over `Metric.closedBall c r` (`0 < r`), every nonzero direction `x ≠ 0` has the unique linear
support maximizer `c + (r / ‖x‖) • x`. -/
theorem linOptSet_closedBall_of_ne_zero {c x : E} {r : ℝ} (hr : 0 < r) (hx : x ≠ 0) :
    linOptSet (Metric.closedBall c r) x = {c + (r / ‖x‖) • x} := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hrx : 0 < r / ‖x‖ := div_pos hr hnx
  set y₀ : E := c + (r / ‖x‖) • x
  have hy₀_mem : y₀ ∈ Metric.closedBall c r := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hrx.le, div_mul_cancel₀ _ hnx.ne']
  have hy₀_inner : ⟪x, y₀⟫_ℝ = ⟪x, c⟫_ℝ + r * ‖x‖ := by
    dsimp [y₀]; rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hnx.ne']
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨⟨hy₀_mem, fun z hz ↦ ?_⟩, fun y hy ↦ ?_⟩
  · rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hcs := (real_inner_le_norm x (z - c)).trans (mul_le_mul_of_nonneg_left hz hnx.le)
    have hz_in : ⟪x, z⟫_ℝ = ⟪x, c⟫_ℝ + ⟪x, z - c⟫_ℝ := by rw [← inner_add_right, add_sub_cancel]
    linarith
  · obtain ⟨hy_mem, hmax⟩ := mem_linOptSet_iff.mp hy
    rw [Metric.mem_closedBall, dist_eq_norm] at hy_mem
    have hge := hmax y₀ hy₀_mem
    have hy_in : ⟪x, y⟫_ℝ = ⟪x, c⟫_ℝ + ⟪x, y - c⟫_ℝ := by rw [← inner_add_right, add_sub_cancel]
    have hge' : r * ‖x‖ ≤ ⟪x, y - c⟫_ℝ := by linarith
    have hsq_le : ‖(y - c) - (r / ‖x‖) • x‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hrx.le,
        div_mul_cancel₀ _ hnx.ne', real_inner_comm x (y - c)]
      have hnorm_sq : ‖y - c‖ ^ 2 ≤ r ^ 2 := (sq_le_sq₀ (norm_nonneg _) hr.le).mpr hy_mem
      have hmul : r ^ 2 ≤ r / ‖x‖ * ⟪x, y - c⟫_ℝ := by
        calc r ^ 2 = r / ‖x‖ * (r * ‖x‖) := by field_simp [hnx.ne']
          _ ≤ r / ‖x‖ * ⟪x, y - c⟫_ℝ := mul_le_mul_of_nonneg_left hge' hrx.le
      linarith
    have hyc : y - c = (r / ‖x‖) • x :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _))))
    dsimp [y₀]; rw [← hyc, add_sub_cancel]

/-- Far boundary fixed point `c + (r / ‖c‖) • c` of `Metric.closedBall c r`. -/
noncomputable def diskFarFixedPt (c : E) (r : ℝ) : E := c + (r / ‖c‖) • c
theorem diskFarFixedPt_def (c : E) (r : ℝ) : diskFarFixedPt c r = c + (r / ‖c‖) • c := rfl

/-- Near boundary fixed point `c - (r / ‖c‖) • c` of `Metric.closedBall c r`. -/
noncomputable def diskNearFixedPt (c : E) (r : ℝ) : E := c - (r / ‖c‖) • c
theorem diskNearFixedPt_def (c : E) (r : ℝ) : diskNearFixedPt c r = c - (r / ‖c‖) • c := rfl

private lemma diskFarFixedPt_eq_smul {c : E} (hc : c ≠ 0) (r : ℝ) :
    diskFarFixedPt c r = ((‖c‖ + r) / ‖c‖) • c := by
  rw [diskFarFixedPt_def, add_div, div_self (norm_ne_zero_iff.mpr hc), add_smul, one_smul]

private lemma diskNearFixedPt_eq_smul {c : E} (hc : c ≠ 0) (r : ℝ) :
    diskNearFixedPt c r = ((‖c‖ - r) / ‖c‖) • c := by
  rw [diskNearFixedPt_def, sub_div, div_self (norm_ne_zero_iff.mpr hc), sub_smul, one_smul]

/-- For `c ≠ 0` and `0 ≤ r`, `‖diskFarFixedPt c r‖ = ‖c‖ + r`. -/
theorem norm_diskFarFixedPt {c : E} {r : ℝ} (hc : c ≠ 0) (hr : 0 ≤ r) :
    ‖diskFarFixedPt c r‖ = ‖c‖ + r := by
  have hnc : 0 < ‖c‖ := norm_pos_iff.mpr hc
  rw [diskFarFixedPt_eq_smul hc r, norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hnc.le),
    div_mul_cancel₀ _ hnc.ne']

/-- For `c ≠ 0` and `‖c‖ ≤ r`, `‖diskNearFixedPt c r‖ = r - ‖c‖`. -/
theorem norm_diskNearFixedPt {c : E} {r : ℝ} (hc : c ≠ 0) (hcr : ‖c‖ ≤ r) :
    ‖diskNearFixedPt c r‖ = r - ‖c‖ := by
  have hnc : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hneg : diskNearFixedPt c r = -(((r - ‖c‖) / ‖c‖) • c) := by
    rw [diskNearFixedPt_eq_smul hc r, ← neg_smul]; congr 1; ring
  rw [hneg, norm_neg, norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hnc.le),
    div_mul_cancel₀ _ hnc.ne']

/-- For `c ≠ 0` and `0 < r`, `diskFarFixedPt c r ≠ diskNearFixedPt c r`. -/
theorem diskFarFixedPt_ne_diskNearFixedPt {c : E} {r : ℝ} (hc : c ≠ 0) (hr : 0 < r) :
    diskFarFixedPt c r ≠ diskNearFixedPt c r := by
  intro heq
  have hnc : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hdiff : diskFarFixedPt c r - diskNearFixedPt c r = (2 * (r / ‖c‖)) • c := by
    rw [diskFarFixedPt_def, diskNearFixedPt_def]; module
  rw [heq, sub_self] at hdiff
  rcases smul_eq_zero.mp hdiff.symm with hcoef | hc0
  · linarith [show 0 < 2 * (r / ‖c‖) by positivity]
  · exact hc hc0

private lemma linOptSet_closedBall_diskFarFixedPt {c : E} {r : ℝ} (hc : c ≠ 0) (hr : 0 < r) :
    linOptSet (Metric.closedBall c r) (diskFarFixedPt c r) = {diskFarFixedPt c r} := by
  have hnc : 0 < ‖c‖ := norm_pos_iff.mpr hc
  rw [diskFarFixedPt_eq_smul hc r, linOptSet_smul_pos (by positivity),
    linOptSet_closedBall_of_ne_zero hr hc, ← diskFarFixedPt_def, diskFarFixedPt_eq_smul hc r]

private lemma linOptSet_closedBall_diskNearFixedPt {c : E} {r : ℝ} (hc : c ≠ 0) (hcr : ‖c‖ < r) :
    linOptSet (Metric.closedBall c r) (diskNearFixedPt c r) = {diskNearFixedPt c r} := by
  have hnc : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hsmul : diskNearFixedPt c r = ((r - ‖c‖) / ‖c‖) • (-c) := by
    rw [diskNearFixedPt_eq_smul hc r, smul_neg, ← neg_smul]; congr 1; ring
  rw [hsmul, linOptSet_smul_pos (div_pos (sub_pos.mpr hcr) hnc),
    linOptSet_closedBall_of_ne_zero (hnc.trans hcr) (neg_ne_zero.mpr hc),
    norm_neg, smul_neg, ← sub_eq_add_neg, ← diskNearFixedPt_def, hsmul]

/-- **Fixed-point classification on an off-centered closed ball containing `0`**: for `c ≠ 0` and
`‖c‖ ≤ r`, the fixed points on `Metric.closedBall c r` are `0`, `diskFarFixedPt c r`, and
`diskNearFixedPt c r`. -/
theorem isLinOptFixedPt_closedBall_iff {c x : E} {r : ℝ} (hc : c ≠ 0) (hcr : ‖c‖ ≤ r) :
    IsLinOptFixedPt (Metric.closedBall c r) x ↔
      x = 0 ∨ x = diskFarFixedPt c r ∨ x = diskNearFixedPt c r := by
  have hnc : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hr : 0 < r := hnc.trans_le hcr
  refine ⟨fun hfp ↦ ?_, fun hcases ↦ ?_⟩
  · by_cases hx0 : x = 0
    · exact Or.inl hx0
    · rw [isLinOptFixedPt_iff, linOptSet_closedBall_of_ne_zero hr hx0, Set.mem_singleton_iff] at hfp
      have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hc_eq : ((‖x‖ - r) / ‖x‖) • x = c := by
        rw [sub_div, div_self hnx.ne', sub_smul, one_smul]
        calc x - (r / ‖x‖) • x = (c + (r / ‖x‖) • x) - (r / ‖x‖) • x := by rw [← hfp]
          _ = c := add_sub_cancel_right _ _
      have habs : |‖x‖ - r| = ‖c‖ := by
        simpa [norm_smul, abs_div, abs_of_pos hnx, div_mul_cancel₀ _ hnx.ne'] using
          congrArg norm hc_eq
      have hxr_ne : ‖x‖ - r ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at habs; linarith
      have hx_eq : x = (‖x‖ / (‖x‖ - r)) • c := by
        rw [← hc_eq, smul_smul, div_mul_div_cancel₀ hxr_ne, div_self hnx.ne', one_smul]
      rcases abs_cases (‖x‖ - r) with ⟨hpos, _⟩ | ⟨hneg, _⟩
      · refine Or.inr (Or.inl ?_)
        rw [hx_eq, diskFarFixedPt_eq_smul hc r, show ‖x‖ = ‖c‖ + r by linarith]; congr 2; linarith
      · refine Or.inr (Or.inr ?_)
        rw [hx_eq, diskNearFixedPt_eq_smul hc r, show ‖x‖ = r - ‖c‖ by linarith]; congr 1
        rw [show r - ‖c‖ - r = -‖c‖ by ring]; field_simp [hnc.ne']; ring
  · rcases hcases with rfl | rfl | rfl
    · simpa [isLinOptFixedPt_def, dist_zero_left] using hcr
    · rw [isLinOptFixedPt_iff, linOptSet_closedBall_diskFarFixedPt hc hr]; exact Set.mem_singleton _
    · rcases lt_or_eq_of_le hcr with hlt | heq
      · rw [isLinOptFixedPt_iff, linOptSet_closedBall_diskNearFixedPt hc hlt]
        exact Set.mem_singleton _
      · have hzero : diskNearFixedPt c r = 0 := by
          rw [diskNearFixedPt_eq_smul hc r, heq, sub_self, zero_div, zero_smul]
        simpa [hzero, isLinOptFixedPt_def, dist_zero_left] using hcr

/-- For `c ≠ 0` and `‖c‖ < r`, `diskNearFixedPt c r` does not satisfy
`Papers.arxiv_2012_02213.IsRepellingLinOptFixedPt`. -/
theorem not_isRepellingLinOptFixedPt_diskNearFixedPt {c : E} {r : ℝ} (hc : c ≠ 0) (hcr : ‖c‖ < r) :
    ¬ IsRepellingLinOptFixedPt (Metric.closedBall c r) (diskNearFixedPt c r) :=
  not_isRepellingLinOptFixedPt_of_zero_mem_of_linOptSet_eq_singleton (convex_closedBall c r)
    (by simpa [dist_zero_left] using hcr.le)
    (fun h0 ↦ by have hn := norm_diskNearFixedPt hc hcr.le; rw [h0, norm_zero] at hn; linarith)
    (linOptSet_closedBall_diskNearFixedPt hc hcr)

end ClosedBallGeneral

section ClosedBallFiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Global convergence on an off-centered closed ball**: in finite dimensions, for `c ≠ 0` and
`‖c‖ ≤ r`, every iterated sequence on `Metric.closedBall c r` starting off `{-(t • c) | 0 ≤ t}`
converges to `diskFarFixedPt c r`. -/
theorem tendsto_diskFarFixedPt_of_isLinOptIterSeq {c : E} {r : ℝ} (hc : c ≠ 0) (hcr : ‖c‖ ≤ r)
    {seq : ℕ → E} (hseq : IsLinOptIterSeq (Metric.closedBall c r) seq)
    (hnot_ray : ¬ ∃ t : ℝ, 0 ≤ t ∧ seq 0 = -(t • c)) :
    Filter.Tendsto seq Filter.atTop (nhds (diskFarFixedPt c r)) := by
  have hnc : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hr : 0 < r := hnc.trans_le hcr
  have hx0_ne : seq 0 ≠ 0 := fun h0 ↦ hnot_ray ⟨0, le_rfl, by simp [h0]⟩
  have hnx0 : 0 < ‖seq 0‖ := norm_pos_iff.mpr hx0_ne
  set u : E := (‖seq 0‖⁻¹) • seq 0
  set v : E := -((‖c‖⁻¹) • c)
  have hu_norm : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hnx0.ne']
  have hv_norm : ‖v‖ = 1 := by simp [v, norm_smul, inv_mul_cancel₀ hnc.ne']
  have huv_ne : u ≠ v := fun huv ↦ hnot_ray ⟨‖seq 0‖ / ‖c‖, div_nonneg hnx0.le hnc.le, by
    calc seq 0 = ‖seq 0‖ • u := by dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hnx0.ne', one_smul]
      _ = ‖seq 0‖ • v := by rw [huv]
      _ = -((‖seq 0‖ / ‖c‖) • c) := by dsimp [v]; rw [smul_neg, smul_smul, div_eq_mul_inv]⟩
  have hinner_gt : -‖c‖ < ⟪u, c⟫_ℝ := by
    have hpos : 0 < ‖u - v‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr huv_ne)
    rw [norm_sub_sq_real, hu_norm, hv_norm] at hpos
    have huv_lt : -(‖c‖⁻¹ * ⟪u, c⟫_ℝ) < 1 := by
      have : ⟪u, v⟫_ℝ = -(‖c‖⁻¹ * ⟪u, c⟫_ℝ) := by dsimp [v]; rw [inner_neg_right, inner_smul_right]
      linarith
    have hmul := mul_lt_mul_of_pos_left huv_lt hnc
    have hcancel : ‖c‖ * -(‖c‖⁻¹ * ⟪u, c⟫_ℝ) = -⟪u, c⟫_ℝ := by field_simp [hnc.ne']
    linarith
  have hseq1_eq : seq 1 = c + r • u := by
    have h1 := hseq.succ_mem_linOptSet 0
    rw [linOptSet_closedBall_of_ne_zero hr hx0_ne, Set.mem_singleton_iff] at h1
    rw [h1]; dsimp [u]; rw [smul_smul, div_eq_mul_inv]
  have hseq1_gt : (r - ‖c‖) ^ 2 < ‖seq 1‖ ^ 2 := by
    rw [hseq1_eq, norm_add_sq_real, norm_smul, Real.norm_of_nonneg hr.le, hu_norm, mul_one,
      inner_smul_right, real_inner_comm u c]
    nlinarith
  have hfin : {p : E | IsLinOptFixedPt (Metric.closedBall c r) p}.Finite :=
    (({0, diskFarFixedPt c r, diskNearFixedPt c r} : Set E).toFinite).subset fun p hp ↦ by
      simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using
        (isLinOptFixedPt_closedBall_iff hc hcr).mp hp
  obtain ⟨p, hp_fp, hp_lim⟩ :=
    exists_tendsto_isLinOptFixedPt_of_finite (isCompact_closedBall c r) hfin hseq
  have hp_gt : (r - ‖c‖) ^ 2 < ‖p‖ ^ 2 := hseq1_gt.trans_le <|
    ge_of_tendsto (((continuous_norm.pow 2).tendsto p).comp hp_lim) <|
      Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ norm_sq_mono_of_isLinOptIterSeq hseq hk⟩
  rcases (isLinOptFixedPt_closedBall_iff hc hcr).mp hp_fp with rfl | rfl | rfl
  · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hp_gt
    linarith [sq_nonneg (r - ‖c‖)]
  · exact hp_lim
  · rw [norm_diskNearFixedPt hc hcr] at hp_gt; linarith

/-- On a finite-dimensional ball `Metric.closedBall c r` (`c ≠ 0`, `‖c‖ ≤ r`), `diskFarFixedPt c r`
is an attractive fixed point. -/
theorem isAttractiveLinOptFixedPt_diskFarFixedPt {c : E} {r : ℝ} (hc : c ≠ 0) (hcr : ‖c‖ ≤ r) :
    IsAttractiveLinOptFixedPt (Metric.closedBall c r) (diskFarFixedPt c r) := by
  have hnc : 0 < ‖c‖ := norm_pos_iff.mpr hc
  refine isAttractiveLinOptFixedPt_iff.mpr
    ⟨(isLinOptFixedPt_closedBall_iff hc hcr).mpr (Or.inr (Or.inl rfl)), ‖c‖, hnc,
      fun seq hseq h0 ↦ tendsto_diskFarFixedPt_of_isLinOptIterSeq hc hcr hseq ?_⟩
  rintro ⟨t, ht, hray⟩
  have hsub : diskFarFixedPt c r - seq 0 = ((‖c‖ + r) / ‖c‖ + t) • c := by
    rw [hray, diskFarFixedPt_eq_smul hc r, sub_neg_eq_add, add_smul]
  have hpos : 0 ≤ (‖c‖ + r) / ‖c‖ + t := add_nonneg (div_nonneg (by linarith) hnc.le) ht
  rw [hsub, norm_smul, Real.norm_of_nonneg hpos, add_mul, div_mul_cancel₀ _ hnc.ne'] at h0
  nlinarith

/-- On a finite-dimensional ball `Metric.closedBall c r` (`c ≠ 0`, `‖c‖ < r`), `diskNearFixedPt c r`
satisfies `Papers.arxiv_2012_02213.IsRayRepellingLinOptFixedPt`. -/
theorem isRayRepellingLinOptFixedPt_diskNearFixedPt {c : E} {r : ℝ} (hc : c ≠ 0) (hcr : ‖c‖ < r) :
    IsRayRepellingLinOptFixedPt (Metric.closedBall c r) (diskNearFixedPt c r) := by
  have hnc : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hr : 0 < r := hnc.trans hcr
  let ε : ℝ := (r - ‖c‖) / 2
  refine isRayRepellingLinOptFixedPt_iff.mpr
    ⟨(isLinOptFixedPt_closedBall_iff hc hcr.le).mpr (Or.inr (Or.inr rfl)),
      ε, half_pos (sub_pos.mpr hcr), fun seq hseq h0 hnot_pos_ray ↦ ?_⟩
  have hnot_ray : ¬ ∃ t : ℝ, 0 ≤ t ∧ seq 0 = -(t • c) := by
    rintro ⟨t, ht, hray⟩
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp only [zero_smul, neg_zero] at hray
      rw [hray, sub_zero, norm_diskNearFixedPt hc hcr.le] at h0; dsimp [ε] at h0; linarith
    · refine hnot_pos_ray ⟨t * ‖c‖ / (r - ‖c‖), div_pos (mul_pos ht_pos hnc) (sub_pos.mpr hcr), ?_⟩
      have hnear : diskNearFixedPt c r = -(((r - ‖c‖) / ‖c‖) • c) := by
        rw [diskNearFixedPt_eq_smul hc r, ← neg_smul]; congr 1; ring
      rw [hnear, smul_neg, smul_smul, hray]; congr 1; congr 1
      field_simp [hnc.ne', (sub_pos.mpr hcr).ne']
  have hlim := tendsto_diskFarFixedPt_of_isLinOptIterSeq hc hcr.le hseq hnot_ray
  have hdist_lim :
      Filter.Tendsto (fun k ↦ ‖seq k - diskNearFixedPt c r‖) Filter.atTop (nhds (2 * r)) := by
    have hfar_near : ‖diskFarFixedPt c r - diskNearFixedPt c r‖ = 2 * r := by
      have hdiff : diskFarFixedPt c r - diskNearFixedPt c r = (2 * (r / ‖c‖)) • c := by
        rw [diskFarFixedPt_def, diskNearFixedPt_def]; module
      rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc,
        div_mul_cancel₀ _ hnc.ne']
    simpa only [Function.comp_def, hfar_near] using
      (continuous_norm.tendsto (diskFarFixedPt c r - diskNearFixedPt c r)).comp
        (hlim.sub_const (diskNearFixedPt c r))
  exact (hdist_lim.eventually (lt_mem_nhds (by dsimp [ε]; linarith))).exists

end ClosedBallFiniteDimensional

section OffCenterDiskWitnesses

/-- Concrete off-center planar disk center `(1 / 2, 0)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def offCenterDiskCenter : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
theorem offCenterDiskCenter_def : offCenterDiskCenter = WithLp.toLp 2 ![1 / 2, 0] := rfl
@[simp, grind =]
theorem offCenterDiskCenter_ofLp (i : Fin 2) :
    offCenterDiskCenter.ofLp i = (![1 / 2, 0] : Fin 2 → ℝ) i := rfl

private lemma norm_sq_fin2_eq (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private lemma norm_offCenterDiskCenter : ‖offCenterDiskCenter‖ = 1 / 2 :=
  (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp (by rw [norm_sq_fin2_eq]; norm_num)

private lemma offCenterDiskCenter_ne_zero : offCenterDiskCenter ≠ 0 :=
  fun h ↦ by have hn := norm_offCenterDiskCenter; rw [h, norm_zero] at hn; norm_num at hn

/-- **Concrete planar counterexample on `Metric.closedBall (1/2, 0) 1`**: `0` is a fixed point
distinct from `diskFarFixedPt` and `diskNearFixedPt`, and both `0` and `(1 / 2) • diskNearFixedPt`
admit iterated sequences not converging to `diskFarFixedPt`. -/
theorem offCenterDisk_zero_and_ray_counterexample :
    let c := offCenterDiskCenter
    let Δ := Metric.closedBall c 1
    let A := diskFarFixedPt c 1
    let R := diskNearFixedPt c 1
    let x₀ : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • R
    (c ≠ 0 ∧ ‖c‖ < 1 ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ Δ) ∧
      (IsLinOptFixedPt Δ 0 ∧ (0 : EuclideanSpace ℝ (Fin 2)) ≠ A ∧
        (0 : EuclideanSpace ℝ (Fin 2)) ≠ R) ∧
      (IsLinOptIterSeq Δ (fun _ ↦ 0) ∧
        ¬ Filter.Tendsto (fun _ : ℕ ↦ (0 : EuclideanSpace ℝ (Fin 2))) Filter.atTop (nhds A)) ∧
      (x₀ ∈ Δ ∧ x₀ ≠ 0 ∧ x₀ ≠ R ∧
        ∃ seq : ℕ → EuclideanSpace ℝ (Fin 2),
          seq 0 = x₀ ∧ IsLinOptIterSeq Δ seq ∧
            ¬ Filter.Tendsto seq Filter.atTop (nhds A)) := by
  dsimp only
  have hc_ne := offCenterDiskCenter_ne_zero
  have hc_norm := norm_offCenterDiskCenter
  have hc_lt : ‖offCenterDiskCenter‖ < 1 := by linarith
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Metric.closedBall offCenterDiskCenter 1 := by
    simpa [dist_zero_left] using hc_lt.le
  have h0_fp : IsLinOptFixedPt (Metric.closedBall offCenterDiskCenter 1) 0 :=
    isLinOptFixedPt_zero_iff.mpr h0_mem
  have hA_norm : ‖diskFarFixedPt offCenterDiskCenter 1‖ = 3 / 2 := by
    rw [norm_diskFarFixedPt hc_ne zero_le_one, hc_norm]; norm_num
  have hR_norm : ‖diskNearFixedPt offCenterDiskCenter 1‖ = 1 / 2 := by
    rw [norm_diskNearFixedPt hc_ne hc_lt.le, hc_norm]; norm_num
  have h0_ne_A : (0 : EuclideanSpace ℝ (Fin 2)) ≠ diskFarFixedPt offCenterDiskCenter 1 :=
    fun h ↦ by rw [← h, norm_zero] at hA_norm; norm_num at hA_norm
  have h0_ne_R : (0 : EuclideanSpace ℝ (Fin 2)) ≠ diskNearFixedPt offCenterDiskCenter 1 :=
    fun h ↦ by simp [← h] at hR_norm
  refine ⟨⟨hc_ne, hc_lt, h0_mem⟩, ⟨h0_fp, h0_ne_A, h0_ne_R⟩,
    ⟨isLinOptIterSeq_const h0_fp, fun hlim ↦
      h0_ne_A (tendsto_nhds_unique tendsto_const_nhds hlim)⟩, ?_⟩
  set R := diskNearFixedPt offCenterDiskCenter 1
  set x₀ : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • R
  have hR_mem := ((isLinOptFixedPt_closedBall_iff hc_ne hc_lt.le).mpr (Or.inr (Or.inr rfl))).mem
  have hx₀_mem : x₀ ∈ Metric.closedBall offCenterDiskCenter 1 := by
    simpa [x₀] using (convex_closedBall offCenterDiskCenter 1) hR_mem h0_mem
      (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hx₀_norm : ‖x₀‖ = 1 / 4 := by simp [x₀, norm_smul, hR_norm]; norm_num
  refine ⟨hx₀_mem, fun h ↦ by simp [h] at hx₀_norm,
    fun h ↦ by rw [h, hR_norm] at hx₀_norm; norm_num at hx₀_norm,
    fun k ↦ if k = 0 then x₀ else R, rfl, isLinOptIterSeq_iff.mpr ⟨hx₀_mem, fun k ↦ ?_⟩,
    fun hlim ↦ ?_⟩
  · cases k with
    | zero =>
      dsimp [x₀]
      rw [linOptSet_smul_pos (by norm_num), linOptSet_closedBall_diskNearFixedPt hc_ne hc_lt]
      exact Set.mem_singleton R
    | succ j =>
      dsimp; rw [linOptSet_closedBall_diskNearFixedPt hc_ne hc_lt]; exact Set.mem_singleton R
  · have hlim_R : Filter.Tendsto (fun k : ℕ ↦ if k = 0 then x₀ else R) Filter.atTop (nhds R) :=
      tendsto_atTop_of_eventually_const (i₀ := 1) fun k hk ↦ by simp [Nat.ne_of_gt hk]
    exact (diskFarFixedPt_ne_diskNearFixedPt hc_ne zero_lt_one).symm
      (tendsto_nhds_unique hlim_R hlim)

/-- **Off-ray convergence witness near `diskNearFixedPt`**: `(-3 / 8, 1 / 8)` lies in
`Metric.closedBall offCenterDiskCenter 1` strictly closer to `diskNearFixedPt` than to
`diskFarFixedPt`, and every iterated sequence starting there converges to `diskFarFixedPt`. -/
theorem offCenterDisk_offRay_near_repelling_tendsto :
    let c := offCenterDiskCenter
    let Δ := Metric.closedBall c 1
    let A := diskFarFixedPt c 1
    let R := diskNearFixedPt c 1
    ∃ x₀ ∈ Δ, ‖x₀ - R‖ < ‖x₀ - A‖ ∧
      (∃ seq : ℕ → EuclideanSpace ℝ (Fin 2), seq 0 = x₀ ∧ IsLinOptIterSeq Δ seq) ∧
      ∀ seq : ℕ → EuclideanSpace ℝ (Fin 2), IsLinOptIterSeq Δ seq → seq 0 = x₀ →
        Filter.Tendsto seq Filter.atTop (nhds A) := by
  dsimp only
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-3 / 8, 1 / 8]
  have hx₀_mem : x₀ ∈ Metric.closedBall offCenterDiskCenter 1 := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [norm_sq_fin2_eq]; norm_num [x₀])
  have hdist :
      ‖x₀ - diskNearFixedPt offCenterDiskCenter 1‖ <
        ‖x₀ - diskFarFixedPt offCenterDiskCenter 1‖ :=
    (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [norm_sq_fin2_eq, norm_sq_fin2_eq, diskNearFixedPt_def, diskFarFixedPt_def,
        norm_offCenterDiskCenter]
      norm_num [x₀]
  refine ⟨x₀, hx₀_mem, hdist,
    exists_isLinOptIterSeq_of_isCompact (isCompact_closedBall _ _) hx₀_mem,
    fun seq hseq h0 ↦ tendsto_diskFarFixedPt_of_isLinOptIterSeq offCenterDiskCenter_ne_zero
      (by linarith [norm_offCenterDiskCenter]) hseq ?_⟩
  rintro ⟨t, _, hray⟩
  have hcoord1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) (h0.symm.trans hray)
  norm_num [x₀] at hcoord1

end OffCenterDiskWitnesses

section CenteredClosedBall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Fixed-point classification on an origin-centered closed ball**: for `0 < r`, `x : E` is a
fixed point on `Metric.closedBall 0 r` if and only if `x = 0` or `x ∈ Metric.sphere 0 r`. -/
theorem isLinOptFixedPt_closedBall_zero_iff {x : E} {r : ℝ} (hr : 0 < r) :
    IsLinOptFixedPt (Metric.closedBall (0 : E) r) x ↔ x = 0 ∨ x ∈ Metric.sphere (0 : E) r := by
  by_cases hx0 : x = 0
  · subst hx0; simp [hr.le]
  · rw [isLinOptFixedPt_iff, linOptSet_closedBall_of_ne_zero hr hx0, Set.mem_singleton_iff,
      zero_add, Metric.mem_sphere, dist_zero_right]
    refine ⟨fun h ↦ Or.inr ?_, fun h ↦ ?_⟩
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      simpa [norm_smul, abs_of_pos hr, abs_of_pos hnx, div_mul_cancel₀ _ hnx.ne'] using
        congrArg norm h
    · rcases h with rfl | hnorm
      · exact False.elim (hx0 rfl)
      · rw [hnorm, div_self hr.ne', one_smul]

/-- Every point on `Metric.sphere 0 r` (`0 < r`) is a fixed point on `Metric.closedBall 0 r`. -/
theorem isLinOptFixedPt_closedBall_zero_of_mem_sphere {x : E} {r : ℝ} (hr : 0 < r)
    (hx : x ∈ Metric.sphere (0 : E) r) :
    IsLinOptFixedPt (Metric.closedBall (0 : E) r) x :=
  (isLinOptFixedPt_closedBall_zero_iff hr).mpr (Or.inr hx)

/-- No boundary point `x ∈ Metric.sphere 0 r` (`0 < r`) of `Metric.closedBall 0 r` satisfies
`Papers.arxiv_2012_02213.IsRepellingLinOptFixedPt`. -/
theorem not_isRepellingLinOptFixedPt_closedBall_zero_of_mem_sphere {x : E} {r : ℝ} (hr : 0 < r)
    (hx : x ∈ Metric.sphere (0 : E) r) :
    ¬ IsRepellingLinOptFixedPt (Metric.closedBall (0 : E) r) x := by
  have hx_norm : ‖x‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hx
  have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx_norm; linarith
  refine not_isRepellingLinOptFixedPt_of_zero_mem_of_linOptSet_eq_singleton
    (convex_closedBall 0 r) (Metric.mem_closedBall_self hr.le) hx_ne ?_
  rw [linOptSet_closedBall_of_ne_zero hr hx_ne, zero_add, hx_norm, div_self hr.ne', one_smul]

private lemma sphere_not_stability [FiniteDimensional ℝ E] (hdim : 2 ≤ Module.finrank ℝ E)
    {x : E} {r : ℝ} (hr : 0 < r) (hx : x ∈ Metric.sphere (0 : E) r) :
    ¬ IsAttractiveLinOptFixedPt (Metric.closedBall (0 : E) r) x ∧
      ¬ IsRayRepellingLinOptFixedPt (Metric.closedBall (0 : E) r) x := by
  have hx_norm : ‖x‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hx
  have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx_norm; linarith
  let K : Submodule ℝ E := ℝ ∙ x
  have horth_ne_bot : Kᗮ ≠ ⊥ := fun hbot ↦ by
    have hsum := K.finrank_add_finrank_orthogonal
    rw [hbot, finrank_bot, finrank_span_singleton hx_ne, add_zero] at hsum; omega
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne_bot
  have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  let v : E := (r / ‖w‖) • w
  have hv_norm : ‖v‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr.le hnw.le), div_mul_cancel₀ _ hnw.ne']
  have hv_ne : v ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv_norm; linarith
  have horth : ⟪x, v⟫_ℝ = 0 := by
    simp [v, inner_smul_right, (Submodule.mem_orthogonal_singleton_iff_inner_right).mp hw_mem]
  have h := not_stability_of_circle_fixedPts (Δ := Metric.closedBall (0 : E) r)
    (c₀ := 0) (u := x) hv_ne horth (inner_zero_left v) fun θ ↦ by
      refine isLinOptFixedPt_closedBall_zero_of_mem_sphere hr ?_
      rw [zero_add, Metric.mem_sphere, dist_zero_right]
      refine (sq_eq_sq₀ (norm_nonneg _) hr.le).mp ?_
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hx_norm,
        hv_norm, inner_smul_left, inner_smul_right, horth]
      nlinarith [sq_abs (Real.cos θ), sq_abs (Real.sin θ), Real.cos_sq_add_sin_sq θ]
  rw [zero_add] at h
  exact ⟨h.1, h.2.1⟩

/-- In dimension at least `2`, no `x ∈ Metric.sphere 0 r` (`0 < r`) is an attractive fixed point on
`Metric.closedBall 0 r`. -/
theorem not_isAttractiveLinOptFixedPt_closedBall_zero_of_mem_sphere [FiniteDimensional ℝ E]
    (hdim : 2 ≤ Module.finrank ℝ E) {x : E} {r : ℝ} (hr : 0 < r)
    (hx : x ∈ Metric.sphere (0 : E) r) :
    ¬ IsAttractiveLinOptFixedPt (Metric.closedBall (0 : E) r) x :=
  (sphere_not_stability hdim hr hx).1

/-- In dimension at least `2`, no `x ∈ Metric.sphere 0 r` (`0 < r`) satisfies
`Papers.arxiv_2012_02213.IsRayRepellingLinOptFixedPt` on `Metric.closedBall 0 r`. -/
theorem not_isRayRepellingLinOptFixedPt_closedBall_zero_of_mem_sphere [FiniteDimensional ℝ E]
    (hdim : 2 ≤ Module.finrank ℝ E) {x : E} {r : ℝ} (hr : 0 < r)
    (hx : x ∈ Metric.sphere (0 : E) r) :
    ¬ IsRayRepellingLinOptFixedPt (Metric.closedBall (0 : E) r) x :=
  (sphere_not_stability hdim hr hx).2

end CenteredClosedBall

/-! ### 2. Origin-centered planar ellipses -/

section PlanarEllipse

/-- Origin-centered axis-aligned planar ellipse
`{u ∈ EuclideanSpace ℝ (Fin 2) | (u₀ / a) ^ 2 + (u₁ / b) ^ 2 ≤ 1}`. -/
def planarEllipse (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {u | (u.ofLp 0 / a) ^ 2 + (u.ofLp 1 / b) ^ 2 ≤ 1}

theorem planarEllipse_def (a b : ℝ) :
    planarEllipse a b =
      {u : EuclideanSpace ℝ (Fin 2) | (u.ofLp 0 / a) ^ 2 + (u.ofLp 1 / b) ^ 2 ≤ 1} := rfl

@[simp, grind =]
theorem mem_planarEllipse_iff {a b : ℝ} {u : EuclideanSpace ℝ (Fin 2)} :
    u ∈ planarEllipse a b ↔ (u.ofLp 0 / a) ^ 2 + (u.ofLp 1 / b) ^ 2 ≤ 1 := Iff.rfl

/-- The origin belongs to `planarEllipse a b` for every `a b : ℝ`. -/
theorem zero_mem_planarEllipse (a b : ℝ) : (0 : EuclideanSpace ℝ (Fin 2)) ∈ planarEllipse a b := by
  simp

/-- The planar ellipse `planarEllipse a b` is convex for every `a b : ℝ`. -/
theorem convex_planarEllipse (a b : ℝ) : Convex ℝ (planarEllipse a b) := by
  let f : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun u := WithLp.toLp 2 ![u.ofLp 0 / a, u.ofLp 1 / b]
      map_add' u v := by ext i; fin_cases i <;> simp [add_div]
      map_smul' c u := by ext i; fin_cases i <;> simp [mul_div_assoc] }
  have hpre : planarEllipse a b = f ⁻¹' Metric.closedBall 0 1 := by
    ext u
    rw [mem_planarEllipse_iff, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right,
      ← sq_le_sq₀ (norm_nonneg _) zero_le_one, norm_sq_fin2_eq]
    simp [f]
  rw [hpre]; exact (convex_closedBall 0 1).linear_preimage f

/-- For `0 < a` and `0 < b`, `planarEllipse a b` is compact in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isCompact_planarEllipse {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsCompact (planarEllipse a b) := by
  have h0 : Continuous fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 0 :=
    (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)
  have h1 : Continuous fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 1 :=
    (continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (a + b)).of_isClosed_subset
    (isClosed_le (((h0.div_const a).pow 2).add ((h1.div_const b).pow 2)) continuous_const)
    fun u hu ↦ ?_
  rw [mem_planarEllipse_iff] at hu; rw [Metric.mem_closedBall, dist_zero_right]
  have hu0 : u.ofLp 0 ^ 2 ≤ a ^ 2 :=
    (div_le_one (sq_pos_of_pos ha)).mp (by rw [← div_pow]; linarith [sq_nonneg (u.ofLp 1 / b)])
  have hu1 : u.ofLp 1 ^ 2 ≤ b ^ 2 :=
    (div_le_one (sq_pos_of_pos hb)).mp (by rw [← div_pow]; linarith [sq_nonneg (u.ofLp 0 / a)])
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (by rw [norm_sq_fin2_eq]; nlinarith)

/-- Positive major-axis endpoint `(a, 0)` of `planarEllipse a b`. -/
noncomputable def ellipseMajorPos (a : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, 0]
theorem ellipseMajorPos_def (a : ℝ) : ellipseMajorPos a = WithLp.toLp 2 ![a, 0] := rfl
@[simp, grind =]
theorem ellipseMajorPos_ofLp (a : ℝ) (i : Fin 2) :
    (ellipseMajorPos a).ofLp i = (![a, 0] : Fin 2 → ℝ) i := rfl

/-- Negative major-axis endpoint `(-a, 0)` of `planarEllipse a b`. -/
noncomputable def ellipseMajorNeg (a : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-a, 0]
theorem ellipseMajorNeg_def (a : ℝ) : ellipseMajorNeg a = WithLp.toLp 2 ![-a, 0] := rfl
@[simp, grind =]
theorem ellipseMajorNeg_ofLp (a : ℝ) (i : Fin 2) :
    (ellipseMajorNeg a).ofLp i = (![-a, 0] : Fin 2 → ℝ) i := rfl

/-- Positive minor-axis endpoint `(0, b)` of `planarEllipse a b`. -/
noncomputable def ellipseMinorPos (b : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, b]
theorem ellipseMinorPos_def (b : ℝ) : ellipseMinorPos b = WithLp.toLp 2 ![0, b] := rfl
@[simp, grind =]
theorem ellipseMinorPos_ofLp (b : ℝ) (i : Fin 2) :
    (ellipseMinorPos b).ofLp i = (![0, b] : Fin 2 → ℝ) i := rfl

/-- Negative minor-axis endpoint `(0, -b)` of `planarEllipse a b`. -/
noncomputable def ellipseMinorNeg (b : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -b]
theorem ellipseMinorNeg_def (b : ℝ) : ellipseMinorNeg b = WithLp.toLp 2 ![0, -b] := rfl
@[simp, grind =]
theorem ellipseMinorNeg_ofLp (b : ℝ) (i : Fin 2) :
    (ellipseMinorNeg b).ofLp i = (![0, -b] : Fin 2 → ℝ) i := rfl

private lemma inner_fin2_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [RCLike.inner_apply, mul_comm]

/-- **Support maximizer on a planar ellipse**: for `0 < a`, `0 < b`, and `x ≠ 0`, `linOptSet` on
`planarEllipse a b` in direction `x` is the singleton
`{(a ^ 2 * x₀ / √((a * x₀) ^ 2 + (b * x₁) ^ 2), b ^ 2 * x₁ / √((a * x₀) ^ 2 + (b * x₁) ^ 2))}`. -/
theorem linOptSet_planarEllipse_of_ne_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    linOptSet (planarEllipse a b) x =
      {WithLp.toLp 2 ![a ^ 2 * x.ofLp 0 / √((a * x.ofLp 0) ^ 2 + (b * x.ofLp 1) ^ 2),
        b ^ 2 * x.ofLp 1 / √((a * x.ofLp 0) ^ 2 + (b * x.ofLp 1) ^ 2)]} := by
  have hsum_pos : 0 < (a * x.ofLp 0) ^ 2 + (b * x.ofLp 1) ^ 2 := by
    by_contra hle
    have hx0 : x.ofLp 0 = 0 := (mul_eq_zero.mp
      (by nlinarith [sq_nonneg (a * x.ofLp 0), sq_nonneg (b * x.ofLp 1)])).resolve_left ha.ne'
    have hx1 : x.ofLp 1 = 0 := (mul_eq_zero.mp
      (by nlinarith [sq_nonneg (a * x.ofLp 0), sq_nonneg (b * x.ofLp 1)])).resolve_left hb.ne'
    exact hx (by ext i; fin_cases i <;> simp [hx0, hx1])
  set s : ℝ := √((a * x.ofLp 0) ^ 2 + (b * x.ofLp 1) ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hsum_pos
  have hs_sq : s ^ 2 = (a * x.ofLp 0) ^ 2 + (b * x.ofLp 1) ^ 2 := Real.sq_sqrt hsum_pos.le
  let y₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a ^ 2 * x.ofLp 0 / s, b ^ 2 * x.ofLp 1 / s]
  have hy₀_mem : y₀ ∈ planarEllipse a b := by
    rw [mem_planarEllipse_iff]
    have hcalc : (a ^ 2 * x.ofLp 0 / s / a) ^ 2 + (b ^ 2 * x.ofLp 1 / s / b) ^ 2 = 1 := by
      field_simp [ha.ne', hb.ne', hs_pos.ne']; linarith [hs_sq]
    exact hcalc.le
  have hy₀_inner : ⟪x, y₀⟫_ℝ = s := by
    rw [inner_fin2_eq]; dsimp [y₀]; field_simp [hs_pos.ne']; linarith [hs_sq]
  have hsq_ident : ∀ z ∈ planarEllipse a b,
      s * ((z.ofLp 0 / a - a * x.ofLp 0 / s) ^ 2 + (z.ofLp 1 / b - b * x.ofLp 1 / s) ^ 2) ≤
        2 * (s - ⟪x, z⟫_ℝ) := fun z hz ↦ by
    rw [mem_planarEllipse_iff] at hz; rw [inner_fin2_eq]
    have halg :
        s * ((z.ofLp 0 / a - a * x.ofLp 0 / s) ^ 2 + (z.ofLp 1 / b - b * x.ofLp 1 / s) ^ 2) =
          s * ((z.ofLp 0 / a) ^ 2 + (z.ofLp 1 / b) ^ 2) +
            ((a * x.ofLp 0) ^ 2 + (b * x.ofLp 1) ^ 2) / s -
              2 * (x.ofLp 0 * z.ofLp 0 + x.ofLp 1 * z.ofLp 1) := by
      field_simp [ha.ne', hb.ne', hs_pos.ne']; ring
    have hs_div : ((a * x.ofLp 0) ^ 2 + (b * x.ofLp 1) ^ 2) / s = s := by
      rw [← hs_sq, sq, mul_div_cancel_right₀ _ hs_pos.ne']
    linarith [mul_le_mul_of_nonneg_left hz hs_pos.le]
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨⟨hy₀_mem, fun z hz ↦ ?_⟩, fun y hy ↦ ?_⟩
  · rw [hy₀_inner]
    linarith [hsq_ident z hz, show 0 ≤ s * ((z.ofLp 0 / a - a * x.ofLp 0 / s) ^ 2 +
      (z.ofLp 1 / b - b * x.ofLp 1 / s) ^ 2) by positivity]
  · obtain ⟨hy_mem, hmax⟩ := mem_linOptSet_iff.mp hy
    have hge := hmax y₀ hy₀_mem
    rw [hy₀_inner] at hge
    have hsum0 :
        (y.ofLp 0 / a - a * x.ofLp 0 / s) ^ 2 + (y.ofLp 1 / b - b * x.ofLp 1 / s) ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right ((hsq_ident y hy_mem).trans (by linarith)) hs_pos
    have hy0 : y.ofLp 0 = a ^ 2 * x.ofLp 0 / s := by
      have h0 : y.ofLp 0 / a = a * x.ofLp 0 / s := by
        nlinarith [sq_nonneg (y.ofLp 0 / a - a * x.ofLp 0 / s),
          sq_nonneg (y.ofLp 1 / b - b * x.ofLp 1 / s)]
      field_simp [ha.ne', hs_pos.ne'] at h0 ⊢; linarith
    have hy1 : y.ofLp 1 = b ^ 2 * x.ofLp 1 / s := by
      have h1 : y.ofLp 1 / b = b * x.ofLp 1 / s := by
        nlinarith [sq_nonneg (y.ofLp 0 / a - a * x.ofLp 0 / s),
          sq_nonneg (y.ofLp 1 / b - b * x.ofLp 1 / s)]
      field_simp [hb.ne', hs_pos.ne'] at h1 ⊢; linarith
    ext i; fin_cases i <;> simp [hy0, hy1]

private lemma neg_mem_planarEllipse_iff {a b : ℝ} {z : EuclideanSpace ℝ (Fin 2)} :
    -z ∈ planarEllipse a b ↔ z ∈ planarEllipse a b := by simp [mem_planarEllipse_iff, neg_div]

private lemma mem_linOptSet_neg_planarEllipse_iff {a b : ℝ} {x y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ linOptSet (planarEllipse a b) (-x) ↔ -y ∈ linOptSet (planarEllipse a b) x := by
  rw [mem_linOptSet_iff, mem_linOptSet_iff, neg_mem_planarEllipse_iff]
  exact and_congr_right fun _ ↦ ⟨fun h z hz ↦ by
      simpa [inner_neg_left, inner_neg_right] using h (-z) (neg_mem_planarEllipse_iff.mpr hz),
    fun h z hz ↦ by
      simpa [inner_neg_left, inner_neg_right] using h (-z) (neg_mem_planarEllipse_iff.mpr hz)⟩

private lemma neg_ellipseMajorPos (a : ℝ) : -ellipseMajorPos a = ellipseMajorNeg a := by
  ext i; fin_cases i <;> simp

private lemma neg_ellipseMinorPos (b : ℝ) : -ellipseMinorPos b = ellipseMinorNeg b := by
  ext i; fin_cases i <;> simp

private lemma linOptSet_ellipseMajorPos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    linOptSet (planarEllipse a b) (ellipseMajorPos a) = {ellipseMajorPos a} := by
  have hne : ellipseMajorPos a ≠ 0 := fun h ↦
    ha.ne' (by simpa using congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 0) h)
  rw [linOptSet_planarEllipse_of_ne_zero ha hb hne]
  have hsqrt : √((a * a) ^ 2) = a ^ 2 := by rw [← sq, Real.sqrt_sq (sq_nonneg a)]
  congr 1; ext i; fin_cases i <;> simp [hsqrt, ha.ne']

private lemma linOptSet_ellipseMinorPos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    linOptSet (planarEllipse a b) (ellipseMinorPos b) = {ellipseMinorPos b} := by
  have hne : ellipseMinorPos b ≠ 0 := fun h ↦
    hb.ne' (by simpa using congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 1) h)
  rw [linOptSet_planarEllipse_of_ne_zero ha hb hne]
  have hsqrt : √((b * b) ^ 2) = b ^ 2 := by rw [← sq, Real.sqrt_sq (sq_nonneg b)]
  congr 1; ext i; fin_cases i <;> simp [hsqrt, hb.ne']

private lemma linOptSet_ellipseMajorNeg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    linOptSet (planarEllipse a b) (ellipseMajorNeg a) = {ellipseMajorNeg a} := by
  ext y
  rw [← neg_ellipseMajorPos, mem_linOptSet_neg_planarEllipse_iff, linOptSet_ellipseMajorPos ha hb,
    Set.mem_singleton_iff, Set.mem_singleton_iff]
  exact ⟨fun h ↦ by rw [← neg_neg y, h], fun h ↦ by rw [h, neg_neg]⟩

private lemma linOptSet_ellipseMinorNeg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    linOptSet (planarEllipse a b) (ellipseMinorNeg b) = {ellipseMinorNeg b} := by
  ext y
  rw [← neg_ellipseMinorPos, mem_linOptSet_neg_planarEllipse_iff, linOptSet_ellipseMinorPos ha hb,
    Set.mem_singleton_iff, Set.mem_singleton_iff]
  exact ⟨fun h ↦ by rw [← neg_neg y, h], fun h ↦ by rw [h, neg_neg]⟩

/-- **Fixed-point classification on a non-circular planar ellipse**: for `0 < b < a`, the fixed
points on `planarEllipse a b` are `0`, `(±a, 0)`, and `(0, ±b)`. -/
theorem isLinOptFixedPt_planarEllipse_iff {a b : ℝ} (hb : 0 < b) (hba : b < a)
    {x : EuclideanSpace ℝ (Fin 2)} :
    IsLinOptFixedPt (planarEllipse a b) x ↔
      x = 0 ∨ x = ellipseMajorPos a ∨ x = ellipseMajorNeg a ∨
        x = ellipseMinorPos b ∨ x = ellipseMinorNeg b := by
  have ha : 0 < a := hb.trans hba
  refine ⟨fun hfp ↦ ?_, fun hcases ↦ ?_⟩
  · by_cases hx0 : x = 0
    · exact Or.inl hx0
    · rw [isLinOptFixedPt_iff, linOptSet_planarEllipse_of_ne_zero ha hb hx0,
        Set.mem_singleton_iff] at hfp
      set s : ℝ := √((a * x.ofLp 0) ^ 2 + (b * x.ofLp 1) ^ 2)
      have hs_sq : s ^ 2 = (a * x.ofLp 0) ^ 2 + (b * x.ofLp 1) ^ 2 := Real.sq_sqrt (by positivity)
      have hs_ne : s ≠ 0 := fun hs0 ↦ hx0 <| by
        rw [hs0, zero_pow two_ne_zero] at hs_sq
        have h0 : x.ofLp 0 = 0 := (mul_eq_zero.mp
          (by nlinarith [sq_nonneg (a * x.ofLp 0), sq_nonneg (b * x.ofLp 1)])).resolve_left ha.ne'
        have h1 : x.ofLp 1 = 0 := (mul_eq_zero.mp
          (by nlinarith [sq_nonneg (a * x.ofLp 0), sq_nonneg (b * x.ofLp 1)])).resolve_left hb.ne'
        ext i; fin_cases i <;> simp [h0, h1]
      have eq0 : (s - a ^ 2) * x.ofLp 0 = 0 := by
        have hc0 : x.ofLp 0 = a ^ 2 * x.ofLp 0 / s :=
          congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 0) hfp
        field_simp [hs_ne] at hc0; linarith
      have eq1 : (s - b ^ 2) * x.ofLp 1 = 0 := by
        have hc1 : x.ofLp 1 = b ^ 2 * x.ofLp 1 / s :=
          congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 1) hfp
        field_simp [hs_ne] at hc1; linarith
      by_cases hx00 : x.ofLp 0 = 0
      · have hx1_ne : x.ofLp 1 ≠ 0 := fun hx10 ↦ hx0 (by ext i; fin_cases i <;> simp [hx00, hx10])
        have hs_eq : s = b ^ 2 := sub_eq_zero.mp ((mul_eq_zero.mp eq1).resolve_right hx1_ne)
        rw [hx00, mul_zero, zero_pow two_ne_zero, zero_add, hs_eq] at hs_sq
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp
          (show x.ofLp 1 ^ 2 = b ^ 2 by nlinarith [sq_pos_of_pos hb]) with hx1 | hx1
        · exact Or.inr (Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> simp [hx00, hx1]))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (by ext i; fin_cases i <;> simp [hx00, hx1]))))
      · have hs_eq : s = a ^ 2 := sub_eq_zero.mp ((mul_eq_zero.mp eq0).resolve_right hx00)
        have hx10 : x.ofLp 1 = 0 := (mul_eq_zero.mp eq1).resolve_left (by rw [hs_eq]; nlinarith)
        rw [hx10, mul_zero, zero_pow two_ne_zero, add_zero, hs_eq] at hs_sq
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp
          (show x.ofLp 0 ^ 2 = a ^ 2 by nlinarith [sq_pos_of_pos ha]) with hx0' | hx0'
        · exact Or.inr (Or.inl (by ext i; fin_cases i <;> simp [hx0', hx10]))
        · exact Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> simp [hx0', hx10])))
  · rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact isLinOptFixedPt_zero_iff.mpr (zero_mem_planarEllipse a b)
    · rw [isLinOptFixedPt_iff, linOptSet_ellipseMajorPos ha hb]; exact Set.mem_singleton _
    · rw [isLinOptFixedPt_iff, linOptSet_ellipseMajorNeg ha hb]; exact Set.mem_singleton _
    · rw [isLinOptFixedPt_iff, linOptSet_ellipseMinorPos ha hb]; exact Set.mem_singleton _
    · rw [isLinOptFixedPt_iff, linOptSet_ellipseMinorNeg ha hb]; exact Set.mem_singleton _

/-- **Right open half-plane convergence on a planar ellipse**: for `0 < b < a`, every iterated
sequence over `planarEllipse a b` with `0 < (seq 0).ofLp 0` converges to `ellipseMajorPos a`. -/
theorem tendsto_ellipseMajorPos_of_pos_ofLp_zero {a b : ℝ} (hb : 0 < b) (hba : b < a)
    {seq : ℕ → EuclideanSpace ℝ (Fin 2)} (hseq : IsLinOptIterSeq (planarEllipse a b) seq)
    (h0 : 0 < (seq 0).ofLp 0) :
    Filter.Tendsto seq Filter.atTop (nhds (ellipseMajorPos a)) := by
  have ha : 0 < a := hb.trans hba
  let M : ℝ := |(seq 0).ofLp 1| / (seq 0).ofLp 0
  have hinv : ∀ k : ℕ, 0 < (seq k).ofLp 0 ∧ |(seq k).ofLp 1| ≤ M * (seq k).ofLp 0 := by
    intro k; induction k with
    | zero => exact ⟨h0, by dsimp [M]; rw [div_mul_cancel₀ _ h0.ne']⟩
    | succ k ih =>
      obtain ⟨hk_pos, hk_cone⟩ := ih
      have hk_ne : seq k ≠ 0 := fun hzero ↦ by simp [hzero] at hk_pos
      have hsucc := hseq.succ_mem_linOptSet k
      rw [linOptSet_planarEllipse_of_ne_zero ha hb hk_ne, Set.mem_singleton_iff] at hsucc
      set s : ℝ := √((a * (seq k).ofLp 0) ^ 2 + (b * (seq k).ofLp 1) ^ 2)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr <| by
        linarith [sq_pos_of_pos (mul_pos ha hk_pos), sq_nonneg (b * (seq k).ofLp 1)]
      have hnext0 : (seq (k + 1)).ofLp 0 = a ^ 2 * (seq k).ofLp 0 / s :=
        congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 0) hsucc
      have hnext1 : (seq (k + 1)).ofLp 1 = b ^ 2 * (seq k).ofLp 1 / s :=
        congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 1) hsucc
      refine ⟨by rw [hnext0]; positivity, ?_⟩
      rw [hnext1, hnext0, abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hb), abs_of_pos hs_pos]
      have hnum : b ^ 2 * |(seq k).ofLp 1| ≤ M * (a ^ 2 * (seq k).ofLp 0) := by
        calc b ^ 2 * |(seq k).ofLp 1|
            ≤ a ^ 2 * |(seq k).ofLp 1| := mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _)
          _ ≤ a ^ 2 * (M * (seq k).ofLp 0) := mul_le_mul_of_nonneg_left hk_cone (by positivity)
          _ = M * (a ^ 2 * (seq k).ofLp 0) := by ring
      exact (div_le_div_of_nonneg_right hnum hs_pos.le).trans_eq (mul_div_assoc _ _ _)
  have hfin : {p : EuclideanSpace ℝ (Fin 2) | IsLinOptFixedPt (planarEllipse a b) p}.Finite :=
    (({0, ellipseMajorPos a, ellipseMajorNeg a, ellipseMinorPos b,
        ellipseMinorNeg b} : Set (EuclideanSpace ℝ (Fin 2))).toFinite).subset fun p hp ↦ by
      simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using
        (isLinOptFixedPt_planarEllipse_iff hb hba).mp hp
  obtain ⟨p, hp_fp, hp_lim⟩ :=
    exists_tendsto_isLinOptFixedPt_of_finite (isCompact_planarEllipse ha hb) hfin hseq
  have hcont0 : Continuous fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 0 :=
    (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)
  have hcont1 : Continuous fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 1 :=
    (continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)
  have hp0_nonneg : 0 ≤ p.ofLp 0 :=
    ge_of_tendsto ((hcont0.tendsto p).comp hp_lim) (Eventually.of_forall fun k ↦ (hinv k).1.le)
  have hp_cone : |p.ofLp 1| ≤ M * p.ofLp 0 :=
    le_of_tendsto_of_tendsto (((continuous_abs.comp hcont1).tendsto p).comp hp_lim)
      (((hcont0.const_mul M).tendsto p).comp hp_lim) (Eventually.of_forall fun k ↦ (hinv k).2)
  have hp_norm_pos : 0 < ‖p‖ ^ 2 := by
    have hx0_sq : 0 < ‖seq 0‖ ^ 2 := by
      rw [norm_sq_fin2_eq]; nlinarith [sq_pos_of_pos h0, sq_nonneg ((seq 0).ofLp 1)]
    exact hx0_sq.trans_le <| ge_of_tendsto (((continuous_norm.pow 2).tendsto p).comp hp_lim)
      (Eventually.of_forall fun k ↦ norm_sq_mono_of_isLinOptIterSeq hseq (Nat.zero_le k))
  rcases (isLinOptFixedPt_planarEllipse_iff hb hba).mp hp_fp with rfl | rfl | rfl | rfl | rfl
  · simp at hp_norm_pos
  · exact hp_lim
  · simp at hp0_nonneg; linarith
  · simp [abs_of_pos hb] at hp_cone; linarith
  · simp [abs_of_pos hb] at hp_cone; linarith

private lemma isLinOptIterSeq_neg_planarEllipse {a b : ℝ}
    {seq : ℕ → EuclideanSpace ℝ (Fin 2)} (hseq : IsLinOptIterSeq (planarEllipse a b) seq) :
    IsLinOptIterSeq (planarEllipse a b) (fun k ↦ -seq k) :=
  isLinOptIterSeq_iff.mpr ⟨neg_mem_planarEllipse_iff.mpr hseq.1, fun k ↦
    mem_linOptSet_neg_planarEllipse_iff.mpr
      (by simpa only [neg_neg] using hseq.succ_mem_linOptSet k)⟩

/-- **Left open half-plane convergence on a planar ellipse**: for `0 < b < a`, every iterated
sequence over `planarEllipse a b` with `(seq 0).ofLp 0 < 0` converges to `ellipseMajorNeg a`. -/
theorem tendsto_ellipseMajorNeg_of_neg_ofLp_zero {a b : ℝ} (hb : 0 < b) (hba : b < a)
    {seq : ℕ → EuclideanSpace ℝ (Fin 2)} (hseq : IsLinOptIterSeq (planarEllipse a b) seq)
    (h0 : (seq 0).ofLp 0 < 0) :
    Filter.Tendsto seq Filter.atTop (nhds (ellipseMajorNeg a)) := by
  have hlim := tendsto_ellipseMajorPos_of_pos_ofLp_zero hb hba
    (isLinOptIterSeq_neg_planarEllipse hseq) (by simpa using neg_pos.mpr h0)
  simpa [neg_ellipseMajorPos] using hlim.neg

/-- On a planar ellipse with `0 < b < a`, `ellipseMajorPos a` is an attractive fixed point. -/
theorem isAttractiveLinOptFixedPt_ellipseMajorPos {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    IsAttractiveLinOptFixedPt (planarEllipse a b) (ellipseMajorPos a) := by
  have ha : 0 < a := hb.trans hba
  refine isAttractiveLinOptFixedPt_iff.mpr
    ⟨(isLinOptFixedPt_planarEllipse_iff hb hba).mpr (Or.inr (Or.inl rfl)),
      a, ha, fun seq hseq h0 ↦ tendsto_ellipseMajorPos_of_pos_ofLp_zero hb hba hseq ?_⟩
  have h1 := (sq_lt_sq₀ (norm_nonneg _) ha.le).mpr h0
  rw [norm_sq_fin2_eq] at h1; simp at h1; nlinarith [sq_nonneg ((seq 0).ofLp 1)]

/-- On a planar ellipse with `0 < b < a`, `ellipseMajorNeg a` is an attractive fixed point. -/
theorem isAttractiveLinOptFixedPt_ellipseMajorNeg {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    IsAttractiveLinOptFixedPt (planarEllipse a b) (ellipseMajorNeg a) := by
  have ha : 0 < a := hb.trans hba
  refine isAttractiveLinOptFixedPt_iff.mpr
    ⟨(isLinOptFixedPt_planarEllipse_iff hb hba).mpr (Or.inr (Or.inr (Or.inl rfl))),
      a, ha, fun seq hseq h0 ↦ tendsto_ellipseMajorNeg_of_neg_ofLp_zero hb hba hseq ?_⟩
  have h1 := (sq_lt_sq₀ (norm_nonneg _) ha.le).mpr h0
  rw [norm_sq_fin2_eq] at h1; simp at h1; nlinarith [sq_nonneg ((seq 0).ofLp 1)]

/-- On a planar ellipse with `0 < b < a`, `ellipseMinorPos b` does not satisfy
`Papers.arxiv_2012_02213.IsRepellingLinOptFixedPt`. -/
theorem not_isRepellingLinOptFixedPt_ellipseMinorPos {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    ¬ IsRepellingLinOptFixedPt (planarEllipse a b) (ellipseMinorPos b) :=
  not_isRepellingLinOptFixedPt_of_zero_mem_of_linOptSet_eq_singleton
    (convex_planarEllipse a b) (zero_mem_planarEllipse a b)
    (fun h ↦ by simpa [hb.ne'] using congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 1) h)
    (linOptSet_ellipseMinorPos (hb.trans hba) hb)

/-- On a planar ellipse with `0 < b < a`, `ellipseMinorNeg b` does not satisfy
`Papers.arxiv_2012_02213.IsRepellingLinOptFixedPt`. -/
theorem not_isRepellingLinOptFixedPt_ellipseMinorNeg {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    ¬ IsRepellingLinOptFixedPt (planarEllipse a b) (ellipseMinorNeg b) :=
  not_isRepellingLinOptFixedPt_of_zero_mem_of_linOptSet_eq_singleton
    (convex_planarEllipse a b) (zero_mem_planarEllipse a b)
    (fun h ↦ by simpa [hb.ne'] using congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 1) h)
    (linOptSet_ellipseMinorNeg (hb.trans hba) hb)

/-- On a planar ellipse with `0 < b < a`, `ellipseMinorPos b` satisfies
`Papers.arxiv_2012_02213.IsRayRepellingLinOptFixedPt`. -/
theorem isRayRepellingLinOptFixedPt_ellipseMinorPos {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    IsRayRepellingLinOptFixedPt (planarEllipse a b) (ellipseMinorPos b) := by
  refine isRayRepellingLinOptFixedPt_iff.mpr
    ⟨(isLinOptFixedPt_planarEllipse_iff hb hba).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
      b / 2, half_pos hb, fun seq hseq h0 hnot_ray ↦ ?_⟩
  have hy0_pos : b / 2 < (seq 0).ofLp 1 := by
    have h1 := (sq_lt_sq₀ (norm_nonneg _) (half_pos hb).le).mpr h0
    rw [norm_sq_fin2_eq] at h1; simp at h1; nlinarith [sq_nonneg ((seq 0).ofLp 0)]
  have hx0_ne : (seq 0).ofLp 0 ≠ 0 := fun hx0 ↦
    hnot_ray ⟨(seq 0).ofLp 1 / b, div_pos (by linarith) hb, by
      ext i; fin_cases i <;> simp [hx0, div_mul_cancel₀ _ hb.ne']⟩
  rcases lt_or_gt_of_ne hx0_ne with hlt | hgt
  · have hlim := (continuous_norm.tendsto _).comp
      ((tendsto_ellipseMajorNeg_of_neg_ofLp_zero hb hba hseq hlt).sub_const (ellipseMinorPos b))
    have hbig : b / 2 < ‖ellipseMajorNeg a - ellipseMinorPos b‖ :=
      (sq_lt_sq₀ (half_pos hb).le (norm_nonneg _)).mp (by rw [norm_sq_fin2_eq]; simp; nlinarith)
    exact (hlim.eventually (lt_mem_nhds hbig)).exists
  · have hlim := (continuous_norm.tendsto _).comp
      ((tendsto_ellipseMajorPos_of_pos_ofLp_zero hb hba hseq hgt).sub_const (ellipseMinorPos b))
    have hbig : b / 2 < ‖ellipseMajorPos a - ellipseMinorPos b‖ :=
      (sq_lt_sq₀ (half_pos hb).le (norm_nonneg _)).mp (by rw [norm_sq_fin2_eq]; simp; nlinarith)
    exact (hlim.eventually (lt_mem_nhds hbig)).exists

/-- On a planar ellipse with `0 < b < a`, `ellipseMinorNeg b` satisfies
`Papers.arxiv_2012_02213.IsRayRepellingLinOptFixedPt`. -/
theorem isRayRepellingLinOptFixedPt_ellipseMinorNeg {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    IsRayRepellingLinOptFixedPt (planarEllipse a b) (ellipseMinorNeg b) := by
  obtain ⟨_, ε, hε, hrep⟩ :=
    isRayRepellingLinOptFixedPt_iff.mp (isRayRepellingLinOptFixedPt_ellipseMinorPos hb hba)
  refine isRayRepellingLinOptFixedPt_iff.mpr
    ⟨(isLinOptFixedPt_planarEllipse_iff hb hba).mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))),
      ε, hε, fun seq hseq h0 hnot_ray ↦ ?_⟩
  have hdist0 : ‖ellipseMinorPos b - (-seq 0)‖ < ε := by
    have heq : ellipseMinorPos b - (-seq 0) = -(ellipseMinorNeg b - seq 0) := by
      rw [← neg_ellipseMinorPos]; abel
    rwa [heq, norm_neg]
  have hnot_ray' : ¬ ∃ t : ℝ, 0 < t ∧ -seq 0 = t • ellipseMinorPos b := by
    rintro ⟨t, ht, h⟩
    exact hnot_ray ⟨t, ht, by rw [← neg_ellipseMinorPos, smul_neg, ← h, neg_neg]⟩
  obtain ⟨k, hk⟩ := hrep (fun i ↦ -seq i) (isLinOptIterSeq_neg_planarEllipse hseq) hdist0 hnot_ray'
  refine ⟨k, ?_⟩
  have heq : -seq k - ellipseMinorPos b = -(seq k - ellipseMinorNeg b) := by
    rw [← neg_ellipseMinorPos]; abel
  rwa [heq, norm_neg] at hk

end PlanarEllipse

/-! ### 3. Three-dimensional right circular cone -/

section CircularCone

/-- Concrete right circular cone
`{u ∈ EuclideanSpace ℝ (Fin 3) | -1 ≤ u₂ ∧ u₂ ≤ 1 ∧ 4 * (u₀ ^ 2 + u₁ ^ 2) ≤ (1 - u₂) ^ 2}`
containing the origin in its interior, with apex `(0, 0, 1)` and unit-radius base at `u₂ = -1`. -/
def circularCone : Set (EuclideanSpace ℝ (Fin 3)) :=
  {u | -1 ≤ u.ofLp 2 ∧ u.ofLp 2 ≤ 1 ∧ 4 * (u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2) ≤ (1 - u.ofLp 2) ^ 2}

theorem circularCone_def :
    circularCone =
      {u : EuclideanSpace ℝ (Fin 3) |
        -1 ≤ u.ofLp 2 ∧ u.ofLp 2 ≤ 1 ∧ 4 * (u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2) ≤ (1 - u.ofLp 2) ^ 2} :=
  rfl

@[simp, grind =]
theorem mem_circularCone_iff {u : EuclideanSpace ℝ (Fin 3)} :
    u ∈ circularCone ↔
      -1 ≤ u.ofLp 2 ∧ u.ofLp 2 ≤ 1 ∧ 4 * (u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2) ≤ (1 - u.ofLp 2) ^ 2 :=
  Iff.rfl

private lemma inner_fin3_eq (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫_ℝ = u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1 + u.ofLp 2 * v.ofLp 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [RCLike.inner_apply, mul_comm, add_assoc]

private lemma norm_sq_fin3_eq (u : EuclideanSpace ℝ (Fin 3)) :
    ‖u‖ ^ 2 = u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 + u.ofLp 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs, add_assoc]

/-- The right circular cone `Papers.arxiv_2012_02213.circularCone` is convex. -/
theorem convex_circularCone : Convex ℝ circularCone := by
  let proj : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun u := WithLp.toLp 2 ![u.ofLp 0, u.ofLp 1]
      map_add' u v := by ext i; fin_cases i <;> simp
      map_smul' c u := by ext i; fin_cases i <;> simp }
  have hnorm_proj : ∀ u, ‖proj u‖ ^ 2 = u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 := fun u ↦ by
    rw [norm_sq_fin2_eq]; simp [proj]
  intro u hu v hv a b ha hb hab
  rw [mem_circularCone_iff] at hu hv ⊢
  have h2_lo : -1 ≤ (a • u + b • v).ofLp 2 := by
    change -1 ≤ a * u.ofLp 2 + b * v.ofLp 2; nlinarith [hu.1, hv.1]
  have h2_hi : (a • u + b • v).ofLp 2 ≤ 1 := by
    change a * u.ofLp 2 + b * v.ofLp 2 ≤ 1; nlinarith [hu.2.1, hv.2.1]
  refine ⟨h2_lo, h2_hi, ?_⟩
  have hu_le : 2 * ‖proj u‖ ≤ 1 - u.ofLp 2 :=
    (sq_le_sq₀ (by positivity) (by linarith [hu.2.1])).mp (by rw [mul_pow, hnorm_proj]; linarith)
  have hv_le : 2 * ‖proj v‖ ≤ 1 - v.ofLp 2 :=
    (sq_le_sq₀ (by positivity) (by linarith [hv.2.1])).mp (by rw [mul_pow, hnorm_proj]; linarith)
  have htri : ‖proj (a • u + b • v)‖ ≤ a * ‖proj u‖ + b * ‖proj v‖ := by
    rw [map_add, map_smul, map_smul]
    exact (norm_add_le _ _).trans
      (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have hcomb_le : 2 * ‖proj (a • u + b • v)‖ ≤ 1 - (a • u + b • v).ofLp 2 := by
    change 2 * ‖proj (a • u + b • v)‖ ≤ 1 - (a * u.ofLp 2 + b * v.ofLp 2); nlinarith
  have hsq := (sq_le_sq₀ (by positivity) (by linarith [h2_hi])).mpr hcomb_le
  rw [mul_pow, hnorm_proj] at hsq; linarith

/-- The right circular cone `Papers.arxiv_2012_02213.circularCone` is compact. -/
theorem isCompact_circularCone : IsCompact circularCone := by
  have hc0 : Continuous fun u : EuclideanSpace ℝ (Fin 3) ↦ u.ofLp 0 :=
    (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)
  have hc1 : Continuous fun u : EuclideanSpace ℝ (Fin 3) ↦ u.ofLp 1 :=
    (continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)
  have hc2 : Continuous fun u : EuclideanSpace ℝ (Fin 3) ↦ u.ofLp 2 :=
    (continuous_apply 2).comp (PiLp.continuous_ofLp 2 _)
  have hclosed : IsClosed circularCone :=
    (isClosed_le continuous_const hc2).inter <| (isClosed_le hc2 continuous_const).inter <|
      isClosed_le (((hc0.pow 2).add (hc1.pow 2)).const_mul 4) ((continuous_const.sub hc2).pow 2)
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2).of_isClosed_subset hclosed
    fun u hu ↦ ?_
  rw [mem_circularCone_iff] at hu; rw [Metric.mem_closedBall, dist_zero_right]
  refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
  rw [norm_sq_fin3_eq]
  nlinarith [hu.1, hu.2.1, hu.2.2, show (1 - u.ofLp 2) ^ 2 ≤ 4 by nlinarith,
    show u.ofLp 2 ^ 2 ≤ 1 by nlinarith]

/-- The origin belongs to `interior circularCone`. -/
theorem zero_mem_interior_circularCone :
    (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior circularCone := by
  refine mem_interior.mpr ⟨Metric.ball 0 (1 / 4), fun u hu ↦ ?_,
    Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩
  rw [Metric.mem_ball, dist_zero_right] at hu
  have hsq : u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 + u.ofLp 2 ^ 2 < 1 / 16 := by
    have h1 := (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mpr hu
    rw [norm_sq_fin3_eq] at h1; norm_num at h1; exact h1
  have hu2_sq : u.ofLp 2 ^ 2 < 1 / 16 := by nlinarith [sq_nonneg (u.ofLp 0), sq_nonneg (u.ofLp 1)]
  rw [mem_circularCone_iff]
  exact ⟨by nlinarith, by nlinarith, by
    nlinarith [sq_nonneg (u.ofLp 2), show 3 / 4 < 1 - u.ofLp 2 by nlinarith]⟩

/-- The origin belongs to `Papers.arxiv_2012_02213.circularCone`. -/
theorem zero_mem_circularCone : (0 : EuclideanSpace ℝ (Fin 3)) ∈ circularCone :=
  interior_subset zero_mem_interior_circularCone

/-- Apex `(0, 0, 1)` of `Papers.arxiv_2012_02213.circularCone`. -/
noncomputable def coneApex : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
theorem coneApex_def : coneApex = WithLp.toLp 2 ![0, 0, 1] := rfl
@[simp, grind =]
theorem coneApex_ofLp (i : Fin 3) : coneApex.ofLp i = (![0, 0, 1] : Fin 3 → ℝ) i := rfl

/-- The apex `coneApex` belongs to `circularCone`. -/
theorem coneApex_mem_circularCone : coneApex ∈ circularCone := by
  rw [mem_circularCone_iff]; norm_num

/-- Base rim circle `{u | u₂ = -1 ∧ u₀ ^ 2 + u₁ ^ 2 = 1}` of
`Papers.arxiv_2012_02213.circularCone`. -/
def coneBaseRim : Set (EuclideanSpace ℝ (Fin 3)) :=
  {u | u.ofLp 2 = -1 ∧ u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 = 1}
theorem coneBaseRim_def :
    coneBaseRim =
      {u : EuclideanSpace ℝ (Fin 3) | u.ofLp 2 = -1 ∧ u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 = 1} := rfl
@[simp, grind =]
theorem mem_coneBaseRim_iff {u : EuclideanSpace ℝ (Fin 3)} :
    u ∈ coneBaseRim ↔ u.ofLp 2 = -1 ∧ u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 = 1 := Iff.rfl

/-- Every point on `coneBaseRim` belongs to `circularCone`. -/
theorem coneBaseRim_subset_circularCone : coneBaseRim ⊆ circularCone :=
  fun _ ⟨hu2, hrad⟩ ↦ by rw [mem_circularCone_iff, hu2, hrad]; norm_num

/-- Middle lateral circle `{u | u₂ = 1 / 5 ∧ u₀ ^ 2 + u₁ ^ 2 = 4 / 25}` of
`Papers.arxiv_2012_02213.circularCone`. -/
def coneMidCircle : Set (EuclideanSpace ℝ (Fin 3)) :=
  {u | u.ofLp 2 = 1 / 5 ∧ u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 = 4 / 25}
theorem coneMidCircle_def :
    coneMidCircle =
      {u : EuclideanSpace ℝ (Fin 3) |
        u.ofLp 2 = 1 / 5 ∧ u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 = 4 / 25} := rfl
@[simp, grind =]
theorem mem_coneMidCircle_iff {u : EuclideanSpace ℝ (Fin 3)} :
    u ∈ coneMidCircle ↔ u.ofLp 2 = 1 / 5 ∧ u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 = 4 / 25 := Iff.rfl

/-- Every point on `coneMidCircle` belongs to `circularCone`. -/
theorem coneMidCircle_subset_circularCone : coneMidCircle ⊆ circularCone :=
  fun _ ⟨hu2, hrad⟩ ↦ by rw [mem_circularCone_iff, hu2, hrad]; norm_num

/-- Radial projection `(u₀ / √(u₀ ^ 2 + u₁ ^ 2), u₁ / √(u₀ ^ 2 + u₁ ^ 2), -1)` onto `coneBaseRim`.
-/
noncomputable def coneBaseProj (u : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![u.ofLp 0 / √(u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2),
    u.ofLp 1 / √(u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2), -1]
theorem coneBaseProj_def (u : EuclideanSpace ℝ (Fin 3)) :
    coneBaseProj u =
      WithLp.toLp 2 ![u.ofLp 0 / √(u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2),
        u.ofLp 1 / √(u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2), -1] := rfl
@[simp, grind =]
theorem coneBaseProj_ofLp (u : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    (coneBaseProj u).ofLp i =
      (![u.ofLp 0 / √(u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2),
        u.ofLp 1 / √(u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2), -1] : Fin 3 → ℝ) i := rfl

/-- Off the vertical axis (`u₀ ≠ 0 ∨ u₁ ≠ 0`), `coneBaseProj u` belongs to `coneBaseRim`. -/
theorem coneBaseProj_mem_coneBaseRim {u : EuclideanSpace ℝ (Fin 3)}
    (hu : u.ofLp 0 ≠ 0 ∨ u.ofLp 1 ≠ 0) :
    coneBaseProj u ∈ coneBaseRim := by
  have hrad_pos : 0 < u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 :=
    hu.elim (fun h0 ↦ add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _))
      (fun h1 ↦ add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1))
  set ρ : ℝ := √(u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2)
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hrad_pos
  have hρ_sq : ρ ^ 2 = u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 := Real.sq_sqrt hrad_pos.le
  refine mem_coneBaseRim_iff.mpr ⟨rfl, ?_⟩
  change (u.ofLp 0 / ρ) ^ 2 + (u.ofLp 1 / ρ) ^ 2 = 1
  field_simp [hρ_pos.ne']; linarith [hρ_sq]

private lemma horiz_inner_le_of_mem_circularCone (u : EuclideanSpace ℝ (Fin 3))
    {z : EuclideanSpace ℝ (Fin 3)} (hz : z ∈ circularCone) :
    u.ofLp 0 * z.ofLp 0 + u.ofLp 1 * z.ofLp 1 ≤
      √(u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2) * ((1 - z.ofLp 2) / 2) := by
  rw [mem_circularCone_iff] at hz
  set ρ : ℝ := √(u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2)
  have hρ_sq : ρ ^ 2 = u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 := Real.sq_sqrt (by positivity)
  have hrhs_nonneg : 0 ≤ ρ * ((1 - z.ofLp 2) / 2) :=
    mul_nonneg (Real.sqrt_nonneg _) (by linarith [hz.2.1])
  by_cases hneg : u.ofLp 0 * z.ofLp 0 + u.ofLp 1 * z.ofLp 1 ≤ 0
  · exact hneg.trans hrhs_nonneg
  · push Not at hneg
    refine (sq_le_sq₀ hneg.le hrhs_nonneg).mp ?_
    have hlagrange :
        (u.ofLp 0 * z.ofLp 0 + u.ofLp 1 * z.ofLp 1) ^ 2 +
          (u.ofLp 0 * z.ofLp 1 - u.ofLp 1 * z.ofLp 0) ^ 2 =
            ρ ^ 2 * (z.ofLp 0 ^ 2 + z.ofLp 1 ^ 2) := by rw [hρ_sq]; ring
    have hrad := mul_le_mul_of_nonneg_left hz.2.2 (sq_nonneg ρ)
    nlinarith [sq_nonneg (u.ofLp 0 * z.ofLp 1 - u.ofLp 1 * z.ofLp 0)]

/-- **Single-step convergence above the separatrix cone**: if `√(u₀ ^ 2 + u₁ ^ 2) < 2 * u₂`, then
`linOptSet circularCone u = {coneApex}`. -/
theorem linOptSet_circularCone_of_lt_two_mul {u : EuclideanSpace ℝ (Fin 3)}
    (hu : √(u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2) < 2 * u.ofLp 2) :
    linOptSet circularCone u = {coneApex} := by
  have hapex_inner : ⟪u, coneApex⟫_ℝ = u.ofLp 2 := by rw [inner_fin3_eq]; simp
  refine Set.eq_singleton_iff_unique_mem.mpr
    ⟨⟨coneApex_mem_circularCone, fun z hz ↦ ?_⟩, fun y hy ↦ ?_⟩
  · rw [hapex_inner, inner_fin3_eq]
    nlinarith [horiz_inner_le_of_mem_circularCone u hz, (mem_circularCone_iff.mp hz).2.1]
  · obtain ⟨hy_mem, hmax⟩ := mem_linOptSet_iff.mp hy
    have hge := hmax coneApex coneApex_mem_circularCone
    rw [hapex_inner, inner_fin3_eq] at hge
    obtain ⟨_, hy2_le, hy_rad⟩ := mem_circularCone_iff.mp hy_mem
    have hy2_eq : y.ofLp 2 = 1 := by nlinarith [horiz_inner_le_of_mem_circularCone u hy_mem]
    rw [hy2_eq] at hy_rad
    have hy0_eq : y.ofLp 0 = 0 := by nlinarith [sq_nonneg (y.ofLp 0), sq_nonneg (y.ofLp 1)]
    have hy1_eq : y.ofLp 1 = 0 := by nlinarith [sq_nonneg (y.ofLp 0), sq_nonneg (y.ofLp 1)]
    ext i; fin_cases i <;> simp [hy0_eq, hy1_eq, hy2_eq]

/-- `coneApex` is an attractive fixed point on `circularCone`. -/
theorem isAttractiveLinOptFixedPt_coneApex :
    IsAttractiveLinOptFixedPt circularCone coneApex := by
  refine isAttractiveLinOptFixedPt_of_ball_linOptSet_eq_singleton (r := 1 / 2) (by norm_num)
    fun u hu ↦ linOptSet_circularCone_of_lt_two_mul ?_
  rw [Metric.mem_ball, dist_eq_norm] at hu
  have hsq : u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 + (u.ofLp 2 - 1) ^ 2 < 1 / 4 := by
    have h1 := (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mpr hu
    rw [norm_sq_fin3_eq] at h1; norm_num at h1; simpa using h1
  have hu2_gt : 1 / 2 < u.ofLp 2 := by
    nlinarith [show (u.ofLp 2 - 1) ^ 2 < 1 / 4 by
      nlinarith [sq_nonneg (u.ofLp 0), sq_nonneg (u.ofLp 1)]]
  have hrad_lt : √(u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2) < 1 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; nlinarith [sq_nonneg (u.ofLp 2 - 1)]
  linarith

/-- **Single-step projection below the separatrix cone**: if `u₀ ≠ 0 ∨ u₁ ≠ 0` and
`2 * u₂ < √(u₀ ^ 2 + u₁ ^ 2)`, then `linOptSet circularCone u = {coneBaseProj u}`. -/
theorem linOptSet_circularCone_of_two_mul_lt {u : EuclideanSpace ℝ (Fin 3)}
    (hu_axis : u.ofLp 0 ≠ 0 ∨ u.ofLp 1 ≠ 0)
    (hu_below : 2 * u.ofLp 2 < √(u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2)) :
    linOptSet circularCone u = {coneBaseProj u} := by
  have hrad_pos : 0 < u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 :=
    hu_axis.elim (fun h0 ↦ add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _))
      (fun h1 ↦ add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1))
  set ρ : ℝ := √(u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2)
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hrad_pos
  have hρ_sq : ρ ^ 2 = u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 := Real.sq_sqrt hrad_pos.le
  have hproj_mem : coneBaseProj u ∈ circularCone :=
    coneBaseRim_subset_circularCone (coneBaseProj_mem_coneBaseRim hu_axis)
  have hproj_inner : ⟪u, coneBaseProj u⟫_ℝ = ρ - u.ofLp 2 := by
    rw [inner_fin3_eq]
    change u.ofLp 0 * (u.ofLp 0 / ρ) + u.ofLp 1 * (u.ofLp 1 / ρ) + u.ofLp 2 * (-1) = ρ - u.ofLp 2
    have hsum : u.ofLp 0 * (u.ofLp 0 / ρ) + u.ofLp 1 * (u.ofLp 1 / ρ) = ρ := by
      field_simp [hρ_pos.ne']; linarith [hρ_sq]
    linarith
  refine Set.eq_singleton_iff_unique_mem.mpr
    ⟨⟨hproj_mem, fun z hz ↦ ?_⟩, fun y hy ↦ ?_⟩
  · rw [hproj_inner, inner_fin3_eq]
    nlinarith [horiz_inner_le_of_mem_circularCone u hz, (mem_circularCone_iff.mp hz).1]
  · obtain ⟨hy_mem, hmax⟩ := mem_linOptSet_iff.mp hy
    have hge := hmax (coneBaseProj u) hproj_mem
    rw [hproj_inner, inner_fin3_eq] at hge
    have hxy := horiz_inner_le_of_mem_circularCone u hy_mem
    obtain ⟨hy2_lo, _, hy_rad⟩ := mem_circularCone_iff.mp hy_mem
    have hy2_eq : y.ofLp 2 = -1 := by nlinarith
    have hxy_eq : u.ofLp 0 * y.ofLp 0 + u.ofLp 1 * y.ofLp 1 = ρ := by nlinarith
    rw [hy2_eq] at hy_rad
    have hsq0 : (y.ofLp 0 - u.ofLp 0 / ρ) ^ 2 + (y.ofLp 1 - u.ofLp 1 / ρ) ^ 2 ≤ 0 := by
      have hexp :
          (y.ofLp 0 - u.ofLp 0 / ρ) ^ 2 + (y.ofLp 1 - u.ofLp 1 / ρ) ^ 2 =
            (y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2) -
              2 * ((u.ofLp 0 * y.ofLp 0 + u.ofLp 1 * y.ofLp 1) / ρ) +
                (u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2) / ρ ^ 2 := by field_simp [hρ_pos.ne']; ring
      rw [hexp, hxy_eq, div_self hρ_pos.ne', ← hρ_sq, div_self (sq_pos_of_pos hρ_pos).ne']
      linarith
    have hy0 : y.ofLp 0 = u.ofLp 0 / ρ := by
      nlinarith [sq_nonneg (y.ofLp 0 - u.ofLp 0 / ρ), sq_nonneg (y.ofLp 1 - u.ofLp 1 / ρ)]
    have hy1 : y.ofLp 1 = u.ofLp 1 / ρ := by
      nlinarith [sq_nonneg (y.ofLp 0 - u.ofLp 0 / ρ), sq_nonneg (y.ofLp 1 - u.ofLp 1 / ρ)]
    ext i; fin_cases i <;> simp [hy0, hy1, hy2_eq, ρ]

/-- **Negative-vertical-axis support maximizer set on `circularCone`**: if `u₀ = 0`, `u₁ = 0`, and
`u₂ < 0`, then `linOptSet circularCone u` is the entire circular base disk
`{z ∈ circularCone | z.ofLp 2 = -1}` rather than `coneBaseRim` alone. -/
theorem linOptSet_circularCone_of_neg_axis {u : EuclideanSpace ℝ (Fin 3)}
    (hu0 : u.ofLp 0 = 0) (hu1 : u.ofLp 1 = 0) (hu2 : u.ofLp 2 < 0) :
    linOptSet circularCone u = {z | z ∈ circularCone ∧ z.ofLp 2 = -1} := by
  have hbase_mem : (WithLp.toLp 2 ![0, 0, (-1 : ℝ)] : EuclideanSpace ℝ (Fin 3)) ∈ circularCone := by
    rw [mem_circularCone_iff]
    norm_num
  ext y
  rw [mem_linOptSet_iff]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hy, hmax⟩
    refine ⟨hy, ?_⟩
    have hge := hmax (WithLp.toLp 2 ![0, 0, (-1 : ℝ)]) hbase_mem
    rw [inner_fin3_eq, inner_fin3_eq, hu0, hu1] at hge
    simp only [zero_mul, zero_add, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at hge
    have hlo : -1 ≤ y.ofLp 2 := (mem_circularCone_iff.mp hy).1
    nlinarith
  · rintro ⟨hy, hy2⟩
    refine ⟨hy, fun z hz ↦ ?_⟩
    rw [inner_fin3_eq, inner_fin3_eq, hu0, hu1, hy2]
    have hz_lo : -1 ≤ z.ofLp 2 := (mem_circularCone_iff.mp hz).1
    nlinarith

/-- **Counterexample to below-separatrix mapping into `coneBaseRim` along the negative vertical
axis**: the base center `c = (0, 0, -1)` lies in `circularCone` strictly below `coneMidCircle`
(`2 * c₂ < √(c₀ ^ 2 + c₁ ^ 2)`), has `linOptSet circularCone c` equal to the entire base disk,
is itself a fixed point of `circularCone`, and does not belong to `coneBaseRim`. -/
theorem circularCone_neg_axis_counterexample :
    let c : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, (-1 : ℝ)]
    c ∈ circularCone ∧
      2 * c.ofLp 2 < √(c.ofLp 0 ^ 2 + c.ofLp 1 ^ 2) ∧
      linOptSet circularCone c = {z | z ∈ circularCone ∧ z.ofLp 2 = -1} ∧
      IsLinOptFixedPt circularCone c ∧
      c ∉ coneBaseRim ∧
      ¬ linOptSet circularCone c ⊆ coneBaseRim := by
  dsimp only
  let c : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, (-1 : ℝ)]
  have hc_mem : c ∈ circularCone := by rw [mem_circularCone_iff]; norm_num [c]
  have hlin : linOptSet circularCone c = {z | z ∈ circularCone ∧ z.ofLp 2 = -1} :=
    linOptSet_circularCone_of_neg_axis (by simp [c]) (by simp [c]) (by norm_num [c])
  have hc_in : c ∈ linOptSet circularCone c := by rw [hlin]; exact ⟨hc_mem, by simp [c]⟩
  have hc_not : c ∉ coneBaseRim := by
    rw [mem_coneBaseRim_iff]
    norm_num [c]
  refine ⟨hc_mem, by norm_num [c], hlin, isLinOptFixedPt_iff.mpr hc_in, hc_not,
    fun hsub ↦ hc_not (hsub hc_in)⟩

/-- **One-step attraction of a neighborhood of `coneBaseRim` into `coneBaseRim`**: every `u` within
distance `< 1 / 2` of some `b ∈ coneBaseRim` satisfies `linOptSet circularCone u = {coneBaseProj u}`
with `coneBaseProj u ∈ coneBaseRim`. -/
theorem linOptSet_circularCone_subset_coneBaseRim_of_dist_lt {u b : EuclideanSpace ℝ (Fin 3)}
    (hb : b ∈ coneBaseRim) (hub : ‖u - b‖ < 1 / 2) :
    linOptSet circularCone u = {coneBaseProj u} ∧ coneBaseProj u ∈ coneBaseRim := by
  obtain ⟨hb2, hbrad⟩ := mem_coneBaseRim_iff.mp hb
  have hsq :
      (u.ofLp 0 - b.ofLp 0) ^ 2 + (u.ofLp 1 - b.ofLp 1) ^ 2 +
        (u.ofLp 2 - b.ofLp 2) ^ 2 < 1 / 4 := by
    have h1 := (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mpr hub
    rw [norm_sq_fin3_eq] at h1; norm_num at h1; simpa using h1
  have hu2_lt : u.ofLp 2 < -1 / 2 := by
    have h2 : (u.ofLp 2 - (-1)) ^ 2 < 1 / 4 := by
      rw [← hb2]; nlinarith [sq_nonneg (u.ofLp 0 - b.ofLp 0), sq_nonneg (u.ofLp 1 - b.ofLp 1)]
    nlinarith
  have hurad_pos : 1 / 4 < u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 := by
    have hcs :
        (u.ofLp 0 * b.ofLp 0 + u.ofLp 1 * b.ofLp 1) ^ 2 ≤
          (u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2) * (b.ofLp 0 ^ 2 + b.ofLp 1 ^ 2) := by
      nlinarith [sq_nonneg (u.ofLp 0 * b.ofLp 1 - u.ofLp 1 * b.ofLp 0)]
    rw [hbrad, mul_one] at hcs
    by_contra hle; push Not at hle
    have hdot_gt : 1 / 2 < u.ofLp 0 * b.ofLp 0 + u.ofLp 1 * b.ofLp 1 := by
      nlinarith [sq_nonneg (u.ofLp 2 - b.ofLp 2)]
    nlinarith
  have hu_axis : u.ofLp 0 ≠ 0 ∨ u.ofLp 1 ≠ 0 := by
    by_contra hboth; rw [not_or, not_ne_iff, not_ne_iff] at hboth
    rw [hboth.1, hboth.2] at hurad_pos; norm_num at hurad_pos
  have hu_below : 2 * u.ofLp 2 < √(u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2) := by
    linarith [Real.sqrt_pos.mpr (show 0 < u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 by linarith)]
  exact ⟨linOptSet_circularCone_of_two_mul_lt hu_axis hu_below,
    coneBaseProj_mem_coneBaseRim hu_axis⟩

/-- Every `b ∈ coneBaseRim` is a fixed point on `circularCone`. -/
theorem isLinOptFixedPt_circularCone_of_mem_coneBaseRim {b : EuclideanSpace ℝ (Fin 3)}
    (hb : b ∈ coneBaseRim) :
    IsLinOptFixedPt circularCone b := by
  have h := (linOptSet_circularCone_subset_coneBaseRim_of_dist_lt (u := b) hb (by simp)).1
  obtain ⟨hb2, hbrad⟩ := mem_coneBaseRim_iff.mp hb
  have hproj : coneBaseProj b = b := by
    have hsqrt : √(b.ofLp 0 ^ 2 + b.ofLp 1 ^ 2) = 1 := by rw [hbrad, Real.sqrt_one]
    ext i; fin_cases i <;> simp [hsqrt, hb2]
  rw [isLinOptFixedPt_iff, h, hproj]; exact Set.mem_singleton b

/-- Every `p ∈ coneMidCircle` is a fixed point on `circularCone`. -/
theorem isLinOptFixedPt_circularCone_of_mem_coneMidCircle {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ coneMidCircle) :
    IsLinOptFixedPt circularCone p := by
  refine isLinOptFixedPt_iff.mpr <| mem_linOptSet_iff.mpr
    ⟨coneMidCircle_subset_circularCone hp, fun z hz ↦ ?_⟩
  obtain ⟨hp2, hprad⟩ := mem_coneMidCircle_iff.mp hp
  have hxy := horiz_inner_le_of_mem_circularCone p hz
  have hsqrt : √(p.ofLp 0 ^ 2 + p.ofLp 1 ^ 2) = 2 / 5 := by
    rw [hprad, show (4 / 25 : ℝ) = (2 / 5 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt] at hxy; rw [inner_fin3_eq, inner_fin3_eq, hp2]; nlinarith [hprad]

private lemma horiz_circle_not_stability {Δ : Set (EuclideanSpace ℝ (Fin 3))} {z₀ r₀ : ℝ}
    (hr₀ : 0 < r₀)
    (hS : ∀ q : EuclideanSpace ℝ (Fin 3),
      q.ofLp 2 = z₀ → q.ofLp 0 ^ 2 + q.ofLp 1 ^ 2 = r₀ ^ 2 → IsLinOptFixedPt Δ q)
    {p : EuclideanSpace ℝ (Fin 3)} (hp2 : p.ofLp 2 = z₀)
    (hprad : p.ofLp 0 ^ 2 + p.ofLp 1 ^ 2 = r₀ ^ 2) :
    ¬ IsAttractiveLinOptFixedPt Δ p ∧ ¬ IsRayRepellingLinOptFixedPt Δ p ∧
      ¬ IsRepellingLinOptFixedPt Δ p := by
  let c₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, z₀]
  let u : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![p.ofLp 0, p.ofLp 1, 0]
  let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-p.ofLp 1, p.ofLp 0, 0]
  have hp_eq : c₀ + u = p := by ext i; fin_cases i <;> simp [c₀, u, hp2]
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have hn : ‖v‖ ^ 2 = r₀ ^ 2 := by rw [norm_sq_fin3_eq]; simp [v]; linarith [hprad]
    rw [h0, norm_zero, zero_pow two_ne_zero] at hn; linarith [sq_pos_of_pos hr₀]
  have huv : ⟪u, v⟫_ℝ = 0 := by rw [inner_fin3_eq]; simp [u, v]; ring
  have hcv : ⟪c₀, v⟫_ℝ = 0 := by rw [inner_fin3_eq]; simp [c₀, v]
  rw [← hp_eq]
  exact not_stability_of_circle_fixedPts hv_ne huv hcv fun θ ↦ hS _ (by simp [c₀, u, v]) <| by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, c₀, u, v, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_add]
    nlinarith [Real.cos_sq_add_sin_sq θ, hprad]

/-- No point on `coneBaseRim` is individually attractive on `circularCone`. -/
theorem not_isAttractiveLinOptFixedPt_circularCone_of_mem_coneBaseRim
    {b : EuclideanSpace ℝ (Fin 3)} (hb : b ∈ coneBaseRim) :
    ¬ IsAttractiveLinOptFixedPt circularCone b :=
  (horiz_circle_not_stability zero_lt_one
    (fun _ h2 hr ↦ isLinOptFixedPt_circularCone_of_mem_coneBaseRim ⟨h2, by simpa using hr⟩)
    hb.1 (by simpa using hb.2)).1

/-- No point on `coneBaseRim` satisfies `Papers.arxiv_2012_02213.IsRayRepellingLinOptFixedPt` on
`circularCone`. -/
theorem not_isRayRepellingLinOptFixedPt_circularCone_of_mem_coneBaseRim
    {b : EuclideanSpace ℝ (Fin 3)} (hb : b ∈ coneBaseRim) :
    ¬ IsRayRepellingLinOptFixedPt circularCone b :=
  (horiz_circle_not_stability zero_lt_one
    (fun _ h2 hr ↦ isLinOptFixedPt_circularCone_of_mem_coneBaseRim ⟨h2, by simpa using hr⟩)
    hb.1 (by simpa using hb.2)).2.1

/-- No point on `coneBaseRim` satisfies `Papers.arxiv_2012_02213.IsRepellingLinOptFixedPt` on
`circularCone`.
-/
theorem not_isRepellingLinOptFixedPt_circularCone_of_mem_coneBaseRim
    {b : EuclideanSpace ℝ (Fin 3)} (hb : b ∈ coneBaseRim) :
    ¬ IsRepellingLinOptFixedPt circularCone b :=
  (horiz_circle_not_stability zero_lt_one
    (fun _ h2 hr ↦ isLinOptFixedPt_circularCone_of_mem_coneBaseRim ⟨h2, by simpa using hr⟩)
    hb.1 (by simpa using hb.2)).2.2

/-- No point on `coneMidCircle` is individually attractive on `circularCone`. -/
theorem not_isAttractiveLinOptFixedPt_circularCone_of_mem_coneMidCircle
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ coneMidCircle) :
    ¬ IsAttractiveLinOptFixedPt circularCone p :=
  (horiz_circle_not_stability (r₀ := 2 / 5) (by norm_num)
    (fun _ h2 hr ↦ isLinOptFixedPt_circularCone_of_mem_coneMidCircle ⟨h2, by linarith⟩)
    hp.1 (by linarith [hp.2])).1

/-- Because `coneMidCircle` is a continuum circle of fixed points, no point `p ∈ coneMidCircle`
satisfies `Papers.arxiv_2012_02213.IsRayRepellingLinOptFixedPt` on `circularCone`. -/
theorem not_isRayRepellingLinOptFixedPt_circularCone_of_mem_coneMidCircle
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ coneMidCircle) :
    ¬ IsRayRepellingLinOptFixedPt circularCone p :=
  (horiz_circle_not_stability (r₀ := 2 / 5) (by norm_num)
    (fun _ h2 hr ↦ isLinOptFixedPt_circularCone_of_mem_coneMidCircle ⟨h2, by linarith⟩)
    hp.1 (by linarith [hp.2])).2.1

/-- Because `coneMidCircle` is a continuum circle of fixed points, no point `p ∈ coneMidCircle`
satisfies `Papers.arxiv_2012_02213.IsRepellingLinOptFixedPt` on `circularCone`. -/
theorem not_isRepellingLinOptFixedPt_circularCone_of_mem_coneMidCircle
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ coneMidCircle) :
    ¬ IsRepellingLinOptFixedPt circularCone p :=
  (horiz_circle_not_stability (r₀ := 2 / 5) (by norm_num)
    (fun _ h2 hr ↦ isLinOptFixedPt_circularCone_of_mem_coneMidCircle ⟨h2, by linarith⟩)
    hp.1 (by linarith [hp.2])).2.2

end CircularCone

end Papers.arxiv_2012_02213
