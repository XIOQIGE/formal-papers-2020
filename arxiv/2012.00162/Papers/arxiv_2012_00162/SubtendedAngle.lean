module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
David Hruška, "A note on directional Lipschitz continuity in the Euclidean plane",
arXiv:2012.00162 (v1), https://arxiv.org/abs/2012.00162 (Real Anal. Exchange 46(2): 441-450, 2021,
DOI 10.14321/realanalexch.46.2.0441). Original paper copyright (c) 2020 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Hausdorff

import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Subtended-Angle Bound and Borel--Cantelli Lemma for Planar Discs

This module formalizes the subtended-angle bound and Borel--Cantelli lemma from
Hruška's note (`arXiv:2012.00162v1`):
1. **Subtended angle of a planar disc** (`Papers.arxiv_2012_00162.subtendedDirections`,
   `Papers.arxiv_2012_00162.subtendedAngle`, `Papers.arxiv_2012_00162.subtendedAngle_lt_pi_mul_div`,
   `Papers.arxiv_2012_00162.hausdorffMeasure_one_subtendedDirections_le`): for an open disc
   $B(x, r) \subseteq \mathbb{R}^2$ ($r > 0$) and a point $y \in \mathbb{R}^2 \setminus
   \overline{B(x, r)}$, the set of unit directions $u \in \mathbb{S}^1$ whose open ray
   $\{y + t u \mid t > 0\}$ intersects $B(x, r)$ has $1$-dimensional Hausdorff measure (subtended
   angle) strictly less than $\pi r / \|y - x\|$.
2. **Borel--Cantelli lemma** (`measure_limsup_atTop_eq_zero_of_tsum_lt_top`): for
   any countable sequence of sets $\{A_i : i \in \mathbb{N}\}$ with
   $\sum_{i=0}^\infty \mu(A_i) < \infty$, the upper limit $\limsup_{i \to \infty} A_i$ has
   $\mu$-measure zero.

## Main declarations

- `Papers.arxiv_2012_00162.subtendedDirections`: set of unit vectors $u \in \mathbb{S}^1 \subseteq
  \mathbb{R}^2$ whose open positive ray from $y$ meets the open disc $B(x, r)$.
- `Papers.arxiv_2012_00162.subtendedAngle`: $1$-dimensional Hausdorff measure $\mathcal{H}^1$ of
  `Papers.arxiv_2012_00162.subtendedDirections y x r`.
- `Papers.arxiv_2012_00162.subtendedAngle_lt_pi_mul_div`: Proposition 2 (`\label{uhel_kruhu}`): for
  $r > 0$ and $y \notin \overline{B(x, r)}$, the subtended angle satisfies
  $\theta < \pi r / \|y - x\|$.
- `measure_limsup_atTop_eq_zero_of_tsum_lt_top`: Proposition 3 (`\label{bc}`).

## Source correspondence

- Source file: `main.tex` (`arXiv:2012.00162v1`):
  - Proposition `\label{uhel_kruhu}`: `Papers.arxiv_2012_00162.subtendedAngle_lt_pi_mul_div`.
  - Proposition `\label{bc}`: `Papers.arxiv_2012_00162.measure_limsup_atTop_eq_zero_of_tsum_lt_top`.
-/

public section

noncomputable section

open Filter Metric Set MeasureTheory
open scoped ENNReal

namespace Papers.arxiv_2012_00162

/-- The set of unit directions `u ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1` (embedded in
`EuclideanSpace ℝ (Fin 2)`) whose open positive ray `{y + t • u | t > 0}` intersects the open
disc `Metric.ball x r`. -/
def subtendedDirections (y x : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {u | ‖u‖ = 1 ∧ ∃ t : ℝ, 0 < t ∧ y + t • u ∈ ball x r}

/-- Defining formula for `Papers.arxiv_2012_00162.subtendedDirections`. -/
theorem subtendedDirections_def (y x : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    subtendedDirections y x r = {u | ‖u‖ = 1 ∧ ∃ t : ℝ, 0 < t ∧ y + t • u ∈ ball x r} :=
  (rfl)

/-- Membership characterization for `Papers.arxiv_2012_00162.subtendedDirections`. -/
@[simp, grind =]
theorem mem_subtendedDirections_iff {y x u : EuclideanSpace ℝ (Fin 2)} {r : ℝ} :
    u ∈ subtendedDirections y x r ↔ ‖u‖ = 1 ∧ ∃ t : ℝ, 0 < t ∧ y + t • u ∈ ball x r :=
  (Iff.rfl)

/-- The angle subtended by the open disc `Metric.ball x r` when viewed from `y` in `ℝ²`, defined
as the 1-dimensional Hausdorff measure (arc length on `𝕊¹`) of `subtendedDirections y x r`. -/
def subtendedAngle (y x : EuclideanSpace ℝ (Fin 2)) (r : ℝ) : ℝ :=
  (Measure.hausdorffMeasure 1 (subtendedDirections y x r)).toReal

/-- Defining formula for `Papers.arxiv_2012_00162.subtendedAngle`. -/
theorem subtendedAngle_def (y x : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    subtendedAngle y x r = (Measure.hausdorffMeasure 1 (subtendedDirections y x r)).toReal :=
  (rfl)

/-- The unit-circle parametrization `θ ↦ (cos θ, sin θ)` in `EuclideanSpace ℝ (Fin 2)`. -/
private def circleParam (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![Real.cos θ, Real.sin θ]

private lemma circleParam_apply_zero (θ : ℝ) : circleParam θ 0 = Real.cos θ := rfl

private lemma circleParam_apply_one (θ : ℝ) : circleParam θ 1 = Real.sin θ := rfl

private lemma norm_circleParam (θ : ℝ) : ‖circleParam θ‖ = 1 := by
  have hsq : ‖circleParam θ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, circleParam_apply_zero, circleParam_apply_one,
      Real.norm_eq_abs, sq_abs]
    exact Real.cos_sq_add_sin_sq θ
  nlinarith [norm_nonneg (circleParam θ)]

private lemma lipschitzWith_circleParam : LipschitzWith 1 circleParam := by
  refine LipschitzWith.of_dist_le_mul fun θ₁ θ₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, Real.dist_eq]
  have hsq : ‖circleParam θ₁ - circleParam θ₂‖ ^ 2 ≤ (θ₁ - θ₂) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, PiLp.sub_apply, circleParam_apply_zero, circleParam_apply_one,
      Real.norm_eq_abs, sq_abs]
    have hcos_sub : (Real.cos θ₁ - Real.cos θ₂) ^ 2 + (Real.sin θ₁ - Real.sin θ₂) ^ 2 =
        2 - 2 * Real.cos (θ₁ - θ₂) := by
      have h1 := Real.cos_sq_add_sin_sq θ₁
      have h2 := Real.cos_sq_add_sin_sq θ₂
      have h3 := Real.cos_sub θ₁ θ₂
      nlinarith
    have hge : 1 - (θ₁ - θ₂) ^ 2 / 2 ≤ Real.cos (θ₁ - θ₂) := Real.one_sub_sq_div_two_le_cos
    linarith
  have habs : |θ₁ - θ₂| ^ 2 = (θ₁ - θ₂) ^ 2 := sq_abs _
  nlinarith [norm_nonneg (circleParam θ₁ - circleParam θ₂), abs_nonneg (θ₁ - θ₂)]

private lemma exists_angle_circleParam {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    ∃ θ : ℝ, circleParam θ = u := by
  let z : ℂ := ⟨u 0, u 1⟩
  have hz_norm : ‖z‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    have hns : Complex.normSq z = (u 0) ^ 2 + (u 1) ^ 2 := by
      simp [z, Complex.normSq_apply, sq]
    rw [Complex.norm_def, hns, ← hsq, hu]
    simp
  refine ⟨Complex.arg z, ?_⟩
  ext i
  fin_cases i
  · change Real.cos (Complex.arg z) = u 0
    have := Complex.cos_arg (show z ≠ 0 by intro h; simp [h] at hz_norm)
    simpa [z, hz_norm] using this
  · change Real.sin (Complex.arg z) = u 1
    have := Complex.sin_arg z
    simpa [z, hz_norm] using this

/-- Rotation by `α` preserves inner product with `circleParam`. -/
private lemma inner_circleParam_circleParam (θ₁ θ₂ : ℝ) :
    inner ℝ (circleParam θ₁) (circleParam θ₂) = Real.cos (θ₁ - θ₂) := by
  rw [PiLp.inner_apply]
  simp only [Fin.sum_univ_two, circleParam_apply_zero, circleParam_apply_one,
    RCLike.inner_apply, conj_trivial]
  rw [Real.cos_sub]
  ring

/-- The 1-dimensional Hausdorff measure of `subtendedDirections y x r` is bounded above by
`ENNReal.ofReal (2 * Real.arcsin (r / ‖y - x‖))` whenever `0 < r` and `y ∉ closedBall x r`. -/
theorem hausdorffMeasure_one_subtendedDirections_le {y x : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hr : 0 < r) (hy : y ∉ closedBall x r) :
    Measure.hausdorffMeasure 1 (subtendedDirections y x r) ≤
      ENNReal.ofReal (2 * Real.arcsin (r / ‖y - x‖)) := by
  have hr_lt_d : r < ‖y - x‖ := by
    rw [mem_closedBall, dist_eq_norm, not_le] at hy
    exact hy
  have hd_pos : 0 < ‖y - x‖ := hr.trans hr_lt_d
  set w : EuclideanSpace ℝ (Fin 2) := ‖x - y‖⁻¹ • (x - y)
  have hxy_norm : ‖x - y‖ = ‖y - x‖ := norm_sub_rev x y
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, hxy_norm, abs_of_pos (inv_pos.2 hd_pos),
      inv_mul_cancel₀ hd_pos.ne']
  obtain ⟨θ₀, hθ₀⟩ := exists_angle_circleParam hw_norm
  set α : ℝ := Real.arcsin (r / ‖y - x‖)
  have hratio_pos : 0 < r / ‖y - x‖ := div_pos hr hd_pos
  have hratio_lt1 : r / ‖y - x‖ < 1 := (div_lt_one hd_pos).2 hr_lt_d
  have hα_pos : 0 < α := Real.arcsin_pos.2 hratio_pos
  have hα_lt_pi2 : α < Real.pi / 2 := Real.arcsin_lt_pi_div_two.2 hratio_lt1
  have hsin_α : Real.sin α = r / ‖y - x‖ :=
    Real.sin_arcsin (by linarith) hratio_lt1.le
  -- Show `subtendedDirections y x r ⊆ circleParam '' Ioo (θ₀ - α) (θ₀ + α)`.
  have hsub : subtendedDirections y x r ⊆ circleParam '' Ioo (θ₀ - α) (θ₀ + α) := by
    intro u ⟨hu_norm, t, ht_pos, ht_ball⟩
    rw [mem_ball, dist_eq_norm] at ht_ball
    -- Rewrite `‖y + t • u - x‖ < r` as `‖t • u - (x - y)‖ < r`.
    have hdiff : y + t • u - x = t • u - (x - y) := by abel
    rw [hdiff] at ht_ball
    -- Expand `‖t • u - (x - y)‖ ^ 2 < r ^ 2`:
    -- `t^2 - 2 t ⟨u, x - y⟩ + ‖x - y‖^2 < r^2`.
    have hsq_lt : ‖t • u - (x - y)‖ ^ 2 < r ^ 2 := by nlinarith [norm_nonneg (t • u - (x - y))]
    have hexp : ‖t • u - (x - y)‖ ^ 2 =
        t ^ 2 - 2 * t * inner ℝ u (x - y) + ‖y - x‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, hu_norm, mul_one,
        inner_smul_left, RCLike.conj_to_real, hxy_norm]
      ring
    rw [hexp] at hsq_lt
    -- Complete the square in `t`:
    -- `(t - ⟨u, x - y⟩)^2 + ‖y - x‖^2 - ⟨u, x - y⟩^2 < r^2`, so
    -- `‖y - x‖^2 - ⟨u, x - y⟩^2 < r^2` AND since `t > 0` and `‖y - x‖^2 > r^2`, `⟨u, x - y⟩ > 0`.
    have hinner_pos : 0 < inner ℝ u (x - y) := by
      by_contra hle
      push Not at hle
      have h1 : 0 ≤ -2 * t * inner ℝ u (x - y) := by nlinarith
      nlinarith
    have hinner_sq : ‖y - x‖ ^ 2 - r ^ 2 < (inner ℝ u (x - y)) ^ 2 := by
      nlinarith [sq_nonneg (t - inner ℝ u (x - y))]
    -- Since `inner ℝ u (x - y) = ‖y - x‖ * inner ℝ u w`, we get `inner ℝ u w > cos α`.
    have hinner_w : inner ℝ u (x - y) = ‖y - x‖ * inner ℝ u w := by
      simp only [w, inner_smul_right, hxy_norm]
      field_simp [hd_pos.ne']
    have hcos_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, hα_lt_pi2⟩
    have hcos_sq : (Real.cos α) ^ 2 = 1 - (r / ‖y - x‖) ^ 2 := by
      have := Real.sin_sq_add_cos_sq α
      rw [hsin_α] at this
      linarith
    have huw_gt : Real.cos α < inner ℝ u w := by
      rw [hinner_w] at hinner_pos hinner_sq
      have huw_pos : 0 < inner ℝ u w := pos_of_mul_pos_right hinner_pos hd_pos.le
      have hsq_uw : (Real.cos α) ^ 2 < (inner ℝ u w) ^ 2 := by
        rw [hcos_sq]
        have h1 : ‖y - x‖ ^ 2 * (1 - (r / ‖y - x‖) ^ 2) = ‖y - x‖ ^ 2 - r ^ 2 := by
          field_simp [hd_pos.ne']
        have h2 : ‖y - x‖ ^ 2 * (1 - (r / ‖y - x‖) ^ 2) < ‖y - x‖ ^ 2 * (inner ℝ u w) ^ 2 := by
          nlinarith
        exact lt_of_mul_lt_mul_left h2 (by positivity)
      nlinarith
    -- Pick an angle `θ` for `u` shifted into `(θ₀ - π, θ₀ + π]`.
    obtain ⟨θ₁, hθ₁⟩ := exists_angle_circleParam hu_norm
    let k : ℤ := ⌊(θ₁ - θ₀ + Real.pi) / (2 * Real.pi)⌋
    let θ : ℝ := θ₁ - k * (2 * Real.pi)
    have hθ_eq : circleParam θ = u := by
      rw [← hθ₁]
      ext i
      fin_cases i
      · change Real.cos (θ₁ - k * (2 * Real.pi)) = Real.cos θ₁
        have h1 : θ₁ - k * (2 * Real.pi) = θ₁ + ((-k : ℤ) : ℝ) * (2 * Real.pi) := by
          push_cast; ring
        rw [h1, Real.cos_add_int_mul_two_pi]
      · change Real.sin (θ₁ - k * (2 * Real.pi)) = Real.sin θ₁
        have h1 : θ₁ - k * (2 * Real.pi) = θ₁ + ((-k : ℤ) : ℝ) * (2 * Real.pi) := by
          push_cast; ring
        rw [h1, Real.sin_add_int_mul_two_pi]
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    have hfl_le : (k : ℝ) ≤ (θ₁ - θ₀ + Real.pi) / (2 * Real.pi) := Int.floor_le _
    have hlt_fl : (θ₁ - θ₀ + Real.pi) / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have hdiff_ge : -Real.pi ≤ θ - θ₀ := by
      have h1 : (k : ℝ) * (2 * Real.pi) ≤ θ₁ - θ₀ + Real.pi :=
        (le_div_iff₀ h2pi_pos).1 hfl_le
      dsimp [θ]; linarith
    have hdiff_lt : θ - θ₀ < Real.pi := by
      have h1 : θ₁ - θ₀ + Real.pi < ((k : ℝ) + 1) * (2 * Real.pi) :=
        (div_lt_iff₀ h2pi_pos).1 hlt_fl
      dsimp [θ]; linarith
    have hcos_gt : Real.cos α < Real.cos |θ - θ₀| := by
      rw [Real.cos_abs, ← inner_circleParam_circleParam θ θ₀, hθ_eq, hθ₀]
      exact huw_gt
    have habs_le_pi : |θ - θ₀| ≤ Real.pi := abs_le.2 ⟨hdiff_ge, hdiff_lt.le⟩
    have habs_lt_α : |θ - θ₀| < α := by
      by_contra hge
      push Not at hge
      have hanti := Real.strictAntiOn_cos.antitoneOn
        ⟨hα_pos.le, by linarith⟩ ⟨abs_nonneg _, habs_le_pi⟩ hge
      linarith
    have hmem_Ioo : θ ∈ Ioo (θ₀ - α) (θ₀ + α) := by
      rw [abs_lt] at habs_lt_α
      exact ⟨by linarith, by linarith⟩
    exact ⟨θ, hmem_Ioo, hθ_eq⟩
  have hlip : Measure.hausdorffMeasure 1 (circleParam '' Ioo (θ₀ - α) (θ₀ + α)) ≤
      Measure.hausdorffMeasure 1 (Ioo (θ₀ - α) (θ₀ + α)) := by
    have h1 := lipschitzWith_circleParam.hausdorffMeasure_image_le (d := 1) zero_le_one
      (Ioo (θ₀ - α) (θ₀ + α))
    simpa using h1
  calc
    Measure.hausdorffMeasure 1 (subtendedDirections y x r)
      ≤ Measure.hausdorffMeasure 1 (circleParam '' Ioo (θ₀ - α) (θ₀ + α)) :=
        measure_mono hsub
    _ ≤ Measure.hausdorffMeasure 1 (Ioo (θ₀ - α) (θ₀ + α)) := hlip
    _ = volume (Ioo (θ₀ - α) (θ₀ + α)) := by rw [MeasureTheory.hausdorffMeasure_real]
    _ = ENNReal.ofReal ((θ₀ + α) - (θ₀ - α)) := Real.volume_Ioo
    _ = ENNReal.ofReal (2 * α) := by congr 1; ring

/-- Planar disc subtended-angle bound: let $B = B(x, r)$ be an open disc in $\mathbb{R}^2$
($r > 0$) and let $y \in \mathbb{R}^2 \setminus \overline{B}$. Then the angle $\theta$ subtended
by $B$ when viewed from $y$ satisfies $\theta < \pi r / \|y - x\|$. -/
theorem subtendedAngle_lt_pi_mul_div {y x : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hr : 0 < r) (hy : y ∉ closedBall x r) :
    subtendedAngle y x r < Real.pi * (r / ‖y - x‖) := by
  have hr_lt_d : r < ‖y - x‖ := by
    rw [mem_closedBall, dist_eq_norm, not_le] at hy
    exact hy
  have hd_pos : 0 < ‖y - x‖ := hr.trans hr_lt_d
  set t : ℝ := r / ‖y - x‖
  have ht_pos : 0 < t := div_pos hr hd_pos
  have ht_lt1 : t < 1 := (div_lt_one hd_pos).2 hr_lt_d
  have hα_pos : 0 < Real.arcsin t := Real.arcsin_pos.2 ht_pos
  have hα_lt_pi2 : Real.arcsin t < Real.pi / 2 := Real.arcsin_lt_pi_div_two.2 ht_lt1
  have hmeas_le := hausdorffMeasure_one_subtendedDirections_le hr hy
  have hangle_le : subtendedAngle y x r ≤ 2 * Real.arcsin t := by
    rw [subtendedAngle_def]
    have hne : Measure.hausdorffMeasure 1 (subtendedDirections y x r) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hmeas_le
    have h1 := (ENNReal.toReal_le_toReal hne ENNReal.ofReal_ne_top).2 hmeas_le
    rwa [ENNReal.toReal_ofReal (by positivity)] at h1
  -- Strict Jordan inequality: for `0 < u < π / 2`, `(2 / π) * u < sin u`, so
  -- `2 * arcsin t < π * t` for `0 < t < 1`.
  have hjordan : 2 * Real.arcsin t < Real.pi * t := by
    set u : ℝ := Real.arcsin t
    have hu_sin : Real.sin u = t := Real.sin_arcsin (by linarith) ht_lt1.le
    rw [← hu_sin]
    have hstrict : (2 / Real.pi) * u < Real.sin u := by
      have hsc := strictConcaveOn_sin_Icc
      let s : ℝ := u / (Real.pi / 2)
      have hs0 : 0 < s := div_pos hα_pos (by positivity)
      have hs1 : s < 1 := (div_lt_one (by positivity)).2 hα_lt_pi2
      have h1s0 : 0 < 1 - s := sub_pos.2 hs1
      have hsum : (1 - s) + s = 1 := by ring
      have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
      have hpi2_mem : Real.pi / 2 ∈ Icc (0 : ℝ) Real.pi :=
        ⟨by positivity, by linarith [Real.pi_pos]⟩
      have hne : (0 : ℝ) ≠ Real.pi / 2 := by linarith [Real.pi_pos]
      have hconc := hsc.2 h0_mem hpi2_mem hne h1s0 hs0 hsum
      have hcomb : (1 - s) • (0 : ℝ) + s • (Real.pi / 2) = u := by
        simp only [smul_eq_mul, mul_zero, zero_add, s]
        field_simp [Real.pi_pos.ne']
      rw [hcomb, Real.sin_zero, Real.sin_pi_div_two] at hconc
      have hs_eq : (2 / Real.pi) * u = s := by
        dsimp [s]
        field_simp [Real.pi_pos.ne']
      simpa [hs_eq] using hconc
    have := mul_lt_mul_of_pos_left hstrict Real.pi_pos
    have hcancel : Real.pi * ((2 / Real.pi) * u) = 2 * u := by field_simp [Real.pi_pos.ne']
    linarith
  exact hangle_le.trans_lt hjordan

/-- Borel--Cantelli lemma: if $\{A_i : i \in \mathbb{N}\}$ is a countable family of sets in a
measure space satisfying $\sum_{i=0}^\infty \mu(A_i) < \infty$, then
$\mu(\limsup_{i \to \infty} A_i) = 0$. -/
theorem measure_limsup_atTop_eq_zero_of_tsum_lt_top {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {A : ℕ → Set α} (hA : ∑' i, μ (A i) < ∞) :
    μ (limsup A atTop) = 0 :=
  measure_limsup_atTop_eq_zero hA.ne

end Papers.arxiv_2012_00162

end
end
