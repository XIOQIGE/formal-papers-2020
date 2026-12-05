module

public import Papers.arxiv_2004_13114.SpatialProfile
public import PaperLib.Probability.PointProcess.PoissonConfigMeasure
public import PaperLib.Probability.StochasticGeometry.BooleanModel

import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Probability.PointProcess.Poisson.Basic

/-!
# $\tau$-Tolerance $m$-Intersection, Intersection, $m$-Cover, and Cover Probabilities

Formalizes Section III.C–F of Kaushlendra Pandey and Abhishek Gupta, *"Coverage Improvement of
Wireless Sensor Networks via Spatial Profile Information"* (`arXiv:2004.13114v1`,
`CovImpCorrelationv12.2.tex`, lines 342–471), for a disk region of interest
$C = \mathcal{B}(0, r) \subset \mathbb{R}^2$ and a homogeneous Poisson point process of sensors
with intensity $\lambda \ge 0$ and $\tau$-tolerance sensing radius $R_{\mathrm{eff}} = R_S(\tau)$:

- **$m$-Intersection probability (Theorem 2, Eq. (7))**: `intersectingSensorCount`,
  `intersectingSensorCount_eq_windowCount`, `mIntersectionProb`, and `mIntersectionProb_eq`.
- **Optimal density for $m$-intersection (Remark 2, Eq. (8))**: `optIntersectionDensity`,
  `maxMIntersectionProb`, `mIntersectionProb_optDensity`, `mIntersectionProb_le_max`, and
  monotonicity (`optIntersectionDensity_antitone_right`, `optIntersectionDensity_strictAnti_right`,
  `optIntersectionDensity_antitone_left`, `optIntersectionDensity_strictAnti_left`).
- **Intersection probability (Corollary 3, Eq. (9))**: `intersectionProb`, `intersectionProb_eq`,
  and `hasSum_mIntersectionProb`.
- **$m$-Cover probability (Theorem 3, Eqs. (10)–(11))**: `coveringBallSensorCount`,
  `coveringBallSensorCount_eq_windowCount_erosion`, `mCoverProb`, `mCoverProb_eq`, and
  `mCoverProb_zero_eq`.
- **Cover probability (Corollary 4, Eq. (12))**: `coverProb`, `coverProb_eq`, and
  `hasSum_mCoverProb`.

## Main declarations

- `Papers.arxiv_2004_13114.intersectingSensorCount`,
  `Papers.arxiv_2004_13114.intersectingSensorCount_eq_windowCount`,
  `Papers.arxiv_2004_13114.mIntersectionProb`,
  `Papers.arxiv_2004_13114.mIntersectionProb_eq`.
- `Papers.arxiv_2004_13114.optIntersectionDensity`,
  `Papers.arxiv_2004_13114.maxMIntersectionProb`,
  `Papers.arxiv_2004_13114.mIntersectionProb_optDensity`,
  `Papers.arxiv_2004_13114.mIntersectionProb_le_max`,
  `Papers.arxiv_2004_13114.optIntersectionDensity_antitone_right`,
  `Papers.arxiv_2004_13114.optIntersectionDensity_strictAnti_right`,
  `Papers.arxiv_2004_13114.optIntersectionDensity_antitone_left`,
  `Papers.arxiv_2004_13114.optIntersectionDensity_strictAnti_left`.
- `Papers.arxiv_2004_13114.intersectionProb`,
  `Papers.arxiv_2004_13114.intersectionProb_eq`,
  `Papers.arxiv_2004_13114.hasSum_mIntersectionProb`.
- `Papers.arxiv_2004_13114.coveringBallSensorCount`,
  `Papers.arxiv_2004_13114.coveringBallSensorCount_eq_windowCount_erosion`,
  `Papers.arxiv_2004_13114.mCoverProb`,
  `Papers.arxiv_2004_13114.mCoverProb_eq`,
  `Papers.arxiv_2004_13114.mCoverProb_zero_eq`.
- `Papers.arxiv_2004_13114.coverProb`,
  `Papers.arxiv_2004_13114.coverProb_eq`,
  `Papers.arxiv_2004_13114.hasSum_mCoverProb`.

## Source correspondence

- `CovImpCorrelationv12.2.tex` (`arXiv:2004.13114v1`):
  - Section III.C, Theorem 2 & Eq. (7) (lines 349–370):
    `intersectingSensorCount`, `intersectingSensorCount_eq_windowCount`, `mIntersectionProb`,
    `mIntersectionProb_eq`.
  - Section III.C, Remark 2 & Eq. (8) (lines 372–379):
    `optIntersectionDensity`, `maxMIntersectionProb`, `mIntersectionProb_optDensity`,
    `mIntersectionProb_le_max`, and monotonicity theorems (also referenced in Section IV, line 551).
  - Section III.D, Corollary 3 & Eq. (9) (lines 396–404):
    `intersectionProb`, `intersectionProb_eq`, `hasSum_mIntersectionProb`.
  - Section III.E, Theorem 3 & Eqs. (10)–(11) (lines 413–442):
    `coveringBallSensorCount`, `coveringBallSensorCount_eq_windowCount_erosion`, `mCoverProb`,
    `mCoverProb_eq`, `mCoverProb_zero_eq`.
  - Section III.F, Corollary 4 & Eq. (12) (lines 462–471):
    `coverProb`, `coverProb_eq`, `hasSum_mCoverProb`.

## Formalization notes

- In Remark 2 (`CovImpCorrelationv12.2.tex:372–379`), Eq. (8) prints the maximum
  $m$-intersection probability at $\lambda^{\mathrm{opt}} = m / (\pi (R_S(\tau) + r)^2)$ as
  $\mu_m(\tau)_{\mathrm{max}} = m e^{-m} / m!$ with $m$ in place of $m^m$. Substituting
  $\lambda = \lambda^{\mathrm{opt}}$ into Theorem 2 (Eq. (7)) yields $m^m e^{-m} / m!$
  (`maxMIntersectionProb`, with $0^0 = 1$ at $m = 0$).
- In Theorem 3 (Eq. (11), `CovImpCorrelationv12.2.tex:434–441`), the indicator factor
  `1(R_S(τ) > r)` holds for `1 ≤ m` (`mCoverProb_eq`), whereas at `m = 0` with `R_S(τ) ≤ r`
  almost surely zero sensors cover `B(0, r)`, giving `β_0(τ) = 1` (`mCoverProb_zero_eq`).
- See `README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open MeasureTheory Metric ProbabilityTheory Set Bornology
open scoped ENNReal NNReal Pointwise Nat

namespace Papers.arxiv_2004_13114

/-! ### Private Poisson Window-Count Helpers -/

section WindowCountLaw

private theorem closedBall_zero_vadd_eq (x : Plane) (R : ℝ) :
    x +ᵥ Metric.closedBall (0 : Plane) R = Metric.closedBall x R := by
  ext z
  simp [dist_eq_norm, norm_sub_rev]

private theorem poissonConfigMeasure_real_windowCount_eq (lam : ℝ≥0) {Λ : Set Plane}
    (hΛm : MeasurableSet Λ) (hΛb : IsBounded Λ) (m : ℕ) :
    (poissonConfigMeasure lam volume).real {ω | windowCount Λ ω = m} =
      Real.exp (-((lam : ℝ) * volume.real Λ)) *
        ((lam : ℝ) * volume.real Λ) ^ m / (Nat.factorial m : ℝ) := by
  have hfin : ((lam : ℝ≥0∞) • (volume : Measure Plane)) Λ < ∞ := by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top hΛb.measure_lt_top
  let μ : ℝ≥0 := (((lam : ℝ≥0∞) • (volume : Measure Plane)) Λ).toNNReal
  have hμ_coe : (μ : ℝ) = (lam : ℝ) * volume.real Λ := by
    have h1 : ((μ : ℝ≥0) : ℝ≥0∞) = ((lam : ℝ≥0∞) • (volume : Measure Plane)) Λ :=
      ENNReal.coe_toNNReal hfin.ne
    have h2 : (μ : ℝ) = (((lam : ℝ≥0∞) • (volume : Measure Plane)) Λ).toReal := by
      simpa using congrArg ENNReal.toReal h1
    rw [h2, smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
      measureReal_def]
  have hprm := isPoissonRandomMeasure_toMeasure_poissonConfigMeasure lam (volume : Measure Plane)
  have hlaw :
      HasLaw (fun ω : PointConfig Plane ↦ ω.toMeasure Λ)
        ((poissonMeasure μ).map (Nat.cast : ℕ → ℝ≥0∞))
        (poissonConfigMeasure lam volume) :=
    hprm.hasLaw hΛm hfin
  have hfun : (fun ω : PointConfig Plane ↦ ω.toMeasure Λ) =
      (fun ω : PointConfig Plane ↦ (windowCount Λ ω : ℝ≥0∞)) := by
    funext ω
    rw [← windowCountENN_eq_toMeasure hΛm ω, windowCountENN_eq_coe_windowCount_of_isBounded hΛb ω]
  rw [hfun] at hlaw
  have hmeas_lhs :
      Measurable (fun ω : PointConfig Plane ↦ (windowCount Λ ω : ℝ≥0∞)) :=
    (measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞)).comp (measurable_windowCount hΛm)
  have hpre_lhs :
      (fun ω : PointConfig Plane ↦ (windowCount Λ ω : ℝ≥0∞)) ⁻¹' {(m : ℝ≥0∞)} =
        {ω | windowCount Λ ω = m} := by
    ext ω
    simp
  have hpre_rhs : (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {(m : ℝ≥0∞)} = {m} := by
    ext n
    simp
  have hmeas_eq :
      (poissonConfigMeasure lam volume) {ω | windowCount Λ ω = m} = poissonMeasure μ {m} := by
    have hmap := congrArg (fun ν : Measure ℝ≥0∞ ↦ ν {(m : ℝ≥0∞)}) hlaw.map_eq
    rw [Measure.map_apply hmeas_lhs (measurableSet_singleton _), hpre_lhs,
      Measure.map_apply (measurable_of_countable (Nat.cast : ℕ → ℝ≥0∞))
        (measurableSet_singleton _), hpre_rhs] at hmap
    exact hmap
  rw [measureReal_def, hmeas_eq, ← measureReal_def, poissonMeasure_real_singleton μ m, hμ_coe]

end WindowCountLaw

/-! ### 1. $m$-Intersection Probability and Theorem 2 (Section III.C) -/

section MIntersectionProb

/-- Number of sensors in `ω` whose `τ`-tolerance sensing zone `x +ᵥ Metric.closedBall 0 R_eff`
has nonempty intersection with the region of interest `Metric.closedBall (0 : Plane) r`. -/
@[expose] def intersectingSensorCount (R_eff r : ℝ) (ω : PointConfig Plane) : ℕ :=
  (ω.pts ∩ hittingLocus (fun x : Plane ↦ x +ᵥ Metric.closedBall (0 : Plane) R_eff)
    (Metric.closedBall (0 : Plane) r)).ncard

theorem intersectingSensorCount_def (R_eff r : ℝ) :
    intersectingSensorCount R_eff r = fun ω ↦
      (ω.pts ∩ hittingLocus (fun x : Plane ↦ x +ᵥ Metric.closedBall (0 : Plane) R_eff)
        (Metric.closedBall (0 : Plane) r)).ncard :=
  rfl

@[simp, grind =]
theorem intersectingSensorCount_apply (R_eff r : ℝ) (ω : PointConfig Plane) :
    intersectingSensorCount R_eff r ω =
      (ω.pts ∩ hittingLocus (fun x : Plane ↦ x +ᵥ Metric.closedBall (0 : Plane) R_eff)
        (Metric.closedBall (0 : Plane) r)).ncard :=
  rfl

/-- A sensor at `x` has `τ`-tolerance sensing zone intersecting `Metric.closedBall (0 : Plane) r`
if and only if `x ∈ Metric.closedBall (0 : Plane) (R_eff + r)` (`0 ≤ R_eff, 0 ≤ r`), reducing
`intersectingSensorCount` to `windowCount` on the Minkowski-dilated disk. -/
theorem intersectingSensorCount_eq_windowCount {R_eff r : ℝ} (hR : 0 ≤ R_eff) (hr : 0 ≤ r)
    (ω : PointConfig Plane) :
    intersectingSensorCount R_eff r ω =
      windowCount (Metric.closedBall (0 : Plane) (R_eff + r)) ω := by
  have hlocus :
      hittingLocus (fun x : Plane ↦ x +ᵥ Metric.closedBall (0 : Plane) R_eff)
        (Metric.closedBall (0 : Plane) r) =
      Metric.closedBall (0 : Plane) (R_eff + r) := by
    ext x
    rw [mem_hittingLocus_iff, closedBall_zero_vadd_eq,
      closedBall_inter_closedBall_nonempty_iff hR hr x]
  rw [intersectingSensorCount_apply, windowCount_apply, hlocus]

/-- The `τ`-tolerance `m`-intersection probability `μ_m(τ)` for region of interest
`C = Metric.closedBall (0 : Plane) r`: the probability under `poissonConfigMeasure lam volume`
that `C` intersects the `τ`-tolerance sensing zone of exactly `m` sensors. -/
@[expose] def mIntersectionProb (lam : ℝ≥0) (R_eff r : ℝ) (m : ℕ) : ℝ :=
  (poissonConfigMeasure lam volume).real {ω | intersectingSensorCount R_eff r ω = m}

theorem mIntersectionProb_def (lam : ℝ≥0) (R_eff r : ℝ) (m : ℕ) :
    mIntersectionProb lam R_eff r m =
      (poissonConfigMeasure lam volume).real {ω | intersectingSensorCount R_eff r ω = m} :=
  rfl

@[simp, grind =]
theorem mIntersectionProb_apply (lam : ℝ≥0) (R_eff r : ℝ) (m : ℕ) :
    mIntersectionProb lam R_eff r m =
      (poissonConfigMeasure lam volume).real {ω | intersectingSensorCount R_eff r ω = m} :=
  rfl

/-- **Theorem 2 (Eq. (7)).** For `0 ≤ R_eff` and `0 ≤ r`, the `τ`-tolerance
`m`-intersection probability for `C = Metric.closedBall (0 : Plane) r` equals
`exp(-λ π (R_eff + r)^2) * (λ π (R_eff + r)^2)^m / m!`. -/
theorem mIntersectionProb_eq (lam : ℝ≥0) {R_eff r : ℝ} (hR : 0 ≤ R_eff) (hr : 0 ≤ r) (m : ℕ) :
    mIntersectionProb lam R_eff r m =
      Real.exp (-((lam : ℝ) * Real.pi * (R_eff + r) ^ 2)) *
        ((lam : ℝ) * Real.pi * (R_eff + r) ^ 2) ^ m / (Nat.factorial m : ℝ) := by
  have hevent : {ω | intersectingSensorCount R_eff r ω = m} =
      {ω | windowCount (Metric.closedBall (0 : Plane) (R_eff + r)) ω = m} := by
    ext ω
    rw [mem_ofPred_eq, mem_ofPred_eq, intersectingSensorCount_eq_windowCount hR hr ω]
  rw [mIntersectionProb_apply, hevent,
    poissonConfigMeasure_real_windowCount_eq lam measurableSet_closedBall
      Metric.isBounded_closedBall m,
    volume_real_closedBall_plane 0 (add_nonneg hR hr)]
  rw [← mul_assoc]

end MIntersectionProb

/-! ### 2. Optimal Sensor Density for $m$-Intersection (Remark 2) -/

section OptimalIntersectionDensity

/-- Optimal sensor density `λ^opt = m / (π (R_eff + r)^2)` maximizing the `τ`-tolerance
`m`-intersection probability (Remark 2). -/
@[expose] def optIntersectionDensity (R_eff r : ℝ) (m : ℕ) : ℝ :=
  (m : ℝ) / (Real.pi * (R_eff + r) ^ 2)

theorem optIntersectionDensity_def (R_eff r : ℝ) (m : ℕ) :
    optIntersectionDensity R_eff r m = (m : ℝ) / (Real.pi * (R_eff + r) ^ 2) :=
  rfl

@[simp, grind =]
theorem optIntersectionDensity_apply (R_eff r : ℝ) (m : ℕ) :
    optIntersectionDensity R_eff r m = (m : ℝ) / (Real.pi * (R_eff + r) ^ 2) :=
  rfl

theorem optIntersectionDensity_nonneg (R_eff r : ℝ) (m : ℕ) :
    0 ≤ optIntersectionDensity R_eff r m := by
  rw [optIntersectionDensity_def]
  positivity

/-- Maximum attainable `τ`-tolerance `m`-intersection probability `m^m e^{-m} / m!`
(with `0^0 = 1` at `m = 0`). -/
@[expose] def maxMIntersectionProb (m : ℕ) : ℝ :=
  (m : ℝ) ^ m * Real.exp (-(m : ℝ)) / (Nat.factorial m : ℝ)

theorem maxMIntersectionProb_def (m : ℕ) :
    maxMIntersectionProb m = (m : ℝ) ^ m * Real.exp (-(m : ℝ)) / (Nat.factorial m : ℝ) :=
  rfl

@[simp, grind =]
theorem maxMIntersectionProb_apply (m : ℕ) :
    maxMIntersectionProb m = (m : ℝ) ^ m * Real.exp (-(m : ℝ)) / (Nat.factorial m : ℝ) :=
  rfl

theorem maxMIntersectionProb_zero : maxMIntersectionProb 0 = 1 := by
  rw [maxMIntersectionProb_def]
  simp

/-- **Remark 2 (attainment at `λ^opt`, Eq. (8)).** For `0 ≤ R_eff`, `0 ≤ r`, and `0 < R_eff + r`,
evaluating `mIntersectionProb` at `optIntersectionDensity R_eff r m` achieves
`maxMIntersectionProb m`. -/
theorem mIntersectionProb_optDensity {R_eff r : ℝ} (hR : 0 ≤ R_eff) (hr : 0 ≤ r)
    (hpos : 0 < R_eff + r) (m : ℕ) :
    mIntersectionProb ⟨optIntersectionDensity R_eff r m,
        optIntersectionDensity_nonneg R_eff r m⟩ R_eff r m =
      maxMIntersectionProb m := by
  let lamOpt : ℝ≥0 := ⟨optIntersectionDensity R_eff r m, optIntersectionDensity_nonneg R_eff r m⟩
  change mIntersectionProb lamOpt R_eff r m = maxMIntersectionProb m
  rw [mIntersectionProb_eq lamOpt hR hr m, maxMIntersectionProb_def]
  have hlam : (lamOpt : ℝ) = (m : ℝ) / (Real.pi * (R_eff + r) ^ 2) := rfl
  rw [hlam]
  have hden : Real.pi * (R_eff + r) ^ 2 ≠ 0 := by positivity
  have hcancel :
      (m : ℝ) / (Real.pi * (R_eff + r) ^ 2) * Real.pi * (R_eff + r) ^ 2 = (m : ℝ) := by
    calc
      (m : ℝ) / (Real.pi * (R_eff + r) ^ 2) * Real.pi * (R_eff + r) ^ 2 =
          (m : ℝ) / (Real.pi * (R_eff + r) ^ 2) * (Real.pi * (R_eff + r) ^ 2) := by ring
      _ = (m : ℝ) := div_mul_cancel₀ _ hden
  rw [hcancel, mul_comm]

/-- **Remark 2 (global optimality, Eq. (8)).** For every sensor density `lam : ℝ≥0` and
`0 ≤ R_eff`, `0 ≤ r`, `mIntersectionProb lam R_eff r m ≤ maxMIntersectionProb m`. -/
theorem mIntersectionProb_le_max (lam : ℝ≥0) {R_eff r : ℝ} (hR : 0 ≤ R_eff) (hr : 0 ≤ r)
    (m : ℕ) :
    mIntersectionProb lam R_eff r m ≤ maxMIntersectionProb m := by
  rw [mIntersectionProb_eq lam hR hr m, maxMIntersectionProb_def]
  have hfac : (0 : ℝ) < m ! := Nat.cast_pos.mpr (Nat.factorial_pos m)
  refine (div_le_div_iff_of_pos_right hfac).mpr ?_
  set x : ℝ := (lam : ℝ) * Real.pi * (R_eff + r) ^ 2
  have hx : 0 ≤ x := by positivity
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, pow_zero, mul_one, neg_zero, Real.exp_zero]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  · rcases eq_or_lt_of_le hx with hx0 | hxpos
    · rw [← hx0, zero_pow hm.ne', mul_zero]
      positivity
    · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have h1 : x / (m : ℝ) ≤ Real.exp (x / (m : ℝ) - 1) := by
        linarith [Real.add_one_le_exp (x / (m : ℝ) - 1)]
      have h2 : (x / (m : ℝ)) ^ m ≤ Real.exp (x - (m : ℝ)) := by
        have hpow := pow_le_pow_left₀ (by positivity) h1 m
        rw [← Real.exp_nat_mul] at hpow
        have hexp_arg : (m : ℝ) * (x / (m : ℝ) - 1) = x - (m : ℝ) := by
          rw [mul_sub, mul_div_cancel₀ _ hm_pos.ne', mul_one]
        rwa [hexp_arg] at hpow
      rw [div_pow, sub_eq_add_neg, Real.exp_add] at h2
      have hmul := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (m : ℝ) ^ m * Real.exp (-x) by positivity)
      have hpos_m : (m : ℝ) ^ m ≠ 0 := by positivity
      calc
        Real.exp (-x) * x ^ m =
            (m : ℝ) ^ m * Real.exp (-x) * (x ^ m / (m : ℝ) ^ m) := by
          field_simp [hpos_m]
        _ ≤ (m : ℝ) ^ m * Real.exp (-x) * (Real.exp x * Real.exp (-(m : ℝ))) := hmul
        _ = (m : ℝ) ^ m * (Real.exp (-x) * Real.exp x) * Real.exp (-(m : ℝ)) := by ring
        _ = (m : ℝ) ^ m * Real.exp (-(m : ℝ)) := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- `optIntersectionDensity R_eff r m` is nonincreasing in the target disk radius `r ≥ 0`
for `0 ≤ R_eff` and `0 < R_eff + r₁`. -/
theorem optIntersectionDensity_antitone_right {R_eff r₁ r₂ : ℝ} (_hR : 0 ≤ R_eff)
    (_hr₁ : 0 ≤ r₁) (hpos : 0 < R_eff + r₁) (hr : r₁ ≤ r₂) (m : ℕ) :
    optIntersectionDensity R_eff r₂ m ≤ optIntersectionDensity R_eff r₁ m := by
  rw [optIntersectionDensity_def, optIntersectionDensity_def]
  refine div_le_div_of_nonneg_left (Nat.cast_nonneg m) (by positivity) ?_
  exact mul_le_mul_of_nonneg_left
    (sq_le_sq.mpr (by rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith))
    Real.pi_pos.le

/-- For `1 ≤ m`, `0 ≤ R_eff`, `0 ≤ r₁`, and `0 < R_eff + r₁`, `optIntersectionDensity R_eff r m`
is strictly decreasing in `r`. -/
theorem optIntersectionDensity_strictAnti_right {R_eff r₁ r₂ : ℝ} (_hR : 0 ≤ R_eff)
    (_hr₁ : 0 ≤ r₁) (hpos : 0 < R_eff + r₁) (hr : r₁ < r₂) {m : ℕ} (hm : 1 ≤ m) :
    optIntersectionDensity R_eff r₂ m < optIntersectionDensity R_eff r₁ m := by
  rw [optIntersectionDensity_def, optIntersectionDensity_def]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hm)
  refine div_lt_div_of_pos_left hm_pos (by positivity) ?_
  exact mul_lt_mul_of_pos_left
    (sq_lt_sq.mpr (by rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith))
    Real.pi_pos

/-- `optIntersectionDensity R_eff r m` is nonincreasing in the effective sensing radius
`R_eff ≥ 0` for `0 ≤ r` and `0 < R₁ + r`. -/
theorem optIntersectionDensity_antitone_left {R₁ R₂ r : ℝ} (hR₁ : 0 ≤ R₁)
    (hR : R₁ ≤ R₂) (hr : 0 ≤ r) (hpos : 0 < R₁ + r) (m : ℕ) :
    optIntersectionDensity R₂ r m ≤ optIntersectionDensity R₁ r m := by
  have h1 : optIntersectionDensity R₂ r m = optIntersectionDensity r R₂ m := by
    simp only [optIntersectionDensity_def, add_comm]
  have h2 : optIntersectionDensity R₁ r m = optIntersectionDensity r R₁ m := by
    simp only [optIntersectionDensity_def, add_comm]
  rw [h1, h2]
  exact optIntersectionDensity_antitone_right hr hR₁ (by linarith) hR m

/-- For `1 ≤ m`, `0 ≤ R₁`, `0 ≤ r`, and `0 < R₁ + r`, `optIntersectionDensity R_eff r m`
is strictly decreasing in `R_eff`. -/
theorem optIntersectionDensity_strictAnti_left {R₁ R₂ r : ℝ} (hR₁ : 0 ≤ R₁)
    (hR : R₁ < R₂) (hr : 0 ≤ r) (hpos : 0 < R₁ + r) {m : ℕ} (hm : 1 ≤ m) :
    optIntersectionDensity R₂ r m < optIntersectionDensity R₁ r m := by
  have h1 : optIntersectionDensity R₂ r m = optIntersectionDensity r R₂ m := by
    simp only [optIntersectionDensity_def, add_comm]
  have h2 : optIntersectionDensity R₁ r m = optIntersectionDensity r R₁ m := by
    simp only [optIntersectionDensity_def, add_comm]
  rw [h1, h2]
  exact optIntersectionDensity_strictAnti_right hr hR₁ (by linarith) hR hm

end OptimalIntersectionDensity

/-! ### 3. Intersection Probability and Corollary 3 (Section III.D) -/

section IntersectionProb

/-- The `τ`-tolerance intersection probability `μ(τ)` for region of interest
`C = Metric.closedBall (0 : Plane) r`: the probability under `poissonConfigMeasure lam volume`
that `C` has nonempty intersection with the `τ`-tolerance sensing zone of at least one sensor. -/
@[expose] def intersectionProb (lam : ℝ≥0) (R_eff r : ℝ) : ℝ :=
  (poissonConfigMeasure lam volume).real {ω | 1 ≤ intersectingSensorCount R_eff r ω}

theorem intersectionProb_def (lam : ℝ≥0) (R_eff r : ℝ) :
    intersectionProb lam R_eff r =
      (poissonConfigMeasure lam volume).real {ω | 1 ≤ intersectingSensorCount R_eff r ω} :=
  rfl

@[simp, grind =]
theorem intersectionProb_apply (lam : ℝ≥0) (R_eff r : ℝ) :
    intersectionProb lam R_eff r =
      (poissonConfigMeasure lam volume).real {ω | 1 ≤ intersectingSensorCount R_eff r ω} :=
  rfl

/-- **Corollary 3 (Eq. (9)).** For `0 ≤ R_eff` and `0 ≤ r`,
`intersectionProb lam R_eff r = 1 - exp(-λ π (r + R_eff)^2)`. -/
theorem intersectionProb_eq (lam : ℝ≥0) {R_eff r : ℝ} (hR : 0 ≤ R_eff) (hr : 0 ≤ r) :
    intersectionProb lam R_eff r =
      1 - Real.exp (-((lam : ℝ) * Real.pi * (r + R_eff) ^ 2)) := by
  have hcompl :
      {ω | 1 ≤ intersectingSensorCount R_eff r ω} =
        {ω | windowCount (Metric.closedBall (0 : Plane) (R_eff + r)) ω = 0}ᶜ := by
    ext ω
    simp only [mem_ofPred_eq, mem_compl_iff, intersectingSensorCount_eq_windowCount hR hr,
      Nat.one_le_iff_ne_zero]
  have hmeas :
      MeasurableSet {ω | windowCount (Metric.closedBall (0 : Plane) (R_eff + r)) ω = 0} :=
    measurable_windowCount measurableSet_closedBall (measurableSet_singleton 0)
  have hzero :
      (poissonConfigMeasure lam volume).real
          {ω | windowCount (Metric.closedBall (0 : Plane) (R_eff + r)) ω = 0} =
        mIntersectionProb lam R_eff r 0 := by
    rw [mIntersectionProb_apply]
    congr 1
    ext ω
    simp only [mem_ofPred_eq, intersectingSensorCount_eq_windowCount hR hr]
  rw [intersectionProb_apply, hcompl, probReal_compl_eq_one_sub hmeas, hzero,
    mIntersectionProb_eq lam hR hr 0]
  simp [add_comm R_eff r]

/-- Series decomposition `μ(τ) = ∑_{m=1}^∞ μ_m(τ)` (Section III.D, unnumbered display). -/
theorem hasSum_mIntersectionProb (lam : ℝ≥0) {R_eff r : ℝ} (hR : 0 ≤ R_eff) (hr : 0 ≤ r) :
    HasSum (fun m : ℕ ↦ mIntersectionProb lam R_eff r (m + 1))
      (intersectionProb lam R_eff r) := by
  let μ : ℝ≥0 := ⟨(lam : ℝ) * Real.pi * (R_eff + r) ^ 2, by positivity⟩
  have hsum1 := hasSum_one_poissonMeasure μ
  have hshift := (hasSum_nat_add_iff' 1).mpr hsum1
  simp only [Finset.sum_range_one, pow_zero, mul_one, Nat.factorial_zero,
    Nat.cast_one, div_one] at hshift
  have hμ : (μ : ℝ) = (lam : ℝ) * Real.pi * (R_eff + r) ^ 2 := rfl
  have hfn :
      (fun m : ℕ ↦ Real.exp (-(μ : ℝ)) * (μ : ℝ) ^ (m + 1) / ((m + 1)! : ℝ)) =
      fun m : ℕ ↦ mIntersectionProb lam R_eff r (m + 1) := by
    funext m
    rw [mIntersectionProb_eq lam hR hr (m + 1)]
    rfl
  rw [hfn, hμ, add_comm R_eff r, ← intersectionProb_eq lam hR hr] at hshift
  exact hshift

end IntersectionProb

/-! ### 4. $m$-Cover Probability and Theorem 3 (Section III.E) -/

section MCoverProb

/-- Number of sensors in `ω` whose `τ`-tolerance sensing zone `x +ᵥ Metric.closedBall 0 R_eff`
completely covers the region of interest `Metric.closedBall (0 : Plane) r`. -/
@[expose] def coveringBallSensorCount (R_eff r : ℝ) (ω : PointConfig Plane) : ℕ :=
  (ω.pts ∩ {x : Plane | Metric.closedBall (0 : Plane) r ⊆
    x +ᵥ Metric.closedBall (0 : Plane) R_eff}).ncard

theorem coveringBallSensorCount_def (R_eff r : ℝ) :
    coveringBallSensorCount R_eff r = fun ω ↦
      (ω.pts ∩ {x : Plane | Metric.closedBall (0 : Plane) r ⊆
        x +ᵥ Metric.closedBall (0 : Plane) R_eff}).ncard :=
  rfl

@[simp, grind =]
theorem coveringBallSensorCount_apply (R_eff r : ℝ) (ω : PointConfig Plane) :
    coveringBallSensorCount R_eff r ω =
      (ω.pts ∩ {x : Plane | Metric.closedBall (0 : Plane) r ⊆
        x +ᵥ Metric.closedBall (0 : Plane) R_eff}).ncard :=
  rfl

/-- A sensor at `x` has `τ`-tolerance sensing zone containing `Metric.closedBall (0 : Plane) r`
if and only if
`x ∈ erosion (Metric.closedBall (0 : Plane) R_eff) (Metric.closedBall (0 : Plane) r)`,
reducing `coveringBallSensorCount` to `windowCount` on the Minkowski erosion. -/
theorem coveringBallSensorCount_eq_windowCount_erosion (R_eff r : ℝ) (ω : PointConfig Plane) :
    coveringBallSensorCount R_eff r ω =
      windowCount (erosion (Metric.closedBall (0 : Plane) R_eff)
        (Metric.closedBall (0 : Plane) r)) ω := by
  have heros :
      {x : Plane | Metric.closedBall (0 : Plane) r ⊆
        x +ᵥ Metric.closedBall (0 : Plane) R_eff} =
      erosion (Metric.closedBall (0 : Plane) R_eff) (Metric.closedBall (0 : Plane) r) := by
    ext x
    simp only [mem_ofPred_eq, closedBall_zero_vadd_eq]
    exact closedBall_subset_closedBall_iff R_eff r x
  rw [coveringBallSensorCount_apply, windowCount_apply, heros]

/-- The `τ`-tolerance `m`-cover probability `β_m(τ)` for region of interest
`C = Metric.closedBall (0 : Plane) r`: the probability under `poissonConfigMeasure lam volume`
that `C` lies entirely inside the `τ`-tolerance sensing zone of exactly `m` sensors. -/
@[expose] def mCoverProb (lam : ℝ≥0) (R_eff r : ℝ) (m : ℕ) : ℝ :=
  (poissonConfigMeasure lam volume).real {ω | coveringBallSensorCount R_eff r ω = m}

theorem mCoverProb_def (lam : ℝ≥0) (R_eff r : ℝ) (m : ℕ) :
    mCoverProb lam R_eff r m =
      (poissonConfigMeasure lam volume).real {ω | coveringBallSensorCount R_eff r ω = m} :=
  rfl

@[simp, grind =]
theorem mCoverProb_apply (lam : ℝ≥0) (R_eff r : ℝ) (m : ℕ) :
    mCoverProb lam R_eff r m =
      (poissonConfigMeasure lam volume).real {ω | coveringBallSensorCount R_eff r ω = m} :=
  rfl

private theorem mCoverProb_of_lt (lam : ℝ≥0) {R_eff r : ℝ} (hr : 0 ≤ r) (hrR : r < R_eff)
    (m : ℕ) :
    mCoverProb lam R_eff r m =
      Real.exp (-((lam : ℝ) * Real.pi * (R_eff - r) ^ 2)) *
        ((lam : ℝ) * Real.pi * (R_eff - r) ^ 2) ^ m / (Nat.factorial m : ℝ) := by
  have hevent : {ω | coveringBallSensorCount R_eff r ω = m} =
      {ω | windowCount (Metric.closedBall (0 : Plane) (R_eff - r)) ω = m} := by
    ext ω
    rw [mem_ofPred_eq, mem_ofPred_eq, coveringBallSensorCount_eq_windowCount_erosion R_eff r ω,
      erosion_closedBall_zero R_eff hr, ite_eq_left hrR.le]
  rw [mCoverProb_apply, hevent,
    poissonConfigMeasure_real_windowCount_eq lam measurableSet_closedBall
      Metric.isBounded_closedBall m,
    volume_real_closedBall_plane 0 (sub_nonneg.mpr hrR.le)]
  rw [← mul_assoc]

private theorem mCoverProb_of_eq (lam : ℝ≥0) {R_eff r : ℝ} (hr : 0 ≤ r) (hrR : r = R_eff)
    (m : ℕ) :
    mCoverProb lam R_eff r m = if m = 0 then 1 else 0 := by
  have hevent : {ω | coveringBallSensorCount R_eff r ω = m} =
      {ω | windowCount (Metric.closedBall (0 : Plane) 0) ω = m} := by
    ext ω
    rw [mem_ofPred_eq, mem_ofPred_eq, coveringBallSensorCount_eq_windowCount_erosion R_eff r ω,
      erosion_closedBall_zero R_eff hr, ite_eq_left hrR.le, hrR, sub_self]
  rw [mCoverProb_apply, hevent,
    poissonConfigMeasure_real_windowCount_eq lam measurableSet_closedBall
      Metric.isBounded_closedBall m,
    volume_real_closedBall_plane 0 le_rfl]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · simp [hm.ne']

private theorem mCoverProb_of_gt (lam : ℝ≥0) {R_eff r : ℝ} (hr : 0 ≤ r) (hrR : R_eff < r)
    (m : ℕ) :
    mCoverProb lam R_eff r m = if m = 0 then 1 else 0 := by
  have heros :
      erosion (Metric.closedBall (0 : Plane) R_eff) (Metric.closedBall (0 : Plane) r) = ∅ := by
    rw [erosion_closedBall_zero R_eff hr, ite_eq_right (not_le.mpr hrR)]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have huniv : {ω : PointConfig Plane | coveringBallSensorCount R_eff r ω = 0} = Set.univ := by
      ext ω
      rw [mem_ofPred_eq, coveringBallSensorCount_eq_windowCount_erosion R_eff r ω, heros]
      simp
    rw [mCoverProb_apply, huniv]
    simp
  · have hemp : {ω : PointConfig Plane | coveringBallSensorCount R_eff r ω = m} = ∅ := by
      ext ω
      rw [mem_ofPred_eq, coveringBallSensorCount_eq_windowCount_erosion R_eff r ω, heros]
      simp [hm.ne]
    rw [mCoverProb_apply, hemp]
    simp [hm.ne']

/-- **Theorem 3 (Eq. (11)).** For `0 ≤ R_eff`, `0 ≤ r`, and `1 ≤ m`,
the `τ`-tolerance `m`-cover probability for `C = Metric.closedBall (0 : Plane) r` equals
`exp(-λ π (R_eff - r)^2) * (λ π (R_eff - r)^2)^m / m!` when `r < R_eff` and `0` otherwise
(in particular at `r = R_eff`, where the erosion `{0}` has Lebesgue area `0`). -/
theorem mCoverProb_eq (lam : ℝ≥0) {R_eff r : ℝ} (_hR : 0 ≤ R_eff) (hr : 0 ≤ r) {m : ℕ}
    (hm : 1 ≤ m) :
    mCoverProb lam R_eff r m =
      if r < R_eff then
        Real.exp (-((lam : ℝ) * Real.pi * (R_eff - r) ^ 2)) *
          ((lam : ℝ) * Real.pi * (R_eff - r) ^ 2) ^ m / (Nat.factorial m : ℝ)
      else 0 := by
  have hm0 : m ≠ 0 := by omega
  rcases lt_trichotomy r R_eff with hlt | heq | hgt
  · rw [ite_eq_left hlt, mCoverProb_of_lt lam hr hlt m]
  · rw [ite_eq_right (not_lt.mpr heq.ge), mCoverProb_of_eq lam hr heq m, ite_eq_right hm0]
  · rw [ite_eq_right (not_lt.mpr hgt.le), mCoverProb_of_gt lam hr hgt m, ite_eq_right hm0]

/-- Zero-cover probability `β_0(τ)` for `0 ≤ R_eff` and `0 ≤ r`: equals
`exp(-λ π (R_eff - r)^2)` when `r < R_eff` and `1` when `R_eff ≤ r`. -/
theorem mCoverProb_zero_eq (lam : ℝ≥0) {R_eff r : ℝ} (_hR : 0 ≤ R_eff) (hr : 0 ≤ r) :
    mCoverProb lam R_eff r 0 =
      if r < R_eff then Real.exp (-((lam : ℝ) * Real.pi * (R_eff - r) ^ 2)) else 1 := by
  rcases lt_trichotomy r R_eff with hlt | heq | hgt
  · rw [ite_eq_left hlt, mCoverProb_of_lt lam hr hlt 0]
    simp
  · rw [ite_eq_right (not_lt.mpr heq.ge), mCoverProb_of_eq lam hr heq 0, ite_eq_left rfl]
  · rw [ite_eq_right (not_lt.mpr hgt.le), mCoverProb_of_gt lam hr hgt 0, ite_eq_left rfl]

end MCoverProb

/-! ### 5. Cover Probability and Corollary 4 (Section III.F) -/

section CoverProb

/-- The `τ`-tolerance cover probability `β(τ)` for region of interest
`C = Metric.closedBall (0 : Plane) r`: the probability under `poissonConfigMeasure lam volume`
that `C` lies entirely inside the `τ`-tolerance sensing zone of at least one sensor. -/
@[expose] def coverProb (lam : ℝ≥0) (R_eff r : ℝ) : ℝ :=
  (poissonConfigMeasure lam volume).real {ω | 1 ≤ coveringBallSensorCount R_eff r ω}

theorem coverProb_def (lam : ℝ≥0) (R_eff r : ℝ) :
    coverProb lam R_eff r =
      (poissonConfigMeasure lam volume).real {ω | 1 ≤ coveringBallSensorCount R_eff r ω} :=
  rfl

@[simp, grind =]
theorem coverProb_apply (lam : ℝ≥0) (R_eff r : ℝ) :
    coverProb lam R_eff r =
      (poissonConfigMeasure lam volume).real {ω | 1 ≤ coveringBallSensorCount R_eff r ω} :=
  rfl

/-- **Corollary 4 (Eq. (12)).** For `0 ≤ R_eff` and `0 ≤ r`,
`coverProb lam R_eff r = if r < R_eff then 1 - exp(-λ π (R_eff - r)^2) else 0`. -/
theorem coverProb_eq (lam : ℝ≥0) {R_eff r : ℝ} (hR : 0 ≤ R_eff) (hr : 0 ≤ r) :
    coverProb lam R_eff r =
      if r < R_eff then 1 - Real.exp (-((lam : ℝ) * Real.pi * (R_eff - r) ^ 2)) else 0 := by
  have hcompl :
      {ω | 1 ≤ coveringBallSensorCount R_eff r ω} =
        {ω | coveringBallSensorCount R_eff r ω = 0}ᶜ := by
    ext ω
    simp [Nat.one_le_iff_ne_zero]
  have hmeas : MeasurableSet {ω | coveringBallSensorCount R_eff r ω = 0} := by
    have heq :
        {ω | coveringBallSensorCount R_eff r ω = 0} =
          {ω | windowCount (erosion (Metric.closedBall (0 : Plane) R_eff)
            (Metric.closedBall (0 : Plane) r)) ω = 0} := by
      ext ω
      rw [mem_ofPred_eq, mem_ofPred_eq, coveringBallSensorCount_eq_windowCount_erosion R_eff r ω]
    rw [heq, erosion_closedBall_zero R_eff hr]
    split_ifs
    · exact measurable_windowCount measurableSet_closedBall (measurableSet_singleton 0)
    · exact measurable_windowCount MeasurableSet.empty (measurableSet_singleton 0)
  rw [coverProb_apply, hcompl, probReal_compl_eq_one_sub hmeas, ← mCoverProb_apply,
    mCoverProb_zero_eq lam hR hr]
  split_ifs <;> ring

/-- Series decomposition `β(τ) = ∑_{m=1}^∞ β_m(τ)` (Section III.F, unnumbered display). -/
theorem hasSum_mCoverProb (lam : ℝ≥0) {R_eff r : ℝ} (hR : 0 ≤ R_eff) (hr : 0 ≤ r) :
    HasSum (fun m : ℕ ↦ mCoverProb lam R_eff r (m + 1)) (coverProb lam R_eff r) := by
  by_cases hrR : r < R_eff
  · let μ : ℝ≥0 := ⟨(lam : ℝ) * Real.pi * (R_eff - r) ^ 2, by positivity⟩
    have hsum1 := hasSum_one_poissonMeasure μ
    have hshift := (hasSum_nat_add_iff' 1).mpr hsum1
    simp only [Finset.sum_range_one, pow_zero, mul_one, Nat.factorial_zero,
      Nat.cast_one, div_one] at hshift
    have hfn :
        (fun m : ℕ ↦ Real.exp (-(μ : ℝ)) * (μ : ℝ) ^ (m + 1) / (Nat.factorial (m + 1) : ℝ)) =
        fun m : ℕ ↦ mCoverProb lam R_eff r (m + 1) := by
      funext m
      rw [mCoverProb_eq lam hR hr (Nat.le_add_left 1 m), ite_eq_left hrR]
      rfl
    rw [coverProb_eq lam hR hr, ite_eq_left hrR]
    rwa [hfn] at hshift
  · have hzero : (fun m : ℕ ↦ mCoverProb lam R_eff r (m + 1)) = fun _ ↦ 0 := by
      funext m
      rw [mCoverProb_eq lam hR hr (Nat.le_add_left 1 m), ite_eq_right hrR]
    rw [hzero, coverProb_eq lam hR hr, ite_eq_right hrR]
    exact hasSum_zero

end CoverProb

end Papers.arxiv_2004_13114
