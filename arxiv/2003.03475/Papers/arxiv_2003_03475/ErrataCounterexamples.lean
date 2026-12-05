module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajan Puri, "Beta Critical for the
   Schrodinger Operator with Delta Potential", arXiv:2003.03475 (v1),
   https://arxiv.org/abs/2003.03475. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2003_03475.OneDimDelta
public import Papers.arxiv_2003_03475.TwoDimCritical

import PaperLib.Analysis.SpecialFunctions.Bessel
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# Errata Counterexamples and Non-Vacuity for `arXiv:2003.03475v1`

Formalizes standing-hypothesis non-vacuity checks and genuine-carrier counterexamples for the
discrepancies identified in Sections 2 and 3 of Rajan Puri, "Beta Critical for the Schrodinger
Operator with Delta Potential" (`arXiv:2003.03475v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2003_03475.standing_hypotheses_nonvacuous_1d`,
  `Papers.arxiv_2003_03475.standing_hypotheses_nonvacuous_2d`:
  joint satisfiability of the 1D and 2D standing hypotheses on concrete parameters.
* `Papers.arxiv_2003_03475.exists_twoDimCircleEigen_coupling_ge`,
  `Papers.arxiv_2003_03475.not_twoDimCircleEigen_coupling_lt_half`,
  `Papers.arxiv_2003_03475.not_betaCritical_twoDimCircle_lt_half`,
  `Papers.arxiv_2003_03475.not_hasTwoDimCircleNegEigen_one_of_le_half`:
  disproofs of the `β ∈ (0, 1 / 2)` bound in Theorem `thm2`.
* `Papers.arxiv_2003_03475.paperInnerAnsatz`,
  `Papers.arxiv_2003_03475.laplacian_paperInner_wrong_sign`,
  `Papers.arxiv_2003_03475.tendsto_paperG_nhdsGT_zero_atTop`,
  `Papers.arxiv_2003_03475.paperG_ne_neg_one`,
  `Papers.arxiv_2003_03475.paperReducedCoupling_lt_half`,
  `Papers.arxiv_2003_03475.tendsto_paperReducedCoupling_nhdsGT_zero`,
  `Papers.arxiv_2003_03475.betaCritical_paperReducedCoupling_eq_zero`:
  disproofs of the Section 3 `J₀, Y₀` inner ansatz, `g(k, a) = -1` approximation, and reduced
  equation `-1 + K₁(k(1 + a)) / K₀(k(1 + a)) = β / k`.
* `Papers.arxiv_2003_03475.not_hasDirichletNegEigen_one_div`,
  `Papers.arxiv_2003_03475.isHalfLineRobinEigen_two_half`,
  `Papers.arxiv_2003_03475.robin_half_coupling_gt_of_lt_one`:
  Section 2 disproofs for the Dirichlet boundary strictness (`β = 1 / a`) and the Robin
  inequality `β / 2 ≤ k` at `a = 2, k = 1 / 2`.

## Source correspondence

Corresponds to `beta_critical.tex` (`arXiv:2003.03475v1`),
Sections 2–3,
and `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology Gradient InnerProductSpace Laplacian ContDiff

namespace Papers.arxiv_2003_03475

/-! ### Standing-Hypothesis Non-Vacuity -/

/-- Standing hypotheses and negative-eigenvalue predicates for the 1D Dirichlet, Neumann, and
Robin half-line problems are jointly satisfiable (`a = 1`, `β = 2`). -/
theorem standing_hypotheses_nonvacuous_1d :
    0 < (1 : ℝ) ∧ (0 : ℝ) ≤ 2 ∧ hasDirichletNegEigen 1 2 ∧
      hasNeumannNegEigen 1 2 ∧ hasRobinNegEigen 1 2 :=
  ⟨one_pos, by norm_num, (hasDirichletNegEigen_iff_gt one_pos).mpr (by norm_num),
    (hasNeumannNegEigen_iff_pos one_pos).mpr (by norm_num),
    hasRobinNegEigen_of_nonneg one_pos (by norm_num)⟩

/-- Standing hypotheses and weak eigenfunction predicates for the 2D exterior Dirichlet circle
delta-potential problem are jointly satisfiable (`a = 1`, `k = 1`, `β = trueCircleCoupling 1 1`). -/
theorem standing_hypotheses_nonvacuous_2d :
    0 < (1 : ℝ) ∧ 0 ≤ trueCircleCoupling 1 1 ∧ 0 < (1 : ℝ) ∧
      IsCircleDeltaDirichletEigen 1 (trueCircleCoupling 1 1) (-((1 : ℝ) ^ 2))
        (twoDimCircleEigen 1 1) ∧
      hasTwoDimCircleNegEigen 1 (trueCircleCoupling 1 1) := by
  have hβ_pos : 0 < trueCircleCoupling 1 1 := trueCircleCoupling_pos one_pos one_pos
  have heig : IsCircleDeltaDirichletEigen 1 (trueCircleCoupling 1 1) (-((1 : ℝ) ^ 2))
      (twoDimCircleEigen 1 1) := isCircleDeltaDirichletEigen_twoDimCircleEigen one_pos one_pos
  refine ⟨one_pos, hβ_pos.le, one_pos, heig, ?_⟩
  rw [hasTwoDimCircleNegEigen_iff]
  exact ⟨-((1 : ℝ) ^ 2), by norm_num, twoDimCircleEigen 1 1, heig⟩

/-! ### Section 3 Case-2 Disproofs (`β ∈ (0, 1 / 2)` in `thm2`) -/

/-- For every `a > 0` and every `M : ℝ`, there exist `β ≥ M`, `k > 0`, and a genuine weak `H¹₀`
eigenfunction of the 2D exterior Dirichlet problem with coupling `β` and eigenvalue `-k²`. -/
theorem exists_twoDimCircleEigen_coupling_ge {a M : ℝ} (ha : 0 < a) :
    ∃ β ≥ M, ∃ k > 0, ∃ u : EuclideanSpace ℝ (Fin 2) → ℝ,
      IsCircleDeltaDirichletEigen a β (-(k ^ 2)) u := by
  let k : ℝ := max 1 M
  have hk : 0 < k := lt_of_lt_of_le one_pos (le_max_left 1 M)
  have hβ : M ≤ trueCircleCoupling a k :=
    (le_max_right 1 M).trans (lt_trueCircleCoupling ha hk).le
  exact ⟨trueCircleCoupling a k, hβ, k, hk, twoDimCircleEigen a k,
    isCircleDeltaDirichletEigen_twoDimCircleEigen ha hk⟩

/-- Disproof of the claim that every 2D exterior Dirichlet negative eigenfunction satisfies
`β < 1 / 2`. -/
theorem not_twoDimCircleEigen_coupling_lt_half {a : ℝ} (ha : 0 < a) :
    ¬ (∀ β k : ℝ, 0 < k → (∃ u, IsCircleDeltaDirichletEigen a β (-(k ^ 2)) u) → β < 1 / 2) := by
  intro h
  obtain ⟨β, hβ, k, hk, u, hu⟩ := exists_twoDimCircleEigen_coupling_ge (a := a) (M := 1) ha
  have hlt := h β k hk ⟨u, hu⟩
  linarith

private lemma half_lt_betaCritical_one :
    1 / 2 < 1 / ((1 + (1 : ℝ)) * Real.log (1 + 1)) := by
  have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_lt : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  rw [show (1 + (1 : ℝ)) = 2 by norm_num, one_div_lt_one_div (by positivity) (by positivity)]
  nlinarith

/-- At `a = 1`, the true critical coupling `betaCritical (hasTwoDimCircleNegEigen 1)` strictly
exceeds `1 / 2`. -/
theorem not_betaCritical_twoDimCircle_lt_half :
    1 / 2 < betaCritical (hasTwoDimCircleNegEigen 1) ∧
      ¬ (betaCritical (hasTwoDimCircleNegEigen 1) < 1 / 2) := by
  have hlt : 1 / 2 < betaCritical (hasTwoDimCircleNegEigen 1) := by
    rw [betaCritical_twoDimCircle one_pos]
    exact half_lt_betaCritical_one
  exact ⟨hlt, not_lt_of_gt hlt⟩

/-- At `a = 1`, no coupling `β ∈ [0, 1 / 2]` admits a negative eigenvalue of the 2D exterior
Dirichlet circle delta-potential operator. -/
theorem not_hasTwoDimCircleNegEigen_one_of_le_half {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / 2) :
    ¬ hasTwoDimCircleNegEigen 1 β :=
  ((isCriticalCoupling_def _ _).mp (isCriticalCoupling_twoDimCircle one_pos)).2.1 β hβ0
    (hβ.trans_lt half_lt_betaCritical_one)

/-! ### Section 3 Proof-Step Disproofs (`J₀, Y₀` Ansatz, `g(k, a) = -1`, Reduced Equation) -/

/-- The paper's inner radial ansatz `y₁(r) = (Y₀(k) J₀(k r) - J₀(k) Y₀(k r)) / g₂(k, a)` lifted
to `EuclideanSpace ℝ (Fin 2)` via `r = ‖x‖`. -/
def paperInnerAnsatz (a k : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (Real.besselY 0 k * Real.besselJ 0 (k * ‖x‖) -
    Real.besselJ 0 k * Real.besselY 0 (k * ‖x‖)) / paperG2 k a

/-- Unapplied form of `paperInnerAnsatz`. -/
theorem paperInnerAnsatz_def (a k : ℝ) :
    paperInnerAnsatz a k = fun x ↦
      (Real.besselY 0 k * Real.besselJ 0 (k * ‖x‖) -
        Real.besselJ 0 k * Real.besselY 0 (k * ‖x‖)) / paperG2 k a := by
  rfl

/-- Evaluates `paperInnerAnsatz`. -/
@[simp, grind =]
theorem paperInnerAnsatz_apply (a k : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    paperInnerAnsatz a k x =
      (Real.besselY 0 k * Real.besselJ 0 (k * ‖x‖) -
        Real.besselJ 0 k * Real.besselY 0 (k * ‖x‖)) / paperG2 k a := by
  rfl

private def paperRadialNum (k r : ℝ) : ℝ :=
  Real.besselY 0 k * Real.besselJ 0 (k * r) - Real.besselJ 0 k * Real.besselY 0 (k * r)

private lemma hasDerivAt_paperRadialNum {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    HasDerivAt (paperRadialNum k)
      (k * (-Real.besselY 0 k * Real.besselJ 1 (k * r) +
        Real.besselJ 0 k * Real.besselY 1 (k * r))) r := by
  have hkr : 0 < k * r := mul_pos hk hr
  have hmul : HasDerivAt (fun t : ℝ ↦ k * t) k r := by
    simpa using (hasDerivAt_id r).const_mul k
  have hJ0 : HasDerivAt (Real.besselJ 0) (-Real.besselJ 1 (k * r)) (k * r) := by
    simpa using Real.hasDerivAt_besselJ 0 hkr
  have hJ := (hJ0.comp r hmul).const_mul (Real.besselY 0 k)
  have hY := ((Real.hasDerivAt_besselY0 hkr).comp r hmul).const_mul (Real.besselJ 0 k)
  refine (hJ.sub hY).congr_deriv ?_
  ring

private lemma hasDerivAt_paperG2_zero {k : ℝ} (hk : 0 < k) :
    HasDerivAt (paperG2 k) (-2 / Real.pi) 0 := by
  have hwr : Real.besselJ 0 k * Real.besselY 1 k - Real.besselJ 1 k * Real.besselY 0 k =
      -2 / (Real.pi * k) := by
    simpa using Real.besselJ_mul_besselY_sub 0 hk
  have hd1 : HasDerivAt (paperRadialNum k)
      (k * (-Real.besselY 0 k * Real.besselJ 1 (k * 1) +
        Real.besselJ 0 k * Real.besselY 1 (k * 1))) (1 + (0 : ℝ)) := by
    simpa using hasDerivAt_paperRadialNum hk one_pos
  have hadd : HasDerivAt (fun a : ℝ ↦ 1 + a) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
  have hcomp := hd1.comp (0 : ℝ) hadd
  have heq : (paperRadialNum k ∘ fun a : ℝ ↦ 1 + a) = paperG2 k := by
    ext a
    simp [paperRadialNum, paperG2_apply]
  rw [heq] at hcomp
  refine hcomp.congr_deriv ?_
  have hmul_val : k * (-Real.besselY 0 k * Real.besselJ 1 (k * 1) +
      Real.besselJ 0 k * Real.besselY 1 (k * 1)) * 1 =
      k * (Real.besselJ 0 k * Real.besselY 1 k - Real.besselJ 1 k * Real.besselY 0 k) := by
    rw [mul_one, mul_one]
    ring
  rw [hmul_val, hwr]
  field_simp [hk.ne']

private lemma exists_pos_paperG2_neg {k : ℝ} (hk : 0 < k) :
    ∃ δ > 0, ∀ a ∈ Set.Ioo 0 δ, paperG2 k a < 0 := by
  have h0 : paperG2 k 0 = 0 := by
    rw [paperG2_apply, add_zero, mul_one]
    ring
  have hslope := (hasDerivAt_paperG2_zero hk).tendsto_slope_zero_right
  have hneg : -2 / Real.pi < 0 := div_neg_of_neg_of_pos (by norm_num) Real.pi_pos
  have hev' : ∀ᶠ a : ℝ in 𝓝[>] 0, paperG2 k a < 0 := by
    filter_upwards [hslope.eventually (Iio_mem_nhds hneg), eventually_mem_nhdsWithin] with
      a ha (ha0 : 0 < a)
    rw [zero_add, h0, sub_zero, smul_eq_mul] at ha
    nlinarith [inv_mul_cancel₀ ha0.ne']
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev'
  exact ⟨δ, hδ, fun a ha ↦ hsub ha⟩

private lemma contDiffAt_paperRadialNum {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    ContDiffAt ℝ 2 (paperRadialNum k) r := by
  have hJ0 : ContDiff ℝ ∞ (Real.besselJ 0) := by simpa using Real.contDiff_besselJ_int 0
  have hJ : ContDiffAt ℝ 2 (fun t : ℝ ↦ Real.besselJ 0 (k * t)) r :=
    ((hJ0.of_le (by norm_cast)).comp (contDiff_const.mul contDiff_id)).contDiffAt
  have hY : ContDiffAt ℝ 2 (fun t : ℝ ↦ Real.besselY 0 (k * t)) r :=
    (((Real.contDiffOn_besselY_Ioi 0).of_le (by norm_cast)).contDiffAt
      (isOpen_Ioi.mem_nhds (mul_pos hk hr))).comp r (contDiff_const.mul contDiff_id).contDiffAt
  exact (contDiffAt_const.mul hJ).sub (contDiffAt_const.mul hY)

private lemma radial_ode_pos_scale {f : ℝ → ℝ} {k r : ℝ} (hk : 0 < k) (hr : 0 < r)
    (hd1 : deriv (fun s : ℝ ↦ f (k * s)) r = k * deriv f (k * r))
    (hd2 : deriv (deriv (fun s : ℝ ↦ f (k * s))) r = k ^ 2 * deriv (deriv f) (k * r))
    (hode : (k * r) ^ 2 * deriv (deriv f) (k * r) + (k * r) * deriv f (k * r) +
      (k * r) ^ 2 * f (k * r) = 0) :
    deriv (deriv (fun t : ℝ ↦ f (k * t))) r + r⁻¹ * deriv (fun t : ℝ ↦ f (k * t)) r =
      -(k ^ 2) * f (k * r) := by
  have hkr : 0 < k * r := mul_pos hk hr
  have hmul0 : k * r * (k * r * deriv (deriv f) (k * r) +
      deriv f (k * r) + k * r * f (k * r)) = 0 := by linear_combination hode
  have hlin := eq_zero_of_ne_zero_of_mul_left_eq_zero hkr.ne' hmul0
  have hode' : deriv (deriv f) (k * r) + (k * r)⁻¹ * deriv f (k * r) = -f (k * r) := by
    field_simp [hkr.ne']
    linarith
  have hscale := congrArg (k ^ 2 * ·) hode'
  have hmul : k ^ 2 * (k * r)⁻¹ * deriv f (k * r) = r⁻¹ * (k * deriv f (k * r)) := by
    field_simp [hk.ne', hr.ne']
  rw [hd1, hd2]
  linarith

private lemma radial_ode_besselJ_zero {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    deriv (deriv (fun t : ℝ ↦ Real.besselJ 0 (k * t))) r +
        r⁻¹ * deriv (fun t : ℝ ↦ Real.besselJ 0 (k * t)) r =
      -(k ^ 2) * Real.besselJ 0 (k * r) := by
  have hJ0 : ContDiff ℝ ∞ (Real.besselJ 0) := by simpa using Real.contDiff_besselJ_int 0
  have hJ1 : ContDiff ℝ ∞ (Real.besselJ 1) := by simpa using Real.contDiff_besselJ_int 1
  have hJ_diff := hJ0.differentiable (by simp)
  have hd1_eq : deriv (fun s : ℝ ↦ Real.besselJ 0 (k * s)) =
      fun t : ℝ ↦ k * deriv (Real.besselJ 0) (k * t) := by
    ext t
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.besselJ 0 (k * s))
        (deriv (Real.besselJ 0) (k * t) * k) t :=
      (hJ_diff (k * t)).hasDerivAt.comp t (by simpa using (hasDerivAt_id t).const_mul k)
    rw [h1.deriv, mul_comm]
  have hd_eq1 : deriv (Real.besselJ 0) = fun z ↦ -Real.besselJ 1 z := by
    ext z
    have h := (Real.hasDerivAt_besselJ_int 0 z).deriv
    have hm1 : Real.besselJ (-1 : ℝ) z = -Real.besselJ 1 z := by
      simpa using Real.besselJ_neg_int 1 z
    norm_num [hm1] at h
    linarith
  have hJ_diff2 : Differentiable ℝ (deriv (Real.besselJ 0)) := by
    rw [hd_eq1]
    exact (hJ1.differentiable (by simp)).neg
  have hJ_d2 : HasDerivAt (fun t : ℝ ↦ k * deriv (Real.besselJ 0) (k * t))
      (k ^ 2 * deriv (deriv (Real.besselJ 0)) (k * r)) r :=
    (((hJ_diff2 (k * r)).hasDerivAt.comp r
      (by simpa using (hasDerivAt_id r).const_mul k)).const_mul k).congr_deriv (by ring)
  have hode : (k * r) ^ 2 * deriv (deriv (Real.besselJ 0)) (k * r) +
      (k * r) * deriv (Real.besselJ 0) (k * r) + (k * r) ^ 2 * Real.besselJ 0 (k * r) = 0 := by
    simpa using Real.sq_mul_deriv_deriv_besselJ_int_add 0 (k * r)
  exact radial_ode_pos_scale hk hr (congrFun hd1_eq r) (by rw [hd1_eq, hJ_d2.deriv]) hode

private lemma radial_ode_besselY_zero {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    deriv (deriv (fun t : ℝ ↦ Real.besselY 0 (k * t))) r +
        r⁻¹ * deriv (fun t : ℝ ↦ Real.besselY 0 (k * t)) r =
      -(k ^ 2) * Real.besselY 0 (k * r) := by
  have hkr : 0 < k * r := mul_pos hk hr
  have hd1_ev : deriv (fun s : ℝ ↦ Real.besselY 0 (k * s)) =ᶠ[𝓝 r]
      fun t : ℝ ↦ k * deriv (Real.besselY 0) (k * t) := by
    filter_upwards [Ioi_mem_nhds hr] with t (ht : 0 < t)
    have hkt : 0 < k * t := mul_pos hk ht
    have hd : HasDerivAt (fun s : ℝ ↦ Real.besselY 0 (k * s))
        (-Real.besselY 1 (k * t) * k) t :=
      (Real.hasDerivAt_besselY0 hkt).comp t (by simpa using (hasDerivAt_id t).const_mul k)
    rw [hd.deriv, (Real.hasDerivAt_besselY0 hkt).deriv]
    ring
  have hd_at : DifferentiableAt ℝ (deriv (Real.besselY 0)) (k * r) := by
    have hev : deriv (Real.besselY 0) =ᶠ[𝓝 (k * r)] fun z : ℝ ↦ -Real.besselY 1 z := by
      filter_upwards [Ioi_mem_nhds hkr] with z hz
      exact (Real.hasDerivAt_besselY0 hz).deriv
    exact ((Real.hasDerivAt_besselY1 hkr).neg.congr_of_eventuallyEq hev).differentiableAt
  have hY_d2 : HasDerivAt (fun t : ℝ ↦ k * deriv (Real.besselY 0) (k * t))
      (k ^ 2 * deriv (deriv (Real.besselY 0)) (k * r)) r :=
    ((hd_at.hasDerivAt.comp r
      (by simpa using (hasDerivAt_id r).const_mul k)).const_mul k).congr_deriv (by ring)
  exact radial_ode_pos_scale hk hr hd1_ev.eq_of_nhds
    (hY_d2.congr_of_eventuallyEq hd1_ev).deriv (Real.sq_mul_deriv_deriv_besselY0_add hkr)

private lemma differentiableAt_deriv_besselJ_zero_mul {k r : ℝ} :
    DifferentiableAt ℝ (deriv (fun t : ℝ ↦ Real.besselJ 0 (k * t))) r := by
  have hfun : deriv (fun t : ℝ ↦ Real.besselJ 0 (k * t)) =
      fun t : ℝ ↦ -k * Real.besselJ 1 (k * t) := by
    ext t
    have hd0 : HasDerivAt (Real.besselJ 0) (-Real.besselJ 1 (k * t)) (k * t) := by
      have h : HasDerivAt (Real.besselJ 0)
          ((Real.besselJ ((0 : ℝ) - 1) (k * t) - Real.besselJ ((0 : ℝ) + 1) (k * t)) / 2)
          (k * t) := by
        simpa using Real.hasDerivAt_besselJ_int 0 (k * t)
      have hm1 : Real.besselJ (-1 : ℝ) (k * t) = -Real.besselJ 1 (k * t) := by
        simpa using Real.besselJ_neg_int 1 (k * t)
      refine h.congr_deriv ?_
      norm_num [hm1]
      ring
    have hd := hd0.comp t (by simpa using (hasDerivAt_id t).const_mul k)
    change HasDerivAt (fun s : ℝ ↦ Real.besselJ 0 (k * s)) (-Real.besselJ 1 (k * t) * k) t at hd
    rw [hd.deriv]
    ring
  rw [hfun]
  have hJ1 : ContDiff ℝ ∞ (Real.besselJ 1) := by simpa using Real.contDiff_besselJ_int 1
  exact ((hJ1.differentiable (by simp) (k * r)).hasDerivAt.comp r
    (by simpa using (hasDerivAt_id r).const_mul k)).const_mul (-k) |>.differentiableAt

private lemma differentiableAt_deriv_besselY_zero_mul {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    DifferentiableAt ℝ (deriv (fun t : ℝ ↦ Real.besselY 0 (k * t))) r := by
  have hev : deriv (fun t : ℝ ↦ Real.besselY 0 (k * t)) =ᶠ[𝓝 r]
      fun t : ℝ ↦ -(k * Real.besselY 1 (k * t)) := by
    filter_upwards [Ioi_mem_nhds hr] with t (ht : 0 < t)
    have hd : HasDerivAt (fun s : ℝ ↦ Real.besselY 0 (k * s))
        (-Real.besselY 1 (k * t) * k) t :=
      (Real.hasDerivAt_besselY0 (mul_pos hk ht)).comp t
        (by simpa using (hasDerivAt_id t).const_mul k)
    rw [hd.deriv]
    ring
  have hd1 := (((Real.hasDerivAt_besselY1 (mul_pos hk hr)).comp r
    (by simpa using (hasDerivAt_id r).const_mul k)).const_mul k).neg
  exact (hd1.congr_of_eventuallyEq hev).differentiableAt

private lemma radial_ode_paperRadialNum {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    deriv (deriv (paperRadialNum k)) r + r⁻¹ * deriv (paperRadialNum k) r =
      -(k ^ 2) * paperRadialNum k r := by
  have hJ0 : ContDiff ℝ ∞ (Real.besselJ 0) := by simpa using Real.contDiff_besselJ_int 0
  set cJ : ℝ := Real.besselY 0 k
  set cY : ℝ := Real.besselJ 0 k
  have heq : paperRadialNum k =
      fun t : ℝ ↦ cJ * Real.besselJ 0 (k * t) - cY * Real.besselY 0 (k * t) := rfl
  have hd_ev : deriv (paperRadialNum k) =ᶠ[𝓝 r]
      fun t : ℝ ↦ cJ * deriv (fun s ↦ Real.besselJ 0 (k * s)) t -
        cY * deriv (fun s ↦ Real.besselY 0 (k * s)) t := by
    filter_upwards [Ioi_mem_nhds hr] with t (ht : 0 < t)
    have htJ : DifferentiableAt ℝ (fun s ↦ Real.besselJ 0 (k * s)) t :=
      ((hJ0.of_le (by norm_cast)).comp
        (contDiff_const.mul contDiff_id)).differentiable (by simp) t
    have htY : DifferentiableAt ℝ (fun s ↦ Real.besselY 0 (k * s)) t :=
      ((((Real.contDiffOn_besselY_Ioi 0).of_le (by norm_cast)).contDiffAt
        (isOpen_Ioi.mem_nhds (mul_pos hk ht))).comp t
          (contDiff_const.mul contDiff_id).contDiffAt).differentiableAt (by simp)
    rw [heq]
    have hd := ((htJ.hasDerivAt.const_mul cJ).sub (htY.hasDerivAt.const_mul cY)).deriv
    change deriv (fun y ↦ cJ * Real.besselJ 0 (k * y) - cY * Real.besselY 0 (k * y)) t = _ at hd
    rw [hd, htJ.hasDerivAt.deriv, htY.hasDerivAt.deriv]
  have hd2 := (((differentiableAt_deriv_besselJ_zero_mul (k := k) (r := r)).hasDerivAt.const_mul
      cJ).sub
    ((differentiableAt_deriv_besselY_zero_mul hk hr).hasDerivAt.const_mul
      cY)).congr_of_eventuallyEq hd_ev
  rw [hd2.deriv, hd_ev.eq_of_nhds, heq]
  linear_combination cJ * radial_ode_besselJ_zero hk hr - cY * radial_ode_besselY_zero hk hr

/-- The paper's `J₀, Y₀` inner ansatz `paperInnerAnsatz a k` satisfies `-Δ u = +k² u` instead of
`-Δ u = -k² u` on the inner annulus `twoDimInnerAnnulus a`. -/
theorem laplacian_paperInner_wrong_sign {k : ℝ} (hk : 0 < k) :
    ∃ a > 0, ∃ x ∈ twoDimInnerAnnulus a,
      paperG2 k a ≠ 0 ∧ paperInnerAnsatz a k x ≠ 0 ∧
        -(Δ (paperInnerAnsatz a k) x) = k ^ 2 * paperInnerAnsatz a k x ∧
        -(Δ (paperInnerAnsatz a k) x) ≠ -(k ^ 2) * paperInnerAnsatz a k x := by
  obtain ⟨δ, hδ, hneg⟩ := exists_pos_paperG2_neg hk
  let a : ℝ := δ / 2
  have ha : 0 < a := half_pos hδ
  have hG2_neg : paperG2 k a < 0 := hneg a ⟨ha, by dsimp [a]; linarith⟩
  have hG2_ne : paperG2 k a ≠ 0 := hG2_neg.ne
  let r : ℝ := 1 + a / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have hnum_neg : paperRadialNum k r < 0 := by
    have hmem : a / 2 ∈ Set.Ioo 0 δ := ⟨half_pos ha, by dsimp [a]; linarith⟩
    simpa [paperG2_apply, paperRadialNum, r] using hneg (a / 2) hmem
  let x : EuclideanSpace ℝ (Fin 2) := MagneticSchrodinger.polarPoint r 0
  have hnx : ‖x‖ = r := MagneticSchrodinger.norm_polarPoint hr_pos.le 0
  have hx_mem : x ∈ twoDimInnerAnnulus a := by
    rw [mem_twoDimInnerAnnulus_iff, hnx]
    dsimp [r]
    exact ⟨by linarith, by linarith⟩
  have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hnx]; exact hr_pos.ne')
  have hu_ne : paperInnerAnsatz a k x ≠ 0 := by
    rw [paperInnerAnsatz_apply, hnx]
    exact div_ne_zero hnum_neg.ne hG2_ne
  let F : ℝ → ℝ := fun t ↦ paperRadialNum k t / paperG2 k a
  have hF_eq : paperInnerAnsatz a k = fun y ↦ F ‖y‖ := by
    ext y
    rfl
  have hF_cd : ContDiffAt ℝ 2 F ‖x‖ := by
    rw [hnx]
    exact (contDiffAt_paperRadialNum hk hr_pos).div_const (paperG2 k a)
  have hF_d1 : deriv F r = deriv (paperRadialNum k) r / paperG2 k a := by
    dsimp [F]
    rw [show (fun t ↦ paperRadialNum k t / paperG2 k a) =
        fun t ↦ (paperG2 k a)⁻¹ * paperRadialNum k t by ext t; rw [div_eq_inv_mul]]
    rw [deriv_const_mul _ ((contDiffAt_paperRadialNum hk hr_pos).differentiableAt (by simp)),
      div_eq_inv_mul]
  have hF_d2 : deriv (deriv F) r = deriv (deriv (paperRadialNum k)) r / paperG2 k a := by
    have hfun : deriv F = fun t ↦ (paperG2 k a)⁻¹ * deriv (paperRadialNum k) t := by
      ext t
      dsimp [F]
      rw [show (fun s ↦ paperRadialNum k s / paperG2 k a) =
          fun s ↦ (paperG2 k a)⁻¹ * paperRadialNum k s by ext s; rw [div_eq_inv_mul],
        deriv_const_mul_field]
    have hcd_on : ContDiffOn ℝ 2 (paperRadialNum k) (Set.Ioi 0) := fun t (ht : 0 < t) ↦
      (contDiffAt_paperRadialNum hk ht).contDiffWithinAt
    have hd_cd : ContDiffOn ℝ 1 (deriv (paperRadialNum k)) (Set.Ioi 0) :=
      hcd_on.deriv_of_isOpen isOpen_Ioi (by norm_num)
    have hd_num : DifferentiableAt ℝ (deriv (paperRadialNum k)) r :=
      (hd_cd.contDiffAt (isOpen_Ioi.mem_nhds hr_pos)).differentiableAt (by simp)
    rw [hfun, deriv_const_mul _ hd_num, div_eq_inv_mul]
  have hlap : -(Δ (paperInnerAnsatz a k) x) = k ^ 2 * paperInnerAnsatz a k x := by
    have hlap_eq : Δ (paperInnerAnsatz a k) x =
        Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ F ‖y‖) x :=
      congrFun (congrArg Δ hF_eq) x
    rw [hlap_eq, laplacian_comp_norm_euclid hx_ne hF_cd, hnx, hF_d1, hF_d2]
    have hode := radial_ode_paperRadialNum hk hr_pos
    rw [paperInnerAnsatz_apply, hnx]
    change -(deriv (deriv (paperRadialNum k)) r / paperG2 k a +
        r⁻¹ * (deriv (paperRadialNum k) r / paperG2 k a)) =
      k ^ 2 * (paperRadialNum k r / paperG2 k a)
    have hode' : r * deriv (deriv (paperRadialNum k)) r + deriv (paperRadialNum k) r =
        -(r * k ^ 2 * paperRadialNum k r) := by
      field_simp [hr_pos.ne'] at hode
      linarith
    field_simp [hG2_ne, hr_pos.ne']
    linarith
  refine ⟨a, ha, x, hx_mem, hG2_ne, hu_ne, hlap, ?_⟩
  rw [hlap]
  intro heq
  have hzero : 2 * k ^ 2 * paperInnerAnsatz a k x = 0 := by linarith
  have hk2 : 2 * k ^ 2 ≠ 0 := by positivity
  exact hu_ne ((mul_eq_zero.mp hzero).resolve_left hk2)

/-- For every `k > 0`, the quotient `paperG k a` diverges to `+∞` as `a → 0⁺`. -/
theorem tendsto_paperG_nhdsGT_zero_atTop {k : ℝ} (hk : 0 < k) :
    Tendsto (paperG k) (𝓝[>] 0) atTop := by
  have hG1_0 : paperG1 k 0 = -2 / (Real.pi * k) := by
    rw [paperG1_apply, add_zero, mul_one]
    have hwr : Real.besselJ 0 k * Real.besselY 1 k - Real.besselJ 1 k * Real.besselY 0 k =
        -2 / (Real.pi * k) := by
      simpa using Real.besselJ_mul_besselY_sub 0 hk
    linarith
  have hJ1_cont0 : Continuous (Real.besselJ 1) := by simpa using Real.continuous_besselJ_int 1
  have hJ1_cont : Continuous (fun a : ℝ ↦ Real.besselJ 1 (k * (1 + a))) :=
    hJ1_cont0.comp (continuous_const.mul (continuous_const.add continuous_id))
  have hY1_contAt : ContinuousAt (fun a : ℝ ↦ Real.besselY 1 (k * (1 + a))) 0 := by
    have hY1_at : ContinuousAt (Real.besselY 1) (k * (1 + 0)) :=
      (Real.contDiffOn_besselY_Ioi 1).continuousOn.continuousAt
        (isOpen_Ioi.mem_nhds (by simpa using hk))
    have hlin : Continuous (fun a : ℝ ↦ k * (1 + a)) :=
      continuous_const.mul (continuous_const.add continuous_id)
    exact ContinuousAt.comp (f := fun a : ℝ ↦ k * (1 + a)) hY1_at hlin.continuousAt
  have hG1_contAt : ContinuousAt (paperG1 k) 0 := by
    have heq : paperG1 k = fun a ↦
        -Real.besselY 0 k * Real.besselJ 1 (k * (1 + a)) +
          Real.besselJ 0 k * Real.besselY 1 (k * (1 + a)) :=
      funext fun a ↦ paperG1_apply k a
    rw [heq]
    exact (continuousAt_const.mul hJ1_cont.continuousAt).add (continuousAt_const.mul hY1_contAt)
  have hG1_neg : Tendsto (fun a ↦ -paperG1 k a) (𝓝[>] 0) (𝓝 (2 / (Real.pi * k))) := by
    have hlim : Tendsto (fun a ↦ -paperG1 k a) (𝓝[>] 0) (𝓝 (-paperG1 k 0)) :=
      hG1_contAt.neg.tendsto.mono_left nhdsWithin_le_nhds
    have hval : -paperG1 k 0 = 2 / (Real.pi * k) := by
      rw [hG1_0]
      ring
    rwa [hval] at hlim
  have hG2_0 : paperG2 k 0 = 0 := by
    rw [paperG2_apply, add_zero, mul_one]
    ring
  have hG2_tend0 : Tendsto (fun a ↦ -paperG2 k a) (𝓝[>] 0) (𝓝 0) := by
    have hc : Tendsto (fun a ↦ -paperG2 k a) (𝓝[>] 0) (𝓝 (-paperG2 k 0)) :=
      (hasDerivAt_paperG2_zero hk).continuousAt.neg.tendsto.mono_left nhdsWithin_le_nhds
    rwa [hG2_0, neg_zero] at hc
  obtain ⟨δ, hδ, hneg⟩ := exists_pos_paperG2_neg hk
  have hG2_ev_pos : ∀ᶠ a in 𝓝[>] 0, -paperG2 k a ∈ Set.Ioi (0 : ℝ) := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with a ha
    exact neg_pos.mpr (hneg a ha)
  have hG2_within : Tendsto (fun a ↦ -paperG2 k a) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hG2_tend0 hG2_ev_pos
  have hinv : Tendsto (fun a ↦ (-paperG2 k a)⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp hG2_within
  have hpos : 0 < 2 / (Real.pi * k) := div_pos (by norm_num) (mul_pos Real.pi_pos hk)
  have hprod := hG1_neg.pos_mul_atTop hpos hinv
  exact hprod.congr fun a ↦ by
    rw [paperG_apply, div_eq_mul_inv, inv_neg, mul_neg, neg_mul, neg_neg]

/-- For every `k > 0`, there exists `a > 0` with `paperG2 k a ≠ 0`, `1 < paperG k a`, and
`paperG k a ≠ -1`, disproving the paper's claim `g(k, a) = -1` for all `a`. -/
theorem paperG_ne_neg_one {k : ℝ} (hk : 0 < k) :
    ∃ a > 0, paperG2 k a ≠ 0 ∧ 1 < paperG k a ∧ paperG k a ≠ -1 := by
  obtain ⟨δ, hδ, hneg⟩ := exists_pos_paperG2_neg hk
  have h1 : ∀ᶠ a in 𝓝[>] 0, 1 < paperG k a :=
    (tendsto_paperG_nhdsGT_zero_atTop hk).eventually (eventually_gt_atTop 1)
  obtain ⟨a, ⟨ha_pos, ha_mem⟩, ha_gt⟩ :=
    ((eventually_mem_nhdsWithin.and (Ioo_mem_nhdsGT hδ)).and h1).exists
  have ha_ne : paperG2 k a ≠ 0 := (hneg a ha_mem).ne
  exact ⟨a, ha_pos, ha_ne, ha_gt, by linarith⟩

/-- The reduced coupling curve `paperReducedCoupling a k` is strictly positive and strictly below
`1 / (2 * (1 + a))` and `1 / 2` for all `a > 0` and `k > 0`. -/
theorem paperReducedCoupling_lt_half {a k : ℝ} (ha : 0 < a) (hk : 0 < k) :
    0 < paperReducedCoupling a k ∧
      paperReducedCoupling a k < 1 / (2 * (1 + a)) ∧
      paperReducedCoupling a k < 1 / 2 := by
  obtain ⟨hlb, hub⟩ := paperReducedCoupling_bounds ha hk (le_refl (1 / 4 : ℝ)) rfl
  have hlb_pos : 0 < 1 / (2 * ((1 + a) + (1 / 4 : ℝ) / k)) := by positivity
  have hub' : paperReducedCoupling a k < 1 / (2 * (1 + a)) := by
    simpa using hub
  have hhalf : 1 / (2 * (1 + a)) < 1 / 2 :=
    one_div_lt_one_div_of_lt two_pos (by linarith)
  exact ⟨hlb_pos.trans hlb, hub', hub'.trans hhalf⟩

/-- For every `a > 0`, `paperReducedCoupling a k → 0` as `k → 0⁺`. -/
theorem tendsto_paperReducedCoupling_nhdsGT_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (paperReducedCoupling a) (𝓝[>] 0) (𝓝 0) := by
  have ha1 : 0 < 1 + a := by linarith
  have hmul_tend : Tendsto (fun k : ℝ ↦ k * (1 + a)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous (fun k : ℝ ↦ k * (1 + a)) := continuous_id.mul continuous_const
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [eventually_mem_nhdsWithin] with k (hk : 0 < k)
      exact mul_pos hk ha1
  have hK1_lim : Tendsto (fun x : ℝ ↦ x * Real.besselK 1 x) (𝓝[>] 0) (𝓝 1) := by
    have h := Real.tendsto_rpow_mul_besselK_nhdsGT_zero (ν := 1) one_pos
    have hconst : (2 : ℝ) ^ ((1 : ℝ) - 1) * Real.Gamma 1 = 1 := by simp
    rw [hconst] at h
    refine h.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with x (hx : 0 < x)
    rw [Real.rpow_one]
  have hK1_comp : Tendsto (fun k : ℝ ↦ (k * (1 + a)) * Real.besselK 1 (k * (1 + a)))
      (𝓝[>] 0) (𝓝 1) :=
    hK1_lim.comp hmul_tend
  have hK0_inv : Tendsto (fun k : ℝ ↦ (Real.besselK 0 (k * (1 + a)))⁻¹)
      (𝓝[>] 0) (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp Real.tendsto_besselK_zero_nhdsGT_zero_atTop).comp hmul_tend
  have hterm1 : Tendsto (fun k : ℝ ↦ -k) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_neg (G := ℝ)).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hterm2 : Tendsto (fun k : ℝ ↦
      (1 + a)⁻¹ * ((k * (1 + a)) * Real.besselK 1 (k * (1 + a))) *
        (Real.besselK 0 (k * (1 + a)))⁻¹) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_const_nhds.mul hK1_comp).mul hK0_inv)
  have hsum : Tendsto (fun k : ℝ ↦ -k +
      (1 + a)⁻¹ * ((k * (1 + a)) * Real.besselK 1 (k * (1 + a))) *
        (Real.besselK 0 (k * (1 + a)))⁻¹) (𝓝[>] 0) (𝓝 0) := by
    simpa using hterm1.add hterm2
  refine hsum.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with k (_ : 0 < k)
  rw [paperReducedCoupling_apply, div_eq_mul_inv]
  field_simp [ha1.ne']

/-- The critical coupling obtained from the paper's reduced equation `paperReducedCoupling a k = β`
is `0`, contradicting `β_{cr} > 0` in Theorem `thm2`. -/
theorem betaCritical_paperReducedCoupling_eq_zero {a : ℝ} (ha : 0 < a) :
    betaCritical (fun β ↦ ∃ k > 0, paperReducedCoupling a k = β) = 0 := by
  rw [betaCritical_def]
  let S : Set ℝ := {β : ℝ | 0 ≤ β ∧ ∃ k > 0, paperReducedCoupling a k = β}
  have hS_ne : S.Nonempty :=
    ⟨paperReducedCoupling a 1, (paperReducedCoupling_lt_half ha one_pos).1.le,
      1, one_pos, rfl⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ hβ ↦ hβ.1⟩
  refine le_antisymm ?_ (le_csInf hS_ne fun _ hβ ↦ hβ.1)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hev := (tendsto_paperReducedCoupling_nhdsGT_zero ha).eventually (Iio_mem_nhds hε)
  obtain ⟨k, hk, hk_lt⟩ := (eventually_mem_nhdsWithin.and hev).exists
  have hβ_mem : paperReducedCoupling a k ∈ S :=
    ⟨(paperReducedCoupling_lt_half ha hk).1.le, k, hk, rfl⟩
  have hle := csInf_le hS_bdd hβ_mem
  linarith

/-! ### Section 2 Minor Case-1 Errata Disproofs -/

/-- Disproof of the non-strict inequality `1 / a ≤ β` in Section 2: at `β = 1 / a`,
no negative Dirichlet eigenvalue exists. -/
theorem not_hasDirichletNegEigen_one_div {a : ℝ} (ha : 0 < a) :
    ¬ hasDirichletNegEigen a (1 / a) :=
  (hasDirichletNegEigen_iff_gt ha).not.mpr (lt_irrefl _)

private lemma coth_one_lt_two : Real.coth 1 < 2 := by
  have h2_exp : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have h3_exp2 : 3 < Real.exp 1 ^ 2 := by nlinarith
  have hsh_pos : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr one_pos
  have hch_lt : Real.cosh 1 < 2 * Real.sinh 1 := by
    rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg, ← sub_pos]
    have heq : 2 * ((Real.exp 1 - (Real.exp 1)⁻¹) / 2) - (Real.exp 1 + (Real.exp 1)⁻¹) / 2 =
        (Real.exp 1 ^ 2 - 3) / (2 * Real.exp 1) := by
      field_simp [hexp_pos.ne']
      ring
    rw [heq]
    have hnum : 0 < Real.exp 1 ^ 2 - 3 := by linarith
    positivity
  rw [Real.coth_def, div_lt_iff₀ hsh_pos]
  exact hch_lt

private lemma eqOn_deriv_deriv_of_isOpen {U : Set ℝ} (hU : IsOpen U) {f g : ℝ → ℝ}
    (hfg : Set.EqOn f g U) {x : ℝ} (hx : x ∈ U) :
    deriv (deriv f) x = deriv (deriv g) x := by
  have hd : Set.EqOn (deriv f) (deriv g) U := fun _ hy ↦
    (hfg.eventuallyEq_of_mem (hU.mem_nhds hy)).deriv_eq
  exact (hd.eventuallyEq_of_mem (hU.mem_nhds hx)).deriv_eq

/-- At `a = 2` and `k = 1 / 2 < 1`, `robinProfile1D 2 (1 / 2)` is a genuine 1D Robin eigenfunction
with eigenvalue `-(1 / 2) ^ 2` and coupling `robinCoupling1D 2 (1 / 2)`. -/
theorem isHalfLineRobinEigen_two_half :
    IsHalfLineRobinEigen 2 (robinCoupling1D 2 (1 / 2)) (-((1 / 2) ^ 2))
      (robinProfile1D 2 (1 / 2)) := by
  have hcoth1 : 1 < Real.coth 1 := Real.one_lt_coth_of_pos one_pos
  have hcoth2 : Real.coth 1 < 2 := coth_one_lt_two
  have hden_coth : (1 / 2 : ℝ) * Real.coth 1 - 1 ≠ 0 := by linarith
  have hsh_pos : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr one_pos
  have hch_lt : Real.cosh 1 < 2 * Real.sinh 1 := by
    rw [Real.coth_def, div_lt_iff₀ hsh_pos] at hcoth2
    exact hcoth2
  let k : ℝ := 1 / 2
  let D : ℝ := k * Real.cosh 1 - Real.sinh 1
  have hD_neg : D < 0 := by
    dsimp [D, k]
    linarith
  have hD_ne : D ≠ 0 := hD_neg.ne
  let f₁ : ℝ → ℝ := fun x ↦ (k * Real.cosh (k * x) - Real.sinh (k * x)) / D
  let f₂ : ℝ → ℝ := fun x ↦ Real.exp (k * (2 - x))
  have hy_eq : ∀ x : ℝ, robinProfile1D 2 (1 / 2) x = if x ≤ 2 then f₁ x else f₂ x := by
    intro x
    rw [robinProfile1D_apply]
    simp only [f₁, f₂, D, k]
    rw [show (1 / 2 : ℝ) * 2 = 1 by norm_num]
  have hf₁_cont : Continuous f₁ :=
    ((continuous_const.mul (Real.continuous_cosh.comp (continuous_const.mul continuous_id))).sub
      (Real.continuous_sinh.comp (continuous_const.mul continuous_id))).div_const D
  have hf₂_cont : Continuous f₂ :=
    (continuous_const.mul (continuous_const.sub continuous_id)).rexp
  have hf₁_2 : f₁ 2 = 1 := by
    dsimp [f₁, D, k]
    rw [show (1 / 2 : ℝ) * 2 = 1 by norm_num, div_self hD_ne]
  have hf₂_2 : f₂ 2 = 1 := by
    dsimp [f₂]
    simp
  have hf₁₂_2 : f₁ 2 = f₂ 2 := hf₁_2.trans hf₂_2.symm
  have hy_cont : Continuous (robinProfile1D 2 (1 / 2)) := by
    have hy_fun : robinProfile1D 2 (1 / 2) = fun x ↦ if x ≤ 2 then f₁ x else f₂ x :=
      funext hy_eq
    rw [hy_fun]
    exact continuous_if_le continuous_id continuous_const hf₁_cont.continuousOn
      hf₂_cont.continuousOn fun _ h ↦ by rw [h, hf₁₂_2]
  have hy_lp : MemLp (robinProfile1D 2 (1 / 2)) 2 (volume.restrict (Set.Ici 0)) := by
    have hmeas : AEStronglyMeasurable (robinProfile1D 2 (1 / 2)) (volume.restrict (Set.Ici 0)) :=
      hy_cont.continuousOn.aestronglyMeasurable measurableSet_Ici
    rw [memLp_two_iff_integrable_sq hmeas]
    have h_icc : IntegrableOn (fun x ↦ robinProfile1D 2 (1 / 2) x ^ 2) (Set.Icc 0 2) :=
      ((hy_cont.continuousOn.mono Set.Icc_subset_Ici_self).pow 2).integrableOn_Icc
    have h_exp : IntegrableOn (fun x ↦ Real.exp 2 * Real.exp (-1 * x)) (Set.Ioi 2) :=
      (exp_neg_integrableOn_Ioi 2 one_pos).const_mul _
    have h_ioi : IntegrableOn (fun x ↦ robinProfile1D 2 (1 / 2) x ^ 2) (Set.Ioi 2) := by
      refine h_exp.congr_fun (fun x (hx : 2 < x) ↦ ?_) measurableSet_Ioi
      rw [hy_eq x, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hx)]
      dsimp [f₂, k]
      rw [sq, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have hunion : Set.Ici (0 : ℝ) = Set.Icc 0 2 ∪ Set.Ioi 2 := by
      ext x
      simp only [Set.mem_Ici, Set.mem_union, Set.mem_Icc, Set.mem_Ioi]
      constructor
      · intro hx
        rcases le_or_gt x 2 with hle | hgt
        · exact Or.inl ⟨hx, hle⟩
        · exact Or.inr hgt
      · rintro (⟨hx, _⟩ | hgt)
        · exact hx
        · linarith
    change Integrable (fun x ↦ robinProfile1D 2 (1 / 2) x ^ 2) (volume.restrict (Set.Ici 0))
    rw [hunion]
    exact h_icc.union h_ioi
  have hf₁_cd : ContDiff ℝ 2 f₁ :=
    ((contDiff_const.mul (Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id))).sub
      (Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id))).div_const D
  have hf₂_cd : ContDiff ℝ 2 f₂ :=
    Real.contDiff_exp.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))
  have hf₁_d1 : ∀ t : ℝ, HasDerivAt f₁
      ((k ^ 2 * Real.sinh (k * t) - k * Real.cosh (k * t)) / D) t := fun t ↦ by
    dsimp [f₁]
    have hch := (((hasDerivAt_id' t).const_mul k).cosh).const_mul k
    have hsh := ((hasDerivAt_id' t).const_mul k).sinh
    convert (hch.sub hsh).div_const D using 1
    ring
  have hf₁_dd : ∀ x : ℝ, -deriv (deriv f₁) x = -(k ^ 2) * f₁ x := fun x ↦ by
    have hfun : deriv f₁ = fun t ↦ (k ^ 2 * Real.sinh (k * t) - k * Real.cosh (k * t)) / D :=
      funext fun t ↦ (hf₁_d1 t).deriv
    have hsh := (((hasDerivAt_id' x).const_mul k).sinh).const_mul (k ^ 2)
    have hch := (((hasDerivAt_id' x).const_mul k).cosh).const_mul k
    have hd2 : HasDerivAt (fun t ↦ (k ^ 2 * Real.sinh (k * t) - k * Real.cosh (k * t)) / D)
        ((k ^ 2 * (k * Real.cosh (k * x)) - k * (k * Real.sinh (k * x))) / D) x := by
      convert (hsh.sub hch).div_const D using 1
      ring
    rw [hfun, hd2.deriv]
    dsimp [f₁]
    ring
  have hf₂_d1 : ∀ t : ℝ, HasDerivAt f₂ (-k * Real.exp (k * (2 - t))) t := fun t ↦ by
    dsimp [f₂]
    have hd_lin : HasDerivAt (fun s : ℝ ↦ k * (2 - s)) (-k) t := by
      simpa using (((hasDerivAt_const t 2).sub (hasDerivAt_id t)).const_mul k)
    convert hd_lin.exp using 1
    ring
  have hf₂_dd : ∀ x : ℝ, -deriv (deriv f₂) x = -(k ^ 2) * f₂ x := fun x ↦ by
    have hfun : deriv f₂ = fun t ↦ -k * Real.exp (k * (2 - t)) := funext fun t ↦ (hf₂_d1 t).deriv
    have hd_lin : HasDerivAt (fun s : ℝ ↦ k * (2 - s)) (-k) x := by
      simpa using (((hasDerivAt_const x 2).sub (hasDerivAt_id x)).const_mul k)
    have hd2 : HasDerivAt (fun t ↦ -k * Real.exp (k * (2 - t)))
        (-k * (-k * Real.exp (k * (2 - x)))) x := by
      convert (hd_lin.exp).const_mul (-k) using 1
      ring
    rw [hfun, hd2.deriv]
    dsimp [f₂]
    ring
  have hy_eq1 : Set.EqOn (robinProfile1D 2 (1 / 2)) f₁ (Set.Ioo 0 2) := fun x hx ↦ by
    rw [hy_eq x, ite_eq_left_iff.mpr fun h ↦ absurd hx.2.le h]
  have hy_eq2 : Set.EqOn (robinProfile1D 2 (1 / 2)) f₂ (Set.Ioi 2) := fun x hx ↦ by
    rw [hy_eq x, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hx)]
  have hy_2 : robinProfile1D 2 (1 / 2) 2 = 1 := by
    rw [hy_eq 2, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, hf₁_2]
  let dL_val : ℝ := (k ^ 2 * Real.sinh 1 - k * Real.cosh 1) / D
  have hdL : HasDerivWithinAt (robinProfile1D 2 (1 / 2)) dL_val (Set.Icc 0 2) 2 := by
    have hda : HasDerivAt f₁ dL_val 2 := by
      simpa [dL_val, k] using hf₁_d1 2
    exact hda.hasDerivWithinAt.congr
      (fun x hx ↦ by rw [hy_eq x, ite_eq_left_iff.mpr fun h ↦ absurd hx.2 h])
      (by rw [hy_2, hf₁_2])
  have hdR : HasDerivWithinAt (robinProfile1D 2 (1 / 2)) (-k) (Set.Ici 2) 2 := by
    have hda : HasDerivAt f₂ (-k) 2 := by simpa [f₂] using hf₂_d1 2
    refine hda.hasDerivWithinAt.congr (fun x hx ↦ ?_) (by rw [hy_2, hf₂_2])
    rw [hy_eq x]
    rcases eq_or_lt_of_le (mem_Ici.mp hx) with rfl | hgt
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, hf₁₂_2]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt hgt)]
  have hjump : -(-k - dL_val) - robinCoupling1D 2 (1 / 2) * robinProfile1D 2 (1 / 2) 2 = 0 := by
    rw [hy_2, mul_one, robinCoupling1D_apply, show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.coth_def]
    dsimp [dL_val, D, k]
    field_simp [hD_ne, hsh_pos.ne', hden_coth]
    ring
  have hd0 : HasDerivWithinAt (robinProfile1D 2 (1 / 2)) (-k / D) (Set.Ici 0) 0 := by
    have hf1_0 : HasDerivAt f₁ (-k / D) 0 := by simpa [k] using hf₁_d1 0
    have hev : robinProfile1D 2 (1 / 2) =ᶠ[𝓝[Set.Ici 0] 0] f₁ := by
      filter_upwards [Ico_mem_nhdsGE (by norm_num : (0 : ℝ) < 2)] with x hx
      rw [hy_eq x, ite_eq_left_iff.mpr fun h ↦ absurd hx.2.le h]
    exact hf1_0.hasDerivWithinAt.congr_of_eventuallyEq hev
      (by rw [hy_eq 0, ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num : (0 : ℝ) ≤ 2) h])
  have hy0 : robinProfile1D 2 (1 / 2) 0 = k / D := by
    rw [hy_eq 0, ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num : (0 : ℝ) ≤ 2) h]
    dsimp [f₁, k]
    simp
  rw [isHalfLineRobinEigen_iff, isHalfLineDeltaEq_iff]
  refine ⟨⟨hy_cont.continuousOn, hy_lp, ⟨2, by norm_num, by rw [hy_2]; exact one_ne_zero⟩,
    hf₁_cd.contDiffOn.congr hy_eq1, hf₂_cd.contDiffOn.congr hy_eq2, ?_, ?_,
    dL_val, -k, hdL, hdR, hjump⟩, -k / D, hd0, ?_⟩
  · intro x hx
    rw [eqOn_deriv_deriv_of_isOpen isOpen_Ioo hy_eq1 hx, hf₁_dd x, hy_eq1 hx]
  · intro x hx
    rw [eqOn_deriv_deriv_of_isOpen isOpen_Ioi hy_eq2 hx, hf₂_dd x, hy_eq2 hx]
  · rw [hy0]
    ring

/-- At `a = 2` and `k = 1 / 2 < 1`, the Robin coupling `β = robinCoupling1D 2 (1 / 2)` satisfies
`1 < β`, so `1 / 2 < β / 2` and `-β² / 4 < -(1 / 2)²`, disproving the paper's general claim
`β / 2 ≤ k` in Section 2. -/
theorem robin_half_coupling_gt_of_lt_one :
    0 < robinCoupling1D 2 (1 / 2) ∧
      (1 / 2 : ℝ) < robinCoupling1D 2 (1 / 2) / 2 ∧
      ¬ (robinCoupling1D 2 (1 / 2) / 2 ≤ 1 / 2) ∧
      -(robinCoupling1D 2 (1 / 2) ^ 2) / 4 < -((1 / 2 : ℝ) ^ 2) := by
  have hc1 : 1 < Real.coth 1 := Real.one_lt_coth_of_pos one_pos
  have hc2 : Real.coth 1 < 2 := coth_one_lt_two
  have h2c : 0 < 2 - Real.coth 1 := by linarith
  have hden' : (1 / 2 : ℝ) * Real.coth 1 - 1 = -(2 - Real.coth 1) / 2 := by ring
  have hβ_eq : robinCoupling1D 2 (1 / 2) =
      (1 / 2 : ℝ) * ((Real.coth 1 + 1) / (2 - Real.coth 1)) := by
    rw [robinCoupling1D_apply, show (1 / 2 : ℝ) * 2 = 1 by norm_num, hden']
    field_simp [h2c.ne']
    ring
  have hquot : 2 < (Real.coth 1 + 1) / (2 - Real.coth 1) := by
    rw [lt_div_iff₀ h2c]
    linarith
  have hβ_gt1 : 1 < robinCoupling1D 2 (1 / 2) := by
    rw [hβ_eq]
    linarith
  have hβ_pos : 0 < robinCoupling1D 2 (1 / 2) := zero_lt_one.trans hβ_gt1
  have hhalf : (1 / 2 : ℝ) < robinCoupling1D 2 (1 / 2) / 2 := by linarith
  have hsq : 1 < robinCoupling1D 2 (1 / 2) ^ 2 := by nlinarith
  refine ⟨hβ_pos, hhalf, not_le_of_gt hhalf, by linarith⟩

end Papers.arxiv_2003_03475
