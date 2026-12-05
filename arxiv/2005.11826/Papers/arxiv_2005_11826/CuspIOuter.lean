module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Xin Dong, "Boundary asymptotics of
   the relative Bergman kernel metric for curves", arXiv:2005.11826v3,
   https://arxiv.org/abs/2005.11826, DOI: https://doi.org/10.1007/s00526-022-02347-9. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.HyperellipticPeriod.RiemannBilinear
public import Papers.arxiv_2005_11826.Basic
public import Papers.arxiv_2005_11826.CuspIAsymp
public import Papers.arxiv_2005_11826.CuspIPeriods

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cusp I Outer-Column $A$- and $B$-Period Asymptotics

Proves the `O(‖s‖²)` (`O(‖λ‖)` for `s = cuspISqrt lam`) outer-column asymptotics for `cuspIA a s`
and `cuspIB a s` as `s → 0`, completing Lemmas 5.2, 5.3, 6.1, and 6.2 in Sections 5–6 of
Robert Xin Dong (`arXiv:2005.11826v3`), under standard Lean axioms.
-/

@[expose] public section

open Complex Filter Matrix MeasureTheory Metric Set Topology
open scoped Asymptotics BigOperators ComplexConjugate Interval Real

noncomputable section

namespace Papers.arxiv_2005_11826

/-! ### 1. Circle-integral homotopy invariance and outer-column $A$-period asymptotics -/

section OuterPeriodA

private lemma cpow_neg_half_eq_inv_outer (z : ℂ) :
    z ^ (-(1 / 2 : ℂ)) = (z ^ ((1 : ℂ) / 2))⁻¹ := by
  rw [show -(1 / 2 : ℂ) = -((1 : ℂ) / 2) by ring, Complex.cpow_neg]

private lemma intervalIntegrable_finset_sum_outer {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℂ} {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegral_finset_sum_outer {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℂ} {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    rw [intervalIntegral.integral_add (hf j (Finset.mem_insert_self j s))
      (intervalIntegrable_finset_sum_outer s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Parametric differentiation and continuity of `u ↦ ∫ t in a..b, g u t` on `[0, 1] × [a, b]`. -/
private lemma parametric_integral_deriv_compact {a b : ℝ} (hab : a ≤ b) {g g' : ℝ → ℝ → ℂ}
    (hg_c : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc a b))
    (hg'_c : ContinuousOn (fun p : ℝ × ℝ ↦ g' p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ Icc a b))
    (hd : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioc a b, HasDerivAt (fun v : ℝ ↦ g v t) (g' u t) u) :
    ContinuousOn (fun u : ℝ ↦ ∫ t in a..b, g u t) (Icc 0 1) ∧
    ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun v : ℝ ↦ ∫ t in a..b, g v t) (∫ t in a..b, g' u t) u := by
  obtain ⟨N₀, hN₀⟩ := ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
    hg_c).isBounded.subset_closedBall 0
  obtain ⟨M₀, hM₀⟩ := ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
    hg'_c).isBounded.subset_closedBall 0
  have hgs : ∀ u ∈ Icc (0 : ℝ) 1, ContinuousOn (g u) (Icc a b) := fun u hu ↦
    hg_c.comp (continuousOn_const.prodMk continuousOn_id) fun t ht ↦ ⟨hu, ht⟩
  have hg's : ∀ u ∈ Icc (0 : ℝ) 1, ContinuousOn (g' u) (Icc a b) := fun u hu ↦
    hg'_c.comp (continuousOn_const.prodMk continuousOn_id) fun t ht ↦ ⟨hu, ht⟩
  constructor
  · refine (MeasureTheory.continuousOn_of_dominated (bound := fun _ ↦ max N₀ 0)
      (fun u hu ↦ ((hgs u hu).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      (fun u hu ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact (mem_closedBall_zero_iff.mp (hN₀ ⟨(u, t), ⟨hu, Ioc_subset_Icc_self ht⟩, rfl⟩)).trans
          (le_max_left _ _))
      (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          exact fun u hu ↦ (hg_c.comp (continuousOn_id.prodMk continuousOn_const)
            fun v hv ↦ ⟨hv, Ioc_subset_Icc_self ht⟩) u hu)).congr
      fun u _ ↦ intervalIntegral.integral_of_le hab
  · intro u hu
    set r : ℝ := min u (1 - u)
    have hr : 0 < r := lt_min hu.1 (sub_pos.mpr hu.2)
    have hball_Ioo : Metric.ball u r ⊆ Ioo 0 1 := fun v hv ↦ by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hv
      exact ⟨by linarith [min_le_left u (1 - u)], by linarith [min_le_right u (1 - u)]⟩
    have hball_Icc : Metric.ball u r ⊆ Icc 0 1 := fun v hv ↦ Ioo_subset_Icc_self (hball_Ioo hv)
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := g) (F' := g') (x₀ := u) (s := Metric.ball u r) (bound := fun _ ↦ max M₀ 0)
      (a := a) (b := b) (Metric.ball_mem_nhds u hr)
      (by filter_upwards [Metric.ball_mem_nhds u hr] with v hv
          rw [uIoc_of_le hab]
          exact ((hgs v (hball_Icc hv)).mono Ioc_subset_Icc_self).aestronglyMeasurable
            measurableSet_Ioc)
      (by have := hgs u (Ioo_subset_Icc_self hu); rw [← uIcc_of_le hab] at this
          exact this.intervalIntegrable)
      (by rw [uIoc_of_le hab]
          exact ((hg's u (Ioo_subset_Icc_self hu)).mono Ioc_subset_Icc_self).aestronglyMeasurable
            measurableSet_Ioc)
      (Eventually.of_forall fun t ht v hv ↦ by
        rw [uIoc_of_le hab] at ht
        exact (mem_closedBall_zero_iff.mp
          (hM₀ ⟨(v, t), ⟨hball_Icc hv, Ioc_subset_Icc_self ht⟩, rfl⟩)).trans (le_max_left _ _))
      intervalIntegrable_const
      (Eventually.of_forall fun t ht v hv ↦ by
        rw [uIoc_of_le hab] at ht; exact hd v (hball_Ioo hv) t ht)).2

private lemma continuous_deriv_circleMap_outer (R : ℝ) : Continuous (deriv (circleMap 0 R)) := by
  have : deriv (circleMap 0 R) = fun θ : ℝ ↦ circleMap 0 R θ * Complex.I :=
    funext fun θ ↦ deriv_circleMap 0 R θ
  rw [this]; exact (continuous_circleMap 0 R).mul continuous_const

private lemma circleIntegral_shift_eq {R : ℝ} (hR : 0 < R) (s : ℂ) {U : Set ℂ} (hU : IsOpen U)
    {F : ℂ → ℂ} (hFU : DifferentiableOn ℂ F U)
    (hsub : ∀ x : ℂ, ‖x‖ = R → ∀ u ∈ Icc (0 : ℝ) 1, x + (u : ℂ) * s ∈ U) :
    (∮ x in C(0, R), F (x + s)) = ∮ x in C(0, R), F x := by
  let g : ℝ → ℝ → ℂ := fun u θ ↦ deriv (circleMap 0 R) θ • F (circleMap 0 R θ + (u : ℂ) * s)
  let g' : ℝ → ℝ → ℂ := fun u θ ↦
    deriv (circleMap 0 R) θ * (deriv F (circleMap 0 R θ + (u : ℂ) * s) * s)
  have hmemU : ∀ p : ℝ × ℝ, p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi) →
      circleMap 0 R p.2 + (p.1 : ℂ) * s ∈ U := fun p hp ↦
    hsub (circleMap 0 R p.2) (by simp [abs_of_pos hR]) p.1 hp.1
  have hmap_cont : Continuous (fun p : ℝ × ℝ ↦ circleMap 0 R p.2 + (p.1 : ℂ) * s) :=
    ((continuous_circleMap 0 R).comp continuous_snd).add
      ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)
  have hd_circ : Continuous (fun p : ℝ × ℝ ↦ deriv (circleMap 0 R) p.2) :=
    (continuous_deriv_circleMap_outer R).comp continuous_snd
  have hg_c : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
    hd_circ.continuousOn.smul (hFU.continuousOn.comp hmap_cont.continuousOn hmemU)
  have hg'_c : ContinuousOn (fun p : ℝ × ℝ ↦ g' p.1 p.2)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
    hd_circ.continuousOn.mul
      (((hFU.deriv hU).continuousOn.comp hmap_cont.continuousOn hmemU).mul continuousOn_const)
  obtain ⟨hI_c, hI_d0⟩ :=
    parametric_integral_deriv_compact (by positivity) hg_c hg'_c fun u hu θ hθ ↦ by
    have hdF := (hFU.differentiableAt
      (hU.mem_nhds (hmemU (u, θ) ⟨Ioo_subset_Icc_self hu, Ioc_subset_Icc_self hθ⟩))).hasDerivAt
    have hd_arg : HasDerivAt (fun w : ℝ ↦ circleMap 0 R θ + (w : ℂ) * s) s u := by
      simpa using (hasDerivAt_const u (circleMap 0 R θ)).fun_add
        ((Complex.ofRealCLM.hasDerivAt (x := u)).mul_const s)
    refine ((hdF.comp u hd_arg).const_smul (deriv (circleMap 0 R) θ)).congr_deriv ?_
    dsimp only [g']; rw [smul_eq_mul]
  have hI_d : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun v : ℝ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), g v θ)
      0 u := fun u hu ↦ by
    have hzero : (∫ θ in (0 : ℝ)..(2 * Real.pi), g' u θ) = 0 := by
      let H : ℝ → ℂ := fun θ ↦ s * F (circleMap 0 R θ + (u : ℂ) * s)
      have hH_c : ContinuousOn H (Icc 0 (2 * Real.pi)) :=
        continuousOn_const.mul (hFU.continuousOn.comp
          ((continuous_circleMap 0 R).add continuous_const).continuousOn
          fun θ hθ ↦ hmemU (u, θ) ⟨Ioo_subset_Icc_self hu, hθ⟩)
      have hH_d : ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi), HasDerivAt H (g' u θ) θ := fun θ hθ ↦ by
        have hdF := (hFU.differentiableAt
          (hU.mem_nhds (hmemU (u, θ) ⟨Ioo_subset_Icc_self hu, Ioo_subset_Icc_self hθ⟩))).hasDerivAt
        refine ((hdF.comp θ ((hasDerivAt_circleMap 0 R θ).add_const _)).const_mul s).congr_deriv ?_
        dsimp only [g']; rw [deriv_circleMap]; ring
      have hc : ContinuousOn (g' u) (uIcc 0 (2 * Real.pi)) := by
        rw [uIcc_of_le (by positivity)]
        exact hg'_c.comp (continuousOn_const.prodMk continuousOn_id)
          fun θ hθ ↦ ⟨Ioo_subset_Icc_self hu, hθ⟩
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by positivity) hH_c hH_d
        hc.intervalIntegrable]
      have hper : circleMap 0 R (2 * Real.pi) = circleMap 0 R 0 := by
        simp [circleMap, Complex.exp_two_pi_mul_I]
      simp [H, hper]
    simpa [hzero] using hI_d0 u hu
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hI_c hI_d
    intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hftc
  have h01 := sub_eq_zero.mp hftc.symm; dsimp only [g] at h01
  simpa only [circleIntegral, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul,
    add_zero] using h01

private lemma one_sub_sq_div_cpow_ne_zero {s w : ℂ} (hw : 0 < ‖w‖) (hs : ‖s‖ < ‖w‖ / 2) :
    (1 - s ^ 2 / w ^ 2) ^ ((1 : ℂ) / 2) ≠ 0 := fun h0 ↦ by
  have hsq := cuspISqrt_sq (1 - s ^ 2 / w ^ 2)
  rw [cuspISqrt_def, h0, zero_pow two_ne_zero] at hsq
  have h1 := congrArg norm (sub_eq_zero.mp hsq.symm)
  rw [norm_one, norm_div, norm_pow, norm_pow, eq_comm, div_eq_iff (sq_pos_of_pos hw).ne'] at h1
  nlinarith [norm_nonneg s, hw]

/-- Exact outer-column circle-integral representation for `cuspIA`. -/
private lemma cuspIA_outer_col_eq_circleIntegral {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) (hslit : ∀ k, a k ∈ Complex.slitPlane)
    (m : Fin (g - 1)) :
    let R := Hyperelliptic.midRadius (cuspNormRoots a) m
    ∃ δ > 0, ∀ s : ℂ, 0 < ‖s‖ → ‖s‖ < δ →
      ‖s‖ < R / 2 ∧
      ∀ i : Fin g,
        cuspIA a s i ⟨m.val + 1, by omega⟩ =
          ∮ x in C(0, R),
            (x ^ i.val / (x * Hyperelliptic.spiralSqrt 1 (cuspNormRoots a) x)) *
              (1 - s ^ 2 / x ^ 2) ^ (-(1 / 2 : ℂ)) := by
  intro R
  have hr0 := isOrderedModuli_cuspNormRoots ha
  have hR_Ioo := Hyperelliptic.midRadius_mem_Ioo hr0 m
  have hR_pos : 0 < R :=
    (hr0.norm_pos_of_ne_zero (by intro h; have := congrArg Fin.val h; simp at this)).trans hR_Ioo.1
  obtain ⟨δ, hδ, hcirc⟩ := exists_spiralSqrt_cuspIShifted_outer_circle hg ha hslit m
  refine ⟨δ, hδ, fun s hs0 hs_lt ↦ ?_⟩
  obtain ⟨hrs, hsR, hann, hbranch⟩ := hcirc s hs0 hs_lt
  refine ⟨hsR, fun i ↦ ?_⟩
  set R_lo : ℝ := ‖cuspIShiftedRoots a s ⟨2 * (m.val + 1) + 1, by omega⟩‖
  set R_hi : ℝ := ‖cuspIShiftedRoots a s ⟨2 * (m.val + 1) + 2, by omega⟩‖
  have hidx1 : (⟨2 * m.val + 3, by omega⟩ : Fin (2 * g + 1)) = ⟨2 * (m.val + 1) + 1, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  have hidx2 : (⟨2 * m.val + 4, by omega⟩ : Fin (2 * g + 1)) = ⟨2 * (m.val + 1) + 2, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  have hR_ann : R_lo < R ∧ R < R_hi := by
    simpa [R_lo, R_hi, hidx1, hidx2, abs_of_pos hR_pos] using
      hann (R : ℂ) (by simp [R, abs_of_pos hR_pos]) 0 ⟨le_rfl, zero_le_one⟩
  let U : Set ℂ := {w : ℂ | R_lo < ‖w‖ ∧ ‖w‖ < R_hi}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hU_not : ∀ w ∈ U, w ∉ Hyperelliptic.spiralBranchCuts (cuspIShiftedRoots a s) := fun w hw ↦
    Hyperelliptic.notMem_spiralBranchCuts_of_norm_mem_Ioo hrs ⟨m.val + 1, by omega⟩ hw
  have hshift_int : ∀ r : Fin g,
      Hyperelliptic.periodA 1 (cuspIShiftedRoots a s) r ⟨m.val + 1, by omega⟩ =
        ∮ x in C(0, R),
          (x + s) ^ r.val / Hyperelliptic.spiralSqrt 1 (cuspIShiftedRoots a s) (x + s) := by
    intro r
    rw [Hyperelliptic.periodA_eq_circleIntegral one_ne_zero hrs r ⟨m.val + 1, by omega⟩
      hR_ann.1 hR_ann.2]
    have hFU : DifferentiableOn ℂ
        (fun w : ℂ ↦ w ^ r.val / Hyperelliptic.spiralSqrt 1 (cuspIShiftedRoots a s) w) U :=
      fun w hw ↦ ((differentiableAt_id.pow r.val).div
        (Hyperelliptic.differentiableAt_spiralSqrt 1 (cuspIShiftedRoots a s) (hU_not w hw))
        (Hyperelliptic.spiralSqrt_ne_zero one_ne_zero hrs (hU_not w hw))).differentiableWithinAt
    exact (circleIntegral_shift_eq hR_pos s hU_open hFU fun x hx u hu ↦ by
      have h1 := hann x hx u hu; rw [hidx1, hidx2] at h1; exact h1).symm
  rw [cuspIA_def, Matrix.mul_apply]; simp_rw [hshift_int, circleIntegral]
  have hint_r : ∀ r : Fin g, IntervalIntegrable
      (fun θ : ℝ ↦ Hyperelliptic.shiftMatrix g s i r * (deriv (circleMap 0 R) θ •
        ((circleMap 0 R θ + s) ^ r.val /
          Hyperelliptic.spiralSqrt 1 (cuspIShiftedRoots a s) (circleMap 0 R θ + s))))
      volume 0 (2 * Real.pi) := fun r ↦ by
    refine (continuousOn_const.mul ((continuous_deriv_circleMap_outer R).continuousOn.smul
      fun θ _ ↦ ?_)).intervalIntegrable
    have h1 := hann (circleMap 0 R θ) (by simp [R, abs_of_pos hR_pos]) 1 ⟨zero_le_one, le_rfl⟩
    simp only [Complex.ofReal_one, one_mul, hidx1, hidx2] at h1
    have hnot := Hyperelliptic.notMem_spiralBranchCuts_of_norm_mem_Ioo hrs ⟨m.val + 1, by omega⟩ h1
    have hd := ((differentiableAt_id.pow r.val).div
      (Hyperelliptic.differentiableAt_spiralSqrt 1 (cuspIShiftedRoots a s) hnot)
      (Hyperelliptic.spiralSqrt_ne_zero one_ne_zero hrs hnot)).continuousAt
    exact (hd.comp (f := fun φ : ℝ ↦ circleMap 0 R φ + s)
      ((continuous_circleMap 0 R).add continuous_const).continuousAt).continuousWithinAt
  simp_rw [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral_finset_sum_outer Finset.univ fun r _ ↦ hint_r r]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hx : ‖circleMap 0 R θ‖ = R := by simp [abs_of_pos hR_pos]
  have hx_ne : circleMap 0 R θ ≠ 0 := norm_pos_iff.mp (hx.symm ▸ hR_pos)
  have hnot0 := Hyperelliptic.notMem_spiralBranchCuts_of_norm_mem_Ioo hr0 m
    (by rw [hx]; exact hR_Ioo)
  have hy0_ne := Hyperelliptic.spiralSqrt_ne_zero one_ne_zero hr0 hnot0
  have hcp_ne := one_sub_sq_div_cpow_ne_zero (w := circleMap 0 R θ) (s := s)
    (by rw [hx]; exact hR_pos) (by rw [hx]; exact hsR)
  have hshift_sum : (∑ r : Fin g, Hyperelliptic.shiftMatrix g s i r *
      (circleMap 0 R θ + s) ^ r.val) = (circleMap 0 R θ) ^ i.val := by
    simpa [Matrix.mulVec, dotProduct, Hyperelliptic.monomialVec_apply] using
      congrFun (Hyperelliptic.shiftMatrix_mulVec_monomialVec g s (circleMap 0 R θ + s)) i
  simp only [smul_eq_mul]
  calc (∑ r : Fin g, Hyperelliptic.shiftMatrix g s i r * (deriv (circleMap 0 R) θ *
          ((circleMap 0 R θ + s) ^ r.val /
            Hyperelliptic.spiralSqrt 1 (cuspIShiftedRoots a s) (circleMap 0 R θ + s))))
      = deriv (circleMap 0 R) θ * ((∑ r : Fin g, Hyperelliptic.shiftMatrix g s i r *
          (circleMap 0 R θ + s) ^ r.val) /
          Hyperelliptic.spiralSqrt 1 (cuspIShiftedRoots a s) (circleMap 0 R θ + s)) := by
        rw [Finset.sum_div, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = deriv (circleMap 0 R) θ * ((circleMap 0 R θ) ^ i.val /
          (circleMap 0 R θ * (1 - s ^ 2 / (circleMap 0 R θ) ^ 2) ^ ((1 : ℂ) / 2) *
            Hyperelliptic.spiralSqrt 1 (cuspNormRoots a) (circleMap 0 R θ))) := by
        rw [hshift_sum, hbranch (circleMap 0 R θ) hx]
    _ = deriv (circleMap 0 R) θ * ((circleMap 0 R θ) ^ i.val /
          (circleMap 0 R θ * Hyperelliptic.spiralSqrt 1 (cuspNormRoots a) (circleMap 0 R θ)) *
          (1 - s ^ 2 / (circleMap 0 R θ) ^ 2) ^ (-(1 / 2 : ℂ))) := by
        rw [cpow_neg_half_eq_inv_outer]; field_simp [hx_ne, hy0_ne, hcp_ne]

private lemma cuspI_periodA_outer_col_bound {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsCuspOuterRoots a) (hslit : ∀ k, a k ∈ Complex.slitPlane) (m : Fin (g - 1))
    (i : Fin g) :
    let R := Hyperelliptic.midRadius (cuspNormRoots a) m
    (fun s : ℂ ↦ cuspIA a s i ⟨m.val + 1, by omega⟩ -
        ∮ x in C(0, R), x ^ i.val / (x * Hyperelliptic.spiralSqrt 1 (cuspNormRoots a) x))
      =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ ^ 2 := by
  intro R
  have hr0 := isOrderedModuli_cuspNormRoots ha
  have hR_Ioo := Hyperelliptic.midRadius_mem_Ioo hr0 m
  have hR_pos : 0 < R :=
    (hr0.norm_pos_of_ne_zero (by intro h; have := congrArg Fin.val h; simp at this)).trans hR_Ioo.1
  obtain ⟨δ, hδ, houter⟩ := cuspIA_outer_col_eq_circleIntegral hg ha hslit m
  let base : ℝ → ℂ := fun θ ↦ deriv (circleMap 0 R) θ • ((circleMap 0 R θ) ^ i.val /
    (circleMap 0 R θ * Hyperelliptic.spiralSqrt 1 (cuspNormRoots a) (circleMap 0 R θ)))
  have hbase_int : IntervalIntegrable base volume 0 (2 * Real.pi) := by
    refine ((continuous_deriv_circleMap_outer R).continuousOn.smul fun θ _ ↦ ?_).intervalIntegrable
    have hx : ‖circleMap 0 R θ‖ = R := by simp [abs_of_pos hR_pos]
    have hnot0 := Hyperelliptic.notMem_spiralBranchCuts_of_norm_mem_Ioo hr0 m
      (by rw [hx]; exact hR_Ioo)
    have hd := ((differentiableAt_id.pow i.val).div
      (differentiableAt_id.mul
        (Hyperelliptic.differentiableAt_spiralSqrt 1 (cuspNormRoots a) hnot0))
      (mul_ne_zero (norm_pos_iff.mp (hx.symm ▸ hR_pos))
        (Hyperelliptic.spiralSqrt_ne_zero one_ne_zero hr0 hnot0))).continuousAt
    exact (hd.comp (f := circleMap 0 R) (continuous_circleMap 0 R).continuousAt).continuousWithinAt
  set C : ℝ := (2 / R ^ 2) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖base θ‖
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hδ)] with s hs_ne hball
  obtain ⟨hsR, hcol⟩ := houter s (norm_pos_iff.mpr hs_ne) (mem_ball_zero_iff.mp hball)
  have hc_fac : ContinuousOn (fun θ : ℝ ↦ (1 - s ^ 2 / (circleMap 0 R θ) ^ 2) ^ (-(1 / 2 : ℂ)))
      (uIcc 0 (2 * Real.pi)) := (continuous_iff_continuousAt.mpr fun θ ↦ by
    have hx : ‖circleMap 0 R θ‖ = R := by simp [abs_of_pos hR_pos]
    have hw_lt : ‖s ^ 2 / (circleMap 0 R θ) ^ 2‖ < 1 := by
      rw [norm_div, norm_pow, norm_pow, hx, div_lt_one (sq_pos_of_pos hR_pos)]
      nlinarith [hsR, hR_pos, norm_nonneg s]
    exact ((hasDerivAt_id _).cpow_const
      (one_sub_mem_slitPlane_of_norm_lt_one hw_lt)).differentiableAt.continuousAt.comp
      (f := fun φ : ℝ ↦ 1 - s ^ 2 / (circleMap 0 R φ) ^ 2)
      (continuousAt_const.sub (continuousAt_const.div
        ((continuous_circleMap 0 R).continuousAt.pow 2)
        (pow_ne_zero 2 (norm_pos_iff.mp (hx.symm ▸ hR_pos)))))).continuousOn
  have hcol' : cuspIA a s i ⟨m.val + 1, by omega⟩ -
      ∮ x in C(0, R), x ^ i.val / (x * Hyperelliptic.spiralSqrt 1 (cuspNormRoots a) x) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (base θ * (1 - s ^ 2 / (circleMap 0 R θ) ^ 2) ^ (-(1 / 2 : ℂ)) - base θ) := by
    rw [hcol i, circleIntegral, circleIntegral]
    trans (∫ θ in (0 : ℝ)..(2 * Real.pi),
        base θ * (1 - s ^ 2 / (circleMap 0 R θ) ^ 2) ^ (-(1 / 2 : ℂ))) -
      ∫ θ in (0 : ℝ)..(2 * Real.pi), base θ
    · refine congrArg (· - _) (intervalIntegral.integral_congr fun θ _ ↦ ?_)
      dsimp only [base, R]; simp only [smul_eq_mul]; ring
    · exact (intervalIntegral.integral_sub (hbase_int.mul_continuousOn hc_fac) hbase_int).symm
  rw [hcol', Real.norm_of_nonneg (sq_nonneg _)]
  have hle := intervalIntegral.norm_integral_le_of_norm_le (by positivity)
    (f := fun θ ↦ base θ * (1 - s ^ 2 / (circleMap 0 R θ) ^ 2) ^ (-(1 / 2 : ℂ)) - base θ)
    (g := fun θ ↦ ((2 / R ^ 2) * ‖s‖ ^ 2) * ‖base θ‖) ?_ (hbase_int.norm.const_mul _)
  · rw [intervalIntegral.integral_const_mul] at hle
    exact hle.trans_eq (by dsimp only [C]; ring)
  · refine Eventually.of_forall fun θ _ ↦ ?_
    have hx_r : ‖circleMap 0 R θ‖ = R := by simp [abs_of_pos hR_pos]
    have hw_bd : ‖s ^ 2 / (circleMap 0 R θ) ^ 2‖ = ‖s‖ ^ 2 / R ^ 2 := by
      rw [norm_div, norm_pow, norm_pow, hx_r]
    have hw_le : ‖s ^ 2 / (circleMap 0 R θ) ^ 2‖ ≤ 1 / 2 := by
      rw [hw_bd, div_le_iff₀ (sq_pos_of_pos hR_pos)]; nlinarith [hsR, hR_pos, norm_nonneg s]
    have heq : base θ * (1 - s ^ 2 / (circleMap 0 R θ) ^ 2) ^ (-(1 / 2 : ℂ)) - base θ =
        base θ * ((1 - s ^ 2 / (circleMap 0 R θ) ^ 2) ^ (-(1 / 2 : ℂ)) - 1) := by ring
    rw [heq, norm_mul, mul_comm ((2 / R ^ 2) * ‖s‖ ^ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc ‖(1 - s ^ 2 / (circleMap 0 R θ) ^ 2) ^ (-(1 / 2 : ℂ)) - 1‖
        ≤ 2 * ‖s ^ 2 / (circleMap 0 R θ) ^ 2‖ := norm_cpow_neg_half_sub_one_le hw_le
      _ = (2 / R ^ 2) * ‖s‖ ^ 2 := by rw [hw_bd]; ring

/-- Row `0`, outer columns of `cuspIA`: `cuspIA a s 0 (m + 1) = cuspIA0Col a m + O(‖s‖²)`. -/
theorem cuspI_periodA_zero_succ_isBigO_s {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsCuspOuterRoots a) (hslit : ∀ k, a k ∈ Complex.slitPlane) (m : Fin (g - 1)) :
    (fun s : ℂ ↦ cuspIA a s ⟨0, by omega⟩ ⟨m.val + 1, by omega⟩ - cuspIA0Col a m)
      =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ ^ 2 :=
  (cuspI_periodA_outer_col_bound hg ha hslit m ⟨0, by omega⟩).congr'
    (Eventually.of_forall fun _ ↦ by rw [cuspIA0Col_def]; simp only [pow_zero, one_div])
    EventuallyEq.rfl

/-- Row `0`, outer columns of `cuspIA` in `λ`: `O(‖λ‖)` expansion around `cuspIA0Col a m`. -/
theorem cuspI_periodA_zero_succ_isBigO {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsCuspOuterRoots a) (hslit : ∀ k, a k ∈ Complex.slitPlane) (m : Fin (g - 1)) :
    (fun lam : ℂ ↦ cuspIA a (cuspISqrt lam) ⟨0, by omega⟩ ⟨m.val + 1, by omega⟩ - cuspIA0Col a m)
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ :=
  isBigO_comp_cuspISqrt_norm_sq (cuspI_periodA_zero_succ_isBigO_s hg ha hslit m)

/-- Lower-right block of `cuspIA`: `O(‖s‖²)` expansion around `periodA 1 (cuspNormRoots a)`. -/
theorem cuspI_periodA_succ_succ_isBigO_s {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsCuspOuterRoots a) (hslit : ∀ k, a k ∈ Complex.slitPlane) (i m : Fin (g - 1)) :
    (fun s : ℂ ↦ cuspIA a s ⟨i.val + 1, by omega⟩ ⟨m.val + 1, by omega⟩ -
        Hyperelliptic.periodA 1 (cuspNormRoots a) i m)
      =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ ^ 2 := by
  have h := cuspI_periodA_outer_col_bound hg ha hslit m ⟨i.val + 1, by omega⟩
  have hr0 := isOrderedModuli_cuspNormRoots ha
  have hR_pos : 0 < Hyperelliptic.midRadius (cuspNormRoots a) m :=
    (hr0.norm_pos_of_ne_zero (by intro h; have := congrArg Fin.val h; simp at this)).trans
      (Hyperelliptic.midRadius_mem_Ioo hr0 m).1
  have hcongr : (∮ x in C(0, Hyperelliptic.midRadius (cuspNormRoots a) m),
        x ^ (i.val + 1) / (x * Hyperelliptic.spiralSqrt 1 (cuspNormRoots a) x)) =
      Hyperelliptic.periodA 1 (cuspNormRoots a) i m := by
    rw [Hyperelliptic.periodA_apply]; refine circleIntegral.integral_congr hR_pos.le fun x hx ↦ ?_
    have hnx : ‖x‖ = Hyperelliptic.midRadius (cuspNormRoots a) m := by
      simpa [Metric.mem_sphere, dist_zero_right, abs_of_pos hR_pos] using hx
    rw [pow_succ]; field_simp [norm_pos_iff.mp (hnx.symm ▸ hR_pos)]
  simpa [hcongr] using h

/-- Lower-right block of `cuspIA` in `λ`: `O(‖λ‖)` expansion around `periodA`. -/
theorem cuspI_periodA_succ_succ_isBigO {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsCuspOuterRoots a) (hslit : ∀ k, a k ∈ Complex.slitPlane) (i m : Fin (g - 1)) :
    (fun lam : ℂ ↦ cuspIA a (cuspISqrt lam) ⟨i.val + 1, by omega⟩ ⟨m.val + 1, by omega⟩ -
        Hyperelliptic.periodA 1 (cuspNormRoots a) i m)
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ :=
  isBigO_comp_cuspISqrt_norm_sq (cuspI_periodA_succ_succ_isBigO_s hg ha hslit i m)
end OuterPeriodA

/-! ### 2. Outer-branch factorization along odd segments and outer-column $B$-period asymptotics -/

section OuterPeriodB

private lemma convex_lt_of_lt {a x y t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hx : a < x) (hy : a < y) :
    a < (1 - t) * x + t * y := by
  by_cases ht0 : t = 0
  · subst ht0; simpa using hx
  · nlinarith [lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2]

private lemma convex_gt_of_gt {b x y t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hx : x < b) (hy : y < b) :
    (1 - t) * x + t * y < b := by
  have := convex_lt_of_lt ht (neg_lt_neg hx) (neg_lt_neg hy); linarith

private lemma segRaw_mem_slitPlane {w₀ w₁ : ℂ} (hw₀ : w₀ ∈ Complex.slitPlane)
    (hw₁ : w₁ ∈ Complex.slitPlane) (h0 : 0 < ‖w₀‖) (h1 : 0 < ‖w₁‖)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : segRaw w₀ w₁ t ∈ Complex.slitPlane := by
  have harg_lt : ∀ w : ℂ, w ∈ Complex.slitPlane → w.arg < Real.pi := fun w hw ↦
    lt_of_le_of_ne (Complex.arg_le_pi w) fun hpi ↦ by
      have h := Complex.arg_eq_pi_iff.mp hpi
      rcases Complex.mem_slitPlane_iff.mp hw with hre | him <;> [linarith [h.1]; exact him h.2]
  set r : ℝ := (1 - t) * ‖w₀‖ + t * ‖w₁‖
  set θ : ℝ := (1 - t) * w₀.arg + t * w₁.arg
  have hr : 0 < r := convex_lt_of_lt ht h0 h1
  have hθ_lo : -Real.pi < θ :=
    convex_lt_of_lt ht (Complex.neg_pi_lt_arg w₀) (Complex.neg_pi_lt_arg w₁)
  have hθ_hi : θ < Real.pi := convex_gt_of_gt ht (harg_lt w₀ hw₀) (harg_lt w₁ hw₁)
  rw [segRaw_def, Complex.mem_slitPlane_iff, mul_comm Complex.I, Complex.exp_mul_I,
    show (r : ℂ) * (Complex.cos θ + Complex.sin θ * Complex.I) =
      ((r * Real.cos θ : ℝ) : ℂ) + ((r * Real.sin θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, zero_add,
    Complex.mul_im]
  by_cases hsin : Real.sin θ = 0
  · left
    rcases Real.sin_eq_zero_iff.mp hsin with ⟨k, hk⟩
    have hk0 : k = 0 := by
      have h1' : (-1 : ℤ) < k := by exact_mod_cast (by nlinarith [Real.pi_pos] : (-1 : ℝ) < k)
      have h2' : k < (1 : ℤ) := by exact_mod_cast (by nlinarith [Real.pi_pos] : (k : ℝ) < 1)
      omega
    subst hk0; rw [show θ = 0 by simpa using hk.symm, Real.cos_zero, mul_one]; exact hr
  · right; exact mul_ne_zero hr.ne' hsin

private lemma exists_ball_slitPlane_of_compact {γ : ℝ → ℂ} (hγ : Continuous γ)
    (hslit : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Complex.slitPlane) :
    ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s : ℂ, ‖s‖ < δ → γ t + s ∈ Complex.slitPlane := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_Icc.image hγ).exists_thickening_subset_open
    Complex.isOpen_slitPlane (by rintro _ ⟨t, ht, rfl⟩; exact hslit t ht)
  refine ⟨δ, hδ, fun t ht s hs ↦ hsub (Metric.mem_thickening_iff.mpr ⟨γ t, ⟨t, ht, rfl⟩, ?_⟩)⟩
  simpa [dist_eq_norm] using hs

private lemma spiralSeg_radial_deriv {n : ℕ} (r : Fin (2 * n + 1) → ℂ) (k : Fin (2 * n))
    (s : ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ ‖Hyperelliptic.spiralSeg r k u + s‖ ^ 2)
      (2 * (conj (Hyperelliptic.spiralSeg r k t + s) * Hyperelliptic.spiralSegDeriv r k t).re)
      t := by
  have hmul : (fun u : ℝ ↦ ‖Hyperelliptic.spiralSeg r k u + s‖ ^ 2) =
      fun u : ℝ ↦ (conj (Hyperelliptic.spiralSeg r k u + s) *
        (Hyperelliptic.spiralSeg r k u + s)).re := by
    ext u; rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [hmul]
  have hd2 : HasDerivAt (fun u : ℝ ↦ Hyperelliptic.spiralSeg r k u + s)
      (Hyperelliptic.spiralSegDeriv r k t) t :=
        (Hyperelliptic.hasDerivAt_spiralSeg r k t).add_const s
  have hd1 : HasDerivAt (fun u : ℝ ↦ conj (Hyperelliptic.spiralSeg r k u + s))
      (conj (Hyperelliptic.spiralSegDeriv r k t)) t :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t hd2
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hd1.fun_mul hd2)).congr_deriv ?_
  simp only [Complex.reCLM_apply, Complex.add_re]
  have hsym : (conj (Hyperelliptic.spiralSegDeriv r k t) *
        (Hyperelliptic.spiralSeg r k t + s)).re =
      (conj (Hyperelliptic.spiralSeg r k t + s) * Hyperelliptic.spiralSegDeriv r k t).re := by
    rw [← Complex.conj_re (conj (Hyperelliptic.spiralSegDeriv r k t) * _), map_mul,
      Complex.conj_conj, mul_comm]
  linarith

private lemma radial_deriv_pos_at_endpoints {g : ℕ} {a : Fin (2 * g - 2) → ℂ}
    (ha : IsCuspOuterRoots a) (m : Fin (g - 1)) :
    let k₀ : Fin (2 * (g - 1)) := ⟨2 * m.val + 1, by omega⟩
    let γ₀ := Hyperelliptic.spiralSeg (cuspNormRoots a) k₀
    let γ₀' := Hyperelliptic.spiralSegDeriv (cuspNormRoots a) k₀
    0 < (conj (γ₀ 0) * γ₀' 0).re ∧ 0 < (conj (γ₀ 1) * γ₀' 1).re := by
  intro k₀ γ₀ γ₀'
  let w₀ := a ⟨2 * m.val, by omega⟩; let w₁ := a ⟨2 * m.val + 1, by omega⟩
  have hw₀_pos : 0 < ‖w₀‖ := ha.1 ⟨2 * m.val, by omega⟩
  have hw₀_lt : ‖w₀‖ < ‖w₁‖ := ha.2 (show (⟨2 * m.val, by omega⟩ : Fin (2 * g - 2)) <
    ⟨2 * m.val + 1, by omega⟩ from by change 2 * m.val < 2 * m.val + 1; omega)
  have h0_n : cuspNormRoots a k₀.castSucc = w₀ := cuspNormRoots_succ a ⟨2 * m.val, by omega⟩
  have h1_n : cuspNormRoots a k₀.succ = w₁ := cuspNormRoots_succ a ⟨2 * m.val + 1, by omega⟩
  have hγ₀_norm : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ₀ t‖ = (1 - t) * ‖w₀‖ + t * ‖w₁‖ := fun t ht ↦ by
    rw [Hyperelliptic.norm_spiralSeg_eq _ _ ht, h0_n, h1_n]
  have hsq_deriv : ∀ u : ℝ, HasDerivAt (fun v : ℝ ↦ ((1 - v) * ‖w₀‖ + v * ‖w₁‖) ^ 2)
      (2 * ((1 - u) * ‖w₀‖ + u * ‖w₁‖) * (‖w₁‖ - ‖w₀‖)) u := fun u ↦ by
    have hl : HasDerivAt (fun v : ℝ ↦ (1 - v) * ‖w₀‖ + v * ‖w₁‖) (‖w₁‖ - ‖w₀‖) u := by
      have h1 := ((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)).mul_const ‖w₀‖
      simpa [sub_eq_add_neg, add_comm] using h1.fun_add ((hasDerivAt_id u).mul_const ‖w₁‖)
    simpa [Function.comp_def, mul_assoc] using
      (hasDerivAt_pow 2 ((1 - u) * ‖w₀‖ + u * ‖w₁‖)).comp u hl
  constructor
  · have hd0 : HasDerivAt (fun u : ℝ ↦ ‖γ₀ u‖ ^ 2) (2 * (conj (γ₀ 0) * γ₀' 0).re) 0 := by
      simpa only [add_zero] using spiralSeg_radial_deriv (cuspNormRoots a) k₀ 0 0
    have hev : (fun u : ℝ ↦ ((1 - u) * ‖w₀‖ + u * ‖w₁‖) ^ 2) =ᶠ[𝓝[>] 0] fun u ↦ ‖γ₀ u‖ ^ 2 := by
      filter_upwards [Ioo_mem_nhdsGT one_pos] with u hu; rw [hγ₀_norm u (Ioo_subset_Icc_self hu)]
    have heq := (uniqueDiffWithinAt_Ioi (0 : ℝ)).eq_deriv _
      ((hd0.hasDerivWithinAt (s := Ioi 0)).congr_of_eventuallyEq hev
        ((hγ₀_norm 0 (left_mem_Icc.mpr zero_le_one)).symm ▸ rfl))
      ((hsq_deriv 0).hasDerivWithinAt (s := Ioi 0))
    simp only [sub_zero, one_mul, zero_mul, add_zero] at heq; nlinarith [hw₀_pos, hw₀_lt]
  · have hd1 : HasDerivAt (fun u : ℝ ↦ ‖γ₀ u‖ ^ 2) (2 * (conj (γ₀ 1) * γ₀' 1).re) 1 := by
      simpa only [add_zero] using spiralSeg_radial_deriv (cuspNormRoots a) k₀ 0 1
    have hev : (fun u : ℝ ↦ ((1 - u) * ‖w₀‖ + u * ‖w₁‖) ^ 2) =ᶠ[𝓝[<] 1] fun u ↦ ‖γ₀ u‖ ^ 2 := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with u hu
      rw [hγ₀_norm u (Ioo_subset_Icc_self hu)]
    have heq := (uniqueDiffWithinAt_Iio (1 : ℝ)).eq_deriv _
      ((hd1.hasDerivWithinAt (s := Iio 1)).congr_of_eventuallyEq hev
        ((hγ₀_norm 1 (right_mem_Icc.mpr zero_le_one)).symm ▸ rfl))
      ((hsq_deriv 1).hasDerivWithinAt (s := Iio 1))
    simp only [sub_self, zero_mul, one_mul, zero_add] at heq; nlinarith [hw₀_pos, hw₀_lt]

private lemma lin_radial_bound_of_deriv {n : ℕ} (r : Fin (2 * n + 1) → ℂ) (k : Fin (2 * n))
    (s : ℂ) {p q c₀ M : ℝ} (hc₀ : 0 < c₀) (hM : 0 < M)
    (hderiv : ∀ u ∈ Ioo p q,
      c₀ < (conj (Hyperelliptic.spiralSeg r k u + s) * Hyperelliptic.spiralSegDeriv r k u).re)
    (hbd : ∀ u ∈ Icc p q, ‖Hyperelliptic.spiralSeg r k u + s‖ ≤ M) :
    ∀ x ∈ Icc p q, ∀ y ∈ Icc p q, x ≤ y →
      (c₀ / M) * (y - x) ≤ ‖Hyperelliptic.spiralSeg r k y + s‖ -
        ‖Hyperelliptic.spiralSeg r k x + s‖ := by
  have hd2 : ∀ u : ℝ, HasDerivAt (fun v : ℝ ↦ 2 * c₀ * v) (2 * c₀) u := fun u ↦ by
    simpa using (hasDerivAt_id u).const_mul (2 * c₀)
  have hmono : MonotoneOn (fun u : ℝ ↦ ‖Hyperelliptic.spiralSeg r k u + s‖ ^ 2 - 2 * c₀ * u)
      (Icc p q) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc p q)
      ((((Hyperelliptic.continuous_spiralSeg r k).add continuous_const).norm.pow 2).sub
        (continuous_const.mul continuous_id)).continuousOn
      (fun u _ ↦
        ((spiralSeg_radial_deriv r k s u).fun_sub (hd2 u)).differentiableAt.differentiableWithinAt)
      fun u hu ↦ ?_
    rw [interior_Icc] at hu
    rw [((spiralSeg_radial_deriv r k s u).fun_sub (hd2 u)).deriv]; linarith [hderiv u hu]
  intro x hx y hy hxy
  have hsq : 2 * c₀ * (y - x) ≤
      ‖Hyperelliptic.spiralSeg r k y + s‖ ^ 2 - ‖Hyperelliptic.spiralSeg r k x + s‖ ^ 2 := by
    have := hmono hx hy hxy; linarith
  have hsum : ‖Hyperelliptic.spiralSeg r k y + s‖ + ‖Hyperelliptic.spiralSeg r k x + s‖ ≤ 2 * M :=
    by linarith [hbd x hx, hbd y hy]
  have hnn : 0 ≤ ‖Hyperelliptic.spiralSeg r k y + s‖ - ‖Hyperelliptic.spiralSeg r k x + s‖ := by
    nlinarith [hsq, norm_nonneg (Hyperelliptic.spiralSeg r k y + s),
      norm_nonneg (Hyperelliptic.spiralSeg r k x + s), hc₀, hxy]
  have hprod : 2 * c₀ * (y - x) ≤
      (‖Hyperelliptic.spiralSeg r k y + s‖ - ‖Hyperelliptic.spiralSeg r k x + s‖) * (2 * M) := by
    nlinarith [hsq, hsum, hnn]
  have hdiv : (c₀ / M) * (y - x) = (2 * c₀ * (y - x)) / (2 * M) := by field_simp [hM.ne']
  rw [hdiv]; exact (div_le_iff₀ (by positivity)).mpr hprod

private lemma outer_seg_endpoints_props {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsCuspOuterRoots a) (m : Fin (g - 1)) :
    let k₀ : Fin (2 * (g - 1)) := ⟨2 * m.val + 1, by omega⟩
    let w₀ := a ⟨2 * m.val, by omega⟩
    let w₁ := a ⟨2 * m.val + 1, by omega⟩
    0 < ‖w₀‖ ∧ ‖w₀‖ < ‖w₁‖ ∧
      cuspNormRoots a k₀.castSucc = w₀ ∧ cuspNormRoots a k₀.succ = w₁ :=
  ⟨ha.1 ⟨2 * m.val, by omega⟩,
    ha.2 (show (⟨2 * m.val, by omega⟩ : Fin (2 * g - 2)) < ⟨2 * m.val + 1, by omega⟩ from
      by change 2 * m.val < 2 * m.val + 1; omega),
    cuspNormRoots_succ a ⟨2 * m.val, by omega⟩,
    cuspNormRoots_succ a ⟨2 * m.val + 1, by omega⟩⟩

private lemma exists_outer_seg_radial_bounds {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) (m : Fin (g - 1)) :
    let γ₀ := Hyperelliptic.spiralSeg (cuspNormRoots a) ⟨2 * m.val + 1, by omega⟩
    let w₀ := a ⟨2 * m.val, by omega⟩
    let w₁ := a ⟨2 * m.val + 1, by omega⟩
    ∃ r > 0, ∃ c > 0, ∃ η ∈ Ioo (0 : ℝ) (1 / 2), ∀ s : ℂ, ‖s‖ < r →
      (∀ t ∈ Icc (0 : ℝ) η, c * t ≤ ‖γ₀ t + s‖ - ‖w₀ + s‖) ∧
      (∀ t ∈ Icc (1 - η) 1, c * (1 - t) ≤ ‖w₁ + s‖ - ‖γ₀ t + s‖) := by
  intro γ₀ w₀ w₁
  let k₀ : Fin (2 * (g - 1)) := ⟨2 * m.val + 1, by omega⟩
  obtain ⟨hw₀_pos, hw₀_lt, h0_norm, h1_norm⟩ := outer_seg_endpoints_props hg ha m
  obtain ⟨hφ0_pos, hφ1_pos⟩ := radial_deriv_pos_at_endpoints ha m
  let φ : ℂ × ℝ → ℝ := fun p ↦ (conj (Hyperelliptic.spiralSeg (cuspNormRoots a) k₀ p.2 + p.1) *
    Hyperelliptic.spiralSegDeriv (cuspNormRoots a) k₀ p.2).re
  have hφ_cont : Continuous φ := Complex.continuous_re.comp
    ((Complex.conjCLE.continuous.comp
      (((Hyperelliptic.continuous_spiralSeg _ _).comp continuous_snd).add continuous_fst)).mul
      ((Hyperelliptic.continuous_spiralSegDeriv _ _).comp continuous_snd))
  have hφ0' : 0 < φ (0, 0) := by dsimp only [φ, k₀]; rw [add_zero]; exact hφ0_pos
  have hφ1' : 0 < φ (0, 1) := by dsimp only [φ, k₀]; rw [add_zero]; exact hφ1_pos
  obtain ⟨c₀, hc₀, hc₀_0, hc₀_1⟩ : ∃ c₀ > 0, c₀ < φ (0, 0) ∧ c₀ < φ (0, 1) :=
    ⟨min (φ (0, 0) / 2) (φ (0, 1) / 2), lt_min (half_pos hφ0') (half_pos hφ1'),
      (min_le_left _ _).trans_lt (half_lt_self hφ0'),
      (min_le_right _ _).trans_lt (half_lt_self hφ1')⟩
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hφ_cont) (0, 0) hc₀_0
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hφ_cont) (0, 1) hc₀_1
  obtain ⟨η, hη_pos, hη_lt, hη_r1, hη_r2⟩ :
      ∃ η : ℝ, 0 < η ∧ η < 1 / 2 ∧ η < r₁ ∧ η < r₂ :=
    ⟨min (1 / 4) (min (r₁ / 2) (r₂ / 2)),
      lt_min (by norm_num) (lt_min (half_pos hr₁) (half_pos hr₂)),
      (min_le_left _ _).trans_lt (by norm_num),
      ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hr₁),
      ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hr₂)⟩
  have hM_pos : 0 < ‖w₁‖ + ‖w₀‖ := by linarith
  refine ⟨min (‖w₀‖ / 2) (min r₁ r₂), lt_min (half_pos hw₀_pos) (lt_min hr₁ hr₂),
    c₀ / (‖w₁‖ + ‖w₀‖), div_pos hc₀ hM_pos, η, ⟨hη_pos, hη_lt⟩, fun s hs_lt ↦ ?_⟩
  simp only [lt_min_iff] at hs_lt; obtain ⟨hsw0, hs_r1, hs_r2⟩ := hs_lt
  have hbd_M : ∀ u ∈ Icc (0 : ℝ) 1, ‖Hyperelliptic.spiralSeg (cuspNormRoots a) k₀ u + s‖ ≤
      ‖w₁‖ + ‖w₀‖ := fun u hu ↦ by
    have h1 := norm_add_le (Hyperelliptic.spiralSeg (cuspNormRoots a) k₀ u) s
    have h2 : ‖Hyperelliptic.spiralSeg (cuspNormRoots a) k₀ u‖ ≤ ‖w₁‖ := by
      rw [Hyperelliptic.norm_spiralSeg_eq _ _ hu, h0_norm, h1_norm]; nlinarith [hu.1, hu.2, hw₀_lt]
    linarith
  have hφ_near0 : ∀ u ∈ Ioo (0 : ℝ) η,
      c₀ < (conj (Hyperelliptic.spiralSeg (cuspNormRoots a) k₀ u + s) *
        Hyperelliptic.spiralSegDeriv (cuspNormRoots a) k₀ u).re := fun u hu ↦
    @hball₁ (s, u) (by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right, dist_zero_right,
        Real.norm_eq_abs, abs_of_pos hu.1]
      exact ⟨hs_r1, hu.2.trans hη_r1⟩)
  have hφ_near1 : ∀ u ∈ Ioo (1 - η) 1,
      c₀ < (conj (Hyperelliptic.spiralSeg (cuspNormRoots a) k₀ u + s) *
        Hyperelliptic.spiralSegDeriv (cuspNormRoots a) k₀ u).re := fun u hu ↦
    @hball₂ (s, u) (by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right, Real.dist_eq, abs_lt]
      exact ⟨hs_r2, ⟨by linarith [hu.1, hη_r2], by linarith [hu.2]⟩⟩)
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have h := lin_radial_bound_of_deriv (cuspNormRoots a) k₀ s hc₀ hM_pos hφ_near0
      (fun u hu ↦ hbd_M u ⟨hu.1, hu.2.trans (by linarith)⟩)
      0 (left_mem_Icc.mpr hη_pos.le) t ht ht.1
    rw [sub_zero, Hyperelliptic.spiralSeg_zero, h0_norm] at h; exact h
  · have h := lin_radial_bound_of_deriv (cuspNormRoots a) k₀ s hc₀ hM_pos hφ_near1
      (fun u hu ↦ hbd_M u ⟨by linarith [hu.1], hu.2⟩)
      t ht 1 (right_mem_Icc.mpr (by linarith)) ht.2
    rw [Hyperelliptic.spiralSeg_one, h1_norm] at h; exact h

private lemma exists_outer_seg_annulus_and_slit {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) (hslit : ∀ k, a k ∈ Complex.slitPlane)
    (m : Fin (g - 1)) :
    let γ₀ := Hyperelliptic.spiralSeg (cuspNormRoots a) ⟨2 * m.val + 1, by omega⟩
    let w₀ := a ⟨2 * m.val, by omega⟩
    let w₁ := a ⟨2 * m.val + 1, by omega⟩
    ∃ δ > 0, ∀ s : ℂ, 0 < ‖s‖ → ‖s‖ < δ →
      Hyperelliptic.IsOrderedModuli (cuspIShiftedRoots a s) ∧ ‖s‖ < ‖w₀‖ / 2 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, γ₀ t + s ∈ Complex.slitPlane) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, ‖w₀ + s‖ < ‖γ₀ t + s‖ ∧ ‖γ₀ t + s‖ < ‖w₁ + s‖) ∧
      ∃ c > 0, ∃ η ∈ Ioo (0 : ℝ) (1 / 2),
        (∀ t ∈ Icc (0 : ℝ) η, c * t ≤ ‖γ₀ t + s‖ - ‖w₀ + s‖) ∧
        (∀ t ∈ Icc (1 - η) 1, c * (1 - t) ≤ ‖w₁ + s‖ - ‖γ₀ t + s‖) := by
  intro γ₀ w₀ w₁
  let k₀ : Fin (2 * (g - 1)) := ⟨2 * m.val + 1, by omega⟩
  obtain ⟨hw₀_pos, hw₀_lt, h0_norm, h1_norm⟩ := outer_seg_endpoints_props hg ha m
  obtain ⟨δ_slit, hδ_slit, hslit_nbhd⟩ := exists_ball_slitPlane_of_compact
    (Hyperelliptic.continuous_spiralSeg (cuspNormRoots a) k₀) fun t ht ↦ by
      rw [spiralSeg_eq_segRaw k₀ (by rw [h0_norm]; exact hw₀_pos) t, h0_norm, h1_norm]
      exact segRaw_mem_slitPlane (hslit ⟨2 * m.val, by omega⟩) (hslit ⟨2 * m.val + 1, by omega⟩)
        hw₀_pos (hw₀_pos.trans hw₀_lt) ht
  obtain ⟨δ_ord, hδ_ord, hord⟩ := exists_cuspIShiftedRoots_ordered ha
  obtain ⟨r_rad, hr_rad, c, hc, η, hη, hrad⟩ := exists_outer_seg_radial_bounds hg ha m
  set gap_mid : ℝ := η * (‖w₁‖ - ‖w₀‖)
  have hgap_pos : 0 < gap_mid := mul_pos hη.1 (sub_pos.mpr hw₀_lt)
  refine ⟨min δ_ord (min δ_slit (min (‖w₀‖ / 2) (min r_rad (gap_mid / 4)))),
    lt_min hδ_ord (lt_min hδ_slit (lt_min (half_pos hw₀_pos) (lt_min hr_rad (by positivity)))),
    fun s hs0 hs_lt ↦ ?_⟩
  simp only [lt_min_iff] at hs_lt; obtain ⟨hs_ord, hs_slit, hsw0, hs_rad, hs_gap⟩ := hs_lt
  obtain ⟨hlin_lo, hlin_hi⟩ := hrad s hs_rad
  refine ⟨hord s hs0 hs_ord, hsw0, fun t ht ↦ hslit_nbhd t ht s hs_slit, ?_,
    c, hc, η, hη, hlin_lo, hlin_hi⟩
  intro t ht
  have hgap_half : gap_mid < (‖w₁‖ - ‖w₀‖) / 2 := by dsimp only [gap_mid]; nlinarith [hη.2, hw₀_lt]
  have hw0s_hi : ‖w₀ + s‖ ≤ ‖w₀‖ + ‖s‖ := norm_add_le w₀ s
  have hw1s_lo : ‖w₁‖ - ‖s‖ ≤ ‖w₁ + s‖ := by
    simpa [sub_neg_eq_add, norm_neg] using norm_sub_norm_le w₁ (-s)
  have hγt_hi : ‖γ₀ t + s‖ ≤ ‖γ₀ t‖ + ‖s‖ := norm_add_le (γ₀ t) s
  have hγt_lo : ‖γ₀ t‖ - ‖s‖ ≤ ‖γ₀ t + s‖ := by
    simpa [sub_neg_eq_add, norm_neg] using norm_sub_norm_le (γ₀ t) (-s)
  have hγt : ‖γ₀ t‖ = (1 - t) * ‖w₀‖ + t * ‖w₁‖ := by
    dsimp only [γ₀]; rw [Hyperelliptic.norm_spiralSeg_eq _ _ (Ioo_subset_Icc_self ht), h0_norm,
      h1_norm]
  by_cases ht1 : t ≤ η
  · have : ‖γ₀ t‖ ≤ ‖w₀‖ + gap_mid := by dsimp only [gap_mid]; nlinarith [hw₀_lt]
    exact ⟨by have := hlin_lo t ⟨ht.1.le, ht1⟩; nlinarith [ht.1, hc], by linarith⟩
  · by_cases ht2 : 1 - η ≤ t
    · have : ‖w₁‖ - gap_mid ≤ ‖γ₀ t‖ := by dsimp only [gap_mid]; nlinarith [hw₀_lt]
      exact ⟨by linarith, by have := hlin_hi t ⟨ht2, ht.2.le⟩; nlinarith [ht.2, hc]⟩
    · push Not at ht1 ht2
      have : ‖w₀‖ + gap_mid ≤ ‖γ₀ t‖ := by dsimp only [gap_mid]; nlinarith [hw₀_lt]
      have : ‖γ₀ t‖ ≤ ‖w₁‖ - gap_mid := by dsimp only [gap_mid]; nlinarith [hw₀_lt]
      exact ⟨by linarith, by linarith⟩

/-- Outer branch factorization along the `m`-th odd spiral segment `γ₀` of `cuspNormRoots a`. -/
private lemma exists_spiralSqrt_cuspIShifted_outer_seg {g : ℕ} (hg : 2 ≤ g)
    {a : Fin (2 * g - 2) → ℂ} (ha : IsCuspOuterRoots a) (hslit : ∀ k, a k ∈ Complex.slitPlane)
    (m : Fin (g - 1)) :
    let γ₀ := Hyperelliptic.spiralSeg (cuspNormRoots a) ⟨2 * m.val + 1, by omega⟩
    let w₀ := a ⟨2 * m.val, by omega⟩
    let w₁ := a ⟨2 * m.val + 1, by omega⟩
    ∃ δ > 0, ∀ s : ℂ, 0 < ‖s‖ → ‖s‖ < δ →
      Hyperelliptic.IsOrderedModuli (cuspIShiftedRoots a s) ∧
      ‖s‖ < ‖w₀‖ / 2 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, γ₀ t + s ∈ Complex.slitPlane) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, ‖w₀ + s‖ < ‖γ₀ t + s‖ ∧ ‖γ₀ t + s‖ < ‖w₁ + s‖) ∧
      (∃ c > 0, ∃ η ∈ Ioo (0 : ℝ) (1 / 2),
        (∀ t ∈ Icc (0 : ℝ) η, c * t ≤ ‖γ₀ t + s‖ - ‖w₀ + s‖) ∧
        (∀ t ∈ Icc (1 - η) 1, c * (1 - t) ≤ ‖w₁ + s‖ - ‖γ₀ t + s‖)) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1,
        Hyperelliptic.spiralSqrt 1 (cuspIShiftedRoots a s) (γ₀ t + s) =
          γ₀ t * (1 - s ^ 2 / (γ₀ t) ^ 2) ^ ((1 : ℂ) / 2) *
            Hyperelliptic.spiralSqrt 1 (cuspNormRoots a) (γ₀ t) := by
  intro γ₀ w₀ w₁
  have hr0 := isOrderedModuli_cuspNormRoots ha
  obtain ⟨δ_circ, hδ_circ, hcirc⟩ := exists_spiralSqrt_cuspIShifted_outer_circle hg ha hslit m
  obtain ⟨δ_seg, hδ_seg, hseg⟩ := exists_outer_seg_annulus_and_slit hg ha hslit m
  let k₀ : Fin (2 * (g - 1)) := ⟨2 * m.val + 1, by omega⟩
  obtain ⟨hw₀_pos, hw₀_lt, h0_norm, h1_norm⟩ := outer_seg_endpoints_props hg ha m
  have hγ₀_norm : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ₀ t‖ = (1 - t) * ‖w₀‖ + t * ‖w₁‖ := fun t ht ↦ by
    dsimp only [γ₀]; rw [Hyperelliptic.norm_spiralSeg_eq _ _ ht, h0_norm, h1_norm]
  have hγ₀_ge : ∀ t ∈ Icc (0 : ℝ) 1, ‖w₀‖ ≤ ‖γ₀ t‖ := fun t ht ↦ by
    rw [hγ₀_norm t ht]; nlinarith [ht.1, ht.2, hw₀_lt]
  refine ⟨min δ_circ δ_seg, lt_min hδ_circ hδ_seg, fun s hs0 hs_lt ↦ ?_⟩
  obtain ⟨_, _, _, hcirc_eq⟩ := hcirc s hs0 (hs_lt.trans_le (min_le_left _ _))
  obtain ⟨hrs, hsw0, hslit_s, hann_s, hlin_s⟩ := hseg s hs0 (hs_lt.trans_le (min_le_right _ _))
  refine ⟨hrs, hsw0, hslit_s, hann_s, hlin_s, ?_⟩
  have hnot_0 : ∀ t ∈ Ioo (0 : ℝ) 1, γ₀ t ∉ Hyperelliptic.spiralBranchCuts (cuspNormRoots a) :=
    fun t ht ↦ Hyperelliptic.notMem_spiralBranchCuts_of_norm_mem_Ioo hr0 m (by
      rw [hγ₀_norm t (Ioo_subset_Icc_self ht), cuspNormRoots_succ a ⟨2 * m.val, by omega⟩,
        cuspNormRoots_succ a ⟨2 * m.val + 1, by omega⟩]
      exact ⟨by nlinarith [ht.1, hw₀_lt], by nlinarith [ht.2, hw₀_lt]⟩)
  have hnot_s : ∀ t ∈ Ioo (0 : ℝ) 1,
      γ₀ t + s ∉ Hyperelliptic.spiralBranchCuts (cuspIShiftedRoots a s) := fun t ht ↦ by
    refine Hyperelliptic.notMem_spiralBranchCuts_of_norm_mem_Ioo hrs ⟨m.val + 1, by omega⟩ ?_
    have h1 : cuspIShiftedRoots a s ⟨2 * (m.val + 1) + 1, by omega⟩ = w₀ + s := by
      have e : (⟨2 * (m.val + 1) + 1, by omega⟩ : Fin (2 * g + 1)) =
          ⟨(⟨2 * m.val, by omega⟩ : Fin (2 * g - 2)).val + 3, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [e, cuspIShiftedRoots_add_three]
    have h2 : cuspIShiftedRoots a s ⟨2 * (m.val + 1) + 2, by omega⟩ = w₁ + s := by
      have e : (⟨2 * (m.val + 1) + 2, by omega⟩ : Fin (2 * g + 1)) =
          ⟨(⟨2 * m.val + 1, by omega⟩ : Fin (2 * g - 2)).val + 3, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [e, cuspIShiftedRoots_add_three]
    rw [h1, h2]; exact hann_s t ht
  have hden_ne : ∀ t ∈ Ioo (0 : ℝ) 1,
      γ₀ t * (1 - s ^ 2 / (γ₀ t) ^ 2) ^ ((1 : ℂ) / 2) *
        Hyperelliptic.spiralSqrt 1 (cuspNormRoots a) (γ₀ t) ≠ 0 := fun t ht ↦
    have hge := hγ₀_ge t (Ioo_subset_Icc_self ht)
    mul_ne_zero (mul_ne_zero (norm_pos_iff.mp (hw₀_pos.trans_le hge))
      (one_sub_sq_div_cpow_ne_zero (hw₀_pos.trans_le hge) (hsw0.trans_le (by linarith))))
      (Hyperelliptic.spiralSqrt_ne_zero one_ne_zero hr0 (hnot_0 t ht))
  let q : ℝ → ℂ := fun t ↦ Hyperelliptic.spiralSqrt 1 (cuspIShiftedRoots a s) (γ₀ t + s) /
    (γ₀ t * (1 - s ^ 2 / (γ₀ t) ^ 2) ^ ((1 : ℂ) / 2) *
      Hyperelliptic.spiralSqrt 1 (cuspNormRoots a) (γ₀ t))
  have hq_sq : ∀ t ∈ Ioo (0 : ℝ) 1, q t ^ 2 = 1 := fun t ht ↦ by
    have hne0 : γ₀ t ≠ 0 := norm_pos_iff.mp (hw₀_pos.trans_le (hγ₀_ge t (Ioo_subset_Icc_self ht)))
    have hev := evalPoly_cuspIShiftedRoots_add hg a s hne0
    simp only [Hyperelliptic.evalPoly_def] at hev
    have hden_sq_ne : (γ₀ t) ^ 2 * (1 - s ^ 2 / (γ₀ t) ^ 2) *
        (1 * ∏ k, (γ₀ t - cuspNormRoots a k)) ≠ 0 := by
      have h2 := pow_ne_zero 2 (hden_ne t ht)
      rwa [mul_pow, mul_pow, Hyperelliptic.spiralSqrt_sq 1 hr0 (hnot_0 t ht),
        show ((1 - s ^ 2 / (γ₀ t) ^ 2) ^ ((1 : ℂ) / 2)) ^ 2 = 1 - s ^ 2 / (γ₀ t) ^ 2 from
          cuspISqrt_sq _] at h2
    dsimp only [q]
    rw [div_pow, mul_pow, mul_pow, Hyperelliptic.spiralSqrt_sq 1 hrs (hnot_s t ht),
      Hyperelliptic.spiralSqrt_sq 1 hr0 (hnot_0 t ht),
      show ((1 - s ^ 2 / (γ₀ t) ^ 2) ^ ((1 : ℂ) / 2)) ^ 2 = 1 - s ^ 2 / (γ₀ t) ^ 2 from
        cuspISqrt_sq _, hev, div_self hden_sq_ne]
  have hq_cont : ContinuousOn q (Ioo 0 1) := fun t ht ↦ by
    have hge := hγ₀_ge t (Ioo_subset_Icc_self ht)
    have hne0 : γ₀ t ≠ 0 := norm_pos_iff.mp (hw₀_pos.trans_le hge)
    have hlt_sq : ‖s ^ 2 / (γ₀ t) ^ 2‖ < 1 := by
      rw [norm_div, norm_pow, norm_pow, div_lt_one (sq_pos_of_pos (hw₀_pos.trans_le hge))]
      have : ‖s‖ < ‖γ₀ t‖ / 2 :=
        hsw0.trans_le (by linarith); nlinarith [norm_nonneg s, hw₀_pos, hge]
    have hnum := (Hyperelliptic.differentiableAt_spiralSqrt 1 (cuspIShiftedRoots a s)
      (hnot_s t ht)).continuousAt.comp (f := fun u : ℝ ↦ γ₀ u + s)
      ((Hyperelliptic.continuous_spiralSeg _ _).add continuous_const).continuousAt
    have hcp : ContinuousAt (fun u : ℝ ↦ (1 - s ^ 2 / (γ₀ u) ^ 2) ^ ((1 : ℂ) / 2)) t :=
      ((hasDerivAt_id _).cpow_const
        (one_sub_mem_slitPlane_of_norm_lt_one hlt_sq)).differentiableAt.continuousAt.comp
        (f := fun u : ℝ ↦ 1 - s ^ 2 / (γ₀ u) ^ 2)
        (continuousAt_const.sub (continuousAt_const.div
          ((Hyperelliptic.continuous_spiralSeg _ _).continuousAt.pow 2) (pow_ne_zero 2 hne0)))
    have hy0 := (Hyperelliptic.differentiableAt_spiralSqrt 1 (cuspNormRoots a)
      (hnot_0 t ht)).continuousAt.comp (f :=
        γ₀) (Hyperelliptic.continuous_spiralSeg _ _).continuousAt
    exact (hnum.div (((Hyperelliptic.continuous_spiralSeg _ _).continuousAt.mul hcp).mul hy0)
      (hden_ne t ht)).continuousWithinAt
  have hhalf_mem : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hR_half : ‖γ₀ (1 / 2 : ℝ)‖ = Hyperelliptic.midRadius (cuspNormRoots a) m := by
    rw [hγ₀_norm (1 / 2 : ℝ) (Ioo_subset_Icc_self hhalf_mem), Hyperelliptic.midRadius_def,
      cuspNormRoots_succ a ⟨2 * m.val, by omega⟩, cuspNormRoots_succ a ⟨2 * m.val + 1, by omega⟩]
    ring
  have hq_half : q (1 / 2 : ℝ) = 1 := by
    dsimp only [q]; rw [hcirc_eq (γ₀ (1 / 2 : ℝ)) hR_half, div_self (hden_ne (1 / 2 : ℝ) hhalf_mem)]
  have hq_all := eq_one_of_isPreconnected_sq_eq_one isPreconnected_Ioo
    hq_cont hq_sq hhalf_mem hq_half
  exact fun t ht ↦ (div_eq_one_iff_eq (hden_ne t ht)).mp (hq_all t ht)

/-- Homotopy identity on a vertical strip `S = {ζ | a < ζ.re ∧ ζ.re < b}` for two `C¹` curves
`α, β` on `[ε, 1 - ε]` taking values in `S`. -/
private lemma integral_homotopy_strip_eps {a b ε : ℝ} (hε2 : ε < 1 / 2)
    {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G {ζ : ℂ | a < ζ.re ∧ ζ.re < b})
    {α α' β β' : ℝ → ℂ}
    (hα_d : ∀ t ∈ Icc ε (1 - ε), HasDerivAt α (α' t) t)
    (hβ_d : ∀ t ∈ Icc ε (1 - ε), HasDerivAt β (β' t) t)
    (hα'_c : ContinuousOn α' (Icc ε (1 - ε))) (hβ'_c : ContinuousOn β' (Icc ε (1 - ε)))
    (hα_S : ∀ t ∈ Icc ε (1 - ε), a < (α t).re ∧ (α t).re < b)
    (hβ_S : ∀ t ∈ Icc ε (1 - ε), a < (β t).re ∧ (β t).re < b) :
    (∫ t in ε..(1 - ε), G (β t) * β' t) - (∫ t in ε..(1 - ε), G (α t) * α' t) =
      (∫ u in (0 : ℝ)..1, G ((1 - (u : ℂ)) * α (1 - ε) + (u : ℂ) * β (1 - ε)) *
          (β (1 - ε) - α (1 - ε))) -
      (∫ u in (0 : ℝ)..1, G ((1 - (u : ℂ)) * α ε + (u : ℂ) * β ε) * (β ε - α ε)) := by
  have hle : ε ≤ 1 - ε := by linarith
  let S : Set ℂ := {ζ : ℂ | a < ζ.re ∧ ζ.re < b}
  have hS_open : IsOpen S :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hα_c : ContinuousOn α (Icc ε (1 - ε)) :=
    fun t ht ↦ (hα_d t ht).continuousAt.continuousWithinAt
  have hβ_c : ContinuousOn β (Icc ε (1 - ε)) :=
    fun t ht ↦ (hβ_d t ht).continuousAt.continuousWithinAt
  let L : ℝ → ℝ → ℂ := fun u t ↦ (1 - (u : ℂ)) * α t + (u : ℂ) * β t
  let Lt : ℝ → ℝ → ℂ := fun u t ↦ (1 - (u : ℂ)) * α' t + (u : ℂ) * β' t
  let g : ℝ → ℝ → ℂ := fun u t ↦ G (L u t) * Lt u t
  let g' : ℝ → ℝ → ℂ := fun u t ↦
    deriv G (L u t) * (β t - α t) * Lt u t + G (L u t) * (β' t - α' t)
  let K : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc ε (1 - ε)
  have hL_S : ∀ p ∈ K, L p.1 p.2 ∈ S := fun p hp ↦ by
    have h1 := hα_S p.2 hp.2; have h2 := hβ_S p.2 hp.2
    have hre : (L p.1 p.2).re = (1 - p.1) * (α p.2).re + p.1 * (β p.2).re := by
      dsimp only [L]
      simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
        Complex.sub_im, Complex.one_im, Complex.ofReal_im, sub_self, zero_mul, sub_zero]
    exact ⟨by rw [hre]; exact convex_lt_of_lt hp.1 h1.1 h2.1,
      by rw [hre]; exact convex_gt_of_gt hp.1 h1.2 h2.2⟩
  have hsnd : Set.MapsTo Prod.snd K (Icc ε (1 - ε)) := fun _ hp ↦ hp.2
  have hL_c : ContinuousOn (fun p : ℝ × ℝ ↦ L p.1 p.2) K :=
    ((continuousOn_const.sub (Complex.continuous_ofReal.comp continuous_fst).continuousOn).mul
      (hα_c.comp continuous_snd.continuousOn hsnd)).add
      ((Complex.continuous_ofReal.comp continuous_fst).continuousOn.mul
        (hβ_c.comp continuous_snd.continuousOn hsnd))
  have hLt_c : ContinuousOn (fun p : ℝ × ℝ ↦ Lt p.1 p.2) K :=
    ((continuousOn_const.sub (Complex.continuous_ofReal.comp continuous_fst).continuousOn).mul
      (hα'_c.comp continuous_snd.continuousOn hsnd)).add
      ((Complex.continuous_ofReal.comp continuous_fst).continuousOn.mul
        (hβ'_c.comp continuous_snd.continuousOn hsnd))
  have hg_c : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) K :=
    (hG.continuousOn.comp hL_c hL_S).mul hLt_c
  have hg'_c : ContinuousOn (fun p : ℝ × ℝ ↦ g' p.1 p.2) K :=
    ((((hG.deriv hS_open).continuousOn.comp hL_c hL_S).mul
      ((hβ_c.comp continuous_snd.continuousOn hsnd).sub
        (hα_c.comp continuous_snd.continuousOn hsnd))).mul hLt_c).add
      ((hG.continuousOn.comp hL_c hL_S).mul
        ((hβ'_c.comp continuous_snd.continuousOn hsnd).sub
          (hα'_c.comp continuous_snd.continuousOn hsnd)))
  obtain ⟨hI_c, hI_d0⟩ := parametric_integral_deriv_compact hle hg_c hg'_c fun u hu t ht ↦ by
    have htc := Ioc_subset_Icc_self ht
    have hdG : HasDerivAt G (deriv G (L u t)) (L u t) :=
      (hG.differentiableAt (hS_open.mem_nhds (hL_S (u, t) ⟨Ioo_subset_Icc_self hu,
        htc⟩))).hasDerivAt
    have hdL : HasDerivAt (fun w : ℝ ↦ L w t) (β t - α t) u := by
      have h1 := ((hasDerivAt_const u (1 : ℂ)).fun_sub
        (Complex.ofRealCLM.hasDerivAt (x := u))).mul_const (α t)
      refine (h1.fun_add ((Complex.ofRealCLM.hasDerivAt (x := u)).mul_const (β t))).congr_deriv ?_
      simp [Complex.ofRealCLM_apply]; ring
    have hdLt : HasDerivAt (fun w : ℝ ↦ Lt w t) (β' t - α' t) u := by
      have h1 := ((hasDerivAt_const u (1 : ℂ)).fun_sub
        (Complex.ofRealCLM.hasDerivAt (x := u))).mul_const (α' t)
      refine (h1.fun_add ((Complex.ofRealCLM.hasDerivAt (x := u)).mul_const (β' t))).congr_deriv ?_
      simp [Complex.ofRealCLM_apply]; ring
    refine ((hdG.scomp u hdL).fun_mul hdLt).congr_deriv ?_
    dsimp only [Function.comp_def, g']; simp only [smul_eq_mul]; ring
  let rhs : ℝ → ℂ := fun u ↦ G (L u (1 - ε)) * (β (1 - ε) - α (1 - ε)) - G (L u ε) * (β ε - α ε)
  have hI_d : ∀ u ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun v : ℝ ↦ ∫ t in ε..(1 - ε), g v t) (rhs u) u := fun u hu ↦ by
    have hftc_t : (∫ t in ε..(1 - ε), g' u t) = rhs u := by
      have hLu_c : ContinuousOn (fun t : ℝ ↦ L u t) (Icc ε (1 - ε)) :=
        (continuousOn_const.mul hα_c).add (continuousOn_const.mul hβ_c)
      have hH_c : ContinuousOn (fun t ↦ G (L u t) * (β t - α t)) (Icc ε (1 - ε)) :=
        (hG.continuousOn.comp hLu_c fun t ht ↦ hL_S (u, t) ⟨Ioo_subset_Icc_self hu, ht⟩).mul
          (hβ_c.sub hα_c)
      have hH_d : ∀ t ∈ Ioo ε (1 - ε),
          HasDerivAt (fun s ↦ G (L u s) * (β s - α s)) (g' u t) t := fun t ht ↦ by
        have htc := Ioo_subset_Icc_self ht
        have hdG : HasDerivAt G (deriv G (L u t)) (L u t) :=
          (hG.differentiableAt (hS_open.mem_nhds
            (hL_S (u, t) ⟨Ioo_subset_Icc_self hu, htc⟩))).hasDerivAt
        have hdL : HasDerivAt (fun s : ℝ ↦ L u s) (Lt u t) t :=
          ((hα_d t htc).const_mul (1 - (u : ℂ))).fun_add ((hβ_d t htc).const_mul (u : ℂ))
        refine ((hdG.scomp t hdL).fun_mul ((hβ_d t htc).fun_sub (hα_d t htc))).congr_deriv ?_
        dsimp only [Function.comp_def, g']; simp only [smul_eq_mul]; ring
      have hc' : ContinuousOn (fun t : ℝ ↦ g' u t) (Icc ε (1 - ε)) :=
        hg'_c.comp (f := fun t : ℝ ↦ (u, t)) (continuousOn_const.prodMk continuousOn_id)
          fun t ht ↦ ⟨Ioo_subset_Icc_self hu, ht⟩
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle hH_c hH_d
        (by rw [← uIcc_of_le hle] at hc'; exact hc'.intervalIntegrable)
    simpa only [hftc_t] using hI_d0 u hu
  have h1_c : ContinuousOn (fun u : ℝ ↦ G (L u (1 - ε)) * (β (1 - ε) - α (1 - ε))) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact (hG.continuousOn.comp
      (((continuousOn_const.sub Complex.continuous_ofReal.continuousOn).mul continuousOn_const).add
        (Complex.continuous_ofReal.continuousOn.mul continuousOn_const))
      fun u hu ↦ hL_S (u, 1 - ε) ⟨hu, right_mem_Icc.mpr hle⟩).mul continuousOn_const
  have h0_c : ContinuousOn (fun u : ℝ ↦ G (L u ε) * (β ε - α ε)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact (hG.continuousOn.comp
      (((continuousOn_const.sub Complex.continuous_ofReal.continuousOn).mul continuousOn_const).add
        (Complex.continuous_ofReal.continuousOn.mul continuousOn_const))
      fun u hu ↦ hL_S (u, ε) ⟨hu, left_mem_Icc.mpr hle⟩).mul continuousOn_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hI_c hI_d
    (h1_c.intervalIntegrable.sub h0_c.intervalIntegrable)
  rw [intervalIntegral.integral_sub h1_c.intervalIntegrable h0_c.intervalIntegrable] at hftc
  have hI1 : (∫ t in ε..(1 - ε), g 1 t) = ∫ t in ε..(1 - ε), G (β t) * β' t := by
    dsimp only [g, L, Lt]; simp
  have hI0 : (∫ t in ε..(1 - ε), g 0 t) = ∫ t in ε..(1 - ε), G (α t) * α' t := by
    dsimp only [g, L, Lt]; simp
  rw [← hI1, ← hI0]; exact hftc.symm

private lemma tendsto_integral_shrink_endpoints {f : ℝ → ℂ} (hf : IntervalIntegrable f volume 0 1) :
    Tendsto (fun ε : ℝ ↦ ∫ t in ε..(1 - ε), f t) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ t in (0 : ℝ)..1, f t)) := by
  have hc := intervalIntegral.continuousOn_primitive_interval' hf left_mem_uIcc
  have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds
  have h1_lim : Tendsto (fun ε : ℝ ↦ ∫ t in (0 : ℝ)..(1 - ε), f t) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ t in (0 : ℝ)..1, f t)) := (hc 1 right_mem_uIcc).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hid)
      (by filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
          rw [uIcc_of_le zero_le_one]; exact ⟨by linarith [hε.2], by linarith [hε.1]⟩))
  have h0_lim : Tendsto (fun ε : ℝ ↦ ∫ t in (0 : ℝ)..ε, f t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hmap : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝[uIcc 0 1] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hid
        (by filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
            rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self hε)
    simpa [Function.comp_def] using (hc 0 left_mem_uIcc).tendsto.comp hmap
  refine (by simpa using h1_lim.sub h0_lim :
    Tendsto (fun ε : ℝ ↦ (∫ t in (0 : ℝ)..(1 - ε), f t) - ∫ t in (0 : ℝ)..ε, f t)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in (0 : ℝ)..1, f t))).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε
  have h1 : IntervalIntegrable f volume 0 ε := hf.mono_set (uIcc_subset_uIcc left_mem_uIcc
    (by rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self hε))
  have h2 : IntervalIntegrable f volume ε (1 - ε) := hf.mono_set (uIcc_subset_uIcc
    (by rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self hε)
    (by rw [uIcc_of_le zero_le_one]; exact ⟨by linarith [hε.2], by linarith [hε.1]⟩))
  exact sub_eq_iff_eq_add'.mpr (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm

private lemma exists_other_root_dist {g : ℕ} {r : Fin (2 * g + 1) → ℂ}
    (hr : Hyperelliptic.IsOrderedModuli r) (k_s : Fin (2 * g)) :
    ∃ d > 0, ∀ w : ℂ, ‖r k_s.castSucc‖ < ‖w‖ → ‖w‖ < ‖r k_s.succ‖ →
      ∀ k : Fin (2 * g + 1), k ≠ k_s.castSucc → k ≠ k_s.succ → d ≤ ‖w - r k‖ := by
  let S_oth := Finset.univ.filter fun k : Fin (2 * g + 1) ↦ k ≠ k_s.castSucc ∧ k ≠ k_s.succ
  by_cases hne : S_oth.Nonempty
  · let dists : Finset ℝ := S_oth.image fun k ↦
      if k < k_s.castSucc then ‖r k_s.castSucc‖ - ‖r k‖ else ‖r k‖ - ‖r k_s.succ‖
    have hd_ne : dists.Nonempty := hne.image _
    refine ⟨dists.min' hd_ne, ?_, fun w hw0 hw1 k hk0 hk1 ↦ ?_⟩
    · change 0 < dists.min' hd_ne; rw [Finset.lt_min'_iff]; intro y hy
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
      have ⟨hk0, hk1⟩ := (Finset.mem_filter.mp hk).2
      split_ifs with hlt
      · have := hr hlt; dsimp only at this; linarith
      · have hgt : k_s.succ < k := by
          have : k_s.castSucc.val ≤ k.val := Nat.le_of_not_lt hlt
          have : k.val ≠ k_s.castSucc.val := fun h ↦ hk0 (Fin.ext h)
          have : k.val ≠ k_s.succ.val := fun h ↦ hk1 (Fin.ext h)
          change k_s.succ.val < k.val; simp only [Fin.val_castSucc, Fin.val_succ] at *; omega
        have := hr hgt; dsimp only at this; linarith
    · have hle := Finset.min'_le dists _ (Finset.mem_image.mpr
        ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk0, hk1⟩, rfl⟩)
      split_ifs at hle with hlt
      · have := norm_sub_norm_le w (r k); linarith
      · have := norm_sub_norm_le (r k) w; rw [norm_sub_rev] at this; linarith
  · exact ⟨1, one_pos, fun _ _ _ k hk0 hk1 ↦
      absurd ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk0, hk1⟩⟩ hne⟩

private lemma endpoint_strip_norm_bound {g : ℕ} {r : Fin (2 * g + 1) → ℂ}
    (hr : Hyperelliptic.IsOrderedModuli r) (m : Fin (g - 1)) (i : Fin g) (s : ℂ)
    {k_s : Fin (2 * g)} (hk_eq : k_s.val = 2 * (m.val + 1) + 1)
    {d_min c_min ε : ℝ} (hd_min : 0 < d_min) (hc_min : 0 < c_min) (hε : 0 < ε)
    (hoth : ∀ w : ℂ, ‖r k_s.castSucc‖ < ‖w‖ → ‖w‖ < ‖r k_s.succ‖ →
      ∀ k : Fin (2 * g + 1), k ≠ k_s.castSucc → k ≠ k_s.succ → d_min ≤ ‖w - r k‖)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0)
    (hlo : ‖r k_s.castSucc‖ < min ‖z₁‖ ‖z₂‖) (hhi : max ‖z₁‖ ‖z₂‖ < ‖r k_s.succ‖)
    (hsep : (c_min * ε ≤ min ‖z₁‖ ‖z₂‖ - ‖r k_s.castSucc‖ ∧ d_min ≤ ‖r k_s.succ‖ - max ‖z₁‖ ‖z₂‖) ∨
      (c_min * ε ≤ ‖r k_s.succ‖ - max ‖z₁‖ ‖z₂‖ ∧ d_min ≤ min ‖z₁‖ ‖z₂‖ - ‖r k_s.castSucc‖))
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    let ζ := (1 - (u : ℂ)) * Complex.log z₁ + (u : ℂ) * Complex.log z₂
    let w := Complex.exp ζ
    ‖((w - s) ^ i.val / Hyperelliptic.spiralSqrt 1 r w) * w‖ ≤
      ((‖r k_s.succ‖ + ‖s‖) ^ i.val * ‖r k_s.succ‖) / Real.sqrt (d_min ^ (2 * g) * c_min * ε) := by
  intro ζ w
  have hz₁_pos : 0 < ‖z₁‖ := norm_pos_iff.mpr hz₁; have hz₂_pos : 0 < ‖z₂‖ := norm_pos_iff.mpr hz₂
  have hre : ζ.re = (1 - u) * Real.log ‖z₁‖ + u * Real.log ‖z₂‖ := by
    dsimp only [ζ]
    simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
      Complex.sub_im, Complex.one_im, Complex.ofReal_im, sub_self, zero_mul, sub_zero,
        Complex.log_re]
  have hw_ge : min ‖z₁‖ ‖z₂‖ ≤ ‖w‖ := by
    have hm : 0 < min ‖z₁‖ ‖z₂‖ := lt_min hz₁_pos hz₂_pos
    rw [show ‖w‖ = Real.exp ζ.re from Complex.norm_exp ζ, ← Real.exp_log hm, Real.exp_le_exp, hre]
    have := Real.log_le_log hm (min_le_left ‖z₁‖ ‖z₂‖)
    have := Real.log_le_log hm (min_le_right ‖z₁‖ ‖z₂‖); nlinarith [hu.1, hu.2]
  have hw_le : ‖w‖ ≤ max ‖z₁‖ ‖z₂‖ := by
    have hm : 0 < max ‖z₁‖ ‖z₂‖ := lt_max_of_lt_left hz₁_pos
    rw [show ‖w‖ = Real.exp ζ.re from Complex.norm_exp ζ, ← Real.exp_log hm, Real.exp_le_exp, hre]
    have := Real.log_le_log hz₁_pos (le_max_left ‖z₁‖ ‖z₂‖)
    have := Real.log_le_log hz₂_pos (le_max_right ‖z₁‖ ‖z₂‖); nlinarith [hu.1, hu.2]
  have hw0 : ‖r k_s.castSucc‖ < ‖w‖ := hlo.trans_le hw_ge
  have hw1 : ‖w‖ < ‖r k_s.succ‖ := hw_le.trans_lt hhi
  have hnot : w ∉ Hyperelliptic.spiralBranchCuts r := by
    refine Hyperelliptic.notMem_spiralBranchCuts_of_norm_mem_Ioo hr ⟨m.val + 1, by omega⟩ ?_
    have e1 : (⟨2 * (m.val + 1) + 1, by omega⟩ : Fin (2 * g + 1)) = k_s.castSucc :=
      Fin.ext (by simp [Fin.val_castSucc, hk_eq])
    have e2 : (⟨2 * (m.val + 1) + 2, by omega⟩ : Fin (2 * g + 1)) = k_s.succ :=
      Fin.ext (by simp [Fin.val_succ, hk_eq])
    rw [e1, e2]; exact ⟨hw0, hw1⟩
  have hprod_lb : ∀ k₀ : Fin (2 * g + 1), c_min * ε ≤ ‖w - r k₀‖ →
      (∀ k : Fin (2 * g + 1), k ≠ k₀ → d_min ≤ ‖w - r k‖) →
      d_min ^ (2 * g) * c_min * ε ≤ ∏ k : Fin (2 * g + 1), ‖w - r k‖ := fun k₀ hk₀ hrest ↦ by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
    have hcard : (Finset.univ.erase k₀).card = 2 * g := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega
    have hpr : d_min ^ (2 * g) ≤ ∏ k ∈ Finset.univ.erase k₀, ‖w - r k‖ := by
      calc d_min ^ (2 * g) = ∏ _k ∈ Finset.univ.erase k₀, d_min := by rw [Finset.prod_const, hcard]
        _ ≤ ∏ k ∈ Finset.univ.erase k₀, ‖w - r k‖ := by
            gcongr with k hk; exact hrest k (Finset.mem_erase.mp hk).1
    have hmul := mul_le_mul hk₀ hpr (pow_nonneg hd_min.le _) (norm_nonneg _)
    linarith [show d_min ^ (2 * g) * c_min * ε = c_min * ε * d_min ^ (2 * g) by ring]
  have hpoly : d_min ^ (2 * g) * c_min * ε ≤ ‖Hyperelliptic.evalPoly 1 r w‖ := by
    rw [Hyperelliptic.norm_evalPoly, norm_one, one_mul]
    rcases hsep with ⟨hc, hd⟩ | ⟨hc, hd⟩
    · refine hprod_lb k_s.castSucc (by have := norm_sub_norm_le w (r k_s.castSucc); linarith)
        fun k hne0 ↦ ?_
      by_cases he1 : k = k_s.succ
      · subst he1; have := norm_sub_norm_le (r k_s.succ) w; rw [norm_sub_rev] at this; linarith
      · exact hoth w hw0 hw1 k hne0 he1
    · refine hprod_lb k_s.succ
        (by have := norm_sub_norm_le (r k_s.succ) w; rw [norm_sub_rev] at this; linarith)
        fun k hne1 ↦ ?_
      by_cases he0 : k = k_s.castSucc
      · subst he0; have := norm_sub_norm_le w (r k_s.castSucc); linarith
      · exact hoth w hw0 hw1 k he0 hne1
  have hsp_ge : Real.sqrt (d_min ^ (2 * g) * c_min * ε) ≤ ‖Hyperelliptic.spiralSqrt 1 r w‖ := by
    have hsq_n : ‖Hyperelliptic.spiralSqrt 1 r w‖ ^ 2 = ‖Hyperelliptic.evalPoly 1 r w‖ := by
      rw [← norm_pow, Hyperelliptic.spiralSqrt_sq 1 hr hnot, Hyperelliptic.evalPoly_def]
    rw [← Real.sqrt_sq (norm_nonneg _), hsq_n]; exact Real.sqrt_le_sqrt hpoly
  have hnum_le : ‖(w - s) ^ i.val‖ * ‖w‖ ≤ (‖r k_s.succ‖ + ‖s‖) ^ i.val * ‖r k_s.succ‖ := by
    rw [norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le w s).trans (by linarith)) _)
      hw1.le (norm_nonneg _) (pow_nonneg (by positivity) _)
  rw [norm_mul, norm_div, div_mul_eq_mul_div]
  exact div_le_div₀ (by positivity) hnum_le
    (Real.sqrt_pos.mpr (mul_pos (mul_pos (pow_pos hd_min _) hc_min) hε)) hsp_ge

/-- Homotopy equivalence of the odd-segment $B$-period integral along `γ_s` and along `γ₀ + s`. -/
private lemma outer_B_homotopy_eq_shifted {g : ℕ} {r : Fin (2 * g + 1) → ℂ}
    (hr : Hyperelliptic.IsOrderedModuli r) (m : Fin (g - 1)) (i : Fin g) (s : ℂ)
    {k_s : Fin (2 * g)} (hk_eq : k_s.val = 2 * (m.val + 1) + 1)
    {γ₀ γ₀' rhs_fn : ℝ → ℂ} (hγ₀_d : ∀ t : ℝ, HasDerivAt γ₀ (γ₀' t) t)
    (hγ₀'_c : Continuous γ₀') (hγ₀_0 : γ₀ 0 + s = r k_s.castSucc)
    (hγ₀_1 : γ₀ 1 + s = r k_s.succ)
    (hslit_s : ∀ t ∈ Icc (0 : ℝ) 1, γ₀ t + s ∈ Complex.slitPlane)
    (hann_s : ∀ t ∈ Ioo (0 : ℝ) 1,
      ‖r k_s.castSucc‖ < ‖γ₀ t + s‖ ∧ ‖γ₀ t + s‖ < ‖r k_s.succ‖)
    {c_lin η : ℝ} (hc_lin : 0 < c_lin) (hη : η ∈ Ioo (0 : ℝ) (1 / 2))
    (hlin_lo : ∀ t ∈ Icc (0 : ℝ) η, c_lin * t ≤ ‖γ₀ t + s‖ - ‖r k_s.castSucc‖)
    (hlin_hi : ∀ t ∈ Icc (1 - η) 1, c_lin * (1 - t) ≤ ‖r k_s.succ‖ - ‖γ₀ t + s‖)
    (hF_eq : ∀ t ∈ Ioo (0 : ℝ) 1,
      ((γ₀ t + s - s) ^ i.val / Hyperelliptic.spiralSqrt 1 r (γ₀ t + s)) * γ₀' t = rhs_fn t)
    (hint_s : IntervalIntegrable (fun t : ℝ ↦
      ((Hyperelliptic.spiralSeg r k_s t - s) ^ i.val /
        Hyperelliptic.spiralSqrt 1 r (Hyperelliptic.spiralSeg r k_s t)) *
        Hyperelliptic.spiralSegDeriv r k_s t) volume 0 1)
    (hint_rhs : IntervalIntegrable rhs_fn volume 0 1) :
    (∫ t in (0 : ℝ)..1,
      ((Hyperelliptic.spiralSeg r k_s t - s) ^ i.val /
        Hyperelliptic.spiralSqrt 1 r (Hyperelliptic.spiralSeg r k_s t)) *
        Hyperelliptic.spiralSegDeriv r k_s t) = ∫ t in (0 : ℝ)..1, rhs_fn t := by
  let γ_s := Hyperelliptic.spiralSeg r k_s
  let γ_s' := Hyperelliptic.spiralSegDeriv r k_s
  let F : ℂ → ℂ := fun w ↦ (w - s) ^ i.val / Hyperelliptic.spiralSqrt 1 r w
  have hw0_pos : 0 < ‖r k_s.castSucc‖ :=
    norm_pos_iff.mpr (Complex.slitPlane_ne_zero (hγ₀_0 ▸ hslit_s 0 (left_mem_Icc.mpr zero_le_one)))
  have hw0_lt : ‖r k_s.castSucc‖ < ‖r k_s.succ‖ := hr Fin.castSucc_lt_succ
  have hγs_norm : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ_s t‖ = (1 - t) * ‖r k_s.castSucc‖ + t * ‖r k_s.succ‖ :=
    fun t ht ↦ Hyperelliptic.norm_spiralSeg_eq r k_s ht
  have hγs_slit : ∀ t ∈ Icc (0 : ℝ) 1, γ_s t ∈ Complex.slitPlane := fun t ht ↦ by
    dsimp only [γ_s]; rw [spiralSeg_eq_segRaw k_s hw0_pos t]
    exact segRaw_mem_slitPlane (hγ₀_0 ▸ hslit_s 0 (left_mem_Icc.mpr zero_le_one))
      (hγ₀_1 ▸ hslit_s 1 (right_mem_Icc.mpr zero_le_one)) hw0_pos (hw0_pos.trans hw0_lt) ht
  let G : ℂ → ℂ := fun ζ ↦ F (Complex.exp ζ) * Complex.exp ζ
  let S : Set ℂ := {ζ : ℂ | Real.log ‖r k_s.castSucc‖ < ζ.re ∧ ζ.re < Real.log ‖r k_s.succ‖}
  have hG_diff : DifferentiableOn ℂ G S := fun ζ hζ ↦ by
    have hnot : Complex.exp ζ ∉ Hyperelliptic.spiralBranchCuts r := by
      refine Hyperelliptic.notMem_spiralBranchCuts_of_norm_mem_Ioo hr ⟨m.val + 1, by omega⟩ ?_
      have e1 : (⟨2 * (m.val + 1) + 1, by omega⟩ : Fin (2 * g + 1)) = k_s.castSucc :=
        Fin.ext (by simp [Fin.val_castSucc, hk_eq])
      have e2 : (⟨2 * (m.val + 1) + 2, by omega⟩ : Fin (2 * g + 1)) = k_s.succ :=
        Fin.ext (by simp [Fin.val_succ, hk_eq])
      rw [e1, e2, Complex.norm_exp]
      exact ⟨by rw [← Real.exp_log hw0_pos]; exact Real.exp_lt_exp.mpr hζ.1,
        by rw [← Real.exp_log (hw0_pos.trans hw0_lt)]; exact Real.exp_lt_exp.mpr hζ.2⟩
    have hdF : DifferentiableAt ℂ F (Complex.exp ζ) :=
      ((differentiableAt_id.sub (differentiableAt_const s)).pow i.val).div
        (Hyperelliptic.differentiableAt_spiralSqrt 1 r hnot)
        (Hyperelliptic.spiralSqrt_ne_zero one_ne_zero hr hnot)
    exact ((hdF.comp ζ Complex.differentiableAt_exp).mul
      Complex.differentiableAt_exp).differentiableWithinAt
  let α : ℝ → ℂ := fun t ↦ Complex.log (γ₀ t + s)
  let α' : ℝ → ℂ := fun t ↦ γ₀' t / (γ₀ t + s)
  let β : ℝ → ℂ := fun t ↦ Complex.log (γ_s t)
  let β' : ℝ → ℂ := fun t ↦ γ_s' t / γ_s t
  have hα_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt α (α' t) t := fun t ht ↦ by
    have h := (Complex.hasDerivAt_log (hslit_s t ht)).scomp t ((hγ₀_d t).add_const s)
    exact h.congr_deriv (by dsimp only [α']; simp only [smul_eq_mul, div_eq_mul_inv])
  have hβ_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt β (β' t) t := fun t ht ↦ by
    have h := (Complex.hasDerivAt_log (hγs_slit t ht)).scomp t
      (Hyperelliptic.hasDerivAt_spiralSeg r k_s t)
    exact h.congr_deriv (by dsimp only [β', γ_s, γ_s']; simp only [smul_eq_mul, div_eq_mul_inv])
  have hγ₀_c : Continuous (fun t : ℝ ↦ γ₀ t + s) :=
    (continuous_iff_continuousAt.mpr fun t ↦ (hγ₀_d t).continuousAt).add continuous_const
  have hα'_c : ContinuousOn α' (Icc 0 1) :=
    hγ₀'_c.continuousOn.div hγ₀_c.continuousOn fun t ht ↦ Complex.slitPlane_ne_zero (hslit_s t ht)
  have hβ'_c : ContinuousOn β' (Icc 0 1) :=
    (Hyperelliptic.continuous_spiralSegDeriv r k_s).continuousOn.div
      (Hyperelliptic.continuous_spiralSeg r k_s).continuousOn
      fun t ht ↦ Complex.slitPlane_ne_zero (hγs_slit t ht)
  obtain ⟨L₀, hL₀⟩ := (isCompact_Icc.image_of_continuousOn
    (hβ'_c.sub hα'_c)).isBounded.subset_closedBall 0
  set L : ℝ := max L₀ 0
  have hβα_diff_le : ∀ t ∈ Icc (0 : ℝ) 1, ‖β' t - α' t‖ ≤ L := fun t ht ↦
    (mem_closedBall_zero_iff.mp (hL₀ ⟨t, ht, rfl⟩)).trans (le_max_left _ _)
  have hβα_le_t : ∀ t ∈ Icc (0 : ℝ) 1, ‖β t - α t‖ ≤ L * t := fun t ht ↦ by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun u ↦ β u - α u)
      (f' := fun u ↦ β' u - α' u) (s := Icc 0 1)
      (fun u hu ↦ ((hβ_d u hu).sub (hα_d u hu)).hasDerivWithinAt) hβα_diff_le
      (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) ht
    simpa [α, β, γ_s, hγ₀_0, Hyperelliptic.spiralSeg_zero, Real.norm_eq_abs,
      abs_of_nonneg ht.1] using h
  have hβα_le_1t : ∀ t ∈ Icc (0 : ℝ) 1, ‖β t - α t‖ ≤ L * (1 - t) := fun t ht ↦ by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun u ↦ β u - α u)
      (f' := fun u ↦ β' u - α' u) (s := Icc 0 1)
      (fun u hu ↦ ((hβ_d u hu).sub (hα_d u hu)).hasDerivWithinAt) hβα_diff_le
      (convex_Icc 0 1) (right_mem_Icc.mpr zero_le_one) ht
    have h1 : β 1 - α 1 = 0 := by simp [α, β, γ_s, hγ₀_1, Hyperelliptic.spiralSeg_one]
    rw [h1, sub_zero, Real.norm_eq_abs, abs_of_nonpos (by linarith [ht.2]), neg_sub] at h; exact h
  obtain ⟨d_oth, hd_oth, hoth_ge⟩ := exists_other_root_dist hr k_s
  set midR : ℝ := (‖r k_s.castSucc‖ + ‖r k_s.succ‖) / 2
  have hmid_lo : ‖r k_s.castSucc‖ < midR := by dsimp only [midR]; linarith
  have hmid_hi : midR < ‖r k_s.succ‖ := by dsimp only [midR]; linarith
  obtain ⟨r_lo, hr_lo, hball_lo⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_id continuous_const)
    ‖γ₀ 0 + s‖ (by simpa [hγ₀_0] using hmid_lo)
  obtain ⟨δ_lo, hδ_lo, hlo_map⟩ := Metric.continuousAt_iff.mp (hγ₀_c.norm.continuousAt (x := 0))
    r_lo hr_lo
  obtain ⟨r_hi, hr_hi, hball_hi⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const continuous_id)
    ‖γ₀ 1 + s‖ (by simpa [hγ₀_1] using hmid_hi)
  obtain ⟨δ_hi, hδ_hi, hhi_map⟩ := Metric.continuousAt_iff.mp (hγ₀_c.norm.continuousAt (x := 1))
    r_hi hr_hi
  set ε₀ : ℝ := min η (min (1 / 4) (min δ_lo δ_hi))
  have hε₀_pos : 0 < ε₀ := lt_min hη.1 (lt_min (by norm_num) (lt_min hδ_lo hδ_hi))
  set c_min : ℝ := min c_lin (‖r k_s.succ‖ - ‖r k_s.castSucc‖)
  have hc_min : 0 < c_min := lt_min hc_lin (sub_pos.mpr hw0_lt)
  set d_min : ℝ := min d_oth ((‖r k_s.succ‖ - ‖r k_s.castSucc‖) / 2)
  have hd_min : 0 < d_min := lt_min hd_oth (half_pos (sub_pos.mpr hw0_lt))
  set M_num : ℝ := (‖r k_s.succ‖ + ‖s‖) ^ i.val * ‖r k_s.succ‖
  set D_sq : ℝ := d_min ^ (2 * g) * c_min
  have hD_sq : 0 < D_sq := mul_pos (pow_pos hd_min _) hc_min
  have hlim_sub := (tendsto_integral_shrink_endpoints hint_s).sub
    (tendsto_integral_shrink_endpoints hint_rhs)
  have hlim_zero : Tendsto (fun ε : ℝ ↦
      (∫ t in ε..(1 - ε), F (γ_s t) * γ_s' t) - (∫ t in ε..(1 - ε), rhs_fn t))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsqrt_lim : Tendsto (fun ε : ℝ ↦ 2 * (M_num * L / Real.sqrt D_sq) * Real.sqrt ε)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h0 : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa using h0.const_mul (2 * (M_num * L / Real.sqrt D_sq))
    refine squeeze_zero_norm' ?_ hsqrt_lim
    filter_upwards [Ioo_mem_nhdsGT hε₀_pos] with ε hε
    have hε' := hε.2; simp only [ε₀, lt_min_iff] at hε'
    obtain ⟨hε_η, hε_4, hε_dlo, hε_dhi⟩ := hε'
    have hε01 : ε ∈ Ioo (0 : ℝ) 1 := ⟨hε.1, by linarith⟩
    have h1ε01 : 1 - ε ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hε_4], by linarith [hε.1]⟩
    have hsub_cc : Icc ε (1 - ε) ⊆ Ioo (0 : ℝ) 1 :=
      fun t ht ↦ ⟨by linarith [ht.1, hε.1], by linarith [ht.2, hε.1]⟩
    have hhom := integral_homotopy_strip_eps (by linarith : ε < 1 / 2) hG_diff
      (fun t ht ↦ hα_d t (Ioo_subset_Icc_self (hsub_cc ht)))
      (fun t ht ↦ hβ_d t (Ioo_subset_Icc_self (hsub_cc ht)))
      (hα'_c.mono fun t ht ↦ Ioo_subset_Icc_self (hsub_cc ht))
      (hβ'_c.mono fun t ht ↦ Ioo_subset_Icc_self (hsub_cc ht))
      (fun t ht ↦ by
        have ha_ann := hann_s t (hsub_cc ht); rw [Complex.log_re]
        exact ⟨Real.log_lt_log hw0_pos ha_ann.1, Real.log_lt_log (hw0_pos.trans ha_ann.1) ha_ann.2⟩)
      (fun t ht ↦ by
        have ht0 := hsub_cc ht; rw [Complex.log_re, hγs_norm t (Ioo_subset_Icc_self ht0)]
        exact ⟨Real.log_lt_log hw0_pos (by nlinarith [ht0.1, hw0_lt]),
          Real.log_lt_log (by nlinarith [hw0_pos, hw0_lt, ht0.1, ht0.2])
            (by nlinarith [ht0.2, hw0_lt])⟩)
    have hβ_eq : (∫ t in ε..(1 - ε), F (γ_s t) * γ_s' t) = ∫ t in ε..(1 - ε), G (β t) * β' t :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le (by linarith)] at ht
        have hne := Complex.slitPlane_ne_zero (hγs_slit t (Ioo_subset_Icc_self (hsub_cc ht)))
        dsimp only [G, β, β']; rw [Complex.exp_log hne]; field_simp [hne]
    have hα_eq : (∫ t in ε..(1 - ε), rhs_fn t) = ∫ t in ε..(1 - ε), G (α t) * α' t :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le (by linarith)] at ht
        have hne := Complex.slitPlane_ne_zero (hslit_s t (Ioo_subset_Icc_self (hsub_cc ht)))
        rw [← hF_eq t (hsub_cc ht)]
        dsimp only [G, F, α, α']; rw [Complex.exp_log hne]; field_simp [hne]
    rw [Real.norm_of_nonneg (norm_nonneg _), hβ_eq, hα_eq, hhom]
    have hmul_sqrt : (M_num / Real.sqrt (D_sq * ε)) * (L * ε) =
        (M_num * L / Real.sqrt D_sq) * Real.sqrt ε := by
      rw [Real.sqrt_mul hD_sq.le, div_mul_eq_mul_div,
        div_eq_iff (mul_ne_zero (Real.sqrt_pos.mpr hD_sq).ne' (Real.sqrt_pos.mpr hε.1).ne')]
      calc M_num * (L * ε) = M_num * L * (Real.sqrt ε * Real.sqrt ε) := by
              rw [Real.mul_self_sqrt hε.1.le]; ring
        _ = M_num * L / Real.sqrt D_sq * Real.sqrt ε * (Real.sqrt D_sq * Real.sqrt ε) := by
              field_simp [(Real.sqrt_pos.mpr hD_sq).ne']
    have hoth' : ∀ w : ℂ, ‖r k_s.castSucc‖ < ‖w‖ → ‖w‖ < ‖r k_s.succ‖ →
        ∀ k : Fin (2 * g + 1), k ≠ k_s.castSucc → k ≠ k_s.succ → d_min ≤ ‖w - r k‖ :=
      fun w hw0 hw1 k hk0 hk1 ↦ (min_le_left _ _).trans (hoth_ge w hw0 hw1 k hk0 hk1)
    have hbd_end : ∀ t₀ : ℝ, t₀ ∈ Ioo (0 : ℝ) 1 → ‖β t₀ - α t₀‖ ≤ L * ε →
        ‖r k_s.castSucc‖ < min ‖γ₀ t₀ + s‖ ‖γ_s t₀‖ → max ‖γ₀ t₀ + s‖ ‖γ_s t₀‖ < ‖r k_s.succ‖ →
        ((c_min * ε ≤ min ‖γ₀ t₀ + s‖ ‖γ_s t₀‖ - ‖r k_s.castSucc‖ ∧
          d_min ≤ ‖r k_s.succ‖ - max ‖γ₀ t₀ + s‖ ‖γ_s t₀‖) ∨
         (c_min * ε ≤ ‖r k_s.succ‖ - max ‖γ₀ t₀ + s‖ ‖γ_s t₀‖ ∧
          d_min ≤ min ‖γ₀ t₀ + s‖ ‖γ_s t₀‖ - ‖r k_s.castSucc‖)) →
        ‖∫ u in (0 : ℝ)..1, G ((1 - (u : ℂ)) * α t₀ + (u : ℂ) * β t₀) * (β t₀ - α t₀)‖ ≤
          (M_num * L / Real.sqrt D_sq) * Real.sqrt ε := fun t₀ ht₀ hβα hlo hhi hsep ↦ by
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := (M_num * L / Real.sqrt D_sq) * Real.sqrt ε)
        (f := fun u : ℝ ↦ G ((1 - (u : ℂ)) * α t₀ + (u : ℂ) * β t₀) * (β t₀ - α t₀)) fun u hu ↦ by
          have hGb := endpoint_strip_norm_bound hr m i s hk_eq hd_min hc_min hε.1 hoth'
            (Complex.slitPlane_ne_zero (hslit_s t₀ (Ioo_subset_Icc_self ht₀)))
            (Complex.slitPlane_ne_zero (hγs_slit t₀ (Ioo_subset_Icc_self ht₀))) hlo hhi hsep
            (Ioc_subset_Icc_self (by rwa [uIoc_of_le zero_le_one] at hu))
          rw [norm_mul]
          exact (mul_le_mul hGb hβα (norm_nonneg _) (by positivity)).trans_eq hmul_sqrt
      simpa using hint
    have hmax0 : max ‖γ₀ ε + s‖ ‖γ_s ε‖ ≤ midR := max_le
      (le_of_lt (hball_lo (hlo_map (by simpa [Real.dist_eq, abs_of_pos hε.1] using hε_dlo))))
      (by rw [hγs_norm ε (Ioo_subset_Icc_self hε01)]; dsimp only [midR]; nlinarith [hw0_lt])
    have hi0 := hbd_end ε hε01 (hβα_le_t ε (Ioo_subset_Icc_self hε01))
      (lt_min (hann_s ε hε01).1
        (by rw [hγs_norm ε (Ioo_subset_Icc_self hε01)]; nlinarith [hε.1, hw0_lt]))
      (hmax0.trans_lt hmid_hi)
      (Or.inl ⟨by rw [le_sub_iff_add_le', le_min_iff]
                  exact ⟨by have := hlin_lo ε ⟨hε.1.le, hε_η.le⟩
                            have : c_min ≤ c_lin := min_le_left _ _; nlinarith [hε.1],
                         by rw [hγs_norm ε (Ioo_subset_Icc_self hε01)]
                            have : c_min ≤ ‖r k_s.succ‖ - ‖r k_s.castSucc‖ := min_le_right _ _
                            nlinarith [hε.1]⟩,
               by have : d_min ≤ (‖r k_s.succ‖ - ‖r k_s.castSucc‖) / 2 := min_le_right _ _
                  dsimp only [midR] at hmax0; linarith⟩)
    have hγs1ε : ‖γ_s (1 - ε)‖ = ε * ‖r k_s.castSucc‖ + (1 - ε) * ‖r k_s.succ‖ := by
      simpa [sub_sub_cancel] using hγs_norm (1 - ε) (Ioo_subset_Icc_self h1ε01)
    have hmin1 : midR ≤ min ‖γ₀ (1 - ε) + s‖ ‖γ_s (1 - ε)‖ := le_min
      (le_of_lt (hball_hi (hhi_map (by
        simpa [Real.dist_eq, abs_neg, abs_of_pos hε.1] using hε_dhi))))
      (by rw [hγs1ε]; dsimp only [midR]; nlinarith [hw0_lt])
    have hi1 := hbd_end (1 - ε) h1ε01
      (by simpa [sub_sub_cancel] using hβα_le_1t (1 - ε) (Ioo_subset_Icc_self h1ε01))
      (hmid_lo.trans_le hmin1)
      (max_lt (hann_s (1 - ε) h1ε01).2 (by rw [hγs1ε]; nlinarith [hε.1, hw0_lt]))
      (Or.inr ⟨by rw [le_sub_iff_add_le, ← le_sub_iff_add_le', max_le_iff]
                  exact ⟨by have := hlin_hi (1 - ε) ⟨by linarith [hε_η], by linarith [hε.1]⟩
                            rw [sub_sub_cancel] at this
                            have : c_min ≤ c_lin := min_le_left _ _; nlinarith [hε.1],
                         by rw [hγs1ε]
                            have : c_min ≤ ‖r k_s.succ‖ - ‖r k_s.castSucc‖ := min_le_right _ _
                            nlinarith [hε.1]⟩,
               by have : d_min ≤ (‖r k_s.succ‖ - ‖r k_s.castSucc‖) / 2 := min_le_right _ _
                  dsimp only [midR] at hmin1; linarith⟩)
    exact (norm_sub_le _ _).trans (by linarith)
  exact sub_eq_zero.mp (tendsto_nhds_unique hlim_sub hlim_zero)

private lemma cuspI_periodB_outer_col_bound {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsCuspOuterRoots a) (hslit : ∀ k, a k ∈ Complex.slitPlane) (m : Fin (g - 1))
    (i : Fin g) :
    let γ₀ := Hyperelliptic.spiralSeg (cuspNormRoots a) ⟨2 * m.val + 1, by omega⟩
    let γ₀' := Hyperelliptic.spiralSegDeriv (cuspNormRoots a) ⟨2 * m.val + 1, by omega⟩
    (fun s : ℂ ↦ cuspIB a s i ⟨m.val + 1, by omega⟩ -
        (-2 * ∫ t in (0 : ℝ)..1,
          (γ₀ t) ^ i.val / (γ₀ t * Hyperelliptic.spiralSqrt 1 (cuspNormRoots a) (γ₀ t)) * γ₀' t))
      =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ ^ 2 := by
  intro γ₀ γ₀'
  have hr0 := isOrderedModuli_cuspNormRoots ha
  let k₀ : Fin (2 * (g - 1)) := ⟨2 * m.val + 1, by omega⟩
  let k_s : Fin (2 * g) := ⟨2 * (m.val + 1) + 1, by omega⟩
  let w₀ := a ⟨2 * m.val, by omega⟩
  let w₁ := a ⟨2 * m.val + 1, by omega⟩
  obtain ⟨hw₀_pos, hw₀_lt, h0_norm, h1_norm⟩ := outer_seg_endpoints_props hg ha m
  have hγ₀_ge : ∀ t ∈ Icc (0 : ℝ) 1, ‖w₀‖ ≤ ‖γ₀ t‖ := fun t ht ↦ by
    dsimp only [γ₀]
    rw [Hyperelliptic.norm_spiralSeg_eq _ _ ht, h0_norm, h1_norm]; nlinarith [ht.1, ht.2, hw₀_lt]
  let base : ℝ → ℂ := fun t ↦
    (γ₀ t) ^ i.val / (γ₀ t * Hyperelliptic.spiralSqrt 1 (cuspNormRoots a) (γ₀ t)) * γ₀' t
  have hbase_int : IntervalIntegrable base volume 0 1 := by
    have hb0 := Hyperelliptic.intervalIntegrable_periodB one_ne_zero hr0 ⟨0, by omega⟩ m
    have hcont : ContinuousOn (fun t : ℝ ↦ (γ₀ t) ^ i.val / γ₀ t) (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]
      exact ((Hyperelliptic.continuous_spiralSeg _ _).continuousOn.pow i.val).div
        (Hyperelliptic.continuous_spiralSeg _ _).continuousOn
        fun t ht ↦ norm_pos_iff.mp (hw₀_pos.trans_le (hγ₀_ge t ht))
    refine (hb0.mul_continuousOn hcont).congr fun t _ ↦ ?_
    dsimp only [base, γ₀, γ₀']; rw [pow_zero]; ring
  obtain ⟨δ, hδ, hseg_fac⟩ := exists_spiralSqrt_cuspIShifted_outer_seg hg ha hslit m
  set C : ℝ := 2 * ((2 / ‖w₀‖ ^ 2) * ∫ t in (0 : ℝ)..1, ‖base t‖)
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hδ)] with s hs_ne hball
  obtain ⟨hrs, hsw0, hslit_s, hann_s, ⟨c_lin, hc_lin, η, hη, hlin_lo, hlin_hi⟩, hfac⟩ :=
    hseg_fac s (norm_pos_iff.mpr hs_ne) (mem_ball_zero_iff.mp hball)
  have hw_lt : ∀ t ∈ uIcc (0 : ℝ) 1, ‖s ^ 2 / (γ₀ t) ^ 2‖ ≤ 1 / 4 := fun t ht ↦ by
    have hge := hγ₀_ge t (by rwa [uIcc_of_le zero_le_one] at ht)
    rw [norm_div, norm_pow, norm_pow, div_le_iff₀ (sq_pos_of_pos (hw₀_pos.trans_le hge))]
    have : ‖s‖ < ‖γ₀ t‖ / 2 := hsw0.trans_le (by linarith); nlinarith [norm_nonneg s, hw₀_pos, hge]
  have hcp_cont : ContinuousOn (fun t : ℝ ↦ (1 - s ^ 2 / (γ₀ t) ^ 2) ^ (-(1 / 2 : ℂ)))
      (uIcc 0 1) := fun t ht ↦ by
    have hne0 : γ₀ t ≠ 0 :=
      norm_pos_iff.mp (hw₀_pos.trans_le (hγ₀_ge t (by rwa [uIcc_of_le zero_le_one] at ht)))
    exact (((hasDerivAt_id _).cpow_const (one_sub_mem_slitPlane_of_norm_lt_one
      ((hw_lt t ht).trans_lt (by norm_num)))).differentiableAt.continuousAt.comp
      (f := fun u : ℝ ↦ 1 - s ^ 2 / (γ₀ u) ^ 2)
      (continuousAt_const.sub (continuousAt_const.div
        ((Hyperelliptic.continuous_spiralSeg _ _).continuousAt.pow 2)
        (pow_ne_zero 2 hne0)))).continuousWithinAt
  have hint_prod : IntervalIntegrable
      (fun t : ℝ ↦ base t * (1 - s ^ 2 / (γ₀ t) ^ 2) ^ (-(1 / 2 : ℂ))) volume 0 1 :=
    hbase_int.mul_continuousOn hcp_cont
  have hB_eq : cuspIB a s i ⟨m.val + 1, by omega⟩ =
      -2 * ∫ t in (0 : ℝ)..1, base t * (1 - s ^ 2 / (γ₀ t) ^ 2) ^ (-(1 / 2 : ℂ)) := by
    let γ_s := Hyperelliptic.spiralSeg (cuspIShiftedRoots a s) k_s
    let γ_s' := Hyperelliptic.spiralSegDeriv (cuspIShiftedRoots a s) k_s
    have h0_sh : cuspIShiftedRoots a s k_s.castSucc = w₀ + s := by
      have e : k_s.castSucc = ⟨(⟨2 * m.val, by omega⟩ : Fin (2 * g - 2)).val + 3, by omega⟩ :=
        Fin.ext (by dsimp [k_s]; omega)
      rw [e, cuspIShiftedRoots_add_three]
    have h1_sh : cuspIShiftedRoots a s k_s.succ = w₁ + s := by
      have e : k_s.succ = ⟨(⟨2 * m.val + 1, by omega⟩ : Fin (2 * g - 2)).val + 3, by omega⟩ :=
        Fin.ext (by dsimp [k_s]; omega)
      rw [e, cuspIShiftedRoots_add_three]
    have hint_B : ∀ r : Fin g, IntervalIntegrable (fun t : ℝ ↦
        (γ_s t) ^ r.val / Hyperelliptic.spiralSqrt 1 (cuspIShiftedRoots a s) (γ_s t) * γ_s' t)
        volume 0 1 := fun r ↦
      Hyperelliptic.intervalIntegrable_periodB one_ne_zero hrs r ⟨m.val + 1, by omega⟩
    have hshift_eq : ∀ t : ℝ, ∑ r : Fin g, Hyperelliptic.shiftMatrix g s i r *
        ((γ_s t) ^ r.val / Hyperelliptic.spiralSqrt 1 (cuspIShiftedRoots a s) (γ_s t) * γ_s' t) =
        ((γ_s t - s) ^ i.val / Hyperelliptic.spiralSqrt 1 (cuspIShiftedRoots a s) (γ_s t)) *
          γ_s' t := fun t ↦ by
      have hsum : (∑ r : Fin g, Hyperelliptic.shiftMatrix g s i r * (γ_s t) ^ r.val) =
          (γ_s t - s) ^ i.val := by
        simpa [Matrix.mulVec, dotProduct, Hyperelliptic.monomialVec_apply] using
          congrFun (Hyperelliptic.shiftMatrix_mulVec_monomialVec g s (γ_s t)) i
      rw [← hsum, Finset.sum_div, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hint_s : IntervalIntegrable (fun t : ℝ ↦
        ((γ_s t - s) ^ i.val / Hyperelliptic.spiralSqrt 1 (cuspIShiftedRoots a s) (γ_s t)) *
          γ_s' t) volume 0 1 :=
      (intervalIntegrable_finset_sum_outer Finset.univ fun r _ ↦ (hint_B r).const_mul _).congr
        fun t _ ↦ hshift_eq t
    have hcusp : cuspIB a s i ⟨m.val + 1, by omega⟩ = -2 * ∫ t in (0 : ℝ)..1,
        ((γ_s t - s) ^ i.val / Hyperelliptic.spiralSqrt 1 (cuspIShiftedRoots a s) (γ_s t)) *
          γ_s' t := by
      rw [cuspIB_def, Matrix.mul_apply]
      have hrew : ∀ r : Fin g, Hyperelliptic.shiftMatrix g s i r *
          Hyperelliptic.periodB 1 (cuspIShiftedRoots a s) r ⟨m.val + 1, by omega⟩ =
          -2 * ∫ t in (0 : ℝ)..1, Hyperelliptic.shiftMatrix g s i r *
            ((γ_s t) ^ r.val / Hyperelliptic.spiralSqrt 1 (cuspIShiftedRoots a s) (γ_s t) *
              γ_s' t) := fun r ↦ by
        rw [Hyperelliptic.periodB_apply, intervalIntegral.integral_const_mul]; ring
      rw [Finset.sum_congr rfl fun r _ ↦ hrew r, ← Finset.mul_sum,
        ← intervalIntegral_finset_sum_outer Finset.univ fun r _ ↦ (hint_B r).const_mul _]
      congr 1; exact intervalIntegral.integral_congr fun t _ ↦ hshift_eq t
    rw [hcusp]; congr 1
    refine outer_B_homotopy_eq_shifted hrs m i s rfl (Hyperelliptic.hasDerivAt_spiralSeg _ k₀)
      (Hyperelliptic.continuous_spiralSegDeriv _ k₀)
      (by rw [Hyperelliptic.spiralSeg_zero, h0_norm, h0_sh])
      (by rw [Hyperelliptic.spiralSeg_one, h1_norm, h1_sh])
      hslit_s (by simpa only [h0_sh, h1_sh] using hann_s) hc_lin hη
      (by simpa only [h0_sh] using hlin_lo) (by simpa only [h1_sh] using hlin_hi) ?_
      hint_s hint_prod
    intro t ht
    have hge := hγ₀_ge t (Ioo_subset_Icc_self ht)
    have hne0 : γ₀ t ≠ 0 := norm_pos_iff.mp (hw₀_pos.trans_le hge)
    have hnot0 : γ₀ t ∉ Hyperelliptic.spiralBranchCuts (cuspNormRoots a) :=
      Hyperelliptic.notMem_spiralBranchCuts_of_norm_mem_Ioo hr0 m (by
        dsimp only [γ₀]
        rw [Hyperelliptic.norm_spiralSeg_eq _ _ (Ioo_subset_Icc_self ht), h0_norm, h1_norm,
          cuspNormRoots_succ a ⟨2 * m.val, by omega⟩,
          cuspNormRoots_succ a ⟨2 * m.val + 1, by omega⟩]
        exact ⟨by nlinarith [ht.1, hw₀_lt], by nlinarith [ht.2, hw₀_lt]⟩)
    have hy0_ne := Hyperelliptic.spiralSqrt_ne_zero one_ne_zero hr0 hnot0
    have hcp_ne := one_sub_sq_div_cpow_ne_zero (hw₀_pos.trans_le hge) (hsw0.trans_le (by linarith))
    dsimp only [base]; rw [add_sub_cancel_right, hfac t ht, cpow_neg_half_eq_inv_outer]
    dsimp only [γ₀, γ₀', k₀] at hne0 hy0_ne hcp_ne ⊢; field_simp [hne0, hy0_ne, hcp_ne]
  rw [hB_eq, ← mul_sub, ← intervalIntegral.integral_sub hint_prod hbase_int,
    norm_mul, norm_neg, Complex.norm_ofNat, Real.norm_of_nonneg (sq_nonneg _)]
  have hle := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (f := fun t ↦ base t * (1 - s ^ 2 / (γ₀ t) ^ 2) ^ (-(1 / 2 : ℂ)) - base t)
    (g := fun t ↦ ((2 / ‖w₀‖ ^ 2) * ‖s‖ ^ 2) * ‖base t‖) ?_ (hbase_int.norm.const_mul _)
  · rw [intervalIntegral.integral_const_mul] at hle
    exact (mul_le_mul_of_nonneg_left hle zero_le_two).trans_eq (by dsimp only [C]; ring)
  · refine Eventually.of_forall fun t ht ↦ ?_
    have hge := hγ₀_ge t (Ioc_subset_Icc_self ht)
    have hw_bd : ‖s ^ 2 / (γ₀ t) ^ 2‖ ≤ ‖s‖ ^ 2 / ‖w₀‖ ^ 2 := by
      rw [norm_div, norm_pow, norm_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hw₀_pos)
        (sq_le_sq.mpr (by rw [abs_of_pos hw₀_pos, abs_of_pos (hw₀_pos.trans_le hge)]; exact hge))
    have hw_le : ‖s ^ 2 / (γ₀ t) ^ 2‖ ≤ 1 / 2 :=
      (hw_lt t (by rw [uIcc_of_le zero_le_one]; exact Ioc_subset_Icc_self ht)).trans (by norm_num)
    have heq : base t * (1 - s ^ 2 / (γ₀ t) ^ 2) ^ (-(1 / 2 : ℂ)) - base t =
        base t * ((1 - s ^ 2 / (γ₀ t) ^ 2) ^ (-(1 / 2 : ℂ)) - 1) := by ring
    rw [heq, norm_mul, mul_comm ((2 / ‖w₀‖ ^ 2) * ‖s‖ ^ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc ‖(1 - s ^ 2 / (γ₀ t) ^ 2) ^ (-(1 / 2 : ℂ)) - 1‖
        ≤ 2 * ‖s ^ 2 / (γ₀ t) ^ 2‖ := norm_cpow_neg_half_sub_one_le hw_le
      _ ≤ 2 * (‖s‖ ^ 2 / ‖w₀‖ ^ 2) := mul_le_mul_of_nonneg_left hw_bd zero_le_two
      _ = (2 / ‖w₀‖ ^ 2) * ‖s‖ ^ 2 := by ring

/-- Row `0`, outer columns of `cuspIB`: `cuspIB a s 0 (m + 1) = cuspIB0Col a m + O(‖s‖²)`. -/
theorem cuspI_periodB_zero_succ_isBigO_s {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsCuspOuterRoots a) (hslit : ∀ k, a k ∈ Complex.slitPlane) (m : Fin (g - 1)) :
    (fun s : ℂ ↦ cuspIB a s ⟨0, by omega⟩ ⟨m.val + 1, by omega⟩ - cuspIB0Col a m)
      =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ ^ 2 :=
  (cuspI_periodB_outer_col_bound hg ha hslit m ⟨0, by omega⟩).congr'
    (Eventually.of_forall fun _ ↦ by rw [cuspIB0Col_def]; simp only [pow_zero, one_div])
    EventuallyEq.rfl

/-- Row `0`, outer columns of `cuspIB` in `λ`: `O(‖λ‖)` expansion around `cuspIB0Col a m`. -/
theorem cuspI_periodB_zero_succ_isBigO {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsCuspOuterRoots a) (hslit : ∀ k, a k ∈ Complex.slitPlane) (m : Fin (g - 1)) :
    (fun lam : ℂ ↦ cuspIB a (cuspISqrt lam) ⟨0, by omega⟩ ⟨m.val + 1, by omega⟩ - cuspIB0Col a m)
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ :=
  isBigO_comp_cuspISqrt_norm_sq (cuspI_periodB_zero_succ_isBigO_s hg ha hslit m)

/-- Lower-right block of `cuspIB`: `O(‖s‖²)` expansion around `periodB 1 (cuspNormRoots a)`. -/
theorem cuspI_periodB_succ_succ_isBigO_s {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsCuspOuterRoots a) (hslit : ∀ k, a k ∈ Complex.slitPlane) (i m : Fin (g - 1)) :
    (fun s : ℂ ↦ cuspIB a s ⟨i.val + 1, by omega⟩ ⟨m.val + 1, by omega⟩ -
        Hyperelliptic.periodB 1 (cuspNormRoots a) i m)
      =O[𝓝[≠] (0 : ℂ)] fun s : ℂ ↦ ‖s‖ ^ 2 := by
  have h := cuspI_periodB_outer_col_bound hg ha hslit m ⟨i.val + 1, by omega⟩
  have hr0 := isOrderedModuli_cuspNormRoots ha
  have hcongr : (-2 * ∫ t in (0 : ℝ)..1,
      (Hyperelliptic.spiralSeg (cuspNormRoots a) ⟨2 * m.val + 1, by omega⟩ t) ^ (i.val + 1) /
        (Hyperelliptic.spiralSeg (cuspNormRoots a) ⟨2 * m.val + 1, by omega⟩ t *
          Hyperelliptic.spiralSqrt 1 (cuspNormRoots a)
            (Hyperelliptic.spiralSeg (cuspNormRoots a) ⟨2 * m.val + 1, by omega⟩ t)) *
        Hyperelliptic.spiralSegDeriv (cuspNormRoots a) ⟨2 * m.val + 1, by omega⟩ t) =
      Hyperelliptic.periodB 1 (cuspNormRoots a) i m := by
    rw [Hyperelliptic.periodB_apply]; congr 1
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    have hgt0 : 0 < ‖Hyperelliptic.spiralSeg (cuspNormRoots a) ⟨2 * m.val + 1, by omega⟩ t‖ := by
      rw [Hyperelliptic.norm_spiralSeg_eq _ _ ht]
      exact convex_lt_of_lt ht
        (hr0.norm_pos_of_ne_zero (by intro h; have := congrArg Fin.val h; simp at this))
        (hr0.norm_pos_of_ne_zero (by intro h; have := congrArg Fin.val h; simp at this))
    rw [pow_succ]; field_simp [norm_pos_iff.mp hgt0]
  simpa [hcongr] using h

/-- Lower-right block of `cuspIB` in `λ`: `O(‖λ‖)` expansion around `periodB`. -/
theorem cuspI_periodB_succ_succ_isBigO {g : ℕ} (hg : 2 ≤ g) {a : Fin (2 * g - 2) → ℂ}
    (ha : IsCuspOuterRoots a) (hslit : ∀ k, a k ∈ Complex.slitPlane) (i m : Fin (g - 1)) :
    (fun lam : ℂ ↦ cuspIB a (cuspISqrt lam) ⟨i.val + 1, by omega⟩ ⟨m.val + 1, by omega⟩ -
        Hyperelliptic.periodB 1 (cuspNormRoots a) i m)
      =O[𝓝[≠] (0 : ℂ)] fun lam : ℂ ↦ ‖lam‖ :=
  isBigO_comp_cuspISqrt_norm_sq (cuspI_periodB_succ_succ_isBigO_s hg ha hslit i m)
end OuterPeriodB
end Papers.arxiv_2005_11826
end
