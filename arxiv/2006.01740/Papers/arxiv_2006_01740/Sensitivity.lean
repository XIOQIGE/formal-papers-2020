module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. N. Roul, K. Maity, S. Kar, M. Maiti,
   "Optimum Production for a heaped stock dependent breakable item through variational
   principle", arXiv:2006.01740v1, https://arxiv.org/abs/2006.01740v1. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2006_01740.Model1a

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact

/-!
# Breakability Sensitivity Analysis and Maximum Principle (`arXiv:2006.01740v1`, Sections 4–5)

Formalization under standard Lean axioms of the breakability sensitivity analysis in Section 4
(`Sensitivity Analysis`) and Section 5 (`Discussion`) of Roul, Maity, Kar, and Maiti
(`arXiv:2006.01740v1`):
- One-dimensional elliptic maximum principle `model1_maximum_principle_nonneg` ensuring
  non-negativity `x(t) \ge 0` on `[0, T]` when `x''(t) - b_1^2 x(t) \le 0` and `x(0) = x(T) = 0`.
- General breakability-rate monotonicity `model1a_profit_comparison_of_lt` and
  `model1a_optimal_profit_strictAnti_breakability`: for `0 < b_1^{(1)} < b_1^{(2)}`, increasing
  the stock-dependent breakability coefficient `b_1` strictly decreases the optimal total profit
  `J_{\max}`.

## Main declarations

- `model1_maximum_principle_nonneg`: non-negativity of `C^2` boundary-value solutions with
  non-positive elliptic forcing on `[0, T]`.
- `model1_integral_pos_of_strict_interior`: strict positivity of `∫_0^T y(t) dt` for a
  non-negative continuous trajectory strictly positive at an interior point.
- `model1a_profit_comparison_of_lt`: profit bound comparing any admissible trajectory at a higher
  breakability rate `b_1^{(2)}` against the optimal Model-1a profit at `b_1^{(1)} < b_1^{(2)}`.
- `model1a_optimal_profit_strictAnti_breakability`: strict decrease of optimal Model-1a profit
  under increasing breakability `b_1`.

## Source correspondence

- Section 4 (`Sensitivity Analysis`) and Section 5 (`Discussion`) in `PAPER_05_300617.tex`
  (`arXiv:2006.01740v1`).

## Formalization notes

No discrepancies in the qualitative monotonicity statements; numerical table discrepancies from
the closed-form profit formula are documented in `README.md` (`## Formalization Notes`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2006_01740

private theorem continuous_profitIntegrand_1a (P : ProductionInventoryProblem) {y v : ℝ → ℝ}
    (hy : Continuous y) (hv : Continuous v) :
    Continuous (fun t : ℝ ↦ profitIntegrand P t (y t) (v t)) := by
  have hfun : (fun t : ℝ ↦ profitIntegrand P t (y t) (v t)) = fun t : ℝ ↦
      P.p * (P.d1 + P.d2 * t + P.d3 * t ^ 2) - (P.a + P.b * t) * y t -
        (P.c10 * v t + devCost P + P.beta10 * (v t) ^ 2) -
        (P.s1 + P.s2 * v t) / P.T := by
    ext t
    rw [profitIntegrand_def, demand_def, holdingCost_def, totalProdCostRate_def,
      setupCostRate_def]
  rw [hfun]
  fun_prop

/-- One-dimensional elliptic maximum principle on `[0, T]`: if `y ∈ C^2` satisfies `y(0) = 0`,
`y(T) = 0`, and `y''(t) - b_1^2 y(t) ≤ 0` for all `t ∈ [0, T]` with `b_1 ≠ 0` and `0 ≤ T`, then
`0 ≤ y(t)` for all `t ∈ [0, T]`. -/
theorem model1_maximum_principle_nonneg (P : ProductionInventoryProblem)
    (hT : 0 ≤ P.T) (hb1 : P.b1 ≠ 0) {y : ℝ → ℝ} (hy : ContDiff ℝ 2 y)
    (hy0 : y 0 = 0) (hyT : y P.T = 0)
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) P.T, deriv (deriv y) t - P.b1 ^ 2 * y t ≤ 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) P.T, 0 ≤ y t := by
  rcases eq_or_lt_of_le hT with hT0 | hTpos
  · intro t ht
    rw [← hT0, Set.Icc_self, Set.mem_singleton_iff] at ht
    rw [ht, hy0]
  · obtain ⟨t₀, ht₀, hmin⟩ :=
      isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hT) hy.continuous.continuousOn
    suffices h0 : 0 ≤ y t₀ from fun t ht ↦ h0.trans (hmin ht)
    by_cases hleft : t₀ = 0
    · rw [hleft, hy0]
    by_cases hright : t₀ = P.T
    · rw [hright, hyT]
    have ht₀_ioo : t₀ ∈ Set.Ioo (0 : ℝ) P.T :=
      ⟨lt_of_le_of_ne ht₀.1 (Ne.symm hleft), lt_of_le_of_ne ht₀.2 hright⟩
    have hloc : IsLocalMin y t₀ := hmin.isLocalMin
      (Filter.mem_of_superset (Ioo_mem_nhds ht₀_ioo.1 ht₀_ioo.2) Set.Ioo_subset_Icc_self)
    have hd1 : deriv y t₀ = 0 := hloc.deriv_eq_zero
    have hd2 : 0 ≤ deriv (deriv y) t₀ := by
      by_contra hneg
      push Not at hneg
      have hy2 : HasDerivAt (deriv y) (deriv (deriv y) t₀) t₀ :=
        (hy.differentiable_deriv_two t₀).hasDerivAt
      have hsl : Filter.Tendsto (fun h ↦ h⁻¹ * (deriv y (t₀ + h) - deriv y t₀))
          (nhdsWithin 0 {0}ᶜ) (nhds (deriv (deriv y) t₀)) := by
        simpa [smul_eq_mul] using hy2.tendsto_slope_zero
      have hev : ∀ᶠ h in nhdsWithin (0 : ℝ) {0}ᶜ,
          h⁻¹ * (deriv y (t₀ + h) - deriv y t₀) < 0 :=
        hsl.eventually (gt_mem_nhds hneg)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ_pos, hδ⟩ := hev
      set ε : ℝ := min (δ / 2) ((P.T - t₀) / 2)
      have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr ht₀_ioo.2))
      have ht_gt : t₀ < t₀ + ε := lt_add_of_pos_right t₀ hε_pos
      have ht_ltT : t₀ + ε < P.T := by
        have : ε ≤ (P.T - t₀) / 2 := min_le_right _ _
        linarith
      have hy_diff : Differentiable ℝ y := (hy.of_le one_le_two).differentiable one_ne_zero
      have hderiv_neg : ∀ s ∈ Set.Ioc t₀ (t₀ + ε), deriv y s < 0 := by
        intro s hs
        have hs_sub_pos : 0 < s - t₀ := sub_pos.mpr hs.1
        have hs_dist : dist (s - t₀) 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hs_sub_pos]
          have : ε ≤ δ / 2 := min_le_left _ _
          linarith [hs.2]
        have hprod_neg : (s - t₀)⁻¹ * (deriv y (t₀ + (s - t₀)) - deriv y t₀) < 0 :=
          hδ hs_dist (ne_of_gt hs_sub_pos)
        rw [add_sub_cancel, hd1, sub_zero] at hprod_neg
        by_contra hge
        push Not at hge
        exact not_lt_of_ge (mul_nonneg (inv_nonneg.mpr hs_sub_pos.le) hge) hprod_neg
      have hint_pos : 0 < ∫ s in t₀..(t₀ + ε), -deriv y s :=
        intervalIntegral.integral_pos ht_gt
          (hy.of_le one_le_two).continuous_deriv_one.neg.continuousOn
          (fun s hs ↦ neg_nonneg.mpr (hderiv_neg s hs).le)
          ⟨t₀ + ε, Set.right_mem_Icc.mpr ht_gt.le,
            neg_pos.mpr (hderiv_neg (t₀ + ε) (Set.right_mem_Ioc.mpr ht_gt))⟩
      have hftc : ∫ s in t₀..(t₀ + ε), -deriv y s = -(y (t₀ + ε) - y t₀) := by
        rw [intervalIntegral.integral_neg,
          intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun s _ ↦ (hy_diff s).hasDerivAt)
            ((hy.of_le one_le_two).continuous_deriv_one.intervalIntegrable t₀ (t₀ + ε))]
      have ht_icc : t₀ + ε ∈ Set.Icc (0 : ℝ) P.T :=
        ⟨by linarith [ht₀.1], ht_ltT.le⟩
      linarith [show y t₀ ≤ y (t₀ + ε) from hmin ht_icc]
    have hode_t₀ := hf t₀ ht₀
    have hb2_pos : 0 < P.b1 ^ 2 := sq_pos_of_ne_zero hb1
    have hprod_nonneg : 0 ≤ P.b1 ^ 2 * y t₀ := by linarith
    exact nonneg_of_mul_nonneg_right hprod_nonneg hb2_pos

/-- Strict positivity of the cumulative stock integral `∫_0^T y(t) dt` for a continuous
non-negative trajectory `y` on `[0, T]` (`0 < T`) that is strictly positive at some point. -/
theorem model1_integral_pos_of_strict_interior {T : ℝ} (hT : 0 < T) {y : ℝ → ℝ}
    (hy_cont : Continuous y) (hy_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ y t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) T) (hyt₀ : 0 < y t₀) :
    0 < ∫ t in (0 : ℝ)..T, y t :=
  intervalIntegral.integral_pos hT hy_cont.continuousOn
    (fun t ht ↦ hy_nonneg t (Set.Ioc_subset_Icc_self ht)) ⟨t₀, ht₀, hyt₀⟩

/-- Breakability sensitivity comparison (Section 4): for `0 < b_1^{(1)} < b_1^{(2)}`,
`0 < \beta_{10}`, `0 ≤ T`, `0 ≤ c_{10} + s_2 / T`, and non-negative demand on `[0, T]`, any
admissible trajectory `(x_2, u_2)` at breakability `b_1^{(2)}` achieves at most the optimal
Model-1a profit at `b_1^{(1)}`, and strictly less whenever `∫_0^T x_2(t) dt > 0` and
`c_{10} + s_2 / T > 0`. -/
theorem model1a_profit_comparison_of_lt (P : ProductionInventoryProblem)
    {b1₁ b1₂ : ℝ} (hb1₁ : 0 < b1₁) (hlt : b1₁ < b1₂)
    (hbeta : 0 < P.beta10) (hT : 0 ≤ P.T)
    (hc : 0 ≤ P.c10 + P.s2 / P.T)
    (hd : ∀ t ∈ Set.Icc (0 : ℝ) P.T, 0 ≤ demand P t)
    {x2 u2 : ℝ → ℝ} (hadm : IsAdmissibleTrajectory { P with b1 := b1₂ } x2 u2) :
    let P1 : ProductionInventoryProblem := { P with b1 := b1₁ }
    let P2 : ProductionInventoryProblem := { P with b1 := b1₂ }
    profitFunctional P2 x2 u2 ≤ profitFunctional P1 (x1a P1) (u1a P1) ∧
      ((0 < ∫ t in (0 : ℝ)..P.T, x2 t ∧ 0 < P.c10 + P.s2 / P.T) →
        profitFunctional P2 x2 u2 < profitFunctional P1 (x1a P1) (u1a P1)) := by
  intro P1 P2
  obtain ⟨hx_cont, hx0, hxT, hbal_all⟩ := (isAdmissibleTrajectory_iff P2 x2 u2).mp hadm
  set δ : ℝ := b1₂ - b1₁
  have hδ : 0 < δ := sub_pos.mpr hlt
  let u1 : ℝ → ℝ := fun t ↦ deriv x2 t + demand P1 t + b1₁ * x2 t
  have hv1 : ∀ t ∈ Set.Icc (0 : ℝ) P1.T,
      deriv x2 t = u1 t - demand P1 t - breakability P1 (x2 t) := by
    intro t _
    rw [breakability_def]
    dsimp [u1, P1]
    ring
  have hopt := (model1a_global_optimality P1 hbeta hT hb1₁.ne' hx_cont hx0 hxT hv1).1
  have hx_cont0 : Continuous x2 := hx_cont.continuous
  have hx'_cont : Continuous (deriv x2) := hx_cont.continuous_deriv_one
  have hd_cont : Continuous (demand P) := by
    have hfun : demand P = fun t : ℝ ↦ P.d1 + P.d2 * t + P.d3 * t ^ 2 := funext (demand_def P)
    rw [hfun]
    fun_prop
  have hu1_cont : Continuous u1 := by
    have hfun : u1 = fun t : ℝ ↦ deriv x2 t + demand P t + b1₁ * x2 t := funext fun t ↦ by
      dsimp [u1, P1]
      rw [demand_def, demand_def]
    rw [hfun]
    exact (hx'_cont.add hd_cont).add (continuous_const.mul hx_cont0)
  have hu2_eq : ∀ t ∈ Set.Icc (0 : ℝ) P.T, u2 t = u1 t + δ * x2 t := by
    intro t ht
    obtain ⟨hbal, _, _⟩ := hbal_all t ht
    rw [breakability_def, demand_def] at hbal
    dsimp [u1, δ, P1, P2] at hbal ⊢
    rw [demand_def]
    linarith
  have hxd_ftc : ∫ t in (0 : ℝ)..P.T, 2 * δ * x2 t * deriv x2 t = 0 := by
    have hftc : ∫ t in (0 : ℝ)..P.T, 2 * δ * x2 t * deriv x2 t =
        δ * (x2 P.T) ^ 2 - δ * (x2 0) ^ 2 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ ↦ δ * (x2 t) ^ 2) (fun t _ ↦ ?_)
        (((continuous_const.mul hx_cont0).mul hx'_cont).intervalIntegrable 0 P.T)
      refine (((hx_cont.differentiable one_ne_zero t).hasDerivAt.pow 2).const_mul
        δ).congr_deriv ?_
      ring
    rw [hxT, hx0] at hftc
    linarith
  have hdiff_eq :
      profitFunctional P1 x2 u1 - profitFunctional P2 x2 u2 =
        (P.c10 + P.s2 / P.T) * δ * (∫ t in (0 : ℝ)..P.T, x2 t) +
          2 * P.beta10 * δ * (∫ t in (0 : ℝ)..P.T, x2 t * (demand P t + b1₁ * x2 t)) +
          P.beta10 * δ ^ 2 * (∫ t in (0 : ℝ)..P.T, (x2 t) ^ 2) := by
    let u2' : ℝ → ℝ := fun t ↦ u1 t + δ * x2 t
    have hcongr_u : profitFunctional P2 x2 u2 =
        ∫ t in (0 : ℝ)..P.T, profitIntegrand P2 t (x2 t) (u2' t) := by
      rw [profitFunctional_def]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hT] at ht
      dsimp [u2']
      rw [hu2_eq t ht]
    have hu2'_cont : Continuous u2' := hu1_cont.add (continuous_const.mul hx_cont0)
    have hcont1 := continuous_profitIntegrand_1a P1 hx_cont0 hu1_cont
    have hcont2 := continuous_profitIntegrand_1a P2 hx_cont0 hu2'_cont
    rw [profitFunctional_def, hcongr_u,
      ← intervalIntegral.integral_sub (hcont1.intervalIntegrable 0 P1.T)
        (hcont2.intervalIntegrable 0 P2.T)]
    have hpt : ∀ t : ℝ,
        profitIntegrand P1 t (x2 t) (u1 t) - profitIntegrand P2 t (x2 t) (u2' t) =
          ((P.c10 + P.s2 / P.T) * δ * x2 t +
            2 * P.beta10 * δ * (x2 t * (demand P t + b1₁ * x2 t)) +
            P.beta10 * δ ^ 2 * (x2 t) ^ 2) +
            P.beta10 * (2 * δ * x2 t * deriv x2 t) := by
      intro t
      dsimp [u2', u1]
      rw [profitIntegrand_def, profitIntegrand_def, totalProdCostRate_def,
        totalProdCostRate_def, setupCostRate_def, setupCostRate_def,
        holdingCost_def, holdingCost_def, devCost_def, devCost_def,
        demand_def, demand_def, demand_def]
      dsimp [P1, P2]
      ring
    have hcongr2 :
        (∫ t in (0 : ℝ)..P.T,
          (profitIntegrand P1 t (x2 t) (u1 t) - profitIntegrand P2 t (x2 t) (u2' t))) =
        ∫ t in (0 : ℝ)..P.T,
          (((P.c10 + P.s2 / P.T) * δ * x2 t +
            2 * P.beta10 * δ * (x2 t * (demand P t + b1₁ * x2 t)) +
            P.beta10 * δ ^ 2 * (x2 t) ^ 2) +
            P.beta10 * (2 * δ * x2 t * deriv x2 t)) :=
      intervalIntegral.integral_congr fun t _ ↦ hpt t
    have hi1 : IntervalIntegrable (fun t : ℝ ↦ (P.c10 + P.s2 / P.T) * δ * x2 t)
        MeasureTheory.volume 0 P.T :=
      (continuous_const.mul hx_cont0).intervalIntegrable 0 P.T
    have hi2 : IntervalIntegrable
        (fun t : ℝ ↦ 2 * P.beta10 * δ * (x2 t * (demand P t + b1₁ * x2 t)))
        MeasureTheory.volume 0 P.T :=
      (continuous_const.mul
        (hx_cont0.mul (hd_cont.add (continuous_const.mul hx_cont0)))).intervalIntegrable 0 P.T
    have hi3 : IntervalIntegrable (fun t : ℝ ↦ P.beta10 * δ ^ 2 * (x2 t) ^ 2)
        MeasureTheory.volume 0 P.T :=
      (continuous_const.mul (hx_cont0.pow 2)).intervalIntegrable 0 P.T
    have hi4 : IntervalIntegrable (fun t : ℝ ↦ P.beta10 * (2 * δ * x2 t * deriv x2 t))
        MeasureTheory.volume 0 P.T :=
      (continuous_const.mul ((continuous_const.mul hx_cont0).mul hx'_cont)).intervalIntegrable 0 P.T
    change (∫ t in (0 : ℝ)..P.T,
      (profitIntegrand P1 t (x2 t) (u1 t) - profitIntegrand P2 t (x2 t) (u2' t))) = _
    rw [hcongr2,
      intervalIntegral.integral_add ((hi1.add hi2).add hi3) hi4,
      intervalIntegral.integral_add (hi1.add hi2) hi3,
      intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      hxd_ftc, mul_zero, add_zero]
  have hint_x : 0 ≤ ∫ t in (0 : ℝ)..P.T, x2 t :=
    intervalIntegral.integral_nonneg hT fun t ht ↦ (hbal_all t ht).2.1
  have hint_xd : 0 ≤ ∫ t in (0 : ℝ)..P.T, x2 t * (demand P t + b1₁ * x2 t) :=
    intervalIntegral.integral_nonneg hT fun t ht ↦
      mul_nonneg (hbal_all t ht).2.1 (add_nonneg (hd t ht) (mul_nonneg hb1₁.le (hbal_all t ht).2.1))
  have hint_x2 : 0 ≤ ∫ t in (0 : ℝ)..P.T, (x2 t) ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall hT fun _ ↦ sq_nonneg _
  have ht1 : 0 ≤ (P.c10 + P.s2 / P.T) * δ * (∫ t in (0 : ℝ)..P.T, x2 t) :=
    mul_nonneg (mul_nonneg hc hδ.le) hint_x
  have ht2 : 0 ≤ 2 * P.beta10 * δ * (∫ t in (0 : ℝ)..P.T, x2 t * (demand P t + b1₁ * x2 t)) :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hbeta.le) hδ.le) hint_xd
  have ht3 : 0 ≤ P.beta10 * δ ^ 2 * (∫ t in (0 : ℝ)..P.T, (x2 t) ^ 2) :=
    mul_nonneg (mul_nonneg hbeta.le (sq_nonneg δ)) hint_x2
  refine ⟨by linarith, ?_⟩
  rintro ⟨hx_pos, hc_pos⟩
  have ht1_pos : 0 < (P.c10 + P.s2 / P.T) * δ * (∫ t in (0 : ℝ)..P.T, x2 t) :=
    mul_pos (mul_pos hc_pos hδ) hx_pos
  linarith

/-- Strict monotonicity of the optimal Model-1a profit with respect to the breakability rate
`b_1 > 0` (Section 4): if `0 < b_1^{(1)} < b_1^{(2)}` and the Model-1a optimal trajectory at
`b_1^{(2)}` is admissible with positive cumulative stock `∫_0^T x_{1a}(t) dt > 0`, then the
optimal profit at `b_1^{(2)}` is strictly smaller than the optimal profit at `b_1^{(1)}`. -/
theorem model1a_optimal_profit_strictAnti_breakability (P : ProductionInventoryProblem)
    {b1₁ b1₂ : ℝ} (hb1₁ : 0 < b1₁) (hlt : b1₁ < b1₂)
    (hbeta : 0 < P.beta10) (hT : 0 ≤ P.T)
    (hc : 0 < P.c10 + P.s2 / P.T)
    (hd : ∀ t ∈ Set.Icc (0 : ℝ) P.T, 0 ≤ demand P t)
    (hadm : IsAdmissibleTrajectory { P with b1 := b1₂ }
      (x1a { P with b1 := b1₂ }) (u1a { P with b1 := b1₂ }))
    (hx_pos : 0 < ∫ t in (0 : ℝ)..P.T, x1a { P with b1 := b1₂ } t) :
    let P1 : ProductionInventoryProblem := { P with b1 := b1₁ }
    let P2 : ProductionInventoryProblem := { P with b1 := b1₂ }
    profitFunctional P2 (x1a P2) (u1a P2) < profitFunctional P1 (x1a P1) (u1a P1) :=
  (model1a_profit_comparison_of_lt P hb1₁ hlt hbeta hT hc.le hd hadm).2 ⟨hx_pos, hc⟩

end Papers.arxiv_2006_01740
