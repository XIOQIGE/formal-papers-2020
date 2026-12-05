module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Karagodin, Mikhail Lifshits, "On the
   distribution of the last exit time over a slowly growing linear boundary for a Gaussian
   process", arXiv:2012.03222 (v1), https://arxiv.org/abs/2012.03222. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.ExtremeValue.StationaryGaussian
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2012_03222.BlockBounds
public import Papers.arxiv_2012_03222.Defs
public import Papers.arxiv_2012_03222.LaplaceSum
public import Papers.arxiv_2012_03222.SlepianBounds

import PaperLib.Probability.ExtremeValue.PickandsConstant
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.MeasureTheory.Measure.Real

/-! # Main Limit Theorem for the Last Exit Time of a Stationary Gaussian Process

This module completes the formalization of Theorem `\ref{t:main}` of Karagodin and Lifshits
(`arXiv:2012.03222`):

- `main_theorem_unit`: unit-scale last-exit limit theorem ($v = Q = 1$, `main.tex:229-320`),
  combining `tendsto_one_sub_eventE1` with the negligible error bounds
  `tendsto_eventE1_sub_eventE2`, `tendsto_eventE3_zero`, and `tendsto_eventE4_zero`.
- `main_theorem`: Theorem `\ref{t:main}` for arbitrary $v > 0$, $Q > 0$, and $\alpha \in (0, 2]$
  (`main.tex:198-212, 229-230`), proved via exact spatial and temporal rescaling and
  `scale_change_asymp`.
- `pickandsPrefactor_alpha_one` and `exists_ornsteinUhlenbeck_main_theorem`: concrete non-vacuity
  witness instantiating `main_theorem` on the stationary Ornstein--Uhlenbeck process for arbitrary
  $v > 0$ and $Q > 0$ with $\alpha = 1$ and $c = Q / \sqrt{2\pi}$.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2012_03222

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set Topology

public section

/-! ## Unit-Scale and General Main Limit Theorem -/

/-- Unit-scale last-exit limit theorem ($v = Q = 1$): the normalized last exit time converges in
distribution as $\varepsilon \to 0^+$ to the double-exponential law with prefactor
`pickandsPrefactor 1 α`. -/
theorem main_theorem_unit
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : ℝ → Ω → ℝ} {ρ : ℝ → ℝ}
    {α : ℝ} (hY : IsCenteredStationaryGaussianProcess Y P ρ)
    (hα0 : 0 < α) (hα2 : α ≤ 2)
    (hloc : HasLocalCovExpansion ρ 1 1 α) (hdec : HasLogCovDecay ρ) (r : ℝ) :
    Tendsto (fun ε ↦
        P.real {ω | (lastExitTime Y ε ω - scaleA α 1 ε) / scaleB 1 ε ≤ r})
      (𝓝[>] 0)
      (𝓝 (Real.exp (-(pickandsPrefactor 1 α * Real.exp (-r))))) := by
  have hcov0 : ρ 0 = 1 := by simpa using hloc.cov_zero hα0
  have hbd : ∀ t : ℝ, |ρ t| ≤ 1 := fun t ↦ (hY.abs_cov_le_cov_zero t).trans_eq hcov0
  let L : ℝ := Real.exp (-(pickandsPrefactor 1 α * Real.exp (-r)))
  have hE1 := tendsto_one_sub_eventE1 hY hloc hdec hα0 hα2 r
  have hE12 := tendsto_eventE1_sub_eventE2 hY hloc hdec hα0 hα2 r
  have hE3 := tendsto_eventE3_zero hY hloc hdec hα0 hα2 r
  have hE4 := tendsto_eventE4_zero hY hloc hdec hα0 hα2
  have hlo_lim : Tendsto (fun ε ↦
      (1 - P.real (eventE1 Y (ℓParam ρ ε) (sParam ε) (thresholdTau α 1 r ε)
        (cutoffSigma α 1 (RParam ρ) ε) ε)) -
      P.real (eventE3 Y (ℓParam ρ ε) (sParam ε) (thresholdTau α 1 r ε)
        (cutoffSigma α 1 (RParam ρ) ε) ε) -
      P.real (eventE4 Y (cutoffSigma α 1 (RParam ρ) ε) ε)) (𝓝[>] 0) (𝓝 L) := by
    simpa [L] using (hE1.sub hE3).sub hE4
  have hhi_lim : Tendsto (fun ε ↦
      (1 - P.real (eventE1 Y (ℓParam ρ ε) (sParam ε) (thresholdTau α 1 r ε)
        (cutoffSigma α 1 (RParam ρ) ε) ε)) +
      (P.real (eventE1 Y (ℓParam ρ ε) (sParam ε) (thresholdTau α 1 r ε)
        (cutoffSigma α 1 (RParam ρ) ε) ε) -
      P.real (eventE2 Y (ℓParam ρ ε) (sParam ε) (thresholdTau α 1 r ε)
        (cutoffSigma α 1 (RParam ρ) ε) ε))) (𝓝[>] 0) (𝓝 L) := by
    simpa [L] using hE1.add hE12
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, eventually_scaleB_pos zero_lt_one,
      eventually_thresholdTau_pos α zero_lt_one r, eventually_ℓParam_pos ρ, eventually_sParam_pos,
      (tendsto_RParam_atTop hdec hbd).eventually (eventually_gt_atTop r)] with
      ε hε hB hτ hℓ hs hRr
    have hτσ : thresholdTau α 1 r ε < cutoffSigma α 1 (RParam ρ) ε := by
      rw [thresholdTau_apply, cutoffSigma_apply]; nlinarith
    have hset :
        {ω | (lastExitTime Y ε ω - scaleA α 1 ε) / scaleB 1 ε ≤ r} =
          {ω | lastExitTime Y ε ω ≤ thresholdTau α 1 r ε} := by
      ext ω; exact div_sub_scaleA_le_iff hB
    rw [hset, measureReal_lastExitTime_le_eq_one_sub hY hloc hdec hα0 hα2 hε hτ.le,
      ← measureReal_lastExitTime_gt_eq hY hloc hdec hα0 hα2 hε hτ.le]
    linarith [measureReal_lastExitTime_gt_le_E1_E3_E4 hY hloc hdec hα0 hα2 hε hτ.le hℓ hs hτσ]
  · filter_upwards [self_mem_nhdsWithin, eventually_scaleB_pos zero_lt_one,
      eventually_thresholdTau_pos α zero_lt_one r, eventually_ℓParam_pos ρ, eventually_sParam_pos]
      with ε hε hB hτ hℓ hs
    have hset :
        {ω | (lastExitTime Y ε ω - scaleA α 1 ε) / scaleB 1 ε ≤ r} =
          {ω | lastExitTime Y ε ω ≤ thresholdTau α 1 r ε} := by
      ext ω; exact div_sub_scaleA_le_iff hB
    rw [hset, measureReal_lastExitTime_le_eq_one_sub hY hloc hdec hα0 hα2 hε hτ.le,
      ← measureReal_lastExitTime_gt_eq hY hloc hdec hα0 hα2 hε hτ.le]
    linarith [measureReal_eventE2_le_lastExitTime_gt hY hloc hdec hα0 hα2 hε hτ.le hℓ hs
      (σ := cutoffSigma α 1 (RParam ρ) ε)]

/-- **Main Gumbel limit theorem for the last exit time**: for any centered stationary Gaussian
process $Y(t)$ with a.s. continuous paths satisfying the local covariance expansion
$\rho(t) = v^2(1 - Q|t|^\alpha + o(|t|^\alpha))$ as $t \to 0$ ($v > 0$, $Q > 0$,
$\alpha \in (0, 2]$) and logarithmic decay $\rho(t) = o((\ln t)^{-1})$ as $t \to +\infty$, the
normalized last exit time $(T(\varepsilon) - A_\varepsilon) / B_\varepsilon$ converges in
distribution as $\varepsilon \to 0^+$ to the double-exponential law $\exp(-c e^{-r})$ with
$c = Q^{1/\alpha}\mathcal{H}_\alpha / \sqrt{2\pi}$. -/
theorem main_theorem
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℝ → Ω → ℝ} {ρ : ℝ → ℝ} {v Q α : ℝ}
    (hY : IsCenteredStationaryGaussianProcess Y P ρ)
    (hv : 0 < v) (hQ : 0 < Q) (hα0 : 0 < α) (hα2 : α ≤ 2)
    (hloc : HasLocalCovExpansion ρ v Q α)
    (hdec : HasLogCovDecay ρ) (r : ℝ) :
    Tendsto (fun ε ↦
        P.real {ω | (lastExitTime Y ε ω - scaleA α v ε) / scaleB v ε ≤ r})
      (𝓝[>] 0)
      (𝓝 (Real.exp (-(pickandsPrefactor Q α * Real.exp (-r))))) := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  set c : ℝ := Q ^ (1 / α)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hQ (1 / α)
  have hc_inv : Q ^ (-(1 / α)) = c⁻¹ := Real.rpow_neg hQ.le (1 / α)
  let Y₀ : ℝ → Ω → ℝ := fun t ω ↦ v⁻¹ * Y (Q ^ (-(1 / α)) * t) ω
  let ρ₀ : ℝ → ℝ := fun s ↦ (v ^ 2)⁻¹ * ρ (Q ^ (-(1 / α)) * s)
  have hY₀ : IsCenteredStationaryGaussianProcess Y₀ P ρ₀ := by
    have h := hY.rescale v⁻¹ (Q ^ (-(1 / α)))
    simpa only [Y₀, ρ₀, inv_pow] using h
  have hloc₀ : HasLocalCovExpansion ρ₀ 1 1 α := hloc.rescale hv hQ hα0
  have hdec₀ : HasLogCovDecay ρ₀ := hdec.rescale (v ^ 2)⁻¹ (Real.rpow_pos_of_pos hQ _)
  have hY_eq : Y = fun t ω ↦ v * Y₀ (c * t) ω := by
    ext t ω
    dsimp only [Y₀]
    rw [hc_inv, ← mul_assoc, mul_inv_cancel₀ hv.ne', one_mul, ← mul_assoc,
      inv_mul_cancel₀ hc_pos.ne', one_mul]
  let ε' : ℝ → ℝ := fun ε ↦ (ε / v) * Q ^ (-(1 / α))
  have hε'_tend : Tendsto ε' (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous ε' := (continuous_id.div_const v).mul continuous_const
      simpa [ε'] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact mul_pos (div_pos hε hv) (Real.rpow_pos_of_pos hQ _)
  let r₀ : ℝ := r - Real.log Q / α
  let r_eff : ℝ → ℝ := fun ε ↦
    (Q ^ (1 / α) * thresholdTau α v r ε - scaleA α 1 (ε' ε)) / scaleB 1 (ε' ε)
  have hr_eff_tend : Tendsto r_eff (𝓝[>] 0) (𝓝 r₀) := scale_change_asymp hα0 hv hQ r
  have hlim_eq :
      Real.exp (-(pickandsPrefactor 1 α * Real.exp (-r₀))) =
        Real.exp (-(pickandsPrefactor Q α * Real.exp (-r))) := by
    congr 2
    rw [pickandsPrefactor_one, pickandsPrefactor_apply]
    have hexp : Real.exp (-r₀) = Q ^ (1 / α) * Real.exp (-r) := by
      dsimp only [r₀]
      rw [show -(r - Real.log Q / α) = Real.log Q * (1 / α) + (-r) by ring,
        Real.exp_add, ← Real.rpow_def_of_pos hQ]
    rw [hexp]; ring
  let g : ℝ → ℝ := fun u ↦ Real.exp (-(pickandsPrefactor 1 α * Real.exp (-u)))
  have hg_cont : ContinuousAt g r₀ := by
    have : Continuous g :=
      Real.continuous_exp.comp
        ((continuous_const.mul (Real.continuous_exp.comp continuous_neg)).neg)
    exact this.continuousAt
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp hg_cont (η / 2) (half_pos hη)
  have hlo_unit := (main_theorem_unit hY₀ hα0 hα2 hloc₀ hdec₀ (r₀ - δ / 2)).comp hε'_tend
  have hhi_unit := (main_theorem_unit hY₀ hα0 hα2 hloc₀ hdec₀ (r₀ + δ / 2)).comp hε'_tend
  have hlo_dist : dist (r₀ - δ / 2) r₀ < δ := by
    rw [Real.dist_eq, show r₀ - δ / 2 - r₀ = -(δ / 2) by ring, abs_neg,
      abs_of_pos (half_pos hδ_pos)]
    linarith
  have hhi_dist : dist (r₀ + δ / 2) r₀ < δ := by
    rw [Real.dist_eq, show r₀ + δ / 2 - r₀ = δ / 2 by ring, abs_of_pos (half_pos hδ_pos)]
    linarith
  have hlo_g := hδ_ball hlo_dist
  have hhi_g := hδ_ball hhi_dist
  rw [Real.dist_eq] at hlo_g hhi_g
  filter_upwards [self_mem_nhdsWithin, eventually_scaleB_pos hv,
    hε'_tend.eventually (eventually_scaleB_pos zero_lt_one),
    hr_eff_tend.eventually (Ioo_mem_nhds (show r₀ - δ / 2 < r₀ by linarith)
      (show r₀ < r₀ + δ / 2 by linarith)),
    hlo_unit.eventually (Metric.ball_mem_nhds _ (half_pos hη)),
    hhi_unit.eventually (Metric.ball_mem_nhds _ (half_pos hη))] with
    ε _ hBv hB1 hreff hlo_b hhi_b
  have hevent_eq :
      {ω | (lastExitTime Y ε ω - scaleA α v ε) / scaleB v ε ≤ r} =
        {ω | (lastExitTime Y₀ (ε' ε) ω - scaleA α 1 (ε' ε)) / scaleB 1 (ε' ε) ≤ r_eff ε} := by
    ext ω
    simp only [mem_ofPred_eq]
    rw [div_sub_scaleA_le_iff hBv, div_sub_scaleA_le_iff hB1, thresholdTau_apply, hY_eq,
      lastExitTime_rescale Y₀ hv.ne' hc_pos ε ω]
    have hε'_eq : (ε / v) * c⁻¹ = ε' ε := by dsimp only [ε']; rw [hc_inv]
    rw [hε'_eq]
    have hmul_eq : thresholdTau α 1 (r_eff ε) (ε' ε) = c * thresholdTau α v r ε := by
      rw [thresholdTau_apply]
      dsimp only [r_eff, c]
      field_simp [hB1.ne']
      ring
    rw [hmul_eq, thresholdTau_apply, ← mul_le_mul_iff_right₀ hc_pos, ← mul_assoc,
      mul_inv_cancel₀ hc_pos.ne', one_mul]
  have hmono_lo :
      P.real {ω | (lastExitTime Y₀ (ε' ε) ω - scaleA α 1 (ε' ε)) / scaleB 1 (ε' ε) ≤
          r₀ - δ / 2} ≤
        P.real {ω | (lastExitTime Y ε ω - scaleA α v ε) / scaleB v ε ≤ r} := by
    rw [hevent_eq]
    exact measureReal_mono fun ω hω ↦ le_trans hω hreff.1.le
  have hmono_hi :
      P.real {ω | (lastExitTime Y ε ω - scaleA α v ε) / scaleB v ε ≤ r} ≤
        P.real {ω | (lastExitTime Y₀ (ε' ε) ω - scaleA α 1 (ε' ε)) / scaleB 1 (ε' ε) ≤
          r₀ + δ / 2} := by
    rw [hevent_eq]
    exact measureReal_mono fun ω hω ↦ le_trans hω hreff.2.le
  rw [Real.dist_eq] at hlo_b hhi_b
  dsimp only [Function.comp_apply, g] at hlo_b hhi_b hlo_g hhi_g
  rw [Real.dist_eq, ← hlim_eq, abs_lt]
  constructor <;> linarith [(abs_lt.mp hlo_b).1, (abs_lt.mp hhi_b).2,
    (abs_lt.mp hlo_g).1, (abs_lt.mp hhi_g).2]

/-! ## Concrete Non-Vacuity Witness: Stationary Ornstein--Uhlenbeck Process -/

/-- Exact evaluation of the Pickands prefactor at $\alpha = 1$:
`pickandsPrefactor Q 1 = Q / √(2π)`. -/
theorem pickandsPrefactor_alpha_one (Q : ℝ) :
    pickandsPrefactor Q 1 = Q / Real.sqrt (2 * Real.pi) := by
  rw [pickandsPrefactor_apply, div_one, Real.rpow_one, pickandsConst_one, mul_one]

/-- **Concrete intended-domain non-vacuity witness for `main_theorem`**: for every `v > 0` and
`Q > 0`, the rescaled stationary Ornstein--Uhlenbeck process $Y(t) = v U(Q t)$ with covariance
$\rho(t) = v^2 \exp(-Q|t|)$ satisfies every hypothesis of `main_theorem` with $\alpha = 1$,
everywhere-continuous sample paths, and limiting distribution
$\exp(-(Q / \sqrt{2\pi}) e^{-r})$. -/
theorem exists_ornsteinUhlenbeck_main_theorem {v Q : ℝ} (hv : 0 < v) (hQ : 0 < Q) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Y : ℝ → Ω → ℝ) (ρ : ℝ → ℝ),
      IsCenteredStationaryGaussianProcess Y P ρ ∧
      (∀ ω, Continuous (Y · ω)) ∧
      HasLocalCovExpansion ρ v Q 1 ∧
      HasLogCovDecay ρ ∧
      (∀ r : ℝ,
        Tendsto (fun ε ↦
            P.real {ω | (lastExitTime Y ε ω - scaleA 1 v ε) / scaleB v ε ≤ r})
          (𝓝[>] 0)
          (𝓝 (Real.exp (-(Q / Real.sqrt (2 * Real.pi) * Real.exp (-r)))))) := by
  obtain ⟨Ω, mΩ, P, hP, U, hU, hU_cont⟩ := exists_stationaryOrnsteinUhlenbeck
  let Y : ℝ → Ω → ℝ := fun t ω ↦ v * U (Q * t) ω
  let ρ : ℝ → ℝ := fun t ↦ v ^ 2 * Real.exp (-|Q * t|)
  have hY : IsCenteredStationaryGaussianProcess Y P ρ := hU.rescale v Q
  have hY_cont : ∀ ω, Continuous (Y · ω) := fun ω ↦
    continuous_const.mul ((hU_cont ω).comp (continuous_const.mul continuous_id))
  have hloc : HasLocalCovExpansion ρ v Q 1 := by
    have hcomp_t : Tendsto (fun t : ℝ ↦ Q * t) (𝓝 (0 : ℝ)) (𝓝 0) := by
      have hcont : Continuous (fun t : ℝ ↦ Q * t) := continuous_const.mul continuous_id
      simpa [mul_zero] using hcont.tendsto 0
    have hcomp := (ornsteinUhlenbeck_local_cov.comp_tendsto hcomp_t).const_mul_left (v ^ 2)
    have hO : ((fun t : ℝ ↦ |t|) ∘ fun t : ℝ ↦ Q * t) =O[𝓝 0] (fun t : ℝ ↦ |t| ^ (1 : ℝ)) := by
      have heq : ((fun t : ℝ ↦ |t|) ∘ fun t : ℝ ↦ Q * t) = fun t : ℝ ↦ Q * |t| ^ (1 : ℝ) := by
        ext t; simp [abs_mul, abs_of_pos hQ, Real.rpow_one]
      rw [heq]
      exact (Asymptotics.isBigO_refl (fun t : ℝ ↦ |t| ^ (1 : ℝ)) (𝓝 0)).const_mul_left Q
    rw [hasLocalCovExpansion_iff]
    refine (hcomp.trans_isBigO hO).congr' (.of_forall fun t ↦ ?_) (.of_forall fun _ ↦ rfl)
    dsimp only [Function.comp_apply, ρ]
    rw [abs_mul, abs_of_pos hQ, Real.rpow_one]
    ring
  have hdec : HasLogCovDecay ρ := by
    have hdec_unit : HasLogCovDecay (fun t : ℝ ↦ Real.exp (-|t|)) := by
      rw [hasLogCovDecay_iff, Asymptotics.isLittleO_iff_tendsto']
      · refine ornsteinUhlenbeck_log_decay.congr' ?_
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with t _
        rw [div_inv_eq_mul]
      · filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht hinv
        exact absurd hinv (inv_ne_zero (Real.log_pos ht).ne')
    exact hdec_unit.rescale (v ^ 2) hQ
  refine ⟨Ω, mΩ, P, hP, Y, ρ, hY, hY_cont, hloc, hdec, fun r ↦ ?_⟩
  have hmain := main_theorem hY hv hQ zero_lt_one (by norm_num) hloc hdec r
  rwa [pickandsPrefactor_alpha_one] at hmain

end

end Papers.arxiv_2012_03222
