module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guanyang Wang, "Exact Convergence Analysis of the Independent Metropolis-Hastings Algorithms",
arXiv:2008.02455 (v6), https://arxiv.org/abs/2008.02455. Original paper copyright (c) 2020–2021
Guanyang Wang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2008_02455.SmithTierneyPointwise
public import Papers.arxiv_2008_02455.GeneralIMHExamples

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Pointwise Convergence Rate at Every Initial State for General IMH

This module formalizes Theorem 3 (`\label{thm: every point convergence rate}`, Eq. 3.16) and
Example 2 (`\label{exponential, continue}`, continuing Example 1) from Section 3.2 of Guanyang Wang,
*Exact Convergence Analysis of the Independent Metropolis-Hastings Algorithms*
(`arXiv:2008.02455` v6), under standard Lean axioms.

## Main declarations

- **High-weight level set and lower-bound criterion**:
  - `Papers.arxiv_2008_02455.imhTopWeightSet`: high-weight level set
    $D_n = \{y \in E : w(y) > \max\{1, w^\star - (w^\star - 1)/(2n)\}\}$.
  - `Papers.arxiv_2008_02455.hasConvRate_imhKernel_of_eventually_target_real_ge`: whenever
    $\pi(D_n) \ge c n^{-d}$ eventually, every $x \in E$ has exact convergence rate
    $1 - 1 / w^\star$.
- **Pointwise convergence rate at every initial state (Theorem 3,
  `\label{thm: every point convergence rate}`)**:
  - `Papers.arxiv_2008_02455.hasConvRate_imhKernel_of_attainment_locallyLipschitz`:
    attainment branch ($w(x^\star) = w^\star$ with $\pi, p$ locally Lipschitz near $x^\star$ and a
    small-ball measure lower bound at $x^\star$).
  - `Papers.arxiv_2008_02455.hasConvRate_imhKernel_of_target_ball_lower`,
    `Papers.arxiv_2008_02455.hasConvRate_imhKernel_of_lipschitz`: non-attainment branch
    ($w(x) < w^\star$ for all $x$ with globally Lipschitz importance weight $w$ and uniform
    small-ball measure lower bounds).
- **Exponential IMH pointwise convergence (Example 2, `\label{exponential, continue}`)**:
  - `Papers.arxiv_2008_02455.hasConvRate_expIMH_forall`: for $\mathrm{Exp}(1)$ target and
    $\mathrm{Exp}(\theta)$ proposal ($0 < \theta \le 1$), every initial state $x \ge 0$ has
    exact convergence rate $1 - \theta$.

## Source correspondence

In `imh.tex` (`arXiv:2008.02455` v6):
- Theorem 3 (`\label{thm: every point convergence rate}`,
  `\label{eqn: every point convergence rate}`):
  `imhTopWeightSet`, `hasConvRate_imhKernel_of_eventually_target_real_ge`,
  `hasConvRate_imhKernel_of_attainment_locallyLipschitz`,
  `hasConvRate_imhKernel_of_target_ball_lower`,
  `hasConvRate_imhKernel_of_lipschitz`.
- Example 2 (`\label{exponential, continue}`): `hasConvRate_expIMH_forall`.
-/

@[expose] public section

open MeasureTheory Filter Set Finset
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2008_02455

open ProbabilityTheory

private structure PosIMHHyp {E : Type*} [MeasurableSpace E]
    (ν : Measure E) (πDens pDens : E → ℝ) : Prop where
  hπ : Measurable πDens
  hp : Measurable pDens
  hπ_int : ∫⁻ y, ENNReal.ofReal (πDens y) ∂ν = 1
  hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1
  hπ_pos : ∀ y, 0 < πDens y
  hp_pos : ∀ y, 0 < pDens y

private lemma PosIMHHyp.hπ_nn {E : Type*} [MeasurableSpace E] {ν : Measure E}
    {πDens pDens : E → ℝ} (h : PosIMHHyp ν πDens pDens) (y : E) : 0 ≤ πDens y :=
  (h.hπ_pos y).le

private lemma PosIMHHyp.hp_nn {E : Type*} [MeasurableSpace E] {ν : Measure E}
    {πDens pDens : E → ℝ} (h : PosIMHHyp ν πDens pDens) (y : E) : 0 ≤ pDens y :=
  (h.hp_pos y).le

private lemma PosIMHHyp.hsupp {E : Type*} [MeasurableSpace E] {ν : Measure E}
    {πDens pDens : E → ℝ} (h : PosIMHHyp ν πDens pDens) (y : E) (hy : pDens y = 0) :
    πDens y = 0 :=
  absurd hy (h.hp_pos y).ne'

private lemma PosIMHHyp.hw_pos {E : Type*} [MeasurableSpace E] {ν : Measure E}
    {πDens pDens : E → ℝ} (h : PosIMHHyp ν πDens pDens) (y : E) :
    0 < imhWeight πDens pDens y :=
  div_pos (h.hπ_pos y) (h.hp_pos y)


/-! ### 1. Pointwise convergence rate at every initial state
(`\label{thm: every point convergence rate}`) -/

section EveryPointConvergenceRate

/-- High-weight level set $D_n = \{y \in E : w(y) > \max\{1, w^\star - \frac{w^\star - 1}{2n}\}\}$
used in the proof of Theorem 3 (`\label{thm: every point convergence rate}`). -/
def imhTopWeightSet {E : Type*} (πDens pDens : E → ℝ) (n : ℕ) : Set E :=
  {y : E | max 1 (imhWeightSup πDens pDens - (imhWeightSup πDens pDens - 1) / (2 * (n : ℝ))) <
    imhWeight πDens pDens y}

private lemma measurableSet_imhTopWeightSet {E : Type*} [MeasurableSpace E]
    {πDens pDens : E → ℝ} (hπ : Measurable πDens) (hp : Measurable pDens) (n : ℕ) :
    MeasurableSet (imhTopWeightSet πDens pDens n) :=
  measurableSet_lt measurable_const (hπ.div hp)

private lemma mem_imhTopWeightSet_of_gt {E : Type*} {πDens pDens : E → ℝ} {n : ℕ} {y : E}
    (hw_gt : 1 < imhWeightSup πDens pDens) (hn : 1 ≤ n)
    (hwy : imhWeightSup πDens pDens - (imhWeightSup πDens pDens - 1) / (2 * (n : ℝ)) <
      imhWeight πDens pDens y) :
    y ∈ imhTopWeightSet πDens pDens n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ge_one : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have h1_lt : 1 < imhWeightSup πDens pDens - (imhWeightSup πDens pDens - 1) / (2 * (n : ℝ)) := by
    have : (imhWeightSup πDens pDens - 1) / (2 * (n : ℝ)) < imhWeightSup πDens pDens - 1 := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  rw [imhTopWeightSet, Set.mem_ofPred_eq, max_eq_right h1_lt.le]; exact hwy

private lemma lipschitzOnWith_dist_le {E : Type*} [PseudoMetricSpace E] {K : ℝ≥0}
    {f : E → ℝ} {s : Set E} (hf : LipschitzOnWith K f s) {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    |f x - f y| ≤ (K : ℝ) * dist x y := by
  rw [← Real.dist_eq, dist_edist]
  simpa [ENNReal.toReal_mul, edist_dist] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (edist_ne_top x y)) (hf hx hy)

private lemma lipschitzOnWith_half_lower {E : Type*} [PseudoMetricSpace E] {K : ℝ≥0}
    {f : E → ℝ} {s : Set E} (hf : LipschitzOnWith K f s) {z y : E} (hz : z ∈ s) (hy : y ∈ s)
    {c r : ℝ} (hcz : c ≤ f z) (hyr : dist y z ≤ r) (hr : r ≤ c / (2 * ((K : ℝ) + 1))) :
    c / 2 ≤ f y := by
  have hd := (abs_sub_le_iff.mp (lipschitzOnWith_dist_le hf hy hz)).2
  have hKr : (K : ℝ) * dist y z ≤ c / 2 := by
    calc (K : ℝ) * dist y z
      _ ≤ ((K : ℝ) + 1) * (c / (2 * ((K : ℝ) + 1))) :=
        mul_le_mul (by linarith) (hyr.trans hr) dist_nonneg (by positivity)
      _ = c / 2 := by field_simp [(by positivity : (K : ℝ) + 1 ≠ 0)]
  linarith

private lemma ball_subset_imhTopWeightSet_of_lipschitzWith {E : Type*} [PseudoMetricSpace E]
    {πDens pDens : E → ℝ} {K : ℝ≥0} (hK : LipschitzWith K (imhWeight πDens pDens))
    (hw_gt : 1 < imhWeightSup πDens pDens) {n : ℕ} (hn : 1 ≤ n) {z : E} {r : ℝ}
    (hz : imhWeightSup πDens pDens - (imhWeightSup πDens pDens - 1) / (4 * (n : ℝ)) <
      imhWeight πDens pDens z)
    (hr : r ≤ (imhWeightSup πDens pDens - 1) / (4 * ((K : ℝ) + 1) * (n : ℝ))) :
    Metric.ball z r ⊆ imhTopWeightSet πDens pDens n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  intro y hy; rw [Metric.mem_ball] at hy
  have hd := (abs_sub_le_iff.mp
    (lipschitzOnWith_dist_le hK.lipschitzOnWith (mem_univ y) (mem_univ z))).2
  have hKr : (K : ℝ) * dist y z ≤ (imhWeightSup πDens pDens - 1) / (4 * (n : ℝ)) := by
    calc (K : ℝ) * dist y z
      _ ≤ ((K : ℝ) + 1) * ((imhWeightSup πDens pDens - 1) / (4 * ((K : ℝ) + 1) * (n : ℝ))) :=
        mul_le_mul (by linarith) (hy.le.trans hr) dist_nonneg (by positivity)
      _ = (imhWeightSup πDens pDens - 1) / (4 * (n : ℝ)) := by
        field_simp [(by positivity : (K : ℝ) + 1 ≠ 0), hn_pos.ne']
  have hadd : (imhWeightSup πDens pDens - 1) / (4 * (n : ℝ)) +
      (imhWeightSup πDens pDens - 1) / (4 * (n : ℝ)) =
      (imhWeightSup πDens pDens - 1) / (2 * (n : ℝ)) := by ring
  exact mem_imhTopWeightSet_of_gt hw_gt hn (by linarith)

private lemma target_real_ball_ge_of_density_ge {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [BorelSpace E] (ν : Measure E) {πDens pDens : E → ℝ}
    (h : PosIMHHyp ν πDens pDens) {z : E} {r c_lo c₀ d : ℝ}
    (hc_lo : 0 < c_lo) (hπ_ball : ∀ y ∈ Metric.ball z r, c_lo ≤ πDens y)
    (hν_ball : c₀ * r ^ d ≤ ν.real (Metric.ball z r)) :
    c_lo * c₀ * r ^ d ≤ (imhTarget ν πDens).real (Metric.ball z r) := by
  have hball_meas : MeasurableSet (Metric.ball z r) := Metric.isOpen_ball.measurableSet
  have hfin : ν (Metric.ball z r) ≠ ⊤ := by
    by_contra htop
    have hinf : (∫⁻ _ in Metric.ball z r, ENNReal.ofReal c_lo ∂ν) ≤ 1 :=
      (setLIntegral_mono' hball_meas fun y hy ↦ ENNReal.ofReal_le_ofReal (hπ_ball y hy)).trans
        ((setLIntegral_le_lintegral _ _).trans h.hπ_int.le)
    rw [setLIntegral_const, htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc_lo).ne'] at hinf
    simp at hinf
  have : Fact (ν (Metric.ball z r) < ⊤) := ⟨lt_top_iff_ne_top.mpr hfin⟩
  rw [imhTarget_real_apply ν πDens hball_meas, h.hπ_int, ENNReal.toReal_one, div_one,
    ← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall h.hπ_nn) h.hπ.aestronglyMeasurable]
  calc c_lo * c₀ * r ^ d
    _ = c_lo * (c₀ * r ^ d) := by ring
    _ ≤ c_lo * ν.real (Metric.ball z r) := by gcongr
    _ = ∫ _ in Metric.ball z r, c_lo ∂ν := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ y in Metric.ball z r, πDens y ∂ν := by
      have hintπ : Integrable πDens ν := ⟨h.hπ.aestronglyMeasurable, by
        rw [hasFiniteIntegral_iff_eNorm]
        simp [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (h.hπ_nn _), h.hπ_int]⟩
      exact setIntegral_mono_on (integrableOn_const (hs := hfin)) hintπ.integrableOn
        hball_meas hπ_ball

private lemma tendsto_const_mul_natCast_rpow_mul_pow_rpow_inv {c d r : ℝ}
    (hc : 0 < c) (hr : 0 ≤ r) :
    Tendsto (fun n : ℕ ↦ ((c * (n : ℝ) ^ (-d)) * r ^ n) ^ ((n : ℝ)⁻¹)) atTop (𝓝 r) := by
  have hlog : Tendsto (fun n : ℕ ↦ -d * (Real.log (n : ℝ) / (n : ℝ))) atTop (𝓝 (-d * 0)) :=
    tendsto_const_nhds.mul (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero |>.comp
      tendsto_natCast_atTop_atTop |>.congr fun n ↦ by simp)
  rw [mul_zero] at hlog
  have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-d * (Real.log (n : ℝ) / (n : ℝ)))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp hlog
  have hnd_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (-d)) ^ ((n : ℝ)⁻¹)) atTop (𝓝 1) := by
    refine hexp.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    dsimp only; rw [Real.rpow_def_of_pos (Real.rpow_pos_of_pos hn_pos _), Real.log_rpow hn_pos]
    congr 1; ring
  have hc_lim : Tendsto (fun n : ℕ ↦ c ^ ((n : ℝ)⁻¹)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using ((Real.continuousAt_const_rpow hc.ne').tendsto.comp
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
  have h1 := (hc_lim.mul hnd_lim).mul (tendsto_const_nhds (x := r))
  rw [one_mul, one_mul] at h1
  refine h1.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnd_pos : 0 < (n : ℝ) ^ (-d) := Real.rpow_pos_of_pos hn_pos _
  dsimp only
  rw [Real.mul_rpow (mul_nonneg hc.le hnd_pos.le) (pow_nonneg hr n),
    Real.mul_rpow hc.le hnd_pos.le,
    ← Real.rpow_natCast r n, ← Real.rpow_mul hr, mul_inv_cancel₀ hn_pos.ne', Real.rpow_one]

/-- General pointwise convergence rate theorem (`\label{thm: every point convergence rate}` core):
if $(imhTarget\,\nu\,\piDens).\mathrm{real}(D_n) \ge c\,n^{-d}$ eventually for $c > 0$, then
`HasConvRate (imhKernel ν πDens pDens) (imhTarget ν πDens) x (1 - 1 / imhWeightSup πDens pDens)`
holds at every initial state `x : E`. -/
theorem hasConvRate_imhKernel_of_eventually_target_real_ge {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [SigmaFinite ν] [NullSingletonClass ν]
    {πDens pDens : E → ℝ} (hπ : Measurable πDens) (hp : Measurable pDens)
    (hπ_int : ∫⁻ y, ENNReal.ofReal (πDens y) ∂ν = 1)
    (hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1)
    (hπ_pos : ∀ y, 0 < πDens y) (hp_pos : ∀ y, 0 < pDens y)
    (hbdd : BddAbove (Set.range (imhWeight πDens pDens)))
    (hD : ∃ c > (0 : ℝ), ∃ d : ℝ,
      ∀ᶠ n : ℕ in atTop,
        c * (n : ℝ) ^ (-d) ≤ (imhTarget ν πDens).real (imhTopWeightSet πDens pDens n))
    (x : E) :
    HasConvRate (imhKernel ν πDens pDens) (imhTarget ν πDens) x
      (1 - 1 / imhWeightSup πDens pDens) := by
  have hh : PosIMHHyp ν πDens pDens := ⟨hπ, hp, hπ_int, hp_int, hπ_pos, hp_pos⟩
  let P : Kernel E E := imhKernel ν πDens pDens
  let π : Measure E := imhTarget ν πDens
  let wStar := imhWeightSup πDens pDens
  have : IsMarkovKernel P := isMarkovKernel_imhKernel ν hπ hp hp_int
  have hprobπ : IsProbabilityMeasure π := isProbabilityMeasure_imhTarget_of_eq_one hπ_int
  have hw_ge : 1 ≤ wStar := one_le_imhWeightSup hπ_int hp_int hh.hπ_nn hh.hp_nn hh.hsupp hbdd
  have hup := convRateUpper_le_one_sub_inv_imhWeightSup ν hπ hp hπ_int hp_int hh.hπ_nn hh.hp_nn
    hh.hsupp hbdd x
  rcases eq_or_lt_of_le hw_ge with hw1 | hw_gt
  · have hr0 : 1 - 1 / wStar = 0 := by rw [← hw1]; norm_num
    rw [hr0] at hup ⊢
    have hlo := convRateLower_nonneg P π x
    have hle := convRateLower_le_convRateUpper P π x
    exact hasConvRate_iff_convRateLower_eq_and_convRateUpper_eq.mpr
      ⟨le_antisymm (hle.trans hup) hlo, le_antisymm hup (hlo.trans hle)⟩
  · have hr_pos : 0 < 1 - 1 / wStar := by
      rw [sub_pos, div_lt_one (zero_lt_one.trans hw_gt)]; exact hw_gt
    suffices hlo : 1 - 1 / wStar ≤ convRateLower P π x from
      hasConvRate_iff_convRateLower_eq_and_convRateUpper_eq.mpr
        ⟨le_antisymm (convRateLower_le_convRateUpper P π x |>.trans hup) hlo,
         le_antisymm hup (hlo.trans (convRateLower_le_convRateUpper P π x))⟩
    by_contra hlt; push Not at hlt
    have hcont : ContinuousAt (fun t : ℝ ↦ 1 - 1 / t) wStar :=
      continuousAt_const.sub (continuousAt_const.div continuousAt_id (zero_lt_one.trans hw_gt).ne')
    obtain ⟨δ, hδ0, hδ⟩ := Metric.eventually_nhds_iff.mp
      (hcont.tendsto.eventually (isOpen_Ioi.mem_nhds hlt))
    let ε := min (δ / 2) ((wStar - 1) / 2)
    have hε0 : 0 < ε := lt_min (half_pos hδ0) (half_pos (sub_pos.mpr hw_gt))
    have hdist : dist (wStar - ε) wStar < δ := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith [min_le_left (δ / 2) ((wStar - 1) / 2)]
    have hrate_lt : convRateLower P π x < 1 - 1 / (wStar - ε) := hδ hdist
    have hwx_le : imhWeight πDens pDens x ≤ wStar - ε := by
      by_contra hwx_gt; push Not at hwx_gt
      have hε_w : ε < wStar - 1 := (min_le_right _ _).trans_lt (half_lt_self (sub_pos.mpr hw_gt))
      have hdiv := div_lt_div_of_pos_left zero_lt_one (by linarith : 0 < wStar - ε) hwx_gt
      have h2 := one_sub_inv_imhWeight_le_imhRejProb ν hπ hp hπ_int hp_int hh.hπ_nn hh.hp_nn
        (hπ_pos x) (hp_pos x)
      have h3 := imhRejProb_le_convRateLower ν hπ hp hπ_int hp_int x
      linarith
    obtain ⟨c, hc0, d, hDn⟩ := hD
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((wStar - 1) / (2 * ε))
    have hev_n : ∀ᶠ n : ℕ in atTop,
        ((1 / 2 : ℝ) * c * (n : ℝ) ^ (-d)) * (1 - 1 / wStar) ^ n ≤
          probTvDist ((P ^ n) x) π := by
      filter_upwards [hDn, eventually_ge_atTop (max 1 N₁)] with n hDn_n hn_ge
      have hn1 : 1 ≤ n := (le_max_left 1 N₁).trans hn_ge
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hsmall : (wStar - 1) / (2 * (n : ℝ)) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        have hlt2 := (div_lt_iff₀ (by positivity)).mp
          (hN₁.trans_le (Nat.cast_le.mpr ((le_max_right 1 N₁).trans hn_ge)))
        nlinarith
      let D : Set E := imhTopWeightSet πDens pDens n
      have hDm : MeasurableSet D := measurableSet_imhTopWeightSet hπ hp n
      have hx_notMem : x ∉ D := fun hxD ↦ by
        have hltD : wStar - (wStar - 1) / (2 * (n : ℝ)) < imhWeight πDens pDens x :=
          (le_max_right 1 _).trans_lt hxD
        linarith
      have hint_T : IntegrableOn (fun y : E ↦ smithTierneyCoeff ν πDens pDens n
          (max (imhWeight πDens pDens x) (imhWeight πDens pDens y))) D π := by
        have hant : Antitone (fun t : Set.Ioi (0 : ℝ) ↦ smithTierneyCoeff ν πDens pDens n t.1) := by
          intro t₁ t₂ hle
          have hint1 : IntegrableOn (fun v : ℝ ↦ (n : ℝ) * (imhLambda ν πDens pDens v) ^ (n - 1) /
              v ^ 2) (Set.Ioi t₁.1) := by
            have hinv_sq : IntegrableOn (fun v : ℝ ↦ 1 / v ^ 2) (Set.Ioi t₁.1) :=
              (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) t₁.2).congr_fun
                (fun v hv ↦ by
                  dsimp only
                  rw [Real.rpow_neg (lt_trans t₁.2 hv).le, Real.rpow_two, one_div])
                measurableSet_Ioi
            refine (hinv_sq.const_mul (n : ℝ)).mono'
              ((measurable_const.mul ((measurable_imhLambda ν hπ hp hπ_int hp_int hh.hπ_nn
                hh.hp_nn hh.hsupp).pow_const (n - 1))).div
                (measurable_id.pow_const 2)).aestronglyMeasurable ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with v _
            have h0 := imhLambda_nonneg ν hπ hp hπ_int hp_int hh.hπ_nn hh.hp_nn hh.hsupp v
            have h1 := imhLambda_le_one ν (πDens := πDens) hp_int v
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_one_div]
            exact div_le_div_of_nonneg_right
              (mul_le_of_le_one_right (Nat.cast_nonneg n) (pow_le_one₀ h0 h1)) (sq_nonneg v)
          refine setIntegral_mono_set hint1 ?_ (Eventually.of_forall (Set.Ioi_subset_Ioi hle))
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with v _
          have := imhLambda_nonneg ν hπ hp hπ_int hp_int hh.hπ_nn hh.hp_nn hh.hsupp v; positivity
        have hmeas_T : Measurable (fun y : E ↦ smithTierneyCoeff ν πDens pDens n
            (max (imhWeight πDens pDens x) (imhWeight πDens pDens y))) :=
          hant.measurable.comp ((measurable_const.max (hπ.div hp)).codRestrict fun y ↦
            Set.mem_Ioi.mpr (lt_of_lt_of_le (hh.hw_pos x) (le_max_left _ _)))
        refine (integrable_const ((n : ℝ) / imhWeight πDens pDens x)).integrableOn.mono'
          hmeas_T.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg
          (smithTierneyCoeff_nonneg ν hπ hp hπ_int hp_int hh.hπ_nn hh.hp_nn hh.hsupp n _)]
        let t_x : Set.Ioi (0 : ℝ) := ⟨imhWeight πDens pDens x, hh.hw_pos x⟩
        let t_xy : Set.Ioi (0 : ℝ) := ⟨max (imhWeight πDens pDens x) (imhWeight πDens pDens y),
          lt_of_lt_of_le (hh.hw_pos x) (le_max_left _ _)⟩
        exact (@hant t_x t_xy (Subtype.mk_le_mk.mpr (le_max_left _ _))).trans
          (smithTierneyCoeff_le_div ν hπ hp hπ_int hp_int hh.hπ_nn hh.hp_nn hh.hsupp n
            (hh.hw_pos x))
      have hker_D : ((P ^ n) x).real D =
          ∫ y in D, smithTierneyCoeff ν πDens pDens n
            (max (imhWeight πDens pDens x) (imhWeight πDens pDens y)) ∂π := by
        rw [Measure.real, smithTierney_kernel_pow ν hπ hp hπ_int hp_int hπ_pos hp_pos hn1 x,
          add_apply, smul_apply, smul_eq_mul,
          Measure.dirac_apply' x hDm, Set.indicator_of_notMem hx_notMem,
          mul_zero, add_zero, withDensity_apply _ hDm,
          integral_eq_lintegral_of_nonneg_ae
            ((ae_restrict_mem hDm).mono fun y _ ↦
              smithTierneyCoeff_nonneg ν hπ hp hπ_int hp_int hh.hπ_nn hh.hp_nn hh.hsupp n _)
            hint_T.aestronglyMeasurable]
      have hker_le : ((P ^ n) x).real D ≤
          (1 - (1 / 2 : ℝ) * (1 - 1 / wStar) ^ n) * π.real D := by
        rw [hker_D]
        calc ∫ y in D, smithTierneyCoeff ν πDens pDens n
              (max (imhWeight πDens pDens x) (imhWeight πDens pDens y)) ∂π
          _ ≤ ∫ _ in D, (1 - (1 / 2 : ℝ) * (1 - 1 / wStar) ^ n) ∂π := by
            refine setIntegral_mono_on hint_T (integrable_const _).integrableOn hDm fun y hy ↦ ?_
            have hy_gt : wStar - (wStar - 1) / (2 * (n : ℝ)) < imhWeight πDens pDens y :=
              (le_max_right 1 _).trans_lt hy
            rw [max_eq_right (by linarith)]
            exact smithTierneyCoeff_le_one_sub_half_pow ν hπ hp hπ_int hp_int hh.hπ_nn hh.hp_nn
              hh.hsupp hbdd hn1 hy_gt.le (le_imhWeightSup hbdd y)
          _ = (1 - (1 / 2 : ℝ) * (1 - 1 / wStar) ^ n) * π.real D := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
      have htv := abs_measureReal_sub_le_probTvDist ((P ^ n) x) π hDm
      have h1 : π.real D - ((P ^ n) x).real D ≤ |((P ^ n) x).real D - π.real D| := by
        rw [abs_sub_comm]; exact le_abs_self _
      calc ((1 / 2 : ℝ) * c * (n : ℝ) ^ (-d)) * (1 - 1 / wStar) ^ n
        _ = ((1 / 2 : ℝ) * (c * (n : ℝ) ^ (-d))) * (1 - 1 / wStar) ^ n := by ring
        _ ≤ ((1 / 2 : ℝ) * π.real D) * (1 - 1 / wStar) ^ n := by gcongr
        _ ≤ probTvDist ((P ^ n) x) π := by nlinarith
    have hlim := tendsto_const_mul_natCast_rpow_mul_pow_rpow_inv
      (by positivity : 0 < (1 / 2 : ℝ) * c) hr_pos.le (d := d)
    have hpow_le : ∀ᶠ n : ℕ in atTop,
        (((1 / 2 : ℝ) * c * (n : ℝ) ^ (-d)) * (1 - 1 / wStar) ^ n) ^ ((n : ℝ)⁻¹) ≤
          probTvDist ((P ^ n) x) π ^ ((n : ℝ)⁻¹) :=
      hev_n.mono fun n hn ↦ Real.rpow_le_rpow (by positivity) hn (by positivity)
    have hb_le : Filter.IsBoundedUnder (· ≤ ·) atTop
        (fun n : ℕ ↦ probTvDist ((P ^ n) x) π ^ ((n : ℝ)⁻¹)) :=
      ⟨1, eventually_map.mpr (Eventually.of_forall fun _ ↦
        Real.rpow_le_one (probTvDist_nonneg _ _) (probTvDist_le_one _ _) (by positivity))⟩
    have hle_liminf : 1 - 1 / wStar ≤ convRateLower P π x :=
      hlim.liminf_eq.symm.trans_le
        (liminf_le_liminf hpow_le hlim.isBoundedUnder_ge hb_le.isCobounded_ge)
    linarith

private lemma hasConvRate_imhKernel_of_ball_subset {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν] [NullSingletonClass ν]
    {πDens pDens : E → ℝ} (h : PosIMHHyp ν πDens pDens)
    (hbdd : BddAbove (Set.range (imhWeight πDens pDens)))
    (hballs : 1 < imhWeightSup πDens pDens →
      ∃ c_ball > (0 : ℝ), ∃ d : ℝ, ∃ c' > (0 : ℝ), ∀ {n : ℕ}, 1 ≤ n →
        ∃ z : E, Metric.ball z (c' / (n : ℝ)) ⊆ imhTopWeightSet πDens pDens n ∧
          c_ball * (c' / (n : ℝ)) ^ d ≤ (imhTarget ν πDens).real (Metric.ball z (c' / (n : ℝ))))
    (x : E) :
    HasConvRate (imhKernel ν πDens pDens) (imhTarget ν πDens) x
      (1 - 1 / imhWeightSup πDens pDens) := by
  have : IsMarkovKernel (imhKernel ν πDens pDens) := isMarkovKernel_imhKernel ν h.hπ h.hp h.hp_int
  have : IsProbabilityMeasure (imhTarget ν πDens) :=
    isProbabilityMeasure_imhTarget_of_eq_one h.hπ_int
  have hw_ge := one_le_imhWeightSup h.hπ_int h.hp_int h.hπ_nn h.hp_nn h.hsupp hbdd
  rcases eq_or_lt_of_le hw_ge with hw1 | hw_gt
  · have hr0 : 1 - 1 / imhWeightSup πDens pDens = 0 := by rw [← hw1]; norm_num
    have hup := convRateUpper_le_one_sub_inv_imhWeightSup ν h.hπ h.hp h.hπ_int h.hp_int h.hπ_nn
      h.hp_nn h.hsupp hbdd x
    rw [hr0] at hup ⊢
    have hlo := convRateLower_nonneg (imhKernel ν πDens pDens) (imhTarget ν πDens) x
    have hle := convRateLower_le_convRateUpper (imhKernel ν πDens pDens) (imhTarget ν πDens) x
    exact hasConvRate_iff_convRateLower_eq_and_convRateUpper_eq.mpr
      ⟨le_antisymm (hle.trans hup) hlo, le_antisymm hup (hlo.trans hle)⟩
  · obtain ⟨c_ball, hc_ball, d, c', hc', hz⟩ := hballs hw_gt
    refine hasConvRate_imhKernel_of_eventually_target_real_ge ν h.hπ h.hp h.hπ_int h.hp_int
      h.hπ_pos h.hp_pos hbdd
      ⟨c_ball * c' ^ d, by positivity, d, (eventually_ge_atTop 1).mono fun n hn ↦ ?_⟩ x
    obtain ⟨z, hsub, hball_ge⟩ := hz hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    calc c_ball * c' ^ d * (n : ℝ) ^ (-d)
      _ = c_ball * (c' / (n : ℝ)) ^ d := by
        rw [Real.div_rpow hc'.le hn_pos.le, Real.rpow_neg hn_pos.le, div_eq_mul_inv]; ring
      _ ≤ (imhTarget ν πDens).real (Metric.ball z (c' / (n : ℝ))) := hball_ge
      _ ≤ (imhTarget ν πDens).real (imhTopWeightSet πDens pDens n) := measureReal_mono hsub

/-- Pointwise convergence rate at every initial state under attainment of $w^\star$ and local
Lipschitz continuity (`\label{thm: every point convergence rate}`, bullet 1). -/
theorem hasConvRate_imhKernel_of_attainment_locallyLipschitz {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (ν : Measure E) [SigmaFinite ν] [NullSingletonClass ν]
    {πDens pDens : E → ℝ} (hπ : Measurable πDens) (hp : Measurable pDens)
    (hπ_int : ∫⁻ y, ENNReal.ofReal (πDens y) ∂ν = 1)
    (hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1)
    (hπ_pos : ∀ y, 0 < πDens y) (hp_pos : ∀ y, 0 < pDens y)
    (hbdd : BddAbove (Set.range (imhWeight πDens pDens)))
    {xStar : E} (hxStar : imhWeight πDens pDens xStar = imhWeightSup πDens pDens)
    (hπ_lip : ∃ s ∈ 𝓝 xStar, ∃ Kπ : ℝ≥0, LipschitzOnWith Kπ πDens s)
    (hp_lip : ∃ s ∈ 𝓝 xStar, ∃ Kp : ℝ≥0, LipschitzOnWith Kp pDens s)
    (hball : ∃ c₀ > (0 : ℝ), ∃ d > (0 : ℝ), ∃ r₀ > (0 : ℝ),
      ∀ r ∈ Set.Ioo (0 : ℝ) r₀, c₀ * r ^ d ≤ ν.real (Metric.ball xStar r))
    (x : E) :
    HasConvRate (imhKernel ν πDens pDens) (imhTarget ν πDens) x
      (1 - 1 / imhWeightSup πDens pDens) := by
  have hh : PosIMHHyp ν πDens pDens := ⟨hπ, hp, hπ_int, hp_int, hπ_pos, hp_pos⟩
  refine hasConvRate_imhKernel_of_ball_subset ν hh hbdd (fun hw_gt ↦ ?_) x
  obtain ⟨sπ, hsπ, Kπ, hKπ⟩ := hπ_lip
  obtain ⟨sp, hsp, Kp, hKp⟩ := hp_lip
  obtain ⟨c₀, hc₀, d, _, r₀, hr₀, hball_r⟩ := hball
  obtain ⟨δ₁, hδ₁, hball_sub⟩ := Metric.mem_nhds_iff.mp (inter_mem hsπ hsp)
  have hπx_pos := hπ_pos xStar
  have hpx_pos := hp_pos xStar
  let δ := min δ₁ (min (πDens xStar / (2 * ((Kπ : ℝ) + 1))) (pDens xStar / (2 * ((Kp : ℝ) + 1))))
  have hδ : 0 < δ := lt_min hδ₁ (lt_min (div_pos hπx_pos (by positivity))
    (div_pos hpx_pos (by positivity)))
  let Kw : ℝ := ((Kπ : ℝ) * pDens xStar + πDens xStar * (Kp : ℝ)) /
    ((pDens xStar / 2) * pDens xStar) + 1
  have hKw : 0 < Kw := by
    have : 0 ≤ ((Kπ : ℝ) * pDens xStar + πDens xStar * (Kp : ℝ)) /
        ((pDens xStar / 2) * pDens xStar) := by positivity
    linarith
  let c' := min (δ / 2) (min (r₀ / 2) ((imhWeightSup πDens pDens - 1) / (4 * Kw)))
  have hc' : 0 < c' := lt_min (half_pos hδ) (lt_min (half_pos hr₀)
    (div_pos (sub_pos.mpr hw_gt) (by positivity)))
  have hx_mem : xStar ∈ sπ ∩ sp := hball_sub (Metric.mem_ball_self hδ₁)
  refine ⟨(πDens xStar / 2) * c₀, by positivity, d, c', hc', fun {n} hn ↦ ⟨xStar, ?_, ?_⟩⟩
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hn_ge_one : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    have hr_lt_δ : c' / (n : ℝ) < δ := (div_le_self hc'.le hn_ge_one).trans_lt
      ((min_le_left _ _).trans_lt (half_lt_self hδ))
    intro y hy; rw [Metric.mem_ball] at hy
    have hy_δ : dist y xStar < δ := hy.trans hr_lt_δ
    have hy_mem : y ∈ sπ ∩ sp := hball_sub (hy_δ.trans_le (min_le_left _ _))
    have hdπ := lipschitzOnWith_dist_le hKπ hy_mem.1 hx_mem.1
    have hdp := lipschitzOnWith_dist_le hKp hy_mem.2 hx_mem.2
    have hp_lo : pDens xStar / 2 ≤ pDens y :=
      lipschitzOnWith_half_lower hKp hx_mem.2 hy_mem.2 le_rfl hy_δ.le
        ((min_le_right _ _).trans (min_le_right _ _))
    have hpy_pos : 0 < pDens y := lt_of_lt_of_le (half_pos hpx_pos) hp_lo
    have hw_diff : |imhWeight πDens pDens y - imhWeight πDens pDens xStar| ≤ Kw * dist y xStar := by
      have hquot : imhWeight πDens pDens y - imhWeight πDens pDens xStar =
          ((πDens y - πDens xStar) * pDens xStar + πDens xStar * (pDens xStar - pDens y)) /
            (pDens y * pDens xStar) := by
        rw [imhWeight_apply, imhWeight_apply]; field_simp [hpy_pos.ne', hpx_pos.ne']; ring
      rw [hquot, abs_div, abs_of_pos (mul_pos hpy_pos hpx_pos)]
      have hnum : |(πDens y - πDens xStar) * pDens xStar + πDens xStar * (pDens xStar - pDens y)| ≤
          ((Kπ : ℝ) * pDens xStar + πDens xStar * (Kp : ℝ)) * dist y xStar := by
        calc |(πDens y - πDens xStar) * pDens xStar + πDens xStar * (pDens xStar - pDens y)|
          _ ≤ |(πDens y - πDens xStar) * pDens xStar| +
              |πDens xStar * (pDens xStar - pDens y)| := abs_add_le _ _
          _ = |πDens y - πDens xStar| * pDens xStar + πDens xStar * |pDens y - pDens xStar| := by
            rw [abs_mul, abs_mul, abs_of_pos hpx_pos, abs_of_pos hπx_pos,
              abs_sub_comm (pDens xStar)]
          _ ≤ ((Kπ : ℝ) * dist y xStar) * pDens xStar +
              πDens xStar * ((Kp : ℝ) * dist y xStar) := by gcongr
          _ = ((Kπ : ℝ) * pDens xStar + πDens xStar * (Kp : ℝ)) * dist y xStar := by ring
      calc |(πDens y - πDens xStar) * pDens xStar + πDens xStar * (pDens xStar - pDens y)| /
            (pDens y * pDens xStar)
        _ ≤ (((Kπ : ℝ) * pDens xStar + πDens xStar * (Kp : ℝ)) * dist y xStar) /
            ((pDens xStar / 2) * pDens xStar) :=
          div_le_div₀ (by positivity) hnum (mul_pos (half_pos hpx_pos) hpx_pos) (by gcongr)
        _ ≤ Kw * dist y xStar := by
          have : (((Kπ : ℝ) * pDens xStar + πDens xStar * (Kp : ℝ)) * dist y xStar) /
              ((pDens xStar / 2) * pDens xStar) = (Kw - 1) * dist y xStar := by dsimp [Kw]; ring
          nlinarith [dist_nonneg (x := y) (y := xStar)]
    have hKw_r : Kw * (c' / (n : ℝ)) ≤ (imhWeightSup πDens pDens - 1) / (4 * (n : ℝ)) := by
      calc Kw * (c' / (n : ℝ))
        _ ≤ Kw * (((imhWeightSup πDens pDens - 1) / (4 * Kw)) / (n : ℝ)) := by
          gcongr; exact (min_le_right _ _).trans (min_le_right _ _)
        _ = (imhWeightSup πDens pDens - 1) / (4 * (n : ℝ)) := by field_simp [hKw.ne', hn_pos.ne']
    have h1 := (abs_sub_le_iff.mp hw_diff).2; rw [hxStar] at h1
    have h2 : Kw * dist y xStar < Kw * (c' / (n : ℝ)) := mul_lt_mul_of_pos_left hy hKw
    have hsub : (imhWeightSup πDens pDens - 1) / (4 * (n : ℝ)) ≤
        (imhWeightSup πDens pDens - 1) / (2 * (n : ℝ)) :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hw_gt.le) (by positivity) (by linarith)
    exact mem_imhTopWeightSet_of_gt hw_gt hn (by linarith)
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hn_ge_one : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    have hr_lt_δ : c' / (n : ℝ) < δ := (div_le_self hc'.le hn_ge_one).trans_lt
      ((min_le_left _ _).trans_lt (half_lt_self hδ))
    have hr_lt_r₀ : c' / (n : ℝ) < r₀ := (div_le_self hc'.le hn_ge_one).trans_lt
      ((min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr₀)))
    refine target_real_ball_ge_of_density_ge ν hh (half_pos hπx_pos) (fun y hy ↦ ?_)
      (hball_r _ ⟨div_pos hc' hn_pos, hr_lt_r₀⟩)
    rw [Metric.mem_ball] at hy
    have hy_δ : dist y xStar < δ := hy.trans hr_lt_δ
    exact lipschitzOnWith_half_lower hKπ hx_mem.1
      (hball_sub (hy_δ.trans_le (min_le_left _ _))).1 le_rfl hy_δ.le
      ((min_le_right _ _).trans (min_le_left _ _))

/-- Pointwise convergence rate at every initial state when $w$ is globally Lipschitz and the target
measure satisfies a uniform polynomial ball lower bound. -/
theorem hasConvRate_imhKernel_of_target_ball_lower {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E]
    (ν : Measure E) [SigmaFinite ν] [NullSingletonClass ν]
    {πDens pDens : E → ℝ} (hπ : Measurable πDens) (hp : Measurable pDens)
    (hπ_int : ∫⁻ y, ENNReal.ofReal (πDens y) ∂ν = 1)
    (hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1)
    (hπ_pos : ∀ y, 0 < πDens y) (hp_pos : ∀ y, 0 < pDens y)
    (hbdd : BddAbove (Set.range (imhWeight πDens pDens)))
    (hw_lip : ∃ K : ℝ≥0, LipschitzWith K (imhWeight πDens pDens))
    (hball : ∃ c₀ > (0 : ℝ), ∃ d > (0 : ℝ), ∃ r₀ > (0 : ℝ),
      ∀ (z : E), ∀ r ∈ Set.Ioo (0 : ℝ) r₀, c₀ * r ^ d ≤ (imhTarget ν πDens).real (Metric.ball z r))
    (x : E) :
    HasConvRate (imhKernel ν πDens pDens) (imhTarget ν πDens) x
      (1 - 1 / imhWeightSup πDens pDens) := by
  have hh : PosIMHHyp ν πDens pDens := ⟨hπ, hp, hπ_int, hp_int, hπ_pos, hp_pos⟩
  refine hasConvRate_imhKernel_of_ball_subset ν hh hbdd (fun hw_gt ↦ ?_) x
  obtain ⟨K, hK⟩ := hw_lip
  obtain ⟨c₀, hc₀, d, _, r₀, hr₀, hball_r⟩ := hball
  let c' := min (r₀ / 2) ((imhWeightSup πDens pDens - 1) / (4 * ((K : ℝ) + 1)))
  have hc' : 0 < c' := lt_min (half_pos hr₀) (div_pos (sub_pos.mpr hw_gt) (by positivity))
  refine ⟨c₀, hc₀, d, c', hc', fun {n} hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ge_one : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have : Nonempty E := ⟨x⟩
  have hlt : imhWeightSup πDens pDens - (imhWeightSup πDens pDens - 1) / (4 * (n : ℝ)) <
      imhWeightSup πDens pDens := by
    have : 0 < (imhWeightSup πDens pDens - 1) / (4 * (n : ℝ)) :=
      div_pos (sub_pos.mpr hw_gt) (by positivity)
    linarith
  obtain ⟨_, ⟨z, rfl⟩, hz⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _) hlt
  have hr_lt_r₀ : c' / (n : ℝ) < r₀ := (div_le_self hc'.le hn_ge_one).trans_lt
    ((min_le_left _ _).trans_lt (half_lt_self hr₀))
  have hr_le : c' / (n : ℝ) ≤
      (imhWeightSup πDens pDens - 1) / (4 * ((K : ℝ) + 1) * (n : ℝ)) := by
    rw [← div_div]; exact div_le_div_of_nonneg_right (min_le_right _ _) hn_pos.le
  exact ⟨z, ball_subset_imhTopWeightSet_of_lipschitzWith hK hw_gt hn hz hr_le,
    hball_r z _ ⟨div_pos hc' hn_pos, hr_lt_r₀⟩⟩

/-- Pointwise convergence rate at every initial state under global Lipschitz continuity and
uniform polynomial reference-ball lower bounds (`\label{thm: every point convergence rate}`,
bullet 2). -/
theorem hasConvRate_imhKernel_of_lipschitz {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (ν : Measure E) [SigmaFinite ν] [NullSingletonClass ν]
    {πDens pDens : E → ℝ} (hπ : Measurable πDens) (hp : Measurable pDens)
    (hπ_int : ∫⁻ y, ENNReal.ofReal (πDens y) ∂ν = 1)
    (hp_int : ∫⁻ y, ENNReal.ofReal (pDens y) ∂ν = 1)
    (hπ_pos : ∀ y, 0 < πDens y) (hp_pos : ∀ y, 0 < pDens y)
    (hbdd : BddAbove (Set.range (imhWeight πDens pDens)))
    (hw_lip : ∃ K : ℝ≥0, LipschitzWith K (imhWeight πDens pDens))
    (hπ_lip : ∃ Kπ : ℝ≥0, LipschitzWith Kπ πDens)
    (hπ_seq : ∃ c₁ > (0 : ℝ), ∀ ε > (0 : ℝ),
      ∃ z : E, imhWeightSup πDens pDens - ε < imhWeight πDens pDens z ∧ c₁ ≤ πDens z)
    (hball : ∃ c₀ > (0 : ℝ), ∃ d > (0 : ℝ), ∃ r₀ > (0 : ℝ),
      ∀ (z : E), ∀ r ∈ Set.Ioo (0 : ℝ) r₀, c₀ * r ^ d ≤ ν.real (Metric.ball z r))
    (x : E) :
    HasConvRate (imhKernel ν πDens pDens) (imhTarget ν πDens) x
      (1 - 1 / imhWeightSup πDens pDens) := by
  have hh : PosIMHHyp ν πDens pDens := ⟨hπ, hp, hπ_int, hp_int, hπ_pos, hp_pos⟩
  refine hasConvRate_imhKernel_of_ball_subset ν hh hbdd (fun hw_gt ↦ ?_) x
  obtain ⟨K, hK⟩ := hw_lip
  obtain ⟨Kπ, hKπ⟩ := hπ_lip
  obtain ⟨c₁, hc₁, hseq⟩ := hπ_seq
  obtain ⟨c₀, hc₀, d, _, r₀, hr₀, hball_r⟩ := hball
  let c' := min (r₀ / 2)
    (min ((imhWeightSup πDens pDens - 1) / (4 * ((K : ℝ) + 1))) (c₁ / (2 * ((Kπ : ℝ) + 1))))
  have hc' : 0 < c' := lt_min (half_pos hr₀) (lt_min (div_pos (sub_pos.mpr hw_gt) (by positivity))
    (div_pos hc₁ (by positivity)))
  refine ⟨(c₁ / 2) * c₀, by positivity, d, c', hc', fun {n} hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ge_one : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  obtain ⟨z, hz_w, hz_π⟩ := hseq ((imhWeightSup πDens pDens - 1) / (4 * (n : ℝ)))
    (div_pos (sub_pos.mpr hw_gt) (by positivity))
  have hr_lt_r₀ : c' / (n : ℝ) < r₀ := (div_le_self hc'.le hn_ge_one).trans_lt
    ((min_le_left _ _).trans_lt (half_lt_self hr₀))
  have hr_le : c' / (n : ℝ) ≤
      (imhWeightSup πDens pDens - 1) / (4 * ((K : ℝ) + 1) * (n : ℝ)) := by
    rw [← div_div]
    exact div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hn_pos.le
  refine ⟨z, ball_subset_imhTopWeightSet_of_lipschitzWith hK hw_gt hn hz_w hr_le,
    target_real_ball_ge_of_density_ge ν hh (half_pos hc₁) (fun y hy ↦ ?_)
      (hball_r z _ ⟨div_pos hc' hn_pos, hr_lt_r₀⟩)⟩
  rw [Metric.mem_ball] at hy
  exact lipschitzOnWith_half_lower hKπ.lipschitzOnWith (mem_univ z) (mem_univ y) hz_π hy.le
    ((div_le_self hc'.le hn_ge_one).trans ((min_le_right _ _).trans (min_le_right _ _)))

/-- Pointwise convergence rate at every initial state $x \ge 0$ for the exponential IMH chain
(`\label{exponential, continue}`): for target $\mathrm{Exp}(1)$ and proposal $\mathrm{Exp}(\theta)$
with $0 < \theta \le 1$, every $x \ge 0$ has exact convergence rate $1 - \theta$. -/
theorem hasConvRate_expIMH_forall {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (x : Set.Ici (0 : ℝ)) :
    HasConvRate (imhKernel expRefMeasure expTargetDens (expPropDens θ))
      (imhTarget expRefMeasure expTargetDens) x (1 - θ) := by
  have hw := imhWeightSup_exp_eq hθ hθ1
  have h0 : imhWeight expTargetDens (expPropDens θ) ⟨0, le_rfl⟩ =
      imhWeightSup expTargetDens (expPropDens θ) := (imhWeight_exp_at_zero hθ.ne').trans hw.symm
  have hexp_lip : ∀ {u v : ℝ}, 0 ≤ u → 0 ≤ v → |Real.exp (-u) - Real.exp (-v)| ≤ |u - v| := by
    have hle_case : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → |Real.exp (-u) - Real.exp (-v)| ≤ |u - v| := by
      intro u v hu huv
      have hexp_le : Real.exp (-v) ≤ Real.exp (-u) := Real.exp_le_exp.mpr (neg_le_neg huv)
      have h1 := Real.add_one_le_exp (-(v - u))
      have heu : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)
      rw [abs_of_nonneg (sub_nonneg.mpr hexp_le), abs_sub_comm u v,
        abs_of_nonneg (sub_nonneg.mpr huv)]
      have hdiff : Real.exp (-u) - Real.exp (-v) =
          Real.exp (-u) * (1 - Real.exp (-(v - u))) := by
        rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
      rw [hdiff]
      nlinarith [Real.exp_pos (-u)]
    intro u v hu hv
    rcases le_total u v with huv | hvu
    · exact hle_case hu huv
    · rw [abs_sub_comm, abs_sub_comm u v]; exact hle_case hv hvu
  have hπ_lip : ∃ s ∈ 𝓝 (⟨0, le_rfl⟩ : Set.Ici (0 : ℝ)), ∃ Kπ : ℝ≥0,
      LipschitzOnWith Kπ expTargetDens s := by
    refine ⟨univ, univ_mem, 1, LipschitzWith.lipschitzOnWith fun a b ↦ ?_⟩
    rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist, Real.dist_eq, expTargetDens_apply,
      expTargetDens_apply, Subtype.dist_eq, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal (hexp_lip a.2 b.2)
  have hp_lip : ∃ s ∈ 𝓝 (⟨0, le_rfl⟩ : Set.Ici (0 : ℝ)), ∃ Kp : ℝ≥0,
      LipschitzOnWith Kp (expPropDens θ) s := by
    refine ⟨univ, univ_mem, ⟨θ ^ 2, sq_nonneg θ⟩, LipschitzWith.lipschitzOnWith fun a b ↦ ?_⟩
    rw [edist_dist, edist_dist, Real.dist_eq, expPropDens_apply, expPropDens_apply,
      Subtype.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hθ]
    have h1 := hexp_lip (mul_nonneg hθ.le a.2) (mul_nonneg hθ.le b.2)
    rw [← mul_sub, abs_mul, abs_of_pos hθ] at h1
    have hmul : θ * |Real.exp (-(θ * (a : ℝ))) - Real.exp (-(θ * (b : ℝ)))| ≤
        θ ^ 2 * |(a : ℝ) - (b : ℝ)| := by
      calc θ * |Real.exp (-(θ * (a : ℝ))) - Real.exp (-(θ * (b : ℝ)))|
        _ ≤ θ * (θ * |(a : ℝ) - (b : ℝ)|) := mul_le_mul_of_nonneg_left h1 hθ.le
        _ = θ ^ 2 * |(a : ℝ) - (b : ℝ)| := by ring
    refine (ENNReal.ofReal_le_ofReal hmul).trans_eq ?_
    rw [ENNReal.ofReal_mul (sq_nonneg θ), ENNReal.ofReal_eq_coe_nnreal (sq_nonneg θ)]; rfl
  have hball : ∃ c₀ > (0 : ℝ), ∃ d > (0 : ℝ), ∃ r₀ > (0 : ℝ),
      ∀ r ∈ Set.Ioo (0 : ℝ) r₀,
        c₀ * r ^ d ≤ expRefMeasure.real (Metric.ball (⟨0, le_rfl⟩ : Set.Ici (0 : ℝ)) r) := by
    refine ⟨1, zero_lt_one, 1, zero_lt_one, 1, zero_lt_one, fun r hr ↦ ?_⟩
    have himg : ((↑) : Set.Ici (0 : ℝ) → ℝ) '' Metric.ball (⟨0, le_rfl⟩ : Set.Ici (0 : ℝ)) r =
        Set.Ico (0 : ℝ) r := by
      ext y; simp only [Set.mem_image, Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, sub_zero,
        Subtype.exists, exists_prop, Set.mem_Ici, Set.mem_Ico]
      exact ⟨fun ⟨z, hy0, hyr, hzy⟩ ↦ ⟨hzy ▸ hy0, hzy ▸ (by rwa [abs_of_nonneg hy0] at hyr)⟩,
        fun ⟨hy0, hyr⟩ ↦ ⟨y, hy0, by rwa [abs_of_nonneg hy0], rfl⟩⟩
    rw [one_mul, Real.rpow_one, expRefMeasure_def, Measure.real,
      Measure.comap_apply _ Subtype.val_injective
        (fun s hs ↦ (MeasurableEmbedding.subtype_coe measurableSet_Ici).measurableSet_image.mpr hs)
        _ Metric.isOpen_ball.measurableSet,
      himg, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal hr.1.le]
  have hmain := hasConvRate_imhKernel_of_attainment_locallyLipschitz expRefMeasure
    measurable_expTargetDens (measurable_expPropDens θ)
    lintegral_expTargetDens_eq_one (lintegral_expPropDens_eq_one hθ)
    expTargetDens_pos (expPropDens_pos hθ)
    ((bddAbove_range_imhWeight_exp_iff hθ).mpr hθ1) h0 hπ_lip hp_lip hball x
  rw [hw, one_div_one_div] at hmain
  exact hmain


end EveryPointConvergenceRate

end Papers.arxiv_2008_02455
