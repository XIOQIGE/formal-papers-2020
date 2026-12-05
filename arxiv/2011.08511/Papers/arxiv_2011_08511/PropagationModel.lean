module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pouya Agheli, Mohammad Javad Emadi, Hamzeh
   Beyranvand, "Designing Cost- and Energy-Efficient Cell-Free Massive MIMO Network with Fiber
   and FSO Fronthaul Links", arXiv:2011.08511 (v1), https://arxiv.org/abs/2011.08511. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Large-Scale Propagation Model, Correlated Shadowing Space, and Table II Parameters

This module formalizes the large-scale propagation model, three-slope path-loss, two-component
correlated log-normal shadowing space, and Table II benchmark parameters under standard Lean
axioms.

## Source correspondence

* Section V (`\label{Sec:Sec5}`), Eq. (21) (`\label{Eq:Eq2}`): `largeScaleFading`,
  `largeScaleFading_pos`, `largeScaleFading_nonneg`, `largeScaleFading_eq_rpow_add`,
  `largeScaleFading_eq_fromDecibel_mul`, `largeScaleFading_eq_fromDecibel_add`.
* Section V (`\label{Sec:Sec5}`), Eqs. (22)–(23) (`\label{Eq:Eq3}`, `\label{Eq:Eq4}`):
  `threeSlopePathLoss`, `threeSlopePathLoss_eq_min_on_Ioi`, `continuousOn_threeSlopePathLoss`,
  `antitoneOn_threeSlopePathLoss`, `threeSlopePathLoss_strictAntiOn`,
  `pathLossConstantOffset`, `pathLossConstantOffset_table2_domain`.
* Section V (`\label{Sec:Sec5}`), Eq. (24) (`\label{Eq:Eq5}`): `shadowingCorrelationFactor`,
  `integral_shadowingCorrelationFactor_sq`, `shadowingMeasure`, `apShadowingRV`, `ueShadowingRV`,
  `correlatedShadowingRV`, `iIndepFun_eval_shadowingMeasure`, `map_eval_shadowingMeasure`,
  `integral_correlatedShadowingRV`, `integral_correlatedShadowingRV_mul`,
  `integral_sq_correlatedShadowingRV`, `correlatedShadowingRV_zero_eq`,
  `correlatedShadowingRV_one_eq`.
* Section V (`\label{Sec:Sec5}`), Table II (`\label{Table:Tab2}`): `linearNoiseFigure`,
  `linearNoiseFigure_eq_fromDecibel`, `thermalNoisePower`, `table2NoisePower`,
  `table2PathLossOffset`, `table2NoisePower_bounds`, `table2PathLossOffset_bounds`.

## Source notes

* Table II in `Manuscript.tex:437` prints `[dB]` next to $k_B = 1.381 \times 10^{-23}$ instead
  of `[J/K]`; `thermalNoisePower` uses the standard numerical value in $\mathrm{J/K}$.
-/

public section

noncomputable section

namespace Papers.arxiv_2011_08511

open MeasureTheory ProbabilityTheory

namespace RadioPropagation

/-- Linear power conversion $10^{x / 10}$ from a decibel value $x$. -/
noncomputable def fromDecibel (x : ℝ) : ℝ := (10 : ℝ) ^ (x / 10)

private lemma fromDecibel_def (x : ℝ) : fromDecibel x = (10 : ℝ) ^ (x / 10) := by rfl

private lemma fromDecibel_pos (x : ℝ) : 0 < fromDecibel x := by
  rw [fromDecibel_def]; positivity

private lemma fromDecibel_add (x y : ℝ) :
    fromDecibel (x + y) = fromDecibel x * fromDecibel y := by
  rw [fromDecibel_def, fromDecibel_def, fromDecibel_def, add_div,
    Real.rpow_add (by norm_num : (0 : ℝ) < 10)]

/-- Thermal noise power $k_B T_0 B_s$ in Watts. -/
noncomputable def thermalNoiseWatts (k_B T_0 B_s : ℝ) : ℝ := k_B * T_0 * B_s

private lemma thermalNoiseWatts_pos {k_B T_0 B_s : ℝ}
    (hk : 0 < k_B) (hT : 0 < T_0) (hB : 0 < B_s) :
    0 < thermalNoiseWatts k_B T_0 B_s := by
  rw [thermalNoiseWatts]; exact mul_pos (mul_pos hk hT) hB

end RadioPropagation

/-! ### Three-Slope Path-Loss, Correlated Shadowing, and Benchmark Parameters -/

/-- Large-scale fading coefficient
$\beta_{mk} = 10^{\mathrm{PL}_{mk} / 10} \cdot 10^{\sigma_{\mathrm{sh}} z_{mk} / 10}$ combining
path-loss $\mathrm{PL}_{mk}$ (in dB) and log-normal shadowing with standard deviation
$\sigma_{\mathrm{sh}}$ (in dB) and correlation factor $z_{mk}$. -/
noncomputable def largeScaleFading (pl_mk σ_sh z_mk : ℝ) : ℝ :=
  RadioPropagation.fromDecibel pl_mk * RadioPropagation.fromDecibel (σ_sh * z_mk)

/-- Definitional expansion of `largeScaleFading`. -/
theorem largeScaleFading_def (pl_mk σ_sh z_mk : ℝ) :
    largeScaleFading pl_mk σ_sh z_mk =
      (10 : ℝ) ^ (pl_mk / 10) * (10 : ℝ) ^ (σ_sh * z_mk / 10) := by rfl

/-- Decibel-product representation of `largeScaleFading` via `RadioPropagation.fromDecibel`. -/
theorem largeScaleFading_eq_fromDecibel_mul (pl_mk σ_sh z_mk : ℝ) :
    largeScaleFading pl_mk σ_sh z_mk =
      RadioPropagation.fromDecibel pl_mk * RadioPropagation.fromDecibel (σ_sh * z_mk) := by rfl

/-- Combined decibel representation
$\beta_{mk} = L_{\mathrm{dB}}^{-1}(\mathrm{PL}_{mk} + \sigma_{\mathrm{sh}} z_{mk})$. -/
theorem largeScaleFading_eq_fromDecibel_add (pl_mk σ_sh z_mk : ℝ) :
    largeScaleFading pl_mk σ_sh z_mk =
      RadioPropagation.fromDecibel (pl_mk + σ_sh * z_mk) :=
  (RadioPropagation.fromDecibel_add pl_mk (σ_sh * z_mk)).symm

/-- The large-scale fading coefficient $\beta_{mk}$ is strictly positive for all real path-loss
and shadowing values. -/
theorem largeScaleFading_pos (pl_mk σ_sh z_mk : ℝ) :
    0 < largeScaleFading pl_mk σ_sh z_mk :=
  mul_pos (RadioPropagation.fromDecibel_pos pl_mk)
    (RadioPropagation.fromDecibel_pos (σ_sh * z_mk))

/-- The large-scale fading coefficient $\beta_{mk}$ is nonnegative. -/
theorem largeScaleFading_nonneg (pl_mk σ_sh z_mk : ℝ) :
    0 ≤ largeScaleFading pl_mk σ_sh z_mk :=
  (largeScaleFading_pos pl_mk σ_sh z_mk).le

/-- The large-scale fading coefficient combines into a single base-$10$ exponential
$10^{(\mathrm{PL}_{mk} + \sigma_{\mathrm{sh}} z_{mk}) / 10}$. -/
theorem largeScaleFading_eq_rpow_add (pl_mk σ_sh z_mk : ℝ) :
    largeScaleFading pl_mk σ_sh z_mk = (10 : ℝ) ^ ((pl_mk + σ_sh * z_mk) / 10) := by
  rw [largeScaleFading_eq_fromDecibel_add, RadioPropagation.fromDecibel_def]

/-- Three-slope path-loss model $\mathrm{PL}_{mk}$ (in dB) with reference distances $d_0$ and
$d_1$ and constant offset $L$:
* $-L - 35 \log_{10}(d_{mk})$ for $d_{mk} > d_1$,
* $-L - 15 \log_{10}(d_1) - 20 \log_{10}(d_{mk})$ for $d_0 < d_{mk} \le d_1$,
* $-L - 15 \log_{10}(d_1) - 20 \log_{10}(d_0)$ for $d_{mk} \le d_0$. -/
noncomputable def threeSlopePathLoss (L d0 d1 d_mk : ℝ) : ℝ :=
  if d1 < d_mk then -L - 35 * Real.logb 10 d_mk
  else if d0 < d_mk then -L - 15 * Real.logb 10 d1 - 20 * Real.logb 10 d_mk
  else -L - 15 * Real.logb 10 d1 - 20 * Real.logb 10 d0

/-- Definitional expansion of `threeSlopePathLoss`. -/
theorem threeSlopePathLoss_def (L d0 d1 d_mk : ℝ) :
    threeSlopePathLoss L d0 d1 d_mk =
      if d1 < d_mk then -L - 35 * Real.logb 10 d_mk
      else if d0 < d_mk then -L - 15 * Real.logb 10 d1 - 20 * Real.logb 10 d_mk
      else -L - 15 * Real.logb 10 d1 - 20 * Real.logb 10 d0 := by rfl

/-- Far-field regime ($d_{mk} > d_1$) of the three-slope path-loss model. -/
theorem threeSlopePathLoss_of_gt_d1 (L d0 d1 d_mk : ℝ) (h : d1 < d_mk) :
    threeSlopePathLoss L d0 d1 d_mk = -L - 35 * Real.logb 10 d_mk := by
  simp [threeSlopePathLoss_def, h]

/-- Intermediate-distance regime ($d_0 < d_{mk} \le d_1$) of the three-slope path-loss model. -/
theorem threeSlopePathLoss_of_gt_d0_le_d1 (L d0 d1 d_mk : ℝ)
    (h0 : d0 < d_mk) (h1 : d_mk ≤ d1) :
    threeSlopePathLoss L d0 d1 d_mk = -L - 15 * Real.logb 10 d1 - 20 * Real.logb 10 d_mk := by
  have hnot1 : ¬ d1 < d_mk := not_lt.mpr h1
  simp [threeSlopePathLoss_def, hnot1, h0]

/-- Near-field regime ($d_{mk} \le d_0 \le d_1$) of the three-slope path-loss model. -/
theorem threeSlopePathLoss_of_le_d0 (L d0 d1 : ℝ) {d_mk : ℝ}
    (hd : d0 ≤ d1) (h0 : d_mk ≤ d0) :
    threeSlopePathLoss L d0 d1 d_mk = -L - 15 * Real.logb 10 d1 - 20 * Real.logb 10 d0 := by
  have hnot1 : ¬ d1 < d_mk := not_lt.mpr (h0.trans hd)
  have hnot0 : ¬ d0 < d_mk := not_lt.mpr h0
  simp [threeSlopePathLoss_def, hnot1, hnot0]

/-- Value of the three-slope path-loss at the inner reference distance $d_{mk} = d_0$. -/
theorem threeSlopePathLoss_at_d0 (L d0 d1 : ℝ) (hd : d0 ≤ d1) :
    threeSlopePathLoss L d0 d1 d0 = -L - 15 * Real.logb 10 d1 - 20 * Real.logb 10 d0 :=
  threeSlopePathLoss_of_le_d0 L d0 d1 hd le_rfl

/-- Value of the three-slope path-loss at the outer reference distance $d_{mk} = d_1$, where the
intermediate and far-field formulas coincide:
$-L - 15 \log_{10}(d_1) - 20 \log_{10}(d_1) = -L - 35 \log_{10}(d_1)$. -/
theorem threeSlopePathLoss_at_d1 (L d0 d1 : ℝ) (hd : d0 ≤ d1) :
    threeSlopePathLoss L d0 d1 d1 = -L - 35 * Real.logb 10 d1 := by
  rw [threeSlopePathLoss_def]
  split_ifs with h1 h0
  · rfl
  · ring
  · have heq : d1 = d0 := le_antisymm (not_lt.mp h0) hd
    rw [heq]
    ring

/-- On `(0, ∞)` when $0 < d_0 \le d_1$, the three-slope path-loss admits the closed form
$\min(-L - 15 \log_{10}(d_1) - 20 \log_{10}(\max(d_{mk}, d_0)), -L - 35 \log_{10}(d_{mk}))$. -/
theorem threeSlopePathLoss_eq_min_on_Ioi (L : ℝ) {d0 d1 : ℝ} (hd0 : 0 < d0) (hd : d0 ≤ d1)
    {d_mk : ℝ} (hdmk : 0 < d_mk) :
    threeSlopePathLoss L d0 d1 d_mk =
      min (-L - 15 * Real.logb 10 d1 - 20 * Real.logb 10 (max d_mk d0))
        (-L - 35 * Real.logb 10 d_mk) := by
  have hd1 : 0 < d1 := lt_of_lt_of_le hd0 hd
  have hlog : ∀ {a b : ℝ}, 0 < a → a ≤ b → Real.logb 10 a ≤ Real.logb 10 b :=
    fun ha hab ↦ Real.logb_le_logb_of_le (by norm_num) ha hab
  by_cases h1 : d1 < d_mk
  · rw [threeSlopePathLoss_of_gt_d1 L d0 d1 d_mk h1, max_eq_left (hd.trans h1.le)]
    have hlog1 : Real.logb 10 d1 ≤ Real.logb 10 d_mk := hlog hd1 h1.le
    rw [min_eq_right (by linarith)]
  · have hle1 : d_mk ≤ d1 := not_lt.mp h1
    by_cases h0 : d0 < d_mk
    · rw [threeSlopePathLoss_of_gt_d0_le_d1 L d0 d1 d_mk h0 hle1, max_eq_left h0.le]
      have hlog1 : Real.logb 10 d_mk ≤ Real.logb 10 d1 := hlog hdmk hle1
      rw [min_eq_left (by linarith)]
    · have hle0 : d_mk ≤ d0 := not_lt.mp h0
      rw [threeSlopePathLoss_of_le_d0 L d0 d1 hd hle0, max_eq_right hle0]
      have hlog0 : Real.logb 10 d_mk ≤ Real.logb 10 d0 := hlog hdmk hle0
      have hlog1 : Real.logb 10 d_mk ≤ Real.logb 10 d1 := hlog hdmk (hle0.trans hd)
      rw [min_eq_left (by linarith)]

/-- The three-slope path-loss model is continuous on `(0, ∞)` whenever $0 < d_0 \le d_1$. -/
theorem continuousOn_threeSlopePathLoss (L : ℝ) {d0 d1 : ℝ} (hd0 : 0 < d0) (hd : d0 ≤ d1) :
    ContinuousOn (threeSlopePathLoss L d0 d1) (Set.Ioi 0) := by
  have hlog : ∀ {x : ℝ}, 0 < x → ContinuousAt (fun y : ℝ ↦ Real.logb 10 y) x :=
    fun hx ↦ (Real.continuousAt_log hx.ne').div_const _
  have hmin : ContinuousOn
      (fun x : ℝ ↦ min (-L - 15 * Real.logb 10 d1 - 20 * Real.logb 10 (max x d0))
        (-L - 35 * Real.logb 10 x)) (Set.Ioi 0) := by
    intro x hx
    have hx0 : 0 < x := Set.mem_Ioi.mp hx
    have hmax_pos : 0 < max x d0 := lt_of_lt_of_le hd0 (le_max_right x d0)
    have hlog_max : ContinuousAt (fun y : ℝ ↦ Real.logb 10 (max y d0)) x :=
      ContinuousAt.comp (g := fun y : ℝ ↦ Real.logb 10 y) (f := fun y : ℝ ↦ max y d0)
        (hlog hmax_pos) (continuous_id.max continuous_const).continuousAt
    have h1 : ContinuousAt
        (fun y : ℝ ↦ -L - 15 * Real.logb 10 d1 - 20 * Real.logb 10 (max y d0)) x :=
      continuousAt_const.sub (continuousAt_const.mul hlog_max)
    have h2 : ContinuousAt (fun y : ℝ ↦ -L - 35 * Real.logb 10 y) x :=
      continuousAt_const.sub (continuousAt_const.mul (hlog hx0))
    exact ContinuousAt.continuousWithinAt (Filter.Tendsto.min h1 h2)
  exact hmin.congr fun x hx ↦ threeSlopePathLoss_eq_min_on_Ioi L hd0 hd (Set.mem_Ioi.mp hx)

/-- The three-slope path-loss model is continuous at the inner breakpoint $d_0$ whenever
$0 < d_0 \le d_1$. -/
theorem continuousAt_threeSlopePathLoss_d0 (L : ℝ) {d0 d1 : ℝ} (hd0 : 0 < d0) (hd : d0 ≤ d1) :
    ContinuousAt (threeSlopePathLoss L d0 d1) d0 :=
  (continuousOn_threeSlopePathLoss L hd0 hd).continuousAt (isOpen_Ioi.mem_nhds hd0)

/-- The three-slope path-loss model is continuous at the outer breakpoint $d_1$ whenever
$0 < d_0 \le d_1$. -/
theorem continuousAt_threeSlopePathLoss_d1 (L : ℝ) {d0 d1 : ℝ} (hd0 : 0 < d0) (hd : d0 ≤ d1) :
    ContinuousAt (threeSlopePathLoss L d0 d1) d1 :=
  (continuousOn_threeSlopePathLoss L hd0 hd).continuousAt
    (isOpen_Ioi.mem_nhds (lt_of_lt_of_le hd0 hd))

/-- For $0 < d_0 \le d_1$, the three-slope path-loss function is antitone (nonincreasing with
distance) on $(0, \infty)$. -/
theorem antitoneOn_threeSlopePathLoss (L : ℝ) {d0 d1 : ℝ} (hd0 : 0 < d0) (hd : d0 ≤ d1) :
    AntitoneOn (threeSlopePathLoss L d0 d1) (Set.Ioi 0) := by
  intro x hx y hy hxy
  rw [Set.mem_Ioi] at hx hy
  have hd1 : 0 < d1 := lt_of_lt_of_le hd0 hd
  have hlog : ∀ {a b : ℝ}, 0 < a → a ≤ b → Real.logb 10 a ≤ Real.logb 10 b :=
    fun ha hab ↦ Real.logb_le_logb_of_le (by norm_num) ha hab
  simp only [threeSlopePathLoss_def]
  split_ifs with hy1 hx1 hx0 hy0 hx1' hx0'
  · linarith [hlog hx hxy]
  · linarith [hlog hd1 hy1.le, hlog hx hxy]
  · linarith [hlog hd1 hy1.le, hlog hd0 (hd.trans hy1.le)]
  · exfalso; linarith
  · linarith [hlog hx hxy]
  · linarith [hlog hd0 hy0.le]
  · exfalso; linarith
  · exfalso; linarith
  · rfl

/-- For $0 < d_0 \le d_1$, the three-slope path-loss function is strictly decreasing in distance on
$[d_0, \infty)$. -/
theorem threeSlopePathLoss_strictAntiOn (L : ℝ) {d0 d1 : ℝ} (hd0 : 0 < d0) (hd : d0 ≤ d1) :
    StrictAntiOn (threeSlopePathLoss L d0 d1) (Set.Ici d0) := by
  intro x hx y hy hxy
  rw [Set.mem_Ici] at hx hy
  have hx_pos : 0 < x := lt_of_lt_of_le hd0 hx
  have hd1 : 0 < d1 := lt_of_lt_of_le hd0 hd
  have hlog_lt : ∀ {a b : ℝ}, 0 < a → a < b → Real.logb 10 a < Real.logb 10 b :=
    fun ha hab ↦ Real.logb_lt_logb (by norm_num) ha hab
  have hlog_le : ∀ {a b : ℝ}, 0 < a → a ≤ b → Real.logb 10 a ≤ Real.logb 10 b :=
    fun ha hab ↦ Real.logb_le_logb_of_le (by norm_num) ha hab
  by_cases hy1 : d1 < y
  · rw [threeSlopePathLoss_of_gt_d1 L d0 d1 y hy1]
    by_cases hx1 : d1 < x
    · rw [threeSlopePathLoss_of_gt_d1 L d0 d1 x hx1]
      linarith [hlog_lt hx_pos hxy]
    · have hxle1 : x ≤ d1 := not_lt.mp hx1
      by_cases hx0 : d0 < x
      · rw [threeSlopePathLoss_of_gt_d0_le_d1 L d0 d1 x hx0 hxle1]
        linarith [hlog_lt hd1 hy1, hlog_le hx_pos hxle1]
      · have hx_eq : x = d0 := le_antisymm (not_lt.mp hx0) hx
        rw [hx_eq, threeSlopePathLoss_at_d0 L d0 d1 hd]
        linarith [hlog_lt hd1 hy1, hlog_le hd0 hd]
  · have hyle1 : y ≤ d1 := not_lt.mp hy1
    have hy0 : d0 < y := lt_of_le_of_lt hx hxy
    rw [threeSlopePathLoss_of_gt_d0_le_d1 L d0 d1 y hy0 hyle1]
    by_cases hx0 : d0 < x
    · rw [threeSlopePathLoss_of_gt_d0_le_d1 L d0 d1 x hx0 (hxy.le.trans hyle1)]
      linarith [hlog_lt hx_pos hxy]
    · have hx_eq : x = d0 := le_antisymm (not_lt.mp hx0) hx
      rw [hx_eq, threeSlopePathLoss_at_d0 L d0 d1 hd]
      linarith [hlog_lt hd0 hy0]

/-- Constant path-loss offset $L$ (in dB) of the Hata-COST231 propagation model as a function of
carrier frequency $f$ (in MHz), access-point antenna height $h_{\mathrm{AP}}$ (in m), and
user-equipment antenna height $h_{\mathrm{UE}}$ (in m). -/
noncomputable def pathLossConstantOffset (f h_AP h_UE : ℝ) : ℝ :=
  46.3 + 33.9 * Real.logb 10 f - 13.82 * Real.logb 10 h_AP -
    (1.1 * Real.logb 10 f - 0.7) * h_UE + (1.56 * Real.logb 10 f - 0.8)

/-- Definitional expansion of `pathLossConstantOffset`. -/
theorem pathLossConstantOffset_def (f h_AP h_UE : ℝ) :
    pathLossConstantOffset f h_AP h_UE =
      46.3 + 33.9 * Real.logb 10 f - 13.82 * Real.logb 10 h_AP -
        (1.1 * Real.logb 10 f - 0.7) * h_UE + (1.56 * Real.logb 10 f - 0.8) := by rfl

/-- The Table II Hata-COST231 parameters $(f, h_{\mathrm{AP}}, h_{\mathrm{UE}}) =
(1900\,\mathrm{MHz}, 15\,\mathrm{m}, 1.65\,\mathrm{m})$ lie in the strictly positive logarithmic
domain $f > 0$, $h_{\mathrm{AP}} > 0$, $h_{\mathrm{UE}} \ge 0$. -/
theorem pathLossConstantOffset_table2_domain :
    (0 : ℝ) < 1900 ∧ (0 : ℝ) < 15 ∧ (0 : ℝ) ≤ 1.65 := by
  norm_num

/-- Two-component shadowing correlation factor
$z_{mk} = \sqrt{\vartheta} a_m + \sqrt{1 - \vartheta} b_k$ with weight $\vartheta \in [0, 1]$,
AP obstacle shadowing component $a_m \sim \mathcal{N}(0, 1)$, and UE obstacle shadowing component
$b_k \sim \mathcal{N}(0, 1)$. -/
noncomputable def shadowingCorrelationFactor (ϑ a_m b_k : ℝ) : ℝ :=
  Real.sqrt ϑ * a_m + Real.sqrt (1 - ϑ) * b_k

/-- Definitional expansion of `shadowingCorrelationFactor`. -/
theorem shadowingCorrelationFactor_def (ϑ a_m b_k : ℝ) :
    shadowingCorrelationFactor ϑ a_m b_k = Real.sqrt ϑ * a_m + Real.sqrt (1 - ϑ) * b_k := by rfl

/-- At $\vartheta = 0$, the shadowing correlation factor depends purely on the user-equipment
component $b_k$. -/
@[simp]
theorem shadowingCorrelationFactor_zero (a_m b_k : ℝ) :
    shadowingCorrelationFactor 0 a_m b_k = b_k := by
  simp [shadowingCorrelationFactor]

/-- At $\vartheta = 1$, the shadowing correlation factor depends purely on the access-point
component $a_m$. -/
@[simp]
theorem shadowingCorrelationFactor_one (a_m b_k : ℝ) :
    shadowingCorrelationFactor 1 a_m b_k = a_m := by
  simp [shadowingCorrelationFactor]

/-- For $\vartheta \in [0, 1]$, the squared weights of the AP and UE shadowing components sum to
one: $(\sqrt{\vartheta})^2 + (\sqrt{1 - \vartheta})^2 = 1$. -/
theorem sq_sqrt_add_sq_sqrt_sub_one {ϑ : ℝ} (h0 : 0 ≤ ϑ) (h1 : ϑ ≤ 1) :
    (Real.sqrt ϑ) ^ 2 + (Real.sqrt (1 - ϑ)) ^ 2 = 1 := by
  rw [Real.sq_sqrt h0, Real.sq_sqrt (sub_nonneg.mpr h1)]
  ring

/-- Under independent standard real Gaussian laws $a_m \sim \mathcal{N}(0, 1)$ and
$b_k \sim \mathcal{N}(0, 1)$, the shadowing correlation factor
$z_{mk} = \sqrt{\vartheta} a_m + \sqrt{1 - \vartheta} b_k$ has unit second moment for every
$\vartheta \in [0, 1]$. -/
theorem integral_shadowingCorrelationFactor_sq {ϑ : ℝ} (h0 : 0 ≤ ϑ) (h1 : ϑ ≤ 1) :
    ∫ p : ℝ × ℝ, (shadowingCorrelationFactor ϑ p.1 p.2) ^ 2
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = 1 := by
  let μ : Measure ℝ := gaussianReal 0 1
  have hmean : ∫ x : ℝ, x ∂μ = 0 := integral_id_gaussianReal
  have hsq : ∫ x : ℝ, x ^ 2 ∂μ = 1 := by
    simpa [μ] using TauCeti.Probability.integral_sq_gaussianReal 0 1
  have hint1 : Integrable (fun x : ℝ ↦ x) μ :=
    (memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl
  have hint2 : Integrable (fun x : ℝ ↦ x ^ 2) μ :=
    (memLp_id_gaussianReal' 2 (by simp)).integrable_sq
  have hfst2 : Integrable (fun p : ℝ × ℝ ↦ (Real.sqrt ϑ) ^ 2 * p.1 ^ 2) (μ.prod μ) :=
    (hint2.comp_fst μ).const_mul _
  have hsnd2 : Integrable (fun p : ℝ × ℝ ↦ (Real.sqrt (1 - ϑ)) ^ 2 * p.2 ^ 2) (μ.prod μ) :=
    (hint2.comp_snd μ).const_mul _
  have hsum2 :
      Integrable (fun p : ℝ × ℝ ↦
        (Real.sqrt ϑ) ^ 2 * p.1 ^ 2 + (Real.sqrt (1 - ϑ)) ^ 2 * p.2 ^ 2) (μ.prod μ) :=
    hfst2.add hsnd2
  have hcross :
      Integrable (fun p : ℝ × ℝ ↦
        (2 * Real.sqrt ϑ * Real.sqrt (1 - ϑ)) * (p.1 * p.2)) (μ.prod μ) :=
    (hint1.mul_prod hint1).const_mul _
  have hexpand :
      (fun p : ℝ × ℝ ↦ (shadowingCorrelationFactor ϑ p.1 p.2) ^ 2) =
        fun p : ℝ × ℝ ↦
          ((Real.sqrt ϑ) ^ 2 * p.1 ^ 2 + (Real.sqrt (1 - ϑ)) ^ 2 * p.2 ^ 2) +
            (2 * Real.sqrt ϑ * Real.sqrt (1 - ϑ)) * (p.1 * p.2) := by
    ext p
    rw [shadowingCorrelationFactor_def]
    ring
  rw [hexpand,
    integral_add hsum2 hcross,
    integral_add hfst2 hsnd2,
    integral_const_mul, integral_const_mul, integral_const_mul]
  have Ifst : ∫ p : ℝ × ℝ, p.1 ^ 2 ∂(μ.prod μ) = 1 := by
    have h := integral_prod_mul (μ := μ) (ν := μ) (fun x : ℝ ↦ x ^ 2) (fun _ : ℝ ↦ (1 : ℝ))
    simpa [hsq] using h
  have Isnd : ∫ p : ℝ × ℝ, p.2 ^ 2 ∂(μ.prod μ) = 1 := by
    have h := integral_prod_mul (μ := μ) (ν := μ) (fun _ : ℝ ↦ (1 : ℝ)) (fun y : ℝ ↦ y ^ 2)
    simpa [hsq] using h
  have Icross : ∫ p : ℝ × ℝ, p.1 * p.2 ∂(μ.prod μ) = 0 := by
    rw [integral_prod_mul (μ := μ) (ν := μ) (fun x : ℝ ↦ x) (fun y : ℝ ↦ y), hmean, zero_mul]
  rw [Ifst, Isnd, Icross, mul_one, mul_one, mul_zero, add_zero]
  exact sq_sqrt_add_sq_sqrt_sub_one h0 h1

/-- Linear receiver noise figure $\mathrm{NF} = 10^{\mathrm{NF}_{\mathrm{dB}} / 10}$ from its
decibel value $\mathrm{NF}_{\mathrm{dB}}$. -/
noncomputable def linearNoiseFigure (NF_dB : ℝ) : ℝ :=
  RadioPropagation.fromDecibel NF_dB

/-- Definitional expansion of `linearNoiseFigure`. -/
theorem linearNoiseFigure_def (NF_dB : ℝ) :
    linearNoiseFigure NF_dB = (10 : ℝ) ^ (NF_dB / 10) := by rfl

/-- Representation of `linearNoiseFigure` via `RadioPropagation.fromDecibel`. -/
theorem linearNoiseFigure_eq_fromDecibel (NF_dB : ℝ) :
    linearNoiseFigure NF_dB = RadioPropagation.fromDecibel NF_dB := by rfl

/-- The linear noise figure is strictly positive for every decibel noise figure. -/
theorem linearNoiseFigure_pos (NF_dB : ℝ) : 0 < linearNoiseFigure NF_dB :=
  RadioPropagation.fromDecibel_pos NF_dB

/-- Receiver thermal noise power $\delta^2 = k_B \cdot T_0 \cdot B_s \cdot \mathrm{NF}$ at each
access point, where $k_B$ is the Boltzmann constant, $T_0$ is the noise temperature, $B_s$ is the
system bandwidth, and $\mathrm{NF} = 10^{\mathrm{NF}_{\mathrm{dB}} / 10}$ is the linear noise
figure. -/
noncomputable def thermalNoisePower (k_B T_0 B_s NF_dB : ℝ) : ℝ :=
  RadioPropagation.thermalNoiseWatts k_B T_0 B_s * linearNoiseFigure NF_dB

/-- Definitional expansion of `thermalNoisePower`. -/
theorem thermalNoisePower_def (k_B T_0 B_s NF_dB : ℝ) :
    thermalNoisePower k_B T_0 B_s NF_dB = k_B * T_0 * B_s * linearNoiseFigure NF_dB := by rfl

/-- The receiver thermal noise power is strictly positive whenever $k_B > 0$, $T_0 > 0$, and
$B_s > 0$. -/
theorem thermalNoisePower_pos {k_B T_0 B_s : ℝ} (hk : 0 < k_B) (hT : 0 < T_0) (hB : 0 < B_s)
    (NF_dB : ℝ) : 0 < thermalNoisePower k_B T_0 B_s NF_dB :=
  mul_pos (RadioPropagation.thermalNoiseWatts_pos hk hT hB) (linearNoiseFigure_pos NF_dB)

/-- Benchmark receiver thermal noise power
$\delta^2 = k_B T_0 B_s \mathrm{NF}$ at $k_B = 1.381 \times 10^{-23}\,\mathrm{J/K}$,
$T_0 = 290\,\mathrm{K}$, $B_s = 20\,\mathrm{MHz}$, and
$\mathrm{NF}_{\mathrm{dB}} = 9\,\mathrm{dB}$. -/
noncomputable def table2NoisePower : ℝ :=
  thermalNoisePower 1.381e-23 290 20e6 9

/-- Definitional expansion of `table2NoisePower`. -/
theorem table2NoisePower_def :
    table2NoisePower = thermalNoisePower 1.381e-23 290 20e6 9 := by rfl

/-- The benchmark thermal noise power `table2NoisePower` is strictly positive. -/
theorem table2NoisePower_pos : 0 < table2NoisePower :=
  thermalNoisePower_pos (by norm_num) (by norm_num) (by norm_num) 9

/-- Benchmark constant path-loss offset $L$ (in dB) at carrier frequency
$f = 1.9\,\mathrm{GHz} = 1900\,\mathrm{MHz}$,
AP antenna height $h_{\mathrm{AP}} = 15\,\mathrm{m}$,
and UE antenna height $h_{\mathrm{UE}} = 1.65\,\mathrm{m}$. -/
noncomputable def table2PathLossOffset : ℝ :=
  pathLossConstantOffset 1900 15 1.65

/-- Definitional expansion of `table2PathLossOffset`. -/
theorem table2PathLossOffset_def :
    table2PathLossOffset = pathLossConstantOffset 1900 15 1.65 := by rfl

/-! ### Joint Correlated Shadowing Probability Space for $M$ APs and $K$ UEs -/

/-- Joint probability measure over the `M` AP shadowing components $a_m \sim \mathcal{N}(0, 1)$
and `K` UE shadowing components $b_k \sim \mathcal{N}(0, 1)$, modeled as an $(M + K)$-fold
product of independent standard real Gaussian measures. -/
def shadowingMeasure (M K : ℕ) : Measure (Fin M ⊕ Fin K → ℝ) :=
  Measure.pi (fun _ : Fin M ⊕ Fin K ↦ gaussianReal 0 1)

/-- Definitional expansion of `shadowingMeasure`. -/
theorem shadowingMeasure_def (M K : ℕ) :
    shadowingMeasure M K = Measure.pi (fun _ : Fin M ⊕ Fin K ↦ gaussianReal 0 1) := by rfl

instance instIsProbabilityMeasureShadowingMeasure (M K : ℕ) :
    IsProbabilityMeasure (shadowingMeasure M K) := by
  rw [shadowingMeasure_def]
  infer_instance

/-- Access-point obstacle shadowing random variable $a_m \sim \mathcal{N}(0, 1)$ at AP `m`. -/
def apShadowingRV {M K : ℕ} (m : Fin M) (x : Fin M ⊕ Fin K → ℝ) : ℝ :=
  x (Sum.inl m)

/-- Definitional expansion of `apShadowingRV`. -/
theorem apShadowingRV_def {M K : ℕ} (m : Fin M) (x : Fin M ⊕ Fin K → ℝ) :
    apShadowingRV m x = x (Sum.inl m) := by rfl

/-- User-equipment obstacle shadowing random variable $b_k \sim \mathcal{N}(0, 1)$ at UE `k`. -/
def ueShadowingRV {M K : ℕ} (k : Fin K) (x : Fin M ⊕ Fin K → ℝ) : ℝ :=
  x (Sum.inr k)

/-- Definitional expansion of `ueShadowingRV`. -/
theorem ueShadowingRV_def {M K : ℕ} (k : Fin K) (x : Fin M ⊕ Fin K → ℝ) :
    ueShadowingRV k x = x (Sum.inr k) := by rfl

/-- Two-component correlated shadowing random variable
$z_{mk}(x) = \sqrt{\vartheta} a_m(x) + \sqrt{1 - \vartheta} b_k(x)$ on the joint shadowing
probability space `shadowingMeasure M K`. -/
def correlatedShadowingRV {M K : ℕ} (ϑ : ℝ) (m : Fin M) (k : Fin K)
    (x : Fin M ⊕ Fin K → ℝ) : ℝ :=
  shadowingCorrelationFactor ϑ (apShadowingRV m x) (ueShadowingRV k x)

/-- Definitional expansion of `correlatedShadowingRV`. -/
theorem correlatedShadowingRV_def {M K : ℕ} (ϑ : ℝ) (m : Fin M) (k : Fin K)
    (x : Fin M ⊕ Fin K → ℝ) :
    correlatedShadowingRV ϑ m k x =
      shadowingCorrelationFactor ϑ (apShadowingRV m x) (ueShadowingRV k x) := by rfl

/-- The coordinate projections $(a_m)_{m < M}$ and $(b_k)_{k < K}$ are mutually independent
under `shadowingMeasure M K`. -/
theorem iIndepFun_eval_shadowingMeasure (M K : ℕ) :
    iIndepFun (fun i (x : Fin M ⊕ Fin K → ℝ) ↦ x i) (shadowingMeasure M K) := by
  rw [shadowingMeasure_def]
  exact iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id

/-- Each coordinate marginal of `shadowingMeasure M K` is the standard real Gaussian law
$\mathcal{N}(0, 1)$. -/
theorem map_eval_shadowingMeasure (M K : ℕ) (i : Fin M ⊕ Fin K) :
    (shadowingMeasure M K).map (fun x ↦ x i) = gaussianReal 0 1 := by
  rw [shadowingMeasure_def]
  exact (measurePreserving_eval (fun _ : Fin M ⊕ Fin K ↦ gaussianReal 0 1) i).map_eq

private theorem measurePreserving_eval_shadowingMeasure (M K : ℕ) (i : Fin M ⊕ Fin K) :
    MeasurePreserving (Function.eval i) (shadowingMeasure M K) (gaussianReal 0 1) := by
  rw [shadowingMeasure_def]
  exact measurePreserving_eval _ i

private theorem integrable_eval_shadowingMeasure (M K : ℕ) (i : Fin M ⊕ Fin K) :
    Integrable (fun x : Fin M ⊕ Fin K → ℝ ↦ x i) (shadowingMeasure M K) :=
  (measurePreserving_eval_shadowingMeasure M K i).integrable_comp_of_integrable
    ((memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl)

private theorem integrable_sq_eval_shadowingMeasure (M K : ℕ) (i : Fin M ⊕ Fin K) :
    Integrable (fun x : Fin M ⊕ Fin K → ℝ ↦ (x i) ^ 2) (shadowingMeasure M K) :=
  (measurePreserving_eval_shadowingMeasure M K i).integrable_comp_of_integrable
    ((memLp_id_gaussianReal' 2 (by simp)).integrable_sq)

private theorem integrable_mul_eval_shadowingMeasure (M K : ℕ) (i j : Fin M ⊕ Fin K) :
    Integrable (fun x : Fin M ⊕ Fin K → ℝ ↦ x i * x j) (shadowingMeasure M K) := by
  by_cases hij : i = j
  · subst hij
    simpa [sq] using integrable_sq_eval_shadowingMeasure M K i
  · exact ((iIndepFun_eval_shadowingMeasure M K).indepFun hij).integrable_mul
      (integrable_eval_shadowingMeasure M K i) (integrable_eval_shadowingMeasure M K j)

private theorem integral_eval_shadowingMeasure (M K : ℕ) (i : Fin M ⊕ Fin K) :
    ∫ x : Fin M ⊕ Fin K → ℝ, x i ∂shadowingMeasure M K = 0 := by
  have hmap : ∫ y : ℝ, y ∂((shadowingMeasure M K).map (fun x ↦ x i)) =
      ∫ x : Fin M ⊕ Fin K → ℝ, x i ∂shadowingMeasure M K :=
    integral_map (measurable_pi_apply i).aemeasurable measurable_id'.aestronglyMeasurable
  rw [← hmap, map_eval_shadowingMeasure, integral_id_gaussianReal]

private theorem integral_mul_eval_shadowingMeasure (M K : ℕ) (i j : Fin M ⊕ Fin K) :
    ∫ x : Fin M ⊕ Fin K → ℝ, x i * x j ∂shadowingMeasure M K = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hmap : ∫ y : ℝ, y ^ 2 ∂((shadowingMeasure M K).map (fun x ↦ x i)) =
        ∫ x : Fin M ⊕ Fin K → ℝ, (x i) ^ 2 ∂shadowingMeasure M K :=
      integral_map (measurable_pi_apply i).aemeasurable (by fun_prop)
    have hsq : (fun x : Fin M ⊕ Fin K → ℝ ↦ x i * x i) = fun x ↦ (x i) ^ 2 := by
      ext x; ring
    rw [hsq, ← hmap, map_eval_shadowingMeasure]
    simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
  · simp only [hij, ↓reduceIte]
    have hind := (iIndepFun_eval_shadowingMeasure M K).indepFun hij
    rw [hind.integral_fun_mul_eq_mul_integral
      (measurable_pi_apply i).aestronglyMeasurable
      (measurable_pi_apply j).aestronglyMeasurable,
      integral_eval_shadowingMeasure, zero_mul]

/-- Every correlated shadowing factor $z_{mk}$ has zero mean under `shadowingMeasure M K`. -/
@[simp]
theorem integral_correlatedShadowingRV {M K : ℕ} (ϑ : ℝ) (m : Fin M) (k : Fin K) :
    ∫ x, correlatedShadowingRV ϑ m k x ∂shadowingMeasure M K = 0 := by
  have hexpand :
      (fun x : Fin M ⊕ Fin K → ℝ ↦ correlatedShadowingRV ϑ m k x) =
        fun x ↦ Real.sqrt ϑ * x (Sum.inl m) + Real.sqrt (1 - ϑ) * x (Sum.inr k) := by
    ext x
    rw [correlatedShadowingRV_def, shadowingCorrelationFactor_def, apShadowingRV_def,
      ueShadowingRV_def]
  have hint1 : Integrable (fun x : Fin M ⊕ Fin K → ℝ ↦ Real.sqrt ϑ * x (Sum.inl m))
      (shadowingMeasure M K) :=
    (integrable_eval_shadowingMeasure M K (Sum.inl m)).const_mul _
  have hint2 : Integrable (fun x : Fin M ⊕ Fin K → ℝ ↦ Real.sqrt (1 - ϑ) * x (Sum.inr k))
      (shadowingMeasure M K) :=
    (integrable_eval_shadowingMeasure M K (Sum.inr k)).const_mul _
  rw [hexpand, integral_add hint1 hint2, integral_const_mul, integral_const_mul,
    integral_eval_shadowingMeasure, integral_eval_shadowingMeasure, mul_zero, mul_zero, add_zero]

/-- Pairwise covariance of the correlated shadowing random variables under `shadowingMeasure M K`:
for $\vartheta \in [0, 1]$,
$\mathbb{E}[z_{mk} z_{m'k'}] =
\vartheta \mathbf{1}_{m = m'} + (1 - \vartheta) \mathbf{1}_{k = k'}$. -/
theorem integral_correlatedShadowingRV_mul {M K : ℕ} {ϑ : ℝ} (h0 : 0 ≤ ϑ) (h1 : ϑ ≤ 1)
    (m m' : Fin M) (k k' : Fin K) :
    ∫ x, correlatedShadowingRV ϑ m k x * correlatedShadowingRV ϑ m' k' x ∂shadowingMeasure M K =
      (if m = m' then ϑ else 0) + (if k = k' then 1 - ϑ else 0) := by
  let ca := Real.sqrt ϑ * Real.sqrt ϑ
  let cc := Real.sqrt ϑ * Real.sqrt (1 - ϑ)
  let cb := Real.sqrt (1 - ϑ) * Real.sqrt (1 - ϑ)
  let fa : (Fin M ⊕ Fin K → ℝ) → ℝ := fun x ↦ ca * (x (Sum.inl m) * x (Sum.inl m'))
  let fab : (Fin M ⊕ Fin K → ℝ) → ℝ := fun x ↦ cc * (x (Sum.inl m) * x (Sum.inr k'))
  let fba : (Fin M ⊕ Fin K → ℝ) → ℝ := fun x ↦ cc * (x (Sum.inr k) * x (Sum.inl m'))
  let fb : (Fin M ⊕ Fin K → ℝ) → ℝ := fun x ↦ cb * (x (Sum.inr k) * x (Sum.inr k'))
  have ha : Integrable fa (shadowingMeasure M K) :=
    (integrable_mul_eval_shadowingMeasure M K (Sum.inl m) (Sum.inl m')).const_mul _
  have hab : Integrable fab (shadowingMeasure M K) :=
    (integrable_mul_eval_shadowingMeasure M K (Sum.inl m) (Sum.inr k')).const_mul _
  have hba : Integrable fba (shadowingMeasure M K) :=
    (integrable_mul_eval_shadowingMeasure M K (Sum.inr k) (Sum.inl m')).const_mul _
  have hb : Integrable fb (shadowingMeasure M K) :=
    (integrable_mul_eval_shadowingMeasure M K (Sum.inr k) (Sum.inr k')).const_mul _
  have hexpand :
      (fun x : Fin M ⊕ Fin K → ℝ ↦
        correlatedShadowingRV ϑ m k x * correlatedShadowingRV ϑ m' k' x) =
        (fa + fab) + (fba + fb) := by
    ext x
    rw [correlatedShadowingRV_def, correlatedShadowingRV_def, shadowingCorrelationFactor_def,
      shadowingCorrelationFactor_def, apShadowingRV_def, apShadowingRV_def,
      ueShadowingRV_def, ueShadowingRV_def]
    simp only [Pi.add_apply, fa, fab, fba, fb, ca, cc, cb]
    ring
  rw [hexpand, integral_add' (ha.add hab) (hba.add hb), integral_add' ha hab,
    integral_add' hba hb]
  have hca : ca = ϑ := Real.mul_self_sqrt h0
  have hcb : cb = 1 - ϑ := Real.mul_self_sqrt (sub_nonneg.mpr h1)
  simp [fa, fab, fba, fb, integral_const_mul, integral_mul_eval_shadowingMeasure, hca, hcb]

/-- Every correlated shadowing random variable $z_{mk}$ has unit second moment under
`shadowingMeasure M K` for $\vartheta \in [0, 1]$. -/
theorem integral_sq_correlatedShadowingRV {M K : ℕ} {ϑ : ℝ} (h0 : 0 ≤ ϑ) (h1 : ϑ ≤ 1)
    (m : Fin M) (k : Fin K) :
    ∫ x, (correlatedShadowingRV ϑ m k x) ^ 2 ∂shadowingMeasure M K = 1 := by
  have hsq : (fun x : Fin M ⊕ Fin K → ℝ ↦ (correlatedShadowingRV ϑ m k x) ^ 2) =
      fun x ↦ correlatedShadowingRV ϑ m k x * correlatedShadowingRV ϑ m k x := by
    ext x; ring
  rw [hsq, integral_correlatedShadowingRV_mul h0 h1 m m k k]
  simp

/-- At $\vartheta = 0$, `correlatedShadowingRV 0 m k x` equals `ueShadowingRV k x`, independent of
the access point `m`. -/
@[simp]
theorem correlatedShadowingRV_zero_eq {M K : ℕ} (m : Fin M) (k : Fin K)
    (x : Fin M ⊕ Fin K → ℝ) :
    correlatedShadowingRV 0 m k x = ueShadowingRV k x := by
  rw [correlatedShadowingRV_def, shadowingCorrelationFactor_zero]

/-- At $\vartheta = 0$, the shadowing experienced by UE `k` is identical across all APs `m₁` and
`m₂`. -/
theorem correlatedShadowingRV_zero_indep_ap {M K : ℕ} (m₁ m₂ : Fin M) (k : Fin K)
    (x : Fin M ⊕ Fin K → ℝ) :
    correlatedShadowingRV 0 m₁ k x = correlatedShadowingRV 0 m₂ k x := by
  simp

/-- At $\vartheta = 1$, `correlatedShadowingRV 1 m k x` equals `apShadowingRV m x`, independent of
the user equipment `k`. -/
@[simp]
theorem correlatedShadowingRV_one_eq {M K : ℕ} (m : Fin M) (k : Fin K)
    (x : Fin M ⊕ Fin K → ℝ) :
    correlatedShadowingRV 1 m k x = apShadowingRV m x := by
  rw [correlatedShadowingRV_def, shadowingCorrelationFactor_one]

/-- At $\vartheta = 1$, the shadowing experienced by AP `m` is identical across all UEs `k₁` and
`k₂`. -/
theorem correlatedShadowingRV_one_indep_ue {M K : ℕ} (m : Fin M) (k₁ k₂ : Fin K)
    (x : Fin M ⊕ Fin K → ℝ) :
    correlatedShadowingRV 1 m k₁ x = correlatedShadowingRV 1 m k₂ x := by
  simp

/-! ### Verified Table II Numerical Bounds -/

private lemma pow_rpow_div (p q : ℝ) (n m : ℕ) (hq : q = n) (hp : p = m) (hq0 : q ≠ 0) :
    ((10 : ℝ) ^ (p / q)) ^ n = (10 : ℝ) ^ m := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← hq, div_mul_cancel₀ _ hq0, hp,
    Real.rpow_natCast]

/-- Verified tight bounds on the Table II receiver thermal noise power:
$6.3621 \times 10^{-13} < \delta^2 < 6.3630 \times 10^{-13}\,\mathrm{W}$. -/
theorem table2NoisePower_bounds :
    6.3621e-13 < table2NoisePower ∧ table2NoisePower < 6.3630e-13 := by
  rw [table2NoisePower_def, thermalNoisePower_def, linearNoiseFigure_def]
  have hlow : (7943 / 1000 : ℝ) < (10 : ℝ) ^ ((9 : ℝ) / 10) := by
    refine lt_of_pow_lt_pow_left₀ 10 (by positivity) ?_
    rw [pow_rpow_div 9 10 10 9 (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hupp : (10 : ℝ) ^ ((9 : ℝ) / 10) < (7944 / 1000 : ℝ) := by
    refine lt_of_pow_lt_pow_left₀ 10 (by norm_num) ?_
    rw [pow_rpow_div 9 10 10 9 (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  constructor <;> nlinarith

/-- Verified bounds on the Table II Hata-COST231 constant path-loss offset:
$140 < L < 141\,\mathrm{dB}$. -/
theorem table2PathLossOffset_bounds :
    140 < table2PathLossOffset ∧ table2PathLossOffset < 141 := by
  rw [table2PathLossOffset_def, pathLossConstantOffset_def]
  have h1900_low : (59 : ℝ) / 18 < Real.logb 10 1900 := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]
    apply lt_of_pow_lt_pow_left₀ 18 (by norm_num)
    rw [pow_rpow_div 59 18 18 59 (by norm_num) (by norm_num) (by norm_num)]
    have hpow : (10 : ℝ) ^ 23 < (19 : ℝ) ^ 18 := by norm_num
    calc
      (10 : ℝ) ^ 59 = (10 : ℝ) ^ 23 * (10 : ℝ) ^ 36 := by norm_num
      _ < (19 : ℝ) ^ 18 * (10 : ℝ) ^ 36 := by gcongr
      _ = (1900 : ℝ) ^ 18 := by norm_num
  have h1900_upp : Real.logb 10 1900 < (3.28 : ℝ) := by
    have h328 : (3.28 : ℝ) = (82 : ℝ) / 25 := by norm_num
    rw [h328, Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
    apply lt_of_pow_lt_pow_left₀ 25 (by positivity)
    rw [pow_rpow_div 82 25 25 82 (by norm_num) (by norm_num) (by norm_num)]
    have hpow : (19 : ℝ) ^ 25 < (10 : ℝ) ^ 32 := by norm_num
    calc
      (1900 : ℝ) ^ 25 = (19 : ℝ) ^ 25 * (10 : ℝ) ^ 50 := by norm_num
      _ < (10 : ℝ) ^ 32 * (10 : ℝ) ^ 50 := by gcongr
      _ = (10 : ℝ) ^ 82 := by norm_num
  have h15_low : (7 : ℝ) / 6 < Real.logb 10 15 := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]
    apply lt_of_pow_lt_pow_left₀ 6 (by norm_num)
    rw [pow_rpow_div 7 6 6 7 (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have h15_upp : Real.logb 10 15 < (13 : ℝ) / 11 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
    apply lt_of_pow_lt_pow_left₀ 11 (by positivity)
    rw [pow_rpow_div 13 11 11 13 (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  constructor <;> linarith

end Papers.arxiv_2011_08511
