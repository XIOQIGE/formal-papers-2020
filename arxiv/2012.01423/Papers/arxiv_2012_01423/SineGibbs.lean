module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. B. Paris, "On some F\'ejer-type
   trigonometric sums", arXiv:2012.01423, https://arxiv.org/abs/2012.01423. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_01423.BasicSums

import PaperLib.Analysis.SpecialFunctions.Sinc
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Fejér Sine Sums: Sawtooth Convergence, Gibbs Limits, and Uniform Bounds

Analytic convergence, Gibbs scaling behavior, and uniform amplitude bounds for the classical
Fejér sine partial sums $s_n(x) = \sum_{k=1}^n \frac{\sin(kx)}{k}$ in R. B. Paris, *On some
F\'ejer-type trigonometric sums* (`arXiv:2012.01423v1`). Building on the Fejér–Jackson
positivity and Taylor envelopes from `Papers.arxiv_2012_01423.BasicSums`, this module
establishes the exact Dirichlet-kernel integration-by-parts remainder formula, pointwise sawtooth
convergence away from $2\pi\mathbb{Z}$, Gibbs scaling limits $s_n(c/(n+1)) \to \mathrm{Si}(c)$,
decimal bounds for $\mathrm{Si}(\pi)$, the uniform bound $|s_n(x)| < 2$, and odd-multiple
positivity intervals. All declarations live strictly in `namespace Papers.arxiv_2012_01423`
under standard Lean axioms.

## Main declarations

* **IBP Dirichlet-kernel representation and sawtooth convergence**:
  `fejerSineSum_sub_eq_neg_integral`, `abs_fejerSineSum_sub_le_sub`, `abs_fejerSineSum_sub_le`,
  `tendsto_fejerSineSum_atTop`, `tendsto_fejerSineSum_sawtooth`,
  `tendsto_fejerSineSum_mul_sawtooth`, `tendsto_fejerSineSum_mul_of_mem_Ioo`.
* **Gibbs scaling limits and $\mathrm{Si}(\pi)$ enclosure**:
  `tendsto_fejerSineSum_div_add_one`, `tendsto_fejerSineSum_gibbs_peak`,
  `sineIntegral_pi_bounds`.
* **Uniform bound and odd-multiple positivity**:
  `abs_fejerSineSum_lt_two`, `bddAbove_range_abs_fejerSineSum`,
  `iSup_abs_fejerSineSum_le_two`, `sSup_abs_fejerSineSum_Ioo_le_two`,
  `fejerSineSum_mul_pos_of_mem_Ioo`.

## Source correspondence

* `FejerSums.tex` (`arXiv:2012.01423v1`):
  - §2.1(ii) `\label{e221b}` (lines 146–149): `fejerSineSum_sub_eq_neg_integral`,
    `abs_fejerSineSum_sub_le_sub`, `abs_fejerSineSum_sub_le`, `tendsto_fejerSineSum_atTop`,
    `tendsto_fejerSineSum_sawtooth`, `tendsto_fejerSineSum_mul_sawtooth`,
    `tendsto_fejerSineSum_mul_of_mem_Ioo`, `tendsto_fejerSineSum_div_add_one`,
    `tendsto_fejerSineSum_gibbs_peak`, `sineIntegral_pi_bounds`, `abs_fejerSineSum_lt_two`,
    `bddAbove_range_abs_fejerSineSum`, `iSup_abs_fejerSineSum_le_two`,
    `sSup_abs_fejerSineSum_Ioo_le_two`.
  - §2.1(iii) `\label{e221c}` (lines 152–155): `fejerSineSum_mul_pos_of_mem_Ioo`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2012_01423

open Filter MeasureTheory Set Real intervalIntegral
open scoped Topology Real Nat

/-! ### IBP Dirichlet-kernel representation and sawtooth convergence -/

/-- Exact integral formula
$s_n(x) - \frac{\pi - x}{2} = -\int_x^\pi \frac{\sin((n + 1/2)t)}{2\sin(t/2)}\,dt$
for $x \in (0, \pi]$. -/
theorem fejerSineSum_sub_eq_neg_integral (n : ℕ) {x : ℝ} (hx : x ∈ Ioc 0 π) :
    fejerSineSum n x - (π - x) / 2 =
      -∫ t in x..π, sin ((n + 1 / 2 : ℝ) * t) / (2 * sin (t / 2)) := by
  have hsin_ne : ∀ t ∈ uIcc x π, 2 * sin (t / 2) ≠ 0 := fun t ht ↦ by
    rw [uIcc_of_le hx.2] at ht
    have ht_pos : 0 < t := hx.1.trans_le ht.1
    have hs : 0 < sin (t / 2) :=
      sin_pos_of_mem_Ioo ⟨by linarith [ht_pos], by linarith [ht.2, pi_pos]⟩
    linarith
  have hd : ∀ t ∈ uIcc x π,
      HasDerivAt (fun u : ℝ ↦ fejerSineSum n u - (π - u) / 2)
        (sin ((n + 1 / 2 : ℝ) * t) / (2 * sin (t / 2))) t := fun t ht ↦ by
    have hs : 2 * sin (t / 2) ≠ 0 := hsin_ne t ht
    have hsub : HasDerivAt (fun u : ℝ ↦ (π - u) / 2) (-1 / 2) t := by
      simpa using ((hasDerivAt_id' t).const_sub π).div_const 2
    have hdf := (hasDerivAt_fejerSineSum n t).sub hsub
    refine hdf.congr_deriv ?_
    have hfac := deriv_fejerSineSum_mul_sin_half n t
    rw [deriv_fejerSineSum] at hfac
    have htrig : 2 * (cos ((n + 1 : ℝ) * t / 2) * sin (n * t / 2)) =
        sin ((n + 1 / 2 : ℝ) * t) - sin (t / 2) := by
      have hsum : (n + 1 / 2 : ℝ) * t = (n + 1 : ℝ) * t / 2 + n * t / 2 := by ring
      have hdiff : t / 2 = (n + 1 : ℝ) * t / 2 - n * t / 2 := by ring
      rw [hsum, hdiff, sin_add, sin_sub]
      ring
    apply eq_div_of_mul_eq hs
    linear_combination 2 * hfac + htrig
  have hcont : ContinuousOn (fun t : ℝ ↦ sin ((n + 1 / 2 : ℝ) * t) / (2 * sin (t / 2)))
      (uIcc x π) :=
    (continuous_sin.comp (by fun_prop)).continuousOn.div
      (continuous_const.mul (continuous_sin.comp (by fun_prop))).continuousOn hsin_ne
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable
  have hpi : fejerSineSum n π - (π - π) / 2 = 0 := by simp
  linarith

/-- Sharp IBP Dirichlet-kernel remainder estimate for $s_n(x)$ on $(0, \pi]$. -/
theorem abs_fejerSineSum_sub_le_sub (n : ℕ) {x : ℝ} (hx : x ∈ Ioc 0 π) :
    |fejerSineSum n x - (π - x) / 2| ≤
      1 / (((n : ℝ) + 1 / 2) * sin (x / 2)) - 1 / (2 * ((n : ℝ) + 1 / 2)) := by
  rw [fejerSineSum_sub_eq_neg_integral n hx, abs_neg]
  set a : ℝ := (n : ℝ) + 1 / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hsin_pos : ∀ t ∈ uIcc x π, 0 < sin (t / 2) := fun t ht ↦ by
    rw [uIcc_of_le hx.2] at ht
    exact sin_pos_of_mem_Ioo ⟨by linarith [hx.1, ht.1], by linarith [ht.2, pi_pos]⟩
  let u : ℝ → ℝ := fun t ↦ 1 / (2 * sin (t / 2))
  let u' : ℝ → ℝ := fun t ↦ -cos (t / 2) / (4 * sin (t / 2) ^ 2)
  let v : ℝ → ℝ := fun t ↦ -cos (a * t) / a
  let v' : ℝ → ℝ := fun t ↦ sin (a * t)
  have hu : ∀ t ∈ uIcc x π, HasDerivAt u (u' t) t := fun t ht ↦ by
    have hs : sin (t / 2) ≠ 0 := (hsin_pos t ht).ne'
    have h2s : 2 * sin (t / 2) ≠ 0 := by positivity [hsin_pos t ht]
    have hden := ((hasDerivAt_sin (t / 2)).comp t
      ((hasDerivAt_id' t).div_const 2)).const_mul 2
    exact ((hasDerivAt_const t (1 : ℝ)).div hden h2s).congr_deriv (by
      dsimp only [u', Function.comp_apply]; field_simp [hs]; ring)
  have hv : ∀ t ∈ uIcc x π, HasDerivAt v (v' t) t := fun t _ ↦ by
    have hc := (hasDerivAt_cos (a * t)).comp t ((hasDerivAt_id' t).const_mul a)
    exact (hc.neg.div_const a).congr_deriv (by dsimp [v']; field_simp [ha.ne'])
  have hu' : IntervalIntegrable u' volume x π := by
    refine ContinuousOn.intervalIntegrable ?_
    exact (continuous_cos.comp (by fun_prop)).neg.continuousOn.div
      (continuous_const.mul ((continuous_sin.comp (by fun_prop)).pow 2)).continuousOn
      fun t ht ↦ by positivity [hsin_pos t ht]
  have hv' : IntervalIntegrable v' volume x π :=
    (continuous_sin.comp (by fun_prop)).intervalIntegrable x π
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  have heq : ∫ t in x..π, sin (a * t) / (2 * sin (t / 2)) =
      cos (a * x) / (2 * a * sin (x / 2)) -
        ∫ t in x..π, cos (t / 2) * cos (a * t) / (4 * a * sin (t / 2) ^ 2) := by
    have hcongr1 : ∫ t in x..π, sin (a * t) / (2 * sin (t / 2)) =
        ∫ t in x..π, u t * v' t := intervalIntegral.integral_congr fun t _ ↦ by
      dsimp [u, v']; ring
    have hcos_pi : cos (a * π) = 0 := by
      have harg : a * π = (n : ℝ) * π + π / 2 := by dsimp [a]; ring
      rw [harg, cos_add, cos_nat_mul_pi, cos_pi_div_two, sin_pi_div_two, sin_nat_mul_pi]
      ring
    have hbdry : u π * v π - u x * v x = cos (a * x) / (2 * a * sin (x / 2)) := by
      dsimp [u, v]; rw [hcos_pi]; ring
    have hcongr2 : ∫ t in x..π, u' t * v t =
        ∫ t in x..π, cos (t / 2) * cos (a * t) / (4 * a * sin (t / 2) ^ 2) :=
      intervalIntegral.integral_congr fun t _ ↦ by dsimp [u', v]; ring
    rw [hcongr1, hibp, hbdry, hcongr2]
  rw [heq]
  have h1 : |cos (a * x) / (2 * a * sin (x / 2))| ≤ 1 / (2 * a * sin (x / 2)) := by
    have hsx : 0 < sin (x / 2) := hsin_pos x (left_mem_uIcc)
    have hden : 0 < 2 * a * sin (x / 2) := by positivity [hsx]
    rw [abs_div, abs_of_pos hden]
    exact div_le_div_of_nonneg_right (abs_cos_le_one _) hden.le
  have hint_pos : IntervalIntegrable
      (fun t : ℝ ↦ cos (t / 2) / (4 * a * sin (t / 2) ^ 2)) volume x π := by
    refine ContinuousOn.intervalIntegrable ?_
    exact (continuous_cos.comp (by fun_prop)).continuousOn.div
      (continuous_const.mul ((continuous_sin.comp (by fun_prop)).pow 2)).continuousOn
      fun t ht ↦ by positivity [hsin_pos t ht]
  have hint_eval : ∫ t in x..π, cos (t / 2) / (4 * a * sin (t / 2) ^ 2) =
      1 / (2 * a * sin (x / 2)) - 1 / (2 * a) := by
    have hdf : ∀ t ∈ uIcc x π,
        HasDerivAt (fun u : ℝ ↦ -1 / (2 * a * sin (u / 2)))
          (cos (t / 2) / (4 * a * sin (t / 2) ^ 2)) t := fun t ht ↦ by
      have hs : sin (t / 2) ≠ 0 := (hsin_pos t ht).ne'
      have hden : 2 * a * sin (t / 2) ≠ 0 := by positivity [hsin_pos t ht]
      have hd_den := ((hasDerivAt_sin (t / 2)).comp t
        ((hasDerivAt_id' t).div_const 2)).const_mul (2 * a)
      exact ((hasDerivAt_const t (-1 : ℝ)).div hd_den hden).congr_deriv (by
        dsimp only [Function.comp_apply]; field_simp [hs, ha.ne']; ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdf hint_pos
    rw [hftc, show sin (π / 2) = 1 from sin_pi_div_two]
    ring
  have h2 : |∫ t in x..π, cos (t / 2) * cos (a * t) / (4 * a * sin (t / 2) ^ 2)| ≤
      1 / (2 * a * sin (x / 2)) - 1 / (2 * a) := by
    rw [← Real.norm_eq_abs, ← hint_eval]
    refine (intervalIntegral.norm_integral_le_integral_norm hx.2).trans ?_
    refine intervalIntegral.integral_mono_on hx.2 ?_ hint_pos fun t ht ↦ ?_
    · refine ContinuousOn.intervalIntegrable (ContinuousOn.norm ?_)
      exact ((continuous_cos.comp (by fun_prop)).mul
        (continuous_cos.comp (by fun_prop))).continuousOn.div
        (continuous_const.mul ((continuous_sin.comp (by fun_prop)).pow 2)).continuousOn
        fun t ht ↦ by positivity [hsin_pos t ht]
    · have hct : 0 ≤ cos (t / 2) :=
        cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, ht.1, pi_pos], by linarith [ht.2]⟩
      have hst : 0 < sin (t / 2) := hsin_pos t (uIcc_of_le hx.2 ▸ ht)
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg hct,
        abs_of_pos (by positivity : 0 < 4 * a * sin (t / 2) ^ 2)]
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_right hct (abs_cos_le_one _)) (by positivity)
  calc |cos (a * x) / (2 * a * sin (x / 2)) -
          ∫ t in x..π, cos (t / 2) * cos (a * t) / (4 * a * sin (t / 2) ^ 2)|
      ≤ |cos (a * x) / (2 * a * sin (x / 2))| +
          |∫ t in x..π, cos (t / 2) * cos (a * t) / (4 * a * sin (t / 2) ^ 2)| := abs_sub _ _
    _ ≤ 1 / (2 * a * sin (x / 2)) + (1 / (2 * a * sin (x / 2)) - 1 / (2 * a)) := add_le_add h1 h2
    _ = 1 / (a * sin (x / 2)) - 1 / (2 * a) := by ring

/-- IBP Dirichlet-kernel remainder bound $|s_n(x) - \frac{\pi - x}{2}| \le
\frac{1}{(n + 1/2)\sin(x/2)}$ for $x \in (0, \pi]$. -/
theorem abs_fejerSineSum_sub_le (n : ℕ) {x : ℝ} (hx : x ∈ Ioc 0 π) :
    |fejerSineSum n x - (π - x) / 2| ≤ 1 / (((n : ℝ) + 1 / 2) * sin (x / 2)) :=
  (abs_fejerSineSum_sub_le_sub n hx).trans (sub_le_self _ (by positivity))

/-- Pointwise convergence $s_n(x) \to \frac{\pi - x}{2}$ for $x \in (0, 2\pi)$. -/
theorem tendsto_fejerSineSum_atTop {x : ℝ} (hx : x ∈ Ioo 0 (2 * π)) :
    Tendsto (fun n ↦ fejerSineSum n x) atTop (𝓝 ((π - x) / 2)) := by
  suffices h : ∀ y ∈ Ioc 0 π, Tendsto (fun n ↦ fejerSineSum n y) atTop (𝓝 ((π - y) / 2)) by
    rcases le_or_gt x π with hle | hgt
    · exact h x ⟨hx.1, hle⟩
    · have hy : 2 * π - x ∈ Ioc 0 π := ⟨by linarith [hx.2], by linarith [hgt]⟩
      have hneg := (h (2 * π - x) hy).neg
      have hcongr : (fun n ↦ -fejerSineSum n (2 * π - x)) = fun n ↦ fejerSineSum n x := by
        funext n; rw [fejerSineSum_two_pi_sub, neg_neg]
      rw [hcongr] at hneg
      simpa [show -((π - (2 * π - x)) / 2) = (π - x) / 2 by ring] using hneg
  intro y hy
  have hs_pos : 0 < sin (y / 2) :=
    sin_pos_of_mem_Ioo ⟨by linarith [hy.1], by linarith [hy.2, pi_pos]⟩
  have hlim : Tendsto (fun n : ℕ ↦ 1 / (((n : ℝ) + 1 / 2) * sin (y / 2))) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1 / 2) * sin (y / 2)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const hs_pos
    exact tendsto_const_nhds.div_atTop ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_) hlim
  simpa only [Real.norm_eq_abs] using abs_fejerSineSum_sub_le n hy

/-- General sawtooth convergence of $s_n(y)$ for any $y \notin 2\pi\mathbb{Z}$. -/
theorem tendsto_fejerSineSum_sawtooth {y : ℝ} (hy : ∀ k : ℤ, y ≠ 2 * π * k) :
    Tendsto (fun n ↦ fejerSineSum n y) atTop (𝓝 (π * (1 / 2 - Int.fract (y / (2 * π))))) := by
  set k : ℤ := ⌊y / (2 * π)⌋
  set u : ℝ := y - 2 * π * k
  have h2pi : (0 : ℝ) < 2 * π := by positivity [pi_pos]
  have hu_ge : 0 ≤ u := by
    have h1 := Int.floor_le (y / (2 * π))
    dsimp [u, k]
    linarith [(le_div_iff₀ h2pi).mp h1]
  have hu_pos : 0 < u := lt_of_le_of_ne hu_ge (sub_ne_zero.mpr (hy k)).symm
  have hu_lt : u < 2 * π := by
    have h2 := Int.lt_floor_add_one (y / (2 * π))
    dsimp [u, k]
    linarith [(div_lt_iff₀ h2pi).mp h2]
  have hper : ∀ n, fejerSineSum n y = fejerSineSum n u := fun n ↦ by
    have heq : y = u + k * (2 * π) := by dsimp [u]; ring
    rw [heq, (fejerSineSum_periodic n).int_mul k u]
  have hlim_eq : (π - u) / 2 = π * (1 / 2 - Int.fract (y / (2 * π))) := by
    have hfr : Int.fract (y / (2 * π)) = u / (2 * π) := by
      dsimp [u, k]
      rw [sub_div, mul_div_cancel_left₀ _ h2pi.ne', Int.self_sub_floor]
    rw [hfr]; field_simp [h2pi.ne']
  simpa only [hper, hlim_eq] using tendsto_fejerSineSum_atTop ⟨hu_pos, hu_lt⟩

/-- Sawtooth convergence of $s_n(p x)$ for integer $p$ away from $p x \in 2\pi\mathbb{Z}$
(in particular $p \ge 1$). -/
theorem tendsto_fejerSineSum_mul_sawtooth {p : ℕ} {x : ℝ}
    (hx : ∀ k : ℤ, (p : ℝ) * x ≠ 2 * π * k) :
    Tendsto (fun n ↦ fejerSineSum n (p * x)) atTop
      (𝓝 (π * (1 / 2 - Int.fract ((p : ℝ) * x / (2 * π))))) :=
  tendsto_fejerSineSum_sawtooth hx

/-- Branch-explicit sawtooth convergence on the $j$-th period $(2j\pi, 2(j+1)\pi)$. -/
theorem tendsto_fejerSineSum_mul_of_mem_Ioo {p j : ℕ} {x : ℝ}
    (hx : (p : ℝ) * x ∈ Ioo (2 * j * π) (2 * (j + 1) * π)) :
    Tendsto (fun n ↦ fejerSineSum n (p * x)) atTop
      (𝓝 ((π - ((p : ℝ) * x - 2 * j * π)) / 2)) := by
  have hper : ∀ n, fejerSineSum n (p * x) = fejerSineSum n (p * x - 2 * j * π) := fun n ↦ by
    have heq : (p : ℝ) * x = (p * x - 2 * j * π) + j * (2 * π) := by ring
    conv_lhs => rw [heq, (fejerSineSum_periodic n).nat_mul j]
  simpa only [hper] using tendsto_fejerSineSum_atTop ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-! ### Gibbs limit, `Si(π)` enclosure, uniform `< 2`, and `\label{e221c}` -/

private lemma tendsto_rightRiemannSum_unit {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto
      (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) * ∑ k ∈ Finset.range n, f (((k : ℝ) + 1) / (n + 1)))
      atTop (𝓝 (∫ u in (0 : ℝ)..1, f u)) := by
  have hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ Icc (0 : ℝ) 1, |f u| ≤ M := by
    obtain ⟨u₀, _, hu₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
      hf.abs.continuousOn
    exact ⟨max |f u₀| 0, le_max_right _ _, fun u hu ↦ (hu₀ hu).trans (le_max_left _ _)⟩
  obtain ⟨M, hM0, hM⟩ := hbdd
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (0 : ℝ) 1) hf.continuousOn
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ0, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_gt (max (1 / δ) (2 * M / ε))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn_delta : 1 / ((n : ℝ) + 1) < δ := by
    have h1 : 1 / δ < (n : ℝ) + 1 :=
      (le_max_left _ _).trans_lt (hN.trans_le (by exact_mod_cast hn.trans (Nat.le_succ n)))
    rw [div_lt_iff₀ hδ0] at h1; rw [div_lt_iff₀ hn_pos]; linarith
  have hn_M : M / ((n : ℝ) + 1) < ε / 2 := by
    have h1 : 2 * M / ε < (n : ℝ) + 1 :=
      (le_max_right _ _).trans_lt (hN.trans_le (by exact_mod_cast hn.trans (Nat.le_succ n)))
    have h2 := (div_lt_iff₀ hε).mp h1
    rw [div_lt_iff₀ hn_pos]; linarith
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) / ((n : ℝ) + 1)
  have ha0 : a 0 = 0 := by simp [a]
  have ha_top : a (n + 1) = 1 := by dsimp [a]; push_cast; exact div_self hn_pos.ne'
  have hint_sum : ∫ u in (0 : ℝ)..1, f u =
      (∑ k ∈ Finset.range n, ∫ u in a k..a (k + 1), f u) + ∫ u in a n..1, f u := by
    have hsplit := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (a := a) (n := n + 1) fun k _ ↦ hf.intervalIntegrable (a k) (a (k + 1))
    rw [Finset.sum_range_succ, ha0, ha_top] at hsplit
    exact hsplit.symm
  have hsum_eq : (1 / ((n : ℝ) + 1)) * ∑ k ∈ Finset.range n, f (((k : ℝ) + 1) / (n + 1)) =
      ∑ k ∈ Finset.range n, ∫ u in a k..a (k + 1), f (a (k + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have hlen : a (k + 1) - a k = 1 / ((n : ℝ) + 1) := by dsimp [a]; push_cast; ring
    dsimp [a]
    rw [hlen]
    push_cast
    ring
  have herr_main : |∑ k ∈ Finset.range n, (∫ u in a k..a (k + 1), f (a (k + 1)) - f u)| ≤
      (n : ℝ) / ((n : ℝ) + 1) * (ε / 2) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ k ∈ Finset.range n,
        |∫ u in a k..a (k + 1), f (a (k + 1)) - f u| ≤ (1 / ((n : ℝ) + 1)) * (ε / 2) := by
      intro k hk
      have hk_lt : k < n := Finset.mem_range.mp hk
      have hak_le : a k ≤ a (k + 1) := by dsimp [a]; gcongr; linarith
      rw [← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_integral_norm hak_le).trans ?_
      have hconst : (1 / ((n : ℝ) + 1)) * (ε / 2) = ∫ _ in a k..a (k + 1), (ε / 2) := by
        rw [intervalIntegral.integral_const, smul_eq_mul,
          show a (k + 1) - a k = 1 / ((n : ℝ) + 1) by dsimp [a]; push_cast; ring]
      rw [hconst]
      refine intervalIntegral.integral_mono_on hak_le
        ((continuous_const.sub hf).norm.intervalIntegrable _ _)
        intervalIntegrable_const fun u hu ↦ ?_
      have hak1_mem : a (k + 1) ∈ Icc (0 : ℝ) 1 := by
        dsimp [a]; refine ⟨by positivity, div_le_one_of_le₀ ?_ hn_pos.le⟩
        exact_mod_cast Nat.succ_le_of_lt hk_lt |>.trans (Nat.le_succ n)
      have hu_mem : u ∈ Icc (0 : ℝ) 1 :=
        ⟨(by dsimp [a]; positivity : 0 ≤ a k).trans hu.1, hu.2.trans hak1_mem.2⟩
      have hdist : dist (a (k + 1)) u < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.2)]
        have : a (k + 1) - u ≤ a (k + 1) - a k := sub_le_sub_left hu.1 _
        linarith [show a (k + 1) - a k = 1 / ((n : ℝ) + 1) by dsimp [a]; push_cast; ring]
      exact (Real.norm_eq_abs _).le.trans (hδ (a (k + 1)) hak1_mem u hu_mem hdist).le
    refine (Finset.sum_le_sum hterm).trans ?_
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    apply le_of_eq; ring
  have herr_tail : |∫ u in a n..1, f u| ≤ M / ((n : ℝ) + 1) := by
    have han_le : a n ≤ 1 := by dsimp [a]; exact div_le_one_of_le₀ (by linarith) hn_pos.le
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm han_le).trans ?_
    have hconst : M / ((n : ℝ) + 1) = ∫ _ in a n..1, M := by
      rw [intervalIntegral.integral_const, smul_eq_mul,
        show 1 - a n = 1 / ((n : ℝ) + 1) by dsimp [a]; field_simp [hn_pos.ne']; ring]
      ring
    rw [hconst]
    exact intervalIntegral.integral_mono_on han_le (hf.norm.intervalIntegrable _ _)
      intervalIntegrable_const fun u hu ↦
        (Real.norm_eq_abs _).le.trans
          (hM u ⟨(by dsimp [a]; positivity : 0 ≤ a n).trans hu.1, hu.2⟩)
  rw [Real.dist_eq, hsum_eq, hint_sum]
  have hrew : (∑ k ∈ Finset.range n, ∫ u in a k..a (k + 1), f (a (k + 1))) -
      ((∑ k ∈ Finset.range n, ∫ u in a k..a (k + 1), f u) + ∫ u in a n..1, f u) =
      (∑ k ∈ Finset.range n, ∫ u in a k..a (k + 1), f (a (k + 1)) - f u) -
        ∫ u in a n..1, f u := by
    rw [sub_add_eq_sub_sub, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦
      (intervalIntegral.integral_sub intervalIntegrable_const (hf.intervalIntegrable _ _)).symm
  rw [hrew]
  have hn_le1 : (n : ℝ) / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) hn_pos.le
  calc |(∑ k ∈ Finset.range n, ∫ u in a k..a (k + 1), f (a (k + 1)) - f u) - ∫ u in a n..1, f u|
      ≤ |∑ k ∈ Finset.range n, ∫ u in a k..a (k + 1), f (a (k + 1)) - f u| +
          |∫ u in a n..1, f u| := abs_sub _ _
    _ ≤ (n : ℝ) / ((n : ℝ) + 1) * (ε / 2) + M / ((n : ℝ) + 1) := add_le_add herr_main herr_tail
    _ ≤ 1 * (ε / 2) + M / ((n : ℝ) + 1) := by gcongr
    _ < ε := by linarith

/-- **General Gibbs scaling limit**: $s_n\bigl(\frac{c}{n+1}\bigr) \to \mathrm{Si}(c)$ as
$n \to \infty$. -/
theorem tendsto_fejerSineSum_div_add_one (c : ℝ) :
    Tendsto (fun n : ℕ ↦ fejerSineSum n (c / (n + 1))) atTop (𝓝 (Real.sineIntegral c)) := by
  by_cases hc : c = 0
  · subst hc; simp
  have hfun : (fun n : ℕ ↦ fejerSineSum n (c / (n + 1))) =
      fun n : ℕ ↦ c * ((1 / ((n : ℝ) + 1)) *
        ∑ k ∈ Finset.range n, sinc (c * (((k : ℝ) + 1) / (n + 1)))) := by
    funext n
    rw [fejerSineSum_eq_sum_range, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk0 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hn0 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have harg0 : c * (((k : ℝ) + 1) / (n + 1)) ≠ 0 := by positivity [hc]
    rw [sinc_of_ne_zero harg0]
    have heq : ((k : ℝ) + 1) * (c / (n + 1)) = c * (((k : ℝ) + 1) / (n + 1)) := by ring
    rw [heq]
    field_simp [hk0, hn0, hc]
  have hsi : Real.sineIntegral c = c * ∫ u in (0 : ℝ)..1, sinc (c * u) := by
    rw [Real.sineIntegral_def]
    have hcomp := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1) sinc hc
    simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
    rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  rw [hfun, hsi]
  exact (tendsto_rightRiemannSum_unit
    (continuous_sinc.comp (continuous_const.mul continuous_id))).const_mul c

/-- **Gibbs peak limit**: $s_n\bigl(\frac{\pi}{n+1}\bigr) \to \mathrm{Si}(\pi)$ as
$n \to \infty$. -/
theorem tendsto_fejerSineSum_gibbs_peak :
    Tendsto (fun n : ℕ ↦ fejerSineSum n (π / (n + 1))) atTop (𝓝 (Real.sineIntegral π)) :=
  tendsto_fejerSineSum_div_add_one π

/-- Numerical enclosure $1.8519 < \mathrm{Si}(\pi) < 1.8520$. -/
theorem sineIntegral_pi_bounds :
    1.8519 < Real.sineIntegral π ∧ Real.sineIntegral π < 1.8520 := by
  have hlo := taylorSineIntegral_even_le_sineIntegral 3 pi_pos.le
  have hhi := sineIntegral_le_taylorSineIntegral_odd 3 pi_pos.le
  have hpi_lo : (3.141592 : ℝ) < π := pi_gt_d6
  have hpi_hi : π < 3.141593 := pi_lt_d6
  have hp : ∀ k : ℕ, (3.141592 : ℝ) ^ k ≤ π ^ k := fun k ↦ by gcongr
  have hq : ∀ k : ℕ, π ^ k ≤ (3.141593 : ℝ) ^ k := fun k ↦ by gcongr
  have hlo_num : (1.8519 : ℝ) < taylorSineIntegral 8 π := by
    rw [taylorSineIntegral_def, show (8 : ℕ) = 4 * 2 by rfl]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have h1 := hp 1; have h3 := hq 3; have h5 := hp 5; have h7 := hq 7
    have h9 := hp 9; have h11 := hq 11; have h13 := hp 13; have h15 := hq 15
    norm_num [Nat.factorial] at h1 h3 h5 h7 h9 h11 h13 h15 ⊢
    linarith
  have hhi_num : taylorSineIntegral 7 π < 1.8520 := by
    rw [taylorSineIntegral_def]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have h1 := hq 1; have h3 := hp 3; have h5 := hq 5; have h7 := hp 7
    have h9 := hq 9; have h11 := hp 11; have h13 := hq 13
    norm_num [Nat.factorial] at h1 h3 h5 h7 h9 h11 h13 ⊢
    linarith
  exact ⟨hlo_num.trans_le hlo, hhi.trans_lt hhi_num⟩

private lemma fejerSineSum_first_peak_le_sineIntegral (n : ℕ) :
    fejerSineSum n (π / (n + 1)) ≤ Real.sineIntegral π := by
  have hn0 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hsum : fejerSineSum n (π / (n + 1)) =
      ∑ k ∈ Finset.range n, (π / (n + 1)) * sinc (((k : ℝ) + 1) * π / (n + 1)) := by
    rw [fejerSineSum_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have harg0 : ((k : ℝ) + 1) * π / (n + 1) ≠ 0 := by positivity [pi_pos]
    rw [sinc_of_ne_zero harg0, show ((k : ℝ) + 1) * (π / (n + 1)) =
      ((k : ℝ) + 1) * π / (n + 1) by ring]
    field_simp [hn0]
  have hstep : ∀ k ∈ Finset.range n,
      (π / (n + 1)) * sinc (((k : ℝ) + 1) * π / (n + 1)) ≤
        ∫ t in ((k : ℝ) * π / (n + 1))..(((k : ℝ) + 1) * π / (n + 1)), sinc t := by
    intro k hk
    have hk_lt : k < n := Finset.mem_range.mp hk
    have ha_le : (k : ℝ) * π / (n + 1) ≤ ((k : ℝ) + 1) * π / (n + 1) := by gcongr; linarith
    have hconst : (π / (n + 1)) * sinc (((k : ℝ) + 1) * π / (n + 1)) =
        ∫ _ in ((k : ℝ) * π / (n + 1))..(((k : ℝ) + 1) * π / (n + 1)),
          sinc (((k : ℝ) + 1) * π / (n + 1)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul,
        show ((k : ℝ) + 1) * π / (n + 1) - (k : ℝ) * π / (n + 1) = π / (n + 1) by ring]
    rw [hconst]
    refine intervalIntegral.integral_mono_on ha_le intervalIntegrable_const
      (continuous_sinc.intervalIntegrable _ _) fun t ht ↦ ?_
    have hk1_le : ((k : ℝ) + 1) * π / (n + 1) ≤ π := by
      refine div_le_of_le_mul₀ (by positivity) pi_pos.le ?_
      have hkn : (k : ℝ) + 1 ≤ (n : ℝ) + 1 := by
        exact_mod_cast (Nat.succ_le_of_lt hk_lt).trans (Nat.le_succ n)
      nlinarith [pi_pos]
    have hlo : 0 ≤ (k : ℝ) * π / (n + 1) := by positivity [pi_pos.le]
    exact antitoneOn_sinc_Icc ⟨hlo.trans ht.1, ht.2.trans hk1_le⟩ ⟨by positivity, hk1_le⟩ ht.2
  have hsum_le : fejerSineSum n (π / (n + 1)) ≤
      ∫ t in (0 : ℝ)..((n : ℝ) * π / (n + 1)), sinc t := by
    rw [hsum]
    refine (Finset.sum_le_sum hstep).trans_eq ?_
    have hadd := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (a := fun k : ℕ ↦ (k : ℝ) * π / (n + 1)) (n := n)
      fun k _ ↦ continuous_sinc.intervalIntegrable _ _
    simpa only [Nat.cast_zero, zero_mul, zero_div, Nat.cast_add_one] using hadd
  have htail : 0 ≤ ∫ t in ((n : ℝ) * π / (n + 1))..π, sinc t := by
    have hn_le : (n : ℝ) * π / (n + 1) ≤ π :=
      div_le_of_le_mul₀ (by positivity) pi_pos.le (by nlinarith [pi_pos])
    refine intervalIntegral.integral_nonneg hn_le fun t ht ↦ ?_
    refine sinc_nonneg_of_abs_le_pi ?_
    rw [abs_of_nonneg ((by positivity [pi_pos.le] : 0 ≤ (n : ℝ) * π / (n + 1)).trans ht.1)]
    exact ht.2
  have hadd_pi := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (continuous_sinc.intervalIntegrable (0 : ℝ) ((n : ℝ) * π / (n + 1)))
    (continuous_sinc.intervalIntegrable ((n : ℝ) * π / (n + 1)) π)
  rw [Real.sineIntegral_def, ← hadd_pi]
  linarith

private lemma exists_lt_pos_of_hasDerivAt_zero_pos {g : ℝ → ℝ} {x₀ b d : ℝ}
    (hx₀b : x₀ < b) (hg0 : g x₀ = 0) (hd : HasDerivAt g d x₀) (hd_pos : 0 < d) :
    ∃ c ∈ Ioo x₀ b, ∀ x ∈ Ioo x₀ c, 0 < g x := by
  have hslope : Tendsto (slope g x₀) (𝓝[>] x₀) (𝓝 d) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsGT_le_nhdsNE x₀)
  have hev : ∀ᶠ x in 𝓝[>] x₀, 0 < slope g x₀ x := hslope.eventually (Ioi_mem_nhds hd_pos)
  obtain ⟨u, hux₀, hu⟩ := (nhdsGT_basis x₀).eventually_iff.mp hev
  refine ⟨min u ((x₀ + b) / 2), ⟨lt_min hux₀ (by linarith), min_lt_iff.mpr (.inr (by linarith))⟩,
    fun x hx ↦ ?_⟩
  have hsl : 0 < slope g x₀ x := hu ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩
  rw [slope_def_field, hg0, sub_zero, div_pos_iff] at hsl
  rcases hsl with ⟨hnum, _⟩ | ⟨_, hden⟩
  · exact hnum
  · linarith [hx.1]

private lemma hasDerivAt_fejerCritFactor (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ cos ((n + 1 : ℝ) * t / 2) * sin (n * t / 2))
      (-(((n + 1 : ℝ) / 2) * sin ((n + 1 : ℝ) * x / 2) * sin (n * x / 2)) +
        ((n : ℝ) / 2) * cos ((n + 1 : ℝ) * x / 2) * cos (n * x / 2)) x := by
  have ha1 : HasDerivAt (fun t : ℝ ↦ (n + 1 : ℝ) * t / 2) ((n + 1 : ℝ) / 2) x := by
    simpa using ((hasDerivAt_id' x).const_mul (n + 1 : ℝ)).div_const 2
  have ha2 : HasDerivAt (fun t : ℝ ↦ (n : ℝ) * t / 2) ((n : ℝ) / 2) x := by
    simpa using ((hasDerivAt_id' x).const_mul (n : ℝ)).div_const 2
  exact (((hasDerivAt_cos _).comp x ha1).mul ((hasDerivAt_sin _).comp x ha2)).congr_deriv
    (by dsimp only [Function.comp_apply]; ring)

/-- Uniform bound: $|s_n(x)| < 2$ for every $n \in \mathbb{N}$ and
$x \in \mathbb{R}$. -/
theorem abs_fejerSineSum_lt_two (n : ℕ) (x : ℝ) : |fejerSineSum n x| < 2 := by
  suffices h : ∀ y ∈ Icc 0 π, fejerSineSum n y < 2 by
    set k : ℤ := ⌊x / (2 * π)⌋
    set y : ℝ := x - 2 * π * k
    have h2pi : (0 : ℝ) < 2 * π := by positivity [pi_pos]
    have hy0 : 0 ≤ y := by
      dsimp [y, k]; linarith [(le_div_iff₀ h2pi).mp (Int.floor_le (x / (2 * π)))]
    have hy2pi : y < 2 * π := by
      dsimp [y, k]; linarith [(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (x / (2 * π)))]
    have hper : fejerSineSum n x = fejerSineSum n y := by
      have heq : x = y + k * (2 * π) := by dsimp [y]; ring
      rw [heq, (fejerSineSum_periodic n).int_mul k y]
    rw [hper]
    rcases le_or_gt y π with hypi | hypi
    · rw [abs_of_nonneg (fejerSineSum_nonneg_of_mem_Icc n ⟨hy0, hypi⟩)]
      exact h y ⟨hy0, hypi⟩
    · have hz : 2 * π - y ∈ Icc 0 π := ⟨by linarith, by linarith⟩
      rw [show y = 2 * π - (2 * π - y) by ring, fejerSineSum_two_pi_sub, abs_neg,
        abs_of_nonneg (fejerSineSum_nonneg_of_mem_Icc n hz)]
      exact h (2 * π - y) hz
  rcases lt_or_ge n 3 with hn3 | hn3
  · intro y _
    have htri : |fejerSineSum n y| ≤ ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k := by
      rw [fejerSineSum_def]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
      have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1
      rw [abs_div, abs_of_pos hk0]
      exact div_le_div_of_nonneg_right (abs_sin_le_one _) hk0.le
    have hle : (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k) ≤ 3 / 2 := by
      have h2 : Finset.Icc 1 2 = {1, 2} := by decide
      interval_cases n
      · simp; norm_num
      · simp; norm_num
      · simp [h2]; norm_num
    exact (le_abs_self _).trans_lt ((htri.trans hle).trans_lt (by norm_num))
  · obtain ⟨x₀, hx₀_mem, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr pi_pos.le)
      (continuous_fejerSineSum n).continuousOn
    intro y hy
    refine (hmax hy).trans_lt ?_
    have hn1 : 1 ≤ n := by omega
    have h1n : (1 : ℝ) < (n : ℝ) + 1 := by exact_mod_cast (by omega : 1 < n + 1)
    have hpos_test : 0 < fejerSineSum n (π / (n + 1)) :=
      fejerSineSum_pos hn1 ⟨by positivity [pi_pos], div_lt_self pi_pos h1n⟩
    have hmem_test : π / ((n : ℝ) + 1) ∈ Icc 0 π :=
      ⟨by positivity [pi_pos], div_le_self pi_pos.le h1n.le⟩
    have hx₀_ne0 : x₀ ≠ 0 := by rintro rfl; have hle := hmax hmem_test; simp at hle; linarith
    have hx₀_nepi : x₀ ≠ π := by rintro rfl; have hle := hmax hmem_test; simp at hle; linarith
    have hx₀_Ioo : x₀ ∈ Ioo 0 π := ⟨lt_of_le_of_ne hx₀_mem.1 hx₀_ne0.symm,
      lt_of_le_of_ne hx₀_mem.2 hx₀_nepi⟩
    have hderiv0 : deriv (fejerSineSum n) x₀ = 0 :=
      (hmax.isLocalMax (Icc_mem_nhds hx₀_Ioo.1 hx₀_Ioo.2)).deriv_eq_zero
    have hfac := deriv_fejerSineSum_mul_sin_half n x₀
    rw [hderiv0, zero_mul] at hfac
    rcases mul_eq_zero.mp hfac.symm with hcos | hsin
    · rw [Real.cos_eq_zero_iff] at hcos
      obtain ⟨k, hk⟩ := hcos
      have hk_nonneg : 0 ≤ k := by
        have hpos_lhs : 0 < (2 * (k : ℝ) + 1) * π / 2 := by
          rw [← hk]; positivity [hx₀_Ioo.1]
        have hk_real : (0 : ℝ) < 2 * (k : ℝ) + 1 := by nlinarith [pi_pos]
        have hk_int : (0 : ℤ) < 2 * k + 1 := by exact_mod_cast hk_real
        omega
      lift k to ℕ using hk_nonneg
      push_cast at hk
      rcases eq_or_ne k 0 with rfl | hk0
      · have hx₀_eq : x₀ = π / (n + 1) := by
          norm_num at hk
          field_simp [show (n : ℝ) + 1 ≠ 0 by positivity] at hk ⊢
          linarith
        rw [hx₀_eq]
        exact (fejerSineSum_first_peak_le_sineIntegral n).trans_lt
          (sineIntegral_pi_bounds.2.trans (by norm_num))
      · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.pos_of_ne_zero hk0
        have hx₀_ge : 3 * π / (n + 1) ≤ x₀ := by
          have h1 : 3 * π / 2 ≤ (n + 1 : ℝ) * x₀ / 2 := by
            rw [hk]; nlinarith [pi_pos]
          rw [div_le_iff₀ (by positivity)]
          linarith
        have hjor : 3 / ((n : ℝ) + 1) ≤ sin (x₀ / 2) := by
          have hj := Real.mul_le_sin (x := x₀ / 2)
            (by linarith [hx₀_Ioo.1]) (by linarith [hx₀_Ioo.2])
          have h3 : 3 / ((n : ℝ) + 1) ≤ 2 / π * (x₀ / 2) := by
            rw [show 2 / π * (x₀ / 2) = x₀ / π by field_simp [pi_ne_zero]]
            exact (div_le_div_iff₀ (by positivity) pi_pos).mpr
              ((div_le_iff₀ (by positivity)).mp hx₀_ge)
          exact h3.trans hj
        have hibp := abs_fejerSineSum_sub_le n ⟨hx₀_Ioo.1, hx₀_Ioo.2.le⟩
        have herr_le : 1 / (((n : ℝ) + 1 / 2) * sin (x₀ / 2)) ≤ 8 / 21 := by
          have h21 : (21 : ℝ) / 8 ≤ ((n : ℝ) + 1 / 2) * sin (x₀ / 2) := by
            have hn_r : (3 : ℝ) ≤ n := by exact_mod_cast hn3
            have hfrac : 21 / 8 ≤ ((n : ℝ) + 1 / 2) * (3 / ((n : ℝ) + 1)) := by
              rw [mul_div_assoc', le_div_iff₀ (by positivity)]
              nlinarith
            exact hfrac.trans (mul_le_mul_of_nonneg_left hjor (by positivity))
          exact one_div_le_one_div_of_le (by norm_num) h21 |>.trans_eq (by norm_num)
        have hlt_pi : (π - x₀) / 2 < 3.1416 / 2 := by
          linarith [pi_lt_d4, hx₀_Ioo.1]
        linarith [(le_abs_self _).trans hibp]
    · exfalso
      let g : ℝ → ℝ := fun t ↦ cos ((n + 1 : ℝ) * t / 2) * sin ((n : ℝ) * t / 2)
      have hg0 : g x₀ = 0 := by simp [g, hsin]
      have hd := hasDerivAt_fejerCritFactor n x₀
      have harg : (n + 1 : ℝ) * x₀ / 2 = (n : ℝ) * x₀ / 2 + x₀ / 2 := by ring
      have hcos_eq : cos ((n + 1 : ℝ) * x₀ / 2) = cos ((n : ℝ) * x₀ / 2) * cos (x₀ / 2) := by
        rw [harg, cos_add, hsin, zero_mul, sub_zero]
      have hsq : cos ((n : ℝ) * x₀ / 2) ^ 2 = 1 := by
        have h := sin_sq_add_cos_sq ((n : ℝ) * x₀ / 2)
        rw [hsin, zero_pow two_ne_zero, zero_add] at h
        exact h
      have hd_val : -(((n + 1 : ℝ) / 2) * sin ((n + 1 : ℝ) * x₀ / 2) * sin (n * x₀ / 2)) +
          ((n : ℝ) / 2) * cos ((n + 1 : ℝ) * x₀ / 2) * cos (n * x₀ / 2) =
          ((n : ℝ) / 2) * cos (x₀ / 2) := by
        rw [hsin, mul_zero, neg_zero, zero_add, hcos_eq]
        linear_combination ((n : ℝ) / 2 * cos (x₀ / 2)) * hsq
      have hd_pos : 0 < ((n : ℝ) / 2) * cos (x₀ / 2) := by
        have hn_pos : (0 : ℝ) < n := by positivity [hn1]
        have hcos_pos : 0 < cos (x₀ / 2) :=
          cos_pos_of_mem_Ioo ⟨by linarith [hx₀_Ioo.1, pi_pos], by linarith [hx₀_Ioo.2]⟩
        exact mul_pos (by positivity) hcos_pos
      obtain ⟨c, hc, hg_pos⟩ := exists_lt_pos_of_hasDerivAt_zero_pos hx₀_Ioo.2 hg0
        (hd.congr_deriv hd_val) hd_pos
      have hmono : StrictMonoOn (fejerSineSum n) (Icc x₀ c) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc x₀ c)
          (continuous_fejerSineSum n).continuousOn fun z hz ↦ ?_
        rw [interior_Icc] at hz
        have hz_pi : z ∈ Ioo 0 π := ⟨hx₀_Ioo.1.trans hz.1, hz.2.trans hc.2⟩
        have hs1 : 0 < sin (z / 2) :=
          sin_pos_of_mem_Ioo ⟨by linarith [hz_pi.1], by linarith [hz_pi.2, pi_pos]⟩
        have hmul : 0 < deriv (fejerSineSum n) z * sin (z / 2) := by
          rw [deriv_fejerSineSum_mul_sin_half]
          exact hg_pos z hz
        exact (mul_pos_iff.mp hmul).elim (fun h ↦ h.1) (fun h ↦ absurd hs1 h.2.asymm)
      have hlt := hmono (left_mem_Icc.mpr hc.1.le) (right_mem_Icc.mpr hc.1.le) hc.1
      exact hlt.not_ge (hmax ⟨hx₀_mem.1.trans hc.1.le, hc.2.le⟩)

/-- Boundedness of the global range of $|s_n(x)|$. -/
theorem bddAbove_range_abs_fejerSineSum :
    BddAbove (Set.range fun p : ℕ × ℝ ↦ |fejerSineSum p.1 p.2|) :=
  ⟨2, fun _ ⟨p, hp⟩ ↦ hp ▸ (abs_fejerSineSum_lt_two p.1 p.2).le⟩

/-- Global supremum bound $\sup_{n, x} |s_n(x)| \le 2$. -/
theorem iSup_abs_fejerSineSum_le_two :
    ⨆ p : ℕ × ℝ, |fejerSineSum p.1 p.2| ≤ 2 :=
  ciSup_le fun p ↦ (abs_fejerSineSum_lt_two p.1 p.2).le

/-- Period-window supremum bound $\sup \{|s_n(x)| : n \in \mathbb{N}, x \in (0, 2\pi)\} \le 2$. -/
theorem sSup_abs_fejerSineSum_Ioo_le_two :
    sSup {y : ℝ | ∃ n : ℕ, ∃ x ∈ Ioo 0 (2 * π), y = |fejerSineSum n x|} ≤ 2 := by
  refine csSup_le ?_ fun y ⟨n, x, _, hy⟩ ↦ hy ▸ (abs_fejerSineSum_lt_two n x).le
  exact ⟨0, 0, π, ⟨pi_pos, by linarith [pi_pos]⟩, by simp⟩

/-- **Odd-multiple interval positivity**: for $n \ge 1$, $p \ge 1$,
$j \in \mathbb{N}$, and $x \in \bigl(\frac{2j\pi}{p}, \frac{(2j+1)\pi}{p}\bigr)$, $s_n(px) > 0$
(covering all subintervals of $(0, \pi)$ when $2j < p$). -/
theorem fejerSineSum_mul_pos_of_mem_Ioo {n p j : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p)
    {x : ℝ} (hx : x ∈ Ioo (2 * j * π / p) ((2 * j + 1) * π / p)) :
    0 < fejerSineSum n (p * x) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hx_lo : 2 * (j : ℝ) * π < p * x := (div_lt_iff₀' hp_pos).mp hx.1
  have hx_hi : p * x < (2 * (j : ℝ) + 1) * π := (lt_div_iff₀' hp_pos).mp hx.2
  have hper : fejerSineSum n (p * x) = fejerSineSum n (p * x - 2 * j * π) := by
    have heq : (p : ℝ) * x = (p * x - 2 * j * π) + j * (2 * π) := by ring
    conv_lhs => rw [heq, (fejerSineSum_periodic n).nat_mul j]
  rw [hper]
  exact fejerSineSum_pos hn ⟨by linarith, by linarith⟩

end Papers.arxiv_2012_01423

end
