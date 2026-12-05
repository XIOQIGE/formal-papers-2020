module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hideto Nakashima, Piotr Graczyk, "Analysis
   on Lambert-Tsallis functions", arXiv:2011.06199 (v1), https://arxiv.org/abs/2011.06199. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_06199.PolarDefs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Topology.Order.IntermediateValue

/-!
# Auxiliary Horizontal-Slice Functions at Infinite Deformation Parameter

Auxiliary trigonometric and discriminant functions $h(y)$, $g(y)$, $x_1(y)$, $x_2(y)$,
$-y\cot y$, and unique double-root ordinates $y_0 \in (0, \pi)$ at $\kappa = \infty$ for Hideto
Nakashima and Piotr Graczyk, *Analysis on Lambert-Tsallis functions* (`arXiv:2011.06199v1`),
formalized under standard Lean axioms.

## Main declarations

* `inftyH`, `inftyG`, `inftyX1`, `inftyX2`, `inftyXZero`: horizontal-slice discriminant $h(y)$,
  auxiliary trigonometric function $g(y) = \cos y + 2\gamma y \sin y$, quadratic slice roots
  $x_{1,2}(y)$, and linear boundary curve $-y\cot y$.
* `inftyG_inftyH_of_pos_le_quarter`, `inftyY0Pos`, `inftyY0Pos_spec`, `inftyY0Neg`,
  `inftyY0Neg_spec`: monotonicity and unique ordinate specifications for $0 < \gamma \le 1/4$,
  $\gamma > 1/4$, and $\gamma < 0$.

## Source correspondence

* Section 3 (`Analysis_of_Lambert_Tsallis_functions.tex`, lines 1575–1700): equation (23)
  and variation analysis of $h(y)$ and $g(y)$.
-/

@[expose] public section

namespace Papers.arxiv_2011_06199

open Filter Set
open scoped Topology

private lemma mul_sinc (t : ℝ) : t * Real.sinc t = Real.sin t := by
  rcases eq_or_ne t 0 with rfl | ht; · simp
  rw [Real.sinc_of_ne_zero ht, mul_div_cancel₀ _ ht]

/-- Horizontal-slice discriminant function
$h(y) = \frac{1}{4\gamma^2} - y^2 - \frac{y \cot y}{\gamma}$ for $y \neq 0$, continuously extended
at $y = 0$ by $\frac{1 - 4\gamma}{4\gamma^2}$. -/
noncomputable def inftyH (γ y : ℝ) : ℝ :=
  if y = 0 then (1 - 4 * γ) / (4 * γ ^ 2)
  else 1 / (4 * γ ^ 2) - y ^ 2 - y * (Real.cos y / Real.sin y) / γ
theorem inftyH_def (γ y : ℝ) :
    inftyH γ y = if y = 0 then (1 - 4 * γ) / (4 * γ ^ 2)
      else 1 / (4 * γ ^ 2) - y ^ 2 - y * (Real.cos y / Real.sin y) / γ := by rfl
@[simp] theorem inftyH_zero (γ : ℝ) : inftyH γ 0 = (1 - 4 * γ) / (4 * γ ^ 2) := by simp [inftyH]
/-- Off-origin formula for $h(y)$ when $y \neq 0$. -/
theorem inftyH_of_ne_zero {γ y : ℝ} (hy : y ≠ 0) :
    inftyH γ y = 1 / (4 * γ ^ 2) - y ^ 2 - y * (Real.cos y / Real.sin y) / γ := by simp [inftyH, hy]
/-- Evenness of $h(y)$. -/
@[simp] theorem inftyH_neg (γ y : ℝ) : inftyH γ (-y) = inftyH γ y := by
  rcases eq_or_ne y 0 with rfl | hy; · simp
  rw [inftyH_of_ne_zero (neg_ne_zero.mpr hy), inftyH_of_ne_zero hy, Real.cos_neg, Real.sin_neg,
    div_neg]; ring

/-- Auxiliary trigonometric combination $g(y) = \cos y + 2\gamma y \sin y$ controlling the sign of
$h(y)$. -/
noncomputable def inftyG (γ y : ℝ) : ℝ := Real.cos y + 2 * γ * y * Real.sin y
theorem inftyG_def (γ y : ℝ) : inftyG γ y = Real.cos y + 2 * γ * y * Real.sin y := by rfl
@[simp] theorem inftyG_zero (γ : ℝ) : inftyG γ 0 = 1 := by simp [inftyG]
@[simp] theorem inftyG_pi (γ : ℝ) : inftyG γ Real.pi = -1 := by simp [inftyG]
/-- Evenness of $g(y)$. -/
@[simp] theorem inftyG_neg (γ y : ℝ) : inftyG γ (-y) = inftyG γ y := by
  simp [inftyG, Real.cos_neg, Real.sin_neg]
private lemma continuous_inftyG (γ : ℝ) : Continuous (inftyG γ) := by
  rw [show inftyG γ = _ from funext (inftyG_def γ)]; fun_prop

/-- Lower horizontal boundary curve $x_1(y) = -\frac{1}{2\gamma} - \sqrt{h(y)}$ at $\kappa = \infty$
for $\gamma \neq 0$. -/
noncomputable def inftyX1 (γ y : ℝ) : ℝ := -1 / (2 * γ) - Real.sqrt (inftyH γ y)
theorem inftyX1_def (γ y : ℝ) : inftyX1 γ y = -1 / (2 * γ) - Real.sqrt (inftyH γ y) := by rfl
/-- Evenness of $x_1(y)$. -/
@[simp] theorem inftyX1_neg (γ y : ℝ) : inftyX1 γ (-y) = inftyX1 γ y := by simp [inftyX1]

/-- Upper horizontal boundary curve $x_2(y) = -\frac{1}{2\gamma} + \sqrt{h(y)}$ at $\kappa = \infty$
for $\gamma \neq 0$. -/
noncomputable def inftyX2 (γ y : ℝ) : ℝ := -1 / (2 * γ) + Real.sqrt (inftyH γ y)
theorem inftyX2_def (γ y : ℝ) : inftyX2 γ y = -1 / (2 * γ) + Real.sqrt (inftyH γ y) := by rfl
/-- Evenness of $x_2(y)$. -/
@[simp] theorem inftyX2_neg (γ y : ℝ) : inftyX2 γ (-y) = inftyX2 γ y := by simp [inftyX2]

/-- Classical Lambert horizontal boundary curve $x_0(y) = -y \cot y$ for $y \neq 0$, continuously
extended at $y = 0$ by $-1$. -/
noncomputable def inftyXZero (y : ℝ) : ℝ :=
  if y = 0 then -1 else -y * (Real.cos y / Real.sin y)
theorem inftyXZero_def (y : ℝ) :
    inftyXZero y = if y = 0 then -1 else -y * (Real.cos y / Real.sin y) := by rfl
@[simp] theorem inftyXZero_zero : inftyXZero 0 = -1 := by simp [inftyXZero]
/-- Off-origin formula for $x_0(y)$ when $y \neq 0$. -/
theorem inftyXZero_of_ne_zero {y : ℝ} (hy : y ≠ 0) :
    inftyXZero y = -y * (Real.cos y / Real.sin y) := by simp [inftyXZero, hy]
/-- Evenness of $x_0(y)$. -/
@[simp] theorem inftyXZero_neg (y : ℝ) : inftyXZero (-y) = inftyXZero y := by
  rcases eq_or_ne y 0 with rfl | hy; · simp
  rw [inftyXZero_of_ne_zero (neg_ne_zero.mpr hy), inftyXZero_of_ne_zero hy, Real.cos_neg,
    Real.sin_neg, div_neg]; ring

/-- Algebraic identity $h(y) = \frac{1 - g(y)^2}{4\gamma^2 \sin^2 y}$ for $\gamma \neq 0$ and
$\sin y \neq 0$. -/
theorem inftyH_eq_inftyG {γ y : ℝ} (hγ : γ ≠ 0) (hsin : Real.sin y ≠ 0) :
    inftyH γ y = (1 - inftyG γ y ^ 2) / (4 * γ ^ 2 * Real.sin y ^ 2) := by
  have hy : y ≠ 0 := fun h ↦ hsin (by simp [h])
  rw [inftyH_of_ne_zero hy, inftyG_def]; field_simp [hγ, hsin]
  linear_combination Real.cos_sq_add_sin_sq y

/-- Continuity of $x_0(y)$ on $(-\pi, \pi)$. -/
theorem continuousOn_inftyXZero : ContinuousOn inftyXZero (Ioo (-Real.pi) Real.pi) := by
  have hc : ContinuousOn (fun y : ℝ ↦ -Real.cos y / Real.sinc y) (Ioo (-Real.pi) Real.pi) :=
    (Continuous.continuousOn (by fun_prop)).div Real.continuous_sinc.continuousOn
      fun y hy ↦ (Real.sinc_pos (abs_lt.mpr ⟨hy.1, hy.2⟩)).ne'
  refine hc.congr fun y hy ↦ ?_
  rcases eq_or_ne y 0 with rfl | hy0; · simp
  have hsinc : Real.sinc y ≠ 0 := (Real.sinc_pos (abs_lt.mpr ⟨hy.1, hy.2⟩)).ne'
  rw [inftyXZero_of_ne_zero hy0, ← mul_sinc y]; field_simp [hy0, hsinc]

private lemma inftyH_eq_inftyXZero {γ : ℝ} (hγ : γ ≠ 0) (y : ℝ) :
    inftyH γ y = 1 / (4 * γ ^ 2) - y ^ 2 + inftyXZero y / γ := by
  rcases eq_or_ne y 0 with rfl | hy0
  · simp only [inftyH_zero, inftyXZero_zero, sq, mul_zero, sub_zero]; field_simp [hγ]; ring
  · rw [inftyH_of_ne_zero hy0, inftyXZero_of_ne_zero hy0]; ring

/-- Continuity of $h(y)$ on $(-\pi, \pi)$ for $\gamma \neq 0$. -/
theorem continuousOn_inftyH {γ : ℝ} (hγ : γ ≠ 0) :
    ContinuousOn (inftyH γ) (Ioo (-Real.pi) Real.pi) :=
  ((continuousOn_const.sub (continuous_pow 2).continuousOn).add
    (continuousOn_inftyXZero.div_const γ)).congr fun y _ ↦ inftyH_eq_inftyXZero hγ y

private lemma tendsto_neg_inftyXZero_pi :
    Tendsto (fun y ↦ -inftyXZero y) (𝓝[<] Real.pi) atBot := by
  rw [Filter.tendsto_atBot]; intro B
  let D : ℝ := max (-B) 0 + 1
  have hD : 0 < D := by positivity
  have hcos : ∀ᶠ y in 𝓝[<] Real.pi, Real.cos y < -1 / 2 :=
    (Real.continuous_cos.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (by rw [Real.cos_pi]; norm_num))
  have hsin : ∀ᶠ y in 𝓝[<] Real.pi, Real.sin y < (Real.pi / 4) / D :=
    (Real.continuous_sin.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (by rw [Real.sin_pi]; exact div_pos (by positivity) hD))
  filter_upwards [Ioo_mem_nhdsLT (half_lt_self Real.pi_pos), hcos, hsin] with y hy hcy hsy
  have hy_pos : 0 < y := by linarith [Real.pi_pos, hy.1]
  have hsin_pos : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy_pos hy.2
  rw [inftyXZero_of_ne_zero hy_pos.ne', show -(-y * (Real.cos y / Real.sin y)) =
    (y * Real.cos y) / Real.sin y by ring]
  have hle : (y * Real.cos y) / Real.sin y ≤ -(Real.pi / 4) / Real.sin y :=
    div_le_div_of_nonneg_right (by nlinarith [hy.1, Real.pi_pos]) hsin_pos.le
  have hq : D ≤ (Real.pi / 4) / Real.sin y := by
    calc D = (Real.pi / 4) / ((Real.pi / 4) / D) := by
          field_simp [(show (Real.pi / 4 : ℝ) ≠ 0 by positivity), hD.ne']
      _ ≤ (Real.pi / 4) / Real.sin y :=
          div_le_div_of_nonneg_left (by positivity) hsin_pos hsy.le
  linarith [le_max_left (-B) 0, show -(Real.pi / 4) / Real.sin y = -((Real.pi / 4) / Real.sin y)
    by ring]

/-- As $y \to \pi^-$, $|h(y)| \to +\infty$ whenever $\gamma \neq 0$. -/
theorem tendsto_abs_inftyH_nhdsWithin_pi {γ : ℝ} (hγ : γ ≠ 0) :
    Tendsto (fun y ↦ |inftyH γ y|) (𝓝[<] Real.pi) atTop := by
  rw [Filter.tendsto_atTop]; intro M
  let C : ℝ := 1 / (4 * γ ^ 2) + Real.pi ^ 2
  have hev := tendsto_neg_inftyXZero_pi.eventually_lt_atBot (-((max M 0 + C + 1) * |γ|))
  filter_upwards [Ioo_mem_nhdsLT Real.pi_pos, hev] with y hy hcot
  rw [inftyH_eq_inftyXZero hγ y]
  have hnn : 0 ≤ (max M 0 + C + 1) * |γ| := by positivity
  have hq : max M 0 + C + 1 < |inftyXZero y / γ| := by
    rw [abs_div, abs_of_pos (by linarith : 0 < inftyXZero y)]
    exact (lt_div_iff₀ (abs_pos.mpr hγ)).mpr (by linarith)
  have hbdd : |1 / (4 * γ ^ 2) - y ^ 2| ≤ C := (abs_sub _ _).trans (by
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (sq_nonneg y)]
    dsimp [C]; nlinarith [hy.1, hy.2])
  have htri := abs_sub_abs_le_abs_sub (inftyXZero y / γ) (-(1 / (4 * γ ^ 2) - y ^ 2))
  rw [sub_neg_eq_add, add_comm, abs_neg] at htri
  linarith [le_max_left M 0]

/-- Derivative formula $g'(y) = -(1 - 2\gamma)\sin y + 2\gamma y \cos y$. -/
theorem hasDerivAt_inftyG (γ y : ℝ) :
    HasDerivAt (inftyG γ) (-(1 - 2 * γ) * Real.sin y + 2 * γ * y * Real.cos y) y := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 2 * γ * t) (2 * γ) y := by
    simpa using (hasDerivAt_id y).const_mul (2 * γ)
  exact ((Real.hasDerivAt_cos y).add (h1.mul (Real.hasDerivAt_sin y))).congr_deriv (by ring)

/-- Explicit value of `deriv (inftyG γ) y`. -/
theorem deriv_inftyG (γ y : ℝ) :
    deriv (inftyG γ) y = -(1 - 2 * γ) * Real.sin y + 2 * γ * y * Real.cos y :=
  (hasDerivAt_inftyG γ y).deriv

private lemma strictAntiOn_neg_inftyXZero :
    StrictAntiOn (fun y ↦ -inftyXZero y) (Ico 0 Real.pi) := by
  have hcont : ContinuousOn (fun y ↦ -inftyXZero y) (Ico 0 Real.pi) :=
    continuousOn_inftyXZero.neg.mono fun y hy ↦ ⟨by linarith [hy.1, Real.pi_pos], hy.2⟩
  refine strictAntiOn_of_deriv_neg (convex_Ico 0 Real.pi) hcont fun y hy ↦ ?_
  rw [interior_Ico] at hy
  have hsin : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2
  have hev : (fun t ↦ -inftyXZero t) =ᶠ[𝓝 y] fun t ↦ t * (Real.cos t / Real.sin t) := by
    filter_upwards [eventually_ne_nhds hy.1.ne'] with t ht; simp [inftyXZero_of_ne_zero ht]
  have hd : HasDerivAt (fun t ↦ t * (Real.cos t / Real.sin t))
      ((Real.sin (2 * y) - 2 * y) / (2 * Real.sin y ^ 2)) y := by
    refine ((hasDerivAt_id y).mul
      ((Real.hasDerivAt_cos y).div (Real.hasDerivAt_sin y) hsin.ne')).congr_deriv ?_
    simp only [Pi.div_apply, id_eq]; rw [Real.sin_two_mul]; field_simp [hsin.ne']
    linear_combination -y * Real.cos_sq_add_sin_sq y
  rw [(hd.congr_of_eventuallyEq hev).deriv]
  exact div_neg_of_neg_of_pos (sub_neg.mpr (Real.sin_lt (by linarith [hy.1]))) (by positivity)

private lemma deriv_inftyG_eq_sin_mul {γ y : ℝ} (hy : y ∈ Ioo 0 Real.pi) :
    deriv (inftyG γ) y = Real.sin y * ((2 * γ - 1) + 2 * γ * (-inftyXZero y)) := by
  have hsin : Real.sin y ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2).ne'
  rw [deriv_inftyG, inftyXZero_of_ne_zero hy.1.ne']; field_simp [hsin]; ring

/-- For $0 < \gamma \le 1/4$ and $y \in (0, \pi)$, one has $g'(y) < 0$, $|g(y)| < 1$, and
$h(y) > 0$. -/
theorem inftyG_inftyH_of_pos_le_quarter {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ 1 / 4) :
    (∀ y ∈ Ioo 0 Real.pi, deriv (inftyG γ) y < 0 ∧ |inftyG γ y| < 1 ∧ 0 < inftyH γ y) ∧
      0 ≤ inftyH γ 0 := by
  have hderiv : ∀ y ∈ Ioo 0 Real.pi, deriv (inftyG γ) y < 0 := fun y hy ↦ by
    have hcot : -inftyXZero y < 1 := by
      simpa using strictAntiOn_neg_inftyXZero ⟨le_rfl, Real.pi_pos⟩ ⟨hy.1.le, hy.2⟩ hy.1
    rw [deriv_inftyG_eq_sin_mul hy]
    exact mul_neg_of_pos_of_neg (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2) (by nlinarith)
  have hanti : StrictAntiOn (inftyG γ) (Icc 0 Real.pi) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 Real.pi) (continuous_inftyG γ).continuousOn fun y hy ↦
      hderiv y (by rwa [interior_Icc] at hy)
  refine ⟨fun y hy ↦ ?_, by rw [inftyH_zero]; exact div_nonneg (by linarith) (by positivity)⟩
  have hlt1 : inftyG γ y < 1 := by
    simpa using hanti ⟨le_rfl, Real.pi_pos.le⟩ ⟨hy.1.le, hy.2.le⟩ hy.1
  have hgt1 : -1 < inftyG γ y := by
    simpa using hanti ⟨hy.1.le, hy.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hy.2
  have hsin := Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2
  exact ⟨hderiv y hy, abs_lt.mpr ⟨hgt1, hlt1⟩,
    inftyH_eq_inftyG hγ0.ne' hsin.ne' ▸ div_pos (by nlinarith) (by positivity)⟩

private lemma unimodal_signed_inftyG {γ s : ℝ} (h2 : 0 < 2 * s * γ) (h0 : 0 < s * (4 * γ - 1)) :
    ∃ y_s ∈ Ioo 0 Real.pi, StrictMonoOn (fun y ↦ s * inftyG γ y) (Icc 0 y_s) ∧
      StrictAntiOn (fun y ↦ s * inftyG γ y) (Icc y_s Real.pi) := by
  let Φ : ℝ → ℝ := fun y ↦ s * (2 * γ - 1) + (2 * s * γ) * (-inftyXZero y)
  have hΦ_cont : ContinuousOn Φ (Ico 0 Real.pi) :=
    continuousOn_const.add (continuousOn_const.mul
      (continuousOn_inftyXZero.neg.mono fun y hy ↦ ⟨by linarith [hy.1, Real.pi_pos], hy.2⟩))
  have hΦ_anti : StrictAntiOn Φ (Ico 0 Real.pi) := fun a ha b hb hab ↦ by
    have := mul_lt_mul_of_pos_left (strictAntiOn_neg_inftyXZero ha hb hab) h2
    dsimp only [Φ]; linarith
  have hΦ0 : 0 < Φ 0 := by simp only [Φ, inftyXZero_zero, neg_neg, mul_one]; linarith
  have hΦ_bot : Tendsto Φ (𝓝[<] Real.pi) atBot :=
    tendsto_atBot_add_const_left _ _ (Filter.Tendsto.const_mul_atBot h2 tendsto_neg_inftyXZero_pi)
  have hev : ∀ᶠ y in 𝓝[<] Real.pi, y ∈ Ioo 0 Real.pi ∧ Φ y < 0 := by
    filter_upwards [Ioo_mem_nhdsLT Real.pi_pos, hΦ_bot.eventually_lt_atBot 0] with y hy hφ
    exact ⟨hy, hφ⟩
  obtain ⟨b, hb_Ioo, hb_neg⟩ := hev.exists
  obtain ⟨y_s, hys_Icc, hys_eq⟩ := intermediate_value_Icc' hb_Ioo.1.le
    (hΦ_cont.mono (Icc_subset_Ico_right hb_Ioo.2)) ⟨hb_neg.le, hΦ0.le⟩
  have hys : y_s ∈ Ioo 0 Real.pi :=
    ⟨lt_of_le_of_ne hys_Icc.1 fun h ↦ by rw [← h] at hys_eq; linarith,
      lt_of_le_of_lt hys_Icc.2 hb_Ioo.2⟩
  have hd (y : ℝ) (hy : y ∈ Ioo 0 Real.pi) :
      deriv (fun t ↦ s * inftyG γ t) y = Real.sin y * Φ y := by
    rw [((hasDerivAt_inftyG γ y).const_mul s).deriv, ← deriv_inftyG, deriv_inftyG_eq_sin_mul hy]
    dsimp [Φ]; ring
  have hc : Continuous (fun y ↦ s * inftyG γ y) := continuous_const.mul (continuous_inftyG γ)
  refine ⟨y_s, hys, strictMonoOn_of_deriv_pos (convex_Icc 0 y_s) hc.continuousOn fun y hy ↦ ?_,
    strictAntiOn_of_deriv_neg (convex_Icc y_s Real.pi) hc.continuousOn fun y hy ↦ ?_⟩
  · rw [interior_Icc] at hy; have hyp : y ∈ Ioo 0 Real.pi := ⟨hy.1, hy.2.trans hys.2⟩
    rw [hd y hyp]; exact mul_pos (Real.sin_pos_of_pos_of_lt_pi hyp.1 hyp.2)
      (hys_eq ▸ hΦ_anti ⟨hy.1.le, hyp.2⟩ ⟨hys.1.le, hys.2⟩ hy.2)
  · rw [interior_Icc] at hy; have hyp : y ∈ Ioo 0 Real.pi := ⟨hys.1.trans hy.1, hy.2⟩
    rw [hd y hyp]; exact mul_neg_of_pos_of_neg (Real.sin_pos_of_pos_of_lt_pi hyp.1 hyp.2)
      (hys_eq ▸ hΦ_anti ⟨hys.1.le, hys.2⟩ ⟨hyp.1.le, hy.2⟩ hy.1)

/-- Unique ordinate $y_0 \in (0, \pi)$ where $g(y_0) = 1$ and $x_1(y_0) = x_2(y_0)$ when
$\gamma > 1/4$. -/
noncomputable def inftyY0Pos (γ : ℝ) : ℝ := sInf {y ∈ Ioo 0 Real.pi | inftyG γ y = 1}
theorem inftyY0Pos_def (γ : ℝ) :
    inftyY0Pos γ = sInf {y ∈ Ioo 0 Real.pi | inftyG γ y = 1} := by rfl

/-- Specification and uniqueness of $y_0 = \mathrm{inftyY0Pos}\,\gamma \in (0, \pi)$ for
$\gamma > 1/4$: $g(y_0) = 1$, $h(y_0) = 0$, $x_1(y_0) = x_2(y_0)$, $h < 0$ on $(0, y_0)$,
$h > 0$ on $(y_0, \pi)$, and $y_0$ is the unique root of $h(y) = 0$ on $(0, \pi)$. -/
theorem inftyY0Pos_spec {γ : ℝ} (hγ : 1 / 4 < γ) :
    let y₀ := inftyY0Pos γ
    y₀ ∈ Ioo 0 Real.pi ∧ inftyG γ y₀ = 1 ∧ inftyH γ y₀ = 0 ∧ inftyX1 γ y₀ = inftyX2 γ y₀ ∧
      (∀ y ∈ Ioo 0 y₀, 1 < inftyG γ y ∧ inftyH γ y < 0) ∧
      (∀ y ∈ Ioo y₀ Real.pi, |inftyG γ y| < 1 ∧ 0 < inftyH γ y) ∧
      (∀ y ∈ Ioo 0 Real.pi, (inftyH γ y = 0 ↔ y = y₀) ∧
        (0 ≤ inftyH γ y ∧ inftyX1 γ y = inftyX2 γ y ↔ y = y₀)) := by
  have hγ0 : 0 < γ := by linarith
  obtain ⟨y_s, hys, hmono, hanti⟩ := unimodal_signed_inftyG (s := 1) (by linarith) (by linarith)
  simp only [one_mul] at hmono hanti
  have hG_ys : 1 < inftyG γ y_s := by
    simpa using hmono ⟨le_rfl, hys.1.le⟩ ⟨hys.1.le, le_rfl⟩ hys.1
  obtain ⟨y₀, hy₀_Icc, hG₀⟩ := intermediate_value_Icc' hys.2.le
    (continuous_inftyG γ).continuousOn ⟨by simp, hG_ys.le⟩
  have hy₀_gt : y_s < y₀ := lt_of_le_of_ne hy₀_Icc.1 fun h ↦ by rw [← h] at hG₀; linarith
  have hy₀_lt : y₀ < Real.pi := lt_of_le_of_ne hy₀_Icc.2 fun h ↦ by
    rw [h, inftyG_pi] at hG₀; norm_num at hG₀
  have hy₀ : y₀ ∈ Ioo 0 Real.pi := ⟨hys.1.trans hy₀_gt, hy₀_lt⟩
  have hG_lt (y : ℝ) (hy : y ∈ Ioo 0 y₀) : 1 < inftyG γ y :=
    (le_or_gt y y_s).elim (fun hle ↦ by simpa using hmono ⟨le_rfl, hys.1.le⟩ ⟨hy.1.le, hle⟩ hy.1)
      (fun hgt ↦ hG₀ ▸ hanti ⟨hgt.le, (hy.2.trans hy₀_lt).le⟩ ⟨hy₀_gt.le, hy₀_lt.le⟩ hy.2)
  have hG_gt (y : ℝ) (hy : y ∈ Ioo y₀ Real.pi) : |inftyG γ y| < 1 :=
    abs_lt.mpr ⟨by simpa using hanti ⟨(hy₀_gt.trans hy.1).le, hy.2.le⟩ ⟨hys.2.le, le_rfl⟩ hy.2,
      hG₀ ▸ hanti ⟨hy₀_gt.le, hy₀_lt.le⟩ ⟨(hy₀_gt.trans hy.1).le, hy.2.le⟩ hy.1⟩
  have hset : {y ∈ Ioo 0 Real.pi | inftyG γ y = 1} = {y₀} := by
    ext y; simp only [Set.mem_ofPred_eq, mem_singleton_iff]
    refine ⟨fun ⟨hy, hgy⟩ ↦ ?_, fun h ↦ h ▸ ⟨hy₀, hG₀⟩⟩
    rcases lt_trichotomy y y₀ with h1 | rfl | h2
    · exact absurd hgy (hG_lt y ⟨hy.1, h1⟩).ne'
    · rfl
    · exact absurd hgy (abs_lt.mp (hG_gt y ⟨h2, hy.2⟩)).2.ne
  rw [show inftyY0Pos γ = y₀ by rw [inftyY0Pos_def, hset, csInf_singleton]]
  have hH_eq (y : ℝ) (hy : y ∈ Ioo 0 Real.pi) :
      inftyH γ y = (1 - inftyG γ y ^ 2) / (4 * γ ^ 2 * Real.sin y ^ 2) ∧
        0 < 4 * γ ^ 2 * Real.sin y ^ 2 := by
    have hsin := Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2
    exact ⟨inftyH_eq_inftyG hγ0.ne' hsin.ne', by positivity⟩
  have hH₀ : inftyH γ y₀ = 0 := by rw [(hH_eq _ hy₀).1, hG₀]; norm_num
  have hX₀ : inftyX1 γ y₀ = inftyX2 γ y₀ := by simp [inftyX1, inftyX2, hH₀]
  have hlt (y : ℝ) (hy : y ∈ Ioo 0 y₀) : 1 < inftyG γ y ∧ inftyH γ y < 0 :=
    ⟨hG_lt y hy, (hH_eq y ⟨hy.1, hy.2.trans hy₀.2⟩).1 ▸
      div_neg_of_neg_of_pos (by nlinarith [hG_lt y hy]) (hH_eq y ⟨hy.1, hy.2.trans hy₀.2⟩).2⟩
  have hgt (y : ℝ) (hy : y ∈ Ioo y₀ Real.pi) : |inftyG γ y| < 1 ∧ 0 < inftyH γ y := by
    obtain ⟨hg1, hg2⟩ := abs_lt.mp (hG_gt y hy)
    exact ⟨hG_gt y hy, (hH_eq y ⟨hy₀.1.trans hy.1, hy.2⟩).1 ▸
      div_pos (by nlinarith) (hH_eq y ⟨hy₀.1.trans hy.1, hy.2⟩).2⟩
  refine ⟨hy₀, hG₀, hH₀, hX₀, hlt, hgt, fun y hy ↦ ?_⟩
  have huniq : inftyH γ y = 0 ↔ y = y₀ := ⟨fun h0 ↦ by
    rcases lt_trichotomy y y₀ with h1 | rfl | h2
    · exact absurd h0 (hlt y ⟨hy.1, h1⟩).2.ne
    · rfl
    · exact absurd h0 (hgt y ⟨h2, hy.2⟩).2.ne', fun h ↦ h ▸ hH₀⟩
  exact ⟨huniq, ⟨fun ⟨hnn, hx⟩ ↦ huniq.mp (le_antisymm (Real.sqrt_eq_zero'.mp
    (by dsimp [inftyX1, inftyX2] at hx; linarith)) hnn), fun h ↦ h ▸ ⟨hH₀.ge, hX₀⟩⟩⟩

/-- Unique ordinate $y_0 \in (0, \pi)$ where $g(y_0) = -1$ and $x_1(y_0) = x_2(y_0)$ when
$\gamma < 0$. -/
noncomputable def inftyY0Neg (γ : ℝ) : ℝ := sInf {y ∈ Ioo 0 Real.pi | inftyG γ y = -1}
theorem inftyY0Neg_def (γ : ℝ) :
    inftyY0Neg γ = sInf {y ∈ Ioo 0 Real.pi | inftyG γ y = -1} := by rfl

/-- Specification and uniqueness of $y_0 = \mathrm{inftyY0Neg}\,\gamma \in (0, \pi)$ for
$\gamma < 0$: $g(y_0) = -1$, $h(y_0) = 0$, $x_1(y_0) = x_2(y_0)$, $h > 0$ on $(0, y_0)$,
$h < 0$ on $(y_0, \pi)$, and $y_0$ is the unique root of $h(y) = 0$ on $(0, \pi)$. -/
theorem inftyY0Neg_spec {γ : ℝ} (hγ : γ < 0) :
    let y₀ := inftyY0Neg γ
    y₀ ∈ Ioo 0 Real.pi ∧ inftyG γ y₀ = -1 ∧ inftyH γ y₀ = 0 ∧ inftyX1 γ y₀ = inftyX2 γ y₀ ∧
      (∀ y ∈ Ioo 0 y₀, |inftyG γ y| < 1 ∧ 0 < inftyH γ y) ∧
      (∀ y ∈ Ioo y₀ Real.pi, inftyG γ y < -1 ∧ inftyH γ y < 0) ∧
      (∀ y ∈ Ioo 0 Real.pi, (inftyH γ y = 0 ↔ y = y₀) ∧
        (0 ≤ inftyH γ y ∧ inftyX1 γ y = inftyX2 γ y ↔ y = y₀)) := by
  obtain ⟨y_s, hys, hmono, hanti⟩ := unimodal_signed_inftyG (s := -1) (by linarith) (by linarith)
  simp only [neg_one_mul] at hmono hanti
  have hG_ys : inftyG γ y_s < -1 := by
    have := hanti ⟨le_rfl, hys.2.le⟩ ⟨hys.2.le, le_rfl⟩ hys.2
    simp only [inftyG_pi, neg_neg] at this; linarith
  obtain ⟨y₀, hy₀_Icc, hG₀⟩ := intermediate_value_Icc' hys.1.le
    (continuous_inftyG γ).continuousOn ⟨hG_ys.le, by simp⟩
  have hy₀_gt : 0 < y₀ := lt_of_le_of_ne hy₀_Icc.1 fun h ↦ by
    rw [← h, inftyG_zero] at hG₀; norm_num at hG₀
  have hy₀_lt : y₀ < y_s := lt_of_le_of_ne hy₀_Icc.2 fun h ↦ by rw [h] at hG₀; linarith
  have hy₀ : y₀ ∈ Ioo 0 Real.pi := ⟨hy₀_gt, hy₀_lt.trans hys.2⟩
  have hG_lt (y : ℝ) (hy : y ∈ Ioo 0 y₀) : |inftyG γ y| < 1 := by
    have h1 := hmono ⟨hy.1.le, (hy.2.trans hy₀_lt).le⟩ ⟨hy₀_gt.le, hy₀_lt.le⟩ hy.2
    have h2 := hmono ⟨le_rfl, hys.1.le⟩ ⟨hy.1.le, (hy.2.trans hy₀_lt).le⟩ hy.1
    dsimp only at h1 h2; rw [hG₀] at h1; rw [inftyG_zero] at h2
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hG_gt (y : ℝ) (hy : y ∈ Ioo y₀ Real.pi) : inftyG γ y < -1 := by
    rcases le_or_gt y y_s with hle | hgt
    · have := hmono ⟨hy₀_gt.le, hy₀_lt.le⟩ ⟨(hy₀_gt.trans hy.1).le, hle⟩ hy.1
      dsimp only at this; rw [hG₀] at this; linarith
    · have := hanti ⟨hgt.le, hy.2.le⟩ ⟨hys.2.le, le_rfl⟩ hy.2
      dsimp only at this; rw [inftyG_pi] at this; linarith
  have hset : {y ∈ Ioo 0 Real.pi | inftyG γ y = -1} = {y₀} := by
    ext y; simp only [Set.mem_ofPred_eq, mem_singleton_iff]
    refine ⟨fun ⟨hy, hgy⟩ ↦ ?_, fun h ↦ h ▸ ⟨hy₀, hG₀⟩⟩
    rcases lt_trichotomy y y₀ with h1 | rfl | h2
    · exact absurd hgy (abs_lt.mp (hG_lt y ⟨hy.1, h1⟩)).1.ne'
    · rfl
    · exact absurd hgy (hG_gt y ⟨h2, hy.2⟩).ne
  rw [show inftyY0Neg γ = y₀ by rw [inftyY0Neg_def, hset, csInf_singleton]]
  have hH_eq (y : ℝ) (hy : y ∈ Ioo 0 Real.pi) :
      inftyH γ y = (1 - inftyG γ y ^ 2) / (4 * γ ^ 2 * Real.sin y ^ 2) ∧
        0 < 4 * γ ^ 2 * Real.sin y ^ 2 := by
    have hsin := Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2
    exact ⟨inftyH_eq_inftyG hγ.ne hsin.ne',
      mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hγ.ne)) (sq_pos_of_pos hsin)⟩
  have hH₀ : inftyH γ y₀ = 0 := by rw [(hH_eq _ hy₀).1, hG₀]; norm_num
  have hX₀ : inftyX1 γ y₀ = inftyX2 γ y₀ := by simp [inftyX1, inftyX2, hH₀]
  have hlt (y : ℝ) (hy : y ∈ Ioo 0 y₀) : |inftyG γ y| < 1 ∧ 0 < inftyH γ y := by
    obtain ⟨hg1, hg2⟩ := abs_lt.mp (hG_lt y hy)
    exact ⟨hG_lt y hy, (hH_eq y ⟨hy.1, hy.2.trans hy₀.2⟩).1 ▸
      div_pos (by nlinarith) (hH_eq y ⟨hy.1, hy.2.trans hy₀.2⟩).2⟩
  have hgt (y : ℝ) (hy : y ∈ Ioo y₀ Real.pi) : inftyG γ y < -1 ∧ inftyH γ y < 0 :=
    ⟨hG_gt y hy, (hH_eq y ⟨hy₀.1.trans hy.1, hy.2⟩).1 ▸
      div_neg_of_neg_of_pos (by nlinarith [hG_gt y hy]) (hH_eq y ⟨hy₀.1.trans hy.1, hy.2⟩).2⟩
  refine ⟨hy₀, hG₀, hH₀, hX₀, hlt, hgt, fun y hy ↦ ?_⟩
  have huniq : inftyH γ y = 0 ↔ y = y₀ := ⟨fun h0 ↦ by
    rcases lt_trichotomy y y₀ with h1 | rfl | h2
    · exact absurd h0 (hlt y ⟨hy.1, h1⟩).2.ne'
    · rfl
    · exact absurd h0 (hgt y ⟨h2, hy.2⟩).2.ne, fun h ↦ h ▸ hH₀⟩
  exact ⟨huniq, ⟨fun ⟨hnn, hx⟩ ↦ huniq.mp (le_antisymm (Real.sqrt_eq_zero'.mp
    (by dsimp [inftyX1, inftyX2] at hx; linarith)) hnn), fun h ↦ h ▸ ⟨hH₀.ge, hX₀⟩⟩⟩


end Papers.arxiv_2011_06199
