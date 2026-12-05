module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas J. Russell, Louis F. Rossi,
   "Analysis and Simulation of a Novel Run-and-Tumble Model with Autochemotaxis",
   arXiv:2009.03221 (v2), https://arxiv.org/abs/2009.03221. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2009_03221.Defs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# One-Dimensional Run-and-Tumble Autochemotaxis Model Analysis

Calculus of the regularized chemotactic tumbling response and chemical deposition functions,
non-dimensionalization equivalence of the 1D PDE system, Kac–Goldstein telegrapher reduction and
periodic plankton mass conservation, first-order perturbation linearization around constant steady
states, and the $\delta = 0$ stitched-exponential steady state, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2009_03221.hasDerivAt_tumbleResponse`,
  `Papers.arxiv_2009_03221.strictMono_tumbleResponse`,
  `Papers.arxiv_2009_03221.tendsto_tumbleResponse_zero_right`: derivative, monotonicity, and
  $\delta \to 0^+$ limit of `tumbleResponse`.
- `Papers.arxiv_2009_03221.switchDeposition_pos`,
  `Papers.arxiv_2009_03221.strictAnti_switchDeposition`,
  `Papers.arxiv_2009_03221.tendsto_switchDeposition_zero_right`,
  `Papers.arxiv_2009_03221.tendsto_linearSwitchDeposition_zero_right`,
  `Papers.arxiv_2009_03221.tendsto_switchDeposition_atTop`: deposition calculus and limits.
- `Papers.arxiv_2009_03221.rescaleField1D`, `Papers.arxiv_2009_03221.isSol1DDim_iff_isSol1D`:
  1D dimensional vs. non-dimensional PDE equivalence.
- `Papers.arxiv_2009_03221.totalDensity1D`, `Papers.arxiv_2009_03221.planktonFlux1D`,
  `Papers.arxiv_2009_03221.isCoupledSol1D_totalDensity1D`,
  `Papers.arxiv_2009_03221.spatialIntegral1D_totalDensity1D_eq`: telegrapher reduction and
  periodic 1D plankton mass conservation.
- `Papers.arxiv_2009_03221.isSol1D_const_iff`,
  `Papers.arxiv_2009_03221.isLinearizedSol1D_iff_deriv_residuals_zero`: constant steady states
  and first-order perturbation linearization.
- `Papers.arxiv_2009_03221.stitchedAmplitude1D`,
  `Papers.arxiv_2009_03221.stitchedSteadyState1D`,
  `Papers.arxiv_2009_03221.integral_stitchedSteadyState1D`: $\delta = 0$ stitched steady state.

## Source correspondence

- `ARXIV_MS.tex` (`arXiv:2009.03221v2`), Sections 3, 4.1–4.2 & 5.1: Eqs. (2), (3), (9a)–(10c),
  (11a)–(11b), (12a)–(12b), (13), (14a)–(14c), (21), and (22).
-/

public section

namespace Papers.arxiv_2009_03221

open Filter Topology
open scoped ContDiff

/-! ### Regularized Chemotactic Response and Deposition Function Calculus -/

private lemma hasDerivAt_tanh_real (x : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
  rw [show Real.tanh = fun y ↦ Real.sinh y / Real.cosh y from funext Real.tanh_eq_sinh_div_cosh]
  convert (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne' using 1
  rw [← Real.cosh_sq_sub_sinh_sq x]; ring

private lemma contDiff_tanh_real {n : WithTop ℕ∞} : ContDiff ℝ n Real.tanh := by
  rw [show Real.tanh = fun y ↦ Real.sinh y / Real.cosh y from funext Real.tanh_eq_sinh_div_cosh]
  exact Real.contDiff_sinh.div Real.contDiff_cosh fun y ↦ (Real.cosh_pos y).ne'

private lemma tendsto_tanh_atTop_real : Tendsto Real.tanh atTop (𝓝 1) := by
  have heq : Real.tanh = fun x ↦ (1 - Real.exp (-(2 * x))) / (1 + Real.exp (-(2 * x))) := by
    ext x
    have h2 : Real.exp (-(2 * x)) = Real.exp (-x) * Real.exp (-x) := by
      rw [← Real.exp_add]; ring_nf
    have hmul : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, h2,
      div_eq_div_iff (by positivity) (by positivity)]
    linear_combination Real.exp (-x) * hmul
  rw [heq]
  have hexp0 : Tendsto (fun x : ℝ ↦ Real.exp (-(2 * x))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (Tendsto.const_mul_atTop zero_lt_two tendsto_id))
  have hnum : Tendsto (fun x : ℝ ↦ 1 - Real.exp (-(2 * x))) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hexp0
  have hden : Tendsto (fun x : ℝ ↦ 1 + Real.exp (-(2 * x))) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add hexp0
  convert hnum.div hden (by norm_num) using 2; norm_num

private lemma tendsto_tanh_atBot_real : Tendsto Real.tanh atBot (𝓝 (-1)) := by
  rw [show Real.tanh = fun x ↦ -Real.tanh (-x) by ext x; simp [Real.tanh_neg]]
  exact (tendsto_tanh_atTop_real.comp tendsto_neg_atBot_atTop).neg

/-- Exact derivative $\delta^2 / (s^2 + \delta^2)^{3/2}$ of `tumbleResponse δ` for
$\delta \neq 0$. -/
theorem hasDerivAt_tumbleResponse {δ : ℝ} (hδ : δ ≠ 0) (s : ℝ) :
    HasDerivAt (tumbleResponse δ) (δ ^ 2 / (Real.sqrt (s ^ 2 + δ ^ 2)) ^ 3) s := by
  rw [tumbleResponse_def]
  have hpos : 0 < s ^ 2 + δ ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg s) (sq_pos_of_ne_zero hδ)
  have hr : Real.sqrt (s ^ 2 + δ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hquad : HasDerivAt (fun x : ℝ ↦ x ^ 2 + δ ^ 2) (2 * s) s := by
    convert (hasDerivAt_pow 2 s).add_const (δ ^ 2) using 1; ring
  convert (hasDerivAt_id' s).div (hquad.sqrt hpos.ne') hr using 1
  field_simp [hr]; rw [Real.sq_sqrt hpos.le]; ring

/-- At $s = 0$, `tumbleResponse δ` has derivative $1 / \delta$ for $\delta > 0$. -/
theorem hasDerivAt_tumbleResponse_zero {δ : ℝ} (hδ : 0 < δ) :
    HasDerivAt (tumbleResponse δ) (1 / δ) 0 := by
  convert hasDerivAt_tumbleResponse hδ.ne' 0 using 1
  rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq hδ.le]
  have hne : δ ≠ 0 := hδ.ne'; field_simp [hne]

/-- Pointwise derivative `deriv (tumbleResponse δ) 0 = 1 / δ` for $\delta > 0$. -/
theorem deriv_tumbleResponse_zero {δ : ℝ} (hδ : 0 < δ) :
    deriv (tumbleResponse δ) 0 = 1 / δ := by
  exact (hasDerivAt_tumbleResponse_zero hδ).deriv

/-- For $\delta \neq 0$, `tumbleResponse δ` is strictly increasing on $\mathbb{R}$. -/
theorem strictMono_tumbleResponse {δ : ℝ} (hδ : δ ≠ 0) : StrictMono (tumbleResponse δ) := by
  refine strictMono_of_deriv_pos fun s ↦ ?_
  rw [(hasDerivAt_tumbleResponse hδ s).deriv]
  have hpos : 0 < s ^ 2 + δ ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg s) (sq_pos_of_ne_zero hδ)
  exact div_pos (sq_pos_of_ne_zero hδ) (pow_pos (Real.sqrt_pos.mpr hpos) 3)

/-- Pointwise convergence of `tumbleResponse δ s` to `classicTumbleResponse s` as
$\delta \to 0^+$. -/
theorem tendsto_tumbleResponse_zero_right (s : ℝ) :
    Tendsto (fun δ ↦ tumbleResponse δ s) (𝓝[>] 0) (𝓝 (classicTumbleResponse s)) := by
  simp only [tumbleResponse_apply]
  rcases lt_trichotomy 0 s with hs | rfl | hs
  · rw [classicTumbleResponse_of_pos hs, show (1 : ℝ) = s / Real.sqrt (s ^ 2 + (0 : ℝ) ^ 2) by
      simp [Real.sqrt_sq hs.le, hs.ne']]
    exact (continuousAt_const.div ((continuous_const.add (continuous_pow 2)).sqrt.continuousAt)
      (by simp [Real.sqrt_sq hs.le, hs.ne'])).tendsto.mono_left nhdsWithin_le_nhds
  · rw [classicTumbleResponse_zero]; simp only [zero_div]; exact tendsto_const_nhds
  · have habs : Real.sqrt (s ^ 2) = -s := by rw [Real.sqrt_sq_eq_abs, abs_of_neg hs]
    rw [classicTumbleResponse_of_neg hs, show (-1 : ℝ) = s / Real.sqrt (s ^ 2 + (0 : ℝ) ^ 2) by
      rw [sq (0 : ℝ), mul_zero, add_zero, habs, div_neg_self hs.ne]]
    exact (continuousAt_const.div ((continuous_const.add (continuous_pow 2)).sqrt.continuousAt)
      (by simp [habs, hs.ne])).tendsto.mono_left nhdsWithin_le_nhds

/-- Pointwise convergence of `tumbleRate lam₀ δ s` to $(\lambda_0 / 2)(1 - \mathrm{sgn}(s))$ as
$\delta \to 0^+$. -/
theorem tendsto_tumbleRate_zero_right (lam₀ s : ℝ) :
    Tendsto (fun δ ↦ tumbleRate lam₀ δ s) (𝓝[>] 0)
      (𝓝 ((lam₀ / 2) * (1 - classicTumbleResponse s))) := by
  rw [show (fun δ ↦ tumbleRate lam₀ δ s) = fun δ ↦ (lam₀ / 2) * (1 - tumbleResponse δ s) from
    funext fun δ ↦ by rw [tumbleRate_def]]
  exact tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_tumbleResponse_zero_right s))

/-- Strict positivity of `switchDeposition` for $\gamma > 0$. -/
theorem switchDeposition_pos {γ : ℝ} (hγ : 0 < γ) (c₀ T₀ c : ℝ) :
    0 < switchDeposition γ c₀ T₀ c := by
  rw [switchDeposition_apply]
  exact mul_pos (half_pos hγ) (by linarith [Real.neg_one_lt_tanh ((c₀ - c) / T₀)])

/-- Strict upper bound $\gamma$ of `switchDeposition` for $\gamma > 0$. -/
theorem switchDeposition_lt {γ : ℝ} (hγ : 0 < γ) (c₀ T₀ c : ℝ) :
    switchDeposition γ c₀ T₀ c < γ := by
  rw [switchDeposition_apply]; nlinarith [Real.tanh_lt_one ((c₀ - c) / T₀)]

/-- Infinite smoothness of `switchDeposition γ c₀ T₀`. -/
theorem contDiff_switchDeposition (γ c₀ T₀ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (switchDeposition γ c₀ T₀) := by
  rw [switchDeposition_def]
  exact contDiff_const.mul
    ((contDiff_tanh_real.comp ((contDiff_const.sub contDiff_id).div_const T₀)).add contDiff_const)

/-- Infinite smoothness of `linearSwitchDeposition γ c₀ T₀`. -/
theorem contDiff_linearSwitchDeposition (γ c₀ T₀ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (linearSwitchDeposition γ c₀ T₀) := by
  rw [linearSwitchDeposition_def]
  exact ((contDiff_const.mul (contDiff_id.add contDiff_const)).div_const (2 * c₀)).mul
    ((contDiff_tanh_real.comp ((contDiff_const.sub contDiff_id).div_const T₀)).add contDiff_const)

/-- Explicit derivative of `switchDeposition γ c₀ T₀` at $c$ for $T_0 \neq 0$. -/
theorem hasDerivAt_switchDeposition (γ c₀ : ℝ) {T₀ : ℝ} (hT₀ : T₀ ≠ 0) (c : ℝ) :
    HasDerivAt (switchDeposition γ c₀ T₀)
      (-γ / (2 * T₀ * Real.cosh ((c₀ - c) / T₀) ^ 2)) c := by
  rw [switchDeposition_def]
  have htanh := (hasDerivAt_tanh_real ((c₀ - c) / T₀)).comp c
    (((hasDerivAt_id' c).const_sub c₀).div_const T₀)
  have hcosh : Real.cosh ((c₀ - c) / T₀) ≠ 0 := (Real.cosh_pos _).ne'
  convert (htanh.add_const (1 : ℝ)).const_mul (γ / 2) using 1
  · rfl
  · field_simp [hT₀, hcosh]

/-- Pointwise derivative formula for `switchDeposition γ c₀ T₀` when $T_0 \neq 0$. -/
theorem deriv_switchDeposition (γ c₀ : ℝ) {T₀ : ℝ} (hT₀ : T₀ ≠ 0) (c : ℝ) :
    deriv (switchDeposition γ c₀ T₀) c = -γ / (2 * T₀ * Real.cosh ((c₀ - c) / T₀) ^ 2) := by
  exact (hasDerivAt_switchDeposition γ c₀ hT₀ c).deriv

/-- Strict negativity of `deriv (switchDeposition γ c₀ T₀)` for $\gamma > 0$ and $T_0 > 0$. -/
theorem deriv_switchDeposition_neg {γ T₀ : ℝ} (hγ : 0 < γ) (hT₀ : 0 < T₀) (c₀ c : ℝ) :
    deriv (switchDeposition γ c₀ T₀) c < 0 := by
  rw [deriv_switchDeposition γ c₀ hT₀.ne' c, neg_div]
  exact neg_lt_zero.mpr (div_pos hγ
    (mul_pos (mul_pos zero_lt_two hT₀) (sq_pos_of_pos (Real.cosh_pos _))))

/-- Strict antitone monotonicity of `switchDeposition γ c₀ T₀` for $\gamma > 0$ and $T_0 > 0$. -/
theorem strictAnti_switchDeposition {γ T₀ : ℝ} (hγ : 0 < γ) (hT₀ : 0 < T₀) (c₀ : ℝ) :
    StrictAnti (switchDeposition γ c₀ T₀) := by
  exact strictAnti_of_deriv_neg (deriv_switchDeposition_neg hγ hT₀ c₀)

/-- Sharp Heaviside limit of `switchDeposition` as $T_0 \to 0^+$ for $c \neq c_0$. -/
theorem tendsto_switchDeposition_zero_right (γ : ℝ) {c₀ c : ℝ} (hc : c ≠ c₀) :
    Tendsto (fun T₀ ↦ switchDeposition γ c₀ T₀ c) (𝓝[>] 0)
      (𝓝 (sharpSwitchDeposition γ c₀ c)) := by
  simp only [switchDeposition_apply]
  rcases hc.lt_or_gt with hlt | hgt
  · have hsub : 0 < c₀ - c := sub_pos.mpr hlt
    have htop : Tendsto (fun T₀ : ℝ ↦ (c₀ - c) / T₀) (𝓝[>] 0) atTop := by
      simpa [div_eq_mul_inv] using Tendsto.const_mul_atTop hsub tendsto_inv_nhdsGT_zero
    rw [show sharpSwitchDeposition γ c₀ c = (γ / 2) * (1 + 1) by
      simp [sharpSwitchDeposition_apply, hsub]; ring]
    exact (tendsto_const_nhds (x := γ / 2)).mul
      ((tendsto_tanh_atTop_real.comp htop).add (tendsto_const_nhds (x := (1 : ℝ))))
  · have hsub_neg : ¬ 0 < c₀ - c := not_lt.mpr (sub_nonpos.mpr hgt.le)
    have htop : Tendsto (fun T₀ : ℝ ↦ (c - c₀) / T₀) (𝓝[>] 0) atTop := by
      simpa [div_eq_mul_inv] using
        Tendsto.const_mul_atTop (sub_pos.mpr hgt) tendsto_inv_nhdsGT_zero
    have hbot : Tendsto (fun T₀ : ℝ ↦ (c₀ - c) / T₀) (𝓝[>] 0) atBot := by
      rw [show (fun T₀ : ℝ ↦ (c₀ - c) / T₀) = fun T₀ : ℝ ↦ -((c - c₀) / T₀) by ext; ring]
      exact tendsto_neg_atTop_atBot.comp htop
    rw [show sharpSwitchDeposition γ c₀ c = (γ / 2) * (-1 + 1) by
      simp [sharpSwitchDeposition_apply, hsub_neg]]
    exact (tendsto_const_nhds (x := γ / 2)).mul
      ((tendsto_tanh_atBot_real.comp hbot).add (tendsto_const_nhds (x := (1 : ℝ))))

/-- Sharp Heaviside limit of `linearSwitchDeposition` as $T_0 \to 0^+$ for $c_0 > 0$,
$c \neq c_0$. -/
theorem tendsto_linearSwitchDeposition_zero_right (γ : ℝ) {c₀ c : ℝ} (hc₀ : 0 < c₀)
    (hc : c ≠ c₀) :
    Tendsto (fun T₀ ↦ linearSwitchDeposition γ c₀ T₀ c) (𝓝[>] 0)
      (𝓝 (sharpLinearSwitchDeposition (γ / c₀) c₀ ((1 / 5 : ℝ) * c₀) c)) := by
  have hc₀_ne : c₀ ≠ 0 := hc₀.ne'
  rw [show (fun T₀ ↦ linearSwitchDeposition γ c₀ T₀ c) =
      fun T₀ ↦ ((c + (1 / 5 : ℝ) * c₀) / c₀) * switchDeposition γ c₀ T₀ c by
    ext T₀; rw [linearSwitchDeposition_apply, switchDeposition_apply]; field_simp [hc₀_ne],
    show sharpLinearSwitchDeposition (γ / c₀) c₀ ((1 / 5 : ℝ) * c₀) c =
      ((c + (1 / 5 : ℝ) * c₀) / c₀) * sharpSwitchDeposition γ c₀ c by
    rw [sharpLinearSwitchDeposition_apply, sharpSwitchDeposition_apply]; field_simp [hc₀_ne]]
  exact tendsto_const_nhds.mul (tendsto_switchDeposition_zero_right γ hc)

/-- Large-threshold limit recovering `constDeposition γ` as $c_0 \to \infty$ for $T_0 > 0$. -/
theorem tendsto_switchDeposition_atTop (γ : ℝ) {T₀ : ℝ} (hT₀ : 0 < T₀) (c : ℝ) :
    Tendsto (fun c₀ ↦ switchDeposition γ c₀ T₀ c) atTop (𝓝 (constDeposition γ c)) := by
  simp only [switchDeposition_apply]
  have htop : Tendsto (fun c₀ : ℝ ↦ (c₀ - c) / T₀) atTop atTop := by
    rw [show (fun c₀ : ℝ ↦ (c₀ - c) / T₀) = fun c₀ : ℝ ↦ T₀⁻¹ * (c₀ - c) by ext; ring]
    exact Tendsto.const_mul_atTop (inv_pos.mpr hT₀)
      (tendsto_atTop_add_const_right atTop (-c) tendsto_id)
  rw [show constDeposition γ c = (γ / 2) * (1 + 1) by rw [constDeposition_apply]; ring]
  exact (tendsto_const_nhds (x := γ / 2)).mul
    ((tendsto_tanh_atTop_real.comp htop).add (tendsto_const_nhds (x := (1 : ℝ))))

/-! ### Non-Dimensionalization Equivalence in 1D -/

/-- Space-time rescaling $u^\star(x^\star, t^\star) = u((v / \lambda_0) x^\star,
(1 / \lambda_0) t^\star)$ mapping a dimensional 1D field to non-dimensional coordinates. -/
noncomputable def rescaleField1D (lam₀ v : ℝ) (u : ℝ → ℝ → ℝ) (xStar tStar : ℝ) : ℝ :=
  u ((v / lam₀) * xStar) ((1 / lam₀) * tStar)
theorem rescaleField1D_def (lam₀ v : ℝ) (u : ℝ → ℝ → ℝ) :
    rescaleField1D lam₀ v u = fun xStar tStar ↦ u ((v / lam₀) * xStar) ((1 / lam₀) * tStar) := by
  rfl
@[simp] theorem rescaleField1D_apply (lam₀ v : ℝ) (u : ℝ → ℝ → ℝ) (xStar tStar : ℝ) :
    rescaleField1D lam₀ v u xStar tStar = u ((v / lam₀) * xStar) ((1 / lam₀) * tStar) := by rfl

private lemma deriv_comp_const_mul_real (g : ℝ → ℝ) (a x : ℝ) :
    deriv (fun y : ℝ ↦ g (a * y)) x = a * deriv g (a * x) := by
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases hg : DifferentiableAt ℝ g (a * x)
    · exact ((hg.hasDerivAt.comp x (hasDerivAt_const_mul a)).deriv).trans (mul_comm _ _)
    · rw [deriv_zero_of_not_differentiableAt hg, mul_zero]
      refine deriv_zero_of_not_differentiableAt fun h ↦ hg ?_
      have hcomp : DifferentiableAt ℝ ((fun y ↦ g (a * y)) ∘ fun z ↦ a⁻¹ * z) (a * x) :=
        DifferentiableAt.comp (a * x) (by simpa [inv_mul_cancel_left₀ ha x] using h)
          (differentiableAt_id.const_mul a⁻¹)
      rwa [show ((fun y ↦ g (a * y)) ∘ fun z ↦ a⁻¹ * z) = g by
        ext z; simp [← mul_assoc, mul_inv_cancel₀ ha]] at hcomp

private lemma partial_rescaleField1D (lam₀ v : ℝ) (u : ℝ → ℝ → ℝ) (xStar tStar : ℝ) :
    partialT1D (rescaleField1D lam₀ v u) xStar tStar =
        (1 / lam₀) * partialT1D u ((v / lam₀) * xStar) ((1 / lam₀) * tStar) ∧
      partialX1D (rescaleField1D lam₀ v u) xStar tStar =
        (v / lam₀) * partialX1D u ((v / lam₀) * xStar) ((1 / lam₀) * tStar) ∧
      partialXX1D (rescaleField1D lam₀ v u) xStar tStar =
        (v / lam₀) ^ 2 * partialXX1D u ((v / lam₀) * xStar) ((1 / lam₀) * tStar) := by
  have hX : ∀ y, partialX1D (rescaleField1D lam₀ v u) y tStar =
      (v / lam₀) * partialX1D u ((v / lam₀) * y) ((1 / lam₀) * tStar) := fun y ↦ by
    simp only [partialX1D_apply, rescaleField1D_apply]
    exact deriv_comp_const_mul_real (fun z ↦ u z ((1 / lam₀) * tStar)) (v / lam₀) y
  refine ⟨by simp only [partialT1D_apply, rescaleField1D_apply]; exact
    deriv_comp_const_mul_real (fun s ↦ u ((v / lam₀) * xStar) s) (1 / lam₀) tStar, hX xStar, ?_⟩
  have hxx : deriv (fun z ↦ partialX1D u z ((1 / lam₀) * tStar)) ((v / lam₀) * xStar) =
      partialXX1D u ((v / lam₀) * xStar) ((1 / lam₀) * tStar) := by rw [partialXX1D_def]
  rw [partialXX1D_def]; dsimp only
  rw [show (fun y ↦ partialX1D (rescaleField1D lam₀ v u) y tStar) =
    fun y ↦ (v / lam₀) * partialX1D u ((v / lam₀) * y) ((1 / lam₀) * tStar) from funext hX,
    deriv_const_mul_field,
    deriv_comp_const_mul_real (fun z ↦ partialX1D u z ((1 / lam₀) * tStar)) (v / lam₀) xStar, hxx]
  ring

private lemma tumbleResponse_mul_pos {a : ℝ} (ha : 0 < a) (δ s : ℝ) :
    tumbleResponse (a * δ) (a * s) = tumbleResponse δ s := by
  simp only [tumbleResponse_apply]
  rw [show (a * s) ^ 2 + (a * δ) ^ 2 = a ^ 2 * (s ^ 2 + δ ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le, mul_div_mul_left _ _ ha.ne']

private lemma contDiff_uncurry_rescaleField1D_iff {lam₀ v : ℝ} (hlam : 0 < lam₀) (hv : 0 < v)
    {n : WithTop ℕ∞} (u : ℝ → ℝ → ℝ) :
    ContDiff ℝ n (Function.uncurry (rescaleField1D lam₀ v u)) ↔
      ContDiff ℝ n (Function.uncurry u) := by
  refine ⟨fun h ↦ ?_, fun h ↦
    h.comp ((contDiff_const.mul contDiff_fst).prodMk (contDiff_const.mul contDiff_snd))⟩
  rw [show Function.uncurry u = (Function.uncurry (rescaleField1D lam₀ v u)) ∘
      fun p : ℝ × ℝ ↦ ((lam₀ / v) * p.1, lam₀ * p.2) by
    ext ⟨x, t⟩; simp only [Function.comp_apply, Function.uncurry_apply_pair, rescaleField1D_apply]
    rw [show v / lam₀ * (lam₀ / v * x) = x by field_simp [hlam.ne', hv.ne'],
      show 1 / lam₀ * (lam₀ * t) = t by field_simp [hlam.ne']]]
  exact h.comp ((contDiff_const.mul contDiff_fst).prodMk (contDiff_const.mul contDiff_snd))

/-- Equivalence between solving the dimensional 1D system `IsSol1DDim` and solving the
non-dimensional 1D system `IsSol1D` in rescaled coordinates for $\lambda_0 > 0$ and $v > 0$. -/
theorem isSol1DDim_iff_isSol1D {κ β v lam₀ δ : ℝ} (hlam : 0 < lam₀) (hv : 0 < v)
    (f : ℝ → ℝ) (c ψPos ψNeg : ℝ → ℝ → ℝ) :
    IsSol1DDim κ β v lam₀ δ f c ψPos ψNeg ↔
      IsSol1D (nondimDiffusion κ lam₀ v) (nondimDecay β lam₀) ((v / lam₀) * δ)
        (fun u ↦ f u / lam₀)
        (rescaleField1D lam₀ v c) (rescaleField1D lam₀ v ψPos) (rescaleField1D lam₀ v ψNeg) := by
  rw [isSol1DDim_iff, isSol1D_iff, contDiff_uncurry_rescaleField1D_iff hlam hv c,
    contDiff_uncurry_rescaleField1D_iff hlam hv ψPos,
    contDiff_uncurry_rescaleField1D_iff hlam hv ψNeg]
  have ha : 0 < v / lam₀ := div_pos hv hlam
  have hlam_ne : lam₀ ≠ 0 := hlam.ne'; have hv_ne : v ≠ 0 := hv.ne'
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hbij : ∀ P : ℝ → ℝ → Prop,
      (∀ x t, P x t) ↔ ∀ xStar tStar, P ((v / lam₀) * xStar) ((1 / lam₀) * tStar) := fun P ↦
    ⟨fun h xStar tStar ↦ h _ _, fun h x t ↦ by
      have hx : v / lam₀ * (lam₀ / v * x) = x := by field_simp [hlam_ne, hv_ne]
      have ht : 1 / lam₀ * (lam₀ * t) = t := by field_simp [hlam_ne]
      exact hx ▸ ht ▸ h ((lam₀ / v) * x) (lam₀ * t)⟩
  refine and_congr ((hbij _).trans (forall₂_congr fun xS tS ↦ ?_))
    (and_congr ((hbij _).trans (forall₂_congr fun xS tS ↦ ?_))
      ((hbij _).trans (forall₂_congr fun xS tS ↦ ?_)))
  · obtain ⟨hTc, _, hXXc⟩ := partial_rescaleField1D lam₀ v c xS tS
    rw [hTc, hXXc, nondimDiffusion_apply, nondimDecay_apply, rescaleField1D_apply,
      rescaleField1D_apply, rescaleField1D_apply]
    set x := (v / lam₀) * xS; set t := (1 / lam₀) * tS
    exact ⟨fun h ↦ by rw [h]; field_simp [hlam_ne, hv_ne],
      fun h ↦ by field_simp [hlam_ne, hv_ne] at h; linarith⟩
  · obtain ⟨hTp, hXp, _⟩ := partial_rescaleField1D lam₀ v ψPos xS tS
    obtain ⟨_, hXc, _⟩ := partial_rescaleField1D lam₀ v c xS tS
    rw [hTp, hXp, hXc, tumbleResponse_mul_pos ha, rescaleField1D_apply, rescaleField1D_apply]
    set x := (v / lam₀) * xS; set t := (1 / lam₀) * tS
    exact ⟨fun h ↦ by rw [h]; field_simp [hlam_ne],
      fun h ↦ by field_simp [hlam_ne] at h; linarith⟩
  · obtain ⟨hTn, hXn, _⟩ := partial_rescaleField1D lam₀ v ψNeg xS tS
    obtain ⟨_, hXc, _⟩ := partial_rescaleField1D lam₀ v c xS tS
    rw [hTn, hXn, hXc, tumbleResponse_mul_pos ha, rescaleField1D_apply, rescaleField1D_apply]
    set x := (v / lam₀) * xS; set t := (1 / lam₀) * tS
    exact ⟨fun h ↦ by rw [h]; field_simp [hlam_ne],
      fun h ↦ by field_simp [hlam_ne] at h; linarith⟩

/-! ### Kac–Goldstein / Telegrapher Reduction and 1D Mass Conservation -/

/-- Total 1D plankton density $\rho(x, t) = \psi^+(x, t) + \psi^-(x, t)$. -/
noncomputable def totalDensity1D (ψPos ψNeg : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := ψPos x t + ψNeg x t
theorem totalDensity1D_def (ψPos ψNeg : ℝ → ℝ → ℝ) :
    totalDensity1D ψPos ψNeg = fun x t ↦ ψPos x t + ψNeg x t := by rfl
@[simp] theorem totalDensity1D_apply (ψPos ψNeg : ℝ → ℝ → ℝ) (x t : ℝ) :
    totalDensity1D ψPos ψNeg x t = ψPos x t + ψNeg x t := by rfl

/-- Net rightward 1D plankton flux $J(x, t) = \psi^+(x, t) - \psi^-(x, t)$. -/
noncomputable def planktonFlux1D (ψPos ψNeg : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := ψPos x t - ψNeg x t
theorem planktonFlux1D_def (ψPos ψNeg : ℝ → ℝ → ℝ) :
    planktonFlux1D ψPos ψNeg = fun x t ↦ ψPos x t - ψNeg x t := by rfl
@[simp] theorem planktonFlux1D_apply (ψPos ψNeg : ℝ → ℝ → ℝ) (x t : ℝ) :
    planktonFlux1D ψPos ψNeg x t = ψPos x t - ψNeg x t := by rfl

private lemma hasDerivAt_partialX1D_of_contDiff {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (x t : ℝ) :
    HasDerivAt (fun y ↦ u y t) (fderiv ℝ (Function.uncurry u) (x, t) (1, 0)) x := by
  have hd := ((hu.contDiffAt.differentiableAt one_ne_zero).hasFDerivAt.comp x
    ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x))).hasDerivAt
  have hval : ((fderiv ℝ (Function.uncurry u) (x, t)).comp
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ))) 1 =
      fderiv ℝ (Function.uncurry u) (x, t) (1, 0) := by simp
  exact hval ▸ hd

private lemma hasDerivAt_partialT1D_of_contDiff {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (x t : ℝ) :
    HasDerivAt (fun s ↦ u x s) (fderiv ℝ (Function.uncurry u) (x, t) (0, 1)) t := by
  have hd := ((hu.contDiffAt.differentiableAt one_ne_zero).hasFDerivAt.comp t
    ((hasFDerivAt_const x t).prodMk (hasFDerivAt_id t))).hasDerivAt
  have hval : ((fderiv ℝ (Function.uncurry u) (x, t)).comp
      ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ))) 1 =
      fderiv ℝ (Function.uncurry u) (x, t) (0, 1) := by simp
  exact hval ▸ hd

private lemma partialX1D_eq_fderiv {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 1 (Function.uncurry u))
    (x t : ℝ) : partialX1D u x t = fderiv ℝ (Function.uncurry u) (x, t) (1, 0) := by
  rw [partialX1D_apply]; exact (hasDerivAt_partialX1D_of_contDiff hu x t).deriv

private lemma partialT1D_eq_fderiv {u : ℝ → ℝ → ℝ} (hu : ContDiff ℝ 1 (Function.uncurry u))
    (x t : ℝ) : partialT1D u x t = fderiv ℝ (Function.uncurry u) (x, t) (0, 1) := by
  rw [partialT1D_apply]; exact (hasDerivAt_partialT1D_of_contDiff hu x t).deriv

private lemma partial_density_flux_of_contDiff {ψPos ψNeg : ℝ → ℝ → ℝ}
    (hPos : ContDiff ℝ 1 (Function.uncurry ψPos)) (hNeg : ContDiff ℝ 1 (Function.uncurry ψNeg))
    (x t : ℝ) :
    (partialT1D (totalDensity1D ψPos ψNeg) x t = partialT1D ψPos x t + partialT1D ψNeg x t ∧
      partialX1D (planktonFlux1D ψPos ψNeg) x t = partialX1D ψPos x t - partialX1D ψNeg x t) ∧
    (partialT1D (planktonFlux1D ψPos ψNeg) x t = partialT1D ψPos x t - partialT1D ψNeg x t ∧
      partialX1D (totalDensity1D ψPos ψNeg) x t = partialX1D ψPos x t + partialX1D ψNeg x t) := by
  have hTp := hasDerivAt_partialT1D_of_contDiff hPos x t
  have hTn := hasDerivAt_partialT1D_of_contDiff hNeg x t
  have hXp := hasDerivAt_partialX1D_of_contDiff hPos x t
  have hXn := hasDerivAt_partialX1D_of_contDiff hNeg x t
  have h1 : HasDerivAt (fun s ↦ totalDensity1D ψPos ψNeg x s) _ t := hTp.add hTn
  have h2 : HasDerivAt (fun y ↦ planktonFlux1D ψPos ψNeg y t) _ x := hXp.sub hXn
  have h3 : HasDerivAt (fun s ↦ planktonFlux1D ψPos ψNeg x s) _ t := hTp.sub hTn
  have h4 : HasDerivAt (fun y ↦ totalDensity1D ψPos ψNeg y t) _ x := hXp.add hXn
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [partialT1D_apply, h1.deriv, ← partialT1D_eq_fderiv hPos, ← partialT1D_eq_fderiv hNeg]
  · rw [partialX1D_apply, h2.deriv, ← partialX1D_eq_fderiv hPos, ← partialX1D_eq_fderiv hNeg]
  · rw [partialT1D_apply, h3.deriv, ← partialT1D_eq_fderiv hPos, ← partialT1D_eq_fderiv hNeg]
  · rw [partialX1D_apply, h4.deriv, ← partialX1D_eq_fderiv hPos, ← partialX1D_eq_fderiv hNeg]

private lemma differentiableAt_partialX1D_of_contDiff2 {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (x t : ℝ) :
    DifferentiableAt ℝ (fun y ↦ partialX1D u y t) x := by
  have hu1 : ContDiff ℝ 1 (Function.uncurry u) := hu.of_le (by norm_num)
  have hd : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry u)) (x, t) :=
    (hu.fderiv_right (le_rfl : (1 : ℕ∞ω) + 1 ≤ 2)).contDiffAt.differentiableAt one_ne_zero
  let ev10 : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))
  rw [show (fun y ↦ partialX1D u y t) = ev10 ∘ fun y ↦ fderiv ℝ (Function.uncurry u) (y, t)
    from funext fun y ↦ partialX1D_eq_fderiv hu1 y t]
  exact ev10.differentiableAt.comp x
    (hd.comp x (differentiableAt_id.prodMk (differentiableAt_const t)))

private lemma partialT1D_partialX1D_comm {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (x t : ℝ) :
    partialT1D (partialX1D u) x t = partialX1D (partialT1D u) x t := by
  have hu1 : ContDiff ℝ 1 (Function.uncurry u) := hu.of_le (by norm_num)
  have hd : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry u)) (x, t) :=
    (hu.fderiv_right (le_rfl : (1 : ℕ∞ω) + 1 ≤ 2)).contDiffAt.differentiableAt one_ne_zero
  let ev10 : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))
  let ev01 : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))
  have h1 : HasDerivAt (fun s ↦ partialX1D u x s)
      (fderiv ℝ (fderiv ℝ (Function.uncurry u)) (x, t) (0, 1) (1, 0)) t := by
    rw [show (fun s ↦ partialX1D u x s) = ev10 ∘ fun s ↦ fderiv ℝ (Function.uncurry u) (x, s)
      from funext fun s ↦ partialX1D_eq_fderiv hu1 x s]
    have hd1 := (ev10.hasFDerivAt.comp t
      (hd.hasFDerivAt.comp t ((hasFDerivAt_const x t).prodMk (hasFDerivAt_id t)))).hasDerivAt
    have hv1 : (ev10.comp ((fderiv ℝ (fderiv ℝ (Function.uncurry u)) (x, t)).comp
        ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)))) 1 =
        fderiv ℝ (fderiv ℝ (Function.uncurry u)) (x, t) (0, 1) (1, 0) := by simp [ev10]
    exact hv1 ▸ hd1
  have h2 : HasDerivAt (fun y ↦ partialT1D u y t)
      (fderiv ℝ (fderiv ℝ (Function.uncurry u)) (x, t) (1, 0) (0, 1)) x := by
    rw [show (fun y ↦ partialT1D u y t) = ev01 ∘ fun y ↦ fderiv ℝ (Function.uncurry u) (y, t)
      from funext fun y ↦ partialT1D_eq_fderiv hu1 y t]
    have hd2 := (ev01.hasFDerivAt.comp x
      (hd.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)))).hasDerivAt
    have hv2 : (ev01.comp ((fderiv ℝ (fderiv ℝ (Function.uncurry u)) (x, t)).comp
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)))) 1 =
        fderiv ℝ (fderiv ℝ (Function.uncurry u)) (x, t) (1, 0) (0, 1) := by simp [ev01]
    exact hv2 ▸ hd2
  rw [partialT1D_apply, h1.deriv, partialX1D_apply, h2.deriv]
  exact (hu.contDiffAt.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)

/-- One-dimensional plankton continuity equation $\rho_t + J_x = 0$ for solutions of `IsSol1D`. -/
theorem continuity_eq_of_isSol1D {d₁ d₂ δ : ℝ} {f : ℝ → ℝ} {c ψPos ψNeg : ℝ → ℝ → ℝ}
    (hSol : IsSol1D d₁ d₂ δ f c ψPos ψNeg) (x t : ℝ) :
    partialT1D (totalDensity1D ψPos ψNeg) x t +
      partialX1D (planktonFlux1D ψPos ψNeg) x t = 0 := by
  obtain ⟨_, hPos, hNeg, _, heqPos, heqNeg⟩ := isSol1D_iff.mp hSol
  obtain ⟨⟨hT, hX⟩, _⟩ := partial_density_flux_of_contDiff hPos hNeg x t
  rw [hT, hX, heqPos x t, heqNeg x t]; ring

/-- Damped flux balance for solutions of `IsSol1D`. -/
theorem flux_balance_of_isSol1D {d₁ d₂ δ : ℝ} {f : ℝ → ℝ} {c ψPos ψNeg : ℝ → ℝ → ℝ}
    (hSol : IsSol1D d₁ d₂ δ f c ψPos ψNeg) (x t : ℝ) :
    partialT1D (planktonFlux1D ψPos ψNeg) x t + planktonFlux1D ψPos ψNeg x t =
      -partialX1D (totalDensity1D ψPos ψNeg) x t +
        tumbleResponse δ (partialX1D c x t) * totalDensity1D ψPos ψNeg x t := by
  obtain ⟨_, hPos, hNeg, _, heqPos, heqNeg⟩ := isSol1D_iff.mp hSol
  obtain ⟨_, ⟨hT, hX⟩⟩ := partial_density_flux_of_contDiff hPos hNeg x t
  rw [hT, hX, planktonFlux1D_apply, totalDensity1D_apply, heqPos x t, heqNeg x t]; ring

/-- Reduction of `IsSol1D` to `IsCoupledSol1D` for $C^2$ component densities and
$\delta \neq 0$. -/
theorem isCoupledSol1D_totalDensity1D {d₁ d₂ δ : ℝ} {f : ℝ → ℝ} {c ψPos ψNeg : ℝ → ℝ → ℝ}
    (hSol : IsSol1D d₁ d₂ δ f c ψPos ψNeg) (hψPos2 : ContDiff ℝ 2 (Function.uncurry ψPos))
    (hψNeg2 : ContDiff ℝ 2 (Function.uncurry ψNeg)) (hδ : δ ≠ 0) :
    IsCoupledSol1D d₁ d₂ δ f c (totalDensity1D ψPos ψNeg) := by
  obtain ⟨hc2, _, _, heqc, _, _⟩ := isSol1D_iff.mp hSol
  let ρ := totalDensity1D ψPos ψNeg; let J := planktonFlux1D ψPos ψNeg
  have hρ2 : ContDiff ℝ 2 (Function.uncurry ρ) := hψPos2.add hψNeg2
  have hJ2 : ContDiff ℝ 2 (Function.uncurry J) := hψPos2.sub hψNeg2
  have hρ1 : ContDiff ℝ 1 (Function.uncurry ρ) := hρ2.of_le (by norm_num)
  have hJ1 : ContDiff ℝ 1 (Function.uncurry J) := hJ2.of_le (by norm_num)
  rw [isCoupledSol1D_iff]; refine ⟨hc2, hρ2, fun x t ↦ heqc x t, fun x t ↦ ?_⟩
  have hcont_t : (fun s ↦ partialT1D ρ x s) = -(fun s ↦ partialX1D J x s) := by
    ext s; simp only [Pi.neg_apply]; linarith [continuity_eq_of_isSol1D hSol x s]
  have hTT : partialTT1D ρ x t = -partialX1D (partialT1D J) x t := by
    rw [partialTT1D_def]; dsimp only
    rw [hcont_t, deriv.neg, ← partialT1D_apply, partialT1D_partialX1D_comm hJ2 x t]
  have hdJ : HasDerivAt (fun y ↦ J y t) (partialX1D J x t) x := by
    rw [partialX1D_eq_fderiv hJ1 x t]; exact hasDerivAt_partialX1D_of_contDiff hJ1 x t
  have hdρx : HasDerivAt (fun y ↦ partialX1D ρ y t) (partialXX1D ρ x t) x := by
    rw [partialXX1D_def]; exact (differentiableAt_partialX1D_of_contDiff2 hρ2 x t).hasDerivAt
  have hdRρ := ((((hasDerivAt_tumbleResponse hδ (partialX1D c x t)).differentiableAt).comp x
    (differentiableAt_partialX1D_of_contDiff2 hc2 x t)).mul
    (hasDerivAt_partialX1D_of_contDiff hρ1 x t).differentiableAt).hasDerivAt
  have hcomb : HasDerivAt (fun y ↦ partialT1D J y t) (-partialX1D J x t - partialXX1D ρ x t +
      deriv (fun y ↦ tumbleResponse δ (partialX1D c y t) * ρ y t) x) x := by
    refine ((hdJ.neg.sub hdρx).add hdRρ).congr_of_eventuallyEq (EventuallyEq.of_eq ?_)
    ext y; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.mul_apply, Function.comp_apply]
    linarith [flux_balance_of_isSol1D hSol y t]
  rw [hTT, partialX1D_apply, hcomb.deriv]; linarith [continuity_eq_of_isSol1D hSol x t]

/-- Zero time derivative of $\int_0^\ell \rho(x, t)\,dx$ under periodic endpoint conditions. -/
theorem hasDerivAt_spatialIntegral1D_totalDensity1D {d₁ d₂ δ ℓ : ℝ} {f : ℝ → ℝ}
    {c ψPos ψNeg : ℝ → ℝ → ℝ} (hSol : IsSol1D d₁ d₂ δ f c ψPos ψNeg)
    (hbcPos : ∀ t, ψPos 0 t = ψPos ℓ t) (hbcNeg : ∀ t, ψNeg 0 t = ψNeg ℓ t) (t : ℝ) :
    HasDerivAt (spatialIntegral1D ℓ (totalDensity1D ψPos ψNeg)) 0 t := by
  obtain ⟨_, hψPos, hψNeg, _, _, _⟩ := isSol1D_iff.mp hSol
  let ρ := totalDensity1D ψPos ψNeg; let J := planktonFlux1D ψPos ψNeg
  have hρ1 : ContDiff ℝ 1 (Function.uncurry ρ) := hψPos.add hψNeg
  have hJ1 : ContDiff ℝ 1 (Function.uncurry J) := hψPos.sub hψNeg
  have hswap : ContDiffOn ℝ 1 (Function.uncurry fun s x ↦ ρ x s) (Set.univ ×ˢ Set.uIcc 0 ℓ) :=
    (hρ1.comp (contDiff_snd.prodMk contDiff_fst)).contDiffOn
  have hFD := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := MeasureTheory.volume)
    (x₀ := t) Filter.univ_mem hswap
  rw [spatialIntegral1D_def]; convert hFD.hasDerivAt using 1
  let ev1 : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ 1
  let inr01 := (0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)
  let postInr : ((ℝ × ℝ) →L[ℝ] ℝ) →L[ℝ] (ℝ →L[ℝ] ℝ) :=
    (ContinuousLinearMap.apply ℝ (ℝ →L[ℝ] ℝ) inr01).comp
      (ContinuousLinearMap.compL ℝ ℝ (ℝ × ℝ) ℝ)
  have hfderiv_eq : ∀ x, fderiv ℝ (fun s ↦ ρ x s) t =
      postInr (fderiv ℝ (Function.uncurry ρ) (x, t)) := fun x ↦
    ((hρ1.contDiffAt.differentiableAt one_ne_zero).hasFDerivAt.comp t
      ((hasFDerivAt_const x t).prodMk (hasFDerivAt_id t))).fderiv
  have hfderiv_cont : Continuous (fun x : ℝ ↦ fderiv ℝ (fun s ↦ ρ x s) t) := by
    rw [funext hfderiv_eq]
    exact postInr.continuous.comp
      ((hρ1.continuous_fderiv one_ne_zero).comp (continuous_id.prodMk continuous_const))
  have hcomm := ev1.intervalIntegral_comp_comm
    (hfderiv_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 ℓ)
  change 0 = ev1 (∫ x in (0 : ℝ)..ℓ, fderiv ℝ (fun s ↦ ρ x s) t)
  rw [← hcomm, show (fun x ↦ ev1 (fderiv ℝ (fun s ↦ ρ x s) t)) =
    fun x ↦ -deriv (fun y ↦ J y t) x by
      ext x; have hc := continuity_eq_of_isSol1D hSol x t
      have hev : ev1 (fderiv ℝ (fun s ↦ ρ x s) t) = partialT1D ρ x t := by
        rw [hfderiv_eq x, partialT1D_eq_fderiv hρ1 x t]; rfl
      rw [hev]; rw [partialX1D_apply] at hc; linarith]
  have hJx_cont : Continuous (fun x : ℝ ↦ deriv (fun y ↦ J y t) x) := by
    rw [show (fun x : ℝ ↦ deriv (fun y ↦ J y t) x) =
      fun x : ℝ ↦ fderiv ℝ (Function.uncurry J) (x, t) (1, 0) by
        ext x; rw [← partialX1D_apply]; exact partialX1D_eq_fderiv hJ1 x t]
    exact ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous).comp
      ((hJ1.continuous_fderiv one_ne_zero).comp (continuous_id.prodMk continuous_const))
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_deriv_eq_sub
    (fun x _ ↦ (hasDerivAt_partialX1D_of_contDiff hJ1 x t).differentiableAt)
    (hJx_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 ℓ)]
  simp only [J, planktonFlux1D_apply, hbcPos t, hbcNeg t]; ring

/-- Conservation of total 1D plankton mass across all times under periodic endpoint conditions. -/
theorem spatialIntegral1D_totalDensity1D_eq {d₁ d₂ δ ℓ : ℝ} {f : ℝ → ℝ}
    {c ψPos ψNeg : ℝ → ℝ → ℝ} (hSol : IsSol1D d₁ d₂ δ f c ψPos ψNeg)
    (hbcPos : ∀ t, ψPos 0 t = ψPos ℓ t) (hbcNeg : ∀ t, ψNeg 0 t = ψNeg ℓ t) (t : ℝ) :
    spatialIntegral1D ℓ (totalDensity1D ψPos ψNeg) t =
      spatialIntegral1D ℓ (totalDensity1D ψPos ψNeg) 0 := by
  have hd := hasDerivAt_spatialIntegral1D_totalDensity1D hSol hbcPos hbcNeg
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0

/-! ### Constant Steady States and First-Order Perturbation Linearization in 1D -/

/-- Constant fields $(\overline{c}, \overline{\psi}^+, \overline{\psi}^-)$ solve `IsSol1D` iff
$\overline{\psi}^+ = \overline{\psi}^-$ and `IsConstSteadyState1D d₂ f cBar ψPosBar`. -/
theorem isSol1D_const_iff (d₁ d₂ δ : ℝ) (f : ℝ → ℝ) (cBar ψPosBar ψNegBar : ℝ) :
    IsSol1D d₁ d₂ δ f (fun _ _ ↦ cBar) (fun _ _ ↦ ψPosBar) (fun _ _ ↦ ψNegBar) ↔
      ψPosBar = ψNegBar ∧ IsConstSteadyState1D d₂ f cBar ψPosBar := by
  rw [isSol1D_iff, isConstSteadyState1D_iff]
  have hcd2 : ContDiff ℝ 2 (Function.uncurry fun _ _ : ℝ ↦ cBar) := contDiff_const
  have hcd1p : ContDiff ℝ 1 (Function.uncurry fun _ _ : ℝ ↦ ψPosBar) := contDiff_const
  have hcd1n : ContDiff ℝ 1 (Function.uncurry fun _ _ : ℝ ↦ ψNegBar) := contDiff_const
  simp only [hcd2, hcd1p, hcd1n, true_and, partialT1D_apply, partialX1D_apply,
    partialXX1D_apply, deriv_const, tumbleResponse_zero]
  refine ⟨fun ⟨hc, hpos, _⟩ ↦ ?_, fun ⟨heq, hss⟩ ↦ ?_⟩
  · have heq : ψPosBar = ψNegBar := by linarith [hpos 0 0]
    exact ⟨heq, by subst heq; linarith [hc 0 0]⟩
  · subst heq; exact ⟨fun _ _ ↦ by linarith, fun _ _ ↦ by ring, fun _ _ ↦ by ring⟩

/-- Linear perturbation ansatz $u_\varepsilon(x, t) = \overline{u} + \varepsilon v(x, t)$. -/
noncomputable def perturbField1D (uBar ε : ℝ) (v : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := uBar + ε * v x t
theorem perturbField1D_def (uBar ε : ℝ) (v : ℝ → ℝ → ℝ) :
    perturbField1D uBar ε v = fun x t ↦ uBar + ε * v x t := by rfl
@[simp] theorem perturbField1D_apply (uBar ε : ℝ) (v : ℝ → ℝ → ℝ) (x t : ℝ) :
    perturbField1D uBar ε v x t = uBar + ε * v x t := by rfl

/-- Pointwise residual of the 1D non-dimensional chemical reaction-diffusion equation. -/
noncomputable def chemResidual1D (d₁ d₂ : ℝ) (f : ℝ → ℝ) (c ψPos ψNeg : ℝ → ℝ → ℝ) (x t : ℝ) :
    ℝ :=
  partialT1D c x t - (d₁ * partialXX1D c x t - d₂ * c x t + f (c x t) * (ψPos x t + ψNeg x t))
@[simp] theorem chemResidual1D_apply (d₁ d₂ : ℝ) (f : ℝ → ℝ) (c ψPos ψNeg : ℝ → ℝ → ℝ)
    (x t : ℝ) : chemResidual1D d₁ d₂ f c ψPos ψNeg x t = partialT1D c x t -
      (d₁ * partialXX1D c x t - d₂ * c x t + f (c x t) * (ψPos x t + ψNeg x t)) := by rfl

/-- Pointwise residual of the rightward-moving 1D non-dimensional plankton PDE. -/
noncomputable def plusResidual1D (δ : ℝ) (c ψPos ψNeg : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  partialT1D ψPos x t - (-partialX1D ψPos x t -
    (1 / 2 : ℝ) * (1 - tumbleResponse δ (partialX1D c x t)) * ψPos x t +
    (1 / 2 : ℝ) * (1 + tumbleResponse δ (partialX1D c x t)) * ψNeg x t)
@[simp] theorem plusResidual1D_apply (δ : ℝ) (c ψPos ψNeg : ℝ → ℝ → ℝ) (x t : ℝ) :
    plusResidual1D δ c ψPos ψNeg x t = partialT1D ψPos x t - (-partialX1D ψPos x t -
      (1 / 2 : ℝ) * (1 - tumbleResponse δ (partialX1D c x t)) * ψPos x t +
      (1 / 2 : ℝ) * (1 + tumbleResponse δ (partialX1D c x t)) * ψNeg x t) := by rfl

/-- Pointwise residual of the leftward-moving 1D non-dimensional plankton PDE. -/
noncomputable def minusResidual1D (δ : ℝ) (c ψPos ψNeg : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  partialT1D ψNeg x t - (partialX1D ψNeg x t +
    (1 / 2 : ℝ) * (1 - tumbleResponse δ (partialX1D c x t)) * ψPos x t -
    (1 / 2 : ℝ) * (1 + tumbleResponse δ (partialX1D c x t)) * ψNeg x t)
@[simp] theorem minusResidual1D_apply (δ : ℝ) (c ψPos ψNeg : ℝ → ℝ → ℝ) (x t : ℝ) :
    minusResidual1D δ c ψPos ψNeg x t = partialT1D ψNeg x t - (partialX1D ψNeg x t +
      (1 / 2 : ℝ) * (1 - tumbleResponse δ (partialX1D c x t)) * ψPos x t -
      (1 / 2 : ℝ) * (1 + tumbleResponse δ (partialX1D c x t)) * ψNeg x t) := by rfl

private lemma partial_perturbField1D (uBar ε : ℝ) (v : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialT1D (perturbField1D uBar ε v) x t = ε * partialT1D v x t ∧
      partialX1D (perturbField1D uBar ε v) x t = ε * partialX1D v x t ∧
      partialXX1D (perturbField1D uBar ε v) x t = ε * partialXX1D v x t := by
  have hX : ∀ y, partialX1D (perturbField1D uBar ε v) y t = ε * partialX1D v y t := fun y ↦ by
    simp only [partialX1D_apply, perturbField1D_apply, deriv_const_add, deriv_const_mul_field]
  refine ⟨by simp only [partialT1D_apply, perturbField1D_apply, deriv_const_add,
    deriv_const_mul_field], hX x, ?_⟩
  have hxx : deriv (fun y ↦ partialX1D v y t) x = partialXX1D v x t := by rw [partialXX1D_def]
  rw [partialXX1D_def]; dsimp only
  rw [show (fun y ↦ partialX1D (perturbField1D uBar ε v) y t) =
    fun y ↦ ε * partialX1D v y t from funext hX, deriv_const_mul_field, hxx]

/-- Exact $\varepsilon$-derivative at $\varepsilon = 0$ of the perturbed 1D chemical residual. -/
theorem hasDerivAt_chemResidual1D_perturb (d₁ d₂ : ℝ) {f : ℝ → ℝ} {cBar : ℝ}
    (hf : DifferentiableAt ℝ f cBar) (ψBar : ℝ) (b aPos aNeg : ℝ → ℝ → ℝ) (x t : ℝ) :
    HasDerivAt (fun ε ↦ chemResidual1D d₁ d₂ f (perturbField1D cBar ε b)
        (perturbField1D ψBar ε aPos) (perturbField1D ψBar ε aNeg) x t)
      (partialT1D b x t - (d₁ * partialXX1D b x t +
        linearizedChemRate (2 * ψBar) d₂ f cBar * b x t + f cBar * (aPos x t + aNeg x t))) 0 := by
  have hfn : (fun ε ↦ chemResidual1D d₁ d₂ f (perturbField1D cBar ε b)
        (perturbField1D ψBar ε aPos) (perturbField1D ψBar ε aNeg) x t) =
      fun ε ↦ ε * partialT1D b x t - (d₁ * (ε * partialXX1D b x t) - d₂ * (cBar + ε * b x t) +
        f (cBar + ε * b x t) * ((ψBar + ε * aPos x t) + (ψBar + ε * aNeg x t))) := by
    ext ε; obtain ⟨hT, _, hXX⟩ := partial_perturbField1D cBar ε b x t
    simp only [chemResidual1D_apply, hT, hXX, perturbField1D_apply]
  rw [hfn, linearizedChemRate_apply]
  have hlin_b : HasDerivAt (fun ε : ℝ ↦ cBar + ε * b x t) (b x t) 0 :=
    (hasDerivAt_mul_const (b x t)).const_add cBar
  have hf_comp : HasDerivAt (fun ε : ℝ ↦ f (cBar + ε * b x t)) (deriv f cBar * b x t) 0 :=
    HasDerivAt.comp_of_eq 0 hf.hasDerivAt hlin_b (by ring)
  have hψ_sum : HasDerivAt (fun ε : ℝ ↦ (ψBar + ε * aPos x t) + (ψBar + ε * aNeg x t))
      (aPos x t + aNeg x t) 0 :=
    ((hasDerivAt_mul_const (aPos x t)).const_add ψBar).add
      ((hasDerivAt_mul_const (aNeg x t)).const_add ψBar)
  convert (hasDerivAt_mul_const (partialT1D b x t)).sub
    ((((hasDerivAt_mul_const (partialXX1D b x t)).const_mul d₁).sub
      (hlin_b.const_mul d₂)).add (hf_comp.mul hψ_sum)) using 1
  simp only [zero_mul, add_zero]; ring

private lemma hasDerivAt_tumble_pair {δ : ℝ} (hδ : 0 < δ) (s ψBar aPos aNeg : ℝ) :
    HasDerivAt (fun ε ↦ -(1 / 2 : ℝ) * (1 - tumbleResponse δ (ε * s)) * (ψBar + ε * aPos) +
        (1 / 2 : ℝ) * (1 + tumbleResponse δ (ε * s)) * (ψBar + ε * aNeg))
      ((1 / 2 : ℝ) * (aNeg - aPos) + ψBar * s / δ) 0 := by
  have hR : HasDerivAt (fun ε : ℝ ↦ tumbleResponse δ (ε * s)) ((1 / δ) * s) 0 :=
    HasDerivAt.comp_of_eq 0 (hasDerivAt_tumbleResponse_zero hδ) (hasDerivAt_mul_const s) (by simp)
  convert (((hR.const_sub 1).const_mul (-(1 / 2 : ℝ))).mul
      ((hasDerivAt_mul_const aPos).const_add ψBar)).add
    (((hR.const_add 1).const_mul (1 / 2 : ℝ)).mul
      ((hasDerivAt_mul_const aNeg).const_add ψBar)) using 1
  simp only [zero_mul, tumbleResponse_zero]; ring

/-- Exact $\varepsilon$-derivative at $\varepsilon = 0$ of the perturbed rightward plankton
residual for $\delta > 0$. -/
theorem hasDerivAt_plusResidual1D_perturb {δ : ℝ} (hδ : 0 < δ) (cBar ψBar : ℝ)
    (b aPos aNeg : ℝ → ℝ → ℝ) (x t : ℝ) :
    HasDerivAt (fun ε ↦ plusResidual1D δ (perturbField1D cBar ε b)
        (perturbField1D ψBar ε aPos) (perturbField1D ψBar ε aNeg) x t)
      (partialT1D aPos x t - (-partialX1D aPos x t + (1 / 2 : ℝ) * (aNeg x t - aPos x t) +
        ψBar * partialX1D b x t / δ)) 0 := by
  have hfn : (fun ε ↦ plusResidual1D δ (perturbField1D cBar ε b)
        (perturbField1D ψBar ε aPos) (perturbField1D ψBar ε aNeg) x t) =
      fun ε ↦ ε * partialT1D aPos x t - (-(ε * partialX1D aPos x t) +
        (-(1 / 2 : ℝ) * (1 - tumbleResponse δ (ε * partialX1D b x t)) * (ψBar + ε * aPos x t) +
          (1 / 2 : ℝ) * (1 + tumbleResponse δ (ε * partialX1D b x t)) *
            (ψBar + ε * aNeg x t))) := by
    ext ε; obtain ⟨hTp, hXp, _⟩ := partial_perturbField1D ψBar ε aPos x t
    obtain ⟨_, hXb, _⟩ := partial_perturbField1D cBar ε b x t
    simp only [plusResidual1D_apply, hTp, hXp, hXb, perturbField1D_apply]; ring
  rw [hfn]
  convert (hasDerivAt_mul_const (partialT1D aPos x t)).sub
    (((hasDerivAt_mul_const (partialX1D aPos x t)).neg).add
      (hasDerivAt_tumble_pair hδ (partialX1D b x t) ψBar (aPos x t) (aNeg x t))) using 1
  ring

/-- Exact $\varepsilon$-derivative at $\varepsilon = 0$ of the perturbed leftward plankton
residual for $\delta > 0$. -/
theorem hasDerivAt_minusResidual1D_perturb {δ : ℝ} (hδ : 0 < δ) (cBar ψBar : ℝ)
    (b aPos aNeg : ℝ → ℝ → ℝ) (x t : ℝ) :
    HasDerivAt (fun ε ↦ minusResidual1D δ (perturbField1D cBar ε b)
        (perturbField1D ψBar ε aPos) (perturbField1D ψBar ε aNeg) x t)
      (partialT1D aNeg x t - (partialX1D aNeg x t - (1 / 2 : ℝ) * (aNeg x t - aPos x t) -
        ψBar * partialX1D b x t / δ)) 0 := by
  have hfn : (fun ε ↦ minusResidual1D δ (perturbField1D cBar ε b)
        (perturbField1D ψBar ε aPos) (perturbField1D ψBar ε aNeg) x t) =
      fun ε ↦ ε * partialT1D aNeg x t - (ε * partialX1D aNeg x t -
        (-(1 / 2 : ℝ) * (1 - tumbleResponse δ (ε * partialX1D b x t)) * (ψBar + ε * aPos x t) +
          (1 / 2 : ℝ) * (1 + tumbleResponse δ (ε * partialX1D b x t)) *
            (ψBar + ε * aNeg x t))) := by
    ext ε; obtain ⟨hTn, hXn, _⟩ := partial_perturbField1D ψBar ε aNeg x t
    obtain ⟨_, hXb, _⟩ := partial_perturbField1D cBar ε b x t
    simp only [minusResidual1D_apply, hTn, hXn, hXb, perturbField1D_apply]; ring
  rw [hfn]
  convert (hasDerivAt_mul_const (partialT1D aNeg x t)).sub
    ((hasDerivAt_mul_const (partialX1D aNeg x t)).sub
      (hasDerivAt_tumble_pair hδ (partialX1D b x t) ψBar (aPos x t) (aNeg x t))) using 1
  ring

/-- Zeroth-order and first-order perturbation characterization around a constant steady state. -/
theorem isLinearizedSol1D_iff_deriv_residuals_zero {d₁ d₂ δ : ℝ} (hδ : 0 < δ)
    {f : ℝ → ℝ} {cBar : ℝ} (hf : DifferentiableAt ℝ f cBar) {ψBar : ℝ}
    (hss : IsConstSteadyState1D d₂ f cBar ψBar) {b aPos aNeg : ℝ → ℝ → ℝ}
    (hb : ContDiff ℝ 2 (Function.uncurry b)) (haPos : ContDiff ℝ 1 (Function.uncurry aPos))
    (haNeg : ContDiff ℝ 1 (Function.uncurry aNeg)) :
    (∀ x t, chemResidual1D d₁ d₂ f (perturbField1D cBar 0 b)
        (perturbField1D ψBar 0 aPos) (perturbField1D ψBar 0 aNeg) x t = 0 ∧
      plusResidual1D δ (perturbField1D cBar 0 b)
        (perturbField1D ψBar 0 aPos) (perturbField1D ψBar 0 aNeg) x t = 0 ∧
      minusResidual1D δ (perturbField1D cBar 0 b)
        (perturbField1D ψBar 0 aPos) (perturbField1D ψBar 0 aNeg) x t = 0) ∧
    (IsLinearizedSol1D d₁ (linearizedChemRate (2 * ψBar) d₂ f cBar) (f cBar) ψBar δ b aPos aNeg ↔
      (∀ x t, deriv (fun ε ↦ chemResidual1D d₁ d₂ f (perturbField1D cBar ε b)
          (perturbField1D ψBar ε aPos) (perturbField1D ψBar ε aNeg) x t) 0 = 0) ∧
      (∀ x t, deriv (fun ε ↦ plusResidual1D δ (perturbField1D cBar ε b)
          (perturbField1D ψBar ε aPos) (perturbField1D ψBar ε aNeg) x t) 0 = 0) ∧
      (∀ x t, deriv (fun ε ↦ minusResidual1D δ (perturbField1D cBar ε b)
          (perturbField1D ψBar ε aPos) (perturbField1D ψBar ε aNeg) x t) 0 = 0)) := by
  have hss_eq : d₂ * cBar = f cBar * (2 * ψBar) := isConstSteadyState1D_iff.mp hss
  refine ⟨fun x t ↦ ?_, ?_⟩
  · obtain ⟨hTb, hXb, hXXb⟩ := partial_perturbField1D cBar 0 b x t
    obtain ⟨hTp, hXp, _⟩ := partial_perturbField1D ψBar 0 aPos x t
    obtain ⟨hTn, hXn, _⟩ := partial_perturbField1D ψBar 0 aNeg x t
    simp only [chemResidual1D_apply, plusResidual1D_apply, minusResidual1D_apply, hTb, hXb, hXXb,
      hTp, hXp, hTn, hXn, perturbField1D_apply, zero_mul, add_zero, tumbleResponse_zero]
    exact ⟨by linarith, by ring, by ring⟩
  · rw [isLinearizedSol1D_iff]; simp only [hb, haPos, haNeg, true_and]
    refine and_congr (forall₂_congr fun x t ↦ ?_)
      (and_congr (forall₂_congr fun x t ↦ ?_) (forall₂_congr fun x t ↦ ?_))
    · rw [(hasDerivAt_chemResidual1D_perturb d₁ d₂ hf ψBar b aPos aNeg x t).deriv,
        linearizedChemRate_apply, sub_eq_zero]
    · rw [(hasDerivAt_plusResidual1D_perturb hδ cBar ψBar b aPos aNeg x t).deriv, sub_eq_zero]
    · rw [(hasDerivAt_minusResidual1D_perturb hδ cBar ψBar b aPos aNeg x t).deriv, sub_eq_zero]

/-! ### Stitched-Exponential Steady State in the Singular Limit $\delta = 0$ -/

/-- Normalization amplitude $\overline{\rho} \ell / (2 (e^{\ell / 2} - 1))$ on $[0, \ell]$. -/
noncomputable def stitchedAmplitude1D (ρBar ℓ : ℝ) : ℝ :=
  ρBar * ℓ / (2 * (Real.exp (ℓ / 2) - 1))
theorem stitchedAmplitude1D_def (ρBar ℓ : ℝ) :
    stitchedAmplitude1D ρBar ℓ = ρBar * ℓ / (2 * (Real.exp (ℓ / 2) - 1)) := by rfl
@[simp] theorem stitchedAmplitude1D_apply (ρBar ℓ : ℝ) :
    stitchedAmplitude1D ρBar ℓ = ρBar * ℓ / (2 * (Real.exp (ℓ / 2) - 1)) := by rfl

/-- Stitched-exponential steady-state plankton density profile on $[0, \ell]$. -/
noncomputable def stitchedSteadyState1D (ρBar ℓ x : ℝ) : ℝ :=
  if x ≤ ℓ / 2 then stitchedAmplitude1D ρBar ℓ * Real.exp x
  else stitchedAmplitude1D ρBar ℓ * Real.exp (-(x - ℓ))
theorem stitchedSteadyState1D_def (ρBar ℓ : ℝ) :
    stitchedSteadyState1D ρBar ℓ = fun x ↦
      if x ≤ ℓ / 2 then stitchedAmplitude1D ρBar ℓ * Real.exp x
      else stitchedAmplitude1D ρBar ℓ * Real.exp (-(x - ℓ)) := by rfl
@[simp] theorem stitchedSteadyState1D_apply (ρBar ℓ x : ℝ) :
    stitchedSteadyState1D ρBar ℓ x =
      if x ≤ ℓ / 2 then stitchedAmplitude1D ρBar ℓ * Real.exp x
      else stitchedAmplitude1D ρBar ℓ * Real.exp (-(x - ℓ)) := by rfl

/-- Strict positivity of `stitchedAmplitude1D ρBar ℓ` for $\overline{\rho} > 0$ and $\ell > 0$. -/
theorem stitchedAmplitude1D_pos {ρBar ℓ : ℝ} (hρ : 0 < ρBar) (hℓ : 0 < ℓ) :
    0 < stitchedAmplitude1D ρBar ℓ := by
  rw [stitchedAmplitude1D_apply]
  exact div_pos (mul_pos hρ hℓ) (by linarith [Real.one_lt_exp_iff.mpr (half_pos hℓ)])

/-- Continuity of `stitchedSteadyState1D ρBar ℓ` across $x = \ell / 2$. -/
theorem continuous_stitchedSteadyState1D (ρBar ℓ : ℝ) :
    Continuous (stitchedSteadyState1D ρBar ℓ) := by
  rw [stitchedSteadyState1D_def]
  refine continuous_if_le continuous_id continuous_const
    (continuous_const.mul Real.continuous_exp).continuousOn
    (continuous_const.mul
      (Real.continuous_exp.comp (continuous_id.sub continuous_const).neg)).continuousOn
    fun x hx ↦ ?_
  rw [hx]; exact congrArg (stitchedAmplitude1D ρBar ℓ * Real.exp ·) (by ring)

/-- Periodic endpoint agreement of `stitchedSteadyState1D` for $\ell > 0$. -/
theorem stitchedSteadyState1D_zero_eq_right {ℓ : ℝ} (hℓ : 0 < ℓ) (ρBar : ℝ) :
    stitchedSteadyState1D ρBar ℓ 0 = stitchedSteadyState1D ρBar ℓ ℓ := by
  have h0 : (0 : ℝ) ≤ ℓ / 2 := by linarith
  have h1 : ¬ ℓ ≤ ℓ / 2 := by linarith
  simp [stitchedSteadyState1D_apply, h0, h1]

/-- Reflection symmetry $\rho(\ell - x) = \rho(x)$ of `stitchedSteadyState1D` about $\ell / 2$. -/
theorem stitchedSteadyState1D_symm (ρBar ℓ x : ℝ) :
    stitchedSteadyState1D ρBar ℓ (ℓ - x) = stitchedSteadyState1D ρBar ℓ x := by
  simp only [stitchedSteadyState1D_apply]
  rcases lt_trichotomy x (ℓ / 2) with hlt | rfl | hgt
  · have h1 : x ≤ ℓ / 2 := hlt.le; have h2 : ¬ ℓ - x ≤ ℓ / 2 := by linarith
    simp only [h1, h2, ↓reduceIte]
    exact congrArg (stitchedAmplitude1D ρBar ℓ * Real.exp ·) (by ring)
  · rw [show ℓ - ℓ / 2 = ℓ / 2 by ring]
  · have h1 : ¬ x ≤ ℓ / 2 := not_le.mpr hgt; have h2 : ℓ - x ≤ ℓ / 2 := by linarith
    simp only [h1, h2, ↓reduceIte]
    exact congrArg (stitchedAmplitude1D ρBar ℓ * Real.exp ·) (by ring)

/-- Strict positivity of `stitchedSteadyState1D ρBar ℓ x` for $\overline{\rho}, \ell > 0$. -/
theorem stitchedSteadyState1D_pos {ρBar ℓ : ℝ} (hρ : 0 < ρBar) (hℓ : 0 < ℓ) (x : ℝ) :
    0 < stitchedSteadyState1D ρBar ℓ x := by
  rw [stitchedSteadyState1D_apply]
  split_ifs <;> exact mul_pos (stitchedAmplitude1D_pos hρ hℓ) (Real.exp_pos _)

/-- Global maximum of `stitchedSteadyState1D ρBar ℓ` at $x = \ell / 2$ for
$\overline{\rho}, \ell > 0$. -/
theorem stitchedSteadyState1D_le_mid {ρBar ℓ : ℝ} (hρ : 0 < ρBar) (hℓ : 0 < ℓ) (x : ℝ) :
    stitchedSteadyState1D ρBar ℓ x ≤ stitchedSteadyState1D ρBar ℓ (ℓ / 2) := by
  have hA : 0 ≤ stitchedAmplitude1D ρBar ℓ := (stitchedAmplitude1D_pos hρ hℓ).le
  simp only [stitchedSteadyState1D_apply, le_refl, ↓reduceIte]
  split_ifs with hx
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx) hA
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hA

/-- First derivative $\rho'(x) = \rho(x)$ of `stitchedSteadyState1D` on $(0, \ell / 2)$. -/
theorem deriv_stitchedSteadyState1D_of_lt_mid (ρBar : ℝ) {ℓ x : ℝ} (hx : x ∈ Set.Ioo 0 (ℓ / 2)) :
    deriv (stitchedSteadyState1D ρBar ℓ) x = stitchedSteadyState1D ρBar ℓ x := by
  have hev : stitchedSteadyState1D ρBar ℓ =ᶠ[𝓝 x]
      fun y ↦ stitchedAmplitude1D ρBar ℓ * Real.exp y := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    simp [stitchedSteadyState1D_apply, hy.2.le]
  have hle : x ≤ ℓ / 2 := hx.2.le
  rw [hev.deriv_eq, stitchedSteadyState1D_apply]; simp only [hle, ↓reduceIte]
  exact ((Real.hasDerivAt_exp x).const_mul (stitchedAmplitude1D ρBar ℓ)).deriv

/-- Steady-state singular ODE $\rho''(x) - (1 \cdot \rho)'(x) = 0$ on $(0, \ell / 2)$. -/
theorem stitchedSteadyState1D_ode_left (ρBar : ℝ) {ℓ x : ℝ} (hx : x ∈ Set.Ioo 0 (ℓ / 2)) :
    deriv (deriv (stitchedSteadyState1D ρBar ℓ)) x -
      deriv (fun y ↦ (1 : ℝ) * stitchedSteadyState1D ρBar ℓ y) x = 0 := by
  have hev : deriv (stitchedSteadyState1D ρBar ℓ) =ᶠ[𝓝 x] stitchedSteadyState1D ρBar ℓ := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact deriv_stitchedSteadyState1D_of_lt_mid ρBar hy
  simp only [one_mul, hev.deriv_eq, sub_self]

/-- First derivative $\rho'(x) = -\rho(x)$ of `stitchedSteadyState1D` on $(\ell / 2, \ell)$. -/
theorem deriv_stitchedSteadyState1D_of_mid_lt (ρBar : ℝ) {ℓ x : ℝ} (hx : x ∈ Set.Ioo (ℓ / 2) ℓ) :
    deriv (stitchedSteadyState1D ρBar ℓ) x = -stitchedSteadyState1D ρBar ℓ x := by
  have hev : stitchedSteadyState1D ρBar ℓ =ᶠ[𝓝 x]
      fun y ↦ stitchedAmplitude1D ρBar ℓ * Real.exp (-(y - ℓ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    simp [stitchedSteadyState1D_apply, not_le.mpr hy.1]
  have hlin : HasDerivAt (fun y : ℝ ↦ -(y - ℓ)) (-1) x := ((hasDerivAt_id x).sub_const ℓ).neg
  have hd : HasDerivAt (fun y ↦ stitchedAmplitude1D ρBar ℓ * Real.exp (-(y - ℓ)))
      (-(stitchedAmplitude1D ρBar ℓ * Real.exp (-(x - ℓ)))) x := by
    convert (hlin.exp).const_mul (stitchedAmplitude1D ρBar ℓ) using 1; ring
  have hnx : ¬ x ≤ ℓ / 2 := not_le.mpr hx.1
  rw [hev.deriv_eq, hd.deriv, stitchedSteadyState1D_apply]; simp only [hnx, ↓reduceIte]

/-- Steady-state singular ODE $\rho''(x) - ((-1) \cdot \rho)'(x) = 0$ on $(\ell / 2, \ell)$. -/
theorem stitchedSteadyState1D_ode_right (ρBar : ℝ) {ℓ x : ℝ} (hx : x ∈ Set.Ioo (ℓ / 2) ℓ) :
    deriv (deriv (stitchedSteadyState1D ρBar ℓ)) x -
      deriv (fun y ↦ (-1 : ℝ) * stitchedSteadyState1D ρBar ℓ y) x = 0 := by
  have hev : deriv (stitchedSteadyState1D ρBar ℓ) =ᶠ[𝓝 x]
      fun y ↦ (-1 : ℝ) * stitchedSteadyState1D ρBar ℓ y := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    rw [deriv_stitchedSteadyState1D_of_mid_lt ρBar hy]; ring
  rw [hev.deriv_eq, sub_self]

/-- Exact integral normalization of `stitchedSteadyState1D` on $[0, \ell]$ for $\ell > 0$. -/
theorem integral_stitchedSteadyState1D {ℓ : ℝ} (hℓ : 0 < ℓ) (ρBar : ℝ) :
    ∫ x in (0 : ℝ)..ℓ, stitchedSteadyState1D ρBar ℓ x = ρBar * ℓ := by
  have hcont := continuous_stitchedSteadyState1D ρBar ℓ
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 (ℓ / 2))
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) (ℓ / 2) ℓ)]
  let A₀ := stitchedAmplitude1D ρBar ℓ
  have hleft_eq : ∫ x in (0 : ℝ)..(ℓ / 2), stitchedSteadyState1D ρBar ℓ x =
      ∫ x in (0 : ℝ)..(ℓ / 2), A₀ * Real.exp x := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (half_pos hℓ).le] at hx; simp [stitchedSteadyState1D_apply, hx.2, A₀]
  have hright_eq : ∫ x in (ℓ / 2)..ℓ, stitchedSteadyState1D ρBar ℓ x =
      ∫ x in (ℓ / 2)..ℓ, A₀ * Real.exp (-(x - ℓ)) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (half_le_self hℓ.le)] at hx; simp only [stitchedSteadyState1D_apply]
    split_ifs with hle
    · rw [le_antisymm hle hx.1]; exact congrArg (A₀ * Real.exp ·) (by ring)
    · rfl
  have hleft_int : ∫ x in (0 : ℝ)..(ℓ / 2), A₀ * Real.exp x = A₀ * (Real.exp (ℓ / 2) - 1) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ (Real.hasDerivAt_exp x).const_mul A₀)
      ((continuous_const.mul Real.continuous_exp).intervalIntegrable
        (μ := MeasureTheory.volume) 0 (ℓ / 2)), Real.exp_zero]; ring
  have hright_int : ∫ x in (ℓ / 2)..ℓ, A₀ * Real.exp (-(x - ℓ)) =
      A₀ * (Real.exp (ℓ / 2) - 1) := by
    have hd : ∀ x ∈ Set.uIcc (ℓ / 2) ℓ, HasDerivAt (fun y ↦ -A₀ * Real.exp (-(y - ℓ)))
        (A₀ * Real.exp (-(x - ℓ))) x := fun x _ ↦ by
      have hlin : HasDerivAt (fun y : ℝ ↦ -(y - ℓ)) (-1) x := ((hasDerivAt_id x).sub_const ℓ).neg
      convert (hlin.exp).const_mul (-A₀) using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_id.sub continuous_const).neg)).intervalIntegrable
        (μ := MeasureTheory.volume) (ℓ / 2) ℓ),
      show -(ℓ / 2 - ℓ) = ℓ / 2 by ring]
    simp only [sub_self, neg_zero, Real.exp_zero]; ring
  rw [hleft_eq, hright_eq, hleft_int, hright_int]; simp only [A₀, stitchedAmplitude1D_apply]
  have hexp_ne : Real.exp (ℓ / 2) - 1 ≠ 0 :=
    sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr (half_pos hℓ)).ne'
  field_simp [hexp_ne]; ring

end Papers.arxiv_2009_03221

end
