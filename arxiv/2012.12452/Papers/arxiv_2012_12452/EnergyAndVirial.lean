module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangqin Zhang, Yisong Yang, "Yang–Mills
   monopoles in extremal Reissner–Nordström black hole metric", arXiv:2012.12452,
   https://arxiv.org/abs/2012.12452, DOI: https://doi.org/10.1063/5.0046290. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2012_12452.ExactExteriorSolutions
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Exterior Monopole Energy Infimum, Intermediate-State Maximization, and Virial Identity

Formalization of Section 4 of `arXiv:2012.12452`: unconstrained domain-wall infimum `η = 0` and
non-attainability (`(4.1)–(4.4)`), intermediate-state potential maximization at `W(0) = 0` (`(4.5)`)
and Figure 1 peaks, global a priori bounds for `IsExtStaticSol W`, scaling derivative `(4.8)`,
virial identity `(4.9)`, and potential-over-elastic energy domination `(4.10)`.

## Main declarations
`extStaticEnergyENN_const_one`, `extStaticEnergyENN_const_neg_one`, `domainWallTest`,
`domainWallTestShift`, `contDiff_domainWallTest`, `contDiff_domainWallTestShift`,
`domainWallTest_eq_neg_one`, `domainWallTest_eq_one`, `abs_domainWallTest_le_one`,
`isAdmEta_domainWallTestShift`, `tendsto_extStaticEnergy_domainWallTestShift_atTop`,
`tendsto_extStaticEnergy_domainWallTestShift_atBot`,
`tendsto_extStaticEnergyENN_domainWallTestShift_atTop`, `etaInfENN_eq_zero`, `etaInf_eq_zero`,
`not_exists_admEta_minimizer`, `potentialDensity_le_at_zero`, `potentialDensity_extW1`,
`potentialDensity_extW1_le_at_zero`, `potentialDensity_extW1_lt_at_zero`,
`extEnergyDensity_extW1_zero`, `extEnergyDensity_extW1_le_at_zero`,
`extEnergyDensity_extW1_lt_at_zero`, `extW2_zero_ne_zero`, `extEnergyDensity_extW2_neg`,
`extEnergyDensity_extW2_zero`, `extEnergyDensity_extW2_le_at_zero`,
`extEnergyDensity_extW2_lt_at_zero`, `IsExtStaticSol.abs_le_one`,
`IsExtStaticSol.mechEnergy_nonpos`, `IsExtStaticSol.deriv_sq_le_half`,
`IsExtStaticSol.integrable_extEnergyDensity`, `hasDerivAt_extStaticEnergy_scale_eq`,
`extStaticEnergy_virial_identity`, `hasDerivAt_extStaticEnergy_scale_one`,
`deriv_extStaticEnergy_scale_one`, `IsExtStaticSol.integral_elastic_le_potential`,
`IsExtStaticSol.integral_elastic_lt_potential`, `integral_extW1_elastic_lt_potential`,
`integral_extW2_elastic_lt_potential`.

## Source correspondence
`black-hole-ym.tex` (`arXiv:2012.12452v2`): Section 4, Eqs. `(4.1)`–`(4.10)`, Figure 1.
-/

public section
namespace Papers.arxiv_2012_12452

open MeasureTheory Set Filter
open scoped ENNReal Topology

private theorem sq_one_sub_sq_le_one {t : ℝ} (ht : |t| ≤ 1) : (1 - t ^ 2) ^ 2 ≤ 1 := by
  have : t ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
  nlinarith [sq_nonneg t]

private theorem continuous_extEnergyDensity {W : ℝ → ℝ} (hW : ContDiff ℝ 1 W) :
    Continuous (extEnergyDensity W) := by
  have hcW := hW.continuous; have hcd := hW.continuous_deriv (by decide)
  have hcC : Continuous extC := (contDiff_extC (n := 1)).continuous
  rw [extEnergyDensity_def]; fun_prop (disch := intro x; have := extC_pos x; positivity)

/-! ### 1. Unconstrained Domain-Wall Problem `(4.1)–(4.4)` -/
section UnconstrainedDomainWall

/-- The vacuum state `W ≡ 1` has zero static exterior energy. -/
theorem extStaticEnergyENN_const_one : extStaticEnergyENN (fun _ ↦ (1 : ℝ)) = 0 := by
  rw [extStaticEnergyENN_def]; simp

/-- The vacuum state `W ≡ -1` has zero static exterior energy. -/
theorem extStaticEnergyENN_const_neg_one : extStaticEnergyENN (fun _ ↦ (-1 : ℝ)) = 0 := by
  rw [extStaticEnergyENN_def]; simp

/-- Smooth plateau profile `u(x) = -1 + 2 · smoothTransition ((x + 1) / 2)` satisfying
`u(x) = -1` for `x ≤ -1` and `u(x) = 1` for `x ≥ 1`. -/
noncomputable def domainWallTest (x : ℝ) : ℝ := -1 + 2 * Real.smoothTransition ((x + 1) / 2)

theorem domainWallTest_def :
    domainWallTest = fun x ↦ -1 + 2 * Real.smoothTransition ((x + 1) / 2) := by rfl

@[simp, grind =] theorem domainWallTest_apply (x : ℝ) :
    domainWallTest x = -1 + 2 * Real.smoothTransition ((x + 1) / 2) := by rfl

/-- Shifted test configuration `u_{(a)}(x) = u(x - a)` used in `(4.2)–(4.3)`. -/
noncomputable def domainWallTestShift (a x : ℝ) : ℝ := domainWallTest (x - a)

theorem domainWallTestShift_def (a : ℝ) :
    domainWallTestShift a = fun x ↦ domainWallTest (x - a) := by rfl

@[simp, grind =] theorem domainWallTestShift_apply (a x : ℝ) :
    domainWallTestShift a x = domainWallTest (x - a) := by rfl

/-- Smoothness `u ∈ C^n(ℝ)` of the domain-wall test profile for every `n : ℕ∞`. -/
theorem contDiff_domainWallTest {n : ℕ∞} : ContDiff ℝ n domainWallTest := by
  rw [domainWallTest_def]; exact contDiff_const.add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 2)))

/-- Smoothness `u_{(a)} ∈ C^n(ℝ)` of the shifted test profile for every `a : ℝ`. -/
theorem contDiff_domainWallTestShift {n : ℕ∞} (a : ℝ) : ContDiff ℝ n (domainWallTestShift a) := by
  rw [domainWallTestShift_def]; exact contDiff_domainWallTest.comp (contDiff_id.sub contDiff_const)

/-- Exact left plateau `domainWallTest x = -1` for `x ≤ -1`. -/
theorem domainWallTest_eq_neg_one {x : ℝ} (hx : x ≤ -1) : domainWallTest x = -1 := by
  rw [domainWallTest_apply, Real.smoothTransition.zero_of_nonpos (by linarith)]; ring

/-- Exact right plateau `domainWallTest x = 1` for `1 ≤ x`. -/
theorem domainWallTest_eq_one {x : ℝ} (hx : 1 ≤ x) : domainWallTest x = 1 := by
  rw [domainWallTest_apply, Real.smoothTransition.one_of_one_le (by linarith)]; ring

/-- Global unit bound `|domainWallTest x| ≤ 1` for all `x : ℝ`. -/
theorem abs_domainWallTest_le_one (x : ℝ) : |domainWallTest x| ≤ 1 := by
  rw [domainWallTest_apply, abs_le]
  exact ⟨by linarith [Real.smoothTransition.nonneg ((x + 1) / 2)],
    by linarith [Real.smoothTransition.le_one ((x + 1) / 2)]⟩

/-- Membership of `domainWallTestShift a` in `IsAdmEta` for every `a : ℝ`. -/
theorem isAdmEta_domainWallTestShift (a : ℝ) : IsAdmEta (domainWallTestShift a) := by
  rw [isAdmEta_iff]
  refine ⟨ContDiff.isLocAC (contDiff_domainWallTestShift (n := 1) a),
    tendsto_const_nhds.congr' ?_, tendsto_const_nhds.congr' ?_⟩
  · filter_upwards [eventually_le_atBot (a - 1)] with x hx
    rw [domainWallTestShift_apply, domainWallTest_eq_neg_one (by linarith)]
  · filter_upwards [eventually_ge_atTop (a + 1)] with x hx
    rw [domainWallTestShift_apply, domainWallTest_eq_one (by linarith)]

private theorem exists_domainWallTest_bound :
    ∃ K₀ : ℝ, 0 < K₀ ∧ (∀ a x : ℝ, extEnergyDensity (domainWallTestShift a) x ≤
        K₀ * (extC x ^ 2)⁻¹) ∧
      ∀ a x : ℝ, x ∉ Icc (a - 1) (a + 1) → extEnergyDensity (domainWallTestShift a) x = 0 := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((contDiff_domainWallTest (n := 1)).continuous_deriv (by decide) |>.continuousOn
      (s := Icc (-1 : ℝ) 1))
  have hout : ∀ a x : ℝ, x ∉ Icc (a - 1) (a + 1) →
      extEnergyDensity (domainWallTestShift a) x = 0 := fun a x hx ↦ by
    have hconst : ∀ c : ℝ, (domainWallTestShift a =ᶠ[𝓝 x] fun _ ↦ c) → c ^ 2 = 1 →
        extEnergyDensity (domainWallTestShift a) x = 0 := fun c hev hc ↦ by
      rw [extEnergyDensity_apply, hev.deriv_eq, deriv_const, hev.eq_of_nhds, hc]; norm_num
    exact (not_and_or.mp hx).elim
      (fun h ↦ hconst (-1) (Filter.eventually_of_mem (Iio_mem_nhds (not_le.mp h)) fun y hy ↦ by
        rw [domainWallTestShift_apply, domainWallTest_eq_neg_one (by linarith [mem_Iio.mp hy])])
        (by norm_num))
      (fun h ↦ hconst 1 (Filter.eventually_of_mem (Ioi_mem_nhds (not_le.mp h)) fun y hy ↦ by
        rw [domainWallTestShift_apply, domainWallTest_eq_one (by linarith [mem_Ioi.mp hy])])
        (by norm_num))
  refine ⟨max 1 (M ^ 2 / 2 + 1 / 4), by positivity, fun a x ↦ ?_, hout⟩
  by_cases hmem : x ∈ Icc (a - 1) (a + 1)
  · have hd : deriv (domainWallTestShift a) x = deriv domainWallTest (x - a) :=
      (((contDiff_domainWallTest (n := 1)).differentiable (by decide) (x - a)).hasDerivAt.comp
        x ((hasDerivAt_id' x).sub_const a)).deriv.trans (mul_one _)
    have hMx : |deriv (domainWallTestShift a) x| ≤ M :=
      hd ▸ Real.norm_eq_abs _ ▸ hM (x - a) ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    have hbd_d : deriv (domainWallTestShift a) x ^ 2 ≤ M ^ 2 := by
      have := abs_nonneg (deriv (domainWallTestShift a) x)
      nlinarith [sq_abs (deriv (domainWallTestShift a) x)]
    have hbd_w : (1 - domainWallTestShift a x ^ 2) ^ 2 ≤ 1 :=
      domainWallTestShift_apply a x ▸ sq_one_sub_sq_le_one (abs_domainWallTest_le_one _)
    rw [extEnergyDensity_apply, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv]
    nlinarith [inv_nonneg.mpr (sq_nonneg (extC x)), le_max_right (1 : ℝ) (M ^ 2 / 2 + 1 / 4)]
  · rw [hout a x hmem]; positivity

private theorem integrable_extEnergyDensity_domainWallTestShift (a : ℝ) :
    Integrable (extEnergyDensity (domainWallTestShift a)) := by
  obtain ⟨K₀, _, hbd, _⟩ := exists_domainWallTest_bound
  exact (integrable_inv_extC_sq.const_mul K₀).mono'
    (continuous_extEnergyDensity (contDiff_domainWallTestShift (n := 1) a)).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (extEnergyDensity_nonneg _ _)]; exact hbd a x)

private theorem extStaticEnergy_domainWallTestShift_le :
    ∃ K₁ : ℝ, 0 < K₁ ∧ ∀ a : ℝ, extStaticEnergy (domainWallTestShift a) ≤
        K₁ * (Real.tanh ((a + 1) / 2) - Real.tanh ((a - 1) / 2)) := by
  obtain ⟨K₀, _, hbd, hout⟩ := exists_domainWallTest_bound
  refine ⟨4 * Real.pi * K₀, by positivity, fun a ↦ ?_⟩
  have hle : ∫ x : ℝ, extEnergyDensity (domainWallTestShift a) x ≤
      ∫ x : ℝ, (Icc (a - 1) (a + 1)).indicator (fun y ↦ K₀ * (extC y ^ 2)⁻¹) x :=
    integral_mono (integrable_extEnergyDensity_domainWallTestShift a)
      ((integrable_inv_extC_sq.const_mul K₀).indicator measurableSet_Icc) fun x ↦ by
        by_cases hx : x ∈ Icc (a - 1) (a + 1)
        · simpa [hx] using hbd a x
        · rw [Set.indicator_of_notMem hx, hout a x hx]
  rw [integral_indicator measurableSet_Icc, ← setIntegral_congr_set Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ (((Real.hasDerivAt_tanh
      (x / 2)).comp x ((hasDerivAt_id' x).div_const 2)).const_mul 2).congr_deriv
      (by rw [extC_def]; ring)) integrable_inv_extC_sq.intervalIntegrable] at hle
  rw [extStaticEnergy_def]
  exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq
    (by simp only [Function.comp_apply]; ring)

private theorem tendsto_domainWallTestShift_of_tanh {l : Filter ℝ} {c : ℝ}
    (h1 : Tendsto (fun a : ℝ ↦ Real.tanh ((a + 1) / 2)) l (𝓝 c))
    (h2 : Tendsto (fun a : ℝ ↦ Real.tanh ((a - 1) / 2)) l (𝓝 c)) :
    Tendsto (fun a ↦ extStaticEnergy (domainWallTestShift a)) l (𝓝 0) := by
  obtain ⟨K₁, _, hbd⟩ := extStaticEnergy_domainWallTestShift_le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (h1.sub h2).const_mul K₁) (fun a ↦ by
      rw [extStaticEnergy_def]
      exact mul_nonneg (by positivity) (integral_nonneg (extEnergyDensity_nonneg _))) hbd

/-- Vanishing of `extStaticEnergy (domainWallTestShift a)` as `a → +∞` (`(4.3)`). -/
theorem tendsto_extStaticEnergy_domainWallTestShift_atTop :
    Tendsto (fun a ↦ extStaticEnergy (domainWallTestShift a)) atTop (𝓝 0) :=
  tendsto_domainWallTestShift_of_tanh
    (Real.tendsto_tanh_atTop.comp
      ((tendsto_atTop_add_const_right atTop 1 tendsto_id).atTop_div_const two_pos))
    (Real.tendsto_tanh_atTop.comp (((tendsto_atTop_add_const_right atTop (-1 : ℝ)
      tendsto_id).congr fun _ ↦ rfl).atTop_div_const two_pos))

/-- Vanishing of `extStaticEnergy (domainWallTestShift a)` as `a → -∞` (`(4.3)`). -/
theorem tendsto_extStaticEnergy_domainWallTestShift_atBot :
    Tendsto (fun a ↦ extStaticEnergy (domainWallTestShift a)) atBot (𝓝 0) :=
  tendsto_domainWallTestShift_of_tanh
    (Real.tendsto_tanh_atBot.comp
      ((tendsto_atBot_add_const_right atBot 1 tendsto_id).atBot_div_const two_pos))
    (Real.tendsto_tanh_atBot.comp (((tendsto_atBot_add_const_right atBot (-1 : ℝ)
      tendsto_id).congr fun _ ↦ rfl).atBot_div_const two_pos))

/-- Vanishing of extended energy `extStaticEnergyENN (domainWallTestShift a)` as `a → +∞`. -/
theorem tendsto_extStaticEnergyENN_domainWallTestShift_atTop :
    Tendsto (fun a ↦ extStaticEnergyENN (domainWallTestShift a)) atTop (𝓝 0) := by
  have hlim := (ENNReal.continuous_ofReal.tendsto 0).comp
    tendsto_extStaticEnergy_domainWallTestShift_atTop
  rw [ENNReal.ofReal_zero] at hlim
  exact hlim.congr fun a ↦
    (extStaticEnergyENN_eq_ofReal (integrable_extEnergyDensity_domainWallTestShift a)).symm

/-- Vanishing of the unconstrained extended domain-wall infimum `etaInfENN = 0` (`(4.1)`). -/
theorem etaInfENN_eq_zero : etaInfENN = 0 := by
  rw [etaInfENN_def]
  exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds
    tendsto_extStaticEnergyENN_domainWallTestShift_atTop fun a ↦
      sInf_le ⟨domainWallTestShift a, isAdmEta_domainWallTestShift a, rfl⟩) bot_le

/-- Vanishing of the unconstrained real-valued domain-wall infimum `etaInf = 0`. -/
theorem etaInf_eq_zero : etaInf = 0 := by rw [etaInf_def, etaInfENN_eq_zero, ENNReal.toReal_zero]

/-- Non-attainability of the unconstrained infimum `etaInfENN` in `IsAdmEta` (`(4.4)`). -/
theorem not_exists_admEta_minimizer :
    ¬ ∃ W : ℝ → ℝ, IsAdmEta W ∧ extStaticEnergyENN W = etaInfENN := by
  rintro ⟨W, hAdm, hE⟩; rcases isAdmEta_iff.mp hAdm with ⟨hWac, hbot, htop⟩
  rw [etaInfENN_eq_zero, extStaticEnergyENN_def] at hE
  let pot : ℝ → ℝ := fun x ↦ (1 - W x ^ 2) ^ 2 / (4 * extC x ^ 2)
  have hWcont := hWac.continuous
  have hCcont : Continuous extC := (contDiff_extC (n := 1)).continuous
  have hpot_cont : Continuous pot := by
    dsimp [pot]; fun_prop (disch := intro x; have := extC_pos x; positivity)
  have hpot_int : (∫⁻ x : ℝ, ENNReal.ofReal (pot x)) = 0 := le_antisymm
    ((lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (by
      rw [extEnergyDensity_apply]; have := extC_pos x
      have : 0 ≤ deriv W x ^ 2 / (2 * extC x ^ 2) := by positivity
      dsimp [pot]; linarith)).trans_eq
      ((mul_eq_zero.mp hE).resolve_left (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)))) bot_le
  have hae : pot =ᵐ[volume] 0 :=
    ((lintegral_eq_zero_iff (ENNReal.continuous_ofReal.comp hpot_cont).measurable).mp
      hpot_int).mono fun x hx ↦ le_antisymm (ENNReal.ofReal_eq_zero.mp hx)
      (by dsimp [pot]; positivity)
  obtain ⟨a, ha⟩ := (hbot.eventually (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0))).exists
  obtain ⟨b, hb, hab⟩ := ((htop.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))).and
    (eventually_ge_atTop a)).exists
  obtain ⟨c, _, hc⟩ := intermediate_value_Icc hab hWcont.continuousOn ⟨ha.le, hb.le⟩
  have h0 := congrFun (Measure.eq_of_ae_eq hae hpot_cont continuous_zero) c
  rw [Pi.zero_apply] at h0
  have hc1 := eq_zero_of_pow_eq_zero ((div_eq_zero_iff.mp h0).resolve_right
    (by have := extC_pos c; positivity))
  rw [hc] at hc1; norm_num at hc1

end UnconstrainedDomainWall

/-! ### 2. Intermediate-State Maximization `(4.5)` and Figure 1 Peaks -/
section IntermediateStateMax

/-- Under `W(0) = 0` and `-1 ≤ W(x) ≤ 1`, the potential part of `ℋ_W(x)` is globally maximized at
`x = 0` (`(4.5)`). -/
theorem potentialDensity_le_at_zero {W : ℝ → ℝ} (h0 : W 0 = 0) {x : ℝ}
    (hx : W x ∈ Icc (-1 : ℝ) 1) :
    (1 - W x ^ 2) ^ 2 / (4 * extC x ^ 2) ≤ (1 - W 0 ^ 2) ^ 2 / (4 * extC 0 ^ 2) := by
  rw [h0, extC_zero]
  have h1 := div_le_div_of_nonneg_right (sq_one_sub_sq_le_one (abs_le.mpr hx))
    (by have := extC_pos x; positivity : 0 ≤ 4 * extC x ^ 2)
  have h2 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) (by norm_num)
    (by nlinarith [one_le_extC x] : 4 * (1 : ℝ) ^ 2 ≤ 4 * extC x ^ 2)
  linarith

/-- Closed-form potential energy density `(1 - W₁(x)²)² / (4 C(x)²) = (4 C(x)⁶)⁻¹`. -/
theorem potentialDensity_extW1 (x : ℝ) :
    (1 - extW1 x ^ 2) ^ 2 / (4 * extC x ^ 2) = (4 * extC x ^ 6)⁻¹ := by
  rw [one_sub_extW1_sq]; field_simp [(extC_pos x).ne']

/-- Global maximization of the potential density of `extW1` at `x = 0`. -/
theorem potentialDensity_extW1_le_at_zero (x : ℝ) :
    (1 - extW1 x ^ 2) ^ 2 / (4 * extC x ^ 2) ≤ (1 - extW1 0 ^ 2) ^ 2 / (4 * extC 0 ^ 2) :=
  potentialDensity_le_at_zero extW1_zero
    (abs_lt.mp (abs_extW1_lt_one x) |> fun h ↦ ⟨h.1.le, h.2.le⟩)

/-- Strict unique global maximum of the potential density of `extW1` at `x = 0`. -/
theorem potentialDensity_extW1_lt_at_zero {x : ℝ} (hx : x ≠ 0) :
    (1 - extW1 x ^ 2) ^ 2 / (4 * extC x ^ 2) < (1 - extW1 0 ^ 2) ^ 2 / (4 * extC 0 ^ 2) := by
  rw [potentialDensity_extW1, potentialDensity_extW1, extC_zero, one_pow, mul_one,
    inv_lt_inv₀ (mul_pos (by norm_num) (pow_pos (extC_pos x) 6)) (by norm_num)]
  linarith [one_lt_pow₀ (one_lt_extC hx) (by decide : 6 ≠ 0)]

/-- Peak value `ℋ_{W₁}(0) = 3 / 8` of the total energy density of `extW1` (Figure 1). -/
theorem extEnergyDensity_extW1_zero : extEnergyDensity extW1 0 = 3 / 8 := by
  rw [extEnergyDensity_extW1, extC_zero]; norm_num

/-- Global maximization of `extEnergyDensity extW1` at `x = 0`. -/
theorem extEnergyDensity_extW1_le_at_zero (x : ℝ) :
    extEnergyDensity extW1 x ≤ extEnergyDensity extW1 0 := by
  rw [extEnergyDensity_extW1, extEnergyDensity_extW1_zero]
  exact div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    (by linarith [one_le_pow₀ (one_le_extC x) (n := 6)])

/-- Strict unique global maximum of `extEnergyDensity extW1` at `x = 0` (`(4.5)`, Figure 1). -/
theorem extEnergyDensity_extW1_lt_at_zero {x : ℝ} (hx : x ≠ 0) :
    extEnergyDensity extW1 x < extEnergyDensity extW1 0 := by
  rw [extEnergyDensity_extW1, extEnergyDensity_extW1_zero]
  exact div_lt_div_of_pos_left (by norm_num) (by norm_num)
    (by linarith [one_lt_pow₀ (one_lt_extC hx) (by decide : 6 ≠ 0)])

/-- `W₂` does not vanish at `x = 0`, which is instead the midpoint of `±extW2ZeroPos`. -/
theorem extW2_zero_ne_zero : extW2 0 ≠ 0 := by
  rw [extW2_zero, canonicalHeight_def]
  linarith [show (0 : ℝ) < 1 / (3 + Real.sqrt 6) by positivity]

private theorem deriv_extW2_eq (x : ℝ) :
    deriv extW2 x =
      2 * (6 + 4 * Real.sqrt 6) * Real.sinh x / (2 * Real.cosh x + 4 + 3 * Real.sqrt 6) ^ 2 := by
  have hd : 2 * Real.cosh x + (4 + 3 * Real.sqrt 6) ≠ 0 := by have := Real.cosh_pos x; positivity
  have hrat : extW2 = ratCosh (-2 - Real.sqrt 6) (4 + 3 * Real.sqrt 6) := by
    ext y; rw [extW2_apply, ratCosh_apply]; ring
  rw [hrat, (hasDerivAt_ratCosh hd).deriv]; ring

/-- Even symmetry `ℋ_{W₂}(-x) = ℋ_{W₂}(x)` around the midpoint `x = 0` (Figure 1). -/
theorem extEnergyDensity_extW2_neg (x : ℝ) :
    extEnergyDensity extW2 (-x) = extEnergyDensity extW2 x := by
  rw [extEnergyDensity_apply, extEnergyDensity_apply, deriv_extW2_eq, deriv_extW2_eq,
    extW2_neg, extC_neg, Real.sinh_neg, Real.cosh_neg]; ring

private theorem sqrt6_pows :
    Real.sqrt 6 ^ 2 = 6 ∧ Real.sqrt 6 ^ 3 = 6 * Real.sqrt 6 ∧
      Real.sqrt 6 ^ 4 = 36 ∧ Real.sqrt 6 ^ 5 = 36 * Real.sqrt 6 := by
  have hs2 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  refine ⟨hs2, by rw [show Real.sqrt 6 ^ 3 = Real.sqrt 6 ^ 2 * Real.sqrt 6 by ring, hs2],
    by rw [show Real.sqrt 6 ^ 4 = (Real.sqrt 6 ^ 2) ^ 2 by ring, hs2]; norm_num,
    by rw [show Real.sqrt 6 ^ 5 = (Real.sqrt 6 ^ 2) ^ 2 * Real.sqrt 6 by ring, hs2]; ring⟩

/-- Peak value `ℋ_{W₂}(0) = (7 - 2 √6) / 9` at the midpoint `x = 0` (Figure 1). -/
theorem extEnergyDensity_extW2_zero : extEnergyDensity extW2 0 = (7 - 2 * Real.sqrt 6) / 9 := by
  rw [extEnergyDensity_apply, deriv_extW2_eq, Real.sinh_zero, extW2_zero, canonicalHeight_def,
    extC_zero]
  obtain ⟨hs2, hs3, hs4, hs5⟩ := sqrt6_pows
  simp only [mul_zero, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    one_pow, mul_one]
  field_simp [(by positivity : 3 + Real.sqrt 6 ≠ 0)]; ring_nf; rw [hs5, hs4, hs3, hs2]; ring

private theorem extEnergyDensity_extW2_eq (x : ℝ) :
    extEnergyDensity extW2 x = let t := Real.cosh x - 1
      2 * (6 + 4 * Real.sqrt 6) ^ 2 *
        (6 * t ^ 2 + (16 + 4 * Real.sqrt 6) * t + (15 + 6 * Real.sqrt 6)) /
        ((t + 2) * (2 * t + 6 + 3 * Real.sqrt 6) ^ 4) := by
  rw [extEnergyDensity_apply, deriv_extW2_eq, extW2_apply]; have hc_pos := Real.cosh_pos x
  have hC2 : extC x ^ 2 = (Real.cosh x + 1) / 2 := by
    rw [extC_def, show Real.cosh (x / 2) ^ 2 = (Real.cosh (x / 2 + x / 2) + 1) / 2 by
      rw [Real.cosh_add]; linarith [Real.cosh_sq_sub_sinh_sq (x / 2)], add_halves]
  dsimp only; rw [hC2, show Real.cosh x - 1 + 2 = Real.cosh x + 1 by ring, show
    2 * (Real.cosh x - 1) + 6 + 3 * Real.sqrt 6 = 2 * Real.cosh x + 4 + 3 * Real.sqrt 6 by ring]
  field_simp [(by linarith : Real.cosh x + 1 ≠ 0),
    (by positivity : 2 * Real.cosh x + 4 + 3 * Real.sqrt 6 ≠ 0)]
  obtain ⟨hs2, hs3, hs4, _⟩ := sqrt6_pows
  rw [show Real.sinh x ^ 2 = Real.cosh x ^ 2 - 1 by linarith [Real.cosh_sq_sub_sinh_sq x]]
  ring_nf; rw [hs4, hs3, hs2]; ring

/-- Strict unique global maximum of `extEnergyDensity extW2` at `x = 0` (Figure 1). -/
theorem extEnergyDensity_extW2_lt_at_zero {x : ℝ} (hx : x ≠ 0) :
    extEnergyDensity extW2 x < extEnergyDensity extW2 0 := by
  rw [extEnergyDensity_extW2_eq, extEnergyDensity_extW2_eq, Real.cosh_zero, sub_self]; dsimp only
  set t := Real.cosh x - 1; have ht : 0 < t := sub_pos.mpr (Real.one_lt_cosh.mpr hx)
  set s := Real.sqrt 6; have hs : 0 < s := by positivity
  obtain ⟨hs2, hs3, hs4, hs5⟩ := sqrt6_pows; have hA : 0 < 2 * (6 + 4 * s) ^ 2 := by positivity
  have hpoly : (6 * t ^ 2 + (16 + 4 * s) * t + (15 + 6 * s)) * (2 * (6 + 3 * s) ^ 4) <
      (15 + 6 * s) * ((t + 2) * (2 * t + 6 + 3 * s) ^ 4) := by
    rw [← sub_pos, show (15 + 6 * s) * ((t + 2) * (2 * t + 6 + 3 * s) ^ 4) -
        (6 * t ^ 2 + (16 + 4 * s) * t + (15 + 6 * s)) * (2 * (6 + 3 * s) ^ 4) =
        (217404 + 88776 * s) * t + (219024 + 89424 * s) * t ^ 2 +
          (76176 + 31104 * s) * t ^ 3 + (6816 + 2784 * s) * t ^ 4 + (240 + 96 * s) * t ^ 5 by
      ring_nf; rw [hs5, hs4, hs3, hs2]; ring]
    positivity
  rw [div_lt_div_iff₀ (by positivity) (by positivity),
    show 6 * (0 : ℝ) ^ 2 + (16 + 4 * s) * 0 + (15 + 6 * s) = 15 + 6 * s by ring,
    show (0 + 2 : ℝ) * (2 * 0 + 6 + 3 * s) ^ 4 = 2 * (6 + 3 * s) ^ 4 by ring]
  simpa only [mul_assoc] using mul_lt_mul_of_pos_left hpoly hA

/-- Global maximization of `extEnergyDensity extW2` at the midpoint `x = 0` (Figure 1). -/
theorem extEnergyDensity_extW2_le_at_zero (x : ℝ) :
    extEnergyDensity extW2 x ≤ extEnergyDensity extW2 0 :=
  (eq_or_ne x 0).elim (fun h ↦ h ▸ le_rfl) fun h ↦ (extEnergyDensity_extW2_lt_at_zero h).le

end IntermediateStateMax

/-! ### 3. A Priori Bounds, Scaling Derivative `(4.8)`, and Virial Identity `(4.9)–(4.10)` -/
section VirialIdentity

private theorem abs_tanh_le_one (x : ℝ) : |Real.tanh x| ≤ 1 :=
  (abs_lt.mpr ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩).le

private theorem deriv_comp_neg {W : ℝ → ℝ} (hWc : ContDiff ℝ 2 W) (y : ℝ) :
    deriv (fun z ↦ W (-z)) y = -deriv W (-y) :=
  (((hWc.differentiable (by decide) (-y)).hasDerivAt.comp y (hasDerivAt_neg y)).deriv).trans
    (by ring)

private theorem isExtStaticSol_comp_neg {W : ℝ → ℝ} (hW : IsExtStaticSol W) :
    IsExtStaticSol (fun x ↦ W (-x)) := by
  rcases isExtStaticSol_iff.mp hW with ⟨hWc, hode⟩
  refine isExtStaticSol_iff.mpr ⟨hWc.comp contDiff_neg, fun x ↦ ?_⟩
  rw [show deriv (deriv (fun z ↦ W (-z))) x = deriv (deriv W) (-x) by
    rw [funext (deriv_comp_neg hWc)]
    exact (((hWc.differentiable_deriv_two (-x)).hasDerivAt.comp x
      (hasDerivAt_neg x)).neg.deriv).trans (by ring), deriv_comp_neg hWc x,
    show Real.tanh (x / 2) = -Real.tanh ((-x) / 2) by rw [neg_div, Real.tanh_neg, neg_neg]]
  linarith [hode (-x)]

private theorem isExtStaticSol_neg {W : ℝ → ℝ} (hW : IsExtStaticSol W) :
    IsExtStaticSol (fun x ↦ -W x) := by
  rcases isExtStaticSol_iff.mp hW with ⟨hWc, hode⟩
  refine isExtStaticSol_iff.mpr ⟨hWc.neg, fun x ↦ ?_⟩
  have hd1 : ∀ y : ℝ, deriv (fun z ↦ -W z) y = -deriv W y := fun y ↦
    ((hWc.differentiable (by decide) y).hasDerivAt.neg).deriv
  rw [show deriv (deriv (fun z ↦ -W z)) x = -deriv (deriv W) x by
    rw [funext hd1]; exact ((hWc.differentiable_deriv_two x).hasDerivAt.neg).deriv, hd1 x]
  linarith [hode x]

private noncomputable def mechEnergy (W : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv W x ^ 2 / 2 - (1 - W x ^ 2) ^ 2 / 4

private theorem tanh_half_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.tanh (x / 2) :=
  Real.tanh_eq_sinh_div_cosh _ ▸
    div_nonneg (Real.sinh_nonneg_iff.mpr (by linarith)) (Real.cosh_pos _).le

private theorem hasDerivAt_mechEnergy {W : ℝ → ℝ} (hW : IsExtStaticSol W) (x : ℝ) :
    HasDerivAt (mechEnergy W) (Real.tanh (x / 2) * deriv W x ^ 2) x := by
  rcases isExtStaticSol_iff.mp hW with ⟨hWc, hode⟩
  refine ((((hWc.differentiable_deriv_two x).hasDerivAt.fun_pow 2).div_const 2).fun_sub
    ((((hasDerivAt_const x (1 : ℝ)).fun_sub ((hWc.differentiable (by decide)
      x).hasDerivAt.fun_pow 2)).fun_pow 2).div_const 4)).congr_deriv ?_
  have : deriv (deriv W) x = Real.tanh (x / 2) * deriv W x - W x * (1 - W x ^ 2) := by
    linarith [hode x]
  rw [this]; ring

private theorem monotoneOn_mechEnergy_Ici {W : ℝ → ℝ} (hW : IsExtStaticSol W) :
    MonotoneOn (mechEnergy W) (Ici 0) := by
  have hWc := (isExtStaticSol_iff.mp hW).1
  refine monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ))
    (((hWc.continuous_deriv (by norm_num)).pow 2).div_const 2 |>.sub
      (((continuous_const.sub (hWc.continuous.pow 2)).pow 2).div_const 4)).continuousOn
    (fun x _ ↦ (hasDerivAt_mechEnergy hW x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
  rw [interior_Ici, mem_Ioi] at hx; rw [(hasDerivAt_mechEnergy hW x).deriv]
  exact mul_nonneg (tanh_half_nonneg hx.le) (sq_nonneg _)

private theorem exists_lt_of_hasDerivAt_pos {f : ℝ → ℝ} {a t f' : ℝ}
    (hat : a < t) (hf : HasDerivAt f f' t) (hf' : 0 < f') : ∃ y ∈ Ioo a t, f y < f t := by
  obtain ⟨s, ⟨hs1, hs2⟩, hs0⟩ := (((hf.tendsto_slope_zero_left.eventually
    (Ioi_mem_nhds hf')).and (nhdsWithin_le_nhds (Ioi_mem_nhds (sub_neg.mpr hat)))).and
    self_mem_nhdsWithin).exists
  rw [smul_eq_mul] at hs1
  refine ⟨t + s, ⟨by linarith [mem_Ioi.mp hs2], by linarith [mem_Iio.mp hs0]⟩, by_contra fun hle ↦
    absurd hs1 (mul_nonpos_of_nonpos_of_nonneg (inv_lt_zero.mpr (mem_Iio.mp hs0)).le
      (by linarith)).not_gt⟩

private theorem false_of_isExtStaticSol_gt_one {W : ℝ → ℝ} (hW : IsExtStaticSol W)
    {x₀ : ℝ} (hx₀ : 0 ≤ x₀) (hW₀ : 1 < W x₀) (hd₀ : 0 ≤ deriv W x₀) : False := by
  rcases isExtStaticSol_iff.mp hW with ⟨hWc, hode⟩
  have hcontW := hWc.continuous; have hcontD := hWc.continuous_deriv (by norm_num)
  obtain ⟨a, ha_ge, hWa, hda⟩ : ∃ a ≥ x₀, 1 < W a ∧ 0 < deriv W a := by
    rcases lt_or_eq_of_le hd₀ with hd_pos | hd_zero
    · exact ⟨x₀, le_rfl, hW₀, hd_pos⟩
    · have hdd₀ : 0 < deriv (deriv W) x₀ := by
        have : W x₀ * (1 - W x₀ ^ 2) < 0 := by nlinarith
        have := hode x₀; rw [← hd_zero, mul_zero, sub_zero] at this; linarith
      have hW_ev : ∀ᶠ s in 𝓝[>] (0 : ℝ), 1 < W (x₀ + s) := nhdsWithin_le_nhds
        (((hcontW.tendsto x₀).comp (by simpa using
          (tendsto_id (x := 𝓝 (0 : ℝ))).const_add x₀)).eventually (Ioi_mem_nhds hW₀))
      have hD_ev := ((hWc.differentiable_deriv_two
        x₀).hasDerivAt.tendsto_slope_zero_right).eventually (Ioi_mem_nhds hdd₀)
      obtain ⟨s, hsW, hsD, hs⟩ := (hW_ev.and (hD_ev.and self_mem_nhdsWithin)).exists
      rw [smul_eq_mul, ← hd_zero, sub_zero, mul_pos_iff_of_pos_left (inv_pos.mpr hs)] at hsD
      exact ⟨x₀ + s, by linarith, hsW, hsD⟩
  let B : Set ℝ := {x ∈ Ici a | W x ≤ 1 ∨ deriv W x ≤ 0}
  have hB_empty : B = ∅ := by
    by_contra hne; obtain ⟨xb, hxb⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have ht_mem : sInf B ∈ B := (isClosed_Ici.inter ((isClosed_le hcontW continuous_const).union
      (isClosed_le hcontD continuous_const))).csInf_mem ⟨xb, hxb⟩ ⟨a, fun _ hy ↦ hy.1⟩
    set t := sInf B
    have hat : a < t := lt_of_le_of_ne ht_mem.1 fun heq ↦
      ht_mem.2.elim (fun h ↦ by linarith [heq ▸ hWa]) (fun h ↦ by linarith [heq ▸ hda])
    have hIco : ∀ y ∈ Ico a t, 1 < W y ∧ 0 < deriv W y := fun y hy ↦ by_contra fun hbad ↦ by
      rw [not_and_or, not_lt, not_lt] at hbad
      exact (not_le.mpr hy.2) (csInf_le ⟨a, fun _ hy' ↦ hy'.1⟩ ⟨hy.1, hbad⟩)
    have hWt : 1 < W t := lt_of_lt_of_le hWa ((monotoneOn_of_deriv_nonneg (convex_Icc a t)
      hcontW.continuousOn (fun x _ ↦ (hWc.differentiable (by decide) x).differentiableWithinAt)
      fun x hx ↦ by rw [interior_Icc] at hx; exact (hIco x ⟨hx.1.le, hx.2⟩).2.le)
      ⟨le_rfl, hat.le⟩ ⟨hat.le, le_rfl⟩ hat.le)
    have hDt : deriv W t = 0 := ht_mem.2.elim (fun h ↦ absurd h hWt.not_ge) fun h ↦ le_antisymm h
      (ge_of_tendsto (hcontD.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio t)))
        (Filter.eventually_of_mem (Ico_mem_nhdsLT hat) fun y hy ↦ (hIco y hy).2.le))
    have hddt : 0 < deriv (deriv W) t := by
      have := hode t; have : W t * (1 - W t ^ 2) < 0 := by nlinarith
      rw [hDt, mul_zero, sub_zero] at *; linarith
    obtain ⟨y, hy, hDy⟩ := exists_lt_of_hasDerivAt_pos hat
      (hWc.differentiable_deriv_two t).hasDerivAt hddt
    linarith [(hIco y ⟨hy.1.le, hy.2⟩).2]
  have hall : ∀ x ≥ a, 1 < W x ∧ 0 < deriv W x := fun x hx ↦ by_contra fun hbad ↦ by
    rw [not_and_or, not_lt, not_lt] at hbad
    exact absurd (show x ∈ B from ⟨hx, hbad⟩) (by rw [hB_empty]; exact notMem_empty x)
  have hD_mono : MonotoneOn (deriv W) (Ici a) := monotoneOn_of_deriv_nonneg (convex_Ici a)
    hcontD.continuousOn (fun x _ ↦ (hWc.differentiable_deriv_two x).differentiableWithinAt)
    fun x hx ↦ by
      have hx' := mem_Ici.mp (interior_subset hx)
      have : W x * (1 - W x ^ 2) < 0 := by have := (hall x hx').1; nlinarith
      have := mul_nonneg (tanh_half_nonneg (x := x) (by linarith)) (hall x hx').2.le
      linarith [hode x]
  let K : ℝ := 4 + 4 * |mechEnergy W a|; let x₁ : ℝ := a + K / deriv W a
  have hK : 0 < K := by dsimp [K]; positivity
  have hax₁ : a < x₁ := by dsimp [x₁]; linarith [div_pos hK hda]
  have hWx_ge : ∀ x ≥ x₁, K ≤ W x := fun x hx ↦ by
    obtain ⟨ξ, hξ, hs⟩ := exists_hasDerivAt_eq_slope W (deriv W) (hax₁.trans_le hx)
      hcontW.continuousOn (fun y _ ↦ (hWc.differentiable (by decide) y).hasDerivAt)
    have hDξ := hD_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hξ.1.le) hξ.1.le
    rw [eq_div_iff (sub_pos.mpr (hax₁.trans_le hx)).ne'] at hs
    have hmul := mul_le_mul_of_nonneg_left
      (by dsimp [x₁] at hx; linarith : K / deriv W a ≤ x - a) hda.le
    rw [mul_div_cancel₀ _ hda.ne'] at hmul; nlinarith
  have hDx_blow : ∀ x ≥ x₁, W x ^ 2 / 2 ≤ deriv W x := fun x hx ↦ by
    have hWx := hWx_ge x hx; dsimp [K] at hWx
    have hm := monotoneOn_mechEnergy_Ici hW (mem_Ici.mpr (by linarith : (0 : ℝ) ≤ a))
      (mem_Ici.mpr (by linarith : (0 : ℝ) ≤ x)) (by linarith)
    have hme : -(W x / 4) ≤ mechEnergy W a := by
      linarith [abs_nonneg (mechEnergy W a), neg_abs_le (mechEnergy W a)]
    dsimp [mechEnergy] at hm hme
    have habs := sq_le_sq.mp (by
      nlinarith [abs_nonneg (mechEnergy W a), sq_nonneg (W x - 1), mul_nonneg (by
        nlinarith [abs_nonneg (mechEnergy W a)] : 0 ≤ W x ^ 2 - 5) (sq_nonneg (W x))] :
      (W x ^ 2 / 2) ^ 2 ≤ deriv W x ^ 2)
    rwa [abs_of_nonneg (by positivity), abs_of_nonneg (hall x (by linarith)).2.le] at habs
  let x₂ : ℝ := x₁ + 2 / W x₁ + 1
  have hWx₁_pos : 0 < W x₁ := hK.trans_le (hWx_ge x₁ le_rfl)
  have hx₁₂ : x₁ < x₂ := by dsimp [x₂]; linarith [div_pos two_pos hWx₁_pos]
  have hg_diff : ∀ x ∈ Icc x₁ x₂, HasDerivAt (fun y ↦ -(W y)⁻¹) (deriv W x / W x ^ 2) x :=
    fun x hx ↦ ((hWc.differentiable (by decide) x).hasDerivAt.inv
      (zero_lt_one.trans (hall x (by linarith [hx.1])).1).ne').neg.congr_deriv (by ring)
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun y ↦ -(W y)⁻¹)
    (fun x ↦ deriv W x / W x ^ 2) hx₁₂ (fun x hx ↦ (hg_diff x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ hg_diff x (Ioo_subset_Icc_self hx))
  have hhalf : 1 / 2 ≤ deriv W ξ / W ξ ^ 2 :=
    (le_div_iff₀ (sq_pos_of_pos (by linarith [(hall ξ (by linarith [hξ.1])).1]))).mpr
      (by linarith [hDx_blow ξ hξ.1.le])
  rw [eq_div_iff (sub_pos.mpr hx₁₂).ne'] at hslope
  have hdx : (W x₁)⁻¹ < 1 / 2 * (x₂ - x₁) := by dsimp [x₂]; field_simp [hWx₁_pos.ne']; linarith
  nlinarith [inv_pos.mpr (by linarith [(hall x₂ (by linarith)).1] : 0 < W x₂), sub_pos.mpr hx₁₂]

private theorem isExtStaticSol_le_one {W : ℝ → ℝ} (hW : IsExtStaticSol W) (x : ℝ) : W x ≤ 1 := by
  suffices hnn : ∀ (V : ℝ → ℝ), IsExtStaticSol V → ∀ y : ℝ, 0 ≤ y → V y ≤ 1 from
    (le_or_gt 0 x).elim (hnn W hW x) fun hx ↦ by
      simpa using hnn (fun z ↦ W (-z)) (isExtStaticSol_comp_neg hW) (-x) (by linarith)
  intro V hV y hy; by_contra hgt; rw [not_le] at hgt
  rcases le_or_gt 0 (deriv V y) with hd | hd
  · exact false_of_isExtStaticSol_gt_one hV hy hgt hd
  · have hVc := (isExtStaticSol_iff.mp hV).1
    have hrefl : 1 < V 0 → deriv V 0 < 0 → False := fun h0 hd0 ↦
      false_of_isExtStaticSol_gt_one (isExtStaticSol_comp_neg hV) le_rfl (by simpa using h0)
        (by rw [deriv_comp_neg hVc 0, neg_zero]; linarith)
    rcases eq_or_lt_of_le hy with rfl | hy_pos
    · exact hrefl hgt hd
    · obtain ⟨m, hm_mem, hm_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hy⟩
        hVc.continuous.continuousOn
      have hVm : 1 < V m := hgt.trans_le (hm_max ⟨hy, le_rfl⟩)
      rcases eq_or_lt_of_le hm_mem.2 with rfl | hm_lt
      · obtain ⟨z, hz, hVz⟩ := exists_lt_of_hasDerivAt_pos hy_pos
          ((hVc.differentiable (by decide) m).hasDerivAt.neg) (by linarith)
        exact absurd (hm_max ⟨hz.1.le, hz.2.le⟩)
          (neg_lt_neg_iff.mp (by simpa [Pi.neg_apply] using hVz)).not_ge
      · rcases eq_or_lt_of_le hm_mem.1 with rfl | hm_pos
        · exact (le_or_gt 0 (deriv V 0)).elim (false_of_isExtStaticSol_gt_one hV le_rfl hVm)
            (hrefl hVm)
        · exact false_of_isExtStaticSol_gt_one hV hm_mem.1 hVm
            ((hm_max.isLocalMax (Icc_mem_nhds hm_pos hm_lt)).deriv_eq_zero.ge)

/-- Every global exterior static solution `IsExtStaticSol W` satisfies `|W x| ≤ 1` for all `x`. -/
theorem IsExtStaticSol.abs_le_one {W : ℝ → ℝ} (hW : IsExtStaticSol W) (x : ℝ) : |W x| ≤ 1 :=
  abs_le.mpr ⟨by linarith [isExtStaticSol_le_one (isExtStaticSol_neg hW) x],
    isExtStaticSol_le_one hW x⟩

/-- Every global exterior static solution satisfies `W'(x)² / 2 - (1 - W(x)²)² / 4 ≤ 0`. -/
theorem IsExtStaticSol.mechEnergy_nonpos {W : ℝ → ℝ} (hW : IsExtStaticSol W) (x : ℝ) :
    deriv W x ^ 2 / 2 - (1 - W x ^ 2) ^ 2 / 4 ≤ 0 := by
  change mechEnergy W x ≤ 0
  suffices hnn : ∀ (V : ℝ → ℝ), IsExtStaticSol V → ∀ y : ℝ, 0 ≤ y → mechEnergy V y ≤ 0 from
    (le_or_gt 0 x).elim (hnn W hW x) fun hx ↦ by
      have h0 := hnn (fun z ↦ W (-z)) (isExtStaticSol_comp_neg hW) (-x) (by linarith)
      have hd := deriv_comp_neg (isExtStaticSol_iff.mp hW).1 (-x)
      dsimp [mechEnergy] at h0 ⊢; rwa [hd, neg_sq, neg_neg] at h0
  intro V hV x₀ hx₀; by_contra hpos; rw [not_le] at hpos
  let c : ℝ := Real.sqrt (2 * mechEnergy V x₀); have hc : 0 < c := Real.sqrt_pos.mpr (by linarith)
  have hVc := (isExtStaticSol_iff.mp hV).1
  let x₂ : ℝ := x₀ + 3 / c; have hx₀₂ : x₀ < x₂ := by dsimp [x₂]; linarith [div_pos three_pos hc]
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope V (deriv V) hx₀₂ hVc.continuous.continuousOn
    (fun y _ ↦ (hVc.differentiable (by decide) y).hasDerivAt)
  have hD_sq : c ^ 2 ≤ deriv V ξ ^ 2 := by
    have hm := monotoneOn_mechEnergy_Ici hV (mem_Ici.mpr hx₀)
      (mem_Ici.mpr (by linarith [hξ.1])) hξ.1.le
    have : 0 ≤ (1 - V ξ ^ 2) ^ 2 / 4 := by positivity
    dsimp [c, mechEnergy] at hm hpos ⊢; rw [Real.sq_sqrt (by linarith)]; linarith
  have hDξ : c ≤ |deriv V ξ| := (abs_of_pos hc).symm.trans_le (sq_le_sq.mp hD_sq)
  rw [eq_div_iff (sub_pos.mpr hx₀₂).ne'] at hslope
  have hdiff : 3 ≤ |V x₂ - V x₀| := by
    rw [← hslope, abs_mul, abs_of_pos (sub_pos.mpr hx₀₂)]
    have : c * (x₂ - x₀) = 3 := by dsimp [x₂]; field_simp [hc.ne']; ring
    nlinarith
  have hbd : |V x₂ - V x₀| ≤ 2 := (abs_sub_le (V x₂) 0 (V x₀)).trans
    (by rw [sub_zero, zero_sub, abs_neg]; linarith [hV.abs_le_one x₂, hV.abs_le_one x₀])
  linarith

/-- Uniform derivative bound `deriv W x ^ 2 ≤ 1 / 2` for every `IsExtStaticSol W`. -/
theorem IsExtStaticSol.deriv_sq_le_half {W : ℝ → ℝ} (hW : IsExtStaticSol W) (x : ℝ) :
    deriv W x ^ 2 ≤ 1 / 2 := by
  linarith [hW.mechEnergy_nonpos x, sq_one_sub_sq_le_one (hW.abs_le_one x)]

/-- Global integrability of `extEnergyDensity W` for every `IsExtStaticSol W`. -/
theorem IsExtStaticSol.integrable_extEnergyDensity {W : ℝ → ℝ} (hW : IsExtStaticSol W) :
    Integrable (extEnergyDensity W) := by
  refine integrable_inv_extC_sq.mono' (continuous_extEnergyDensity
    ((isExtStaticSol_iff.mp hW).1.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  have := hW.deriv_sq_le_half x; have := sq_one_sub_sq_le_one (hW.abs_le_one x)
  rw [Real.norm_of_nonneg (extEnergyDensity_nonneg _ _), extEnergyDensity_apply,
    div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv]
  nlinarith [inv_nonneg.mpr (sq_nonneg (extC x))]

private theorem sq_sub_one_sq_le_one {t : ℝ} (ht : |t| ≤ 1) : (t ^ 2 - 1) ^ 2 ≤ 1 :=
  (show (t ^ 2 - 1) ^ 2 = (1 - t ^ 2) ^ 2 by ring) ▸ sq_one_sub_sq_le_one ht

private theorem one_add_abs_mul_inv_extC_sq_le {lam y : ℝ}
    (hlam : lam ∈ Ioo (1 / 2 : ℝ) (3 / 2)) :
    (1 + |y|) * (extC (y / lam) ^ 2)⁻¹ ≤ 24 * (extC (y / 2) ^ 2)⁻¹ := by
  have hlpos : 0 < lam := by linarith [hlam.1]
  have hdiv_ge : 2 / 3 * |y| ≤ |y / lam| := by
    rw [abs_div, abs_of_pos hlpos, le_div_iff₀ hlpos]; nlinarith [hlam.2, abs_nonneg y]
  have hexp_inv : Real.exp (-|y| / 2) ≤ (extC (y / 2) ^ 2)⁻¹ := by
    have hcosh : Real.cosh (y / 4) ≤ Real.exp (|y| / 4) := Real.cosh_eq _ ▸ by
      linarith [Real.exp_le_exp.mpr (by linarith [le_abs_self y] : y / 4 ≤ |y| / 4),
        Real.exp_le_exp.mpr (by linarith [neg_le_abs y] : -(y / 4) ≤ |y| / 4)]
    rw [show -|y| / 2 = -(|y| / 2) by ring, Real.exp_neg,
      inv_le_inv₀ (Real.exp_pos _) (sq_pos_of_pos (extC_pos _)), extC_def,
      show (y / 2) / 2 = y / 4 by ring]
    exact (pow_le_pow_left₀ (Real.cosh_pos _).le hcosh 2).trans_eq
      (by rw [sq, ← Real.exp_add]; congr 1; ring)
  have h1 : (1 + |y|) * Real.exp (-|y / lam|) ≤ 6 * Real.exp (-|y| / 2) :=
    (mul_le_mul (by linarith [Real.add_one_le_exp (|y| / 6)] : 1 + |y| ≤ 6 * Real.exp (|y| / 6))
      (Real.exp_le_exp.mpr (by linarith : -|y / lam| ≤ -(2 / 3 * |y|)))
      (Real.exp_pos _).le (by positivity)).trans_eq
      (by rw [mul_assoc, ← Real.exp_add]; congr 2; ring)
  linarith [mul_le_mul_of_nonneg_left (inv_extC_sq_le_four_mul_exp_neg_abs (y / lam))
    (by positivity : 0 ≤ 1 + |y|)]

private noncomputable def virialMain (W : ℝ → ℝ) (x : ℝ) : ℝ :=
  (extC x ^ 2)⁻¹ * ((1 + x * Real.tanh (x / 2)) * deriv W x ^ 2 +
    (x / 2) * Real.tanh (x / 2) * (W x ^ 2 - 1) ^ 2)

private theorem virialMain_apply (W : ℝ → ℝ) (x : ℝ) :
    virialMain W x = (extC x ^ 2)⁻¹ * ((1 + x * Real.tanh (x / 2)) * deriv W x ^ 2 +
      (x / 2) * Real.tanh (x / 2) * (W x ^ 2 - 1) ^ 2) := rfl

private theorem continuous_virialMain {W : ℝ → ℝ} (hW : IsExtStaticSol W) :
    Continuous (virialMain W) := by
  have hWc := (isExtStaticSol_iff.mp hW).1
  have hcW := hWc.continuous; have hcd := hWc.continuous_deriv (by norm_num)
  have hcC : Continuous extC := (contDiff_extC (n := 1)).continuous
  have hth := Real.continuous_tanh.comp (continuous_id.div_const 2)
  rw [funext (virialMain_apply W)]
  fun_prop (disch := intro x; exact pow_ne_zero 2 (extC_pos x).ne')

private theorem integrable_virialMain {W : ℝ → ℝ} (hW : IsExtStaticSol W) :
    Integrable (virialMain W) := by
  refine ((integrable_inv_extC_sq.comp_div two_ne_zero).const_mul 24).mono'
    (continuous_virialMain hW).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  have hth1 := abs_tanh_le_one (x / 2)
  have h1t : |1 + x * Real.tanh (x / 2)| ≤ 1 + |x| := (abs_add_le _ _).trans <| by
    rw [abs_one, abs_mul]; gcongr; exact mul_le_of_le_one_right (abs_nonneg _) hth1
  have h2t : |(x / 2) * Real.tanh (x / 2)| ≤ |x| / 2 := by
    rw [abs_mul, abs_div, abs_two]; exact mul_le_of_le_one_right (by positivity) hth1
  have hinner : |(1 + x * Real.tanh (x / 2)) * deriv W x ^ 2 +
      (x / 2) * Real.tanh (x / 2) * (W x ^ 2 - 1) ^ 2| ≤ 1 + |x| := (abs_add_le _ _).trans <| by
    rw [abs_mul, abs_mul, abs_sq, abs_sq]
    exact (add_le_add (mul_le_mul h1t (hW.deriv_sq_le_half x) (sq_nonneg _) (by positivity))
      (mul_le_mul h2t (sq_sub_one_sq_le_one (hW.abs_le_one x)) (sq_nonneg _)
        (by positivity))).trans (by linarith [abs_nonneg x])
  have hbd := one_add_abs_mul_inv_extC_sq_le (lam := 1) (y := x) ⟨by norm_num, by norm_num⟩
  rw [div_one] at hbd
  rw [virialMain_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
  nlinarith [inv_nonneg.mpr (sq_nonneg (extC x))]

private theorem integrable_virialPot {W : ℝ → ℝ} (hW : IsExtStaticSol W) :
    Integrable (fun x : ℝ ↦ (W x ^ 2 - 1) ^ 2 / (2 * extC x ^ 2)) := by
  have hcW := (isExtStaticSol_iff.mp hW).1.continuous
  have hcC : Continuous extC := (contDiff_extC (n := 1)).continuous
  refine (integrable_inv_extC_sq.const_mul (1 / 2)).mono' (by fun_prop (disch :=
    intro x; exact (mul_pos two_pos (sq_pos_of_pos (extC_pos x))).ne') :
    Continuous fun x : ℝ ↦ (W x ^ 2 - 1) ^ 2 / (2 * extC x ^ 2)).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  have := sq_sub_one_sq_le_one (hW.abs_le_one x)
  rw [Real.norm_of_nonneg (by positivity), div_eq_mul_inv, mul_inv]
  nlinarith [inv_nonneg.mpr (sq_nonneg (extC x))]

private theorem continuous_elastic_div {W : ℝ → ℝ} (hW : IsExtStaticSol W) :
    Continuous (fun x : ℝ ↦ deriv W x ^ 2 / extC x ^ 2) := by
  have hcd := (isExtStaticSol_iff.mp hW).1.continuous_deriv (by norm_num)
  have hcC : Continuous extC := (contDiff_extC (n := 1)).continuous
  fun_prop (disch := intro x; exact pow_ne_zero 2 (extC_pos x).ne')

private theorem integrable_elastic_div {W : ℝ → ℝ} (hW : IsExtStaticSol W) :
    Integrable (fun x : ℝ ↦ deriv W x ^ 2 / extC x ^ 2) :=
  integrable_inv_extC_sq.mono' (continuous_elastic_div hW).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (by positivity), div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr (sq_nonneg _))
        (by linarith [hW.deriv_sq_le_half x]))

/-- Exact scaling derivative formula at `λ = 1` for `W_λ(x) = W(λ x)` (`(4.8)–(4.9)`). -/
theorem hasDerivAt_extStaticEnergy_scale_eq {W : ℝ → ℝ} (hW : IsExtStaticSol W) :
    HasDerivAt (fun lam ↦ extStaticEnergy (fun x ↦ W (lam * x)))
      (Real.pi * ∫ y : ℝ, (extC y ^ 2)⁻¹ * ((1 + y * Real.tanh (y / 2)) * deriv W y ^ 2 +
        (y / 2) * Real.tanh (y / 2) * (W y ^ 2 - 1) ^ 2 - (W y ^ 2 - 1) ^ 2 / 2)) 1 := by
  have hWc := (isExtStaticSol_iff.mp hW).1
  have hcontW := hWc.continuous; have hcontD := hWc.continuous_deriv (by norm_num)
  have hcontC : Continuous extC := (contDiff_extC (n := 1)).continuous
  let F : ℝ → ℝ → ℝ := fun lam y ↦
    (extC (y / lam) ^ 2)⁻¹ * (lam / 2 * deriv W y ^ 2 + (4 * lam)⁻¹ * (1 - W y ^ 2) ^ 2)
  let F' : ℝ → ℝ → ℝ := fun lam y ↦ (extC (y / lam) ^ 2)⁻¹ *
    ((y / lam ^ 2 * Real.tanh (y / (2 * lam))) *
      (lam / 2 * deriv W y ^ 2 + (4 * lam)⁻¹ * (1 - W y ^ 2) ^ 2) +
    (deriv W y ^ 2 / 2 - (4 * lam ^ 2)⁻¹ * (1 - W y ^ 2) ^ 2))
  have hs : Ioo (1 / 2 : ℝ) (3 / 2) ∈ 𝓝 (1 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  have hF_meas : ∀ᶠ lam in 𝓝 (1 : ℝ), AEStronglyMeasurable (F lam) volume :=
    Eventually.mono hs fun lam _ ↦ (by dsimp [F]; fun_prop (disch :=
      intro y; exact pow_ne_zero 2 (extC_pos _).ne') : Continuous (F lam)).aestronglyMeasurable
  have hF_int : Integrable (F 1) volume := (show F 1 = extEnergyDensity W from funext fun y ↦ by
    dsimp [F]; rw [div_one, extEnergyDensity_apply]; ring) ▸ hW.integrable_extEnergyDensity
  have hF'_meas : AEStronglyMeasurable (F' 1) volume := (by dsimp [F']; fun_prop (disch :=
    intro y; exact pow_ne_zero 2 (extC_pos _).ne') : Continuous (F' 1)).aestronglyMeasurable
  have h_bound : ∀ᵐ y ∂volume, ∀ lam ∈ Ioo (1 / 2 : ℝ) (3 / 2),
      ‖F' lam y‖ ≤ 96 * (extC (y / 2) ^ 2)⁻¹ := Eventually.of_forall fun y lam hlam ↦ by
    have hlpos : 0 < lam := by linarith [hlam.1]
    have hdx := hW.deriv_sq_le_half y; have hwx := sq_one_sub_sq_le_one (hW.abs_le_one y)
    have hA : |lam / 2 * deriv W y ^ 2 + (4 * lam)⁻¹ * (1 - W y ^ 2) ^ 2| ≤ 1 := by
      have : (4 * lam)⁻¹ ≤ 1 / 2 := by
        rw [inv_eq_one_div, div_le_iff₀ (by positivity)]; linarith [hlam.1]
      rw [abs_of_nonneg (by positivity)]; nlinarith [hlam.2, sq_nonneg (deriv W y)]
    have hB : |deriv W y ^ 2 / 2 - (4 * lam ^ 2)⁻¹ * (1 - W y ^ 2) ^ 2| ≤ 2 := by
      have : (4 * lam ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [hlam.1])
      have : 0 ≤ (4 * lam ^ 2)⁻¹ * (1 - W y ^ 2) ^ 2 := by positivity
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (deriv W y), sq_nonneg (1 - W y ^ 2)]
    have h_abs1 : |y / lam ^ 2 * Real.tanh (y / (2 * lam))| ≤ 4 * |y| := by
      rw [abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hlpos)]
      refine (mul_le_of_le_one_right (by positivity) (abs_tanh_le_one _)).trans ?_
      have : 1 ≤ 4 * lam ^ 2 := by nlinarith [hlam.1]
      rw [div_le_iff₀ (sq_pos_of_pos hlpos)]; nlinarith [abs_nonneg y]
    have hsub : |y / lam ^ 2 * Real.tanh (y / (2 * lam)) *
        (lam / 2 * deriv W y ^ 2 + (4 * lam)⁻¹ * (1 - W y ^ 2) ^ 2) +
        (deriv W y ^ 2 / 2 - (4 * lam ^ 2)⁻¹ * (1 - W y ^ 2) ^ 2)| ≤ 4 * (1 + |y|) :=
      (abs_add_le _ _).trans <| by
        rw [abs_mul]; linarith [mul_le_mul h_abs1 hA (abs_nonneg _) (by positivity), abs_nonneg y]
    have hC2 : 0 ≤ (extC (y / lam) ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
    rw [Real.norm_eq_abs]; dsimp [F']; rw [abs_mul, abs_of_nonneg hC2]
    linarith [mul_le_mul_of_nonneg_left hsub hC2, one_add_abs_mul_inv_extC_sq_le (y := y) hlam]
  have h_diff : ∀ᵐ y ∂volume, ∀ lam ∈ Ioo (1 / 2 : ℝ) (3 / 2),
      HasDerivAt (fun l ↦ F l y) (F' lam y) lam := Eventually.of_forall fun y lam hlam ↦ by
    have hl0 : lam ≠ 0 := by linarith [hlam.1]
    have hdiv : HasDerivAt (fun l : ℝ ↦ y / l) (-y / lam ^ 2) lam :=
      ((hasDerivAt_const lam y).div (hasDerivAt_id' lam) hl0).congr_deriv (by ring)
    have hCinv : HasDerivAt (fun l ↦ (extC (y / l) ^ 2)⁻¹)
        (y / lam ^ 2 * Real.tanh (y / (2 * lam)) / extC (y / lam) ^ 2) lam :=
      ((hasDerivAt_inv_extC_sq (y / lam)).comp lam hdiv).congr_deriv
        (by rw [show (y / lam) / 2 = y / (2 * lam) by ring]; ring)
    have ha := (((hasDerivAt_id' lam).div_const 2).mul_const (deriv W y ^ 2)).congr_deriv
      (by ring : (1 : ℝ) / 2 * deriv W y ^ 2 = deriv W y ^ 2 / 2)
    have hb : HasDerivAt (fun l : ℝ ↦ (4 * l)⁻¹ * (1 - W y ^ 2) ^ 2)
        (-(4 * lam ^ 2)⁻¹ * (1 - W y ^ 2) ^ 2) lam :=
      ((((hasDerivAt_id' lam).const_mul (4 : ℝ)).fun_inv
        (mul_ne_zero (by norm_num) hl0)).mul_const ((1 - W y ^ 2) ^ 2)).congr_deriv
        (by field_simp [hl0])
    exact (hCinv.fun_mul (ha.fun_add hb)).congr_deriv (by
      dsimp [F, F']; field_simp [hl0, (extC_pos (y / lam)).ne']; ring)
  have hmul := ((hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
    h_bound ((integrable_inv_extC_sq.comp_div two_ne_zero).const_mul 96) h_diff).2).const_mul
    (2 * Real.pi)
  have hev : (fun lam ↦ 2 * Real.pi * ∫ y : ℝ, F lam y) =ᶠ[𝓝 1]
      fun lam ↦ extStaticEnergy (fun x ↦ W (lam * x)) := Eventually.mono hs fun lam hlam ↦ by
    dsimp only; have hlpos : 0 < lam := by linarith [hlam.1]
    have hdens : (fun x : ℝ ↦ extEnergyDensity (fun z ↦ W (lam * z)) x) =
        fun x : ℝ ↦ lam * F lam (lam * x) := funext fun x ↦ by
      have hd : deriv (fun z ↦ W (lam * z)) x = lam * deriv W (lam * x) :=
        (((hWc.differentiable (by decide) (lam * x)).hasDerivAt.comp x
          ((hasDerivAt_id' x).const_mul lam)).deriv).trans (by ring)
      rw [extEnergyDensity_apply, hd]; dsimp [F]; rw [mul_div_cancel_left₀ _ hlpos.ne']
      field_simp [hlpos.ne', (extC_pos x).ne']
    rw [extStaticEnergy_def, hdens, integral_const_mul,
      Measure.integral_comp_mul_left (F lam) lam, smul_eq_mul, abs_of_pos (inv_pos.mpr hlpos)]
    field_simp [hlpos.ne']
  refine (hmul.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  rw [show 2 * Real.pi * ∫ y : ℝ, F' 1 y = Real.pi * (2 * ∫ y : ℝ, F' 1 y) by ring,
    ← integral_const_mul]
  congr 2; ext y; dsimp [F']; simp only [div_one, one_pow, mul_one]; ring

/-- Virial identity `(4.9)` for every exterior static monopole solution `IsExtStaticSol W`. -/
theorem extStaticEnergy_virial_identity {W : ℝ → ℝ} (hW : IsExtStaticSol W) :
    ∫ x : ℝ, (extC x ^ 2)⁻¹ * ((1 + x * Real.tanh (x / 2)) * deriv W x ^ 2 +
      (x / 2) * Real.tanh (x / 2) * (W x ^ 2 - 1) ^ 2) =
      ∫ x : ℝ, (W x ^ 2 - 1) ^ 2 / (2 * extC x ^ 2) := by
  have hWc := (isExtStaticSol_iff.mp hW).1
  have hdiv := (isExtStaticDivSol_iff.mp (isExtStaticSol_iff_isExtStaticDivSol.mp hW)).2
  let Φ : ℝ → ℝ := fun y ↦
    (y * deriv W y) * (deriv W y / extC y ^ 2) - (y / extC y ^ 2) * ((1 - W y ^ 2) ^ 2 / 2)
  have hΦ_deriv : ∀ y : ℝ, HasDerivAt Φ (virialMain W y - (W y ^ 2 - 1) ^ 2 / (2 * extC y ^ 2))
      y := fun y ↦ by
    have hd := hasDerivAt_deriv_div_extC_sq hWc.contDiffAt (W := W) (x := y)
    have h_div : HasDerivAt (fun z ↦ deriv W z / extC z ^ 2)
        (-(1 - W y ^ 2) * W y / extC y ^ 2) y :=
      hd.congr_deriv (by
        have heq := hdiv y; rw [hd.deriv] at heq; rw [eq_neg_of_add_eq_zero_left heq]; ring)
    have h_yC := (hasDerivAt_id' y).fun_mul (hasDerivAt_inv_extC_sq y)
    have h_pot := (((hasDerivAt_const y (1 : ℝ)).fun_sub
      ((hWc.differentiable (by decide) y).hasDerivAt.fun_pow 2)).fun_pow 2).div_const 2
    refine (((((hasDerivAt_id' y).fun_mul (hWc.differentiable_deriv_two
      y).hasDerivAt).fun_mul h_div).fun_sub ((h_yC.congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)).fun_mul h_pot))).congr_deriv ?_
    have : deriv (deriv W) y = Real.tanh (y / 2) * deriv W y - W y * (1 - W y ^ 2) := by
      linarith [(isExtStaticSol_iff.mp hW).2 y]
    rw [virialMain_apply, this]; field_simp [(extC_pos y).ne']; ring
  have hΦ_bound : ∀ y : ℝ, ‖Φ y‖ ≤ 4 * (|y| * Real.exp (-|y|)) := fun y ↦ by
    have hmid : |deriv W y ^ 2 - (1 - W y ^ 2) ^ 2 / 2| ≤ 1 := abs_le.mpr
      ⟨by linarith [hW.deriv_sq_le_half y, sq_one_sub_sq_le_one (hW.abs_le_one y),
        sq_nonneg (deriv W y)], by linarith [hW.deriv_sq_le_half y, sq_nonneg (1 - W y ^ 2)]⟩
    rw [Real.norm_eq_abs, show Φ y = y * (extC y ^ 2)⁻¹ * (deriv W y ^ 2 - (1 - W y ^ 2) ^ 2 / 2)
      by dsimp [Φ]; ring, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg (extC y)))]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (inv_extC_sq_le_four_mul_exp_neg_abs y)
      (abs_nonneg y)) hmid (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have h0_top : Tendsto (fun r : ℝ ↦ 4 * (r * Real.exp (-r))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul 4
  have hzero : ∫ y : ℝ, (virialMain W y - (W y ^ 2 - 1) ^ 2 / (2 * extC y ^ 2)) = 0 := by
    simpa using integral_of_hasDerivAt_of_tendsto hΦ_deriv
      ((integrable_virialMain hW).sub (integrable_virialPot hW))
      (squeeze_zero_norm' (Eventually.of_forall hΦ_bound) (h0_top.comp tendsto_abs_atBot_atTop))
      (squeeze_zero_norm' (Eventually.of_forall hΦ_bound) (h0_top.comp tendsto_abs_atTop_atTop))
  rw [integral_sub (integrable_virialMain hW) (integrable_virialPot hW), sub_eq_zero] at hzero
  simpa [funext (virialMain_apply W)] using hzero

/-- Critical-point scaling derivative `d/dλ E(W_λ)|_{λ=1} = 0` (`(4.8)`) for any
`IsExtStaticSol W`. -/
theorem hasDerivAt_extStaticEnergy_scale_one {W : ℝ → ℝ} (hW : IsExtStaticSol W) :
    HasDerivAt (fun lam ↦ extStaticEnergy (fun x ↦ W (lam * x))) 0 1 := by
  have h := hasDerivAt_extStaticEnergy_scale_eq hW
  rw [show (fun y : ℝ ↦ (extC y ^ 2)⁻¹ * ((1 + y * Real.tanh (y / 2)) * deriv W y ^ 2 +
      (y / 2) * Real.tanh (y / 2) * (W y ^ 2 - 1) ^ 2 - (W y ^ 2 - 1) ^ 2 / 2)) =
      fun y ↦ virialMain W y - (W y ^ 2 - 1) ^ 2 / (2 * extC y ^ 2) from
      funext fun y ↦ by rw [virialMain_apply]; ring,
    integral_sub (integrable_virialMain hW) (integrable_virialPot hW)] at h
  have hv := extStaticEnergy_virial_identity hW
  rw [← funext (virialMain_apply W)] at hv; rwa [hv, sub_self, mul_zero] at h

/-- Derivative evaluation `deriv (fun lam ↦ extStaticEnergy (fun x ↦ W (lam * x))) 1 = 0`. -/
theorem deriv_extStaticEnergy_scale_one {W : ℝ → ℝ} (hW : IsExtStaticSol W) :
    deriv (fun lam ↦ extStaticEnergy (fun x ↦ W (lam * x))) 1 = 0 :=
  (hasDerivAt_extStaticEnergy_scale_one hW).deriv

private theorem mul_tanh_half_pos {x : ℝ} (hx : x ≠ 0) : 0 < x * Real.tanh (x / 2) := by
  have hp : ∀ {t : ℝ}, 0 < t → 0 < t * Real.tanh (t / 2) := fun ht ↦ mul_pos ht <|
    Real.tanh_eq_sinh_div_cosh _ ▸ div_pos (Real.sinh_pos_iff.mpr (by linarith)) (Real.cosh_pos _)
  exact (lt_or_gt_of_ne hx).elim (fun h ↦ by
    simpa [neg_div, Real.tanh_neg] using hp (neg_pos.mpr h)) hp

private theorem virialRem_eq (W : ℝ → ℝ) (x : ℝ) :
    virialMain W x - deriv W x ^ 2 / extC x ^ 2 = (extC x ^ 2)⁻¹ *
      (x * Real.tanh (x / 2) * deriv W x ^ 2 + x * Real.tanh (x / 2) / 2 * (W x ^ 2 - 1) ^ 2) := by
  rw [virialMain_apply]; ring

private theorem virialRem_nonneg (W : ℝ → ℝ) (x : ℝ) :
    0 ≤ virialMain W x - deriv W x ^ 2 / extC x ^ 2 := by
  have : 0 ≤ x * Real.tanh (x / 2) :=
    (eq_or_ne x 0).elim (fun h ↦ by simp [h]) fun hx ↦ (mul_tanh_half_pos hx).le
  rw [virialRem_eq]; positivity

private theorem two_mul_virial_parts (W : ℝ → ℝ) :
    (∫ x : ℝ, deriv W x ^ 2 / extC x ^ 2 = 2 * ∫ x : ℝ, deriv W x ^ 2 / (2 * extC x ^ 2)) ∧
      (∫ x : ℝ, (W x ^ 2 - 1) ^ 2 / (2 * extC x ^ 2) =
        2 * ∫ x : ℝ, (1 - W x ^ 2) ^ 2 / (4 * extC x ^ 2)) :=
  ⟨by rw [← integral_const_mul]; congr 1; ext x; ring,
    by rw [← integral_const_mul]; congr 1; ext x; ring⟩

/-- Energy partition inequality: potential energy dominates elastic energy for every
`IsExtStaticSol W` (`(4.10)`). -/
theorem IsExtStaticSol.integral_elastic_le_potential {W : ℝ → ℝ} (hW : IsExtStaticSol W) :
    ∫ x : ℝ, deriv W x ^ 2 / (2 * extC x ^ 2) ≤
      ∫ x : ℝ, (1 - W x ^ 2) ^ 2 / (4 * extC x ^ 2) := by
  have hI : (∫ x : ℝ, deriv W x ^ 2 / extC x ^ 2) ≤ ∫ x : ℝ, virialMain W x :=
    integral_mono (integrable_elastic_div hW) (integrable_virialMain hW)
      fun x ↦ sub_nonneg.mp (virialRem_nonneg W x)
  rw [funext (virialMain_apply W), extStaticEnergy_virial_identity hW] at hI
  linarith [two_mul_virial_parts W]

/-- Strict potential-over-elastic energy domination for every non-vacuum exterior static solution
`IsExtStaticSol W` (`(4.10)`). -/
theorem IsExtStaticSol.integral_elastic_lt_potential {W : ℝ → ℝ} (hW : IsExtStaticSol W)
    (hne : ∃ x : ℝ, W x ^ 2 ≠ 1) :
    ∫ x : ℝ, deriv W x ^ 2 / (2 * extC x ^ 2) <
      ∫ x : ℝ, (1 - W x ^ 2) ^ 2 / (4 * extC x ^ 2) := by
  let rem : ℝ → ℝ := fun x ↦ virialMain W x - deriv W x ^ 2 / extC x ^ 2
  have hrem_int : Integrable rem := (integrable_virialMain hW).sub (integrable_elastic_div hW)
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨x₁, hx₁_ne, hx₁_w⟩ : ∃ x₁ : ℝ, x₁ ≠ 0 ∧ W x₁ ^ 2 ≠ 1 := (ne_or_eq x₀ 0).elim
    (fun hx ↦ ⟨x₀, hx, hx₀⟩) fun hx ↦ by
      obtain ⟨ε, hε, hm⟩ := Metric.eventually_nhds_iff.mp
        (((isExtStaticSol_iff.mp hW).1.continuous.pow 2).continuousAt.eventually
          (isOpen_ne.mem_nhds (hx ▸ hx₀)))
      exact ⟨ε / 2, by linarith,
        hm (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith)⟩
  have hrem_pos : 0 < rem x₁ := by
    dsimp [rem]; rw [virialRem_eq]
    have := mul_nonneg (mul_tanh_half_pos hx₁_ne).le (sq_nonneg (deriv W x₁))
    have := mul_pos (half_pos (mul_tanh_half_pos hx₁_ne)) (sq_pos_iff.mpr (sub_ne_zero.mpr hx₁_w))
    exact mul_pos (inv_pos.mpr (sq_pos_of_pos (extC_pos x₁))) (by linarith)
  obtain ⟨ε, hε, hmem⟩ := Metric.eventually_nhds_iff.mp
    (((continuous_virialMain hW).sub (continuous_elastic_div hW)).continuousAt.eventually
      (Ioi_mem_nhds hrem_pos))
  have hint_pos : 0 < ∫ x : ℝ, rem x :=
    (integral_pos_iff_support_of_nonneg (virialRem_nonneg W) hrem_int).mpr <|
      (by rw [Real.volume_ball]; exact ENNReal.ofReal_pos.mpr (mul_pos two_pos hε) :
        0 < volume (Metric.ball x₁ ε)).trans_le (measure_mono fun x hx ↦ ne_of_gt (hmem hx))
  have hsum : (∫ x : ℝ, deriv W x ^ 2 / extC x ^ 2) + ∫ x : ℝ, rem x =
      ∫ x : ℝ, (W x ^ 2 - 1) ^ 2 / (2 * extC x ^ 2) :=
    (integral_add (integrable_elastic_div hW) hrem_int).symm.trans <| by
      simpa [rem, funext (virialMain_apply W)] using extStaticEnergy_virial_identity hW
  linarith [two_mul_virial_parts W]

/-- Energy partition `(4.10)` for `extW1`: potential energy `8 / 15` strictly exceeds elastic
energy `4 / 15`. -/
theorem integral_extW1_elastic_lt_potential :
    ∫ x : ℝ, deriv extW1 x ^ 2 / (2 * extC x ^ 2) <
      ∫ x : ℝ, (extW1 x ^ 2 - 1) ^ 2 / (4 * extC x ^ 2) := by
  rw [integral_extW1_elastic, integral_extW1_potential]; norm_num

/-- Energy partition `(4.10)` for `extW2`: potential energy strictly exceeds elastic energy. -/
theorem integral_extW2_elastic_lt_potential :
    ∫ x : ℝ, deriv extW2 x ^ 2 / (2 * extC x ^ 2) <
      ∫ x : ℝ, (extW2 x ^ 2 - 1) ^ 2 / (4 * extC x ^ 2) := by
  simpa only [show ∀ x : ℝ, (1 - extW2 x ^ 2) ^ 2 = (extW2 x ^ 2 - 1) ^ 2 from fun _ ↦ by ring]
    using isExtStaticSol_extW2.integral_elastic_lt_potential ⟨0, by
      rw [extW2_zero, canonicalHeight_def]
      nlinarith [show (0 : ℝ) < 1 / (3 + Real.sqrt 6) by positivity,
        show 1 / (3 + Real.sqrt 6) < 1 from (div_lt_one (by positivity)).mpr
          (by linarith [Real.sqrt_nonneg 6])]⟩

end VirialIdentity
end Papers.arxiv_2012_12452
