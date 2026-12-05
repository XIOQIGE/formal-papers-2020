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

public import Papers.arxiv_2012_12452.StaticDefs

import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.SpecialFunctions.Artanh

/-!
# Analytic and Integral Helpers for Closed-Form Monopole Solutions

Shared internal lemmas for rational-`cosh` ODE verification, logarithmic zero-locus solutions,
improper derivative integrability, and inverse-square singular energy divergence under standard Lean
axioms.

## Main declarations
`sqrt6_eq_mul`, `sqrt2_bounds`, `sqrt3_bounds`, `sqrt6_bounds`, `ratCosh`, `contDiffOn_ratCosh`,
`contDiff_ratCosh`, `hasDerivAt_ratCosh`, `ratCosh_ext_ode`, `ratCosh_int_ode`,
`tendsto_ratCosh_of_tendsto_cosh`, `two_mul_cosh_eq_add_inv_iff`,
`tendsto_abs_ratCosh_nhdsNE_atTop`, `integrableOn_Iic_deriv_of_nonneg'`,
`integrable_and_integral_of_hasDerivAt_of_nonneg`, `setLIntegral_eq_top_of_inv_sq_right`,
`setLIntegral_eq_top_of_inv_sq_left`, `one_sub_extW1_sq`.

## Source correspondence & errata
`black-hole-ym.tex` (`arXiv:2012.12452`): Section 3,
`\label{3.1}`, `\label{3.2}`, `\label{3.4}`–`\label{3.7}`, `\label{3.10}`–`\label{3.16}`.
Source discrepancies: None.
-/

public section
namespace Papers.arxiv_2012_12452

open MeasureTheory Set Filter
open scoped ENNReal Topology

/-- Factorization `√6 = √2 · √3`. -/
theorem sqrt6_eq_mul : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

/-- Two-decimal enclosure `1.41 < √2 < 1.42`. -/
theorem sqrt2_bounds : 141 / 100 < Real.sqrt 2 ∧ Real.sqrt 2 < 142 / 100 :=
  ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num,
   by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩

/-- Two-decimal enclosure `1.73 < √3 < 1.74`. -/
theorem sqrt3_bounds : 173 / 100 < Real.sqrt 3 ∧ Real.sqrt 3 < 174 / 100 :=
  ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num,
   by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩

/-- Two-decimal enclosure `2.44 < √6 < 2.45`. -/
theorem sqrt6_bounds : 244 / 100 < Real.sqrt 6 ∧ Real.sqrt 6 < 245 / 100 :=
  ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num,
   by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩

/-- Rational `cosh` profile `(2 cosh x + A) / (2 cosh x + B)`. -/
noncomputable def ratCosh (A B x : ℝ) : ℝ :=
  (2 * Real.cosh x + A) / (2 * Real.cosh x + B)

theorem ratCosh_def (A B : ℝ) :
    ratCosh A B = fun x ↦ (2 * Real.cosh x + A) / (2 * Real.cosh x + B) := by rfl

@[simp, grind =] theorem ratCosh_apply (A B x : ℝ) :
    ratCosh A B x = (2 * Real.cosh x + A) / (2 * Real.cosh x + B) := by rfl

/-- `C^n` smoothness of `ratCosh A B` away from denominator zeros. -/
theorem contDiffOn_ratCosh {n : WithTop ℕ∞} (A B : ℝ) :
    ContDiffOn ℝ n (ratCosh A B) {x | 2 * Real.cosh x + B ≠ 0} :=
  ((Real.contDiff_cosh.const_smul (2 : ℝ)).add contDiff_const).contDiffOn.div
    (((Real.contDiff_cosh.const_smul (2 : ℝ)).add contDiff_const).contDiffOn) fun _ hx ↦ hx

/-- Global `C^n` smoothness of `ratCosh A B` when `2 cosh x + B ≠ 0` everywhere. -/
theorem contDiff_ratCosh {n : WithTop ℕ∞} {A B : ℝ}
    (hB : ∀ x : ℝ, 2 * Real.cosh x + B ≠ 0) : ContDiff ℝ n (ratCosh A B) :=
  ((Real.contDiff_cosh.const_smul (2 : ℝ)).add contDiff_const).div
    ((Real.contDiff_cosh.const_smul (2 : ℝ)).add contDiff_const) hB

/-- First derivative of `ratCosh A B` where `2 cosh x + B ≠ 0`. -/
theorem hasDerivAt_ratCosh {A B x : ℝ} (hB : 2 * Real.cosh x + B ≠ 0) :
    HasDerivAt (ratCosh A B) (2 * (B - A) * Real.sinh x / (2 * Real.cosh x + B) ^ 2) x := by
  have hn : HasDerivAt (fun y ↦ 2 * Real.cosh y + A) (2 * Real.sinh x) x :=
    ((Real.hasDerivAt_cosh x).const_mul 2).add_const A
  have hd : HasDerivAt (fun y ↦ 2 * Real.cosh y + B) (2 * Real.sinh x) x :=
    ((Real.hasDerivAt_cosh x).const_mul 2).add_const B
  refine (hn.fun_div hd hB).congr_deriv ?_
  ring

private theorem hasDerivAt_deriv_ratCosh {A B x : ℝ} (hB : 2 * Real.cosh x + B ≠ 0) :
    HasDerivAt (deriv (ratCosh A B))
      (2 * (B - A) * (-2 * Real.cosh x ^ 2 + B * Real.cosh x + 4) /
        (2 * Real.cosh x + B) ^ 3) x := by
  have hopen : IsOpen {y : ℝ | 2 * Real.cosh y + B ≠ 0} :=
    isOpen_ne_fun ((continuous_const.mul Real.continuous_cosh).add continuous_const)
      continuous_const
  have hev : deriv (ratCosh A B) =ᶠ[𝓝 x]
      fun y ↦ 2 * (B - A) * Real.sinh y / (2 * Real.cosh y + B) ^ 2 := by
    filter_upwards [hopen.mem_nhds hB] with y hy
    exact (hasDerivAt_ratCosh hy).deriv
  have hn : HasDerivAt (fun y ↦ 2 * (B - A) * Real.sinh y) (2 * (B - A) * Real.cosh x) x :=
    (Real.hasDerivAt_sinh x).const_mul (2 * (B - A))
  have hd : HasDerivAt (fun y ↦ (2 * Real.cosh y + B) ^ 2)
      (2 * (2 * Real.cosh x + B) * (2 * Real.sinh x)) x := by
    simpa using (((Real.hasDerivAt_cosh x).const_mul 2).add_const B).fun_pow 2
  refine ((hn.fun_div hd (pow_ne_zero 2 hB)).congr_deriv ?_).congr_of_eventuallyEq hev
  have hcs : Real.sinh x ^ 2 = Real.cosh x ^ 2 - 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq x]
  field_simp [hB]; rw [hcs]; ring

private theorem tanh_half_mul_sinh (x : ℝ) :
    Real.tanh (x / 2) * Real.sinh x = Real.cosh x - 1 := by
  have hs : Real.sinh x = 2 * Real.sinh (x / 2) * Real.cosh (x / 2) := by
    calc Real.sinh x = Real.sinh (x / 2 + x / 2) := by rw [add_halves]
      _ = 2 * Real.sinh (x / 2) * Real.cosh (x / 2) := by rw [Real.sinh_add]; ring
  have hc : Real.cosh x - 1 = 2 * Real.sinh (x / 2) ^ 2 := by
    calc Real.cosh x - 1 = Real.cosh (x / 2 + x / 2) - 1 := by rw [add_halves]
      _ = 2 * Real.sinh (x / 2) ^ 2 := by
        rw [Real.cosh_add]; linarith [Real.cosh_sq_sub_sinh_sq (x / 2)]
  rw [Real.tanh_eq_sinh_div_cosh, hs, hc]
  field_simp [(Real.cosh_pos (x / 2)).ne']

private theorem inv_tanh_half_mul_sinh {x : ℝ} (hx : x ≠ 0) :
    (Real.tanh (x / 2))⁻¹ * Real.sinh x = Real.cosh x + 1 := by
  have hs : Real.sinh x = 2 * Real.sinh (x / 2) * Real.cosh (x / 2) := by
    calc Real.sinh x = Real.sinh (x / 2 + x / 2) := by rw [add_halves]
      _ = 2 * Real.sinh (x / 2) * Real.cosh (x / 2) := by rw [Real.sinh_add]; ring
  have hc : Real.cosh x + 1 = 2 * Real.cosh (x / 2) ^ 2 := by
    calc Real.cosh x + 1 = Real.cosh (x / 2 + x / 2) + 1 := by rw [add_halves]
      _ = 2 * Real.cosh (x / 2) ^ 2 := by
        rw [Real.cosh_add]; linarith [Real.cosh_sq_sub_sinh_sq (x / 2)]
  have hs0 : Real.sinh (x / 2) ≠ 0 :=
    Real.sinh_ne_zero.mpr (div_ne_zero hx two_ne_zero)
  rw [Real.tanh_eq_sinh_div_cosh, inv_div, hs, hc]
  field_simp [hs0]

/-- Algebraic criterion for `ratCosh A B` to solve the exterior static monopole ODE. -/
theorem ratCosh_ext_ode {A B x : ℝ} (h1 : 6 * A + 2 * B + 4 = 0)
    (h2 : A ^ 2 + A * B + 2 * B + 8 = 0) (hB : 2 * Real.cosh x + B ≠ 0) :
    deriv (deriv (ratCosh A B)) x - Real.tanh (x / 2) * deriv (ratCosh A B) x +
      ratCosh A B x * (1 - ratCosh A B x ^ 2) = 0 := by
  rw [(hasDerivAt_deriv_ratCosh hB).deriv, (hasDerivAt_ratCosh hB).deriv,
    show Real.tanh (x / 2) * (2 * (B - A) * Real.sinh x / (2 * Real.cosh x + B) ^ 2) =
      2 * (B - A) * (Real.tanh (x / 2) * Real.sinh x) / (2 * Real.cosh x + B) ^ 2 by ring,
    tanh_half_mul_sinh, ratCosh_apply]
  field_simp [hB]
  linear_combination (B - A) * Real.cosh x * h1 + (B - A) * h2

/-- Algebraic criterion for `ratCosh A B` to solve the interior static monopole ODE. -/
theorem ratCosh_int_ode {A B x : ℝ} (h1 : 6 * A + 2 * B - 4 = 0)
    (h2 : A ^ 2 + A * B - 2 * B + 8 = 0) (hx : x ≠ 0) (hB : 2 * Real.cosh x + B ≠ 0) :
    deriv (deriv (ratCosh A B)) x - (Real.tanh (x / 2))⁻¹ * deriv (ratCosh A B) x +
      ratCosh A B x * (1 - ratCosh A B x ^ 2) = 0 := by
  rw [(hasDerivAt_deriv_ratCosh hB).deriv, (hasDerivAt_ratCosh hB).deriv,
    show (Real.tanh (x / 2))⁻¹ * (2 * (B - A) * Real.sinh x / (2 * Real.cosh x + B) ^ 2) =
      2 * (B - A) * ((Real.tanh (x / 2))⁻¹ * Real.sinh x) / (2 * Real.cosh x + B) ^ 2 by ring,
    inv_tanh_half_mul_sinh hx, ratCosh_apply]
  field_simp [hB]
  linear_combination (B - A) * Real.cosh x * h1 + (B - A) * h2

/-- Asymptotic limit `ratCosh A B x → 1` along any filter where `cosh x → ∞`. -/
theorem tendsto_ratCosh_of_tendsto_cosh {A B : ℝ} {l : Filter ℝ}
    (hc : Tendsto Real.cosh l atTop) : Tendsto (ratCosh A B) l (𝓝 1) := by
  have h2c : Tendsto (fun x ↦ (2 * Real.cosh x)⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (hc.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have hlim : Tendsto (fun x ↦ (1 + A * (2 * Real.cosh x)⁻¹) / (1 + B * (2 * Real.cosh x)⁻¹))
      l (𝓝 ((1 + A * 0) / (1 + B * 0))) :=
    ((tendsto_const_nhds.add (h2c.const_mul A)).div
      (tendsto_const_nhds.add (h2c.const_mul B)) (by norm_num))
  rw [show (1 + A * (0 : ℝ)) / (1 + B * 0) = 1 by norm_num] at hlim
  refine hlim.congr' (Eventually.of_forall fun x ↦ ?_)
  rw [ratCosh_apply]
  have hne : 2 * Real.cosh x ≠ 0 := mul_ne_zero two_ne_zero (Real.cosh_pos x).ne'
  field_simp [hne]

/-- Exact logarithmic roots of `2 cosh x = u + u⁻¹` for `u > 0`. -/
theorem two_mul_cosh_eq_add_inv_iff {u : ℝ} (hu : 0 < u) {x : ℝ} :
    2 * Real.cosh x = u + u⁻¹ ↔ x = Real.log u ∨ x = -Real.log u := by
  have he : 0 < Real.exp x := Real.exp_pos x
  rw [Real.cosh_eq, Real.exp_neg]
  have hid : u * Real.exp x * (Real.exp x + (Real.exp x)⁻¹ - (u + u⁻¹)) =
      u * ((Real.exp x - u) * (Real.exp x - u⁻¹)) := by
    field_simp [he.ne', hu.ne']; ring
  have halg : Real.exp x + (Real.exp x)⁻¹ = u + u⁻¹ ↔
      (Real.exp x - u) * (Real.exp x - u⁻¹) = 0 := by
    rw [← sub_eq_zero,
      ← mul_right_inj' (mul_ne_zero hu.ne' he.ne'), mul_zero, hid,
      mul_eq_zero_iff_left hu.ne']
  rw [show 2 * ((Real.exp x + (Real.exp x)⁻¹) / 2) = Real.exp x + (Real.exp x)⁻¹ by ring,
    halg, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  have h1 : Real.exp x = u ↔ x = Real.log u :=
    ⟨fun h ↦ by rw [← h, Real.log_exp], fun h ↦ by rw [h, Real.exp_log hu]⟩
  have h2 : Real.exp x = u⁻¹ ↔ x = -Real.log u :=
    ⟨fun h ↦ by rw [← Real.log_inv, ← h, Real.log_exp],
     fun h ↦ by rw [h, Real.exp_neg, Real.exp_log hu]⟩
  exact or_congr h1 h2

/-- Pole divergence `|ratCosh A B x| → +∞` at a simple denominator zero `2 cosh x₀ + B = 0`. -/
theorem tendsto_abs_ratCosh_nhdsNE_atTop {A B x₀ : ℝ} (hAB : A ≠ B)
    (h0 : 2 * Real.cosh x₀ + B = 0)
    (hiso : ∀ᶠ x in 𝓝[≠] x₀, 2 * Real.cosh x + B ≠ 0) :
    Tendsto (fun x ↦ |ratCosh A B x|) (𝓝[≠] x₀) atTop := by
  have hnum_cont : ContinuousAt (fun x ↦ |2 * Real.cosh x + A|) x₀ :=
    (((continuous_const.mul Real.continuous_cosh).add continuous_const).abs).continuousAt
  have hnum_val : |2 * Real.cosh x₀ + A| = |A - B| := by
    congr 1; linarith
  have hnum : Tendsto (fun x ↦ |2 * Real.cosh x + A|) (𝓝[≠] x₀) (𝓝 |A - B|) :=
    hnum_val ▸ hnum_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hden0 : Tendsto (fun x ↦ |2 * Real.cosh x + B|) (𝓝[≠] x₀) (𝓝 0) := by
    have hc : ContinuousAt (fun x ↦ |2 * Real.cosh x + B|) x₀ :=
      (((continuous_const.mul Real.continuous_cosh).add continuous_const).abs).continuousAt
    simpa [h0] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hden_pos : Tendsto (fun x ↦ |2 * Real.cosh x + B|) (𝓝[≠] x₀) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hden0, hiso.mono fun x hx ↦ abs_pos.mpr hx⟩
  have hinv : Tendsto (fun x ↦ |2 * Real.cosh x + B|⁻¹) (𝓝[≠] x₀) atTop :=
    tendsto_inv_nhdsGT_zero.comp hden_pos
  have hprod := Tendsto.pos_mul_atTop (abs_pos.mpr (sub_ne_zero.mpr hAB)) hnum hinv
  refine hprod.congr (fun x ↦ ?_)
  rw [ratCosh_apply, abs_div, div_eq_mul_inv]

/-- Left-half-line integrability of a nonnegative derivative from its `-∞` limit. -/
theorem integrableOn_Iic_deriv_of_nonneg' {g g' : ℝ → ℝ} {a m : ℝ}
    (hderiv : ∀ x ∈ Iic a, HasDerivAt g (g' x) x) (hpos : ∀ x ∈ Iic a, 0 ≤ g' x)
    (hg : Tendsto g atBot (𝓝 m)) : IntegrableOn g' (Iic a) := by
  have hd_neg : ∀ x ∈ Ici (-a), HasDerivAt (fun y ↦ -g (-y)) (g' (-x)) x := fun x hx ↦ by
    have hx' : -x ≤ a := by linarith [mem_Ici.mp hx]
    exact ((hderiv (-x) hx').comp x (hasDerivAt_neg' x)).neg.congr_deriv (by ring)
  have hIoi : IntegrableOn (fun x ↦ g' (-x)) (Ioi (-a)) :=
    integrableOn_Ioi_deriv_of_nonneg' hd_neg
      (fun x hx ↦ hpos (-x) (mem_Iic.mpr (by linarith [mem_Ioi.mp hx])))
      ((hg.comp tendsto_neg_atTop_atBot).neg)
  have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Ioi (-a)) (f := fun x ↦ g' (-x))
  have hpre : (⇑(MeasurableEquiv.neg ℝ) ⁻¹' Ioi (-a)) = Iio a := by ext x; simp
  have hIio : IntegrableOn (fun x ↦ g' (- -x)) (Iio a) := by rw [← hpre]; exact hmp.mpr hIoi
  exact (hIio.congr_fun (fun x _ ↦ by rw [neg_neg]) measurableSet_Iio).congr_set_ae
    Iio_ae_eq_Iic.symm

/-- Global integrability and fundamental theorem evaluation for nonnegative derivatives on `ℝ`. -/
theorem integrable_and_integral_of_hasDerivAt_of_nonneg {g g' : ℝ → ℝ} {m n : ℝ}
    (hderiv : ∀ x : ℝ, HasDerivAt g (g' x) x) (hpos : ∀ x : ℝ, 0 ≤ g' x)
    (hbot : Tendsto g atBot (𝓝 m)) (htop : Tendsto g atTop (𝓝 n)) :
    Integrable g' ∧ ∫ x : ℝ, g' x = n - m := by
  have hIic : IntegrableOn g' (Iic 0) :=
    integrableOn_Iic_deriv_of_nonneg' (fun x _ ↦ hderiv x) (fun x _ ↦ hpos x) hbot
  have hIoi : IntegrableOn g' (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun x _ ↦ hderiv x) (fun x _ ↦ hpos x) htop
  have hint : Integrable g' := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]; exact hIic.union hIoi
  exact ⟨hint, integral_of_hasDerivAt_of_tendsto hderiv hint hbot htop⟩

/-- Right-sided inverse-square blowup criterion yielding infinite Lebesgue integral. -/
theorem setLIntegral_eq_top_of_inv_sq_right {f : ℝ → ℝ} {s : Set ℝ} {x₀ δ c : ℝ}
    (hc : 0 < c) (hδ : 0 < δ) (hs : Ioo x₀ (x₀ + δ) ⊆ s)
    (hf : ∀ x ∈ Ioo x₀ (x₀ + δ), c / (x - x₀) ^ 2 ≤ f x) :
    ∫⁻ x in s, ENNReal.ofReal (f x) = ⊤ := by
  by_contra hne
  have hr : (∫⁻ x in s, ENNReal.ofReal (f x)) < ⊤ := lt_top_iff_ne_top.mpr hne
  let K : ℝ := (∫⁻ x in s, ENNReal.ofReal (f x)).toReal + 1
  have hK : 0 < K := by positivity
  let ε : ℝ := min (δ / 2) (c / (K + c / δ))
  have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
  have hεδ : ε < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hK_le : K ≤ c * (ε⁻¹ - δ⁻¹) := by
    have hden : 0 < K + c / δ := by positivity
    have hmul1 : ε * (K + c / δ) ≤ c := (le_div_iff₀ hden).mp (min_le_right _ _)
    have h1 : K + c / δ ≤ c / ε := (le_div_iff₀ hε0).mpr (by linarith)
    calc K = (K + c / δ) - c / δ := by ring
      _ ≤ c / ε - c / δ := sub_le_sub_right h1 _
      _ = c * (ε⁻¹ - δ⁻¹) := by ring
  have hd : ∀ y ∈ Icc (x₀ + ε) (x₀ + δ),
      HasDerivAt (fun t ↦ -c * (t - x₀)⁻¹) (c / (y - x₀) ^ 2) y := fun y hy ↦ by
    have hpos : 0 < y - x₀ := by linarith [hy.1]
    refine ((((hasDerivAt_id' y).sub_const x₀).inv hpos.ne').const_mul (-c)).congr_deriv ?_
    field_simp [hpos.ne']
  have hcont : ContinuousOn (fun y ↦ c / (y - x₀) ^ 2) (Icc (x₀ + ε) (x₀ + δ)) :=
    continuousOn_const.div ((continuousOn_id.sub continuousOn_const).pow 2) fun y hy ↦
      pow_ne_zero 2 (by linarith [hy.1])
  have hint : IntegrableOn (fun y ↦ c / (y - x₀) ^ 2) (Ioo (x₀ + ε) (x₀ + δ)) :=
    hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hftc : ∫ y in Ioo (x₀ + ε) (x₀ + δ), c / (y - x₀) ^ 2 = c * (ε⁻¹ - δ⁻¹) := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : x₀ + ε ≤ x₀ + δ),
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith)
        (fun y hy ↦ (hd y hy).continuousAt.continuousWithinAt)
        (fun y hy ↦ hd y (Ioo_subset_Icc_self hy))
        (hcont.intervalIntegrable_of_Icc (by linarith))]
    ring
  have hlint : ENNReal.ofReal (c * (ε⁻¹ - δ⁻¹)) ≤ ∫⁻ x in s, ENNReal.ofReal (f x) := by
    rw [← hftc, ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun x ↦ by positivity)]
    exact (setLIntegral_mono' measurableSet_Ioo fun x hx ↦
      ENNReal.ofReal_le_ofReal (hf x ⟨by linarith [hx.1], hx.2⟩)).trans
      (lintegral_mono_set ((Ioo_subset_Ioo_left (by linarith)).trans hs))
  have hrK : (∫⁻ x in s, ENNReal.ofReal (f x)) < ENNReal.ofReal K := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hr.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff hK).mpr (by dsimp [K]; linarith)
  exact lt_irrefl _ (hrK.trans_le ((ENNReal.ofReal_le_ofReal hK_le).trans hlint))

/-- Left-sided inverse-square blowup criterion yielding infinite Lebesgue integral. -/
theorem setLIntegral_eq_top_of_inv_sq_left {f : ℝ → ℝ} {s : Set ℝ} {x₀ δ c : ℝ}
    (hc : 0 < c) (hδ : 0 < δ) (hs : Ioo (x₀ - δ) x₀ ⊆ s)
    (hf : ∀ x ∈ Ioo (x₀ - δ) x₀, c / (x₀ - x) ^ 2 ≤ f x) :
    ∫⁻ x in s, ENNReal.ofReal (f x) = ⊤ := by
  have hmp : ∫⁻ x in (fun y ↦ -y) ⁻¹' s, ENNReal.ofReal (f (-x)) =
      ∫⁻ x in s, ENNReal.ofReal (f x) :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding (fun x ↦ ENNReal.ofReal (f x)) s
  rw [← hmp]
  refine setLIntegral_eq_top_of_inv_sq_right hc hδ (x₀ := -x₀) (δ := δ) ?_ ?_
  · intro x hx
    change -x ∈ s
    exact hs ⟨by linarith [hx.2], by linarith [hx.1]⟩
  · intro x hx
    have h1 := hf (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
    simpa [sub_neg_eq_add, add_comm] using h1

/-- Hyperbolic identity `1 - W₁(x)² = C(x)⁻²`. -/
theorem one_sub_extW1_sq (x : ℝ) : 1 - extW1 x ^ 2 = (extC x ^ 2)⁻¹ := by
  rw [extW1_apply, Real.one_sub_tanh_sq, extC_def, one_div]

end Papers.arxiv_2012_12452
