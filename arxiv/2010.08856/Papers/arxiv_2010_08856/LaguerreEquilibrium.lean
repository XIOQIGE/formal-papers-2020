/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swapnil Yadav, Kazi Alam, K. A. Muttalib,
   Dong Wang, "Nonmonotonic confining potential and eigenvalue density transition for
   generalized random matrix model", arXiv:2010.08856 (v1), https://arxiv.org/abs/2010.08856v1,
   DOI: https://doi.org/10.1103/PhysRevE.103.042137. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2010_08856.Defs
public import Papers.arxiv_2010_08856.JoukowskyContours
public import TauCeti.Probability.Distributions.MarchenkoPastur.Basic

import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Laguerre $\beta$-Ensemble Equilibrium Density and Euler--Lagrange Proof

Appendix A.1 (`betaensembles_version3.tex` lines 478--554, `arXiv:2010.08856v1`): Eq. (A2),
normalization, $0^+$ $x^{-1/2}$ asymptotic, `marchenkoPastur 1`
pushforward, Chebyshev/hyperbolic logarithmic integrals, and the Euler--Lagrange proof for $V(x)
= 2x$, $\theta = 1$.

## Main declarations

* `laguerreDensity`, `laguerreMeasure`, `laguerreDensity_nonneg`, `laguerreDensity_zero_outside`,
  `laguerreDensity_asymp_zero`: Eq. (A2) density, measure, and $0^+$ asymptotic.
* `laguerreMeasure_eq_map_marchenkoPastur_one`, `isProbabilityMeasure_laguerreMeasure`,
  `integral_laguerreDensity_eq_one`, `support_laguerreMeasure`: `marchenkoPastur 1` pushforward,
  normalization, and support $[0, \beta]$.
* `hardEdgeJoukowsky_theta_one_circleMap`, `laguerreMeasure_eq_map_cos`,
  `integral_laguerreMeasure_eq_intervalIntegral`: unit-circle Joukowsky trigonometric reduction.
* `integral_log_abs_cos_sub_cos`, `integral_cos_mul_log_abs_cos_sub_cos`,
  `integral_log_cosh_sub_cos_mul`, `integral_log_abs_sub_laguerreMeasure_of_mem_Icc`,
  `integral_log_abs_sub_laguerreMeasure_of_gt`, `laguerreMeasure_satisfiesGammaELStrict`,
  `laguerreMeasure_satisfiesGammaEL`: log integrals, potential evaluations, and EL proof.

## Formalization Notes

None (Appendix A.1 Eq. (\ref{beta_density_scaled}) is exact on $[0, \infty)$ for $V(x) = 2x$).
-/

public section

noncomputable section

open Complex MeasureTheory Metric Real Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2010_08856

/-! ### 1. Laguerre $\beta$-Ensemble Density Eq. (A2) and Basic Properties -/

/-- Laguerre $\beta$-ensemble equilibrium density Eq. (A2) for confining potential `V(x) = 2x`. -/
def laguerreDensity (β x : ℝ) : ℝ :=
  if 0 < x ∧ x < β then (2 / (Real.pi * β)) * Real.sqrt ((β - x) / x) else 0

/-- Definitional expansion of `laguerreDensity`. -/
theorem laguerreDensity_def (β x : ℝ) : laguerreDensity β x =
    if 0 < x ∧ x < β then (2 / (Real.pi * β)) * Real.sqrt ((β - x) / x) else 0 := by rfl

/-- Laguerre $\beta$-ensemble equilibrium measure with density `laguerreDensity β`. -/
def laguerreMeasure (β : ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (laguerreDensity β x)

/-- Definitional expansion of `laguerreMeasure`. -/
theorem laguerreMeasure_def (β : ℝ) :
    laguerreMeasure β = volume.withDensity fun x ↦ ENNReal.ofReal (laguerreDensity β x) := by rfl

/-- Nonnegativity of `laguerreDensity β x` for all `β, x : ℝ`. -/
theorem laguerreDensity_nonneg (β x : ℝ) : 0 ≤ laguerreDensity β x := by
  rw [laguerreDensity_def]; split_ifs with h
  · have hβ : 0 < β := h.1.trans h.2; positivity
  · exact le_rfl

/-- Vanishing of `laguerreDensity β x` outside `(0, β)`. -/
theorem laguerreDensity_zero_outside {β x : ℝ} (hx : x ≤ 0 ∨ β ≤ x) : laguerreDensity β x = 0 := by
  rw [laguerreDensity_def]; split_ifs with h
  · rcases hx with hle | hge <;> linarith [h.1, h.2]
  · rfl

/-- Explicit formula for `laguerreDensity β x` on `(0, β)`. -/
theorem laguerreDensity_of_mem_Ioo {β x : ℝ} (hx : x ∈ Set.Ioo 0 β) :
    laguerreDensity β x = (2 / (Real.pi * β)) * Real.sqrt ((β - x) / x) := by
  rw [laguerreDensity_def]; split_ifs with h; exacts [rfl, absurd (Set.mem_Ioo.mp hx) h]

/-- Near-origin asymptotic of Eq. (A2): `laguerreDensity β x / ((2/π) β^(-1/2) x^(-1/2)) → 1`
as `x → 0⁺` for any `0 < β`. -/
theorem laguerreDensity_asymp_zero {β : ℝ} (hβ : 0 < β) :
    Tendsto
      (fun x ↦ laguerreDensity β x / ((2 / Real.pi) * β ^ (-(1 / 2 : ℝ)) * x ^ (-(1 / 2 : ℝ))))
      (𝓝[>] 0) (𝓝 1) := by
  have hev : (fun x ↦ laguerreDensity β x /
      ((2 / Real.pi) * β ^ (-(1 / 2 : ℝ)) * x ^ (-(1 / 2 : ℝ)))) =ᶠ[𝓝[>] 0]
      fun x ↦ Real.sqrt (β - x) / Real.sqrt β := by
    filter_upwards [Ioo_mem_nhdsGT hβ] with x hx
    rw [laguerreDensity_of_mem_Ioo hx, Real.sqrt_div (by linarith [hx.2]), Real.rpow_neg hβ.le,
      Real.rpow_neg hx.1.le, ← Real.sqrt_eq_rpow β, ← Real.sqrt_eq_rpow x]
    field_simp [(Real.sqrt_pos.mpr hβ).ne', (Real.sqrt_pos.mpr hx.1).ne', Real.pi_ne_zero, hβ.ne']
    rw [Real.sq_sqrt hβ.le]; ring
  rw [tendsto_congr' hev, ← show Real.sqrt (β - 0) / Real.sqrt β = 1 by
    rw [sub_zero, div_self (Real.sqrt_pos.mpr hβ).ne']]
  exact (((Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).div_const _).continuousAt
    ).tendsto.mono_left nhdsWithin_le_nhds

private lemma measurable_laguerreDensity (β : ℝ) : Measurable (laguerreDensity β) := by
  rw [show laguerreDensity β = fun x ↦ if 0 < x ∧ x < β then
    (2 / (Real.pi * β)) * Real.sqrt ((β - x) / x) else 0 from funext (laguerreDensity_def β)]
  exact Measurable.ite measurableSet_Ioo (measurable_const.mul (Real.continuous_sqrt.measurable.comp
    ((measurable_const.sub measurable_id).div measurable_id))) measurable_const

/-! ### 2. Pushforward Identification with `marchenkoPastur 1`, Mass, and Support -/

/-- Pushforward correspondence between `laguerreMeasure β` (`β > 0`) and
`TauCeti.Probability.marchenkoPastur 1` scaled by `β / 4`. -/
theorem laguerreMeasure_eq_map_marchenkoPastur_one {β : ℝ} (hβ : 0 < β) :
    laguerreMeasure β = (TauCeti.Probability.marchenkoPastur 1).map (fun t ↦ (β / 4) * t) := by
  have hmp1 : TauCeti.Probability.marchenkoPastur 1 =
      volume.withDensity fun t ↦ ENNReal.ofReal (Real.sqrt ((4 - t) * t) / (2 * Real.pi * t)) := by
    rw [TauCeti.Probability.marchenkoPastur_eq_withDensity (y := (1 : ℝ≥0)) one_pos]
    simp only [NNReal.coe_one, sub_self, zero_div, ENNReal.ofReal_zero, zero_smul, zero_add,
      Real.sqrt_one, one_add_one_eq_two, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sub_zero, mul_one]; norm_num
  let φ : ℝ → ℝ := fun t ↦ (β / 4) * t
  have hsurj : φ '' Set.univ = Set.univ := by
    ext y; exact ⟨fun _ ↦ mem_univ _, fun _ ↦ ⟨4 * y / β, mem_univ _,
      by simp only [φ]; field_simp [hβ.ne']⟩⟩
  have hmap := TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul
    (s := Set.univ) (φ := φ) (φ' := fun _ ↦ β / 4)
    (f := fun y ↦ ENNReal.ofReal (laguerreDensity β y)) MeasurableSet.univ
    (fun t _ ↦ by simpa only [φ, id_eq, mul_one] using
      ((hasDerivAt_id t).const_mul (β / 4)).hasDerivWithinAt)
    (fun a _ b _ hab ↦ mul_left_cancel₀ (by positivity : β / 4 ≠ 0) hab)
  rw [Measure.restrict_univ, hsurj, Measure.restrict_univ, ← laguerreMeasure_def] at hmap
  rw [hmp1, ← hmap]; congr 1; congr 1; ext t
  rw [abs_of_pos (by positivity : 0 < β / 4), ← ENNReal.ofReal_mul (by positivity)]; congr 1
  rcases le_or_gt t 0 with ht0 | ht0
  · rw [laguerreDensity_zero_outside (Or.inl (mul_nonpos_of_nonneg_of_nonpos (by positivity) ht0)),
      mul_zero]
    rcases eq_or_lt_of_le ht0 with rfl | htneg
    · simp
    · rw [Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by linarith) htneg.le),
        zero_div]
  · rcases lt_or_ge t 4 with ht4 | ht4
    · have hφ_mem : φ t ∈ Set.Ioo 0 β := ⟨mul_pos (by positivity) ht0, by dsimp [φ]; nlinarith⟩
      rw [laguerreDensity_of_mem_Ioo hφ_mem, Real.sqrt_mul (by linarith) t,
        show (β - φ t) / φ t = (4 - t) / t by dsimp [φ]; field_simp [hβ.ne'],
        Real.sqrt_div (by linarith)]
      field_simp [hβ.ne', Real.pi_ne_zero, (Real.sqrt_pos.mpr ht0).ne']; rw [Real.sq_sqrt ht0.le]
      ring
    · rw [laguerreDensity_zero_outside (Or.inr (by dsimp [φ]; nlinarith)), mul_zero,
        Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht0.le), zero_div]

/-- For `0 < β`, `laguerreMeasure β` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_laguerreMeasure {β : ℝ} (hβ : 0 < β) :
    IsProbabilityMeasure (laguerreMeasure β) := by
  rw [laguerreMeasure_eq_map_marchenkoPastur_one hβ]
  exact (Measure.isProbabilityMeasure_map_iff
    (continuous_const.mul continuous_id).aemeasurable).mpr inferInstance

/-- Normalization of the Eq. (A2) density: `∫ x in 0..β, laguerreDensity β x = 1` for `0 < β`. -/
theorem integral_laguerreDensity_eq_one {β : ℝ} (hβ : 0 < β) :
    ∫ x in (0 : ℝ)..β, laguerreDensity β x = 1 := by
  have := isProbabilityMeasure_laguerreMeasure hβ
  have huniv : ∫ _ : ℝ, (1 : ℝ) ∂laguerreMeasure β = 1 := by simp
  have hm : Measurable (fun x ↦ ENNReal.ofReal (laguerreDensity β x)) :=
    ENNReal.measurable_ofReal.comp (measurable_laguerreDensity β)
  rw [laguerreMeasure_def, integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    show (fun x ↦ (ENNReal.ofReal (laguerreDensity β x)).toReal • (1 : ℝ)) = laguerreDensity β by
      ext x; simp [ENNReal.toReal_ofReal (laguerreDensity_nonneg β x)]] at huniv
  rw [intervalIntegral.integral_of_le hβ.le,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_, huniv]
  rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
  exact hx.elim (fun h ↦ laguerreDensity_zero_outside (Or.inl h))
    (fun h ↦ laguerreDensity_zero_outside (Or.inr h.le))

/-- Topological support of `laguerreMeasure β` is `[0, β]` for every `0 < β`. -/
theorem support_laguerreMeasure {β : ℝ} (hβ : 0 < β) :
    (laguerreMeasure β).support = Set.Icc 0 β := by
  let e : ℝ ≃ₜ ℝ := Homeomorph.mulLeft₀ (β / 4) (by positivity)
  rw [laguerreMeasure_eq_map_marchenkoPastur_one hβ,
    show (fun t ↦ (β / 4) * t) = (e : ℝ → ℝ) from rfl,
    Measure.support_map_homeomorph, TauCeti.Probability.support_marchenkoPastur_one]
  ext x; simp only [Set.mem_image, Set.mem_Icc, e, Homeomorph.coe_mulLeft₀]
  exact ⟨fun ⟨t, ⟨ht0, ht4⟩, h⟩ ↦ h ▸ ⟨mul_nonneg (by positivity) ht0, by nlinarith⟩,
    fun ⟨hx0, hxβ⟩ ↦ ⟨4 * x / β, ⟨by positivity, (div_le_iff₀ hβ).mpr (by linarith)⟩,
      by field_simp [hβ.ne']⟩⟩

/-! ### 3. Unit-Circle Joukowsky Map and Trigonometric Substitution -/

private lemma circleMap_zero_one_inv (θ : ℝ) :
    (circleMap 0 1 θ)⁻¹ = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
  rw [circleMap, zero_add, Complex.ofReal_one, one_mul, ← Complex.exp_neg, ← neg_mul,
    Complex.exp_mul_I, ← Complex.ofReal_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg]; push_cast; ring

private lemma circleMap_zero_one_add_inv (θ : ℝ) :
    circleMap 0 1 θ + (circleMap 0 1 θ)⁻¹ = ((2 * Real.cos θ : ℝ) : ℂ) := by
  rw [circleMap_zero_one_inv, circleMap, zero_add, Complex.ofReal_one, one_mul,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; ring

/-- At `θ = 1` and `c = β / 4`, the hard-edge Joukowsky map on the unit circle parametrizes
`[0, β]` via `(β / 2) * (1 + cos θ)`. -/
theorem hardEdgeJoukowsky_theta_one_circleMap (β θ : ℝ) :
    hardEdgeJoukowsky (β / 4) 1 (circleMap 0 1 θ) = (((β / 2) * (1 + Real.cos θ) : ℝ) : ℂ) := by
  have hζ : circleMap 0 1 θ ≠ 0 := by simp [circleMap]
  rw [hardEdgeJoukowsky_def, Complex.ofReal_one, div_one, Complex.cpow_one, mul_assoc,
    show (circleMap 0 1 θ + 1) * ((circleMap 0 1 θ + 1) / circleMap 0 1 θ) =
      (circleMap 0 1 θ + (circleMap 0 1 θ)⁻¹) + 2 by field_simp [hζ]; ring,
    circleMap_zero_one_add_inv]; push_cast; ring

private lemma cos_mem_Ioo_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    Real.cos θ ∈ Set.Ioo (-1 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · rw [← Real.cos_pi]; exact Real.strictAntiOn_cos ⟨hθ.1.le, hθ.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hθ.2
  · rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ.1.le, hθ.2.le⟩ hθ.1

private lemma image_affine_cos_Ioo {β : ℝ} (hβ : 0 < β) :
    (fun θ ↦ (β / 2) * (1 + Real.cos θ)) '' Set.Ioo 0 Real.pi = Set.Ioo 0 β := by
  ext y; constructor
  · rintro ⟨θ, hθ, rfl⟩; have hc := cos_mem_Ioo_of_mem_Ioo hθ
    exact ⟨mul_pos (by positivity) (by linarith [hc.1]), by nlinarith [hc.2]⟩
  · rintro ⟨hy0, hyβ⟩; set u : ℝ := 2 * y / β - 1
    have hu1 : -1 < u := by dsimp only [u]; linarith [div_pos (mul_pos zero_lt_two hy0) hβ]
    have hu2 : u < 1 := by
      dsimp only [u]; rw [sub_lt_iff_lt_add, one_add_one_eq_two, div_lt_iff₀ hβ]; linarith
    have hcosθ : Real.cos (Real.arccos u) = u := Real.cos_arccos hu1.le hu2.le
    refine ⟨Real.arccos u, ⟨lt_of_le_of_ne (Real.arccos_nonneg u) fun h ↦ by
        rw [← h, Real.cos_zero] at hcosθ; linarith,
      lt_of_le_of_ne (Real.arccos_le_pi u) fun h ↦ by
        rw [h, Real.cos_pi] at hcosθ; linarith⟩, ?_⟩
    dsimp only; rw [hcosθ]; dsimp only [u]; field_simp [hβ.ne']; ring

/-- Trigonometric pushforward representation of `laguerreMeasure β` under
`θ ↦ (β / 2) * (1 + cos θ)` on `(0, π)` with density `(1 - cos θ) / π`. -/
theorem laguerreMeasure_eq_map_cos {β : ℝ} (hβ : 0 < β) :
    laguerreMeasure β =
      ((volume.restrict (Set.Ioo 0 Real.pi)).withDensity
        fun θ ↦ ENNReal.ofReal ((1 - Real.cos θ) / Real.pi)).map
        (fun θ ↦ (β / 2) * (1 + Real.cos θ)) := by
  let φ : ℝ → ℝ := fun θ ↦ (β / 2) * (1 + Real.cos θ)
  let φ' : ℝ → ℝ := fun θ ↦ -(β / 2) * Real.sin θ
  have hmap := TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul
    (s := Set.Ioo 0 Real.pi) (φ := φ) (φ' := φ')
    (f := fun y ↦ ENNReal.ofReal (laguerreDensity β y)) measurableSet_Ioo
    (fun θ _ ↦ by simpa [φ, φ', mul_neg] using
      ((hasDerivAt_const θ 1).add (Real.hasDerivAt_cos θ)).const_mul (β / 2) |>.hasDerivWithinAt)
    (fun a ha b hb hab ↦ (Real.strictAntiOn_cos.injOn.mono Ioo_subset_Icc_self) ha hb
      (by have := mul_left_cancel₀ (by positivity : β / 2 ≠ 0) hab; linarith))
  have hrhs : (volume.restrict (φ '' Set.Ioo 0 Real.pi)).withDensity
      (fun y ↦ ENNReal.ofReal (laguerreDensity β y)) = laguerreMeasure β := by
    rw [image_affine_cos_Ioo hβ, ← restrict_withDensity measurableSet_Ioo, ← laguerreMeasure_def]
    refine Measure.restrict_eq_self_of_ae_mem ?_
    have hm : Measurable (fun x ↦ ENNReal.ofReal (laguerreDensity β x)) :=
      ENNReal.measurable_ofReal.comp (measurable_laguerreDensity β)
    rw [ae_iff, laguerreMeasure_def, withDensity_apply_eq_zero hm]
    have hsub : {x | ENNReal.ofReal (laguerreDensity β x) ≠ 0} ∩ {a | a ∉ Set.Ioo 0 β} = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioo, not_and_or, not_lt,
        Set.mem_empty_iff_false, iff_false]
      by_contra! h; exact h.1 (by rw [laguerreDensity_zero_outside h.2, ENNReal.ofReal_zero])
    rw [hsub, measure_empty]
  rw [hrhs] at hmap; rw [← hmap]; congr 1; refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo hθ
  have hcos := cos_mem_Ioo_of_mem_Ioo hθ
  have hφ : φ θ ∈ Set.Ioo 0 β :=
    ⟨mul_pos (by positivity) (by linarith [hcos.1]), by dsimp [φ]; nlinarith [hcos.2]⟩
  rw [abs_of_neg (by dsimp [φ']; nlinarith [hsin]),
    ← ENNReal.ofReal_mul (by dsimp [φ']; nlinarith [hsin])]; congr 1; dsimp [φ, φ']
  rw [laguerreDensity_of_mem_Ioo hφ, show (β - (β / 2) * (1 + Real.cos θ)) /
    ((β / 2) * (1 + Real.cos θ)) = (1 - Real.cos θ) / (1 + Real.cos θ) by field_simp [hβ.ne']; ring]
  have hsq : (Real.sin θ * Real.sqrt ((1 - Real.cos θ) / (1 + Real.cos θ))) ^ 2 =
      (1 - Real.cos θ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg (by linarith [hcos.2]) (by linarith [hcos.1])),
      show Real.sin θ ^ 2 = (1 - Real.cos θ) * (1 + Real.cos θ) by
        linarith [Real.sin_sq_add_cos_sq θ]]
    field_simp [(by linarith [hcos.1] : 1 + Real.cos θ ≠ 0)]
  have hse := (sq_eq_sq₀ (mul_nonneg hsin.le (Real.sqrt_nonneg _)) (by linarith [hcos.2])).mp hsq
  calc -(-(β / 2) * Real.sin θ) * ((2 / (Real.pi * β)) *
        Real.sqrt ((1 - Real.cos θ) / (1 + Real.cos θ)))
      = (Real.sin θ * Real.sqrt ((1 - Real.cos θ) / (1 + Real.cos θ))) / Real.pi := by
        field_simp [hβ.ne', Real.pi_ne_zero]
    _ = (1 - Real.cos θ) / Real.pi := by rw [hse]

/-- Integration against `laguerreMeasure β` reduces to an interval integral over `[0, π]`
via `y = (β / 2) * (1 + cos θ)` for any measurable `g : ℝ → ℝ`. -/
theorem integral_laguerreMeasure_eq_intervalIntegral {β : ℝ} (hβ : 0 < β) {g : ℝ → ℝ}
    (hg : Measurable g) :
    ∫ y, g y ∂laguerreMeasure β =
      (1 / Real.pi) *
        ∫ θ in (0 : ℝ)..Real.pi, (1 - Real.cos θ) * g ((β / 2) * (1 + Real.cos θ)) := by
  let φ : ℝ → ℝ := fun θ ↦ (β / 2) * (1 + Real.cos θ)
  let w : ℝ → ℝ≥0∞ := fun θ ↦ ENNReal.ofReal ((1 - Real.cos θ) / Real.pi)
  have hφ_m : Measurable φ :=
    (continuous_const.mul (continuous_const.add Real.continuous_cos)).measurable
  have hw_m : Measurable w := ENNReal.measurable_ofReal.comp
    ((continuous_const.sub Real.continuous_cos).div_const Real.pi).measurable
  rw [laguerreMeasure_eq_map_cos hβ,
    integral_map hφ_m.aemeasurable hg.stronglyMeasurable.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hw_m (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [show ∀ θ : ℝ, (w θ).toReal • g (φ θ) =
      (1 / Real.pi) * ((1 - Real.cos θ) * g (φ θ)) from fun θ ↦ by
    simp only [w, ENNReal.toReal_ofReal (div_nonneg (sub_nonneg.mpr (Real.cos_le_one θ))
      Real.pi_pos.le), smul_eq_mul]; ring]
  rw [integral_const_mul, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le Real.pi_pos.le]

/-! ### 4. Exact Chebyshev and Hyperbolic Logarithmic Integrals -/

private lemma uIcc_zero_pi_subset : Set.uIcc 0 Real.pi ⊆ Set.uIcc 0 (2 * Real.pi) := by
  rw [Set.uIcc_of_le Real.pi_pos.le, Set.uIcc_of_le Real.two_pi_pos.le]
  exact Set.Icc_subset_Icc_right (by linarith [Real.pi_pos])

private lemma integral_zero_pi_of_cos_eq {F : ℝ → ℝ} (hF : ∀ θ, F (2 * Real.pi - θ) = F θ)
    (hint : IntervalIntegrable F volume 0 (2 * Real.pi)) :
    ∫ θ in (0 : ℝ)..Real.pi, F θ = (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), F θ := by
  have hsub2 : Set.uIcc Real.pi (2 * Real.pi) ⊆ Set.uIcc 0 (2 * Real.pi) := by
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos]), Set.uIcc_of_le Real.two_pi_pos.le]
    exact Set.Icc_subset_Icc_left Real.pi_pos.le
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set uIcc_zero_pi_subset) (hint.mono_set hsub2)).symm
  have hsymm : ∫ θ in Real.pi..(2 * Real.pi), F θ = ∫ θ in (0 : ℝ)..Real.pi, F θ := by
    have hc := intervalIntegral.integral_comp_sub_left F (2 * Real.pi) (a := 0) (b := Real.pi)
    rw [show (fun x ↦ F (2 * Real.pi - x)) = F from funext hF, sub_zero,
      show 2 * Real.pi - Real.pi = Real.pi by ring] at hc; exact hc.symm
  linarith

private lemma normSq_circleMap_sub_real (a θ : ℝ) :
    ‖circleMap 0 1 θ - (a : ℂ)‖ ^ 2 = 1 - 2 * a * Real.cos θ + a ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, sub_zero]
  linear_combination Real.sin_sq_add_cos_sq θ

private lemma integral_log_norm_circleMap_sub {a : ℂ} (ha : a ∈ closedBall (0 : ℂ) 1) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log ‖circleMap 0 1 θ - a‖ = 0 := by
  have hca := circleAverage_log_norm_sub_const_of_mem_closedBall (c := (0 : ℂ)) (R := 1)
    (by simpa using ha)
  rw [Real.log_one, Real.circleAverage_def, smul_eq_mul, mul_eq_zero] at hca
  exact hca.resolve_left (inv_ne_zero (by positivity))

private lemma two_mul_abs_cos_sub_cos (φ θ : ℝ) :
    2 * |Real.cos φ - Real.cos θ| =
      ‖circleMap 0 1 θ - circleMap 0 1 φ‖ * ‖circleMap 0 1 θ - circleMap 0 1 (-φ)‖ := by
  have hnorm : ∀ a b : ℝ, ‖circleMap 0 1 a - circleMap 0 1 b‖ ^ 2 =
      2 - 2 * Real.cos a * Real.cos b - 2 * Real.sin a * Real.sin b := fun a b ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, Complex.sub_re, Complex.sub_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    linear_combination Real.sin_sq_add_cos_sq a + Real.sin_sq_add_cos_sq b
  refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  rw [mul_pow, mul_pow, hnorm θ φ, hnorm θ (-φ), Real.cos_neg, Real.sin_neg]; simp only [sq_abs]
  linear_combination 4 * Real.sin θ ^ 2 * Real.sin_sq_add_cos_sq φ +
    4 * (1 - Real.cos φ ^ 2) * Real.sin_sq_add_cos_sq θ

private lemma ae_circleMap_ne (α : ℝ) : ∀ᵐ θ ∂volume, circleMap 0 1 θ ≠ circleMap 0 1 α := by
  have hsub : {θ : ℝ | ¬circleMap 0 1 θ ≠ circleMap 0 1 α} ⊆
      Set.range (fun k : ℤ ↦ α + k * (2 * Real.pi)) := by
    intro θ hθ; rw [Set.mem_ofPred_eq, not_not] at hθ
    simp only [circleMap, zero_add, Complex.ofReal_one, one_mul] at hθ
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hθ
    rw [show (k : ℂ) * (2 * Real.pi * Complex.I) =
      (((k * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) by push_cast; ring] at hk
    have him := congr_arg Complex.im hk
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_one, mul_zero, add_zero] at him
    exact ⟨k, by linarith⟩
  exact ae_iff.mpr (measure_mono_null hsub ((Set.countable_range _).measure_zero volume))

private lemma ae_log_abs_cos_sub_cos_eq (φ : ℝ) :
    ∀ᵐ θ ∂volume, Real.log |Real.cos φ - Real.cos θ| =
      Real.log ‖circleMap 0 1 θ - circleMap 0 1 φ‖ +
        Real.log ‖circleMap 0 1 θ - circleMap 0 1 (-φ)‖ - Real.log 2 := by
  filter_upwards [ae_circleMap_ne φ, ae_circleMap_ne (-φ)] with θ h1 h2
  have hn1 : ‖circleMap 0 1 θ - circleMap 0 1 φ‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h1)
  have hn2 : ‖circleMap 0 1 θ - circleMap 0 1 (-φ)‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h2)
  have hprod := two_mul_abs_cos_sub_cos φ θ
  have hne : |Real.cos φ - Real.cos θ| ≠ 0 :=
    fun h0 ↦ mul_ne_zero hn1 hn2 (by rw [← hprod, h0, mul_zero])
  linarith [show Real.log 2 + Real.log |Real.cos φ - Real.cos θ| =
      Real.log ‖circleMap 0 1 θ - circleMap 0 1 φ‖ +
        Real.log ‖circleMap 0 1 θ - circleMap 0 1 (-φ)‖ by
    rw [← Real.log_mul (by norm_num) hne, hprod, Real.log_mul hn1 hn2]]

private lemma intervalIntegrable_log_abs_cos_sub_cos (φ : ℝ) :
    IntervalIntegrable (fun θ ↦ Real.log |Real.cos φ - Real.cos θ|) volume 0 (2 * Real.pi) :=
  ((((circleIntegrable_def _ 0 1).mp (circleIntegrable_log_norm_sub_const 1)).add
    ((circleIntegrable_def _ 0 1).mp (circleIntegrable_log_norm_sub_const 1))).sub
    intervalIntegrable_const).congr_ae
    ((ae_restrict_of_ae (ae_log_abs_cos_sub_cos_eq φ)).mono fun _ h ↦ h.symm)

/-- First Chebyshev logarithmic integral on `[0, π]`:
`∫ θ in 0..π, log |cos φ - cos θ| = -π * log 2`. -/
theorem integral_log_abs_cos_sub_cos (φ : ℝ) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.log |Real.cos φ - Real.cos θ| = -Real.pi * Real.log 2 := by
  rw [integral_zero_pi_of_cos_eq (fun θ ↦ by simp [Real.cos_two_pi_sub])
    (intervalIntegrable_log_abs_cos_sub_cos φ)]
  have hi1 : IntervalIntegrable
      (fun θ ↦ Real.log ‖circleMap 0 1 θ - circleMap 0 1 φ‖) volume 0 (2 * Real.pi) :=
    (circleIntegrable_def _ 0 1).mp (circleIntegrable_log_norm_sub_const 1)
  have hi2 : IntervalIntegrable
      (fun θ ↦ Real.log ‖circleMap 0 1 θ - circleMap 0 1 (-φ)‖) volume 0 (2 * Real.pi) :=
    (circleIntegrable_def _ 0 1).mp (circleIntegrable_log_norm_sub_const 1)
  rw [intervalIntegral.integral_congr_ae ((ae_log_abs_cos_sub_cos_eq φ).mono fun _ h _ ↦ h),
    intervalIntegral.integral_sub (hi1.add hi2) intervalIntegrable_const,
    intervalIntegral.integral_add hi1 hi2, integral_log_norm_circleMap_sub (by simp),
    integral_log_norm_circleMap_sub (by simp)]
  simp only [zero_add, zero_sub, intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring

private lemma integral_cos_mul_circleMap_of_poisson {f : ℂ → ℝ} {d : ℝ}
    (hf : CircleIntegrable f 0 1)
    (hderiv : HasDerivAt
      (fun r : ℝ ↦ Real.circleAverage ((Complex.re ∘ herglotzRieszKernel 0 (r : ℂ)) • f) 0 1)
      d 0) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * f (circleMap 0 1 θ) = Real.pi * d := by
  have hfC : CircleIntegrable (fun ζ ↦ (f ζ : ℂ)) 0 1 := by
    rw [circleIntegrable_def]; simpa only [Complex.real_smul, mul_one] using
      ((circleIntegrable_def f 0 1).mp hf).smul_continuousOn
        (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 : ℂ)) (Set.uIcc 0 (2 * Real.pi)))
  have hderivRe : HasDerivAt (fun r : ℝ ↦ (Real.circleAverage
      (fun ζ ↦ herglotzRieszKernel 0 (r : ℂ) ζ • (f ζ : ℂ)) 0 1).re)
      (Real.circleAverage (fun ζ ↦ (2 * ζ / (ζ - 0) ^ 2) • (f ζ : ℂ)) 0 1).re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_circleAverage_herglotzRieszKernel_smul hfC (by simp)).comp_ofReal
  have hev : (fun r : ℝ ↦ (Real.circleAverage
      (fun ζ ↦ herglotzRieszKernel 0 (r : ℂ) ζ • (f ζ : ℂ)) 0 1).re) =ᶠ[𝓝 0]
      fun r : ℝ ↦ Real.circleAverage ((Complex.re ∘ herglotzRieszKernel 0 (r : ℂ)) • f) 0 1 := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with r hr
    exact re_circleAverage_herglotzRieszKernel_smul hf
      (by simp [Complex.norm_real, Real.norm_eq_abs, (abs_lt.mpr hr).ne])
  have hEq := (hderivRe.congr_of_eventuallyEq hev.symm).unique hderiv
  have hg_cont : ContinuousOn (fun ζ : ℂ ↦ 2 * ζ / (ζ - 0) ^ 2) (sphere (0 : ℂ) |1|) := by
    refine ContinuousOn.div (continuous_const.mul continuous_id).continuousOn
      ((continuous_id.sub continuous_const).pow 2).continuousOn fun ζ hζ ↦ ?_
    simp only [mem_sphere_iff_norm, sub_zero, abs_one] at hζ
    exact pow_ne_zero 2 fun h ↦ by rw [sub_eq_zero.mp h, norm_zero] at hζ; norm_num at hζ
  have hintC : IntervalIntegrable
      (fun θ ↦ (2 * circleMap 0 1 θ / (circleMap 0 1 θ - 0) ^ 2) • (f (circleMap 0 1 θ) : ℂ))
      volume 0 (2 * Real.pi) :=
    (circleIntegrable_def (fun ζ ↦ (2 * ζ / (ζ - 0) ^ 2) • (f ζ : ℂ)) 0 1).mp
      (hfC.continuousOn_smul hg_cont)
  rw [Real.circleAverage_def, ← Complex.reCLM_apply, map_smul,
    ← Complex.reCLM.intervalIntegral_comp_comm hintC, smul_eq_mul,
    show (fun θ ↦ Complex.reCLM ((2 * circleMap 0 1 θ / (circleMap 0 1 θ - 0) ^ 2) •
        (f (circleMap 0 1 θ) : ℂ))) =
      fun θ ↦ 2 * (Real.cos θ * f (circleMap 0 1 θ)) from funext fun θ ↦ by
        have hζ : circleMap 0 1 θ ≠ 0 := by simp [circleMap]
        rw [Complex.reCLM_apply, smul_eq_mul, sub_zero,
          show 2 * circleMap 0 1 θ / circleMap 0 1 θ ^ 2 = 2 * (circleMap 0 1 θ)⁻¹ by
            field_simp [hζ], circleMap_zero_one_inv]
        simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          Complex.re_ofNat, Complex.im_ofNat, mul_zero, mul_one, sub_zero, add_zero, zero_sub]
        ring,
    intervalIntegral.integral_const_mul] at hEq
  calc ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * f (circleMap 0 1 θ)
      = Real.pi * ((2 * Real.pi)⁻¹ * (2 * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Real.cos θ * f (circleMap 0 1 θ))) := by field_simp [Real.pi_ne_zero]
    _ = Real.pi * d := by rw [hEq]

private lemma integral_cos_mul_log_norm_circleMap (α : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Real.cos θ * Real.log ‖circleMap 0 1 θ - circleMap 0 1 α‖ = -Real.pi * Real.cos α := by
  set ρ : ℂ := circleMap 0 1 α
  have hρ : ρ ∈ sphere (0 : ℂ) 1 := by simp [ρ]
  have hev : (fun r : ℝ ↦ Real.circleAverage
        ((Complex.re ∘ herglotzRieszKernel 0 (r : ℂ)) • fun ζ ↦ Real.log ‖ζ - ρ‖) 0 1) =ᶠ[𝓝 0]
      fun r : ℝ ↦ (1 / 2 : ℝ) * Real.log (r ^ 2 - 2 * r * Real.cos α + 1) := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with r hr
    have hr_ball : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
      simpa [Complex.norm_real, Real.norm_eq_abs, abs_lt] using hr
    have hnorm2 : ‖(r : ℂ) - ρ‖ ^ 2 = r ^ 2 - 2 * r * Real.cos α + 1 := by
      rw [norm_sub_rev, show ρ - (r : ℂ) = circleMap 0 1 α - (r : ℂ) from rfl,
        normSq_circleMap_sub_real]; ring
    rw [circleAverage_re_herglotzRieszKernel_mul_log₀ hρ hr_ball, ← hnorm2, Real.log_pow,
      Nat.cast_ofNat]; ring
  have hderivLog : HasDerivAt
      (fun r : ℝ ↦ (1 / 2 : ℝ) * Real.log (r ^ 2 - 2 * r * Real.cos α + 1)) (-Real.cos α) 0 := by
    have hp : HasDerivAt (fun r : ℝ ↦ r ^ 2 - 2 * r * Real.cos α + 1) (-2 * Real.cos α) 0 := by
      simpa using ((hasDerivAt_pow 2 (0 : ℝ)).sub
        ((hasDerivAt_id (0 : ℝ)).const_mul 2 |>.mul_const (Real.cos α))).add_const 1
    simpa [mul_assoc] using ((Real.hasDerivAt_log (by norm_num)).comp 0 hp).const_mul (1 / 2 : ℝ)
  simpa [ρ, mul_neg] using integral_cos_mul_circleMap_of_poisson
    (circleIntegrable_log_norm_sub_const 1) (hderivLog.congr_of_eventuallyEq hev)

/-- Second Chebyshev logarithmic integral on `[0, π]`:
`∫ θ in 0..π, cos θ * log |cos φ - cos θ| = -π * cos φ`. -/
theorem integral_cos_mul_log_abs_cos_sub_cos (φ : ℝ) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ * Real.log |Real.cos φ - Real.cos θ| =
      -Real.pi * Real.cos φ := by
  rw [integral_zero_pi_of_cos_eq (fun θ ↦ by simp [Real.cos_two_pi_sub])
    ((intervalIntegrable_log_abs_cos_sub_cos φ).continuousOn_mul Real.continuous_cos.continuousOn)]
  have hi1 : IntervalIntegrable
      (fun θ ↦ Real.cos θ * Real.log ‖circleMap 0 1 θ - circleMap 0 1 φ‖) volume 0 (2 * Real.pi) :=
    ((circleIntegrable_def _ 0 1).mp
      (circleIntegrable_log_norm_sub_const 1)).continuousOn_mul Real.continuous_cos.continuousOn
  have hi2 : IntervalIntegrable
      (fun θ ↦ Real.cos θ * Real.log ‖circleMap 0 1 θ - circleMap 0 1 (-φ)‖)
      volume 0 (2 * Real.pi) :=
    ((circleIntegrable_def _ 0 1).mp
      (circleIntegrable_log_norm_sub_const 1)).continuousOn_mul Real.continuous_cos.continuousOn
  have hi3 : IntervalIntegrable (fun θ ↦ Real.cos θ * Real.log 2) volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.mul continuous_const).intervalIntegrable _ _
  have hae : ∀ᵐ θ ∂volume, Real.cos θ * Real.log |Real.cos φ - Real.cos θ| =
      Real.cos θ * Real.log ‖circleMap 0 1 θ - circleMap 0 1 φ‖ +
        Real.cos θ * Real.log ‖circleMap 0 1 θ - circleMap 0 1 (-φ)‖ -
        Real.cos θ * Real.log 2 := by
    filter_upwards [ae_log_abs_cos_sub_cos_eq φ] with θ hθ; rw [hθ]; ring
  rw [intervalIntegral.integral_congr_ae (hae.mono fun _ h _ ↦ h),
    intervalIntegral.integral_sub (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
    integral_cos_mul_log_norm_circleMap φ, integral_cos_mul_log_norm_circleMap (-φ),
    show ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * Real.log 2 = 0 by
      rw [intervalIntegral.integral_mul_const, integral_cos]; simp,
    Real.cos_neg]; ring

private lemma integral_cos_mul_log_norm_circleMap_of_lt_one {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Real.cos θ * Real.log ‖circleMap 0 1 θ - (a : ℂ)‖ = -Real.pi * a := by
  let g : ℂ → ℂ := fun z ↦ Complex.log (1 - (a : ℂ) * z)
  have hslit : ∀ z ∈ closedBall (0 : ℂ) 1, 1 - (a : ℂ) * z ∈ Complex.slitPlane := fun z hz ↦
    Complex.mem_slitPlane_iff.mpr (Or.inl (by
      rw [mem_closedBall_zero_iff] at hz
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      nlinarith [ha0, ha1, Complex.re_le_norm z, hz]))
  have hg_diff : DifferentiableOn ℂ g (closedBall (0 : ℂ) 1) :=
    ((differentiableOn_const (1 : ℂ)).sub
      ((differentiableOn_const (a : ℂ)).mul differentiableOn_id)).clog hslit
  have hg_dcl : DiffContOnCl ℂ g (ball 0 1) := DiffContOnCl.mk
    (hg_diff.mono ball_subset_closedBall) (hg_diff.continuousOn.mono closure_ball_subset_closedBall)
  have hsph : ∀ ζ ∈ sphere (0 : ℂ) 1, ζ ∈ closedBall (0 : ℂ) 1 := fun ζ hζ ↦
    mem_closedBall_zero_iff.mpr (le_of_eq (by simpa [mem_sphere_iff_norm] using hζ))
  have hf_ci : CircleIntegrable (fun ζ ↦ Real.log ‖1 - (a : ℂ) * ζ‖) 0 1 :=
    ContinuousOn.circleIntegrable zero_le_one (ContinuousOn.log (Continuous.continuousOn
      (by fun_prop)) fun ζ hζ ↦
        norm_ne_zero_iff.mpr (Complex.slitPlane_ne_zero (hslit ζ (hsph ζ hζ))))
  have hev : (fun r : ℝ ↦ Real.circleAverage
        ((Complex.re ∘ herglotzRieszKernel 0 (r : ℂ)) •
          fun ζ ↦ Real.log ‖1 - (a : ℂ) * ζ‖) 0 1) =ᶠ[𝓝 0]
      fun r : ℝ ↦ Real.log (1 - a * r) := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with r hr
    have hr_ball : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
      simpa [Complex.norm_real, Real.norm_eq_abs, abs_lt] using hr
    have hr_sphere : (r : ℂ) ∉ sphere (0 : ℂ) |1| := by
      simp [Complex.norm_real, Real.norm_eq_abs, (abs_lt.mpr hr).ne]
    have hk_cont : ContinuousOn (herglotzRieszKernel 0 (r : ℂ)) (sphere (0 : ℂ) 1) := by
      simpa only [abs_one] using continuousOn_herglotzRieszKernel_sphere hr_sphere
    have hpois := congr_arg Complex.re (hg_dcl.circleAverage_re_herglotzRieszKernel_smul hr_ball)
    have hci : CircleIntegrable ((Complex.re ∘ herglotzRieszKernel 0 (r : ℂ)) • g) 0 1 :=
      ContinuousOn.circleIntegrable zero_le_one
        ((Complex.continuous_re.comp_continuousOn hk_cont).smul (hg_diff.continuousOn.mono hsph))
    rw [← Complex.reCLM_apply, ← Complex.reCLM.circleAverage_comp_comm hci,
      show Complex.reCLM ∘ ((Complex.re ∘ herglotzRieszKernel 0 (r : ℂ)) • g) =
        (Complex.re ∘ herglotzRieszKernel 0 (r : ℂ)) • fun ζ ↦ Real.log ‖1 - (a : ℂ) * ζ‖ by
          ext ζ; simp [g, Complex.log_re]] at hpois
    have hpos : 0 < 1 - a * r := by nlinarith [ha0, ha1, hr.1, hr.2]
    rw [hpois, show g (r : ℂ) = Complex.log ((1 - a * r : ℝ) : ℂ) by simp [g], Complex.log_re,
      Complex.norm_real, Real.norm_of_nonneg hpos.le]
  have hderivLog : HasDerivAt (fun r : ℝ ↦ Real.log (1 - a * r)) (-a) 0 := by
    simpa using ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub ((hasDerivAt_id 0).const_mul a)).log
      (by norm_num)
  have hnorm_eq : ∀ θ : ℝ, ‖1 - (a : ℂ) * circleMap 0 1 θ‖ = ‖circleMap 0 1 θ - (a : ℂ)‖ :=
    fun θ ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.normSq_apply]
      simp only [circleMap, zero_add, Complex.ofReal_one, one_mul, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul,
        sub_zero, add_zero, zero_sub]
      linear_combination (a ^ 2 - 1) * Real.sin_sq_add_cos_sq θ)
  simpa [hnorm_eq, mul_neg] using
    integral_cos_mul_circleMap_of_poisson hf_ci (hderivLog.congr_of_eventuallyEq hev)

/-- Exact hyperbolic-trigonometric logarithmic integral on `[0, π]`:
for `η > 0`, `∫ θ in 0..π, log (cosh η - cos θ) * (1 - cos θ) = π * (η - log 2 + exp (-η))`. -/
theorem integral_log_cosh_sub_cos_mul {η : ℝ} (hη : 0 < η) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.log (Real.cosh η - Real.cos θ) * (1 - Real.cos θ) =
      Real.pi * (η - Real.log 2 + Real.exp (-η)) := by
  set a : ℝ := Real.exp (-η)
  have ha0 : 0 < a := Real.exp_pos (-η)
  have ha1 : a < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hη)
  have hcosh_pos : ∀ θ : ℝ, 0 < Real.cosh η - Real.cos θ := fun θ ↦
    sub_pos.mpr ((Real.cos_le_one θ).trans_lt (Real.one_lt_cosh.mpr hη.ne'))
  have hcont : Continuous (fun θ ↦ Real.log (Real.cosh η - Real.cos θ) * (1 - Real.cos θ)) :=
    ((continuous_const.sub Real.continuous_cos).log fun θ ↦ (hcosh_pos θ).ne').mul
      (continuous_const.sub Real.continuous_cos)
  rw [integral_zero_pi_of_cos_eq (fun θ ↦ by simp [Real.cos_two_pi_sub])
    (hcont.intervalIntegrable _ _)]
  have havg_a : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log ‖circleMap 0 1 θ - (a : ℂ)‖ = 0 :=
    integral_log_norm_circleMap_sub (by
      simpa [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg ha0.le] using ha1.le)
  have hnorm_pos : ∀ θ : ℝ, 0 < ‖circleMap 0 1 θ - (a : ℂ)‖ := fun θ ↦
    norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ by
      have := congr_arg norm h
      simp only [Complex.norm_real, Real.norm_of_nonneg ha0.le,
        norm_circleMap_zero, abs_one] at this; linarith [ha1])
  have hlog_eq : ∀ θ : ℝ, Real.log (Real.cosh η - Real.cos θ) =
      (η - Real.log 2) + 2 * Real.log ‖circleMap 0 1 θ - (a : ℂ)‖ := fun θ ↦ by
    have haη : Real.exp η * a = 1 := by simp [a, ← Real.exp_add]
    have hprod : Real.cosh η - Real.cos θ = (Real.exp η / 2) * ‖circleMap 0 1 θ - (a : ℂ)‖ ^ 2 := by
      rw [normSq_circleMap_sub_real, Real.cosh_eq]
      calc (Real.exp η + Real.exp (-η)) / 2 - Real.cos θ
          = Real.exp η / 2 - (Real.exp η * a) * Real.cos θ +
              ((Real.exp η * a) * a) / 2 := by rw [haη, one_mul, one_mul]; ring
        _ = (Real.exp η / 2) * (1 - 2 * a * Real.cos θ + a ^ 2) := by ring
    rw [hprod, Real.log_mul (by positivity) (pow_ne_zero 2 (hnorm_pos θ).ne'),
      Real.log_div (Real.exp_pos η).ne' (by norm_num), Real.log_exp, Real.log_pow, Nat.cast_ofNat]
  have hnorm_cont : Continuous fun θ ↦ Real.log ‖circleMap 0 1 θ - (a : ℂ)‖ :=
    ((continuous_circleMap 0 1).sub continuous_const).norm.log fun θ ↦ (hnorm_pos θ).ne'
  have hi1 : IntervalIntegrable
      (fun θ ↦ (η - Real.log 2) * (1 - Real.cos θ)) volume 0 (2 * Real.pi) :=
    (continuous_const.mul (continuous_const.sub Real.continuous_cos)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable
      (fun θ ↦ 2 * Real.log ‖circleMap 0 1 θ - (a : ℂ)‖) volume 0 (2 * Real.pi) :=
    (continuous_const.mul hnorm_cont).intervalIntegrable _ _
  have hi3 : IntervalIntegrable
      (fun θ ↦ 2 * (Real.cos θ * Real.log ‖circleMap 0 1 θ - (a : ℂ)‖)) volume 0 (2 * Real.pi) :=
    (continuous_const.mul (Real.continuous_cos.mul hnorm_cont)).intervalIntegrable _ _
  rw [show (fun θ ↦ Real.log (Real.cosh η - Real.cos θ) * (1 - Real.cos θ)) =
      fun θ ↦ ((η - Real.log 2) * (1 - Real.cos θ) + 2 * Real.log ‖circleMap 0 1 θ - (a : ℂ)‖) -
        2 * (Real.cos θ * Real.log ‖circleMap 0 1 θ - (a : ℂ)‖) from funext fun θ ↦ by
      rw [hlog_eq θ]; ring,
    intervalIntegral.integral_sub (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_const_mul, show ∫ θ in (0 : ℝ)..(2 * Real.pi), (1 - Real.cos θ) =
      2 * Real.pi by rw [intervalIntegral.integral_sub intervalIntegrable_const
        (Real.continuous_cos.intervalIntegrable 0 (2 * Real.pi)),
        intervalIntegral.integral_const, integral_cos]; simp,
    intervalIntegral.integral_const_mul, havg_a, intervalIntegral.integral_const_mul,
    integral_cos_mul_log_norm_circleMap_of_lt_one ha0 ha1]; ring

/-! ### 5. Logarithmic Potential and Euler--Lagrange Variational Theorem -/

private lemma ae_cos_ne (φ : ℝ) : ∀ᵐ θ ∂volume, Real.cos φ ≠ Real.cos θ := by
  filter_upwards [ae_circleMap_ne φ, ae_circleMap_ne (-φ)] with θ h1 h2 hcos
  have h1' := Real.sin_sq_add_cos_sq θ
  have h2' := Real.sin_sq_add_cos_sq φ
  rw [hcos] at h2'
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : Real.sin θ ^ 2 = Real.sin φ ^ 2) with hs | hs
  · exact h1 (Complex.ext (by simp [circleMap, hcos]) (by simp [circleMap, hs]))
  · refine h2 (Complex.ext ?_ ?_)
    · rw [circleMap, zero_add, Complex.ofReal_one, one_mul, Complex.exp_ofReal_mul_I_re,
        circleMap, zero_add, Complex.ofReal_one, one_mul, Complex.exp_ofReal_mul_I_re,
        Real.cos_neg, hcos]
    · rw [circleMap, zero_add, Complex.ofReal_one, one_mul, Complex.exp_ofReal_mul_I_im,
        circleMap, zero_add, Complex.ofReal_one, one_mul, Complex.exp_ofReal_mul_I_im,
        Real.sin_neg, hs]

private lemma integral_one_sub_cos_zero_pi :
    ∫ θ in (0 : ℝ)..Real.pi, (1 - Real.cos θ) = Real.pi := by
  rw [intervalIntegral.integral_sub intervalIntegrable_const
      (Real.continuous_cos.intervalIntegrable 0 Real.pi),
    intervalIntegral.integral_const, integral_cos]; simp

private lemma log_half_sub_log_two {β : ℝ} (hβ : 0 < β) :
    Real.log (β / 2) - Real.log 2 = Real.log (β / 4) := by
  rw [← Real.log_div (by positivity) (by norm_num)]; ring_nf

private lemma measurable_log_abs_sub (x : ℝ) : Measurable (fun y : ℝ ↦ Real.log |x - y|) :=
  Real.measurable_log.comp (continuous_abs.comp (continuous_const.sub continuous_id)).measurable

/-- Exact evaluation of the logarithmic potential of `laguerreMeasure β` on `[0, β]`:
`∫ y, log |x - y| ∂(laguerreMeasure β) = 2 * x / β + log (β / 4) - 1`. -/
theorem integral_log_abs_sub_laguerreMeasure_of_mem_Icc {β x : ℝ} (hβ : 0 < β)
    (hx : x ∈ Set.Icc 0 β) :
    ∫ y, Real.log |x - y| ∂laguerreMeasure β = 2 * x / β + Real.log (β / 4) - 1 := by
  rw [integral_laguerreMeasure_eq_intervalIntegral hβ (measurable_log_abs_sub x)]
  set u : ℝ := 2 * x / β - 1
  have hu1 : -1 ≤ u := by dsimp only [u]; linarith [div_nonneg (mul_nonneg zero_le_two hx.1) hβ.le]
  have hu2 : u ≤ 1 := by
    dsimp only [u]; rw [sub_le_iff_le_add, one_add_one_eq_two, div_le_iff₀ hβ]; linarith [hx.2]
  set φ : ℝ := Real.arccos u
  have hcosφ : Real.cos φ = u := Real.cos_arccos hu1 hu2
  have hx_eq : x = (β / 2) * (1 + Real.cos φ) := by
    rw [hcosφ]; dsimp only [u]; field_simp [hβ.ne']; ring
  have hae : ∀ᵐ θ ∂volume, (1 - Real.cos θ) * Real.log |x - (β / 2) * (1 + Real.cos θ)| =
      (1 - Real.cos θ) * Real.log (β / 2) +
        Real.log |Real.cos φ - Real.cos θ| - Real.cos θ * Real.log |Real.cos φ - Real.cos θ| := by
    filter_upwards [ae_cos_ne φ] with θ hne
    rw [show x - (β / 2) * (1 + Real.cos θ) = (β / 2) * (Real.cos φ - Real.cos θ) by
        rw [hx_eq]; ring, abs_mul, abs_of_pos (by positivity : 0 < β / 2),
      Real.log_mul (by positivity) (abs_ne_zero.mpr (sub_ne_zero.mpr hne))]; ring
  have hi0 := (intervalIntegrable_log_abs_cos_sub_cos φ).mono_set uIcc_zero_pi_subset
  have hi1 : IntervalIntegrable (fun θ ↦ (1 - Real.cos θ) * Real.log (β / 2)) volume 0 Real.pi :=
    ((continuous_const.sub Real.continuous_cos).mul continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_congr_ae (hae.mono fun _ h _ ↦ h),
    intervalIntegral.integral_sub (hi1.add hi0)
      (hi0.continuousOn_mul Real.continuous_cos.continuousOn),
    intervalIntegral.integral_add hi1 hi0, intervalIntegral.integral_mul_const,
    integral_one_sub_cos_zero_pi, integral_log_abs_cos_sub_cos φ,
    integral_cos_mul_log_abs_cos_sub_cos φ,
    show (1 / Real.pi) *
        (Real.pi * Real.log (β / 2) + -Real.pi * Real.log 2 - -Real.pi * Real.cos φ) =
      Real.log (β / 2) - Real.log 2 + Real.cos φ by field_simp [Real.pi_ne_zero]; ring,
    log_half_sub_log_two hβ, hcosφ]
  dsimp only [u]; ring

/-- Exact evaluation of the logarithmic potential of `laguerreMeasure β` outside `[0, β]`
at `x = (β / 2) * (1 + cosh η)` (`η > 0`). -/
theorem integral_log_abs_sub_laguerreMeasure_of_gt_eq {β η : ℝ} (hβ : 0 < β) (hη : 0 < η) :
    ∫ y, Real.log |(β / 2) * (1 + Real.cosh η) - y| ∂laguerreMeasure β =
      Real.log (β / 4) + η + Real.exp (-η) := by
  rw [integral_laguerreMeasure_eq_intervalIntegral hβ
    (measurable_log_abs_sub ((β / 2) * (1 + Real.cosh η)))]
  have hcosh_pos : ∀ θ : ℝ, 0 < Real.cosh η - Real.cos θ := fun θ ↦
    sub_pos.mpr ((Real.cos_le_one θ).trans_lt (Real.one_lt_cosh.mpr hη.ne'))
  have hrew : (fun θ ↦ (1 - Real.cos θ) *
        Real.log |(β / 2) * (1 + Real.cosh η) - (β / 2) * (1 + Real.cos θ)|) =
      fun θ ↦ Real.log (β / 2) * (1 - Real.cos θ) +
        Real.log (Real.cosh η - Real.cos θ) * (1 - Real.cos θ) := funext fun θ ↦ by
    rw [show (β / 2) * (1 + Real.cosh η) - (β / 2) * (1 + Real.cos θ) =
        (β / 2) * (Real.cosh η - Real.cos θ) by ring, abs_mul,
      abs_of_pos (by positivity : 0 < β / 2), abs_of_pos (hcosh_pos θ),
      Real.log_mul (by positivity) (hcosh_pos θ).ne']; ring
  have hi1 : IntervalIntegrable (fun θ ↦ Real.log (β / 2) * (1 - Real.cos θ)) volume 0 Real.pi :=
    (continuous_const.mul (continuous_const.sub Real.continuous_cos)).intervalIntegrable 0 Real.pi
  have hi2 : IntervalIntegrable
      (fun θ ↦ Real.log (Real.cosh η - Real.cos θ) * (1 - Real.cos θ)) volume 0 Real.pi :=
    (((continuous_const.sub Real.continuous_cos).log fun θ ↦ (hcosh_pos θ).ne').mul
      (continuous_const.sub Real.continuous_cos)).intervalIntegrable 0 Real.pi
  rw [hrew, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
    integral_one_sub_cos_zero_pi, integral_log_cosh_sub_cos_mul hη,
    show (1 / Real.pi) * (Real.log (β / 2) * Real.pi + Real.pi * (η - Real.log 2 + Real.exp (-η))) =
      (Real.log (β / 2) - Real.log 2) + η + Real.exp (-η) by field_simp [Real.pi_ne_zero]; ring,
    log_half_sub_log_two hβ]

/-- Strict variational inequality for the logarithmic potential of `laguerreMeasure β` on `(β, ∞)`:
`∫ y, log |x - y| ∂(laguerreMeasure β) < 2 * x / β + log (β / 4) - 1`. -/
theorem integral_log_abs_sub_laguerreMeasure_of_gt {β x : ℝ} (hβ : 0 < β) (hx : β < x) :
    ∫ y, Real.log |x - y| ∂laguerreMeasure β < 2 * x / β + Real.log (β / 4) - 1 := by
  set u : ℝ := 2 * x / β - 1
  have hu : 1 < u := by
    dsimp only [u]; rw [lt_sub_iff_add_lt, one_add_one_eq_two, lt_div_iff₀ hβ]; linarith
  set η : ℝ := Real.arcosh u
  have hη : 0 < η := Real.arcosh_pos hu
  rw [show x = (β / 2) * (1 + Real.cosh η) by
      rw [Real.cosh_arcosh hu.le]; dsimp only [u]; field_simp [hβ.ne']; ring,
    integral_log_abs_sub_laguerreMeasure_of_gt_eq hβ hη,
    show 2 * ((β / 2) * (1 + Real.cosh η)) / β + Real.log (β / 4) - 1 =
      Real.log (β / 4) + Real.cosh η by field_simp [hβ.ne']; ring]
  linarith [Real.self_lt_sinh_iff.mpr hη, Real.sinh_sub_cosh η]

/-- At `θ = 1`, `gammaELPotential 1 γ μ x` simplifies to `(1 + γ) * ∫ y, log |x - y| ∂μ`. -/
theorem gammaELPotential_theta_one (γ : ℝ) (μ : Measure ℝ) (x : ℝ) :
    gammaELPotential 1 γ μ x = (1 + γ) * ∫ y, Real.log |x - y| ∂μ := by
  rw [gammaELPotential_def]; simp only [Real.rpow_one]; ring

/-- Complete analytical Euler--Lagrange variational theorem for Eq. (A2): for any `γ > 0`
(`β = 1 + γ`) and confining potential `V(x) = 2x`, `laguerreMeasure (1 + γ)` satisfies the strict
Euler--Lagrange conditions `SatisfiesGammaELStrict` on `[0, ∞)` with Lagrange multiplier
`ℓ = (1 + γ) * (log ((1 + γ) / 4) - 1)`. -/
theorem laguerreMeasure_satisfiesGammaELStrict {γ : ℝ} (hγ : 0 < γ) :
    SatisfiesGammaELStrict (fun x ↦ 2 * x) 1 γ ((1 + γ) * (Real.log ((1 + γ) / 4) - 1))
      (laguerreMeasure (1 + γ)) (Set.Ici (0 : ℝ)) := by
  have hβ : 0 < 1 + γ := by linarith
  rw [satisfiesGammaELStrict_iff]
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [support_laguerreMeasure hβ] at hx
    rw [gammaELPotential_theta_one, integral_log_abs_sub_laguerreMeasure_of_mem_Icc hβ hx]
    have hmul : (1 + γ) * (2 * x / (1 + γ)) = 2 * x := mul_div_cancel₀ (2 * x) hβ.ne'
    linarith
  · rw [Set.mem_sdiff, Set.mem_Ici, support_laguerreMeasure hβ, Set.mem_Icc, not_and_or,
      not_le, not_le] at hx
    rw [gammaELPotential_theta_one]
    have hlt := mul_lt_mul_of_pos_left
      (integral_log_abs_sub_laguerreMeasure_of_gt hβ (hx.2.resolve_left (not_lt.mpr hx.1))) hβ
    have hmul : (1 + γ) * (2 * x / (1 + γ)) = 2 * x := mul_div_cancel₀ (2 * x) hβ.ne'
    linarith

/-- Non-strict Euler--Lagrange variational condition `SatisfiesGammaEL` on `[0, ∞)` for
`laguerreMeasure (1 + γ)` (`γ > 0`) and `V(x) = 2x`. -/
theorem laguerreMeasure_satisfiesGammaEL {γ : ℝ} (hγ : 0 < γ) :
    SatisfiesGammaEL (fun x ↦ 2 * x) 1 γ ((1 + γ) * (Real.log ((1 + γ) / 4) - 1))
      (laguerreMeasure (1 + γ)) (Set.Ici (0 : ℝ)) :=
  (laguerreMeasure_satisfiesGammaELStrict hγ).to_nonStrict

end Papers.arxiv_2010_08856
