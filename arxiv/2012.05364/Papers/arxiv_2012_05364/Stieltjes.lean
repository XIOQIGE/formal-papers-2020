module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Scarabel, Odo Diekmann, Rossana
   Vermiglio, "Numerical bifurcation analysis of renewal equations via pseudospectral
   approximation", arXiv:2012.05364, https://arxiv.org/abs/2012.05364. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.VectorMeasure.BoundedVariation
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Papers.arxiv_2012_05364.Defs

import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.MeasureTheory.VectorMeasure.WithDensity
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.VectorMeasure.Integral
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Stieltjes Vector Measure and Pairing `⟨k, ψ⟩` on `NBV`

This module constructs the Stieltjes vector measure `NBVFun.stieltjesMeasure` associated with
`ψ ∈ NBVFun τ 𝕜`, the Stieltjes pairing `nbvPairing τ k ψ = ∫_{-τ}^0 k(-a) dψ(a)`, its
linearity and operator norm bound `‖⟨k, ψ⟩‖ ≤ ‖k‖_∞ ‖ψ‖_{NBV}`, the `AC₀` derivative-integral
formula, and evaluation against the Heaviside step `heavisideQ`.

## Main declarations

* `Papers.«arxiv-2012.05364».NBVFun.stieltjesMeasure`: the Stieltjes vector measure `dψ` on `ℝ`.
* `Papers.«arxiv-2012.05364».nbvPairing`: Stieltjes pairing `⟨k, ψ⟩ = ∫_{-τ}^0 k(-a) dψ(a)`.
* `Papers.«arxiv-2012.05364».norm_nbvPairing_le`: bound `‖⟨k, ψ⟩‖ ≤ C * ‖ψ‖`.
* `Papers.«arxiv-2012.05364».nbvPairing_eq_integral_deriv`: pairing formula for `ψ ∈ AC₀`.
* `Papers.«arxiv-2012.05364».nbvPairing_heavisideQ`: pairing against `q` yields `k 0`.

## Source correspondence

Formalizes the pairing `⟨k, ψ⟩` and its `AC₀` and Dirac-step evaluations from
`arXiv:2012.05364` (Section 4, lines 617–620, and Section 4.1, lines 839, 961–963).
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2012_05364

section NBVStieltjes

variable {τ : ℝ} {𝕜 : Type*} [RCLike 𝕜]

/-- Stieltjes vector measure `dψ` on `ℝ` associated with `ψ ∈ NBVFun τ 𝕜`. -/
def NBVFun.stieltjesMeasure [hτ : Fact (0 < τ)] (ψ : NBVFun τ 𝕜) : VectorMeasure ℝ 𝕜 :=
  (ψ.boundedVariationOn_univ hτ.out.le).vectorMeasure

/-- Definitional formula for `NBVFun.stieltjesMeasure`. -/
theorem NBVFun.stieltjesMeasure_def [hτ : Fact (0 < τ)] (ψ : NBVFun τ 𝕜) :
    ψ.stieltjesMeasure = (ψ.boundedVariationOn_univ hτ.out.le).vectorMeasure := by
  rfl

private theorem continuousLinearMap_mul_norm_le :
    ‖ContinuousLinearMap.mul ℝ 𝕜‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
  simp only [ContinuousLinearMap.mul_apply', one_mul]
  exact norm_mul_le x y

private theorem stieltjesMeasure_add [hτ : Fact (0 < τ)] (ψ₁ ψ₂ : NBVFun τ 𝕜) :
    (ψ₁ + ψ₂).stieltjesMeasure = ψ₁.stieltjesMeasure + ψ₂.stieltjesMeasure := by
  refine VectorMeasure.ext_of_generateFrom (Set.range Set.Iic) ?_
    (borel_eq_generateFrom_Iic (α := ℝ)) isPiSystem_Iic ?_
  · rintro _ ⟨x, rfl⟩
    have hv1 := ψ₁.boundedVariationOn_univ hτ.out.le
    have hv2 := ψ₂.boundedVariationOn_univ hτ.out.le
    have hr12 : Function.rightLim (ψ₁ + ψ₂ : NBVFun τ 𝕜) x =
        Function.rightLim ψ₁ x + Function.rightLim ψ₂ x := by
      have ht := ((hv1.tendsto_rightLim x).add (hv2.tendsto_rightLim x))
      exact rightLim_eq_of_tendsto (ht.congr fun y ↦ rfl)
    have hbot1 : limUnder atBot (ψ₁ : ℝ → 𝕜) = ψ₁ (-τ) :=
      Tendsto.limUnder_eq (tendsto_const_nhds.congr' (by
        filter_upwards [Iic_mem_atBot (-τ)] with θ hθ
        exact (ψ₁.apply_of_le_neg hθ).symm))
    have hbot2 : limUnder atBot (ψ₂ : ℝ → 𝕜) = ψ₂ (-τ) :=
      Tendsto.limUnder_eq (tendsto_const_nhds.congr' (by
        filter_upwards [Iic_mem_atBot (-τ)] with θ hθ
        exact (ψ₂.apply_of_le_neg hθ).symm))
    have hbot12 : limUnder atBot ((ψ₁ + ψ₂ : NBVFun τ 𝕜) : ℝ → 𝕜) = ψ₁ (-τ) + ψ₂ (-τ) :=
      Tendsto.limUnder_eq (tendsto_const_nhds.congr' (by
        filter_upwards [Iic_mem_atBot (-τ)] with θ hθ
        exact ((ψ₁ + ψ₂).apply_of_le_neg hθ).symm))
    simp only [NBVFun.stieltjesMeasure_def, BoundedVariationOn.vectorMeasure_Iic,
      add_apply, hr12, hbot1, hbot2, hbot12]
    abel
  · have hbot1 : limUnder atBot (ψ₁ : ℝ → 𝕜) = ψ₁ (-τ) :=
      Tendsto.limUnder_eq (tendsto_const_nhds.congr' (by
        filter_upwards [Iic_mem_atBot (-τ)] with θ hθ; exact (ψ₁.apply_of_le_neg hθ).symm))
    have hbot2 : limUnder atBot (ψ₂ : ℝ → 𝕜) = ψ₂ (-τ) :=
      Tendsto.limUnder_eq (tendsto_const_nhds.congr' (by
        filter_upwards [Iic_mem_atBot (-τ)] with θ hθ; exact (ψ₂.apply_of_le_neg hθ).symm))
    have hbot12 : limUnder atBot ((ψ₁ + ψ₂ : NBVFun τ 𝕜) : ℝ → 𝕜) = ψ₁ (-τ) + ψ₂ (-τ) :=
      Tendsto.limUnder_eq (tendsto_const_nhds.congr' (by
        filter_upwards [Iic_mem_atBot (-τ)] with θ hθ; exact ((ψ₁ + ψ₂).apply_of_le_neg hθ).symm))
    have htop1 : limUnder atTop (ψ₁ : ℝ → 𝕜) = 0 :=
      Tendsto.limUnder_eq (tendsto_const_nhds.congr' (by
        filter_upwards [Ici_mem_atTop (0 : ℝ)] with θ hθ; exact (ψ₁.apply_of_nonneg hθ).symm))
    have htop2 : limUnder atTop (ψ₂ : ℝ → 𝕜) = 0 :=
      Tendsto.limUnder_eq (tendsto_const_nhds.congr' (by
        filter_upwards [Ici_mem_atTop (0 : ℝ)] with θ hθ; exact (ψ₂.apply_of_nonneg hθ).symm))
    have htop12 : limUnder atTop ((ψ₁ + ψ₂ : NBVFun τ 𝕜) : ℝ → 𝕜) = 0 :=
      Tendsto.limUnder_eq (tendsto_const_nhds.congr' (by
        filter_upwards [Ici_mem_atTop (0 : ℝ)] with θ hθ
        exact ((ψ₁ + ψ₂).apply_of_nonneg hθ).symm))
    simp only [NBVFun.stieltjesMeasure_def, BoundedVariationOn.vectorMeasure_univ,
      add_apply, hbot1, hbot2, hbot12, htop1, htop2, htop12]
    abel

private theorem stieltjesMeasure_smul [hτ : Fact (0 < τ)] (c : 𝕜) (ψ : NBVFun τ 𝕜) :
    (c • ψ).stieltjesMeasure = c • ψ.stieltjesMeasure := by
  refine VectorMeasure.ext_of_generateFrom (Set.range Set.Iic) ?_
    (borel_eq_generateFrom_Iic (α := ℝ)) isPiSystem_Iic ?_
  · rintro _ ⟨x, rfl⟩
    have hv := ψ.boundedVariationOn_univ hτ.out.le
    have hrc : Function.rightLim (c • ψ : NBVFun τ 𝕜) x = c * Function.rightLim ψ x := by
      have ht := (tendsto_const_nhds (x := c)).mul (hv.tendsto_rightLim x)
      exact rightLim_eq_of_tendsto (ht.congr fun y ↦ rfl)
    have hbot : limUnder atBot (ψ : ℝ → 𝕜) = ψ (-τ) :=
      Tendsto.limUnder_eq (tendsto_const_nhds.congr' (by
        filter_upwards [Iic_mem_atBot (-τ)] with θ hθ; exact (ψ.apply_of_le_neg hθ).symm))
    have hbotc : limUnder atBot ((c • ψ : NBVFun τ 𝕜) : ℝ → 𝕜) = c * ψ (-τ) :=
      Tendsto.limUnder_eq (tendsto_const_nhds.congr' (by
        filter_upwards [Iic_mem_atBot (-τ)] with θ hθ
        exact ((c • ψ).apply_of_le_neg hθ).symm))
    simp only [NBVFun.stieltjesMeasure_def, BoundedVariationOn.vectorMeasure_Iic,
      smul_apply, smul_eq_mul, hrc, hbot, hbotc, mul_sub]
  · have hbot : limUnder atBot (ψ : ℝ → 𝕜) = ψ (-τ) :=
      Tendsto.limUnder_eq (tendsto_const_nhds.congr' (by
        filter_upwards [Iic_mem_atBot (-τ)] with θ hθ; exact (ψ.apply_of_le_neg hθ).symm))
    have hbotc : limUnder atBot ((c • ψ : NBVFun τ 𝕜) : ℝ → 𝕜) = c * ψ (-τ) :=
      Tendsto.limUnder_eq (tendsto_const_nhds.congr' (by
        filter_upwards [Iic_mem_atBot (-τ)] with θ hθ
        exact ((c • ψ).apply_of_le_neg hθ).symm))
    have htop : limUnder atTop (ψ : ℝ → 𝕜) = 0 :=
      Tendsto.limUnder_eq (tendsto_const_nhds.congr' (by
        filter_upwards [Ici_mem_atTop (0 : ℝ)] with θ hθ; exact (ψ.apply_of_nonneg hθ).symm))
    have htopc : limUnder atTop ((c • ψ : NBVFun τ 𝕜) : ℝ → 𝕜) = 0 :=
      Tendsto.limUnder_eq (tendsto_const_nhds.congr' (by
        filter_upwards [Ici_mem_atTop (0 : ℝ)] with θ hθ
        exact ((c • ψ).apply_of_nonneg hθ).symm))
    simp only [NBVFun.stieltjesMeasure_def, BoundedVariationOn.vectorMeasure_univ,
      smul_apply, smul_eq_mul, hbot, hbotc, htop, htopc, mul_sub, mul_zero]

private theorem stieltjesMeasure_neg [hτ : Fact (0 < τ)] (ψ : NBVFun τ 𝕜) :
    (-ψ).stieltjesMeasure = -ψ.stieltjesMeasure := by
  have h1 : (-ψ : NBVFun τ 𝕜) = (-1 : 𝕜) • ψ := by ext θ; simp
  rw [h1, stieltjesMeasure_smul, neg_one_smul 𝕜 ψ.stieltjesMeasure]

private theorem stieltjesMeasure_sub [hτ : Fact (0 < τ)] (ψ₁ ψ₂ : NBVFun τ 𝕜) :
    (ψ₁ - ψ₂).stieltjesMeasure = ψ₁.stieltjesMeasure - ψ₂.stieltjesMeasure := by
  rw [sub_eq_add_neg, stieltjesMeasure_add, stieltjesMeasure_neg, ← sub_eq_add_neg]

private theorem ae_mem_Icc_stieltjesMeasure [hτ : Fact (0 < τ)] (ψ : NBVFun τ 𝕜) :
    ∀ᵐ a ∂ψ.stieltjesMeasure.variation, a ∈ Set.Icc (-τ) 0 := by
  rw [ae_iff]
  have hsub : {a : ℝ | a ∉ Set.Icc (-τ) 0} = Set.Iio (-τ) ∪ Set.Ioi 0 := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi,
      not_and_or, not_le]
  rw [hsub]
  have hL : ψ.stieltjesMeasure.variation (Set.Iio (-τ)) = 0 := by
    have hle := BoundedVariationOn.variation_vectorMeasure_Iio_le
      (ψ.boundedVariationOn_univ hτ.out.le) (a := -τ)
    have h0 : eVariationOn (ψ : ℝ → 𝕜) (Set.Iio (-τ)) = 0 :=
      eVariationOn.constant_on (Set.subsingleton_of_forall_eq (ψ (-τ))
        (by rintro _ ⟨x, hx, rfl⟩; exact ψ.apply_of_le_neg hx.le))
    exact le_antisymm (hle.trans h0.le) bot_le
  have hR : ψ.stieltjesMeasure.variation (Set.Ioi 0) = 0 := by
    have hle := BoundedVariationOn.variation_vectorMeasure_Ioi_le
      (ψ.boundedVariationOn_univ hτ.out.le) (a := 0)
    have h0 : eVariationOn (ψ : ℝ → 𝕜) (Set.Ioi 0) = 0 :=
      eVariationOn.constant_on (Set.subsingleton_of_forall_eq (0 : 𝕜)
        (by rintro _ ⟨x, hx, rfl⟩; exact ψ.apply_of_nonneg hx.le))
    exact le_antisymm (hle.trans h0.le) bot_le
  exact measure_union_null hL hR

/-- Stieltjes pairing `⟨k, ψ⟩ = ∫_{-τ}^0 k(-a) dψ(a)` between `k : ℝ → 𝕜` and `ψ ∈ NBVFun τ 𝕜`. -/
def nbvPairing (τ : ℝ) [Fact (0 < τ)] (k : ℝ → 𝕜) (ψ : NBVFun τ 𝕜) : 𝕜 :=
  ∫ᵛ a, k (-a) ∂[ContinuousLinearMap.mul ℝ 𝕜; ψ.stieltjesMeasure]

/-- Definitional formula for `nbvPairing`. -/
theorem nbvPairing_def [Fact (0 < τ)] (k : ℝ → 𝕜) (ψ : NBVFun τ 𝕜) :
    nbvPairing τ k ψ = ∫ᵛ a, k (-a) ∂[ContinuousLinearMap.mul ℝ 𝕜; ψ.stieltjesMeasure] := by
  rfl

/-- Integrability of `(fun a ↦ k (-a))` against `ψ.stieltjesMeasure` when `k` is strongly
measurable and bounded on `[0, τ]`. -/
theorem integrable_nbvPairing [hτ : Fact (0 < τ)] {k : ℝ → 𝕜}
    (hk_meas : StronglyMeasurable k) {C : ℝ} (hk_bound : ∀ a ∈ Set.Icc 0 τ, ‖k a‖ ≤ C)
    (ψ : NBVFun τ 𝕜) :
    ψ.stieltjesMeasure.Integrable (fun a ↦ k (-a)) := by
  have : IsFiniteMeasure ψ.stieltjesMeasure.variation := by
    rw [NBVFun.stieltjesMeasure_def]; infer_instance
  refine MeasureTheory.Integrable.of_bound
    (hk_meas.comp_measurable measurable_neg).aestronglyMeasurable C ?_
  filter_upwards [ae_mem_Icc_stieltjesMeasure ψ] with a ha
  exact hk_bound (-a) ⟨by linarith [ha.2], by linarith [ha.1]⟩

/-- Additivity of `nbvPairing` in its right argument. -/
theorem nbvPairing_add_right [hτ : Fact (0 < τ)] {k : ℝ → 𝕜}
    (hk_meas : StronglyMeasurable k) {C : ℝ} (hk_bound : ∀ a ∈ Set.Icc 0 τ, ‖k a‖ ≤ C)
    (ψ₁ ψ₂ : NBVFun τ 𝕜) :
    nbvPairing τ k (ψ₁ + ψ₂) = nbvPairing τ k ψ₁ + nbvPairing τ k ψ₂ := by
  rw [nbvPairing_def, nbvPairing_def, nbvPairing_def, stieltjesMeasure_add]
  exact VectorMeasure.integral_add_vectorMeasure
    (integrable_nbvPairing hk_meas hk_bound ψ₁)
    (integrable_nbvPairing hk_meas hk_bound ψ₂)

/-- Subtraction in the right argument of `nbvPairing`. -/
theorem nbvPairing_sub_right [hτ : Fact (0 < τ)] {k : ℝ → 𝕜}
    (hk_meas : StronglyMeasurable k) {C : ℝ} (hk_bound : ∀ a ∈ Set.Icc 0 τ, ‖k a‖ ≤ C)
    (ψ₁ ψ₂ : NBVFun τ 𝕜) :
    nbvPairing τ k (ψ₁ - ψ₂) = nbvPairing τ k ψ₁ - nbvPairing τ k ψ₂ := by
  rw [nbvPairing_def, nbvPairing_def, nbvPairing_def, stieltjesMeasure_sub]
  exact VectorMeasure.integral_sub_vectorMeasure
    (integrable_nbvPairing hk_meas hk_bound ψ₁)
    (integrable_nbvPairing hk_meas hk_bound ψ₂)

/-- Scalar homogeneity in the right argument of `nbvPairing`. -/
theorem nbvPairing_smul_right [hτ : Fact (0 < τ)] (k : ℝ → 𝕜) (c : 𝕜) (ψ : NBVFun τ 𝕜) :
    nbvPairing τ k (c • ψ) = c * nbvPairing τ k ψ := by
  rw [nbvPairing_def, nbvPairing_def, stieltjesMeasure_smul]
  have h := VectorMeasure.integral_smul_vectorMeasure_of_smul_right (𝕜 := 𝕜)
    (B := ContinuousLinearMap.mul ℝ 𝕜) (fun r x y ↦ by simp [smul_eq_mul, mul_left_comm])
    c (fun a ↦ k (-a)) (μ := ψ.stieltjesMeasure)
  rw [h, smul_eq_mul]

/-- Operator bound `‖⟨k, ψ⟩‖ ≤ C * ‖ψ‖` whenever `‖k a‖ ≤ C` on `[0, τ]`. -/
theorem norm_nbvPairing_le [hτ : Fact (0 < τ)] {k : ℝ → 𝕜} {C : ℝ}
    (hk_bound : ∀ a ∈ Set.Icc 0 τ, ‖k a‖ ≤ C) (ψ : NBVFun τ 𝕜) :
    ‖nbvPairing τ k ψ‖ ≤ C * ‖ψ‖ := by
  have : IsFiniteMeasure ψ.stieltjesMeasure.variation := by
    rw [NBVFun.stieltjesMeasure_def]; infer_instance
  rw [nbvPairing_def]
  have h1 := VectorMeasure.norm_integral_le_of_norm_le_const (μ := ψ.stieltjesMeasure)
    (f := fun a ↦ k (-a)) (B := ContinuousLinearMap.mul ℝ 𝕜) (C := C) (by
      filter_upwards [ae_mem_Icc_stieltjesMeasure ψ] with a ha
      exact hk_bound (-a) ⟨by linarith [ha.2], by linarith [ha.1]⟩)
  have hvar : ψ.stieltjesMeasure.variation.real Set.univ ≤ ‖ψ‖ := by
    have hle := BoundedVariationOn.variation_vectorMeasure_univ_le
      (ψ.boundedVariationOn_univ hτ.out.le)
    rw [ψ.eVariationOn_univ_eq hτ.out.le, ← ψ.ofReal_norm] at hle
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal (norm_nonneg ψ))
  have hC : 0 ≤ C := (norm_nonneg (k 0)).trans (hk_bound 0 ⟨le_rfl, hτ.out.le⟩)
  calc
    ‖∫ᵛ a, k (-a) ∂[ContinuousLinearMap.mul ℝ 𝕜; ψ.stieltjesMeasure]‖
      ≤ C * ‖ContinuousLinearMap.mul ℝ 𝕜‖ * ψ.stieltjesMeasure.variation.real Set.univ := h1
    _ ≤ C * 1 * ‖ψ‖ := by
      gcongr
      · exact continuousLinearMap_mul_norm_le
    _ = C * ‖ψ‖ := by ring

private theorem stieltjesMeasure_eq_withDensityᵥ_of_isAC0 [hτ : Fact (0 < τ)]
    {ψ : NBVFun τ 𝕜} (hψ : IsAC0 ψ) :
    ψ.stieltjesMeasure =
      volume.withDensityᵥ ((Set.Icc (-τ) 0).indicator (deriv ψ)) := by
  have hcont := hψ.continuous hτ.out.le
  have hint : Integrable ((Set.Icc (-τ) 0).indicator (deriv ψ)) volume := by
    rw [integrable_indicator_iff measurableSet_Icc]
    have hi : IntegrableOn (deriv ψ) (Set.Ioc (-τ) 0) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [hτ.out])).mp
        hψ.intervalIntegrable_deriv
    rwa [integrableOn_Icc_iff_integrableOn_Ioc]
  have h_Iic : ∀ x : ℝ, (volume.withDensityᵥ ((Set.Icc (-τ) 0).indicator (deriv ψ))) (Set.Iic x) =
      ψ x - ψ (-τ) := by
    intro x
    rw [withDensityᵥ_apply hint measurableSet_Iic,
      setIntegral_indicator measurableSet_Icc]
    by_cases hx1 : x ≤ -τ
    · have hinter : Set.Iic x ∩ Set.Icc (-τ) 0 ⊆ ({-τ} : Set ℝ) := by
        intro y hy
        simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc] at hy
        simp only [Set.mem_singleton_iff]
        linarith [hy.1, hy.2.1]
      have hnull : volume (Set.Iic x ∩ Set.Icc (-τ) 0) = 0 :=
        measure_mono_null hinter (measure_singleton _)
      rw [Measure.restrict_eq_zero.mpr hnull, integral_zero_measure, ψ.apply_of_le_neg hx1,
        sub_self]
    · have hx1' : -τ ≤ x := le_of_not_ge hx1
      by_cases hx2 : x ≤ 0
      · have hinter : Set.Iic x ∩ Set.Icc (-τ) 0 = Set.Icc (-τ) x := by
          ext y; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]; constructor
          · rintro ⟨hy1, hy2, _⟩; exact ⟨hy2, hy1⟩
          · rintro ⟨hy1, hy2⟩; exact ⟨hy2, hy1, hy2.trans hx2⟩
        rw [hinter, ← MeasureTheory.restrict_Ioc_eq_restrict_Icc,
          ← intervalIntegral.integral_of_le hx1']
        exact (hψ.absolutelyContinuousOnInterval.mono (by
          rw [Set.uIcc_of_le hx1', Set.uIcc_of_le (by linarith [hτ.out])]
          exact Set.Icc_subset_Icc_right hx2)).integral_deriv_eq_sub_of_finiteDimensional
      · have hx2' : 0 ≤ x := le_of_not_ge hx2
        have hinter : Set.Iic x ∩ Set.Icc (-τ) 0 = Set.Icc (-τ) 0 := by
          ext y; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]; constructor
          · rintro ⟨_, hy⟩; exact hy
          · rintro hy; exact ⟨hy.2.trans hx2', hy⟩
        rw [hinter, ← MeasureTheory.restrict_Ioc_eq_restrict_Icc,
          ← intervalIntegral.integral_of_le (neg_nonpos.mpr hτ.out.le),
          hψ.absolutelyContinuousOnInterval.integral_deriv_eq_sub_of_finiteDimensional,
          ψ.apply_of_nonneg hx2', ψ.apply_zero]
  refine VectorMeasure.ext_of_generateFrom (Set.range Set.Iic) ?_
    (borel_eq_generateFrom_Iic (α := ℝ)) isPiSystem_Iic ?_
  · rintro _ ⟨x, rfl⟩
    have hbot : limUnder atBot (ψ : ℝ → 𝕜) = ψ (-τ) :=
      Tendsto.limUnder_eq (tendsto_const_nhds.congr' (by
        filter_upwards [Iic_mem_atBot (-τ)] with θ hθ; exact (ψ.apply_of_le_neg hθ).symm))
    have hrc : Function.rightLim (ψ : ℝ → 𝕜) x = ψ x :=
      rightLim_eq_of_tendsto (hcont.continuousAt.mono_left nhdsWithin_le_nhds)
    rw [NBVFun.stieltjesMeasure_def, BoundedVariationOn.vectorMeasure_Iic, hrc, hbot, h_Iic x]
  · have hbot : limUnder atBot (ψ : ℝ → 𝕜) = ψ (-τ) :=
      Tendsto.limUnder_eq (tendsto_const_nhds.congr' (by
        filter_upwards [Iic_mem_atBot (-τ)] with θ hθ; exact (ψ.apply_of_le_neg hθ).symm))
    have htop : limUnder atTop (ψ : ℝ → 𝕜) = 0 :=
      Tendsto.limUnder_eq (tendsto_const_nhds.congr' (by
        filter_upwards [Ici_mem_atTop (0 : ℝ)] with θ hθ; exact (ψ.apply_of_nonneg hθ).symm))
    rw [NBVFun.stieltjesMeasure_def, BoundedVariationOn.vectorMeasure_univ, hbot, htop,
      withDensityᵥ_apply hint MeasurableSet.univ, setIntegral_univ,
      integral_indicator measurableSet_Icc, ← MeasureTheory.restrict_Ioc_eq_restrict_Icc,
      ← intervalIntegral.integral_of_le (by linarith [hτ.out]),
      hψ.absolutelyContinuousOnInterval.integral_deriv_eq_sub_of_finiteDimensional, ψ.apply_zero]

/-- For `ψ ∈ AC₀`, `⟨k, ψ⟩ = ∫_{-τ}^0 k(-a) ψ'(a) da`. -/
theorem nbvPairing_eq_integral_deriv [hτ : Fact (0 < τ)] (k : ℝ → 𝕜) {ψ : NBVFun τ 𝕜}
    (hψ : IsAC0 ψ) :
    nbvPairing τ k ψ = ∫ a in (-τ)..0, k (-a) * deriv ψ a := by
  have hint : Integrable ((Set.Icc (-τ) 0).indicator (deriv ψ)) volume := by
    rw [integrable_indicator_iff measurableSet_Icc]
    have hi : IntegrableOn (deriv ψ) (Set.Ioc (-τ) 0) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [hτ.out])).mp
        hψ.intervalIntegrable_deriv
    rwa [integrableOn_Icc_iff_integrableOn_Ioc]
  rw [nbvPairing_def, stieltjesMeasure_eq_withDensityᵥ_of_isAC0 hψ,
    VectorMeasure.integral_mul_withDensityᵥ hint]
  have hprod : (fun a ↦ k (-a) * (Set.Icc (-τ) 0).indicator (deriv ψ) a) =
      (Set.Icc (-τ) 0).indicator (fun a ↦ k (-a) * deriv ψ a) := by
    ext a
    by_cases ha : a ∈ Set.Icc (-τ) 0 <;> simp [ha]
  rw [hprod, integral_indicator measurableSet_Icc, ← MeasureTheory.restrict_Ioc_eq_restrict_Icc,
    ← intervalIntegral.integral_of_le (by linarith [hτ.out])]

/-- Pairing against the Heaviside element evaluates at `0`: `⟨k, q⟩ = k 0`. -/
theorem nbvPairing_heavisideQ [hτ : Fact (0 < τ)] (k : ℝ → 𝕜) :
    nbvPairing τ k (heavisideQ τ 𝕜) = k 0 := by
  have hst : (heavisideQ τ 𝕜).stieltjesMeasure = VectorMeasure.dirac 0 (1 : 𝕜) := by
    refine VectorMeasure.ext_of_generateFrom (Set.range Set.Iic) ?_
      (borel_eq_generateFrom_Iic (α := ℝ)) isPiSystem_Iic ?_
    · rintro _ ⟨x, rfl⟩
      have hr : Function.rightLim (heavisideQ τ 𝕜 : ℝ → 𝕜) x = if x < 0 then (-1 : 𝕜) else 0 := by
        by_cases hx : x < 0
        · have ht : Tendsto (heavisideQ τ 𝕜 : ℝ → 𝕜) (𝓝[>] x) (𝓝 (-1 : 𝕜)) :=
            tendsto_const_nhds.congr' (by
              filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hx)] with y hy
              exact ((heavisideQ_apply (τ := τ) (𝕜 := 𝕜) y).trans
                (by simp [mem_Iio.mp hy])).symm)
          simpa [hx] using rightLim_eq_of_tendsto ht
        · have hx0 : 0 ≤ x := le_of_not_gt hx
          have ht : Tendsto (heavisideQ τ 𝕜 : ℝ → 𝕜) (𝓝[>] x) (𝓝 (0 : 𝕜)) :=
            tendsto_const_nhds.congr' (by
              filter_upwards [self_mem_nhdsWithin] with y (hy : x < y)
              exact ((heavisideQ τ 𝕜).apply_of_nonneg (hx0.trans hy.le)).symm)
          simpa [hx] using rightLim_eq_of_tendsto ht
      have hbot : limUnder atBot (heavisideQ τ 𝕜 : ℝ → 𝕜) = -1 :=
        Tendsto.limUnder_eq (tendsto_const_nhds.congr' (by
          filter_upwards [Iic_mem_atBot (-τ)] with θ hθ
          exact ((heavisideQ τ 𝕜).apply_of_le_neg hθ |>.trans
            (by simp [heavisideQ_apply, hτ.out])).symm))
      rw [NBVFun.stieltjesMeasure_def, BoundedVariationOn.vectorMeasure_Iic, hr, hbot]
      by_cases hx : 0 ≤ x
      · have hnot : ¬ x < 0 := not_lt.mpr hx
        rw [VectorMeasure.dirac_apply_of_mem measurableSet_Iic (Set.mem_Iic.mpr hx)]
        simp [hnot]
      · have hlt : x < 0 := lt_of_not_ge hx
        rw [VectorMeasure.dirac_apply_of_notMem (by simpa [Set.mem_Iic] using hx)]
        simp [hlt]
    · have hbot : limUnder atBot (heavisideQ τ 𝕜 : ℝ → 𝕜) = -1 :=
        Tendsto.limUnder_eq (tendsto_const_nhds.congr' (by
          filter_upwards [Iic_mem_atBot (-τ)] with θ hθ
          exact ((heavisideQ τ 𝕜).apply_of_le_neg hθ |>.trans
            (by simp [heavisideQ_apply, hτ.out])).symm))
      have htop : limUnder atTop (heavisideQ τ 𝕜 : ℝ → 𝕜) = 0 :=
        Tendsto.limUnder_eq (tendsto_const_nhds.congr' (by
          filter_upwards [Ici_mem_atTop (0 : ℝ)] with θ hθ
          exact ((heavisideQ τ 𝕜).apply_of_nonneg hθ).symm))
      rw [NBVFun.stieltjesMeasure_def, BoundedVariationOn.vectorMeasure_univ, hbot, htop,
        VectorMeasure.dirac_apply_of_mem MeasurableSet.univ (Set.mem_univ _)]
      ring
  rw [nbvPairing_def, hst, VectorMeasure.integral_dirac]
  simp

end NBVStieltjes

end Papers.arxiv_2012_05364
