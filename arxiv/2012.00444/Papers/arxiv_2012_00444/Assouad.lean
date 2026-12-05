module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arlene K. H. Kim, Adityanand Guntuboyina,
   "Minimax bounds for estimating multivariate Gaussian location mixtures", arXiv:2012.00444,
   https://arxiv.org/abs/2012.00444. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_00444.RisksAndKernels
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Mathlib.InformationTheory.Hamming

import PaperLib.Statistics.HighDimensional.MetricAssouad
import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation

/-!
# Assouad's Minimax Lower Bound for Squared L² and Hellinger Losses

Minimax lower bounds over Boolean hypercube subfamilies for squared $L^2$ risk (`l2MinimaxRisk`)
and squared Hellinger risk (`hellingerMinimaxRisk`), together with the exact $\chi^2$-divergence
formula for Lebesgue densities, following Kim and Guntuboyina (*Minimax bounds for estimating
multivariate Gaussian location mixtures*, `arXiv:2012.00444v1`).

## Main declarations

- `Papers.«arxiv-2012.00444».chiSqDiv_withDensity_eq`: exact $\chi^2$-divergence formula
  $\chi^2(f \| g) = \int^- (f(x) - g(x))^2 / g(x)\,dx$ for nonnegative integrable densities
  `f, g` with `0 < g x` everywhere.
- `Papers.«arxiv-2012.00444».assouad_l2MinimaxRisk_ge` and
  `Papers.«arxiv-2012.00444».assouad_hellingerMinimaxRisk_ge`: Assouad minimax lower bounds
  `(N / 8) * α * γ` parameterized by separation constant `α`, neighboring $\chi^2$-divergence
  bound `β`, and overlap `γ ≤ 1 - √((n / 2) * β)`.
- `Papers.«arxiv-2012.00444».assouad_l2MinimaxRisk_ge_min` and
  `Papers.«arxiv-2012.00444».assouad_hellingerMinimaxRisk_ge_min`: minimum-ratio forms
  matching `\eqref{assouad.eq}` over distinct pairs `τ ≠ τ'` and Hamming neighbors
  `hammingDist τ τ' = 1`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2012.00444v1`):
- Section 3.1, Lemma 3.1 (`\label{assouad}`, `\eqref{assouad.eq}`, lines 564–586):
  `chiSqDiv_withDensity_eq`, `assouad_l2MinimaxRisk_ge`, `assouad_hellingerMinimaxRisk_ge`,
  `assouad_l2MinimaxRisk_ge_min`, `assouad_hellingerMinimaxRisk_ge_min`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2012_00444

/-! ### 1. Chi-Squared Divergence of Lebesgue Densities -/

section ChiSqDensity

private lemma isFiniteMeasure_withDensity_ofReal {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_nn : ∀ x, 0 ≤ f x)
    (hf_int : Integrable f volume) :
    IsFiniteMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf_int (.of_forall hf_nn)]
  exact ENNReal.ofReal_lt_top

/-- Exact $\chi^2$-divergence between Lebesgue probability/integrable densities `f` and `g` with
`0 ≤ f x` and `0 < g x` everywhere:
`chiSqDiv (volume.withDensity (ofReal ∘ f)) (volume.withDensity (ofReal ∘ g))` equals
`∫⁻ x, ENNReal.ofReal ((f x - g x) ^ 2 / g x)`. -/
theorem chiSqDiv_withDensity_eq {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nn : ∀ x, 0 ≤ f x) (hg_pos : ∀ x, 0 < g x)
    (hf_int : Integrable f volume) (hg_int : Integrable g volume) :
    chiSqDiv (volume.withDensity fun x ↦ ENNReal.ofReal (f x))
      (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) =
      ∫⁻ x : EuclideanSpace ℝ (Fin d), ENNReal.ofReal ((f x - g x) ^ 2 / g x) := by
  let μ := volume.withDensity fun x : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (f x)
  let ν := volume.withDensity fun x : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (g x)
  have : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hf_nn hf_int
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal (fun x ↦ (hg_pos x).le) hg_int
  have hμ_ac : μ ≪ volume := withDensity_absolutelyContinuous volume _
  have hν_ac : ν ≪ volume := withDensity_absolutelyContinuous volume _
  have hvol_ac : volume ≪ ν := withDensity_absolutelyContinuous'
    hg_meas.ennreal_ofReal.aemeasurable
    (.of_forall fun x ↦ (ENNReal.ofReal_pos.mpr (hg_pos x)).ne')
  have hμν : μ ≪ ν := hμ_ac.trans hvol_ac
  rw [chiSqDiv_of_ac hμν]
  have hrn₁ : μ.rnDeriv volume =ᵐ[volume] fun x ↦ ENNReal.ofReal (f x) :=
    Measure.rnDeriv_withDensity volume hf_meas.ennreal_ofReal
  have hrn₂ : μ.rnDeriv ν =ᵐ[volume] fun x ↦ (ENNReal.ofReal (g x))⁻¹ * μ.rnDeriv volume x :=
    Measure.rnDeriv_withDensity_right μ volume hg_meas.ennreal_ofReal.aemeasurable
      (.of_forall fun x ↦ (ENNReal.ofReal_pos.mpr (hg_pos x)).ne')
      (.of_forall fun _ ↦ ENNReal.ofReal_ne_top)
  have hrn_vol : μ.rnDeriv ν =ᵐ[volume] fun x ↦ ENNReal.ofReal (f x) / ENNReal.ofReal (g x) := by
    filter_upwards [hrn₁, hrn₂] with x hx₁ hx₂
    rw [hx₂, hx₁, mul_comm, div_eq_mul_inv]
  have hrn_ν : μ.rnDeriv ν =ᵐ[ν] fun x ↦ ENNReal.ofReal (f x) / ENNReal.ofReal (g x) :=
    hν_ac.ae_eq hrn_vol
  have hcongr : ∫⁻ x, ENNReal.ofReal (((μ.rnDeriv ν x).toReal - 1) ^ 2) ∂ν =
      ∫⁻ x,
        ENNReal.ofReal (((ENNReal.ofReal (f x) / ENNReal.ofReal (g x)).toReal - 1) ^ 2) ∂ν := by
    refine lintegral_congr_ae ?_
    filter_upwards [hrn_ν] with x hx
    rw [hx]
  have hφ_meas : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (((ENNReal.ofReal (f x) / ENNReal.ofReal (g x)).toReal - 1) ^ 2) := by
    have hq : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (f x) / ENNReal.ofReal (g x) := by
      simp_rw [div_eq_mul_inv]
      exact hf_meas.ennreal_ofReal.mul hg_meas.ennreal_ofReal.inv
    exact ((hq.ennreal_toReal.sub measurable_const).pow_const 2).ennreal_ofReal
  rw [hcongr, lintegral_withDensity_eq_lintegral_mul volume hg_meas.ennreal_ofReal hφ_meas]
  refine lintegral_congr fun x ↦ ?_
  have hg0 : g x ≠ 0 := (hg_pos x).ne'
  have hdiv : (ENNReal.ofReal (f x) / ENNReal.ofReal (g x)).toReal = f x / g x := by
    rw [ENNReal.toReal_div, ENNReal.toReal_ofReal (hf_nn x),
      ENNReal.toReal_ofReal (hg_pos x).le]
  rw [Pi.mul_apply, hdiv]
  have halg : (f x / g x - 1) ^ 2 = (f x - g x) ^ 2 / g x ^ 2 := by
    field_simp [hg0]
  rw [halg, ← ENNReal.ofReal_mul (hg_pos x).le]
  congr 1
  field_simp [hg0]

end ChiSqDensity

/-! ### 2. TV Overlap Bridge and L²-Space Assouad Reduction -/

section AssouadHelpers

private lemma one_sub_probTvDist_densitySampleMeasure_ge {d n : ℕ}
    {f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf₁_nn : ∀ x, 0 ≤ f₁ x) (hf₁_int : Integrable f₁ volume) (hf₁_one : ∫ x, f₁ x = 1)
    (hf₂_nn : ∀ x, 0 ≤ f₂ x) (hf₂_int : Integrable f₂ volume) (hf₂_one : ∫ x, f₂ x = 1)
    {β γ : ℝ} (hβ : 0 ≤ β)
    (hchi : chiSqDiv (volume.withDensity fun x ↦ ENNReal.ofReal (f₁ x))
      (volume.withDensity fun x ↦ ENNReal.ofReal (f₂ x)) ≤ ENNReal.ofReal β)
    (hγ : γ ≤ 1 - Real.sqrt ((n : ℝ) / 2 * β)) :
    γ ≤ 1 - probTvDist (densitySampleMeasure d n f₁) (densitySampleMeasure d n f₂) := by
  let q₁ := volume.withDensity fun x : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (f₁ x)
  let q₂ := volume.withDensity fun x : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (f₂ x)
  have : IsProbabilityMeasure q₁ :=
    withDensity_isProbabilityMeasure_of_density hf₁_nn hf₁_int hf₁_one
  have : IsProbabilityMeasure q₂ :=
    withDensity_isProbabilityMeasure_of_density hf₂_nn hf₂_int hf₂_one
  have : IsProbabilityMeasure (densitySampleMeasure d n f₁) :=
    densitySampleMeasure_isProbabilityMeasure_of_density n hf₁_nn hf₁_int hf₁_one
  have : IsProbabilityMeasure (densitySampleMeasure d n f₂) :=
    densitySampleMeasure_isProbabilityMeasure_of_density n hf₂_nn hf₂_int hf₂_one
  have hkl_pi : klDiv (densitySampleMeasure d n f₁) (densitySampleMeasure d n f₂) =
      (n : ℝ≥0∞) * klDiv q₁ q₂ := by
    rw [densitySampleMeasure_def, densitySampleMeasure_def]
    exact klDiv_pi_fin_const q₁ q₂ n
  have hkl_le : klDiv (densitySampleMeasure d n f₁) (densitySampleMeasure d n f₂) ≤
      ENNReal.ofReal ((n : ℝ) * β) := by
    rw [hkl_pi, ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
    exact mul_le_mul_right ((klDiv_le_chiSqDiv (μ := q₁) (ν := q₂)).trans hchi) _
  have hkl_ne_top :
      klDiv (densitySampleMeasure d n f₁) (densitySampleMeasure d n f₂) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl_le
  have hkl_toReal :
      (klDiv (densitySampleMeasure d n f₁) (densitySampleMeasure d n f₂)).toReal ≤
        (n : ℝ) * β := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl_le
    rwa [ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg n) hβ)] at h
  have htv_le :
      probTvDist (densitySampleMeasure d n f₁) (densitySampleMeasure d n f₂) ≤
        Real.sqrt ((n : ℝ) / 2 * β) := by
    refine (probTvDist_le_sqrt_half_klDiv hkl_ne_top).trans (Real.sqrt_le_sqrt ?_)
    linarith
  linarith

private lemma memLp_two_of_lintegral_sq_lt_top {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_meas : Measurable g)
    (hlt : ∫⁻ x : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (g x ^ 2) < ⊤) :
    MemLp g 2 volume := by
  refine (memLp_two_iff_integrable_sq hg_meas.aestronglyMeasurable).2
    ⟨(hg_meas.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖g x ^ 2‖ₑ) =
      fun x ↦ ENNReal.ofReal (g x ^ 2) := by
    ext x
    rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
  rwa [heq]

private lemma lintegral_sq_lt_top_of_memLp_two {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : MemLp g 2 volume) :
    ∫⁻ x : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (g x ^ 2) < ⊤ := by
  have hint := (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).1 hg
  have hfin := hint.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_eNorm] at hfin
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖g x ^ 2‖ₑ) =
      fun x ↦ ENNReal.ofReal (g x ^ 2) := by
    ext x
    rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
  rwa [heq] at hfin

private lemma l2SqLoss_eq_top_of_lintegral_sq_eq_top {d : ℕ}
    {g h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_top : ∫⁻ x : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (g x ^ 2) = ⊤)
    (hh_meas : Measurable h) (hh : MemLp h 2 volume) :
    l2SqLoss d g h = ⊤ := by
  have hh_lt : ∫⁻ x : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (h x ^ 2) < ⊤ :=
    lintegral_sq_lt_top_of_memLp_two hh
  have hpt : ∀ x : EuclideanSpace ℝ (Fin d),
      ENNReal.ofReal (g x ^ 2) ≤
        2 * ENNReal.ofReal ((g x - h x) ^ 2) + 2 * ENNReal.ofReal (h x ^ 2) := fun x ↦ by
    have hsq : g x ^ 2 ≤ 2 * ((g x - h x) ^ 2 + h x ^ 2) := by
      nlinarith [sq_nonneg ((g x - h x) - h x)]
    calc ENNReal.ofReal (g x ^ 2)
        ≤ ENNReal.ofReal (2 * ((g x - h x) ^ 2 + h x ^ 2)) := ENNReal.ofReal_le_ofReal hsq
      _ = ENNReal.ofReal 2 * (ENNReal.ofReal ((g x - h x) ^ 2) + ENNReal.ofReal (h x ^ 2)) := by
          rw [ENNReal.ofReal_mul zero_le_two,
            ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
      _ = 2 * ENNReal.ofReal ((g x - h x) ^ 2) + 2 * ENNReal.ofReal (h x ^ 2) := by
          rw [ENNReal.ofReal_ofNat, mul_add]
  have hh2_meas : AEMeasurable
      (fun x : EuclideanSpace ℝ (Fin d) ↦ 2 * ENNReal.ofReal (h x ^ 2)) volume :=
    ((hh_meas.pow_const 2).ennreal_ofReal.const_mul 2).aemeasurable
  have hint_le :
      ∫⁻ x, ENNReal.ofReal (g x ^ 2) ≤
        2 * l2SqLoss d g h + 2 * ∫⁻ x, ENNReal.ofReal (h x ^ 2) := by
    calc ∫⁻ x, ENNReal.ofReal (g x ^ 2)
        ≤ ∫⁻ x, (2 * ENNReal.ofReal ((g x - h x) ^ 2) + 2 * ENNReal.ofReal (h x ^ 2)) :=
          lintegral_mono hpt
      _ = 2 * l2SqLoss d g h + 2 * ∫⁻ x, ENNReal.ofReal (h x ^ 2) := by
          rw [lintegral_add_right' (f := fun x ↦ 2 * ENNReal.ofReal ((g x - h x) ^ 2)) hh2_meas,
            lintegral_const_mul' _ _ (by norm_num),
            lintegral_const_mul' _ _ (by norm_num), l2SqLoss_def]
  by_contra hne_top
  have hlt1 : 2 * l2SqLoss d g h < ⊤ :=
    ENNReal.mul_lt_top (by norm_num) (lt_top_iff_ne_top.mpr hne_top)
  have hlt2 : 2 * ∫⁻ x, ENNReal.ofReal (h x ^ 2) < ⊤ :=
    ENNReal.mul_lt_top (by norm_num) hh_lt
  rw [hg_top] at hint_le
  exact not_top_lt (hint_le.trans_lt (ENNReal.add_lt_top.mpr ⟨hlt1, hlt2⟩))

private lemma ofReal_dist_toLp_sq_eq_l2SqLoss {d : ℕ}
    {g h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : MemLp g 2 volume) (hh : MemLp h 2 volume) :
    ENNReal.ofReal (dist (hg.toLp g) (hh.toLp h) ^ (2 : ℝ)) = l2SqLoss d g h := by
  have hsub : MemLp (fun x ↦ g x - h x) 2 volume := hg.sub hh
  have hae : (⇑(hg.toLp g) - ⇑(hh.toLp h)) =ᵐ[volume] fun x ↦ g x - h x := by
    filter_upwards [hg.coeFn_toLp, hh.coeFn_toLp] with x hxg hxh
    simp [hxg, hxh]
  have heLp : eLpNorm (⇑(hg.toLp g) - ⇑(hh.toLp h)) 2 volume =
      eLpNorm (fun x ↦ g x - h x) 2 volume := eLpNorm_congr_ae hae
  have hpow : eLpNorm (fun x ↦ g x - h x) 2 volume ^ (2 : ℝ) = l2SqLoss d g h := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hsub.aestronglyMeasurable, ← ENNReal.rpow_mul]
    norm_num
    rw [l2SqLoss_def]
    refine lintegral_congr fun x ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have hlt : eLpNorm (fun x ↦ g x - h x) 2 volume ≠ ∞ := hsub.eLpNorm_lt_top.ne
  rw [MeasureTheory.Lp.dist_def, heLp, Real.rpow_two, ← ENNReal.toReal_pow,
    ENNReal.ofReal_toReal (ENNReal.pow_ne_top hlt), ← ENNReal.rpow_two, hpow]

private theorem assouad_l2SqLoss_iSup_ge {d n N : ℕ}
    (ψ : (Fin N → Bool) → EuclideanSpace ℝ (Fin d) → ℝ)
    (hψ_meas : ∀ τ, Measurable (ψ τ)) (hψ : ∀ τ, MemLp (ψ τ) 2 volume)
    (P : (Fin N → Bool) → Measure (Fin n → EuclideanSpace ℝ (Fin d)))
    [∀ τ, IsProbabilityMeasure (P τ)]
    {α γ : ℝ} (hα : 0 ≤ α)
    (hsep : ∀ τ τ', ENNReal.ofReal (α * (hammingDist τ τ' : ℝ)) ≤ l2SqLoss d (ψ τ) (ψ τ'))
    (htv : ∀ (j : Fin N) (τ : Fin N → Bool),
      τ j = false → γ ≤ 1 - probTvDist (P τ) (P (hypercubeFlip τ j)))
    (est : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ)
    (hest : Measurable (Function.uncurry est)) :
    ENNReal.ofReal ((N : ℝ) / 8 * α * γ) ≤
      ⨆ τ : Fin N → Bool, ∫⁻ X, l2SqLoss d (est X) (ψ τ) ∂(P τ) := by
  let S : Set (Fin n → EuclideanSpace ℝ (Fin d)) :=
    {X | ∫⁻ x : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (est X x ^ 2) < ⊤}
  have hS_meas : MeasurableSet S := by
    have hm : Measurable fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦
        ∫⁻ x : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (est X x ^ 2) :=
      Measurable.lintegral_prod_right ((hest.pow_const 2).ennreal_ofReal)
    exact hm measurableSet_Iio
  by_cases hnull : ∀ τ : Fin N → Bool, P τ Sᶜ = 0
  · classical
    let est' : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ :=
      fun X x ↦ if X ∈ S then est X x else 0
    have hest'_unc :
        Function.uncurry est' = (S ×ˢ Set.univ).indicator (Function.uncurry est) := by
      ext ⟨X, x⟩
      by_cases hX : X ∈ S <;> simp [est', hX]
    have hest'_meas : Measurable (Function.uncurry est') := by
      rw [hest'_unc]
      exact hest.indicator (hS_meas.prod MeasurableSet.univ)
    have hest'_memLp : ∀ X, MemLp (est' X) 2 volume := fun X ↦ by
      by_cases hX : X ∈ S
      · have heq : est' X = est X := funext fun x ↦ by simp only [est', hX, ↓reduceIte]
        rw [heq]
        have hX_meas : Measurable (est X) := hest.comp (measurable_const.prodMk measurable_id)
        exact memLp_two_of_lintegral_sq_lt_top hX_meas hX
      · have heq : est' X = 0 := funext fun x ↦ by simp only [est', hX, ↓reduceIte]; rfl
        rw [heq]
        exact MemLp.zero
    let estLp : (Fin n → EuclideanSpace ℝ (Fin d)) → Lp ℝ 2 volume :=
      fun X ↦ (hest'_memLp X).toLp (est' X)
    let ψLp : (Fin N → Bool) → Lp ℝ 2 volume :=
      fun τ ↦ (hψ τ).toLp (ψ τ)
    have hsepLp : ∀ τ τ', α * (hammingDist τ τ' : ℝ) ≤ dist (ψLp τ) (ψLp τ') ^ (2 : ℝ) :=
      fun τ τ' ↦ by
        have h1 := (hsep τ τ').trans_eq (ofReal_dist_toLp_sq_eq_l2SqLoss (hψ τ) (hψ τ')).symm
        exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg dist_nonneg 2)).1 h1
    have hmeasLp : ∀ τ, Measurable fun X ↦ dist (estLp X) (ψLp τ) := fun τ ↦ by
      have heq : (fun X ↦ dist (estLp X) (ψLp τ)) =
          fun X ↦ Real.sqrt ((l2SqLoss d (est' X) (ψ τ)).toReal) := by
        ext X
        have h1 : ENNReal.ofReal (dist (estLp X) (ψLp τ) ^ (2 : ℝ)) = l2SqLoss d (est' X) (ψ τ) :=
          ofReal_dist_toLp_sq_eq_l2SqLoss (hest'_memLp X) (hψ τ)
        have h2 : dist (estLp X) (ψLp τ) ^ (2 : ℝ) = (l2SqLoss d (est' X) (ψ τ)).toReal := by
          rw [← h1, ENNReal.toReal_ofReal (Real.rpow_nonneg dist_nonneg 2)]
        rw [← h2, Real.rpow_two, Real.sqrt_sq dist_nonneg]
      rw [heq]
      exact continuous_sqrt.measurable.comp
        ((measurable_l2SqLoss_left hest'_meas (hψ_meas τ)).ennreal_toReal)
    have hass := assouad_semimetric_measure_iSup_erisk_ge
      (dist : Lp ℝ 2 volume → Lp ℝ 2 volume → ℝ)
      (fun _ _ ↦ dist_nonneg) dist_comm dist_triangle ψLp P
      (by norm_num : (0 : ℝ) < 2) hα hsepLp htv estLp hmeasLp
    have h8 : (2 : ℝ) ^ ((2 : ℝ) + 1) = 8 := by norm_num
    rw [h8] at hass
    refine hass.trans (iSup_mono fun τ ↦ le_of_eq ?_)
    refine lintegral_congr_ae ?_
    have haeS : ∀ᵐ X ∂(P τ), X ∈ S := ae_iff.mpr (hnull τ)
    filter_upwards [haeS] with X hX
    rw [ofReal_dist_toLp_sq_eq_l2SqLoss (hest'_memLp X) (hψ τ)]
    have heq : est' X = est X := funext fun x ↦ by simp only [est', hX, ↓reduceIte]
    rw [heq]
  · push Not at hnull
    obtain ⟨τ₀, hτ₀⟩ := hnull
    have htop_risk : ∫⁻ X, l2SqLoss d (est X) (ψ τ₀) ∂(P τ₀) = ⊤ := by
      have hsub :
          ∫⁻ X in Sᶜ, (⊤ : ℝ≥0∞) ∂(P τ₀) ≤ ∫⁻ X, l2SqLoss d (est X) (ψ τ₀) ∂(P τ₀) := by
        refine (setLIntegral_mono' hS_meas.compl fun X hX ↦ ?_).trans
          (setLIntegral_le_lintegral Sᶜ _)
        have hX_top : ∫⁻ x : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (est X x ^ 2) = ⊤ :=
          top_le_iff.mp (not_lt.mp hX)
        exact le_of_eq (l2SqLoss_eq_top_of_lintegral_sq_eq_top hX_top (hψ_meas τ₀) (hψ τ₀)).symm
      rw [setLIntegral_const, ENNReal.top_mul hτ₀] at hsub
      exact top_le_iff.mp hsub
    have hsup_top :
        (⨆ τ : Fin N → Bool, ∫⁻ X, l2SqLoss d (est X) (ψ τ) ∂(P τ)) = ⊤ :=
      top_le_iff.mp (htop_risk ▸ le_iSup
        (fun τ : Fin N → Bool ↦ ∫⁻ X, l2SqLoss d (est X) (ψ τ) ∂(P τ)) τ₀)
    rw [hsup_top]
    exact le_top

end AssouadHelpers

/-! ### 3. Main Assouad Minimax Lower Bounds -/

section MinimaxAssouad

private noncomputable def sqrtPos {d : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (max (g x) 0)

private lemma measurable_sqrtPos {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_meas : Measurable g) : Measurable (sqrtPos g) :=
  continuous_sqrt.measurable.comp (hg_meas.max measurable_const)

private lemma memLp_two_sqrtPos {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x) (hg_int : Integrable g volume) :
    MemLp (sqrtPos g) 2 volume := by
  refine (memLp_two_iff_integrable_sq (measurable_sqrtPos hg_meas).aestronglyMeasurable).2 ?_
  have heq : (fun x ↦ sqrtPos g x ^ 2) = g := by
    ext x
    simp [sqrtPos, max_eq_left (hg_nn x), Real.sq_sqrt (hg_nn x)]
  rwa [heq]

private lemma l2SqLoss_sqrtPos_eq_hellingerSqLoss {d : ℕ}
    (g h : EuclideanSpace ℝ (Fin d) → ℝ) :
    l2SqLoss d (sqrtPos g) (sqrtPos h) = hellingerSqLoss d g h := by
  rw [l2SqLoss_def, hellingerSqLoss_def]
  rfl

/-- Assouad's lemma for squared $L^2$ minimax risk (parameterized form):
given a hypercube `{f τ : τ ∈ {0, 1}^N}` in `F`, Hamming separation
`ENNReal.ofReal (α * hammingDist τ τ') ≤ l2SqLoss d (f τ) (f τ')`, neighboring $\chi^2$-divergence
bound `β ≥ 0`, and `γ ≤ 1 - √((n / 2) * β)`, the minimax squared $L^2$ risk `l2MinimaxRisk d n F`
is at least `ENNReal.ofReal ((N / 8) * α * γ)`. -/
theorem assouad_l2MinimaxRisk_ge {d n N : ℕ}
    {F : Set (EuclideanSpace ℝ (Fin d) → ℝ)}
    (f : (Fin N → Bool) → EuclideanSpace ℝ (Fin d) → ℝ)
    (hf_mem : ∀ τ, f τ ∈ F)
    (hF : ∀ g ∈ F, Measurable g ∧ (∀ x, 0 ≤ g x) ∧ Integrable g volume ∧
      (∫ x, g x = 1) ∧ MemLp g 2 volume)
    {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hsep : ∀ τ τ', ENNReal.ofReal (α * (hammingDist τ τ' : ℝ)) ≤ l2SqLoss d (f τ) (f τ'))
    (hchi : ∀ τ τ', hammingDist τ τ' = 1 →
      chiSqDiv (volume.withDensity fun x ↦ ENNReal.ofReal (f τ x))
        (volume.withDensity fun x ↦ ENNReal.ofReal (f τ' x)) ≤ ENNReal.ofReal β)
    (hγ : γ ≤ 1 - Real.sqrt ((n : ℝ) / 2 * β)) :
    ENNReal.ofReal ((N : ℝ) / 8 * α * γ) ≤ l2MinimaxRisk d n F := by
  refine le_l2MinimaxRisk_iff.2 fun est hest ↦ ?_
  let P : (Fin N → Bool) → Measure (Fin n → EuclideanSpace ℝ (Fin d)) :=
    fun τ ↦ densitySampleMeasure d n (f τ)
  have : ∀ τ, IsProbabilityMeasure (P τ) := fun τ ↦ by
    obtain ⟨_, hnn, hint, hone, _⟩ := hF (f τ) (hf_mem τ)
    exact densitySampleMeasure_isProbabilityMeasure_of_density n hnn hint hone
  have htv : ∀ (j : Fin N) (τ : Fin N → Bool),
      τ j = false → γ ≤ 1 - probTvDist (P τ) (P (hypercubeFlip τ j)) := fun j τ _ ↦ by
    obtain ⟨_, hnn₁, hint₁, hone₁, _⟩ := hF (f τ) (hf_mem τ)
    obtain ⟨_, hnn₂, hint₂, hone₂, _⟩ := hF (f (hypercubeFlip τ j)) (hf_mem _)
    exact one_sub_probTvDist_densitySampleMeasure_ge hnn₁ hint₁ hone₁ hnn₂ hint₂ hone₂ hβ
      (hchi τ (hypercubeFlip τ j) (hammingDist_hypercubeFlip_self τ j)) hγ
  have hmeas : ∀ τ, Measurable (f τ) := fun τ ↦ (hF (f τ) (hf_mem τ)).1
  have hmemLp : ∀ τ, MemLp (f τ) 2 volume := fun τ ↦ (hF (f τ) (hf_mem τ)).2.2.2.2
  have hass := assouad_l2SqLoss_iSup_ge f hmeas hmemLp P hα hsep htv est hest
  refine hass.trans (iSup_le fun τ ↦ ?_)
  have hrisk : ∫⁻ X, l2SqLoss d (est X) (f τ) ∂(P τ) = l2EstimatorRisk d n est (f τ) := by
    rw [l2EstimatorRisk_def]
  rw [hrisk]
  exact le_iSup_of_le (f τ)
    (le_iSup (fun _ : f τ ∈ F ↦ l2EstimatorRisk d n est (f τ)) (hf_mem τ))

/-- Assouad's lemma for squared Hellinger minimax risk (parameterized form):
given a hypercube `{f τ : τ ∈ {0, 1}^N}` of probability densities in `F`, Hamming separation
`ENNReal.ofReal (α * hammingDist τ τ') ≤ hellingerSqLoss d (f τ) (f τ')`, neighboring
$\chi^2$-divergence bound `β ≥ 0`, and `γ ≤ 1 - √((n / 2) * β)`, the minimax squared Hellinger
risk `hellingerMinimaxRisk d n F` is at least `ENNReal.ofReal ((N / 8) * α * γ)`. -/
theorem assouad_hellingerMinimaxRisk_ge {d n N : ℕ}
    {F : Set (EuclideanSpace ℝ (Fin d) → ℝ)}
    (f : (Fin N → Bool) → EuclideanSpace ℝ (Fin d) → ℝ)
    (hf_mem : ∀ τ, f τ ∈ F)
    (hF : ∀ g ∈ F, Measurable g ∧ (∀ x, 0 ≤ g x) ∧ Integrable g volume ∧ ∫ x, g x = 1)
    {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hsep : ∀ τ τ', ENNReal.ofReal (α * (hammingDist τ τ' : ℝ)) ≤ hellingerSqLoss d (f τ) (f τ'))
    (hchi : ∀ τ τ', hammingDist τ τ' = 1 →
      chiSqDiv (volume.withDensity fun x ↦ ENNReal.ofReal (f τ x))
        (volume.withDensity fun x ↦ ENNReal.ofReal (f τ' x)) ≤ ENNReal.ofReal β)
    (hγ : γ ≤ 1 - Real.sqrt ((n : ℝ) / 2 * β)) :
    ENNReal.ofReal ((N : ℝ) / 8 * α * γ) ≤ hellingerMinimaxRisk d n F := by
  refine le_hellingerMinimaxRisk_iff.2 fun est hest ↦ ?_
  let P : (Fin N → Bool) → Measure (Fin n → EuclideanSpace ℝ (Fin d)) :=
    fun τ ↦ densitySampleMeasure d n (f τ)
  have : ∀ τ, IsProbabilityMeasure (P τ) := fun τ ↦ by
    obtain ⟨_, hnn, hint, hone⟩ := hF (f τ) (hf_mem τ)
    exact densitySampleMeasure_isProbabilityMeasure_of_density n hnn hint hone
  have htv : ∀ (j : Fin N) (τ : Fin N → Bool),
      τ j = false → γ ≤ 1 - probTvDist (P τ) (P (hypercubeFlip τ j)) := fun j τ _ ↦ by
    obtain ⟨_, hnn₁, hint₁, hone₁⟩ := hF (f τ) (hf_mem τ)
    obtain ⟨_, hnn₂, hint₂, hone₂⟩ := hF (f (hypercubeFlip τ j)) (hf_mem _)
    exact one_sub_probTvDist_densitySampleMeasure_ge hnn₁ hint₁ hone₁ hnn₂ hint₂ hone₂ hβ
      (hchi τ (hypercubeFlip τ j) (hammingDist_hypercubeFlip_self τ j)) hγ
  let ψ : (Fin N → Bool) → EuclideanSpace ℝ (Fin d) → ℝ := fun τ ↦ sqrtPos (f τ)
  have hψ_meas : ∀ τ, Measurable (ψ τ) := fun τ ↦ measurable_sqrtPos (hF (f τ) (hf_mem τ)).1
  have hψ : ∀ τ, MemLp (ψ τ) 2 volume := fun τ ↦ by
    obtain ⟨hmeas, hnn, hint, _⟩ := hF (f τ) (hf_mem τ)
    exact memLp_two_sqrtPos hmeas hnn hint
  let est₀ : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun X ↦ sqrtPos (est X)
  have hest₀ : Measurable (Function.uncurry est₀) :=
    continuous_sqrt.measurable.comp (hest.max measurable_const)
  have hsep' : ∀ τ τ', ENNReal.ofReal (α * (hammingDist τ τ' : ℝ)) ≤ l2SqLoss d (ψ τ) (ψ τ') :=
    fun τ τ' ↦ (hsep τ τ').trans_eq (l2SqLoss_sqrtPos_eq_hellingerSqLoss (f τ) (f τ')).symm
  have hass := assouad_l2SqLoss_iSup_ge ψ hψ_meas hψ P hα hsep' htv est₀ hest₀
  refine hass.trans (iSup_le fun τ ↦ ?_)
  have hrisk : ∫⁻ X, l2SqLoss d (est₀ X) (ψ τ) ∂(P τ) = hellingerEstimatorRisk d n est (f τ) := by
    rw [hellingerEstimatorRisk_def]
    exact lintegral_congr fun X ↦ l2SqLoss_sqrtPos_eq_hellingerSqLoss (est X) (f τ)
  rw [hrisk]
  exact le_iSup_of_le (f τ)
    (le_iSup (fun _ : f τ ∈ F ↦ hellingerEstimatorRisk d n est (f τ)) (hf_mem τ))

/-- Assouad's lemma for squared $L^2$ minimax risk (minimum-ratio form over distinct hypercube
vertices and Hamming-adjacent pairs). -/
theorem assouad_l2MinimaxRisk_ge_min {d n N : ℕ} (hN : 1 ≤ N)
    {F : Set (EuclideanSpace ℝ (Fin d) → ℝ)}
    (f : (Fin N → Bool) → EuclideanSpace ℝ (Fin d) → ℝ)
    (hf_mem : ∀ τ, f τ ∈ F)
    (hF : ∀ g ∈ F, Measurable g ∧ (∀ x, 0 ≤ g x) ∧ Integrable g volume ∧
      (∫ x, g x = 1) ∧ MemLp g 2 volume)
    (hchi_ne_top : ∀ τ τ', hammingDist τ τ' = 1 →
      chiSqDiv (volume.withDensity fun x ↦ ENNReal.ofReal (f τ x))
        (volume.withDensity fun x ↦ ENNReal.ofReal (f τ' x)) ≠ ⊤) :
    ENNReal.ofReal ((N : ℝ) / 8 *
      ((Finset.univ.filter fun p : (Fin N → Bool) × (Fin N → Bool) ↦ p.1 ≠ p.2).inf'
        (by
          let u₀ : Fin N → Bool := fun _ ↦ false
          refine ⟨(u₀, hypercubeFlip u₀ ⟨0, hN⟩), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
          intro h
          dsimp only at h
          have hd := hammingDist_hypercubeFlip_self u₀ ⟨0, hN⟩
          rw [← h, hammingDist_self] at hd
          omega)
        fun p ↦ (l2SqLoss d (f p.1) (f p.2)).toReal / (hammingDist p.1 p.2 : ℝ)) *
      ((Finset.univ.filter fun p : (Fin N → Bool) × (Fin N → Bool) ↦
        hammingDist p.1 p.2 = 1).inf'
        (by
          let u₀ : Fin N → Bool := fun _ ↦ false
          exact ⟨(u₀, hypercubeFlip u₀ ⟨0, hN⟩),
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hammingDist_hypercubeFlip_self u₀ ⟨0, hN⟩⟩⟩)
        fun p ↦ 1 - Real.sqrt ((n : ℝ) / 2 *
          (chiSqDiv (volume.withDensity fun x ↦ ENNReal.ofReal (f p.1 x))
            (volume.withDensity fun x ↦ ENNReal.ofReal (f p.2 x))).toReal))) ≤
      l2MinimaxRisk d n F := by
  let S₀ := Finset.univ.filter fun p : (Fin N → Bool) × (Fin N → Bool) ↦ p.1 ≠ p.2
  let S₁ := Finset.univ.filter fun p : (Fin N → Bool) × (Fin N → Bool) ↦ hammingDist p.1 p.2 = 1
  have hS₀_ne : S₀.Nonempty := by
    let u₀ : Fin N → Bool := fun _ ↦ false
    refine ⟨(u₀, hypercubeFlip u₀ ⟨0, hN⟩), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    intro h
    dsimp only at h
    have hd := hammingDist_hypercubeFlip_self u₀ ⟨0, hN⟩
    rw [← h, hammingDist_self] at hd
    omega
  have hS₁_ne : S₁.Nonempty := by
    let u₀ : Fin N → Bool := fun _ ↦ false
    exact ⟨(u₀, hypercubeFlip u₀ ⟨0, hN⟩),
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hammingDist_hypercubeFlip_self u₀ ⟨0, hN⟩⟩⟩
  let gChi : (Fin N → Bool) × (Fin N → Bool) → ℝ := fun p ↦
    (chiSqDiv (volume.withDensity fun x ↦ ENNReal.ofReal (f p.1 x))
      (volume.withDensity fun x ↦ ENNReal.ofReal (f p.2 x))).toReal
  let α : ℝ := S₀.inf' hS₀_ne
    fun p ↦ (l2SqLoss d (f p.1) (f p.2)).toReal / (hammingDist p.1 p.2 : ℝ)
  let β : ℝ := S₁.sup' hS₁_ne gChi
  let γ : ℝ := S₁.inf' hS₁_ne fun p ↦ 1 - Real.sqrt ((n : ℝ) / 2 * gChi p)
  have hα : 0 ≤ α := Finset.le_inf' _ _ fun p _ ↦
    div_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
  obtain ⟨p₀, hp₀⟩ := id hS₁_ne
  have hβ : 0 ≤ β := ENNReal.toReal_nonneg.trans (Finset.le_sup' gChi hp₀)
  have hsep : ∀ τ τ', ENNReal.ofReal (α * (hammingDist τ τ' : ℝ)) ≤ l2SqLoss d (f τ) (f τ') := by
    intro τ τ'
    by_cases heq : τ = τ'
    · subst heq
      simp
    · have hmem : (τ, τ') ∈ S₀ := Finset.mem_filter.2 ⟨Finset.mem_univ _, heq⟩
      have hpos : (0 : ℝ) < (hammingDist τ τ' : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero (mt hammingDist_eq_zero.1 heq)
      have hle : α * (hammingDist τ τ' : ℝ) ≤ (l2SqLoss d (f τ) (f τ')).toReal :=
        (le_div_iff₀ hpos).1 (Finset.inf'_le _ hmem)
      have hfin : l2SqLoss d (f τ) (f τ') ≠ ⊤ := by
        have hsub : MemLp (fun x ↦ f τ x - f τ' x) 2 volume :=
          (hF (f τ) (hf_mem τ)).2.2.2.2.sub (hF (f τ') (hf_mem τ')).2.2.2.2
        rw [l2SqLoss_eq_ofReal_integral_of_memLp hsub]
        exact ENNReal.ofReal_ne_top
      exact (ENNReal.ofReal_le_ofReal hle).trans_eq (ENNReal.ofReal_toReal hfin)
  have hchi : ∀ τ τ', hammingDist τ τ' = 1 →
      chiSqDiv (volume.withDensity fun x ↦ ENNReal.ofReal (f τ x))
        (volume.withDensity fun x ↦ ENNReal.ofReal (f τ' x)) ≤ ENNReal.ofReal β := by
    intro τ τ' h1
    have hmem : (τ, τ') ∈ S₁ := Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩
    have hle : gChi (τ, τ') ≤ β := Finset.le_sup' gChi hmem
    exact (ENNReal.ofReal_toReal (hchi_ne_top τ τ' h1)).symm.trans_le
      (ENNReal.ofReal_le_ofReal hle)
  obtain ⟨pmax, hpmax_mem, hpmax_eq⟩ := Finset.exists_mem_eq_sup' hS₁_ne gChi
  have hγ : γ ≤ 1 - Real.sqrt ((n : ℝ) / 2 * β) := by
    have hle := Finset.inf'_le (fun p ↦ 1 - Real.sqrt ((n : ℝ) / 2 * gChi p)) hpmax_mem
    dsimp only [γ, β]
    rwa [hpmax_eq]
  exact assouad_l2MinimaxRisk_ge f hf_mem hF hα hβ hsep hchi hγ

/-- Assouad's lemma for squared Hellinger minimax risk (minimum-ratio form over distinct
hypercube vertices and Hamming-adjacent pairs). -/
theorem assouad_hellingerMinimaxRisk_ge_min {d n N : ℕ} (hN : 1 ≤ N)
    {F : Set (EuclideanSpace ℝ (Fin d) → ℝ)}
    (f : (Fin N → Bool) → EuclideanSpace ℝ (Fin d) → ℝ)
    (hf_mem : ∀ τ, f τ ∈ F)
    (hF : ∀ g ∈ F, Measurable g ∧ (∀ x, 0 ≤ g x) ∧ Integrable g volume ∧ ∫ x, g x = 1)
    (hchi_ne_top : ∀ τ τ', hammingDist τ τ' = 1 →
      chiSqDiv (volume.withDensity fun x ↦ ENNReal.ofReal (f τ x))
        (volume.withDensity fun x ↦ ENNReal.ofReal (f τ' x)) ≠ ⊤) :
    ENNReal.ofReal ((N : ℝ) / 8 *
      ((Finset.univ.filter fun p : (Fin N → Bool) × (Fin N → Bool) ↦ p.1 ≠ p.2).inf'
        (by
          let u₀ : Fin N → Bool := fun _ ↦ false
          refine ⟨(u₀, hypercubeFlip u₀ ⟨0, hN⟩), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
          intro h
          dsimp only at h
          have hd := hammingDist_hypercubeFlip_self u₀ ⟨0, hN⟩
          rw [← h, hammingDist_self] at hd
          omega)
        fun p ↦ (hellingerSqLoss d (f p.1) (f p.2)).toReal / (hammingDist p.1 p.2 : ℝ)) *
      ((Finset.univ.filter fun p : (Fin N → Bool) × (Fin N → Bool) ↦
        hammingDist p.1 p.2 = 1).inf'
        (by
          let u₀ : Fin N → Bool := fun _ ↦ false
          exact ⟨(u₀, hypercubeFlip u₀ ⟨0, hN⟩),
            Finset.mem_filter.2 ⟨Finset.mem_univ _, hammingDist_hypercubeFlip_self u₀ ⟨0, hN⟩⟩⟩)
        fun p ↦ 1 - Real.sqrt ((n : ℝ) / 2 *
          (chiSqDiv (volume.withDensity fun x ↦ ENNReal.ofReal (f p.1 x))
            (volume.withDensity fun x ↦ ENNReal.ofReal (f p.2 x))).toReal))) ≤
      hellingerMinimaxRisk d n F := by
  let S₀ := Finset.univ.filter fun p : (Fin N → Bool) × (Fin N → Bool) ↦ p.1 ≠ p.2
  let S₁ := Finset.univ.filter fun p : (Fin N → Bool) × (Fin N → Bool) ↦ hammingDist p.1 p.2 = 1
  have hS₀_ne : S₀.Nonempty := by
    let u₀ : Fin N → Bool := fun _ ↦ false
    refine ⟨(u₀, hypercubeFlip u₀ ⟨0, hN⟩), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
    intro h
    dsimp only at h
    have hd := hammingDist_hypercubeFlip_self u₀ ⟨0, hN⟩
    rw [← h, hammingDist_self] at hd
    omega
  have hS₁_ne : S₁.Nonempty := by
    let u₀ : Fin N → Bool := fun _ ↦ false
    exact ⟨(u₀, hypercubeFlip u₀ ⟨0, hN⟩),
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hammingDist_hypercubeFlip_self u₀ ⟨0, hN⟩⟩⟩
  let gChi : (Fin N → Bool) × (Fin N → Bool) → ℝ := fun p ↦
    (chiSqDiv (volume.withDensity fun x ↦ ENNReal.ofReal (f p.1 x))
      (volume.withDensity fun x ↦ ENNReal.ofReal (f p.2 x))).toReal
  let α : ℝ := S₀.inf' hS₀_ne
    fun p ↦ (hellingerSqLoss d (f p.1) (f p.2)).toReal / (hammingDist p.1 p.2 : ℝ)
  let β : ℝ := S₁.sup' hS₁_ne gChi
  let γ : ℝ := S₁.inf' hS₁_ne fun p ↦ 1 - Real.sqrt ((n : ℝ) / 2 * gChi p)
  have hα : 0 ≤ α := Finset.le_inf' _ _ fun p _ ↦
    div_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
  obtain ⟨p₀, hp₀⟩ := id hS₁_ne
  have hβ : 0 ≤ β := ENNReal.toReal_nonneg.trans (Finset.le_sup' gChi hp₀)
  have hsep : ∀ τ τ',
      ENNReal.ofReal (α * (hammingDist τ τ' : ℝ)) ≤ hellingerSqLoss d (f τ) (f τ') := by
    intro τ τ'
    by_cases heq : τ = τ'
    · subst heq
      simp
    · have hmem : (τ, τ') ∈ S₀ := Finset.mem_filter.2 ⟨Finset.mem_univ _, heq⟩
      have hpos : (0 : ℝ) < (hammingDist τ τ' : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero (mt hammingDist_eq_zero.1 heq)
      have hle : α * (hammingDist τ τ' : ℝ) ≤ (hellingerSqLoss d (f τ) (f τ')).toReal :=
        (le_div_iff₀ hpos).1 (Finset.inf'_le _ hmem)
      have hfin : hellingerSqLoss d (f τ) (f τ') ≠ ⊤ := by
        obtain ⟨_, hnn₁, hint₁, _⟩ := hF (f τ) (hf_mem τ)
        obtain ⟨_, hnn₂, hint₂, _⟩ := hF (f τ') (hf_mem τ')
        rw [hellingerSqLoss_eq_ofReal_integral hnn₁ hnn₂
          (integrable_sqrt_sub_sqrt_sq hnn₁ hnn₂ hint₁ hint₂)]
        exact ENNReal.ofReal_ne_top
      exact (ENNReal.ofReal_le_ofReal hle).trans_eq (ENNReal.ofReal_toReal hfin)
  have hchi : ∀ τ τ', hammingDist τ τ' = 1 →
      chiSqDiv (volume.withDensity fun x ↦ ENNReal.ofReal (f τ x))
        (volume.withDensity fun x ↦ ENNReal.ofReal (f τ' x)) ≤ ENNReal.ofReal β := by
    intro τ τ' h1
    have hmem : (τ, τ') ∈ S₁ := Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩
    have hle : gChi (τ, τ') ≤ β := Finset.le_sup' gChi hmem
    exact (ENNReal.ofReal_toReal (hchi_ne_top τ τ' h1)).symm.trans_le
      (ENNReal.ofReal_le_ofReal hle)
  obtain ⟨pmax, hpmax_mem, hpmax_eq⟩ := Finset.exists_mem_eq_sup' hS₁_ne gChi
  have hγ : γ ≤ 1 - Real.sqrt ((n : ℝ) / 2 * β) := by
    have hle := Finset.inf'_le (fun p ↦ 1 - Real.sqrt ((n : ℝ) / 2 * gChi p)) hpmax_mem
    dsimp only [γ, β]
    rwa [hpmax_eq]
  exact assouad_hellingerMinimaxRisk_ge f hf_mem hF hα hβ hsep hchi hγ

end MinimaxAssouad

end Papers.arxiv_2012_00444
