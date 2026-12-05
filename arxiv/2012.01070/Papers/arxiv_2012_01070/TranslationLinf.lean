module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonid Zelenko, "Criterion of holomorphy
   with respect to a coupling constant of continuous functions of a perturbed self-adjoint
   operator", arXiv:2012.01070v1, https://arxiv.org/abs/2012.01070v1. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_01070.GammaTransformer
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.LpSpace
public import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# Fourier Translation Commutation and `H¹ → L∞` Embedding (`arXiv:2012.01070`)

Auxiliary Fourier-analytic regularity lemma used in the `prpGm` (`mainprp1`) erratum
counterexample on `tentMeasure`: an `L²(ℝ)` function whose `L²` translation modulus satisfies
`‖τ_h g - g‖₂ ≤ C |h|` for `|h| ≤ 1` belongs to `H¹(ℝ)` and hence to `L∞(ℝ)` via
Plancherel, Fatou, Cauchy–Schwarz against `(1 + 2πi ξ)⁻¹`, and Fourier inversion; moreover the
Hardy Riesz projection `P_+` commutes with translations.

## Main declarations

- `Papers.«arxiv-2012.01070».translatePhaseLp`
- `Papers.«arxiv-2012.01070».fourier_translateLp`
- `Papers.«arxiv-2012.01070».hardyRieszProj_translateLp`
- `Papers.«arxiv-2012.01070».memLp_top_of_translateLp_bound`
-/

public section

noncomputable section

open scoped ComplexInnerProductSpace ENNReal FourierTransform SchwartzMap Topology
open Complex ContinuousLinearMap Filter MeasureTheory

namespace Papers.arxiv_2012_01070

section TranslationRegularity

private def translatePhaseFun (h ξ : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * h * ξ : ℝ) : ℂ) * Complex.I)

private lemma memLp_translatePhaseFun (h : ℝ) :
    MemLp (translatePhaseFun h) ∞ (volume : Measure ℝ) := by
  have hmeas : Measurable (translatePhaseFun h) := by
    rw [show translatePhaseFun h = fun ξ : ℝ ↦
        Complex.exp (((2 * Real.pi * h * ξ : ℝ) : ℂ) * Complex.I) from rfl]
    fun_prop
  exact memLp_top_of_bound hmeas.aestronglyMeasurable 1
    (.of_forall fun ξ ↦ (Complex.norm_exp_ofReal_mul_I _).le)

/-- Bounded Fourier translation phase multiplier `ξ ↦ exp(2πi h ξ)` in `L∞(ℝ)`. -/
def translatePhaseLp (h : ℝ) : Lp ℂ ∞ (volume : Measure ℝ) :=
  (memLp_translatePhaseFun h).toLp (translatePhaseFun h)

private lemma coeFn_translatePhaseLp (h : ℝ) :
    ⇑(translatePhaseLp h) =ᵐ[volume] translatePhaseFun h :=
  (memLp_translatePhaseFun h).coeFn_toLp

/-- Fourier transform of an `L²(ℝ)` translation `τ_h f` is multiplication by
`ξ ↦ exp(2πi h ξ)`. -/
theorem fourier_translateLp (h : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    𝓕 (Measure.translateLp (volume : Measure ℝ) 2 h f) =
      Lp.multiplicationOperator (translatePhaseLp h) (𝓕 f) := by
  let L₁ : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ) :=
    fun g ↦ 𝓕 (Measure.translateLp (volume : Measure ℝ) 2 h g)
  let L₂ : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ) :=
    fun g ↦ Lp.multiplicationOperator (translatePhaseLp h) (𝓕 g)
  have hL₁_cont : Continuous L₁ :=
    (Lp.fourierTransformₗᵢ ℝ ℂ).continuous.comp
      (Measure.translateLp (volume : Measure ℝ) 2 h).continuous
  have hL₂_cont : Continuous L₂ :=
    (Lp.multiplicationOperator (translatePhaseLp h)).continuous.comp
      (Lp.fourierTransformₗᵢ ℝ ℂ).continuous
  change L₁ f = L₂ f
  refine (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) (μ := volume)
    ENNReal.ofNat_ne_top).induction_on f (isClosed_eq hL₁_cont hL₂_cont) fun φ ↦ ?_
  have hφ_int : Integrable (φ : ℝ → ℂ) volume := φ.integrable
  have hφ_lp : MemLp (φ : ℝ → ℂ) 2 volume := φ.memLp 2 volume
  have htr_int : Integrable (fun x : ℝ ↦ φ (x + h)) volume := hφ_int.comp_add_right h
  have htr_lp : MemLp (fun x : ℝ ↦ φ (x + h)) 2 volume :=
    hφ_lp.comp_measurePreserving (measurePreserving_add_right volume h)
  have hφ_eq : SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure ℝ) φ = hφ_lp.toLp φ :=
    Lp.ext ((SchwartzMap.coeFn_toLp φ 2 volume).trans hφ_lp.coeFn_toLp.symm)
  have htr_eq :
      Measure.translateLp (volume : Measure ℝ) 2 h
          (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure ℝ) φ) =
        htr_lp.toLp (fun x ↦ φ (x + h)) := by
    apply Lp.ext
    filter_upwards [Measure.coeFn_translateLp (mu := (volume : Measure ℝ)) h
        (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure ℝ) φ),
      (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp
        (SchwartzMap.coeFn_toLp φ 2 volume),
      htr_lp.coeFn_toLp] with x hx1 hx2 hx3
    exact hx1.trans (hx2.trans hx3.symm)
  have hf_tr : ∀ ξ : ℝ, 𝓕 (fun x : ℝ ↦ (φ (x + h) : ℂ)) ξ =
      translatePhaseFun h ξ * 𝓕 (φ : ℝ → ℂ) ξ := fun ξ ↦ by
    rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
      ← integral_const_mul]
    rw [← integral_add_right_eq_self (μ := volume)
      (fun x : ℝ ↦ translatePhaseFun h ξ *
        (Complex.exp (((-2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) • (φ x : ℂ))) h]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [smul_eq_mul, translatePhaseFun, ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  apply Lp.ext
  have h1 : ⇑(L₁ (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure ℝ) φ)) =ᵐ[volume]
      𝓕 (fun x : ℝ ↦ (φ (x + h) : ℂ)) := by
    dsimp only [L₁]; rw [htr_eq]
    exact htr_int.coeFn_fourier_toLp htr_lp
  have h2 : ⇑(L₂ (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure ℝ) φ)) =ᵐ[volume]
      fun ξ : ℝ ↦ translatePhaseFun h ξ * 𝓕 (φ : ℝ → ℂ) ξ := by
    dsimp only [L₂]; rw [hφ_eq]
    filter_upwards [Lp.multiplicationOperator_ae (translatePhaseLp h) (𝓕 (hφ_lp.toLp φ)),
      coeFn_translatePhaseLp h, hφ_int.coeFn_fourier_toLp hφ_lp] with ξ ha hb hc
    rw [ha, hb, hc, smul_eq_mul]
  filter_upwards [h1, h2] with ξ hξ1 hξ2
  exact hξ1.trans ((hf_tr ξ).trans hξ2.symm)

/-- The Hardy Riesz projection `P_+` commutes with translations on `L²(ℝ)`. -/
theorem hardyRieszProj_translateLp (h : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    hardyRieszProj (Measure.translateLp (volume : Measure ℝ) 2 h f) =
      Measure.translateLp (volume : Measure ℝ) 2 h (hardyRieszProj f) := by
  apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective
  change 𝓕 (hardyRieszProj (Measure.translateLp (volume : Measure ℝ) 2 h f)) =
    𝓕 (Measure.translateLp (volume : Measure ℝ) 2 h (hardyRieszProj f))
  rw [fourier_hardyRieszProj, fourier_translateLp, fourier_translateLp, fourier_hardyRieszProj,
    ← Lp.multiplicationOperator_apply, ← Lp.multiplicationOperator_apply,
    ← comp_apply (Lp.multiplicationOperator hardyRieszSymbolLp),
    ← comp_apply (Lp.multiplicationOperator (translatePhaseLp h)),
    ← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.mul_def,
    (Lp.commute_multiplicationOperator hardyRieszSymbolLp (translatePhaseLp h)).eq]

/-- Any `g ∈ L²(ℝ)` with `‖τ_h g - g‖₂ ≤ C |h|` for `|h| ≤ 1` belongs to `H¹(ℝ) ⊆ L∞(ℝ)`. -/
theorem memLp_top_of_translateLp_bound (g : Lp ℂ 2 (volume : Measure ℝ)) {C : ℝ}
    (_hC : 0 ≤ C)
    (hbd : ∀ h : ℝ, |h| ≤ 1 → ‖Measure.translateLp (volume : Measure ℝ) 2 h g - g‖ ≤ C * |h|) :
    MemLp ⇑g ∞ (volume : Measure ℝ) := by
  set Fg : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 g
  let f₀ : ℝ → ℂ := (Lp.aestronglyMeasurable Fg).mk Fg
  have hf₀_ae : ⇑Fg =ᵐ[volume] f₀ := (Lp.aestronglyMeasurable Fg).ae_eq_mk
  have hf₀_meas : Measurable f₀ := (Lp.aestronglyMeasurable Fg).stronglyMeasurable_mk.measurable
  let hn : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hhn_pos : ∀ n : ℕ, 0 < hn n := fun n ↦ by positivity
  have hhn_le : ∀ n : ℕ, |hn n| ≤ 1 := fun n ↦ by
    rw [abs_of_pos (hhn_pos n)]
    dsimp only [hn]
    rw [one_div]
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  let fn : ℕ → ℝ → ℝ≥0∞ := fun n ξ ↦
    ENNReal.ofReal (((n : ℝ) + 1) ^ 2 * ‖translatePhaseFun (hn n) ξ - 1‖ ^ 2 * ‖f₀ ξ‖ ^ 2)
  have hfn_meas : ∀ n : ℕ, Measurable (fn n) := fun n ↦ by
    have hcont : Continuous (fun ξ : ℝ ↦ translatePhaseFun (hn n) ξ - 1) := by
      rw [show (fun ξ : ℝ ↦ translatePhaseFun (hn n) ξ - 1) =
          fun ξ : ℝ ↦ Complex.exp (((2 * Real.pi * hn n * ξ : ℝ) : ℂ) * Complex.I) - 1 from rfl]
      fun_prop
    exact ENNReal.continuous_ofReal.measurable.comp
      ((measurable_const.mul (hcont.norm.pow 2).measurable).mul (hf₀_meas.norm.pow_const 2))
  have hfn_int : ∀ n : ℕ, ∫⁻ ξ : ℝ, fn n ξ ∂volume ≤ ENNReal.ofReal (C ^ 2) := fun n ↦ by
    let un : Lp ℂ 2 (volume : Measure ℝ) :=
      Measure.translateLp (volume : Measure ℝ) 2 (hn n) g - g
    have hun_norm : ‖un‖ ≤ C * hn n := by
      simpa only [un, abs_of_pos (hhn_pos n)] using hbd (hn n) (hhn_le n)
    have hFun_eq : 𝓕 un = Lp.multiplicationOperator (translatePhaseLp (hn n) - 1) Fg := by
      have h1 : 𝓕 un = 𝓕 (Measure.translateLp (volume : Measure ℝ) 2 (hn n) g) - Fg :=
        (Lp.fourierTransformₗᵢ ℝ ℂ).map_sub _ _
      rw [h1, fourier_translateLp]
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub (Lp.multiplicationOperator (translatePhaseLp (hn n)) Fg) Fg,
        Lp.multiplicationOperator_ae (translatePhaseLp (hn n)) Fg,
        Lp.multiplicationOperator_ae (translatePhaseLp (hn n) - 1) Fg,
        Lp.coeFn_sub (translatePhaseLp (hn n)) (1 : Lp ℂ ∞ (volume : Measure ℝ)),
        Lp.coeFn_one (E := ℂ) (μ := volume)] with ξ ha hb hc hd he
      rw [ha, Pi.sub_apply, hb, hc, hd, Pi.sub_apply, he, Pi.one_apply, smul_eq_mul, smul_eq_mul,
        sub_mul, one_mul]
    have hFun_norm : ‖𝓕 un‖ = ‖un‖ := Lp.norm_fourier_eq un
    set Fun : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 un
    have hlint_eq : ∫⁻ ξ : ℝ, ‖Fun ξ‖ₑ ^ (2 : ℝ) ∂volume = ENNReal.ofReal (‖un‖ ^ 2) := by
      have heLp : eLpNorm (⇑Fun) 2 volume = ENNReal.ofReal ‖un‖ := by
        rw [← hFun_norm]
        change eLpNorm (⇑Fun) 2 volume = ENNReal.ofReal ‖Fun‖
        rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
      have he := congrArg (fun r : ℝ≥0∞ ↦ r ^ (2 : ℝ)) heLp
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (Lp.aestronglyMeasurable _), ENNReal.toReal_ofNat, ← ENNReal.rpow_mul, one_div,
        inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one, ENNReal.rpow_two,
        ← ENNReal.ofReal_pow (norm_nonneg un)] at he
      exact he
    have hae_fn : fn n =ᵐ[volume]
        fun ξ : ℝ ↦ ENNReal.ofReal (((n : ℝ) + 1) ^ 2) * ‖Fun ξ‖ₑ ^ (2 : ℝ) := by
      filter_upwards [Lp.ext_iff.mp hFun_eq,
        Lp.multiplicationOperator_ae (translatePhaseLp (hn n) - 1) Fg,
        Lp.coeFn_sub (translatePhaseLp (hn n)) (1 : Lp ℂ ∞ (volume : Measure ℝ)),
        coeFn_translatePhaseLp (hn n), Lp.coeFn_one (E := ℂ) (μ := volume),
        hf₀_ae] with ξ h1 h2 h3 h4 h5 h6
      have hFu : Fun ξ = (translatePhaseFun (hn n) ξ - 1) * f₀ ξ := by
        dsimp only [Fun]
        rw [h1, h2, h3, Pi.sub_apply, h4, h5, Pi.one_apply, h6, smul_eq_mul]
      dsimp only [fn]
      rw [hFu, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.rpow_two,
        ENNReal.rpow_two, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _),
        ← ENNReal.ofReal_mul (by positivity), mul_assoc]
    rw [lintegral_congr_ae hae_fn, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hlint_eq,
      ← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
    refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ 2)
    calc ((n : ℝ) + 1) * ‖un‖ ≤ ((n : ℝ) + 1) * (C * hn n) :=
          mul_le_mul_of_nonneg_left hun_norm (by positivity)
      _ = C := by dsimp only [hn]; field_simp
  have hlim_pt : ∀ ξ : ℝ,
      Tendsto (fun n : ℕ ↦ fn n ξ) atTop
        (𝓝 (ENNReal.ofReal ((2 * Real.pi * |ξ|) ^ 2 * ‖f₀ ξ‖ ^ 2))) := fun ξ ↦ by
    let c : ℂ := ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I
    let γ : ℝ → ℂ := fun h ↦ Complex.exp (c * (h : ℂ))
    have hderiv : HasDerivAt γ c 0 := by
      have hlin : HasDerivAt (fun h : ℝ ↦ c * (h : ℂ)) c 0 := by
        simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
          (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul c
      simpa only [γ, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] using hlin.cexp
    have hslope :
        Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1 : ℝ) : ℂ) * (translatePhaseFun (hn n) ξ - 1))
          atTop (𝓝 c) := by
      have ht_hn : Tendsto hn atTop (𝓝[>] (0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ), .of_forall hhn_pos⟩
      refine (hderiv.tendsto_slope_zero_right.comp ht_hn).congr fun n ↦ ?_
      dsimp only [Function.comp_apply, γ, translatePhaseFun]
      rw [zero_add, Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.real_smul,
        show ((hn n)⁻¹ : ℝ) = (n : ℝ) + 1 by dsimp only [hn]; simp,
        show c * (hn n : ℂ) = ((2 * Real.pi * hn n * ξ : ℝ) : ℂ) * Complex.I by
          dsimp only [c]; push_cast; ring]
    have hnorm_sq : Tendsto (fun n : ℕ ↦
        ((n : ℝ) + 1) ^ 2 * ‖translatePhaseFun (hn n) ξ - 1‖ ^ 2 * ‖f₀ ξ‖ ^ 2)
        atTop (𝓝 ((2 * Real.pi * |ξ|) ^ 2 * ‖f₀ ξ‖ ^ 2)) := by
      have hnorm_c : ‖c‖ = 2 * Real.pi * |ξ| := by
        dsimp only [c]
        rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
          abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      have hs := ((hslope.norm.pow 2).mul_const (‖f₀ ξ‖ ^ 2))
      rw [hnorm_c] at hs
      refine hs.congr fun n ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hnorm_sq
  have hfatou : ∫⁻ ξ : ℝ, ENNReal.ofReal ((2 * Real.pi * |ξ|) ^ 2 * ‖f₀ ξ‖ ^ 2) ∂volume ≤
      ENNReal.ofReal (C ^ 2) := by
    have heq_lim : (fun ξ : ℝ ↦ ENNReal.ofReal ((2 * Real.pi * |ξ|) ^ 2 * ‖f₀ ξ‖ ^ 2)) =
        fun ξ : ℝ ↦ liminf (fun n : ℕ ↦ fn n ξ) atTop :=
      funext fun ξ ↦ (hlim_pt ξ).liminf_eq.symm
    rw [heq_lim]
    refine (MeasureTheory.lintegral_liminf_le hfn_meas).trans ?_
    exact Filter.liminf_le_of_frequently_le' (Filter.Eventually.of_forall hfn_int).frequently
  have hderiv_memLp : MemLp (fun ξ : ℝ ↦ (2 * (Real.pi : ℂ) * (ξ : ℂ)) * Fg ξ) 2 volume := by
    have hmeas : AEStronglyMeasurable
        (fun ξ : ℝ ↦ (2 * (Real.pi : ℂ) * (ξ : ℂ)) * Fg ξ) volume :=
      (continuous_const.mul Complex.continuous_ofReal).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable Fg)
    refine memLp_iff.mpr ?_
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hmeas,
      ENNReal.toReal_ofNat]
    have hae_sq : (fun ξ : ℝ ↦ ‖(2 * (Real.pi : ℂ) * (ξ : ℂ)) * Fg ξ‖ₑ ^ (2 : ℝ)) =ᵐ[volume]
        fun ξ : ℝ ↦ ENNReal.ofReal ((2 * Real.pi * |ξ|) ^ 2 * ‖f₀ ξ‖ ^ 2) := by
      filter_upwards [hf₀_ae] with ξ hξ
      rw [hξ, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.rpow_two,
        ENNReal.rpow_two, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _),
        norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs, mul_assoc]
    rw [lintegral_congr_ae hae_sq]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (hfatou.trans_lt ENNReal.ofReal_lt_top).ne
  have hFg_int : Integrable (⇑Fg) volume := by
    let w₁ : ℝ → ℂ := fun ξ ↦ (1 + Complex.I * (2 * (Real.pi : ℂ) * (ξ : ℂ)))⁻¹
    let w₂ : ℝ → ℂ := fun ξ ↦ Fg ξ + Complex.I * ((2 * (Real.pi : ℂ) * (ξ : ℂ)) * Fg ξ)
    have hw₁_memLp : MemLp w₁ 2 volume := by
      have hmeas₁ : AEStronglyMeasurable w₁ volume :=
        ((continuous_const.add (continuous_const.mul
          (continuous_const.mul Complex.continuous_ofReal))).inv₀ fun ξ h0 ↦ by
            have hre := congrArg Complex.re h0
            simp at hre).aestronglyMeasurable
      refine (memLp_two_iff_integrable_sq_norm hmeas₁).mpr ?_
      have heq_sq : (fun ξ : ℝ ↦ ‖w₁ ξ‖ ^ 2) = fun ξ : ℝ ↦ (1 + (2 * Real.pi * ξ) ^ 2)⁻¹ := by
        ext ξ
        dsimp only [w₁]
        rw [norm_inv, inv_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp [sq]
      rw [heq_sq]
      exact integrable_inv_one_add_mul_sq (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    have hw₂_memLp : MemLp w₂ 2 volume :=
      (Lp.memLp Fg).add (hderiv_memLp.const_mul Complex.I)
    refine (hw₁_memLp.integrable_mul hw₂_memLp).congr (.of_forall fun ξ ↦ ?_)
    dsimp only [w₁, w₂]
    have hne : 1 + Complex.I * (2 * (Real.pi : ℂ) * (ξ : ℂ)) ≠ 0 := fun h0 ↦ by
      have hre := congrArg Complex.re h0
      simp at hre
    calc (1 + Complex.I * (2 * (Real.pi : ℂ) * (ξ : ℂ)))⁻¹ *
          (Fg ξ + Complex.I * ((2 * (Real.pi : ℂ) * (ξ : ℂ)) * Fg ξ))
        = ((1 + Complex.I * (2 * (Real.pi : ℂ) * (ξ : ℂ)))⁻¹ *
            (1 + Complex.I * (2 * (Real.pi : ℂ) * (ξ : ℂ)))) * Fg ξ := by ring
      _ = Fg ξ := by rw [inv_mul_cancel₀ hne, one_mul]
  let fgL1 : Lp ℂ 1 (volume : Measure ℝ) := (memLp_one_iff_integrable.mpr hFg_int).toLp (⇑Fg)
  have hTD : 𝓕 (g : 𝓢'(ℝ, ℂ)) = (fgL1 : 𝓢'(ℝ, ℂ)) := by
    rw [Lp.fourier_toTemperedDistribution_eq g]
    ext φ
    rw [Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_one_iff_integrable.mpr hFg_int).coeFn_toLp] with ξ hξ
    rw [hξ]
  have hae_inv : ⇑g =ᵐ[volume] 𝓕⁻ (⇑fgL1) := Lp.ae_eq_fourierInv_of_fourier_eq hTD
  refine memLp_top_of_bound (Lp.aestronglyMeasurable g) (∫ ξ : ℝ, ‖fgL1 ξ‖) ?_
  filter_upwards [hae_inv] with x hx
  rw [hx, Real.fourierInv_eq_fourier_neg]
  exact Real.norm_fourier_le_integral_norm (⇑fgL1) (-x)

end TranslationRegularity

end Papers.arxiv_2012_01070
