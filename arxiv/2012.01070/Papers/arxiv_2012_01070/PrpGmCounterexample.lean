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

public import Papers.arxiv_2012_01070.Defs
public import Papers.arxiv_2012_01070.FriedrichsEquations
public import Papers.arxiv_2012_01070.FriedrichsInverses
public import Papers.arxiv_2012_01070.GammaTransformer
public import Papers.arxiv_2012_01070.TentWitness
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Papers.arxiv_2012_01070.BorelBTB
import Papers.arxiv_2012_01070.RankOneGamma
import Papers.arxiv_2012_01070.TranslationLinf
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# Erratum Counterexample for `prpGm` / `mainprp1` (`arXiv:2012.01070`)

Explicit counterexample on `tentMeasure` for the swapped product order in Lemma `prpGm`
(`mainprp1`, line 1051 of `arXiv:2012.01070v1`), together with the `H¹ → L∞` membership proof
that `R⁻ · Γ R⁺ ∈ Dom(Γ)` on `tentMeasure`.

## Main declarations

- `Papers.«arxiv-2012.01070».memDomGamma_RMinus_mul_gammaLim_RPlus_tentMeasure`
- `Papers.«arxiv-2012.01070».erratum_prpGm_counterexample`
-/

public section

noncomputable section

open scoped ComplexInnerProductSpace ENNReal Topology
open Complex ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Set

namespace Papers.arxiv_2012_01070

section PrpGmCounterexample

private lemma norm_translateLp_btbDensityL2_tentMeasure_sub_le {h : ℝ} (_hh : |h| ≤ 1) :
    ‖Measure.translateLp (volume : Measure ℝ) 2 h
        (btbDensityL2 tentMeasure hasBTBProperty_tentMeasure) -
      btbDensityL2 tentMeasure hasBTBProperty_tentMeasure‖ ≤ 2 * |h| := by
  let tL2 := btbDensityL2 tentMeasure hasBTBProperty_tentMeasure
  let bInd : Lp ℂ 2 (volume : Measure ℝ) :=
    indicatorConstLp 2 (measurableSet_Icc (a := (-2 : ℝ)) (b := 2))
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) ((|h| : ℝ) : ℂ)
  have hae_le : ∀ᵐ t ∂volume,
      ‖(Measure.translateLp (volume : Measure ℝ) 2 h tL2 - tL2) t‖ ≤ ‖bInd t‖ := by
    filter_upwards [Lp.coeFn_sub (Measure.translateLp (volume : Measure ℝ) 2 h tL2) tL2,
      Measure.coeFn_translateLp (mu := (volume : Measure ℝ)) h tL2,
      (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp
        (coeFn_btbDensityL2 tentMeasure hasBTBProperty_tentMeasure),
      (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp
        btbDensity_tentMeasure_ae,
      coeFn_btbDensityL2 tentMeasure hasBTBProperty_tentMeasure,
      btbDensity_tentMeasure_ae,
      indicatorConstLp_coeFn (p := 2) (μ := volume) (c := ((|h| : ℝ) : ℂ))
        (hs := measurableSet_Icc (a := (-2 : ℝ)) (b := 2))
        (hμs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)] with
        t hsub htr h1 h2 h3 h4 hind
    rw [hsub, Pi.sub_apply, htr]
    dsimp only [tL2]
    rw [h1, h2, h3, h4, hind]
    dsimp only [Function.comp_apply]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    by_cases ht : t ∈ Set.Icc (-2 : ℝ) 2
    · rw [Set.indicator_of_mem ht, Complex.norm_real, Real.norm_of_nonneg (abs_nonneg h)]
      simpa only [add_sub_cancel_left] using abs_tentFun_sub_le (t + h) t
    · rw [Set.indicator_of_notMem ht, norm_zero]
      have ht2 : 2 < |t| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
        rcases ht with ht | ht
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have ht1 : 1 ≤ |t| := by linarith
      have hth1 : 1 ≤ |t + h| := by
        have := abs_sub_abs_le_abs_sub t (-h)
        rw [sub_neg_eq_add, abs_neg] at this
        linarith
      rw [tentFun_eq_zero_of_one_le_abs hth1, tentFun_eq_zero_of_one_le_abs ht1, sub_zero,
        abs_zero]
  have hnorm_ind : ‖bInd‖ = 2 * |h| := by
    rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, Complex.norm_real,
      Real.norm_of_nonneg (abs_nonneg h), Measure.real, Real.volume_Icc,
      show (2 : ℝ) - (-2 : ℝ) = 4 by ring, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), mul_comm]
  exact (Lp.norm_le_norm_of_ae_le hae_le).trans_eq hnorm_ind

private lemma ae_norm_le_lp_top (ψ : Lp ℂ ∞ (volume : Measure ℝ)) :
    ∀ᵐ x ∂volume, ‖ψ x‖ ≤ ‖ψ‖ := by
  have htop : eLpNormEssSup (⇑ψ) volume ≠ ∞ :=
    eLpNorm_exponent_top (Lp.aestronglyMeasurable ψ) ▸ (Lp.memLp ψ).eLpNorm_lt_top.ne
  filter_upwards [ae_le_eLpNormEssSup (μ := volume) (f := ⇑ψ)] with x hx
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable ψ), ← toReal_eNorm]
  exact ENNReal.toReal_mono htop hx

private lemma ae_psiGamma_bound_vol {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) (btbSmallRadius tentMeasure hasBTBProperty_tentMeasure)) :
    ∀ᵐ x ∂volume,
      (1 + 2 * (Real.pi : ℂ) * Complex.I * w *
        hardyRieszProj (btbDensityL2 tentMeasure hasBTBProperty_tentMeasure) x) *
          psiGamma tentMeasure hasBTBProperty_tentMeasure w x = 1 ∧
        ‖psiGamma tentMeasure hasBTBProperty_tentMeasure w x‖ ≤
          ‖psiGamma tentMeasure hasBTBProperty_tentMeasure w‖ := by
  set ρ := tentMeasure
  have hBTB := hasBTBProperty_tentMeasure
  filter_upwards [Lp.ext_iff.mp (psiDenom_mul_psiGamma hw),
    Lp.coeFn_mul (psiDenom ρ hBTB w) (psiGamma ρ hBTB w),
    Lp.coeFn_one (E := ℂ) (μ := volume),
    Lp.coeFn_add (1 : Lp ℂ ∞ volume)
      ((2 * (Real.pi : ℂ) * Complex.I * w) • hardyProjBtbLinf ρ hBTB),
    Lp.coeFn_smul (2 * (Real.pi : ℂ) * Complex.I * w) (hardyProjBtbLinf ρ hBTB),
    coeFn_hardyProjBtbLinf ρ hBTB, ae_norm_le_lp_top (psiGamma ρ hBTB w)] with
      x h1 h2 h3 h4 h5 h6 h7
  refine ⟨?_, h7⟩
  simp only [Pi.mul_apply, Pi.one_apply] at h2 h3
  have hden_x : psiDenom ρ hBTB w x =
      1 + 2 * (Real.pi : ℂ) * Complex.I * w *
        hardyRieszProj (btbDensityL2 ρ hBTB) x := by
    rw [psiDenom_def, h4, Pi.add_apply, h3, h5, Pi.smul_apply, smul_eq_mul, h6]
  rw [← hden_x, ← h2, h1, h3]

private lemma norm_psiGamma_sub_le {w a b : ℂ} {x₁ x₀ : ℝ}
    (h1 : (1 + 2 * (Real.pi : ℂ) * Complex.I * w * b) *
      psiGamma tentMeasure hasBTBProperty_tentMeasure w x₁ = 1)
    (h0 : (1 + 2 * (Real.pi : ℂ) * Complex.I * w * a) *
      psiGamma tentMeasure hasBTBProperty_tentMeasure w x₀ = 1)
    (hb1 : ‖psiGamma tentMeasure hasBTBProperty_tentMeasure w x₁‖ ≤
      ‖psiGamma tentMeasure hasBTBProperty_tentMeasure w‖)
    (hb0 : ‖psiGamma tentMeasure hasBTBProperty_tentMeasure w x₀‖ ≤
      ‖psiGamma tentMeasure hasBTBProperty_tentMeasure w‖) :
    ‖psiGamma tentMeasure hasBTBProperty_tentMeasure w x₁ -
        psiGamma tentMeasure hasBTBProperty_tentMeasure w x₀‖ ≤
      (2 * Real.pi * ‖w‖ * ‖psiGamma tentMeasure hasBTBProperty_tentMeasure w‖ ^ 2) *
        ‖b - a‖ := by
  set ψ := psiGamma tentMeasure hasBTBProperty_tentMeasure w
  have halg : ψ x₁ - ψ x₀ =
      -(2 * (Real.pi : ℂ) * Complex.I * w) * ψ x₁ * ψ x₀ * (b - a) := by
    calc ψ x₁ - ψ x₀
        = ψ x₁ * ((1 + 2 * (Real.pi : ℂ) * Complex.I * w * a) * ψ x₀) -
            ((1 + 2 * (Real.pi : ℂ) * Complex.I * w * b) * ψ x₁) * ψ x₀ := by
          rw [h0, h1, mul_one, one_mul]
      _ = -(2 * (Real.pi : ℂ) * Complex.I * w) * ψ x₁ * ψ x₀ * (b - a) := by ring
  rw [halg, norm_mul, norm_mul, norm_mul, norm_neg, norm_mul, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I,
    mul_one]
  calc 2 * Real.pi * ‖w‖ * ‖ψ x₁‖ * ‖ψ x₀‖ * ‖b - a‖
      ≤ 2 * Real.pi * ‖w‖ * ‖ψ‖ * ‖ψ‖ * ‖b - a‖ := by gcongr
    _ = (2 * Real.pi * ‖w‖ * ‖ψ‖ ^ 2) * ‖b - a‖ := by ring

private lemma ae_φ₀_tentMeasure_eq {γ : ℂ} :
    let ρ := tentMeasure
    let hBTB := hasBTBProperty_tentMeasure
    let hAC := absolutelyContinuous_of_hasBTBProperty ρ hBTB
    let hden := memLp_btbDensity_top_of_hasBTBProperty ρ hBTB
    let sγ := starRingEnd ℂ γ • psiGamma ρ hBTB (starRingEnd ℂ γ)
    let φ₀ := Lp.multiplicationOperator (star (psiGamma ρ hBTB γ))
      (mulDensityToL2 ρ hAC hden (embedLinfToL2Rho ρ hAC sγ))
    ⇑φ₀ =ᵐ[volume] fun x : ℝ ↦
      starRingEnd ℂ (psiGamma ρ hBTB γ x) * sγ x * (tentFun x : ℂ) := by
  intro ρ hBTB hAC hden sγ φ₀
  filter_upwards [Lp.multiplicationOperator_ae (star (psiGamma ρ hBTB γ))
      (mulDensityToL2 ρ hAC hden (embedLinfToL2Rho ρ hAC sγ)),
    Lp.coeFn_star (psiGamma ρ hBTB γ),
    coeFn_mulDensityToL2 ρ hAC hden (embedLinfToL2Rho ρ hAC sγ),
    Measure.ae_rnDeriv_ne_zero_imp_of_ae (μ := ρ) (ν := volume)
      (coeFn_embedLinfToL2Rho ρ hAC sγ),
    btbDensity_tentMeasure_ae] with x h1 h2 h3 h4 h5
  rw [h1, smul_eq_mul, h2, Pi.star_apply, Complex.star_def, h3, h5]
  by_cases h0 : ρ.rnDeriv volume x = 0
  · have htent0 : tentFun x = 0 := by
      have htmp := h5
      rw [btbDensity_def, h0, ENNReal.toReal_zero, Complex.ofReal_zero] at htmp
      exact Complex.ofReal_injective htmp.symm
    simp only [htent0, Complex.ofReal_zero, zero_mul, mul_zero]
  · rw [h4 h0]; ring

private lemma memLp_hardyProj_mulConj_tentMeasure_top {γ : ℂ}
    (hγ : γ ∈ Metric.ball (0 : ℂ) (btbSmallRadius tentMeasure hasBTBProperty_tentMeasure)) :
    let ρ := tentMeasure
    let hBTB := hasBTBProperty_tentMeasure
    let hAC := absolutelyContinuous_of_hasBTBProperty ρ hBTB
    let hden := memLp_btbDensity_top_of_hasBTBProperty ρ hBTB
    let sγ := starRingEnd ℂ γ • psiGamma ρ hBTB (starRingEnd ℂ γ)
    MemLp ⇑(hardyRieszProj (Lp.multiplicationOperator (star (psiGamma ρ hBTB γ))
        (mulDensityToL2 ρ hAC hden (embedLinfToL2Rho ρ hAC sγ))))
      ∞ (volume : Measure ℝ) := by
  intro ρ hBTB hAC hden sγ
  set tL2 : Lp ℂ 2 (volume : Measure ℝ) := btbDensityL2 ρ hBTB
  set pL2 : Lp ℂ 2 (volume : Measure ℝ) := hardyRieszProj tL2
  set φ₀ : Lp ℂ 2 (volume : Measure ℝ) :=
    Lp.multiplicationOperator (star (psiGamma ρ hBTB γ))
      (mulDensityToL2 ρ hAC hden (embedLinfToL2Rho ρ hAC sγ))
  have hγ' : starRingEnd ℂ γ ∈ Metric.ball (0 : ℂ) (btbSmallRadius ρ hBTB) := by
    simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_conj] using hγ
  set M₁ : ℝ := ‖psiGamma ρ hBTB γ‖
  set M₂ : ℝ := ‖sγ‖
  set K₁ : ℝ := (2 * Real.pi * ‖γ‖) * M₁ ^ 2
  set K₂ : ℝ := ‖γ‖ * ((2 * Real.pi * ‖γ‖) * ‖psiGamma ρ hBTB (starRingEnd ℂ γ)‖ ^ 2)
  set C₁ : ℝ := M₁ * M₂
  set C₂ : ℝ := M₁ * K₂ + K₁ * M₂
  have hbd_φ₀ : ∀ h : ℝ, |h| ≤ 1 →
      ‖Measure.translateLp (volume : Measure ℝ) 2 h φ₀ - φ₀‖ ≤
        (2 * C₁ + 2 * C₂) * |h| := fun h hh ↦ by
    have ht_diff : ‖Measure.translateLp (volume : Measure ℝ) 2 h tL2 - tL2‖ ≤ 2 * |h| :=
      norm_translateLp_btbDensityL2_tentMeasure_sub_le hh
    have hp_diff : ‖Measure.translateLp (volume : Measure ℝ) 2 h pL2 - pL2‖ ≤ 2 * |h| := by
      rw [show Measure.translateLp (volume : Measure ℝ) 2 h pL2 - pL2 =
          hardyRieszProj (Measure.translateLp (volume : Measure ℝ) 2 h tL2 - tL2) by
        rw [map_sub, hardyRieszProj_translateLp]]
      exact (hardyRieszProj.le_opNorm _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) norm_hardyRieszProj_le_one).trans ht_diff)
    have hae_φ := ae_φ₀_tentMeasure_eq (γ := γ)
    have hae_p_tr : ∀ {P : ℝ → Prop}, (∀ᵐ x ∂volume, P x) → ∀ᵐ x ∂volume, P (x + h) :=
      fun hP ↦ (measurePreserving_add_right volume h).quasiMeasurePreserving.tendsto_ae.eventually
        hP
    let dt := Measure.translateLp (volume : Measure ℝ) 2 h tL2 - tL2
    let dp := Measure.translateLp (volume : Measure ℝ) 2 h pL2 - pL2
    let n₁ : Lp ℝ 2 (volume : Measure ℝ) := (Lp.memLp dt).norm.toLp (fun x ↦ ‖dt x‖)
    let n₂ : Lp ℝ 2 (volume : Measure ℝ) := (Lp.memLp dp).norm.toLp (fun x ↦ ‖dp x‖)
    have hae_le : ∀ᵐ x ∂volume,
        ‖(Measure.translateLp (volume : Measure ℝ) 2 h φ₀ - φ₀) x‖ ≤
          ‖(C₁ • n₁ + C₂ • n₂) x‖ := by
      filter_upwards [Lp.coeFn_sub (Measure.translateLp (volume : Measure ℝ) 2 h φ₀) φ₀,
        Measure.coeFn_translateLp (mu := (volume : Measure ℝ)) h φ₀,
        hae_p_tr hae_φ, hae_φ,
        Lp.coeFn_sub (Measure.translateLp (volume : Measure ℝ) 2 h tL2) tL2,
        Measure.coeFn_translateLp (mu := (volume : Measure ℝ)) h tL2,
        hae_p_tr (coeFn_btbDensityL2 ρ hBTB), hae_p_tr btbDensity_tentMeasure_ae,
        coeFn_btbDensityL2 ρ hBTB, btbDensity_tentMeasure_ae,
        Lp.coeFn_sub (Measure.translateLp (volume : Measure ℝ) 2 h pL2) pL2,
        Measure.coeFn_translateLp (mu := (volume : Measure ℝ)) h pL2,
        hae_p_tr (ae_psiGamma_bound_vol hγ), ae_psiGamma_bound_vol hγ,
        hae_p_tr (ae_psiGamma_bound_vol hγ'), ae_psiGamma_bound_vol hγ',
        hae_p_tr (Lp.coeFn_smul (starRingEnd ℂ γ) (psiGamma ρ hBTB (starRingEnd ℂ γ))),
        Lp.coeFn_smul (starRingEnd ℂ γ) (psiGamma ρ hBTB (starRingEnd ℂ γ)),
        hae_p_tr (ae_norm_le_lp_top sγ), ae_norm_le_lp_top sγ,
        Lp.coeFn_add (C₁ • n₁) (C₂ • n₂), Lp.coeFn_smul C₁ n₁, Lp.coeFn_smul C₂ n₂,
        (Lp.memLp dt).norm.coeFn_toLp, (Lp.memLp dp).norm.coeFn_toLp] with
          x hsubφ htrφ hφ1 hφ0 hsubt htrt ht1 ht2 ht3 ht4 hsubp htrp
          hψ1 hψ0 hψs1 hψs0 hs1 hs0 hsbd1 hsbd0 hnadd hnsm1 hnsm2 hn1 hn2
      have hdt_x : ‖dt x‖ = |tentFun (x + h) - tentFun x| := by
        rw [hsubt, Pi.sub_apply, htrt, Function.comp_apply, ht1, ht2, ht3, ht4,
          ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have hdp_x : ‖dp x‖ = ‖pL2 (x + h) - pL2 x‖ := by
        rw [hsubp, Pi.sub_apply, htrp, Function.comp_apply]
      have ha_diff : ‖starRingEnd ℂ (psiGamma ρ hBTB γ (x + h)) -
          starRingEnd ℂ (psiGamma ρ hBTB γ x)‖ ≤ K₁ * ‖dp x‖ := by
        rw [← map_sub, Complex.norm_conj, hdp_x]
        simpa only [K₁, M₁, mul_assoc] using norm_psiGamma_sub_le hψ1.1 hψ0.1 hψ1.2 hψ0.2
      have hb_diff : ‖sγ (x + h) - sγ x‖ ≤ K₂ * ‖dp x‖ := by
        rw [show sγ (x + h) - sγ x = starRingEnd ℂ γ *
            (psiGamma ρ hBTB (starRingEnd ℂ γ) (x + h) -
              psiGamma ρ hBTB (starRingEnd ℂ γ) x) by
          dsimp only [sγ] at hs1 hs0 ⊢
          rw [hs1, hs0, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_sub]]
        rw [norm_mul, Complex.norm_conj, hdp_x]
        have hsub := norm_psiGamma_sub_le hψs1.1 hψs0.1 hψs1.2 hψs0.2
        rw [Complex.norm_conj] at hsub
        calc ‖γ‖ * ‖psiGamma ρ hBTB (starRingEnd ℂ γ) (x + h) -
              psiGamma ρ hBTB (starRingEnd ℂ γ) x‖
            ≤ ‖γ‖ * ((2 * Real.pi * ‖γ‖ * ‖psiGamma ρ hBTB (starRingEnd ℂ γ)‖ ^ 2) *
                ‖pL2 (x + h) - pL2 x‖) := mul_le_mul_of_nonneg_left hsub (norm_nonneg _)
          _ = K₂ * ‖pL2 (x + h) - pL2 x‖ := by dsimp only [K₂]; ring
      have hdecomp : (Measure.translateLp (volume : Measure ℝ) 2 h φ₀ - φ₀) x =
          starRingEnd ℂ (psiGamma ρ hBTB γ (x + h)) * sγ (x + h) *
            ((tentFun (x + h) : ℂ) - (tentFun x : ℂ)) +
          starRingEnd ℂ (psiGamma ρ hBTB γ (x + h)) * (sγ (x + h) - sγ x) * (tentFun x : ℂ) +
          (starRingEnd ℂ (psiGamma ρ hBTB γ (x + h)) -
            starRingEnd ℂ (psiGamma ρ hBTB γ x)) * sγ x * (tentFun x : ℂ) := by
        rw [hsubφ, Pi.sub_apply, htrφ, Function.comp_apply, hφ1, hφ0]; ring
      have hterm1 : ‖starRingEnd ℂ (psiGamma ρ hBTB γ (x + h)) * sγ (x + h) *
          ((tentFun (x + h) : ℂ) - (tentFun x : ℂ))‖ ≤ C₁ * ‖dt x‖ := by
        rw [norm_mul, norm_mul, Complex.norm_conj, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, ← hdt_x]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hψ1.2 hsbd1 (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
      have hterm2 : ‖starRingEnd ℂ (psiGamma ρ hBTB γ (x + h)) * (sγ (x + h) - sγ x) *
          (tentFun x : ℂ)‖ ≤ (M₁ * K₂) * ‖dp x‖ := by
        rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
          Real.norm_of_nonneg (tentFun_nonneg x)]
        calc ‖psiGamma ρ hBTB γ (x + h)‖ * ‖sγ (x + h) - sγ x‖ * tentFun x
            ≤ M₁ * (K₂ * ‖dp x‖) * 1 :=
              mul_le_mul (mul_le_mul hψ1.2 hb_diff (norm_nonneg _) (norm_nonneg _))
                (tentFun_le_one x) (tentFun_nonneg x) (by positivity)
          _ = (M₁ * K₂) * ‖dp x‖ := by ring
      have hterm3 : ‖(starRingEnd ℂ (psiGamma ρ hBTB γ (x + h)) -
            starRingEnd ℂ (psiGamma ρ hBTB γ x)) * sγ x * (tentFun x : ℂ)‖ ≤
          (K₁ * M₂) * ‖dp x‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (tentFun_nonneg x)]
        calc ‖starRingEnd ℂ (psiGamma ρ hBTB γ (x + h)) -
                starRingEnd ℂ (psiGamma ρ hBTB γ x)‖ * ‖sγ x‖ * tentFun x
            ≤ (K₁ * ‖dp x‖) * M₂ * 1 :=
              mul_le_mul (mul_le_mul ha_diff hsbd0 (norm_nonneg _) (by positivity))
                (tentFun_le_one x) (tentFun_nonneg x) (by positivity)
          _ = (K₁ * M₂) * ‖dp x‖ := by ring
      have hrhs_eq : ‖(C₁ • n₁ + C₂ • n₂) x‖ = C₁ * ‖dt x‖ + C₂ * ‖dp x‖ := by
        rw [hnadd, Pi.add_apply, hnsm1, hnsm2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul, hn1, hn2, Real.norm_of_nonneg]
        positivity
      rw [hrhs_eq, hdecomp]
      have htri := (norm_add_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add hterm1 hterm2)) hterm3)
      dsimp only [C₂]
      linarith
    have hn₁_norm : ‖n₁‖ = ‖dt‖ := by
      rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm (⇑dt) (Lp.aestronglyMeasurable dt)]
    have hn₂_norm : ‖n₂‖ = ‖dp‖ := by
      rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm (⇑dp) (Lp.aestronglyMeasurable dp)]
    calc ‖Measure.translateLp (volume : Measure ℝ) 2 h φ₀ - φ₀‖
        ≤ ‖C₁ • n₁ + C₂ • n₂‖ := Lp.norm_le_norm_of_ae_le hae_le
      _ ≤ ‖C₁ • n₁‖ + ‖C₂ • n₂‖ := norm_add_le _ _
      _ = C₁ * ‖dt‖ + C₂ * ‖dp‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
            Real.norm_of_nonneg (by positivity), hn₁_norm, hn₂_norm]
      _ ≤ C₁ * (2 * |h|) + C₂ * (2 * |h|) := by gcongr
      _ = (2 * C₁ + 2 * C₂) * |h| := by ring
  have hC2_nonneg : 0 ≤ 2 * C₁ + 2 * C₂ := by
    dsimp only [C₁, C₂, M₁, M₂, K₁, K₂]; positivity
  refine memLp_top_of_translateLp_bound (hardyRieszProj φ₀) hC2_nonneg fun h hh ↦ ?_
  rw [show Measure.translateLp (volume : Measure ℝ) 2 h (hardyRieszProj φ₀) - hardyRieszProj φ₀ =
      hardyRieszProj (Measure.translateLp (volume : Measure ℝ) 2 h φ₀ - φ₀) by
    rw [map_sub, hardyRieszProj_translateLp]]
  exact ((hardyRieszProj.le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) norm_hardyRieszProj_le_one)).trans (hbd_φ₀ h hh)

/-- Membership `R⁻ · Γ R⁺ ∈ Dom(Γ)` on `tentMeasure` for `γ ∈ ball 0 (btbSmallRadius ...)`,
ensuring that the `prpGm` counterexample uses a genuine domain element of `Γ`. -/
theorem memDomGamma_RMinus_mul_gammaLim_RPlus_tentMeasure {γ : ℂ}
    (hγ : γ ∈ Metric.ball (0 : ℂ) (btbSmallRadius tentMeasure hasBTBProperty_tentMeasure)) :
    MemDomGamma (multIdOp tentMeasure isCompact_support_tentMeasure)
      (friedrichsRMinus tentMeasure hasBTBProperty_tentMeasure γ *
        gammaLim (multIdOp tentMeasure isCompact_support_tentMeasure)
          (friedrichsRPlus tentMeasure hasBTBProperty_tentMeasure γ)) := by
  set ρ := tentMeasure
  set hcomp := isCompact_support_tentMeasure
  have hBTB := hasBTBProperty_tentMeasure
  have hAC := absolutelyContinuous_of_hasBTBProperty ρ hBTB
  have hden := memLp_btbDensity_top_of_hasBTBProperty ρ hBTB
  set sγ := starRingEnd ℂ γ • psiGamma ρ hBTB (starRingEnd ℂ γ)
  set w0 : Lp ℂ 2 (volume : Measure ℝ) :=
    hardyRieszProj (Lp.multiplicationOperator (star (psiGamma ρ hBTB γ))
      (mulDensityToL2 ρ hAC hden (embedLinfToL2Rho ρ hAC sγ)))
  have hw0_mem : MemLp ⇑w0 ∞ (volume : Measure ℝ) := memLp_hardyProj_mulConj_tentMeasure_top hγ
  let w : Lp ℂ ∞ (volume : Measure ℝ) := hw0_mem.toLp ⇑w0
  have hw_eq : embedL2ToRho ρ hAC hden w0 = embedLinfToL2Rho ρ hAC w := by
    apply Lp.ext
    filter_upwards [coeFn_embedL2ToRho ρ hAC hden w0, coeFn_embedLinfToL2Rho ρ hAC w,
      hAC.ae_eq hw0_mem.coeFn_toLp] with x h1 h2 h3
    rw [h1, h2, h3]
  have hgam_adj :
      (ContinuousLinearMap.adjoint
          (gammaLim (multIdOp ρ hcomp) (friedrichsRPlus ρ hBTB γ)))
          (embedLinfToL2Rho ρ hAC sγ) =
        embedLinfToL2Rho ρ hAC ((2 * (Real.pi : ℂ) * Complex.I * starRingEnd ℂ γ) • w) := by
    rw [gammaLim_friedrichsRPlus ρ hcomp hBTB γ, map_smulₛₗ, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      adjoint_embedL2ToRho ρ hAC hden, adjoint_mulDensityToL2 ρ hAC hden,
      (isSelfAdjoint_hardyRieszProj).adjoint_eq, Lp.adjoint_multiplicationOperator,
      smul_apply, comp_apply, comp_apply, comp_apply, hw_eq, ← embedLinfToL2Rho_smul ρ hAC]
    congr 2
    simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hop_eq : friedrichsRMinus ρ hBTB γ *
        gammaLim (multIdOp ρ hcomp) (friedrichsRPlus ρ hBTB γ) =
      rankOne ℂ (embedLinfToL2Rho ρ hAC 1)
        (embedLinfToL2Rho ρ hAC ((2 * (Real.pi : ℂ) * Complex.I * starRingEnd ℂ γ) • w)) := by
    ext1 f
    rw [mul_apply_eq_comp, friedrichsRMinus_eq_rankOne_smul ρ hBTB γ, rankOne_apply, rankOne_apply,
      ← ContinuousLinearMap.adjoint_inner_left, hgam_adj]
  rw [hop_eq]
  exact memDomGamma_rankOne ρ hcomp hAC hden _ _

private lemma rminus_mul_gammaLim_rplus_ne_swap_tentMeasure {γ : ℂ}
    (hγ : γ ∈ Metric.ball (0 : ℂ) (btbSmallRadius tentMeasure hasBTBProperty_tentMeasure))
    (hγ_ne : γ ≠ 0) :
    friedrichsRMinus tentMeasure hasBTBProperty_tentMeasure γ *
        gammaLim (multIdOp tentMeasure isCompact_support_tentMeasure)
          (friedrichsRPlus tentMeasure hasBTBProperty_tentMeasure γ) ≠
      friedrichsRPlus tentMeasure hasBTBProperty_tentMeasure γ *
        gammaLim (multIdOp tentMeasure isCompact_support_tentMeasure)
          (friedrichsRMinus tentMeasure hasBTBProperty_tentMeasure γ) := by
  set ρ := tentMeasure
  set hcomp := isCompact_support_tentMeasure
  have hBTB := hasBTBProperty_tentMeasure
  have hAC := absolutelyContinuous_of_hasBTBProperty ρ hBTB
  set A := multIdOp ρ hcomp
  set Rplus := friedrichsRPlus ρ hBTB γ
  set Rminus := friedrichsRMinus ρ hBTB γ
  intro heq
  have hγ' : starRingEnd ℂ γ ∈ Metric.ball (0 : ℂ) (btbSmallRadius ρ hBTB) := by
    simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_conj] using hγ
  set sγ := starRingEnd ℂ γ • psiGamma ρ hBTB (starRingEnd ℂ γ)
  set vSym : Lp ℂ ∞ (volume : Measure ℝ) :=
    (2 * (Real.pi : ℂ) * Complex.I) • (sγ * hardyProjBtbLinf ρ hBTB)
  set v : Lp ℂ 2 ρ := embedLinfToL2Rho ρ hAC vSym
  set u : Lp ℂ 2 ρ := embedLinfToL2Rho ρ hAC (γ • psiGamma ρ hBTB γ)
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hae_inv := ae_psiDenom_mul_psiGamma_rho ρ hBTB hγ'
    have hP0 : ∀ᵐ x ∂ρ, hardyProjBtbLinf ρ hBTB x = 0 := by
      filter_upwards [coeFn_embedLinfToL2Rho ρ hAC vSym,
        Lp.ext_iff.mp hv0, Lp.coeFn_zero ℂ 2 ρ,
        hAC.ae_eq (Lp.coeFn_smul (2 * (Real.pi : ℂ) * Complex.I)
          (sγ * hardyProjBtbLinf ρ hBTB)),
        hAC.ae_eq (Lp.coeFn_mul sγ (hardyProjBtbLinf ρ hBTB)),
        hAC.ae_eq (Lp.coeFn_smul (starRingEnd ℂ γ) (psiGamma ρ hBTB (starRingEnd ℂ γ))),
        hae_inv] with x h1 h2 h3 h4 h5 h6 h7
      have hx0 : (2 * (Real.pi : ℂ) * Complex.I) * (starRingEnd ℂ γ *
          psiGamma ρ hBTB (starRingEnd ℂ γ) x * hardyProjBtbLinf ρ hBTB x) = 0 := by
        have hzero := h1.symm.trans (h2.trans h3)
        rw [Pi.zero_apply, h4, Pi.smul_apply, smul_eq_mul, h5, Pi.mul_apply, h6,
          Pi.smul_apply, smul_eq_mul] at hzero
        linear_combination hzero
      have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hpg_ne : psiGamma ρ hBTB (starRingEnd ℂ γ) x ≠ 0 := fun h0 ↦ by
        rw [h0, mul_zero] at h7; exact one_ne_zero h7.symm
      have hx1 := (mul_eq_zero.mp hx0).resolve_left h2piI
      exact (mul_eq_zero.mp hx1).resolve_left
        (mul_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr hγ_ne) hpg_ne)
    exact not_ae_const_tentMeasure_hardyProjBtbLinf 0 hP0
  have hrhs_val : (Rplus * gammaLim A Rminus) v = (‖v‖ : ℂ) ^ 2 • u := by
    have hRk : Rplus * gammaLim A Rminus = rankOne ℂ u v := by
      simpa only [u, v, vSym, sγ] using friedrichsRPlus_mul_gammaLim_RMinus ρ hcomp hBTB γ
    rw [hRk]
    simp only [rankOne_apply, inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap]
  have hlhs_val : (Rminus * gammaLim A Rplus) v =
      (γ * ⟪embedLinfToL2Rho ρ hAC (psiGamma ρ hBTB (starRingEnd ℂ γ)),
          gammaLim A Rplus v⟫_ℂ) • unitConstLp ρ := by
    dsimp only [Rminus]
    rw [mul_apply_eq_comp, friedrichsRMinus_def, smul_apply, rankOne_apply, smul_smul]
  have happ := DFunLike.congr_fun heq v
  rw [hlhs_val, hrhs_val] at happ
  have hv_sq : (‖v‖ : ℂ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv_ne))
  set c : ℂ := (γ * ⟪embedLinfToL2Rho ρ hAC (psiGamma ρ hBTB (starRingEnd ℂ γ)),
      gammaLim A Rplus v⟫_ℂ) / (‖v‖ : ℂ) ^ 2 / γ
  have hpsi_const : embedLinfToL2Rho ρ hAC (psiGamma ρ hBTB γ) = c • unitConstLp ρ := by
    have hu_eq : u = (γ * c) • unitConstLp ρ := by
      have hc_eq : γ * c = (γ * ⟪embedLinfToL2Rho ρ hAC (psiGamma ρ hBTB (starRingEnd ℂ γ)),
          gammaLim A Rplus v⟫_ℂ) / (‖v‖ : ℂ) ^ 2 := by
        dsimp only [c]; field_simp [hγ_ne]
      rw [hc_eq]
      calc u = ((‖v‖ : ℂ) ^ 2)⁻¹ • ((‖v‖ : ℂ) ^ 2 • u) := by
            rw [smul_smul, inv_mul_cancel₀ hv_sq, one_smul]
        _ = _ := by rw [← happ, smul_smul, div_eq_mul_inv, mul_comm]
    have hu_eq' : γ • embedLinfToL2Rho ρ hAC (psiGamma ρ hBTB γ) = γ • (c • unitConstLp ρ) := by
      dsimp only [u] at hu_eq
      rw [← embedLinfToL2Rho_smul ρ hAC, hu_eq, smul_smul]
    have hinv := congrArg (γ⁻¹ • ·) hu_eq'
    simpa only [inv_smul_smul₀ hγ_ne] using hinv
  have hae_psi : ∀ᵐ x ∂ρ, psiGamma ρ hBTB γ x = c := by
    filter_upwards [coeFn_embedLinfToL2Rho ρ hAC (psiGamma ρ hBTB γ),
      Lp.ext_iff.mp hpsi_const, Lp.coeFn_smul c (unitConstLp ρ), coeFn_unitConstLp ρ] with
        x h1 h2 h3 h4
    rw [← h1, h2, h3, Pi.smul_apply, h4, smul_eq_mul, mul_one]
  have hae_inv := ae_psiDenom_mul_psiGamma_rho ρ hBTB hγ
  have hae_den := ae_psiDenom_eq_rho ρ hBTB γ
  have hc_ne : c ≠ 0 := by
    have hpos : ρ Set.univ ≠ 0 := by rw [tentMeasure_univ]; exact one_ne_zero
    have hae_c : ∀ᵐ x ∂ρ, psiDenom ρ hBTB γ x * c = 1 := by
      filter_upwards [hae_inv, hae_psi] with x hi hp; rwa [← hp]
    obtain ⟨x, _, hx⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos (ae_restrict_of_ae hae_c)
    intro hc0; rw [hc0, mul_zero] at hx; exact zero_ne_one hx
  have hconst : ∀ᵐ x ∂ρ, hardyProjBtbLinf ρ hBTB x =
      (c⁻¹ - 1) / (2 * (Real.pi : ℂ) * Complex.I * γ) := by
    filter_upwards [hae_inv, hae_psi, hae_den] with x hi hp hd
    have hden_c : (1 + 2 * (Real.pi : ℂ) * Complex.I * γ * hardyProjBtbLinf ρ hBTB x) * c =
        1 := by rw [← hd, ← hp, hi]
    have hcoeff : 2 * (Real.pi : ℂ) * Complex.I * γ ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero, hγ_ne]
    calc hardyProjBtbLinf ρ hBTB x
        = (2 * (Real.pi : ℂ) * Complex.I * γ * hardyProjBtbLinf ρ hBTB x) /
            (2 * (Real.pi : ℂ) * Complex.I * γ) := by
          rw [mul_div_cancel_left₀ _ hcoeff]
      _ = (c⁻¹ - 1) / (2 * (Real.pi : ℂ) * Complex.I * γ) := by
          have hc_inv : 1 + 2 * (Real.pi : ℂ) * Complex.I * γ * hardyProjBtbLinf ρ hBTB x =
              c⁻¹ := by
            have := congrArg (· * c⁻¹) hden_c
            simpa only [mul_assoc, mul_inv_cancel₀ hc_ne, mul_one, one_mul] using this
          rw [eq_sub_of_add_eq' hc_inv]
  exact not_ae_const_tentMeasure_hardyProjBtbLinf _ hconst

/-- **Erratum counterexample (`prpGm` / `mainprp1` in `arXiv:2012.01070v1`)**:
For every nonzero `γ ∈ ball 0 (btbSmallRadius tentMeasure ...)`, Zelenko's printed order
`R⁻ * Γ R⁺` disagrees with `R⁺ * Γ R⁻`, and `Γ (Γ R⁺ * R⁻ + R⁻ * Γ R⁺) ≠ Γ R⁺ * Γ R⁻`
(including for the real witness `γ₀ = friedrichsUnitaryRadius / 2`). -/
theorem erratum_prpGm_counterexample :
    (∀ γ ∈ Metric.ball (0 : ℂ) (btbSmallRadius tentMeasure hasBTBProperty_tentMeasure), γ ≠ 0 →
      friedrichsRMinus tentMeasure hasBTBProperty_tentMeasure γ *
          gammaLim (multIdOp tentMeasure isCompact_support_tentMeasure)
            (friedrichsRPlus tentMeasure hasBTBProperty_tentMeasure γ) ≠
        friedrichsRPlus tentMeasure hasBTBProperty_tentMeasure γ *
          gammaLim (multIdOp tentMeasure isCompact_support_tentMeasure)
            (friedrichsRMinus tentMeasure hasBTBProperty_tentMeasure γ) ∧
      gammaLim (multIdOp tentMeasure isCompact_support_tentMeasure)
          (gammaLim (multIdOp tentMeasure isCompact_support_tentMeasure)
              (friedrichsRPlus tentMeasure hasBTBProperty_tentMeasure γ) *
              friedrichsRMinus tentMeasure hasBTBProperty_tentMeasure γ +
            friedrichsRMinus tentMeasure hasBTBProperty_tentMeasure γ *
              gammaLim (multIdOp tentMeasure isCompact_support_tentMeasure)
                (friedrichsRPlus tentMeasure hasBTBProperty_tentMeasure γ)) ≠
        gammaLim (multIdOp tentMeasure isCompact_support_tentMeasure)
            (friedrichsRPlus tentMeasure hasBTBProperty_tentMeasure γ) *
          gammaLim (multIdOp tentMeasure isCompact_support_tentMeasure)
            (friedrichsRMinus tentMeasure hasBTBProperty_tentMeasure γ)) ∧
    ∃ γ₀ : ℝ, 0 < γ₀ ∧
      (γ₀ : ℂ) ∈ Metric.ball (0 : ℂ)
        (friedrichsUnitaryRadius tentMeasure hasBTBProperty_tentMeasure) ∧
      (γ₀ : ℂ) ∈ Metric.ball (0 : ℂ)
        (btbSmallRadius tentMeasure hasBTBProperty_tentMeasure) := by
  set ρ := tentMeasure
  set hcomp := isCompact_support_tentMeasure
  have hBTB := hasBTBProperty_tentMeasure
  have hAC := absolutelyContinuous_of_hasBTBProperty ρ hBTB
  have hden := memLp_btbDensity_top_of_hasBTBProperty ρ hBTB
  set A := multIdOp ρ hcomp
  refine ⟨fun γ hγ hγ_ne ↦ ?_, ?_⟩
  · set Rplus := friedrichsRPlus ρ hBTB γ
    set Rminus := friedrichsRMinus ρ hBTB γ
    have hneq_prod := rminus_mul_gammaLim_rplus_ne_swap_tentMeasure hγ hγ_ne
    refine ⟨hneq_prod, fun hbad ↦ hneq_prod ?_⟩
    obtain ⟨hdom_good, hgood⟩ := gammaLim_friedrichsRPlus_mul_friedrichsRMinus ρ hcomp hBTB γ
    have hdom_1 : MemDomGamma A (gammaLim A Rplus * Rminus) := by
      have h1 : gammaLim A Rplus * Rminus = rankOne ℂ
          (embedLinfToL2Rho ρ hAC ((-2 * (Real.pi : ℂ) * Complex.I) •
            ((γ • psiGamma ρ hBTB γ) * hardyProjBtbLinf ρ hBTB)))
          (embedLinfToL2Rho ρ hAC (starRingEnd ℂ γ • psiGamma ρ hBTB (starRingEnd ℂ γ))) := by
        ext1 f
        dsimp only [Rplus, Rminus]
        rw [mul_apply_eq_comp, friedrichsRMinus_eq_rankOne_smul ρ hBTB γ, embedLinfToL2Rho_one,
          rankOne_apply, rankOne_apply, map_smul]
        congr 1
        rw [gammaLim_friedrichsRPlus ρ hcomp hBTB γ, smul_apply, comp_apply, comp_apply,
          comp_apply, mulDensityToL2_unitConstLp_eq_btbDensityL2 ρ hBTB,
          ← comp_apply (embedL2ToRho ρ hAC hden) (Lp.multiplicationOperator (psiGamma ρ hBTB γ)),
          ← embedL2ToRho_mulOp_comm ρ hAC hden, comp_apply,
          embedL2ToRho_hardyRieszProj_btbDensityL2 ρ hBTB, ← embedLinfToL2Rho_mul ρ hAC,
          ← embedLinfToL2Rho_smul ρ hAC]
        congr 1; rw [smul_mul_assoc, smul_smul]
      rw [h1]
      exact memDomGamma_rankOne ρ hcomp hAC hden _ _
    have hdom_2 : MemDomGamma A (Rminus * gammaLim A Rplus) :=
      memDomGamma_RMinus_mul_gammaLim_RPlus_tentMeasure hγ
    have hdom_bad : MemDomGamma A (gammaLim A Rplus * Rminus + Rminus * gammaLim A Rplus) :=
      hdom_1.add hdom_2
    have hcomm_good := commutator_gammaLim (isSelfAdjoint_multIdOp ρ hcomp) hdom_good
    have hcomm_bad := commutator_gammaLim (isSelfAdjoint_multIdOp ρ hcomp) hdom_bad
    rw [← hgood] at hcomm_good
    rw [hbad] at hcomm_bad
    have hsum := hcomm_bad.symm.trans hcomm_good
    exact add_left_cancel hsum
  · set γ₀ : ℝ := friedrichsUnitaryRadius ρ hBTB / 2
    have hγ₀_pos : 0 < γ₀ := half_pos (friedrichsUnitaryRadius_pos ρ hBTB)
    have hγ₀_u : (γ₀ : ℂ) ∈ Metric.ball (0 : ℂ) (friedrichsUnitaryRadius ρ hBTB) := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hγ₀_pos.le]
      exact half_lt_self (friedrichsUnitaryRadius_pos ρ hBTB)
    exact ⟨γ₀, hγ₀_pos, hγ₀_u,
      Metric.ball_subset_ball (friedrichsUnitaryRadius_lt_btbSmallRadius ρ hBTB).le hγ₀_u⟩

end PrpGmCounterexample

end Papers.arxiv_2012_01070
