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

public import Papers.arxiv_2012_01070.BorelBTB
public import Papers.arxiv_2012_01070.Defs
public import Papers.arxiv_2012_01070.FriedrichsEquations
public import Papers.arxiv_2012_01070.FriedrichsInverses
public import Papers.arxiv_2012_01070.GammaTransformer
public import Papers.arxiv_2012_01070.MainResults
public import Papers.arxiv_2012_01070.TentWitness
import Papers.arxiv_2012_01070.RankOneGamma
import Papers.arxiv_2012_01070.Section3

/-!
# Errata Counterexamples (`rBrtr`, `solRmn`, `frmUmn`) and Witness Properties (`arXiv:2012.01070`)

Explicit counterexamples on `tentMeasure` for the Stieltjes inversion sign erratum (`rBrtr`) and
the missing conjugation errata (`solRmn` and `frmUmn`) in Section 4 of Leonid Zelenko, *Criterion
of holomorphy with respect to a coupling constant of continuous functions of a perturbed
self-adjoint operator* (`arXiv:2012.01070v1`), together with the joint HUE/FH/CLI witness
theorems on `tentMeasure`.

## Main declarations

- `Papers.«arxiv-2012.01070».erratum_stieltjes_sign_counterexample`
- `Papers.«arxiv-2012.01070».paperRMinus`
- `Papers.«arxiv-2012.01070».paperUMinus`
- `Papers.«arxiv-2012.01070».erratum_solRmn_and_frmUmn_counterexample`
- `Papers.«arxiv-2012.01070».hasHUEProperty_tentMeasure`
- `Papers.«arxiv-2012.01070».hasFHProperty_tentMeasure`
- `Papers.«arxiv-2012.01070».hasCLIProperty_tentMeasure`
-/

public section

noncomputable section

open scoped ComplexInnerProductSpace ENNReal Topology
open Complex ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Set

namespace Papers.arxiv_2012_01070

/-! ### Errata 1 (`rBrtr` Sign) and 2 (`solRmn` / `frmUmn` Conjugation) -/

section ErrataOneAndTwo

/-- **Erratum counterexample (`rBrtr` in `arXiv:2012.01070v1`)**:
With `B ρ λ = ∫ (t - λ)⁻¹ dρ`, Zelenko's printed Stieltjes inversion formula with `-π⁻¹` gives
`-1` on `(-2, 2]` for `tentMeasure`, whereas `tentMeasure.real (Set.Ioc (-2) 2) = 1`. -/
theorem erratum_stieltjes_sign_counterexample :
    Tendsto
        (fun τ : ℝ ↦
          (-Real.pi⁻¹) *
            ∫ t in (-2 : ℝ)..2,
              (borelTransform tentMeasure ((t : ℂ) + Complex.I * (τ : ℂ))).im)
        (𝓝[>] (0 : ℝ)) (𝓝 (-1)) ∧
      tentMeasure.real (Set.Ioc (-2 : ℝ) 2) = 1 ∧
      limUnder (𝓝[>] (0 : ℝ))
          (fun τ : ℝ ↦
            (-Real.pi⁻¹) *
              ∫ t in (-2 : ℝ)..2,
                (borelTransform tentMeasure ((t : ℂ) + Complex.I * (τ : ℂ))).im) ≠
        tentMeasure.real (Set.Ioc (-2 : ℝ) 2) := by
  have hAC := absolutelyContinuous_of_hasBTBProperty tentMeasure hasBTBProperty_tentMeasure
  have ha0 : tentMeasure {(-2 : ℝ)} = 0 := hAC Real.volume_singleton
  have hb0 : tentMeasure {(2 : ℝ)} = 0 := hAC Real.volume_singleton
  have hpos := tendsto_stieltjes_inversion tentMeasure (by norm_num : (-2 : ℝ) ≤ 2) ha0 hb0
  have hmeas : tentMeasure (Set.Ioc (-2 : ℝ) 2) = 1 := by
    have hcomp : (Set.Ioc (-2 : ℝ) 2)ᶜ ⊆ (Set.Icc (-1 : ℝ) 1)ᶜ := by
      intro t ht hcc
      exact ht ⟨by linarith [hcc.1], by linarith [hcc.2]⟩
    have h0 : tentMeasure (Set.Ioc (-2 : ℝ) 2)ᶜ = 0 := by
      refine measure_mono_null (hcomp.trans ?_) tentMeasure.measure_compl_support
      rw [support_tentMeasure]
    have huniv := measure_add_measure_compl (μ := tentMeasure)
      (measurableSet_Ioc (a := (-2 : ℝ)) (b := 2))
    rw [h0, add_zero, tentMeasure_univ] at huniv
    exact huniv
  have hreal : tentMeasure.real (Set.Ioc (-2 : ℝ) 2) = 1 := by
    rw [Measure.real, hmeas, ENNReal.toReal_one]
  rw [hreal] at hpos
  have hneg :
      Tendsto
        (fun τ : ℝ ↦
          (-Real.pi⁻¹) *
            ∫ t in (-2 : ℝ)..2,
              (borelTransform tentMeasure ((t : ℂ) + Complex.I * (τ : ℂ))).im)
        (𝓝[>] (0 : ℝ)) (𝓝 (-1)) := by
    simpa only [neg_mul] using hpos.neg
  refine ⟨hneg, hreal, ?_⟩
  rw [hneg.limUnder_eq, hreal]
  norm_num

/-- Zelenko's printed `R⁻` from equation `solRmn`, using `ψ_γ` instead of `ψ_{γ⋆}`. -/
def paperRMinus (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hBTB : HasBTBProperty ρ) (γ : ℂ) :
    Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ :=
  γ • rankOne ℂ (unitConstLp ρ)
    (embedLinfToL2Rho ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB) (psiGamma ρ hBTB γ))

theorem paperRMinus_def (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hBTB : HasBTBProperty ρ) (γ : ℂ) :
    paperRMinus ρ hBTB γ =
      γ • rankOne ℂ (unitConstLp ρ)
        (embedLinfToL2Rho ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
          (psiGamma ρ hBTB γ)) := by
  rw [paperRMinus]

/-- Zelenko's printed `U⁻` from equation `frmUmn`, using `star (ψ_γ)` instead of
`star (ψ_{γ⋆})`. -/
def paperUMinus (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hBTB : HasBTBProperty ρ) (γ : ℂ) :
    Lp ℂ 2 ρ →L[ℂ] Lp ℂ 2 ρ :=
  1 + (2 * (Real.pi : ℂ) * Complex.I * γ) •
    (embedL2ToRho ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
        (memLp_btbDensity_top_of_hasBTBProperty ρ hBTB) ∘L
      hardyRieszProj ∘L
      Lp.multiplicationOperator (star (psiGamma ρ hBTB γ)) ∘L
      mulDensityToL2 ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
        (memLp_btbDensity_top_of_hasBTBProperty ρ hBTB))

theorem paperUMinus_def (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hBTB : HasBTBProperty ρ) (γ : ℂ) :
    paperUMinus ρ hBTB γ =
      1 + (2 * (Real.pi : ℂ) * Complex.I * γ) •
        (embedL2ToRho ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
            (memLp_btbDensity_top_of_hasBTBProperty ρ hBTB) ∘L
          hardyRieszProj ∘L
          Lp.multiplicationOperator (star (psiGamma ρ hBTB γ)) ∘L
          mulDensityToL2 ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
            (memLp_btbDensity_top_of_hasBTBProperty ρ hBTB)) := by
  rw [paperUMinus]

private lemma paperRMinus_eq_rankOne_smul (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (hBTB : HasBTBProperty ρ) (γ : ℂ) :
    paperRMinus ρ hBTB γ =
      rankOne ℂ
        (embedLinfToL2Rho ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
          (1 : Lp ℂ ∞ (volume : Measure ℝ)))
        (embedLinfToL2Rho ρ (absolutelyContinuous_of_hasBTBProperty ρ hBTB)
          (starRingEnd ℂ γ • psiGamma ρ hBTB γ)) := by
  have hAC := absolutelyContinuous_of_hasBTBProperty ρ hBTB
  rw [paperRMinus_def, embedLinfToL2Rho_one ρ hAC, embedLinfToL2Rho_smul ρ hAC]
  ext1 f
  rw [smul_apply, rankOne_apply, rankOne_apply, inner_smul_left, starRingEnd_self_apply, smul_smul]

private lemma paperRMinus_tentMeasure_ne_friedrichsRMinus {γ : ℂ}
    (hγ : γ ∈ Metric.ball (0 : ℂ) (btbSmallRadius tentMeasure hasBTBProperty_tentMeasure))
    (him : γ.im ≠ 0) :
    paperRMinus tentMeasure hasBTBProperty_tentMeasure γ ≠
      friedrichsRMinus tentMeasure hasBTBProperty_tentMeasure γ := by
  intro heq
  set ρ := tentMeasure
  have hBTB := hasBTBProperty_tentMeasure
  have hAC := absolutelyContinuous_of_hasBTBProperty ρ hBTB
  have hγ_ne : γ ≠ 0 := fun h0 ↦ him (by rw [h0, Complex.zero_im])
  have hg_ne : unitConstLp ρ ≠ 0 := fun h0 ↦ by
    have hnorm := norm_unitConstLp_tentMeasure
    rw [show unitConstLp tentMeasure = unitConstLp ρ from rfl, h0, norm_zero] at hnorm
    linarith
  have hslot : ∀ f : Lp ℂ 2 ρ,
      ⟪embedLinfToL2Rho ρ hAC (psiGamma ρ hBTB γ), f⟫_ℂ =
        ⟪embedLinfToL2Rho ρ hAC (psiGamma ρ hBTB (starRingEnd ℂ γ)), f⟫_ℂ := fun f ↦ by
    have happ := DFunLike.congr_fun heq f
    rw [paperRMinus_def, friedrichsRMinus_def, smul_apply, smul_apply, rankOne_apply,
      rankOne_apply] at happ
    have happ' := congrArg (γ⁻¹ • ·) happ
    rw [inv_smul_smul₀ hγ_ne, inv_smul_smul₀ hγ_ne] at happ'
    exact smul_left_injective ℂ hg_ne happ'
  have hvec : embedLinfToL2Rho ρ hAC (psiGamma ρ hBTB γ) =
      embedLinfToL2Rho ρ hAC (psiGamma ρ hBTB (starRingEnd ℂ γ)) :=
    ext_inner_right ℂ hslot
  have hγ' : starRingEnd ℂ γ ∈ Metric.ball (0 : ℂ) (btbSmallRadius ρ hBTB) := by
    simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_conj] using hγ
  have hae_psi : ∀ᵐ x ∂ρ, psiGamma ρ hBTB γ x = psiGamma ρ hBTB (starRingEnd ℂ γ) x := by
    filter_upwards [coeFn_embedLinfToL2Rho ρ hAC (psiGamma ρ hBTB γ),
      coeFn_embedLinfToL2Rho ρ hAC (psiGamma ρ hBTB (starRingEnd ℂ γ)),
      Lp.ext_iff.mp hvec] with x h1 h2 h3
    rw [← h1, ← h2, h3]
  have hae_inv1 := ae_psiDenom_mul_psiGamma_rho ρ hBTB hγ
  have hae_inv2 := ae_psiDenom_mul_psiGamma_rho ρ hBTB hγ'
  have hae_den1 := ae_psiDenom_eq_rho ρ hBTB γ
  have hae_den2 := ae_psiDenom_eq_rho ρ hBTB (starRingEnd ℂ γ)
  have hP0 : ∀ᵐ x ∂ρ, hardyProjBtbLinf ρ hBTB x = 0 := by
    filter_upwards [hae_psi, hae_inv1, hae_inv2, hae_den1, hae_den2] with x hψ hi1 hi2 hd1 hd2
    have hpg_ne : psiGamma ρ hBTB γ x ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at hi1; exact one_ne_zero hi1.symm
    have hden_eq : psiDenom ρ hBTB γ x = psiDenom ρ hBTB (starRingEnd ℂ γ) x := by
      have hm : psiDenom ρ hBTB γ x * psiGamma ρ hBTB γ x =
          psiDenom ρ hBTB (starRingEnd ℂ γ) x * psiGamma ρ hBTB γ x := by
        rw [hi1, hψ, hi2]
      exact mul_right_cancel₀ hpg_ne hm
    rw [hd1, hd2] at hden_eq
    have hdiff : 2 * (Real.pi : ℂ) * Complex.I * (γ - starRingEnd ℂ γ) *
        hardyProjBtbLinf ρ hBTB x = 0 := by
      linear_combination hden_eq
    have hcoeff : 2 * (Real.pi : ℂ) * Complex.I * (γ - starRingEnd ℂ γ) ≠ 0 := by
      have hsub : γ - starRingEnd ℂ γ = 2 * Complex.I * (γ.im : ℂ) := by
        apply Complex.ext
        · simp
        · simp [Complex.conj_im]; ring
      rw [hsub]
      simp [Real.pi_ne_zero, Complex.I_ne_zero, him]
    exact (mul_eq_zero.mp hdiff).resolve_left hcoeff
  exact not_ae_const_tentMeasure_hardyProjBtbLinf 0 hP0

/-- **Erratum counterexample (`solRmn` and `frmUmn` in `arXiv:2012.01070v1`)**:
For every non-real `γ ∈ ball 0 (friedrichsUnitaryRadius tentMeasure ...)`, Zelenko's printed
`paperRMinus` fails `R = γ B (1 - Γ R)` and `paperUMinus` fails `U_γ⁺ * U⁻ = 1`, with an
explicit pure-imaginary witness `γ₀ = (friedrichsUnitaryRadius / 2) * i`. -/
theorem erratum_solRmn_and_frmUmn_counterexample :
    (∀ γ ∈ Metric.ball (0 : ℂ) (friedrichsUnitaryRadius tentMeasure hasBTBProperty_tentMeasure),
      γ.im ≠ 0 →
      paperRMinus tentMeasure hasBTBProperty_tentMeasure γ ≠
        γ • (rankOneUnitPerturb tentMeasure *
          (1 - gammaLim (multIdOp tentMeasure isCompact_support_tentMeasure)
            (paperRMinus tentMeasure hasBTBProperty_tentMeasure γ))) ∧
      friedrichsUPlus tentMeasure isCompact_support_tentMeasure hasBTBProperty_tentMeasure γ *
        paperUMinus tentMeasure hasBTBProperty_tentMeasure γ ≠ 1) ∧
    ∃ γ₀ ∈ Metric.ball (0 : ℂ) (friedrichsUnitaryRadius tentMeasure hasBTBProperty_tentMeasure),
      γ₀.im ≠ 0 := by
  set ρ := tentMeasure
  set hcomp := isCompact_support_tentMeasure
  have hBTB := hasBTBProperty_tentMeasure
  have hAC := absolutelyContinuous_of_hasBTBProperty ρ hBTB
  have hden := memLp_btbDensity_top_of_hasBTBProperty ρ hBTB
  refine ⟨fun γ hγ him ↦ ?_, ?_⟩
  · have hγ_small : γ ∈ Metric.ball (0 : ℂ) (btbSmallRadius ρ hBTB) :=
      Metric.ball_subset_ball (friedrichsUnitaryRadius_lt_btbSmallRadius ρ hBTB).le hγ
    have hneq := paperRMinus_tentMeasure_ne_friedrichsRMinus hγ_small him
    refine ⟨fun heq ↦ hneq ?_, fun hinv ↦ hneq ?_⟩
    · rw [paperRMinus_eq_rankOne_smul] at heq ⊢
      exact friedrichsRMinus_unique ρ hcomp hBTB hγ_small heq
    · have hU_eq : paperUMinus ρ hBTB γ =
          1 - gammaLim (multIdOp ρ hcomp) (paperRMinus ρ hBTB γ) := by
        rw [paperUMinus_def, paperRMinus_eq_rankOne_smul, gammaLim_rankOne_eq ρ hcomp hAC hden]
        have hid : Lp.multiplicationOperator (1 : Lp ℂ ∞ (volume : Measure ℝ)) =
            ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure ℝ)) := by
          rw [← map_one (algebraMap ℂ (Lp ℂ ∞ (volume : Measure ℝ))),
            Lp.multiplicationOperator_algebraMap, one_smul]
        have hmul : mulConjDensityToL2 ρ hAC hden (starRingEnd ℂ γ • psiGamma ρ hBTB γ) =
            γ • (Lp.multiplicationOperator (star (psiGamma ρ hBTB γ)) ∘L
              mulDensityToL2 ρ hAC hden) := by
          rw [mulConjDensityToL2_def, star_smul, Complex.star_def, starRingEnd_self_apply,
            Lp.multiplicationOperator_smul, smul_comp]
        rw [hid, id_comp, hmul, comp_smul, comp_smul, smul_smul,
          show (-2 * (Real.pi : ℂ) * Complex.I) * γ = -(2 * (Real.pi : ℂ) * Complex.I * γ) by
            ring, neg_smul, sub_neg_eq_add]
      have hleft := friedrichsUMinus_mul_friedrichsUPlus ρ hcomp hBTB hγ
      have hU_m : paperUMinus ρ hBTB γ = friedrichsUMinus ρ hcomp hBTB γ := by
        calc paperUMinus ρ hBTB γ
            = (friedrichsUMinus ρ hcomp hBTB γ * friedrichsUPlus ρ hcomp hBTB γ) *
                paperUMinus ρ hBTB γ := by rw [hleft, one_mul]
          _ = friedrichsUMinus ρ hcomp hBTB γ *
                (friedrichsUPlus ρ hcomp hBTB γ * paperUMinus ρ hBTB γ) := mul_assoc _ _ _
          _ = friedrichsUMinus ρ hcomp hBTB γ := by rw [hinv, mul_one]
      rw [hU_eq, friedrichsUMinus_def] at hU_m
      have hgam_eq : gammaLim (multIdOp ρ hcomp) (paperRMinus ρ hBTB γ) =
          gammaLim (multIdOp ρ hcomp) (friedrichsRMinus ρ hBTB γ) := by
        calc gammaLim (multIdOp ρ hcomp) (paperRMinus ρ hBTB γ)
            = 1 - (1 - gammaLim (multIdOp ρ hcomp) (paperRMinus ρ hBTB γ)) :=
              (sub_sub_cancel 1 _).symm
          _ = 1 - (1 - gammaLim (multIdOp ρ hcomp) (friedrichsRMinus ρ hBTB γ)) := by rw [hU_m]
          _ = gammaLim (multIdOp ρ hcomp) (friedrichsRMinus ρ hBTB γ) := sub_sub_cancel 1 _
      have hdom1 : MemDomGamma (multIdOp ρ hcomp) (paperRMinus ρ hBTB γ) := by
        rw [paperRMinus_eq_rankOne_smul]; exact memDomGamma_rankOne ρ hcomp hAC hden _ _
      have hdom2 := memDomGamma_friedrichsRMinus ρ hcomp hBTB γ
      calc paperRMinus ρ hBTB γ
          = multIdOp ρ hcomp * gammaLim (multIdOp ρ hcomp) (paperRMinus ρ hBTB γ) -
              gammaLim (multIdOp ρ hcomp) (paperRMinus ρ hBTB γ) * multIdOp ρ hcomp :=
            (commutator_gammaLim (isSelfAdjoint_multIdOp ρ hcomp) hdom1).symm
        _ = multIdOp ρ hcomp * gammaLim (multIdOp ρ hcomp) (friedrichsRMinus ρ hBTB γ) -
              gammaLim (multIdOp ρ hcomp) (friedrichsRMinus ρ hBTB γ) * multIdOp ρ hcomp := by
            rw [hgam_eq]
        _ = friedrichsRMinus ρ hBTB γ :=
            commutator_gammaLim (isSelfAdjoint_multIdOp ρ hcomp) hdom2
  · set r : ℝ := friedrichsUnitaryRadius ρ hBTB / 2
    have hr : 0 < r := half_pos (friedrichsUnitaryRadius_pos ρ hBTB)
    refine ⟨(r : ℂ) * Complex.I, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr.le, Complex.norm_I, mul_one]
      exact half_lt_self (friedrichsUnitaryRadius_pos ρ hBTB)
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
        Complex.I_re, mul_zero, add_zero]
      exact hr.ne'

end ErrataOneAndTwo

/-! ### Joint Intended-Domain Witness (`HUE`, `FH`, `CLI`) on `tentMeasure` -/

section TentMeasurePropertiesWitness

/-- Joint intended-domain witness: `(multIdOp tentMeasure, rankOneUnitPerturb tentMeasure)` has
the Holomorphic Unitary Equivalence property on the infinite-dimensional space
`L²(ℝ, tentMeasure)`. -/
theorem hasHUEProperty_tentMeasure :
    HasHUEProperty (multIdOp tentMeasure isCompact_support_tentMeasure)
      (rankOneUnitPerturb tentMeasure) :=
  hasHUEProperty_of_hasBTBProperty tentMeasure isCompact_support_tentMeasure
    hasBTBProperty_tentMeasure

/-- Joint intended-domain witness: `(multIdOp tentMeasure, rankOneUnitPerturb tentMeasure)` has
the Functional Holomorphy property. -/
theorem hasFHProperty_tentMeasure :
    HasFHProperty (multIdOp tentMeasure isCompact_support_tentMeasure)
      (rankOneUnitPerturb tentMeasure) :=
  hasHUEProperty_tentMeasure.hasFHProperty
    (isSelfAdjoint_multIdOp tentMeasure isCompact_support_tentMeasure)

/-- Joint intended-domain witness: `(multIdOp tentMeasure, rankOneUnitPerturb tentMeasure)` has
the Complex Local Isospectrality property. -/
theorem hasCLIProperty_tentMeasure :
    HasCLIProperty (multIdOp tentMeasure isCompact_support_tentMeasure)
      (rankOneUnitPerturb tentMeasure) :=
  hasHUEProperty_tentMeasure.hasCLIProperty

end TentMeasurePropertiesWitness

end Papers.arxiv_2012_01070
