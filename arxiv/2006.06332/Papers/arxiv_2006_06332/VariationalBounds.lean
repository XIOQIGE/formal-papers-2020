module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Borja Rodríguez-Gálvez, Ragnar Thobaben,
   Mikael Skoglund, "A Variational Approach to Privacy and Fairness", arXiv:2006.06332,
   https://arxiv.org/abs/2006.06332. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2006_06332.Formulations
public import PaperLib.InformationTheory.KullbackLeibler.VariationalBoundsExt
public import PaperLib.InformationTheory.KullbackLeibler.Gaussian
public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Tactic.Linarith
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Variational Bounds, Reparametrization Trick, Empirical Costs, and Gaussian KL

Formalizes Section II-C (Eqs. (5)–(9)) and isotropic Gaussian encoder KL and reparametrization
(Section III, Appendix E-B) of Rodríguez-Gálvez, Thobaben, and Skoglund (`arXiv:2006.06332`).

## Main declarations

* Eq. (5): `toReal_mutualInfoRV_le_integral_klDiv_condDistrib`, `map_snd_prod_sourceChannelLaw`,
  `mutualInfoRV_sourceChannelLaw_eq_channelMutualInfo`,
  `mutualInfoRV_sourceChannelLaw_le_lintegral_klDiv`,
  `toReal_mutualInfoRV_sourceChannelLaw_le_integral_klDiv`, and CPF/CFB specializations.
* Eqs. (6)–(7): `integral_log_div_eq_sub`, `variational_const_shift_le_iff`,
  `cpf_condMutualInfoRV_eq_add_integral_log_div`,
  `cpf_integral_log_div_le_toReal_condMutualInfoRV`, `cfb_condMutualInfoRV_eq_add_integral_log_div`,
  `cfb_integral_log_div_le_toReal_condMutualInfoRV`, `variationalCPFObjective`,
  `variationalCFBObjective`, `cpfAltChannelLagrangian_le_variational`,
  `cfbAltChannelLagrangian_le_variational`.
* Reparametrization trick (`main.tex:166`): `reparamKernel`, `reparamKernel_apply`,
  `lintegral_reparamKernel`, `integral_reparamKernel`,
  `condMutualInfoRV_reparamKernel_cpf_eq_zero`, `condMutualInfoRV_reparamKernel_cfb_eq_zero`,
  `condMutualInfoRV_reparamKernel_cfb_pairwise_eq_zero`.
* Empirical costs Eqs. (8)–(9): `empiricalKernelCPFCost`, `empiricalCPFCost`,
  `empiricalKernelCFBCost`, `empiricalCFBCost`, `empiricalCPFCost_eq_variationalCPFObjective`,
  `empiricalCFBCost_eq_variationalCFBObjective`, `cpfAltChannelLagrangian_empirical_le`,
  `cfbAltChannelLagrangian_empirical_le`.
* Isotropic Gaussian KL & reparametrization (`main.tex:197–199, 576–582`):
  `toReal_klDiv_pi_gaussianReal_isotropic`, `toReal_klDiv_pi_gaussianReal_isotropic_of_pos`,
  `toReal_klDiv_multivariateGaussian_isotropic`,
  `toReal_klDiv_multivariateGaussian_isotropic_of_pos`, `pi_gaussianReal_reparam`,
  `multivariateGaussian_isotropic_reparam`, `reparamKernel_isotropicGaussian`.

## Source correspondence

* `main.tex` (`arXiv:2006.06332`, 2021-09-06 revision):
  - Section II-C (L142–191): Eq. (5) (L159), Eq. (6) (L161), Eq. (7) (L163), reparametrization
    trick (L166), Eq. (8) (L172–174), Eq. (9) (L177–179).
  - Section III (L197–199) and Appendix E-B (L574–583).
-/

public section

noncomputable section

open PaperLib.InformationTheory InformationTheory MeasureTheory ProbabilityTheory Real Set
  TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2006_06332

/-! ### Variational Upper Bound Eq. (5) (Section II-C) -/

/-- Real-valued **Eq. (5)** in general random-variable form. -/
theorem toReal_mutualInfoRV_le_integral_klDiv_condDistrib {𝒳 𝒴 Ω : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴] [MeasurableSpace Ω] {X : Ω → 𝒳}
    {Y : Ω → 𝒴} {P : Measure Ω} [IsProbabilityMeasure P] (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) (ν : Measure 𝒴) [IsProbabilityMeasure ν]
    (hfin : ∫⁻ x, klDiv (condDistrib Y X P x) ν ∂(P.map X) ≠ ∞) :
    (mutualInfoRV X Y P).toReal ≤ ∫ x, (klDiv (condDistrib Y X P x) ν).toReal ∂(P.map X) := by
  have hle := mutualInfoRV_le_lintegral_klDiv_condDistrib hX hY ν
  have hmeas : Measurable fun x ↦ klDiv (condDistrib Y X P x) ν :=
    Kernel.measurable_klDiv (condDistrib Y X P) (Kernel.const 𝒳 ν)
  rw [integral_toReal hmeas.aemeasurable (ae_lt_top hmeas hfin)]
  exact ENNReal.toReal_mono hfin hle

section SourceChannel

variable {α 𝒳 𝒴 : Type*} [MeasurableSpace α] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]

/-- The `(X, Y)` marginal of `sourceChannelLaw μ κ` is `(μ.map Prod.snd) ⊗ₘ κ`. -/
theorem map_snd_prod_sourceChannelLaw (μ : Measure (α × 𝒳)) [SFinite μ] (κ : Kernel 𝒳 𝒴)
    [IsSFiniteKernel κ] :
    (sourceChannelLaw μ κ).map (fun q : (α × 𝒳) × 𝒴 ↦ (q.1.2, q.2)) = (μ.map Prod.snd) ⊗ₘ κ := by
  ext s hs
  have hm : Measurable (fun q : (α × 𝒳) × 𝒴 ↦ (q.1.2, q.2)) :=
    measurable_fst.snd.prodMk measurable_snd
  rw [Measure.map_apply hm hs, sourceChannelLaw_def, Measure.compProd_apply (hm hs),
    Measure.compProd_apply hs, lintegral_map (κ.measurable_kernel_prodMk_left hs) measurable_snd]
  exact lintegral_congr fun p ↦ by rw [Kernel.comap_apply]; rfl

/-- Under `sourceChannelLaw μ κ`, `mutualInfoRV` of `(q.1.2, q.2)` is `channelMutualInfo`. -/
theorem mutualInfoRV_sourceChannelLaw_eq_channelMutualInfo (μ : Measure (α × 𝒳)) [SFinite μ]
    (κ : Kernel 𝒳 𝒴) [IsSFiniteKernel κ] :
    mutualInfoRV (fun q : (α × 𝒳) × 𝒴 ↦ q.1.2) Prod.snd (sourceChannelLaw μ κ) =
      channelMutualInfo (μ.map Prod.snd) κ := by
  rw [mutualInfoRV_def, channelMutualInfo_def, map_snd_prod_sourceChannelLaw]

variable [StandardBorelSpace 𝒴]

/-- **Eq. (5)** in channel form. -/
theorem mutualInfoRV_sourceChannelLaw_le_lintegral_klDiv (μ : Measure (α × 𝒳))
    [IsProbabilityMeasure μ] (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] (ν : Measure 𝒴)
    [IsProbabilityMeasure ν] :
    mutualInfoRV (fun q : (α × 𝒳) × 𝒴 ↦ q.1.2) Prod.snd (sourceChannelLaw μ κ) ≤
      ∫⁻ x, klDiv (κ x) ν ∂(μ.map Prod.snd) := by
  have : IsProbabilityMeasure (μ.map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
  rw [mutualInfoRV_sourceChannelLaw_eq_channelMutualInfo]
  exact channelMutualInfo_le_lintegral_klDiv (μ.map Prod.snd) κ ν

/-- Real-valued **Eq. (5)** in channel form under finite expected KL. -/
theorem toReal_mutualInfoRV_sourceChannelLaw_le_integral_klDiv (μ : Measure (α × 𝒳))
    [IsProbabilityMeasure μ] (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] (ν : Measure 𝒴)
    [IsProbabilityMeasure ν] (hfin : ∫⁻ x, klDiv (κ x) ν ∂(μ.map Prod.snd) ≠ ∞) :
    (mutualInfoRV (fun q : (α × 𝒳) × 𝒴 ↦ q.1.2) Prod.snd (sourceChannelLaw μ κ)).toReal ≤
      ∫ x, (klDiv (κ x) ν).toReal ∂(μ.map Prod.snd) := by
  have hle := mutualInfoRV_sourceChannelLaw_le_lintegral_klDiv μ κ ν
  have hmeas : Measurable fun x ↦ klDiv (κ x) ν := Kernel.measurable_klDiv κ (Kernel.const 𝒳 ν)
  rw [integral_toReal hmeas.aemeasurable (ae_lt_top hmeas hfin)]
  exact ENNReal.toReal_mono hfin hle

/-- **Eq. (5)** specialized to CPF coordinates `cpfX`, `cpfY` in `[0, ∞]`. -/
theorem mutualInfoRV_cpfX_cpfY_le_lintegral_klDiv {𝒮 : Type*} [MeasurableSpace 𝒮]
    (μ : Measure (𝒮 × 𝒳)) [IsProbabilityMeasure μ] (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ]
    (ν : Measure 𝒴) [IsProbabilityMeasure ν] :
    mutualInfoRV cpfX cpfY (sourceChannelLaw μ κ) ≤ ∫⁻ x, klDiv (κ x) ν ∂(μ.map Prod.snd) :=
  mutualInfoRV_sourceChannelLaw_le_lintegral_klDiv μ κ ν

/-- Real-valued **Eq. (5)** specialized to CPF coordinates `cpfX`, `cpfY`. -/
theorem toReal_mutualInfoRV_cpfX_cpfY_le_integral_klDiv {𝒮 : Type*} [MeasurableSpace 𝒮]
    (μ : Measure (𝒮 × 𝒳)) [IsProbabilityMeasure μ] (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ]
    (ν : Measure 𝒴) [IsProbabilityMeasure ν]
    (hfin : ∫⁻ x, klDiv (κ x) ν ∂(μ.map Prod.snd) ≠ ∞) :
    (mutualInfoRV cpfX cpfY (sourceChannelLaw μ κ)).toReal ≤
      ∫ x, (klDiv (κ x) ν).toReal ∂(μ.map Prod.snd) :=
  toReal_mutualInfoRV_sourceChannelLaw_le_integral_klDiv μ κ ν hfin

/-- **Eq. (5)** specialized to CFB coordinates `cfbX`, `cfbY` in `[0, ∞]`. -/
theorem mutualInfoRV_cfbX_cfbY_le_lintegral_klDiv {𝒮 𝒯 : Type*} [MeasurableSpace 𝒮]
    [MeasurableSpace 𝒯] (μ : Measure ((𝒮 × 𝒯) × 𝒳)) [IsProbabilityMeasure μ]
    (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] (ν : Measure 𝒴) [IsProbabilityMeasure ν] :
    mutualInfoRV cfbX cfbY (sourceChannelLaw μ κ) ≤ ∫⁻ x, klDiv (κ x) ν ∂(μ.map Prod.snd) :=
  mutualInfoRV_sourceChannelLaw_le_lintegral_klDiv μ κ ν

/-- Real-valued **Eq. (5)** specialized to CFB coordinates `cfbX`, `cfbY`. -/
theorem toReal_mutualInfoRV_cfbX_cfbY_le_integral_klDiv {𝒮 𝒯 : Type*} [MeasurableSpace 𝒮]
    [MeasurableSpace 𝒯] (μ : Measure ((𝒮 × 𝒯) × 𝒳)) [IsProbabilityMeasure μ]
    (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] (ν : Measure 𝒴) [IsProbabilityMeasure ν]
    (hfin : ∫⁻ x, klDiv (κ x) ν ∂(μ.map Prod.snd) ≠ ∞) :
    (mutualInfoRV cfbX cfbY (sourceChannelLaw μ κ)).toReal ≤
      ∫ x, (klDiv (κ x) ν).toReal ∂(μ.map Prod.snd) :=
  toReal_mutualInfoRV_sourceChannelLaw_le_integral_klDiv μ κ ν hfin

end SourceChannel

/-! ### Variational Lower Bounds Eqs. (6)–(7) and Lagrangian Upper Bounds -/

section ConstantSeparation

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Integrability of `log (q / p₀)` from integrability of `log q` and `log p₀`. -/
theorem integrable_log_div_of_integrable {P : Measure Ω} {qExpr p₀Expr : Ω → ℝ}
    (hq_int : Integrable (fun ω ↦ Real.log (qExpr ω)) P)
    (hp₀_int : Integrable (fun ω ↦ Real.log (p₀Expr ω)) P)
    (hq_ne : ∀ᵐ ω ∂P, qExpr ω ≠ 0) (hp₀_ne : ∀ᵐ ω ∂P, p₀Expr ω ≠ 0) :
    Integrable (fun ω ↦ Real.log (qExpr ω / p₀Expr ω)) P := by
  have hae : (fun ω ↦ Real.log (qExpr ω / p₀Expr ω)) =ᵐ[P]
      fun ω ↦ Real.log (qExpr ω) - Real.log (p₀Expr ω) := by
    filter_upwards [hq_ne, hp₀_ne] with ω h1 h2; exact Real.log_div h1 h2
  exact (integrable_congr hae).mpr (hq_int.sub hp₀_int)

/-- **Constant-separation identity** (`main.tex:166`):
$\mathbb{E}[\log(q / p_0)] = \mathbb{E}[\log q] - \mathbb{E}[\log p_0]$. -/
theorem integral_log_div_eq_sub {P : Measure Ω} {qExpr p₀Expr : Ω → ℝ}
    (hq_int : Integrable (fun ω ↦ Real.log (qExpr ω)) P)
    (hp₀_int : Integrable (fun ω ↦ Real.log (p₀Expr ω)) P)
    (hq_ne : ∀ᵐ ω ∂P, qExpr ω ≠ 0) (hp₀_ne : ∀ᵐ ω ∂P, p₀Expr ω ≠ 0) :
    ∫ ω, Real.log (qExpr ω / p₀Expr ω) ∂P =
      ∫ ω, Real.log (qExpr ω) ∂P - ∫ ω, Real.log (p₀Expr ω) ∂P := by
  have hae : (fun ω ↦ Real.log (qExpr ω / p₀Expr ω)) =ᵐ[P]
      fun ω ↦ Real.log (qExpr ω) - Real.log (p₀Expr ω) := by
    filter_upwards [hq_ne, hp₀_ne] with ω h1 h2; exact Real.log_div h1 h2
  rw [integral_congr_ae hae, integral_sub hq_int hp₀_int]

/-- Dropping a fixed additive constant from two variational objectives preserves their order. -/
theorem variational_const_shift_le_iff (obj₁ obj₂ c : ℝ) : obj₁ - c ≤ obj₂ - c ↔ obj₁ ≤ obj₂ := by
  constructor <;> intro h <;> linarith

end ConstantSeparation

section VariationalLowerBound

variable {𝒮 𝒯 𝒳 𝒴 : Type*} [MeasurableSpace 𝒮] [MeasurableSpace 𝒯] [MeasurableSpace 𝒳]
  [MeasurableSpace 𝒴]

private lemma map_fst_sourceChannelLaw {α : Type*} [MeasurableSpace α] (μ : Measure (α × 𝒳))
    [SFinite μ] (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] :
    (sourceChannelLaw μ κ).map Prod.fst = μ := fst_sourceChannelLaw μ κ

private lemma integrable_comp_fst_sourceChannelLaw {α : Type*} [MeasurableSpace α]
    (μ : Measure (α × 𝒳)) [SFinite μ] (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] {g : α × 𝒳 → ℝ}
    (hg : Measurable g) (hint : Integrable g μ) :
    Integrable (fun ω : (α × 𝒳) × 𝒴 ↦ g ω.1) (sourceChannelLaw μ κ) := by
  change Integrable (g ∘ Prod.fst) (sourceChannelLaw μ κ)
  rw [← integrable_map_measure hg.aestronglyMeasurable measurable_fst.aemeasurable,
    map_fst_sourceChannelLaw μ κ]
  exact hint

private lemma ae_comp_fst_sourceChannelLaw {α : Type*} [MeasurableSpace α] (μ : Measure (α × 𝒳))
    [SFinite μ] (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] {P : α × 𝒳 → Prop} (hP : ∀ᵐ p ∂μ, P p) :
    ∀ᵐ ω ∂(sourceChannelLaw μ κ), P ω.1 := by
  rw [← map_fst_sourceChannelLaw μ κ] at hP; exact ae_of_ae_map measurable_fst.aemeasurable hP

/-- Under `sourceChannelLaw μ κ`, `condDistrib cpfX cpfS` agrees a.e. with
`condDistrib Prod.snd Prod.fst μ`, independent of `κ`. -/
theorem condDistrib_cpfX_cpfS_ae_eq [StandardBorelSpace 𝒳] [Nonempty 𝒳] (μ : Measure (𝒮 × 𝒳))
    [IsFiniteMeasure μ] (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] :
    condDistrib cpfX cpfS (sourceChannelLaw μ κ) =ᵐ[μ.map Prod.fst]
      condDistrib Prod.snd Prod.fst μ := by
  have hmapSX : (sourceChannelLaw μ κ).map (fun q ↦ (cpfS q, cpfX q)) = μ :=
    map_fst_sourceChannelLaw μ κ
  have hmapS : (sourceChannelLaw μ κ).map cpfS = μ.map Prod.fst := by
    change (sourceChannelLaw μ κ).map (Prod.fst ∘ Prod.fst) = μ.map Prod.fst
    rw [← Measure.map_map measurable_fst measurable_fst, map_fst_sourceChannelLaw]
  have hdis : (sourceChannelLaw μ κ).map (fun q ↦ (cpfS q, cpfX q)) =
      (sourceChannelLaw μ κ).map cpfS ⊗ₘ condDistrib Prod.snd Prod.fst μ := by
    rw [hmapSX, hmapS]
    have h := (compProd_map_condDistrib (μ := μ) measurable_fst.aemeasurable
      measurable_snd.aemeasurable).symm
    rwa [show (fun a : 𝒮 × 𝒳 ↦ (a.1, a.2)) = id from rfl, Measure.map_id] at h
  have hae := condDistrib_ae_eq_of_measure_eq_compProd measurable_cpfS.aemeasurable
    measurable_cpfX.aemeasurable hdis
  rwa [hmapS] at hae

/-- Under `sourceChannelLaw μ κ`, $\mathbb{E}[\log p_0(S, X)] = \int \log p_0\,d\mu$
(`main.tex:166`). -/
theorem integral_log_p₀_sourceChannelLaw_cpf (μ : Measure (𝒮 × 𝒳)) [SFinite μ] (κ : Kernel 𝒳 𝒴)
    [IsMarkovKernel κ] {p₀ : 𝒮 → 𝒳 → ℝ} (hp₀ : StronglyMeasurable (Function.uncurry p₀)) :
    ∫ q, Real.log (p₀ (cpfS q) (cpfX q)) ∂(sourceChannelLaw μ κ) =
      ∫ p, Real.log (p₀ p.1 p.2) ∂μ := by
  have hsm : StronglyMeasurable (fun p : 𝒮 × 𝒳 ↦ Real.log (p₀ p.1 p.2)) :=
    hp₀.measurable.log.stronglyMeasurable
  change ∫ q, (fun p : 𝒮 × 𝒳 ↦ Real.log (p₀ p.1 p.2)) (Prod.fst q) ∂(sourceChannelLaw μ κ) = _
  rw [← integral_map measurable_fst.aemeasurable hsm.aestronglyMeasurable,
    map_fst_sourceChannelLaw]

/-- Under `sourceChannelLaw μ κ` for CFB, `condDistrib cfbT cfbS` agrees a.e. with the data-law
conditional, independent of `κ`. -/
theorem condDistrib_cfbT_cfbS_ae_eq [StandardBorelSpace 𝒯] [Nonempty 𝒯]
    (μ : Measure ((𝒮 × 𝒯) × 𝒳)) [IsFiniteMeasure μ] (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] :
    condDistrib cfbT cfbS (sourceChannelLaw μ κ) =ᵐ[μ.map (fun p : (𝒮 × 𝒯) × 𝒳 ↦ p.1.1)]
      condDistrib (fun p : (𝒮 × 𝒯) × 𝒳 ↦ p.1.2) (fun p ↦ p.1.1) μ := by
  have hmapS : (sourceChannelLaw μ κ).map cfbS = μ.map (fun p : (𝒮 × 𝒯) × 𝒳 ↦ p.1.1) := by
    change (sourceChannelLaw μ κ).map ((fun p : (𝒮 × 𝒯) × 𝒳 ↦ p.1.1) ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_fst.fst measurable_fst, map_fst_sourceChannelLaw]
  have hmapST : (sourceChannelLaw μ κ).map (fun q ↦ (cfbS q, cfbT q)) =
      μ.map (fun p : (𝒮 × 𝒯) × 𝒳 ↦ (p.1.1, p.1.2)) := by
    change (sourceChannelLaw μ κ).map (Prod.fst ∘ Prod.fst) = μ.map Prod.fst
    rw [← Measure.map_map measurable_fst measurable_fst, map_fst_sourceChannelLaw]
  have hdis : (sourceChannelLaw μ κ).map (fun q ↦ (cfbS q, cfbT q)) =
      (sourceChannelLaw μ κ).map cfbS ⊗ₘ
        condDistrib (fun p : (𝒮 × 𝒯) × 𝒳 ↦ p.1.2) (fun p ↦ p.1.1) μ := by
    rw [hmapST, hmapS]
    exact (compProd_map_condDistrib measurable_fst.fst.aemeasurable
      measurable_fst.snd.aemeasurable).symm
  have hae := condDistrib_ae_eq_of_measure_eq_compProd measurable_cfbS.aemeasurable
    measurable_cfbT.aemeasurable hdis
  rwa [hmapS] at hae

/-- Under `sourceChannelLaw μ κ` for CFB, $\mathbb{E}[\log p_0(S, T)] = \int \log p_0\,d\mu$
(`main.tex:166`). -/
theorem integral_log_p₀_sourceChannelLaw_cfb (μ : Measure ((𝒮 × 𝒯) × 𝒳)) [SFinite μ]
    (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] {p₀ : 𝒮 → 𝒯 → ℝ}
    (hp₀ : StronglyMeasurable (Function.uncurry p₀)) :
    ∫ q, Real.log (p₀ (cfbS q) (cfbT q)) ∂(sourceChannelLaw μ κ) =
      ∫ p, Real.log (p₀ p.1.1 p.1.2) ∂μ := by
  have hsm : StronglyMeasurable (fun p : (𝒮 × 𝒯) × 𝒳 ↦ Real.log (p₀ p.1.1 p.1.2)) :=
    (hp₀.measurable.comp (measurable_fst.fst.prodMk measurable_fst.snd)).log.stronglyMeasurable
  change ∫ q, (fun p : (𝒮 × 𝒯) × 𝒳 ↦ Real.log (p₀ p.1.1 p.1.2)) (Prod.fst q)
      ∂(sourceChannelLaw μ κ) = _
  rw [← integral_map measurable_fst.aemeasurable hsm.aestronglyMeasurable,
    map_fst_sourceChannelLaw]

/-- Population variational objective for $\mathcal{J}_{\mathrm{CPF}}$. -/
def variationalCPFObjective (μ : Measure (𝒮 × 𝒳)) (κ : Kernel 𝒳 𝒴) (ν : Measure 𝒴)
    (q : 𝒮 × 𝒴 → 𝒳 → ℝ) (gamma : ℝ) : ℝ :=
  ∫ x, (klDiv (κ x) ν).toReal ∂(μ.map Prod.snd) -
    gamma * ∫ ω, Real.log (q (cpfS ω, cpfY ω) (cpfX ω)) ∂(sourceChannelLaw μ κ)

theorem variationalCPFObjective_def (μ : Measure (𝒮 × 𝒳)) (κ : Kernel 𝒳 𝒴) (ν : Measure 𝒴)
    (q : 𝒮 × 𝒴 → 𝒳 → ℝ) (gamma : ℝ) :
    variationalCPFObjective μ κ ν q gamma =
      ∫ x, (klDiv (κ x) ν).toReal ∂(μ.map Prod.snd) -
        gamma * ∫ ω, Real.log (q (cpfS ω, cpfY ω) (cpfX ω)) ∂(sourceChannelLaw μ κ) := by rfl

/-- Population variational objective for $\mathcal{J}_{\mathrm{CFB}}$. -/
def variationalCFBObjective (μ : Measure ((𝒮 × 𝒯) × 𝒳)) (κ : Kernel 𝒳 𝒴) (ν : Measure 𝒴)
    (q : 𝒮 × 𝒴 → 𝒯 → ℝ) (beta : ℝ) : ℝ :=
  ∫ x, (klDiv (κ x) ν).toReal ∂(μ.map Prod.snd) -
    beta * ∫ ω, Real.log (q (cfbS ω, cfbY ω) (cfbT ω)) ∂(sourceChannelLaw μ κ)

theorem variationalCFBObjective_def (μ : Measure ((𝒮 × 𝒯) × 𝒳)) (κ : Kernel 𝒳 𝒴)
    (ν : Measure 𝒴) (q : 𝒮 × 𝒴 → 𝒯 → ℝ) (beta : ℝ) :
    variationalCFBObjective μ κ ν q beta =
      ∫ x, (klDiv (κ x) ν).toReal ∂(μ.map Prod.snd) -
        beta * ∫ ω, Real.log (q (cfbS ω, cfbY ω) (cfbT ω)) ∂(sourceChannelLaw μ κ) := by rfl

/-- **Eq. (6)** identity form for CPF. -/
theorem cpf_condMutualInfoRV_eq_add_integral_log_div [StandardBorelSpace 𝒳] [Nonempty 𝒳]
    [StandardBorelSpace 𝒴] [Nonempty 𝒴] (μ : Measure (𝒮 × 𝒳)) [IsProbabilityMeasure μ]
    (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] (μ₀ : Measure 𝒳) [SigmaFinite μ₀]
    {q : 𝒮 × 𝒴 → 𝒳 → ℝ} {p₀ : 𝒮 → 𝒳 → ℝ} (hq : Measurable (Function.uncurry q))
    (hp₀ : Measurable (Function.uncurry p₀))
    (hq_prob : ∀ p, IsProbabilityMeasure (μ₀.withDensity fun x ↦ ENNReal.ofReal (q p x)))
    (hp₀_eq : ∀ᵐ s ∂(μ.map Prod.fst),
      condDistrib Prod.snd Prod.fst μ s = μ₀.withDensity fun x ↦ ENNReal.ofReal (p₀ s x))
    (hfin : condMutualInfoRV cpfX cpfY cpfS (sourceChannelLaw μ κ) ≠ ∞)
    (hac : ∀ᵐ p ∂((sourceChannelLaw μ κ).map fun ω ↦ (cpfS ω, cpfY ω)),
      condDistrib cpfX (fun ω ↦ (cpfS ω, cpfY ω)) (sourceChannelLaw μ κ) p ≪
        μ₀.withDensity fun x ↦ ENNReal.ofReal (q p x))
    (hint : Integrable (fun ω ↦ Real.log (q (cpfS ω, cpfY ω) (cpfX ω) /
      p₀ (cpfS ω) (cpfX ω))) (sourceChannelLaw μ κ)) :
    (condMutualInfoRV cpfX cpfY cpfS (sourceChannelLaw μ κ)).toReal =
      (∫⁻ p : 𝒮 × 𝒴,
        klDiv (condDistrib cpfX (fun ω ↦ (cpfS ω, cpfY ω)) (sourceChannelLaw μ κ) p)
          (μ₀.withDensity fun x ↦ ENNReal.ofReal (q p x))
        ∂((sourceChannelLaw μ κ).map fun ω ↦ (cpfS ω, cpfY ω))).toReal +
        ∫ ω, Real.log (q (cpfS ω, cpfY ω) (cpfX ω) / p₀ (cpfS ω) (cpfX ω))
          ∂(sourceChannelLaw μ κ) := by
  have hmapS : (sourceChannelLaw μ κ).map cpfS = μ.map Prod.fst := by
    change (sourceChannelLaw μ κ).map (Prod.fst ∘ Prod.fst) = μ.map Prod.fst
    rw [← Measure.map_map measurable_fst measurable_fst, map_fst_sourceChannelLaw]
  have hp₀_ae : ∀ᵐ s ∂((sourceChannelLaw μ κ).map cpfS),
      condDistrib cpfX cpfS (sourceChannelLaw μ κ) s =
        μ₀.withDensity fun x ↦ ENNReal.ofReal (p₀ s x) := by
    rw [hmapS]
    filter_upwards [condDistrib_cpfX_cpfS_ae_eq μ κ, hp₀_eq] with s h1 h2; exact h1.trans h2
  exact toReal_condMutualInfoRV_eq_add_integral_log_div measurable_cpfX.aemeasurable
    measurable_cpfY.aemeasurable measurable_cpfS.aemeasurable μ₀ hq hp₀ hq_prob hp₀_ae hfin hac hint

/-- **Eq. (6)** variational lower bound for CPF. -/
theorem cpf_integral_log_div_le_toReal_condMutualInfoRV [StandardBorelSpace 𝒳] [Nonempty 𝒳]
    [StandardBorelSpace 𝒴] [Nonempty 𝒴] (μ : Measure (𝒮 × 𝒳)) [IsProbabilityMeasure μ]
    (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] (μ₀ : Measure 𝒳) [SigmaFinite μ₀]
    {q : 𝒮 × 𝒴 → 𝒳 → ℝ} {p₀ : 𝒮 → 𝒳 → ℝ} (hq : Measurable (Function.uncurry q))
    (hp₀ : Measurable (Function.uncurry p₀))
    (hq_prob : ∀ p, IsProbabilityMeasure (μ₀.withDensity fun x ↦ ENNReal.ofReal (q p x)))
    (hp₀_eq : ∀ᵐ s ∂(μ.map Prod.fst),
      condDistrib Prod.snd Prod.fst μ s = μ₀.withDensity fun x ↦ ENNReal.ofReal (p₀ s x))
    (hfin : condMutualInfoRV cpfX cpfY cpfS (sourceChannelLaw μ κ) ≠ ∞)
    (hac : ∀ᵐ p ∂((sourceChannelLaw μ κ).map fun ω ↦ (cpfS ω, cpfY ω)),
      condDistrib cpfX (fun ω ↦ (cpfS ω, cpfY ω)) (sourceChannelLaw μ κ) p ≪
        μ₀.withDensity fun x ↦ ENNReal.ofReal (q p x))
    (hint : Integrable (fun ω ↦ Real.log (q (cpfS ω, cpfY ω) (cpfX ω) /
      p₀ (cpfS ω) (cpfX ω))) (sourceChannelLaw μ κ)) :
    ∫ ω, Real.log (q (cpfS ω, cpfY ω) (cpfX ω) / p₀ (cpfS ω) (cpfX ω)) ∂(sourceChannelLaw μ κ) ≤
      (condMutualInfoRV cpfX cpfY cpfS (sourceChannelLaw μ κ)).toReal := by
  rw [cpf_condMutualInfoRV_eq_add_integral_log_div μ κ μ₀ hq hp₀ hq_prob hp₀_eq hfin hac hint]
  exact le_add_of_nonneg_left ENNReal.toReal_nonneg

/-- **Eq. (7)** identity form for CFB. -/
theorem cfb_condMutualInfoRV_eq_add_integral_log_div [StandardBorelSpace 𝒯] [Nonempty 𝒯]
    [StandardBorelSpace 𝒴] [Nonempty 𝒴] (μ : Measure ((𝒮 × 𝒯) × 𝒳)) [IsProbabilityMeasure μ]
    (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] (μ₀ : Measure 𝒯) [SigmaFinite μ₀]
    {q : 𝒮 × 𝒴 → 𝒯 → ℝ} {p₀ : 𝒮 → 𝒯 → ℝ} (hq : Measurable (Function.uncurry q))
    (hp₀ : Measurable (Function.uncurry p₀))
    (hq_prob : ∀ p, IsProbabilityMeasure (μ₀.withDensity fun t ↦ ENNReal.ofReal (q p t)))
    (hp₀_eq : ∀ᵐ s ∂(μ.map fun p : (𝒮 × 𝒯) × 𝒳 ↦ p.1.1),
      condDistrib (fun p : (𝒮 × 𝒯) × 𝒳 ↦ p.1.2) (fun p ↦ p.1.1) μ s =
        μ₀.withDensity fun t ↦ ENNReal.ofReal (p₀ s t))
    (hfin : condMutualInfoRV cfbT cfbY cfbS (sourceChannelLaw μ κ) ≠ ∞)
    (hac : ∀ᵐ p ∂((sourceChannelLaw μ κ).map fun ω ↦ (cfbS ω, cfbY ω)),
      condDistrib cfbT (fun ω ↦ (cfbS ω, cfbY ω)) (sourceChannelLaw μ κ) p ≪
        μ₀.withDensity fun t ↦ ENNReal.ofReal (q p t))
    (hint : Integrable (fun ω ↦ Real.log (q (cfbS ω, cfbY ω) (cfbT ω) /
      p₀ (cfbS ω) (cfbT ω))) (sourceChannelLaw μ κ)) :
    (condMutualInfoRV cfbT cfbY cfbS (sourceChannelLaw μ κ)).toReal =
      (∫⁻ p : 𝒮 × 𝒴,
        klDiv (condDistrib cfbT (fun ω ↦ (cfbS ω, cfbY ω)) (sourceChannelLaw μ κ) p)
          (μ₀.withDensity fun t ↦ ENNReal.ofReal (q p t))
        ∂((sourceChannelLaw μ κ).map fun ω ↦ (cfbS ω, cfbY ω))).toReal +
        ∫ ω, Real.log (q (cfbS ω, cfbY ω) (cfbT ω) / p₀ (cfbS ω) (cfbT ω))
          ∂(sourceChannelLaw μ κ) := by
  have hmapS : (sourceChannelLaw μ κ).map cfbS = μ.map (fun p : (𝒮 × 𝒯) × 𝒳 ↦ p.1.1) := by
    change (sourceChannelLaw μ κ).map ((fun p : (𝒮 × 𝒯) × 𝒳 ↦ p.1.1) ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_fst.fst measurable_fst, map_fst_sourceChannelLaw]
  have hp₀_ae : ∀ᵐ s ∂((sourceChannelLaw μ κ).map cfbS),
      condDistrib cfbT cfbS (sourceChannelLaw μ κ) s =
        μ₀.withDensity fun t ↦ ENNReal.ofReal (p₀ s t) := by
    rw [hmapS]
    filter_upwards [condDistrib_cfbT_cfbS_ae_eq μ κ, hp₀_eq] with s h1 h2; exact h1.trans h2
  exact toReal_condMutualInfoRV_eq_add_integral_log_div measurable_cfbT.aemeasurable
    measurable_cfbY.aemeasurable measurable_cfbS.aemeasurable μ₀ hq hp₀ hq_prob hp₀_ae hfin hac hint

/-- **Eq. (7)** variational lower bound for CFB. -/
theorem cfb_integral_log_div_le_toReal_condMutualInfoRV [StandardBorelSpace 𝒯] [Nonempty 𝒯]
    [StandardBorelSpace 𝒴] [Nonempty 𝒴] (μ : Measure ((𝒮 × 𝒯) × 𝒳)) [IsProbabilityMeasure μ]
    (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] (μ₀ : Measure 𝒯) [SigmaFinite μ₀]
    {q : 𝒮 × 𝒴 → 𝒯 → ℝ} {p₀ : 𝒮 → 𝒯 → ℝ} (hq : Measurable (Function.uncurry q))
    (hp₀ : Measurable (Function.uncurry p₀))
    (hq_prob : ∀ p, IsProbabilityMeasure (μ₀.withDensity fun t ↦ ENNReal.ofReal (q p t)))
    (hp₀_eq : ∀ᵐ s ∂(μ.map fun p : (𝒮 × 𝒯) × 𝒳 ↦ p.1.1),
      condDistrib (fun p : (𝒮 × 𝒯) × 𝒳 ↦ p.1.2) (fun p ↦ p.1.1) μ s =
        μ₀.withDensity fun t ↦ ENNReal.ofReal (p₀ s t))
    (hfin : condMutualInfoRV cfbT cfbY cfbS (sourceChannelLaw μ κ) ≠ ∞)
    (hac : ∀ᵐ p ∂((sourceChannelLaw μ κ).map fun ω ↦ (cfbS ω, cfbY ω)),
      condDistrib cfbT (fun ω ↦ (cfbS ω, cfbY ω)) (sourceChannelLaw μ κ) p ≪
        μ₀.withDensity fun t ↦ ENNReal.ofReal (q p t))
    (hint : Integrable (fun ω ↦ Real.log (q (cfbS ω, cfbY ω) (cfbT ω) /
      p₀ (cfbS ω) (cfbT ω))) (sourceChannelLaw μ κ)) :
    ∫ ω, Real.log (q (cfbS ω, cfbY ω) (cfbT ω) / p₀ (cfbS ω) (cfbT ω)) ∂(sourceChannelLaw μ κ) ≤
      (condMutualInfoRV cfbT cfbY cfbS (sourceChannelLaw μ κ)).toReal := by
  rw [cfb_condMutualInfoRV_eq_add_integral_log_div μ κ μ₀ hq hp₀ hq_prob hp₀_eq hfin hac hint]
  exact le_add_of_nonneg_left ENNReal.toReal_nonneg

/-- **Variational upper bound on $\mathcal{J}_{\mathrm{CPF}}(\kappa, \gamma)$**
(`main.tex:157-166`). -/
theorem cpfAltChannelLagrangian_le_variational [StandardBorelSpace 𝒮] [Nonempty 𝒮]
    [StandardBorelSpace 𝒳] [Nonempty 𝒳] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    (μ : Measure (𝒮 × 𝒳)) [IsProbabilityMeasure μ] (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ]
    (ν : Measure 𝒴) [IsProbabilityMeasure ν] (μ₀ : Measure 𝒳) [SigmaFinite μ₀]
    {q : 𝒮 × 𝒴 → 𝒳 → ℝ} {p₀ : 𝒮 → 𝒳 → ℝ} (hq : Measurable (Function.uncurry q))
    (hp₀ : Measurable (Function.uncurry p₀))
    (hq_prob : ∀ p, IsProbabilityMeasure (μ₀.withDensity fun x ↦ ENNReal.ofReal (q p x)))
    (hp₀_eq : ∀ᵐ s ∂(μ.map Prod.fst),
      condDistrib Prod.snd Prod.fst μ s = μ₀.withDensity fun x ↦ ENNReal.ofReal (p₀ s x))
    (hkl_fin : ∫⁻ x, klDiv (κ x) ν ∂(μ.map Prod.snd) ≠ ∞)
    (hac : ∀ᵐ p ∂((sourceChannelLaw μ κ).map fun ω ↦ (cpfS ω, cpfY ω)),
      condDistrib cpfX (fun ω ↦ (cpfS ω, cpfY ω)) (sourceChannelLaw μ κ) p ≪
        μ₀.withDensity fun x ↦ ENNReal.ofReal (q p x))
    (hq_int : Integrable (fun ω ↦ Real.log (q (cpfS ω, cpfY ω) (cpfX ω)))
      (sourceChannelLaw μ κ))
    (hp₀_int : Integrable (fun p : 𝒮 × 𝒳 ↦ Real.log (p₀ p.1 p.2)) μ)
    (hq_ne : ∀ᵐ ω ∂(sourceChannelLaw μ κ), q (cpfS ω, cpfY ω) (cpfX ω) ≠ 0)
    (hp₀_ne : ∀ᵐ p ∂μ, p₀ p.1 p.2 ≠ 0) {gamma : ℝ} (hgamma : 0 ≤ gamma) :
    cpfAltChannelLagrangian μ κ gamma ≤
      variationalCPFObjective μ κ ν q gamma + gamma * ∫ p, Real.log (p₀ p.1 p.2) ∂μ := by
  let P := sourceChannelLaw μ κ
  have hmi_fin : mutualInfoRV cpfX cpfY P ≠ ∞ :=
    ne_top_of_le_ne_top hkl_fin (mutualInfoRV_cpfX_cpfY_le_lintegral_klDiv μ κ ν)
  have hcond_fin : condMutualInfoRV cpfX cpfY cpfS P ≠ ∞ :=
    ((mutualInfoRV_ne_top_iff_cpf_of_markov measurable_cpfS.aemeasurable
      measurable_cpfX.aemeasurable measurable_cpfY.aemeasurable
      (condMutualInfoRV_sourceChannelLaw_eq_zero μ κ measurable_id)).mp hmi_fin).2
  have hp₀_P_int : Integrable (fun ω ↦ Real.log (p₀ (cpfS ω) (cpfX ω))) P :=
    integrable_comp_fst_sourceChannelLaw μ κ hp₀.log hp₀_int
  have hp₀_P_ne : ∀ᵐ ω ∂P, p₀ (cpfS ω) (cpfX ω) ≠ 0 := ae_comp_fst_sourceChannelLaw μ κ hp₀_ne
  have hdiv_int := integrable_log_div_of_integrable hq_int hp₀_P_int hq_ne hp₀_P_ne
  have hlo := cpf_integral_log_div_le_toReal_condMutualInfoRV μ κ μ₀ hq hp₀ hq_prob hp₀_eq
    hcond_fin hac hdiv_int
  rw [integral_log_div_eq_sub hq_int hp₀_P_int hq_ne hp₀_P_ne,
    integral_log_p₀_sourceChannelLaw_cpf μ κ hp₀.stronglyMeasurable] at hlo
  have hup := toReal_mutualInfoRV_cpfX_cpfY_le_integral_klDiv μ κ ν hkl_fin
  have hmul := mul_le_mul_of_nonneg_left hlo hgamma
  rw [cpfAltChannelLagrangian_def, cpfAltLagrangian_def, variationalCPFObjective_def]
  linarith

/-- **Variational upper bound on $\mathcal{J}_{\mathrm{CFB}}(\kappa, \beta)$**
(`main.tex:157-166`). -/
theorem cfbAltChannelLagrangian_le_variational [StandardBorelSpace 𝒮] [Nonempty 𝒮]
    [StandardBorelSpace 𝒯] [Nonempty 𝒯] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
    [StandardBorelSpace 𝒴] [Nonempty 𝒴] (μ : Measure ((𝒮 × 𝒯) × 𝒳)) [IsProbabilityMeasure μ]
    (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] (ν : Measure 𝒴) [IsProbabilityMeasure ν]
    (μ₀ : Measure 𝒯) [SigmaFinite μ₀] {q : 𝒮 × 𝒴 → 𝒯 → ℝ} {p₀ : 𝒮 → 𝒯 → ℝ}
    (hq : Measurable (Function.uncurry q)) (hp₀ : Measurable (Function.uncurry p₀))
    (hq_prob : ∀ p, IsProbabilityMeasure (μ₀.withDensity fun t ↦ ENNReal.ofReal (q p t)))
    (hp₀_eq : ∀ᵐ s ∂(μ.map fun p : (𝒮 × 𝒯) × 𝒳 ↦ p.1.1),
      condDistrib (fun p : (𝒮 × 𝒯) × 𝒳 ↦ p.1.2) (fun p ↦ p.1.1) μ s =
        μ₀.withDensity fun t ↦ ENNReal.ofReal (p₀ s t))
    (hkl_fin : ∫⁻ x, klDiv (κ x) ν ∂(μ.map Prod.snd) ≠ ∞)
    (hac : ∀ᵐ p ∂((sourceChannelLaw μ κ).map fun ω ↦ (cfbS ω, cfbY ω)),
      condDistrib cfbT (fun ω ↦ (cfbS ω, cfbY ω)) (sourceChannelLaw μ κ) p ≪
        μ₀.withDensity fun t ↦ ENNReal.ofReal (q p t))
    (hq_int : Integrable (fun ω ↦ Real.log (q (cfbS ω, cfbY ω) (cfbT ω)))
      (sourceChannelLaw μ κ))
    (hp₀_int : Integrable (fun p : (𝒮 × 𝒯) × 𝒳 ↦ Real.log (p₀ p.1.1 p.1.2)) μ)
    (hq_ne : ∀ᵐ ω ∂(sourceChannelLaw μ κ), q (cfbS ω, cfbY ω) (cfbT ω) ≠ 0)
    (hp₀_ne : ∀ᵐ p ∂μ, p₀ p.1.1 p.1.2 ≠ 0) {beta : ℝ} (hbeta : 0 ≤ beta) :
    cfbAltChannelLagrangian μ κ beta ≤
      variationalCFBObjective μ κ ν q beta + beta * ∫ p, Real.log (p₀ p.1.1 p.1.2) ∂μ := by
  let P := sourceChannelLaw μ κ
  have hmi_fin : mutualInfoRV cfbX cfbY P ≠ ∞ :=
    ne_top_of_le_ne_top hkl_fin (mutualInfoRV_cfbX_cfbY_le_lintegral_klDiv μ κ ν)
  have hcond_fin : condMutualInfoRV cfbT cfbY cfbS P ≠ ∞ :=
    ((mutualInfoRV_ne_top_iff_cfb_of_markov measurable_cfbS.aemeasurable
      measurable_cfbT.aemeasurable measurable_cfbX.aemeasurable measurable_cfbY.aemeasurable
      (condMutualInfoRV_sourceChannelLaw_eq_zero μ κ measurable_id)).mp hmi_fin).2.1
  have hp₀_P_int : Integrable (fun ω ↦ Real.log (p₀ (cfbS ω) (cfbT ω))) P :=
    integrable_comp_fst_sourceChannelLaw μ κ
      (hp₀.comp (measurable_fst.fst.prodMk measurable_fst.snd)).log hp₀_int
  have hp₀_P_ne : ∀ᵐ ω ∂P, p₀ (cfbS ω) (cfbT ω) ≠ 0 := ae_comp_fst_sourceChannelLaw μ κ hp₀_ne
  have hdiv_int := integrable_log_div_of_integrable hq_int hp₀_P_int hq_ne hp₀_P_ne
  have hlo := cfb_integral_log_div_le_toReal_condMutualInfoRV μ κ μ₀ hq hp₀ hq_prob hp₀_eq
    hcond_fin hac hdiv_int
  rw [integral_log_div_eq_sub hq_int hp₀_P_int hq_ne hp₀_P_ne,
    integral_log_p₀_sourceChannelLaw_cfb μ κ hp₀.stronglyMeasurable] at hlo
  have hup := toReal_mutualInfoRV_cfbX_cfbY_le_integral_klDiv μ κ ν hkl_fin
  have hmul := mul_le_mul_of_nonneg_left hlo hbeta
  rw [cfbAltChannelLagrangian_def, cfbAltLagrangian_def, variationalCFBObjective_def]
  linarith

end VariationalLowerBound

/-! ### Reparametrization Trick Kernel (`main.tex:166`) -/

section ReparametrizationKernel

variable {𝒳 ℰ 𝒴 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace ℰ] [MeasurableSpace 𝒴]

/-- The **reparametrization trick kernel** (`main.tex:166`): `x ↦ pE.map (f x)`. -/
def reparamKernel (pE : Measure ℰ) [SFinite pE] (f : 𝒳 → ℰ → 𝒴)
    (hf : Measurable (Function.uncurry f)) : Kernel 𝒳 𝒴 where
  toFun x := pE.map (f x)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hmap : (fun x ↦ (pE.map (f x)) s) =
        fun x ↦ ∫⁻ e, s.indicator (1 : 𝒴 → ℝ≥0∞) (f x e) ∂pE := by
      ext x; have hfx : Measurable (f x) := hf.comp (measurable_const.prodMk measurable_id)
      rw [Measure.map_apply hfx hs, ← lintegral_indicator_one (hfx hs)]
      refine lintegral_congr fun e ↦ ?_; by_cases he : f x e ∈ s <;> simp [he]
    have hg : Measurable (Function.uncurry fun x e ↦ s.indicator (1 : 𝒴 → ℝ≥0∞) (f x e)) :=
      (measurable_const.indicator hs).comp hf
    rw [hmap]; exact hg.lintegral_prod_right

@[simp, grind =]
theorem reparamKernel_apply (pE : Measure ℰ) [SFinite pE] (f : 𝒳 → ℰ → 𝒴)
    (hf : Measurable (Function.uncurry f)) (x : 𝒳) : reparamKernel pE f hf x = pE.map (f x) := by
  rfl

/-- `reparamKernel pE f hf` is a finite kernel whenever `pE` is a finite measure. -/
scoped instance isFiniteKernel_reparamKernel (pE : Measure ℰ) [IsFiniteMeasure pE]
    (f : 𝒳 → ℰ → 𝒴) (hf : Measurable (Function.uncurry f)) :
    IsFiniteKernel (reparamKernel pE f hf) := by
  refine ⟨⟨pE Set.univ, measure_lt_top pE _, fun x ↦ ?_⟩⟩
  have hfx : Measurable (f x) := hf.comp (measurable_const.prodMk measurable_id)
  rw [reparamKernel_apply, Measure.map_apply hfx MeasurableSet.univ, Set.preimage_univ]

/-- `reparamKernel pE f hf` is a Markov kernel whenever `pE` is a probability measure. -/
scoped instance isMarkovKernel_reparamKernel (pE : Measure ℰ) [IsProbabilityMeasure pE]
    (f : 𝒳 → ℰ → 𝒴) (hf : Measurable (Function.uncurry f)) :
    IsMarkovKernel (reparamKernel pE f hf) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  have hfx : Measurable (f x) := hf.comp (measurable_const.prodMk measurable_id)
  rw [reparamKernel_apply, Measure.map_apply hfx MeasurableSet.univ, Set.preimage_univ,
    measure_univ]

/-- Lebesgue integral against `reparamKernel pE f hf x` reduces to integration over `pE`. -/
theorem lintegral_reparamKernel (pE : Measure ℰ) [SFinite pE] (f : 𝒳 → ℰ → 𝒴)
    (hf : Measurable (Function.uncurry f)) (x : 𝒳) {g : 𝒴 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, g y ∂(reparamKernel pE f hf x) = ∫⁻ e, g (f x e) ∂pE := by
  have hfx : Measurable (f x) := hf.comp (measurable_const.prodMk measurable_id)
  rw [reparamKernel_apply, lintegral_map hg hfx]

/-- Bochner integral against `reparamKernel pE f hf x` reduces to integration over `pE`. -/
theorem integral_reparamKernel (pE : Measure ℰ) [SFinite pE] (f : 𝒳 → ℰ → 𝒴)
    (hf : Measurable (Function.uncurry f)) (x : 𝒳) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : 𝒴 → F} (hg : AEStronglyMeasurable g (pE.map (f x))) :
    ∫ y, g y ∂(reparamKernel pE f hf x) = ∫ e, g (f x e) ∂pE := by
  have hfx : Measurable (f x) := hf.comp (measurable_const.prodMk measurable_id)
  rw [reparamKernel_apply, integral_map hfx.aemeasurable hg]

section AutomaticMarkovChains

variable {𝒮 𝒯 : Type*} [MeasurableSpace 𝒮] [StandardBorelSpace 𝒮] [Nonempty 𝒮]
  [MeasurableSpace 𝒯] [StandardBorelSpace 𝒯] [Nonempty 𝒯] [StandardBorelSpace 𝒴] [Nonempty 𝒴]

/-- A reparametrized encoder automatically satisfies $S \leftrightarrow X \to Y$. -/
theorem condMutualInfoRV_reparamKernel_cpf_eq_zero (μ : Measure (𝒮 × 𝒳)) [IsFiniteMeasure μ]
    (pE : Measure ℰ) [IsProbabilityMeasure pE] (f : 𝒳 → ℰ → 𝒴)
    (hf : Measurable (Function.uncurry f)) :
    condMutualInfoRV cpfS cpfY cpfX (sourceChannelLaw μ (reparamKernel pE f hf)) = 0 :=
  condMutualInfoRV_sourceChannelLaw_eq_zero μ (reparamKernel pE f hf) measurable_id

/-- A reparametrized encoder automatically satisfies $(S, T) \leftrightarrow X \to Y$. -/
theorem condMutualInfoRV_reparamKernel_cfb_eq_zero (μ : Measure ((𝒮 × 𝒯) × 𝒳)) [IsFiniteMeasure μ]
    (pE : Measure ℰ) [IsProbabilityMeasure pE] (f : 𝒳 → ℰ → 𝒴)
    (hf : Measurable (Function.uncurry f)) :
    condMutualInfoRV cfbST cfbY cfbX (sourceChannelLaw μ (reparamKernel pE f hf)) = 0 :=
  condMutualInfoRV_sourceChannelLaw_eq_zero μ (reparamKernel pE f hf) measurable_id

/-- A reparametrized encoder automatically satisfies the pairwise CFB Markov chains. -/
theorem condMutualInfoRV_reparamKernel_cfb_pairwise_eq_zero (μ : Measure ((𝒮 × 𝒯) × 𝒳))
    [IsFiniteMeasure μ] (pE : Measure ℰ) [IsProbabilityMeasure pE] (f : 𝒳 → ℰ → 𝒴)
    (hf : Measurable (Function.uncurry f)) :
    condMutualInfoRV cfbS cfbY cfbX (sourceChannelLaw μ (reparamKernel pE f hf)) = 0 ∧
      condMutualInfoRV cfbT cfbY cfbX (sourceChannelLaw μ (reparamKernel pE f hf)) = 0 :=
  ⟨condMutualInfoRV_sourceChannelLaw_eq_zero μ (reparamKernel pE f hf) measurable_fst,
    condMutualInfoRV_sourceChannelLaw_eq_zero μ (reparamKernel pE f hf) measurable_snd⟩

end AutomaticMarkovChains

end ReparametrizationKernel

/-! ### Empirical Cost Functions Eqs. (8)–(9) (Section II-C) -/

section EmpiricalCosts

section Definitions

variable {N : ℕ} {𝒮 𝒯 𝒳 ℰ 𝒴 : Type*} [MeasurableSpace ℰ] [MeasurableSpace 𝒴]

/-- Kernel form of the empirical **CPF cost function** (`main.tex:172-174`). -/
def empiricalKernelCPFCost [MeasurableSpace 𝒳] (D : Fin N → 𝒮 × 𝒳) (κ : Kernel 𝒳 𝒴)
    (ν : Measure 𝒴) (q : 𝒮 × 𝒴 → 𝒳 → ℝ) (gamma : ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N,
    ((klDiv (κ (D i).2) ν).toReal - gamma * ∫ y, Real.log (q ((D i).1, y) (D i).2) ∂(κ (D i).2))

theorem empiricalKernelCPFCost_def [MeasurableSpace 𝒳] (D : Fin N → 𝒮 × 𝒳) (κ : Kernel 𝒳 𝒴)
    (ν : Measure 𝒴) (q : 𝒮 × 𝒴 → 𝒳 → ℝ) (gamma : ℝ) :
    empiricalKernelCPFCost D κ ν q gamma = (N : ℝ)⁻¹ * ∑ i : Fin N,
      ((klDiv (κ (D i).2) ν).toReal -
        gamma * ∫ y, Real.log (q ((D i).1, y) (D i).2) ∂(κ (D i).2)) := by rfl

/-- **Empirical CPF cost function** $\tilde{\mathcal{J}}_{\mathrm{CPF}}(\theta, \phi, \gamma)$
(Section II-C, Eq. (8), `main.tex:172–174`). -/
def empiricalCPFCost (D : Fin N → 𝒮 × 𝒳) (pE : Measure ℰ) (f : 𝒳 → ℰ → 𝒴) (ν : Measure 𝒴)
    (q : 𝒮 × 𝒴 → 𝒳 → ℝ) (gamma : ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N,
    ((klDiv (pE.map (f (D i).2)) ν).toReal -
      gamma * ∫ e, Real.log (q ((D i).1, f (D i).2 e) (D i).2) ∂pE)

theorem empiricalCPFCost_def (D : Fin N → 𝒮 × 𝒳) (pE : Measure ℰ) (f : 𝒳 → ℰ → 𝒴)
    (ν : Measure 𝒴) (q : 𝒮 × 𝒴 → 𝒳 → ℝ) (gamma : ℝ) :
    empiricalCPFCost D pE f ν q gamma = (N : ℝ)⁻¹ * ∑ i : Fin N,
      ((klDiv (pE.map (f (D i).2)) ν).toReal -
        gamma * ∫ e, Real.log (q ((D i).1, f (D i).2 e) (D i).2) ∂pE) := by rfl

/-- Kernel form of the empirical **CFB cost function** (`main.tex:177-179`). -/
def empiricalKernelCFBCost [MeasurableSpace 𝒳] (D : Fin N → (𝒮 × 𝒯) × 𝒳) (κ : Kernel 𝒳 𝒴)
    (ν : Measure 𝒴) (q : 𝒮 × 𝒴 → 𝒯 → ℝ) (beta : ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N,
    ((klDiv (κ (D i).2) ν).toReal -
      beta * ∫ y, Real.log (q ((D i).1.1, y) (D i).1.2) ∂(κ (D i).2))

theorem empiricalKernelCFBCost_def [MeasurableSpace 𝒳] (D : Fin N → (𝒮 × 𝒯) × 𝒳)
    (κ : Kernel 𝒳 𝒴) (ν : Measure 𝒴) (q : 𝒮 × 𝒴 → 𝒯 → ℝ) (beta : ℝ) :
    empiricalKernelCFBCost D κ ν q beta = (N : ℝ)⁻¹ * ∑ i : Fin N,
      ((klDiv (κ (D i).2) ν).toReal -
        beta * ∫ y, Real.log (q ((D i).1.1, y) (D i).1.2) ∂(κ (D i).2)) := by rfl

/-- **Empirical CFB cost function** $\tilde{\mathcal{J}}_{\mathrm{CFB}}(\theta, \phi, \beta)$
(Section II-C, Eq. (9), `main.tex:177–179`). -/
def empiricalCFBCost (D : Fin N → (𝒮 × 𝒯) × 𝒳) (pE : Measure ℰ) (f : 𝒳 → ℰ → 𝒴)
    (ν : Measure 𝒴) (q : 𝒮 × 𝒴 → 𝒯 → ℝ) (beta : ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N,
    ((klDiv (pE.map (f (D i).2)) ν).toReal -
      beta * ∫ e, Real.log (q ((D i).1.1, f (D i).2 e) (D i).1.2) ∂pE)

theorem empiricalCFBCost_def (D : Fin N → (𝒮 × 𝒯) × 𝒳) (pE : Measure ℰ) (f : 𝒳 → ℰ → 𝒴)
    (ν : Measure 𝒴) (q : 𝒮 × 𝒴 → 𝒯 → ℝ) (beta : ℝ) :
    empiricalCFBCost D pE f ν q beta = (N : ℝ)⁻¹ * ∑ i : Fin N,
      ((klDiv (pE.map (f (D i).2)) ν).toReal -
        beta * ∫ e, Real.log (q ((D i).1.1, f (D i).2 e) (D i).1.2) ∂pE) := by rfl

end Definitions

section EmpiricalEquivalence

variable {N : ℕ} {𝒮 𝒯 𝒳 ℰ 𝒴 : Type*} [MeasurableSpace 𝒮] [MeasurableSpace 𝒯]
  [MeasurableSpace 𝒳] [MeasurableSpace ℰ] [MeasurableSpace 𝒴]

/-- The reparametrized empirical CPF cost agrees with `empiricalKernelCPFCost`. -/
theorem empiricalCPFCost_eq_empiricalKernelCPFCost (D : Fin N → 𝒮 × 𝒳) (pE : Measure ℰ)
    [SFinite pE] (f : 𝒳 → ℰ → 𝒴) (hf : Measurable (Function.uncurry f)) (ν : Measure 𝒴)
    {q : 𝒮 × 𝒴 → 𝒳 → ℝ} (hq : Measurable (Function.uncurry q)) (gamma : ℝ) :
    empiricalCPFCost D pE f ν q gamma =
      empiricalKernelCPFCost D (reparamKernel pE f hf) ν q gamma := by
  rw [empiricalCPFCost_def, empiricalKernelCPFCost_def]
  refine congrArg ((N : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  have hsm : StronglyMeasurable fun y : 𝒴 ↦ Real.log (q ((D i).1, y) (D i).2) :=
    (hq.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)).log
      |>.stronglyMeasurable
  rw [← integral_reparamKernel pE f hf (D i).2 hsm.aestronglyMeasurable, reparamKernel_apply]

/-- The reparametrized empirical CFB cost agrees with `empiricalKernelCFBCost`. -/
theorem empiricalCFBCost_eq_empiricalKernelCFBCost (D : Fin N → (𝒮 × 𝒯) × 𝒳) (pE : Measure ℰ)
    [SFinite pE] (f : 𝒳 → ℰ → 𝒴) (hf : Measurable (Function.uncurry f)) (ν : Measure 𝒴)
    {q : 𝒮 × 𝒴 → 𝒯 → ℝ} (hq : Measurable (Function.uncurry q)) (beta : ℝ) :
    empiricalCFBCost D pE f ν q beta =
      empiricalKernelCFBCost D (reparamKernel pE f hf) ν q beta := by
  rw [empiricalCFBCost_def, empiricalKernelCFBCost_def]
  refine congrArg ((N : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  have hsm : StronglyMeasurable fun y : 𝒴 ↦ Real.log (q ((D i).1.1, y) (D i).1.2) :=
    (hq.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)).log
      |>.stronglyMeasurable
  rw [← integral_reparamKernel pE f hf (D i).2 hsm.aestronglyMeasurable, reparamKernel_apply]

private lemma integral_klDiv_empirical_snd [NeZero N]
    [MeasurableSpace.CountableOrCountablyGenerated 𝒳 𝒴] {α : Type*} [MeasurableSpace α]
    (D : Fin N → α × 𝒳) (κ : Kernel 𝒳 𝒴) [IsFiniteKernel κ] (ν : Measure 𝒴)
    [IsFiniteMeasure ν] :
    ∫ x, (klDiv (κ x) ν).toReal ∂((empiricalMeasureOfFintype D : Measure (α × 𝒳)).map Prod.snd) =
      (N : ℝ)⁻¹ * ∑ i : Fin N, (klDiv (κ (D i).2) ν).toReal := by
  have hmap_snd : (empiricalMeasureOfFintype D : Measure (α × 𝒳)).map Prod.snd =
      (empiricalMeasureOfFintype (fun i ↦ (D i).2) : Measure 𝒳) := by
    change ((empiricalMeasureOfFintype D).map Prod.snd : Measure 𝒳) = _
    rw [map_empiricalMeasureOfFintype measurable_snd]; rfl
  have hkl_sm : StronglyMeasurable fun x ↦ (klDiv (κ x) ν).toReal :=
    (Kernel.measurable_klDiv κ (Kernel.const 𝒳 ν)).ennreal_toReal.stronglyMeasurable
  rw [hmap_snd, integral_empiricalMeasureOfFintype hkl_sm, Fintype.card_fin, smul_eq_mul]

private lemma integral_sourceChannelLaw_empirical [NeZero N] {α : Type*} [MeasurableSpace α]
    (D : Fin N → α × 𝒳) (κ : Kernel 𝒳 𝒴) [IsFiniteKernel κ] {g : (α × 𝒳) × 𝒴 → ℝ}
    (hg : StronglyMeasurable g)
    (hint : Integrable g (sourceChannelLaw (empiricalMeasureOfFintype D : Measure (α × 𝒳)) κ)) :
    ∫ ω, g ω ∂(sourceChannelLaw (empiricalMeasureOfFintype D : Measure (α × 𝒳)) κ) =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ∫ y, g (D i, y) ∂(κ (D i).2) := by
  have hg' : StronglyMeasurable (Function.uncurry fun (p : α × 𝒳) (y : 𝒴) ↦ g (p, y)) := hg
  have hsm : StronglyMeasurable fun p : α × 𝒳 ↦ ∫ y, g (p, y) ∂(κ p.2) := by
    simpa only [Kernel.comap_apply] using
      hg'.integral_kernel_prod_right (κ := κ.comap Prod.snd measurable_snd)
  rw [sourceChannelLaw_def, Measure.integral_compProd hint]
  simp_rw [Kernel.comap_apply]
  rw [integral_empiricalMeasureOfFintype hsm, Fintype.card_fin, smul_eq_mul]

variable [NeZero N] [MeasurableSpace.CountableOrCountablyGenerated 𝒳 𝒴]

/-- `empiricalKernelCPFCost` equals `variationalCPFObjective` at `empiricalMeasureOfFintype D`.
-/
theorem empiricalKernelCPFCost_eq_variationalCPFObjective (D : Fin N → 𝒮 × 𝒳) (κ : Kernel 𝒳 𝒴)
    [IsFiniteKernel κ] (ν : Measure 𝒴) [IsFiniteMeasure ν] {q : 𝒮 × 𝒴 → 𝒳 → ℝ}
    (hq : Measurable (Function.uncurry q))
    (hint : Integrable (fun ω ↦ Real.log (q (cpfS ω, cpfY ω) (cpfX ω)))
      (sourceChannelLaw (empiricalMeasureOfFintype D : Measure (𝒮 × 𝒳)) κ)) (gamma : ℝ) :
    empiricalKernelCPFCost D κ ν q gamma =
      variationalCPFObjective (empiricalMeasureOfFintype D : Measure (𝒮 × 𝒳)) κ ν q gamma := by
  have hdec_sm : StronglyMeasurable fun ω : (𝒮 × 𝒳) × 𝒴 ↦
      Real.log (q (cpfS ω, cpfY ω) (cpfX ω)) :=
    (hq.comp ((measurable_cpfS.prodMk measurable_cpfY).prodMk measurable_cpfX)).log
      |>.stronglyMeasurable
  have hkl := integral_klDiv_empirical_snd D κ ν
  have hdec : ∫ ω, Real.log (q (cpfS ω, cpfY ω) (cpfX ω))
        ∂(sourceChannelLaw (empiricalMeasureOfFintype D : Measure (𝒮 × 𝒳)) κ) =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ∫ y, Real.log (q ((D i).1, y) (D i).2) ∂(κ (D i).2) := by
    simpa only [cpfS_apply, cpfY_apply, cpfX_apply] using
      integral_sourceChannelLaw_empirical D κ hdec_sm hint
  rw [empiricalKernelCPFCost_def, variationalCPFObjective_def, hkl, hdec, Finset.sum_sub_distrib,
    ← Finset.mul_sum, mul_sub]
  ring

/-- `empiricalCPFCost` agrees with `variationalCPFObjective` at `empiricalMeasureOfFintype D`. -/
theorem empiricalCPFCost_eq_variationalCPFObjective (D : Fin N → 𝒮 × 𝒳) (pE : Measure ℰ)
    [IsFiniteMeasure pE] (f : 𝒳 → ℰ → 𝒴) (hf : Measurable (Function.uncurry f))
    (ν : Measure 𝒴) [IsFiniteMeasure ν] {q : 𝒮 × 𝒴 → 𝒳 → ℝ}
    (hq : Measurable (Function.uncurry q))
    (hint : Integrable (fun ω ↦ Real.log (q (cpfS ω, cpfY ω) (cpfX ω)))
      (sourceChannelLaw (empiricalMeasureOfFintype D : Measure (𝒮 × 𝒳))
        (reparamKernel pE f hf))) (gamma : ℝ) :
    empiricalCPFCost D pE f ν q gamma =
      variationalCPFObjective (empiricalMeasureOfFintype D : Measure (𝒮 × 𝒳))
        (reparamKernel pE f hf) ν q gamma := by
  rw [empiricalCPFCost_eq_empiricalKernelCPFCost D pE f hf ν hq gamma]
  exact empiricalKernelCPFCost_eq_variationalCPFObjective D (reparamKernel pE f hf) ν hq hint
    gamma

/-- `empiricalKernelCFBCost` equals `variationalCFBObjective` at `empiricalMeasureOfFintype D`.
-/
theorem empiricalKernelCFBCost_eq_variationalCFBObjective (D : Fin N → (𝒮 × 𝒯) × 𝒳)
    (κ : Kernel 𝒳 𝒴) [IsFiniteKernel κ] (ν : Measure 𝒴) [IsFiniteMeasure ν]
    {q : 𝒮 × 𝒴 → 𝒯 → ℝ} (hq : Measurable (Function.uncurry q))
    (hint : Integrable (fun ω ↦ Real.log (q (cfbS ω, cfbY ω) (cfbT ω)))
      (sourceChannelLaw (empiricalMeasureOfFintype D : Measure ((𝒮 × 𝒯) × 𝒳)) κ)) (beta : ℝ) :
    empiricalKernelCFBCost D κ ν q beta =
      variationalCFBObjective (empiricalMeasureOfFintype D : Measure ((𝒮 × 𝒯) × 𝒳)) κ ν q
        beta := by
  have hdec_sm : StronglyMeasurable fun ω : ((𝒮 × 𝒯) × 𝒳) × 𝒴 ↦
      Real.log (q (cfbS ω, cfbY ω) (cfbT ω)) :=
    (hq.comp ((measurable_cfbS.prodMk measurable_cfbY).prodMk measurable_cfbT)).log
      |>.stronglyMeasurable
  have hkl := integral_klDiv_empirical_snd D κ ν
  have hdec : ∫ ω, Real.log (q (cfbS ω, cfbY ω) (cfbT ω))
        ∂(sourceChannelLaw (empiricalMeasureOfFintype D : Measure ((𝒮 × 𝒯) × 𝒳)) κ) =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ∫ y, Real.log (q ((D i).1.1, y) (D i).1.2) ∂(κ (D i).2) := by
    simpa only [cfbS_apply, cfbY_apply, cfbT_apply] using
      integral_sourceChannelLaw_empirical D κ hdec_sm hint
  rw [empiricalKernelCFBCost_def, variationalCFBObjective_def, hkl, hdec, Finset.sum_sub_distrib,
    ← Finset.mul_sum, mul_sub]
  ring

/-- `empiricalCFBCost` agrees with `variationalCFBObjective` at `empiricalMeasureOfFintype D`. -/
theorem empiricalCFBCost_eq_variationalCFBObjective (D : Fin N → (𝒮 × 𝒯) × 𝒳) (pE : Measure ℰ)
    [IsFiniteMeasure pE] (f : 𝒳 → ℰ → 𝒴) (hf : Measurable (Function.uncurry f))
    (ν : Measure 𝒴) [IsFiniteMeasure ν] {q : 𝒮 × 𝒴 → 𝒯 → ℝ}
    (hq : Measurable (Function.uncurry q))
    (hint : Integrable (fun ω ↦ Real.log (q (cfbS ω, cfbY ω) (cfbT ω)))
      (sourceChannelLaw (empiricalMeasureOfFintype D : Measure ((𝒮 × 𝒯) × 𝒳))
        (reparamKernel pE f hf))) (beta : ℝ) :
    empiricalCFBCost D pE f ν q beta =
      variationalCFBObjective (empiricalMeasureOfFintype D : Measure ((𝒮 × 𝒯) × 𝒳))
        (reparamKernel pE f hf) ν q beta := by
  rw [empiricalCFBCost_eq_empiricalKernelCFBCost D pE f hf ν hq beta]
  exact empiricalKernelCFBCost_eq_variationalCFBObjective D (reparamKernel pE f hf) ν hq hint
    beta

end EmpiricalEquivalence

section EmpiricalLagrangianBounds

variable {N : ℕ} [NeZero N] {𝒮 𝒯 𝒳 ℰ 𝒴 : Type*}
  [MeasurableSpace 𝒮] [StandardBorelSpace 𝒮] [Nonempty 𝒮]
  [MeasurableSpace 𝒯] [StandardBorelSpace 𝒯] [Nonempty 𝒯]
  [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
  [MeasurableSpace ℰ] [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]

/-- **Empirical CPF Lagrangian upper bound** (Section II-C, Eq. (8)). -/
theorem cpfAltChannelLagrangian_empirical_le (D : Fin N → 𝒮 × 𝒳) (pE : Measure ℰ)
    [IsProbabilityMeasure pE] (f : 𝒳 → ℰ → 𝒴) (hf : Measurable (Function.uncurry f))
    (ν : Measure 𝒴) [IsProbabilityMeasure ν] (μ₀ : Measure 𝒳) [SigmaFinite μ₀]
    {q : 𝒮 × 𝒴 → 𝒳 → ℝ} {p₀ : 𝒮 → 𝒳 → ℝ} (hq : Measurable (Function.uncurry q))
    (hp₀ : Measurable (Function.uncurry p₀))
    (hq_prob : ∀ p, IsProbabilityMeasure (μ₀.withDensity fun x ↦ ENNReal.ofReal (q p x)))
    (hp₀_eq : ∀ᵐ s ∂((empiricalMeasureOfFintype D : Measure (𝒮 × 𝒳)).map Prod.fst),
      condDistrib Prod.snd Prod.fst (empiricalMeasureOfFintype D : Measure (𝒮 × 𝒳)) s =
        μ₀.withDensity fun x ↦ ENNReal.ofReal (p₀ s x))
    (hkl_fin : ∫⁻ x, klDiv (reparamKernel pE f hf x) ν
      ∂((empiricalMeasureOfFintype D : Measure (𝒮 × 𝒳)).map Prod.snd) ≠ ∞)
    (hac : ∀ᵐ p ∂((sourceChannelLaw (empiricalMeasureOfFintype D : Measure (𝒮 × 𝒳))
        (reparamKernel pE f hf)).map fun ω ↦ (cpfS ω, cpfY ω)),
      condDistrib cpfX (fun ω ↦ (cpfS ω, cpfY ω))
        (sourceChannelLaw (empiricalMeasureOfFintype D : Measure (𝒮 × 𝒳))
          (reparamKernel pE f hf)) p ≪ μ₀.withDensity fun x ↦ ENNReal.ofReal (q p x))
    (hq_int : Integrable (fun ω ↦ Real.log (q (cpfS ω, cpfY ω) (cpfX ω)))
      (sourceChannelLaw (empiricalMeasureOfFintype D : Measure (𝒮 × 𝒳)) (reparamKernel pE f hf)))
    (hp₀_int : Integrable (fun p : 𝒮 × 𝒳 ↦ Real.log (p₀ p.1 p.2))
      (empiricalMeasureOfFintype D : Measure (𝒮 × 𝒳)))
    (hq_ne : ∀ᵐ ω ∂(sourceChannelLaw (empiricalMeasureOfFintype D : Measure (𝒮 × 𝒳))
        (reparamKernel pE f hf)), q (cpfS ω, cpfY ω) (cpfX ω) ≠ 0)
    (hp₀_ne : ∀ᵐ p ∂(empiricalMeasureOfFintype D : Measure (𝒮 × 𝒳)), p₀ p.1 p.2 ≠ 0)
    {gamma : ℝ} (hgamma : 0 ≤ gamma) :
    cpfAltChannelLagrangian (empiricalMeasureOfFintype D : Measure (𝒮 × 𝒳))
        (reparamKernel pE f hf) gamma ≤ empiricalCPFCost D pE f ν q gamma +
        gamma * ∫ p, Real.log (p₀ p.1 p.2) ∂(empiricalMeasureOfFintype D : Measure (𝒮 × 𝒳)) := by
  rw [empiricalCPFCost_eq_variationalCPFObjective D pE f hf ν hq hq_int gamma]
  exact cpfAltChannelLagrangian_le_variational _ (reparamKernel pE f hf) ν μ₀ hq hp₀ hq_prob
    hp₀_eq hkl_fin hac hq_int hp₀_int hq_ne hp₀_ne hgamma

/-- **Empirical CFB Lagrangian upper bound** (Section II-C, Eq. (9)). -/
theorem cfbAltChannelLagrangian_empirical_le (D : Fin N → (𝒮 × 𝒯) × 𝒳) (pE : Measure ℰ)
    [IsProbabilityMeasure pE] (f : 𝒳 → ℰ → 𝒴) (hf : Measurable (Function.uncurry f))
    (ν : Measure 𝒴) [IsProbabilityMeasure ν] (μ₀ : Measure 𝒯) [SigmaFinite μ₀]
    {q : 𝒮 × 𝒴 → 𝒯 → ℝ} {p₀ : 𝒮 → 𝒯 → ℝ} (hq : Measurable (Function.uncurry q))
    (hp₀ : Measurable (Function.uncurry p₀))
    (hq_prob : ∀ p, IsProbabilityMeasure (μ₀.withDensity fun t ↦ ENNReal.ofReal (q p t)))
    (hp₀_eq : ∀ᵐ s ∂((empiricalMeasureOfFintype D : Measure ((𝒮 × 𝒯) × 𝒳)).map
        fun p : (𝒮 × 𝒯) × 𝒳 ↦ p.1.1),
      condDistrib (fun p : (𝒮 × 𝒯) × 𝒳 ↦ p.1.2) (fun p ↦ p.1.1)
        (empiricalMeasureOfFintype D : Measure ((𝒮 × 𝒯) × 𝒳)) s =
        μ₀.withDensity fun t ↦ ENNReal.ofReal (p₀ s t))
    (hkl_fin : ∫⁻ x, klDiv (reparamKernel pE f hf x) ν
      ∂((empiricalMeasureOfFintype D : Measure ((𝒮 × 𝒯) × 𝒳)).map Prod.snd) ≠ ∞)
    (hac : ∀ᵐ p ∂((sourceChannelLaw (empiricalMeasureOfFintype D : Measure ((𝒮 × 𝒯) × 𝒳))
        (reparamKernel pE f hf)).map fun ω ↦ (cfbS ω, cfbY ω)),
      condDistrib cfbT (fun ω ↦ (cfbS ω, cfbY ω))
        (sourceChannelLaw (empiricalMeasureOfFintype D : Measure ((𝒮 × 𝒯) × 𝒳))
          (reparamKernel pE f hf)) p ≪ μ₀.withDensity fun t ↦ ENNReal.ofReal (q p t))
    (hq_int : Integrable (fun ω ↦ Real.log (q (cfbS ω, cfbY ω) (cfbT ω)))
      (sourceChannelLaw (empiricalMeasureOfFintype D : Measure ((𝒮 × 𝒯) × 𝒳))
        (reparamKernel pE f hf)))
    (hp₀_int : Integrable (fun p : (𝒮 × 𝒯) × 𝒳 ↦ Real.log (p₀ p.1.1 p.1.2))
      (empiricalMeasureOfFintype D : Measure ((𝒮 × 𝒯) × 𝒳)))
    (hq_ne : ∀ᵐ ω ∂(sourceChannelLaw (empiricalMeasureOfFintype D : Measure ((𝒮 × 𝒯) × 𝒳))
        (reparamKernel pE f hf)), q (cfbS ω, cfbY ω) (cfbT ω) ≠ 0)
    (hp₀_ne : ∀ᵐ p ∂(empiricalMeasureOfFintype D : Measure ((𝒮 × 𝒯) × 𝒳)), p₀ p.1.1 p.1.2 ≠ 0)
    {beta : ℝ} (hbeta : 0 ≤ beta) :
    cfbAltChannelLagrangian (empiricalMeasureOfFintype D : Measure ((𝒮 × 𝒯) × 𝒳))
        (reparamKernel pE f hf) beta ≤ empiricalCFBCost D pE f ν q beta +
        beta * ∫ p, Real.log (p₀ p.1.1 p.1.2)
          ∂(empiricalMeasureOfFintype D : Measure ((𝒮 × 𝒯) × 𝒳)) := by
  rw [empiricalCFBCost_eq_variationalCFBObjective D pE f hf ν hq hq_int beta]
  exact cfbAltChannelLagrangian_le_variational _ (reparamKernel pE f hf) ν μ₀ hq hp₀ hq_prob
    hp₀_eq hkl_fin hac hq_int hp₀_int hq_ne hp₀_ne hbeta

end EmpiricalLagrangianBounds

end EmpiricalCosts

/-! ### Isotropic Gaussian Encoder KL and Reparametrization (`main.tex:197-199, 576-582`) -/

section GaussianEncoder

/-- **Closed-form KL divergence for an isotropic product Gaussian encoder** against
$\mathcal{N}(0, I_d)$ (`main.tex:197-199, 576-582`) for $\sigma \ne 0$. -/
theorem toReal_klDiv_pi_gaussianReal_isotropic {d : ℕ} (μEnc : Fin d → ℝ) {σ : ℝ}
    (hσ : σ ≠ 0) :
    (klDiv (Measure.pi fun j : Fin d ↦ gaussianReal (μEnc j) (NNReal.mk (σ ^ 2) (sq_nonneg σ)))
        (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)).toReal =
      2⁻¹ * (∑ j : Fin d, μEnc j ^ 2 + (d : ℝ) * (σ ^ 2 - 1 - 2 * Real.log |σ|)) := by
  have hv : NNReal.mk (σ ^ 2) (sq_nonneg σ) ≠ 0 := fun h ↦
    hσ (sq_eq_zero_iff.mp (congrArg NNReal.toReal h))
  change (klDiv (Measure.pi fun j : Fin d ↦ gaussianReal (μEnc j) (NNReal.mk (σ ^ 2) _))
      (Measure.pi fun j : Fin d ↦ gaussianReal ((0 : Fin d → ℝ) j) 1)).toReal = _
  rw [toReal_klDiv_pi_gaussianReal μEnc (0 : Fin d → ℝ) (fun _ ↦ hv) (fun _ ↦ one_ne_zero)]
  have hlog : Real.log ((1 : ℝ) / σ ^ 2) = -(2 * Real.log |σ|) := by
    rw [one_div, Real.log_inv, Real.log_pow, Nat.cast_ofNat, Real.log_abs]
  have hterm : ∀ j : Fin d,
      Real.log (((1 : ℝ≥0) : ℝ) / (NNReal.mk (σ ^ 2) (sq_nonneg σ) : ℝ)) +
          ((NNReal.mk (σ ^ 2) (sq_nonneg σ) : ℝ) + (μEnc j - (0 : Fin d → ℝ) j) ^ 2) /
            ((1 : ℝ≥0) : ℝ) - 1 = μEnc j ^ 2 + (σ ^ 2 - 1 - 2 * Real.log |σ|) := fun j ↦ by
    change Real.log ((1 : ℝ) / σ ^ 2) + (σ ^ 2 + (μEnc j - 0) ^ 2) / 1 - 1 = _
    rw [hlog]; ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

/-- Positive-$\sigma$ specialization of `toReal_klDiv_pi_gaussianReal_isotropic`. -/
theorem toReal_klDiv_pi_gaussianReal_isotropic_of_pos {d : ℕ} (μEnc : Fin d → ℝ) {σ : ℝ}
    (hσ : 0 < σ) :
    (klDiv (Measure.pi fun j : Fin d ↦ gaussianReal (μEnc j) (NNReal.mk (σ ^ 2) (sq_nonneg σ)))
        (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)).toReal =
      2⁻¹ * (∑ j : Fin d, μEnc j ^ 2 + (d : ℝ) * (σ ^ 2 - 1 - 2 * Real.log σ)) := by
  rw [toReal_klDiv_pi_gaussianReal_isotropic μEnc hσ.ne', abs_of_pos hσ]

/-- **Closed-form KL divergence for a multivariate isotropic Gaussian encoder**
$\mathcal{N}(\mu, \sigma^2 I_d)$ against $\mathcal{N}(0, I_d)$ (`main.tex:197-199, 576-582`). -/
theorem toReal_klDiv_multivariateGaussian_isotropic {d : ℕ} (μVec : EuclideanSpace ℝ (Fin d))
    {σ : ℝ} (hσ : σ ≠ 0) :
    (klDiv (multivariateGaussian μVec ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)))
        (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ))).toReal =
      2⁻¹ * (∑ j : Fin d, μVec j ^ 2 + (d : ℝ) * (σ ^ 2 - 1 - 2 * Real.log |σ|)) := by
  have hS₁ : ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (sq_pos_of_ne_zero hσ)
  rw [toReal_klDiv_multivariateGaussian μVec 0 hS₁ Matrix.PosDef.one, Fintype.card_fin]
  have hdet₁ : ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).det = (σ ^ 2) ^ d := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  have hlog : Real.log ((1 : Matrix (Fin d) (Fin d) ℝ).det /
      ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).det) = -(2 * (d : ℝ) * Real.log |σ|) := by
    rw [hdet₁, Matrix.det_one, one_div, Real.log_inv, Real.log_pow, Real.log_pow, Nat.cast_ofNat,
      Real.log_abs]; ring
  have htr : ((1 : Matrix (Fin d) (Fin d) ℝ)⁻¹ *
      ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))).trace = σ ^ 2 * d := by
    rw [inv_one, one_mul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  have hinner : ⟪(0 : EuclideanSpace ℝ (Fin d)) - μVec,
      (1 : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin (0 - μVec)⟫ = ∑ j : Fin d, μVec j ^ 2 := by
    have hone : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (0 - μVec) = 0 - μVec := by simp
    rw [inv_one, hone, zero_sub, inner_neg_left, inner_neg_right, neg_neg, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [sq]
  rw [hlog, htr, hinner]; ring

/-- Positive-$\sigma$ specialization of `toReal_klDiv_multivariateGaussian_isotropic`. -/
theorem toReal_klDiv_multivariateGaussian_isotropic_of_pos {d : ℕ}
    (μVec : EuclideanSpace ℝ (Fin d)) {σ : ℝ} (hσ : 0 < σ) :
    (klDiv (multivariateGaussian μVec ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)))
        (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ))).toReal =
      2⁻¹ * (∑ j : Fin d, μVec j ^ 2 + (d : ℝ) * (σ ^ 2 - 1 - 2 * Real.log σ)) := by
  rw [toReal_klDiv_multivariateGaussian_isotropic μVec hσ.ne', abs_of_pos hσ]

/-- **Product Gaussian reparametrization law** (`main.tex:197, 576`). -/
theorem pi_gaussianReal_reparam {d : ℕ} (μEnc : Fin d → ℝ) (σ : ℝ) :
    (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).map (fun ε j ↦ μEnc j + σ * ε j) =
      Measure.pi fun j : Fin d ↦ gaussianReal (μEnc j) (NNReal.mk (σ ^ 2) (sq_nonneg σ)) := by
  have hprob : ∀ j : Fin d, SigmaFinite ((gaussianReal 0 1).map fun x ↦ μEnc j + σ * x) :=
    fun j ↦ by
      have : IsProbabilityMeasure ((gaussianReal 0 1).map fun x ↦ μEnc j + σ * x) :=
        (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
      infer_instance
  rw [Measure.pi_map_pi (f := fun j x ↦ μEnc j + σ * x) fun j ↦ (by fun_prop)]
  congr 1; ext j; rw [gaussianReal_map_const_add_const_mul]; simp

/-- **Multivariate Gaussian reparametrization law** (`main.tex:197, 576`). -/
theorem multivariateGaussian_isotropic_reparam {d : ℕ} (μVec : EuclideanSpace ℝ (Fin d))
    (σ : ℝ) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) 1).map (fun ε ↦ μVec + σ • ε) =
      multivariateGaussian μVec ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  have h := map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
    Matrix.PosSemidef.one μVec σ
  simpa only [smul_zero, add_zero] using h

/-- Evaluating the reparametrization kernel driven by $E \sim \mathcal{N}(0, I_d)$ and
$f(x, \varepsilon) = \mu_{\mathrm{enc}}(x) + \sigma \varepsilon$ gives
$\mathcal{N}(\mu_{\mathrm{enc}}(x), \sigma^2 I_d)$. -/
theorem reparamKernel_isotropicGaussian {d : ℕ} {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μEnc : 𝒳 → EuclideanSpace ℝ (Fin d)) (hμ : Measurable μEnc) (σ : ℝ) (x : 𝒳) :
    reparamKernel (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) 1)
        (fun x ε ↦ μEnc x + σ • ε) (by fun_prop) x =
      multivariateGaussian (μEnc x) ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  rw [reparamKernel_apply, multivariateGaussian_isotropic_reparam]

end GaussianEncoder

end Papers.arxiv_2006_06332
end
