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

public import Papers.arxiv_2006_06332.VariationalBounds

import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Algorithm Cost Reductions and PPVAE / VFAE Markov-Chain Violations

Formalizes Remark 1 (Section II-C, `main.tex:186–190`), Appendix D (Eqs. (11)–(12) and Remark 2
at `main.tex:506–508`), Section III-A, and Appendix C (Appendix C-A, Appendix C-B, Eq. (10)) of
Rodríguez-Gálvez, Thobaben, and Skoglund (`arXiv:2006.06332`).

## Main declarations

* Unsupervised & supervised IB cost reductions (Remark 1, Appendix D, Eqs. (11)–(12)):
  `unsupervisedIBCost`, `vaeCost`, `supervisedIBCost`, `empiricalCPFCost_eq_unsupervisedIBCost`,
  `empiricalCPFCost_one_eq_vaeCost`, `empiricalCFBCost_eq_supervisedIBCost`.
* Consequence of dropping $S$ (`main.tex:486, 500`): `integral_log_div_le_toReal_mutualInfoRV`,
  `cpf_marginal_decoder_bound_collapse`, `cpf_marginal_ib_objective_le`,
  `cfb_marginal_decoder_bound_collapse`, `cfb_marginal_ib_objective_le`,
  `cpf_marginal_decoder_full_leakage_of_zero_kl`, `cfb_marginal_decoder_leakage_of_zero_kl`.
* PPVAE / VFAE vs CPF/CFB (Section III-A, Appendix C, Eq. (10), Remark 2): `ppvaeChannelLaw`,
  `ppvaeChannelLaw_comap_eq_sourceChannelLaw`, `condMutualInfoRV_ppvaeChannelLaw_comap_eq_zero`,
  `not_exists_cpf_kernel_of_condMutualInfoRV_ne_zero`, `ppvaePopObjective`, `ppvaeObjective`,
  `ppvaePopObjective_comap_eq_variationalCPFObjective`,
  `ppvaeObjective_comap_eq_empiricalKernelCPFCost`, `condYLaw`, `featureMMDSq`, `vfaeObjective`,
  `exists_bool_ppvae_markov_violation`.

## Source correspondence

* `main.tex` (`arXiv:2006.06332`, 2021-09-06 revision):
  - Section II-C (L186–190): Remark 1.
  - Section III-A (L248–250).
  - Appendix C-A (L442–453) & Appendix C-B (L469): Eq. (10) (L445–447), VFAE objective (L450),
    Markov-chain violation.
  - Appendix D (L472–508): Eq. (11) (L481–483), Eq. (12) (L493–495), marginal-decoder
    privacy/fairness loss, and Remark 2 (L506–508).
  - Appendix E-B (L698–700): PPVAE/VFAE random-kitchen-sinks MMD setup.
-/

public section

noncomputable section

open PaperLib.InformationTheory InformationTheory MeasureTheory ProbabilityTheory Real Set
  TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2006_06332

/-! ### Unsupervised and Supervised IB Cost Reductions (Appendix D) -/

section CostReductions

variable {N : ℕ} {𝒮 𝒯 𝒳 ℰ 𝒴 : Type*} [MeasurableSpace ℰ] [MeasurableSpace 𝒴]

/-- **Unsupervised $\beta$-VAE / VIB cost** $\mathcal{F}_{\mathrm{uns}}(\theta, \phi, \eta)$
(Appendix D, Eq. (11), `main.tex:481–483`). -/
def unsupervisedIBCost (D : Fin N → 𝒳) (pE : Measure ℰ) (f : 𝒳 → ℰ → 𝒴) (ν : Measure 𝒴)
    (q₀ : 𝒴 → 𝒳 → ℝ) (eta : ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N,
    ((klDiv (pE.map (f (D i))) ν).toReal - eta⁻¹ * ∫ e, Real.log (q₀ (f (D i) e) (D i)) ∂pE)

theorem unsupervisedIBCost_def (D : Fin N → 𝒳) (pE : Measure ℰ) (f : 𝒳 → ℰ → 𝒴)
    (ν : Measure 𝒴) (q₀ : 𝒴 → 𝒳 → ℝ) (eta : ℝ) :
    unsupervisedIBCost D pE f ν q₀ eta = (N : ℝ)⁻¹ * ∑ i : Fin N,
      ((klDiv (pE.map (f (D i))) ν).toReal -
        eta⁻¹ * ∫ e, Real.log (q₀ (f (D i) e) (D i)) ∂pE) := by rfl

/-- **Standard VAE cost** $\mathcal{F}_{\mathrm{uns}}(\theta, \phi, 1)$ (`main.tex:484`). -/
def vaeCost (D : Fin N → 𝒳) (pE : Measure ℰ) (f : 𝒳 → ℰ → 𝒴) (ν : Measure 𝒴)
    (q₀ : 𝒴 → 𝒳 → ℝ) : ℝ :=
  unsupervisedIBCost D pE f ν q₀ 1

theorem vaeCost_def (D : Fin N → 𝒳) (pE : Measure ℰ) (f : 𝒳 → ℰ → 𝒴) (ν : Measure 𝒴)
    (q₀ : 𝒴 → 𝒳 → ℝ) : vaeCost D pE f ν q₀ = unsupervisedIBCost D pE f ν q₀ 1 := by rfl

/-- **Exact recovery of $\mathcal{F}_{\mathrm{uns}}(\theta, \phi, \eta)$ from CPF**
(`main.tex:486`): when `q (s, y) x = q₀ y x` ignores `s` and `gamma = eta⁻¹`. -/
theorem empiricalCPFCost_eq_unsupervisedIBCost (D : Fin N → 𝒮 × 𝒳) (pE : Measure ℰ)
    (f : 𝒳 → ℰ → 𝒴) (ν : Measure 𝒴) {q : 𝒮 × 𝒴 → 𝒳 → ℝ} {q₀ : 𝒴 → 𝒳 → ℝ}
    (hq : ∀ s y x, q (s, y) x = q₀ y x) (eta : ℝ) :
    empiricalCPFCost D pE f ν q eta⁻¹ = unsupervisedIBCost (fun i ↦ (D i).2) pE f ν q₀ eta := by
  rw [empiricalCPFCost_def, unsupervisedIBCost_def]; simp_rw [hq]

/-- **VAE recovery from CPF** (`main.tex:484, 486`): specialization at `eta = 1`, `gamma = 1`. -/
theorem empiricalCPFCost_one_eq_vaeCost (D : Fin N → 𝒮 × 𝒳) (pE : Measure ℰ) (f : 𝒳 → ℰ → 𝒴)
    (ν : Measure 𝒴) {q : 𝒮 × 𝒴 → 𝒳 → ℝ} {q₀ : 𝒴 → 𝒳 → ℝ}
    (hq : ∀ s y x, q (s, y) x = q₀ y x) :
    empiricalCPFCost D pE f ν q 1 = vaeCost (fun i ↦ (D i).2) pE f ν q₀ := by
  simpa only [inv_one, vaeCost_def] using empiricalCPFCost_eq_unsupervisedIBCost D pE f ν hq 1

/-- **Supervised VIB / nonlinear IB cost** $\mathcal{F}_{\mathrm{sup}}(\theta, \phi, \eta)$
(Appendix D, Eq. (12), `main.tex:493–495`). -/
def supervisedIBCost (D : Fin N → 𝒯 × 𝒳) (pE : Measure ℰ) (f : 𝒳 → ℰ → 𝒴) (ν : Measure 𝒴)
    (q₀ : 𝒴 → 𝒯 → ℝ) (eta : ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N,
    ((klDiv (pE.map (f (D i).2)) ν).toReal -
      eta⁻¹ * ∫ e, Real.log (q₀ (f (D i).2 e) (D i).1) ∂pE)

theorem supervisedIBCost_def (D : Fin N → 𝒯 × 𝒳) (pE : Measure ℰ) (f : 𝒳 → ℰ → 𝒴)
    (ν : Measure 𝒴) (q₀ : 𝒴 → 𝒯 → ℝ) (eta : ℝ) :
    supervisedIBCost D pE f ν q₀ eta = (N : ℝ)⁻¹ * ∑ i : Fin N,
      ((klDiv (pE.map (f (D i).2)) ν).toReal -
        eta⁻¹ * ∫ e, Real.log (q₀ (f (D i).2 e) (D i).1) ∂pE) := by rfl

/-- **Exact recovery of $\mathcal{F}_{\mathrm{sup}}(\theta, \phi, \eta)$ from CFB**
(`main.tex:499`): when `q (s, y) t = q₀ y t` ignores `s` and `beta = eta⁻¹`. -/
theorem empiricalCFBCost_eq_supervisedIBCost (D : Fin N → (𝒮 × 𝒯) × 𝒳) (pE : Measure ℰ)
    (f : 𝒳 → ℰ → 𝒴) (ν : Measure 𝒴) {q : 𝒮 × 𝒴 → 𝒯 → ℝ} {q₀ : 𝒴 → 𝒯 → ℝ}
    (hq : ∀ s y t, q (s, y) t = q₀ y t) (eta : ℝ) :
    empiricalCFBCost D pE f ν q eta⁻¹ =
      supervisedIBCost (fun i ↦ ((D i).1.2, (D i).2)) pE f ν q₀ eta := by
  rw [empiricalCFBCost_def, supervisedIBCost_def]; simp_rw [hq]

end CostReductions

/-! ### Privacy & Fairness Consequences of Dropping $S$ (`main.tex:486, 500`) -/

section MarginalDecoderCollapse

private lemma condMutualInfoRV_unit_eq_mutualInfoRV {α β Ω : Type*} [MeasurableSpace α]
    [StandardBorelSpace α] [Nonempty α] [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace Ω] {U : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hY : AEMeasurable Y P) :
    condMutualInfoRV U Y (fun _ : Ω ↦ ()) P = mutualInfoRV U Y P := by
  have hc : AEMeasurable (fun _ : Ω ↦ ()) P := measurable_const.aemeasurable
  have hprod := mutualInfoRV_prod_right_eq_add hU hY hc
  have h0 : mutualInfoRV U (fun _ : Ω ↦ ()) P = 0 :=
    (mutualInfoRV_eq_zero_iff_indepFun hU hc).mpr (indepFun_const_right U ())
  have hpair : mutualInfoRV U (fun ω ↦ (Y ω, ())) P = mutualInfoRV U Y P := by
    refine le_antisymm ?_ ?_
    · exact mutualInfoRV_comp_le hU hY measurable_id
        (measurable_id.prodMk (measurable_const (a := ())))
    · exact mutualInfoRV_comp_le hU (hY.prodMk hc) measurable_id measurable_fst
  rw [hpair, h0, zero_add] at hprod; exact hprod.symm

/-- Unconditional Barber–Agakov variational lower bound for mutual information
$I_P(U; Y) \ge \mathbb{E}_P[\log(q_0(Y)(U) / p_U(U))]$. -/
theorem integral_log_div_le_toReal_mutualInfoRV {α β Ω : Type*} [MeasurableSpace α]
    [StandardBorelSpace α] [Nonempty α] [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace Ω] {U : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hY : AEMeasurable Y P) (μ₀ : Measure α) [SigmaFinite μ₀]
    {q₀ : β → α → ℝ} {pU : α → ℝ} (hq₀ : Measurable (Function.uncurry q₀))
    (hpU : Measurable pU)
    (hq₀_prob : ∀ y, IsProbabilityMeasure (μ₀.withDensity fun u ↦ ENNReal.ofReal (q₀ y u)))
    (hpU_eq : P.map U = μ₀.withDensity fun u ↦ ENNReal.ofReal (pU u))
    (hfin : mutualInfoRV U Y P ≠ ∞)
    (hac : ∀ᵐ y ∂(P.map Y),
      condDistrib U Y P y ≪ μ₀.withDensity fun u ↦ ENNReal.ofReal (q₀ y u))
    (hint : Integrable (fun ω ↦ Real.log (q₀ (Y ω) (U ω) / pU (U ω))) P) :
    ∫ ω, Real.log (q₀ (Y ω) (U ω) / pU (U ω)) ∂P ≤ (mutualInfoRV U Y P).toReal := by
  let q : Unit × β → α → ℝ := fun p u ↦ q₀ p.2 u
  let p₀ : Unit → α → ℝ := fun _ u ↦ pU u
  have hq : Measurable (Function.uncurry q) := hq₀.comp (measurable_fst.snd.prodMk measurable_snd)
  have hp₀ : Measurable (Function.uncurry p₀) := hpU.comp measurable_snd
  have hq_prob : ∀ p, IsProbabilityMeasure (μ₀.withDensity fun u ↦ ENNReal.ofReal (q p u)) :=
    fun p ↦ hq₀_prob p.2
  have hmapUnit : P.map (fun _ : Ω ↦ ()) = Measure.dirac () := by
    ext s hs; simp [Measure.dirac_apply' _ hs]
  have hmkU : Measurable (Prod.mk () : α → Unit × α) :=
    measurable_const.prodMk measurable_id
  have hdisUnit : P.map (fun ω ↦ ((), U ω)) =
      (P.map fun _ ↦ ()) ⊗ₘ Kernel.const Unit (P.map U) := by
    have : IsFiniteMeasure (P.map U) := Measure.isFiniteMeasure_map _ _
    rw [hmapUnit, Measure.compProd_const, Measure.dirac_prod,
      show (fun ω ↦ ((), U ω)) = Prod.mk () ∘ U from rfl,
      ← AEMeasurable.map_map_of_aemeasurable hmkU.aemeasurable hU]
  have hp₀_eq : ∀ᵐ w ∂(P.map fun _ : Ω ↦ ()),
      condDistrib U (fun _ : Ω ↦ ()) P w = μ₀.withDensity fun u ↦ ENNReal.ofReal (p₀ w u) := by
    have hae := condDistrib_ae_eq_of_measure_eq_compProd measurable_const.aemeasurable hU hdisUnit
    filter_upwards [hae] with w hw; rw [hw, Kernel.const_apply, hpU_eq]
  have hdisUY : P.map (fun ω ↦ (((), Y ω), U ω)) =
      (P.map fun ω ↦ ((), Y ω)) ⊗ₘ (condDistrib U Y P).comap Prod.snd measurable_snd := by
    let f : β × α → (Unit × β) × α := fun p ↦ (((), p.1), p.2)
    have hf : Measurable f := (measurable_const.prodMk measurable_fst).prodMk measurable_snd
    have hmkY : Measurable (Prod.mk () : β → Unit × β) :=
      measurable_const.prodMk measurable_id
    have hmap₁ : P.map (fun ω ↦ (((), Y ω), U ω)) = (P.map fun ω ↦ (Y ω, U ω)).map f := by
      rw [show (fun ω ↦ (((), Y ω), U ω)) = f ∘ (fun ω ↦ (Y ω, U ω)) from rfl,
        ← AEMeasurable.map_map_of_aemeasurable hf.aemeasurable (hY.prodMk hU)]
    have hmap₂ : P.map (fun ω ↦ ((), Y ω)) = (P.map Y).map (Prod.mk ()) := by
      rw [show (fun ω ↦ ((), Y ω)) = Prod.mk () ∘ Y from rfl,
        ← AEMeasurable.map_map_of_aemeasurable hmkY.aemeasurable hY]
    ext s hs
    rw [hmap₁, Measure.map_apply hf hs, ← compProd_map_condDistrib hY hU,
      Measure.compProd_apply (hf hs), Measure.compProd_apply hs, hmap₂,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hmkY]
    exact lintegral_congr fun y ↦ by rw [Kernel.comap_apply]; rfl
  have hcd_ae := condDistrib_ae_eq_of_measure_eq_compProd
    (measurable_const.aemeasurable.prodMk hY) hU hdisUY
  have hmap_snd : (P.map fun ω ↦ ((), Y ω)).map Prod.snd = P.map Y := by
    rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
      (measurable_const.aemeasurable.prodMk hY)]; rfl
  have hac_snd : ∀ᵐ p ∂(P.map fun ω ↦ ((), Y ω)),
      condDistrib U Y P p.2 ≪ μ₀.withDensity fun u ↦ ENNReal.ofReal (q₀ p.2 u) :=
    ae_of_ae_map measurable_snd.aemeasurable (hmap_snd.symm ▸ hac)
  have hac' : ∀ᵐ p ∂(P.map fun ω ↦ ((), Y ω)),
      condDistrib U (fun ω ↦ ((), Y ω)) P p ≪ μ₀.withDensity fun u ↦ ENNReal.ofReal (q p u) := by
    filter_upwards [hcd_ae, hac_snd] with p hp1 hp2
    rw [hp1, Kernel.comap_apply]; exact hp2
  have hfin' : condMutualInfoRV U Y (fun _ : Ω ↦ ()) P ≠ ∞ := by
    rwa [condMutualInfoRV_unit_eq_mutualInfoRV hU hY]
  have hba := integral_log_div_le_toReal_condMutualInfoRV hU hY
    (measurable_const.aemeasurable (μ := P)) μ₀ hq hp₀ hq_prob hp₀_eq hfin' hac' hint
  rwa [condMutualInfoRV_unit_eq_mutualInfoRV hU hY] at hba

section CollapseTheorems

variable {𝒮 𝒯 𝒳 𝒴 : Type*} [MeasurableSpace 𝒮] [MeasurableSpace 𝒯] [MeasurableSpace 𝒳]
  [MeasurableSpace 𝒴]

private lemma integrable_log_comp {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    {P : Measure Ω} {ν : Measure α} {g : Ω → α} {f : α → ℝ} (hg : AEMeasurable g P)
    (hf : Measurable f) (hmap : P.map g = ν) (hint : Integrable (fun a ↦ Real.log (f a)) ν) :
    Integrable (fun ω ↦ Real.log (f (g ω))) P := by
  change Integrable ((fun a ↦ Real.log (f a)) ∘ g) P
  rw [← integrable_map_measure hf.log.aestronglyMeasurable hg, hmap]; exact hint

private lemma integral_log_comp {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    {P : Measure Ω} {ν : Measure α} {g : Ω → α} {f : α → ℝ} (hg : AEMeasurable g P)
    (hf : Measurable f) (hmap : P.map g = ν) :
    ∫ ω, Real.log (f (g ω)) ∂P = ∫ a, Real.log (f a) ∂ν := by
  change ∫ ω, (fun a ↦ Real.log (f a)) (g ω) ∂P = _
  rw [← integral_map hg hf.log.aestronglyMeasurable, hmap]

private lemma ae_ne_zero_comp {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    {P : Measure Ω} {ν : Measure α} {g : Ω → α} {f : α → ℝ} (hg : AEMeasurable g P)
    (hmap : P.map g = ν) (hne : ∀ᵐ a ∂ν, f a ≠ 0) : ∀ᵐ ω ∂P, f (g ω) ≠ 0 := by
  rw [← hmap] at hne; exact ae_of_ae_map hg hne

private lemma lintegral_mutualInfo_condKernel_congr {α β γ : Type*} [MeasurableSpace α]
    [StandardBorelSpace α] [Nonempty α] [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ] {ρ₁ ρ₂ : Measure (γ × α × β)} [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂]
    (h : ρ₁ = ρ₂) :
    ∫⁻ z, mutualInfo (ρ₁.condKernel z) ∂ρ₁.fst = ∫⁻ z, mutualInfo (ρ₂.condKernel z) ∂ρ₂.fst := by
  subst h; congr

private lemma condMutualInfoRV_map_eq_of_eq {α β γ Ω Ω' : Type*} [MeasurableSpace α]
    [StandardBorelSpace α] [Nonempty α] [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ] [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    [IsFiniteMeasure P] {Q : Measure Ω'} [IsFiniteMeasure Q] {g : Ω → Ω'} (hg : Measurable g)
    (hmap : P.map g = Q) {A : Ω' → α} {B : Ω' → β} {C : Ω' → γ} (hA : Measurable A)
    (hB : Measurable B) (hC : Measurable C) :
    condMutualInfoRV (A ∘ g) (B ∘ g) (C ∘ g) P = condMutualInfoRV A B C Q := by
  have h1 : P.map (fun ω ↦ ((C ∘ g) ω, (A ∘ g) ω, (B ∘ g) ω)) =
      Q.map (fun a ↦ (C a, A a, B a)) := by
    change P.map ((fun a ↦ (C a, A a, B a)) ∘ g) = _
    rw [← Measure.map_map (hC.prodMk (hA.prodMk hB)) hg, hmap]
  rw [condMutualInfoRV_def, condMutualInfoRV_def]
  exact lintegral_mutualInfo_condKernel_congr h1

private lemma mutualInfoRV_prod_swap_right {α β γ Ω : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace Ω] {A : Ω → α} {B : Ω → β} {C : Ω → γ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hA : AEMeasurable A P) (hB : AEMeasurable B P)
    (hC : AEMeasurable C P) :
    mutualInfoRV A (fun ω ↦ (B ω, C ω)) P = mutualInfoRV A (fun ω ↦ (C ω, B ω)) P := by
  refine le_antisymm ?_ ?_
  · exact mutualInfoRV_comp_le hA (hC.prodMk hB) measurable_id measurable_swap
  · exact mutualInfoRV_comp_le hA (hB.prodMk hC) measurable_id measurable_swap

private lemma cpf_marginal_ba_bound [StandardBorelSpace 𝒳] [Nonempty 𝒳] [StandardBorelSpace 𝒴]
    [Nonempty 𝒴] (μ : Measure (𝒮 × 𝒳)) [IsProbabilityMeasure μ] (κ : Kernel 𝒳 𝒴)
    [IsMarkovKernel κ] (μ₀ : Measure 𝒳) [SigmaFinite μ₀] {q₀ : 𝒴 → 𝒳 → ℝ} {pX : 𝒳 → ℝ}
    (hq₀ : Measurable (Function.uncurry q₀)) (hpX : Measurable pX)
    (hq₀_prob : ∀ y, IsProbabilityMeasure (μ₀.withDensity fun x ↦ ENNReal.ofReal (q₀ y x)))
    (hpX_eq : μ.map Prod.snd = μ₀.withDensity fun x ↦ ENNReal.ofReal (pX x))
    (hmi_fin : mutualInfoRV cpfX cpfY (sourceChannelLaw μ κ) ≠ ∞)
    (hac : ∀ᵐ y ∂((sourceChannelLaw μ κ).map cpfY),
      condDistrib cpfX cpfY (sourceChannelLaw μ κ) y ≪
        μ₀.withDensity fun x ↦ ENNReal.ofReal (q₀ y x))
    (hq₀_int : Integrable (fun ω ↦ Real.log (q₀ (cpfY ω) (cpfX ω))) (sourceChannelLaw μ κ))
    (hpX_int : Integrable (fun x : 𝒳 ↦ Real.log (pX x)) (μ.map Prod.snd))
    (hq₀_ne : ∀ᵐ ω ∂(sourceChannelLaw μ κ), q₀ (cpfY ω) (cpfX ω) ≠ 0)
    (hpX_ne : ∀ᵐ x ∂(μ.map Prod.snd), pX x ≠ 0) :
    let P := sourceChannelLaw μ κ
    ∫ ω, Real.log (q₀ (cpfY ω) (cpfX ω)) ∂P - ∫ x, Real.log (pX x) ∂(μ.map Prod.snd) ≤
      (mutualInfoRV cpfX cpfY P).toReal := by
  let P := sourceChannelLaw μ κ
  have hP_fst : P.map Prod.fst = μ := fst_sourceChannelLaw μ κ
  have hP_X : P.map cpfX = μ.map Prod.snd := by
    change P.map (Prod.snd ∘ Prod.fst) = μ.map Prod.snd
    rw [← Measure.map_map measurable_snd measurable_fst, hP_fst]
  have hpX_P_int := integrable_log_comp (f := pX) measurable_cpfX.aemeasurable hpX hP_X hpX_int
  have hpX_P_ne := ae_ne_zero_comp (f := pX) measurable_cpfX.aemeasurable hP_X hpX_ne
  have hlo := integral_log_div_le_toReal_mutualInfoRV measurable_cpfX.aemeasurable
    measurable_cpfY.aemeasurable μ₀ hq₀ hpX hq₀_prob (hP_X.trans hpX_eq) hmi_fin hac
    (integrable_log_div_of_integrable hq₀_int hpX_P_int hq₀_ne hpX_P_ne)
  rw [integral_log_div_eq_sub hq₀_int hpX_P_int hq₀_ne hpX_P_ne,
    integral_log_comp (f := pX) measurable_cpfX.aemeasurable hpX hP_X] at hlo
  exact hlo

/-- **Privacy collapse of the CPF variational lower bound when dropping $S$** (`main.tex:486`):
when `q (s, y) x = q₀ y x`, the Eq. (6) lower bound collapses to the marginal Barber–Agakov bound
for $I(X; Y)$ minus an $S$-dependent data-law term $\mathbb{E}_\mu[\log(p_0(S, X)/p_X(X))]$,
failing to isolate $I(X; Y \mid S)$. -/
theorem cpf_marginal_decoder_bound_collapse [StandardBorelSpace 𝒳] [Nonempty 𝒳]
    [StandardBorelSpace 𝒴] [Nonempty 𝒴] (μ : Measure (𝒮 × 𝒳)) [IsProbabilityMeasure μ]
    (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] (μ₀ : Measure 𝒳) [SigmaFinite μ₀]
    {q₀ : 𝒴 → 𝒳 → ℝ} {p₀ : 𝒮 → 𝒳 → ℝ} {pX : 𝒳 → ℝ}
    (hq₀ : Measurable (Function.uncurry q₀)) (hp₀ : Measurable (Function.uncurry p₀))
    (hpX : Measurable pX)
    (hq₀_prob : ∀ y, IsProbabilityMeasure (μ₀.withDensity fun x ↦ ENNReal.ofReal (q₀ y x)))
    (hpX_eq : μ.map Prod.snd = μ₀.withDensity fun x ↦ ENNReal.ofReal (pX x))
    (hmi_fin : mutualInfoRV cpfX cpfY (sourceChannelLaw μ κ) ≠ ∞)
    (hac : ∀ᵐ y ∂((sourceChannelLaw μ κ).map cpfY),
      condDistrib cpfX cpfY (sourceChannelLaw μ κ) y ≪
        μ₀.withDensity fun x ↦ ENNReal.ofReal (q₀ y x))
    (hq₀_int : Integrable (fun ω ↦ Real.log (q₀ (cpfY ω) (cpfX ω))) (sourceChannelLaw μ κ))
    (hp₀_int : Integrable (fun p : 𝒮 × 𝒳 ↦ Real.log (p₀ p.1 p.2)) μ)
    (hpX_int : Integrable (fun x : 𝒳 ↦ Real.log (pX x)) (μ.map Prod.snd))
    (hq₀_ne : ∀ᵐ ω ∂(sourceChannelLaw μ κ), q₀ (cpfY ω) (cpfX ω) ≠ 0)
    (hp₀_ne : ∀ᵐ p ∂μ, p₀ p.1 p.2 ≠ 0) (hpX_ne : ∀ᵐ x ∂(μ.map Prod.snd), pX x ≠ 0) :
    let P := sourceChannelLaw μ κ
    ∫ ω, Real.log (q₀ (cpfY ω) (cpfX ω) / p₀ (cpfS ω) (cpfX ω)) ∂P =
      ∫ ω, Real.log (q₀ (cpfY ω) (cpfX ω) / pX (cpfX ω)) ∂P -
        ∫ p, Real.log (p₀ p.1 p.2 / pX p.2) ∂μ ∧
    ∫ ω, Real.log (q₀ (cpfY ω) (cpfX ω) / pX (cpfX ω)) ∂P ≤
      (mutualInfoRV cpfX cpfY P).toReal := by
  let P := sourceChannelLaw μ κ
  have hP_fst : P.map Prod.fst = μ := fst_sourceChannelLaw μ κ
  have hP_X : P.map cpfX = μ.map Prod.snd := by
    change P.map (Prod.snd ∘ Prod.fst) = μ.map Prod.snd
    rw [← Measure.map_map measurable_snd measurable_fst, hP_fst]
  have hp₀_P_int := integrable_log_comp (f := Function.uncurry p₀)
    measurable_fst.aemeasurable hp₀ hP_fst hp₀_int
  have hpX_P_int := integrable_log_comp (f := pX) measurable_cpfX.aemeasurable hpX hP_X hpX_int
  have hpX_μ_int := integrable_log_comp (f := pX) (ν := μ.map Prod.snd)
    measurable_snd.aemeasurable hpX rfl hpX_int
  have hp₀_P_ne := ae_ne_zero_comp (f := Function.uncurry p₀) measurable_fst.aemeasurable hP_fst
    hp₀_ne
  have hpX_P_ne := ae_ne_zero_comp (f := pX) measurable_cpfX.aemeasurable hP_X hpX_ne
  have hpX_μ_ne := ae_ne_zero_comp (f := pX) (ν := μ.map Prod.snd)
    measurable_snd.aemeasurable rfl hpX_ne
  have hsub₁ := integral_log_div_eq_sub hq₀_int hp₀_P_int hq₀_ne hp₀_P_ne
  have hsub₂ := integral_log_div_eq_sub hq₀_int hpX_P_int hq₀_ne hpX_P_ne
  have hsub₃ := integral_log_div_eq_sub hp₀_int hpX_μ_int hp₀_ne hpX_μ_ne
  have hp₀_data := integral_log_p₀_sourceChannelLaw_cpf μ κ hp₀.stronglyMeasurable
  have hpX_data := integral_log_comp (f := pX) measurable_cpfX.aemeasurable hpX hP_X
  have hpX_μ_data := integral_log_comp (f := pX) (ν := μ.map Prod.snd)
    measurable_snd.aemeasurable hpX rfl
  change ∫ ω, Real.log (q₀ (cpfY ω) (cpfX ω) / p₀ (cpfS ω) (cpfX ω)) ∂sourceChannelLaw μ κ =
      ∫ ω, Real.log (q₀ (cpfY ω) (cpfX ω)) ∂sourceChannelLaw μ κ -
        ∫ ω, Real.log (p₀ (cpfS ω) (cpfX ω)) ∂sourceChannelLaw μ κ at hsub₁
  change ∫ ω, Real.log (q₀ (cpfY ω) (cpfX ω) / pX (cpfX ω)) ∂sourceChannelLaw μ κ =
      ∫ ω, Real.log (q₀ (cpfY ω) (cpfX ω)) ∂sourceChannelLaw μ κ -
        ∫ ω, Real.log (pX (cpfX ω)) ∂sourceChannelLaw μ κ at hsub₂
  change ∫ ω, Real.log (pX (cpfX ω)) ∂sourceChannelLaw μ κ =
      ∫ a, Real.log (pX a) ∂(μ.map Prod.snd) at hpX_data
  change ∫ p, Real.log (p₀ p.1 p.2 / pX p.2) ∂μ =
      ∫ p, Real.log (p₀ p.1 p.2) ∂μ - ∫ p, Real.log (pX p.2) ∂μ at hsub₃
  change ∫ p, Real.log (pX p.2) ∂μ = ∫ a, Real.log (pX a) ∂(μ.map Prod.snd) at hpX_μ_data
  refine ⟨by linarith, ?_⟩
  have hba := cpf_marginal_ba_bound μ κ μ₀ hq₀ hpX hq₀_prob hpX_eq hmi_fin hac hq₀_int hpX_int
    hq₀_ne hpX_ne
  linarith

/-- With a marginal decoder `q (s, y) x = q₀ y x`, the population CPF variational objective
upper-bounds the marginal IB objective $(1 - \eta^{-1}) I(X; Y)$ up to a constant. -/
theorem cpf_marginal_ib_objective_le [StandardBorelSpace 𝒳] [Nonempty 𝒳] [StandardBorelSpace 𝒴]
    [Nonempty 𝒴] (μ : Measure (𝒮 × 𝒳)) [IsProbabilityMeasure μ] (κ : Kernel 𝒳 𝒴)
    [IsMarkovKernel κ] (ν : Measure 𝒴) [IsProbabilityMeasure ν] (μ₀ : Measure 𝒳) [SigmaFinite μ₀]
    {q₀ : 𝒴 → 𝒳 → ℝ} {pX : 𝒳 → ℝ} (hq₀ : Measurable (Function.uncurry q₀)) (hpX : Measurable pX)
    (hq₀_prob : ∀ y, IsProbabilityMeasure (μ₀.withDensity fun x ↦ ENNReal.ofReal (q₀ y x)))
    (hpX_eq : μ.map Prod.snd = μ₀.withDensity fun x ↦ ENNReal.ofReal (pX x))
    (hkl_fin : ∫⁻ x, klDiv (κ x) ν ∂(μ.map Prod.snd) ≠ ∞)
    (hac : ∀ᵐ y ∂((sourceChannelLaw μ κ).map cpfY),
      condDistrib cpfX cpfY (sourceChannelLaw μ κ) y ≪
        μ₀.withDensity fun x ↦ ENNReal.ofReal (q₀ y x))
    (hq₀_int : Integrable (fun ω ↦ Real.log (q₀ (cpfY ω) (cpfX ω))) (sourceChannelLaw μ κ))
    (hpX_int : Integrable (fun x : 𝒳 ↦ Real.log (pX x)) (μ.map Prod.snd))
    (hq₀_ne : ∀ᵐ ω ∂(sourceChannelLaw μ κ), q₀ (cpfY ω) (cpfX ω) ≠ 0)
    (hpX_ne : ∀ᵐ x ∂(μ.map Prod.snd), pX x ≠ 0) {eta : ℝ} (heta : 0 ≤ eta⁻¹) :
    let P := sourceChannelLaw μ κ
    (mutualInfoRV cpfX cpfY P).toReal - eta⁻¹ * (mutualInfoRV cpfX cpfY P).toReal ≤
      variationalCPFObjective μ κ ν (fun p x ↦ q₀ p.2 x) eta⁻¹ +
        eta⁻¹ * ∫ x, Real.log (pX x) ∂(μ.map Prod.snd) := by
  have hmi_fin : mutualInfoRV cpfX cpfY (sourceChannelLaw μ κ) ≠ ∞ :=
    ne_top_of_le_ne_top hkl_fin (mutualInfoRV_cpfX_cpfY_le_lintegral_klDiv μ κ ν)
  have hlo := cpf_marginal_ba_bound μ κ μ₀ hq₀ hpX hq₀_prob hpX_eq hmi_fin hac hq₀_int hpX_int
    hq₀_ne hpX_ne
  have hup := toReal_mutualInfoRV_cpfX_cpfY_le_integral_klDiv μ κ ν hkl_fin
  have hmul := mul_le_mul_of_nonneg_left hlo heta
  rw [variationalCPFObjective_def]; linarith

private lemma cfb_marginal_ba_bound [StandardBorelSpace 𝒯] [Nonempty 𝒯] [StandardBorelSpace 𝒴]
    [Nonempty 𝒴] (μ : Measure ((𝒮 × 𝒯) × 𝒳)) [IsProbabilityMeasure μ] (κ : Kernel 𝒳 𝒴)
    [IsMarkovKernel κ] (μ₀ : Measure 𝒯) [SigmaFinite μ₀] {q₀ : 𝒴 → 𝒯 → ℝ} {pT : 𝒯 → ℝ}
    (hq₀ : Measurable (Function.uncurry q₀)) (hpT : Measurable pT)
    (hq₀_prob : ∀ y, IsProbabilityMeasure (μ₀.withDensity fun t ↦ ENNReal.ofReal (q₀ y t)))
    (hpT_eq : μ.map (fun p : (𝒮 × 𝒯) × 𝒳 ↦ p.1.2) = μ₀.withDensity fun t ↦ ENNReal.ofReal (pT t))
    (hmi_fin : mutualInfoRV cfbT cfbY (sourceChannelLaw μ κ) ≠ ∞)
    (hac : ∀ᵐ y ∂((sourceChannelLaw μ κ).map cfbY),
      condDistrib cfbT cfbY (sourceChannelLaw μ κ) y ≪
        μ₀.withDensity fun t ↦ ENNReal.ofReal (q₀ y t))
    (hq₀_int : Integrable (fun ω ↦ Real.log (q₀ (cfbY ω) (cfbT ω))) (sourceChannelLaw μ κ))
    (hpT_int : Integrable (fun t : 𝒯 ↦ Real.log (pT t)) (μ.map fun p : (𝒮 × 𝒯) × 𝒳 ↦ p.1.2))
    (hq₀_ne : ∀ᵐ ω ∂(sourceChannelLaw μ κ), q₀ (cfbY ω) (cfbT ω) ≠ 0)
    (hpT_ne : ∀ᵐ t ∂(μ.map fun p : (𝒮 × 𝒯) × 𝒳 ↦ p.1.2), pT t ≠ 0) :
    let P := sourceChannelLaw μ κ
    ∫ ω, Real.log (q₀ (cfbY ω) (cfbT ω)) ∂P -
        ∫ t, Real.log (pT t) ∂(μ.map fun p : (𝒮 × 𝒯) × 𝒳 ↦ p.1.2) ≤
      (mutualInfoRV cfbT cfbY P).toReal := by
  let P := sourceChannelLaw μ κ
  have hP_fst : P.map Prod.fst = μ := fst_sourceChannelLaw μ κ
  have hP_T : P.map cfbT = μ.map (fun p : (𝒮 × 𝒯) × 𝒳 ↦ p.1.2) := by
    change P.map ((fun p : (𝒮 × 𝒯) × 𝒳 ↦ p.1.2) ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_fst.snd measurable_fst, hP_fst]
  have hpT_P_int := integrable_log_comp (f := pT) measurable_cfbT.aemeasurable hpT hP_T hpT_int
  have hpT_P_ne := ae_ne_zero_comp (f := pT) measurable_cfbT.aemeasurable hP_T hpT_ne
  have hlo := integral_log_div_le_toReal_mutualInfoRV measurable_cfbT.aemeasurable
    measurable_cfbY.aemeasurable μ₀ hq₀ hpT hq₀_prob (hP_T.trans hpT_eq) hmi_fin hac
    (integrable_log_div_of_integrable hq₀_int hpT_P_int hq₀_ne hpT_P_ne)
  rw [integral_log_div_eq_sub hq₀_int hpT_P_int hq₀_ne hpT_P_ne,
    integral_log_comp (f := pT) measurable_cfbT.aemeasurable hpT hP_T] at hlo
  exact hlo

/-- **Fairness collapse of the CFB variational lower bound when dropping $S$** (`main.tex:500`):
when `q (s, y) t = q₀ y t`, the Eq. (7) lower bound collapses to the marginal Barber–Agakov bound
for $I(T; Y)$ minus an $S$-dependent data-law term $\mathbb{E}_\mu[\log(p_0(S, T)/p_T(T))]$,
failing to isolate $I(T; Y \mid S)$. -/
theorem cfb_marginal_decoder_bound_collapse [StandardBorelSpace 𝒯] [Nonempty 𝒯]
    [StandardBorelSpace 𝒴] [Nonempty 𝒴] (μ : Measure ((𝒮 × 𝒯) × 𝒳)) [IsProbabilityMeasure μ]
    (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] (μ₀ : Measure 𝒯) [SigmaFinite μ₀]
    {q₀ : 𝒴 → 𝒯 → ℝ} {p₀ : 𝒮 → 𝒯 → ℝ} {pT : 𝒯 → ℝ}
    (hq₀ : Measurable (Function.uncurry q₀)) (hp₀ : Measurable (Function.uncurry p₀))
    (hpT : Measurable pT)
    (hq₀_prob : ∀ y, IsProbabilityMeasure (μ₀.withDensity fun t ↦ ENNReal.ofReal (q₀ y t)))
    (hpT_eq : μ.map (fun p : (𝒮 × 𝒯) × 𝒳 ↦ p.1.2) = μ₀.withDensity fun t ↦ ENNReal.ofReal (pT t))
    (hmi_fin : mutualInfoRV cfbT cfbY (sourceChannelLaw μ κ) ≠ ∞)
    (hac : ∀ᵐ y ∂((sourceChannelLaw μ κ).map cfbY),
      condDistrib cfbT cfbY (sourceChannelLaw μ κ) y ≪
        μ₀.withDensity fun t ↦ ENNReal.ofReal (q₀ y t))
    (hq₀_int : Integrable (fun ω ↦ Real.log (q₀ (cfbY ω) (cfbT ω))) (sourceChannelLaw μ κ))
    (hp₀_int : Integrable (fun p : (𝒮 × 𝒯) × 𝒳 ↦ Real.log (p₀ p.1.1 p.1.2)) μ)
    (hpT_int : Integrable (fun t : 𝒯 ↦ Real.log (pT t)) (μ.map fun p : (𝒮 × 𝒯) × 𝒳 ↦ p.1.2))
    (hq₀_ne : ∀ᵐ ω ∂(sourceChannelLaw μ κ), q₀ (cfbY ω) (cfbT ω) ≠ 0)
    (hp₀_ne : ∀ᵐ p ∂μ, p₀ p.1.1 p.1.2 ≠ 0)
    (hpT_ne : ∀ᵐ t ∂(μ.map fun p : (𝒮 × 𝒯) × 𝒳 ↦ p.1.2), pT t ≠ 0) :
    let P := sourceChannelLaw μ κ
    ∫ ω, Real.log (q₀ (cfbY ω) (cfbT ω) / p₀ (cfbS ω) (cfbT ω)) ∂P =
      ∫ ω, Real.log (q₀ (cfbY ω) (cfbT ω) / pT (cfbT ω)) ∂P -
        ∫ p, Real.log (p₀ p.1.1 p.1.2 / pT p.1.2) ∂μ ∧
    ∫ ω, Real.log (q₀ (cfbY ω) (cfbT ω) / pT (cfbT ω)) ∂P ≤
      (mutualInfoRV cfbT cfbY P).toReal := by
  let P := sourceChannelLaw μ κ
  have hP_fst : P.map Prod.fst = μ := fst_sourceChannelLaw μ κ
  have hP_T : P.map cfbT = μ.map (fun p : (𝒮 × 𝒯) × 𝒳 ↦ p.1.2) := by
    change P.map ((fun p : (𝒮 × 𝒯) × 𝒳 ↦ p.1.2) ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_fst.snd measurable_fst, hP_fst]
  let fp₀ : (𝒮 × 𝒯) × 𝒳 → ℝ := fun p ↦ p₀ p.1.1 p.1.2
  have hfp₀ : Measurable fp₀ := hp₀.comp (measurable_fst.fst.prodMk measurable_fst.snd)
  have hp₀_P_int := integrable_log_comp (f := fp₀) measurable_fst.aemeasurable hfp₀ hP_fst hp₀_int
  have hpT_P_int := integrable_log_comp (f := pT) measurable_cfbT.aemeasurable hpT hP_T hpT_int
  have hpT_μ_int := integrable_log_comp (f := pT) (g := fun p : (𝒮 × 𝒯) × 𝒳 ↦ p.1.2)
    (ν := μ.map fun p : (𝒮 × 𝒯) × 𝒳 ↦ p.1.2) measurable_fst.snd.aemeasurable hpT rfl hpT_int
  have hp₀_P_ne := ae_ne_zero_comp (f := fp₀) measurable_fst.aemeasurable hP_fst hp₀_ne
  have hpT_P_ne := ae_ne_zero_comp (f := pT) measurable_cfbT.aemeasurable hP_T hpT_ne
  have hpT_μ_ne := ae_ne_zero_comp (f := pT) (g := fun p : (𝒮 × 𝒯) × 𝒳 ↦ p.1.2)
    (ν := μ.map fun p : (𝒮 × 𝒯) × 𝒳 ↦ p.1.2) measurable_fst.snd.aemeasurable rfl hpT_ne
  have hsub₁ := integral_log_div_eq_sub hq₀_int hp₀_P_int hq₀_ne hp₀_P_ne
  have hsub₂ := integral_log_div_eq_sub hq₀_int hpT_P_int hq₀_ne hpT_P_ne
  have hsub₃ := integral_log_div_eq_sub hp₀_int hpT_μ_int hp₀_ne hpT_μ_ne
  have hp₀_data := integral_log_p₀_sourceChannelLaw_cfb μ κ hp₀.stronglyMeasurable
  have hpT_data := integral_log_comp (f := pT) measurable_cfbT.aemeasurable hpT hP_T
  have hpT_μ_data := integral_log_comp (f := pT) (g := fun p : (𝒮 × 𝒯) × 𝒳 ↦ p.1.2)
    (ν := μ.map fun p : (𝒮 × 𝒯) × 𝒳 ↦ p.1.2) measurable_fst.snd.aemeasurable hpT rfl
  change ∫ ω, Real.log (q₀ (cfbY ω) (cfbT ω) / p₀ (cfbS ω) (cfbT ω)) ∂sourceChannelLaw μ κ =
      ∫ ω, Real.log (q₀ (cfbY ω) (cfbT ω)) ∂sourceChannelLaw μ κ -
        ∫ ω, Real.log (p₀ (cfbS ω) (cfbT ω)) ∂sourceChannelLaw μ κ at hsub₁
  change ∫ ω, Real.log (q₀ (cfbY ω) (cfbT ω) / pT (cfbT ω)) ∂sourceChannelLaw μ κ =
      ∫ ω, Real.log (q₀ (cfbY ω) (cfbT ω)) ∂sourceChannelLaw μ κ -
        ∫ ω, Real.log (pT (cfbT ω)) ∂sourceChannelLaw μ κ at hsub₂
  change ∫ ω, Real.log (pT (cfbT ω)) ∂sourceChannelLaw μ κ =
      ∫ a, Real.log (pT a) ∂(μ.map fun p ↦ p.1.2) at hpT_data
  change ∫ p, Real.log (p₀ p.1.1 p.1.2 / pT p.1.2) ∂μ =
      ∫ p, Real.log (p₀ p.1.1 p.1.2) ∂μ - ∫ p, Real.log (pT p.1.2) ∂μ at hsub₃
  change ∫ p, Real.log (pT p.1.2) ∂μ =
      ∫ a, Real.log (pT a) ∂(μ.map fun p ↦ p.1.2) at hpT_μ_data
  refine ⟨by linarith, ?_⟩
  have hba := cfb_marginal_ba_bound μ κ μ₀ hq₀ hpT hq₀_prob hpT_eq hmi_fin hac hq₀_int hpT_int
    hq₀_ne hpT_ne
  linarith

/-- With a marginal decoder `q (s, y) t = q₀ y t`, the population CFB variational objective
upper-bounds the supervised IB objective $I(X; Y) - \eta^{-1} I(T; Y)$ up to a constant. -/
theorem cfb_marginal_ib_objective_le [StandardBorelSpace 𝒯] [Nonempty 𝒯] [StandardBorelSpace 𝒴]
    [Nonempty 𝒴] (μ : Measure ((𝒮 × 𝒯) × 𝒳)) [IsProbabilityMeasure μ] (κ : Kernel 𝒳 𝒴)
    [IsMarkovKernel κ] (ν : Measure 𝒴) [IsProbabilityMeasure ν] (μ₀ : Measure 𝒯) [SigmaFinite μ₀]
    {q₀ : 𝒴 → 𝒯 → ℝ} {pT : 𝒯 → ℝ} (hq₀ : Measurable (Function.uncurry q₀)) (hpT : Measurable pT)
    (hq₀_prob : ∀ y, IsProbabilityMeasure (μ₀.withDensity fun t ↦ ENNReal.ofReal (q₀ y t)))
    (hpT_eq : μ.map (fun p : (𝒮 × 𝒯) × 𝒳 ↦ p.1.2) = μ₀.withDensity fun t ↦ ENNReal.ofReal (pT t))
    (hkl_fin : ∫⁻ x, klDiv (κ x) ν ∂(μ.map Prod.snd) ≠ ∞)
    (hmi_TY_fin : mutualInfoRV cfbT cfbY (sourceChannelLaw μ κ) ≠ ∞)
    (hac : ∀ᵐ y ∂((sourceChannelLaw μ κ).map cfbY),
      condDistrib cfbT cfbY (sourceChannelLaw μ κ) y ≪
        μ₀.withDensity fun t ↦ ENNReal.ofReal (q₀ y t))
    (hq₀_int : Integrable (fun ω ↦ Real.log (q₀ (cfbY ω) (cfbT ω))) (sourceChannelLaw μ κ))
    (hpT_int : Integrable (fun t : 𝒯 ↦ Real.log (pT t)) (μ.map fun p : (𝒮 × 𝒯) × 𝒳 ↦ p.1.2))
    (hq₀_ne : ∀ᵐ ω ∂(sourceChannelLaw μ κ), q₀ (cfbY ω) (cfbT ω) ≠ 0)
    (hpT_ne : ∀ᵐ t ∂(μ.map fun p : (𝒮 × 𝒯) × 𝒳 ↦ p.1.2), pT t ≠ 0)
    {eta : ℝ} (heta : 0 ≤ eta⁻¹) :
    let P := sourceChannelLaw μ κ
    (mutualInfoRV cfbX cfbY P).toReal - eta⁻¹ * (mutualInfoRV cfbT cfbY P).toReal ≤
      variationalCFBObjective μ κ ν (fun p t ↦ q₀ p.2 t) eta⁻¹ +
        eta⁻¹ * ∫ t, Real.log (pT t) ∂(μ.map fun p : (𝒮 × 𝒯) × 𝒳 ↦ p.1.2) := by
  have hlo := cfb_marginal_ba_bound μ κ μ₀ hq₀ hpT hq₀_prob hpT_eq hmi_TY_fin hac hq₀_int hpT_int
    hq₀_ne hpT_ne
  have hup := toReal_mutualInfoRV_cfbX_cfbY_le_integral_klDiv μ κ ν hkl_fin
  have hmul := mul_le_mul_of_nonneg_left hlo heta
  rw [variationalCFBObjective_def]; linarith

/-- **Full private leakage of a tight marginal CPF decoder** (`main.tex:486`):
if a $Y$-only decoder $q_0(\cdot \mid Y)\,\mu_0$ achieves zero residual KL in Eq. (6)
$P_{S,Y}$-a.e., then $S \perp\!\!\!\perp X \mid Y$ (`I(S; X | Y) = 0`) and
$I(S; Y) = I(S; X)$ — $Y$ contains **all** mutual information between $S$ and $X$. -/
theorem cpf_marginal_decoder_full_leakage_of_zero_kl [StandardBorelSpace 𝒮] [Nonempty 𝒮]
    [StandardBorelSpace 𝒳] [Nonempty 𝒳] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    (μ : Measure (𝒮 × 𝒳)) [IsProbabilityMeasure μ] (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ]
    (μ₀ : Measure 𝒳) [SigmaFinite μ₀] {q₀ : 𝒴 → 𝒳 → ℝ} (hq₀ : Measurable (Function.uncurry q₀))
    (hq₀_prob : ∀ y, IsProbabilityMeasure (μ₀.withDensity fun x ↦ ENNReal.ofReal (q₀ y x)))
    (hzero : ∀ᵐ p ∂((sourceChannelLaw μ κ).map fun ω ↦ (cpfS ω, cpfY ω)),
      klDiv (condDistrib cpfX (fun ω ↦ (cpfS ω, cpfY ω)) (sourceChannelLaw μ κ) p)
        (μ₀.withDensity fun x ↦ ENNReal.ofReal (q₀ p.2 x)) = 0) :
    let P := sourceChannelLaw μ κ
    condMutualInfoRV cpfS cpfX cpfY P = 0 ∧
      mutualInfoRV cpfS cpfY P = mutualInfoRV Prod.fst Prod.snd μ := by
  let P := sourceChannelLaw μ κ
  let ν₀ : Kernel 𝒴 𝒳 := (Kernel.const 𝒴 μ₀).withDensity fun y x ↦ ENNReal.ofReal (q₀ y x)
  have hν₀_apply : ∀ y, ν₀ y = μ₀.withDensity fun x ↦ ENNReal.ofReal (q₀ y x) := fun y ↦ by
    rw [Kernel.withDensity_apply _ hq₀.ennreal_ofReal, Kernel.const_apply]
  have : IsMarkovKernel ν₀ := ⟨fun y ↦ by rw [hν₀_apply y]; exact hq₀_prob y⟩
  have hlaw : P.map (fun ω ↦ ((cpfS ω, cpfY ω), cpfX ω)) =
      sourceChannelLaw (P.map fun ω ↦ (cpfS ω, cpfY ω)) ν₀ := by
    rw [← compProd_map_condDistrib (measurable_cpfS.prodMk measurable_cpfY).aemeasurable
      measurable_cpfX.aemeasurable, sourceChannelLaw_def]
    refine Measure.compProd_congr ?_
    filter_upwards [hzero] with p hp
    have : IsProbabilityMeasure (μ₀.withDensity fun x ↦ ENNReal.ofReal (q₀ p.2 x)) := hq₀_prob p.2
    rw [klDiv_eq_zero_iff] at hp; rw [Kernel.comap_apply, hν₀_apply p.2, hp]
  have hcmi : condMutualInfoRV cpfS cpfX cpfY P = 0 := by
    have h0 := condMutualInfoRV_sourceChannelLaw_eq_zero (P.map fun ω ↦ (cpfS ω, cpfY ω)) ν₀
      measurable_id
    have hcomp := condMutualInfoRV_map_eq_of_eq
      ((measurable_cpfS.prodMk measurable_cpfY).prodMk measurable_cpfX) hlaw
      (A := fun q : (𝒮 × 𝒴) × 𝒳 ↦ q.1.1) (B := (Prod.snd : (𝒮 × 𝒴) × 𝒳 → 𝒳))
      (C := fun q : (𝒮 × 𝒴) × 𝒳 ↦ q.1.2)
      measurable_fst.fst measurable_snd measurable_fst.snd (P := P)
    exact hcomp.trans h0
  have hchain₁ := mutualInfoRV_prod_right_eq_add measurable_cpfS.aemeasurable
    measurable_cpfX.aemeasurable measurable_cpfY.aemeasurable (P := P)
  have hchain₂ := mutualInfoRV_prod_right_eq_add measurable_cpfS.aemeasurable
    measurable_cpfY.aemeasurable measurable_cpfX.aemeasurable (P := P)
  have hmarkov : condMutualInfoRV cpfS cpfY cpfX P = 0 :=
    condMutualInfoRV_sourceChannelLaw_eq_zero μ κ measurable_id
  rw [hcmi, add_zero] at hchain₁; rw [hmarkov, add_zero] at hchain₂
  have hSX : mutualInfoRV cpfS cpfX P = mutualInfoRV Prod.fst Prod.snd μ := by
    rw [mutualInfoRV_def, mutualInfoRV_def]
    have hfst : (fun ω : (𝒮 × 𝒳) × 𝒴 ↦ (cpfS ω, cpfX ω)) = Prod.fst := rfl
    have hP_fst : P.map Prod.fst = μ := fst_sourceChannelLaw μ κ
    rw [hfst, hP_fst, show (fun ω : 𝒮 × 𝒳 ↦ (ω.1, ω.2)) = id from rfl, Measure.map_id]
  have hSY : mutualInfoRV cpfS cpfY P = mutualInfoRV Prod.fst Prod.snd μ := by
    rw [← hchain₁, mutualInfoRV_prod_swap_right measurable_cpfS.aemeasurable
      measurable_cpfX.aemeasurable measurable_cpfY.aemeasurable, hchain₂, hSX]
  exact ⟨hcmi, hSY⟩

/-- **Private leakage of a tight marginal CFB decoder** (`main.tex:500`):
if a $Y$-only decoder $q_0(\cdot \mid Y)\,\mu_0$ achieves zero residual KL in Eq. (7)
$P_{S,Y}$-a.e., then $S \perp\!\!\!\perp T \mid Y$ (`I(S; T | Y) = 0`) and
$I_\mu(S; T) \le I(S; Y)$ — $Y$ retains at least all information $S$ shares with the target task
$T$. -/
theorem cfb_marginal_decoder_leakage_of_zero_kl [StandardBorelSpace 𝒮] [Nonempty 𝒮]
    [StandardBorelSpace 𝒯] [Nonempty 𝒯] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    (μ : Measure ((𝒮 × 𝒯) × 𝒳)) [IsProbabilityMeasure μ] (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ]
    (μ₀ : Measure 𝒯) [SigmaFinite μ₀] {q₀ : 𝒴 → 𝒯 → ℝ} (hq₀ : Measurable (Function.uncurry q₀))
    (hq₀_prob : ∀ y, IsProbabilityMeasure (μ₀.withDensity fun t ↦ ENNReal.ofReal (q₀ y t)))
    (hzero : ∀ᵐ p ∂((sourceChannelLaw μ κ).map fun ω ↦ (cfbS ω, cfbY ω)),
      klDiv (condDistrib cfbT (fun ω ↦ (cfbS ω, cfbY ω)) (sourceChannelLaw μ κ) p)
        (μ₀.withDensity fun t ↦ ENNReal.ofReal (q₀ p.2 t)) = 0) :
    let P := sourceChannelLaw μ κ
    condMutualInfoRV cfbS cfbT cfbY P = 0 ∧
      mutualInfoRV (fun p : (𝒮 × 𝒯) × 𝒳 ↦ p.1.1) (fun p ↦ p.1.2) μ ≤
        mutualInfoRV cfbS cfbY P := by
  let P := sourceChannelLaw μ κ
  let ν₀ : Kernel 𝒴 𝒯 := (Kernel.const 𝒴 μ₀).withDensity fun y t ↦ ENNReal.ofReal (q₀ y t)
  have hν₀_apply : ∀ y, ν₀ y = μ₀.withDensity fun t ↦ ENNReal.ofReal (q₀ y t) := fun y ↦ by
    rw [Kernel.withDensity_apply _ hq₀.ennreal_ofReal, Kernel.const_apply]
  have : IsMarkovKernel ν₀ := ⟨fun y ↦ by rw [hν₀_apply y]; exact hq₀_prob y⟩
  have hlaw : P.map (fun ω ↦ ((cfbS ω, cfbY ω), cfbT ω)) =
      sourceChannelLaw (P.map fun ω ↦ (cfbS ω, cfbY ω)) ν₀ := by
    rw [← compProd_map_condDistrib (measurable_cfbS.prodMk measurable_cfbY).aemeasurable
      measurable_cfbT.aemeasurable, sourceChannelLaw_def]
    refine Measure.compProd_congr ?_
    filter_upwards [hzero] with p hp
    have : IsProbabilityMeasure (μ₀.withDensity fun t ↦ ENNReal.ofReal (q₀ p.2 t)) := hq₀_prob p.2
    rw [klDiv_eq_zero_iff] at hp; rw [Kernel.comap_apply, hν₀_apply p.2, hp]
  have hcmi : condMutualInfoRV cfbS cfbT cfbY P = 0 := by
    have h0 := condMutualInfoRV_sourceChannelLaw_eq_zero (P.map fun ω ↦ (cfbS ω, cfbY ω)) ν₀
      measurable_id
    have hcomp := condMutualInfoRV_map_eq_of_eq
      ((measurable_cfbS.prodMk measurable_cfbY).prodMk measurable_cfbT) hlaw
      (A := fun q : (𝒮 × 𝒴) × 𝒯 ↦ q.1.1) (B := (Prod.snd : (𝒮 × 𝒴) × 𝒯 → 𝒯))
      (C := fun q : (𝒮 × 𝒴) × 𝒯 ↦ q.1.2)
      measurable_fst.fst measurable_snd measurable_fst.snd (P := P)
    exact hcomp.trans h0
  have hchain₁ := mutualInfoRV_prod_right_eq_add measurable_cfbS.aemeasurable
    measurable_cfbT.aemeasurable measurable_cfbY.aemeasurable (P := P)
  have hchain₂ := mutualInfoRV_prod_right_eq_add measurable_cfbS.aemeasurable
    measurable_cfbY.aemeasurable measurable_cfbT.aemeasurable (P := P)
  rw [hcmi, add_zero] at hchain₁
  have hST_μ : mutualInfoRV cfbS cfbT P =
      mutualInfoRV (fun p : (𝒮 × 𝒯) × 𝒳 ↦ p.1.1) (fun p ↦ p.1.2) μ := by
    rw [mutualInfoRV_def, mutualInfoRV_def]
    have hP_fst : P.map Prod.fst = μ := fst_sourceChannelLaw μ κ
    have hmap : P.map (fun ω ↦ (cfbS ω, cfbT ω)) =
        μ.map (fun p : (𝒮 × 𝒯) × 𝒳 ↦ (p.1.1, p.1.2)) := by
      change P.map (Prod.fst ∘ Prod.fst) = μ.map Prod.fst
      rw [← Measure.map_map measurable_fst measurable_fst, hP_fst]
    rw [hmap]
  have hle : mutualInfoRV (fun p : (𝒮 × 𝒯) × 𝒳 ↦ p.1.1) (fun p ↦ p.1.2) μ ≤
      mutualInfoRV cfbS cfbY P := by
    rw [← hST_μ, ← hchain₁, mutualInfoRV_prod_swap_right measurable_cfbS.aemeasurable
      measurable_cfbT.aemeasurable measurable_cfbY.aemeasurable, hchain₂]
    exact le_self_add
  exact ⟨hcmi, hle⟩

end CollapseTheorems

end MarginalDecoderCollapse

/-! ### PPVAE / VFAE vs CPF/CFB and Markov-Chain Violations
(Section III-A, Appendix C, Eq. (10), `main.tex:250, 444–469`) -/

section PPVAEAndVFAE

section Definitions

variable {N : ℕ} {𝒮 𝒳 𝒴 : Type*} [MeasurableSpace 𝒮] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]

private lemma condMutualInfoRV_congr_measure {α β γ Ω : Type*} [MeasurableSpace α]
    [StandardBorelSpace α] [Nonempty α] [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ] [MeasurableSpace Ω] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    {P₁ P₂ : Measure Ω} [h₁ : IsFiniteMeasure P₁] [h₂ : IsFiniteMeasure P₂]
    (h : P₁ = P₂) : condMutualInfoRV X Y Z P₁ = condMutualInfoRV X Y Z P₂ := by
  subst h; congr

/-- Joint PPVAE/VFAE source-channel law generated by an `(S, X)`-dependent encoder
`κJoint : Kernel (𝒮 × 𝒳) 𝒴`. -/
def ppvaeChannelLaw (μ : Measure (𝒮 × 𝒳)) (κJoint : Kernel (𝒮 × 𝒳) 𝒴) :
    Measure ((𝒮 × 𝒳) × 𝒴) :=
  μ ⊗ₘ κJoint

theorem ppvaeChannelLaw_def (μ : Measure (𝒮 × 𝒳)) (κJoint : Kernel (𝒮 × 𝒳) 𝒴) :
    ppvaeChannelLaw μ κJoint = μ ⊗ₘ κJoint := by rfl

scoped instance isFiniteMeasure_ppvaeChannelLaw (μ : Measure (𝒮 × 𝒳)) (κJoint : Kernel (𝒮 × 𝒳) 𝒴)
    [IsFiniteMeasure μ] [IsFiniteKernel κJoint] :
    IsFiniteMeasure (ppvaeChannelLaw μ κJoint) := by
  rw [ppvaeChannelLaw_def]; infer_instance

scoped instance isProbabilityMeasure_ppvaeChannelLaw (μ : Measure (𝒮 × 𝒳))
    (κJoint : Kernel (𝒮 × 𝒳) 𝒴) [IsProbabilityMeasure μ] [IsMarkovKernel κJoint] :
    IsProbabilityMeasure (ppvaeChannelLaw μ κJoint) := by
  rw [ppvaeChannelLaw_def]; infer_instance

/-- CPF/CFB encoders `κ : Kernel 𝒳 𝒴` embed as the Markov-chain subspace
`κ.comap Prod.snd measurable_snd`. -/
theorem ppvaeChannelLaw_comap_eq_sourceChannelLaw (μ : Measure (𝒮 × 𝒳)) (κ : Kernel 𝒳 𝒴) :
    ppvaeChannelLaw μ (κ.comap Prod.snd measurable_snd) = sourceChannelLaw μ κ := by
  rw [ppvaeChannelLaw_def, sourceChannelLaw_def]

/-- Any CPF-embedded encoder respects $S \leftrightarrow X \to Y$. -/
theorem condMutualInfoRV_ppvaeChannelLaw_comap_eq_zero [StandardBorelSpace 𝒮] [Nonempty 𝒮]
    [StandardBorelSpace 𝒴] [Nonempty 𝒴] (μ : Measure (𝒮 × 𝒳)) [IsFiniteMeasure μ]
    (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] :
    condMutualInfoRV cpfS cpfY cpfX (ppvaeChannelLaw μ (κ.comap Prod.snd measurable_snd)) = 0 := by
  rw [condMutualInfoRV_congr_measure (ppvaeChannelLaw_comap_eq_sourceChannelLaw μ κ)]
  exact condMutualInfoRV_sourceChannelLaw_eq_zero μ κ measurable_id

/-- Structural separation: if $I(S; Y \mid X) \neq 0$ under `ppvaeChannelLaw μ κJoint`, then
`κJoint` cannot agree `μ`-a.e. with any CPF/CFB encoder `κ.comap Prod.snd measurable_snd`. -/
theorem not_exists_cpf_kernel_of_condMutualInfoRV_ne_zero [StandardBorelSpace 𝒮] [Nonempty 𝒮]
    [StandardBorelSpace 𝒴] [Nonempty 𝒴] {μ : Measure (𝒮 × 𝒳)} [IsFiniteMeasure μ]
    {κJoint : Kernel (𝒮 × 𝒳) 𝒴} [IsSFiniteKernel κJoint]
    [IsFiniteMeasure (ppvaeChannelLaw μ κJoint)]
    (hne : condMutualInfoRV cpfS cpfY cpfX (ppvaeChannelLaw μ κJoint) ≠ 0) :
    ¬ ∃ (κ : Kernel 𝒳 𝒴), IsMarkovKernel κ ∧
      κJoint =ᵐ[μ] (κ.comap Prod.snd measurable_snd : Kernel (𝒮 × 𝒳) 𝒴) := by
  rintro ⟨κ, _, hae⟩
  have heq : ppvaeChannelLaw μ κJoint = sourceChannelLaw μ κ := by
    rw [ppvaeChannelLaw_def, sourceChannelLaw_def]; exact Measure.compProd_congr hae
  rw [condMutualInfoRV_congr_measure heq] at hne
  exact hne (condMutualInfoRV_sourceChannelLaw_eq_zero μ κ measurable_id)

/-- Population **PPVAE objective** (Appendix C-A, Eq. (10), `main.tex:445–447`). -/
def ppvaePopObjective (μ : Measure (𝒮 × 𝒳)) (κJoint : Kernel (𝒮 × 𝒳) 𝒴) (ν : Measure 𝒴)
    (q : 𝒮 × 𝒴 → 𝒳 → ℝ) (eta : ℝ) : ℝ :=
  ∫ p, (klDiv (κJoint p) ν).toReal ∂μ -
    eta⁻¹ * ∫ ω, Real.log (q (cpfS ω, cpfY ω) (cpfX ω)) ∂(ppvaeChannelLaw μ κJoint)

theorem ppvaePopObjective_def (μ : Measure (𝒮 × 𝒳)) (κJoint : Kernel (𝒮 × 𝒳) 𝒴)
    (ν : Measure 𝒴) (q : 𝒮 × 𝒴 → 𝒳 → ℝ) (eta : ℝ) :
    ppvaePopObjective μ κJoint ν q eta = ∫ p, (klDiv (κJoint p) ν).toReal ∂μ -
      eta⁻¹ * ∫ ω, Real.log (q (cpfS ω, cpfY ω) (cpfX ω)) ∂(ppvaeChannelLaw μ κJoint) := by rfl

/-- On CPF-embedded kernels `κ.comap Prod.snd _`, `ppvaePopObjective` recovers
`variationalCPFObjective`. -/
theorem ppvaePopObjective_comap_eq_variationalCPFObjective
    [MeasurableSpace.CountableOrCountablyGenerated 𝒳 𝒴] (μ : Measure (𝒮 × 𝒳))
    (κ : Kernel 𝒳 𝒴) [IsFiniteKernel κ] (ν : Measure 𝒴) [IsFiniteMeasure ν]
    (q : 𝒮 × 𝒴 → 𝒳 → ℝ) (eta : ℝ) :
    ppvaePopObjective μ (κ.comap Prod.snd measurable_snd) ν q eta =
      variationalCPFObjective μ κ ν q eta⁻¹ := by
  have hkl_sm : StronglyMeasurable fun x ↦ (klDiv (κ x) ν).toReal :=
    (Kernel.measurable_klDiv κ (Kernel.const 𝒳 ν)).ennreal_toReal.stronglyMeasurable
  rw [ppvaePopObjective_def, variationalCPFObjective_def, ppvaeChannelLaw_comap_eq_sourceChannelLaw]
  simp_rw [Kernel.comap_apply]
  rw [← integral_map measurable_snd.aemeasurable hkl_sm.aestronglyMeasurable]

/-- Empirical **PPVAE objective** (Appendix C-A, Eq. (10), `main.tex:445–447`). -/
def ppvaeObjective (D : Fin N → 𝒮 × 𝒳) (κJoint : Kernel (𝒮 × 𝒳) 𝒴) (ν : Measure 𝒴)
    (q : 𝒮 × 𝒴 → 𝒳 → ℝ) (eta : ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N,
    ((klDiv (κJoint (D i)) ν).toReal -
      eta⁻¹ * ∫ y, Real.log (q ((D i).1, y) (D i).2) ∂(κJoint (D i)))

theorem ppvaeObjective_def (D : Fin N → 𝒮 × 𝒳) (κJoint : Kernel (𝒮 × 𝒳) 𝒴) (ν : Measure 𝒴)
    (q : 𝒮 × 𝒴 → 𝒳 → ℝ) (eta : ℝ) :
    ppvaeObjective D κJoint ν q eta = (N : ℝ)⁻¹ * ∑ i : Fin N,
      ((klDiv (κJoint (D i)) ν).toReal -
        eta⁻¹ * ∫ y, Real.log (q ((D i).1, y) (D i).2) ∂(κJoint (D i))) := by rfl

/-- On CPF-embedded kernels `κ.comap Prod.snd _`, `ppvaeObjective` recovers
`empiricalKernelCPFCost` with multiplier `eta⁻¹`. -/
theorem ppvaeObjective_comap_eq_empiricalKernelCPFCost (D : Fin N → 𝒮 × 𝒳) (κ : Kernel 𝒳 𝒴)
    (ν : Measure 𝒴) (q : 𝒮 × 𝒴 → 𝒳 → ℝ) (eta : ℝ) :
    ppvaeObjective D (κ.comap Prod.snd measurable_snd) ν q eta =
      empiricalKernelCPFCost D κ ν q eta⁻¹ := by
  rw [ppvaeObjective_def, empiricalKernelCPFCost_def]; simp_rw [Kernel.comap_apply]

/-- Conditional distribution of $Y$ given $S = s$ under joint encoder `κJoint` and source law `μ`.
-/
def condYLaw [StandardBorelSpace 𝒳] [Nonempty 𝒳] (μ : Measure (𝒮 × 𝒳)) [IsFiniteMeasure μ]
    (κJoint : Kernel (𝒮 × 𝒳) 𝒴) (s : 𝒮) : Measure 𝒴 :=
  (κJoint.comap (Prod.mk s) (measurable_const.prodMk measurable_id)) ∘ₘ
    (condDistrib Prod.snd Prod.fst μ s)

theorem condYLaw_def [StandardBorelSpace 𝒳] [Nonempty 𝒳] (μ : Measure (𝒮 × 𝒳))
    [IsFiniteMeasure μ] (κJoint : Kernel (𝒮 × 𝒳) 𝒴) (s : 𝒮) :
    condYLaw μ κJoint s =
      (κJoint.comap (Prod.mk s) (measurable_const.prodMk measurable_id)) ∘ₘ
        (condDistrib Prod.snd Prod.fst μ s) := by rfl

/-- Feature-map **squared Maximum Mean Discrepancy** $\mathrm{MMD}_\psi^2(\rho_0, \rho_1)$
(`main.tex:450, 700`). -/
def featureMMDSq {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (ρ₀ ρ₁ : Measure 𝒴) (ψ : 𝒴 → H) : ℝ :=
  ‖(∫ y, ψ y ∂ρ₀) - (∫ y, ψ y ∂ρ₁)‖ ^ 2

theorem featureMMDSq_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (ρ₀ ρ₁ : Measure 𝒴) (ψ : 𝒴 → H) :
    featureMMDSq ρ₀ ρ₁ ψ = ‖(∫ y, ψ y ∂ρ₀) - (∫ y, ψ y ∂ρ₁)‖ ^ 2 := by rfl

/-- **Unsupervised VFAE objective** $\mathcal{J}_{\mathrm{VFAE}}(\theta, \phi, \delta)$
(`main.tex:450`; see also Remark 2 at `main.tex:506-508`):
$\mathcal{J}_{\mathrm{PPVAE}}(\theta, \phi, 1) + \delta \mathrm{MMD}^2$. -/
def vfaeObjective {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [StandardBorelSpace 𝒳]
    [Nonempty 𝒳] [NeZero N] (D : Fin N → 𝒮 × 𝒳) (κJoint : Kernel (𝒮 × 𝒳) 𝒴) (ν : Measure 𝒴)
    (q : 𝒮 × 𝒴 → 𝒳 → ℝ) (ψ : 𝒴 → H) (s₀ s₁ : 𝒮) (delta : ℝ) : ℝ :=
  ppvaeObjective D κJoint ν q 1 +
    delta * featureMMDSq (condYLaw (empiricalMeasureOfFintype D) κJoint s₀)
      (condYLaw (empiricalMeasureOfFintype D) κJoint s₁) ψ

theorem vfaeObjective_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [StandardBorelSpace 𝒳] [Nonempty 𝒳] [NeZero N] (D : Fin N → 𝒮 × 𝒳)
    (κJoint : Kernel (𝒮 × 𝒳) 𝒴) (ν : Measure 𝒴) (q : 𝒮 × 𝒴 → 𝒳 → ℝ) (ψ : 𝒴 → H)
    (s₀ s₁ : 𝒮) (delta : ℝ) :
    vfaeObjective D κJoint ν q ψ s₀ s₁ delta = ppvaeObjective D κJoint ν q 1 +
      delta * featureMMDSq (condYLaw (empiricalMeasureOfFintype D) κJoint s₀)
        (condYLaw (empiricalMeasureOfFintype D) κJoint s₁) ψ := by rfl

end Definitions

section Counterexample

private lemma bind_dirac_unit {β : Type*} [MeasurableSpace β] (ξ : Kernel Unit β) :
    ξ ∘ₘ Measure.dirac () = ξ () := by
  ext s hs; rw [Measure.bind_apply hs ξ.aemeasurable, lintegral_dirac' _ (ξ.measurable_coe hs)]

private lemma condDistrib_prod_dirac_unit (b : Bool) :
    condDistrib (Prod.snd : Bool × Unit → Unit) Prod.fst
      (uniformBoolMeasure.prod (Measure.dirac ())) b = Measure.dirac () := by
  let μ₀ : Measure (Bool × Unit) := uniformBoolMeasure.prod (Measure.dirac ())
  have hmap : μ₀.map Prod.fst = uniformBoolMeasure := by
    change μ₀.fst = uniformBoolMeasure
    rw [Measure.fst, Measure.map_fst_prod]; simp
  have hdis : μ₀.map (fun x : Bool × Unit ↦ (x.1, x.2)) =
      (μ₀.map Prod.fst) ⊗ₘ Kernel.const Bool (Measure.dirac ()) := by
    rw [show (fun x : Bool × Unit ↦ (x.1, x.2)) = id from rfl, Measure.map_id, hmap,
      Measure.compProd_const]
  have hae := condDistrib_ae_eq_of_measure_eq_compProd measurable_fst.aemeasurable
    measurable_snd.aemeasurable hdis
  rw [hmap] at hae
  by_contra hne
  have hle : uniformBoolMeasure {b} ≤
      uniformBoolMeasure {s | condDistrib Prod.snd Prod.fst μ₀ s ≠ Measure.dirac ()} :=
    measure_mono (Set.singleton_subset_iff.mpr hne)
  have hzero : uniformBoolMeasure {s | condDistrib Prod.snd Prod.fst μ₀ s ≠ Measure.dirac ()} = 0 :=
    ae_iff.mp (hae.mono fun s hs ↦ by simpa only [Kernel.const_apply] using hs)
  rw [hzero, uniformBoolMeasure_singleton] at hle; simp at hle

private lemma ppvaeChannelLaw_bool_diag :
    (ppvaeChannelLaw (uniformBoolMeasure.prod (Measure.dirac ()))
      (Kernel.deterministic Prod.fst measurable_fst)).map (fun q ↦ (cpfS q, cpfY q)) =
      diagonalBoolMeasure := by
  let μ₀ : Measure (Bool × Unit) := uniformBoolMeasure.prod (Measure.dirac ())
  let κLeak : Kernel (Bool × Unit) Bool := Kernel.deterministic Prod.fst measurable_fst
  rw [ppvaeChannelLaw_def, diagonalBoolMeasure_def]
  ext s hs
  rw [Measure.map_apply (measurable_cpfS.prodMk measurable_cpfY) hs,
    Measure.compProd_apply ((measurable_cpfS.prodMk measurable_cpfY) hs),
    Measure.map_apply (Measurable.of_discrete : Measurable fun b : Bool ↦ (b, b)) hs]
  have hdet' : ∀ p : Bool × Unit,
      κLeak p (Prod.mk p ⁻¹' ((fun q : (Bool × Unit) × Bool ↦ (cpfS q, cpfY q)) ⁻¹' s)) =
        ({b : Bool | (b, b) ∈ s}).indicator 1 p.1 := fun p ↦ by
    have hms : MeasurableSet (Prod.mk p ⁻¹' ((fun q ↦ (cpfS q, cpfY q)) ⁻¹' s)) :=
      measurable_prodMk_left ((measurable_cpfS.prodMk measurable_cpfY) hs)
    rw [show κLeak p _ = (Measure.dirac p.1) _ from rfl, Measure.dirac_apply' _ hms]
    by_cases hp : (p.1, p.1) ∈ s <;> simp [hp]
  rw [lintegral_congr hdet']
  rw [lintegral_prod _ Measurable.of_discrete.aemeasurable]
  simp [lintegral_indicator_one MeasurableSet.of_discrete]
  rfl

/-- **Explicit `Bool` witness of PPVAE/VFAE Markov-chain violation and private leakage**
(`main.tex:250, 452`): with $S \sim \mathrm{Unif}(\mathrm{Bool})$ and $X = ()$ (`Unit`), every
CPF/CFB encoder `κ : Kernel Unit Bool` satisfies $I(S; Y \mid X) = 0$, $I(S; Y) = 0$, and zero
conditional MMD; whereas the joint PPVAE/VFAE encoder `κLeak (s, ()) = dirac s` achieves
$I(S; Y \mid X) = I(S; Y) = \log 2 > 0$ even though $I(X; Y) = 0$, has feature
$\mathrm{MMD}^2 = 1 > 0$, and cannot be represented by any CPF/CFB encoder. -/
theorem exists_bool_ppvae_markov_violation :
    ∃ (μ : Measure (Bool × Unit)) (_ : IsProbabilityMeasure μ)
      (κLeak : Kernel (Bool × Unit) Bool) (_ : IsMarkovKernel κLeak)
      (ψ : Bool → ℝ), Measurable ψ ∧
      (∀ (κ : Kernel Unit Bool) [IsMarkovKernel κ],
        condMutualInfoRV cpfS cpfY cpfX (sourceChannelLaw μ κ) = 0 ∧
        mutualInfoRV cpfS cpfY (sourceChannelLaw μ κ) = 0 ∧
        featureMMDSq
          (condYLaw μ (κ.comap Prod.snd measurable_snd : Kernel (Bool × Unit) Bool) false)
          (condYLaw μ (κ.comap Prod.snd measurable_snd : Kernel (Bool × Unit) Bool) true)
          ψ = 0) ∧
      condMutualInfoRV cpfS cpfY cpfX (ppvaeChannelLaw μ κLeak) = ENNReal.ofReal (Real.log 2) ∧
      0 < condMutualInfoRV cpfS cpfY cpfX (ppvaeChannelLaw μ κLeak) ∧
      mutualInfoRV cpfS cpfY (ppvaeChannelLaw μ κLeak) = ENNReal.ofReal (Real.log 2) ∧
      mutualInfoRV cpfX cpfY (ppvaeChannelLaw μ κLeak) = 0 ∧
      featureMMDSq (condYLaw μ κLeak false) (condYLaw μ κLeak true) ψ = 1 ∧
      ¬ ∃ (κ : Kernel Unit Bool), IsMarkovKernel κ ∧
        κLeak =ᵐ[μ] (κ.comap Prod.snd measurable_snd : Kernel (Bool × Unit) Bool) := by
  let μ₀ : Measure (Bool × Unit) := uniformBoolMeasure.prod (Measure.dirac ())
  let κLeak : Kernel (Bool × Unit) Bool := Kernel.deterministic Prod.fst measurable_fst
  let ψ : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hunit : (cpfX : (Bool × Unit) × Bool → Unit) = fun _ ↦ () := funext fun _ ↦
    Subsingleton.elim _ _
  have hmi_eq : condMutualInfoRV cpfS cpfY cpfX (ppvaeChannelLaw μ₀ κLeak) =
      mutualInfoRV cpfS cpfY (ppvaeChannelLaw μ₀ κLeak) := by
    rw [hunit]
    exact condMutualInfoRV_unit_eq_mutualInfoRV measurable_cpfS.aemeasurable
      measurable_cpfY.aemeasurable
  have hmi_val : mutualInfoRV cpfS cpfY (ppvaeChannelLaw μ₀ κLeak) =
      ENNReal.ofReal (Real.log 2) := by
    rw [mutualInfoRV_def, ppvaeChannelLaw_bool_diag, mutualInfo_diagonalBoolMeasure]
  have hcmi_val : condMutualInfoRV cpfS cpfY cpfX (ppvaeChannelLaw μ₀ κLeak) =
      ENNReal.ofReal (Real.log 2) := hmi_eq.trans hmi_val
  have hcmi_pos : 0 < condMutualInfoRV cpfS cpfY cpfX (ppvaeChannelLaw μ₀ κLeak) := by
    rw [hcmi_val]; exact ENNReal.ofReal_pos.mpr (Real.log_pos one_lt_two)
  refine ⟨μ₀, inferInstance, κLeak, inferInstance, ψ, Measurable.of_discrete, ?_, hcmi_val,
    hcmi_pos, hmi_val, ?_, ?_, not_exists_cpf_kernel_of_condMutualInfoRV_ne_zero hcmi_pos.ne'⟩
  · intro κ _
    have hconst : (κ.comap Prod.snd measurable_snd : Kernel (Bool × Unit) Bool) =
        Kernel.const (Bool × Unit) (κ ()) := by
      ext p s _; simp [Kernel.comap_apply, Subsingleton.elim p.2 ()]
    have hlaw : sourceChannelLaw μ₀ κ = μ₀.prod (κ ()) := by
      rw [sourceChannelLaw_def, hconst, Measure.compProd_const]
    have hmi : mutualInfoRV cpfS cpfY (sourceChannelLaw μ₀ κ) = 0 := by
      rw [hlaw, mutualInfoRV_def]
      have hmap : (μ₀.prod (κ ())).map (fun q : (Bool × Unit) × Bool ↦ (cpfS q, cpfY q)) =
          (μ₀.map Prod.fst).prod (κ ()) := by
        change (μ₀.prod (κ ())).map (Prod.map Prod.fst id) = _
        rw [← Measure.map_prod_map _ _ measurable_fst measurable_id, Measure.map_id]
      rw [hmap, mutualInfo_prod]
    have hylaw : ∀ b : Bool,
        condYLaw μ₀ (κ.comap Prod.snd measurable_snd : Kernel (Bool × Unit) Bool) b = κ () :=
      fun b ↦ by
        rw [condYLaw_def, condDistrib_prod_dirac_unit b, bind_dirac_unit, Kernel.comap_apply,
          Kernel.comap_apply]
    refine ⟨condMutualInfoRV_sourceChannelLaw_eq_zero μ₀ κ measurable_id, hmi, ?_⟩
    rw [featureMMDSq_def, hylaw false, hylaw true, sub_self, norm_zero, sq, zero_mul]
  · rw [hunit]
    exact (mutualInfoRV_eq_zero_iff_indepFun measurable_const.aemeasurable
      measurable_cpfY.aemeasurable).mpr (indepFun_const_left () cpfY)
  · have hlaw : ∀ b : Bool, condYLaw μ₀ κLeak b = Measure.dirac b := fun b ↦ by
      rw [condYLaw_def, condDistrib_prod_dirac_unit b, bind_dirac_unit, Kernel.comap_apply,
        Kernel.deterministic_apply]
    rw [featureMMDSq_def, hlaw false, hlaw true, integral_dirac, integral_dirac]
    norm_num [ψ]

end Counterexample

end PPVAEAndVFAE

end Papers.arxiv_2006_06332
end
