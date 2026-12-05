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

import Mathlib.Tactic.Linarith

/-!
# Privacy Funnel Equivalence and Arbitrary Leakage at $\alpha \ge 1$

Formalizes Appendix B-A of Rodríguez-Gálvez, Thobaben, and Skoglund (`arXiv:2006.06332`): the
privacy funnel (PF) optimization problem, its Lagrangian
$\mathcal{L}_{\mathrm{PF}}(P_{Y|X}, \alpha) = I(S; Y) - \alpha I(X; Y)$, Proposition 3
establishing equivalence between $\mathcal{L}_{\mathrm{CPF}}(\cdot, \lambda)$ and
$\mathcal{L}_{\mathrm{PF}}(\cdot, \lambda / (\lambda + 1))$ with $\alpha \in [0, 1)$, degenerate
constant minimizers at $\alpha = 0$, and an explicit finite witness demonstrating arbitrary private
leakage at $\alpha = 1$ (and strict leakage preference for $\alpha > 1$).

## Main declarations

* `Papers.arxiv_2006_06332.IsPFFeasible`, `Papers.arxiv_2006_06332.IsPFMinimizer`:
  constrained optimization problem for the privacy funnel (PF).
* `Papers.arxiv_2006_06332.pfLagrangian`, `Papers.arxiv_2006_06332.pfChannelLagrangian`:
  the PF Lagrangian $\mathcal{L}_{\mathrm{PF}}(P_{Y|X}, \alpha) = I(S; Y) - \alpha I(X; Y)$.
* `Papers.arxiv_2006_06332.cpfLagrangian_eq_mul_pfLagrangian`,
  `Papers.arxiv_2006_06332.div_add_one_mem_Ico`,
  `Papers.arxiv_2006_06332.isMinimizer_cpfChannelLagrangian_iff_pfChannelLagrangian`:
  Proposition 3 equivalence and $\alpha \in [0, 1)$ range bound.
* `Papers.arxiv_2006_06332.isMinimizer_pfChannelLagrangian_zero_const`,
  `Papers.arxiv_2006_06332.exists_bool_pfLagrangian_one_arbitrary_leakage`:
  degenerate constant minimizers at $\alpha = 0$ and arbitrary leakage witness for $\alpha \ge 1$.

## Source correspondence

* `main.tex` (`arXiv:2006.06332`, 2021-09-06 revision):
  - Appendix B-A (L356–393): `IsPFFeasible`, `IsPFMinimizer`, `pfLagrangian`,
    `isMinimizer_pfChannelLagrangian_zero_const`, `exists_bool_pfLagrangian_one_arbitrary_leakage`.
  - Appendix B-A, Proposition 3 (L373–390): `cpfLagrangian_eq_mul_pfLagrangian`,
    `div_add_one_mem_Ico`, `isMinimizer_cpfChannelLagrangian_iff_pfChannelLagrangian`.
-/

public section

noncomputable section

open PaperLib.InformationTheory InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

namespace Papers.arxiv_2006_06332

/-! ### Privacy Funnel formulation and Lagrangian -/

section PrivacyFunnel

variable {𝒮 𝒳 𝒴 Ω : Type*}
  [MeasurableSpace 𝒮] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace Ω]

/-- Feasibility predicate for the **privacy funnel (PF)** (Appendix B-A): `κ` is a Markov kernel
satisfying $I(X; Y) \ge r'$ under `sourceChannelLaw μ κ`. -/
def IsPFFeasible (μ : Measure (𝒮 × 𝒳)) (r' : ℝ) (κ : Kernel 𝒳 𝒴) : Prop :=
  IsMarkovKernel κ ∧ ENNReal.ofReal r' ≤ mutualInfoRV cpfX cpfY (sourceChannelLaw μ κ)

/-- Optimality predicate for the **privacy funnel (PF)** (Appendix B-A): `κ` is feasible and
minimizes $I(S; Y)$ among all PF-feasible Markov kernels. -/
def IsPFMinimizer (μ : Measure (𝒮 × 𝒳)) (r' : ℝ) (κ : Kernel 𝒳 𝒴) : Prop :=
  IsPFFeasible μ r' κ ∧
    ∀ κ' : Kernel 𝒳 𝒴, IsPFFeasible μ r' κ' →
      mutualInfoRV cpfS cpfY (sourceChannelLaw μ κ) ≤
        mutualInfoRV cpfS cpfY (sourceChannelLaw μ κ')

theorem isPFFeasible_def (μ : Measure (𝒮 × 𝒳)) (r' : ℝ) (κ : Kernel 𝒳 𝒴) :
    IsPFFeasible μ r' κ ↔
      IsMarkovKernel κ ∧ ENNReal.ofReal r' ≤ mutualInfoRV cpfX cpfY (sourceChannelLaw μ κ) := by
  rfl

/-- Real-valued equivalence for `IsPFFeasible` when $I(X; Y) < \infty$. -/
theorem isPFFeasible_iff_toReal {μ : Measure (𝒮 × 𝒳)} {r' : ℝ} {κ : Kernel 𝒳 𝒴}
    (hfin : mutualInfoRV cpfX cpfY (sourceChannelLaw μ κ) ≠ ∞) :
    IsPFFeasible μ r' κ ↔
      IsMarkovKernel κ ∧ r' ≤ (mutualInfoRV cpfX cpfY (sourceChannelLaw μ κ)).toReal := by
  rw [isPFFeasible_def, ENNReal.ofReal_le_iff_le_toReal hfin]

/-- The **PF Lagrangian** $\mathcal{L}_{\mathrm{PF}}(P_{Y|X}, \alpha) = I(S; Y) - \alpha
I(X; Y)$ (Appendix B-A). -/
def pfLagrangian (S : Ω → 𝒮) (X : Ω → 𝒳) (Y : Ω → 𝒴) (P : Measure Ω) (alpha : ℝ) : ℝ :=
  (mutualInfoRV S Y P).toReal - alpha * (mutualInfoRV X Y P).toReal

/-- Definitional unfolding of `pfLagrangian`. -/
theorem pfLagrangian_def (S : Ω → 𝒮) (X : Ω → 𝒳) (Y : Ω → 𝒴) (P : Measure Ω) (alpha : ℝ) :
    pfLagrangian S X Y P alpha =
      (mutualInfoRV S Y P).toReal - alpha * (mutualInfoRV X Y P).toReal := by
  rfl

/-- Channel specialization of $\mathcal{L}_{\mathrm{PF}}$ via `sourceChannelLaw μ κ`. -/
def pfChannelLagrangian (μ : Measure (𝒮 × 𝒳)) (κ : Kernel 𝒳 𝒴) (alpha : ℝ) : ℝ :=
  pfLagrangian cpfS cpfX cpfY (sourceChannelLaw μ κ) alpha

theorem pfChannelLagrangian_def (μ : Measure (𝒮 × 𝒳)) (κ : Kernel 𝒳 𝒴) (alpha : ℝ) :
    pfChannelLagrangian μ κ alpha = pfLagrangian cpfS cpfX cpfY (sourceChannelLaw μ κ) alpha := by
  rfl

end PrivacyFunnel

/-! ### Equivalence of PF and CPF Lagrangians (Proposition 3) -/

section Proposition3

variable {𝒮 𝒳 𝒴 Ω : Type*}
  [MeasurableSpace 𝒮] [StandardBorelSpace 𝒮] [Nonempty 𝒮]
  [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
  [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
  [MeasurableSpace Ω]

/-- **Proposition 3 (Appendix B-A)**: under $S \leftrightarrow X \to Y$ and
$I_P(X; Y) < \infty$, for every $\lambda \neq -1$,
$\mathcal{L}_{\mathrm{CPF}}(P_{Y|X}, \lambda) = (\lambda + 1)
\mathcal{L}_{\mathrm{PF}}(P_{Y|X}, \lambda / (\lambda + 1))$. -/
theorem cpfLagrangian_eq_mul_pfLagrangian
    {S : Ω → 𝒮} {X : Ω → 𝒳} {Y : Ω → 𝒴} {P : Measure Ω} [IsProbabilityMeasure P]
    (hS : AEMeasurable S P) (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hmarkov : condMutualInfoRV S Y X P = 0) (hfin : mutualInfoRV X Y P ≠ ∞)
    {lam : ℝ} (hlam : lam + 1 ≠ 0) :
    cpfLagrangian S X Y P lam = (lam + 1) * pfLagrangian S X Y P (lam / (lam + 1)) := by
  have hdiag := toReal_mutualInfoRV_eq_add_condMutualInfoRV_of_markov hS hX hY hmarkov hfin
  rw [cpfLagrangian_def, pfLagrangian_def]
  have hcond : (condMutualInfoRV X Y S P).toReal =
      (mutualInfoRV X Y P).toReal - (mutualInfoRV S Y P).toReal := by linarith
  rw [hcond]
  field_simp [hlam]
  ring

/-- For $\lambda \ge 0$, the equivalent PF multiplier $\alpha = \lambda / (\lambda + 1)$ lies
strictly in $[0, 1)$. -/
theorem div_add_one_mem_Ico {lam : ℝ} (hlam : 0 ≤ lam) :
    lam / (lam + 1) ∈ Set.Ico 0 1 := by
  have hpos : 0 < lam + 1 := by linarith
  refine ⟨div_nonneg hlam hpos.le, ?_⟩
  rw [div_lt_one hpos]
  linarith

/-- **Proposition 3 minimizer equivalence**: for $\lambda \ge 0$, minimizing
$\mathcal{L}_{\mathrm{CPF}}(\cdot, \lambda)$ over finite-information Markov kernels is equivalent
to minimizing $\mathcal{L}_{\mathrm{PF}}(\cdot, \lambda / (\lambda + 1))$. -/
theorem isMinimizer_cpfChannelLagrangian_iff_pfChannelLagrangian
    (μ : Measure (𝒮 × 𝒳)) [IsProbabilityMeasure μ] (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ]
    (hfin : mutualInfoRV cpfX cpfY (sourceChannelLaw μ κ) ≠ ∞) {lam : ℝ} (hlam : 0 ≤ lam) :
    (∀ κ' : Kernel 𝒳 𝒴, [IsMarkovKernel κ'] →
      mutualInfoRV cpfX cpfY (sourceChannelLaw μ κ') ≠ ∞ →
      cpfChannelLagrangian μ κ lam ≤ cpfChannelLagrangian μ κ' lam) ↔
    (∀ κ' : Kernel 𝒳 𝒴, [IsMarkovKernel κ'] →
      mutualInfoRV cpfX cpfY (sourceChannelLaw μ κ') ≠ ∞ →
      pfChannelLagrangian μ κ (lam / (lam + 1)) ≤
        pfChannelLagrangian μ κ' (lam / (lam + 1))) := by
  have hpos : 0 < lam + 1 := by linarith
  have hne : lam + 1 ≠ 0 := hpos.ne'
  have heq : ∀ κ₀ : Kernel 𝒳 𝒴, [IsMarkovKernel κ₀] →
      mutualInfoRV cpfX cpfY (sourceChannelLaw μ κ₀) ≠ ∞ →
      cpfChannelLagrangian μ κ₀ lam =
        (lam + 1) * pfChannelLagrangian μ κ₀ (lam / (lam + 1)) := fun κ₀ _ hfin₀ ↦ by
    rw [cpfChannelLagrangian_def, pfChannelLagrangian_def]
    exact cpfLagrangian_eq_mul_pfLagrangian measurable_cpfS.aemeasurable
      measurable_cpfX.aemeasurable measurable_cpfY.aemeasurable
      (condMutualInfoRV_sourceChannelLaw_eq_zero μ κ₀ measurable_id) hfin₀ hne
  constructor <;> intro h κ' _ hfin'
  · have h' := h κ' hfin'
    rw [heq κ hfin, heq κ' hfin'] at h'
    exact le_of_mul_le_mul_left h' hpos
  · have h' := h κ' hfin'
    rw [heq κ hfin, heq κ' hfin']
    exact mul_le_mul_of_nonneg_left h' hpos.le

/-- Finite-alphabet corollary of Proposition 3 (Appendix B-A) requiring no explicit
finiteness guard. -/
theorem isMinimizer_cpfChannelLagrangian_iff_pfChannelLagrangian_of_finite
    [Finite 𝒳] [Finite 𝒴]
    (μ : Measure (𝒮 × 𝒳)) [IsProbabilityMeasure μ] (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ]
    {lam : ℝ} (hlam : 0 ≤ lam) :
    (∀ κ' : Kernel 𝒳 𝒴, [IsMarkovKernel κ'] →
      cpfChannelLagrangian μ κ lam ≤ cpfChannelLagrangian μ κ' lam) ↔
    (∀ κ' : Kernel 𝒳 𝒴, [IsMarkovKernel κ'] →
      pfChannelLagrangian μ κ (lam / (lam + 1)) ≤
        pfChannelLagrangian μ κ' (lam / (lam + 1))) := by
  have hfin : mutualInfoRV cpfX cpfY (sourceChannelLaw μ κ) ≠ ∞ :=
    mutualInfoRV_ne_top_of_fintype cpfX cpfY (sourceChannelLaw μ κ)
  have h := isMinimizer_cpfChannelLagrangian_iff_pfChannelLagrangian μ κ hfin hlam
  constructor
  · intro hC κ' _
    exact h.mp (fun κ' _ _ ↦ hC κ') κ' (mutualInfoRV_ne_top_of_fintype cpfX cpfY _)
  · intro hP κ' _
    exact h.mpr (fun κ' _ _ ↦ hP κ') κ' (mutualInfoRV_ne_top_of_fintype cpfX cpfY _)

end Proposition3

/-! ### Boundary behavior at $\alpha = 0$, $\alpha = 1$, and $\alpha > 1$ -/

section PFBoundaryWitness

/-- At $\alpha = 0$, $\mathcal{L}_{\mathrm{PF}}(\kappa, 0) \ge 0$, and any degenerate constant
kernel `Kernel.const 𝒳 (Measure.dirac y₀)` attains `0` and globally minimizes
$\mathcal{L}_{\mathrm{PF}}(\cdot, 0)$ (Appendix B-A). -/
theorem isMinimizer_pfChannelLagrangian_zero_const {𝒮 𝒳 𝒴 : Type*}
    [MeasurableSpace 𝒮] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (μ : Measure (𝒮 × 𝒳)) [IsProbabilityMeasure μ] (y₀ : 𝒴) :
    let κ₀ : Kernel 𝒳 𝒴 := Kernel.const 𝒳 (Measure.dirac y₀)
    pfChannelLagrangian μ κ₀ 0 = 0 ∧
      ∀ κ : Kernel 𝒳 𝒴, [IsMarkovKernel κ] →
        pfChannelLagrangian μ κ₀ 0 ≤ pfChannelLagrangian μ κ 0 := by
  let κ₀ : Kernel 𝒳 𝒴 := Kernel.const 𝒳 (Measure.dirac y₀)
  have hval : pfChannelLagrangian μ κ₀ 0 = 0 := by
    rw [pfChannelLagrangian_def, pfLagrangian_def,
      mutualInfoRV_cpfS_const_zero μ (Measure.dirac y₀),
      ENNReal.toReal_zero, zero_mul, sub_zero]
  refine ⟨hval, fun κ _ ↦ ?_⟩
  rw [hval, pfChannelLagrangian_def, pfLagrangian_def, zero_mul, sub_zero]
  exact ENNReal.toReal_nonneg

/-- At $\alpha = 1$, under $S \leftrightarrow X \to Y$ and $I_P(X; Y) < \infty$, the PF
Lagrangian equals $-I_P(X; Y \mid S)$ (Appendix B-A, `main.tex:371`). -/
theorem pfLagrangian_one_eq_neg_condMutualInfoRV
    {𝒮 𝒳 𝒴 Ω : Type*}
    [MeasurableSpace 𝒮] [StandardBorelSpace 𝒮] [Nonempty 𝒮]
    [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    [MeasurableSpace Ω]
    {S : Ω → 𝒮} {X : Ω → 𝒳} {Y : Ω → 𝒴} {P : Measure Ω} [IsProbabilityMeasure P]
    (hS : AEMeasurable S P) (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hmarkov : condMutualInfoRV S Y X P = 0) (hfin : mutualInfoRV X Y P ≠ ∞) :
    pfLagrangian S X Y P 1 = -(condMutualInfoRV X Y S P).toReal := by
  have hdiag := toReal_mutualInfoRV_eq_add_condMutualInfoRV_of_markov hS hX hY hmarkov hfin
  rw [pfLagrangian_def, one_mul]
  linarith

private lemma condMutualInfoRV_pair_left_eq_snd {𝒮 𝒳 𝒴 Ω : Type*}
    [MeasurableSpace 𝒮] [StandardBorelSpace 𝒮] [Nonempty 𝒮]
    [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
    [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴] [MeasurableSpace Ω]
    (S : Ω → 𝒮) (U : Ω → 𝒳) (Y : Ω → 𝒴) (P : Measure Ω) [IsFiniteMeasure P]
    (hS : AEMeasurable S P) (hU : AEMeasurable U P) (hY : AEMeasurable Y P) :
    condMutualInfoRV (fun ω ↦ (S ω, U ω)) Y S P = condMutualInfoRV U Y S P := by
  refine le_antisymm ?_ ?_
  · have hle := condMutualInfoRV_comp_left_le hU hY hS
      (f := fun p : 𝒳 × 𝒮 ↦ (p.2, p.1)) measurable_swap
    simpa only [Function.comp_def] using hle
  · have hle := condMutualInfoRV_comp_left_le (hS.prodMk hU) hY hS
      (f := fun p : (𝒮 × 𝒳) × 𝒮 ↦ p.1.2) measurable_fst.snd
    simpa only [Function.comp_def] using hle

private lemma lintegral_condKernel_congr {α β γ : Type*}
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ]
    {ρ₁ ρ₂ : Measure (γ × α × β)} [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂]
    (h : ρ₁ = ρ₂) :
    ∫⁻ z, mutualInfo (ρ₁.condKernel z) ∂ρ₁.fst =
      ∫⁻ z, mutualInfo (ρ₂.condKernel z) ∂ρ₂.fst := by
  subst h; rfl

private lemma condMutualInfoRV_congr_left {α β γ Ω : Type*}
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ] [MeasurableSpace Ω]
    {X X' : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsFiniteMeasure P]
    (h : X =ᵐ[P] X') :
    condMutualInfoRV X Y Z P = condMutualInfoRV X' Y Z P := by
  have hmap : P.map (fun ω ↦ (Z ω, (X ω, Y ω))) = P.map (fun ω ↦ (Z ω, (X' ω, Y ω))) :=
    Measure.map_congr (h.mono fun ω hω ↦ by simp [hω])
  rw [condMutualInfoRV_def, condMutualInfoRV_def]
  exact lintegral_condKernel_congr hmap

private lemma mutualInfoRV_self_bool (f : Bool × Bool → Bool) (hf : Measurable f)
    (hmap : (uniformBoolMeasure.prod uniformBoolMeasure).map f = uniformBoolMeasure) :
    mutualInfoRV f f (uniformBoolMeasure.prod uniformBoolMeasure) =
      ENNReal.ofReal (Real.log 2) := by
  have hdiag : (uniformBoolMeasure.prod uniformBoolMeasure).map (fun p ↦ (f p, f p)) =
      diagonalBoolMeasure := by
    conv_rhs => rw [diagonalBoolMeasure_def, ← hmap, Measure.map_map Measurable.of_discrete hf]
    rfl
  rw [mutualInfoRV_def, hdiag, mutualInfo_diagonalBoolMeasure]

/-- **PF $\alpha = 1$ / $\alpha > 1$ arbitrary leakage witness** (Appendix B-A,
`main.tex:371, 392`):
with $S, U \sim \mathrm{Unif}(\mathrm{Bool})$ independent and $X = (S, U)$, both the completely
private channel $\kappa_{\mathrm{priv}}(s, u) = \delta_{(\mathrm{false}, u)}$ ($I(S; Y) = 0$) and
the maximally leaky identity channel $\kappa_{\mathrm{leak}} = \mathrm{id}$ ($I(S; Y) = \log 2$)
globally minimize $\mathcal{L}_{\mathrm{PF}}(\cdot, 1)$ at value $-\log 2$, for $\alpha > 1$ the
leaky channel strictly beats $\kappa_{\mathrm{priv}}$, whereas for all $\lambda \ge 0$ the CPF
Lagrangian $\mathcal{L}_{\mathrm{CPF}}(\cdot, \lambda)$ strictly prefers $\kappa_{\mathrm{priv}}$.
-/
theorem exists_bool_pfLagrangian_one_arbitrary_leakage :
    ∃ (μ : Measure (Bool × (Bool × Bool))) (_ : IsProbabilityMeasure μ)
      (κPriv κLeak : Kernel (Bool × Bool) (Bool × Bool))
      (_ : IsMarkovKernel κPriv) (_ : IsMarkovKernel κLeak),
      mutualInfoRV cpfS cpfY (sourceChannelLaw μ κPriv) = 0 ∧
      mutualInfoRV cpfS cpfY (sourceChannelLaw μ κLeak) = ENNReal.ofReal (Real.log 2) ∧
      pfChannelLagrangian μ κPriv 1 = -Real.log 2 ∧
      pfChannelLagrangian μ κLeak 1 = -Real.log 2 ∧
      (∀ κ : Kernel (Bool × Bool) (Bool × Bool), [IsMarkovKernel κ] →
        -Real.log 2 ≤ pfChannelLagrangian μ κ 1) ∧
      (∀ alpha : ℝ, 1 < alpha →
        pfChannelLagrangian μ κLeak alpha < pfChannelLagrangian μ κPriv alpha) ∧
      (∀ lam : ℝ, 0 ≤ lam →
        cpfChannelLagrangian μ κPriv lam < cpfChannelLagrangian μ κLeak lam) := by
  let μ₀ : Measure (Bool × Bool) := uniformBoolMeasure.prod uniformBoolMeasure
  let μ : Measure (Bool × (Bool × Bool)) := μ₀.map fun p ↦ (p.1, p)
  have hm0 : Measurable (fun p : Bool × Bool ↦ (p.1, p)) := Measurable.of_discrete
  have hμ_prob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hm0.aemeasurable).mpr inferInstance
  let fPriv : Bool × Bool → Bool × Bool := fun p ↦ (false, p.2)
  let κPriv : Kernel (Bool × Bool) (Bool × Bool) :=
    Kernel.deterministic fPriv Measurable.of_discrete
  let κLeak : Kernel (Bool × Bool) (Bool × Bool) := Kernel.id
  let PPriv := sourceChannelLaw μ κPriv
  let PLeak := sourceChannelLaw μ κLeak
  have hlaw_det : ∀ (g : Bool × Bool → Bool × Bool) (hg : Measurable g),
      sourceChannelLaw μ (Kernel.deterministic g hg) =
        μ₀.map (fun p : Bool × Bool ↦ ((p.1, p), g p)) := fun g hg ↦ by
    let snd₂ : Bool × (Bool × Bool) → Bool × Bool := Prod.snd
    have hsnd₂ : Measurable snd₂ := measurable_snd
    have hcomap : (Kernel.deterministic g hg).comap snd₂ hsnd₂ =
        Kernel.deterministic (g ∘ snd₂) (hg.comp hsnd₂) := by
      ext x s _
      rw [Kernel.comap_apply, Kernel.deterministic_apply hg,
        Kernel.deterministic_apply (hg.comp hsnd₂)]
      rfl
    rw [sourceChannelLaw_def, hcomap, Measure.compProd_deterministic (hg.comp hsnd₂),
      Measure.map_map Measurable.of_discrete hm0]
    rfl
  have hPPriv_eq : PPriv = μ₀.map (fun p : Bool × Bool ↦ ((p.1, p), fPriv p)) :=
    hlaw_det fPriv Measurable.of_discrete
  have hPLeak_eq : PLeak = μ₀.map (fun p : Bool × Bool ↦ ((p.1, p), p)) :=
    hlaw_det id measurable_id
  have hind_fs : (Prod.fst : Bool × Bool → Bool) ⟂ᵢ[μ₀] Prod.snd := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable, Measure.map_fst_prod, Measure.map_snd_prod,
      measure_univ, one_smul]
    exact Measure.map_id
  have hdiag_fst : mutualInfoRV (fun p : Bool × Bool ↦ p.1) (fun p ↦ p.1) μ₀ =
      ENNReal.ofReal (Real.log 2) :=
    mutualInfoRV_self_bool Prod.fst measurable_fst
      (by rw [Measure.map_fst_prod, measure_univ, one_smul])
  have hdiag_snd : mutualInfoRV (fun p : Bool × Bool ↦ p.2) (fun p ↦ p.2) μ₀ =
      ENNReal.ofReal (Real.log 2) :=
    mutualInfoRV_self_bool Prod.snd measurable_snd
      (by rw [Measure.map_snd_prod, measure_univ, one_smul])
  have hpriv_SY : mutualInfoRV cpfS cpfY PPriv = 0 := by
    have hmap : PPriv.map (fun q ↦ (cpfS q, cpfY q)) =
        uniformBoolMeasure.prod (uniformBoolMeasure.map fun b ↦ (false, b)) := by
      rw [hPPriv_eq, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      change μ₀.map (Prod.map id fun b : Bool ↦ (false, b)) = _
      rw [← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id]
    rw [mutualInfoRV_def, hmap, mutualInfo_prod]
  have hpriv_XY : mutualInfoRV cpfX cpfY PPriv = ENNReal.ofReal (Real.log 2) := by
    have hmap : PPriv.map (fun q ↦ (cpfX q, cpfY q)) =
        μ₀.map (fun p : Bool × Bool ↦ (p, fPriv p)) := by
      rw [hPPriv_eq, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      rfl
    rw [mutualInfoRV_def, hmap, ← mutualInfoRV_def]
    have h1 : mutualInfoRV (fun p : Bool × Bool ↦ (p.1, p.2)) fPriv μ₀ =
        mutualInfoRV Prod.snd fPriv μ₀ + condMutualInfoRV Prod.fst fPriv Prod.snd μ₀ :=
      mutualInfoRV_prod_left_eq_add measurable_fst.aemeasurable Measurable.of_discrete.aemeasurable
        measurable_snd.aemeasurable
    have h0 : condMutualInfoRV (Prod.fst : Bool × Bool → Bool) fPriv Prod.snd μ₀ = 0 :=
      condMutualInfoRV_eq_zero_of_indepFun measurable_fst.aemeasurable
        Measurable.of_discrete.aemeasurable measurable_snd.aemeasurable
        (hind_fs.comp (measurable_id (α := Bool))
          ((measurable_const.prodMk measurable_id).prodMk measurable_id))
    have hf : mutualInfoRV (Prod.snd : Bool × Bool → Bool) fPriv μ₀ =
        mutualInfoRV (Prod.snd : Bool × Bool → Bool) Prod.snd μ₀ := by
      refine le_antisymm ?_ ?_
      · exact mutualInfoRV_comp_le (X := Prod.snd) (Y := Prod.snd)
          measurable_snd.aemeasurable measurable_snd.aemeasurable
          measurable_id Measurable.of_discrete
      · exact mutualInfoRV_comp_le (X := Prod.snd) (Y := fPriv)
          measurable_snd.aemeasurable Measurable.of_discrete.aemeasurable
          measurable_id measurable_snd
    change mutualInfoRV (fun p : Bool × Bool ↦ (p.1, p.2)) fPriv μ₀ = _
    rw [h1, h0, add_zero, hf, hdiag_snd]
  have hpriv_XYS : condMutualInfoRV cpfX cpfY cpfS PPriv = ENNReal.ofReal (Real.log 2) := by
    have hd := sourceChannelLaw_cpf_infoDiagram μ κPriv
    change mutualInfoRV cpfX cpfY PPriv =
      mutualInfoRV cpfS cpfY PPriv + condMutualInfoRV cpfX cpfY cpfS PPriv at hd
    rw [hpriv_SY, zero_add] at hd
    exact hd.symm.trans hpriv_XY
  have hleak_SY : mutualInfoRV cpfS cpfY PLeak = ENNReal.ofReal (Real.log 2) := by
    have hmap : PLeak.map (fun q ↦ (cpfS q, cpfY q)) =
        μ₀.map (fun p : Bool × Bool ↦ (p.1, p)) := by
      rw [hPLeak_eq, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      rfl
    rw [mutualInfoRV_def, hmap, ← mutualInfoRV_def]
    have h1 : mutualInfoRV Prod.fst (fun p : Bool × Bool ↦ (p.2, p.1)) μ₀ =
        mutualInfoRV Prod.fst Prod.fst μ₀ + condMutualInfoRV Prod.fst Prod.snd Prod.fst μ₀ :=
      mutualInfoRV_prod_right_eq_add measurable_fst.aemeasurable measurable_snd.aemeasurable
        measurable_fst.aemeasurable
    have h0 : condMutualInfoRV (Prod.fst : Bool × Bool → Bool) Prod.snd Prod.fst μ₀ = 0 := by
      rw [condMutualInfoRV_comm measurable_fst.aemeasurable measurable_snd.aemeasurable
        measurable_fst.aemeasurable]
      exact condMutualInfoRV_eq_zero_of_indepFun measurable_snd.aemeasurable
        measurable_fst.aemeasurable measurable_fst.aemeasurable
        (hind_fs.symm.comp (measurable_id (α := Bool)) (measurable_id.prodMk measurable_id))
    have hsw : mutualInfoRV Prod.fst (fun p : Bool × Bool ↦ (p.2, p.1)) μ₀ =
        mutualInfoRV (Prod.fst : Bool × Bool → Bool) (fun p ↦ p) μ₀ := by
      refine le_antisymm ?_ ?_
      · exact mutualInfoRV_comp_le (X := Prod.fst) (Y := id)
          measurable_fst.aemeasurable measurable_id.aemeasurable
          measurable_id measurable_swap
      · exact mutualInfoRV_comp_le (X := Prod.fst) (Y := fun p : Bool × Bool ↦ (p.2, p.1))
          measurable_fst.aemeasurable Measurable.of_discrete.aemeasurable
          measurable_id measurable_swap
    change mutualInfoRV (Prod.fst : Bool × Bool → Bool) (fun p ↦ p) μ₀ = _
    rw [← hsw, h1, h0, add_zero, hdiag_fst]
  have hleak_XYS : condMutualInfoRV cpfX cpfY cpfS PLeak = ENNReal.ofReal (Real.log 2) := by
    have hmap : condMutualInfoRV cpfX cpfY cpfS PLeak =
        condMutualInfoRV (fun p : Bool × Bool ↦ (p.1, p.2))
          (fun p : Bool × Bool ↦ (p.1, p.2)) Prod.fst μ₀ := by
      rw [condMutualInfoRV_def, condMutualInfoRV_def]
      refine lintegral_condKernel_congr ?_
      rw [hPLeak_eq, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      rfl
    rw [hmap, condMutualInfoRV_pair_left_eq_snd _ _ _ _ measurable_fst.aemeasurable
      measurable_snd.aemeasurable Measurable.of_discrete.aemeasurable,
      condMutualInfoRV_comm measurable_snd.aemeasurable Measurable.of_discrete.aemeasurable
        measurable_fst.aemeasurable,
      condMutualInfoRV_pair_left_eq_snd _ _ _ _ measurable_fst.aemeasurable
        measurable_snd.aemeasurable measurable_snd.aemeasurable]
    have h1 : mutualInfoRV Prod.snd (fun p : Bool × Bool ↦ (p.2, p.1)) μ₀ =
        mutualInfoRV Prod.snd Prod.fst μ₀ + condMutualInfoRV Prod.snd Prod.snd Prod.fst μ₀ :=
      mutualInfoRV_prod_right_eq_add measurable_snd.aemeasurable measurable_snd.aemeasurable
        measurable_fst.aemeasurable
    have h2 : mutualInfoRV Prod.snd (fun p : Bool × Bool ↦ (p.1, p.2)) μ₀ =
        mutualInfoRV Prod.snd Prod.snd μ₀ + condMutualInfoRV Prod.snd Prod.fst Prod.snd μ₀ :=
      mutualInfoRV_prod_right_eq_add measurable_snd.aemeasurable measurable_fst.aemeasurable
        measurable_snd.aemeasurable
    have hind_sf : (Prod.snd : Bool × Bool → Bool) ⟂ᵢ[μ₀] Prod.fst := hind_fs.symm
    have h0sf : mutualInfoRV (Prod.snd : Bool × Bool → Bool) Prod.fst μ₀ = 0 :=
      (mutualInfoRV_eq_zero_iff_indepFun measurable_snd.aemeasurable
        measurable_fst.aemeasurable).mpr hind_sf
    have h0c : condMutualInfoRV (Prod.snd : Bool × Bool → Bool) Prod.fst Prod.snd μ₀ = 0 := by
      rw [condMutualInfoRV_comm measurable_snd.aemeasurable measurable_fst.aemeasurable
        measurable_snd.aemeasurable]
      exact condMutualInfoRV_eq_zero_of_indepFun measurable_fst.aemeasurable
        measurable_snd.aemeasurable measurable_snd.aemeasurable
        (hind_fs.comp (measurable_id (α := Bool)) (measurable_id.prodMk measurable_id))
    have hsw : mutualInfoRV Prod.snd (fun p : Bool × Bool ↦ (p.2, p.1)) μ₀ =
        mutualInfoRV Prod.snd (fun p : Bool × Bool ↦ (p.1, p.2)) μ₀ := by
      refine le_antisymm ?_ ?_
      · exact mutualInfoRV_comp_le (X := Prod.snd) (Y := fun p : Bool × Bool ↦ (p.1, p.2))
          measurable_snd.aemeasurable Measurable.of_discrete.aemeasurable
          measurable_id measurable_swap
      · exact mutualInfoRV_comp_le (X := Prod.snd) (Y := fun p : Bool × Bool ↦ (p.2, p.1))
          measurable_snd.aemeasurable Measurable.of_discrete.aemeasurable
          measurable_id measurable_swap
    rw [hsw, h2, h0c, add_zero, h0sf, zero_add] at h1
    exact h1.symm.trans hdiag_snd
  have hleak_XY : mutualInfoRV cpfX cpfY PLeak = ENNReal.ofReal (2 * Real.log 2) := by
    have hd := sourceChannelLaw_cpf_infoDiagram μ κLeak
    change mutualInfoRV cpfX cpfY PLeak =
      mutualInfoRV cpfS cpfY PLeak + condMutualInfoRV cpfX cpfY cpfS PLeak at hd
    rw [hd, hleak_SY, hleak_XYS, ← ENNReal.ofReal_add (Real.log_nonneg one_le_two)
      (Real.log_nonneg one_le_two), ← two_mul]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpriv_toReal : (condMutualInfoRV cpfX cpfY cpfS PPriv).toReal = Real.log 2 := by
    rw [hpriv_XYS, ENNReal.toReal_ofReal hlog2_pos.le]
  have hleak_toReal : (condMutualInfoRV cpfX cpfY cpfS PLeak).toReal = Real.log 2 := by
    rw [hleak_XYS, ENNReal.toReal_ofReal hlog2_pos.le]
  have hpriv_XY_toReal : (mutualInfoRV cpfX cpfY PPriv).toReal = Real.log 2 := by
    rw [hpriv_XY, ENNReal.toReal_ofReal hlog2_pos.le]
  have hleak_SY_toReal : (mutualInfoRV cpfS cpfY PLeak).toReal = Real.log 2 := by
    rw [hleak_SY, ENNReal.toReal_ofReal hlog2_pos.le]
  have hleak_XY_toReal : (mutualInfoRV cpfX cpfY PLeak).toReal = 2 * Real.log 2 := by
    rw [hleak_XY, ENNReal.toReal_ofReal (by linarith)]
  refine ⟨μ, hμ_prob, κPriv, κLeak, inferInstance, inferInstance, hpriv_SY, hleak_SY, ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [pfChannelLagrangian_def, pfLagrangian_def]
    change (mutualInfoRV cpfS cpfY PPriv).toReal - 1 * (mutualInfoRV cpfX cpfY PPriv).toReal = _
    rw [hpriv_SY, ENNReal.toReal_zero, hpriv_XY_toReal]; ring
  · rw [pfChannelLagrangian_def, pfLagrangian_def]
    change (mutualInfoRV cpfS cpfY PLeak).toReal - 1 * (mutualInfoRV cpfX cpfY PLeak).toReal = _
    rw [hleak_SY_toReal, hleak_XY_toReal]; ring
  · intro κ _
    let P := sourceChannelLaw μ κ
    have hfin : mutualInfoRV cpfX cpfY P ≠ ∞ := mutualInfoRV_ne_top_of_fintype cpfX cpfY P
    rw [pfChannelLagrangian_def]
    change pfLagrangian cpfS cpfX cpfY P 1 ≥ -Real.log 2
    rw [pfLagrangian_one_eq_neg_condMutualInfoRV measurable_cpfS.aemeasurable
      measurable_cpfX.aemeasurable measurable_cpfY.aemeasurable
      (condMutualInfoRV_sourceChannelLaw_eq_zero μ κ measurable_id) hfin]
    have hae : cpfX =ᵐ[P] fun q ↦ (cpfS q, (cpfX q).2) := by
      have hnull : P {q | q.1.2 ≠ (q.1.1, q.1.2.2)} = 0 := by
        dsimp only [P]
        rw [sourceChannelLaw_def, Measure.compProd_apply MeasurableSet.of_discrete]
        refine (lintegral_eq_zero_iff' (Kernel.measurable_kernel_prodMk_left
          MeasurableSet.of_discrete).aemeasurable).mpr ?_
        have hμ_null : μ {p | p.2 ≠ (p.1, p.2.2)} = 0 := by
          rw [Measure.map_apply hm0 MeasurableSet.of_discrete]
          have hpre : (fun p : Bool × Bool ↦ (p.1, p)) ⁻¹' {p | p.2 ≠ (p.1, p.2.2)} = ∅ := by
            ext ⟨a, b⟩; simp [Prod.ext_iff]
          rw [hpre, measure_empty]
        filter_upwards [ae_iff.mpr hμ_null] with p hp
        have hp' : p.2 = (p.1, p.2.2) := by simpa using hp
        have hset : Prod.mk p ⁻¹' {q : (Bool × (Bool × Bool)) × (Bool × Bool) |
            q.1.2 ≠ (q.1.1, q.1.2.2)} = ∅ := by
          ext y
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
            not_not]
          exact hp'
        rw [hset, measure_empty]
        rfl
      exact ae_iff.mpr hnull
    have hU : AEMeasurable (fun q : (Bool × (Bool × Bool)) × (Bool × Bool) ↦ (cpfX q).2) P :=
      Measurable.of_discrete.aemeasurable
    have hcond_eq : condMutualInfoRV cpfX cpfY cpfS P =
        condMutualInfoRV (fun q ↦ (cpfX q).2) cpfY cpfS P := by
      rw [condMutualInfoRV_congr_left hae]
      exact condMutualInfoRV_pair_left_eq_snd cpfS _ cpfY P measurable_cpfS.aemeasurable
        hU measurable_cpfY.aemeasurable
    have hbound := toReal_condMutualInfoRV_le_shannonEntropyRVReal hU
      measurable_cpfY.aemeasurable measurable_cpfS.aemeasurable
    have hent : shannonEntropyRVReal (fun q ↦ (cpfX q).2) P ≤ Real.log 2 := by
      have hcard := shannonEntropyReal_le_log_card
        (P.map fun q : (Bool × (Bool × Bool)) × (Bool × Bool) ↦ (cpfX q).2)
      simp only [Fintype.card_bool, Nat.cast_ofNat] at hcard
      rw [shannonEntropyRVReal_def]
      exact hcard
    rw [hcond_eq]
    linarith
  · intro alpha ha
    rw [pfChannelLagrangian_def, pfLagrangian_def, pfChannelLagrangian_def, pfLagrangian_def]
    change (mutualInfoRV cpfS cpfY PLeak).toReal - alpha * (mutualInfoRV cpfX cpfY PLeak).toReal <
      (mutualInfoRV cpfS cpfY PPriv).toReal - alpha * (mutualInfoRV cpfX cpfY PPriv).toReal
    rw [hleak_SY_toReal, hleak_XY_toReal, hpriv_SY, ENNReal.toReal_zero, hpriv_XY_toReal]
    nlinarith
  · intro lam _
    rw [cpfChannelLagrangian_def, cpfLagrangian_def, cpfChannelLagrangian_def, cpfLagrangian_def]
    change (mutualInfoRV cpfS cpfY PPriv).toReal -
        lam * (condMutualInfoRV cpfX cpfY cpfS PPriv).toReal <
      (mutualInfoRV cpfS cpfY PLeak).toReal - lam * (condMutualInfoRV cpfX cpfY cpfS PLeak).toReal
    rw [hpriv_SY, ENNReal.toReal_zero, hpriv_toReal, hleak_SY_toReal, hleak_toReal]
    linarith

end PFBoundaryWitness

end Papers.arxiv_2006_06332
end
