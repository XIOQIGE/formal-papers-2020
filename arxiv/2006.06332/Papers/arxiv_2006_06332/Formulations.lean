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

public import PaperLib.InformationTheory.KullbackLeibler.KernelConvexity
public import PaperLib.InformationTheory.Entropy.Conditional

import Mathlib.Tactic.Linarith

/-!
# Conditional Privacy Funnel, Conditional Fairness Bottleneck, and Lagrangians

Formalizes the CPF and CFB problem formulations, Figure 1 information diagrams, Lagrangians,
degenerate $\lambda = 0$ minimizers, and Propositions 1 and 2 of Rodríguez-Gálvez, Thobaben, and
Skoglund (`arXiv:2006.06332`, Sections II-A–II-B and Appendix B-B).

## Main declarations

* `Papers.arxiv_2006_06332.IsCPFFeasible`, `Papers.arxiv_2006_06332.IsCPFMinimizer`,
  `Papers.arxiv_2006_06332.IsCFBFeasible`, `Papers.arxiv_2006_06332.IsCFBMinimizer`:
  constrained optimization problems for the CPF and CFB over Markov kernels `Kernel 𝒳 𝒴`.
* `Papers.arxiv_2006_06332.mutualInfoRV_eq_add_condMutualInfoRV_of_markov`,
  `Papers.arxiv_2006_06332.mutualInfoRV_ne_top_iff_cpf_of_markov`,
  `Papers.arxiv_2006_06332.mutualInfoRV_eq_add_condMutualInfoRV_cfb_of_markov`:
  exact Figure 1 information-diagram decompositions and finiteness equivalence in `ℝ≥0∞` and `ℝ`.
* `Papers.arxiv_2006_06332.cpfLagrangian`, `Papers.arxiv_2006_06332.cpfAltLagrangian`,
  `Papers.arxiv_2006_06332.cfbLagrangian`, `Papers.arxiv_2006_06332.cfbAltLagrangian`,
  and channel specializations via `PaperLib.InformationTheory.sourceChannelLaw`.
* `Papers.arxiv_2006_06332.cpfLagrangian_eq_cpfAltLagrangian`,
  `Papers.arxiv_2006_06332.isMinimizer_cpfChannelLagrangian_iff`:
  equivalence of $\mathcal{L}_{\mathrm{CPF}}(\cdot, \lambda)$ and
  $\mathcal{J}_{\mathrm{CPF}}(\cdot, \lambda + 1)$ (Proposition 1).
* `Papers.arxiv_2006_06332.cfbLagrangian_eq_cfbAltLagrangian`,
  `Papers.arxiv_2006_06332.isMinimizer_cfbChannelLagrangian_iff`:
  equivalence of $\mathcal{L}_{\mathrm{CFB}}(\cdot, \lambda)$ and
  $\mathcal{J}_{\mathrm{CFB}}(\cdot, \lambda + 1)$ under $(S, T) \leftrightarrow X \to Y$
  (Proposition 2).
* `Papers.arxiv_2006_06332.isMinimizer_cpfChannelLagrangian_zero_const`,
  `Papers.arxiv_2006_06332.isMinimizer_cfbChannelLagrangian_zero_const`:
  degenerate constant minimizers at $\lambda = 0$.

## Source correspondence

* `main.tex` (`arXiv:2006.06332`, 2021-09-06 revision):
  - Section II-A.1, Eq. (1) (L77–80) and Figure 1(a) (L98–104).
  - Section II-A.2, Eq. (2) (L90–93) and Figure 1(b) (L98–104).
  - Section II-B (L109–118, Footnote 1), Proposition 1 / Eq. (3) (L121–128, proof in
    Appendix B-B, L397–409), Proposition 2 / Eq. (4) (L130–137, proof in Appendix B-B,
    L411–425).

## Formalization notes

* Section II-A.2 (`main.tex:87`) and the Appendix B-B proof of Proposition 2 (`main.tex:424`)
  state pairwise Markov chains $S \leftrightarrow X \to Y$ and $T \leftrightarrow X \to Y$,
  whereas the proof step uses the joint Markov chain $(S, T) \leftrightarrow X \to Y$ (which
  `sourceChannelLaw` satisfies automatically); the general RV theorem here uses
  $(S, T) \leftrightarrow X \to Y$, and the pairwise counterexample and sharp equivalence are
  formalized in `Papers.arxiv_2006_06332.Errata` (see `README.md`, Formalization Note 1).
-/

public section

noncomputable section

open PaperLib.InformationTheory InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

namespace Papers.arxiv_2006_06332

/-! ### Channel coordinate projections for CPF and CFB source–channel laws -/

section Coordinates

variable {𝒮 𝒯 𝒳 𝒴 : Type*}

/-- Sensitive attribute projection $S$ on the CPF/PF sample space `(𝒮 × 𝒳) × 𝒴`. -/
@[expose] def cpfS (q : (𝒮 × 𝒳) × 𝒴) : 𝒮 := q.1.1

/-- Input data projection $X$ on the CPF/PF sample space `(𝒮 × 𝒳) × 𝒴`. -/
@[expose] def cpfX (q : (𝒮 × 𝒳) × 𝒴) : 𝒳 := q.1.2

/-- Representation projection $Y$ on the CPF/PF sample space `(𝒮 × 𝒳) × 𝒴`. -/
@[expose] def cpfY (q : (𝒮 × 𝒳) × 𝒴) : 𝒴 := q.2

/-- Sensitive attribute projection $S$ on the CFB sample space `((𝒮 × 𝒯) × 𝒳) × 𝒴`. -/
@[expose] def cfbS (q : ((𝒮 × 𝒯) × 𝒳) × 𝒴) : 𝒮 := q.1.1.1

/-- Target task projection $T$ on the CFB sample space `((𝒮 × 𝒯) × 𝒳) × 𝒴`. -/
@[expose] def cfbT (q : ((𝒮 × 𝒯) × 𝒳) × 𝒴) : 𝒯 := q.1.1.2

/-- Input data projection $X$ on the CFB sample space `((𝒮 × 𝒯) × 𝒳) × 𝒴`. -/
@[expose] def cfbX (q : ((𝒮 × 𝒯) × 𝒳) × 𝒴) : 𝒳 := q.1.2

/-- Representation projection $Y$ on the CFB sample space `((𝒮 × 𝒯) × 𝒳) × 𝒴`. -/
@[expose] def cfbY (q : ((𝒮 × 𝒯) × 𝒳) × 𝒴) : 𝒴 := q.2

/-- Joint `(S, T)` projection on the CFB sample space `((𝒮 × 𝒯) × 𝒳) × 𝒴`. -/
@[expose] def cfbST (q : ((𝒮 × 𝒯) × 𝒳) × 𝒴) : 𝒮 × 𝒯 := q.1.1

@[simp] theorem cpfS_apply (q : (𝒮 × 𝒳) × 𝒴) : cpfS q = q.1.1 := rfl
@[simp] theorem cpfX_apply (q : (𝒮 × 𝒳) × 𝒴) : cpfX q = q.1.2 := rfl
@[simp] theorem cpfY_apply (q : (𝒮 × 𝒳) × 𝒴) : cpfY q = q.2 := rfl
@[simp] theorem cfbS_apply (q : ((𝒮 × 𝒯) × 𝒳) × 𝒴) : cfbS q = q.1.1.1 := rfl
@[simp] theorem cfbT_apply (q : ((𝒮 × 𝒯) × 𝒳) × 𝒴) : cfbT q = q.1.1.2 := rfl
@[simp] theorem cfbX_apply (q : ((𝒮 × 𝒯) × 𝒳) × 𝒴) : cfbX q = q.1.2 := rfl
@[simp] theorem cfbY_apply (q : ((𝒮 × 𝒯) × 𝒳) × 𝒴) : cfbY q = q.2 := rfl
@[simp] theorem cfbST_apply (q : ((𝒮 × 𝒯) × 𝒳) × 𝒴) : cfbST q = q.1.1 := rfl

section Measurability

variable [MeasurableSpace 𝒮] [MeasurableSpace 𝒯] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]

theorem measurable_cpfS : Measurable (cpfS : (𝒮 × 𝒳) × 𝒴 → 𝒮) := measurable_fst.fst
theorem measurable_cpfX : Measurable (cpfX : (𝒮 × 𝒳) × 𝒴 → 𝒳) := measurable_fst.snd
theorem measurable_cpfY : Measurable (cpfY : (𝒮 × 𝒳) × 𝒴 → 𝒴) := measurable_snd
theorem measurable_cfbS : Measurable (cfbS : ((𝒮 × 𝒯) × 𝒳) × 𝒴 → 𝒮) :=
  measurable_fst.fst.fst
theorem measurable_cfbT : Measurable (cfbT : ((𝒮 × 𝒯) × 𝒳) × 𝒴 → 𝒯) :=
  measurable_fst.fst.snd
theorem measurable_cfbX : Measurable (cfbX : ((𝒮 × 𝒯) × 𝒳) × 𝒴 → 𝒳) :=
  measurable_fst.snd
theorem measurable_cfbY : Measurable (cfbY : ((𝒮 × 𝒯) × 𝒳) × 𝒴 → 𝒴) := measurable_snd
theorem measurable_cfbST : Measurable (cfbST : ((𝒮 × 𝒯) × 𝒳) × 𝒴 → 𝒮 × 𝒯) :=
  measurable_fst.fst

end Measurability

end Coordinates

/-! ### Information diagram decompositions (Figure 1) -/

section InformationDiagrams

private lemma mutualInfoRV_prod_swap_left {α β γ Ω : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace Ω]
    {A : Ω → α} {B : Ω → β} {C : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hA : AEMeasurable A P) (hB : AEMeasurable B P) (hC : AEMeasurable C P) :
    mutualInfoRV (fun ω ↦ (A ω, B ω)) C P = mutualInfoRV (fun ω ↦ (B ω, A ω)) C P := by
  refine le_antisymm ?_ ?_
  · exact mutualInfoRV_comp_le (X := fun ω ↦ (B ω, A ω)) (Y := C) (P := P)
      (hB.prodMk hA) hC measurable_swap measurable_id
  · exact mutualInfoRV_comp_le (X := fun ω ↦ (A ω, B ω)) (Y := C) (P := P)
      (hA.prodMk hB) hC measurable_swap measurable_id

variable {𝒮 𝒯 𝒳 𝒴 Ω : Type*}
  [MeasurableSpace 𝒮] [StandardBorelSpace 𝒮] [Nonempty 𝒮]
  [MeasurableSpace 𝒯] [StandardBorelSpace 𝒯] [Nonempty 𝒯]
  [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
  [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
  [MeasurableSpace Ω]

/-- **Figure 1(a) CPF information diagram identity** in `[0, ∞]`: under the Markov chain
$S \leftrightarrow X \leftrightarrow Y$ (expressed as $I_P(S; Y \mid X) = 0$),
$I_P(X; Y) = I_P(S; Y) + I_P(X; Y \mid S)$. -/
theorem mutualInfoRV_eq_add_condMutualInfoRV_of_markov
    {S : Ω → 𝒮} {X : Ω → 𝒳} {Y : Ω → 𝒴} {P : Measure Ω} [IsProbabilityMeasure P]
    (hS : AEMeasurable S P) (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hmarkov : condMutualInfoRV S Y X P = 0) :
    mutualInfoRV X Y P = mutualInfoRV S Y P + condMutualInfoRV X Y S P := by
  have h1 : mutualInfoRV (fun ω ↦ (S ω, X ω)) Y P =
      mutualInfoRV X Y P + condMutualInfoRV S Y X P :=
    mutualInfoRV_prod_left_eq_add hS hY hX
  have h2 : mutualInfoRV (fun ω ↦ (X ω, S ω)) Y P =
      mutualInfoRV S Y P + condMutualInfoRV X Y S P :=
    mutualInfoRV_prod_left_eq_add hX hY hS
  rw [hmarkov, add_zero] at h1
  rw [← h1, mutualInfoRV_prod_swap_left hS hX hY, h2]

/-- Real-valued **Figure 1(a) CPF information diagram identity** under finite mutual information
$I_P(X; Y) < \infty$. -/
theorem toReal_mutualInfoRV_eq_add_condMutualInfoRV_of_markov
    {S : Ω → 𝒮} {X : Ω → 𝒳} {Y : Ω → 𝒴} {P : Measure Ω} [IsProbabilityMeasure P]
    (hS : AEMeasurable S P) (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hmarkov : condMutualInfoRV S Y X P = 0) (hfin : mutualInfoRV X Y P ≠ ∞) :
    (mutualInfoRV X Y P).toReal =
      (mutualInfoRV S Y P).toReal + (condMutualInfoRV X Y S P).toReal := by
  have heq := mutualInfoRV_eq_add_condMutualInfoRV_of_markov hS hX hY hmarkov
  rw [heq] at hfin ⊢
  obtain ⟨hSY_fin, hXYS_fin⟩ := ENNReal.add_ne_top.mp hfin
  exact ENNReal.toReal_add hSY_fin hXYS_fin

/-- Finiteness decomposition for the CPF information diagram: under $S \leftrightarrow X \to Y$,
$I_P(X; Y) < \infty$ iff both $I_P(S; Y) < \infty$ and $I_P(X; Y \mid S) < \infty$. -/
theorem mutualInfoRV_ne_top_iff_cpf_of_markov
    {S : Ω → 𝒮} {X : Ω → 𝒳} {Y : Ω → 𝒴} {P : Measure Ω} [IsProbabilityMeasure P]
    (hS : AEMeasurable S P) (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hmarkov : condMutualInfoRV S Y X P = 0) :
    mutualInfoRV X Y P ≠ ∞ ↔
      mutualInfoRV S Y P ≠ ∞ ∧ condMutualInfoRV X Y S P ≠ ∞ := by
  rw [mutualInfoRV_eq_add_condMutualInfoRV_of_markov hS hX hY hmarkov, ENNReal.add_ne_top]

/-- **Figure 1(b) CFB information diagram identity** in `[0, ∞]`: under the joint Markov chain
$(S, T) \leftrightarrow X \to Y$ (expressed as $I_P((S, T); Y \mid X) = 0$),
$I_P(X; Y) = I_P(S; Y) + I_P(T; Y \mid S) + I_P(X; Y \mid S, T)$. -/
theorem mutualInfoRV_eq_add_condMutualInfoRV_cfb_of_markov
    {S : Ω → 𝒮} {T : Ω → 𝒯} {X : Ω → 𝒳} {Y : Ω → 𝒴} {P : Measure Ω} [IsProbabilityMeasure P]
    (hS : AEMeasurable S P) (hT : AEMeasurable T P) (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hmarkov : condMutualInfoRV (fun ω ↦ (S ω, T ω)) Y X P = 0) :
    mutualInfoRV X Y P =
      mutualInfoRV S Y P + condMutualInfoRV T Y S P +
        condMutualInfoRV X Y (fun ω ↦ (S ω, T ω)) P := by
  have hST := hS.prodMk hT
  have h1 : mutualInfoRV (fun ω ↦ ((S ω, T ω), X ω)) Y P =
      mutualInfoRV X Y P + condMutualInfoRV (fun ω ↦ (S ω, T ω)) Y X P :=
    mutualInfoRV_prod_left_eq_add hST hY hX
  have h2 : mutualInfoRV (fun ω ↦ (X ω, (S ω, T ω))) Y P =
      mutualInfoRV (fun ω ↦ (S ω, T ω)) Y P + condMutualInfoRV X Y (fun ω ↦ (S ω, T ω)) P :=
    mutualInfoRV_prod_left_eq_add hX hY hST
  have h3 : mutualInfoRV (fun ω ↦ (T ω, S ω)) Y P =
      mutualInfoRV S Y P + condMutualInfoRV T Y S P :=
    mutualInfoRV_prod_left_eq_add hT hY hS
  rw [hmarkov, add_zero] at h1
  rw [← h1, mutualInfoRV_prod_swap_left hST hX hY, h2, mutualInfoRV_prod_swap_left hS hT hY, h3]

/-- Real-valued **Figure 1(b) CFB information diagram identity** under finite $I_P(X; Y) < \infty$.
-/
theorem toReal_mutualInfoRV_eq_add_condMutualInfoRV_cfb_of_markov
    {S : Ω → 𝒮} {T : Ω → 𝒯} {X : Ω → 𝒳} {Y : Ω → 𝒴} {P : Measure Ω} [IsProbabilityMeasure P]
    (hS : AEMeasurable S P) (hT : AEMeasurable T P) (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hmarkov : condMutualInfoRV (fun ω ↦ (S ω, T ω)) Y X P = 0)
    (hfin : mutualInfoRV X Y P ≠ ∞) :
    (mutualInfoRV X Y P).toReal =
      (mutualInfoRV S Y P).toReal + (condMutualInfoRV T Y S P).toReal +
        (condMutualInfoRV X Y (fun ω ↦ (S ω, T ω)) P).toReal := by
  have heq := mutualInfoRV_eq_add_condMutualInfoRV_cfb_of_markov hS hT hX hY hmarkov
  rw [heq] at hfin ⊢
  obtain ⟨h12, h3⟩ := ENNReal.add_ne_top.mp hfin
  obtain ⟨h1, h2⟩ := ENNReal.add_ne_top.mp h12
  rw [ENNReal.toReal_add h12 h3, ENNReal.toReal_add h1 h2]

/-- Finiteness decomposition for the CFB information diagram under $(S, T) \leftrightarrow X \to Y$.
-/
theorem mutualInfoRV_ne_top_iff_cfb_of_markov
    {S : Ω → 𝒮} {T : Ω → 𝒯} {X : Ω → 𝒳} {Y : Ω → 𝒴} {P : Measure Ω} [IsProbabilityMeasure P]
    (hS : AEMeasurable S P) (hT : AEMeasurable T P) (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hmarkov : condMutualInfoRV (fun ω ↦ (S ω, T ω)) Y X P = 0) :
    mutualInfoRV X Y P ≠ ∞ ↔
      mutualInfoRV S Y P ≠ ∞ ∧ condMutualInfoRV T Y S P ≠ ∞ ∧
        condMutualInfoRV X Y (fun ω ↦ (S ω, T ω)) P ≠ ∞ := by
  rw [mutualInfoRV_eq_add_condMutualInfoRV_cfb_of_markov hS hT hX hY hmarkov,
    ENNReal.add_ne_top, ENNReal.add_ne_top, and_assoc]

/-- Automatic CPF information-diagram decomposition for `sourceChannelLaw μ κ`. -/
theorem sourceChannelLaw_cpf_infoDiagram
    (μ : Measure (𝒮 × 𝒳)) [IsProbabilityMeasure μ] (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] :
    mutualInfoRV cpfX cpfY (sourceChannelLaw μ κ) =
      mutualInfoRV cpfS cpfY (sourceChannelLaw μ κ) +
        condMutualInfoRV cpfX cpfY cpfS (sourceChannelLaw μ κ) :=
  mutualInfoRV_eq_add_condMutualInfoRV_of_markov measurable_cpfS.aemeasurable
    measurable_cpfX.aemeasurable measurable_cpfY.aemeasurable
    (condMutualInfoRV_sourceChannelLaw_eq_zero μ κ measurable_id)

/-- Automatic CFB information-diagram decomposition for `sourceChannelLaw μ κ`. -/
theorem sourceChannelLaw_cfb_infoDiagram
    (μ : Measure ((𝒮 × 𝒯) × 𝒳)) [IsProbabilityMeasure μ] (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] :
    mutualInfoRV cfbX cfbY (sourceChannelLaw μ κ) =
      mutualInfoRV cfbS cfbY (sourceChannelLaw μ κ) +
        condMutualInfoRV cfbT cfbY cfbS (sourceChannelLaw μ κ) +
        condMutualInfoRV cfbX cfbY cfbST (sourceChannelLaw μ κ) :=
  mutualInfoRV_eq_add_condMutualInfoRV_cfb_of_markov measurable_cfbS.aemeasurable
    measurable_cfbT.aemeasurable measurable_cfbX.aemeasurable measurable_cfbY.aemeasurable
    (condMutualInfoRV_sourceChannelLaw_eq_zero μ κ measurable_id)

end InformationDiagrams

/-! ### Constrained optimization formulations (CPF and CFB) -/

section ConstrainedProblems

section CPFProblems

variable {𝒮 𝒳 𝒴 : Type*}
  [MeasurableSpace 𝒮]
  [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
  [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]

/-- Feasibility predicate for the **conditional privacy funnel (CPF)** (Eq. 1): under a Markov
kernel `κ`, $I(X; Y \mid S) \ge r$ under `sourceChannelLaw μ κ`. -/
def IsCPFFeasible (μ : Measure (𝒮 × 𝒳)) [IsFiniteMeasure μ] (r : ℝ) (κ : Kernel 𝒳 𝒴)
    [IsMarkovKernel κ] : Prop :=
  ENNReal.ofReal r ≤ condMutualInfoRV cpfX cpfY cpfS (sourceChannelLaw μ κ)

/-- Optimality predicate for the **conditional privacy funnel (CPF)** (Eq. 1): `κ` is feasible
and minimizes $I(S; Y)$ among all CPF-feasible Markov kernels. -/
def IsCPFMinimizer (μ : Measure (𝒮 × 𝒳)) [IsFiniteMeasure μ] (r : ℝ) (κ : Kernel 𝒳 𝒴)
    [IsMarkovKernel κ] : Prop :=
  IsCPFFeasible μ r κ ∧
    ∀ (κ' : Kernel 𝒳 𝒴) [IsMarkovKernel κ'], IsCPFFeasible μ r κ' →
      mutualInfoRV cpfS cpfY (sourceChannelLaw μ κ) ≤
        mutualInfoRV cpfS cpfY (sourceChannelLaw μ κ')

theorem isCPFFeasible_def (μ : Measure (𝒮 × 𝒳)) [IsFiniteMeasure μ] (r : ℝ) (κ : Kernel 𝒳 𝒴)
    [IsMarkovKernel κ] :
    IsCPFFeasible μ r κ ↔
      ENNReal.ofReal r ≤ condMutualInfoRV cpfX cpfY cpfS (sourceChannelLaw μ κ) := by
  rfl

/-- Real-valued equivalence for `IsCPFFeasible` when conditional mutual information is finite. -/
theorem isCPFFeasible_iff_toReal {μ : Measure (𝒮 × 𝒳)} [IsFiniteMeasure μ] {r : ℝ}
    {κ : Kernel 𝒳 𝒴} [IsMarkovKernel κ]
    (hfin : condMutualInfoRV cpfX cpfY cpfS (sourceChannelLaw μ κ) ≠ ∞) :
    IsCPFFeasible μ r κ ↔
      r ≤ (condMutualInfoRV cpfX cpfY cpfS (sourceChannelLaw μ κ)).toReal := by
  rw [isCPFFeasible_def, ENNReal.ofReal_le_iff_le_toReal hfin]

end CPFProblems

section CFBProblems

variable {𝒮 𝒯 𝒳 𝒴 : Type*}
  [MeasurableSpace 𝒮]
  [MeasurableSpace 𝒯] [StandardBorelSpace 𝒯] [Nonempty 𝒯]
  [MeasurableSpace 𝒳]
  [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]

/-- Feasibility predicate for the **conditional fairness bottleneck (CFB)** (Eq. 2): under a
Markov kernel `κ`, $I(T; Y \mid S) \ge r$ under `sourceChannelLaw μ κ`. -/
def IsCFBFeasible (μ : Measure ((𝒮 × 𝒯) × 𝒳)) [IsFiniteMeasure μ] (r : ℝ) (κ : Kernel 𝒳 𝒴)
    [IsMarkovKernel κ] : Prop :=
  ENNReal.ofReal r ≤ condMutualInfoRV cfbT cfbY cfbS (sourceChannelLaw μ κ)

theorem isCFBFeasible_def (μ : Measure ((𝒮 × 𝒯) × 𝒳)) [IsFiniteMeasure μ] (r : ℝ)
    (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] :
    IsCFBFeasible μ r κ ↔
      ENNReal.ofReal r ≤ condMutualInfoRV cfbT cfbY cfbS (sourceChannelLaw μ κ) := by
  rfl

/-- Real-valued equivalence for `IsCFBFeasible` when conditional mutual information is finite. -/
theorem isCFBFeasible_iff_toReal {μ : Measure ((𝒮 × 𝒯) × 𝒳)} [IsFiniteMeasure μ] {r : ℝ}
    {κ : Kernel 𝒳 𝒴} [IsMarkovKernel κ]
    (hfin : condMutualInfoRV cfbT cfbY cfbS (sourceChannelLaw μ κ) ≠ ∞) :
    IsCFBFeasible μ r κ ↔
      r ≤ (condMutualInfoRV cfbT cfbY cfbS (sourceChannelLaw μ κ)).toReal := by
  rw [isCFBFeasible_def, ENNReal.ofReal_le_iff_le_toReal hfin]

/-- Optimality predicate for the **conditional fairness bottleneck (CFB)** (Eq. 2): `κ` is
feasible and minimizes $I(S; Y) + I(X; Y \mid S, T)$ among all CFB-feasible Markov kernels. -/
def IsCFBMinimizer [StandardBorelSpace 𝒳] [Nonempty 𝒳]
    (μ : Measure ((𝒮 × 𝒯) × 𝒳)) [IsFiniteMeasure μ] (r : ℝ) (κ : Kernel 𝒳 𝒴)
    [IsMarkovKernel κ] : Prop :=
  IsCFBFeasible μ r κ ∧
    ∀ (κ' : Kernel 𝒳 𝒴) [IsMarkovKernel κ'], IsCFBFeasible μ r κ' →
      mutualInfoRV cfbS cfbY (sourceChannelLaw μ κ) +
          condMutualInfoRV cfbX cfbY cfbST (sourceChannelLaw μ κ) ≤
        mutualInfoRV cfbS cfbY (sourceChannelLaw μ κ') +
          condMutualInfoRV cfbX cfbY cfbST (sourceChannelLaw μ κ')

end CFBProblems

end ConstrainedProblems

/-! ### Lagrangians and Equivalences (Propositions 1 and 2) -/

section Lagrangians

section CPFLagrangians

variable {𝒮 𝒳 𝒴 Ω : Type*}
  [MeasurableSpace 𝒮]
  [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
  [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
  [MeasurableSpace Ω]

/-- The **CPF Lagrangian** $\mathcal{L}_{\mathrm{CPF}}(P_{Y|X}, \lambda) = I(S; Y) - \lambda
I(X; Y \mid S)$ (Section II-B). -/
def cpfLagrangian (S : Ω → 𝒮) (X : Ω → 𝒳) (Y : Ω → 𝒴) (P : Measure Ω)
    [IsFiniteMeasure P] (lam : ℝ) : ℝ :=
  (mutualInfoRV S Y P).toReal - lam * (condMutualInfoRV X Y S P).toReal

/-- Definitional unfolding of `cpfLagrangian`. -/
theorem cpfLagrangian_def (S : Ω → 𝒮) (X : Ω → 𝒳) (Y : Ω → 𝒴) (P : Measure Ω)
    [IsFiniteMeasure P] (lam : ℝ) :
    cpfLagrangian S X Y P lam =
      (mutualInfoRV S Y P).toReal - lam * (condMutualInfoRV X Y S P).toReal := by
  rfl

/-- The **tractable CPF Lagrangian** $\mathcal{J}_{\mathrm{CPF}}(P_{Y|X}, \gamma) = I(X; Y) -
\gamma I(X; Y \mid S)$ (Prop. 1). -/
def cpfAltLagrangian (S : Ω → 𝒮) (X : Ω → 𝒳) (Y : Ω → 𝒴) (P : Measure Ω)
    [IsFiniteMeasure P] (gamma : ℝ) : ℝ :=
  (mutualInfoRV X Y P).toReal - gamma * (condMutualInfoRV X Y S P).toReal

/-- Definitional unfolding of `cpfAltLagrangian`. -/
theorem cpfAltLagrangian_def (S : Ω → 𝒮) (X : Ω → 𝒳) (Y : Ω → 𝒴) (P : Measure Ω)
    [IsFiniteMeasure P] (gamma : ℝ) :
    cpfAltLagrangian S X Y P gamma =
      (mutualInfoRV X Y P).toReal - gamma * (condMutualInfoRV X Y S P).toReal := by
  rfl

/-- Channel specialization of $\mathcal{L}_{\mathrm{CPF}}$ via `sourceChannelLaw μ κ`. -/
def cpfChannelLagrangian (μ : Measure (𝒮 × 𝒳)) [IsFiniteMeasure μ] (κ : Kernel 𝒳 𝒴)
    [IsFiniteKernel κ] (lam : ℝ) : ℝ :=
  cpfLagrangian cpfS cpfX cpfY (sourceChannelLaw μ κ) lam

/-- Channel specialization of $\mathcal{J}_{\mathrm{CPF}}$ via `sourceChannelLaw μ κ`. -/
def cpfAltChannelLagrangian (μ : Measure (𝒮 × 𝒳)) [IsFiniteMeasure μ] (κ : Kernel 𝒳 𝒴)
    [IsFiniteKernel κ] (gamma : ℝ) : ℝ :=
  cpfAltLagrangian cpfS cpfX cpfY (sourceChannelLaw μ κ) gamma

theorem cpfChannelLagrangian_def (μ : Measure (𝒮 × 𝒳)) [IsFiniteMeasure μ] (κ : Kernel 𝒳 𝒴)
    [IsFiniteKernel κ] (lam : ℝ) :
    cpfChannelLagrangian μ κ lam = cpfLagrangian cpfS cpfX cpfY (sourceChannelLaw μ κ) lam := by
  rfl

theorem cpfAltChannelLagrangian_def (μ : Measure (𝒮 × 𝒳)) [IsFiniteMeasure μ] (κ : Kernel 𝒳 𝒴)
    [IsFiniteKernel κ] (gamma : ℝ) :
    cpfAltChannelLagrangian μ κ gamma =
      cpfAltLagrangian cpfS cpfX cpfY (sourceChannelLaw μ κ) gamma := by
  rfl

end CPFLagrangians

section CFBLagrangians

variable {𝒮 𝒯 𝒳 𝒴 Ω : Type*}
  [MeasurableSpace 𝒮]
  [MeasurableSpace 𝒯] [StandardBorelSpace 𝒯] [Nonempty 𝒯]
  [MeasurableSpace 𝒳]
  [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
  [MeasurableSpace Ω]

/-- The **tractable CFB Lagrangian** $\mathcal{J}_{\mathrm{CFB}}(P_{Y|X}, \beta) = I(X; Y) -
\beta I(T; Y \mid S)$ (Prop. 2). -/
def cfbAltLagrangian (S : Ω → 𝒮) (T : Ω → 𝒯) (X : Ω → 𝒳) (Y : Ω → 𝒴) (P : Measure Ω)
    [IsFiniteMeasure P] (beta : ℝ) : ℝ :=
  (mutualInfoRV X Y P).toReal - beta * (condMutualInfoRV T Y S P).toReal

/-- Definitional unfolding of `cfbAltLagrangian`. -/
theorem cfbAltLagrangian_def (S : Ω → 𝒮) (T : Ω → 𝒯) (X : Ω → 𝒳) (Y : Ω → 𝒴) (P : Measure Ω)
    [IsFiniteMeasure P] (beta : ℝ) :
    cfbAltLagrangian S T X Y P beta =
      (mutualInfoRV X Y P).toReal - beta * (condMutualInfoRV T Y S P).toReal := by
  rfl

/-- Channel specialization of $\mathcal{J}_{\mathrm{CFB}}$ via `sourceChannelLaw μ κ`. -/
def cfbAltChannelLagrangian (μ : Measure ((𝒮 × 𝒯) × 𝒳)) [IsFiniteMeasure μ] (κ : Kernel 𝒳 𝒴)
    [IsFiniteKernel κ] (beta : ℝ) : ℝ :=
  cfbAltLagrangian cfbS cfbT cfbX cfbY (sourceChannelLaw μ κ) beta

theorem cfbAltChannelLagrangian_def (μ : Measure ((𝒮 × 𝒯) × 𝒳)) [IsFiniteMeasure μ]
    (κ : Kernel 𝒳 𝒴) [IsFiniteKernel κ] (beta : ℝ) :
    cfbAltChannelLagrangian μ κ beta =
      cfbAltLagrangian cfbS cfbT cfbX cfbY (sourceChannelLaw μ κ) beta := by
  rfl

section CFBFullLagrangian

variable [StandardBorelSpace 𝒳] [Nonempty 𝒳]

/-- The **CFB Lagrangian** $\mathcal{L}_{\mathrm{CFB}}(P_{Y|X}, \lambda) = I(S; Y) +
I(X; Y \mid S, T) - \lambda I(T; Y \mid S)$ (Section II-B). -/
def cfbLagrangian (S : Ω → 𝒮) (T : Ω → 𝒯) (X : Ω → 𝒳) (Y : Ω → 𝒴) (P : Measure Ω)
    [IsFiniteMeasure P] (lam : ℝ) : ℝ :=
  (mutualInfoRV S Y P).toReal + (condMutualInfoRV X Y (fun ω ↦ (S ω, T ω)) P).toReal -
    lam * (condMutualInfoRV T Y S P).toReal

/-- Definitional unfolding of `cfbLagrangian`. -/
theorem cfbLagrangian_def (S : Ω → 𝒮) (T : Ω → 𝒯) (X : Ω → 𝒳) (Y : Ω → 𝒴) (P : Measure Ω)
    [IsFiniteMeasure P] (lam : ℝ) :
    cfbLagrangian S T X Y P lam =
      (mutualInfoRV S Y P).toReal + (condMutualInfoRV X Y (fun ω ↦ (S ω, T ω)) P).toReal -
        lam * (condMutualInfoRV T Y S P).toReal := by
  rfl

/-- Channel specialization of $\mathcal{L}_{\mathrm{CFB}}$ via `sourceChannelLaw μ κ`. -/
def cfbChannelLagrangian (μ : Measure ((𝒮 × 𝒯) × 𝒳)) [IsFiniteMeasure μ] (κ : Kernel 𝒳 𝒴)
    [IsFiniteKernel κ] (lam : ℝ) : ℝ :=
  cfbLagrangian cfbS cfbT cfbX cfbY (sourceChannelLaw μ κ) lam

theorem cfbChannelLagrangian_def (μ : Measure ((𝒮 × 𝒯) × 𝒳)) [IsFiniteMeasure μ]
    (κ : Kernel 𝒳 𝒴) [IsFiniteKernel κ] (lam : ℝ) :
    cfbChannelLagrangian μ κ lam =
      cfbLagrangian cfbS cfbT cfbX cfbY (sourceChannelLaw μ κ) lam := by
  rfl

end CFBFullLagrangian

end CFBLagrangians

end Lagrangians

section Equivalences

variable {𝒮 𝒯 𝒳 𝒴 Ω : Type*}
  [MeasurableSpace 𝒮] [StandardBorelSpace 𝒮] [Nonempty 𝒮]
  [MeasurableSpace 𝒯] [StandardBorelSpace 𝒯] [Nonempty 𝒯]
  [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
  [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
  [MeasurableSpace Ω]

/-- **Proposition 1 (Section II-B, Eq. (3))**: under the Markov chain
$S \leftrightarrow X \to Y$ and $I_P(X; Y) < \infty$, the original and tractable CPF Lagrangians
agree identically for $\gamma = \lambda + 1$:
$\mathcal{L}_{\mathrm{CPF}}(P_{Y|X}, \lambda) = \mathcal{J}_{\mathrm{CPF}}(P_{Y|X}, \lambda + 1)$.
-/
theorem cpfLagrangian_eq_cpfAltLagrangian
    {S : Ω → 𝒮} {X : Ω → 𝒳} {Y : Ω → 𝒴} {P : Measure Ω} [IsProbabilityMeasure P]
    (hS : AEMeasurable S P) (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hmarkov : condMutualInfoRV S Y X P = 0) (hfin : mutualInfoRV X Y P ≠ ∞) (lam : ℝ) :
    cpfLagrangian S X Y P lam = cpfAltLagrangian S X Y P (lam + 1) := by
  have hdiag := toReal_mutualInfoRV_eq_add_condMutualInfoRV_of_markov hS hX hY hmarkov hfin
  rw [cpfLagrangian_def, cpfAltLagrangian_def]
  have hsub : (mutualInfoRV S Y P).toReal =
      (mutualInfoRV X Y P).toReal - (condMutualInfoRV X Y S P).toReal := by linarith
  rw [hsub]
  ring

/-- Channel identity for Proposition 1 (Section II-B, Eq. (3)): for any Markov
kernel `κ` with finite $I(X; Y)$, $\mathcal{L}_{\mathrm{CPF}}(\kappa, \lambda) =
\mathcal{J}_{\mathrm{CPF}}(\kappa, \lambda + 1)$. -/
theorem cpfChannelLagrangian_eq_cpfAltChannelLagrangian
    (μ : Measure (𝒮 × 𝒳)) [IsProbabilityMeasure μ] (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ]
    (hfin : mutualInfoRV cpfX cpfY (sourceChannelLaw μ κ) ≠ ∞) (lam : ℝ) :
    cpfChannelLagrangian μ κ lam = cpfAltChannelLagrangian μ κ (lam + 1) :=
  cpfLagrangian_eq_cpfAltLagrangian measurable_cpfS.aemeasurable
    measurable_cpfX.aemeasurable measurable_cpfY.aemeasurable
    (condMutualInfoRV_sourceChannelLaw_eq_zero μ κ measurable_id) hfin lam

/-- **Proposition 1 minimizer equivalence**: minimizing $\mathcal{L}_{\mathrm{CPF}}(\cdot, \lambda)$
over finite-information Markov kernels is equivalent to minimizing
$\mathcal{J}_{\mathrm{CPF}}(\cdot, \lambda + 1)$. -/
theorem isMinimizer_cpfChannelLagrangian_iff
    (μ : Measure (𝒮 × 𝒳)) [IsProbabilityMeasure μ] (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ]
    (hfin : mutualInfoRV cpfX cpfY (sourceChannelLaw μ κ) ≠ ∞) (lam : ℝ) :
    (∀ κ' : Kernel 𝒳 𝒴, [IsMarkovKernel κ'] →
      mutualInfoRV cpfX cpfY (sourceChannelLaw μ κ') ≠ ∞ →
      cpfChannelLagrangian μ κ lam ≤ cpfChannelLagrangian μ κ' lam) ↔
    (∀ κ' : Kernel 𝒳 𝒴, [IsMarkovKernel κ'] →
      mutualInfoRV cpfX cpfY (sourceChannelLaw μ κ') ≠ ∞ →
      cpfAltChannelLagrangian μ κ (lam + 1) ≤ cpfAltChannelLagrangian μ κ' (lam + 1)) := by
  constructor <;> intro h κ' _ hfin'
  · have h' := h κ' hfin'
    rwa [cpfChannelLagrangian_eq_cpfAltChannelLagrangian μ κ hfin lam,
      cpfChannelLagrangian_eq_cpfAltChannelLagrangian μ κ' hfin' lam] at h'
  · have h' := h κ' hfin'
    rwa [← cpfChannelLagrangian_eq_cpfAltChannelLagrangian μ κ hfin lam,
      ← cpfChannelLagrangian_eq_cpfAltChannelLagrangian μ κ' hfin' lam] at h'

/-- Finite-alphabet corollary of Proposition 1 (Section II-B, Eq. (3)) requiring no
explicit finiteness guard. -/
theorem isMinimizer_cpfChannelLagrangian_iff_of_finite [Finite 𝒳] [Finite 𝒴]
    (μ : Measure (𝒮 × 𝒳)) [IsProbabilityMeasure μ] (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ]
    (lam : ℝ) :
    (∀ κ' : Kernel 𝒳 𝒴, [IsMarkovKernel κ'] →
      cpfChannelLagrangian μ κ lam ≤ cpfChannelLagrangian μ κ' lam) ↔
    (∀ κ' : Kernel 𝒳 𝒴, [IsMarkovKernel κ'] →
      cpfAltChannelLagrangian μ κ (lam + 1) ≤ cpfAltChannelLagrangian μ κ' (lam + 1)) := by
  have hfin : mutualInfoRV cpfX cpfY (sourceChannelLaw μ κ) ≠ ∞ :=
    mutualInfoRV_ne_top_of_fintype cpfX cpfY (sourceChannelLaw μ κ)
  have h := isMinimizer_cpfChannelLagrangian_iff μ κ hfin lam
  constructor
  · intro hL κ' _
    exact h.mp (fun κ' _ _ ↦ hL κ') κ' (mutualInfoRV_ne_top_of_fintype cpfX cpfY _)
  · intro hJ κ' _
    exact h.mpr (fun κ' _ _ ↦ hJ κ') κ' (mutualInfoRV_ne_top_of_fintype cpfX cpfY _)

/-- **Proposition 2 (Section II-B, Eq. (4))**: under the joint Markov chain
$(S, T) \leftrightarrow X \to Y$ and $I_P(X; Y) < \infty$,
$\mathcal{L}_{\mathrm{CFB}}(P_{Y|X}, \lambda) = \mathcal{J}_{\mathrm{CFB}}(P_{Y|X}, \lambda + 1)$.
-/
theorem cfbLagrangian_eq_cfbAltLagrangian
    {S : Ω → 𝒮} {T : Ω → 𝒯} {X : Ω → 𝒳} {Y : Ω → 𝒴} {P : Measure Ω} [IsProbabilityMeasure P]
    (hS : AEMeasurable S P) (hT : AEMeasurable T P) (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hmarkov : condMutualInfoRV (fun ω ↦ (S ω, T ω)) Y X P = 0)
    (hfin : mutualInfoRV X Y P ≠ ∞) (lam : ℝ) :
    cfbLagrangian S T X Y P lam = cfbAltLagrangian S T X Y P (lam + 1) := by
  have hdiag := toReal_mutualInfoRV_eq_add_condMutualInfoRV_cfb_of_markov hS hT hX hY hmarkov hfin
  rw [cfbLagrangian_def, cfbAltLagrangian_def]
  have hsub : (mutualInfoRV S Y P).toReal +
      (condMutualInfoRV X Y (fun ω ↦ (S ω, T ω)) P).toReal =
      (mutualInfoRV X Y P).toReal - (condMutualInfoRV T Y S P).toReal := by linarith
  rw [hsub]
  ring

/-- Channel identity for Proposition 2 (Section II-B, Eq. (4)): for any Markov
kernel `κ` with finite $I(X; Y)$, $\mathcal{L}_{\mathrm{CFB}}(\kappa, \lambda) =
\mathcal{J}_{\mathrm{CFB}}(\kappa, \lambda + 1)$. -/
theorem cfbChannelLagrangian_eq_cfbAltChannelLagrangian
    (μ : Measure ((𝒮 × 𝒯) × 𝒳)) [IsProbabilityMeasure μ] (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ]
    (hfin : mutualInfoRV cfbX cfbY (sourceChannelLaw μ κ) ≠ ∞) (lam : ℝ) :
    cfbChannelLagrangian μ κ lam = cfbAltChannelLagrangian μ κ (lam + 1) :=
  cfbLagrangian_eq_cfbAltLagrangian measurable_cfbS.aemeasurable
    measurable_cfbT.aemeasurable measurable_cfbX.aemeasurable measurable_cfbY.aemeasurable
    (condMutualInfoRV_sourceChannelLaw_eq_zero μ κ measurable_id) hfin lam

/-- **Proposition 2 minimizer equivalence**: minimizing $\mathcal{L}_{\mathrm{CFB}}(\cdot, \lambda)$
over finite-information Markov kernels is equivalent to minimizing
$\mathcal{J}_{\mathrm{CFB}}(\cdot, \lambda + 1)$. -/
theorem isMinimizer_cfbChannelLagrangian_iff
    (μ : Measure ((𝒮 × 𝒯) × 𝒳)) [IsProbabilityMeasure μ] (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ]
    (hfin : mutualInfoRV cfbX cfbY (sourceChannelLaw μ κ) ≠ ∞) (lam : ℝ) :
    (∀ κ' : Kernel 𝒳 𝒴, [IsMarkovKernel κ'] →
      mutualInfoRV cfbX cfbY (sourceChannelLaw μ κ') ≠ ∞ →
      cfbChannelLagrangian μ κ lam ≤ cfbChannelLagrangian μ κ' lam) ↔
    (∀ κ' : Kernel 𝒳 𝒴, [IsMarkovKernel κ'] →
      mutualInfoRV cfbX cfbY (sourceChannelLaw μ κ') ≠ ∞ →
      cfbAltChannelLagrangian μ κ (lam + 1) ≤ cfbAltChannelLagrangian μ κ' (lam + 1)) := by
  constructor <;> intro h κ' _ hfin'
  · have h' := h κ' hfin'
    rwa [cfbChannelLagrangian_eq_cfbAltChannelLagrangian μ κ hfin lam,
      cfbChannelLagrangian_eq_cfbAltChannelLagrangian μ κ' hfin' lam] at h'
  · have h' := h κ' hfin'
    rwa [← cfbChannelLagrangian_eq_cfbAltChannelLagrangian μ κ hfin lam,
      ← cfbChannelLagrangian_eq_cfbAltChannelLagrangian μ κ' hfin' lam] at h'

/-- Finite-alphabet corollary of Proposition 2 (Section II-B, Eq. (4)) requiring no
explicit finiteness guard. -/
theorem isMinimizer_cfbChannelLagrangian_iff_of_finite [Finite 𝒳] [Finite 𝒴]
    (μ : Measure ((𝒮 × 𝒯) × 𝒳)) [IsProbabilityMeasure μ] (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ]
    (lam : ℝ) :
    (∀ κ' : Kernel 𝒳 𝒴, [IsMarkovKernel κ'] →
      cfbChannelLagrangian μ κ lam ≤ cfbChannelLagrangian μ κ' lam) ↔
    (∀ κ' : Kernel 𝒳 𝒴, [IsMarkovKernel κ'] →
      cfbAltChannelLagrangian μ κ (lam + 1) ≤ cfbAltChannelLagrangian μ κ' (lam + 1)) := by
  have hfin : mutualInfoRV cfbX cfbY (sourceChannelLaw μ κ) ≠ ∞ :=
    mutualInfoRV_ne_top_of_fintype cfbX cfbY (sourceChannelLaw μ κ)
  have h := isMinimizer_cfbChannelLagrangian_iff μ κ hfin lam
  constructor
  · intro hL κ' _
    exact h.mp (fun κ' _ _ ↦ hL κ') κ' (mutualInfoRV_ne_top_of_fintype cfbX cfbY _)
  · intro hJ κ' _
    exact h.mpr (fun κ' _ _ ↦ hJ κ') κ' (mutualInfoRV_ne_top_of_fintype cfbX cfbY _)

end Equivalences

/-! ### Degenerate $\lambda = 0$ minimizers (Section II-B, Footnote 1) -/

section BoundaryCases

/-- Under any constant Markov kernel `Kernel.const 𝒳 ν`, `sourceChannelLaw μ (Kernel.const 𝒳 ν)`
splits as the product measure `μ.prod ν`. -/
theorem sourceChannelLaw_const_eq_prod {α 𝒳 𝒴 : Type*}
    [MeasurableSpace α] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (μ : Measure (α × 𝒳)) [SFinite μ] (ν : Measure 𝒴) [SFinite ν] :
    sourceChannelLaw μ (Kernel.const 𝒳 ν) = μ.prod ν := by
  have hcomap : (Kernel.const 𝒳 ν).comap (Prod.snd : α × 𝒳 → 𝒳) measurable_snd =
      Kernel.const (α × 𝒳) ν := by
    ext x s _; rfl
  rw [sourceChannelLaw_def, hcomap, Measure.compProd_const]

/-- Under a constant Markov kernel `Kernel.const 𝒳 ν`, the marginal mutual information $I(S; Y)$
vanishes. -/
theorem mutualInfoRV_cpfS_const_zero {𝒮 𝒳 𝒴 : Type*}
    [MeasurableSpace 𝒮] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (μ : Measure (𝒮 × 𝒳)) [IsProbabilityMeasure μ]
    (ν : Measure 𝒴) [IsProbabilityMeasure ν] :
    mutualInfoRV cpfS cpfY (sourceChannelLaw μ (Kernel.const 𝒳 ν)) = 0 := by
  have hlaw := sourceChannelLaw_const_eq_prod μ ν
  have hmap : (μ.prod ν).map (fun q : (𝒮 × 𝒳) × 𝒴 ↦ (cpfS q, cpfY q)) =
      (μ.map Prod.fst).prod ν := by
    change (μ.prod ν).map (Prod.map Prod.fst id) = (μ.map Prod.fst).prod ν
    rw [← Measure.map_prod_map _ _ measurable_fst measurable_id, Measure.map_id]
  rw [hlaw, mutualInfoRV_def, hmap, mutualInfo_prod]

variable {𝒮 𝒯 𝒳 𝒴 : Type*}
  [MeasurableSpace 𝒮]
  [MeasurableSpace 𝒯] [StandardBorelSpace 𝒯] [Nonempty 𝒯]
  [MeasurableSpace 𝒳] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
  [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]

/-- A constant kernel `Kernel.const 𝒳 (Measure.dirac y₀)` minimizes the unconstrained (`r ≤ 0`)
CPF problem with zero leakage. -/
theorem isCPFMinimizer_const_of_nonpos (μ : Measure (𝒮 × 𝒳)) [IsProbabilityMeasure μ]
    {r : ℝ} (hr : r ≤ 0) (y₀ : 𝒴) :
    IsCPFMinimizer μ r (Kernel.const 𝒳 (Measure.dirac y₀)) := by
  let κ₀ : Kernel 𝒳 𝒴 := Kernel.const 𝒳 (Measure.dirac y₀)
  refine ⟨by simp [isCPFFeasible_def, ENNReal.ofReal_of_nonpos hr], fun κ' _ _ ↦ ?_⟩
  rw [mutualInfoRV_cpfS_const_zero μ (Measure.dirac y₀)]
  exact bot_le

/-- At $\lambda = 0$, $\mathcal{L}_{\mathrm{CPF}}(\kappa, 0) \ge 0$, and any degenerate constant
kernel `Kernel.const 𝒳 (Measure.dirac y₀)` attains `0` and globally minimizes
$\mathcal{L}_{\mathrm{CPF}}(\cdot, 0)$ (Section II-B, Footnote 1). -/
theorem isMinimizer_cpfChannelLagrangian_zero_const (μ : Measure (𝒮 × 𝒳))
    [IsProbabilityMeasure μ] (y₀ : 𝒴) :
    let κ₀ : Kernel 𝒳 𝒴 := Kernel.const 𝒳 (Measure.dirac y₀)
    cpfChannelLagrangian μ κ₀ 0 = 0 ∧
      ∀ κ : Kernel 𝒳 𝒴, [IsMarkovKernel κ] →
        cpfChannelLagrangian μ κ₀ 0 ≤ cpfChannelLagrangian μ κ 0 := by
  let κ₀ : Kernel 𝒳 𝒴 := Kernel.const 𝒳 (Measure.dirac y₀)
  have hval : cpfChannelLagrangian μ κ₀ 0 = 0 := by
    rw [cpfChannelLagrangian_def, cpfLagrangian_def,
      mutualInfoRV_cpfS_const_zero μ (Measure.dirac y₀),
      ENNReal.toReal_zero, zero_mul, sub_zero]
  refine ⟨hval, fun κ _ ↦ ?_⟩
  rw [hval, cpfChannelLagrangian_def, cpfLagrangian_def, zero_mul, sub_zero]
  exact ENNReal.toReal_nonneg

/-- At $\lambda = 0$, $\mathcal{L}_{\mathrm{CFB}}(\kappa, 0) \ge 0$, and any degenerate constant
kernel `Kernel.const 𝒳 (Measure.dirac y₀)` attains `0` and globally minimizes
$\mathcal{L}_{\mathrm{CFB}}(\cdot, 0)$ (Section II-B, Footnote 1). -/
theorem isMinimizer_cfbChannelLagrangian_zero_const (μ : Measure ((𝒮 × 𝒯) × 𝒳))
    [IsProbabilityMeasure μ] (y₀ : 𝒴) :
    let κ₀ : Kernel 𝒳 𝒴 := Kernel.const 𝒳 (Measure.dirac y₀)
    cfbChannelLagrangian μ κ₀ 0 = 0 ∧
      ∀ κ : Kernel 𝒳 𝒴, [IsMarkovKernel κ] →
        cfbChannelLagrangian μ κ₀ 0 ≤ cfbChannelLagrangian μ κ 0 := by
  let κ₀ : Kernel 𝒳 𝒴 := Kernel.const 𝒳 (Measure.dirac y₀)
  let ν : Measure 𝒴 := Measure.dirac y₀
  have hlaw : sourceChannelLaw μ κ₀ = μ.prod ν := sourceChannelLaw_const_eq_prod μ ν
  have h0S : mutualInfoRV cfbS cfbY (sourceChannelLaw μ κ₀) = 0 := by
    have hmap : (μ.prod ν).map (fun q : ((𝒮 × 𝒯) × 𝒳) × 𝒴 ↦ (cfbS q, cfbY q)) =
        (μ.map (fun p : (𝒮 × 𝒯) × 𝒳 ↦ p.1.1)).prod ν := by
      change (μ.prod ν).map (Prod.map (fun p : (𝒮 × 𝒯) × 𝒳 ↦ p.1.1) id) = _
      rw [← Measure.map_prod_map _ _ measurable_fst.fst measurable_id,
        Measure.map_id]
    rw [hlaw, mutualInfoRV_def, hmap, mutualInfo_prod]
  have hindXST : (cfbY : ((𝒮 × 𝒯) × 𝒳) × 𝒴 → 𝒴) ⟂ᵢ[sourceChannelLaw μ κ₀]
      fun q ↦ (cfbX q, cfbST q) := by
    rw [hlaw, indepFun_iff_map_prod_eq_prod_map_map measurable_cfbY.aemeasurable
      (measurable_cfbX.prodMk measurable_cfbST).aemeasurable]
    have hfst : (μ.prod ν).map cfbY = ν := by
      rw [show (cfbY : ((𝒮 × 𝒯) × 𝒳) × 𝒴 → 𝒴) = Prod.snd from rfl,
        Measure.map_snd_prod, measure_univ, one_smul]
    have hsnd : (μ.prod ν).map (fun q : ((𝒮 × 𝒯) × 𝒳) × 𝒴 ↦ (cfbX q, cfbST q)) =
        μ.map (fun p : (𝒮 × 𝒯) × 𝒳 ↦ (p.2, p.1)) := by
      rw [show (fun q : ((𝒮 × 𝒯) × 𝒳) × 𝒴 ↦ (cfbX q, cfbST q)) =
        (fun p : (𝒮 × 𝒯) × 𝒳 ↦ (p.2, p.1)) ∘ Prod.fst from rfl,
        ← Measure.map_map (measurable_snd.prodMk measurable_fst) measurable_fst,
        Measure.map_fst_prod, measure_univ, one_smul]
    rw [hfst, hsnd]
    change (μ.prod ν).map (Prod.swap ∘ Prod.map (fun p : (𝒮 × 𝒯) × 𝒳 ↦ (p.2, p.1)) id) =
      ν.prod (μ.map fun p : (𝒮 × 𝒯) × 𝒳 ↦ (p.2, p.1))
    rw [← Measure.map_map measurable_swap ((measurable_snd.prodMk measurable_fst).prodMap
        measurable_id),
      ← Measure.map_prod_map _ _ (measurable_snd.prodMk measurable_fst) measurable_id,
      Measure.map_id, Measure.prod_swap]
  have h0XST : condMutualInfoRV cfbX cfbY cfbST (sourceChannelLaw μ κ₀) = 0 := by
    rw [condMutualInfoRV_comm measurable_cfbX.aemeasurable measurable_cfbY.aemeasurable
      measurable_cfbST.aemeasurable]
    exact condMutualInfoRV_eq_zero_of_indepFun measurable_cfbY.aemeasurable
      measurable_cfbX.aemeasurable measurable_cfbST.aemeasurable hindXST
  have hval : cfbChannelLagrangian μ κ₀ 0 = 0 := by
    have hST_eq : (fun ω : ((𝒮 × 𝒯) × 𝒳) × 𝒴 ↦ (cfbS ω, cfbT ω)) = cfbST := rfl
    rw [cfbChannelLagrangian_def, cfbLagrangian_def, hST_eq, h0S, h0XST, ENNReal.toReal_zero,
      add_zero, zero_mul, sub_zero]
  refine ⟨hval, fun κ _ ↦ ?_⟩
  rw [hval, cfbChannelLagrangian_def, cfbLagrangian_def, zero_mul, sub_zero]
  exact add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

end BoundaryCases

end Papers.arxiv_2006_06332
end
