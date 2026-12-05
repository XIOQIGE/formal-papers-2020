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
public import PaperLib.InformationTheory.KullbackLeibler.KernelConvexity

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Convexity of Mutual Information and Non-Convexity of CPF and CFB

Formalizes Appendix G of Rodríguez-Gálvez, Thobaben, and Skoglund (`arXiv:2006.06332`):

1. **Lemma 1**: for fixed joint source–input laws under `sourceChannelLaw`, the mutual information
   functionals $I(X; Y)$, $I(S; Y)$, $I(X; Y \mid S)$ (CPF) and $I(X; Y \mid S, T)$,
   $I(T; Y \mid S)$, $I(X; Y)$, $I(S; Y)$, together with the CFB objective
   $I(S; Y) + I(X; Y \mid S, T)$ and the $\lambda = 0$ Lagrangians, are convex in the transition
   kernel `κ` under `kernelMix hab κ₁ κ₂`, while `sourceChannelLaw` automatically satisfies the
   Markov properties $S \perp Y \mid X$ and $(S, T) \perp Y \mid X$.
2. **Propositions 4 and 5**: structural concavity of the negated constraint functions
   $-I(X; Y \mid S)$ and $-I(T; Y \mid S)$, together with explicit finite non-convexity witnesses
   on `Bool` showing that two feasible kernels can have an infeasible convex mixture.

## Main declarations

* Lemma 1, Part 1 (CPF): `Papers.arxiv_2006_06332.mutualInfoRV_cpfX_cpfY_kernelMix_le`,
  `Papers.arxiv_2006_06332.toReal_mutualInfoRV_cpfX_cpfY_kernelMix_le`,
  `Papers.arxiv_2006_06332.mutualInfoRV_cpfS_cpfY_kernelMix_le`,
  `Papers.arxiv_2006_06332.toReal_mutualInfoRV_cpfS_cpfY_kernelMix_le`,
  `Papers.arxiv_2006_06332.condMutualInfoRV_cpfX_cpfY_cpfS_kernelMix_le`,
  `Papers.arxiv_2006_06332.toReal_condMutualInfoRV_cpfX_cpfY_cpfS_kernelMix_le`,
  `Papers.arxiv_2006_06332.cpfChannelLagrangian_zero_kernelMix_le`,
  `Papers.arxiv_2006_06332.condIndepFun_cpf_sourceChannelLaw`.
* Lemma 1, Part 2 (CFB): `Papers.arxiv_2006_06332.condMutualInfoRV_cfbX_cfbY_cfbST_kernelMix_le`,
  `Papers.arxiv_2006_06332.toReal_condMutualInfoRV_cfbX_cfbY_cfbST_kernelMix_le`,
  `Papers.arxiv_2006_06332.condMutualInfoRV_cfbT_cfbY_cfbS_kernelMix_le`,
  `Papers.arxiv_2006_06332.toReal_condMutualInfoRV_cfbT_cfbY_cfbS_kernelMix_le`,
  `Papers.arxiv_2006_06332.mutualInfoRV_cfbX_cfbY_kernelMix_le`,
  `Papers.arxiv_2006_06332.toReal_mutualInfoRV_cfbX_cfbY_kernelMix_le`,
  `Papers.arxiv_2006_06332.mutualInfoRV_cfbS_cfbY_kernelMix_le`,
  `Papers.arxiv_2006_06332.toReal_mutualInfoRV_cfbS_cfbY_kernelMix_le`,
  `Papers.arxiv_2006_06332.cfbObjective_kernelMix_le`,
  `Papers.arxiv_2006_06332.toReal_cfbObjective_kernelMix_le`,
  `Papers.arxiv_2006_06332.cfbChannelLagrangian_zero_kernelMix_le`,
  `Papers.arxiv_2006_06332.condIndepFun_cfb_sourceChannelLaw`.
* Propositions 4 & 5: `Papers.arxiv_2006_06332.cpf_neg_constraint_concave`,
  `Papers.arxiv_2006_06332.cpf_feasible_convexMix_upper_bound`,
  `Papers.arxiv_2006_06332.exists_bool_cpf_feasible_nonconvex`,
  `Papers.arxiv_2006_06332.cfb_neg_constraint_concave`,
  `Papers.arxiv_2006_06332.cfb_feasible_convexMix_upper_bound`,
  `Papers.arxiv_2006_06332.exists_bool_cfb_feasible_nonconvex`.

## Source correspondence

* `main.tex` (`arXiv:2006.06332`, 2021-09-06 revision):
  - Appendix G (L797–839).
  - Appendix G, Lemma 1 (L802–821).
  - Appendix G, Proposition 4 (L823–830).
  - Appendix G, Proposition 5 (L832–839).

## Formalization notes

* The proof of Lemma 1 (`main.tex:820`) writes
  $p_{Y|X,S} = (p_{X|S} / p_X) p_{Y|X}$ and $p_{Y|X,S,T} = (p_{X|S,T} / p_X) p_{Y|X}$
  instead of $p_{Y|X,S} = p_{Y|X}$ (under $S \leftrightarrow X \to Y$) and
  $p_{Y|X,S,T} = p_{Y|X}$ (under $(S, T) \leftrightarrow X \to Y$); here convexity is proved
  directly via `PaperLib.InformationTheory.condMutualInfoRV_sourceChannelLaw_kernelMix_le`, and
  the counterexample and repair for the printed proof step are formalized in
  `Papers.arxiv_2006_06332.Errata` (see `README.md`, Formalization Note 3).
-/

public section

noncomputable section

open PaperLib.InformationTheory InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2006_06332

/-! ### Lemma 1, Part 1: Convexity in the CPF channel kernel -/

section Lemma1CPF

variable {𝒮 𝒳 𝒴 : Type*} [MeasurableSpace 𝒮] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]

/-- **Lemma 1 (CPF, $I(X; Y)$ in `[0, ∞]`)**: for fixed `μ` on `𝒮 × 𝒳`, $I(X; Y)$ is convex in
the transition kernel `κ` under `sourceChannelLaw`. -/
theorem mutualInfoRV_cpfX_cpfY_kernelMix_le (μ : Measure (𝒮 × 𝒳)) [IsFiniteMeasure μ]
    {a b : ℝ≥0} (hab : a + b = 1) (κ₁ κ₂ : Kernel 𝒳 𝒴)
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] :
    mutualInfoRV cpfX cpfY (sourceChannelLaw μ (kernelMix hab κ₁ κ₂)) ≤
      (a : ℝ≥0∞) * mutualInfoRV cpfX cpfY (sourceChannelLaw μ κ₁) +
        (b : ℝ≥0∞) * mutualInfoRV cpfX cpfY (sourceChannelLaw μ κ₂) :=
  mutualInfoRV_sourceChannelLaw_kernelMix_le μ hab κ₁ κ₂ measurable_snd

/-- **Lemma 1 (CPF, $I(X; Y)$ in `ℝ`)**: real-valued convexity of $I(X; Y)$ in `κ` when both
component mutual informations are finite. -/
theorem toReal_mutualInfoRV_cpfX_cpfY_kernelMix_le (μ : Measure (𝒮 × 𝒳)) [IsFiniteMeasure μ]
    {a b : ℝ≥0} (hab : a + b = 1) (κ₁ κ₂ : Kernel 𝒳 𝒴)
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    (h₁ : mutualInfoRV cpfX cpfY (sourceChannelLaw μ κ₁) ≠ ∞)
    (h₂ : mutualInfoRV cpfX cpfY (sourceChannelLaw μ κ₂) ≠ ∞) :
    (mutualInfoRV cpfX cpfY (sourceChannelLaw μ (kernelMix hab κ₁ κ₂))).toReal ≤
      (a : ℝ) * (mutualInfoRV cpfX cpfY (sourceChannelLaw μ κ₁)).toReal +
        (b : ℝ) * (mutualInfoRV cpfX cpfY (sourceChannelLaw μ κ₂)).toReal :=
  toReal_mutualInfoRV_sourceChannelLaw_kernelMix_le μ hab κ₁ κ₂ measurable_snd h₁ h₂

/-- **Lemma 1 (CPF, $I(S; Y)$ in `[0, ∞]`)**: for fixed `μ` on `𝒮 × 𝒳`, $I(S; Y)$ is convex in
the transition kernel `κ` under `sourceChannelLaw`. -/
theorem mutualInfoRV_cpfS_cpfY_kernelMix_le (μ : Measure (𝒮 × 𝒳)) [IsFiniteMeasure μ]
    {a b : ℝ≥0} (hab : a + b = 1) (κ₁ κ₂ : Kernel 𝒳 𝒴)
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] :
    mutualInfoRV cpfS cpfY (sourceChannelLaw μ (kernelMix hab κ₁ κ₂)) ≤
      (a : ℝ≥0∞) * mutualInfoRV cpfS cpfY (sourceChannelLaw μ κ₁) +
        (b : ℝ≥0∞) * mutualInfoRV cpfS cpfY (sourceChannelLaw μ κ₂) :=
  mutualInfoRV_sourceChannelLaw_kernelMix_le μ hab κ₁ κ₂ measurable_fst

/-- **Lemma 1 (CPF, $I(S; Y)$ in `ℝ`)**: real-valued convexity of $I(S; Y)$ in `κ` when both
component mutual informations are finite. -/
theorem toReal_mutualInfoRV_cpfS_cpfY_kernelMix_le (μ : Measure (𝒮 × 𝒳)) [IsFiniteMeasure μ]
    {a b : ℝ≥0} (hab : a + b = 1) (κ₁ κ₂ : Kernel 𝒳 𝒴)
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    (h₁ : mutualInfoRV cpfS cpfY (sourceChannelLaw μ κ₁) ≠ ∞)
    (h₂ : mutualInfoRV cpfS cpfY (sourceChannelLaw μ κ₂) ≠ ∞) :
    (mutualInfoRV cpfS cpfY (sourceChannelLaw μ (kernelMix hab κ₁ κ₂))).toReal ≤
      (a : ℝ) * (mutualInfoRV cpfS cpfY (sourceChannelLaw μ κ₁)).toReal +
        (b : ℝ) * (mutualInfoRV cpfS cpfY (sourceChannelLaw μ κ₂)).toReal :=
  toReal_mutualInfoRV_sourceChannelLaw_kernelMix_le μ hab κ₁ κ₂ measurable_fst h₁ h₂

/-- **Lemma 1 (CPF, $I(X; Y \mid S)$ in `[0, ∞]`)**: for fixed `μ` on `𝒮 × 𝒳`, $I(X; Y \mid S)$
is convex in the transition kernel `κ` under `sourceChannelLaw`. -/
theorem condMutualInfoRV_cpfX_cpfY_cpfS_kernelMix_le
    [StandardBorelSpace 𝒳] [Nonempty 𝒳] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    (μ : Measure (𝒮 × 𝒳)) [IsFiniteMeasure μ] {a b : ℝ≥0} (hab : a + b = 1)
    (κ₁ κ₂ : Kernel 𝒳 𝒴) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] :
    condMutualInfoRV cpfX cpfY cpfS (sourceChannelLaw μ (kernelMix hab κ₁ κ₂)) ≤
      (a : ℝ≥0∞) * condMutualInfoRV cpfX cpfY cpfS (sourceChannelLaw μ κ₁) +
        (b : ℝ≥0∞) * condMutualInfoRV cpfX cpfY cpfS (sourceChannelLaw μ κ₂) :=
  condMutualInfoRV_sourceChannelLaw_kernelMix_le μ hab κ₁ κ₂ measurable_snd measurable_fst

/-- **Lemma 1 (CPF, $I(X; Y \mid S)$ in `ℝ`)**: real-valued convexity of $I(X; Y \mid S)$ in `κ`
when both component conditional mutual informations are finite. -/
theorem toReal_condMutualInfoRV_cpfX_cpfY_cpfS_kernelMix_le
    [StandardBorelSpace 𝒳] [Nonempty 𝒳] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    (μ : Measure (𝒮 × 𝒳)) [IsFiniteMeasure μ] {a b : ℝ≥0} (hab : a + b = 1)
    (κ₁ κ₂ : Kernel 𝒳 𝒴) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    (h₁ : condMutualInfoRV cpfX cpfY cpfS (sourceChannelLaw μ κ₁) ≠ ∞)
    (h₂ : condMutualInfoRV cpfX cpfY cpfS (sourceChannelLaw μ κ₂) ≠ ∞) :
    (condMutualInfoRV cpfX cpfY cpfS (sourceChannelLaw μ (kernelMix hab κ₁ κ₂))).toReal ≤
      (a : ℝ) * (condMutualInfoRV cpfX cpfY cpfS (sourceChannelLaw μ κ₁)).toReal +
        (b : ℝ) * (condMutualInfoRV cpfX cpfY cpfS (sourceChannelLaw μ κ₂)).toReal :=
  toReal_condMutualInfoRV_sourceChannelLaw_kernelMix_le
    μ hab κ₁ κ₂ measurable_snd measurable_fst h₁ h₂

/-- Convexity of the CPF channel Lagrangian at $\lambda = 0$ (`cpfChannelLagrangian μ · 0`, which
equals $I(S; Y)$) in the transition kernel `κ`. -/
theorem cpfChannelLagrangian_zero_kernelMix_le
    [StandardBorelSpace 𝒳] [Nonempty 𝒳] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    (μ : Measure (𝒮 × 𝒳)) [IsFiniteMeasure μ] {a b : ℝ≥0} (hab : a + b = 1)
    (κ₁ κ₂ : Kernel 𝒳 𝒴) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    (h₁ : mutualInfoRV cpfS cpfY (sourceChannelLaw μ κ₁) ≠ ∞)
    (h₂ : mutualInfoRV cpfS cpfY (sourceChannelLaw μ κ₂) ≠ ∞) :
    cpfChannelLagrangian μ (kernelMix hab κ₁ κ₂) 0 ≤
      (a : ℝ) * cpfChannelLagrangian μ κ₁ 0 + (b : ℝ) * cpfChannelLagrangian μ κ₂ 0 := by
  simp only [cpfChannelLagrangian_def, cpfLagrangian_def, zero_mul, sub_zero]
  exact toReal_mutualInfoRV_cpfS_cpfY_kernelMix_le μ hab κ₁ κ₂ h₁ h₂

/-- Under `sourceChannelLaw μ κ`, the Markov property $S \perp Y \mid X$ ($p_{Y|X,S} = p_{Y|X}$)
holds automatically on standard Borel spaces. -/
theorem condIndepFun_cpf_sourceChannelLaw
    [StandardBorelSpace 𝒮] [StandardBorelSpace 𝒳] [StandardBorelSpace 𝒴]
    (μ : Measure (𝒮 × 𝒳)) [IsFiniteMeasure μ] (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] :
    cpfS ⟂ᵢ[cpfX, measurable_cpfX; sourceChannelLaw μ κ] cpfY :=
  condIndepFun_sourceChannelLaw μ κ

/-- Under `sourceChannelLaw μ κ`, the conditional mutual information $I(S; Y \mid X)$ vanishes. -/
theorem condMutualInfoRV_cpf_sourceChannelLaw_eq_zero
    [StandardBorelSpace 𝒮] [Nonempty 𝒮] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    (μ : Measure (𝒮 × 𝒳)) [IsFiniteMeasure μ] (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] :
    condMutualInfoRV cpfS cpfY cpfX (sourceChannelLaw μ κ) = 0 :=
  condMutualInfoRV_sourceChannelLaw_eq_zero μ κ measurable_id

end Lemma1CPF

/-! ### Lemma 1, Part 2: Convexity in the CFB channel kernel -/

section Lemma1CFB

variable {𝒮 𝒯 𝒳 𝒴 : Type*}
  [MeasurableSpace 𝒮] [MeasurableSpace 𝒯] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]

/-- **Lemma 1 (CFB, $I(X; Y \mid S, T)$ in `[0, ∞]`)**: for fixed `μ` on `(𝒮 × 𝒯) × 𝒳`,
$I(X; Y \mid S, T)$ is convex in `κ` under `sourceChannelLaw`. -/
theorem condMutualInfoRV_cfbX_cfbY_cfbST_kernelMix_le
    [StandardBorelSpace 𝒳] [Nonempty 𝒳] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    (μ : Measure ((𝒮 × 𝒯) × 𝒳)) [IsFiniteMeasure μ] {a b : ℝ≥0} (hab : a + b = 1)
    (κ₁ κ₂ : Kernel 𝒳 𝒴) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] :
    condMutualInfoRV cfbX cfbY cfbST (sourceChannelLaw μ (kernelMix hab κ₁ κ₂)) ≤
      (a : ℝ≥0∞) * condMutualInfoRV cfbX cfbY cfbST (sourceChannelLaw μ κ₁) +
        (b : ℝ≥0∞) * condMutualInfoRV cfbX cfbY cfbST (sourceChannelLaw μ κ₂) :=
  condMutualInfoRV_sourceChannelLaw_kernelMix_le μ hab κ₁ κ₂ measurable_snd measurable_fst

/-- **Lemma 1 (CFB, $I(X; Y \mid S, T)$ in `ℝ`)**: real-valued convexity of $I(X; Y \mid S, T)$ in
`κ` when both component conditional mutual informations are finite. -/
theorem toReal_condMutualInfoRV_cfbX_cfbY_cfbST_kernelMix_le
    [StandardBorelSpace 𝒳] [Nonempty 𝒳] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    (μ : Measure ((𝒮 × 𝒯) × 𝒳)) [IsFiniteMeasure μ] {a b : ℝ≥0} (hab : a + b = 1)
    (κ₁ κ₂ : Kernel 𝒳 𝒴) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    (h₁ : condMutualInfoRV cfbX cfbY cfbST (sourceChannelLaw μ κ₁) ≠ ∞)
    (h₂ : condMutualInfoRV cfbX cfbY cfbST (sourceChannelLaw μ κ₂) ≠ ∞) :
    (condMutualInfoRV cfbX cfbY cfbST (sourceChannelLaw μ (kernelMix hab κ₁ κ₂))).toReal ≤
      (a : ℝ) * (condMutualInfoRV cfbX cfbY cfbST (sourceChannelLaw μ κ₁)).toReal +
        (b : ℝ) * (condMutualInfoRV cfbX cfbY cfbST (sourceChannelLaw μ κ₂)).toReal :=
  toReal_condMutualInfoRV_sourceChannelLaw_kernelMix_le
    μ hab κ₁ κ₂ measurable_snd measurable_fst h₁ h₂

/-- **Lemma 1 (CFB, $I(T; Y \mid S)$ in `[0, ∞]`)**: for fixed `μ` on `(𝒮 × 𝒯) × 𝒳`,
$I(T; Y \mid S)$ is convex in `κ` under `sourceChannelLaw`. -/
theorem condMutualInfoRV_cfbT_cfbY_cfbS_kernelMix_le
    [StandardBorelSpace 𝒯] [Nonempty 𝒯] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    (μ : Measure ((𝒮 × 𝒯) × 𝒳)) [IsFiniteMeasure μ] {a b : ℝ≥0} (hab : a + b = 1)
    (κ₁ κ₂ : Kernel 𝒳 𝒴) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] :
    condMutualInfoRV cfbT cfbY cfbS (sourceChannelLaw μ (kernelMix hab κ₁ κ₂)) ≤
      (a : ℝ≥0∞) * condMutualInfoRV cfbT cfbY cfbS (sourceChannelLaw μ κ₁) +
        (b : ℝ≥0∞) * condMutualInfoRV cfbT cfbY cfbS (sourceChannelLaw μ κ₂) :=
  condMutualInfoRV_sourceChannelLaw_kernelMix_le
    μ hab κ₁ κ₂ measurable_fst.snd measurable_fst.fst

/-- **Lemma 1 (CFB, $I(T; Y \mid S)$ in `ℝ`)**: real-valued convexity of $I(T; Y \mid S)$ in `κ`
when both component conditional mutual informations are finite. -/
theorem toReal_condMutualInfoRV_cfbT_cfbY_cfbS_kernelMix_le
    [StandardBorelSpace 𝒯] [Nonempty 𝒯] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    (μ : Measure ((𝒮 × 𝒯) × 𝒳)) [IsFiniteMeasure μ] {a b : ℝ≥0} (hab : a + b = 1)
    (κ₁ κ₂ : Kernel 𝒳 𝒴) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    (h₁ : condMutualInfoRV cfbT cfbY cfbS (sourceChannelLaw μ κ₁) ≠ ∞)
    (h₂ : condMutualInfoRV cfbT cfbY cfbS (sourceChannelLaw μ κ₂) ≠ ∞) :
    (condMutualInfoRV cfbT cfbY cfbS (sourceChannelLaw μ (kernelMix hab κ₁ κ₂))).toReal ≤
      (a : ℝ) * (condMutualInfoRV cfbT cfbY cfbS (sourceChannelLaw μ κ₁)).toReal +
        (b : ℝ) * (condMutualInfoRV cfbT cfbY cfbS (sourceChannelLaw μ κ₂)).toReal :=
  toReal_condMutualInfoRV_sourceChannelLaw_kernelMix_le
    μ hab κ₁ κ₂ measurable_fst.snd measurable_fst.fst h₁ h₂

/-- **Lemma 1 (CFB, $I(X; Y)$ in `[0, ∞]`)**: for fixed `μ` on `(𝒮 × 𝒯) × 𝒳`, $I(X; Y)$ is convex
in `κ` under `sourceChannelLaw`. -/
theorem mutualInfoRV_cfbX_cfbY_kernelMix_le (μ : Measure ((𝒮 × 𝒯) × 𝒳)) [IsFiniteMeasure μ]
    {a b : ℝ≥0} (hab : a + b = 1) (κ₁ κ₂ : Kernel 𝒳 𝒴)
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] :
    mutualInfoRV cfbX cfbY (sourceChannelLaw μ (kernelMix hab κ₁ κ₂)) ≤
      (a : ℝ≥0∞) * mutualInfoRV cfbX cfbY (sourceChannelLaw μ κ₁) +
        (b : ℝ≥0∞) * mutualInfoRV cfbX cfbY (sourceChannelLaw μ κ₂) :=
  mutualInfoRV_sourceChannelLaw_kernelMix_le μ hab κ₁ κ₂ measurable_snd

/-- **Lemma 1 (CFB, $I(X; Y)$ in `ℝ`)**: real-valued convexity of $I(X; Y)$ in `κ` when both
component mutual informations are finite. -/
theorem toReal_mutualInfoRV_cfbX_cfbY_kernelMix_le
    (μ : Measure ((𝒮 × 𝒯) × 𝒳)) [IsFiniteMeasure μ] {a b : ℝ≥0} (hab : a + b = 1)
    (κ₁ κ₂ : Kernel 𝒳 𝒴) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    (h₁ : mutualInfoRV cfbX cfbY (sourceChannelLaw μ κ₁) ≠ ∞)
    (h₂ : mutualInfoRV cfbX cfbY (sourceChannelLaw μ κ₂) ≠ ∞) :
    (mutualInfoRV cfbX cfbY (sourceChannelLaw μ (kernelMix hab κ₁ κ₂))).toReal ≤
      (a : ℝ) * (mutualInfoRV cfbX cfbY (sourceChannelLaw μ κ₁)).toReal +
        (b : ℝ) * (mutualInfoRV cfbX cfbY (sourceChannelLaw μ κ₂)).toReal :=
  toReal_mutualInfoRV_sourceChannelLaw_kernelMix_le μ hab κ₁ κ₂ measurable_snd h₁ h₂

/-- **Lemma 1 (CFB, $I(S; Y)$ in `[0, ∞]`)**: for fixed `μ` on `(𝒮 × 𝒯) × 𝒳`, $I(S; Y)$ is convex
in `κ` under `sourceChannelLaw`. -/
theorem mutualInfoRV_cfbS_cfbY_kernelMix_le (μ : Measure ((𝒮 × 𝒯) × 𝒳)) [IsFiniteMeasure μ]
    {a b : ℝ≥0} (hab : a + b = 1) (κ₁ κ₂ : Kernel 𝒳 𝒴)
    [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] :
    mutualInfoRV cfbS cfbY (sourceChannelLaw μ (kernelMix hab κ₁ κ₂)) ≤
      (a : ℝ≥0∞) * mutualInfoRV cfbS cfbY (sourceChannelLaw μ κ₁) +
        (b : ℝ≥0∞) * mutualInfoRV cfbS cfbY (sourceChannelLaw μ κ₂) :=
  mutualInfoRV_sourceChannelLaw_kernelMix_le μ hab κ₁ κ₂ measurable_fst.fst

/-- **Lemma 1 (CFB, $I(S; Y)$ in `ℝ`)**: real-valued convexity of $I(S; Y)$ in `κ` when both
component mutual informations are finite. -/
theorem toReal_mutualInfoRV_cfbS_cfbY_kernelMix_le
    (μ : Measure ((𝒮 × 𝒯) × 𝒳)) [IsFiniteMeasure μ] {a b : ℝ≥0} (hab : a + b = 1)
    (κ₁ κ₂ : Kernel 𝒳 𝒴) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    (h₁ : mutualInfoRV cfbS cfbY (sourceChannelLaw μ κ₁) ≠ ∞)
    (h₂ : mutualInfoRV cfbS cfbY (sourceChannelLaw μ κ₂) ≠ ∞) :
    (mutualInfoRV cfbS cfbY (sourceChannelLaw μ (kernelMix hab κ₁ κ₂))).toReal ≤
      (a : ℝ) * (mutualInfoRV cfbS cfbY (sourceChannelLaw μ κ₁)).toReal +
        (b : ℝ) * (mutualInfoRV cfbS cfbY (sourceChannelLaw μ κ₂)).toReal :=
  toReal_mutualInfoRV_sourceChannelLaw_kernelMix_le μ hab κ₁ κ₂ measurable_fst.fst h₁ h₂

/-- Convexity of the CFB objective $I(S; Y) + I(X; Y \mid S, T)$ in `[0, ∞]` with respect to `κ`.
-/
theorem cfbObjective_kernelMix_le
    [StandardBorelSpace 𝒳] [Nonempty 𝒳] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    (μ : Measure ((𝒮 × 𝒯) × 𝒳)) [IsFiniteMeasure μ] {a b : ℝ≥0} (hab : a + b = 1)
    (κ₁ κ₂ : Kernel 𝒳 𝒴) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂] :
    mutualInfoRV cfbS cfbY (sourceChannelLaw μ (kernelMix hab κ₁ κ₂)) +
        condMutualInfoRV cfbX cfbY cfbST (sourceChannelLaw μ (kernelMix hab κ₁ κ₂)) ≤
      (a : ℝ≥0∞) * (mutualInfoRV cfbS cfbY (sourceChannelLaw μ κ₁) +
          condMutualInfoRV cfbX cfbY cfbST (sourceChannelLaw μ κ₁)) +
        (b : ℝ≥0∞) * (mutualInfoRV cfbS cfbY (sourceChannelLaw μ κ₂) +
          condMutualInfoRV cfbX cfbY cfbST (sourceChannelLaw μ κ₂)) := by
  calc
    mutualInfoRV cfbS cfbY (sourceChannelLaw μ (kernelMix hab κ₁ κ₂)) +
        condMutualInfoRV cfbX cfbY cfbST (sourceChannelLaw μ (kernelMix hab κ₁ κ₂))
      ≤ ((a : ℝ≥0∞) * mutualInfoRV cfbS cfbY (sourceChannelLaw μ κ₁) +
          (b : ℝ≥0∞) * mutualInfoRV cfbS cfbY (sourceChannelLaw μ κ₂)) +
        ((a : ℝ≥0∞) * condMutualInfoRV cfbX cfbY cfbST (sourceChannelLaw μ κ₁) +
          (b : ℝ≥0∞) * condMutualInfoRV cfbX cfbY cfbST (sourceChannelLaw μ κ₂)) :=
        add_le_add (mutualInfoRV_cfbS_cfbY_kernelMix_le μ hab κ₁ κ₂)
          (condMutualInfoRV_cfbX_cfbY_cfbST_kernelMix_le μ hab κ₁ κ₂)
    _ = (a : ℝ≥0∞) * (mutualInfoRV cfbS cfbY (sourceChannelLaw μ κ₁) +
          condMutualInfoRV cfbX cfbY cfbST (sourceChannelLaw μ κ₁)) +
        (b : ℝ≥0∞) * (mutualInfoRV cfbS cfbY (sourceChannelLaw μ κ₂) +
          condMutualInfoRV cfbX cfbY cfbST (sourceChannelLaw μ κ₂)) := by
        rw [mul_add, mul_add, add_add_add_comm]

/-- Real-valued convexity of the CFB objective $I(S; Y) + I(X; Y \mid S, T)$ in `κ` when all
component terms are finite. -/
theorem toReal_cfbObjective_kernelMix_le
    [StandardBorelSpace 𝒳] [Nonempty 𝒳] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    (μ : Measure ((𝒮 × 𝒯) × 𝒳)) [IsFiniteMeasure μ] {a b : ℝ≥0} (hab : a + b = 1)
    (κ₁ κ₂ : Kernel 𝒳 𝒴) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    (hS₁ : mutualInfoRV cfbS cfbY (sourceChannelLaw μ κ₁) ≠ ∞)
    (hS₂ : mutualInfoRV cfbS cfbY (sourceChannelLaw μ κ₂) ≠ ∞)
    (hX₁ : condMutualInfoRV cfbX cfbY cfbST (sourceChannelLaw μ κ₁) ≠ ∞)
    (hX₂ : condMutualInfoRV cfbX cfbY cfbST (sourceChannelLaw μ κ₂) ≠ ∞) :
    (mutualInfoRV cfbS cfbY (sourceChannelLaw μ (kernelMix hab κ₁ κ₂)) +
        condMutualInfoRV cfbX cfbY cfbST (sourceChannelLaw μ (kernelMix hab κ₁ κ₂))).toReal ≤
      (a : ℝ) * (mutualInfoRV cfbS cfbY (sourceChannelLaw μ κ₁) +
          condMutualInfoRV cfbX cfbY cfbST (sourceChannelLaw μ κ₁)).toReal +
        (b : ℝ) * (mutualInfoRV cfbS cfbY (sourceChannelLaw μ κ₂) +
          condMutualInfoRV cfbX cfbY cfbST (sourceChannelLaw μ κ₂)).toReal := by
  have h1 := ENNReal.add_ne_top.mpr ⟨hS₁, hX₁⟩
  have h2 := ENNReal.add_ne_top.mpr ⟨hS₂, hX₂⟩
  have htop := ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := a)) h1,
      ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := b)) h2⟩
  refine (ENNReal.toReal_mono htop (cfbObjective_kernelMix_le μ hab κ₁ κ₂)).trans_eq ?_
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top h1)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top h2),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]

/-- Convexity of the CFB channel Lagrangian at $\lambda = 0$ (`cfbChannelLagrangian μ · 0`, which
equals $(I(S; Y))_{\mathbb{R}} + (I(X; Y \mid S, T))_{\mathbb{R}}$) in `κ`. -/
theorem cfbChannelLagrangian_zero_kernelMix_le
    [StandardBorelSpace 𝒯] [Nonempty 𝒯] [StandardBorelSpace 𝒳] [Nonempty 𝒳]
    [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    (μ : Measure ((𝒮 × 𝒯) × 𝒳)) [IsFiniteMeasure μ] {a b : ℝ≥0} (hab : a + b = 1)
    (κ₁ κ₂ : Kernel 𝒳 𝒴) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    (hS₁ : mutualInfoRV cfbS cfbY (sourceChannelLaw μ κ₁) ≠ ∞)
    (hS₂ : mutualInfoRV cfbS cfbY (sourceChannelLaw μ κ₂) ≠ ∞)
    (hX₁ : condMutualInfoRV cfbX cfbY cfbST (sourceChannelLaw μ κ₁) ≠ ∞)
    (hX₂ : condMutualInfoRV cfbX cfbY cfbST (sourceChannelLaw μ κ₂) ≠ ∞) :
    cfbChannelLagrangian μ (kernelMix hab κ₁ κ₂) 0 ≤
      (a : ℝ) * cfbChannelLagrangian μ κ₁ 0 + (b : ℝ) * cfbChannelLagrangian μ κ₂ 0 := by
  have hS := toReal_mutualInfoRV_cfbS_cfbY_kernelMix_le μ hab κ₁ κ₂ hS₁ hS₂
  have hX := toReal_condMutualInfoRV_cfbX_cfbY_cfbST_kernelMix_le μ hab κ₁ κ₂ hX₁ hX₂
  have hST_eq : (fun q : ((𝒮 × 𝒯) × 𝒳) × 𝒴 ↦ (cfbS q, cfbT q)) = cfbST := rfl
  simp only [cfbChannelLagrangian_def, cfbLagrangian_def, hST_eq, zero_mul, sub_zero]
  linarith

/-- Under `sourceChannelLaw μ κ`, the joint Markov property $(S, T) \perp Y \mid X$
($p_{Y|X,S,T} = p_{Y|X}$) holds automatically on standard Borel spaces. -/
theorem condIndepFun_cfb_sourceChannelLaw
    [StandardBorelSpace 𝒮] [StandardBorelSpace 𝒯]
    [StandardBorelSpace 𝒳] [StandardBorelSpace 𝒴]
    (μ : Measure ((𝒮 × 𝒯) × 𝒳)) [IsFiniteMeasure μ] (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] :
    cfbST ⟂ᵢ[cfbX, measurable_cfbX; sourceChannelLaw μ κ] cfbY :=
  condIndepFun_sourceChannelLaw μ κ

/-- Under `sourceChannelLaw μ κ`, the joint conditional mutual information $I((S, T); Y \mid X)$
and both marginal conditional mutual informations $I(S; Y \mid X)$ and $I(T; Y \mid X)$ vanish. -/
theorem condMutualInfoRV_cfb_sourceChannelLaw_eq_zero
    [StandardBorelSpace 𝒮] [Nonempty 𝒮] [StandardBorelSpace 𝒯] [Nonempty 𝒯]
    [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    (μ : Measure ((𝒮 × 𝒯) × 𝒳)) [IsFiniteMeasure μ] (κ : Kernel 𝒳 𝒴) [IsMarkovKernel κ] :
    condMutualInfoRV cfbST cfbY cfbX (sourceChannelLaw μ κ) = 0 ∧
      condMutualInfoRV cfbS cfbY cfbX (sourceChannelLaw μ κ) = 0 ∧
      condMutualInfoRV cfbT cfbY cfbX (sourceChannelLaw μ κ) = 0 :=
  ⟨condMutualInfoRV_sourceChannelLaw_eq_zero μ κ measurable_id,
    condMutualInfoRV_sourceChannelLaw_eq_zero μ κ measurable_fst,
    condMutualInfoRV_sourceChannelLaw_eq_zero μ κ measurable_snd⟩

end Lemma1CFB

/-! ### Propositions 4 and 5: Structural concave constraints and finite witnesses -/

section NonConvexityStructure

variable {𝒮 𝒯 𝒳 𝒴 : Type*}
  [MeasurableSpace 𝒮] [MeasurableSpace 𝒯] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]

/-- **Proposition 4 (structural concavity of CPF constraint)**: for fixed `μ` on `𝒮 × 𝒳`,
$-I(X; Y \mid S)$ is concave in `κ`, so the constraint $I(X; Y \mid S) \ge r$ (equivalently
$-I(X; Y \mid S) \le -r$) is a sublevel set of a concave function. -/
theorem cpf_neg_constraint_concave
    [StandardBorelSpace 𝒳] [Nonempty 𝒳] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    (μ : Measure (𝒮 × 𝒳)) [IsFiniteMeasure μ] {a b : ℝ≥0} (hab : a + b = 1)
    (κ₁ κ₂ : Kernel 𝒳 𝒴) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    (h₁ : condMutualInfoRV cpfX cpfY cpfS (sourceChannelLaw μ κ₁) ≠ ∞)
    (h₂ : condMutualInfoRV cpfX cpfY cpfS (sourceChannelLaw μ κ₂) ≠ ∞) :
    (a : ℝ) * (-(condMutualInfoRV cpfX cpfY cpfS (sourceChannelLaw μ κ₁)).toReal) +
        (b : ℝ) * (-(condMutualInfoRV cpfX cpfY cpfS (sourceChannelLaw μ κ₂)).toReal) ≤
      -((condMutualInfoRV cpfX cpfY cpfS (sourceChannelLaw μ (kernelMix hab κ₁ κ₂))).toReal) := by
  have hconv := toReal_condMutualInfoRV_cpfX_cpfY_cpfS_kernelMix_le μ hab κ₁ κ₂ h₁ h₂
  linarith

private lemma ennreal_convex_lower_bound {x y₁ y₂ : ℝ≥0∞} {a b : ℝ≥0} (hab : a + b = 1)
    (h₁ : x ≤ y₁) (h₂ : x ≤ y₂) :
    x ≤ (a : ℝ≥0∞) * y₁ + (b : ℝ≥0∞) * y₂ := by
  calc
    x = ((a + b : ℝ≥0) : ℝ≥0∞) * x := by rw [hab, ENNReal.coe_one, one_mul]
    _ = (a : ℝ≥0∞) * x + (b : ℝ≥0∞) * x := by rw [ENNReal.coe_add, add_mul]
    _ ≤ (a : ℝ≥0∞) * y₁ + (b : ℝ≥0∞) * y₂ :=
        add_le_add (mul_le_mul_right h₁ _) (mul_le_mul_right h₂ _)

/-- Feasibility of `κ₁` and `κ₂` for the CPF constraint bounds the convex combination from below
by `ENNReal.ofReal r`, whereas convexity bounds the mixture value `I_mix` from above by the same
convex combination; consequently, any strict convexity drop below `ENNReal.ofReal r` violates
feasibility of `kernelMix hab κ₁ κ₂`. -/
theorem cpf_feasible_convexMix_upper_bound
    [StandardBorelSpace 𝒳] [Nonempty 𝒳] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    (μ : Measure (𝒮 × 𝒳)) [IsFiniteMeasure μ] {r : ℝ} {a b : ℝ≥0} (hab : a + b = 1)
    (κ₁ κ₂ : Kernel 𝒳 𝒴) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    (hf₁ : IsCPFFeasible μ r κ₁) (hf₂ : IsCPFFeasible μ r κ₂) :
    ENNReal.ofReal r ≤
        (a : ℝ≥0∞) * condMutualInfoRV cpfX cpfY cpfS (sourceChannelLaw μ κ₁) +
          (b : ℝ≥0∞) * condMutualInfoRV cpfX cpfY cpfS (sourceChannelLaw μ κ₂) ∧
      condMutualInfoRV cpfX cpfY cpfS (sourceChannelLaw μ (kernelMix hab κ₁ κ₂)) ≤
        (a : ℝ≥0∞) * condMutualInfoRV cpfX cpfY cpfS (sourceChannelLaw μ κ₁) +
          (b : ℝ≥0∞) * condMutualInfoRV cpfX cpfY cpfS (sourceChannelLaw μ κ₂) := by
  rw [isCPFFeasible_def] at hf₁ hf₂
  exact ⟨ennreal_convex_lower_bound hab hf₁ hf₂,
    condMutualInfoRV_cpfX_cpfY_cpfS_kernelMix_le μ hab κ₁ κ₂⟩

/-- **Proposition 5 (structural concavity of CFB constraint)**: for fixed `μ` on `(𝒮 × 𝒯) × 𝒳`,
$-I(T; Y \mid S)$ is concave in `κ`, so the constraint $I(T; Y \mid S) \ge r$ (equivalently
$-I(T; Y \mid S) \le -r$) is a sublevel set of a concave function. -/
theorem cfb_neg_constraint_concave
    [StandardBorelSpace 𝒯] [Nonempty 𝒯] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    (μ : Measure ((𝒮 × 𝒯) × 𝒳)) [IsFiniteMeasure μ] {a b : ℝ≥0} (hab : a + b = 1)
    (κ₁ κ₂ : Kernel 𝒳 𝒴) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    (h₁ : condMutualInfoRV cfbT cfbY cfbS (sourceChannelLaw μ κ₁) ≠ ∞)
    (h₂ : condMutualInfoRV cfbT cfbY cfbS (sourceChannelLaw μ κ₂) ≠ ∞) :
    (a : ℝ) * (-(condMutualInfoRV cfbT cfbY cfbS (sourceChannelLaw μ κ₁)).toReal) +
        (b : ℝ) * (-(condMutualInfoRV cfbT cfbY cfbS (sourceChannelLaw μ κ₂)).toReal) ≤
      -((condMutualInfoRV cfbT cfbY cfbS (sourceChannelLaw μ (kernelMix hab κ₁ κ₂))).toReal) := by
  have hconv := toReal_condMutualInfoRV_cfbT_cfbY_cfbS_kernelMix_le μ hab κ₁ κ₂ h₁ h₂
  linarith

/-- Feasibility of `κ₁` and `κ₂` for the CFB constraint bounds the convex combination from below
by `ENNReal.ofReal r`, whereas convexity bounds the mixture value `I_mix` from above. -/
theorem cfb_feasible_convexMix_upper_bound
    [StandardBorelSpace 𝒯] [Nonempty 𝒯] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    (μ : Measure ((𝒮 × 𝒯) × 𝒳)) [IsFiniteMeasure μ] {r : ℝ} {a b : ℝ≥0} (hab : a + b = 1)
    (κ₁ κ₂ : Kernel 𝒳 𝒴) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    (hf₁ : IsCFBFeasible μ r κ₁) (hf₂ : IsCFBFeasible μ r κ₂) :
    ENNReal.ofReal r ≤
        (a : ℝ≥0∞) * condMutualInfoRV cfbT cfbY cfbS (sourceChannelLaw μ κ₁) +
          (b : ℝ≥0∞) * condMutualInfoRV cfbT cfbY cfbS (sourceChannelLaw μ κ₂) ∧
      condMutualInfoRV cfbT cfbY cfbS (sourceChannelLaw μ (kernelMix hab κ₁ κ₂)) ≤
        (a : ℝ≥0∞) * condMutualInfoRV cfbT cfbY cfbS (sourceChannelLaw μ κ₁) +
          (b : ℝ≥0∞) * condMutualInfoRV cfbT cfbY cfbS (sourceChannelLaw μ κ₂) := by
  rw [isCFBFeasible_def] at hf₁ hf₂
  exact ⟨ennreal_convex_lower_bound hab hf₁ hf₂,
    condMutualInfoRV_cfbT_cfbY_cfbS_kernelMix_le μ hab κ₁ κ₂⟩

end NonConvexityStructure

section NonConvexityWitnesses

private lemma mutualInfoRV_sourceChannelLaw_snd_eq {α γ β : Type*}
    [MeasurableSpace α] [MeasurableSpace γ] [MeasurableSpace β]
    (μ : Measure (α × γ)) [IsFiniteMeasure μ] (κ : Kernel γ β) [IsMarkovKernel κ] :
    mutualInfoRV (fun q : (α × γ) × β ↦ q.1.2) (fun q : (α × γ) × β ↦ q.2)
        (sourceChannelLaw μ κ) =
      channelMutualInfo (μ.map Prod.snd) κ := by
  let φ : (α × γ) × β → γ × β := fun q ↦ (q.1.2, q.2)
  have hφ : Measurable φ := measurable_fst.snd.prodMk measurable_snd
  have hmap : (sourceChannelLaw μ κ).map φ = (μ.map Prod.snd) ⊗ₘ κ := by
    ext s hs
    rw [Measure.map_apply hφ hs, sourceChannelLaw_def,
      Measure.compProd_apply (hφ hs), Measure.compProd_apply hs,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hs) measurable_snd]
    refine lintegral_congr fun p ↦ ?_
    rw [Kernel.comap_apply]
    rfl
  rw [mutualInfoRV_def, channelMutualInfo_def]
  exact congrArg mutualInfo hmap

private lemma mutualInfoRV_sourceChannelLaw_prod_fst_eq_zero {α γ β : Type*}
    [MeasurableSpace α] [MeasurableSpace γ] [MeasurableSpace β]
    (ν₁ : Measure α) [IsProbabilityMeasure ν₁] (ν₂ : Measure γ) [IsProbabilityMeasure ν₂]
    (κ : Kernel γ β) [IsMarkovKernel κ] :
    mutualInfoRV (fun q : (α × γ) × β ↦ q.1.1) Prod.snd (sourceChannelLaw (ν₁.prod ν₂) κ) =
      0 := by
  let φ : (α × γ) × β → α × β := fun q ↦ (q.1.1, q.2)
  have hφ : Measurable φ := measurable_fst.fst.prodMk measurable_snd
  have hmap : (sourceChannelLaw (ν₁.prod ν₂) κ).map φ = ν₁.prod (κ ∘ₘ ν₂) := by
    ext s hs
    rw [Measure.map_apply hφ hs, sourceChannelLaw_def, Measure.compProd_apply (hφ hs),
      Measure.prod_apply hs]
    have hmeas_inner : Measurable fun p : α × γ ↦ κ p.2 {y : β | (p.1, y) ∈ s} := by
      let κ' : Kernel (α × γ) β := κ.comap Prod.snd measurable_snd
      have hfun : (fun p : α × γ ↦ κ p.2 {y : β | (p.1, y) ∈ s}) =
          fun p : α × γ ↦ κ' p (Prod.mk p ⁻¹' (φ ⁻¹' s)) := by
        ext p
        rw [Kernel.comap_apply]
        rfl
      rw [hfun]
      exact κ'.measurable_kernel_prodMk_left (hφ hs)
    calc
      ∫⁻ p : α × γ, (κ.comap Prod.snd measurable_snd) p {y : β | (p.1, y) ∈ s} ∂(ν₁.prod ν₂)
        = ∫⁻ p : α × γ, κ p.2 {y : β | (p.1, y) ∈ s} ∂(ν₁.prod ν₂) := by
          refine lintegral_congr fun p ↦ ?_
          rw [Kernel.comap_apply]
      _ = ∫⁻ a : α, ∫⁻ x : γ, κ x (Prod.mk a ⁻¹' s) ∂ν₂ ∂ν₁ := by
          rw [lintegral_prod _ hmeas_inner.aemeasurable]
          rfl
      _ = ∫⁻ a : α, (κ ∘ₘ ν₂) (Prod.mk a ⁻¹' s) ∂ν₁ := by
          refine lintegral_congr fun a ↦ ?_
          rw [Measure.bind_apply (measurable_prodMk_left hs) (Kernel.aemeasurable _)]
  have hprob : IsProbabilityMeasure (κ ∘ₘ ν₂) := ⟨by
    rw [Measure.bind_apply MeasurableSet.univ (Kernel.aemeasurable _)]
    simp⟩
  rw [mutualInfoRV_def]
  change mutualInfo ((sourceChannelLaw (ν₁.prod ν₂) κ).map φ) = 0
  rw [hmap, mutualInfo_prod]

private lemma channelMutualInfo_uniformBoolMeasure_not (hnot : Measurable Bool.not) :
    channelMutualInfo uniformBoolMeasure (Kernel.deterministic Bool.not hnot) =
      ENNReal.ofReal (Real.log 2) := by
  let κ₁ : Kernel Bool Bool := Kernel.id
  let κ₂ : Kernel Bool Bool := Kernel.deterministic Bool.not hnot
  have hκ₁ := channelMutualInfo_uniformBoolMeasure_id
  have hcomp₂ : uniformBoolMeasure ⊗ₘ κ₂ =
      (uniformBoolMeasure ⊗ₘ κ₁).map (Prod.map id Bool.not) := by
    rw [Measure.compProd_deterministic hnot, Measure.compProd_id,
      Measure.map_map (measurable_id.prodMap hnot) (measurable_id.prod measurable_id)]
    rfl
  have hinv : uniformBoolMeasure ⊗ₘ κ₁ =
      (uniformBoolMeasure ⊗ₘ κ₂).map (Prod.map id Bool.not) := by
    rw [hcomp₂, Measure.map_map (measurable_id.prodMap hnot) (measurable_id.prodMap hnot)]
    have hcomp_id : (Prod.map id Bool.not ∘ Prod.map id Bool.not : Bool × Bool → Bool × Bool) =
        id := by ext ⟨x, y⟩ <;> simp
    rw [hcomp_id, Measure.map_id]
  rw [channelMutualInfo_def]
  refine le_antisymm ?_ ?_
  · rw [hcomp₂, ← hκ₁, channelMutualInfo_def]
    exact mutualInfo_map_prodMap_le _ measurable_id hnot
  · rw [← hκ₁, channelMutualInfo_def, hinv]
    exact mutualInfo_map_prodMap_le _ measurable_id hnot

private lemma kernelMix_id_not_bool_eq_const (hnot : Measurable Bool.not)
    (hab : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1) :
    kernelMix hab (Kernel.id : Kernel Bool Bool) (Kernel.deterministic Bool.not hnot) =
      Kernel.const Bool uniformBoolMeasure := by
  ext b
  rw [kernelMix_apply, Kernel.const_apply, Kernel.id_apply,
    Kernel.deterministic_apply hnot, uniformBoolMeasure_eq_smul_dirac]
  cases b <;> simp [add_comm]

private lemma condMutualInfoRV_uniformBoolProd_eq (κ : Kernel Bool Bool) [IsMarkovKernel κ] :
    condMutualInfoRV cpfX cpfY cpfS
        (sourceChannelLaw (uniformBoolMeasure.prod uniformBoolMeasure) κ) =
      channelMutualInfo uniformBoolMeasure κ := by
  let μ : Measure (Bool × Bool) := uniformBoolMeasure.prod uniformBoolMeasure
  have hdiag := sourceChannelLaw_cpf_infoDiagram μ κ
  have hSY : mutualInfoRV cpfS cpfY (sourceChannelLaw μ κ) = 0 :=
    mutualInfoRV_sourceChannelLaw_prod_fst_eq_zero uniformBoolMeasure uniformBoolMeasure κ
  have hμ_snd : μ.map Prod.snd = uniformBoolMeasure := by
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hXY : mutualInfoRV cpfX cpfY (sourceChannelLaw μ κ) =
      channelMutualInfo uniformBoolMeasure κ := by
    rw [← hμ_snd]; exact mutualInfoRV_sourceChannelLaw_snd_eq μ κ
  rw [hSY, zero_add, hXY] at hdiag
  exact hdiag.symm

/-- **Proposition 4 witness on `Bool` (Appendix G)**: for independent uniform binary
`S, X ~ Unif(Bool)` and threshold $r = \log 2$, both the identity channel `Kernel.id` and the
bit-flip channel `Kernel.deterministic Bool.not` are CPF-feasible ($I(X; Y \mid S) = \log 2$ and
$\mathcal{L}_{\mathrm{CPF}}(\kappa_1, 1) = -\log 2 < 0$), yet their midpoint mixture
`kernelMix hab κ₁ κ₂` is the constant uniform channel with $I(X; Y \mid S) = 0 < \log 2$, so the
CPF feasible set is not convex. -/
theorem exists_bool_cpf_feasible_nonconvex :
    ∃ (μ : Measure (Bool × Bool)) (_ : IsProbabilityMeasure μ)
      (r : ℝ) (κ₁ κ₂ : Kernel Bool Bool) (_ : IsMarkovKernel κ₁) (_ : IsMarkovKernel κ₂)
      (a b : ℝ≥0) (hab : a + b = 1),
      0 < r ∧
      IsCPFFeasible μ r κ₁ ∧ IsCPFFeasible μ r κ₂ ∧
      ¬ IsCPFFeasible μ r (kernelMix hab κ₁ κ₂) ∧
      condMutualInfoRV cpfX cpfY cpfS (sourceChannelLaw μ κ₁) = ENNReal.ofReal (Real.log 2) ∧
      condMutualInfoRV cpfX cpfY cpfS (sourceChannelLaw μ κ₂) = ENNReal.ofReal (Real.log 2) ∧
      condMutualInfoRV cpfX cpfY cpfS (sourceChannelLaw μ (kernelMix hab κ₁ κ₂)) = 0 ∧
      cpfChannelLagrangian μ κ₁ 1 < 0 ∧
      (condMutualInfoRV cpfX cpfY cpfS (sourceChannelLaw μ (kernelMix hab κ₁ κ₂))).toReal <
        (a : ℝ) * (condMutualInfoRV cpfX cpfY cpfS (sourceChannelLaw μ κ₁)).toReal +
          (b : ℝ) * (condMutualInfoRV cpfX cpfY cpfS (sourceChannelLaw μ κ₂)).toReal := by
  have hnot : Measurable Bool.not := measurable_of_countable Bool.not
  let μ : Measure (Bool × Bool) := uniformBoolMeasure.prod uniformBoolMeasure
  let κ₁ : Kernel Bool Bool := Kernel.id
  let κ₂ : Kernel Bool Bool := Kernel.deterministic Bool.not hnot
  have hab : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 := by norm_num
  have hI₁ : condMutualInfoRV cpfX cpfY cpfS (sourceChannelLaw μ κ₁) =
      ENNReal.ofReal (Real.log 2) := by
    rw [condMutualInfoRV_uniformBoolProd_eq κ₁, channelMutualInfo_uniformBoolMeasure_id]
  have hI₂ : condMutualInfoRV cpfX cpfY cpfS (sourceChannelLaw μ κ₂) =
      ENNReal.ofReal (Real.log 2) := by
    rw [condMutualInfoRV_uniformBoolProd_eq κ₂]
    exact channelMutualInfo_uniformBoolMeasure_not hnot
  have hImix : condMutualInfoRV cpfX cpfY cpfS
      (sourceChannelLaw μ (kernelMix hab κ₁ κ₂)) = 0 := by
    rw [condMutualInfoRV_uniformBoolProd_eq (kernelMix hab κ₁ κ₂),
      kernelMix_id_not_bool_eq_const hnot hab, channelMutualInfo_const]
  have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlag : cpfChannelLagrangian μ κ₁ 1 < 0 := by
    have hSY₁ : mutualInfoRV cpfS cpfY (sourceChannelLaw μ κ₁) = 0 :=
      mutualInfoRV_sourceChannelLaw_prod_fst_eq_zero uniformBoolMeasure uniformBoolMeasure κ₁
    rw [cpfChannelLagrangian_def, cpfLagrangian_def, hSY₁, hI₁, ENNReal.toReal_zero,
      ENNReal.toReal_ofReal hlog_pos.le, one_mul, zero_sub, neg_lt_zero]
    exact hlog_pos
  have hnot_feas : ¬ IsCPFFeasible μ (Real.log 2) (kernelMix hab κ₁ κ₂) := by
    rw [isCPFFeasible_def, hImix, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero]
    exact not_le_of_gt hlog_pos
  refine ⟨μ, inferInstance, Real.log 2, κ₁, κ₂, inferInstance, inferInstance,
    2⁻¹, 2⁻¹, hab, hlog_pos, by rw [isCPFFeasible_def, hI₁], by rw [isCPFFeasible_def, hI₂],
    hnot_feas, hI₁, hI₂, hImix, hlag, ?_⟩
  rw [hImix, hI₁, hI₂, ENNReal.toReal_zero, ENNReal.toReal_ofReal hlog_pos.le]
  norm_num; exact hlog_pos

/-- **Proposition 5 witness on `Bool` (Appendix G)**: taking
$S \sim \mathrm{Unif}(\mathrm{Bool})$ independent of $X \sim \mathrm{Unif}(\mathrm{Bool})$ with
$T = X$ and threshold $r = \log 2$, both `Kernel.id` and `Kernel.deterministic Bool.not` are
CFB-feasible ($I(T; Y \mid S) = \log 2$, $\mathcal{L}_{\mathrm{CFB}}(\kappa_1, 1) = -\log 2 < 0$),
yet their midpoint mixture `kernelMix hab κ₁ κ₂` has $I(T; Y \mid S) = 0 < \log 2$, so the CFB
feasible set is not convex. -/
theorem exists_bool_cfb_feasible_nonconvex :
    ∃ (μ : Measure ((Bool × Bool) × Bool)) (_ : IsProbabilityMeasure μ)
      (r : ℝ) (κ₁ κ₂ : Kernel Bool Bool) (_ : IsMarkovKernel κ₁) (_ : IsMarkovKernel κ₂)
      (a b : ℝ≥0) (hab : a + b = 1),
      0 < r ∧
      IsCFBFeasible μ r κ₁ ∧ IsCFBFeasible μ r κ₂ ∧
      ¬ IsCFBFeasible μ r (kernelMix hab κ₁ κ₂) ∧
      condMutualInfoRV cfbT cfbY cfbS (sourceChannelLaw μ κ₁) = ENNReal.ofReal (Real.log 2) ∧
      condMutualInfoRV cfbT cfbY cfbS (sourceChannelLaw μ κ₂) = ENNReal.ofReal (Real.log 2) ∧
      condMutualInfoRV cfbT cfbY cfbS (sourceChannelLaw μ (kernelMix hab κ₁ κ₂)) = 0 ∧
      cfbChannelLagrangian μ κ₁ 1 < 0 ∧
      (condMutualInfoRV cfbT cfbY cfbS (sourceChannelLaw μ (kernelMix hab κ₁ κ₂))).toReal <
        (a : ℝ) * (condMutualInfoRV cfbT cfbY cfbS (sourceChannelLaw μ κ₁)).toReal +
          (b : ℝ) * (condMutualInfoRV cfbT cfbY cfbS (sourceChannelLaw μ κ₂)).toReal := by
  have hnot : Measurable Bool.not := measurable_of_countable Bool.not
  let μ₀ : Measure (Bool × Bool) := uniformBoolMeasure.prod uniformBoolMeasure
  let φ : Bool × Bool → (Bool × Bool) × Bool := fun p ↦ ((p.1, p.2), p.2)
  have hφ : Measurable φ := measurable_of_countable φ
  let μ : Measure ((Bool × Bool) × Bool) := μ₀.map φ
  let κ₁ : Kernel Bool Bool := Kernel.id
  let κ₂ : Kernel Bool Bool := Kernel.deterministic Bool.not hnot
  have hab : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 := by norm_num
  let proj : ((Bool × Bool) × Bool) × Bool → (Bool × Bool) × Bool :=
    fun q ↦ ((cfbS q, cfbT q), cfbY q)
  have hproj : Measurable proj := measurable_of_countable proj
  have hmap_cpf : ∀ (κ : Kernel Bool Bool) [IsMarkovKernel κ],
      (sourceChannelLaw μ κ).map proj = sourceChannelLaw μ₀ κ := fun κ _ ↦ by
    ext s hs
    rw [Measure.map_apply hproj hs, sourceChannelLaw_def, sourceChannelLaw_def,
      Measure.compProd_apply (hproj hs), Measure.compProd_apply hs]
    let κ' : Kernel ((Bool × Bool) × Bool) Bool := κ.comap Prod.snd measurable_snd
    rw [lintegral_map (κ'.measurable_kernel_prodMk_left (hproj hs)) hφ]
    refine lintegral_congr fun p ↦ ?_
    rw [Kernel.comap_apply, Kernel.comap_apply]
    rfl
  have htransfer : ∀ (κ : Kernel Bool Bool) [IsMarkovKernel κ],
      condMutualInfoRV cfbT cfbY cfbS (sourceChannelLaw μ κ) =
        condMutualInfoRV cpfX cpfY cpfS (sourceChannelLaw μ₀ κ) := fun κ _ ↦ by
    have hlaw : (sourceChannelLaw μ κ).map (fun q ↦ (cfbS q, (cfbT q, cfbY q))) =
        (sourceChannelLaw μ₀ κ).map (fun r ↦ (cpfS r, (cpfX r, cpfY r))) := by
      rw [← hmap_cpf κ, Measure.map_map (by fun_prop) hproj]; rfl
    have hcongr : ∀ {m₁ m₂ : Measure (Bool × (Bool × Bool))}
        [IsFiniteMeasure m₁] [IsFiniteMeasure m₂], m₁ = m₂ →
        ∫⁻ z, mutualInfo (m₁.condKernel z) ∂m₁.fst =
          ∫⁻ z, mutualInfo (m₂.condKernel z) ∂m₂.fst := by rintro m₁ m₂ _ _ rfl; rfl
    rw [condMutualInfoRV_def, condMutualInfoRV_def]
    exact hcongr hlaw
  have hI₁ : condMutualInfoRV cfbT cfbY cfbS (sourceChannelLaw μ κ₁) =
      ENNReal.ofReal (Real.log 2) := by
    rw [htransfer κ₁, condMutualInfoRV_uniformBoolProd_eq κ₁,
      channelMutualInfo_uniformBoolMeasure_id]
  have hI₂ : condMutualInfoRV cfbT cfbY cfbS (sourceChannelLaw μ κ₂) =
      ENNReal.ofReal (Real.log 2) := by
    rw [htransfer κ₂, condMutualInfoRV_uniformBoolProd_eq κ₂]
    exact channelMutualInfo_uniformBoolMeasure_not hnot
  have hImix : condMutualInfoRV cfbT cfbY cfbS
      (sourceChannelLaw μ (kernelMix hab κ₁ κ₂)) = 0 := by
    rw [htransfer (kernelMix hab κ₁ κ₂),
      condMutualInfoRV_uniformBoolProd_eq (kernelMix hab κ₁ κ₂),
      kernelMix_id_not_bool_eq_const hnot hab, channelMutualInfo_const]
  have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlag : cfbChannelLagrangian μ κ₁ 1 < 0 := by
    have hSY₁ : mutualInfoRV cfbS cfbY (sourceChannelLaw μ κ₁) = 0 := by
      have hmap : (sourceChannelLaw μ κ₁).map (fun q ↦ (cfbS q, cfbY q)) =
          (sourceChannelLaw μ₀ κ₁).map (fun r ↦ (cpfS r, cpfY r)) := by
        rw [← hmap_cpf κ₁, Measure.map_map (by fun_prop) hproj]; rfl
      rw [mutualInfoRV_def, hmap, ← mutualInfoRV_def]
      exact mutualInfoRV_sourceChannelLaw_prod_fst_eq_zero uniformBoolMeasure uniformBoolMeasure κ₁
    have hμ_snd : μ.map Prod.snd = uniformBoolMeasure := by
      rw [Measure.map_map measurable_snd hφ]
      change μ₀.map Prod.snd = uniformBoolMeasure
      rw [Measure.map_snd_prod, measure_univ, one_smul]
    have hXY₁ : mutualInfoRV cfbX cfbY (sourceChannelLaw μ κ₁) =
        ENNReal.ofReal (Real.log 2) := by
      change mutualInfoRV (fun q : ((Bool × Bool) × Bool) × Bool ↦ q.1.2)
          (fun q ↦ q.2) (sourceChannelLaw μ κ₁) = ENNReal.ofReal (Real.log 2)
      rw [mutualInfoRV_sourceChannelLaw_snd_eq μ κ₁, hμ_snd,
        channelMutualInfo_uniformBoolMeasure_id]
    have hdiag₁ := sourceChannelLaw_cfb_infoDiagram μ κ₁
    rw [hXY₁, hSY₁, hI₁, zero_add] at hdiag₁
    have hXST₁ : condMutualInfoRV cfbX cfbY cfbST (sourceChannelLaw μ κ₁) = 0 := by
      have hsub := hdiag₁.symm
      nth_rw 2 [← add_zero (ENNReal.ofReal (Real.log 2))] at hsub
      exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp hsub
    have hST_eq : (fun q : ((Bool × Bool) × Bool) × Bool ↦ (cfbS q, cfbT q)) = cfbST := rfl
    rw [cfbChannelLagrangian_def, cfbLagrangian_def, hST_eq, hSY₁, hXST₁, hI₁,
      ENNReal.toReal_zero, add_zero, ENNReal.toReal_ofReal hlog_pos.le, one_mul, zero_sub,
      neg_lt_zero]
    exact hlog_pos
  have hnot_feas : ¬ IsCFBFeasible μ (Real.log 2) (kernelMix hab κ₁ κ₂) := by
    rw [isCFBFeasible_def, hImix, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero]
    exact not_le_of_gt hlog_pos
  refine ⟨μ, inferInstance, Real.log 2, κ₁, κ₂, inferInstance, inferInstance,
    2⁻¹, 2⁻¹, hab, hlog_pos, by rw [isCFBFeasible_def, hI₁], by rw [isCFBFeasible_def, hI₂],
    hnot_feas, hI₁, hI₂, hImix, hlag, ?_⟩
  rw [hImix, hI₁, hI₂, ENNReal.toReal_zero, ENNReal.toReal_ofReal hlog_pos.le]
  norm_num; exact hlog_pos

end NonConvexityWitnesses

end Papers.arxiv_2006_06332
end
