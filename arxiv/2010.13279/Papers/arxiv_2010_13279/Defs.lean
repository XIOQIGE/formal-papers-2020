module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Gallo, G. Iacobelli, G. Ost, D.Y.
   Takahashi, "Self-Switching Markov Chains: Emerging dominance phenomena", arXiv:2010.13279,
   https://arxiv.org/abs/2010.13279, DOI: https://doi.org/10.1016/j.spa.2021.10.001. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.Metastability.Pathwise
public import PaperLib.Probability.RandomWalk.GamblerRuin.IntegerWalk
public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.Probability.Distributions.Bernoulli.Measurability

/-!
# Core Definitions for Self-Switching Markov Chains and SSERW Models

This module defines the shared mathematical objects of Gallo, Iacobelli, Ost, and Takahashi,
*Self-Switching Markov Chains: emerging dominance phenomena* (`arXiv:2010.13279`, SPA 2022) under
standard Lean axioms, together with immediate rewriting APIs for downstream sections:

1. **Self-Switching Markov Chains (Section 2.1, `\label{sec:model}`)**:
   - `envKernel`: the `θ`-environment Markov kernel `Q^(θ)` extracted from a measurable family
     `Q : Kernel (𝒳 × Ξ) 𝒳`.
   - `ssmcDelayedKernel`, `ssmcDelayedLaw`: the literal coupled kernel on `𝒳 × Ξ` from Section
     2.1, resetting to `δ_{x₀} ⊗ μ` at the step immediately following a visit to `T`.
   - `ssmcKernel`, `ssmcLaw`: the instantaneous-reset coupled kernel on `𝒳 × Ξ`, sampling a fresh
     `θ' ~ μ` and taking one `Q^(θ')(x₀, ·)` step immediately after hitting `T` so that all
     inter-switching durations `(τ_i)_{i ≥ 1}` are genuinely i.i.d. with mean `m(θ)`.
   - `switchingTime`, `interSwitchingTime`, `meanSwitchingTime`, `empiricalOccupation`,
     `occupationMeasure`, and `occupationProbMeasure`.
2. **Emerging Dominance, Metastability, and Cut-off (Section 2.2, `\label{sec:Ntoinfty}`)**:
   - `diracMixtureMeasure`, `diracMixtureProbMeasure`, `IsEmergingDominance`, `scaledLogMean`,
     `IsMetastableState`, and `HasCutoffState`.
3. **Self-Switching Environment Random Walks (Section 3, `\label{sec:examples}`)**:
   - `nearestNeighborPotential` (`\label{eq:potential}`).
   - Finite integer-box state space `sserwBox`, origin `sserwOrigin`, target boundary
     `sserwBoundary`, and coupled environment kernels `flatPotentialKernel`, `singleWellKernel`,
     `singleWellZKernel`, and `alternatingWellsKernel`.

## Main declarations

* `Papers.arxiv_2010_13279.envKernel`
* `Papers.arxiv_2010_13279.ssmcDelayedKernel`, `Papers.arxiv_2010_13279.ssmcDelayedLaw`
* `Papers.arxiv_2010_13279.ssmcKernel`, `Papers.arxiv_2010_13279.ssmcLaw`
* `Papers.arxiv_2010_13279.switchingTime`, `Papers.arxiv_2010_13279.interSwitchingTime`,
  `Papers.arxiv_2010_13279.meanSwitchingTime`, `Papers.arxiv_2010_13279.empiricalOccupation`
* `Papers.arxiv_2010_13279.occupationMeasure`,
  `Papers.arxiv_2010_13279.occupationProbMeasure`
* `Papers.arxiv_2010_13279.diracMixtureMeasure`,
  `Papers.arxiv_2010_13279.diracMixtureProbMeasure`,
  `Papers.arxiv_2010_13279.IsEmergingDominance`, `Papers.arxiv_2010_13279.scaledLogMean`
* `Papers.arxiv_2010_13279.IsMetastableState`, `Papers.arxiv_2010_13279.HasCutoffState`
* `Papers.arxiv_2010_13279.nearestNeighborPotential`, `Papers.arxiv_2010_13279.sserwBox`,
  `Papers.arxiv_2010_13279.flatPotentialKernel`, `Papers.arxiv_2010_13279.singleWellKernel`,
  `Papers.arxiv_2010_13279.singleWellZKernel`,
  `Papers.arxiv_2010_13279.alternatingWellsKernel`

## Source correspondence

* Section 2.1 (`\label{sec:model}`, `\label{eq:def_m}`, `\label{def:P_hat_N_n}`) in
  `SSCM_Revised_version.tex` (`arXiv:2010.13279`): `envKernel`, `ssmcDelayedKernel`,
  `ssmcDelayedLaw`, `ssmcKernel`, `ssmcLaw`, `switchingTime`, `interSwitchingTime`,
  `meanSwitchingTime`, `empiricalOccupation`, `occupationMeasure`, `occupationProbMeasure`.
* Section 2.2 (`\label{sec:Ntoinfty}`) in `SSCM_Revised_version.tex`: `diracMixtureMeasure`,
  `diracMixtureProbMeasure`, `IsEmergingDominance`, `scaledLogMean`, `IsMetastableState`,
  `HasCutoffState`.
* Section 3.1 (`\label{eq:potential}`), Section 3.3 (`\label{def:gambler-ruin}`), Section 3.4
  (`\label{sec:sw}`, `\label{Pic:single_well}`), and Section 3.5 (`\label{sec:aw}`,
  `\label{Pic:alternating_wells}`) in `SSCM_Revised_version.tex`: `nearestNeighborPotential`,
  `sserwBox`, `sserwOrigin`, `sserwBoundary`, `flatPotentialKernel`, `singleWellKernel`,
  `singleWellZKernel`, `alternatingWellsKernel`.

## Formalization notes

See `RenewalOccupation.lean` and `Papers/arxiv-2010.13279/README.md` (`## Formalization Notes`) for
the 1-step reset timing distinction between `ssmcDelayedKernel` and `ssmcKernel`.
-/

public section

namespace Papers.arxiv_2010_13279

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology unitInterval

/-! ### Section 2.1: Self-Switching Markov Chains -/

section SSMCPathObservables

/-- Sequence of switching stopping times `S_i`: `S_0 = 0` and
`S_{i+1} = inf {n > S_i : X_n ∈ T}` (with `S_{i+1} = ⊤` when `S_i = ⊤`). -/
noncomputable def switchingTime {𝒳 Ξ : Type*} (T : Set 𝒳) : ℕ → (ℕ → 𝒳 × Ξ) → WithTop ℕ
  | 0, _ => 0
  | i + 1, ω =>
      match switchingTime T i ω with
      | ⊤ => ⊤
      | (k : ℕ) => hittingAfter (fun n (v : ℕ → 𝒳 × Ξ) ↦ (v n).1) T (k + 1) ω

@[simp, grind =]
theorem switchingTime_zero {𝒳 Ξ : Type*} (T : Set 𝒳) (ω : ℕ → 𝒳 × Ξ) :
    switchingTime T 0 ω = 0 := by rfl

theorem switchingTime_succ_of_top {𝒳 Ξ : Type*} (T : Set 𝒳) (i : ℕ) {ω : ℕ → 𝒳 × Ξ}
    (h : switchingTime T i ω = ⊤) :
    switchingTime T (i + 1) ω = ⊤ := by
  simp [switchingTime, h]

theorem switchingTime_succ_of_coe {𝒳 Ξ : Type*} (T : Set 𝒳) (i k : ℕ) {ω : ℕ → 𝒳 × Ξ}
    (h : switchingTime T i ω = (k : WithTop ℕ)) :
    switchingTime T (i + 1) ω =
      hittingAfter (fun n (v : ℕ → 𝒳 × Ξ) ↦ (v n).1) T (k + 1) ω := by
  simp [switchingTime, h]

@[simp, grind =]
theorem switchingTime_one {𝒳 Ξ : Type*} (T : Set 𝒳) (ω : ℕ → 𝒳 × Ξ) :
    switchingTime T 1 ω = hittingAfter (fun n (v : ℕ → 𝒳 × Ξ) ↦ (v n).1) T 1 ω := by rfl

/-- `i`-th inter-switching duration `τ_i := S_i - S_{i-1}` in `ℝ≥0∞` (for `i ≥ 1`). -/
noncomputable def interSwitchingTime {𝒳 Ξ : Type*} (T : Set 𝒳) (i : ℕ)
    (ω : ℕ → 𝒳 × Ξ) : ℝ≥0∞ :=
  ENat.toENNReal (switchingTime T i ω) - ENat.toENNReal (switchingTime T (i - 1) ω)

theorem interSwitchingTime_def {𝒳 Ξ : Type*} (T : Set 𝒳) (i : ℕ) (ω : ℕ → 𝒳 × Ξ) :
    interSwitchingTime T i ω =
      ENat.toENNReal (switchingTime T i ω) - ENat.toENNReal (switchingTime T (i - 1) ω) := by rfl

@[simp, grind =]
theorem interSwitchingTime_one {𝒳 Ξ : Type*} (T : Set 𝒳) (ω : ℕ → 𝒳 × Ξ) :
    interSwitchingTime T 1 ω =
      ENat.toENNReal (hittingAfter (fun n (v : ℕ → 𝒳 × Ξ) ↦ (v n).1) T 1 ω) := by
  rw [interSwitchingTime_def, Nat.sub_self, switchingTime_one, switchingTime_zero]
  change ENat.toENNReal _ - ENat.toENNReal (0 : ENat) = _
  rw [ENat.toENNReal_zero, tsub_zero]

/-- Empirical occupation measure `p̂_n(A) := n⁻¹ ∑_{k=1}^n 1_{η_k ∈ A}` of the environment process
`(η_k)_{k ≥ 1}` over `{1, …, n}`. -/
noncomputable def empiricalOccupation {𝒳 Ξ : Type*} (A : Set Ξ) (n : ℕ)
    (ω : ℕ → 𝒳 × Ξ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, A.indicator (fun _ ↦ (1 : ℝ)) (ω k).2

theorem empiricalOccupation_def {𝒳 Ξ : Type*} (A : Set Ξ) (n : ℕ) (ω : ℕ → 𝒳 × Ξ) :
    empiricalOccupation A n ω =
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, A.indicator (fun _ ↦ (1 : ℝ)) (ω k).2 := by rfl

@[simp, grind =]
theorem empiricalOccupation_apply {𝒳 Ξ : Type*} (A : Set Ξ) (n : ℕ) (ω : ℕ → 𝒳 × Ξ) :
    empiricalOccupation A n ω =
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, A.indicator (fun _ ↦ (1 : ℝ)) (ω k).2 := by rfl

end SSMCPathObservables

section SSMCKernels

variable {𝒳 Ξ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ξ]

/-- Fiber transition kernel `Q^(θ) : Kernel 𝒳 𝒳` extracted at fixed environment parameter `θ : Ξ`
from a measurable family `Q : Kernel (𝒳 × Ξ) 𝒳`. -/
noncomputable def envKernel (Q : Kernel (𝒳 × Ξ) 𝒳) (θ : Ξ) : Kernel 𝒳 𝒳 :=
  Q.comap (fun x ↦ (x, θ)) (measurable_id.prodMk measurable_const)

theorem envKernel_def (Q : Kernel (𝒳 × Ξ) 𝒳) (θ : Ξ) :
    envKernel Q θ = Q.comap (fun x ↦ (x, θ)) (measurable_id.prodMk measurable_const) := by rfl

@[simp, grind =]
theorem envKernel_apply (Q : Kernel (𝒳 × Ξ) 𝒳) (θ : Ξ) (x : 𝒳) :
    envKernel Q θ x = Q (x, θ) := by
  rw [envKernel_def, Kernel.comap_apply]

/-- `envKernel Q θ` is a Markov kernel whenever `Q` is a Markov kernel. -/
instance instIsMarkovKernelEnvKernel (Q : Kernel (𝒳 × Ξ) 𝒳) [IsMarkovKernel Q] (θ : Ξ) :
    IsMarkovKernel (envKernel Q θ) := by
  rw [envKernel_def]; infer_instance

/-- Literal delayed-reset transition kernel of a Self-Switching Markov Chain on `𝒳 × Ξ`: when the
current location lies in `T`, the next pair is sampled from `δ_{x₀} ⊗ μ`; otherwise the location
steps according to `Q(x, θ)` while the environment stays at `θ`. -/
noncomputable def ssmcDelayedKernel (μ : Measure Ξ) (Q : Kernel (𝒳 × Ξ) 𝒳) (x₀ : 𝒳)
    {T : Set 𝒳} (hT : MeasurableSet T) : Kernel (𝒳 × Ξ) (𝒳 × Ξ) :=
  @Kernel.piecewise _ _ _ _ (Prod.fst ⁻¹' T) (Classical.decPred _) (hT.preimage measurable_fst)
    (Kernel.const (𝒳 × Ξ) ((Measure.dirac x₀).prod μ))
    (Q ×ₖ Kernel.deterministic Prod.snd measurable_snd)

/-- `ssmcDelayedKernel` is a Markov kernel when `μ` is a probability measure and `Q` is Markov. -/
instance instIsMarkovKernelSsmcDelayedKernel (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (Q : Kernel (𝒳 × Ξ) 𝒳) [IsMarkovKernel Q] (x₀ : 𝒳) {T : Set 𝒳} (hT : MeasurableSet T) :
    IsMarkovKernel (ssmcDelayedKernel μ Q x₀ hT) := by
  dsimp only [ssmcDelayedKernel]; infer_instance

@[simp, grind =]
theorem ssmcDelayedKernel_apply_of_mem (μ : Measure Ξ) (Q : Kernel (𝒳 × Ξ) 𝒳) (x₀ : 𝒳)
    {T : Set 𝒳} (hT : MeasurableSet T) {x : 𝒳} (hx : x ∈ T) (θ : Ξ) :
    ssmcDelayedKernel μ Q x₀ hT (x, θ) = (Measure.dirac x₀).prod μ := by
  classical
  simp [ssmcDelayedKernel, Kernel.piecewise_apply, hx]

@[simp, grind =]
theorem ssmcDelayedKernel_apply_of_notMem (μ : Measure Ξ) (Q : Kernel (𝒳 × Ξ) 𝒳)
    [IsSFiniteKernel Q] (x₀ : 𝒳) {T : Set 𝒳} (hT : MeasurableSet T) {x : 𝒳} (hx : x ∉ T)
    (θ : Ξ) :
    ssmcDelayedKernel μ Q x₀ hT (x, θ) = (Q (x, θ)).prod (Measure.dirac θ) := by
  classical
  simp [ssmcDelayedKernel, Kernel.piecewise_apply, hx, Kernel.prod_apply,
    Kernel.deterministic_apply]

/-- Instantaneous-reset transition kernel of a Self-Switching Markov Chain on `𝒳 × Ξ`: upon
visiting `T`, the chain immediately restarts from `x₀` in a freshly sampled state `θ' ~ μ` by
drawing `(X_i, η_i)` from `∫ (Q(x₀, θ') ⊗ δ_{θ'}) dμ(θ')`, while outside `T` it steps according
to `Q(x, θ) ⊗ δ_θ`. -/
noncomputable def ssmcKernel (μ : Measure Ξ) (Q : Kernel (𝒳 × Ξ) 𝒳) (x₀ : 𝒳)
    {T : Set 𝒳} (hT : MeasurableSet T) : Kernel (𝒳 × Ξ) (𝒳 × Ξ) :=
  @Kernel.piecewise _ _ _ _ (Prod.fst ⁻¹' T) (Classical.decPred _) (hT.preimage measurable_fst)
    (((Q.comap (fun θ' ↦ (x₀, θ')) (measurable_const.prodMk measurable_id)) ×ₖ Kernel.id) ∘ₖ
      Kernel.const (𝒳 × Ξ) μ)
    (Q ×ₖ Kernel.deterministic Prod.snd measurable_snd)

/-- `ssmcKernel` is a Markov kernel when `μ` is a probability measure and `Q` is Markov. -/
instance instIsMarkovKernelSsmcKernel (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (Q : Kernel (𝒳 × Ξ) 𝒳) [IsMarkovKernel Q] (x₀ : 𝒳) {T : Set 𝒳} (hT : MeasurableSet T) :
    IsMarkovKernel (ssmcKernel μ Q x₀ hT) := by
  dsimp only [ssmcKernel]; infer_instance

@[simp, grind =]
theorem ssmcKernel_apply_of_mem (μ : Measure Ξ) (Q : Kernel (𝒳 × Ξ) 𝒳)
    (x₀ : 𝒳) {T : Set 𝒳} (hT : MeasurableSet T) {x : 𝒳} (hx : x ∈ T) (θ : Ξ) :
    ssmcKernel μ Q x₀ hT (x, θ) =
      μ.bind
        (Q.comap (fun θ' ↦ (x₀, θ')) (measurable_const.prodMk measurable_id) ×ₖ Kernel.id) := by
  classical
  simp [ssmcKernel, Kernel.piecewise_apply, hx]

@[simp, grind =]
theorem ssmcKernel_apply_of_notMem (μ : Measure Ξ) (Q : Kernel (𝒳 × Ξ) 𝒳) [IsSFiniteKernel Q]
    (x₀ : 𝒳) {T : Set 𝒳} (hT : MeasurableSet T) {x : 𝒳} (hx : x ∉ T) (θ : Ξ) :
    ssmcKernel μ Q x₀ hT (x, θ) = (Q (x, θ)).prod (Measure.dirac θ) := by
  classical
  simp [ssmcKernel, Kernel.piecewise_apply, hx, Kernel.prod_apply, Kernel.deterministic_apply]

/-- Canonical path law `ℙ_{x₀, μ}` on `(𝒳 × Ξ)^ℕ` under the delayed-reset kernel
`ssmcDelayedKernel` with initial distribution `δ_{x₀} ⊗ μ`. -/
noncomputable def ssmcDelayedLaw (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (Q : Kernel (𝒳 × Ξ) 𝒳) [IsMarkovKernel Q] (x₀ : 𝒳) {T : Set 𝒳} (hT : MeasurableSet T) :
    Measure (ℕ → 𝒳 × Ξ) :=
  markovChainLaw ((Measure.dirac x₀).prod μ) (ssmcDelayedKernel μ Q x₀ hT)

theorem ssmcDelayedLaw_def (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (Q : Kernel (𝒳 × Ξ) 𝒳) [IsMarkovKernel Q] (x₀ : 𝒳) {T : Set 𝒳} (hT : MeasurableSet T) :
    ssmcDelayedLaw μ Q x₀ hT =
      markovChainLaw ((Measure.dirac x₀).prod μ) (ssmcDelayedKernel μ Q x₀ hT) := by rfl

/-- `ssmcDelayedLaw` is a probability measure. -/
instance instIsProbabilityMeasureSsmcDelayedLaw (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (Q : Kernel (𝒳 × Ξ) 𝒳) [IsMarkovKernel Q] (x₀ : 𝒳) {T : Set 𝒳} (hT : MeasurableSet T) :
    IsProbabilityMeasure (ssmcDelayedLaw μ Q x₀ hT) := by
  rw [ssmcDelayedLaw_def]; infer_instance

/-- Canonical path law `ℙ_{x₀, μ}` on `(𝒳 × Ξ)^ℕ` under the instantaneous-reset kernel
`ssmcKernel` with initial distribution `δ_{x₀} ⊗ μ`. -/
noncomputable def ssmcLaw (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (Q : Kernel (𝒳 × Ξ) 𝒳) [IsMarkovKernel Q] (x₀ : 𝒳) {T : Set 𝒳} (hT : MeasurableSet T) :
    Measure (ℕ → 𝒳 × Ξ) :=
  markovChainLaw ((Measure.dirac x₀).prod μ) (ssmcKernel μ Q x₀ hT)

theorem ssmcLaw_def (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (Q : Kernel (𝒳 × Ξ) 𝒳) [IsMarkovKernel Q] (x₀ : 𝒳) {T : Set 𝒳} (hT : MeasurableSet T) :
    ssmcLaw μ Q x₀ hT =
      markovChainLaw ((Measure.dirac x₀).prod μ) (ssmcKernel μ Q x₀ hT) := by rfl

/-- `ssmcLaw` is a probability measure. -/
instance instIsProbabilityMeasureSsmcLaw (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (Q : Kernel (𝒳 × Ξ) 𝒳) [IsMarkovKernel Q] (x₀ : 𝒳) {T : Set 𝒳} (hT : MeasurableSet T) :
    IsProbabilityMeasure (ssmcLaw μ Q x₀ hT) := by
  rw [ssmcLaw_def]; infer_instance

/-- Expected switching time `m(θ) := 𝔼_{x₀, δ_θ}[τ_T]` in environment `θ : Ξ`. -/
noncomputable def meanSwitchingTime (Q : Kernel (𝒳 × Ξ) 𝒳) [IsMarkovKernel Q]
    (x₀ : 𝒳) (T : Set 𝒳) (θ : Ξ) : ℝ :=
  ((envKernel Q θ).meanSetHittingTime T x₀).toReal

theorem meanSwitchingTime_def (Q : Kernel (𝒳 × Ξ) 𝒳) [IsMarkovKernel Q]
    (x₀ : 𝒳) (T : Set 𝒳) :
    meanSwitchingTime Q x₀ T = fun θ ↦ ((envKernel Q θ).meanSetHittingTime T x₀).toReal := by rfl

@[simp, grind =]
theorem meanSwitchingTime_apply (Q : Kernel (𝒳 × Ξ) 𝒳) [IsMarkovKernel Q]
    (x₀ : 𝒳) (T : Set 𝒳) (θ : Ξ) :
    meanSwitchingTime Q x₀ T θ = ((envKernel Q θ).meanSetHittingTime T x₀).toReal := by rfl

end SSMCKernels

section OccupationMeasures

variable {Ξ : Type*} [MeasurableSpace Ξ]

/-- Asymptotic occupation measure `P̂(dθ) := (m(θ) / ∫ m dμ) μ(dθ)` on `Ξ`. -/
noncomputable def occupationMeasure (μ : Measure Ξ) (m : Ξ → ℝ) : Measure Ξ :=
  (ENNReal.ofReal (∫ θ, m θ ∂μ))⁻¹ • μ.withDensity (fun θ ↦ ENNReal.ofReal (m θ))

theorem occupationMeasure_def (μ : Measure Ξ) (m : Ξ → ℝ) :
    occupationMeasure μ m =
      (ENNReal.ofReal (∫ θ, m θ ∂μ))⁻¹ • μ.withDensity (fun θ ↦ ENNReal.ofReal (m θ)) := by rfl

/-- `occupationMeasure μ m` is a probability measure whenever `m` is `μ`-integrable, almost
everywhere nonnegative, and has strictly positive `μ`-integral. -/
theorem isProbabilityMeasure_occupationMeasure {μ : Measure Ξ} {m : Ξ → ℝ}
    (hint : Integrable m μ) (hnn : 0 ≤ᵐ[μ] m) (hpos : 0 < ∫ θ, m θ ∂μ) :
    IsProbabilityMeasure (occupationMeasure μ m) := by
  refine ⟨?_⟩
  rw [occupationMeasure_def, smul_apply, smul_eq_mul,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint hnn]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hpos).ne' ENNReal.ofReal_ne_top

/-- Asymptotic occupation measure packaged as a `ProbabilityMeasure Ξ` (defaulting to `μ` off the
well-posed locus where `m` is integrable, `μ`-a.e. nonnegative, and has positive `μ`-integral). -/
noncomputable def occupationProbMeasure (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (m : Ξ → ℝ) : ProbabilityMeasure Ξ := by
  classical
  exact if h : Integrable m μ ∧ (0 ≤ᵐ[μ] m) ∧ 0 < ∫ θ, m θ ∂μ then
    ⟨occupationMeasure μ m, isProbabilityMeasure_occupationMeasure h.1 h.2.1 h.2.2⟩
  else
    ⟨μ, inferInstance⟩

@[simp, grind =]
theorem coe_occupationProbMeasure_of_pos (μ : Measure Ξ) [IsProbabilityMeasure μ] {m : Ξ → ℝ}
    (hint : Integrable m μ) (hnn : 0 ≤ᵐ[μ] m) (hpos : 0 < ∫ θ, m θ ∂μ) :
    ((occupationProbMeasure μ m : ProbabilityMeasure Ξ) : Measure Ξ) = occupationMeasure μ m := by
  classical
  have h : Integrable m μ ∧ (0 ≤ᵐ[μ] m) ∧ 0 < ∫ θ, m θ ∂μ := ⟨hint, hnn, hpos⟩
  simp [occupationProbMeasure, h]

/-- Real set evaluation `(occupationMeasure μ m).real A = (∫_A m dμ) / (∫ m dμ)`. -/
theorem occupationMeasure_real_apply {μ : Measure Ξ} {m : Ξ → ℝ}
    (hint : Integrable m μ) (hnn : 0 ≤ᵐ[μ] m) (hpos : 0 < ∫ θ, m θ ∂μ)
    {A : Set Ξ} (hA : MeasurableSet A) :
    (occupationMeasure μ m).real A = (∫ θ in A, m θ ∂μ) / (∫ θ, m θ ∂μ) := by
  have hnnA : 0 ≤ᵐ[μ.restrict A] m := ae_restrict_of_ae hnn
  have hintA : Integrable m (μ.restrict A) := hint.restrict
  have hIA_nn : 0 ≤ ∫ θ in A, m θ ∂μ := integral_nonneg_of_ae hnnA
  rw [Measure.real, occupationMeasure_def, smul_apply, smul_eq_mul,
    withDensity_apply _ hA, ← ofReal_integral_eq_lintegral_ofReal hintA hnnA,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hpos.le,
    ENNReal.toReal_ofReal hIA_nn, inv_mul_eq_div]

end OccupationMeasures

/-! ### Section 2.2: Emerging Dominance, Metastability, and Cut-off -/

section DominanceAndMetastability

/-- Convex combination of Dirac measures `∑_{i=1}^K w_i δ_{θ*_i}` on `Ξ`. -/
noncomputable def diracMixtureMeasure {Ξ : Type*} [MeasurableSpace Ξ] {K : ℕ}
    (θStar : Fin K → Ξ) (w : Fin K → ℝ) : Measure Ξ :=
  ∑ i : Fin K, ENNReal.ofReal (w i) • Measure.dirac (θStar i)

theorem diracMixtureMeasure_def {Ξ : Type*} [MeasurableSpace Ξ] {K : ℕ}
    (θStar : Fin K → Ξ) (w : Fin K → ℝ) :
    diracMixtureMeasure θStar w =
      ∑ i : Fin K, ENNReal.ofReal (w i) • Measure.dirac (θStar i) := by rfl

/-- `diracMixtureMeasure θStar w` is a probability measure when `w ≥ 0` and `∑_i w_i = 1`. -/
theorem isProbabilityMeasure_diracMixtureMeasure {Ξ : Type*} [MeasurableSpace Ξ] {K : ℕ}
    (θStar : Fin K → Ξ) {w : Fin K → ℝ} (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) :
    IsProbabilityMeasure (diracMixtureMeasure θStar w) := by
  refine ⟨?_⟩
  simp [diracMixtureMeasure_def, ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hw_nn i, hw_sum]

/-- Convex combination of Dirac measures packaged as a `ProbabilityMeasure Ξ`. -/
noncomputable def diracMixtureProbMeasure {Ξ : Type*} [MeasurableSpace Ξ] {K : ℕ}
    (θStar : Fin K → Ξ) (w : Fin K → ℝ) (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) :
    ProbabilityMeasure Ξ :=
  ⟨diracMixtureMeasure θStar w, isProbabilityMeasure_diracMixtureMeasure θStar hw_nn hw_sum⟩

@[simp, grind =]
theorem coe_diracMixtureProbMeasure {Ξ : Type*} [MeasurableSpace Ξ] {K : ℕ}
    (θStar : Fin K → Ξ) (w : Fin K → ℝ) (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) :
    ((diracMixtureProbMeasure θStar w hw_nn hw_sum : ProbabilityMeasure Ξ) : Measure Ξ) =
      diracMixtureMeasure θStar w := by rfl

/-- **Emerging dominance** (Section 2.2.1): the pairwise distinct states `{θ*_1, …, θ*_K}` form a
*proper* subset of `supp(μ)`, the weights `w_i` are strictly positive and sum to `1`, and the
occupation probability measures `P̂_N` are eventually well-defined and converge weakly to
`∑_{i=1}^K w_i δ_{θ*_i}` as `N → ∞`. -/
def IsEmergingDominance {Ξ : Type*} [TopologicalSpace Ξ] [MeasurableSpace Ξ]
    [OpensMeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ] (m : ℕ → Ξ → ℝ) {K : ℕ}
    (θStar : Fin K → Ξ) (w : Fin K → ℝ) : Prop :=
  Function.Injective θStar ∧
    Set.range θStar ⊂ Measure.support μ ∧
    ∃ (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1),
      (∀ᶠ N in atTop, Integrable (m N) μ ∧ (0 ≤ᵐ[μ] m N) ∧ 0 < ∫ θ, m N θ ∂μ) ∧
      Tendsto (fun N ↦ occupationProbMeasure μ (m N)) atTop
        (𝓝 (diracMixtureProbMeasure θStar w (fun i ↦ (hw_pos i).le) hw_sum))

theorem isEmergingDominance_def {Ξ : Type*} [TopologicalSpace Ξ] [MeasurableSpace Ξ]
    [OpensMeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ] (m : ℕ → Ξ → ℝ) {K : ℕ}
    (θStar : Fin K → Ξ) (w : Fin K → ℝ) :
    IsEmergingDominance μ m θStar w =
      (Function.Injective θStar ∧
        Set.range θStar ⊂ Measure.support μ ∧
        ∃ (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1),
          (∀ᶠ N in atTop, Integrable (m N) μ ∧ (0 ≤ᵐ[μ] m N) ∧ 0 < ∫ θ, m N θ ∂μ) ∧
          Tendsto (fun N ↦ occupationProbMeasure μ (m N)) atTop
            (𝓝 (diracMixtureProbMeasure θStar w (fun i ↦ (hw_pos i).le) hw_sum))) := by rfl

@[grind =]
theorem isEmergingDominance_iff {Ξ : Type*} [TopologicalSpace Ξ] [MeasurableSpace Ξ]
    [OpensMeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ] (m : ℕ → Ξ → ℝ) {K : ℕ}
    (θStar : Fin K → Ξ) (w : Fin K → ℝ) :
    IsEmergingDominance μ m θStar w ↔
      Function.Injective θStar ∧
        Set.range θStar ⊂ Measure.support μ ∧
        ∃ (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1),
          (∀ᶠ N in atTop, Integrable (m N) μ ∧ (0 ≤ᵐ[μ] m N) ∧ 0 < ∫ θ, m N θ ∂μ) ∧
          Tendsto (fun N ↦ occupationProbMeasure μ (m N)) atTop
            (𝓝 (diracMixtureProbMeasure θStar w (fun i ↦ (hw_pos i).le) hw_sum)) := by rfl

/-- Rescaled logarithmic mean switching time `h_N(θ) := N⁻¹ log(m_N(θ))` (Section 2.2.1). -/
noncomputable def scaledLogMean {Ξ : Type*} (N : ℕ) (m : Ξ → ℝ) (θ : Ξ) : ℝ :=
  (N : ℝ)⁻¹ * Real.log (m θ)

theorem scaledLogMean_def {Ξ : Type*} (N : ℕ) (m : Ξ → ℝ) :
    scaledLogMean N m = fun θ ↦ (N : ℝ)⁻¹ * Real.log (m θ) := by rfl

@[simp, grind =]
theorem scaledLogMean_apply {Ξ : Type*} (N : ℕ) (m : Ξ → ℝ) (θ : Ξ) :
    scaledLogMean N m θ = (N : ℝ)⁻¹ * Real.log (m θ) := by rfl

/-- Environment state `θ : Ξ` is **metastable** for a sequence of SSMCs `(Q_N, x_{0,N}, T_N)` if
the hitting time of `T_N` from `x_{0,N}` under `envKernel (Q N) θ` is asymptotically exponentially
distributed (`Kernel.IsMetastableSeq`, Section 2.2.2). -/
def IsMetastableState {𝒳 : ℕ → Type*} {Ξ : Type*} [∀ N, MeasurableSpace (𝒳 N)]
    [MeasurableSpace Ξ] (Q : ∀ N, Kernel (𝒳 N × Ξ) (𝒳 N)) [∀ N, IsMarkovKernel (Q N)]
    (x₀ : ∀ N, 𝒳 N) (T : ∀ N, Set (𝒳 N)) (θ : Ξ) : Prop :=
  ProbabilityTheory.Kernel.IsMetastableSeq (fun N ↦ envKernel (Q N) θ) x₀ T

theorem isMetastableState_def {𝒳 : ℕ → Type*} {Ξ : Type*} [∀ N, MeasurableSpace (𝒳 N)]
    [MeasurableSpace Ξ] (Q : ∀ N, Kernel (𝒳 N × Ξ) (𝒳 N)) [∀ N, IsMarkovKernel (Q N)]
    (x₀ : ∀ N, 𝒳 N) (T : ∀ N, Set (𝒳 N)) (θ : Ξ) :
    IsMetastableState Q x₀ T θ =
      ProbabilityTheory.Kernel.IsMetastableSeq (fun N ↦ envKernel (Q N) θ) x₀ T := by rfl

@[simp, grind =]
theorem isMetastableState_iff {𝒳 : ℕ → Type*} {Ξ : Type*} [∀ N, MeasurableSpace (𝒳 N)]
    [MeasurableSpace Ξ] (Q : ∀ N, Kernel (𝒳 N × Ξ) (𝒳 N)) [∀ N, IsMarkovKernel (Q N)]
    (x₀ : ∀ N, 𝒳 N) (T : ∀ N, Set (𝒳 N)) (θ : Ξ) :
    IsMetastableState Q x₀ T θ ↔
      ProbabilityTheory.Kernel.IsMetastableSeq (fun N ↦ envKernel (Q N) θ) x₀ T := by rfl

/-- Environment state `θ : Ξ` exhibits **cut-off** for a sequence of SSMCs `(Q_N, x_{0,N}, T_N)` if
the hitting time of `T_N` from `x_{0,N}` under `envKernel (Q N) θ` satisfies
`Kernel.HasHittingCutoffSeq` (Section 2.2.2). -/
def HasCutoffState {𝒳 : ℕ → Type*} {Ξ : Type*} [∀ N, MeasurableSpace (𝒳 N)]
    [MeasurableSpace Ξ] (Q : ∀ N, Kernel (𝒳 N × Ξ) (𝒳 N)) [∀ N, IsMarkovKernel (Q N)]
    (x₀ : ∀ N, 𝒳 N) (T : ∀ N, Set (𝒳 N)) (θ : Ξ) : Prop :=
  ProbabilityTheory.Kernel.HasHittingCutoffSeq (fun N ↦ envKernel (Q N) θ) x₀ T

theorem hasCutoffState_def {𝒳 : ℕ → Type*} {Ξ : Type*} [∀ N, MeasurableSpace (𝒳 N)]
    [MeasurableSpace Ξ] (Q : ∀ N, Kernel (𝒳 N × Ξ) (𝒳 N)) [∀ N, IsMarkovKernel (Q N)]
    (x₀ : ∀ N, 𝒳 N) (T : ∀ N, Set (𝒳 N)) (θ : Ξ) :
    HasCutoffState Q x₀ T θ =
      ProbabilityTheory.Kernel.HasHittingCutoffSeq (fun N ↦ envKernel (Q N) θ) x₀ T := by rfl

@[simp, grind =]
theorem hasCutoffState_iff {𝒳 : ℕ → Type*} {Ξ : Type*} [∀ N, MeasurableSpace (𝒳 N)]
    [MeasurableSpace Ξ] (Q : ∀ N, Kernel (𝒳 N × Ξ) (𝒳 N)) [∀ N, IsMarkovKernel (Q N)]
    (x₀ : ∀ N, 𝒳 N) (T : ∀ N, Set (𝒳 N)) (θ : Ξ) :
    HasCutoffState Q x₀ T θ ↔
      ProbabilityTheory.Kernel.HasHittingCutoffSeq (fun N ↦ envKernel (Q N) θ) x₀ T := by rfl

end DominanceAndMetastability

/-! ### Section 3: Self-Switching Environment Random Walks (SSERW) -/

section SSERWModels

/-- Discrete potential `V(n)` (`\label{eq:potential}`, Section 3.1) of a nearest-neighbor random
walk transition matrix `Q : ℤ → ℤ → ℝ` relative to the origin `0`. -/
noncomputable def nearestNeighborPotential (Q : ℤ → ℤ → ℝ) (n : ℤ) : ℝ :=
  if 1 ≤ n then
    ∑ i ∈ Finset.Icc (1 : ℤ) n, Real.log (Q i (i - 1) / Q i (i + 1))
  else if n ≤ -1 then
    -∑ i ∈ Finset.Icc (n + 1) (0 : ℤ), Real.log (Q i (i - 1) / Q i (i + 1))
  else
    0

theorem nearestNeighborPotential_def (Q : ℤ → ℤ → ℝ) (n : ℤ) :
    nearestNeighborPotential Q n =
      if 1 ≤ n then
        ∑ i ∈ Finset.Icc (1 : ℤ) n, Real.log (Q i (i - 1) / Q i (i + 1))
      else if n ≤ -1 then
        -∑ i ∈ Finset.Icc (n + 1) (0 : ℤ), Real.log (Q i (i - 1) / Q i (i + 1))
      else 0 := by rfl

@[simp, grind =]
theorem nearestNeighborPotential_zero (Q : ℤ → ℤ → ℝ) :
    nearestNeighborPotential Q 0 = 0 := by
  simp [nearestNeighborPotential_def]

/-- Finite symmetric integer-box state space `𝒳_M := [-M, M] ∩ ℤ` (`Set.Icc (-M) M`). -/
abbrev sserwBox (M : ℕ) : Type := Set.Icc (-(M : ℤ)) (M : ℤ)

/-- Origin `x₀ := 0` in `sserwBox M`. -/
def sserwOrigin (M : ℕ) : sserwBox M :=
  ⟨0, ⟨by omega, by omega⟩⟩

@[simp, grind =]
theorem coe_sserwOrigin (M : ℕ) : ((sserwOrigin M : sserwBox M) : ℤ) = 0 := by rfl

/-- Boundary target set `T_M := {-M, M}` in `sserwBox M`. -/
def sserwBoundary (M : ℕ) : Set (sserwBox M) :=
  {x | (x : ℤ) = -(M : ℤ) ∨ (x : ℤ) = (M : ℤ)}

theorem sserwBoundary_def (M : ℕ) :
    sserwBoundary M = {x : sserwBox M | (x : ℤ) = -(M : ℤ) ∨ (x : ℤ) = (M : ℤ)} := by rfl

@[simp, grind =]
theorem mem_sserwBoundary_iff {M : ℕ} {x : sserwBox M} :
    x ∈ sserwBoundary M ↔ (x : ℤ) = -(M : ℤ) ∨ (x : ℤ) = (M : ℤ) := by rfl

theorem notMem_sserwOrigin_sserwBoundary {M : ℕ} (hM : 1 ≤ M) :
    sserwOrigin M ∉ sserwBoundary M := by
  simp only [mem_sserwBoundary_iff, coe_sserwOrigin]; omega

/-- Rightward neighbor `min(x + 1, M)` in `sserwBox M` (equals `x + 1` for `-M ≤ x < M` and
reflects `M ↦ M - 1` at `x = M` when `M ≥ 1` so boundary transitions stay inside `sserwBox M`). -/
def sserwStepRight {M : ℕ} (hM : 1 ≤ M) (x : sserwBox M) : sserwBox M :=
  if _ : (x : ℤ) = (M : ℤ) then
    ⟨(M : ℤ) - 1, ⟨by omega, by omega⟩⟩
  else
    ⟨(x : ℤ) + 1, ⟨by have := x.2.1; omega, by have := x.2.2; omega⟩⟩

/-- Leftward neighbor in `sserwBox M` (equals `x - 1` for `-M < x ≤ M` and reflects `-M ↦ -M + 1`
at `x = -M` when `M ≥ 1`). -/
def sserwStepLeft {M : ℕ} (hM : 1 ≤ M) (x : sserwBox M) : sserwBox M :=
  if _ : (x : ℤ) = -(M : ℤ) then
    ⟨-(M : ℤ) + 1, ⟨by omega, by omega⟩⟩
  else
    ⟨(x : ℤ) - 1, ⟨by have := x.2.1; omega, by have := x.2.2; omega⟩⟩

@[simp, grind =]
theorem coe_sserwStepRight_of_lt {M : ℕ} (hM : 1 ≤ M) {x : sserwBox M} (hx : (x : ℤ) < (M : ℤ)) :
    ((sserwStepRight hM x : sserwBox M) : ℤ) = (x : ℤ) + 1 := by
  simp [sserwStepRight, hx.ne]

@[simp, grind =]
theorem coe_sserwStepLeft_of_gt {M : ℕ} (hM : 1 ≤ M) {x : sserwBox M} (hx : -(M : ℤ) < (x : ℤ)) :
    ((sserwStepLeft hM x : sserwBox M) : ℤ) = (x : ℤ) - 1 := by
  simp [sserwStepLeft, hx.ne']

@[simp, grind =]
theorem coe_sserwStepRight_top {M : ℕ} (hM : 1 ≤ M) {x : sserwBox M} (hx : (x : ℤ) = (M : ℤ)) :
    ((sserwStepRight hM x : sserwBox M) : ℤ) = (M : ℤ) - 1 := by
  simp [sserwStepRight, hx]

@[simp, grind =]
theorem coe_sserwStepLeft_bot {M : ℕ} (hM : 1 ≤ M) {x : sserwBox M} (hx : (x : ℤ) = -(M : ℤ)) :
    ((sserwStepLeft hM x : sserwBox M) : ℤ) = -(M : ℤ) + 1 := by
  simp [sserwStepLeft, hx]

/-- **Flat-potential SSERW** transition kernel family on `sserwBox N × unitInterval` (Section 3.3,
`\label{def:gambler-ruin}`): for interior states `x ∈ {-N+1, …, N-1}`, jumps to `x + 1` with
probability `θ` and `x - 1` with probability `1 - θ` (reflecting inward at `{-N, N}`). -/
noncomputable def flatPotentialKernel {N : ℕ} (hN : 1 ≤ N) :
    Kernel (sserwBox N × unitInterval) (sserwBox N) where
  toFun p := bernoulliMeasure (sserwStepRight hN p.1) (sserwStepLeft hN p.1) p.2
  measurable' := Measurable.bernoulliMeasure
    ((measurable_of_countable (sserwStepRight hN)).comp measurable_fst)
    ((measurable_of_countable (sserwStepLeft hN)).comp measurable_fst)
    measurable_snd

@[simp, grind =]
theorem flatPotentialKernel_apply {N : ℕ} (hN : 1 ≤ N) (x : sserwBox N) (θ : unitInterval) :
    flatPotentialKernel hN (x, θ) =
      bernoulliMeasure (sserwStepRight hN x) (sserwStepLeft hN x) θ := by rfl

/-- `flatPotentialKernel hN` is a Markov kernel. -/
instance instIsMarkovKernelFlatPotentialKernel {N : ℕ} (hN : 1 ≤ N) :
    IsMarkovKernel (flatPotentialKernel hN) :=
  ⟨fun p ↦ by rw [flatPotentialKernel_apply]; infer_instance⟩

/-- Rightward step probability of the **single-well SSERW** (Section 3.4,
`\label{Pic:single_well}`): `θ` on `{x ≥ 1}` and `1 - θ` (`unitInterval.symm θ`) on `{x ≤ 0}`. -/
def singleWellRightProb (x : ℤ) (θ : unitInterval) : unitInterval :=
  if 1 ≤ x then θ else unitInterval.symm θ

@[simp, grind =]
theorem singleWellRightProb_of_one_le {x : ℤ} (hx : 1 ≤ x) (θ : unitInterval) :
    singleWellRightProb x θ = θ := by
  simp [singleWellRightProb, hx]

@[simp, grind =]
theorem singleWellRightProb_of_le_zero {x : ℤ} (hx : x ≤ 0) (θ : unitInterval) :
    singleWellRightProb x θ = unitInterval.symm θ := by
  have : ¬ (1 ≤ x) := by omega
  simp [singleWellRightProb, this]

private lemma measurable_singleWellRightProb_uncurry {α : Type*} [MeasurableSpace α]
    [Countable α] [MeasurableSingletonClass α] (f : α → ℤ) :
    Measurable (fun p : α × unitInterval ↦ singleWellRightProb (f p.1) p.2) := by
  have hS : MeasurableSet {p : α × unitInterval | 1 ≤ f p.1} :=
    ((measurableSet_Ici : MeasurableSet (Ici (1 : ℤ))).preimage
      (measurable_of_countable f)).preimage measurable_fst
  exact Measurable.ite hS measurable_snd
    (unitInterval.continuous_symm.measurable.comp measurable_snd)

/-- **Single-well potential SSERW** transition kernel family on `sserwBox N × unitInterval`
(Section 3.4, `\label{sec:sw}`). -/
noncomputable def singleWellKernel {N : ℕ} (hN : 1 ≤ N) :
    Kernel (sserwBox N × unitInterval) (sserwBox N) where
  toFun p := bernoulliMeasure (sserwStepRight hN p.1) (sserwStepLeft hN p.1)
    (singleWellRightProb (p.1 : ℤ) p.2)
  measurable' := Measurable.bernoulliMeasure
    ((measurable_of_countable (sserwStepRight hN)).comp measurable_fst)
    ((measurable_of_countable (sserwStepLeft hN)).comp measurable_fst)
    (measurable_singleWellRightProb_uncurry Subtype.val)

@[simp, grind =]
theorem singleWellKernel_apply {N : ℕ} (hN : 1 ≤ N) (x : sserwBox N) (θ : unitInterval) :
    singleWellKernel hN (x, θ) =
      bernoulliMeasure (sserwStepRight hN x) (sserwStepLeft hN x)
        (singleWellRightProb (x : ℤ) θ) := by rfl

/-- `singleWellKernel hN` is a Markov kernel. -/
instance instIsMarkovKernelSingleWellKernel {N : ℕ} (hN : 1 ≤ N) :
    IsMarkovKernel (singleWellKernel hN) :=
  ⟨fun p ↦ by rw [singleWellKernel_apply]; infer_instance⟩

/-- Infinite-lattice **single-well random walk** transition kernel on `ℤ` at parameter
`θ : unitInterval` (used for the shared-space almost-sure limit in Theorem 6(ii)). -/
noncomputable def singleWellZKernel (θ : unitInterval) : Kernel ℤ ℤ :=
  Kernel.ofFunOfCountable fun x ↦ bernoulliMeasure (x + 1) (x - 1) (singleWellRightProb x θ)

@[simp, grind =]
theorem singleWellZKernel_apply (θ : unitInterval) (x : ℤ) :
    singleWellZKernel θ x = bernoulliMeasure (x + 1) (x - 1) (singleWellRightProb x θ) := by rfl

/-- `singleWellZKernel θ` is a Markov kernel. -/
instance instIsMarkovKernelSingleWellZKernel (θ : unitInterval) :
    IsMarkovKernel (singleWellZKernel θ) :=
  ⟨fun x ↦ by rw [singleWellZKernel_apply]; infer_instance⟩

/-- Rightward step probability of the **alternating-wells SSERW** at scale `N` (Section 3.5,
`\label{Pic:alternating_wells}`): `1 - θ` (`unitInterval.symm θ`) on `[-N, N] ∩ ℤ` and `θ` outside
`[-N, N]`. -/
def alternatingWellsRightProb (N : ℕ) (x : ℤ) (θ : unitInterval) : unitInterval :=
  if -(N : ℤ) ≤ x ∧ x ≤ (N : ℤ) then unitInterval.symm θ else θ

@[simp, grind =]
theorem alternatingWellsRightProb_of_mem (N : ℕ) {x : ℤ}
    (hx : -(N : ℤ) ≤ x ∧ x ≤ (N : ℤ)) (θ : unitInterval) :
    alternatingWellsRightProb N x θ = unitInterval.symm θ := by
  simp [alternatingWellsRightProb, hx]

@[simp, grind =]
theorem alternatingWellsRightProb_of_notMem (N : ℕ) {x : ℤ}
    (hx : ¬ (-(N : ℤ) ≤ x ∧ x ≤ (N : ℤ))) (θ : unitInterval) :
    alternatingWellsRightProb N x θ = θ := by
  simp [alternatingWellsRightProb, hx]

private lemma measurable_alternatingWellsRightProb_uncurry {α : Type*} [MeasurableSpace α]
    [Countable α] [MeasurableSingletonClass α] (N : ℕ) (f : α → ℤ) :
    Measurable (fun p : α × unitInterval ↦ alternatingWellsRightProb N (f p.1) p.2) := by
  have hS : MeasurableSet {p : α × unitInterval | -(N : ℤ) ≤ f p.1 ∧ f p.1 ≤ (N : ℤ)} :=
    ((measurableSet_Icc : MeasurableSet (Icc (-(N : ℤ)) (N : ℤ))).preimage
      (measurable_of_countable f)).preimage measurable_fst
  exact Measurable.ite hS
    (unitInterval.continuous_symm.measurable.comp measurable_snd) measurable_snd

/-- **Alternating-wells potential SSERW** transition kernel family on
`sserwBox (2 * N) × unitInterval` (Section 3.5, `\label{sec:aw}`). -/
noncomputable def alternatingWellsKernel {N : ℕ} (hN : 1 ≤ N) :
    Kernel (sserwBox (2 * N) × unitInterval) (sserwBox (2 * N)) where
  toFun p :=
    have h2N : 1 ≤ 2 * N := by omega
    bernoulliMeasure (sserwStepRight h2N p.1) (sserwStepLeft h2N p.1)
      (alternatingWellsRightProb N (p.1 : ℤ) p.2)
  measurable' :=
    have h2N : 1 ≤ 2 * N := by omega
    Measurable.bernoulliMeasure
      ((measurable_of_countable (sserwStepRight h2N)).comp measurable_fst)
      ((measurable_of_countable (sserwStepLeft h2N)).comp measurable_fst)
      (measurable_alternatingWellsRightProb_uncurry N Subtype.val)

@[simp, grind =]
theorem alternatingWellsKernel_apply {N : ℕ} (hN : 1 ≤ N) (x : sserwBox (2 * N))
    (θ : unitInterval) :
    alternatingWellsKernel hN (x, θ) =
      bernoulliMeasure (sserwStepRight (by omega) x) (sserwStepLeft (by omega) x)
        (alternatingWellsRightProb N (x : ℤ) θ) := by rfl

/-- `alternatingWellsKernel hN` is a Markov kernel. -/
instance instIsMarkovKernelAlternatingWellsKernel {N : ℕ} (hN : 1 ≤ N) :
    IsMarkovKernel (alternatingWellsKernel hN) :=
  ⟨fun p ↦ by rw [alternatingWellsKernel_apply]; infer_instance⟩

end SSERWModels

end Papers.arxiv_2010_13279
