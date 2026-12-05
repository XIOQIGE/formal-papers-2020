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

public import PaperLib.Probability.CoveringHittingTimes.TailBounds
public import Papers.arxiv_2010_13279.Defs

import Mathlib.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Probability.Kernel.Reachability
import TauCeti.Probability.MarkovChain.FiniteEntrance
import TauCeti.Probability.MarkovChain.StrongMarkov.Basic

/-!
# Renewal Block Construction and First-Cycle Expectations for SSMCs

This module formalizes the finite-irreducible hitting-time bounds, `Assumption 1` integrability,
and renewal-block definitions, measurability, restart factorization, and first-cycle expectation
identities (`Remark 1`, `\label{rem:iid}`) from Section 2.1 of Gallo, Iacobelli, Ost, and
Takahashi, *Self-Switching Markov Chains: emerging dominance phenomena* (`arXiv:2010.13279`,
SPA 2022) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2010_13279.ae_hittingAfter_envKernel_ne_top_of_finite`,
  `Papers.arxiv_2010_13279.meanSetHittingTime_envKernel_ne_top_of_finite`,
  `Papers.arxiv_2010_13279.one_le_meanSwitchingTime`,
  `Papers.arxiv_2010_13279.isProbabilityMeasure_occupationMeasure_of_continuous`: finiteness,
  lower bounds, and integrability of `meanSwitchingTime` under `Assumption 1`.
* `Papers.arxiv_2010_13279.cycleEnv`, `Papers.arxiv_2010_13279.blockPair`,
  `Papers.arxiv_2010_13279.measurable_switchingTime`,
  `Papers.arxiv_2010_13279.measurable_cycleEnv`,
  `Papers.arxiv_2010_13279.measurable_interSwitchingTime`,
  `Papers.arxiv_2010_13279.measurable_blockPair`,
  `Papers.arxiv_2010_13279.lintegral_blockPair_zero`,
  `Papers.arxiv_2010_13279.lintegral_interSwitchingTime_one`: renewal block decomposition,
  measurability, and first-cycle disintegration (`Remark 1`).

## Source correspondence

* Section 2.1 (`\label{Ass:1}`, `\label{eq:def_m}`, `\label{def:normalization_contant}`,
  `\label{rem:iid}`) in `SSCM_Revised_version.tex` (`arXiv:2010.13279`).

## Formalization notes

See `OccupationLLN.lean` and `Papers/arxiv-2010.13279/README.md` (`## Formalization Notes`) for the
1-step reset timing discrepancy between `ssmcDelayedKernel` and `ssmcKernel` on `Fin 3 × Bool`.
-/

public section

namespace Papers.arxiv_2010_13279

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### Section 2.1: Finite Irreducible Environment Chains & Normalization Constant -/

section FiniteIrreducibleAndAssumption1

variable {𝒳 Ξ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ξ]

private lemma forall_exists_pos_pow_envKernel_of_isIrreducible
    (Q : Kernel (𝒳 × Ξ) 𝒳) {T : Set 𝒳} (hT_ne : T.Nonempty)
    (θ : Ξ) [ProbabilityTheory.Kernel.IsIrreducible Measure.count (envKernel Q θ)] :
    ∀ x : 𝒳, ∃ n : ℕ, 0 < ((envKernel Q θ) ^ n) x T := by
  obtain ⟨y, hyT⟩ := hT_ne
  intro x
  have hreach := (ProbabilityTheory.Kernel.isIrreducible_count_iff_forall_reaches).1
    ‹ProbabilityTheory.Kernel.IsIrreducible Measure.count (envKernel Q θ)› x y
  obtain ⟨n, hn⟩ := (ProbabilityTheory.Kernel.reaches_def x y).1 hreach
  exact ⟨n, hn.trans_le (measure_mono (singleton_subset_iff.2 hyT))⟩

/-- On a finite state space, an irreducible environment kernel hits any nonempty measurable target
set `T` almost surely in finite time. -/
theorem ae_hittingAfter_envKernel_ne_top_of_finite [Finite 𝒳]
    (Q : Kernel (𝒳 × Ξ) 𝒳) [IsMarkovKernel Q] (x₀ : 𝒳) {T : Set 𝒳}
    (hT_ne : T.Nonempty) (hT : MeasurableSet T)
    (θ : Ξ) [ProbabilityTheory.Kernel.IsIrreducible Measure.count (envKernel Q θ)] :
    ∀ᵐ v ∂markovChainLaw (Measure.dirac x₀) (envKernel Q θ),
      hittingAfter (fun n w ↦ w n) T 0 v ≠ ⊤ :=
  (envKernel Q θ).ae_hittingAfter_ne_top_of_finite hT
    (forall_exists_pos_pow_envKernel_of_isIrreducible Q hT_ne θ) (Measure.dirac x₀)

/-- On a finite state space, the expected hitting time `(envKernel Q θ).meanSetHittingTime T x₀`
is finite (`≠ ⊤`) whenever `envKernel Q θ` is irreducible and `T` is nonempty measurable. -/
theorem meanSetHittingTime_envKernel_ne_top_of_finite [Finite 𝒳]
    (Q : Kernel (𝒳 × Ξ) 𝒳) [IsMarkovKernel Q] (x₀ : 𝒳) {T : Set 𝒳}
    (hT_ne : T.Nonempty) (hT : MeasurableSet T)
    (θ : Ξ) [ProbabilityTheory.Kernel.IsIrreducible Measure.count (envKernel Q θ)] :
    (envKernel Q θ).meanSetHittingTime T x₀ ≠ ⊤ :=
  (envKernel Q θ).meanSetHittingTime_ne_top_of_finite hT
    (forall_exists_pos_pow_envKernel_of_isIrreducible Q hT_ne θ) x₀

/-- Since `x₀ ∉ T`, hitting `T` from `x₀` takes at least `1` step in `ℝ≥0∞`. -/
theorem one_le_meanSetHittingTime_envKernel (Q : Kernel (𝒳 × Ξ) 𝒳) [IsMarkovKernel Q]
    (x₀ : 𝒳) {T : Set 𝒳} (hT : MeasurableSet T) (hx₀ : x₀ ∉ T) (θ : Ξ) :
    1 ≤ (envKernel Q θ).meanSetHittingTime T x₀ := by
  rw [(envKernel Q θ).meanSetHittingTime_eq_one_add_lintegral hT hx₀]
  exact le_self_add

/-- Whenever `(envKernel Q θ).meanSetHittingTime T x₀ ≠ ⊤` and `x₀ ∉ T`, the real mean switching
time satisfies `1 ≤ meanSwitchingTime Q x₀ T θ`. -/
theorem one_le_meanSwitchingTime (Q : Kernel (𝒳 × Ξ) 𝒳) [IsMarkovKernel Q]
    (x₀ : 𝒳) {T : Set 𝒳} (hT : MeasurableSet T) (hx₀ : x₀ ∉ T) {θ : Ξ}
    (hfin : (envKernel Q θ).meanSetHittingTime T x₀ ≠ ⊤) :
    1 ≤ meanSwitchingTime Q x₀ T θ := by
  rw [meanSwitchingTime_apply]
  simpa only [ENNReal.toReal_one] using
    ENNReal.toReal_mono hfin (one_le_meanSetHittingTime_envKernel Q x₀ hT hx₀ θ)

/-- Under `Assumption 1` (`Continuous (meanSwitchingTime Q x₀ T)`) on a compact environment space
`Ξ`, `meanSwitchingTime Q x₀ T` is `μ`-integrable. -/
theorem integrable_meanSwitchingTime_of_continuous [TopologicalSpace Ξ] [CompactSpace Ξ]
    [OpensMeasurableSpace Ξ] (μ : Measure Ξ) [IsFiniteMeasure μ]
    (Q : Kernel (𝒳 × Ξ) 𝒳) [IsMarkovKernel Q] (x₀ : 𝒳) (T : Set 𝒳)
    (hcont : Continuous (meanSwitchingTime Q x₀ T)) :
    Integrable (meanSwitchingTime Q x₀ T) μ :=
  hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Under `x₀ ∉ T` and almost-sure finiteness of `meanSetHittingTime T x₀`, the normalization
constant satisfies `1 ≤ ∫ θ, meanSwitchingTime Q x₀ T θ ∂μ`
(`\label{def:normalization_contant}`). -/
theorem one_le_integral_meanSwitchingTime (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (Q : Kernel (𝒳 × Ξ) 𝒳) [IsMarkovKernel Q] (x₀ : 𝒳) {T : Set 𝒳}
    (hT : MeasurableSet T) (hx₀ : x₀ ∉ T)
    (hint : Integrable (meanSwitchingTime Q x₀ T) μ)
    (hfin : ∀ᵐ θ ∂μ, (envKernel Q θ).meanSetHittingTime T x₀ ≠ ⊤) :
    1 ≤ ∫ θ, meanSwitchingTime Q x₀ T θ ∂μ := by
  have hae : (fun _ : Ξ ↦ (1 : ℝ)) ≤ᵐ[μ] meanSwitchingTime Q x₀ T :=
    hfin.mono fun θ hθ ↦ one_le_meanSwitchingTime Q x₀ hT hx₀ hθ
  have hle := integral_mono_ae (integrable_const (1 : ℝ)) hint hae
  simpa using hle

/-- Under `x₀ ∉ T`, integrability of `meanSwitchingTime Q x₀ T`, and `μ`-a.e. finiteness of
`meanSetHittingTime`, `occupationMeasure μ (meanSwitchingTime Q x₀ T)` is a probability measure. -/
theorem isProbabilityMeasure_occupationMeasure_meanSwitchingTime (μ : Measure Ξ)
    [IsProbabilityMeasure μ] (Q : Kernel (𝒳 × Ξ) 𝒳) [IsMarkovKernel Q] (x₀ : 𝒳) {T : Set 𝒳}
    (hT : MeasurableSet T) (hx₀ : x₀ ∉ T)
    (hint : Integrable (meanSwitchingTime Q x₀ T) μ)
    (hfin : ∀ᵐ θ ∂μ, (envKernel Q θ).meanSetHittingTime T x₀ ≠ ⊤) :
    IsProbabilityMeasure (occupationMeasure μ (meanSwitchingTime Q x₀ T)) := by
  have hnn : (0 : Ξ → ℝ) ≤ᵐ[μ] meanSwitchingTime Q x₀ T :=
    Filter.Eventually.of_forall fun θ ↦ by
      rw [meanSwitchingTime_apply]
      exact ENNReal.toReal_nonneg
  exact isProbabilityMeasure_occupationMeasure hint hnn
    (zero_lt_one.trans_le (one_le_integral_meanSwitchingTime μ Q x₀ hT hx₀ hint hfin))

/-- Standing-assumption specialization (`Assumption 1` + finite irreducible environment chains):
`occupationMeasure μ (meanSwitchingTime Q x₀ T)` is a probability measure with `1 ≤ ∫ m dμ`. -/
theorem isProbabilityMeasure_occupationMeasure_of_continuous [Finite 𝒳]
    [TopologicalSpace Ξ] [CompactSpace Ξ] [OpensMeasurableSpace Ξ]
    (μ : Measure Ξ) [IsProbabilityMeasure μ] (Q : Kernel (𝒳 × Ξ) 𝒳) [IsMarkovKernel Q]
    (x₀ : 𝒳) {T : Set 𝒳} (hT_ne : T.Nonempty) (hT : MeasurableSet T) (hx₀ : x₀ ∉ T)
    (hirr : ∀ θ : Ξ, ProbabilityTheory.Kernel.IsIrreducible Measure.count (envKernel Q θ))
    (hcont : Continuous (meanSwitchingTime Q x₀ T)) :
    IsProbabilityMeasure (occupationMeasure μ (meanSwitchingTime Q x₀ T)) := by
  have hint := integrable_meanSwitchingTime_of_continuous μ Q x₀ T hcont
  have hfin : ∀ᵐ θ ∂μ, (envKernel Q θ).meanSetHittingTime T x₀ ≠ ⊤ :=
    Filter.Eventually.of_forall fun θ ↦ by
      have := hirr θ
      exact meanSetHittingTime_envKernel_ne_top_of_finite Q x₀ hT_ne hT θ
  exact isProbabilityMeasure_occupationMeasure_meanSwitchingTime μ Q x₀ hT hx₀ hint hfin

end FiniteIrreducibleAndAssumption1

/-! ### Section 2.1: Renewal Block Structure & Remark 1 -/

section RenewalBlocks

/-- Environment state `Θ_{k+1} := η_{S_k + 1}` active during the `(k+1)`-th inter-switching
block `{S_k + 1, …, S_{k+1}}` (defaulting to `(ω 1).2` if `S_k = ⊤`). -/
noncomputable def cycleEnv {𝒳 Ξ : Type*} (T : Set 𝒳) (k : ℕ) (ω : ℕ → 𝒳 × Ξ) : Ξ :=
  match switchingTime T k ω with
  | ⊤ => (ω 1).2
  | (s : ℕ) => (ω (s + 1)).2

/-- Definitional equation for `cycleEnv`. -/
theorem cycleEnv_def {𝒳 Ξ : Type*} (T : Set 𝒳) (k : ℕ) (ω : ℕ → 𝒳 × Ξ) :
    cycleEnv T k ω =
      match switchingTime T k ω with
      | ⊤ => (ω 1).2
      | (s : ℕ) => (ω (s + 1)).2 := by rfl

@[simp, grind =]
theorem cycleEnv_zero {𝒳 Ξ : Type*} (T : Set 𝒳) (ω : ℕ → 𝒳 × Ξ) :
    cycleEnv T 0 ω = (ω 1).2 := by
  simp [cycleEnv_def]

/-- Evaluation of `cycleEnv T k ω` when `switchingTime T k ω = s`. -/
theorem cycleEnv_of_switchingTime_eq_coe {𝒳 Ξ : Type*} (T : Set 𝒳) (k s : ℕ)
    {ω : ℕ → 𝒳 × Ξ} (h : switchingTime T k ω = (s : WithTop ℕ)) :
    cycleEnv T k ω = (ω (s + 1)).2 := by
  simp [cycleEnv_def, h]

/-- Joint `(k+1)`-th renewal block pair `(Θ_{k+1}, τ_{k+1}) = (cycleEnv T k, interSwitchingTime T
(k + 1))`. -/
noncomputable def blockPair {𝒳 Ξ : Type*} (T : Set 𝒳) (k : ℕ)
    (ω : ℕ → 𝒳 × Ξ) : Ξ × ℝ≥0∞ :=
  (cycleEnv T k ω, interSwitchingTime T (k + 1) ω)

/-- Definitional equation for `blockPair`. -/
theorem blockPair_def {𝒳 Ξ : Type*} (T : Set 𝒳) (k : ℕ) (ω : ℕ → 𝒳 × Ξ) :
    blockPair T k ω = (cycleEnv T k ω, interSwitchingTime T (k + 1) ω) := by rfl

@[simp, grind =]
theorem blockPair_apply {𝒳 Ξ : Type*} (T : Set 𝒳) (k : ℕ) (ω : ℕ → 𝒳 × Ξ) :
    blockPair T k ω = (cycleEnv T k ω, interSwitchingTime T (k + 1) ω) := by rfl

/-- Shifting time by `d` decomposes `hittingAfter` at `d + a` as `d + hittingAfter` at `a`. -/
theorem hittingAfter_fst_add {𝒳 Ξ : Type*} (T : Set 𝒳) (d a : ℕ) (ω : ℕ → 𝒳 × Ξ) :
    hittingAfter (fun n v ↦ (v n).1) T (d + a) ω =
      (d : WithTop ℕ) +
        hittingAfter (fun n v ↦ (v n).1) T a ((shift (𝒳 × Ξ))^[d] ω) := by
  refine le_antisymm ?_ ?_
  · induction ht : hittingAfter (fun n v ↦ (v n).1) T a ((shift (𝒳 × Ξ))^[d] ω)
      using WithTop.recTopCoe with
    | top => simp
    | coe k =>
      obtain ⟨j, ⟨hj1, hj2⟩, hjT⟩ :=
        (hittingAfter_le_iff (u := fun n (v : ℕ → 𝒳 × Ξ) ↦ (v n).1) (s := T)
          (n := a) (i := k) (ω := (shift (𝒳 × Ξ))^[d] ω)).1 ht.le
      simp only [shift_iterate_apply] at hjT
      have hjT' : (ω (d + j)).1 ∈ T := by rwa [Nat.add_comm]
      have hle : hittingAfter (fun n v ↦ (v n).1) T (d + a) ω ≤
          ((d + j : ℕ) : WithTop ℕ) :=
        (hittingAfter_le_iff (u := fun n (v : ℕ → 𝒳 × Ξ) ↦ (v n).1) (s := T)
          (n := d + a) (i := d + j) (ω := ω)).2 ⟨d + j, ⟨by omega, by omega⟩, hjT'⟩
      have hsum : ((d + j : ℕ) : WithTop ℕ) ≤ (d : WithTop ℕ) + (k : WithTop ℕ) := by
        exact_mod_cast (by omega : d + j ≤ d + k)
      exact hle.trans hsum
  · induction h : hittingAfter (fun n v ↦ (v n).1) T (d + a) ω using WithTop.recTopCoe with
    | top => exact le_top
    | coe r =>
      obtain ⟨j, ⟨hj1, hj2⟩, hjT⟩ :=
        (hittingAfter_le_iff (u := fun n (v : ℕ → 𝒳 × Ξ) ↦ (v n).1) (s := T)
          (n := d + a) (i := r) (ω := ω)).1 h.le
      have hjT' : ((shift (𝒳 × Ξ))^[d] ω (j - d)).1 ∈ T := by
        simp only [shift_iterate_apply]
        rwa [Nat.sub_add_cancel (by omega)]
      have hhit : hittingAfter (fun n v ↦ (v n).1) T a ((shift (𝒳 × Ξ))^[d] ω) ≤
          ((j - d : ℕ) : WithTop ℕ) :=
        (hittingAfter_le_iff (u := fun n (v : ℕ → 𝒳 × Ξ) ↦ (v n).1) (s := T)
          (n := a) (i := j - d) (ω := (shift (𝒳 × Ξ))^[d] ω)).2
            ⟨j - d, ⟨by omega, le_rfl⟩, hjT'⟩
      have hsum : (d : WithTop ℕ) + ((j - d : ℕ) : WithTop ℕ) ≤ (r : WithTop ℕ) := by
        exact_mod_cast (by omega : d + (j - d) ≤ r)
      exact (add_le_add_right hhit _).trans hsum

/-- Renewal decomposition of `switchingTime T (k + 1)` when `switchingTime T 1 ω = m + 1`. -/
theorem switchingTime_succ_of_switchingTime_one_eq {𝒳 Ξ : Type*} (T : Set 𝒳) {m : ℕ}
    {ω : ℕ → 𝒳 × Ξ} (h1 : switchingTime T 1 ω = ((m + 1 : ℕ) : WithTop ℕ)) (k : ℕ) :
    switchingTime T (k + 1) ω =
      ((m + 1 : ℕ) : WithTop ℕ) + switchingTime T k ((shift (𝒳 × Ξ))^[m + 1] ω) := by
  induction k with
  | zero => simp [h1]
  | succ k ih =>
    induction ht : switchingTime T k ((shift (𝒳 × Ξ))^[m + 1] ω) using WithTop.recTopCoe with
    | top =>
      have hk1 : switchingTime T (k + 1) ω = ⊤ := by rw [ih, ht, add_top]
      rw [switchingTime_succ_of_top T (k + 1) hk1, switchingTime_succ_of_top T k ht, add_top]
    | coe r =>
      have hk1 : switchingTime T (k + 1) ω = ((m + 1 + r : ℕ) : WithTop ℕ) := by
        rw [ih, ht]
        norm_cast
      rw [switchingTime_succ_of_coe T (k + 1) (m + 1 + r) hk1,
        switchingTime_succ_of_coe T k r ht, ← WithTop.coe_natCast,
        show m + 1 + r + 1 = (m + 1) + (r + 1) by omega]
      exact hittingAfter_fst_add T (m + 1) (r + 1) ω

/-- Coercion `ENat.toENNReal` distributes over `(1 : WithTop ℕ) + t`. -/
theorem withTop_toENNReal_one_add (t : WithTop ℕ) :
    ENat.toENNReal ((1 : WithTop ℕ) + t) = 1 + ENat.toENNReal t := by
  let t' : ℕ∞ := t
  change ENat.toENNReal (1 + t') = 1 + ENat.toENNReal t'
  rw [ENat.toENNReal_add, ENat.toENNReal_one]

/-- Shift invariance of `interSwitchingTime T (k + 2)` after the first switching time `m + 1`. -/
theorem interSwitchingTime_succ_succ_of_one {𝒳 Ξ : Type*} (T : Set 𝒳) {m : ℕ}
    {ω : ℕ → 𝒳 × Ξ} (h1 : switchingTime T 1 ω = ((m + 1 : ℕ) : WithTop ℕ)) (k : ℕ) :
    interSwitchingTime T (k + 2) ω =
      interSwitchingTime T (k + 1) ((shift (𝒳 × Ξ))^[m + 1] ω) := by
  rw [interSwitchingTime_def, interSwitchingTime_def, show k + 2 - 1 = k + 1 by omega,
    Nat.add_sub_cancel, switchingTime_succ_of_switchingTime_one_eq T h1 (k + 1),
    switchingTime_succ_of_switchingTime_one_eq T h1 k]
  generalize switchingTime T (k + 1) ((shift (𝒳 × Ξ))^[m + 1] ω) = a
  generalize switchingTime T k ((shift (𝒳 × Ξ))^[m + 1] ω) = b
  cases a using WithTop.recTopCoe <;> cases b using WithTop.recTopCoe
  · rw [add_top]
  · next r2 =>
    have h2 : ((m + 1 : ℕ) : ℕ∞) + (r2 : ℕ∞) = ((m + 1 + r2 : ℕ) : ℕ∞) := by norm_cast
    change ENat.toENNReal (((m + 1 : ℕ) : ℕ∞) + ⊤) -
        ENat.toENNReal (((m + 1 : ℕ) : ℕ∞) + (r2 : ℕ∞)) =
      ENat.toENNReal (⊤ : ℕ∞) - ENat.toENNReal (r2 : ℕ∞)
    rw [add_top, h2, ENat.toENNReal_top, ENat.toENNReal_coe, ENat.toENNReal_coe,
      ENNReal.top_sub (ENNReal.natCast_ne_top _), ENNReal.top_sub (ENNReal.natCast_ne_top _)]
  · next r1 =>
    change ENat.toENNReal (((m + 1 : ℕ) : ℕ∞) + (r1 : ℕ∞)) -
        ENat.toENNReal (((m + 1 : ℕ) : ℕ∞) + ⊤) =
      ENat.toENNReal (r1 : ℕ∞) - ENat.toENNReal (⊤ : ℕ∞)
    rw [add_top, ENat.toENNReal_top, ENNReal.sub_top, ENNReal.sub_top]
  · next r1 r2 =>
    have h1' : ((m + 1 : ℕ) : ℕ∞) + (r1 : ℕ∞) = ((m + 1 + r1 : ℕ) : ℕ∞) := by norm_cast
    have h2' : ((m + 1 : ℕ) : ℕ∞) + (r2 : ℕ∞) = ((m + 1 + r2 : ℕ) : ℕ∞) := by norm_cast
    change ENat.toENNReal (((m + 1 : ℕ) : ℕ∞) + (r1 : ℕ∞)) -
        ENat.toENNReal (((m + 1 : ℕ) : ℕ∞) + (r2 : ℕ∞)) =
      ENat.toENNReal (r1 : ℕ∞) - ENat.toENNReal (r2 : ℕ∞)
    rw [h1', h2', ENat.toENNReal_coe, ENat.toENNReal_coe, ENat.toENNReal_coe, ENat.toENNReal_coe]
    rcases le_total r1 r2 with hle | hle
    · rw [tsub_eq_zero_of_le (by exact_mod_cast (by omega : m + 1 + r1 ≤ m + 1 + r2)),
        tsub_eq_zero_of_le (by exact_mod_cast hle)]
    · rw [← ENNReal.natCast_sub, ← ENNReal.natCast_sub]
      exact_mod_cast (by omega : m + 1 + r1 - (m + 1 + r2) = r1 - r2)

/-- Shift invariance of `cycleEnv T (k + 1)` after the first switching time `m + 1`. -/
theorem cycleEnv_succ_of_one {𝒳 Ξ : Type*} (T : Set 𝒳) {m : ℕ}
    {ω : ℕ → 𝒳 × Ξ} (h1 : switchingTime T 1 ω = ((m + 1 : ℕ) : WithTop ℕ)) {k : ℕ}
    (hk : switchingTime T k ((shift (𝒳 × Ξ))^[m + 1] ω) ≠ ⊤) :
    cycleEnv T (k + 1) ω = cycleEnv T k ((shift (𝒳 × Ξ))^[m + 1] ω) := by
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hk
  have hk1 : switchingTime T (k + 1) ω = ((m + 1 + r : ℕ) : WithTop ℕ) := by
    rw [switchingTime_succ_of_switchingTime_one_eq T h1 k, ← hr]; norm_cast
  rw [cycleEnv_of_switchingTime_eq_coe T (k + 1) (m + 1 + r) hk1,
    cycleEnv_of_switchingTime_eq_coe T k r hr.symm, shift_iterate_apply]
  congr 2; omega

/-- Restart distribution on `𝒳 × Ξ` sampling `θ' ~ μ` and taking one `Q(x₀, θ')` step. -/
noncomputable def ssmcRestartMeasure {𝒳 Ξ : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace Ξ] (μ : Measure Ξ) (Q : Kernel (𝒳 × Ξ) 𝒳) (x₀ : 𝒳) : Measure (𝒳 × Ξ) :=
  μ.bind (Q.comap (fun θ' ↦ (x₀, θ')) (measurable_const.prodMk measurable_id) ×ₖ Kernel.id)

/-- Definitional equation for `ssmcRestartMeasure`. -/
theorem ssmcRestartMeasure_def {𝒳 Ξ : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace Ξ] (μ : Measure Ξ) (Q : Kernel (𝒳 × Ξ) 𝒳) (x₀ : 𝒳) :
    ssmcRestartMeasure μ Q x₀ =
      μ.bind
        (Q.comap (fun θ' ↦ (x₀, θ')) (measurable_const.prodMk measurable_id) ×ₖ Kernel.id) := by
  rfl

/-- `ssmcRestartMeasure μ Q x₀` is a probability measure. -/
instance instIsProbabilityMeasureSsmcRestartMeasure {𝒳 Ξ : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (Q : Kernel (𝒳 × Ξ) 𝒳) [IsMarkovKernel Q] (x₀ : 𝒳) :
    IsProbabilityMeasure (ssmcRestartMeasure μ Q x₀) := by
  dsimp only [ssmcRestartMeasure]
  infer_instance

private lemma ssmcRestartMeasure_apply_eq_lintegral {𝒳 Ξ : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace Ξ] (μ : Measure Ξ) (Q : Kernel (𝒳 × Ξ) 𝒳) [IsSFiniteKernel Q]
    (x₀ : 𝒳) {E : Set (𝒳 × Ξ)} (hE : MeasurableSet E) :
    ssmcRestartMeasure μ Q x₀ E =
      ∫⁻ θ, ((Q (x₀, θ)).prod (Measure.dirac θ)) E ∂μ := by
  rw [ssmcRestartMeasure, Measure.bind_apply hE (Kernel.aemeasurable _)]
  refine lintegral_congr fun θ ↦ ?_
  simp [Kernel.prod_apply, Kernel.id_apply]

/-- Pushing `ssmcLaw` forward by one time step yields `markovChainLaw` from
`ssmcRestartMeasure`. -/
theorem ssmcLaw_map_shift_one {𝒳 Ξ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ξ]
    (μ : Measure Ξ) [IsProbabilityMeasure μ] (Q : Kernel (𝒳 × Ξ) 𝒳) [IsMarkovKernel Q]
    (x₀ : 𝒳) {T : Set 𝒳} (hT : MeasurableSet T) (hx₀ : x₀ ∉ T) :
    (ssmcLaw μ Q x₀ hT).map (shift (𝒳 × Ξ))^[1] =
      markovChainLaw (ssmcRestartMeasure μ Q x₀) (ssmcKernel μ Q x₀ hT) := by
  rw [ssmcLaw_def, Measure.markovChainLaw_map_shift_iterate, pow_one]
  congr 1
  ext E hE
  rw [Measure.bind_apply hE (Kernel.aemeasurable _)]
  change ∫⁻ p : 𝒳 × Ξ, ssmcKernel μ Q x₀ hT p E ∂(Measure.dirac x₀).prod μ = _
  rw [lintegral_prod _ (Kernel.measurable_coe _ hE).aemeasurable,
    lintegral_dirac' x₀ (Kernel.measurable_coe (ssmcKernel μ Q x₀ hT) hE).lintegral_prod_right,
    ssmcRestartMeasure_apply_eq_lintegral μ Q x₀ hE]
  refine lintegral_congr fun θ ↦ ?_
  rw [ssmcKernel_apply_of_notMem μ Q x₀ hT hx₀ θ]

/-- First hitting time of `Prod.fst ⁻¹' T` from time `0` on `(𝒳 × Ξ)^ℕ`. -/
noncomputable def hitTargetB {𝒳 Ξ : Type*} (T : Set 𝒳) :
    (ℕ → 𝒳 × Ξ) → WithTop ℕ :=
  hittingAfter (fun n w ↦ w n) (Prod.fst ⁻¹' T) 0

/-- Definitional equation for `hitTargetB`. -/
theorem hitTargetB_def {𝒳 Ξ : Type*} (T : Set 𝒳) :
    hitTargetB (Ξ := Ξ) T = hittingAfter (fun n w ↦ w n) (Prod.fst ⁻¹' T) 0 := by rfl

@[simp, grind =]
theorem hitTargetB_apply {𝒳 Ξ : Type*} (T : Set 𝒳) (Y : ℕ → 𝒳 × Ξ) :
    hitTargetB T Y = hittingAfter (fun n v ↦ (v n).1) T 0 Y := by rfl

/-- `hitTargetB T` is a stopping time for the canonical coordinate filtration `Filtration.piLE`. -/
theorem isStoppingTime_hitTargetB {𝒳 Ξ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ξ]
    {T : Set 𝒳} (hT : MeasurableSet T) :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ 𝒳 × Ξ)) (hitTargetB T) :=
  Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0) (hT.preimage measurable_fst)

/-- Measurability of `hitTargetB T`. -/
theorem measurable_hitTargetB {𝒳 Ξ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ξ]
    {T : Set 𝒳} (hT : MeasurableSet T) :
    Measurable (hitTargetB (Ξ := Ξ) T) :=
  (isStoppingTime_hitTargetB hT).measurable'

/-- First renewal block pair `(Y_0.2, 1 + hitTargetB T Y)` on a restarted trajectory `Y`. -/
noncomputable def firstCycleBlock {𝒳 Ξ : Type*} (T : Set 𝒳)
    (Y : ℕ → 𝒳 × Ξ) : Ξ × ℝ≥0∞ :=
  ((Y 0).2, 1 + ENat.toENNReal (hitTargetB T Y))

/-- Definitional equation for `firstCycleBlock`. -/
theorem firstCycleBlock_def {𝒳 Ξ : Type*} (T : Set 𝒳) :
    firstCycleBlock (Ξ := Ξ) T = fun Y ↦ ((Y 0).2, 1 + ENat.toENNReal (hitTargetB T Y)) := by rfl

@[simp, grind =]
theorem firstCycleBlock_apply {𝒳 Ξ : Type*} (T : Set 𝒳) (Y : ℕ → 𝒳 × Ξ) :
    firstCycleBlock T Y = ((Y 0).2, 1 + ENat.toENNReal (hitTargetB T Y)) := by rfl

/-- Post-hit shifted trajectory starting immediately after `hitTargetB T Y`. -/
noncomputable def nextCycleStart {𝒳 Ξ : Type*} (T : Set 𝒳)
    (Y : ℕ → 𝒳 × Ξ) : ℕ → 𝒳 × Ξ :=
  (shift (𝒳 × Ξ))^[1] (stoppedValue (fun n ↦ (shift (𝒳 × Ξ))^[n]) (hitTargetB T) Y)

/-- Definitional equation for `nextCycleStart`. -/
theorem nextCycleStart_def {𝒳 Ξ : Type*} (T : Set 𝒳) :
    nextCycleStart (Ξ := Ξ) T =
      fun Y ↦
        (shift (𝒳 × Ξ))^[1] (stoppedValue (fun n ↦ (shift (𝒳 × Ξ))^[n]) (hitTargetB T) Y) := by
  rfl

@[simp, grind =]
theorem nextCycleStart_apply {𝒳 Ξ : Type*} (T : Set 𝒳) (Y : ℕ → 𝒳 × Ξ) :
    nextCycleStart T Y =
      (shift (𝒳 × Ξ))^[1] (stoppedValue (fun n ↦ (shift (𝒳 × Ξ))^[n]) (hitTargetB T) Y) := by
  rfl

/-- Iterated renewal block pair on a restarted trajectory via `nextCycleStart`. -/
noncomputable def iterCycleBlock {𝒳 Ξ : Type*} (T : Set 𝒳) :
    ℕ → (ℕ → 𝒳 × Ξ) → Ξ × ℝ≥0∞
  | 0, Y => firstCycleBlock T Y
  | k + 1, Y => iterCycleBlock T k (nextCycleStart T Y)

@[simp, grind =]
theorem iterCycleBlock_zero {𝒳 Ξ : Type*} (T : Set 𝒳) (Y : ℕ → 𝒳 × Ξ) :
    iterCycleBlock T 0 Y = firstCycleBlock T Y := by rfl

@[simp, grind =]
theorem iterCycleBlock_succ {𝒳 Ξ : Type*} (T : Set 𝒳) (k : ℕ) (Y : ℕ → 𝒳 × Ξ) :
    iterCycleBlock T (k + 1) Y = iterCycleBlock T k (nextCycleStart T Y) := by rfl

private lemma measurable_firstCycleBlock_stopping {𝒳 Ξ : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace Ξ] {T : Set 𝒳} (hT : MeasurableSet T) :
    Measurable[(isStoppingTime_hitTargetB (Ξ := Ξ) hT).measurableSpace] (firstCycleBlock T) := by
  have hτ := isStoppingTime_hitTargetB (Ξ := Ξ) hT
  have hY0 : Measurable[hτ.measurableSpace] (fun Y : ℕ → 𝒳 × Ξ ↦ Y 0) :=
    Measurable.of_comap_le (by
      rintro _ ⟨E, hE, rfl⟩
      exact (hτ.measurableSet _).2
        ⟨le_iSup Filtration.piLE 0 _ ((Filtration.adapted_piLE 0) hE),
          fun i ↦ ((Filtration.piLE.mono (Nat.zero_le i)) _ ((Filtration.adapted_piLE 0) hE)).inter
            (hτ.measurableSet_le i)⟩)
  exact (measurable_snd.comp hY0).prodMk (measurable_const.add
    ((measurable_of_countable (fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp hτ.measurable))

/-- Measurability of `nextCycleStart T`. -/
theorem measurable_nextCycleStart {𝒳 Ξ : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace Ξ] {T : Set 𝒳} (hT : MeasurableSet T) :
    Measurable (nextCycleStart (Ξ := Ξ) T) :=
  (measurable_shift_iterate 1).comp
    (measurable_stoppedValue_of_countable (fun n ↦ measurable_shift_iterate n)
      (measurable_hitTargetB hT))

/-- Measurability of `iterCycleBlock T k`. -/
theorem measurable_iterCycleBlock {𝒳 Ξ : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace Ξ] {T : Set 𝒳} (hT : MeasurableSet T) (k : ℕ) :
    Measurable (iterCycleBlock (Ξ := Ξ) T k) := by
  induction k with
  | zero =>
    exact (measurable_firstCycleBlock_stopping hT).mono
      (isStoppingTime_hitTargetB hT).measurableSpace_le le_rfl
  | succ _ ih => exact ih.comp (measurable_nextCycleStart hT)

/-- Measurability of the `k`-th switching time `S_k`. -/
theorem measurable_switchingTime {𝒳 Ξ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ξ]
    {T : Set 𝒳} (hT : MeasurableSet T) (k : ℕ) :
    Measurable (switchingTime (Ξ := Ξ) T k) := by
  induction k with
  | zero => rw [funext (switchingTime_zero T)]; exact measurable_const
  | succ k ih =>
    let step : WithTop ℕ × (ℕ → 𝒳 × Ξ) → WithTop ℕ := fun p ↦
      match p.1 with
      | ⊤ => ⊤
      | (r : ℕ) => hittingAfter (fun n (v : ℕ → 𝒳 × Ξ) ↦ (v n).1) T (r + 1) p.2
    have hstep : Measurable step := measurable_from_prod_countable_right fun s ↦ by
      cases s with
      | top => exact measurable_const
      | coe r => exact (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := r + 1)
          (hT.preimage measurable_fst)).measurable'
    have hsucc : switchingTime (Ξ := Ξ) T (k + 1) = step ∘ fun ω ↦ (switchingTime T k ω, ω) := by
      ext ω; cases h : switchingTime T k ω with
      | top => simp [step, h, switchingTime_succ_of_top T k h]
      | coe r => simp [step, h, switchingTime_succ_of_coe T k r h]
    rw [hsucc]; exact hstep.comp (ih.prodMk measurable_id)

/-- Measurability of the `(k+1)`-th cycle environment `Θ_{k+1} = cycleEnv T k`. -/
theorem measurable_cycleEnv {𝒳 Ξ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ξ]
    {T : Set 𝒳} (hT : MeasurableSet T) (k : ℕ) :
    Measurable (cycleEnv (Ξ := Ξ) T k) := by
  refine (measurable_from_prod_countable_right (f := fun p : WithTop ℕ × (ℕ → 𝒳 × Ξ) ↦
    match p.1 with | ⊤ => (p.2 1).2 | (r : ℕ) => (p.2 (r + 1)).2) fun s ↦ ?_).comp
      ((measurable_switchingTime hT k).prodMk measurable_id)
  cases s <;> exact measurable_snd.comp (measurable_pi_apply _)

/-- Measurability of the `i`-th inter-switching duration `τ_i = interSwitchingTime T i`. -/
theorem measurable_interSwitchingTime {𝒳 Ξ : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace Ξ] {T : Set 𝒳} (hT : MeasurableSet T) (i : ℕ) :
    Measurable (interSwitchingTime (Ξ := Ξ) T i) := by
  rw [funext (interSwitchingTime_def T i)]
  have hcast : Measurable (fun t : WithTop ℕ ↦ ENat.toENNReal t) := measurable_of_countable _
  exact (hcast.comp (measurable_switchingTime hT i)).sub
    (hcast.comp (measurable_switchingTime hT (i - 1)))

/-- Measurability of the `(k+1)`-th renewal block pair `(Θ_{k+1}, τ_{k+1}) = blockPair T k`. -/
theorem measurable_blockPair {𝒳 Ξ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ξ]
    {T : Set 𝒳} (hT : MeasurableSet T) (k : ℕ) :
    Measurable (blockPair (Ξ := Ξ) T k) :=
  (measurable_cycleEnv hT k).prodMk (measurable_interSwitchingTime hT (k + 1))

/-- Strong Markov restart property for `nextCycleStart` on `hitTargetB`-stopping events. -/
theorem markovChainLaw_restart_restrict_map_nextCycleStart {𝒳 Ξ : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (Q : Kernel (𝒳 × Ξ) 𝒳) [IsMarkovKernel Q] (x₀ : 𝒳) {T : Set 𝒳} (hT : MeasurableSet T)
    (hfin : ∀ᵐ Y ∂markovChainLaw (ssmcRestartMeasure μ Q x₀) (ssmcKernel μ Q x₀ hT),
      hitTargetB T Y ≠ ⊤)
    {A : Set (ℕ → 𝒳 × Ξ)} (hA : MeasurableSet[(isStoppingTime_hitTargetB hT).measurableSpace] A) :
    ((markovChainLaw (ssmcRestartMeasure μ Q x₀) (ssmcKernel μ Q x₀ hT)).restrict A).map
        (nextCycleStart T) =
      markovChainLaw (ssmcRestartMeasure μ Q x₀) (ssmcKernel μ Q x₀ hT) A •
        markovChainLaw (ssmcRestartMeasure μ Q x₀) (ssmcKernel μ Q x₀ hT) := by
  set P₁ := markovChainLaw (ssmcRestartMeasure μ Q x₀) (ssmcKernel μ Q x₀ hT)
  set κ := ssmcKernel μ Q x₀ hT
  set ρ := (P₁.restrict A).map (stoppedValue (fun n w ↦ w n) (hitTargetB T))
  have hρ_finite : IsFiniteMeasure ρ := by
    dsimp only [ρ]; infer_instance
  have hshift_assoc : nextCycleStart T =
      (shift (𝒳 × Ξ))^[1] ∘ stoppedValue (fun n ↦ (shift (𝒳 × Ξ))^[n]) (hitTargetB T) := rfl
  rw [hshift_assoc,
    ← Measure.map_map (measurable_shift_iterate 1)
      (measurable_stoppedValue_of_countable (fun n ↦ measurable_shift_iterate n)
        (measurable_hitTargetB hT)),
    Measure.markovChainLaw_restrict_map_stoppedValue_shift_iterate_of_ae_ne_top
      (ssmcRestartMeasure μ Q x₀) κ (isStoppingTime_hitTargetB hT) hfin hA,
    Measure.markovChainLaw_map_shift_iterate, pow_one]
  have hρ_mem : ∀ᵐ y ∂ρ, y.1 ∈ T := by
    have hY_meas : Measurable (stoppedValue (fun n (w : ℕ → 𝒳 × Ξ) ↦ w n) (hitTargetB T)) :=
      (Filtration.adapted_piLE.measurable_stoppedValue (isStoppingTime_hitTargetB hT)).mono
        (isStoppingTime_hitTargetB hT).measurableSpace_le le_rfl
    rw [ae_map_iff hY_meas.aemeasurable (hT.preimage measurable_fst)]
    filter_upwards [ae_restrict_of_ae hfin] with Y hY
    exact hittingAfter_mem_set_of_ne_top hY
  have hbind : (κ : Kernel (𝒳 × Ξ) (𝒳 × Ξ)) ∘ₘ ρ =
      P₁ A • ssmcRestartMeasure μ Q x₀ := by
    ext E hE
    rw [Measure.bind_apply hE (Kernel.aemeasurable _), smul_apply, smul_eq_mul]
    have hae : (fun y : 𝒳 × Ξ ↦ κ y E) =ᵐ[ρ] fun _ ↦ ssmcRestartMeasure μ Q x₀ E := by
      filter_upwards [hρ_mem] with y hy
      rw [ssmcKernel_apply_of_mem μ Q x₀ hT hy y.2]
      rfl
    rw [lintegral_congr_ae hae, MeasureTheory.lintegral_const, mul_comm]
    congr 1
    rw [Measure.map_apply
      ((Filtration.adapted_piLE.measurable_stoppedValue (isStoppingTime_hitTargetB hT)).mono
        (isStoppingTime_hitTargetB hT).measurableSpace_le le_rfl) MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply_univ]
  rw [hbind]
  ext E hE
  dsimp only [P₁, κ]
  rw [Measure.markovChainLaw_eq_comp, Measure.markovChainLaw_eq_comp,
    Measure.bind_apply hE (Kernel.aemeasurable (ssmcKernel μ Q x₀ hT).markovChainKernel),
    smul_apply,
    Measure.bind_apply hE (Kernel.aemeasurable (ssmcKernel μ Q x₀ hT).markovChainKernel),
    lintegral_smul_measure]

/-- Product factorization for finite intersections of `iterCycleBlock` events under restart. -/
theorem markovChainLaw_restart_inter_iterCycleBlock {𝒳 Ξ : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (Q : Kernel (𝒳 × Ξ) 𝒳) [IsMarkovKernel Q] (x₀ : 𝒳) {T : Set 𝒳} (hT : MeasurableSet T)
    (hfin : ∀ᵐ Y ∂markovChainLaw (ssmcRestartMeasure μ Q x₀) (ssmcKernel μ Q x₀ hT),
      hitTargetB T Y ≠ ⊤)
    (m : ℕ) {C : Fin (m + 1) → Set (Ξ × ℝ≥0∞)} (hC : ∀ i, MeasurableSet (C i)) :
    markovChainLaw (ssmcRestartMeasure μ Q x₀) (ssmcKernel μ Q x₀ hT)
        (⋂ i : Fin (m + 1), (iterCycleBlock T i.1) ⁻¹' C i) =
      ∏ i : Fin (m + 1),
        markovChainLaw (ssmcRestartMeasure μ Q x₀) (ssmcKernel μ Q x₀ hT)
          ((firstCycleBlock T) ⁻¹' C i) := by
  set P₁ := markovChainLaw (ssmcRestartMeasure μ Q x₀) (ssmcKernel μ Q x₀ hT)
  induction m with
  | zero =>
    have h0 : (⋂ i : Fin 1, (iterCycleBlock T i.1) ⁻¹' C i) = (firstCycleBlock T) ⁻¹' C 0 := by
      ext Y; simp [Fin.forall_fin_one, iterCycleBlock]
    rw [h0, Fin.prod_univ_one]
  | succ m ih =>
    let A0 : Set (ℕ → 𝒳 × Ξ) := (firstCycleBlock T) ⁻¹' C 0
    have hA0 : MeasurableSet[(isStoppingTime_hitTargetB hT).measurableSpace] A0 :=
      (measurable_firstCycleBlock_stopping hT) (hC 0)
    let E_tail : Set (ℕ → 𝒳 × Ξ) :=
      ⋂ i : Fin (m + 1), (iterCycleBlock T i.1) ⁻¹' C i.succ
    have hE_tail : MeasurableSet E_tail :=
      MeasurableSet.iInter fun i ↦ (measurable_iterCycleBlock hT i.1) (hC i.succ)
    have hsplit : (⋂ i : Fin (m + 2), (iterCycleBlock T i.1) ⁻¹' C i) =
        A0 ∩ (nextCycleStart T) ⁻¹' E_tail := by
      ext Y
      simp only [mem_iInter, Fin.forall_fin_succ, mem_inter_iff, mem_preimage, A0, E_tail]
      rfl
    rw [hsplit, Set.inter_comm,
      ← Measure.restrict_apply ((measurable_nextCycleStart hT) hE_tail),
      ← Measure.map_apply (measurable_nextCycleStart hT) hE_tail,
      markovChainLaw_restart_restrict_map_nextCycleStart μ Q x₀ hT hfin hA0,
      smul_apply, smul_eq_mul, ih (fun i ↦ hC i.succ)]
    dsimp only [A0, P₁]
    exact (Fin.prod_univ_succ
      (fun i : Fin (m + 2) ↦
        markovChainLaw (ssmcRestartMeasure μ Q x₀) (ssmcKernel μ Q x₀ hT)
          (firstCycleBlock T ⁻¹' C i))).symm

private lemma prod_dirac_apply_eq_map {𝒳 Ξ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ξ]
    (ν : Measure 𝒳) (θ : Ξ) {E : Set (𝒳 × Ξ)} (hE : MeasurableSet E) :
    (ν.prod (Measure.dirac θ)) E = ν ((fun x : 𝒳 ↦ (x, θ)) ⁻¹' E) := by
  have hmk : Measurable (fun x : 𝒳 ↦ (x, θ)) := measurable_id.prodMk measurable_const
  rw [Measure.prod_apply hE, ← lintegral_indicator_one (hE.preimage hmk)]
  refine lintegral_congr fun x ↦ ?_
  rw [Measure.dirac_apply' _ (hE.preimage measurable_prodMk_left)]
  by_cases hx : (x, θ) ∈ E <;> simp [hx]

private lemma measurableSet_prefix_cylinder_of_adapted {Ω 𝒳 Ξ : Type*} [MeasurableSpace Ω]
    {𝓕 : Filtration ℕ ‹MeasurableSpace Ω›} [MeasurableSpace 𝒳] [MeasurableSpace Ξ]
    {f : ℕ → Ω → 𝒳 × Ξ} (hf : Adapted 𝓕 f) {T : Set 𝒳} (hT : MeasurableSet T) (k : ℕ)
    {D : ℕ → Set (𝒳 × Ξ)} (hD : ∀ i ≤ k, MeasurableSet (D i)) :
    MeasurableSet[𝓕 k] {ω : Ω | (∀ i < k + 1, (f i ω).1 ∉ T) ∧ ∀ i ≤ k, f i ω ∈ D i} := by
  have heq : {ω : Ω | (∀ i < k + 1, (f i ω).1 ∉ T) ∧ ∀ i ≤ k, f i ω ∈ D i} =
      (⋂ i : Fin (k + 1), (fun ω ↦ (f i.1 ω).1) ⁻¹' Tᶜ) ∩
      (⋂ i : Fin (k + 1), (f i.1) ⁻¹' D i.1) := by
    ext ω; simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage, mem_compl_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ h1 i.1 i.2, fun i ↦ h2 i.1 (Nat.lt_succ_iff.1 i.2)⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun i hi ↦ h1 ⟨i, hi⟩, fun i hi ↦ h2 ⟨i, Nat.lt_succ_of_le hi⟩⟩⟩
  rw [heq]
  exact (MeasurableSet.iInter fun i : Fin (k + 1) ↦ 𝓕.mono (Nat.lt_succ_iff.1 i.2) _
    (hT.compl.preimage (measurable_fst.comp (hf i.1)))).inter
    (MeasurableSet.iInter fun i : Fin (k + 1) ↦ 𝓕.mono (Nat.lt_succ_iff.1 i.2) _
      ((hD i.1 (by omega)).preimage (hf i.1)))

private lemma measurableSet_prefix_cylinder {𝒳 Ξ : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace Ξ] {T : Set 𝒳} (hT : MeasurableSet T) (k : ℕ)
    {D : ℕ → Set (𝒳 × Ξ)} (hD : ∀ i ≤ k, MeasurableSet (D i)) :
    MeasurableSet[Filtration.piLE k]
      {Y : ℕ → 𝒳 × Ξ | (∀ i < k + 1, (Y i).1 ∉ T) ∧ ∀ i ≤ k, Y i ∈ D i} :=
  measurableSet_prefix_cylinder_of_adapted Filtration.adapted_piLE hT k hD

private lemma measurableSet_prefix_cylinder_env {𝒳 Ξ : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace Ξ] {T : Set 𝒳} (hT : MeasurableSet T) (θ : Ξ) (k : ℕ)
    {D : ℕ → Set (𝒳 × Ξ)} (hD : ∀ i ≤ k, MeasurableSet (D i)) :
    MeasurableSet[Filtration.piLE k]
      {v : ℕ → 𝒳 | (∀ i < k + 1, v i ∉ T) ∧ ∀ i ≤ k, (v i, θ) ∈ D i} :=
  measurableSet_prefix_cylinder_of_adapted
    (fun i ↦ (Filtration.adapted_piLE i).prodMk measurable_const) hT k hD

private lemma markovChainLaw_env_prefix_cylinder_eq {𝒳 Ξ : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (Q : Kernel (𝒳 × Ξ) 𝒳) [IsMarkovKernel Q] (x₀ : 𝒳) {T : Set 𝒳} (hT : MeasurableSet T)
    (θ : Ξ) (k : ℕ) :
    ∀ {D : ℕ → Set (𝒳 × Ξ)}, (∀ i ≤ k, MeasurableSet (D i)) →
      markovChainLaw ((envKernel Q θ x₀).prod (Measure.dirac θ)) (ssmcKernel μ Q x₀ hT)
          {Y | (∀ i < k, (Y i).1 ∉ T) ∧ ∀ i ≤ k, Y i ∈ D i} =
        markovChainLaw (envKernel Q θ x₀) (envKernel Q θ)
          {v | (∀ i < k, v i ∉ T) ∧ ∀ i ≤ k, (v i, θ) ∈ D i} := by
  set νθ := (envKernel Q θ x₀).prod (Measure.dirac θ)
  set κ₁ := ssmcKernel μ Q x₀ hT
  set P_θ := markovChainLaw (envKernel Q θ x₀) (envKernel Q θ)
  induction k with
  | zero =>
    intro D hD
    have hmk0 : Measurable (fun x : 𝒳 ↦ (x, θ)) := measurable_id.prodMk measurable_const
    rw [show {Y : ℕ → 𝒳 × Ξ | (∀ i < 0, (Y i).1 ∉ T) ∧ ∀ i ≤ 0, Y i ∈ D i} =
        (fun Y ↦ Y 0) ⁻¹' D 0 by ext Y; simp,
      show {v : ℕ → 𝒳 | (∀ i < 0, v i ∉ T) ∧ ∀ i ≤ 0, (v i, θ) ∈ D i} =
        (fun v ↦ v 0) ⁻¹' ((fun x : 𝒳 ↦ (x, θ)) ⁻¹' D 0) by ext v; simp,
      ← Measure.map_apply (measurable_pi_apply 0) (hD 0 le_rfl),
      ← Measure.map_apply (measurable_pi_apply 0) (hmk0 (hD 0 le_rfl)),
      markovChainLaw_map_eval_zero, markovChainLaw_map_eval_zero]
    exact prod_dirac_apply_eq_map _ θ (hD 0 le_rfl)
  | succ k ih =>
    intro D hD
    let B_Y : Set (ℕ → 𝒳 × Ξ) := {Y | (∀ i < k + 1, (Y i).1 ∉ T) ∧ ∀ i ≤ k, Y i ∈ D i}
    let B_v : Set (ℕ → 𝒳) := {v | (∀ i < k + 1, v i ∉ T) ∧ ∀ i ≤ k, (v i, θ) ∈ D i}
    have hBY_filt := measurableSet_prefix_cylinder (Ξ := Ξ) hT k fun i hi ↦ hD i (by omega)
    have hBv_filt := measurableSet_prefix_cylinder_env hT θ k fun i hi ↦ hD i (by omega)
    rw [show {Y : ℕ → 𝒳 × Ξ | (∀ i < k + 1, (Y i).1 ∉ T) ∧ ∀ i ≤ k + 1, Y i ∈ D i} =
        B_Y ∩ (fun Y ↦ Y (k + 1)) ⁻¹' D (k + 1) by
          ext Y; simp only [B_Y, mem_ofPred_eq, mem_inter_iff, mem_preimage, Nat.le_iff_lt_or_eq]
          grind,
      show {v : ℕ → 𝒳 | (∀ i < k + 1, v i ∉ T) ∧ ∀ i ≤ k + 1, (v i, θ) ∈ D i} =
        B_v ∩ (fun v ↦ v (k + 1)) ⁻¹' ((fun x : 𝒳 ↦ (x, θ)) ⁻¹' D (k + 1)) by
          ext v; simp only [B_v, mem_ofPred_eq, mem_inter_iff, mem_preimage, Nat.le_iff_lt_or_eq]
          grind,
      Measure.markovChainLaw_inter_preimage_eval_succ νθ κ₁ k hBY_filt (hD (k + 1) le_rfl)]
    dsimp only [P_θ]
    have hmk_succ : Measurable (fun x : 𝒳 ↦ (x, θ)) := measurable_id.prodMk measurable_const
    rw [Measure.markovChainLaw_inter_preimage_eval_succ (envKernel Q θ x₀) (envKernel Q θ) k
      hBv_filt (hmk_succ (hD (k + 1) le_rfl))]
    let μ_Y : Measure (𝒳 × Ξ) := ((markovChainLaw νθ κ₁).restrict B_Y).map (fun Y ↦ Y k)
    let μ_v : Measure (𝒳 × Ξ) := (P_θ.restrict B_v).map (fun v ↦ (v k, θ))
    have hmk : Measurable (fun v : ℕ → 𝒳 ↦ (v k, θ)) :=
      (measurable_pi_apply k).prodMk measurable_const
    have hμ_eq : μ_Y = μ_v := by
      ext E hE
      rw [Measure.map_apply (measurable_pi_apply k) hE,
        Measure.restrict_apply (hE.preimage (measurable_pi_apply k)),
        Measure.map_apply hmk hE, Measure.restrict_apply (hE.preimage hmk)]
      let D' : ℕ → Set (𝒳 × Ξ) := fun i ↦ if i = k then (D k ∩ E) ∩ {p | p.1 ∉ T} else D i
      have hD' : ∀ i ≤ k, MeasurableSet (D' i) := fun i hi ↦ by
        dsimp only [D']; split_ifs with hik
        · subst hik; exact ((hD i (by omega)).inter hE).inter (hT.compl.preimage measurable_fst)
        · exact hD i (by omega)
      have hset_gen : ∀ (w : ℕ → 𝒳 × Ξ),
          (w k ∈ E ∧ (∀ i < k + 1, (w i).1 ∉ T) ∧ ∀ i ≤ k, w i ∈ D i) ↔
            ((∀ i < k, (w i).1 ∉ T) ∧ ∀ i ≤ k, w i ∈ D' i) := fun w ↦ by
        refine ⟨fun ⟨hEk, hT_lt, hD_le⟩ ↦ ⟨fun i hi ↦ hT_lt i (by omega), fun i hi ↦ ?_⟩,
          fun ⟨hT_lt, hD'_le⟩ ↦ ?_⟩
        · dsimp only [D']; split_ifs with hik
          · subst hik; exact ⟨⟨hD_le i hi, hEk⟩, hT_lt i (Nat.lt_succ_self i)⟩
          · exact hD_le i hi
        · have hk_mem := hD'_le k le_rfl
          simp only [D', ite_true, mem_inter_iff, mem_ofPred_eq] at hk_mem
          refine ⟨hk_mem.1.2, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
          · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl <;>
              [exact hT_lt i hlt; exact hk_mem.2]
          · have hi_mem := hD'_le i hi
            by_cases hik : i = k
            · subst hik
              have hi_mem' : (w i ∈ D i ∧ w i ∈ E) ∧ (w i).1 ∉ T := by simpa [D'] using hi_mem
              exact hi_mem'.1.1
            · simpa [D', hik] using hi_mem
      rw [show (fun Y ↦ Y k) ⁻¹' E ∩ B_Y = {Y | (∀ i < k, (Y i).1 ∉ T) ∧ ∀ i ≤ k, Y i ∈ D' i} by
          ext Y; exact hset_gen Y,
        show (fun v ↦ (v k, θ)) ⁻¹' E ∩ B_v =
          {v | (∀ i < k, v i ∉ T) ∧ ∀ i ≤ k, (v i, θ) ∈ D' i} by
          ext v; exact hset_gen (fun i ↦ (v i, θ))]
      exact ih hD'
    have hf : Measurable (fun p ↦ κ₁ p (D (k + 1))) := Kernel.measurable_coe _ (hD (k + 1) le_rfl)
    calc ∫⁻ Y in B_Y, κ₁ (Y k) (D (k + 1)) ∂markovChainLaw νθ κ₁
        = ∫⁻ p, κ₁ p (D (k + 1)) ∂μ_Y := (lintegral_map hf (measurable_pi_apply k)).symm
      _ = ∫⁻ p, κ₁ p (D (k + 1)) ∂μ_v := by rw [hμ_eq]
      _ = ∫⁻ v in B_v, κ₁ (v k, θ) (D (k + 1)) ∂P_θ := lintegral_map hf hmk
      _ = ∫⁻ v in B_v, envKernel Q θ (v k) {x | (x, θ) ∈ D (k + 1)} ∂P_θ := by
          refine lintegral_congr_ae ?_
          filter_upwards [ae_restrict_mem (Filtration.piLE.le k _ hBv_filt)] with v hv
          rw [ssmcKernel_apply_of_notMem μ Q x₀ hT (hv.1 k (Nat.lt_succ_self k)) θ, envKernel_apply]
          exact prod_dirac_apply_eq_map _ θ (hD (k + 1) le_rfl)

private lemma markovChainLaw_restart_apply_eq_lintegral {𝒳 Ξ : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ] (Q : Kernel (𝒳 × Ξ) 𝒳)
    [IsMarkovKernel Q] (x₀ : 𝒳) {T : Set 𝒳} (hT : MeasurableSet T) {E : Set (ℕ → 𝒳 × Ξ)}
    (hE : MeasurableSet E) :
    markovChainLaw (ssmcRestartMeasure μ Q x₀) (ssmcKernel μ Q x₀ hT) E =
      ∫⁻ θ, markovChainLaw ((envKernel Q θ x₀).prod (Measure.dirac θ))
        (ssmcKernel μ Q x₀ hT) E ∂μ := by
  let hK : Kernel Ξ (𝒳 × Ξ) :=
    Q.comap (fun θ' ↦ (x₀, θ')) (measurable_const.prodMk measurable_id) ×ₖ Kernel.id
  rw [Measure.markovChainLaw_eq_comp,
    Measure.bind_apply hE (Kernel.aemeasurable (ssmcKernel μ Q x₀ hT).markovChainKernel),
    ssmcRestartMeasure, Measure.lintegral_bind (Kernel.aemeasurable hK)
      (Kernel.measurable_coe (ssmcKernel μ Q x₀ hT).markovChainKernel hE).aemeasurable]
  refine lintegral_congr fun θ ↦ ?_
  have hprod : hK θ = (envKernel Q θ x₀).prod (Measure.dirac θ) := by
    simp [hK, Kernel.prod_apply, Kernel.id_apply, envKernel_apply]
  rw [hprod, Measure.markovChainLaw_eq_comp,
    Measure.bind_apply hE (Kernel.aemeasurable (ssmcKernel μ Q x₀ hT).markovChainKernel)]

private lemma markovChainLaw_coupledEnv_map_fst {𝒳 Ξ : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace Ξ] (Q : Kernel (𝒳 × Ξ) 𝒳) [IsMarkovKernel Q] (x₀ : 𝒳) (θ : Ξ) :
    (markovChainLaw ((envKernel Q θ x₀).prod (Measure.dirac θ))
      (Q ×ₖ Kernel.deterministic Prod.snd measurable_snd)).map (fun Y n ↦ (Y n).1) =
        markovChainLaw (envKernel Q θ x₀) (envKernel Q θ) := by
  have hpi_fst : Measurable (fun Y : ℕ → 𝒳 × Ξ ↦ fun n ↦ (Y n).1) :=
    Measurable.of_eval fun n ↦ measurable_fst.comp (measurable_pi_apply n)
  have hpi_mk : Measurable (fun v : ℕ → 𝒳 ↦ fun n ↦ (v n, θ)) :=
    Measurable.of_eval fun n ↦ (measurable_pi_apply n).prodMk measurable_const
  have hmk_meas : Measurable (fun x : 𝒳 ↦ (x, θ)) := measurable_id.prodMk measurable_const
  have hmap_mk : (markovChainLaw (envKernel Q θ x₀) (envKernel Q θ)).map (fun v n ↦ (v n, θ)) =
      markovChainLaw ((envKernel Q θ x₀).prod (Measure.dirac θ))
        (Q ×ₖ Kernel.deterministic Prod.snd measurable_snd) := by
    rw [Measure.markovChainLaw_map_comp (envKernel Q θ x₀) (envKernel Q θ)
      (Q ×ₖ Kernel.deterministic Prod.snd measurable_snd) hmk_meas]
    · congr 1; ext E hE; rw [Measure.map_apply hmk_meas hE, prod_dirac_apply_eq_map _ θ hE]
    · intro x; ext E hE; rw [Measure.map_apply hmk_meas hE, Kernel.prod_apply,
        Kernel.deterministic_apply, envKernel_apply, prod_dirac_apply_eq_map _ θ hE]
  rw [← hmap_mk, Measure.map_map hpi_fst hpi_mk]; exact Measure.map_id

private lemma measure_withTop_partition {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {τ : Ω → WithTop ℕ} (hτ : Measurable τ) {E : Set Ω} (hE : MeasurableSet E) :
    P E = (∑' k : ℕ, P ({ω | τ ω = (k : WithTop ℕ)} ∩ E)) + P ({ω | τ ω = ⊤} ∩ E) := by
  have hunion : E = (⋃ k : ℕ, {ω | τ ω = (k : WithTop ℕ)} ∩ E) ∪ ({ω | τ ω = ⊤} ∩ E) := by
    ext ω; simp only [mem_union, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    cases τ ω using WithTop.recTopCoe <;> simp
  have hdisj1 : Pairwise fun i j : ℕ ↦
      Disjoint ({ω | τ ω = (i : WithTop ℕ)} ∩ E) ({ω | τ ω = (j : WithTop ℕ)} ∩ E) :=
    fun i j hij ↦ Set.disjoint_left.2 fun _ hi hj ↦ hij (WithTop.coe_inj.1 (hi.1.symm.trans hj.1))
  have hdisj2 : Disjoint (⋃ k : ℕ, {ω | τ ω = (k : WithTop ℕ)} ∩ E) ({ω | τ ω = ⊤} ∩ E) := by
    rw [Set.disjoint_left]; rintro ω h1 ⟨h2, _⟩
    rcases mem_iUnion.1 h1 with ⟨k, hk, _⟩; exact WithTop.top_ne_coe (h2.symm.trans hk)
  conv_lhs => rw [hunion]
  rw [measure_union hdisj2 ((hτ (measurableSet_singleton _)).inter hE),
    measure_iUnion hdisj1 fun k ↦ (hτ (measurableSet_singleton _)).inter hE]

private lemma measurable_one_add_toENNReal_comp {Ω : Type*} [MeasurableSpace Ω]
    {τ : Ω → WithTop ℕ} (hτ : Measurable τ) :
    Measurable (fun x : Ω ↦ (1 : ℝ≥0∞) + ENat.toENNReal (τ x)) :=
  Measurable.const_add ((measurable_of_countable (fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp hτ) 1

private lemma hitting_mem_of_eq_coe {𝒳 : Type*} {T : Set 𝒳} {v : ℕ → 𝒳} {r : ℕ}
    (hs : hittingAfter (fun n u ↦ u n) T 0 v = (r : WithTop ℕ)) : v r ∈ T := by
  have hne : hittingAfter (fun n (u : ℕ → 𝒳) ↦ u n) T 0 v ≠ ⊤ := hs ▸ WithTop.coe_ne_top
  have hm := hittingAfter_mem_set_of_ne_top hne
  rw [WithTop.untopA_eq_untop hne, (WithTop.untop_eq_iff _).2 hs] at hm
  exact hm

private lemma hitting_eq_coe_inter_iff_prefix {𝒳 : Type*} (T : Set 𝒳) (P : Prop)
    (k : ℕ) (v : ℕ → 𝒳) :
    (hittingAfter (fun n u ↦ u n) T 0 v = (k : WithTop ℕ) ∧ P) ↔
      ((∀ i < k, v i ∉ T) ∧ P ∧ v k ∈ T) := by
  refine ⟨fun ⟨hhit, hP⟩ ↦ ⟨fun i hik hiT ↦ ?_, hP, hitting_mem_of_eq_coe hhit⟩,
    fun ⟨hlt, hP, hk_mem⟩ ↦ ⟨le_antisymm ((hittingAfter_le_iff (u := fun n (u : ℕ → 𝒳) ↦ u n)
      (s := T) (n := 0) (i := k) (ω := v)).2 ⟨k, ⟨Nat.zero_le _, le_rfl⟩, hk_mem⟩) ?_, hP⟩⟩
  · have hle := (hittingAfter_le_iff (u := fun n (u : ℕ → 𝒳) ↦ u n) (s := T) (n := 0) (i := i)
      (ω := v)).2 ⟨i, ⟨Nat.zero_le _, le_rfl⟩, hiT⟩
    rw [hhit] at hle; exact not_le_of_gt (WithTop.coe_lt_coe.2 hik) hle
  · by_contra hnot
    cases hs : hittingAfter (fun n (u : ℕ → 𝒳) ↦ u n) T 0 v using WithTop.recTopCoe with
    | top => exact not_top_lt (hs ▸ lt_of_not_ge hnot)
    | coe r =>
      exact hlt r (WithTop.coe_lt_coe.1 (hs ▸ lt_of_not_ge hnot)) (hitting_mem_of_eq_coe hs)

private lemma hitting_eq_top_inter_iff_forall {𝒳 : Type*} (T : Set 𝒳) (P : Prop) (v : ℕ → 𝒳) :
    (hittingAfter (fun n u ↦ u n) T 0 v = ⊤ ∧ P) ↔ (P ∧ ∀ i : ℕ, v i ∉ T) := by
  refine ⟨fun ⟨htop, hP⟩ ↦ ⟨hP, fun i hiT ↦ ?_⟩, fun ⟨hP, hnoT⟩ ↦ ⟨?_, hP⟩⟩
  · have hle := (hittingAfter_le_iff (u := fun n (u : ℕ → 𝒳) ↦ u n) (s := T) (n := 0)
      (i := i) (ω := v)).2 ⟨i, ⟨Nat.zero_le _, le_rfl⟩, hiT⟩
    rw [htop] at hle; exact WithTop.top_ne_coe (le_antisymm hle le_top)
  · by_contra hne
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hne
    exact hnoT r (hitting_mem_of_eq_coe hr.symm)

private lemma firstCycleBlock_preimage_eq_env {𝒳 Ξ : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (Q : Kernel (𝒳 × Ξ) 𝒳) [IsMarkovKernel Q] (x₀ : 𝒳) {T : Set 𝒳} (hT : MeasurableSet T)
    (θ : Ξ) {C : Set (Ξ × ℝ≥0∞)} (hC : MeasurableSet C) :
    markovChainLaw ((envKernel Q θ x₀).prod (Measure.dirac θ)) (ssmcKernel μ Q x₀ hT)
        ((firstCycleBlock T) ⁻¹' C) =
      markovChainLaw (envKernel Q θ x₀) (envKernel Q θ)
        {v | (θ, 1 + ENat.toENNReal (hittingAfter (fun n u ↦ u n) T 0 v)) ∈ C} := by
  set P_s := markovChainLaw ((envKernel Q θ x₀).prod (Measure.dirac θ)) (ssmcKernel μ Q x₀ hT)
  set P_θ := markovChainLaw (envKernel Q θ x₀) (envKernel Q θ)
  have hmeas_fb : Measurable (firstCycleBlock (Ξ := Ξ) T) :=
    (measurable_firstCycleBlock_stopping hT).mono
      (isStoppingTime_hitTargetB hT).measurableSpace_le le_rfl
  have hhit_meas : Measurable (hittingAfter (fun n (u : ℕ → 𝒳) ↦ u n) T 0) :=
    (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0) hT).measurable'
  let f_v : (ℕ → 𝒳) → Ξ × ℝ≥0∞ :=
    fun v ↦ (θ, 1 + ENat.toENNReal (hittingAfter (fun n u ↦ u n) T 0 v))
  have hf_v : Measurable f_v :=
    measurable_const.prodMk (measurable_one_add_toENNReal_comp hhit_meas)
  let Ev : Set (ℕ → 𝒳) := f_v ⁻¹' C
  change P_s ((firstCycleBlock T) ⁻¹' C) = P_θ Ev
  rw [measure_withTop_partition P_s (measurable_hitTargetB hT) (hmeas_fb hC),
    measure_withTop_partition P_θ hhit_meas (hf_v hC)]
  congr 1
  · refine tsum_congr fun k ↦ ?_
    let Ck : Set Ξ := {η | (η, 1 + (k : ℝ≥0∞)) ∈ C}
    have hCk : MeasurableSet Ck := (measurable_id.prodMk measurable_const) hC
    let Dk : ℕ → Set (𝒳 × Ξ) := fun i ↦
      (if i = 0 then Prod.snd ⁻¹' Ck else Set.univ) ∩ (if i = k then Prod.fst ⁻¹' T else Set.univ)
    have hDk : ∀ i ≤ k, MeasurableSet (Dk i) := fun i _ ↦ MeasurableSet.inter
      (by split_ifs <;> [exact hCk.preimage measurable_snd; exact MeasurableSet.univ])
      (by split_ifs <;> [exact hT.preimage measurable_fst; exact MeasurableSet.univ])
    have hset_s : {Y | hitTargetB T Y = (k : WithTop ℕ)} ∩ (firstCycleBlock T) ⁻¹' C =
        {Y | (∀ i < k, (Y i).1 ∉ T) ∧ ∀ i ≤ k, Y i ∈ Dk i} := by
      ext Y; simp only [firstCycleBlock, mem_inter_iff, mem_ofPred_eq, mem_preimage, hitTargetB, Dk]
      have hcoe_k : ENat.toENNReal ((k : ℕ) : WithTop ℕ) = (k : ℝ≥0∞) := ENat.toENNReal_coe k
      have h_eq : (hittingAfter (fun n (w : ℕ → 𝒳 × Ξ) ↦ w n) (Prod.fst ⁻¹' T) 0 Y =
            (k : WithTop ℕ) ∧ ((Y 0).2, 1 + ENat.toENNReal
              (hittingAfter (fun n (w : ℕ → 𝒳 × Ξ) ↦ w n) (Prod.fst ⁻¹' T) 0 Y)) ∈ C) ↔
          (hittingAfter (fun n (w : ℕ → 𝒳 × Ξ) ↦ w n) (Prod.fst ⁻¹' T) 0 Y =
            (k : WithTop ℕ) ∧ (Y 0).2 ∈ Ck) :=
        ⟨fun ⟨h, hc⟩ ↦ ⟨h, by dsimp [Ck]; rwa [h, hcoe_k] at hc⟩,
          fun ⟨h, hc⟩ ↦ ⟨h, by rwa [h, hcoe_k]⟩⟩
      rw [h_eq, hitting_eq_coe_inter_iff_prefix (T := Prod.fst ⁻¹' T) (P := (Y 0).2 ∈ Ck) k Y]
      refine ⟨fun ⟨hlt, h0, hk⟩ ↦ ⟨hlt, fun i _ ↦ ⟨?_, ?_⟩⟩,
        fun ⟨hlt, hle⟩ ↦ ⟨hlt, by simpa using (hle 0 (Nat.zero_le k)).1,
          by simpa using (hle k le_rfl).2⟩⟩
      · split_ifs with hi0
        · subst hi0; exact h0
        · exact mem_univ _
      · split_ifs with hik
        · subst hik; exact hk
        · exact mem_univ _
    have hset_v : {v | hittingAfter (fun n u ↦ u n) T 0 v = (k : WithTop ℕ)} ∩ Ev =
        {v | (∀ i < k, v i ∉ T) ∧ ∀ i ≤ k, (v i, θ) ∈ Dk i} := by
      ext v; exact Set.ext_iff.1 hset_s (fun n ↦ (v n, θ))
    rw [hset_s, hset_v]; exact markovChainLaw_env_prefix_cylinder_eq μ Q x₀ hT θ k hDk
  · let Ctop : Set Ξ := {η | (η, (⊤ : ℝ≥0∞)) ∈ C}
    have hCtop : MeasurableSet Ctop := (measurable_id.prodMk measurable_const) hC
    let Dtop : ℕ → Set (𝒳 × Ξ) := fun i ↦
      (if i = 0 then Prod.snd ⁻¹' Ctop else Set.univ) ∩ {p : 𝒳 × Ξ | p.1 ∉ T}
    have hDtop : ∀ i : ℕ, MeasurableSet (Dtop i) := fun i ↦ MeasurableSet.inter
      (by split_ifs <;> [exact hCtop.preimage measurable_snd; exact MeasurableSet.univ])
      (hT.compl.preimage measurable_fst)
    let Es : ℕ → Set (ℕ → 𝒳 × Ξ) := fun k ↦
      {Y | (∀ i < k + 1, (Y i).1 ∉ T) ∧ ∀ i ≤ k, Y i ∈ Dtop i}
    let Eu : ℕ → Set (ℕ → 𝒳) := fun k ↦
      {v | (∀ i < k + 1, v i ∉ T) ∧ ∀ i ≤ k, (v i, θ) ∈ Dtop i}
    have htop_e : ENat.toENNReal (⊤ : WithTop ℕ) = ⊤ := ENat.toENNReal_top
    have hEs_inter : {Y | hitTargetB T Y = ⊤} ∩ (firstCycleBlock T) ⁻¹' C = ⋂ k : ℕ, Es k := by
      ext Y; simp only [firstCycleBlock, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_iInter,
        hitTargetB, Es, Dtop]
      have h_eq : (hittingAfter (fun n (w : ℕ → 𝒳 × Ξ) ↦ w n) (Prod.fst ⁻¹' T) 0 Y = ⊤ ∧
          ((Y 0).2, 1 + ENat.toENNReal
            (hittingAfter (fun n (w : ℕ → 𝒳 × Ξ) ↦ w n) (Prod.fst ⁻¹' T) 0 Y)) ∈ C) ↔
          (hittingAfter (fun n (w : ℕ → 𝒳 × Ξ) ↦ w n) (Prod.fst ⁻¹' T) 0 Y = ⊤ ∧
            (Y 0).2 ∈ Ctop) :=
        ⟨fun ⟨h, hc⟩ ↦ ⟨h, by dsimp [Ctop]; rwa [h, htop_e, add_top] at hc⟩,
          fun ⟨h, hc⟩ ↦ ⟨h, by rwa [h, htop_e, add_top]⟩⟩
      rw [h_eq, hitting_eq_top_inter_iff_forall (Prod.fst ⁻¹' T) ((Y 0).2 ∈ Ctop) Y]
      refine ⟨fun ⟨h0, hnoT⟩ k ↦ ⟨fun i _ ↦ hnoT i, fun i _ ↦ ⟨?_, hnoT i⟩⟩,
        fun hall ↦ ⟨by simpa using ((hall 0).2 0 le_rfl).1, fun i ↦ ((hall i).2 i le_rfl).2⟩⟩
      split_ifs with hi0
      · subst hi0; exact h0
      · exact mem_univ _
    have hEu_inter : {v | hittingAfter (fun n u ↦ u n) T 0 v = ⊤} ∩ Ev = ⋂ k : ℕ, Eu k := by
      ext v; simp only [Ev, f_v, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_iInter, Eu, Dtop]
      have h_eq : (hittingAfter (fun n (u : ℕ → 𝒳) ↦ u n) T 0 v = ⊤ ∧
          (θ, 1 + ENat.toENNReal (hittingAfter (fun n (u : ℕ → 𝒳) ↦ u n) T 0 v)) ∈ C) ↔
          (hittingAfter (fun n (u : ℕ → 𝒳) ↦ u n) T 0 v = ⊤ ∧ θ ∈ Ctop) :=
        ⟨fun ⟨h, hc⟩ ↦ ⟨h, by dsimp [Ctop]; rwa [h, htop_e, add_top] at hc⟩,
          fun ⟨h, hc⟩ ↦ ⟨h, by rwa [h, htop_e, add_top]⟩⟩
      rw [h_eq, hitting_eq_top_inter_iff_forall T (θ ∈ Ctop) v]
      refine ⟨fun ⟨h0, hnoT⟩ k ↦ ⟨fun i _ ↦ hnoT i, fun i _ ↦ ⟨?_, hnoT i⟩⟩,
        fun hall ↦ ⟨by simpa using ((hall 0).2 0 le_rfl).1, fun i ↦ ((hall i).2 i le_rfl).2⟩⟩
      split_ifs with hi0
      · subst hi0; exact h0
      · exact mem_univ _
    have hten_s := tendsto_measure_iInter_atTop (μ := P_s)
      (fun k ↦ (Filtration.piLE.le k _
        (measurableSet_prefix_cylinder hT k fun i _ ↦ hDtop i)).nullMeasurableSet)
      (fun _ _ hab _ hY ↦ ⟨fun i hi ↦ hY.1 i (by omega), fun i hi ↦ hY.2 i (le_trans hi hab)⟩)
      ⟨0, measure_ne_top P_s (Es 0)⟩
    have hten_u := tendsto_measure_iInter_atTop (μ := P_θ)
      (fun k ↦ (Filtration.piLE.le k _
        (measurableSet_prefix_cylinder_env hT θ k fun i _ ↦ hDtop i)).nullMeasurableSet)
      (fun _ _ hab _ hv ↦ ⟨fun i hi ↦ hv.1 i (by omega), fun i hi ↦ hv.2 i (le_trans hi hab)⟩)
      ⟨0, measure_ne_top P_θ (Eu 0)⟩
    have hEq_k : ∀ k : ℕ, P_s (Es k) = P_θ (Eu k) := fun k ↦ by
      let Dk : ℕ → Set (𝒳 × Ξ) := fun i ↦ if i ≤ k then Dtop i else Set.univ
      have hEs_eq : Es k = {Y | (∀ i < k + 1, (Y i).1 ∉ T) ∧ ∀ i ≤ k + 1, Y i ∈ Dk i} := by
        ext Y; simp only [Es, Dk, mem_ofPred_eq]
        refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun i _ ↦ by split_ifs with hi <;> [exact h2 i hi; trivial]⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h1, fun i hi ↦ by simpa [hi] using h2 i (by omega)⟩⟩
      have hEu_eq : Eu k = {v | (∀ i < k + 1, v i ∉ T) ∧ ∀ i ≤ k + 1, (v i, θ) ∈ Dk i} := by
        ext v; simp only [Eu, Dk, mem_ofPred_eq]
        refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun i _ ↦ by split_ifs with hi <;> [exact h2 i hi; trivial]⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h1, fun i hi ↦ by simpa [hi] using h2 i (by omega)⟩⟩
      rw [hEs_eq, hEu_eq]
      exact markovChainLaw_env_prefix_cylinder_eq μ Q x₀ hT θ (k + 1)
        fun i _ ↦ by dsimp [Dk]; split_ifs <;> [exact hDtop i; exact MeasurableSet.univ]
    rw [hEs_inter, hEu_inter]
    exact tendsto_nhds_unique (hten_s.congr hEq_k) hten_u

/-- Disintegration of the first renewal block pair `(Θ_1, τ_1)` under `ssmcLaw` (`Remark 1`,
`\label{rem:iid}`): for every measurable `f : Ξ × ℝ≥0∞ → ℝ≥0∞`, `𝔼[f(Θ_1, τ_1)]` integrates over
`θ ~ μ` the hitting-time law of `envKernel Q θ` started from `x₀`. -/
theorem lintegral_blockPair_zero {𝒳 Ξ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ξ]
    (μ : Measure Ξ) [IsProbabilityMeasure μ] (Q : Kernel (𝒳 × Ξ) 𝒳) [IsMarkovKernel Q]
    (x₀ : 𝒳) {T : Set 𝒳} (hT : MeasurableSet T) (hx₀ : x₀ ∉ T)
    {f : Ξ × ℝ≥0∞ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f (blockPair T 0 ω) ∂(ssmcLaw μ Q x₀ hT) =
      ∫⁻ θ, (∫⁻ w, f (θ, ENat.toENNReal (hittingAfter (fun n u ↦ u n) T 0 w))
        ∂markovChainLaw (Measure.dirac x₀) (envKernel Q θ)) ∂μ := by
  have h1 : ∀ ω : ℕ → 𝒳 × Ξ,
      blockPair T 0 ω = firstCycleBlock T ((shift (𝒳 × Ξ))^[1] ω) := fun ω ↦ by
    rw [blockPair_apply, cycleEnv_zero, interSwitchingTime_one, firstCycleBlock,
      shift_iterate_apply, zero_add, hittingAfter_fst_add T 1 0 ω]
    exact Prod.ext rfl (withTop_toENNReal_one_add _)
  have hmeas_fb : Measurable (firstCycleBlock (Ξ := Ξ) T) :=
    (measurable_firstCycleBlock_stopping hT).mono
      (isStoppingTime_hitTargetB hT).measurableSpace_le le_rfl
  simp_rw [h1]
  rw [← lintegral_map (μ := ssmcLaw μ Q x₀ hT) (f := fun Y ↦ f (firstCycleBlock T Y))
      (hf.comp hmeas_fb) (measurable_shift_iterate (α := 𝒳 × Ξ) 1),
    ssmcLaw_map_shift_one μ Q x₀ hT hx₀]
  have hhit_meas : Measurable (hittingAfter (fun n (u : ℕ → 𝒳) ↦ u n) T 0) :=
    (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0) hT).measurable'
  have hmarkov0 : ∀ θ : Ξ, ∀ {g : ℝ≥0∞ → ℝ≥0∞}, Measurable g →
      ∫⁻ w, g (ENat.toENNReal (hittingAfter (fun n u ↦ u n) T 0 w))
        ∂markovChainLaw (Measure.dirac x₀) (envKernel Q θ) =
      ∫⁻ v, g (1 + ENat.toENNReal (hittingAfter (fun n u ↦ u n) T 0 v))
        ∂markovChainLaw (envKernel Q θ x₀) (envKernel Q θ) := by
    intro θ g hg
    have hit_shift : ∀ w : ℕ → 𝒳, w 0 ∉ T →
        ENat.toENNReal (hittingAfter (fun n u ↦ u n) T 0 w) =
          1 + ENat.toENNReal (hittingAfter (fun n u ↦ u n) T 0 ((shift 𝒳)^[1] w)) := by
      intro w hw0
      have hgt0 : hittingAfter (fun n u ↦ u n) T 0 w = hittingAfter (fun n u ↦ u n) T 1 w := by
        refine le_antisymm (hittingAfter_mono (fun n (u : ℕ → 𝒳) ↦ u n) T (Nat.zero_le 1) w) ?_
        cases ht : hittingAfter (fun n u ↦ u n) T 0 w using WithTop.recTopCoe with
        | top => exact le_top
        | coe r =>
          obtain ⟨j, ⟨_, hjr⟩, hjT⟩ := (hittingAfter_le_iff
            (u := fun n (u : ℕ → 𝒳) ↦ u n) (s := T) (n := 0) (i := r) (ω := w)).1 ht.le
          have hj1 : 1 ≤ j := by
            by_contra hj0; have : j = 0 := by omega
            subst this; exact hw0 hjT
          exact (hittingAfter_le_iff (u := fun n (u : ℕ → 𝒳) ↦ u n) (s := T) (n := 1) (i := r)
            (ω := w)).2 ⟨j, ⟨hj1, hjr⟩, hjT⟩
      have hadd1 := hittingAfter_fst_add (Ξ := Unit) T 1 0 (fun n ↦ (w n, ()))
      have heq_u : ∀ (a : ℕ) (u : ℕ → 𝒳),
          hittingAfter (fun n (p : ℕ → 𝒳 × Unit) ↦ (p n).1) T a (fun n ↦ (u n, ())) =
            hittingAfter (fun n u ↦ u n) T a u := fun _ _ ↦ rfl
      have hsh : (shift (𝒳 × Unit))^[1] (fun n ↦ (w n, ())) =
          fun n ↦ ((shift 𝒳)^[1] w n, ()) := rfl
      rw [hsh, heq_u, heq_u] at hadd1
      have hadd1' : hittingAfter (fun n u ↦ u n) T 1 w =
          (1 : WithTop ℕ) + hittingAfter (fun n u ↦ u n) T 0 ((shift 𝒳)^[1] w) := by
        simpa using hadd1
      rw [hgt0, hadd1', withTop_toENNReal_one_add]
    have hae0 : ∀ᵐ w ∂markovChainLaw (Measure.dirac x₀) (envKernel Q θ), w 0 ∉ T := by
      have hae_d : ∀ᵐ x : 𝒳 ∂(Measure.dirac x₀), x ∉ T := by rw [ae_dirac_iff hT.compl]; exact hx₀
      rw [← markovChainLaw_map_eval_zero (Measure.dirac x₀) (envKernel Q θ)] at hae_d
      exact (ae_map_iff (measurable_pi_apply 0).aemeasurable hT.compl).1 hae_d
    have hg_comp : Measurable fun v : ℕ → 𝒳 ↦
        g (1 + ENat.toENNReal (hittingAfter (fun n u ↦ u n) T 0 v)) :=
      hg.comp (measurable_one_add_toENNReal_comp hhit_meas)
    have hmap_w := lintegral_map (μ := markovChainLaw (Measure.dirac x₀) (envKernel Q θ))
      hg_comp (measurable_shift_iterate (α := 𝒳) 1)
    rw [lintegral_congr_ae (hae0.mono fun w hw ↦ by rw [hit_shift w hw]),
      ← hmap_w, Measure.markovChainLaw_map_shift_iterate, pow_one,
      Measure.dirac_bind (Kernel.measurable _)]
  have hrhs : ∫⁻ θ, (∫⁻ w, f (θ, ENat.toENNReal (hittingAfter (fun n u ↦ u n) T 0 w))
        ∂markovChainLaw (Measure.dirac x₀) (envKernel Q θ)) ∂μ =
      ∫⁻ θ, (∫⁻ v, f (θ, 1 + ENat.toENNReal (hittingAfter (fun n u ↦ u n) T 0 v))
        ∂markovChainLaw (envKernel Q θ x₀) (envKernel Q θ)) ∂μ :=
    lintegral_congr fun θ ↦ hmarkov0 θ (g := fun t ↦ f (θ, t))
      (hf.comp (measurable_const.prodMk measurable_id))
  rw [hrhs]
  set P₁ := markovChainLaw (ssmcRestartMeasure μ Q x₀) (ssmcKernel μ Q x₀ hT)
  have hpi_fst : Measurable (fun Y : ℕ → 𝒳 × Ξ ↦ fun n ↦ (Y n).1) :=
    Measurable.of_eval fun n ↦ measurable_fst.comp (measurable_pi_apply n)
  let κR : Kernel Ξ (ℕ → 𝒳 × Ξ) :=
    (Q ×ₖ Kernel.deterministic Prod.snd measurable_snd).markovChainKernel.comp
      (Q.comap (fun θ ↦ (x₀, θ)) (measurable_const.prodMk measurable_id) ×ₖ Kernel.id)
  have hκR_apply : ∀ θ, κR θ = markovChainLaw ((envKernel Q θ x₀).prod (Measure.dirac θ))
      (Q ×ₖ Kernel.deterministic Prod.snd measurable_snd) := fun θ ↦ by
    rw [Kernel.comp_apply, Measure.markovChainLaw_eq_comp]
    congr 1; simp [Kernel.prod_apply, Kernel.id_apply, envKernel_apply]
  let fb_R : (ℕ → 𝒳 × Ξ) → Ξ × ℝ≥0∞ :=
    fun Y ↦ ((Y 0).2, 1 + ENat.toENNReal (hitTargetB T Y))
  have hfb_R : Measurable fb_R :=
    (measurable_snd.comp (measurable_pi_apply 0)).prodMk
      (measurable_one_add_toENNReal_comp (measurable_hitTargetB hT))
  have hl_snd_const : ∀ (θ : Ξ) (g : (ℕ → 𝒳 × Ξ) → ℝ≥0∞), Measurable g →
      (∀ Y : ℕ → 𝒳 × Ξ, (Y 0).2 = θ → g Y = g (fun n ↦ ((Y n).1, θ))) →
      ∫⁻ Y, g Y ∂markovChainLaw ((envKernel Q θ x₀).prod (Measure.dirac θ))
          (Q ×ₖ Kernel.deterministic Prod.snd measurable_snd) =
        ∫⁻ Y, g (fun n ↦ ((Y n).1, θ))
          ∂markovChainLaw ((envKernel Q θ x₀).prod (Measure.dirac θ))
            (Q ×ₖ Kernel.deterministic Prod.snd measurable_snd) := by
    intro θ g hg hge
    let Q_θ := (Q ×ₖ Kernel.deterministic Prod.snd measurable_snd)
    have hpi_mk : Measurable (fun v : ℕ → 𝒳 ↦ fun n ↦ (v n, θ)) :=
      Measurable.of_eval fun n ↦ (measurable_pi_apply n).prodMk measurable_const
    have hmk_meas : Measurable (fun x : 𝒳 ↦ (x, θ)) := measurable_id.prodMk measurable_const
    have hmap_mk : (markovChainLaw (envKernel Q θ x₀) (envKernel Q θ)).map
          (fun v n ↦ (v n, θ)) =
        markovChainLaw ((envKernel Q θ x₀).prod (Measure.dirac θ)) Q_θ := by
      rw [Measure.markovChainLaw_map_comp (envKernel Q θ x₀) (envKernel Q θ) Q_θ hmk_meas]
      · congr 1; ext E hE; rw [Measure.map_apply hmk_meas hE, prod_dirac_apply_eq_map _ θ hE]
      · intro x; ext E hE
        rw [Measure.map_apply hmk_meas hE, Kernel.prod_apply, Kernel.deterministic_apply,
          envKernel_apply, prod_dirac_apply_eq_map _ θ hE]
    have hL := lintegral_map (μ := markovChainLaw (envKernel Q θ x₀) (envKernel Q θ)) hg hpi_mk
    have hR := lintegral_map (μ := markovChainLaw (envKernel Q θ x₀) (envKernel Q θ))
      (hg.comp (hpi_mk.comp hpi_fst)) hpi_mk
    rw [← hmap_mk, hL]
    exact (hR.trans (lintegral_congr fun v ↦ (hge (fun n ↦ (v n, θ)) rfl).symm)).symm
  have hmap_law : P₁.map (firstCycleBlock T) = (μ.bind κR).map fb_R := by
    ext C hC
    rw [Measure.map_apply hmeas_fb hC,
      markovChainLaw_restart_apply_eq_lintegral μ Q x₀ hT (hmeas_fb hC),
      Measure.map_apply hfb_R hC, Measure.bind_apply (hfb_R hC) (Kernel.aemeasurable κR)]
    refine lintegral_congr fun θ ↦ ?_
    rw [firstCycleBlock_preimage_eq_env μ Q x₀ hT θ hC, hκR_apply θ]
    let E_v : Set (ℕ → 𝒳) :=
      {v | (θ, 1 + ENat.toENNReal (hittingAfter (fun n u ↦ u n) T 0 v)) ∈ C}
    have hEv : MeasurableSet E_v :=
      (measurable_const.prodMk (measurable_one_add_toENNReal_comp hhit_meas)) hC
    have hfst_pre := Measure.map_apply
      (μ := markovChainLaw ((envKernel Q θ x₀).prod (Measure.dirac θ))
        (Q ×ₖ Kernel.deterministic Prod.snd measurable_snd)) hpi_fst hEv
    rw [markovChainLaw_coupledEnv_map_fst] at hfst_pre
    change (markovChainLaw (envKernel Q θ x₀) (envKernel Q θ)) E_v = _
    rw [hfst_pre, ← lintegral_indicator_one (hpi_fst hEv), ← lintegral_indicator_one (hfb_R hC)]
    have hex_eq : (∫⁻ Y, Set.indicator ((fun Y n ↦ (Y n).1) ⁻¹' E_v) 1 Y
          ∂markovChainLaw ((envKernel Q θ x₀).prod (Measure.dirac θ))
            (Q ×ₖ Kernel.deterministic Prod.snd measurable_snd)) =
        ∫⁻ Y, ((fb_R ⁻¹' C).indicator 1) (fun n ↦ ((Y n).1, θ))
          ∂markovChainLaw ((envKernel Q θ x₀).prod (Measure.dirac θ))
            (Q ×ₖ Kernel.deterministic Prod.snd measurable_snd) :=
      lintegral_congr fun _ ↦ rfl
    rw [hex_eq]
    exact (hl_snd_const θ ((fb_R ⁻¹' C).indicator 1) (measurable_const.indicator (hfb_R hC))
      fun Y hY0 ↦ by
        have hfb_eq : fb_R Y = fb_R (fun n ↦ ((Y n).1, θ)) := Prod.ext hY0 rfl
        exact congrArg (C.indicator fun _ : Ξ × ℝ≥0∞ ↦ (1 : ℝ≥0∞)) hfb_eq).symm
  rw [← lintegral_map hf hmeas_fb, hmap_law, lintegral_map hf hfb_R]
  change ∫⁻ Y : ℕ → 𝒳 × Ξ, (f ∘ fb_R) Y ∂(μ.bind κR) = _
  rw [Measure.lintegral_bind (Kernel.aemeasurable κR) (hf.comp hfb_R).aemeasurable]
  refine lintegral_congr fun θ ↦ ?_
  rw [hκR_apply θ]
  have hcon := hl_snd_const θ (fun Y ↦ f (fb_R Y)) (hf.comp hfb_R) fun Y hY0 ↦ by
    simp only [fb_R, hY0]; rfl
  dsimp only [Function.comp_def, fb_R] at hcon ⊢
  rw [hcon]
  have hg_v : Measurable fun v : ℕ → 𝒳 ↦
      f (θ, 1 + ENat.toENNReal (hittingAfter (fun n u ↦ u n) T 0 v)) :=
    hf.comp (measurable_const.prodMk (measurable_one_add_toENNReal_comp hhit_meas))
  exact (lintegral_map hg_v hpi_fst).symm.trans (by rw [markovChainLaw_coupledEnv_map_fst])

/-- Under `ssmcLaw`, the expected first inter-switching duration equals `∫ θ, m(θ) dμ` in `ℝ≥0∞`
(`\label{def:normalization_contant}`). -/
theorem lintegral_interSwitchingTime_one {𝒳 Ξ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ξ]
    (μ : Measure Ξ) [IsProbabilityMeasure μ] (Q : Kernel (𝒳 × Ξ) 𝒳) [IsMarkovKernel Q]
    (x₀ : 𝒳) {T : Set 𝒳} (hT : MeasurableSet T) (hx₀ : x₀ ∉ T) :
    ∫⁻ ω, interSwitchingTime T 1 ω ∂(ssmcLaw μ Q x₀ hT) =
      ∫⁻ θ, (envKernel Q θ).meanSetHittingTime T x₀ ∂μ := by
  have heq : (fun ω : ℕ → 𝒳 × Ξ ↦ interSwitchingTime T 1 ω) =
      fun ω ↦ (blockPair T 0 ω).2 := rfl
  rw [heq, lintegral_blockPair_zero μ Q x₀ hT hx₀ measurable_snd]
  exact lintegral_congr fun θ ↦ ((envKernel Q θ).meanSetHittingTime_def T x₀).symm

end RenewalBlocks

end Papers.arxiv_2010_13279
