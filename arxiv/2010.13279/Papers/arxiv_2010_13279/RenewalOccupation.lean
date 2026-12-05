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

public import Papers.arxiv_2010_13279.RenewalBlocks

import Mathlib.Probability.StrongLaw
import TauCeti.Probability.MarkovChain.StrongMarkov.Basic

/-!
# I.i.d. Renewal Blocks and Metastability Criteria for SSMCs

This module formalizes almost-sure block constancy, strict monotonicity of switching times, and
mutual independence and identical distribution of renewal block pairs (`Remark 1`,
`\label{rem:iid}`) from Section 2.1, together with the FMNS non-reversible metastability criteria
(`\label{thm:fernandezetal}`) from Section 2.2.2 of Gallo, Iacobelli, Ost, and Takahashi,
*Self-Switching Markov Chains: emerging dominance phenomena* (`arXiv:2010.13279`, SPA 2022) under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2010_13279.ae_switchingTime_lt_succ_and_ne_top`,
  `Papers.arxiv_2010_13279.ae_snd_mem_iff_cycleEnv_mem_of_mem_Icc`,
  `Papers.arxiv_2010_13279.ae_snd_eq_cycleEnv_of_mem_Icc`,
  `Papers.arxiv_2010_13279.iIndepFun_blockPair_ssmcLaw`,
  `Papers.arxiv_2010_13279.identDistrib_blockPair_ssmcLaw`: almost-sure block structure and
  i.i.d. property of `(Θ_{k+1}, τ_{k+1})` (`Remark 1`).
* `Papers.arxiv_2010_13279.isMetastableState_of_return_or_hit_tail`,
  `Papers.arxiv_2010_13279.isMetastableState_of_sup_meanSetHittingTime_div_tendsto_zero`,
  `Papers.arxiv_2010_13279.not_isMetastableState_and_hasCutoffState`: FMNS non-reversible
  metastability criteria and mutual exclusivity with cut-off (`Section 2.2.2`).

## Source correspondence

* Section 2.1 (`\label{rem:iid}`) in `SSCM_Revised_version.tex` (`arXiv:2010.13279`).
* Section 2.2.2 (`\label{thm:fernandezetal}`) in `SSCM_Revised_version.tex`.

## Formalization notes

See `OccupationLLN.lean` and `Papers/arxiv-2010.13279/README.md` (`## Formalization Notes`) for the
1-step reset timing discrepancy between `ssmcDelayedKernel` and `ssmcKernel` on `Fin 3 × Bool`.
-/

public section

namespace Papers.arxiv_2010_13279

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### Section 2.1: Almost-Sure Block Structure & I.I.D. Renewal Blocks (Remark 1) -/

section RenewalOccupation

private lemma ae_hitTargetB_restart_ne_top_of_ae_env {𝒳 Ξ : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (Q : Kernel (𝒳 × Ξ) 𝒳) [IsMarkovKernel Q] (x₀ : 𝒳) {T : Set 𝒳} (hT : MeasurableSet T)
    (hx₀ : x₀ ∉ T)
    (hfin : ∀ᵐ θ ∂μ, ∀ᵐ w ∂markovChainLaw (Measure.dirac x₀) (envKernel Q θ),
      hittingAfter (fun n u ↦ u n) T 0 w ≠ ⊤) :
    ∀ᵐ Y ∂markovChainLaw (ssmcRestartMeasure μ Q x₀) (ssmcKernel μ Q x₀ hT),
      hitTargetB T Y ≠ ⊤ := by
  set P₁ := markovChainLaw (ssmcRestartMeasure μ Q x₀) (ssmcKernel μ Q x₀ hT)
  let indTop : ℝ≥0∞ → ℝ≥0∞ := ({⊤} : Set ℝ≥0∞).indicator 1
  have hindTop_meas : Measurable indTop := measurable_const.indicator (measurableSet_singleton ⊤)
  have hzero : ∫⁻ ω, indTop (interSwitchingTime T 1 ω) ∂(ssmcLaw μ Q x₀ hT) = 0 := by
    have hbp_snd : ∀ ω : ℕ → 𝒳 × Ξ,
        indTop (interSwitchingTime T 1 ω) = (indTop ∘ Prod.snd) (blockPair T 0 ω) :=
      fun ω ↦ by simp [blockPair_apply]
    simp_rw [hbp_snd]
    rw [lintegral_blockPair_zero μ Q x₀ hT hx₀ (hindTop_meas.comp measurable_snd)]
    have hae_θ : (fun θ : Ξ ↦ ∫⁻ w,
          indTop (ENat.toENNReal (hittingAfter (fun n u ↦ u n) T 0 w))
          ∂markovChainLaw (Measure.dirac x₀) (envKernel Q θ)) =ᵐ[μ] 0 := by
      filter_upwards [hfin] with θ hθ
      have hae_w : (fun w : ℕ → 𝒳 ↦
          indTop (ENat.toENNReal (hittingAfter (fun n u ↦ u n) T 0 w))) =ᵐ[
            markovChainLaw (Measure.dirac x₀) (envKernel Q θ)] 0 := by
        filter_upwards [hθ] with w hw
        obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hw
        dsimp only [indTop]
        rw [← hr]
        exact Set.indicator_of_notMem (by
          rw [Set.mem_singleton_iff]
          exact ENNReal.natCast_ne_top r) (1 : ℝ≥0∞ → ℝ≥0∞)
      simp [lintegral_congr_ae hae_w]
    exact (lintegral_congr_ae hae_θ).trans lintegral_zero
  have hind_set_eq : (fun Y : ℕ → 𝒳 × Ξ ↦ indTop (1 + ENat.toENNReal (hitTargetB T Y))) =
      (hitTargetB T ⁻¹' {⊤}).indicator 1 := by
    ext Y; dsimp only [indTop]
    cases hY : hitTargetB T Y using WithTop.recTopCoe with
    | top =>
      refine (Set.indicator_of_mem ?_ (1 : ℝ≥0∞ → ℝ≥0∞)).trans
        (Set.indicator_of_mem ?_ (1 : (ℕ → 𝒳 × Ξ) → ℝ≥0∞)).symm
      · change 1 + ENat.toENNReal (⊤ : ℕ∞) ∈ ({⊤} : Set ℝ≥0∞)
        rw [ENat.toENNReal_top, add_top]
        exact Set.mem_singleton _
      · rw [Set.mem_preimage, Set.mem_singleton_iff, hY]
    | coe r =>
      have hne : (1 : ℝ≥0∞) + (r : ℝ≥0∞) ≠ ⊤ :=
        ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.natCast_ne_top r⟩
      refine (Set.indicator_of_notMem ?_ (1 : ℝ≥0∞ → ℝ≥0∞)).trans
        (Set.indicator_of_notMem ?_ (1 : (ℕ → 𝒳 × Ξ) → ℝ≥0∞)).symm
      · change 1 + ENat.toENNReal (r : ℕ∞) ∉ ({⊤} : Set ℝ≥0∞)
        rw [ENat.toENNReal_coe, Set.mem_singleton_iff]
        exact hne
      · rw [Set.mem_preimage, Set.mem_singleton_iff, hY]
        exact WithTop.coe_ne_top
  have hmap_zero : P₁ (hitTargetB T ⁻¹' {⊤}) = 0 := by
    rw [← lintegral_indicator_one ((measurable_hitTargetB hT) (measurableSet_singleton ⊤)),
      ← hind_set_eq]
    let g_top : (ℕ → 𝒳 × Ξ) → ℝ≥0∞ :=
      fun Y ↦ indTop (1 + ENat.toENNReal (hitTargetB T Y))
    have hg_top : Measurable g_top :=
      hindTop_meas.comp (Measurable.const_add
        ((measurable_of_countable (fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp
          (measurable_hitTargetB hT)) 1)
    change ∫⁻ Y, g_top Y ∂markovChainLaw (ssmcRestartMeasure μ Q x₀) (ssmcKernel μ Q x₀ hT) = 0
    rw [← ssmcLaw_map_shift_one μ Q x₀ hT hx₀,
      lintegral_map hg_top (measurable_shift_iterate (α := 𝒳 × Ξ) 1)]
    have h1 : ∀ ω : ℕ → 𝒳 × Ξ,
        interSwitchingTime T 1 ω = 1 + ENat.toENNReal (hitTargetB T ((shift (𝒳 × Ξ))^[1] ω)) :=
      fun ω ↦ by
        rw [interSwitchingTime_one, hittingAfter_fst_add T 1 0 ω, ← hitTargetB_apply]
        exact withTop_toENNReal_one_add _
    simpa [g_top, h1] using hzero
  rw [ae_iff]; convert hmap_zero using 2; ext Y; simp

private lemma switchingTime_one_eq_succ_iff_hitTargetB {𝒳 Ξ : Type*} (T : Set 𝒳) (m : ℕ)
    (ω : ℕ → 𝒳 × Ξ) :
    switchingTime T 1 ω = ((m + 1 : ℕ) : WithTop ℕ) ↔
      hitTargetB T ((shift (𝒳 × Ξ))^[1] ω) = (m : WithTop ℕ) := by
  rw [switchingTime_one, hittingAfter_fst_add T 1 0 ω, ← hitTargetB_apply]
  cases ht : hitTargetB T ((shift (𝒳 × Ξ))^[1] ω) using WithTop.recTopCoe with
  | top =>
    rw [add_top]
    exact iff_of_false WithTop.top_ne_coe WithTop.top_ne_coe
  | coe r =>
    change ((1 + r : ℕ) : WithTop ℕ) = ((m + 1 : ℕ) : WithTop ℕ) ↔
      (r : WithTop ℕ) = (m : WithTop ℕ)
    norm_cast
    omega

private lemma nextCycleStart_shift_one_of_hitTargetB {𝒳 Ξ : Type*} (T : Set 𝒳) {m : ℕ}
    {ω : ℕ → 𝒳 × Ξ} (hm : hitTargetB T ((shift (𝒳 × Ξ))^[1] ω) = (m : WithTop ℕ)) :
    nextCycleStart T ((shift (𝒳 × Ξ))^[1] ω) =
      (shift (𝒳 × Ξ))^[1] ((shift (𝒳 × Ξ))^[m + 1] ω) := by
  funext n
  simp only [nextCycleStart_apply, stoppedValue, hm, shift_iterate_apply]
  exact congrArg ω (by
    have h : (m : WithTop ℕ).untopA = m := rfl
    omega)

private lemma iterCycleBlock_shift_one_eq_blockPair_of_switchingTime_ne_top {𝒳 Ξ : Type*}
    (T : Set 𝒳) (k : ℕ) {ω : ℕ → 𝒳 × Ξ}
    (hfin : ∀ j ≤ k + 1, switchingTime T j ω ≠ ⊤) :
    iterCycleBlock T k ((shift (𝒳 × Ξ))^[1] ω) = blockPair T k ω := by
  induction k generalizing ω with
  | zero =>
    rw [iterCycleBlock_zero, blockPair_apply, cycleEnv_zero, interSwitchingTime_one,
      firstCycleBlock_apply, shift_iterate_apply, zero_add, hittingAfter_fst_add T 1 0 ω,
      ← hitTargetB_apply]
    exact Prod.ext rfl (withTop_toENNReal_one_add _).symm
  | succ k ih =>
    obtain ⟨s1, hs1⟩ := WithTop.ne_top_iff_exists.1 (hfin 1 (by omega))
    have hs1_ge1 : 1 ≤ s1 := by
      have hle : hittingAfter (fun n (v : ℕ → 𝒳 × Ξ) ↦ (v n).1) T 1 ω = (s1 : WithTop ℕ) := by
        simpa [switchingTime_one] using hs1.symm
      obtain ⟨j, ⟨hj1, _⟩, _⟩ := (hittingAfter_le_iff
        (u := fun n (v : ℕ → 𝒳 × Ξ) ↦ (v n).1) (s := T) (n := 1) (i := s1) (ω := ω)).1 hle.le
      omega
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, s1 = m + 1 := ⟨s1 - 1, by omega⟩
    have h1_eq : switchingTime T 1 ω = ((m + 1 : ℕ) : WithTop ℕ) := hs1.symm
    have hnext := nextCycleStart_shift_one_of_hitTargetB T
      ((switchingTime_one_eq_succ_iff_hitTargetB T m ω).1 h1_eq)
    have hfin_shift : ∀ j ≤ k + 1, switchingTime T j ((shift (𝒳 × Ξ))^[m + 1] ω) ≠ ⊤ := by
      intro j hj
      have hj1 := hfin (j + 1) (by omega)
      rw [switchingTime_succ_of_switchingTime_one_eq T h1_eq j] at hj1
      intro htop; rw [htop, add_top] at hj1; exact hj1 rfl
    rw [iterCycleBlock_succ, hnext, ih hfin_shift, blockPair_apply, blockPair_apply,
      cycleEnv_succ_of_one T h1_eq (hfin_shift k (by omega)),
      interSwitchingTime_succ_succ_of_one T h1_eq k]

private lemma switchingTime_succ_ne_top_of_iter_hitTargetB {𝒳 Ξ : Type*} (T : Set 𝒳) (k : ℕ) :
    ∀ {ω : ℕ → 𝒳 × Ξ},
      (∀ j ≤ k, hitTargetB T ((nextCycleStart T)^[j] ((shift (𝒳 × Ξ))^[1] ω)) ≠ ⊤) →
        switchingTime T k ω < switchingTime T (k + 1) ω ∧ switchingTime T (k + 1) ω ≠ ⊤ := by
  induction k with
  | zero =>
    intro ω h0
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 (h0 0 le_rfl)
    simp only [Function.iterate_zero, id_eq] at hm
    rw [switchingTime_zero, (switchingTime_one_eq_succ_iff_hitTargetB T m ω).2 hm.symm]
    exact ⟨WithTop.coe_lt_coe.2 (Nat.succ_pos m), WithTop.coe_ne_top⟩
  | succ k ih =>
    intro ω hall
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 (hall 0 (Nat.zero_le _))
    simp only [Function.iterate_zero, id_eq] at hm
    have h1 := (switchingTime_one_eq_succ_iff_hitTargetB T m ω).2 hm.symm
    have hnext := nextCycleStart_shift_one_of_hitTargetB T hm.symm
    have hall_shift : ∀ j ≤ k,
        hitTargetB T ((nextCycleStart T)^[j]
          ((shift (𝒳 × Ξ))^[1] ((shift (𝒳 × Ξ))^[m + 1] ω))) ≠ ⊤ := fun j hj ↦ by
      have hj1 := hall (j + 1) (by omega)
      rwa [Function.iterate_succ_apply, hnext] at hj1
    obtain ⟨hlt, hne⟩ := ih hall_shift
    obtain ⟨r2, hr2⟩ := WithTop.ne_top_iff_exists.1 hne
    obtain ⟨r1, hr1⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hlt)
    have hr12 : r1 < r2 := WithTop.coe_lt_coe.1 (by rwa [← hr1, ← hr2] at hlt)
    have hs_k : switchingTime T (k + 1) ω = ((m + 1 + r1 : ℕ) : WithTop ℕ) := by
      rw [switchingTime_succ_of_switchingTime_one_eq T h1 k, ← hr1]; exact_mod_cast rfl
    have hs_k1 : switchingTime T (k + 2) ω = ((m + 1 + r2 : ℕ) : WithTop ℕ) := by
      rw [switchingTime_succ_of_switchingTime_one_eq T h1 (k + 1), ← hr2]; exact_mod_cast rfl
    rw [hs_k, hs_k1]
    exact ⟨WithTop.coe_lt_coe.2 (Nat.add_lt_add_left hr12 (m + 1)), WithTop.coe_ne_top⟩

/-- Almost-sure strict monotonicity and finiteness `S_k < S_{k+1} < ⊤` of all switching times under
`ssmcLaw` whenever `envKernel Q θ` hits `T` almost surely from `x₀` for `μ`-a.e. `θ`. -/
theorem ae_switchingTime_lt_succ_and_ne_top {𝒳 Ξ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ξ]
    (μ : Measure Ξ) [IsProbabilityMeasure μ] (Q : Kernel (𝒳 × Ξ) 𝒳) [IsMarkovKernel Q]
    (x₀ : 𝒳) {T : Set 𝒳} (hT : MeasurableSet T) (hx₀ : x₀ ∉ T)
    (hfin : ∀ᵐ θ ∂μ, ∀ᵐ w ∂markovChainLaw (Measure.dirac x₀) (envKernel Q θ),
      hittingAfter (fun n u ↦ u n) T 0 w ≠ ⊤) :
    ∀ᵐ ω ∂(ssmcLaw μ Q x₀ hT), ∀ k : ℕ,
      switchingTime T k ω < switchingTime T (k + 1) ω ∧ switchingTime T (k + 1) ω ≠ ⊤ := by
  set P₁ := markovChainLaw (ssmcRestartMeasure μ Q x₀) (ssmcKernel μ Q x₀ hT)
  have hB : ∀ᵐ Y ∂P₁, hitTargetB T Y ≠ ⊤ :=
    ae_hitTargetB_restart_ne_top_of_ae_env μ Q x₀ hT hx₀ hfin
  have hmap_next : P₁.map (nextCycleStart T) = P₁ := by
    simpa [Measure.restrict_univ, measure_univ, one_smul] using
      markovChainLaw_restart_restrict_map_nextCycleStart μ Q x₀ hT hB
        (A := Set.univ) MeasurableSet.univ
  have hmap_iter : ∀ j : ℕ, P₁.map (nextCycleStart T)^[j] = P₁ := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ', ← Measure.map_map (measurable_nextCycleStart hT)
        ((measurable_nextCycleStart hT).iterate j), ih, hmap_next]
  have hae_P₁ : ∀ j : ℕ, ∀ᵐ Y ∂P₁, hitTargetB T ((nextCycleStart T)^[j] Y) ≠ ⊤ := fun j ↦ by
    have hB' : ∀ᵐ Z ∂(P₁.map (nextCycleStart T)^[j]), Z ∈ {Z | hitTargetB T Z ≠ ⊤} := by
      rw [hmap_iter j]; exact hB
    exact (ae_map_iff ((measurable_nextCycleStart hT).iterate j).aemeasurable
      ((measurable_hitTargetB hT) (measurableSet_singleton ⊤)).compl).1 hB'
  have hm_all : MeasurableSet {Y : ℕ → 𝒳 × Ξ |
      ∀ j : ℕ, hitTargetB T ((nextCycleStart T)^[j] Y) ≠ ⊤} := by
    rw [show {Y : ℕ → 𝒳 × Ξ | ∀ j : ℕ, hitTargetB T ((nextCycleStart T)^[j] Y) ≠ ⊤} =
        ⋂ j : ℕ, ((hitTargetB T) ∘ (nextCycleStart T)^[j]) ⁻¹' ({⊤}ᶜ) by ext Y; simp]
    exact MeasurableSet.iInter fun j ↦ (((measurable_hitTargetB hT).comp
      ((measurable_nextCycleStart hT).iterate j)) (measurableSet_singleton ⊤).compl)
  have hae_ω : ∀ᵐ ω ∂(ssmcLaw μ Q x₀ hT),
      ∀ j : ℕ, hitTargetB T ((nextCycleStart T)^[j] ((shift (𝒳 × Ξ))^[1] ω)) ≠ ⊤ := by
    have hall : ∀ᵐ Y ∂((ssmcLaw μ Q x₀ hT).map (shift (𝒳 × Ξ))^[1]),
        Y ∈ {Y | ∀ j : ℕ, hitTargetB T ((nextCycleStart T)^[j] Y) ≠ ⊤} := by
      rw [ssmcLaw_map_shift_one μ Q x₀ hT hx₀]; exact ae_all_iff.2 hae_P₁
    exact (ae_map_iff (measurable_shift_iterate (α := 𝒳 × Ξ) 1).aemeasurable hm_all).1 hall
  filter_upwards [hae_ω] with ω hω k
  exact switchingTime_succ_ne_top_of_iter_hitTargetB T k fun j _ ↦ hω j

private lemma ae_step_snd_rel_of_notMem {𝒳 Ξ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ξ]
    (μ : Measure Ξ) [IsProbabilityMeasure μ] (Q : Kernel (𝒳 × Ξ) 𝒳) [IsMarkovKernel Q]
    (x₀ : 𝒳) {T : Set 𝒳} (hT : MeasurableSet T)
    {R : Set (Ξ × Ξ)} (hR : MeasurableSet R) (hrefl : ∀ θ : Ξ, (θ, θ) ∉ R) (n : ℕ) :
    ∀ᵐ ω ∂(ssmcLaw μ Q x₀ hT), (ω n).1 ∉ T → ((ω n).2, (ω (n + 1)).2) ∉ R := by
  let S_bad : Set ((𝒳 × Ξ) × (𝒳 × Ξ)) := {q | q.1.1 ∉ T ∧ (q.1.2, q.2.2) ∈ R}
  have hS_bad : MeasurableSet S_bad :=
    (hT.compl.preimage (measurable_fst.comp measurable_fst)).inter
      (hR.preimage
        ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))
  let pair : (ℕ → 𝒳 × Ξ) → (𝒳 × Ξ) × (𝒳 × Ξ) := fun ω ↦ (ω n, ω (n + 1))
  let P_n : Measure (𝒳 × Ξ) :=
    (markovChainLaw ((Measure.dirac x₀).prod μ) (ssmcKernel μ Q x₀ hT)).map (fun ω ↦ ω n)
  have hPn_fin : IsFiniteMeasure P_n := by dsimp only [P_n]; infer_instance
  have hzero : ssmcLaw μ Q x₀ hT (pair ⁻¹' S_bad) = 0 := by
    rw [ssmcLaw_def, ← Measure.map_apply
      ((measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1))) hS_bad,
      markovChainLaw_map_pair_succ]
    change (P_n.compProd (ssmcKernel μ Q x₀ hT)) S_bad = 0
    rw [Measure.compProd_apply hS_bad]
    have hker0 : ∀ p : 𝒳 × Ξ, ssmcKernel μ Q x₀ hT p (Prod.mk p ⁻¹' S_bad) = 0 := by
      rintro ⟨x, θ⟩
      by_cases hx : x ∈ T
      · rw [show Prod.mk (x, θ) ⁻¹' S_bad = ∅ by ext ⟨x', θ'⟩; simp [S_bad, hx], measure_empty]
      · have hs : MeasurableSet (Prod.mk (x, θ) ⁻¹' S_bad) :=
          hS_bad.preimage (measurable_const.prodMk measurable_id)
        rw [ssmcKernel_apply_of_notMem μ Q x₀ hT hx θ]
        change ((Q (x, θ)).prod (Measure.dirac θ)) (Prod.mk (x, θ) ⁻¹' S_bad) = 0
        rw [Measure.prod_apply hs]
        have hslice0 : ∀ x' : 𝒳,
            Measure.dirac θ (Prod.mk x' ⁻¹' (Prod.mk (x, θ) ⁻¹' S_bad)) = 0 := fun x' ↦ by
          rw [Measure.dirac_apply' _ (hs.preimage measurable_prodMk_left)]; simp [S_bad, hrefl θ]
        simp_rw [hslice0]; exact lintegral_zero
    simp_rw [hker0]; exact lintegral_zero
  have hae_not : ∀ᵐ ω ∂(ssmcLaw μ Q x₀ hT), ω ∉ pair ⁻¹' S_bad := by
    rw [ae_iff]; convert hzero using 2; ext ω; simp
  filter_upwards [hae_not] with ω hω hnotT hmemR; exact hω ⟨hnotT, hmemR⟩

private lemma notMem_target_of_switchingTime_Ico {𝒳 Ξ : Type*} {T : Set 𝒳} {ω : ℕ → 𝒳 × Ξ}
    {k s t i : ℕ} (hs : switchingTime T k ω = (s : WithTop ℕ))
    (ht : switchingTime T (k + 1) ω = (t : WithTop ℕ)) (hsi : s + 1 ≤ i) (hit : i < t) :
    (ω i).1 ∉ T := by
  intro hiT
  have hle : switchingTime T (k + 1) ω ≤ (i : WithTop ℕ) := by
    rw [switchingTime_succ_of_coe T k s hs]
    exact (hittingAfter_le_iff (u := fun n (v : ℕ → 𝒳 × Ξ) ↦ (v n).1) (s := T)
      (n := s + 1) (i := i) (ω := ω)).2 ⟨i, ⟨hsi, le_rfl⟩, hiT⟩
  rw [ht] at hle; exact (not_le_of_gt (WithTop.coe_lt_coe.2 hit)) hle

private lemma ae_snd_rel_of_mem_Icc {𝒳 Ξ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ξ]
    (μ : Measure Ξ) [IsProbabilityMeasure μ] (Q : Kernel (𝒳 × Ξ) 𝒳) [IsMarkovKernel Q]
    (x₀ : 𝒳) {T : Set 𝒳} (hT : MeasurableSet T) {R : Set (Ξ × Ξ)} (hR : MeasurableSet R)
    (hrefl : ∀ θ : Ξ, (θ, θ) ∉ R)
    (htrans : ∀ a b c : Ξ, (a, b) ∉ R → (b, c) ∉ R → (a, c) ∉ R) :
    ∀ᵐ ω ∂(ssmcLaw μ Q x₀ hT), ∀ k s t : ℕ,
      switchingTime T k ω = (s : WithTop ℕ) → switchingTime T (k + 1) ω = (t : WithTop ℕ) →
      ∀ j ∈ Finset.Icc (s + 1) t, (cycleEnv T k ω, (ω j).2) ∉ R := by
  filter_upwards [ae_all_iff.2 (ae_step_snd_rel_of_notMem μ Q x₀ hT hR hrefl)]
    with ω hω k s t hs ht j hj
  rw [cycleEnv_of_switchingTime_eq_coe T k s hs]
  obtain ⟨hjs, hjt⟩ := Finset.mem_Icc.1 hj
  have hd_ind : ∀ d : ℕ, s + 1 + d ≤ t → ((ω (s + 1)).2, (ω (s + 1 + d)).2) ∉ R := by
    intro d hd_le
    induction d with
    | zero => exact hrefl _
    | succ d ih =>
      have hstep := hω (s + 1 + d) (notMem_target_of_switchingTime_Ico hs ht (by omega) (by omega))
      rw [show s + 1 + (d + 1) = (s + 1 + d) + 1 by omega]
      exact htrans _ _ _ (ih (by omega)) hstep
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, j = s + 1 + d := ⟨j - (s + 1), by omega⟩
  exact hd_ind d hjt

/-- Almost surely under `ssmcLaw`, for any fixed measurable set `A ⊆ Ξ`, membership `(ω j).2 ∈ A`
coincides with `cycleEnv T k ω ∈ A` throughout `{S_k + 1, …, S_{k+1}}` (requiring no
`MeasurableEq Ξ` assumption). -/
theorem ae_snd_mem_iff_cycleEnv_mem_of_mem_Icc {𝒳 Ξ : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (Q : Kernel (𝒳 × Ξ) 𝒳) [IsMarkovKernel Q] (x₀ : 𝒳) {T : Set 𝒳} (hT : MeasurableSet T)
    {A : Set Ξ} (hA : MeasurableSet A) :
    ∀ᵐ ω ∂(ssmcLaw μ Q x₀ hT), ∀ k s t : ℕ,
      switchingTime T k ω = (s : WithTop ℕ) → switchingTime T (k + 1) ω = (t : WithTop ℕ) →
      ∀ j ∈ Finset.Icc (s + 1) t, ((ω j).2 ∈ A ↔ cycleEnv T k ω ∈ A) := by
  filter_upwards [ae_snd_rel_of_mem_Icc μ Q x₀ hT ((hA.prod hA.compl).union (hA.compl.prod hA))
      (fun θ ↦ by simp) (fun a b c hab hbc ↦ by
        by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;> by_cases hc : c ∈ A <;> simp_all)]
    with ω hω k s t hs ht j hj
  have hrel := hω k s t hs ht j hj
  by_cases hc : cycleEnv T k ω ∈ A <;> by_cases hjA : (ω j).2 ∈ A <;> simp_all

/-- Almost surely under `ssmcLaw`, the environment coordinate `η_j = (ω j).2` stays constant at
`cycleEnv T k ω = Θ_{k+1}` throughout the `(k+1)`-th block `{S_k + 1, …, S_{k+1}}`. -/
theorem ae_snd_eq_cycleEnv_of_mem_Icc {𝒳 Ξ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ξ]
    [MeasurableEq Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (Q : Kernel (𝒳 × Ξ) 𝒳) [IsMarkovKernel Q] (x₀ : 𝒳) {T : Set 𝒳} (hT : MeasurableSet T) :
    ∀ᵐ ω ∂(ssmcLaw μ Q x₀ hT), ∀ k s t : ℕ,
      switchingTime T k ω = (s : WithTop ℕ) → switchingTime T (k + 1) ω = (t : WithTop ℕ) →
      ∀ j ∈ Finset.Icc (s + 1) t, (ω j).2 = cycleEnv T k ω := by
  filter_upwards [ae_snd_rel_of_mem_Icc μ Q x₀ hT
      (measurableSet_eq_fun measurable_fst measurable_snd).compl
      (fun θ ↦ by simp)
      (fun a b c hab hbc ↦ by
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hab hbc ⊢
        exact hab.trans hbc)]
    with ω hω k s t hs ht j hj
  have hrel := hω k s t hs ht j hj
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hrel
  exact hrel.symm

private lemma ssmcLaw_inter_blockPair_preimage_eq {𝒳 Ξ : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ] (Q : Kernel (𝒳 × Ξ) 𝒳)
    [IsMarkovKernel Q] (x₀ : 𝒳) {T : Set 𝒳} (hT : MeasurableSet T) (hx₀ : x₀ ∉ T)
    (hfin : ∀ᵐ θ ∂μ, ∀ᵐ w ∂markovChainLaw (Measure.dirac x₀) (envKernel Q θ),
      hittingAfter (fun n u ↦ u n) T 0 w ≠ ⊤)
    (S : Finset ℕ) {sets : ℕ → Set (Ξ × ℝ≥0∞)} (hsets : ∀ i ∈ S, MeasurableSet (sets i)) :
    ssmcLaw μ Q x₀ hT (⋂ i ∈ S, (blockPair T i) ⁻¹' sets i) =
      ∏ i ∈ S, markovChainLaw (ssmcRestartMeasure μ Q x₀) (ssmcKernel μ Q x₀ hT)
        ((firstCycleBlock T) ⁻¹' sets i) := by
  set P := ssmcLaw μ Q x₀ hT
  set P₁ := markovChainLaw (ssmcRestartMeasure μ Q x₀) (ssmcKernel μ Q x₀ hT)
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp
  · have hB := ae_hitTargetB_restart_ne_top_of_ae_env μ Q x₀ hT hx₀ hfin
    have hS_fin := ae_switchingTime_lt_succ_and_ne_top μ Q x₀ hT hx₀ hfin
    let m := S.max' hSne
    let C : Fin (m + 1) → Set (Ξ × ℝ≥0∞) := fun i ↦ if i.1 ∈ S then sets i.1 else Set.univ
    have hC : ∀ i : Fin (m + 1), MeasurableSet (C i) := fun i ↦ by
      dsimp only [C]; split_ifs with hiS <;> [exact hsets i.1 hiS; exact MeasurableSet.univ]
    have hae_inter : (⋂ i ∈ S, (blockPair T i) ⁻¹' sets i : Set (ℕ → 𝒳 × Ξ)) =ᵐ[P]
        ((shift (𝒳 × Ξ))^[1]) ⁻¹' (⋂ i : Fin (m + 1), (iterCycleBlock T i.1) ⁻¹' C i) := by
      filter_upwards [hS_fin] with ω hω
      have heq_i : ∀ i : ℕ, iterCycleBlock T i ((shift (𝒳 × Ξ))^[1] ω) = blockPair T i ω :=
        fun i ↦ iterCycleBlock_shift_one_eq_blockPair_of_switchingTime_ne_top T i fun j _ ↦ by
          cases j with | zero => simp | succ j => exact (hω j).2
      simp only [mem_iInter, mem_preimage, C]
      refine ⟨fun hS_mem i ↦ ?_, fun hFin j hjS ↦ ?_⟩
      · split_ifs with hiS
        · rw [heq_i i.1]; exact hS_mem i.1 hiS
        · exact mem_univ _
      · have hj := hFin ⟨j, Nat.lt_succ_of_le (S.le_max' j hjS)⟩
        simp only [hjS, ite_true] at hj; rwa [heq_i j] at hj
    have hm_inter : MeasurableSet (⋂ i : Fin (m + 1), (iterCycleBlock T i.1) ⁻¹' C i) :=
      MeasurableSet.iInter fun i ↦ (measurable_iterCycleBlock hT i.1) (hC i)
    rw [measure_congr hae_inter,
      ← Measure.map_apply (measurable_shift_iterate (α := 𝒳 × Ξ) 1) hm_inter,
      ssmcLaw_map_shift_one μ Q x₀ hT hx₀,
      markovChainLaw_restart_inter_iterCycleBlock μ Q x₀ hT hB m hC]
    classical
    let emb : {j : ℕ // j ∈ S} ↪ Fin (m + 1) :=
      ⟨fun j ↦ ⟨j.1, Nat.lt_succ_of_le (S.le_max' j.1 j.2)⟩,
        fun _ _ hab ↦ Subtype.ext (Fin.ext_iff.1 hab)⟩
    dsimp only [P₁]
    rw [← S.prod_attach (fun j ↦ markovChainLaw (ssmcRestartMeasure μ Q x₀) (ssmcKernel μ Q x₀ hT)
        ((firstCycleBlock T) ⁻¹' sets j)),
      ← Finset.prod_subset (Finset.subset_univ (S.attach.map emb))]
    · rw [Finset.prod_map]; refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hemb : (emb j).1 = j.1 := rfl; simp [C, hemb, j.2]
    · intro i _ hi_notMem
      have hiS : i.1 ∉ S := fun hiS' ↦ hi_notMem (Finset.mem_map.2
        ⟨⟨i.1, hiS'⟩, Finset.mem_attach _ _, Fin.ext rfl⟩)
      simp [C, hiS]

private lemma ssmcLaw_blockPair_preimage_eq {𝒳 Ξ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ξ]
    (μ : Measure Ξ) [IsProbabilityMeasure μ] (Q : Kernel (𝒳 × Ξ) 𝒳) [IsMarkovKernel Q]
    (x₀ : 𝒳) {T : Set 𝒳} (hT : MeasurableSet T) (hx₀ : x₀ ∉ T)
    (hfin : ∀ᵐ θ ∂μ, ∀ᵐ w ∂markovChainLaw (Measure.dirac x₀) (envKernel Q θ),
      hittingAfter (fun n u ↦ u n) T 0 w ≠ ⊤)
    (k : ℕ) {E : Set (Ξ × ℝ≥0∞)} (hE : MeasurableSet E) :
    ssmcLaw μ Q x₀ hT ((blockPair T k) ⁻¹' E) =
      markovChainLaw (ssmcRestartMeasure μ Q x₀) (ssmcKernel μ Q x₀ hT)
        ((firstCycleBlock T) ⁻¹' E) := by
  simpa using ssmcLaw_inter_blockPair_preimage_eq μ Q x₀ hT hx₀ hfin {k}
    (sets := fun _ ↦ E) (fun _ _ ↦ hE)

/-- **Remark 1 (i.i.d. renewal blocks — mutual independence)** (`\label{rem:iid}`): under
`ssmcLaw`, the sequence of block pairs `{(Θ_{k+1}, τ_{k+1})}_{k ≥ 0} = (blockPair T k)_{k ≥ 0}` is
mutually independent whenever `envKernel Q θ` hits `T` almost surely from `x₀` for `μ`-a.e. `θ`. -/
theorem iIndepFun_blockPair_ssmcLaw {𝒳 Ξ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ξ]
    (μ : Measure Ξ) [IsProbabilityMeasure μ] (Q : Kernel (𝒳 × Ξ) 𝒳) [IsMarkovKernel Q]
    (x₀ : 𝒳) {T : Set 𝒳} (hT : MeasurableSet T) (hx₀ : x₀ ∉ T)
    (hfin : ∀ᵐ θ ∂μ, ∀ᵐ w ∂markovChainLaw (Measure.dirac x₀) (envKernel Q θ),
      hittingAfter (fun n u ↦ u n) T 0 w ≠ ⊤) :
    iIndepFun (fun k ↦ blockPair T k) (ssmcLaw μ Q x₀ hT) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  rw [ssmcLaw_inter_blockPair_preimage_eq μ Q x₀ hT hx₀ hfin S hsets]
  exact Finset.prod_congr rfl fun j hjS ↦
    (ssmcLaw_blockPair_preimage_eq μ Q x₀ hT hx₀ hfin j (hsets j hjS)).symm

/-- **Remark 1 (i.i.d. renewal blocks — identical distribution)** (`\label{rem:iid}`): under
`ssmcLaw`, every block pair `(Θ_{k+1}, τ_{k+1}) = blockPair T k` has the same distribution as
`(Θ_1, τ_1) = blockPair T 0`. -/
theorem identDistrib_blockPair_ssmcLaw {𝒳 Ξ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace Ξ]
    (μ : Measure Ξ) [IsProbabilityMeasure μ] (Q : Kernel (𝒳 × Ξ) 𝒳) [IsMarkovKernel Q]
    (x₀ : 𝒳) {T : Set 𝒳} (hT : MeasurableSet T) (hx₀ : x₀ ∉ T)
    (hfin : ∀ᵐ θ ∂μ, ∀ᵐ w ∂markovChainLaw (Measure.dirac x₀) (envKernel Q θ),
      hittingAfter (fun n u ↦ u n) T 0 w ≠ ⊤) (k : ℕ) :
    IdentDistrib (blockPair T k) (blockPair T 0) (ssmcLaw μ Q x₀ hT) (ssmcLaw μ Q x₀ hT) := by
  refine ⟨(measurable_blockPair hT k).aemeasurable, (measurable_blockPair hT 0).aemeasurable, ?_⟩
  ext E hE
  rw [Measure.map_apply (measurable_blockPair hT k) hE,
    Measure.map_apply (measurable_blockPair hT 0) hE,
    ssmcLaw_blockPair_preimage_eq μ Q x₀ hT hx₀ hfin k hE,
    ssmcLaw_blockPair_preimage_eq μ Q x₀ hT hx₀ hfin 0 hE]

end RenewalOccupation

/-! ### Section 2.2.2: Non-Reversible Metastability Criteria (FMNS Bridge) -/

section MetastabilityBridge

/-- **Theorem 5 (Fernández–Manzo–Nardi–Scoppola metastability criterion)**
(`\label{thm:fernandezetal}`, Theorem 2.7 in Fernández et al. 2015): if there exist scales `R_N`
and `r_N` with `r_N → 0`, `R_N / m_N(θ) → 0`, and `sup_x ℙ_{x, δ_θ}(min(τ_N, τ_{x₀}) > R_N) ≤ r_N`
eventually, then `θ` is a metastable state (`IsMetastableState Q x₀ T θ`). -/
theorem isMetastableState_of_return_or_hit_tail
    {𝒳 : ℕ → Type*} {Ξ : Type*} [∀ N, MeasurableSpace (𝒳 N)] [MeasurableSpace Ξ]
    (Q : ∀ N, Kernel (𝒳 N × Ξ) (𝒳 N)) [∀ N, IsMarkovKernel (Q N)]
    (x₀ : ∀ N, 𝒳 N) (T : ∀ N, Set (𝒳 N)) (θ : Ξ)
    (hx₀ : ∀ N, x₀ N ∉ T N)
    (hsingle : ∀ N, MeasurableSet ({x₀ N} : Set (𝒳 N)))
    (hT : ∀ N, MeasurableSet (T N))
    (hfin : ∀ᶠ N in atTop, (envKernel (Q N) θ).meanSetHittingTime (T N) (x₀ N) ≠ ⊤)
    {R r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (hRm : Tendsto (fun N ↦ R N / meanSwitchingTime (Q N) (x₀ N) (T N) θ) atTop (𝓝 0))
    (htail : ∀ᶠ N in atTop, ∀ x : 𝒳 N,
      (markovChainLaw (Measure.dirac x) (envKernel (Q N) θ)).real
        {ω | ENNReal.ofReal (R N) <
          ENat.toENNReal (hittingAfter (fun k w ↦ w k) (T N ∪ {x₀ N}) 1 ω)} ≤ r N) :
    IsMetastableState Q x₀ T θ := by
  rw [isMetastableState_iff]
  simp_rw [meanSwitchingTime_apply] at hRm
  exact ProbabilityTheory.Kernel.isMetastableSeq_of_return_or_hit_tail
    (fun N ↦ envKernel (Q N) θ) x₀ T hx₀ hsingle hT hfin hr hRm htail

/-- Uniform mean return-or-hit ratio criterion for metastability (`Section 2.2.2`): if
`m_N(θ) → ∞` and `sup_{x ∉ T_N ∪ {x_{0,N}}} 𝔼_{x, δ_θ}[τ_{T_N ∪ {x_{0,N}}}] ≤ B_N` with
`B_N / m_N(θ) → 0`, then `IsMetastableState Q x₀ T θ` holds. -/
theorem isMetastableState_of_sup_meanSetHittingTime_div_tendsto_zero
    {𝒳 : ℕ → Type*} {Ξ : Type*} [∀ N, MeasurableSpace (𝒳 N)] [MeasurableSpace Ξ]
    (Q : ∀ N, Kernel (𝒳 N × Ξ) (𝒳 N)) [∀ N, IsMarkovKernel (Q N)]
    (x₀ : ∀ N, 𝒳 N) (T : ∀ N, Set (𝒳 N)) (θ : Ξ)
    (hx₀ : ∀ N, x₀ N ∉ T N)
    (hsingle : ∀ N, MeasurableSet ({x₀ N} : Set (𝒳 N)))
    (hT : ∀ N, MeasurableSet (T N))
    (hm_top : Tendsto (fun N ↦ meanSwitchingTime (Q N) (x₀ N) (T N) θ) atTop atTop)
    {B : ℕ → ℝ}
    (hBm : Tendsto (fun N ↦ B N / meanSwitchingTime (Q N) (x₀ N) (T N) θ) atTop (𝓝 0))
    (hB_bound : ∀ᶠ N in atTop, ∀ x ∉ T N ∪ {x₀ N},
      (envKernel (Q N) θ).meanSetHittingTime (T N ∪ {x₀ N}) x ≤ ENNReal.ofReal (B N)) :
    IsMetastableState Q x₀ T θ := by
  rw [isMetastableState_iff]
  simp_rw [meanSwitchingTime_apply] at hm_top hBm
  exact ProbabilityTheory.Kernel.isMetastableSeq_of_sup_meanSetHittingTime_div_tendsto_zero
    (fun N ↦ envKernel (Q N) θ) x₀ T hx₀ hsingle hT hm_top hBm hB_bound

/-- An environment state `θ` cannot simultaneously be metastable and exhibit cut-off
(`Section 2.2.2`). -/
theorem not_isMetastableState_and_hasCutoffState
    {𝒳 : ℕ → Type*} {Ξ : Type*} [∀ N, MeasurableSpace (𝒳 N)] [MeasurableSpace Ξ]
    (Q : ∀ N, Kernel (𝒳 N × Ξ) (𝒳 N)) [∀ N, IsMarkovKernel (Q N)]
    (x₀ : ∀ N, 𝒳 N) (T : ∀ N, Set (𝒳 N)) (θ : Ξ) :
    ¬ (IsMetastableState Q x₀ T θ ∧ HasCutoffState Q x₀ T θ) := by
  rw [isMetastableState_iff, hasCutoffState_iff]
  exact ProbabilityTheory.Kernel.not_isMetastableSeq_and_hasHittingCutoffSeq
    (fun N ↦ envKernel (Q N) θ) x₀ T

end MetastabilityBridge

end Papers.arxiv_2010_13279
