module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Friedrich, Andreas Göbel, Martin S.
   Krejca, Marcus Pappik, "Polymer Dynamics via Cliques: New Conditions for Approximations",
   arXiv:2007.08293, https://arxiv.org/abs/2007.08293, DOI:
   https://doi.org/10.1016/j.tcs.2022.11.035. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Probability.Process.HittingTime
public import Papers.arxiv_2007_08293.Defs
public import Papers.arxiv_2007_08293.TotalVariationAndStopping
public import TauCeti.MeasureTheory.OptimalTransport.Coupling
public import TauCeti.Probability.Kernel.PMF
public import TauCeti.Probability.MarkovChain.Filtered.Basic
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Martingale.OptionalStopping
import TauCeti.Probability.Kernel.Composition.Power
import TauCeti.Probability.Kernel.Invariance
import TauCeti.Probability.MarkovChain.Coupling.Basic
import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.Probability.Process.PathLaw.Filtration

/-!
# Stopping-Time Drift, Exponential Potential Coupling, and Cycle Counterexample

Formalization of the optional-stopping waiting-time theorem, filtration-to-event reduction,
repaired exponential-potential coupling mixing-time theorem, and cycle random walk counterexample
from Section 2 (`preliminaries.tex`) and Appendix A (`appendix.tex`) of *Polymer Dynamics via
Cliques: New Conditions for Approximations* (`arXiv:2007.08293`).

## Main declarations

- `Papers.arxiv_2007_08293.greenberg_stopping`,
  `Papers.arxiv_2007_08293.greenberg_stopping_integral_le`,
  `Papers.arxiv_2007_08293.greenberg_stopping_ae_lt_top`,
  `Papers.arxiv_2007_08293.greenberg_stopping_integrable`: stopping-time expectation bounds
  under negative drift and uniform conditional second-moment bound (`lemma:greenberg_stopping`).
- `Papers.arxiv_2007_08293.filtrations_to_events`,
  `Papers.arxiv_2007_08293.isMarkovChain_condExp_pair`,
  `Papers.arxiv_2007_08293.isMarkovChain_condExp_indicator_le_iff`: equivalence between
  event-conditional drift and filtration-conditional drift (`rem:filtrations_to_events`).
- `Papers.arxiv_2007_08293.tauPot`, `Papers.arxiv_2007_08293.exp_potential_meetingTime_le`,
  `Papers.arxiv_2007_08293.exp_potential_isEpsApproxDist`,
  `Papers.arxiv_2007_08293.exp_potential`,
  `Papers.arxiv_2007_08293.exp_potential_asymptotic`,
  `Papers.arxiv_2007_08293.exp_potential_nonvacuous`: repaired exponential-potential coupling
  mixing-time theorem (`lemma:exp_potential`) and non-vacuity witness.
- `Papers.arxiv_2007_08293.cycleDist`, `Papers.arxiv_2007_08293.cycleMetric`,
  `Papers.arxiv_2007_08293.IsCycleAdjacent`,
  `Papers.arxiv_2007_08293.lazyCyclePMF`, `Papers.arxiv_2007_08293.lazyCycleKernel`,
  `Papers.arxiv_2007_08293.lazyCycleCouplingPMF`,
  `Papers.arxiv_2007_08293.lazyCycleCouplingKernel`,
  `Papers.arxiv_2007_08293.counterexample_to_coupling_theorem`,
  `Papers.arxiv_2007_08293.counterexample_nonadjacent_obstruction`: lazy cycle random walk
  counterexample (`ex:counterexampleToCouplingTheorem`).

## Source correspondence

- `content/preliminaries.tex`: lines 84-111 (`lemma:exp_potential`).
- `content/appendix.tex`: lines 4-328 (Appendix A,
  `ex:counterexampleToCouplingTheorem`, `lemma:greenberg_stopping`, `rem:filtrations_to_events`,
  and proof of `lemma:exp_potential`).

## Formalization Notes

- `lemma:exp_potential` (`preliminaries.tex:103-110`): phase amplification yields
  `kernelMixingTime P π ε ≤ ⌈exp 1 * B⌉ * ⌈max 0 (log (1 / ε))⌉` for `ε ∈ (0, 1]` and an
  explicit uniform `O(...)` bound for `ε ∈ (0, 1 / 2]` and `2 * d ≤ D`.
- `ex:counterexampleToCouplingTheorem` (`appendix.tex:29-48`): `E[δ(X', Y')] = δ(x, y) = 1`
  requires `6 ≤ n` (for `n ∈ {3, 4, 5}`, `δ(x + 1, y - 1) < 3`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2007_08293

/-! ### 1. Greenberg's Stopping-Time Theorem (`lemma:greenberg_stopping`) -/

section GreenbergStopping

private noncomputable def greenbergZ {Ω : Type*} (D d Q : ℝ)
    (S : ℕ → Ω → ℝ) (T : Ω → ℕ∞) (t : ℕ) (ω : Ω) : ℝ :=
  {ω' | (t : ℕ∞) ≤ T ω'}.indicator
    (fun ω' ↦ (D - S t ω') ^ 2 - Q * (t : ℝ) - (D - d) ^ 2) ω

private lemma enat_add_one_le_iff (t : ℕ) (a : ℕ∞) : ((t + 1 : ℕ) : ℕ∞) ≤ a ↔ (t : ℕ∞) < a := by
  cases a with | top => simp | coe k => exact_mod_cast Nat.add_one_le_iff

private lemma measurableSet_le_stoppingTime {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {T : Ω → ℕ∞} (hT : IsStoppingTime ℱ T) (t : ℕ) :
    MeasurableSet[ℱ t] {ω | (t : ℕ∞) ≤ T ω} := by
  cases t with
  | zero => simpa only [Nat.cast_zero, zero_le, ofPred_true] using MeasurableSet.univ
  | succ k =>
    rw [show {ω | ((k + 1 : ℕ) : ℕ∞) ≤ T ω} = {ω | T ω ≤ (k : ℕ∞)}ᶜ by
      ext ω; simp only [mem_ofPred_eq, mem_compl_iff, not_le, enat_add_one_le_iff]]
    exact (ℱ.mono k.le_succ _ (hT k)).compl

private lemma measurableSet_lt_stoppingTime {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {T : Ω → ℕ∞} (hT : IsStoppingTime ℱ T) (t : ℕ) :
    MeasurableSet[ℱ t] {ω | (t : ℕ∞) < T ω} := by
  rw [show {ω | (t : ℕ∞) < T ω} = {ω | T ω ≤ (t : ℕ∞)}ᶜ by ext ω; simp]; exact (hT t).compl

private lemma measurable_stoppingTime_toNat {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {T : Ω → ℕ∞} (hT : IsStoppingTime ℱ T) :
    Measurable (fun ω ↦ (T ω).toNat) := by
  refine measurable_to_countable' fun k ↦ ?_
  have htop : MeasurableSet {ω | T ω = ⊤} := by
    rw [show {ω | T ω = ⊤} = (⋃ n : ℕ, {ω | T ω ≤ (n : ℕ∞)})ᶜ by
      ext ω; simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion, not_exists, not_le]
      exact ⟨fun h n ↦ h ▸ ENat.natCast_lt_top n, fun h ↦ by_contra fun hne ↦
        let ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne; (h n).ne hn⟩]
    exact (MeasurableSet.iUnion fun n ↦ ℱ.le n _ (hT n)).compl
  cases k with
  | zero =>
    rw [show (fun ω ↦ (T ω).toNat) ⁻¹' {0} = {ω | T ω = 0} ∪ {ω | T ω = ⊤} by
      ext ω; simp [ENat.toNat_eq_zero]]
    exact (ℱ.le 0 _ (hT.measurableSet_eq_of_countable 0)).union htop
  | succ m =>
    rw [show (fun ω ↦ (T ω).toNat) ⁻¹' {m + 1} = {ω | T ω = ((m + 1 : ℕ) : ℕ∞)} by
      ext ω; simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq]
      exact ⟨fun h ↦ by have hne : T ω ≠ ⊤ := fun ht ↦ by simp [ht] at h
                        rw [← ENat.natCast_toNat hne, h],
        fun h ↦ by rw [h, ENat.toNat_natCast]⟩]
    exact ℱ.le (m + 1) _ (hT.measurableSet_eq_of_countable (m + 1))

private lemma stronglyMeasurable_nat_indexed {Ω : Type*} {m0 : MeasurableSpace Ω}
    {f : ℕ → Ω → ℝ} (hf : ∀ k, StronglyMeasurable (f k))
    {τ : Ω → ℕ} (hτ : Measurable τ) : StronglyMeasurable (fun ω ↦ f (τ ω) ω) := by
  refine Measurable.stronglyMeasurable fun s hs ↦ ?_
  rw [show (fun ω ↦ f (τ ω) ω) ⁻¹' s = ⋃ k : ℕ, {ω | τ ω = k} ∩ (f k ⁻¹' s) by ext ω; simp]
  exact MeasurableSet.iUnion fun k ↦ (hτ (measurableSet_singleton k)).inter ((hf k).measurable hs)

private lemma greenberg_sq_le {Ω : Type*} {d D : ℝ} {S : ℕ → Ω → ℝ} {T : Ω → ℕ∞}
    (hS_bnd : ∀ t ω, d ≤ S (minStoppingTime T t ω) ω ∧ S (minStoppingTime T t ω) ω ≤ D)
    {t : ℕ} {ω : Ω} (ht : (t : ℕ∞) ≤ T ω) : (D - S t ω) ^ 2 ≤ (D - d) ^ 2 := by
  have ⟨_, _⟩ : d ≤ S t ω ∧ S t ω ≤ D := by simpa only [minStoppingTime_of_ge ht] using hS_bnd t ω
  exact sq_le_sq' (by linarith) (by linarith)

private lemma greenberg_integrable_sq_min {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {ℱ : Filtration ℕ m0} {d D : ℝ}
    {S : ℕ → Ω → ℝ} (hS_adp : StronglyAdapted ℱ S) {T : Ω → ℕ∞} (hT : IsStoppingTime ℱ T)
    (hS_bnd : ∀ t ω, d ≤ S (minStoppingTime T t ω) ω ∧ S (minStoppingTime T t ω) ω ≤ D)
    (n : ℕ) : Integrable (fun ω ↦ (D - S (minStoppingTime T n ω) ω) ^ 2) μ :=
  Integrable.of_bound ((stronglyMeasurable_const.sub (stronglyMeasurable_nat_indexed
    (fun k ↦ (hS_adp k).mono (ℱ.le k)) (measurable_minStoppingTime hT n))).pow
    2).aestronglyMeasurable ((D - d) ^ 2) (Eventually.of_forall fun ω ↦ by
      have ⟨_, _⟩ := hS_bnd n ω
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact sq_le_sq' (by linarith) (by linarith))

private lemma greenberg_integrable_sq_zero {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {ℱ : Filtration ℕ m0} {d D : ℝ}
    {S : ℕ → Ω → ℝ} (hS_adp : StronglyAdapted ℱ S) {T : Ω → ℕ∞} (hT : IsStoppingTime ℱ T)
    (hS_bnd : ∀ t ω, d ≤ S (minStoppingTime T t ω) ω ∧ S (minStoppingTime T t ω) ω ≤ D) :
    Integrable (fun ω ↦ (D - S 0 ω) ^ 2) μ := by
  simpa only [minStoppingTime_zero] using greenberg_integrable_sq_min hS_adp hT hS_bnd 0

section GreenbergPriv

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {ℱ : Filtration ℕ m0} {d D Q : ℝ} (hQ : 0 < Q)
  {S : ℕ → Ω → ℝ} (hS_adp : StronglyAdapted ℱ S) (hS_L2 : ∀ t, MemLp (S t) 2 μ)
  {T : Ω → ℕ∞} (hT : IsStoppingTime ℱ T)
  (hS_bnd : ∀ t ω, d ≤ S (minStoppingTime T t ω) ω ∧ S (minStoppingTime T t ω) ω ≤ D)
  (hdrift : ∀ t : ℕ, (fun ω ↦ μ[S (t + 1) | ℱ t] ω *
      {ω' | (t : ℕ∞) < T ω'}.indicator (fun _ ↦ (1 : ℝ)) ω) ≤ᵐ[μ]
    fun ω ↦ S t ω * {ω' | (t : ℕ∞) < T ω'}.indicator (fun _ ↦ (1 : ℝ)) ω)
  (hvar : ∀ t : ℕ, (fun ω ↦ Q * {ω' | (t : ℕ∞) < T ω'}.indicator (fun _ ↦ (1 : ℝ)) ω) ≤ᵐ[μ]
    fun ω ↦ μ[fun ω' ↦ (S (t + 1) ω' - S t ω') ^ 2 | ℱ t] ω *
      {ω' | (t : ℕ∞) < T ω'}.indicator (fun _ ↦ (1 : ℝ)) ω)

include hQ hS_adp hS_L2 hT hS_bnd hdrift hvar

private lemma greenberg_submartingale : Submartingale (greenbergZ D d Q S T) ℱ μ := by
  have hZ_sm : ∀ t, StronglyMeasurable[ℱ t] (greenbergZ D d Q S T t) := fun t ↦
    ((((stronglyMeasurable_const.sub (hS_adp t)).pow 2).sub stronglyMeasurable_const).sub
      stronglyMeasurable_const).indicator (measurableSet_le_stoppingTime hT t)
  refine submartingale_nat hZ_sm (fun t ↦ ?_) (fun t ↦ ?_)
  · refine Integrable.of_bound ((hZ_sm t).mono (ℱ.le t)).aestronglyMeasurable
      ((D - d) ^ 2 + Q * (t : ℝ) + (D - d) ^ 2) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, greenbergZ]; by_cases ht : (t : ℕ∞) ≤ T ω
    · rw [indicator_of_mem ht]; have := greenberg_sq_le hS_bnd ht
      have : 0 ≤ Q * (t : ℝ) := mul_nonneg hQ.le (Nat.cast_nonneg t)
      exact abs_le.mpr ⟨by linarith [sq_nonneg (D - S t ω)], by linarith [sq_nonneg (D - d)]⟩
    · rw [indicator_of_notMem ht, abs_zero]; positivity
  · have hA_meas := measurableSet_lt_stoppingTime hT t
    have hS1_int := (hS_L2 (t + 1)).integrable one_le_two
    have hS1_sq := (hS_L2 (t + 1)).integrable_sq; have hS0_sq := (hS_L2 t).integrable_sq
    have hprod := (hS_L2 t).integrable_mul (hS_L2 (t + 1))
    have hZ1_eq : greenbergZ D d Q S T (t + 1) = {ω | (t : ℕ∞) < T ω}.indicator
        (fun ω ↦ (D - S (t + 1) ω) ^ 2 - Q * ((t + 1 : ℕ) : ℝ) - (D - d) ^ 2) := by
      ext ω; simp only [greenbergZ, enat_add_one_le_iff]
    have hZ1_int : Integrable
        (fun ω ↦ (D - S (t + 1) ω) ^ 2 - Q * ((t + 1 : ℕ) : ℝ) - (D - d) ^ 2) μ :=
      (((memLp_const D).sub (hS_L2 (t + 1))).integrable_sq.sub (integrable_const _)).sub
        (integrable_const _)
    have hce_diff : μ[fun ω ↦ (S (t + 1) ω - S t ω) ^ 2 | ℱ t] =ᵐ[μ]
        fun ω ↦ μ[fun ω' ↦ S (t + 1) ω' ^ 2 | ℱ t] ω -
          2 * S t ω * μ[S (t + 1) | ℱ t] ω + S t ω ^ 2 := by
      have h2prod : Integrable ((2 : ℝ) • (S t * S (t + 1))) μ := hprod.const_mul 2
      have hS0_sq' : Integrable (S t ^ 2) μ := hS0_sq
      rw [show (fun ω ↦ (S (t + 1) ω - S t ω) ^ 2) = (fun ω ↦ S (t + 1) ω ^ 2) -
          (2 : ℝ) • (S t * S (t + 1)) + S t ^ 2 by
        ext ω; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, Pi.pow_apply,
          smul_eq_mul]; ring]
      filter_upwards [condExp_add (hS1_sq.sub h2prod) hS0_sq' (ℱ t),
        condExp_sub hS1_sq h2prod (ℱ t), condExp_smul (2 : ℝ) (S t * S (t + 1)) (ℱ t),
        condExp_mul_of_stronglyMeasurable_left (hS_adp t) hprod hS1_int,
        (condExp_of_stronglyMeasurable (ℱ.le t) ((hS_adp t).pow 2) hS0_sq').eventuallyEq]
        with ω ha hs hsm hp hsq
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Pi.mul_apply, Pi.pow_apply] at ha hs hsm hp hsq
      rw [ha, hs, hsm, hp, hsq]; ring
    have hce_DS :
        μ[fun ω ↦ (D - S (t + 1) ω) ^ 2 - Q * ((t + 1 : ℕ) : ℝ) - (D - d) ^ 2 | ℱ t] =ᵐ[μ]
          fun ω ↦ D ^ 2 - 2 * D * μ[S (t + 1) | ℱ t] ω +
            μ[fun ω' ↦ S (t + 1) ω' ^ 2 | ℱ t] ω - Q * ((t + 1 : ℕ) : ℝ) - (D - d) ^ 2 := by
      have h2DS : Integrable ((2 * D) • S (t + 1)) μ := hS1_int.const_mul (2 * D)
      rw [show (fun ω ↦ (D - S (t + 1) ω) ^ 2 - Q * ((t + 1 : ℕ) : ℝ) - (D - d) ^ 2) =
          (fun _ ↦ D ^ 2) - (2 * D) • S (t + 1) + (fun ω ↦ S (t + 1) ω ^ 2) -
            (fun _ ↦ Q * ((t + 1 : ℕ) : ℝ) + (D - d) ^ 2) by
        ext ω; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring]
      filter_upwards [condExp_sub (((integrable_const (D ^ 2)).sub h2DS).add hS1_sq)
          (integrable_const _) (ℱ t),
        condExp_add ((integrable_const (D ^ 2)).sub h2DS) hS1_sq (ℱ t),
        condExp_sub (integrable_const (D ^ 2)) h2DS (ℱ t),
        condExp_smul (2 * D) (S (t + 1)) (ℱ t)] with ω hs1 ha1 hs2 hsm
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hs1 ha1 hs2 hsm
      rw [hs1, ha1, hs2, condExp_const (ℱ.le t) (D ^ 2),
        condExp_const (ℱ.le t) (Q * ((t + 1 : ℕ) : ℝ) + (D - d) ^ 2), hsm]; ring
    rw [hZ1_eq]; filter_upwards [condExp_indicator (m := ℱ t) hZ1_int hA_meas,
      hce_DS, hce_diff, hdrift t, hvar t] with ω h_ind h_DS h_diff h_dr h_vr
    rw [h_ind]; by_cases hmem : (t : ℕ∞) < T ω
    · simp only [indicator_of_mem (show ω ∈ {ω' | (t : ℕ∞) < T ω'} from hmem), mul_one]
        at h_dr h_vr
      rw [indicator_of_mem (show ω ∈ {ω' | (t : ℕ∞) < T ω'} from hmem), h_DS]
      have hS_t_le : S t ω ≤ D := by
        simpa only [minStoppingTime_of_ge hmem.le] using (hS_bnd t ω).2
      have := mul_le_mul_of_nonneg_left h_dr (by linarith : 0 ≤ 2 * (D - S t ω))
      have h_sq : D ^ 2 - 2 * D * μ[S (t + 1) | ℱ t] ω +
            μ[fun ω' ↦ S (t + 1) ω' ^ 2 | ℱ t] ω - Q * ((t + 1 : ℕ) : ℝ) - (D - d) ^ 2 =
          D ^ 2 - 2 * (D - S t ω) * μ[S (t + 1) | ℱ t] ω - S t ω ^ 2 +
            μ[fun ω' ↦ (S (t + 1) ω' - S t ω') ^ 2 | ℱ t] ω - Q - Q * (t : ℝ) -
            (D - d) ^ 2 := by rw [h_diff]; push_cast; ring
      simp only [greenbergZ]
      rw [indicator_of_mem (show ω ∈ {ω' | (t : ℕ∞) ≤ T ω'} from hmem.le)]; linarith
    · rw [indicator_of_notMem (show ω ∉ {ω' | (t : ℕ∞) < T ω'} from hmem)]; simp only [greenbergZ]
      by_cases hle : (t : ℕ∞) ≤ T ω
      · rw [indicator_of_mem hle]; have := greenberg_sq_le hS_bnd hle
        have : 0 ≤ Q * (t : ℝ) := mul_nonneg hQ.le (Nat.cast_nonneg t); linarith
      · rw [indicator_of_notMem hle]

private lemma greenberg_stopping_setIntegral_trunc {A : Set Ω} (hA : MeasurableSet[ℱ 0] A) (n : ℕ) :
    Q * ∫ ω in A, (minStoppingTime T n ω : ℝ) ∂μ ≤
      ∫ ω in A, ((D - S (minStoppingTime T n ω) ω) ^ 2 - (D - S 0 ω) ^ 2) ∂μ := by
  have hZ := greenberg_submartingale hQ hS_adp hS_L2 hT hS_bnd hdrift hvar
  let W : ℕ → Ω → ℝ := fun t ω ↦ A.indicator (greenbergZ D d Q S T t) ω
  have hW : Submartingale W ℱ μ := by
    refine submartingale_nat (fun t ↦ (hZ.1 t).indicator (ℱ.mono (Nat.zero_le t) _ hA))
      (fun t ↦ (hZ.2.2 t).indicator (ℱ.le 0 _ hA)) fun t ↦ ?_
    filter_upwards [condExp_indicator (hZ.2.2 (t + 1)) (ℱ.mono (Nat.zero_le t) _ hA),
      hZ.2.1 t (t + 1) t.le_succ] with ω hc hl
    rw [hc]; by_cases hω : ω ∈ A <;> simp [W, hω, hl]
  have hDS_min := (greenberg_integrable_sq_min (μ := μ) hS_adp hT hS_bnd n).restrict (s := A)
  have hDS0 := (greenberg_integrable_sq_zero (μ := μ) hS_adp hT hS_bnd).restrict (s := A)
  have hm := ((integrable_minStoppingTime (μ := μ) hT n).const_mul Q).restrict (s := A)
  have hc : Integrable (fun _ : Ω ↦ (D - d) ^ 2) (μ.restrict A) := integrable_const _
  have hsub_int : Integrable (fun ω ↦ (D - S (minStoppingTime T n ω) ω) ^ 2 -
      Q * (minStoppingTime T n ω : ℝ)) (μ.restrict A) := hDS_min.sub hm
  have host := submartingale_integral_stoppedValue_min_ge hW hT n
  have hW0_eq : W 0 = A.indicator (fun ω ↦ (D - S 0 ω) ^ 2 - (D - d) ^ 2) := by
    ext ω; by_cases hω : ω ∈ A <;> simp [W, greenbergZ, hω]
  have hWn_eq : stoppedValue W (fun ω' ↦ (minStoppingTime T n ω' : ℕ∞)) =
      A.indicator (fun ω ↦ (D - S (minStoppingTime T n ω) ω) ^ 2 -
        Q * (minStoppingTime T n ω : ℝ) - (D - d) ^ 2) := by
    ext ω; by_cases hω : ω ∈ A
    · have hle : (minStoppingTime T n ω : ℕ∞) ≤ T ω := by
        rw [coe_minStoppingTime]; exact min_le_left _ _
      simp only [stoppedValue_minStoppingTime, W, greenbergZ, indicator_of_mem hω]
      rw [indicator_of_mem hle]
    · simp only [stoppedValue_minStoppingTime, W, indicator_of_notMem hω]
  rw [hW0_eq, integral_indicator (ℱ.le 0 _ hA), integral_sub hDS0 hc, hWn_eq,
    integral_indicator (ℱ.le 0 _ hA), integral_sub hsub_int hc,
    integral_sub hDS_min hm, integral_const_mul] at host
  rw [integral_sub hDS_min hDS0]; linarith

private lemma greenberg_stopping_core :
    (∀ᵐ ω ∂μ, T ω < ⊤) ∧ Integrable (fun ω ↦ (T ω : ℝ≥0∞).toReal) μ ∧
      (∀ {A : Set Ω}, MeasurableSet[ℱ 0] A →
        Q * ∫ ω in A, (T ω : ℝ≥0∞).toReal ∂μ ≤
          ∫ ω in A, ((D - S (T ω).toNat ω) ^ 2 - (D - S 0 ω) ^ 2) ∂μ) := by
  have hfin : ∫⁻ ω, (T ω : ℝ≥0∞) ∂μ ≠ ⊤ := by
    have hsup : ∫⁻ ω, (T ω : ℝ≥0∞) ∂μ ≤ ENNReal.ofReal ((D - d) ^ 2 * μ.real Set.univ / Q) := by
      rw [lintegral_stoppingTime_eq_iSup hT]
      refine iSup_le fun n ↦ ENNReal.ofReal_le_ofReal ((le_div_iff₀' hQ).mpr ?_)
      have htr := greenberg_stopping_setIntegral_trunc hQ hS_adp hS_L2 hT hS_bnd hdrift hvar
        MeasurableSet.univ n
      rw [Measure.restrict_univ] at htr
      have hmono := integral_mono ((greenberg_integrable_sq_min (μ := μ) hS_adp hT hS_bnd n).sub
        (greenberg_integrable_sq_zero (μ := μ) hS_adp hT hS_bnd))
        (integrable_const ((D - d) ^ 2)) fun ω ↦ by
          dsimp only [Pi.sub_apply]; have ⟨_, _⟩ := hS_bnd n ω
          have hsq : (D - S (minStoppingTime T n ω) ω) ^ 2 ≤ (D - d) ^ 2 :=
            sq_le_sq' (by linarith) (by linarith)
          linarith [sq_nonneg (D - S 0 ω)]
      simp only [integral_const, smul_eq_mul, mul_comm (μ.real Set.univ)] at hmono
      exact htr.trans hmono
    exact (hsup.trans_lt ENNReal.ofReal_lt_top).ne
  have hae : ∀ᵐ ω ∂μ, T ω < ⊤ :=
    (ae_lt_top (measurable_toENNReal_stoppingTime hT) hfin).mono fun _ hω ↦
      ENat.toENNReal_lt_top.mp hω
  have hT_int : Integrable (fun ω ↦ (T ω : ℝ≥0∞).toReal) μ := by
    refine ⟨(measurable_toENNReal_stoppingTime hT).ennreal_toReal.aestronglyMeasurable, ?_⟩
    have heq : (∫⁻ ω, ‖(T ω : ℝ≥0∞).toReal‖ₑ ∂μ) = ∫⁻ ω, (T ω : ℝ≥0∞) ∂μ :=
      lintegral_congr_ae (hae.mono fun ω hω ↦ by dsimp only; rw [
        Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (ENat.toENNReal_lt_top.mpr hω).ne])
    rw [HasFiniteIntegral, heq]; exact lt_top_iff_ne_top.mpr hfin
  refine ⟨hae, hT_int, fun {A} hA ↦ ?_⟩
  have haeA := ae_restrict_of_ae (s := A) hae
  have hmin_eq : ∀ {k : ℕ} {ω : Ω}, T ω = (k : ℕ∞) → ∀ n ≥ k, minStoppingTime T n ω = k :=
    fun {k ω} hk n hn ↦ by
      rw [minStoppingTime_of_le (hk ▸ ENat.natCast_le_natCast.mpr hn), hk, ENat.toNat_natCast]
  have htend_lhs : Tendsto (fun n : ℕ ↦ Q * ∫ ω in A, (minStoppingTime T n ω : ℝ) ∂μ)
      atTop (𝓝 (Q * ∫ ω in A, (T ω : ℝ≥0∞).toReal ∂μ)) := by
    refine Tendsto.const_mul Q (tendsto_integral_of_dominated_convergence
      (fun ω ↦ (T ω : ℝ≥0∞).toReal)
      (fun n ↦ (integrable_minStoppingTime hT n).aestronglyMeasurable) hT_int.restrict
      (fun n ↦ haeA.mono fun ω hω ↦ ?_) (haeA.mono fun ω hω ↦ ?_))
    · lift T ω to ℕ using hω.ne with k hk
      have h1 : (minStoppingTime T n ω : ℕ∞) ≤ (k : ℕ∞) := by
        rw [coe_minStoppingTime, ← hk]; exact min_le_left _ _
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      simpa using (Nat.cast_le (α := ℝ)).mpr (by exact_mod_cast h1 : minStoppingTime T n ω ≤ k)
    · lift T ω to ℕ using hω.ne with k hk
      exact tendsto_atTop_of_eventually_const (i₀ := k) fun n hn ↦ by simp [hmin_eq hk.symm n hn]
  have htend_rhs : Tendsto (fun n : ℕ ↦
        ∫ ω in A, ((D - S (minStoppingTime T n ω) ω) ^ 2 - (D - S 0 ω) ^ 2) ∂μ)
      atTop (𝓝 (∫ ω in A, ((D - S (T ω).toNat ω) ^ 2 - (D - S 0 ω) ^ 2) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * (D - d) ^ 2)
      (fun n ↦ ((greenberg_integrable_sq_min hS_adp hT hS_bnd n).sub
        (greenberg_integrable_sq_zero hS_adp hT hS_bnd)).aestronglyMeasurable)
      (integrable_const _) (fun n ↦ Eventually.of_forall fun ω ↦ ?_) (haeA.mono fun ω hω ↦ ?_)
    · have ⟨_, _⟩ := hS_bnd n ω
      have ⟨_, _⟩ : d ≤ S 0 ω ∧ S 0 ω ≤ D := by simpa only [minStoppingTime_zero] using hS_bnd 0 ω
      have hsq1 : (D - S (minStoppingTime T n ω) ω) ^ 2 ≤ (D - d) ^ 2 :=
        sq_le_sq' (by linarith) (by linarith)
      have hsq0 : (D - S 0 ω) ^ 2 ≤ (D - d) ^ 2 := sq_le_sq' (by linarith) (by linarith)
      rw [Real.norm_eq_abs]; exact abs_le.mpr
        ⟨by linarith [sq_nonneg (D - S (minStoppingTime T n ω) ω)],
         by linarith [sq_nonneg (D - S 0 ω)]⟩
    · lift T ω to ℕ using hω.ne with k hk
      exact tendsto_atTop_of_eventually_const (i₀ := k) fun n hn ↦ by simp [hmin_eq hk.symm n hn]
  exact le_of_tendsto_of_tendsto' htend_lhs htend_rhs
    (greenberg_stopping_setIntegral_trunc hQ hS_adp hS_L2 hT hS_bnd hdrift hvar hA)

end GreenbergPriv

/-- Almost-sure finiteness of the stopping time in Greenberg's theorem
(`lemma:greenberg_stopping`). -/
theorem greenberg_stopping_ae_lt_top {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {ℱ : Filtration ℕ m0} {d D Q : ℝ} (hQ : 0 < Q)
    {S : ℕ → Ω → ℝ} (hS_adp : StronglyAdapted ℱ S) (hS_L2 : ∀ t, MemLp (S t) 2 μ)
    {T : Ω → ℕ∞} (hT : IsStoppingTime ℱ T)
    (hS_bnd : ∀ t ω, d ≤ S (minStoppingTime T t ω) ω ∧ S (minStoppingTime T t ω) ω ≤ D)
    (hdrift : ∀ t : ℕ, (fun ω ↦ μ[S (t + 1) | ℱ t] ω *
        {ω' | (t : ℕ∞) < T ω'}.indicator (fun _ ↦ (1 : ℝ)) ω) ≤ᵐ[μ]
      fun ω ↦ S t ω * {ω' | (t : ℕ∞) < T ω'}.indicator (fun _ ↦ (1 : ℝ)) ω)
    (hvar : ∀ t : ℕ, (fun ω ↦ Q * {ω' | (t : ℕ∞) < T ω'}.indicator (fun _ ↦ (1 : ℝ)) ω) ≤ᵐ[μ]
      fun ω ↦ μ[fun ω' ↦ (S (t + 1) ω' - S t ω') ^ 2 | ℱ t] ω *
        {ω' | (t : ℕ∞) < T ω'}.indicator (fun _ ↦ (1 : ℝ)) ω) :
    ∀ᵐ ω ∂μ, T ω < ⊤ :=
  (greenberg_stopping_core hQ hS_adp hS_L2 hT hS_bnd hdrift hvar).1

/-- Integrability of `(T ω : ℝ≥0∞).toReal` under the hypotheses of `lemma:greenberg_stopping`. -/
theorem greenberg_stopping_integrable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {ℱ : Filtration ℕ m0} {d D Q : ℝ} (hQ : 0 < Q)
    {S : ℕ → Ω → ℝ} (hS_adp : StronglyAdapted ℱ S) (hS_L2 : ∀ t, MemLp (S t) 2 μ)
    {T : Ω → ℕ∞} (hT : IsStoppingTime ℱ T)
    (hS_bnd : ∀ t ω, d ≤ S (minStoppingTime T t ω) ω ∧ S (minStoppingTime T t ω) ω ≤ D)
    (hdrift : ∀ t : ℕ, (fun ω ↦ μ[S (t + 1) | ℱ t] ω *
        {ω' | (t : ℕ∞) < T ω'}.indicator (fun _ ↦ (1 : ℝ)) ω) ≤ᵐ[μ]
      fun ω ↦ S t ω * {ω' | (t : ℕ∞) < T ω'}.indicator (fun _ ↦ (1 : ℝ)) ω)
    (hvar : ∀ t : ℕ, (fun ω ↦ Q * {ω' | (t : ℕ∞) < T ω'}.indicator (fun _ ↦ (1 : ℝ)) ω) ≤ᵐ[μ]
      fun ω ↦ μ[fun ω' ↦ (S (t + 1) ω' - S t ω') ^ 2 | ℱ t] ω *
        {ω' | (t : ℕ∞) < T ω'}.indicator (fun _ ↦ (1 : ℝ)) ω) :
    Integrable (fun ω ↦ (T ω : ℝ≥0∞).toReal) μ :=
  (greenberg_stopping_core hQ hS_adp hS_L2 hT hS_bnd hdrift hvar).2.1

/-- Unconditional expectation bound in Greenberg's stopping-time theorem
(`lemma:greenberg_stopping`, `appendix.tex:65-83`):
`Q * E[T] ≤ E[(D - S_T)^2 - (D - S_0)^2]`. -/
theorem greenberg_stopping_integral_le {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {ℱ : Filtration ℕ m0} {d D Q : ℝ} (hQ : 0 < Q)
    {S : ℕ → Ω → ℝ} (hS_adp : StronglyAdapted ℱ S) (hS_L2 : ∀ t, MemLp (S t) 2 μ)
    {T : Ω → ℕ∞} (hT : IsStoppingTime ℱ T)
    (hS_bnd : ∀ t ω, d ≤ S (minStoppingTime T t ω) ω ∧ S (minStoppingTime T t ω) ω ≤ D)
    (hdrift : ∀ t : ℕ, (fun ω ↦ μ[S (t + 1) | ℱ t] ω *
        {ω' | (t : ℕ∞) < T ω'}.indicator (fun _ ↦ (1 : ℝ)) ω) ≤ᵐ[μ]
      fun ω ↦ S t ω * {ω' | (t : ℕ∞) < T ω'}.indicator (fun _ ↦ (1 : ℝ)) ω)
    (hvar : ∀ t : ℕ, (fun ω ↦ Q * {ω' | (t : ℕ∞) < T ω'}.indicator (fun _ ↦ (1 : ℝ)) ω) ≤ᵐ[μ]
      fun ω ↦ μ[fun ω' ↦ (S (t + 1) ω' - S t ω') ^ 2 | ℱ t] ω *
        {ω' | (t : ℕ∞) < T ω'}.indicator (fun _ ↦ (1 : ℝ)) ω) :
    Q * ∫ ω, (T ω : ℝ≥0∞).toReal ∂μ ≤
      ∫ ω, ((D - S (T ω).toNat ω) ^ 2 - (D - S 0 ω) ^ 2) ∂μ := by
  simpa only [Measure.restrict_univ] using
    (greenberg_stopping_core hQ hS_adp hS_L2 hT hS_bnd hdrift hvar).2.2 MeasurableSet.univ

/-- Greenberg's stopping-time theorem (`lemma:greenberg_stopping`, `appendix.tex:65-83`):
`E[T | ℱ_0] ≤ (E[(D - S_T)^2 | ℱ_0] - (D - S_0)^2) / Q` almost surely. -/
theorem greenberg_stopping {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {ℱ : Filtration ℕ m0} {d D Q : ℝ} (hQ : 0 < Q)
    {S : ℕ → Ω → ℝ} (hS_adp : StronglyAdapted ℱ S) (hS_L2 : ∀ t, MemLp (S t) 2 μ)
    {T : Ω → ℕ∞} (hT : IsStoppingTime ℱ T)
    (hS_bnd : ∀ t ω, d ≤ S (minStoppingTime T t ω) ω ∧ S (minStoppingTime T t ω) ω ≤ D)
    (hdrift : ∀ t : ℕ, (fun ω ↦ μ[S (t + 1) | ℱ t] ω *
        {ω' | (t : ℕ∞) < T ω'}.indicator (fun _ ↦ (1 : ℝ)) ω) ≤ᵐ[μ]
      fun ω ↦ S t ω * {ω' | (t : ℕ∞) < T ω'}.indicator (fun _ ↦ (1 : ℝ)) ω)
    (hvar : ∀ t : ℕ, (fun ω ↦ Q * {ω' | (t : ℕ∞) < T ω'}.indicator (fun _ ↦ (1 : ℝ)) ω) ≤ᵐ[μ]
      fun ω ↦ μ[fun ω' ↦ (S (t + 1) ω' - S t ω') ^ 2 | ℱ t] ω *
        {ω' | (t : ℕ∞) < T ω'}.indicator (fun _ ↦ (1 : ℝ)) ω) :
    μ[fun ω ↦ (T ω : ℝ≥0∞).toReal | ℱ 0] ≤ᵐ[μ]
      fun ω ↦ (μ[fun ω' ↦ (D - S (T ω').toNat ω') ^ 2 | ℱ 0] ω - (D - S 0 ω) ^ 2) / Q := by
  obtain ⟨_, hT_int, hset_le⟩ := greenberg_stopping_core hQ hS_adp hS_L2 hT hS_bnd hdrift hvar
  have hST_int : Integrable (fun ω ↦ (D - S (T ω).toNat ω) ^ 2) μ :=
    Integrable.of_bound ((stronglyMeasurable_const.sub (stronglyMeasurable_nat_indexed
      (fun k ↦ (hS_adp k).mono (ℱ.le k)) (measurable_stoppingTime_toNat hT))).pow
      2).aestronglyMeasurable ((D - d) ^ 2) (Eventually.of_forall fun ω ↦ by
        have ⟨_, _⟩ : d ≤ S (T ω).toNat ω ∧ S (T ω).toNat ω ≤ D := by
          cases h : T ω with
          | top => simpa only [ENat.toNat_top, minStoppingTime_zero] using hS_bnd 0 ω
          | coe k =>
            simpa only [ENat.toNat_natCast, minStoppingTime_of_ge h.symm.le] using hS_bnd k ω
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact sq_le_sq' (by linarith) (by linarith))
  have hS0_int := greenberg_integrable_sq_zero (μ := μ) hS_adp hT hS_bnd
  let lhs := μ[fun ω ↦ (T ω : ℝ≥0∞).toReal | ℱ 0]
  let rhs := fun ω ↦ (μ[fun ω' ↦ (D - S (T ω').toNat ω') ^ 2 | ℱ 0] ω - (D - S 0 ω) ^ 2) / Q
  have hrhs_sm : StronglyMeasurable[ℱ 0] rhs := by
    simp only [rhs, div_eq_mul_inv]
    exact ((stronglyMeasurable_condExp (m := ℱ 0)).sub
      ((stronglyMeasurable_const.sub (hS_adp 0)).pow 2)).mul_const Q⁻¹
  have hlhs_int : Integrable lhs μ := integrable_condExp
  have hrhs_int : Integrable rhs μ := (integrable_condExp.sub hS0_int).div_const Q
  have hset : ∀ A : Set Ω, MeasurableSet[ℱ 0] A → ∫ ω in A, lhs ω ∂μ ≤ ∫ ω in A, rhs ω ∂μ := by
    intro A hA; rw [setIntegral_condExp (ℱ.le 0) hT_int hA]; simp only [rhs, integral_div]
    rw [integral_sub integrable_condExp.integrableOn hS0_int.integrableOn,
      setIntegral_condExp (ℱ.le 0) hST_int hA,
      ← integral_sub hST_int.integrableOn hS0_int.integrableOn]
    exact (le_div_iff₀' hQ).mpr (hset_le hA)
  let bad : Set Ω := {ω | rhs ω < lhs ω}
  have hbad_F0 : MeasurableSet[ℱ 0] bad := by
    rw [show bad = {ω | 0 < lhs ω - rhs ω} by ext ω; simp [bad, sub_pos]]
    exact (stronglyMeasurable_condExp.sub hrhs_sm).measurable measurableSet_Ioi
  have hnn : ∀ᵐ ω ∂(μ.restrict bad), 0 ≤ (lhs - rhs) ω :=
    (ae_restrict_iff' (ℱ.le 0 _ hbad_F0)).mpr (Eventually.of_forall fun _ hω ↦ sub_nonneg.mpr hω.le)
  have hzero : ∫ ω in bad, (lhs ω - rhs ω) ∂μ = 0 := le_antisymm (by
    rw [integral_sub hlhs_int.integrableOn hrhs_int.integrableOn]; linarith [hset bad hbad_F0])
    (integral_nonneg_of_ae hnn)
  filter_upwards [(ae_restrict_iff' (ℱ.le 0 _ hbad_F0)).mp
    ((integral_eq_zero_iff_of_nonneg_ae hnn (hlhs_int.sub hrhs_int).integrableOn).mp hzero)]
    with ω hω; by_contra hlt; exact hlt (sub_eq_zero.mp (hω (not_le.mp hlt))).le

end GreenbergStopping

/-! ### 2. Filtration-to-Events Reduction (`rem:filtrations_to_events`) -/

section FiltrationsToEvents

private lemma measurable_eq_on_comap {Ω α : Type*} [MeasurableSpace α] {f : Ω → α} {g : Ω → ℝ}
    (hg : StronglyMeasurable[MeasurableSpace.comap f inferInstance] g)
    {ω₁ ω₂ : Ω} (h : f ω₁ = f ω₂) : g ω₁ = g ω₂ := by
  rcases hg.measurable (measurableSet_singleton (g ω₁)) with ⟨B, _, hB⟩
  exact ((Set.ext_iff.mp hB ω₂).mp (by
    simpa only [mem_preimage, h] using (hB.symm ▸ rfl : ω₁ ∈ f ⁻¹' B))).symm

private lemma condExp_comap_ae_eq_cond_integral {Ω : Type*} {m0 : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → ℝ} (hX : Measurable X)
    {Z : Ω → ℝ} (hZ : Integrable Z P) {y : ℝ} (hy : 0 < P {ω | X ω = y}) :
    ∀ ω ∈ {ω' | X ω' = y},
      P[Z | MeasurableSpace.comap X inferInstance] ω = ∫ ω', Z ω' ∂(P[| {ω' | X ω' = y}]) := by
  let Ey : Set Ω := {ω | X ω = y}; have hmX := hX.comap_le
  have hEy_mX : @MeasurableSet Ω (MeasurableSpace.comap X inferInstance) Ey :=
    ⟨{y}, measurableSet_singleton y, rfl⟩
  have hEy_m0 : @MeasurableSet Ω m0 Ey := hmX _ hEy_mX
  obtain ⟨ω₀, hω₀⟩ := nonempty_of_measure_ne_zero hy.ne'
  have hg_const : ∀ ω ∈ Ey, P[Z | MeasurableSpace.comap X inferInstance] ω =
      P[Z | MeasurableSpace.comap X inferInstance] ω₀ := fun ω hω ↦
    measurable_eq_on_comap stronglyMeasurable_condExp (hω.trans hω₀.symm)
  have hint_eq : ∫ ω in Ey, Z ω ∂P =
      P.real Ey * P[Z | MeasurableSpace.comap X inferInstance] ω₀ := by
    rw [← setIntegral_condExp hmX hZ hEy_mX, setIntegral_congr_fun hEy_m0 hg_const]
    simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply,
      Set.univ_inter, smul_eq_mul]
  have hcond_meas : P[| Ey] = (P Ey)⁻¹ • P.restrict Ey := Measure.ext fun t _ ↦ by
    rw [cond_apply hEy_m0, smul_apply, Measure.restrict_apply' hEy_m0, Set.inter_comm, smul_eq_mul]
  intro ω hω; rw [hg_const ω hω, hcond_meas, integral_smul_measure]
  simp only [Measure.real, hint_eq, smul_eq_mul, ENNReal.toReal_inv]
  rw [← mul_assoc, inv_mul_cancel₀ (ENNReal.toReal_pos hy.ne' (measure_ne_top P Ey)).ne', one_mul]

private lemma ae_mem_pos_of_countable {Ω α : Type*} {m0 : MeasurableSpace Ω}
    {P : Measure Ω} (X : Ω → α) (hX_cnt : Set.Countable (Set.range X)) (A : Set Ω) :
    ∀ᵐ ω ∂P, ω ∈ A → 0 < P {ω' | X ω' = X ω ∧ ω' ∈ A} := by
  let S_null : Set α := {y ∈ Set.range X | P {ω | X ω = y ∧ ω ∈ A} = 0}
  have hae_not : ∀ᵐ ω ∂P, ω ∉ ⋃ y ∈ S_null, {ω' | X ω' = y ∧ ω' ∈ A} := by
    rw [ae_iff]; simp only [not_not, Set.ofPred_mem_eq]
    exact (measure_biUnion_null_iff (hX_cnt.mono (sep_subset _ _))).mpr fun _ hy ↦ hy.2
  filter_upwards [hae_not] with ω hnot hωA
  by_contra hy0
  exact hnot (mem_biUnion ⟨⟨ω, rfl⟩, le_antisymm (not_lt.mp hy0) bot_le⟩ ⟨rfl, hωA⟩)

private lemma ae_indicator_le_iff_of_countable {Ω α : Type*} {m0 : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → α} (hX_cnt : Set.Countable (Set.range X))
    {A : Set Ω} {g : α → ℝ} {δ : ℝ} :
    (∀ y : α, 0 < P {ω | X ω = y ∧ ω ∈ A} → g y ≤ δ) ↔
      A.indicator (fun ω ↦ g (X ω)) ≤ᵐ[P] A.indicator (fun _ ↦ δ) := by
  refine ⟨fun h_ev ↦ ?_, fun hle y hy ↦ ?_⟩
  · filter_upwards [ae_mem_pos_of_countable X hX_cnt A] with ω hpos
    by_cases hωA : ω ∈ A <;> simp [hωA, fun h ↦ h_ev (X ω) (hpos h)]
  · by_contra hall
    have hnull_ae : ∀ᵐ ω ∂P, ¬(X ω = y ∧ ω ∈ A) := hle.mono fun ω hleω hω ↦ by
      simp only [indicator_of_mem hω.2, hω.1] at hleω; exact hall hleω
    exact hy.ne' (by simpa only [not_not] using ae_iff.mp hnull_ae)

private lemma mul_indicator_one_eq {Ω : Type*} (A : Set Ω) (f : Ω → ℝ) :
    (fun ω ↦ f ω * A.indicator (fun _ ↦ (1 : ℝ)) ω) = A.indicator f := by
  ext ω; by_cases hω : ω ∈ A <;> simp [hω]

private lemma integrable_pair_of_bounded {Ω S : Type*} {m0 : MeasurableSpace Ω}
    [MeasurableSpace S] [MeasurableSingletonClass S] [Countable S]
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ m0}
    {W : ℕ → Ω → S} {κ : Kernel S S} [IsMarkovKernel κ]
    (hW : IsMarkovChain ℱ W κ P) (t : ℕ) (h : S → S → ℝ) {C : ℝ} (hC : ∀ a b, ‖h a b‖ ≤ C) :
    Integrable (fun ω ↦ h (W t ω) (W (t + 1) ω)) P :=
  Integrable.of_bound ((measurable_of_countable (fun p : S × S ↦ h p.1 p.2)).comp
    ((hW.adapted.measurable (i := t)).prodMk
      (hW.adapted.measurable (i := t + 1)))).aestronglyMeasurable
    C (Eventually.of_forall fun ω ↦ hC (W t ω) (W (t + 1) ω))

/-- Equivalence between event-conditional drift on `{X_t = y}` (with positive-probability
guard) and `ℱ_t`-conditional drift (`rem:filtrations_to_events`, `appendix.tex:125-137`). -/
theorem filtrations_to_events {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {ℱ : Filtration ℕ m0} {X : ℕ → Ω → ℝ}
    (hX_adp : StronglyAdapted ℱ X) (t : ℕ) (hX_cnt : Set.Countable (Set.range (X t)))
    (hXt_int : Integrable (X t) P) (hXt1_int : Integrable (X (t + 1)) P)
    (hX_markov :
      P[fun ω ↦ X t ω - X (t + 1) ω | ℱ t] =ᵐ[P]
        P[fun ω ↦ X t ω - X (t + 1) ω | MeasurableSpace.comap (X t) inferInstance])
    {T : Ω → ℕ∞} (hT : IsStoppingTime ℱ T) (δ : ℝ) :
    (∀ y : ℝ, 0 < P {ω | X t ω = y ∧ (t : ℕ∞) < T ω} →
      ∫ ω, X t ω - X (t + 1) ω ∂(P[| {ω | X t ω = y}]) ≤ δ) ↔
    P[fun ω ↦ (X t ω - X (t + 1) ω) *
        {ω' | (t : ℕ∞) < T ω'}.indicator (fun _ ↦ (1 : ℝ)) ω | ℱ t] ≤ᵐ[P]
      fun ω ↦ δ * {ω' | (t : ℕ∞) < T ω'}.indicator (fun _ ↦ (1 : ℝ)) ω := by
  let D : Ω → ℝ := fun ω ↦ X t ω - X (t + 1) ω; let A : Set Ω := {ω | (t : ℕ∞) < T ω}
  have hD_int : Integrable D P := hXt_int.sub hXt1_int
  have hX_meas : Measurable (X t) := ((hX_adp t).mono (ℱ.le t)).measurable
  have hce_eq : P[A.indicator D | ℱ t] =ᵐ[P]
      A.indicator (P[D | MeasurableSpace.comap (X t) inferInstance]) := by
    refine (condExp_indicator hD_int (measurableSet_lt_stoppingTime hT t)).trans ?_
    filter_upwards [hX_markov] with ω hω
    by_cases hωA : ω ∈ A <;> simp [A, D, hωA, hω]
  have hae_val : A.indicator (P[D | MeasurableSpace.comap (X t) inferInstance]) =ᵐ[P]
      A.indicator (fun ω ↦ ∫ ω', D ω' ∂(P[| {ω' | X t ω' = X t ω}])) := by
    filter_upwards [ae_mem_pos_of_countable (X t) hX_cnt A] with ω hpos
    by_cases hωA : ω ∈ A
    · simp only [indicator_of_mem hωA]
      exact condExp_comap_ae_eq_cond_integral hX_meas hD_int
        (lt_of_lt_of_le (hpos hωA) (measure_mono fun _ h ↦ h.1)) ω rfl
    · simp only [indicator_of_notMem hωA]
  rw [mul_indicator_one_eq, mul_indicator_one_eq]
  exact (ae_indicator_le_iff_of_countable (P := P) (A := A) (X := X t) hX_cnt
    (g := fun y ↦ ∫ ω, D ω ∂(P[| {ω | X t ω = y}])) (δ := δ)).trans
    ⟨fun h ↦ hce_eq.le.trans (hae_val.le.trans h),
      fun h ↦ hae_val.symm.le.trans (hce_eq.symm.le.trans h)⟩

/-- Conditional expectation of a bounded pair function `h (W t ω) (W (t + 1) ω)` of a countable
homogeneous Markov chain `W` relative to `ℱ t`. -/
theorem isMarkovChain_condExp_pair {Ω S : Type*} {m0 : MeasurableSpace Ω}
    [MeasurableSpace S] [MeasurableSingletonClass S] [Countable S]
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ m0}
    {W : ℕ → Ω → S} {κ : Kernel S S} [IsMarkovKernel κ]
    (hW : IsMarkovChain ℱ W κ P) (t : ℕ) (h : S → S → ℝ) {C : ℝ} (hC : ∀ a b, ‖h a b‖ ≤ C) :
    P[fun ω ↦ h (W t ω) (W (t + 1) ω) | ℱ t] =ᵐ[P] fun ω ↦ ∫ z, h (W t ω) z ∂κ (W t ω) := by
  have hint := integrable_pair_of_bounded hW t h hC
  have hpiece : ∀ y : S, ∀ᵐ ω ∂P, ω ∈ {ω' | W t ω' = y} →
      P[fun ω' ↦ h (W t ω') (W (t + 1) ω') | ℱ t] ω = ∫ z, h (W t ω) z ∂κ (W t ω) := fun y ↦ by
    let Ey : Set Ω := {ω | W t ω = y}
    have hEy_Ft : MeasurableSet[ℱ t] Ey := (hW.adapted t) (measurableSet_singleton y)
    have heq : Ey.indicator (fun ω ↦ h (W t ω) (W (t + 1) ω)) =
        Ey.indicator (fun ω ↦ h y (W (t + 1) ω)) := by
      ext ω; by_cases hω : ω ∈ Ey
      · have hω' : W t ω = y := hω; simp [hω, hω']
      · simp [hω]
    have hint_y : Integrable (fun ω ↦ h y (W (t + 1) ω)) P :=
      Integrable.of_bound ((measurable_of_countable (h y)).comp
        (hW.adapted.measurable (i := t + 1))).aestronglyMeasurable
        C (Eventually.of_forall fun ω ↦ hC y (W (t + 1) ω))
    have h1 := condExp_indicator hint hEy_Ft; rw [heq] at h1
    filter_upwards [h1, condExp_indicator hint_y hEy_Ft,
      hW.condExp_eq t (h y) (measurable_of_countable _) ⟨C, hC y⟩] with ω h1ω h2ω h3ω hω
    have hω_Ey : ω ∈ Ey := hω; have hω' : W t ω = y := hω
    have hind : Ey.indicator (P[fun ω' ↦ h (W t ω') (W (t + 1) ω') | ℱ t]) ω =
        Ey.indicator (P[fun ω' ↦ h y (W (t + 1) ω') | ℱ t]) ω := by rw [← h1ω, h2ω]
    simp only [indicator_of_mem hω_Ey] at hind; rw [hind, h3ω, hω']
  filter_upwards [ae_all_iff.mpr hpiece] with ω hω using hω (W t ω) rfl

/-- Pointwise-to-filtration inequality for bounded pair functions `h (W t ω) (W (t + 1) ω)` of a
countable homogeneous Markov chain `W` stopped at `T`. -/
theorem isMarkovChain_condExp_indicator_le_iff {Ω S : Type*} {m0 : MeasurableSpace Ω}
    [MeasurableSpace S] [MeasurableSingletonClass S] [Countable S]
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ m0}
    {W : ℕ → Ω → S} {κ : Kernel S S} [IsMarkovKernel κ]
    (hW : IsMarkovChain ℱ W κ P) {T : Ω → ℕ∞} (hT : IsStoppingTime ℱ T)
    (t : ℕ) (h : S → S → ℝ) {C : ℝ} (hC : ∀ a b, ‖h a b‖ ≤ C) (δ : ℝ) :
    (∀ y : S, 0 < P {ω | W t ω = y ∧ (t : ℕ∞) < T ω} → ∫ z, h y z ∂κ y ≤ δ) ↔
    P[fun ω ↦ h (W t ω) (W (t + 1) ω) *
        {ω' | (t : ℕ∞) < T ω'}.indicator (fun _ ↦ (1 : ℝ)) ω | ℱ t] ≤ᵐ[P]
      fun ω ↦ δ * {ω' | (t : ℕ∞) < T ω'}.indicator (fun _ ↦ (1 : ℝ)) ω := by
  let A : Set Ω := {ω | (t : ℕ∞) < T ω}
  have hce_eq : P[A.indicator (fun ω ↦ h (W t ω) (W (t + 1) ω)) | ℱ t] =ᵐ[P]
      A.indicator (fun ω ↦ ∫ z, h (W t ω) z ∂κ (W t ω)) := by
    refine (condExp_indicator (integrable_pair_of_bounded hW t h hC)
      (measurableSet_lt_stoppingTime hT t)).trans ?_
    filter_upwards [isMarkovChain_condExp_pair hW t h hC] with ω hω
    by_cases hωA : ω ∈ A <;> simp [A, hωA, hω]
  rw [mul_indicator_one_eq, mul_indicator_one_eq]
  exact (ae_indicator_le_iff_of_countable (P := P) (A := A) (X := W t) (Set.to_countable _)
    (g := fun y ↦ ∫ z, h y z ∂κ y) (δ := δ)).trans
    ⟨fun hle ↦ hce_eq.le.trans hle, fun hle ↦ hce_eq.symm.le.trans hle⟩

end FiltrationsToEvents

/-! ### 3. Exponential Potential Coupling Mixing-Time Theorem (`lemma:exp_potential`) -/

section ExpPotential

/-- Concave transformed potential `τ(x) = 2 ln(2) x - 2 ln(2)` for `x < 1` and `ln x` for
`1 ≤ x` (`appendix.tex:181-188`). -/
noncomputable def tauPot (x : ℝ) : ℝ :=
  if x < 1 then 2 * Real.log 2 * x - 2 * Real.log 2 else Real.log x

lemma tauPot_def (x : ℝ) :
    tauPot x = if x < 1 then 2 * Real.log 2 * x - 2 * Real.log 2 else Real.log x := by rfl

@[simp]
lemma tauPot_zero : tauPot 0 = -2 * Real.log 2 := by
  rw [tauPot_def, ite_eq_left zero_lt_one]; ring

lemma tauPot_of_one_le {x : ℝ} (hx : 1 ≤ x) : tauPot x = Real.log x := by
  rw [tauPot_def, ite_eq_right (not_lt.mpr hx)]

lemma tauPot_bounds {x Dd : ℝ} (hx : x = 0 ∨ (1 ≤ x ∧ x ≤ Dd)) (hDd : 1 ≤ Dd) :
    -2 * Real.log 2 ≤ tauPot x ∧ tauPot x ≤ Real.log Dd := by
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  rcases hx with rfl | ⟨hx1, hx2⟩
  · rw [tauPot_zero]
    exact ⟨le_rfl, (by linarith : -2 * Real.log 2 ≤ 0).trans (Real.log_nonneg hDd)⟩
  · rw [tauPot_of_one_le hx1]
    exact ⟨(by linarith : -2 * Real.log 2 ≤ 0).trans (Real.log_nonneg hx1),
      Real.log_le_log (by linarith) hx2⟩

private lemma tauPot_sub_abs_le {x y Dd : ℝ}
    (hx : x = 0 ∨ (1 ≤ x ∧ x ≤ Dd)) (hy : y = 0 ∨ (1 ≤ y ∧ y ≤ Dd)) (hDd : 1 ≤ Dd) :
    |tauPot x - tauPot y| ≤ 2 * max (2 * Real.log 2) (Real.log Dd) := by
  have h1 := tauPot_bounds hx hDd; have h2 := tauPot_bounds hy hDd
  have := le_max_left (2 * Real.log 2) (Real.log Dd)
  have := le_max_right (2 * Real.log 2) (Real.log Dd)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma tauPot_le_tangent (x : ℝ) {x₀ : ℝ} (hx₀ : 1 ≤ x₀) :
    tauPot x ≤ Real.log x₀ + (x - x₀) / x₀ := by
  have hx0_pos : 0 < x₀ := by positivity
  by_cases h1 : 1 ≤ x
  · rw [tauPot_of_one_le h1]; have hx_pos : 0 < x := by linarith
    have hlog := Real.log_le_sub_one_of_pos (div_pos hx_pos hx0_pos)
    rw [Real.log_div hx_pos.ne' hx0_pos.ne'] at hlog
    have : x / x₀ - 1 = (x - x₀) / x₀ := by field_simp
    linarith
  · have hlt : x < 1 := not_le.mp h1; rw [tauPot_def, ite_eq_left hlt]
    have hlog2 : 1 ≤ 2 * Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlin : 2 * Real.log 2 * x - 2 * Real.log 2 ≤ x - 1 := by nlinarith
    have hinv := Real.log_le_sub_one_of_pos (one_div_pos.mpr hx0_pos)
    rw [one_div, Real.log_inv] at hinv
    have := mul_le_mul_of_nonneg_right hlt.le (sub_nonneg.mpr (inv_le_one_of_one_le₀ hx₀))
    have : x * x₀⁻¹ - 1 = (x - x₀) / x₀ := by field_simp
    linarith

private lemma scaled_range {S : Type*} {δ : S → S → ℝ} {d D : ℝ} (hd : 0 < d)
    (hδ_range : ∀ x y, δ x y = 0 ∨ (d ≤ δ x y ∧ δ x y ≤ D)) (a b : S) :
    δ a b / d = 0 ∨ (1 ≤ δ a b / d ∧ δ a b / d ≤ D / d) :=
  (hδ_range a b).elim (fun h0 ↦ Or.inl (by simp [h0]))
    fun ⟨h1, h2⟩ ↦ Or.inr ⟨(one_le_div hd).mpr h1, div_le_div_of_nonneg_right h2 hd.le⟩

private lemma hittingAfter_zero_gt_of_forall_notMem {Ω β : Type*} {u : ℕ → Ω → β}
    {s : Set β} {t : ℕ} {ω : Ω} (h : ∀ j ≤ t, u j ω ∉ s) : (t : ℕ∞) < hittingAfter u s 0 ω := by
  change (WithTop.some t : WithTop ℕ) < hittingAfter u s 0 ω
  rw [lt_iff_not_ge, hittingAfter_le_iff]; rintro ⟨j, ⟨_, hj⟩, hmem⟩; exact h j hj hmem

private lemma hittingAfter_zero_notMem_of_lt {Ω β : Type*} {u : ℕ → Ω → β}
    {s : Set β} {t : ℕ} {ω : Ω} (h : (t : ℕ∞) < hittingAfter u s 0 ω) : u t ω ∉ s := fun hmem ↦
  (not_le.mpr h) (hittingAfter_le_iff.mpr ⟨t, ⟨Nat.zero_le t, le_rfl⟩, hmem⟩)

section ExpPotPriv

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S] [Countable S]
  {C : Kernel (S × S) (S × S)} [IsMarkovKernel C] {δ : S → S → ℝ} {d D : ℝ}
  (hd : 0 < d) (hdD : d ≤ D) (hδ_range : ∀ x y, δ x y = 0 ∨ (d ≤ δ x y ∧ δ x y ≤ D))
  (hδ_zero : ∀ x y, δ x y = 0 ↔ x = y)

include hd hdD hδ_range hδ_zero

private lemma exp_potential_step_drift (hdrift : ∀ x y : S, ∫ p, δ p.1 p.2 ∂C (x, y) ≤ δ x y)
    {q : S × S} (hq : q.1 ≠ q.2) :
    ∫ z, (tauPot (δ z.1 z.2 / d) - tauPot (δ q.1 q.2 / d)) ∂C q ≤ 0 := by
  have hDd : 1 ≤ D / d := (one_le_div hd).mpr hdD; have hφ := scaled_range hd hδ_range
  have hq_pos : 1 ≤ δ q.1 q.2 / d := (hφ q.1 q.2).elim (fun h0 ↦
    absurd ((hδ_zero q.1 q.2).mp (div_eq_zero_iff.mp h0 |>.resolve_right hd.ne')) hq) And.left
  let x₀ := δ q.1 q.2 / d
  have hC_lt : ∀ z : S × S, 0 ≤ δ z.1 z.2 ∧ δ z.1 z.2 ≤ D := fun z ↦ (hδ_range z.1 z.2).elim
    (fun h0 ↦ ⟨h0.symm.le, h0.le.trans (hd.le.trans hdD)⟩) fun ⟨h1, h2⟩ ↦ ⟨hd.le.trans h1, h2⟩
  have hδ_int : Integrable (fun z : S × S ↦ δ z.1 z.2) (C q) :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable D
      (Eventually.of_forall fun z ↦ by rw [Real.norm_of_nonneg (hC_lt z).1]; exact (hC_lt z).2)
  have hτ_int : Integrable (fun z : S × S ↦ tauPot (δ z.1 z.2 / d) - tauPot x₀) (C q) :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable
      (2 * max (2 * Real.log 2) (Real.log (D / d))) (Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs]; exact tauPot_sub_abs_le (hφ z.1 z.2) (hφ q.1 q.2) hDd)
  have hmono := integral_mono hτ_int
    (((hδ_int.div_const d).sub (integrable_const x₀)).div_const x₀) fun z ↦ by
      dsimp only [Pi.sub_apply, x₀]
      have htan := tauPot_le_tangent (δ z.1 z.2 / d) hq_pos
      have hqeq : tauPot (δ q.1 q.2 / d) = Real.log (δ q.1 q.2 / d) := tauPot_of_one_le hq_pos
      linarith
  dsimp only [Pi.sub_apply] at hmono
  rw [integral_div, integral_sub (hδ_int.div_const d) (integrable_const x₀), integral_div,
    integral_const, probReal_univ, one_smul] at hmono
  have hnum : (∫ z, δ z.1 z.2 ∂C q) / d - x₀ ≤ 0 :=
    sub_nonpos.mpr (div_le_div_of_nonneg_right (by simpa using hdrift q.1 q.2) hd.le)
  exact hmono.trans (div_nonpos_of_nonpos_of_nonneg hnum (by linarith))

private lemma exp_potential_step_var {κ η : ℝ} (hη : 0 < η ∧ η < 1)
    (hjump : ∀ x y : S, x ≠ y → κ ≤ (C (x, y)).real {p | η * δ x y ≤ |δ p.1 p.2 - δ x y|})
    {q : S × S} (hq : q.1 ≠ q.2) :
    ∫ z, -((tauPot (δ z.1 z.2 / d) - tauPot (δ q.1 q.2 / d)) ^ 2) ∂C q ≤
      -((Real.log (1 + η)) ^ 2 * κ) := by
  have hDd : 1 ≤ D / d := (one_le_div hd).mpr hdD; have hφ := scaled_range hd hδ_range
  have hq_ge_d : d ≤ δ q.1 q.2 :=
    (hδ_range q.1 q.2).elim (fun h0 ↦ absurd ((hδ_zero q.1 q.2).mp h0) hq) And.left
  have hq_pos : 0 < δ q.1 q.2 := hd.trans_le hq_ge_d
  have hq_ge1 : 1 ≤ δ q.1 q.2 / d := (one_le_div hd).mpr hq_ge_d
  have hlog_η_pos : 0 < Real.log (1 + η) := Real.log_pos (by linarith)
  let B : Set (S × S) := {z | η * δ q.1 q.2 ≤ |δ z.1 z.2 - δ q.1 q.2|}
  have hB_le : ∀ z : S × S, B.indicator (fun _ ↦ (Real.log (1 + η)) ^ 2) z ≤
      (tauPot (δ z.1 z.2 / d) - tauPot (δ q.1 q.2 / d)) ^ 2 := fun z ↦ by
    by_cases hz : z ∈ B
    · rw [indicator_of_mem hz, tauPot_of_one_le hq_ge1]
      by_cases hzeq : z.1 = z.2
      · rw [(hδ_zero z.1 z.2).mpr hzeq, zero_div, tauPot_zero]
        have := Real.log_le_log (by linarith : 0 < 1 + η) (by linarith : 1 + η ≤ 2)
        have := Real.log_nonneg hq_ge1; have := Real.log_nonneg one_le_two
        have habs : Real.log (1 + η) ≤ |-2 * Real.log 2 - Real.log (δ q.1 q.2 / d)| := by
          rw [abs_of_nonpos (by linarith)]; linarith
        exact (pow_le_pow_left₀ hlog_η_pos.le habs 2).trans (by rw [sq_abs])
      · have hz_ge_d : d ≤ δ z.1 z.2 :=
          (hδ_range z.1 z.2).elim (fun h0 ↦ absurd ((hδ_zero z.1 z.2).mp h0) hzeq) And.left
        have hz_pos : 0 < δ z.1 z.2 := hd.trans_le hz_ge_d
        rw [tauPot_of_one_le ((one_le_div hd).mpr hz_ge_d),
          ← Real.log_div (div_pos hz_pos hd).ne' (div_pos hq_pos hd).ne',
          show (δ z.1 z.2 / d) / (δ q.1 q.2 / d) = δ z.1 z.2 / δ q.1 q.2 by field_simp [hd.ne']]
        have hzB : η * δ q.1 q.2 ≤ |δ z.1 z.2 - δ q.1 q.2| := hz
        rcases le_or_gt (δ q.1 q.2) (δ z.1 z.2) with hle | hlt
        · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hzB
          exact pow_le_pow_left₀ hlog_η_pos.le
            (Real.log_le_log (by linarith) ((le_div_iff₀ hq_pos).mpr (by linarith))) 2
        · rw [abs_of_neg (sub_neg.mpr hlt)] at hzB
          have h1mη : 0 < 1 - η := sub_pos.mpr hη.2
          have hlog1 : Real.log (δ z.1 z.2 / δ q.1 q.2) ≤ Real.log (1 - η) :=
            Real.log_le_log (div_pos hz_pos hq_pos) ((div_le_iff₀ hq_pos).mpr (by linarith))
          have hm : Real.log ((1 - η) * (1 + η)) ≤ 0 :=
            Real.log_nonpos (mul_pos h1mη (by linarith)).le (by nlinarith)
          rw [Real.log_mul h1mη.ne' (by linarith)] at hm
          simpa only [neg_sq] using pow_le_pow_left₀ hlog_η_pos.le
            (by linarith : Real.log (1 + η) ≤ -Real.log (δ z.1 z.2 / δ q.1 q.2)) 2
    · rw [indicator_of_notMem hz]; exact sq_nonneg _
  have hB_meas : MeasurableSet B := (Set.to_countable B).measurableSet
  have hsq_int : Integrable (fun z : S × S ↦
      (tauPot (δ z.1 z.2 / d) - tauPot (δ q.1 q.2 / d)) ^ 2) (C q) :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable
      ((2 * max (2 * Real.log 2) (Real.log (D / d))) ^ 2) (Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (tauPot_sub_abs_le (hφ z.1 z.2) (hφ q.1 q.2) hDd) 2)
  have hint_le := integral_mono ((integrable_const _).indicator hB_meas) hsq_int hB_le
  rw [integral_indicator hB_meas, setIntegral_const, smul_eq_mul, mul_comm] at hint_le
  have := mul_le_mul_of_nonneg_left (by simpa using hjump q.1 q.2 hq)
    (sq_nonneg (Real.log (1 + η)))
  rw [integral_neg]; linarith

end ExpPotPriv

/-- Expected meeting-time bound in the exponential-potential theorem (`appendix.tex:318-321`):
for any initial probability measure `ρ` on `S × S`, the hitting time `T` of the diagonal under
the coupled chain `markovChainLaw ρ C` is a.e. finite, integrable, and satisfies
`E[T] ≤ (ln(D/d) + 2 ln 2)^2 / (ln(1+η)^2 * κ)`. -/
theorem exp_potential_meetingTime_le {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] [Countable S]
    {C : Kernel (S × S) (S × S)} [IsMarkovKernel C]
    {δ : S → S → ℝ} {d D κ η : ℝ} (hd : 0 < d) (hdD : d ≤ D)
    (hδ_range : ∀ x y, δ x y = 0 ∨ (d ≤ δ x y ∧ δ x y ≤ D))
    (hδ_zero : ∀ x y, δ x y = 0 ↔ x = y)
    (hdrift : ∀ x y : S, ∫ p, δ p.1 p.2 ∂C (x, y) ≤ δ x y)
    (hκ : 0 < κ) (hη : 0 < η ∧ η < 1)
    (hjump : ∀ x y : S, x ≠ y → κ ≤ (C (x, y)).real {p | η * δ x y ≤ |δ p.1 p.2 - δ x y|})
    (ρ : Measure (S × S)) [IsProbabilityMeasure ρ] :
    let T : (ℕ → S × S) → ℕ∞ := hittingAfter (fun k (ω : ℕ → S × S) ↦ ω k) {q | q.1 = q.2} 0
    let μ := markovChainLaw ρ C
    (∀ᵐ ω ∂μ, T ω < ⊤) ∧ Integrable (fun ω ↦ (T ω : ℝ≥0∞).toReal) μ ∧
      ∫ ω, (T ω : ℝ≥0∞).toReal ∂μ ≤
        (Real.log (D / d) + 2 * Real.log 2) ^ 2 / ((Real.log (1 + η)) ^ 2 * κ) := by
  intro T μ
  let ℱ : Filtration ℕ inferInstance := Filtration.piLE (X := fun _ : ℕ ↦ S × S)
  let Sproc : ℕ → (ℕ → S × S) → ℝ := fun t ω ↦ tauPot (δ (ω t).1 (ω t).2 / d)
  let d' : ℝ := -2 * Real.log 2; let D' : ℝ := Real.log (D / d)
  let Q : ℝ := (Real.log (1 + η)) ^ 2 * κ; let M : ℝ := max (2 * Real.log 2) (Real.log (D / d))
  have hQ : 0 < Q := mul_pos (sq_pos_of_pos (Real.log_pos (by linarith))) hκ
  have hDd : 1 ≤ D / d := (one_le_div hd).mpr hdD; have hφ := scaled_range hd hδ_range
  have hS_adp : StronglyAdapted ℱ Sproc := fun t ↦ ((measurable_of_countable fun p : S × S ↦
    tauPot (δ p.1 p.2 / d)).comp (Filtration.adapted_piLE t)).stronglyMeasurable
  have hS_bnd : ∀ t ω, d' ≤ Sproc (minStoppingTime T t ω) ω ∧
      Sproc (minStoppingTime T t ω) ω ≤ D' := fun t ω ↦
    tauPot_bounds (hφ (ω (minStoppingTime T t ω)).1 (ω (minStoppingTime T t ω)).2) hDd
  have hS_L2 : ∀ t, MemLp (Sproc t) 2 μ := fun t ↦ MemLp.of_bound
    ((hS_adp t).mono (ℱ.le t)).aestronglyMeasurable M (Eventually.of_forall fun ω ↦ by
      have hb := tauPot_bounds (hφ (ω t).1 (ω t).2) hDd; rw [Real.norm_eq_abs]; exact abs_le.mpr
        ⟨by linarith [le_max_left (2 * Real.log 2) (Real.log (D / d))],
         by linarith [le_max_right (2 * Real.log 2) (Real.log (D / d))]⟩)
  have hT_stop : IsStoppingTime ℱ T :=
    Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0) (Set.to_countable _).measurableSet
  have hW : IsMarkovChain ℱ (fun t (ω : ℕ → S × S) ↦ ω t) C μ := isMarkovChain_markovChainLaw ρ C
  have hpos_ne : ∀ t (y : S × S), 0 < μ {ω | ω t = y ∧ (t : ℕ∞) < T ω} → y.1 ≠ y.2 := by
    rintro t y hy; obtain ⟨ω, hωy, hωT⟩ := nonempty_of_measure_ne_zero hy.ne'
    exact hωy ▸ hittingAfter_zero_notMem_of_lt hωT
  have hdrift_S : ∀ t : ℕ, (fun ω ↦ μ[Sproc (t + 1) | ℱ t] ω *
      {ω' | (t : ℕ∞) < T ω'}.indicator (fun _ ↦ (1 : ℝ)) ω) ≤ᵐ[μ]
      fun ω ↦ Sproc t ω * {ω' | (t : ℕ∞) < T ω'}.indicator (fun _ ↦ (1 : ℝ)) ω := fun t ↦ by
    have hpair := (isMarkovChain_condExp_indicator_le_iff hW hT_stop t
      (fun a b ↦ tauPot (δ b.1 b.2 / d) - tauPot (δ a.1 a.2 / d)) (C := 2 * M)
      (fun a b ↦ by rw [Real.norm_eq_abs]; exact tauPot_sub_abs_le (hφ b.1 b.2) (hφ a.1 a.2) hDd)
      0).mp (fun y hy ↦ exp_potential_step_drift hd hdD hδ_range hδ_zero hdrift (hpos_ne t y hy))
    have hA_Ft := measurableSet_lt_stoppingTime hT_stop t
    have hS1_int := (hS_L2 (t + 1)).integrable one_le_two
    have hS0_int := (hS_L2 t).integrable one_le_two; simp only [zero_mul] at hpair
    rw [show (fun ω ↦ (Sproc (t + 1) ω - Sproc t ω) *
          {ω' | (t : ℕ∞) < T ω'}.indicator (fun _ ↦ (1 : ℝ)) ω) =
        {ω' | (t : ℕ∞) < T ω'}.indicator (Sproc (t + 1)) -
          {ω' | (t : ℕ∞) < T ω'}.indicator (Sproc t) by
      ext ω; by_cases hω : (t : ℕ∞) < T ω <;> simp [Sproc, hω]] at hpair
    filter_upwards [hpair, condExp_sub (hS1_int.indicator (ℱ.le t _ hA_Ft))
        (hS0_int.indicator (ℱ.le t _ hA_Ft)) (ℱ t), condExp_indicator hS1_int hA_Ft,
      (condExp_of_stronglyMeasurable (ℱ.le t) ((hS_adp t).indicator hA_Ft)
        (hS0_int.indicator (ℱ.le t _ hA_Ft))).eventuallyEq] with ω hp hsub h1 hce0
    simp only [Pi.sub_apply] at hsub hce0; rw [hsub, h1, hce0] at hp
    by_cases hω : (t : ℕ∞) < T ω
    · simp only [indicator_of_mem (show ω ∈ {ω' | (t : ℕ∞) < T ω'} from hω), mul_one] at hp ⊢
      linarith
    · simp only [indicator_of_notMem (show ω ∉ {ω' | (t : ℕ∞) < T ω'} from hω), mul_zero, le_rfl]
  have hvar_S : ∀ t : ℕ, (fun ω ↦ Q * {ω' | (t : ℕ∞) < T ω'}.indicator (fun _ ↦ (1 : ℝ)) ω) ≤ᵐ[μ]
      fun ω ↦ μ[fun ω' ↦ (Sproc (t + 1) ω' - Sproc t ω') ^ 2 | ℱ t] ω *
        {ω' | (t : ℕ∞) < T ω'}.indicator (fun _ ↦ (1 : ℝ)) ω := fun t ↦ by
    have hpair := (isMarkovChain_condExp_indicator_le_iff hW hT_stop t
      (fun a b ↦ -((tauPot (δ b.1 b.2 / d) - tauPot (δ a.1 a.2 / d)) ^ 2)) (C := (2 * M) ^ 2)
      (fun a b ↦ by rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (sq_nonneg _), ← sq_abs]
                    exact pow_le_pow_left₀ (abs_nonneg _)
                      (tauPot_sub_abs_le (hφ b.1 b.2) (hφ a.1 a.2) hDd) 2) (-Q)).mp
      (fun y hy ↦ exp_potential_step_var hd hdD hδ_range hδ_zero hη hjump (hpos_ne t y hy))
    rw [show (fun ω ↦ -((Sproc (t + 1) ω - Sproc t ω) ^ 2) *
          {ω' | (t : ℕ∞) < T ω'}.indicator (fun _ ↦ (1 : ℝ)) ω) =
        -(fun ω ↦ (Sproc (t + 1) ω - Sproc t ω) ^ 2 *
          {ω' | (t : ℕ∞) < T ω'}.indicator (fun _ ↦ (1 : ℝ)) ω) by
      ext ω; simp [Sproc, neg_mul]] at hpair
    have hmul := mul_indicator_one_eq {ω' | (t : ℕ∞) < T ω'}
      (fun ω ↦ (Sproc (t + 1) ω - Sproc t ω) ^ 2)
    filter_upwards [hpair, condExp_neg (fun ω ↦ (Sproc (t + 1) ω - Sproc t ω) ^ 2 *
        {ω' | (t : ℕ∞) < T ω'}.indicator (fun _ ↦ (1 : ℝ)) ω) (ℱ t),
      condExp_indicator ((hS_L2 (t + 1)).sub (hS_L2 t)).integrable_sq
        (measurableSet_lt_stoppingTime hT_stop t)] with ω hp hcn h1
    dsimp only [Pi.sub_apply] at h1; rw [hcn, Pi.neg_apply, hmul, h1] at hp
    by_cases hω : (t : ℕ∞) < T ω
    · simp only [indicator_of_mem (show ω ∈ {ω' | (t : ℕ∞) < T ω'} from hω), mul_one] at hp ⊢
      linarith
    · simp only [indicator_of_notMem (show ω ∉ {ω' | (t : ℕ∞) < T ω'} from hω), mul_zero, le_rfl]
  refine ⟨greenberg_stopping_ae_lt_top hQ hS_adp hS_L2 hT_stop hS_bnd hdrift_S hvar_S,
    greenberg_stopping_integrable hQ hS_adp hS_L2 hT_stop hS_bnd hdrift_S hvar_S, ?_⟩
  have hle := greenberg_stopping_integral_le hQ hS_adp hS_L2 hT_stop hS_bnd hdrift_S hvar_S
  have h1 : Integrable (fun ω ↦ (D' - Sproc (T ω).toNat ω) ^ 2) μ := Integrable.of_bound
    ((stronglyMeasurable_const.sub (stronglyMeasurable_nat_indexed (fun k ↦ (hS_adp k).mono
      (ℱ.le k)) (measurable_stoppingTime_toNat hT_stop))).pow 2).aestronglyMeasurable
    ((D' - d') ^ 2) (Eventually.of_forall fun ω ↦ by
      have := tauPot_bounds (hφ (ω (T ω).toNat).1 (ω (T ω).toNat).2) hDd
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact sq_le_sq' (by linarith) (by linarith))
  have hmono := integral_mono (h1.sub (greenberg_integrable_sq_zero hS_adp hT_stop hS_bnd))
    (integrable_const ((Real.log (D / d) + 2 * Real.log 2) ^ 2)) fun ω ↦ by
      dsimp only [Pi.sub_apply]
      have := tauPot_bounds (hφ (ω (T ω).toNat).1 (ω (T ω).toNat).2) hDd
      have hsq : (D' - Sproc (T ω).toNat ω) ^ 2 ≤ (D' - d') ^ 2 :=
        sq_le_sq' (by linarith) (by linarith)
      have : (D' - d') ^ 2 = (Real.log (D / d) + 2 * Real.log 2) ^ 2 := by simp only [D', d']; ring
      linarith [sq_nonneg (D' - Sproc 0 ω)]
  simp only [integral_const, probReal_univ, one_smul] at hmono
  exact (le_div_iff₀' hQ).mpr (hle.trans hmono)

private lemma exp_potential_not_met_le {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] [Countable S]
    {C : Kernel (S × S) (S × S)} [IsMarkovKernel C]
    {δ : S → S → ℝ} {d D κ η : ℝ} (hd : 0 < d) (hdD : d ≤ D)
    (hδ_range : ∀ x y, δ x y = 0 ∨ (d ≤ δ x y ∧ δ x y ≤ D))
    (hδ_zero : ∀ x y, δ x y = 0 ↔ x = y)
    (hdrift : ∀ x y : S, ∫ p, δ p.1 p.2 ∂C (x, y) ≤ δ x y)
    (hκ : 0 < κ) (hη : 0 < η ∧ η < 1)
    (hjump : ∀ x y : S, x ≠ y → κ ≤ (C (x, y)).real {p | η * δ x y ≤ |δ p.1 p.2 - δ x y|})
    (ρ : Measure (S × S)) [IsProbabilityMeasure ρ] (r : ℕ) :
    let B := (Real.log (D / d) + 2 * Real.log 2) ^ 2 / ((Real.log (1 + η)) ^ 2 * κ)
    let t₁ := Nat.ceil (Real.exp 1 * B)
    (markovChainLaw ρ C).real {ω | ∀ k ≤ r * t₁, (ω k).1 ≠ (ω k).2} ≤ (Real.exp (-1)) ^ r := by
  intro B t₁
  have hB_pos : 0 < B := div_pos (sq_pos_of_pos (by
    linarith [Real.log_nonneg ((one_le_div hd).mpr hdD), Real.log_two_gt_d9]))
    (mul_pos (sq_pos_of_pos (Real.log_pos (by linarith))) hκ)
  have ht₁_pos : (0 : ℝ) < t₁ :=
    lt_of_lt_of_le (mul_pos (Real.exp_pos 1) hB_pos) (Nat.le_ceil _)
  let M : ℕ → Set (ℕ → S × S) := fun n ↦ {ω | ∀ k ≤ n, (ω k).1 ≠ (ω k).2}
  have hM_piLE : ∀ n, MeasurableSet[Filtration.piLE n] (M n) := fun n ↦ by
    rw [show M n = {ω : ℕ → S × S | ∃ k ≤ n, (ω k).1 = (ω k).2}ᶜ by ext ω; simp [M]]
    exact (measurableSet_piLE_exists_le_fst_eq_snd n).compl
  have hM_meas : ∀ n, MeasurableSet (M n) := fun n ↦ Filtration.le _ n _ (hM_piLE n)
  have hone : ∀ p : S × S, (markovChainLaw (Measure.dirac p) C).real (M t₁) ≤ Real.exp (-1) := by
    intro p; obtain ⟨hae, hint, hle⟩ :=
      exp_potential_meetingTime_le hd hdD hδ_range hδ_zero hdrift hκ hη hjump (Measure.dirac p)
    let T : (ℕ → S × S) → ℕ∞ := hittingAfter (fun k (ω : ℕ → S × S) ↦ ω k) {q | q.1 = q.2} 0
    let μ := markovChainLaw (Measure.dirac p) C
    have hae_sub : ∀ᵐ ω ∂(μ.restrict (M t₁)), (t₁ : ℝ) ≤ (T ω : ℝ≥0∞).toReal := by
      filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem (hM_meas t₁)] with ω hωT hωM
      have hlt : (t₁ : ℕ∞) < T ω := hittingAfter_zero_gt_of_forall_notMem hωM
      lift T ω to ℕ using hωT.ne with k hk
      simpa using (Nat.cast_le (α := ℝ)).mpr (Nat.cast_lt.mp hlt).le
    have hmul_le : (t₁ : ℝ) * μ.real (M t₁) ≤ ∫ ω, (T ω : ℝ≥0∞).toReal ∂μ :=
      (by simp [mul_comm] : (t₁ : ℝ) * μ.real (M t₁) = ∫ _ in M t₁, (t₁ : ℝ) ∂μ).le.trans
        ((integral_mono_ae (integrable_const _) hint.restrict hae_sub).trans
          (setIntegral_le_integral hint (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)))
    refine ((le_div_iff₀' ht₁_pos).mpr (hmul_le.trans hle)).trans ?_
    rw [Real.exp_neg, ← one_div, div_le_div_iff₀ ht₁_pos (Real.exp_pos 1)]
    linarith [Nat.le_ceil (Real.exp 1 * B)]
  induction r with
  | zero => simp only [zero_mul, pow_zero]; exact measureReal_le_one
  | succ r ih =>
    have hsub : M ((r + 1) * t₁) ⊆ M (r * t₁) ∩ (shift (S × S))^[r * t₁] ⁻¹' M t₁ := fun ω hω ↦
      ⟨fun k hk ↦ hω k (hk.trans (by nlinarith)), fun k hk ↦ by
        simpa [shift_iterate_apply] using hω (k + r * t₁) (by linarith)⟩
    have hind_int : (markovChainLaw ρ C).real (M (r * t₁) ∩ (shift (S × S))^[r * t₁] ⁻¹' M t₁) ≤
        Real.exp (-1) * (markovChainLaw ρ C).real (M (r * t₁)) := by
      let μ := markovChainLaw ρ C; let A := M (r * t₁); let B₀ := M t₁
      have hB_pre := (measurable_shift_iterate (r * t₁)) (hM_meas t₁)
      have heq1 : μ.real (A ∩ (shift (S × S))^[r * t₁] ⁻¹' B₀) =
          ∫ ω in A, ((shift (S × S))^[r * t₁] ⁻¹' B₀).indicator (1 : (ℕ → S × S) → ℝ) ω ∂μ := by
        rw [integral_indicator hB_pre]; simp only [Pi.one_apply, setIntegral_const, smul_eq_mul,
          mul_one, Measure.real, Measure.restrict_apply hB_pre, Set.inter_comm]; rfl
      have hcond := setIntegral_condExp (μ := μ) (Filtration.le _ (r * t₁))
        (show Integrable (((shift (S × S))^[r * t₁] ⁻¹' B₀).indicator (1 : (ℕ → S × S) → ℝ)) μ
          from (integrable_const (1 : ℝ)).indicator hB_pre) (hM_piLE (r * t₁))
      have heq2 := setIntegral_congr_ae (hM_meas (r * t₁))
        ((Measure.condExp_indicator_shift_iterate_markovChainLaw ρ C (r * t₁)
          (hM_meas t₁)).mono fun ω hω _ ↦ hω)
      have hbd : ∫ ω in A, (markovChainLaw (Measure.dirac (ω (r * t₁))) C).real B₀ ∂μ ≤
          ∫ _ in A, Real.exp (-1) ∂μ :=
        setIntegral_mono_ae (Integrable.of_bound ((measurable_of_countable (fun p : S × S ↦
          (markovChainLaw (Measure.dirac p) C).real B₀)).comp
            ((Filtration.adapted_piLE (r * t₁)).mono
              (Filtration.le _ (r * t₁)) le_rfl)).aestronglyMeasurable 1 (Eventually.of_forall
          fun ω ↦ by rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one))
          (integrable_const _) (Eventually.of_forall fun ω ↦ hone (ω (r * t₁)))
      simp only [setIntegral_const, smul_eq_mul, mul_comm (μ.real A)] at hbd
      dsimp only [μ, A, B₀] at heq1 hcond hbd ⊢; rw [heq1, ← hcond, heq2]; exact hbd
    exact ((measureReal_mono (μ := markovChainLaw ρ C) hsub (measure_ne_top _ _)).trans
      hind_int).trans ((mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le).trans_eq (by ring))

/-- Bridge theorem for downstream applications (`PolymerDynamics.lean`, `Algorithmic.lean`):
any step count `t ≥ ⌈exp 1 * B⌉ * ⌈max 0 (log (1 / ε))⌉` yields an `ε`-approximation
`IsEpsApproxDist ((P ^ t) x) π ε` for every initial state `x`. -/
theorem exp_potential_isEpsApproxDist {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] [Countable S]
    {P : Kernel S S} [IsMarkovKernel P] {π : Measure S} [IsProbabilityMeasure π]
    (hπ : P.Invariant π)
    {C : Kernel (S × S) (S × S)} [IsMarkovKernel C]
    (hC_coup : ∀ p : S × S, IsCoupling (C p) (P p.1) (P p.2))
    {δ : S → S → ℝ} {d D κ η : ℝ} (hd : 0 < d) (hdD : d ≤ D)
    (hδ_range : ∀ x y, δ x y = 0 ∨ (d ≤ δ x y ∧ δ x y ≤ D))
    (hδ_zero : ∀ x y, δ x y = 0 ↔ x = y)
    (hdrift : ∀ x y : S, ∫ p, δ p.1 p.2 ∂C (x, y) ≤ δ x y)
    (hκ : 0 < κ) (hη : 0 < η ∧ η < 1)
    (hjump : ∀ x y : S, x ≠ y → κ ≤ (C (x, y)).real {p | η * δ x y ≤ |δ p.1 p.2 - δ x y|})
    {ε : ℝ} (hε : ε ∈ Set.Ioc 0 1) {t : ℕ}
    (ht : Nat.ceil (Real.exp 1 *
        ((Real.log (D / d) + 2 * Real.log 2) ^ 2 / ((Real.log (1 + η)) ^ 2 * κ))) *
      Nat.ceil (max 0 (Real.log (1 / ε))) ≤ t) (x : S) :
    IsEpsApproxDist ((P ^ t : Kernel S S) x) π ε := by
  let B := (Real.log (D / d) + 2 * Real.log 2) ^ 2 / ((Real.log (1 + η)) ^ 2 * κ)
  let r := Nat.ceil (max 0 (Real.log (1 / ε))); let t₁ := Nat.ceil (Real.exp 1 * B)
  rw [isEpsApproxDist_iff]
  have hprob : probTvDist ((P ^ t : Kernel S S) x) π ≤
      (markovChainLaw ((Measure.dirac x).prod π) C).real {ω | ∀ k ≤ t, (ω k).1 ≠ (ω k).2} := by
    have htv := Kernel.tvDist_pow_comp_le_of_isCoupling P hC_coup
      (isCoupling_prod (Measure.dirac x) π) t
    rw [Measure.dirac_bind (Kernel.measurable _) x, hπ.pow_comp t] at htv
    rw [probTvDist_def]; linarith
  have hsub : {ω : ℕ → S × S | ∀ k ≤ t, (ω k).1 ≠ (ω k).2} ⊆
      {ω : ℕ → S × S | ∀ k ≤ r * t₁, (ω k).1 ≠ (ω k).2} :=
    fun ω hω k hk ↦ hω k (hk.trans (by simpa only [mul_comm r t₁] using ht))
  have hexp_le : (Real.exp (-1)) ^ r ≤ ε := by
    rw [← Real.exp_nat_mul]
    have := (le_max_right (0 : ℝ) (Real.log (1 / ε))).trans (Nat.le_ceil _)
    have : Real.log (1 / ε) = -Real.log ε := by rw [one_div, Real.log_inv]
    calc Real.exp ((r : ℝ) * (-1)) ≤ Real.exp (Real.log ε) := Real.exp_le_exp.mpr (by linarith)
      _ = ε := Real.exp_log hε.1
  exact hprob.trans ((measureReal_mono (μ := markovChainLaw ((Measure.dirac x).prod π) C) hsub
    (measure_ne_top _ _)).trans ((exp_potential_not_met_le hd hdD hδ_range hδ_zero hdrift hκ hη
      hjump ((Measure.dirac x).prod π) r).trans hexp_le))

/-- Repaired exponential-potential coupling mixing-time bound (`lemma:exp_potential`,
`preliminaries.tex:88-111`): for all `ε ∈ (0, 1]`,
`kernelMixingTime P π ε ≤ ⌈exp 1 * B⌉ * ⌈max 0 (log (1 / ε))⌉` where
`B = (log (D / d) + 2 * log 2)^2 / ((log (1 + η))^2 * κ)`. -/
theorem exp_potential {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S] [Countable S]
    {P : Kernel S S} [IsMarkovKernel P] {π : Measure S} [IsProbabilityMeasure π]
    (hπ : P.Invariant π)
    {C : Kernel (S × S) (S × S)} [IsMarkovKernel C]
    (hC_coup : ∀ p : S × S, IsCoupling (C p) (P p.1) (P p.2))
    {δ : S → S → ℝ} {d D κ η : ℝ} (hd : 0 < d) (hdD : d ≤ D)
    (hδ_range : ∀ x y, δ x y = 0 ∨ (d ≤ δ x y ∧ δ x y ≤ D))
    (hδ_zero : ∀ x y, δ x y = 0 ↔ x = y)
    (hdrift : ∀ x y : S, ∫ p, δ p.1 p.2 ∂C (x, y) ≤ δ x y)
    (hκ : 0 < κ) (hη : 0 < η ∧ η < 1)
    (hjump : ∀ x y : S, x ≠ y → κ ≤ (C (x, y)).real {p | η * δ x y ≤ |δ p.1 p.2 - δ x y|})
    {ε : ℝ} (hε : ε ∈ Set.Ioc 0 1) :
    let B := (Real.log (D / d) + 2 * Real.log 2) ^ 2 / ((Real.log (1 + η)) ^ 2 * κ)
    kernelMixingTime P π ε ≤ Nat.ceil (Real.exp 1 * B) * Nat.ceil (max 0 (Real.log (1 / ε))) :=
  kernelMixingTime_le fun x ↦ by
    simpa only [isEpsApproxDist_iff] using exp_potential_isEpsApproxDist hπ hC_coup hd hdD
      hδ_range hδ_zero hdrift hκ hη hjump hε le_rfl x

/-- Explicit uniform big-O version of `lemma:exp_potential` (`preliminaries.tex:107-110`):
whenever `2 * d ≤ D` and `ε ∈ (0, 1 / 2]`,
`(kernelMixingTime P π ε : ℝ) ≤ 68 * ((ln (D / d))^2 / ((ln (1 + η))^2 * κ) * ln (1 / ε))`. -/
theorem exp_potential_asymptotic {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] [Countable S]
    {P : Kernel S S} [IsMarkovKernel P] {π : Measure S} [IsProbabilityMeasure π]
    (hπ : P.Invariant π)
    {C : Kernel (S × S) (S × S)} [IsMarkovKernel C]
    (hC_coup : ∀ p : S × S, IsCoupling (C p) (P p.1) (P p.2))
    {δ : S → S → ℝ} {d D κ η : ℝ} (hd : 0 < d) (hdD : 2 * d ≤ D)
    (hδ_range : ∀ x y, δ x y = 0 ∨ (d ≤ δ x y ∧ δ x y ≤ D))
    (hδ_zero : ∀ x y, δ x y = 0 ↔ x = y)
    (hdrift : ∀ x y : S, ∫ p, δ p.1 p.2 ∂C (x, y) ≤ δ x y)
    (hκ : 0 < κ) (hη : 0 < η ∧ η < 1)
    (hjump : ∀ x y : S, x ≠ y → κ ≤ (C (x, y)).real {p | η * δ x y ≤ |δ p.1 p.2 - δ x y|})
    {ε : ℝ} (hε : ε ∈ Set.Ioc 0 (1 / 2)) :
    (kernelMixingTime P π ε : ℝ) ≤
      68 * ((Real.log (D / d)) ^ 2 / ((Real.log (1 + η)) ^ 2 * κ) * Real.log (1 / ε)) := by
  have hdD1 : d ≤ D := by linarith
  have hlog2 := Real.log_two_gt_d9
  have hlog_Dd : Real.log 2 ≤ Real.log (D / d) :=
    Real.log_le_log (by norm_num) ((le_div_iff₀ hd).mpr hdD)
  have hlog_η_pos : 0 < Real.log (1 + η) := Real.log_pos (by linarith)
  have hlog_η_lt : Real.log (1 + η) < Real.log 2 := Real.log_lt_log (by linarith) (by linarith)
  have hlog_inv : Real.log 2 ≤ Real.log (1 / ε) :=
    Real.log_le_log (by norm_num) ((le_div_iff₀ hε.1).mpr (by linarith [hε.2]))
  have hlog_inv_nn : 0 ≤ Real.log (1 / ε) := by linarith
  by_cases hsub : Subsingleton S
  · have hmix0 : kernelMixingTime P π ε = 0 :=
      Nat.eq_zero_of_le_zero (kernelMixingTime_le fun x ↦ by
        rw [pow_zero, Kernel.one_def, Kernel.id_apply, probTvDist_dirac_left]
        have huniv : ({x} : Set S) = Set.univ := by ext y; simp [Subsingleton.elim y x]
        rw [huniv, probReal_univ, sub_self]; exact hε.1.le)
    rw [hmix0, Nat.cast_zero]; positivity
  · rw [not_subsingleton_iff_nontrivial] at hsub; obtain ⟨x₀, y₀, hne⟩ := exists_pair_ne S
    have hκ_le : κ ≤ 1 := (hjump x₀ y₀ hne).trans measureReal_le_one
    have hbase := exp_potential hπ hC_coup hd hdD1 hδ_range hδ_zero hdrift hκ hη hjump
      ⟨hε.1, hε.2.trans (by norm_num)⟩
    let B := (Real.log (D / d) + 2 * Real.log 2) ^ 2 / ((Real.log (1 + η)) ^ 2 * κ)
    have hden_pos : 0 < (Real.log (1 + η)) ^ 2 * κ := mul_pos (sq_pos_of_pos hlog_η_pos) hκ
    have hden_le : (Real.log (1 + η)) ^ 2 * κ ≤ (Real.log 2) ^ 2 := by
      have := pow_le_pow_left₀ hlog_η_pos.le hlog_η_lt.le 2; nlinarith
    have hB_ge : 9 ≤ B := (le_div_iff₀ hden_pos).mpr (by nlinarith)
    have hB_le : B ≤ 9 * ((Real.log (D / d)) ^ 2 / ((Real.log (1 + η)) ^ 2 * κ)) := by
      rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by nlinarith) hden_pos.le
    have ht₁_le : (Nat.ceil (Real.exp 1 * B) : ℝ) ≤ (Real.exp 1 + 1 / 9) * B := by
      linarith [Nat.ceil_lt_add_one (mul_nonneg (Real.exp_pos 1).le (by linarith : 0 ≤ B))]
    have hr_le : (Nat.ceil (max 0 (Real.log (1 / ε))) : ℝ) ≤ 2.45 * Real.log (1 / ε) := by
      rw [max_eq_right hlog_inv_nn]; linarith [Nat.ceil_lt_add_one hlog_inv_nn]
    have hexp_lt := Real.exp_one_lt_d9
    let K : ℝ := (Real.log (D / d)) ^ 2 / ((Real.log (1 + η)) ^ 2 * κ) * Real.log (1 / ε)
    have hBK : B * Real.log (1 / ε) ≤ 9 * K := by
      simpa only [K, mul_assoc] using mul_le_mul_of_nonneg_right hB_le hlog_inv_nn
    calc (kernelMixingTime P π ε : ℝ)
        ≤ (Nat.ceil (Real.exp 1 * B) : ℝ) * (Nat.ceil (max 0 (Real.log (1 / ε))) : ℝ) := by
            exact_mod_cast hbase
      _ ≤ ((Real.exp 1 + 1 / 9) * 2.45) * (B * Real.log (1 / ε)) :=
            (mul_le_mul ht₁_le hr_le (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
      _ ≤ ((2.7182818286 + 1 / 9) * 2.45) * (9 * K) :=
            mul_le_mul (by linarith) hBK (mul_nonneg (by linarith) hlog_inv_nn) (by norm_num)
      _ ≤ 68 * K := by nlinarith [show 0 ≤ K by positivity]

/-- Non-vacuity witness for `exp_potential` and `exp_potential_asymptotic`: a lazy symmetric
2-state Markov chain (`P x {x} = 3/4 > 0`, `P x {1 - x} = 1/4`) with uniform stationary measure,
coupling kernel staying coupled or coalescing at rate `1/2`, and parameters `d = 1/2, D = 1,
κ = 1/2, η = 1/2`. -/
theorem exp_potential_nonvacuous :
    ∃ (P : Kernel (Fin 2) (Fin 2)) (_ : IsMarkovKernel P)
      (π : Measure (Fin 2)) (_ : IsProbabilityMeasure π)
      (C : Kernel (Fin 2 × Fin 2) (Fin 2 × Fin 2)) (_ : IsMarkovKernel C)
      (δ : Fin 2 → Fin 2 → ℝ) (d D κ η : ℝ),
      P.Invariant π ∧ (∀ x, 0 < P x {x}) ∧
      (∀ p, IsCoupling (C p) (P p.1) (P p.2)) ∧
      0 < d ∧ 2 * d ≤ D ∧
      (∀ x y, δ x y = 0 ∨ (d ≤ δ x y ∧ δ x y ≤ D)) ∧
      (∀ x y, δ x y = 0 ↔ x = y) ∧
      (∀ x y, ∫ p, δ p.1 p.2 ∂C (x, y) ≤ δ x y) ∧
      0 < κ ∧ κ < 1 ∧ 0 < η ∧ η < 1 ∧
      (∀ x y, x ≠ y → κ ≤ (C (x, y)).real {p | η * δ x y ≤ |δ p.1 p.2 - δ x y|}) := by
  let pPMF : Fin 2 → PMF (Fin 2) := fun x ↦
    (uniformFinPMF 4 (by norm_num)).map fun i : Fin 4 ↦ if i = 0 then x + 1 else x
  let πPMF : PMF (Fin 2) := uniformFinPMF 2 (by norm_num)
  let cStep : Fin 2 → Fin 2 → Fin 4 → Fin 2 × Fin 2 := fun x y i ↦
    match i with | 0 => (x, x) | 1 => (y, y) | 2 => (x, y) | 3 => (x, y)
  let cPMF : Fin 2 × Fin 2 → PMF (Fin 2 × Fin 2) := fun p ↦
    if p.1 = p.2 then (pPMF p.1).map fun z ↦ (z, z)
    else (uniformFinPMF 4 (by norm_num)).map (cStep p.1 p.2)
  let P := Kernel.ofPMF pPMF; let C := Kernel.ofPMF cPMF
  let δ : Fin 2 → Fin 2 → ℝ := fun x y ↦ if x = y then 0 else 1
  have h4inv : (4 : ℝ≥0∞) * 4⁻¹ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  refine ⟨P, inferInstance, πPMF.toMeasure, inferInstance, C, inferInstance,
    δ, 1 / 2, 1, 1 / 2, 1 / 2, ?_, ?_, ?_, by norm_num, by norm_num, ?_, ?_, ?_,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  · rw [Kernel.invariant_ofPMF_toMeasure_iff]; intro y; rw [tsum_fintype]
    have h4 : (4 : ℝ≥0∞)⁻¹ + (4⁻¹ + (4⁻¹ + 4⁻¹)) = 1 := by
      rw [show (4 : ℝ≥0∞)⁻¹ + (4⁻¹ + (4⁻¹ + 4⁻¹)) = 4 * 4⁻¹ by ring]; exact h4inv
    fin_cases y <;> simp [pPMF, πPMF, Fin.sum_univ_two, PMF.map_apply, Fin.sum_univ_four,
      ← mul_add, add_assoc, h4]
  · intro x; rw [Kernel.ofPMF_apply_singleton]
    fin_cases x <;> simp [pPMF, PMF.map_apply, Fin.sum_univ_four]
  · rintro ⟨x, y⟩; refine ⟨?_, ?_⟩ <;>
    · first
        | rw [Measure.fst, Kernel.ofPMF_apply, PMF.toMeasure_map _ _ (measurable_of_countable _),
            Kernel.ofPMF_apply]
        | rw [Measure.snd, Kernel.ofPMF_apply, PMF.toMeasure_map _ _ (measurable_of_countable _),
            Kernel.ofPMF_apply]
      congr 1; ext z; fin_cases x <;> fin_cases y <;> fin_cases z <;>
        simp [cPMF, cStep, pPMF, PMF.map_comp, Function.comp_def, PMF.map_apply, Fin.sum_univ_four]
  · intro x y; by_cases h : x = y <;> simp [δ, h]; norm_num
  · intro x y; by_cases h : x = y <;> simp [δ, h]
  · intro x y; rw [Kernel.ofPMF_apply]
    by_cases h : x = y
    · rw [show cPMF (x, y) = (pPMF x).map (fun z ↦ (z, z)) by simp [cPMF, h],
        ← PMF.toMeasure_map _ _ (measurable_of_countable _), integral_map
        (measurable_of_countable _).aemeasurable (measurable_of_countable _).aestronglyMeasurable]
      simp [δ, h]
    · rw [show cPMF (x, y) = (uniformFinPMF 4 (by norm_num)).map (cStep x y) by simp [cPMF, h],
        ← PMF.toMeasure_map _ _ (measurable_of_countable _), integral_map
        (measurable_of_countable _).aemeasurable (measurable_of_countable _).aestronglyMeasurable,
        integral_fintype Integrable.of_finite]
      simp [Fin.sum_univ_four, measureReal_def, PMF.toMeasure_apply_singleton _ _
        (measurableSet_singleton _), cStep, δ, h]; norm_num
  · intro x y hne; rw [Kernel.ofPMF_apply]
    have hpre : cStep x y ⁻¹' {p | (1 / 2 : ℝ) * δ x y ≤ |δ p.1 p.2 - δ x y|} =
        ({0} ∪ {1} : Set (Fin 4)) := by
      ext i; fin_cases i <;> simp [cStep, δ, hne] <;> norm_num
    rw [show cPMF (x, y) = (uniformFinPMF 4 (by norm_num)).map (cStep x y) by simp [cPMF, hne],
      ← PMF.toMeasure_map _ _ (measurable_of_countable _), measureReal_def,
      Measure.map_apply (measurable_of_countable _) (Set.to_countable _).measurableSet, hpre,
      measure_union (Set.disjoint_singleton.mpr (by decide)) (measurableSet_singleton 1)]
    simp [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), ENNReal.toReal_add,
      ENNReal.toReal_inv]; norm_num

end ExpPotential

/-! ### 4. Cycle Random Walk Counterexample (`ex:counterexampleToCouplingTheorem`) -/

section CycleCounterexample

/-- Shortest-path cycle distance on `Fin n`: `min ((x - y).val) ((y - x).val)`. -/
def cycleDist {n : ℕ} (x y : Fin n) : ℕ := min (x - y).val (y - x).val

lemma cycleDist_def {n : ℕ} (x y : Fin n) : cycleDist x y = min (x - y).val (y - x).val := by rfl

/-- Real-valued cycle metric `δ(x, y) = cycleDist x y`. -/
noncomputable def cycleMetric {n : ℕ} (x y : Fin n) : ℝ := (cycleDist x y : ℝ)

lemma cycleMetric_def {n : ℕ} (x y : Fin n) : cycleMetric x y = (cycleDist x y : ℝ) := by rfl

/-- Adjacency on the `n`-cycle (`appendix.tex:33`): `x = y + 1` or `y = x + 1` modulo `n`. -/
def IsCycleAdjacent {n : ℕ} [NeZero n] (x y : Fin n) : Prop := x ≠ y ∧ (x = y + 1 ∨ y = x + 1)

lemma isCycleAdjacent_def {n : ℕ} [NeZero n] (x y : Fin n) :
    IsCycleAdjacent x y = (x ≠ y ∧ (x = y + 1 ∨ y = x + 1)) := by rfl

@[simp]
lemma cycleDist_self {n : ℕ} [NeZero n] (x : Fin n) : cycleDist x x = 0 := by simp [cycleDist_def]

lemma cycleDist_comm {n : ℕ} (x y : Fin n) : cycleDist x y = cycleDist y x := min_comm _ _

lemma cycleMetric_comm {n : ℕ} (x y : Fin n) : cycleMetric x y = cycleMetric y x := by
  simp [cycleMetric_def, cycleDist_comm]

lemma cycleDist_eq_zero_iff {n : ℕ} [NeZero n] (x y : Fin n) : cycleDist x y = 0 ↔ x = y := by
  simp only [cycleDist_def, Nat.min_eq_zero_iff, Fin.val_eq_zero_iff, sub_eq_zero, eq_comm,
    or_self]

private lemma fin_sub_val_add_le {n : ℕ} (a b : Fin n) :
    min (a - b).val (b - a).val ≤ a.val + b.val := by
  rcases le_or_gt b.val a.val with h | h
  · exact ((min_le_left _ _).trans_eq (Fin.coe_sub_iff_le.mpr h)).trans (by omega)
  · exact ((min_le_right _ _).trans_eq (Fin.coe_sub_iff_le.mpr h.le)).trans (by omega)

/-- Triangle inequality for the shortest-path metric `cycleDist` on `Fin n`. -/
theorem cycleDist_triangle {n : ℕ} [NeZero n] (x y z : Fin n) :
    cycleDist x z ≤ cycleDist x y + cycleDist y z := by
  let d : Fin n → ℕ := fun a ↦ min a.val (-a).val
  have hcd : ∀ a b : Fin n, cycleDist a b = d (a - b) := fun _ _ ↦ by simp [cycleDist_def, d]
  have hd_add : ∀ u v : Fin n, d (u + v) ≤ d u + d v := fun u v ↦ by
    change min (u + v).val (-(u + v)).val ≤ min u.val (-u).val + min v.val (-v).val
    rcases min_cases u.val (-u).val with ⟨hu, _⟩ | ⟨hu, _⟩ <;>
    rcases min_cases v.val (-v).val with ⟨hv, _⟩ | ⟨hv, _⟩
    · rw [hu, hv]; exact (min_le_left _ _).trans ((Fin.val_add u v).le.trans (Nat.mod_le _ _))
    · rw [hu, hv, show -(u + v) = -v - u by abel,
        show u + v = u - -v from (sub_neg_eq_add u v).symm]; exact fin_sub_val_add_le u (-v)
    · rw [hu, hv, show -(u + v) = -u - v by abel, show u + v = v - -u by abel]
      exact (fin_sub_val_add_le v (-u)).trans_eq (add_comm _ _)
    · rw [hu, hv, show -(u + v) = (-u) + (-v) by abel]
      exact (min_le_right _ _).trans ((Fin.val_add (-u) (-v)).le.trans (Nat.mod_le _ _))
  rw [hcd x z, hcd x y, hcd y z]; simpa [sub_add_sub_cancel] using hd_add (x - y) (y - z)

lemma cycleDist_add_one_le {n : ℕ} [NeZero n] (x : Fin n) : cycleDist (x + 1) x ≤ 1 := by
  by_cases hn : n = 1
  · subst hn; simp [Fin.eq_zero]
  · have := x.isLt
    exact (min_le_left _ _).trans (by simp [Nat.mod_eq_of_lt (by omega : 1 < n)])

lemma cycleDist_sub_one_le {n : ℕ} [NeZero n] (x : Fin n) : cycleDist (x - 1) x ≤ 1 := by
  have h := cycleDist_add_one_le (x - 1); rw [sub_add_cancel] at h; rwa [cycleDist_comm]

private lemma fin_val_add_neg_eq {n : ℕ} [NeZero n] {a : Fin n} (ha : a ≠ 0) :
    a.val + (-a).val = n := by
  have hpos1 : 0 < a.val := Nat.pos_of_ne_zero fun h ↦ ha (Fin.ext h)
  have hpos2 : 0 < (-a).val := Nat.pos_of_ne_zero fun h ↦ neg_ne_zero.mpr ha (Fin.ext h)
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero (by rw [← Fin.val_add a (-a), add_neg_cancel]; simp)
  have := a.isLt; have := (-a).isLt; rcases k with _ | _ | k <;> [omega; omega; nlinarith]

private lemma cycleDist_of_sub_ofNat {n k : ℕ} [NeZero n] (hk0 : 0 < k) (hkn : 2 * k ≤ n)
    {a b : Fin n} (hab : a - b = Fin.ofNat n k) : cycleDist a b = k := by
  have hkv : (Fin.ofNat n k).val = k := by rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hne : Fin.ofNat n k ≠ 0 := fun h ↦ by
    have hv := congrArg Fin.val h; rw [hkv, Fin.val_zero] at hv; omega
  have hnv : (-Fin.ofNat n k).val = n - k := by have h := fin_val_add_neg_eq hne; omega
  have hba : b - a = -Fin.ofNat n k := by rw [← hab, neg_sub]
  simp only [cycleDist_def, hab, hba, hkv, hnv]; omega

lemma cycleDist_add_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) (x : Fin n) : cycleDist (x + 1) x = 1 :=
  cycleDist_of_sub_ofNat Nat.one_pos hn (by rw [add_sub_cancel_left]; exact Fin.ext (by simp))

lemma cycleDist_three {n : ℕ} [NeZero n] (hn : 6 ≤ n) {x y : Fin n} (h : x = y + 1) :
    cycleDist (x + 1) (y - 1) = 3 :=
  cycleDist_of_sub_ofNat (by norm_num) hn (Fin.ext (by
    subst h; rw [show y + 1 + 1 - (y - 1) = (1 + 1 + 1 : Fin n) by abel]
    simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n),
      Nat.mod_eq_of_lt (by omega : 2 < n), Nat.mod_eq_of_lt (by omega : 3 < n)]))

/-- Lazy symmetric random walk transition PMF on the `n`-cycle (`appendix.tex:31`):
`P(x, x) = 1/2`, `P(x, x + 1) = 1/4`, `P(x, x - 1) = 1/4`. -/
noncomputable def lazyCyclePMF (n : ℕ) [NeZero n] (x : Fin n) : PMF (Fin n) :=
  (uniformFinPMF 4 (by norm_num)).map fun i : Fin 4 ↦
    match i with | 0 => x + 1 | 1 => x - 1 | 2 => x | 3 => x

lemma lazyCyclePMF_def (n : ℕ) [NeZero n] (x : Fin n) :
    lazyCyclePMF n x = (uniformFinPMF 4 (by norm_num)).map fun i : Fin 4 ↦
      match i with | 0 => x + 1 | 1 => x - 1 | 2 => x | 3 => x := by rfl

/-- Lazy symmetric random walk Markov kernel on `Fin n`. -/
noncomputable def lazyCycleKernel (n : ℕ) [NeZero n] : Kernel (Fin n) (Fin n) :=
  Kernel.ofPMF (lazyCyclePMF n)

lemma lazyCycleKernel_def (n : ℕ) [NeZero n] :
    lazyCycleKernel n = Kernel.ofPMF (lazyCyclePMF n) := by rfl

noncomputable instance instIsMarkovKernelLazyCycleKernel (n : ℕ) [NeZero n] :
    IsMarkovKernel (lazyCycleKernel n) := by rw [lazyCycleKernel_def]; infer_instance

/-- Adjacent-pair coupling transition PMF (`appendix.tex:40-46`), coupled on adjacent pairs and
independent on non-adjacent pairs. -/
noncomputable def lazyCycleCouplingPMF (n : ℕ) [NeZero n] (p : Fin n × Fin n) :
    PMF (Fin n × Fin n) :=
  if p.1 = p.2 + 1 then
    (uniformFinPMF 4 (by norm_num)).map fun i : Fin 4 ↦
      match i with | 0 => (p.1, p.1) | 1 => (p.2, p.2) | 2 => (p.1, p.2) | 3 => (p.1 + 1, p.2 - 1)
  else if p.2 = p.1 + 1 then
    (uniformFinPMF 4 (by norm_num)).map fun i : Fin 4 ↦
      match i with | 0 => (p.1, p.1) | 1 => (p.2, p.2) | 2 => (p.1, p.2) | 3 => (p.1 - 1, p.2 + 1)
  else (lazyCyclePMF n p.1).bind fun a ↦ (lazyCyclePMF n p.2).map fun b ↦ (a, b)

lemma lazyCycleCouplingPMF_def (n : ℕ) [NeZero n] (p : Fin n × Fin n) :
    lazyCycleCouplingPMF n p =
      if p.1 = p.2 + 1 then
        (uniformFinPMF 4 (by norm_num)).map fun i : Fin 4 ↦
          match i with
          | 0 => (p.1, p.1) | 1 => (p.2, p.2) | 2 => (p.1, p.2) | 3 => (p.1 + 1, p.2 - 1)
      else if p.2 = p.1 + 1 then
        (uniformFinPMF 4 (by norm_num)).map fun i : Fin 4 ↦
          match i with
          | 0 => (p.1, p.1) | 1 => (p.2, p.2) | 2 => (p.1, p.2) | 3 => (p.1 - 1, p.2 + 1)
      else (lazyCyclePMF n p.1).bind fun a ↦ (lazyCyclePMF n p.2).map fun b ↦ (a, b) := by rfl

/-- Adjacent-pair coupling Markov kernel for `lazyCycleKernel n`. -/
noncomputable def lazyCycleCouplingKernel (n : ℕ) [NeZero n] :
    Kernel (Fin n × Fin n) (Fin n × Fin n) := Kernel.ofPMF (lazyCycleCouplingPMF n)

lemma lazyCycleCouplingKernel_def (n : ℕ) [NeZero n] :
    lazyCycleCouplingKernel n = Kernel.ofPMF (lazyCycleCouplingPMF n) := by rfl

noncomputable instance instIsMarkovKernelLazyCycleCouplingKernel (n : ℕ) [NeZero n] :
    IsMarkovKernel (lazyCycleCouplingKernel n) := by
  rw [lazyCycleCouplingKernel_def]; infer_instance

theorem isCoupling_lazyCycleCouplingKernel (n : ℕ) [NeZero n] (p : Fin n × Fin n) :
    IsCoupling (lazyCycleCouplingKernel n p) (lazyCycleKernel n p.1) (lazyCycleKernel n p.2) := by
  rcases p with ⟨x, y⟩
  have h1 : (lazyCycleCouplingPMF n (x, y)).map Prod.fst = lazyCyclePMF n x := by
    rw [lazyCycleCouplingPMF_def]; dsimp only; split_ifs with hxy hyx
    · rw [PMF.map_comp, lazyCyclePMF_def]; ext z
      simp only [PMF.map_apply, tsum_fintype, Fin.sum_univ_four, uniformFinPMF_apply,
        Function.comp_def, eq_sub_of_add_eq hxy.symm]; ring
    · rw [PMF.map_comp, lazyCyclePMF_def]; ext z
      simp only [PMF.map_apply, tsum_fintype, Fin.sum_univ_four, uniformFinPMF_apply,
        Function.comp_def, hyx]; ring
    · rw [PMF.map_bind]
      have hb : ∀ a : Fin n, ((lazyCyclePMF n y).map fun b ↦ (a, b)).map Prod.fst = PMF.pure a :=
        fun a ↦ by rw [PMF.map_comp]; exact PMF.map_const _ _
      simp_rw [hb, PMF.bind_pure]
  have h2 : (lazyCycleCouplingPMF n (x, y)).map Prod.snd = lazyCyclePMF n y := by
    rw [lazyCycleCouplingPMF_def]; dsimp only; split_ifs with hxy hyx
    · rw [PMF.map_comp, lazyCyclePMF_def]; ext z
      simp only [PMF.map_apply, tsum_fintype, Fin.sum_univ_four, uniformFinPMF_apply,
        Function.comp_def, hxy]; ring
    · rw [PMF.map_comp, lazyCyclePMF_def]; ext z
      simp only [PMF.map_apply, tsum_fintype, Fin.sum_univ_four, uniformFinPMF_apply,
        Function.comp_def, eq_sub_of_add_eq hyx.symm]; ring
    · rw [PMF.map_bind]
      have hb : ∀ a : Fin n, ((lazyCyclePMF n y).map fun b ↦ (a, b)).map Prod.snd =
          lazyCyclePMF n y := fun a ↦ by rw [PMF.map_comp]; exact PMF.map_id _
      simp_rw [hb, PMF.bind_const]
  exact ⟨by rw [Measure.fst, lazyCycleCouplingKernel, Kernel.ofPMF_apply,
    PMF.toMeasure_map _ _ measurable_fst, lazyCycleKernel, Kernel.ofPMF_apply, h1],
    by rw [Measure.snd, lazyCycleCouplingKernel, Kernel.ofPMF_apply,
      PMF.toMeasure_map _ _ measurable_snd, lazyCycleKernel, Kernel.ofPMF_apply, h2]⟩

private lemma counterexample_four_point_eval {n : ℕ} [NeZero n] {x y a b : Fin n}
    (hδ1 : cycleMetric x y = 1) (hδ3 : cycleMetric a b = 3) :
    let f : Fin 4 → Fin n × Fin n := fun i ↦
      match i with | 0 => (x, x) | 1 => (y, y) | 2 => (x, y) | 3 => (a, b)
    let ν := ((uniformFinPMF 4 (by norm_num)).map f).toMeasure
    (∫ p, cycleMetric p.1 p.2 ∂ν) = cycleMetric x y ∧
      ν.real {p | (0.999 : ℝ) * cycleMetric x y ≤ |cycleMetric p.1 p.2 - cycleMetric x y|} =
        3 / 4 := by
  intro f ν
  have h1 : (cycleDist x y : ℝ) = 1 := by simpa [cycleMetric_def] using hδ1
  have h3 : (cycleDist a b : ℝ) = 3 := by simpa [cycleMetric_def] using hδ3
  refine ⟨?_, ?_⟩
  · dsimp only [ν]; rw [← PMF.toMeasure_map _ _ (measurable_of_countable _), integral_map
      (measurable_of_countable _).aemeasurable (measurable_of_countable _).aestronglyMeasurable,
      integral_fintype Integrable.of_finite]
    simp [Fin.sum_univ_four, measureReal_def, PMF.toMeasure_apply_singleton _ _
      (measurableSet_singleton _), f, cycleMetric_def, h1, h3]; norm_num
  · have hpre : f ⁻¹' {p | (0.999 : ℝ) ≤ |cycleMetric p.1 p.2 - 1|} =
        ({0} ∪ ({1} ∪ {3}) : Set (Fin 4)) := by
      ext i; fin_cases i <;> simp [f, cycleMetric_def, h1, h3] <;> norm_num
    dsimp only [ν]; rw [← PMF.toMeasure_map _ _ (measurable_of_countable _), measureReal_def,
      Measure.map_apply (measurable_of_countable _) (Set.to_countable _).measurableSet]
    simp only [hδ1, mul_one]; rw [hpre, measure_union (by simp) (by simp),
      measure_union (by simp) (measurableSet_singleton 3)]
    simp [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      ENNReal.toReal_add]; norm_num

/-- Cycle random walk counterexample (`ex:counterexampleToCouplingTheorem`, `appendix.tex:27-54`)
for `6 ≤ n`: on adjacent states `x, y`, `δ(x, y) = 1`, `E[δ(X', Y')] = δ(x, y) = 1`, and
`Pr[|δ(X', Y') - δ(x, y)| ≥ 0.999 * δ(x, y)] = 3 / 4`. -/
theorem counterexample_to_coupling_theorem {n : ℕ} [NeZero n] (hn : 6 ≤ n) {x y : Fin n}
    (hadj : IsCycleAdjacent x y) :
    let ν := lazyCycleCouplingKernel n (x, y)
    cycleMetric x y = 1 ∧
      (∫ p, cycleMetric p.1 p.2 ∂ν) = cycleMetric x y ∧
      ν.real {p | (0.999 : ℝ) * cycleMetric x y ≤ |cycleMetric p.1 p.2 - cycleMetric x y|} =
        3 / 4 := by
  have h2 : 2 ≤ n := by omega
  have h3_ne_0 : (x + 1) - (x - 1) ≠ 0 := fun h0 ↦ by
    rw [show (x + 1) - (x - 1) = (1 + 1 : Fin n) by abel] at h0
    have hv := congrArg Fin.val h0
    simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n),
      Nat.mod_eq_of_lt (by omega : 2 < n)] at hv
  rcases hadj.2 with hxy | hyx
  · have hδ1 : cycleMetric x y = 1 := by
      rw [hxy, cycleMetric_def, cycleDist_add_one h2 y, Nat.cast_one]
    have hδ3 : cycleMetric (x + 1) (y - 1) = 3 := by
      rw [cycleMetric_def, cycleDist_three hn hxy]; norm_num
    rw [lazyCycleCouplingKernel, Kernel.ofPMF_apply, lazyCycleCouplingPMF, ite_eq_left hxy]
    exact ⟨hδ1, counterexample_four_point_eval hδ1 hδ3⟩
  · have hneq : ¬ x = y + 1 := fun h ↦
      h3_ne_0 (sub_eq_zero.mpr (by rw [(eq_sub_of_add_eq h.symm).symm, hyx]))
    have hδ1 : cycleMetric x y = 1 := by
      rw [cycleMetric_comm, hyx, cycleMetric_def, cycleDist_add_one h2 x, Nat.cast_one]
    have hδ3 : cycleMetric (x - 1) (y + 1) = 3 := by
      rw [cycleMetric_comm, cycleMetric_def, cycleDist_three hn hyx]; norm_num
    rw [lazyCycleCouplingKernel, Kernel.ofPMF_apply, lazyCycleCouplingPMF,
      ite_eq_right hneq, ite_eq_left hyx]
    exact ⟨hδ1, counterexample_four_point_eval hδ1 hδ3⟩

/-- Non-adjacent obstruction (`appendix.tex:56-59`): EVERY one-step coupling `μ` of
`lazyCycleKernel n x` and `lazyCycleKernel n y` satisfies `|δ(X', Y') - δ(x, y)| ≤ 2`
`μ`-almost surely, so for any `η > 0` and any pair `x, y` with `2 < η * δ(x, y)` (in particular
`η = 0.999` and `3 ≤ cycleDist x y`, e.g. `x = 0, y = 3` for `6 ≤ n`), the large-jump
probability is `0`. -/
theorem counterexample_nonadjacent_obstruction {n : ℕ} [NeZero n] {x y : Fin n}
    {μ : Measure (Fin n × Fin n)}
    (hμ : IsCoupling μ (lazyCycleKernel n x) (lazyCycleKernel n y)) :
    (∀ᵐ p ∂μ, |cycleMetric p.1 p.2 - cycleMetric x y| ≤ 2) ∧
      (∀ {η : ℝ}, 0 < η → 2 < η * cycleMetric x y →
        μ.real {p | η * cycleMetric x y ≤ |cycleMetric p.1 p.2 - cycleMetric x y|} = 0) := by
  have hae_step : ∀ z : Fin n, ∀ᵐ z' ∂lazyCycleKernel n z, cycleDist z' z ≤ 1 := fun z ↦ by
    rw [lazyCycleKernel, Kernel.ofPMF_apply, lazyCyclePMF,
      ← PMF.toMeasure_map _ _ (measurable_of_countable _),
      ae_map_iff (measurable_of_countable _).aemeasurable (Set.to_countable _).measurableSet]
    refine Eventually.of_forall fun i ↦ ?_
    fin_cases i <;> [exact cycleDist_add_one_le z; exact cycleDist_sub_one_le z; simp; simp]
  have hae_abs : ∀ᵐ p : Fin n × Fin n ∂μ, |cycleMetric p.1 p.2 - cycleMetric x y| ≤ 2 := by
    filter_upwards [hμ.measurePreserving_fst.quasiMeasurePreserving.ae (hae_step x),
      hμ.measurePreserving_snd.quasiMeasurePreserving.ae (hae_step y)] with p hp1 hp2
    have hup : cycleDist p.1 p.2 ≤ cycleDist x y + 2 := by
      have := cycleDist_triangle p.1 x p.2; have := cycleDist_triangle x y p.2
      rw [cycleDist_comm p.2 y] at hp2; omega
    have hlo : cycleDist x y ≤ cycleDist p.1 p.2 + 2 := by
      have := cycleDist_triangle x p.1 y; have := cycleDist_triangle p.1 p.2 y
      rw [cycleDist_comm p.1 x] at hp1; omega
    have h1 : (cycleDist x y : ℝ) ≤ cycleDist p.1 p.2 + 2 := by exact_mod_cast hlo
    have h2 : (cycleDist p.1 p.2 : ℝ) ≤ cycleDist x y + 2 := by exact_mod_cast hup
    simp only [cycleMetric_def]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨hae_abs, fun {η} _ hgt ↦ ?_⟩
  have hnull : μ {p | η * cycleMetric x y ≤ |cycleMetric p.1 p.2 - cycleMetric x y|} = 0 :=
    measure_mono_null (fun p (hp : η * cycleMetric x y ≤ _) ↦ by
      simp only [mem_ofPred_eq, not_le]; exact hgt.trans_le hp) (ae_iff.mp hae_abs)
  simp [measureReal_def, hnull]

end CycleCounterexample

end Papers.arxiv_2007_08293
