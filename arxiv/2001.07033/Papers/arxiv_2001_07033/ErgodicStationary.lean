module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Linglong Yuan, "Kingman's model with random mutation probabilities: convergence and
condensation I", arXiv:2001.07033 (2020-01-20), https://arxiv.org/abs/2001.07033. Original
paper copyright (c) 2020 Linglong Yuan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Probability.Ergodic.StationaryProcess
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Papers.arxiv_2001_07033.QuenchedComparison

import TauCeti.Probability.Independence.InfinitePi

/-!
# Stationary Ergodic Backward Limits and Forward-Backward Equivalence

This module formalizes Section 4.3.2 and the first half of Section 4.4.2 of Linglong Yuan,
*Kingman's model with random mutation probabilities: convergence and condensation I*
(`arXiv:2001.07033`):

- `Lemma 2`: measurable sliding-block factors preserve strict stationarity and ergodicity
  (`slidingBlockFactor_isStationaryProcess`, `slidingBlockFactor_isErgodicProcess`).
- `Corollary 2` and `Eq. (23)`: stationarity, ergodicity, and pointwise backward
  recursion of the random quenched limit sequence `ℐ_j = 𝒢_0(β_{j+1}, β_{j+2}, …)`
  (`randomQuenchedLimit_isErgodicProcess`, `randomQuenchedLimit_step`).
- Forward-backward distributional identity `Eq. (24)`
  (`forwardSeq_identDistrib_backwardSeq`, `randomForwardSeq_identDistrib_backwardSeq_zero`) and
  weak convergence of `(P_n)` when `P₀ = δ_h` (`Remark 10`,
  `tendstoInDistribution_randomForwardSeq_diracLaw`).
- `Corollary 3` and `Remark 11`: stationarity, ergodicity, and `0`-`1` law
  for the top-atom weight process `I_j = G_0(β_{j+1}, β_{j+2}, …)` and the dichotomy
  `ℐ(h) > 0` a.s. vs. `ℐ(h) = 0` a.s. (`randomQuenchedMass_isErgodicProcess`,
  `randomQuenchedMass_zero_one_law`, `randomQuenchedLimit_singleton_zero_or_pos_ae`).

## Main declarations

- `Papers.arxiv_2001_07033.randomQuenchedLimit`: random quenched limit process `(ℐ_j)_{j ≥ 0}`.
- `Papers.arxiv_2001_07033.randomQuenchedMass`: random top-atom weight process `(I_j)_{j ≥ 0}`.
- `Papers.arxiv_2001_07033.slidingBlockFactor_isErgodicProcess`: `Lemma 2`.
- `Papers.arxiv_2001_07033.randomQuenchedLimit_isErgodicProcess`,
  `Papers.arxiv_2001_07033.randomQuenchedLimit_step`: `Corollary 2` and `Eq. (23)`.
- `Papers.arxiv_2001_07033.forwardSeq_identDistrib_backwardSeq`,
  `Papers.arxiv_2001_07033.tendstoInDistribution_randomForwardSeq_diracLaw`: `Eq. (24)`
  and `Remark 10`.
- `Papers.arxiv_2001_07033.randomQuenchedMass_isErgodicProcess`,
  `Papers.arxiv_2001_07033.randomQuenchedMass_zero_one_law`,
  `Papers.arxiv_2001_07033.randomQuenchedLimit_singleton_zero_or_pos_ae`: `Corollary 3`
  and `Remark 11`.

## Source correspondence

- Section 4.3.2 (`Lemma 2`, `Corollary 2`, `Eq. (23)`, `Eq. (24)`):
  `slidingBlockFactor_isErgodicProcess`, `randomQuenchedLimit`,
  `randomQuenchedLimit_isErgodicProcess`, `randomQuenchedLimit_step`,
  `forwardSeq_identDistrib_backwardSeq`, `randomForwardSeq_identDistrib_backwardSeq_zero`.
- Section 4.4.2 (`Remark 10`, `Corollary 3`, `Remark 11`):
  `tendstoInDistribution_randomForwardSeq_diracLaw`, `randomQuenchedMass`,
  `randomQuenchedMass_isErgodicProcess`, `randomQuenchedMass_zero_one_law`,
  `randomQuenchedLimit_singleton_zero_or_pos_ae`.

-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology unitInterval
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Papers.arxiv_2001_07033

/-! ### `Lemma 2`: sliding-block factors of stationary and ergodic sequences -/

/-- `Lemma 2` (stationarity): if `(α_j)_{j ≥ 0}` is strictly stationary and `f : S^∞ → S'`
is measurable, then `(f(α_j, α_{j+1}, …))_{j ≥ 0}` is strictly stationary. -/
theorem slidingBlockFactor_isStationaryProcess {Ω S S' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace S']
    {μ : Measure Ω} {α : ℕ → Ω → S} (hα : IsStationaryProcess α μ)
    {f : (ℕ → S) → S'} (hf : Measurable f) :
    IsStationaryProcess (ProbabilityTheory.slidingBlockFactor f α) μ :=
  hα.slidingBlockFactor hf

/-- `Lemma 2` (ergodicity, Kallenberg 1997 Lemma 9.5): if `(α_j)_{j ≥ 0}` is ergodic and
`f : S^∞ → S'` is measurable, then `(f(α_j, α_{j+1}, …))_{j ≥ 0}` is ergodic. -/
theorem slidingBlockFactor_isErgodicProcess {Ω S S' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace S']
    {μ : Measure Ω} {α : ℕ → Ω → S} (hα : IsErgodicProcess α μ)
    {f : (ℕ → S) → S'} (hf : Measurable f) :
    IsErgodicProcess (ProbabilityTheory.slidingBlockFactor f α) μ :=
  hα.slidingBlockFactor hf

/-! ### Helpers for `backwardSeq` / `quenchedLimit` dependence on `(b_1, b_2, …)` -/

private lemma backwardSeq_congr_pos {b₁ b₂ : ℕ → Fitness} (hb : ∀ m ≥ 1, b₁ m = b₂ m)
    (Q Pterm : FitnessLaw) (n j : ℕ) :
    backwardSeq b₁ Q Pterm n j = backwardSeq b₂ Q Pterm n j := by
  by_cases hj : j < n
  · rw [backwardSeq_of_lt _ _ _ hj, backwardSeq_of_lt _ _ _ hj, hb (j + 1) (by omega),
      backwardSeq_congr_pos hb Q Pterm n (j + 1)]
  · rw [backwardSeq_of_ge _ _ _ (not_lt.mp hj), backwardSeq_of_ge _ _ _ (not_lt.mp hj)]
termination_by n - j
decreasing_by omega

private lemma quenchedLimit_congr_pos {b₁ b₂ : ℕ → Fitness} (hb : ∀ m ≥ 1, b₁ m = b₂ m)
    (Q : FitnessLaw) (h : Fitness) (j : ℕ) :
    quenchedLimit b₁ Q h j = quenchedLimit b₂ Q h j := by
  by_cases hvalid : Q ≠ diracLaw 0 ∧ supSupport Q ≤ h ∧ ∀ m, b₁ (m + j + 1) < 1
  · have hb₁ : ∀ m, b₁ (m + 1 + j) < 1 := fun m ↦ by
      have hidx : m + 1 + j = m + j + 1 := by omega
      rw [hidx]; exact hvalid.2.2 m
    have hb₂ : ∀ m, b₂ (m + 1 + j) < 1 := fun m ↦ hb (m + 1 + j) (by omega) ▸ hb₁ m
    rw [quenchedLimit_shift b₁ Q h j, quenchedLimit_shift b₂ Q h j]
    apply ProbabilityMeasure.toMeasure_injective
    ext s hs
    have ht₁ := quenchedLimit_tendsto_apply (fun m ↦ b₁ (m + j)) Q h hvalid.1 hvalid.2.1 hb₁ 0 hs
    have ht₂ := quenchedLimit_tendsto_apply (fun m ↦ b₂ (m + j)) Q h hvalid.1 hvalid.2.1 hb₂ 0 hs
    have heq_seq :
        (fun n ↦ (backwardSeq (fun m ↦ b₁ (m + j)) Q (diracLaw h) n 0 : Measure Fitness) s) =
        fun n ↦ (backwardSeq (fun m ↦ b₂ (m + j)) Q (diracLaw h) n 0 : Measure Fitness) s := by
      ext n; congr 2
      exact backwardSeq_congr_pos (fun m hm ↦ hb (m + j) (by omega)) Q (diracLaw h) n 0
    rw [heq_seq] at ht₁
    exact tendsto_nhds_unique ht₁ ht₂
  · have hvalid₂ : ¬ (Q ≠ diracLaw 0 ∧ supSupport Q ≤ h ∧ ∀ m, b₂ (m + j + 1) < 1) := by
      intro h2; apply hvalid
      refine ⟨h2.1, h2.2.1, fun m ↦ ?_⟩
      rw [hb (m + j + 1) (by omega)]; exact h2.2.2 m
    rw [quenchedLimit_def, quenchedLimit_def]
    split_ifs
    rfl

private lemma forwardSeq_congr_of_le {b₁ b₂ : ℕ → Fitness} {k : ℕ}
    (hb : ∀ m, 1 ≤ m → m ≤ k → b₁ m = b₂ m) (Q P₀ : FitnessLaw) {r : ℕ} (hr : r ≤ k) :
    forwardSeq b₁ Q P₀ r = forwardSeq b₂ Q P₀ r := by
  induction r with
  | zero => rfl
  | succ m ih =>
      rw [forwardSeq_succ, forwardSeq_succ, hb (m + 1) (by omega) hr, ih (by omega)]

private lemma indepFun_const_left {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] (c : α) (X : Ω → β) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IndepFun (fun _ : Ω ↦ c) X μ := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t _ _
  by_cases hc : c ∈ s
  · have hpre : (fun _ : Ω ↦ c) ⁻¹' s = Set.univ := by ext; simp [hc]
    simp [hpre]
  · have hpre : (fun _ : Ω ↦ c) ⁻¹' s = ∅ := by ext; simp [hc]
    simp [hpre]

/-- View `quenchedLimit b Q h 0` as a measurable functional of the shifted sequence
`(b_1, b_2, …)`. -/
def quenchedLimitFromOne (Q : FitnessLaw) (h : Fitness) (a : ℕ → Fitness) : FitnessLaw :=
  quenchedLimit (fun r ↦ a (r - 1)) Q h 0

lemma measurable_quenchedLimitFromOne (Q : FitnessLaw) (h : Fitness) :
    Measurable (quenchedLimitFromOne Q h) := by
  have hcomp : quenchedLimitFromOne Q h =
      (fun b ↦ quenchedLimit b Q h 0) ∘ fun (a : ℕ → Fitness) (r : ℕ) ↦ a (r - 1) := rfl
  rw [hcomp]
  exact (measurable_quenchedLimit Q h 0).comp
    (Measurable.of_eval fun r ↦ measurable_pi_apply (r - 1))

/-- View `quenchedMass b Q h 0` as a measurable functional of the shifted sequence
`(b_1, b_2, …)`. -/
def quenchedMassFromOne (Q : FitnessLaw) (h : Fitness) (a : ℕ → Fitness) : ℝ :=
  quenchedMass (fun r ↦ a (r - 1)) Q h 0

lemma measurable_quenchedMassFromOne (Q : FitnessLaw) (h : Fitness) :
    Measurable (quenchedMassFromOne Q h) := by
  have hcomp : quenchedMassFromOne Q h =
      (fun b ↦ quenchedMass b Q h 0) ∘ fun (a : ℕ → Fitness) (r : ℕ) ↦ a (r - 1) := rfl
  rw [hcomp]
  exact (measurable_quenchedMass Q h 0).comp
    (Measurable.of_eval fun r ↦ measurable_pi_apply (r - 1))

/-! ### Random quenched limits `\mathcal{I}_j`, `Corollary 2`, and `Eq. (24)` -/

/-- Random quenched backward limit `\mathcal{I}_{j,h} := \mathcal{G}_{j,h}(\beta) =
\mathcal{G}_{0,h}(\beta_{j+1}, \beta_{j+2}, \ldots)` (`Section 4.3.2`). -/
def randomQuenchedLimit {Ω : Type*} (β : ℕ → Ω → Fitness) (Q : FitnessLaw) (h : Fitness)
    (j : ℕ) (ω : Ω) : FitnessLaw :=
  quenchedLimit (fun k ↦ β k ω) Q h j

lemma randomQuenchedLimit_def {Ω : Type*} (β : ℕ → Ω → Fitness) (Q : FitnessLaw) (h : Fitness)
    (j : ℕ) (ω : Ω) :
    randomQuenchedLimit β Q h j ω = quenchedLimit (fun k ↦ β k ω) Q h j := rfl

lemma randomQuenchedLimit_eq_slidingBlockFactor {Ω : Type*} (β : ℕ → Ω → Fitness)
    (Q : FitnessLaw) (h : Fitness) (j : ℕ) (ω : Ω) :
    randomQuenchedLimit β Q h j ω =
      ProbabilityTheory.slidingBlockFactor (quenchedLimitFromOne Q h)
        (fun k ω' ↦ β (k + 1) ω') j ω := by
  rw [randomQuenchedLimit, quenchedLimit_shift, ProbabilityTheory.slidingBlockFactor_apply,
    quenchedLimitFromOne]
  refine quenchedLimit_congr_pos (fun m hm ↦ ?_) Q h 0
  simp only [TauCeti.Probability.processShift_apply]
  congr 1; omega

@[fun_prop]
lemma measurable_randomQuenchedLimit {Ω : Type*} [MeasurableSpace Ω]
    {β : ℕ → Ω → Fitness} (hβ : ∀ n, Measurable (β n))
    (Q : FitnessLaw) (h : Fitness) (j : ℕ) :
    Measurable (randomQuenchedLimit β Q h j) :=
  (measurable_quenchedLimit Q h j).comp (Measurable.of_eval hβ)

lemma randomQuenchedLimit_support {Ω : Type*} (β : ℕ → Ω → Fitness)
    (Q : FitnessLaw) (h : Fitness) (j : ℕ) (ω : Ω) :
    (randomQuenchedLimit β Q h j ω : Measure Fitness) (Set.Iic (supSupport Q) ∪ {h})ᶜ = 0 :=
  quenchedLimit_support (fun k ↦ β k ω) Q h j

lemma randomQuenchedLimit_supSupport_le {Ω : Type*} (β : ℕ → Ω → Fitness)
    (Q : FitnessLaw) {h : Fitness} (hQh : supSupport Q ≤ h) (j : ℕ) (ω : Ω) :
    supSupport (randomQuenchedLimit β Q h j ω) ≤ h := by
  rw [supSupport_le_iff]
  refine measure_mono_null (fun x hx ↦ ?_) (randomQuenchedLimit_support β Q h j ω)
  rw [Set.mem_compl_iff, Set.mem_union, not_or, Set.mem_Iic, Set.mem_singleton_iff, not_le]
  rw [Set.mem_Ioi] at hx
  exact ⟨hQh.trans_lt hx, hx.ne'⟩

lemma randomQuenchedLimit_stochOrder_Q {Ω : Type*} (β : ℕ → Ω → Fitness)
    (Q : FitnessLaw) {h : Fitness} (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h)
    (hβ_lt : ∀ n ω, β n ω < 1) (j : ℕ) (ω : Ω) :
    StochOrder Q (randomQuenchedLimit β Q h j ω) := by
  intro x
  have htv := quenchedLimit_tendsto_tv (fun k ↦ β k ω) Q h hQ0 hQh (fun m ↦ hβ_lt _ ω) j
  have ht : Tendsto (fun n ↦ distFunc (backwardSeq (fun k ↦ β k ω) Q (diracLaw h) n j) x)
      atTop (𝓝 (distFunc (randomQuenchedLimit β Q h j ω) x)) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp htv) ε hε] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg tvDist_nonneg] at hn
    exact lt_of_le_of_lt (abs_measureReal_sub_le_tvDist measurableSet_Iic) hn
  refine le_of_tendsto' ht fun n ↦ ?_
  exact backwardSeq_stochOrder_of_le (fun k ↦ β k ω) Q (diracLaw h)
    (StochOrder.le_diracLaw_of_supSupport_le hQh) n j x

lemma meanFitness_randomQuenchedLimit_ge {Ω : Type*} (β : ℕ → Ω → Fitness)
    (Q : FitnessLaw) {h : Fitness} (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h)
    (hβ_lt : ∀ n ω, β n ω < 1) (j : ℕ) (ω : Ω) :
    meanFitness Q ≤ meanFitness (randomQuenchedLimit β Q h j ω) :=
  (randomQuenchedLimit_stochOrder_Q β Q hQ0 hQh hβ_lt j ω).meanFitness_le

lemma meanFitness_randomQuenchedLimit_le {Ω : Type*} (β : ℕ → Ω → Fitness)
    (Q : FitnessLaw) {h : Fitness} (hQh : supSupport Q ≤ h) (j : ℕ) (ω : Ω) :
    meanFitness (randomQuenchedLimit β Q h j ω) ≤ h := by
  have hst := StochOrder.le_diracLaw_of_supSupport_le
    (randomQuenchedLimit_supSupport_le β Q hQh j ω)
  simpa only [meanFitness_diracLaw] using hst.meanFitness_le

lemma meanFitness_randomQuenchedLimit_pos {Ω : Type*} (β : ℕ → Ω → Fitness)
    (Q : FitnessLaw) {h : Fitness} (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h)
    (hβ_lt : ∀ n ω, β n ω < 1) (j : ℕ) (ω : Ω) :
    0 < meanFitness (randomQuenchedLimit β Q h j ω) :=
  lt_of_lt_of_le ((meanFitness_pos_iff Q).mpr hQ0)
    (meanFitness_randomQuenchedLimit_ge β Q hQ0 hQh hβ_lt j ω)

/-- Pointwise backward recursion `Eq. (23)` (`Corollary 2`):
`\mathcal{I}_{j-1} = (1 - \beta_j) \mathrm{sizeBiased}(\mathcal{I}_j) + \beta_j Q` for all
`j ≥ 1`. -/
theorem randomQuenchedLimit_step {Ω : Type*} (β : ℕ → Ω → Fitness)
    (Q : FitnessLaw) {h : Fitness} (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h)
    (hβ_lt : ∀ n ω, β n ω < 1) {j : ℕ} (hj : 1 ≤ j) (ω : Ω) :
    randomQuenchedLimit β Q h (j - 1) ω =
      kingmanStep (β j ω) Q (randomQuenchedLimit β Q h j ω) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  exact quenchedLimit_step (fun m ↦ β m ω) Q h hQ0 hQh (fun m ↦ hβ_lt _ ω) k

/-- `Corollary 2` (ergodicity): if `(\beta_n)_{n \ge 0}` is i.i.d. with law `\mathcal{L}`,
then `(\mathcal{I}_j)_{j \ge 0}` is an ergodic process. -/
theorem randomQuenchedLimit_isErgodicProcess {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {β : ℕ → Ω → Fitness} {ℒ : FitnessLaw}
    (hβ_meas : ∀ n, Measurable (β n)) (hβ_indep : iIndepFun β μ)
    (hβ_law : ∀ n, μ.map (β n) = (ℒ : Measure Fitness))
    (Q : FitnessLaw) (h : Fitness) :
    IsErgodicProcess (randomQuenchedLimit β Q h) μ := by
  have hshift_indep : iIndepFun (fun k ω ↦ β (k + 1) ω) μ :=
    hβ_indep.precomp (g := fun k : ℕ ↦ k + 1) fun _ _ hkl ↦ Nat.succ_inj.mp hkl
  have hshift_ident : ∀ k, IdentDistrib (fun ω ↦ β (k + 1) ω) (fun ω ↦ β 1 ω) μ μ := fun k ↦
    { aemeasurable_fst := (hβ_meas (k + 1)).aemeasurable
      aemeasurable_snd := (hβ_meas 1).aemeasurable
      map_eq := by rw [hβ_law (k + 1), hβ_law 1] }
  have herg_β := isErgodicProcess_of_iIndepFun_identDistrib hshift_indep hshift_ident
  have heq : randomQuenchedLimit β Q h =
      ProbabilityTheory.slidingBlockFactor (quenchedLimitFromOne Q h)
        (fun k ω ↦ β (k + 1) ω) := by
    ext j ω : 2; exact randomQuenchedLimit_eq_slidingBlockFactor β Q h j ω
  rw [heq]
  exact herg_β.slidingBlockFactor (measurable_quenchedLimitFromOne Q h)

/-- `Corollary 2` (strict stationarity): `(\mathcal{I}_j)_{j \ge 0}` is strictly
stationary. -/
theorem randomQuenchedLimit_isStationaryProcess {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {β : ℕ → Ω → Fitness} {ℒ : FitnessLaw}
    (hβ_meas : ∀ n, Measurable (β n)) (hβ_indep : iIndepFun β μ)
    (hβ_law : ∀ n, μ.map (β n) = (ℒ : Measure Fitness))
    (Q : FitnessLaw) (h : Fitness) :
    IsStationaryProcess (randomQuenchedLimit β Q h) μ :=
  (randomQuenchedLimit_isErgodicProcess hβ_meas hβ_indep hβ_law Q h).isStationaryProcess

private lemma measurable_forwardSeq_deterministic (Q : FitnessLaw) (n : ℕ) :
    Measurable (fun p : FitnessLaw × (Fin n → Fitness) ↦
      forwardSeq (fun m ↦ if hm : 1 ≤ m ∧ m ≤ n then p.2 ⟨m - 1, by omega⟩ else 0) Q p.1 n) := by
  induction n with
  | zero => simpa [forwardSeq_zero] using measurable_fst
  | succ k ih =>
      have hk_step : ∀ p : FitnessLaw × (Fin (k + 1) → Fitness),
          forwardSeq (fun m ↦ if hm : 1 ≤ m ∧ m ≤ k + 1 then p.2 ⟨m - 1, by omega⟩ else 0)
            Q p.1 (k + 1) =
          kingmanStep (p.2 ⟨k, Nat.lt_succ_self k⟩) Q
            (forwardSeq (fun m ↦ if hm : 1 ≤ m ∧ m ≤ k then p.2 ⟨m - 1, by omega⟩ else 0)
              Q p.1 k) := by
        intro p
        rw [forwardSeq_succ]
        have hb_top :
            (if hm : 1 ≤ k + 1 ∧ k + 1 ≤ k + 1 then p.2 ⟨k + 1 - 1, by omega⟩ else 0) =
              p.2 ⟨k, Nat.lt_succ_self k⟩ := by
          split_ifs with h
          · simp
          · exact absurd ⟨by omega, le_rfl⟩ h
        rw [hb_top]
        congr 1
        refine forwardSeq_congr_of_le (fun m hm1 hmk ↦ ?_) Q p.1 le_rfl
        split_ifs with h1 h2
        · rfl
        · exact absurd ⟨hm1, hmk⟩ h2
        · exact absurd ⟨hm1, by omega⟩ h1
        · rfl
      simp_rw [hk_step]
      have hproj : Measurable (fun p : FitnessLaw × (Fin (k + 1) → Fitness) ↦
          (p.1, fun i : Fin k ↦ p.2 i.castSucc)) :=
        measurable_fst.prodMk (Measurable.of_eval fun i ↦
          (measurable_pi_apply i.castSucc).comp measurable_snd)
      exact measurable_kingmanStep.comp
        (((measurable_pi_apply ⟨k, Nat.lt_succ_self k⟩).comp measurable_snd).prodMk
          (measurable_const.prodMk (ih.comp hproj)))

private lemma measurable_forwardTraj (Q : FitnessLaw) (n : ℕ) :
    Measurable (fun (p : FitnessLaw × (Fin n → Fitness)) (k : Fin (n + 1)) ↦
      forwardSeq (fun m ↦ if hm : 1 ≤ m ∧ m ≤ n then p.2 ⟨m - 1, by omega⟩ else 0)
        Q p.1 k.val) := by
  refine Measurable.of_eval fun k ↦ ?_
  have hprefix : Measurable (fun p : FitnessLaw × (Fin n → Fitness) ↦
      (p.1, fun i : Fin k.val ↦ p.2 ⟨i.val, by omega⟩)) :=
    measurable_fst.prodMk (Measurable.of_eval fun i ↦
      (measurable_pi_apply (⟨i.val, by omega⟩ : Fin n)).comp measurable_snd)
  have heq : (fun p : FitnessLaw × (Fin n → Fitness) ↦
      forwardSeq (fun m ↦ if hm : 1 ≤ m ∧ m ≤ n then p.2 ⟨m - 1, by omega⟩ else 0) Q p.1 k.val) =
      (fun q : FitnessLaw × (Fin k.val → Fitness) ↦
        forwardSeq (fun m ↦ if hm : 1 ≤ m ∧ m ≤ k.val then q.2 ⟨m - 1, by omega⟩ else 0)
          Q q.1 k.val) ∘
        (fun p : FitnessLaw × (Fin n → Fitness) ↦
          (p.1, fun i : Fin k.val ↦ p.2 ⟨i.val, by omega⟩)) := by
    ext p : 1; dsimp only [Function.comp_def]
    refine forwardSeq_congr_of_le (fun m hm1 hmk ↦ ?_) Q p.1 le_rfl
    split_ifs with h1 h2
    · rfl
    · exact absurd ⟨hm1, hmk⟩ h2
    · exact absurd ⟨hm1, by omega⟩ h1
    · rfl
  rw [heq]
  exact (measurable_forwardSeq_deterministic Q k.val).comp hprefix

private lemma map_iid_fin_eq_infinitePi {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {β : ℕ → Ω → Fitness} {ℒ : FitnessLaw}
    (hβ_meas : ∀ n, Measurable (β n)) (hβ_indep : iIndepFun β μ)
    (hβ_law : ∀ n, μ.map (β n) = (ℒ : Measure Fitness))
    {n : ℕ} (e : Fin n → ℕ) (he : Function.Injective e) :
    μ.map (fun ω (i : Fin n) ↦ β (e i) ω) =
      Measure.infinitePi (fun _ : Fin n ↦ (ℒ : Measure Fitness)) := by
  have hind : iIndepFun (fun i : Fin n ↦ β (e i)) μ := hβ_indep.precomp (g := e) he
  rw [hind.map_fun_eq_infinitePi_map (fun i ↦ hβ_meas (e i))]
  congr 1; ext i : 1; exact hβ_law (e i)

/-- Forward-backward distributional equality `Eq. (24)`: when `P₀` is independent of
`(\beta_m)_{m \ge 1}`, the forward prefix `(P_0, P_1, \ldots, P_n)` has the same joint law as
the reversed finite backward trajectory `(P_n^n, P_{n-1}^n, \ldots, P_0^n)` with `P_n^n = P_0`. -/
theorem forwardSeq_identDistrib_backwardSeq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {β : ℕ → Ω → Fitness} {ℒ : FitnessLaw}
    (hβ_meas : ∀ n, Measurable (β n)) (hβ_indep : iIndepFun β μ)
    (hβ_law : ∀ n, μ.map (β n) = (ℒ : Measure Fitness))
    (Q : FitnessLaw) {P₀ : Ω → FitnessLaw} (hP₀_meas : Measurable P₀)
    (hP₀_indep : IndepFun P₀ (fun ω (k : ℕ) ↦ β (k + 1) ω) μ) (n : ℕ) :
    IdentDistrib
      (fun ω (k : Fin (n + 1)) ↦ RandomForwardSeq β Q P₀ k.val ω)
      (fun ω (k : Fin (n + 1)) ↦ backwardSeq (fun m ↦ β m ω) Q (P₀ ω) n (n - k.val))
      μ μ := by
  let traj := fun (p : FitnessLaw × (Fin n → Fitness)) (k : Fin (n + 1)) ↦
    forwardSeq (fun m ↦ if hm : 1 ≤ m ∧ m ≤ n then p.2 ⟨m - 1, by omega⟩ else 0) Q p.1 k.val
  have htraj_meas : Measurable traj := measurable_forwardTraj Q n
  let selFwd : Ω → Fin n → Fitness := fun ω i ↦ β (i.val + 1) ω
  let selBwd : Ω → Fin n → Fitness := fun ω i ↦ β (n - i.val) ω
  have hselFwd_meas : Measurable selFwd := Measurable.of_eval fun i ↦ hβ_meas (i.val + 1)
  have hselBwd_meas : Measurable selBwd := Measurable.of_eval fun i ↦ hβ_meas (n - i.val)
  have hselFwd_eq : selFwd = (fun (y : ℕ → Fitness) (i : Fin n) ↦ y i.val) ∘
      (fun ω (k : ℕ) ↦ β (k + 1) ω) := by ext ω i; simp [selFwd]
  have hselBwd_eq : selBwd = (fun (y : ℕ → Fitness) (i : Fin n) ↦ y (n - 1 - i.val)) ∘
      (fun ω (k : ℕ) ↦ β (k + 1) ω) := by
    ext ω i; dsimp only [selBwd, Function.comp_def]
    have hidx : n - 1 - i.val + 1 = n - i.val := by omega
    rw [hidx]
  have hindFwd : IndepFun P₀ selFwd μ := by
    rw [hselFwd_eq]
    exact hP₀_indep.comp measurable_id (Measurable.of_eval fun i ↦ measurable_pi_apply _)
  have hindBwd : IndepFun P₀ selBwd μ := by
    rw [hselBwd_eq]
    exact hP₀_indep.comp measurable_id (Measurable.of_eval fun i ↦ measurable_pi_apply _)
  have hlawFwd : μ.map (fun ω ↦ (P₀ ω, selFwd ω)) =
      (μ.map P₀).prod (Measure.infinitePi fun _ : Fin n ↦ (ℒ : Measure Fitness)) := by
    rw [hindFwd.map_prod_eq_prod_map_map hP₀_meas.aemeasurable hselFwd_meas.aemeasurable,
      map_iid_fin_eq_infinitePi hβ_meas hβ_indep hβ_law (fun i : Fin n ↦ i.val + 1)
        fun i j hij ↦ Fin.ext (by dsimp only at hij; omega)]
  have hlawBwd : μ.map (fun ω ↦ (P₀ ω, selBwd ω)) =
      (μ.map P₀).prod (Measure.infinitePi fun _ : Fin n ↦ (ℒ : Measure Fitness)) := by
    rw [hindBwd.map_prod_eq_prod_map_map hP₀_meas.aemeasurable hselBwd_meas.aemeasurable,
      map_iid_fin_eq_infinitePi hβ_meas hβ_indep hβ_law (fun i : Fin n ↦ n - i.val)
        fun i j hij ↦ Fin.ext (by dsimp only at hij; omega)]
  have hfwd_comp : (fun ω (k : Fin (n + 1)) ↦ RandomForwardSeq β Q P₀ k.val ω) =
      traj ∘ (fun ω ↦ (P₀ ω, selFwd ω)) := by
    ext ω k : 2; dsimp only [traj, selFwd, Function.comp_def]; rw [RandomForwardSeq_def]
    refine forwardSeq_congr_of_le (fun m hm1 hmk ↦ ?_) Q (P₀ ω) (Nat.le_of_lt_succ k.isLt)
    split_ifs with h
    · congr 1; omega
    · exact absurd ⟨hm1, by omega⟩ h
  have hbwd_comp :
      (fun ω (k : Fin (n + 1)) ↦ backwardSeq (fun m ↦ β m ω) Q (P₀ ω) n (n - k.val)) =
      traj ∘ (fun ω ↦ (P₀ ω, selBwd ω)) := by
    ext ω k : 2; dsimp only [traj, selBwd, Function.comp_def]
    rw [backwardSeq_eq_forwardSeq_rev (fun m ↦ β m ω) Q (P₀ ω) n k.val
      (Nat.le_of_lt_succ k.isLt)]
    refine forwardSeq_congr_of_le (fun m hm1 hmk ↦ ?_) Q (P₀ ω) (Nat.le_of_lt_succ k.isLt)
    split_ifs with h
    · congr 1; omega
    · exact absurd ⟨hm1, by omega⟩ h
  exact
    { aemeasurable_fst := by
        rw [hfwd_comp]; exact (htraj_meas.comp (hP₀_meas.prodMk hselFwd_meas)).aemeasurable
      aemeasurable_snd := by
        rw [hbwd_comp]; exact (htraj_meas.comp (hP₀_meas.prodMk hselBwd_meas)).aemeasurable
      map_eq := by
        rw [hfwd_comp, hbwd_comp,
          ← Measure.map_map htraj_meas (hP₀_meas.prodMk hselFwd_meas),
          ← Measure.map_map htraj_meas (hP₀_meas.prodMk hselBwd_meas), hlawFwd, hlawBwd] }

/-- Marginal consequence of `Eq. (24)` at horizon `n`: `P_n \stackrel{d}{=} P_0^n`. -/
theorem randomForwardSeq_identDistrib_backwardSeq_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {β : ℕ → Ω → Fitness} {ℒ : FitnessLaw}
    (hβ_meas : ∀ n, Measurable (β n)) (hβ_indep : iIndepFun β μ)
    (hβ_law : ∀ n, μ.map (β n) = (ℒ : Measure Fitness))
    (Q : FitnessLaw) {P₀ : Ω → FitnessLaw} (hP₀_meas : Measurable P₀)
    (hP₀_indep : IndepFun P₀ (fun ω (k : ℕ) ↦ β (k + 1) ω) μ) (n : ℕ) :
    IdentDistrib
      (RandomForwardSeq β Q P₀ n)
      (fun ω ↦ backwardSeq (fun m ↦ β m ω) Q (P₀ ω) n 0)
      μ μ := by
  have h := (forwardSeq_identDistrib_backwardSeq hβ_meas hβ_indep hβ_law Q hP₀_meas
    hP₀_indep n).comp (measurable_pi_apply (Fin.last n))
  simpa only [Function.comp_def, Fin.val_last, Nat.sub_self] using h

@[fun_prop]
lemma measurable_randomForwardSeq {Ω : Type*} [MeasurableSpace Ω]
    {β : ℕ → Ω → Fitness} (hβ : ∀ n, Measurable (β n))
    (Q : FitnessLaw) {P₀ : Ω → FitnessLaw} (hP₀ : Measurable P₀) (n : ℕ) :
    Measurable (RandomForwardSeq β Q P₀ n) := by
  induction n with
  | zero => exact hP₀
  | succ k ih =>
      exact measurable_kingmanStep.comp ((hβ (k + 1)).prodMk (measurable_const.prodMk ih))

/-- `Remark 10`: starting from `P₀ = \delta_h`, the random forward sequence
`(P_n)_{n \ge 0}` converges in distribution to `\mathcal{I}_0 = \mathcal{I}_{0,h}`. -/
theorem tendstoInDistribution_randomForwardSeq_diracLaw {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {β : ℕ → Ω → Fitness} {ℒ : FitnessLaw}
    (hβ_meas : ∀ n, Measurable (β n)) (hβ_indep : iIndepFun β μ)
    (hβ_law : ∀ n, μ.map (β n) = (ℒ : Measure Fitness))
    (hβ_lt : ∀ n ω, β n ω < 1)
    (Q : FitnessLaw) {h : Fitness} (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h) :
    TendstoInDistribution (RandomForwardSeq β Q (fun _ ↦ diracLaw h)) atTop
      (randomQuenchedLimit β Q h 0) (fun _ ↦ μ) μ := by
  have hP₀_indep : IndepFun (fun _ : Ω ↦ diracLaw h) (fun ω (k : ℕ) ↦ β (k + 1) ω) μ :=
    indepFun_const_left (diracLaw h) (fun ω (k : ℕ) ↦ β (k + 1) ω) μ
  have hbwd_ae_meas : ∀ n,
      AEMeasurable (fun ω ↦ backwardSeq (fun m ↦ β m ω) Q (diracLaw h) n 0) μ :=
    fun n ↦ (randomForwardSeq_identDistrib_backwardSeq_zero hβ_meas hβ_indep hβ_law Q
      measurable_const hP₀_indep n).aemeasurable_snd
  have hbwd_tendsto : TendstoInDistribution
      (fun n ω ↦ backwardSeq (fun m ↦ β m ω) Q (diracLaw h) n 0) atTop
      (randomQuenchedLimit β Q h 0) (fun _ ↦ μ) μ :=
    tendstoInDistribution_of_ae_tendsto hbwd_ae_meas
      (measurable_randomQuenchedLimit hβ_meas Q h 0).aemeasurable
      (Eventually.of_forall fun ω ↦
        quenchedLimit_tendsto_weak (fun m ↦ β m ω) Q h hQ0 hQh (fun m ↦ hβ_lt _ ω) 0)
  refine
    { forall_aemeasurable := fun n ↦
        (measurable_randomForwardSeq hβ_meas Q measurable_const n).aemeasurable
      aemeasurable_limit := (measurable_randomQuenchedLimit hβ_meas Q h 0).aemeasurable
      tendsto := ?_ }
  have hmap_eq : (fun n ↦ (⟨μ.map (RandomForwardSeq β Q (fun _ ↦ diracLaw h) n), inferInstance⟩ :
      ProbabilityMeasure FitnessLaw)) =
      fun n ↦ ⟨μ.map (fun ω ↦ backwardSeq (fun m ↦ β m ω) Q (diracLaw h) n 0), inferInstance⟩ := by
    ext n : 2
    exact (randomForwardSeq_identDistrib_backwardSeq_zero hβ_meas hβ_indep hβ_law Q
      measurable_const hP₀_indep n).map_eq
  rw [hmap_eq]
  exact hbwd_tendsto.tendsto

/-! ### Top-atom weight process `(I_j)_{j \ge 0}`: `Corollary 3` &
`Remark 11` -/

/-- Random top-atom weight process `I_{j,h} := G_{j,h}(\beta) = G_{0,h}(\beta_{j+1},
\beta_{j+2}, \ldots)` (`Section 4.4.2`). -/
def randomQuenchedMass {Ω : Type*} (β : ℕ → Ω → Fitness) (Q : FitnessLaw) (h : Fitness)
    (j : ℕ) (ω : Ω) : ℝ :=
  quenchedMass (fun k ↦ β k ω) Q h j

lemma randomQuenchedMass_def {Ω : Type*} (β : ℕ → Ω → Fitness) (Q : FitnessLaw) (h : Fitness)
    (j : ℕ) (ω : Ω) :
    randomQuenchedMass β Q h j ω = quenchedMass (fun k ↦ β k ω) Q h j := rfl

private lemma quenchedMass_congr_pos {b₁ b₂ : ℕ → Fitness} (hb : ∀ m ≥ 1, b₁ m = b₂ m)
    (Q : FitnessLaw) (h : Fitness) :
    quenchedMass b₁ Q h 0 = quenchedMass b₂ Q h 0 := by
  have hmeas : quenchedMutantMeasure (fun m ↦ b₁ (m + 0)) Q h =
      quenchedMutantMeasure (fun m ↦ b₂ (m + 0)) Q h := by
    rw [quenchedMutantMeasure_def, quenchedMutantMeasure_def]
    refine Measure.sum_congr fun j ↦ ?_
    have hprod : (∏ l ∈ Finset.Icc 1 j,
          ENNReal.ofReal ((1 - (b₁ (l + 0) : ℝ)) /
            meanFitness (quenchedLimit (fun m ↦ b₁ (m + 0)) Q h l))) =
        ∏ l ∈ Finset.Icc 1 j,
          ENNReal.ofReal ((1 - (b₂ (l + 0) : ℝ)) /
            meanFitness (quenchedLimit (fun m ↦ b₂ (m + 0)) Q h l)) := by
      refine Finset.prod_congr rfl fun l hl ↦ ?_
      have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
      rw [hb (l + 0) (by omega),
        quenchedLimit_congr_pos (fun m hm ↦ hb (m + 0) (by omega)) Q h l]
    rw [hprod, hb (j + 1 + 0) (by omega)]
  rw [quenchedMass_def, quenchedMass_def, hmeas]

lemma randomQuenchedMass_eq_slidingBlockFactor {Ω : Type*} (β : ℕ → Ω → Fitness)
    (Q : FitnessLaw) (h : Fitness) (j : ℕ) (ω : Ω) :
    randomQuenchedMass β Q h j ω =
      ProbabilityTheory.slidingBlockFactor (quenchedMassFromOne Q h)
        (fun k ω' ↦ β (k + 1) ω') j ω := by
  rw [randomQuenchedMass, quenchedMass_shift, ProbabilityTheory.slidingBlockFactor_apply,
    quenchedMassFromOne]
  refine quenchedMass_congr_pos (fun m hm ↦ ?_) Q h
  simp only [TauCeti.Probability.processShift_apply]
  congr 1; omega

@[fun_prop]
lemma measurable_randomQuenchedMass {Ω : Type*} [MeasurableSpace Ω]
    {β : ℕ → Ω → Fitness} (hβ : ∀ n, Measurable (β n))
    (Q : FitnessLaw) (h : Fitness) (j : ℕ) :
    Measurable (randomQuenchedMass β Q h j) :=
  (measurable_quenchedMass Q h j).comp (Measurable.of_eval hβ)

lemma randomQuenchedMass_nonneg {Ω : Type*} (β : ℕ → Ω → Fitness)
    (Q : FitnessLaw) {h : Fitness} (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h)
    (hβ_lt : ∀ n ω, β n ω < 1) (j : ℕ) (ω : Ω) :
    0 ≤ randomQuenchedMass β Q h j ω := by
  rw [randomQuenchedMass, quenchedMass_shift]
  exact (quenchedMass_eq_one_sub (fun m ↦ β (m + j) ω) Q h hQ0 hQh (fun m ↦ hβ_lt _ ω)).2.1

lemma randomQuenchedMass_le_one {Ω : Type*} (β : ℕ → Ω → Fitness)
    (Q : FitnessLaw) {h : Fitness} (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h)
    (hβ_lt : ∀ n ω, β n ω < 1) (j : ℕ) (ω : Ω) :
    randomQuenchedMass β Q h j ω ≤ 1 := by
  rw [randomQuenchedMass, quenchedMass_shift]
  exact (quenchedMass_eq_one_sub (fun m ↦ β (m + j) ω) Q h hQ0 hQh (fun m ↦ hβ_lt _ ω)).2.2

lemma randomQuenchedMass_eq_singleton {Ω : Type*} (β : ℕ → Ω → Fitness)
    (Q : FitnessLaw) {h : Fitness} (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h)
    (hβ_lt : ∀ n ω, β n ω < 1) (hQ_atom : (Q : Measure Fitness) {h} = 0) (j : ℕ) (ω : Ω) :
    randomQuenchedMass β Q h j ω =
      (randomQuenchedLimit β Q h j ω : Measure Fitness).real {h} := by
  rw [randomQuenchedMass, quenchedMass_shift, randomQuenchedLimit, quenchedLimit_shift]
  exact quenchedMass_eq_singleton (fun m ↦ β (m + j) ω) Q h hQ0 hQh (fun m ↦ hβ_lt _ ω) hQ_atom

/-- `Corollary 3` (part 1): `(I_j)_{j \ge 0}` is an ergodic process. -/
theorem randomQuenchedMass_isErgodicProcess {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {β : ℕ → Ω → Fitness} {ℒ : FitnessLaw}
    (hβ_meas : ∀ n, Measurable (β n)) (hβ_indep : iIndepFun β μ)
    (hβ_law : ∀ n, μ.map (β n) = (ℒ : Measure Fitness))
    (Q : FitnessLaw) (h : Fitness) :
    IsErgodicProcess (randomQuenchedMass β Q h) μ := by
  have hshift_indep : iIndepFun (fun k ω ↦ β (k + 1) ω) μ :=
    hβ_indep.precomp (g := fun k : ℕ ↦ k + 1) fun _ _ hkl ↦ Nat.succ_inj.mp hkl
  have hshift_ident : ∀ k, IdentDistrib (fun ω ↦ β (k + 1) ω) (fun ω ↦ β 1 ω) μ μ := fun k ↦
    { aemeasurable_fst := (hβ_meas (k + 1)).aemeasurable
      aemeasurable_snd := (hβ_meas 1).aemeasurable
      map_eq := by rw [hβ_law (k + 1), hβ_law 1] }
  have herg_β := isErgodicProcess_of_iIndepFun_identDistrib hshift_indep hshift_ident
  have heq : randomQuenchedMass β Q h =
      ProbabilityTheory.slidingBlockFactor (quenchedMassFromOne Q h)
        (fun k ω ↦ β (k + 1) ω) := by
    ext j ω : 2; exact randomQuenchedMass_eq_slidingBlockFactor β Q h j ω
  rw [heq]
  exact herg_β.slidingBlockFactor (measurable_quenchedMassFromOne Q h)

/-- `Corollary 3` (part 1, stationarity): `(I_j)_{j \ge 0}` is strictly stationary. -/
theorem randomQuenchedMass_isStationaryProcess {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {β : ℕ → Ω → Fitness} {ℒ : FitnessLaw}
    (hβ_meas : ∀ n, Measurable (β n)) (hβ_indep : iIndepFun β μ)
    (hβ_law : ∀ n, μ.map (β n) = (ℒ : Measure Fitness))
    (Q : FitnessLaw) (h : Fitness) :
    IsStationaryProcess (randomQuenchedMass β Q h) μ :=
  (randomQuenchedMass_isErgodicProcess hβ_meas hβ_indep hβ_law Q h).isStationaryProcess

/-- `Corollary 3` (part 2, zero-one law): `\P(I_j = 0, \forall j) = \P(I_0 = 0) \in
\{0, 1\}`. -/
theorem randomQuenchedMass_zero_one_law {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {β : ℕ → Ω → Fitness} {ℒ : FitnessLaw}
    (hβ_meas : ∀ n, Measurable (β n)) (hβ_indep : iIndepFun β μ)
    (hβ_law : ∀ n, μ.map (β n) = (ℒ : Measure Fitness))
    (hβ_lt : ∀ n ω, β n ω < 1)
    (Q : FitnessLaw) {h : Fitness} (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h) :
    μ {ω | ∀ j, randomQuenchedMass β Q h j ω = 0} = μ {ω | randomQuenchedMass β Q h 0 ω = 0} ∧
      (μ {ω | randomQuenchedMass β Q h 0 ω = 0} = 0 ∨
        μ {ω | randomQuenchedMass β Q h 0 ω = 0} = 1) := by
  have heq_set : {ω | ∀ j, randomQuenchedMass β Q h j ω = 0} =
      {ω | randomQuenchedMass β Q h 0 ω = 0} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun hall ↦ hall 0, fun h0 j ↦ ?_⟩
    by_contra hne
    have hpos : 0 < randomQuenchedMass β Q h j ω :=
      lt_of_le_of_ne (randomQuenchedMass_nonneg β Q hQ0 hQh hβ_lt j ω) (Ne.symm hne)
    exact ((quenchedMass_pos_iff_zero_pos (fun m ↦ β m ω) Q h hQ0 hQh
      (fun m ↦ hβ_lt _ ω) j).mp hpos).ne' h0
  refine ⟨congrArg μ heq_set, ?_⟩
  let A : Set (ℕ → ℝ) := {x : ℕ → ℝ | ∀ j, x j = 0}
  have hA_meas : MeasurableSet A := by
    have : A = ⋂ j : ℕ, (fun x : ℕ → ℝ ↦ x j) ⁻¹' {0} := by ext x; simp [A]
    rw [this]; exact MeasurableSet.iInter fun j ↦ measurable_pi_apply j (measurableSet_singleton 0)
  let P : Measure (ℕ → ℝ) := TauCeti.Probability.pathLaw μ (randomQuenchedMass β Q h)
  have hP_prob : IsProbabilityMeasure P := by
    dsimp only [P]; rw [TauCeti.Probability.pathLaw_def]; infer_instance
  have hpath_meas : Measurable (fun ω j ↦ randomQuenchedMass β Q h j ω) :=
    Measurable.of_eval fun j ↦ measurable_randomQuenchedMass hβ_meas Q h j
  have hPA : P A = μ {ω | randomQuenchedMass β Q h 0 ω = 0} := by
    dsimp only [P, A]
    rw [TauCeti.Probability.pathLaw_def, Measure.map_apply hpath_meas hA_meas, ← heq_set]
    rfl
  have hae_inv : (TauCeti.Probability.shift ℝ ⁻¹' A : Set (ℕ → ℝ)) =ᵐ[P] A := by
    have hae_path : ∀ᵐ x ∂P, ∀ j, x j = 0 ↔ x 0 = 0 := by
      dsimp only [P]
      rw [TauCeti.Probability.pathLaw_def, ae_map_iff hpath_meas.aemeasurable]
      · refine Eventually.of_forall fun ω j ↦ ⟨fun hj ↦ ?_, fun h0 ↦ ?_⟩
        · by_contra hne
          have hpos : 0 < randomQuenchedMass β Q h 0 ω :=
            lt_of_le_of_ne (randomQuenchedMass_nonneg β Q hQ0 hQh hβ_lt 0 ω) (Ne.symm hne)
          exact ((quenchedMass_pos_iff_zero_pos (fun m ↦ β m ω) Q h hQ0 hQh
            (fun m ↦ hβ_lt _ ω) j).mpr hpos).ne' hj
        · by_contra hne
          have hpos : 0 < randomQuenchedMass β Q h j ω :=
            lt_of_le_of_ne (randomQuenchedMass_nonneg β Q hQ0 hQh hβ_lt j ω) (Ne.symm hne)
          exact ((quenchedMass_pos_iff_zero_pos (fun m ↦ β m ω) Q h hQ0 hQh
            (fun m ↦ hβ_lt _ ω) j).mp hpos).ne' h0
      · have : {x : ℕ → ℝ | ∀ j, x j = 0 ↔ x 0 = 0} =
            ⋂ j : ℕ, ({x | x j = 0} ∩ {x | x 0 = 0}) ∪ ({x | x j ≠ 0} ∩ {x | x 0 ≠ 0}) := by
          ext x; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Set.mem_inter_iff,
            ne_eq]; exact forall_congr' fun j ↦ by tauto
        rw [this]
        refine MeasurableSet.iInter fun j ↦ ?_
        have hm1 : MeasurableSet {x : ℕ → ℝ | x j = 0} :=
          measurable_pi_apply j (measurableSet_singleton 0)
        have hm0 : MeasurableSet {x : ℕ → ℝ | x 0 = 0} :=
          measurable_pi_apply 0 (measurableSet_singleton 0)
        exact (hm1.inter hm0).union (hm1.compl.inter hm0.compl)
    filter_upwards [hae_path] with x hx
    simp only [Set.mem_preimage, TauCeti.Probability.shift_apply, A, Set.mem_ofPred_eq]
    constructor
    · intro hshift j; rw [hx j, ← hx 1]; exact hshift 0
    · intro hall j; rw [hx (j + 1), ← hx 0]; exact hall 0
  have herg := randomQuenchedMass_isErgodicProcess hβ_meas hβ_indep hβ_law Q h
  have h01 := herg.ergodic_shift.prob_eq_zero_or_one hA_meas.nullMeasurableSet hae_inv
  change P A = 0 ∨ P A = 1 at h01
  rwa [hPA] at h01

private lemma quenchedLimit_singleton_pos_of_atom (b : ℕ → Fitness) (Q : FitnessLaw) {h : Fitness}
    (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h) (hb : ∀ m, b (m + 1) < 1)
    (hQ_atom : (Q : Measure Fitness) {h} ≠ 0) :
    0 < (quenchedLimit b Q h 0 : Measure Fitness) {h} := by
  have hQ_pos : 0 < (Q : Measure Fitness) {h} := pos_iff_ne_zero.mpr hQ_atom
  have hh_ne : h ≠ 0 := fun hh0 ↦ hQ0 ((supSupport_eq_zero_iff Q).mp
    (le_antisymm (hh0 ▸ hQh) bot_le))
  have hh_pos : 0 < (h : ℝ) := lt_of_le_of_ne (unitInterval.nonneg h)
    (Subtype.coe_ne_coe.mpr hh_ne).symm
  rw [quenchedLimit_expansion b Q h hQ0 hQh hb, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (measurableSet_singleton h),
    Set.indicator_of_mem (Set.mem_singleton h), Pi.one_apply, mul_one]
  by_cases hG0 : quenchedMass b Q h 0 = 0
  · rw [hG0, ENNReal.ofReal_zero, zero_add]
    have hsum1 := (quenchedMass_eq_one_sub b Q h hQ0 hQh hb).1
    rw [hG0] at hsum1
    have htsum_ne : (∑' k, quenchedMutantWeight b Q h k) ≠ 0 := by
      intro hz; simp_rw [quenchedMutantWeight_def] at hz; rw [hz, sub_zero] at hsum1
      exact zero_ne_one hsum1
    obtain ⟨k, hk_ne⟩ : ∃ k, quenchedMutantWeight b Q h k ≠ 0 := by
      by_contra hall
      have hall' : ∀ k, quenchedMutantWeight b Q h k = 0 := fun k ↦
        by_contra fun hne ↦ hall ⟨k, hne⟩
      simp [hall'] at htsum_ne
    have hk_nn : 0 ≤ quenchedMutantWeight b Q h k :=
      mul_nonneg (Finset.prod_nonneg fun l _ ↦ div_nonneg (unitInterval.one_sub_nonneg _)
        (meanFitness_quenchedLimit_pos b Q h hQ0 hQh hb l).le)
        (mul_nonneg (unitInterval.nonneg _) (moment_nonneg k Q))
    have hk_pos : 0 < quenchedMutantWeight b Q h k := lt_of_le_of_ne hk_nn (Ne.symm hk_ne)
    have hm_pos : 0 < moment k Q := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · exact (moment_pos_iff k hk Q).mpr hQ0
    have hcoeff_pos : 0 < (∏ l ∈ Finset.Icc 1 k,
        (1 - (b l : ℝ)) / meanFitness (quenchedLimit b Q h l)) * (b (k + 1) : ℝ) := by
      by_contra hle
      have hle' : (∏ l ∈ Finset.Icc 1 k,
          (1 - (b l : ℝ)) / meanFitness (quenchedLimit b Q h l)) * (b (k + 1) : ℝ) ≤ 0 :=
        not_lt.mp hle
      have hnonpos : quenchedMutantWeight b Q h k ≤ 0 := by
        rw [quenchedMutantWeight_def, ← mul_assoc]
        exact mul_nonpos_of_nonpos_of_nonneg hle' hm_pos.le
      exact not_lt_of_ge hnonpos hk_pos
    have hQk_pos : 0 < (powerTiltedLaw k Q : Measure Fitness) {h} := by
      rw [coe_powerTiltedLaw_eq_withDensity hm_pos,
        withDensity_apply _ (measurableSet_singleton h), lintegral_singleton,
        ENNReal.mul_pos_iff]
      exact ⟨ENNReal.ofReal_pos.mpr (div_pos (pow_pos hh_pos k) hm_pos), hQ_pos⟩
    rw [quenchedMutantMeasure_def, Measure.sum_apply_of_countable]
    refine lt_of_lt_of_le ?_ (le_tsum (fun j ↦ (((∏ l ∈ Finset.Icc 1 j,
        ENNReal.ofReal ((1 - (b l : ℝ)) / meanFitness (quenchedLimit b Q h l))) *
      ENNReal.ofReal ((b (j + 1) : ℝ) * moment j Q)) •
      (powerTiltedLaw j Q : Measure Fitness)) {h}) k)
    rw [_root_.smul_apply, smul_eq_mul, ENNReal.mul_pos_iff]
    refine ⟨?_, hQk_pos⟩
    have hprod_eq : (∏ l ∈ Finset.Icc 1 k,
          ENNReal.ofReal ((1 - (b l : ℝ)) / meanFitness (quenchedLimit b Q h l))) *
        ENNReal.ofReal ((b (k + 1) : ℝ) * moment k Q) =
        ENNReal.ofReal (((∏ l ∈ Finset.Icc 1 k,
          (1 - (b l : ℝ)) / meanFitness (quenchedLimit b Q h l)) * (b (k + 1) : ℝ)) *
          moment k Q) := by
      rw [← ENNReal.ofReal_prod_of_nonneg (fun l _ ↦ div_nonneg (unitInterval.one_sub_nonneg _)
          (meanFitness_quenchedLimit_pos b Q h hQ0 hQh hb l).le),
        ← ENNReal.ofReal_mul (Finset.prod_nonneg fun l _ ↦
          div_nonneg (unitInterval.one_sub_nonneg _)
            (meanFitness_quenchedLimit_pos b Q h hQ0 hQh hb l).le), mul_assoc]
    rw [hprod_eq]
    exact ENNReal.ofReal_pos.mpr (mul_pos hcoeff_pos hm_pos)
  · have hG0_pos : 0 < quenchedMass b Q h 0 :=
      lt_of_le_of_ne (quenchedMass_eq_one_sub b Q h hQ0 hQh hb).2.1 (Ne.symm hG0)
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hG0_pos) le_self_add

/-- `Remark 11`: either `\mathcal{I}(h) > 0` a.s. or `\mathcal{I}(h) = 0` a.s.
(and when `Q(h) > 0`, necessarily `h = S_Q` and `\mathcal{I}(h) > 0` a.s.). -/
theorem randomQuenchedLimit_singleton_zero_or_pos_ae {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {β : ℕ → Ω → Fitness} {ℒ : FitnessLaw}
    (hβ_meas : ∀ n, Measurable (β n)) (hβ_indep : iIndepFun β μ)
    (hβ_law : ∀ n, μ.map (β n) = (ℒ : Measure Fitness))
    (hβ_lt : ∀ n ω, β n ω < 1)
    (Q : FitnessLaw) {h : Fitness} (hQ0 : Q ≠ diracLaw 0) (hQh : supSupport Q ≤ h) :
    (∀ᵐ ω ∂μ, 0 < (randomQuenchedLimit β Q h 0 ω : Measure Fitness) {h}) ∨
      (∀ᵐ ω ∂μ, (randomQuenchedLimit β Q h 0 ω : Measure Fitness) {h} = 0) := by
  by_cases hQ_atom : (Q : Measure Fitness) {h} = 0
  · rcases (randomQuenchedMass_zero_one_law hβ_meas hβ_indep hβ_law hβ_lt Q hQ0 hQh).2 with h0 | h1
    · left
      have hae_pos : ∀ᵐ ω ∂μ, 0 < randomQuenchedMass β Q h 0 ω := by
        rw [ae_iff]
        have heq : {ω | ¬ 0 < randomQuenchedMass β Q h 0 ω} =
            {ω | randomQuenchedMass β Q h 0 ω = 0} := by
          ext ω; simp only [Set.mem_ofPred_eq, not_lt]
          exact ⟨fun hle ↦ le_antisymm hle (randomQuenchedMass_nonneg β Q hQ0 hQh hβ_lt 0 ω),
            le_of_eq⟩
        rwa [heq]
      filter_upwards [hae_pos] with ω hpos
      rw [randomQuenchedMass_eq_singleton β Q hQ0 hQh hβ_lt hQ_atom 0 ω, Measure.real,
        ENNReal.toReal_pos_iff] at hpos
      exact hpos.1
    · right
      have hm_meas : MeasurableSet {ω | randomQuenchedMass β Q h 0 ω = 0} :=
        measurable_randomQuenchedMass hβ_meas Q h 0 (measurableSet_singleton 0)
      have hae0 : ∀ᵐ ω ∂μ, randomQuenchedMass β Q h 0 ω = 0 := by
        rw [ae_iff]
        have hc := prob_compl_eq_zero_iff hm_meas |>.mpr h1
        simpa [Set.compl_ofPred] using hc
      filter_upwards [hae0] with ω hzero
      rw [randomQuenchedMass_eq_singleton β Q hQ0 hQh hβ_lt hQ_atom 0 ω, Measure.real,
        ENNReal.toReal_eq_zero_iff] at hzero
      exact hzero.resolve_right (measure_ne_top _ _)
  · left
    exact Eventually.of_forall fun ω ↦
      quenchedLimit_singleton_pos_of_atom (fun m ↦ β m ω) Q hQ0 hQh (fun m ↦ hβ_lt _ ω) hQ_atom

end Papers.arxiv_2001_07033
