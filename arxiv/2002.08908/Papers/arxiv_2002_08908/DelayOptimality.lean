module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xingyu Zhou, Ness Shroff, Adam Wierman,
   "Asymptotically Optimal Load Balancing in Large-scale Heterogeneous Systems with Multiple
   Dispatchers", arXiv:2002.08908 (v1), https://arxiv.org/abs/2002.08908v1. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2002_08908.Examples
public import Papers.arxiv_2002_08908.LowerBoundAndUnused
public import Papers.arxiv_2002_08908.StateSpaceCollapse
public import Papers.arxiv_2002_08908.Throughput

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Heavy-Traffic Delay Optimality, Flagship LED Policies, and Non-Vacuity Witnesses

Formalization of Theorem 2 (, `main.tex:32-41`, `proof.tex:337-351`), the
batch-2 Push-Update instability counterexample (`README.md#formalization-notes` Item 3), and the six
flagship LED
policies (`main.tex:54-96`: L-JSQ-Push, L-JSQ-Pull, L-JBA-Push, L-JBA-Pull, L-Pod-Push,
L-Pod-Pull) together with joint non-vacuity witnesses on heterogeneous and homogeneous
heavy-traffic families (`arXiv:2002.08908v1`) under standard Lean axioms.
-/

public section

open Finset Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2002_08908

/-! ### 1. Monotonicity of uniform update bounds and heavy-traffic delay optimality -/

section DelayTheorem

/-- Shrinking a positive uniform update-probability lower bound preserves `HasUniformUpdateProb`. -/
theorem HasUniformUpdateProb.mono {M N : ℕ} {sys : LoadBalancingSystem M N}
    {pol : LEDPolicy M N} {p p' : ℝ} (hp' : 0 < p') (hle : p' ≤ p)
    (hp : HasUniformUpdateProb sys pol p) : HasUniformUpdateProb sys pol p' :=
  hasUniformUpdateProb_iff.mpr ⟨hp', fun z m n ↦
    hle.trans ((hasUniformUpdateProb_iff.mp hp).2 z m n)⟩

/-- Exact heavy-traffic scaled queue-length limit
`lim_{ε ↓ 0} ε E[∑ n, Q̄_n^(ε)] = ζ / 2` under the hypotheses of Theorem 2 (`proof.tex:337-351`). -/
theorem tendsto_heavyTraffic_queueL1 {M N : ℕ} [NeZero N] (fam : HeavyTrafficFamily M N)
    (pol : ℝ → LEDPolicy M N) {δ p : ℝ}
    (hδ : ∀ ε ∈ Set.Ioo 0 fam.ε₀, (pol ε).dispatch.IsDeltaTilted (fam.sys ε).serviceMean δ)
    (hp : ∀ ε ∈ Set.Ioo 0 fam.ε₀, HasUniformUpdateProb (fam.sys ε) (pol ε) p)
    (hzero : ∀ ε ∈ Set.Ioo 0 fam.ε₀, HasZeroQueueUpdateStep (fam.sys ε) (pol ε))
    (π : ∀ ε : ℝ, Measure (ReachableState (fam.sys ε) (pol ε)))
    (hπ : ∀ ε ∈ Set.Ioo 0 fam.ε₀,
      IsProbabilityMeasure (π ε) ∧ (restrictedKernel (fam.sys ε) (pol ε)).Invariant (π ε)) :
    Tendsto (fun ε : ℝ ↦ ε * ∫ z, queueL1 z.1.1 ∂(π ε)) (𝓝[>] 0) (𝓝 (fam.zeta / 2)) := by
  have hopt : IsThroughputOptimalOn fam pol :=
    isThroughputOptimalOn_of_tilted fam pol (fun ε hε ↦ (hδ ε hε).isTilted)
      (fun ε hε ↦ ⟨p, hp ε hε⟩) hzero
  obtain ⟨ε₁, hε₁_mem, L, hL_nn, hcollapse⟩ := prop_state_space_collapse fam pol hδ hp
  let ν : ℝ → Measure ((Fin N → ℕ) × (Fin N → ℕ) × (Fin N → ℕ)) :=
    fun ε ↦ ledStepMeasure (fam.sys ε) (pol ε) (π ε)
  obtain ⟨hu_vec, hu_L1⟩ := lem_unused_service fam pol hopt π hπ
  let B : ℝ → ℝ := fun ε ↦ ∫ x, queueL1 (nextQueue x.1 x.2.1 x.2.2) *
    queueL1 (unusedService x.1 x.2.1 x.2.2) ∂(ν ε)
  have hB_tend : Tendsto B (𝓝[>] 0) (𝓝 0) := by
    let up : ℝ → ℝ := fun ε ↦
      (N : ℝ) * Real.sqrt ((∫ x, ‖queueVec (unusedService x.1 x.2.1 x.2.2)‖ ^ 2 ∂(ν ε)) * L 2)
    have hup_tend : Tendsto up (𝓝[>] 0) (𝓝 0) := by
      have hmul : Tendsto (fun ε ↦
          (∫ x, ‖queueVec (unusedService x.1 x.2.1 x.2.2)‖ ^ 2 ∂(ν ε)) * L 2)
          (𝓝[>] 0) (𝓝 (0 * L 2)) :=
        hu_vec.mul tendsto_const_nhds
      rw [zero_mul] at hmul
      simpa only [up, Function.comp_apply, Real.sqrt_zero, mul_zero] using
        tendsto_const_nhds.mul (Real.continuous_sqrt.continuousAt.tendsto.comp hmul)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_tend
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT hε₁_mem.1) fun _ _ ↦
        integral_nonneg fun _ ↦ mul_nonneg (queueL1_nonneg _) (queueL1_nonneg _))
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT hε₁_mem.1) fun ε hε ↦ ?_)
    have hε_fam : ε ∈ Set.Ioo 0 fam.ε₀ := ⟨hε.1, hε.2.trans hε₁_mem.2⟩
    have hprob := (hπ ε hε_fam).1
    have hinv := (hπ ε hε_fam).2
    have hstat : IsStationaryStep (fam.sys ε) (ν ε) :=
      isStationaryStep_ledStepMeasure (fam.sys ε) (pol ε) hprob hinv
        ((isStableWithFiniteMoments_iff.mp (isThroughputOptimalOn_iff.mp hopt ε hε_fam)).2.2
          (π ε) hprob hinv 2)
    have hcs := stationaryStep_queue_mul_unused_le hstat
    have hperp_eq : (∫ x, ‖queuePerp x.1‖ ^ 2 ∂(ν ε)) = ∫ z, ‖queuePerp z.1.1‖ ^ 2 ∂(π ε) :=
      integral_ledStepMeasure_fst (fam.sys ε) (pol ε) (π ε) (fun q ↦ ‖queuePerp q‖ ^ 2)
    have hperp_bd : (∫ x, ‖queuePerp x.1‖ ^ 2 ∂(ν ε)) ≤ L 2 :=
      hperp_eq.symm ▸ (hcollapse ε hε (π ε) hprob hinv 2).2
    have hu_nn : 0 ≤ ∫ x, ‖queueVec (unusedService x.1 x.2.1 x.2.2)‖ ^ 2 ∂(ν ε) :=
      integral_nonneg fun _ ↦ sq_nonneg _
    exact hcs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left hperp_bd hu_nn)) (Nat.cast_nonneg N))
  let servVar : ℝ := ∑ n : Fin N, variance (fun s : ℕ ↦ (s : ℝ)) (fam.servLaw n).toMeasure
  let rhs : ℝ → ℝ := fun ε ↦
    ((fam.sys ε).totalArrivalVar + servVar + ε ^ 2 + 2 * B ε -
      ∫ x, queueL1 (unusedService x.1 x.2.1 x.2.2) ^ 2 ∂(ν ε)) / 2
  have hrhs_tend : Tendsto rhs (𝓝[>] 0) (𝓝 (fam.zeta / 2)) := by
    have hε_tend : Tendsto (fun ε : ℝ ↦ ε ^ 2) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
      simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    have hB2 : Tendsto (fun ε ↦ 2 * B ε) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul hB_tend
    have hnum :=
      (((fam.hVarTendsto.add (tendsto_const_nhds (x := servVar))).add hε_tend).add hB2).sub hu_L1
    simpa only [rhs, fam.zeta_def, servVar, add_zero, sub_zero] using hnum.div_const 2
  refine hrhs_tend.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT fam.hε₀) fun ε hε ↦ ?_)
  have hprob := (hπ ε hε).1
  have hinv := (hπ ε hε).2
  have hstat : IsStationaryStep (fam.sys ε) (ν ε) :=
    isStationaryStep_ledStepMeasure (fam.sys ε) (pol ε) hprob hinv
      ((isStableWithFiniteMoments_iff.mp (isThroughputOptimalOn_iff.mp hopt ε hε)).2.2
        (π ε) hprob hinv 2)
  have hbal := stationaryStep_queue_balance hstat
  have hq_eq : (∫ x, queueL1 x.1 ∂(ν ε)) = ∫ z, queueL1 z.1.1 ∂(π ε) :=
    integral_ledStepMeasure_fst (fam.sys ε) (pol ε) (π ε) queueL1
  have hserv_var : (fam.sys ε).totalServiceVar = servVar := by
    simp only [servVar, LoadBalancingSystem.totalServiceVar_def, LoadBalancingSystem.serviceVar_def,
      fam.hServ ε hε]
  rw [fam.hSlack ε hε, hq_eq, hserv_var] at hbal
  dsimp only [rhs, B]
  linarith

/-- **Theorem 2 (, `main.tex:32-41`):** any `δ`-tilted LED policy whose
`δ > 0`, uniform positive update probability `p > 0`, and idle zero-queue update hold across
`(0, ε₀)` (with `δ, p` independent of `ε`) is heavy-traffic delay optimal. -/
theorem thm_delay {M N : ℕ} [NeZero N] (fam : HeavyTrafficFamily M N) (pol : ℝ → LEDPolicy M N)
    {δ p : ℝ}
    (hδ : ∀ ε ∈ Set.Ioo 0 fam.ε₀, (pol ε).dispatch.IsDeltaTilted (fam.sys ε).serviceMean δ)
    (hp : ∀ ε ∈ Set.Ioo 0 fam.ε₀, HasUniformUpdateProb (fam.sys ε) (pol ε) p)
    (hzero : ∀ ε ∈ Set.Ioo 0 fam.ε₀, HasZeroQueueUpdateStep (fam.sys ε) (pol ε)) :
    IsHeavyTrafficDelayOptimal fam pol := by
  rw [isHeavyTrafficDelayOptimal_iff]
  refine ⟨isThroughputOptimalOn_of_tilted fam pol (fun ε hε ↦ (hδ ε hε).isTilted)
    (fun ε hε ↦ ⟨p, hp ε hε⟩) hzero, fun π hπ ↦ ?_⟩
  have ht := tendsto_heavyTraffic_queueL1 fam pol hδ hp hzero π hπ
  have heq : Filter.limsup (fun ε : ℝ ↦ ((ε * ∫ z, queueL1 z.1.1 ∂(π ε) : ℝ) : EReal)) (𝓝[>] 0) =
      ((fam.zeta / 2 : ℝ) : EReal) :=
    (continuous_coe_real_ereal.continuousAt.tendsto.comp ht).limsup_eq
  exact heq.le

end DelayTheorem

/-! ### 2. Batch-2 Push-Update instability counterexample (`README.md#formalization-notes` Item
3) -/

section Batch2Instability

/-- **Theorem 1 / Theorem 2 boundary counterexample (`README.md#formalization-notes` Item 3):** on
`sysBatch2`,
`polBatch2` satisfies `0 < slack`, `IsTilted`, and `HasUniformUpdateProb (2 / 5)` yet fails
`IsStableWithFiniteMoments` (hence fails both throughput and heavy-traffic delay optimality). -/
theorem polBatch2_not_isStableWithFiniteMoments :
    ¬ IsStableWithFiniteMoments sysBatch2 polBatch2 := by
  intro hst
  have hpos := (isStableWithFiniteMoments_iff.mp hst).1
  obtain ⟨z₁, hz₁_reach, hnot⟩ := exists_reachable_not_reaches_init_sysBatch2
  let z₀' : ReachableState sysBatch2 polBatch2 := initReachableState sysBatch2 polBatch2
  let z₁' : ReachableState sysBatch2 polBatch2 := ⟨z₁, hz₁_reach⟩
  have hsub := Kernel.reaches_subtype_iff (κ := ledKernel sysBatch2 polBatch2)
    (measurableSet_reachableSet sysBatch2 polBatch2) (isClosedSet_reachableSet sysBatch2 polBatch2)
  have h01 : (restrictedKernel sysBatch2 polBatch2).Reaches z₀' z₁' := by
    rw [restrictedKernel_def, hsub, coe_initReachableState]
    exact mem_reachableSet_iff.mp hz₁_reach
  have hrec : (restrictedKernel sysBatch2 polBatch2).IsRecurrent z₀' := (hpos z₀').isRecurrent
  have h10 : (restrictedKernel sysBatch2 polBatch2).Reaches z₁' z₀' := hrec.reaches_of_reaches h01
  rw [restrictedKernel_def, hsub, coe_initReachableState] at h10
  exact hnot h10

/-- `polBatch2` violates `HasZeroQueueUpdateStep` on `sysBatch2`. -/
theorem polBatch2_not_hasZeroQueueUpdateStep : ¬ HasZeroQueueUpdateStep sysBatch2 polBatch2 :=
  fun hz ↦ polBatch2_not_isStableWithFiniteMoments
    (thm_throughput sysBatch2_slack_pos polBatch2_isTilted polBatch2_hasUniformUpdateProb hz)

end Batch2Instability

/-! ### 3. Flagship LED policies (`main.tex:93`) and optimality theorems -/

section FlagshipPolicies

/-- Fixed per-server mean service rate `μ_n = E[S_n]` along a heavy-traffic family. -/
noncomputable def famServiceMean {M N : ℕ} (fam : HeavyTrafficFamily M N) (n : Fin N) : ℝ :=
  ∫ s : ℕ, (s : ℝ) ∂(fam.servLaw n).toMeasure

lemma famServiceMean_def {M N : ℕ} (fam : HeavyTrafficFamily M N) (n : Fin N) :
    famServiceMean fam n = ∫ s : ℕ, (s : ℝ) ∂(fam.servLaw n).toMeasure := by rfl

theorem sys_serviceMean_eq_famServiceMean {M N : ℕ} (fam : HeavyTrafficFamily M N) {ε : ℝ}
    (hε : ε ∈ Set.Ioo 0 fam.ε₀) : (fam.sys ε).serviceMean = famServiceMean fam := by
  ext n; rw [LoadBalancingSystem.serviceMean_def, famServiceMean_def, fam.hServ ε hε]

theorem famServiceMean_pos {M N : ℕ} (fam : HeavyTrafficFamily M N) (n : Fin N) :
    0 < famServiceMean fam n := by
  have hε : fam.ε₀ / 2 ∈ Set.Ioo 0 fam.ε₀ := ⟨half_pos fam.hε₀, half_lt_self fam.hε₀⟩
  rw [← sys_serviceMean_eq_famServiceMean fam hε]
  exact (fam.sys (fam.ε₀ / 2)).serviceMean_pos n

/-- **L-JSQ-Push** policy (`main.tex:55-60, 77-81, 93`). -/
noncomputable def ljsqPushPolicy {M N : ℕ} [NeZero N] (sel : Fin M → (Fin N → ℕ) → Fin N)
    (hsel : ∀ m est, est (sel m est) = queueMin est) (d : ℕ) (hd1 : 1 ≤ d) (hdN : d ≤ N)
    (pHat : ℝ) (hp0 : 0 < pHat) (hp1 : pHat ≤ 1) : LEDPolicy M N :=
  ⟨ljsqStrategy sel hsel, pushUpdateStrategy M N d hd1 hdN pHat hp0 hp1⟩

lemma ljsqPushPolicy_def {M N : ℕ} [NeZero N] (sel : Fin M → (Fin N → ℕ) → Fin N)
    (hsel : ∀ m est, est (sel m est) = queueMin est) (d : ℕ) (hd1 : 1 ≤ d) (hdN : d ≤ N)
    (pHat : ℝ) (hp0 : 0 < pHat) (hp1 : pHat ≤ 1) :
    ljsqPushPolicy sel hsel d hd1 hdN pHat hp0 hp1 =
      ⟨ljsqStrategy sel hsel, pushUpdateStrategy M N d hd1 hdN pHat hp0 hp1⟩ := by rfl

/-- **L-JSQ-Pull** policy (`main.tex:55-60, 83-93`). -/
noncomputable def ljsqPullPolicy {M N : ℕ} [NeZero M] [NeZero N]
    (sel : Fin M → (Fin N → ℕ) → Fin N) (hsel : ∀ m est, est (sel m est) = queueMin est)
    (pHat : ℝ) (hp0 : 0 < pHat) (hp1 : pHat ≤ 1) : LEDPolicy M N :=
  ⟨ljsqStrategy sel hsel, pullUpdateStrategy M N pHat hp0 hp1⟩

lemma ljsqPullPolicy_def {M N : ℕ} [NeZero M] [NeZero N]
    (sel : Fin M → (Fin N → ℕ) → Fin N) (hsel : ∀ m est, est (sel m est) = queueMin est)
    (pHat : ℝ) (hp0 : 0 < pHat) (hp1 : pHat ≤ 1) :
    ljsqPullPolicy sel hsel pHat hp0 hp1 =
      ⟨ljsqStrategy sel hsel, pullUpdateStrategy M N pHat hp0 hp1⟩ := by rfl

/-- **L-JBA-Push** policy (`main.tex:62-66, 77-81, 93`). -/
noncomputable def ljbaPushPolicy {M N : ℕ} [NeZero N] (μ : Fin N → ℝ) (hμ : ∀ j, 0 < μ j)
    (d : ℕ) (hd1 : 1 ≤ d) (hdN : d ≤ N) (pHat : ℝ) (hp0 : 0 < pHat) (hp1 : pHat ≤ 1) :
    LEDPolicy M N :=
  ⟨ljbaStrategy M N μ hμ, pushUpdateStrategy M N d hd1 hdN pHat hp0 hp1⟩

lemma ljbaPushPolicy_def {M N : ℕ} [NeZero N] (μ : Fin N → ℝ) (hμ : ∀ j, 0 < μ j)
    (d : ℕ) (hd1 : 1 ≤ d) (hdN : d ≤ N) (pHat : ℝ) (hp0 : 0 < pHat) (hp1 : pHat ≤ 1) :
    ljbaPushPolicy μ hμ d hd1 hdN pHat hp0 hp1 =
      ⟨ljbaStrategy M N μ hμ, pushUpdateStrategy M N d hd1 hdN pHat hp0 hp1⟩ := by rfl

/-- **L-JBA-Pull** policy (`main.tex:62-66, 83-93`). -/
noncomputable def ljbaPullPolicy {M N : ℕ} [NeZero M] [NeZero N] (μ : Fin N → ℝ)
    (hμ : ∀ j, 0 < μ j) (pHat : ℝ) (hp0 : 0 < pHat) (hp1 : pHat ≤ 1) : LEDPolicy M N :=
  ⟨ljbaStrategy M N μ hμ, pullUpdateStrategy M N pHat hp0 hp1⟩

lemma ljbaPullPolicy_def {M N : ℕ} [NeZero M] [NeZero N] (μ : Fin N → ℝ)
    (hμ : ∀ j, 0 < μ j) (pHat : ℝ) (hp0 : 0 < pHat) (hp1 : pHat ≤ 1) :
    ljbaPullPolicy μ hμ pHat hp0 hp1 =
      ⟨ljbaStrategy M N μ hμ, pullUpdateStrategy M N pHat hp0 hp1⟩ := by rfl

/-- **L-Pod-Push** policy (`main.tex:69-74, 77-81, 93`). -/
noncomputable def lpodPushPolicy (M N dDis : ℕ) [NeZero N] (hdDis2 : 2 ≤ dDis) (hdDisN : dDis ≤ N)
    (dUpd : ℕ) (hdUpd1 : 1 ≤ dUpd) (hdUpdN : dUpd ≤ N) (pHat : ℝ) (hp0 : 0 < pHat)
    (hp1 : pHat ≤ 1) : LEDPolicy M N :=
  ⟨lpodStrategy M N dDis (by omega) hdDisN, pushUpdateStrategy M N dUpd hdUpd1 hdUpdN pHat hp0 hp1⟩

lemma lpodPushPolicy_def (M N dDis : ℕ) [NeZero N] (hdDis2 : 2 ≤ dDis) (hdDisN : dDis ≤ N)
    (dUpd : ℕ) (hdUpd1 : 1 ≤ dUpd) (hdUpdN : dUpd ≤ N) (pHat : ℝ) (hp0 : 0 < pHat)
    (hp1 : pHat ≤ 1) :
    lpodPushPolicy M N dDis hdDis2 hdDisN dUpd hdUpd1 hdUpdN pHat hp0 hp1 =
      ⟨lpodStrategy M N dDis (by omega) hdDisN,
        pushUpdateStrategy M N dUpd hdUpd1 hdUpdN pHat hp0 hp1⟩ := by rfl

/-- **L-Pod-Pull** policy (`main.tex:69-74, 83-93`). -/
noncomputable def lpodPullPolicy (M N d : ℕ) [NeZero M] [NeZero N] (hd2 : 2 ≤ d) (hdN : d ≤ N)
    (pHat : ℝ) (hp0 : 0 < pHat) (hp1 : pHat ≤ 1) : LEDPolicy M N :=
  ⟨lpodStrategy M N d (by omega) hdN, pullUpdateStrategy M N pHat hp0 hp1⟩

lemma lpodPullPolicy_def (M N d : ℕ) [NeZero M] [NeZero N] (hd2 : 2 ≤ d) (hdN : d ≤ N)
    (pHat : ℝ) (hp0 : 0 < pHat) (hp1 : pHat ≤ 1) :
    lpodPullPolicy M N d hd2 hdN pHat hp0 hp1 =
      ⟨lpodStrategy M N d (by omega) hdN, pullUpdateStrategy M N pHat hp0 hp1⟩ := by rfl

/-- Throughput optimality of **L-JSQ-Push** under clearing (`p₀` may depend on `ε`). -/
theorem ljsqPushPolicy_throughputOptimal {M N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (fam : HeavyTrafficFamily M N) (sel : Fin M → (Fin N → ℕ) → Fin N)
    (hsel : ∀ m est, est (sel m est) = queueMin est) (d : ℕ) (hd1 : 1 ≤ d) (hdN : d ≤ N)
    (pHat : ℝ) (hp0 : 0 < pHat) (hp1 : pHat ≤ 1)
    (hsupp : ∀ ε ∈ Set.Ioo 0 fam.ε₀, ∀ m : Fin M, ∃ a : Fin M → ℕ,
      0 < (fam.sys ε).arrLaw a ∧ 0 < a m ∧
        ∀ n : Fin N, ∃ s : ℕ, totalArrival a ≤ s ∧ 0 < (fam.sys ε).servLaw n s) :
    IsThroughputOptimalOn fam fun _ ↦ ljsqPushPolicy sel hsel d hd1 hdN pHat hp0 hp1 :=
  isThroughputOptimalOn_of_tilted fam _
    (fun ε _ ↦ ljsqStrategy_isTilted hN sel hsel (fam.sys ε).serviceMean_pos)
    (fun ε _ ↦ ⟨_, hasUniformUpdateProb_pushUpdate (fam.sys ε) _ d hd1 hdN pHat hp0 hp1⟩)
    (fun ε hε ↦ hasZeroQueueUpdateStep_pushUpdate (fam.sys ε) _ d hd1 hdN pHat hp0 hp1 (hsupp ε hε))

/-- Heavy-traffic delay optimality of **L-JSQ-Push** under clearing and uniform `p₀Min ≤ p₀(ε)`. -/
theorem ljsqPushPolicy_delayOptimal {M N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (fam : HeavyTrafficFamily M N) (sel : Fin M → (Fin N → ℕ) → Fin N)
    (hsel : ∀ m est, est (sel m est) = queueMin est) (d : ℕ) (hd1 : 1 ≤ d) (hdN : d ≤ N)
    (pHat : ℝ) (hp0 : 0 < pHat) (hp1 : pHat ≤ 1) {p₀Min : ℝ} (hp₀Min : 0 < p₀Min)
    (hp₀ : ∀ ε ∈ Set.Ioo 0 fam.ε₀, p₀Min ≤ (fam.sys ε).p₀)
    (hsupp : ∀ ε ∈ Set.Ioo 0 fam.ε₀, ∀ m : Fin M, ∃ a : Fin M → ℕ,
      0 < (fam.sys ε).arrLaw a ∧ 0 < a m ∧
        ∀ n : Fin N, ∃ s : ℕ, totalArrival a ≤ s ∧ 0 < (fam.sys ε).servLaw n s) :
    IsHeavyTrafficDelayOptimal fam fun _ ↦ ljsqPushPolicy sel hsel d hd1 hdN pHat hp0 hp1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  refine thm_delay fam _ (δ := Finset.univ.inf' Finset.univ_nonempty (famServiceMean fam) /
      ∑ j : Fin N, famServiceMean fam j) (p := p₀Min * pHat * (d : ℝ) / (N : ℝ))
    (fun ε hε ↦ by
      rw [sys_serviceMean_eq_famServiceMean fam hε]
      exact ljsqStrategy_isDeltaTilted hN sel hsel (famServiceMean_pos fam))
    (fun ε hε ↦ (hasUniformUpdateProb_pushUpdate (fam.sys ε) _ d hd1 hdN pHat hp0 hp1).mono
      (by positivity) (by gcongr; exact hp₀ ε hε))
    (fun ε hε ↦ hasZeroQueueUpdateStep_pushUpdate (fam.sys ε) _ d hd1 hdN pHat hp0 hp1 (hsupp ε hε))

/-- Heavy-traffic delay optimality (and throughput optimality) of **L-JSQ-Pull**. -/
theorem ljsqPullPolicy_delayOptimal {M N : ℕ} [NeZero M] [NeZero N] (hN : 2 ≤ N)
    (fam : HeavyTrafficFamily M N) (sel : Fin M → (Fin N → ℕ) → Fin N)
    (hsel : ∀ m est, est (sel m est) = queueMin est) (pHat : ℝ) (hp0 : 0 < pHat)
    (hp1 : pHat ≤ 1) :
    IsHeavyTrafficDelayOptimal fam fun _ ↦ ljsqPullPolicy sel hsel pHat hp0 hp1 :=
  thm_delay fam _ (δ := Finset.univ.inf' Finset.univ_nonempty (famServiceMean fam) /
      ∑ j : Fin N, famServiceMean fam j) (p := pullUpdateLowerBound M fam.servLaw pHat)
    (fun ε hε ↦ by
      rw [sys_serviceMean_eq_famServiceMean fam hε]
      exact ljsqStrategy_isDeltaTilted hN sel hsel (famServiceMean_pos fam))
    (fun ε hε ↦ fam.hServ ε hε ▸
      hasUniformUpdateProb_pullUpdate (fam.sys ε) _ pHat hp0 hp1)
    (fun ε _ ↦ hasZeroQueueUpdateStep_pullUpdate (fam.sys ε) _ pHat hp0 hp1)

theorem ljsqPullPolicy_throughputOptimal {M N : ℕ} [NeZero M] [NeZero N] (hN : 2 ≤ N)
    (fam : HeavyTrafficFamily M N) (sel : Fin M → (Fin N → ℕ) → Fin N)
    (hsel : ∀ m est, est (sel m est) = queueMin est) (pHat : ℝ) (hp0 : 0 < pHat)
    (hp1 : pHat ≤ 1) :
    IsThroughputOptimalOn fam fun _ ↦ ljsqPullPolicy sel hsel pHat hp0 hp1 :=
  (isHeavyTrafficDelayOptimal_iff.mp
    (ljsqPullPolicy_delayOptimal hN fam sel hsel pHat hp0 hp1)).1

/-- Throughput optimality of **L-JBA-Push** under clearing (`p₀` may depend on `ε`). -/
theorem ljbaPushPolicy_throughputOptimal {M N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (fam : HeavyTrafficFamily M N) (d : ℕ) (hd1 : 1 ≤ d) (hdN : d ≤ N) (pHat : ℝ)
    (hp0 : 0 < pHat) (hp1 : pHat ≤ 1)
    (hsupp : ∀ ε ∈ Set.Ioo 0 fam.ε₀, ∀ m : Fin M, ∃ a : Fin M → ℕ,
      0 < (fam.sys ε).arrLaw a ∧ 0 < a m ∧
        ∀ n : Fin N, ∃ s : ℕ, totalArrival a ≤ s ∧ 0 < (fam.sys ε).servLaw n s) :
    IsThroughputOptimalOn fam fun _ ↦
      ljbaPushPolicy (famServiceMean fam) (famServiceMean_pos fam) d hd1 hdN pHat hp0 hp1 :=
  isThroughputOptimalOn_of_tilted fam _
    (fun ε hε ↦ by
      rw [sys_serviceMean_eq_famServiceMean fam hε]
      exact ljbaStrategy_isTilted hN (famServiceMean fam) (famServiceMean_pos fam))
    (fun ε _ ↦ ⟨_, hasUniformUpdateProb_pushUpdate (fam.sys ε) _ d hd1 hdN pHat hp0 hp1⟩)
    (fun ε hε ↦ hasZeroQueueUpdateStep_pushUpdate (fam.sys ε) _ d hd1 hdN pHat hp0 hp1 (hsupp ε hε))

/-- Heavy-traffic delay optimality of **L-JBA-Push** under clearing and uniform `p₀Min ≤ p₀(ε)`. -/
theorem ljbaPushPolicy_delayOptimal {M N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (fam : HeavyTrafficFamily M N) (d : ℕ) (hd1 : 1 ≤ d) (hdN : d ≤ N) (pHat : ℝ)
    (hp0 : 0 < pHat) (hp1 : pHat ≤ 1) {p₀Min : ℝ} (hp₀Min : 0 < p₀Min)
    (hp₀ : ∀ ε ∈ Set.Ioo 0 fam.ε₀, p₀Min ≤ (fam.sys ε).p₀)
    (hsupp : ∀ ε ∈ Set.Ioo 0 fam.ε₀, ∀ m : Fin M, ∃ a : Fin M → ℕ,
      0 < (fam.sys ε).arrLaw a ∧ 0 < a m ∧
        ∀ n : Fin N, ∃ s : ℕ, totalArrival a ≤ s ∧ 0 < (fam.sys ε).servLaw n s) :
    IsHeavyTrafficDelayOptimal fam fun _ ↦
      ljbaPushPolicy (famServiceMean fam) (famServiceMean_pos fam) d hd1 hdN pHat hp0 hp1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  refine thm_delay fam _ (δ := Finset.univ.inf' Finset.univ_nonempty (famServiceMean fam) ^ 2 /
      ((∑ j : Fin N, famServiceMean fam j) *
        (∑ j : Fin N, famServiceMean fam j -
          Finset.univ.inf' Finset.univ_nonempty (famServiceMean fam))))
    (p := p₀Min * pHat * (d : ℝ) / (N : ℝ))
    (fun ε hε ↦ by
      rw [sys_serviceMean_eq_famServiceMean fam hε]
      exact ljbaStrategy_isDeltaTilted hN (famServiceMean fam) (famServiceMean_pos fam))
    (fun ε hε ↦ (hasUniformUpdateProb_pushUpdate (fam.sys ε) _ d hd1 hdN pHat hp0 hp1).mono
      (by positivity) (by gcongr; exact hp₀ ε hε))
    (fun ε hε ↦ hasZeroQueueUpdateStep_pushUpdate (fam.sys ε) _ d hd1 hdN pHat hp0 hp1 (hsupp ε hε))

/-- Heavy-traffic delay optimality (and throughput optimality) of **L-JBA-Pull**. -/
theorem ljbaPullPolicy_delayOptimal {M N : ℕ} [NeZero M] [NeZero N] (hN : 2 ≤ N)
    (fam : HeavyTrafficFamily M N) (pHat : ℝ) (hp0 : 0 < pHat) (hp1 : pHat ≤ 1) :
    IsHeavyTrafficDelayOptimal fam fun _ ↦
      ljbaPullPolicy (famServiceMean fam) (famServiceMean_pos fam) pHat hp0 hp1 :=
  thm_delay fam _ (δ := Finset.univ.inf' Finset.univ_nonempty (famServiceMean fam) ^ 2 /
      ((∑ j : Fin N, famServiceMean fam j) *
        (∑ j : Fin N, famServiceMean fam j -
          Finset.univ.inf' Finset.univ_nonempty (famServiceMean fam))))
    (p := pullUpdateLowerBound M fam.servLaw pHat)
    (fun ε hε ↦ by
      rw [sys_serviceMean_eq_famServiceMean fam hε]
      exact ljbaStrategy_isDeltaTilted hN (famServiceMean fam) (famServiceMean_pos fam))
    (fun ε hε ↦ fam.hServ ε hε ▸
      hasUniformUpdateProb_pullUpdate (fam.sys ε) _ pHat hp0 hp1)
    (fun ε _ ↦ hasZeroQueueUpdateStep_pullUpdate (fam.sys ε) _ pHat hp0 hp1)

theorem ljbaPullPolicy_throughputOptimal {M N : ℕ} [NeZero M] [NeZero N] (hN : 2 ≤ N)
    (fam : HeavyTrafficFamily M N) (pHat : ℝ) (hp0 : 0 < pHat) (hp1 : pHat ≤ 1) :
    IsThroughputOptimalOn fam fun _ ↦
      ljbaPullPolicy (famServiceMean fam) (famServiceMean_pos fam) pHat hp0 hp1 :=
  (isHeavyTrafficDelayOptimal_iff.mp (ljbaPullPolicy_delayOptimal hN fam pHat hp0 hp1)).1

/-- Throughput optimality of **L-Pod-Push** for homogeneous servers (`2 ≤ dDis ≤ N`). -/
theorem lpodPushPolicy_throughputOptimal {M N dDis : ℕ} [NeZero N] (hdDis2 : 2 ≤ dDis)
    (hdDisN : dDis ≤ N) (fam : HeavyTrafficFamily M N) {c : ℝ} (hc : 0 < c)
    (hμ : ∀ j : Fin N, famServiceMean fam j = c) (dUpd : ℕ) (hdUpd1 : 1 ≤ dUpd) (hdUpdN : dUpd ≤ N)
    (pHat : ℝ) (hp0 : 0 < pHat) (hp1 : pHat ≤ 1)
    (hsupp : ∀ ε ∈ Set.Ioo 0 fam.ε₀, ∀ m : Fin M, ∃ a : Fin M → ℕ,
      0 < (fam.sys ε).arrLaw a ∧ 0 < a m ∧
        ∀ n : Fin N, ∃ s : ℕ, totalArrival a ≤ s ∧ 0 < (fam.sys ε).servLaw n s) :
    IsThroughputOptimalOn fam fun _ ↦
      lpodPushPolicy M N dDis hdDis2 hdDisN dUpd hdUpd1 hdUpdN pHat hp0 hp1 :=
  isThroughputOptimalOn_of_tilted fam _
    (fun ε hε ↦ by
      rw [sys_serviceMean_eq_famServiceMean fam hε]
      exact (lpodStrategy_isDeltaTilted hdDis2 hdDisN hc hμ).isTilted)
    (fun ε _ ↦ ⟨_, hasUniformUpdateProb_pushUpdate (fam.sys ε) _ dUpd hdUpd1 hdUpdN pHat hp0 hp1⟩)
    (fun ε hε ↦
      hasZeroQueueUpdateStep_pushUpdate (fam.sys ε) _ dUpd hdUpd1 hdUpdN pHat hp0 hp1 (hsupp ε hε))

/-- Heavy-traffic delay optimality of **L-Pod-Push** for homogeneous servers (`2 ≤ dDis ≤ N`). -/
theorem lpodPushPolicy_delayOptimal {M N dDis : ℕ} [NeZero N] (hdDis2 : 2 ≤ dDis)
    (hdDisN : dDis ≤ N) (fam : HeavyTrafficFamily M N) {c : ℝ} (hc : 0 < c)
    (hμ : ∀ j : Fin N, famServiceMean fam j = c) (dUpd : ℕ) (hdUpd1 : 1 ≤ dUpd) (hdUpdN : dUpd ≤ N)
    (pHat : ℝ) (hp0 : 0 < pHat) (hp1 : pHat ≤ 1) {p₀Min : ℝ} (hp₀Min : 0 < p₀Min)
    (hp₀ : ∀ ε ∈ Set.Ioo 0 fam.ε₀, p₀Min ≤ (fam.sys ε).p₀)
    (hsupp : ∀ ε ∈ Set.Ioo 0 fam.ε₀, ∀ m : Fin M, ∃ a : Fin M → ℕ,
      0 < (fam.sys ε).arrLaw a ∧ 0 < a m ∧
        ∀ n : Fin N, ∃ s : ℕ, totalArrival a ≤ s ∧ 0 < (fam.sys ε).servLaw n s) :
    IsHeavyTrafficDelayOptimal fam fun _ ↦
      lpodPushPolicy M N dDis hdDis2 hdDisN dUpd hdUpd1 hdUpdN pHat hp0 hp1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  refine thm_delay fam _ (δ := 1 / (N : ℝ)) (p := p₀Min * pHat * (dUpd : ℝ) / (N : ℝ))
    (fun ε hε ↦ by
      rw [sys_serviceMean_eq_famServiceMean fam hε]
      exact lpodStrategy_isDeltaTilted hdDis2 hdDisN hc hμ)
    (fun ε hε ↦ (hasUniformUpdateProb_pushUpdate (fam.sys ε) _ dUpd hdUpd1 hdUpdN pHat hp0 hp1).mono
      (by positivity) (by gcongr; exact hp₀ ε hε))
    (fun ε hε ↦
      hasZeroQueueUpdateStep_pushUpdate (fam.sys ε) _ dUpd hdUpd1 hdUpdN pHat hp0 hp1 (hsupp ε hε))

/-- Heavy-traffic delay optimality (and throughput optimality) of **L-Pod-Pull** (`2 ≤ d ≤ N`). -/
theorem lpodPullPolicy_delayOptimal {M N d : ℕ} [NeZero M] [NeZero N] (hd2 : 2 ≤ d) (hdN : d ≤ N)
    (fam : HeavyTrafficFamily M N) {c : ℝ} (hc : 0 < c)
    (hμ : ∀ j : Fin N, famServiceMean fam j = c) (pHat : ℝ) (hp0 : 0 < pHat) (hp1 : pHat ≤ 1) :
    IsHeavyTrafficDelayOptimal fam fun _ ↦ lpodPullPolicy M N d hd2 hdN pHat hp0 hp1 :=
  thm_delay fam _ (δ := 1 / (N : ℝ)) (p := pullUpdateLowerBound M fam.servLaw pHat)
    (fun ε hε ↦ by
      rw [sys_serviceMean_eq_famServiceMean fam hε]
      exact lpodStrategy_isDeltaTilted hd2 hdN hc hμ)
    (fun ε hε ↦ fam.hServ ε hε ▸
      hasUniformUpdateProb_pullUpdate (fam.sys ε) _ pHat hp0 hp1)
    (fun ε _ ↦ hasZeroQueueUpdateStep_pullUpdate (fam.sys ε) _ pHat hp0 hp1)

theorem lpodPullPolicy_throughputOptimal {M N d : ℕ} [NeZero M] [NeZero N] (hd2 : 2 ≤ d)
    (hdN : d ≤ N) (fam : HeavyTrafficFamily M N) {c : ℝ} (hc : 0 < c)
    (hμ : ∀ j : Fin N, famServiceMean fam j = c) (pHat : ℝ) (hp0 : 0 < pHat) (hp1 : pHat ≤ 1) :
    IsThroughputOptimalOn fam fun _ ↦ lpodPullPolicy M N d hd2 hdN pHat hp0 hp1 :=
  (isHeavyTrafficDelayOptimal_iff.mp (lpodPullPolicy_delayOptimal hd2 hdN fam hc hμ pHat hp0 hp1)).1

end FlagshipPolicies

/-! ### 4. Joint non-vacuity witnesses on heterogeneous and homogeneous families -/

section ConcreteWitnesses

/-- **Joint non-vacuity (`L-JSQ-Push`):** on the heterogeneous `M = 2, N = 3` family
`concreteHeavyTrafficFamily`, canonical `L-JSQ-Push` (`d = 1, p̂ = 1/2`) is heavy-traffic delay
optimal (and throughput optimal). -/
theorem concrete_ljsqPush_delayOptimal :
    IsHeavyTrafficDelayOptimal concreteHeavyTrafficFamily fun _ ↦
      ljsqPushPolicy (fun _ est ↦ Tuple.sort est ⟨0, by decide⟩)
        (fun _ est ↦ (isEstSortingPerm_iff.mpr (Tuple.monotone_sort est)).apply_zero_eq_queueMin)
        1 le_rfl (by decide) (1 / 2) (by norm_num) (by norm_num) := by
  let sel : Fin 2 → (Fin 3 → ℕ) → Fin 3 := fun _ est ↦ Tuple.sort est ⟨0, by decide⟩
  have hsel : ∀ m est, est (sel m est) = queueMin est := fun _ est ↦
    (isEstSortingPerm_iff.mpr (Tuple.monotone_sort est)).apply_zero_eq_queueMin
  refine thm_delay concreteHeavyTrafficFamily _
    (δ := Finset.univ.inf' Finset.univ_nonempty (famServiceMean concreteHeavyTrafficFamily) /
      ∑ j : Fin 3, famServiceMean concreteHeavyTrafficFamily j)
    (p := (1 / 6 : ℝ) * (1 / 2) * ((1 : ℕ) : ℝ) / 3)
    (fun ε hε ↦ by
      rw [sys_serviceMean_eq_famServiceMean concreteHeavyTrafficFamily hε]
      exact ljsqStrategy_isDeltaTilted (by decide) sel hsel
        (famServiceMean_pos concreteHeavyTrafficFamily))
    (fun ε hε ↦ (concreteHeavyTrafficFamily_pushUpdate (ljsqStrategy sel hsel) 1 le_rfl (by decide)
      (1 / 2) (by norm_num) (by norm_num) (concreteHeavyTrafficFamily_ε₀ ▸ hε)).1)
    (fun ε hε ↦ (concreteHeavyTrafficFamily_pushUpdate (ljsqStrategy sel hsel) 1 le_rfl (by decide)
      (1 / 2) (by norm_num) (by norm_num) (concreteHeavyTrafficFamily_ε₀ ▸ hε)).2)

/-- **Joint non-vacuity (`L-JSQ-Pull`):** on `concreteHeavyTrafficFamily`, canonical `L-JSQ-Pull`
(`p̂ = 1/2`) is heavy-traffic delay optimal. -/
theorem concrete_ljsqPull_delayOptimal :
    IsHeavyTrafficDelayOptimal concreteHeavyTrafficFamily fun _ ↦
      ljsqPullPolicy (fun _ est ↦ Tuple.sort est ⟨0, by decide⟩)
        (fun _ est ↦ (isEstSortingPerm_iff.mpr (Tuple.monotone_sort est)).apply_zero_eq_queueMin)
        (1 / 2) (by norm_num) (by norm_num) :=
  ljsqPullPolicy_delayOptimal (by decide) concreteHeavyTrafficFamily _ _
    (1 / 2) (by norm_num) (by norm_num)

/-- **Joint non-vacuity (`L-JBA-Push`):** on `concreteHeavyTrafficFamily`, `L-JBA-Push`
(`d = 1, p̂ = 1/2`) is heavy-traffic delay optimal. -/
theorem concrete_ljbaPush_delayOptimal :
    IsHeavyTrafficDelayOptimal concreteHeavyTrafficFamily fun _ ↦
      ljbaPushPolicy (famServiceMean concreteHeavyTrafficFamily)
        (famServiceMean_pos concreteHeavyTrafficFamily) 1 le_rfl (by decide) (1 / 2)
        (by norm_num) (by norm_num) := by
  let μ := famServiceMean concreteHeavyTrafficFamily
  have hμ := famServiceMean_pos concreteHeavyTrafficFamily
  refine thm_delay concreteHeavyTrafficFamily _
    (δ := Finset.univ.inf' Finset.univ_nonempty μ ^ 2 /
      ((∑ j : Fin 3, μ j) * (∑ j : Fin 3, μ j - Finset.univ.inf' Finset.univ_nonempty μ)))
    (p := (1 / 6 : ℝ) * (1 / 2) * ((1 : ℕ) : ℝ) / 3)
    (fun ε hε ↦ by
      rw [sys_serviceMean_eq_famServiceMean concreteHeavyTrafficFamily hε]
      exact ljbaStrategy_isDeltaTilted (by decide) μ hμ)
    (fun ε hε ↦ (concreteHeavyTrafficFamily_pushUpdate (ljbaStrategy 2 3 μ hμ) 1 le_rfl
      (by decide) (1 / 2) (by norm_num) (by norm_num) (concreteHeavyTrafficFamily_ε₀ ▸ hε)).1)
    (fun ε hε ↦ (concreteHeavyTrafficFamily_pushUpdate (ljbaStrategy 2 3 μ hμ) 1 le_rfl
      (by decide) (1 / 2) (by norm_num) (by norm_num) (concreteHeavyTrafficFamily_ε₀ ▸ hε)).2)

/-- **Joint non-vacuity (`L-JBA-Pull`):** on `concreteHeavyTrafficFamily`, `L-JBA-Pull`
(`p̂ = 1/2`) is heavy-traffic delay optimal. -/
theorem concrete_ljbaPull_delayOptimal :
    IsHeavyTrafficDelayOptimal concreteHeavyTrafficFamily fun _ ↦
      ljbaPullPolicy (famServiceMean concreteHeavyTrafficFamily)
        (famServiceMean_pos concreteHeavyTrafficFamily) (1 / 2) (by norm_num) (by norm_num) :=
  ljbaPullPolicy_delayOptimal (by decide) concreteHeavyTrafficFamily
    (1 / 2) (by norm_num) (by norm_num)

private def hArr10 : Fin 2 → ℕ := fun m ↦ if m = 0 then 1 else 0
private def hArr01 : Fin 2 → ℕ := fun m ↦ if m = 1 then 1 else 0
private lemma hArr_ne : (0 : Fin 2 → ℕ) ≠ hArr10 ∧
    (0 : Fin 2 → ℕ) ≠ hArr01 ∧ hArr10 ≠ hArr01 := by decide

private noncomputable def hArrWeight (ε : ℝ) (a : Fin 2 → ℕ) : ℝ :=
  if a = 0 then ε else if a = hArr10 then (1 - ε) / 3 else 2 * (1 - ε) / 3

private lemma sum_hArrSupport (f : (Fin 2 → ℕ) → ℝ) :
    (∑ a ∈ ({0, hArr10, hArr01} : Finset (Fin 2 → ℕ)), f a) =
      f 0 + f hArr10 + f hArr01 := by
  rcases hArr_ne with ⟨h01, h02, h12⟩
  rw [sum_insert (by simp [h01, h02]), sum_insert (by simp [h12]), sum_singleton]; ring

/-- Homogeneous Bernoulli(`1/3`) service `PMF ℕ` on `{0, 1}` for each of `N = 3` servers. -/
noncomputable def homogServPMF : Fin 3 → PMF ℕ := fun _ ↦
  finsetRealPMF {0, 1} (fun s ↦ if s = 1 then 1 / 3 else 2 / 3)
    (fun s _ ↦ by split_ifs <;> norm_num) (by norm_num)

private lemma homogServPMF_mean (n : Fin 3) :
    (∫ s : ℕ, (s : ℝ) ∂(homogServPMF n).toMeasure) = 1 / 3 := by
  rw [homogServPMF, (integral_finsetRealPMF _ _ _ _ fun s : ℕ ↦ (s : ℝ)).2,
    Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)]
  norm_num

/-- Unequal-rate exogenous arrival `PMF (Fin 2 → ℕ)` with `λ₀ = (1 - ε)/3` and
`λ₁ = 2(1 - ε)/3` for `ε ∈ (0, 1/2)`. -/
noncomputable def homogArrPMF (ε : ℝ) (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) : PMF (Fin 2 → ℕ) :=
  finsetRealPMF {0, hArr10, hArr01} (hArrWeight ε)
    (fun a _ ↦ by rcases hε with ⟨_, _⟩; dsimp [hArrWeight]; split_ifs <;> linarith)
    (by rcases hArr_ne with ⟨h01, h02, h12⟩; rw [sum_hArrSupport]
        simp [hArrWeight, h01.symm, h02.symm, h12.symm]; ring)

private lemma integral_homogArrPMF {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (f : (Fin 2 → ℕ) → ℝ) : (∫ a, f a ∂(homogArrPMF ε hε).toMeasure) =
      ε * f 0 + (1 - ε) / 3 * f hArr10 + (2 * (1 - ε) / 3) * f hArr01 := by
  rcases hArr_ne with ⟨h01, h02, h12⟩
  rw [homogArrPMF, (integral_finsetRealPMF _ _ _ _ f).2, sum_hArrSupport]
  simp [hArrWeight, h01.symm, h02.symm, h12.symm]

private lemma totalArrival_hArr : totalArrival hArr10 = 1 ∧ totalArrival hArr01 = 1 := by
  simp [totalArrival_def, hArr10, hArr01]

/-- Concrete homogeneous-server `LoadBalancingSystem 2 3` at slack `ε` (clamped outside
`(0, 1/2)`). -/
noncomputable def homogSystem (ε : ℝ) : LoadBalancingSystem 2 3 :=
  let ε' := if ε ∈ Set.Ioo (0 : ℝ) (1 / 2) then ε else 1 / 4
  have hε' : ε' ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
    dsimp [ε']; split_ifs with h
    · exact h
    · constructor <;> norm_num
  { arrLaw := homogArrPMF ε' hε', servLaw := homogServPMF, p₀ := 1 / 6, hp₀ := by norm_num
    θ₁ := 1, θ₂ := 1, D₁ := Real.exp 1, D₂ := Real.exp 1, hθ₁ := one_pos, hθ₂ := one_pos
    hZeroArr := finsetRealPMF_pos _ _ (by simp) (by simp [hArrWeight]; linarith [hε'.1])
    hArrPos := fun m ↦ by
      have hm (a₀ : Fin 2 → ℕ) (ha₀ : 0 < a₀ m) (hle : 1 / 6 ≤ hArrWeight ε' a₀)
          (ha : a₀ ∈ ({0, hArr10, hArr01} : Finset (Fin 2 → ℕ))) :
          1 / 6 ≤ (homogArrPMF ε' hε').toMeasure.real {a : Fin 2 → ℕ | 0 < a m} := by
        refine hle.trans (le_trans (le_of_eq ?_) (pmf_le_toMeasure_real _ ha₀))
        rw [homogArrPMF, finsetRealPMF_apply]
        simp [ha, ENNReal.toReal_ofReal (show 0 ≤ hArrWeight ε' a₀ by linarith)]
      fin_cases m
      · exact hm hArr10 (by decide)
          (by simp [hArrWeight, hArr_ne.1.symm]; linarith [hε'.2]) (by simp)
      · exact hm hArr01 (by decide)
          (by simp [hArrWeight, hArr_ne.2.1.symm, hArr_ne.2.2.symm]; linarith [hε'.2]) (by simp)
    hLightArr := ⟨(integral_finsetRealPMF _ _ _ _ _).1, by
      rw [integral_homogArrPMF, totalArrival_zero, totalArrival_hArr.1, totalArrival_hArr.2]
      simp only [Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, Real.exp_zero]
      nlinarith [Real.one_le_exp zero_le_one, hε'.1, hε'.2]⟩
    hLightServ := fun n ↦ ⟨(integral_finsetRealPMF _ _ _ _ _).1, by
      rw [homogServPMF, (integral_finsetRealPMF _ _ _ _ _).2,
        Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)]
      simp; nlinarith [Real.one_le_exp zero_le_one]⟩
    hServMeanPos := fun n ↦ by rw [homogServPMF_mean]; norm_num }

private lemma homogSystem_arrLaw {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    (homogSystem ε).arrLaw = homogArrPMF ε hε := by
  dsimp [homogSystem]; split_ifs with h
  · rfl
  · exact absurd hε h

private lemma homogSystem_p₀ (ε : ℝ) : (homogSystem ε).p₀ = 1 / 6 := rfl

private lemma homogSystem_totalArrivalVar {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    (homogSystem ε).totalArrivalVar = (1 - ε) - (1 - ε) ^ 2 := by
  rw [LoadBalancingSystem.totalArrivalVar_def,
    variance_eq_sub (homogSystem ε).memLp_totalArrival_two,
    homogSystem_arrLaw hε, integral_homogArrPMF, integral_homogArrPMF]
  simp [totalArrival_hArr.1, totalArrival_hArr.2]; ring

/-- Concrete homogeneous-server (`μ_n = 1/3`), unequal-dispatcher-load (`M = 2, N = 3`)
heavy-traffic family on `ε ∈ (0, 1/2)`. -/
noncomputable def homogHeavyTrafficFamily : HeavyTrafficFamily 2 3 :=
  { ε₀ := 1 / 2, hε₀ := by norm_num, servLaw := homogServPMF, sys := homogSystem
    hServ := fun _ _ ↦ rfl
    hSlack := fun ε hε ↦ by
      rw [LoadBalancingSystem.slack_def, LoadBalancingSystem.totalServiceMean_def,
        Fin.sum_univ_three, LoadBalancingSystem.totalArrivalMean_def, homogSystem_arrLaw hε,
        integral_homogArrPMF]
      simp only [LoadBalancingSystem.serviceMean_def, show (homogSystem ε).servLaw = homogServPMF
        from rfl, homogServPMF_mean, totalArrival_zero, totalArrival_hArr.1, totalArrival_hArr.2,
        Nat.cast_zero, Nat.cast_one]
      ring
    θ₁ := 1, θ₂ := 1, D₁ := Real.exp 1, D₂ := Real.exp 1
    hUniformLight := fun _ _ ↦ ⟨rfl, rfl, rfl, rfl⟩, σSq := 0
    hVarTendsto := by
      rw [tendsto_congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))
        fun _ hε ↦ homogSystem_totalArrivalVar hε)]
      convert (((by fun_prop : Continuous fun ε : ℝ ↦ (1 - ε) - (1 - ε) ^ 2).continuousAt
        (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)); norm_num }

private lemma homogHeavyTrafficFamily_ε₀ : homogHeavyTrafficFamily.ε₀ = 1 / 2 := by rfl

theorem homogHeavyTrafficFamily_arrivalMean_ne {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    (homogHeavyTrafficFamily.sys ε).arrivalMean 0 ≠
      (homogHeavyTrafficFamily.sys ε).arrivalMean 1 := by
  change (homogSystem ε).arrivalMean 0 ≠ (homogSystem ε).arrivalMean 1
  rw [LoadBalancingSystem.arrivalMean_def, LoadBalancingSystem.arrivalMean_def,
    homogSystem_arrLaw hε, integral_homogArrPMF, integral_homogArrPMF]
  simp only [Pi.zero_apply, Nat.cast_zero, mul_zero, zero_add, hArr10, hArr01,
    show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Nat.cast_one]
  linarith [hε.2]

private lemma homogHeavyTrafficFamily_serviceMean (j : Fin 3) :
    famServiceMean homogHeavyTrafficFamily j = 1 / 3 := by
  rw [famServiceMean_def]; exact homogServPMF_mean j

/-- **Joint non-vacuity (`L-Pod-Push`):** on the homogeneous-server `M = 2, N = 3` family
`homogHeavyTrafficFamily`, `L-Pod-Push` (`d_dis = 2, d_upd = 1, p̂ = 1/2`) is heavy-traffic delay
optimal (and throughput optimal). -/
theorem homog_lpodPush_delayOptimal :
    IsHeavyTrafficDelayOptimal homogHeavyTrafficFamily fun _ ↦
      lpodPushPolicy 2 3 2 (by decide) (by decide) 1 le_rfl (by decide) (1 / 2)
        (by norm_num) (by norm_num) := by
  refine lpodPushPolicy_delayOptimal (by decide) (by decide) homogHeavyTrafficFamily
    (c := 1 / 3) (by norm_num) homogHeavyTrafficFamily_serviceMean 1 le_rfl (by decide) (1 / 2)
    (by norm_num) (by norm_num) (p₀Min := 1 / 6) (by norm_num)
    (fun ε _ ↦ le_of_eq (homogSystem_p₀ ε).symm) fun ε hε m ↦ ?_
  rw [homogHeavyTrafficFamily_ε₀] at hε
  have hs (n : Fin 3) : 0 < homogServPMF n 1 :=
    finsetRealPMF_pos _ _ (by simp) (by norm_num)
  have harr : (homogHeavyTrafficFamily.sys ε).arrLaw = homogArrPMF ε hε := homogSystem_arrLaw hε
  fin_cases m
  · exact ⟨hArr10, harr ▸ finsetRealPMF_pos _ _ (by simp) (by
      simp [hArrWeight, hArr_ne.1.symm]; linarith [hε.2]), by decide,
      fun n ↦ ⟨1, le_of_eq totalArrival_hArr.1, hs n⟩⟩
  · exact ⟨hArr01, harr ▸ finsetRealPMF_pos _ _ (by simp) (by
      simp [hArrWeight, hArr_ne.2.1.symm, hArr_ne.2.2.symm]; linarith [hε.2]), by decide,
      fun n ↦ ⟨1, le_of_eq totalArrival_hArr.2, hs n⟩⟩

/-- **Joint non-vacuity (`L-Pod-Pull`):** on `homogHeavyTrafficFamily`, `L-Pod-Pull`
(`d = 2, p̂ = 1/2`) is heavy-traffic delay optimal. -/
theorem homog_lpodPull_delayOptimal :
    IsHeavyTrafficDelayOptimal homogHeavyTrafficFamily fun _ ↦
      lpodPullPolicy 2 3 2 (by decide) (by decide) (1 / 2) (by norm_num) (by norm_num) :=
  lpodPullPolicy_delayOptimal (by decide) (by decide) homogHeavyTrafficFamily
    (c := 1 / 3) (by norm_num) homogHeavyTrafficFamily_serviceMean (1 / 2)
    (by norm_num) (by norm_num)

end ConcreteWitnesses

end Papers.arxiv_2002_08908
