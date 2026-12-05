module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ranvir Rana, Sreeram Kannan, David Tse,
   Pramod Viswanath, "Free2Shard: Adaptive-adversary-resistant sharding via Dynamic Self
   Allocation", arXiv:2005.09610 (v1), https://arxiv.org/abs/2005.09610. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2005_09610.Defs
public import Papers.arxiv_2005_09610.StrategySpace
public import Papers.arxiv_2005_09610.StochasticProcess
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Discrete-Time Trajectory Process for Distributed Dynamic Self-Allocation (`F2S-dist`)

Formalization of the Ionescu–Tulcea Markov trajectory measure `distTrajMeasure` for the
randomized `F2S-dist` self-allocation policy under an arbitrary adaptive adversary
`RandAdvStrategy`, together with almost-sure node-sum conservation and top-`s` support
restriction (`dynamicSA.tex:189-203`).

## Main declarations

- `Papers.arxiv_2005_09610.DistState`, `Papers.arxiv_2005_09610.RandAdvStrategy`,
  `Papers.arxiv_2005_09610.uniformRandAdvStrategy`: trajectory state spaces and adaptive
  adversarial strategies.
- `Papers.arxiv_2005_09610.trajHist`, `Papers.arxiv_2005_09610.trajAvgFrac`,
  `Papers.arxiv_2005_09610.trajShortfall`, `Papers.arxiv_2005_09610.trajAlloc`: prefix
  trajectory reconstructions.
- `Papers.arxiv_2005_09610.distKernel`, `Papers.arxiv_2005_09610.distTrajMeasure`,
  `Papers.arxiv_2005_09610.isProbabilityMeasure_distTrajMeasure`: Ionescu–Tulcea transition
  kernel and trajectory probability measure.
- `Papers.arxiv_2005_09610.trajEmpPower`, `Papers.arxiv_2005_09610.trajAdvAlloc`,
  `Papers.arxiv_2005_09610.trajRoundFrac`, `Papers.arxiv_2005_09610.trajAvgFracFull`,
  `Papers.arxiv_2005_09610.trajWorstAvgFrac`, `Papers.arxiv_2005_09610.trajDistSq`:
  per-round and cumulative trajectory observables.
- `Papers.arxiv_2005_09610.ae_sum_distState_eq`,
  `Papers.arxiv_2005_09610.ae_not_mem_topSSet_eq_zero`: almost-sure multinomial node-sum
  conservation and top-`s` support restriction along trajectories.

## Source correspondence

- `dynamicSA.tex:189-203`: `DistState`, `RandAdvStrategy`, `distKernel`, `distTrajMeasure`,
  `trajAvgFracFull`, `trajWorstAvgFrac`, `trajDistSq`, `ae_sum_distState_eq`,
  `ae_not_mem_topSSet_eq_zero`.

## Formalization notes

None (the unnormalized Binomial parameter typo at `dynamicSA.tex:200` is documented and
witnessed in `StochasticProcess.lean`).
-/

public section

namespace Papers.arxiv_2005_09610

open MeasureTheory ProbabilityTheory Preorder
open scoped BigOperators ProbabilityTheory

/-! ### Discrete-Time Stochastic Process (Ionescu–Tulcea) -/

/-- State space at time `t` for the randomized distributed DSA process: trivial initial state at
`t = 0`, and honest node count vectors `Option (Fin K) → ℕ` at rounds `t + 1`. -/
@[expose] def DistState (K : ℕ) : ℕ → Type
  | 0 => PUnit
  | _ + 1 => Option (Fin K) → ℕ

instance instMeasurableSpaceDistState (K : ℕ) : ∀ t : ℕ, MeasurableSpace (DistState K t)
  | 0 => inferInstanceAs (MeasurableSpace PUnit)
  | _ + 1 => inferInstanceAs (MeasurableSpace (Option (Fin K) → ℕ))

instance instCountableDistState (K : ℕ) : ∀ t : ℕ, Countable (DistState K t)
  | 0 => inferInstanceAs (Countable PUnit)
  | _ + 1 => inferInstanceAs (Countable (Option (Fin K) → ℕ))

instance instMeasurableSingletonClassDistState (K : ℕ) :
    ∀ t : ℕ, MeasurableSingletonClass (DistState K t)
  | 0 => inferInstanceAs (MeasurableSingletonClass PUnit)
  | _ + 1 => inferInstanceAs (MeasurableSingletonClass (Option (Fin K) → ℕ))

/-- An adaptive adversarial strategy for the randomized distributed dynamic self-allocation game,
choosing a valid adversarial sub-allocation at round `t` given the past `(empPower, adv)` history
of length `t` and the current round's realized honest `empPower`. -/
structure RandAdvStrategy (K : ℕ) (β : ℝ) where
  /-- Adversarial sub-allocation chosen at round `t` given past history and realized honest
  empirical power. -/
  choose : (t : ℕ) → (Fin t → (Fin K → ℝ) × (Fin K → ℝ)) → (Fin K → ℝ) → (Fin K → ℝ)
  /-- Every chosen adversarial sub-allocation has nonnegative coordinates summing to at most `β`.
  -/
  valid : ∀ t hist g, IsSubAdvAlloc K β (choose t hist g)

/-- Uniform static randomized adversarial strategy `β / K` per shard. -/
noncomputable def uniformRandAdvStrategy (K : ℕ) (hK : 0 < K) (β : ℝ) (hβ : 0 ≤ β) :
    RandAdvStrategy K β where
  choose _ _ _ := uniformAlloc K β
  valid _ _ _ := (isAdvAlloc_uniformAlloc hK hβ).isSubAdvAlloc

/-- Reconstruct the length-`t` history of `(empPower, adv)` pairs from a prefix
`x : Π i : Finset.Iic t, DistState K i`. -/
noncomputable def trajHist {K : ℕ} (n : ℕ) (γ : ℝ) {β : ℝ} (a : RandAdvStrategy K β) :
    (t : ℕ) → (Π i : Finset.Iic t, DistState K i) → Fin t → (Fin K → ℝ) × (Fin K → ℝ)
  | 0, _ => Fin.elim0
  | t + 1, x =>
    let x' : Π i : Finset.Iic t, DistState K i := frestrictLe₂ (Nat.le_succ t) x
    let prevHist := trajHist n γ a t x'
    let empPower := shardEmpPower n γ (x ⟨t + 1, Finset.mem_Iic.mpr le_rfl⟩)
    Fin.snoc prevHist (empPower, a.choose t prevHist empPower)

@[simp]
theorem trajHist_zero {K : ℕ} (n : ℕ) (γ : ℝ) {β : ℝ} (a : RandAdvStrategy K β)
    (x : Π i : Finset.Iic 0, DistState K i) :
    trajHist n γ a 0 x = Fin.elim0 := by
  unfold trajHist; rfl

theorem trajHist_succ {K : ℕ} (n : ℕ) (γ : ℝ) {β : ℝ} (a : RandAdvStrategy K β) (t : ℕ)
    (x : Π i : Finset.Iic (t + 1), DistState K i) :
    trajHist n γ a (t + 1) x =
      Fin.snoc (trajHist n γ a t (frestrictLe₂ (Nat.le_succ t) x))
        (shardEmpPower n γ (x ⟨t + 1, Finset.mem_Iic.mpr le_rfl⟩),
          a.choose t (trajHist n γ a t (frestrictLe₂ (Nat.le_succ t) x))
            (shardEmpPower n γ (x ⟨t + 1, Finset.mem_Iic.mpr le_rfl⟩))) := by
  conv_lhs => unfold trajHist

private lemma trajHist_valid {K : ℕ} (n : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) {β : ℝ}
    (a : RandAdvStrategy K β) :
    ∀ (t : ℕ) (x : Π i : Finset.Iic t, DistState K i) (j : Fin t),
      (∀ i, 0 ≤ (trajHist n γ a t x j).1 i) ∧ IsSubAdvAlloc K β (trajHist n γ a t x j).2
  | 0, _, j => Fin.elim0 j
  | t + 1, x, j => by
    rw [trajHist_succ]
    refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · rw [Fin.snoc_last]; exact ⟨fun i ↦ shardEmpPower_nonneg n hγ _ i, a.valid t _ _⟩
    · rw [Fin.snoc_castSucc]; exact trajHist_valid n hγ a t _ j'

/-- Time-averaged honest fraction vector reconstructed from a trajectory prefix up to time `t`.
-/
noncomputable def trajAvgFrac {K : ℕ} (n : ℕ) (γ : ℝ) {β : ℝ} (a : RandAdvStrategy K β)
    (t : ℕ) (x : Π i : Finset.Iic t, DistState K i) : Fin K → ℝ :=
  let hist := trajHist n γ a t x
  avgHonestFrac (fun j ↦ if hj : j < t then (hist ⟨j, hj⟩).1 else 0)
    (fun j ↦ if hj : j < t then (hist ⟨j, hj⟩).2 else 0) t

theorem trajAvgFrac_def {K : ℕ} (n : ℕ) (γ : ℝ) {β : ℝ} (a : RandAdvStrategy K β)
    (t : ℕ) (x : Π i : Finset.Iic t, DistState K i) :
    trajAvgFrac n γ a t x =
      avgHonestFrac (fun j ↦ if hj : j < t then (trajHist n γ a t x ⟨j, hj⟩).1 else 0)
        (fun j ↦ if hj : j < t then (trajHist n γ a t x ⟨j, hj⟩).2 else 0) t := by
  unfold trajAvgFrac; rfl

theorem trajAvgFrac_nonneg {K : ℕ} (n : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) {β : ℝ}
    (a : RandAdvStrategy K β) (t : ℕ) (x : Π i : Finset.Iic t, DistState K i) (i : Fin K) :
    0 ≤ trajAvgFrac n γ a t x i := by
  rw [trajAvgFrac_def]
  refine avgHonestFrac_nonneg (fun j ↦ ?_) (fun j ↦ ?_) t
  · split_ifs with hj
    · exact (trajHist_valid n hγ a t x ⟨j, hj⟩).1 i
    · exact le_rfl
  · split_ifs with hj
    · exact (trajHist_valid n hγ a t x ⟨j, hj⟩).2.nonneg i
    · exact le_rfl

/-- Shortfall vector `shortfallVec h (trajAvgFrac ...)` reconstructed from a prefix up to `t`. -/
noncomputable def trajShortfall {K : ℕ} (n : ℕ) (γ h : ℝ) {β : ℝ}
    (a : RandAdvStrategy K β) (t : ℕ) (x : Π i : Finset.Iic t, DistState K i) : Fin K → ℝ :=
  shortfallVec h (trajAvgFrac n γ a t x)

theorem trajShortfall_def {K : ℕ} (n : ℕ) (γ h : ℝ) {β : ℝ}
    (a : RandAdvStrategy K β) (t : ℕ) (x : Π i : Finset.Iic t, DistState K i) :
    trajShortfall n γ h a t x = shortfallVec h (trajAvgFrac n γ a t x) := by
  unfold trajShortfall; rfl

@[simp]
theorem trajShortfall_apply {K : ℕ} (n : ℕ) (γ h : ℝ) {β : ℝ}
    (a : RandAdvStrategy K β) (t : ℕ) (x : Π i : Finset.Iic t, DistState K i) (i : Fin K) :
    trajShortfall n γ h a t x i = shortfallVec h (trajAvgFrac n γ a t x) i := by
  unfold trajShortfall; rfl

/-- `F2S-dist` honest allocation prescribed at round `t` given prefix `x`. -/
noncomputable def trajAlloc {K : ℕ} (s n : ℕ) (γ q h : ℝ) {β : ℝ}
    (a : RandAdvStrategy K β) (t : ℕ) (x : Π i : Finset.Iic t, DistState K i) : Fin K → ℝ :=
  f2sDistAlloc K s γ q (trajShortfall n γ h a t x)

theorem trajAlloc_def {K : ℕ} (s n : ℕ) (γ q h : ℝ) {β : ℝ}
    (a : RandAdvStrategy K β) (t : ℕ) (x : Π i : Finset.Iic t, DistState K i) :
    trajAlloc s n γ q h a t x = f2sDistAlloc K s γ q (trajShortfall n γ h a t x) := by
  unfold trajAlloc; rfl

theorem isSubHonestAlloc_trajAlloc {K : ℕ} (s n : ℕ) (hs : 0 < s) (hsK : s ≤ K)
    {γ q h β : ℝ} (hγ : 0 < γ) (hq : 0 ≤ q) (a : RandAdvStrategy K β) (t : ℕ)
    (x : Π i : Finset.Iic t, DistState K i) :
    IsSubHonestAlloc K γ (trajAlloc s n γ q h a t x) :=
  isSubHonestAlloc_f2sDistAlloc hs hsK hγ hq fun i ↦ shortfallVec_nonneg h _ i

/-- One-step transition kernel from history up to `t` to round-`(t + 1)` shard node counts. -/
noncomputable def distKernel {K : ℕ} (s n : ℕ) (hs : 0 < s) (hsK : s ≤ K)
    {γ q β : ℝ} (hγ : 0 < γ) (hq : 0 ≤ q) (h : ℝ) (a : RandAdvStrategy K β) (t : ℕ) :
    Kernel (Π i : Finset.Iic t, DistState K i) (DistState K (t + 1)) where
  toFun x := shardCountMeasure n hγ (trajAlloc s n γ q h a t x)
    (isSubHonestAlloc_trajAlloc s n hs hsK hγ hq a t x)
  measurable' := measurable_of_countable _

theorem distKernel_apply {K : ℕ} (s n : ℕ) (hs : 0 < s) (hsK : s ≤ K)
    {γ q β : ℝ} (hγ : 0 < γ) (hq : 0 ≤ q) (h : ℝ) (a : RandAdvStrategy K β) (t : ℕ)
    (x : Π i : Finset.Iic t, DistState K i) :
    distKernel s n hs hsK hγ hq h a t x =
      shardCountMeasure n hγ (trajAlloc s n γ q h a t x)
        (isSubHonestAlloc_trajAlloc s n hs hsK hγ hq a t x) := by
  unfold distKernel; rfl

local instance instIsMarkovKernelDistKernel {K : ℕ} (s n : ℕ) (hs : 0 < s) (hsK : s ≤ K)
    {γ q β : ℝ} (hγ : 0 < γ) (hq : 0 ≤ q) (h : ℝ) (a : RandAdvStrategy K β) (t : ℕ) :
    IsMarkovKernel (distKernel (K := K) s n hs hsK hγ hq h a t) :=
  ⟨fun _x ↦ isProbabilityMeasure_shardCountMeasure n hγ _ _⟩

local instance instIsProbabilityMeasureDiracDistState (K : ℕ) :
    IsProbabilityMeasure
      (@Measure.dirac (DistState K 0) (instMeasurableSpaceDistState K 0) PUnit.unit) :=
  @Measure.dirac.isProbabilityMeasure (DistState K 0) (instMeasurableSpaceDistState K 0)
    PUnit.unit

/-- Ionescu–Tulcea trajectory measure on infinite histories `Π t : ℕ, DistState K t` for the
distributed `F2S-dist` algorithm under adaptive adversary `a`. -/
noncomputable def distTrajMeasure {K : ℕ} (s n : ℕ) (hs : 0 < s) (hsK : s ≤ K)
    {γ q β : ℝ} (hγ : 0 < γ) (hq : 0 ≤ q) (h : ℝ) (a : RandAdvStrategy K β) :
    Measure (Π t : ℕ, DistState K t) :=
  ProbabilityTheory.Kernel.trajMeasure
    (@Measure.dirac (DistState K 0) (instMeasurableSpaceDistState K 0) PUnit.unit)
    (distKernel s n hs hsK hγ hq h a)

theorem distTrajMeasure_def {K : ℕ} (s n : ℕ) (hs : 0 < s) (hsK : s ≤ K)
    {γ q β : ℝ} (hγ : 0 < γ) (hq : 0 ≤ q) (h : ℝ) (a : RandAdvStrategy K β) :
    distTrajMeasure s n hs hsK hγ hq h a =
      ProbabilityTheory.Kernel.trajMeasure
        (@Measure.dirac (DistState K 0) (instMeasurableSpaceDistState K 0) PUnit.unit)
        (distKernel s n hs hsK hγ hq h a) := by
  unfold distTrajMeasure; rfl

theorem isProbabilityMeasure_distTrajMeasure {K : ℕ} (s n : ℕ) (hs : 0 < s) (hsK : s ≤ K)
    {γ q β : ℝ} (hγ : 0 < γ) (hq : 0 ≤ q) (h : ℝ) (a : RandAdvStrategy K β) :
    IsProbabilityMeasure (distTrajMeasure s n hs hsK hγ hq h a) := by
  rw [distTrajMeasure_def]; infer_instance

/-- Empirical honest power vector at round `t` along trajectory `ω`. -/
noncomputable def trajEmpPower {K : ℕ} (n : ℕ) (γ : ℝ) (ω : Π t : ℕ, DistState K t)
    (t : ℕ) : Fin K → ℝ :=
  shardEmpPower n γ (ω (t + 1))

theorem trajEmpPower_def {K : ℕ} (n : ℕ) (γ : ℝ) (ω : Π t : ℕ, DistState K t) (t : ℕ) :
    trajEmpPower n γ ω t = shardEmpPower n γ (ω (t + 1)) := by
  unfold trajEmpPower; rfl

@[simp]
theorem trajEmpPower_apply {K : ℕ} (n : ℕ) (γ : ℝ) (ω : Π t : ℕ, DistState K t) (t : ℕ)
    (i : Fin K) :
    trajEmpPower n γ ω t i = shardEmpPower n γ (ω (t + 1)) i := by
  unfold trajEmpPower; rfl

theorem trajEmpPower_nonneg {K : ℕ} (n : ℕ) {γ : ℝ} (hγ : 0 ≤ γ)
    (ω : Π t : ℕ, DistState K t) (t : ℕ) (i : Fin K) : 0 ≤ trajEmpPower n γ ω t i :=
  shardEmpPower_nonneg n hγ (ω (t + 1)) i

/-- Adversarial sub-allocation chosen at round `t` along trajectory `ω`. -/
noncomputable def trajAdvAlloc {K : ℕ} (n : ℕ) (γ : ℝ) {β : ℝ} (a : RandAdvStrategy K β)
    (ω : Π t : ℕ, DistState K t) (t : ℕ) : Fin K → ℝ :=
  a.choose t (trajHist n γ a t (frestrictLe t ω)) (trajEmpPower n γ ω t)

theorem trajAdvAlloc_def {K : ℕ} (n : ℕ) (γ : ℝ) {β : ℝ} (a : RandAdvStrategy K β)
    (ω : Π t : ℕ, DistState K t) (t : ℕ) :
    trajAdvAlloc n γ a ω t =
      a.choose t (trajHist n γ a t (frestrictLe t ω)) (trajEmpPower n γ ω t) := by
  unfold trajAdvAlloc; rfl

theorem trajAdvAlloc_valid {K : ℕ} (n : ℕ) (γ : ℝ) {β : ℝ} (a : RandAdvStrategy K β)
    (ω : Π t : ℕ, DistState K t) (t : ℕ) : IsSubAdvAlloc K β (trajAdvAlloc n γ a ω t) :=
  a.valid t _ _

/-- Per-round realized honest fraction at round `t` along trajectory `ω`. -/
noncomputable def trajRoundFrac {K : ℕ} (n : ℕ) (γ : ℝ) {β : ℝ} (a : RandAdvStrategy K β)
    (ω : Π t : ℕ, DistState K t) (t : ℕ) : Fin K → ℝ :=
  honestFrac (trajEmpPower n γ ω t) (trajAdvAlloc n γ a ω t)

theorem trajRoundFrac_def {K : ℕ} (n : ℕ) (γ : ℝ) {β : ℝ} (a : RandAdvStrategy K β)
    (ω : Π t : ℕ, DistState K t) (t : ℕ) :
    trajRoundFrac n γ a ω t = honestFrac (trajEmpPower n γ ω t) (trajAdvAlloc n γ a ω t) := by
  unfold trajRoundFrac; rfl

@[simp]
theorem trajRoundFrac_apply {K : ℕ} (n : ℕ) (γ : ℝ) {β : ℝ} (a : RandAdvStrategy K β)
    (ω : Π t : ℕ, DistState K t) (t : ℕ) (i : Fin K) :
    trajRoundFrac n γ a ω t i = honestFrac (trajEmpPower n γ ω t) (trajAdvAlloc n γ a ω t) i := by
  unfold trajRoundFrac; rfl

theorem trajRoundFrac_nonneg {K : ℕ} (n : ℕ) {γ β : ℝ} (hγ : 0 ≤ γ)
    (a : RandAdvStrategy K β) (ω : Π t : ℕ, DistState K t) (t : ℕ) (i : Fin K) :
    0 ≤ trajRoundFrac n γ a ω t i :=
  honestFrac_nonneg (trajEmpPower_nonneg n hγ ω t i) ((trajAdvAlloc_valid n γ a ω t).nonneg i)

theorem trajRoundFrac_le_one {K : ℕ} (n : ℕ) {γ β : ℝ} (hγ : 0 ≤ γ)
    (a : RandAdvStrategy K β) (ω : Π t : ℕ, DistState K t) (t : ℕ) (i : Fin K) :
    trajRoundFrac n γ a ω t i ≤ 1 :=
  honestFrac_le_one (trajEmpPower_nonneg n hγ ω t i) ((trajAdvAlloc_valid n γ a ω t).nonneg i)

/-- Time-averaged honest fraction vector after `t` rounds along trajectory `ω`. -/
noncomputable def trajAvgFracFull {K : ℕ} (n : ℕ) (γ : ℝ) {β : ℝ} (a : RandAdvStrategy K β)
    (ω : Π t : ℕ, DistState K t) (t : ℕ) : Fin K → ℝ :=
  avgHonestFrac (trajEmpPower n γ ω) (trajAdvAlloc n γ a ω) t

theorem trajAvgFracFull_def {K : ℕ} (n : ℕ) (γ : ℝ) {β : ℝ} (a : RandAdvStrategy K β)
    (ω : Π t : ℕ, DistState K t) (t : ℕ) :
    trajAvgFracFull n γ a ω t = avgHonestFrac (trajEmpPower n γ ω) (trajAdvAlloc n γ a ω) t := by
  unfold trajAvgFracFull; rfl

@[simp]
theorem trajAvgFracFull_apply {K : ℕ} (n : ℕ) (γ : ℝ) {β : ℝ} (a : RandAdvStrategy K β)
    (ω : Π t : ℕ, DistState K t) (t : ℕ) (i : Fin K) :
    trajAvgFracFull n γ a ω t i =
      avgHonestFrac (trajEmpPower n γ ω) (trajAdvAlloc n γ a ω) t i := by
  unfold trajAvgFracFull; rfl

theorem trajAvgFracFull_nonneg {K : ℕ} (n : ℕ) {γ β : ℝ} (hγ : 0 ≤ γ)
    (a : RandAdvStrategy K β) (ω : Π t : ℕ, DistState K t) (t : ℕ) (i : Fin K) :
    0 ≤ trajAvgFracFull n γ a ω t i :=
  avgHonestFrac_nonneg (fun j ↦ trajEmpPower_nonneg n hγ ω j i)
    (fun j ↦ (trajAdvAlloc_valid n γ a ω j).nonneg i) t

theorem trajAvgFracFull_le_one {K : ℕ} (n : ℕ) {γ β : ℝ} (hγ : 0 ≤ γ)
    (a : RandAdvStrategy K β) (ω : Π t : ℕ, DistState K t) (t : ℕ) (i : Fin K) :
    trajAvgFracFull n γ a ω t i ≤ 1 :=
  avgHonestFrac_le_one (fun j ↦ trajEmpPower_nonneg n hγ ω j i)
    (fun j ↦ (trajAdvAlloc_valid n γ a ω j).nonneg i) t

theorem trajAvgFracFull_succ_rec {K : ℕ} (n : ℕ) (γ : ℝ) {β : ℝ} (a : RandAdvStrategy K β)
    (ω : Π t : ℕ, DistState K t) (t : ℕ) (i : Fin K) :
    ((t + 1 : ℕ) : ℝ) * trajAvgFracFull n γ a ω (t + 1) i =
      (t : ℝ) * trajAvgFracFull n γ a ω t i + trajRoundFrac n γ a ω t i := by
  rw [trajAvgFracFull_apply, trajAvgFracFull_apply, trajRoundFrac_apply]
  exact avgHonestFrac_succ_rec (trajEmpPower n γ ω) (trajAdvAlloc n γ a ω) t i

/-- Worst-shard time-averaged honest fraction after `t` rounds along trajectory `ω`. -/
noncomputable def trajWorstAvgFrac {K : ℕ} (hK : 0 < K) (n : ℕ) (γ : ℝ) {β : ℝ}
    (a : RandAdvStrategy K β) (ω : Π t : ℕ, DistState K t) (t : ℕ) : ℝ :=
  worstAvgFrac K hK (trajAvgFracFull n γ a ω t)

theorem trajWorstAvgFrac_def {K : ℕ} (hK : 0 < K) (n : ℕ) (γ : ℝ) {β : ℝ}
    (a : RandAdvStrategy K β) (ω : Π t : ℕ, DistState K t) (t : ℕ) :
    trajWorstAvgFrac hK n γ a ω t = worstAvgFrac K hK (trajAvgFracFull n γ a ω t) := by
  unfold trajWorstAvgFrac; rfl

theorem trajWorstAvgFrac_nonneg {K : ℕ} (hK : 0 < K) (n : ℕ) {γ β : ℝ} (hγ : 0 ≤ γ)
    (a : RandAdvStrategy K β) (ω : Π t : ℕ, DistState K t) (t : ℕ) :
    0 ≤ trajWorstAvgFrac hK n γ a ω t := by
  rw [trajWorstAvgFrac_def, le_worstAvgFrac_iff]
  exact fun i ↦ trajAvgFracFull_nonneg n hγ a ω t i

/-- Squared Euclidean distance to `targetSet K h` after `t` rounds along trajectory `ω`. -/
noncomputable def trajDistSq {K : ℕ} (n : ℕ) (γ h : ℝ) {β : ℝ}
    (a : RandAdvStrategy K β) (ω : Π t : ℕ, DistState K t) (t : ℕ) : ℝ :=
  distSqTargetSet K h (trajAvgFracFull n γ a ω t)

theorem trajDistSq_def {K : ℕ} (n : ℕ) (γ h : ℝ) {β : ℝ}
    (a : RandAdvStrategy K β) (ω : Π t : ℕ, DistState K t) (t : ℕ) :
    trajDistSq n γ h a ω t = distSqTargetSet K h (trajAvgFracFull n γ a ω t) := by
  unfold trajDistSq; rfl

@[simp]
theorem trajDistSq_zero {K : ℕ} (n : ℕ) (γ h : ℝ) {β : ℝ} (a : RandAdvStrategy K β)
    (ω : Π t : ℕ, DistState K t) : trajDistSq n γ h a ω 0 = distSqTargetSet K h (fun _ ↦ 0) := by
  rw [trajDistSq_def]; congr 1; ext i; rw [trajAvgFracFull_apply, avgHonestFrac_zero]

theorem trajHist_frestrictLe_eq {K : ℕ} (n : ℕ) (γ : ℝ) {β : ℝ}
    (a : RandAdvStrategy K β) (ω : Π t : ℕ, DistState K t) :
    ∀ (t j : ℕ) (hj : j < t),
      trajHist n γ a t (frestrictLe t ω) ⟨j, hj⟩ =
        (trajEmpPower n γ ω j, trajAdvAlloc n γ a ω j)
  | 0, _, hj => absurd hj (Nat.not_lt_zero _)
  | t + 1, j, hj => by
    have hrest : frestrictLe₂ (Nat.le_succ t) (frestrictLe (t + 1) ω) = frestrictLe t ω := rfl
    have heq : trajHist n γ a (t + 1) (frestrictLe (t + 1) ω) =
        Fin.snoc (trajHist n γ a t (frestrictLe t ω))
          (trajEmpPower n γ ω t, trajAdvAlloc n γ a ω t) := by
      rw [trajHist_succ, hrest]; simp only [trajEmpPower_def, trajAdvAlloc_def]; rfl
    rw [heq]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | hjt
    · have hcast : (⟨j, hj⟩ : Fin (t + 1)) = (⟨j, hlt⟩ : Fin t).castSucc := rfl
      rw [hcast, Fin.snoc_castSucc]; exact trajHist_frestrictLe_eq n γ a ω t j hlt
    · subst hjt
      have hlast : (⟨j, hj⟩ : Fin (j + 1)) = Fin.last j := rfl
      rw [hlast, Fin.snoc_last]

theorem trajAvgFrac_frestrictLe_eq {K : ℕ} (n : ℕ) (γ : ℝ) {β : ℝ}
    (a : RandAdvStrategy K β) (t : ℕ) (ω : Π i : ℕ, DistState K i) :
    trajAvgFrac n γ a t (frestrictLe t ω) = trajAvgFracFull n γ a ω t := by
  ext i
  rw [trajAvgFrac_def, trajAvgFracFull_apply, avgHonestFrac_apply, avgHonestFrac_apply]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjt : j < t := Finset.mem_range.mp hj
  simp only [hjt, ↓reduceDIte, trajHist_frestrictLe_eq n γ a ω t j hjt]

theorem trajShortfall_frestrictLe_eq {K : ℕ} (n : ℕ) (γ h : ℝ) {β : ℝ}
    (a : RandAdvStrategy K β) (t : ℕ) (ω : Π i : ℕ, DistState K i) :
    trajShortfall n γ h a t (frestrictLe t ω) = shortfallVec h (trajAvgFracFull n γ a ω t) := by
  rw [trajShortfall_def, trajAvgFrac_frestrictLe_eq]

private lemma ae_distTrajMeasure_step {K s n : ℕ} (hs : 0 < s) (hsK : s ≤ K)
    {γ q β : ℝ} (hγ : 0 < γ) (hq : 0 ≤ q) (h : ℝ) (a : RandAdvStrategy K β) (t : ℕ)
    {S : Set ((Π i : Finset.Iic t, DistState K i) × DistState K (t + 1))}
    (hS : MeasurableSet S)
    (hκ : ∀ x, ∀ᵐ k ∂(distKernel s n hs hsK hγ hq h a t x), (x, k) ∈ S) :
    ∀ᵐ ω ∂(distTrajMeasure s n hs hsK hγ hq h a), (frestrictLe t ω, ω (t + 1)) ∈ S := by
  let μ := distTrajMeasure s n hs hsK hγ hq h a
  have hμ_prob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_distTrajMeasure s n hs hsK hγ hq h a
  have hprod : ∀ᵐ p ∂((μ.map (frestrictLe t)) ⊗ₘ distKernel s n hs hsK hγ hq h a t),
      p ∈ S := by
    rw [ae_iff]
    change ((μ.map (frestrictLe t)) ⊗ₘ distKernel s n hs hsK hγ hq h a t) Sᶜ = 0
    rw [Measure.compProd_apply hS.compl]
    exact lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun x ↦ ae_iff.mp (hκ x))
  have hmap : (μ.map (frestrictLe t)) ⊗ₘ distKernel s n hs hsK hγ hq h a t =
      μ.map (fun ω : Π i : ℕ, DistState K i ↦ (frestrictLe t ω, ω (t + 1))) := by
    dsimp only [μ]; rw [distTrajMeasure_def]
    exact ProbabilityTheory.Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
  rw [hmap] at hprod
  exact ae_of_ae_map (by fun_prop : AEMeasurable
    (fun ω : Π i : ℕ, DistState K i ↦ (frestrictLe t ω, ω (t + 1))) _) hprod

theorem ae_shardCountMeasure_eq_zero {K n : ℕ} {γ : ℝ} (hγ : 0 < γ) (T : Finset (Fin K))
    {g : Fin K → ℝ} (hg : IsSubHonestAlloc K γ g) (hzero : ∀ i ∉ T, g i = 0) :
    ∀ᵐ k ∂(shardCountMeasure n hγ g hg), ∀ i : Fin K, i ∉ T → k (some i) = 0 := by
  let Bad : Set (Option (Fin K) → ℕ) := {k | ∃ i : Fin K, i ∉ T ∧ k (some i) ≠ 0}
  have hnull : shardCountMeasure n hγ g hg Bad = 0 := by
    rw [← Set.biUnion_of_singleton Bad]
    refine (measure_biUnion_null_iff (Set.to_countable Bad)).mpr fun k ⟨i, hi_not, hki⟩ ↦ ?_
    rw [shardCountMeasure_def]
    by_contra hne
    have hmem := (TauCeti.Probability.multinomialMeasure_singleton_ne_zero_iff n
      (allocToSimplex hγ g hg) k).mp hne
    apply hmem.2 (some i) hki
    apply NNReal.coe_injective
    simp [allocToSimplex_coe_some, hzero i hi_not]
  rw [ae_iff]; convert hnull using 2; ext k; simp [Bad]

/-- Along `distTrajMeasure`, every round `t + 1` has total honest node count equal to `n`
almost surely. -/
theorem ae_sum_distState_eq {K : ℕ} (s n : ℕ) (hs : 0 < s) (hsK : s ≤ K)
    {γ q β : ℝ} (hγ : 0 < γ) (hq : 0 ≤ q) (h : ℝ) (a : RandAdvStrategy K β) :
    ∀ᵐ ω ∂(distTrajMeasure s n hs hsK hγ hq h a),
      ∀ t : ℕ, ∑ z : Option (Fin K), ω (t + 1) z = n := by
  rw [ae_all_iff]
  intro t
  refine ae_distTrajMeasure_step hs hsK hγ hq h a t
    (.of_discrete : MeasurableSet {p : (Π i : Finset.Iic t, DistState K i) ×
      DistState K (t + 1) | ∑ z : Option (Fin K), p.2 z = n}) fun x ↦ ?_
  have hae : ∀ᵐ k ∂(shardCountMeasure n hγ (trajAlloc s n γ q h a t x)
      (isSubHonestAlloc_trajAlloc s n hs hsK hγ hq a t x)),
      ∑ z : Option (Fin K), k z = n := by
    rw [shardCountMeasure_def, ae_iff]
    have hp := isProbabilityMeasure_shardCountMeasure n hγ (trajAlloc s n γ q h a t x)
      (isSubHonestAlloc_trajAlloc s n hs hsK hγ hq a t x)
    rw [shardCountMeasure_def] at hp
    have h1 := TauCeti.Probability.multinomialMeasure_sum_eq n
      (allocToSimplex hγ (trajAlloc s n γ q h a t x)
        (isSubHonestAlloc_trajAlloc s n hs hsK hγ hq a t x))
    have hcompl := measure_compl
      (.of_discrete : MeasurableSet {k : Option (Fin K) → ℕ | ∑ i, k i = n})
      (measure_ne_top (TauCeti.Probability.multinomialMeasure n
        (allocToSimplex hγ (trajAlloc s n γ q h a t x)
          (isSubHonestAlloc_trajAlloc s n hs hsK hγ hq a t x))) _)
    rw [h1, measure_univ, tsub_self] at hcompl
    convert hcompl using 2
  rw [distKernel_apply]; exact hae

/-- Along `distTrajMeasure`, honest nodes are almost surely allocated only to the top `s`
shortfall coordinates `topSSet s u_t`. -/
theorem ae_not_mem_topSSet_eq_zero {K : ℕ} (s n : ℕ) (hs : 0 < s) (hsK : s ≤ K)
    {γ q β : ℝ} (hγ : 0 < γ) (hq : 0 ≤ q) (h : ℝ) (a : RandAdvStrategy K β) :
    ∀ᵐ ω ∂(distTrajMeasure s n hs hsK hγ hq h a),
      ∀ t : ℕ, ∀ i : Fin K,
        i ∉ topSSet s (trajShortfall n γ h a t (frestrictLe t ω)) → ω (t + 1) (some i) = 0 := by
  rw [ae_all_iff]
  intro t
  refine ae_distTrajMeasure_step hs hsK hγ hq h a t
    (.of_discrete : MeasurableSet {p : (Π i : Finset.Iic t, DistState K i) ×
      DistState K (t + 1) | ∀ i : Fin K,
        i ∉ topSSet s (trajShortfall n γ h a t p.1) → p.2 (some i) = 0}) fun x ↦ ?_
  change ∀ᵐ k : Option (Fin K) → ℕ ∂(distKernel s n hs hsK hγ hq h a t x),
    ∀ i : Fin K, i ∉ topSSet s (trajShortfall n γ h a t x) → k (some i) = 0
  rw [distKernel_apply]
  exact ae_shardCountMeasure_eq_zero hγ _ (isSubHonestAlloc_trajAlloc s n hs hsK hγ hq a t x)
    fun i hi ↦ by rw [trajAlloc_def]; exact f2sDistAlloc_eq_zero_of_not_mem γ q hi

end Papers.arxiv_2005_09610
