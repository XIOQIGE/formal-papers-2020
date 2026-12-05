module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad M. Baharloo, Jalal Arabneydi, Amir
   G. Aghdam, "MinMax Mean-Field Team Approach for a Leader-Follower Network: A Saddle-Point
   Strategy", arXiv:2012.02838, https://arxiv.org/abs/2012.02838. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_02838.RiccatiAlgebra
public import Papers.arxiv_2012_02838.OrthogonalDecomposition
public import Papers.arxiv_2012_02838.IntermittentSaddlePoint

import Mathlib.Probability.Independence.Integration

/-!
# Admissible Stochastic Runs and Stage-Wise Quadratic Expectation Telescoping

Finite-horizon stochastic run admissibility predicates, closed-loop execution predicates,
closed-loop admissibility from primitive square-integrable stage-wise independent shocks, and the
backward Riccati quadratic expectation telescoping engine for the Mean-Field Sharing (MFS)
leader-follower MinMax team problem (`Problem 1`) of Baharloo, Arabneydi, and Aghdam
(`arXiv:2012.02838`, Section II, Section III, and Appendix A):

- **Admissible stochastic runs (`AdmissibleStochasticRun`)**: finite-horizon state, control,
  disturbance, and noise processes satisfying `coupledTrajectory`, coordinatewise square
  integrability (`MemLp · 2 μ`), zero-mean stage noises, and causal stage-wise independence.
- **Closed-loop execution & primitive-shock admissibility (`FollowsMFSStrategy`,
  `FollowsDisturbancePolicy`, `coupledTrajectory_eq_mfsClosedLoopTrajectory`,
  `mfsDistTrajectory`, `IsAdmissibleMFSStrategy`, `admissibleStochasticRun_mfsDistTrajectory`)**:
  pathwise realization and closed-loop admissibility of MFS strategies (including
  `optimalMFSStrategy`) against adapted disturbances directly from primitive shock assumptions.
- **Stage-wise quadratic expectation telescoping (`expected_pathwiseCost_of_stage_ident`)**:
  orthogonal decoupling into follower-deviation and leader/mean-field coordinates, conditional
  independence of stage noises, and backward Riccati telescoping to `runOptimalValue`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `AdmissibleStochasticRun`, `FollowsMFSStrategy`, `FollowsDisturbancePolicy`,
  `coupledTrajectory_eq_mfsClosedLoopTrajectory`.
- `mfsDistTrajectory`, `IsAdmissibleMFSStrategy`, `isAdmissibleMFSStrategy_optimalMFSStrategy`,
  `isAdmissibleDisturbance_deterministic`, `followsMFSStrategy_mfsClosedLoopTrajectory`,
  `followsDisturbancePolicy_mfsClosedLoopTrajectory`, `admissibleStochasticRun_mfsDistTrajectory`.
- `stageDevQuad`, `stageAugQuad`, `runOptimalValue`, `expected_pathwiseCost_of_stage_ident`.

## Source correspondence

Compiled source `final_conf.tex` (`arXiv:2012.02838`):
- Section II: primitive independent random variables and MFS strategies (lines 126–148).
- Section III: Problem 1 admissible MFS policies and performance index
  $J^{\gamma}_n(\mathbf{g}, \mathbf{d})$ (lines 176–262).
- Appendix A: stage-wise dynamic programming expectation telescoping and orthogonal decomposition
  (lines 374–649).
-/

public section

open scoped Matrix MatrixOrder BigOperators

namespace Papers.arxiv_2012_02838

open Matrix ProbabilityTheory MeasureTheory

/-! ### Section 1: Admissible stochastic runs and closed-loop execution predicates -/

section AdmissibleRuns

/-- Admissibility predicate for a finite-horizon stochastic run `(x₀, x, u₀, u, d₀, d)` on a
probability space `(Ω, μ)` driven by initial states `(x₀Init, xInit)` and noises `(w₀, w)`:
pathwise `coupledTrajectory` dynamics, coordinatewise `MemLp · 2 μ`, zero-mean stage noises, and
causal stage-wise `IndepFun` between pre-noise variables and stage noises. -/
@[expose] def AdmissibleStochasticRun {Ω : Type*} [MeasurableSpace Ω] {ℓx ℓu n T : ℕ}
    (sys : LeaderFollowerParams ℓx ℓu T) (μ : Measure Ω)
    (x₀Init : Ω → Fin ℓx → ℝ) (xInit : Ω → Fin n → Fin ℓx → ℝ)
    (w₀ : Fin T → Ω → Fin ℓx → ℝ) (w : Fin T → Ω → Fin n → Fin ℓx → ℝ)
    (x₀ : Fin (T + 1) → Ω → Fin ℓx → ℝ) (x : Fin (T + 1) → Ω → Fin n → Fin ℓx → ℝ)
    (u₀ : Fin T → Ω → Fin ℓu → ℝ) (u : Fin T → Ω → Fin n → Fin ℓu → ℝ)
    (d₀ : Fin T → Ω → Fin ℓx → ℝ) (d : Fin T → Ω → Fin n → Fin ℓx → ℝ) : Prop :=
  (∀ ω, (fun k ↦ (x₀ k ω, x k ω)) =
    coupledTrajectory sys (x₀Init ω) (xInit ω) (fun t ↦ u₀ t ω) (fun t ↦ u t ω)
      (fun t ↦ d₀ t ω) (fun t ↦ d t ω) (fun t ↦ w₀ t ω) (fun t ↦ w t ω)) ∧
  (∀ r, MemLp (fun ω ↦ x₀Init ω r) 2 μ) ∧ (∀ i r, MemLp (fun ω ↦ xInit ω i r) 2 μ) ∧
  (∀ t r, MemLp (fun ω ↦ w₀ t ω r) 2 μ) ∧ (∀ t i r, MemLp (fun ω ↦ w t ω i r) 2 μ) ∧
  (∀ t r, MemLp (fun ω ↦ u₀ t ω r) 2 μ) ∧ (∀ t i r, MemLp (fun ω ↦ u t ω i r) 2 μ) ∧
  (∀ t r, MemLp (fun ω ↦ d₀ t ω r) 2 μ) ∧ (∀ t i r, MemLp (fun ω ↦ d t ω i r) 2 μ) ∧
  (∀ t, vecMean μ (w₀ t) = 0) ∧ (∀ t i, vecMean μ (fun ω ↦ w t ω i) = 0) ∧
  (∀ t : Fin T, IndepFun
    (fun ω ↦ (x₀ t.castSucc ω, x t.castSucc ω, u₀ t ω, u t ω, d₀ t ω, d t ω))
    (fun ω ↦ (w₀ t ω, w t ω)) μ)

variable {Ω : Type*} [MeasurableSpace Ω] {ℓx ℓu n T : ℕ}
  (sys : LeaderFollowerParams ℓx ℓu T) (μ : Measure Ω)
  (x₀Init : Ω → Fin ℓx → ℝ) (xInit : Ω → Fin n → Fin ℓx → ℝ)
  (w₀ : Fin T → Ω → Fin ℓx → ℝ) (w : Fin T → Ω → Fin n → Fin ℓx → ℝ)
  (x₀ : Fin (T + 1) → Ω → Fin ℓx → ℝ) (x : Fin (T + 1) → Ω → Fin n → Fin ℓx → ℝ)
  (u₀ : Fin T → Ω → Fin ℓu → ℝ) (u : Fin T → Ω → Fin n → Fin ℓu → ℝ)
  (d₀ : Fin T → Ω → Fin ℓx → ℝ) (d : Fin T → Ω → Fin n → Fin ℓx → ℝ)

/-- Definitional unfolding of `AdmissibleStochasticRun`. -/
theorem admissibleStochasticRun_def :
    AdmissibleStochasticRun sys μ x₀Init xInit w₀ w x₀ x u₀ u d₀ d =
      ((∀ ω, (fun k ↦ (x₀ k ω, x k ω)) =
        coupledTrajectory sys (x₀Init ω) (xInit ω) (fun t ↦ u₀ t ω) (fun t ↦ u t ω)
          (fun t ↦ d₀ t ω) (fun t ↦ d t ω) (fun t ↦ w₀ t ω) (fun t ↦ w t ω)) ∧
      (∀ r, MemLp (fun ω ↦ x₀Init ω r) 2 μ) ∧ (∀ i r, MemLp (fun ω ↦ xInit ω i r) 2 μ) ∧
      (∀ t r, MemLp (fun ω ↦ w₀ t ω r) 2 μ) ∧ (∀ t i r, MemLp (fun ω ↦ w t ω i r) 2 μ) ∧
      (∀ t r, MemLp (fun ω ↦ u₀ t ω r) 2 μ) ∧ (∀ t i r, MemLp (fun ω ↦ u t ω i r) 2 μ) ∧
      (∀ t r, MemLp (fun ω ↦ d₀ t ω r) 2 μ) ∧ (∀ t i r, MemLp (fun ω ↦ d t ω i r) 2 μ) ∧
      (∀ t, vecMean μ (w₀ t) = 0) ∧ (∀ t i, vecMean μ (fun ω ↦ w t ω i) = 0) ∧
      (∀ t : Fin T, IndepFun
        (fun ω ↦ (x₀ t.castSucc ω, x t.castSucc ω, u₀ t ω, u t ω, d₀ t ω, d t ω))
        (fun ω ↦ (w₀ t ω, w t ω)) μ)) := rfl

/-- Characterization of `AdmissibleStochasticRun`. -/
@[simp, grind =] lemma admissibleStochasticRun_iff
    {sys : LeaderFollowerParams ℓx ℓu T} {μ : Measure Ω}
    {x₀Init : Ω → Fin ℓx → ℝ} {xInit : Ω → Fin n → Fin ℓx → ℝ}
    {w₀ : Fin T → Ω → Fin ℓx → ℝ} {w : Fin T → Ω → Fin n → Fin ℓx → ℝ}
    {x₀ : Fin (T + 1) → Ω → Fin ℓx → ℝ} {x : Fin (T + 1) → Ω → Fin n → Fin ℓx → ℝ}
    {u₀ : Fin T → Ω → Fin ℓu → ℝ} {u : Fin T → Ω → Fin n → Fin ℓu → ℝ}
    {d₀ : Fin T → Ω → Fin ℓx → ℝ} {d : Fin T → Ω → Fin n → Fin ℓx → ℝ} :
    AdmissibleStochasticRun sys μ x₀Init xInit w₀ w x₀ x u₀ u d₀ d ↔
      ((∀ ω, (fun k ↦ (x₀ k ω, x k ω)) =
        coupledTrajectory sys (x₀Init ω) (xInit ω) (fun t ↦ u₀ t ω) (fun t ↦ u t ω)
          (fun t ↦ d₀ t ω) (fun t ↦ d t ω) (fun t ↦ w₀ t ω) (fun t ↦ w t ω)) ∧
      (∀ r, MemLp (fun ω ↦ x₀Init ω r) 2 μ) ∧ (∀ i r, MemLp (fun ω ↦ xInit ω i r) 2 μ) ∧
      (∀ t r, MemLp (fun ω ↦ w₀ t ω r) 2 μ) ∧ (∀ t i r, MemLp (fun ω ↦ w t ω i r) 2 μ) ∧
      (∀ t r, MemLp (fun ω ↦ u₀ t ω r) 2 μ) ∧ (∀ t i r, MemLp (fun ω ↦ u t ω i r) 2 μ) ∧
      (∀ t r, MemLp (fun ω ↦ d₀ t ω r) 2 μ) ∧ (∀ t i r, MemLp (fun ω ↦ d t ω i r) 2 μ) ∧
      (∀ t, vecMean μ (w₀ t) = 0) ∧ (∀ t i, vecMean μ (fun ω ↦ w t ω i) = 0) ∧
      (∀ t : Fin T, IndepFun
        (fun ω ↦ (x₀ t.castSucc ω, x t.castSucc ω, u₀ t ω, u t ω, d₀ t ω, d t ω))
        (fun ω ↦ (w₀ t ω, w t ω)) μ)) := Iff.rfl

omit [MeasurableSpace Ω] in
/-- Pathwise condition that controls `(u₀, u)` are generated by the MFS strategy `g` along the
trajectory `(x₀, x)` at every stage `t : Fin T` and sample `ω : Ω`. -/
@[expose] def FollowsMFSStrategy (g : MFSStrategy ℓx ℓu n T)
    (x₀ : Fin (T + 1) → Ω → Fin ℓx → ℝ) (x : Fin (T + 1) → Ω → Fin n → Fin ℓx → ℝ)
    (u₀ : Fin T → Ω → Fin ℓu → ℝ) (u : Fin T → Ω → Fin n → Fin ℓu → ℝ) : Prop :=
  ∀ (t : Fin T) (ω : Ω), u₀ t ω = g.leader t (x₀ t.castSucc ω) (meanField (x t.castSucc ω)) ∧
    ∀ i : Fin n,
      u t ω i = g.follower t i (x t.castSucc ω i) (meanField (x t.castSucc ω)) (x₀ t.castSucc ω)

omit [MeasurableSpace Ω] in
/-- Definitional unfolding of `FollowsMFSStrategy`. -/
theorem followsMFSStrategy_def (g : MFSStrategy ℓx ℓu n T)
    (x₀ : Fin (T + 1) → Ω → Fin ℓx → ℝ) (x : Fin (T + 1) → Ω → Fin n → Fin ℓx → ℝ)
    (u₀ : Fin T → Ω → Fin ℓu → ℝ) (u : Fin T → Ω → Fin n → Fin ℓu → ℝ) :
    FollowsMFSStrategy g x₀ x u₀ u =
      (∀ (t : Fin T) (ω : Ω), u₀ t ω = g.leader t (x₀ t.castSucc ω) (meanField (x t.castSucc ω)) ∧
        ∀ i : Fin n, u t ω i =
          g.follower t i (x t.castSucc ω i) (meanField (x t.castSucc ω)) (x₀ t.castSucc ω)) := rfl

omit [MeasurableSpace Ω] in
/-- Characterization of `FollowsMFSStrategy`. -/
@[simp, grind =] lemma followsMFSStrategy_iff {g : MFSStrategy ℓx ℓu n T}
    {x₀ : Fin (T + 1) → Ω → Fin ℓx → ℝ} {x : Fin (T + 1) → Ω → Fin n → Fin ℓx → ℝ}
    {u₀ : Fin T → Ω → Fin ℓu → ℝ} {u : Fin T → Ω → Fin n → Fin ℓu → ℝ} :
    FollowsMFSStrategy g x₀ x u₀ u ↔
      (∀ (t : Fin T) (ω : Ω), u₀ t ω = g.leader t (x₀ t.castSucc ω) (meanField (x t.castSucc ω)) ∧
        ∀ i : Fin n,
          u t ω i =
            g.follower t i (x t.castSucc ω i) (meanField (x t.castSucc ω)) (x₀ t.castSucc ω)) :=
  Iff.rfl

omit [MeasurableSpace Ω] in
/-- Pathwise condition that disturbances `(d₀, d)` are generated by the state-feedback policy
`dPol` along the trajectory `(x₀, x)` at every stage `t : Fin T` and sample `ω : Ω`. -/
@[expose] def FollowsDisturbancePolicy (dPol : DisturbancePolicy ℓx n T)
    (x₀ : Fin (T + 1) → Ω → Fin ℓx → ℝ) (x : Fin (T + 1) → Ω → Fin n → Fin ℓx → ℝ)
    (d₀ : Fin T → Ω → Fin ℓx → ℝ) (d : Fin T → Ω → Fin n → Fin ℓx → ℝ) : Prop :=
  ∀ (t : Fin T) (ω : Ω), d₀ t ω = dPol.leader t (x₀ t.castSucc ω) (x t.castSucc ω) ∧
    ∀ i : Fin n, d t ω i = dPol.follower t i (x₀ t.castSucc ω) (x t.castSucc ω)

omit [MeasurableSpace Ω] in
/-- Definitional unfolding of `FollowsDisturbancePolicy`. -/
theorem followsDisturbancePolicy_def (dPol : DisturbancePolicy ℓx n T)
    (x₀ : Fin (T + 1) → Ω → Fin ℓx → ℝ) (x : Fin (T + 1) → Ω → Fin n → Fin ℓx → ℝ)
    (d₀ : Fin T → Ω → Fin ℓx → ℝ) (d : Fin T → Ω → Fin n → Fin ℓx → ℝ) :
    FollowsDisturbancePolicy dPol x₀ x d₀ d =
      (∀ (t : Fin T) (ω : Ω), d₀ t ω = dPol.leader t (x₀ t.castSucc ω) (x t.castSucc ω) ∧
        ∀ i : Fin n, d t ω i = dPol.follower t i (x₀ t.castSucc ω) (x t.castSucc ω)) := rfl

omit [MeasurableSpace Ω] in
/-- Characterization of `FollowsDisturbancePolicy`. -/
@[simp, grind =] lemma followsDisturbancePolicy_iff {dPol : DisturbancePolicy ℓx n T}
    {x₀ : Fin (T + 1) → Ω → Fin ℓx → ℝ} {x : Fin (T + 1) → Ω → Fin n → Fin ℓx → ℝ}
    {d₀ : Fin T → Ω → Fin ℓx → ℝ} {d : Fin T → Ω → Fin n → Fin ℓx → ℝ} :
    FollowsDisturbancePolicy dPol x₀ x d₀ d ↔
      (∀ (t : Fin T) (ω : Ω), d₀ t ω = dPol.leader t (x₀ t.castSucc ω) (x t.castSucc ω) ∧
        ∀ i : Fin n, d t ω i = dPol.follower t i (x₀ t.castSucc ω) (x t.castSucc ω)) := Iff.rfl

omit [MeasurableSpace Ω] in
/-- If `(x₀, x)` solves `coupledTrajectory` under controls `(u₀, u)` following an MFS strategy `g`
and disturbances `(d₀, d)` following a state-feedback policy `dPol`, then `(x₀, x)` coincides
with `mfsClosedLoopTrajectory sys g dPol`. -/
theorem coupledTrajectory_eq_mfsClosedLoopTrajectory
    (sys : LeaderFollowerParams ℓx ℓu T) (g : MFSStrategy ℓx ℓu n T)
    (dPol : DisturbancePolicy ℓx n T)
    (x₀Init : Ω → Fin ℓx → ℝ) (xInit : Ω → Fin n → Fin ℓx → ℝ)
    (w₀ : Fin T → Ω → Fin ℓx → ℝ) (w : Fin T → Ω → Fin n → Fin ℓx → ℝ)
    (x₀ : Fin (T + 1) → Ω → Fin ℓx → ℝ) (x : Fin (T + 1) → Ω → Fin n → Fin ℓx → ℝ)
    (u₀ : Fin T → Ω → Fin ℓu → ℝ) (u : Fin T → Ω → Fin n → Fin ℓu → ℝ)
    (d₀ : Fin T → Ω → Fin ℓx → ℝ) (d : Fin T → Ω → Fin n → Fin ℓx → ℝ)
    (hTraj : ∀ ω, (fun k ↦ (x₀ k ω, x k ω)) =
      coupledTrajectory sys (x₀Init ω) (xInit ω) (fun t ↦ u₀ t ω) (fun t ↦ u t ω)
        (fun t ↦ d₀ t ω) (fun t ↦ d t ω) (fun t ↦ w₀ t ω) (fun t ↦ w t ω))
    (hu : FollowsMFSStrategy g x₀ x u₀ u)
    (hd : FollowsDisturbancePolicy dPol x₀ x d₀ d) (ω : Ω) :
    (fun k ↦ (x₀ k ω, x k ω)) =
      mfsClosedLoopTrajectory sys g dPol (x₀Init ω) (xInit ω)
        (fun t ↦ w₀ t ω) (fun t ↦ w t ω) := by
  ext k : 1
  induction k using Fin.induction with
  | zero => rw [congrFun (hTraj ω) 0, coupledTrajectory_zero, mfsClosedLoopTrajectory_zero]
  | succ t ih =>
    rw [congrFun (hTraj ω) t.succ, coupledTrajectory_succ, mfsClosedLoopTrajectory_succ]
    dsimp only
    rcases hu t ω with ⟨hu0, hui⟩; rcases hd t ω with ⟨hd0, hdi⟩
    have hPair := (congrFun (hTraj ω) t.castSucc).symm.trans ih
    have h0 : x₀ t.castSucc ω = (mfsClosedLoopTrajectory sys g dPol (x₀Init ω) (xInit ω)
        (fun t ↦ w₀ t ω) (fun t ↦ w t ω) t.castSucc).1 := congrArg Prod.fst ih
    have hx : x t.castSucc ω = (mfsClosedLoopTrajectory sys g dPol (x₀Init ω) (xInit ω)
        (fun t ↦ w₀ t ω) (fun t ↦ w t ω) t.castSucc).2 := congrArg Prod.snd ih
    rw [hu0, hd0, show u t ω = fun i ↦ g.follower t i (x t.castSucc ω i)
      (meanField (x t.castSucc ω)) (x₀ t.castSucc ω) from funext hui,
      show d t ω = fun i ↦ dPol.follower t i (x₀ t.castSucc ω) (x t.castSucc ω) from funext hdi,
      congrArg Prod.fst hPair, congrArg Prod.snd hPair, h0, hx]

end AdmissibleRuns

/-! ### Section 2: Square-integrability, policy characterizations, and quadratic-form lemmas -/

section QuadraticHelpers

private lemma memLp_sum_fin {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : Finset ι} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Coordinatewise `L²` membership for a deterministic matrix-vector product `M *ᵥ X`. -/
lemma memLp_mulVec_coord {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    {μ : Measure Ω} (M : Matrix ι κ ℝ) {X : Ω → κ → ℝ}
    (hX : ∀ c, MemLp (fun ω ↦ X ω c) 2 μ) (r : ι) : MemLp (fun ω ↦ (M *ᵥ X ω) r) 2 μ := by
  have hpt : (fun ω ↦ (M *ᵥ X ω) r) = fun ω ↦ ∑ c : κ, M r c * X ω c := by
    ext ω; simp [Matrix.mulVec, dotProduct]
  rw [hpt]; exact memLp_sum_fin fun c _ ↦ (hX c).const_mul (M r c)

/-- Coordinatewise `L²` membership for the empirical mean field `meanField (V ω)`. -/
lemma memLp_meanField_coord {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    {μ : Measure Ω} {V : Ω → Fin n → Fin d → ℝ}
    (hV : ∀ i r, MemLp (fun ω ↦ V ω i r) 2 μ) (r : Fin d) :
    MemLp (fun ω ↦ meanField (V ω) r) 2 μ :=
  (memLp_sum_fin fun i _ ↦ hV i r).const_mul (n : ℝ)⁻¹

/-- Coordinatewise `L²` membership for the follower deviation `deviation (V ω) i`. -/
lemma memLp_deviation_coord {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    {μ : Measure Ω} {V : Ω → Fin n → Fin d → ℝ}
    (hV : ∀ i r, MemLp (fun ω ↦ V ω i r) 2 μ) (i : Fin n) (r : Fin d) :
    MemLp (fun ω ↦ deviation (V ω) i r) 2 μ :=
  (hV i r).sub (memLp_meanField_coord hV r)

/-- Coordinatewise `L²` membership for the augmented vector `Sum.elim (X ω) (Y ω)`. -/
lemma memLp_elim_coord {Ω ι κ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ι → ℝ} {Y : Ω → κ → ℝ}
    (hX : ∀ r, MemLp (fun ω ↦ X ω r) 2 μ) (hY : ∀ r, MemLp (fun ω ↦ Y ω r) 2 μ) (k : ι ⊕ κ) :
    MemLp (fun ω ↦ Sum.elim (X ω) (Y ω) k) 2 μ := by
  cases k with | inl r => exact hX r | inr r => exact hY r

/-- Bochner integrability of a quadratic form `X ω ⬝ᵥ (M *ᵥ X ω)` for a coordinatewise `L²`
random vector `X`. -/
lemma integrable_quadForm {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} (M : Matrix ι ι ℝ) {X : Ω → ι → ℝ}
    (hX : ∀ r, MemLp (fun ω ↦ X ω r) 2 μ) : Integrable (fun ω ↦ X ω ⬝ᵥ (M *ᵥ X ω)) μ := by
  have hpt : (fun ω ↦ X ω ⬝ᵥ (M *ᵥ X ω)) =
      fun ω ↦ ∑ i : ι, ∑ j : ι, M i j * (X ω i * X ω j) := by
    ext ω; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hpt]; exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ ((hX i).integrable_mul (hX j)).const_mul (M i j)

private lemma posDef_quad_nonneg {ι : Type*} [Fintype ι] {H : Matrix ι ι ℝ}
    (hH : H.PosDef) (v : ι → ℝ) : 0 ≤ v ⬝ᵥ (H *ᵥ v) := by
  simpa only [star_trivial] using hH.posSemidef.dotProduct_mulVec_nonneg v

private lemma posDef_quad_eq_zero_iff {ι : Type*} [Fintype ι] {H : Matrix ι ι ℝ}
    (hH : H.PosDef) (v : ι → ℝ) : v ⬝ᵥ (H *ᵥ v) = 0 ↔ v = 0 := by
  refine ⟨fun hv ↦ ?_, fun hv ↦ by simp [hv]⟩
  by_contra hne
  have hpos : 0 < v ⬝ᵥ (H *ᵥ v) := by simpa only [star_trivial] using hH.dotProduct_mulVec_pos hne
  linarith

private lemma eq_of_meanField_and_deviation_eq {n d : ℕ} {v w : Fin n → Fin d → ℝ}
    (hmf : meanField v = meanField w) (hdev : ∀ i, deviation v i = deviation w i) : v = w := by
  ext i r; have hi := congrFun (hdev i) r; have hm := congrFun hmf r
  simp only [deviation_apply] at hi; linarith

private lemma sum_fin_succ_sub_castSucc {T : ℕ} (f : Fin (T + 1) → ℝ) :
    ∑ t : Fin T, (f t.succ - f t.castSucc) = f (Fin.last T) - f 0 := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Fin.sum_univ_castSucc]; have hih := ih (fun k : Fin (T + 1) ↦ f k.castSucc)
    simp only [Fin.castSucc_zero, Fin.castSucc_succ, Fin.succ_last] at hih ⊢; linarith

private lemma meanField_const' {n d : ℕ} [NeZero n] (c : Fin d → ℝ) :
    meanField (fun _ : Fin n ↦ c) = c := by
  ext k
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp only [meanField_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]

/-- Unfolding formula for the follower-deviation worst-case disturbance gain `sys.devDistGain`. -/
lemma devDistGain_eq {ℓx ℓu T : ℕ} (sys : LeaderFollowerParams ℓx ℓu T)
    (γ : ℝ) (t : Fin T) :
    sys.devDistGain γ t =
      (γ ^ 2)⁻¹ • (sys.devRiccati γ t.succ *
        (sys.devDelta γ t (sys.devRiccati γ t.succ))⁻¹ * sys.A t) := rfl

/-- Unfolding formula for the augmented worst-case disturbance gain `sys.augDistGain`. -/
lemma augDistGain_eq {ℓx ℓu T : ℕ} (sys : LeaderFollowerParams ℓx ℓu T)
    (γ : ℝ) (t : Fin T) :
    sys.augDistGain γ t =
      (γ ^ 2)⁻¹ • (sys.augRiccati γ t.succ *
        (sys.augDelta γ t (sys.augRiccati γ t.succ))⁻¹ * sys.augA t) := rfl

private lemma worstCaseDisturbance_leader_eq {ℓx ℓu n T : ℕ}
    (sys : LeaderFollowerParams ℓx ℓu T) (γ : ℝ) (t : Fin T)
    (x0 : Fin ℓx → ℝ) (x : Fin n → Fin ℓx → ℝ) :
    (sys.worstCaseDisturbance γ n).leader t x0 x =
      (sys.augDistGain γ t).toBlocks₁₁ *ᵥ x0 +
        (sys.augDistGain γ t).toBlocks₁₂ *ᵥ meanField x := rfl

private lemma worstCaseDisturbance_follower_eq {ℓx ℓu n T : ℕ}
    (sys : LeaderFollowerParams ℓx ℓu T) (γ : ℝ) (t : Fin T) (i : Fin n)
    (x0 : Fin ℓx → ℝ) (x : Fin n → Fin ℓx → ℝ) :
    (sys.worstCaseDisturbance γ n).follower t i x0 x =
      (sys.augDistGain γ t).toBlocks₂₁ *ᵥ x0 +
        (sys.augDistGain γ t).toBlocks₂₂ *ᵥ meanField x +
        sys.devDistGain γ t *ᵥ deviation x i := rfl

private lemma optimalValue_eq {ℓx ℓu T : ℕ} (sys : LeaderFollowerParams ℓx ℓu T)
    (γ : ℝ) (n : ℕ) (covDevInit : Fin n → Matrix (Fin ℓx) (Fin ℓx) ℝ)
    (meanDevInit : Fin n → Fin ℓx → ℝ)
    (covAugInit : Matrix (Fin ℓx ⊕ Fin ℓx) (Fin ℓx ⊕ Fin ℓx) ℝ)
    (meanAugInit : Fin ℓx ⊕ Fin ℓx → ℝ)
    (covDevNoise : Fin T → Fin n → Matrix (Fin ℓx) (Fin ℓx) ℝ)
    (covAugNoise : Fin T → Matrix (Fin ℓx ⊕ Fin ℓx) (Fin ℓx ⊕ Fin ℓx) ℝ) :
    sys.optimalValue γ n covDevInit meanDevInit covAugInit meanAugInit covDevNoise covAugNoise =
      (n : ℝ)⁻¹ * (∑ i : Fin n,
          ((sys.devRiccati γ 0 * covDevInit i).trace +
            meanDevInit i ⬝ᵥ (sys.devRiccati γ 0 *ᵥ meanDevInit i) +
            ∑ t : Fin T, (sys.devRiccati γ t.succ * covDevNoise t i).trace)) +
        (sys.augRiccati γ 0 * covAugInit).trace +
        meanAugInit ⬝ᵥ (sys.augRiccati γ 0 *ᵥ meanAugInit) +
        ∑ t : Fin T, (sys.augRiccati γ t.succ * covAugNoise t).trace := rfl

private lemma worstCaseDisturbance_aug_eq {ℓx ℓu n T : ℕ} [NeZero n]
    (sys : LeaderFollowerParams ℓx ℓu T) (γ : ℝ) (t : Fin T)
    (x0 : Fin ℓx → ℝ) (xt : Fin n → Fin ℓx → ℝ) :
    let dPol := sys.worstCaseDisturbance γ n
    Sum.elim (dPol.leader t x0 xt) (meanField (fun i ↦ dPol.follower t i x0 xt)) =
      sys.augDistGain γ t *ᵥ Sum.elim x0 (meanField xt) := by
  dsimp only
  simp_rw [worstCaseDisturbance_leader_eq, worstCaseDisturbance_follower_eq]
  have hfol :
      meanField (fun i ↦ (sys.augDistGain γ t).toBlocks₂₁ *ᵥ x0 +
        (sys.augDistGain γ t).toBlocks₂₂ *ᵥ meanField xt +
        sys.devDistGain γ t *ᵥ deviation xt i) =
      (sys.augDistGain γ t).toBlocks₂₁ *ᵥ x0 +
        (sys.augDistGain γ t).toBlocks₂₂ *ᵥ meanField xt := by
    have h1 : (fun i : Fin n ↦
          (sys.augDistGain γ t).toBlocks₂₁ *ᵥ x0 +
            (sys.augDistGain γ t).toBlocks₂₂ *ᵥ meanField xt +
            sys.devDistGain γ t *ᵥ deviation xt i) =
        (fun _ ↦ (sys.augDistGain γ t).toBlocks₂₁ *ᵥ x0 +
          (sys.augDistGain γ t).toBlocks₂₂ *ᵥ meanField xt) +
        (fun i ↦ sys.devDistGain γ t *ᵥ deviation xt i) := by ext i k; simp [Pi.add_apply]
    rw [h1, meanField_add, meanField_const', ← mulVec_meanField, meanField_deviation,
      Matrix.mulVec_zero, add_zero]
  rw [hfol]
  ext (r | r)
  · simp only [Sum.elim_inl, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.of_apply, Pi.add_apply, meanField_apply,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [Sum.elim_inr, meanField_apply, Finset.mul_sum, mul_left_comm]
    exact congrArg _ Finset.sum_comm
  · simp only [Sum.elim_inr, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, Matrix.of_apply, Pi.add_apply, meanField_apply,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [Sum.elim_inl, mul_left_comm]

private lemma worstCaseDisturbance_dev_eq {ℓx ℓu n T : ℕ} [NeZero n]
    (sys : LeaderFollowerParams ℓx ℓu T) (γ : ℝ) (t : Fin T)
    (x0 : Fin ℓx → ℝ) (xt : Fin n → Fin ℓx → ℝ) (i : Fin n) :
    let dPol := sys.worstCaseDisturbance γ n
    deviation (fun j ↦ dPol.follower t j x0 xt) i = sys.devDistGain γ t *ᵥ deviation xt i := by
  dsimp only
  simp_rw [worstCaseDisturbance_follower_eq]
  have h1 : (fun j : Fin n ↦
        (sys.augDistGain γ t).toBlocks₂₁ *ᵥ x0 +
          (sys.augDistGain γ t).toBlocks₂₂ *ᵥ meanField xt +
          sys.devDistGain γ t *ᵥ deviation xt j) =
      (fun _ ↦ (sys.augDistGain γ t).toBlocks₂₁ *ᵥ x0 +
        (sys.augDistGain γ t).toBlocks₂₂ *ᵥ meanField xt) +
      (fun j ↦ sys.devDistGain γ t *ᵥ deviation xt j) := by ext j k; simp [Pi.add_apply]
  rw [deviation_def, h1, meanField_add, meanField_const', ← mulVec_meanField,
    meanField_deviation, Matrix.mulVec_zero, add_zero]
  ext k; simp [deviation_apply, Pi.add_apply]

/-- Equivalence between matching `sys.worstCaseDisturbance γ n` at stage `t` and satisfying the
decoupled augmented and follower-deviation gain equations. -/
lemma followsWorstCaseDisturbance_iff_aug_dev {ℓx ℓu n T : ℕ} [NeZero n]
    (sys : LeaderFollowerParams ℓx ℓu T) (γ : ℝ) (t : Fin T)
    (x0 : Fin ℓx → ℝ) (xt : Fin n → Fin ℓx → ℝ)
    (d₀ : Fin ℓx → ℝ) (d : Fin n → Fin ℓx → ℝ) :
    (d₀ = (sys.worstCaseDisturbance γ n).leader t x0 xt ∧
        ∀ i, d i = (sys.worstCaseDisturbance γ n).follower t i x0 xt) ↔
      (Sum.elim d₀ (meanField d) = sys.augDistGain γ t *ᵥ Sum.elim x0 (meanField xt) ∧
        ∀ i, deviation d i = sys.devDistGain γ t *ᵥ deviation xt i) := by
  let dStar0 := (sys.worstCaseDisturbance γ n).leader t x0 xt
  let dStar := fun i ↦ (sys.worstCaseDisturbance γ n).follower t i x0 xt
  have hAugStar := worstCaseDisturbance_aug_eq sys γ t x0 xt
  have hDevStar := worstCaseDisturbance_dev_eq sys γ t x0 xt
  dsimp only at hAugStar hDevStar
  refine ⟨fun ⟨hd0, hd⟩ ↦ ?_, fun ⟨hAug, hDev⟩ ↦ ?_⟩
  · rw [hd0, show d = dStar from funext hd]; exact ⟨hAugStar, hDevStar⟩
  · rw [← hAugStar] at hAug
    exact ⟨funext fun r ↦ congrFun hAug (Sum.inl r), fun i ↦ congrFun
      (eq_of_meanField_and_deviation_eq (funext fun r ↦ congrFun hAug (Sum.inr r))
        fun j ↦ by rw [hDev j, hDevStar j]) i⟩

/-- Equivalence between matching `sys.optimalMFSStrategy γ n` at stage `t` and satisfying the
decoupled augmented and follower-deviation control gain equations. -/
lemma followsOptimalMFSStrategy_iff_aug_dev {ℓx ℓu n T : ℕ} [NeZero n]
    (sys : LeaderFollowerParams ℓx ℓu T) (γ : ℝ) (t : Fin T)
    (x0 : Fin ℓx → ℝ) (xt : Fin n → Fin ℓx → ℝ)
    (u₀ : Fin ℓu → ℝ) (u : Fin n → Fin ℓu → ℝ) :
    (u₀ = (sys.optimalMFSStrategy γ n).leader t x0 (meanField xt) ∧
        ∀ i, u i = (sys.optimalMFSStrategy γ n).follower t i (xt i) (meanField xt) x0) ↔
      (Sum.elim u₀ (meanField u) = sys.augGain γ t *ᵥ Sum.elim x0 (meanField xt) ∧
        ∀ i, deviation u i = sys.devGain γ t *ᵥ deviation xt i) := by
  let uStar0 := (sys.optimalMFSStrategy γ n).leader t x0 (meanField xt)
  let uStar := fun i ↦ (sys.optimalMFSStrategy γ n).follower t i (xt i) (meanField xt) x0
  have hAugStar := optimalMFSStrategy_augControl sys γ t x0 xt
  have hDevStar := optimalMFSStrategy_devControl sys γ t x0 (meanField xt) xt
  dsimp only at hAugStar hDevStar
  refine ⟨fun ⟨hu0, hu⟩ ↦ ?_, fun ⟨hAug, hDev⟩ ↦ ?_⟩
  · rw [hu0, show u = uStar from funext hu]; exact ⟨hAugStar, hDevStar⟩
  · rw [← hAugStar] at hAug
    exact ⟨funext fun r ↦ congrFun hAug (Sum.inl r), fun i ↦ congrFun
      (eq_of_meanField_and_deviation_eq (funext fun r ↦ congrFun hAug (Sum.inr r))
        fun j ↦ by rw [hDev j, hDevStar j]) i⟩

private lemma integral_stage_quad_step {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ)
    (Q : Matrix ι ι ℝ) (R : Matrix κ κ ℝ) (Mcurr Mnext : Matrix ι ι ℝ) (γ : ℝ)
    {z : Ω → ι → ℝ} {v : Ω → κ → ℝ} {e w zNext : Ω → ι → ℝ} {rem : Ω → ℝ}
    (hz : ∀ r, MemLp (fun ω ↦ z ω r) 2 μ) (hv : ∀ r, MemLp (fun ω ↦ v ω r) 2 μ)
    (he : ∀ r, MemLp (fun ω ↦ e ω r) 2 μ) (hw : ∀ r, MemLp (fun ω ↦ w ω r) 2 μ)
    (hNext : zNext = fun ω ↦ A *ᵥ z ω + B *ᵥ v ω + e ω + w ω)
    (hIndep : IndepFun (fun ω ↦ A *ᵥ z ω + B *ᵥ v ω + e ω) w μ)
    (hMean : vecMean μ w = 0) (hRemInt : Integrable rem μ)
    (hId : ∀ ω,
      z ω ⬝ᵥ (Q *ᵥ z ω) + v ω ⬝ᵥ (R *ᵥ v ω) - γ ^ 2 * (e ω ⬝ᵥ e ω) +
        (A *ᵥ z ω + B *ᵥ v ω + e ω) ⬝ᵥ (Mnext *ᵥ (A *ᵥ z ω + B *ᵥ v ω + e ω)) =
      z ω ⬝ᵥ (Mcurr *ᵥ z ω) + rem ω) :
    (∫ ω, (z ω ⬝ᵥ (Q *ᵥ z ω) + v ω ⬝ᵥ (R *ᵥ v ω) - γ ^ 2 * (e ω ⬝ᵥ e ω)) ∂μ) +
      (∫ ω, zNext ω ⬝ᵥ (Mnext *ᵥ zNext ω) ∂μ) =
    (∫ ω, z ω ⬝ᵥ (Mcurr *ᵥ z ω) ∂μ) + (Mnext * vecCov μ w).trace + ∫ ω, rem ω ∂μ := by
  classical
  let X : Ω → ι → ℝ := fun ω ↦ A *ᵥ z ω + B *ᵥ v ω + e ω
  have hXLp : ∀ r, MemLp (fun ω ↦ X ω r) 2 μ := fun r ↦
    ((memLp_mulVec_coord A hz r).add (memLp_mulVec_coord B hv r)).add (he r)
  have hNoise := integral_add_quadForm_of_indepFun_zeroMean hXLp hw hIndep hMean Mnext
  have hStageInt : Integrable (fun ω ↦
      z ω ⬝ᵥ (Q *ᵥ z ω) + v ω ⬝ᵥ (R *ᵥ v ω) - γ ^ 2 * (e ω ⬝ᵥ e ω)) μ :=
    ((integrable_quadForm Q hz).add (integrable_quadForm R hv)).sub
      ((integrable_quadForm 1 he).const_mul (γ ^ 2) |>.congr
        (Filter.Eventually.of_forall fun ω ↦ by
          simp only [dotProduct, Matrix.mulVec]
          exact congrArg (γ ^ 2 * ·) (Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.sum_eq_single i]
            · simp
            · intro j _ hj; simp [hj.symm]
            · intro hi; exact absurd (Finset.mem_univ i) hi)))
  rw [hNext, hNoise, ← add_assoc, ← integral_add hStageInt (integrable_quadForm Mnext hXLp)]
  have hComb : (∫ ω, (z ω ⬝ᵥ (Q *ᵥ z ω) + v ω ⬝ᵥ (R *ᵥ v ω) - γ ^ 2 * (e ω ⬝ᵥ e ω) +
      X ω ⬝ᵥ (Mnext *ᵥ X ω)) ∂μ) =
      (∫ ω, z ω ⬝ᵥ (Mcurr *ᵥ z ω) ∂μ) + ∫ ω, rem ω ∂μ := by
    dsimp only [X]; simp_rw [hId]; exact integral_add (integrable_quadForm Mcurr hz) hRemInt
  rw [hComb]; ring

private lemma telescope_stage_quad_sum {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : ℕ}
    (M : Fin (T + 1) → Matrix ι ι ℝ) (hMlast : M (Fin.last T) = 0)
    (z : Fin (T + 1) → Ω → ι → ℝ) (hz0 : ∀ r, MemLp (fun ω ↦ z 0 ω r) 2 μ)
    (stage costRem noiseTrace : Fin T → ℝ)
    (hStep : ∀ t : Fin T,
      stage t + (∫ ω, z t.succ ω ⬝ᵥ (M t.succ *ᵥ z t.succ ω) ∂μ) =
        (∫ ω, z t.castSucc ω ⬝ᵥ (M t.castSucc *ᵥ z t.castSucc ω) ∂μ) +
          noiseTrace t + costRem t) :
    (∑ t : Fin T, stage t) =
      (M 0 * vecCov μ (z 0)).trace + vecMean μ (z 0) ⬝ᵥ (M 0 *ᵥ vecMean μ (z 0)) +
        (∑ t : Fin T, noiseTrace t) + ∑ t : Fin T, costRem t := by
  let V : Fin (T + 1) → ℝ := fun k ↦ ∫ ω, z k ω ⬝ᵥ (M k *ᵥ z k ω) ∂μ
  have hVlast : V (Fin.last T) = 0 := by simp [V, hMlast]
  have hV0 : V 0 = (M 0 * vecCov μ (z 0)).trace + vecMean μ (z 0) ⬝ᵥ (M 0 *ᵥ vecMean μ (z 0)) :=
    integral_dotProduct_mulVec_eq_trace_add (M 0) hz0
  have hTele := sum_fin_succ_sub_castSucc V
  rw [hVlast, zero_sub] at hTele
  have hSum : ∑ t : Fin T, (stage t + (V t.succ - V t.castSucc)) =
      (∑ t : Fin T, noiseTrace t) + ∑ t : Fin T, costRem t := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ by linarith [hStep t]
  rw [Finset.sum_add_distrib, hTele] at hSum
  linarith [hSum, hV0]

/-- Nonnegativity and almost-sure vanishing characterization for the expected sum of
positive-definite deviation and augmented quadratic penalties. -/
lemma integral_sum_dev_aug_quad_nonneg_and_eq_zero_iff {Ω ι₁ ι₂ : Type*}
    [MeasurableSpace Ω] [Fintype ι₁] [Fintype ι₂] {μ : Measure Ω} {n T : ℕ} [NeZero n]
    {Hdev : Fin T → Matrix ι₁ ι₁ ℝ} {Haug : Fin T → Matrix ι₂ ι₂ ℝ}
    (hHdev : ∀ t, (Hdev t).PosDef) (hHaug : ∀ t, (Haug t).PosDef)
    {eDev : Fin T → Fin n → Ω → ι₁ → ℝ} {eAug : Fin T → Ω → ι₂ → ℝ}
    (heDevLp : ∀ t i r, MemLp (fun ω ↦ eDev t i ω r) 2 μ)
    (heAugLp : ∀ t r, MemLp (fun ω ↦ eAug t ω r) 2 μ) :
    let Φ : Ω → ℝ := fun ω ↦ ∑ t : Fin T,
      ((n : ℝ)⁻¹ * ∑ i : Fin n, eDev t i ω ⬝ᵥ (Hdev t *ᵥ eDev t i ω) +
        eAug t ω ⬝ᵥ (Haug t *ᵥ eAug t ω))
    (0 ≤ ∫ ω, Φ ω ∂μ) ∧
      ((∫ ω, Φ ω ∂μ = 0) ↔
        ∀ᵐ ω ∂μ, ∀ t : Fin T, (∀ i : Fin n, eDev t i ω = 0) ∧ eAug t ω = 0) := by
  dsimp only
  let Φ : Ω → ℝ := fun ω ↦ ∑ t : Fin T,
    ((n : ℝ)⁻¹ * ∑ i : Fin n, eDev t i ω ⬝ᵥ (Hdev t *ᵥ eDev t i ω) +
      eAug t ω ⬝ᵥ (Haug t *ᵥ eAug t ω))
  have hnPos : (0 : ℝ) < (n : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n)))
  have hNonneg : ∀ ω, 0 ≤ Φ ω := fun ω ↦
    Finset.sum_nonneg fun t _ ↦ add_nonneg
      (mul_nonneg (le_of_lt hnPos) (Finset.sum_nonneg fun i _ ↦ posDef_quad_nonneg (hHdev t) _))
      (posDef_quad_nonneg (hHaug t) _)
  have hInt : Integrable Φ μ :=
    integrable_finsetSum Finset.univ fun t _ ↦
      ((integrable_finsetSum Finset.univ fun i _ ↦
        integrable_quadForm (Hdev t) (heDevLp t i)).const_mul _).add
        (integrable_quadForm (Haug t) (heAugLp t))
  refine ⟨integral_nonneg hNonneg, ?_⟩
  rw [integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall hNonneg) hInt]
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Φ]
  simp only [Pi.zero_apply]
  have hTermNonneg : ∀ t ∈ (Finset.univ : Finset (Fin T)),
      0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, eDev t i ω ⬝ᵥ (Hdev t *ᵥ eDev t i ω) +
        eAug t ω ⬝ᵥ (Haug t *ᵥ eAug t ω) := fun t _ ↦
    add_nonneg
      (mul_nonneg (le_of_lt hnPos) (Finset.sum_nonneg fun i _ ↦ posDef_quad_nonneg (hHdev t) _))
      (posDef_quad_nonneg (hHaug t) _)
  rw [Finset.sum_eq_zero_iff_of_nonneg hTermNonneg]
  refine ⟨fun hAll t ↦ ?_, fun hAll t _ ↦ ?_⟩
  · have ht := hAll t (Finset.mem_univ t)
    have h1Nonneg : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, eDev t i ω ⬝ᵥ (Hdev t *ᵥ eDev t i ω) :=
      mul_nonneg (le_of_lt hnPos) (Finset.sum_nonneg fun i _ ↦ posDef_quad_nonneg (hHdev t) _)
    have h2Nonneg : 0 ≤ eAug t ω ⬝ᵥ (Haug t *ᵥ eAug t ω) := posDef_quad_nonneg (hHaug t) _
    have h1Zero : ∑ i : Fin n, eDev t i ω ⬝ᵥ (Hdev t *ᵥ eDev t i ω) = 0 :=
      (mul_eq_zero.mp (by linarith)).resolve_left (ne_of_gt hnPos)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ posDef_quad_nonneg (hHdev t) _] at h1Zero
    exact ⟨fun i ↦ (posDef_quad_eq_zero_iff (hHdev t) _).mp (h1Zero i (Finset.mem_univ i)),
      (posDef_quad_eq_zero_iff (hHaug t) _).mp (by linarith)⟩
  · rcases hAll t with ⟨hd, ha⟩; simp [hd, ha]

end QuadraticHelpers

/-! ### Section 3: Run-level moment, independence, and telescoping lemmas -/

section RunAnalysis

variable {Ω : Type*} [MeasurableSpace Ω] {ℓx ℓu n T : ℕ}
  {sys : LeaderFollowerParams ℓx ℓu T} {μ : Measure Ω}
  {x₀Init : Ω → Fin ℓx → ℝ} {xInit : Ω → Fin n → Fin ℓx → ℝ}
  {w₀ : Fin T → Ω → Fin ℓx → ℝ} {w : Fin T → Ω → Fin n → Fin ℓx → ℝ}
  {x₀ : Fin (T + 1) → Ω → Fin ℓx → ℝ} {x : Fin (T + 1) → Ω → Fin n → Fin ℓx → ℝ}
  {u₀ : Fin T → Ω → Fin ℓu → ℝ} {u : Fin T → Ω → Fin n → Fin ℓu → ℝ}
  {d₀ : Fin T → Ω → Fin ℓx → ℝ} {d : Fin T → Ω → Fin n → Fin ℓx → ℝ}

/-- Coordinatewise `L²` membership of the leader and follower state trajectories in any
`AdmissibleStochasticRun`. -/
lemma memLp_coupledTrajectory
    (hRun : AdmissibleStochasticRun sys μ x₀Init xInit w₀ w x₀ x u₀ u d₀ d) :
    (∀ k r, MemLp (fun ω ↦ x₀ k ω r) 2 μ) ∧
      (∀ k i r, MemLp (fun ω ↦ x k ω i r) 2 μ) := by
  rcases hRun with ⟨hTraj, hx₀0, hx0, hw₀, hw, hu₀, hu, hd₀, hd, _⟩
  have hInd : ∀ k : Fin (T + 1),
      (∀ r, MemLp (fun ω ↦ x₀ k ω r) 2 μ) ∧ (∀ i r, MemLp (fun ω ↦ x k ω i r) 2 μ) := by
    intro k
    induction k using Fin.induction with
    | zero =>
      refine ⟨fun r ↦ ?_, fun i r ↦ ?_⟩
      · have h0 : ∀ ω, x₀ 0 ω = x₀Init ω := fun ω ↦ by
          simpa [coupledTrajectory_zero] using congrArg Prod.fst (congrFun (hTraj ω) 0)
        simpa [h0] using hx₀0 r
      · have h0 : ∀ ω, x 0 ω = xInit ω := fun ω ↦ by
          simpa [coupledTrajectory_zero] using congrArg Prod.snd (congrFun (hTraj ω) 0)
        simpa [h0] using hx0 i r
    | succ t ih =>
      rcases ih with ⟨ih₀, ihx⟩
      refine ⟨fun r ↦ ?_, fun i r ↦ ?_⟩
      · have hs : (fun ω ↦ x₀ t.succ ω r) =
            fun ω ↦ (sys.A₀ t *ᵥ x₀ t.castSucc ω) r + (sys.B₀ t *ᵥ u₀ t ω) r +
              (sys.S₀ t *ᵥ meanField (x t.castSucc ω)) r + d₀ t ω r + w₀ t ω r := by
          ext ω
          have hk := congrArg Prod.fst (congrFun (hTraj ω) t.succ)
          rw [coupledTrajectory_succ] at hk
          dsimp only at hk
          rw [← congrFun (hTraj ω) t.castSucc] at hk
          exact congrFun hk r
        rw [hs]
        exact ((((memLp_mulVec_coord (sys.A₀ t) ih₀ r).add
          (memLp_mulVec_coord (sys.B₀ t) (hu₀ t) r)).add
          (memLp_mulVec_coord (sys.S₀ t) (memLp_meanField_coord ihx) r)).add
          (hd₀ t r)).add (hw₀ t r)
      · have hs : (fun ω ↦ x t.succ ω i r) =
            fun ω ↦ (sys.A t *ᵥ x t.castSucc ω i) r + (sys.B t *ᵥ u t ω i) r +
              (sys.S t *ᵥ meanField (x t.castSucc ω)) r +
              (sys.E t *ᵥ x₀ t.castSucc ω) r + d t ω i r + w t ω i r := by
          ext ω
          have hk := congrArg Prod.snd (congrFun (hTraj ω) t.succ)
          rw [coupledTrajectory_succ] at hk
          dsimp only at hk
          rw [← congrFun (hTraj ω) t.castSucc] at hk
          exact congrFun (congrFun hk i) r
        rw [hs]
        exact (((((memLp_mulVec_coord (sys.A t) (ihx i) r).add
          (memLp_mulVec_coord (sys.B t) (hu t i) r)).add
          (memLp_mulVec_coord (sys.S t) (memLp_meanField_coord ihx) r)).add
          (memLp_mulVec_coord (sys.E t) ih₀ r)).add
          (hd t i r)).add (hw t i r)
  exact ⟨fun k r ↦ (hInd k).1 r, fun k i r ↦ (hInd k).2 i r⟩

private lemma vecMean_deviation_noise_eq_zero [IsProbabilityMeasure μ]
    (hRun : AdmissibleStochasticRun sys μ x₀Init xInit w₀ w x₀ x u₀ u d₀ d)
    (t : Fin T) (i : Fin n) :
    vecMean μ (fun ω ↦ deviation (w t ω) i) = 0 := by
  rcases hRun with ⟨_, _, _, _, hw, _, _, _, _, _, hwMean, _⟩
  ext r
  have hwMeanAt : ∀ j : Fin n, ∫ ω, w t ω j r ∂μ = 0 := fun j ↦ by
    simpa [vecMean_apply] using congrFun (hwMean t j) r
  have hInt : ∀ j : Fin n, Integrable (fun ω ↦ w t ω j r) μ :=
    fun j ↦ (hw t j r).integrable one_le_two
  simp only [vecMean_apply, deviation_apply, meanField_apply, Pi.zero_apply]
  rw [integral_sub (hInt i) ((integrable_finsetSum Finset.univ fun j _ ↦ hInt j).const_mul _),
    integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ hInt j]
  simp [hwMeanAt]

private lemma vecMean_aug_noise_eq_zero [IsProbabilityMeasure μ]
    (hRun : AdmissibleStochasticRun sys μ x₀Init xInit w₀ w x₀ x u₀ u d₀ d)
    (t : Fin T) :
    vecMean μ (fun ω ↦ Sum.elim (w₀ t ω) (meanField (w t ω))) = 0 := by
  rcases hRun with ⟨_, _, _, _, hw, _, _, _, _, hw₀Mean, hwMean, _⟩
  ext (r | r)
  · simpa [vecMean_apply] using congrFun (hw₀Mean t) r
  · have hwMeanAt : ∀ j : Fin n, ∫ ω, w t ω j r ∂μ = 0 := fun j ↦ by
      simpa [vecMean_apply] using congrFun (hwMean t j) r
    have hInt : ∀ j : Fin n, Integrable (fun ω ↦ w t ω j r) μ :=
      fun j ↦ (hw t j r).integrable one_le_two
    simp only [vecMean_apply, Sum.elim_inr, meanField_apply, Pi.zero_apply]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ hInt j]
    simp [hwMeanAt]

private abbrev PreNoiseTuple (ℓx ℓu n : ℕ) :=
  (Fin ℓx → ℝ) × (Fin n → Fin ℓx → ℝ) × (Fin ℓu → ℝ) ×
    (Fin n → Fin ℓu → ℝ) × (Fin ℓx → ℝ) × (Fin n → Fin ℓx → ℝ)

private lemma measurable_preNoise_lincomb {ℓx ℓu n : ℕ} {ι : Type*}
    (Mx0 : Matrix ι (Fin ℓx) ℝ) (Mx : Fin n → Matrix ι (Fin ℓx) ℝ)
    (Mu0 : Matrix ι (Fin ℓu) ℝ) (Mu : Fin n → Matrix ι (Fin ℓu) ℝ)
    (Md0 : Matrix ι (Fin ℓx) ℝ) (Md : Fin n → Matrix ι (Fin ℓx) ℝ) :
    Measurable (fun p : PreNoiseTuple ℓx ℓu n ↦
      Mx0 *ᵥ p.1 + (∑ j : Fin n, Mx j *ᵥ p.2.1 j) +
        Mu0 *ᵥ p.2.2.1 + (∑ j : Fin n, Mu j *ᵥ p.2.2.2.1 j) +
        Md0 *ᵥ p.2.2.2.2.1 + (∑ j : Fin n, Md j *ᵥ p.2.2.2.2.2 j)) := by
  refine measurable_pi_iff.mpr fun r ↦ ?_
  have hx0 : ∀ c, Measurable (fun p : PreNoiseTuple ℓx ℓu n ↦ p.1 c) :=
    fun c ↦ (measurable_pi_apply c).comp measurable_fst
  have hx : ∀ j c, Measurable (fun p : PreNoiseTuple ℓx ℓu n ↦ p.2.1 j c) := fun j c ↦
    (measurable_pi_apply c).comp ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd))
  have hu0 : ∀ c, Measurable (fun p : PreNoiseTuple ℓx ℓu n ↦ p.2.2.1 c) := fun c ↦
    (measurable_pi_apply c).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have hu : ∀ j c, Measurable (fun p : PreNoiseTuple ℓx ℓu n ↦ p.2.2.2.1 j c) := fun j c ↦
    (measurable_pi_apply c).comp ((measurable_pi_apply j).comp
      (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  have hd0 : ∀ c, Measurable (fun p : PreNoiseTuple ℓx ℓu n ↦ p.2.2.2.2.1 c) := fun c ↦
    (measurable_pi_apply c).comp (measurable_fst.comp
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))))
  have hd : ∀ j c, Measurable (fun p : PreNoiseTuple ℓx ℓu n ↦ p.2.2.2.2.2 j c) := fun j c ↦
    (measurable_pi_apply c).comp ((measurable_pi_apply j).comp
      (measurable_snd.comp (measurable_snd.comp
        (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
  simp only [Pi.add_apply, Finset.sum_apply, Matrix.mulVec, dotProduct]
  exact (((((Finset.measurable_sum Finset.univ fun c _ ↦ (hx0 c).const_mul _).add
    (Finset.measurable_sum Finset.univ fun j _ ↦
      Finset.measurable_sum Finset.univ fun c _ ↦ (hx j c).const_mul _)).add
    (Finset.measurable_sum Finset.univ fun c _ ↦ (hu0 c).const_mul _)).add
    (Finset.measurable_sum Finset.univ fun j _ ↦
      Finset.measurable_sum Finset.univ fun c _ ↦ (hu j c).const_mul _)).add
    (Finset.measurable_sum Finset.univ fun c _ ↦ (hd0 c).const_mul _)).add
    (Finset.measurable_sum Finset.univ fun j _ ↦
      Finset.measurable_sum Finset.univ fun c _ ↦ (hd j c).const_mul _)

private lemma indepFun_dev_stage
    (hRun : AdmissibleStochasticRun sys μ x₀Init xInit w₀ w x₀ x u₀ u d₀ d)
    (t : Fin T) (i : Fin n) :
    IndepFun
      (fun ω ↦ sys.A t *ᵥ deviation (x t.castSucc ω) i +
        sys.B t *ᵥ deviation (u t ω) i + deviation (d t ω) i)
      (fun ω ↦ deviation (w t ω) i) μ := by
  let coeff : Fin n → ℝ := fun j ↦ (if j = i then 1 else 0) - (n : ℝ)⁻¹
  have hForm : ∀ {m : ℕ} (M : Matrix (Fin ℓx) (Fin m) ℝ) (v : Fin n → Fin m → ℝ),
      M *ᵥ deviation v i = ∑ j : Fin n, (coeff j • M) *ᵥ v j := by
    intro m M v; ext r
    simp only [coeff, sub_smul, ite_smul, one_smul, zero_smul, sub_mulVec, smul_mulVec,
      Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
      Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    simp only [Matrix.ite_apply, Matrix.zero_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, deviation_apply, meanField_apply, mul_sub,
      Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
  have hf : Measurable (fun p : PreNoiseTuple ℓx ℓu n ↦
      sys.A t *ᵥ deviation p.2.1 i + sys.B t *ᵥ deviation p.2.2.2.1 i +
        deviation p.2.2.2.2.2 i) := by
    have hEq : (fun p : PreNoiseTuple ℓx ℓu n ↦
        sys.A t *ᵥ deviation p.2.1 i + sys.B t *ᵥ deviation p.2.2.2.1 i +
          deviation p.2.2.2.2.2 i) =
        fun p ↦ (0 : Matrix (Fin ℓx) (Fin ℓx) ℝ) *ᵥ p.1 +
          (∑ j, (coeff j • sys.A t) *ᵥ p.2.1 j) +
          (0 : Matrix (Fin ℓx) (Fin ℓu) ℝ) *ᵥ p.2.2.1 +
          (∑ j, (coeff j • sys.B t) *ᵥ p.2.2.2.1 j) +
          (0 : Matrix (Fin ℓx) (Fin ℓx) ℝ) *ᵥ p.2.2.2.2.1 +
          (∑ j, (coeff j • (1 : Matrix (Fin ℓx) (Fin ℓx) ℝ)) *ᵥ p.2.2.2.2.2 j) := by
      ext p r
      rw [← hForm, ← hForm, ← hForm, Matrix.one_mulVec]
      simp [Matrix.zero_mulVec]
    rw [hEq]
    exact measurable_preNoise_lincomb _ _ _ _ _ _
  have hg : Measurable (fun q : (Fin ℓx → ℝ) × (Fin n → Fin ℓx → ℝ) ↦ deviation q.2 i) := by
    refine measurable_pi_iff.mpr fun r ↦ ?_
    have hw : ∀ j, Measurable (fun q : (Fin ℓx → ℝ) × (Fin n → Fin ℓx → ℝ) ↦ q.2 j r) :=
      fun j ↦ (measurable_pi_apply r).comp ((measurable_pi_apply j).comp measurable_snd)
    exact (hw i).sub ((Finset.measurable_sum Finset.univ fun j _ ↦ hw j).const_mul _)
  exact (hRun.2.2.2.2.2.2.2.2.2.2.2 t).comp hf hg

private lemma indepFun_aug_stage
    (hRun : AdmissibleStochasticRun sys μ x₀Init xInit w₀ w x₀ x u₀ u d₀ d)
    (t : Fin T) :
    IndepFun
      (fun ω ↦ sys.augA t *ᵥ Sum.elim (x₀ t.castSucc ω) (meanField (x t.castSucc ω)) +
        sys.augB t *ᵥ Sum.elim (u₀ t ω) (meanField (u t ω)) +
        Sum.elim (d₀ t ω) (meanField (d t ω)))
      (fun ω ↦ Sum.elim (w₀ t ω) (meanField (w t ω))) μ := by
  let leftBlk : ∀ {m : ℕ}, Matrix (Fin m ⊕ Fin m) (Fin m) ℝ := fun {m} ↦
    Matrix.of fun r c ↦ match r with | Sum.inl i => if i = c then 1 else 0 | Sum.inr _ => 0
  let rightBlk : ∀ {m : ℕ}, Matrix (Fin m ⊕ Fin m) (Fin m) ℝ := fun {m} ↦
    Matrix.of fun r c ↦ match r with | Sum.inl _ => 0 | Sum.inr i => if i = c then 1 else 0
  have hElim : ∀ {m : ℕ} (a b : Fin m → ℝ),
      Sum.elim a b = leftBlk *ᵥ a + rightBlk *ᵥ b := by
    intro m a b; ext (r | r) <;> simp [leftBlk, rightBlk, Matrix.mulVec, dotProduct]
  have hf : Measurable (fun p : PreNoiseTuple ℓx ℓu n ↦
      sys.augA t *ᵥ Sum.elim p.1 (meanField p.2.1) +
        sys.augB t *ᵥ Sum.elim p.2.2.1 (meanField p.2.2.2.1) +
        Sum.elim p.2.2.2.2.1 (meanField p.2.2.2.2.2)) := by
    have hEq : (fun p : PreNoiseTuple ℓx ℓu n ↦
        sys.augA t *ᵥ Sum.elim p.1 (meanField p.2.1) +
          sys.augB t *ᵥ Sum.elim p.2.2.1 (meanField p.2.2.2.1) +
          Sum.elim p.2.2.2.2.1 (meanField p.2.2.2.2.2)) =
        fun p ↦ (sys.augA t * leftBlk) *ᵥ p.1 +
          (∑ _ : Fin n, ((n : ℝ)⁻¹ • (sys.augA t * rightBlk)) *ᵥ p.2.1 ‹_›) +
          (sys.augB t * leftBlk) *ᵥ p.2.2.1 +
          (∑ _ : Fin n, ((n : ℝ)⁻¹ • (sys.augB t * rightBlk)) *ᵥ p.2.2.2.1 ‹_›) +
          leftBlk *ᵥ p.2.2.2.2.1 +
          (∑ _ : Fin n, ((n : ℝ)⁻¹ • rightBlk) *ᵥ p.2.2.2.2.2 ‹_›) := by
      ext p r
      rw [hElim p.1, hElim p.2.2.1, hElim p.2.2.2.2.1]
      simp only [Matrix.mulVec_add, mulVec_mulVec, smul_mulVec, ← Finset.smul_sum, meanField_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Matrix.mulVec, dotProduct,
        Finset.mul_sum]
      conv_lhs => arg 1; arg 1; arg 2; rw [Finset.sum_comm]
      conv_lhs => arg 1; arg 2; rw [Finset.sum_comm]
      conv_lhs => arg 2; rw [Finset.sum_comm]
      simp only [mul_comm, mul_assoc]; ac_rfl
    rw [hEq]; exact measurable_preNoise_lincomb _ _ _ _ _ _
  have hg : Measurable (fun q : (Fin ℓx → ℝ) × (Fin n → Fin ℓx → ℝ) ↦
      Sum.elim q.1 (meanField q.2)) := by
    refine measurable_pi_iff.mpr fun k ↦ ?_
    cases k with
    | inl r => exact (measurable_pi_apply r).comp measurable_fst
    | inr r =>
      have hw : ∀ j, Measurable (fun q : (Fin ℓx → ℝ) × (Fin n → Fin ℓx → ℝ) ↦ q.2 j r) :=
        fun j ↦ (measurable_pi_apply r).comp ((measurable_pi_apply j).comp measurable_snd)
      exact (Finset.measurable_sum Finset.univ fun j _ ↦ hw j).const_mul _
  exact (hRun.2.2.2.2.2.2.2.2.2.2.2 t).comp hf hg

private lemma integral_stage_avg_add {f : Fin T → Fin n → Ω → ℝ} {g : Fin T → Ω → ℝ}
    (hf : ∀ t i, Integrable (f t i) μ) (hg : ∀ t, Integrable (g t) μ) :
    (∫ ω, ∑ t : Fin T, ((n : ℝ)⁻¹ * ∑ i : Fin n, f t i ω + g t ω) ∂μ) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ t : Fin T, ∫ ω, f t i ω ∂μ +
        ∑ t : Fin T, ∫ ω, g t ω ∂μ := by
  have hSum : ∀ t ∈ (Finset.univ : Finset (Fin T)),
      Integrable (fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f t i ω + g t ω) μ := fun t _ ↦
    ((integrable_finsetSum (Finset.univ : Finset (Fin n)) fun i _ ↦ hf t i).const_mul _).add
      (hg t)
  rw [integral_finsetSum Finset.univ hSum]
  have hTerm : ∀ t : Fin T,
      (∫ ω, ((n : ℝ)⁻¹ * ∑ i : Fin n, f t i ω + g t ω) ∂μ) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, f t i ω ∂μ + ∫ ω, g t ω ∂μ := fun t ↦ by
    rw [integral_add ((integrable_finsetSum (Finset.univ : Finset (Fin n))
          fun i _ ↦ hf t i).const_mul _) (hg t),
      integral_const_mul, integral_finsetSum (Finset.univ : Finset (Fin n)) fun i _ ↦ hf t i]
  simp_rw [hTerm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]

section StageDefs

variable (sys : LeaderFollowerParams ℓx ℓu T) (γ : ℝ) (μ : Measure Ω)
  (x₀ : Fin (T + 1) → Ω → Fin ℓx → ℝ) (x : Fin (T + 1) → Ω → Fin n → Fin ℓx → ℝ)
  (u₀ : Fin T → Ω → Fin ℓu → ℝ) (u : Fin T → Ω → Fin n → Fin ℓu → ℝ)
  (d₀ : Fin T → Ω → Fin ℓx → ℝ) (d : Fin T → Ω → Fin n → Fin ℓx → ℝ)
  (w₀ : Fin T → Ω → Fin ℓx → ℝ) (w : Fin T → Ω → Fin n → Fin ℓx → ℝ)

omit [MeasurableSpace Ω] in
/-- Stage-`t` follower-`i` quadratic running cost in deviation coordinates. -/
@[expose] noncomputable def stageDevQuad (t : Fin T) (i : Fin n) (ω : Ω) : ℝ :=
  deviation (x t.castSucc ω) i ⬝ᵥ (sys.Q t *ᵥ deviation (x t.castSucc ω) i) +
    deviation (u t ω) i ⬝ᵥ (sys.R t *ᵥ deviation (u t ω) i) -
    γ ^ 2 * (deviation (d t ω) i ⬝ᵥ deviation (d t ω) i)

omit [MeasurableSpace Ω] in
/-- Evaluation formula for `stageDevQuad`. -/
@[simp] theorem stageDevQuad_apply (t : Fin T) (i : Fin n) (ω : Ω) :
    stageDevQuad sys γ x u d t i ω =
      deviation (x t.castSucc ω) i ⬝ᵥ (sys.Q t *ᵥ deviation (x t.castSucc ω) i) +
        deviation (u t ω) i ⬝ᵥ (sys.R t *ᵥ deviation (u t ω) i) -
        γ ^ 2 * (deviation (d t ω) i ⬝ᵥ deviation (d t ω) i) := rfl

omit [MeasurableSpace Ω] in
/-- Stage-`t` quadratic running cost in augmented leader/mean-field coordinates. -/
@[expose] noncomputable def stageAugQuad (t : Fin T) (ω : Ω) : ℝ :=
  Sum.elim (x₀ t.castSucc ω) (meanField (x t.castSucc ω)) ⬝ᵥ
      (sys.augQ t *ᵥ Sum.elim (x₀ t.castSucc ω) (meanField (x t.castSucc ω))) +
    Sum.elim (u₀ t ω) (meanField (u t ω)) ⬝ᵥ
      (sys.augR t *ᵥ Sum.elim (u₀ t ω) (meanField (u t ω))) -
    γ ^ 2 * (Sum.elim (d₀ t ω) (meanField (d t ω)) ⬝ᵥ Sum.elim (d₀ t ω) (meanField (d t ω)))

omit [MeasurableSpace Ω] in
/-- Evaluation formula for `stageAugQuad`. -/
@[simp] theorem stageAugQuad_apply (t : Fin T) (ω : Ω) :
    stageAugQuad sys γ x₀ x u₀ u d₀ d t ω =
      Sum.elim (x₀ t.castSucc ω) (meanField (x t.castSucc ω)) ⬝ᵥ
          (sys.augQ t *ᵥ Sum.elim (x₀ t.castSucc ω) (meanField (x t.castSucc ω))) +
        Sum.elim (u₀ t ω) (meanField (u t ω)) ⬝ᵥ
          (sys.augR t *ᵥ Sum.elim (u₀ t ω) (meanField (u t ω))) -
        γ ^ 2 * (Sum.elim (d₀ t ω) (meanField (d t ω)) ⬝ᵥ Sum.elim (d₀ t ω) (meanField (d t ω))) :=
  rfl

/-- Saddle-point optimal value `sys.optimalValue` evaluated at the initial-state and stage-noise
moments of a stochastic run. -/
@[expose] noncomputable def runOptimalValue : ℝ :=
  sys.optimalValue γ n
    (fun i ↦ vecCov μ (fun ω ↦ deviation (x 0 ω) i))
    (fun i ↦ vecMean μ (fun ω ↦ deviation (x 0 ω) i))
    (vecCov μ (fun ω ↦ Sum.elim (x₀ 0 ω) (meanField (x 0 ω))))
    (vecMean μ (fun ω ↦ Sum.elim (x₀ 0 ω) (meanField (x 0 ω))))
    (fun t i ↦ vecCov μ (fun ω ↦ deviation (w t ω) i))
    (fun t ↦ vecCov μ (fun ω ↦ Sum.elim (w₀ t ω) (meanField (w t ω))))

/-- Evaluation formula for `runOptimalValue`. -/
theorem runOptimalValue_apply :
    runOptimalValue sys γ μ x₀ x w₀ w =
      sys.optimalValue γ n
        (fun i ↦ vecCov μ (fun ω ↦ deviation (x 0 ω) i))
        (fun i ↦ vecMean μ (fun ω ↦ deviation (x 0 ω) i))
        (vecCov μ (fun ω ↦ Sum.elim (x₀ 0 ω) (meanField (x 0 ω))))
        (vecMean μ (fun ω ↦ Sum.elim (x₀ 0 ω) (meanField (x 0 ω))))
        (fun t i ↦ vecCov μ (fun ω ↦ deviation (w t ω) i))
        (fun t ↦ vecCov μ (fun ω ↦ Sum.elim (w₀ t ω) (meanField (w t ω)))) := rfl

end StageDefs

/-- Backward Riccati expectation telescoping lemma: given stage-wise quadratic completion
identities with integrable remainders `remDev` and `remAug` in deviation and augmented
coordinates, the expected `pathwiseCost` of any `AdmissibleStochasticRun` equals
`runOptimalValue` plus the expected sum of stage remainders. -/
theorem expected_pathwiseCost_of_stage_ident [NeZero n] [IsProbabilityMeasure μ]
    (hSymm : IsSymmetricParams sys) (γ : ℝ)
    (hRun : AdmissibleStochasticRun sys μ x₀Init xInit w₀ w x₀ x u₀ u d₀ d)
    (remDev : Fin T → Fin n → Ω → ℝ) (remAug : Fin T → Ω → ℝ)
    (hRemDevInt : ∀ t i, Integrable (remDev t i) μ)
    (hRemAugInt : ∀ t, Integrable (remAug t) μ)
    (hIdDev : ∀ (t : Fin T) (i : Fin n) (ω : Ω),
      let Xdev := sys.A t *ᵥ deviation (x t.castSucc ω) i +
        sys.B t *ᵥ deviation (u t ω) i + deviation (d t ω) i
      stageDevQuad sys γ x u d t i ω + Xdev ⬝ᵥ (sys.devRiccati γ t.succ *ᵥ Xdev) =
        deviation (x t.castSucc ω) i ⬝ᵥ
          (sys.devRiccati γ t.castSucc *ᵥ deviation (x t.castSucc ω) i) + remDev t i ω)
    (hIdAug : ∀ (t : Fin T) (ω : Ω),
      let zAug := Sum.elim (x₀ t.castSucc ω) (meanField (x t.castSucc ω))
      let vAug := Sum.elim (u₀ t ω) (meanField (u t ω))
      let eAug := Sum.elim (d₀ t ω) (meanField (d t ω))
      let Xaug := sys.augA t *ᵥ zAug + sys.augB t *ᵥ vAug + eAug
      stageAugQuad sys γ x₀ x u₀ u d₀ d t ω + Xaug ⬝ᵥ (sys.augRiccati γ t.succ *ᵥ Xaug) =
        zAug ⬝ᵥ (sys.augRiccati γ t.castSucc *ᵥ zAug) + remAug t ω) :
    ∫ ω, pathwiseCost sys γ (fun t ↦ x₀ t ω) (fun t ↦ x t ω)
        (fun t ↦ u₀ t ω) (fun t ↦ u t ω) (fun t ↦ d₀ t ω) (fun t ↦ d t ω) ∂μ =
      runOptimalValue sys γ μ x₀ x w₀ w +
        ∫ ω, ∑ t : Fin T, ((n : ℝ)⁻¹ * ∑ i : Fin n, remDev t i ω + remAug t ω) ∂μ := by
  have hIndDev := indepFun_dev_stage hRun; have hIndAug := indepFun_aug_stage hRun
  have hMeanDev := vecMean_deviation_noise_eq_zero hRun
  have hMeanAug := vecMean_aug_noise_eq_zero hRun
  rcases memLp_coupledTrajectory hRun with ⟨hLpX0, hLpX⟩
  rcases hRun with ⟨hTraj, _, _, hw₀, hw, hu₀, hu, hd₀, hd, _, _, _⟩
  have hLpDevX := fun k ↦ memLp_deviation_coord (hLpX k)
  have hLpDevU := fun t ↦ memLp_deviation_coord (hu t)
  have hLpDevD := fun t ↦ memLp_deviation_coord (hd t)
  have hLpDevW := fun t ↦ memLp_deviation_coord (hw t)
  have hLpAugX := fun k ↦ memLp_elim_coord (hLpX0 k) (memLp_meanField_coord (hLpX k))
  have hLpAugU := fun t ↦ memLp_elim_coord (hu₀ t) (memLp_meanField_coord (hu t))
  have hLpAugD := fun t ↦ memLp_elim_coord (hd₀ t) (memLp_meanField_coord (hd t))
  have hLpAugW := fun t ↦ memLp_elim_coord (hw₀ t) (memLp_meanField_coord (hw t))
  have hTeleDev : ∀ i : Fin n,
      (∑ t : Fin T, ∫ ω, stageDevQuad sys γ x u d t i ω ∂μ) =
      (sys.devRiccati γ 0 * vecCov μ (fun ω ↦ deviation (x 0 ω) i)).trace +
        vecMean μ (fun ω ↦ deviation (x 0 ω) i) ⬝ᵥ
          (sys.devRiccati γ 0 *ᵥ vecMean μ (fun ω ↦ deviation (x 0 ω) i)) +
        (∑ t : Fin T, (sys.devRiccati γ t.succ * vecCov μ (fun ω ↦ deviation (w t ω) i)).trace) +
        ∑ t : Fin T, ∫ ω, remDev t i ω ∂μ := fun i ↦
    telescope_stage_quad_sum (sys.devRiccati γ) (sys.devRiccati_last γ)
      (fun k ω ↦ deviation (x k ω) i) (hLpDevX 0 i) _ _ _ fun t ↦
      integral_stage_quad_step (sys.A t) (sys.B t) (sys.Q t) (sys.R t)
        (sys.devRiccati γ t.castSucc) (sys.devRiccati γ t.succ) γ
        (hLpDevX t.castSucc i) (hLpDevU t i) (hLpDevD t i) (hLpDevW t i)
        (funext fun ω ↦ by
          have hk := congrArg Prod.snd (congrFun (hTraj ω) t.succ)
          have hdev := deviation_coupledTrajectory_succ sys (x₀Init ω) (xInit ω)
            (fun s ↦ u₀ s ω) (fun s ↦ u s ω) (fun s ↦ d₀ s ω) (fun s ↦ d s ω)
            (fun s ↦ w₀ s ω) (fun s ↦ w s ω) t i
          dsimp only at hdev; rw [← hk, ← congrFun (hTraj ω) t.castSucc] at hdev; exact hdev)
        (hIndDev t i) (hMeanDev t i) (hRemDevInt t i) (hIdDev t i)
  have hTeleAug :
      (∑ t : Fin T, ∫ ω, stageAugQuad sys γ x₀ x u₀ u d₀ d t ω ∂μ) =
      (sys.augRiccati γ 0 * vecCov μ (fun ω ↦ Sum.elim (x₀ 0 ω) (meanField (x 0 ω)))).trace +
        vecMean μ (fun ω ↦ Sum.elim (x₀ 0 ω) (meanField (x 0 ω))) ⬝ᵥ
          (sys.augRiccati γ 0 *ᵥ vecMean μ (fun ω ↦ Sum.elim (x₀ 0 ω) (meanField (x 0 ω)))) +
        (∑ t : Fin T, (sys.augRiccati γ t.succ *
          vecCov μ (fun ω ↦ Sum.elim (w₀ t ω) (meanField (w t ω)))).trace) +
        ∑ t : Fin T, ∫ ω, remAug t ω ∂μ :=
    telescope_stage_quad_sum (sys.augRiccati γ) (sys.augRiccati_last γ)
      (fun k ω ↦ Sum.elim (x₀ k ω) (meanField (x k ω))) (hLpAugX 0) _ _ _ fun t ↦
      integral_stage_quad_step (sys.augA t) (sys.augB t) (sys.augQ t) (sys.augR t)
        (sys.augRiccati γ t.castSucc) (sys.augRiccati γ t.succ) γ
        (hLpAugX t.castSucc) (hLpAugU t) (hLpAugD t) (hLpAugW t)
        (funext fun ω ↦ by
          have haug := augState_coupledTrajectory_succ sys (x₀Init ω) (xInit ω)
            (fun s ↦ u₀ s ω) (fun s ↦ u s ω) (fun s ↦ d₀ s ω) (fun s ↦ d s ω)
            (fun s ↦ w₀ s ω) (fun s ↦ w s ω) t
          dsimp only at haug
          rw [← congrFun (hTraj ω) t.succ, ← congrFun (hTraj ω) t.castSucc] at haug; exact haug)
        (hIndAug t) (hMeanAug t) (hRemAugInt t) (hIdAug t)
  have hNormSq : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {v : Ω → ι → ℝ},
      (∀ r, MemLp (fun ω ↦ v ω r) 2 μ) → Integrable (fun ω ↦ γ ^ 2 * (v ω ⬝ᵥ v ω)) μ :=
    fun hv ↦ (integrable_quadForm 1 hv).const_mul (γ ^ 2) |>.congr
      (Filter.Eventually.of_forall fun ω ↦ by simp [Matrix.one_mulVec])
  have hStageDevInt : ∀ t i, Integrable (stageDevQuad sys γ x u d t i) μ := fun t i ↦
    ((integrable_quadForm (sys.Q t) (hLpDevX t.castSucc i)).add
      (integrable_quadForm (sys.R t) (hLpDevU t i))).sub (hNormSq (hLpDevD t i))
  have hStageAugInt : ∀ t, Integrable (stageAugQuad sys γ x₀ x u₀ u d₀ d t) μ := fun t ↦
    ((integrable_quadForm (sys.augQ t) (hLpAugX t.castSucc)).add
      (integrable_quadForm (sys.augR t) (hLpAugU t))).sub (hNormSq (hLpAugD t))
  have hDec : (fun ω ↦ pathwiseCost sys γ (fun t ↦ x₀ t ω) (fun t ↦ x t ω)
      (fun t ↦ u₀ t ω) (fun t ↦ u t ω) (fun t ↦ d₀ t ω) (fun t ↦ d t ω)) = fun ω ↦
        ∑ t : Fin T, ((n : ℝ)⁻¹ * ∑ i : Fin n, stageDevQuad sys γ x u d t i ω +
          stageAugQuad sys γ x₀ x u₀ u d₀ d t ω) := by
    ext ω; rw [pathwiseCost_eq_decoupled sys hSymm γ]
    simp only [stageDevQuad_apply, stageAugQuad_apply, add_sub_assoc, add_assoc]
  rw [hDec, integral_stage_avg_add hStageDevInt hStageAugInt]; simp_rw [hTeleDev]
  rw [hTeleAug, integral_stage_avg_add hRemDevInt hRemAugInt, runOptimalValue_apply,
    optimalValue_eq]
  simp only [Finset.sum_add_distrib, mul_add]; ring

end RunAnalysis

/-! ### Section 4: Closed-loop MFS execution and admissibility from primitive shocks -/

section ClosedLoopAdmissibility

private def projPrevHist {ℓx n m : ℕ}
    (h : PrimitiveHistory ℓx n (m + 1)) : PrimitiveHistory ℓx n m :=
  (h.1, h.2.1, fun s : Fin m ↦ h.2.2 s.castSucc)

private lemma measurable_projPrevHist {ℓx n m : ℕ} :
    Measurable (projPrevHist (ℓx := ℓx) (n := n) (m := m)) :=
  measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
    (measurable_pi_iff.mpr fun s ↦
      (measurable_pi_iff.mp (measurable_snd.comp measurable_snd)) s.castSucc))

private lemma projPrevHist_primitiveHistoryAt {Ω : Type*} {ℓx n T : ℕ}
    (x₀Init : Ω → Fin ℓx → ℝ) (xInit : Ω → Fin n → Fin ℓx → ℝ)
    (w₀ : Fin T → Ω → Fin ℓx → ℝ) (w : Fin T → Ω → Fin n → Fin ℓx → ℝ) (t : Fin T) (ω : Ω) :
    projPrevHist (primitiveHistoryAt x₀Init xInit w₀ w t.succ ω) =
      primitiveHistoryAt x₀Init xInit w₀ w t.castSucc ω := by
  ext <;> rfl

private lemma primitiveHistoryAt_last_noise {Ω : Type*} {ℓx n T : ℕ}
    (x₀Init : Ω → Fin ℓx → ℝ) (xInit : Ω → Fin n → Fin ℓx → ℝ)
    (w₀ : Fin T → Ω → Fin ℓx → ℝ) (w : Fin T → Ω → Fin n → Fin ℓx → ℝ) (t : Fin T) (ω : Ω) :
    (primitiveHistoryAt x₀Init xInit w₀ w t.succ ω).2.2 (Fin.last t.1) = (w₀ t ω, w t ω) := rfl

private lemma primitiveHistoryAt_zero_fst {Ω : Type*} {ℓx n T : ℕ}
    (x₀Init : Ω → Fin ℓx → ℝ) (xInit : Ω → Fin n → Fin ℓx → ℝ)
    (w₀ : Fin T → Ω → Fin ℓx → ℝ) (w : Fin T → Ω → Fin n → Fin ℓx → ℝ) (ω : Ω) :
    (primitiveHistoryAt x₀Init xInit w₀ w 0 ω).1 = x₀Init ω := rfl

private lemma primitiveHistoryAt_zero_snd {Ω : Type*} {ℓx n T : ℕ}
    (x₀Init : Ω → Fin ℓx → ℝ) (xInit : Ω → Fin n → Fin ℓx → ℝ)
    (w₀ : Fin T → Ω → Fin ℓx → ℝ) (w : Fin T → Ω → Fin n → Fin ℓx → ℝ) (ω : Ω) :
    (primitiveHistoryAt x₀Init xInit w₀ w 0 ω).2.1 = xInit ω := rfl

/-- Closed-loop state trajectory $(x^0_t, x^{1:n}_t)_{t=0}^T$ under an MFS feedback strategy `g`
driven by initial states `(x₀Init, xInit)`, open-loop disturbance sequences `(d₀, d)`, and stage
noises `(w₀, w)` per Equations (1)–(2) and Section II (lines 134–138). -/
@[expose] noncomputable def mfsDistTrajectory {ℓx ℓu n T : ℕ}
    (sys : LeaderFollowerParams ℓx ℓu T) (g : MFSStrategy ℓx ℓu n T)
    (x₀Init : Fin ℓx → ℝ) (xInit : Fin n → Fin ℓx → ℝ)
    (d₀ : Fin T → Fin ℓx → ℝ) (d : Fin T → Fin n → Fin ℓx → ℝ)
    (w₀ : Fin T → Fin ℓx → ℝ) (w : Fin T → Fin n → Fin ℓx → ℝ) :
    Fin (T + 1) → (Fin ℓx → ℝ) × (Fin n → Fin ℓx → ℝ) :=
  Fin.induction (x₀Init, xInit) fun t prev ↦
    let xbar := meanField prev.2
    let u₀t := g.leader t prev.1 xbar
    let ut := fun i ↦ g.follower t i (prev.2 i) xbar prev.1
    (sys.A₀ t *ᵥ prev.1 + sys.B₀ t *ᵥ u₀t + sys.S₀ t *ᵥ xbar + d₀ t + w₀ t,
     fun i ↦ sys.A t *ᵥ prev.2 i + sys.B t *ᵥ ut i + sys.S t *ᵥ xbar +
       sys.E t *ᵥ prev.1 + d t i + w t i)

/-- Value of `mfsDistTrajectory` at initial stage `0`. -/
@[simp, grind =] lemma mfsDistTrajectory_zero {ℓx ℓu n T : ℕ}
    (sys : LeaderFollowerParams ℓx ℓu T) (g : MFSStrategy ℓx ℓu n T)
    (x₀Init : Fin ℓx → ℝ) (xInit : Fin n → Fin ℓx → ℝ)
    (d₀ : Fin T → Fin ℓx → ℝ) (d : Fin T → Fin n → Fin ℓx → ℝ)
    (w₀ : Fin T → Fin ℓx → ℝ) (w : Fin T → Fin n → Fin ℓx → ℝ) :
    mfsDistTrajectory sys g x₀Init xInit d₀ d w₀ w 0 = (x₀Init, xInit) :=
  Fin.induction_zero _ _

/-- One-step transition of `mfsDistTrajectory` from `t.castSucc` to `t.succ`. -/
@[simp, grind =] lemma mfsDistTrajectory_succ {ℓx ℓu n T : ℕ}
    (sys : LeaderFollowerParams ℓx ℓu T) (g : MFSStrategy ℓx ℓu n T)
    (x₀Init : Fin ℓx → ℝ) (xInit : Fin n → Fin ℓx → ℝ)
    (d₀ : Fin T → Fin ℓx → ℝ) (d : Fin T → Fin n → Fin ℓx → ℝ)
    (w₀ : Fin T → Fin ℓx → ℝ) (w : Fin T → Fin n → Fin ℓx → ℝ) (t : Fin T) :
    mfsDistTrajectory sys g x₀Init xInit d₀ d w₀ w t.succ =
      let prev := mfsDistTrajectory sys g x₀Init xInit d₀ d w₀ w t.castSucc
      let xbar := meanField prev.2
      let u₀t := g.leader t prev.1 xbar
      let ut := fun i ↦ g.follower t i (prev.2 i) xbar prev.1
      (sys.A₀ t *ᵥ prev.1 + sys.B₀ t *ᵥ u₀t + sys.S₀ t *ᵥ xbar + d₀ t + w₀ t,
       fun i ↦ sys.A t *ᵥ prev.2 i + sys.B t *ᵥ ut i + sys.S t *ᵥ xbar +
         sys.E t *ᵥ prev.1 + d t i + w t i) :=
  Fin.induction_succ _ _ t

/-- Agreement between `mfsDistTrajectory` and `coupledTrajectory` under the controls induced by
`g`. -/
theorem mfsDistTrajectory_eq_coupledTrajectory {ℓx ℓu n T : ℕ}
    (sys : LeaderFollowerParams ℓx ℓu T) (g : MFSStrategy ℓx ℓu n T)
    (x₀Init : Fin ℓx → ℝ) (xInit : Fin n → Fin ℓx → ℝ)
    (d₀ : Fin T → Fin ℓx → ℝ) (d : Fin T → Fin n → Fin ℓx → ℝ)
    (w₀ : Fin T → Fin ℓx → ℝ) (w : Fin T → Fin n → Fin ℓx → ℝ) :
    let traj := mfsDistTrajectory sys g x₀Init xInit d₀ d w₀ w
    traj = coupledTrajectory sys x₀Init xInit
      (fun t ↦ g.leader t (traj t.castSucc).1 (meanField (traj t.castSucc).2))
      (fun t i ↦ g.follower t i ((traj t.castSucc).2 i)
        (meanField (traj t.castSucc).2) (traj t.castSucc).1)
      d₀ d w₀ w := by
  dsimp only
  funext k
  induction k using Fin.induction with
  | zero => simp
  | succ t ih =>
    rw [mfsDistTrajectory_succ, coupledTrajectory_succ]
    dsimp only
    rw [← ih]

/-- Agreement between `mfsClosedLoopTrajectory` and `mfsDistTrajectory` evaluated at the
feedback disturbances induced by `dPol`. -/
theorem mfsClosedLoopTrajectory_eq_mfsDistTrajectory {ℓx ℓu n T : ℕ}
    (sys : LeaderFollowerParams ℓx ℓu T) (g : MFSStrategy ℓx ℓu n T)
    (dPol : DisturbancePolicy ℓx n T)
    (x₀Init : Fin ℓx → ℝ) (xInit : Fin n → Fin ℓx → ℝ)
    (w₀ : Fin T → Fin ℓx → ℝ) (w : Fin T → Fin n → Fin ℓx → ℝ) :
    let fb := mfsClosedLoopTrajectory sys g dPol x₀Init xInit w₀ w
    fb = mfsDistTrajectory sys g x₀Init xInit
      (fun t ↦ dPol.leader t (fb t.castSucc).1 (fb t.castSucc).2)
      (fun t i ↦ dPol.follower t i (fb t.castSucc).1 (fb t.castSucc).2) w₀ w := by
  dsimp only
  funext k
  induction k using Fin.induction with
  | zero => simp
  | succ t ih =>
    rw [mfsClosedLoopTrajectory_succ, mfsDistTrajectory_succ]
    dsimp only
    rw [← ih]

/-- Executing `mfsClosedLoopTrajectory sys g dPol` pathwise realizes `FollowsMFSStrategy g`. -/
theorem followsMFSStrategy_mfsClosedLoopTrajectory {Ω : Type*} {ℓx ℓu n T : ℕ}
    (sys : LeaderFollowerParams ℓx ℓu T) (g : MFSStrategy ℓx ℓu n T)
    (dPol : DisturbancePolicy ℓx n T)
    (x₀Init : Ω → Fin ℓx → ℝ) (xInit : Ω → Fin n → Fin ℓx → ℝ)
    (w₀ : Fin T → Ω → Fin ℓx → ℝ) (w : Fin T → Ω → Fin n → Fin ℓx → ℝ) :
    let fb := fun ω ↦ mfsClosedLoopTrajectory sys g dPol (x₀Init ω) (xInit ω) (w₀ · ω) (w · ω)
    FollowsMFSStrategy g
      (fun k ω ↦ (fb ω k).1) (fun k ω ↦ (fb ω k).2)
      (fun t ω ↦ g.leader t (fb ω t.castSucc).1 (meanField (fb ω t.castSucc).2))
      (fun t ω i ↦ g.follower t i ((fb ω t.castSucc).2 i)
        (meanField (fb ω t.castSucc).2) (fb ω t.castSucc).1) :=
  fun _ _ ↦ ⟨rfl, fun _ ↦ rfl⟩

/-- Executing `mfsClosedLoopTrajectory sys g dPol` pathwise realizes
`FollowsDisturbancePolicy dPol`. -/
theorem followsDisturbancePolicy_mfsClosedLoopTrajectory {Ω : Type*} {ℓx ℓu n T : ℕ}
    (sys : LeaderFollowerParams ℓx ℓu T) (g : MFSStrategy ℓx ℓu n T)
    (dPol : DisturbancePolicy ℓx n T)
    (x₀Init : Ω → Fin ℓx → ℝ) (xInit : Ω → Fin n → Fin ℓx → ℝ)
    (w₀ : Fin T → Ω → Fin ℓx → ℝ) (w : Fin T → Ω → Fin n → Fin ℓx → ℝ) :
    let fb := fun ω ↦ mfsClosedLoopTrajectory sys g dPol (x₀Init ω) (xInit ω) (w₀ · ω) (w · ω)
    FollowsDisturbancePolicy dPol
      (fun k ω ↦ (fb ω k).1) (fun k ω ↦ (fb ω k).2)
      (fun t ω ↦ dPol.leader t (fb ω t.castSucc).1 (fb ω t.castSucc).2)
      (fun t ω i ↦ dPol.follower t i (fb ω t.castSucc).1 (fb ω t.castSucc).2) :=
  fun _ _ ↦ ⟨rfl, fun _ ↦ rfl⟩

/-- Admissibility of a Mean-Field Sharing (MFS) control strategy `g` on `(Ω, μ)`
(`final_conf.tex:133-148`): Borel measurability of the leader and follower feedback laws and
preservation of coordinatewise square integrability `MemLp · 2 μ`. -/
structure IsAdmissibleMFSStrategy {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {ℓx ℓu n T : ℕ} (g : MFSStrategy ℓx ℓu n T) : Prop where
  /-- Stagewise Borel measurability of the leader MFS law $g^0_t(x^0_t, \bar{x}_t)$. -/
  leader_measurable : ∀ t : Fin T,
    Measurable fun p : (Fin ℓx → ℝ) × (Fin ℓx → ℝ) ↦ g.leader t p.1 p.2
  /-- Stagewise Borel measurability of each follower MFS law $g^i_t(x^i_t, \bar{x}_t, x^0_t)$. -/
  follower_measurable : ∀ (t : Fin T) (i : Fin n),
    Measurable fun p : (Fin ℓx → ℝ) × (Fin ℓx → ℝ) × (Fin ℓx → ℝ) ↦
      g.follower t i p.1 p.2.1 p.2.2
  /-- Coordinatewise `L²(μ)` preservation for the leader MFS law. -/
  leader_memLp : ∀ (t : Fin T) {X₀ Xbar : Ω → Fin ℓx → ℝ},
    (∀ r, MemLp (fun ω ↦ X₀ ω r) 2 μ) → (∀ r, MemLp (fun ω ↦ Xbar ω r) 2 μ) →
    ∀ r, MemLp (fun ω ↦ g.leader t (X₀ ω) (Xbar ω) r) 2 μ
  /-- Coordinatewise `L²(μ)` preservation for each follower MFS law. -/
  follower_memLp : ∀ (t : Fin T) (i : Fin n) {Xi Xbar X₀ : Ω → Fin ℓx → ℝ},
    (∀ r, MemLp (fun ω ↦ Xi ω r) 2 μ) → (∀ r, MemLp (fun ω ↦ Xbar ω r) 2 μ) →
    (∀ r, MemLp (fun ω ↦ X₀ ω r) 2 μ) →
    ∀ r, MemLp (fun ω ↦ g.follower t i (Xi ω) (Xbar ω) (X₀ ω) r) 2 μ

/-- The saddle-point strategy `sys.optimalMFSStrategy γ n` of Theorem 1(2) is an admissible MFS
strategy on every measurable space `(Ω, μ)`. -/
theorem isAdmissibleMFSStrategy_optimalMFSStrategy {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {ℓx ℓu n T : ℕ} (sys : LeaderFollowerParams ℓx ℓu T) (γ : ℝ) :
    IsAdmissibleMFSStrategy μ (sys.optimalMFSStrategy γ n) where
  leader_measurable t := by
    refine measurable_pi_iff.mpr fun r ↦ ?_
    simp only [LeaderFollowerParams.optimalMFSStrategy_leader, Pi.add_apply, Matrix.mulVec,
      dotProduct]
    fun_prop
  follower_measurable t i := by
    refine measurable_pi_iff.mpr fun r ↦ ?_
    simp only [LeaderFollowerParams.optimalMFSStrategy_follower, Pi.add_apply, Matrix.mulVec,
      dotProduct]
    fun_prop
  leader_memLp := fun t {_ _} hX₀ hXbar r ↦
    (memLp_mulVec_coord (sys.augGain11 γ t) hX₀ r).add
      (memLp_mulVec_coord (sys.augGain12 γ t) hXbar r)
  follower_memLp := fun t _ {_ _ _} hXi hXbar hX₀ r ↦
    ((memLp_mulVec_coord (sys.devGain γ t) hXi r).add
      (memLp_mulVec_coord (sys.augGain21 γ t) hX₀ r)).add
      (memLp_mulVec_coord (sys.augGain22 γ t - sys.devGain γ t) hXbar r)

/-- Every deterministic finite-horizon disturbance schedule `(d₀Det, dDet)` defines an admissible
non-anticipative disturbance process (`IsAdmissibleDisturbance`) on any probability space. -/
theorem isAdmissibleDisturbance_deterministic {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {ℓx n T : ℕ}
    (x₀Init : Ω → Fin ℓx → ℝ) (xInit : Ω → Fin n → Fin ℓx → ℝ)
    (w₀ : Fin T → Ω → Fin ℓx → ℝ) (w : Fin T → Ω → Fin n → Fin ℓx → ℝ)
    (d₀Det : Fin T → Fin ℓx → ℝ) (dDet : Fin T → Fin n → Fin ℓx → ℝ) :
    IsAdmissibleDisturbance μ x₀Init xInit w₀ w
      (fun t _ ↦ d₀Det t) (fun t _ ↦ dDet t) where
  d₀_memLp t k := memLp_const (d₀Det t k)
  d_memLp t i k := memLp_const (dDet t i k)
  adapted t := ⟨fun _ ↦ d₀Det t, fun _ ↦ dDet t, measurable_const, measurable_const,
    fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma measurable_meanField_pi {n d : ℕ} :
    Measurable (meanField (n := n) (d := d)) := by
  refine measurable_pi_iff.mpr fun r ↦ ?_
  simp only [meanField_apply]
  fun_prop

/-- Closed-loop execution of any admissible MFS strategy `g` (`IsAdmissibleMFSStrategy μ g`)
against any non-anticipative square-integrable disturbance `(d₀, d)` (`IsAdmissibleDisturbance`)
under primitive square-integrable, zero-mean, stage-wise independent shock inputs produces an
`AdmissibleStochasticRun` realizing `FollowsMFSStrategy g`. -/
theorem admissibleStochasticRun_mfsDistTrajectory {Ω : Type*} [MeasurableSpace Ω]
    {ℓx ℓu n T : ℕ} (sys : LeaderFollowerParams ℓx ℓu T) (μ : Measure Ω)
    {x₀Init : Ω → Fin ℓx → ℝ} {xInit : Ω → Fin n → Fin ℓx → ℝ}
    {w₀ : Fin T → Ω → Fin ℓx → ℝ} {w : Fin T → Ω → Fin n → Fin ℓx → ℝ}
    (hx₀ : ∀ r, MemLp (fun ω ↦ x₀Init ω r) 2 μ)
    (hx : ∀ i r, MemLp (fun ω ↦ xInit ω i r) 2 μ)
    (hw₀ : ∀ t r, MemLp (fun ω ↦ w₀ t ω r) 2 μ)
    (hw : ∀ t i r, MemLp (fun ω ↦ w t ω i r) 2 μ)
    (hw₀Mean : ∀ t, vecMean μ (w₀ t) = 0)
    (hwMean : ∀ t i, vecMean μ (fun ω ↦ w t ω i) = 0)
    (hIndep : ∀ t : Fin T, IndepFun (fun ω ↦ (w₀ t ω, w t ω))
      (primitiveHistoryAt x₀Init xInit w₀ w t.castSucc) μ)
    {g : MFSStrategy ℓx ℓu n T} (hg : IsAdmissibleMFSStrategy μ g)
    {d₀ : Fin T → Ω → Fin ℓx → ℝ} {d : Fin T → Ω → Fin n → Fin ℓx → ℝ}
    (hd : IsAdmissibleDisturbance μ x₀Init xInit w₀ w d₀ d) :
    let traj := fun ω ↦
      mfsDistTrajectory sys g (x₀Init ω) (xInit ω) (d₀ · ω) (d · ω) (w₀ · ω) (w · ω)
    let x₀ := fun k ω ↦ (traj ω k).1
    let x := fun k ω ↦ (traj ω k).2
    let u₀ := fun t ω ↦ g.leader t (x₀ t.castSucc ω) (meanField (x t.castSucc ω))
    let u := fun t ω i ↦
      g.follower t i (x t.castSucc ω i) (meanField (x t.castSucc ω)) (x₀ t.castSucc ω)
    AdmissibleStochasticRun sys μ x₀Init xInit w₀ w x₀ x u₀ u d₀ d ∧
      FollowsMFSStrategy g x₀ x u₀ u := by
  dsimp only
  set traj := fun ω ↦
    mfsDistTrajectory sys g (x₀Init ω) (xInit ω) (d₀ · ω) (d · ω) (w₀ · ω) (w · ω)
  set x₀ : Fin (T + 1) → Ω → Fin ℓx → ℝ := fun k ω ↦ (traj ω k).1
  set x : Fin (T + 1) → Ω → Fin n → Fin ℓx → ℝ := fun k ω ↦ (traj ω k).2
  set u₀ : Fin T → Ω → Fin ℓu → ℝ :=
    fun t ω ↦ g.leader t (x₀ t.castSucc ω) (meanField (x t.castSucc ω))
  set u : Fin T → Ω → Fin n → Fin ℓu → ℝ := fun t ω i ↦
    g.follower t i (x t.castSucc ω i) (meanField (x t.castSucc ω)) (x₀ t.castSucc ω)
  have hState : ∀ k : Fin (T + 1),
      (∀ r, MemLp (fun ω ↦ x₀ k ω r) 2 μ) ∧
      (∀ i r, MemLp (fun ω ↦ x k ω i r) 2 μ) ∧
      ∃ (ψ₀ : PrimitiveHistory ℓx n k.1 → Fin ℓx → ℝ)
        (ψ : PrimitiveHistory ℓx n k.1 → Fin n → Fin ℓx → ℝ),
        Measurable ψ₀ ∧ Measurable ψ ∧
        (∀ ω, x₀ k ω = ψ₀ (primitiveHistoryAt x₀Init xInit w₀ w k ω)) ∧
        (∀ ω, x k ω = ψ (primitiveHistoryAt x₀Init xInit w₀ w k ω)) := by
    intro k
    induction k using Fin.induction with
    | zero =>
      refine ⟨?_, ?_, fun h ↦ h.1, fun h ↦ h.2.1, measurable_fst,
        measurable_fst.comp measurable_snd, fun ω ↦ ?_, fun ω ↦ ?_⟩
      · intro r; simpa [x₀, traj] using hx₀ r
      · intro i r; simpa [x, traj] using hx i r
      · simp [x₀, traj, primitiveHistoryAt_zero_fst]
      · simp [x, traj, primitiveHistoryAt_zero_snd]
    | succ t ih =>
      obtain ⟨hx0t, hxt, ψ₀, ψ, hψ₀m, hψm, hψ₀eq, hψeq⟩ := ih
      obtain ⟨φ₀, φ, hφ₀m, hφm, hφ₀eq, hφeq⟩ := hd.adapted t
      have hu0t : ∀ r, MemLp (fun ω ↦ u₀ t ω r) 2 μ :=
        hg.leader_memLp t hx0t (memLp_meanField_coord hxt)
      have hut : ∀ i r, MemLp (fun ω ↦ u t ω i r) 2 μ :=
        fun i ↦ hg.follower_memLp t i (hxt i) (memLp_meanField_coord hxt) hx0t
      have hx0Next : ∀ r, MemLp (fun ω ↦ x₀ t.succ ω r) 2 μ := fun r ↦ by
        simp only [x₀, traj, mfsDistTrajectory_succ]
        exact ((((memLp_mulVec_coord (sys.A₀ t) hx0t r).add
          (memLp_mulVec_coord (sys.B₀ t) hu0t r)).add
          (memLp_mulVec_coord (sys.S₀ t) (memLp_meanField_coord hxt) r)).add
          (hd.d₀_memLp t r)).add (hw₀ t r)
      have hxNext : ∀ i r, MemLp (fun ω ↦ x t.succ ω i r) 2 μ := fun i r ↦ by
        simp only [x, traj, mfsDistTrajectory_succ]
        exact (((((memLp_mulVec_coord (sys.A t) (hxt i) r).add
          (memLp_mulVec_coord (sys.B t) (hut i) r)).add
          (memLp_mulVec_coord (sys.S t) (memLp_meanField_coord hxt) r)).add
          (memLp_mulVec_coord (sys.E t) hx0t r)).add
          (hd.d_memLp t i r)).add (hw t i r)
      let prevH := projPrevHist (ℓx := ℓx) (n := n) (m := t.1)
      have hψ₀p : Measurable (ψ₀ ∘ prevH) := hψ₀m.comp measurable_projPrevHist
      have hψp : Measurable (ψ ∘ prevH) := hψm.comp measurable_projPrevHist
      have hφ₀p : Measurable (φ₀ ∘ prevH) := hφ₀m.comp measurable_projPrevHist
      have hφp : Measurable (φ ∘ prevH) := hφm.comp measurable_projPrevHist
      have hbar_p : Measurable (fun h ↦ meanField (ψ (prevH h))) :=
        measurable_meanField_pi.comp hψp
      have hu₀_p : Measurable (fun h ↦ g.leader t (ψ₀ (prevH h)) (meanField (ψ (prevH h)))) :=
        (hg.leader_measurable t).comp (hψ₀p.prodMk hbar_p)
      have hu_p : ∀ i, Measurable (fun h ↦
          g.follower t i (ψ (prevH h) i) (meanField (ψ (prevH h))) (ψ₀ (prevH h))) := fun i ↦
        (hg.follower_measurable t i).comp
          (((measurable_pi_apply i).comp hψp).prodMk (hbar_p.prodMk hψ₀p))
      have hwLast : Measurable (fun h : PrimitiveHistory ℓx n (t.1 + 1) ↦ h.2.2 (Fin.last t.1)) :=
        (measurable_pi_apply (Fin.last t.1)).comp (measurable_snd.comp measurable_snd)
      let ψ₀Next : PrimitiveHistory ℓx n (t.1 + 1) → Fin ℓx → ℝ := fun h ↦
        sys.A₀ t *ᵥ ψ₀ (prevH h) +
          sys.B₀ t *ᵥ g.leader t (ψ₀ (prevH h)) (meanField (ψ (prevH h))) +
          sys.S₀ t *ᵥ meanField (ψ (prevH h)) + φ₀ (prevH h) + (h.2.2 (Fin.last t.1)).1
      let ψNext : PrimitiveHistory ℓx n (t.1 + 1) → Fin n → Fin ℓx → ℝ := fun h i ↦
        sys.A t *ᵥ ψ (prevH h) i +
          sys.B t *ᵥ g.follower t i (ψ (prevH h) i) (meanField (ψ (prevH h))) (ψ₀ (prevH h)) +
          sys.S t *ᵥ meanField (ψ (prevH h)) +
          sys.E t *ᵥ ψ₀ (prevH h) + φ (prevH h) i + (h.2.2 (Fin.last t.1)).2 i
      have hψ₀Next_m : Measurable ψ₀Next := by
        refine measurable_pi_iff.mpr fun r ↦ ?_
        simp only [ψ₀Next, Pi.add_apply, Matrix.mulVec, dotProduct]
        have hw₀Last : Measurable (fun h : PrimitiveHistory ℓx n (t.1 + 1) ↦
            (h.2.2 (Fin.last t.1)).1 r) :=
          (measurable_pi_apply r).comp (measurable_fst.comp hwLast)
        exact (((((Finset.measurable_sum Finset.univ fun c _ ↦
            ((measurable_pi_apply c).comp hψ₀p).const_mul _).add
          (Finset.measurable_sum Finset.univ fun c _ ↦
            ((measurable_pi_apply c).comp hu₀_p).const_mul _)).add
          (Finset.measurable_sum Finset.univ fun c _ ↦
            ((measurable_pi_apply c).comp hbar_p).const_mul _)).add
          ((measurable_pi_apply r).comp hφ₀p)).add hw₀Last)
      have hψNext_m : Measurable ψNext := by
        refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun r ↦ ?_
        simp only [ψNext, Pi.add_apply, Matrix.mulVec, dotProduct]
        have hwiLast : Measurable (fun h : PrimitiveHistory ℓx n (t.1 + 1) ↦
            (h.2.2 (Fin.last t.1)).2 i r) :=
          (measurable_pi_apply r).comp ((measurable_pi_apply i).comp (measurable_snd.comp hwLast))
        exact ((((((Finset.measurable_sum Finset.univ fun c _ ↦
            ((measurable_pi_apply c).comp ((measurable_pi_apply i).comp hψp)).const_mul _).add
          (Finset.measurable_sum Finset.univ fun c _ ↦
            ((measurable_pi_apply c).comp (hu_p i)).const_mul _)).add
          (Finset.measurable_sum Finset.univ fun c _ ↦
            ((measurable_pi_apply c).comp hbar_p).const_mul _)).add
          (Finset.measurable_sum Finset.univ fun c _ ↦
            ((measurable_pi_apply c).comp hψ₀p).const_mul _)).add
          ((measurable_pi_apply r).comp ((measurable_pi_apply i).comp hφp))).add hwiLast)
      refine ⟨hx0Next, hxNext, ψ₀Next, ψNext, hψ₀Next_m, hψNext_m, fun ω ↦ ?_, fun ω ↦ ?_⟩
      · simp only [x₀, traj, mfsDistTrajectory_succ, ψ₀Next, prevH,
          projPrevHist_primitiveHistoryAt, primitiveHistoryAt_last_noise]
        rw [← hψ₀eq ω, ← hψeq ω, ← hφ₀eq ω]
      · ext i r
        simp only [x, traj, mfsDistTrajectory_succ, ψNext, prevH,
          projPrevHist_primitiveHistoryAt, primitiveHistoryAt_last_noise]
        rw [← hψ₀eq ω, ← hψeq ω, ← hφeq ω]
  refine ⟨⟨?_, hx₀, hx, hw₀, hw, ?_, ?_, hd.d₀_memLp, hd.d_memLp, hw₀Mean, hwMean, ?_⟩,
    fun _ _ ↦ ⟨rfl, fun _ ↦ rfl⟩⟩
  · intro ω
    exact mfsDistTrajectory_eq_coupledTrajectory sys g (x₀Init ω) (xInit ω)
      (d₀ · ω) (d · ω) (w₀ · ω) (w · ω)
  · intro t r
    exact hg.leader_memLp t (hState t.castSucc).1
      (memLp_meanField_coord (hState t.castSucc).2.1) r
  · intro t i r
    exact hg.follower_memLp t i ((hState t.castSucc).2.1 i)
      (memLp_meanField_coord (hState t.castSucc).2.1) (hState t.castSucc).1 r
  · intro t
    obtain ⟨ψ₀, ψ, hψ₀m, hψm, hψ₀eq, hψeq⟩ := (hState t.castSucc).2.2
    obtain ⟨φ₀, φ, hφ₀m, hφm, hφ₀eq, hφeq⟩ := hd.adapted t
    have hbar_m : Measurable (fun h ↦ meanField (ψ h)) := measurable_meanField_pi.comp hψm
    have hu₀_m : Measurable (fun h ↦ g.leader t (ψ₀ h) (meanField (ψ h))) :=
      (hg.leader_measurable t).comp (hψ₀m.prodMk hbar_m)
    have hu_m : Measurable (fun h ↦
        fun i ↦ g.follower t i (ψ h i) (meanField (ψ h)) (ψ₀ h)) :=
      measurable_pi_iff.mpr fun i ↦ (hg.follower_measurable t i).comp
        (((measurable_pi_apply i).comp hψm).prodMk (hbar_m.prodMk hψ₀m))
    let Θ : PrimitiveHistory ℓx n t.1 → PreNoiseTuple ℓx ℓu n := fun h ↦
      (ψ₀ h, ψ h, g.leader t (ψ₀ h) (meanField (ψ h)),
        (fun i ↦ g.follower t i (ψ h i) (meanField (ψ h)) (ψ₀ h)), φ₀ h, φ h)
    have hΘ_meas : Measurable Θ :=
      hψ₀m.prodMk (hψm.prodMk (hu₀_m.prodMk (hu_m.prodMk (hφ₀m.prodMk hφm))))
    have hTupleEq : (fun ω ↦ (x₀ t.castSucc ω, x t.castSucc ω, u₀ t ω, u t ω, d₀ t ω, d t ω)) =
        Θ ∘ primitiveHistoryAt x₀Init xInit w₀ w t.castSucc := by
      ext ω : 1
      simp only [Function.comp_apply, Θ, u₀, u, hψ₀eq ω, hψeq ω, hφ₀eq ω, hφeq ω]
    rw [hTupleEq]
    exact (hIndep t).symm.comp hΘ_meas measurable_id

end ClosedLoopAdmissibility

end Papers.arxiv_2012_02838
