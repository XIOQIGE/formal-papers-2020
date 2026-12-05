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

public import Papers.arxiv_2012_02838.StochasticValue

/-!
# Saddle-Point Optimal MFS Strategy and Finite-Horizon Value (Theorem 1)

Finite-horizon stochastic completion of squares and saddle-point equilibrium verification for the
Mean-Field Sharing (MFS) leader-follower MinMax team problem (`Problem 1`) of Baharloo,
Arabneydi, and Aghdam (`arXiv:2012.02838`, Theorem 1 and Appendix A):

- **Finite-horizon expected cost completion of squares
  (`expected_pathwiseCost_completion_of_squares`)**: telescoping backward Riccati dynamic
  programming identity decomposing expected `pathwiseCost` into the saddle-point value
  `LeaderFollowerParams.optimalValue`, a nonnegative control-deviation penalty, and a nonpositive
  disturbance-deviation term.
- **Theorem 1 (`theorem1_optimalValue`, `theorem1_disturbance_optimality`,
  `theorem1_strategy_optimality_and_uniqueness`, `theorem1_saddlePoint`)**: exact optimal
  performance formula (Theorem 1(3)), worst-case disturbance characterization and almost-sure
  uniqueness, optimal MFS strategy characterization and almost-sure uniqueness, and combined
  saddle-point equilibrium (Theorem 1(1)–(3)).
- **Unconditional closed-loop Problem 1 saddle-point & minimax value
  (`admissibleStochasticRun_mfsClosedLoop_worstCase`,
  `admissibleStochasticRun_optimalMFSStrategy_worstCaseDisturbance`, `mfsExpectedCost`,
  `theorem1_problem1_saddlePoint`, `theorem1_saddlePoint_of_assumpFollowerIID`)**: closed-loop
  existence, admissibility, saddle-point inequalities, almost-sure uniqueness, and the exact
  Problem 1 minimax identity $J^{\gamma,\ast}_n = \inf_{\mathbf{g}} \sup_{\mathbf{d}}
  J^\gamma_n(\mathbf{g}, \mathbf{d})$ directly from primitive square-integrable, zero-mean,
  stage-wise independent shock inputs (`final_conf.tex:126,165,242-262`).

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `expected_pathwiseCost_completion_of_squares`.
- `theorem1_optimalValue`, `theorem1_disturbance_optimality`,
  `theorem1_strategy_optimality_and_uniqueness`, `theorem1_saddlePoint`.
- `admissibleStochasticRun_mfsClosedLoop_worstCase`,
  `admissibleStochasticRun_optimalMFSStrategy_worstCaseDisturbance`,
  `mfsExpectedCost`, `theorem1_problem1_saddlePoint`,
  `theorem1_saddlePoint_of_assumpFollowerIID`.

## Source correspondence

Compiled source `final_conf.tex` (`arXiv:2012.02838`):
- Section II: primitive independent random variables (line 126), cost Equation (3)
  (lines 154–157), and Problem 1 (lines 162–167).
- Section III: Theorem 1 (lines 242–262), optimal MFS strategy Equations (6)–(7), and optimal
  performance $J^{\gamma,\ast}_n$ (line 260).
- Appendix A: Isaacs dynamic programming verification and worst-case disturbances
  Equations (14)–(15) (lines 374–649).
-/

public section

open scoped Matrix MatrixOrder BigOperators

namespace Papers.arxiv_2012_02838

open Matrix ProbabilityTheory MeasureTheory

/-! ### Theorem 1 and Completion of Squares -/

section Theorem1

variable {Ω : Type*} [MeasurableSpace Ω] {ℓx ℓu n T : ℕ} [NeZero n]
  (sys : LeaderFollowerParams ℓx ℓu T)
  (hSymm : IsSymmetricParams sys) (hConv : AssumpConvexity sys)
  {γ : ℝ} (hγ : 0 < γ)
  (hConcDev : ∀ t : Fin T,
    ((γ ^ 2) • (1 : Matrix (Fin ℓx) (Fin ℓx) ℝ) - sys.devRiccati γ t.succ).PosDef)
  (hConcAug : ∀ t : Fin T,
    ((γ ^ 2) • (1 : Matrix (Fin ℓx ⊕ Fin ℓx) (Fin ℓx ⊕ Fin ℓx) ℝ) -
      sys.augRiccati γ t.succ).PosDef)
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {x₀Init : Ω → Fin ℓx → ℝ} {xInit : Ω → Fin n → Fin ℓx → ℝ}
  {w₀ : Fin T → Ω → Fin ℓx → ℝ} {w : Fin T → Ω → Fin n → Fin ℓx → ℝ}
  {x₀ : Fin (T + 1) → Ω → Fin ℓx → ℝ} {x : Fin (T + 1) → Ω → Fin n → Fin ℓx → ℝ}
  {u₀ : Fin T → Ω → Fin ℓu → ℝ} {u : Fin T → Ω → Fin n → Fin ℓu → ℝ}
  {d₀ : Fin T → Ω → Fin ℓx → ℝ} {d : Fin T → Ω → Fin n → Fin ℓx → ℝ}

private noncomputable def ctrlDevStage (sys : LeaderFollowerParams ℓx ℓu T) (γ : ℝ)
    (x : Fin (T + 1) → Ω → Fin n → Fin ℓx → ℝ) (u : Fin T → Ω → Fin n → Fin ℓu → ℝ)
    (d : Fin T → Ω → Fin n → Fin ℓx → ℝ) (t : Fin T) (i : Fin n) (ω : Ω) : ℝ :=
  let Sdev := lqrControlHessian (sys.B t) (sys.R t) (sys.devRiccati γ t.succ);
  let uBrDev := -(Sdev⁻¹ * (sys.B t)ᵀ * sys.devRiccati γ t.succ) *ᵥ
    (sys.A t *ᵥ deviation (x t.castSucc ω) i + deviation (d t ω) i);
  (deviation (u t ω) i - uBrDev) ⬝ᵥ (Sdev *ᵥ (deviation (u t ω) i - uBrDev))

private noncomputable def ctrlAugStage (sys : LeaderFollowerParams ℓx ℓu T) (γ : ℝ)
    (x₀ : Fin (T + 1) → Ω → Fin ℓx → ℝ) (x : Fin (T + 1) → Ω → Fin n → Fin ℓx → ℝ)
    (u₀ : Fin T → Ω → Fin ℓu → ℝ) (u : Fin T → Ω → Fin n → Fin ℓu → ℝ)
    (d₀ : Fin T → Ω → Fin ℓx → ℝ) (d : Fin T → Ω → Fin n → Fin ℓx → ℝ)
    (t : Fin T) (ω : Ω) : ℝ :=
  let Saug := lqrControlHessian (sys.augB t) (sys.augR t) (sys.augRiccati γ t.succ);
  let uBrAug := -(Saug⁻¹ * (sys.augB t)ᵀ * sys.augRiccati γ t.succ) *ᵥ
    (sys.augA t *ᵥ Sum.elim (x₀ t.castSucc ω) (meanField (x t.castSucc ω)) +
      Sum.elim (d₀ t ω) (meanField (d t ω)));
  (Sum.elim (u₀ t ω) (meanField (u t ω)) - uBrAug) ⬝ᵥ
    (Saug *ᵥ (Sum.elim (u₀ t ω) (meanField (u t ω)) - uBrAug))

private noncomputable def distDevStage (sys : LeaderFollowerParams ℓx ℓu T) (γ : ℝ)
    (x : Fin (T + 1) → Ω → Fin n → Fin ℓx → ℝ) (d : Fin T → Ω → Fin n → Fin ℓx → ℝ)
    (t : Fin T) (i : Fin n) (ω : Ω) : ℝ :=
  let Gdev := (γ ^ 2) • (1 : Matrix (Fin ℓx) (Fin ℓx) ℝ) -
    riccatiClosedLoopMat (sys.B t) (sys.R t) (sys.devRiccati γ t.succ);
  (deviation (d t ω) i - sys.devDistGain γ t *ᵥ deviation (x t.castSucc ω) i) ⬝ᵥ
    (Gdev *ᵥ (deviation (d t ω) i - sys.devDistGain γ t *ᵥ deviation (x t.castSucc ω) i))

private noncomputable def distAugStage (sys : LeaderFollowerParams ℓx ℓu T) (γ : ℝ)
    (x₀ : Fin (T + 1) → Ω → Fin ℓx → ℝ) (x : Fin (T + 1) → Ω → Fin n → Fin ℓx → ℝ)
    (d₀ : Fin T → Ω → Fin ℓx → ℝ) (d : Fin T → Ω → Fin n → Fin ℓx → ℝ)
    (t : Fin T) (ω : Ω) : ℝ :=
  let Gaug := (γ ^ 2) • (1 : Matrix (Fin ℓx ⊕ Fin ℓx) (Fin ℓx ⊕ Fin ℓx) ℝ) -
    riccatiClosedLoopMat (sys.augB t) (sys.augR t) (sys.augRiccati γ t.succ);
  (Sum.elim (d₀ t ω) (meanField (d t ω)) -
      sys.augDistGain γ t *ᵥ Sum.elim (x₀ t.castSucc ω) (meanField (x t.castSucc ω))) ⬝ᵥ
    (Gaug *ᵥ (Sum.elim (d₀ t ω) (meanField (d t ω)) -
      sys.augDistGain γ t *ᵥ Sum.elim (x₀ t.castSucc ω) (meanField (x t.castSucc ω))))

private noncomputable def ctrlDevTerm (sys : LeaderFollowerParams ℓx ℓu T) (γ : ℝ)
    (x₀ : Fin (T + 1) → Ω → Fin ℓx → ℝ) (x : Fin (T + 1) → Ω → Fin n → Fin ℓx → ℝ)
    (u₀ : Fin T → Ω → Fin ℓu → ℝ) (u : Fin T → Ω → Fin n → Fin ℓu → ℝ)
    (d₀ : Fin T → Ω → Fin ℓx → ℝ) (d : Fin T → Ω → Fin n → Fin ℓx → ℝ)
    (t : Fin T) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ctrlDevStage sys γ x u d t i ω + ctrlAugStage sys γ x₀ x u₀ u d₀ d t ω

private noncomputable def distDevTerm (sys : LeaderFollowerParams ℓx ℓu T) (γ : ℝ)
    (x₀ : Fin (T + 1) → Ω → Fin ℓx → ℝ) (x : Fin (T + 1) → Ω → Fin n → Fin ℓx → ℝ)
    (d₀ : Fin T → Ω → Fin ℓx → ℝ) (d : Fin T → Ω → Fin n → Fin ℓx → ℝ)
    (t : Fin T) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, distDevStage sys γ x d t i ω + distAugStage sys γ x₀ x d₀ d t ω

private noncomputable def distSharpDev (sys : LeaderFollowerParams ℓx ℓu T) (γ : ℝ)
    (x : Fin (T + 1) → Ω → Fin n → Fin ℓx → ℝ) (d : Fin T → Ω → Fin n → Fin ℓx → ℝ)
    (t : Fin T) (i : Fin n) (ω : Ω) : ℝ :=
  (deviation (d t ω) i - sys.devDistGain γ t *ᵥ deviation (x t.castSucc ω) i) ⬝ᵥ
    (((γ ^ 2) • (1 : Matrix (Fin ℓx) (Fin ℓx) ℝ) - sys.devRiccati γ t.succ) *ᵥ
      (deviation (d t ω) i - sys.devDistGain γ t *ᵥ deviation (x t.castSucc ω) i))

private noncomputable def distSharpAug (sys : LeaderFollowerParams ℓx ℓu T) (γ : ℝ)
    (x₀ : Fin (T + 1) → Ω → Fin ℓx → ℝ) (x : Fin (T + 1) → Ω → Fin n → Fin ℓx → ℝ)
    (d₀ : Fin T → Ω → Fin ℓx → ℝ) (d : Fin T → Ω → Fin n → Fin ℓx → ℝ)
    (t : Fin T) (ω : Ω) : ℝ :=
  (Sum.elim (d₀ t ω) (meanField (d t ω)) -
      sys.augDistGain γ t *ᵥ Sum.elim (x₀ t.castSucc ω) (meanField (x t.castSucc ω))) ⬝ᵥ
    (((γ ^ 2) • (1 : Matrix (Fin ℓx ⊕ Fin ℓx) (Fin ℓx ⊕ Fin ℓx) ℝ) -
        sys.augRiccati γ t.succ) *ᵥ
      (Sum.elim (d₀ t ω) (meanField (d t ω)) -
        sys.augDistGain γ t *ᵥ Sum.elim (x₀ t.castSucc ω) (meanField (x t.castSucc ω))))

private noncomputable def distSharpTerm (sys : LeaderFollowerParams ℓx ℓu T) (γ : ℝ)
    (x₀ : Fin (T + 1) → Ω → Fin ℓx → ℝ) (x : Fin (T + 1) → Ω → Fin n → Fin ℓx → ℝ)
    (d₀ : Fin T → Ω → Fin ℓx → ℝ) (d : Fin T → Ω → Fin n → Fin ℓx → ℝ)
    (t : Fin T) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, distSharpDev sys γ x d t i ω + distSharpAug sys γ x₀ x d₀ d t ω

private noncomputable def ctrlOptTerm (sys : LeaderFollowerParams ℓx ℓu T) (γ : ℝ)
    (x₀ : Fin (T + 1) → Ω → Fin ℓx → ℝ) (x : Fin (T + 1) → Ω → Fin n → Fin ℓx → ℝ)
    (u₀ : Fin T → Ω → Fin ℓu → ℝ) (u : Fin T → Ω → Fin n → Fin ℓu → ℝ)
    (t : Fin T) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n,
      ((deviation (u t ω) i - sys.devGain γ t *ᵥ deviation (x t.castSucc ω) i) ⬝ᵥ
        (lqrControlHessian (sys.B t) (sys.R t) (sys.devRiccati γ t.succ) *ᵥ
          (deviation (u t ω) i - sys.devGain γ t *ᵥ deviation (x t.castSucc ω) i))) +
    ((Sum.elim (u₀ t ω) (meanField (u t ω)) -
        sys.augGain γ t *ᵥ Sum.elim (x₀ t.castSucc ω) (meanField (x t.castSucc ω))) ⬝ᵥ
      (lqrControlHessian (sys.augB t) (sys.augR t) (sys.augRiccati γ t.succ) *ᵥ
        (Sum.elim (u₀ t ω) (meanField (u t ω)) -
          sys.augGain γ t *ᵥ Sum.elim (x₀ t.castSucc ω) (meanField (x t.castSucc ω)))))

omit [NeZero n] [IsProbabilityMeasure μ] in
private lemma memLp_run_projections
    (hRun : AdmissibleStochasticRun sys μ x₀Init xInit w₀ w x₀ x u₀ u d₀ d) :
    (∀ k i r, MemLp (fun ω ↦ deviation (x k ω) i r) 2 μ) ∧
    (∀ t i r, MemLp (fun ω ↦ deviation (u t ω) i r) 2 μ) ∧
    (∀ t i r, MemLp (fun ω ↦ deviation (d t ω) i r) 2 μ) ∧
    (∀ k c, MemLp (fun ω ↦ Sum.elim (x₀ k ω) (meanField (x k ω)) c) 2 μ) ∧
    (∀ t c, MemLp (fun ω ↦ Sum.elim (u₀ t ω) (meanField (u t ω)) c) 2 μ) ∧
    (∀ t c, MemLp (fun ω ↦ Sum.elim (d₀ t ω) (meanField (d t ω)) c) 2 μ) := by
  rcases memLp_coupledTrajectory hRun with ⟨hLpX0, hLpX⟩
  exact ⟨fun k ↦ memLp_deviation_coord (hLpX k),
    fun t ↦ memLp_deviation_coord (hRun.2.2.2.2.2.2.1 t),
    fun t ↦ memLp_deviation_coord (hRun.2.2.2.2.2.2.2.2.1 t),
    fun k ↦ memLp_elim_coord (hLpX0 k) (memLp_meanField_coord (hLpX k)),
    fun t ↦ memLp_elim_coord (hRun.2.2.2.2.2.1 t) (memLp_meanField_coord (hRun.2.2.2.2.2.2.1 t)),
    fun t ↦ memLp_elim_coord (hRun.2.2.2.2.2.2.2.1 t)
      (memLp_meanField_coord (hRun.2.2.2.2.2.2.2.2.1 t))⟩

omit [NeZero n] [IsProbabilityMeasure μ] in
private lemma integrable_stage_quad_terms
    (hRun : AdmissibleStochasticRun sys μ x₀Init xInit w₀ w x₀ x u₀ u d₀ d) :
    (∀ t i, Integrable (ctrlDevStage sys γ x u d t i) μ) ∧
    (∀ t i, Integrable (distDevStage sys γ x d t i) μ) ∧
    (∀ t, Integrable (ctrlAugStage sys γ x₀ x u₀ u d₀ d t) μ) ∧
    (∀ t, Integrable (distAugStage sys γ x₀ x d₀ d t) μ) := by
  rcases memLp_run_projections sys hRun with ⟨hLpDevX, hLpDevU, hLpDevD, hLpAugX, hLpAugU, hLpAugD⟩
  exact ⟨fun t i ↦ integrable_quadForm _ fun r ↦ (hLpDevU t i r).sub
      (memLp_mulVec_coord _ (fun c ↦
        (memLp_mulVec_coord (sys.A t) (hLpDevX t.castSucc i) c).add (hLpDevD t i c)) r),
    fun t i ↦ integrable_quadForm _ fun r ↦ (hLpDevD t i r).sub
      (memLp_mulVec_coord (sys.devDistGain γ t) (hLpDevX t.castSucc i) r),
    fun t ↦ integrable_quadForm _ fun r ↦ (hLpAugU t r).sub
      (memLp_mulVec_coord _ (fun c ↦
        (memLp_mulVec_coord (sys.augA t) (hLpAugX t.castSucc) c).add (hLpAugD t c)) r),
    fun t ↦ integrable_quadForm _ fun r ↦ (hLpAugD t r).sub
      (memLp_mulVec_coord (sys.augDistGain γ t) (hLpAugX t.castSucc) r)⟩

include hSymm hConv hγ hConcDev hConcAug

/-- **Finite-horizon expected cost completion of squares (Appendix A)**: under symmetry,
Assumption 1 (`AssumpConvexity`), $\gamma > 0$, and stage disturbance concavity
$\gamma^2 I - \breve{M}_{t+1} \succ 0$ and $\gamma^2 I - \bar{M}_{t+1} \succ 0$, the expected
pathwise cost of any admissible stochastic run `(x₀, x, u₀, u, d₀, d)` equals the saddle-point
value `sys.optimalValue γ n ...` plus the nonnegative expected control-deviation quadratic
penalty minus the nonnegative expected disturbance-deviation quadratic penalty. -/
theorem expected_pathwiseCost_completion_of_squares
    (hRun : AdmissibleStochasticRun sys μ x₀Init xInit w₀ w x₀ x u₀ u d₀ d) :
    ∫ ω, pathwiseCost sys γ (fun t ↦ x₀ t ω) (fun t ↦ x t ω)
        (fun t ↦ u₀ t ω) (fun t ↦ u t ω) (fun t ↦ d₀ t ω) (fun t ↦ d t ω) ∂μ =
      sys.optimalValue γ n
          (fun i ↦ vecCov μ (fun ω ↦ deviation (x 0 ω) i))
          (fun i ↦ vecMean μ (fun ω ↦ deviation (x 0 ω) i))
          (vecCov μ (fun ω ↦ Sum.elim (x₀ 0 ω) (meanField (x 0 ω))))
          (vecMean μ (fun ω ↦ Sum.elim (x₀ 0 ω) (meanField (x 0 ω))))
          (fun t i ↦ vecCov μ (fun ω ↦ deviation (w t ω) i))
          (fun t ↦ vecCov μ (fun ω ↦ Sum.elim (w₀ t ω) (meanField (w t ω)))) +
        (∫ ω, ∑ t : Fin T,
          let Sdev := lqrControlHessian (sys.B t) (sys.R t) (sys.devRiccati γ t.succ);
          let Saug := lqrControlHessian (sys.augB t) (sys.augR t) (sys.augRiccati γ t.succ);
          (n : ℝ)⁻¹ * ∑ i : Fin n,
              (let uBrDev := -(Sdev⁻¹ * (sys.B t)ᵀ * sys.devRiccati γ t.succ) *ᵥ
                  (sys.A t *ᵥ deviation (x t.castSucc ω) i + deviation (d t ω) i);
                (deviation (u t ω) i - uBrDev) ⬝ᵥ (Sdev *ᵥ (deviation (u t ω) i - uBrDev))) +
            (let uBrAug := -(Saug⁻¹ * (sys.augB t)ᵀ * sys.augRiccati γ t.succ) *ᵥ
                (sys.augA t *ᵥ Sum.elim (x₀ t.castSucc ω) (meanField (x t.castSucc ω)) +
                  Sum.elim (d₀ t ω) (meanField (d t ω)));
              (Sum.elim (u₀ t ω) (meanField (u t ω)) - uBrAug) ⬝ᵥ
                (Saug *ᵥ (Sum.elim (u₀ t ω) (meanField (u t ω)) - uBrAug))) ∂μ) -
        (∫ ω, ∑ t : Fin T,
          let Gdev := (γ ^ 2) • (1 : Matrix (Fin ℓx) (Fin ℓx) ℝ) -
            riccatiClosedLoopMat (sys.B t) (sys.R t) (sys.devRiccati γ t.succ);
          let Gaug := (γ ^ 2) • (1 : Matrix (Fin ℓx ⊕ Fin ℓx) (Fin ℓx ⊕ Fin ℓx) ℝ) -
            riccatiClosedLoopMat (sys.augB t) (sys.augR t) (sys.augRiccati γ t.succ);
          (n : ℝ)⁻¹ * ∑ i : Fin n,
              ((deviation (d t ω) i - sys.devDistGain γ t *ᵥ deviation (x t.castSucc ω) i) ⬝ᵥ
                (Gdev *ᵥ
                  (deviation (d t ω) i - sys.devDistGain γ t *ᵥ deviation (x t.castSucc ω) i))) +
            ((Sum.elim (d₀ t ω) (meanField (d t ω)) -
                sys.augDistGain γ t *ᵥ
                  Sum.elim (x₀ t.castSucc ω) (meanField (x t.castSucc ω))) ⬝ᵥ
              (Gaug *ᵥ
                (Sum.elim (d₀ t ω) (meanField (d t ω)) -
                  sys.augDistGain γ t *ᵥ
                    Sum.elim (x₀ t.castSucc ω) (meanField (x t.castSucc ω))))) ∂μ) := by
  have hγ0 : γ ≠ 0 := ne_of_gt hγ
  have hPsdDev := sys.posSemidef_devRiccati hγ0 hConv hConcDev
  have hPsdAug := sys.posSemidef_augRiccati hγ0 hConv hConcAug
  obtain ⟨hCD, hDD, hCA, hDA⟩ := integrable_stage_quad_terms sys hRun
  have hMain := expected_pathwiseCost_of_stage_ident hSymm γ hRun
    (fun t i ω ↦ ctrlDevStage sys γ x u d t i ω - distDevStage sys γ x d t i ω)
    (fun t ω ↦ ctrlAugStage sys γ x₀ x u₀ u d₀ d t ω - distAugStage sys γ x₀ x d₀ d t ω)
    (fun t i ↦ (hCD t i).sub (hDD t i))
    (fun t ↦ (hCA t).sub (hDA t))
    (fun t i ω ↦ by
      dsimp only [ctrlDevStage, distDevStage]
      have hsq := game_stage_completion_of_squares (sys.A t) (sys.B t) (sys.Q t)
        (hConv t).2.2.1 (hPsdDev t.succ) hγ0 (hConcDev t)
        (deviation (x t.castSucc ω) i) (deviation (u t ω) i) (deviation (d t ω) i)
      dsimp only at hsq
      rw [stageDevQuad_apply, sys.devRiccati_castSucc, sys.devRiccatiStep_def, hsq,
        devDistGain_eq, sys.devDelta_def, gameDeltaMat_def]; ring)
    (fun t ω ↦ by
      dsimp only [ctrlAugStage, distAugStage]
      have hsq := game_stage_completion_of_squares (sys.augA t) (sys.augB t) (sys.augQ t)
        (hConv t).2.2.2 (hPsdAug t.succ) hγ0 (hConcAug t)
        (Sum.elim (x₀ t.castSucc ω) (meanField (x t.castSucc ω)))
        (Sum.elim (u₀ t ω) (meanField (u t ω)))
        (Sum.elim (d₀ t ω) (meanField (d t ω)))
      dsimp only at hsq
      rw [stageAugQuad_apply, sys.augRiccati_castSucc, sys.augRiccatiStep_def, hsq,
        augDistGain_eq, sys.augDelta_def, gameDeltaMat_def]; ring)
  rw [← runOptimalValue_apply]
  change _ = runOptimalValue sys γ μ x₀ x w₀ w +
    (∫ ω, ∑ t : Fin T, ctrlDevTerm sys γ x₀ x u₀ u d₀ d t ω ∂μ) -
    (∫ ω, ∑ t : Fin T, distDevTerm sys γ x₀ x d₀ d t ω ∂μ)
  rw [hMain]
  have hpt : (fun ω ↦ ∑ t : Fin T,
      ((n : ℝ)⁻¹ * ∑ i : Fin n, (ctrlDevStage sys γ x u d t i ω - distDevStage sys γ x d t i ω) +
        (ctrlAugStage sys γ x₀ x u₀ u d₀ d t ω - distAugStage sys γ x₀ x d₀ d t ω))) =
      fun ω ↦ (∑ t : Fin T, ctrlDevTerm sys γ x₀ x u₀ u d₀ d t ω) -
        (∑ t : Fin T, distDevTerm sys γ x₀ x d₀ d t ω) := by
    ext ω; simp only [ctrlDevTerm, distDevTerm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum]; ring
  have hintC : Integrable (fun ω ↦ ∑ t : Fin T, ctrlDevTerm sys γ x₀ x u₀ u d₀ d t ω) μ :=
    integrable_finsetSum Finset.univ fun t _ ↦
      ((integrable_finsetSum Finset.univ fun i _ ↦ hCD t i).const_mul (n : ℝ)⁻¹).add (hCA t)
  have hintD : Integrable (fun ω ↦ ∑ t : Fin T, distDevTerm sys γ x₀ x d₀ d t ω) μ :=
    integrable_finsetSum Finset.univ fun t _ ↦
      ((integrable_finsetSum Finset.univ fun i _ ↦ hDD t i).const_mul (n : ℝ)⁻¹).add (hDA t)
  rw [hpt, integral_sub hintC hintD]
  ring

private lemma expected_pathwiseCost_at_optimalMFSStrategy
    (hRun : AdmissibleStochasticRun sys μ x₀Init xInit w₀ w x₀ x u₀ u d₀ d)
    (huOpt : FollowsMFSStrategy (sys.optimalMFSStrategy γ n) x₀ x u₀ u) :
    ∫ ω, pathwiseCost sys γ (fun t ↦ x₀ t ω) (fun t ↦ x t ω)
        (fun t ↦ u₀ t ω) (fun t ↦ u t ω) (fun t ↦ d₀ t ω) (fun t ↦ d t ω) ∂μ =
      runOptimalValue sys γ μ x₀ x w₀ w -
        ∫ ω, ∑ t : Fin T, distSharpTerm sys γ x₀ x d₀ d t ω ∂μ := by
  have hγ0 : γ ≠ 0 := ne_of_gt hγ
  have hPsdDev := sys.posSemidef_devRiccati hγ0 hConv hConcDev
  have hPsdAug := sys.posSemidef_augRiccati hγ0 hConv hConcAug
  rcases memLp_run_projections sys hRun with ⟨hLpDevX, _, hLpDevD, hLpAugX, _, hLpAugD⟩
  have hDistDevInt : ∀ t i, Integrable (distSharpDev sys γ x d t i) μ := fun t i ↦
    integrable_quadForm _ fun r ↦ (hLpDevD t i r).sub
      (memLp_mulVec_coord (sys.devDistGain γ t) (hLpDevX t.castSucc i) r)
  have hDistAugInt : ∀ t, Integrable (distSharpAug sys γ x₀ x d₀ d t) μ := fun t ↦
    integrable_quadForm _ fun r ↦ (hLpAugD t r).sub
      (memLp_mulVec_coord (sys.augDistGain γ t) (hLpAugX t.castSucc) r)
  have hMain := expected_pathwiseCost_of_stage_ident hSymm γ hRun
    (fun t i ω ↦ -distSharpDev sys γ x d t i ω) (fun t ω ↦ -distSharpAug sys γ x₀ x d₀ d t ω)
    (fun t i ↦ (hDistDevInt t i).neg) (fun t ↦ (hDistAugInt t).neg)
    (fun t i ω ↦ by
      dsimp only
      have huEq := ((followsOptimalMFSStrategy_iff_aug_dev sys γ t
        (x₀ t.castSucc ω) (x t.castSucc ω) (u₀ t ω) (u t ω)).mp (huOpt t ω)).2 i
      have hsq := game_stage_completion_of_squares_at_optimal_control
        (sys.A t) (sys.B t) (sys.Q t) (hConv t).2.2.1 (hPsdDev t.succ) hγ0 (hConcDev t)
        (deviation (x t.castSucc ω) i) (deviation (d t ω) i)
      dsimp only at hsq
      rw [gameDeltaMat_def] at hsq
      rw [stageDevQuad_apply, huEq, sys.devGain_def, sys.devRiccati_castSucc,
        sys.devRiccatiStep_def, sys.devDelta_def, distSharpDev, devDistGain_eq, sys.devDelta_def,
        ← sub_eq_add_neg]
      exact hsq)
    (fun t ω ↦ by
      dsimp only
      have huEq := ((followsOptimalMFSStrategy_iff_aug_dev sys γ t
        (x₀ t.castSucc ω) (x t.castSucc ω) (u₀ t ω) (u t ω)).mp (huOpt t ω)).1
      have hsq := game_stage_completion_of_squares_at_optimal_control
        (sys.augA t) (sys.augB t) (sys.augQ t) (hConv t).2.2.2 (hPsdAug t.succ) hγ0 (hConcAug t)
        (Sum.elim (x₀ t.castSucc ω) (meanField (x t.castSucc ω)))
        (Sum.elim (d₀ t ω) (meanField (d t ω)))
      dsimp only at hsq
      rw [gameDeltaMat_def] at hsq
      rw [stageAugQuad_apply, huEq, sys.augGain_def, sys.augRiccati_castSucc,
        sys.augRiccatiStep_def, sys.augDelta_def, distSharpAug, augDistGain_eq, sys.augDelta_def,
        ← sub_eq_add_neg]
      exact hsq)
  rw [hMain]
  have hpt : (fun ω ↦ ∑ t : Fin T,
      ((n : ℝ)⁻¹ * ∑ i : Fin n, -distSharpDev sys γ x d t i ω +
        -distSharpAug sys γ x₀ x d₀ d t ω)) =
      fun ω ↦ -(∑ t : Fin T, distSharpTerm sys γ x₀ x d₀ d t ω) := by
    ext ω
    simp only [distSharpTerm, Finset.sum_neg_distrib]
    rw [← Finset.sum_neg_distrib]
    congr 1; ext t; ring
  rw [hpt, integral_neg, sub_eq_add_neg]

/-- **Theorem 1(3) (line 260)**: when the leader and followers apply the
optimal MFS strategy `sys.optimalMFSStrategy γ n` and the disturbances follow the worst-case
policy `sys.worstCaseDisturbance γ n`, the expected finite-horizon cost equals
`sys.optimalValue γ n ...`. -/
theorem theorem1_optimalValue
    (hRun : AdmissibleStochasticRun sys μ x₀Init xInit w₀ w x₀ x u₀ u d₀ d)
    (huOpt : FollowsMFSStrategy (sys.optimalMFSStrategy γ n) x₀ x u₀ u)
    (hdOpt : FollowsDisturbancePolicy (sys.worstCaseDisturbance γ n) x₀ x d₀ d) :
    ∫ ω, pathwiseCost sys γ (fun t ↦ x₀ t ω) (fun t ↦ x t ω)
        (fun t ↦ u₀ t ω) (fun t ↦ u t ω) (fun t ↦ d₀ t ω) (fun t ↦ d t ω) ∂μ =
      sys.optimalValue γ n
        (fun i ↦ vecCov μ (fun ω ↦ deviation (x 0 ω) i))
        (fun i ↦ vecMean μ (fun ω ↦ deviation (x 0 ω) i))
        (vecCov μ (fun ω ↦ Sum.elim (x₀ 0 ω) (meanField (x 0 ω))))
        (vecMean μ (fun ω ↦ Sum.elim (x₀ 0 ω) (meanField (x 0 ω))))
        (fun t i ↦ vecCov μ (fun ω ↦ deviation (w t ω) i))
        (fun t ↦ vecCov μ (fun ω ↦ Sum.elim (w₀ t ω) (meanField (w t ω)))) := by
  have hid := expected_pathwiseCost_at_optimalMFSStrategy sys hSymm hConv hγ hConcDev hConcAug
    hRun huOpt
  rw [hid]
  have hZero : ∀ ω, ∑ t : Fin T, distSharpTerm sys γ x₀ x d₀ d t ω = 0 := fun ω ↦
    Finset.sum_eq_zero fun t _ ↦ by
      rcases (followsWorstCaseDisturbance_iff_aug_dev sys γ t
        (x₀ t.castSucc ω) (x t.castSucc ω) (d₀ t ω) (d t ω)).mp (hdOpt t ω) with ⟨hAug, hDev⟩
      simp [distSharpTerm, distSharpDev, distSharpAug, hAug, hDev]
  simp [hZero, runOptimalValue_apply]

/-- **Worst-case disturbance optimality and almost-sure uniqueness (Theorem 1(1)–(2))**: when the
controls `(u₀, u)` follow `sys.optimalMFSStrategy γ n`, every admissible disturbance `(d₀, d)`
achieves expected cost at most `sys.optimalValue γ n ...`, with equality if and only if
`(d₀, d)` agrees almost surely with `sys.worstCaseDisturbance γ n` along the trajectory. -/
theorem theorem1_disturbance_optimality
    (hRun : AdmissibleStochasticRun sys μ x₀Init xInit w₀ w x₀ x u₀ u d₀ d)
    (huOpt : FollowsMFSStrategy (sys.optimalMFSStrategy γ n) x₀ x u₀ u) :
    (∫ ω, pathwiseCost sys γ (fun t ↦ x₀ t ω) (fun t ↦ x t ω)
        (fun t ↦ u₀ t ω) (fun t ↦ u t ω) (fun t ↦ d₀ t ω) (fun t ↦ d t ω) ∂μ ≤
      sys.optimalValue γ n
        (fun i ↦ vecCov μ (fun ω ↦ deviation (x 0 ω) i))
        (fun i ↦ vecMean μ (fun ω ↦ deviation (x 0 ω) i))
        (vecCov μ (fun ω ↦ Sum.elim (x₀ 0 ω) (meanField (x 0 ω))))
        (vecMean μ (fun ω ↦ Sum.elim (x₀ 0 ω) (meanField (x 0 ω))))
        (fun t i ↦ vecCov μ (fun ω ↦ deviation (w t ω) i))
        (fun t ↦ vecCov μ (fun ω ↦ Sum.elim (w₀ t ω) (meanField (w t ω))))) ∧
    ((∫ ω, pathwiseCost sys γ (fun t ↦ x₀ t ω) (fun t ↦ x t ω)
        (fun t ↦ u₀ t ω) (fun t ↦ u t ω) (fun t ↦ d₀ t ω) (fun t ↦ d t ω) ∂μ =
      sys.optimalValue γ n
        (fun i ↦ vecCov μ (fun ω ↦ deviation (x 0 ω) i))
        (fun i ↦ vecMean μ (fun ω ↦ deviation (x 0 ω) i))
        (vecCov μ (fun ω ↦ Sum.elim (x₀ 0 ω) (meanField (x 0 ω))))
        (vecMean μ (fun ω ↦ Sum.elim (x₀ 0 ω) (meanField (x 0 ω))))
        (fun t i ↦ vecCov μ (fun ω ↦ deviation (w t ω) i))
        (fun t ↦ vecCov μ (fun ω ↦ Sum.elim (w₀ t ω) (meanField (w t ω))))) ↔
      ∀ᵐ ω ∂μ, ∀ t : Fin T,
        d₀ t ω = (sys.worstCaseDisturbance γ n).leader t (x₀ t.castSucc ω) (x t.castSucc ω) ∧
        ∀ i : Fin n,
          d t ω i =
            (sys.worstCaseDisturbance γ n).follower t i (x₀ t.castSucc ω) (x t.castSucc ω)) := by
  have hid := expected_pathwiseCost_at_optimalMFSStrategy sys hSymm hConv hγ hConcDev hConcAug
    hRun huOpt
  rcases memLp_run_projections sys hRun with ⟨hLpDevX, _, hLpDevD, hLpAugX, _, hLpAugD⟩
  obtain ⟨hIntNonneg, hZeroIff⟩ := integral_sum_dev_aug_quad_nonneg_and_eq_zero_iff
    hConcDev hConcAug
    (fun t i r ↦ (hLpDevD t i r).sub
      (memLp_mulVec_coord (sys.devDistGain γ t) (hLpDevX t.castSucc i) r))
    (fun t r ↦ (hLpAugD t r).sub
      (memLp_mulVec_coord (sys.augDistGain γ t) (hLpAugX t.castSucc) r))
  have hIntNonneg' : 0 ≤ ∫ ω, ∑ t : Fin T, distSharpTerm sys γ x₀ x d₀ d t ω ∂μ := hIntNonneg
  rw [← runOptimalValue_apply]
  refine ⟨by rw [hid]; linarith [hIntNonneg'], ?_⟩
  have hEq : (∫ ω, pathwiseCost sys γ (fun t ↦ x₀ t ω) (fun t ↦ x t ω)
      (fun t ↦ u₀ t ω) (fun t ↦ u t ω) (fun t ↦ d₀ t ω) (fun t ↦ d t ω) ∂μ =
      runOptimalValue sys γ μ x₀ x w₀ w) ↔
      (∫ ω, ∑ t : Fin T, distSharpTerm sys γ x₀ x d₀ d t ω ∂μ) = 0 :=
    ⟨fun h ↦ by linarith [hid, h], fun h ↦ by linarith [hid, h]⟩
  have hZeroIff' :
      (∫ ω, ∑ t : Fin T, distSharpTerm sys γ x₀ x d₀ d t ω ∂μ) = 0 ↔
        ∀ᵐ ω ∂μ, ∀ t : Fin T,
          (∀ i : Fin n,
            deviation (d t ω) i - sys.devDistGain γ t *ᵥ deviation (x t.castSucc ω) i = 0) ∧
          Sum.elim (d₀ t ω) (meanField (d t ω)) -
            sys.augDistGain γ t *ᵥ Sum.elim (x₀ t.castSucc ω) (meanField (x t.castSucc ω)) = 0 :=
    hZeroIff
  rw [hEq, hZeroIff']
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun ω ↦ forall_congr' fun t ↦ ?_)
  rw [followsWorstCaseDisturbance_iff_aug_dev]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨sub_eq_zero.mp h2, fun i ↦ sub_eq_zero.mp (h1 i)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ sub_eq_zero.mpr (h2 i), sub_eq_zero.mpr h1⟩⟩

/-- **Optimal MFS strategy optimality and almost-sure uniqueness (Theorem 1(1)–(2))**: when the
disturbances `(d₀, d)` follow `sys.worstCaseDisturbance γ n`, every admissible MFS control `(u₀, u)`
incurs expected cost at least `sys.optimalValue γ n ...`, with equality if and only if
`(u₀, u)` agrees almost surely with `sys.optimalMFSStrategy γ n` along the trajectory. -/
theorem theorem1_strategy_optimality_and_uniqueness
    (hRun : AdmissibleStochasticRun sys μ x₀Init xInit w₀ w x₀ x u₀ u d₀ d)
    (hdOpt : FollowsDisturbancePolicy (sys.worstCaseDisturbance γ n) x₀ x d₀ d) :
    (sys.optimalValue γ n
        (fun i ↦ vecCov μ (fun ω ↦ deviation (x 0 ω) i))
        (fun i ↦ vecMean μ (fun ω ↦ deviation (x 0 ω) i))
        (vecCov μ (fun ω ↦ Sum.elim (x₀ 0 ω) (meanField (x 0 ω))))
        (vecMean μ (fun ω ↦ Sum.elim (x₀ 0 ω) (meanField (x 0 ω))))
        (fun t i ↦ vecCov μ (fun ω ↦ deviation (w t ω) i))
        (fun t ↦ vecCov μ (fun ω ↦ Sum.elim (w₀ t ω) (meanField (w t ω)))) ≤
      ∫ ω, pathwiseCost sys γ (fun t ↦ x₀ t ω) (fun t ↦ x t ω)
        (fun t ↦ u₀ t ω) (fun t ↦ u t ω) (fun t ↦ d₀ t ω) (fun t ↦ d t ω) ∂μ) ∧
    ((∫ ω, pathwiseCost sys γ (fun t ↦ x₀ t ω) (fun t ↦ x t ω)
        (fun t ↦ u₀ t ω) (fun t ↦ u t ω) (fun t ↦ d₀ t ω) (fun t ↦ d t ω) ∂μ =
      sys.optimalValue γ n
        (fun i ↦ vecCov μ (fun ω ↦ deviation (x 0 ω) i))
        (fun i ↦ vecMean μ (fun ω ↦ deviation (x 0 ω) i))
        (vecCov μ (fun ω ↦ Sum.elim (x₀ 0 ω) (meanField (x 0 ω))))
        (vecMean μ (fun ω ↦ Sum.elim (x₀ 0 ω) (meanField (x 0 ω))))
        (fun t i ↦ vecCov μ (fun ω ↦ deviation (w t ω) i))
        (fun t ↦ vecCov μ (fun ω ↦ Sum.elim (w₀ t ω) (meanField (w t ω))))) ↔
      ∀ᵐ ω ∂μ, ∀ t : Fin T,
        u₀ t ω =
          (sys.optimalMFSStrategy γ n).leader t (x₀ t.castSucc ω) (meanField (x t.castSucc ω)) ∧
        ∀ i : Fin n,
          u t ω i =
            (sys.optimalMFSStrategy γ n).follower t i (x t.castSucc ω i)
              (meanField (x t.castSucc ω)) (x₀ t.castSucc ω)) := by
  have hγ0 : γ ≠ 0 := ne_of_gt hγ
  have hPsdDev := sys.posSemidef_devRiccati hγ0 hConv hConcDev
  have hPsdAug := sys.posSemidef_augRiccati hγ0 hConv hConcAug
  have hid := expected_pathwiseCost_completion_of_squares sys hSymm hConv hγ hConcDev hConcAug hRun
  rcases memLp_run_projections sys hRun with ⟨hLpDevX, hLpDevU, _, hLpAugX, hLpAugU, _⟩
  have huBrDevEq : ∀ (t : Fin T) (i : Fin n) (ω : Ω),
      let Sdev := lqrControlHessian (sys.B t) (sys.R t) (sys.devRiccati γ t.succ);
      -(Sdev⁻¹ * (sys.B t)ᵀ * sys.devRiccati γ t.succ) *ᵥ
        (sys.A t *ᵥ deviation (x t.castSucc ω) i + deviation (d t ω) i) =
      sys.devGain γ t *ᵥ deviation (x t.castSucc ω) i := by
    intro t i ω; dsimp only
    have hdEq := ((followsWorstCaseDisturbance_iff_aug_dev sys γ t
      (x₀ t.castSucc ω) (x t.castSucc ω) (d₀ t ω) (d t ω)).mp (hdOpt t ω)).2 i
    have hg := gameControlGain_formula (sys.A t) (sys.B t)
      (hConv t).2.2.1 (hPsdDev t.succ) hγ0 (hConcDev t)
    rw [hdEq, devDistGain_eq, sys.devGain_def, sys.devDelta_def, ← gameDeltaMat_def,
      ← Matrix.add_mulVec, Matrix.neg_mulVec, mulVec_mulVec, ← Matrix.neg_mulVec, hg]
  have huBrAugEq : ∀ (t : Fin T) (ω : Ω),
      let Saug := lqrControlHessian (sys.augB t) (sys.augR t) (sys.augRiccati γ t.succ);
      -(Saug⁻¹ * (sys.augB t)ᵀ * sys.augRiccati γ t.succ) *ᵥ
        (sys.augA t *ᵥ Sum.elim (x₀ t.castSucc ω) (meanField (x t.castSucc ω)) +
          Sum.elim (d₀ t ω) (meanField (d t ω))) =
      sys.augGain γ t *ᵥ Sum.elim (x₀ t.castSucc ω) (meanField (x t.castSucc ω)) := by
    intro t ω; dsimp only
    have hdEq := ((followsWorstCaseDisturbance_iff_aug_dev sys γ t
      (x₀ t.castSucc ω) (x t.castSucc ω) (d₀ t ω) (d t ω)).mp (hdOpt t ω)).1
    have hg := gameControlGain_formula (sys.augA t) (sys.augB t)
      (hConv t).2.2.2 (hPsdAug t.succ) hγ0 (hConcAug t)
    rw [hdEq, augDistGain_eq, sys.augGain_def, sys.augDelta_def, ← gameDeltaMat_def,
      ← Matrix.add_mulVec, Matrix.neg_mulVec, mulVec_mulVec, ← Matrix.neg_mulVec, hg]
  have hDistZero : ∀ ω, ∑ t : Fin T, distDevTerm sys γ x₀ x d₀ d t ω = 0 := fun ω ↦
    Finset.sum_eq_zero fun t _ ↦ by
      rcases (followsWorstCaseDisturbance_iff_aug_dev sys γ t
        (x₀ t.castSucc ω) (x t.castSucc ω) (d₀ t ω) (d t ω)).mp (hdOpt t ω) with ⟨hAug, hDev⟩
      simp [distDevTerm, distDevStage, distAugStage, hAug, hDev]
  have hid' :
      ∫ ω, pathwiseCost sys γ (fun t ↦ x₀ t ω) (fun t ↦ x t ω)
          (fun t ↦ u₀ t ω) (fun t ↦ u t ω) (fun t ↦ d₀ t ω) (fun t ↦ d t ω) ∂μ =
        runOptimalValue sys γ μ x₀ x w₀ w +
          ∫ ω, ∑ t : Fin T, ctrlOptTerm sys γ x₀ x u₀ u t ω ∂μ := by
    change _ = runOptimalValue sys γ μ x₀ x w₀ w +
      (∫ ω, ∑ t : Fin T, ctrlDevTerm sys γ x₀ x u₀ u d₀ d t ω ∂μ) -
      (∫ ω, ∑ t : Fin T, distDevTerm sys γ x₀ x d₀ d t ω ∂μ) at hid
    simp only [hDistZero, integral_zero, sub_zero] at hid
    rw [hid]; congr 2; ext ω
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [ctrlDevTerm, ctrlDevStage, ctrlAugStage, ctrlOptTerm,
      huBrAugEq t ω, huBrDevEq t _ ω]
  obtain ⟨hIntNonneg, hZeroIff⟩ := integral_sum_dev_aug_quad_nonneg_and_eq_zero_iff
    (fun t ↦ posDef_lqrControlHessian (sys.B t) (hConv t).2.2.1 (hPsdDev t.succ))
    (fun t ↦ posDef_lqrControlHessian (sys.augB t) (hConv t).2.2.2 (hPsdAug t.succ))
    (fun t i r ↦ (hLpDevU t i r).sub
      (memLp_mulVec_coord (sys.devGain γ t) (hLpDevX t.castSucc i) r))
    (fun t r ↦ (hLpAugU t r).sub
      (memLp_mulVec_coord (sys.augGain γ t) (hLpAugX t.castSucc) r))
  have hIntNonneg' : 0 ≤ ∫ ω, ∑ t : Fin T, ctrlOptTerm sys γ x₀ x u₀ u t ω ∂μ := hIntNonneg
  rw [← runOptimalValue_apply]
  refine ⟨by rw [hid']; linarith [hIntNonneg'], ?_⟩
  have hEq : (∫ ω, pathwiseCost sys γ (fun t ↦ x₀ t ω) (fun t ↦ x t ω)
      (fun t ↦ u₀ t ω) (fun t ↦ u t ω) (fun t ↦ d₀ t ω) (fun t ↦ d t ω) ∂μ =
      runOptimalValue sys γ μ x₀ x w₀ w) ↔
      (∫ ω, ∑ t : Fin T, ctrlOptTerm sys γ x₀ x u₀ u t ω ∂μ) = 0 :=
    ⟨fun h ↦ by linarith [hid', h], fun h ↦ by linarith [hid', h]⟩
  rw [hEq]
  have hZeroIff' :
      (∫ ω, ∑ t : Fin T, ctrlOptTerm sys γ x₀ x u₀ u t ω ∂μ) = 0 ↔
        ∀ᵐ ω ∂μ, ∀ t : Fin T,
          (∀ i : Fin n,
            deviation (u t ω) i - sys.devGain γ t *ᵥ deviation (x t.castSucc ω) i = 0) ∧
          Sum.elim (u₀ t ω) (meanField (u t ω)) -
            sys.augGain γ t *ᵥ Sum.elim (x₀ t.castSucc ω) (meanField (x t.castSucc ω)) = 0 :=
    hZeroIff
  rw [hZeroIff']
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun ω ↦ forall_congr' fun t ↦ ?_)
  rw [followsOptimalMFSStrategy_iff_aug_dev]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨sub_eq_zero.mp h2, fun i ↦ sub_eq_zero.mp (h1 i)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ sub_eq_zero.mpr (h2 i), sub_eq_zero.mpr h1⟩⟩

/-- **Theorem 1 (lines 242–262)**: complete finite-horizon MinMax saddle-point
equilibrium for `Problem 1`. Under symmetry, Assumption 1 (`AssumpConvexity`), $\gamma > 0$,
and stage disturbance concavity $\gamma^2 I - \breve{M}_{t+1} \succ 0$ and
$\gamma^2 I - \bar{M}_{t+1} \succ 0$:
1. The MFS feedback strategy `sys.optimalMFSStrategy γ n` (Equations (6)–(7)) and worst-case
   disturbance policy `sys.worstCaseDisturbance γ n` (Equations (14)–(15)) form a saddle point:
   for every admissible disturbance deviation `(x₀', x', u₀', u', d₀', d')` driven by
   `sys.optimalMFSStrategy γ n` and every admissible control deviation
   `(x₀'', x'', u₀'', u'', d₀'', d'')` driven by `sys.worstCaseDisturbance γ n` from the same
   initial states `(x₀Init, xInit)` and noises `(w₀, w)`,
   $$J(\mathbf{g}^\ast, \mathbf{d}') \le J(\mathbf{g}^\ast, \mathbf{d}^\ast) = J^{\gamma,\ast}_n
   \le J(\mathbf{g}', \mathbf{d}^\ast).$$
2. Both saddle-point policies are $\mu$-almost surely unique along their respective trajectories. -/
theorem theorem1_saddlePoint
    (hRun : AdmissibleStochasticRun sys μ x₀Init xInit w₀ w x₀ x u₀ u d₀ d)
    (huOpt : FollowsMFSStrategy (sys.optimalMFSStrategy γ n) x₀ x u₀ u)
    (hdOpt : FollowsDisturbancePolicy (sys.worstCaseDisturbance γ n) x₀ x d₀ d) :
    let optVal := sys.optimalValue γ n
      (fun i ↦ vecCov μ (fun ω ↦ deviation (xInit ω) i))
      (fun i ↦ vecMean μ (fun ω ↦ deviation (xInit ω) i))
      (vecCov μ (fun ω ↦ Sum.elim (x₀Init ω) (meanField (xInit ω))))
      (vecMean μ (fun ω ↦ Sum.elim (x₀Init ω) (meanField (xInit ω))))
      (fun t i ↦ vecCov μ (fun ω ↦ deviation (w t ω) i))
      (fun t ↦ vecCov μ (fun ω ↦ Sum.elim (w₀ t ω) (meanField (w t ω))));
    (∫ ω, pathwiseCost sys γ (fun t ↦ x₀ t ω) (fun t ↦ x t ω)
        (fun t ↦ u₀ t ω) (fun t ↦ u t ω) (fun t ↦ d₀ t ω) (fun t ↦ d t ω) ∂μ = optVal) ∧
    (∀ {x₀' : Fin (T + 1) → Ω → Fin ℓx → ℝ} {x' : Fin (T + 1) → Ω → Fin n → Fin ℓx → ℝ}
       {u₀' : Fin T → Ω → Fin ℓu → ℝ} {u' : Fin T → Ω → Fin n → Fin ℓu → ℝ}
       {d₀' : Fin T → Ω → Fin ℓx → ℝ} {d' : Fin T → Ω → Fin n → Fin ℓx → ℝ},
       AdmissibleStochasticRun sys μ x₀Init xInit w₀ w x₀' x' u₀' u' d₀' d' →
       FollowsMFSStrategy (sys.optimalMFSStrategy γ n) x₀' x' u₀' u' →
       (∫ ω, pathwiseCost sys γ (fun t ↦ x₀' t ω) (fun t ↦ x' t ω)
           (fun t ↦ u₀' t ω) (fun t ↦ u' t ω) (fun t ↦ d₀' t ω) (fun t ↦ d' t ω) ∂μ ≤ optVal) ∧
       ((∫ ω, pathwiseCost sys γ (fun t ↦ x₀' t ω) (fun t ↦ x' t ω)
           (fun t ↦ u₀' t ω) (fun t ↦ u' t ω) (fun t ↦ d₀' t ω) (fun t ↦ d' t ω) ∂μ = optVal) ↔
         ∀ᵐ ω ∂μ, ∀ t : Fin T,
           d₀' t ω =
             (sys.worstCaseDisturbance γ n).leader t (x₀' t.castSucc ω) (x' t.castSucc ω) ∧
           ∀ i : Fin n,
             d' t ω i =
               (sys.worstCaseDisturbance γ n).follower t i
                 (x₀' t.castSucc ω) (x' t.castSucc ω))) ∧
    (∀ {x₀'' : Fin (T + 1) → Ω → Fin ℓx → ℝ} {x'' : Fin (T + 1) → Ω → Fin n → Fin ℓx → ℝ}
       {u₀'' : Fin T → Ω → Fin ℓu → ℝ} {u'' : Fin T → Ω → Fin n → Fin ℓu → ℝ}
       {d₀'' : Fin T → Ω → Fin ℓx → ℝ} {d'' : Fin T → Ω → Fin n → Fin ℓx → ℝ},
       AdmissibleStochasticRun sys μ x₀Init xInit w₀ w x₀'' x'' u₀'' u'' d₀'' d'' →
       FollowsDisturbancePolicy (sys.worstCaseDisturbance γ n) x₀'' x'' d₀'' d'' →
       (optVal ≤ ∫ ω, pathwiseCost sys γ (fun t ↦ x₀'' t ω) (fun t ↦ x'' t ω)
           (fun t ↦ u₀'' t ω) (fun t ↦ u'' t ω) (fun t ↦ d₀'' t ω) (fun t ↦ d'' t ω) ∂μ) ∧
       ((∫ ω, pathwiseCost sys γ (fun t ↦ x₀'' t ω) (fun t ↦ x'' t ω)
           (fun t ↦ u₀'' t ω) (fun t ↦ u'' t ω) (fun t ↦ d₀'' t ω) (fun t ↦ d'' t ω) ∂μ = optVal) ↔
         ∀ᵐ ω ∂μ, ∀ t : Fin T,
           u₀'' t ω =
             (sys.optimalMFSStrategy γ n).leader t
               (x₀'' t.castSucc ω) (meanField (x'' t.castSucc ω)) ∧
           ∀ i : Fin n,
             u'' t ω i =
               (sys.optimalMFSStrategy γ n).follower t i (x'' t.castSucc ω i)
                 (meanField (x'' t.castSucc ω)) (x₀'' t.castSucc ω))) := by
  dsimp only
  have hInitEq : ∀ {y₀ : Fin (T + 1) → Ω → Fin ℓx → ℝ} {y : Fin (T + 1) → Ω → Fin n → Fin ℓx → ℝ}
      {v₀ : Fin T → Ω → Fin ℓu → ℝ} {v : Fin T → Ω → Fin n → Fin ℓu → ℝ}
      {e₀ : Fin T → Ω → Fin ℓx → ℝ} {e : Fin T → Ω → Fin n → Fin ℓx → ℝ},
      AdmissibleStochasticRun sys μ x₀Init xInit w₀ w y₀ y v₀ v e₀ e →
      (∀ ω, y₀ 0 ω = x₀Init ω) ∧ (∀ ω, y 0 ω = xInit ω) := fun hR ↦
    ⟨fun ω ↦ by simpa [coupledTrajectory_zero] using congrArg Prod.fst (congrFun (hR.1 ω) 0),
     fun ω ↦ by simpa [coupledTrajectory_zero] using congrArg Prod.snd (congrFun (hR.1 ω) 0)⟩
  rcases hInitEq hRun with ⟨hx0, hx⟩
  have hVal := theorem1_optimalValue sys hSymm hConv hγ hConcDev hConcAug hRun huOpt hdOpt
  simp_rw [hx0, hx] at hVal
  refine ⟨hVal, fun hRun' hu' ↦ ?_, fun hRun'' hd'' ↦ ?_⟩
  · rcases hInitEq hRun' with ⟨hx0', hx'⟩
    have hDist := theorem1_disturbance_optimality sys hSymm hConv hγ hConcDev hConcAug hRun' hu'
    simpa only [hx0', hx'] using hDist
  · rcases hInitEq hRun'' with ⟨hx0'', hx''⟩
    have hStrat := theorem1_strategy_optimality_and_uniqueness sys hSymm hConv hγ hConcDev hConcAug
      hRun'' hd''
    simpa only [hx0'', hx''] using hStrat

end Theorem1

/-! ### Closed-Loop Admissibility and Unconditional Problem 1 MinMax Saddle-Point Theorem -/

section ClosedLoopProblem1

private def projPrevH {ℓx n m : ℕ}
    (h : PrimitiveHistory ℓx n (m + 1)) : PrimitiveHistory ℓx n m :=
  (h.1, h.2.1, fun s : Fin m ↦ h.2.2 s.castSucc)

private lemma measurable_projPrevH {ℓx n m : ℕ} :
    Measurable (projPrevH (ℓx := ℓx) (n := n) (m := m)) :=
  measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
    (measurable_pi_iff.mpr fun s ↦
      (measurable_pi_iff.mp (measurable_snd.comp measurable_snd)) s.castSucc))

private lemma projPrevH_primitiveHistoryAt {Ω : Type*} {ℓx n T : ℕ}
    (x₀Init : Ω → Fin ℓx → ℝ) (xInit : Ω → Fin n → Fin ℓx → ℝ)
    (w₀ : Fin T → Ω → Fin ℓx → ℝ) (w : Fin T → Ω → Fin n → Fin ℓx → ℝ) (t : Fin T) (ω : Ω) :
    projPrevH (primitiveHistoryAt x₀Init xInit w₀ w t.succ ω) =
      primitiveHistoryAt x₀Init xInit w₀ w t.castSucc ω := by
  ext <;> rfl

private lemma primitiveHistoryAt_last_noise' {Ω : Type*} {ℓx n T : ℕ}
    (x₀Init : Ω → Fin ℓx → ℝ) (xInit : Ω → Fin n → Fin ℓx → ℝ)
    (w₀ : Fin T → Ω → Fin ℓx → ℝ) (w : Fin T → Ω → Fin n → Fin ℓx → ℝ) (t : Fin T) (ω : Ω) :
    (primitiveHistoryAt x₀Init xInit w₀ w t.succ ω).2.2 (Fin.last t.1) = (w₀ t ω, w t ω) := rfl

private lemma primitiveHistoryAt_zero_fst' {Ω : Type*} {ℓx n T : ℕ}
    (x₀Init : Ω → Fin ℓx → ℝ) (xInit : Ω → Fin n → Fin ℓx → ℝ)
    (w₀ : Fin T → Ω → Fin ℓx → ℝ) (w : Fin T → Ω → Fin n → Fin ℓx → ℝ) (ω : Ω) :
    (primitiveHistoryAt x₀Init xInit w₀ w 0 ω).1 = x₀Init ω := rfl

private lemma primitiveHistoryAt_zero_snd' {Ω : Type*} {ℓx n T : ℕ}
    (x₀Init : Ω → Fin ℓx → ℝ) (xInit : Ω → Fin n → Fin ℓx → ℝ)
    (w₀ : Fin T → Ω → Fin ℓx → ℝ) (w : Fin T → Ω → Fin n → Fin ℓx → ℝ) (ω : Ω) :
    (primitiveHistoryAt x₀Init xInit w₀ w 0 ω).2.1 = xInit ω := rfl

private lemma worstCaseLeader_eq {ℓx ℓu n T : ℕ}
    (sys : LeaderFollowerParams ℓx ℓu T) (γ : ℝ) (t : Fin T)
    (x0 : Fin ℓx → ℝ) (x : Fin n → Fin ℓx → ℝ) :
    (sys.worstCaseDisturbance γ n).leader t x0 x =
      (sys.augDistGain γ t).toBlocks₁₁ *ᵥ x0 +
        (sys.augDistGain γ t).toBlocks₁₂ *ᵥ meanField x := rfl

private lemma worstCaseFollower_eq {ℓx ℓu n T : ℕ}
    (sys : LeaderFollowerParams ℓx ℓu T) (γ : ℝ) (t : Fin T) (i : Fin n)
    (x0 : Fin ℓx → ℝ) (x : Fin n → Fin ℓx → ℝ) :
    (sys.worstCaseDisturbance γ n).follower t i x0 x =
      (sys.augDistGain γ t).toBlocks₂₁ *ᵥ x0 +
        (sys.augDistGain γ t).toBlocks₂₂ *ᵥ meanField x +
        sys.devDistGain γ t *ᵥ deviation x i := rfl

private lemma measurable_meanField_vec {n d : ℕ} :
    Measurable (meanField (n := n) (d := d)) := by
  refine measurable_pi_iff.mpr fun r ↦ ?_
  simp only [meanField_apply]
  fun_prop

private lemma measurable_worstCaseLeader_vec {ℓx ℓu n T : ℕ}
    (sys : LeaderFollowerParams ℓx ℓu T) (γ : ℝ) (t : Fin T) :
    Measurable fun p : (Fin ℓx → ℝ) × (Fin n → Fin ℓx → ℝ) ↦
      (sys.worstCaseDisturbance γ n).leader t p.1 p.2 := by
  refine measurable_pi_iff.mpr fun r ↦ ?_
  simp only [worstCaseLeader_eq, Pi.add_apply, Matrix.mulVec, dotProduct, meanField_apply]
  fun_prop

private lemma measurable_worstCaseFollower_vec {ℓx ℓu n T : ℕ}
    (sys : LeaderFollowerParams ℓx ℓu T) (γ : ℝ) (t : Fin T) :
    Measurable fun p : (Fin ℓx → ℝ) × (Fin n → Fin ℓx → ℝ) ↦
      fun i ↦ (sys.worstCaseDisturbance γ n).follower t i p.1 p.2 := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun r ↦ ?_
  simp only [worstCaseFollower_eq, Pi.add_apply, Matrix.mulVec, dotProduct,
    meanField_apply, deviation_apply]
  fun_prop

/-- Closed-loop execution of any admissible MFS strategy `g` (`IsAdmissibleMFSStrategy μ g`)
against the worst-case state-feedback disturbance `sys.worstCaseDisturbance γ n` under primitive
square-integrable, zero-mean, stage-wise independent shock inputs generates an admissible
disturbance (`IsAdmissibleDisturbance`) and an `AdmissibleStochasticRun` satisfying both
`FollowsMFSStrategy g` and `FollowsDisturbancePolicy (sys.worstCaseDisturbance γ n)`. -/
theorem admissibleStochasticRun_mfsClosedLoop_worstCase {Ω : Type*} [MeasurableSpace Ω]
    {ℓx ℓu n T : ℕ} (sys : LeaderFollowerParams ℓx ℓu T) (γ : ℝ) (μ : Measure Ω)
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
    {g : MFSStrategy ℓx ℓu n T} (hg : IsAdmissibleMFSStrategy μ g) :
    let dPol := sys.worstCaseDisturbance γ n
    let fb := fun ω ↦ mfsClosedLoopTrajectory sys g dPol (x₀Init ω) (xInit ω) (w₀ · ω) (w · ω)
    let x₀ := fun k ω ↦ (fb ω k).1
    let x := fun k ω ↦ (fb ω k).2
    let u₀ := fun t ω ↦ g.leader t (x₀ t.castSucc ω) (meanField (x t.castSucc ω))
    let u := fun t ω i ↦
      g.follower t i (x t.castSucc ω i) (meanField (x t.castSucc ω)) (x₀ t.castSucc ω)
    let d₀ := fun t ω ↦ dPol.leader t (x₀ t.castSucc ω) (x t.castSucc ω)
    let d := fun t ω i ↦ dPol.follower t i (x₀ t.castSucc ω) (x t.castSucc ω)
    IsAdmissibleDisturbance μ x₀Init xInit w₀ w d₀ d ∧
      AdmissibleStochasticRun sys μ x₀Init xInit w₀ w x₀ x u₀ u d₀ d ∧
      FollowsMFSStrategy g x₀ x u₀ u ∧
      FollowsDisturbancePolicy dPol x₀ x d₀ d := by
  dsimp only
  set dPol := sys.worstCaseDisturbance γ n
  set fb := fun ω ↦ mfsClosedLoopTrajectory sys g dPol (x₀Init ω) (xInit ω) (w₀ · ω) (w · ω)
  set x₀ : Fin (T + 1) → Ω → Fin ℓx → ℝ := fun k ω ↦ (fb ω k).1
  set x : Fin (T + 1) → Ω → Fin n → Fin ℓx → ℝ := fun k ω ↦ (fb ω k).2
  set d₀ : Fin T → Ω → Fin ℓx → ℝ :=
    fun t ω ↦ dPol.leader t (x₀ t.castSucc ω) (x t.castSucc ω)
  set d : Fin T → Ω → Fin n → Fin ℓx → ℝ :=
    fun t ω i ↦ dPol.follower t i (x₀ t.castSucc ω) (x t.castSucc ω)
  have hfb : ∀ k : Fin (T + 1),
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
      · intro r; simpa [x₀, fb] using hx₀ r
      · intro i r; simpa [x, fb] using hx i r
      · simp [x₀, fb, primitiveHistoryAt_zero_fst']
      · simp [x, fb, primitiveHistoryAt_zero_snd']
    | succ t ih =>
      obtain ⟨hx0t, hxt, ψ₀, ψ, hψ₀m, hψm, hψ₀eq, hψeq⟩ := ih
      have hu0t : ∀ r,
          MemLp (fun ω ↦ g.leader t (x₀ t.castSucc ω) (meanField (x t.castSucc ω)) r) 2 μ :=
        hg.leader_memLp t hx0t (memLp_meanField_coord hxt)
      have hut : ∀ i r, MemLp (fun ω ↦
          g.follower t i (x t.castSucc ω i) (meanField (x t.castSucc ω))
            (x₀ t.castSucc ω) r) 2 μ :=
        fun i ↦ hg.follower_memLp t i (hxt i) (memLp_meanField_coord hxt) hx0t
      have hd0t : ∀ r, MemLp (fun ω ↦ d₀ t ω r) 2 μ := fun r ↦ by
        simp only [d₀, dPol, worstCaseLeader_eq]
        exact (memLp_mulVec_coord _ hx0t r).add
          (memLp_mulVec_coord _ (memLp_meanField_coord hxt) r)
      have hdt : ∀ i r, MemLp (fun ω ↦ d t ω i r) 2 μ := fun i r ↦ by
        simp only [d, dPol, worstCaseFollower_eq]
        exact ((memLp_mulVec_coord _ hx0t r).add
          (memLp_mulVec_coord _ (memLp_meanField_coord hxt) r)).add
          (memLp_mulVec_coord _ (memLp_deviation_coord hxt i) r)
      have hx0Next : ∀ r, MemLp (fun ω ↦ x₀ t.succ ω r) 2 μ := fun r ↦ by
        simp only [x₀, fb, mfsClosedLoopTrajectory_succ]
        exact ((((memLp_mulVec_coord (sys.A₀ t) hx0t r).add
          (memLp_mulVec_coord (sys.B₀ t) hu0t r)).add
          (memLp_mulVec_coord (sys.S₀ t) (memLp_meanField_coord hxt) r)).add
          (hd0t r)).add (hw₀ t r)
      have hxNext : ∀ i r, MemLp (fun ω ↦ x t.succ ω i r) 2 μ := fun i r ↦ by
        simp only [x, fb, mfsClosedLoopTrajectory_succ]
        exact (((((memLp_mulVec_coord (sys.A t) (hxt i) r).add
          (memLp_mulVec_coord (sys.B t) (hut i) r)).add
          (memLp_mulVec_coord (sys.S t) (memLp_meanField_coord hxt) r)).add
          (memLp_mulVec_coord (sys.E t) hx0t r)).add
          (hdt i r)).add (hw t i r)
      let prevH := projPrevH (ℓx := ℓx) (n := n) (m := t.1)
      have hψ₀p : Measurable (ψ₀ ∘ prevH) := hψ₀m.comp measurable_projPrevH
      have hψp : Measurable (ψ ∘ prevH) := hψm.comp measurable_projPrevH
      have hbar_p : Measurable (fun h ↦ meanField (ψ (prevH h))) :=
        measurable_meanField_vec.comp hψp
      have hu₀_p : Measurable (fun h ↦ g.leader t (ψ₀ (prevH h)) (meanField (ψ (prevH h)))) :=
        (hg.leader_measurable t).comp (hψ₀p.prodMk hbar_p)
      have hu_p : ∀ i, Measurable (fun h ↦
          g.follower t i (ψ (prevH h) i) (meanField (ψ (prevH h))) (ψ₀ (prevH h))) := fun i ↦
        (hg.follower_measurable t i).comp
          (((measurable_pi_apply i).comp hψp).prodMk (hbar_p.prodMk hψ₀p))
      have hd₀_p : Measurable (fun h ↦ dPol.leader t (ψ₀ (prevH h)) (ψ (prevH h))) :=
        (measurable_worstCaseLeader_vec sys γ t).comp (hψ₀p.prodMk hψp)
      have hd_p : Measurable (fun h ↦ fun i ↦ dPol.follower t i (ψ₀ (prevH h)) (ψ (prevH h))) :=
        (measurable_worstCaseFollower_vec sys γ t).comp (hψ₀p.prodMk hψp)
      have hwLast : Measurable (fun h : PrimitiveHistory ℓx n (t.1 + 1) ↦ h.2.2 (Fin.last t.1)) :=
        (measurable_pi_apply (Fin.last t.1)).comp (measurable_snd.comp measurable_snd)
      let ψ₀Next : PrimitiveHistory ℓx n (t.1 + 1) → Fin ℓx → ℝ := fun h ↦
        sys.A₀ t *ᵥ ψ₀ (prevH h) +
          sys.B₀ t *ᵥ g.leader t (ψ₀ (prevH h)) (meanField (ψ (prevH h))) +
          sys.S₀ t *ᵥ meanField (ψ (prevH h)) +
          dPol.leader t (ψ₀ (prevH h)) (ψ (prevH h)) + (h.2.2 (Fin.last t.1)).1
      let ψNext : PrimitiveHistory ℓx n (t.1 + 1) → Fin n → Fin ℓx → ℝ := fun h i ↦
        sys.A t *ᵥ ψ (prevH h) i +
          sys.B t *ᵥ g.follower t i (ψ (prevH h) i) (meanField (ψ (prevH h))) (ψ₀ (prevH h)) +
          sys.S t *ᵥ meanField (ψ (prevH h)) +
          sys.E t *ᵥ ψ₀ (prevH h) +
          dPol.follower t i (ψ₀ (prevH h)) (ψ (prevH h)) + (h.2.2 (Fin.last t.1)).2 i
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
          ((measurable_pi_apply r).comp hd₀_p)).add hw₀Last)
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
          ((measurable_pi_apply r).comp ((measurable_pi_apply i).comp hd_p))).add hwiLast)
      refine ⟨hx0Next, hxNext, ψ₀Next, ψNext, hψ₀Next_m, hψNext_m, fun ω ↦ ?_, fun ω ↦ ?_⟩
      · simp only [x₀, fb, mfsClosedLoopTrajectory_succ, ψ₀Next, prevH,
          projPrevH_primitiveHistoryAt, primitiveHistoryAt_last_noise']
        rw [← hψ₀eq ω, ← hψeq ω]
      · ext i r
        simp only [x, fb, mfsClosedLoopTrajectory_succ, ψNext, prevH,
          projPrevH_primitiveHistoryAt, primitiveHistoryAt_last_noise']
        rw [← hψ₀eq ω, ← hψeq ω]
  have hdAdm : IsAdmissibleDisturbance μ x₀Init xInit w₀ w d₀ d := by
    refine ⟨fun t r ↦ ?_, fun t i r ↦ ?_, fun t ↦ ?_⟩
    · simp only [d₀, dPol, worstCaseLeader_eq]
      exact (memLp_mulVec_coord _ (hfb t.castSucc).1 r).add
        (memLp_mulVec_coord _ (memLp_meanField_coord (hfb t.castSucc).2.1) r)
    · simp only [d, dPol, worstCaseFollower_eq]
      exact ((memLp_mulVec_coord _ (hfb t.castSucc).1 r).add
        (memLp_mulVec_coord _ (memLp_meanField_coord (hfb t.castSucc).2.1) r)).add
        (memLp_mulVec_coord _ (memLp_deviation_coord (hfb t.castSucc).2.1 i) r)
    · obtain ⟨ψ₀, ψ, hψ₀m, hψm, hψ₀eq, hψeq⟩ := (hfb t.castSucc).2.2
      refine ⟨fun h ↦ dPol.leader t (ψ₀ h) (ψ h), fun h i ↦ dPol.follower t i (ψ₀ h) (ψ h),
        (measurable_worstCaseLeader_vec sys γ t).comp (hψ₀m.prodMk hψm),
        (measurable_worstCaseFollower_vec sys γ t).comp (hψ₀m.prodMk hψm),
        fun ω ↦ by simp [d₀, hψ₀eq ω, hψeq ω],
        fun ω ↦ by ext i r; simp [d, hψ₀eq ω, hψeq ω]⟩
  have hfb_eq : ∀ ω,
      mfsDistTrajectory sys g (x₀Init ω) (xInit ω) (d₀ · ω) (d · ω) (w₀ · ω) (w · ω) = fb ω :=
    fun ω ↦ (mfsClosedLoopTrajectory_eq_mfsDistTrajectory sys g dPol
      (x₀Init ω) (xInit ω) (w₀ · ω) (w · ω)).symm
  have hRun := admissibleStochasticRun_mfsDistTrajectory sys μ
    hx₀ hx hw₀ hw hw₀Mean hwMean hIndep hg hdAdm
  dsimp only at hRun
  simp_rw [hfb_eq] at hRun
  exact ⟨hdAdm, hRun.1, hRun.2, fun _ _ ↦ ⟨rfl, fun _ ↦ rfl⟩⟩

/-- Executing `mfsClosedLoopTrajectory` under `sys.optimalMFSStrategy γ n` and
`sys.worstCaseDisturbance γ n` from primitive square-integrable, zero-mean, stage-wise independent
shock inputs produces an admissible closed-loop saddle-point run (`AdmissibleStochasticRun`)
satisfying `IsAdmissibleDisturbance`, `FollowsMFSStrategy (sys.optimalMFSStrategy γ n)`, and
`FollowsDisturbancePolicy (sys.worstCaseDisturbance γ n)`. -/
theorem admissibleStochasticRun_optimalMFSStrategy_worstCaseDisturbance
    {Ω : Type*} [MeasurableSpace Ω] {ℓx ℓu n T : ℕ}
    (sys : LeaderFollowerParams ℓx ℓu T) (γ : ℝ) (μ : Measure Ω)
    {x₀Init : Ω → Fin ℓx → ℝ} {xInit : Ω → Fin n → Fin ℓx → ℝ}
    {w₀ : Fin T → Ω → Fin ℓx → ℝ} {w : Fin T → Ω → Fin n → Fin ℓx → ℝ}
    (hx₀ : ∀ r, MemLp (fun ω ↦ x₀Init ω r) 2 μ)
    (hx : ∀ i r, MemLp (fun ω ↦ xInit ω i r) 2 μ)
    (hw₀ : ∀ t r, MemLp (fun ω ↦ w₀ t ω r) 2 μ)
    (hw : ∀ t i r, MemLp (fun ω ↦ w t ω i r) 2 μ)
    (hw₀Mean : ∀ t, vecMean μ (w₀ t) = 0)
    (hwMean : ∀ t i, vecMean μ (fun ω ↦ w t ω i) = 0)
    (hIndep : ∀ t : Fin T, IndepFun (fun ω ↦ (w₀ t ω, w t ω))
      (primitiveHistoryAt x₀Init xInit w₀ w t.castSucc) μ) :
    let gStar := sys.optimalMFSStrategy γ n
    let dPolStar := sys.worstCaseDisturbance γ n
    let fb := fun ω ↦
      mfsClosedLoopTrajectory sys gStar dPolStar (x₀Init ω) (xInit ω) (w₀ · ω) (w · ω)
    let x₀ := fun k ω ↦ (fb ω k).1
    let x := fun k ω ↦ (fb ω k).2
    let u₀ := fun t ω ↦ gStar.leader t (x₀ t.castSucc ω) (meanField (x t.castSucc ω))
    let u := fun t ω i ↦
      gStar.follower t i (x t.castSucc ω i) (meanField (x t.castSucc ω)) (x₀ t.castSucc ω)
    let d₀ := fun t ω ↦ dPolStar.leader t (x₀ t.castSucc ω) (x t.castSucc ω)
    let d := fun t ω i ↦ dPolStar.follower t i (x₀ t.castSucc ω) (x t.castSucc ω)
    IsAdmissibleDisturbance μ x₀Init xInit w₀ w d₀ d ∧
      AdmissibleStochasticRun sys μ x₀Init xInit w₀ w x₀ x u₀ u d₀ d ∧
      FollowsMFSStrategy gStar x₀ x u₀ u ∧
      FollowsDisturbancePolicy dPolStar x₀ x d₀ d :=
  admissibleStochasticRun_mfsClosedLoop_worstCase sys γ μ hx₀ hx hw₀ hw hw₀Mean hwMean hIndep
    (isAdmissibleMFSStrategy_optimalMFSStrategy μ sys γ)

/-- Expected finite-horizon soft-constrained cost $J^\gamma_n(\mathbf{g}, \mathbf{d})$ of Equation
(3) when MFS strategy `g` is executed in closed loop against
disturbance process `(d₀, d)` from initial states `(x₀Init, xInit)` and stage noises `(w₀, w)`. -/
@[expose] noncomputable def mfsExpectedCost {Ω : Type*} [MeasurableSpace Ω]
    {ℓx ℓu n T : ℕ} (sys : LeaderFollowerParams ℓx ℓu T) (γ : ℝ) (μ : Measure Ω)
    (x₀Init : Ω → Fin ℓx → ℝ) (xInit : Ω → Fin n → Fin ℓx → ℝ)
    (w₀ : Fin T → Ω → Fin ℓx → ℝ) (w : Fin T → Ω → Fin n → Fin ℓx → ℝ)
    (g : MFSStrategy ℓx ℓu n T)
    (d₀ : Fin T → Ω → Fin ℓx → ℝ) (d : Fin T → Ω → Fin n → Fin ℓx → ℝ) : ℝ :=
  ∫ ω,
    let traj := mfsDistTrajectory sys g (x₀Init ω) (xInit ω) (d₀ · ω) (d · ω) (w₀ · ω) (w · ω)
    let x₀ := fun k ↦ (traj k).1
    let x := fun k ↦ (traj k).2
    let u₀ := fun t ↦ g.leader t (x₀ t.castSucc) (meanField (x t.castSucc))
    let u := fun t i ↦ g.follower t i (x t.castSucc i) (meanField (x t.castSucc)) (x₀ t.castSucc)
    pathwiseCost sys γ x₀ x u₀ u (d₀ · ω) (d · ω) ∂μ

/-- **Unconditional Closed-Loop Theorem 1 and Problem 1 MinMax Equilibrium
(`final_conf.tex:126,162-167,242-262`)**: under symmetry, Assumption 1
(`AssumpConvexity`), $\gamma > 0$, strict stage disturbance concavity
$\gamma^2 I - \breve{M}_{t+1} \succ 0$ and $\gamma^2 I - \bar{M}_{t+1} \succ 0$, and primitive
square-integrable, zero-mean, stage-wise independent shock inputs `(x₀Init, xInit, w₀, w)`:
1. Executing `mfsClosedLoopTrajectory` under `(sys.optimalMFSStrategy γ n,
   sys.worstCaseDisturbance γ n)` yields an admissible closed-loop saddle-point run achieving
   exact expected cost `optVal` ($J^{\gamma,\ast}_n$).
2. Against `sys.optimalMFSStrategy γ n`, every admissible disturbance `(d₀, d)` achieves cost at
   most `optVal` (with equality iff `(d₀, d)` agrees $\mu$-a.s. with `sys.worstCaseDisturbance γ n`
   along the trajectory), and $\sup_{\mathbf{d}} J^\gamma_n(\mathbf{g}^\ast, \mathbf{d}) =
   J^{\gamma,\ast}_n$.
3. Against `sys.worstCaseDisturbance γ n`, every admissible MFS strategy `g` incurs closed-loop
   cost at least `optVal` (with equality iff `g` agrees $\mu$-a.s. with
   `sys.optimalMFSStrategy γ n` along the trajectory).
4. In `EReal`, Problem 1's minimax value identity holds exactly:
   $$\inf_{\mathbf{g}} \sup_{\mathbf{d}} J^\gamma_n(\mathbf{g}, \mathbf{d}) = J^{\gamma,\ast}_n.$$
-/
theorem theorem1_problem1_saddlePoint {Ω : Type*} [MeasurableSpace Ω] {ℓx ℓu n T : ℕ} [NeZero n]
    (sys : LeaderFollowerParams ℓx ℓu T) (hSymm : IsSymmetricParams sys)
    (hConv : AssumpConvexity sys) {γ : ℝ} (hγ : 0 < γ)
    (hConcDev : ∀ t : Fin T,
      ((γ ^ 2) • (1 : Matrix (Fin ℓx) (Fin ℓx) ℝ) - sys.devRiccati γ t.succ).PosDef)
    (hConcAug : ∀ t : Fin T,
      ((γ ^ 2) • (1 : Matrix (Fin ℓx ⊕ Fin ℓx) (Fin ℓx ⊕ Fin ℓx) ℝ) -
        sys.augRiccati γ t.succ).PosDef)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {x₀Init : Ω → Fin ℓx → ℝ} {xInit : Ω → Fin n → Fin ℓx → ℝ}
    {w₀ : Fin T → Ω → Fin ℓx → ℝ} {w : Fin T → Ω → Fin n → Fin ℓx → ℝ}
    (hx₀ : ∀ r, MemLp (fun ω ↦ x₀Init ω r) 2 μ)
    (hx : ∀ i r, MemLp (fun ω ↦ xInit ω i r) 2 μ)
    (hw₀ : ∀ t r, MemLp (fun ω ↦ w₀ t ω r) 2 μ)
    (hw : ∀ t i r, MemLp (fun ω ↦ w t ω i r) 2 μ)
    (hw₀Mean : ∀ t, vecMean μ (w₀ t) = 0)
    (hwMean : ∀ t i, vecMean μ (fun ω ↦ w t ω i) = 0)
    (hIndep : ∀ t : Fin T, IndepFun (fun ω ↦ (w₀ t ω, w t ω))
      (primitiveHistoryAt x₀Init xInit w₀ w t.castSucc) μ) :
    let gStar := sys.optimalMFSStrategy γ n
    let dPolStar := sys.worstCaseDisturbance γ n
    let fbStar := fun ω ↦
      mfsClosedLoopTrajectory sys gStar dPolStar (x₀Init ω) (xInit ω) (w₀ · ω) (w · ω)
    let x₀Star := fun k ω ↦ (fbStar ω k).1
    let xStar := fun k ω ↦ (fbStar ω k).2
    let u₀Star := fun t ω ↦ gStar.leader t (x₀Star t.castSucc ω) (meanField (xStar t.castSucc ω))
    let uStar := fun t ω i ↦
      gStar.follower t i (xStar t.castSucc ω i) (meanField (xStar t.castSucc ω))
        (x₀Star t.castSucc ω)
    let d₀Star := fun t ω ↦ dPolStar.leader t (x₀Star t.castSucc ω) (xStar t.castSucc ω)
    let dStar := fun t ω i ↦ dPolStar.follower t i (x₀Star t.castSucc ω) (xStar t.castSucc ω)
    let optVal := sys.optimalValue γ n
      (fun i ↦ vecCov μ (fun ω ↦ deviation (xInit ω) i))
      (fun i ↦ vecMean μ (fun ω ↦ deviation (xInit ω) i))
      (vecCov μ (fun ω ↦ Sum.elim (x₀Init ω) (meanField (xInit ω))))
      (vecMean μ (fun ω ↦ Sum.elim (x₀Init ω) (meanField (xInit ω))))
      (fun t i ↦ vecCov μ (fun ω ↦ deviation (w t ω) i))
      (fun t ↦ vecCov μ (fun ω ↦ Sum.elim (w₀ t ω) (meanField (w t ω))))
    (AdmissibleStochasticRun sys μ x₀Init xInit w₀ w x₀Star xStar u₀Star uStar d₀Star dStar ∧
      FollowsMFSStrategy gStar x₀Star xStar u₀Star uStar ∧
      FollowsDisturbancePolicy dPolStar x₀Star xStar d₀Star dStar) ∧
    (mfsExpectedCost sys γ μ x₀Init xInit w₀ w gStar d₀Star dStar = optVal) ∧
    ((∀ (d₀ : Fin T → Ω → Fin ℓx → ℝ) (d : Fin T → Ω → Fin n → Fin ℓx → ℝ),
        IsAdmissibleDisturbance μ x₀Init xInit w₀ w d₀ d →
        let traj := fun ω ↦
          mfsDistTrajectory sys gStar (x₀Init ω) (xInit ω) (d₀ · ω) (d · ω) (w₀ · ω) (w · ω)
        (mfsExpectedCost sys γ μ x₀Init xInit w₀ w gStar d₀ d ≤ optVal) ∧
        ((mfsExpectedCost sys γ μ x₀Init xInit w₀ w gStar d₀ d = optVal) ↔
          ∀ᵐ ω ∂μ, ∀ t : Fin T,
            d₀ t ω = dPolStar.leader t (traj ω t.castSucc).1 (traj ω t.castSucc).2 ∧
            ∀ i : Fin n,
              d t ω i = dPolStar.follower t i (traj ω t.castSucc).1 (traj ω t.castSucc).2)) ∧
      sSup { v : ℝ | ∃ d₀ d, IsAdmissibleDisturbance μ x₀Init xInit w₀ w d₀ d ∧
        v = mfsExpectedCost sys γ μ x₀Init xInit w₀ w gStar d₀ d } = optVal) ∧
    (∀ (g : MFSStrategy ℓx ℓu n T), IsAdmissibleMFSStrategy μ g →
      let fb := fun ω ↦
        mfsClosedLoopTrajectory sys g dPolStar (x₀Init ω) (xInit ω) (w₀ · ω) (w · ω)
      let d₀g := fun t ω ↦ dPolStar.leader t (fb ω t.castSucc).1 (fb ω t.castSucc).2
      let dg := fun t ω i ↦ dPolStar.follower t i (fb ω t.castSucc).1 (fb ω t.castSucc).2
      IsAdmissibleDisturbance μ x₀Init xInit w₀ w d₀g dg ∧
      (optVal ≤ mfsExpectedCost sys γ μ x₀Init xInit w₀ w g d₀g dg) ∧
      ((mfsExpectedCost sys γ μ x₀Init xInit w₀ w g d₀g dg = optVal) ↔
        ∀ᵐ ω ∂μ, ∀ t : Fin T,
          g.leader t (fb ω t.castSucc).1 (meanField (fb ω t.castSucc).2) =
            gStar.leader t (fb ω t.castSucc).1 (meanField (fb ω t.castSucc).2) ∧
          ∀ i : Fin n,
            g.follower t i ((fb ω t.castSucc).2 i) (meanField (fb ω t.castSucc).2)
                (fb ω t.castSucc).1 =
              gStar.follower t i ((fb ω t.castSucc).2 i) (meanField (fb ω t.castSucc).2)
                (fb ω t.castSucc).1)) ∧
    (sInf { v : EReal | ∃ g : MFSStrategy ℓx ℓu n T, IsAdmissibleMFSStrategy μ g ∧
        v = sSup { c : EReal | ∃ d₀ d, IsAdmissibleDisturbance μ x₀Init xInit w₀ w d₀ d ∧
          c = (mfsExpectedCost sys γ μ x₀Init xInit w₀ w g d₀ d : EReal) } } =
      (optVal : EReal)) := by
  dsimp only
  set gStar := sys.optimalMFSStrategy γ n
  set dPolStar := sys.worstCaseDisturbance γ n
  set fbStar := fun ω ↦
    mfsClosedLoopTrajectory sys gStar dPolStar (x₀Init ω) (xInit ω) (w₀ · ω) (w · ω)
  set x₀Star : Fin (T + 1) → Ω → Fin ℓx → ℝ := fun k ω ↦ (fbStar ω k).1
  set xStar : Fin (T + 1) → Ω → Fin n → Fin ℓx → ℝ := fun k ω ↦ (fbStar ω k).2
  set u₀Star : Fin T → Ω → Fin ℓu → ℝ :=
    fun t ω ↦ gStar.leader t (x₀Star t.castSucc ω) (meanField (xStar t.castSucc ω))
  set uStar : Fin T → Ω → Fin n → Fin ℓu → ℝ := fun t ω i ↦
    gStar.follower t i (xStar t.castSucc ω i) (meanField (xStar t.castSucc ω))
      (x₀Star t.castSucc ω)
  set d₀Star : Fin T → Ω → Fin ℓx → ℝ :=
    fun t ω ↦ dPolStar.leader t (x₀Star t.castSucc ω) (xStar t.castSucc ω)
  set dStar : Fin T → Ω → Fin n → Fin ℓx → ℝ :=
    fun t ω i ↦ dPolStar.follower t i (x₀Star t.castSucc ω) (xStar t.castSucc ω)
  let optVal := runOptimalValue sys γ μ (fun _ ↦ x₀Init) (fun _ ↦ xInit) w₀ w
  have hgStarAdm : IsAdmissibleMFSStrategy μ gStar :=
    isAdmissibleMFSStrategy_optimalMFSStrategy μ sys γ
  obtain ⟨hdStarAdm, hRunStar, huOptStar, hdOptStar⟩ :=
    admissibleStochasticRun_optimalMFSStrategy_worstCaseDisturbance sys γ μ
      hx₀ hx hw₀ hw hw₀Mean hwMean hIndep
  have hSP := theorem1_saddlePoint sys hSymm hConv hγ hConcDev hConcAug hRunStar huOptStar hdOptStar
  dsimp only at hSP
  have hfbStar_eq : ∀ ω,
      mfsDistTrajectory sys gStar (x₀Init ω) (xInit ω) (d₀Star · ω) (dStar · ω)
        (w₀ · ω) (w · ω) = fbStar ω :=
    fun ω ↦ (mfsClosedLoopTrajectory_eq_mfsDistTrajectory sys gStar dPolStar
      (x₀Init ω) (xInit ω) (w₀ · ω) (w · ω)).symm
  have hValStar : mfsExpectedCost sys γ μ x₀Init xInit w₀ w gStar d₀Star dStar = optVal := by
    dsimp only [mfsExpectedCost]
    simp_rw [hfbStar_eq]
    exact hSP.1
  have hDistAll : ∀ (d₀ : Fin T → Ω → Fin ℓx → ℝ) (d : Fin T → Ω → Fin n → Fin ℓx → ℝ),
      IsAdmissibleDisturbance μ x₀Init xInit w₀ w d₀ d →
      let traj := fun ω ↦
        mfsDistTrajectory sys gStar (x₀Init ω) (xInit ω) (d₀ · ω) (d · ω) (w₀ · ω) (w · ω)
      (mfsExpectedCost sys γ μ x₀Init xInit w₀ w gStar d₀ d ≤ optVal) ∧
      ((mfsExpectedCost sys γ μ x₀Init xInit w₀ w gStar d₀ d = optVal) ↔
        ∀ᵐ ω ∂μ, ∀ t : Fin T,
          d₀ t ω = dPolStar.leader t (traj ω t.castSucc).1 (traj ω t.castSucc).2 ∧
          ∀ i : Fin n,
            d t ω i = dPolStar.follower t i (traj ω t.castSucc).1 (traj ω t.castSucc).2) := by
    intro d₀ d hdAdm
    dsimp only
    obtain ⟨hRun', hu'⟩ := admissibleStochasticRun_mfsDistTrajectory sys μ
      hx₀ hx hw₀ hw hw₀Mean hwMean hIndep hgStarAdm hdAdm
    exact hSP.2.1 hRun' hu'
  have hSupReal :
      sSup { v : ℝ | ∃ d₀ d, IsAdmissibleDisturbance μ x₀Init xInit w₀ w d₀ d ∧
        v = mfsExpectedCost sys γ μ x₀Init xInit w₀ w gStar d₀ d } = optVal := by
    let S : Set ℝ := { v : ℝ | ∃ d₀ d, IsAdmissibleDisturbance μ x₀Init xInit w₀ w d₀ d ∧
      v = mfsExpectedCost sys γ μ x₀Init xInit w₀ w gStar d₀ d }
    have hMem : optVal ∈ S := ⟨d₀Star, dStar, hdStarAdm, hValStar.symm⟩
    have hBdd : BddAbove S := ⟨optVal, fun v ⟨d₀, d, hdAdm, hv⟩ ↦ hv ▸ (hDistAll d₀ d hdAdm).1⟩
    exact le_antisymm (csSup_le ⟨optVal, hMem⟩ fun v ⟨d₀, d, hdAdm, hv⟩ ↦
      hv ▸ (hDistAll d₀ d hdAdm).1) (le_csSup hBdd hMem)
  have hStratAll : ∀ (g : MFSStrategy ℓx ℓu n T), IsAdmissibleMFSStrategy μ g →
      let fb := fun ω ↦
        mfsClosedLoopTrajectory sys g dPolStar (x₀Init ω) (xInit ω) (w₀ · ω) (w · ω)
      let d₀g := fun t ω ↦ dPolStar.leader t (fb ω t.castSucc).1 (fb ω t.castSucc).2
      let dg := fun t ω i ↦ dPolStar.follower t i (fb ω t.castSucc).1 (fb ω t.castSucc).2
      IsAdmissibleDisturbance μ x₀Init xInit w₀ w d₀g dg ∧
      (optVal ≤ mfsExpectedCost sys γ μ x₀Init xInit w₀ w g d₀g dg) ∧
      ((mfsExpectedCost sys γ μ x₀Init xInit w₀ w g d₀g dg = optVal) ↔
        ∀ᵐ ω ∂μ, ∀ t : Fin T,
          g.leader t (fb ω t.castSucc).1 (meanField (fb ω t.castSucc).2) =
            gStar.leader t (fb ω t.castSucc).1 (meanField (fb ω t.castSucc).2) ∧
          ∀ i : Fin n,
            g.follower t i ((fb ω t.castSucc).2 i) (meanField (fb ω t.castSucc).2)
                (fb ω t.castSucc).1 =
              gStar.follower t i ((fb ω t.castSucc).2 i) (meanField (fb ω t.castSucc).2)
                (fb ω t.castSucc).1) := by
    intro g hgAdm
    dsimp only
    obtain ⟨hdgAdm, hRun'', _, hd''⟩ := admissibleStochasticRun_mfsClosedLoop_worstCase sys γ μ
      hx₀ hx hw₀ hw hw₀Mean hwMean hIndep hgAdm
    have hfbg_eq : ∀ ω,
        mfsDistTrajectory sys g (x₀Init ω) (xInit ω)
          (fun t ↦ dPolStar.leader t
            (mfsClosedLoopTrajectory sys g dPolStar (x₀Init ω) (xInit ω) (w₀ · ω) (w · ω)
              t.castSucc).1
            (mfsClosedLoopTrajectory sys g dPolStar (x₀Init ω) (xInit ω) (w₀ · ω) (w · ω)
              t.castSucc).2)
          (fun t i ↦ dPolStar.follower t i
            (mfsClosedLoopTrajectory sys g dPolStar (x₀Init ω) (xInit ω) (w₀ · ω) (w · ω)
              t.castSucc).1
            (mfsClosedLoopTrajectory sys g dPolStar (x₀Init ω) (xInit ω) (w₀ · ω) (w · ω)
              t.castSucc).2)
          (w₀ · ω) (w · ω) =
        mfsClosedLoopTrajectory sys g dPolStar (x₀Init ω) (xInit ω) (w₀ · ω) (w · ω) :=
      fun ω ↦ (mfsClosedLoopTrajectory_eq_mfsDistTrajectory sys g dPolStar
        (x₀Init ω) (xInit ω) (w₀ · ω) (w · ω)).symm
    have hCostEq : mfsExpectedCost sys γ μ x₀Init xInit w₀ w g
        (fun t ω ↦ dPolStar.leader t
          (mfsClosedLoopTrajectory sys g dPolStar (x₀Init ω) (xInit ω) (w₀ · ω) (w · ω)
            t.castSucc).1
          (mfsClosedLoopTrajectory sys g dPolStar (x₀Init ω) (xInit ω) (w₀ · ω) (w · ω)
            t.castSucc).2)
        (fun t ω i ↦ dPolStar.follower t i
          (mfsClosedLoopTrajectory sys g dPolStar (x₀Init ω) (xInit ω) (w₀ · ω) (w · ω)
            t.castSucc).1
          (mfsClosedLoopTrajectory sys g dPolStar (x₀Init ω) (xInit ω) (w₀ · ω) (w · ω)
            t.castSucc).2) =
      ∫ ω,
        let fb := mfsClosedLoopTrajectory sys g dPolStar (x₀Init ω) (xInit ω) (w₀ · ω) (w · ω)
        pathwiseCost sys γ (fun k ↦ (fb k).1) (fun k ↦ (fb k).2)
          (fun t ↦ g.leader t (fb t.castSucc).1 (meanField (fb t.castSucc).2))
          (fun t i ↦ g.follower t i ((fb t.castSucc).2 i) (meanField (fb t.castSucc).2)
            (fb t.castSucc).1)
          (fun t ↦ dPolStar.leader t (fb t.castSucc).1 (fb t.castSucc).2)
          (fun t i ↦ dPolStar.follower t i (fb t.castSucc).1 (fb t.castSucc).2) ∂μ := by
      dsimp only [mfsExpectedCost]
      simp_rw [hfbg_eq]
    have hSt := hSP.2.2 hRun'' hd''
    rw [hCostEq]
    exact ⟨hdgAdm, hSt.1, hSt.2⟩
  have hMinMaxEReal :
      sInf { v : EReal | ∃ g : MFSStrategy ℓx ℓu n T, IsAdmissibleMFSStrategy μ g ∧
        v = sSup { c : EReal | ∃ d₀ d, IsAdmissibleDisturbance μ x₀Init xInit w₀ w d₀ d ∧
          c = (mfsExpectedCost sys γ μ x₀Init xInit w₀ w g d₀ d : EReal) } } =
      (optVal : EReal) := by
    have hSupGStar :
        sSup { c : EReal | ∃ d₀ d, IsAdmissibleDisturbance μ x₀Init xInit w₀ w d₀ d ∧
          c = (mfsExpectedCost sys γ μ x₀Init xInit w₀ w gStar d₀ d : EReal) } =
        (optVal : EReal) := by
      refine le_antisymm ?_ ?_
      · refine sSup_le fun c ⟨d₀, d, hdAdm, hcEq⟩ ↦ ?_
        rw [hcEq, EReal.coe_le_coe_iff]
        exact (hDistAll d₀ d hdAdm).1
      · refine le_sSup ⟨d₀Star, dStar, hdStarAdm, ?_⟩
        rw [hValStar]
    refine le_antisymm ?_ ?_
    · exact sInf_le ⟨gStar, hgStarAdm, hSupGStar.symm⟩
    · refine le_sInf fun v ⟨g, hgAdm, hvEq⟩ ↦ ?_
      obtain ⟨hdgAdm, hge, _⟩ := hStratAll g hgAdm
      rw [hvEq]
      exact (EReal.coe_le_coe_iff.mpr hge).trans (le_sSup ⟨_, _, hdgAdm, rfl⟩)
  exact ⟨⟨hRunStar, huOptStar, hdOptStar⟩, hValStar, ⟨hDistAll, hSupReal⟩, hStratAll, hMinMaxEReal⟩

/-- Direct specialization of `theorem1_problem1_saddlePoint` under Assumption 2
(`AssumpFollowerIID`), showing that the i.i.d./uncorrelated shock structure of Section III
immediately furnishes the closed-loop MFS saddle-point equilibrium and minimax value of
Problem 1. -/
theorem theorem1_saddlePoint_of_assumpFollowerIID {Ω : Type*} [MeasurableSpace Ω]
    {ℓx ℓu n T : ℕ} [NeZero n] (sys : LeaderFollowerParams ℓx ℓu T)
    (hSymm : IsSymmetricParams sys) (hConv : AssumpConvexity sys) {γ : ℝ} (hγ : 0 < γ)
    (hConcDev : ∀ t : Fin T,
      ((γ ^ 2) • (1 : Matrix (Fin ℓx) (Fin ℓx) ℝ) - sys.devRiccati γ t.succ).PosDef)
    (hConcAug : ∀ t : Fin T,
      ((γ ^ 2) • (1 : Matrix (Fin ℓx ⊕ Fin ℓx) (Fin ℓx ⊕ Fin ℓx) ℝ) -
        sys.augRiccati γ t.succ).PosDef)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {x₀Init : Ω → Fin ℓx → ℝ} {xInit : Ω → Fin n → Fin ℓx → ℝ}
    {w₀ : Fin T → Ω → Fin ℓx → ℝ} {w : Fin T → Ω → Fin n → Fin ℓx → ℝ}
    {m₁ : Fin ℓx → ℝ} {«Σx₁» : Matrix (Fin ℓx) (Fin ℓx) ℝ}
    {«Σw» : Fin T → Matrix (Fin ℓx) (Fin ℓx) ℝ}
    (hIID : AssumpFollowerIID μ x₀Init xInit w₀ w m₁ «Σx₁» «Σw») :
    let gStar := sys.optimalMFSStrategy γ n
    let optVal := runOptimalValue sys γ μ (fun _ ↦ x₀Init) (fun _ ↦ xInit) w₀ w
    sSup { v : ℝ | ∃ d₀ d, IsAdmissibleDisturbance μ x₀Init xInit w₀ w d₀ d ∧
        v = mfsExpectedCost sys γ μ x₀Init xInit w₀ w gStar d₀ d } = optVal ∧
      sInf { v : EReal | ∃ g : MFSStrategy ℓx ℓu n T, IsAdmissibleMFSStrategy μ g ∧
        v = sSup { c : EReal | ∃ d₀ d, IsAdmissibleDisturbance μ x₀Init xInit w₀ w d₀ d ∧
          c = (mfsExpectedCost sys γ μ x₀Init xInit w₀ w g d₀ d : EReal) } } =
      (optVal : EReal) := by
  have hMain := theorem1_problem1_saddlePoint sys hSymm hConv hγ hConcDev hConcAug μ
    hIID.x₀Init_memLp hIID.xInit_memLp hIID.w₀_memLp hIID.w_memLp
    hIID.w₀_mean hIID.w_mean hIID.noise_indep_past
  exact ⟨hMain.2.2.1.2, hMain.2.2.2.2⟩

end ClosedLoopProblem1

end Papers.arxiv_2012_02838
