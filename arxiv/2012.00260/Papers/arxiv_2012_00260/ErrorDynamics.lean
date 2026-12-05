module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad M. Baharloo, Jalal Arabneydi, and
   Amir G. Aghdam, "Near-Optimal Control Strategy in Leader-Follower Networks: A Case Study for
   Linear Quadratic Mean-Field Teams", arXiv:2012.00260 (v1), https://arxiv.org/abs/2012.00260.
   Original paper copyright (c) 2020 Mohammad M. Baharloo, Jalal Arabneydi, and Amir G. Aghdam,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2012_00260.Defs

/-!
# Decoupled Riccati Gains, Proposed Strategy, Error Dynamics, and Centered Deviations

Formalization of Section III Riccati recursions, optimal and proposed strategies
(`\label{eq:optimal_action_leader}`–
`\label{eq:our strategy for followers}`), Lemma 1, and Lemma 2 of Baharloo, Arabneydi, and
Aghdam, *Near-Optimal Control Strategy
in Leader-Follower Networks: A Case Study for Linear Quadratic Mean-Field Teams*
(`arXiv:2012.00260v1`).

## Main declarations

- **Decoupled Riccati recursions and feedback gains**: `LeaderFollowerModel.breveM`,
  `LeaderFollowerModel.barM`, `LeaderFollowerModel.breveL`, `LeaderFollowerModel.barL`,
  `LeaderFollowerModel.barL11`, `LeaderFollowerModel.barL12`, `LeaderFollowerModel.barL21`,
  `LeaderFollowerModel.barL22`, `LeaderFollowerModel.barL_eq_fromBlocks`.
- **Optimal mean-field-sharing trajectories and cost**:
  `Papers.arxiv_2012_00260.optLeaderState`, `Papers.arxiv_2012_00260.optFollowerState`,
  `Papers.arxiv_2012_00260.optLeaderControl`, `Papers.arxiv_2012_00260.optFollowerControl`,
  `Papers.arxiv_2012_00260.optimalTeamCost`.
- **Mean-field estimator and proposed decentralized strategy**:
  `Papers.arxiv_2012_00260.approxZFromHist`, `Papers.arxiv_2012_00260.proposedStrategy`,
  `Papers.arxiv_2012_00260.propLeaderState`, `Papers.arxiv_2012_00260.propFollowerState`,
  `Papers.arxiv_2012_00260.propLeaderControl`, `Papers.arxiv_2012_00260.propFollowerControl`,
  `Papers.arxiv_2012_00260.approxZ`.
- **Relative errors, centered deviations, error matrices, Lemma 1, and Lemma 2**:
  `Papers.arxiv_2012_00260.errLeader`, `Papers.arxiv_2012_00260.errOptMean`,
  `Papers.arxiv_2012_00260.errPropMean`, `Papers.arxiv_2012_00260.errVec`,
  `Papers.arxiv_2012_00260.errNoise`, `Papers.arxiv_2012_00260.breveX`,
  `Papers.arxiv_2012_00260.breveU`, `Papers.arxiv_2012_00260.breveS`,
  `Papers.arxiv_2012_00260.breveV`, `LeaderFollowerModel.tildeA`,
  `LeaderFollowerModel.tildeQ`, `LeaderFollowerModel.tildeM`,
  `LeaderFollowerModel.hatGainDiff`, `LeaderFollowerModel.hatQ`, `LeaderFollowerModel.hatM`,
  `Papers.arxiv_2012_00260.errLeader_succ_eq`, `Papers.arxiv_2012_00260.errOptMean_succ_eq`,
  `Papers.arxiv_2012_00260.errPropMean_succ_eq`, `Papers.arxiv_2012_00260.errVec_succ_eq`,
  `Papers.arxiv_2012_00260.breveX_eq_breveS`, `Papers.arxiv_2012_00260.breveU_eq_breveV`.

## Source correspondence

- `Finalextended.tex` (`arXiv:2012.00260v1`), Section III:
  - `\label{eq:optimal dynamics-leader}`, `\label{eq:gains}`: `LeaderFollowerModel.breveM`,
    `LeaderFollowerModel.barM`, `LeaderFollowerModel.breveL`, `LeaderFollowerModel.barL`,
    `optLeaderState`, `optFollowerState`, `optLeaderControl`, `optFollowerControl`,
    `optimalTeamCost`.
  - `\label{eq:approximation process}`,
    `\label{eq:our strategy for followers}`: `approxZFromHist`, `proposedStrategy`, `approxZ`,
    `propLeaderControl`, `propFollowerControl`.
  - `\label{eq:relative-error}`, Eqs. (356), (622): `errLeader`, `errOptMean`, `errPropMean`,
    `errVec`, `errNoise`, `LeaderFollowerModel.tildeA`, `errLeader_succ_eq`, `errOptMean_succ_eq`,
    `errPropMean_succ_eq`, `errVec_succ_eq`, `breveX`, `breveU`, `breveS`, `breveV`,
    `breveX_eq_breveS`, `breveU_eq_breveV`, `LeaderFollowerModel.tildeQ`,
    `LeaderFollowerModel.tildeM`, `LeaderFollowerModel.hatGainDiff`, `LeaderFollowerModel.hatQ`,
    `LeaderFollowerModel.hatM`.

## Formalization Notes

None.
-/

@[expose] public section
open scoped Matrix
namespace Papers.arxiv_2012_00260
open ProbabilityTheory MeasureTheory

/-! ### Section 1: Decoupled Riccati equations, gains, optimal and proposed trajectories -/
section RiccatiDefs
variable {dx du : Type*} [Fintype dx] [Fintype du] [DecidableEq du]

/-- Individual-deviation Riccati cost-to-go matrix $\breve{M}_t$ ($\breve{M}_{T+1} = 0$). -/
noncomputable def LeaderFollowerModel.breveM (M : LeaderFollowerModel dx du) (T t : ℕ) :
    Matrix dx dx ℝ := lqrCostToGoTV M.a M.b (fun s ↦ M.q s + M.p s + M.h s) M.r 0 (T + 1) t
/-- Definitional formula for `LeaderFollowerModel.breveM`. -/
lemma LeaderFollowerModel.breveM_def (M : LeaderFollowerModel dx du) (T t : ℕ) :
    M.breveM T t = lqrCostToGoTV M.a M.b (fun s ↦ M.q s + M.p s + M.h s) M.r 0 (T + 1) t := rfl
/-- Terminal boundary condition $\breve{M}_{T+1} = 0$. -/
@[simp, grind =] lemma LeaderFollowerModel.breveM_succ_T (M : LeaderFollowerModel dx du)
    (T : ℕ) : M.breveM T (T + 1) = 0 := lqrCostToGoTV_self ..
/-- Backward Riccati step for `LeaderFollowerModel.breveM` whenever `t ≤ T`. -/
lemma LeaderFollowerModel.breveM_of_le (M : LeaderFollowerModel dx du) {T t : ℕ} (ht : t ≤ T) :
    M.breveM T t = Matrix.riccatiStep (M.a t) (M.b t) (M.q t + M.p t + M.h t) (M.r t)
      (M.breveM T (t + 1)) := lqrCostToGoTV_of_lt _ _ _ _ _ (Nat.lt_succ_of_le ht)

/-- Aggregate mean-field Riccati cost-to-go matrix $\bar{M}_t$ ($\bar{M}_{T+1} = 0$). -/
noncomputable def LeaderFollowerModel.barM (M : LeaderFollowerModel dx du) (T t : ℕ) :
    Matrix (dx ⊕ dx) (dx ⊕ dx) ℝ := lqrCostToGoTV M.barA M.barB M.barQ M.barR 0 (T + 1) t
/-- Definitional formula for `LeaderFollowerModel.barM`. -/
lemma LeaderFollowerModel.barM_def (M : LeaderFollowerModel dx du) (T t : ℕ) :
    M.barM T t = lqrCostToGoTV M.barA M.barB M.barQ M.barR 0 (T + 1) t := rfl
/-- Terminal boundary condition $\bar{M}_{T+1} = 0$. -/
@[simp, grind =] lemma LeaderFollowerModel.barM_succ_T (M : LeaderFollowerModel dx du)
    (T : ℕ) : M.barM T (T + 1) = 0 := lqrCostToGoTV_self ..
/-- Backward Riccati step for `LeaderFollowerModel.barM` whenever `t ≤ T`. -/
lemma LeaderFollowerModel.barM_of_le (M : LeaderFollowerModel dx du) {T t : ℕ} (ht : t ≤ T) :
    M.barM T t =
      Matrix.riccatiStep (M.barA t) (M.barB t) (M.barQ t) (M.barR t) (M.barM T (t + 1)) :=
  lqrCostToGoTV_of_lt _ _ _ _ _ (Nat.lt_succ_of_le ht)

/-- Individual-deviation feedback gain $\breve{L}_t = -(B_t^\top \breve{M}_{t+1} B_t + R_t)^{-1}
B_t^\top \breve{M}_{t+1} A_t$. -/
noncomputable def LeaderFollowerModel.breveL (M : LeaderFollowerModel dx du) (T t : ℕ) :
    Matrix du dx ℝ := -Matrix.lqrGain (M.a t) (M.b t) (M.r t) (M.breveM T (t + 1))
/-- Definitional formula for `LeaderFollowerModel.breveL`. -/
lemma LeaderFollowerModel.breveL_def (M : LeaderFollowerModel dx du) (T t : ℕ) :
    M.breveL T t = -Matrix.lqrGain (M.a t) (M.b t) (M.r t) (M.breveM T (t + 1)) := rfl

/-- Aggregate feedback gain $\bar{L}_t = -(\bar{B}_t^\top \bar{M}_{t+1} \bar{B}_t + \bar{R}_t)^{-1}
\bar{B}_t^\top \bar{M}_{t+1} \bar{A}_t$. -/
noncomputable def LeaderFollowerModel.barL (M : LeaderFollowerModel dx du) (T t : ℕ) :
    Matrix (du ⊕ du) (dx ⊕ dx) ℝ :=
  -Matrix.lqrGain (M.barA t) (M.barB t) (M.barR t) (M.barM T (t + 1))
/-- Definitional formula for `LeaderFollowerModel.barL`. -/
lemma LeaderFollowerModel.barL_def (M : LeaderFollowerModel dx du) (T t : ℕ) :
    M.barL T t = -Matrix.lqrGain (M.barA t) (M.barB t) (M.barR t) (M.barM T (t + 1)) := rfl

/-- Top-left block $\bar{L}^{1,1}_t$ of `M.barL T t`. -/
noncomputable def LeaderFollowerModel.barL11 (M : LeaderFollowerModel dx du) (T t : ℕ) :
    Matrix du dx ℝ := (M.barL T t).toBlocks₁₁
lemma LeaderFollowerModel.barL11_def (M : LeaderFollowerModel dx du) (T t : ℕ) :
    M.barL11 T t = (M.barL T t).toBlocks₁₁ := rfl
/-- Top-right block $\bar{L}^{1,2}_t$ of `M.barL T t`. -/
noncomputable def LeaderFollowerModel.barL12 (M : LeaderFollowerModel dx du) (T t : ℕ) :
    Matrix du dx ℝ := (M.barL T t).toBlocks₁₂
lemma LeaderFollowerModel.barL12_def (M : LeaderFollowerModel dx du) (T t : ℕ) :
    M.barL12 T t = (M.barL T t).toBlocks₁₂ := rfl
/-- Bottom-left block $\bar{L}^{2,1}_t$ of `M.barL T t`. -/
noncomputable def LeaderFollowerModel.barL21 (M : LeaderFollowerModel dx du) (T t : ℕ) :
    Matrix du dx ℝ := (M.barL T t).toBlocks₂₁
lemma LeaderFollowerModel.barL21_def (M : LeaderFollowerModel dx du) (T t : ℕ) :
    M.barL21 T t = (M.barL T t).toBlocks₂₁ := rfl
/-- Bottom-right block $\bar{L}^{2,2}_t$ of `M.barL T t`. -/
noncomputable def LeaderFollowerModel.barL22 (M : LeaderFollowerModel dx du) (T t : ℕ) :
    Matrix du dx ℝ := (M.barL T t).toBlocks₂₂
lemma LeaderFollowerModel.barL22_def (M : LeaderFollowerModel dx du) (T t : ℕ) :
    M.barL22 T t = (M.barL T t).toBlocks₂₂ := rfl
/-- Block decomposition of `M.barL T t` into `barL11`, `barL12`, `barL21`, `barL22`. -/
theorem LeaderFollowerModel.barL_eq_fromBlocks (M : LeaderFollowerModel dx du) (T t : ℕ) :
    M.barL T t = Matrix.fromBlocks (M.barL11 T t) (M.barL12 T t) (M.barL21 T t) (M.barL22 T t) :=
  (Matrix.fromBlocks_toBlocks (M.barL T t)).symm

end RiccatiDefs
section OptimalTrajectories
variable {Ω dx du : Type*} [Fintype dx] [Fintype du] [DecidableEq du]

/-- Joint optimal mean-field-sharing state trajectory `(s^0_t, (s^i_t)_{i=1}^n)` starting at
$t = 1$ from `(prim.x0Init, prim.xInit)`. -/
noncomputable def optState (M : LeaderFollowerModel dx du) {n : ℕ}
    (prim : PrimitiveVars Ω dx n) (T : ℕ) : ℕ → Ω → (dx → ℝ) × (Fin n → dx → ℝ)
  | 0 => fun ω ↦ (prim.x0Init ω, fun i ↦ prim.xInit i ω)
  | 1 => fun ω ↦ (prim.x0Init ω, fun i ↦ prim.xInit i ω)
  | t + 2 => fun ω ↦
      let prev := optState M prim T (t + 1) ω
      let sBar := ensembleMean prev.2
      let v0t := M.barL11 T (t + 1) *ᵥ prev.1 + M.barL12 T (t + 1) *ᵥ sBar
      let vit := fun i ↦ M.breveL T (t + 1) *ᵥ prev.2 i + M.barL21 T (t + 1) *ᵥ prev.1 +
        (M.barL22 T (t + 1) - M.breveL T (t + 1)) *ᵥ sBar
      (M.a0 (t + 1) *ᵥ prev.1 + M.b0 (t + 1) *ᵥ v0t + M.d0 (t + 1) *ᵥ sBar +
          prim.w0 (t + 1) ω,
        fun i ↦ M.a (t + 1) *ᵥ prev.2 i + M.b (t + 1) *ᵥ vit i +
          M.d (t + 1) *ᵥ sBar + M.e (t + 1) *ᵥ prev.1 + prim.w (t + 1) i ω)

/-- Optimal mean-field-sharing leader state trajectory $s^0_t$. -/
noncomputable def optLeaderState (M : LeaderFollowerModel dx du) {n : ℕ}
    (prim : PrimitiveVars Ω dx n) (T t : ℕ) (ω : Ω) : dx → ℝ := (optState M prim T t ω).1
/-- Optimal mean-field-sharing follower state trajectory $s^i_t$. -/
noncomputable def optFollowerState (M : LeaderFollowerModel dx du) {n : ℕ}
    (prim : PrimitiveVars Ω dx n) (T t : ℕ) (i : Fin n) (ω : Ω) : dx → ℝ :=
  (optState M prim T t ω).2 i
/-- Optimal mean-field-sharing leader control action
$v^0_t = \bar{L}^{1,1}_t s^0_t + \bar{L}^{1,2}_t \bar{s}_t$. -/
noncomputable def optLeaderControl (M : LeaderFollowerModel dx du) {n : ℕ}
    (prim : PrimitiveVars Ω dx n) (T t : ℕ) (ω : Ω) : du → ℝ :=
  M.barL11 T t *ᵥ optLeaderState M prim T t ω +
    M.barL12 T t *ᵥ ensembleMean (fun i ↦ optFollowerState M prim T t i ω)
/-- Definitional formula for `optLeaderControl`. -/
lemma optLeaderControl_def (M : LeaderFollowerModel dx du) {n : ℕ}
    (prim : PrimitiveVars Ω dx n) (T t : ℕ) (ω : Ω) :
    optLeaderControl M prim T t ω = M.barL11 T t *ᵥ optLeaderState M prim T t ω +
      M.barL12 T t *ᵥ ensembleMean (fun i ↦ optFollowerState M prim T t i ω) := rfl
/-- Optimal mean-field-sharing follower control action
$v^i_t = \breve{L}_t s^i_t + \bar{L}^{2,1}_t s^0_t + (\bar{L}^{2,2}_t - \breve{L}_t) \bar{s}_t$. -/
noncomputable def optFollowerControl (M : LeaderFollowerModel dx du) {n : ℕ}
    (prim : PrimitiveVars Ω dx n) (T t : ℕ) (i : Fin n) (ω : Ω) : du → ℝ :=
  M.breveL T t *ᵥ optFollowerState M prim T t i ω + M.barL21 T t *ᵥ optLeaderState M prim T t ω +
    (M.barL22 T t - M.breveL T t) *ᵥ ensembleMean (fun j ↦ optFollowerState M prim T t j ω)
/-- Definitional formula for `optFollowerControl`. -/
lemma optFollowerControl_def (M : LeaderFollowerModel dx du) {n : ℕ}
    (prim : PrimitiveVars Ω dx n) (T t : ℕ) (i : Fin n) (ω : Ω) :
    optFollowerControl M prim T t i ω = M.breveL T t *ᵥ optFollowerState M prim T t i ω +
      M.barL21 T t *ᵥ optLeaderState M prim T t ω +
      (M.barL22 T t - M.breveL T t) *ᵥ
        ensembleMean (fun j ↦ optFollowerState M prim T t j ω) := rfl

/-- Initial optimal leader state at `t = 1`. -/
@[simp, grind =] lemma optLeaderState_one (M : LeaderFollowerModel dx du) {n : ℕ}
    (prim : PrimitiveVars Ω dx n) (T : ℕ) (ω : Ω) : optLeaderState M prim T 1 ω = prim.x0Init ω :=
  rfl
/-- Initial optimal follower state at `t = 1`. -/
@[simp, grind =] lemma optFollowerState_one (M : LeaderFollowerModel dx du) {n : ℕ}
    (prim : PrimitiveVars Ω dx n) (T : ℕ) (i : Fin n) (ω : Ω) :
    optFollowerState M prim T 1 i ω = prim.xInit i ω := rfl
/-- One-step transition of `optLeaderState` for `1 ≤ t`. -/
@[simp, grind =] lemma optLeaderState_succ (M : LeaderFollowerModel dx du) {n : ℕ}
    (prim : PrimitiveVars Ω dx n) (T : ℕ) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    optLeaderState M prim T (t + 1) ω =
      M.a0 t *ᵥ optLeaderState M prim T t ω + M.b0 t *ᵥ optLeaderControl M prim T t ω +
        M.d0 t *ᵥ ensembleMean (fun i ↦ optFollowerState M prim T t i ω) + prim.w0 t ω := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht; rfl
/-- One-step transition of `optFollowerState` for `1 ≤ t`. -/
@[simp, grind =] lemma optFollowerState_succ (M : LeaderFollowerModel dx du) {n : ℕ}
    (prim : PrimitiveVars Ω dx n) (T : ℕ) {t : ℕ} (ht : 1 ≤ t) (i : Fin n) (ω : Ω) :
    optFollowerState M prim T (t + 1) i ω =
      M.a t *ᵥ optFollowerState M prim T t i ω + M.b t *ᵥ optFollowerControl M prim T t i ω +
        M.d t *ᵥ ensembleMean (fun j ↦ optFollowerState M prim T t j ω) +
        M.e t *ᵥ optLeaderState M prim T t ω + prim.w t i ω := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht; rfl

/-- `optLeaderState` equals `leaderRollout` driven by `(optLeaderControl, optFollowerControl)`. -/
theorem optLeaderState_eq_leaderRollout (M : LeaderFollowerModel dx du) {n : ℕ}
    (prim : PrimitiveVars Ω dx n) (T t : ℕ) (ω : Ω) : optLeaderState M prim T t ω =
      leaderRollout M prim (optLeaderControl M prim T) (optFollowerControl M prim T) t ω :=
  congrArg Prod.fst <| state_eq_sysRollout_of_step M prim _ _ (optState M prim T) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ hs ω ↦ Prod.ext (optLeaderState_succ M prim T hs ω)
      (funext fun j ↦ optFollowerState_succ M prim T hs j ω)) t ω
/-- `optFollowerState` equals `followerRollout` driven by optimal controls. -/
theorem optFollowerState_eq_followerRollout (M : LeaderFollowerModel dx du) {n : ℕ}
    (prim : PrimitiveVars Ω dx n) (T t : ℕ) (i : Fin n) (ω : Ω) : optFollowerState M prim T t i ω =
      followerRollout M prim (optLeaderControl M prim T) (optFollowerControl M prim T) t i ω :=
  congrFun (congrArg Prod.snd <| state_eq_sysRollout_of_step M prim _ _ (optState M prim T)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ hs ω ↦ Prod.ext (optLeaderState_succ M prim T hs ω)
      (funext fun j ↦ optFollowerState_succ M prim T hs j ω)) t ω) i
/-- Optimal mean-field-sharing finite-horizon team cost $J_T^*$. -/
noncomputable def optimalTeamCost [MeasurableSpace Ω] (P : Measure Ω)
    (M : LeaderFollowerModel dx du) {n : ℕ} (prim : PrimitiveVars Ω dx n) (T : ℕ) : ℝ :=
  processTeamCost P M prim T (optLeaderControl M prim T) (optFollowerControl M prim T)
/-- Definitional formula for `optimalTeamCost`. -/
lemma optimalTeamCost_def [MeasurableSpace Ω] (P : Measure Ω) (M : LeaderFollowerModel dx du)
    {n : ℕ} (prim : PrimitiveVars Ω dx n) (T : ℕ) : optimalTeamCost P M prim T =
      processTeamCost P M prim T (optLeaderControl M prim T) (optFollowerControl M prim T) := rfl
end OptimalTrajectories
section ProposedStrategy

variable {Ω dx du : Type*} [Fintype dx] [Fintype du] [DecidableEq du]

/-- Causal computation of the mean-field approximation process $z_t$ from the leader state history
`(x^0_1, ..., x^0_t) : Fin t → dx → ℝ`, initialized at $z_1 = \mu_x$ (and $\mu_x$ at `t = 0`). -/
noncomputable def approxZFromHist (M : LeaderFollowerModel dx du) (T : ℕ) (μx : dx → ℝ) :
    (t : ℕ) → (Fin t → dx → ℝ) → (dx → ℝ)
  | 0, _ => μx
  | 1, _ => μx
  | t + 2, hist =>
      (M.a (t + 1) + M.b (t + 1) * M.barL22 T (t + 1) + M.d (t + 1)) *ᵥ
          approxZFromHist M T μx (t + 1) (fun s : Fin (t + 1) ↦ hist s.castSucc) +
        (M.b (t + 1) * M.barL21 T (t + 1) + M.e (t + 1)) *ᵥ
          hist ⟨t, Nat.lt_succ_of_lt (Nat.lt_succ_self t)⟩

/-- Base evaluation `approxZFromHist M T μx 1 hist = μx`. -/
@[simp, grind =] lemma approxZFromHist_one (M : LeaderFollowerModel dx du) (T : ℕ) (μx : dx → ℝ)
    (hist : Fin 1 → dx → ℝ) : approxZFromHist M T μx 1 hist = μx := rfl
/-- Step evaluation of `approxZFromHist` at `t + 1` for `1 ≤ t`. -/
@[simp, grind =] lemma approxZFromHist_succ (M : LeaderFollowerModel dx du) (T : ℕ) (μx : dx → ℝ)
    {t : ℕ} (ht : 1 ≤ t) (hist : Fin (t + 1) → dx → ℝ) :
    approxZFromHist M T μx (t + 1) hist =
      (M.a t + M.b t * M.barL22 T t + M.d t) *ᵥ
          approxZFromHist M T μx t (fun s : Fin t ↦ hist s.castSucc) +
        (M.b t * M.barL21 T t + M.e t) *ᵥ hist ⟨t - 1, Nat.sub_lt_succ t 1⟩ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht; rw [approxZFromHist.eq_3]; rfl

/-- Proposed decentralized strategy substituting the causal estimate $z_t$ for $\bar{x}_t$. -/
noncomputable def proposedStrategy (M : LeaderFollowerModel dx du) (T n : ℕ) (μx : dx → ℝ) :
    DecentralizedStrategy dx du n where
  g0 t hist := if h : 0 < t then M.barL11 T t *ᵥ hist ⟨t - 1, Nat.sub_lt h Nat.zero_lt_one⟩ +
    M.barL12 T t *ᵥ approxZFromHist M T μx t hist else 0
  gi _ t xi hist := if h : 0 < t then M.breveL T t *ᵥ xi +
    M.barL21 T t *ᵥ hist ⟨t - 1, Nat.sub_lt h Nat.zero_lt_one⟩ +
    (M.barL22 T t - M.breveL T t) *ᵥ approxZFromHist M T μx t hist else 0
/-- Evaluation of `(proposedStrategy M T n μx).g0` for `1 ≤ t`. -/
@[simp, grind =] lemma proposedStrategy_g0 (M : LeaderFollowerModel dx du) (T n : ℕ) (μx : dx → ℝ)
    {t : ℕ} (ht : 1 ≤ t) (hist : Fin t → dx → ℝ) : (proposedStrategy M T n μx).g0 t hist =
      M.barL11 T t *ᵥ hist ⟨t - 1, Nat.sub_lt ht Nat.zero_lt_one⟩ +
        M.barL12 T t *ᵥ approxZFromHist M T μx t hist := by
  have hpos : 0 < t := ht; simp [proposedStrategy, hpos]
/-- Evaluation of `(proposedStrategy M T n μx).gi` for `1 ≤ t`. -/
@[simp, grind =] lemma proposedStrategy_gi (M : LeaderFollowerModel dx du) (T n : ℕ) (μx : dx → ℝ)
    (i : Fin n) {t : ℕ} (ht : 1 ≤ t) (xi : dx → ℝ) (hist : Fin t → dx → ℝ) :
    (proposedStrategy M T n μx).gi i t xi hist =
      M.breveL T t *ᵥ xi + M.barL21 T t *ᵥ hist ⟨t - 1, Nat.sub_lt ht Nat.zero_lt_one⟩ +
        (M.barL22 T t - M.breveL T t) *ᵥ approxZFromHist M T μx t hist := by
  have hpos : 0 < t := ht; simp [proposedStrategy, hpos]

/-- Closed-loop leader state trajectory $x^0_t$ under the proposed strategy. -/
noncomputable def propLeaderState (M : LeaderFollowerModel dx du) {n : ℕ}
    (prim : PrimitiveVars Ω dx n) (T : ℕ) (μx : dx → ℝ) (t : ℕ) (ω : Ω) : dx → ℝ :=
  closedLoopLeaderState M prim (proposedStrategy M T n μx) t ω
lemma propLeaderState_def (M : LeaderFollowerModel dx du) {n : ℕ} (prim : PrimitiveVars Ω dx n)
    (T : ℕ) (μx : dx → ℝ) (t : ℕ) (ω : Ω) :
    propLeaderState M prim T μx t ω =
      closedLoopLeaderState M prim (proposedStrategy M T n μx) t ω := rfl
/-- Closed-loop follower state trajectory $x^i_t$ under the proposed strategy. -/
noncomputable def propFollowerState (M : LeaderFollowerModel dx du) {n : ℕ}
    (prim : PrimitiveVars Ω dx n) (T : ℕ) (μx : dx → ℝ) (t : ℕ) (i : Fin n) (ω : Ω) :
    dx → ℝ := closedLoopFollowerState M prim (proposedStrategy M T n μx) t i ω
lemma propFollowerState_def (M : LeaderFollowerModel dx du) {n : ℕ} (prim : PrimitiveVars Ω dx n)
    (T : ℕ) (μx : dx → ℝ) (t : ℕ) (i : Fin n) (ω : Ω) :
    propFollowerState M prim T μx t i ω =
      closedLoopFollowerState M prim (proposedStrategy M T n μx) t i ω := rfl
/-- Closed-loop leader control $u^0_t$ under the proposed strategy. -/
noncomputable def propLeaderControl (M : LeaderFollowerModel dx du) {n : ℕ}
    (prim : PrimitiveVars Ω dx n) (T : ℕ) (μx : dx → ℝ) (t : ℕ) (ω : Ω) : du → ℝ :=
  closedLoopLeaderControl M prim (proposedStrategy M T n μx) t ω
lemma propLeaderControl_def (M : LeaderFollowerModel dx du) {n : ℕ} (prim : PrimitiveVars Ω dx n)
    (T : ℕ) (μx : dx → ℝ) (t : ℕ) (ω : Ω) :
    propLeaderControl M prim T μx t ω =
      closedLoopLeaderControl M prim (proposedStrategy M T n μx) t ω := rfl
/-- Closed-loop follower control $u^i_t$ under the proposed strategy. -/
noncomputable def propFollowerControl (M : LeaderFollowerModel dx du) {n : ℕ}
    (prim : PrimitiveVars Ω dx n) (T : ℕ) (μx : dx → ℝ) (t : ℕ) (i : Fin n) (ω : Ω) :
    du → ℝ := closedLoopFollowerControl M prim (proposedStrategy M T n μx) t i ω
lemma propFollowerControl_def (M : LeaderFollowerModel dx du) {n : ℕ} (prim : PrimitiveVars Ω dx n)
    (T : ℕ) (μx : dx → ℝ) (t : ℕ) (i : Fin n) (ω : Ω) :
    propFollowerControl M prim T μx t i ω =
      closedLoopFollowerControl M prim (proposedStrategy M T n μx) t i ω := rfl
/-- Mean-field approximation stochastic process $z_t(\omega)$ along the proposed trajectory. -/
noncomputable def approxZ (M : LeaderFollowerModel dx du) {n : ℕ} (prim : PrimitiveVars Ω dx n)
    (T : ℕ) (μx : dx → ℝ) (t : ℕ) (ω : Ω) : dx → ℝ :=
  approxZFromHist M T μx t (fun s : Fin t ↦ propLeaderState M prim T μx (s.1 + 1) ω)
/-- Definitional formula for `approxZ`. -/
lemma approxZ_def (M : LeaderFollowerModel dx du) {n : ℕ} (prim : PrimitiveVars Ω dx n)
    (T : ℕ) (μx : dx → ℝ) (t : ℕ) (ω : Ω) : approxZ M prim T μx t ω =
      approxZFromHist M T μx t (fun s : Fin t ↦ propLeaderState M prim T μx (s.1 + 1) ω) := rfl

/-- Initial value of `propLeaderState` at `t = 1`. -/
@[simp, grind =] lemma propLeaderState_one (M : LeaderFollowerModel dx du) {n : ℕ}
    (prim : PrimitiveVars Ω dx n) (T : ℕ) (μx : dx → ℝ) (ω : Ω) :
    propLeaderState M prim T μx 1 ω = prim.x0Init ω :=
  closedLoopLeaderState_one M prim (proposedStrategy M T n μx) ω
/-- Initial value of `propFollowerState` at `t = 1`. -/
@[simp, grind =] lemma propFollowerState_one (M : LeaderFollowerModel dx du) {n : ℕ}
    (prim : PrimitiveVars Ω dx n) (T : ℕ) (μx : dx → ℝ) (i : Fin n) (ω : Ω) :
    propFollowerState M prim T μx 1 i ω = prim.xInit i ω :=
  closedLoopFollowerState_one M prim (proposedStrategy M T n μx) i ω
/-- One-step transition of `propLeaderState` for `1 ≤ t`. -/
@[simp, grind =] lemma propLeaderState_succ (M : LeaderFollowerModel dx du) {n : ℕ}
    (prim : PrimitiveVars Ω dx n) (T : ℕ) (μx : dx → ℝ) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    propLeaderState M prim T μx (t + 1) ω =
      M.a0 t *ᵥ propLeaderState M prim T μx t ω + M.b0 t *ᵥ propLeaderControl M prim T μx t ω +
        M.d0 t *ᵥ ensembleMean (fun i ↦ propFollowerState M prim T μx t i ω) + prim.w0 t ω :=
  closedLoopLeaderState_succ M prim (proposedStrategy M T n μx) ht ω
/-- One-step transition of `propFollowerState` for `1 ≤ t`. -/
@[simp, grind =] lemma propFollowerState_succ (M : LeaderFollowerModel dx du) {n : ℕ}
    (prim : PrimitiveVars Ω dx n) (T : ℕ) (μx : dx → ℝ) {t : ℕ} (ht : 1 ≤ t) (i : Fin n)
    (ω : Ω) : propFollowerState M prim T μx (t + 1) i ω =
      M.a t *ᵥ propFollowerState M prim T μx t i ω +
        M.b t *ᵥ propFollowerControl M prim T μx t i ω +
        M.d t *ᵥ ensembleMean (fun j ↦ propFollowerState M prim T μx t j ω) +
        M.e t *ᵥ propLeaderState M prim T μx t ω + prim.w t i ω :=
  closedLoopFollowerState_succ M prim (proposedStrategy M T n μx) ht i ω
/-- Initial value $z_1(\omega) = \mu_x$. -/
@[simp, grind =] lemma approxZ_one (M : LeaderFollowerModel dx du) {n : ℕ}
    (prim : PrimitiveVars Ω dx n) (T : ℕ) (μx : dx → ℝ) (ω : Ω) :
    approxZ M prim T μx 1 ω = μx := rfl
/-- One-step recursion for $z_{t+1}$ for `1 ≤ t`. -/
@[simp, grind =] lemma approxZ_succ (M : LeaderFollowerModel dx du) {n : ℕ}
    (prim : PrimitiveVars Ω dx n) (T : ℕ) (μx : dx → ℝ) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    approxZ M prim T μx (t + 1) ω =
      (M.a t + M.b t * M.barL22 T t + M.d t) *ᵥ approxZ M prim T μx t ω +
        (M.b t * M.barL21 T t + M.e t) *ᵥ propLeaderState M prim T μx t ω := by
  rw [approxZ_def, approxZFromHist_succ M T μx ht]
  have hcast : (fun s : Fin t ↦ propLeaderState M prim T μx ((s.castSucc).1 + 1) ω) =
      fun s : Fin t ↦ propLeaderState M prim T μx (s.1 + 1) ω := by
    funext s; simp [Fin.val_castSucc]
  simp only [hcast, Nat.sub_add_cancel ht]; rfl

/-- Evaluation of the proposed leader control $u^0_t = \bar{L}^{1,1}_t x^0_t + \bar{L}^{1,2}_t z_t$
for `1 ≤ t`. -/
@[simp, grind =] lemma propLeaderControl_apply (M : LeaderFollowerModel dx du) {n : ℕ}
    (prim : PrimitiveVars Ω dx n) (T : ℕ) (μx : dx → ℝ) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    propLeaderControl M prim T μx t ω = M.barL11 T t *ᵥ propLeaderState M prim T μx t ω +
      M.barL12 T t *ᵥ approxZ M prim T μx t ω := by
  rw [propLeaderControl, closedLoopLeaderControl_def, proposedStrategy_g0 M T n μx ht]
  simp only [Nat.sub_add_cancel ht]; rfl

/-- Evaluation of the proposed follower control
$u^i_t = \breve{L}_t x^i_t + \bar{L}^{2,1}_t x^0_t + (\bar{L}^{2,2}_t - \breve{L}_t) z_t$ for
`1 ≤ t`. -/
@[simp, grind =] lemma propFollowerControl_apply (M : LeaderFollowerModel dx du) {n : ℕ}
    (prim : PrimitiveVars Ω dx n) (T : ℕ) (μx : dx → ℝ) {t : ℕ} (ht : 1 ≤ t) (i : Fin n)
    (ω : Ω) :
    propFollowerControl M prim T μx t i ω = M.breveL T t *ᵥ propFollowerState M prim T μx t i ω +
      M.barL21 T t *ᵥ propLeaderState M prim T μx t ω +
      (M.barL22 T t - M.breveL T t) *ᵥ approxZ M prim T μx t ω := by
  rw [propFollowerControl, closedLoopFollowerControl_def, proposedStrategy_gi M T n μx i ht]
  simp only [Nat.sub_add_cancel ht]; rfl

end ProposedStrategy
/-! ### Section 2: Relative errors, centered deviations, error matrices, and error dynamics -/
section ErrorDynamicsAndCenteredDeviations
variable {Ω dx du : Type*}

/-- Leader state tracking error $e^0_t := s^0_t - x^0_t$. -/
noncomputable def errLeader [Fintype dx] [Fintype du] [DecidableEq du]
    (M : LeaderFollowerModel dx du) {n : ℕ} (prim : PrimitiveVars Ω dx n) (T : ℕ) (μx : dx → ℝ)
    (t : ℕ) (ω : Ω) : dx → ℝ := optLeaderState M prim T t ω - propLeaderState M prim T μx t ω
/-- Definitional formula for `errLeader`. -/
lemma errLeader_def [Fintype dx] [Fintype du] [DecidableEq du] (M : LeaderFollowerModel dx du)
    {n : ℕ} (prim : PrimitiveVars Ω dx n) (T : ℕ) (μx : dx → ℝ) (t : ℕ) (ω : Ω) :
    errLeader M prim T μx t ω =
      optLeaderState M prim T t ω - propLeaderState M prim T μx t ω := rfl
/-- Optimal mean-field tracking error $e_t := \bar{s}_t - z_t$. -/
noncomputable def errOptMean [Fintype dx] [Fintype du] [DecidableEq du]
    (M : LeaderFollowerModel dx du) {n : ℕ} (prim : PrimitiveVars Ω dx n) (T : ℕ) (μx : dx → ℝ)
    (t : ℕ) (ω : Ω) : dx → ℝ :=
  ensembleMean (fun i ↦ optFollowerState M prim T t i ω) - approxZ M prim T μx t ω
/-- Definitional formula for `errOptMean`. -/
lemma errOptMean_def [Fintype dx] [Fintype du] [DecidableEq du] (M : LeaderFollowerModel dx du)
    {n : ℕ} (prim : PrimitiveVars Ω dx n) (T : ℕ) (μx : dx → ℝ) (t : ℕ) (ω : Ω) :
    errOptMean M prim T μx t ω =
      ensembleMean (fun i ↦ optFollowerState M prim T t i ω) - approxZ M prim T μx t ω := rfl
/-- Proposed mean-field tracking error $\zeta_t := \bar{x}_t - z_t$. -/
noncomputable def errPropMean [Fintype dx] [Fintype du] [DecidableEq du]
    (M : LeaderFollowerModel dx du) {n : ℕ} (prim : PrimitiveVars Ω dx n) (T : ℕ) (μx : dx → ℝ)
    (t : ℕ) (ω : Ω) : dx → ℝ :=
  ensembleMean (fun i ↦ propFollowerState M prim T μx t i ω) - approxZ M prim T μx t ω
/-- Definitional formula for `errPropMean`. -/
lemma errPropMean_def [Fintype dx] [Fintype du] [DecidableEq du] (M : LeaderFollowerModel dx du)
    {n : ℕ} (prim : PrimitiveVars Ω dx n) (T : ℕ) (μx : dx → ℝ) (t : ℕ) (ω : Ω) :
    errPropMean M prim T μx t ω =
      ensembleMean (fun i ↦ propFollowerState M prim T μx t i ω) - approxZ M prim T μx t ω := rfl
/-- Stacked relative error vector $[e^0_t, e_t, \zeta_t]^\top$ on `(dx ⊕ dx) ⊕ dx`. -/
noncomputable def errVec [Fintype dx] [Fintype du] [DecidableEq du]
    (M : LeaderFollowerModel dx du) {n : ℕ} (prim : PrimitiveVars Ω dx n) (T : ℕ) (μx : dx → ℝ)
    (t : ℕ) (ω : Ω) : (dx ⊕ dx) ⊕ dx → ℝ :=
  Sum.elim (Sum.elim (errLeader M prim T μx t ω) (errOptMean M prim T μx t ω))
    (errPropMean M prim T μx t ω)
/-- Definitional formula for `errVec`. -/
lemma errVec_def [Fintype dx] [Fintype du] [DecidableEq du] (M : LeaderFollowerModel dx du)
    {n : ℕ} (prim : PrimitiveVars Ω dx n) (T : ℕ) (μx : dx → ℝ) (t : ℕ) (ω : Ω) :
    errVec M prim T μx t ω = Sum.elim (Sum.elim (errLeader M prim T μx t ω)
      (errOptMean M prim T μx t ω)) (errPropMean M prim T μx t ω) := rfl
/-- Stacked noise vector $[0, \bar{w}_t, \bar{w}_t]^\top$ driving the relative error dynamics. -/
noncomputable def errNoise {n : ℕ} (prim : PrimitiveVars Ω dx n) (t : ℕ) (ω : Ω) :
    (dx ⊕ dx) ⊕ dx → ℝ :=
  Sum.elim (Sum.elim (0 : dx → ℝ) (ensembleMean (fun i ↦ prim.w t i ω)))
    (ensembleMean (fun i ↦ prim.w t i ω))
/-- Definitional formula for `errNoise`. -/
lemma errNoise_def {n : ℕ} (prim : PrimitiveVars Ω dx n) (t : ℕ) (ω : Ω) :
    errNoise prim t ω = Sum.elim (Sum.elim (0 : dx → ℝ) (ensembleMean (fun i ↦ prim.w t i ω)))
      (ensembleMean (fun i ↦ prim.w t i ω)) := rfl

section BreveAndMatrices

variable [Fintype dx] [Fintype du] [DecidableEq du]

/-- Centered follower state under the proposed strategy: $\breve{x}^i_t := x^i_t - \bar{x}_t$. -/
noncomputable def breveX (M : LeaderFollowerModel dx du) {n : ℕ} (prim : PrimitiveVars Ω dx n)
    (T : ℕ) (μx : dx → ℝ) (t : ℕ) (i : Fin n) (ω : Ω) : dx → ℝ :=
  propFollowerState M prim T μx t i ω - ensembleMean (fun j ↦ propFollowerState M prim T μx t j ω)
/-- Definitional formula for `breveX`. -/
lemma breveX_def (M : LeaderFollowerModel dx du) {n : ℕ} (prim : PrimitiveVars Ω dx n)
    (T : ℕ) (μx : dx → ℝ) (t : ℕ) (i : Fin n) (ω : Ω) :
    breveX M prim T μx t i ω = propFollowerState M prim T μx t i ω -
      ensembleMean (fun j ↦ propFollowerState M prim T μx t j ω) := rfl
/-- Centered follower control under the proposed strategy: $\breve{u}^i_t := u^i_t - \bar{u}_t$. -/
noncomputable def breveU (M : LeaderFollowerModel dx du) {n : ℕ} (prim : PrimitiveVars Ω dx n)
    (T : ℕ) (μx : dx → ℝ) (t : ℕ) (i : Fin n) (ω : Ω) : du → ℝ :=
  propFollowerControl M prim T μx t i ω -
    ensembleMean (fun j ↦ propFollowerControl M prim T μx t j ω)
/-- Definitional formula for `breveU`. -/
lemma breveU_def (M : LeaderFollowerModel dx du) {n : ℕ} (prim : PrimitiveVars Ω dx n)
    (T : ℕ) (μx : dx → ℝ) (t : ℕ) (i : Fin n) (ω : Ω) :
    breveU M prim T μx t i ω = propFollowerControl M prim T μx t i ω -
      ensembleMean (fun j ↦ propFollowerControl M prim T μx t j ω) := rfl
/-- Centered follower state under the optimal strategy: $\breve{s}^i_t := s^i_t - \bar{s}_t$. -/
noncomputable def breveS (M : LeaderFollowerModel dx du) {n : ℕ} (prim : PrimitiveVars Ω dx n)
    (T t : ℕ) (i : Fin n) (ω : Ω) : dx → ℝ :=
  optFollowerState M prim T t i ω - ensembleMean (fun j ↦ optFollowerState M prim T t j ω)
/-- Definitional formula for `breveS`. -/
lemma breveS_def (M : LeaderFollowerModel dx du) {n : ℕ} (prim : PrimitiveVars Ω dx n)
    (T t : ℕ) (i : Fin n) (ω : Ω) : breveS M prim T t i ω =
      optFollowerState M prim T t i ω - ensembleMean (fun j ↦ optFollowerState M prim T t j ω) :=
  rfl
/-- Centered follower control under the optimal strategy: $\breve{v}^i_t := v^i_t - \bar{v}_t$. -/
noncomputable def breveV (M : LeaderFollowerModel dx du) {n : ℕ} (prim : PrimitiveVars Ω dx n)
    (T t : ℕ) (i : Fin n) (ω : Ω) : du → ℝ :=
  optFollowerControl M prim T t i ω - ensembleMean (fun j ↦ optFollowerControl M prim T t j ω)
/-- Definitional formula for `breveV`. -/
lemma breveV_def (M : LeaderFollowerModel dx du) {n : ℕ} (prim : PrimitiveVars Ω dx n)
    (T t : ℕ) (i : Fin n) (ω : Ω) : breveV M prim T t i ω = optFollowerControl M prim T t i ω -
      ensembleMean (fun j ↦ optFollowerControl M prim T t j ω) := rfl

/-- Closed-loop error transition matrix $\tilde{A}_t$ on `(dx ⊕ dx) ⊕ dx`. -/
noncomputable def LeaderFollowerModel.tildeA (M : LeaderFollowerModel dx du) (T t : ℕ) :
    Matrix ((dx ⊕ dx) ⊕ dx) ((dx ⊕ dx) ⊕ dx) ℝ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks (M.a0 t + M.b0 t * M.barL11 T t) (M.b0 t * M.barL12 T t + M.d0 t)
      (M.b t * M.barL21 T t + M.e t) (M.a t + M.b t * M.barL22 T t + M.d t))
    (Matrix.of fun r c ↦ match r with | Sum.inl i => (-M.d0 t) i c | Sum.inr _ => 0)
    0 (M.a t + M.b t * M.breveL T t + M.d t)
/-- Definitional formula for `LeaderFollowerModel.tildeA`. -/
lemma LeaderFollowerModel.tildeA_def (M : LeaderFollowerModel dx du) (T t : ℕ) :
    M.tildeA T t = Matrix.fromBlocks
      (Matrix.fromBlocks (M.a0 t + M.b0 t * M.barL11 T t) (M.b0 t * M.barL12 T t + M.d0 t)
        (M.b t * M.barL21 T t + M.e t) (M.a t + M.b t * M.barL22 T t + M.d t))
      (Matrix.of fun r c ↦ match r with | Sum.inl i => (-M.d0 t) i c | Sum.inr _ => 0)
      0 (M.a t + M.b t * M.breveL T t + M.d t) := rfl

/-- Error quadratic cost matrix $\tilde{Q}_t$ on `(dx ⊕ dx) ⊕ dx`. -/
noncomputable def LeaderFollowerModel.tildeQ (M : LeaderFollowerModel dx du) (T t : ℕ) :
    Matrix ((dx ⊕ dx) ⊕ dx) ((dx ⊕ dx) ⊕ dx) ℝ :=
  Matrix.fromBlocks (-M.barQ t - (M.barL T t)ᵀ * M.barR t * M.barL T t) 0 0
    (M.q t + M.p t + M.f t + (M.breveL T t)ᵀ * M.r t * M.breveL T t)
/-- Definitional formula for `LeaderFollowerModel.tildeQ`. -/
lemma LeaderFollowerModel.tildeQ_def (M : LeaderFollowerModel dx du) (T t : ℕ) :
    M.tildeQ T t = Matrix.fromBlocks (-M.barQ t - (M.barL T t)ᵀ * M.barR t * M.barL T t) 0 0
      (M.q t + M.p t + M.f t + (M.breveL T t)ᵀ * M.r t * M.breveL T t) := rfl

/-- Backward Lyapunov value-iteration matrix $\tilde{M}_t$ ($\tilde{M}_t = \tilde{Q}_T$ for
$t \ge T$). -/
noncomputable def LeaderFollowerModel.tildeM (M : LeaderFollowerModel dx du) (T t : ℕ) :
    Matrix ((dx ⊕ dx) ⊕ dx) ((dx ⊕ dx) ⊕ dx) ℝ :=
  if _ : t < T then (M.tildeA T t)ᵀ * M.tildeM T (t + 1) * M.tildeA T t + M.tildeQ T t
  else M.tildeQ T T
termination_by T - t
/-- Definitional piecewise formula for `LeaderFollowerModel.tildeM`. -/
lemma LeaderFollowerModel.tildeM_def (M : LeaderFollowerModel dx du) (T t : ℕ) :
    M.tildeM T t = if t < T then
      (M.tildeA T t)ᵀ * M.tildeM T (t + 1) * M.tildeA T t + M.tildeQ T t else M.tildeQ T T := by
  rw [LeaderFollowerModel.tildeM]; split_ifs <;> rfl
/-- Terminal boundary condition `M.tildeM T T = M.tildeQ T T`. -/
@[simp, grind =] lemma LeaderFollowerModel.tildeM_T (M : LeaderFollowerModel dx du) (T : ℕ) :
    M.tildeM T T = M.tildeQ T T := by rw [LeaderFollowerModel.tildeM_def]; simp
/-- One-step backward Lyapunov recursion for `M.tildeM T t` when `t < T`. -/
lemma LeaderFollowerModel.tildeM_of_lt (M : LeaderFollowerModel dx du) {T t : ℕ} (ht : t < T) :
    M.tildeM T t = (M.tildeA T t)ᵀ * M.tildeM T (t + 1) * M.tildeA T t + M.tildeQ T t := by
  rw [LeaderFollowerModel.tildeM_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd ht h

/-- Gain-discrepancy column block $[-\bar{L}^{1,2}_t; \breve{L}_t - \bar{L}^{2,2}_t]$ mapping
`dx` into `du ⊕ du`. -/
noncomputable def LeaderFollowerModel.hatGainDiff (M : LeaderFollowerModel dx du) (T t : ℕ) :
    Matrix (du ⊕ du) dx ℝ :=
  Matrix.of fun r c ↦ match r with
    | Sum.inl j => -M.barL12 T t j c
    | Sum.inr j => (M.breveL T t - M.barL22 T t) j c
/-- Definitional formula for `LeaderFollowerModel.hatGainDiff`. -/
lemma LeaderFollowerModel.hatGainDiff_def (M : LeaderFollowerModel dx du) (T t : ℕ) :
    M.hatGainDiff T t = Matrix.of fun r c ↦ match r with
      | Sum.inl j => -M.barL12 T t j c
      | Sum.inr j => (M.breveL T t - M.barL22 T t) j c := rfl
/-- Action of `M.hatGainDiff T t` on a state vector `v : dx → ℝ`. -/
theorem LeaderFollowerModel.hatGainDiff_mulVec (M : LeaderFollowerModel dx du) (T t : ℕ)
    (v : dx → ℝ) : M.hatGainDiff T t *ᵥ v =
      Sum.elim (-(M.barL12 T t *ᵥ v)) ((M.breveL T t - M.barL22 T t) *ᵥ v) := by
  ext (j | j) <;> simp [LeaderFollowerModel.hatGainDiff, Matrix.mulVec, dotProduct]

/-- Exact single-step Hessian discrepancy matrix $\hat{Q}_t$ on `dx`. -/
noncomputable def LeaderFollowerModel.hatQ (M : LeaderFollowerModel dx du) (T t : ℕ) :
    Matrix dx dx ℝ :=
  (M.hatGainDiff T t)ᵀ * Matrix.lqrControlHessian (M.barB t) (M.barR t) (M.barM T (t + 1)) *
    M.hatGainDiff T t
/-- Definitional formula for `LeaderFollowerModel.hatQ`. -/
lemma LeaderFollowerModel.hatQ_def (M : LeaderFollowerModel dx du) (T t : ℕ) :
    M.hatQ T t = (M.hatGainDiff T t)ᵀ *
      Matrix.lqrControlHessian (M.barB t) (M.barR t) (M.barM T (t + 1)) * M.hatGainDiff T t := rfl

/-- Exact backward discrepancy value matrix $\hat{M}_t$ on `dx` ($\hat{M}_t = \hat{Q}_T$ for
$t \ge T$). -/
noncomputable def LeaderFollowerModel.hatM (M : LeaderFollowerModel dx du) (T t : ℕ) :
    Matrix dx dx ℝ :=
  if _ : t < T then
    (M.a t + M.b t * M.breveL T t + M.d t)ᵀ * M.hatM T (t + 1) *
        (M.a t + M.b t * M.breveL T t + M.d t) + M.hatQ T t
  else M.hatQ T T
termination_by T - t
/-- Definitional piecewise formula for `LeaderFollowerModel.hatM`. -/
lemma LeaderFollowerModel.hatM_def (M : LeaderFollowerModel dx du) (T t : ℕ) :
    M.hatM T t = if t < T then (M.a t + M.b t * M.breveL T t + M.d t)ᵀ * M.hatM T (t + 1) *
      (M.a t + M.b t * M.breveL T t + M.d t) + M.hatQ T t else M.hatQ T T := by
  rw [LeaderFollowerModel.hatM]; split_ifs <;> rfl
/-- Terminal boundary condition `M.hatM T T = M.hatQ T T`. -/
@[simp, grind =] lemma LeaderFollowerModel.hatM_T (M : LeaderFollowerModel dx du) (T : ℕ) :
    M.hatM T T = M.hatQ T T := by rw [LeaderFollowerModel.hatM_def]; simp
/-- One-step backward recursion for `M.hatM T t` when `t < T`. -/
lemma LeaderFollowerModel.hatM_of_lt (M : LeaderFollowerModel dx du) {T t : ℕ} (ht : t < T) :
    M.hatM T t = (M.a t + M.b t * M.breveL T t + M.d t)ᵀ * M.hatM T (t + 1) *
      (M.a t + M.b t * M.breveL T t + M.d t) + M.hatQ T t := by
  rw [LeaderFollowerModel.hatM_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd ht h

section EnsembleHelpers

private lemma ensembleMean_add {ι : Type*} {n : ℕ} (x y : Fin n → ι → ℝ) :
    ensembleMean (fun i ↦ x i + y i) = ensembleMean x + ensembleMean y := by
  ext k; simp [ensembleMean_apply, Finset.sum_add_distrib, mul_add]

private lemma ensembleMean_const {ι : Type*} {n : ℕ} (hn : 0 < n) (c : ι → ℝ) :
    ensembleMean (fun _ : Fin n ↦ c) = c := by
  have hnNe : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  ext k; simp only [ensembleMean_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hnNe, one_mul]

private lemma ensembleMean_mulVec {ι κ : Type*} [Fintype ι] {n : ℕ} (A : Matrix κ ι ℝ)
    (x : Fin n → ι → ℝ) : ensembleMean (fun i ↦ A *ᵥ x i) = A *ᵥ ensembleMean x := by
  ext r; simp only [ensembleMean_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

private lemma dev_linear_plus_const {ι κ : Type*} [Fintype ι] {n : ℕ} (hn : 0 < n)
    (x : Fin n → ι → ℝ) (c : κ → ℝ) (A : Matrix κ ι ℝ) (i : Fin n) :
    A *ᵥ x i + c - ensembleMean (fun m ↦ A *ᵥ x m + c) = A *ᵥ (x i - ensembleMean x) := by
  ext r; simp only [Pi.sub_apply, Pi.add_apply, Matrix.mulVec_sub]
  have hm := congrFun (ensembleMean_add (fun m ↦ A *ᵥ x m) (fun _ ↦ c)) r
  have hc := congrFun (ensembleMean_const hn c) r
  have hA := congrFun (ensembleMean_mulVec A x) r
  simp only [Pi.add_apply] at hm; rw [hm, hc, hA]; ring

private lemma dev_step_eq {ι κ : Type*} [Fintype ι] [Fintype κ] {n : ℕ} (hn : 0 < n)
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (x : Fin n → ι → ℝ) (u : Fin n → κ → ℝ)
    (w : Fin n → ι → ℝ) (c : ι → ℝ) (i : Fin n) :
    (A *ᵥ x i + B *ᵥ u i + c + w i) -
        ensembleMean (fun m ↦ A *ᵥ x m + B *ᵥ u m + c + w m) =
      A *ᵥ (x i - ensembleMean x) + B *ᵥ (u i - ensembleMean u) + (w i - ensembleMean w) := by
  ext d; simp only [Pi.sub_apply, Pi.add_apply, Matrix.mulVec_sub]
  have h1 := congrFun (ensembleMean_add (fun m ↦ A *ᵥ x m + B *ᵥ u m + c) w) d
  have h2 := congrFun (ensembleMean_add (fun m ↦ A *ᵥ x m + B *ᵥ u m) (fun _ ↦ c)) d
  have h3 := congrFun (ensembleMean_add (fun m ↦ A *ᵥ x m) (fun m ↦ B *ᵥ u m)) d
  have hc := congrFun (ensembleMean_const hn c) d
  have hA := congrFun (ensembleMean_mulVec A x) d
  have hB := congrFun (ensembleMean_mulVec B u) d
  simp only [Pi.add_apply] at h1 h2 h3
  rw [h1, h2, h3, hc, hA, hB]; ring

end EnsembleHelpers

/-- Leader error recursion $e^0_{t+1} = (A^0_t + B^0_t \bar{L}^{1,1}_t) e^0_t +
(B^0_t \bar{L}^{1,2}_t + D^0_t) e_t - D^0_t \zeta_t$ for `1 ≤ t`. -/
theorem errLeader_succ_eq (M : LeaderFollowerModel dx du) {n : ℕ} (prim : PrimitiveVars Ω dx n)
    (T : ℕ) (μx : dx → ℝ) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    errLeader M prim T μx (t + 1) ω =
      (M.a0 t + M.b0 t * M.barL11 T t) *ᵥ errLeader M prim T μx t ω +
        (M.b0 t * M.barL12 T t + M.d0 t) *ᵥ errOptMean M prim T μx t ω -
        M.d0 t *ᵥ errPropMean M prim T μx t ω := by
  rw [errLeader_def, optLeaderState_succ M prim T ht ω, propLeaderState_succ M prim T μx ht ω,
    optLeaderControl_def, propLeaderControl_apply M prim T μx ht ω,
    errLeader_def, errOptMean_def, errPropMean_def]
  simp only [Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_mulVec]; abel

/-- Optimal mean-field tracking error recursion $e_{t+1} = (B_t \bar{L}^{2,1}_t + E_t) e^0_t +
(A_t + B_t \bar{L}^{2,2}_t + D_t) e_t + \bar{w}_t$ for `0 < n` and `1 ≤ t`. -/
theorem errOptMean_succ_eq (M : LeaderFollowerModel dx du) {n : ℕ} (hn : 0 < n)
    (prim : PrimitiveVars Ω dx n) (T : ℕ) (μx : dx → ℝ) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    errOptMean M prim T μx (t + 1) ω =
      (M.b t * M.barL21 T t + M.e t) *ᵥ errLeader M prim T μx t ω +
        (M.a t + M.b t * M.barL22 T t + M.d t) *ᵥ errOptMean M prim T μx t ω +
        ensembleMean (fun i ↦ prim.w t i ω) := by
  rw [errOptMean_def]
  have hs_step : (fun i ↦ optFollowerState M prim T (t + 1) i ω) = fun i ↦
      (M.a t *ᵥ optFollowerState M prim T t i ω +
        M.b t *ᵥ (M.breveL T t *ᵥ optFollowerState M prim T t i ω)) +
      (M.b t *ᵥ (M.barL21 T t *ᵥ optLeaderState M prim T t ω) +
        M.b t *ᵥ ((M.barL22 T t - M.breveL T t) *ᵥ
          ensembleMean (fun j ↦ optFollowerState M prim T t j ω)) +
        M.d t *ᵥ ensembleMean (fun j ↦ optFollowerState M prim T t j ω) +
        M.e t *ᵥ optLeaderState M prim T t ω) + prim.w t i ω := by
    funext i; rw [optFollowerState_succ M prim T ht i ω, optFollowerControl_def]
    simp only [Matrix.mulVec_add]; abel
  simp_rw [hs_step, ensembleMean_add, ensembleMean_const hn, ensembleMean_mulVec]
  rw [approxZ_succ M prim T μx ht ω, errLeader_def, errOptMean_def]
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec]; abel

/-- Proposed mean-field tracking error recursion
$\zeta_{t+1} = (A_t + B_t \breve{L}_t + D_t) \zeta_t + \bar{w}_t$ for `0 < n` and `1 ≤ t`. -/
theorem errPropMean_succ_eq (M : LeaderFollowerModel dx du) {n : ℕ} (hn : 0 < n)
    (prim : PrimitiveVars Ω dx n) (T : ℕ) (μx : dx → ℝ) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    errPropMean M prim T μx (t + 1) ω =
      (M.a t + M.b t * M.breveL T t + M.d t) *ᵥ errPropMean M prim T μx t ω +
        ensembleMean (fun i ↦ prim.w t i ω) := by
  rw [errPropMean_def]
  have hx_step : (fun i ↦ propFollowerState M prim T μx (t + 1) i ω) = fun i ↦
      (M.a t *ᵥ propFollowerState M prim T μx t i ω +
        M.b t *ᵥ (M.breveL T t *ᵥ propFollowerState M prim T μx t i ω)) +
      (M.b t *ᵥ (M.barL21 T t *ᵥ propLeaderState M prim T μx t ω) +
        M.b t *ᵥ ((M.barL22 T t - M.breveL T t) *ᵥ approxZ M prim T μx t ω) +
        M.d t *ᵥ ensembleMean (fun j ↦ propFollowerState M prim T μx t j ω) +
        M.e t *ᵥ propLeaderState M prim T μx t ω) + prim.w t i ω := by
    funext i
    rw [propFollowerState_succ M prim T μx ht i ω, propFollowerControl_apply M prim T μx ht i ω]
    simp only [Matrix.mulVec_add]; abel
  simp_rw [hx_step, ensembleMean_add, ensembleMean_const hn, ensembleMean_mulVec]
  rw [approxZ_succ M prim T μx ht ω, errPropMean_def]
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec]; abel

/-- Stacked relative-error linear state-space transition for `0 < n` and `1 ≤ t`:
`errVec M prim T μx (t + 1) ω = M.tildeA T t *ᵥ errVec M prim T μx t ω + errNoise prim t ω`. -/
theorem errVec_succ_eq (M : LeaderFollowerModel dx du) {n : ℕ} (hn : 0 < n)
    (prim : PrimitiveVars Ω dx n) (T : ℕ) (μx : dx → ℝ) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    errVec M prim T μx (t + 1) ω =
      M.tildeA T t *ᵥ errVec M prim T μx t ω + errNoise prim t ω := by
  rw [errVec_def, LeaderFollowerModel.tildeA_def, errNoise_def, Matrix.fromBlocks_mulVec,
    Matrix.zero_mulVec, zero_add]
  have htop : (Matrix.fromBlocks (M.a0 t + M.b0 t * M.barL11 T t) (M.b0 t * M.barL12 T t + M.d0 t)
      (M.b t * M.barL21 T t + M.e t) (M.a t + M.b t * M.barL22 T t + M.d t)) *ᵥ
        (errVec M prim T μx t ω ∘ Sum.inl) =
      Sum.elim ((M.a0 t + M.b0 t * M.barL11 T t) *ᵥ errLeader M prim T μx t ω +
        (M.b0 t * M.barL12 T t + M.d0 t) *ᵥ errOptMean M prim T μx t ω)
        ((M.b t * M.barL21 T t + M.e t) *ᵥ errLeader M prim T μx t ω +
          (M.a t + M.b t * M.barL22 T t + M.d t) *ᵥ errOptMean M prim T μx t ω) := by
    rw [Matrix.fromBlocks_mulVec]; rfl
  have htr : (Matrix.of fun (r : dx ⊕ dx) (c : dx) ↦
      match r with | Sum.inl i => (-M.d0 t) i c | Sum.inr _ => 0) *ᵥ
        (errVec M prim T μx t ω ∘ Sum.inr) =
      Sum.elim (-(M.d0 t *ᵥ errPropMean M prim T μx t ω)) 0 := by
    ext (i | i) <;> simp [errVec_def, Matrix.mulVec, dotProduct, neg_mul]
  ext ((i | i) | i)
  · simp only [Pi.add_apply, Sum.elim_inl, htop, htr, Pi.zero_apply, add_zero]
    simpa [sub_eq_add_neg] using congrFun (errLeader_succ_eq M prim T μx ht ω) i
  · simp only [Pi.add_apply, Sum.elim_inl, Sum.elim_inr, htop, htr, Pi.zero_apply, add_zero]
    exact congrFun (errOptMean_succ_eq M hn prim T μx ht ω) i
  · simp only [Pi.add_apply, Sum.elim_inr]
    exact congrFun (errPropMean_succ_eq M hn prim T μx ht ω) i

/-- Joint induction proving equality of centered follower states (`breveX = breveS`) and
centered follower controls (`breveU = breveV`) for every `n > 0` and every time `t ≥ 1`. -/
private lemma breveX_and_breveU_eq (M : LeaderFollowerModel dx du) {n : ℕ} (hn : 0 < n)
    (prim : PrimitiveVars Ω dx n) (T : ℕ) (μx : dx → ℝ) {t : ℕ} (ht : 1 ≤ t) (i : Fin n)
    (ω : Ω) : breveX M prim T μx t i ω = breveS M prim T t i ω ∧
      breveU M prim T μx t i ω = breveV M prim T t i ω := by
  have h_ctrl : ∀ s : ℕ, 1 ≤ s →
      (∀ j : Fin n, breveX M prim T μx s j ω = breveS M prim T s j ω) →
      ∀ j : Fin n, breveU M prim T μx s j ω = breveV M prim T s j ω := fun s hs hx j ↦ by
    have hu : breveU M prim T μx s j ω = M.breveL T s *ᵥ breveX M prim T μx s j ω := by
      rw [breveU_def, breveX_def]
      let c := M.barL21 T s *ᵥ propLeaderState M prim T μx s ω +
        (M.barL22 T s - M.breveL T s) *ᵥ approxZ M prim T μx s ω
      have hterm : ∀ m, propFollowerControl M prim T μx s m ω =
          M.breveL T s *ᵥ propFollowerState M prim T μx s m ω + c := fun m ↦ by
        rw [propFollowerControl_apply M prim T μx hs m ω, add_assoc]
      simp_rw [hterm]
      exact dev_linear_plus_const hn (fun m ↦ propFollowerState M prim T μx s m ω) c
        (M.breveL T s) j
    have hv : breveV M prim T s j ω = M.breveL T s *ᵥ breveS M prim T s j ω := by
      rw [breveV_def, breveS_def]
      let c := M.barL21 T s *ᵥ optLeaderState M prim T s ω +
        (M.barL22 T s - M.breveL T s) *ᵥ ensembleMean (fun m ↦ optFollowerState M prim T s m ω)
      have hterm : ∀ m, optFollowerControl M prim T s m ω =
          M.breveL T s *ᵥ optFollowerState M prim T s m ω + c := fun m ↦ by
        rw [optFollowerControl_def, add_assoc]
      simp_rw [hterm]
      exact dev_linear_plus_const hn (fun m ↦ optFollowerState M prim T s m ω) c
        (M.breveL T s) j
    rw [hu, hv, hx j]
  suffices h : ∀ k : ℕ,
      (∀ j : Fin n, breveX M prim T μx (k + 1) j ω = breveS M prim T (k + 1) j ω) ∧
        (∀ j : Fin n, breveU M prim T μx (k + 1) j ω = breveV M prim T (k + 1) j ω) by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht; exact ⟨(h k).1 i, (h k).2 i⟩
  intro k; induction k with
  | zero =>
    have hx0 : ∀ j : Fin n, breveX M prim T μx 1 j ω = breveS M prim T 1 j ω := fun j ↦ by
      simp [breveX_def, breveS_def]
    exact ⟨hx0, h_ctrl 1 le_rfl hx0⟩
  | succ k ih =>
    have hkp : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    have hx_succ : ∀ j : Fin n, breveX M prim T μx (k + 2) j ω = breveS M prim T (k + 2) j ω :=
        fun j ↦ by
      have hbx : breveX M prim T μx (k + 2) j ω =
          M.a (k + 1) *ᵥ breveX M prim T μx (k + 1) j ω +
            M.b (k + 1) *ᵥ breveU M prim T μx (k + 1) j ω +
            (prim.w (k + 1) j ω - ensembleMean (fun m ↦ prim.w (k + 1) m ω)) := by
        let c := M.d (k + 1) *ᵥ ensembleMean (fun l ↦ propFollowerState M prim T μx (k + 1) l ω) +
          M.e (k + 1) *ᵥ propLeaderState M prim T μx (k + 1) ω
        have hstep : ∀ m, propFollowerState M prim T μx (k + 2) m ω =
            M.a (k + 1) *ᵥ propFollowerState M prim T μx (k + 1) m ω +
              M.b (k + 1) *ᵥ propFollowerControl M prim T μx (k + 1) m ω +
              c + prim.w (k + 1) m ω := fun m ↦ by
          rw [propFollowerState_succ M prim T μx hkp m ω]; simp only [c, add_assoc]
        rw [breveX_def]; simp_rw [hstep]
        exact dev_step_eq hn (M.a (k + 1)) (M.b (k + 1))
          (fun m ↦ propFollowerState M prim T μx (k + 1) m ω)
          (fun m ↦ propFollowerControl M prim T μx (k + 1) m ω)
          (fun m ↦ prim.w (k + 1) m ω) c j
      have hbs : breveS M prim T (k + 2) j ω =
          M.a (k + 1) *ᵥ breveS M prim T (k + 1) j ω +
            M.b (k + 1) *ᵥ breveV M prim T (k + 1) j ω +
            (prim.w (k + 1) j ω - ensembleMean (fun m ↦ prim.w (k + 1) m ω)) := by
        let c := M.d (k + 1) *ᵥ ensembleMean (fun l ↦ optFollowerState M prim T (k + 1) l ω) +
          M.e (k + 1) *ᵥ optLeaderState M prim T (k + 1) ω
        have hstep : ∀ m, optFollowerState M prim T (k + 2) m ω =
            M.a (k + 1) *ᵥ optFollowerState M prim T (k + 1) m ω +
              M.b (k + 1) *ᵥ optFollowerControl M prim T (k + 1) m ω +
              c + prim.w (k + 1) m ω := fun m ↦ by
          rw [optFollowerState_succ M prim T hkp m ω]; simp only [c, add_assoc]
        rw [breveS_def]; simp_rw [hstep]
        exact dev_step_eq hn (M.a (k + 1)) (M.b (k + 1))
          (fun m ↦ optFollowerState M prim T (k + 1) m ω)
          (fun m ↦ optFollowerControl M prim T (k + 1) m ω)
          (fun m ↦ prim.w (k + 1) m ω) c j
      rw [hbx, hbs, ih.1 j, ih.2 j]
    exact ⟨hx_succ, h_ctrl (k + 2) (Nat.succ_le_succ (Nat.zero_le _)) hx_succ⟩

/-- Equivalence of centered follower state deviations under the proposed and optimal strategies:
$\breve{x}^i_t = \breve{s}^i_t$ for `0 < n` and `1 ≤ t`. -/
theorem breveX_eq_breveS (M : LeaderFollowerModel dx du) {n : ℕ} (hn : 0 < n)
    (prim : PrimitiveVars Ω dx n) (T : ℕ) (μx : dx → ℝ) {t : ℕ} (ht : 1 ≤ t) (i : Fin n)
    (ω : Ω) : breveX M prim T μx t i ω = breveS M prim T t i ω :=
  (breveX_and_breveU_eq M hn prim T μx ht i ω).1

/-- Equivalence of centered follower control deviations under the proposed and optimal strategies:
$\breve{u}^i_t = \breve{v}^i_t$ for `0 < n` and `1 ≤ t`. -/
theorem breveU_eq_breveV (M : LeaderFollowerModel dx du) {n : ℕ} (hn : 0 < n)
    (prim : PrimitiveVars Ω dx n) (T : ℕ) (μx : dx → ℝ) {t : ℕ} (ht : 1 ≤ t) (i : Fin n)
    (ω : Ω) : breveU M prim T μx t i ω = breveV M prim T t i ω :=
  (breveX_and_breveU_eq M hn prim T μx ht i ω).2

end BreveAndMatrices
end ErrorDynamicsAndCenteredDeviations
end Papers.arxiv_2012_00260
