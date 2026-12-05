module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anushri Dixit, Mohamadreza Ahmadi, Joel W.
   Burdick, "Risk-Sensitive Motion Planning using Entropic Value-at-Risk", arXiv:2011.11211
   (v1), https://arxiv.org/abs/2011.11211. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_11211.ConicReformulation
public import Papers.arxiv_2011_11211.MixedIntegerMPC

/-!
# Waypoint-Following MPC Algorithm and Finite-Time Multi-Waypoint Completion

Formalizes Section V (Algorithm 1 and Proposition 2) of Dixit, Ahmadi, and Burdick,
*Risk-Sensitive Motion Planning using Entropic Value-at-Risk*, ECC 2021 (`arXiv:2011.11211v1`):
1. **`K`-step reachability & optimal value (`root.tex:709, 740`)**: `IsKStepReachable`,
   `isKStepReachable_iff_zero_of_stationary`, `optCost`, `optCost_nonneg`, and
   `optCost_le_cost_of_feasible`.
2. **Immediate completion & Lyapunov descent (`root.tex:739–743`)**:
   `mu_zero_eq_one_iff_next_eq_des`, `optCost_next_le_sub_stage`,
   `optCost_next_le_sub_one_of_opt`, and `optCost_next_le_sub_half_of_le_add_half`.
3. **Algorithm 1 & Proposition 2 (`root.tex:711–743`)**:
   `WaypointAlgState`, `waypointInnerStep`, `waypointAlgStep`, `waypointAlgControl`,
   single-segment completion, `waypointAlg_terminates_of_optimalPolicy`,
   `exists_waypoint_control_sequence`, and `exists_waypoint_control_sequence_of_stationary`.
4. **2D multi-waypoint non-vacuity**: `planarWaypointProblem` and `planarWaypoint_nonvacuity`.

## Formalization Notes

* `root.tex` (`arXiv:2011.11211v1`), lines 706–744.
* Proposition 2 uses `0 < K`, `r(u) ≥ 0`, `r(0) = 0`, positive scenario weights, nonzero face
  normals, and time-uniform (or stationary-obstacle) `K`-step reachability across all `N` segments
  `j ∈ {0, …, N - 1}` starting from `\boldsymbol{w}_0`, and also extends unconditionally via the
  `(1/2)`-suboptimal policy `halfOptPolicy` (see `README.md`, `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2011_11211

open Metric Matrix ProbabilityTheory Set
open scoped BigOperators

/-! ### `K`-step reachability, optimal value, and Lyapunov descent -/

section ReachabilityAndLyapunov
variable {nx nu ny : ℕ} {L J : Type*} [Fintype L] [Fintype J] {m : L → ℕ}

/-- Waypoint `w_dst` is `K`-step reachable from `w_src` at time `t` if the task-relaxed MPC
program admits a feasible certificate from `(w_src, 1)` reaching `w_dst` at step `K`. -/
def TaskMPCProblem.IsKStepReachable (P : TaskMPCProblem nx nu ny L J m) (t : ℕ)
    (w_src w_dst : Fin nx → ℝ) : Prop :=
  ∃ c : TaskMPCCert nu L J m,
    P.TaskRelaxedMPCFeasible t w_src 1 w_dst c ∧ P.sys.stateTraj w_src c.u P.horizon = w_dst
/-- Definitional unfolding of `TaskMPCProblem.IsKStepReachable`. -/
theorem TaskMPCProblem.isKStepReachable_def (P : TaskMPCProblem nx nu ny L J m) (t : ℕ)
    (w_src w_dst : Fin nx → ℝ) : P.IsKStepReachable t w_src w_dst =
      ∃ c : TaskMPCCert nu L J m, P.TaskRelaxedMPCFeasible t w_src 1 w_dst c ∧
        P.sys.stateTraj w_src c.u P.horizon = w_dst := by rfl
/-- Equivalence characterization of `TaskMPCProblem.IsKStepReachable`. -/
@[simp, grind =] lemma TaskMPCProblem.isKStepReachable_iff {P : TaskMPCProblem nx nu ny L J m}
    {t : ℕ} {w_src w_dst : Fin nx → ℝ} : P.IsKStepReachable t w_src w_dst ↔
      ∃ c : TaskMPCCert nu L J m, P.TaskRelaxedMPCFeasible t w_src 1 w_dst c ∧
        P.sys.stateTraj w_src c.u P.horizon = w_dst := by rfl

/-- Time-shift invariance of `TaskRelaxedMPCFeasible` under stationary obstacle distributions. -/
theorem TaskMPCProblem.taskRelaxedMPCFeasible_iff_of_stationary
    {P : TaskMPCProblem nx nu ny L J m} {dist₀ : L → ObstacleScenarioDist J ny}
    (hstat : ∀ (l : L) (τ : ℕ), P.scen l τ = dist₀ l) (t t' : ℕ) (x_t : Fin nx → ℝ) (ψ₀ : ℝ)
    (x_des : Fin nx → ℝ) (c : TaskMPCCert nu L J m) :
    P.TaskRelaxedMPCFeasible t x_t ψ₀ x_des c ↔ P.TaskRelaxedMPCFeasible t' x_t ψ₀ x_des c := by
  rw [P.taskRelaxedMPCFeasible_def, P.taskRelaxedMPCFeasible_def]; simp only [hstat]

/-- Time-shift invariance of `IsKStepReachable` for stationary obstacle scenario distributions. -/
theorem TaskMPCProblem.isKStepReachable_iff_zero_of_stationary
    {P : TaskMPCProblem nx nu ny L J m} {dist₀ : L → ObstacleScenarioDist J ny}
    (hstat : ∀ (l : L) (τ : ℕ), P.scen l τ = dist₀ l) (t : ℕ) (w_src w_dst : Fin nx → ℝ) :
    P.IsKStepReachable t w_src w_dst ↔ P.IsKStepReachable 0 w_src w_dst := by
  simp only [P.isKStepReachable_iff, P.taskRelaxedMPCFeasible_iff_of_stationary hstat t 0]

/-- Optimal value `J_t^*` of the task-relaxed MPC program at `(t, x_t, ψ₀, x_des)`. -/
noncomputable def TaskMPCProblem.optCost (P : TaskMPCProblem nx nu ny L J m) (t : ℕ)
    (x_t : Fin nx → ℝ) (ψ₀ : ℝ) (x_des : Fin nx → ℝ) : ℝ :=
  sInf {v : ℝ | ∃ c, P.TaskRelaxedMPCFeasible t x_t ψ₀ x_des c ∧ v = P.cost ψ₀ c}
/-- Definitional unfolding of `TaskMPCProblem.optCost`. -/
theorem TaskMPCProblem.optCost_def (P : TaskMPCProblem nx nu ny L J m) (t : ℕ)
    (x_t : Fin nx → ℝ) (ψ₀ : ℝ) (x_des : Fin nx → ℝ) : P.optCost t x_t ψ₀ x_des =
      sInf {v : ℝ | ∃ c, P.TaskRelaxedMPCFeasible t x_t ψ₀ x_des c ∧ v = P.cost ψ₀ c} := by rfl
/-- Pointwise evaluation of `TaskMPCProblem.optCost`. -/
@[simp, grind =] lemma TaskMPCProblem.optCost_apply (P : TaskMPCProblem nx nu ny L J m) (t : ℕ)
    (x_t : Fin nx → ℝ) (ψ₀ : ℝ) (x_des : Fin nx → ℝ) : P.optCost t x_t ψ₀ x_des =
      sInf {v : ℝ | ∃ c, P.TaskRelaxedMPCFeasible t x_t ψ₀ x_des c ∧ v = P.cost ψ₀ c} := by rfl

/-- Every feasible certificate has nonnegative objective cost under nonnegative control cost. -/
theorem TaskMPCProblem.cost_nonneg_of_feasible {P : TaskMPCProblem nx nu ny L J m}
    (hcost_nn : ∀ u, 0 ≤ P.controlCost u) {t : ℕ} {x_t : Fin nx → ℝ} {ψ₀ : ℝ}
    {x_des : Fin nx → ℝ} {c : TaskMPCCert nu L J m}
    (hfeas : P.TaskRelaxedMPCFeasible t x_t ψ₀ x_des c) : 0 ≤ P.cost ψ₀ c := by
  rw [P.taskRelaxedMPCFeasible_def] at hfeas; rw [P.cost_apply]
  exact Finset.sum_nonneg fun k hk ↦
    add_nonneg (hcost_nn (c.u k)) (hfeas.2.2.1 k (Nat.le_of_lt (Finset.mem_range.mp hk))).1

/-- Nonnegativity of `TaskMPCProblem.optCost` when `controlCost` is pointwise nonnegative. -/
theorem TaskMPCProblem.optCost_nonneg (P : TaskMPCProblem nx nu ny L J m)
    (hcost_nn : ∀ u, 0 ≤ P.controlCost u) (t : ℕ) (x_t : Fin nx → ℝ) (ψ₀ : ℝ)
    (x_des : Fin nx → ℝ) : 0 ≤ P.optCost t x_t ψ₀ x_des := by
  rw [P.optCost_apply]
  exact Real.sInf_nonneg fun _ ⟨_, hc, hveq⟩ ↦ hveq ▸ P.cost_nonneg_of_feasible hcost_nn hc

/-- Any feasible certificate upper-bounds `TaskMPCProblem.optCost` under nonnegative control
cost. -/
theorem TaskMPCProblem.optCost_le_cost_of_feasible {P : TaskMPCProblem nx nu ny L J m}
    (hcost_nn : ∀ u, 0 ≤ P.controlCost u) {t : ℕ} {x_t : Fin nx → ℝ} {ψ₀ : ℝ}
    {x_des : Fin nx → ℝ} {c : TaskMPCCert nu L J m}
    (hfeas : P.TaskRelaxedMPCFeasible t x_t ψ₀ x_des c) :
    P.optCost t x_t ψ₀ x_des ≤ P.cost ψ₀ c := by
  rw [P.optCost_apply]
  exact csInf_le ⟨0, fun _ ⟨_, hc, hveq⟩ ↦ hveq ▸ P.cost_nonneg_of_feasible hcost_nn hc⟩
    ⟨c, hfeas, rfl⟩

/-- Existence of an `ε`-suboptimal feasible certificate for every `ε > 0` without compactness. -/
theorem TaskMPCProblem.exists_feasible_cost_lt_optCost_add {P : TaskMPCProblem nx nu ny L J m}
    {t : ℕ} {x_t : Fin nx → ℝ} {ψ₀ : ℝ} {x_des : Fin nx → ℝ}
    (hex : ∃ c, P.TaskRelaxedMPCFeasible t x_t ψ₀ x_des c) {ε : ℝ} (hε : 0 < ε) :
    ∃ c, P.TaskRelaxedMPCFeasible t x_t ψ₀ x_des c ∧
      P.cost ψ₀ c < P.optCost t x_t ψ₀ x_des + ε := by
  obtain ⟨c₀, hc₀⟩ := hex
  let S : Set ℝ := {v | ∃ c, P.TaskRelaxedMPCFeasible t x_t ψ₀ x_des c ∧ v = P.cost ψ₀ c}
  obtain ⟨v, ⟨c, hc, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (s := S)
    ⟨P.cost ψ₀ c₀, c₀, hc₀, rfl⟩ (lt_add_of_pos_right (sInf S) hε)
  exact ⟨c, hc, by simpa [P.optCost_apply, S] using hlt⟩

private lemma psiTraj_one_first_one_succ (k : ℕ) :
    psiTraj 1 (fun n : ℕ ↦ if n = 0 then (1 : ℝ) else 0) (k + 1) = 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [psiTraj_succ, ih]; simp

/-- Immediate completion lemma: for any feasible certificate `c` at `ψ₀ = 1` with objective gap
strictly below `1`, `c.μ 0 = 1` holds iff the first step reaches `x_des`. -/
theorem TaskMPCProblem.mu_zero_eq_one_iff_next_eq_des {P : TaskMPCProblem nx nu ny L J m}
    (hK : 0 < P.horizon) (hcost_nn : ∀ u, 0 ≤ P.controlCost u) (hcost_zero : P.controlCost 0 = 0)
    {t : ℕ} {x_t x_des : Fin nx → ℝ} {c : TaskMPCCert nu L J m}
    (hfeas : P.TaskRelaxedMPCFeasible t x_t 1 x_des c)
    (hopt : P.cost 1 c < P.optCost t x_t 1 x_des + 1) :
    c.μ 0 = 1 ↔ P.sys.A *ᵥ x_t + P.sys.B *ᵥ c.u 0 = x_des := by
  have hf := hfeas; rw [P.taskRelaxedMPCFeasible_def] at hf
  rcases hf with ⟨_, hμ, hbound, hK0, hterm, hactive⟩
  refine ⟨fun hμ1 ↦ ?_, fun hnext ↦ ?_⟩
  · have h1 := hterm 0 hK hμ1; rwa [P.sys.stateTraj_succ, P.sys.stateTraj_zero] at h1
  · by_contra hne1
    have hpsi1 : psiTraj 1 c.μ 1 = 1 := by simp [(hμ 0 hK).eq_zero_of_ne_one hne1]
    have hK2 : 2 ≤ P.horizon := by
      by_contra hlt2; rw [show P.horizon = 1 by omega] at hK0; linarith
    have hcost_ge : P.controlCost (c.u 0) + 2 ≤ P.cost 1 c := by
      rw [P.cost_apply]
      have htwo := Finset.add_le_sum (f := fun k ↦ P.controlCost (c.u k) + psiTraj 1 c.μ k)
        (fun k hk ↦ add_nonneg (hcost_nn (c.u k))
          (hbound k (Nat.le_of_lt (Finset.mem_range.mp hk))).1)
        (Finset.mem_range.mpr hK) (Finset.mem_range.mpr (by omega : 1 < P.horizon))
        (by decide : (0 : ℕ) ≠ 1)
      rw [psiTraj_zero, hpsi1] at htwo; linarith [hcost_nn (c.u 1)]
    let c' : TaskMPCCert nu L J m :=
      ⟨fun k ↦ if k = 0 then c.u 0 else 0, fun k ↦ if k = 0 then 1 else 0, c.dual, c.h, c.γ⟩
    have hfeas' : P.TaskRelaxedMPCFeasible t x_t 1 x_des c' := by
      rw [P.taskRelaxedMPCFeasible_def]
      obtain ⟨K', hK'⟩ := Nat.exists_eq_add_one.mpr hK
      refine ⟨Optimization.isBinary_one, fun k _ ↦ ?_, fun k _ ↦ ?_,
        hK' ▸ psiTraj_one_first_one_succ K', fun k _ h1 ↦ ?_, fun k _ h1 ↦ ?_⟩
      · dsimp [c']
        split_ifs <;> [exact Optimization.isBinary_one; exact Optimization.isBinary_zero]
      · rcases k with _ | k
        · rw [psiTraj_zero]; norm_num
        · rw [show c'.μ = _ from rfl, psiTraj_one_first_one_succ k]; norm_num
      · have hk0 : k = 0 := by by_contra hne; simp [c', hne] at h1
        subst hk0; simpa [c'] using hnext
      · rcases k with _ | k
        · simpa [c', P.sys.outputTraj_apply] using hactive 0 hK (psiTraj_zero 1 c.μ)
        · rw [show c'.μ = _ from rfl, psiTraj_one_first_one_succ k] at h1; norm_num at h1
    have hcost' : P.cost 1 c' = P.controlCost (c.u 0) + 1 := by
      obtain ⟨K', hK'⟩ := Nat.exists_eq_add_one.mpr hK
      rw [P.cost_apply, hK', Finset.sum_range_succ', Finset.sum_eq_zero fun k _ ↦ by
        rw [show c'.u (k + 1) = 0 from rfl, hcost_zero, show c'.μ = _ from rfl,
          psiTraj_one_first_one_succ k, add_zero], zero_add, psiTraj_zero]
      rfl
    linarith [P.optCost_le_cost_of_feasible hcost_nn hfeas']

/-- One-step Lyapunov upper bound on `optCost` via the shifted certificate `c.shift P.horizon`. -/
theorem TaskMPCProblem.optCost_next_le_sub_stage {P : TaskMPCProblem nx nu ny L J m}
    (hK : 0 < P.horizon) (hcost_nn : ∀ u, 0 ≤ P.controlCost u) (hcost_zero : P.controlCost 0 = 0)
    {t : ℕ} {x_t x_des : Fin nx → ℝ} {c : TaskMPCCert nu L J m}
    (hfeas : P.TaskRelaxedMPCFeasible t x_t 1 x_des c) :
    P.optCost (t + 1) (P.sys.A *ᵥ x_t + P.sys.B *ᵥ c.u 0) (psiTraj 1 c.μ 1) x_des ≤
      P.cost 1 c - P.controlCost (c.u 0) - 1 := by
  have hf := hfeas; rw [P.taskRelaxedMPCFeasible_def] at hf
  exact (P.optCost_le_cost_of_feasible hcost_nn (taskRelaxedMPCFeasible_shift hK hfeas)).trans_eq
    (P.cost_shift hK hf.2.2.2.1 hcost_zero)

/-- Exact-minimizer Lyapunov descent `J_{t+1}^* - J_t^* ≤ -r(u_0^*) - 1 ≤ -1`. -/
theorem TaskMPCProblem.optCost_next_le_sub_one_of_opt {P : TaskMPCProblem nx nu ny L J m}
    (hK : 0 < P.horizon) (hcost_nn : ∀ u, 0 ≤ P.controlCost u) (hcost_zero : P.controlCost 0 = 0)
    {t : ℕ} {x_t x_des : Fin nx → ℝ} {c : TaskMPCCert nu L J m}
    (hfeas : P.TaskRelaxedMPCFeasible t x_t 1 x_des c)
    (hopt : P.cost 1 c = P.optCost t x_t 1 x_des) :
    P.optCost (t + 1) (P.sys.A *ᵥ x_t + P.sys.B *ᵥ c.u 0) (psiTraj 1 c.μ 1) x_des -
        P.optCost t x_t 1 x_des ≤ -P.controlCost (c.u 0) - 1 ∧
      P.optCost (t + 1) (P.sys.A *ᵥ x_t + P.sys.B *ᵥ c.u 0) (psiTraj 1 c.μ 1) x_des ≤
        P.optCost t x_t 1 x_des - 1 := by
  have hstep := P.optCost_next_le_sub_stage hK hcost_nn hcost_zero hfeas
  exact ⟨by linarith, by linarith [hcost_nn (c.u 0)]⟩

/-- Half-unit Lyapunov descent `J_{t+1}^* ≤ J_t^* - 1/2` for `(1/2)`-suboptimal certificates. -/
theorem TaskMPCProblem.optCost_next_le_sub_half_of_le_add_half {P : TaskMPCProblem nx nu ny L J m}
    (hK : 0 < P.horizon) (hcost_nn : ∀ u, 0 ≤ P.controlCost u) (hcost_zero : P.controlCost 0 = 0)
    {t : ℕ} {x_t x_des : Fin nx → ℝ} {c : TaskMPCCert nu L J m}
    (hfeas : P.TaskRelaxedMPCFeasible t x_t 1 x_des c)
    (hopt : P.cost 1 c ≤ P.optCost t x_t 1 x_des + 1 / 2) :
    P.optCost (t + 1) (P.sys.A *ᵥ x_t + P.sys.B *ᵥ c.u 0) (psiTraj 1 c.μ 1) x_des ≤
      P.optCost t x_t 1 x_des - 1 / 2 := by
  linarith [P.optCost_next_le_sub_stage hK hcost_nn hcost_zero hfeas, hcost_nn (c.u 0)]

end ReachabilityAndLyapunov

/-! ### Waypoint-following MPC state machine and multi-segment completion -/

/-- Execution state `(W, t, x₀, ψ₀)` of the receding-horizon waypoint-following MPC algorithm. -/
@[ext]
structure WaypointAlgState (nx : ℕ) where
  /-- Number of target waypoints visited so far `W`. -/
  visited : ℕ
  /-- Elapsed discrete system time `t`. -/
  time : ℕ
  /-- Current system state `x₀ ∈ ℝ^{nx}`. -/
  state : Fin nx → ℝ
  /-- Current discrete task-completion variable `ψ₀`. -/
  psi : ℝ

/-- Single inner-loop update applying `(c.u 0, c.μ 0)` and incrementing `visited` upon hitting
`x_des`. -/
noncomputable def waypointInnerStep {nx nu ny : ℕ} {L J : Type*} {m : L → ℕ}
    (sys : LinearOutputSystem nx nu ny) (x_des : Fin nx → ℝ) (s : WaypointAlgState nx)
    (c : TaskMPCCert nu L J m) : WaypointAlgState nx :=
  let x_next := sys.A *ᵥ s.state + sys.B *ᵥ c.u 0
  ⟨if x_next = x_des then s.visited + 1 else s.visited, s.time + 1, x_next, s.psi - c.μ 0⟩
/-- Definitional unfolding of `waypointInnerStep`. -/
theorem waypointInnerStep_def {nx nu ny : ℕ} {L J : Type*} {m : L → ℕ}
    (sys : LinearOutputSystem nx nu ny) (x_des : Fin nx → ℝ) (s : WaypointAlgState nx)
    (c : TaskMPCCert nu L J m) : waypointInnerStep sys x_des s c =
      ⟨if sys.A *ᵥ s.state + sys.B *ᵥ c.u 0 = x_des then s.visited + 1 else s.visited,
        s.time + 1, sys.A *ᵥ s.state + sys.B *ᵥ c.u 0, s.psi - c.μ 0⟩ := by rfl

/-- Initial state of the multi-waypoint MPC algorithm at `w 0`. -/
def waypointAlgInit {nx N : ℕ} (w : Fin (N + 1) → Fin nx → ℝ) : WaypointAlgState nx :=
  ⟨0, 0, w 0, if 0 < N then 1 else 0⟩
/-- Definitional unfolding of `waypointAlgInit`. -/
theorem waypointAlgInit_def {nx N : ℕ} (w : Fin (N + 1) → Fin nx → ℝ) :
    waypointAlgInit w = ⟨0, 0, w 0, if 0 < N then 1 else 0⟩ := by rfl

/-- Combined inner- and outer-loop transition over `N` segments, advancing to `(w_{W_next}, 1)`
when `ψ_next = 0` and `W_next < N`. -/
noncomputable def waypointAlgStep {nx nu ny N : ℕ} {L J : Type*} {m : L → ℕ}
    (sys : LinearOutputSystem nx nu ny) (w : Fin (N + 1) → Fin nx → ℝ)
    (π : ℕ → (Fin nx → ℝ) → (Fin nx → ℝ) → TaskMPCCert nu L J m)
    (s : WaypointAlgState nx) : WaypointAlgState nx :=
  if hW : s.visited < N then
    if s.psi ≠ 0 then
      let x_des := w ⟨s.visited + 1, Nat.succ_lt_succ hW⟩
      let s' := waypointInnerStep sys x_des s (π s.time s.state x_des)
      if s'.psi = 0 then
        if hWn : s'.visited < N then
          ⟨s'.visited, s'.time, w ⟨s'.visited, Nat.lt_succ_of_lt hWn⟩, 1⟩
        else s'
      else s'
    else ⟨s.visited, s.time, w ⟨s.visited, Nat.lt_succ_of_lt hW⟩, 1⟩
  else s
/-- Definitional unfolding of `waypointAlgStep`. -/
theorem waypointAlgStep_def {nx nu ny N : ℕ} {L J : Type*} {m : L → ℕ}
    (sys : LinearOutputSystem nx nu ny) (w : Fin (N + 1) → Fin nx → ℝ)
    (π : ℕ → (Fin nx → ℝ) → (Fin nx → ℝ) → TaskMPCCert nu L J m) (s : WaypointAlgState nx) :
    waypointAlgStep sys w π s =
      if hW : s.visited < N then
        if s.psi ≠ 0 then
          let x_des := w ⟨s.visited + 1, Nat.succ_lt_succ hW⟩
          let s' := waypointInnerStep sys x_des s (π s.time s.state x_des)
          if s'.psi = 0 then
            if hWn : s'.visited < N then
              ⟨s'.visited, s'.time, w ⟨s'.visited, Nat.lt_succ_of_lt hWn⟩, 1⟩
            else s'
          else s'
        else ⟨s.visited, s.time, w ⟨s.visited, Nat.lt_succ_of_lt hW⟩, 1⟩
      else s := by rfl

private lemma waypointAlgStep_eq_of_active {nx nu ny N : ℕ} {L J : Type*} {m : L → ℕ}
    (sys : LinearOutputSystem nx nu ny) (w : Fin (N + 1) → Fin nx → ℝ)
    (π : ℕ → (Fin nx → ℝ) → (Fin nx → ℝ) → TaskMPCCert nu L J m) (s : WaypointAlgState nx)
    (hW : s.visited < N) (hpsi : s.psi ≠ 0) :
    waypointAlgStep sys w π s =
      let x_des := w ⟨s.visited + 1, Nat.succ_lt_succ hW⟩
      let s' := waypointInnerStep sys x_des s (π s.time s.state x_des)
      if s'.psi = 0 then
        if hWn : s'.visited < N then
          ⟨s'.visited, s'.time, w ⟨s'.visited, Nat.lt_succ_of_lt hWn⟩, 1⟩
        else s'
      else s' := by
  rw [waypointAlgStep_def, dite_eq_left hW, ite_eq_left hpsi]

/-- Closed-loop control sequence generated by iterating `waypointAlgStep` from
`waypointAlgInit w`. -/
noncomputable def waypointAlgControl {nx nu ny N : ℕ} {L J : Type*} {m : L → ℕ}
    (sys : LinearOutputSystem nx nu ny) (w : Fin (N + 1) → Fin nx → ℝ)
    (π : ℕ → (Fin nx → ℝ) → (Fin nx → ℝ) → TaskMPCCert nu L J m) (t : ℕ) : Fin nu → ℝ :=
  let s := (waypointAlgStep sys w π)^[t] (waypointAlgInit w)
  if hW : s.visited < N then
    (π s.time s.state (w ⟨s.visited + 1, Nat.succ_lt_succ hW⟩)).u 0
  else 0
/-- Definitional unfolding of `waypointAlgControl`. -/
theorem waypointAlgControl_def {nx nu ny N : ℕ} {L J : Type*} {m : L → ℕ}
    (sys : LinearOutputSystem nx nu ny) (w : Fin (N + 1) → Fin nx → ℝ)
    (π : ℕ → (Fin nx → ℝ) → (Fin nx → ℝ) → TaskMPCCert nu L J m) (t : ℕ) :
    waypointAlgControl sys w π t =
      let s := (waypointAlgStep sys w π)^[t] (waypointAlgInit w)
      if hW : s.visited < N then
        (π s.time s.state (w ⟨s.visited + 1, Nat.succ_lt_succ hW⟩)).u 0
      else 0 := by rfl

section WaypointConvergence
variable {nx nu ny : ℕ} {L J : Type*} [Fintype L] [Fintype J] {m : L → ℕ}

private def IsSuboptPolicy (P : TaskMPCProblem nx nu ny L J m) (δ : ℝ)
    (π : ℕ → (Fin nx → ℝ) → (Fin nx → ℝ) → TaskMPCCert nu L J m) : Prop :=
  ∀ (t : ℕ) (x x_des : Fin nx → ℝ), (∃ c, P.TaskRelaxedMPCFeasible t x 1 x_des c) →
    P.TaskRelaxedMPCFeasible t x 1 x_des (π t x x_des) ∧
      P.cost 1 (π t x x_des) ≤ P.optCost t x 1 x_des + δ

/-- Policy family returning an exact minimizer on every feasible `(t, x, x_des)` instance at
`ψ₀ = 1`. -/
def TaskMPCProblem.IsOptimalPolicy (P : TaskMPCProblem nx nu ny L J m)
    (π : ℕ → (Fin nx → ℝ) → (Fin nx → ℝ) → TaskMPCCert nu L J m) : Prop :=
  ∀ (t : ℕ) (x x_des : Fin nx → ℝ), (∃ c, P.TaskRelaxedMPCFeasible t x 1 x_des c) →
    P.TaskRelaxedMPCFeasible t x 1 x_des (π t x x_des) ∧
      P.cost 1 (π t x x_des) = P.optCost t x 1 x_des
/-- Definitional unfolding of `TaskMPCProblem.IsOptimalPolicy`. -/
theorem TaskMPCProblem.isOptimalPolicy_def (P : TaskMPCProblem nx nu ny L J m)
    (π : ℕ → (Fin nx → ℝ) → (Fin nx → ℝ) → TaskMPCCert nu L J m) :
    P.IsOptimalPolicy π = ∀ (t : ℕ) (x x_des : Fin nx → ℝ),
      (∃ c, P.TaskRelaxedMPCFeasible t x 1 x_des c) →
        P.TaskRelaxedMPCFeasible t x 1 x_des (π t x x_des) ∧
          P.cost 1 (π t x x_des) = P.optCost t x 1 x_des := by rfl

/-- Canonical `(1/2)`-suboptimal policy selected unconditionally via `sInf`. -/
noncomputable def TaskMPCProblem.halfOptPolicy (P : TaskMPCProblem nx nu ny L J m) (t : ℕ)
    (x x_des : Fin nx → ℝ) : TaskMPCCert nu L J m :=
  @Classical.epsilon (TaskMPCCert nu L J m)
    ⟨⟨fun _ ↦ 0, fun _ ↦ 0, fun _ _ ↦ ⟨0, 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩,
      fun _ _ _ ↦ 0, fun _ _ _ _ ↦ 0⟩⟩
    fun c ↦ P.TaskRelaxedMPCFeasible t x 1 x_des c ∧ P.cost 1 c ≤ P.optCost t x 1 x_des + 1 / 2

private lemma isSuboptPolicy_halfOptPolicy (P : TaskMPCProblem nx nu ny L J m) :
    IsSuboptPolicy P (1 / 2) P.halfOptPolicy := fun t x x_des hex ↦ by
  obtain ⟨c, hc, hlt⟩ := P.exists_feasible_cost_lt_optCost_add hex (by norm_num : (0 : ℝ) < 1 / 2)
  exact @Classical.epsilon_spec (TaskMPCCert nu L J m)
    (fun c ↦ P.TaskRelaxedMPCFeasible t x 1 x_des c ∧ P.cost 1 c ≤ P.optCost t x 1 x_des + 1 / 2)
    ⟨c, hc, hlt.le⟩

private noncomputable def innerStepPolicy (sys : LinearOutputSystem nx nu ny) (x_des : Fin nx → ℝ)
    (π : ℕ → (Fin nx → ℝ) → (Fin nx → ℝ) → TaskMPCCert nu L J m)
    (s : WaypointAlgState nx) : WaypointAlgState nx :=
  waypointInnerStep sys x_des s (π s.time s.state x_des)

private lemma stage0_safety {P : TaskMPCProblem nx nu ny L J m} (hK : 0 < P.horizon)
    (hα : P.alpha ∈ Set.Ioo (0 : ℝ) 1)
    (hc : ∀ (l : L) (i : Fin (m l)), (P.obstacle l).normal i ≠ 0) {t : ℕ}
    (hp_pos : ∀ (l : L) (j : J), 0 < (P.scen l t).pmf j) {x x_des : Fin nx → ℝ}
    {c : TaskMPCCert nu L J m} (hfeas : P.TaskRelaxedMPCFeasible t x 1 x_des c) :
    x ∈ P.stateSet ∧ c.u 0 ∈ P.controlSet ∧
      ∀ l : L, finEVaR (P.scen l t).pmf P.alpha (fun j ↦ safeSetDist
        (P.sys.outputVec x (c.u 0)) ((P.obstacle l).movedSafeSet
          ((P.scen l t).rot j) ((P.scen l t).trans j))) ≤ P.eps l := by
  obtain ⟨hx, hu, hev⟩ := hfeas.state_control_and_evar_le hα hc hK
    (fun l j ↦ by simpa [Nat.add_zero] using hp_pos l j) (psiTraj_zero 1 c.μ)
  rw [P.sys.stateTraj_zero] at hx
  refine ⟨hx, hu, fun l ↦ ?_⟩
  have hl := hev l; rwa [P.sys.outputTraj_apply, P.sys.stateTraj_zero, Nat.add_zero] at hl

private lemma innerStep_terminates_aux {P : TaskMPCProblem nx nu ny L J m} (hK : 0 < P.horizon)
    (hcost_nn : ∀ u, 0 ≤ P.controlCost u) (hcost_zero : P.controlCost 0 = 0) {δ : ℝ}
    (hδ : δ < 1) {π : ℕ → (Fin nx → ℝ) → (Fin nx → ℝ) → TaskMPCCert nu L J m}
    (hπ : IsSuboptPolicy P δ π) (W : ℕ) (x_des : Fin nx → ℝ) :
    ∀ (B t₀ : ℕ) (x₀ : Fin nx → ℝ), ⌊P.optCost t₀ x₀ 1 x_des / (1 - δ)⌋₊ ≤ B →
      (∃ c, P.TaskRelaxedMPCFeasible t₀ x₀ 1 x_des c) →
      ∃ Δt : ℕ, 1 ≤ Δt ∧ Δt ≤ ⌊P.optCost t₀ x₀ 1 x_des / (1 - δ)⌋₊ + 1 ∧
        (innerStepPolicy P.sys x_des π)^[Δt] ⟨W, t₀, x₀, 1⟩ = ⟨W + 1, t₀ + Δt, x_des, 0⟩ ∧
        ∀ k < Δt,
          let sk := (innerStepPolicy P.sys x_des π)^[k] ⟨W, t₀, x₀, 1⟩
          sk.visited = W ∧ sk.time = t₀ + k ∧ sk.psi = 1 ∧
            P.TaskRelaxedMPCFeasible (t₀ + k) sk.state 1 x_des (π (t₀ + k) sk.state x_des) := by
  intro B
  induction B with
  | zero =>
    intro t₀ x₀ hB hex
    obtain ⟨hfeas, hsub⟩ := hπ t₀ x₀ x_des hex
    have hf := hfeas; rw [P.taskRelaxedMPCFeasible_def] at hf
    have hiff := P.mu_zero_eq_one_iff_next_eq_des hK hcost_nn hcost_zero hfeas (by linarith)
    rcases hf.2.1 0 hK with hμ0 | hμ1
    · exfalso
      have h1δ : 0 < 1 - δ := by linarith
      have hpsi1 : psiTraj 1 (π t₀ x₀ x_des).μ 1 = 1 := by simp [hμ0]
      have hdec := P.optCost_next_le_sub_stage hK hcost_nn hcost_zero hfeas; rw [hpsi1] at hdec
      have hdiv : P.optCost (t₀ + 1) (P.sys.A *ᵥ x₀ + P.sys.B *ᵥ (π t₀ x₀ x_des).u 0) 1 x_des /
          (1 - δ) + 1 ≤ P.optCost t₀ x₀ 1 x_des / (1 - δ) := by
        rw [div_add_one h1δ.ne', div_le_div_iff_of_pos_right h1δ]
        linarith [hcost_nn ((π t₀ x₀ x_des).u 0)]
      have hfl := Nat.floor_mono hdiv
      rw [Nat.floor_add_one (div_nonneg (P.optCost_nonneg hcost_nn ..) h1δ.le)] at hfl; omega
    · refine ⟨1, le_rfl, by omega, by simp [innerStepPolicy, waypointInnerStep_def, hμ1,
        hiff.mp hμ1], fun k hk ↦ ?_⟩
      obtain rfl : k = 0 := by omega
      exact ⟨rfl, (Nat.add_zero t₀).symm, rfl, by simpa using hfeas⟩
  | succ B ih =>
    intro t₀ x₀ hB hex
    obtain ⟨hfeas, hsub⟩ := hπ t₀ x₀ x_des hex
    have hf := hfeas; rw [P.taskRelaxedMPCFeasible_def] at hf
    have hiff := P.mu_zero_eq_one_iff_next_eq_des hK hcost_nn hcost_zero hfeas (by linarith)
    rcases hf.2.1 0 hK with hμ0 | hμ1
    · have h1δ : 0 < 1 - δ := by linarith
      let x₁ := P.sys.A *ᵥ x₀ + P.sys.B *ᵥ (π t₀ x₀ x_des).u 0
      have hx₁_ne : x₁ ≠ x_des := fun heq ↦ by linarith [hiff.mpr heq]
      have hpsi1 : psiTraj 1 (π t₀ x₀ x_des).μ 1 = 1 := by simp [hμ0]
      have hstep1 : innerStepPolicy P.sys x_des π ⟨W, t₀, x₀, 1⟩ = ⟨W, t₀ + 1, x₁, 1⟩ := by
        simp [innerStepPolicy, waypointInnerStep_def, x₁, hx₁_ne, hμ0]
      have hdec := P.optCost_next_le_sub_stage hK hcost_nn hcost_zero hfeas; rw [hpsi1] at hdec
      have hdiv : P.optCost (t₀ + 1) x₁ 1 x_des / (1 - δ) + 1 ≤
          P.optCost t₀ x₀ 1 x_des / (1 - δ) := by
        rw [div_add_one h1δ.ne', div_le_div_iff_of_pos_right h1δ]
        linarith [hcost_nn ((π t₀ x₀ x_des).u 0)]
      have hfl := Nat.floor_mono hdiv
      rw [Nat.floor_add_one (div_nonneg (P.optCost_nonneg hcost_nn ..) h1δ.le)] at hfl
      have hfeas1 := taskRelaxedMPCFeasible_shift hK hfeas; rw [hpsi1] at hfeas1
      obtain ⟨Δt', h1', hle', hend', hmid'⟩ := ih (t₀ + 1) x₁ (by omega) ⟨_, hfeas1⟩
      refine ⟨Δt' + 1, by omega, by omega, ?_, fun k hk ↦ ?_⟩
      · rw [Function.iterate_add_apply, Function.iterate_one, hstep1, hend']
        congr 1; omega
      · rcases k with _ | k
        · exact ⟨rfl, (Nat.add_zero t₀).symm, rfl, by simpa using hfeas⟩
        · rw [Function.iterate_add_apply, Function.iterate_one, hstep1]
          have hm := hmid' k (by omega)
          rwa [show t₀ + 1 + k = t₀ + (k + 1) by omega] at hm
    · refine ⟨1, le_rfl, by omega, by simp [innerStepPolicy, waypointInnerStep_def, hμ1,
        hiff.mp hμ1], fun k hk ↦ ?_⟩
      obtain rfl : k = 0 := by omega
      exact ⟨rfl, (Nat.add_zero t₀).symm, rfl, by simpa using hfeas⟩

/-- Single-segment finite-time completion of the inner loop for any exact optimal policy family,
terminating in `Δt ≤ ⌊J_{t₀}^*⌋₊ + 1` steps with `visited = W + 1` and EVaR safety. -/
theorem waypointInnerStep_terminates_of_optimalPolicy {P : TaskMPCProblem nx nu ny L J m}
    (hK : 0 < P.horizon) (hcost_nn : ∀ u, 0 ≤ P.controlCost u) (hcost_zero : P.controlCost 0 = 0)
    (hα : P.alpha ∈ Set.Ioo (0 : ℝ) 1)
    (hc : ∀ (l : L) (i : Fin (m l)), (P.obstacle l).normal i ≠ 0)
    (hp_pos : ∀ (l : L) (t : ℕ) (j : J), 0 < (P.scen l t).pmf j)
    {π : ℕ → (Fin nx → ℝ) → (Fin nx → ℝ) → TaskMPCCert nu L J m} (hπ : P.IsOptimalPolicy π)
    (W t₀ : ℕ) {w_src w_dst : Fin nx → ℝ} (hreach : P.IsKStepReachable t₀ w_src w_dst) :
    ∃ Δt : ℕ, 1 ≤ Δt ∧ Δt ≤ ⌊P.optCost t₀ w_src 1 w_dst⌋₊ + 1 ∧
      (fun s ↦ waypointInnerStep P.sys w_dst s (π s.time s.state w_dst))^[Δt]
        ⟨W, t₀, w_src, 1⟩ = ⟨W + 1, t₀ + Δt, w_dst, 0⟩ ∧
      ∀ k < Δt,
        let sk := (fun s ↦ waypointInnerStep P.sys w_dst s (π s.time s.state w_dst))^[k]
          ⟨W, t₀, w_src, 1⟩
        let ck := π (t₀ + k) sk.state w_dst
        sk.visited = W ∧ sk.time = t₀ + k ∧ sk.psi = 1 ∧
          sk.state ∈ P.stateSet ∧ ck.u 0 ∈ P.controlSet ∧
          ∀ l : L, finEVaR (P.scen l (t₀ + k)).pmf P.alpha (fun j ↦ safeSetDist
            (P.sys.outputVec sk.state (ck.u 0)) ((P.obstacle l).movedSafeSet
              ((P.scen l (t₀ + k)).rot j) ((P.scen l (t₀ + k)).trans j))) ≤ P.eps l := by
  obtain ⟨c₀, hc₀, _⟩ := P.isKStepReachable_iff.mp hreach
  have hsub0 : IsSuboptPolicy P 0 π :=
    fun t x xd hex ↦ ⟨(hπ t x xd hex).1, by linarith [(hπ t x xd hex).2]⟩
  obtain ⟨Δt, h1, hle, hend, hmid⟩ := innerStep_terminates_aux hK hcost_nn hcost_zero
    (by norm_num : (0 : ℝ) < 1) hsub0 W w_dst
    ⌊P.optCost t₀ w_src 1 w_dst / (1 - 0)⌋₊ t₀ w_src le_rfl ⟨c₀, hc₀⟩
  rw [sub_zero, div_one] at hle
  exact ⟨Δt, h1, hle, hend, fun k hk ↦
    let ⟨hW, ht, hpsi, hfk⟩ := hmid k hk
    ⟨hW, ht, hpsi, stage0_safety hK hα hc (fun l j ↦ hp_pos l (t₀ + k) j) hfk⟩⟩

/-- Unconditional single-segment finite-time completion via `P.halfOptPolicy` in at most
`⌊2 * J_{t₀}^*⌋₊ + 1` steps with `visited = W + 1` and EVaR safety at every step. -/
theorem waypointInnerStep_terminates_halfOptPolicy {P : TaskMPCProblem nx nu ny L J m}
    (hK : 0 < P.horizon) (hcost_nn : ∀ u, 0 ≤ P.controlCost u) (hcost_zero : P.controlCost 0 = 0)
    (hα : P.alpha ∈ Set.Ioo (0 : ℝ) 1)
    (hc : ∀ (l : L) (i : Fin (m l)), (P.obstacle l).normal i ≠ 0)
    (hp_pos : ∀ (l : L) (t : ℕ) (j : J), 0 < (P.scen l t).pmf j)
    (W t₀ : ℕ) {w_src w_dst : Fin nx → ℝ} (hreach : P.IsKStepReachable t₀ w_src w_dst) :
    ∃ Δt : ℕ, 1 ≤ Δt ∧ Δt ≤ ⌊2 * P.optCost t₀ w_src 1 w_dst⌋₊ + 1 ∧
      (fun s ↦ waypointInnerStep P.sys w_dst s (P.halfOptPolicy s.time s.state w_dst))^[Δt]
        ⟨W, t₀, w_src, 1⟩ = ⟨W + 1, t₀ + Δt, w_dst, 0⟩ ∧
      ∀ k < Δt,
        let sk :=
          (fun s ↦ waypointInnerStep P.sys w_dst s (P.halfOptPolicy s.time s.state w_dst))^[k]
            ⟨W, t₀, w_src, 1⟩
        let ck := P.halfOptPolicy (t₀ + k) sk.state w_dst
        sk.visited = W ∧ sk.time = t₀ + k ∧ sk.psi = 1 ∧
          sk.state ∈ P.stateSet ∧ ck.u 0 ∈ P.controlSet ∧
          ∀ l : L, finEVaR (P.scen l (t₀ + k)).pmf P.alpha (fun j ↦ safeSetDist
            (P.sys.outputVec sk.state (ck.u 0)) ((P.obstacle l).movedSafeSet
              ((P.scen l (t₀ + k)).rot j) ((P.scen l (t₀ + k)).trans j))) ≤ P.eps l := by
  obtain ⟨c₀, hc₀, _⟩ := P.isKStepReachable_iff.mp hreach
  obtain ⟨Δt, h1, hle, hend, hmid⟩ := innerStep_terminates_aux hK hcost_nn hcost_zero
    (by norm_num : (1 / 2 : ℝ) < 1) (isSuboptPolicy_halfOptPolicy P) W w_dst
    ⌊P.optCost t₀ w_src 1 w_dst / (1 - 1 / 2)⌋₊ t₀ w_src le_rfl ⟨c₀, hc₀⟩
  have hmul : P.optCost t₀ w_src 1 w_dst / (1 - 1 / 2) = 2 * P.optCost t₀ w_src 1 w_dst := by ring
  rw [hmul] at hle
  exact ⟨Δt, h1, hle, hend, fun k hk ↦
    let ⟨hW, ht, hpsi, hfk⟩ := hmid k hk
    ⟨hW, ht, hpsi, stage0_safety hK hα hc (fun l j ↦ hp_pos l (t₀ + k) j) hfk⟩⟩

private lemma waypointAlgStep_segment {P : TaskMPCProblem nx nu ny L J m} (hK : 0 < P.horizon)
    (hcost_nn : ∀ u, 0 ≤ P.controlCost u) (hcost_zero : P.controlCost 0 = 0) {δ : ℝ}
    (hδ : δ < 1) {π : ℕ → (Fin nx → ℝ) → (Fin nx → ℝ) → TaskMPCCert nu L J m}
    (hπ : IsSuboptPolicy P δ π) {N : ℕ} (j : Fin N) (w : Fin (N + 1) → Fin nx → ℝ)
    (t₀ : ℕ) (hreach : P.IsKStepReachable t₀ (w j.castSucc) (w j.succ)) :
    ∃ Δt : ℕ, 1 ≤ Δt ∧
      (waypointAlgStep P.sys w π)^[Δt] ⟨j.1, t₀, w j.castSucc, 1⟩ =
        ⟨j.1 + 1, t₀ + Δt, w j.succ, if j.1 + 1 < N then 1 else 0⟩ ∧
      ∀ r < Δt,
        let sr := (waypointAlgStep P.sys w π)^[r] ⟨j.1, t₀, w j.castSucc, 1⟩
        sr.visited = j.1 ∧ sr.time = t₀ + r ∧ sr.psi = 1 ∧
          P.TaskRelaxedMPCFeasible (t₀ + r) sr.state 1 (w j.succ)
            (π (t₀ + r) sr.state (w j.succ)) := by
  let s₀ : WaypointAlgState nx := ⟨j.1, t₀, w j.castSucc, 1⟩
  obtain ⟨c₀, hc₀, _⟩ := P.isKStepReachable_iff.mp hreach
  obtain ⟨Δt, h1, _, hend, hmid⟩ := innerStep_terminates_aux hK hcost_nn hcost_zero hδ hπ j.1
    (w j.succ) ⌊P.optCost t₀ (w j.castSucc) 1 (w j.succ) / (1 - δ)⌋₊ t₀ (w j.castSucc) le_rfl
    ⟨c₀, hc₀⟩
  have halign : ∀ r < Δt, (waypointAlgStep P.sys w π)^[r] s₀ =
      (innerStepPolicy P.sys (w j.succ) π)^[r] s₀ := fun r hr ↦ by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [Function.iterate_succ_apply', ih (by omega), Function.iterate_succ_apply']
      obtain ⟨hWr, _, hpsir, _⟩ := hmid r (by omega)
      obtain ⟨_, _, hpsi_succ, _⟩ := hmid (r + 1) hr
      rw [Function.iterate_succ_apply'] at hpsi_succ
      rw [waypointAlgStep_eq_of_active P.sys w π _ (hWr ▸ j.2) (by linarith)]
      have hxdes : w ⟨((innerStepPolicy P.sys (w j.succ) π)^[r] s₀).visited + 1,
          Nat.succ_lt_succ (hWr ▸ j.2)⟩ = w j.succ := congrArg w (Fin.ext (congrArg (· + 1) hWr))
      dsimp only; rw [hxdes]
      change (if (innerStepPolicy P.sys (w j.succ) π _).psi = 0 then _ else _) = _
      rw [ite_eq_right (by linarith)]; rfl
  refine ⟨Δt, h1, ?_, fun r hr ↦ by rw [halign r hr]; exact hmid r hr⟩
  obtain ⟨Δt', rfl⟩ := Nat.exists_eq_add_one.mpr h1
  rw [Function.iterate_succ_apply', halign Δt' (by omega)]
  obtain ⟨hW', _, hpsi', _⟩ := hmid Δt' (by omega)
  rw [Function.iterate_succ_apply'] at hend
  rw [waypointAlgStep_eq_of_active P.sys w π _ (hW' ▸ j.2) (by linarith)]
  have hxdes : w ⟨((innerStepPolicy P.sys (w j.succ) π)^[Δt'] s₀).visited + 1,
      Nat.succ_lt_succ (hW' ▸ j.2)⟩ = w j.succ := congrArg w (Fin.ext (congrArg (· + 1) hW'))
  dsimp only; rw [hxdes]
  change (let s' :=
      innerStepPolicy P.sys (w j.succ) π ((innerStepPolicy P.sys (w j.succ) π)^[Δt'] s₀)
    if s'.psi = 0 then
      if hWn : s'.visited < N then ⟨s'.visited, s'.time, w ⟨s'.visited, Nat.lt_succ_of_lt hWn⟩, 1⟩
      else s'
    else s') = _
  rw [hend]; dsimp only; rw [ite_eq_left rfl]
  by_cases hWn : j.1 + 1 < N <;> simp [hWn]; rfl

private theorem waypointAlg_terminates_of_suboptPolicy {P : TaskMPCProblem nx nu ny L J m}
    (hK : 0 < P.horizon) (hcost_nn : ∀ u, 0 ≤ P.controlCost u) (hcost_zero : P.controlCost 0 = 0)
    {δ : ℝ} (hδ : δ < 1) {π : ℕ → (Fin nx → ℝ) → (Fin nx → ℝ) → TaskMPCCert nu L J m}
    (hπ : IsSuboptPolicy P δ π) {N : ℕ} (w : Fin (N + 1) → Fin nx → ℝ)
    (hreach : ∀ (j : Fin N) (t : ℕ), P.IsKStepReachable t (w j.castSucc) (w j.succ)) :
    ∃ (T : ℕ) (τ : Fin (N + 1) → ℕ),
      let u := waypointAlgControl P.sys w π
      StrictMono τ ∧ τ 0 = 0 ∧ τ (Fin.last N) = T ∧
        (waypointAlgStep P.sys w π)^[T] (waypointAlgInit w) = ⟨N, T, w (Fin.last N), 0⟩ ∧
        (∀ j : Fin (N + 1), P.sys.stateTraj (w 0) u (τ j) = w j) ∧
        ∀ s < T, ∃ j : Fin N,
          let cs := π s (P.sys.stateTraj (w 0) u s) (w j.succ)
          u s = cs.u 0 ∧
            P.TaskRelaxedMPCFeasible s (P.sys.stateTraj (w 0) u s) 1 (w j.succ) cs := by
  let step := waypointAlgStep P.sys w π
  let sInit := waypointAlgInit w
  have hind : ∀ (k : ℕ) (hk : k ≤ N), ∃ τ : Fin (k + 1) → ℕ,
      StrictMono τ ∧ τ 0 = 0 ∧
      (∀ j : Fin (k + 1), step^[τ j] sInit =
        ⟨j.1, τ j, w (Fin.castLE (Nat.add_le_add_right hk 1) j), if j.1 < N then 1 else 0⟩) ∧
      ∀ s < τ (Fin.last k), ∃ j : Fin N, j.1 < k ∧
        (step^[s] sInit).visited = j.1 ∧ (step^[s] sInit).time = s ∧ (step^[s] sInit).psi = 1 ∧
        P.TaskRelaxedMPCFeasible s (step^[s] sInit).state 1 (w j.succ)
          (π s (step^[s] sInit).state (w j.succ)) := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨fun _ ↦ 0, fun a b hab ↦ by omega, rfl,
        fun j ↦ by obtain rfl : j = 0 := Fin.ext (by omega); rfl, fun s hs ↦ by simp at hs⟩
    | succ k ih =>
      obtain ⟨τk, hmono, h0, hvisit, hact⟩ := ih (by omega)
      set Tk := τk (Fin.last k)
      let jk : Fin N := ⟨k, hk⟩
      have hstart : step^[Tk] sInit = ⟨k, Tk, w jk.castSucc, 1⟩ := by
        have hv := hvisit (Fin.last k)
        have hcast : Fin.castLE (Nat.add_le_add_right (by omega : k ≤ N) 1) (Fin.last k) =
            jk.castSucc := Fin.ext rfl
        rw [hcast] at hv; simpa [Fin.val_last, show k < N by omega] using hv
      obtain ⟨Δt, h1, hend, hseg⟩ :=
        waypointAlgStep_segment hK hcost_nn hcost_zero hδ hπ jk w Tk (hreach jk Tk)
      let τ' : Fin (k + 2) → ℕ := fun j ↦ if hj : j.1 < k + 1 then τk ⟨j.1, hj⟩ else Tk + Δt
      refine ⟨τ', fun a b hab ↦ ?_, by simp [τ', h0], fun j ↦ ?_, fun s hs ↦ ?_⟩
      · dsimp [τ']; split_ifs with ha hb hb
        · exact hmono (Fin.mk_lt_mk.mpr hab)
        · have hle : τk ⟨a.1, ha⟩ ≤ Tk := hmono.monotone (Fin.le_last _); omega
        · omega
        · omega
      · by_cases hj : j.1 < k + 1
        · have hτj : τ' j = τk ⟨j.1, hj⟩ := dite_eq_left hj
          have hcast : Fin.castLE (Nat.add_le_add_right hk 1) j =
              Fin.castLE (Nat.add_le_add_right (by omega : k ≤ N) 1) ⟨j.1, hj⟩ := Fin.ext rfl
          rw [hτj, hcast]
          exact hvisit ⟨j.1, hj⟩
        · have hj_eq : j.1 = k + 1 := by omega
          have hτj : τ' j = Tk + Δt := dite_eq_right hj
          have hcast : Fin.castLE (Nat.add_le_add_right hk 1) j = jk.succ := Fin.ext hj_eq
          rw [hτj, hcast]
          conv_lhs => rw [Nat.add_comm Tk Δt, Function.iterate_add_apply, hstart]
          simpa [step, hj_eq, jk] using hend
      · rw [show τ' (Fin.last (k + 1)) = Tk + Δt by simp [τ']] at hs
        rcases lt_or_ge s Tk with hlt | hge
        · obtain ⟨j, hjk, hvs, hts, hpsis, hfs⟩ := hact s hlt
          exact ⟨j, by omega, hvs, hts, hpsis, hfs⟩
        · obtain ⟨hvr, htr, hpsir, hfr⟩ := hseg (s - Tk) (by omega)
          have hiter : step^[s] sInit = step^[s - Tk] ⟨k, Tk, w jk.castSucc, 1⟩ := by
            rw [← hstart, ← Function.iterate_add_apply, show s - Tk + Tk = s by omega]
          have hts : Tk + (s - Tk) = s := by omega
          rw [hts] at htr hfr; rw [← hiter] at hvr htr hpsir hfr
          exact ⟨jk, Nat.lt_succ_self k, hvr, htr, hpsir, hfr⟩
  obtain ⟨τ, hmono, h0, hvisit, hact⟩ := hind N le_rfl
  set T := τ (Fin.last N)
  let u := waypointAlgControl P.sys w π
  have htraj : ∀ s ≤ T, (step^[s] sInit).state = P.sys.stateTraj (w 0) u s := fun s hs ↦ by
    induction s with
    | zero => rw [P.sys.stateTraj_zero]; rfl
    | succ s ihs =>
      obtain ⟨j, _, hvs, hts, hpsis, hfs⟩ := hact s (by omega)
      have hWs : (step^[s] sInit).visited < N := hvs ▸ j.2
      have hjsucc :
          (⟨(step^[s] sInit).visited + 1, Nat.succ_lt_succ hWs⟩ : Fin (N + 1)) = j.succ :=
        Fin.ext (by simp [hvs])
      have hu_s : u s = (π s (step^[s] sInit).state (w j.succ)).u 0 := by
        simp [u, waypointAlgControl_def, step, sInit, hWs, hjsucc, hts]
      rw [Function.iterate_succ_apply', P.sys.stateTraj_succ, ← ihs (by omega), hu_s]
      change (waypointAlgStep P.sys w π (step^[s] sInit)).state = _
      rw [waypointAlgStep_eq_of_active P.sys w π (step^[s] sInit) hWs (by linarith)]
      dsimp only; rw [hjsucc, hts]
      set cs := π s (step^[s] sInit).state (w j.succ)
      set s' := waypointInnerStep P.sys (w j.succ) (step^[s] sInit) cs
      split_ifs with hpsi0 hWn
      · have hμ1 : cs.μ 0 = 1 := by
          have h := hpsi0; simp [s', waypointInnerStep_def, hpsis] at h; linarith
        have hf := hfs; rw [P.taskRelaxedMPCFeasible_def] at hf
        have hnext : P.sys.A *ᵥ (step^[s] sInit).state + P.sys.B *ᵥ cs.u 0 = w j.succ := by
          have h1 := hf.2.2.2.2.1 0 hK hμ1
          rwa [P.sys.stateTraj_succ, P.sys.stateTraj_zero] at h1
        have hWv : s'.visited = j.1 + 1 := by simp [s', waypointInnerStep_def, hnext, hvs]
        change w ⟨s'.visited, Nat.lt_succ_of_lt hWn⟩ = _
        rw [show (⟨s'.visited, Nat.lt_succ_of_lt hWn⟩ : Fin (N + 1)) = j.succ from Fin.ext hWv]
        exact hnext.symm
      · rfl
      · rfl
  refine ⟨T, τ, hmono, h0, rfl, by simpa [T] using hvisit (Fin.last N), fun j ↦ ?_, fun s hs ↦ ?_⟩
  · rw [← htraj (τ j) (hmono.monotone (Fin.le_last j)), hvisit j]; rfl
  · obtain ⟨j, _, hvs, hts, _, hfs⟩ := hact s hs
    have hWs : (step^[s] sInit).visited < N := hvs ▸ j.2
    have hjsucc :
        (⟨(step^[s] sInit).visited + 1, Nat.succ_lt_succ hWs⟩ : Fin (N + 1)) = j.succ :=
      Fin.ext (by simp [hvs])
    have hst := htraj s hs.le
    exact ⟨j, by simp [u, waypointAlgControl_def, step, sInit, hWs, hjsucc, hts, hst], hst ▸ hfs⟩

/-- Multi-waypoint finite-time completion and EVaR safety for any exact optimal solver under
uniform `K`-step reachability across all `N` segments. -/
theorem waypointAlg_terminates_of_optimalPolicy {P : TaskMPCProblem nx nu ny L J m}
    (hK : 0 < P.horizon) (hcost_nn : ∀ u, 0 ≤ P.controlCost u) (hcost_zero : P.controlCost 0 = 0)
    (hα : P.alpha ∈ Set.Ioo (0 : ℝ) 1)
    (hc : ∀ (l : L) (i : Fin (m l)), (P.obstacle l).normal i ≠ 0)
    (hp_pos : ∀ (l : L) (t : ℕ) (j : J), 0 < (P.scen l t).pmf j)
    {π : ℕ → (Fin nx → ℝ) → (Fin nx → ℝ) → TaskMPCCert nu L J m} (hπ : P.IsOptimalPolicy π)
    {N : ℕ} (w : Fin (N + 1) → Fin nx → ℝ)
    (hreach : ∀ (j : Fin N) (t : ℕ), P.IsKStepReachable t (w j.castSucc) (w j.succ)) :
    ∃ (T : ℕ) (τ : Fin (N + 1) → ℕ),
      let u := waypointAlgControl P.sys w π
      StrictMono τ ∧ τ 0 = 0 ∧ τ (Fin.last N) = T ∧
        (waypointAlgStep P.sys w π)^[T] (waypointAlgInit w) = ⟨N, T, w (Fin.last N), 0⟩ ∧
        (∀ j : Fin (N + 1), P.sys.stateTraj (w 0) u (τ j) = w j) ∧
        ∀ s < T, P.sys.stateTraj (w 0) u s ∈ P.stateSet ∧ u s ∈ P.controlSet ∧
          ∀ l : L, finEVaR (P.scen l s).pmf P.alpha (fun j ↦ safeSetDist
            (P.sys.outputTraj (w 0) u s) ((P.obstacle l).movedSafeSet
              ((P.scen l s).rot j) ((P.scen l s).trans j))) ≤ P.eps l := by
  have hsub0 : IsSuboptPolicy P 0 π :=
    fun t x xd hex ↦ ⟨(hπ t x xd hex).1, by linarith [(hπ t x xd hex).2]⟩
  obtain ⟨T, τ, hmono, h0, hT, hend, hw, hstep⟩ := waypointAlg_terminates_of_suboptPolicy hK
    hcost_nn hcost_zero (by norm_num : (0 : ℝ) < 1) hsub0 w hreach
  refine ⟨T, τ, hmono, h0, hT, hend, hw, fun s hs ↦ ?_⟩
  obtain ⟨_, hu_eq, hfs⟩ := hstep s hs
  obtain ⟨hx, hu, hev⟩ := stage0_safety hK hα hc (fun l j ↦ hp_pos l s j) hfs
  exact ⟨hx, hu_eq ▸ hu, fun l ↦ by rw [P.sys.outputTraj_apply, hu_eq]; exact hev l⟩

/-- Unconditional finite-time multi-waypoint traversal generated by `P.halfOptPolicy` with
closed-loop state, control, and `finEVaR` obstacle-safety guarantees at every step `s < T`. -/
theorem exists_waypoint_control_sequence {P : TaskMPCProblem nx nu ny L J m}
    (hK : 0 < P.horizon) (hcost_nn : ∀ u, 0 ≤ P.controlCost u) (hcost_zero : P.controlCost 0 = 0)
    (hα : P.alpha ∈ Set.Ioo (0 : ℝ) 1)
    (hc : ∀ (l : L) (i : Fin (m l)), (P.obstacle l).normal i ≠ 0)
    (hp_pos : ∀ (l : L) (t : ℕ) (j : J), 0 < (P.scen l t).pmf j)
    {N : ℕ} (w : Fin (N + 1) → Fin nx → ℝ)
    (hreach : ∀ (j : Fin N) (t : ℕ), P.IsKStepReachable t (w j.castSucc) (w j.succ)) :
    ∃ (T : ℕ) (τ : Fin (N + 1) → ℕ),
      let u := waypointAlgControl P.sys w P.halfOptPolicy
      StrictMono τ ∧ τ 0 = 0 ∧ τ (Fin.last N) = T ∧
        (waypointAlgStep P.sys w P.halfOptPolicy)^[T] (waypointAlgInit w) =
          ⟨N, T, w (Fin.last N), 0⟩ ∧
        (∀ j : Fin (N + 1), P.sys.stateTraj (w 0) u (τ j) = w j) ∧
        ∀ s < T, P.sys.stateTraj (w 0) u s ∈ P.stateSet ∧ u s ∈ P.controlSet ∧
          ∀ l : L, finEVaR (P.scen l s).pmf P.alpha (fun j ↦ safeSetDist
            (P.sys.outputTraj (w 0) u s) ((P.obstacle l).movedSafeSet
              ((P.scen l s).rot j) ((P.scen l s).trans j))) ≤ P.eps l := by
  obtain ⟨T, τ, hmono, h0, hT, hend, hw, hstep⟩ := waypointAlg_terminates_of_suboptPolicy hK
    hcost_nn hcost_zero (by norm_num : (1 / 2 : ℝ) < 1) (isSuboptPolicy_halfOptPolicy P) w hreach
  refine ⟨T, τ, hmono, h0, hT, hend, hw, fun s hs ↦ ?_⟩
  obtain ⟨_, hu_eq, hfs⟩ := hstep s hs
  obtain ⟨hx, hu, hev⟩ := stage0_safety hK hα hc (fun l j ↦ hp_pos l s j) hfs
  exact ⟨hx, hu_eq ▸ hu, fun l ↦ by rw [P.sys.outputTraj_apply, hu_eq]; exact hev l⟩

/-- Stationary-obstacle specialization of unconditional multi-waypoint completion requiring only
initial `t = 0` `K`-step reachability across consecutive waypoints. -/
theorem exists_waypoint_control_sequence_of_stationary {P : TaskMPCProblem nx nu ny L J m}
    (hK : 0 < P.horizon) (hcost_nn : ∀ u, 0 ≤ P.controlCost u) (hcost_zero : P.controlCost 0 = 0)
    {dist₀ : L → ObstacleScenarioDist J ny} (hstat : ∀ (l : L) (t : ℕ), P.scen l t = dist₀ l)
    (hα : P.alpha ∈ Set.Ioo (0 : ℝ) 1)
    (hc : ∀ (l : L) (i : Fin (m l)), (P.obstacle l).normal i ≠ 0)
    (hp_pos : ∀ (l : L) (j : J), 0 < (dist₀ l).pmf j) {N : ℕ} (w : Fin (N + 1) → Fin nx → ℝ)
    (hreach₀ : ∀ j : Fin N, P.IsKStepReachable 0 (w j.castSucc) (w j.succ)) :
    ∃ (T : ℕ) (τ : Fin (N + 1) → ℕ),
      let u := waypointAlgControl P.sys w P.halfOptPolicy
      StrictMono τ ∧ τ 0 = 0 ∧ τ (Fin.last N) = T ∧
        (waypointAlgStep P.sys w P.halfOptPolicy)^[T] (waypointAlgInit w) =
          ⟨N, T, w (Fin.last N), 0⟩ ∧
        (∀ j : Fin (N + 1), P.sys.stateTraj (w 0) u (τ j) = w j) ∧
        ∀ s < T, P.sys.stateTraj (w 0) u s ∈ P.stateSet ∧ u s ∈ P.controlSet ∧
          ∀ l : L, finEVaR (P.scen l s).pmf P.alpha (fun j ↦ safeSetDist
            (P.sys.outputTraj (w 0) u s) ((P.obstacle l).movedSafeSet
              ((P.scen l s).rot j) ((P.scen l s).trans j))) ≤ P.eps l :=
  exists_waypoint_control_sequence hK hcost_nn hcost_zero hα hc
    (fun l t j ↦ by rw [hstat l t]; exact hp_pos l j) w
    (fun j t ↦ (P.isKStepReachable_iff_zero_of_stationary hstat t _ _).mpr (hreach₀ j))

end WaypointConvergence

/-! ### Concrete 2D multi-waypoint motion-planning non-vacuity witness -/

private def rot90Mat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -1], ![1, 0]]
private def rot180Mat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, 0], ![0, -1]]

private lemma rot90Mat_mem_orthogonalGroup : rot90Mat ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j; fin_cases i <;> fin_cases j <;> simp [rot90Mat, Matrix.mul_apply, Fin.sum_univ_two]

private lemma rot180Mat_mem_orthogonalGroup : rot180Mat ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j; fin_cases i <;> fin_cases j <;> simp [rot180Mat, Matrix.mul_apply, Fin.sum_univ_two]

/-- Four-face compact unit square obstacle `[-1, 1]²` in `ℝ²`. -/
noncomputable def unitSquareObstacle2D : PolytopicObstacle 4 2 where
  center := 0
  normal i := WithLp.toLp 2 (match i with
    | ⟨0, _⟩ => ![1, 0] | ⟨1, _⟩ => ![-1, 0] | ⟨2, _⟩ => ![0, 1] | ⟨3, _⟩ => ![0, -1])
  offset _ := 1

/-- Two-scenario 2D obstacle distribution with `binaryPrior (3/4)` and `90°`/`180°` rotations. -/
noncomputable def planarSquareScenarioDist : ObstacleScenarioDist (Fin 2) 2 where
  rot j := if j = 0 then ⟨rot90Mat, rot90Mat_mem_orthogonalGroup⟩
    else ⟨rot180Mat, rot180Mat_mem_orthogonalGroup⟩
  trans j := WithLp.toLp 2 (if j = 0 then ![-2, 0] else ![0, -2])
  pmf := ProbabilityTheory.binaryPrior (3 / 4)
  isProbDist_pmf := ProbabilityTheory.isProbDist_binaryPrior (by norm_num) (by norm_num)

/-- Concrete 2D (`nx = nu = ny = 2`), `K = 2` motion-planning problem with quadratic control cost,
bounded state/control boxes, a 4-face square obstacle, and `α = 1/2`. -/
noncomputable def planarWaypointProblem : TaskMPCProblem 2 2 2 Unit (Fin 2) (fun _ ↦ 4) where
  sys := { A := 1, B := 1, C := 1, D := 0 }
  obstacle _ := unitSquareObstacle2D
  scen _ _ := planarSquareScenarioDist
  stateSet := {x | ∀ r : Fin 2, |x r| ≤ 10}
  controlSet := {u | ∀ r : Fin 2, |u r| ≤ 2}
  controlCost u := ∑ i : Fin 2, (u i) ^ 2
  horizon := 2
  alpha := 1 / 2
  eps _ := 1 / 25
  bigM := 20

/-- Three distinct planar waypoints `(4, 0)`, `(4, 3)`, and `(1, 3)` in `ℝ²`. -/
def planarWaypoints : Fin 3 → Fin 2 → ℝ
  | ⟨0, _⟩ => ![4, 0] | ⟨1, _⟩ => ![4, 3] | ⟨2, _⟩ => ![1, 3]

private lemma planar_two_step_reachable {w_src w_dst step_u : Fin 2 → ℝ}
    (hstep : w_src + step_u + step_u = w_dst) (hu_box : ∀ r : Fin 2, |step_u r| ≤ 2)
    (hx0 : 0 ≤ w_src 0 ∧ w_src 0 ≤ 4 ∧ 0 ≤ w_src 1 ∧ w_src 1 ≤ 4)
    (hx1 : 0 ≤ (w_src + step_u) 0 ∧ (w_src + step_u) 0 ≤ 4 ∧
      0 ≤ (w_src + step_u) 1 ∧ (w_src + step_u) 1 ≤ 4) :
    planarWaypointProblem.IsKStepReachable 0 w_src w_dst := by
  let d₀ : EvarDualCert (Fin 2) := ⟨0, 0, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩
  have hd₀ : d₀.Feasible (fun _ ↦ 0) :=
    (d₀.feasible_iff _).mpr ⟨le_rfl, fun _ ↦ by simp [d₀], fun _ ↦ by simp [d₀],
      fun _ ↦ expTriple_mem_paperDualExpCone_explicit_iff.mpr (Or.inr ⟨rfl, le_rfl, le_rfl⟩)⟩
  let γ₀ : Fin 4 → ℝ := fun i ↦ if i = ⟨3, by decide⟩ then 0 else 1
  have hγ_bm : ∀ (x : Fin 2 → ℝ), (0 ≤ x 0 ∧ x 0 ≤ 4 ∧ 0 ≤ x 1 ∧ x 1 ≤ 4) →
      ∀ j : Fin 2, SatisfiesObstacleBigM unitSquareObstacle2D (planarSquareScenarioDist.rot j)
        (planarSquareScenarioDist.trans j) (WithLp.toLp 2 x) 0 20 γ₀ := by
    intro x ⟨hx0_lo, hx0_hi, hx1_lo, hx1_hi⟩ j
    rw [satisfiesObstacleBigM_iff]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, by norm_num [Fin.sum_univ_four, γ₀]⟩
    · dsimp [γ₀]
      split_ifs <;> [exact Optimization.isBinary_zero; exact Optimization.isBinary_one]
    · rw [faceRayLHS_eq, zero_mul, add_zero, rigidMoveInv_apply,
        EuclideanSpace.inner_eq_star_dotProduct]
      fin_cases j <;> fin_cases i <;>
        simp [unitSquareObstacle2D, planarSquareScenarioDist, rot90Mat, rot180Mat, γ₀,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> linarith
  let c : TaskMPCCert 2 Unit (Fin 2) (fun _ ↦ 4) :=
    ⟨fun _ ↦ step_u, fun k ↦ if k = 1 then 1 else 0, fun _ _ ↦ d₀, fun _ _ _ ↦ 0, fun _ _ _ ↦ γ₀⟩
  have htraj1 : planarWaypointProblem.sys.stateTraj w_src c.u 1 = w_src + step_u := by
    simp [planarWaypointProblem, c]
  have htraj2 : planarWaypointProblem.sys.stateTraj w_src c.u 2 = w_dst := by
    rw [planarWaypointProblem.sys.stateTraj_succ, htraj1]; simpa [planarWaypointProblem, c]
  refine ⟨c, (planarWaypointProblem.taskRelaxedMPCFeasible_def 0 w_src 1 w_dst c).mpr
    ⟨Optimization.isBinary_one, fun k _ ↦ ?_, fun k hk ↦ ?_, by simp [planarWaypointProblem, c],
      fun k hk hμ1 ↦ ?_, fun k hk _ ↦ ?_⟩, htraj2⟩
  · dsimp [c]; split_ifs <;> [exact Optimization.isBinary_one; exact Optimization.isBinary_zero]
  · have hk2 : k ≤ 2 := hk; interval_cases k <;> simp [c]
  · have hk2 : k < 2 := hk
    interval_cases k <;> [simp [c] at hμ1; exact htraj2]
  · have hk2 : k < 2 := hk
    have hobj : d₀.obj planarSquareScenarioDist.pmf (1 / 2) ≤ 1 / 25 := by
      rw [EvarDualCert.obj_apply]; simp [d₀]
    interval_cases k
    · have hout0 : planarWaypointProblem.sys.outputTraj w_src c.u 0 = WithLp.toLp 2 w_src := by
        ext r; simp [planarWaypointProblem]
      refine ⟨fun r ↦ ?_, hu_box, fun _ ↦ ⟨hd₀, hobj, fun j ↦ ⟨le_rfl, ?_⟩⟩⟩
      · rw [planarWaypointProblem.sys.stateTraj_zero]
        fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
          exact abs_le.mpr ⟨by linarith, by linarith⟩
      · rw [hout0]; exact hγ_bm w_src hx0 j
    · have hout1 : planarWaypointProblem.sys.outputTraj w_src c.u 1 =
          WithLp.toLp 2 (w_src + step_u) := by
        ext r; rw [planarWaypointProblem.sys.outputTraj_apply, htraj1]
        simp [planarWaypointProblem]
      refine ⟨fun r ↦ ?_, hu_box, fun _ ↦ ⟨hd₀, hobj, fun j ↦ ⟨le_rfl, ?_⟩⟩⟩
      · rw [htraj1]; fin_cases r <;> exact abs_le.mpr ⟨by simp at hx1 ⊢; linarith,
          by simp at hx1 ⊢; linarith⟩
      · rw [hout1]; exact hγ_bm (w_src + step_u) hx1 j

/-- Joint non-vacuity of the 2D 2-segment waypoint-following MPC problem: nontrivial rotations,
positive `binaryPrior (3/4)` scenario weights, pairwise distinct waypoints, simultaneous
satisfaction of all hypotheses, and finite-time EVaR-safe closed-loop completion. -/
theorem planarWaypoint_nonvacuity :
    Function.Injective planarWaypoints ∧
      (planarSquareScenarioDist.rot 0).1 ≠ 1 ∧ (planarSquareScenarioDist.rot 1).1 ≠ 1 ∧
      0 < planarWaypointProblem.horizon ∧
      (∀ u, 0 ≤ planarWaypointProblem.controlCost u) ∧
      planarWaypointProblem.controlCost 0 = 0 ∧
      planarWaypointProblem.alpha ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ l i, (planarWaypointProblem.obstacle l).normal i ≠ 0) ∧
      (∀ l j, 0 < (planarWaypointProblem.scen l 0).pmf j) ∧
      (∀ j : Fin 2, planarWaypointProblem.IsKStepReachable 0
        (planarWaypoints j.castSucc) (planarWaypoints j.succ)) ∧
      ∃ (T : ℕ) (τ : Fin 3 → ℕ),
        let u := waypointAlgControl planarWaypointProblem.sys planarWaypoints
          planarWaypointProblem.halfOptPolicy
        StrictMono τ ∧ τ 0 = 0 ∧ τ (Fin.last 2) = T ∧
          (∀ j : Fin 3, planarWaypointProblem.sys.stateTraj (planarWaypoints 0) u (τ j) =
            planarWaypoints j) ∧
          ∀ s < T, planarWaypointProblem.sys.stateTraj (planarWaypoints 0) u s ∈
              planarWaypointProblem.stateSet ∧ u s ∈ planarWaypointProblem.controlSet ∧
            ∀ l : Unit, finEVaR (planarWaypointProblem.scen l s).pmf planarWaypointProblem.alpha
              (fun j ↦ safeSetDist (planarWaypointProblem.sys.outputTraj (planarWaypoints 0) u s)
                ((planarWaypointProblem.obstacle l).movedSafeSet
                  ((planarWaypointProblem.scen l s).rot j)
                  ((planarWaypointProblem.scen l s).trans j))) ≤
              planarWaypointProblem.eps l := by
  have hinj : Function.Injective planarWaypoints := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;>
      first | rfl | (exfalso; simp [planarWaypoints, funext_iff, Fin.forall_fin_two] at hab)
  have hrot0 : (planarSquareScenarioDist.rot 0).1 ≠ 1 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0; norm_num [planarSquareScenarioDist, rot90Mat] at h00
  have hrot1 : (planarSquareScenarioDist.rot 1).1 ≠ 1 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0; norm_num [planarSquareScenarioDist, rot180Mat] at h00
  have hK : 0 < planarWaypointProblem.horizon := by decide
  have hcost_nn : ∀ u, 0 ≤ planarWaypointProblem.controlCost u := fun u ↦ by
    dsimp [planarWaypointProblem]; exact Finset.sum_nonneg fun i _ ↦ sq_nonneg (u i)
  have hcost_zero : planarWaypointProblem.controlCost 0 = 0 := by simp [planarWaypointProblem]
  have hα : planarWaypointProblem.alpha ∈ Set.Ioo (0 : ℝ) 1 := by
    simp [planarWaypointProblem]; norm_num
  have hc : ∀ l (i : Fin 4), (planarWaypointProblem.obstacle l).normal i ≠ 0 := by
    intro _ i h0; have hf := congrArg WithLp.ofLp h0
    fin_cases i <;> simp [planarWaypointProblem, unitSquareObstacle2D, funext_iff,
      Fin.forall_fin_two] at hf
  have hp_pos : ∀ (l : Unit) (j : Fin 2), 0 < planarSquareScenarioDist.pmf j := by
    intro _ j; fin_cases j <;> norm_num [planarSquareScenarioDist]
  have hreach₀ : ∀ j : Fin 2, planarWaypointProblem.IsKStepReachable 0
      (planarWaypoints j.castSucc) (planarWaypoints j.succ) := by
    intro j; fin_cases j
    · exact planar_two_step_reachable (step_u := ![0, 3 / 2])
        (by ext r; fin_cases r <;> norm_num [planarWaypoints])
        (fun r ↦ by fin_cases r <;> norm_num)
        (by norm_num [planarWaypoints]) (by norm_num [planarWaypoints])
    · exact planar_two_step_reachable (step_u := ![-3 / 2, 0])
        (by ext r; fin_cases r <;> norm_num [planarWaypoints])
        (fun r ↦ by fin_cases r <;> norm_num)
        (by norm_num [planarWaypoints]) (by norm_num [planarWaypoints])
  obtain ⟨T, τ, hmono, h0, hT, _, hw, hsaf⟩ := exists_waypoint_control_sequence_of_stationary hK
    hcost_nn hcost_zero (dist₀ := fun _ ↦ planarSquareScenarioDist) (fun _ _ ↦ rfl) hα hc hp_pos
    planarWaypoints hreach₀
  exact ⟨hinj, hrot0, hrot1, hK, hcost_nn, hcost_zero, hα, hc, hp_pos, hreach₀,
    T, τ, hmono, h0, hT, hw, hsaf⟩

end Papers.arxiv_2011_11211
