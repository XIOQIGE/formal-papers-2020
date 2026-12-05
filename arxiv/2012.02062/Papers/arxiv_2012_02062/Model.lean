module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Víctor Blanco, Ricardo Gázquez, Marina
   Leal, "Reallocating and Sharing Health Equipments in Sanitary Emergency Situations: The
   COVID-19 Case in Spain", arXiv:2012.02062, https://arxiv.org/abs/2012.02062, DOI:
   https://doi.org/10.1007/s11750-022-00643-3. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_02062.Network

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Stochastic Multiperiod Health-Equipment Redistribution Model

Network parameters, stochastic demands, allocation plans, cumulative trajectories, constraints
`(C₁)`–`(C₆)`, structural/conservation/attainment theorems, without-redistribution baseline, and
two-hospital multi-period witness for Blanco, Gázquez, and Leal, *Reallocating and Sharing Health
Equipments in Sanitary Emergency Situations: The COVID-19 Case in Spain*.

## Main declarations

* `Papers.arxiv_2012_02062.SupplyNetwork`, `SupplyNetwork.withInitStock`,
  `ScenarioDistribution`, `ScenarioDistribution.single`, `pessimisticDemand`, `optimisticDemand`,
  `ScenarioDistribution.pessimistic`, `ScenarioDistribution.optimistic`, `AllocationPlan`,
  `AllocationPlan.zero`, `AllocationPlan.IsNoRedistribution`: parameters, scenarios, plans.
* `Papers.arxiv_2012_02062.cumStock`, `cumReceived`, `cumDelivered`, `prevDelivered`,
  `preDemandStock`, `excess`, `nonCoveredDemand`, `posNonCoveredDemand`: trajectories.
* `Papers.arxiv_2012_02062.ConstraintC1`–`ConstraintC6`, `IsBinaryLoad`, `IsFeasiblePlan`,
  `IsGloballyFeasible`: MILP constraints and feasibility predicates.
* `Papers.arxiv_2012_02062.load_eq_ite_of_c2`, `no_simultaneous_recv_send`,
  `no_bidirectional_load`, `self_load_eq_zero`, `self_ship_eq_zero`, `cumReceived_eq_irrefl`,
  `cumDelivered_eq_irrefl`, `prevDelivered_eq_irrefl`, `constraintC1_iff_irrefl`,
  `constraintC3_iff_irrefl`, `preDemandStock_nonneg_of_feasible`,
  `netInventory_nonneg_of_feasible`, `carryOverStock_nonneg_of_feasible`: structural/conservation.
* `Papers.arxiv_2012_02062.AllocationPlan.restrict`, `isFeasiblePlan_restrict_iff`,
  `finite_restricted_feasiblePlans`, `exists_isLeast_of_feasible`,
  `isFeasiblePlan_of_isNoRedistribution`, `exists_noRedistribution_feasible`,
  `twoHospitalNetwork`, `twoHospitalScenario`, `twoHospitalPlan`,
  `twoHospitalNoRedistPlan`, `twoHospital_spec`: truncation, attainment, baseline, and witness.

## Source correspondence

* `Redistribution_Arxiv.tex`, Sections 2–5 (lines 137–281, 397–405, 480–545, `(C₁)`–`(C₆)`,
  `(StochP)`).
-/

@[expose] public section

namespace Papers.arxiv_2012_02062

/-! ### Supply Network Parameters, Demand Scenarios, and Allocation Plans -/

section Parameters

/-- Supply-network parameters extending `WeightedDigraph V` with sharing groups `N_k`, initial
stocks `s_i^0 ≥ 0`, extra stocks `q_k^t`, load caps `Q_i`, sharing fractions `γ_i ∈ [0, 1]`,
delivery bounds `g_i ≥ 0`, and storage caps `a_i`. -/
@[ext]
structure SupplyNetwork (V P : Type*) extends WeightedDigraph V where
  /-- Regional or institutional groups `N_k ⊆ N` eligible to share extra stock `q_k^t`. -/
  groupNodes : P → Finset V
  /-- Initial stock `s_i^0 ≥ 0` at unit `i`. -/
  initStock : V → ℝ
  /-- Initial stocks are nonnegative. -/
  initStock_nonneg : ∀ i, 0 ≤ initStock i
  /-- Extra stock `q_k^t` shared among group `N_k` in period `t`. -/
  extraStock : P → ℕ → ℕ
  /-- Upper bound `Q_i ∈ ℝ ∪ {∞}` on distinct outgoing loads from unit `i` per period. -/
  maxLoads : V → WithTop ℝ
  /-- Fraction `γ_i ∈ [0, 1]` of excess stock unit `i` is willing to share. -/
  shareProp : V → ℝ
  /-- Sharing fractions are nonnegative. -/
  shareProp_nonneg : ∀ i, 0 ≤ shareProp i
  /-- Sharing fractions do not exceed `1`. -/
  shareProp_le_one : ∀ i, shareProp i ≤ 1
  /-- Maximum equipment quantity `g_i ≥ 0` per outgoing delivery from unit `i`. -/
  maxDeliveryQty : V → ℝ
  /-- Maximum delivery quantities are nonnegative. -/
  maxDeliveryQty_nonneg : ∀ i, 0 ≤ maxDeliveryQty i
  /-- Storage capacity `a_i ∈ ℝ ∪ {∞}` at unit `i`. -/
  storageCap : V → WithTop ℝ

namespace SupplyNetwork
variable {V P : Type*} (net : SupplyNetwork V P) (s₀ : V → ℝ) (hs₀ : ∀ i, 0 ≤ s₀ i)
/-- Updates the initial stock vector while preserving the graph, groups, and capacities. -/
def withInitStock : SupplyNetwork V P := { net with initStock := s₀, initStock_nonneg := hs₀ }
@[simp, grind =] theorem withInitStock_toWeightedDigraph :
    (net.withInitStock s₀ hs₀).toWeightedDigraph = net.toWeightedDigraph := rfl
@[simp, grind =] theorem withInitStock_groupNodes :
    (net.withInitStock s₀ hs₀).groupNodes = net.groupNodes := rfl
@[simp, grind =] theorem withInitStock_initStock : (net.withInitStock s₀ hs₀).initStock = s₀ := rfl
@[simp, grind =] theorem withInitStock_extraStock :
    (net.withInitStock s₀ hs₀).extraStock = net.extraStock := rfl
@[simp, grind =] theorem withInitStock_maxLoads :
    (net.withInitStock s₀ hs₀).maxLoads = net.maxLoads := rfl
@[simp, grind =] theorem withInitStock_shareProp :
    (net.withInitStock s₀ hs₀).shareProp = net.shareProp := rfl
@[simp, grind =] theorem withInitStock_maxDeliveryQty :
    (net.withInitStock s₀ hs₀).maxDeliveryQty = net.maxDeliveryQty := rfl
@[simp, grind =] theorem withInitStock_storageCap :
    (net.withInitStock s₀ hs₀).storageCap = net.storageCap := rfl
end SupplyNetwork

/-- Finite-support stochastic demand distribution `(d_i^{tω}, p^ω)` over scenario set `Ω`. -/
@[ext]
structure ScenarioDistribution (V Ω : Type*) [Fintype Ω] where
  /-- Equipment demand `d_i^{tω}` at unit `i`, period `t`, and scenario `ω`. -/
  demand : V → ℕ → Ω → ℝ
  /-- Demands are nonnegative. -/
  demand_nonneg : ∀ i t ω, 0 ≤ demand i t ω
  /-- Scenario probability `p^ω`. -/
  prob : Ω → ℝ
  /-- Scenario probabilities are nonnegative. -/
  prob_nonneg : ∀ ω, 0 ≤ prob ω
  /-- Scenario probabilities sum to `1`. -/
  sum_prob : ∑ ω, prob ω = 1

namespace ScenarioDistribution
variable {V Ω : Type*} [Fintype Ω] [DecidableEq Ω] (d : V → ℕ → Ω → ℝ)
  (hd : ∀ i t ω, 0 ≤ d i t ω) (ω₀ : Ω)
/-- Dirac scenario distribution concentrated at a single scenario `ω₀`. -/
def single : ScenarioDistribution V Ω where
  demand := d; demand_nonneg := hd; prob ω := if ω = ω₀ then 1 else 0
  prob_nonneg ω := by split_ifs <;> norm_num
  sum_prob := by simp
@[simp, grind =] theorem single_demand : (ScenarioDistribution.single d hd ω₀).demand = d := rfl
@[simp, grind =] theorem single_prob (ω : Ω) :
    (ScenarioDistribution.single d hd ω₀).prob ω = if ω = ω₀ then 1 else 0 := rfl
end ScenarioDistribution

/-- Pessimistic multiplicative demand perturbation `(1 + rPlus i) * d i t`. -/
def pessimisticDemand {V : Type*} (rPlus : V → ℝ) (d : V → ℕ → ℝ) (i : V) (t : ℕ) : ℝ :=
  (1 + rPlus i) * d i t

lemma pessimisticDemand_def {V : Type*} (rPlus : V → ℝ) (d : V → ℕ → ℝ) (i : V) (t : ℕ) :
    pessimisticDemand rPlus d i t = (1 + rPlus i) * d i t := rfl

/-- Optimistic multiplicative demand perturbation `(1 - rMinus i) * d i t`. -/
def optimisticDemand {V : Type*} (rMinus : V → ℝ) (d : V → ℕ → ℝ) (i : V) (t : ℕ) : ℝ :=
  (1 - rMinus i) * d i t

lemma optimisticDemand_def {V : Type*} (rMinus : V → ℝ) (d : V → ℕ → ℝ) (i : V) (t : ℕ) :
    optimisticDemand rMinus d i t = (1 - rMinus i) * d i t := rfl

section DemandPerturb
variable {V : Type*} {rPlus rMinus : V → ℝ} {d : V → ℕ → ℝ} {i : V} {t : ℕ}

/-- Nonnegativity of `pessimisticDemand` when `0 ≤ rPlus i` and `0 ≤ d i t`. -/
theorem pessimisticDemand_nonneg (hr : 0 ≤ rPlus i) (hd : 0 ≤ d i t) :
    0 ≤ pessimisticDemand rPlus d i t := mul_nonneg (by linarith) hd

/-- Pessimistic demand dominates nominal demand when `0 ≤ rPlus i` and `0 ≤ d i t`. -/
theorem le_pessimisticDemand (hr : 0 ≤ rPlus i) (hd : 0 ≤ d i t) :
    d i t ≤ pessimisticDemand rPlus d i t := by dsimp [pessimisticDemand]; nlinarith

/-- Nonnegativity of `optimisticDemand` when `rMinus i ≤ 1` and `0 ≤ d i t`. -/
theorem optimisticDemand_nonneg (hr : rMinus i ≤ 1) (hd : 0 ≤ d i t) :
    0 ≤ optimisticDemand rMinus d i t := mul_nonneg (by linarith) hd

/-- Optimistic demand is at most nominal demand when `0 ≤ rMinus i` and `0 ≤ d i t`. -/
theorem optimisticDemand_le (hr : 0 ≤ rMinus i) (hd : 0 ≤ d i t) :
    optimisticDemand rMinus d i t ≤ d i t := by dsimp [optimisticDemand]; nlinarith
end DemandPerturb

section PerturbedScen
variable {V Ω : Type*} [Fintype Ω] (scen : ScenarioDistribution V Ω)
/-- Pessimistically perturbed `ScenarioDistribution` scaling unit `i` by `1 + rPlus i`. -/
def ScenarioDistribution.pessimistic (rPlus : V → ℝ) (hr : ∀ i, 0 ≤ rPlus i) :
    ScenarioDistribution V Ω where
  demand i t ω := pessimisticDemand rPlus (fun i' t' ↦ scen.demand i' t' ω) i t
  demand_nonneg i t ω := pessimisticDemand_nonneg (hr i) (scen.demand_nonneg i t ω)
  prob := scen.prob; prob_nonneg := scen.prob_nonneg; sum_prob := scen.sum_prob
@[simp, grind =] theorem ScenarioDistribution.pessimistic_demand (rPlus : V → ℝ)
    (hr : ∀ i, 0 ≤ rPlus i) (i : V) (t : ℕ) (ω : Ω) :
    (scen.pessimistic rPlus hr).demand i t ω = (1 + rPlus i) * scen.demand i t ω := rfl
@[simp, grind =] theorem ScenarioDistribution.pessimistic_prob (rPlus : V → ℝ)
    (hr : ∀ i, 0 ≤ rPlus i) : (scen.pessimistic rPlus hr).prob = scen.prob := rfl
/-- Optimistically perturbed `ScenarioDistribution` scaling unit `i` by `1 - rMinus i`. -/
def ScenarioDistribution.optimistic (rMinus : V → ℝ) (hr : ∀ i, rMinus i ≤ 1) :
    ScenarioDistribution V Ω where
  demand i t ω := optimisticDemand rMinus (fun i' t' ↦ scen.demand i' t' ω) i t
  demand_nonneg i t ω := optimisticDemand_nonneg (hr i) (scen.demand_nonneg i t ω)
  prob := scen.prob; prob_nonneg := scen.prob_nonneg; sum_prob := scen.sum_prob
@[simp, grind =] theorem ScenarioDistribution.optimistic_demand (rMinus : V → ℝ)
    (hr : ∀ i, rMinus i ≤ 1) (i : V) (t : ℕ) (ω : Ω) :
    (scen.optimistic rMinus hr).demand i t ω = (1 - rMinus i) * scen.demand i t ω := rfl
@[simp, grind =] theorem ScenarioDistribution.optimistic_prob (rMinus : V → ℝ)
    (hr : ∀ i, rMinus i ≤ 1) : (scen.optimistic rMinus hr).prob = scen.prob := rfl
end PerturbedScen

/-- Decision variables `(s, x, y)` for a multiperiod sharing and redistribution plan. -/
@[ext]
structure AllocationPlan (V P : Type*) where
  /-- Equipment `s_{ik}^t` allocated to unit `i` from group `N_k` in period `t`. -/
  share : V → P → ℕ → ℕ
  /-- Equipment `x_{ij}^t` delivered from unit `i` to unit `j` in period `t`. -/
  ship : V → V → ℕ → ℕ
  /-- Load indicator `y_{ij}^t` for deliveries from unit `i` to unit `j` in period `t`. -/
  load : V → V → ℕ → ℕ

namespace AllocationPlan
variable {V P : Type*}
/-- Trivial all-zero allocation plan. -/
def zero : AllocationPlan V P where share _ _ _ := 0; ship _ _ _ := 0; load _ _ _ := 0
@[simp, grind =] theorem zero_share (i : V) (k : P) (t : ℕ) :
    (AllocationPlan.zero : AllocationPlan V P).share i k t = 0 := rfl
@[simp, grind =] theorem zero_ship (i j : V) (t : ℕ) :
    (AllocationPlan.zero : AllocationPlan V P).ship i j t = 0 := rfl
@[simp, grind =] theorem zero_load (i j : V) (t : ℕ) :
    (AllocationPlan.zero : AllocationPlan V P).load i j t = 0 := rfl
/-- Without-redistribution condition (`x_{ij}^t = 0` and `y_{ij}^t = 0` everywhere). -/
def IsNoRedistribution (plan : AllocationPlan V P) : Prop :=
  (∀ i j t, plan.ship i j t = 0) ∧ (∀ i j t, plan.load i j t = 0)
lemma isNoRedistribution_def (plan : AllocationPlan V P) : plan.IsNoRedistribution =
    ((∀ i j t, plan.ship i j t = 0) ∧ (∀ i j t, plan.load i j t = 0)) := rfl

/-- The all-zero allocation plan satisfies `IsNoRedistribution`. -/
theorem isNoRedistribution_zero : (AllocationPlan.zero : AllocationPlan V P).IsNoRedistribution :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
end AllocationPlan
end Parameters

/-! ### Auxiliary State Trajectories on `[tStart, tEnd]` -/

section Trajectories
variable {V P Ω : Type*}

private lemma mem_groupFilter {net : SupplyNetwork V P} [Fintype P] {i : V} {k : P} :
    k ∈ @Finset.filter P (fun k ↦ i ∈ net.groupNodes k)
      (fun _ ↦ Classical.propDecidable _) Finset.univ ↔ i ∈ net.groupNodes k := by
  rw [@Finset.mem_filter P _ (fun _ ↦ Classical.propDecidable _)]
  exact and_iff_right (Finset.mem_univ k)
private lemma mem_arrivedFilter {net : SupplyNetwork V P} {j i : V} {tStart t t' : ℕ} :
    t' ∈ @Finset.filter ℕ (fun t' ↦ (t' : ℝ) + net.shortestPathLength j i ≤ (t : ℝ))
      (fun _ ↦ Classical.propDecidable _) (Finset.Icc tStart t) ↔
      t' ∈ Finset.Icc tStart t ∧ (t' : ℝ) + net.shortestPathLength j i ≤ (t : ℝ) :=
  @Finset.mem_filter ℕ _ (fun _ ↦ Classical.propDecidable _) _ _
private lemma sum_icc_succ_top {a t : ℕ} (ht : a ≤ t + 1) (f : ℕ → ℝ) :
    ∑ t' ∈ Finset.Icc a (t + 1), f t' = f (t + 1) + ∑ t' ∈ Finset.Icc a t, f t' := by
  have hIcc : Finset.Icc a (t + 1) = insert (t + 1) (Finset.Icc a t) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]

section TrajectoryDefs
variable (net : SupplyNetwork V P) (d : V → ℕ → Ω → ℝ) (tStart : ℕ) (plan : AllocationPlan V P)
  (i : V) (t : ℕ) (ω : Ω)

/-- Cumulative stock `S_i^t` at unit `i` up to period `t` starting from `tStart`. -/
noncomputable def cumStock [Fintype P] : ℝ :=
  net.initStock i + ∑ k ∈ @Finset.filter P (fun k ↦ i ∈ net.groupNodes k)
    (fun _ ↦ Classical.propDecidable _) Finset.univ,
    ∑ t' ∈ Finset.Icc tStart t, (plan.share i k t' : ℝ)
lemma cumStock_def [Fintype P] : cumStock net tStart plan i t = net.initStock i +
    ∑ k ∈ @Finset.filter P (fun k ↦ i ∈ net.groupNodes k)
      (fun _ ↦ Classical.propDecidable _) Finset.univ,
      ∑ t' ∈ Finset.Icc tStart t, (plan.share i k t' : ℝ) := rfl
/-- Cumulative equipment `R_i^t` received at unit `i` by period `t` from `[tStart, t]`. -/
noncomputable def cumReceived [Fintype V] : ℝ :=
  ∑ j ∈ net.inReachable i, ∑ t' ∈ @Finset.filter ℕ
    (fun t' ↦ (t' : ℝ) + net.shortestPathLength j i ≤ (t : ℝ))
    (fun _ ↦ Classical.propDecidable _) (Finset.Icc tStart t), (plan.ship j i t' : ℝ)
lemma cumReceived_def [Fintype V] : cumReceived net tStart plan i t =
    ∑ j ∈ net.inReachable i, ∑ t' ∈ @Finset.filter ℕ
      (fun t' ↦ (t' : ℝ) + net.shortestPathLength j i ≤ (t : ℝ))
      (fun _ ↦ Classical.propDecidable _) (Finset.Icc tStart t), (plan.ship j i t' : ℝ) := rfl
/-- Cumulative equipment `D_i^t` delivered out of unit `i` during `[tStart, t]`. -/
noncomputable def cumDelivered [Fintype V] : ℝ :=
  ∑ j ∈ net.outReachable i, ∑ t' ∈ Finset.Icc tStart t, (plan.ship i j t' : ℝ)
lemma cumDelivered_def [Fintype V] : cumDelivered net tStart plan i t =
    ∑ j ∈ net.outReachable i, ∑ t' ∈ Finset.Icc tStart t, (plan.ship i j t' : ℝ) := rfl
/-- Cumulative equipment `D_i^{t-1}` delivered out of unit `i` during `[tStart, t - 1]`. -/
noncomputable def prevDelivered [Fintype V] : ℝ :=
  ∑ j ∈ net.outReachable i, ∑ t' ∈ Finset.Icc tStart (t - 1), (plan.ship i j t' : ℝ)
lemma prevDelivered_def [Fintype V] : prevDelivered net tStart plan i t =
    ∑ j ∈ net.outReachable i, ∑ t' ∈ Finset.Icc tStart (t - 1), (plan.ship i j t' : ℝ) := rfl
/-- Pre-demand available stock `h_i^t = S_i^t + R_i^t - D_i^{t-1}` at unit `i` in period `t`. -/
noncomputable def preDemandStock [Fintype V] [Fintype P] : ℝ :=
  cumStock net tStart plan i t + cumReceived net tStart plan i t -
    prevDelivered net tStart plan i t
lemma preDemandStock_def [Fintype V] [Fintype P] : preDemandStock net tStart plan i t =
    cumStock net tStart plan i t + cumReceived net tStart plan i t -
      prevDelivered net tStart plan i t := rfl
/-- Effective excess stock `H_i^{tω} = max(0, h_i^t - d_i^{tω})`. -/
noncomputable def excess [Fintype V] [Fintype P] : ℝ :=
  max 0 (preDemandStock net tStart plan i t - d i t ω)
lemma excess_def [Fintype V] [Fintype P] :
    excess net d tStart plan i t ω = max 0 (preDemandStock net tStart plan i t - d i t ω) := rfl
/-- Signed non-covered demand `NCD_i^{tω} = d_i^{tω} + D_i^t - S_i^t - R_i^t`. -/
noncomputable def nonCoveredDemand [Fintype V] [Fintype P] : ℝ :=
  d i t ω + cumDelivered net tStart plan i t - cumStock net tStart plan i t -
    cumReceived net tStart plan i t
lemma nonCoveredDemand_def [Fintype V] [Fintype P] :
    nonCoveredDemand net d tStart plan i t ω = d i t ω + cumDelivered net tStart plan i t -
      cumStock net tStart plan i t - cumReceived net tStart plan i t := rfl
/-- Nonnegative non-covered demand `max(0, NCD_i^{tω})`. -/
noncomputable def posNonCoveredDemand [Fintype V] [Fintype P] : ℝ :=
  max 0 (nonCoveredDemand net d tStart plan i t ω)
lemma posNonCoveredDemand_def [Fintype V] [Fintype P] :
    posNonCoveredDemand net d tStart plan i t ω =
      max 0 (nonCoveredDemand net d tStart plan i t ω) := rfl
end TrajectoryDefs

section TrajectoryLemmas
variable (net : SupplyNetwork V P)

section WithInitStock
variable (s₀ : V → ℝ) (hs₀ : ∀ i, 0 ≤ s₀ i) (tStart : ℕ) (plan : AllocationPlan V P)
  (i : V) (t : ℕ)
@[simp, grind =] theorem cumStock_withInitStock [Fintype P] :
    cumStock (net.withInitStock s₀ hs₀) tStart plan i t =
      cumStock net tStart plan i t - net.initStock i + s₀ i := by
  dsimp only [cumStock, SupplyNetwork.withInitStock]; ring
@[simp, grind =] theorem cumReceived_withInitStock [Fintype V] :
    cumReceived (net.withInitStock s₀ hs₀) tStart plan i t = cumReceived net tStart plan i t := rfl
@[simp, grind =] theorem cumDelivered_withInitStock [Fintype V] :
    cumDelivered (net.withInitStock s₀ hs₀) tStart plan i t =
      cumDelivered net tStart plan i t := rfl
@[simp, grind =] theorem prevDelivered_withInitStock [Fintype V] :
    prevDelivered (net.withInitStock s₀ hs₀) tStart plan i t =
      prevDelivered net tStart plan i t := rfl
/-- Expresses `prevDelivered` at period `t` as `cumDelivered` at `t - 1`. -/
theorem prevDelivered_eq_cumDelivered_sub_one [Fintype V] :
    prevDelivered net tStart plan i t = cumDelivered net tStart plan i (t - 1) := rfl
end WithInitStock

/-- Prior cumulative deliveries vanish for all `t ≤ tStart` when `1 ≤ tStart`. -/
theorem prevDelivered_eq_zero_of_le [Fintype V] {tStart t : ℕ}
    (hstart : 1 ≤ tStart) (ht : t ≤ tStart) (plan : AllocationPlan V P) (i : V) :
    prevDelivered net tStart plan i t = 0 := by
  rw [prevDelivered_def]; simp [Finset.Icc_eq_empty_of_lt (show t - 1 < tStart by omega)]

@[simp] theorem prevDelivered_start [Fintype V] {tStart : ℕ} (hstart : 1 ≤ tStart)
    (plan : AllocationPlan V P) (i : V) : prevDelivered net tStart plan i tStart = 0 :=
  prevDelivered_eq_zero_of_le net hstart le_rfl plan i

/-- One-step recurrence for cumulative stock `S_i^{t+1}` when `tStart ≤ t + 1`. -/
theorem cumStock_succ [Fintype P] {tStart t : ℕ} (ht : tStart ≤ t + 1)
    (plan : AllocationPlan V P) (i : V) :
    cumStock net tStart plan i (t + 1) = cumStock net tStart plan i t +
      ∑ k ∈ @Finset.filter P (fun k ↦ i ∈ net.groupNodes k)
        (fun _ ↦ Classical.propDecidable _) Finset.univ, (plan.share i k (t + 1) : ℝ) := by
  rw [cumStock_def, cumStock_def]; simp_rw [sum_icc_succ_top ht, Finset.sum_add_distrib]; ring

/-- One-step recurrence for cumulative delivered equipment `D_i^{t+1}` when `tStart ≤ t + 1`. -/
theorem cumDelivered_succ [Fintype V] {tStart t : ℕ} (ht : tStart ≤ t + 1)
    (plan : AllocationPlan V P) (i : V) :
    cumDelivered net tStart plan i (t + 1) = cumDelivered net tStart plan i t +
      ∑ j ∈ net.outReachable i, (plan.ship i j (t + 1) : ℝ) := by
  rw [cumDelivered_def, cumDelivered_def]; simp_rw [sum_icc_succ_top ht, Finset.sum_add_distrib]
  ring

/-- Decomposes `D_i^t` into prior deliveries `D_i^{t-1}` plus outgoing shipments at period `t`.
-/
theorem cumDelivered_eq_prevDelivered_add [Fintype V] {tStart t : ℕ}
    (hstart : tStart ≤ t) (ht : 1 ≤ t) (plan : AllocationPlan V P) (i : V) :
    cumDelivered net tStart plan i t =
      prevDelivered net tStart plan i t + ∑ j ∈ net.outReachable i, (plan.ship i j t : ℝ) := by
  have hrec := cumDelivered_succ net (by omega : tStart ≤ (t - 1) + 1) plan i
  rw [show (t - 1) + 1 = t by omega] at hrec; rw [hrec, prevDelivered_eq_cumDelivered_sub_one]

/-- Cumulative stock `cumStock` is monotone in time `t`. -/
theorem cumStock_mono [Fintype P] (tStart : ℕ) (plan : AllocationPlan V P) (i : V)
    {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    cumStock net tStart plan i t₁ ≤ cumStock net tStart plan i t₂ := by
  rw [cumStock_def, cumStock_def]; exact add_le_add le_rfl (Finset.sum_le_sum fun _ _ ↦
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right ht) fun _ _ _ ↦
      Nat.cast_nonneg _)

/-- Cumulative delivered equipment `cumDelivered` is monotone in time `t`. -/
theorem cumDelivered_mono [Fintype V] (tStart : ℕ) (plan : AllocationPlan V P) (i : V)
    {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    cumDelivered net tStart plan i t₁ ≤ cumDelivered net tStart plan i t₂ := by
  rw [cumDelivered_def, cumDelivered_def]; exact Finset.sum_le_sum fun _ _ ↦
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right ht) fun _ _ _ ↦
      Nat.cast_nonneg _

/-- Cumulative received equipment `cumReceived` is monotone in time `t`. -/
theorem cumReceived_mono [Fintype V] (tStart : ℕ) (plan : AllocationPlan V P) (i : V)
    {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    cumReceived net tStart plan i t₁ ≤ cumReceived net tStart plan i t₂ := by
  rw [cumReceived_def, cumReceived_def]
  refine Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum_of_subset_of_nonneg ?_
    fun _ _ _ ↦ Nat.cast_nonneg _
  intro t' ht'; rcases mem_arrivedFilter.mp ht' with ⟨h1, h2⟩
  exact mem_arrivedFilter.mpr ⟨Finset.Icc_subset_Icc_right ht h1,
    by linarith [Nat.cast_le (α := ℝ).mpr ht]⟩

section Bounds
variable (d : V → ℕ → Ω → ℝ) (tStart : ℕ) (plan : AllocationPlan V P) (i : V) (t : ℕ) (ω : Ω)

/-- Cumulative stock `cumStock` is always nonnegative. -/
theorem cumStock_nonneg [Fintype P] : 0 ≤ cumStock net tStart plan i t := by
  rw [cumStock_def]; exact add_nonneg (net.initStock_nonneg i)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)

/-- Cumulative received equipment `cumReceived` is always nonnegative. -/
theorem cumReceived_nonneg [Fintype V] : 0 ≤ cumReceived net tStart plan i t := by
  rw [cumReceived_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

/-- Cumulative delivered equipment `cumDelivered` is always nonnegative. -/
theorem cumDelivered_nonneg [Fintype V] : 0 ≤ cumDelivered net tStart plan i t := by
  rw [cumDelivered_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

/-- Prior cumulative deliveries `prevDelivered` are always nonnegative. -/
theorem prevDelivered_nonneg [Fintype V] : 0 ≤ prevDelivered net tStart plan i t :=
  cumDelivered_nonneg net tStart plan i (t - 1)

/-- Excess stock `excess` is always nonnegative. -/
theorem excess_nonneg [Fintype V] [Fintype P] :
    0 ≤ excess net d tStart plan i t ω := le_max_left _ _

/-- Excess stock `excess` bounds `preDemandStock - d` from above. -/
theorem le_excess [Fintype V] [Fintype P] :
    preDemandStock net tStart plan i t - d i t ω ≤ excess net d tStart plan i t ω :=
  le_max_right _ _

/-- Characterization of `excess ≤ u` as nonnegativity of `u` and `preDemandStock - d ≤ u`. -/
theorem excess_le_iff [Fintype V] [Fintype P] (u : ℝ) : excess net d tStart plan i t ω ≤ u ↔
    0 ≤ u ∧ preDemandStock net tStart plan i t - d i t ω ≤ u := by rw [excess_def, max_le_iff]

/-- Positive non-covered demand `posNonCoveredDemand` is always nonnegative. -/
theorem posNonCoveredDemand_nonneg [Fintype V] [Fintype P] :
    0 ≤ posNonCoveredDemand net d tStart plan i t ω := le_max_left _ _

/-- Positive non-covered demand `posNonCoveredDemand` bounds signed `nonCoveredDemand`. -/
theorem nonCoveredDemand_le_posNonCoveredDemand [Fintype V] [Fintype P] :
    nonCoveredDemand net d tStart plan i t ω ≤ posNonCoveredDemand net d tStart plan i t ω :=
  le_max_right _ _

/-- Characterization of `posNonCoveredDemand ≤ u`. -/
theorem posNonCoveredDemand_le_iff [Fintype V] [Fintype P] (u : ℝ) :
    posNonCoveredDemand net d tStart plan i t ω ≤ u ↔
      nonCoveredDemand net d tStart plan i t ω ≤ u ∧ 0 ≤ u := by
  rw [posNonCoveredDemand_def, max_le_iff, and_comm]
end Bounds

/-- Under a without-redistribution plan, `cumReceived` vanishes identically. -/
theorem cumReceived_eq_zero_of_isNoRedistribution [Fintype V] (tStart : ℕ)
    {plan : AllocationPlan V P} (h : plan.IsNoRedistribution) (i : V) (t : ℕ) :
    cumReceived net tStart plan i t = 0 := by rw [cumReceived_def]; simp [h.1]

/-- Under a without-redistribution plan, `cumDelivered` vanishes identically. -/
theorem cumDelivered_eq_zero_of_isNoRedistribution [Fintype V] (tStart : ℕ)
    {plan : AllocationPlan V P} (h : plan.IsNoRedistribution) (i : V) (t : ℕ) :
    cumDelivered net tStart plan i t = 0 := by rw [cumDelivered_def]; simp [h.1]

/-- Under a without-redistribution plan, `prevDelivered` vanishes identically. -/
theorem prevDelivered_eq_zero_of_isNoRedistribution [Fintype V] (tStart : ℕ)
    {plan : AllocationPlan V P} (h : plan.IsNoRedistribution) (i : V) (t : ℕ) :
    prevDelivered net tStart plan i t = 0 :=
  cumDelivered_eq_zero_of_isNoRedistribution net tStart h i (t - 1)
end TrajectoryLemmas
end Trajectories

/-! ### Constraints `(C₁)`–`(C₆)` and Feasibility -/

section Constraints
variable {V P Ω : Type*} (net : SupplyNetwork V P) (d : V → ℕ → Ω → ℝ) (Ωset : Finset Ω)
  (tStart tEnd : ℕ) (plan : AllocationPlan V P)

/-- Constraint `(C₁)`: outgoing shipments from `i` do not exceed `γ_i * H_i^{tω}`. -/
def ConstraintC1 [Fintype V] [Fintype P] : Prop :=
  ∀ ω ∈ Ωset, ∀ i : V, ∀ t ∈ Finset.Icc tStart tEnd,
    (∑ j ∈ net.outReachable i, (plan.ship i j t : ℝ)) ≤
      net.shareProp i * excess net d tStart plan i t ω
lemma constraintC1_def [Fintype V] [Fintype P] : ConstraintC1 net d Ωset tStart tEnd plan =
    (∀ ω ∈ Ωset, ∀ i : V, ∀ t ∈ Finset.Icc tStart tEnd,
      (∑ j ∈ net.outReachable i, (plan.ship i j t : ℝ)) ≤
        net.shareProp i * excess net d tStart plan i t ω) := rfl
/-- Constraint `(C₂)`: `y_{ij}^t ≤ x_{ij}^t ≤ g_i * y_{ij}^t` for `(i, j) ∈ W`. -/
def ConstraintC2 : Prop :=
  ∀ i j : V, net.Reachable i j → ∀ t ∈ Finset.Icc tStart tEnd,
    (plan.load i j t : ℝ) ≤ (plan.ship i j t : ℝ) ∧
      (plan.ship i j t : ℝ) ≤ net.maxDeliveryQty i * (plan.load i j t : ℝ)
lemma constraintC2_def : ConstraintC2 net tStart tEnd plan =
    (∀ i j : V, net.Reachable i j → ∀ t ∈ Finset.Icc tStart tEnd,
      (plan.load i j t : ℝ) ≤ (plan.ship i j t : ℝ) ∧
        (plan.ship i j t : ℝ) ≤ net.maxDeliveryQty i * (plan.load i j t : ℝ)) := rfl
/-- Constraint `(C₃)`: number of outgoing loads `∑ j ∈ outReachable i, y_{ij}^t ≤ Q_i`. -/
def ConstraintC3 [Fintype V] : Prop :=
  ∀ i : V, ∀ t ∈ Finset.Icc tStart tEnd,
    ((∑ j ∈ net.outReachable i, (plan.load i j t : ℝ) : ℝ) : WithTop ℝ) ≤ net.maxLoads i
lemma constraintC3_def [Fintype V] : ConstraintC3 net tStart tEnd plan =
    (∀ i : V, ∀ t ∈ Finset.Icc tStart tEnd,
      ((∑ j ∈ net.outReachable i, (plan.load i j t : ℝ) : ℝ) : WithTop ℝ) ≤
        net.maxLoads i) := rfl
/-- Constraint `(C₄)`: extra stock `q_k^t` is fully allocated within group `N_k`. -/
def ConstraintC4 : Prop :=
  ∀ k : P, ∀ t ∈ Finset.Icc tStart tEnd,
    ∑ i ∈ net.groupNodes k, plan.share i k t = net.extraStock k t
lemma constraintC4_def : ConstraintC4 net tStart tEnd plan =
    (∀ k : P, ∀ t ∈ Finset.Icc tStart tEnd,
      ∑ i ∈ net.groupNodes k, plan.share i k t = net.extraStock k t) := rfl
/-- Constraint `(C₅)`: unit `j` cannot simultaneously receive and send (`y_{ij}^t + y_{jk}^t ≤ 1`).
-/
def ConstraintC5 : Prop :=
  ∀ i j k : V, net.Reachable i j → net.Reachable j k → ∀ t ∈ Finset.Icc tStart tEnd,
    plan.load i j t + plan.load j k t ≤ 1
lemma constraintC5_def : ConstraintC5 net tStart tEnd plan =
    (∀ i j k : V, net.Reachable i j → net.Reachable j k →
      ∀ t ∈ Finset.Icc tStart tEnd, plan.load i j t + plan.load j k t ≤ 1) := rfl
/-- Constraint `(C₆)`: excess stock `H_i^{tω}` does not exceed storage capacity `a_i`. -/
def ConstraintC6 [Fintype V] [Fintype P] : Prop :=
  ∀ ω ∈ Ωset, ∀ i : V, ∀ t ∈ Finset.Icc tStart tEnd,
    (excess net d tStart plan i t ω : WithTop ℝ) ≤ net.storageCap i
lemma constraintC6_def [Fintype V] [Fintype P] : ConstraintC6 net d Ωset tStart tEnd plan =
    (∀ ω ∈ Ωset, ∀ i : V, ∀ t ∈ Finset.Icc tStart tEnd,
      (excess net d tStart plan i t ω : WithTop ℝ) ≤ net.storageCap i) := rfl
/-- Binary load restriction `y_{ij}^t ≤ 1` for `(i, j) ∈ W` and `t ∈ [tStart, tEnd]`. -/
def IsBinaryLoad : Prop :=
  ∀ i j : V, net.Reachable i j → ∀ t ∈ Finset.Icc tStart tEnd, plan.load i j t ≤ 1
lemma isBinaryLoad_def : IsBinaryLoad net tStart tEnd plan =
    (∀ i j : V, net.Reachable i j → ∀ t ∈ Finset.Icc tStart tEnd, plan.load i j t ≤ 1) := rfl
theorem isBinaryLoad_iff : IsBinaryLoad net tStart tEnd plan ↔
    ∀ i j : V, net.Reachable i j → ∀ t ∈ Finset.Icc tStart tEnd,
      plan.load i j t = 0 ∨ plan.load i j t = 1 := by
  rw [isBinaryLoad_def]; constructor <;> intro h i j hij t ht
  · have := h i j hij t ht; omega
  · rcases h i j hij t ht with h0 | h1 <;> omega
/-- Feasibility of an `AllocationPlan` on `[tStart, tEnd]` and scenarios `Ωset`. -/
def IsFeasiblePlan [Fintype V] [Fintype P] : Prop :=
  IsBinaryLoad net tStart tEnd plan ∧ ConstraintC1 net d Ωset tStart tEnd plan ∧
    ConstraintC2 net tStart tEnd plan ∧ ConstraintC3 net tStart tEnd plan ∧
    ConstraintC4 net tStart tEnd plan ∧ ConstraintC5 net tStart tEnd plan ∧
    ConstraintC6 net d Ωset tStart tEnd plan
lemma isFeasiblePlan_def [Fintype V] [Fintype P] : IsFeasiblePlan net d Ωset tStart tEnd plan =
    (IsBinaryLoad net tStart tEnd plan ∧ ConstraintC1 net d Ωset tStart tEnd plan ∧
      ConstraintC2 net tStart tEnd plan ∧ ConstraintC3 net tStart tEnd plan ∧
      ConstraintC4 net tStart tEnd plan ∧ ConstraintC5 net tStart tEnd plan ∧
      ConstraintC6 net d Ωset tStart tEnd plan) := rfl

namespace IsFeasiblePlan
variable [Fintype V] [Fintype P] {net d Ωset tStart tEnd plan}

/-- Extracts binary load integrality from `IsFeasiblePlan`. -/
theorem binaryLoad (h : IsFeasiblePlan net d Ωset tStart tEnd plan) :
    IsBinaryLoad net tStart tEnd plan := h.1

/-- Extracts constraint `(C₁)` from `IsFeasiblePlan`. -/
theorem c1 (h : IsFeasiblePlan net d Ωset tStart tEnd plan) :
    ConstraintC1 net d Ωset tStart tEnd plan := h.2.1

/-- Extracts constraint `(C₂)` from `IsFeasiblePlan`. -/
theorem c2 (h : IsFeasiblePlan net d Ωset tStart tEnd plan) :
    ConstraintC2 net tStart tEnd plan := h.2.2.1

/-- Extracts constraint `(C₃)` from `IsFeasiblePlan`. -/
theorem c3 (h : IsFeasiblePlan net d Ωset tStart tEnd plan) :
    ConstraintC3 net tStart tEnd plan := h.2.2.2.1

/-- Extracts constraint `(C₄)` from `IsFeasiblePlan`. -/
theorem c4 (h : IsFeasiblePlan net d Ωset tStart tEnd plan) :
    ConstraintC4 net tStart tEnd plan := h.2.2.2.2.1

/-- Extracts constraint `(C₅)` from `IsFeasiblePlan`. -/
theorem c5 (h : IsFeasiblePlan net d Ωset tStart tEnd plan) :
    ConstraintC5 net tStart tEnd plan := h.2.2.2.2.2.1

/-- Extracts constraint `(C₆)` from `IsFeasiblePlan`. -/
theorem c6 (h : IsFeasiblePlan net d Ωset tStart tEnd plan) :
    ConstraintC6 net d Ωset tStart tEnd plan := h.2.2.2.2.2.2

end IsFeasiblePlan

/-- Global feasibility over `T = {1, ..., q}` and all scenarios `Ω` for `(StochP)`. -/
def IsGloballyFeasible [Fintype V] [Fintype P] [Fintype Ω]
    (scen : ScenarioDistribution V Ω) (q : ℕ) (plan : AllocationPlan V P) : Prop :=
  IsFeasiblePlan net scen.demand Finset.univ 1 q plan
lemma isGloballyFeasible_def [Fintype V] [Fintype P] [Fintype Ω]
    (scen : ScenarioDistribution V Ω) (q : ℕ) (plan : AllocationPlan V P) :
    IsGloballyFeasible net scen q plan = IsFeasiblePlan net scen.demand Finset.univ 1 q plan := rfl
end Constraints

/-! ### Structural, Physical Conservation, and Attainment Theorems -/

section Theorems
variable {V P Ω : Type*}

section Structural
variable {net : SupplyNetwork V P} {tStart tEnd : ℕ} {plan : AllocationPlan V P}

private lemma mem_out_self [Fintype V] (i : V) : i ∈ net.outReachable i :=
  (WeightedDigraph.mem_outReachable _).mpr (net.reachable_refl i)
private lemma mem_in_self [Fintype V] (i : V) : i ∈ net.inReachable i :=
  (WeightedDigraph.mem_inReachable _).mpr (net.reachable_refl i)

/-- **Piecewise load indicator theorem**: under binary load variables and `(C₂)`,
`y_{ij}^t = if 1 ≤ x_{ij}^t then 1 else 0`. -/
theorem load_eq_ite_of_c2 (hbin : IsBinaryLoad net tStart tEnd plan)
    (hc2 : ConstraintC2 net tStart tEnd plan) {i j : V} (hij : net.Reachable i j)
    {t : ℕ} (ht : t ∈ Finset.Icc tStart tEnd) :
    plan.load i j t = if 1 ≤ plan.ship i j t then 1 else 0 := by
  have hle := hbin i j hij t ht; rcases hc2 i j hij t ht with ⟨hlow, hup⟩
  split_ifs with hship
  · have hpos : (0 : ℝ) < (plan.load i j t : ℝ) := by
      by_contra hle0; rw [le_antisymm (not_lt.mp hle0) (Nat.cast_nonneg _), mul_zero] at hup
      linarith [Nat.one_le_cast (α := ℝ) |>.mpr hship]
    have h1 : 1 ≤ plan.load i j t := Nat.cast_pos.mp hpos; omega
  · rw [show plan.ship i j t = 0 by omega, Nat.cast_zero] at hlow
    exact_mod_cast le_antisymm hlow (Nat.cast_nonneg _)
/-- Under `(C₅)`, `1 ≤ y_{ij}^t` forces `y_{jk}^t = 0`. -/
theorem load_eq_zero_of_c5 (hc5 : ConstraintC5 net tStart tEnd plan) {i j k : V}
    (hij : net.Reachable i j) (hjk : net.Reachable j k) {t : ℕ} (ht : t ∈ Finset.Icc tStart tEnd)
    (hload : 1 ≤ plan.load i j t) : plan.load j k t = 0 := by
  have := hc5 i j k hij hjk t ht; omega
/-- Under `(C₂)` and `(C₅)`, receiving a positive shipment (`1 ≤ x_{ij}^t`) forbids outgoing
loads and shipments (`y_{jk}^t = 0` and `x_{jk}^t = 0`). -/
theorem no_simultaneous_recv_send (hc2 : ConstraintC2 net tStart tEnd plan)
    (hc5 : ConstraintC5 net tStart tEnd plan) {i j k : V} (hij : net.Reachable i j)
    (hjk : net.Reachable j k) {t : ℕ} (ht : t ∈ Finset.Icc tStart tEnd)
    (hship : 1 ≤ plan.ship i j t) : plan.load j k t = 0 ∧ plan.ship j k t = 0 := by
  have hload_ij : 1 ≤ plan.load i j t := by
    by_contra hlt; have hup := (hc2 i j hij t ht).2
    rw [show plan.load i j t = 0 by omega, Nat.cast_zero, mul_zero] at hup
    linarith [Nat.one_le_cast (α := ℝ) |>.mpr hship]
  have hjk0 := load_eq_zero_of_c5 hc5 hij hjk ht hload_ij
  have hup := (hc2 j k hjk t ht).2; rw [hjk0, Nat.cast_zero, mul_zero] at hup
  exact ⟨hjk0, by exact_mod_cast le_antisymm hup (Nat.cast_nonneg _)⟩
/-- No bidirectional deliveries in the same period: `y_{ij}^t + y_{ji}^t ≤ 1`. -/
theorem no_bidirectional_load (hc5 : ConstraintC5 net tStart tEnd plan) {i j : V}
    (hij : net.Reachable i j) (hji : net.Reachable j i) {t : ℕ}
    (ht : t ∈ Finset.Icc tStart tEnd) :
    plan.load i j t + plan.load j i t ≤ 1 := hc5 i j i hij hji t ht
/-- Under `(C₅)`, self-loads vanish on `[tStart, tEnd]`. -/
theorem self_load_eq_zero (hc5 : ConstraintC5 net tStart tEnd plan) (i : V)
    {t : ℕ} (ht : t ∈ Finset.Icc tStart tEnd) : plan.load i i t = 0 := by
  have := hc5 i i i (net.reachable_refl i) (net.reachable_refl i) t ht; omega
/-- Under `(C₂)` and `(C₅)`, self-shipments vanish on `[tStart, tEnd]`. -/
theorem self_ship_eq_zero (hc2 : ConstraintC2 net tStart tEnd plan)
    (hc5 : ConstraintC5 net tStart tEnd plan) (i : V) {t : ℕ} (ht : t ∈ Finset.Icc tStart tEnd) :
    plan.ship i i t = 0 := by
  have hup := (hc2 i i (net.reachable_refl i) t ht).2
  rw [self_load_eq_zero hc5 i ht, Nat.cast_zero, mul_zero] at hup
  exact_mod_cast le_antisymm hup (Nat.cast_nonneg _)
/-- Excluding `j = i` from `inReachable i` preserves `cumReceived` for `t ≤ tEnd`. -/
theorem cumReceived_eq_irrefl [Fintype V] [DecidableEq V]
    (hc2 : ConstraintC2 net tStart tEnd plan) (hc5 : ConstraintC5 net tStart tEnd plan)
    (i : V) {t : ℕ} (ht : t ≤ tEnd) :
    cumReceived net tStart plan i t = ∑ j ∈ (net.inReachable i).erase i,
      ∑ t' ∈ @Finset.filter ℕ (fun t' ↦ (t' : ℝ) + net.shortestPathLength j i ≤ (t : ℝ))
        (fun _ ↦ Classical.propDecidable _) (Finset.Icc tStart t), (plan.ship j i t' : ℝ) := by
  rw [cumReceived_def, ← Finset.add_sum_erase _ _ (mem_in_self i), Finset.sum_eq_zero
    fun t' ht' ↦ by simp [self_ship_eq_zero hc2 hc5 i
      (Finset.Icc_subset_Icc_right ht (mem_arrivedFilter.mp ht').1)], zero_add]
/-- Excluding `j = i` from `outReachable i` preserves `cumDelivered` for `t ≤ tEnd`. -/
theorem cumDelivered_eq_irrefl [Fintype V] [DecidableEq V]
    (hc2 : ConstraintC2 net tStart tEnd plan) (hc5 : ConstraintC5 net tStart tEnd plan)
    (i : V) {t : ℕ} (ht : t ≤ tEnd) :
    cumDelivered net tStart plan i t = ∑ j ∈ (net.outReachable i).erase i,
      ∑ t' ∈ Finset.Icc tStart t, (plan.ship i j t' : ℝ) := by
  rw [cumDelivered_def, ← Finset.add_sum_erase _ _ (mem_out_self i), Finset.sum_eq_zero
    fun t' ht' ↦ by simp [self_ship_eq_zero hc2 hc5 i (Finset.Icc_subset_Icc_right ht ht')],
    zero_add]
/-- Excluding `j = i` from `outReachable i` preserves `prevDelivered` for `t ≤ tEnd + 1`. -/
theorem prevDelivered_eq_irrefl [Fintype V] [DecidableEq V]
    (hc2 : ConstraintC2 net tStart tEnd plan) (hc5 : ConstraintC5 net tStart tEnd plan)
    (i : V) {t : ℕ} (ht : t ≤ tEnd + 1) :
    prevDelivered net tStart plan i t = ∑ j ∈ (net.outReachable i).erase i,
      ∑ t' ∈ Finset.Icc tStart (t - 1), (plan.ship i j t' : ℝ) :=
  cumDelivered_eq_irrefl hc2 hc5 i (by omega)
/-- Under `(C₂)` and `(C₅)`, `(C₁)` is unchanged when `j = i` is excluded from `outReachable i`.
-/
theorem constraintC1_iff_irrefl [Fintype V] [Fintype P] [DecidableEq V] {d : V → ℕ → Ω → ℝ}
    {Ωset : Finset Ω} (hc2 : ConstraintC2 net tStart tEnd plan)
    (hc5 : ConstraintC5 net tStart tEnd plan) :
    ConstraintC1 net d Ωset tStart tEnd plan ↔
      ∀ ω ∈ Ωset, ∀ i : V, ∀ t ∈ Finset.Icc tStart tEnd,
        (∑ j ∈ (net.outReachable i).erase i, (plan.ship i j t : ℝ)) ≤
          net.shareProp i * excess net d tStart plan i t ω := by
  rw [constraintC1_def]
  refine forall₂_congr fun _ _ ↦ forall_congr' fun i ↦ forall₂_congr fun t ht ↦ ?_
  rw [← Finset.add_sum_erase _ _ (mem_out_self i), self_ship_eq_zero hc2 hc5 i ht]; simp
/-- Under `(C₅)`, `(C₃)` is unchanged when `j = i` is excluded from `outReachable i`. -/
theorem constraintC3_iff_irrefl [Fintype V] [DecidableEq V]
    (hc5 : ConstraintC5 net tStart tEnd plan) :
    ConstraintC3 net tStart tEnd plan ↔
      ∀ i : V, ∀ t ∈ Finset.Icc tStart tEnd,
        ((∑ j ∈ (net.outReachable i).erase i, (plan.load i j t : ℝ) : ℝ) : WithTop ℝ) ≤
          net.maxLoads i := by
  rw [constraintC3_def]; refine forall_congr' fun i ↦ forall₂_congr fun t ht ↦ ?_
  rw [← Finset.add_sum_erase _ _ (mem_out_self i), self_load_eq_zero hc5 i ht,
    Nat.cast_zero, zero_add]
end Structural

section Conservation
variable {net : SupplyNetwork V P} {d : V → ℕ → Ω → ℝ} {Ω₁ Ω₂ Ωset : Finset Ω}
  {tStart tEnd : ℕ} {plan : AllocationPlan V P}

/-- Constraint `(C₁)` is monotone under shrinking the scenario subset. -/
theorem ConstraintC1.mono_scenarios [Fintype V] [Fintype P] (hsub : Ω₁ ⊆ Ω₂)
    (h : ConstraintC1 net d Ω₂ tStart tEnd plan) : ConstraintC1 net d Ω₁ tStart tEnd plan :=
  fun ω hω ↦ h ω (hsub hω)

/-- Constraint `(C₆)` is monotone under shrinking the scenario subset. -/
theorem ConstraintC6.mono_scenarios [Fintype V] [Fintype P] (hsub : Ω₁ ⊆ Ω₂)
    (h : ConstraintC6 net d Ω₂ tStart tEnd plan) : ConstraintC6 net d Ω₁ tStart tEnd plan :=
  fun ω hω ↦ h ω (hsub hω)

/-- Plan feasibility is monotone under shrinking the scenario subset. -/
theorem IsFeasiblePlan.mono_scenarios [Fintype V] [Fintype P] (hsub : Ω₁ ⊆ Ω₂)
    (h : IsFeasiblePlan net d Ω₂ tStart tEnd plan) : IsFeasiblePlan net d Ω₁ tStart tEnd plan :=
  ⟨h.binaryLoad, h.c1.mono_scenarios hsub, h.c2, h.c3, h.c4, h.c5, h.c6.mono_scenarios hsub⟩

/-- A globally feasible plan is feasible for each singleton scenario `{ω}`. -/
theorem IsGloballyFeasible.feasible_single [Fintype V] [Fintype P] [Fintype Ω]
    {scen : ScenarioDistribution V Ω} {q : ℕ} (h : IsGloballyFeasible net scen q plan) (ω : Ω) :
    IsFeasiblePlan net scen.demand {ω} 1 q plan := h.mono_scenarios (Finset.subset_univ {ω})

private lemma shipOut_le_preDemandStock [Fintype V] [Fintype P] (hΩ : Ωset.Nonempty)
    (hd : ∀ ω ∈ Ωset, ∀ i t, 0 ≤ d i t ω) (hc1 : ConstraintC1 net d Ωset tStart tEnd plan)
    {i : V} {t : ℕ} (ht : t ∈ Finset.Icc tStart tEnd)
    (hpre : 0 ≤ preDemandStock net tStart plan i t) :
    (∑ j ∈ net.outReachable i, (plan.ship i j t : ℝ)) ≤ preDemandStock net tStart plan i t := by
  obtain ⟨ω, hω⟩ := hΩ
  have h1 := hc1 ω hω i t ht
  have h2 := mul_le_mul_of_nonneg_right (net.shareProp_le_one i)
    (excess_nonneg net d tStart plan i t ω)
  have h3 := (excess_le_iff net d tStart plan i t ω _).mpr ⟨hpre, sub_le_self _ (hd ω hω i t)⟩
  linarith

private lemma preDemandStock_nonneg_of_c1_aux [Fintype V] [Fintype P] (hstart : 1 ≤ tStart)
    (hΩ : Ωset.Nonempty) (hd : ∀ ω ∈ Ωset, ∀ i t, 0 ≤ d i t ω)
    (hc1 : ConstraintC1 net d Ωset tStart tEnd plan) (i : V) :
    ∀ n : ℕ, tStart + n ≤ tEnd → 0 ≤ preDemandStock net tStart plan i (tStart + n)
  | 0, _ => by
    rw [Nat.add_zero, preDemandStock_def, prevDelivered_start net hstart]
    linarith [cumStock_nonneg net tStart plan i tStart,
      cumReceived_nonneg net tStart plan i tStart]
  | n + 1, hle => by
    have hpre := preDemandStock_nonneg_of_c1_aux hstart hΩ hd hc1 i n (by omega)
    have hship := shipOut_le_preDemandStock hΩ hd hc1
      (Finset.mem_Icc.mpr ⟨Nat.le_add_right tStart n, by omega⟩) hpre
    have hcum := preDemandStock_def net tStart plan i (tStart + n)
    have hdel := cumDelivered_eq_prevDelivered_add net (Nat.le_add_right tStart n)
      (by omega) plan i
    have hS := cumStock_mono net tStart plan i
      (t₁ := tStart + n) (t₂ := tStart + (n + 1)) (by omega)
    have hR := cumReceived_mono net tStart plan i
      (t₁ := tStart + n) (t₂ := tStart + (n + 1)) (by omega)
    rw [preDemandStock_def, prevDelivered_eq_cumDelivered_sub_one,
      show tStart + (n + 1) - 1 = tStart + n by omega]; linarith

/-- **Pre-demand stock nonnegativity**: `h_i^t = S_i^t + R_i^t - D_i^{t-1} ≥ 0` on `[tStart, tEnd]`
for any feasible plan when `1 ≤ tStart`, `Ωset.Nonempty`, and demands are nonnegative. -/
theorem preDemandStock_nonneg_of_feasible [Fintype V] [Fintype P] (hstart : 1 ≤ tStart)
    (hΩ : Ωset.Nonempty) (hd : ∀ ω ∈ Ωset, ∀ i t, 0 ≤ d i t ω)
    (hfeas : IsFeasiblePlan net d Ωset tStart tEnd plan) (i : V)
    {t : ℕ} (ht : t ∈ Finset.Icc tStart tEnd) : 0 ≤ preDemandStock net tStart plan i t := by
  rw [Finset.mem_Icc] at ht; obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ht.1
  exact preDemandStock_nonneg_of_c1_aux hstart hΩ hd hfeas.c1 i n ht.2

/-- **Net physical inventory nonnegativity**: `S_i^t + R_i^t - D_i^t ≥ 0` on `[tStart, tEnd]`
for any feasible plan when `1 ≤ tStart`, `Ωset.Nonempty`, and demands are nonnegative. -/
theorem netInventory_nonneg_of_feasible [Fintype V] [Fintype P] (hstart : 1 ≤ tStart)
    (hΩ : Ωset.Nonempty) (hd : ∀ ω ∈ Ωset, ∀ i t, 0 ≤ d i t ω)
    (hfeas : IsFeasiblePlan net d Ωset tStart tEnd plan) (i : V)
    {t : ℕ} (ht : t ∈ Finset.Icc tStart tEnd) :
    0 ≤ cumStock net tStart plan i t + cumReceived net tStart plan i t -
      cumDelivered net tStart plan i t := by
  have hpre := preDemandStock_nonneg_of_feasible hstart hΩ hd hfeas i ht
  have hship := shipOut_le_preDemandStock hΩ hd hfeas.c1 ht hpre
  have hdef := preDemandStock_def net tStart plan i t; rw [Finset.mem_Icc] at ht
  rw [cumDelivered_eq_prevDelivered_add net ht.1 (hstart.trans ht.1)]; linarith

/-- **Rolling-horizon carry-over stock nonnegativity**:
`S_i^{tEnd} + R_i^{tEnd+1} - D_i^{tEnd} ≥ 0`. -/
theorem carryOverStock_nonneg_of_feasible [Fintype V] [Fintype P] (hstart : 1 ≤ tStart)
    (hΩ : Ωset.Nonempty) (hd : ∀ ω ∈ Ωset, ∀ i t, 0 ≤ d i t ω)
    (hfeas : IsFeasiblePlan net d Ωset tStart tEnd plan) (i : V) :
    0 ≤ cumStock net tStart plan i tEnd + cumReceived net tStart plan i (tEnd + 1) -
      cumDelivered net tStart plan i tEnd := by
  by_cases hle : tStart ≤ tEnd
  · have := netInventory_nonneg_of_feasible hstart hΩ hd hfeas i (Finset.mem_Icc.mpr ⟨hle, le_rfl⟩)
    linarith [cumReceived_mono net tStart plan i (Nat.le_succ tEnd)]
  · have hD : cumDelivered net tStart plan i tEnd = 0 := by
      rw [cumDelivered_def, Finset.Icc_eq_empty_of_lt (by omega)]; simp
    rw [hD]; linarith [cumStock_nonneg net tStart plan i tEnd,
      cumReceived_nonneg net tStart plan i (tEnd + 1)]
end Conservation
end Theorems

/-! ### Canonical Truncation and Finite Attainment -/

section Truncation
variable {V P Ω : Type*}

/-- Canonical truncation of an `AllocationPlan` to the active domain on `[tStart, tEnd]`. -/
noncomputable def AllocationPlan.restrict (net : SupplyNetwork V P) (tStart tEnd : ℕ)
    (plan : AllocationPlan V P) : AllocationPlan V P := by
  classical exact
    { share := fun i k t ↦
        if i ∈ net.groupNodes k ∧ t ∈ Finset.Icc tStart tEnd then plan.share i k t else 0
      ship := fun i j t ↦
        if net.Reachable i j ∧ t ∈ Finset.Icc tStart tEnd then plan.ship i j t else 0
      load := fun i j t ↦
        if net.Reachable i j ∧ t ∈ Finset.Icc tStart tEnd then plan.load i j t else 0 }

lemma AllocationPlan.restrict_def (net : SupplyNetwork V P) (tStart tEnd : ℕ)
    (plan : AllocationPlan V P) : plan.restrict net tStart tEnd =
      (by classical exact
        { share := fun i k t ↦
            if i ∈ net.groupNodes k ∧ t ∈ Finset.Icc tStart tEnd then plan.share i k t else 0
          ship := fun i j t ↦
            if net.Reachable i j ∧ t ∈ Finset.Icc tStart tEnd then plan.ship i j t else 0
          load := fun i j t ↦
            if net.Reachable i j ∧ t ∈ Finset.Icc tStart tEnd then plan.load i j t else 0 }) := rfl

section RestrictSimp
variable {net : SupplyNetwork V P} {tStart tEnd : ℕ} {plan : AllocationPlan V P}
@[simp] theorem AllocationPlan.restrict_share_of_mem {i : V} {k : P} {t : ℕ}
    (hi : i ∈ net.groupNodes k) (ht : t ∈ Finset.Icc tStart tEnd) :
    (plan.restrict net tStart tEnd).share i k t = plan.share i k t := by
  have := And.intro hi ht; rw [AllocationPlan.restrict_def]; dsimp only; split_ifs; rfl
/-- Outside `groupNodes k × [tStart, tEnd]`, restricted `share` vanishes. -/
theorem AllocationPlan.restrict_share_of_not_mem {i : V} {k : P} {t : ℕ}
    (h : ¬ (i ∈ net.groupNodes k ∧ t ∈ Finset.Icc tStart tEnd)) :
    (plan.restrict net tStart tEnd).share i k t = 0 := by
  rw [AllocationPlan.restrict_def]; dsimp only; split_ifs; rfl
@[simp] theorem AllocationPlan.restrict_ship_of_mem {i j : V} {t : ℕ}
    (hij : net.Reachable i j) (ht : t ∈ Finset.Icc tStart tEnd) :
    (plan.restrict net tStart tEnd).ship i j t = plan.ship i j t := by
  have := And.intro hij ht; rw [AllocationPlan.restrict_def]; dsimp only; split_ifs; rfl
/-- Outside `Reachable × [tStart, tEnd]`, restricted `ship` vanishes. -/
theorem AllocationPlan.restrict_ship_of_not_mem {i j : V} {t : ℕ}
    (h : ¬ (net.Reachable i j ∧ t ∈ Finset.Icc tStart tEnd)) :
    (plan.restrict net tStart tEnd).ship i j t = 0 := by
  rw [AllocationPlan.restrict_def]; dsimp only; split_ifs; rfl
@[simp] theorem AllocationPlan.restrict_load_of_mem {i j : V} {t : ℕ}
    (hij : net.Reachable i j) (ht : t ∈ Finset.Icc tStart tEnd) :
    (plan.restrict net tStart tEnd).load i j t = plan.load i j t := by
  have := And.intro hij ht; rw [AllocationPlan.restrict_def]; dsimp only; split_ifs; rfl
/-- Outside `Reachable × [tStart, tEnd]`, restricted `load` vanishes. -/
theorem AllocationPlan.restrict_load_of_not_mem {i j : V} {t : ℕ}
    (h : ¬ (net.Reachable i j ∧ t ∈ Finset.Icc tStart tEnd)) :
    (plan.restrict net tStart tEnd).load i j t = 0 := by
  rw [AllocationPlan.restrict_def]; dsimp only; split_ifs; rfl
end RestrictSimp

@[simp] theorem AllocationPlan.restrict_idem (net : SupplyNetwork V P) (tStart tEnd : ℕ)
    (plan : AllocationPlan V P) :
    (plan.restrict net tStart tEnd).restrict net tStart tEnd = plan.restrict net tStart tEnd := by
  ext i k t
  · by_cases h : i ∈ net.groupNodes k ∧ t ∈ Finset.Icc tStart tEnd
    · rw [restrict_share_of_mem h.1 h.2]
    · rw [restrict_share_of_not_mem h, restrict_share_of_not_mem h]
  · by_cases h : net.Reachable i k ∧ t ∈ Finset.Icc tStart tEnd
    · rw [restrict_ship_of_mem h.1 h.2]
    · rw [restrict_ship_of_not_mem h, restrict_ship_of_not_mem h]
  · by_cases h : net.Reachable i k ∧ t ∈ Finset.Icc tStart tEnd
    · rw [restrict_load_of_mem h.1 h.2]
    · rw [restrict_load_of_not_mem h, restrict_load_of_not_mem h]

section RestrictTraj
variable (net : SupplyNetwork V P) (d : V → ℕ → Ω → ℝ) (tStart tEnd : ℕ)
  (plan : AllocationPlan V P) (i : V)
/-- Restricting a plan to `[tStart, tEnd]` preserves `cumStock` on `t ≤ tEnd`. -/
theorem cumStock_restrict [Fintype P] {t : ℕ} (ht : t ≤ tEnd) :
    cumStock net tStart (plan.restrict net tStart tEnd) i t = cumStock net tStart plan i t := by
  rw [cumStock_def, cumStock_def]; congr 1
  refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun t' ht' ↦ ?_
  rw [AllocationPlan.restrict_share_of_mem (mem_groupFilter.mp hk)
    (Finset.Icc_subset_Icc_right ht ht')]

/-- Restricting a plan to `[tStart, tEnd]` preserves `cumReceived` on `t ≤ tEnd`. -/
theorem cumReceived_restrict [Fintype V] {t : ℕ} (ht : t ≤ tEnd) :
    cumReceived net tStart (plan.restrict net tStart tEnd) i t =
      cumReceived net tStart plan i t := by
  rw [cumReceived_def, cumReceived_def]
  refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun t' ht' ↦ ?_
  rw [AllocationPlan.restrict_ship_of_mem ((WeightedDigraph.mem_inReachable _).mp hj)
    (Finset.Icc_subset_Icc_right ht (mem_arrivedFilter.mp ht').1)]

/-- Restricting a plan to `[tStart, tEnd]` preserves `cumDelivered` on `t ≤ tEnd`. -/
theorem cumDelivered_restrict [Fintype V] {t : ℕ} (ht : t ≤ tEnd) :
    cumDelivered net tStart (plan.restrict net tStart tEnd) i t =
      cumDelivered net tStart plan i t := by
  rw [cumDelivered_def, cumDelivered_def]
  refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun t' ht' ↦ ?_
  rw [AllocationPlan.restrict_ship_of_mem ((WeightedDigraph.mem_outReachable _).mp hj)
    (Finset.Icc_subset_Icc_right ht ht')]

/-- Restricting a plan to `[tStart, tEnd]` preserves `prevDelivered` on `t ≤ tEnd + 1`. -/
theorem prevDelivered_restrict [Fintype V] {t : ℕ} (ht : t ≤ tEnd + 1) :
    prevDelivered net tStart (plan.restrict net tStart tEnd) i t =
      prevDelivered net tStart plan i t := cumDelivered_restrict net tStart tEnd plan i (by omega)

/-- Restricting a plan to `[tStart, tEnd]` preserves `preDemandStock` on `t ≤ tEnd`. -/
theorem preDemandStock_restrict [Fintype V] [Fintype P] {t : ℕ} (ht : t ≤ tEnd) :
    preDemandStock net tStart (plan.restrict net tStart tEnd) i t =
      preDemandStock net tStart plan i t := by
  rw [preDemandStock_def, preDemandStock_def, cumStock_restrict net tStart tEnd plan i ht,
    cumReceived_restrict net tStart tEnd plan i ht,
    prevDelivered_restrict net tStart tEnd plan i (ht.trans (Nat.le_succ tEnd))]

/-- Restricting a plan to `[tStart, tEnd]` preserves `excess` on `t ≤ tEnd`. -/
theorem excess_restrict [Fintype V] [Fintype P] {t : ℕ} (ht : t ≤ tEnd) (ω : Ω) :
    excess net d tStart (plan.restrict net tStart tEnd) i t ω =
      excess net d tStart plan i t ω := by
  rw [excess_def, excess_def, preDemandStock_restrict net tStart tEnd plan i ht]

/-- Restricting a plan to `[tStart, tEnd]` preserves `nonCoveredDemand` on `t ≤ tEnd`. -/
theorem nonCoveredDemand_restrict [Fintype V] [Fintype P] {t : ℕ} (ht : t ≤ tEnd) (ω : Ω) :
    nonCoveredDemand net d tStart (plan.restrict net tStart tEnd) i t ω =
      nonCoveredDemand net d tStart plan i t ω := by
  rw [nonCoveredDemand_def, nonCoveredDemand_def, cumDelivered_restrict net tStart tEnd plan i ht,
    cumStock_restrict net tStart tEnd plan i ht, cumReceived_restrict net tStart tEnd plan i ht]

/-- Restricting a plan to `[tStart, tEnd]` preserves `posNonCoveredDemand` on `t ≤ tEnd`. -/
theorem posNonCoveredDemand_restrict [Fintype V] [Fintype P] {t : ℕ} (ht : t ≤ tEnd) (ω : Ω) :
    posNonCoveredDemand net d tStart (plan.restrict net tStart tEnd) i t ω =
      posNonCoveredDemand net d tStart plan i t ω := by
  rw [posNonCoveredDemand_def, posNonCoveredDemand_def,
    nonCoveredDemand_restrict net d tStart tEnd plan i ht ω]
end RestrictTraj

/-- Canonical truncation preserves feasibility on `[tStart, tEnd]`. -/
theorem isFeasiblePlan_restrict_iff [Fintype V] [Fintype P] (net : SupplyNetwork V P)
    (d : V → ℕ → Ω → ℝ) (Ωset : Finset Ω) (tStart tEnd : ℕ) (plan : AllocationPlan V P) :
    IsFeasiblePlan net d Ωset tStart tEnd (plan.restrict net tStart tEnd) ↔
      IsFeasiblePlan net d Ωset tStart tEnd plan := by
  rw [isFeasiblePlan_def, isFeasiblePlan_def, isBinaryLoad_def, isBinaryLoad_def,
    constraintC1_def, constraintC1_def, constraintC2_def, constraintC2_def,
    constraintC3_def, constraintC3_def, constraintC4_def, constraintC4_def,
    constraintC5_def, constraintC5_def, constraintC6_def, constraintC6_def]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))))
  · exact forall₃_congr fun _ _ hij ↦ forall₂_congr fun _ ht ↦ by
      rw [AllocationPlan.restrict_load_of_mem hij ht]
  · refine forall₂_congr fun ω _ ↦ forall_congr' fun i ↦ forall₂_congr fun t ht ↦ ?_
    rw [Finset.sum_congr rfl (fun j hj ↦ by
        rw [AllocationPlan.restrict_ship_of_mem ((WeightedDigraph.mem_outReachable _).mp hj) ht]),
      excess_restrict net d tStart tEnd plan i (Finset.mem_Icc.mp ht).2 ω]
  · exact forall₃_congr fun _ _ hij ↦ forall₂_congr fun _ ht ↦ by
      rw [AllocationPlan.restrict_load_of_mem hij ht, AllocationPlan.restrict_ship_of_mem hij ht]
  · refine forall_congr' fun i ↦ forall₂_congr fun t ht ↦ ?_
    rw [Finset.sum_congr rfl (fun j hj ↦ by
      rw [AllocationPlan.restrict_load_of_mem ((WeightedDigraph.mem_outReachable _).mp hj) ht])]
  · refine forall_congr' fun k ↦ forall₂_congr fun t ht ↦ ?_
    rw [Finset.sum_congr rfl (fun i hi ↦ AllocationPlan.restrict_share_of_mem hi ht)]
  · exact forall₅_congr fun _ _ _ hij hjk ↦ forall₂_congr fun _ ht ↦ by
      rw [AllocationPlan.restrict_load_of_mem hij ht, AllocationPlan.restrict_load_of_mem hjk ht]
  · exact forall₂_congr fun ω _ ↦ forall_congr' fun i ↦ forall₂_congr fun t ht ↦ by
      rw [excess_restrict net d tStart tEnd plan i (Finset.mem_Icc.mp ht).2 ω]

/-- On finite `V` and `P`, the set of canonically truncated feasible plans is finite. -/
theorem finite_restricted_feasiblePlans [Fintype V] [Fintype P] (net : SupplyNetwork V P)
    (d : V → ℕ → Ω → ℝ) (Ωset : Finset Ω) (tStart tEnd : ℕ) :
    Set.Finite {p : AllocationPlan V P |
      p.restrict net tStart tEnd = p ∧ IsFeasiblePlan net d Ωset tStart tEnd p} := by
  let S := {p : AllocationPlan V P |
    p.restrict net tStart tEnd = p ∧ IsFeasiblePlan net d Ωset tStart tEnd p}
  let Code :=
    ((i : V) → (k : P) → (t : Finset.Icc tStart tEnd) → Fin (net.extraStock k t.1 + 1)) ×
    ((i : V) → (j : V) → (t : Finset.Icc tStart tEnd) →
      Fin (Nat.floor (net.maxDeliveryQty i) + 1)) ×
    ((i : V) → (j : V) → (t : Finset.Icc tStart tEnd) → Fin 2)
  have hshare : ∀ p ∈ S, ∀ i k t, p.share i k t ≤ net.extraStock k t := by
    intro p ⟨hres, hfeas⟩ i k t
    by_cases h : i ∈ net.groupNodes k ∧ t ∈ Finset.Icc tStart tEnd
    · have := Finset.single_le_sum (f := fun i' ↦ p.share i' k t) (fun _ _ ↦ Nat.zero_le _) h.1
      rwa [hfeas.c4 k t h.2] at this
    · rw [← hres, AllocationPlan.restrict_share_of_not_mem h]; exact Nat.zero_le _
  have hload : ∀ p ∈ S, ∀ i j t, p.load i j t ≤ 1 := by
    intro p ⟨hres, hfeas⟩ i j t
    by_cases h : net.Reachable i j ∧ t ∈ Finset.Icc tStart tEnd
    · exact hfeas.binaryLoad i j h.1 t h.2
    · rw [← hres, AllocationPlan.restrict_load_of_not_mem h]; exact Nat.zero_le _
  have hship : ∀ p ∈ S, ∀ i j t, p.ship i j t ≤ Nat.floor (net.maxDeliveryQty i) := by
    intro p ⟨hres, hfeas⟩ i j t
    by_cases h : net.Reachable i j ∧ t ∈ Finset.Icc tStart tEnd
    · have hld : (p.load i j t : ℝ) ≤ 1 := by exact_mod_cast hfeas.binaryLoad i j h.1 t h.2
      exact Nat.le_floor ((hfeas.c2 i j h.1 t h.2).2.trans
        (by nlinarith [net.maxDeliveryQty_nonneg i]))
    · rw [← hres, AllocationPlan.restrict_ship_of_not_mem h]; exact Nat.zero_le _
  let encode : S → Code := fun ⟨p, hp⟩ ↦
    (fun i k t ↦ ⟨p.share i k t.1, Nat.lt_succ_of_le (hshare p hp i k t.1)⟩,
     fun i j t ↦ ⟨p.ship i j t.1, Nat.lt_succ_of_le (hship p hp i j t.1)⟩,
     fun i j t ↦ ⟨p.load i j t.1, Nat.lt_succ_of_le (hload p hp i j t.1)⟩)
  have hinj : Function.Injective encode := by
    rintro ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ heq; apply Subtype.ext; dsimp only; ext i k t <;>
      by_cases ht : t ∈ Finset.Icc tStart tEnd
    · exact congrArg (fun f : Code ↦ (f.1 i k ⟨t, ht⟩).1) heq
    · rw [← hp₁.1, ← hp₂.1, AllocationPlan.restrict_share_of_not_mem (fun h ↦ ht h.2),
        AllocationPlan.restrict_share_of_not_mem (fun h ↦ ht h.2)]
    · exact congrArg (fun f : Code ↦ (f.2.1 i k ⟨t, ht⟩).1) heq
    · rw [← hp₁.1, ← hp₂.1, AllocationPlan.restrict_ship_of_not_mem (fun h ↦ ht h.2),
        AllocationPlan.restrict_ship_of_not_mem (fun h ↦ ht h.2)]
    · exact congrArg (fun f : Code ↦ (f.2.2 i k ⟨t, ht⟩).1) heq
    · rw [← hp₁.1, ← hp₂.1, AllocationPlan.restrict_load_of_not_mem (fun h ↦ ht h.2),
        AllocationPlan.restrict_load_of_not_mem (fun h ↦ ht h.2)]
  exact Set.finite_coe_iff.mp (Finite.of_injective encode hinj)

/-- **Finite feasible attainment**: any objective `F : AllocationPlan V P → ℝ` invariant under
`AllocationPlan.restrict` attains its minimum over any nonempty feasible set on
`[tStart, tEnd]`. -/
theorem exists_isLeast_of_feasible [Fintype V] [Fintype P] (net : SupplyNetwork V P)
    (d : V → ℕ → Ω → ℝ) (Ωset : Finset Ω) (tStart tEnd : ℕ) (F : AllocationPlan V P → ℝ)
    (hF : ∀ p, F (p.restrict net tStart tEnd) = F p)
    (h_nonempty : ∃ p, IsFeasiblePlan net d Ωset tStart tEnd p) :
    ∃ pStar, IsFeasiblePlan net d Ωset tStart tEnd pStar ∧
      IsLeast {y : ℝ | ∃ p, IsFeasiblePlan net d Ωset tStart tEnd p ∧ F p = y} (F pStar) := by
  let S := {p : AllocationPlan V P |
    p.restrict net tStart tEnd = p ∧ IsFeasiblePlan net d Ωset tStart tEnd p}
  let Y := {y : ℝ | ∃ p, IsFeasiblePlan net d Ωset tStart tEnd p ∧ F p = y}
  have hY_eq : Y = F '' S := by
    ext y; constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.restrict net tStart tEnd, ⟨AllocationPlan.restrict_idem net tStart tEnd p,
        (isFeasiblePlan_restrict_iff net d Ωset tStart tEnd p).mpr hp⟩, hF p⟩
    · rintro ⟨p, ⟨_, hp⟩, rfl⟩; exact ⟨p, hp, rfl⟩
  have hY_fin : Y.Finite := by
    rw [hY_eq]; exact (finite_restricted_feasiblePlans net d Ωset tStart tEnd).image F
  obtain ⟨yMin, hyMin_mem, hyMin_le⟩ := hY_fin.toFinset.exists_min_image id (by
    obtain ⟨p₀, hp₀⟩ := h_nonempty; exact ⟨F p₀, hY_fin.mem_toFinset.mpr ⟨p₀, hp₀, rfl⟩⟩)
  obtain ⟨pStar, hpStar_feas, hpStar_eq⟩ := hY_fin.mem_toFinset.mp hyMin_mem
  exact ⟨pStar, hpStar_feas, ⟨pStar, hpStar_feas, rfl⟩, fun y hy ↦
    hpStar_eq ▸ hyMin_le y (hY_fin.mem_toFinset.mpr hy)⟩

end Truncation

/-! ### Without-Redistribution Baseline Characterization -/

section NoRedistribution
variable {V P Ω : Type*} (net : SupplyNetwork V P)

/-- **Without-redistribution feasibility characterization**: when `ship = 0`, `load = 0`, and
`0 ≤ maxLoads i`, feasibility reduces identically to `(C₄)` and `(C₆)`. -/
theorem isFeasiblePlan_of_isNoRedistribution [Fintype V] [Fintype P] (d : V → ℕ → Ω → ℝ)
    (Ωset : Finset Ω) (tStart tEnd : ℕ) {plan : AllocationPlan V P}
    (h : plan.IsNoRedistribution) (hQ : ∀ i, (0 : WithTop ℝ) ≤ net.maxLoads i) :
    IsFeasiblePlan net d Ωset tStart tEnd plan ↔
      ConstraintC4 net tStart tEnd plan ∧ ConstraintC6 net d Ωset tStart tEnd plan := by
  refine ⟨fun hf ↦ ⟨hf.c4, hf.c6⟩, fun ⟨hc4, hc6⟩ ↦ ⟨fun i j _ t _ ↦ by simp [h.2], ?_,
    fun i j _ t _ ↦ by simp [h.1, h.2], fun i t _ ↦ by simpa [h.2] using hQ i, hc4,
    fun i j k _ _ t _ ↦ by simp [h.2], hc6⟩⟩
  intro ω _ i t _; simp only [h.1, Nat.cast_zero, Finset.sum_const_zero]
  exact mul_nonneg (net.shareProp_nonneg i) (excess_nonneg net d tStart plan i t ω)

/-- Existence of a feasible without-redistribution plan when load limits are nonnegative, storage
capacities are `⊤`, and every group with positive extra stock is nonempty. -/
theorem exists_noRedistribution_feasible [Fintype V] [Fintype P] (d : V → ℕ → Ω → ℝ)
    (Ωset : Finset Ω) (tStart tEnd : ℕ) (hQ : ∀ i, (0 : WithTop ℝ) ≤ net.maxLoads i)
    (hcap : ∀ i, net.storageCap i = ⊤)
    (hgrp : ∀ k : P, ∀ t ∈ Finset.Icc tStart tEnd,
      0 < net.extraStock k t → (net.groupNodes k).Nonempty) :
    ∃ plan : AllocationPlan V P,
      plan.IsNoRedistribution ∧ IsFeasiblePlan net d Ωset tStart tEnd plan := by
  classical
  let shareFn : V → P → ℕ → ℕ := fun i k t ↦
    if h : t ∈ Finset.Icc tStart tEnd ∧ 0 < net.extraStock k t then
      if i = (hgrp k t h.1 h.2).choose then net.extraStock k t else 0
    else 0
  let plan : AllocationPlan V P := ⟨shareFn, fun _ _ _ ↦ 0, fun _ _ _ ↦ 0⟩
  have hnr : plan.IsNoRedistribution := ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  have hc4 : ConstraintC4 net tStart tEnd plan := by
    intro k t ht; by_cases hpos : 0 < net.extraStock k t
    · have hcond : t ∈ Finset.Icc tStart tEnd ∧ 0 < net.extraStock k t := ⟨ht, hpos⟩
      have hcongr : (∑ i ∈ net.groupNodes k, plan.share i k t) =
          ∑ i ∈ net.groupNodes k,
            if i = (hgrp k t ht hpos).choose then net.extraStock k t else 0 :=
        Finset.sum_congr rfl fun i _ ↦ by dsimp [plan, shareFn]; split_ifs <;> rfl
      rw [hcongr, Finset.sum_ite_eq']; simp [(hgrp k t ht hpos).choose_spec]
    · have hcond : ¬ (t ∈ Finset.Icc tStart tEnd ∧ 0 < net.extraStock k t) := fun h ↦ hpos h.2
      have hzero : (∑ i ∈ net.groupNodes k, plan.share i k t) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by dsimp [plan, shareFn]; split_ifs; rfl
      rw [hzero, show net.extraStock k t = 0 by omega]
  exact ⟨plan, hnr, (isFeasiblePlan_of_isNoRedistribution net d Ωset tStart tEnd hnr hQ).mpr
    ⟨hc4, fun ω _ i t _ ↦ by rw [hcap i]; exact le_top⟩⟩

end NoRedistribution

/-! ### Concrete Non-Degenerate Two-Hospital Multi-Period Witness -/

section Witness

/-- Two-hospital network (`Fin 2` nodes, `Fin 1` shared regional group) built on
`finTwoCompleteGraph` (`ℓ_{01} = 2`, `ℓ_{10} = 3`) with `Q = 1`, `a = 12`, and `γ = 0.5`. -/
noncomputable def twoHospitalNetwork : SupplyNetwork (Fin 2) (Fin 1) where
  toWeightedDigraph := finTwoCompleteGraph
  groupNodes _ := Finset.univ
  initStock i := if i = 0 then 10 else 1
  initStock_nonneg i := by fin_cases i <;> norm_num
  extraStock _ t := if t = 1 then 2 else if t = 2 then 1 else 0
  maxLoads _ := (1 : ℝ)
  shareProp _ := 0.5
  shareProp_nonneg _ := by norm_num
  shareProp_le_one _ := by norm_num
  maxDeliveryQty _ := 4
  maxDeliveryQty_nonneg _ := by norm_num
  storageCap _ := (12 : ℝ)

@[simp] theorem twoHospitalNetwork_groupNodes (k : Fin 1) :
    twoHospitalNetwork.groupNodes k = Finset.univ := rfl
@[simp] theorem twoHospitalNetwork_initStock (i : Fin 2) :
    twoHospitalNetwork.initStock i = if i = 0 then 10 else 1 := rfl
@[simp] theorem twoHospitalNetwork_extraStock (k : Fin 1) (t : ℕ) :
    twoHospitalNetwork.extraStock k t = if t = 1 then 2 else if t = 2 then 1 else 0 := rfl

/-- Baseline Real-scenario demand for the 2-hospital 3-period witness. -/
def twoHospitalRealDemand (i : Fin 2) (t : ℕ) : ℝ :=
  if i = 0 then 2 else if t = 1 then 1 else if t = 2 then 2 else 6
lemma twoHospitalRealDemand_def (i : Fin 2) (t : ℕ) : twoHospitalRealDemand i t =
    if i = 0 then 2 else if t = 1 then 1 else if t = 2 then 2 else 6 := rfl

private lemma twoHospitalRealDemand_nonneg (i : Fin 2) (t : ℕ) :
    0 ≤ twoHospitalRealDemand i t := by
  fin_cases i
  · simp [twoHospitalRealDemand]
  · dsimp [twoHospitalRealDemand]; split_ifs <;> norm_num

/-- Three-scenario distribution (`0`: Real, `1`: Pessimistic `+50%`, `2`: Optimistic `-50%`). -/
noncomputable def twoHospitalScenario : ScenarioDistribution (Fin 2) (Fin 3) where
  demand i t ω := if ω = 0 then twoHospitalRealDemand i t
    else if ω = 1 then pessimisticDemand (fun _ ↦ 0.5) twoHospitalRealDemand i t
    else optimisticDemand (fun _ ↦ 0.5) twoHospitalRealDemand i t
  demand_nonneg i t ω := by
    fin_cases ω <;> dsimp
    · exact twoHospitalRealDemand_nonneg i t
    · exact pessimisticDemand_nonneg (by norm_num) (twoHospitalRealDemand_nonneg i t)
    · exact optimisticDemand_nonneg (by norm_num) (twoHospitalRealDemand_nonneg i t)
  prob ω := if ω = 0 then (1 / 2 : ℝ) else (1 / 4 : ℝ)
  prob_nonneg ω := by fin_cases ω <;> norm_num
  sum_prob := by rw [Fin.sum_univ_three]; norm_num

@[simp] theorem twoHospitalScenario_demand (i : Fin 2) (t : ℕ) (ω : Fin 3) :
    twoHospitalScenario.demand i t ω = if ω = 0 then twoHospitalRealDemand i t
      else if ω = 1 then pessimisticDemand (fun _ ↦ 0.5) twoHospitalRealDemand i t
      else optimisticDemand (fun _ ↦ 0.5) twoHospitalRealDemand i t := rfl
@[simp] theorem twoHospitalScenario_prob (ω : Fin 3) :
    twoHospitalScenario.prob ω = if ω = 0 then (1 / 2 : ℝ) else (1 / 4 : ℝ) := rfl

/-- Redistribution plan sending `3` ventilators from hospital `0` to `1` at `t = 1` (arriving at
`t = 3`) and routing all extra stock to hospital `1`. -/
def twoHospitalPlan : AllocationPlan (Fin 2) (Fin 1) where
  share i _ t := if i = 1 then (if t = 1 then 2 else if t = 2 then 1 else 0) else 0
  ship i j t := if i = 0 ∧ j = 1 ∧ t = 1 then 3 else 0
  load i j t := if i = 0 ∧ j = 1 ∧ t = 1 then 1 else 0

@[simp] theorem twoHospitalPlan_share (i : Fin 2) (k : Fin 1) (t : ℕ) :
    twoHospitalPlan.share i k t =
      if i = 1 then (if t = 1 then 2 else if t = 2 then 1 else 0) else 0 := rfl
@[simp] theorem twoHospitalPlan_ship (i j : Fin 2) (t : ℕ) :
    twoHospitalPlan.ship i j t = if i = 0 ∧ j = 1 ∧ t = 1 then 3 else 0 := rfl

/-- Without-redistribution baseline with identical extra-stock sharing and zero transfers. -/
def twoHospitalNoRedistPlan : AllocationPlan (Fin 2) (Fin 1) where
  share i _ t := if i = 1 then (if t = 1 then 2 else if t = 2 then 1 else 0) else 0
  ship _ _ _ := 0; load _ _ _ := 0

private lemma twoHospitalNetwork_outReachable (i : Fin 2) :
    twoHospitalNetwork.outReachable i = Finset.univ := by
  ext j; simp only [WeightedDigraph.mem_outReachable, Finset.mem_univ, iff_true]
  change finTwoCompleteGraph.Reachable i j
  rw [← WeightedDigraph.mem_reachablePairs (G := finTwoCompleteGraph) (p := (i, j)),
    finTwoCompleteGraph_spec.1]; exact Finset.mem_univ _
private lemma twoHospitalNetwork_inReachable (i : Fin 2) :
    twoHospitalNetwork.inReachable i = Finset.univ := by
  ext j; simp only [WeightedDigraph.mem_inReachable, Finset.mem_univ, iff_true]
  change finTwoCompleteGraph.Reachable j i
  rw [← WeightedDigraph.mem_reachablePairs (G := finTwoCompleteGraph) (p := (j, i)),
    finTwoCompleteGraph_spec.1]; exact Finset.mem_univ _

private lemma twoHospital_cumStock_plan (i : Fin 2) {t : ℕ} (ht1 : 1 ≤ t) (ht3 : t ≤ 3) :
    cumStock twoHospitalNetwork 1 twoHospitalPlan i t =
      if i = 0 then 10 else if t = 1 then 3 else 4 := by
  classical
  rw [cumStock_def, show @Finset.filter (Fin 1) (fun k ↦ i ∈ twoHospitalNetwork.groupNodes k)
    (fun _ ↦ Classical.propDecidable _) Finset.univ = Finset.univ from
      Finset.ext fun _ ↦ by simp, Fin.sum_univ_one]
  fin_cases i <;> dsimp
  · simp
  · have hcast := congrArg (Nat.cast : ℕ → ℝ) (show (∑ t' ∈ Finset.Icc 1 t,
      twoHospitalPlan.share 1 0 t') = if t = 1 then 2 else 3 by
      simp only [twoHospitalPlan_share, ↓reduceIte]; interval_cases t <;> decide)
    push_cast at hcast; simp only [twoHospitalPlan_share, ↓reduceIte] at hcast
    rw [hcast]; split_ifs <;> norm_num

private lemma twoHospital_cumReceived_plan (i : Fin 2) {t : ℕ} (ht1 : 1 ≤ t) (ht3 : t ≤ 3) :
    cumReceived twoHospitalNetwork 1 twoHospitalPlan i t = if i = 1 ∧ t = 3 then 3 else 0 := by
  classical
  rw [cumReceived_def, twoHospitalNetwork_inReachable, Fin.sum_univ_two]
  have h1 : (∑ t' ∈ @Finset.filter ℕ
      (fun t' ↦ (t' : ℝ) + twoHospitalNetwork.shortestPathLength 1 i ≤ (t : ℝ))
      (fun _ ↦ Classical.propDecidable _) (Finset.Icc 1 t),
      (twoHospitalPlan.ship 1 i t' : ℝ)) = 0 :=
    Finset.sum_eq_zero fun t' _ ↦ by simp
  rw [h1, add_zero]; fin_cases i <;> dsimp
  · simp
  · have hlen : twoHospitalNetwork.shortestPathLength 0 1 = 2 := finTwoCompleteGraph_spec.2.1
    have hcongr : @Finset.filter ℕ
        (fun t' ↦ (t' : ℝ) + twoHospitalNetwork.shortestPathLength 0 1 ≤ (t : ℝ))
        (fun _ ↦ Classical.propDecidable _) (Finset.Icc 1 t) =
        (Finset.Icc 1 t).filter (fun t' ↦ t' + 2 ≤ t) := by
      ext x; simp only [Finset.mem_filter, hlen]; exact and_congr_right fun _ ↦ by norm_cast
    have hcast : (∑ t' ∈ (Finset.Icc 1 t).filter (fun t' ↦ t' + 2 ≤ t),
        ((if (0 : Fin 2) = 0 ∧ (1 : Fin 2) = 1 ∧ t' = 1 then 3 else 0 : ℕ) : ℝ)) =
        if t = 3 then 3 else 0 := by
      interval_cases t <;> norm_num
    rw [hcongr, hcast]; simp

private lemma twoHospital_cumDelivered_plan (i : Fin 2) {t : ℕ} (ht1 : 1 ≤ t) (ht3 : t ≤ 3) :
    cumDelivered twoHospitalNetwork 1 twoHospitalPlan i t = if i = 0 then 3 else 0 := by
  rw [cumDelivered_def, twoHospitalNetwork_outReachable, Fin.sum_univ_two]
  fin_cases i <;> dsimp
  · have hcast : (∑ t' ∈ Finset.Icc 1 t,
        ((if (0 : Fin 2) = 0 ∧ (1 : Fin 2) = 1 ∧ t' = 1 then 3 else 0 : ℕ) : ℝ)) = 3 := by
      exact_mod_cast show (∑ t' ∈ Finset.Icc 1 t,
        if (0 : Fin 2) = 0 ∧ (1 : Fin 2) = 1 ∧ t' = 1 then 3 else 0) = 3 by
        interval_cases t <;> decide
    rw [hcast]; simp
  · simp

/-- **Concrete two-hospital multi-period multi-scenario witness**: both `twoHospitalPlan` and
`twoHospitalNoRedistPlan` are globally feasible for `twoHospitalNetwork` and `twoHospitalScenario`
over `T = {1, 2, 3}`, and redistribution eliminates hospital `1`'s period-`3` Real-scenario
shortage (`0` vs. `2`). -/
theorem twoHospital_spec :
    IsGloballyFeasible twoHospitalNetwork twoHospitalScenario 3 twoHospitalPlan ∧
      twoHospitalNoRedistPlan.IsNoRedistribution ∧
      IsGloballyFeasible twoHospitalNetwork twoHospitalScenario 3 twoHospitalNoRedistPlan ∧
      posNonCoveredDemand twoHospitalNetwork twoHospitalScenario.demand 1 twoHospitalPlan 1 3 0 =
        0 ∧
      posNonCoveredDemand twoHospitalNetwork twoHospitalScenario.demand 1
          twoHospitalNoRedistPlan 1 3 0 = 2 := by
  have hpre : ∀ i : Fin 2, ∀ t ∈ Finset.Icc 1 3,
      preDemandStock twoHospitalNetwork 1 twoHospitalPlan i t =
        if i = 0 then (if t = 1 then 10 else 7)
        else (if t = 1 then 3 else if t = 2 then 4 else 7) := by
    intro i t ht; rcases Finset.mem_Icc.mp ht with ⟨ht1, ht3⟩
    rw [preDemandStock_def, prevDelivered_eq_cumDelivered_sub_one,
      twoHospital_cumStock_plan i ht1 ht3, twoHospital_cumReceived_plan i ht1 ht3]
    interval_cases t
    · rw [cumDelivered_def, show Finset.Icc 1 (1 - 1) = ∅ by decide]; fin_cases i <;> norm_num
    · rw [twoHospital_cumDelivered_plan i (by decide) (by decide)]; fin_cases i <;> norm_num
    · rw [twoHospital_cumDelivered_plan i (by decide) (by decide)]; fin_cases i <;> norm_num
  have hfeas_plan :
      IsGloballyFeasible twoHospitalNetwork twoHospitalScenario 3 twoHospitalPlan := by
    rw [isGloballyFeasible_def, isFeasiblePlan_def]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j _ t _; dsimp [twoHospitalPlan]; split_ifs <;> decide
    · intro ω _ i t ht; rw [twoHospitalNetwork_outReachable, Fin.sum_univ_two]
      by_cases h01 : i = 0 ∧ t = 1
      · rcases h01 with ⟨rfl, rfl⟩; rw [excess_def, hpre _ _ ht]
        fin_cases ω <;> simp [twoHospitalNetwork, twoHospitalRealDemand,
          pessimisticDemand, optimisticDemand] <;> norm_num
      · exact le_trans (by simp [h01])
          (mul_nonneg (twoHospitalNetwork.shareProp_nonneg _) (excess_nonneg ..))
    · intro i j _ t _; dsimp [twoHospitalNetwork, twoHospitalPlan]; split_ifs <;> norm_num
    · intro i t _; rw [twoHospitalNetwork_outReachable, Fin.sum_univ_two]
      change ((_ : ℝ) : WithTop ℝ) ≤ WithTop.some (1 : ℝ); rw [WithTop.coe_le_coe]
      fin_cases i <;> simp [twoHospitalPlan]; split_ifs <;> norm_num
    · intro k t _; change ∑ i ∈ Finset.univ, _ = _; rw [Fin.sum_univ_two]
      dsimp [twoHospitalNetwork, twoHospitalPlan]; split_ifs <;> norm_num
    · intro i j k _ _ t _
      by_cases ht1 : t = 1 <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp [twoHospitalPlan, ht1]
    · intro ω _ i t ht
      rw [show twoHospitalNetwork.storageCap i = ((12 : ℝ) : WithTop ℝ) by
        simp [twoHospitalNetwork], WithTop.coe_le_coe, excess_le_iff]
      refine ⟨by norm_num, le_trans (sub_le_self _ (twoHospitalScenario.demand_nonneg i t ω)) ?_⟩
      rw [hpre i t ht]; rcases Finset.mem_Icc.mp ht with ⟨ht1, ht3⟩
      fin_cases i <;> interval_cases t <;> norm_num
  have hnr : twoHospitalNoRedistPlan.IsNoRedistribution := ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  have hS_nr : ∀ i t, cumStock twoHospitalNetwork 1 twoHospitalNoRedistPlan i t =
      cumStock twoHospitalNetwork 1 twoHospitalPlan i t := fun _ _ ↦ rfl
  have hfeas_nr :
      IsGloballyFeasible twoHospitalNetwork twoHospitalScenario 3 twoHospitalNoRedistPlan := by
    rw [isGloballyFeasible_def, isFeasiblePlan_of_isNoRedistribution _ _ _ _ _ hnr (fun _ ↦ by
      change (0 : WithTop ℝ) ≤ WithTop.some (1 : ℝ); exact WithTop.coe_le_coe.mpr zero_le_one)]
    refine ⟨fun _ _ _ ↦ by
      change ∑ i ∈ Finset.univ, _ = _; rw [Fin.sum_univ_two]
      dsimp [twoHospitalNetwork, twoHospitalNoRedistPlan]; split_ifs <;> norm_num, ?_⟩
    intro ω _ i t ht
    rw [show twoHospitalNetwork.storageCap i = ((12 : ℝ) : WithTop ℝ) by simp [twoHospitalNetwork],
      WithTop.coe_le_coe, excess_le_iff]
    refine ⟨by norm_num, le_trans (sub_le_self _ (twoHospitalScenario.demand_nonneg i t ω)) ?_⟩
    rw [preDemandStock_def, cumReceived_eq_zero_of_isNoRedistribution _ _ hnr,
      prevDelivered_eq_zero_of_isNoRedistribution _ _ hnr, hS_nr,
      twoHospital_cumStock_plan i (Finset.mem_Icc.mp ht).1 (Finset.mem_Icc.mp ht).2]
    rcases Finset.mem_Icc.mp ht with ⟨ht1, ht3⟩; fin_cases i <;> interval_cases t <;> norm_num
  have hncd_plan :
      posNonCoveredDemand twoHospitalNetwork twoHospitalScenario.demand 1 twoHospitalPlan 1 3 0 =
        0 := by
    rw [posNonCoveredDemand_def, nonCoveredDemand_def,
      twoHospital_cumDelivered_plan 1 (by decide) (by decide),
      twoHospital_cumStock_plan 1 (by decide) (by decide),
      twoHospital_cumReceived_plan 1 (by decide) (by decide)]
    simp [twoHospitalScenario, twoHospitalRealDemand]; norm_num
  have hncd_nr :
      posNonCoveredDemand twoHospitalNetwork twoHospitalScenario.demand 1
          twoHospitalNoRedistPlan 1 3 0 = 2 := by
    rw [posNonCoveredDemand_def, nonCoveredDemand_def,
      cumDelivered_eq_zero_of_isNoRedistribution _ _ hnr,
      cumReceived_eq_zero_of_isNoRedistribution _ _ hnr, hS_nr,
      twoHospital_cumStock_plan 1 (by decide) (by decide)]
    simp [twoHospitalScenario, twoHospitalRealDemand]; norm_num
  exact ⟨hfeas_plan, hnr, hfeas_nr, hncd_plan, hncd_nr⟩

end Witness
end Papers.arxiv_2012_02062
