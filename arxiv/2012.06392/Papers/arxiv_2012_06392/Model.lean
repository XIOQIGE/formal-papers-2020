module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoît Sohet, Yezekael Hayel, Olivier
   Beaude, Alban Jeandin, "Hierarchical coupled driving-and-charging model of electric vehicles,
   stations and grid operators", arXiv:2012.06392 (v2), https://arxiv.org/abs/2012.06392, DOI:
   https://doi.org/10.1109/TSG.2021.3107896. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_06392.WaterFilling
public import PaperLib.Optimization.PiecewiseLinear.Epigraph
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coupled Routing-Charging Model, Wardrop Equilibrium, and Operator Objectives

This module formalizes the multiclass coupled transportation-and-charging model, its flow space
`EuclideanSpace ℝ (FlowKey Path)`, Bureau of Public Roads (BPR) arc latencies, hub charging needs,
Locational Marginal Pricing (LMP) path costs, feasible flow polytope properties (nonemptiness,
convexity, closedness, and compactness), Wardrop equilibria, the electricity supply contract,
the Charging Service Operator (CSO) and Electrical Network Operator (ENO) objectives, and the
Bus Injection Model power-balance equations.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2012_06392

private theorem continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a t ha ih =>
      have h1 : Continuous (f a) := hf a (Finset.mem_insert_self a t)
      have h2 : Continuous (fun x ↦ ∑ i ∈ t, f i x) :=
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      simp_rw [Finset.sum_insert ha]
      exact h1.add h2

private theorem continuousOn_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {S : Set α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert a t ha ih =>
      have h1 : ContinuousOn (f a) S := hf a (Finset.mem_insert_self a t)
      have h2 : ContinuousOn (fun x ↦ ∑ i ∈ t, f i x) S :=
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      simp_rw [Finset.sum_insert ha]
      exact h1.add h2

section Types

/-- The three vehicle classes in the coupled routing-charging model: gasoline vehicles (`gv`),
low-SoC electric vehicles forced to charge at a hub (`ev0`), and flexible electric vehicles that
may charge either at a hub or later at home (`ev1`). -/
inductive VehicleClass : Type
  | gv
  | ev0
  | ev1
  deriving DecidableEq

/-- Explicit equivalence between `VehicleClass` and `Fin 3`. -/
def vehicleClassEquivFin : VehicleClass ≃ Fin 3 where
  toFun
    | .gv => 0
    | .ev0 => 1
    | .ev1 => 2
  invFun
    | ⟨0, _⟩ => .gv
    | ⟨1, _⟩ => .ev0
    | ⟨2, _⟩ => .ev1
  left_inv s := by cases s <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Finite enumeration of the three vehicle classes. -/
instance instFintypeVehicleClass : Fintype VehicleClass :=
  Fintype.ofEquiv (Fin 3) vehicleClassEquivFin.symm

/-- Decision key indexing a flow component: gasoline vehicles on path `r`, class-`e₀` EVs
charging at the hub of `r`, class-`e₁` EVs charging at the hub of `r`, or class-`e₁` EVs parking
at the hub of `r` and charging later at home. -/
inductive FlowKey (Path : Type*)
  | gv (r : Path)
  | ev0Hub (r : Path)
  | ev1Hub (r : Path)
  | ev1Home (r : Path)
  deriving DecidableEq

/-- Explicit equivalence between `FlowKey Path` and `Fin 4 × Path`. -/
def flowKeyEquivProd (Path : Type*) : FlowKey Path ≃ Fin 4 × Path where
  toFun
    | .gv r => (0, r)
    | .ev0Hub r => (1, r)
    | .ev1Hub r => (2, r)
    | .ev1Home r => (3, r)
  invFun
    | (⟨0, _⟩, r) => .gv r
    | (⟨1, _⟩, r) => .ev0Hub r
    | (⟨2, _⟩, r) => .ev1Hub r
    | (⟨3, _⟩, r) => .ev1Home r
  left_inv k := by cases k <;> rfl
  right_inv p := by
    rcases p with ⟨i, r⟩
    fin_cases i <;> rfl

/-- Finite enumeration of decision keys when the path set is finite. -/
instance instFintypeFlowKey {Path : Type*} [Fintype Path] : Fintype (FlowKey Path) :=
  Fintype.ofEquiv (Fin 4 × Path) (flowKeyEquivProd Path).symm

/-- The vehicle class associated with a decision key. -/
def FlowKey.vehicleClass {Path : Type*} : FlowKey Path → VehicleClass
  | .gv _ => .gv
  | .ev0Hub _ => .ev0
  | .ev1Hub _ => .ev1
  | .ev1Home _ => .ev1

@[simp]
theorem FlowKey.vehicleClass_gv {Path : Type*} (r : Path) :
    (FlowKey.gv r).vehicleClass = .gv := by rfl

@[simp]
theorem FlowKey.vehicleClass_ev0Hub {Path : Type*} (r : Path) :
    (FlowKey.ev0Hub r).vehicleClass = .ev0 := by rfl

@[simp]
theorem FlowKey.vehicleClass_ev1Hub {Path : Type*} (r : Path) :
    (FlowKey.ev1Hub r).vehicleClass = .ev1 := by rfl

@[simp]
theorem FlowKey.vehicleClass_ev1Home {Path : Type*} (r : Path) :
    (FlowKey.ev1Home r).vehicleClass = .ev1 := by rfl

/-- The underlying commuting path of a decision key. -/
def FlowKey.path {Path : Type*} : FlowKey Path → Path
  | .gv r => r
  | .ev0Hub r => r
  | .ev1Hub r => r
  | .ev1Home r => r

@[simp]
theorem FlowKey.path_gv {Path : Type*} (r : Path) : (FlowKey.gv r).path = r := by rfl

@[simp]
theorem FlowKey.path_ev0Hub {Path : Type*} (r : Path) : (FlowKey.ev0Hub r).path = r := by rfl

@[simp]
theorem FlowKey.path_ev1Hub {Path : Type*} (r : Path) : (FlowKey.ev1Hub r).path = r := by rfl

@[simp]
theorem FlowKey.path_ev1Home {Path : Type*} (r : Path) : (FlowKey.ev1Home r).path = r := by rfl

/-- Indicator for whether a decision key corresponds to charging at the destination hub. -/
def FlowKey.chargesAtHub {Path : Type*} : FlowKey Path → Bool
  | .gv _ => false
  | .ev0Hub _ => true
  | .ev1Hub _ => true
  | .ev1Home _ => false

@[simp]
theorem FlowKey.chargesAtHub_gv {Path : Type*} (r : Path) :
    (FlowKey.gv r).chargesAtHub = false := by rfl

@[simp]
theorem FlowKey.chargesAtHub_ev0Hub {Path : Type*} (r : Path) :
    (FlowKey.ev0Hub r).chargesAtHub = true := by rfl

@[simp]
theorem FlowKey.chargesAtHub_ev1Hub {Path : Type*} (r : Path) :
    (FlowKey.ev1Hub r).chargesAtHub = true := by rfl

@[simp]
theorem FlowKey.chargesAtHub_ev1Home {Path : Type*} (r : Path) :
    (FlowKey.ev1Home r).chargesAtHub = false := by rfl

/-- Parameters of the coupled transportation-network, smart-charging, and distribution-grid
model over `T` discrete time slots. -/
structure CoupledModel (Arc Hub OD Path : Type*) (T : ℕ)
    [DecidableEq Arc] [DecidableEq Hub] [DecidableEq OD] where
  /-- Origin-destination pair served by each path. -/
  pathOD : Path → OD
  /-- Parking and charging hub associated with each path. -/
  pathHub : Path → Hub
  /-- Road arcs traversed by each path. -/
  pathArcs : Path → Finset Arc
  /-- Length `l_a` of each road arc. -/
  arcLength : Arc → ℝ
  /-- Positivity of road arc lengths. -/
  arcLength_pos : ∀ a, 0 < arcLength a
  /-- Speed limit `v_a` of each road arc. -/
  arcSpeed : Arc → ℝ
  /-- Positivity of road arc speed limits. -/
  arcSpeed_pos : ∀ a, 0 < arcSpeed a
  /-- Capacity `C_a` of each road arc. -/
  arcCap : Arc → ℝ
  /-- Positivity of road arc capacities. -/
  arcCap_pos : ∀ a, 0 < arcCap a
  /-- Value of time `τ` converting travel time into monetary cost. -/
  valTime : ℝ
  /-- Positivity of the value of time. -/
  valTime_pos : 0 < valTime
  /-- Public transport fare and post-parking travel cost `t_i` from hub `i` to the workplace. -/
  ptFare : Hub → ℝ
  /-- Every origin-destination pair admits at least one available commuting path. -/
  odHasPath : ∀ ω : OD, ∃ r : Path, pathOD r = ω
  /-- Commuting demand `X_s^{OD}` for vehicle class `s` on origin-destination pair `ω`. -/
  demand : VehicleClass → OD → ℝ
  /-- Nonnegativity of commuting demands. -/
  demand_nonneg : ∀ s ω, 0 ≤ demand s ω
  /-- Electric energy consumed per unit distance `m_e`. -/
  evEnergyPerDist : ℝ
  /-- Nonnegativity of EV energy consumption per unit distance. -/
  evEnergyPerDist_nonneg : 0 ≤ evEnergyPerDist
  /-- Fuel consumed per unit distance `m_g` by gasoline vehicles. -/
  gvEnergyPerDist : ℝ
  /-- Nonnegativity of GV fuel consumption per unit distance. -/
  gvEnergyPerDist_nonneg : 0 ≤ gvEnergyPerDist
  /-- Initial state-of-charge deficit `s_0` for class-`e₀` EVs. -/
  initDeficit0 : ℝ
  /-- Nonnegativity of `s_0`. -/
  initDeficit0_nonneg : 0 ≤ initDeficit0
  /-- Initial state-of-charge deficit `s_1` for class-`e₁` EVs. -/
  initDeficit1 : ℝ
  /-- Nonnegativity of `s_1`. -/
  initDeficit1_nonneg : 0 ≤ initDeficit1
  /-- Unit fuel price `λ_g` for gasoline vehicles. -/
  gasPrice : ℝ
  /-- Constant home charging unit price `λ_H^0`. -/
  homePrice : ℝ
  /-- Constant charging unit price `λ_S^0` at city-managed (non-CSO) hubs. -/
  cityHubPrice : ℝ
  /-- Set `H_cso` of hubs managed by the Charging Service Operator. -/
  csoHubs : Finset Hub
  /-- Nonflexible electricity load `ℓ_{i,t}^0` at hub `i` and time slot `t`. -/
  nonflexLoad : Hub → Fin T → ℝ
  /-- Nonnegativity of nonflexible hub loads. -/
  nonflexLoad_nonneg : ∀ i t, 0 ≤ nonflexLoad i t
  /-- Nondecreasing ordering of nonflexible loads across time slots at each hub. -/
  nonflexLoad_mono : ∀ i, Monotone (nonflexLoad i)
  /-- Regulator upper bound `ᾱ` on the CSO price multiplier. -/
  alphaMax : ℝ
  /-- Positivity of `ᾱ`. -/
  alphaMax_pos : 0 < alphaMax
  /-- Linear contract tariff slope `q` below the contracted power threshold `P`. -/
  contractRate : ℝ
  /-- Positivity of `q`. -/
  contractRate_pos : 0 < contractRate
  /-- Linear penalty tariff slope `q̄` above the contracted power threshold `P`. -/
  excessRate : ℝ
  /-- Strict ordering `q < q̄` between normal and excess contract tariff slopes. -/
  contractRate_lt_excessRate : contractRate < excessRate
  /-- Regulator upper bound `P̄` on the ENO contracted power threshold. -/
  powerMax : ℝ
  /-- Positivity of `P̄`. -/
  powerMax_pos : 0 < powerMax
  /-- Monetary conversion weight `β` for marginal distribution-grid costs. -/
  gridCostWeight : ℝ
  /-- Nonnegativity of `β`. -/
  gridCostWeight_nonneg : 0 ≤ gridCostWeight

end Types

section RoutingAndCosts

variable {Arc Hub OD Path : Type*} {T : ℕ}
variable [DecidableEq Arc] [DecidableEq Hub] [DecidableEq OD]

/-- Total driving length `l_r = ∑_{a ∈ r} l_a` of path `r`. -/
def CoupledModel.pathLength (M : CoupledModel Arc Hub OD Path T) (r : Path) : ℝ :=
  ∑ a ∈ M.pathArcs r, M.arcLength a

/-- Unfolding identity for `CoupledModel.pathLength`. -/
theorem CoupledModel.pathLength_def (M : CoupledModel Arc Hub OD Path T) (r : Path) :
    M.pathLength r = ∑ a ∈ M.pathArcs r, M.arcLength a := by
  unfold CoupledModel.pathLength; rfl

/-- Path lengths are nonnegative. -/
theorem CoupledModel.pathLength_nonneg (M : CoupledModel Arc Hub OD Path T) (r : Path) :
    0 ≤ M.pathLength r := by
  rw [M.pathLength_def]
  exact Finset.sum_nonneg fun a _ ↦ le_of_lt (M.arcLength_pos a)

/-- Energy or fuel requirement `ℓ_{s,r}` associated with a decision key. -/
def CoupledModel.keyEnergy (M : CoupledModel Arc Hub OD Path T) : FlowKey Path → ℝ
  | .gv r => M.pathLength r * M.gvEnergyPerDist
  | .ev0Hub r => M.pathLength r * M.evEnergyPerDist + M.initDeficit0
  | .ev1Hub r => M.pathLength r * M.evEnergyPerDist + M.initDeficit1
  | .ev1Home r => M.pathLength r * M.evEnergyPerDist + M.initDeficit1

@[simp]
theorem CoupledModel.keyEnergy_gv (M : CoupledModel Arc Hub OD Path T) (r : Path) :
    M.keyEnergy (.gv r) = M.pathLength r * M.gvEnergyPerDist := by rfl

@[simp]
theorem CoupledModel.keyEnergy_ev0Hub (M : CoupledModel Arc Hub OD Path T) (r : Path) :
    M.keyEnergy (.ev0Hub r) = M.pathLength r * M.evEnergyPerDist + M.initDeficit0 := by rfl

@[simp]
theorem CoupledModel.keyEnergy_ev1Hub (M : CoupledModel Arc Hub OD Path T) (r : Path) :
    M.keyEnergy (.ev1Hub r) = M.pathLength r * M.evEnergyPerDist + M.initDeficit1 := by rfl

@[simp]
theorem CoupledModel.keyEnergy_ev1Home (M : CoupledModel Arc Hub OD Path T) (r : Path) :
    M.keyEnergy (.ev1Home r) = M.pathLength r * M.evEnergyPerDist + M.initDeficit1 := by rfl

/-- Energy requirements are nonnegative for every decision key. -/
theorem CoupledModel.keyEnergy_nonneg (M : CoupledModel Arc Hub OD Path T) (k : FlowKey Path) :
    0 ≤ M.keyEnergy k := by
  cases k with
  | gv r => exact mul_nonneg (M.pathLength_nonneg r) M.gvEnergyPerDist_nonneg
  | ev0Hub r =>
      exact add_nonneg (mul_nonneg (M.pathLength_nonneg r) M.evEnergyPerDist_nonneg)
        M.initDeficit0_nonneg
  | ev1Hub r =>
      exact add_nonneg (mul_nonneg (M.pathLength_nonneg r) M.evEnergyPerDist_nonneg)
        M.initDeficit1_nonneg
  | ev1Home r =>
      exact add_nonneg (mul_nonneg (M.pathLength_nonneg r) M.evEnergyPerDist_nonneg)
        M.initDeficit1_nonneg

/-- Aggregate vehicle flow `x_a` on arc `a` induced by a flow vector `x`. -/
def CoupledModel.arcFlow [Fintype Path] (M : CoupledModel Arc Hub OD Path T)
    (x : EuclideanSpace ℝ (FlowKey Path)) (a : Arc) : ℝ :=
  ∑ k : FlowKey Path, if a ∈ M.pathArcs k.path then x k else 0

/-- Unfolding identity for `CoupledModel.arcFlow`. -/
theorem CoupledModel.arcFlow_def [Fintype Path] (M : CoupledModel Arc Hub OD Path T)
    (x : EuclideanSpace ℝ (FlowKey Path)) (a : Arc) :
    M.arcFlow x a = ∑ k : FlowKey Path, if a ∈ M.pathArcs k.path then x k else 0 := by
  unfold CoupledModel.arcFlow; rfl

/-- Additivity of `arcFlow`. -/
theorem CoupledModel.arcFlow_add [Fintype Path] (M : CoupledModel Arc Hub OD Path T)
    (x y : EuclideanSpace ℝ (FlowKey Path)) (a : Arc) :
    M.arcFlow (x + y) a = M.arcFlow x a + M.arcFlow y a := by
  simp only [M.arcFlow_def, PiLp.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> ring

/-- Scalar homogeneity of `arcFlow`. -/
theorem CoupledModel.arcFlow_smul [Fintype Path] (M : CoupledModel Arc Hub OD Path T)
    (c : ℝ) (x : EuclideanSpace ℝ (FlowKey Path)) (a : Arc) :
    M.arcFlow (c • x) a = c * M.arcFlow x a := by
  simp only [M.arcFlow_def, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> ring

/-- Subtraction identity for `arcFlow`. -/
theorem CoupledModel.arcFlow_sub [Fintype Path] (M : CoupledModel Arc Hub OD Path T)
    (x y : EuclideanSpace ℝ (FlowKey Path)) (a : Arc) :
    M.arcFlow (x - y) a = M.arcFlow x a - M.arcFlow y a := by
  simp only [M.arcFlow_def, PiLp.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> ring

/-- Continuity of the arc-flow map `x ↦ M.arcFlow x a`. -/
theorem CoupledModel.continuous_arcFlow [Fintype Path] (M : CoupledModel Arc Hub OD Path T)
    (a : Arc) :
    Continuous (fun x : EuclideanSpace ℝ (FlowKey Path) ↦ M.arcFlow x a) := by
  simp_rw [M.arcFlow_def]
  refine continuous_finset_sum_real Finset.univ fun k _ ↦ ?_
  by_cases ha : a ∈ M.pathArcs k.path
  · simpa [ha] using PiLp.continuous_apply 2 (fun _ : FlowKey Path ↦ ℝ) k
  · simpa [ha] using
      (continuous_const : Continuous fun _ : EuclideanSpace ℝ (FlowKey Path) ↦ (0 : ℝ))

/-- Nonnegativity of arc flow for componentwise nonnegative flow vectors. -/
theorem CoupledModel.arcFlow_nonneg [Fintype Path] (M : CoupledModel Arc Hub OD Path T)
    {x : EuclideanSpace ℝ (FlowKey Path)} (hx : ∀ k, 0 ≤ x k) (a : Arc) :
    0 ≤ M.arcFlow x a := by
  rw [M.arcFlow_def]
  exact Finset.sum_nonneg fun k _ ↦ by split_ifs <;> [exact hx k; exact le_rfl]

/-- BPR monetary congestion cost `d_a(u) = τ (l_a / v_a) (1 + 2 (u / C_a)^4)` on arc `a`. -/
noncomputable def CoupledModel.bprDelay (M : CoupledModel Arc Hub OD Path T)
    (a : Arc) (u : ℝ) : ℝ :=
  Optimization.bprLatency (M.valTime * (M.arcLength a / M.arcSpeed a)) 2 (M.arcCap a) u

/-- Unfolding identity for `CoupledModel.bprDelay`. -/
theorem CoupledModel.bprDelay_def (M : CoupledModel Arc Hub OD Path T) (a : Arc) (u : ℝ) :
    M.bprDelay a u =
      Optimization.bprLatency (M.valTime * (M.arcLength a / M.arcSpeed a)) 2 (M.arcCap a) u := by
  unfold CoupledModel.bprDelay; rfl

/-- Continuity of the BPR arc congestion cost `M.bprDelay a`. -/
theorem CoupledModel.continuous_bprDelay (M : CoupledModel Arc Hub OD Path T) (a : Arc) :
    Continuous (M.bprDelay a) := by
  have heq : M.bprDelay a = fun u ↦
      M.valTime * (M.arcLength a / M.arcSpeed a) +
        Optimization.bprDelay (M.valTime * (M.arcLength a / M.arcSpeed a)) 2 (M.arcCap a) u := by
    funext u
    rw [M.bprDelay_def, Optimization.bprLatency_eq_add_bprDelay]
  rw [heq]
  exact continuous_const.add (Optimization.continuous_bprDelay _ _ _)

/-- Strict monotonicity of the BPR arc congestion cost on `[0, ∞)`. -/
theorem CoupledModel.strictMonoOn_bprDelay (M : CoupledModel Arc Hub OD Path T) (a : Arc) :
    StrictMonoOn (M.bprDelay a) (Set.Ici 0) := by
  have hτ : 0 < M.valTime * (M.arcLength a / M.arcSpeed a) :=
    mul_pos M.valTime_pos (div_pos (M.arcLength_pos a) (M.arcSpeed_pos a))
  have hstrict := Optimization.strictMonoOn_bprDelay hτ (by norm_num : (0 : ℝ) < 2) (M.arcCap_pos a)
  intro u hu v hv huv
  rw [M.bprDelay_def, M.bprDelay_def, Optimization.bprLatency_eq_add_bprDelay,
    Optimization.bprLatency_eq_add_bprDelay]
  linarith [hstrict hu hv huv]

/-- Monotonicity of the BPR arc congestion cost on `[0, ∞)`. -/
theorem CoupledModel.monotoneOn_bprDelay (M : CoupledModel Arc Hub OD Path T) (a : Arc) :
    MonotoneOn (M.bprDelay a) (Set.Ici 0) :=
  (M.strictMonoOn_bprDelay a).monotoneOn

/-- Aggregate EV charging need `L_i(x)` at hub `i`. -/
def CoupledModel.hubChargingNeed [Fintype Path] (M : CoupledModel Arc Hub OD Path T)
    (x : EuclideanSpace ℝ (FlowKey Path)) (i : Hub) : ℝ :=
  ∑ k : FlowKey Path,
    if k.chargesAtHub = true ∧ M.pathHub k.path = i then x k * M.keyEnergy k else 0

/-- Unfolding identity for `CoupledModel.hubChargingNeed`. -/
theorem CoupledModel.hubChargingNeed_def [Fintype Path] (M : CoupledModel Arc Hub OD Path T)
    (x : EuclideanSpace ℝ (FlowKey Path)) (i : Hub) :
    M.hubChargingNeed x i =
      ∑ k : FlowKey Path,
        if k.chargesAtHub = true ∧ M.pathHub k.path = i then x k * M.keyEnergy k else 0 := by
  unfold CoupledModel.hubChargingNeed; rfl

/-- Additivity of `hubChargingNeed`. -/
theorem CoupledModel.hubChargingNeed_add [Fintype Path] (M : CoupledModel Arc Hub OD Path T)
    (x y : EuclideanSpace ℝ (FlowKey Path)) (i : Hub) :
    M.hubChargingNeed (x + y) i = M.hubChargingNeed x i + M.hubChargingNeed y i := by
  simp only [M.hubChargingNeed_def, PiLp.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> ring

/-- Scalar homogeneity of `hubChargingNeed`. -/
theorem CoupledModel.hubChargingNeed_smul [Fintype Path] (M : CoupledModel Arc Hub OD Path T)
    (c : ℝ) (x : EuclideanSpace ℝ (FlowKey Path)) (i : Hub) :
    M.hubChargingNeed (c • x) i = c * M.hubChargingNeed x i := by
  simp only [M.hubChargingNeed_def, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> ring

/-- Subtraction identity for `hubChargingNeed`. -/
theorem CoupledModel.hubChargingNeed_sub [Fintype Path] (M : CoupledModel Arc Hub OD Path T)
    (x y : EuclideanSpace ℝ (FlowKey Path)) (i : Hub) :
    M.hubChargingNeed (x - y) i = M.hubChargingNeed x i - M.hubChargingNeed y i := by
  simp only [M.hubChargingNeed_def, PiLp.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> ring

/-- Continuity of the hub charging-need map `x ↦ M.hubChargingNeed x i`. -/
theorem CoupledModel.continuous_hubChargingNeed [Fintype Path]
    (M : CoupledModel Arc Hub OD Path T) (i : Hub) :
    Continuous (fun x : EuclideanSpace ℝ (FlowKey Path) ↦ M.hubChargingNeed x i) := by
  simp_rw [M.hubChargingNeed_def]
  refine continuous_finset_sum_real Finset.univ fun k _ ↦ ?_
  by_cases hk : k.chargesAtHub = true ∧ M.pathHub k.path = i
  · simp only [hk]
    exact (PiLp.continuous_apply 2 (fun _ : FlowKey Path ↦ ℝ) k).mul continuous_const
  · simpa [hk] using
      (continuous_const : Continuous fun _ : EuclideanSpace ℝ (FlowKey Path) ↦ (0 : ℝ))

/-- Nonnegativity of hub charging need for componentwise nonnegative flow vectors. -/
theorem CoupledModel.hubChargingNeed_nonneg [Fintype Path] (M : CoupledModel Arc Hub OD Path T)
    {x : EuclideanSpace ℝ (FlowKey Path)} (hx : ∀ k, 0 ≤ x k) (i : Hub) :
    0 ≤ M.hubChargingNeed x i := by
  rw [M.hubChargingNeed_def]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  split_ifs
  · exact mul_nonneg (hx k) (M.keyEnergy_nonneg k)
  · exact le_rfl

/-- Unit energy price `λ` paid by a driver choosing decision key `k` at multiplier `α` and flow
profile `x`. -/
noncomputable def CoupledModel.unitEnergyPrice [Fintype Path] [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) (α : ℝ)
    (x : EuclideanSpace ℝ (FlowKey Path)) : FlowKey Path → ℝ
  | .gv _ => M.gasPrice
  | .ev1Home _ => M.homePrice
  | .ev0Hub r =>
      if M.pathHub r ∈ M.csoHubs then
        lmpPrice (M.nonflexLoad (M.pathHub r)) α (M.hubChargingNeed x (M.pathHub r))
      else M.cityHubPrice
  | .ev1Hub r =>
      if M.pathHub r ∈ M.csoHubs then
        lmpPrice (M.nonflexLoad (M.pathHub r)) α (M.hubChargingNeed x (M.pathHub r))
      else M.cityHubPrice

@[simp]
theorem CoupledModel.unitEnergyPrice_gv [Fintype Path] [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) (α : ℝ)
    (x : EuclideanSpace ℝ (FlowKey Path)) (r : Path) :
    M.unitEnergyPrice α x (.gv r) = M.gasPrice := by rfl

@[simp]
theorem CoupledModel.unitEnergyPrice_ev1Home [Fintype Path] [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) (α : ℝ)
    (x : EuclideanSpace ℝ (FlowKey Path)) (r : Path) :
    M.unitEnergyPrice α x (.ev1Home r) = M.homePrice := by rfl

@[simp]
theorem CoupledModel.unitEnergyPrice_ev0Hub [Fintype Path] [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) (α : ℝ)
    (x : EuclideanSpace ℝ (FlowKey Path)) (r : Path) :
    M.unitEnergyPrice α x (.ev0Hub r) =
      if M.pathHub r ∈ M.csoHubs then
        lmpPrice (M.nonflexLoad (M.pathHub r)) α (M.hubChargingNeed x (M.pathHub r))
      else M.cityHubPrice := by rfl

@[simp]
theorem CoupledModel.unitEnergyPrice_ev1Hub [Fintype Path] [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) (α : ℝ)
    (x : EuclideanSpace ℝ (FlowKey Path)) (r : Path) :
    M.unitEnergyPrice α x (.ev1Hub r) =
      if M.pathHub r ∈ M.csoHubs then
        lmpPrice (M.nonflexLoad (M.pathHub r)) α (M.hubChargingNeed x (M.pathHub r))
      else M.cityHubPrice := by rfl

/-- Total commuting and energy cost `c_{s,r}(x)` for decision key `k`. -/
noncomputable def CoupledModel.pathCost [Fintype Path] [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) (α : ℝ)
    (x : EuclideanSpace ℝ (FlowKey Path)) (k : FlowKey Path) : ℝ :=
  (∑ a ∈ M.pathArcs k.path, M.bprDelay a (M.arcFlow x a)) +
    M.ptFare (M.pathHub k.path) + M.keyEnergy k * M.unitEnergyPrice α x k

/-- Unfolding identity for `CoupledModel.pathCost`. -/
theorem CoupledModel.pathCost_def [Fintype Path] [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) (α : ℝ)
    (x : EuclideanSpace ℝ (FlowKey Path)) (k : FlowKey Path) :
    M.pathCost α x k =
      (∑ a ∈ M.pathArcs k.path, M.bprDelay a (M.arcFlow x a)) +
        M.ptFare (M.pathHub k.path) + M.keyEnergy k * M.unitEnergyPrice α x k := by
  unfold CoupledModel.pathCost; rfl

/-- Vector of all path costs in `EuclideanSpace ℝ (FlowKey Path)`. -/
noncomputable def CoupledModel.costVec [Fintype Path] [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) (α : ℝ)
    (x : EuclideanSpace ℝ (FlowKey Path)) : EuclideanSpace ℝ (FlowKey Path) :=
  WithLp.toLp 2 (M.pathCost α x)

@[simp]
theorem CoupledModel.costVec_apply [Fintype Path] [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) (α : ℝ)
    (x : EuclideanSpace ℝ (FlowKey Path)) (k : FlowKey Path) :
    M.costVec α x k = M.pathCost α x k := by rfl

/-- Continuity of the unit energy price `x ↦ M.unitEnergyPrice α x k` on the nonnegative orthant. -/
theorem CoupledModel.continuousOn_unitEnergyPrice [Fintype Path] [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) (α : ℝ) (k : FlowKey Path) :
    ContinuousOn (fun x : EuclideanSpace ℝ (FlowKey Path) ↦ M.unitEnergyPrice α x k)
      {x | ∀ j, 0 ≤ x j} := by
  cases k with
  | gv r => exact continuousOn_const
  | ev1Home r => exact continuousOn_const
  | ev0Hub r =>
      simp only [M.unitEnergyPrice_ev0Hub]
      split_ifs
      · exact (lmpPrice_continuousOn (M.nonflexLoad_mono _) α).comp
          (M.continuous_hubChargingNeed _).continuousOn
          fun x hx ↦ M.hubChargingNeed_nonneg hx _
      · exact continuousOn_const
  | ev1Hub r =>
      simp only [M.unitEnergyPrice_ev1Hub]
      split_ifs
      · exact (lmpPrice_continuousOn (M.nonflexLoad_mono _) α).comp
          (M.continuous_hubChargingNeed _).continuousOn
          fun x hx ↦ M.hubChargingNeed_nonneg hx _
      · exact continuousOn_const

/-- Continuity of the cost vector map `x ↦ M.costVec α x` on the nonnegative orthant. -/
theorem CoupledModel.continuousOn_costVec [Fintype Path] [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) (α : ℝ) :
    ContinuousOn (M.costVec α) {x | ∀ k, 0 ≤ x k} := by
  have heq : M.costVec α = fun x ↦ WithLp.toLp 2 (M.pathCost α x) := by
    funext x
    ext k
    exact M.costVec_apply α x k
  rw [heq]
  refine (PiLp.continuous_toLp 2 (fun _ : FlowKey Path ↦ ℝ)).comp_continuousOn ?_
  rw [continuousOn_pi]
  intro k
  simp_rw [M.pathCost_def]
  have h1 : ContinuousOn
      (fun x : EuclideanSpace ℝ (FlowKey Path) ↦
        ∑ a ∈ M.pathArcs k.path, M.bprDelay a (M.arcFlow x a))
      {x | ∀ j, 0 ≤ x j} :=
    continuousOn_finset_sum_real _ fun a _ ↦
      ((M.continuous_bprDelay a).comp (M.continuous_arcFlow a)).continuousOn
  have h2 : ContinuousOn
      (fun x : EuclideanSpace ℝ (FlowKey Path) ↦ M.keyEnergy k * M.unitEnergyPrice α x k)
      {x | ∀ j, 0 ≤ x j} :=
    continuousOn_const.mul (M.continuousOn_unitEnergyPrice α k)
  exact (h1.add continuousOn_const).add h2

end RoutingAndCosts

section FeasibleFlowsAndWardrop

variable {Arc Hub OD Path : Type*} {T : ℕ}
variable [DecidableEq Arc] [DecidableEq Hub] [DecidableEq OD]

/-- Set `X` of feasible nonnegative multiclass flows matching all origin-destination demands. -/
def CoupledModel.feasibleFlows [Fintype Path] (M : CoupledModel Arc Hub OD Path T) :
    Set (EuclideanSpace ℝ (FlowKey Path)) :=
  {x | (∀ k, 0 ≤ x k) ∧
    ∀ (s : VehicleClass) (ω : OD),
      (∑ k : FlowKey Path,
        if k.vehicleClass = s ∧ M.pathOD k.path = ω then x k else 0) = M.demand s ω}

/-- Membership characterization for `CoupledModel.feasibleFlows`. -/
theorem CoupledModel.mem_feasibleFlows [Fintype Path] (M : CoupledModel Arc Hub OD Path T)
    (x : EuclideanSpace ℝ (FlowKey Path)) :
    x ∈ M.feasibleFlows ↔
      (∀ k, 0 ≤ x k) ∧
        ∀ (s : VehicleClass) (ω : OD),
          (∑ k : FlowKey Path,
            if k.vehicleClass = s ∧ M.pathOD k.path = ω then x k else 0) = M.demand s ω := by
  unfold CoupledModel.feasibleFlows; rfl

/-- The feasible flow polytope `M.feasibleFlows` is nonempty. -/
theorem CoupledModel.feasibleFlows_nonempty [Fintype Path] (M : CoupledModel Arc Hub OD Path T) :
    M.feasibleFlows.Nonempty := by
  classical
  choose chosenPath hchosen using M.odHasPath
  let canonKey : VehicleClass → OD → FlowKey Path := fun s ω ↦
    match s with
    | .gv => .gv (chosenPath ω)
    | .ev0 => .ev0Hub (chosenPath ω)
    | .ev1 => .ev1Hub (chosenPath ω)
  have hclass : ∀ s ω, (canonKey s ω).vehicleClass = s := by
    intro s ω; cases s <;> rfl
  have hod : ∀ s ω, M.pathOD (canonKey s ω).path = ω := by
    intro s ω; cases s <;> exact hchosen ω
  let x : EuclideanSpace ℝ (FlowKey Path) :=
    WithLp.toLp 2 fun k ↦
      if k = canonKey k.vehicleClass (M.pathOD k.path) then
        M.demand k.vehicleClass (M.pathOD k.path)
      else 0
  refine ⟨x, ?_, ?_⟩
  · intro k
    change (if k = canonKey k.vehicleClass (M.pathOD k.path) then
      M.demand k.vehicleClass (M.pathOD k.path) else 0) ≥ 0
    split_ifs
    · exact M.demand_nonneg _ _
    · exact le_rfl
  · intro s ω
    have hterm : ∀ k : FlowKey Path,
        (if k.vehicleClass = s ∧ M.pathOD k.path = ω then x k else 0) =
          if k = canonKey s ω then M.demand s ω else 0 := by
      intro k
      by_cases hk : k = canonKey s ω
      · subst hk
        simp [x, hclass s ω, hod s ω]
      · split_ifs with h1
        · rcases h1 with ⟨hs, hω⟩
          change (if k = canonKey k.vehicleClass (M.pathOD k.path) then
            M.demand k.vehicleClass (M.pathOD k.path) else 0) = 0
          rw [hs, hω]
          simp [hk]
        · rfl
    simp_rw [hterm]
    simp

/-- The feasible flow polytope `M.feasibleFlows` is convex. -/
theorem CoupledModel.feasibleFlows_convex [Fintype Path] (M : CoupledModel Arc Hub OD Path T) :
    Convex ℝ M.feasibleFlows := by
  intro x hx y hy a b ha hb hab
  rw [M.mem_feasibleFlows] at hx hy ⊢
  refine ⟨fun k ↦ ?_, fun s ω ↦ ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.1 k)) (mul_nonneg hb (hy.1 k))
  · have hsplit : ∀ k : FlowKey Path,
        (if k.vehicleClass = s ∧ M.pathOD k.path = ω then (a • x + b • y) k else 0) =
          a * (if k.vehicleClass = s ∧ M.pathOD k.path = ω then x k else 0) +
            b * (if k.vehicleClass = s ∧ M.pathOD k.path = ω then y k else 0) := by
      intro k
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hx.2 s ω, hy.2 s ω]
    calc a * M.demand s ω + b * M.demand s ω = (a + b) * M.demand s ω := by ring
      _ = M.demand s ω := by rw [hab, one_mul]

/-- The feasible flow polytope `M.feasibleFlows` is closed. -/
theorem CoupledModel.feasibleFlows_isClosed [Fintype Path] (M : CoupledModel Arc Hub OD Path T) :
    IsClosed M.feasibleFlows := by
  have h1 : IsClosed {x : EuclideanSpace ℝ (FlowKey Path) | ∀ k, 0 ≤ x k} := by
    have : {x : EuclideanSpace ℝ (FlowKey Path) | ∀ k, 0 ≤ x k} =
        ⋂ k : FlowKey Path, {x : EuclideanSpace ℝ (FlowKey Path) | 0 ≤ x k} := by
      ext x; simp
    rw [this]
    exact isClosed_iInter fun k ↦ isClosed_le continuous_const (PiLp.continuous_apply 2 _ k)
  have h2 : IsClosed {x : EuclideanSpace ℝ (FlowKey Path) |
      ∀ (s : VehicleClass) (ω : OD),
        (∑ k : FlowKey Path,
          if k.vehicleClass = s ∧ M.pathOD k.path = ω then x k else 0) = M.demand s ω} := by
    have : {x : EuclideanSpace ℝ (FlowKey Path) |
        ∀ (s : VehicleClass) (ω : OD),
          (∑ k : FlowKey Path,
            if k.vehicleClass = s ∧ M.pathOD k.path = ω then x k else 0) = M.demand s ω} =
        ⋂ s : VehicleClass, ⋂ ω : OD,
          {x : EuclideanSpace ℝ (FlowKey Path) |
            (∑ k : FlowKey Path,
              if k.vehicleClass = s ∧ M.pathOD k.path = ω then x k else 0) = M.demand s ω} := by
      ext x; simp
    rw [this]
    refine isClosed_iInter fun s ↦ isClosed_iInter fun ω ↦ isClosed_eq ?_ continuous_const
    refine continuous_finset_sum_real Finset.univ fun k _ ↦ ?_
    by_cases hk : k.vehicleClass = s ∧ M.pathOD k.path = ω
    · simpa [hk] using PiLp.continuous_apply 2 (fun _ : FlowKey Path ↦ ℝ) k
    · simpa [hk] using
        (continuous_const : Continuous fun _ : EuclideanSpace ℝ (FlowKey Path) ↦ (0 : ℝ))
  have hset : M.feasibleFlows =
      {x : EuclideanSpace ℝ (FlowKey Path) | ∀ k, 0 ≤ x k} ∩
      {x : EuclideanSpace ℝ (FlowKey Path) |
        ∀ (s : VehicleClass) (ω : OD),
          (∑ k : FlowKey Path,
            if k.vehicleClass = s ∧ M.pathOD k.path = ω then x k else 0) = M.demand s ω} := by
    ext x
    exact M.mem_feasibleFlows x
  rw [hset]
  exact h1.inter h2

/-- The feasible flow polytope `M.feasibleFlows` is compact. -/
theorem CoupledModel.feasibleFlows_isCompact [Fintype Path] (M : CoupledModel Arc Hub OD Path T) :
    IsCompact M.feasibleFlows := by
  refine Metric.isCompact_of_isClosed_isBounded M.feasibleFlows_isClosed ?_
  let R : ℝ := Real.sqrt (∑ k : FlowKey Path, (M.demand k.vehicleClass (M.pathOD k.path)) ^ 2)
  refine (Metric.isBounded_closedBall
    (x := (0 : EuclideanSpace ℝ (FlowKey Path))) (r := R)).subset fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  rw [M.mem_feasibleFlows] at hx
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ ↦ ?_)
  have hle : x k ≤ M.demand k.vehicleClass (M.pathOD k.path) := by
    have hsingle :
        (if k.vehicleClass = k.vehicleClass ∧ M.pathOD k.path = M.pathOD k.path then
            x k else 0) ≤
          ∑ j : FlowKey Path,
            if j.vehicleClass = k.vehicleClass ∧ M.pathOD j.path = M.pathOD k.path then
              x j else 0 :=
      Finset.single_le_sum
        (f := fun j : FlowKey Path ↦
          if j.vehicleClass = k.vehicleClass ∧ M.pathOD j.path = M.pathOD k.path then x j else 0)
        (fun j _ ↦ by split_ifs <;> [exact hx.1 j; exact le_rfl]) (Finset.mem_univ k)
    simpa [hx.2 k.vehicleClass (M.pathOD k.path)] using hsingle
  rw [Real.norm_eq_abs, abs_of_nonneg (hx.1 k)]
  exact pow_le_pow_left₀ (hx.1 k) hle 2

/-- Continuity of the cost vector map `x ↦ M.costVec α x` on `M.feasibleFlows`. -/
theorem CoupledModel.continuousOn_costVec_feasibleFlows [Fintype Path] [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) (α : ℝ) :
    ContinuousOn (M.costVec α) M.feasibleFlows :=
  (M.continuousOn_costVec α).mono fun _ hx ↦ hx.1

/-- Wardrop Equilibrium: a feasible flow `x` where every positively used decision key attains
the minimum total cost among all keys of the same vehicle class and origin-destination pair. -/
def IsWardropEquilibrium [Fintype Path] [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) (α : ℝ)
    (x : EuclideanSpace ℝ (FlowKey Path)) : Prop :=
  x ∈ M.feasibleFlows ∧
    ∀ k k' : FlowKey Path,
      k.vehicleClass = k'.vehicleClass →
      M.pathOD k.path = M.pathOD k'.path →
      0 < x k →
      M.pathCost α x k ≤ M.pathCost α x k'

/-- Unfolding equivalence for `IsWardropEquilibrium`. -/
theorem isWardropEquilibrium_iff [Fintype Path] [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) (α : ℝ)
    (x : EuclideanSpace ℝ (FlowKey Path)) :
    IsWardropEquilibrium M α x ↔
      x ∈ M.feasibleFlows ∧
        ∀ k k' : FlowKey Path,
          k.vehicleClass = k'.vehicleClass →
          M.pathOD k.path = M.pathOD k'.path →
          0 < x k →
          M.pathCost α x k ≤ M.pathCost α x k' := by
  unfold IsWardropEquilibrium; rfl

end FeasibleFlowsAndWardrop

section OperatorsAndGrid

variable {Arc Hub OD Path : Type*} {T : ℕ}
variable [DecidableEq Arc] [DecidableEq Hub] [DecidableEq OD]

/-- Total electricity supply cost `C(u, P) = q P min(u, P) + q̄ P max(0, u - P)` for combined
hub load `u` and contracted power threshold `P`. -/
def CoupledModel.totalSupplyCost (M : CoupledModel Arc Hub OD Path T) (u P : ℝ) : ℝ :=
  M.contractRate * P * min u P + M.excessRate * P * max 0 (u - P)

/-- Unfolding identity for `CoupledModel.totalSupplyCost`. -/
theorem CoupledModel.totalSupplyCost_def (M : CoupledModel Arc Hub OD Path T) (u P : ℝ) :
    M.totalSupplyCost u P = M.contractRate * P * min u P + M.excessRate * P * max 0 (u - P) := by
  unfold CoupledModel.totalSupplyCost; rfl

/-- Joint continuity of the total electricity supply cost `(u, P) ↦ M.totalSupplyCost u P`. -/
theorem CoupledModel.continuous_totalSupplyCost (M : CoupledModel Arc Hub OD Path T) :
    Continuous (fun p : ℝ × ℝ ↦ M.totalSupplyCost p.1 p.2) := by
  simp_rw [M.totalSupplyCost_def]
  have h1 : Continuous (fun p : ℝ × ℝ ↦ M.contractRate * p.2 * min p.1 p.2) :=
    (continuous_const.mul continuous_snd).mul (continuous_fst.min continuous_snd)
  have h2 : Continuous (fun p : ℝ × ℝ ↦ M.excessRate * p.2 * max 0 (p.1 - p.2)) :=
    (continuous_const.mul continuous_snd).mul
      (continuous_const.max (continuous_fst.sub continuous_snd))
  exact h1.add h2

/-- Pro-rata electricity supply cost `C_{i,t}(L, P)` attributable to EV charging at CSO hub `i`
and time slot `t`. When the nonflexible load `ℓ_{i,t}^0` vanishes, EV charging accounts for the
entire hub load and pays `C(ℓ_{i,t}^*(L), P)` directly. -/
noncomputable def CoupledModel.chargingSupplyCost [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) (i : Hub) (t : Fin T) (L P : ℝ) : ℝ :=
  let ℓ := wfProfile (M.nonflexLoad i) L t
  let ℓ0 := M.nonflexLoad i t
  if ℓ0 = 0 then M.totalSupplyCost ℓ P
  else (ℓ / (ℓ + ℓ0)) * M.totalSupplyCost (ℓ + ℓ0) P

/-- Unfolding identity for `CoupledModel.chargingSupplyCost`. -/
theorem CoupledModel.chargingSupplyCost_def [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) (i : Hub) (t : Fin T) (L P : ℝ) :
    M.chargingSupplyCost i t L P =
      if M.nonflexLoad i t = 0 then
        M.totalSupplyCost (wfProfile (M.nonflexLoad i) L t) P
      else
        (wfProfile (M.nonflexLoad i) L t /
            (wfProfile (M.nonflexLoad i) L t + M.nonflexLoad i t)) *
          M.totalSupplyCost (wfProfile (M.nonflexLoad i) L t + M.nonflexLoad i t) P := by
  unfold CoupledModel.chargingSupplyCost; rfl

/-- When the nonflexible load vanishes at hub `i` and time slot `t`, the charging supply cost
equals the full supply cost evaluated at the water-filling charging profile. -/
theorem CoupledModel.chargingSupplyCost_of_nonflex_zero [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) {i : Hub} {t : Fin T}
    (h0 : M.nonflexLoad i t = 0) (L P : ℝ) :
    M.chargingSupplyCost i t L P =
      M.totalSupplyCost (wfProfile (M.nonflexLoad i) L t) P := by
  rw [M.chargingSupplyCost_def, ite_eq_left_iff.mpr fun h ↦ absurd h0 h]

/-- Whenever the total hub load `ℓ* + ℓ0` is strictly positive, `chargingSupplyCost` matches the
raw pro-rata quotient `(ℓ* / (ℓ* + ℓ0)) * C(ℓ* + ℓ0, P)`. -/
theorem CoupledModel.chargingSupplyCost_eq_pro_rata [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) (i : Hub) (t : Fin T) (L : ℝ)
    (hpos : 0 < wfProfile (M.nonflexLoad i) L t + M.nonflexLoad i t) (P : ℝ) :
    M.chargingSupplyCost i t L P =
      (wfProfile (M.nonflexLoad i) L t /
          (wfProfile (M.nonflexLoad i) L t + M.nonflexLoad i t)) *
        M.totalSupplyCost (wfProfile (M.nonflexLoad i) L t + M.nonflexLoad i t) P := by
  rw [M.chargingSupplyCost_def]
  split_ifs with h0
  · simp only [h0, add_zero] at hpos ⊢
    rw [div_self hpos.ne', one_mul]
  · rfl

/-- Joint continuity of the charging supply cost `(L, P) ↦ M.chargingSupplyCost i t L P` on
`[0, ∞) × ℝ`. -/
theorem CoupledModel.continuousOn_chargingSupplyCost [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) (i : Hub) (t : Fin T) :
    ContinuousOn (fun p : ℝ × ℝ ↦ M.chargingSupplyCost i t p.1 p.2)
      (Set.Ici (0 : ℝ) ×ˢ Set.univ) := by
  have hℓ : ContinuousOn (fun p : ℝ × ℝ ↦ wfProfile (M.nonflexLoad i) p.1 t)
      (Set.Ici (0 : ℝ) ×ˢ Set.univ) :=
    (wfProfile_continuousOn (M.nonflexLoad_mono i) t).comp continuousOn_fst fun p hp ↦ hp.1
  by_cases h0 : M.nonflexLoad i t = 0
  · have hcont : ContinuousOn
        (fun p : ℝ × ℝ ↦ M.totalSupplyCost (wfProfile (M.nonflexLoad i) p.1 t) p.2)
        (Set.Ici (0 : ℝ) ×ˢ Set.univ) :=
      M.continuous_totalSupplyCost.comp_continuousOn (hℓ.prodMk continuousOn_snd)
    exact hcont.congr fun p _ ↦ M.chargingSupplyCost_of_nonflex_zero h0 p.1 p.2
  · have hpos : 0 < M.nonflexLoad i t :=
      lt_of_le_of_ne (M.nonflexLoad_nonneg i t) (Ne.symm h0)
    have htot : ContinuousOn
        (fun p : ℝ × ℝ ↦ wfProfile (M.nonflexLoad i) p.1 t + M.nonflexLoad i t)
        (Set.Ici (0 : ℝ) ×ˢ Set.univ) :=
      hℓ.add continuousOn_const
    have hne : ∀ p ∈ Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set ℝ),
        wfProfile (M.nonflexLoad i) p.1 t + M.nonflexLoad i t ≠ 0 := by
      intro p hp
      have hnonneg : 0 ≤ wfProfile (M.nonflexLoad i) p.1 t :=
        wfProfile_nonneg (M.nonflexLoad_mono i) hp.1 t
      linarith
    have hcost : ContinuousOn
        (fun p : ℝ × ℝ ↦
          M.totalSupplyCost (wfProfile (M.nonflexLoad i) p.1 t + M.nonflexLoad i t) p.2)
        (Set.Ici (0 : ℝ) ×ˢ Set.univ) :=
      M.continuous_totalSupplyCost.comp_continuousOn (htot.prodMk continuousOn_snd)
    have hprod : ContinuousOn
        (fun p : ℝ × ℝ ↦
          (wfProfile (M.nonflexLoad i) p.1 t /
              (wfProfile (M.nonflexLoad i) p.1 t + M.nonflexLoad i t)) *
            M.totalSupplyCost (wfProfile (M.nonflexLoad i) p.1 t + M.nonflexLoad i t) p.2)
        (Set.Ici (0 : ℝ) ×ˢ Set.univ) :=
      (hℓ.div htot hne).mul hcost
    exact hprod.congr fun p _ ↦ by
      rw [M.chargingSupplyCost_def, ite_eq_right_iff.mpr fun h ↦ absurd h h0]

/-- Charging revenue `R_i(α, L) = L * λ_i(α, L)` collected by the CSO at hub `i`. -/
noncomputable def CoupledModel.csoHubRevenue [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) (i : Hub) (α L : ℝ) : ℝ :=
  L * lmpPrice (M.nonflexLoad i) α L

/-- Unfolding identity for `CoupledModel.csoHubRevenue`. -/
theorem CoupledModel.csoHubRevenue_def [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) (i : Hub) (α L : ℝ) :
    M.csoHubRevenue i α L = L * lmpPrice (M.nonflexLoad i) α L := by
  unfold CoupledModel.csoHubRevenue; rfl

/-- Joint continuity of CSO hub revenue `(α, L) ↦ M.csoHubRevenue i α L` on `ℝ × [0, ∞)`. -/
theorem CoupledModel.continuousOn_csoHubRevenue [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) (i : Hub) :
    ContinuousOn (fun p : ℝ × ℝ ↦ M.csoHubRevenue i p.1 p.2)
      (Set.univ ×ˢ Set.Ici (0 : ℝ)) := by
  have hw : ContinuousOn (fun p : ℝ × ℝ ↦ wfLevel (M.nonflexLoad i) p.2)
      (Set.univ ×ˢ Set.Ici (0 : ℝ)) :=
    (wfLevel_continuousOn (M.nonflexLoad_mono i)).comp continuousOn_snd fun p hp ↦ hp.2
  have hcont : ContinuousOn
      (fun p : ℝ × ℝ ↦ p.2 * (2 * p.1 * wfLevel (M.nonflexLoad i) p.2))
      (Set.univ ×ˢ Set.Ici (0 : ℝ)) :=
    continuousOn_snd.mul ((continuousOn_const.mul continuousOn_fst).mul hw)
  exact hcont.congr fun p _ ↦ by rw [M.csoHubRevenue_def, lmpPrice_def]

/-- CSO net payoff `Φ(α, P, L) = ∑_{i ∈ H_cso} (R_i(α, L_i) - ∑_t C_{i,t}(L_i, P))`. -/
noncomputable def CoupledModel.csoObj [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) (α P : ℝ) (L : Hub → ℝ) : ℝ :=
  ∑ i ∈ M.csoHubs, (M.csoHubRevenue i α (L i) - ∑ t : Fin T, M.chargingSupplyCost i t (L i) P)

/-- Unfolding identity for `CoupledModel.csoObj`. -/
theorem CoupledModel.csoObj_def [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) (α P : ℝ) (L : Hub → ℝ) :
    M.csoObj α P L =
      ∑ i ∈ M.csoHubs,
        (M.csoHubRevenue i α (L i) - ∑ t : Fin T, M.chargingSupplyCost i t (L i) P) := by
  unfold CoupledModel.csoObj; rfl

/-- Joint continuity of the CSO objective in `((α, P), L)` whenever `L i ≥ 0` at every CSO hub. -/
theorem CoupledModel.continuousOn_csoObj [NeZero T] (M : CoupledModel Arc Hub OD Path T) :
    ContinuousOn (fun q : (ℝ × ℝ) × (Hub → ℝ) ↦ M.csoObj q.1.1 q.1.2 q.2)
      (Set.univ ×ˢ {L : Hub → ℝ | ∀ i ∈ M.csoHubs, 0 ≤ L i}) := by
  simp_rw [M.csoObj_def]
  refine continuousOn_finset_sum_real M.csoHubs fun i hi ↦ ContinuousOn.sub ?_ ?_
  · have hmap : ContinuousOn (fun q : (ℝ × ℝ) × (Hub → ℝ) ↦ (q.1.1, q.2 i))
        (Set.univ ×ˢ {L : Hub → ℝ | ∀ j ∈ M.csoHubs, 0 ≤ L j}) :=
      (continuous_fst.comp continuous_fst).continuousOn.prodMk
        ((continuous_apply i).comp continuous_snd).continuousOn
    exact (M.continuousOn_csoHubRevenue i).comp hmap fun q hq ↦ ⟨trivial, hq.2 i hi⟩
  · refine continuousOn_finset_sum_real Finset.univ fun t _ ↦ ?_
    have hmap : ContinuousOn (fun q : (ℝ × ℝ) × (Hub → ℝ) ↦ (q.2 i, q.1.2))
        (Set.univ ×ˢ {L : Hub → ℝ | ∀ j ∈ M.csoHubs, 0 ≤ L j}) :=
      ((continuous_apply i).comp continuous_snd).continuousOn.prodMk
        (continuous_snd.comp continuous_fst).continuousOn
    exact (M.continuousOn_chargingSupplyCost i t).comp hmap fun q hq ↦ ⟨hq.2 i hi, trivial⟩

/-- Plug-and-charge profile assigning the full charging need `L` to the first time slot `0` and
zero to all subsequent time slots. -/
def CoupledModel.plugAndChargeProfile [NeZero T]
    (_M : CoupledModel Arc Hub OD Path T) (L : ℝ) (t : Fin T) : ℝ :=
  if t = 0 then L else 0

/-- Unfolding identity for `CoupledModel.plugAndChargeProfile`. -/
theorem CoupledModel.plugAndChargeProfile_def [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) (L : ℝ) (t : Fin T) :
    M.plugAndChargeProfile L t = if t = 0 then L else 0 := by
  unfold CoupledModel.plugAndChargeProfile; rfl

/-- Charging profile at hub `i`: smart water-filling at CSO hubs and plug-and-charge at city
hubs. -/
noncomputable def CoupledModel.hubChargingProfile [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) (i : Hub) (L : ℝ) (t : Fin T) : ℝ :=
  if i ∈ M.csoHubs then wfProfile (M.nonflexLoad i) L t else M.plugAndChargeProfile L t

/-- Unfolding identity for `CoupledModel.hubChargingProfile`. -/
theorem CoupledModel.hubChargingProfile_def [NeZero T]
    (M : CoupledModel Arc Hub OD Path T) (i : Hub) (L : ℝ) (t : Fin T) :
    M.hubChargingProfile i L t =
      if i ∈ M.csoHubs then wfProfile (M.nonflexLoad i) L t else M.plugAndChargeProfile L t := by
  unfold CoupledModel.hubChargingProfile; rfl

/-- Net complex power injection at bus `k` in the Bus Injection Model:
`U_k * ∑_{m ∈ X_k} conj(Y_{k,m}) * conj(U_m)`. -/
def busInjectionPower {Bus : Type*} (neighbors : Bus → Finset Bus)
    (Y : Bus → Bus → ℂ) (U : Bus → ℂ) (k : Bus) : ℂ :=
  U k * ∑ m ∈ neighbors k, starRingEnd ℂ (Y k m) * starRingEnd ℂ (U m)

/-- Unfolding identity for `busInjectionPower`. -/
theorem busInjectionPower_def {Bus : Type*} (neighbors : Bus → Finset Bus)
    (Y : Bus → Bus → ℂ) (U : Bus → ℂ) (k : Bus) :
    busInjectionPower neighbors Y U k =
      U k * ∑ m ∈ neighbors k, starRingEnd ℂ (Y k m) * starRingEnd ℂ (U m) := by
  unfold busInjectionPower; rfl

/-- Bus Injection Model power-balance equations equating prescribed nodal complex power `S₀` to
the network power injection induced by bus voltages `U`. -/
def SatisfiesBusInjectionModel {Bus : Type*} (neighbors : Bus → Finset Bus)
    (Y : Bus → Bus → ℂ) (S₀ U : Bus → ℂ) : Prop :=
  ∀ k : Bus, S₀ k = busInjectionPower neighbors Y U k

/-- Unfolding equivalence for `SatisfiesBusInjectionModel`. -/
theorem satisfiesBusInjectionModel_iff {Bus : Type*} (neighbors : Bus → Finset Bus)
    (Y : Bus → Bus → ℂ) (S₀ U : Bus → ℂ) :
    SatisfiesBusInjectionModel neighbors Y S₀ U ↔
      ∀ k : Bus, S₀ k = busInjectionPower neighbors Y U k := by
  unfold SatisfiesBusInjectionModel; rfl

/-- Marginal distribution-grid cost proxy `G_t = S_t^2 - (S_t^0)^2` associated with EV charging
at time slot `t`. -/
def marginalGridCost (S S₀ : Fin T → ℝ) (t : Fin T) : ℝ :=
  (S t) ^ 2 - (S₀ t) ^ 2

/-- Unfolding identity for `marginalGridCost`. -/
theorem marginalGridCost_def (S S₀ : Fin T → ℝ) (t : Fin T) :
    marginalGridCost S S₀ t = (S t) ^ 2 - (S₀ t) ^ 2 := by
  unfold marginalGridCost; rfl

/-- ENO net payoff `Ψ(P, L) = ∑_t (∑_{i ∈ H_cso} C_{i,t}(L_i, P) - β G_t(ℓ_t^*))`. -/
noncomputable def CoupledModel.enoObj [NeZero T]
    (M : CoupledModel Arc Hub OD Path T)
    (gridCost : Fin T → (Hub → ℝ) → ℝ) (P : ℝ) (L : Hub → ℝ) : ℝ :=
  ∑ t : Fin T,
    ((∑ i ∈ M.csoHubs, M.chargingSupplyCost i t (L i) P) -
      M.gridCostWeight * gridCost t (fun i ↦ M.hubChargingProfile i (L i) t))

/-- Unfolding identity for `CoupledModel.enoObj`. -/
theorem CoupledModel.enoObj_def [NeZero T]
    (M : CoupledModel Arc Hub OD Path T)
    (gridCost : Fin T → (Hub → ℝ) → ℝ) (P : ℝ) (L : Hub → ℝ) :
    M.enoObj gridCost P L =
      ∑ t : Fin T,
        ((∑ i ∈ M.csoHubs, M.chargingSupplyCost i t (L i) P) -
          M.gridCostWeight * gridCost t (fun i ↦ M.hubChargingProfile i (L i) t)) := by
  unfold CoupledModel.enoObj; rfl

/-- Feasible strategy interval `Y = [0, ᾱ]` of the CSO. -/
def CoupledModel.csoStrategySet (M : CoupledModel Arc Hub OD Path T) : Set ℝ :=
  Set.Icc 0 M.alphaMax

/-- Unfolding identity for `CoupledModel.csoStrategySet`. -/
theorem CoupledModel.csoStrategySet_def (M : CoupledModel Arc Hub OD Path T) :
    M.csoStrategySet = Set.Icc 0 M.alphaMax := by
  unfold CoupledModel.csoStrategySet; rfl

/-- The CSO strategy set `M.csoStrategySet` is nonempty. -/
theorem CoupledModel.csoStrategySet_nonempty (M : CoupledModel Arc Hub OD Path T) :
    M.csoStrategySet.Nonempty := by
  rw [M.csoStrategySet_def]
  exact Set.nonempty_Icc.mpr M.alphaMax_pos.le

/-- The CSO strategy set `M.csoStrategySet` is compact. -/
theorem CoupledModel.csoStrategySet_isCompact (M : CoupledModel Arc Hub OD Path T) :
    IsCompact M.csoStrategySet := by
  rw [M.csoStrategySet_def]
  exact isCompact_Icc

/-- Feasible strategy interval `X = [0, P̄]` of the ENO. -/
def CoupledModel.enoStrategySet (M : CoupledModel Arc Hub OD Path T) : Set ℝ :=
  Set.Icc 0 M.powerMax

/-- Unfolding identity for `CoupledModel.enoStrategySet`. -/
theorem CoupledModel.enoStrategySet_def (M : CoupledModel Arc Hub OD Path T) :
    M.enoStrategySet = Set.Icc 0 M.powerMax := by
  unfold CoupledModel.enoStrategySet; rfl

/-- The ENO strategy set `M.enoStrategySet` is nonempty. -/
theorem CoupledModel.enoStrategySet_nonempty (M : CoupledModel Arc Hub OD Path T) :
    M.enoStrategySet.Nonempty := by
  rw [M.enoStrategySet_def]
  exact Set.nonempty_Icc.mpr M.powerMax_pos.le

/-- The ENO strategy set `M.enoStrategySet` is compact. -/
theorem CoupledModel.enoStrategySet_isCompact (M : CoupledModel Arc Hub OD Path T) :
    IsCompact M.enoStrategySet := by
  rw [M.enoStrategySet_def]
  exact isCompact_Icc

end OperatorsAndGrid

end Papers.arxiv_2012_06392

end
