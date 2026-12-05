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

public import Papers.arxiv_2012_06392.TrilevelConvergence
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Vacuity Witness and Sharpness Counterexamples

This module constructs concrete instances of `CoupledModel` satisfying all standing assumptions of
the coupled routing-charging-grid model and establishes:
1. A non-vacuity witness with two arcs, two hubs, two time slots, strictly positive demands across
   all three vehicle classes, non-constant nonflexible loads, Wardrop equilibrium existence and
   uniqueness, finite-step convergence of the iterative bounding algorithm, and a nontrivial
   two-bus solution to the Bus Injection Model equations.
2. A counterexample showing that a global minimizer of the printed Beckmann potential (omitting
   public transport fares for CSO-charging EVs) need not be a Wardrop equilibrium or a minimizer
   of the repaired Beckmann potential.
3. A counterexample showing that Wardrop equilibrium CSO hub charging needs are not unique at
   `α = 0`, and that a Wardrop equilibrium selector can consequently be discontinuous at `α = 0`.
4. A counterexample showing that stopping the iterative bounding algorithm at initialization
   `K = 0` need not produce an `ε`-optimal bilevel solution.
5. A counterexample showing that the `ε / 3` cut tolerance in the iterative bounding algorithm
   prevents every iterate `K ≥ 1` from being an `ε`-optimal bilevel solution, even though the
   algorithm dominates all `(ε / 3)`-feasible and exact bilevel-feasible points.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2012_06392

section Helpers

private theorem wfSlotCount_one (ℓ0 : Fin 1 → ℝ) (L : ℝ) : wfSlotCount ℓ0 L = 1 :=
  le_antisymm (wfSlotCount_le ℓ0 L) (wfSlotCount_pos ℓ0 L)

private theorem wfLevel_one (ℓ0 : Fin 1 → ℝ) (L : ℝ) : wfLevel ℓ0 L = L + ℓ0 0 := by
  rw [wfLevel_def, wfSlotCount_one]
  simp

private theorem wfProfile_one (ℓ0 : Fin 1 → ℝ) (L : ℝ) : wfProfile ℓ0 L 0 = L := by
  rw [wfProfile_def, wfSlotCount_one, wfLevel_one]
  simp

private theorem wfValue_one (ℓ0 : Fin 1 → ℝ) (L : ℝ) : wfValue ℓ0 L = (L + ℓ0 0) ^ 2 := by
  rw [wfValue_def, wfSlotCount_one]
  simp

private theorem lmpPrice_one (ℓ0 : Fin 1 → ℝ) (α L : ℝ) :
    lmpPrice ℓ0 α L = 2 * α * (L + ℓ0 0) := by
  rw [lmpPrice_def, wfLevel_one]

private def flowKeyFin2Equiv : FlowKey (Fin 2) ≃ Fin 4 × Fin 2 where
  toFun
    | .gv r => (0, r)
    | .ev0Hub r => (1, r)
    | .ev1Hub r => (2, r)
    | .ev1Home r => (3, r)
  invFun
    | (0, r) => .gv r
    | (1, r) => .ev0Hub r
    | (2, r) => .ev1Hub r
    | (3, r) => .ev1Home r
  left_inv k := by cases k <;> rfl
  right_inv p := by rcases p with ⟨i, r⟩; fin_cases i <;> rfl

private theorem sum_flowKey_fin2 (f : FlowKey (Fin 2) → ℝ) :
    (∑ k : FlowKey (Fin 2), f k) =
      f (.gv 0) + f (.gv 1) + f (.ev0Hub 0) + f (.ev0Hub 1) +
        f (.ev1Hub 0) + f (.ev1Hub 1) + f (.ev1Home 0) + f (.ev1Home 1) := by
  rw [← Equiv.sum_comp flowKeyFin2Equiv.symm f, Fintype.sum_prod_type]
  simp [Fin.sum_univ_four, Fin.sum_univ_two, flowKeyFin2Equiv]
  ring

private def ev0Flow (u : ℝ) : EuclideanSpace ℝ (FlowKey (Fin 2)) :=
  WithLp.toLp 2 fun
    | .ev0Hub 0 => u
    | .ev0Hub 1 => 1 - u
    | _ => 0

private theorem ev0Flow_gv (u : ℝ) (r : Fin 2) : ev0Flow u (.gv r) = 0 := by rfl

private theorem ev0Flow_ev0Hub_zero (u : ℝ) : ev0Flow u (.ev0Hub 0) = u := by rfl

private theorem ev0Flow_ev0Hub_one (u : ℝ) : ev0Flow u (.ev0Hub 1) = 1 - u := by rfl

private theorem ev0Flow_ev1Hub (u : ℝ) (r : Fin 2) : ev0Flow u (.ev1Hub r) = 0 := by rfl

private theorem ev0Flow_ev1Home (u : ℝ) (r : Fin 2) : ev0Flow u (.ev1Home r) = 0 := by rfl

private theorem ev0Flow_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (k : FlowKey (Fin 2)) :
    0 ≤ ev0Flow u k := by
  cases k with
  | gv r => exact le_rfl
  | ev0Hub r => fin_cases r <;> simp [ev0Flow_ev0Hub_zero, ev0Flow_ev0Hub_one] <;> linarith
  | ev1Hub r => exact le_rfl
  | ev1Home r => exact le_rfl

private theorem feasible_ev0Only_coords {Hub : Type*} [DecidableEq Hub]
    {M : CoupledModel Unit Hub Unit (Fin 2) 1}
    (hOD : ∀ r, M.pathOD r = ())
    (hgv : M.demand .gv () = 0) (hev0 : M.demand .ev0 () = 1) (hev1 : M.demand .ev1 () = 0)
    {y : EuclideanSpace ℝ (FlowKey (Fin 2))} (hy : y ∈ M.feasibleFlows) :
    y (.gv 0) = 0 ∧ y (.gv 1) = 0 ∧ y (.ev1Hub 0) = 0 ∧ y (.ev1Hub 1) = 0 ∧
      y (.ev1Home 0) = 0 ∧ y (.ev1Home 1) = 0 ∧
      0 ≤ y (.ev0Hub 0) ∧ 0 ≤ y (.ev0Hub 1) ∧ y (.ev0Hub 0) + y (.ev0Hub 1) = 1 := by
  have hy' := (M.mem_feasibleFlows y).mp hy
  have hnn := hy'.1
  have hgv_sum := hy'.2 .gv ()
  have hev0_sum := hy'.2 .ev0 ()
  have hev1_sum := hy'.2 .ev1 ()
  rw [sum_flowKey_fin2] at hgv_sum hev0_sum hev1_sum
  simp only [FlowKey.vehicleClass_gv, FlowKey.vehicleClass_ev0Hub, FlowKey.vehicleClass_ev1Hub,
    FlowKey.vehicleClass_ev1Home, FlowKey.path_gv, FlowKey.path_ev0Hub, FlowKey.path_ev1Hub,
    FlowKey.path_ev1Home, hOD, and_true, ↓reduceIte, reduceCtorEq, add_zero, zero_add,
    hgv, hev0, hev1] at hgv_sum hev0_sum hev1_sum
  refine ⟨by linarith [hnn (.gv 0), hnn (.gv 1)], by linarith [hnn (.gv 0), hnn (.gv 1)],
    by linarith [hnn (.ev1Hub 0), hnn (.ev1Hub 1), hnn (.ev1Home 0), hnn (.ev1Home 1)],
    by linarith [hnn (.ev1Hub 0), hnn (.ev1Hub 1), hnn (.ev1Home 0), hnn (.ev1Home 1)],
    by linarith [hnn (.ev1Hub 0), hnn (.ev1Hub 1), hnn (.ev1Home 0), hnn (.ev1Home 1)],
    by linarith [hnn (.ev1Hub 0), hnn (.ev1Hub 1), hnn (.ev1Home 0), hnn (.ev1Home 1)],
    hnn (.ev0Hub 0), hnn (.ev0Hub 1), hev0_sum⟩

private theorem ev0Flow_mem_feasibleFlows {Hub : Type*} [DecidableEq Hub]
    {M : CoupledModel Unit Hub Unit (Fin 2) 1}
    (hOD : ∀ r, M.pathOD r = ())
    (hgv : M.demand .gv () = 0) (hev0 : M.demand .ev0 () = 1) (hev1 : M.demand .ev1 () = 0)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ev0Flow u ∈ M.feasibleFlows := by
  rw [M.mem_feasibleFlows]
  refine ⟨ev0Flow_nonneg hu0 hu1, fun s ω ↦ ?_⟩
  cases ω
  rw [sum_flowKey_fin2]
  cases s <;>
    simp [hOD, hgv, hev0, hev1, ev0Flow_gv, ev0Flow_ev0Hub_zero, ev0Flow_ev0Hub_one,
      ev0Flow_ev1Hub, ev0Flow_ev1Home]

private theorem ev0Only_isWardropEquilibrium_of_cost_eq {Hub : Type*} [DecidableEq Hub]
    {M : CoupledModel Unit Hub Unit (Fin 2) 1}
    (hOD : ∀ r, M.pathOD r = ())
    (hgv : M.demand .gv () = 0) (hev0 : M.demand .ev0 () = 1) (hev1 : M.demand .ev1 () = 0)
    {α u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hcost : M.pathCost α (ev0Flow u) (.ev0Hub 0) = M.pathCost α (ev0Flow u) (.ev0Hub 1)) :
    IsWardropEquilibrium M α (ev0Flow u) := by
  rw [isWardropEquilibrium_iff]
  refine ⟨ev0Flow_mem_feasibleFlows hOD hgv hev0 hev1 hu0 hu1, fun k k' hcls _ hpos ↦ ?_⟩
  cases k with
  | gv r => simp [ev0Flow_gv] at hpos
  | ev1Hub r => simp [ev0Flow_ev1Hub] at hpos
  | ev1Home r => simp [ev0Flow_ev1Home] at hpos
  | ev0Hub r =>
      cases k' with
      | gv _ => simp at hcls
      | ev1Hub _ => simp at hcls
      | ev1Home _ => simp at hcls
      | ev0Hub r' =>
          fin_cases r <;> fin_cases r' <;> simp [hcost]

end Helpers

/-! ### 1. Non-Vacuity Witness -/

section NonVacuity

/-- Concrete coupled routing-charging-grid model with two arcs, two hubs (`csoHubs = {0}` and
city hub `1`), one origin-destination pair, two paths, two time slots with strictly increasing
nonflexible loads, and strictly positive demands across all three vehicle classes. -/
noncomputable def nonvacuityModel : CoupledModel (Fin 2) (Fin 2) Unit (Fin 2) 2 where
  pathOD _ := ()
  pathHub r := r
  pathArcs r := {r}
  arcLength _ := 1
  arcLength_pos _ := by norm_num
  arcSpeed _ := 1
  arcSpeed_pos _ := by norm_num
  arcCap _ := 1
  arcCap_pos _ := by norm_num
  valTime := 1
  valTime_pos := by norm_num
  ptFare i := if i = 0 then 1 else 0
  odHasPath _ := ⟨0, rfl⟩
  demand _ _ := 1
  demand_nonneg _ _ := by norm_num
  evEnergyPerDist := 1
  evEnergyPerDist_nonneg := by norm_num
  gvEnergyPerDist := 1
  gvEnergyPerDist_nonneg := by norm_num
  initDeficit0 := 5
  initDeficit0_nonneg := by norm_num
  initDeficit1 := 0
  initDeficit1_nonneg := by norm_num
  gasPrice := 3 / 2
  homePrice := 20
  cityHubPrice := 25
  csoHubs := {0}
  nonflexLoad i t := if i = 0 then (if t = 0 then 1 else 3) else (if t = 0 then 0 else 1)
  nonflexLoad_nonneg i t := by fin_cases i <;> fin_cases t <;> norm_num
  nonflexLoad_mono i a b hab := by
    fin_cases i <;> fin_cases a <;> fin_cases b <;>
      first | exact absurd hab (by decide) | norm_num
  alphaMax := 1
  alphaMax_pos := by norm_num
  contractRate := 1 / 10
  contractRate_pos := by norm_num
  excessRate := 3 / 10
  contractRate_lt_excessRate := by norm_num
  powerMax := 4
  powerMax_pos := by norm_num
  gridCostWeight := 1 / 1000
  gridCostWeight_nonneg := by norm_num

/-- Non-vacuity witness: on `nonvacuityModel` (which satisfies all standing assumptions with
strictly positive multiclass demands and non-constant nonflexible loads), a Wardrop equilibrium
exists at `α = 1 / 2`, equilibrium arc flows and CSO hub charging needs are unique, there exists
a valid iterative bounding run terminating at some positive iteration `K ≥ 1`, and there exists
a nontrivial two-bus solution to the Bus Injection Model equations. -/
theorem nonvacuity_trilevel_witness :
    (0 < nonvacuityModel.homePrice ∧ nonvacuityModel.homePrice < nonvacuityModel.cityHubPrice) ∧
    (∀ s ω, 0 < nonvacuityModel.demand s ω) ∧
    (∃ x, IsWardropEquilibrium nonvacuityModel (1 / 2) x) ∧
    (∀ x y, IsWardropEquilibrium nonvacuityModel (1 / 2) x →
      IsWardropEquilibrium nonvacuityModel (1 / 2) y →
      (∀ a, nonvacuityModel.arcFlow x a = nonvacuityModel.arcFlow y a) ∧
      ∀ i ∈ nonvacuityModel.csoHubs,
        nonvacuityModel.hubChargingNeed x i = nonvacuityModel.hubChargingNeed y i) ∧
    (∃ run : MitsosRun nonvacuityModel.enoStrategySet
        (Set.Icc (1 / 10) nonvacuityModel.alphaMax)
        (nonvacuityModel.enoObjEq (fun _ _ ↦ 0)) nonvacuityModel.csoObjEq (1 / 10),
      ∃ K, 1 ≤ K ∧ MitsosStopsAt run K) ∧
    (∃ (neighbors : Fin 2 → Finset (Fin 2)) (Y : Fin 2 → Fin 2 → ℂ) (S₀ U : Fin 2 → ℂ),
      (∀ k, U k ≠ 0) ∧ (∀ k, S₀ k ≠ 0) ∧ SatisfiesBusInjectionModel neighbors Y S₀ U) := by
  have hprices :
      0 < nonvacuityModel.homePrice ∧ nonvacuityModel.homePrice < nonvacuityModel.cityHubPrice := by
    change 0 < (20 : ℝ) ∧ (20 : ℝ) < 25
    norm_num
  have hdem : ∀ s ω, 0 < nonvacuityModel.demand s ω := fun _ _ ↦ by
    change (0 : ℝ) < 1
    norm_num
  have hwe : ∃ x, IsWardropEquilibrium nonvacuityModel (1 / 2) x :=
    nonvacuityModel.exists_wardropEquilibrium (by norm_num)
  have huniq : ∀ x y, IsWardropEquilibrium nonvacuityModel (1 / 2) x →
      IsWardropEquilibrium nonvacuityModel (1 / 2) y →
      (∀ a, nonvacuityModel.arcFlow x a = nonvacuityModel.arcFlow y a) ∧
      ∀ i ∈ nonvacuityModel.csoHubs,
        nonvacuityModel.hubChargingNeed x i = nonvacuityModel.hubChargingNeed y i :=
    fun _ _ hx hy ↦ nonvacuityModel.wardropEquilibrium_hubChargingNeed_unique (by norm_num) hx hy
  have hrun : ∃ run : MitsosRun nonvacuityModel.enoStrategySet
      (Set.Icc (1 / 10) nonvacuityModel.alphaMax)
      (nonvacuityModel.enoObjEq (fun _ _ ↦ 0)) nonvacuityModel.csoObjEq (1 / 10),
      ∃ K, 1 ≤ K ∧ MitsosStopsAt run K := by
    have hαLe : (1 / 10 : ℝ) ≤ nonvacuityModel.alphaMax := by
      change (1 / 10 : ℝ) ≤ 1; norm_num
    have hP₀ : (0 : ℝ) ∈ nonvacuityModel.enoStrategySet := by
      rw [nonvacuityModel.enoStrategySet_def]
      exact ⟨le_rfl, nonvacuityModel.powerMax_pos.le⟩
    have hα₀ : (1 / 2 : ℝ) ∈ Set.Icc (1 / 10) nonvacuityModel.alphaMax := by
      change (1 / 10 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1
      norm_num
    obtain ⟨run, _, _⟩ := nonvacuityModel.trilevel_exists_mitsosRun_eno
      (gridCost := fun _ _ ↦ 0) (αMin := 1 / 10) (εmid := 1 / 10) (by norm_num) hαLe hP₀ hα₀
      (by norm_num) (fun _ ↦ continuousOn_const)
    obtain ⟨K, hK, hstop, _, _, _⟩ := nonvacuityModel.trilevel_mitsos_convergence
      (by norm_num) hαLe (by norm_num) run
    exact ⟨run, K, hK, hstop⟩
  have hbim : ∃ (neighbors : Fin 2 → Finset (Fin 2)) (Y : Fin 2 → Fin 2 → ℂ) (S₀ U : Fin 2 → ℂ),
      (∀ k, U k ≠ 0) ∧ (∀ k, S₀ k ≠ 0) ∧ SatisfiesBusInjectionModel neighbors Y S₀ U := by
    refine ⟨fun _ ↦ Finset.univ, fun i j ↦ if i = j then 2 - Complex.I else -1,
      fun _ ↦ 1 + Complex.I, fun _ ↦ 1, fun _ ↦ one_ne_zero, ?_, ?_⟩
    · intro _ h
      have hre := congrArg Complex.re h
      simp at hre
    · rw [satisfiesBusInjectionModel_iff]
      intro k
      fin_cases k <;>
        (apply Complex.ext <;> simp [busInjectionPower_def, Fin.sum_univ_two]; norm_num)
  exact ⟨hprices, hdem, hwe, huniq, hrun, hbim⟩

end NonVacuity

/-! ### 2. Counterexample 1: Printed Beckmann Potential Minimizer vs. Wardrop Equilibrium -/

section PrintedBeckmannCounterexample

/-- Single-arc, two-hub model (`csoHubs = {0}`, city hub `1`, `ptFare 0 = 10`, `ptFare 1 = 0`)
demonstrating that a global minimizer of the printed Beckmann potential `beckmannPrinted` fails
to be a Wardrop equilibrium or a minimizer of the repaired Beckmann potential. -/
def printedBeckmannModel : CoupledModel Unit (Fin 2) Unit (Fin 2) 1 where
  pathOD _ := ()
  pathHub r := r
  pathArcs _ := {()}
  arcLength _ := 1
  arcLength_pos _ := by norm_num
  arcSpeed _ := 1
  arcSpeed_pos _ := by norm_num
  arcCap _ := 1
  arcCap_pos _ := by norm_num
  valTime := 1
  valTime_pos := by norm_num
  ptFare i := if i = 0 then 10 else 0
  odHasPath _ := ⟨0, rfl⟩
  demand s _ := match s with | .ev0 => 1 | .gv => 0 | .ev1 => 0
  demand_nonneg s _ := by cases s <;> norm_num
  evEnergyPerDist := 1
  evEnergyPerDist_nonneg := by norm_num
  gvEnergyPerDist := 1
  gvEnergyPerDist_nonneg := by norm_num
  initDeficit0 := 0
  initDeficit0_nonneg := by norm_num
  initDeficit1 := 0
  initDeficit1_nonneg := by norm_num
  gasPrice := 1
  homePrice := 1
  cityHubPrice := 2
  csoHubs := {0}
  nonflexLoad _ _ := 0
  nonflexLoad_nonneg _ _ := le_rfl
  nonflexLoad_mono _ _ _ _ := le_rfl
  alphaMax := 1
  alphaMax_pos := by norm_num
  contractRate := 1
  contractRate_pos := by norm_num
  excessRate := 2
  contractRate_lt_excessRate := by norm_num
  powerMax := 1
  powerMax_pos := by norm_num
  gridCostWeight := 0
  gridCostWeight_nonneg := le_rfl

/-- Counterexample to Proposition 1 for the printed Beckmann formula: at `α = 1 / 10`, routing all
unit demand to the CSO hub minimizes `printedBeckmannModel.beckmannPrinted (1 / 10)` globally on
`feasibleFlows`, yet it is neither a Wardrop equilibrium nor a minimizer of the repaired Beckmann
potential `printedBeckmannModel.beckmann (1 / 10)`. -/
theorem printed_beckmann_minimizer_not_wardrop :
    let M := printedBeckmannModel
    let xStar : EuclideanSpace ℝ (FlowKey (Fin 2)) :=
      WithLp.toLp 2 fun k ↦ if k = .ev0Hub 0 then 1 else 0
    (1 / 10 : ℝ) ∈ M.csoStrategySet ∧
      xStar ∈ M.feasibleFlows ∧
      IsMinOn (M.beckmannPrinted (1 / 10)) M.feasibleFlows xStar ∧
      ¬ IsWardropEquilibrium M (1 / 10) xStar ∧
      ¬ IsMinOn (M.beckmann (1 / 10)) M.feasibleFlows xStar := by
  dsimp only
  set M := printedBeckmannModel
  set xStar : EuclideanSpace ℝ (FlowKey (Fin 2)) :=
    WithLp.toLp 2 fun k ↦ if k = .ev0Hub 0 then 1 else 0
  have hxStar_eq : xStar = ev0Flow 1 := by
    ext k
    cases k with
    | gv r => simp [xStar, ev0Flow_gv]
    | ev0Hub r => fin_cases r <;> simp [xStar, ev0Flow_ev0Hub_zero, ev0Flow_ev0Hub_one]
    | ev1Hub r => simp [xStar, ev0Flow_ev1Hub]
    | ev1Home r => simp [xStar, ev0Flow_ev1Home]
  have hα_mem : (1 / 10 : ℝ) ∈ M.csoStrategySet := by
    rw [M.csoStrategySet_def]
    change (0 : ℝ) ≤ 1 / 10 ∧ (1 / 10 : ℝ) ≤ 1
    norm_num
  have hxStar_mem : xStar ∈ M.feasibleFlows := by
    rw [hxStar_eq]
    exact ev0Flow_mem_feasibleFlows (fun _ ↦ rfl) rfl rfl rfl (by norm_num) le_rfl
  have hprinted_eval : ∀ y ∈ M.feasibleFlows,
      M.beckmannPrinted (1 / 10) y =
        7 / 5 + 2 * (1 - y (.ev0Hub 0)) + (1 / 10) * (y (.ev0Hub 0)) ^ 2 := by
    intro y hy
    obtain ⟨hgv0, hgv1, he1h0, he1h1, he1m0, he1m1, _, _, hsum⟩ :=
      feasible_ev0Only_coords (M := M) (fun _ ↦ rfl) rfl rfl rfl hy
    have harc : M.arcFlow y () = 1 := by
      rw [M.arcFlow_def, sum_flowKey_fin2]
      simp only [FlowKey.path_gv, FlowKey.path_ev0Hub, FlowKey.path_ev1Hub, FlowKey.path_ev1Home,
        hgv0, hgv1, he1h0, he1h1, he1m0, he1m1]
      change (if () ∈ ({()} : Finset Unit) then 0 else 0) +
        (if () ∈ ({()} : Finset Unit) then 0 else 0) +
        (if () ∈ ({()} : Finset Unit) then y (.ev0Hub 0) else 0) +
        (if () ∈ ({()} : Finset Unit) then y (.ev0Hub 1) else 0) +
        (if () ∈ ({()} : Finset Unit) then 0 else 0) +
        (if () ∈ ({()} : Finset Unit) then 0 else 0) +
        (if () ∈ ({()} : Finset Unit) then 0 else 0) +
        (if () ∈ ({()} : Finset Unit) then 0 else 0) = 1
      simp [hsum]
    have hneed : M.hubChargingNeed y 0 = y (.ev0Hub 0) := by
      rw [M.hubChargingNeed_def, sum_flowKey_fin2]
      simp only [FlowKey.chargesAtHub_gv, FlowKey.chargesAtHub_ev0Hub, FlowKey.chargesAtHub_ev1Hub,
        FlowKey.chargesAtHub_ev1Home, FlowKey.path_ev0Hub, hgv0, hgv1, he1h0, he1h1, he1m0, he1m1,
        zero_mul, ite_self, add_zero, zero_add]
      have hlen0 : M.pathLength 0 = 1 := by
        rw [M.pathLength_def]; simp [M, printedBeckmannModel]
      have hkey0 : M.keyEnergy (.ev0Hub 0) = 1 := by
        rw [M.keyEnergy_ev0Hub, hlen0]; change (1 : ℝ) * 1 + 0 = 1; norm_num
      have h0 : M.pathHub 0 = (0 : Fin 2) := rfl
      have h1 : M.pathHub 1 ≠ (0 : Fin 2) := by decide
      simp [h0, h1, hkey0]
    have hbpr : M.bprIntegral () (M.arcFlow y ()) = 7 / 5 := by
      rw [harc, M.bprIntegral_def]
      change (1 : ℝ) * (1 / 1) * (1 + (2 / 5) * 1 ^ 5 / 1 ^ 4) = 7 / 5
      norm_num
    have hfix : (∑ k : FlowKey (Fin 2),
        if M.isFixedPriceKey k = true then
          y k * (M.ptFare (M.pathHub k.path) + M.keyEnergy k * M.fixedUnitPrice k)
        else 0) = 2 * (1 - y (.ev0Hub 0)) := by
      rw [sum_flowKey_fin2]
      have hlen1 : M.pathLength 1 = 1 := by
        rw [M.pathLength_def]; simp [M, printedBeckmannModel]
      have hkey1 : M.keyEnergy (.ev0Hub 1) = 1 := by
        rw [M.keyEnergy_ev0Hub, hlen1]; change (1 : ℝ) * 1 + 0 = 1; norm_num
      have hf0 : M.isFixedPriceKey (.ev0Hub 0) = false := by
        rw [M.isFixedPriceKey_def]; simp [M, printedBeckmannModel]
      have hf1 : M.isFixedPriceKey (.ev0Hub 1) = true := by
        rw [M.isFixedPriceKey_def]; simp [M, printedBeckmannModel]
      have hfp1 : M.fixedUnitPrice (.ev0Hub 1) = 2 := by
        rw [M.fixedUnitPrice_ev0Hub]
        simp [M, printedBeckmannModel]
      have hpt1 : M.ptFare (M.pathHub 1) = 0 := by
        change (if (1 : Fin 2) = 0 then (10 : ℝ) else 0) = 0; simp
      simp only [hgv0, hgv1, he1h0, he1h1, he1m0, he1m1, zero_mul, ite_self, add_zero, zero_add,
        hf0, hf1, Bool.false_eq_true, ↓reduceIte, FlowKey.path_ev0Hub, hpt1, hkey1, hfp1]
      linarith
    rw [M.beckmannPrinted_def]
    have hsum_arc : (∑ a : Unit, M.bprIntegral a (M.arcFlow y a)) = 7 / 5 := by
      simp [hbpr]
    have hsum_cso : (∑ i ∈ M.csoHubs, wfValue (M.nonflexLoad i) (M.hubChargingNeed y i)) =
        (y (.ev0Hub 0)) ^ 2 := by
      have hcso : M.csoHubs = {0} := rfl
      rw [hcso, Finset.sum_singleton, hneed, wfValue_one]
      change (y (.ev0Hub 0) + 0) ^ 2 = (y (.ev0Hub 0)) ^ 2
      ring
    rw [hsum_arc, hfix, hsum_cso]
  have hmin_printed : IsMinOn (M.beckmannPrinted (1 / 10)) M.feasibleFlows xStar := by
    intro y hy
    change M.beckmannPrinted (1 / 10) xStar ≤ M.beckmannPrinted (1 / 10) y
    rw [hprinted_eval xStar hxStar_mem, hprinted_eval y hy]
    obtain ⟨_, _, _, _, _, _, hy0, hy1, hsum⟩ :=
      feasible_ev0Only_coords (M := M) (fun _ ↦ rfl) rfl rfl rfl hy
    have hx0 : xStar (.ev0Hub 0) = 1 := by simp [xStar]
    rw [hx0]
    nlinarith
  have hnot_we : ¬ IsWardropEquilibrium M (1 / 10) xStar := by
    intro hwe
    have hle := ((isWardropEquilibrium_iff M (1 / 10) xStar).mp hwe).2 (.ev0Hub 0) (.ev0Hub 1)
      (by simp) (by simp [M, printedBeckmannModel]) (by simp [xStar])
    rw [M.pathCost_def, M.pathCost_def] at hle
    have hneed : M.hubChargingNeed xStar 0 = 1 := by
      rw [M.hubChargingNeed_def, sum_flowKey_fin2]
      have hlen0 : M.pathLength 0 = 1 := by
        rw [M.pathLength_def]; simp [M, printedBeckmannModel]
      have hkey0 : M.keyEnergy (.ev0Hub 0) = 1 := by
        rw [M.keyEnergy_ev0Hub, hlen0]; change (1 : ℝ) * 1 + 0 = 1; norm_num
      have h0 : M.pathHub 0 = (0 : Fin 2) := rfl
      have h1 : M.pathHub 1 ≠ (0 : Fin 2) := by decide
      simp [hxStar_eq, ev0Flow_ev0Hub_zero, ev0Flow_ev1Hub, h0, h1, hkey0]
    have hkey0 : M.keyEnergy (.ev0Hub 0) = 1 := by
      rw [M.keyEnergy_ev0Hub, M.pathLength_def]; simp [M, printedBeckmannModel]
    have hkey1 : M.keyEnergy (.ev0Hub 1) = 1 := by
      rw [M.keyEnergy_ev0Hub, M.pathLength_def]; simp [M, printedBeckmannModel]
    have hup0 : M.unitEnergyPrice (1 / 10) xStar (.ev0Hub 0) = 1 / 5 := by
      rw [M.unitEnergyPrice_ev0Hub]
      have hmem : M.pathHub 0 ∈ M.csoHubs := by decide
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h, show M.pathHub 0 = 0 from rfl, hneed,
        lmpPrice_one]
      change 2 * (1 / 10 : ℝ) * (1 + 0) = 1 / 5
      norm_num
    have hup1 : M.unitEnergyPrice (1 / 10) xStar (.ev0Hub 1) = 2 := by
      rw [M.unitEnergyPrice_ev0Hub]
      have hnotmem : M.pathHub 1 ∉ M.csoHubs := by decide
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnotmem]
      rfl
    have hpt0 : M.ptFare (M.pathHub 0) = 10 := by
      change (if (0 : Fin 2) = 0 then (10 : ℝ) else 0) = 10; simp
    have hpt1 : M.ptFare (M.pathHub 1) = 0 := by
      change (if (1 : Fin 2) = 0 then (10 : ℝ) else 0) = 0; simp
    have harcs_eq : M.pathArcs (FlowKey.ev0Hub (0 : Fin 2)).path =
        M.pathArcs (FlowKey.ev0Hub (1 : Fin 2)).path := rfl
    rw [harcs_eq, FlowKey.path_ev0Hub, FlowKey.path_ev0Hub, hpt0, hpt1, hkey0, hkey1, hup0, hup1]
      at hle
    linarith
  have hnot_min : ¬ IsMinOn (M.beckmann (1 / 10)) M.feasibleFlows xStar := by
    rwa [M.isMinOn_beckmann_iff_isWardropEquilibrium (by norm_num) hxStar_mem]
  exact ⟨hα_mem, hxStar_mem, hmin_printed, hnot_we, hnot_min⟩

end PrintedBeckmannCounterexample

/-! ### 3. Counterexamples 2 & 3: Non-Uniqueness and Discontinuity at `α = 0` -/

section AlphaZeroCounterexamples

/-- Single-arc, three-hub model (`csoHubs = {0, 1}`, city hub `2`, `nonflexLoad 0 = 0`,
`nonflexLoad 1 = 10`) demonstrating that equilibrium CSO hub charging needs are non-unique at
`α = 0` and uniquely equal `1` at hub `0` for every `α > 0`. -/
def alphaZeroModel : CoupledModel Unit (Fin 3) Unit (Fin 2) 1 where
  pathOD _ := ()
  pathHub r := ⟨r.1, by omega⟩
  pathArcs _ := {()}
  arcLength _ := 1
  arcLength_pos _ := by norm_num
  arcSpeed _ := 1
  arcSpeed_pos _ := by norm_num
  arcCap _ := 1
  arcCap_pos _ := by norm_num
  valTime := 1
  valTime_pos := by norm_num
  ptFare _ := 0
  odHasPath _ := ⟨0, rfl⟩
  demand s _ := match s with | .ev0 => 1 | .gv => 0 | .ev1 => 0
  demand_nonneg s _ := by cases s <;> norm_num
  evEnergyPerDist := 1
  evEnergyPerDist_nonneg := by norm_num
  gvEnergyPerDist := 1
  gvEnergyPerDist_nonneg := by norm_num
  initDeficit0 := 0
  initDeficit0_nonneg := by norm_num
  initDeficit1 := 0
  initDeficit1_nonneg := by norm_num
  gasPrice := 1
  homePrice := 1
  cityHubPrice := 2
  csoHubs := {0, 1}
  nonflexLoad i _ := if i = 1 then 10 else 0
  nonflexLoad_nonneg i _ := by fin_cases i <;> norm_num
  nonflexLoad_mono _ _ _ _ := le_rfl
  alphaMax := 1
  alphaMax_pos := by norm_num
  contractRate := 1
  contractRate_pos := by norm_num
  excessRate := 2
  contractRate_lt_excessRate := by norm_num
  powerMax := 1
  powerMax_pos := by norm_num
  gridCostWeight := 0
  gridCostWeight_nonneg := le_rfl

private theorem alphaZeroModel_hubNeed_zero {y : EuclideanSpace ℝ (FlowKey (Fin 2))}
    (hy : y ∈ alphaZeroModel.feasibleFlows) :
    alphaZeroModel.hubChargingNeed y 0 = y (.ev0Hub 0) := by
  obtain ⟨_, _, he1h0, _, _, _, _, _, _⟩ :=
    feasible_ev0Only_coords (M := alphaZeroModel) (fun _ ↦ rfl) rfl rfl rfl hy
  rw [alphaZeroModel.hubChargingNeed_def, sum_flowKey_fin2]
  have hkey0 : alphaZeroModel.keyEnergy (.ev0Hub 0) = 1 := by
    rw [alphaZeroModel.keyEnergy_ev0Hub, alphaZeroModel.pathLength_def]
    simp [alphaZeroModel]
  have h0 : alphaZeroModel.pathHub 0 = (0 : Fin 3) := rfl
  have h1 : alphaZeroModel.pathHub 1 ≠ (0 : Fin 3) := by decide
  simp [he1h0, h0, h1, hkey0]

private theorem alphaZeroModel_hubNeed_one {y : EuclideanSpace ℝ (FlowKey (Fin 2))}
    (hy : y ∈ alphaZeroModel.feasibleFlows) :
    alphaZeroModel.hubChargingNeed y 1 = y (.ev0Hub 1) := by
  obtain ⟨_, _, _, he1h1, _, _, _, _, _⟩ :=
    feasible_ev0Only_coords (M := alphaZeroModel) (fun _ ↦ rfl) rfl rfl rfl hy
  rw [alphaZeroModel.hubChargingNeed_def, sum_flowKey_fin2]
  have hkey1 : alphaZeroModel.keyEnergy (.ev0Hub 1) = 1 := by
    rw [alphaZeroModel.keyEnergy_ev0Hub, alphaZeroModel.pathLength_def]
    simp [alphaZeroModel]
  have h0 : alphaZeroModel.pathHub 0 ≠ (1 : Fin 3) := by decide
  have h1 : alphaZeroModel.pathHub 1 = (1 : Fin 3) := rfl
  simp [he1h1, h0, h1, hkey1]

private theorem alphaZeroModel_we_at_zero {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    IsWardropEquilibrium alphaZeroModel 0 (ev0Flow u) := by
  refine ev0Only_isWardropEquilibrium_of_cost_eq (fun _ ↦ rfl) rfl rfl rfl hu0 hu1 ?_
  rw [alphaZeroModel.pathCost_def, alphaZeroModel.pathCost_def]
  have hm0 : alphaZeroModel.pathHub 0 ∈ alphaZeroModel.csoHubs := by decide
  have hm1 : alphaZeroModel.pathHub 1 ∈ alphaZeroModel.csoHubs := by decide
  simp [hm0, hm1]
  rfl

/-- Counterexample to Proposition 2 at `α = 0`: the zero multiplier lies in `csoStrategySet`,
yet two Wardrop equilibria induce distinct charging needs (`1` vs. `0`) at CSO hub `0`. -/
theorem prop2_counterexample_at_alpha_zero :
    (0 : ℝ) ∈ alphaZeroModel.csoStrategySet ∧
      ∃ x₀ x₁ : EuclideanSpace ℝ (FlowKey (Fin 2)),
        IsWardropEquilibrium alphaZeroModel 0 x₀ ∧
        IsWardropEquilibrium alphaZeroModel 0 x₁ ∧
        alphaZeroModel.hubChargingNeed x₀ 0 ≠ alphaZeroModel.hubChargingNeed x₁ 0 := by
  have h0_mem : (0 : ℝ) ∈ alphaZeroModel.csoStrategySet := by
    rw [alphaZeroModel.csoStrategySet_def]
    exact ⟨le_rfl, alphaZeroModel.alphaMax_pos.le⟩
  refine ⟨h0_mem, ev0Flow 1, ev0Flow 0, alphaZeroModel_we_at_zero (by norm_num) le_rfl,
    alphaZeroModel_we_at_zero le_rfl (by norm_num), ?_⟩
  rw [alphaZeroModel_hubNeed_zero
      (ev0Flow_mem_feasibleFlows (fun _ ↦ rfl) rfl rfl rfl (by norm_num) le_rfl),
    alphaZeroModel_hubNeed_zero
      (ev0Flow_mem_feasibleFlows (fun _ ↦ rfl) rfl rfl rfl le_rfl (by norm_num))]
  simp [ev0Flow_ev0Hub_zero]

/-- On `alphaZeroModel`, every strictly positive price multiplier `α > 0` forces every Wardrop
equilibrium to send the entire unit charging need to CSO hub `0`. -/
theorem alphaZeroModel_hubChargingNeed_eq_one_of_pos {α : ℝ} (hα : 0 < α)
    {x : EuclideanSpace ℝ (FlowKey (Fin 2))} (hx : IsWardropEquilibrium alphaZeroModel α x) :
    alphaZeroModel.hubChargingNeed x 0 = 1 := by
  have hxf : x ∈ alphaZeroModel.feasibleFlows :=
    ((isWardropEquilibrium_iff alphaZeroModel α x).mp hx).1
  obtain ⟨_, _, _, _, _, _, hx0, hx1, hsum⟩ :=
    feasible_ev0Only_coords (M := alphaZeroModel) (fun _ ↦ rfl) rfl rfl rfl hxf
  have hL0 : alphaZeroModel.hubChargingNeed x 0 = x (.ev0Hub 0) :=
    alphaZeroModel_hubNeed_zero hxf
  have hL1 : alphaZeroModel.hubChargingNeed x 1 = x (.ev0Hub 1) :=
    alphaZeroModel_hubNeed_one hxf
  have hx1_zero : x (.ev0Hub 1) = 0 := by
    by_contra hne
    have hpos : 0 < x (.ev0Hub 1) := lt_of_le_of_ne hx1 (Ne.symm hne)
    have hle := ((isWardropEquilibrium_iff alphaZeroModel α x).mp hx).2 (.ev0Hub 1) (.ev0Hub 0)
      (by simp) (by simp [alphaZeroModel]) hpos
    rw [alphaZeroModel.pathCost_def, alphaZeroModel.pathCost_def] at hle
    have hm0 : alphaZeroModel.pathHub 0 ∈ alphaZeroModel.csoHubs := by decide
    have hm1 : alphaZeroModel.pathHub 1 ∈ alphaZeroModel.csoHubs := by decide
    have hkey0 : alphaZeroModel.keyEnergy (.ev0Hub 0) = 1 := by
      rw [alphaZeroModel.keyEnergy_ev0Hub, alphaZeroModel.pathLength_def]
      simp [alphaZeroModel]
    have hkey1 : alphaZeroModel.keyEnergy (.ev0Hub 1) = 1 := by
      rw [alphaZeroModel.keyEnergy_ev0Hub, alphaZeroModel.pathLength_def]
      simp [alphaZeroModel]
    have hu0 : alphaZeroModel.unitEnergyPrice α x (.ev0Hub 0) = 2 * α * x (.ev0Hub 0) := by
      rw [alphaZeroModel.unitEnergyPrice_ev0Hub, ite_eq_left_iff.mpr fun h ↦ absurd hm0 h,
        show alphaZeroModel.pathHub 0 = 0 from rfl, hL0, lmpPrice_one]
      change 2 * α * (x (.ev0Hub 0) + 0) = 2 * α * x (.ev0Hub 0); ring
    have hu1 : alphaZeroModel.unitEnergyPrice α x (.ev0Hub 1) = 2 * α * (x (.ev0Hub 1) + 10) := by
      rw [alphaZeroModel.unitEnergyPrice_ev0Hub, ite_eq_left_iff.mpr fun h ↦ absurd hm1 h,
        show alphaZeroModel.pathHub 1 = 1 from rfl, hL1, lmpPrice_one]
      change 2 * α * (x (.ev0Hub 1) + 10) = 2 * α * (x (.ev0Hub 1) + 10); rfl
    have harcs : alphaZeroModel.pathArcs (FlowKey.ev0Hub (1 : Fin 2)).path =
        alphaZeroModel.pathArcs (FlowKey.ev0Hub (0 : Fin 2)).path := rfl
    have hpt0 : alphaZeroModel.ptFare (alphaZeroModel.pathHub 0) = 0 := rfl
    have hpt1 : alphaZeroModel.ptFare (alphaZeroModel.pathHub 1) = 0 := rfl
    rw [harcs, FlowKey.path_ev0Hub, FlowKey.path_ev0Hub, hpt0, hpt1, hkey0, hkey1, hu0, hu1] at hle
    nlinarith
  linarith

/-- Discontinuity of equilibrium CSO hub charging need at `α = 0`: on `alphaZeroModel`, there
exists a Wardrop equilibrium selector `sel` on `csoStrategySet = [0, 1]` whose induced CSO hub `0`
charging need is discontinuous at `α = 0`. -/
theorem we_selector_discontinuous_at_alpha_zero :
    ∃ sel : ℝ → EuclideanSpace ℝ (FlowKey (Fin 2)),
      (∀ α ∈ alphaZeroModel.csoStrategySet, IsWardropEquilibrium alphaZeroModel α (sel α)) ∧
      ¬ ContinuousOn (fun α ↦ alphaZeroModel.hubChargingNeed (sel α) 0)
        alphaZeroModel.csoStrategySet := by
  classical
  let sel : ℝ → EuclideanSpace ℝ (FlowKey (Fin 2)) :=
    fun α ↦ if α = 0 then ev0Flow 0 else alphaZeroModel.eqFlow α
  have hsel_we : ∀ α ∈ alphaZeroModel.csoStrategySet,
      IsWardropEquilibrium alphaZeroModel α (sel α) := by
    intro α hα
    rw [alphaZeroModel.csoStrategySet_def] at hα
    by_cases h0 : α = 0
    · subst h0
      simp only [sel, ↓reduceIte]
      exact alphaZeroModel_we_at_zero le_rfl (by norm_num)
    · simp only [sel, h0, ↓reduceIte]
      exact alphaZeroModel.eqFlow_isWardropEquilibrium hα.1
  refine ⟨sel, hsel_we, ?_⟩
  intro hcont
  have h0_mem : (0 : ℝ) ∈ alphaZeroModel.csoStrategySet := by
    rw [alphaZeroModel.csoStrategySet_def]
    exact ⟨le_rfl, alphaZeroModel.alphaMax_pos.le⟩
  have hca := Metric.continuousWithinAt_iff.mp (hcont 0 h0_mem) (1 / 2) (by norm_num)
  obtain ⟨δ, hδ, hdist⟩ := hca
  let α : ℝ := min (δ / 2) 1
  have hα_pos : 0 < α := lt_min (half_pos hδ) zero_lt_one
  have hα_mem : α ∈ alphaZeroModel.csoStrategySet := by
    rw [alphaZeroModel.csoStrategySet_def]
    exact ⟨hα_pos.le, min_le_right _ _⟩
  have hα_lt : dist α 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hα_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hval_α : alphaZeroModel.hubChargingNeed (sel α) 0 = 1 :=
    alphaZeroModel_hubChargingNeed_eq_one_of_pos hα_pos (hsel_we α hα_mem)
  have hval_0 : alphaZeroModel.hubChargingNeed (sel 0) 0 = 0 := by
    simp only [sel, ↓reduceIte]
    rw [alphaZeroModel_hubNeed_zero
      (ev0Flow_mem_feasibleFlows (fun _ ↦ rfl) rfl rfl rfl le_rfl (by norm_num))]
    exact ev0Flow_ev0Hub_zero 0
  have hclose := hdist hα_mem hα_lt
  rw [hval_α, hval_0, Real.dist_eq] at hclose
  norm_num at hclose

end AlphaZeroCounterexamples

/-! ### 4. Counterexample 4: Immediate Stop at `K = 0` in the Iterative Bounding Algorithm -/

section ImmediateStopCounterexample

/-- Single-arc, two-hub model (`csoHubs = {0}`, city hub `1`, `cityHubPrice = 10`, `alphaMax = 4`,
`powerMax = 2`) where `L*_0(α) = 1` identically on `[1, 4]` and initializing at `(P₀, α₀) = (0, 4)`
triggers immediate stopping at `K = 0` at a strictly suboptimal ENO strategy. -/
def immediateStopModel : CoupledModel Unit (Fin 2) Unit (Fin 2) 1 where
  pathOD _ := ()
  pathHub r := r
  pathArcs _ := {()}
  arcLength _ := 1
  arcLength_pos _ := by norm_num
  arcSpeed _ := 1
  arcSpeed_pos _ := by norm_num
  arcCap _ := 1
  arcCap_pos _ := by norm_num
  valTime := 1
  valTime_pos := by norm_num
  ptFare _ := 0
  odHasPath _ := ⟨0, rfl⟩
  demand s _ := match s with | .ev0 => 1 | .gv => 0 | .ev1 => 0
  demand_nonneg s _ := by cases s <;> norm_num
  evEnergyPerDist := 1
  evEnergyPerDist_nonneg := by norm_num
  gvEnergyPerDist := 1
  gvEnergyPerDist_nonneg := by norm_num
  initDeficit0 := 0
  initDeficit0_nonneg := by norm_num
  initDeficit1 := 0
  initDeficit1_nonneg := by norm_num
  gasPrice := 1
  homePrice := 5
  cityHubPrice := 10
  csoHubs := {0}
  nonflexLoad _ _ := 0
  nonflexLoad_nonneg _ _ := le_rfl
  nonflexLoad_mono _ _ _ _ := le_rfl
  alphaMax := 4
  alphaMax_pos := by norm_num
  contractRate := 1
  contractRate_pos := by norm_num
  excessRate := 2
  contractRate_lt_excessRate := by norm_num
  powerMax := 2
  powerMax_pos := by norm_num
  gridCostWeight := 0
  gridCostWeight_nonneg := le_rfl

private theorem immediateStopModel_eqChargingNeed {α : ℝ} (hα : α ∈ Set.Icc (1 : ℝ) 4) :
    immediateStopModel.eqChargingNeed α 0 = 1 := by
  have hwe : IsWardropEquilibrium immediateStopModel α (ev0Flow 1) := by
    rw [isWardropEquilibrium_iff]
    refine ⟨ev0Flow_mem_feasibleFlows (fun _ ↦ rfl) rfl rfl rfl (by norm_num) le_rfl,
      fun k k' hcls _ hpos ↦ ?_⟩
    cases k with
    | gv r => simp [ev0Flow_gv] at hpos
    | ev1Hub r => simp [ev0Flow_ev1Hub] at hpos
    | ev1Home r => simp [ev0Flow_ev1Home] at hpos
    | ev0Hub r =>
        have hr : r = 0 := by
          fin_cases r
          · rfl
          · simp [ev0Flow_ev0Hub_one] at hpos
        subst hr
        cases k' with
        | gv _ => simp at hcls
        | ev1Hub _ => simp at hcls
        | ev1Home _ => simp at hcls
        | ev0Hub r' =>
            fin_cases r'
            · exact le_rfl
            · change immediateStopModel.pathCost α (ev0Flow 1) (.ev0Hub 0) ≤
                immediateStopModel.pathCost α (ev0Flow 1) (.ev0Hub 1)
              rw [immediateStopModel.pathCost_def, immediateStopModel.pathCost_def]
              have hneed : immediateStopModel.hubChargingNeed (ev0Flow 1) 0 = 1 := by
                rw [immediateStopModel.hubChargingNeed_def, sum_flowKey_fin2]
                have hkey0 : immediateStopModel.keyEnergy (.ev0Hub 0) = 1 := by
                  rw [immediateStopModel.keyEnergy_ev0Hub, immediateStopModel.pathLength_def]
                  simp [immediateStopModel]
                have h0 : immediateStopModel.pathHub 0 = (0 : Fin 2) := rfl
                have h1 : immediateStopModel.pathHub 1 ≠ (0 : Fin 2) := by decide
                simp [ev0Flow_ev0Hub_zero, ev0Flow_ev1Hub, h0, h1, hkey0]
              have hkey0 : immediateStopModel.keyEnergy (.ev0Hub 0) = 1 := by
                rw [immediateStopModel.keyEnergy_ev0Hub, immediateStopModel.pathLength_def]
                simp [immediateStopModel]
              have hkey1 : immediateStopModel.keyEnergy (.ev0Hub 1) = 1 := by
                rw [immediateStopModel.keyEnergy_ev0Hub, immediateStopModel.pathLength_def]
                simp [immediateStopModel]
              have hm0 : immediateStopModel.pathHub 0 ∈ immediateStopModel.csoHubs := by decide
              have hm1 : immediateStopModel.pathHub 1 ∉ immediateStopModel.csoHubs := by decide
              have hu0 : immediateStopModel.unitEnergyPrice α (ev0Flow 1) (.ev0Hub 0) = 2 * α := by
                rw [immediateStopModel.unitEnergyPrice_ev0Hub,
                  ite_eq_left_iff.mpr fun h ↦ absurd hm0 h,
                  show immediateStopModel.pathHub 0 = 0 from rfl, hneed, lmpPrice_one]
                change 2 * α * (1 + 0) = 2 * α; ring
              have hu1 : immediateStopModel.unitEnergyPrice α (ev0Flow 1) (.ev0Hub 1) = 10 := by
                rw [immediateStopModel.unitEnergyPrice_ev0Hub,
                  ite_eq_right_iff.mpr fun h ↦ absurd h hm1]
                rfl
              have harcs : immediateStopModel.pathArcs (FlowKey.ev0Hub (0 : Fin 2)).path =
                  immediateStopModel.pathArcs (FlowKey.ev0Hub (1 : Fin 2)).path := by
                simp [immediateStopModel]
              have hpt0 : immediateStopModel.ptFare (immediateStopModel.pathHub 0) = 0 := rfl
              have hpt1 : immediateStopModel.ptFare (immediateStopModel.pathHub 1) = 0 := rfl
              rw [harcs, FlowKey.path_ev0Hub, FlowKey.path_ev0Hub, hpt0, hpt1, hkey0, hkey1,
                hu0, hu1]
              linarith [hα.2]
  have hneed : immediateStopModel.hubChargingNeed (ev0Flow 1) 0 = 1 := by
    rw [immediateStopModel.hubChargingNeed_def, sum_flowKey_fin2]
    have hkey0 : immediateStopModel.keyEnergy (.ev0Hub 0) = 1 := by
      rw [immediateStopModel.keyEnergy_ev0Hub, immediateStopModel.pathLength_def]
      simp [immediateStopModel]
    have h0 : immediateStopModel.pathHub 0 = (0 : Fin 2) := rfl
    have h1 : immediateStopModel.pathHub 1 ≠ (0 : Fin 2) := by decide
    simp [ev0Flow_ev0Hub_zero, ev0Flow_ev1Hub, h0, h1, hkey0]
  rw [immediateStopModel.eqChargingNeed_eq_of_isWardropEquilibrium (by linarith [hα.1]) hwe
      (by decide), hneed]

private theorem immediateStopModel_csoObjEq {α P : ℝ} (hα : α ∈ Set.Icc (1 : ℝ) 4) :
    immediateStopModel.csoObjEq α P = 2 * α - immediateStopModel.totalSupplyCost 1 P := by
  rw [immediateStopModel.csoObjEq_def, immediateStopModel.csoObj_def]
  have hcso : immediateStopModel.csoHubs = {0} := rfl
  rw [hcso, Finset.sum_singleton, Fin.sum_univ_one, immediateStopModel_eqChargingNeed hα,
    immediateStopModel.csoHubRevenue_def, lmpPrice_one,
    immediateStopModel.chargingSupplyCost_of_nonflex_zero rfl, wfProfile_one]
  change 1 * (2 * α * (1 + 0)) - immediateStopModel.totalSupplyCost 1 P =
    2 * α - immediateStopModel.totalSupplyCost 1 P
  ring

private theorem immediateStopModel_enoObjEq {P α : ℝ} (hα : α ∈ Set.Icc (1 : ℝ) 4) :
    immediateStopModel.enoObjEq (fun _ _ ↦ 0) P α = immediateStopModel.totalSupplyCost 1 P := by
  rw [immediateStopModel.enoObjEq_def, immediateStopModel.enoObj_def, Fin.sum_univ_one]
  have hcso : immediateStopModel.csoHubs = {0} := rfl
  rw [hcso, Finset.sum_singleton, immediateStopModel_eqChargingNeed hα,
    immediateStopModel.chargingSupplyCost_of_nonflex_zero rfl, wfProfile_one]
  change immediateStopModel.totalSupplyCost 1 P - 0 * 0 = immediateStopModel.totalSupplyCost 1 P
  ring

/-- Counterexample to stopping at initialization `K = 0` in Proposition 3: on
`immediateStopModel`, there exists a valid execution trace initialized at `(P₀, α₀) = (0, 4)`
that immediately satisfies `MitsosStopsAt run 0`, yet `(0, 4)` is strictly dominated by the
`1`-feasible point `(1, 4)` and therefore fails to be a `1`-optimal bilevel solution. -/
theorem mitsos_immediate_stop_not_sol :
    ∃ run : MitsosRun immediateStopModel.enoStrategySet (Set.Icc 1 4)
        (immediateStopModel.enoObjEq (fun _ _ ↦ 0)) immediateStopModel.csoObjEq 1,
      run.P 0 = 0 ∧ run.α 0 = 4 ∧
      MitsosStopsAt run 0 ∧
      ¬ IsBilevelEpsSol immediateStopModel.enoStrategySet (Set.Icc 1 4)
        (immediateStopModel.enoObjEq (fun _ _ ↦ 0)) immediateStopModel.csoObjEq 1
        (run.P 0) (run.α 0) := by
  have hmax4 : ∀ P : ℝ, IsMaxOn (fun a ↦ immediateStopModel.csoObjEq a P) (Set.Icc 1 4) 4 := by
    intro P a ha
    change immediateStopModel.csoObjEq a P ≤ immediateStopModel.csoObjEq 4 P
    rw [immediateStopModel_csoObjEq ha, immediateStopModel_csoObjEq (by norm_num)]
    linarith [ha.2]
  have hP₀ : (0 : ℝ) ∈ immediateStopModel.enoStrategySet := by
    rw [immediateStopModel.enoStrategySet_def]
    exact ⟨le_rfl, immediateStopModel.powerMax_pos.le⟩
  have hα₀ : (4 : ℝ) ∈ Set.Icc (1 : ℝ) 4 := by norm_num
  have hαLe : (1 : ℝ) ≤ immediateStopModel.alphaMax := by
    change (1 : ℝ) ≤ 4; norm_num
  obtain ⟨run, hP0, hα0⟩ :
      ∃ run : MitsosRun immediateStopModel.enoStrategySet (Set.Icc 1 4)
          (immediateStopModel.enoObjEq (fun _ _ ↦ 0)) immediateStopModel.csoObjEq 1,
        run.P 0 = 0 ∧ run.α 0 = 4 :=
    immediateStopModel.trilevel_exists_mitsosRun_eno
      (gridCost := fun _ _ ↦ 0) (αMin := 1) (εmid := 1) (by norm_num) hαLe hP₀ hα₀ (by norm_num)
      (fun _ ↦ continuousOn_const)
  refine ⟨run, hP0, hα0, ?_, ?_⟩
  · rw [mitsosStopsAt_iff, run.αBar_eq_optMidVal 0, hP0, hα0,
      ← isMaxOn_eq_optMidVal hα₀ (hmax4 0)]
    linarith
  · intro hsol
    rw [isBilevelEpsSol_iff, hP0, hα0] at hsol
    have hfeas14 : IsBilevelEpsFeasible immediateStopModel.enoStrategySet (Set.Icc 1 4)
        immediateStopModel.csoObjEq 1 1 4 := by
      rw [isBilevelEpsFeasible_iff, immediateStopModel.enoStrategySet_def,
        ← isMaxOn_eq_optMidVal hα₀ (hmax4 1)]
      exact ⟨by change (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 2; norm_num, hα₀, by linarith⟩
    have hle := hsol.2 1 4 hfeas14
    rw [immediateStopModel_enoObjEq hα₀, immediateStopModel_enoObjEq hα₀,
      immediateStopModel.totalSupplyCost_def, immediateStopModel.totalSupplyCost_def] at hle
    change (1 : ℝ) * 1 * min 1 1 + 2 * 1 * max 0 (1 - 1) ≤
      1 * 0 * min 1 0 + 2 * 0 * max 0 (1 - 0) at hle
    norm_num at hle

end ImmediateStopCounterexample

/-! ### 5. Counterexample 5: `ε / 3` vs. `ε` Optimality Gap in Proposition 3 -/

section EpsThirdGapCounterexample

/-- Single-arc, two-hub model (`csoHubs = {0}`, city hub `1`, `cityHubPrice = 10`, `homePrice = 5`,
`alphaMax = 10`, `contractRate = 12`, `excessRate = 24`, `powerMax = 2`) separating `ε / 3`
dominance from `ε`-optimality on `α ∈ [5, 10]` with `ε = 3`. -/
def epsGapModel : CoupledModel Unit (Fin 2) Unit (Fin 2) 1 where
  pathOD _ := ()
  pathHub r := r
  pathArcs _ := {()}
  arcLength _ := 1
  arcLength_pos _ := by norm_num
  arcSpeed _ := 1
  arcSpeed_pos _ := by norm_num
  arcCap _ := 1
  arcCap_pos _ := by norm_num
  valTime := 1
  valTime_pos := by norm_num
  ptFare _ := 0
  odHasPath _ := ⟨0, rfl⟩
  demand s _ := match s with | .ev0 => 1 | .gv => 0 | .ev1 => 0
  demand_nonneg s _ := by cases s <;> norm_num
  evEnergyPerDist := 1
  evEnergyPerDist_nonneg := by norm_num
  gvEnergyPerDist := 1
  gvEnergyPerDist_nonneg := by norm_num
  initDeficit0 := 0
  initDeficit0_nonneg := by norm_num
  initDeficit1 := 0
  initDeficit1_nonneg := by norm_num
  gasPrice := 1
  homePrice := 5
  cityHubPrice := 10
  csoHubs := {0}
  nonflexLoad _ _ := 0
  nonflexLoad_nonneg _ _ := le_rfl
  nonflexLoad_mono _ _ _ _ := le_rfl
  alphaMax := 10
  alphaMax_pos := by norm_num
  contractRate := 12
  contractRate_pos := by norm_num
  excessRate := 24
  contractRate_lt_excessRate := by norm_num
  powerMax := 2
  powerMax_pos := by norm_num
  gridCostWeight := 0
  gridCostWeight_nonneg := le_rfl

/-- Exact equilibrium CSO hub charging need on `epsGapModel`: `L*_0(α) = 5 / α` for every
`α ∈ [5, 10]`. -/
theorem epsGapModel_eqChargingNeed {α : ℝ} (hα : α ∈ Set.Icc (5 : ℝ) 10) :
    epsGapModel.eqChargingNeed α 0 = 5 / α := by
  have hα_pos : 0 < α := by linarith [hα.1]
  have hu0 : 0 ≤ 5 / α := by positivity
  have hu1 : 5 / α ≤ 1 := (div_le_one hα_pos).mpr hα.1
  have hneed : epsGapModel.hubChargingNeed (ev0Flow (5 / α)) 0 = 5 / α := by
    rw [epsGapModel.hubChargingNeed_def, sum_flowKey_fin2]
    have hkey0 : epsGapModel.keyEnergy (.ev0Hub 0) = 1 := by
      rw [epsGapModel.keyEnergy_ev0Hub, epsGapModel.pathLength_def]
      simp [epsGapModel]
    have h0 : epsGapModel.pathHub 0 = (0 : Fin 2) := rfl
    have h1 : epsGapModel.pathHub 1 ≠ (0 : Fin 2) := by decide
    simp [ev0Flow_ev0Hub_zero, ev0Flow_ev1Hub, h0, h1, hkey0]
  have hwe : IsWardropEquilibrium epsGapModel α (ev0Flow (5 / α)) := by
    refine ev0Only_isWardropEquilibrium_of_cost_eq (fun _ ↦ rfl) rfl rfl rfl hu0 hu1 ?_
    rw [epsGapModel.pathCost_def, epsGapModel.pathCost_def]
    have hm0 : epsGapModel.pathHub 0 ∈ epsGapModel.csoHubs := by decide
    have hm1 : epsGapModel.pathHub 1 ∉ epsGapModel.csoHubs := by decide
    have hkey0 : epsGapModel.keyEnergy (.ev0Hub 0) = 1 := by
      rw [epsGapModel.keyEnergy_ev0Hub, epsGapModel.pathLength_def]
      simp [epsGapModel]
    have hkey1 : epsGapModel.keyEnergy (.ev0Hub 1) = 1 := by
      rw [epsGapModel.keyEnergy_ev0Hub, epsGapModel.pathLength_def]
      simp [epsGapModel]
    have hu_0 : epsGapModel.unitEnergyPrice α (ev0Flow (5 / α)) (.ev0Hub 0) = 10 := by
      rw [epsGapModel.unitEnergyPrice_ev0Hub, ite_eq_left_iff.mpr fun h ↦ absurd hm0 h,
        show epsGapModel.pathHub 0 = 0 from rfl, hneed, lmpPrice_one]
      change 2 * α * (5 / α + 0) = 10
      have hα_ne : α ≠ 0 := ne_of_gt hα_pos
      field_simp [hα_ne]
      ring
    have hu_1 : epsGapModel.unitEnergyPrice α (ev0Flow (5 / α)) (.ev0Hub 1) = 10 := by
      rw [epsGapModel.unitEnergyPrice_ev0Hub, ite_eq_right_iff.mpr fun h ↦ absurd h hm1]
      rfl
    have harcs : epsGapModel.pathArcs (FlowKey.ev0Hub (0 : Fin 2)).path =
        epsGapModel.pathArcs (FlowKey.ev0Hub (1 : Fin 2)).path := by
      simp [epsGapModel]
    have hpt0 : epsGapModel.ptFare (epsGapModel.pathHub 0) = 0 := rfl
    have hpt1 : epsGapModel.ptFare (epsGapModel.pathHub 1) = 0 := rfl
    rw [harcs, FlowKey.path_ev0Hub, FlowKey.path_ev0Hub, hpt0, hpt1, hkey0, hkey1, hu_0, hu_1]
  rw [epsGapModel.eqChargingNeed_eq_of_isWardropEquilibrium hα_pos hwe (by decide), hneed]

/-- Closed-form CSO equilibrium objective on `epsGapModel`: for `P ∈ [1, 2]` and `α ∈ [5, 10]`,
`epsGapModel.csoObjEq α P = (50 - 60 * P) / α`. -/
theorem epsGapModel_csoObjEq {P α : ℝ} (hP : P ∈ Set.Icc (1 : ℝ) 2)
    (hα : α ∈ Set.Icc (5 : ℝ) 10) :
    epsGapModel.csoObjEq α P = (50 - 60 * P) / α := by
  have hα_pos : 0 < α := by linarith [hα.1]
  have hα_ne : α ≠ 0 := ne_of_gt hα_pos
  have hL_le_P : 5 / α ≤ P := le_trans ((div_le_one hα_pos).mpr hα.1) hP.1
  rw [epsGapModel.csoObjEq_def, epsGapModel.csoObj_def]
  have hcso : epsGapModel.csoHubs = {0} := rfl
  rw [hcso, Finset.sum_singleton, Fin.sum_univ_one, epsGapModel_eqChargingNeed hα,
    epsGapModel.csoHubRevenue_def, lmpPrice_one,
    epsGapModel.chargingSupplyCost_of_nonflex_zero rfl, wfProfile_one,
    epsGapModel.totalSupplyCost_def, min_eq_left hL_le_P, max_eq_left (sub_nonpos.mpr hL_le_P)]
  change (5 / α) * (2 * α * (5 / α + 0)) - (12 * P * (5 / α) + 24 * P * 0) = (50 - 60 * P) / α
  field_simp [hα_ne]
  ring

/-- Closed-form ENO equilibrium objective on `epsGapModel`: for `P ∈ [1, 2]` and `α ∈ [5, 10]`,
`epsGapModel.enoObjEq (fun _ _ ↦ 0) P α = 60 * P / α`. -/
theorem epsGapModel_enoObjEq {P α : ℝ} (hP : P ∈ Set.Icc (1 : ℝ) 2)
    (hα : α ∈ Set.Icc (5 : ℝ) 10) :
    epsGapModel.enoObjEq (fun _ _ ↦ 0) P α = 60 * P / α := by
  have hα_pos : 0 < α := by linarith [hα.1]
  have hL_le_P : 5 / α ≤ P := le_trans ((div_le_one hα_pos).mpr hα.1) hP.1
  rw [epsGapModel.enoObjEq_def, epsGapModel.enoObj_def, Fin.sum_univ_one]
  have hcso : epsGapModel.csoHubs = {0} := rfl
  rw [hcso, Finset.sum_singleton, epsGapModel_eqChargingNeed hα,
    epsGapModel.chargingSupplyCost_of_nonflex_zero rfl, wfProfile_one,
    epsGapModel.totalSupplyCost_def, min_eq_left hL_le_P, max_eq_left (sub_nonpos.mpr hL_le_P)]
  change (12 * P * (5 / α) + 24 * P * 0) - 0 * 0 = 60 * P / α
  ring

/-- Upper bound on the ENO objective over the low-power regime `P ∈ [0, 1]` on `epsGapModel`:
`epsGapModel.enoObjEq (fun _ _ ↦ 0) P α ≤ 12` for all `α ∈ [5, 10]`. -/
theorem epsGapModel_enoObjEq_le_twelve {P α : ℝ} (hP : P ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ∈ Set.Icc (5 : ℝ) 10) :
    epsGapModel.enoObjEq (fun _ _ ↦ 0) P α ≤ 12 := by
  have hα_pos : 0 < α := by linarith [hα.1]
  have hL_le_one : 5 / α ≤ 1 := (div_le_one hα_pos).mpr hα.1
  rw [epsGapModel.enoObjEq_def, epsGapModel.enoObj_def, Fin.sum_univ_one]
  have hcso : epsGapModel.csoHubs = {0} := rfl
  rw [hcso, Finset.sum_singleton, epsGapModel_eqChargingNeed hα,
    epsGapModel.chargingSupplyCost_of_nonflex_zero rfl, wfProfile_one,
    epsGapModel.totalSupplyCost_def]
  change (12 * P * min (5 / α) P + 24 * P * max 0 (5 / α - P)) - 0 * 0 ≤ 12
  rcases le_total (5 / α) P with hle | hge
  · rw [min_eq_left hle, max_eq_left (sub_nonpos.mpr hle)]
    nlinarith [hP.1, hP.2]
  · rw [min_eq_right hge, max_eq_right (sub_nonneg.mpr hge)]
    nlinarith [hP.1, sq_nonneg (P - 1)]

private theorem epsGapModel_isMaxOn_ten {P : ℝ} (hP : P ∈ Set.Icc (1 : ℝ) 2) :
    IsMaxOn (fun a ↦ epsGapModel.csoObjEq a P) (Set.Icc 5 10) 10 := by
  intro a ha
  change epsGapModel.csoObjEq a P ≤ epsGapModel.csoObjEq 10 P
  rw [epsGapModel_csoObjEq hP ha, epsGapModel_csoObjEq hP (by norm_num)]
  have ha_pos : 0 < a := by linarith [ha.1]
  rw [div_le_div_iff₀ ha_pos (by norm_num : (0 : ℝ) < 10)]
  nlinarith [hP.1, ha.2]

/-- The pair `(P, α) = (2, 7)` is `3`-feasible for the bilevel problem on `epsGapModel` and
attains ENO objective `120 / 7`. -/
theorem epsGapModel_feasible_witness :
    IsBilevelEpsFeasible epsGapModel.enoStrategySet (Set.Icc 5 10) epsGapModel.csoObjEq 3 2 7 ∧
      epsGapModel.enoObjEq (fun _ _ ↦ 0) 2 7 = 120 / 7 := by
  have h2 : (2 : ℝ) ∈ Set.Icc (1 : ℝ) 2 := by norm_num
  have h7 : (7 : ℝ) ∈ Set.Icc (5 : ℝ) 10 := by norm_num
  have h10 : (10 : ℝ) ∈ Set.Icc (5 : ℝ) 10 := by norm_num
  constructor
  · rw [isBilevelEpsFeasible_iff, epsGapModel.enoStrategySet_def,
      ← isMaxOn_eq_optMidVal h10 (epsGapModel_isMaxOn_ten h2),
      epsGapModel_csoObjEq h2 h10, epsGapModel_csoObjEq h2 h7]
    exact ⟨by change (0 : ℝ) ≤ 2 ∧ (2 : ℝ) ≤ 2; norm_num, h7, by norm_num⟩
  · rw [epsGapModel_enoObjEq h2 h7]
    norm_num

/-- Counterexample to the `ε`-optimality claim in Proposition 3: on `epsGapModel` with `αMin = 5`
and `ε = 3`, there exists a valid execution trace initialized at `(P₀, α₀) = (2, 5)` that does not
stop at `K = 0`, and for every valid execution trace initialized with `run.P 0 = 2`, every iterate
`K ≥ 1` has ENO objective at most `96 / 7 < 120 / 7` and therefore fails to be a `3`-optimal
bilevel solution. -/
theorem mitsos_eps_third_not_eps_sol_model :
    (∃ run : MitsosRun epsGapModel.enoStrategySet (Set.Icc 5 10)
        (epsGapModel.enoObjEq (fun _ _ ↦ 0)) epsGapModel.csoObjEq 3,
      run.P 0 = 2 ∧ run.α 0 = 5 ∧ ¬ MitsosStopsAt run 0) ∧
    (∀ run : MitsosRun epsGapModel.enoStrategySet (Set.Icc 5 10)
        (epsGapModel.enoObjEq (fun _ _ ↦ 0)) epsGapModel.csoObjEq 3,
      run.P 0 = 2 → ∀ K : ℕ, 1 ≤ K →
        epsGapModel.enoObjEq (fun _ _ ↦ 0) (run.P K) (run.α K) ≤ 96 / 7 ∧
        ¬ IsBilevelEpsSol epsGapModel.enoStrategySet (Set.Icc 5 10)
          (epsGapModel.enoObjEq (fun _ _ ↦ 0)) epsGapModel.csoObjEq 3 (run.P K) (run.α K)) := by
  have h2 : (2 : ℝ) ∈ Set.Icc (1 : ℝ) 2 := by norm_num
  have h5 : (5 : ℝ) ∈ Set.Icc (5 : ℝ) 10 := by norm_num
  have h10 : (10 : ℝ) ∈ Set.Icc (5 : ℝ) 10 := by norm_num
  constructor
  · have hP₀ : (2 : ℝ) ∈ epsGapModel.enoStrategySet := by
      rw [epsGapModel.enoStrategySet_def]
      change (0 : ℝ) ≤ 2 ∧ (2 : ℝ) ≤ 2
      norm_num
    have hαLe : (5 : ℝ) ≤ epsGapModel.alphaMax := by
      change (5 : ℝ) ≤ 10; norm_num
    obtain ⟨run, hP0, hα0⟩ :
        ∃ run : MitsosRun epsGapModel.enoStrategySet (Set.Icc 5 10)
            (epsGapModel.enoObjEq (fun _ _ ↦ 0)) epsGapModel.csoObjEq 3,
          run.P 0 = 2 ∧ run.α 0 = 5 :=
      epsGapModel.trilevel_exists_mitsosRun_eno
        (gridCost := fun _ _ ↦ 0) (αMin := 5) (εmid := 3) (by norm_num) hαLe hP₀ h5 (by norm_num)
        (fun _ ↦ continuousOn_const)
    refine ⟨run, hP0, hα0, ?_⟩
    rw [mitsosStopsAt_iff, run.αBar_eq_optMidVal 0, hP0, hα0,
      ← isMaxOn_eq_optMidVal h10 (epsGapModel_isMaxOn_ten h2),
      epsGapModel_csoObjEq h2 h10, epsGapModel_csoObjEq h2 h5]
    norm_num
  · intro run hP0 K hK
    have hαBar0 : run.αBar 0 = 10 := by
      have hmem : run.αBar 0 ∈ Set.Icc (5 : ℝ) 10 := (run.αBar_isMax 0).2
      have hpos : 0 < run.αBar 0 := by linarith [hmem.1]
      have hne : run.αBar 0 ≠ 0 := ne_of_gt hpos
      have heq : epsGapModel.csoObjEq (run.αBar 0) 2 = epsGapModel.csoObjEq 10 2 := by
        have h1 := run.αBar_eq_optMidVal 0
        rw [hP0, ← isMaxOn_eq_optMidVal h10 (epsGapModel_isMaxOn_ten h2)] at h1
        exact h1
      rw [epsGapModel_csoObjEq h2 hmem, epsGapModel_csoObjEq h2 h10] at heq
      field_simp [hne] at heq
      linarith
    have hPK_mem : run.P K ∈ Set.Icc (0 : ℝ) 2 := by
      have h : run.P K ∈ Set.Icc (0 : ℝ) epsGapModel.powerMax := by
        simpa [CoupledModel.enoStrategySet_def] using run.mem_P K
      exact h
    have hαK_mem : run.α K ∈ Set.Icc (5 : ℝ) 10 := run.mem_α K
    have hub : epsGapModel.enoObjEq (fun _ _ ↦ 0) (run.P K) (run.α K) ≤ 96 / 7 := by
      rcases le_total (run.P K) 1 with hle1 | hge1
      · have h12 := epsGapModel_enoObjEq_le_twelve ⟨hPK_mem.1, hle1⟩ hαK_mem
        linarith
      · have hP12 : run.P K ∈ Set.Icc (1 : ℝ) 2 := ⟨hge1, hPK_mem.2⟩
        have hcut := run.step_feasible K hK 0 (by omega)
        rw [hαBar0, epsGapModel_csoObjEq hP12 h10, epsGapModel_csoObjEq hP12 hαK_mem] at hcut
        rw [epsGapModel_enoObjEq hP12 hαK_mem]
        set P := run.P K
        set α := run.α K
        have hα_pos : 0 < α := by linarith [hαK_mem.1]
        have hden_pos : 0 < 60 * P - 50 := by linarith
        have hmul_cut : α * ((50 - 60 * P) / 10 - 3 / 3) ≤ 50 - 60 * P := by
          have := mul_le_mul_of_nonneg_left hcut hα_pos.le
          have hcancel : α * ((50 - 60 * P) / α) = 50 - 60 * P :=
            mul_div_cancel₀ _ (ne_of_gt hα_pos)
          linarith
        have hα_lb : 60 * P - 50 ≤ α * (6 * P - 4) := by linarith
        have hquad : (P - 2) * (21 * P - 20) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith [hP12.2]) (by linarith [hP12.1])
        rw [div_le_div_iff₀ hα_pos (by norm_num : (0 : ℝ) < 7)]
        have h1 : 420 * P * (6 * P - 4) ≤ 96 * (60 * P - 50) := by nlinarith
        have h2' : 96 * (60 * P - 50) ≤ 96 * (α * (6 * P - 4)) := by linarith
        have hfac : 0 < 6 * P - 4 := by linarith [hP12.1]
        nlinarith
    refine ⟨hub, fun hsol ↦ ?_⟩
    rw [isBilevelEpsSol_iff] at hsol
    obtain ⟨hfeas27, hval27⟩ := epsGapModel_feasible_witness
    have hle := hsol.2 2 7 hfeas27
    linarith

end EpsThirdGapCounterexample

end Papers.arxiv_2012_06392

end
